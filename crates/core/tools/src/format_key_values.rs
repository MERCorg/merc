use std::io;
use std::io::Write;

use env_logger::fmt::Formatter;
use log::kv::Key;
use log::kv::Source;
use log::kv::Value;
use log::kv::VisitSource;

/// Formats key-value pairs from the given source as a JSON object.
///
/// # Details
///
/// Can be used to configure `env_logger` to format log key-values as JSON.
///
/// ```rust
/// use merc_tools::format_key_values_json;
///
/// env_logger::Builder::new()
///     .format_key_values(|formatter, source| {
///         Ok(format_key_values_json(formatter, source)?)
///     })
///     .init();
///
/// ```
pub fn format_key_values_json(formatter: &mut Formatter, source: &dyn Source) -> io::Result<()> {
    if source.count() > 0 {
        // If there are key-values, format them as a JSON object.
        formatter.write_all(b"\n{ ")?;
        let mut json_printer = JsonPrinter { formatter, first: true };
        if let Err(e) = source.visit(&mut json_printer) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, e));
        }
        formatter.write_all(b" }")?;
    }

    Ok(())
}

/// A visitor that formats key-value pairs as JSON on a single line.
struct JsonPrinter<'a> {
    formatter: &'a mut Formatter,
    /// Whether the next pair is the first; used to place comma separators.
    first: bool,
}

impl<'a, 'kvs> VisitSource<'kvs> for JsonPrinter<'a> {
    fn visit_pair(&mut self, key: Key<'kvs>, value: Value<'kvs>) -> Result<(), log::kv::Error> {
        write_json_pair(self.formatter, &mut self.first, key, value)?;
        Ok(())
    }
}

/// Writes a single `"key": value` pair as JSON, prefixing a `, ` separator for
/// every pair after the first (tracked through `first`).
///
/// Booleans and finite numbers are emitted as bare JSON tokens; everything else
/// (including strings, which `Value`'s `Display` renders unquoted) is written as
/// a quoted, escaped JSON string so the result is always valid JSON.
fn write_json_pair<W: Write>(writer: &mut W, first: &mut bool, key: Key<'_>, value: Value<'_>) -> io::Result<()> {
    if *first {
        *first = false;
    } else {
        writer.write_all(b", ")?;
    }

    write_json_string(writer, key.as_str())?;
    writer.write_all(b": ")?;

    if let Some(b) = value.to_bool() {
        write!(writer, "{b}")
    } else if let Some(i) = value.to_i64() {
        write!(writer, "{i}")
    } else if let Some(u) = value.to_u64() {
        write!(writer, "{u}")
    } else if let Some(f) = value.to_f64().filter(|f| f.is_finite()) {
        write!(writer, "{f}")
    } else {
        write_json_string(writer, &value.to_string())
    }
}

/// Writes `s` as a double-quoted, escaped JSON string.
fn write_json_string<W: Write>(writer: &mut W, s: &str) -> io::Result<()> {
    writer.write_all(b"\"")?;
    for c in s.chars() {
        match c {
            '"' => writer.write_all(b"\\\"")?,
            '\\' => writer.write_all(b"\\\\")?,
            '\n' => writer.write_all(b"\\n")?,
            '\r' => writer.write_all(b"\\r")?,
            '\t' => writer.write_all(b"\\t")?,
            c if (c as u32) < 0x20 => write!(writer, "\\u{:04x}", c as u32)?,
            c => write!(writer, "{c}")?,
        }
    }
    writer.write_all(b"\"")
}

#[cfg(test)]
mod tests {
    use std::io;
    use std::io::Write;
    use std::sync::Arc;
    use std::sync::Mutex;

    use env_logger::Target;
    use env_logger::WriteStyle;
    use log::Level;
    use log::LevelFilter;
    use log::Log;
    use log::Record;
    use log::kv::Key;
    use log::kv::Value;

    use crate::format_key_values::write_json_pair;
    use crate::format_key_values_json;

    fn render_pair(key: &str, value: Value<'_>, first: &mut bool) -> String {
        let mut buffer = Vec::new();
        write_json_pair(&mut buffer, first, Key::from_str(key), value).unwrap();
        String::from_utf8(buffer).unwrap()
    }

    #[test]
    fn test_separator_between_pairs() {
        assert_eq!(
            render([("a", Value::from(1)), ("b", Value::from(2)), ("c", Value::from(3))]),
            "\n{ \"a\": 1, \"b\": 2, \"c\": 3 }"
        );
    }

    #[test]
    fn test_string_values_are_quoted_and_escaped() {
        let mut first = true;
        let rendered = render_pair("path", Value::from("c:\\a\"b"), &mut first);
        assert_eq!(rendered, r#""path": "c:\\a\"b""#);
    }

    #[test]
    fn test_numbers_and_bools_are_bare() {
        assert_eq!(
            render([
                ("x", Value::from(true)),
                ("y", Value::from(-7i64)),
                ("z", Value::from(u64::MAX)),
                ("f", Value::from(1.5f64)),
            ]),
            format!("\n{{ \"x\": true, \"y\": -7, \"z\": {}, \"f\": 1.5 }}", u64::MAX)
        );
    }

    #[test]
    fn test_control_characters_escaped() {
        assert_eq!(
            render([("k\"ey", Value::from("a\nb\t\r\u{1}"))]),
            "\n{ \"k\\\"ey\": \"a\\nb\\t\\r\\u0001\" }"
        );
    }

    #[test]
    fn test_no_key_values_writes_nothing() {
        assert_eq!(render([]), "");
    }

    #[test]
    fn test_strings_and_non_finite_numbers_are_quoted() {
        assert_eq!(
            render([("path", Value::from("c:\\a\"b")), ("nan", Value::from(f64::NAN))]),
            "\n{ \"path\": \"c:\\\\a\\\"b\", \"nan\": \"NaN\" }"
        );
    }

    /// A writer that appends to a shared buffer, so the test can read what the logger wrote.
    #[derive(Clone, Default)]
    struct SharedBuffer(Arc<Mutex<Vec<u8>>>);

    impl Write for SharedBuffer {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.0.lock().unwrap().extend_from_slice(buf);
            Ok(buf.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    /// Logs one record with the given key-values through a logger that formats only the key-values,
    /// and returns what it wrote.
    fn render<const N: usize>(key_values: [(&str, Value<'_>); N]) -> String {
        let buffer = SharedBuffer::default();
        let logger = env_logger::Builder::new()
            .filter_level(LevelFilter::Trace)
            .write_style(WriteStyle::Never)
            .target(Target::Pipe(Box::new(buffer.clone())))
            .format(|formatter, record| format_key_values_json(formatter, record.key_values()))
            .build();

        logger.log(
            &Record::builder()
                .level(Level::Info)
                .args(format_args!("message"))
                .key_values(&key_values)
                .build(),
        );
        logger.flush();

        String::from_utf8(buffer.0.lock().unwrap().clone()).unwrap()
    }
}
