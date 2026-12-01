use std::io;
use std::io::BufRead;
use std::io::BufReader;
use std::io::Read;
use streaming_iterator::StreamingIterator;

/// A lending iterator over the lines of a type implementing Read.
///
/// # Errors
///
/// Stops on the first I/O error rather than panicking; the error is then
/// available from `error`.
pub struct LineIterator<T: Read> {
    reader: BufReader<T>,
    buffer: String,
    error: Option<io::Error>,
    end: bool,
}

impl<T: Read> LineIterator<T> {
    pub fn new(reader: T) -> LineIterator<T> {
        LineIterator {
            reader: BufReader::new(reader),
            buffer: String::new(),
            error: None,
            end: false,
        }
    }

    /// Returns the I/O error that terminated iteration, if any.
    pub fn error(&self) -> Option<&io::Error> {
        self.error.as_ref()
    }
}

impl<T: Read> StreamingIterator for LineIterator<T> {
    type Item = String;

    fn advance(&mut self) {
        self.buffer.clear();
        match self.reader.read_line(&mut self.buffer) {
            Ok(n) if n > 0 => {
                if self.buffer.ends_with('\n') {
                    self.buffer.pop();
                    if self.buffer.ends_with('\r') {
                        self.buffer.pop();
                    }
                }
            }
            Ok(_) => self.end = true,
            Err(e) => {
                self.error = Some(e);
                self.end = true;
            }
        }
    }

    fn get(&self) -> Option<&Self::Item> {
        if self.end { None } else { Some(&self.buffer) }
    }
}

#[cfg(test)]
mod tests {
    use std::io;
    use std::io::Cursor;
    use std::io::Read;

    use streaming_iterator::StreamingIterator;

    use super::LineIterator;

    /// Collects all lines of the given iterator.
    fn collect_lines<T: Read>(mut iterator: LineIterator<T>) -> Vec<String> {
        let mut lines = Vec::new();
        while let Some(line) = iterator.next() {
            lines.push(line.clone());
        }
        assert!(iterator.error().is_none(), "reading from memory cannot fail");
        lines
    }

    #[test]
    fn test_line_iterator() {
        let cases: [(&str, &[&str]); 7] = [
            ("", &[]),
            ("single line", &["single line"]),
            ("line1\nline2\nline3", &["line1", "line2", "line3"]),
            // A trailing newline does not start another line.
            ("line1\nline2\n", &["line1", "line2"]),
            // Empty lines in between are kept.
            ("a\n\nb", &["a", "", "b"]),
            ("line1\r\nline2\r\nline3", &["line1", "line2", "line3"]),
            // A carriage return that does not precede a newline is part of the line.
            ("a\rb\r\n", &["a\rb"]),
        ];

        for (input, expected) in cases {
            assert_eq!(
                collect_lines(LineIterator::new(Cursor::new(input))),
                expected,
                "input {input:?}"
            );
        }
    }

    #[test]
    fn test_line_iterator_stops_on_error() {
        /// Returns one line, after which every read fails.
        struct FailAfter(Option<&'static [u8]>);

        impl Read for FailAfter {
            fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
                match self.0.take() {
                    Some(data) => {
                        buf[..data.len()].copy_from_slice(data);
                        Ok(data.len())
                    }
                    None => Err(io::Error::other("broken")),
                }
            }
        }

        let mut iterator = LineIterator::new(FailAfter(Some(b"first\n")));
        assert_eq!(iterator.next().map(String::as_str), Some("first"));
        assert!(iterator.error().is_none());
        assert_eq!(iterator.next(), None);
        assert_eq!(iterator.error().map(io::Error::to_string).as_deref(), Some("broken"));
    }
}
