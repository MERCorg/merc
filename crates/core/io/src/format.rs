use std::fmt;

/// Displays a byte count with a `bytes`/`KB`/`MB`/`GB` suffix chosen by magnitude.
///
/// Uses decimal units (1 KB = 1000 bytes), not binary (1 KiB = 1024 bytes).
pub struct BytesFormatter(pub usize);

impl fmt::Display for BytesFormatter {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        const KB: usize = 1_000;
        const MB: usize = 1_000_000;
        const GB: usize = 1_000_000_000;

        // Choose appropriate unit based on size for best readability
        if self.0 >= GB {
            write!(f, "{:.2} GB", self.0 as f64 / GB as f64)
        } else if self.0 >= MB {
            write!(f, "{:.2} MB", self.0 as f64 / MB as f64)
        } else if self.0 >= KB {
            write!(f, "{:.2} KB", self.0 as f64 / KB as f64)
        } else {
            write!(f, "{} bytes", self.0)
        }
    }
}

pub struct LargeFormatter<T: ToString>(pub T);

impl<T: ToString> fmt::Display for LargeFormatter<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let num_str = self.0.to_string();

        // Handle an optional leading '-' sign separately so comma positions are
        // calculated only over the digit characters.
        let (sign, digits) = if let Some(stripped) = num_str.strip_prefix('-') {
            ("-", stripped)
        } else {
            ("", num_str.as_str())
        };

        if !sign.is_empty() {
            write!(f, "{sign}")?;
        }

        let len = digits.len();
        for (i, ch) in digits.chars().enumerate() {
            if i > 0 && (len - i).is_multiple_of(3) {
                write!(f, ",")?;
            }
            write!(f, "{ch}")?;
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use merc_utilities::random_test;
    use rand::RngExt;

    use super::BytesFormatter;
    use super::LargeFormatter;

    #[test]
    fn test_bytes_formatter_units() {
        assert_eq!(BytesFormatter(0).to_string(), "0 bytes");
        assert_eq!(BytesFormatter(1).to_string(), "1 bytes");
        assert_eq!(BytesFormatter(999).to_string(), "999 bytes");
        // Exact unit boundaries.
        assert_eq!(BytesFormatter(1_000).to_string(), "1.00 KB");
        assert_eq!(BytesFormatter(1_000_000).to_string(), "1.00 MB");
        assert_eq!(BytesFormatter(1_000_000_000).to_string(), "1.00 GB");
        // Fractional values within a unit.
        assert_eq!(BytesFormatter(1_500).to_string(), "1.50 KB");
        assert_eq!(BytesFormatter(2_500_000_000).to_string(), "2.50 GB");
        // Just below the next boundary rounds up to the boundary in the lower unit.
        assert_eq!(BytesFormatter(999_999).to_string(), "1000.00 KB");
    }

    /// The chosen unit must always match the magnitude of the value.
    #[test]
    fn test_bytes_formatter_random_unit_selection() {
        random_test(1000, |rng| {
            let value: usize = rng.random_range(0..10_000_000_000);
            let formatted = format!("{}", BytesFormatter(value));

            let expected_suffix = if value >= 1_000_000_000 {
                "GB"
            } else if value >= 1_000_000 {
                "MB"
            } else if value >= 1_000 {
                "KB"
            } else {
                "bytes"
            };
            assert!(
                formatted.ends_with(expected_suffix),
                "{value} formatted as {formatted:?}, expected unit {expected_suffix}"
            );
        });
    }

    /// The unit matches the magnitude of the value, and the number shown is the value in that unit,
    /// with two decimals.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_bytes_formatter_random() {
        random_test(1000, |rng| {
            let value: usize = rng.random_range(0..10_000_000_000);
            let formatted = BytesFormatter(value).to_string();
            let (number, unit) = formatted.split_once(' ').expect("a number and a unit");

            let (expected_unit, unit_size) = match value {
                1_000_000_000.. => ("GB", 1_000_000_000),
                1_000_000.. => ("MB", 1_000_000),
                1_000.. => ("KB", 1_000),
                _ => ("bytes", 1),
            };
            assert_eq!(unit, expected_unit, "unit of {value}");

            if unit_size == 1 {
                assert_eq!(number, value.to_string());
            } else {
                let (_, decimals) = number.split_once('.').expect("a fractional part");
                assert_eq!(decimals.len(), 2, "{formatted:?} has two decimals");
                // Rounding to two decimals is off by at most half a hundredth of the unit.
                let shown = number.parse::<f64>().unwrap() * unit_size as f64;
                assert!(
                    (shown - value as f64).abs() <= unit_size as f64 * 0.005 + 1e-6,
                    "{value} formatted as {formatted:?}"
                );
            }
        });
    }

    #[test]
    fn test_large_formatter() {
        assert_eq!(LargeFormatter(0).to_string(), "0");
        assert_eq!(LargeFormatter(123).to_string(), "123");
        assert_eq!(LargeFormatter(1234).to_string(), "1,234");
        assert_eq!(LargeFormatter(123456).to_string(), "123,456");
        assert_eq!(LargeFormatter(1234567).to_string(), "1,234,567");
        assert_eq!(LargeFormatter(12345678).to_string(), "12,345,678");
        assert_eq!(LargeFormatter(-123i64).to_string(), "-123");
        assert_eq!(LargeFormatter(-123456i64).to_string(), "-123,456");
        assert_eq!(LargeFormatter(-1234567i64).to_string(), "-1,234,567");
        assert_eq!(LargeFormatter(-123456789i64).to_string(), "-123,456,789");
    }

    /// The digits are unchanged and grouped by three from the right: the first group has one to
    /// three digits, all others exactly three.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_large_formatter_random() {
        random_test(1000, |rng| {
            // Vary the magnitude, so that every number of digits occurs.
            let value: i64 = rng.random::<i64>() >> rng.random_range(0..63);
            let formatted = LargeFormatter(value).to_string();
            assert_eq!(formatted.replace(',', ""), value.to_string());

            let groups: Vec<&str> = formatted.trim_start_matches('-').split(',').collect();
            assert!((1..=3).contains(&groups[0].len()), "{value} formatted as {formatted:?}");
            assert!(
                groups[1..].iter().all(|group| group.len() == 3),
                "{value} formatted as {formatted:?}"
            );
        });
    }
}
