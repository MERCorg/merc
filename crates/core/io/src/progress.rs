use std::sync::atomic::AtomicU64;
use std::sync::atomic::Ordering;
use std::time::Duration;
use std::time::Instant;

/// A time-based progress tracker that prints a message at most once per interval,
/// so a long-running procedure with many steps does not flood the log with
/// progress indications.
pub struct TimeProgress<T> {
    interval: Duration,
    /// Reference instant against which `last_update` is measured.
    start: Instant,
    /// Nanoseconds since `start` at the last printed update.
    last_update: AtomicU64,
    message: Box<dyn Fn(T) + Send + Sync>,
}

impl<T> TimeProgress<T> {
    /// Create a new time-based progress tracker with a given interval in seconds.
    pub fn new<F>(message: F, interval_seconds: u64) -> TimeProgress<T>
    where
        F: Fn(T) + Send + Sync + 'static,
    {
        TimeProgress {
            message: Box::new(message),
            interval: Duration::from_secs(interval_seconds),
            start: Instant::now(),
            last_update: AtomicU64::new(0),
        }
    }

    /// Passes `object` to the message closure if the interval has elapsed since
    /// the last update, otherwise does nothing.
    ///
    /// When called concurrently from several threads, a compare-exchange ensures
    /// exactly one caller claims the interval and emits the message, so no
    /// duplicate lines are printed.
    pub fn print(&self, object: T) {
        self.print_with(|| object);
    }

    /// Like [`Self::print`], but only calls `object` when the message is printed, for arguments that are
    /// expensive to compute, such as the size of a decision diagram.
    pub fn print_with(&self, object: impl FnOnce() -> T) {
        let elapsed = self.elapsed_nanos();
        let last = self.last_update.load(Ordering::Relaxed);
        if elapsed.saturating_sub(last) >= self.interval_nanos()
            && self
                .last_update
                .compare_exchange(last, elapsed, Ordering::Relaxed, Ordering::Relaxed)
                .is_ok()
        {
            (self.message)(object());
        }
    }

    /// Returns true iff the progress tracker is due for an update.
    pub fn is_due(&self) -> bool {
        self.elapsed_nanos()
            .saturating_sub(self.last_update.load(Ordering::Relaxed))
            >= self.interval_nanos()
    }

    /// Resets the progress timer.
    pub fn reset(&self) {
        self.last_update.store(self.elapsed_nanos(), Ordering::Relaxed);
    }

    /// Nanoseconds elapsed since `start`, saturating at `u64::MAX` (~584 years).
    fn elapsed_nanos(&self) -> u64 {
        self.start.elapsed().as_nanos().min(u64::MAX as u128) as u64
    }

    /// The configured interval expressed in nanoseconds.
    fn interval_nanos(&self) -> u64 {
        self.interval.as_nanos().min(u64::MAX as u128) as u64
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::AtomicUsize;
    use std::sync::atomic::Ordering;

    use super::TimeProgress;

    /// A `TimeProgress` whose closure counts how often it fired.
    fn counting_progress(interval_seconds: u64) -> (TimeProgress<()>, Arc<AtomicUsize>) {
        let count = Arc::new(AtomicUsize::new(0));
        let counter = count.clone();
        let progress = TimeProgress::new(
            move |()| {
                counter.fetch_add(1, Ordering::Relaxed);
            },
            interval_seconds,
        );
        (progress, count)
    }

    #[test]
    fn test_zero_interval_fires_every_call() {
        let (progress, count) = counting_progress(0);

        assert!(progress.is_due(), "a zero interval is always due");
        for _ in 0..50 {
            progress.print(());
        }
        progress.reset();
        assert!(progress.is_due(), "a zero interval is due right after a reset");
        progress.print(());
        assert_eq!(
            count.load(Ordering::Relaxed),
            51,
            "every print must fire at a zero interval"
        );
    }

    #[test]
    fn test_large_interval_does_not_fire() {
        let (progress, count) = counting_progress(3600);

        assert!(!progress.is_due(), "a one-hour interval cannot be due immediately");
        for _ in 0..100 {
            progress.print(());
        }
        assert_eq!(
            count.load(Ordering::Relaxed),
            0,
            "no print should fire within the interval"
        );
    }

    #[test]
    fn test_message_receives_object() {
        let last = Arc::new(AtomicUsize::new(0));
        let seen = last.clone();
        let progress = TimeProgress::new(move |value: usize| seen.store(value, Ordering::Relaxed), 0);

        progress.print(42);
        assert_eq!(last.load(Ordering::Relaxed), 42);
    }

    #[test]
    fn test_print_with_computes_the_object_only_when_printed() {
        let (progress, count) = counting_progress(3600);
        let computed = AtomicUsize::new(0);
        for _ in 0..10 {
            progress.print_with(|| {
                computed.fetch_add(1, Ordering::Relaxed);
            });
        }
        assert_eq!(
            computed.load(Ordering::Relaxed),
            0,
            "nothing is computed within the interval"
        );
        assert_eq!(count.load(Ordering::Relaxed), 0);

        let (progress, count) = counting_progress(0);
        progress.print_with(|| {
            computed.fetch_add(1, Ordering::Relaxed);
        });
        assert_eq!(
            computed.load(Ordering::Relaxed),
            1,
            "the object is computed once when printed"
        );
        assert_eq!(count.load(Ordering::Relaxed), 1);
    }
}
