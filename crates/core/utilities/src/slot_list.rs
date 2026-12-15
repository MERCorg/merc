/// A doubly linked list stored in a slot vector.
///
/// Every element is identified by a stable slot index, returned by
/// [SlotList::push_back], so that it can be moved or removed in constant time
/// without searching the list. Slots of removed elements are reused before
/// the vector grows.
#[derive(Debug)]
pub struct SlotList<T> {
    nodes: Vec<Node<T>>,
    /// Slots of removed elements, reused before growing `nodes`.
    free: Vec<usize>,
    /// The first slot, or [NIL].
    head: usize,
    /// The last slot, or [NIL].
    tail: usize,
}

/// Marks the absence of a neighbouring slot in [SlotList].
const NIL: usize = usize::MAX;

#[derive(Debug)]
struct Node<T> {
    /// `None` once the slot is free, so it does not keep the value alive.
    value: Option<T>,
    prev: usize,
    next: usize,
}

impl<T> SlotList<T> {
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            free: Vec::new(),
            head: NIL,
            tail: NIL,
        }
    }

    /// Returns true iff the list contains no elements.
    pub fn is_empty(&self) -> bool {
        self.head == NIL
    }

    /// Removes all elements.
    pub fn clear(&mut self) {
        self.nodes.clear();
        self.free.clear();
        self.head = NIL;
        self.tail = NIL;
    }

    /// Appends `value` at the back and returns its slot.
    pub fn push_back(&mut self, value: T) -> usize {
        let node = Node {
            value: Some(value),
            prev: NIL,
            next: NIL,
        };

        let slot = match self.free.pop() {
            Some(slot) => {
                self.nodes[slot] = node;
                slot
            }
            None => {
                self.nodes.push(node);
                self.nodes.len() - 1
            }
        };

        self.link_back(slot);
        slot
    }

    /// Moves the element in `slot` to the back.
    pub fn move_to_back(&mut self, slot: usize) {
        debug_assert!(self.nodes[slot].value.is_some(), "slot {slot} is not in use");
        self.unlink(slot);
        self.link_back(slot);
    }

    /// Removes and returns the element in `slot`.
    pub fn remove(&mut self, slot: usize) -> T {
        self.unlink(slot);
        self.free.push(slot);
        self.nodes[slot]
            .value
            .take()
            .expect("a linked slot always holds a value")
    }

    /// Removes and returns the first element, if any.
    pub fn pop_front(&mut self) -> Option<T> {
        (self.head != NIL).then(|| self.remove(self.head))
    }

    /// Removes the element in `slot` from the linked list, but does not free
    /// the slot.
    fn unlink(&mut self, slot: usize) {
        let (prev, next) = (self.nodes[slot].prev, self.nodes[slot].next);
        if prev == NIL {
            self.head = next;
        } else {
            self.nodes[prev].next = next;
        }

        if next == NIL {
            self.tail = prev;
        } else {
            self.nodes[next].prev = prev;
        }
    }

    /// Links the element in `slot` at the back of the linked list.
    fn link_back(&mut self, slot: usize) {
        self.nodes[slot].prev = self.tail;
        self.nodes[slot].next = NIL;
        if self.tail == NIL {
            self.head = slot;
        } else {
            self.nodes[self.tail].next = slot;
        }
        self.tail = slot;
    }
}

impl<T> Default for SlotList<T> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use rand::RngExt;

    use super::SlotList;
    use crate::random_test;

    #[test]
    fn test_slot_list_order() {
        let mut list = SlotList::new();
        let a = list.push_back('a');
        list.push_back('b');
        let c = list.push_back('c');

        list.move_to_back(a);
        assert_eq!(list.remove(c), 'c');

        // Slot of `c` is reused.
        assert_eq!(list.push_back('d'), c);

        for expected in ['b', 'a', 'd'] {
            assert_eq!(list.pop_front(), Some(expected));
        }
        assert_eq!(list.pop_front(), None);
        assert!(list.is_empty());
    }

    /// Compares a random sequence of operations against a vector of `(slot, value)` pairs in list
    /// order.
    #[test]
    #[cfg_attr(miri, ignore)] // Test is too slow under miri
    fn test_random_slot_list() {
        random_test(100, |rng| {
            let mut list = SlotList::new();
            let mut model: Vec<(usize, u32)> = Vec::new();
            let mut freed: HashSet<usize> = HashSet::new();

            for _ in 0..200 {
                match rng.random_range(0..10) {
                    0..4 => {
                        let value = rng.random();
                        let slot = list.push_back(value);
                        assert!(
                            model.iter().all(|&(live, _)| live != slot),
                            "slot {slot} is still in use"
                        );
                        if !freed.is_empty() {
                            assert!(freed.remove(&slot), "slot {slot} is not a freed slot");
                        }
                        model.push((slot, value));
                    }
                    4..6 if !model.is_empty() => {
                        let index = rng.random_range(0..model.len());
                        let entry = model.remove(index);
                        list.move_to_back(entry.0);
                        model.push(entry);
                    }
                    6..8 if !model.is_empty() => {
                        let (slot, value) = model.remove(rng.random_range(0..model.len()));
                        assert_eq!(list.remove(slot), value);
                        freed.insert(slot);
                    }
                    8 => {
                        let expected = (!model.is_empty()).then(|| model.remove(0));
                        assert_eq!(list.pop_front(), expected.map(|(_, value)| value));
                        if let Some((slot, _)) = expected {
                            freed.insert(slot);
                        }
                    }
                    9 if rng.random_bool(0.1) => {
                        list.clear();
                        model.clear();
                        freed.clear();
                    }
                    _ => {}
                }

                assert_eq!(list.is_empty(), model.is_empty());
            }

            for (_, value) in model {
                assert_eq!(list.pop_front(), Some(value));
            }
            assert_eq!(list.pop_front(), None);
        });
    }
}
