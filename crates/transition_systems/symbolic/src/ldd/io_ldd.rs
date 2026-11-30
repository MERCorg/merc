use std::cell::RefCell;

use oxidd::ManagerRef;
use oxidd::ldd::LDDFunction;
use oxidd::ldd::LDDManagerRef;

use merc_aterm::ATerm;
use merc_aterm::ATermRead;
use merc_aterm::ATermWrite;
use merc_collections::IndexedSet;
use merc_io::BitStreamRead;
use merc_io::BitStreamWrite;
use merc_number::bits_for_value;
use merc_utilities::MercError;

use crate::Data;
use crate::RawLddTable;
use crate::iter_nodes;

/// The magic value for a binary LDD format stream.
const BLF_MAGIC: u64 = 0x8baf;

/// The version of the binary LDD format, as in mCRL2's `ldd_stream.cpp`:
///
/// - `0x8306`: the initial version.
/// - `0x8307`: every node stores whether it is a (Sylvan) copy node, see [BinaryLddWriter].
const BLF_VERSION: u64 = 0x8307;

/// The version before copy nodes were stored, which is still read.
const BLF_VERSION_WITHOUT_COPY: u64 = 0x8306;

/// Writes LDDs in a streamable binary format to an output stream.
///
/// Every LDD is traversed in order and assigned a unique number. Whenever traversal
/// encounters an LDD for which all children have been visited it is written to the stream
/// as `0:copy:[value]:down_index:right_index`, where `copy` is one bit that is set for a Sylvan
/// copy node, which has no value. Every output LDD is written as `1:index`, and will be returned
/// by [BinaryLddReader::read_ldd]. This is the format of mCRL2's `binary_ldd_ostream` (version
/// `0x8307`).
///
/// Oxidd has no copy nodes, so the copy bit is never set.
pub struct BinaryLddWriter<W: BitStreamWrite> {
    writer: W,
    nodes: RefCell<IndexedSet<LDDFunction>>,
}

impl<W: BitStreamWrite> BinaryLddWriter<W> {
    pub fn new(manager: &LDDManagerRef, mut writer: W) -> Result<Self, MercError> {
        // Write the header of the binary LDD format.
        writer.write_bits(BLF_MAGIC, 16)?;
        writer.write_bits(BLF_VERSION, 16)?;

        // Add the true and false constants
        let mut nodes = IndexedSet::new();
        manager.with_manager_shared(|m| -> Result<(), MercError> {
            nodes.insert(LDDFunction::empty_set(m));
            nodes.insert(LDDFunction::empty_vector(m));
            Ok(())
        })?;

        Ok(Self {
            writer,
            nodes: RefCell::new(nodes),
        })
    }

    /// Writes an LDD to the stream.
    pub fn write_ldd(&mut self, ldd: &LDDFunction) -> Result<(), MercError> {
        for (node, Data(value, down, right)) in iter_nodes(ldd, |node| {
            // Skip any LDD that we have already inserted in the stream
            !self.nodes.borrow().contains(node)
        }) {
            let mut nodes = self.nodes.borrow_mut();
            let (index, inserted) = nodes.insert(node.clone());
            if inserted {
                // New LDD that must be written to stream
                self.writer.write_bits(0, 1)?;
                self.writer.write_bits(0, 1)?; // Not a copy node.
                self.writer.write_integer(value as u64)?;
                self.writer.write_bits(
                    *nodes
                        .index(&down)
                        .expect("The down node must have already been written") as u64,
                    Self::ldd_index_width(&nodes),
                )?;
                self.writer.write_bits(
                    *nodes
                        .index(&right)
                        .expect("The right node must have already been written") as u64,
                    Self::ldd_index_width(&nodes),
                )?;
            }

            if node == *ldd {
                // Write output LDD
                self.writer.write_bits(1, 1)?;
                self.writer.write_bits(*index as u64, Self::ldd_index_width(&nodes))?;
            }
        }

        // iter_nodes yields nothing for terminals; emit the output marker directly.
        if ldd.node().is_none() {
            let nodes = self.nodes.borrow();
            let index = nodes.index(ldd).expect("terminals are pre-inserted in new()");
            self.writer.write_bits(1, 1)?;
            self.writer.write_bits(*index as u64, Self::ldd_index_width(&nodes))?;
        }

        Ok(())
    }

    /// Returns the number of bits required to represent an LDD index.
    /// This matches the reader: when writing a node definition we've already
    /// inserted the current node, so we use the current number of nodes.
    fn ldd_index_width(nodes: &IndexedSet<LDDFunction>) -> u8 {
        bits_for_value(nodes.len())
    }
}

impl<W: BitStreamWrite + ATermWrite> ATermWrite for BinaryLddWriter<W> {
    delegate::delegate! {
        to self.writer {
            fn write_aterm(&mut self, term: &ATerm) -> Result<(), MercError>;
            fn write_aterm_int(&mut self, value: usize) -> Result<(), MercError>;
            fn write_aterm_iter<I>(&mut self, iter: I) -> Result<(), MercError>
            where
                I: ExactSizeIterator<Item = ATerm>;
        }
    }

    fn flush(&mut self) -> Result<(), MercError> {
        ATermWrite::flush(&mut self.writer)
    }
}

impl<W: BitStreamWrite> BitStreamWrite for BinaryLddWriter<W> {
    delegate::delegate! {
        to self.writer {
            fn write_bits(&mut self, value: u64, number_of_bits: u8) -> Result<(), MercError>;
            fn write_string(&mut self, s: &str) -> Result<(), MercError>;
            fn write_integer(&mut self, value: u64) -> Result<(), MercError>;
            fn flush(&mut self) -> Result<(), MercError>;
        }
    }
}

/// Reads LDDs written by [BinaryLddWriter] or by mCRL2's `binary_ldd_ostream`, in both the current
/// version and the version without copy bits.
///
/// Oxidd has no copy nodes, so a stream that contains one is rejected with an error.
pub struct BinaryLddReader<R: BitStreamRead> {
    reader: R,
    nodes: RawLddTable,

    /// Whether every node stores a copy bit, which is the case from version `0x8307` on.
    has_copy_bit: bool,
}

impl<R: BitStreamRead> BinaryLddReader<R> {
    /// Inserts the header into the stream and initializes the reader.
    pub fn new(_storage: &LDDManagerRef, mut reader: R) -> Result<Self, MercError> {
        // Read and verify the header of the binary LDD format.
        let magic = reader.read_bits(16)?;
        if magic != BLF_MAGIC {
            return Err("Invalid magic number in binary LDD stream".into());
        }

        let version = reader.read_bits(16)?;
        if version != BLF_VERSION && version != BLF_VERSION_WITHOUT_COPY {
            return Err(format!("The BLF version ({version:#x}) of the input file is incompatible with the version ({BLF_VERSION:#x}) of this tool. The input file must be regenerated.").into());
        }

        Ok(Self {
            reader,
            nodes: RawLddTable::new(),
            has_copy_bit: version == BLF_VERSION,
        })
    }

    /// Reads an LDD from the stream.
    pub fn read_ldd(&mut self, storage: &LDDManagerRef) -> Result<LDDFunction, MercError> {
        loop {
            let is_output = self.reader.read_bits(1)? == 1;

            if is_output {
                // The output is simply an index of the LDD
                let index = self.reader.read_bits(self.ldd_index_width(false))? as usize;
                return self.nodes.build(storage, index);
            }

            if self.has_copy_bit && self.reader.read_bits(1)? == 1 {
                return Err("The LDD stream contains a copy node, which is not supported".into());
            }

            // The level of a node is only known once it is used by an output LDD.
            let value = self.reader.read_integer()?;
            let down_index = self.reader.read_bits(self.ldd_index_width(true))? as usize;
            let right_index = self.reader.read_bits(self.ldd_index_width(true))? as usize;
            self.nodes.push(value as u32, down_index, right_index)?;
        }
    }

    /// Returns the number of bits required to represent an LDD index.
    fn ldd_index_width(&self, input: bool) -> u8 {
        bits_for_value(self.nodes.len() + input as usize) // Assume that size is one larger to contain the input ldd.
    }
}

impl<R: BitStreamRead + ATermRead> ATermRead for BinaryLddReader<R> {
    delegate::delegate! {
        to self.reader {
            fn read_aterm(&mut self) -> Result<Option<ATerm>, MercError>;
            fn read_aterm_int(&mut self) -> Result<usize, MercError>;
            fn read_aterm_iter(&mut self) -> Result<impl ExactSizeIterator<Item = Result<ATerm, MercError>>, MercError>;
        }
    }
}

impl<R: BitStreamRead> BitStreamRead for BinaryLddReader<R> {
    delegate::delegate! {
        to self.reader {
            fn read_bits(&mut self, num_bits: u8) -> Result<u64, MercError>;
            fn read_integer(&mut self) -> Result<u64, MercError>;
            fn read_string(&mut self) -> Result<String, MercError>;
        }
    }
}

#[cfg(test)]
mod tests {
    use merc_io::BitStreamReader;
    use merc_io::BitStreamWriter;
    use merc_utilities::random_test;
    use oxidd::Manager;

    use crate::LDD_CACHE_CAPACITY;
    use crate::LDD_NODE_CAPACITY;
    use crate::from_iter;
    use crate::random_vector_set;

    use super::*;

    #[test]
    #[cfg_attr(miri, ignore)] // Oxidd does not work with miri
    fn test_binary_ldd_stream_terminals() {
        let manager = oxidd::ldd::new_manager(LDD_NODE_CAPACITY, LDD_CACHE_CAPACITY, 1);

        let terminals = manager.with_manager_shared(|m| [LDDFunction::empty_set(m), LDDFunction::empty_vector(m)]);
        for term in terminals {
            let mut vector: Vec<u8> = Vec::new();
            let stream = BitStreamWriter::new(&mut vector);
            let mut output_stream = BinaryLddWriter::new(&manager, stream).unwrap();
            output_stream.write_ldd(&term).unwrap();
            drop(output_stream);

            let mut input_stream = BinaryLddReader::new(&manager, BitStreamReader::new(&vector[..])).unwrap();
            assert!(
                term == input_stream.read_ldd(&manager).unwrap(),
                "terminal round-trip failed"
            );
        }
    }

    /// Writes the header of a binary LDD stream with the given version.
    fn write_header(stream: &mut impl BitStreamWrite, version: u64) {
        stream.write_bits(BLF_MAGIC, 16).unwrap();
        stream.write_bits(version, 16).unwrap();
    }

    /// The version without copy bits, as the mCRL2 tools wrote it before `0x8307`, is still read.
    #[test]
    #[cfg_attr(miri, ignore)] // Oxidd does not work with miri
    fn test_binary_ldd_stream_without_copy_bit() {
        let manager = oxidd::ldd::new_manager(LDD_NODE_CAPACITY, LDD_CACHE_CAPACITY, 1);
        manager.with_manager_exclusive(|m| {
            m.add_vars(1);
        });

        // The singleton set {[5]}: node 2 with value 5, down = true (1) and right = false (0).
        let mut vector: Vec<u8> = Vec::new();
        {
            let mut stream = BitStreamWriter::new(&mut vector);
            write_header(&mut stream, BLF_VERSION_WITHOUT_COPY);
            stream.write_bits(0, 1).unwrap();
            stream.write_integer(5).unwrap();
            stream.write_bits(1, 2).unwrap(); // There are three nodes, including the new one.
            stream.write_bits(0, 2).unwrap();
            stream.write_bits(1, 1).unwrap();
            stream.write_bits(2, 2).unwrap();
            BitStreamWrite::flush(&mut stream).unwrap();
        }

        let mut input_stream = BinaryLddReader::new(&manager, BitStreamReader::new(&vector[..])).unwrap();
        let expected = from_iter(&manager, [vec![5]].iter());
        assert!(expected == input_stream.read_ldd(&manager).unwrap());
    }

    /// Oxidd has no copy nodes, so reading one fails instead of silently dropping it.
    #[test]
    #[cfg_attr(miri, ignore)] // Oxidd does not work with miri
    fn test_binary_ldd_stream_rejects_copy_nodes() {
        let manager = oxidd::ldd::new_manager(LDD_NODE_CAPACITY, LDD_CACHE_CAPACITY, 1);

        // A copy node with down = true (1) and right = false (0), which has no value.
        let mut vector: Vec<u8> = Vec::new();
        {
            let mut stream = BitStreamWriter::new(&mut vector);
            write_header(&mut stream, BLF_VERSION);
            stream.write_bits(0, 1).unwrap();
            stream.write_bits(1, 1).unwrap();
            stream.write_bits(1, 2).unwrap();
            stream.write_bits(0, 2).unwrap();
            stream.write_bits(1, 1).unwrap();
            stream.write_bits(2, 2).unwrap();
            BitStreamWrite::flush(&mut stream).unwrap();
        }

        let mut input_stream = BinaryLddReader::new(&manager, BitStreamReader::new(&vector[..])).unwrap();
        let Err(error) = input_stream.read_ldd(&manager) else {
            panic!("reading a copy node must fail");
        };
        assert!(error.to_string().contains("copy node"), "unexpected error: {error}");
    }

    #[test]
    #[cfg_attr(miri, ignore)]
    fn test_binary_ldd_stream() {
        random_test(100, |rng| {
            let manager = oxidd::ldd::new_manager(LDD_NODE_CAPACITY, LDD_CACHE_CAPACITY, 1);
            manager.with_manager_exclusive(|m| {
                m.add_vars(10);
            });

            let input: Vec<_> = (0..20)
                .map(|_| {
                    let input = random_vector_set(rng, 32, 10, 10);
                    from_iter(&manager, input.iter())
                })
                .collect();

            let mut vector: Vec<u8> = Vec::new();
            let stream = BitStreamWriter::new(&mut vector);

            let mut output_stream = BinaryLddWriter::new(&manager, stream).unwrap();
            for term in &input {
                output_stream.write_ldd(term).unwrap();
            }
            drop(output_stream); // Explicitly drop to release the mutable borrow

            let mut input_stream = BinaryLddReader::new(&manager, BitStreamReader::new(&vector[..])).unwrap();
            for ldd in &input {
                assert!(
                    *ldd == input_stream.read_ldd(&manager).unwrap(),
                    "The read LDD must match the LDD that we have written"
                );
            }
        });
    }
}
