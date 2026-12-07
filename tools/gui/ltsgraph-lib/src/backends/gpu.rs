//! The wgpu setup and texture readback shared by the GPU backends.

use merc_utilities::MercError;

/// The wgpu device and queue used by the GPU backends.
#[derive(Clone)]
pub struct GpuContext {
    pub device: wgpu::Device,
    pub queue: wgpu::Queue,
}

impl GpuContext {
    /// Initializes wgpu with the default adapter, this blocks until the device is available.
    pub fn new() -> Result<GpuContext, MercError> {
        pollster::block_on(Self::new_async())
    }

    async fn new_async() -> Result<GpuContext, MercError> {
        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
        let adapter = instance
            .request_adapter(&wgpu::RequestAdapterOptions::default())
            .await
            .map_err(|e| MercError::from(format!("Cannot find a suitable adapter: {e}")))?;

        // The vello compute shaders crash with an access violation on the DirectX 12 software rasterizer (WARP),
        // which is the only adapter available on machines without a GPU, such as the Windows CI runners.
        let info = adapter.get_info();
        if info.backend == wgpu::Backend::Dx12 && info.device_type == wgpu::DeviceType::Cpu {
            return Err(MercError::from(format!(
                "The software adapter '{}' is not supported, use a CPU based renderer instead",
                info.name
            )));
        }

        // The vello compute pipeline needs more resources than the conservative default limits provide.
        let (device, queue) = adapter
            .request_device(&wgpu::DeviceDescriptor {
                required_limits: adapter.limits(),
                ..Default::default()
            })
            .await
            .map_err(|e| MercError::from(format!("Failed to create device: {e}")))?;

        Ok(GpuContext { device, queue })
    }
}

/// A render target texture together with the buffer and pixels to read it back to the CPU.
pub(super) struct ReadbackTarget {
    format: wgpu::TextureFormat,
    usage: wgpu::TextureUsages,
    texture: wgpu::Texture,
    buffer: wgpu::Buffer,
    /// The tightly packed RGBA8 pixels of the last read back.
    pixels: Vec<u8>,
}

impl ReadbackTarget {
    /// Creates a target for textures of the given format, the usage is extended with `COPY_SRC`.
    pub(super) fn new(device: &wgpu::Device, format: wgpu::TextureFormat, usage: wgpu::TextureUsages) -> Self {
        let usage = usage | wgpu::TextureUsages::COPY_SRC;
        ReadbackTarget {
            format,
            usage,
            texture: create_texture(device, format, usage, 1, 1),
            buffer: create_buffer(device, 1, 1),
            pixels: Vec::new(),
        }
    }

    /// Returns the texture, recreated when its size differs from the given size.
    pub(super) fn texture(&mut self, device: &wgpu::Device, width: u32, height: u32) -> &wgpu::Texture {
        if self.texture.width() != width || self.texture.height() != height {
            self.texture = create_texture(device, self.format, self.usage, width, height);
            self.buffer = create_buffer(device, width, height);
        }
        &self.texture
    }

    /// Submits the given commands, copies the texture to the CPU and returns its pixels.
    pub(super) fn read(&mut self, gpu: &GpuContext, commands: Option<wgpu::CommandBuffer>) -> Result<&[u8], MercError> {
        let (width, height) = (self.texture.width(), self.texture.height());
        let padded_bytes_per_row = align_up(width, wgpu::COPY_BYTES_PER_ROW_ALIGNMENT) * 4;

        let mut encoder = gpu.device.create_command_encoder(&wgpu::CommandEncoderDescriptor {
            label: Some("ltsgraph readback encoder"),
        });
        encoder.copy_texture_to_buffer(
            self.texture.as_image_copy(),
            wgpu::TexelCopyBufferInfo {
                buffer: &self.buffer,
                layout: wgpu::TexelCopyBufferLayout {
                    offset: 0,
                    bytes_per_row: Some(padded_bytes_per_row),
                    rows_per_image: Some(height),
                },
            },
            wgpu::Extent3d {
                width,
                height,
                depth_or_array_layers: 1,
            },
        );
        gpu.queue.submit(commands.into_iter().chain([encoder.finish()]));

        // Wait for the buffer to be mapped.
        let (sender, receiver) = std::sync::mpsc::channel();
        let slice = self.buffer.slice(..);
        slice.map_async(wgpu::MapMode::Read, move |result| {
            let _ = sender.send(result);
        });
        gpu.device.poll(wgpu::PollType::Wait {
            submission_index: None,
            timeout: None,
        })?;
        receiver
            .recv()
            .map_err(|_| "The buffer mapping was never completed")??;

        {
            let mapped = slice.get_mapped_range()?;
            repack_padded_rows(&mapped, width, height, &mut self.pixels);
        }
        self.buffer.unmap();

        Ok(&self.pixels)
    }
}

/// Aligns a number up to the next multiple of the given alignment.
const fn align_up(num: u32, align: u32) -> u32 {
    ((num) + ((align) - 1)) & !((align) - 1)
}

/// Repacks a GPU readback buffer whose rows are padded to `COPY_BYTES_PER_ROW_ALIGNMENT` into a
/// tightly packed `width * height * 4` RGBA8 buffer, dropping the per-row padding.
fn repack_padded_rows(mapped: &[u8], width: u32, height: u32, packed: &mut Vec<u8>) {
    let padded_bytes_per_row = (align_up(width, wgpu::COPY_BYTES_PER_ROW_ALIGNMENT) * 4) as usize;
    let row_bytes = (width * 4) as usize;

    packed.clear();
    for row in mapped.chunks(padded_bytes_per_row).take(height as usize) {
        packed.extend_from_slice(&row[..row_bytes]);
    }
}

fn create_texture(
    device: &wgpu::Device,
    format: wgpu::TextureFormat,
    usage: wgpu::TextureUsages,
    width: u32,
    height: u32,
) -> wgpu::Texture {
    device.create_texture(&wgpu::TextureDescriptor {
        label: Some("ltsgraph canvas texture"),
        size: wgpu::Extent3d {
            width,
            height,
            depth_or_array_layers: 1,
        },
        mip_level_count: 1,
        sample_count: 1,
        dimension: wgpu::TextureDimension::D2,
        format,
        usage,
        view_formats: &[],
    })
}

fn create_buffer(device: &wgpu::Device, width: u32, height: u32) -> wgpu::Buffer {
    device.create_buffer(&wgpu::BufferDescriptor {
        label: Some("ltsgraph canvas buffer"),
        size: (align_up(width, wgpu::COPY_BYTES_PER_ROW_ALIGNMENT) * height * 4) as u64,
        usage: wgpu::BufferUsages::COPY_DST | wgpu::BufferUsages::MAP_READ,
        mapped_at_creation: false,
    })
}

#[cfg(test)]
mod tests {
    use super::align_up;
    use super::repack_padded_rows;

    #[test]
    fn test_repack_padded_rows_strips_padding() {
        // A width of 2 pixels (8 bytes/row) is padded up to COPY_BYTES_PER_ROW_ALIGNMENT, so the
        // mapped buffer has padding after each row. Repacking must drop that padding row-by-row
        // rather than reading the buffer as if it were tightly packed (which would skew the image).
        let width = 2;
        let height = 3;
        let padded_bytes_per_row = (align_up(width, wgpu::COPY_BYTES_PER_ROW_ALIGNMENT) * 4) as usize;
        let row_bytes = (width * 4) as usize;

        // Mark the real pixel bytes of every row with a per-row tag and leave the padding as 0xFF
        // so a stride mistake would be visible in the output.
        let mut mapped = vec![0xFFu8; padded_bytes_per_row * height as usize];
        for y in 0..height as usize {
            for (i, byte) in mapped[y * padded_bytes_per_row..y * padded_bytes_per_row + row_bytes]
                .iter_mut()
                .enumerate()
            {
                *byte = (y * 10 + i) as u8;
            }
        }

        let mut packed = Vec::new();
        repack_padded_rows(&mapped, width, height, &mut packed);

        assert_eq!(packed.len(), row_bytes * height as usize);
        for y in 0..height as usize {
            for i in 0..row_bytes {
                assert_eq!(
                    packed[y * row_bytes + i],
                    (y * 10 + i) as u8,
                    "row {y} byte {i} mismatch"
                );
            }
        }
    }
}
