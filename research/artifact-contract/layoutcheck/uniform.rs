const _: () = assert!(core::mem::size_of::<[u32; 4]>() == 16);
const _: () = assert!(core::mem::align_of::<[u32; 4]>() == 4);
