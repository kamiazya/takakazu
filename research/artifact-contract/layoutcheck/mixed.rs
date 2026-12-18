pub struct M { pub a: u8, pub b: u32, pub c: u8 }
const _: () = assert!(core::mem::size_of::<M>() == 12);
