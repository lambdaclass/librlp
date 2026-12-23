use alloc::string::String;
use core::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RlpError {
    InputTooShort,
    LeadingZero,
    NonCanonicalSize,
    NonCanonicalSingleByte,
    Overflow,
    UnexpectedList,
    UnexpectedString,
    ListLengthMismatch { expected: usize, got: usize },
    TrailingBytes { count: usize },
    PayloadTooLarge { size: usize, max: usize },
    IndexOutOfBounds { index: usize, count: usize },
    Custom(String),
}

impl fmt::Display for RlpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InputTooShort => write!(f, "input too short"),
            Self::LeadingZero => write!(f, "non-canonical leading zero"),
            Self::NonCanonicalSize => write!(f, "non-canonical size encoding"),
            Self::NonCanonicalSingleByte => {
                write!(f, "non-canonical single byte encoding")
            }
            Self::Overflow => write!(f, "integer overflow"),
            Self::UnexpectedList => write!(f, "expected string, got list"),
            Self::UnexpectedString => write!(f, "expected list, got string"),
            Self::ListLengthMismatch { expected, got } => {
                write!(
                    f,
                    "list length mismatch: expected {expected} bytes, got {got}"
                )
            }
            Self::TrailingBytes { count } => {
                write!(f, "{count} trailing bytes after the item")
            }
            Self::PayloadTooLarge { size, max } => {
                write!(f, "payload too large: {size} bytes exceeds max {max}")
            }
            Self::IndexOutOfBounds { index, count } => {
                write!(f, "index {index} out of bounds for {count} items")
            }
            Self::Custom(msg) => write!(f, "{msg}"),
        }
    }
}

#[cfg(feature = "std")]
impl std::error::Error for RlpError {}
