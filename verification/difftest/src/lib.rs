//! Compares librlp with its Lean model and with EthLib, on the same inputs.
//!
//! [`Request`] is one line for `lean/.lake/build/bin/difftest`, together with the answer of librlp.
//! [`compare`] sends the lines and checks each field of what comes back. The fields are described in
//! `lean/DiffTest.lean`.

pub mod inputs;
pub mod types;

use std::io::{BufRead, BufReader, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::mpsc::sync_channel;

use librlp::{Header, RlpBuf, RlpEncode, RlpError, RlpRef};

/// A line for the Lean executable, and what librlp answers.
#[derive(Clone)]
pub struct Request {
    pub line: String,
    /// The fields that the Lean model must give. Empty if only EthLib answers.
    pub model: Vec<String>,
    /// The fields that EthLib must give.
    pub spec: Vec<String>,
}

impl Request {
    /// A request where the model and EthLib must give the same field.
    fn same(line: String, answer: String) -> Self {
        Self {
            line,
            model: vec![answer.clone()],
            spec: vec![answer],
        }
    }

    /// The same request without the Lean model, which is too slow for long inputs.
    pub fn without_model(self) -> Self {
        Self {
            line: format!("s {}", self.line),
            model: Vec::new(),
            spec: self.spec,
        }
    }
}

/// How the answers compared.
#[derive(Default)]
pub struct Report {
    pub requests: usize,
    /// Requests whose first field starts with `Err` or is `PANIC`.
    pub rejected: usize,
    pub mismatches: Vec<String>,
}

pub fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let digits = bytes.iter().flat_map(|b| [b >> 4, b & 15]);
    digits.map(|d| char::from(DIGITS[usize::from(d)])).collect()
}

pub fn unhex(text: &str) -> Vec<u8> {
    let text = text.strip_prefix("0x").unwrap_or(text);
    assert!(text.len().is_multiple_of(2), "odd hex: {text}");
    let byte = |i| u8::from_str_radix(&text[i..i + 2], 16).expect("hex");
    (0..text.len()).step_by(2).map(byte).collect()
}

/// An error, as `showErr` of `DiffTest.lean` writes it. The text of `Custom` is not compared.
pub fn error(e: &RlpError) -> String {
    match e {
        RlpError::InputTooShort => "InputTooShort".into(),
        RlpError::LeadingZero => "LeadingZero".into(),
        RlpError::NonCanonicalSize => "NonCanonicalSize".into(),
        RlpError::NonCanonicalSingleByte => "NonCanonicalSingleByte".into(),
        RlpError::Overflow => "Overflow".into(),
        RlpError::UnexpectedList => "UnexpectedList".into(),
        RlpError::UnexpectedString => "UnexpectedString".into(),
        RlpError::ListLengthMismatch { expected, got } => {
            format!("ListLengthMismatch({expected}, {got})")
        }
        RlpError::TrailingBytes { count } => format!("TrailingBytes({count})"),
        RlpError::PayloadTooLarge { size, max } => format!("PayloadTooLarge({size}, {max})"),
        RlpError::IndexOutOfBounds { index, count } => {
            format!("IndexOutOfBounds({index}, {count})")
        }
        RlpError::Custom(_) => "Custom".into(),
    }
}

fn result<T>(r: Result<T, RlpError>, show: impl FnOnce(T) -> String) -> String {
    match r {
        Ok(x) => format!("Ok({})", show(x)),
        Err(e) => format!("Err({})", error(&e)),
    }
}

/// `h`: `Header::decode`, and the number of bytes it leaves.
pub fn header(input: &[u8]) -> Request {
    let mut rest = input;
    let decoded = result(Header::decode(&mut rest), |h| {
        format!("{}, {}", h.list, h.payload_length)
    });
    Request::same(
        format!("h {}", hex(input)),
        format!("{decoded} {}", rest.len()),
    )
}

/// `l`: the header of a payload of `n` bytes.
pub fn length(list: bool, n: usize) -> Request {
    let mut out = [0xEE; 9];
    let len = Header {
        list,
        payload_length: n,
    }
    .encode_to(&mut out);
    assert_eq!(Header::list_header_len(n), len);
    assert_eq!(Header::string_header_len(n), len);
    if list {
        let mut vec = Vec::new();
        librlp::encode::write_list_header(n, &mut vec);
        assert_eq!(vec, out[..len]);
    }
    Request::same(format!("l {} {n}", u8::from(list)), hex(&out[..len]))
}

/// `r`: everything that `RlpRef` gives.
pub fn reference(input: &[u8]) -> Request {
    let show = |r: RlpRef| {
        // `raw` is private: it is what is left of the input without the bytes after the item.
        let mut raw = Vec::new();
        r.decode::<Raw>()
            .expect("a reference is one item")
            .0
            .clone_into(&mut raw);
        format!("{} {} {}", r.is_list(), hex(r.payload()), hex(&raw))
    };
    let answer = match RlpRef::new(input) {
        Err(e) => format!("Err({})", error(&e)),
        Ok(r) => {
            assert_eq!(r.is_bytes(), !r.is_list());
            let count = r.item_count();
            // The first items, the last one and the next.
            let indices = count.as_ref().map_or(vec![0, 1, 2], |&n| {
                (0..=n).filter(|&i| i < 8 || n < i + 2).collect()
            });
            let mut fields = vec![
                show(r),
                result(RlpRef::new_exact(input), show),
                result(r.as_bytes(), hex),
                result(count.clone(), |n| n.to_string()),
            ];
            fields.extend(indices.into_iter().map(|i| result(r.get(i), show)));
            if let Ok(n) = count {
                // The Lean model has no `items`, and `DiffTest.lean` does not run `iter`.
                assert_eq!(r.items().expect("a list").len(), n);
                assert_eq!(r.iter().expect("a list").filter(|i| i.is_ok()).count(), n);
            }
            fields.join("|")
        }
    };
    Request::same(format!("r {}", hex(input)), answer)
}

/// All the bytes of an item, whatever they are.
struct Raw(Vec<u8>);

impl librlp::RlpDecode for Raw {
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        Ok(Self(std::mem::take(buf).to_vec()))
    }
}

/// One call to an `RlpBuf`.
#[derive(Clone, Debug)]
pub enum Op {
    Begin,
    End,
    /// A byte string, through `RlpEncode`.
    Bytes(Vec<u8>),
    /// `put_u8`, of a byte that is an item.
    PutU8(u8),
    /// `put_bytes`, of items that are already encoded.
    PutBytes(Vec<u8>),
}

/// `b`: the output of an `RlpBuf` after some calls. It panics if a list is not closed, or if none is
/// open where one is closed.
pub fn program(ops: &[Op]) -> Request {
    let words = ops.iter().map(|op| match op {
        Op::Begin => " [".to_string(),
        Op::End => " ]".to_string(),
        Op::Bytes(b) => format!(" s{}", hex(b)),
        Op::PutU8(b) => format!(" u{}", hex(&[*b])),
        Op::PutBytes(b) => format!(" p{}", hex(b)),
    });
    let run = || {
        let mut buf = RlpBuf::new();
        for op in ops {
            match op {
                Op::Begin => buf.begin_list(),
                Op::End => buf.end_list(),
                Op::Bytes(b) => b.encode(&mut buf),
                Op::PutU8(b) => buf.put_u8(*b),
                Op::PutBytes(b) => buf.put_bytes(b),
            }
        }
        buf.finish()
    };
    let answer = catch_unwind(AssertUnwindSafe(run)).map_or("PANIC".into(), |out| hex(&out));
    Request::same(format!("b{}", words.collect::<String>()), answer)
}

fn executable() -> PathBuf {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../lean/.lake/build/bin/difftest");
    assert!(path.exists(), "run `lake build difftest` in ../lean first");
    path
}

/// The differences between `answer` and what `request` expects, if any.
fn difference(request: &Request, answer: &str) -> Option<String> {
    let fields: Vec<&str> = answer.split('\t').collect();
    let expected = request.model.len() + request.spec.len();
    let (model, spec) = fields.split_at(request.model.len().min(fields.len()));
    if fields.len() == expected && model == request.model && spec == request.spec {
        return None;
    }
    Some(format!(
        "input:  {}\nlibrlp: {:?} (EthLib must give {:?})\nmodel:  {model:?}\nEthLib: {spec:?}",
        request.line, request.model, request.spec
    ))
}

/// The length of the lines that a process gets at a time, unless one line is longer.
const BATCH: usize = 1 << 16;

/// Sends every request to Lean and compares the answers. Several processes share the work, on half
/// of the processors.
pub fn compare(requests: impl Iterator<Item = Request>) -> Report {
    let cores = std::thread::available_parallelism().map_or(1, |n| usize::from(n).div_ceil(2));
    let report = Mutex::new(Report::default());
    let (send, receive) = sync_channel::<Vec<Request>>(cores);
    let receive = Mutex::new(receive);
    std::thread::scope(|scope| {
        for _ in 0..cores {
            scope.spawn(|| {
                let mut lean = Command::new(executable())
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .spawn()
                    .expect("cannot run the Lean executable");
                let mut stdin = lean.stdin.take().expect("piped");
                let mut stdout = BufReader::new(lean.stdout.take().expect("piped"));
                loop {
                    let next = receive.lock().expect("no panic").recv();
                    let Ok(batch) = next else { break };
                    let lines: String = batch.iter().flat_map(|r| [&r.line, "\n"]).collect();
                    std::thread::scope(|io| {
                        // In another thread, so that neither side waits for the other to read.
                        let stdin = &mut stdin;
                        io.spawn(move || {
                            stdin.write_all(lines.as_bytes()).expect("Lean stopped");
                            stdin.flush().expect("Lean stopped");
                        });
                        let mut done = Report::default();
                        for request in &batch {
                            let mut answer = String::new();
                            stdout.read_line(&mut answer).expect("Lean stopped");
                            let answer = answer.trim_end_matches('\n');
                            done.requests += 1;
                            let first = &request.spec[0];
                            done.rejected +=
                                usize::from(first.starts_with("Err") || first == "PANIC");
                            done.mismatches.extend(difference(request, answer));
                        }
                        let mut report = report.lock().expect("no panic");
                        report.requests += done.requests;
                        report.rejected += done.rejected;
                        report.mismatches.extend(done.mismatches);
                    });
                }
                drop(stdin);
                assert!(lean.wait().expect("Lean stopped").success());
            });
        }
        let (mut batch, mut len) = (Vec::new(), 0);
        for request in requests {
            if len + request.line.len() > BATCH {
                send.send(std::mem::take(&mut batch))
                    .expect("a worker stopped");
                len = 0;
            }
            len += request.line.len();
            batch.push(request);
        }
        send.send(batch).expect("a worker stopped");
        drop(send);
    });
    report.into_inner().expect("no panic")
}
