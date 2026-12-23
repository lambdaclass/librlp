//! librlp, its Lean model and EthLib on the same inputs. See `src/lib.rs`.
//!
//! Every test prints how many inputs it compared and how many of them librlp rejected.

use std::panic;
use std::time::Instant;

use librlp::verif_example::OptionalTrailing;
use librlp_difftest::inputs::{self, Rng, SPECIAL};
use librlp_difftest::types::{self, Ty};
use librlp_difftest::{Op, Report, Request, compare, header, length, program, reference, unhex};
use serde_json::{Map, Value};

/// Compares and prints the result. Fails on a mismatch, or on fewer requests than `least`.
fn check(name: &str, least: usize, requests: impl Iterator<Item = Request>) -> Report {
    let start = Instant::now();
    let report = compare(requests);
    println!(
        "{name}: {} inputs, {} rejected by librlp, {} mismatches, {:.1?}",
        report.requests,
        report.rejected,
        report.mismatches.len(),
        start.elapsed()
    );
    for mismatch in report.mismatches.iter().take(20) {
        // The start of each line: an input can be long.
        let lines = mismatch
            .lines()
            .map(|l| l.chars().take(500).collect::<String>());
        println!("{}\n", lines.collect::<Vec<_>>().join("\n"));
    }
    assert!(
        report.mismatches.is_empty(),
        "{name}: see the mismatches above"
    );
    assert!(
        report.requests >= least,
        "{name}: only {} inputs",
        report.requests
    );
    report
}

/// Every input of up to two bytes.
fn short_inputs() -> impl Iterator<Item = Vec<u8>> {
    let one = (0..=0xFF).map(|a| vec![a]);
    let two = (0..=0xFFFF_u16).map(|ab| ab.to_be_bytes().to_vec());
    std::iter::once(Vec::new()).chain(one).chain(two)
}

/// An input for a header, a reference and every type.
fn everything<'a>(types: &'a [Ty], input: &'a [u8]) -> impl Iterator<Item = Request> + 'a {
    let typed = types.iter().map(move |t| t.request(input));
    [header(input), reference(input)].into_iter().chain(typed)
}

#[test]
fn every_input_of_up_to_two_bytes() {
    let types = types::all();
    let inputs: Vec<_> = short_inputs().collect();
    let requests = inputs.iter().flat_map(|input| everything(&types, input));
    let report = check("inputs of up to 2 bytes", 65_793 * 40, requests);
    assert!(report.rejected > 0 && report.rejected < report.requests);
}

/// Every string of three or four bytes that sit next to a limit of the format.
#[test]
fn every_short_input_of_special_bytes() {
    let requests = (3..=4).flat_map(|len| {
        (0..SPECIAL.len().pow(len)).flat_map(move |mut n| {
            let mut input = Vec::new();
            for _ in 0..len {
                input.push(SPECIAL[n % SPECIAL.len()]);
                n /= SPECIAL.len();
            }
            [header(&input), reference(&input)]
        })
    });
    check("3 and 4 special bytes", 336_000, requests);
}

/// Every way to write each length, with a payload that is right or off by one. The payload is many
/// items, or a byte string that fills it.
fn inputs_of_lengths(lengths: &[usize]) -> Vec<Vec<u8>> {
    let mut inputs = Vec::new();
    for (&len, offset) in lengths.iter().flat_map(|len| [(len, 0x80), (len, 0xC0)]) {
        let digits = inputs::long_header(offset, len, 0).len() - 1;
        let mut headers = vec![inputs::header(offset, len, 0)];
        headers.extend((0..=8 - digits).map(|zeros| inputs::long_header(offset, len, zeros)));
        for header in headers {
            for fill in [vec![0x05; len], vec![0x80; len], inputs::one_string(len)] {
                for payload in [len.saturating_sub(1), len, len + 1] {
                    let mut input = [&header[..], &fill].concat();
                    input.resize(header.len() + payload, 0);
                    inputs.push(input);
                }
            }
        }
    }
    inputs.sort();
    inputs.dedup();
    inputs
}

#[test]
fn lengths_around_every_limit() {
    let types = types::all();
    let mut inputs = inputs_of_lengths(&[0, 1, 2, 54, 55, 56, 57, 254, 255, 256, 257, 1024]);
    // The Lean model takes too long on lists of a thousand items.
    inputs.retain(|input| input.len() < 1000 || input[input.len() - 2] == 0xFE);
    let requests = inputs.iter().flat_map(|input| everything(&types, input));
    check("lengths around every limit", 40_000, requests);
}

/// At 65536 bytes the length takes a third byte. The Lean model of `Header::decode` runs on the
/// canonical inputs, and only EthLib on the rest.
#[test]
fn lengths_around_64_kib() {
    let types = types::all();
    let string = types.iter().find(|t| t.name == "string").expect("a type");
    let mut requests = Vec::new();
    for len in [65_535, 65_536] {
        for offset in [0x80, 0xC0] {
            let input = [inputs::header(offset, len, 0), inputs::one_string(len)].concat();
            requests.extend([header(&input), header(&input[..input.len() - 1])]);
        }
    }
    for input in inputs_of_lengths(&[65_535, 65_536]) {
        requests.push(header(&input).without_model());
        requests.push(string.request(&input).without_model());
        // `get` of every item takes quadratic time, so not for a list of 65535 items.
        if input[input.len() - 2] == 0xFE {
            requests.push(reference(&input).without_model());
        }
    }
    check("lengths around 64 KiB", 200, requests.into_iter());
}

/// Headers alone, with lengths that no input could hold.
#[test]
fn headers_of_every_size() {
    let mut lengths = vec![0, usize::MAX, 1 << 30, (1 << 30) + 1];
    for bits in 0..usize::BITS {
        let n = 1 << bits;
        lengths.extend([n - 1, n, n + 1, n | n >> 1]);
    }
    let mut rng = Rng(1);
    lengths.extend((0..20_000).map(|_| rng.draw() as usize >> rng.below(64)));
    let requests = lengths.iter().flat_map(|&n| {
        let input = inputs::long_header(0x80, n, 0);
        let list = inputs::long_header(0xC0, n, 0);
        [
            length(false, n),
            length(true, n),
            header(&input),
            header(&list),
        ]
    });
    check("headers of every size", 80_000, requests);
}

/// The encodings of random values of every type, and changes to them.
#[test]
fn random_values_and_their_mutations() {
    let types = types::all();
    let requests = types.iter().enumerate().flat_map(|(i, ty)| {
        let mut rng = Rng(i as u64 + 100);
        (0..400).flat_map(move |_| {
            let encoding = ty.sample(&mut rng);
            let inputs = inputs::mutations(&encoding, &mut rng);
            inputs
                .into_iter()
                .flat_map(|input| [ty.request(&input), header(&input)])
        })
    });
    let report = check("random values and mutations", 240_000, requests);
    // At least the unchanged encodings are accepted.
    assert!(report.requests - report.rejected > 400 * types.len());
}

/// Random trees of items, and changes to them, as lazy references and as every type.
#[test]
fn random_items_and_their_mutations() {
    let types = types::all();
    let mut rng = Rng(2);
    let requests = (0..6000).flat_map(|i| {
        let item = inputs::item(&mut rng, 4);
        let inputs = inputs::mutations(&item, &mut rng);
        let ty = &types[i % types.len()];
        inputs
            .into_iter()
            .flat_map(move |input| [reference(&input), ty.request(&input)])
    });
    check("random items and mutations", 96_000, requests);
}

/// Every program of up to seven calls, balanced or not, and random ones with long payloads.
#[test]
fn buffer_programs() {
    // The calls that panic would each print a message.
    panic::set_hook(Box::new(|_| {}));
    let calls = [Op::Begin, Op::End, Op::Bytes(vec![1, 2]), Op::PutU8(5)];
    let every = (0..=7_u32).flat_map(|len| {
        let calls = &calls;
        (0..calls.len().pow(len)).map(move |mut n| {
            let mut ops = Vec::new();
            for _ in 0..len {
                ops.push(calls[n % calls.len()].clone());
                n /= calls.len();
            }
            program(&ops)
        })
    });
    let mut rng = Rng(3);
    let random = (0..5000).map(|_| {
        let (mut ops, mut open) = (Vec::new(), 0);
        for _ in 0..rng.below(40) {
            match rng.below(6) {
                0 | 1 => (ops.push(Op::Begin), open += 1).1,
                2 if open > 0 => (ops.push(Op::End), open -= 1).1,
                3 => ops.push(Op::PutU8(rng.byte() & 0x7F)),
                4 => ops.push(Op::PutBytes(inputs::item(&mut rng, 2))),
                _ => {
                    let len = if rng.below(6) == 0 {
                        rng.length()
                    } else {
                        rng.below(60)
                    };
                    ops.push(Op::Bytes(rng.bytes(len)));
                }
            }
        }
        ops.extend(vec![Op::End; open]);
        program(&ops)
    });
    let report = check("buffer programs", 26_000, every.chain(random));
    let _ = panic::take_hook();
    assert!(report.rejected > 0, "no program panicked");
}

/// Values that no encoding decodes to: a present field with the empty byte string as its item,
/// before another present field.
#[test]
fn values_that_do_not_come_from_decoding() {
    let mut rng = Rng(4);
    let numbers = [
        None,
        Some(0),
        Some(1),
        Some(0x7F),
        Some(0x80),
        Some(u64::MAX),
    ];
    let roots = [None, Some([0; 32]), Some([0xFF; 32])];
    let mut requests: Vec<_> = numbers.into_iter().map(types::option).collect();
    for base_fee in numbers {
        for withdrawals_root in roots {
            for number in [0, 1, rng.draw()] {
                requests.push(types::trailing(&OptionalTrailing {
                    number,
                    base_fee,
                    withdrawals_root,
                }));
            }
        }
    }
    check(
        "values that do not come from decoding",
        60,
        requests.into_iter(),
    );
}

fn vectors(json: &str) -> Map<String, Value> {
    serde_json::from_str(json).expect("the vectors are JSON")
}

/// The vectors of `ethereum/tests`, for every type. The tests of librlp check their results: here
/// the Lean model and EthLib must agree with it.
#[test]
fn official_vectors() {
    let types = types::all();
    let mut inputs = Vec::new();
    for (json, field) in [
        (
            include_str!("../../../crates/librlp/tests/vectors/rlptest.json"),
            "out",
        ),
        (
            include_str!("../../../crates/librlp/tests/vectors/invalidRLPTest.json"),
            "out",
        ),
        (
            include_str!("../../../crates/librlp/tests/vectors/example.json"),
            "out",
        ),
        (
            include_str!("../../../crates/librlp/tests/vectors/ttWrongRLP.json"),
            "txbytes",
        ),
    ] {
        let cases = vectors(json);
        inputs.extend(
            cases
                .values()
                .map(|case| unhex(case[field].as_str().expect("hex"))),
        );
    }
    assert_eq!(inputs.len(), 28 + 26 + 1 + 59);
    let requests = inputs.iter().flat_map(|input| everything(&types, input));
    check("official vectors", 114 * 40, requests);
}

/// A wrong answer from any of the three is reported.
#[test]
fn a_wrong_answer_is_a_mismatch() {
    let types = types::all();
    let right = |name: &str, input: &[u8]| {
        let ty = types.iter().find(|t| t.name == name).expect("a type");
        ty.request(input)
    };
    let request = right("u64", &[0x82, 0x04, 0x00]);
    assert_eq!(
        compare(std::iter::once(request.clone())).mismatches.len(),
        0
    );
    for i in 0..3 {
        let mut wrong = request.clone();
        wrong.model[i].push('0');
        assert_eq!(compare(std::iter::once(wrong)).mismatches.len(), 1);
        let mut wrong = request.clone();
        wrong.spec[i].push('0');
        assert_eq!(compare(std::iter::once(wrong)).mismatches.len(), 1);
    }
    // The answer to another input.
    let mut other = right("u64", &[0x81, 0x04]);
    other.line = request.line;
    assert_eq!(compare(std::iter::once(other)).mismatches.len(), 1);
}
