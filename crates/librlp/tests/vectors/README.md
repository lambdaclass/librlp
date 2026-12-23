# Official RLP test vectors

Source: [`ethereum/tests`](https://github.com/ethereum/tests) at commit
`c67e485ff8b5be9abc8ad15345ec21aa22e290d9`.

| File | Origin | Content |
|---|---|---|
| `rlptest.json` | `RLPTests/rlptest.json`, unchanged | 28 items and their encodings |
| `invalidRLPTest.json` | `RLPTests/invalidRLPTest.json`, unchanged | 26 byte strings that encode no item |
| `example.json` | `RLPTests/RandomRLPTests/example.json`, unchanged | 1 byte string that must decode |
| `ttWrongRLP.json` | the 59 files of `TransactionTests/ttWrongRLP/`, condensed | transactions that a client must reject, and why |

`ttWrongRLP.json` keeps the bytes and the exceptions of each transaction. From
`TransactionTests/ttWrongRLP/`, this command rebuilds it:

```sh
jq -s 'map(to_entries[] | {key, value: {txbytes: .value.txbytes, exceptions: ([.value.result[]?.exception // "none"] | unique)}}) | sort_by(.key) | from_entries' *.json
```

`shasum -a 256 -c SHA256SUMS` checks the files.

## License

The vectors are distributed under the MIT License:

```text
Copyright 2014-2025 Ethereum Foundation

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
```
