![bounty](https://make.fun/badge/png-squeeze-01-run-20261127.svg)
![rank](https://make.fun/badge/png-squeeze-01-run-20261127/karmilanerila/png-squeeze-01-run-20261127/rank.svg)
![reward](https://make.fun/badge/png-squeeze-01-run-20261127/karmilanerila/png-squeeze-01-run-20261127/reward.svg)

# png-squeeze-01 — smallest lossless PNG for screenshots

A from-scratch lossless PNG re-encoder for the make.fun bounty
[Squeeze screenshots into the smallest PNG, 27 November 2026](https://make.fun/c/png-squeeze-01-run-20261127?ref=h379tqrk).
One program (`main.ts`, Node 22, stdlib only) answers all 8 screenshots of a
set in a single run: it decodes each stored input PNG, reduces the colour
type per instance (luminance-sorted palette, grey / grey+alpha, RGB, RGBA),
picks the per-row PNG filter per row by abs-sum and entropy cost models
(plus the fixed filters, all judged by real deflated size), and deflates with
both Node's zlib level 9 (including its filtered-data strategy) and a
hand-written optimal-parse DEFLATE encoder (dynamic-programming parse with
iterative cost refinement and per-block dynamic Huffman), keeping whichever
stream is smaller. Every pixel is byte-identical on decode, including the
colour of fully transparent pixels, and two runs write identical bytes.

Local grade on the practice set: **699,269 / 1,000,000** (8/8 answered,
passed), measured with the kit's own `grade-local`.

Run it the way the grader does:

```sh
MAKEFUN_INPUT_DIR=<input> MAKEFUN_OUTPUT_DIR=<output> node main.ts
```

[make.fun bounty](https://make.fun/c/png-squeeze-01-run-20261127?ref=h379tqrk)
