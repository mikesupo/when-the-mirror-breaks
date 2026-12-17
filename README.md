# When the Mirror Breaks

[Michael S. Moniz](https://orcid.org/0009-0002-7869-5183) · Solo Artificial Intelligence Laboratory (S.A.I.L.)

**Preprint v1.0 · 16 December 2026 · Not peer reviewed**

[Zenodo DOI 10.5281/zenodo.25314572](https://doi.org/10.5281/zenodo.25314572) · [Paper (PDF)](SAIL_When_the_Mirror_Breaks_v1_0.pdf) · [Try the mirror](https://suposystem.ai/research/when-the-mirror-breaks/#mirror-lab) · [Proofs and source (ZIP)](SAIL_When_the_Mirror_Breaks_Proofs_v1_0.zip)

Two permutations of the same list **interlace** if their running totals alternate strictly until the last step, when they tie. A **mirror** is an interlacing pair in which one row is the reverse of the other. Whenever an interlacing exists, must some mirror also exist?

**Yes through eight entries. At nine, the answer can be no.** More generally, suppose the minimum occurs $m$ times in a list of $k$ positive lengths. If the list interlaces but has no mirror, then $m \ge 2$ and $k \ge m+7$. For every $m \ge 2$ there is an example with exactly seven longer entries. Count entries before doubling, including repetitions.

## A nine-entry example

| Playing order | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 14 | 19 | 14 | 14 | 2 | 2 | 24 | 12 | 29 |
| B | 29 | 12 | 19 | 2 | 2 | 14 | 14 | 24 | 14 |
| Running total of A | 14 | 33 | 47 | 61 | 63 | 65 | 89 | 101 | 130 |
| Running total of B | 29 | 41 | 60 | 62 | 64 | 78 | 92 | 116 | 130 |

Read the totals down each column, then move right. They alternate until both reach 130. Now replace B with the reverse of A. The third total of B becomes 65, already larger than the next total of A, which is 61. That particular mirror fails. Section 3 of the [paper](SAIL_When_the_Mirror_Breaks_v1_0.pdf) proves that **no** order of this list gives a mirror.

A second family has exactly 32 ordered interlacing pairs, or 16 uncolored weighted paths up to reversal. Every pair differs in four places when one row is read backward. Even the closest pair requires two swaps.

## Reproduce the checks

Use Python 3.10 or later and Lean 4.19.0 with its standard library. From the repository root run

```sh
cd proofs
python -I -X utf8 replay.py --lean
```

Use `python3` where appropriate. The driver verifies the SHA-256 manifest, runs independent finite checks, builds ten proof modules in a temporary directory and checks 50 theorem declarations for axiom dependencies. Omit `--lean` for the Python checks alone. To reproduce the separate bounded search, run `python -I -X utf8 crosscheck.py --wide` inside `proofs/`.

| Claim | Where to look |
| --- | --- |
| Integer threshold of nine | [Nine.exactBoundary](proofs/MirrorNine.lean) |
| Minimum multiplicity and seven longer entries | [Nine.necessaryBounds](proofs/MinimumCount.lean) |
| Sharpness at every allowed multiplicity | [Nine.sharpForEveryMultiplicity](proofs/SevenLonger.lean) |
| Mirrored heads and the one-copy test | [Nine.oneIff](proofs/OneCopy.lean) |
| Second family interlaces without a mirror | [Nine.family24](proofs/TwentyFour.lean) |
| Finite path and swap checks | [pathcheck.py](proofs/pathcheck.py) and [results](proofs/paths.log) |

Lean uses the mirrored-head definition. The paper proves its connection to literal reversal and gives the real-length argument, exact enumeration and swap counts by hand. The smallest possible maximum of 24 for a nine-entry positive integer example is a finite computation. Section 7 describes the formal scope, AI assistance and internal review.

[Replay guide](proofs/README.txt) · [Build log](proofs/run.log) · [Manifest](proofs/SHA256SUMS.txt) · [Manuscript source](proofs/SAIL_When_the_Mirror_Breaks_v1_0.txt)

## Related work

[The last reversal with unary lengths](https://github.com/mikesupo/last-reversal-unary-lengths) studies the complexity of attaining the reversal bound. [The Minimum Separating Length Is Eight](https://github.com/mikesupo/minimum-separating-length) separates free ordering from interlacing. This paper separates interlacing from mirror symmetry. Section 1.1 discusses the path construction of [Bar-Noy, Böhnlein, Peleg and Rawitz](https://doi.org/10.46298/dmtcs.15158).

## Cite and reuse

Moniz, M. S. (2026). *When the Mirror Breaks* (Version 1.0) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.25314572

The manuscript and non-code research materials use [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). Lean and Python sources use the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff).
