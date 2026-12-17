When the Mirror Breaks
Michael S. Moniz · Solo Artificial Intelligence Laboratory (S.A.I.L.)
Preprint v1.0 · 16 December 2026 · Not peer reviewed
https://doi.org/10.5281/zenodo.25314572
https://orcid.org/0009-0002-7869-5183

Read SAIL_When_the_Mirror_Breaks_v1_0.pdf first. Section 7 separates
the Lean proofs, written arguments and finite searches. The accompanying
TXT is the typesetting source. LICENSE and NOTICE specify terms by file.
The appendix in MinimumCount.lean reports its own theorem and axioms.
The replay verifies those alongside the 49 reports from AuditNine.lean.

REPLAY
Extract the entire archive. Open a terminal in the folder containing this file.
Use Python 3.10+ and Lean 4.19.0 with its standard library. No Mathlib required.
For the independent checks only, run

    python -I -X utf8 replay.py

For all independent checks and a fresh Lean build, run

    python -I -X utf8 replay.py --lean

An explicit executable path can follow --lean. Use python3 if appropriate.
The driver checks the SHA-256 manifest and builds in a new temporary
directory. It compiles three imported and seven new proof modules, then
checks the axiom reports for all 50 new theorem declarations. No new
axioms are allowed beyond propext, Classical.choice and Quot.sound.
The two Python checks of nonexistence use exhaustive multiset permutations
at m = 2 and dynamic programming for m = 2 through 10. The finite tests
supplement the universal Lean proof. 
The replay runs crosscheck.py --pairs to compare the full set of
32 ordered value pairs against the enumeration in sections 5 and 6.
It then runs pathcheck.py for both families at m = 2, 3, 4, checking
reversal, mismatches and swap counts. See paths.log for the 16 path
representatives at m = 2 for the second family. These are finite checks.

For the separate bounded integer search in section 7, run

    python -I -X utf8 crosscheck.py --wide

Omit --wide to stop at maximum 24. The longer check includes the d = 2
extension through 32. See extra.log for its output.
The Windows log run.log records the proof build before packaging.
The log extra.log records the separate extended search.
Use replay.py --lean for the current checks.

READ THE CLAIMS
MirrorBound.lean defines Nine.Mirror in the earlier mirrored-head sense
and gives Nine.iffEight for 2 through 8 walls. A degenerate list of zero
or one walls is deliberately outside the original positive-head definition.
OneCopy.lean proves Nine.oneIff by translating between a disjoint pair
of heads and a successful positive path on one copy.
NoMirror.lean proves Nine.noOne and Nine.noMirror using a kernel-checked
finite search on seven fixed longer entries and a uniform argument for 2s.
MirrorNine.lean proves Nine.works, Nine.family and Nine.exactBoundary.
Here n counts EXTRA copies of 2. In the manuscript m = n+2.
SevenLonger.lean proves the bound given m >= 2 and sharpness for each
such m. See Nine.sevenLonger and Nine.sharpForEveryMultiplicity.
MinimumCount.lean derives m >= 2 and k >= m + 7 for any positive integer
list of length at least two that interlaces but admits no mirror. The proof
requires d to be a minimum present in the list. No count is assumed.
TwentyFour.lean proves Nine.family24 for the second family, including
interlacing and nonexistence of a mirror for every n = m - 2.
AuditNine.lean prints the core statements and axiom reports.

The link from one copy to literal reversal, path correspondence, modular
arguments, real-length proof, reduction in section 4, exact count and swap
arguments in sections 5 and 6 are written proofs. The finite bounds in section 7 are computational. The question about
at most four mismatches for every qualifying list at length nine is open.
The sharpness claim concerns existence of at least one list for each allowed size. It does not say that every
list of that size has the property. No literature priority claim is made.

PROVENANCE
Astra (ChatGPT) developed the argument, new formalization, draft and
checks under Michael S. Moniz's research direction. Claude corrected the
section 4 count and discovered the second list, its obstruction to one
swap and the minimum maximum during internal review. Astra extended
the counting and two-swap argument to all multiplicities m >= 2.
Interlacing.lean and CommonMiddle.lean are from The last reversal with unary lengths
(https://doi.org/10.5281/zenodo.25220878). NearTie.lean is Claude's
module from The Minimum Separating Length Is Eight
(https://doi.org/10.5281/zenodo.25287820). The three imported files
are unchanged. Four short-tie lemmas in MirrorBound.lean adapt the
corresponding code from NearTie.lean to return a mirror witness.
See the imported LICENSE and notices under prior/.

The accompanying plain text is the manuscript source.
To rebuild its PDF, use draw.py with ReportLab
4.4.9, Cambria, Calibri and Consolas on Windows in a separate copy.
