# binary-qecc-grassl-5cells-lean4 (v1)

**No `[[n, n−9, 4]]` qubit stabilizer code exists for `n = 34, 35, 36, 37, 38`**, proved in Lean 4
(v4.37.1) without Mathlib and without any axiom.

In the table of qubit codes maintained by M. Grassl ([codetables.de](https://www.codetables.de),
accessed 2026-12-27), each of the five consecutive cells `[[34,25]]`, `[[35,26]]`, `[[36,27]]`,
`[[37,28]]`, `[[38,29]]` is listed with "lower bound: 3" and "upper bound: 4", so the largest
minimum distance was undetermined there; the certified atlas of B. Sanchez
(doi:10.5281/zenodo.25509625, 2026-12-22) lists the same interval `3..4` for all five. This package
proves that distance 4 is impossible in all five cells. Together with the distance-3 codes of
Grassl's table, the largest minimum distance of a qubit stabilizer code in each of the five cells is `3`.

In the same row `n − k = 9` of Grassl's table (accessed 2026-12-27), the cells `[[29,20]]` to `[[33,24]]` and `[[39,30]]` still have lower bound 3 and upper bound 4. The upper bound for `[[40,31]]` is 3.

**Author:** Kangsu Kim (KΛRMA Research), ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151),
KARMA082@proton.me. 2026-12-27. **License:** MIT (see `LICENSE`).

**AI-assisted research disclosure:** Large language models—Claude Opus (Anthropic), Gemini (Google), and GPT/Codex (OpenAI)—were used in this research for proof and certificate search, exact-integer verification, axiom-free Lean 4 formalization, and manuscript drafting and editing, with independent cross-verification by models from separate providers. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

## Theorems

All statements are about the definitions of `src/BinaryQECC/Definitions.lean` (Pauli vectors modulo
phase, stabilizer codes, Knill–Laflamme distance; degenerate codes are included). `STATEMENTS.txt`
holds the exact text of the theorems and of the 25 definitions they use, as printed by Lean.

| Theorem | Statement |
|---|---|
| `distance_le_three_34_25` | every `[[34,25]]` stabilizer code with distance at least `d` has `d ≤ 3` |
| `distance_le_three_35_26` | every `[[35,26]]` stabilizer code with distance at least `d` has `d ≤ 3` |
| `distance_le_three_36_27` | every `[[36,27]]` stabilizer code with distance at least `d` has `d ≤ 3` |
| `distance_le_three_37_28` | every `[[37,28]]` stabilizer code with distance at least `d` has `d ≤ 3` |
| `distance_le_three_38_29` | every `[[38,29]]` stabilizer code with distance at least `d` has `d ≤ 3` |
| `no_distance_four` | for `34 ≤ n ≤ 38` and `k + 9 = n` there is no `[[n,k]]` stabilizer code with distance at least 4 |
| `no_oversized` | a stabilizer code has `k ≤ n` |
| `distance_mono` | distance at least `d` implies distance at least every `d' ≤ d` |
| `fourTwoTwo_code` | `{IIII, XXXX, ZZZZ, YYYY}` is a `[[4,2]]` stabilizer code (the definitions are satisfiable) |
| `fourTwoTwo_distance` | that code has distance at least 2 |
| `fourTwoTwo_not_three` | that code does not have distance at least 3 (`XXII` commutes with it and lies outside it) |

### The definitions

- A Pauli operator on `n` qubits modulo phase is a list of `n` pairs `(x, z)` of Booleans; `padd`
  is the letterwise exclusive or, `psym u v` the symplectic form (true iff `u`, `v` anticommute),
  `pwt` the number of non-identity letters, `pcount n C` the number of length-`n` vectors with `C`.
- `IsStabilizerCode n k C`: every element of `C` has length `n`, `C` contains the identity, is
  closed under `padd`, its elements commute pairwise, `pcount n C = 2^(n−k)`, and `k ≤ n`.
- `DistanceAtLeast n C d`: every error `e` of length `n` with `1 ≤ pwt e < d` lies in `C` or does
  not commute with some element of `C` (Knill–Laflamme condition; degenerate codes allowed).

## How the proof works

For `n − k = 9` the stabilizer `S` has `512` elements. Through the map `(x, z) ↦ x + ωz` it becomes
an additive code over `GF(4)` that is self-orthogonal for the trace-Hermitian form
(Calderbank–Rains–Shor–Sloane). Distance 4 means that every nonzero element of `S⊥` of weight at
most 3 lies in `S`. Let `A_i`, `B_i`, `S_i` count the elements of weight `i` of `S`, of `S⊥` and of
the shadow of `S`. The quantum MacWilliams identity, the shadow identity (Rains) and `B_j ≥ A_j`
give linear equations and inequalities in the `A_i`.

The zero vector lies in the shadow or not (`t = S_0 ∈ {0, 1}`; for `t = 1` all weights of `S` are
even). Each cell therefore has two branches `(n, t)`, ten in all. In each branch a certificate of
integer multipliers ends in a contradiction. The 224 steps include three pair-count bounds in the even branch of `[[34,25]]`.

Local steps are used only after weights 1, 2 and 3 have been excluded. Parity may already exclude weights 1 and 3 at the start. Global steps remove all remaining weights below 4 except zero, without using the row `⌊n/2⌋ A_0 − S_2`. Since `A_j = B_j` for `j ≤ 3`, `S⊥` then has no nonzero element of weight below 4, so `S` is pure. Branch `(37,1)` ends immediately without using this row or a local step.

- **global step:** an integer combination of the identities with negative constant term and no
  positive coefficient at a remaining weight;
- **local step:** for an element `a` of weight `i`, the three-position moment identities of the
  words `b ∈ S` relative to `a` (positions where `b = 0`, `b = a`, `b ∉ {0, a}` inside the support
  of `a`, nonzero outside) give a polynomial inequality that excludes `A_i ≥ 1`;
- **the even branch of `[[34,25]]`** also uses pair counts `T(a) = #{u ∈ S : wt u = wt(u + a) = 34}`:
  `T(a)` is even for `a ≠ 0`; after three pair-count steps at the weights 18, 20, 22, a
  full-support Plotkin inequality gives `1936 + 36A₁₈ + 72A₂₀ + 24A₂₂ − 104A₃₄ ≥ 0`, which
  removes the weight 34 before the final step.

The ten certificates have 224 steps (branches `(34,0)` 21, `(34,1)` 13, `(35,0)` 24,
`(35,1)` 31, `(36,0)` 26, `(36,1)` 32, `(37,0)` 30, `(37,1)` 1, `(38,0)` 31, `(38,1)` 15). Each step is
checked in Lean by `decide +kernel`; the soundness of each kind of step is a Lean theorem about all
stabilizer codes. `MANUSCRIPT.md` gives the details.

## Relation to other work

- According to codetables.de, most upper bounds on qubit codes for `n ≤ 100` in Grassl's table are
  based on a program of E. Rains (linear programming with the enumerator and shadow constraints). The
  certificates here add, to these linear constraints, the local moment inequalities of fixed words and,
  in one branch, the pair counts.
- The distance-3 codes `[[34,25,3]]`, …, `[[38,29,3]]` are the constructions listed in Grassl's
  table; they are not part of this package.
- Recent work on other cells of the table: Sanchez (doi:10.5281/zenodo.25509625, certified bounds
  up to length 60, listing `3..4` for these five cells), de Messieres (doi:10.5281/zenodo.25250682,
  explicit codes at lengths 74 to 99 and three distance-4 cells), Turgut
  (doi:10.5281/zenodo.25647439, lengths 74 to 255), Anglès Munné–Huber (arXiv:2603.19901,
  semidefinite bounds with rational certificates), Lai (arXiv:2610.37894, Fourier analysis of
  quantum weight enumerators), Girard (arXiv:2611.08744, random encoders and expurgation).

Kocupyr (doi:10.5281/zenodo.25249415) previously formalized the binary quantum MacWilliams identity and the nonnegativity of Rains's shadow enumerator in Lean 4. The same record proves linear-programming upper bounds for 1,355 cells, all of length at least 68.

For `n − k = 10`, Bartoli, Marcugini and Pambianco (arXiv:0912.4461) ruled out quantum caps of sizes 37 and 39 in `PG(4,4)`. This excludes `GF(4)`-linear codes with parameters `[[37,27,4]]` or `[[39,29,4]]`. For `n − k = 9`, the additive stabilizer has size `2^9`, which is not a power of four. It cannot be `GF(4)`-linear, so the quantum cap argument does not apply.

## How to verify

Requirements: [elan](https://github.com/leanprover/elan) (the file `lean-toolchain` selects Lean
4.37.1), Python 3.8 or later, at least 5 GB of free memory (for `leanchecker` and `nanoda`). In this folder:

    python verify.py               # all checks; ends with BAD=0 and EXIT=0
    python verify.py --force-fail  # plants faults one at a time; ends with EXIT=1

`verify.py` prints ASCII only. It checks the file list and `SHA256SUMS.txt`, the text hygiene of
every file, the Lean sources (no `sorry`, `axiom`, `native_decide`, `unsafe`, ...; imports only
inside the package), runs the integer checker `check/integer_check.py` (`CHECKS=43,693`, `BAD=0`,
`FloatOps=0`), checks the documents and `MANUSCRIPT.tex`, builds the 30 modules serially
(`autoImplicit=false`, `warningAsError=true`), runs `#print axioms` on the 11 theorems above
and on all 1,889 declarations of the package, traces every declaration directly with
`tools/AxiomScan.lean` (1,230 theorems; 0 axioms), compares `tools/Statements.lean` with
`STATEMENTS.txt`, exports the package with `leanexport` and has it checked by `leanchecker` and by
`nanoda` with `permitted_axioms []` (2,840 declarations). If `leanexport`, `leanchecker` or
`nanoda_bin` is missing, `verify.py` prints an explicit `WARN` line.

A run from a fresh copy takes about 12 to 20 minutes, depending on the machine. The build is serial.

## Files

- `src/BinaryQECC/Definitions.lean` — the definitions used in the statements (read this first);
  `src/BinaryQECC/Main.lean` — the main theorems; `src/BinaryQECC/Example.lean` — the `[[4,2,2]]` code.
- `src/BinaryQECC/Foundations/` (arithmetic, rings, sums), `Coding/` (Krawtchouk numbers, additive
  codes and the MacWilliams identity, shadows), `Method/` (moments, global and local steps, branches,
  pair counts, the passage from qubits to `GF(4)`), `Certificates/` (the integer multipliers).
- `data/certificates.json` — the same multipliers as JSON; `check/integer_check.py` — independent
  exact-integer checks (Krawtchouk numbers, enumerators of small codes, moments, every step of every
  branch).
- `STATEMENTS.txt` — exact statements; `tools/` — the axiom scans and the statement printer.
- `MANUSCRIPT.md`, `MANUSCRIPT.tex` — the paper; `MANUSCRIPT.pdf` — the paper compiled from `MANUSCRIPT.tex`
  (Tectonic 0.17.0); `SUMMARY_KO.md` — summary in Korean.
- `SHA256SUMS.txt` — file hashes; `verify.py` — the checker; `CITATION.cff` — citation metadata.

## References

- [CRSS] A. R. Calderbank, E. M. Rains, P. W. Shor, N. J. A. Sloane, Quantum error correction via
  codes over GF(4), IEEE Trans. Inform. Theory 44 (1998) 1369–1387.
- [Go] D. Gottesman, Stabilizer codes and quantum error correction, PhD thesis, California
  Institute of Technology (1997), arXiv:quant-ph/9705052.
- [Gr] M. Grassl, Bounds on the minimum distance of linear codes and quantum codes,
  https://www.codetables.de (accessed 2026-12-27).
- [KL] E. Knill, R. Laflamme, Theory of quantum error-correcting codes, Phys. Rev. A 55 (1997) 900–911.
- [Ra98] E. M. Rains, Quantum weight enumerators, IEEE Trans. Inform. Theory 44 (1998) 1388–1394.
- [Ra99] E. M. Rains, Quantum shadow enumerators, IEEE Trans. Inform. Theory 45 (1999) 2361–2366.
- [SL] P. W. Shor, R. Laflamme, Quantum analog of the MacWilliams identities for classical coding
  theory, Phys. Rev. Lett. 78 (1997) 1600–1602.
- [Sa] B. Sanchez, Certified distance bounds for additive stabilizer codes through length sixty,
  Zenodo, doi:10.5281/zenodo.25509625 (2026).
