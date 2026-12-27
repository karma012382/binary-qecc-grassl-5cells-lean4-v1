# No qubit stabilizer code [[n, n−9, 4]] for 34 ≤ n ≤ 38: an axiom-free Lean 4 proof

Kangsu Kim (KΛRMA Research) · ORCID 0009-0003-3133-8151 · KARMA082@proton.me · 2026-12-27

## Abstract

In M. Grassl's table of qubit codes the five consecutive cells `[[34,25]]`, `[[35,26]]`,
`[[36,27]]`, `[[37,28]]`, `[[38,29]]` have lower bound 3 and upper bound 4 (codetables.de, accessed
2026-12-27), and the certified atlas of B. Sanchez (doi:10.5281/zenodo.25509625) lists the same
interval; the largest minimum distance of these cells was undetermined. We prove that no qubit
stabilizer code `[[n, n−9, 4]]` exists for `34 ≤ n ≤ 38`, degenerate codes included. With the
distance-3 codes of Grassl's table, the largest minimum distance of a qubit stabilizer code in each of the five cells is 3. The
proof combines the linear identities of the weight, dual and shadow enumerators with local moment
inequalities of a fixed stabilizer element and, in one branch, a full-support Plotkin argument; its
224 certificate steps are integers. Everything is formalized in Lean 4 (v4.37.1) without Mathlib,
and every one of the 1,889 declarations is free of axioms (`#print axioms`, a direct trace,
`leanchecker`, and `nanoda` with no permitted axioms).

## 1. Introduction

A qubit stabilizer code `[[n, k, d]]` encodes `k` qubits into `n` and corrects every error of weight
less than `d/2`. Stabilizer codes were introduced by Gottesman [Go] and by Calderbank, Rains, Shor and
Sloane [CRSS]; quantum weight enumerators and their MacWilliams identity go back to Shor and Laflamme
[SL] and Rains [Ra98], shadow enumerators to Rains [Ra99]. Grassl's tables [Gr] list, for each `n` and `k`, the best known lower and upper bounds
on the largest possible `d`. For `n − k = 9` and `n = 34, …, 38`, the table gives `3 ≤ d ≤ 4`. We
close these five cells.

In the same row `n − k = 9` of Grassl's table (accessed 2026-12-27), the cells `[[29,20]]` to `[[33,24]]` and `[[39,30]]` still have lower bound 3 and upper bound 4. The upper bound for `[[40,31]]` is 3.

**Theorem 1.** Let `34 ≤ n ≤ 38` and `k = n − 9`. Every `[[n, k]]` qubit stabilizer code has distance
at most 3.

The theorem includes degenerate codes. The lower bound `d = 3` is attained by the codes listed in
[Gr]; they are not part of this work. The upper bounds of [Gr] for `n ≤ 100` come mostly from
linear programming with the enumerator and shadow constraints (a program of E. Rains, see [Gr]). The
proof below adds two kinds of inequalities to these constraints: moment inequalities relative to a
fixed element of the stabilizer, and, for the even branch of `[[34,25]]`, pair counts of the elements of
full weight.

All statements and proofs are formalized in Lean 4 (v4.37.1) without Mathlib. The certificate data
are lists of integers that the Lean kernel checks by evaluation (`decide +kernel`); their soundness
is a Lean theorem about all stabilizer codes.

## 2. Definitions

A Pauli operator on `n` qubits modulo phase is a vector of `(F₂²)ⁿ`, written as a list of pairs
`(x, z)` with `X = (1,0)`, `Z = (0,1)`, `Y = (1,1)`. The product is the letterwise sum `padd`, the
symplectic form is `⟨u, v⟩ = Σ_i (x_i z'_i + z_i x'_i) mod 2` (`psym`; `u` and `v` commute iff it is
0), the weight `pwt` counts the positions that are not the identity.

**Definition 1 (stabilizer code).** `IsStabilizerCode n k C` holds for a set `C` of Pauli vectors
(a Boolean function on lists) if every element has length `n`, `C` contains the identity, is closed
under products, its elements commute pairwise, it has `2^(n−k)` elements and `k ≤ n`.

**Definition 2 (distance).** `DistanceAtLeast n C d` holds if every error `e` of length `n` with
`1 ≤ wt(e) < d` lies in `C` or anticommutes with some element of `C`. This is the Knill–Laflamme
condition [KL] for the stabilizer code with stabilizer `C`; errors in the stabilizer are harmless, so
degenerate codes are included. For `k ≥ 1` this condition says that the usual minimum distance is at least `d`, including for degenerate codes. For `k = 0` the condition holds for every `d`. The usual convention in that case uses the least nonzero weight of the stabilizer. The main theorems have `k ≥ 25`.

As a check of the definitions, the Lean file `Example.lean` proves that `{IIII, XXXX, ZZZZ, YYYY}`
is a `[[4,2]]` stabilizer code with distance at least 2 and not at least 3.

## 3. Main results

Lean names of the results:

- `distance_le_three_34_25`, `distance_le_three_35_26`, `distance_le_three_36_27`,
  `distance_le_three_37_28`, `distance_le_three_38_29`: an `[[n, n−9]]` code with distance at least
  `d` has `d ≤ 3`;
- `no_distance_four`: for `34 ≤ n ≤ 38` and `k + 9 = n` no stabilizer code has distance at least 4;
- `no_oversized`, `distance_mono`: `k ≤ n`, and monotonicity of the distance condition;
- `fourTwoTwo_code`, `fourTwoTwo_distance`, `fourTwoTwo_not_three`: the `[[4,2,2]]` example.

The exact statements, with the 25 definitions they use, are in `STATEMENTS.txt`.

## 4. Proof

### 4.1 From qubits to GF(4)

The map `(x, z) ↦ x + ωz` sends Pauli letters to `GF(4) = {0, 1, ω, ω̄}`, products to sums, and the
symplectic form to the trace-Hermitian form `χ(a, b) = (−1)^{tr(a b̄)}` [CRSS]. A stabilizer code
becomes an additive code `S ⊆ GF(4)ⁿ` with `S ⊆ S⊥`, `|S| = 2^(n−k)`, and the distance condition
becomes: every element of `S⊥` of weight 1, 2 or 3 lies in `S` (`PauliBridge.lean`). For our cells
`|S| = 512`.

### 4.2 Enumerators

Let `A_i`, `B_i` be the numbers of elements of weight `i` of `S` and of `S⊥`, and `S_j` the number of
elements of weight `j` of the shadow `Sh(S) = {e : χ(s, e) = (−1)^{wt s} for all s ∈ S}`. With the
Krawtchouk numbers `K_j(i)` of the quaternary Hamming scheme,

- `Σ_i A_i K_j(i) = |S| B_j` (quantum MacWilliams identity [Ra98]),
- `Σ_i (−1)^i A_i K_j(i) = |S| S_j ≥ 0` (shadow identity [Ra99]),
- `B_j ≥ A_j`, and `A_i = B_i` for `i < 4` under distance 4.

Under the distance assumption we call `S` pure if `A_1 = A_2 = A_3 = 0`. Equivalently, `S⊥` has no nonzero element of weight below 4.

The three facts listed above are proved in Lean from the definitions (`Coding/Additive.lean`, `Coding/Shadow.lean`). Two
more facts are used: `S_0 ∈ {0, 1}`, and, when the code is pure, `2 S_2 ≤ n`, because the supports of
two different shadow elements of weight 2 would otherwise meet and their sum would be a nonzero
element of `S⊥` of weight at most 3 (`Method/ShadowWeightTwo.lean`).

### 4.3 Branches

The zero vector lies in the shadow (`t = S_0 = 1`) or not (`t = 0`). If `t = 1`, every element of `S`
has even weight. Each cell therefore splits into the two branches `(n, 0)`, `(n, 1)`. A branch is a list of steps ending in a contradiction. Each preceding step removes a possible weight `i` of `S` or bounds a pair count. The 224 steps include three pair-count steps in the even branch of `[[34,25]]` (Section 4.6). In the branches `(37,1)`, `(38,1)` and `(34,1)` the odd weights
are removed at the start.

### 4.4 Global steps

Write the identities of Section 4.2 as rows: `512 (B_j − A_j) = 0` for `j ≤ 3`, `512 (S_0 − t A_0) = 0`,
`512 S_j ≥ 0` for `j = 1, 2, 3`, `512 (B_4 − A_4) ≥ 0`, and the hypothesis row `A_i − A_0 ≥ 0` when testing weight `i`. The row `512 (⌊n/2⌋ A_0 − S_2) ≥ 0` is available only after the weights 1, 2 and 3 have been excluded. The hypothesis row does not need this. A global step is an integer combination `L` of the rows
(free multipliers for equations, nonnegative ones for inequalities) with `L(0) < 0` and `L(k) ≤ 0` for
every remaining weight `k`; since `A_0 = 1` and `A_k ≥ 0`, `Σ_k L(k) A_k ≥ 0` is impossible
(`Method/GlobalStep.lean`). With the row `A_i − A_0 ≥ 0`, the same test excludes `A_i ≥ 1` and removes
the weight `i`.

### 4.5 Local steps

Let `a ∈ S` have weight `i`. For `b ∈ S` let `x, z, w` be the numbers of positions in the support of
`a` where `b` is 0, equal to `a`, or different from both, and `y` the number of nonzero positions of `b`
outside the support.
Local steps are used only after weights 1, 2 and 3 have been excluded. Parity may already exclude weights 1 and 3 at the start. Global steps remove all remaining weights below 4 except zero, without using the row `⌊n/2⌋ A_0 − S_2`. Since `A_j = B_j` for `j ≤ 3`, `S⊥` then has no nonzero element of weight below 4, so `S` is pure. Branch `(37,1)` ends immediately without using this row or a local step.

For a pure `S`, every function of at most three coordinates has the
same average over `S` as over the whole space, so for `r + s + l ≤ 3`

    4^(r+s+l) Σ_{b ∈ S} C(x_b, r) C(z_b, s) C(y_b, l) = |S| · C(i, r+s) C(r+s, r) C(n−i, l) 3^l

(`Method/Moments.lean`). For a polynomial `P(x, z, y) = Σ_k c_k C(x, r_k) C(z, s_k) C(y, l_k)` this gives
`Σ_{b ∈ S} P = R` with an explicit `R`. The translation `b ↦ b + a` exchanges `x` and `z`. After
removing `b = 0` and `b = a`, every remaining `b` has a weight `z + w + y` and a translate weight
`x + w + y` among the remaining weights, and `w` is even. If `P(x,z,y) + P(z,x,y) ≤ 0` for all `(x, z, w, y)` that occur in this way while `R − P(i,0,0) − P(0,i,0) > 0`, then `a` cannot exist (`Method/LocalStep.lean`).

### 4.6 The even branch of [[34,25]]

Let `φ(u) = [u ∈ S, wt u = 34]`, `m = Σ φ = A₃₄`, and `T(a) = Σ_u φ(u) φ(u + a)`. Then `Σ_a T(a) = m²`,
`T(0) = m`, `T(a) = 0` for `a ∉ S`, and `T(a)` is even for `a ≠ 0` (the involution `u ↦ u + a` has no
fixed point). Three local steps, each with the hypothesis `T(a) ≥ 2c` as an additional row, give `T(a) < 2c` and hence `T(a) ≤ 2c − 2` with `c = 2, 4, 3`, i.e. `T(a) ≤ 2, 6, 4` for `a` of
weight 18, 20 or 22, respectively (`Method/LocalStepExtra.lean`). At this point parity (`t = 1`) has excluded every odd weight, and the even weights from 2 through 16 have been removed. Thus every `a ≠ 0` with `T(a) > 0` has weight 18, 20, 22 or at least 24.

The sum of pair distances satisfies `3 Σ_{u,v} φ(u) φ(v) wt(u + v) ≤ 2 · 34 · m²`
(full-support Plotkin bound, by induction over the coordinates from `(f₁+f₂+f₃)² ≤ 3(f₁²+f₂²+f₃²)`);
together with the bounds on `T(a)` and `4(m − 22)² ≥ 0` this gives

    1936 + 36 A₁₈ + 72 A₂₀ + 24 A₂₂ − 104 A₃₄ ≥ 0

(`plotkin34`). A local step with this extra row (constant `1936 − 104 = 1832` from the two elements `0` and `a`, multiplier 5400) removes the weight 34,
and a global step ends the branch (`Method/EvenBranch34.lean`).

### 4.7 The certificates

The branches `(34,0)`, `(34,1)`, `(35,0)`, `(35,1)`, `(36,0)`, `(36,1)`, `(37,0)`, `(37,1)`, `(38,0)`,
`(38,1)` have 21, 13, 24, 31, 26, 32, 30, 1, 31 and 15 steps, 224 in all. The multipliers
are integers stored in `Certificates/`; each step is a Boolean test evaluated by the Lean kernel
(`decide +kernel`), and `Method/Branch.lean` proves that a successful test of all steps contradicts the
existence of the stabilizer. `Main.lean` combines the two branches of each cell.

## 5. Formal verification

The Lean development has 30 modules, Lean 4.37.1 core only, built serially with
`autoImplicit=false` and `warningAsError=true`. `verify.py` runs `#print axioms` on all 1,889
declarations of the package and traces every declaration directly to the constants it uses
(1,230 theorems, 0 axioms; compiler auxiliaries are counted separately). The package is exported
with `leanexport` and accepted by the reference checker `leanchecker` and by the independent kernel
`nanoda` with `permitted_axioms []` (2,840 declarations). The statements of the 11 theorems
and the 25 definitions they depend on are printed by Lean and compared with `STATEMENTS.txt`.
`verify.py --force-fail` plants faults one at a time (a `sorry`, an axiom, a weakened statement, a
changed literal in the export, a changed byte, a planted error in each row of the integer checker,
and others) and checks that each one is rejected.

## 6. Independent integer checks

`check/integer_check.py` uses Python integers only (no floating-point operation) and shares no code
with the Lean development. It recomputes the Krawtchouk numbers in two ways, verifies the
MacWilliams and shadow identities and the three-position moments by listing all Pauli vectors of small
codes (among them the `[[6,0,4]]` hexacode), checks that `data/certificates.json` equals the integer
lists of the Lean modules, and re-checks every step of the ten branches with its own formulas
(43,693 checks in all, `BAD=0`).

## 7. Related work

Calderbank, Rains, Shor and Sloane [CRSS] introduced the description of stabilizer codes by additive
codes over GF(4). Shor and Laflamme [SL] and Rains [Ra98] introduced quantum weight enumerators. Rains [Ra99] introduced shadow enumerators. The certified
atlas of Sanchez [Sa] lists the interval `3..4` for the five cells. Other recent work on Grassl's table
concerns other lengths or dimensions: de Messieres (doi:10.5281/zenodo.25250682), Turgut
(doi:10.5281/zenodo.25647439), Girard (arXiv:2611.08744), Anglès Munné and Huber (arXiv:2603.19901),
and Lai (arXiv:2610.37894).

Kocupyr (doi:10.5281/zenodo.25249415) previously formalized the binary quantum MacWilliams identity and the nonnegativity of Rains's shadow enumerator in Lean 4. The same record proves linear-programming upper bounds for 1,355 cells, all of length at least 68.

For `n − k = 10`, Bartoli, Marcugini and Pambianco (arXiv:0912.4461) ruled out quantum caps of sizes 37 and 39 in `PG(4,4)`. This excludes `GF(4)`-linear codes with parameters `[[37,27,4]]` or `[[39,29,4]]`. For `n − k = 9`, the additive stabilizer has size `2^9`, which is not a power of four. It cannot be `GF(4)`-linear, so the quantum cap argument does not apply.

## AI-assisted research disclosure

Large language models—Claude Opus (Anthropic), Gemini (Google), and GPT/Codex (OpenAI)—were used in this research for proof and certificate search, exact-integer verification, axiom-free Lean 4 formalization, and manuscript drafting and editing, with independent cross-verification by models from separate providers. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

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
