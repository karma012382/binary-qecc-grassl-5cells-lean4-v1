import BinaryQECC.Definitions
import BinaryQECC.Method.PauliBridge
import BinaryQECC.Method.EvenBranch34
import BinaryQECC.Certificates.Cells34to36
import BinaryQECC.Certificates.Cells37to38
import BinaryQECC.Certificates.Cell34Even

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # Main theorems: distance 4 is impossible for `[[34,25]]`, `[[35,26]]`, `[[36,27]]`, `[[37,28]]`, `[[38,29]]`

All statements use only the definitions of `BinaryQECC/Definitions.lean`; degenerate codes are included.

Proof.  A code with `n - k = 9` and distance at least 4 gives a stabilizer `S` over GF(4) with
`|S| = 512`.  Either the zero word lies in the shadow of `S` (`t = 1`: all weights of `S` are even) or it
does not (`t = 0`).  In each of the ten branches `(n, t)` a finite list of integer multipliers, checked
by the kernel, is contradictory (`Certificates`). -/

namespace BinaryQECC

/-! ## 1. From a branch test to codes -/

/-- Both branches start from the full set of weights. -/
theorem excluded_of_branches {n k hf : Nat} {o0 o1 : Bool} {s0 s1 : List Step} {C : List Pauli → Bool}
    (hC : IsStabilizerCode n k C) (h512 : 2 ^ (n - k) = 512)
    (h0 : chkTop n 0 hf o0 s0 = true) (h1 : chkTop n 1 hf o1 s1 = true) : ¬ DistanceAtLeast n C 4 := by
  intro hd
  have hc : card 4 n (StOf C) = 512 := by rw [stof_card, hC.card, h512]; rfl
  cases h : shadowB n (StOf C) (zeros n) with
  | false => exact top_sound (stof_stab hC) hc (stof_dist hC hd) h0 (by rw [h]; rfl)
  | true => exact top_sound (stof_stab hC) hc (stof_dist hC hd) h1 (by rw [h]; rfl)

/-- The branch `t = 1` starts with the odd weights removed. -/
theorem excluded_of_branches_even {n k hf : Nat} {o0 o1 : Bool} {s0 s1 : List Step} {rem0 : List Nat}
    {C : List Pauli → Bool} (hC : IsStabilizerCode n k C) (h512 : 2 ^ (n - k) = 512)
    (h0 : chkTop n 0 hf o0 s0 = true) (h1 : chkTopE n hf o1 rem0 s1 = true) : ¬ DistanceAtLeast n C 4 := by
  intro hd
  have hc : card 4 n (StOf C) = 512 := by rw [stof_card, hC.card, h512]; rfl
  cases h : shadowB n (StOf C) (zeros n) with
  | false => exact top_sound (stof_stab hC) hc (stof_dist hC hd) h0 (by rw [h]; rfl)
  | true => exact topE_sound (stof_stab hC) hc (stof_dist hC hd) h1 h

/-- The branch `(34, 1)` is contradictory. -/
theorem branch_34_even {St : List Nat → Bool} (hS : IsStab 34 St) (hc : card 4 34 St = 512)
    (hd : QDist 34 St 4) (hsh : shadowB 34 St (zeros 34) = true) : False :=
  br34e_sound hS hc hd hsh odd34_1 pre34_ok hJ34_1 pu34_1 c34_18 c34_20 c34_22 p34_34 e34_1

/-- An upper bound 3 from the exclusion of distance 4. -/
theorem le_three {n d : Nat} {C : List Pauli → Bool} (h : ¬ DistanceAtLeast n C 4)
    (hd : DistanceAtLeast n C d) : d ≤ 3 := by
  cases Nat.lt_or_ge 3 d with
  | inl h3 => exact absurd (distance_mono hd h3) h
  | inr h3 => exact h3

/-! ## 2. Main theorems -/

/-- **There is no `[[34,25,4]]` stabilizer code**: every `[[34,25]]` stabilizer code has distance `≤ 3`. -/
theorem distance_le_three_34_25 {C : List Pauli → Bool} (hC : IsStabilizerCode 34 25 C) {d : Nat}
    (hd : DistanceAtLeast 34 C d) : d ≤ 3 := by
  apply le_three _ hd
  intro h4
  have hc : card 4 34 (StOf C) = 512 := by rw [stof_card, hC.card]; rfl
  cases h : shadowB 34 (StOf C) (zeros 34) with
  | false => exact top_sound (stof_stab hC) hc (stof_dist hC h4) ok34_0 (by rw [h]; rfl)
  | true => exact branch_34_even (stof_stab hC) hc (stof_dist hC h4) h

/-- **There is no `[[35,26,4]]` stabilizer code**: every `[[35,26]]` stabilizer code has distance `≤ 3`. -/
theorem distance_le_three_35_26 {C : List Pauli → Bool} (hC : IsStabilizerCode 35 26 C) {d : Nat}
    (hd : DistanceAtLeast 35 C d) : d ≤ 3 :=
  le_three (excluded_of_branches hC rfl ok35_0 ok35_1) hd

/-- **There is no `[[36,27,4]]` stabilizer code**: every `[[36,27]]` stabilizer code has distance `≤ 3`. -/
theorem distance_le_three_36_27 {C : List Pauli → Bool} (hC : IsStabilizerCode 36 27 C) {d : Nat}
    (hd : DistanceAtLeast 36 C d) : d ≤ 3 :=
  le_three (excluded_of_branches hC rfl ok36_0 ok36_1) hd

/-- **There is no `[[37,28,4]]` stabilizer code**: every `[[37,28]]` stabilizer code has distance `≤ 3`. -/
theorem distance_le_three_37_28 {C : List Pauli → Bool} (hC : IsStabilizerCode 37 28 C) {d : Nat}
    (hd : DistanceAtLeast 37 C d) : d ≤ 3 :=
  le_three (excluded_of_branches_even hC rfl ok37_0 ok37_1) hd

/-- **There is no `[[38,29,4]]` stabilizer code**: every `[[38,29]]` stabilizer code has distance `≤ 3`. -/
theorem distance_le_three_38_29 {C : List Pauli → Bool} (hC : IsStabilizerCode 38 29 C) {d : Nat}
    (hd : DistanceAtLeast 38 C d) : d ≤ 3 :=
  le_three (excluded_of_branches_even hC rfl ok38_0 ok38_1) hd

theorem cancel9 {a b : Nat} (h : a + 9 = b + 9) : a = b :=
  Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj
    (Nat.succ.inj (Nat.succ.inj h))))))))

/-- **The five consecutive cells `n = 34, …, 38`, `k = n - 9`**: no stabilizer code has distance 4. -/
theorem no_distance_four {n k : Nat} (h1 : 34 ≤ n) (h2 : n ≤ 38) (hk : k + 9 = n) :
    ¬ ∃ C : List Pauli → Bool, IsStabilizerCode n k C ∧ DistanceAtLeast n C 4 := by
  intro h
  obtain ⟨C, hC, hd⟩ := h
  obtain ⟨j, e⟩ := Nat.le.dest h1
  subst e
  have bad : ¬ 4 ≤ 3 := by decide
  match j, h2, hk, hC, hd with
  | 0, _, hk, hC, hd =>
    have e : k = 25 := cancel9 hk
    subst e; exact bad (distance_le_three_34_25 hC hd)
  | 1, _, hk, hC, hd =>
    have e : k = 26 := cancel9 hk
    subst e; exact bad (distance_le_three_35_26 hC hd)
  | 2, _, hk, hC, hd =>
    have e : k = 27 := cancel9 hk
    subst e; exact bad (distance_le_three_36_27 hC hd)
  | 3, _, hk, hC, hd =>
    have e : k = 28 := cancel9 hk
    subst e; exact bad (distance_le_three_37_28 hC hd)
  | 4, _, hk, hC, hd =>
    have e : k = 29 := cancel9 hk
    subst e; exact bad (distance_le_three_38_29 hC hd)
  | j+5, h2, _, _, _ =>
    have h : 34 + 5 ≤ 38 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 5 j) 34) h2
    exact absurd h (by decide)

end BinaryQECC
