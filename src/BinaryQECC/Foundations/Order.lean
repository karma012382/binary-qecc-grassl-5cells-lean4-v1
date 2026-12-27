/-
  Foundations/Order.lean -- the order of the integers, without axioms.

  `Int.le_trans`, `Int.add_le_add`, `Int.mul_nonneg` and similar laws of Lean's core library use
  `propext`; they are proved again here.  The tactic `zlin h` proves `a ≤ b` from `h : c ≤ d` by
  checking `b - a = d - c` with `ring`.
-/
import BinaryQECC.Foundations.Ring

set_option genInjectivity false
set_option genCtorIdx false

namespace BinaryQECC

-- Numerals that `ring` reads as numbers rather than as atoms.
section
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n]
instance (ρ : List R) : Reify ρ (6 : R) (.num 6) ρ := reifyNum ρ 6
instance (ρ : List R) : Reify ρ (8 : R) (.num 8) ρ := reifyNum ρ 8
end

/-! ## 1. Nonnegative integers -/

theorem znn_iff (a : Int) : 0 ≤ a ↔ ∃ n : Nat, a = Int.ofNat n := by
  have e : a - 0 = a := by ring
  constructor
  · intro h
    have h1 : Int.NonNeg (a - 0) := h
    rw [e] at h1
    cases h1 with
    | mk n => exact ⟨n, rfl⟩
  · intro h
    obtain ⟨n, hn⟩ := h
    show Int.NonNeg (a - 0)
    rw [e, hn]; exact Int.NonNeg.mk n

theorem zle_iff (a b : Int) : a ≤ b ↔ 0 ≤ b - a := by
  have e : b - a - 0 = b - a := by ring
  constructor
  · intro h
    show Int.NonNeg (b - a - 0)
    rw [e]; exact h
  · intro h
    have h1 : Int.NonNeg (b - a - 0) := h
    rw [e] at h1; exact h1

theorem znn_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  obtain ⟨m, rfl⟩ := (znn_iff a).1 ha
  obtain ⟨n, rfl⟩ := (znn_iff b).1 hb
  exact (znn_iff _).2 ⟨m + n, rfl⟩

theorem znn_mul {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  obtain ⟨m, rfl⟩ := (znn_iff a).1 ha
  obtain ⟨n, rfl⟩ := (znn_iff b).1 hb
  exact (znn_iff _).2 ⟨m * n, rfl⟩

theorem znn_total (a : Int) : 0 ≤ a ∨ 0 ≤ -a := by
  cases a with
  | ofNat n => exact Or.inl ((znn_iff _).2 ⟨n, rfl⟩)
  | negSucc n => exact Or.inr ((znn_iff _).2 ⟨n+1, rfl⟩)

theorem znn_antisymm {a : Int} (h1 : 0 ≤ a) (h2 : 0 ≤ -a) : a = 0 := by
  obtain ⟨m, rfl⟩ := (znn_iff a).1 h1
  obtain ⟨n, hn⟩ := (znn_iff _).1 h2
  cases m with
  | zero => rfl
  | succ m => cases hn

theorem znn_ofNat (n : Nat) : (0 : Int) ≤ (n : Int) := (znn_iff _).2 ⟨n, rfl⟩

/-! ## 2. Inequalities through differences -/

theorem zle_of_diff {a b c d : Int} (h : c ≤ d) (e : b - a = d - c) : a ≤ b :=
  (zle_iff a b).2 (by rw [e]; exact (zle_iff c d).1 h)

/-- Prove an inequality from the inequality `h` when the two differences agree by `ring`. -/
macro "zlin " h:term : tactic => `(tactic| exact zle_of_diff $h (by ring))

theorem zle_refl (a : Int) : a ≤ a := (zle_iff a a).2 (by rw [rsub_self]; exact znn_ofNat 0)

theorem zle_of_eq {a b : Int} (h : a = b) : a ≤ b := by rw [h]; exact zle_refl b

theorem znonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := (zle_iff a b).1 h

theorem zle_of_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := (zle_iff a b).2 h

theorem zadd_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h := znn_add (znonneg_of_le h1) (znonneg_of_le h2)
  zlin h

theorem zle_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  zlin zadd_le_add h1 h2

theorem zle_antisymm {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  have h3 := znonneg_of_le h1
  have h4 := znonneg_of_le h2
  have e : a - b = -(b - a) := by ring
  rw [e] at h4
  exact (req_of_sub_zero (znn_antisymm h3 h4)).symm

theorem zneg_nonneg {a : Int} (h : a ≤ 0) : 0 ≤ -a := by zlin h

/-! ## 3. Products -/

theorem zmul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := znn_mul ha hb

theorem zmul_le_mul_left {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  zlin znn_mul hc (znonneg_of_le h)

theorem zmul_le_mul_right {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  zlin znn_mul hc (znonneg_of_le h)

theorem zsq_nonneg (a : Int) : 0 ≤ a * a := by
  cases znn_total a with
  | inl h => exact znn_mul h h
  | inr h =>
    have e : a * a = -a * -a := by ring
    rw [e]; exact znn_mul h h

/-! ## 4. Strict inequalities -/

theorem zlt_of_add_one_le {a b : Int} (h : a + 1 ≤ b) : a < b := h

theorem zadd_one_le_of_lt {a b : Int} (h : a < b) : a + 1 ≤ b := h

theorem zzero_le_one : (0 : Int) ≤ 1 := (znn_iff _).2 ⟨1, rfl⟩

theorem zle_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  have h1 : a + 1 ≤ b := h
  zlin zadd_le_add h1 zzero_le_one

theorem zlt_irrefl (a : Int) : ¬ a < a := by
  intro h
  have h1 : a + 1 ≤ a := h
  have h2 : (0 : Int) ≤ -1 := by zlin h1
  exact (by decide : ¬ ((0 : Int) ≤ -1)) h2

theorem znot_lt_of_le {a b : Int} (h : a ≤ b) : ¬ b < a := fun h1 =>
  zlt_irrefl b (zle_trans (zadd_one_le_of_lt h1) h)

theorem zle_or_lt (a b : Int) : a ≤ b ∨ b < a := by
  cases h : b - a with
  | ofNat m => exact Or.inl (zle_of_nonneg ((znn_iff _).2 ⟨m, h⟩))
  | negSucc m =>
    right
    apply zlt_of_add_one_le
    apply zle_of_nonneg
    have h2 : a - b = Int.ofNat m + 1 := by
      have e : a - b = -(b - a) := by ring
      rw [e, h]; rfl
    have e3 : a - (b + 1) = (a - b) - 1 := by ring
    rw [e3, h2]
    have e4 : Int.ofNat m + 1 - 1 = Int.ofNat m := by ring
    rw [e4]; exact (znn_iff _).2 ⟨m, rfl⟩

theorem zlt_of_lt_of_le {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  zlt_of_add_one_le (zle_trans (zadd_one_le_of_lt h1) h2)

theorem zlt_of_le_of_lt {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  zlt_of_add_one_le (by zlin zadd_le_add h1 (zadd_one_le_of_lt h2))

theorem zcast_le {m n : Nat} (h : m ≤ n) : (m : Int) ≤ (n : Int) := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [Int.natCast_add]
  zlin znn_ofNat k

theorem zcast_lt {m n : Nat} (h : m < n) : (m : Int) < (n : Int) := by
  apply zlt_of_add_one_le
  have h1 : ((m + 1 : Nat) : Int) ≤ (n : Int) := zcast_le h
  rw [Int.natCast_add, Int.natCast_one] at h1
  exact h1

theorem zpos_of_cast {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := zcast_lt h

/-- Cancel a positive factor in an inequality. -/
theorem zle_of_mul_le_mul_left {a b c : Int} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  cases zle_or_lt a b with
  | inl h1 => exact h1
  | inr h1 =>
    -- c * (a - b) ≥ c > 0, hence c * b < c * a
    have h2 : 0 ≤ (a - (b + 1)) := znonneg_of_le (zadd_one_le_of_lt h1)
    have h3 : 0 ≤ c * (a - (b + 1)) := znn_mul (zle_of_lt hc) h2
    have h4 : c * b < c * a := by
      apply zlt_of_add_one_le
      have h5 : 0 + 1 ≤ c := zadd_one_le_of_lt hc
      zlin zadd_le_add h3 h5
    exact absurd h (znot_lt_of_le' h4)
where
  znot_lt_of_le' {a b : Int} (h : a < b) : ¬ b ≤ a := fun h2 => znot_lt_of_le h2 h

theorem zmul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  apply zlt_of_add_one_le
  have h1 : 0 ≤ (a - 1) * (b - 1) := znn_mul (by zlin zadd_one_le_of_lt ha) (by zlin zadd_one_le_of_lt hb)
  have h2 : 0 + 1 ≤ a := zadd_one_le_of_lt ha
  have h3 : 0 + 1 ≤ b := zadd_one_le_of_lt hb
  zlin zadd_le_add h1 (zadd_le_add h2 h3)

end BinaryQECC
