/-
  Foundations/Nat.lean -- natural-number laws proved without axioms.

  Several laws of `Nat` in Lean's core library are proved with `propext`, `Quot.sound` or
  `Classical.choice`.  The ones needed here are proved again from the recursion equations.
  `genInjectivity` is switched off because the generated theorems `injEq` use `propext`.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace BinaryQECC

/-! ## 1. Associativity and truncated subtraction -/

theorem nmul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nadd_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ]; exact ih

theorem nadd_sub_cancel_left (a b : Nat) : b + a - b = a := by
  rw [Nat.add_comm]; exact nadd_sub_cancel a b

theorem nsub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  obtain ⟨c, hc⟩ := Nat.le.dest h
  rw [← hc, nadd_sub_cancel_left, Nat.add_comm]

theorem nadd_sub_of_le {a b : Nat} (h : b ≤ a) : b + (a - b) = a := by
  rw [Nat.add_comm]; exact nsub_add_cancel h

end BinaryQECC
