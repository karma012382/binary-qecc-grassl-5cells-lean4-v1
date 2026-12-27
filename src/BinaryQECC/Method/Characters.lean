import BinaryQECC.Method.LocalStep

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # Letterwise addition of GF(4) words and characters

Commutativity, associativity and cancellation of the letterwise addition `wop x4`, and the value of the
character `chw ch4 x y`: it is `(-1)^c` where `c` is the number of anticommuting positions. -/

namespace BinaryQECC

/-! ## 1. Addition -/

theorem x4_comm {a b : Nat} (ha : a < 4) (hb : b < 4) : x4 a b = x4 b a := by
  rcases lt4_cases ha with e | e | e | e <;> subst e <;>
  rcases lt4_cases hb with e | e | e | e <;> subst e <;> rfl

theorem x4_assoc {a b c : Nat} (ha : a < 4) (hb : b < 4) (hc : c < 4) :
    x4 (x4 a b) c = x4 a (x4 b c) := by
  rcases lt4_cases ha with e | e | e | e <;> subst e <;>
  rcases lt4_cases hb with e | e | e | e <;> subst e <;>
  rcases lt4_cases hc with e | e | e | e <;> subst e <;> rfl

theorem x4_self {a : Nat} (ha : a < 4) : x4 a a = 0 := by
  rcases lt4_cases ha with e | e | e | e <;> subst e <;> rfl

theorem x4_zero {a : Nat} (ha : a < 4) : x4 a 0 = a := by
  rcases lt4_cases ha with e | e | e | e <;> subst e <;> rfl

section Words
variable {n : Nat}

theorem wop_comm : ∀ {n : Nat} {x y : List Nat}, Word 4 n x → Word 4 n y → wop x4 x y = wop x4 y x
  | 0, [], [], _, _ => rfl
  | 0, [], _ :: _, _, h => h.elim
  | 0, _ :: _, _, h, _ => h.elim
  | _+1, [], _, h, _ => h.elim
  | _+1, _ :: _, [], _, h => h.elim
  | _+1, a :: x, b :: y, hx, hy => by
    rw [wop_cons, wop_cons, x4_comm hx.1 hy.1, wop_comm hx.2 hy.2]

theorem wop_assoc : ∀ {n : Nat} {x y z : List Nat}, Word 4 n x → Word 4 n y → Word 4 n z →
    wop x4 (wop x4 x y) z = wop x4 x (wop x4 y z)
  | 0, [], [], [], _, _, _ => rfl
  | 0, [], [], _ :: _, _, _, h => h.elim
  | 0, [], _ :: _, _, _, h, _ => h.elim
  | 0, _ :: _, _, _, h, _, _ => h.elim
  | _+1, [], _, _, h, _, _ => h.elim
  | _+1, _ :: _, [], _, _, h, _ => h.elim
  | _+1, _ :: _, _ :: _, [], _, _, h => h.elim
  | _+1, a :: x, b :: y, c :: z, hx, hy, hz => by
    rw [wop_cons, wop_cons, wop_cons, wop_cons, x4_assoc hx.1 hy.1 hz.1, wop_assoc hx.2 hy.2 hz.2]

theorem wop_self : ∀ {n : Nat} {x : List Nat}, Word 4 n x → wop x4 x x = zeros n
  | 0, [], _ => rfl
  | 0, _ :: _, h => h.elim
  | _+1, [], h => h.elim
  | _+1, a :: x, h => by rw [wop_cons, x4_self h.1, wop_self h.2]; rfl

theorem wop_zr : ∀ {n : Nat} {x : List Nat}, Word 4 n x → wop x4 x (zeros n) = x
  | 0, [], _ => rfl
  | 0, _ :: _, h => h.elim
  | _+1, [], h => h.elim
  | _+1, a :: x, h => by
    show x4 a 0 :: wop x4 x (zeros _) = a :: x
    rw [x4_zero h.1, wop_zr h.2]

theorem wop_zl {x : List Nat} (h : Word 4 n x) : wop x4 (zeros n) x = x := by
  rw [wop_comm (word_zeros (by decide) n) h, wop_zr h]

end Words

section Gen
variable {n : Nat}

/-! ## 2. Parity and characters -/

theorem sg_of_ev : ∀ w : Nat, (ev w = true → sg w = 1) ∧ (ev (w+1) = true → sg (w+1) = 1)
  | 0 => ⟨fun _ => rfl, fun h => nomatch h⟩
  | w+1 => ⟨(sg_of_ev w).2, fun h => by rw [sg_two]; exact (sg_of_ev w).1 h⟩

theorem sg_of_odd : ∀ w : Nat, (ev w = false → sg w = -1) ∧ (ev (w+1) = false → sg (w+1) = -1)
  | 0 => ⟨(fun h => nomatch h), fun _ => rfl⟩
  | w+1 => ⟨(sg_of_odd w).2, fun h => by rw [sg_two]; exact (sg_of_odd w).1 h⟩

theorem chw_one {x y : List Nat} (hx : Word 4 n x) (hy : Word 4 n y) (h : ev (cnt2 isW x y) = true) :
    chw ch4 x y = 1 := by
  rw [chw_w hx hy]; exact (sg_of_ev _).1 h

end Gen

end BinaryQECC
