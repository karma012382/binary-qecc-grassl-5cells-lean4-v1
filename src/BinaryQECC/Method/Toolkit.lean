import BinaryQECC.Coding.Shadow
import BinaryQECC.Definitions

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # Common tools

* a term of a nonnegative sum is at most the sum (`SW_term_le`), and a set of words with at most one
  element has indicator sum at most 1 (`SW_le_one`);
* finite "for all" tests on ranges (`ballN`);
* polynomials as lists of integer coefficients: `cf` and multiplication by `1 + c·u` (`mlin`). -/

namespace BinaryQECC

/-! ## 1. Sums -/

/-- A term of a sum of a nonnegative function is at most the sum. -/
theorem SW_term_le {q n : Nat} {f : List Nat → Int} (h0 : ∀ x, Word q n x → 0 ≤ f x)
    {z : List Nat} (hz : Word q n z) : f z ≤ SW q n f := by
  have h3 : SW q n (fun y => ind (weq y z) * f y) ≤ SW q n f := by
    apply SW_le
    intro y hy
    cases weq y z
    · rw [ind_false_mul]; exact h0 y hy
    · rw [ind_true_mul]; exact zle_refl _
  rw [SW_point hz] at h3; exact h3

/-- `0 ≤ s` and `s·s ≤ s` imply `s ≤ 1`. -/
theorem zle_one_of_sq {s : Int} (h0 : 0 ≤ s) (h : s * s ≤ s) : s ≤ 1 := by
  cases zle_or_lt s 1 with
  | inl h1 => exact h1
  | inr h1 =>
    have h2 : 2 ≤ s := h1
    have h3 : 2 * s ≤ s * s := zmul_le_mul_right h0 h2
    have h4 : s + 2 ≤ s := by zlin (zle_trans (zle_trans (zadd_le_add (zle_refl s) h2) (zle_of_eq (by ring))) (zle_trans h3 h))
    have h5 : (0 : Int) + 2 ≤ 0 := by zlin h4
    exact absurd h5 (by decide)

/-- **At most one**: if at most one word satisfies the test, the indicator sum is `≤ 1`. -/
theorem SW_le_one {q n : Nat} (p : List Nat → Bool)
    (h : ∀ x y, Word q n x → Word q n y → p x = true → p y = true → x = y) :
    SW q n (fun x => ind (p x)) ≤ 1 := by
  have e1 : SW q n (fun x => ind (p x)) * SW q n (fun x => ind (p x))
      = SW q n (fun x => SW q n (fun y => ind (p x) * ind (p y))) := by
    rw [← SW_mul_right]
    apply SW_congr
    intro x _
    rw [← SW_mul]
  have e2 : SW q n (fun x => SW q n (fun y => ind (p x) * ind (p y)))
      ≤ SW q n (fun x => SW q n (fun y => ind (weq x y) * ind (p y))) := by
    apply SW_le
    intro x hx
    apply SW_le
    intro y hy
    cases hpx : p x with
    | false => rw [ind_false_mul]; exact zmul_nonneg (ind_nonneg _) (ind_nonneg _)
    | true =>
      cases hpy : p y with
      | false => rw [ind_false]; exact zle_of_eq (by ring)
      | true => rw [h x y hx hy hpx hpy, weq_refl]; exact zle_refl _
  have e3 : SW q n (fun x => SW q n (fun y => ind (weq x y) * ind (p y))) = SW q n (fun x => ind (p x)) := by
    apply SW_congr
    intro x hx
    exact SW_point' hx (fun y => ind (p y))
  rw [e3, ← e1] at e2
  exact zle_one_of_sq (SW_nonneg (fun _ _ => ind_nonneg _)) e2

/-! ## 2. Finite tests -/

theorem bor_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h
theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl

/-- "For all" on the range `[0, m)`. -/
def ballN : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | m+1, f => ballN m f && f m

theorem ballN_spec : ∀ (m : Nat) (f : Nat → Bool), ballN m f = true → ∀ a, a < m → f a = true := by
  intro m
  induction m with
  | zero => intro _ _ a ha; exact absurd ha (Nat.not_lt_zero a)
  | succ m ih =>
    intro f h a ha
    cases Nat.lt_or_ge a m with
    | inl h1 => exact ih f (band_left h) a h1
    | inr h1 =>
      have e : a = m := Nat.le_antisymm (Nat.le_of_lt_succ ha) h1
      rw [e]; exact band_right h

/-! ## 3. Polynomials as lists -/

/-- Read a coefficient (0 beyond the end). -/
def cf : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, k+1 => cf l k

/-- Coefficients of `(1 + c·u) · (p·u⁻¹ + l)`, where `p` is the carry from the preceding entry. -/
def mlin (c p : Int) : List Int → List Int
  | [] => [c * p]
  | a :: l => (a + c * p) :: mlin c a l

theorem cf_nil (k : Nat) : cf [] k = 0 := by cases k <;> rfl

theorem cf_mlin (c : Int) : ∀ (l : List Int) (p : Int) (k : Nat),
    cf (mlin c p l) k = cf l k + c * cf (p :: l) k
  | [], p, 0 => by show c * p = 0 + c * p; ring
  | [], p, k+1 => by
    show cf [] k = cf [] (k+1) + c * cf [] k
    rw [cf_nil, cf_nil]; ring
  | a :: l, p, 0 => rfl
  | a :: l, p, k+1 => by
    show cf (mlin c a l) k = cf l k + c * cf (a :: l) k
    exact cf_mlin c l a k

/-- Recurrence for the coefficients of a product with `(1 + c·u)`. -/
theorem cf_mlin0_zero (c : Int) (l : List Int) : cf (mlin c 0 l) 0 = cf l 0 := by
  rw [cf_mlin]; show cf l 0 + c * 0 = cf l 0; ring

theorem cf_mlin0_succ (c : Int) (l : List Int) (k : Nat) :
    cf (mlin c 0 l) (k+1) = cf l (k+1) + c * cf l k := by
  rw [cf_mlin]; rfl

end BinaryQECC
