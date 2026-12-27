/-
  Foundations/Sum.lean -- finite sums: `S` over an index range, `SW` over all words, indicator
  functions and powers.

  * `S n f = f 0 + … + f (n-1)`.
  * `SW q n f` is the sum of `f` over all `q^n` words of length `n` over `{0,…,q-1}`.
    Codes are Boolean functions on words; sizes and weight distributions are written with `SW`.
-/
import BinaryQECC.Foundations.Order

set_option genInjectivity false
set_option genCtorIdx false

namespace BinaryQECC

/-! ## 1. Powers -/

/-- `pw a n = a^n` -/
noncomputable def pw (a : Int) : Nat → Int
  | 0 => 1
  | n+1 => pw a n * a

theorem pw_zero (a : Int) : pw a 0 = 1 := rfl
theorem pw_succ (a : Int) (n : Nat) : pw a (n+1) = pw a n * a := rfl

theorem pw_add (a : Int) (m n : Nat) : pw a (m + n) = pw a m * pw a n := by
  induction n with
  | zero => rw [Nat.add_zero, pw_zero]; ring
  | succ n ih => rw [← Nat.add_assoc, pw_succ, pw_succ, ih]; ring

theorem pw_pos {a : Int} (h : 0 < a) (n : Nat) : 0 < pw a n := by
  induction n with
  | zero => exact zlt_of_add_one_le (zle_refl 1)
  | succ n ih => rw [pw_succ]; exact zmul_pos ih h

/-- The sign `(-1)^j`. -/
noncomputable def sg : Nat → Int
  | 0 => 1
  | j+1 => -sg j

theorem sg_zero : sg 0 = 1 := rfl
theorem sg_succ (j : Nat) : sg (j+1) = -sg j := rfl

theorem sg_add (i j : Nat) : sg (i + j) = sg i * sg j := by
  induction j with
  | zero => rw [Nat.add_zero, sg_zero]; ring
  | succ j ih => rw [← Nat.add_assoc, sg_succ, sg_succ, ih]; ring

theorem sg_mul_self (j : Nat) : sg j * sg j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [sg_succ]
    have e : -sg j * -sg j = sg j * sg j := by ring
    rw [e, ih]

theorem sg_two (j : Nat) : sg (j + 2) = sg j := by
  rw [sg_succ, sg_succ]; ring

/-! ## 2. Sums over an index range -/

/-- `S n f = f 0 + f 1 + … + f (n-1)` -/
noncomputable def S : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => S n f + f n

theorem S_succ (n : Nat) (f : Nat → Int) : S (n+1) f = S n f + f n := rfl

theorem S_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) : S n f = S n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S_succ, S_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem S_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) : S n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; rfl

theorem S_add (n : Nat) (f g : Nat → Int) : S n (fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S_succ, S_succ, S_succ, ih]; ring

theorem S_neg (n : Nat) (f : Nat → Int) : S n (fun i => -f i) = -S n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S_succ, S_succ, ih]; ring

theorem S_sub (n : Nat) (f g : Nat → Int) : S n (fun i => f i - g i) = S n f - S n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S_succ, S_succ, S_succ, ih]; ring

theorem S_mul (n : Nat) (c : Int) (f : Nat → Int) : S n (fun i => c * f i) = c * S n f := by
  induction n with
  | zero => show (0 : Int) = c * 0; ring
  | succ n ih => rw [S_succ, S_succ, ih]; ring

theorem S_mul_right (n : Nat) (c : Int) (f : Nat → Int) : S n (fun i => f i * c) = S n f * c := by
  induction n with
  | zero => show (0 : Int) = 0 * c; ring
  | succ n ih => rw [S_succ, S_succ, ih]; ring

theorem S_const (n : Nat) (c : Int) : S n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => show (0 : Int) = ((0 : Nat) : Int) * c; show (0 : Int) = 0 * c; ring
  | succ n ih => rw [S_succ, ih, Int.natCast_add, Int.natCast_one]; ring

theorem S_swap (m n : Nat) (f : Nat → Nat → Int) :
    S m (fun i => S n (fun j => f i j)) = S n (fun j => S m (fun i => f i j)) := by
  induction m with
  | zero => exact (S_eq_zero (fun _ _ => rfl)).symm
  | succ m ih => rw [S_succ, ih, ← S_add]; rfl

theorem S_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ S n f := by
  induction n with
  | zero => exact zle_refl 0
  | succ n ih =>
    rw [S_succ]
    exact znn_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem S_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) : S n f ≤ S n g := by
  have h1 : 0 ≤ S n (fun i => g i - f i) := S_nonneg (fun i hi => znonneg_of_le (h i hi))
  rw [S_sub] at h1
  exact zle_of_nonneg h1

theorem S_succ_left (n : Nat) (f : Nat → Int) : S (n+1) f = f 0 + S n (fun i => f (i+1)) := by
  induction n with
  | zero => show (0 : Int) + f 0 = f 0 + 0; ring
  | succ n ih => rw [S_succ, ih, S_succ]; ring

/-- A sum with a single nonzero term. -/
theorem S_single {n p : Nat} (hp : p < n) (f : Nat → Int) (h : ∀ i, i < n → i ≠ p → f i = 0) :
    S n f = f p := by
  induction n with
  | zero => exact absurd hp (Nat.not_lt_zero p)
  | succ n ih =>
    rw [S_succ]
    cases Nat.lt_or_ge p n with
    | inl hlt =>
      rw [ih hlt (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne),
        h n (Nat.lt_succ_self n) (fun e => Nat.lt_irrefl n (e ▸ hlt))]
      ring
    | inr hge =>
      have e : p = n := Nat.le_antisymm (Nat.le_of_lt_succ hp) hge
      subst e
      rw [S_eq_zero (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]; ring

/-! ## 3. Indicator functions -/

/-- 1 for true, 0 for false. -/
noncomputable def ind : Bool → Int
  | true => 1
  | false => 0

theorem ind_true : ind true = 1 := rfl
theorem ind_false : ind false = 0 := rfl

theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by
  cases b
  · exact zle_refl 0
  · exact zzero_le_one

theorem ind_and (a b : Bool) : ind (a && b) = ind a * ind b := by cases a <;> cases b <;> rfl

theorem ind_false_mul (x : Int) : ind false * x = 0 := by show (0 : Int) * x = 0; ring
theorem ind_true_mul (x : Int) : ind true * x = x := by show (1 : Int) * x = x; ring

theorem nbeq_refl : ∀ i : Nat, Nat.beq i i = true
  | 0 => rfl
  | i+1 => nbeq_refl i

theorem nbeq_eq {i j : Nat} (h : Nat.beq i j = true) : i = j := Nat.eq_of_beq_eq_true h

theorem nbeq_ne {i j : Nat} (h : Nat.beq i j = false) : i ≠ j := Nat.ne_of_beq_eq_false h

theorem nbeq_false {i j : Nat} (h : i ≠ j) : Nat.beq i j = false := by
  cases e : Nat.beq i j with
  | true => exact absurd (nbeq_eq e) h
  | false => rfl

theorem nbeq_comm (i j : Nat) : Nat.beq i j = Nat.beq j i := by
  cases e : Nat.beq i j with
  | true => rw [nbeq_eq e, nbeq_refl]
  | false =>
    cases e2 : Nat.beq j i with
    | true => exact absurd (nbeq_eq e2).symm (nbeq_ne e)
    | false => rfl

/-- A sum against the indicator of one index. -/
theorem S_beq {n p : Nat} (hp : p < n) (g : Nat → Int) :
    S n (fun i => ind (Nat.beq i p) * g i) = g p := by
  rw [S_single hp _ (fun i _ hne => by rw [nbeq_false hne]; exact ind_false_mul _), nbeq_refl]
  exact ind_true_mul _

theorem S_beq' {n p : Nat} (hp : p < n) (g : Nat → Int) :
    S n (fun i => ind (Nat.beq p i) * g i) = g p := by
  rw [← S_beq hp g]; exact S_congr (fun i _ => by rw [nbeq_comm])

/-! ## 4. Words -/

/-- Words of length `n` over the alphabet `{0,…,q-1}`. -/
def Word (q : Nat) : Nat → List Nat → Prop
  | 0, [] => True
  | 0, _ :: _ => False
  | _+1, [] => False
  | n+1, a :: x => a < q ∧ Word q n x

theorem word_nil (q : Nat) : Word q 0 [] := True.intro

theorem word_cons {q n a : Nat} {x : List Nat} (ha : a < q) (hx : Word q n x) :
    Word q (n+1) (a :: x) := ⟨ha, hx⟩

/-- Equality test for words. -/
noncomputable def weq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: x, b :: y => Nat.beq a b && weq x y

theorem weq_refl : ∀ x : List Nat, weq x x = true
  | [] => rfl
  | a :: x => by show (Nat.beq a a && weq x x) = true; rw [nbeq_refl, weq_refl x]; rfl

theorem weq_eq : ∀ {x y : List Nat}, weq x y = true → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: x, b :: y, h => by
    have h1 : (Nat.beq a b && weq x y) = true := h
    cases e : Nat.beq a b with
    | true =>
      rw [e] at h1
      rw [nbeq_eq e, weq_eq h1]
    | false => rw [e] at h1; exact nomatch h1

theorem weq_comm (x y : List Nat) : weq x y = weq y x := by
  cases e : weq x y with
  | true => rw [weq_eq e, weq_refl]
  | false =>
    cases e2 : weq y x with
    | true => exact absurd (weq_eq e2).symm (fun h => by rw [h, weq_refl] at e; exact nomatch e)
    | false => rfl

/-! ## 5. Sums over all words -/

/-- `SW q n f`: the sum of `f x` over all words `x` of length `n` over `{0,…,q-1}`. -/
noncomputable def SW (q : Nat) : Nat → (List Nat → Int) → Int
  | 0, f => f []
  | n+1, f => S q (fun a => SW q n (fun x => f (a :: x)))

theorem SW_succ (q n : Nat) (f : List Nat → Int) :
    SW q (n+1) f = S q (fun a => SW q n (fun x => f (a :: x))) := rfl

theorem SW_congr {q n : Nat} {f g : List Nat → Int} (h : ∀ x, Word q n x → f x = g x) :
    SW q n f = SW q n g := by
  induction n generalizing f g with
  | zero => exact h [] (word_nil q)
  | succ n ih =>
    rw [SW_succ, SW_succ]
    exact S_congr (fun a ha => ih (fun x hx => h (a :: x) (word_cons ha hx)))

theorem SW_add (q n : Nat) (f g : List Nat → Int) :
    SW q n (fun x => f x + g x) = SW q n f + SW q n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [SW_succ, SW_succ, SW_succ, ← S_add]
    exact S_congr (fun a _ => ih (fun x => f (a :: x)) (fun x => g (a :: x)))

theorem SW_neg (q n : Nat) (f : List Nat → Int) : SW q n (fun x => -f x) = -SW q n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [SW_succ, SW_succ, ← S_neg]
    exact S_congr (fun a _ => ih (fun x => f (a :: x)))

theorem SW_sub (q n : Nat) (f g : List Nat → Int) :
    SW q n (fun x => f x - g x) = SW q n f - SW q n g := by
  have e : ∀ x, f x - g x = f x + -g x := fun x => by ring
  rw [SW_congr (fun x _ => e x), SW_add, SW_neg]; ring

theorem SW_mul (q n : Nat) (c : Int) (f : List Nat → Int) :
    SW q n (fun x => c * f x) = c * SW q n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [SW_succ, SW_succ, ← S_mul]
    exact S_congr (fun a _ => ih (fun x => f (a :: x)))

theorem SW_mul_right (q n : Nat) (c : Int) (f : List Nat → Int) :
    SW q n (fun x => f x * c) = SW q n f * c := by
  rw [SW_congr (fun x _ => zmul_comm (f x) c), SW_mul]; ring

theorem SW_zero_fun (q n : Nat) : SW q n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [SW_succ]; exact S_eq_zero (fun _ _ => ih)

theorem SW_eq_zero {q n : Nat} {f : List Nat → Int} (h : ∀ x, Word q n x → f x = 0) :
    SW q n f = 0 := by
  rw [SW_congr h]; exact SW_zero_fun q n

theorem SW_S_swap (q n m : Nat) (f : List Nat → Nat → Int) :
    SW q n (fun x => S m (fun i => f x i)) = S m (fun i => SW q n (fun x => f x i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [SW_succ, S_congr (fun a _ => ih (fun x i => f (a :: x) i)), S_swap]
    exact S_congr (fun i _ => (SW_succ q n (fun x => f x i)).symm)

theorem SW_swap (q m n : Nat) (f : List Nat → List Nat → Int) :
    SW q m (fun x => SW q n (fun y => f x y)) = SW q n (fun y => SW q m (fun x => f x y)) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [SW_succ, S_congr (fun a _ => ih (fun x y => f (a :: x) y))]
    rw [← SW_S_swap]
    exact SW_congr (fun y _ => (SW_succ q m (fun x => f x y)).symm)

theorem SW_nonneg {q n : Nat} {f : List Nat → Int} (h : ∀ x, Word q n x → 0 ≤ f x) :
    0 ≤ SW q n f := by
  induction n generalizing f with
  | zero => exact h [] (word_nil q)
  | succ n ih =>
    rw [SW_succ]
    exact S_nonneg (fun a ha => ih (fun x hx => h (a :: x) (word_cons ha hx)))

theorem SW_le {q n : Nat} {f g : List Nat → Int} (h : ∀ x, Word q n x → f x ≤ g x) :
    SW q n f ≤ SW q n g := by
  have h1 : 0 ≤ SW q n (fun x => g x - f x) := SW_nonneg (fun x hx => znonneg_of_le (h x hx))
  rw [SW_sub] at h1
  exact zle_of_nonneg h1

/-- A sum against the indicator of one word. -/
theorem SW_point {q n : Nat} {z : List Nat} (hz : Word q n z) (g : List Nat → Int) :
    SW q n (fun x => ind (weq x z) * g x) = g z := by
  induction n generalizing z g with
  | zero =>
    cases z with
    | nil => exact ind_true_mul _
    | cons _ _ => exact hz.elim
  | succ n ih =>
    cases z with
    | nil => exact hz.elim
    | cons b z =>
      rw [SW_succ]
      rw [S_single hz.1 _ (fun a _ hne => by
        apply SW_eq_zero
        intro x _
        show ind (Nat.beq a b && weq x z) * g (a :: x) = 0
        rw [nbeq_false hne]; exact ind_false_mul _)]
      have e : ∀ x, ind (weq (b :: x) (b :: z)) * g (b :: x) = ind (weq x z) * g (b :: x) := by
        intro x
        show ind (Nat.beq b b && weq x z) * g (b :: x) = _
        rw [nbeq_refl]; rfl
      rw [SW_congr (fun x _ => e x)]
      exact ih hz.2 (fun x => g (b :: x))

theorem SW_point' {q n : Nat} {z : List Nat} (hz : Word q n z) (g : List Nat → Int) :
    SW q n (fun x => ind (weq z x) * g x) = g z := by
  rw [← SW_point hz g]; exact SW_congr (fun x _ => by rw [weq_comm])

end BinaryQECC
