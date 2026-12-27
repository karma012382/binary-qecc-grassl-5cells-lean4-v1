import BinaryQECC.Method.FastKrawtchouk

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # Position types relative to a fixed word

Every position of a word `b` gets a type relative to the fixed word `a` (letters `{0,1,2,3}`):
* `x`: `a_p ≠ 0`, `b_p = 0`; `z`: `a_p ≠ 0`, `b_p = a_p`; `w`: `a_p ≠ 0`, `b_p ∉ {0, a_p}`;
  `y`: `a_p = 0`, `b_p ≠ 0`.
* `Ef a r s l b = C(x,r) C(z,s) C(y,l)` and its recurrence in one position (`Erec`).
* Expansion over label words `σ ∈ {0,1,2,3}^n` (0 = not chosen, 1 = chosen among `x`, 2 = among `z`,
  3 = among `y`): `Ef a r s l b = Σ_σ [counts of σ = (r,s,l)] Π_p lab(σ_p, a_p, b_p)` (`expand`). -/

namespace BinaryQECC

/-! ## 1. Types of positions -/

def isX (α β : Nat) : Bool := !(Nat.beq α 0) && Nat.beq β 0
def isZ (α β : Nat) : Bool := !(Nat.beq α 0) && Nat.beq β α
def isY (α β : Nat) : Bool := Nat.beq α 0 && !(Nat.beq β 0)
def isW (α β : Nat) : Bool := !(Nat.beq α 0) && (!(Nat.beq β 0) && !(Nat.beq β α))

/-- Count the positions of two words that satisfy a condition. -/
def cnt2 (f : Nat → Nat → Bool) : List Nat → List Nat → Nat
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: x, b :: y => cnt2 f x y + bv (f a b)

theorem cnt2_cons (f : Nat → Nat → Bool) (a b : Nat) (x y : List Nat) :
    cnt2 f (a :: x) (b :: y) = cnt2 f x y + bv (f a b) := rfl

/-- Preceding binomial coefficient `C(x, r-1)` (0 for `r = 0`). -/
noncomputable def Cp (x : Nat) : Nat → Int
  | 0 => 0
  | r+1 => C x r

theorem C_succ_Cp (x : Nat) : ∀ r, C (x+1) r = C x r + Cp x r
  | 0 => by show C (x+1) 0 = C x 0 + 0; rw [C_zero_right, C_zero_right]; ring
  | r+1 => by rw [C_succ_succ]; show C x r + C x (r+1) = C x (r+1) + C x r; ring

theorem C_add_bv (x r : Nat) : ∀ e : Bool, C (x + bv e) r = C x r + ind e * Cp x r
  | false => by show C x r = C x r + 0 * Cp x r; ring
  | true => by show C (x+1) r = C x r + 1 * Cp x r; rw [C_succ_Cp]; ring

/-- `Ef a r s l b = C(x,r) C(z,s) C(y,l)` -/
noncomputable def Ef (a : List Nat) (r s l : Nat) (b : List Nat) : Int :=
  C (cnt2 isX a b) r * C (cnt2 isZ a b) s * C (cnt2 isY a b) l

noncomputable def EpR (a : List Nat) (r s l : Nat) (b : List Nat) : Int :=
  Cp (cnt2 isX a b) r * C (cnt2 isZ a b) s * C (cnt2 isY a b) l
noncomputable def EpS (a : List Nat) (r s l : Nat) (b : List Nat) : Int :=
  C (cnt2 isX a b) r * Cp (cnt2 isZ a b) s * C (cnt2 isY a b) l
noncomputable def EpL (a : List Nat) (r s l : Nat) (b : List Nat) : Int :=
  C (cnt2 isX a b) r * C (cnt2 isZ a b) s * Cp (cnt2 isY a b) l

theorem nbeq_zero_of_ne {α : Nat} (h : Nat.beq α 0 = false) : Nat.beq 0 α = false := by
  rw [nbeq_comm]; exact h

/-- Recurrence in one position (the four types exclude each other). -/
theorem Erec (α β : Nat) (a b : List Nat) (r s l : Nat) :
    Ef (α :: a) r s l (β :: b) = Ef a r s l b + ind (isX α β) * EpR a r s l b
      + ind (isZ α β) * EpS a r s l b + ind (isY α β) * EpL a r s l b := by
  unfold Ef EpR EpS EpL
  rw [cnt2_cons, cnt2_cons, cnt2_cons, C_add_bv, C_add_bv, C_add_bv]
  generalize C (cnt2 isX a b) r = X
  generalize C (cnt2 isZ a b) s = Z
  generalize C (cnt2 isY a b) l = Y
  generalize Cp (cnt2 isX a b) r = X'
  generalize Cp (cnt2 isZ a b) s = Z'
  generalize Cp (cnt2 isY a b) l = Y'
  cases hα : Nat.beq α 0 with
  | true =>
    have hx : isX α β = false := by unfold isX; rw [hα]; rfl
    have hz : isZ α β = false := by unfold isZ; rw [hα]; rfl
    rw [hx, hz, ind_false]; ring
  | false =>
    have hy : isY α β = false := by unfold isY; rw [hα]; rfl
    rw [hy, ind_false]
    cases hβ : Nat.beq β 0 with
    | true =>
      have hx : isX α β = true := by unfold isX; rw [hα, hβ]; rfl
      have e0 : β = 0 := nbeq_eq hβ
      have hz : isZ α β = false := by unfold isZ; rw [hα, e0, nbeq_zero_of_ne hα]; rfl
      rw [hx, hz, ind_true, ind_false]; ring
    | false =>
      have hx : isX α β = false := by unfold isX; rw [hα, hβ]; rfl
      rw [hx, ind_false]; ring

/-! ## 2. Expansion over label words -/

/-- Value of a label at one position. -/
noncomputable def lab (t α β : Nat) : Int :=
  match t with
  | 0 => 1
  | 1 => ind (isX α β)
  | 2 => ind (isZ α β)
  | _ + 3 => ind (isY α β)

/-- `Π_p lab(σ_p, a_p, b_p)` -/
noncomputable def fprod : List Nat → List Nat → List Nat → Int
  | [], _, _ => 1
  | _ :: _, [], _ => 1
  | _ :: _, _ :: _, [] => 1
  | t :: σ, α :: a, β :: b => lab t α β * fprod σ a b

/-- Number of labels equal to `k`. -/
def lc (k : Nat) : List Nat → Nat
  | [] => 0
  | t :: σ => lc k σ + bv (Nat.beq t k)

/-- Indicator of the counts `(#1, #2, #3) = (r, s, l)`. -/
noncomputable def cw (r s l : Nat) (σ : List Nat) : Int :=
  ind (Nat.beq (lc 1 σ) r) * ind (Nat.beq (lc 2 σ) s) * ind (Nat.beq (lc 3 σ) l)

/-- `S 4 h` as four terms. -/
theorem S4 (h : Nat → Int) : S 4 h = h 0 + h 1 + h 2 + h 3 := by
  show 0 + h 0 + h 1 + h 2 + h 3 = h 0 + h 1 + h 2 + h 3
  ring

/-- Auxiliary: 0 for `r = 0`, otherwise `[m = r-1]`. -/
noncomputable def Ci (m : Nat) : Nat → Int
  | 0 => 0
  | r+1 => ind (Nat.beq m r)

theorem ind_beq_succ (m : Nat) : ∀ r, ind (Nat.beq (m+1) r) = Ci m r
  | 0 => rfl
  | _+1 => rfl

theorem expand : ∀ (n : Nat) (a b : List Nat), Word 4 n a → Word 4 n b → ∀ (r s l : Nat),
    Ef a r s l b = SW 4 n (fun σ => cw r s l σ * fprod σ a b) := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb r s l
    cases a with
    | cons _ _ => exact ha.elim
    | nil =>
      cases b with
      | cons _ _ => exact hb.elim
      | nil =>
        show C 0 r * C 0 s * C 0 l = ind (Nat.beq 0 r) * ind (Nat.beq 0 s) * ind (Nat.beq 0 l) * 1
        have e : ∀ k, C 0 k = ind (Nat.beq 0 k) := fun k => by cases k <;> rfl
        rw [e r, e s, e l]; ring
  | succ n ih =>
    intro a b ha hb r s l
    cases a with
    | nil => exact ha.elim
    | cons α a =>
      cases b with
      | nil => exact hb.elim
      | cons β b =>
        rw [Erec, SW_succ, S4]
        have ih' := fun r s l => ih a b ha.2 hb.2 r s l
        -- label 0
        have t0 : SW 4 n (fun σ => cw r s l (0 :: σ) * fprod (0 :: σ) (α :: a) (β :: b)) = Ef a r s l b := by
          rw [ih']
          apply SW_congr
          intro σ _
          show ind (Nat.beq (lc 1 σ) r) * ind (Nat.beq (lc 2 σ) s) * ind (Nat.beq (lc 3 σ) l)
              * (1 * fprod σ a b) = ind (Nat.beq (lc 1 σ) r) * ind (Nat.beq (lc 2 σ) s)
                * ind (Nat.beq (lc 3 σ) l) * fprod σ a b
          ring
        -- label 1
        have t1 : SW 4 n (fun σ => cw r s l (1 :: σ) * fprod (1 :: σ) (α :: a) (β :: b))
            = ind (isX α β) * EpR a r s l b := by
          have e : ∀ σ, Word 4 n σ → cw r s l (1 :: σ) * fprod (1 :: σ) (α :: a) (β :: b)
              = ind (isX α β) * (Ci (lc 1 σ) r * ind (Nat.beq (lc 2 σ) s)
                  * ind (Nat.beq (lc 3 σ) l) * fprod σ a b) := by
            intro σ _
            show ind (Nat.beq (lc 1 σ + 1) r) * ind (Nat.beq (lc 2 σ) s) * ind (Nat.beq (lc 3 σ) l)
                * (ind (isX α β) * fprod σ a b) = _
            rw [ind_beq_succ]; ring
          rw [SW_congr e, SW_mul]
          unfold EpR
          cases r with
          | zero =>
            have e2 : ∀ σ, Word 4 n σ → Ci (lc 1 σ) 0 * ind (Nat.beq (lc 2 σ) s)
                * ind (Nat.beq (lc 3 σ) l) * fprod σ a b = 0 := fun σ _ => by
              show 0 * ind (Nat.beq (lc 2 σ) s) * ind (Nat.beq (lc 3 σ) l) * fprod σ a b = 0; ring
            rw [SW_eq_zero e2]
            show ind (isX α β) * 0 = ind (isX α β) * (0 * C (cnt2 isZ a b) s * C (cnt2 isY a b) l)
            ring
          | succ r =>
            show ind (isX α β) * SW 4 n (fun σ => ind (Nat.beq (lc 1 σ) r) * ind (Nat.beq (lc 2 σ) s)
                * ind (Nat.beq (lc 3 σ) l) * fprod σ a b) = ind (isX α β) * Ef a r s l b
            rw [ih' r s l]; rfl
        -- label 2
        have t2 : SW 4 n (fun σ => cw r s l (2 :: σ) * fprod (2 :: σ) (α :: a) (β :: b))
            = ind (isZ α β) * EpS a r s l b := by
          have e : ∀ σ, Word 4 n σ → cw r s l (2 :: σ) * fprod (2 :: σ) (α :: a) (β :: b)
              = ind (isZ α β) * (ind (Nat.beq (lc 1 σ) r) * Ci (lc 2 σ) s
                  * ind (Nat.beq (lc 3 σ) l) * fprod σ a b) := by
            intro σ _
            show ind (Nat.beq (lc 1 σ) r) * ind (Nat.beq (lc 2 σ + 1) s) * ind (Nat.beq (lc 3 σ) l)
                * (ind (isZ α β) * fprod σ a b) = _
            rw [ind_beq_succ]; ring
          rw [SW_congr e, SW_mul]
          unfold EpS
          cases s with
          | zero =>
            have e2 : ∀ σ, Word 4 n σ → ind (Nat.beq (lc 1 σ) r) * Ci (lc 2 σ) 0
                * ind (Nat.beq (lc 3 σ) l) * fprod σ a b = 0 := fun σ _ => by
              show ind (Nat.beq (lc 1 σ) r) * 0 * ind (Nat.beq (lc 3 σ) l) * fprod σ a b = 0; ring
            rw [SW_eq_zero e2]
            show ind (isZ α β) * 0 = ind (isZ α β) * (C (cnt2 isX a b) r * 0 * C (cnt2 isY a b) l)
            ring
          | succ s =>
            show ind (isZ α β) * SW 4 n (fun σ => ind (Nat.beq (lc 1 σ) r) * ind (Nat.beq (lc 2 σ) s)
                * ind (Nat.beq (lc 3 σ) l) * fprod σ a b) = ind (isZ α β) * Ef a r s l b
            rw [ih' r s l]; rfl
        -- label 3
        have t3 : SW 4 n (fun σ => cw r s l (3 :: σ) * fprod (3 :: σ) (α :: a) (β :: b))
            = ind (isY α β) * EpL a r s l b := by
          have e : ∀ σ, Word 4 n σ → cw r s l (3 :: σ) * fprod (3 :: σ) (α :: a) (β :: b)
              = ind (isY α β) * (ind (Nat.beq (lc 1 σ) r) * ind (Nat.beq (lc 2 σ) s)
                  * Ci (lc 3 σ) l * fprod σ a b) := by
            intro σ _
            show ind (Nat.beq (lc 1 σ) r) * ind (Nat.beq (lc 2 σ) s) * ind (Nat.beq (lc 3 σ + 1) l)
                * (ind (isY α β) * fprod σ a b) = _
            rw [ind_beq_succ]; ring
          rw [SW_congr e, SW_mul]
          unfold EpL
          cases l with
          | zero =>
            have e2 : ∀ σ, Word 4 n σ → ind (Nat.beq (lc 1 σ) r) * ind (Nat.beq (lc 2 σ) s)
                * Ci (lc 3 σ) 0 * fprod σ a b = 0 := fun σ _ => by
              show ind (Nat.beq (lc 1 σ) r) * ind (Nat.beq (lc 2 σ) s) * 0 * fprod σ a b = 0; ring
            rw [SW_eq_zero e2]
            show ind (isY α β) * 0 = ind (isY α β) * (C (cnt2 isX a b) r * C (cnt2 isZ a b) s * 0)
            ring
          | succ l =>
            show ind (isY α β) * SW 4 n (fun σ => ind (Nat.beq (lc 1 σ) r) * ind (Nat.beq (lc 2 σ) s)
                * ind (Nat.beq (lc 3 σ) l) * fprod σ a b) = ind (isY α β) * Ef a r s l b
            rw [ih' r s l]; rfl
        rw [t0, t1, t2, t3]

end BinaryQECC
