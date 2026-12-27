import BinaryQECC.Method.LocalStepExtra

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option synthInstance.maxSize 1024

/-! # Words of full support

* `parity`: the sum of a 0/1 function invariant under translation by `a ≠ 0` is even (the involution
  `b ↦ b + a` has no fixed point).
* `plotkin_up`: for a function `φ` supported on words of weight `n`,
  `3 Σ_{u,v} φ(u)φ(v) wt(u+v) ≤ 2n (Σ φ)²`, by induction on `n` from
  `(f₁+f₂+f₃)² ≤ 3(f₁²+f₂²+f₃²)` in each coordinate. -/

namespace BinaryQECC

/-! ## 1. Parity -/

theorem parity : ∀ (n : Nat) (a : List Nat), Word 4 n a → weq a (zeros n) = false →
    ∀ f : List Nat → Int, (∀ u, Word 4 n u → f (wop x4 u a) = f u) → ∃ X, SW 4 n f = 2 * X
  | 0, [], _, h0, _, _ => by
    have e : weq ([] : List Nat) (zeros 0) = true := weq_refl []
    rw [e] at h0; exact nomatch h0
  | 0, _ :: _, h, _, _, _ => h.elim
  | _+1, [], h, _, _, _ => h.elim
  | n+1, α :: a, ha, h0, f, hf => by
    rw [SW_succ, S4]
    cases hα : Nat.beq α 0 with
    | true =>
      have e := nbeq_eq hα
      subst e
      have h0' : weq a (zeros n) = false := h0
      have key : ∀ β, β < 4 → ∃ X, SW 4 n (fun x => f (β :: x)) = 2 * X := fun β hβ =>
        parity n a ha.2 h0' (fun x => f (β :: x)) (fun u hu => by
          have h1 := hf (β :: u) ⟨hβ, hu⟩
          have e2 : wop x4 (β :: u) (0 :: a) = β :: wop x4 u a := by
            show x4 β 0 :: wop x4 u a = _
            rw [x4_zero hβ]
          rw [e2] at h1
          exact h1)
      obtain ⟨X0, e0⟩ := key 0 (by decide)
      obtain ⟨X1, e1⟩ := key 1 (by decide)
      obtain ⟨X2, e2⟩ := key 2 (by decide)
      obtain ⟨X3, e3⟩ := key 3 (by decide)
      rw [e0, e1, e2, e3]
      exact ⟨X0 + X1 + X2 + X3, by ring⟩
    | false =>
      have key : ∀ β, β < 4 → SW 4 n (fun x => f (x4 β α :: x)) = SW 4 n (fun x => f (β :: x)) := by
        intro β hβ
        rw [← SW_shift gf4_grp ha.2 (fun x => f (x4 β α :: x))]
        apply SW_congr
        intro u hu
        exact hf (β :: u) ⟨hβ, hu⟩
      rcases lt4_cases ha.1 with e | e | e | e <;> subst e
      · exact nomatch hα
      · have k0 : SW 4 n (fun x => f (1 :: x)) = SW 4 n (fun x => f (0 :: x)) := key 0 (by decide)
        have k2 : SW 4 n (fun x => f (3 :: x)) = SW 4 n (fun x => f (2 :: x)) := key 2 (by decide)
        rw [k0, k2]
        exact ⟨SW 4 n (fun x => f (0 :: x)) + SW 4 n (fun x => f (2 :: x)), by ring⟩
      · have k0 : SW 4 n (fun x => f (2 :: x)) = SW 4 n (fun x => f (0 :: x)) := key 0 (by decide)
        have k1 : SW 4 n (fun x => f (3 :: x)) = SW 4 n (fun x => f (1 :: x)) := key 1 (by decide)
        rw [k0, k1]
        exact ⟨SW 4 n (fun x => f (0 :: x)) + SW 4 n (fun x => f (1 :: x)), by ring⟩
      · have k0 : SW 4 n (fun x => f (3 :: x)) = SW 4 n (fun x => f (0 :: x)) := key 0 (by decide)
        have k1 : SW 4 n (fun x => f (2 :: x)) = SW 4 n (fun x => f (1 :: x)) := key 1 (by decide)
        rw [k0, k1]
        exact ⟨SW 4 n (fun x => f (0 :: x)) + SW 4 n (fun x => f (1 :: x)), by ring⟩

/-! ## 2. Sums of pair distances -/

/-- Functions supported on words of full weight `n`. -/
def Full (n : Nat) (φ : List Nat → Int) : Prop := ∀ u, Word 4 n u → wt u ≠ n → φ u = 0

/-- `Σ_{u,v} f(u) g(v) wt(u+v)` -/
noncomputable def Bf (n : Nat) (f g : List Nat → Int) : Int :=
  SW 4 n (fun u => SW 4 n (fun v => f u * g v * ((wt (wop x4 u v) : Nat) : Int)))

/-- Distance of two letters. -/
noncomputable def dl (α β : Nat) : Int := ((dn (Nat.beq (x4 α β) 0) : Nat) : Int)

theorem SW_S4 (n : Nat) (h : Nat → List Nat → Int) :
    SW 4 n (fun x => S 4 (fun α => h α x)) = S 4 (fun α => SW 4 n (h α)) := by
  have e : ∀ x, Word 4 n x → S 4 (fun α => h α x) = h 0 x + h 1 x + h 2 x + h 3 x := fun x _ => S4 _
  rw [SW_congr e, SW_add, SW_add, SW_add, S4]

theorem Bf_S4l (n : Nat) (h : Nat → List Nat → Int) (g : List Nat → Int) :
    Bf n (fun u => S 4 (fun α => h α u)) g = S 4 (fun α => Bf n (h α) g) := by
  unfold Bf
  have e : ∀ u, Word 4 n u → SW 4 n (fun v => S 4 (fun α => h α u) * g v * ((wt (wop x4 u v) : Nat) : Int))
      = S 4 (fun α => SW 4 n (fun v => h α u * g v * ((wt (wop x4 u v) : Nat) : Int))) := by
    intro u _
    rw [← SW_S4]
    apply SW_congr
    intro v _
    rw [S4, S4]; ring
  rw [SW_congr e, SW_S4]

theorem Bf_S4r (n : Nat) (f : List Nat → Int) (h : Nat → List Nat → Int) :
    Bf n f (fun v => S 4 (fun β => h β v)) = S 4 (fun β => Bf n f (h β)) := by
  unfold Bf
  have e : ∀ u, Word 4 n u → SW 4 n (fun v => f u * S 4 (fun β => h β v) * ((wt (wop x4 u v) : Nat) : Int))
      = S 4 (fun β => SW 4 n (fun v => f u * h β v * ((wt (wop x4 u v) : Nat) : Int))) := by
    intro u _
    rw [← SW_S4]
    apply SW_congr
    intro v _
    rw [S4, S4]; ring
  rw [SW_congr e, SW_S4]

theorem Bf_succ (n : Nat) (f g : List Nat → Int) :
    Bf (n+1) f g = S 4 (fun α => S 4 (fun β => Bf n (fun x => f (α :: x)) (fun y => g (β :: y))
      + dl α β * (SW 4 n (fun x => f (α :: x)) * SW 4 n (fun y => g (β :: y))))) := by
  unfold Bf
  rw [SW_succ 4 n (fun u => SW 4 (n+1) (fun v => f u * g v * ((wt (wop x4 u v) : Nat) : Int)))]
  apply S_congr
  intro α _
  have e : ∀ x, Word 4 n x → SW 4 (n+1) (fun v => f (α :: x) * g v * ((wt (wop x4 (α :: x) v) : Nat) : Int))
      = S 4 (fun β => SW 4 n (fun y => f (α :: x) * g (β :: y) * ((wt (wop x4 x y) : Nat) : Int)
          + dl α β * f (α :: x) * g (β :: y))) := by
    intro x _
    rw [SW_succ]
    apply S_congr
    intro β _
    apply SW_congr
    intro y _
    show f (α :: x) * g (β :: y) * ((wt (wop x4 x y) + dn (Nat.beq (x4 α β) 0) : Nat) : Int) = _
    rw [Int.natCast_add]
    unfold dl
    ring
  rw [SW_congr e, SW_S4]
  apply S_congr
  intro β _
  have e2 : ∀ x, Word 4 n x → SW 4 n (fun y => f (α :: x) * g (β :: y) * ((wt (wop x4 x y) : Nat) : Int)
        + dl α β * f (α :: x) * g (β :: y))
      = SW 4 n (fun y => f (α :: x) * g (β :: y) * ((wt (wop x4 x y) : Nat) : Int))
        + dl α β * f (α :: x) * SW 4 n (fun y => g (β :: y)) := by
    intro x _
    rw [SW_add, SW_mul]
  rw [SW_congr e2, SW_add, SW_mul_right, SW_mul]
  ring

theorem dl_sum (F : Nat → Int) :
    S 4 (fun α => S 4 (fun β => dl α β * (F α * F β)))
      = 2 * (F 0 * F 1 + F 0 * F 2 + F 0 * F 3 + F 1 * F 2 + F 1 * F 3 + F 2 * F 3) := by
  rw [S4, S4, S4, S4, S4]
  have d00 : dl 0 0 = 0 := rfl
  have d01 : dl 0 1 = 1 := rfl
  have d02 : dl 0 2 = 1 := rfl
  have d03 : dl 0 3 = 1 := rfl
  have d10 : dl 1 0 = 1 := rfl
  have d11 : dl 1 1 = 0 := rfl
  have d12 : dl 1 2 = 1 := rfl
  have d13 : dl 1 3 = 1 := rfl
  have d20 : dl 2 0 = 1 := rfl
  have d21 : dl 2 1 = 1 := rfl
  have d22 : dl 2 2 = 0 := rfl
  have d23 : dl 2 3 = 1 := rfl
  have d30 : dl 3 0 = 1 := rfl
  have d31 : dl 3 1 = 1 := rfl
  have d32 : dl 3 2 = 1 := rfl
  have d33 : dl 3 3 = 0 := rfl
  rw [d00, d01, d02, d03, d10, d11, d12, d13, d20, d21, d22, d23, d30, d31, d32, d33]
  ring

theorem wt_cons_ne {n : Nat} {α : Nat} {u : List Nat} (hu : Word 4 n u) (h : wt u ≠ n) : wt (α :: u) ≠ n + 1 := by
  intro e
  have e1 : wt u + dn (Nat.beq α 0) = n + 1 := e
  cases hb : Nat.beq α 0 with
  | true =>
    rw [hb] at e1
    have e2 : wt u = n + 1 := e1
    have := wt_le hu
    rw [e2] at this
    exact absurd this (Nat.lt_irrefl n)
  | false =>
    rw [hb] at e1
    exact h (Nat.succ.inj e1)

theorem wt_zero_cons_ne {n : Nat} {u : List Nat} (hu : Word 4 n u) : wt (0 :: u) ≠ n + 1 := by
  intro e
  have e1 : wt u = n + 1 := e
  have := wt_le hu
  rw [e1] at this
  exact absurd this (Nat.lt_irrefl n)

/-- **Plotkin-type inequality for full support**: `3 Σ φφ wt ≤ 2n (Σφ)²`. -/
theorem plotkin_up : ∀ (n : Nat) (φ : List Nat → Int), Full n φ →
    3 * Bf n φ φ ≤ 2 * (n : Int) * (SW 4 n φ * SW 4 n φ)
  | 0, φ, _ => by
    show 3 * (φ [] * φ [] * 0) ≤ 2 * 0 * (φ [] * φ [])
    exact zle_of_eq (by ring)
  | n+1, φ, hφ => by
    have hψ : Full n (fun x => S 4 (fun α => φ (α :: x))) := by
      intro u hu hne
      apply S_eq_zero
      intro α hα
      exact hφ (α :: u) ⟨hα, hu⟩ (wt_cons_ne hu hne)
    have ih := plotkin_up n _ hψ
    have hF0 : SW 4 n (fun x => φ (0 :: x)) = 0 :=
      SW_eq_zero (fun x hx => hφ (0 :: x) ⟨by decide, hx⟩ (wt_zero_cons_ne hx))
    have hB : Bf (n+1) φ φ = Bf n (fun x => S 4 (fun α => φ (α :: x))) (fun x => S 4 (fun α => φ (α :: x)))
        + S 4 (fun α => S 4 (fun β => dl α β * (SW 4 n (fun x => φ (α :: x)) * SW 4 n (fun y => φ (β :: y))))) := by
      rw [Bf_succ, Bf_S4l]
      have e : ∀ α, α < 4 → Bf n (fun x => φ (α :: x)) (fun x => S 4 (fun β => φ (β :: x)))
          = S 4 (fun β => Bf n (fun x => φ (α :: x)) (fun y => φ (β :: y))) := fun α _ => Bf_S4r _ _ _
      rw [S_congr e]
      have e2 : ∀ α, α < 4 → S 4 (fun β => Bf n (fun x => φ (α :: x)) (fun y => φ (β :: y))
            + dl α β * (SW 4 n (fun x => φ (α :: x)) * SW 4 n (fun y => φ (β :: y))))
          = S 4 (fun β => Bf n (fun x => φ (α :: x)) (fun y => φ (β :: y)))
            + S 4 (fun β => dl α β * (SW 4 n (fun x => φ (α :: x)) * SW 4 n (fun y => φ (β :: y)))) :=
        fun α _ => S_add _ _ _
      rw [S_congr e2, S_add]
    have hS : SW 4 (n+1) φ = SW 4 n (fun x => S 4 (fun α => φ (α :: x))) := by
      rw [SW_succ, SW_S4]
    rw [hB, hS, SW_S4, dl_sum (fun α => SW 4 n (fun x => φ (α :: x)))]
    rw [SW_S4] at ih
    rw [S4] at ih ⊢
    rw [hF0] at ih ⊢
    have e1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := rfl
    rw [e1]
    have q1 := zsq_nonneg (SW 4 n (fun x => φ (1 :: x)) - SW 4 n (fun x => φ (2 :: x)))
    have q2 := zsq_nonneg (SW 4 n (fun x => φ (1 :: x)) - SW 4 n (fun x => φ (3 :: x)))
    have q3 := zsq_nonneg (SW 4 n (fun x => φ (2 :: x)) - SW 4 n (fun x => φ (3 :: x)))
    zlin (zadd_le_add ih (zadd_le_add q1 (zadd_le_add q2 q3)))

end BinaryQECC
