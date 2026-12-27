import BinaryQECC.Method.FullSupport

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option synthInstance.maxSize 1024

/-! # Pair counts `T(a)` and the inequality for the even case of `[[34,25]]`

`φ(u) = [u ∈ S][wt u = n]`, `T(a) = Σ_u φ(u) φ(u+a)`, `m = Σ φ = A_n`.
* `Bf_T`: the sum of pair distances is `Σ_a wt(a) T(a)`; `T_sum`: `Σ_a T(a) = m²`; `T_zero`: `T(0) = m`.
* `T_notS`: `T(a) = 0` for `a ∉ S`; `T_eq`: `T(a) = Σ_b [b ∈ S] ocC(wt b, wt(b+a))` for `a ∈ S`.
* `T_even`: `T(a)` is even for `a ≠ 0`.
* `plotkin34`: if the remaining weights lie in `{18, 20, 22} ∪ [24, 34]` and `T(a) ≤ 2, 6, 4` for `a` of
  weight 18, 20, 22, then `1936 + 36 A₁₈ + 72 A₂₀ + 24 A₂₂ - 104 A₃₄ ≥ 0`. -/

namespace BinaryQECC
-- Numerals of this file that `ring` reads as numbers.
section
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n]
instance (ρ : List R) : Reify ρ (12 : R) (.num 12) ρ := reifyNum ρ 12
instance (ρ : List R) : Reify ρ (18 : R) (.num 18) ρ := reifyNum ρ 18
instance (ρ : List R) : Reify ρ (20 : R) (.num 20) ρ := reifyNum ρ 20
instance (ρ : List R) : Reify ρ (22 : R) (.num 22) ρ := reifyNum ρ 22
instance (ρ : List R) : Reify ρ (24 : R) (.num 24) ρ := reifyNum ρ 24
instance (ρ : List R) : Reify ρ (34 : R) (.num 34) ρ := reifyNum ρ 34
instance (ρ : List R) : Reify ρ (36 : R) (.num 36) ρ := reifyNum ρ 36
instance (ρ : List R) : Reify ρ (72 : R) (.num 72) ρ := reifyNum ρ 72
instance (ρ : List R) : Reify ρ (104 : R) (.num 104) ρ := reifyNum ρ 104
instance (ρ : List R) : Reify ρ (1936 : R) (.num 1936) ρ := reifyNum ρ 1936
end
end BinaryQECC

namespace BinaryQECC

noncomputable def phiB (n : Nat) (St : List Nat → Bool) (u : List Nat) : Int :=
  ind (St u) * ind (Nat.beq (wt u) n)

noncomputable def Tp (n : Nat) (St : List Nat → Bool) (a : List Nat) : Int :=
  SW 4 n (fun u => phiB n St u * phiB n St (wop x4 u a))

/-- Additional column of the pair-count steps: both words have full support. -/
noncomputable def ocC (n : Nat) (j h : Nat) : Int := ind (Nat.beq j n) * ind (Nat.beq h n)

/-- Coefficients `g` of the inequality `plotkin34`. -/
noncomputable def gP (k : Nat) : Int :=
  36 * ind (Nat.beq k 18) + 72 * ind (Nat.beq k 20) + 24 * ind (Nat.beq k 22) - 104 * ind (Nat.beq k 34)

/-- Additional column of the removal step: `g(j) + g(h')`. -/
noncomputable def ocP (j h : Nat) : Int := gP j + gP h

theorem wt_zeros : ∀ n : Nat, wt (zeros n) = 0
  | 0 => rfl
  | n+1 => by show wt (zeros n) + dn (Nat.beq 0 0) = 0; rw [wt_zeros n]; rfl

section T
variable {n : Nat} {St : List Nat → Bool}

theorem phiB_full : Full n (phiB n St) := by
  intro u _ hne
  show ind (St u) * ind (Nat.beq (wt u) n) = 0
  rw [nbeq_false hne, ind_false]; ring

theorem Tp_nonneg (a : List Nat) : 0 ≤ Tp n St a :=
  SW_nonneg (fun _ _ => zmul_nonneg (zmul_nonneg (ind_nonneg _) (ind_nonneg _))
    (zmul_nonneg (ind_nonneg _) (ind_nonneg _)))

theorem wop_back {u v : List Nat} (hu : Word 4 n u) (hv : Word 4 n v) : wop x4 u (wop x4 v u) = v := by
  rw [wop_comm hu (word_wop gf4_grp.ad_lt hv hu), wop_assoc hv hu hu, wop_self hu, wop_zr hv]

theorem wop_twice {u a : List Nat} (hu : Word 4 n u) (ha : Word 4 n a) : wop x4 (wop x4 u a) a = u := by
  rw [wop_assoc hu ha ha, wop_self ha, wop_zr hu]

theorem Bf_T : Bf n (phiB n St) (phiB n St) = SW 4 n (fun a => ((wt a : Nat) : Int) * Tp n St a) := by
  unfold Bf Tp
  have e : ∀ u, Word 4 n u → SW 4 n (fun v => phiB n St u * phiB n St v * ((wt (wop x4 u v) : Nat) : Int))
      = SW 4 n (fun v => ((wt v : Nat) : Int) * (phiB n St u * phiB n St (wop x4 u v))) := by
    intro u hu
    calc SW 4 n (fun v => phiB n St u * phiB n St v * ((wt (wop x4 u v) : Nat) : Int))
        = SW 4 n (fun v => phiB n St u * phiB n St (wop x4 v u) * ((wt (wop x4 u (wop x4 v u)) : Nat) : Int)) :=
          (SW_shift gf4_grp hu _).symm
      _ = SW 4 n (fun v => ((wt v : Nat) : Int) * (phiB n St u * phiB n St (wop x4 u v))) :=
          SW_congr (fun v hv => by rw [wop_back hu hv, wop_comm hv hu]; ring)
  rw [SW_congr e, SW_swap]
  apply SW_congr
  intro a _
  rw [SW_mul]

theorem T_sum : SW 4 n (fun a => Tp n St a) = SW 4 n (phiB n St) * SW 4 n (phiB n St) := by
  unfold Tp
  rw [SW_swap]
  have e : ∀ u, Word 4 n u → SW 4 n (fun a => phiB n St u * phiB n St (wop x4 u a))
      = phiB n St u * SW 4 n (phiB n St) := by
    intro u hu
    rw [SW_mul]
    have h2 : SW 4 n (fun a => phiB n St (wop x4 u a)) = SW 4 n (phiB n St) :=
      calc SW 4 n (fun a => phiB n St (wop x4 u a)) = SW 4 n (fun a => phiB n St (wop x4 a u)) :=
            SW_congr (fun a ha => by rw [wop_comm hu ha])
        _ = SW 4 n (phiB n St) := SW_shift gf4_grp hu (phiB n St)
    rw [h2]
  rw [SW_congr e, SW_mul_right]

theorem T_zero : Tp n St (zeros n) = SW 4 n (phiB n St) := by
  unfold Tp
  apply SW_congr
  intro u hu
  rw [wop_zr hu]
  unfold phiB
  cases St u <;> cases Nat.beq (wt u) n <;> rfl

theorem T_notS (hS : IsStab n St) {a : List Nat} (ha : Word 4 n a) (haS : St a = false) : Tp n St a = 0 := by
  unfold Tp
  apply SW_eq_zero
  intro u hu
  unfold phiB
  cases huS : St u with
  | false => rw [ind_false]; ring
  | true =>
    have e : St (wop x4 u a) = false := by
      rw [wop_comm hu ha, mem_shift gf4_grp hS.add ha hu huS]; exact haS
    rw [e, ind_false]; ring

theorem T_eq (hS : IsStab n St) {a : List Nat} (ha : Word 4 n a) (haS : St a = true) :
    Tp n St a = SW 4 n (fun b => ind (St b) * ocC n (wt b) (wt (wop x4 b a))) := by
  unfold Tp
  apply SW_congr
  intro u hu
  unfold phiB ocC
  rw [mem_shift gf4_grp hS.add hu ha haS]
  cases St u with
  | false => rw [ind_false]; ring
  | true => rw [ind_true]; ring

theorem T_even {a : List Nat} (ha : Word 4 n a) (ha0 : weq a (zeros n) = false) :
    ∃ X, Tp n St a = 2 * X := by
  unfold Tp
  apply parity n a ha ha0
  intro u hu
  rw [wop_twice hu ha]
  ring

end T

/-! ## 1. The inequality for `n = 34` -/

theorem gP_sum {St : List Nat → Bool} :
    SW 4 34 (fun b => ind (St b) * gP (wt b))
      = 36 * wd 4 34 St 18 + 72 * wd 4 34 St 20 + 24 * wd 4 34 St 22 - 104 * wd 4 34 St 34 := by
  unfold wd
  have e : ∀ b, Word 4 34 b → ind (St b) * gP (wt b)
      = 36 * (ind (St b) * ind (Nat.beq (wt b) 18)) + 72 * (ind (St b) * ind (Nat.beq (wt b) 20))
        + 24 * (ind (St b) * ind (Nat.beq (wt b) 22)) - 104 * (ind (St b) * ind (Nat.beq (wt b) 34)) := by
    intro b _; unfold gP; ring
  rw [SW_congr e, SW_sub, SW_add, SW_add, SW_mul, SW_mul, SW_mul, SW_mul]

theorem plotkin34 {St : List Nat → Bool} (hS : IsStab 34 St)
    (hJ : ∀ a, Word 4 34 a → St a = true → weq a (zeros 34) = false →
      wt a = 18 ∨ wt a = 20 ∨ wt a = 22 ∨ 24 ≤ wt a)
    (h18 : ∀ a, Word 4 34 a → St a = true → wt a = 18 → Tp 34 St a ≤ 2)
    (h20 : ∀ a, Word 4 34 a → St a = true → wt a = 20 → Tp 34 St a ≤ 6)
    (h22 : ∀ a, Word 4 34 a → St a = true → wt a = 22 → Tp 34 St a ≤ 4) :
    0 ≤ 1936 + SW 4 34 (fun b => ind (St b) * gP (wt b)) := by
  have hpt : ∀ a, Word 4 34 a →
      24 * Tp 34 St a - 24 * (ind (weq a (zeros 34)) * Tp 34 St a)
        - (12 * (ind (St a) * ind (Nat.beq (wt a) 18)) + 24 * (ind (St a) * ind (Nat.beq (wt a) 20))
          + 8 * (ind (St a) * ind (Nat.beq (wt a) 22)))
      ≤ ((wt a : Nat) : Int) * Tp 34 St a := by
    intro a ha
    have hT := Tp_nonneg (n := 34) (St := St) a
    cases h0 : weq a (zeros 34) with
    | true =>
      have e := weq_eq h0
      subst e
      show 24 * Tp 34 St (zeros 34) - 24 * (1 * Tp 34 St (zeros 34))
        - (12 * (ind (St (zeros 34)) * 0) + 24 * (ind (St (zeros 34)) * 0) + 8 * (ind (St (zeros 34)) * 0))
        ≤ 0 * Tp 34 St (zeros 34)
      exact zle_of_eq (by ring)
    | false =>
      cases hs : St a with
      | false =>
        rw [T_notS hS ha hs, ind_false]
        exact zle_of_eq (by ring)
      | true =>
        rw [ind_false, ind_true]
        rcases hJ a ha hs h0 with e | e | e | e
        · have hb := h18 a ha hs e
          rw [e]
          show 24 * Tp 34 St a - 24 * (0 * Tp 34 St a) - (12 * (1 * 1) + 24 * (1 * 0) + 8 * (1 * 0))
            ≤ 18 * Tp 34 St a
          zlin (zmul_le_mul_left (c := 6) (by decide) hb)
        · have hb := h20 a ha hs e
          rw [e]
          show 24 * Tp 34 St a - 24 * (0 * Tp 34 St a) - (12 * (1 * 0) + 24 * (1 * 1) + 8 * (1 * 0))
            ≤ 20 * Tp 34 St a
          zlin (zmul_le_mul_left (c := 4) (by decide) hb)
        · have hb := h22 a ha hs e
          rw [e]
          show 24 * Tp 34 St a - 24 * (0 * Tp 34 St a) - (12 * (1 * 0) + 24 * (1 * 0) + 8 * (1 * 1))
            ≤ 22 * Tp 34 St a
          zlin (zmul_le_mul_left (c := 2) (by decide) hb)
        · have n18 : Nat.beq (wt a) 18 = false := nbeq_false (fun h => by rw [h] at e; exact absurd e (by decide))
          have n20 : Nat.beq (wt a) 20 = false := nbeq_false (fun h => by rw [h] at e; exact absurd e (by decide))
          have n22 : Nat.beq (wt a) 22 = false := nbeq_false (fun h => by rw [h] at e; exact absurd e (by decide))
          rw [n18, n20, n22, ind_false]
          have hw : (24 : Int) ≤ ((wt a : Nat) : Int) := zcast_le e
          have h2 := zmul_le_mul_left hT hw
          show 24 * Tp 34 St a - 24 * (0 * Tp 34 St a) - (12 * (1 * 0) + 24 * (1 * 0) + 8 * (1 * 0))
            ≤ ((wt a : Nat) : Int) * Tp 34 St a
          zlin h2
  have hlow := SW_le hpt
  rw [← Bf_T] at hlow
  have eL : SW 4 34 (fun a => 24 * Tp 34 St a - 24 * (ind (weq a (zeros 34)) * Tp 34 St a)
        - (12 * (ind (St a) * ind (Nat.beq (wt a) 18)) + 24 * (ind (St a) * ind (Nat.beq (wt a) 20))
          + 8 * (ind (St a) * ind (Nat.beq (wt a) 22))))
      = 24 * (SW 4 34 (phiB 34 St) * SW 4 34 (phiB 34 St)) - 24 * SW 4 34 (phiB 34 St)
        - (12 * wd 4 34 St 18 + 24 * wd 4 34 St 20 + 8 * wd 4 34 St 22) := by
    unfold wd
    rw [SW_sub, SW_sub, SW_mul, SW_mul, SW_point (word_zeros (by decide) 34), T_zero, T_sum,
      SW_add, SW_add, SW_mul, SW_mul, SW_mul]
  rw [eL] at hlow
  have hup := plotkin_up 34 (phiB 34 St) phiB_full
  have hm : SW 4 34 (phiB 34 St) = wd 4 34 St 34 := rfl
  have h34 : ((34 : Nat) : Int) = 34 := rfl
  rw [hm] at hlow hup
  rw [h34] at hup
  rw [gP_sum]
  have hsq := zsq_nonneg (wd 4 34 St 34 - 22)
  have h3 := zmul_le_mul_left (c := 3) (by decide) hlow
  have h4 := zmul_le_mul_left (c := 4) (by decide) hsq
  have h5 := zle_trans h3 hup
  zlin (zadd_le_add h5 h4)

end BinaryQECC
