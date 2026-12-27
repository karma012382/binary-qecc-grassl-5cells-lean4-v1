import BinaryQECC.Method.LocalStep

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # Shadow words of weight two in a pure code: `2 S_2 ≤ n`

If the supports of two different shadow words `e, e'` of weight 2 meet, then `e + e' ∈ N = S^⊥` is a
nonzero word of weight at most 3, against purity.  So every coordinate lies in the support of at most one
shadow word of weight 2, and `2 S_2 = Σ_p #{e : e_p ≠ 0} ≤ n` (`shadow2_le`). -/

namespace BinaryQECC

/-- Coordinate `p` is not zero. -/
def nzAt : List Nat → Nat → Bool
  | [], _ => false
  | α :: _, 0 => !(Nat.beq α 0)
  | _ :: e, p+1 => nzAt e p

/-- Number of coordinates where both words are nonzero. -/
def isB (α β : Nat) : Bool := !(Nat.beq α 0) && !(Nat.beq β 0)

theorem S_head (f : Nat → Int) : ∀ n, S (n+1) f = f 0 + S n (fun p => f (p+1))
  | 0 => by show 0 + f 0 = f 0 + 0; ring
  | n+1 => by
    show S (n+1) f + f (n+1) = f 0 + (S n (fun p => f (p+1)) + f (n+1))
    rw [S_head f n]; ring

theorem dn_ind (b : Bool) : ((dn b : Nat) : Int) = ind (!b) := by cases b <;> rfl

theorem wtS : ∀ {n : Nat} {e : List Nat}, Word 4 n e → (wt e : Int) = S n (fun p => ind (nzAt e p))
  | 0, [], _ => rfl
  | 0, _ :: _, h => h.elim
  | _+1, [], h => h.elim
  | n+1, α :: e, h => by
    rw [S_head]
    show ((wt e + dn (Nat.beq α 0) : Nat) : Int) = ind (!(Nat.beq α 0)) + S n (fun p => ind (nzAt e p))
    rw [Int.natCast_add, dn_ind, wtS (n := n) h.2]; ring

theorem let_ov {β γ : Nat} (hb : β < 4) (hg : γ < 4) :
    dn (Nat.beq (x4 β γ) 0) + bv (isB β γ) ≤ dn (Nat.beq β 0) + dn (Nat.beq γ 0) := by
  rcases lt4_cases hb with e | e | e | e <;> subst e <;>
  rcases lt4_cases hg with e | e | e | e <;> subst e <;> decide

theorem wt_ov : ∀ {n : Nat} {x y : List Nat}, Word 4 n x → Word 4 n y →
    wt (wop x4 x y) + cnt2 isB x y ≤ wt x + wt y
  | 0, [], [], _, _ => Nat.le_refl 0
  | 0, [], _ :: _, _, h => h.elim
  | 0, _ :: _, _, h, _ => h.elim
  | _+1, [], _, h, _ => h.elim
  | _+1, _ :: _, [], _, h => h.elim
  | _+1, β :: x, γ :: y, hx, hy => by
    show (wt (wop x4 x y) + dn (Nat.beq (x4 β γ) 0)) + (cnt2 isB x y + bv (isB β γ))
      ≤ (wt x + dn (Nat.beq β 0)) + (wt y + dn (Nat.beq γ 0))
    rw [nadd2, nadd2 (wt x)]
    exact Nat.add_le_add (wt_ov hx.2 hy.2) (let_ov hx.1 hy.1)

theorem ov_pos : ∀ {x y : List Nat} (p : Nat), nzAt x p = true → nzAt y p = true → 1 ≤ cnt2 isB x y
  | [], _, _, h, _ => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | β :: x, γ :: y, 0, h1, h2 => by
    show 1 ≤ cnt2 isB x y + bv (!(Nat.beq β 0) && !(Nat.beq γ 0))
    have e1 : (!(Nat.beq β 0)) = true := h1
    have e2 : (!(Nat.beq γ 0)) = true := h2
    rw [e1, e2]; exact Nat.le_add_left 1 _
  | _ :: x, _ :: y, p+1, h1, h2 => Nat.le_trans (ov_pos (x := x) (y := y) p h1 h2) (Nat.le_add_right _ _)

/-- At most one shadow word of weight 2 covers a given coordinate. -/
theorem sh2_unique {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) (hp : QPure n St 4) (p : Nat) :
    ∀ x y, Word 4 n x → Word 4 n y →
      (shadowB n St x && Nat.beq (wt x) 2 && nzAt x p) = true →
      (shadowB n St y && Nat.beq (wt y) 2 && nzAt y p) = true → x = y := by
  intro x y hx hy h1 h2
  have hxS : shadowB n St x = true := band_left (band_left h1)
  have hyS : shadowB n St y = true := band_left (band_left h2)
  have hx2 : wt x = 2 := nbeq_eq (band_right (band_left h1))
  have hy2 : wt y = 2 := nbeq_eq (band_right (band_left h2))
  have hu : Word 4 n (wop x4 x y) := word_wop gf4_grp.ad_lt hx hy
  have hN : normB n St (wop x4 x y) = true := by
    apply (norm_spec hS hu).2
    intro s hs hsS
    rw [chw_symm gf4_pairing n s (wop x4 x y) hs hu, chw_mul gf4_pairing n x y s hx hy hs,
      chw_symm gf4_pairing n x s hx hs, chw_symm gf4_pairing n y s hy hs,
      (shadow_spec hS hx).1 hxS s hs hsS, (shadow_spec hS hy).1 hyS s hs hsS, sg_mul_self]
  have h3 := wt_ov hx hy
  have h4 := ov_pos p (band_right h1) (band_right h2)
  rw [hx2, hy2] at h3
  have h5 : wt (wop x4 x y) + 1 ≤ 4 := Nat.le_trans (Nat.add_le_add_left h4 _) h3
  have h0 : wt (wop x4 x y) = 0 := hp _ hu hN h5
  have h6 : weq (wop x4 x y) (zeros n) = true := by rw [weq_zeros hu, h0, nbeq_refl]
  rw [weq_wop_zeros hy hx] at h6
  exact weq_eq h6

/-- **`2 S_2 ≤ n`** -/
theorem shadow2_le {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) (hp : QPure n St 4) :
    2 * wd 4 n (shadowB n St) 2 ≤ (n : Int) := by
  unfold wd
  rw [← SW_mul]
  have e1 : ∀ e, Word 4 n e → 2 * (ind (shadowB n St e) * ind (Nat.beq (wt e) 2))
      = S n (fun p => ind (shadowB n St e && Nat.beq (wt e) 2 && nzAt e p)) := by
    intro e he
    have e2 : ∀ p, p < n → ind (shadowB n St e && Nat.beq (wt e) 2 && nzAt e p)
        = ind (shadowB n St e && Nat.beq (wt e) 2) * ind (nzAt e p) := fun p _ => ind_and _ _
    rw [S_congr e2, S_mul, ← wtS he, ind_and]
    cases h : Nat.beq (wt e) 2 with
    | false => rw [ind_false]; ring
    | true => rw [nbeq_eq h, ind_true]; show 2 * (ind (shadowB n St e) * 1) = ind (shadowB n St e) * 1 * 2; ring
  rw [SW_congr e1, SW_S_swap]
  have e3 : S n (fun _ => (1 : Int)) = (n : Int) := by rw [S_const]; ring
  rw [← e3]
  apply S_le
  intro p _
  exact SW_le_one _ (sh2_unique hS hp p)

theorem zle_of_lt_succ {a b : Int} (h : a < b + 1) : a ≤ b := by
  have := zadd_one_le_of_lt h; zlin this

/-- For a pure code `S_2 ≤ hf` whenever `n ≤ 2 hf + 1`. -/
theorem shadow2_hf {n hf : Nat} {St : List Nat → Bool} (hS : IsStab n St) (hp : QPure n St 4)
    (hn : n ≤ 2 * hf + 1) : wd 4 n (shadowB n St) 2 ≤ (hf : Int) := by
  have h1 := shadow2_le hS hp
  have h2 : (n : Int) ≤ 2 * (hf : Int) + 1 := by
    have := zcast_le hn
    rw [Int.natCast_add, Int.natCast_mul] at this
    exact this
  have h3 : 2 * wd 4 n (shadowB n St) 2 < 2 * ((hf : Int) + 1) := by
    apply zlt_of_add_one_le; zlin (zle_trans h1 h2)
  have h4 : wd 4 n (shadowB n St) 2 < (hf : Int) + 1 := by
    rcases zle_or_lt ((hf : Int) + 1) (wd 4 n (shadowB n St) 2) with h5 | h5
    · exact absurd (zlt_of_lt_of_le h3 (zmul_le_mul_left (by decide) h5)) (zlt_irrefl _)
    · exact h5
  exact zle_of_lt_succ h4

end BinaryQECC
