import BinaryQECC.Method.Moments

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # Global linear step

Let `L` be the integer combination of the rows with the given multipliers.  If `L(0) < 0` and
`L(k) ≤ 0` for every remaining weight `k`, then `Σ_k L(k) A_k ≥ 0` is impossible.  Each row has a kind:
0 = equation (free multiplier), 1 = inequality (multiplier ≥ 0), 2 = switched off (multiplier 0).
The meaning of the rows is supplied in `Branch` by the MacWilliams and shadow identities. -/

namespace BinaryQECC

/-! ## 1. Sign test -/

def zneg : Int → Bool
  | Int.ofNat _ => false
  | Int.negSucc _ => true

def znp : Int → Bool
  | Int.ofNat n => Nat.beq n 0
  | Int.negSucc _ => true

def znn : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def zps : Int → Bool
  | Int.ofNat n => !(Nat.beq n 0)
  | Int.negSucc _ => false

def iz : Int → Bool
  | Int.ofNat n => Nat.beq n 0
  | Int.negSucc _ => false

theorem zneg_spec : ∀ {z : Int}, zneg z = true → z < 0
  | Int.ofNat _, h => nomatch h
  | Int.negSucc m, _ => by
    have h : (0 : Int) < -(Int.negSucc m) := zpos_of_cast (Nat.succ_pos m)
    exact zlt_of_add_one_le (by zlin h)

theorem znp_spec : ∀ {z : Int}, znp z = true → z ≤ 0
  | Int.ofNat n, h => by
    have e : n = 0 := nbeq_eq h
    subst e; exact zle_refl 0
  | Int.negSucc _, _ => zle_of_lt (zneg_spec rfl)

theorem znn_spec : ∀ {z : Int}, znn z = true → 0 ≤ z
  | Int.ofNat n, _ => znn_ofNat n
  | Int.negSucc _, h => nomatch h

theorem zps_spec : ∀ {z : Int}, zps z = true → 0 < z
  | Int.ofNat 0, h => nomatch h
  | Int.ofNat (k+1), _ => zpos_of_cast (Nat.succ_pos k)
  | Int.negSucc _, h => nomatch h

theorem iz_spec : ∀ {z : Int}, iz z = true → z = 0
  | Int.ofNat n, h => by
    have e : n = 0 := nbeq_eq h
    subst e; rfl
  | Int.negSucc _, h => nomatch h

/-! ## 2. Lists -/

/-- Is `k` in the list of removed weights? -/
def memN (k : Nat) : List Nat → Bool
  | [] => false
  | a :: l => Nat.beq k a || memN k l

/-- `f 1, …, f m` are all true. -/
def allR : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | m+1, f => f (m+1) && allR m f

theorem allR_spec : ∀ (m : Nat) (f : Nat → Bool), allR m f = true →
    ∀ k, 1 ≤ k → k ≤ m → f k = true := by
  intro m
  induction m with
  | zero => intro _ _ k h1 h2; exact absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl 0)
  | succ m ih =>
    intro f h k h1 h2
    cases hk : Nat.beq k (m+1) with
    | true => rw [nbeq_eq hk]; exact band_left h
    | false =>
      have h3 : k ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 (nbeq_ne hk))
      exact ih f (band_right h) k h1 h3

/-! ## 3. Combinations of rows -/

/-- `L(k) = Σ_a m_a r_a(k)` -/
noncomputable def lsum : List Int → List (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | m :: ms, r :: rs, k => m * r k + lsum ms rs k

/-- Combination of the row values `V_a = Σ_k r_a(k) A_k`. -/
noncomputable def vsum (n : Nat) (A : Nat → Int) : List Int → List (Nat → Int) → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | m :: ms, r :: rs => m * S (n+1) (fun k => r k * A k) + vsum n A ms rs

theorem S_lsum (n : Nat) (A : Nat → Int) : ∀ (ms : List Int) (rs : List (Nat → Int)),
    S (n+1) (fun k => lsum ms rs k * A k) = vsum n A ms rs
  | [], _ => S_eq_zero (fun _ _ => by show (0 : Int) * _ = 0; ring)
  | _ :: _, [] => S_eq_zero (fun _ _ => by show (0 : Int) * _ = 0; ring)
  | m :: ms, r :: rs => by
    have e : ∀ k, k < n + 1 → lsum (m :: ms) (r :: rs) k * A k
        = m * (r k * A k) + lsum ms rs k * A k := fun k _ => by
      show (m * r k + lsum ms rs k) * A k = _; ring
    rw [S_congr e, S_add, S_mul, S_lsum n A ms rs]
    rfl

/-- Meaning of the kinds of rows. -/
def RowOK (n : Nat) (A : Nat → Int) (r : Nat → Int) : Nat → Prop
  | 0 => S (n+1) (fun k => r k * A k) = 0
  | 1 => 0 ≤ S (n+1) (fun k => r k * A k)
  | _ + 2 => True

def RowsOK (n : Nat) (A : Nat → Int) : List (Nat → Int) → List Nat → Prop
  | [], _ => True
  | _ :: _, [] => True
  | r :: rs, c :: cs => RowOK n A r c ∧ RowsOK n A rs cs

/-- Sign test for the multipliers. -/
def sgn1 (m : Int) : Nat → Bool
  | 0 => true
  | 1 => znn m
  | _ + 2 => iz m

def sgnOK : List Int → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | m :: ms, c :: cs => sgn1 m c && sgnOK ms cs

theorem term_nonneg {n : Nat} {A : Nat → Int} {r : Nat → Int} {m : Int} :
    ∀ c, RowOK n A r c → sgn1 m c = true → 0 ≤ m * S (n+1) (fun k => r k * A k)
  | 0, h, _ => by rw [show S (n+1) (fun k => r k * A k) = 0 from h]; exact zle_of_eq (by ring)
  | 1, h, hm => zmul_nonneg (znn_spec hm) h
  | _ + 2, _, hm => by rw [iz_spec hm]; exact zle_of_eq (by ring)

theorem vsum_nonneg {n : Nat} {A : Nat → Int} : ∀ (ms : List Int) (rs : List (Nat → Int)) (cs : List Nat),
    RowsOK n A rs cs → sgnOK ms cs = true → 0 ≤ vsum n A ms rs
  | [], _, _, _, _ => zle_refl 0
  | _ :: _, [], _, _, _ => zle_refl 0
  | _ :: _, _ :: _, [], _, h => nomatch h
  | m :: ms, r :: rs, c :: cs, ⟨h1, h2⟩, h => by
    show 0 ≤ m * S (n+1) (fun k => r k * A k) + vsum n A ms rs
    have a1 := term_nonneg c h1 (band_left h)
    have a2 := vsum_nonneg ms rs cs h2 (band_right h)
    zlin (zadd_le_add a1 a2)

/-! ## 4. Test and soundness -/

/-- Global test: `L(0) < 0`, and `L(k) ≤ 0` for `1 ≤ k ≤ n` with `k ∉ rem`. -/
def gchk (n : Nat) (rem : List Nat) (L : Nat → Int) : Bool :=
  zneg (L 0) && allR n (fun k => memN k rem || znp (L k))

theorem S_le_head {g : Nat → Int} : ∀ (m : Nat), (∀ k, 1 ≤ k → k ≤ m → g k ≤ 0) → S (m+1) g ≤ g 0
  | 0, _ => zle_of_eq (by show 0 + g 0 = g 0; ring)
  | m+1, h => by
    have h1 := S_le_head m (fun k h1 h2 => h k h1 (Nat.le_succ_of_le h2))
    have h2 := h (m+1) (Nat.succ_pos m) (Nat.le_refl _)
    show S (m+1) g + g (m+1) ≤ g 0
    zlin (zadd_le_add h1 h2)

/-- **Soundness of the global step**: the test and the meaning of the rows are contradictory. -/
theorem gchk_sound {n : Nat} {A : Nat → Int} (hA0 : A 0 = 1) (hAnn : ∀ k, 0 ≤ A k)
    {rem : List Nat} (hrem : ∀ k, memN k rem = true → A k = 0)
    {ms : List Int} {rs : List (Nat → Int)} {cs : List Nat}
    (hrows : RowsOK n A rs cs) (hsg : sgnOK ms cs = true) (hc : gchk n rem (lsum ms rs) = true) :
    False := by
  have h0 : lsum ms rs 0 < 0 := zneg_spec (band_left hc)
  have hall := allR_spec n _ (band_right hc)
  have hle : S (n+1) (fun k => lsum ms rs k * A k) ≤ lsum ms rs 0 * A 0 := by
    apply S_le_head n
    intro k h1 h2
    show lsum ms rs k * A k ≤ 0
    cases bor_cases (hall k h1 h2) with
    | inl hm => rw [hrem k hm]; exact zle_of_eq (by ring)
    | inr hp =>
      have := zmul_le_mul_right (hAnn k) (znp_spec hp)
      zlin this
  rw [S_lsum, hA0] at hle
  have hnn := vsum_nonneg ms rs cs hrows hsg
  have : lsum ms rs 0 * 1 < 0 := by zlin h0
  exact zlt_irrefl 0 (zlt_of_le_of_lt hnn (zlt_of_le_of_lt hle this))

end BinaryQECC
