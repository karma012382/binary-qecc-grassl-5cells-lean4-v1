import BinaryQECC.Method.ShadowWeightTwo

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # Chains of certificate steps and soundness of a branch

A branch `(n, t, opt, steps)` is checked against these rows (entry `k` is the coefficient of `A_k`,
`M = 512`, `S_j` is the number of shadow words of weight `j`):

* rows 0..3: `M(B_j - A_j) = 0`; row 4: `M(S_0 - t A_0) = 0`; rows 5..7: `M S_j ≥ 0`;
  row 8: `M(B_4 - A_4) ≥ 0`;
* row 9: `M(⌊n/2⌋ A_0 - S_2) ≥ 0` (used when `opt` holds and weights 1, 2, 3 are removed);
  row 10: `A_i - A_0 ≥ 0` (steps `g`).

`g i` derives a contradiction from `A_i ≥ 1` and removes `i`; `l i` removes `i` by the local test;
`e` derives a contradiction without assumption.  Soundness (`top_sound`): there is no stabilizer with
`|S| = 512`, distance at least 4 and `S_0 = t` whose branch test succeeds. -/

namespace BinaryQECC

/-! ## 1. Rows and their kinds -/

noncomputable def rows (n t hf i : Nat) : List (Nat → Int) :=
  [ fun k => kf n 0 k - 512 * ind (Nat.beq k 0),
    fun k => kf n 1 k - 512 * ind (Nat.beq k 1),
    fun k => kf n 2 k - 512 * ind (Nat.beq k 2),
    fun k => kf n 3 k - 512 * ind (Nat.beq k 3),
    fun k => sg k * kf n 0 k - 512 * (t : Int) * ind (Nat.beq k 0),
    fun k => sg k * kf n 1 k,
    fun k => sg k * kf n 2 k,
    fun k => sg k * kf n 3 k,
    fun k => kf n 4 k - 512 * ind (Nat.beq k 4),
    fun k => 512 * (hf : Int) * ind (Nat.beq k 0) - sg k * kf n 2 k,
    fun k => ind (Nat.beq k i) - ind (Nat.beq k 0) ]

def kinds (optA ex : Bool) : List Nat :=
  [0, 0, 0, 0, 0, 1, 1, 1, 1, cond optA 1 2, cond ex 1 2]

/-! ## 2. Values of the rows -/

section Rows
variable {n : Nat} {St : List Nat → Bool}

theorem S_rsub (A f g : Nat → Int) :
    S (n+1) (fun k => (f k - g k) * A k) = S (n+1) (fun k => f k * A k) - S (n+1) (fun k => g k * A k) := by
  rw [← S_sub]; exact S_congr (fun k _ => by ring)

theorem S_pt (A : Nat → Int) (c : Int) {p : Nat} (hp : p ≤ n) :
    S (n+1) (fun k => c * ind (Nat.beq k p) * A k) = c * A p := by
  have e : ∀ k, k < n + 1 → c * ind (Nat.beq k p) * A k = c * (ind (Nat.beq k p) * A k) :=
    fun k _ => by ring
  rw [S_congr e, S_mul, S_beq (Nat.lt_succ_of_le hp)]

theorem S_pt1 (A : Nat → Int) {p : Nat} (hp : p ≤ n) :
    S (n+1) (fun k => ind (Nat.beq k p) * A k) = A p := S_beq (Nat.lt_succ_of_le hp) A

theorem S_kf (hS : IsStab n St) (hc : card 4 n St = 512) (j : Nat) :
    S (n+1) (fun k => kf n j k * wd 4 n St k) = 512 * wd 4 n (normB n St) j := by
  have e : ∀ k, k < n + 1 → kf n j k * wd 4 n St k = wd 4 n St k * K 4 n j k := fun k hk => by
    rw [kf_ok (Nat.le_of_lt_succ hk)]; ring
  rw [S_congr e, qmac_S hS j, hc]

theorem S_skf (hS : IsStab n St) (hc : card 4 n St = 512) (j : Nat) :
    S (n+1) (fun k => sg k * kf n j k * wd 4 n St k) = 512 * wd 4 n (shadowB n St) j := by
  have e : ∀ k, k < n + 1 → sg k * kf n j k * wd 4 n St k = sg k * wd 4 n St k * K 4 n j k :=
    fun k hk => by rw [kf_ok (Nat.le_of_lt_succ hk)]; ring
  rw [S_congr e, shadow_identity hS j, hc]

theorem wd0_pt (C : List Nat → Bool) : wd 4 n C 0 = ind (C (zeros n)) := by
  unfold wd
  have e : ∀ x, Word 4 n x → ind (C x) * ind (Nat.beq (wt x) 0) = ind (weq x (zeros n)) * ind (C x) := by
    intro x hx; rw [weq_zeros hx]; ring
  rw [SW_congr e]
  exact SW_point (word_zeros (by decide) n) (fun x => ind (C x))

theorem rows_ok (hS : IsStab n St) (hc : card 4 n St = 512) (hd : QDist n St 4) (hn : 4 ≤ n)
    {t hf i : Nat} (ht : wd 4 n (shadowB n St) 0 = (t : Int)) {optA ex : Bool}
    (hopt : optA = true → wd 4 n (shadowB n St) 2 ≤ (hf : Int))
    (hex : ex = true → 1 ≤ wd 4 n St i) (hi : i ≤ n) :
    RowsOK n (wd 4 n St) (rows n t hf i) (kinds optA ex) := by
  have hA0 : wd 4 n St 0 = 1 := wd_zero (by decide) hS.add
  have hj : ∀ j, j < 4 → j ≤ n := fun j h => Nat.le_trans (Nat.le_of_lt h) hn
  have rowB : ∀ j, j < 4 →
      S (n+1) (fun k => (kf n j k - 512 * ind (Nat.beq k j)) * wd 4 n St k) = 0 := by
    intro j h
    rw [S_rsub, S_kf hS hc, S_pt _ 512 (hj j h), wd_eq_below hS hd h]; ring
  refine ⟨rowB 0 (by decide), rowB 1 (by decide), rowB 2 (by decide), rowB 3 (by decide), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, trivial⟩
  · show S (n+1) (fun k => (sg k * kf n 0 k - 512 * (t : Int) * ind (Nat.beq k 0)) * wd 4 n St k) = 0
    rw [S_rsub, S_skf hS hc, S_pt _ _ (Nat.zero_le n), ht, hA0]; ring
  · show 0 ≤ S (n+1) (fun k => sg k * kf n 1 k * wd 4 n St k)
    rw [S_skf hS hc]; exact zmul_nonneg (by decide) (wd_nonneg _ _ _ _)
  · show 0 ≤ S (n+1) (fun k => sg k * kf n 2 k * wd 4 n St k)
    rw [S_skf hS hc]; exact zmul_nonneg (by decide) (wd_nonneg _ _ _ _)
  · show 0 ≤ S (n+1) (fun k => sg k * kf n 3 k * wd 4 n St k)
    rw [S_skf hS hc]; exact zmul_nonneg (by decide) (wd_nonneg _ _ _ _)
  · show 0 ≤ S (n+1) (fun k => (kf n 4 k - 512 * ind (Nat.beq k 4)) * wd 4 n St k)
    rw [S_rsub, S_kf hS hc, S_pt _ 512 hn]
    have := wd_stab_le_norm hS 4
    zlin (zmul_le_mul_left (c := 512) (by decide) this)
  · cases optA with
    | false => trivial
    | true =>
      show 0 ≤ S (n+1) (fun k => (512 * (hf : Int) * ind (Nat.beq k 0) - sg k * kf n 2 k) * wd 4 n St k)
      rw [S_rsub, S_pt _ _ (Nat.zero_le n), S_skf hS hc, hA0]
      have := hopt rfl
      zlin (zmul_le_mul_left (c := 512) (by decide) this)
  · cases ex with
    | false => trivial
    | true =>
      show 0 ≤ S (n+1) (fun k => (ind (Nat.beq k i) - ind (Nat.beq k 0)) * wd 4 n St k)
      rw [S_rsub, S_pt1 _ hi, S_pt1 _ (Nat.zero_le n), hA0]
      have := hex rfl
      zlin this

end Rows

/-! ## 3. Steps and tests -/

inductive Step where
  | g (i : Nat) (m : List Int)
  | l (i : Nat) (c : List Int)
  | e (m : List Int)

def pureB (rem : List Nat) : Bool := memN 1 rem && memN 2 rem && memN 3 rem

noncomputable def gok (n t hf i : Nat) (optA ex : Bool) (rem : List Nat) (m : List Int) : Bool :=
  sgnOK m (kinds optA ex) && gchk n rem (lsum m (rows n t hf i))

/-- Test of one step (`rem` is the list of weights removed before this step). -/
noncomputable def stepOK (n t hf : Nat) (opt : Bool) (rem : List Nat) : Step → Bool
  | Step.e m => gok n t hf 0 (opt && pureB rem) false rem m
  | Step.g i m => Nat.ble i n && gok n t hf i (opt && pureB rem) true rem m
  | Step.l i c => pureB rem && lchk n i rem c

noncomputable def chkBr (n t hf : Nat) (opt : Bool) : List Nat → List Step → Bool
  | _, [] => false
  | rem, Step.e m :: _ => stepOK n t hf opt rem (Step.e m)
  | rem, Step.g i m :: rest => stepOK n t hf opt rem (Step.g i m) && chkBr n t hf opt (i :: rem) rest
  | rem, Step.l i c :: rest => stepOK n t hf opt rem (Step.l i c) && chkBr n t hf opt (i :: rem) rest

/-- Test of a whole branch. -/
noncomputable def chkTop (n t hf : Nat) (opt : Bool) (steps : List Step) : Bool :=
  Nat.ble 4 n && Nat.ble n (2 * hf + 1) && chkBr n t hf opt [] steps

/-! ## 4. Soundness -/

section Sound
variable {n : Nat} {St : List Nat → Bool}

theorem mem_contra {rem : List Nat} (hrem : ∀ k, memN k rem = true → wd 4 n St k = 0)
    {b : List Nat} (hb : Word 4 n b) (hbS : St b = true) (hm : memN (wt b) rem = true) : False := by
  have e0 := hrem (wt b) hm
  have h4 : ind (St b) * ind (Nat.beq (wt b) (wt b)) ≤ wd 4 n St (wt b) :=
    SW_term_le (fun x _ => zmul_nonneg (ind_nonneg _) (ind_nonneg _)) hb
  rw [e0, hbS, nbeq_refl] at h4
  exact absurd h4 (by decide)

theorem pure_of (hd : QDist n St 4) {rem : List Nat}
    (hrem : ∀ k, memN k rem = true → wd 4 n St k = 0) (hp : pureB rem = true) : QPure n St 4 := by
  intro e he hN hw
  have hS := hd e he hN hw
  have m1 : memN 1 rem = true := band_left (band_left hp)
  have m2 : memN 2 rem = true := band_right (band_left hp)
  have m3 : memN 3 rem = true := band_right hp
  have k : ∀ j, wt e = j → memN j rem = true → False := fun j hj hm => by
    rw [← hj] at hm; exact mem_contra hrem he hS hm
  cases h : wt e with
  | zero => rfl
  | succ w =>
    rw [h] at hw
    cases w with
    | zero => exact (k 1 h m1).elim
    | succ w =>
      cases w with
      | zero => exact (k 2 h m2).elim
      | succ w =>
        cases w with
        | zero => exact (k 3 h m3).elim
        | succ w =>
          exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
            (Nat.le_of_succ_le_succ hw)))) (Nat.not_succ_le_zero w)

theorem inv_cons {rem : List Nat} (hrem : ∀ k, memN k rem = true → wd 4 n St k = 0)
    {i : Nat} (hi : wd 4 n St i = 0) : ∀ k, memN k (i :: rem) = true → wd 4 n St k = 0 := by
  intro k hk
  cases bor_cases hk with
  | inl h => rw [nbeq_eq h]; exact hi
  | inr h => exact hrem k h

theorem gok_sound (hS : IsStab n St) (hc : card 4 n St = 512) (hd : QDist n St 4) (hn : 4 ≤ n)
    {t hf i : Nat} (ht : wd 4 n (shadowB n St) 0 = (t : Int)) {optA ex : Bool}
    (hopt : optA = true → wd 4 n (shadowB n St) 2 ≤ (hf : Int))
    (hex : ex = true → 1 ≤ wd 4 n St i) (hi : i ≤ n) {rem : List Nat}
    (hrem : ∀ k, memN k rem = true → wd 4 n St k = 0) {m : List Int}
    (h : gok n t hf i optA ex rem m = true) : False :=
  gchk_sound (wd_zero (by decide) hS.add) (fun k => wd_nonneg 4 n St k) hrem
    (rows_ok hS hc hd hn ht hopt hex hi) (band_left h) (band_right h)

theorem br_sound (hS : IsStab n St) (hc : card 4 n St = 512) (hd : QDist n St 4) (hn : 4 ≤ n)
    {t hf : Nat} (hhf : n ≤ 2 * hf + 1) (ht : wd 4 n (shadowB n St) 0 = (t : Int)) (opt : Bool) :
    ∀ (steps : List Step) (rem : List Nat), (∀ k, memN k rem = true → wd 4 n St k = 0) →
      chkBr n t hf opt rem steps = true → False
  | [], _, _, h => nomatch h
  | Step.e m :: _, rem, hrem, h => by
    have hopt : (opt && pureB rem) = true → wd 4 n (shadowB n St) 2 ≤ (hf : Int) := fun ho =>
      shadow2_hf hS (pure_of hd hrem (band_right ho)) hhf
    exact gok_sound (ex := false) (i := 0) hS hc hd hn ht hopt (fun h0 => nomatch h0) (Nat.zero_le n) hrem h
  | Step.g i m :: rest, rem, hrem, h => by
    have hopt : (opt && pureB rem) = true → wd 4 n (shadowB n St) 2 ≤ (hf : Int) := fun ho =>
      shadow2_hf hS (pure_of hd hrem (band_right ho)) hhf
    have hs : (Nat.ble i n && gok n t hf i (opt && pureB rem) true rem m) = true := band_left h
    have hi : i ≤ n := Nat.le_of_ble_eq_true (band_left hs)
    have hg := band_right hs
    have hAi : wd 4 n St i = 0 := by
      rcases zle_or_lt 1 (wd 4 n St i) with h1 | h1
      · exact (gok_sound hS hc hd hn ht hopt (fun _ => h1) hi hrem hg).elim
      · exact zle_antisymm (zle_of_lt_succ (by zlin h1)) (wd_nonneg 4 n St i)
    exact br_sound hS hc hd hn hhf ht opt rest (i :: rem) (inv_cons hrem hAi) (band_right h)
  | Step.l i c :: rest, rem, hrem, h => by
    have hs : (pureB rem && lchk n i rem c) = true := band_left h
    have hp := pure_of hd hrem (band_left hs)
    have hl := band_right hs
    have hAi : wd 4 n St i = 0 := by
      unfold wd
      apply SW_eq_zero
      intro a ha
      cases haS : St a with
      | false => rw [ind_false]; ring
      | true =>
        cases hw : Nat.beq (wt a) i with
        | false => rw [ind_false]; ring
        | true => exact (lstep_sound hS hc hp hrem hl ha haS (nbeq_eq hw)).elim
    exact br_sound hS hc hd hn hhf ht opt rest (i :: rem) (inv_cons hrem hAi) (band_right h)

/-- **Branch theorem**: if the test succeeds, a stabilizer with `|S| = 512` and `S_0 = t` does not have
distance at least 4. -/
theorem top_sound (hS : IsStab n St) (hc : card 4 n St = 512) (hd : QDist n St 4)
    {t hf : Nat} {opt : Bool} {steps : List Step} (h : chkTop n t hf opt steps = true)
    (ht : ind (shadowB n St (zeros n)) = (t : Int)) : False := by
  have hn : 4 ≤ n := Nat.le_of_ble_eq_true (band_left (band_left h))
  have hhf : n ≤ 2 * hf + 1 := Nat.le_of_ble_eq_true (band_right (band_left h))
  rw [← wd0_pt] at ht
  exact br_sound hS hc hd hn hhf ht opt steps [] (fun _ h0 => nomatch h0) (band_right h)

end Sound

end BinaryQECC
