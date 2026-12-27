import BinaryQECC.Method.EvenBranch
import BinaryQECC.Method.PairCount

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option synthInstance.maxSize 1024

/-! # The even case of `[[34,25]]` (`S_0 = 1`)

Order of the argument: start with the odd weights removed; global and local steps (`chkPre`); three
pair-count steps at the weights `i = 18, 20, 22`, giving `T(a) < 2 c_i` and, since `T(a)` is even,
`T(a) ≤ 2 c_i - 2`; the inequality `plotkin34`; the step `A_34 = 0`; the final step (`gok`). -/

namespace BinaryQECC

/-- Test of the first part (steps `g` and `l` only). -/
noncomputable def chkPre (n t hf : Nat) (opt : Bool) : List Nat → List Step → Bool
  | _, [] => true
  | _, Step.e _ :: _ => false
  | rem, Step.g i m :: rest => stepOK n t hf opt rem (Step.g i m) && chkPre n t hf opt (i :: rem) rest
  | rem, Step.l i c :: rest => stepOK n t hf opt rem (Step.l i c) && chkPre n t hf opt (i :: rem) rest

/-- Weights removed after the first part. -/
def remAfter : List Nat → List Step → List Nat
  | rem, [] => rem
  | rem, Step.e _ :: _ => rem
  | rem, Step.g i _ :: rest => remAfter (i :: rem) rest
  | rem, Step.l i _ :: rest => remAfter (i :: rem) rest

section Sound
variable {n : Nat} {St : List Nat → Bool}

theorem pre_sound (hS : IsStab n St) (hc : card 4 n St = 512) (hd : QDist n St 4) (hn : 4 ≤ n)
    {t hf : Nat} (hhf : n ≤ 2 * hf + 1) (ht : wd 4 n (shadowB n St) 0 = (t : Int)) (opt : Bool) :
    ∀ (steps : List Step) (rem : List Nat), (∀ k, memN k rem = true → wd 4 n St k = 0) →
      chkPre n t hf opt rem steps = true → ∀ k, memN k (remAfter rem steps) = true → wd 4 n St k = 0
  | [], _, hrem, _ => hrem
  | Step.e _ :: _, _, _, h => nomatch h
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
    exact pre_sound hS hc hd hn hhf ht opt rest (i :: rem) (inv_cons hrem hAi) (band_right h)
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
    exact pre_sound hS hc hd hn hhf ht opt rest (i :: rem) (inv_cons hrem hAi) (band_right h)

theorem hi1_of {n i : Nat} {rem : List Nat} {c : List Int} {mu kap : Int} {oc : Nat → Nat → Int}
    (h : lchkX n i rem c mu kap oc = true) : 1 ≤ i :=
  Nat.le_of_ble_eq_true (band_left (band_left (band_left (band_left (band_left h)))))

/-- **Pair-count step**: `T(a) < 2c` for every `a ∈ S` of weight `i`. -/
theorem cstep_T (hS : IsStab n St) (hc : card 4 n St = 512) (hp : QPure n St 4) {rem : List Nat}
    (hrem : ∀ k, memN k rem = true → wd 4 n St k = 0) {i : Nat} {c : List Int} {mu : Int} {cv : Nat}
    (h : lchkX n i rem c mu (-(cv : Int)) (ocC n) = true) (hin : i < n)
    {a : List Nat} (ha : Word 4 n a) (haS : St a = true) (hai : wt a = i) : Tp n St a < 2 * (cv : Int) := by
  rcases zle_or_lt (2 * (cv : Int)) (Tp n St a) with h1 | h1
  · apply False.elim
    apply lstepX_sound hS hc hp hrem h ha haS hai
    have hn0 : Nat.beq 0 n = false := nbeq_false (fun e => by
      rw [← e] at hin; exact Nat.not_lt_zero i hin)
    rw [T_eq hS ha haS, SW_split2 ha] at h1
    have e0 : ind (St (zeros n)) * ocC n (wt (zeros n)) (wt (wop x4 (zeros n) a)) = 0 := by
      unfold ocC; rw [wt_zeros, hn0, ind_false]; ring
    have ea : ind (St a) * ocC n (wt a) (wt (wop x4 a a)) = 0 := by
      unfold ocC; rw [wop_self ha, wt_zeros, hn0, ind_false]; ring
    rw [e0, ea] at h1
    zlin h1
  · exact h1

/-- **Removal step**: under the inequality `hG` there is no `a ∈ S` of weight `i`. -/
theorem pstep_sound (hS : IsStab n St) (hc : card 4 n St = 512) (hp : QPure n St 4) {rem : List Nat}
    (hrem : ∀ k, memN k rem = true → wd 4 n St k = 0) {i : Nat} {c : List Int} {mu : Int}
    (h : lchkX n i rem c mu (1936 + gP 0 + gP i) ocP = true)
    (hG : 0 ≤ 1936 + SW 4 n (fun b => ind (St b) * gP (wt b)))
    {a : List Nat} (ha : Word 4 n a) (haS : St a = true) (hai : wt a = i) : False := by
  have hi1 := hi1_of h
  have ha0 : weq a (zeros n) = false := by
    rw [weq_zeros ha, hai]
    cases i with
    | zero => exact absurd hi1 (Nat.lt_irrefl 0)
    | succ i => rfl
  apply lstepX_sound hS hc hp hrem h ha haS hai
  have hsum : SW 4 n (fun b => ind (St b) * ocP (wt b) (wt (wop x4 b a)))
      = 2 * SW 4 n (fun b => ind (St b) * gP (wt b)) := by
    have e : ∀ b, Word 4 n b → ind (St b) * ocP (wt b) (wt (wop x4 b a))
        = ind (St b) * gP (wt b) + ind (St (wop x4 b a)) * gP (wt (wop x4 b a)) := by
      intro b hb; unfold ocP; rw [mem_shift gf4_grp hS.add hb ha haS]; ring
    rw [SW_congr e, SW_add, SW_shift gf4_grp ha (fun b => ind (St b) * gP (wt b))]; ring
  have hsp := SW_split2 ha (fun b => ind (St b) * ocP (wt b) (wt (wop x4 b a)))
  rw [hsum] at hsp
  have e0 : ind (St (zeros n)) * ocP (wt (zeros n)) (wt (wop x4 (zeros n) a)) = gP 0 + gP i := by
    unfold ocP; rw [hS.add.zero_mem, wt_zeros, wop_zl ha, hai, ind_true]; ring
  have ea : (1 - ind (weq a (zeros n))) * (ind (St a) * ocP (wt a) (wt (wop x4 a a))) = gP i + gP 0 := by
    unfold ocP; rw [ha0, haS, wop_self ha, wt_zeros, hai, ind_true, ind_false]; ring
  rw [e0, ea] at hsp
  zlin (zadd_le_add (zmul_le_mul_left (c := 2) (by decide) hG) (zle_of_eq hsp))

theorem even_le {X c : Int} (h : 2 * X < 2 * c) : 2 * X ≤ 2 * c - 2 := by
  rcases zle_or_lt c X with h1 | h1
  · exact absurd (zlt_of_lt_of_le h (zmul_le_mul_left (c := 2) (by decide) h1)) (zlt_irrefl _)
  · have h2 : X + 1 ≤ c := h1
    zlin (zmul_le_mul_left (c := 2) (by decide) h2)

/-- Pair-count step with parity: `T(a) ≤ 2c - 2` for every `a ∈ S` of weight `i`. -/
theorem cstep_le (hS : IsStab n St) (hc : card 4 n St = 512) (hp : QPure n St 4) {rem : List Nat}
    (hrem : ∀ k, memN k rem = true → wd 4 n St k = 0) {i : Nat} {c : List Int} {mu : Int} {cv : Nat}
    (h : lchkX n i rem c mu (-(cv : Int)) (ocC n) = true) (hin : i < n)
    {a : List Nat} (ha : Word 4 n a) (haS : St a = true) (hai : wt a = i) :
    Tp n St a ≤ 2 * (cv : Int) - 2 := by
  have hlt := cstep_T hS hc hp hrem h hin ha haS hai
  have ha0 : weq a (zeros n) = false := by
    rw [weq_zeros ha, hai]
    have hi1 := hi1_of h
    cases i with
    | zero => exact absurd hi1 (Nat.lt_irrefl 0)
    | succ i => rfl
  obtain ⟨X, hX⟩ := T_even (St := St) ha ha0
  rw [hX] at hlt ⊢
  exact even_le hlt

/-- **Even branch theorem for `[[34,25]]`**. -/
theorem br34e_sound {St : List Nat → Bool} (hS : IsStab 34 St) (hc : card 4 34 St = 512)
    (hd : QDist 34 St 4) (hsh : shadowB 34 St (zeros 34) = true) {rem0 : List Nat} (hodd : oddL rem0 = true)
    {pre : List Step} (hpre : chkPre 34 1 17 true rem0 pre = true)
    (hJ : ballN 35 (fun k => memN k (remAfter rem0 pre) || Nat.beq k 0 || Nat.ble 24 k
      || Nat.beq k 18 || Nat.beq k 20 || Nat.beq k 22) = true)
    (hpu : pureB (remAfter rem0 pre) = true)
    {c18 c20 c22 cp : List Int} {m18 m20 m22 mp : Int}
    (h18 : lchkX 34 18 (remAfter rem0 pre) c18 m18 (-((2 : Nat) : Int)) (ocC 34) = true)
    (h20 : lchkX 34 20 (remAfter rem0 pre) c20 m20 (-((4 : Nat) : Int)) (ocC 34) = true)
    (h22 : lchkX 34 22 (remAfter rem0 pre) c22 m22 (-((3 : Nat) : Int)) (ocC 34) = true)
    (hp : lchkX 34 34 (remAfter rem0 pre) cp mp (1936 + gP 0 + gP 34) ocP = true)
    {me : List Int}
    (he : gok 34 1 17 0 (true && pureB (34 :: remAfter rem0 pre)) false (34 :: remAfter rem0 pre) me = true) :
    False := by
  have hn : 4 ≤ 34 := by decide
  have hhf : 34 ≤ 2 * 17 + 1 := by decide
  have ht : wd 4 34 (shadowB 34 St) 0 = ((1 : Nat) : Int) := by rw [wd0_pt, hsh]; rfl
  have hinv0 : ∀ k, memN k rem0 = true → wd 4 34 St k = 0 := fun k hk =>
    odd_zero hS hsh (oddL_spec rem0 hodd k hk)
  have hinv := pre_sound hS hc hd hn hhf ht true pre rem0 hinv0 hpre
  have hpure := pure_of hd hinv hpu
  have hJ' : ∀ a, Word 4 34 a → St a = true → weq a (zeros 34) = false →
      wt a = 18 ∨ wt a = 20 ∨ wt a = 22 ∨ 24 ≤ wt a := by
    intro a ha haS ha0
    have hk := ballN_spec 35 _ hJ (wt a) (Nat.lt_succ_of_le (wt_le ha))
    cases bor_cases hk with
    | inr e => exact Or.inr (Or.inr (Or.inl (nbeq_eq e)))
    | inl hk =>
      cases bor_cases hk with
      | inr e => exact Or.inr (Or.inl (nbeq_eq e))
      | inl hk =>
        cases bor_cases hk with
        | inr e => exact Or.inl (nbeq_eq e)
        | inl hk =>
          cases bor_cases hk with
          | inr e => exact Or.inr (Or.inr (Or.inr (Nat.le_of_ble_eq_true e)))
          | inl hk =>
            cases bor_cases hk with
            | inr e =>
              rw [weq_zeros ha, e] at ha0; exact nomatch ha0
            | inl hm => exact (mem_contra hinv ha haS hm).elim
  have hT18 : ∀ a, Word 4 34 a → St a = true → wt a = 18 → Tp 34 St a ≤ 2 := fun a ha haS hw => by
    have := cstep_le hS hc hpure hinv h18 (by decide) ha haS hw
    exact zle_trans this (zle_of_eq rfl)
  have hT20 : ∀ a, Word 4 34 a → St a = true → wt a = 20 → Tp 34 St a ≤ 6 := fun a ha haS hw => by
    have := cstep_le hS hc hpure hinv h20 (by decide) ha haS hw
    exact zle_trans this (zle_of_eq rfl)
  have hT22 : ∀ a, Word 4 34 a → St a = true → wt a = 22 → Tp 34 St a ≤ 4 := fun a ha haS hw => by
    have := cstep_le hS hc hpure hinv h22 (by decide) ha haS hw
    exact zle_trans this (zle_of_eq rfl)
  have hG := plotkin34 hS hJ' hT18 hT20 hT22
  have hA34 : wd 4 34 St 34 = 0 := by
    unfold wd
    apply SW_eq_zero
    intro a ha
    cases haS : St a with
    | false => rw [ind_false]; ring
    | true =>
      cases hw : Nat.beq (wt a) 34 with
      | false => rw [ind_false]; ring
      | true => exact (pstep_sound hS hc hpure hinv hp hG ha haS (nbeq_eq hw)).elim
  have hinv' := inv_cons hinv hA34
  have hopt : (true && pureB (34 :: remAfter rem0 pre)) = true → wd 4 34 (shadowB 34 St) 2 ≤ ((17 : Nat) : Int) :=
    fun ho => shadow2_hf hS (pure_of hd hinv' (band_right ho)) hhf
  exact gok_sound (ex := false) (i := 0) hS hc hd hn ht hopt (fun h0 => nomatch h0) (Nat.zero_le 34) hinv' he

end Sound

end BinaryQECC
