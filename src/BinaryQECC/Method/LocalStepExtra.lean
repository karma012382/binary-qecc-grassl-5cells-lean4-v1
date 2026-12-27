import BinaryQECC.Method.LocalStep
import BinaryQECC.Method.Characters

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option synthInstance.maxSize 1024

/-! # Local step with one additional row

One inequality is added to the moment equations of `lstep_sound`.  For the fixed word `a` of weight `i`
the additional row reads `κ + Σ_{orbits} oc(j, h') ≥ 0`; written over words it is
`-2κ ≤ Σ_{b ∈ S \ {0,a}} oc(wt b, wt (b+a))` (hypothesis `hH`).
Test: multiplier `μ ≥ 0`, `R - P(i,0,0) - P(0,i,0) - μκ > 0`, and
`P(x,z,y) + P(z,x,y) + μ·oc(z+w+y, x+w+y) ≤ 0` on every admissible column. -/

namespace BinaryQECC

def qokX (n i : Nat) (rem : List Nat) (c : List Int) (tr : List Tr) (mu : Int) (oc : Nat → Nat → Int)
    (x z y : Nat) : Bool :=
  !(Jb n rem (z + (i - x - z) + y) && Jb n rem (x + (i - x - z) + y))
    || znp (Pc c tr x z y + Pc c tr z x y + mu * oc (z + (i - x - z) + y) (x + (i - x - z) + y))

def lloopX (n i : Nat) (rem : List Nat) (c : List Int) (tr : List Tr) (mu : Int) (oc : Nat → Nat → Int) : Bool :=
  ballN (i + 1) (fun x => ballN (i + 1) (fun z =>
    !(Nat.ble (x + z) i) || !(ev (i - x - z)) || ballN (n - i + 1) (fun y => qokX n i rem c tr mu oc x z y)))

/-- Local test with an additional row. -/
noncomputable def lchkX (n i : Nat) (rem : List Nat) (c : List Int) (mu kap : Int) (oc : Nat → Nat → Int) : Bool :=
  Nat.ble 1 i && Nat.ble i n && tOK (trip n i) && znn mu
    && zps (Rc c (trip n i) i (n - i) - Pc c (trip n i) i 0 0 - Pc c (trip n i) 0 i 0 - mu * kap)
    && lloopX n i rem c (trip n i) mu oc

theorem lloopX_spec {n i : Nat} {rem : List Nat} {c : List Int} {tr : List Tr} {mu : Int}
    {oc : Nat → Nat → Int} (h : lloopX n i rem c tr mu oc = true) {x z w y : Nat} (hs : x + z + w = i)
    (hy : y ≤ n - i) (hw : ev w = true) (h1 : Jb n rem (z + w + y) = true) (h2 : Jb n rem (x + w + y) = true) :
    Pc c tr x z y + Pc c tr z x y + mu * oc (z + w + y) (x + w + y) ≤ 0 := by
  have hxz : x + z ≤ i := nle_of_add3 hs
  have hx : x < i + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right x z) hxz)
  have hz : z < i + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left z x) hxz)
  have h3 := ballN_spec (i + 1) _ (ballN_spec (i + 1) _ h x hx) z hz
  rw [ble_true hxz, nsub3 hs, hw] at h3
  have h4 : ballN (n - i + 1) (fun y => qokX n i rem c tr mu oc x z y) = true := h3
  have h5 := ballN_spec (n - i + 1) _ h4 y (Nat.lt_succ_of_le hy)
  unfold qokX at h5
  rw [nsub3 hs, h1, h2] at h5
  exact znp_spec h5

/-- **Soundness of the local step with an additional row**. -/
theorem lstepX_sound {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) (hc : card 4 n St = 512)
    (hp : QPure n St 4) {rem : List Nat} (hrem : ∀ k, memN k rem = true → wd 4 n St k = 0)
    {i : Nat} {c : List Int} {mu kap : Int} {oc : Nat → Nat → Int} (h : lchkX n i rem c mu kap oc = true)
    {a : List Nat} (ha : Word 4 n a) (haS : St a = true) (hai : wt a = i)
    (hH : -(2 * kap) ≤ SW 4 n (fun b => (1 - ind (weq b a)) * ((1 - ind (weq b (zeros n)))
        * (ind (St b) * oc (wt b) (wt (wop x4 b a)))))) : False := by
  have hA := band_left h
  have hB := band_left hA
  have hC := band_left hB
  have hD := band_left hC
  have hi1 : 1 ≤ i := Nat.le_of_ble_eq_true (band_left hD)
  have htr : tOK (trip n i) = true := band_right hC
  have hmu : 0 ≤ mu := znn_spec (band_right hB)
  have hgap := zps_spec (band_right hA)
  have hloop : lloopX n i rem c (trip n i) mu oc = true := band_right h
  have hnz : nz0 a = n - i := by
    have e := wt_nz ha
    rw [← e, hai, nadd_sub_cancel_left]
  generalize trip n i = tr at htr hgap hloop
  have hsum := sumP hS hc hp ha c tr htr
  rw [hai, hnz] at hsum
  have hsh : SW 4 n (fun b => ind (St b) * Pc c tr (cnt2 isZ a b) (cnt2 isX a b) (cnt2 isY a b))
      = Rc c tr i (n - i) := by
    rw [← hsum, ← SW_shift gf4_grp ha (fun b => ind (St b) * Pc c tr (cnt2 isX a b) (cnt2 isZ a b) (cnt2 isY a b))]
    apply SW_congr
    intro b hb
    have hsw := cnt_swap ha hb
    show _ = ind (St (wop x4 b a)) * Pc c tr (cnt2 isX a (wop x4 b a)) (cnt2 isZ a (wop x4 b a))
      (cnt2 isY a (wop x4 b a))
    rw [mem_shift gf4_grp hS.add hb ha haS, hsw.1, hsw.2.1, hsw.2.2.1]
  let Q := fun b => Pc c tr (cnt2 isX a b) (cnt2 isZ a b) (cnt2 isY a b)
    + Pc c tr (cnt2 isZ a b) (cnt2 isX a b) (cnt2 isY a b)
  have h2R : SW 4 n (fun b => ind (St b) * Q b) = 2 * Rc c tr i (n - i) := by
    have e : ∀ b, Word 4 n b → ind (St b) * Q b
        = ind (St b) * Pc c tr (cnt2 isX a b) (cnt2 isZ a b) (cnt2 isY a b)
          + ind (St b) * Pc c tr (cnt2 isZ a b) (cnt2 isX a b) (cnt2 isY a b) := fun b _ => by
      show ind (St b) * (Pc c tr (cnt2 isX a b) (cnt2 isZ a b) (cnt2 isY a b)
        + Pc c tr (cnt2 isZ a b) (cnt2 isX a b) (cnt2 isY a b)) = _
      ring
    rw [SW_congr e, SW_add, hsum, hsh]; ring
  have hz0 : Word 4 n (zeros n) := word_zeros (by decide) n
  have ha0 : weq a (zeros n) = false := by
    rw [weq_zeros ha, hai]
    cases i with
    | zero => exact absurd hi1 (Nat.lt_irrefl 0)
    | succ i => rfl
  rw [SW_split_point hz0] at h2R
  rw [SW_split_point ha] at h2R
  have hq0 : ind (St (zeros n)) * Q (zeros n) = Pc c tr i 0 0 + Pc c tr 0 i 0 := by
    have hz := cnt_zeros ha
    show ind (St (zeros n)) * (Pc c tr (cnt2 isX a (zeros n)) (cnt2 isZ a (zeros n)) (cnt2 isY a (zeros n))
      + Pc c tr (cnt2 isZ a (zeros n)) (cnt2 isX a (zeros n)) (cnt2 isY a (zeros n))) = _
    rw [hS.add.zero_mem, hz.1, hz.2.1, hz.2.2, hai, ind_true]; ring
  have hqa : (1 - ind (weq a (zeros n))) * (ind (St a) * Q a) = Pc c tr i 0 0 + Pc c tr 0 i 0 := by
    have hs := cnt_self ha
    show (1 - ind (weq a (zeros n))) * (ind (St a) * (Pc c tr (cnt2 isX a a) (cnt2 isZ a a) (cnt2 isY a a)
      + Pc c tr (cnt2 isZ a a) (cnt2 isX a a) (cnt2 isY a a))) = _
    rw [ha0, haS, hs.1, hs.2.1, hs.2.2, hai, ind_true, ind_false]; ring
  rw [hq0, hqa] at h2R
  have hRQ : SW 4 n (fun y => (1 - ind (weq y a)) * ((1 - ind (weq y (zeros n))) * (ind (St y) * Q y)))
      = 2 * Rc c tr i (n - i) - 2 * (Pc c tr i 0 0 + Pc c tr 0 i 0) := by lin_eq h2R
  -- the moment columns together with the additional column are nonpositive
  have hrest : SW 4 n (fun y => (1 - ind (weq y a)) * ((1 - ind (weq y (zeros n))) * (ind (St y) * Q y)))
      + mu * SW 4 n (fun b => (1 - ind (weq b a)) * ((1 - ind (weq b (zeros n)))
        * (ind (St b) * oc (wt b) (wt (wop x4 b a))))) ≤ 0 := by
    rw [← SW_mul, ← SW_add]
    apply SW_nonpos
    intro b hb
    cases hba : weq b a with
    | true => rw [ind_true]; exact zle_of_eq (by ring)
    | false =>
      cases hb0 : weq b (zeros n) with
      | true => rw [ind_true]; exact zle_of_eq (by ring)
      | false =>
        cases hbS : St b with
        | false => rw [ind_false]; exact zle_of_eq (by ring)
        | true =>
          rw [ind_false, ind_true]
          have hpart := cnt_part ha hb
          rw [hai] at hpart
          have hy : cnt2 isY a b ≤ n - i := by
            rw [← hnz, ← cnt_y ha hb]; exact Nat.le_add_right _ _
          have hw : ev (cnt2 isW a b) = true := by
            have h1 := hS.orth a b ha hb haS hbS
            rw [chw_w ha hb] at h1
            exact (ev_of_sg _).1 h1
          have hwb : wt b = cnt2 isZ a b + cnt2 isW a b + cnt2 isY a b := cnt_wt ha hb
          have hw2 : Word 4 n (wop x4 b a) := word_wop gf4_grp.ad_lt hb ha
          have hwb2 : wt (wop x4 b a) = cnt2 isX a b + cnt2 isW a b + cnt2 isY a b := by
            have hsw := cnt_swap ha hb
            have e := cnt_wt ha hw2
            rw [hsw.2.1, hsw.2.2.2, hsw.2.2.1] at e
            exact e
          have hj1 : Jb n rem (cnt2 isZ a b + cnt2 isW a b + cnt2 isY a b) = true := by
            rw [← hwb]; exact jb_of_mem hrem hb hbS hb0
          have hj2 : Jb n rem (cnt2 isX a b + cnt2 isW a b + cnt2 isY a b) = true := by
            have hS2 : St (wop x4 b a) = true := by rw [mem_shift gf4_grp hS.add hb ha haS]; exact hbS
            have h02 : weq (wop x4 b a) (zeros n) = false := by rw [weq_wop_zeros ha hb]; exact hba
            rw [← hwb2]; exact jb_of_mem hrem hw2 hS2 h02
          have hq := lloopX_spec hloop hpart hy hw hj1 hj2
          show (1 - 0) * ((1 - 0) * (1 * (Pc c tr (cnt2 isX a b) (cnt2 isZ a b) (cnt2 isY a b)
            + Pc c tr (cnt2 isZ a b) (cnt2 isX a b) (cnt2 isY a b))))
            + mu * ((1 - 0) * ((1 - 0) * (1 * oc (wt b) (wt (wop x4 b a))))) ≤ 0
          rw [hwb, hwb2]
          zlin hq
  rw [hRQ] at hrest
  have h5 := zmul_le_mul_left hmu hH
  have h6 : 2 * (Rc c tr i (n - i) - Pc c tr i 0 0 - Pc c tr 0 i 0 - mu * kap) ≤ 0 := by
    zlin (zadd_le_add h5 hrest)
  have h7 : 0 < 2 * (Rc c tr i (n - i) - Pc c tr i 0 0 - Pc c tr 0 i 0 - mu * kap) := zmul_pos (by decide) hgap
  exact zlt_irrefl 0 (zlt_of_lt_of_le h7 h6)

/-- The sum with the two words `0` and `a` split off. -/
theorem SW_split2 {n : Nat} {a : List Nat} (ha : Word 4 n a) (f : List Nat → Int) :
    SW 4 n f = f (zeros n) + (1 - ind (weq a (zeros n))) * f a
      + SW 4 n (fun b => (1 - ind (weq b a)) * ((1 - ind (weq b (zeros n))) * f b)) := by
  rw [SW_split_point (word_zeros (by decide) n), SW_split_point ha (fun y => (1 - ind (weq y (zeros n))) * f y)]
  ring

end BinaryQECC
