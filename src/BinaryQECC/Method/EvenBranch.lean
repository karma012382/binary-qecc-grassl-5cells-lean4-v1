import BinaryQECC.Method.Branch
import BinaryQECC.Method.Characters

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # The even case (`S_0 = 1`)

If `S_0 = 1` then `shadowB (zeros n)` holds, and by the meaning of the shadow (`shadow_spec`) every
stabilizer word has even weight.  Hence `A_k = 0` for odd `k`, and the branch test may start with the
odd weights `rem0` removed (`topE_sound`). -/

namespace BinaryQECC

/-- All entries of a list are odd. -/
def oddL : List Nat → Bool
  | [] => true
  | k :: ks => !(ev k) && oddL ks

theorem oddL_spec : ∀ (ks : List Nat), oddL ks = true → ∀ k, memN k ks = true → ev k = false
  | [], _, _, h => nomatch h
  | k' :: ks, h, k, hk => by
    cases bor_cases hk with
    | inl e =>
      rw [nbeq_eq e]
      cases h2 : ev k' with
      | false => rfl
      | true => have := band_left h; rw [h2] at this; exact nomatch this
    | inr e => exact oddL_spec ks (band_right h) k e

/-- Test of an even branch, starting from the list `rem0` of odd weights. -/
noncomputable def chkTopE (n hf : Nat) (opt : Bool) (rem0 : List Nat) (steps : List Step) : Bool :=
  Nat.ble 4 n && Nat.ble n (2 * hf + 1) && oddL rem0 && chkBr n 1 hf opt rem0 steps

section Sound
variable {n : Nat} {St : List Nat → Bool}

/-- In the even case there is no word of odd weight. -/
theorem odd_zero (hS : IsStab n St) (hsh : shadowB n St (zeros n) = true) {k : Nat} (hk : ev k = false) :
    wd 4 n St k = 0 := by
  unfold wd
  apply SW_eq_zero
  intro x hx
  cases hxS : St x with
  | false => rw [ind_false]; ring
  | true =>
    cases hw : Nat.beq (wt x) k with
    | false => rw [ind_false]; ring
    | true =>
      have h1 := (shadow_spec hS (word_zeros (by decide) n)).1 hsh x hx hxS
      rw [chw_zeros_right gf4_pairing hx, nbeq_eq hw, (sg_of_odd k).1 hk] at h1
      exact absurd h1 (by decide)

/-- **Even branch theorem**. -/
theorem topE_sound (hS : IsStab n St) (hc : card 4 n St = 512) (hd : QDist n St 4)
    {hf : Nat} {opt : Bool} {rem0 : List Nat} {steps : List Step} (h : chkTopE n hf opt rem0 steps = true)
    (hsh : shadowB n St (zeros n) = true) : False := by
  have h3 := band_left h
  have h2 := band_left h3
  have hn : 4 ≤ n := Nat.le_of_ble_eq_true (band_left h2)
  have hhf : n ≤ 2 * hf + 1 := Nat.le_of_ble_eq_true (band_right h2)
  have hodd := oddL_spec rem0 (band_right h3)
  have ht : wd 4 n (shadowB n St) 0 = ((1 : Nat) : Int) := by rw [wd0_pt, hsh]; rfl
  exact br_sound hS hc hd hn hhf ht opt steps rem0 (fun k hk => odd_zero hS hsh (hodd k hk)) (band_right h)

end Sound

end BinaryQECC
