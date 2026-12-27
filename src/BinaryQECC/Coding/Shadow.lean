import BinaryQECC.Coding.Additive
import BinaryQECC.Coding.Counting

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace BinaryQECC

/-! # Additive codes over GF(4), shadows and masks

A stabilizer code `[[n,k,d]]` is given by an additive code `S ⊆ GF(4)^n` that is self-orthogonal for
the trace-Hermitian pairing; `N = S^⊥` is the normalizer code, `|S| = 2^{n-k}`, `|N| = 2^{n+k}`.

* `GF(4) = {0, 1, 2, 3} = {0, 1, ω, ω̄}` with addition the exclusive or of two bits and the pairing
  `χ(a,b) = (-1)^{tr(a b̄)}`, which is `-1` exactly when `a, b ≠ 0` and `a ≠ b`.
* The shadow `Sh(S) = {e : ∀ s ∈ S, χ(s,e) = (-1)^{wt s}}` and the shadow identity
  `Σ_i (-1)^i A_i K_j(i) = |S| · #{e ∈ Sh : wt e = j} ≥ 0`.
* The quantum MacWilliams identity `Σ_i A_i K_j(i) = |S| B_j`, the inequalities `B_j ≥ A_j`, and
  `A_i = B_i` for `i` below the distance.
* Masks (subsets of coordinates) and the character sum over all words supported in a mask. -/

/-! ## 1. GF(4) -/

/-- Addition of GF(4) (0, 1, ω = 2, ω̄ = 3; exclusive or of two bits). -/
def x4 : Nat → Nat → Nat
  | 0, b => b
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 0 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 3, 0 => 3
  | 3, 1 => 2
  | 3, 2 => 1
  | 3, 3 => 0
  | _, _ => 0

/-- Trace-Hermitian pairing `χ(a,b) = (-1)^{tr(a b̄)}`: `-1` iff `a, b ≠ 0` and `a ≠ b`. -/
noncomputable def ch4 (a b : Nat) : Int :=
  1 - 2 * ind (!(Nat.beq a 0 || Nat.beq b 0 || Nat.beq a b))

theorem lt4_cases {a : Nat} (h : a < 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  cases a with
  | zero => exact Or.inl rfl
  | succ a =>
    cases a with
    | zero => exact Or.inr (Or.inl rfl)
    | succ a =>
      cases a with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ a =>
        cases a with
        | zero => exact Or.inr (Or.inr (Or.inr rfl))
        | succ a =>
          exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))) (Nat.not_lt_zero a)

theorem gf4_grp : IsGrp 4 x4 x4 where
  ad_lt := by
    intro a b ha hb
    rcases lt4_cases ha with rfl | rfl | rfl | rfl <;>
      rcases lt4_cases hb with rfl | rfl | rfl | rfl <;> decide
  sb_lt := by
    intro a b ha hb
    rcases lt4_cases ha with rfl | rfl | rfl | rfl <;>
      rcases lt4_cases hb with rfl | rfl | rfl | rfl <;> decide
  ad_sb := by
    intro a b ha hb
    rcases lt4_cases ha with rfl | rfl | rfl | rfl <;>
      rcases lt4_cases hb with rfl | rfl | rfl | rfl <;> decide
  sb_ad := by
    intro a b ha hb
    rcases lt4_cases ha with rfl | rfl | rfl | rfl <;>
      rcases lt4_cases hb with rfl | rfl | rfl | rfl <;> decide
  zero_ad := by
    intro a ha
    rcases lt4_cases ha with rfl | rfl | rfl | rfl <;> decide

theorem gf4_pairing : IsPairing 4 x4 ch4 where
  mul := by
    intro a a' b ha ha' hb
    rcases lt4_cases ha with rfl | rfl | rfl | rfl <;>
      rcases lt4_cases ha' with rfl | rfl | rfl | rfl <;>
      rcases lt4_cases hb with rfl | rfl | rfl | rfl <;> decide
  symm := by
    intro a b ha hb
    rcases lt4_cases ha with rfl | rfl | rfl | rfl <;>
      rcases lt4_cases hb with rfl | rfl | rfl | rfl <;> decide
  pm := by
    intro a b ha hb
    rcases lt4_cases ha with rfl | rfl | rfl | rfl <;>
      rcases lt4_cases hb with rfl | rfl | rfl | rfl <;> decide
  zero := by
    intro b hb
    rcases lt4_cases hb with rfl | rfl | rfl | rfl <;> decide
  orth := by
    intro a ha
    rcases lt4_cases ha with rfl | rfl | rfl | rfl <;> decide

theorem c4 : ((4 : Nat) : Int) = 4 := rfl

/-! ## 2. Parity of the weight and the pairing -/

/-- Parity identity for letters: `(-1)^{wt(a+b)} = (-1)^{wt a} (-1)^{wt b} χ(a,b)`. -/
theorem par_letter {a b : Nat} (ha : a < 4) (hb : b < 4) :
    sg (dn (Nat.beq (x4 a b) 0)) = sg (dn (Nat.beq a 0)) * sg (dn (Nat.beq b 0)) * ch4 a b := by
  rcases lt4_cases ha with rfl | rfl | rfl | rfl <;>
    rcases lt4_cases hb with rfl | rfl | rfl | rfl <;> decide

/-- Parity identity for words: `(-1)^{wt(s+t)} = (-1)^{wt s} (-1)^{wt t} χ(s,t)`. -/
theorem par_word : ∀ {n : Nat} {s t : List Nat}, Word 4 n s → Word 4 n t →
    sg (wt (wop x4 s t)) = sg (wt s) * sg (wt t) * chw ch4 s t
  | 0, [], [], _, _ => by decide
  | 0, [], _ :: _, _, ht => ht.elim
  | 0, _ :: _, _, hs, _ => hs.elim
  | _+1, [], _, hs, _ => hs.elim
  | _+1, _ :: _, [], _, ht => ht.elim
  | _+1, a :: s, b :: t, hs, ht => by
    rw [wop_cons, chw_cons]
    show sg (wt (wop x4 s t) + dn (Nat.beq (x4 a b) 0))
      = sg (wt s + dn (Nat.beq a 0)) * sg (wt t + dn (Nat.beq b 0)) * (ch4 a b * chw ch4 s t)
    rw [sg_add, sg_add, sg_add, par_word hs.2 ht.2, par_letter hs.1 ht.1]
    ring

theorem sg_pm : ∀ j : Nat, sg j = 1 ∨ sg j = -1
  | 0 => Or.inl rfl
  | j+1 => by
    rw [sg_succ]
    cases sg_pm j with
    | inl h => rw [h]; exact Or.inr rfl
    | inr h => rw [h]; exact Or.inl rfl

/-! ## 3. Stabilizers and shadows -/

/-- Self-orthogonality: `χ(s,t) = 1` for all `s, t ∈ S`. -/
def SelfOrth (n : Nat) (St : List Nat → Bool) : Prop :=
  ∀ s t, Word 4 n s → Word 4 n t → St s = true → St t = true → chw ch4 s t = 1

/-- Stabilizer: a self-orthogonal additive code in GF(4)^n. -/
structure IsStab (n : Nat) (St : List Nat → Bool) : Prop where
  add : IsAdd 4 n x4 x4 St
  orth : SelfOrth n St

/-- Shadow sum `Σ_{s ∈ S} (-1)^{wt s} χ(s,e)`. -/
noncomputable def shsum (n : Nat) (St : List Nat → Bool) (e : List Nat) : Int :=
  SW 4 n (fun s => ind (St s) * (sg (wt s) * chw ch4 s e))

/-- Indicator of the shadow `Sh(S)`. -/
noncomputable def shadowB (n : Nat) (St : List Nat → Bool) (e : List Nat) : Bool :=
  !(decide (shsum n St e = 0))

theorem sh_mul {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) {e : List Nat} (he : Word 4 n e) :
    ∀ s t, Word 4 n s → Word 4 n t → St s = true → St t = true →
      sg (wt (wop x4 s t)) * chw ch4 (wop x4 s t) e
        = (sg (wt s) * chw ch4 s e) * (sg (wt t) * chw ch4 t e) := by
  intro s t hs ht hsS htS
  rw [par_word hs ht, chw_mul gf4_pairing n s t e hs ht he, hS.orth s t hs ht hsS htS]
  ring

theorem sh_pm {n : Nat} {St : List Nat → Bool} {e : List Nat} (he : Word 4 n e) :
    ∀ s, Word 4 n s → St s = true → sg (wt s) * chw ch4 s e = 1 ∨ sg (wt s) * chw ch4 s e = -1 :=
  fun s hs _ => pm_mul (sg_pm (wt s)) (chw_pm gf4_pairing n s e hs he)

theorem shsum_cases {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) {e : List Nat} (he : Word 4 n e) :
    shsum n St e = card 4 n St * ind (shadowB n St e) := by
  unfold shadowB
  cases hd : decide (shsum n St e = 0) with
  | true =>
    rw [of_decide_eq_true hd]
    show (0 : Int) = card 4 n St * 0
    ring
  | false =>
    have hne : shsum n St e ≠ 0 := of_decide_eq_false hd
    have h := char_sum_cases gf4_grp hS.add (fun s => sg (wt s) * chw ch4 s e) (sh_mul hS he) (sh_pm he) hne
    have e2 : shsum n St e = card 4 n St := SW_one_on (fun s => sg (wt s) * chw ch4 s e) h
    rw [e2]
    show card 4 n St = card 4 n St * 1
    ring

/-- Meaning of the shadow: `e ∈ Sh(S) ↔ ∀ s ∈ S, χ(s,e) = (-1)^{wt s}`. -/
theorem shadow_spec {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) {e : List Nat} (he : Word 4 n e) :
    shadowB n St e = true ↔ ∀ s, Word 4 n s → St s = true → chw ch4 s e = sg (wt s) := by
  constructor
  · intro h s hs hsS
    have hne : shsum n St e ≠ 0 := by
      intro e0
      unfold shadowB at h
      rw [decide_eq_true e0] at h
      exact nomatch h
    have h1 : sg (wt s) * chw ch4 s e = 1 :=
      char_sum_cases gf4_grp hS.add (fun s => sg (wt s) * chw ch4 s e) (sh_mul hS he) (sh_pm he) hne s hs hsS
    have e3 : sg (wt s) * (sg (wt s) * chw ch4 s e) = chw ch4 s e := by
      have e4 : sg (wt s) * (sg (wt s) * chw ch4 s e) = (sg (wt s) * sg (wt s)) * chw ch4 s e := by ring
      rw [e4, sg_mul_self]; ring
    rw [← e3, h1]; ring
  · intro h
    have h1 : ∀ s, Word 4 n s → St s = true → sg (wt s) * chw ch4 s e = 1 := by
      intro s hs hsS
      rw [h s hs hsS]; exact sg_mul_self (wt s)
    have e2 : shsum n St e = card 4 n St := SW_one_on (fun s => sg (wt s) * chw ch4 s e) h1
    have hpos := card_pos (by decide) hS.add
    have hne : shsum n St e ≠ 0 := by
      rw [e2]; intro e3; rw [e3] at hpos; exact zlt_irrefl 0 hpos
    unfold shadowB
    rw [decide_eq_false hne]
    rfl

/-- **Shadow identity**: `Σ_i (-1)^i A_i K_j(i) = |S| · Sh_j`. -/
theorem shadow_identity {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) (j : Nat) :
    S (n+1) (fun i => sg i * wd 4 n St i * K 4 n j i) = card 4 n St * wd 4 n (shadowB n St) j := by
  have e0 : ∀ i, i < n + 1 → sg i * wd 4 n St i * K 4 n j i = wd 4 n St i * (sg i * K 4 n j i) :=
    fun i _ => by ring
  rw [S_congr e0, S_wd]
  have e1 : ∀ s, Word 4 n s → ind (St s) * (sg (wt s) * K 4 n j (wt s))
      = SW 4 n (fun e => ind (St s) * (sg (wt s) * (ind (Nat.beq (wt e) j) * chw ch4 s e))) := by
    intro s hs
    rw [SW_mul, SW_mul, char_kraw gf4_pairing n s hs j]
  rw [SW_congr e1, SW_swap]
  unfold wd
  rw [← SW_mul]
  apply SW_congr
  intro e he
  have e2 : SW 4 n (fun s => ind (St s) * (sg (wt s) * (ind (Nat.beq (wt e) j) * chw ch4 s e)))
      = ind (Nat.beq (wt e) j) * shsum n St e := by
    unfold shsum
    rw [← SW_mul]
    exact SW_congr (fun s _ => by ring)
  rw [e2, shsum_cases hS he]
  ring

/-! ## 4. The normalizer code `N = S^⊥` -/

/-- Normalizer code `N = S^⊥` (trace-Hermitian dual). -/
noncomputable def normB (n : Nat) (St : List Nat → Bool) : List Nat → Bool := dualB 4 n ch4 St

theorem norm_spec {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) {y : List Nat} (hy : Word 4 n y) :
    normB n St y = true ↔ ∀ x, Word 4 n x → St x = true → chw ch4 x y = 1 :=
  dual_spec (by decide) gf4_grp gf4_pairing hS.add hy

theorem stab_sub_norm {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) {s : List Nat}
    (hs : Word 4 n s) (h : St s = true) : normB n St s = true :=
  (norm_spec hS hs).2 (fun x hx hxS => hS.orth x s hx hs hxS h)

theorem chw_zeros_right {q : Nat} {ad : Nat → Nat → Nat} {ch : Nat → Nat → Int} (P : IsPairing q ad ch) :
    ∀ {n : Nat} {x : List Nat}, Word q n x → chw ch x (zeros n) = 1
  | 0, [], _ => rfl
  | 0, _ :: _, hx => hx.elim
  | _+1, [], hx => hx.elim
  | n+1, a :: x, hx => by
    have h0 : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le a) hx.1
    show ch a 0 * chw ch x (zeros n) = 1
    rw [chw_zeros_right P hx.2, P.symm a 0 hx.1 h0, P.zero a hx.1]
    ring

theorem norm_closed {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) :
    ∀ y y', Word 4 n y → Word 4 n y' → normB n St y = true → normB n St y' = true →
      normB n St (wop x4 y y') = true := by
  intro y y' hy hy' h h'
  have hw : Word 4 n (wop x4 y y') := word_wop gf4_grp.ad_lt hy hy'
  apply (norm_spec hS hw).2
  intro x hx hxS
  rw [chw_symm gf4_pairing n x (wop x4 y y') hx hw, chw_mul gf4_pairing n y y' x hy hy' hx,
    chw_symm gf4_pairing n y x hy hx, chw_symm gf4_pairing n y' x hy' hx,
    (norm_spec hS hy).1 h x hx hxS, (norm_spec hS hy').1 h' x hx hxS]
  ring

theorem norm_add {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) : IsAdd 4 n x4 x4 (normB n St) where
  zero_mem := (norm_spec hS (word_zeros (by decide) n)).2 (fun _ hx _ => chw_zeros_right gf4_pairing hx)
  ad_mem := norm_closed hS
  sb_mem := norm_closed hS

theorem zcancel_left {a b c : Int} (hc : 0 < c) (h : c * a = c * b) : a = b :=
  zle_antisymm (zle_of_mul_le_mul_left hc (zle_of_eq h)) (zle_of_mul_le_mul_left hc (zle_of_eq h.symm))

/-- **Quantum MacWilliams identity**: `Σ_i A_i K_j(i) = |S| B_j`. -/
theorem qmac_S {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) (j : Nat) :
    S (n+1) (fun i => wd 4 n St i * K 4 n j i) = card 4 n St * wd 4 n (normB n St) j :=
  macwilliams gf4_grp gf4_pairing hS.add j

theorem wd_nonneg (q n : Nat) (C : List Nat → Bool) (i : Nat) : 0 ≤ wd q n C i :=
  SW_nonneg (fun _ _ => zmul_nonneg (ind_nonneg _) (ind_nonneg _))

/-- `A_j ≤ B_j` -/
theorem wd_stab_le_norm {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) (i : Nat) :
    wd 4 n St i ≤ wd 4 n (normB n St) i := by
  unfold wd
  apply SW_le
  intro x hx
  cases hxS : St x with
  | false => rw [ind_false_mul]; exact zmul_nonneg (ind_nonneg _) (ind_nonneg _)
  | true => rw [stab_sub_norm hS hx hxS]; exact zle_refl _

/-- Distance `d` (degenerate codes allowed): `N \ S` has no word of weight below `d`. -/
def QDist (n : Nat) (St : List Nat → Bool) (d : Nat) : Prop :=
  ∀ e, Word 4 n e → normB n St e = true → wt e < d → St e = true

/-- Pure distance `d`: every nonzero word of `N` has weight at least `d`. -/
def QPure (n : Nat) (St : List Nat → Bool) (d : Nat) : Prop :=
  ∀ e, Word 4 n e → normB n St e = true → wt e < d → wt e = 0

/-- Below the distance, `A_i = B_i`. -/
theorem wd_eq_below {n d : Nat} {St : List Nat → Bool} (hS : IsStab n St) (hd : QDist n St d)
    {i : Nat} (hi : i < d) : wd 4 n (normB n St) i = wd 4 n St i := by
  unfold wd
  apply SW_congr
  intro e he
  cases hw : Nat.beq (wt e) i with
  | false => rw [ind_false]; ring
  | true =>
    have hwi : wt e = i := nbeq_eq hw
    cases hN : normB n St e with
    | true => rw [hd e he hN (by rw [hwi]; exact hi)]
    | false =>
      cases hSe : St e with
      | false => rfl
      | true => rw [stab_sub_norm hS he hSe] at hN; exact nomatch hN

/-! ## 5. Masks -/

/-- A mask of length `n` (positions with `true` belong to the mask). -/
def Mask : Nat → List Bool → Prop
  | 0, [] => True
  | 0, _ :: _ => False
  | _+1, [] => False
  | n+1, _ :: m => Mask n m

def bv : Bool → Nat
  | true => 1
  | false => 0

/-- Size of a mask. -/
def msize : List Bool → Nat
  | [] => 0
  | t :: m => msize m + bv t

/-- Complementary mask. -/
def mnot : List Bool → List Bool
  | [] => []
  | t :: m => (!t) :: mnot m

/-- The support of a word lies in the mask: `e_i ≠ 0 ⇒ m_i = true`. -/
def inMask : List Bool → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => true
  | _ :: _, [] => true
  | t :: m, a :: x => (t || Nat.beq a 0) && inMask m x

theorem mask_mnot : ∀ {n : Nat} {m : List Bool}, Mask n m → Mask n (mnot m)
  | 0, [], _ => True.intro
  | 0, _ :: _, hm => hm.elim
  | _+1, [], hm => hm.elim
  | n+1, _ :: m, hm => @mask_mnot n m hm

theorem inMask_zeros : ∀ {n : Nat} {m : List Bool}, Mask n m → inMask m (zeros n) = true
  | 0, [], _ => rfl
  | 0, _ :: _, hm => hm.elim
  | _+1, [], hm => hm.elim
  | n+1, t :: m, hm => by
    show ((t || Nat.beq 0 0) && inMask m (zeros n)) = true
    rw [inMask_zeros (n := n) (m := m) hm]
    cases t <;> rfl

theorem wt_le_msize {q : Nat} : ∀ {n : Nat} {m : List Bool} {e : List Nat},
    Mask n m → Word q n e → inMask m e = true → wt e ≤ msize m
  | 0, [], [], _, _, _ => Nat.le_refl 0
  | 0, [], _ :: _, _, he, _ => he.elim
  | 0, _ :: _, _, hm, _, _ => hm.elim
  | _+1, [], _, hm, _, _ => hm.elim
  | _+1, _ :: _, [], _, he, _ => he.elim
  | n+1, t :: m, a :: e, hm, he, h => by
    show wt e + dn (Nat.beq a 0) ≤ msize m + bv t
    cases t with
    | true =>
      have h1 : inMask m e = true := h
      exact Nat.add_le_add (wt_le_msize (n := n) (m := m) (e := e) hm he.2 h1) (dn_le_one _)
    | false =>
      have h' : (Nat.beq a 0 && inMask m e) = true := h
      cases ha : Nat.beq a 0 with
      | true =>
        rw [ha] at h'
        exact Nat.add_le_add (wt_le_msize (n := n) (m := m) (e := e) hm he.2 h') (Nat.le_refl 0)
      | false =>
        rw [ha] at h'
        exact nomatch h'

/-- Character sum over a mask: `Σ_{e ⊆ m} χ(e,y) = q^{|m|} [y ⊆ m^c]`. -/
theorem mask_char {q : Nat} {ad : Nat → Nat → Nat} {ch : Nat → Nat → Int} (P : IsPairing q ad ch) :
    ∀ (n : Nat) (m : List Bool) (y : List Nat), Mask n m → Word q n y →
      SW q n (fun e => ind (inMask m e) * chw ch e y) = pw (q : Int) (msize m) * ind (inMask (mnot m) y) := by
  intro n
  induction n with
  | zero =>
    intro m y hm hy
    cases m with
    | cons _ _ => exact hm.elim
    | nil =>
      cases y with
      | cons _ _ => exact hy.elim
      | nil => rfl
  | succ n ih =>
    intro m y hm hy
    cases m with
    | nil => exact hm.elim
    | cons t m =>
      cases y with
      | nil => exact hy.elim
      | cons b y =>
        have hb : b < q := hy.1
        have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
        rw [SW_succ]
        have e1 : ∀ a, a < q → SW q n (fun e => ind (inMask (t :: m) (a :: e)) * chw ch (a :: e) (b :: y))
            = (ind (t || Nat.beq a 0) * ch a b) * (pw (q : Int) (msize m) * ind (inMask (mnot m) y)) := by
          intro a _
          show SW q n (fun e => ind ((t || Nat.beq a 0) && inMask m e) * (ch a b * chw ch e y)) = _
          have e2 : ∀ e, Word q n e → ind ((t || Nat.beq a 0) && inMask m e) * (ch a b * chw ch e y)
              = (ind (t || Nat.beq a 0) * ch a b) * (ind (inMask m e) * chw ch e y) := by
            intro e _; rw [ind_and]; ring
          rw [SW_congr e2, SW_mul, ih m y hm hy.2]
        rw [S_congr e1, S_mul_right]
        cases t with
        | true =>
          show S q (fun a => ind true * ch a b) * (pw (q : Int) (msize m) * ind (inMask (mnot m) y))
            = pw (q : Int) (msize m + 1) * ind (Nat.beq b 0 && inMask (mnot m) y)
          have e3 : ∀ a, a < q → ind true * ch a b = ch b a := by
            intro a ha; rw [ind_true_mul, P.symm a b ha hb]
          rw [S_congr e3, P.orth b hb, pw_succ, ind_and]
          ring
        | false =>
          show S q (fun a => ind (Nat.beq a 0) * ch a b) * (pw (q : Int) (msize m) * ind (inMask (mnot m) y))
            = pw (q : Int) (msize m) * ind (inMask (mnot m) y)
          rw [S_beq hq, P.zero b hb]
          ring

end BinaryQECC
