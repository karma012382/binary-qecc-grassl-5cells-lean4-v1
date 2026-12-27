import BinaryQECC.Coding.Counting

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace BinaryQECC

/-! # Additive codes and the MacWilliams identity

* Alphabet group: an addition `ad` and a subtraction `sb` on `{0,…,q-1}` (here the addition of `GF(4)`).
* Additive code `C`: contains the zero word and is closed under letterwise addition and subtraction.
* For a pairing (character) `χ` with values `±1` and the dual code
  `C^⊥ = {y : ∀ x ∈ C, χ(x,y) = 1}`, the **MacWilliams identity**
  `Σ_i W_C(i) K_j(i) = |C| · W_{C^⊥}(j)`. -/

/-! ## 1. Alphabet and letterwise operations -/

/-- Translation structure on the alphabet `{0,…,q-1}`: addition `ad`, subtraction `sb`, and the laws
that make every translation a bijection. -/
structure IsGrp (q : Nat) (ad sb : Nat → Nat → Nat) : Prop where
  ad_lt : ∀ a b, a < q → b < q → ad a b < q
  sb_lt : ∀ a b, a < q → b < q → sb a b < q
  ad_sb : ∀ a b, a < q → b < q → sb (ad a b) b = a
  sb_ad : ∀ a b, a < q → b < q → ad (sb a b) b = a
  zero_ad : ∀ a, a < q → ad 0 a = a

/-- Letterwise operation on words. -/
def wop (f : Nat → Nat → Nat) : List Nat → List Nat → List Nat
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | a :: x, b :: y => f a b :: wop f x y

/-- The zero word. -/
def zeros : Nat → List Nat
  | 0 => []
  | n+1 => 0 :: zeros n

/-- Hamming weight. -/
def wt : List Nat → Nat
  | [] => 0
  | a :: x => wt x + dn (Nat.beq a 0)

theorem wop_cons (f : Nat → Nat → Nat) (a b : Nat) (x y : List Nat) :
    wop f (a :: x) (b :: y) = f a b :: wop f x y := rfl

theorem word_wop {q : Nat} {f : Nat → Nat → Nat} (hf : ∀ a b, a < q → b < q → f a b < q) :
    ∀ {n : Nat} {x y : List Nat}, Word q n x → Word q n y → Word q n (wop f x y)
  | 0, [], [], _, _ => True.intro
  | 0, [], _ :: _, _, hy => hy.elim
  | 0, _ :: _, _, hx, _ => hx.elim
  | _+1, [], _, hx, _ => hx.elim
  | _+1, _ :: _, [], _, hy => hy.elim
  | _+1, a :: _, b :: _, hx, hy => ⟨hf a b hx.1 hy.1, word_wop hf hx.2 hy.2⟩

theorem word_zeros {q : Nat} (hq : 0 < q) : ∀ n : Nat, Word q n (zeros n)
  | 0 => True.intro
  | n+1 => ⟨hq, word_zeros hq n⟩

theorem wt_le {q : Nat} : ∀ {n : Nat} {x : List Nat}, Word q n x → wt x ≤ n
  | 0, [], _ => Nat.le_refl 0
  | 0, _ :: _, hx => hx.elim
  | _+1, [], hx => hx.elim
  | n+1, _ :: _, hx => by
    show _ + _ ≤ n + 1
    exact Nat.le_trans (Nat.add_le_add_right (wt_le hx.2) _) (Nat.add_le_add_left (dn_le_one _) n)

theorem wop_ad_sb {q : Nat} {ad sb : Nat → Nat → Nat} (G : IsGrp q ad sb) :
    ∀ {n : Nat} {c x : List Nat}, Word q n c → Word q n x → wop sb (wop ad c x) x = c
  | 0, [], [], _, _ => rfl
  | 0, [], _ :: _, _, hx => hx.elim
  | 0, _ :: _, _, hc, _ => hc.elim
  | _+1, [], _, hc, _ => hc.elim
  | _+1, _ :: _, [], _, hx => hx.elim
  | _+1, b :: c, a :: x, hc, hx => by
    rw [wop_cons, wop_cons, G.ad_sb b a hc.1 hx.1, wop_ad_sb G hc.2 hx.2]

/-- A translation of the alphabet does not change a sum. -/
theorem S_shift {q : Nat} {ad sb : Nat → Nat → Nat} (G : IsGrp q ad sb) {a : Nat} (ha : a < q)
    (g : Nat → Int) : S q (fun b => g (ad b a)) = S q g := by
  have e1 : ∀ b, b < q → g (ad b a) = S q (fun c => ind (Nat.beq (ad b a) c) * g c) :=
    fun b hb => (S_beq' (G.ad_lt b a hb ha) g).symm
  rw [S_congr e1, S_swap]
  apply S_congr
  intro c hc
  have e2 : ∀ b, b < q → ind (Nat.beq (ad b a) c) * g c = ind (Nat.beq b (sb c a)) * g c := by
    intro b hb
    cases h : Nat.beq b (sb c a) with
    | true =>
      rw [nbeq_eq h, G.sb_ad c a hc ha, nbeq_refl]
    | false =>
      have hne : ad b a ≠ c := by
        intro e
        have h1 := G.ad_sb b a hb ha
        rw [e] at h1
        exact nbeq_ne h h1.symm
      rw [nbeq_false hne]
  rw [S_congr e2, S_beq (G.sb_lt c a hc ha)]

/-- The translation `x ↦ x ⊕ c` of words does not change a sum. -/
theorem SW_shift {q : Nat} {ad sb : Nat → Nat → Nat} (G : IsGrp q ad sb) :
    ∀ {n : Nat} {c : List Nat}, Word q n c → ∀ f : List Nat → Int,
      SW q n (fun x => f (wop ad x c)) = SW q n f
  | 0, [], _, _ => rfl
  | 0, _ :: _, hc, _ => hc.elim
  | _+1, [], hc, _ => hc.elim
  | n+1, a :: c, hc, f => by
    rw [SW_succ, SW_succ]
    have e : ∀ b, b < q → SW q n (fun x => f (wop ad (b :: x) (a :: c)))
        = SW q n (fun x => f (ad b a :: x)) :=
      fun b _ => SW_shift G hc.2 (fun y => f (ad b a :: y))
    rw [S_congr e]
    exact S_shift G hc.1 (fun b => SW q n (fun x => f (b :: x)))

/-! ## 2. Additive codes and weight distributions -/

/-- Additive code: contains the zero word, closed under letterwise addition and subtraction. -/
structure IsAdd (q n : Nat) (ad sb : Nat → Nat → Nat) (C : List Nat → Bool) : Prop where
  zero_mem : C (zeros n) = true
  ad_mem : ∀ x y, Word q n x → Word q n y → C x = true → C y = true → C (wop ad x y) = true
  sb_mem : ∀ x y, Word q n x → Word q n y → C x = true → C y = true → C (wop sb x y) = true

theorem mem_shift {q n : Nat} {ad sb : Nat → Nat → Nat} (G : IsGrp q ad sb) {C : List Nat → Bool}
    (hC : IsAdd q n ad sb C) {c x : List Nat} (hc : Word q n c) (hx : Word q n x) (hxC : C x = true) :
    C (wop ad c x) = C c := by
  cases h : C c with
  | true => exact hC.ad_mem c x hc hx h hxC
  | false =>
    cases h2 : C (wop ad c x) with
    | false => rfl
    | true =>
      have h3 := hC.sb_mem (wop ad c x) x (word_wop G.ad_lt hc hx) hx h2 hxC
      rw [wop_ad_sb G hc hx, h] at h3
      exact nomatch h3

/-- Weight distribution `W_C(i) = #{x ∈ C : wt(x) = i}`. -/
noncomputable def wd (q n : Nat) (C : List Nat → Bool) (i : Nat) : Int :=
  SW q n (fun x => ind (C x) * ind (Nat.beq (wt x) i))

theorem card_pos {q n : Nat} {ad sb : Nat → Nat → Nat} (hq : 0 < q) {C : List Nat → Bool}
    (hC : IsAdd q n ad sb C) : 0 < card q n C := by
  unfold card
  rw [SW_split_point (word_zeros hq n), hC.zero_mem, ind_true]
  have h : 0 ≤ SW q n (fun y => (1 - ind (weq y (zeros n))) * ind (C y)) := by
    apply SW_nonneg
    intro y _
    cases weq y (zeros n) with
    | true => rw [ind_true]; exact zle_of_eq (by ring)
    | false =>
      have e : (1 - ind false) * ind (C y) = ind (C y) := by rw [ind_false]; ring
      rw [e]; exact ind_nonneg _
  exact zlt_of_add_one_le (by zlin h)

/-- A sum of a function of the weight, written with the weight distribution. -/
theorem S_wd (q n : Nat) (C : List Nat → Bool) (F : Nat → Int) :
    S (n+1) (fun i => wd q n C i * F i) = SW q n (fun x => ind (C x) * F (wt x)) := by
  unfold wd
  have e : ∀ i, i < n + 1 → SW q n (fun x => ind (C x) * ind (Nat.beq (wt x) i)) * F i
      = SW q n (fun x => ind (Nat.beq (wt x) i) * (ind (C x) * F i)) := by
    intro i _
    rw [← SW_mul_right]
    exact SW_congr (fun x _ => by ring)
  rw [S_congr e, ← SW_S_swap]
  apply SW_congr
  intro x hx
  exact S_beq' (Nat.lt_succ_of_le (wt_le hx)) (fun i => ind (C x) * F i)

/-! ## 3. Pairings with values ±1 and the MacWilliams identity -/

/-- Pairing with values `±1`: multiplicative in the first argument, symmetric, `χ(0,b) = 1`, and
orthogonal, `Σ_b χ(a,b) = q[a=0]`. -/
structure IsPairing (q : Nat) (ad : Nat → Nat → Nat) (ch : Nat → Nat → Int) : Prop where
  mul : ∀ a a' b, a < q → a' < q → b < q → ch (ad a a') b = ch a b * ch a' b
  symm : ∀ a b, a < q → b < q → ch a b = ch b a
  pm : ∀ a b, a < q → b < q → ch a b = 1 ∨ ch a b = -1
  zero : ∀ b, b < q → ch 0 b = 1
  orth : ∀ a, a < q → S q (fun b => ch a b) = (q : Int) * ind (Nat.beq a 0)

/-- Character of words `χ(x,y) = Π_i χ(x_i, y_i)`. -/
noncomputable def chw (ch : Nat → Nat → Int) : List Nat → List Nat → Int
  | [], [] => 1
  | [], _ :: _ => 1
  | _ :: _, [] => 1
  | a :: x, b :: y => ch a b * chw ch x y

theorem chw_cons (ch : Nat → Nat → Int) (a b : Nat) (x y : List Nat) :
    chw ch (a :: x) (b :: y) = ch a b * chw ch x y := rfl

theorem chw_mul {q : Nat} {ad : Nat → Nat → Nat} {ch : Nat → Nat → Int} (P : IsPairing q ad ch) :
    ∀ (n : Nat) (x x' y : List Nat), Word q n x → Word q n x' → Word q n y →
      chw ch (wop ad x x') y = chw ch x y * chw ch x' y := by
  intro n
  induction n with
  | zero =>
    intro x x' y hx hx' hy
    cases x with
    | cons _ _ => exact hx.elim
    | nil =>
      cases x' with
      | cons _ _ => exact hx'.elim
      | nil =>
        cases y with
        | cons _ _ => exact hy.elim
        | nil => rfl
  | succ n ih =>
    intro x x' y hx hx' hy
    cases x with
    | nil => exact hx.elim
    | cons a x =>
      cases x' with
      | nil => exact hx'.elim
      | cons a' x' =>
        cases y with
        | nil => exact hy.elim
        | cons b y =>
          rw [wop_cons, chw_cons, chw_cons, chw_cons, P.mul a a' b hx.1 hx'.1 hy.1,
            ih x x' y hx.2 hx'.2 hy.2]
          ring

theorem chw_symm {q : Nat} {ad : Nat → Nat → Nat} {ch : Nat → Nat → Int} (P : IsPairing q ad ch) :
    ∀ (n : Nat) (x y : List Nat), Word q n x → Word q n y → chw ch x y = chw ch y x := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy
    cases x with
    | cons _ _ => exact hx.elim
    | nil =>
      cases y with
      | cons _ _ => exact hy.elim
      | nil => rfl
  | succ n ih =>
    intro x y hx hy
    cases x with
    | nil => exact hx.elim
    | cons a x =>
      cases y with
      | nil => exact hy.elim
      | cons b y => rw [chw_cons, chw_cons, P.symm a b hx.1 hy.1, ih x y hx.2 hy.2]

theorem pm_mul {a b : Int} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  cases ha with
  | inl h => rw [h]; cases hb with
    | inl h' => rw [h']; exact Or.inl rfl
    | inr h' => rw [h']; exact Or.inr rfl
  | inr h => rw [h]; cases hb with
    | inl h' => rw [h']; exact Or.inr rfl
    | inr h' => rw [h']; exact Or.inl rfl

theorem chw_pm {q : Nat} {ad : Nat → Nat → Nat} {ch : Nat → Nat → Int} (P : IsPairing q ad ch) :
    ∀ (n : Nat) (x y : List Nat), Word q n x → Word q n y → chw ch x y = 1 ∨ chw ch x y = -1 := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy
    cases x with
    | cons _ _ => exact hx.elim
    | nil =>
      cases y with
      | cons _ _ => exact hy.elim
      | nil => exact Or.inl rfl
  | succ n ih =>
    intro x y hx hy
    cases x with
    | nil => exact hx.elim
    | cons a x =>
      cases y with
      | nil => exact hy.elim
      | cons b y => rw [chw_cons]; exact pm_mul (P.pm a b hx.1 hy.1) (ih x y hx.2 hy.2)

/-- Krawtchouk values as character sums: `Σ_{wt(y) = j} χ(x,y) = K_j(wt x)`. -/
theorem char_kraw {q : Nat} {ad : Nat → Nat → Nat} {ch : Nat → Nat → Int} (P : IsPairing q ad ch) :
    ∀ (n : Nat) (x : List Nat), Word q n x → ∀ j : Nat,
      SW q n (fun y => ind (Nat.beq (wt y) j) * chw ch x y) = K q n j (wt x) := by
  intro n
  induction n with
  | zero =>
    intro x hx j
    cases x with
    | cons _ _ => exact hx.elim
    | nil =>
      show ind (Nat.beq 0 j) * 1 = K q 0 j 0
      rw [K_len_zero, nbeq_comm]; ring
  | succ n ih =>
    intro x hx j
    cases x with
    | nil => exact hx.elim
    | cons a x =>
      have ha : a < q := hx.1
      have hx' : Word q n x := hx.2
      have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
      rw [SW_succ]
      have e : ∀ b, b < q → SW q n (fun y => ind (Nat.beq (wt (b :: y)) j) * chw ch (a :: x) (b :: y))
          = ind (Nat.beq b 0) * (ch a b * (K q n j (wt x) - Kp q n j (wt x))) + ch a b * Kp q n j (wt x) := by
        intro b _
        show SW q n (fun y => ind (Nat.beq (wt y + dn (Nat.beq b 0)) j) * (ch a b * chw ch x y)) = _
        have e3 : ∀ y, Word q n y → ind (Nat.beq (wt y + dn (Nat.beq b 0)) j) * (ch a b * chw ch x y)
            = ch a b * (ind (Nat.beq (wt y + dn (Nat.beq b 0)) j) * chw ch x y) := fun y _ => by ring
        rw [SW_congr e3, SW_mul]
        cases Nat.beq b 0 with
        | true =>
          rw [ind_true]
          show ch a b * SW q n (fun y => ind (Nat.beq (wt y) j) * chw ch x y) = _
          rw [ih x hx' j]; ring
        | false =>
          rw [ind_false]
          show ch a b * SW q n (fun y => ind (Nat.beq (wt y + 1) j) * chw ch x y) = _
          cases j with
          | zero =>
            show ch a b * SW q n (fun y => ind false * chw ch x y) = _
            rw [SW_eq_zero (fun y _ => ind_false_mul (chw ch x y)), Kp_zero]; ring
          | succ j =>
            show ch a b * SW q n (fun y => ind (Nat.beq (wt y) j) * chw ch x y) = _
            rw [ih x hx' j, Kp_succ]; ring
      rw [S_congr e, S_add, S_beq hq, S_mul_right, P.orth a ha, P.symm a 0 ha hq, P.zero a ha]
      show _ = K q (n+1) j (wt x + dn (Nat.beq a 0))
      cases Nat.beq a 0 with
      | true =>
        show _ = K q (n+1) j (wt x)
        rw [K_agree (wt_le hx') j, ind_true]; ring
      | false =>
        show _ = K q (n+1) j (wt x + 1)
        rw [K_differ, ind_false]; ring

theorem zeq_zero_of_eq_neg {a : Int} (h : a = -a) : a = 0 := by
  cases zle_or_lt a 0 with
  | inl h1 =>
    have h2 : 0 ≤ a := by rw [h]; exact zneg_nonneg h1
    exact zle_antisymm h1 h2
  | inr h1 =>
    have h2 : a ≤ 0 := by
      rw [h]
      have h3 := zle_of_lt h1
      zlin h3
    exact absurd h1 (znot_lt_of_le h2)

/-- Sum of a multiplicative function over an additive code: 0 if it takes the value `-1`. -/
theorem char_sum_zero {q n : Nat} {ad sb : Nat → Nat → Nat} (G : IsGrp q ad sb) {C : List Nat → Bool}
    (hC : IsAdd q n ad sb C) (ψ : List Nat → Int)
    (hmul : ∀ x x0, Word q n x → Word q n x0 → C x = true → C x0 = true → ψ (wop ad x x0) = ψ x * ψ x0)
    {x0 : List Nat} (hx0 : Word q n x0) (hC0 : C x0 = true) (hneg : ψ x0 = -1) :
    SW q n (fun x => ind (C x) * ψ x) = 0 := by
  have e1 := (SW_shift G hx0 (fun x => ind (C x) * ψ x)).symm
  have e2 : SW q n (fun x => ind (C (wop ad x x0)) * ψ (wop ad x x0))
      = SW q n (fun x => -(ind (C x) * ψ x)) := by
    apply SW_congr
    intro x hx
    rw [mem_shift G hC hx hx0 hC0]
    cases hcx : C x with
    | false => rw [ind_false]; ring
    | true => rw [hmul x x0 hx hx0 hcx hC0, hneg]; ring
  rw [SW_neg] at e2
  exact zeq_zero_of_eq_neg (e1.trans e2)

/-- Sum of a multiplicative function with values `±1` over an additive code: `|C|` or 0. -/
theorem char_sum_cases {q n : Nat} {ad sb : Nat → Nat → Nat} (G : IsGrp q ad sb) {C : List Nat → Bool}
    (hC : IsAdd q n ad sb C) (ψ : List Nat → Int)
    (hmul : ∀ x x0, Word q n x → Word q n x0 → C x = true → C x0 = true → ψ (wop ad x x0) = ψ x * ψ x0)
    (hpm : ∀ x, Word q n x → C x = true → ψ x = 1 ∨ ψ x = -1)
    (hne : SW q n (fun x => ind (C x) * ψ x) ≠ 0) :
    ∀ x, Word q n x → C x = true → ψ x = 1 := by
  intro x hx hcx
  cases hpm x hx hcx with
  | inl h => exact h
  | inr h => exact absurd (char_sum_zero G hC ψ hmul hx hcx h) hne

theorem SW_one_on {q n : Nat} {C : List Nat → Bool} (ψ : List Nat → Int)
    (h : ∀ x, Word q n x → C x = true → ψ x = 1) : SW q n (fun x => ind (C x) * ψ x) = card q n C := by
  unfold card
  apply SW_congr
  intro x hx
  cases hcx : C x with
  | false => rw [ind_false]; ring
  | true => rw [h x hx hcx]; ring

/-- Character sum `Σ_{x ∈ C} χ(x,y)`. -/
noncomputable def chsum (q n : Nat) (ch : Nat → Nat → Int) (C : List Nat → Bool) (y : List Nat) : Int :=
  SW q n (fun x => ind (C x) * chw ch x y)

/-- Indicator of the dual code `C^⊥` (words whose character sum is not 0). -/
noncomputable def dualB (q n : Nat) (ch : Nat → Nat → Int) (C : List Nat → Bool) (y : List Nat) : Bool :=
  !(decide (chsum q n ch C y = 0))

/-- Meaning of the dual code: `y ∈ C^⊥ ↔ ∀ x ∈ C, χ(x,y) = 1`. -/
theorem dual_spec {q n : Nat} {ad sb : Nat → Nat → Nat} {ch : Nat → Nat → Int} (hq : 0 < q)
    (G : IsGrp q ad sb) (P : IsPairing q ad ch) {C : List Nat → Bool} (hC : IsAdd q n ad sb C)
    {y : List Nat} (hy : Word q n y) :
    dualB q n ch C y = true ↔ ∀ x, Word q n x → C x = true → chw ch x y = 1 := by
  constructor
  · intro h
    have hne : chsum q n ch C y ≠ 0 := by
      intro e
      unfold dualB at h
      rw [decide_eq_true e] at h
      exact nomatch h
    exact char_sum_cases G hC (fun x => chw ch x y)
      (fun x x0 hx hx0 _ _ => chw_mul P n x x0 y hx hx0 hy)
      (fun x hx _ => chw_pm P n x y hx hy) hne
  · intro h
    have e : chsum q n ch C y = card q n C := SW_one_on (fun x => chw ch x y) h
    have hpos := card_pos hq hC
    have hne : chsum q n ch C y ≠ 0 := by
      rw [e]; intro e2; rw [e2] at hpos; exact zlt_irrefl 0 hpos
    unfold dualB
    rw [decide_eq_false hne]
    rfl

theorem chsum_cases {q n : Nat} {ad sb : Nat → Nat → Nat} {ch : Nat → Nat → Int}
    (G : IsGrp q ad sb) (P : IsPairing q ad ch) {C : List Nat → Bool} (hC : IsAdd q n ad sb C)
    {y : List Nat} (hy : Word q n y) :
    chsum q n ch C y = card q n C * ind (dualB q n ch C y) := by
  unfold dualB
  cases hd : decide (chsum q n ch C y = 0) with
  | true =>
    rw [of_decide_eq_true hd]
    show (0 : Int) = card q n C * 0
    ring
  | false =>
    have hne : chsum q n ch C y ≠ 0 := of_decide_eq_false hd
    have h := char_sum_cases G hC (fun x => chw ch x y)
      (fun x x0 hx hx0 _ _ => chw_mul P n x x0 y hx hx0 hy)
      (fun x hx _ => chw_pm P n x y hx hy) hne
    have e : chsum q n ch C y = card q n C := SW_one_on (fun x => chw ch x y) h
    rw [e]
    show card q n C = card q n C * 1
    ring

/-- **MacWilliams identity** for an additive code `C`: `Σ_i W_C(i) K_j(i) = |C| · W_{C^⊥}(j)`. -/
theorem macwilliams {q n : Nat} {ad sb : Nat → Nat → Nat} {ch : Nat → Nat → Int}
    (G : IsGrp q ad sb) (P : IsPairing q ad ch) {C : List Nat → Bool} (hC : IsAdd q n ad sb C) (j : Nat) :
    S (n+1) (fun i => wd q n C i * K q n j i) = card q n C * wd q n (dualB q n ch C) j := by
  rw [S_wd]
  have e1 : ∀ x, Word q n x → ind (C x) * K q n j (wt x)
      = SW q n (fun y => ind (C x) * (ind (Nat.beq (wt y) j) * chw ch x y)) := by
    intro x hx
    rw [SW_mul, char_kraw P n x hx j]
  rw [SW_congr e1, SW_swap]
  unfold wd
  rw [← SW_mul]
  apply SW_congr
  intro y hy
  have e2 : SW q n (fun x => ind (C x) * (ind (Nat.beq (wt y) j) * chw ch x y))
      = ind (Nat.beq (wt y) j) * chsum q n ch C y := by
    unfold chsum
    rw [← SW_mul]
    exact SW_congr (fun x _ => by ring)
  rw [e2, chsum_cases G P hC hy]
  ring

theorem weq_zeros {q : Nat} : ∀ {n : Nat} {x : List Nat}, Word q n x → weq x (zeros n) = Nat.beq (wt x) 0
  | 0, [], _ => rfl
  | 0, _ :: _, hx => hx.elim
  | _+1, [], hx => hx.elim
  | n+1, a :: x, hx => by
    show (Nat.beq a 0 && weq x (zeros n)) = Nat.beq (wt x + dn (Nat.beq a 0)) 0
    rw [weq_zeros hx.2]
    cases Nat.beq a 0 with
    | true => rfl
    | false =>
      show false = Nat.beq (wt x + 1) 0
      rfl

theorem wd_zero {q n : Nat} {ad sb : Nat → Nat → Nat} (hq : 0 < q) {C : List Nat → Bool}
    (hC : IsAdd q n ad sb C) : wd q n C 0 = 1 := by
  unfold wd
  have e : ∀ x, Word q n x → ind (C x) * ind (Nat.beq (wt x) 0) = ind (weq x (zeros n)) * ind (C x) := by
    intro x hx; rw [weq_zeros hx]; ring
  rw [SW_congr e, SW_point (word_zeros hq n), hC.zero_mem]
  rfl

end BinaryQECC
