import BinaryQECC.Method.Positions

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option synthInstance.maxSize 1024

/-! # Moments of a pure stabilizer relative to a fixed word

Let `S` be pure of distance 4 (every nonzero word of `N = S^⊥` has weight ≥ 4), `a` a fixed word,
`i = wt a`, `k = n - i`.  For `r + s + l ≤ 3`

  `4^r 4^s 4^l Σ_{b ∈ S} C(x_b, r) C(z_b, s) C(y_b, l) = |S| · C(i, r+s) C(r+s, r) C(k, l) 3^l`

(`moment`).  Proof: expansion over label words (`expand`); transfer of sums of functions of at most three
coordinates from `S` to the whole space (`oa`, from the mask character sum `mask_char` and purity);
closed form of the sum over the whole space (`vm`, by the trinomial Pascal rule `tpas`). -/

namespace BinaryQECC

/-! ## 1. Small tools -/

theorem add1 (r : Nat) : ∀ s, r + 1 + s = r + s + 1
  | 0 => rfl
  | s+1 => congrArg (· + 1) (add1 r s)

theorem ind_not_true : ind (!true) = 0 := rfl
theorem ind_not_false : ind (!false) = 1 := rfl

/-- Support of a label word. -/
def supp : List Nat → List Bool
  | [] => []
  | t :: σ => (!(Nat.beq t 0)) :: supp σ

theorem mask_supp : ∀ {n : Nat} {σ : List Nat}, Word 4 n σ → Mask n (supp σ)
  | 0, [], _ => True.intro
  | 0, _ :: _, h => h.elim
  | _+1, [], h => h.elim
  | n+1, _ :: σ, h => mask_supp (n := n) (σ := σ) h.2

theorem msize_supp : ∀ {n : Nat} {σ : List Nat}, Word 4 n σ →
    msize (supp σ) = lc 1 σ + lc 2 σ + lc 3 σ
  | 0, [], _ => rfl
  | 0, _ :: _, h => h.elim
  | _+1, [], h => h.elim
  | _+1, t :: σ, h => by
    have ih := msize_supp h.2
    rcases lt4_cases h.1 with e | e | e | e <;> subst e
    · exact ih
    · show msize (supp σ) + 1 = lc 1 σ + 1 + lc 2 σ + lc 3 σ
      rw [ih, add1, add1]
    · show msize (supp σ) + 1 = lc 1 σ + lc 2 σ + 1 + lc 3 σ
      rw [ih, add1]
    · show msize (supp σ) + 1 = lc 1 σ + lc 2 σ + lc 3 σ + 1
      rw [ih]

/-- Letter test: `x4 β γ = 0 ⇔ β = γ`. -/
theorem x4_beq {β γ : Nat} (hβ : β < 4) (hγ : γ < 4) : Nat.beq (x4 β γ) 0 = Nat.beq β γ := by
  rcases lt4_cases hβ with e | e | e | e <;> subst e <;>
  rcases lt4_cases hγ with e | e | e | e <;> subst e <;> rfl

/-! ## 2. Transfer for functions of few coordinates -/

/-- `f` depends only on the coordinates in the mask `T`. -/
def DepOn (n : Nat) (T : List Bool) (f : List Nat → Int) : Prop :=
  ∀ x y, Word 4 n x → Word 4 n y → inMask (mnot T) (wop x4 x y) = true → f x = f y

theorem fprod_dep : ∀ {n : Nat} {σ a : List Nat}, Word 4 n σ → Word 4 n a →
    DepOn n (supp σ) (fun b => fprod σ a b)
  | 0, [], _, _, _ => fun _ _ _ _ _ => rfl
  | 0, _ :: _, _, h, _ => h.elim
  | _+1, [], _, h, _ => h.elim
  | _+1, _ :: _, [], _, h => h.elim
  | _+1, t :: σ, α :: a, hσ, ha => by
    intro x y hx hy hm
    cases x with
    | nil => exact hx.elim
    | cons β x =>
      cases y with
      | nil => exact hy.elim
      | cons γ y =>
        have ih : inMask (mnot (supp σ)) (wop x4 x y) = true → fprod σ a x = fprod σ a y :=
          fprod_dep hσ.2 ha.2 x y hx.2 hy.2
        have hm1 : ((!(!(Nat.beq t 0)) || Nat.beq (x4 β γ) 0)
            && inMask (mnot (supp σ)) (wop x4 x y)) = true := hm
        show lab t α β * fprod σ a x = lab t α γ * fprod σ a y
        cases ht : Nat.beq t 0 with
        | true =>
          have e : t = 0 := nbeq_eq ht
          subst e
          have hm' : inMask (mnot (supp σ)) (wop x4 x y) = true := hm1
          show (1 : Int) * fprod σ a x = 1 * fprod σ a y
          rw [ih hm']
        | false =>
          rw [ht, x4_beq hx.1 hy.1] at hm1
          cases hb : Nat.beq β γ with
          | false =>
            rw [hb] at hm1
            have h2 : false = true := hm1
            exact nomatch h2
          | true =>
            have e : β = γ := nbeq_eq hb
            rw [hb] at hm1
            have hm' : inMask (mnot (supp σ)) (wop x4 x y) = true := hm1
            rw [e, ih hm']

/-- Number of words in a mask: `4^{|m|}`. -/
theorem cnt_mask {n : Nat} {m : List Bool} (hm : Mask n m) :
    SW 4 n (fun y => ind (inMask m y)) = pw 4 (msize m) := by
  have e := mask_char gf4_pairing n m (zeros n) hm (word_zeros (by decide) n)
  rw [inMask_zeros (mask_mnot hm), c4] at e
  have e2 : ∀ y, Word 4 n y → ind (inMask m y) = ind (inMask m y) * chw ch4 y (zeros n) :=
    fun y hy => by rw [chw_zeros_right gf4_pairing hy]; ring
  rw [SW_congr e2, e, ind_true]; ring

theorem pw_mnot : ∀ {n : Nat} {m : List Bool}, Mask n m →
    pw 4 (msize m) * pw 4 (msize (mnot m)) = pw 4 n
  | 0, [], _ => rfl
  | 0, _ :: _, h => h.elim
  | _+1, [], h => h.elim
  | n+1, t :: m, h => by
    have hm : Mask n m := h
    have ih := pw_mnot hm
    cases t with
    | true =>
      show pw 4 (msize m + 1) * pw 4 (msize (mnot m)) = pw 4 (n+1)
      rw [pw_succ 4 (msize m), pw_succ 4 n, ← ih]; ring
    | false =>
      show pw 4 (msize m) * pw 4 (msize (mnot m) + 1) = pw 4 (n+1)
      rw [pw_succ 4 (msize (mnot m)), pw_succ 4 n, ← ih]; ring

/-- Fibre size: the number of words of `S` with prescribed values on the mask `T` is `|S| / 4^{|T|}`. -/
theorem fib {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) (hp : QPure n St 4)
    {T : List Bool} (hT : Mask n T) (hs : msize T < 4) {v : List Nat} (hv : Word 4 n v) :
    pw 4 (msize T) * SW 4 n (fun b => ind (St b) * ind (inMask (mnot T) (wop x4 v b)))
      = card 4 n St := by
  have e1 : ∀ b, Word 4 n b → pw 4 (msize T) * (ind (St b) * ind (inMask (mnot T) (wop x4 v b)))
      = SW 4 n (fun e => ind (St b) * (ind (inMask T e) * (chw ch4 v e * chw ch4 b e))) := by
    intro b hb
    have hw : Word 4 n (wop x4 v b) := word_wop gf4_grp.ad_lt hv hb
    have m := mask_char gf4_pairing n T (wop x4 v b) hT hw
    rw [c4] at m
    have e2 : ∀ e, Word 4 n e → ind (St b) * (ind (inMask T e) * (chw ch4 v e * chw ch4 b e))
        = ind (St b) * (ind (inMask T e) * chw ch4 e (wop x4 v b)) := by
      intro e he
      rw [chw_symm gf4_pairing n e (wop x4 v b) he hw, chw_mul gf4_pairing n v b e hv hb he]
    rw [SW_congr e2, SW_mul, m]; ring
  rw [← SW_mul, SW_congr e1, SW_swap]
  have e3 : ∀ e, Word 4 n e →
      SW 4 n (fun b => ind (St b) * (ind (inMask T e) * (chw ch4 v e * chw ch4 b e)))
        = ind (weq e (zeros n)) * card 4 n St := by
    intro e he
    have e4 : SW 4 n (fun b => ind (St b) * (ind (inMask T e) * (chw ch4 v e * chw ch4 b e)))
        = ind (inMask T e) * chw ch4 v e * chsum 4 n ch4 St e := by
      unfold chsum; rw [← SW_mul]; apply SW_congr; intro b _; ring
    rw [e4, chsum_cases gf4_grp gf4_pairing hS.add he]
    cases hz : weq e (zeros n) with
    | true =>
      have ez : e = zeros n := weq_eq hz
      subst ez
      have h0 : dualB 4 n ch4 St (zeros n) = true := (norm_add hS).zero_mem
      rw [inMask_zeros hT, h0, chw_zeros_right gf4_pairing hv, ind_true]; ring
    | false =>
      cases hin : inMask T e with
      | false => rw [ind_false]; ring
      | true =>
        cases hN : dualB 4 n ch4 St e with
        | false => rw [ind_false]; ring
        | true =>
          have h0 : wt e = 0 := hp e he hN (Nat.lt_of_le_of_lt (wt_le_msize hT he hin) hs)
          rw [weq_zeros he, h0] at hz
          exact nomatch hz
  rw [SW_congr e3]
  exact SW_point (word_zeros (by decide) n) (fun _ => card 4 n St)

/-- **Transfer**: the sum over `S` of a function of at most three coordinates. -/
theorem oa {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) (hp : QPure n St 4)
    {T : List Bool} (hT : Mask n T) (hs : msize T < 4) (f : List Nat → Int) (hf : DepOn n T f) :
    pw 4 n * SW 4 n (fun b => ind (St b) * f b) = card 4 n St * SW 4 n f := by
  have e5 : ∀ v, Word 4 n v → card 4 n St * f v
      = pw 4 (msize T) * SW 4 n (fun b => ind (St b) * (ind (inMask (mnot T) (wop x4 v b)) * f v)) := by
    intro v hv
    have e8 : SW 4 n (fun b => ind (St b) * (ind (inMask (mnot T) (wop x4 v b)) * f v))
        = SW 4 n (fun b => ind (St b) * ind (inMask (mnot T) (wop x4 v b))) * f v := by
      rw [← SW_mul_right]; apply SW_congr; intro b _; ring
    rw [e8, ← zmul_assoc, fib hS hp hT hs hv]
  rw [← SW_mul 4 n (card 4 n St) f, SW_congr e5, SW_mul, SW_swap]
  have e6 : ∀ b, Word 4 n b →
      SW 4 n (fun v => ind (St b) * (ind (inMask (mnot T) (wop x4 v b)) * f v))
        = pw 4 (msize (mnot T)) * (ind (St b) * f b) := by
    intro b hb
    have e7 : ∀ v, Word 4 n v → ind (St b) * (ind (inMask (mnot T) (wop x4 v b)) * f v)
        = ind (St b) * f b * ind (inMask (mnot T) (wop x4 v b)) := by
      intro v hv
      cases hm : inMask (mnot T) (wop x4 v b) with
      | false => rw [ind_false]; ring
      | true => rw [hf v b hv hb hm]; ring
    rw [SW_congr e7, SW_mul]
    rw [SW_shift gf4_grp hb (fun y => ind (inMask (mnot T) y)), cnt_mask (mask_mnot hT)]
    ring
  rw [SW_congr e6, SW_mul, ← pw_mnot hT]
  ring

/-! ## 3. Closed form of the sum over the whole space -/

/-- `C(i, r+s) C(r+s, r)`: the number of ways to choose the two kinds of labels. -/
noncomputable def T (i r s : Nat) : Int := C i (r + s) * C (r + s) r

noncomputable def TR (i : Nat) : Nat → Nat → Int
  | 0, _ => 0
  | r+1, s => T i r s

noncomputable def TS (i r : Nat) : Nat → Int
  | 0 => 0
  | s+1 => T i r s

/-- Trinomial Pascal rule. -/
theorem tpas (i : Nat) : ∀ r s, T (i+1) r s = T i r s + TR i r s + TS i r s
  | 0, 0 => by
    show C (i+1) 0 * C 0 0 = C i 0 * C 0 0 + 0 + 0
    rw [C_zero_right (i+1), C_zero_right i, C_zero_right 0]; ring
  | 0, s+1 => by
    show C (i+1) (0 + (s+1)) * C (0 + (s+1)) 0
      = C i (0 + (s+1)) * C (0 + (s+1)) 0 + 0 + C i (0 + s) * C (0 + s) 0
    rw [Nat.zero_add, Nat.zero_add, C_succ_succ i s, C_zero_right (s+1), C_zero_right s]; ring
  | r+1, 0 => by
    show C (i+1) (r+1) * C (r+1) (r+1) = C i (r+1) * C (r+1) (r+1) + C i r * C r r + 0
    rw [C_succ_succ i r, C_self (r+1), C_self r]; ring
  | r+1, s+1 => by
    show C (i+1) (r+1+s+1) * C (r+1+s+1) (r+1)
      = C i (r+1+s+1) * C (r+1+s+1) (r+1) + C i (r+s+1) * C (r+s+1) r
        + C i (r+1+s) * C (r+1+s) (r+1)
    rw [← add1 r s, C_succ_succ i (r+1+s), C_succ_succ (r+1+s) r]; ring

/-- Number of zero coordinates. -/
def nz0 : List Nat → Nat
  | [] => 0
  | α :: a => nz0 a + bv (Nat.beq α 0)

/-- The value `C(i, r+s) C(r+s, r) C(k, l) 3^l`. -/
noncomputable def Nm (i k r s l : Nat) : Int := T i r s * C k l * pw 3 l

/-- `4^r 4^s 4^l` -/
noncomputable def P3 (r s l : Nat) : Int := pw 4 r * pw 4 s * pw 4 l

theorem sX {α : Nat} (h : α < 4) : S 4 (fun β => ind (isX α β)) = ind (!(Nat.beq α 0)) := by
  rcases lt4_cases h with e | e | e | e <;> subst e <;> rfl
theorem sZ {α : Nat} (h : α < 4) : S 4 (fun β => ind (isZ α β)) = ind (!(Nat.beq α 0)) := by
  rcases lt4_cases h with e | e | e | e <;> subst e <;> rfl
theorem sY {α : Nat} (h : α < 4) : S 4 (fun β => ind (isY α β)) = 3 * ind (Nat.beq α 0) := by
  rcases lt4_cases h with e | e | e | e <;> subst e <;> rfl

theorem s4lab {α : Nat} (h : α < 4) (g0 gR gS gL : Int) :
    S 4 (fun β => g0 + ind (isX α β) * gR + ind (isZ α β) * gS + ind (isY α β) * gL)
      = 4 * g0 + ind (!(Nat.beq α 0)) * (gR + gS) + 3 * ind (Nat.beq α 0) * gL := by
  rw [S_add, S_add, S_add, S_const, S_mul_right, S_mul_right, S_mul_right, sX h, sZ h, sY h, c4]
  ring

theorem t0 : ∀ r s, pw 4 r * pw 4 s * (C 0 r * C 0 s) = T 0 r s
  | 0, 0 => rfl
  | 0, s+1 => by
    show pw 4 0 * pw 4 (s+1) * (C 0 0 * 0) = 0 * C (0 + (s+1)) 0; ring
  | r+1, 0 => by
    show pw 4 (r+1) * pw 4 0 * (0 * C 0 0) = 0 * C (r+1) (r+1); ring
  | r+1, s+1 => by
    show pw 4 (r+1) * pw 4 (s+1) * (0 * 0) = 0 * C (r+1+(s+1)) (r+1); ring

/-- Sum over the whole space: `4^{r+s+l} Σ_b E = 4^n N`. -/
theorem vm : ∀ (n : Nat) (a : List Nat), Word 4 n a → ∀ (r s l : Nat),
    P3 r s l * SW 4 n (fun b => Ef a r s l b) = pw 4 n * Nm (wt a) (nz0 a) r s l := by
  intro n
  induction n with
  | zero =>
    intro a ha r s l
    cases a with
    | cons _ _ => exact ha.elim
    | nil =>
      cases l with
      | succ l =>
        show pw 4 r * pw 4 s * pw 4 (l+1) * (C 0 r * C 0 s * 0) = 1 * (T 0 r s * 0 * pw 3 (l+1))
        ring
      | zero =>
        show pw 4 r * pw 4 s * 1 * (C 0 r * C 0 s * 1) = 1 * (T 0 r s * 1 * 1)
        rw [← t0 r s]; ring
  | succ n ih =>
    intro a ha r s l
    cases a with
    | nil => exact ha.elim
    | cons α a =>
      have hα : α < 4 := ha.1
      have e1 : ∀ β, β < 4 → SW 4 n (fun b => Ef (α :: a) r s l (β :: b))
          = SW 4 n (fun b => Ef a r s l b) + ind (isX α β) * SW 4 n (fun b => EpR a r s l b)
            + ind (isZ α β) * SW 4 n (fun b => EpS a r s l b)
            + ind (isY α β) * SW 4 n (fun b => EpL a r s l b) := by
        intro β _
        rw [SW_congr (fun b _ => Erec α β a b r s l), SW_add, SW_add, SW_add, SW_mul, SW_mul, SW_mul]
      rw [SW_succ, S_congr e1, s4lab hα]
      -- the four instances of the induction hypothesis
      have hG : P3 r s l * SW 4 n (fun b => Ef a r s l b)
          = pw 4 n * (T (wt a) r s * C (nz0 a) l * pw 3 l) := ih a ha.2 r s l
      have hR : P3 r s l * SW 4 n (fun b => EpR a r s l b)
          = 4 * (pw 4 n * (TR (wt a) r s * C (nz0 a) l * pw 3 l)) := by
        cases r with
        | zero =>
          have z : SW 4 n (fun b => EpR a 0 s l b) = 0 :=
            SW_eq_zero (fun b _ => by
              show (0 : Int) * C (cnt2 isZ a b) s * C (cnt2 isY a b) l = 0; ring)
          rw [z]
          show P3 0 s l * 0 = 4 * (pw 4 n * (0 * C (nz0 a) l * pw 3 l)); ring
        | succ r =>
          have h := ih a ha.2 r s l
          show pw 4 r * 4 * pw 4 s * pw 4 l * SW 4 n (fun b => Ef a r s l b)
            = 4 * (pw 4 n * Nm (wt a) (nz0 a) r s l)
          rw [← h]; unfold P3; ring
      have hS' : P3 r s l * SW 4 n (fun b => EpS a r s l b)
          = 4 * (pw 4 n * (TS (wt a) r s * C (nz0 a) l * pw 3 l)) := by
        cases s with
        | zero =>
          have z : SW 4 n (fun b => EpS a r 0 l b) = 0 :=
            SW_eq_zero (fun b _ => by
              show C (cnt2 isX a b) r * (0 : Int) * C (cnt2 isY a b) l = 0; ring)
          rw [z]
          show P3 r 0 l * 0 = 4 * (pw 4 n * (0 * C (nz0 a) l * pw 3 l)); ring
        | succ s =>
          have h := ih a ha.2 r s l
          show pw 4 r * (pw 4 s * 4) * pw 4 l * SW 4 n (fun b => Ef a r s l b)
            = 4 * (pw 4 n * Nm (wt a) (nz0 a) r s l)
          rw [← h]; unfold P3; ring
      have hL : 3 * (P3 r s l * SW 4 n (fun b => EpL a r s l b))
          = 4 * (pw 4 n * (T (wt a) r s * Cp (nz0 a) l * pw 3 l)) := by
        cases l with
        | zero =>
          have z : SW 4 n (fun b => EpL a r s 0 b) = 0 :=
            SW_eq_zero (fun b _ => by
              show C (cnt2 isX a b) r * C (cnt2 isZ a b) s * (0 : Int) = 0; ring)
          rw [z]
          show 3 * (P3 r s 0 * 0) = 4 * (pw 4 n * (T (wt a) r s * 0 * pw 3 0)); ring
        | succ l =>
          have h : pw 4 r * pw 4 s * pw 4 l * SW 4 n (fun b => Ef a r s l b)
              = pw 4 n * (T (wt a) r s * C (nz0 a) l * pw 3 l) := ih a ha.2 r s l
          have h12 : 3 * (4 * (pw 4 r * pw 4 s * pw 4 l * SW 4 n (fun b => Ef a r s l b)))
              = 3 * (4 * (pw 4 n * (T (wt a) r s * C (nz0 a) l * pw 3 l))) := by rw [h]
          show 3 * (pw 4 r * pw 4 s * (pw 4 l * 4) * SW 4 n (fun b => Ef a r s l b))
            = 4 * (pw 4 n * (T (wt a) r s * C (nz0 a) l * (pw 3 l * 3)))
          lin_eq h12
      unfold Nm
      cases hz : Nat.beq α 0 with
      | true =>
        have hw : wt (α :: a) = wt a := (congrArg (fun t => wt a + dn t) hz).trans rfl
        have hk : nz0 (α :: a) = nz0 a + 1 := (congrArg (fun t => nz0 a + bv t) hz).trans rfl
        rw [hw, hk, ind_not_true, ind_true, C_succ_Cp, pw_succ]
        have hc : 4 * (P3 r s l * SW 4 n (fun b => Ef a r s l b))
            + 3 * (P3 r s l * SW 4 n (fun b => EpL a r s l b))
            = 4 * (pw 4 n * (T (wt a) r s * C (nz0 a) l * pw 3 l))
              + 4 * (pw 4 n * (T (wt a) r s * Cp (nz0 a) l * pw 3 l)) := by rw [hG, hL]
        lin_eq hc
      | false =>
        have hw : wt (α :: a) = wt a + 1 := (congrArg (fun t => wt a + dn t) hz).trans rfl
        have hk : nz0 (α :: a) = nz0 a := (congrArg (fun t => nz0 a + bv t) hz).trans rfl
        rw [hw, hk, ind_not_false, ind_false, tpas, pw_succ]
        have hc : 4 * (P3 r s l * SW 4 n (fun b => Ef a r s l b))
            + P3 r s l * SW 4 n (fun b => EpR a r s l b) + P3 r s l * SW 4 n (fun b => EpS a r s l b)
            = 4 * (pw 4 n * (T (wt a) r s * C (nz0 a) l * pw 3 l))
              + 4 * (pw 4 n * (TR (wt a) r s * C (nz0 a) l * pw 3 l))
              + 4 * (pw 4 n * (TS (wt a) r s * C (nz0 a) l * pw 3 l)) := by rw [hG, hR, hS']
        lin_eq hc

/-! ## 4. The moment theorem -/

/-- Support size of a label word with the prescribed counts. -/
theorem cw_cases (r s l : Nat) {n : Nat} {σ : List Nat} (hσ : Word 4 n σ) :
    cw r s l σ = 0 ∨ msize (supp σ) = r + s + l := by
  unfold cw
  cases h1 : Nat.beq (lc 1 σ) r with
  | false => left; rw [ind_false]; ring
  | true =>
    cases h2 : Nat.beq (lc 2 σ) s with
    | false => left; rw [ind_false]; ring
    | true =>
      cases h3 : Nat.beq (lc 3 σ) l with
      | false => left; rw [ind_false]; ring
      | true =>
        right
        rw [msize_supp hσ, nbeq_eq h1, nbeq_eq h2, nbeq_eq h3]

/-- **Moment theorem**. -/
theorem moment {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) (hp : QPure n St 4)
    {a : List Nat} (ha : Word 4 n a) {r s l : Nat} (hh : r + s + l < 4) :
    P3 r s l * SW 4 n (fun b => ind (St b) * Ef a r s l b)
      = card 4 n St * Nm (wt a) (nz0 a) r s l := by
  have hpos : 0 < pw 4 n := pw_pos (by decide) n
  apply zcancel_left hpos
  have eC : pw 4 n * SW 4 n (fun b => ind (St b) * Ef a r s l b)
      = card 4 n St * SW 4 n (fun b => Ef a r s l b) := by
    have e1 : ∀ b, Word 4 n b → ind (St b) * Ef a r s l b
        = SW 4 n (fun σ => cw r s l σ * (ind (St b) * fprod σ a b)) := by
      intro b hb
      rw [expand n a b ha hb r s l, ← SW_mul]
      apply SW_congr; intro σ _; ring
    have e2 : ∀ b, Word 4 n b → Ef a r s l b = SW 4 n (fun σ => cw r s l σ * fprod σ a b) :=
      fun b hb => expand n a b ha hb r s l
    have eL : SW 4 n (fun b => ind (St b) * Ef a r s l b)
        = SW 4 n (fun σ => cw r s l σ * SW 4 n (fun b => ind (St b) * fprod σ a b)) := by
      rw [SW_congr e1, SW_swap]; apply SW_congr; intro σ _; rw [SW_mul]
    have eR : SW 4 n (fun b => Ef a r s l b)
        = SW 4 n (fun σ => cw r s l σ * SW 4 n (fun b => fprod σ a b)) := by
      rw [SW_congr e2, SW_swap]; apply SW_congr; intro σ _; rw [SW_mul]
    rw [eL, eR, ← SW_mul 4 n (pw 4 n), ← SW_mul 4 n (card 4 n St)]
    apply SW_congr
    intro σ hσ
    rcases cw_cases r s l hσ with h0 | hm
    · rw [h0]; ring
    · have hs : msize (supp σ) < 4 := by rw [hm]; exact hh
      have h := oa hS hp (mask_supp hσ) hs (fun b => fprod σ a b) (fprod_dep hσ ha)
      have e3 : pw 4 n * (cw r s l σ * SW 4 n (fun b => ind (St b) * fprod σ a b))
          = cw r s l σ * (pw 4 n * SW 4 n (fun b => ind (St b) * fprod σ a b)) := by ring
      rw [e3, h]; ring
  have hv := vm n a ha r s l
  have e4 : pw 4 n * (P3 r s l * SW 4 n (fun b => ind (St b) * Ef a r s l b))
      = P3 r s l * (pw 4 n * SW 4 n (fun b => ind (St b) * Ef a r s l b)) := by ring
  rw [e4, eC]
  have e5 : P3 r s l * (card 4 n St * SW 4 n (fun b => Ef a r s l b))
      = card 4 n St * (P3 r s l * SW 4 n (fun b => Ef a r s l b)) := by ring
  rw [e5, hv]; ring

end BinaryQECC
