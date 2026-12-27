import BinaryQECC.Method.GlobalStep

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option synthInstance.maxSize 1024

/-! # Local step (a fixed stabilizer word)

Let the pure stabilizer `S` contain a word `a` of weight `i`.  For the polynomial
`P(x,z,y) = Σ_k c_k C(x,r_k) C(z,s_k) C(y,l_k)` the moment theorem gives `Σ_{b∈S} P = R`.  The
translation `b ↦ b + a` exchanges `x` and `z`, so `2R = Σ_{b∈S} [P(x,z,y) + P(z,x,y)]`.  After removing
`b = 0` and `b = a`, every remaining `b` has `w` even and `z+w+y`, `x+w+y` in the set of remaining
weights.  If the sum in brackets is `≤ 0` for all such `(x,z,y)` and `R - P(i,0,0) - P(0,i,0) > 0`,
this is a contradiction (`lstep_sound`). -/

namespace BinaryQECC

/-! ## 1. Letters -/

def isO (α β : Nat) : Bool := Nat.beq α 0 && Nat.beq β 0

theorem let_swap {α β : Nat} (ha : α < 4) (hb : β < 4) :
    isX α (x4 β α) = isZ α β ∧ isZ α (x4 β α) = isX α β ∧ isY α (x4 β α) = isY α β
      ∧ isW α (x4 β α) = isW α β := by
  rcases lt4_cases ha with e | e | e | e <;> subst e <;>
  rcases lt4_cases hb with e | e | e | e <;> subst e <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem let_part {α β : Nat} (ha : α < 4) (hb : β < 4) :
    bv (isX α β) + bv (isZ α β) + bv (isW α β) = dn (Nat.beq α 0) := by
  rcases lt4_cases ha with e | e | e | e <;> subst e <;>
  rcases lt4_cases hb with e | e | e | e <;> subst e <;> rfl

theorem let_wt {α β : Nat} (ha : α < 4) (hb : β < 4) :
    dn (Nat.beq β 0) = bv (isZ α β) + bv (isW α β) + bv (isY α β) := by
  rcases lt4_cases ha with e | e | e | e <;> subst e <;>
  rcases lt4_cases hb with e | e | e | e <;> subst e <;> rfl

theorem let_y {α β : Nat} (ha : α < 4) (hb : β < 4) :
    bv (isY α β) + bv (isO α β) = bv (Nat.beq α 0) := by
  rcases lt4_cases ha with e | e | e | e <;> subst e <;>
  rcases lt4_cases hb with e | e | e | e <;> subst e <;> rfl

theorem let_ch {α β : Nat} (ha : α < 4) (hb : β < 4) : ch4 α β = sg (bv (isW α β)) := by
  rcases lt4_cases ha with e | e | e | e <;> subst e <;>
  rcases lt4_cases hb with e | e | e | e <;> subst e <;> rfl

theorem let_zero (α : Nat) :
    bv (isX α 0) = dn (Nat.beq α 0) ∧ isZ α 0 = false ∧ isY α 0 = false := by
  unfold isX isZ isY
  cases h : Nat.beq α 0 with
  | true => exact ⟨rfl, rfl, rfl⟩
  | false => rw [nbeq_zero_of_ne h]; exact ⟨rfl, rfl, rfl⟩

theorem let_self (α : Nat) :
    isX α α = false ∧ bv (isZ α α) = dn (Nat.beq α 0) ∧ isY α α = false := by
  unfold isX isZ isY
  rw [nbeq_refl]
  cases Nat.beq α 0 <;> exact ⟨rfl, rfl, rfl⟩

/-! ## 2. Natural-number arithmetic -/

theorem nadd2 (a b d e : Nat) : (a + d) + (b + e) = (a + b) + (d + e) := by
  rw [Nat.add_assoc a d, Nat.add_left_comm d b e, ← Nat.add_assoc a b]

theorem nadd3 (a b c d e f : Nat) : (a + d) + (b + e) + (c + f) = (a + b + c) + (d + e + f) := by
  rw [nadd2 a b d e, nadd2 (a + b) c (d + e) f]

theorem nsub3 {x z w i : Nat} (h : x + z + w = i) : i - x - z = w := by
  subst h
  rw [Nat.add_assoc x z w, nadd_sub_cancel_left (z + w) x, nadd_sub_cancel_left w z]

theorem nle_of_add3 {x z w i : Nat} (h : x + z + w = i) : x + z ≤ i := by
  rw [← h]; exact Nat.le_add_right _ _

theorem ble_true {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

/-! ## 3. Counting in words -/

theorem cnt_part : ∀ {n : Nat} {a b : List Nat}, Word 4 n a → Word 4 n b →
    cnt2 isX a b + cnt2 isZ a b + cnt2 isW a b = wt a
  | 0, [], [], _, _ => rfl
  | 0, [], _ :: _, _, h => h.elim
  | 0, _ :: _, _, h, _ => h.elim
  | _+1, [], _, h, _ => h.elim
  | _+1, _ :: _, [], _, h => h.elim
  | _+1, α :: a, β :: b, ha, hb => by
    show (cnt2 isX a b + bv (isX α β)) + (cnt2 isZ a b + bv (isZ α β)) + (cnt2 isW a b + bv (isW α β))
      = wt a + dn (Nat.beq α 0)
    rw [nadd3, cnt_part ha.2 hb.2, let_part ha.1 hb.1]

theorem cnt_wt : ∀ {n : Nat} {a b : List Nat}, Word 4 n a → Word 4 n b →
    wt b = cnt2 isZ a b + cnt2 isW a b + cnt2 isY a b
  | 0, [], [], _, _ => rfl
  | 0, [], _ :: _, _, h => h.elim
  | 0, _ :: _, _, h, _ => h.elim
  | _+1, [], _, h, _ => h.elim
  | _+1, _ :: _, [], _, h => h.elim
  | _+1, α :: a, β :: b, ha, hb => by
    show wt b + dn (Nat.beq β 0)
      = (cnt2 isZ a b + bv (isZ α β)) + (cnt2 isW a b + bv (isW α β)) + (cnt2 isY a b + bv (isY α β))
    rw [nadd3, ← cnt_wt ha.2 hb.2, ← let_wt ha.1 hb.1]

theorem cnt_y : ∀ {n : Nat} {a b : List Nat}, Word 4 n a → Word 4 n b →
    cnt2 isY a b + cnt2 isO a b = nz0 a
  | 0, [], [], _, _ => rfl
  | 0, [], _ :: _, _, h => h.elim
  | 0, _ :: _, _, h, _ => h.elim
  | _+1, [], _, h, _ => h.elim
  | _+1, _ :: _, [], _, h => h.elim
  | _+1, α :: a, β :: b, ha, hb => by
    show (cnt2 isY a b + bv (isY α β)) + (cnt2 isO a b + bv (isO α β)) = nz0 a + bv (Nat.beq α 0)
    rw [nadd2, cnt_y ha.2 hb.2, let_y ha.1 hb.1]

theorem wt_nz : ∀ {n : Nat} {a : List Nat}, Word 4 n a → wt a + nz0 a = n
  | 0, [], _ => rfl
  | 0, _ :: _, h => h.elim
  | _+1, [], h => h.elim
  | n+1, α :: a, h => by
    show (wt a + dn (Nat.beq α 0)) + (nz0 a + bv (Nat.beq α 0)) = n + 1
    rw [nadd2, wt_nz h.2]
    cases Nat.beq α 0 <;> rfl

theorem cnt_swap : ∀ {n : Nat} {a b : List Nat}, Word 4 n a → Word 4 n b →
    cnt2 isX a (wop x4 b a) = cnt2 isZ a b ∧ cnt2 isZ a (wop x4 b a) = cnt2 isX a b
      ∧ cnt2 isY a (wop x4 b a) = cnt2 isY a b ∧ cnt2 isW a (wop x4 b a) = cnt2 isW a b
  | 0, [], [], _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | 0, [], _ :: _, _, h => h.elim
  | 0, _ :: _, _, h, _ => h.elim
  | _+1, [], _, h, _ => h.elim
  | _+1, _ :: _, [], _, h => h.elim
  | _+1, α :: a, β :: b, ha, hb => by
    have ih := cnt_swap ha.2 hb.2
    have hl := let_swap ha.1 hb.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show cnt2 isX a (wop x4 b a) + bv (isX α (x4 β α)) = cnt2 isZ a b + bv (isZ α β)
      rw [ih.1, hl.1]
    · show cnt2 isZ a (wop x4 b a) + bv (isZ α (x4 β α)) = cnt2 isX a b + bv (isX α β)
      rw [ih.2.1, hl.2.1]
    · show cnt2 isY a (wop x4 b a) + bv (isY α (x4 β α)) = cnt2 isY a b + bv (isY α β)
      rw [ih.2.2.1, hl.2.2.1]
    · show cnt2 isW a (wop x4 b a) + bv (isW α (x4 β α)) = cnt2 isW a b + bv (isW α β)
      rw [ih.2.2.2, hl.2.2.2]

theorem chw_w : ∀ {n : Nat} {a b : List Nat}, Word 4 n a → Word 4 n b →
    chw ch4 a b = sg (cnt2 isW a b)
  | 0, [], [], _, _ => rfl
  | 0, [], _ :: _, _, h => h.elim
  | 0, _ :: _, _, h, _ => h.elim
  | _+1, [], _, h, _ => h.elim
  | _+1, _ :: _, [], _, h => h.elim
  | _+1, α :: a, β :: b, ha, hb => by
    show ch4 α β * chw ch4 a b = sg (cnt2 isW a b + bv (isW α β))
    rw [chw_w ha.2 hb.2, let_ch ha.1 hb.1, sg_add]; ring

theorem cnt_zeros : ∀ {n : Nat} {a : List Nat}, Word 4 n a →
    cnt2 isX a (zeros n) = wt a ∧ cnt2 isZ a (zeros n) = 0 ∧ cnt2 isY a (zeros n) = 0
  | 0, [], _ => ⟨rfl, rfl, rfl⟩
  | 0, _ :: _, h => h.elim
  | _+1, [], h => h.elim
  | _+1, α :: a, h => by
    have ih := cnt_zeros h.2
    have hl := let_zero α
    refine ⟨?_, ?_, ?_⟩
    · show cnt2 isX a (zeros _) + bv (isX α 0) = wt a + dn (Nat.beq α 0)
      rw [ih.1, hl.1]
    · show cnt2 isZ a (zeros _) + bv (isZ α 0) = 0
      rw [ih.2.1, hl.2.1]; rfl
    · show cnt2 isY a (zeros _) + bv (isY α 0) = 0
      rw [ih.2.2, hl.2.2]; rfl

theorem cnt_self : ∀ {n : Nat} {a : List Nat}, Word 4 n a →
    cnt2 isX a a = 0 ∧ cnt2 isZ a a = wt a ∧ cnt2 isY a a = 0
  | 0, [], _ => ⟨rfl, rfl, rfl⟩
  | 0, _ :: _, h => h.elim
  | _+1, [], h => h.elim
  | _+1, α :: a, h => by
    have ih := cnt_self h.2
    have hl := let_self α
    refine ⟨?_, ?_, ?_⟩
    · show cnt2 isX a a + bv (isX α α) = 0
      rw [ih.1, hl.1]; rfl
    · show cnt2 isZ a a + bv (isZ α α) = wt a + dn (Nat.beq α 0)
      rw [ih.2.1, hl.2.1]
    · show cnt2 isY a a + bv (isY α α) = 0
      rw [ih.2.2, hl.2.2]; rfl

/-- `b + a = 0 ⇔ b = a` -/
theorem weq_wop_zeros : ∀ {n : Nat} {a b : List Nat}, Word 4 n a → Word 4 n b →
    weq (wop x4 b a) (zeros n) = weq b a
  | 0, [], [], _, _ => rfl
  | 0, [], _ :: _, _, h => h.elim
  | 0, _ :: _, _, h, _ => h.elim
  | _+1, [], _, h, _ => h.elim
  | _+1, _ :: _, [], _, h => h.elim
  | _+1, α :: a, β :: b, ha, hb => by
    show (Nat.beq (x4 β α) 0 && weq (wop x4 b a) (zeros _)) = (Nat.beq β α && weq b a)
    rw [x4_beq hb.1 ha.1, weq_wop_zeros ha.2 hb.2]

/-! ## 4. Parity test -/

def ev : Nat → Bool
  | 0 => true
  | 1 => false
  | n+2 => ev n

theorem ev_of_sg : ∀ w : Nat, (sg w = 1 → ev w = true) ∧ (sg (w+1) = 1 → ev (w+1) = true)
  | 0 => ⟨fun _ => rfl, fun h => by
      have h2 : Int.negSucc 0 = Int.ofNat 1 := h
      exact Int.noConfusion h2⟩
  | w+1 => ⟨(ev_of_sg w).2, fun h => by
      rw [sg_two] at h
      exact (ev_of_sg w).1 h⟩

/-! ## 5. Remaining weights -/

/-- `k` remains: `1 ≤ k ≤ n` and `k` has not been removed. -/
def Jb (n : Nat) (rem : List Nat) (k : Nat) : Bool :=
  Nat.ble 1 k && Nat.ble k n && !(memN k rem)

theorem jb_of_mem {n : Nat} {St : List Nat → Bool} {rem : List Nat}
    (hrem : ∀ k, memN k rem = true → wd 4 n St k = 0)
    {b : List Nat} (hb : Word 4 n b) (hbS : St b = true) (hb0 : weq b (zeros n) = false) :
    Jb n rem (wt b) = true := by
  have h1 : 1 ≤ wt b := by
    rw [weq_zeros hb] at hb0
    exact Nat.pos_of_ne_zero (nbeq_ne hb0)
  have h2 : wt b ≤ n := wt_le hb
  have h3 : memN (wt b) rem = false := by
    cases hm : memN (wt b) rem with
    | false => rfl
    | true =>
      have e0 := hrem (wt b) hm
      have h4 : ind (St b) * ind (Nat.beq (wt b) (wt b)) ≤ wd 4 n St (wt b) :=
        SW_term_le (fun x _ => zmul_nonneg (ind_nonneg _) (ind_nonneg _)) hb
      rw [e0, hbS, nbeq_refl] at h4
      exact absurd h4 (by decide)
  show (Nat.ble 1 (wt b) && Nat.ble (wt b) n && !(memN (wt b) rem)) = true
  rw [ble_true h1, ble_true h2, h3]; rfl

/-! ## 6. The polynomial and its constant -/

abbrev Tr := Nat × Nat × Nat

/-- Triples `(r,s,l)` with `r+s+l ≤ 3` and `s ≤ r`, in lexicographic order. -/
def allT : List Tr :=
  [(0,0,0), (0,0,1), (0,0,2), (0,0,3), (1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1),
   (2,0,0), (2,0,1), (2,1,0), (3,0,0)]

/-- The triples in use: `r+s ≤ i` and `l ≤ n-i`. -/
def trip (n i : Nat) : List Tr :=
  allT.filter (fun t => Nat.ble (t.1 + t.2.1) i && Nat.ble t.2.2 (n - i))

def tOK : List Tr → Bool
  | [] => true
  | (r, s, l) :: ts => Nat.blt (r + s + l) 4 && tOK ts

/-- `P(x,z,y)` -/
def Pc : List Int → List Tr → Nat → Nat → Nat → Int
  | [], _, _, _, _ => 0
  | _ :: _, [], _, _, _ => 0
  | c :: cs, (r, s, l) :: ts, x, z, y => c * (cb x r * cb z s * cb y l) + Pc cs ts x z y

/-- `M / 4^h` (`h ≤ 3`) -/
noncomputable def scl (h : Nat) : Int := pw 4 (3 - h) * 8

/-- `R = Σ c_k (M/4^h) C(i,r+s) C(r+s,r) C(k,l) 3^l` -/
noncomputable def Rc : List Int → List Tr → Nat → Nat → Int
  | [], _, _, _ => 0
  | _ :: _, [], _, _ => 0
  | c :: cs, (r, s, l) :: ts, i, k =>
      c * (scl (r + s + l) * (cb i (r + s) * cb (r + s) r * cb k l * pw 3 l)) + Rc cs ts i k

theorem scl_ok {h : Nat} (hh : h < 4) : pw 4 h * scl h = 512 := by
  unfold scl
  have e : h + (3 - h) = 3 := nadd_sub_of_le (Nat.le_of_lt_succ hh)
  rw [← zmul_assoc, ← pw_add, e]; rfl

theorem P3_pw (r s l : Nat) : P3 r s l = pw 4 (r + s + l) := by
  unfold P3; rw [pw_add, pw_add]

/-- The sum of the polynomial over `S` equals the constant. -/
theorem sumP {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) (hc : card 4 n St = 512)
    (hp : QPure n St 4) {a : List Nat} (ha : Word 4 n a) :
    ∀ (c : List Int) (tr : List Tr), tOK tr = true →
      SW 4 n (fun b => ind (St b) * Pc c tr (cnt2 isX a b) (cnt2 isZ a b) (cnt2 isY a b))
        = Rc c tr (wt a) (nz0 a)
  | [], _, _ => SW_eq_zero (fun _ _ => by show _ * (0 : Int) = 0; ring)
  | _ :: _, [], _ => SW_eq_zero (fun _ _ => by show _ * (0 : Int) = 0; ring)
  | c :: cs, (r, s, l) :: ts, ht => by
    have hh : r + s + l < 4 := Nat.le_of_ble_eq_true (band_left ht)
    have ih := sumP hS hc hp ha cs ts (band_right ht)
    have e1 : ∀ b, Word 4 n b →
        ind (St b) * Pc (c :: cs) ((r, s, l) :: ts) (cnt2 isX a b) (cnt2 isZ a b) (cnt2 isY a b)
          = c * (ind (St b) * Ef a r s l b)
            + ind (St b) * Pc cs ts (cnt2 isX a b) (cnt2 isZ a b) (cnt2 isY a b) := by
      intro b _
      show ind (St b) * (c * (cb (cnt2 isX a b) r * cb (cnt2 isZ a b) s * cb (cnt2 isY a b) l)
          + Pc cs ts (cnt2 isX a b) (cnt2 isZ a b) (cnt2 isY a b)) = _
      rw [cb_ok, cb_ok, cb_ok]
      unfold Ef; ring
    rw [SW_congr e1, SW_add, SW_mul, ih]
    have hm := moment hS hp ha hh
    rw [P3_pw, hc] at hm
    have e2 : SW 4 n (fun b => ind (St b) * Ef a r s l b) = scl (r + s + l) * Nm (wt a) (nz0 a) r s l := by
      apply zcancel_left (pw_pos (a := 4) (by decide) (r + s + l))
      rw [hm, ← zmul_assoc, scl_ok hh]
    rw [e2]
    show _ = c * (scl (r + s + l) * (cb (wt a) (r + s) * cb (r + s) r * cb (nz0 a) l * pw 3 l))
      + Rc cs ts (wt a) (nz0 a)
    rw [cb_ok, cb_ok, cb_ok]
    rfl

/-! ## 7. The test -/

def qok (n i : Nat) (rem : List Nat) (c : List Int) (tr : List Tr) (x z y : Nat) : Bool :=
  !(Jb n rem (z + (i - x - z) + y) && Jb n rem (x + (i - x - z) + y))
    || znp (Pc c tr x z y + Pc c tr z x y)

def lloop (n i : Nat) (rem : List Nat) (c : List Int) (tr : List Tr) : Bool :=
  ballN (i + 1) (fun x => ballN (i + 1) (fun z =>
    !(Nat.ble (x + z) i) || !(ev (i - x - z)) || ballN (n - i + 1) (fun y => qok n i rem c tr x z y)))

/-- Local test. -/
noncomputable def lchk (n i : Nat) (rem : List Nat) (c : List Int) : Bool :=
  Nat.ble 1 i && Nat.ble i n && tOK (trip n i)
    && zps (Rc c (trip n i) i (n - i) - Pc c (trip n i) i 0 0 - Pc c (trip n i) 0 i 0)
    && lloop n i rem c (trip n i)

theorem lloop_spec {n i : Nat} {rem : List Nat} {c : List Int} {tr : List Tr}
    (h : lloop n i rem c tr = true) {x z w y : Nat} (hs : x + z + w = i) (hy : y ≤ n - i)
    (hw : ev w = true) (h1 : Jb n rem (z + w + y) = true) (h2 : Jb n rem (x + w + y) = true) :
    Pc c tr x z y + Pc c tr z x y ≤ 0 := by
  have hxz : x + z ≤ i := nle_of_add3 hs
  have hx : x < i + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right x z) hxz)
  have hz : z < i + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left z x) hxz)
  have h3 := ballN_spec (i + 1) _ (ballN_spec (i + 1) _ h x hx) z hz
  rw [ble_true hxz, nsub3 hs, hw] at h3
  have h4 : ballN (n - i + 1) (fun y => qok n i rem c tr x z y) = true := h3
  have h5 := ballN_spec (n - i + 1) _ h4 y (Nat.lt_succ_of_le hy)
  unfold qok at h5
  rw [nsub3 hs, h1, h2] at h5
  exact znp_spec h5

/-- **Soundness of the local step**: if the test succeeds, `S` has no word of weight `i`. -/
theorem lstep_sound {n : Nat} {St : List Nat → Bool} (hS : IsStab n St) (hc : card 4 n St = 512)
    (hp : QPure n St 4) {rem : List Nat} (hrem : ∀ k, memN k rem = true → wd 4 n St k = 0)
    {i : Nat} {c : List Int} (h : lchk n i rem c = true)
    {a : List Nat} (ha : Word 4 n a) (haS : St a = true) (hai : wt a = i) : False := by
  have hA := band_left h
  have hB := band_left hA
  have hC := band_left hB
  have hD := band_left hC
  have hi1 : 1 ≤ i := Nat.le_of_ble_eq_true hD
  have htr : tOK (trip n i) = true := band_right hB
  have hgap := zps_spec (band_right hA)
  have hloop : lloop n i rem c (trip n i) = true := band_right h
  have hnz : nz0 a = n - i := by
    have e := wt_nz ha
    rw [← e, hai, nadd_sub_cancel_left]
  generalize trip n i = tr at htr hgap hloop
  -- counts for the fixed word
  let X := fun b => cnt2 isX a b
  let Z := fun b => cnt2 isZ a b
  let Y := fun b => cnt2 isY a b
  have hsum := sumP hS hc hp ha c tr htr
  rw [hai, hnz] at hsum
  -- translation by `a`
  have hsh : SW 4 n (fun b => ind (St b) * Pc c tr (cnt2 isZ a b) (cnt2 isX a b) (cnt2 isY a b))
      = Rc c tr i (n - i) := by
    rw [← hsum, ← SW_shift gf4_grp ha (fun b => ind (St b) * Pc c tr (cnt2 isX a b) (cnt2 isZ a b) (cnt2 isY a b))]
    apply SW_congr
    intro b hb
    have hsw := cnt_swap ha hb
    show _ = ind (St (wop x4 b a)) * Pc c tr (cnt2 isX a (wop x4 b a)) (cnt2 isZ a (wop x4 b a))
      (cnt2 isY a (wop x4 b a))
    rw [mem_shift gf4_grp hS.add hb ha haS, hsw.1, hsw.2.1, hsw.2.2.1]
  -- sum of the two forms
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
  -- split off the two words `0` and `a`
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
  -- the remaining terms are nonpositive
  have hrest : SW 4 n (fun y => (1 - ind (weq y a)) * ((1 - ind (weq y (zeros n))) * (ind (St y) * Q y))) ≤ 0 := by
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
          have hj1 : Jb n rem (cnt2 isZ a b + cnt2 isW a b + cnt2 isY a b) = true := by
            rw [← cnt_wt ha hb]; exact jb_of_mem hrem hb hbS hb0
          have hj2 : Jb n rem (cnt2 isX a b + cnt2 isW a b + cnt2 isY a b) = true := by
            have hsw := cnt_swap ha hb
            have hw2 : Word 4 n (wop x4 b a) := word_wop gf4_grp.ad_lt hb ha
            have hS2 : St (wop x4 b a) = true := by rw [mem_shift gf4_grp hS.add hb ha haS]; exact hbS
            have h02 : weq (wop x4 b a) (zeros n) = false := by rw [weq_wop_zeros ha hb]; exact hba
            have e := cnt_wt ha hw2
            rw [hsw.2.1, hsw.2.2.2, hsw.2.2.1] at e
            rw [← e]; exact jb_of_mem hrem hw2 hS2 h02
          have hq := lloop_spec hloop hpart hy hw hj1 hj2
          show (1 - 0) * ((1 - 0) * (1 * (Pc c tr (cnt2 isX a b) (cnt2 isZ a b) (cnt2 isY a b)
            + Pc c tr (cnt2 isZ a b) (cnt2 isX a b) (cnt2 isY a b)))) ≤ 0
          zlin hq
  have : 2 * Rc c tr i (n - i) ≤ 2 * (Pc c tr i 0 0 + Pc c tr 0 i 0) := by
    rw [← h2R]; zlin hrest
  have h3 : 0 < Rc c tr i (n - i) - Pc c tr i 0 0 - Pc c tr 0 i 0 := hgap
  have h4 : 2 * (Rc c tr i (n - i) - Pc c tr i 0 0 - Pc c tr 0 i 0) ≤ 0 := by zlin this
  have h5 : 0 < 2 * (Rc c tr i (n - i) - Pc c tr i 0 0 - Pc c tr 0 i 0) := zmul_pos (by decide) h3
  exact zlt_irrefl 0 (zlt_of_lt_of_le h5 h4)

end BinaryQECC
