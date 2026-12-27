import BinaryQECC.Method.Characters

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # From qubit stabilizer codes to additive codes over GF(4)

The letter `(x, z)` is encoded as `x + 2z` (`X = 1`, `Z = 2`, `Y = 3`), and `enc` applies this in every
position.  Then `psym u v` is true iff the number of anticommuting positions (`isW`) is odd iff
`χ(enc u, enc v) = -1`.  A stabilizer code becomes a stabilizer `StOf C` over GF(4) with the same size,
weights and distance (`stof_stab`, `stof_card`, `stof_dist`). -/

namespace BinaryQECC

/-! ## 1. Encoding of Pauli letters -/

def enc1 (p : Pauli) : Nat := bv p.1 + 2 * bv p.2

def enc : List Pauli → List Nat
  | [] => []
  | p :: u => enc1 p :: enc u

def dec1 (a : Nat) : Pauli := (Nat.beq a 1 || Nat.beq a 3, Nat.beq a 2 || Nat.beq a 3)

def dec : List Nat → List Pauli
  | [] => []
  | a :: x => dec1 a :: dec x

theorem enc1_lt (p : Pauli) : enc1 p < 4 := by
  cases p with
  | mk a b => cases a <;> cases b <;> decide

theorem dec1_enc1 (p : Pauli) : dec1 (enc1 p) = p := by
  cases p with
  | mk a b => cases a <;> cases b <;> rfl

theorem enc1_dec1 {a : Nat} (h : a < 4) : enc1 (dec1 a) = a := by
  rcases lt4_cases h with e | e | e | e <;> subst e <;> rfl

theorem word_enc : ∀ (u : List Pauli), Word 4 u.length (enc u)
  | [] => True.intro
  | p :: u => ⟨enc1_lt p, word_enc u⟩

theorem word_enc' {n : Nat} {u : List Pauli} (h : u.length = n) : Word 4 n (enc u) := by
  rw [← h]; exact word_enc u

theorem dec_enc : ∀ (u : List Pauli), dec (enc u) = u
  | [] => rfl
  | p :: u => by
    show dec1 (enc1 p) :: dec (enc u) = p :: u
    rw [dec1_enc1, dec_enc u]

theorem enc_dec : ∀ {n : Nat} {x : List Nat}, Word 4 n x → enc (dec x) = x
  | 0, [], _ => rfl
  | 0, _ :: _, h => h.elim
  | _+1, [], h => h.elim
  | _+1, a :: x, h => by
    show enc1 (dec1 a) :: enc (dec x) = a :: x
    rw [enc1_dec1 h.1, enc_dec h.2]

theorem dec_len : ∀ {n : Nat} {x : List Nat}, Word 4 n x → (dec x).length = n
  | 0, [], _ => rfl
  | 0, _ :: _, h => h.elim
  | _+1, [], h => h.elim
  | _+1, _ :: _, h => congrArg Nat.succ (dec_len h.2)

theorem enc_pzero : ∀ n : Nat, enc (pzero n) = zeros n
  | 0 => rfl
  | n+1 => by
    show enc1 (false, false) :: enc (pzero n) = 0 :: zeros n
    rw [enc_pzero n]; rfl

theorem dec_zeros (n : Nat) : dec (zeros n) = pzero n := by
  rw [← enc_pzero n, dec_enc]

theorem enc1_add (p q : Pauli) : enc1 (bx p.1 q.1, bx p.2 q.2) = x4 (enc1 p) (enc1 q) := by
  cases p with
  | mk a b => cases q with
    | mk c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem enc_add : ∀ (u v : List Pauli), enc (padd u v) = wop x4 (enc u) (enc v)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: u, q :: v => by
    show enc1 (bx p.1 q.1, bx p.2 q.2) :: enc (padd u v) = x4 (enc1 p) (enc1 q) :: wop x4 (enc u) (enc v)
    rw [enc1_add, enc_add u v]

theorem isW_enc1 (p q : Pauli) : isW (enc1 p) (enc1 q) = bx (p.1 && q.2) (p.2 && q.1) := by
  cases p with
  | mk a b => cases q with
    | mk c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem ev_succ : ∀ m : Nat, ev (m + 1) = !(ev m)
  | 0 => rfl
  | 1 => rfl
  | m+2 => ev_succ m

/-- The symplectic form is the parity of the number of anticommuting positions. -/
theorem psym_enc : ∀ (u v : List Pauli), psym u v = !(ev (cnt2 isW (enc u) (enc v)))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: u, q :: v => by
    show bx (bx (p.1 && q.2) (p.2 && q.1)) (psym u v)
      = !(ev (cnt2 isW (enc u) (enc v) + bv (isW (enc1 p) (enc1 q))))
    rw [isW_enc1 p q, psym_enc u v]
    cases bx (p.1 && q.2) (p.2 && q.1) with
    | false => rfl
    | true =>
      show (!(!(ev (cnt2 isW (enc u) (enc v))))) = !(ev (cnt2 isW (enc u) (enc v) + 1))
      rw [ev_succ]

theorem pwt1 (p : Pauli) : (bif p.1 || p.2 then 1 else 0) = dn (Nat.beq (enc1 p) 0) := by
  cases p with
  | mk a b => cases a <;> cases b <;> rfl

theorem pwt_enc : ∀ (u : List Pauli), pwt u = wt (enc u)
  | [] => rfl
  | p :: u => by
    show pwt u + (bif p.1 || p.2 then 1 else 0) = wt (enc u) + dn (Nat.beq (enc1 p) 0)
    rw [pwt_enc u, pwt1]

theorem S4_eq (f : Nat → Int) : S 4 f = f 0 + f 1 + f 2 + f 3 := by
  show 0 + f 0 + f 1 + f 2 + f 3 = f 0 + f 1 + f 2 + f 3
  ring

/-- The number of vectors in a set as a sum over GF(4) words. -/
theorem pcount_SW : ∀ (n : Nat) (C : List Pauli → Bool), (pcount n C : Int) = SW 4 n (fun w => ind (C (dec w)))
  | 0, C => by
    show ((bif C [] then 1 else 0 : Nat) : Int) = ind (C [])
    cases C [] <;> rfl
  | n+1, C => by
    rw [SW_succ, S4_eq]
    show ((pcount n (fun v => C ((false, false) :: v)) + pcount n (fun v => C ((true, false) :: v))
      + pcount n (fun v => C ((false, true) :: v)) + pcount n (fun v => C ((true, true) :: v)) : Nat) : Int) = _
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_add, pcount_SW n (fun v => C ((false, false) :: v)),
      pcount_SW n (fun v => C ((true, false) :: v)), pcount_SW n (fun v => C ((false, true) :: v)),
      pcount_SW n (fun v => C ((true, true) :: v))]
    rfl

/-! ## 2. From stabilizer codes over F₂ to additive codes over GF(4) -/

/-- A set of Pauli vectors as a set of GF(4) words. -/
def StOf (C : List Pauli → Bool) (w : List Nat) : Bool := C (dec w)

section Up
variable {n k : Nat} {C : List Pauli → Bool}

theorem dec_wop {x y : List Nat} (hx : Word 4 n x) (hy : Word 4 n y) :
    dec (wop x4 x y) = padd (dec x) (dec y) := by
  rw [← enc_dec hx, ← enc_dec hy, ← enc_add, dec_enc, dec_enc, dec_enc]

theorem ev_of_psym {s t : List Nat} (hs : Word 4 n s) (ht : Word 4 n t) (h : psym (dec s) (dec t) = false) :
    ev (cnt2 isW s t) = true := by
  rw [psym_enc, enc_dec hs, enc_dec ht] at h
  cases e : ev (cnt2 isW s t) with
  | true => rfl
  | false => rw [e] at h; exact nomatch h

theorem stof_stab (hC : IsStabilizerCode n k C) : IsStab n (StOf C) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show C (dec (zeros n)) = true
    rw [dec_zeros]; exact hC.zero
  · intro x y hx hy h1 h2
    show C (dec (wop x4 x y)) = true
    rw [dec_wop hx hy]; exact hC.add _ _ h1 h2
  · intro x y hx hy h1 h2
    show C (dec (wop x4 x y)) = true
    rw [dec_wop hx hy]; exact hC.add _ _ h1 h2
  · intro s t hs ht h1 h2
    exact chw_one hs ht (ev_of_psym hs ht (hC.iso _ _ h1 h2))

theorem stof_card (C : List Pauli → Bool) : card 4 n (StOf C) = (pcount n C : Int) :=
  (pcount_SW n C).symm

theorem stof_dist (hC : IsStabilizerCode n k C) {d : Nat} (hd : DistanceAtLeast n C d) : QDist n (StOf C) d := by
  intro e he hN hlt
  cases h0 : Nat.beq (wt e) 0 with
  | true =>
    have h1 : weq e (zeros n) = true := by rw [weq_zeros he]; exact h0
    rw [weq_eq h1]
    exact (stof_stab hC).add.zero_mem
  | false =>
    have hpos : 1 ≤ pwt (dec e) := by
      rw [pwt_enc, enc_dec he]; exact Nat.pos_of_ne_zero (nbeq_ne h0)
    have hlt' : pwt (dec e) < d := by rw [pwt_enc, enc_dec he]; exact hlt
    cases hd (dec e) (dec_len he) hpos hlt' with
    | inl h => exact h
    | inr h =>
      apply False.elim
      apply h
      refine ⟨dec_len he, ?_⟩
      intro c hc hcC
      have hs := word_enc' hc
      have hsS : StOf C (enc c) = true := by show C (dec (enc c)) = true; rw [dec_enc]; exact hcC
      have h1 := (norm_spec (stof_stab hC) he).1 hN (enc c) hs hsS
      rw [chw_w hs he] at h1
      have h2 := (ev_of_sg _).1 h1
      rw [psym_enc, enc_dec he, h2]; rfl

end Up

end BinaryQECC
