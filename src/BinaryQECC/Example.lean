import BinaryQECC.Definitions

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # The definitions on a textbook code

The `[[4,2,2]]` code with stabilizer `{IIII, XXXX, ZZZZ, YYYY}` satisfies the two definitions used in the
main theorems, with distance exactly 2.  This shows that the hypotheses are satisfiable and that the
distance condition separates the expected values on a small case. -/

namespace BinaryQECC

/-- Equality test for one-qubit Pauli letters. -/
def samePauli (p q : Pauli) : Bool := (!bx p.1 q.1) && (!bx p.2 q.2)

/-- All letters of the list are equal to `p`. -/
def allSame (p : Pauli) : List Pauli → Bool
  | [] => true
  | q :: u => samePauli p q && allSame p u

/-- The stabilizer `{IIII, XXXX, ZZZZ, YYYY}` modulo phase: four equal letters. -/
def fourTwoTwo : List Pauli → Bool
  | [] => false
  | p :: u => Nat.beq u.length 3 && allSame p u

theorem and_split : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => nomatch h
  | false, _, h => nomatch h

theorem samePauli_eq {p q : Pauli} (h : samePauli p q = true) : q = p := by
  cases p with
  | mk a b => cases q with
    | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;>
        first
          | rfl
          | exact Bool.noConfusion h

theorem allSame_eq {p : Pauli} : ∀ {u : List Pauli}, allSame p u = true → u = List.replicate u.length p
  | [], _ => rfl
  | q :: u, h => by
    have h' := and_split h
    have e := samePauli_eq h'.1
    subst e
    exact congrArg (List.cons q) (allSame_eq h'.2)

theorem fourTwoTwo_eq {c : List Pauli} (h : fourTwoTwo c = true) : ∃ p, c = [p, p, p, p] := by
  cases c with
  | nil => exact Bool.noConfusion h
  | cons p u =>
    have h' := and_split h
    have e := allSame_eq h'.2
    rw [Nat.eq_of_beq_eq_true h'.1] at e
    exact ⟨p, congrArg (List.cons p) e⟩

theorem fourTwoTwo_mem (p : Pauli) : fourTwoTwo [p, p, p, p] = true := by
  cases p with
  | mk a b => cases a <;> cases b <;> rfl

/-- The `[[4,2]]` stabilizer code `{IIII, XXXX, ZZZZ, YYYY}`. -/
theorem fourTwoTwo_code : IsStabilizerCode 4 2 fourTwoTwo where
  len := by
    intro c h
    obtain ⟨p, rfl⟩ := fourTwoTwo_eq h
    rfl
  zero := rfl
  add := by
    intro c c' h h'
    obtain ⟨p, rfl⟩ := fourTwoTwo_eq h
    obtain ⟨q, rfl⟩ := fourTwoTwo_eq h'
    exact fourTwoTwo_mem (bx p.1 q.1, bx p.2 q.2)
  iso := by
    intro c c' h h'
    obtain ⟨p, rfl⟩ := fourTwoTwo_eq h
    obtain ⟨q, rfl⟩ := fourTwoTwo_eq h'
    cases p with
    | mk a b => cases q with
      | mk c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl
  card := by decide +kernel
  dim_le := by decide

/-- An error of weight one anticommutes with `XXXX` or with `ZZZZ`. -/
theorem weight_one_detected : ∀ a b c d e f g h : Bool, pwt [(a, b), (c, d), (e, f), (g, h)] = 1 →
    psym [(true, false), (true, false), (true, false), (true, false)] [(a, b), (c, d), (e, f), (g, h)] = false →
    psym [(false, true), (false, true), (false, true), (false, true)] [(a, b), (c, d), (e, f), (g, h)] = false →
    False := by
  intro a b c d e f g h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    first
      | exact fun h _ _ => absurd h (by decide)
      | exact fun _ h _ => absurd h (by decide)
      | exact fun _ _ h => absurd h (by decide)

theorem four_letters {e : List Pauli} (h : e.length = 4) : ∃ a b c d, e = [a, b, c, d] := by
  cases e with
  | nil => exact Nat.noConfusion h
  | cons a e => cases e with
    | nil => exact Nat.noConfusion (Nat.succ.inj h)
    | cons b e => cases e with
      | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
      | cons c e => cases e with
        | nil => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))
        | cons d e => cases e with
          | nil => exact ⟨a, b, c, d, rfl⟩
          | cons x e => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))

/-- The code `{IIII, XXXX, ZZZZ, YYYY}` has distance at least 2. -/
theorem fourTwoTwo_distance : DistanceAtLeast 4 fourTwoTwo 2 := by
  intro e he h1 h2
  refine Or.inr (fun hp => ?_)
  obtain ⟨a, b, c, d, rfl⟩ := four_letters he
  exact weight_one_detected a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 (Nat.le_antisymm (Nat.le_of_lt_succ h2) h1)
    (hp.2 _ rfl (fourTwoTwo_mem (true, false))) (hp.2 _ rfl (fourTwoTwo_mem (false, true)))

/-- Its distance is not 3: `XXII` commutes with the stabilizer and lies outside it. -/
theorem fourTwoTwo_not_three : ¬ DistanceAtLeast 4 fourTwoTwo 3 := by
  intro h
  cases h [(true, false), (true, false), (false, false), (false, false)] rfl (by decide) (by decide) with
  | inl h => exact nomatch h
  | inr h =>
    apply h
    refine ⟨rfl, ?_⟩
    intro c _ hc
    obtain ⟨p, rfl⟩ := fourTwoTwo_eq hc
    cases p with
    | mk a b => cases a <;> cases b <;> rfl

end BinaryQECC
