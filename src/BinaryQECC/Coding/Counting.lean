import BinaryQECC.Coding.Krawtchouk

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace BinaryQECC

/-! # Counting words

The size of a code given as a Boolean function on words, the letter distance `dn`, and three elementary
tools: splitting off one word from a sum, sums of nonpositive functions, and conjunction of tests. -/

/-- 0 for true, 1 for false. -/
def dn : Bool → Nat
  | true => 0
  | false => 1

theorem dn_le_one (b : Bool) : dn b ≤ 1 := by cases b <;> decide

/-- Size `|C|` of a code `C`, given as a Boolean function on words. -/
noncomputable def card (q n : Nat) (C : List Nat → Bool) : Int := SW q n (fun x => ind (C x))

/-- Split off the value at one word. -/
theorem SW_split_point {q n : Nat} {z : List Nat} (hz : Word q n z) (g : List Nat → Int) :
    SW q n g = g z + SW q n (fun y => (1 - ind (weq y z)) * g y) := by
  have e : ∀ y, Word q n y → g y = ind (weq y z) * g y + (1 - ind (weq y z)) * g y :=
    fun y _ => by ring
  rw [SW_congr e, SW_add, SW_point hz]

theorem SW_nonpos {q n : Nat} {f : List Nat → Int} (h : ∀ x, Word q n x → f x ≤ 0) : SW q n f ≤ 0 := by
  have h1 := SW_le h
  rw [SW_zero_fun] at h1
  exact h1

theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact nomatch h
  | true => rfl

theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact nomatch h
  | true => exact h

end BinaryQECC
