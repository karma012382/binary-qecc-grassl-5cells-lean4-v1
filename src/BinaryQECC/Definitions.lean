set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # Qubit stabilizer codes and their distance: the definitions used in the main theorems

An `n`-qubit Pauli operator modulo phase is a vector of `(F₂²)^n`, written as a list of pairs `(x, z)`
(`X = (1,0)`, `Z = (0,1)`, `Y = (1,1)`).  A stabilizer code `[[n, k]]` is given by its stabilizer group
modulo phase, an isotropic subspace with `2^(n-k)` elements.  The distance is the Knill–Laflamme
distance: errors that lie in the stabilizer are harmless, so degenerate codes are included.

This file imports nothing beyond Lean's core library; the statements in `BinaryQECC/Main.lean` use only
the definitions below. -/

namespace BinaryQECC

/-- Exclusive or by cases on the first argument (it reduces when the second one is a variable). -/
def bx : Bool → Bool → Bool
  | true, b => !b
  | false, b => b

/-- One-qubit Pauli operator modulo phase, `(x, z) ∈ F₂²`. -/
abbrev Pauli := Bool × Bool

/-- The identity `Iⁿ`. -/
def pzero : Nat → List Pauli
  | 0 => []
  | n+1 => (false, false) :: pzero n

/-- Product of Pauli operators modulo phase: letterwise exclusive or. -/
def padd : List Pauli → List Pauli → List Pauli
  | [], _ => []
  | _ :: _, [] => []
  | p :: u, q :: v => (bx p.1 q.1, bx p.2 q.2) :: padd u v

/-- Symplectic form `⟨u, v⟩ = Σ_i (x_i z'_i + z_i x'_i) mod 2`: `true` iff `u` and `v` anticommute. -/
def psym : List Pauli → List Pauli → Bool
  | [], _ => false
  | _ :: _, [] => false
  | p :: u, q :: v => bx (bx (p.1 && q.2) (p.2 && q.1)) (psym u v)

/-- Weight: the number of positions that are not the identity. -/
def pwt : List Pauli → Nat
  | [] => 0
  | p :: u => pwt u + (bif p.1 || p.2 then 1 else 0)

/-- Number of vectors of length `n` that satisfy the Boolean function `C`. -/
def pcount : Nat → (List Pauli → Bool) → Nat
  | 0, C => bif C [] then 1 else 0
  | n+1, C => pcount n (fun v => C ((false, false) :: v)) + pcount n (fun v => C ((true, false) :: v))
      + pcount n (fun v => C ((false, true) :: v)) + pcount n (fun v => C ((true, true) :: v))

/-- `e ∈ C^⊥`: `e` has length `n` and commutes with every element of `C`. -/
def InPerp (n : Nat) (C : List Pauli → Bool) (e : List Pauli) : Prop :=
  e.length = n ∧ ∀ c, c.length = n → C c = true → psym c e = false

/-- `[[n, k]]` stabilizer code over qubits, given by its stabilizer modulo phase: an isotropic subspace
`C ⊆ C^⊥` of `(F₂²)^n` with `|C| = 2^(n-k)`, `k ≤ n`. -/
structure IsStabilizerCode (n k : Nat) (C : List Pauli → Bool) : Prop where
  len : ∀ c, C c = true → c.length = n
  zero : C (pzero n) = true
  add : ∀ c c', C c = true → C c' = true → C (padd c c') = true
  iso : ∀ c c', C c = true → C c' = true → psym c c' = false
  card : pcount n C = 2 ^ (n - k)
  dim_le : k ≤ n

/-- A stabilizer code has `k ≤ n`. -/
theorem no_oversized {n k : Nat} {C : List Pauli → Bool} (h : n < k) : ¬ IsStabilizerCode n k C :=
  fun code => Nat.not_lt_of_le code.dim_le h

/-- Distance at least `d`, degenerate codes allowed (Knill–Laflamme condition): every error of weight
`1, …, d-1` lies in `C` or outside `C^⊥`. -/
def DistanceAtLeast (n : Nat) (C : List Pauli → Bool) (d : Nat) : Prop :=
  ∀ e : List Pauli, e.length = n → 1 ≤ pwt e → pwt e < d → C e = true ∨ ¬ InPerp n C e

/-- A larger distance implies every smaller one. -/
theorem distance_mono {n d d' : Nat} {C : List Pauli → Bool} (h : DistanceAtLeast n C d) (hd : d' ≤ d) : DistanceAtLeast n C d' :=
  fun e he h1 h2 => h e he h1 (Nat.lt_of_lt_of_le h2 hd)

end BinaryQECC
