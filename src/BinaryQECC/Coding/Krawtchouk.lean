/-
  Coding/Krawtchouk.lean -- binomial coefficients and `q`-ary Krawtchouk polynomials as exact integers.

  * `K q n k x = Σ_{j=0}^{k} (-1)^j (q-1)^{k-j} C(x,j) C(n-x,k-j)`.
  * Two Pascal-type recurrences in the first coordinate: `K_agree` (the coordinate contributes no
    weight) and `K_differ` (it contributes weight one).
  * The values `K_zero`, `K_at_zero` and `K_len_zero`.
-/
import BinaryQECC.Foundations.Sum

set_option genInjectivity false
set_option genCtorIdx false

namespace BinaryQECC

/-! ## 1. Truncated subtraction -/

theorem nsucc_sub {x n : Nat} (h : x ≤ n) : n + 1 - x = (n - x) + 1 := by
  obtain ⟨c, rfl⟩ := Nat.le.dest h
  rw [Nat.add_assoc, nadd_sub_cancel_left, nadd_sub_cancel_left]

theorem nsub_self (n : Nat) : n - n = 0 := Nat.sub_self n

/-! ## 2. Binomial coefficients (integer valued) -/

/-- Binomial coefficient `C n k` by the Pascal recurrence, integer valued. -/
noncomputable def C : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => C n k + C n (k+1)

theorem C_zero_right (n : Nat) : C n 0 = 1 := by cases n <;> rfl
theorem C_zero_succ (k : Nat) : C 0 (k+1) = 0 := rfl
theorem C_succ_succ (n k : Nat) : C (n+1) (k+1) = C n k + C n (k+1) := rfl

theorem C_eq_zero (n : Nat) : ∀ (k : Nat), n < k → C n k = 0 := by
  induction n with
  | zero =>
    intro k h
    cases k with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => rfl
  | succ n ih =>
    intro k h
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have h1 : n < k := Nat.lt_of_succ_lt_succ h
      rw [C_succ_succ, ih k h1, ih (k+1) (Nat.lt_succ_of_lt h1)]; rfl

theorem C_self (n : Nat) : C n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [C_succ_succ, ih, C_eq_zero n (n+1) (Nat.lt_succ_self n)]; rfl

/-! ## 3. Krawtchouk polynomials -/

/-- Krawtchouk polynomial `K_k(x; n, q) = Σ_{j=0}^{k} (-1)^j (q-1)^{k-j} C(x,j) C(n-x,k-j)`. -/
noncomputable def K (q n k x : Nat) : Int :=
  S (k+1) (fun j => sg j * pw ((q : Int) - 1) (k - j) * C x j * C (n - x) (k - j))

/-- The preceding value `K_{k-1}` (0 for `k = 0`). -/
noncomputable def Kp (q n k x : Nat) : Int :=
  match k with
  | 0 => 0
  | k+1 => K q n k x

theorem Kp_zero (q n x : Nat) : Kp q n 0 x = 0 := rfl
theorem Kp_succ (q n k x : Nat) : Kp q n (k+1) x = K q n k x := rfl

theorem K_zero (q n x : Nat) : K q n 0 x = 1 := by
  show (0 : Int) + sg 0 * pw ((q : Int) - 1) 0 * C x 0 * C (n - x) 0 = 1
  rw [C_zero_right, C_zero_right]; rfl

/-- The sum with its last term split off. -/
theorem K_split_last (q n k x : Nat) :
    K q n (k+1) x = S (k+1) (fun j => sg j * pw ((q : Int) - 1) (k - j + 1) * C x j * C (n - x) (k - j + 1))
      + sg (k+1) * C x (k+1) := by
  unfold K
  rw [S_succ, nsub_self, pw_zero, C_zero_right]
  have e : ∀ j, j < k + 1 → sg j * pw ((q : Int) - 1) (k + 1 - j) * C x j * C (n - x) (k + 1 - j)
      = sg j * pw ((q : Int) - 1) (k - j + 1) * C x j * C (n - x) (k - j + 1) := by
    intro j hj; rw [nsucc_sub (Nat.le_of_lt_succ hj)]
  rw [S_congr e]; ring

/-- The sum with its first term split off. -/
theorem K_split_first (q n k x : Nat) :
    K q n (k+1) x = pw ((q : Int) - 1) (k+1) * C (n - x) (k+1)
      - S (k+1) (fun j => sg j * pw ((q : Int) - 1) (k - j) * C x (j+1) * C (n - x) (k - j)) := by
  unfold K
  rw [S_succ_left, C_zero_right, Nat.sub_zero]
  have e : ∀ j, j < k + 1 → sg (j+1) * pw ((q : Int) - 1) (k + 1 - (j+1)) * C x (j+1) * C (n - x) (k + 1 - (j+1))
      = -(sg j * pw ((q : Int) - 1) (k - j) * C x (j+1) * C (n - x) (k - j)) := by
    intro j _; rw [Nat.succ_sub_succ, sg_succ]; ring
  rw [S_congr e, S_neg]
  show sg 0 * pw ((q : Int) - 1) (k + 1) * 1 * C (n - x) (k + 1) + -S (k + 1) _ = _
  rw [sg_zero]; ring

/-- First recurrence (no weight in the first coordinate): for `x ≤ n`,
`K_{k+1}^{(n+1)}(x) = K_{k+1}^{(n)}(x) + (q-1) K_k^{(n)}(x)`. -/
theorem K_agree_succ {q n x : Nat} (hx : x ≤ n) (k : Nat) :
    K q (n+1) (k+1) x = K q n (k+1) x + ((q : Int) - 1) * K q n k x := by
  rw [K_split_last, K_split_last q n k x, nsucc_sub hx]
  have e : ∀ j, j < k + 1 →
      sg j * pw ((q : Int) - 1) (k - j + 1) * C x j * C (n - x + 1) (k - j + 1)
        = sg j * pw ((q : Int) - 1) (k - j + 1) * C x j * C (n - x) (k - j + 1)
          + ((q : Int) - 1) * (sg j * pw ((q : Int) - 1) (k - j) * C x j * C (n - x) (k - j)) := by
    intro j _; rw [C_succ_succ, pw_succ]; ring
  rw [S_congr e, S_add, S_mul]
  unfold K
  ring

/-- Second recurrence (weight in the first coordinate):
`K_{k+1}^{(n+1)}(x+1) = K_{k+1}^{(n)}(x) - K_k^{(n)}(x)`. -/
theorem K_differ_succ (q n x k : Nat) :
    K q (n+1) (k+1) (x+1) = K q n (k+1) x - K q n k x := by
  rw [K_split_first, K_split_first q n k x, Nat.succ_sub_succ]
  have e : ∀ j, j < k + 1 →
      sg j * pw ((q : Int) - 1) (k - j) * C (x+1) (j+1) * C (n - x) (k - j)
        = sg j * pw ((q : Int) - 1) (k - j) * C x j * C (n - x) (k - j)
          + sg j * pw ((q : Int) - 1) (k - j) * C x (j+1) * C (n - x) (k - j) := by
    intro j _; rw [C_succ_succ]; ring
  rw [S_congr e, S_add]
  unfold K
  ring

/-- First recurrence for every `k`, written with `Kp`. -/
theorem K_agree {q n x : Nat} (hx : x ≤ n) (k : Nat) :
    K q (n+1) k x = K q n k x + ((q : Int) - 1) * Kp q n k x := by
  cases k with
  | zero => rw [K_zero, K_zero, Kp_zero]; ring
  | succ k => exact K_agree_succ hx k

/-- Second recurrence for every `k`, written with `Kp`. -/
theorem K_differ (q n x k : Nat) : K q (n+1) k (x+1) = K q n k x - Kp q n k x := by
  cases k with
  | zero => rw [K_zero, K_zero, Kp_zero]; ring
  | succ k => exact K_differ_succ q n x k

/-- Value at `x = 0`: `K_k(0) = C(n,k) (q-1)^k`. -/
theorem K_at_zero (q n k : Nat) : K q n k 0 = C n k * pw ((q : Int) - 1) k := by
  unfold K
  rw [S_single (Nat.succ_pos k) _ (fun j _ hne => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hne)).symm⟩
    rw [C_zero_succ]; ring)]
  rw [sg_zero, C_zero_right]; ring

/-- Values in length 0. -/
theorem K_len_zero (q k : Nat) : K q 0 k 0 = ind (Nat.beq k 0) := by
  rw [K_at_zero]
  cases k with
  | zero => rw [C_zero_right, pw_zero]; rfl
  | succ k => rw [C_zero_succ]; show 0 * _ = (0 : Int); ring

end BinaryQECC
