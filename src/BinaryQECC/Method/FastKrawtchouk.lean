import BinaryQECC.Method.Toolkit

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # Fast tables of Krawtchouk values and binomial coefficients

For kernel computation.  The coefficient list `kq p q` of `(1+3u)^p (1-u)^q` and the Pascal row `bt x`
are built by one-line recurrences and proved equal to `K 4 n j i` and `C x r` (`kf_ok`, `cb_ok`). -/

namespace BinaryQECC

/-- `(1+3u)^p` -/
def k3 : Nat → List Int
  | 0 => [1]
  | p+1 => mlin 3 0 (k3 p)

/-- `(1+3u)^p (1-u)^q` -/
def kq (p : Nat) : Nat → List Int
  | 0 => k3 p
  | q+1 => mlin (-1) 0 (kq p q)

/-- Fast Krawtchouk value `F_j(i) = [u^j] (1+3u)^{n-i} (1-u)^i`. -/
def kf (n j i : Nat) : Int := cf (kq (n - i) i) j

theorem c4m1 : ((4 : Nat) : Int) - 1 = 3 := by decide

theorem k3_ok : ∀ (p k : Nat), cf (k3 p) k = K 4 p k 0
  | 0, 0 => by rw [K_len_zero]; rfl
  | 0, k+1 => by rw [K_len_zero]; rfl
  | p+1, 0 => by
    show cf (mlin 3 0 (k3 p)) 0 = K 4 (p+1) 0 0
    rw [cf_mlin0_zero, K_zero, k3_ok p 0, K_zero]
  | p+1, k+1 => by
    show cf (mlin 3 0 (k3 p)) (k+1) = K 4 (p+1) (k+1) 0
    rw [cf_mlin0_succ, K_agree (Nat.zero_le p), Kp_succ, c4m1, k3_ok p (k+1), k3_ok p k]

theorem kq_ok (p : Nat) : ∀ (q k : Nat), cf (kq p q) k = K 4 (p + q) k q
  | 0, k => k3_ok p k
  | q+1, 0 => by
    show cf (mlin (-1) 0 (kq p q)) 0 = K 4 (p + (q+1)) 0 (q+1)
    rw [cf_mlin0_zero, K_zero, kq_ok p q 0, K_zero]
  | q+1, k+1 => by
    show cf (mlin (-1) 0 (kq p q)) (k+1) = K 4 ((p + q) + 1) (k+1) (q+1)
    rw [cf_mlin0_succ, K_differ, Kp_succ, kq_ok p q (k+1), kq_ok p q k]
    ring

theorem kf_ok {n i : Nat} (h : i ≤ n) (j : Nat) : kf n j i = K 4 n j i := by
  unfold kf
  rw [kq_ok (n - i) i j, nsub_add_cancel h]

/-- Pascal row `[C(x,0), C(x,1), …]`. -/
def bt : Nat → List Int
  | 0 => [1]
  | x+1 => mlin 1 0 (bt x)

/-- Fast binomial coefficient. -/
def cb (x r : Nat) : Int := cf (bt x) r

theorem cb_ok : ∀ (x r : Nat), cb x r = C x r
  | 0, 0 => rfl
  | 0, r+1 => by show cf [] r = C 0 (r+1); rw [cf_nil]; rfl
  | x+1, 0 => by
    show cf (mlin 1 0 (bt x)) 0 = C (x+1) 0
    rw [cf_mlin0_zero, C_zero_right]
    exact (cb_ok x 0).trans (C_zero_right x)
  | x+1, r+1 => by
    show cf (mlin 1 0 (bt x)) (r+1) = C (x+1) (r+1)
    rw [cf_mlin0_succ, C_succ_succ]
    have h1 := cb_ok x (r+1)
    have h2 := cb_ok x r
    unfold cb at h1 h2
    rw [h1, h2]; ring

end BinaryQECC
