import BinaryQECC.Method.EvenBranch34

set_option autoImplicit false
set_option maxRecDepth 100000

/-! # Certificate for the even branch (`t = 1`) of `[[34,25]]`

13 steps: seven global and one local step on the even weights, the three pair-count steps at weights
18, 20 and 22, the removal of weight 34, and the final step.  Every step is checked by the kernel
(`decide +kernel`).  Integer data only. -/

namespace BinaryQECC

def rem34_1 : List Nat := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33]

def pre34_1 : List Step := [
  Step.g 2 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 174080],
  Step.g 4 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 140800],
  Step.g 6 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 107520],
  Step.g 8 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 79872],
  Step.g 10 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 57344],
  Step.g 12 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 39424],
  Step.g 14 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 25600],
  Step.l 16 [-2371680, 738405, -159210, 16470, -1357770, 240570, -19590, -59087, 2850, -139404, 8610, 2062, -4248]
  ]

theorem s34e_1 : stepOK 34 1 17 true [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (Step.g 2 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 174080]) = true := by decide +kernel
theorem s34e_2 : stepOK 34 1 17 true [2, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (Step.g 4 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 140800]) = true := by decide +kernel
theorem s34e_3 : stepOK 34 1 17 true [4, 2, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (Step.g 6 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 107520]) = true := by decide +kernel
theorem s34e_4 : stepOK 34 1 17 true [6, 4, 2, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (Step.g 8 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 79872]) = true := by decide +kernel
theorem s34e_5 : stepOK 34 1 17 true [8, 6, 4, 2, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (Step.g 10 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 57344]) = true := by decide +kernel
theorem s34e_6 : stepOK 34 1 17 true [10, 8, 6, 4, 2, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (Step.g 12 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 39424]) = true := by decide +kernel
theorem s34e_7 : stepOK 34 1 17 true [12, 10, 8, 6, 4, 2, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (Step.g 14 [-476, -36, -12, -1, 0, 0, 0, 0, 0, 0, 25600]) = true := by decide +kernel
theorem s34e_8 : stepOK 34 1 17 true [14, 12, 10, 8, 6, 4, 2, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (Step.l 16 [-2371680, 738405, -159210, 16470, -1357770, 240570, -19590, -59087, 2850, -139404, 8610, 2062, -4248]) = true := by decide +kernel

theorem pre34_ok : chkPre 34 1 17 true rem34_1 pre34_1 = true :=
  band_intro s34e_1 (band_intro s34e_2 (band_intro s34e_3 (band_intro s34e_4 (band_intro s34e_5 (band_intro s34e_6 (band_intro s34e_7 (band_intro s34e_8 (rfl))))))))

theorem odd34_1 : oddL rem34_1 = true := by decide +kernel

theorem hJ34_1 : ballN 35 (fun k => memN k (remAfter rem34_1 pre34_1) || Nat.beq k 0 || Nat.ble 24 k
    || Nat.beq k 18 || Nat.beq k 20 || Nat.beq k 22) = true := by decide +kernel

theorem pu34_1 : pureB (remAfter rem34_1 pre34_1) = true := by decide +kernel

theorem c34_18 : lchkX 34 18 (remAfter rem34_1 pre34_1) [-883296, 291831, -68286, 7830, -338058, 66963, -6008, -13680, 768, -27244, 1594, 288, -60] 47040 (-((2 : Nat) : Int)) (ocC 34) = true := by decide +kernel
theorem c34_20 : lchkX 34 20 (remAfter rem34_1 pre34_1) [-2566800, 1105812, -334584, 37764, -1227258, 278769, -13470, -25947, -7554, -82620, -2196, 20374, -15192] 7572960 (-((4 : Nat) : Int)) (ocC 34) = true := by decide +kernel
theorem c34_22 : lchkX 34 22 (remAfter rem34_1 pre34_1) [-4965840, 3427485, -1889130, 304050, -4887387, 1859717, -141220, -338073, -34202, -706218, 11714, 116322, -103146] 43255200 (-((3 : Nat) : Int)) (ocC 34) = true := by decide +kernel

theorem p34_34 : lchkX 34 34 (remAfter rem34_1 pre34_1) [-800800, 85280, -28951, 85280, 3406, -21060] 5400 (1936 + gP 0 + gP 34) ocP = true := by decide +kernel

theorem e34_1 : gok 34 1 17 0 (true && pureB (34 :: remAfter rem34_1 pre34_1)) false (34 :: remAfter rem34_1 pre34_1) [-1068, -116, -28, -3, 0, 0, 0, 0, 0, 0, 0] = true := by decide +kernel

end BinaryQECC
