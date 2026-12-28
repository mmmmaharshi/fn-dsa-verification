/-
  FixedPoint/SeedBound.lean

  Normalized-domain accuracy for the compiled 32-bit reciprocal seed:
  for a normalized divisor word d in [2^31, 2^32), the seed value z is
  within 2^59 of 2^63 / d in the cross-multiplied sense
      |d*z - 2^63| <= 2^59.
  The proof removes the uint32 wraparound algebraically and bounds the
  exact floor expression with an explicit quadratic certificate.
-/

import FixedPoint.RecipSchedule

namespace FixedPoint

def seedC1 : Int := 0x69696969
def seedC2 : Int := 0xF0F0F0F0

theorem seedC1_identity : 17 * seedC1 = 7 * pow2 32 - 7 := by decide
theorem seedC2_identity : 17 * seedC2 = 16 * pow2 32 - 16 := by decide

theorem emod_neg_eq_add {a P : Int} (hP : 0 < P) (hlo : -P < a) (hhi : a < 0) :
    a % P = a + P := by
  have hrew : a = (a + P) + (-1) * P := by
    rw [Int.neg_one_mul]
    omega
  have h1 : a % P = ((a + P) + (-1) * P) % P :=
    congrArg (fun x => x % P) hrew
  rw [Int.add_mul_emod_self_right] at h1
  rw [h1]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem emod_nonneg_eq_self {a P : Int} (hP : 0 < P) (hlo : 0 ≤ a) (hhi : a < P) :
    a % P = a := Int.emod_eq_of_lt hlo hhi

/-- On the normalized word range, the seed is the non-wrapped affine floor
    expression `C1 + P - floor(C2*d/P)`. -/
theorem recipSeed31_eq_affine {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    recipSeed31 d =
      seedC1 + pow2 32 - Int.fdiv (seedC2 * d) (pow2 32) := by
  let P := pow2 32
  let h := Int.fdiv (seedC2 * d) P
  have hPpos : 0 < P := by decide
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hC2pos : 0 < seedC2 := by decide
  have hdP : d < P := hdhi
  have hdyn0 : 0 ≤ seedC2 * d := Int.mul_nonneg (by omega) hd0
  have hdyP : seedC2 * d < P * P := by
    have h1 : seedC2 * d ≤ seedC2 * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : seedC2 * P < P * P :=
      Int.mul_lt_mul_of_pos_right (by decide : seedC2 < P) hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hbounds := fdiv_bounds_aux (P := P) hPpos hdyn0 hdyP
  have hH0 : 0 ≤ h := hbounds.1
  have hHP : h < P := hbounds.2
  have hfmod0 := Int.fmod_nonneg_of_pos (seedC2 * d) hPpos
  have hfmodP := Int.fmod_lt_of_pos (seedC2 * d) hPpos
  have hdec := Int.fdiv_mul_add_fmod (seedC2 * d) P
  -- lower bound on h: h*P = C2*d - fmod > (C2/2 - 1)*P
  have hmul_lo : (seedC2 / 2 - 1) * P < h * P := by
    have hC2d : seedC2 * (pow2 31) ≤ seedC2 * d :=
      Int.mul_le_mul_of_nonneg_left hdlo (by omega : (0:Int) ≤ seedC2)
    have hp31 : seedC2 * (pow2 31) = (seedC2 / 2) * P := by
      dsimp [P]; decide
    have hrP : Int.fmod (seedC2 * d) P < P := hfmodP
    -- h*P = C2*d - fmod
    have hh : h * P = seedC2 * d - Int.fmod (seedC2 * d) P := by
      dsimp [h]; omega
    rw [hh]
    have hsub : (seedC2 / 2 - 1) * P = (seedC2 / 2) * P - P := by
      rw [Int.sub_mul]; rw [Int.one_mul]
    rw [hsub]
    omega
  have hhmul : seedC1 * P < h * P := by
    have hc : seedC1 < seedC2 / 2 - 1 := by decide
    have hm := Int.mul_lt_mul_of_pos_right hc hPpos
    exact Int.lt_trans hm hmul_lo
  have hhgtC1 : seedC1 < h :=
    Int.lt_of_mul_lt_mul_right hhmul (Int.le_of_lt hPpos)
  have hs1nonneg : 0 ≤ seedC1 := by decide
  have hneg : seedC1 - h < 0 := by omega
  have hpos : -P < seedC1 - h := by omega
  have hmod : (seedC1 - h) % P = seedC1 - h + P :=
    emod_neg_eq_add hPpos hpos hneg
  have hhmulhi : mulhi32 seedC2 d = h := by
    dsimp [mulhi32, u32, h, P]
    exact emod_nonneg_eq_self (by decide : 0 < pow2 32) hH0 hHP
  change sub32 seedC1 (mulhi32 seedC2 d) = seedC1 + pow2 32 - h
  rw [hhmulhi]
  dsimp [sub32, u32, P]
  dsimp [P] at hmod
  omega


def seedQ (d : Int) : Int :=
  seedC2 * d * d - pow2 32 * (seedC1 + pow2 32) * d + pow2 95

def seedQ2 (d : Int) : Int := seedQ d - pow2 32 * d

theorem seedQ_factor (d : Int) :
    seedQ d - seedQ (pow2 31) =
      (d - pow2 31) *
        (seedC2 * (d + pow2 31) - pow2 32 * (seedC1 + pow2 32)) := by
  simp [seedQ, Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem seedQ_upper {d : Int} (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    seedQ d ≤ pow2 91 := by
  have hfac := seedQ_factor d
  have hd0 : 0 ≤ d - pow2 31 := by omega
  have hsecond_nonpos :
      seedC2 * (d + pow2 31) - pow2 32 * (seedC1 + pow2 32) ≤ 0 := by
    have hdP : d ≤ pow2 32 := by omega
    have h1 : seedC2 * (d + pow2 31) ≤ seedC2 * (pow2 32 + pow2 31) := by
      exact Int.mul_le_mul_of_nonneg_left (by omega) (by decide : (0:Int) ≤ seedC2)
    have hconst : seedC2 * (pow2 32 + pow2 31) ≤
        pow2 32 * (seedC1 + pow2 32) := by decide
    omega
  have hle : seedQ d ≤ seedQ (pow2 31) := by
    have hmul : (d - pow2 31) *
        (seedC2 * (d + pow2 31) - pow2 32 * (seedC1 + pow2 32)) ≤ 0 := by
      have := Int.mul_nonpos_of_nonpos_of_nonneg hsecond_nonpos hd0
      -- comm order maybe
      rwa [Int.mul_comm] at this
    omega
  have hconst : seedQ (pow2 31) ≤ pow2 91 := by decide
  exact Int.le_trans hle hconst


def seedB : Int := pow2 32 * (seedC1 + pow2 32) + pow2 32

def seedK : Int := 4 * seedC2 * (pow2 95 + pow2 91) - seedB * seedB

theorem seedK_nonneg : 0 ≤ seedK := by decide


theorem int_sq_sub_expand (x y : Int) :
    (x - y) * (x - y) = x*x - 2*(x*y) + y*y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hyx : y*x = x*y := Int.mul_comm y x
  rw [hyx]
  have h2 : x*y + x*y = 2*(x*y) := by
    rw [show (2:Int) = 1 + 1 by decide, Int.add_mul, Int.one_mul]
  omega

theorem int_mul4_product (a d B K : Int) :
    4 * a * (a * d * d - B * d + K) =
      (2 * a * d - B) * (2 * a * d - B) + (4 * a * K - B * B) := by
  have hX : 2*a*d = 2*(a*d) := by rw [Int.mul_assoc]
  rw [hX]
  have hsq := int_sq_sub_expand (2*(a*d)) B
  rw [hsq]
  have hsqr : (2*(a*d))*(2*(a*d)) = 4*(a*(a*d*d)) := by
    have h1 : (2*(a*d))*(2*(a*d)) = 4*((a*d)*(a*d)) := by
      have h3 : (2*(a*d))*(2*(a*d)) = 2*((a*d)*(2*(a*d))) := by
        rw [Int.mul_assoc]
      rw [h3]
      have h4 : (a*d)*(2*(a*d)) = 2*((a*d)*(a*d)) := by
        rw [Int.mul_left_comm (a*d) 2 (a*d)]
      rw [h4]
      rw [← Int.mul_assoc 2 2 ((a*d)*(a*d)), show (2:Int)*2=4 by decide]
    have hperm : a*(a*d*d) = (a*d)*(a*d) := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [h1, hperm]
  rw [hsqr]
  have hcross : 2 * (2*(a*d) * B) = 4 * (a * (B * d)) := by
    have hc1 : (a*d)*B = a*(B*d) := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    calc
      2 * (2*(a*d) * B) = 2 * (2 * ((a*d)*B)) := by rw [Int.mul_assoc 2 (a*d) B]
      _ = 2 * (2 * (a*(B*d))) := by rw [hc1]
      _ = 4 * (a*(B*d)) := by
        rw [← Int.mul_assoc 2 2 (a*(B*d)), show (2:Int)*2=4 by decide]
  rw [hcross]
  have hlhs : 4 * a * (a * d * d - B * d + K) =
      4 * (a * (a*d*d)) - 4 * (a * (B*d)) + 4 * (a * K) := by
    rw [Int.mul_add, Int.mul_sub]
    have h4 (z : Int) : 4 * a * z = 4 * (a * z) := by rw [Int.mul_assoc]
    rw [h4, h4, h4]
  rw [hlhs]
  have hK : 4 * (a*K) = 4*a*K := by rw [Int.mul_assoc]
  rw [hK]
  omega

theorem seedQ2_reform (d : Int) :
    seedQ2 d = seedC2 * d * d - seedB * d + pow2 95 := by
  have hB : seedB * d = pow2 32 * (seedC1 + pow2 32) * d + pow2 32 * d := by
    dsimp [seedB]
    rw [Int.add_mul]
  dsimp [seedQ2, seedQ]
  rw [hB]
  omega

theorem seedQ2_identity (d : Int) :
    4 * seedC2 * (seedQ2 d + pow2 91) =
      (2 * seedC2 * d - seedB) * (2 * seedC2 * d - seedB) + seedK := by
  rw [seedQ2_reform d]
  have hid := int_mul4_product seedC2 d seedB (pow2 95 + pow2 91)
  have hassoc : seedC2 * d * d - seedB * d + pow2 95 + pow2 91 =
      seedC2 * d * d - seedB * d + (pow2 95 + pow2 91) := by omega
  rw [hassoc, hid]
  dsimp [seedK]

theorem seedQ2_lower (d : Int) : -pow2 91 ≤ seedQ2 d := by
  have hid := seedQ2_identity d
  have hsq : 0 ≤ (2 * seedC2 * d - seedB) * (2 * seedC2 * d - seedB) := by
    by_cases h : 0 ≤ 2 * seedC2 * d - seedB
    · exact Int.mul_nonneg h h
    · have hneg : 0 ≤ -(2 * seedC2 * d - seedB) := by omega
      have := Int.mul_nonneg hneg hneg
      rwa [Int.neg_mul_neg] at this
  have hK := seedK_nonneg
  have hprod0 : 0 ≤ 4 * seedC2 * (seedQ2 d + pow2 91) := by omega
  have hC2pos : 0 < 4 * seedC2 := by decide
  have hsum0 : 0 ≤ seedQ2 d + pow2 91 := by
    have hrew : 4 * seedC2 * (seedQ2 d + pow2 91) =
        (4 * seedC2) * (seedQ2 d + pow2 91) := by
      rw [Int.mul_assoc]
    rw [hrew] at hprod0
    have h0 : (4 * seedC2) * 0 ≤ (4 * seedC2) * (seedQ2 d + pow2 91) := by
      simpa using hprod0
    exact Int.le_of_mul_le_mul_left h0 hC2pos
  omega


/-- Cross-multiplied accuracy of the compiled 32-bit seed on the normalized
    word range: `|d * recipSeed31 d - 2^63| <= 2^59` for
    `2^31 <= d < 2^32`. -/
theorem recipSeed31_residual_bound {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(pow2 59) ≤ d * recipSeed31 d - pow2 63 ∧
      d * recipSeed31 d - pow2 63 ≤ pow2 59 := by
  let P := pow2 32
  let h := Int.fdiv (seedC2 * d) P
  let r := Int.fmod (seedC2 * d) P
  have hPpos : 0 < P := by decide
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hseed := recipSeed31_eq_affine hdlo hdhi
  have hseed' : recipSeed31 d = seedC1 + P - h := by
    dsimp [P, h]
    exact hseed
  have hdec := Int.fdiv_mul_add_fmod (seedC2 * d) P
  have hr0 : 0 ≤ r := Int.fmod_nonneg_of_pos (seedC2 * d) hPpos
  have hrP : r < P := Int.fmod_lt_of_pos (seedC2 * d) hPpos
  have hpm : P * h = seedC2 * d - r := by
    have hcomm : P * h = h * P := Int.mul_comm P h
    rw [hcomm]
    dsimp [h, r]
    omega
  have hPz : P * recipSeed31 d = P * (seedC1 + P) - seedC2 * d + r := by
    rw [hseed', Int.mul_sub]
    rw [hpm]
    omega
  have hdz : P * (d * recipSeed31 d) =
      d * P * (seedC1 + P) - seedC2 * d * d + d * r := by
    have hm := congrArg (fun x => d * x) hPz
    have hleft : d * (P * recipSeed31 d) = P * (d * recipSeed31 d) := by
      rw [Int.mul_left_comm d P (recipSeed31 d)]
    rw [hleft] at hm
    rw [hm, Int.mul_add, Int.mul_sub, Int.mul_assoc]
    have hcomm : d * (seedC2 * d) = seedC2 * d * d := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [hcomm]
  have hDelta : P * (d * recipSeed31 d - pow2 63) =
      -(seedQ d - d * r) := by
    dsimp [P] at hdz ⊢
    have hP63 : pow2 32 * pow2 63 = pow2 95 := by decide
    rw [Int.mul_sub, hP63, hdz]
    dsimp [seedQ]
    simp [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  have hq_up : seedQ d - d * r ≤ pow2 91 := by
    have hq := seedQ_upper hdlo hdhi
    have hdr : 0 ≤ d * r := Int.mul_nonneg hd0 hr0
    omega
  have hq_lo : -pow2 91 ≤ seedQ d - d * r := by
    have hq2 := seedQ2_lower d
    have hdr_le : d * r ≤ P * d := by
      have hm := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hrP) hd0
      have hPd : d * P = P * d := Int.mul_comm d P
      rwa [hPd] at hm
    have hq2' : -pow2 91 ≤ seedQ d - P * d := hq2
    omega
  have hPD_lo : -pow2 91 ≤ P * (d * recipSeed31 d - pow2 63) := by
    rw [hDelta]
    omega
  have hPD_hi : P * (d * recipSeed31 d - pow2 63) ≤ pow2 91 := by
    rw [hDelta]
    omega
  constructor
  · have hmul : P * (-(pow2 59)) ≤ P * (d * recipSeed31 d - pow2 63) := by
      have hPeq : P * pow2 59 = pow2 91 := by decide
      have hneg : P * (-(pow2 59)) = -pow2 91 := by
        rw [Int.mul_neg, hPeq]
      rw [hneg]
      exact hPD_lo
    exact Int.le_of_mul_le_mul_left hmul hPpos
  · have hmul : P * (d * recipSeed31 d - pow2 63) ≤ P * pow2 59 := by
      have hPeq : P * pow2 59 = pow2 91 := by decide
      rwa [hPeq]
    exact Int.le_of_mul_le_mul_left hmul hPpos


/-- Tighter seed envelope: threshold `31 * 2^86` for the scaled residual. -/
theorem seedQ_upper_tight {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    seedQ d ≤ 1928 * pow2 80 := by
  have hfac := seedQ_factor d
  have hd0 : 0 ≤ d - pow2 31 := by omega
  have hsecond_nonpos :
      seedC2 * (d + pow2 31) - pow2 32 * (seedC1 + pow2 32) ≤ 0 := by
    have hdP : d ≤ pow2 32 := by omega
    have h1 : seedC2 * (d + pow2 31) ≤ seedC2 * (pow2 32 + pow2 31) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by decide : (0:Int) ≤ seedC2)
    have hconst : seedC2 * (pow2 32 + pow2 31) ≤
        pow2 32 * (seedC1 + pow2 32) := by decide
    omega
  have hle : seedQ d ≤ seedQ (pow2 31) := by
    have hmul : (d - pow2 31) *
        (seedC2 * (d + pow2 31) - pow2 32 * (seedC1 + pow2 32)) ≤ 0 := by
      have := Int.mul_nonpos_of_nonpos_of_nonneg hsecond_nonpos hd0
      rwa [Int.mul_comm] at this
    omega
  have hconst : seedQ (pow2 31) ≤ 1928 * pow2 80 := by decide
  exact Int.le_trans hle hconst

def seedKtight : Int :=
  4 * seedC2 * (pow2 95 + 1928 * pow2 80) - seedB * seedB

theorem seedKtight_nonneg : 0 ≤ seedKtight := by decide

theorem seedQ2_identity_tight (d : Int) :
    4 * seedC2 * (seedQ2 d + 1928 * pow2 80) =
      (2 * seedC2 * d - seedB) * (2 * seedC2 * d - seedB) + seedKtight := by
  rw [seedQ2_reform d]
  have hid := int_mul4_product seedC2 d seedB (pow2 95 + 1928 * pow2 80)
  have hassoc : seedC2 * d * d - seedB * d + pow2 95 + 1928 * pow2 80 =
      seedC2 * d * d - seedB * d + (pow2 95 + 1928 * pow2 80) := by omega
  rw [hassoc, hid]
  dsimp [seedKtight]

theorem seedQ2_lower_tight (d : Int) : -(1928 * pow2 80) ≤ seedQ2 d := by
  have hid := seedQ2_identity_tight d
  have hsq : 0 ≤ (2 * seedC2 * d - seedB) * (2 * seedC2 * d - seedB) := by
    by_cases h : 0 ≤ 2 * seedC2 * d - seedB
    · exact Int.mul_nonneg h h
    · have hneg : 0 ≤ -(2 * seedC2 * d - seedB) := by omega
      have := Int.mul_nonneg hneg hneg
      rwa [Int.neg_mul_neg] at this
  have hK := seedKtight_nonneg
  have hprod0 : 0 ≤ 4 * seedC2 * (seedQ2 d + 1928 * pow2 80) := by omega
  have hC2pos : 0 < 4 * seedC2 := by decide
  have hsum0 : 0 ≤ seedQ2 d + 1928 * pow2 80 := by
    have hrew : 4 * seedC2 * (seedQ2 d + 1928 * pow2 80) =
        (4 * seedC2) * (seedQ2 d + 1928 * pow2 80) := by
      rw [Int.mul_assoc]
    rw [hrew] at hprod0
    have h0 : (4 * seedC2) * 0 ≤ (4 * seedC2) * (seedQ2 d + 1928 * pow2 80) := by
      simpa using hprod0
    exact Int.le_of_mul_le_mul_left h0 hC2pos
  omega

theorem recipSeed31_residual_bound_tight {d : Int}
    (hdlo : pow2 31 ≤ d) (hdhi : d < pow2 32) :
    -(1928 * pow2 48) ≤ d * recipSeed31 d - pow2 63 ∧
      d * recipSeed31 d - pow2 63 ≤ 1928 * pow2 48 := by
  let P := pow2 32
  let z := recipSeed31 d
  let h := Int.fdiv (seedC2 * d) P
  let r := Int.fmod (seedC2 * d) P
  have hPpos : 0 < P := by decide
  have hd0 : 0 ≤ d := by
    have hp : (0:Int) ≤ pow2 31 := by decide
    omega
  have hseed := recipSeed31_eq_affine hdlo hdhi
  have hseed' : z = seedC1 + P - h := by dsimp [z, P, h]; exact hseed
  have hr0 : 0 ≤ r := Int.fmod_nonneg_of_pos (seedC2 * d) hPpos
  have hrP : r < P := Int.fmod_lt_of_pos (seedC2 * d) hPpos
  have hdec := Int.fdiv_mul_add_fmod (seedC2 * d) P
  have hpm : P * h = seedC2 * d - r := by
    have hcomm : P * h = h * P := Int.mul_comm P h
    rw [hcomm]
    dsimp [h, r]
    omega
  have hPz : P * z = P * (seedC1 + P) - seedC2 * d + r := by
    rw [hseed', Int.mul_sub, hpm]
    omega
  have hdz : P * (d * z) =
      d * P * (seedC1 + P) - seedC2 * d * d + d * r := by
    have hm := congrArg (fun x => d * x) hPz
    have hleft : d * (P * z) = P * (d * z) := by
      rw [Int.mul_left_comm d P z]
    rw [hleft] at hm
    rw [hm, Int.mul_add, Int.mul_sub, Int.mul_assoc]
    have hcomm : d * (seedC2 * d) = seedC2 * d * d := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [hcomm]
  have hDelta : P * (d * z - pow2 63) = -(seedQ d - d * r) := by
    dsimp [P] at hdz ⊢
    have hP63 : pow2 32 * pow2 63 = pow2 95 := by decide
    rw [Int.mul_sub, hP63, hdz]
    dsimp [seedQ]
    simp [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  have hq_up : seedQ d - d * r ≤ 1928 * pow2 80 := by
    have hq := seedQ_upper_tight hdlo hdhi
    have hdr : 0 ≤ d * r := Int.mul_nonneg hd0 hr0
    omega
  have hq_lo : -(1928 * pow2 80) ≤ seedQ d - d * r := by
    have hq2 := seedQ2_lower_tight d
    have hdr_le : d * r ≤ P * d := by
      have hm := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hrP) hd0
      have hPd : d * P = P * d := Int.mul_comm d P
      rwa [hPd] at hm
    have hq2' : -(1928 * pow2 80) ≤ seedQ d - P * d := hq2
    omega
  have hPD_lo : -(1928 * pow2 80) ≤ P * (d * z - pow2 63) := by
    rw [hDelta]; omega
  have hPD_hi : P * (d * z - pow2 63) ≤ 1928 * pow2 80 := by
    rw [hDelta]; omega
  constructor
  · have hmul : P * (-(1928 * pow2 48)) ≤ P * (d * z - pow2 63) := by
      have hPeq : P * (1928 * pow2 48) = 1928 * pow2 80 := by
        dsimp [P]
        -- reassociate
        calc
          pow2 32 * (1928 * pow2 48) = 1928 * (pow2 32 * pow2 48) := by
            simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
          _ = 1928 * pow2 80 := by
            have hq : pow2 32 * pow2 48 = pow2 80 := by decide
            rw [hq]
      have hneg : P * (-(1928 * pow2 48)) = -(1928 * pow2 80) := by
        rw [Int.mul_neg, hPeq]
      rw [hneg]
      exact hPD_lo
    exact Int.le_of_mul_le_mul_left hmul hPpos
  · have hmul : P * (d * z - pow2 63) ≤ P * (1928 * pow2 48) := by
      have hPeq : P * (1928 * pow2 48) = 1928 * pow2 80 := by
        dsimp [P]
        calc
          pow2 32 * (1928 * pow2 48) = 1928 * (pow2 32 * pow2 48) := by
            simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
          _ = 1928 * pow2 80 := by
            have hq : pow2 32 * pow2 48 = pow2 80 := by decide
            rw [hq]
      rwa [hPeq]
    exact Int.le_of_mul_le_mul_left hmul hPpos

end FixedPoint
