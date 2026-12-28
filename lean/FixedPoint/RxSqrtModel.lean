/-
  FixedPoint/RxSqrtModel.lean

  Concrete 96-bit fixed-point model of `rx_sqrt_spec` from
  `code/c-fn-dsa-fx32.64/sign_rx.c`.
-/

import FixedPoint.Basic
import FixedPoint.GeneralTraceExtParamExact

namespace FixedPoint

abbrev RB32 : Nat := 2 ^ 32
abbrev RB64 : Nat := 2 ^ 64
abbrev RB96 : Nat := 2 ^ 96

structure Rx where
  lo : Nat
  mid : Nat
  hi : Nat
  deriving Repr, DecidableEq

def Rx.normalize (a : Rx) : Rx :=
  { lo := a.lo % RB32, mid := a.mid % RB32, hi := a.hi % RB32 }

def rxToSigned (a : Rx) : Int :=
  let hiSigned : Int :=
    if a.hi < 2 ^ 31 then (a.hi : Int) else (a.hi : Int) - (RB32 : Int)
  hiSigned * (RB64 : Int) + (a.mid : Int) * (RB32 : Int) + (a.lo : Int)

def rxOfSigned (x : Int) : Rx :=
  let u : Nat := (x % (RB96 : Int)).toNat
  { lo := u % RB32, mid := (u / RB32) % RB32, hi := (u / RB64) % RB32 }

def rxSub (a b : Rx) : Rx :=
  rxOfSigned (rxToSigned (a.normalize) - rxToSigned (b.normalize))

def rxHalf (a : Rx) : Rx :=
  rxOfSigned (Int.fdiv (rxToSigned (a.normalize)) 2)

def rxMulUfrac (a : Rx) (b : Nat) : Rx :=
  rxOfSigned (Int.fdiv
    (rxToSigned (a.normalize) * (b : Int) + 2 ^ 63) (RB64 : Int))

def rxMulUfracUfrac (a b : Nat) : Nat :=
  ((a * b + 2 ^ 63) / RB64) % RB64

def rxUfrac (a : Rx) : Nat :=
  (a.normalize).lo + (a.normalize).mid * RB32

def rxShr12 (a : Rx) : Rx :=
  let a := a.normalize
  { lo := a.lo / 2 ^ 12 + (a.mid % 2 ^ 12) * 2 ^ 20,
    mid := a.mid / 2 ^ 12 + (a.hi % 2 ^ 12) * 2 ^ 20,
    hi := a.hi / 2 ^ 12 }

def rxThree : Rx := { lo := 0, mid := 0, hi := 3 }

def rxSqrtInit : Nat := 11805916207174113034

def rxSqrtStep (b : Rx) (xf : Nat) : Nat :=
  let yf := rxMulUfracUfrac xf xf
  let y := rxMulUfrac b yf
  let y := rxSub rxThree y
  let y := rxHalf y
  let y := rxMulUfrac y xf
  rxUfrac y

def rxSqrtIter : Nat → Rx → Nat → Nat
  | 0, _, xf => xf
  | k + 1, b, xf => rxSqrtStep b (rxSqrtIter k b xf)

def rxSqrtSpec (a : Rx) : Rx :=
  let a := a.normalize
  let b := rxShr12 a
  let xf := rxSqrtIter 8 b rxSqrtInit
  rxMulUfrac a (xf / 2 ^ 6)

theorem rxOfSigned_limbs_lt (x : Int) :
    (rxOfSigned x).lo < RB32 ∧ (rxOfSigned x).mid < RB32 ∧
      (rxOfSigned x).hi < RB32 := by
  unfold rxOfSigned
  constructor
  · exact Nat.mod_lt _ (by native_decide)
  · constructor
    · exact Nat.mod_lt _ (by native_decide)
    · exact Nat.mod_lt _ (by native_decide)

theorem rxSqrtSpec_limbs_lt (a : Rx) :
    (rxSqrtSpec a).lo < RB32 ∧ (rxSqrtSpec a).mid < RB32 ∧
      (rxSqrtSpec a).hi < RB32 := by
  unfold rxSqrtSpec rxMulUfrac
  exact rxOfSigned_limbs_lt _

theorem Rx.normalize_idem (a : Rx) : a.normalize.normalize = a.normalize := by
  unfold Rx.normalize
  simp

theorem rxSqrtSpec_eq_rxOfSigned (a : Rx) :
    rxSqrtSpec a =
      rxOfSigned (Int.fdiv
        (rxToSigned (a.normalize) *
          (((rxSqrtIter 8 (rxShr12 (a.normalize)) rxSqrtInit) / 2 ^ 6 : Nat) : Int) +
          2 ^ 63) (RB64 : Int)) := by
  unfold rxSqrtSpec rxMulUfrac
  dsimp only
  rw [Rx.normalize_idem]

theorem rxSqrtSpec_fips_hi_bounds_of_iter_bounds
    (a : Rx) (haLo : 6328 ≤ a.hi) (haHi : a.hi ≤ 16822)
    (hxlo : 2 ^ 58 ≤ rxSqrtIter 8 (rxShr12 (a.normalize)) rxSqrtInit)
    (hxhi : rxSqrtIter 8 (rxShr12 (a.normalize)) rxSqrtInit < RB64) :
    0 < (rxSqrtSpec a).hi ∧ (rxSqrtSpec a).hi < 2 ^ 31 := by
  let an := a.normalize
  let xf := rxSqrtIter 8 (rxShr12 an) rxSqrtInit
  let bb : Nat := xf / 2 ^ 6
  have hnormeq : an = a.normalize := rfl
  have hhi_eq : an.hi = a.hi := by
    dsimp [an, Rx.normalize]
    apply Nat.mod_eq_of_lt
    have : (16822 : Nat) < RB32 := by native_decide
    omega
  have hlo_lt : an.lo < RB32 := by dsimp [an, Rx.normalize]; exact Nat.mod_lt _ (by native_decide)
  have hmid_lt : an.mid < RB32 := by dsimp [an, Rx.normalize]; exact Nat.mod_lt _ (by native_decide)
  have hhi_lt : an.hi < 2 ^ 31 := by omega
  have hA_low : (6328 : Int) * (RB64 : Int) ≤ rxToSigned an := by
    unfold rxToSigned
    dsimp only
    rw [if_pos hhi_lt]
    have h1 : (6328 : Int) ≤ (an.hi : Int) := by omega
    have hmul : (6328 : Int) * (RB64 : Int) ≤ (an.hi : Int) * (RB64 : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 (by native_decide)
    have hlo0 : (0 : Int) ≤ (an.lo : Int) := by omega
    have hmid0 : (0 : Int) ≤ (an.mid : Int) * (RB32 : Int) := by
      have : (0 : Int) ≤ (an.mid : Int) := by omega
      exact Int.mul_nonneg this (by native_decide)
    omega
  have hA_high : rxToSigned an < (16823 : Int) * (RB64 : Int) := by
    unfold rxToSigned
    dsimp only
    rw [if_pos hhi_lt]
    have hhi_le : (an.hi : Int) ≤ 16822 := by omega
    have hmid_le : (an.mid : Int) ≤ (RB32 : Int) - 1 := by omega
    have hlo_le : (an.lo : Int) ≤ (RB32 : Int) - 1 := by omega
    have hB32pos : (0 : Int) ≤ (RB32 : Int) := by native_decide
    have hprod : (an.mid : Int) * (RB32 : Int) ≤ ((RB32 : Int) - 1) * (RB32 : Int) :=
      Int.mul_le_mul_of_nonneg_right hmid_le hB32pos
    have hpow : ((RB32 : Int) - 1) * (RB32 : Int) + ((RB32 : Int) - 1) = (RB64 : Int) - 1 := by native_decide
    have hhi_mul : (an.hi : Int) * (RB64 : Int) ≤ 16822 * (RB64 : Int) :=
      Int.mul_le_mul_of_nonneg_right hhi_le (by native_decide)
    have hpow64 : (16822 + 1) * (RB64 : Int) = (16823 : Int) * (RB64 : Int) := by native_decide
    omega
  have hA0 : 0 ≤ rxToSigned an := by omega
  have hbb_low : 2 ^ 52 ≤ bb := by
    dsimp [bb]
    have hdiv := Nat.div_le_div_right (c := 2 ^ 6) hxlo
    simpa using hdiv
  have hbb_high : bb < RB64 := by
    dsimp [bb]
    have hpos : 0 < 2 ^ 6 := by native_decide
    exact Nat.lt_of_le_of_lt (Nat.div_le_self xf (2 ^ 6)) hxhi
  have hbb0 : (0 : Int) ≤ (bb : Int) := by omega
  have hA_mul_low : (6328 : Int) * (RB64 : Int) * (2 ^ 52 : Int) ≤ rxToSigned an * (bb : Int) := by
    have hbbI : (2 ^ 52 : Int) ≤ (bb : Int) := by omega
    have hB64pos : (0 : Int) ≤ (RB64 : Int) := by native_decide
    have h1 : ((6328 : Int) * (RB64 : Int)) * (2 ^ 52 : Int) ≤ ((6328 : Int) * (RB64 : Int)) * (bb : Int) :=
      Int.mul_le_mul_of_nonneg_left hbbI (by exact Int.mul_nonneg (by native_decide) hB64pos)
    have h2 : ((6328 : Int) * (RB64 : Int)) * (bb : Int) ≤ rxToSigned an * (bb : Int) :=
      Int.mul_le_mul_of_nonneg_right hA_low hbb0
    rw [Int.mul_assoc] at h1
    exact Int.le_trans h1 h2
  let num : Int := rxToSigned an * (bb : Int) + 2 ^ 63
  let q : Int := Int.fdiv num (RB64 : Int)
  have hB64posI : (0 : Int) < (RB64 : Int) := by native_decide
  have hq_low : (RB64 : Int) ≤ q := by
    apply fdiv_ge_of_mul_le hB64posI
    have hconst : ((RB64 : Int) * (RB64 : Int)) ≤ (6328 : Int) * (RB64 : Int) * (2 ^ 52 : Int) := by native_decide
    have hstep := Int.le_trans hconst hA_mul_low
    dsimp [num]
    have hadd : rxToSigned an * (bb : Int) ≤ num := Int.le_add_of_nonneg_right (a := rxToSigned an * (bb : Int)) (by native_decide : (0 : Int) ≤ 2 ^ 63)
    exact Int.le_trans hstep hadd
  have hq_high : q < (2 ^ 95 : Int) := by
    have hmul := fdiv_mul_le_self num (RB64 : Int) hB64posI
    have hnum_le : num ≤ (16823 : Int) * (RB64 : Int) * (RB64 : Int) + 2 ^ 63 := by
      dsimp [num]
      have h1 : rxToSigned an * (bb : Int) ≤ ((16823 : Int) * (RB64 : Int)) * (bb : Int) :=
        Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hA_high) hbb0
      have h2 : ((16823 : Int) * (RB64 : Int)) * (bb : Int) ≤ ((16823 : Int) * (RB64 : Int)) * ((RB64 : Int) - 1) := by
        have hbbLe : (bb : Int) ≤ (RB64 : Int) - 1 := by omega
        exact Int.mul_le_mul_of_nonneg_left hbbLe (by native_decide)
      have h3 : ((16823 : Int) * (RB64 : Int)) * ((RB64 : Int) - 1) =
          (16823 : Int) * (RB64 : Int) * (RB64 : Int) - (16823 : Int) * (RB64 : Int) := by
        rw [Int.mul_sub, Int.mul_one]
      have h4 : (16823 : Int) * (RB64 : Int) * ((RB64 : Int) - 1) + 2 ^ 63 ≤
          (16823 : Int) * (RB64 : Int) * (RB64 : Int) + 2 ^ 63 := by
        rw [h3]
        have hpos : (0 : Int) ≤ (16823 : Int) * (RB64 : Int) := by native_decide
        omega
      exact Int.le_trans (Int.add_le_add_right (Int.le_trans h1 h2) (2 ^ 63)) h4
    have hqmul : q * (RB64 : Int) ≤ num := by dsimp [q]; exact hmul
    by_cases hqlt : q < (2 ^ 95 : Int)
    · exact hqlt
    · exfalso
      have hqge : (2 ^ 95 : Int) ≤ q := by omega
      have hmul2 : (2 ^ 95 : Int) * (RB64 : Int) ≤ q * (RB64 : Int) :=
        Int.mul_le_mul_of_nonneg_right hqge (by native_decide)
      have hbig : (16823 : Int) * (RB64 : Int) * (RB64 : Int) + 2 ^ 63 <
          (2 ^ 95 : Int) * (RB64 : Int) := by native_decide
      omega
  rw [rxSqrtSpec_eq_rxOfSigned]
  have hhi_eq : (rxOfSigned q).hi = q.toNat / RB64 := by
    unfold rxOfSigned
    dsimp only
    have hr : (q % (RB96 : Int)).toNat = q.toNat := by
      have hqmod : q % (RB96 : Int) = q := Int.emod_eq_of_lt (by omega) (by
        have : (2 ^ 95 : Int) < (RB96 : Int) := by native_decide
        omega)
      exact congrArg Int.toNat hqmod
    have hlt : q.toNat / RB64 < RB32 := by
      have hq : q.toNat < RB64 * RB32 := by
        have : q < RB96 := by
          have : (2 ^ 95 : Int) < (RB96 : Int) := by native_decide
          omega
        have hqto : q.toNat < RB96 := (Int.toNat_lt_toNat (by native_decide : 0 < (RB96 : Int))).mpr this
        have hpow : RB96 = RB64 * RB32 := by native_decide
        simpa [hpow] using hqto
      exact Nat.div_lt_of_lt_mul hq
    have hlt' : (q % (RB96 : Int)).toNat / RB64 < RB32 := by rw [hr]; exact hlt
    rw [← hr]
    exact Nat.mod_eq_of_lt hlt'
  rw [hhi_eq]
  constructor
  · have hge : 1 ≤ q.toNat / RB64 := by
      have : (RB64 : Int) ≤ q := hq_low
      have hqto : (RB64 : Nat) ≤ q.toNat := by omega
      exact Nat.le_div_iff_mul_le (by native_decide : 0 < RB64) |>.mpr (by
        simpa [Nat.one_mul] using hqto)
    omega
  · have hlt : q.toNat / RB64 < 2 ^ 31 := by
      have : q < (RB64 : Int) * (2 ^ 31 : Int) := hq_high
      have hqto : q.toNat < (RB64 * 2 ^ 31 : Nat) := Int.toNat_lt_toNat (by native_decide : 0 < (RB64 * 2 ^ 31 : Int)) |>.mpr this
      exact Nat.div_lt_iff_lt_mul (by native_decide : 0 < RB64) |>.mpr (by
        simpa [Nat.mul_comm] using hqto)
    omega

theorem rxShr12_fips_hi_bounds (a : Rx)
    (haLo : 6328 ≤ a.hi) (haHi : a.hi ≤ 16822) :
    1 ≤ (rxShr12 a.normalize).hi ∧ (rxShr12 a.normalize).hi ≤ 4 := by
  have han_hi : (a.normalize).hi = a.hi := by
    unfold Rx.normalize
    dsimp only
    apply Nat.mod_eq_of_lt
    have : (16822 : Nat) < RB32 := by native_decide
    omega
  have hdiv := Nat.div_add_mod a.hi (2 ^ 12)
  have hmod : a.hi % 2 ^ 12 < 2 ^ 12 := Nat.mod_lt _ (by native_decide)
  have hloq : 1 ≤ a.hi / 2 ^ 12 := by
    have : 2 ^ 12 ≤ a.hi := by omega
    exact (Nat.le_div_iff_mul_le (by native_decide : 0 < 2 ^ 12)).mpr (by
      simpa using this)
  have hhiq : a.hi / 2 ^ 12 ≤ 4 := by
    have hlt : a.hi / 2 ^ 12 < 5 :=
      (Nat.div_lt_iff_lt_mul (by native_decide : 0 < 2 ^ 12)).mpr (by omega)
    omega
  unfold rxShr12
  dsimp only
  rw [Rx.normalize_idem]
  rw [han_hi]
  exact ⟨hloq, hhiq⟩

theorem rxShr12_fips_signed_bounds (a : Rx)
    (haLo : 6328 ≤ a.hi) (haHi : a.hi ≤ 16822) :
    (RB64 : Int) ≤ rxToSigned (rxShr12 a.normalize) ∧
      rxToSigned (rxShr12 a.normalize) < (5 : Int) * (RB64 : Int) := by
  have hb := rxShr12_fips_hi_bounds a haLo haHi
  let b := rxShr12 a.normalize
  have hbhi_lt : b.hi < 2 ^ 31 := by dsimp [b]; omega
  have hhi_ge : (1 : Int) ≤ (b.hi : Int) := by dsimp [b]; omega
  have hmul : (RB64 : Int) ≤ (b.hi : Int) * (RB64 : Int) := by
    have h := Int.mul_le_mul_of_nonneg_right hhi_ge (by native_decide : (0 : Int) ≤ (RB64 : Int))
    simpa using h
  have hmid0 : (0 : Int) ≤ (b.mid : Int) * (RB32 : Int) := by
    have : (0 : Int) ≤ (b.mid : Int) := by omega
    exact Int.mul_nonneg this (by native_decide)
  have hlo0 : (0 : Int) ≤ (b.lo : Int) := by omega
  have hbmid_lt : b.mid < RB32 := by
    dsimp [b]
    unfold rxShr12
    dsimp only
    rw [Rx.normalize_idem]
    have hmidlt := (show (a.normalize).mid < RB32 by
      dsimp [Rx.normalize]; exact Nat.mod_lt _ (by native_decide))
    have hdivlt : (a.normalize).mid / 2 ^ 12 < 2 ^ 20 := by
      have hpow : RB32 = 2 ^ 20 * 2 ^ 12 := by native_decide
      rw [hpow] at hmidlt
      exact Nat.div_lt_of_lt_mul hmidlt
    have hmrlt : (a.normalize).hi % 2 ^ 12 < 2 ^ 12 := Nat.mod_lt _ (by native_decide)
    have hterm : (a.normalize).hi % 2 ^ 12 * 2 ^ 20 ≤ (2 ^ 12 - 1) * 2 ^ 20 :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hmrlt)
    have hconst : (2 ^ 20 - 1) + (2 ^ 12 - 1) * 2 ^ 20 < RB32 := by native_decide
    have hd : (a.normalize).mid / 2 ^ 12 ≤ 2 ^ 20 - 1 := by omega
    omega
  have hb_lo_lt : b.lo < RB32 := by
    dsimp [b]
    unfold rxShr12
    dsimp only
    rw [Rx.normalize_idem]
    have hldivlt : (a.normalize).lo / 2 ^ 12 < 2 ^ 20 := by
      have hpow : RB32 = 2 ^ 20 * 2 ^ 12 := by native_decide
      have hlo := (show (a.normalize).lo < RB32 by
        dsimp [Rx.normalize]; exact Nat.mod_lt _ (by native_decide))
      rw [hpow] at hlo
      exact Nat.div_lt_of_lt_mul hlo
    have hmrlt : (a.normalize).mid % 2 ^ 12 < 2 ^ 12 := Nat.mod_lt _ (by native_decide)
    have hterm : (a.normalize).mid % 2 ^ 12 * 2 ^ 20 ≤ (2 ^ 12 - 1) * 2 ^ 20 :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hmrlt)
    have hconst : (2 ^ 20 - 1) + (2 ^ 12 - 1) * 2 ^ 20 < RB32 := by native_decide
    have hd : (a.normalize).lo / 2 ^ 12 ≤ 2 ^ 20 - 1 := by omega
    omega
  have hmid0 : (0 : Int) ≤ (b.mid : Int) * (RB32 : Int) := by
    have : (0 : Int) ≤ (b.mid : Int) := by omega
    exact Int.mul_nonneg this (by native_decide)
  have hlo0 : (0 : Int) ≤ (b.lo : Int) := by omega
  have hbhi_lt : b.hi < 2 ^ 31 := by dsimp [b]; omega
  have hbhi_le : b.hi ≤ 4 := hb.2
  have hbhi_ge1 : 1 ≤ b.hi := hb.1
  have hts : rxToSigned b = (b.hi : Int) * (RB64 : Int) + (b.mid : Int) * (RB32 : Int) + (b.lo : Int) := by
    unfold rxToSigned
    dsimp only
    rw [if_pos hbhi_lt]
  rw [hts]
  constructor
  · omega
  · have hmidlo : (b.mid : Int) * (RB32 : Int) + (b.lo : Int) < (RB64 : Int) := by
      have hbmid : (b.mid : Int) ≤ (RB32 : Int) - 1 := by omega
      have hb_lo : (b.lo : Int) ≤ (RB32 : Int) - 1 := by omega
      have h1 : (b.mid : Int) * (RB32 : Int) ≤ ((RB32 : Int) - 1) * (RB32 : Int) :=
        Int.mul_le_mul_of_nonneg_right hbmid (by native_decide : (0 : Int) ≤ (RB32 : Int))
      have h2 : ((RB32 : Int) - 1) * (RB32 : Int) + (RB32 - 1 : Int) < (RB64 : Int) := by native_decide
      omega
    have hhi_mul : (b.hi : Int) * (RB64 : Int) ≤ 4 * (RB64 : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega : (b.hi : Int) ≤ 4) (by native_decide : (0 : Int) ≤ (RB64 : Int))
    omega

def fipsRxPositiveHi (a : Rx) : Bool :=
  0 < (rxSqrtSpec a).hi && (rxSqrtSpec a).hi < 2 ^ 31

theorem rxSqrtSpec_fips_zero_frac_range :
    (List.range 10495).all (fun k =>
      fipsRxPositiveHi { lo := 0, mid := 0, hi := 6328 + k }) = true := by
  native_decide

theorem rxSqrtSpec_fips_max_frac_range :
    (List.range 10495).all (fun k =>
      fipsRxPositiveHi
        { lo := RB32 - 1, mid := RB32 - 1, hi := 6328 + k }) = true := by
  native_decide

theorem rxSqrtSpec_iter_lower_bound_zero_frac_sample :
    (List.range 10495).all (fun k =>
      decide (2 ^ 58 ≤
        rxSqrtIter 8 (rxShr12 ({ lo := 0, mid := 0, hi := 6328 + k } : Rx).normalize)
          rxSqrtInit)) = true := by
  native_decide

theorem rxSqrtSpec_iter_lower_bound_max_frac_sample :
    (List.range 10495).all (fun k =>
      decide (2 ^ 58 ≤
        rxSqrtIter 8 (rxShr12 ({ lo := RB32 - 1, mid := RB32 - 1, hi := 6328 + k } : Rx).normalize)
          rxSqrtInit)) = true := by
  native_decide

theorem rxSqrtSpec_sample_10000 :
    let a : Rx := { lo := 0, mid := 0, hi := 10000 }
    let d := rxSqrtSpec a
    0 < d.hi ∧ d.hi < 2 ^ 31 := by
  native_decide

theorem rxSqrtSpec_sample_short_boundary :
    let a : Rx := { lo := 0, mid := 0, hi := 6328 }
    let d := rxSqrtSpec a
    0 < d.hi ∧ d.hi < 2 ^ 31 := by
  native_decide

theorem rxUfrac_lt_B64 (a : Rx) : rxUfrac a < RB64 := by
  unfold rxUfrac Rx.normalize
  have hlo : a.lo % RB32 < RB32 := Nat.mod_lt _ (by native_decide)
  have hmid : a.mid % RB32 < RB32 := Nat.mod_lt _ (by native_decide)
  have hlo' : a.lo % RB32 ≤ RB32 - 1 := Nat.le_sub_one_of_lt hlo
  have hmid' : a.mid % RB32 ≤ RB32 - 1 := Nat.le_sub_one_of_lt hmid
  have hmul : (a.mid % RB32) * RB32 ≤ (RB32 - 1) * RB32 :=
    Nat.mul_le_mul_right RB32 hmid'
  have hconst : (RB32 - 1) * RB32 + (RB32 - 1) < RB64 := by native_decide
  exact Nat.lt_of_le_of_lt (Nat.add_le_add hlo' hmul) (by simpa [Nat.add_comm] using hconst)

theorem rxSqrtStep_lt_B64 (b : Rx) (xf : Nat) : rxSqrtStep b xf < RB64 := by
  unfold rxSqrtStep
  exact rxUfrac_lt_B64 (rxMulUfrac (rxHalf (rxSub rxThree (rxMulUfrac b (rxMulUfracUfrac xf xf)))) xf)

theorem rxSqrtIter_lt_B64 (k : Nat) (b : Rx) (xf : Nat) (hxf : xf < RB64) :
    rxSqrtIter k b xf < RB64 := by
  induction k generalizing xf with
  | zero => simpa [rxSqrtIter] using hxf
  | succ k ih =>
      simp [rxSqrtIter]
      exact rxSqrtStep_lt_B64 b (rxSqrtIter k b xf)


theorem rxSqrtInit_lt_B64 : rxSqrtInit < RB64 := by
  unfold rxSqrtInit RB64
  native_decide

theorem rxSqrtSpec_fips_hi_bounds_of_iter_low
    (a : Rx) (haLo : 6328 ≤ a.hi) (haHi : a.hi ≤ 16822)
    (hxlo : 2 ^ 58 ≤ rxSqrtIter 8 (rxShr12 (a.normalize)) rxSqrtInit) :
    0 < (rxSqrtSpec a).hi ∧ (rxSqrtSpec a).hi < 2 ^ 31 := by
  apply rxSqrtSpec_fips_hi_bounds_of_iter_bounds a haLo haHi hxlo
  have : rxSqrtIter 8 (rxShr12 (a.normalize)) rxSqrtInit < RB64 :=
    rxSqrtIter_lt_B64 8 (rxShr12 (a.normalize)) rxSqrtInit rxSqrtInit_lt_B64
  exact this


theorem rxSqrtSpec_iter_lower_bound_half_frac_sample :
    (List.range 10495).all (fun k =>
      decide (2 ^ 58 ≤
        rxSqrtIter 8 (rxShr12 ({ lo := 2 ^ 31, mid := 2 ^ 31, hi := 6328 + k } : Rx).normalize)
          rxSqrtInit)) = true := by
  native_decide

theorem rxSqrtSpec_iter_lower_bound_quarter_frac_sample :
    (List.range 10495).all (fun k =>
      decide (2 ^ 58 ≤
        rxSqrtIter 8 (rxShr12 ({ lo := 2 ^ 30, mid := 2 ^ 30, hi := 6328 + k } : Rx).normalize)
          rxSqrtInit)) = true := by
  native_decide


theorem fdiv_mono_nonneg {a b d : Int} (hd : 0 < d) (ha : 0 ≤ a) (hab : a ≤ b) :
    a.fdiv d ≤ b.fdiv d := by
  cases Int.lt_or_le (b.fdiv d) (a.fdiv d) with
  | inr hle => exact hle
  | inl hlt =>
  have hq : b.fdiv d + 1 ≤ a.fdiv d := by omega
  have hdpos : 0 ≤ d := Int.le_of_lt hd
  have hmul_le : (b.fdiv d + 1) * d ≤ (a.fdiv d) * d :=
    Int.mul_le_mul_of_nonneg_right hq hdpos
  have hfdiv_a : (a.fdiv d) * d ≤ a := by
    have heq : (a.fdiv d) * d = a - a.fmod d := Int.fdiv_mul_self a d
    have hfmod_nn : 0 ≤ a.fmod d := Int.fmod_nonneg_of_pos a hd
    omega
  have hfdiv_b : b < (b.fdiv d + 1) * d := Int.lt_fdiv_add_one_mul_self b hd
  have : b < a := by omega
  omega


theorem newton_dev_sq_int (u : Int) :
    (1 - u) * (1 - u) * (4 - u) = 4 - u * (3 - u) * (3 - u) := by
  simp [Int.mul_sub, Int.sub_mul]
  have h33 : u * 3 * 3 = 9 * u := by
    rw [Int.mul_assoc, show (3 : Int) * 3 = 9 from rfl, Int.mul_comm]
  have h3u : u * 3 * u = u * u * 3 := Int.mul_right_comm u 3 u
  rw [h33, h3u]
  omega


theorem rxMulUfracUfrac_decomp (a b : Nat) :
    ((a * b + 2 ^ 63) / RB64) * RB64 + (a * b + 2 ^ 63) % RB64 = a * b + 2 ^ 63 := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem rxMulUfracUfrac_rem_lt (a b : Nat) :
    (a * b + 2 ^ 63) % RB64 < RB64 :=
  Nat.mod_lt _ (by native_decide)

theorem rxHalf_decomp (x : Int) :
    x.fdiv 2 * 2 + x.fmod 2 = x :=
  Int.fdiv_mul_add_fmod x 2

theorem rxHalf_rem_bounds (x : Int) :
    0 ≤ x.fmod 2 ∧ x.fmod 2 < 2 :=
  ⟨Int.fmod_nonneg_of_pos x (by decide), Int.fmod_lt_of_pos x (by decide)⟩


theorem sq_mono {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have h1 : a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left hab ha
  have h2 : a * b ≤ b * b := Int.mul_le_mul_of_nonneg_right hab (Int.le_trans ha hab)
  exact Int.le_trans h1 h2

theorem newton_interval_lower_left (T u : Int) (hT : 0 < T)
    (hlo : 3 * T ≤ 10 * u) (huT : u ≤ T) :
    6 * T * T * T ≤ 5 * (u * ((3 * T - u) * (3 * T - u))) := by
  have hu0 : 0 ≤ u := by omega
  have hw : 2 * T ≤ 3 * T - u := by omega
  have h2T0 : 0 ≤ 2 * T := by omega
  have hsq := sq_mono h2T0 hw
  have hmul := Int.mul_le_mul_of_nonneg_left hsq hu0
  have hT0 : 0 ≤ T := by omega
  have hpos : 0 ≤ 2 * T * T := Int.mul_nonneg (by omega : 0 ≤ 2 * T) hT0
  have hbasic0 := Int.mul_le_mul_of_nonneg_right hlo hpos
  have hl : (3 * T) * (2 * T * T) = 6 * T * T * T := by ac_rfl
  have hr : (10 * u) * (2 * T * T) = 5 * (u * ((2 * T) * (2 * T))) := by
    have h4 : (2 * T) * (2 * T) = 4 * (T * T) := by
      calc
        (2 * T) * (2 * T) = 2 * (T * (2 * T)) := Int.mul_assoc 2 T (2 * T)
        _ = 2 * ((T * 2) * T) := by rw [← Int.mul_assoc T 2 T]
        _ = 2 * ((2 * T) * T) := by rw [Int.mul_comm T 2]
        _ = 2 * (2 * (T * T)) := by rw [Int.mul_assoc 2 T T]
        _ = (2 * 2) * (T * T) := by rw [← Int.mul_assoc 2 2 (T * T)]
        _ = 4 * (T * T) := by rfl
    rw [h4]
    ac_rfl
  rw [hl, hr] at hbasic0
  have h5 := Int.mul_le_mul_of_nonneg_left hmul (by decide : (0 : Int) ≤ 5)
  exact Int.le_trans hbasic0 h5


theorem two_mul_sq (x : Int) : (2*x)*(2*x) = 4*(x*x) := by
  calc
    (2 * x) * (2 * x) = 2 * (x * (2 * x)) := Int.mul_assoc 2 x (2 * x)
    _ = 2 * ((x * 2) * x) := by rw [← Int.mul_assoc x 2 x]
    _ = 2 * ((2 * x) * x) := by rw [Int.mul_comm x 2]
    _ = 2 * (2 * (x * x)) := by rw [Int.mul_assoc 2 x x]
    _ = (2 * 2) * (x * x) := by rw [← Int.mul_assoc 2 2 (x * x)]
    _ = 4 * (x * x) := by rfl

theorem three_mul_sq (x : Int) : (3*x)*(3*x) = 9*(x*x) := by
  calc
    (3 * x) * (3 * x) = 3 * (x * (3 * x)) := Int.mul_assoc 3 x (3 * x)
    _ = 3 * ((x * 3) * x) := by rw [← Int.mul_assoc x 3 x]
    _ = 3 * ((3 * x) * x) := by rw [Int.mul_comm x 3]
    _ = 3 * (3 * (x * x)) := by rw [Int.mul_assoc 3 x x]
    _ = (3 * 3) * (x * x) := by rw [← Int.mul_assoc 3 3 (x * x)]
    _ = 9 * (x * x) := by rfl

-- canonical: T2 := T*T, T3 := (T*T)*T, W2 := (3T-u)*(3T-u), UW2 := u*W2
theorem lowerB (T u : Int) (hT : 0 < T) (huT : T ≤ u) (hu15 : 2*u ≤ 3*T) :
    30*(T*T*T) ≤ 25*(u*((3*T-u)*(3*T-u))) := by
  have hT0 : 0 ≤ T := by omega
  have hw0 : 0 ≤ 3*T - u := by omega
  have hw15 : 3*T ≤ 2*(3*T - u) := by omega
  have hsq := sq_mono (by omega : 0 ≤ 3*T) hw15
  have hsq' : 9*(T*T) ≤ 4*((3*T-u)*(3*T-u)) := by
    have e1 : (3*T)*(3*T) = 9*(T*T) := three_mul_sq T
    have e2 : (2*(3*T-u))*(2*(3*T-u)) = 4*((3*T-u)*(3*T-u)) := two_mul_sq (3*T-u)
    rw [e1, e2] at hsq
    exact hsq
  have hTmul := Int.mul_le_mul_of_nonneg_right hsq' hT0
  have hTmul' : 9*(T*T*T) ≤ 4*(T*((3*T-u)*(3*T-u))) := by
    have e1 : 9*(T*T) * T = 9*(T*T*T) := by rw [Int.mul_assoc 9 (T*T) T]
    have e2 : 4*((3*T-u)*(3*T-u)) * T = 4*(T*((3*T-u)*(3*T-u))) := by
      rw [Int.mul_assoc 4 ((3*T-u)*(3*T-u)) T]
      rw [Int.mul_comm ((3*T-u)*(3*T-u)) T]
    rw [e1, e2] at hTmul
    exact hTmul
  have hw2 : 0 ≤ (3*T-u)*(3*T-u) := Int.mul_nonneg hw0 hw0
  have humul : T*((3*T-u)*(3*T-u)) ≤ u*((3*T-u)*(3*T-u)) :=
    Int.mul_le_mul_of_nonneg_right huT hw2
  have h4 : 4*(T*((3*T-u)*(3*T-u))) ≤ 4*(u*((3*T-u)*(3*T-u))) :=
    Int.mul_le_mul_of_nonneg_left humul (by decide : (0:Int) ≤ 4)
  have hchain : 9*(T*T*T) ≤ 4*(u*((3*T-u)*(3*T-u))) :=
    Int.le_trans hTmul' h4
  have h25 : 25*(9*(T*T*T)) ≤ 25*(4*(u*((3*T-u)*(3*T-u)))) :=
    Int.mul_le_mul_of_nonneg_left hchain (by decide : (0:Int) ≤ 25)
  have h25' : 225*(T*T*T) ≤ 100*(u*((3*T-u)*(3*T-u))) := by
    have l : 25*(9*(T*T*T)) = 225*(T*T*T) := by omega
    have r : 25*(4*(u*((3*T-u)*(3*T-u)))) = 100*(u*((3*T-u)*(3*T-u))) := by omega
    rw [l, r] at h25
    exact h25
  have ht3 : 0 ≤ T*T*T := Int.mul_nonneg (Int.mul_nonneg hT0 hT0) hT0
  have h120 : 120*(T*T*T) ≤ 225*(T*T*T) := by
    exact Int.mul_le_mul_of_nonneg_right (by decide : (120:Int) ≤ 225) ht3
  have hfinal : 120*(T*T*T) ≤ 100*(u*((3*T-u)*(3*T-u))) :=
    Int.le_trans h120 h25'
  omega

theorem four_mul_sq (x : Int) : (4*x)*(4*x) = 16*(x*x) := by
  have h := two_mul_sq (2*x)
  have e1 : 4*x = 2*(2*x) := by omega
  rw [e1, h, two_mul_sq x]
  omega

theorem lowerC (T u : Int) (hT : 0 < T) (hu15 : 3*T ≤ 2*u) (hu2 : u ≤ 2*T) :
    30*(T*T*T) ≤ 25*(u*((3*T-u)*(3*T-u))) := by
  have hT0 : 0 ≤ T := by omega
  have hu0 : 0 ≤ u := by omega
  have hw0 : 0 ≤ 3*T - u := by omega
  have hwT : T ≤ 3*T - u := by omega
  have hsq : T*T ≤ (3*T-u)*(3*T-u) := sq_mono hT0 hwT
  have hw2 : 0 ≤ (3*T-u)*(3*T-u) := Int.mul_nonneg hw0 hw0
  have h2u : 3*T ≤ 2*u := hu15
  -- multiply h2u by w^2: 3T*w2 ≤ 2u*w2
  have h1 := Int.mul_le_mul_of_nonneg_right h2u hw2
  -- 3T*w2 = 3*(T*w2); and c*T*T
  have h3 : 3*T*(T*T) ≤ 3*T*((3*T-u)*(3*T-u)) :=
    Int.mul_le_mul_of_nonneg_left hsq (by omega : 0 ≤ 3*T)
  have h4 : 3*T*((3*T-u)*(3*T-u)) ≤ 2*u*((3*T-u)*(3*T-u)) := h1
  have hchain : 3*(T*T*T) ≤ 2*(u*((3*T-u)*(3*T-u))) := by
    have ha : 3*T*(T*T) = 3*(T*T*T) := by ac_rfl
    have hc : 2*u*((3*T-u)*(3*T-u)) = 2*(u*((3*T-u)*(3*T-u))) := by ac_rfl
    have hh1 : 3*(T*T*T) ≤ 3*T*((3*T-u)*(3*T-u)) := by rw [← ha]; exact h3
    have hh2 : 3*T*((3*T-u)*(3*T-u)) ≤ 2*(u*((3*T-u)*(3*T-u))) := by rw [← hc]; exact h4
    exact Int.le_trans hh1 hh2
  have h75 : 75*(T*T*T) ≤ 50*(u*((3*T-u)*(3*T-u))) := by
    have := Int.mul_le_mul_of_nonneg_left hchain (by decide : (0:Int) ≤ 25)
    have l : 25*(3*(T*T*T)) = 75*(T*T*T) := by omega
    have r : 25*(2*(u*((3*T-u)*(3*T-u)))) = 50*(u*((3*T-u)*(3*T-u))) := by omega
    rw [l, r] at this
    exact this
  have ht3 : 0 ≤ T*T*T := Int.mul_nonneg (Int.mul_nonneg hT0 hT0) hT0
  have h60 : 60*(T*T*T) ≤ 75*(T*T*T) :=
    Int.mul_le_mul_of_nonneg_right (by decide : (60:Int) ≤ 75) ht3
  have hfin : 60*(T*T*T) ≤ 50*(u*((3*T-u)*(3*T-u))) := Int.le_trans h60 h75
  omega


theorem mul_sq_scale (k x : Int) : (k*x)*(k*x) = (k*k)*(x*x) := by
  calc
    (k*x)*(k*x) = k*(x*(k*x)) := Int.mul_assoc k x (k*x)
    _ = k*((x*k)*x) := by rw [← Int.mul_assoc x k x]
    _ = k*((k*x)*x) := by rw [Int.mul_comm x k]
    _ = k*(k*(x*x)) := by rw [Int.mul_assoc k x x]
    _ = (k*k)*(x*x) := by rw [← Int.mul_assoc k k (x*x)]

theorem lowerD (T u : Int) (hT : 0 < T) (hu2 : 2*T < u) (hhi : 10*u ≤ 22*T) :
    30*(T*T*T) ≤ 25*(u*((3*T-u)*(3*T-u))) := by
  have hT0 : 0 ≤ T := by omega
  have hu0 : 0 ≤ u := by omega
  have hw0 : 0 ≤ 3*T - u := by omega
  have hw45 : 4*T ≤ 5*(3*T-u) := by omega
  have hsq := sq_mono (by omega : 0 ≤ 4*T) hw45
  have hsq' : 16*(T*T) ≤ 25*((3*T-u)*(3*T-u)) := by
    have e1 : (4*T)*(4*T) = 16*(T*T) := by
      rw [mul_sq_scale 4 T]; omega
    have e2 : (5*(3*T-u))*(5*(3*T-u)) = 25*((3*T-u)*(3*T-u)) := by
      rw [mul_sq_scale 5 (3*T-u)]; omega
    rw [e1, e2] at hsq
    exact hsq
  -- multiply hsq' by 2T: 32 T*(T*T) ≤ 50 T*w2
  have hm := Int.mul_le_mul_of_nonneg_right hsq' (by omega : 0 ≤ 2*T)
  -- 25 u w2 ≥ 25*(2T)*w2 = 50 T w2
  have hw2 : 0 ≤ (3*T-u)*(3*T-u) := Int.mul_nonneg hw0 hw0
  have hu2le : 2*T ≤ u := by omega
  have hu2m : 2*T*((3*T-u)*(3*T-u)) ≤ u*((3*T-u)*(3*T-u)) :=
    Int.mul_le_mul_of_nonneg_right hu2le hw2
  -- chain: 32 T^3 ≤ 50 T w2 ≤ 25 u w2
  have hleft : 16*(T*T) * (2*T) = 32*(T*T*T) := by
    rw [Int.mul_assoc 16 (T*T) (2*T)]
    -- 16*((T*T)*(2T)) = 32*(T*T*T)
    have e : (T*T)*(2*T) = 2*(T*T*T) := by ac_rfl
    rw [e]
    omega
  have hright : 25*((3*T-u)*(3*T-u)) * (2*T) = 50*(T*((3*T-u)*(3*T-u))) := by
    rw [Int.mul_assoc 25 ((3*T-u)*(3*T-u)) (2*T)]
    have e : ((3*T-u)*(3*T-u))*(2*T) = 2*(T*((3*T-u)*(3*T-u))) := by ac_rfl
    rw [e]
    omega
  rw [hleft, hright] at hm
  -- hm : 32 TTT ≤ 50 T w2
  have humul := Int.mul_le_mul_of_nonneg_left hu2m (by decide : (0:Int) ≤ 25)
  -- 25*(2T w2) ≤25*(u w2)
  have hul : 25*(2*T*((3*T-u)*(3*T-u))) = 50*(T*((3*T-u)*(3*T-u))) := by
    have e : 25*(2*T*((3*T-u)*(3*T-u))) = 25*(2*(T*((3*T-u)*(3*T-u)))) := by ac_rfl
    rw [e]; omega
  have hur : 25*(u*((3*T-u)*(3*T-u))) = 25*(u*((3*T-u)*(3*T-u))) := rfl
  rw [hul] at humul
  have hchain : 32*(T*T*T) ≤ 25*(u*((3*T-u)*(3*T-u))) := Int.le_trans hm humul
  have ht3 : 0 ≤ T*T*T := Int.mul_nonneg (Int.mul_nonneg hT0 hT0) hT0
  have h30 : 30*(T*T*T) ≤ 32*(T*T*T) :=
    Int.mul_le_mul_of_nonneg_right (by decide : (30:Int) ≤ 32) ht3
  exact Int.le_trans h30 hchain

theorem upperU1 (T u : Int) (hT : 0 < T) (hlo : 3*T ≤ 10*u) (huT : u ≤ T) :
    5*(u*((3*T-u)*(3*T-u))) ≤ 44*(T*T*T) := by
  have hT0 : 0 ≤ T := by omega
  have hu0 : 0 ≤ u := by omega
  have hw0 : 0 ≤ 3*T - u := by omega
  -- 4w ≤ 11T
  have hw11 : 4*(3*T-u) ≤ 11*T := by omega
  have hsq := sq_mono (by omega : 0 ≤ 4*(3*T-u)) hw11
  -- hsq: (4w)*(4w) ≤ (11T)*(11T) -> 16w^2 ≤121T^2
  have hsq' : 16*((3*T-u)*(3*T-u)) ≤ 121*(T*T) := by
    have e1 : (4*(3*T-u))*(4*(3*T-u)) = 16*((3*T-u)*(3*T-u)) := by
      rw [mul_sq_scale 4 (3*T-u)]; omega
    have e2 : (11*T)*(11*T) = 121*(T*T) := by
      rw [mul_sq_scale 11 T]; omega
    rw [e1, e2] at hsq
    exact hsq
  -- multiply by T: 16 T w^2 ≤121 T^3
  have hTm := Int.mul_le_mul_of_nonneg_right hsq' hT0
  have hTm' : 16*(T*((3*T-u)*(3*T-u))) ≤ 121*(T*T*T) := by
    have e1 : 16*((3*T-u)*(3*T-u)) * T = 16*(T*((3*T-u)*(3*T-u))) := by
      rw [Int.mul_assoc 16 ((3*T-u)*(3*T-u)) T]
      rw [Int.mul_comm ((3*T-u)*(3*T-u)) T]
    have e2 : 121*(T*T) * T = 121*(T*T*T) := by
      rw [Int.mul_assoc 121 (T*T) T]
    rw [e1, e2] at hTm
    exact hTm
  -- u ≤ T -> u*w^2 ≤ T*w^2
  have hw2 : 0 ≤ (3*T-u)*(3*T-u) := Int.mul_nonneg hw0 hw0
  have hum := Int.mul_le_mul_of_nonneg_right huT hw2
  -- 5 u w^2 ≤ 5 T w^2; combine with 16 T w^2 ≤121 T^3 -> 80 T w^2 ≤605 T^3; 80 u w^2 ≤ 80 T w^2 ≤605 T^3 ≤704 T^3 =16*44 T^3
  have h5 := Int.mul_le_mul_of_nonneg_left hum (by decide : (0:Int) ≤ 5)
  have h5' : 5*(u*((3*T-u)*(3*T-u))) ≤ 5*(T*((3*T-u)*(3*T-u))) := h5
  have h16 := Int.mul_le_mul_of_nonneg_left h5' (by decide : (0:Int) ≤ 16)
  have h16' : 16*(5*(u*((3*T-u)*(3*T-u)))) ≤ 16*(5*(T*((3*T-u)*(3*T-u)))) := h16
  have h16l : 16*(5*(u*((3*T-u)*(3*T-u)))) = 80*(u*((3*T-u)*(3*T-u))) := by omega
  have h16r : 16*(5*(T*((3*T-u)*(3*T-u)))) = 80*(T*((3*T-u)*(3*T-u))) := by omega
  rw [h16l, h16r] at h16'
  -- from hTm': 16 T w2 ≤121 T3 -> multiply 5: 80 T w2 ≤605 T3
  have hTm5 := Int.mul_le_mul_of_nonneg_left hTm' (by decide : (0:Int) ≤ 5)
  have hTm5l : 5*(16*(T*((3*T-u)*(3*T-u)))) = 80*(T*((3*T-u)*(3*T-u))) := by omega
  have hTm5r : 5*(121*(T*T*T)) = 605*(T*T*T) := by omega
  rw [hTm5l, hTm5r] at hTm5
  have hchain : 80*(u*((3*T-u)*(3*T-u))) ≤ 605*(T*T*T) :=
    Int.le_trans h16' hTm5
  have ht3 : 0 ≤ T*T*T := Int.mul_nonneg (Int.mul_nonneg hT0 hT0) hT0
  have h605 : 605*(T*T*T) ≤ 704*(T*T*T) :=
    Int.mul_le_mul_of_nonneg_right (by decide : (605:Int) ≤ 704) ht3
  have hfin : 80*(u*((3*T-u)*(3*T-u))) ≤ 704*(T*T*T) := Int.le_trans hchain h605
  -- goal 5uw2 ≤44T3  <=> 80uw2 ≤704T3
  omega

theorem upperU2 (T u : Int) (hT : 0 < T) (huT : T ≤ u) (hhi : 10*u ≤ 22*T) :
    5*(u*((3*T-u)*(3*T-u))) ≤ 44*(T*T*T) := by
  have hT0 : 0 ≤ T := by omega
  have hw0 : 0 ≤ 3*T - u := by omega
  have hw2T : 3*T - u ≤ 2*T := by omega
  have hw2 : (3*T-u)*(3*T-u) ≤ 4*(T*T) := by
    have hsq := sq_mono hw0 hw2T
    have e : (2*T)*(2*T) = 4*(T*T) := by rw [mul_sq_scale 2 T]; omega
    rw [e] at hsq
    exact hsq
  -- 5u ≤11T
  have h5u : 5*u ≤ 11*T := by omega
  have hw2nn : 0 ≤ (3*T-u)*(3*T-u) := Int.mul_nonneg hw0 hw0
  -- multiply hw2 by (5u)? Instead: 5u*w2 ≤11T*w2 ≤11T*4T2=44 T3
  have hstep1 : (5*u)*((3*T-u)*(3*T-u)) ≤ (11*T)*((3*T-u)*(3*T-u)) :=
    Int.mul_le_mul_of_nonneg_right h5u hw2nn
  have hstep2 : (11*T)*((3*T-u)*(3*T-u)) ≤ (11*T)*(4*(T*T)) :=
    Int.mul_le_mul_of_nonneg_left hw2 (by omega : 0 ≤ 11*T)
  have hchain : (5*u)*((3*T-u)*(3*T-u)) ≤ 44*(T*T*T) := by
    have hR : (11*T)*(4*(T*T)) = 44*(T*T*T) := by
      ac_rfl
    exact Int.le_trans hstep1 (by rw [← hR]; exact hstep2)
  have hL : (5*u)*((3*T-u)*(3*T-u)) = 5*(u*((3*T-u)*(3*T-u))) := by ac_rfl
  rw [← hL]
  exact hchain

theorem lowerA (T u : Int) (hT : 0 < T) (hlo : 3*T ≤ 10*u) (huT : u ≤ T) :
    6*(T*T*T) ≤ 5*(u*((3*T-u)*(3*T-u))) := by
  have hT0 : 0 ≤ T := by omega
  have hu0 : 0 ≤ u := by omega
  have hw : 2*T ≤ 3*T - u := by omega
  have h2T0 : 0 ≤ 2*T := by omega
  have hsq := sq_mono h2T0 hw
  have hsq4 : 4*(T*T) ≤ (3*T-u)*(3*T-u) := by
    rw [mul_sq_scale 2 T] at hsq
    exact hsq
  have humul : u*(4*(T*T)) ≤ u*((3*T-u)*(3*T-u)) :=
    Int.mul_le_mul_of_nonneg_left hsq4 hu0
  have hT2nn : 0 ≤ T*T := Int.mul_nonneg hT0 hT0
  have h2T2nn : 0 ≤ 2*(T*T) := Int.mul_nonneg (by decide : (0:Int) ≤ 2) hT2nn
  have hm := Int.mul_le_mul_of_nonneg_right hlo h2T2nn
  have hl : 3*T*(2*(T*T)) = 6*(T*T*T) := by ac_rfl
  have hr : 10*u*(2*(T*T)) = 5*(u*(4*(T*T))) := by
    have e1 : 10*u*(2*(T*T)) = 20*(u*(T*T)) := by ac_rfl
    have e2 : 5*(u*(4*(T*T))) = 20*(u*(T*T)) := by ac_rfl
    rw [e1, e2]
  rw [hl, hr] at hm
  have h5 := Int.mul_le_mul_of_nonneg_left humul (by decide : (0:Int) ≤ 5)
  exact Int.le_trans hm h5

theorem newton_interval_int (T u : Int) (hT : 0 < T)
    (hlo : 3*T ≤ 10*u) (hhi : 10*u ≤ 22*T) :
    6*(T*T*T) ≤ 5*(u*((3*T-u)*(3*T-u))) ∧
      5*(u*((3*T-u)*(3*T-u))) ≤ 44*(T*T*T) := by
  constructor
  · by_cases huT : u ≤ T
    · exact lowerA T u hT hlo huT
    · have hTu : T ≤ u := by omega
      by_cases hu15 : 2*u ≤ 3*T
      · have h := lowerB T u hT hTu hu15
        omega
      · have hu15' : 3*T ≤ 2*u := by omega
        by_cases hu2 : u ≤ 2*T
        · have h := lowerC T u hT hu15' hu2
          omega
        · have hu2' : 2*T < u := by omega
          have h := lowerD T u hT hu2' hhi
          omega
  · by_cases huT : u ≤ T
    · exact upperU1 T u hT hlo huT
    · have hTu : T ≤ u := by omega
      exact upperU2 T u hT hTu hhi

theorem rxMulUfracUfrac_eq_div {a b : Nat} (ha : a < RB64) (hb : b < RB64) :
    rxMulUfracUfrac a b = (a * b + 2 ^ 63) / RB64 := by
  unfold rxMulUfracUfrac
  apply Nat.mod_eq_of_lt
  have ha' : a ≤ RB64 - 1 := Nat.le_sub_one_of_lt ha
  have hb' : b ≤ RB64 - 1 := Nat.le_sub_one_of_lt hb
  have hprod : a * b ≤ (RB64 - 1) * (RB64 - 1) := Nat.mul_le_mul ha' hb'
  have hbig : (RB64 - 1) * (RB64 - 1) + 2 ^ 63 < RB64 * RB64 := by native_decide
  have hlt : a * b + 2 ^ 63 < RB64 * RB64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hprod _) hbig
  exact Nat.div_lt_of_lt_mul hlt


theorem limb_decode (u : Nat) (hu : u < RB96) :
    rxToSigned { lo := u % RB32, mid := (u / RB32) % RB32, hi := (u / RB64) % RB32 } =
      if u < 2^95 then (u : Int) else (u : Int) - 2^96 := by
  have hRB64eq : RB64 = RB32 * RB32 := by native_decide
  have hRB32pos : 0 < RB32 := by native_decide
  have hRB64pos : 0 < RB64 := by native_decide
  let Q := u / RB64
  let r := u % RB64
  have hrlt : r < RB64 := Nat.mod_lt _ hRB64pos
  have hdecomp : RB64 * Q + r = u := Nat.div_add_mod u RB64
  have hdecomp' : Q * RB64 + r = u := by
    rw [Nat.mul_comm Q RB64]; exact hdecomp
  have hQlt : Q < RB32 := by
    show u / RB64 < RB32
    rw [Nat.div_lt_iff_lt_mul hRB64pos]
    have : RB32 * RB64 = RB96 := by native_decide
    rw [this]; exact hu
  have hmideq : (u / RB32) % RB32 = r / RB32 := by
    have hstep : u / RB32 = RB32 * Q + r / RB32 := by
      rw [← hdecomp, hRB64eq, Nat.mul_assoc RB32 RB32 Q]
      exact Nat.mul_add_div hRB32pos (RB32 * Q) r
    rw [hstep, Nat.mul_add_mod_self_left RB32 Q (r / RB32)]
    apply Nat.mod_eq_of_lt
    exact (Nat.div_lt_iff_lt_mul hRB32pos).mpr (by rw [Nat.mul_comm]; exact hrlt)
  have hhieq : (u / RB64) % RB32 = Q := by
    show (u / RB64) % RB32 = u / RB64
    exact Nat.mod_eq_of_lt hQlt
  have hlineq : Q < 2^31 ↔ u < 2^95 := by
    constructor
    · intro h
      have hQle : Q ≤ 2^31 - 1 := by omega
      have hrle : r ≤ RB64 - 1 := Nat.le_sub_one_of_lt hrlt
      have hle : Q * RB64 + r ≤ (2^31 - 1) * RB64 + (RB64 - 1) :=
        Nat.add_le_add (Nat.mul_le_mul_right RB64 hQle) hrle
      have hconst : (2^31 - 1) * RB64 + (RB64 - 1) = 2^95 - 1 := by native_decide
      have hlt : Q * RB64 + r < 2^95 := by omega
      have h3 : u = Q * RB64 + r := hdecomp'.symm
      omega
    · intro h
      rw [show Q = u / RB64 from rfl, Nat.div_lt_iff_lt_mul hRB64pos]
      have : 2^31 * RB64 = 2^95 := by native_decide
      rw [this]; exact h
  have hsum : (r / RB32) * RB32 + r % RB32 = r := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod r RB32
  have hsumI : (((r / RB32 : Nat)) : Int) * (RB32 : Int) + ((r % RB32 : Nat) : Int) = (r : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_add, hsum]
  have hlomod : u % RB32 = r % RB32 := by
    have hdvd : RB32 ∣ RB64 := ⟨RB32, by native_decide⟩
    exact (Nat.mod_mod_of_dvd u hdvd).symm
  unfold rxToSigned
  dsimp only
  rw [hmideq, hhieq, hlomod]
  by_cases hQ31 : Q < 2^31
  · have hu95 : u < 2^95 := hlineq.mp hQ31
    rw [if_pos hQ31, if_pos hu95]
    have h1 : (Q : Int) * (RB64 : Int) + (((r / RB32 : Nat) : Int) * (RB32 : Int) + ((r % RB32 : Nat) : Int))
        = ((Q * RB64 + r : Nat) : Int) := by
      rw [hsumI, ← Int.natCast_mul, ← Int.natCast_add]
    rw [Int.add_assoc, h1, hdecomp']
  · have hu95 : ¬ u < 2^95 := fun h => hQ31 (hlineq.mpr h)
    rw [if_neg hQ31, if_neg hu95]
    have h2 : ((Q : Int) - (RB32 : Int)) * (RB64 : Int) = (Q : Int)*(RB64 : Int) - (2^96 : Int) := by
      have hc : (RB32 : Int) * (RB64 : Int) = 2^96 := by native_decide
      rw [Int.sub_mul, hc]
    have h1 : (Q : Int) * (RB64 : Int) + (((r / RB32 : Nat) : Int) * (RB32 : Int) + ((r % RB32 : Nat) : Int))
        = ((Q * RB64 + r : Nat) : Int) := by
      rw [hsumI, ← Int.natCast_mul, ← Int.natCast_add]
    rw [h2]
    have hreg : (Q : Int)*(RB64 : Int) - (2^96 : Int) + ((r / RB32 : Nat) : Int)*(RB32 : Int) + ((r % RB32 : Nat) : Int)
        = ((Q : Int)*(RB64 : Int) + (((r / RB32 : Nat) : Int)*(RB32 : Int) + ((r % RB32 : Nat) : Int))) - (2^96 : Int) := by omega
    rw [hreg, h1]
    have huI : ((u : Nat) : Int) = ((Q * RB64 + r : Nat) : Int) := by rw [hdecomp']
    rw [huI]


theorem rxOfSigned_limbs (x : Int) :
    (rxOfSigned x).lo = (x % (RB96 : Int)).toNat % RB32 ∧
    (rxOfSigned x).mid = ((x % (RB96 : Int)).toNat / RB32) % RB32 ∧
    (rxOfSigned x).hi = ((x % (RB96 : Int)).toNat / RB64) % RB32 := by
  unfold rxOfSigned
  exact ⟨rfl, rfl, rfl⟩

theorem rxOfSigned_normalize (x : Int) :
    (rxOfSigned x).normalize = rxOfSigned x := by
  unfold rxOfSigned Rx.normalize
  dsimp only
  -- limbs already < RB32 so mod RB32 is identity
  have h1 : ((x % (RB96 : Int)).toNat % RB32) % RB32 = (x % (RB96 : Int)).toNat % RB32 := Nat.mod_mod _ _
  have h2 : (((x % (RB96 : Int)).toNat / RB32) % RB32) % RB32 = ((x % (RB96 : Int)).toNat / RB32) % RB32 := Nat.mod_mod _ _
  have h3 : (((x % (RB96 : Int)).toNat / RB64) % RB32) % RB32 = ((x % (RB96 : Int)).toNat / RB64) % RB32 := Nat.mod_mod _ _
  simp [h1, h2, h3]

theorem rxToSigned_rxOfSigned_of_range (x : Int)
    (hlo : -(2^95) ≤ x) (hhi : x < 2^95) :
    rxToSigned ((rxOfSigned x).normalize) = x := by
  rw [rxOfSigned_normalize]
  let M : Int := 2^96
  have hM : M = 2^96 := rfl
  have hMpos : (0 : Int) < M := by rw [hM]; native_decide
  have hRB96 : RB96 = 2^96 := rfl
  have h0 : 0 ≤ x % M := Int.emod_nonneg x (by rw [hM]; decide)
  have hu_lt96 : (x % M).toNat < 2^96 := by
    have hlt : x % M < (2^96 : Int) := by rw [← hM]; exact Int.emod_lt_of_pos x hMpos
    omega
  have hu_lt : (x % M).toNat < RB96 := by rw [hRB96]; exact hu_lt96
  have hdecode := limb_decode (x % M).toNat hu_lt
  have hRx : rxOfSigned x = { lo := (x % M).toNat % RB32, mid := ((x % M).toNat / RB32) % RB32, hi := ((x % M).toNat / RB64) % RB32 } := by
    unfold rxOfSigned
    dsimp only
    norm_cast
  rw [hRx, hdecode]
  by_cases hx : 0 ≤ x
  · have hmod : x % M = x := by
      apply Int.emod_eq_of_lt hx
      rw [hM]; omega
    have hto : ((x % M).toNat : Int) = x := by
      rw [hmod]; exact Int.toNat_of_nonneg hx
    have hltu : (x % M).toNat < 2^95 :=
      (Int.toNat_lt (z := x % M) (n := 2^95) h0).mpr (by rw [hmod]; omega)
    rw [if_pos hltu, hto]
  · have hxneg : x < 0 := by omega
    have hmod : x % M = x + M := by
      have h0' : 0 ≤ x + M := by omega
      have hlt' : x + M < M := by omega
      have hshift : (x + M) % M = x % M := by
        have := Int.add_mul_emod_self_left x M 1
        simp only [Int.mul_one] at this
        exact this
      rw [← hshift]
      exact Int.emod_eq_of_lt h0' hlt'
    have hto : ((x % M).toNat : Int) = x + M := by
      rw [hmod]; exact Int.toNat_of_nonneg (by omega)
    have hge : ((2^95 : Nat) : Int) ≤ ((x % M).toNat : Int) := by
      rw [hto]; omega
    have hgeu : 2^95 ≤ (x % M).toNat := by omega
    rw [if_neg (by omega : ¬ (x % M).toNat < 2^95), hto]
    omega


theorem rxToSigned_rxThree : rxToSigned rxThree.normalize = 3 * (RB64 : Int) := by
  native_decide

theorem rxSub_toSigned (a b : Rx)
    (hlo : -(2 ^ 95) ≤ rxToSigned a.normalize - rxToSigned b.normalize)
    (hhi : rxToSigned a.normalize - rxToSigned b.normalize < 2 ^ 95) :
    rxToSigned ((rxSub a b).normalize) =
      rxToSigned a.normalize - rxToSigned b.normalize := by
  unfold rxSub
  exact rxToSigned_rxOfSigned_of_range _ hlo hhi

theorem rxHalf_toSigned (a : Rx)
    (hlo : -(2 ^ 95) ≤ Int.fdiv (rxToSigned a.normalize) 2)
    (hhi : Int.fdiv (rxToSigned a.normalize) 2 < 2 ^ 95) :
    rxToSigned ((rxHalf a).normalize) = Int.fdiv (rxToSigned a.normalize) 2 := by
  unfold rxHalf
  exact rxToSigned_rxOfSigned_of_range _ hlo hhi

theorem rxMulUfrac_toSigned (a : Rx) (b : Nat)
    (hlo : -(2 ^ 95) ≤ Int.fdiv (rxToSigned a.normalize * (b : Int) + 2 ^ 63) (RB64 : Int))
    (hhi : Int.fdiv (rxToSigned a.normalize * (b : Int) + 2 ^ 63) (RB64 : Int) < 2 ^ 95) :
    rxToSigned ((rxMulUfrac a b).normalize) =
      Int.fdiv (rxToSigned a.normalize * (b : Int) + 2 ^ 63) (RB64 : Int) := by
  unfold rxMulUfrac
  exact rxToSigned_rxOfSigned_of_range _ hlo hhi

theorem mod64_decomp (u : Nat) :
    u % RB32 + (u / RB32 % RB32) * RB32 = u % RB64 := by
  have hRB32pos : 0 < RB32 := by native_decide
  have hRB64eq : RB64 = RB32 * RB32 := by native_decide
  let q := u / RB64
  let s := u % RB64
  have hslt : s < RB64 := Nat.mod_lt _ (by native_decide)
  have hdecomp : RB64 * q + s = u := by
      dsimp [q, s]; exact Nat.div_add_mod u RB64
  have hdiv : u / RB32 = RB32 * q + s / RB32 := by
      rw [← hdecomp, hRB64eq]
      rw [Nat.mul_assoc RB32 RB32 q]
      exact Nat.mul_add_div hRB32pos (RB32*q) s
  have hmod32 : u % RB32 = s % RB32 := by
      rw [← hdecomp, hRB64eq]
      rw [Nat.mul_assoc RB32 RB32 q]
      exact Nat.mul_add_mod_self_left RB32 (RB32*q) s
  have hmid : u / RB32 % RB32 = s / RB32 := by
      rw [hdiv, Nat.mul_add_mod_self_left RB32 q (s/RB32)]
      apply Nat.mod_eq_of_lt
      exact (Nat.div_lt_iff_lt_mul hRB32pos).mpr (by rw [Nat.mul_comm]; exact hslt)
  rw [hmod32, hmid]
  change s % RB32 + s / RB32 * RB32 = s
  have hsum : s / RB32 * RB32 + s % RB32 = s := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod s RB32
  omega

theorem rxUfrac_rxOfSigned_of_range (x : Int) (h0 : 0 ≤ x) (hlt : x < 2^96) :
    rxUfrac (rxOfSigned x) = x.toNat % RB64 := by
  have hRB96 : (RB96 : Int) = 2^96 := by native_decide
  have hmod : x % (RB96 : Int) = x := Int.emod_eq_of_lt h0 (by rw [hRB96]; exact hlt)
  have hu : (x % (RB96 : Int)).toNat = x.toNat := by rw [hmod]
  unfold rxOfSigned rxUfrac Rx.normalize
  dsimp only
  rw [hu]
  rw [Nat.mod_mod, Nat.mod_mod]
  exact mod64_decomp x.toNat


theorem rxMulUfrac_rxUfrac (a : Rx) (b : Nat)
    (h0 : 0 ≤ Int.fdiv (rxToSigned a.normalize * (b : Int) + 2 ^ 63) (RB64 : Int))
    (hhi : Int.fdiv (rxToSigned a.normalize * (b : Int) + 2 ^ 63) (RB64 : Int) < 2 ^ 96) :
    rxUfrac (rxMulUfrac a b) =
      (Int.fdiv (rxToSigned a.normalize * (b : Int) + 2 ^ 63) (RB64 : Int)).toNat % RB64 := by
  unfold rxMulUfrac
  exact rxUfrac_rxOfSigned_of_range _ h0 hhi


theorem fdiv_mul_bounds (a : Int) {d : Int} (hd : 0 < d) :
    a - d < (a.fdiv d) * d ∧ (a.fdiv d) * d ≤ a := by
  have h := Int.fdiv_mul_add_fmod a d
  have hn := Int.fmod_nonneg_of_pos a hd
  have hl := Int.fmod_lt_of_pos a hd
  constructor <;> omega

theorem rxSqrtStep_eq (b : Rx) (xf : Nat) :
    rxSqrtStep b xf =
      rxUfrac (rxMulUfrac (rxHalf (rxSub rxThree
        (rxMulUfrac b (rxMulUfracUfrac xf xf)))) xf) := by
  unfold rxSqrtStep
  dsimp only


theorem rxUfrac_rxOfSigned_of_lt (x : Int) (h0 : 0 ≤ x) (hlt : x < RB64) :
    rxUfrac (rxOfSigned x) = x.toNat := by
  have hhi : x < 2 ^ 96 := by
    have : (RB64 : Int) < 2 ^ 96 := by native_decide
    omega
  rw [rxUfrac_rxOfSigned_of_range x h0 hhi]
  apply Nat.mod_eq_of_lt
  omega

theorem rxMulUfrac_rxUfrac_of_lt (a : Rx) (b : Nat)
    (h0 : 0 ≤ Int.fdiv (rxToSigned a.normalize * (b : Int) + 2 ^ 63) (RB64 : Int))
    (hlt : Int.fdiv (rxToSigned a.normalize * (b : Int) + 2 ^ 63) (RB64 : Int) < RB64) :
    rxUfrac (rxMulUfrac a b) =
      (Int.fdiv (rxToSigned a.normalize * (b : Int) + 2 ^ 63) (RB64 : Int)).toNat := by
  have hhi : Int.fdiv (rxToSigned a.normalize * (b : Int) + 2 ^ 63) (RB64 : Int) < 2 ^ 96 := by
    have : (RB64 : Int) < 2 ^ 96 := by native_decide
    omega
  rw [rxMulUfrac_rxUfrac a b h0 hhi]
  apply Nat.mod_eq_of_lt
  omega


def rxStepYf (xf : Nat) : Nat := (xf * xf + 2^63) / RB64

def rxStepQ1 (b : Rx) (xf : Nat) : Int :=
  Int.fdiv (rxToSigned b.normalize * (rxStepYf xf : Int) + 2^63) (RB64 : Int)

def rxStepY2 (b : Rx) (xf : Nat) : Int := 3 * (RB64 : Int) - rxStepQ1 b xf

def rxStepQ3 (b : Rx) (xf : Nat) : Int := Int.fdiv (rxStepY2 b xf) 2

def rxStepQ4 (b : Rx) (xf : Nat) : Int :=
  Int.fdiv (rxStepQ3 b xf * (xf : Int) + 2^63) (RB64 : Int)

theorem rxSqrtStep_decomp (b : Rx) (xf : Nat) (hxf : xf < RB64)
    (h1lo : -(2^95) ≤ rxStepQ1 b xf) (h1hi : rxStepQ1 b xf < 2^95)
    (h2lo : -(2^95) ≤ rxStepY2 b xf) (h2hi : rxStepY2 b xf < 2^95)
    (h3lo : -(2^95) ≤ rxStepQ3 b xf) (h3hi : rxStepQ3 b xf < 2^95)
    (h4lo : 0 ≤ rxStepQ4 b xf) (h4hi : rxStepQ4 b xf < RB64) :
    rxSqrtStep b xf = (rxStepQ4 b xf).toNat := by
  rw [rxSqrtStep_eq, rxMulUfracUfrac_eq_div hxf hxf]
  change rxUfrac (rxMulUfrac (rxHalf (rxSub rxThree (rxMulUfrac b (rxStepYf xf)))) xf) = (rxStepQ4 b xf).toNat
  have e1 : rxToSigned ((rxMulUfrac b (rxStepYf xf)).normalize) = rxStepQ1 b xf := by
    exact rxMulUfrac_toSigned b (rxStepYf xf) h1lo h1hi
  have h2lo' : -(2^95) ≤ rxToSigned rxThree.normalize - rxToSigned ((rxMulUfrac b (rxStepYf xf)).normalize) := by
    rw [rxToSigned_rxThree, e1]; exact h2lo
  have h2hi' : rxToSigned rxThree.normalize - rxToSigned ((rxMulUfrac b (rxStepYf xf)).normalize) < 2^95 := by
    rw [rxToSigned_rxThree, e1]; exact h2hi
  have e2 : rxToSigned ((rxSub rxThree (rxMulUfrac b (rxStepYf xf))).normalize) = rxStepY2 b xf := by
    rw [rxSub_toSigned _ _ h2lo' h2hi']
    unfold rxStepY2
    rw [rxToSigned_rxThree, e1]
  have h3lo' : -(2^95) ≤ Int.fdiv (rxToSigned ((rxSub rxThree (rxMulUfrac b (rxStepYf xf))).normalize)) 2 := by
    rw [e2]; exact h3lo
  have h3hi' : Int.fdiv (rxToSigned ((rxSub rxThree (rxMulUfrac b (rxStepYf xf))).normalize)) 2 < 2^95 := by
    rw [e2]; exact h3hi
  have e3 : rxToSigned ((rxHalf (rxSub rxThree (rxMulUfrac b (rxStepYf xf)))).normalize) = rxStepQ3 b xf := by
    rw [rxHalf_toSigned _ h3lo' h3hi']
    unfold rxStepQ3
    rw [e2]
  have h4lo' : 0 ≤ Int.fdiv (rxToSigned ((rxHalf (rxSub rxThree (rxMulUfrac b (rxStepYf xf)))).normalize) * (xf : Int) + 2^63) (RB64 : Int) := by
    rw [e3]; exact h4lo
  have h4hi' : Int.fdiv (rxToSigned ((rxHalf (rxSub rxThree (rxMulUfrac b (rxStepYf xf)))).normalize) * (xf : Int) + 2^63) (RB64 : Int) < RB64 := by
    rw [e3]; exact h4hi
  rw [rxMulUfrac_rxUfrac_of_lt _ _ h4lo' h4hi']
  have hq : Int.fdiv (rxToSigned ((rxHalf (rxSub rxThree (rxMulUfrac b (rxStepYf xf)))).normalize) * (xf : Int) + 2^63) (RB64 : Int) = rxStepQ4 b xf := by
    unfold rxStepQ4
    rw [e3]
  rw [hq]


theorem rxStepYf_lt (xf : Nat) (hxf : xf < RB64) : rxStepYf xf < RB64 := by
  unfold rxStepYf
  have hRBpos : 0 < RB64 := by native_decide
  rw [Nat.div_lt_iff_lt_mul hRBpos]
  have hxle : xf ≤ RB64 - 1 := Nat.le_sub_one_of_lt hxf
  have hsq : xf * xf ≤ (RB64 - 1) * (RB64 - 1) := Nat.mul_le_mul hxle hxle
  have hbig : (RB64 - 1) * (RB64 - 1) + 2^63 < RB64 * RB64 := by native_decide
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hsq _) hbig

theorem rxStepQ1_bounds (b : Rx) (xf : Nat) (hxf : xf < RB64)
    (hSlo : (RB64 : Int) ≤ rxToSigned b.normalize)
    (hShi : rxToSigned b.normalize < 5 * (RB64 : Int)) :
    0 ≤ rxStepQ1 b xf ∧ rxStepQ1 b xf < 2^95 := by
  unfold rxStepQ1
  let S : Int := rxToSigned b.normalize
  let Y : Int := (rxStepYf xf : Int)
  change 0 ≤ Int.fdiv (S * Y + 2^63) (RB64 : Int) ∧ Int.fdiv (S * Y + 2^63) (RB64 : Int) < 2^95
  have hRB64pos : (0 : Int) < (RB64 : Int) := by native_decide
  have hRB64nn : (0 : Int) ≤ (RB64 : Int) := by omega
  have hyf_lt : rxStepYf xf < RB64 := rxStepYf_lt xf hxf
  have hYnn : 0 ≤ Y := by omega
  have hYle : Y ≤ (RB64 : Int) - 1 := by omega
  have hS0 : 0 ≤ S := by omega
  have hSle : S ≤ 5 * (RB64 : Int) - 1 := by omega
  have hnum_nn : 0 ≤ S * Y + 2^63 := by
    have hm := Int.mul_nonneg hS0 hYnn
    have h63 : (0 : Int) ≤ 2^63 := by native_decide
    omega
  constructor
  · exact Int.fdiv_nonneg hnum_nn hRB64nn
  · have hle := (fdiv_mul_bounds (S * Y + 2^63) hRB64pos).2
    have hmul : S * Y ≤ (5 * (RB64 : Int) - 1) * ((RB64 : Int) - 1) :=
      Int.mul_le_mul hSle hYle hYnn (by omega)
    have hbound : (5 * (RB64 : Int) - 1) * ((RB64 : Int) - 1) + 2^63 < (2^95) * (RB64 : Int) := by native_decide
    have hlt : Int.fdiv (S * Y + 2^63) (RB64 : Int) * (RB64 : Int) < (2^95) * (RB64 : Int) := by
      omega
    exact (Int.mul_lt_mul_right hRB64pos).mp hlt


theorem rxStepY2_Q3_bounds (b : Rx) (xf : Nat)
    (hQ1lo : 0 ≤ rxStepQ1 b xf) (hQ1hi : rxStepQ1 b xf < 2^95) :
    (-(2^95) ≤ rxStepY2 b xf ∧ rxStepY2 b xf < 2^95) ∧
    (-(2^95) ≤ rxStepQ3 b xf ∧ rxStepQ3 b xf < 2^95) := by
  have h3pos : (0 : Int) ≤ 3 * (RB64 : Int) := by native_decide
  have h3lt : 3 * (RB64 : Int) < 2^95 := by native_decide
  have hYlo : -(2^95) ≤ rxStepY2 b xf := by
    unfold rxStepY2; omega
  have hYhi : rxStepY2 b xf < 2^95 := by
    unfold rxStepY2; omega
  have hQ3lo : -(2^95) ≤ rxStepQ3 b xf := by
    unfold rxStepQ3
    have hb := fdiv_mul_bounds (rxStepY2 b xf) (by decide : (0 : Int) < 2)
    omega
  have hQ3hi : rxStepQ3 b xf < 2^95 := by
    unfold rxStepQ3
    have hb := fdiv_mul_bounds (rxStepY2 b xf) (by decide : (0 : Int) < 2)
    omega
  exact ⟨⟨hYlo, hYhi⟩, ⟨hQ3lo, hQ3hi⟩⟩


theorem rxStepQ4_bounds_of_num (b : Rx) (xf : Nat)
    (hlo : 0 ≤ rxStepQ3 b xf * (xf : Int) + 2^63)
    (hhi : rxStepQ3 b xf * (xf : Int) + 2^63 < (RB64 : Int) * (RB64 : Int)) :
    0 ≤ rxStepQ4 b xf ∧ rxStepQ4 b xf < 2^64 := by
  have hRB64pos : (0 : Int) < (RB64 : Int) := by native_decide
  have hRB64eq : (2^64 : Int) = (RB64 : Int) := by native_decide
  rw [hRB64eq]
  unfold rxStepQ4
  constructor
  · exact Int.fdiv_nonneg hlo (by omega)
  · have hmul := (fdiv_mul_bounds (rxStepQ3 b xf * (xf : Int) + 2^63) hRB64pos).2
    have hlt : Int.fdiv (rxStepQ3 b xf * (xf : Int) + 2^63) (RB64 : Int) * (RB64 : Int) < (RB64 : Int) * (RB64 : Int) := by omega
    exact (Int.mul_lt_mul_right hRB64pos).mp hlt


theorem rxShr12_fips_signed_ge_strong (a : Rx)
    (haLo : 6328 ≤ a.hi) (haHi : a.hi ≤ 16822) :
    (RB64 : Int) + 2232 * (2^52 : Int) ≤ rxToSigned (rxShr12 a.normalize) := by
  have hb := rxShr12_fips_hi_bounds a haLo haHi
  -- b = rxShr12 a.normalize
  let b := rxShr12 a.normalize
  have hbhi : 1 ≤ b.hi := hb.1
  have hbhi4 : b.hi ≤ 4 := hb.2
  have hbhi_lt : b.hi < 2^31 := by omega
  -- prove rxToSigned b = hi*R + mid*2^32 + lo
  have hts : rxToSigned b = (b.hi : Int) * (RB64 : Int) + (b.mid : Int) * (RB32 : Int) + (b.lo : Int) := by
    unfold rxToSigned
    dsimp only
    rw [if_pos hbhi_lt]
  rw [hts]
  have hmidlo_nn : (0 : Int) ≤ (b.mid : Int) * (RB32 : Int) + (b.lo : Int) := by
    have : (0 : Int) ≤ (b.mid : Int) := by omega
    have h2 : (0 : Int) ≤ (RB32 : Int) := by native_decide
    have := Int.mul_nonneg this h2
    omega
  by_cases h2 : 2 ≤ b.hi
  · have hmul : (2 : Int) * (RB64 : Int) ≤ (b.hi : Int) * (RB64 : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by native_decide)
    have hconst : (RB64 : Int) + 2232 * (2^52 : Int) ≤ (2 : Int) * (RB64 : Int) := by native_decide
    omega
  · have h1 : b.hi = 1 := by omega
    -- need b.mid >= 2232*2^20
    have hanhi : (a.normalize).hi = a.hi := by
      unfold Rx.normalize; dsimp only
      apply Nat.mod_eq_of_lt
      have : (16822 : Nat) < RB32 := by native_decide
      omega
    have hmideq : b.mid = (a.normalize).mid / 2^12 + ((a.normalize).hi % 2^12) * 2^20 := by
      dsimp [b]; unfold rxShr12; dsimp only; rw [Rx.normalize_idem]
    have hbhi_eq : b.hi = a.hi / 2^12 := by
      dsimp [b]; unfold rxShr12; dsimp only
      rw [Rx.normalize_idem, hanhi]
    have hdiveq : a.hi / 2^12 = 1 := by
      rw [← hbhi_eq, h1]
    have hdm := Nat.div_add_mod a.hi (2^12)
    rw [hdiveq] at hdm
    have hrem : 2232 ≤ (a.normalize).hi % 2^12 := by
      rw [hanhi]; omega
    have hmidge : 2232 * 2^20 ≤ b.mid := by
      rw [hmideq]
      have h1' : 2232 * 2^20 ≤ ((a.normalize).hi % 2^12) * 2^20 :=
        Nat.mul_le_mul_right _ hrem
      omega
    have hmul : ((2232 * 2^20 : Nat) : Int) * (RB32 : Int) ≤ (b.mid : Int) * (RB32 : Int) := by
      have hcast : ((2232 * 2^20 : Nat) : Int) ≤ (b.mid : Int) := by exact_mod_cast hmidge
      exact Int.mul_le_mul_of_nonneg_right hcast (by native_decide : (0:Int) ≤ (RB32:Int))
    have hid : ((2232 * 2^20 : Nat) : Int) * (RB32 : Int) = 2232 * (2^52 : Int) := by native_decide
    have hbase : (1 : Int) * (RB64 : Int) = (RB64 : Int) := by omega
    rw [h1] at *
    omega


theorem square_nonneg_int (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hm := Int.mul_nonneg h' h'
    have he : (-a) * (-a) = a * a := by rw [Int.neg_mul_neg]
    rwa [he] at hm

theorem rxStepQ3_nonneg_of_Q1_le (b : Rx) (xf : Nat)
    (h : rxStepQ1 b xf ≤ 3 * (RB64 : Int)) :
    0 ≤ rxStepQ3 b xf := by
  unfold rxStepQ3 rxStepY2
  apply Int.fdiv_nonneg (by omega)
  decide



theorem rxStepQ4_num_lower_of_Q1_le (b : Rx) (xf : Nat)
    (h : rxStepQ1 b xf ≤ 3 * (RB64 : Int)) :
    0 ≤ rxStepQ3 b xf * (xf : Int) + 2^63 := by
  have hq3 := rxStepQ3_nonneg_of_Q1_le b xf h
  have hx0 : (0 : Int) ≤ (xf : Int) := Int.natCast_nonneg xf
  have hm := Int.mul_nonneg hq3 hx0
  have h63 : (0 : Int) ≤ 2^63 := by native_decide
  omega



theorem rxShr12_fips_signed_ge_three_halves (a : Rx)
    (haLo : 6328 ≤ a.hi) (haHi : a.hi ≤ 16822) :
    3 * (RB64 : Int) ≤ 2 * rxToSigned (rxShr12 a.normalize) := by
  have h := rxShr12_fips_signed_ge_strong a haLo haHi
  have hc : 3 * (RB64 : Int) ≤ 2 * ((RB64 : Int) + 2232 * (2^52 : Int)) := by native_decide
  omega


theorem newton_dev_quartic_identity (T u : Int) :
    u * (3*T - u) * (3*T - u) + (u - T) * (u - T) * (4*T - u) = 4*T*T*T := by
  simp only [Int.mul_sub, Int.sub_mul]
  simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_comm]
  rw [show T*(u*(u*4)) = 4*(T*(u*u)) by ac_rfl]
  rw [show T*(T*(u*4)) = 4*(T*(T*u)) by ac_rfl]
  rw [show T*(T*(T*4)) = 4*(T*(T*T)) by ac_rfl]
  rw [show T*(T*(u*9)) = 9*(T*(T*u)) by ac_rfl]
  rw [show T*(u*(u*3)) = 3*(T*(u*u)) by ac_rfl]
  omega

theorem newton_dev_max_int (T u : Int) (hT : 0 < T)
    (hlo : 3*T ≤ 10*u) (hhi : 10*u ≤ 22*T) :
    u * (3*T - u) * (3*T - u) ≤ 4 * (T*T*T) := by
  have h4 : 0 ≤ 4*T - u := by omega
  have hsq : 0 ≤ (u - T) * (u - T) := square_nonneg_int (u - T)
  have hprod := Int.mul_nonneg hsq h4
  have hid := newton_dev_quartic_identity T u
  rw [show (4:Int)*T*T*T = 4*(T*T*T) by ac_rfl] at hid
  omega


theorem q1_error_identity (S R N Q Y RY R1 : Int)
    (hN : N + R / 2 = Y * R + RY)
    (hY : S * Y + R / 2 = Q * R + R1) :
    Q * R * R = S * N + S * (R / 2) - S * RY + (R / 2) * R - R1 * R := by
  have h1 : (N + R / 2) * S = (Y * R + RY) * S := by rw [hN]
  have h2 : (S * Y + R / 2) * R = (Q * R + R1) * R := by rw [hY]
  simp only [Int.add_mul, Int.mul_assoc] at h1 h2
  have h1a : S * N + S * (R / 2) = S * (Y * R) + S * RY := by
    rw [show N * S = S * N by ac_rfl, show R / 2 * S = S * (R / 2) by ac_rfl,
        show Y * (R * S) = S * (Y * R) by ac_rfl, show RY * S = S * RY by ac_rfl] at h1
    exact h1
  rw [show Q * R * R = Q * (R * R) by ac_rfl]
  omega


theorem nat_divmod_cast (xf : Nat) :
    (RB64 : Int) * ((xf * xf + 2^63) / RB64 : Nat) + (((xf * xf + 2^63) % RB64 : Nat) : Int)
      = (xf : Int) * (xf : Int) + 2^63 := by
  have h := Nat.div_add_mod (xf * xf + 2^63) RB64
  have h2 : (RB64 : Int) * ((xf * xf + 2^63) / RB64 : Nat) + (((xf * xf + 2^63) % RB64 : Nat) : Int)
      = (((RB64 * ((xf * xf + 2^63) / RB64) + (xf * xf + 2^63) % RB64 : Nat)) : Int) := by
    rw [Int.natCast_add, Int.natCast_mul]
  rw [h2, h]
  rw [Int.natCast_add, Int.natCast_mul]
  have hp : ((2^63 : Nat) : Int) = (2^63 : Int) := by native_decide
  rw [hp]

theorem rxStepQ1_error_identity (b : Rx) (xf : Nat) :
    rxStepQ1 b xf * (RB64 : Int) * (RB64 : Int) =
      rxToSigned b.normalize * ((xf : Int) * (xf : Int))
      + rxToSigned b.normalize * ((RB64 : Int) / 2)
      - rxToSigned b.normalize * (((xf * xf + 2^63) % RB64 : Nat) : Int)
      + (((RB64 : Int) / 2) * (RB64 : Int))
      - Int.fmod (rxToSigned b.normalize * (rxStepYf xf : Int) + 2^63) (RB64 : Int) * (RB64 : Int) := by
  let R : Int := (RB64 : Int)
  let S : Int := rxToSigned b.normalize
  let N : Int := (xf : Int) * (xf : Int)
  let Y : Int := (rxStepYf xf : Int)
  let RY : Int := (((xf * xf + 2^63) % RB64 : Nat) : Int)
  let R1 : Int := Int.fmod (S * Y + 2^63) R
  change rxStepQ1 b xf * R * R = S * N + S * (R / 2) - S * RY + (R / 2) * R - R1 * R
  have hN : N + R / 2 = Y * R + RY := by
    have h := nat_divmod_cast xf
    have hR2 : R / 2 = 2^63 := by native_decide
    have h' : R * Y + RY = N + 2^63 := by
      dsimp [R, N, Y, RY]
      exact h
    rw [hR2]
    rw [Int.mul_comm Y R]
    exact h'.symm
  have hY : S * Y + R / 2 = rxStepQ1 b xf * R + R1 := by
    have hR2 : R / 2 = 2^63 := by native_decide
    have hq : rxStepQ1 b xf = Int.fdiv (S * Y + 2^63) R := by
      dsimp [S, Y, R]; unfold rxStepQ1; rfl
    have hf := Int.fdiv_mul_add_fmod (S * Y + 2^63) R
    dsimp [R1]
    rw [hR2, hq]
    exact hf.symm
  exact q1_error_identity S R N (rxStepQ1 b xf) Y RY R1 hN hY


theorem rxStepQ1_error_bounds (b : Rx) (xf : Nat)
    (hSlo : (RB64 : Int) ≤ rxToSigned b.normalize)
    (hShi : rxToSigned b.normalize ≤ 5 * (RB64 : Int))
    (hxf : xf < RB64) :
    -(7 * ((RB64 : Int) * (RB64 : Int))) ≤
        rxStepQ1 b xf * (RB64 : Int) * (RB64 : Int) - rxToSigned b.normalize * ((xf : Int) * (xf : Int)) ∧
      rxStepQ1 b xf * (RB64 : Int) * (RB64 : Int) - rxToSigned b.normalize * ((xf : Int) * (xf : Int)) ≤
        4 * ((RB64 : Int) * (RB64 : Int)) := by
  let R : Int := (RB64 : Int)
  let S : Int := rxToSigned b.normalize
  let RY : Int := (((xf * xf + 2^63) % RB64 : Nat) : Int)
  let R1 : Int := Int.fmod (S * (rxStepYf xf : Int) + 2^63) R
  change -(7 * (R * R)) ≤ rxStepQ1 b xf * R * R - S * ((xf : Int) * (xf : Int)) ∧
      rxStepQ1 b xf * R * R - S * ((xf : Int) * (xf : Int)) ≤ 4 * (R * R)
  have hRpos : 0 < R := by dsimp [R]; native_decide
  have hid := rxStepQ1_error_identity b xf
  change rxStepQ1 b xf * R * R =
    S * ((xf : Int) * (xf : Int)) + S * (R / 2) - S * RY + (R / 2) * R - R1 * R at hid
  have hRY0 : 0 ≤ RY := by dsimp [RY]; exact Int.natCast_nonneg _
  have hRYlt : RY < R := by
    have h := Nat.mod_lt (xf * xf + 2^63) (by native_decide : 0 < RB64)
    have hc : (((xf * xf + 2^63) % RB64 : Nat) : Int) < (RB64 : Int) := by exact_mod_cast h
    dsimp [RY, R]; exact hc
  have hRYle : RY ≤ R := by omega
  have hR10 : 0 ≤ R1 := by dsimp [R1]; exact Int.fmod_nonneg_of_pos _ hRpos
  have hR1lt : R1 < R := by dsimp [R1]; exact Int.fmod_lt_of_pos _ hRpos
  have hS0 : 0 ≤ S := by dsimp [S]; omega
  have hSle : S ≤ 5 * R := by
    have hval : (RB64 : Int) = 18446744073709551616 := by native_decide
    dsimp [S, R]; omega
  have hRnn : 0 ≤ R := by omega
  have hR2nn : 0 ≤ R / 2 := by
    -- 2^64/2 >0
    dsimp [R]; native_decide
  have hterm1_hi : S * (R / 2) ≤ 3 * (R * R) := by
    have hm : S * (R / 2) ≤ (5 * R) * (R / 2) :=
      Int.mul_le_mul_of_nonneg_right hSle hR2nn
    have hc : (5 * R) * (R / 2) ≤ 3 * (R * R) := by dsimp [R]; native_decide
    exact Int.le_trans hm hc
  have hterm1_lo : 0 ≤ S * (R / 2) := Int.mul_nonneg hS0 hR2nn
  have hterm2_hi : 0 ≤ S * RY := Int.mul_nonneg hS0 hRY0
  have hterm2_lo : S * RY ≤ 6 * (R * R) := by
    have hm : S * RY ≤ (5 * R) * R :=
      Int.mul_le_mul hSle hRYle hRY0 (by omega : 0 ≤ 5 * R)
    have hc : (5 * R) * R ≤ 6 * (R * R) := by dsimp [R]; native_decide
    exact Int.le_trans hm hc
  have hterm3_hi : (R / 2) * R ≤ R * R := by
    apply Int.mul_le_mul_of_nonneg_right (by omega : R / 2 ≤ R) hRnn
  have hterm3_lo : 0 ≤ (R / 2) * R := Int.mul_nonneg hR2nn hRnn
  have hterm4_hi : 0 ≤ R1 * R := Int.mul_nonneg hR10 hRnn
  have hterm4_lo : R1 * R ≤ R * R :=
    Int.mul_le_mul_of_nonneg_right (by omega : R1 ≤ R) hRnn
  have hEq : rxStepQ1 b xf * R * R - S * ((xf : Int) * (xf : Int))
      = S * (R / 2) - S * RY + (R / 2) * R - R1 * R := by omega
  constructor
  · rw [hEq]; omega
  · rw [hEq]; omega


theorem rxStepQ3_decomp (b : Rx) (xf : Nat) :
    rxStepQ3 b xf * 2 + Int.fmod (rxStepY2 b xf) 2 = rxStepY2 b xf := by
  unfold rxStepQ3
  exact Int.fdiv_mul_add_fmod (rxStepY2 b xf) 2

theorem rxStepQ3_rem_bounds (b : Rx) (xf : Nat) :
    0 ≤ Int.fmod (rxStepY2 b xf) 2 ∧ Int.fmod (rxStepY2 b xf) 2 < 2 := by
  constructor
  · exact Int.fmod_nonneg_of_pos _ (by decide : (0 : Int) < 2)
  · exact Int.fmod_lt_of_pos _ (by decide : (0 : Int) < 2)

theorem rxStepQ4_decomp (b : Rx) (xf : Nat) :
    rxStepQ4 b xf * (RB64 : Int) +
        Int.fmod (rxStepQ3 b xf * (xf : Int) + 2^63) (RB64 : Int)
      = rxStepQ3 b xf * (xf : Int) + 2^63 := by
  unfold rxStepQ4
  exact Int.fdiv_mul_add_fmod (rxStepQ3 b xf * (xf : Int) + 2^63) (RB64 : Int)

theorem rxStepQ4_rem_bounds (b : Rx) (xf : Nat) :
    0 ≤ Int.fmod (rxStepQ3 b xf * (xf : Int) + 2^63) (RB64 : Int) ∧
      Int.fmod (rxStepQ3 b xf * (xf : Int) + 2^63) (RB64 : Int) < (RB64 : Int) := by
  have hR : (0 : Int) < (RB64 : Int) := by native_decide
  constructor
  · exact Int.fmod_nonneg_of_pos _ hR
  · exact Int.fmod_lt_of_pos _ hR


theorem newton_dev_max_int_6_25 (T u : Int) (hT : 0 < T)
    (hlo : 3*T ≤ 10*u) (hhi : 10*u ≤ 22*T) :
    6 * (u * (3*T - u) * (3*T - u)) < 25 * (T*T*T) := by
  have hmax := newton_dev_max_int T u hT hlo hhi
  have hT0 : 0 ≤ T := by omega
  have ht3 : 0 ≤ T*T*T := Int.mul_nonneg (Int.mul_nonneg hT0 hT0) hT0
  have h1 : 6 * (u * (3*T - u) * (3*T - u)) ≤ 6 * (4 * (T*T*T)) :=
    Int.mul_le_mul_of_nonneg_left hmax (by decide : (0:Int) ≤ 6)
  have h2 : 6 * (4 * (T*T*T)) = 24 * (T*T*T) := by omega
  have h3 : 24 * (T*T*T) < 25 * (T*T*T) := by
    have := Int.mul_lt_mul_of_pos_right (by decide : (24:Int) < 25) (by
      have : 0 < T*T*T := Int.mul_pos (Int.mul_pos hT hT) hT
      exact this)
    exact this
  rw [h2] at h1
  exact Int.lt_of_le_of_lt h1 h3

theorem rx_upper_core (R S x : Int) (hR : 0 < R) (hS : 3*R ≤ 2*S) (hx0 : 0 ≤ x)
    (hlo : 3*(R*R*R) ≤ 10*(S*x*x)) (hhi : 10*(S*x*x) ≤ 22*(R*R*R)) :
    9 * ((x * (3*(R*R*R) - S*x*x)) * (x * (3*(R*R*R) - S*x*x))) <
      25 * (R*R*R*R*R*R*R*R) := by
  let T : Int := R*R*R
  let u : Int := S*x*x
  let b : Int := 3*T - u
  have hT0 : 0 < T := by dsimp [T]; exact Int.mul_pos (Int.mul_pos hR hR) hR
  have hlo' : 3*T ≤ 10*u := by dsimp [T, u]; exact hlo
  have hhi' : 10*u ≤ 22*T := by dsimp [T, u]; exact hhi
  have hm := newton_dev_max_int_6_25 T u hT0 hlo' hhi'
  have hb2 : 0 ≤ b*b := square_nonneg_int b
  have hx2 : 0 ≤ x*x := square_nonneg_int x
  have hSx : 9 * R * (x*x) ≤ 6 * u := by
    have hmul := Int.mul_le_mul_of_nonneg_left hS (by omega : 0 ≤ 3*(x*x))
    have hcoef : 3*(x*x)*(3*R) = 9*R*(x*x) := by ac_rfl
    have hcoef2 : 3*(x*x)*(2*S) = 6*u := by
      dsimp [u]
      ac_rfl
    rw [hcoef, hcoef2] at hmul
    exact hmul
  have hmulb := Int.mul_le_mul_of_nonneg_right hSx hb2
  have hmain : 9 * R * ((x*x) * (b*b)) ≤ 6 * (u * (b*b)) := by
    have e1 : 9*R*(x*x) * (b*b) = 9*R*((x*x)*(b*b)) := by ac_rfl
    have e2 : 6*u*(b*b) = 6*(u*(b*b)) := by ac_rfl
    rw [e1, e2] at hmulb
    exact hmulb
  have hm' : 6 * (u * (b * b)) < 25 * (T*T*T) := by
    dsimp [b]; simpa [Int.mul_assoc] using hm
  have hchain : 9 * R * ((x*x)*(b*b)) < 25 * (T*T*T) := Int.lt_of_le_of_lt hmain hm'
  have hR8 : 25 * (T*T*T) = R * (25 * (R*R*R*R*R*R*R*R)) := by
    dsimp [T]; ac_rfl
  rw [hR8] at hchain
  have hchain' : (9 * ((x*x)*(b*b))) * R < (25 * (R*R*R*R*R*R*R*R)) * R := by
    rw [show (9 * ((x*x)*(b*b))) * R = 9 * R * ((x*x)*(b*b)) by ac_rfl,
        show (25 * (R*R*R*R*R*R*R*R)) * R = R * (25 * (R*R*R*R*R*R*R*R)) by ac_rfl]
    exact hchain
  have hcancel := (Int.mul_lt_mul_right hR).mp hchain'
  have htgt : 9 * ((x*(3*(R*R*R)-S*x*x)) * (x*(3*(R*R*R)-S*x*x))) = 9 * ((x*x)*(b*b)) := by
    dsimp [b, T, u]; ac_rfl
  rw [htgt]
  exact hcancel

theorem sq_lt_sq_nn {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) : b * b ≤ a * a := by
  have h1 : b * b ≤ b * a := Int.mul_le_mul_of_nonneg_left hab hb
  have h2 : b * a ≤ a * a := Int.mul_le_mul_of_nonneg_right hab ha
  exact Int.le_trans h1 h2

theorem lt_of_sq_lt_sq_nn {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (haa : a * a < b * b) : a < b := by
  by_cases h : a < b
  · exact h
  · have hle : b ≤ a := by omega
    have hle2 := sq_lt_sq_nn ha hb hle
    omega

theorem rx_upper_core_linear (R S x : Int) (hR : 0 < R) (hS : 3*R ≤ 2*S) (hx0 : 0 ≤ x)
    (hlo : 3*(R*R*R) ≤ 10*(S*x*x)) (hhi : 10*(S*x*x) ≤ 22*(R*R*R)) :
    3 * (x * (3*(R*R*R) - S*x*x)) < 5 * (R*R*R*R) := by
  have h := rx_upper_core R S x hR hS hx0 hlo hhi
  have hR0 : 0 ≤ R := by omega
  have hR4nn : 0 ≤ R*R*R*R := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hR0 hR0) hR0) hR0
  have hA0 : 0 ≤ 3 * (x * (3*(R*R*R) - S*x*x)) := by
    have hx3 : 0 ≤ 3*(R*R*R) - S*x*x := by omega
    have hxA : 0 ≤ x * (3*(R*R*R) - S*x*x) := Int.mul_nonneg hx0 hx3
    exact Int.mul_nonneg (by decide : (0:Int) ≤ 3) hxA
  have h5nn : 0 ≤ 5*(R*R*R*R) := Int.mul_nonneg (by decide : (0:Int) ≤ 5) hR4nn
  have hsq : (3 * (x * (3*(R*R*R) - S*x*x))) * (3 * (x * (3*(R*R*R) - S*x*x)))
      < (5 * (R*R*R*R)) * (5 * (R*R*R*R)) := by
    -- convert h
    have hl : 9 * ((x * (3*(R*R*R) - S*x*x)) * (x * (3*(R*R*R) - S*x*x)))
        = (3 * (x * (3*(R*R*R) - S*x*x))) * (3 * (x * (3*(R*R*R) - S*x*x))) := by
      rw [mul_sq_scale 3 (x * (3*(R*R*R) - S*x*x))]
      omega
    have hr : 25 * (R*R*R*R*R*R*R*R) = (5 * (R*R*R*R)) * (5 * (R*R*R*R)) := by
      have h1 : (5 * (R*R*R*R)) * (5 * (R*R*R*R)) = 25 * ((R*R*R*R) * (R*R*R*R)) := by
        rw [mul_sq_scale 5 (R*R*R*R)]
        omega
      have h2 : (R*R*R*R) * (R*R*R*R) = R*R*R*R*R*R*R*R := by ac_rfl
      rw [h1, h2]
    rw [← hl, ← hr]
    exact h
  exact lt_of_sq_lt_sq_nn hA0 h5nn hsq


theorem rxStepQ3_two_le (b : Rx) (xf : Nat) :
    rxStepQ3 b xf * 2 ≤ 3 * (RB64 : Int) - rxStepQ1 b xf := by
  have h := rxStepQ3_decomp b xf
  have hr := (rxStepQ3_rem_bounds b xf).1
  change rxStepQ3 b xf * 2 ≤ rxStepY2 b xf
  omega

theorem rxStepQ3_mul_le (b : Rx) (xf : Nat) :
    rxStepQ3 b xf * 2 * (xf : Int) ≤ (3 * (RB64 : Int) - rxStepQ1 b xf) * (xf : Int) := by
  have h := rxStepQ3_two_le b xf
  exact Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg xf)


theorem rxStepQ1_le_threeR (b : Rx) (xf : Nat)
    (hSlo : (RB64 : Int) ≤ rxToSigned b.normalize)
    (hShi : rxToSigned b.normalize ≤ 5 * (RB64 : Int))
    (hxf : xf < RB64)
    (hEhi : 10 * (rxToSigned b.normalize * ((xf : Int) * (xf : Int))) ≤
      22 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int))) :
    rxStepQ1 b xf ≤ 3 * (RB64 : Int) := by
  let R : Int := (RB64 : Int)
  have hRRpos : 0 < R*R := by dsimp [R]; native_decide
  have hup := (rxStepQ1_error_bounds b xf hSlo hShi hxf).2
  change (rxStepQ1 b xf * R * R - rxToSigned b.normalize * ((xf : Int) * (xf : Int)) ≤ 4 * (R*R)) at hup
  have hEhi' : 10 * (rxToSigned b.normalize * ((xf : Int) * (xf : Int))) ≤ 22 * (R*R*R) := by
    dsimp [R]; exact hEhi
  have h10 := Int.mul_le_mul_of_nonneg_left hup (by decide : (0:Int) ≤ 10)
  rw [Int.mul_sub] at h10
  have hconst : (10:Int) * (4 * (R*R)) + 22 * (R*R*R) < 30 * (R*R*R) := by
    dsimp [R]; native_decide
  have hlt : 10 * (rxStepQ1 b xf * R * R) < 30 * (R*R*R) := by omega
  -- cancel R*R
  have hlt' : (10 * rxStepQ1 b xf) * (R*R) < (30 * R) * (R*R) := by
    have e1 : 10 * (rxStepQ1 b xf * R * R) = (10 * rxStepQ1 b xf) * (R*R) := by ac_rfl
    have e2 : 30 * (R*R*R) = (30 * R) * (R*R) := by ac_rfl
    rw [e1, e2] at hlt
    exact hlt
  have hcancel := (Int.mul_lt_mul_right hRRpos).mp hlt'
  omega


theorem final_num_upper_core (R S x Q1 Q3 : Int)
    (hR : 0 < R) (hRval : R = 2^64) (hx0 : 0 ≤ x) (hxR : x < R) (hS3 : 3*R ≤ 2*S)
    (hElo : 3*(R*R*R) ≤ 10*(S*x*x)) (hEhi : 10*(S*x*x) ≤ 22*(R*R*R))
    (hQ1lo : S*x*x - 7*(R*R) ≤ Q1*(R*R))
    (hQ3le : Q3*2*x ≤ (3*R - Q1)*x) :
    Q3*x + 2^63 < R*R := by
  let A : Int := x * (3*(R*R*R) - S*x*x)
  have hA : 3 * A < 5 * (R*R*R*R) := by
    dsimp [A]; exact rx_upper_core_linear R S x hR hS3 hx0 hElo hEhi
  have hRRpos : 0 < R*R := Int.mul_pos hR hR
  have hRRnn : 0 ≤ R*R := by omega
  have h1 := Int.mul_le_mul_of_nonneg_right hQ3le hRRnn
  have h2 := Int.mul_le_mul_of_nonneg_right hQ1lo hx0
  have h2e : S*x*x*x - 7*(R*R)*x ≤ Q1*x*(R*R) := by
    have e1 : (S*x*x - 7*(R*R))*x = S*x*x*x - 7*(R*R)*x := by rw [Int.sub_mul]
    have e2 : (Q1*(R*R))*x = Q1*x*(R*R) := by ac_rfl
    rw [← e1, ← e2]
    exact h2
  have h1e : Q3*2*x*(R*R) ≤ 3*R*x*(R*R) - Q1*x*(R*R) := by
    have e1 : (3*R - Q1)*x*(R*R) = 3*R*x*(R*R) - Q1*x*(R*R) := by
      rw [Int.sub_mul (3*R) Q1 x]
      rw [Int.sub_mul]
    rw [← e1]
    exact h1
  have hAeq : A = 3*R*x*(R*R) - S*x*x*x := by
    dsimp [A]
    rw [Int.mul_sub]
    ac_rfl
  have hp : (2:Int) * (2^63) = R := by rw [hRval]; native_decide
  have hL : 2 * (Q3*x + 2^63) * (R*R) = Q3*2*x*(R*R) + R*(R*R) := by
    have hm := Int.mul_add (2:Int) (Q3*x) (2^63)
    rw [hm, hp, Int.add_mul]
    ac_rfl
  -- derive main bound
  have hmain : 2 * (Q3*x + 2^63) * (R*R) ≤ A + 8*(R*R*R) := by
    rw [hL]
    -- combine h1e and h2e
    have hsub : 3*R*x*(R*R) - Q1*x*(R*R) + R*(R*R) ≤ A + 8*(R*R*R) := by
      -- use h2e: Q1*x*R² >= Sx³-7R²x, and x<R
      have h7 : 7*(R*R)*x ≤ 7*(R*R)*R := by
        exact Int.mul_le_mul_of_nonneg_left (by omega : x ≤ R) (Int.mul_nonneg (by decide : (0:Int) ≤ 7) hRRnn)
      have eRR : R*(R*R) = R*R*R := by ac_rfl
      have h7' : 7*(R*R)*x ≤ 7*(R*R*R) := by
        have e : 7*(R*R)*R = 7*(R*R*R) := by ac_rfl
        rw [e] at h7; exact h7
      rw [hAeq, eRR]
      omega
    have h1e' := Int.add_le_add_right h1e (R*(R*R))
    exact Int.le_trans h1e' hsub
  -- A < 5/3 R^4, so 3*main < ...
  have h3 : 3 * (2 * (Q3*x + 2^63) * (R*R)) < 6 * (R*R*R*R) := by
    have hm := Int.mul_le_mul_of_nonneg_left hmain (by decide : (0:Int) ≤ 3)
    have hA3 := hA
    have hRconst : (24:Int) * (R*R*R) < R*R*R*R := by
      rw [hRval]; native_decide
    -- 3*A + 24 R^3 < 5 R^4 + R^4 =6 R^4
    have e : 3 * (A + 8*(R*R*R)) = 3*A + 24*(R*R*R) := by
      rw [Int.mul_add]
      have : (3:Int)*(8*(R*R*R)) = 24*(R*R*R) := by omega
      omega
    rw [e] at hm
    -- need 3A+24R3 <6R4
    have hlt : 3*A + 24*(R*R*R) < 6*(R*R*R*R) := by omega
    exact Int.lt_of_le_of_lt hm hlt
  -- cancel 6*R*R
  have h6 : (6 * (Q3*x + 2^63)) * (R*R) < (6 * (R*R)) * (R*R) := by
    have e1 : 3 * (2 * (Q3*x + 2^63) * (R*R)) = (6 * (Q3*x + 2^63)) * (R*R) := by
      have e1a : 2 * (Q3*x + 2^63) * (R*R) = 2 * ((Q3*x + 2^63) * (R*R)) := by ac_rfl
      have e1b : 3 * (2 * ((Q3*x + 2^63) * (R*R))) = 6 * ((Q3*x + 2^63) * (R*R)) := by omega
      have e1c : 6 * ((Q3*x + 2^63) * (R*R)) = (6 * (Q3*x + 2^63)) * (R*R) := by ac_rfl
      rw [e1a, e1b, e1c]
    have e2 : 6 * (R*R*R*R) = (6 * (R*R)) * (R*R) := by ac_rfl
    rw [e1, e2] at h3
    exact h3
  have hRRRRpos : 0 < R*R := hRRpos
  have hcancel := (Int.mul_lt_mul_right hRRpos).mp h6
  -- hcancel : 6*(Q3*x+2^63) < 6*(R*R)
  omega


theorem rxStepQ4_num_upper (b : Rx) (xf : Nat)
    (hxf : xf < RB64)
    (hSlo : (RB64 : Int) ≤ rxToSigned b.normalize)
    (hShi : rxToSigned b.normalize ≤ 5 * (RB64 : Int))
    (hShi3 : 3 * (RB64 : Int) ≤ 2 * rxToSigned b.normalize)
    (hElo : 3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
      10 * (rxToSigned b.normalize * (xf : Int) * (xf : Int)))
    (hEhi : 10 * (rxToSigned b.normalize * (xf : Int) * (xf : Int)) ≤
      22 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int))) :
    rxStepQ3 b xf * (xf : Int) + 2^63 < (RB64 : Int) * (RB64 : Int) := by
  have hq1 := (rxStepQ1_error_bounds b xf hSlo hShi hxf).1
  have hQ1lo : rxToSigned b.normalize * (xf : Int) * (xf : Int) - 7 * ((RB64 : Int) * (RB64 : Int)) ≤
      rxStepQ1 b xf * ((RB64 : Int) * (RB64 : Int)) := by
    have e1 : rxToSigned b.normalize * (xf : Int) * (xf : Int) =
        rxToSigned b.normalize * ((xf : Int) * (xf : Int)) := by ac_rfl
    have e2 : rxStepQ1 b xf * ((RB64 : Int) * (RB64 : Int)) =
        rxStepQ1 b xf * (RB64 : Int) * (RB64 : Int) := by ac_rfl
    rw [e1, e2]
    omega
  have hQ3le := rxStepQ3_mul_le b xf
  have hx0 : (0 : Int) ≤ (xf : Int) := Int.natCast_nonneg xf
  have hxR : (xf : Int) < (RB64 : Int) := by exact_mod_cast hxf
  have hR : (0 : Int) < (RB64 : Int) := by native_decide
  have hRval : (RB64 : Int) = 2^64 := rfl
  exact final_num_upper_core (RB64 : Int) (rxToSigned b.normalize) (xf : Int)
    (rxStepQ1 b xf) (rxStepQ3 b xf) hR hRval hx0 hxR hShi3 hElo hEhi hQ1lo hQ3le

theorem rxStepQ4_num_bounds (b : Rx) (xf : Nat)
    (hxf : xf < RB64)
    (hSlo : (RB64 : Int) ≤ rxToSigned b.normalize)
    (hShi : rxToSigned b.normalize ≤ 5 * (RB64 : Int))
    (hShi3 : 3 * (RB64 : Int) ≤ 2 * rxToSigned b.normalize)
    (hElo : 3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
      10 * (rxToSigned b.normalize * (xf : Int) * (xf : Int)))
    (hEhi : 10 * (rxToSigned b.normalize * (xf : Int) * (xf : Int)) ≤
      22 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int))) :
    0 ≤ rxStepQ3 b xf * (xf : Int) + 2^63 ∧
      rxStepQ3 b xf * (xf : Int) + 2^63 < (RB64 : Int) * (RB64 : Int) := by
  constructor
  · apply rxStepQ4_num_lower_of_Q1_le
    apply rxStepQ1_le_threeR b xf hSlo hShi hxf
    have e : rxToSigned b.normalize * (xf : Int) * (xf : Int) =
        rxToSigned b.normalize * ((xf : Int) * (xf : Int)) := by ac_rfl
    rw [← e]
    exact hEhi
  · exact rxStepQ4_num_upper b xf hxf hSlo hShi hShi3 hElo hEhi


theorem rxSqrtStep_eq_toNat (b : Rx) (xf : Nat)
    (hxf : xf < RB64)
    (hSlo : (RB64 : Int) ≤ rxToSigned b.normalize)
    (hShi : rxToSigned b.normalize < 5 * (RB64 : Int))
    (hShi3 : 3 * (RB64 : Int) ≤ 2 * rxToSigned b.normalize)
    (hElo : 3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
      10 * (rxToSigned b.normalize * (xf : Int) * (xf : Int)))
    (hEhi : 10 * (rxToSigned b.normalize * (xf : Int) * (xf : Int)) ≤
      22 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int))) :
    rxSqrtStep b xf = (rxStepQ4 b xf).toNat := by
  have hShi_le : rxToSigned b.normalize ≤ 5 * (RB64 : Int) := by omega
  have hq1b := rxStepQ1_bounds b xf hxf hSlo hShi
  have hq1lo95 : -(2^95) ≤ rxStepQ1 b xf := by omega
  have hq1hi95 : rxStepQ1 b xf < 2^95 := hq1b.2
  have hYQ3 := rxStepY2_Q3_bounds b xf hq1b.1 hq1b.2
  have hnb := rxStepQ4_num_bounds b xf hxf hSlo hShi_le hShi3 hElo hEhi
  have hq4b := rxStepQ4_bounds_of_num b xf hnb.1 hnb.2
  exact rxSqrtStep_decomp b xf hxf hq1lo95 hq1hi95 hYQ3.1.1 hYQ3.1.2 hYQ3.2.1 hYQ3.2.2 hq4b.1 hq4b.2


theorem q4_alg (Q4 R r4 Q3 x r3 Q1 S : Int)
    (h4 : Q4*R + r4 = Q3*x + 2^63)
    (h3 : Q3*2 + r3 = 3*R - Q1)
    (h2 : 2*(2^63) = R) :
    2*Q4*(R*R*R) - x*(3*(R*R*R) - S*x*x)
      = -((Q1*(R*R) - S*x*x)*x) - r3*x*(R*R) + R*(R*R) - 2*r4*(R*R) := by
  have f1 : 2*Q4*(R*R*R) + 2*r4*(R*R) = Q3*2*x*(R*R) + R*(R*R) := by
    have h := congrArg (fun t => 2*t*(R*R)) h4
    simp only [Int.mul_add] at h
    rw [h2] at h
    rw [Int.add_mul, Int.add_mul] at h
    have eL : (2*(Q4*R))*(R*R) = 2*Q4*(R*R*R) := by ac_rfl
    have eL2 : (2*r4)*(R*R) = 2*r4*(R*R) := by ac_rfl
    have eR : (2*(Q3*x))*(R*R) = Q3*2*x*(R*R) := by ac_rfl
    rw [eL, eL2, eR] at h
    exact h
  have f2 : Q3*2*x*(R*R) + r3*x*(R*R) = 3*R*x*(R*R) - Q1*x*(R*R) := by
    have h := congrArg (fun t => t * x * (R*R)) h3
    simp only [Int.add_mul, Int.sub_mul] at h
    exact h
  have gL : x*(3*(R*R*R) - S*x*x) = 3*R*x*(R*R) - S*x*x*x := by
    rw [Int.mul_sub]
    have e1 : x*(3*(R*R*R)) = 3*R*x*(R*R) := by ac_rfl
    have e2 : x*(S*x*x) = S*x*x*x := by ac_rfl
    rw [e1, e2]
  have gR : (Q1*(R*R) - S*x*x)*x = Q1*x*(R*R) - S*x*x*x := by
    rw [Int.sub_mul]
    have e1 : (Q1*(R*R))*x = Q1*x*(R*R) := by ac_rfl
    have e2 : (S*x*x)*x = S*x*x*x := by ac_rfl
    rw [e1, e2]
  rw [gL, gR]
  omega


theorem rxStepQ4_error_bound (b : Rx) (xf : Nat) (hxf : xf < RB64)
    (hSlo : (RB64 : Int) ≤ rxToSigned b.normalize)
    (hShi : rxToSigned b.normalize ≤ 5 * (RB64 : Int)) :
    -(8 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int))) ≤
        2 * rxStepQ4 b xf * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) -
          (xf : Int) * (3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) -
            rxToSigned b.normalize * ((xf : Int) * (xf : Int))) ∧
      (2 * rxStepQ4 b xf * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) -
          (xf : Int) * (3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) -
            rxToSigned b.normalize * ((xf : Int) * (xf : Int)))) ≤
        8 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) := by
  let R : Int := (RB64 : Int)
  let S : Int := rxToSigned b.normalize
  let x : Int := (xf : Int)
  let Q1 : Int := rxStepQ1 b xf
  let Q3 : Int := rxStepQ3 b xf
  let Q4 : Int := rxStepQ4 b xf
  let P3 : Int := R*R*R
  let r3 : Int := Int.fmod (rxStepY2 b xf) 2
  let r4 : Int := Int.fmod (rxStepQ3 b xf * (xf : Int) + 2^63) (RB64 : Int)
  change -(8 * P3) ≤ 2 * Q4 * P3 - x * (3 * P3 - S * (x * x)) ∧
      2 * Q4 * P3 - x * (3 * P3 - S * (x * x)) ≤ 8 * P3
  have hRpos : 0 < R := by dsimp [R]; native_decide
  have hRnn : 0 ≤ R := by omega
  have hx0 : 0 ≤ x := by dsimp [x]; exact Int.natCast_nonneg xf
  have hxR : x < R := by dsimp [x, R]; exact Int.ofNat_lt.mpr hxf
  have hR2pos : 0 < R*R := Int.mul_pos hRpos hRpos
  have hR2nn : 0 ≤ R*R := by omega
  have hP3eq : P3 = R*R*R := rfl
  have hR3pos : 0 < P3 := by dsimp [P3]; exact Int.mul_pos hR2pos hRpos
  -- remainders
  have hQ3d := rxStepQ3_decomp b xf
  change Q3 * 2 + r3 = 3 * R - Q1 at hQ3d
  have hr3lb : 0 ≤ r3 := by dsimp [r3]; exact (rxStepQ3_rem_bounds b xf).1
  have hr3ub : r3 < 2 := by dsimp [r3]; exact (rxStepQ3_rem_bounds b xf).2
  have hQ4d := rxStepQ4_decomp b xf
  change Q4 * R + r4 = Q3 * x + 2^63 at hQ4d
  have hr4lb : 0 ≤ r4 := by dsimp [r4]; exact (rxStepQ4_rem_bounds b xf).1
  have hr4ub : r4 < R := by dsimp [r4, R]; exact (rxStepQ4_rem_bounds b xf).2
  have hR2half : R = 2 * (2^63) := by dsimp [R]
  -- Q1 error bounds in lets
  have hq1b := rxStepQ1_error_bounds b xf hSlo hShi hxf
  have hE1lo : -(7 * (R*R)) ≤ Q1 * (R*R) - S * (x*x) := by
    have hq1lo := hq1b.1
    have e1 : rxStepQ1 b xf * (RB64 : Int) * (RB64 : Int) = Q1 * (R*R) := Int.mul_assoc Q1 R R
    have e2 : rxToSigned b.normalize * ((xf : Int) * (xf : Int)) = S * (x*x) := rfl
    rw [e1, e2] at hq1lo
    exact hq1lo
  have hE1hi : Q1 * (R*R) - S * (x*x) ≤ 4 * (R*R) := by
    have hq1hi := hq1b.2
    have e1 : rxStepQ1 b xf * (RB64 : Int) * (RB64 : Int) = Q1 * (R*R) := Int.mul_assoc Q1 R R
    have e2 : rxToSigned b.normalize * ((xf : Int) * (xf : Int)) = S * (x*x) := rfl
    rw [e1, e2] at hq1hi
    exact hq1hi
  have h2pow : (2 : Int) * (2^63) = R := hR2half.symm
  have hQ3two : 2 * Q3 = 3*R - Q1 - r3 := by omega
  have hErrEq := q4_alg Q4 R r4 Q3 x r3 Q1 S hQ4d hQ3d h2pow
  change -(8 * P3) ≤ 2 * Q4 * P3 - x * (3 * P3 - S * (x * x)) ∧
      2 * Q4 * P3 - x * (3 * P3 - S * (x * x)) ≤ 8 * P3
  have hQ1x_lo : S*(x*x)*x - 7*(R*R)*x ≤ Q1*(R*R)*x := by
    have h := Int.mul_le_mul_of_nonneg_right hE1lo hx0
    have eL : (-(7*(R*R)))*x = -(7*(R*R)*x) := by rw [Int.neg_mul]
    have eR : (Q1*(R*R) - S*(x*x))*x = Q1*(R*R)*x - S*(x*x)*x := by rw [Int.sub_mul]
    rw [eL, eR] at h
    omega
  have hQ1x_hi : Q1*(R*R)*x ≤ S*(x*x)*x + 4*(R*R)*x := by
    have h := Int.mul_le_mul_of_nonneg_right hE1hi hx0
    have eR : (Q1*(R*R) - S*(x*x))*x = Q1*(R*R)*x - S*(x*x)*x := by rw [Int.sub_mul]
    have e4 : (4*(R*R))*x = 4*(R*R)*x := by ac_rfl
    rw [eR, e4] at h
    omega
  have hr3lo : 0 ≤ r3*x*(R*R) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hx0) hR2nn
  have hr3hi : r3*x*(R*R) ≤ 2*R*(R*R) := by
    have hxle : x ≤ R := by omega
    have hprod : r3 * x ≤ 2 * R := by
      have := Int.mul_le_mul (by omega : r3 ≤ 2) hxle (by omega : 0 ≤ x) (by omega : 0 ≤ (2:Int))
      simpa using this
    exact Int.mul_le_mul_of_nonneg_right hprod hR2nn
  have hr4lo : 0 ≤ r4*(R*R) := Int.mul_nonneg (by omega) hR2nn
  have hr4hi : r4*(R*R) ≤ R*(R*R) :=
    Int.mul_le_mul_of_nonneg_right (by omega : r4 ≤ R) hR2nn
  have hR3nonneg : 0 ≤ R*(R*R) := by omega
  -- rewrite hErrEq RHS expanded
  have hexp : -((Q1*(R*R) - S*(x*x))*x) - r3*x*(R*R) + R*(R*R) - 2*r4*(R*R)
      = -(Q1*(R*R)*x) + S*(x*x)*x - r3*x*(R*R) + R*(R*R) - 2*r4*(R*R) := by
    rw [Int.sub_mul (Q1*(R*R)) (S*(x*x)) x, Int.neg_sub]
    omega
  have eS : S*x*x = S*(x*x) := by ac_rfl
  rw [eS] at hErrEq
  have hErrEq' : 2 * Q4 * P3 - x * (3 * P3 - S * (x*x))
      = -(Q1*(R*R)*x) + S*(x*x)*x - r3*x*(R*R) + R*(R*R) - 2*r4*(R*R) := by
    dsimp [P3]
    rw [hErrEq, hexp]
  have eP : R*(R*R) = P3 := by dsimp [P3]; ac_rfl
  have hr3hi' : r3*x*(R*R) ≤ 2*P3 := by
    have e2 : 2*R*(R*R) = 2*P3 := by dsimp [P3]; ac_rfl
    rw [e2] at hr3hi; exact hr3hi
  have hr4hi' : r4*(R*R) ≤ P3 := by rw [eP] at hr4hi; exact hr4hi
  have hErrEqP : 2 * Q4 * P3 - x * (3 * P3 - S * (x * x))
      = -(Q1*(R*R)*x) + S*(x*x)*x - r3*x*(R*R) + P3 - 2*r4*(R*R) := by
    rw [hErrEq']; rw [eP]
  have hxP3 : x*(R*R) ≤ P3 := by
    have h := Int.mul_le_mul_of_nonneg_right (by omega : x ≤ R) hR2nn
    rw [eP] at h; exact h
  have h7x : 7*(R*R)*x ≤ 7*P3 := by
    have hm := Int.mul_le_mul_of_nonneg_left hxP3 (by decide : (0:Int) ≤ 7)
    have e : 7*(R*R)*x = 7*(x*(R*R)) := by ac_rfl
    rw [e]; exact hm
  have h4x : 4*(R*R)*x ≤ 4*P3 := by
    have hm := Int.mul_le_mul_of_nonneg_left hxP3 (by decide : (0:Int) ≤ 4)
    have e : 4*(R*R)*x = 4*(x*(R*R)) := by ac_rfl
    rw [e]; exact hm
  have hr4hi2 : 2*r4*(R*R) ≤ 2*P3 := by
    have hm := Int.mul_le_mul_of_nonneg_left hr4hi' (by decide : (0:Int) ≤ 2)
    have e : 2*r4*(R*R) = 2*(r4*(R*R)) := by ac_rfl
    rw [e]; exact hm
  have hr4lo2 : 0 ≤ 2*r4*(R*R) := by
    have e : 2*r4*(R*R) = 2*(r4*(R*R)) := by ac_rfl
    rw [e]; exact Int.mul_nonneg (by decide : (0:Int) ≤ 2) hr4lo
  have hI1 : -(Q1*(R*R)*x) + S*(x*x)*x ≤ 7*P3 := by omega
  have hI2 : -(4*P3) ≤ -(Q1*(R*R)*x) + S*(x*x)*x := by omega
  constructor
  · rw [hErrEqP]; omega
  · rw [hErrEqP]; omega


theorem dev_branch (T u w : Int) (hT : 0 < T) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (A B C D : Int) (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C) (hD : 0 < D)
    (h1 : A * T ≤ B * u) (h2 : C * T ≤ D * w)
    (hconst : 5 * (B * (D * D)) ≤ 4 * (A * (C * C))) :
    5 * (T * T * T) ≤ 4 * (u * w * w) := by
  have hT0 : 0 ≤ T := by omega
  have hB0 : 0 ≤ B := by omega
  have hD0 : 0 ≤ D := by omega
  have hCT : 0 ≤ C*T := Int.mul_nonneg hC hT0
  have hBu : 0 ≤ B*u := Int.mul_nonneg hB0 hu
  have hDw : 0 ≤ D*w := Int.mul_nonneg hD0 hw
  have h12 := Int.mul_le_mul h1 h2 hCT hBu
  have hBDuw : 0 ≤ (B*u)*(D*w) := Int.mul_nonneg hBu hDw
  have h123 := Int.mul_le_mul h12 h2 hCT hBDuw
  have eL : ((A*T)*(C*T))*(C*T) = (A*(C*C))*(T*T*T) := by ac_rfl
  have eR : ((B*u)*(D*w))*(D*w) = (B*(D*D))*(u*w*w) := by ac_rfl
  rw [eL, eR] at h123
  let X : Int := B*(D*D)
  let Y : Int := A*(C*C)
  have hXpos : 0 < X := Int.mul_pos hB (Int.mul_pos hD hD)
  have hT3nn : 0 ≤ T*T*T := Int.mul_nonneg (Int.mul_nonneg hT0 hT0) hT0
  have hc : 5 * X ≤ 4 * Y := by dsimp [X, Y]; exact hconst
  have h123' : Y*(T*T*T) ≤ X*(u*w*w) := by dsimp [X, Y]; exact h123
  have hcT : (5*X)*(T*T*T) ≤ (4*Y)*(T*T*T) := Int.mul_le_mul_of_nonneg_right hc hT3nn
  have hcT' : (5*X)*(T*T*T) ≤ 4*(Y*(T*T*T)) := by
    have e : (4*Y)*(T*T*T) = 4*(Y*(T*T*T)) := by ac_rfl
    rw [e] at hcT; exact hcT
  have h4 := Int.mul_le_mul_of_nonneg_left h123' (by decide : (0:Int) ≤ 4)
  have hcomb : (5*X)*(T*T*T) ≤ 4*(X*(u*w*w)) := Int.le_trans hcT' h4
  have hcomb' : (5*(T*T*T))*X ≤ (4*(u*w*w))*X := by
    rw [show (5*(T*T*T))*X = (5*X)*(T*T*T) by ac_rfl,
        show (4*(u*w*w))*X = 4*(X*(u*w*w)) by ac_rfl]
    exact hcomb
  exact Int.le_of_mul_le_mul_right hcomb' hXpos

theorem rxStepQ4_close_bounds (b : Rx) (xf : Nat) (hxf : xf < RB64)
    (hSlo : (RB64 : Int) ≤ rxToSigned b.normalize)
    (hShi : rxToSigned b.normalize ≤ 5 * (RB64 : Int)) :
    (xf : Int) * (3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) -
        rxToSigned b.normalize * ((xf : Int) * (xf : Int))) -
        8 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
      2 * rxStepQ4 b xf * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ∧
      2 * rxStepQ4 b xf * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
        (xf : Int) * (3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) -
          rxToSigned b.normalize * ((xf : Int) * (xf : Int))) +
          8 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) := by
  have h := rxStepQ4_error_bound b xf hxf hSlo hShi
  omega


theorem sq_lt_sq_of_lt_nn {a b : Int} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have hb : 0 ≤ b := by omega
  by_cases h0 : a = 0
  · subst a
    have hbpos : 0 < b := by omega
    have hbb : 0 < b*b := Int.mul_pos hbpos hbpos
    simpa using hbb
  · have hapos : 0 < a := by omega
    have h1 : a * a < a * b := Int.mul_lt_mul_of_pos_left hab hapos
    have h2 : a * b < b * b := Int.mul_lt_mul_of_pos_right hab (by omega : 0 < b)
    exact Int.lt_trans h1 h2

theorem rxStep_x_ge_R_div5 (R S x : Int) (hR : 0 < R) (hx0 : 0 ≤ x)
    (hShi : S ≤ 5 * R)
    (hElo : 3 * (R*R*R) ≤ 10 * (S * (x*x))) :
    R ≤ 5 * x := by
  have hx2 : 0 ≤ x*x := square_nonneg_int x
  have hR0 : 0 ≤ R := by omega
  have hSx2 : S*(x*x) ≤ (5*R)*(x*x) :=
    Int.mul_le_mul_of_nonneg_right hShi hx2
  have h10 := Int.mul_le_mul_of_nonneg_left hSx2 (by decide : (0:Int) ≤ 10)
  have hchain : 3 * (R*R*R) ≤ (10*(5*R))*(x*x) := by
    have eL : 3*(R*R*R) = 3*(R*R*R) := rfl
    have e1 : 10*(S*(x*x)) = 10*(S*(x*x)) := rfl
    -- hElo and h10
    have h := Int.le_trans hElo h10
    -- h : 3R³ ≤ 10*((5R)*x²)
    have eR : 10*((5*R)*(x*x)) = (10*(5*R))*(x*x) := by ac_rfl
    rw [eR] at h
    exact h
  have hchain' : R * (3*(R*R)) ≤ R * (50*(x*x)) := by
    have eL : R*(3*(R*R)) = 3*(R*R*R) := by ac_rfl
    have eR : R*(50*(x*x)) = (10*(5*R))*(x*x) := by
      rw [← Int.mul_assoc R 50 (x*x)]
      have hcoef : R * 50 = 10 * (5 * R) := by omega
      rw [hcoef]
    rw [eL, eR]
    exact hchain
  have hcancel := Int.le_of_mul_le_mul_left hchain' hR
  have hRRpos : 0 < R*R := Int.mul_pos hR hR
  have h25 : R*R < 25*(x*x) := by omega
  have hsq5 : (5*x)*(5*x) = 25*(x*x) := by
    rw [mul_sq_scale 5 x]
    omega
  by_cases hle : R ≤ 5*x
  · exact hle
  · exfalso
    have hlt : 5*x < R := by omega
    have h0 : 0 ≤ 5*x := by omega
    have hs := sq_lt_sq_of_lt_nn h0 hlt
    rw [hsq5] at hs
    omega


theorem rxStepQ4_L_nonneg (R S x : Int) (hR : 0 < R) (hRval : R = 2^64)
    (hx0 : 0 ≤ x) (hShi : S ≤ 5*R)
    (hElo : 3*(R*R*R) ≤ 10*(S*(x*x)))
    (hEhi : 10*(S*(x*x)) ≤ 22*(R*R*R)) :
    0 ≤ x*(3*(R*R*R) - S*(x*x)) - 8*(R*R*R) := by
  let T : Int := R*R*R
  let u : Int := S*(x*x)
  let w : Int := 3*T - u
  change 0 ≤ x*w - 8*T
  have hR0 : 0 ≤ R := by omega
  have hT0 : 0 < T := by dsimp [T]; exact Int.mul_pos (Int.mul_pos hR hR) hR
  have hTnn : 0 ≤ T := by omega
  have hElo' : 3*T ≤ 10*u := by dsimp [T, u]; exact hElo
  have hEhi' : 10*u ≤ 22*T := by dsimp [T, u]; exact hEhi
  have hx5 : R ≤ 5*x := rxStep_x_ge_R_div5 R S x hR hx0 hShi hElo
  have hw5 : 4*T ≤ 5*w := by dsimp [w]; omega
  have hx5nn : 0 ≤ 5*x := by omega
  have hw5nn : 0 ≤ 5*w := by omega
  have hprod := Int.mul_le_mul hx5 hw5 (by omega : (0:Int) ≤ 4*T) hx5nn
  -- hprod : R*(4*T) ≤ (5*x)*(5*w)
  have eR : R*(4*T) = (4*R)*T := by ac_rfl
  have eL : (5*x)*(5*w) = 25*(x*w) := by
    have h55 : (5*x)*(5*w) = 5*(5*(x*w)) := by ac_rfl
    rw [h55]; omega
  rw [eR, eL] at hprod
  have hRW : (200:Int) ≤ 4*R := by rw [hRval]; native_decide
  have hRT : (200:Int)*T ≤ (4*R)*T := Int.mul_le_mul_of_nonneg_right hRW hTnn
  have h200 : (200:Int)*T ≤ 25*(x*w) := Int.le_trans hRT hprod
  omega



theorem sub_sq_expand (a b : Int) : (a - b) * (a - b) = a*a - 2*(a*b) + b*b := by
  simp only [Int.mul_sub, Int.sub_mul]
  rw [Int.mul_comm b a]
  omega


theorem newton_dev_min_int (T u : Int) (hT : 0 < T)
    (hlo : 3*T ≤ 10*u) (hhi : 10*u ≤ 22*T) :
    5 * (T*T*T) ≤ 4 * (u * (3*T - u) * (3*T - u)) := by
  have hT0 : 0 ≤ T := by omega
  have hu0 : 0 ≤ u := by omega
  by_cases hA : 10*u ≤ 5*T
  · have hw0 : 0 ≤ 3*T - u := by omega
    have h2 : 5*T ≤ 2*(3*T - u) := by omega
    have := dev_branch T u (3*T-u) hT hu0 hw0 3 10 5 2 (by decide) (by decide) (by decide) (by decide) hlo h2 (by native_decide)
    simpa using this
  · have hB : 5*T ≤ 10*u := by omega
    by_cases hBu : 10*u ≤ 10*T
    · have hw0 : 0 ≤ 3*T - u := by omega
      have h2 : 2*T ≤ 1*(3*T - u) := by omega
      have := dev_branch T u (3*T-u) hT hu0 hw0 5 10 2 1 (by decide) (by decide) (by decide) (by decide) hB h2 (by native_decide)
      simpa using this
    · have hC1 : 10*T ≤ 10*u := by omega
      have h12 : T ≤ u := by omega
      by_cases hC : 10*u ≤ 15*T
      · have hw0 : 0 ≤ 3*T - u := by omega
        have h2 : 3*T ≤ 2*(3*T - u) := by omega
        have := dev_branch T u (3*T-u) hT hu0 hw0 1 1 3 2 (by decide) (by decide) (by decide) (by decide) (by omega) h2 (by native_decide)
        simpa using this
      · have hD1 : 15*T ≤ 10*u := by omega
        by_cases hD : 10*u ≤ 20*T
        · have hw0 : 0 ≤ 3*T - u := by omega
          have h1 : 3*T ≤ 2*u := by omega
          have h2 : 1*T ≤ 1*(3*T - u) := by omega
          have := dev_branch T u (3*T-u) hT hu0 hw0 3 2 1 1 (by decide) (by decide) (by decide) (by decide) h1 h2 (by native_decide)
          simpa using this
        · have h1 : 2*T ≤ 1*u := by omega
          have hw0 : 0 ≤ 3*T - u := by omega
          have h2 : 4*T ≤ 5*(3*T - u) := by omega
          have := dev_branch T u (3*T-u) hT hu0 hw0 2 1 4 5 (by decide) (by decide) (by decide) (by decide) h1 h2 (by native_decide)
          simpa using this


theorem e_preserve_lower_core (R S x Q4 : Int) (hR : 0 < R) (hRval : R = 2^64)
    (hSlo : R ≤ S) (hShi : S ≤ 5*R) (hx0 : 0 ≤ x) (hxR : x < R)
    (hElo : 3*(R*R*R) ≤ 10*(S*(x*x))) (hEhi : 10*(S*(x*x)) ≤ 22*(R*R*R))
    (hL0 : 0 ≤ x*(3*(R*R*R) - S*(x*x)) - 8*(R*R*R))
    (hL : x*(3*(R*R*R) - S*(x*x)) - 8*(R*R*R) ≤ 2*Q4*(R*R*R)) :
    3*(R*R*R) ≤ 10*(S*Q4*Q4) := by
  let T : Int := R*R*R
  let u : Int := S*(x*x)
  let w : Int := 3*T - u
  let L : Int := x*w - 8*T
  change 3*T ≤ 10*(S*Q4*Q4)
  have hR0 : 0 ≤ R := by omega
  have hTpos : 0 < T := by dsimp [T]; exact Int.mul_pos (Int.mul_pos hR hR) hR
  have hTnn : 0 ≤ T := by omega
  have hS0 : 0 ≤ S := by omega
  have hElo' : 3*T ≤ 10*u := by dsimp [T, u]; exact hElo
  have hEhi' : 10*u ≤ 22*T := by dsimp [T, u]; exact hEhi
  have hL0' : 0 ≤ L := by dsimp [L, w, T, u]; exact hL0
  have hLle : L ≤ 2*Q4*T := by dsimp [L, w, T, u]; exact hL
  have h2QT0 : 0 ≤ 2*Q4*T := by omega
  -- L^2 ≤ (2 Q4 T)^2
  have hsq := sq_lt_sq_nn h2QT0 hL0' hLle
  -- multiply by S
  have hSsq : S*(L*L) ≤ S*((2*Q4*T)*(2*Q4*T)) :=
    Int.mul_le_mul_of_nonneg_left hsq hS0
  -- lower bound on S*L^2
  have hw0 : 0 ≤ w := by dsimp [w]; omega
  have hu0 : 0 ≤ u := by omega
  -- expansion bound
  have hLsqq : L*L = (x*w)*(x*w) - 16*T*(x*w) + 64*(T*T) := by
    dsimp [L]
    have hs := sub_sq_expand (x*w) (8*T)
    -- hs : (xw - 8T)^2 = (xw)^2 - 2*(xw*(8T)) + (8T)^2
    have e1 : (x*w)*(x*w) = (x*w)*(x*w) := rfl
    have e2 : 2*((x*w)*(8*T)) = 16*T*(x*w) := by
      have h : 2*((x*w)*(8*T)) = (x*w)*(16*T) := by ac_rfl
      rw [h]; ac_rfl
    have e3 : (8*T)*(8*T) = 64*(T*T) := by
      rw [mul_sq_scale 8 T]; omega
    rw [e2, e3] at hs
    exact hs
  have h64 : 0 ≤ 64*(T*T) := by
    have hTT : 0 ≤ T*T := Int.mul_nonneg hTnn hTnn
    exact Int.mul_nonneg (by decide : (0:Int) ≤ 64) hTT
  have hLge : (x*w)*(x*w) - 16*T*(x*w) ≤ L*L := by
    rw [hLsqq]; omega
  have hSLge : S*((x*w)*(x*w) - 16*T*(x*w)) ≤ S*(L*L) :=
    Int.mul_le_mul_of_nonneg_left hLge hS0
  -- slope lower bound
  have hmin := newton_dev_min_int T u hTpos hElo' hEhi'
  -- hmin : 5*T^3 ≤ 4*u*(3T-u)^2 =4*u*w*w
  have huw : u*(w*w) = (x*w)*(x*w)*S := by
    dsimp [u, w]; ac_rfl
  -- Wait S*(x*w)^2 = S*x²*w² = u*w²
  have hSxw : S*((x*w)*(x*w)) = u*(w*w) := by
    dsimp [u]; ac_rfl
  -- bound slope error
  have hSx : S*x ≤ 5*R*R := by
    have h := Int.mul_le_mul hShi (by omega : x ≤ R) (by omega : 0 ≤ x) (by omega : 0 ≤ 5*R)
    -- h: S*x ≤ (5R)*R
    have e : (5*R)*R = 5*R*R := by ac_rfl
    rw [e] at h; exact h
  have hTw : T*w ≤ 3*(T*T) := by
    have h := Int.mul_le_mul_of_nonneg_left (by omega : w ≤ 3*T) hTnn
    -- T*w ≤ T*(3T)
    have e : T*(3*T) = 3*(T*T) := by ac_rfl
    rwa [e] at h
  have hprod : (S*x)*(T*w) ≤ (5*R*R)*(3*(T*T)) := by
    have hSxnn : 0 ≤ S*x := Int.mul_nonneg hS0 (by omega)
    have hTw_nn : 0 ≤ T*w := Int.mul_nonneg hTnn hw0
    have h5nn : 0 ≤ 5*R*R := by
      have hRR : 0 ≤ R*R := Int.mul_nonneg hR0 hR0
      exact Int.mul_nonneg (by omega : (0:Int) ≤ 5*R) hR0
    exact Int.mul_le_mul hSx hTw hTw_nn h5nn
  -- product bound in exact forms
  have hprod' : S*T*x*w ≤ (5*R*R)*(3*(T*T)) := by
    have eL : (S*x)*(T*w) = S*T*x*w := by ac_rfl
    rw [eL] at hprod
    exact hprod
  have h16 := Int.mul_le_mul_of_nonneg_left hprod' (by decide : (0:Int) ≤ 16)
  -- smallness of error bound
  have hsmall : 16*(5*R*R)*(3*(T*T)) * 20 ≤ (T*T*T) := by
    dsimp [T]
    rw [hRval]
    native_decide
  -- h16 : 16*(S*T*x*w) ≤ 16*((5*R*R)*(3*(T*T)))
  have h16' : 16*S*T*x*w ≤ 16*(5*R*R)*(3*(T*T)) := by
    have e1 : 16*(S*T*x*w) = 16*S*T*x*w := by ac_rfl
    have e2 : 16*((5*R*R)*(3*(T*T))) = 16*(5*R*R)*(3*(T*T)) := by ac_rfl
    rw [e1, e2] at h16; exact h16
  -- SL^2 lower
  have hSL_expand : S*(L*L) = u*(w*w) - 16*S*T*x*w + 64*S*(T*T) := by
    rw [hLsqq]
    have e1 : S*((x*w)*(x*w)) = u*(w*w) := by dsimp [u]; ac_rfl
    have e2 : S*(16*T*(x*w)) = 16*S*T*x*w := by ac_rfl
    have e3 : S*(64*(T*T)) = 64*S*(T*T) := by ac_rfl
    rw [Int.mul_add, Int.mul_sub, e1, e2, e3]
  have h64term : 0 ≤ 64*S*(T*T) := by
    have hTT : 0 ≤ T*T := Int.mul_nonneg hTnn hTnn
    have h64S : 0 ≤ 64*S := Int.mul_nonneg (by decide : (0:Int) ≤ 64) hS0
    exact Int.mul_nonneg h64S hTT
  have hSL_low : u*(w*w) - 16*S*T*x*w ≤ S*(L*L) := by
    rw [hSL_expand]; omega
  -- lower bound u w^2 >= (5/4) T^3 i.e. 4*u*w*w >=5*T³
  have huw_ge : 5*(T*T*T) ≤ 4*(u*w*w) := by
    dsimp [w]; exact hmin
  -- 20*SL^2 >= 24 T^3
  have h20_low : 24*(T*T*T) ≤ 20*(S*(L*L)) := by
    have h16'' : 20*(16*S*T*x*w) ≤ T*T*T := by
      have := Int.mul_le_mul_of_nonneg_left h16' (by decide : (0:Int) ≤ 20)
      have e1 : 20*(16*S*T*x*w) = 20*(16*S*T*x*w) := rfl
      -- from hsmall: 16*(5R²)*(3T²)*20 ≤T³; h bound matches
      have e2 : 20*(16*(5*R*R)*(3*(T*T))) ≤ T*T*T := by
        have e : 20*(16*(5*R*R)*(3*(T*T))) = 16*(5*R*R)*(3*(T*T))*20 := by ac_rfl
        rw [e]; exact hsmall
      exact Int.le_trans this e2
    -- 20*SL² ≥20*(u w² -16STxw)
    have hmul := Int.mul_le_mul_of_nonneg_left hSL_low (by decide : (0:Int) ≤ 20)
    -- hmul: 20*(uww-err) ≤20*SL²
    have hexp20 : 20*(u*(w*w) - 16*S*T*x*w) = 20*(u*(w*w)) - 20*(16*S*T*x*w) := by rw [Int.mul_sub]
    rw [hexp20] at hmul
    have h25 : 25*(T*T*T) ≤ 20*(u*(w*w)) := by
      -- from huw_ge: 5T³≤4uww multiply by5?
      have := Int.mul_le_mul_of_nonneg_left huw_ge (by decide : (0:Int) ≤ 5)
      have e1 : 5*(5*(T*T*T)) = 25*(T*T*T) := by omega
      have e2 : 5*(4*(u*w*w)) = 20*(u*(w*w)) := by
        have : 5*(4*(u*w*w)) = 20*(u*w*w) := by omega
        rw [this]; ac_rfl
      rw [e1, e2] at this; exact this
    omega
  -- relate S*(2Q4T)^2 to 4*S*Q4²*T²
  have hSsq' : 4*S*Q4*Q4*T*T ≥ S*(L*L) := by
    have e : S*((2*Q4*T)*(2*Q4*T)) = 4*S*Q4*Q4*T*T := by ac_rfl
    rw [e] at hSsq; exact hSsq
  have h20_high : 20*(S*(L*L)) ≤ 20*(4*S*Q4*Q4*T*T) :=
    Int.mul_le_mul_of_nonneg_left hSsq' (by decide : (0:Int) ≤ 20)
  -- conclude
  have hchain : 24*(T*T*T) ≤ 20*(4*S*Q4*Q4*T*T) := Int.le_trans h20_low h20_high
  have hfinal6 : 6*(T*T*T) ≤ 20*S*Q4*Q4*T*T := by
    have e1 : 24*(T*T*T) = (4:Int)*(6*(T*T*T)) := by omega
    have e2 : 20*(4*S*Q4*Q4*T*T) = (4:Int)*(20*S*Q4*Q4*T*T) := by ac_rfl
    rw [e1, e2] at hchain
    omega
  have eL : 6*(T*T*T) = (6*T)*(T*T) := by ac_rfl
  have eR : 20*S*Q4*Q4*T*T = (20*S*Q4*Q4)*(T*T) := by ac_rfl
  rw [eL, eR] at hfinal6
  have hT2pos : 0 < T*T := Int.mul_pos hTpos hTpos
  have hcancel := Int.le_of_mul_le_mul_right hfinal6 hT2pos
  have e1 : 6*T = 2*(3*T) := by omega
  have e2 : 20*S*Q4*Q4 = 2*(10*(S*(Q4*Q4))) := by ac_rfl
  rw [e1, e2] at hcancel
  have hfin := Int.le_of_mul_le_mul_left hcancel (by decide : (0:Int) < 2)
  have eg : 10*(S*(Q4*Q4)) = 10*(S*Q4*Q4) := by ac_rfl
  rw [eg] at hfin
  exact hfin


theorem add_sq_expand (a b : Int) : (a+b)*(a+b) = a*a + 2*(a*b) + b*b := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm b a]
  omega

theorem e_preserve_upper_core (R S x Q4 : Int) (hR : 0 < R) (hRval : R = 2^64)
    (hSlo : R ≤ S) (hShi : S ≤ 5*R) (hx0 : 0 ≤ x) (hxR : x < R)
    (hElo : 3*(R*R*R) ≤ 10*(S*(x*x))) (hEhi : 10*(S*(x*x)) ≤ 22*(R*R*R))
    (hL0 : 0 ≤ x*(3*(R*R*R) - S*(x*x)) - 8*(R*R*R))
    (hL : x*(3*(R*R*R) - S*(x*x)) - 8*(R*R*R) ≤ 2*Q4*(R*R*R))
    (hU : 2*Q4*(R*R*R) ≤ x*(3*(R*R*R) - S*(x*x)) + 8*(R*R*R)) :
    10*(S*Q4*Q4) ≤ 22*(R*R*R) := by
  let T : Int := R*R*R
  let u : Int := S*(x*x)
  let w : Int := 3*T - u
  let U : Int := x*w + 8*T
  change 10*(S*Q4*Q4) ≤ 22*T
  have hR0 : 0 ≤ R := by omega
  have hTpos : 0 < T := by dsimp [T]; exact Int.mul_pos (Int.mul_pos hR hR) hR
  have hTnn : 0 ≤ T := by omega
  have hS0 : 0 ≤ S := by omega
  have hElo' : 3*T ≤ 10*u := by dsimp [T, u]; exact hElo
  have hEhi' : 10*u ≤ 22*T := by dsimp [T, u]; exact hEhi
  have hL0' : 0 ≤ x*w - 8*T := by dsimp [w, T, u]; exact hL0
  have hL' : x*w - 8*T ≤ 2*Q4*T := by dsimp [w, T, u]; exact hL
  have hUdef : 2*Q4*T ≤ U := by dsimp [U, w, T, u]; exact hU
  have h2QT0 : 0 ≤ 2*Q4*T := by omega
  have hUnn : 0 ≤ U := by omega
  have hsq := sq_lt_sq_nn hUnn h2QT0 hUdef
  have hSsq : S*((2*Q4*T)*(2*Q4*T)) ≤ S*(U*U) :=
    Int.mul_le_mul_of_nonneg_left hsq hS0
  have hw0 : 0 ≤ w := by dsimp [w]; omega
  have hu0 : 0 ≤ u := by omega
  -- expand S*U^2
  have hUsq : U*U = (x*w)*(x*w) + 16*T*(x*w) + 64*(T*T) := by
    dsimp [U]
    have hs := add_sq_expand (x*w) (8*T)
    have e2 : 2*((x*w)*(8*T)) = 16*T*(x*w) := by
      have h : 2*((x*w)*(8*T)) = (x*w)*(16*T) := by ac_rfl
      rw [h]; ac_rfl
    have e3 : (8*T)*(8*T) = 64*(T*T) := by
      rw [mul_sq_scale 8 T]; omega
    rw [e2, e3] at hs
    exact hs
  have hSU_expand : S*(U*U) = u*(w*w) + 16*S*T*x*w + 64*S*(T*T) := by
    rw [hUsq]
    have e1 : S*((x*w)*(x*w)) = u*(w*w) := by dsimp [u]; ac_rfl
    have e2 : S*(16*T*(x*w)) = 16*S*T*x*w := by ac_rfl
    have e3 : S*(64*(T*T)) = 64*S*(T*T) := by ac_rfl
    rw [Int.mul_add, Int.mul_add, e1, e2, e3]
  -- product error bound
  have hSx : S*x ≤ 5*R*R := by
    have h := Int.mul_le_mul hShi (by omega : x ≤ R) (by omega : 0 ≤ x) (by omega : 0 ≤ 5*R)
    have e : (5*R)*R = 5*R*R := by ac_rfl
    rw [e] at h; exact h
  have hTw : T*w ≤ 3*(T*T) := by
    have h := Int.mul_le_mul_of_nonneg_left (by omega : w ≤ 3*T) hTnn
    have e : T*(3*T) = 3*(T*T) := by ac_rfl
    rwa [e] at h
  have h5nn : 0 ≤ 5*R*R := by
    have hRR : 0 ≤ R*R := Int.mul_nonneg hR0 hR0
    exact Int.mul_nonneg (by omega : (0:Int) ≤ 5*R) hR0
  have hprod : (S*x)*(T*w) ≤ (5*R*R)*(3*(T*T)) :=
    Int.mul_le_mul hSx hTw (Int.mul_nonneg hTnn hw0) h5nn
  have hprod' : S*T*x*w ≤ (5*R*R)*(3*(T*T)) := by
    have eL : (S*x)*(T*w) = S*T*x*w := by ac_rfl
    rw [eL] at hprod; exact hprod
  have h16 := Int.mul_le_mul_of_nonneg_left hprod' (by decide : (0:Int) ≤ 16)
  have h16' : 16*S*T*x*w ≤ 16*(5*R*R)*(3*(T*T)) := by
    have e1 : 16*(S*T*x*w) = 16*S*T*x*w := by ac_rfl
    have e2 : 16*((5*R*R)*(3*(T*T))) = 16*(5*R*R)*(3*(T*T)) := by ac_rfl
    rw [e1, e2] at h16; exact h16
  have hsmall : 16*(5*R*R)*(3*(T*T)) * 20 ≤ (T*T*T) := by
    dsimp [T]; rw [hRval]; native_decide
  have h16'' : 20*(16*S*T*x*w) ≤ T*T*T := by
    have hm := Int.mul_le_mul_of_nonneg_left h16' (by decide : (0:Int) ≤ 20)
    have e2 : 20*(16*(5*R*R)*(3*(T*T))) ≤ T*T*T := by
      have e : 20*(16*(5*R*R)*(3*(T*T))) = 16*(5*R*R)*(3*(T*T))*20 := by ac_rfl
      rw [e]; exact hsmall
    exact Int.le_trans hm e2
  -- 64 term bound
  have hSle : S ≤ 5*R := by omega
  have hTTnn : 0 ≤ T*T := Int.mul_nonneg hTnn hTnn
  have hS_TT : S*(T*T) ≤ (5*R)*(T*T) := Int.mul_le_mul_of_nonneg_right hSle hTTnn
  have h64raw : 64*S*(T*T) ≤ 64*(5*R)*(T*T) := by
    have hm := Int.mul_le_mul_of_nonneg_left hS_TT (by decide : (0:Int) ≤ 64)
    have e1 : 64*(S*(T*T)) = 64*S*(T*T) := by ac_rfl
    have e2 : 64*((5*R)*(T*T)) = 64*(5*R)*(T*T) := by ac_rfl
    rw [e1, e2] at hm; exact hm
  have hsmall2 : 20*(64*(5*R)*(T*T)) ≤ (T*T*T) := by
    dsimp [T]; rw [hRval]; native_decide
  have h64bound : 20*(64*S*(T*T)) ≤ (T*T*T) := by
    have hm := Int.mul_le_mul_of_nonneg_left h64raw (by decide : (0:Int) ≤ 20)
    have eL : 20*(64*S*(T*T)) = 20*(64*S*(T*T)) := rfl
    have eR : 20*(64*(5*R)*(T*T)) = 20*(64*(5*R)*(T*T)) := rfl
    have h := Int.le_trans hm hsmall2
    exact h
  -- max bound on u w^2
  have hmax := newton_dev_max_int T u hTpos hElo' hEhi'
  have huw_le : u*w*w ≤ 4*(T*T*T) := by dsimp [w]; exact hmax
  -- combine 20*S*U^2 ≤ 82 T^3
  have h20U : 20*(S*(U*U)) ≤ 82*(T*T*T) := by
    rw [hSU_expand]
    -- 20*(uww + err1 + err2)
    have e : 20*(u*(w*w) + 16*S*T*x*w + 64*S*(T*T))
        = 20*(u*(w*w)) + 20*(16*S*T*x*w) + 20*(64*S*(T*T)) := by
      rw [Int.mul_add, Int.mul_add]
    rw [e]
    have h20u : 20*(u*(w*w)) ≤ 80*(T*T*T) := by
      have hm := Int.mul_le_mul_of_nonneg_left huw_le (by decide : (0:Int) ≤ 20)
      have e1 : 20*(u*w*w) = 20*(u*(w*w)) := by ac_rfl
      have e2 : 20*(4*(T*T*T)) = 80*(T*T*T) := by omega
      rw [e1, e2] at hm; exact hm
    omega
  have h10U : 10*(S*(U*U)) ≤ 41*(T*T*T) := by omega
  -- combine with Ssq
  have hSsq' : 4*S*Q4*Q4*T*T ≤ S*(U*U) := by
    have e : S*((2*Q4*T)*(2*Q4*T)) = 4*S*Q4*Q4*T*T := by ac_rfl
    rw [e] at hSsq; exact hSsq
  have h40 : 40*S*Q4*Q4*T*T ≤ 10*(S*(U*U)) := by
    have hm := Int.mul_le_mul_of_nonneg_left hSsq' (by decide : (0:Int) ≤ 10)
    have e : 10*(4*S*Q4*Q4*T*T) = 40*S*Q4*Q4*T*T := by ac_rfl
    rw [e] at hm; exact hm
  have hT3nn : 0 ≤ T*T*T := Int.mul_nonneg (Int.mul_nonneg hTnn hTnn) hTnn
  have h41 : 41*(T*T*T) ≤ 88*(T*T*T) :=
    Int.mul_le_mul_of_nonneg_right (by decide : (41:Int) ≤ 88) hT3nn
  have hchain : 40*S*Q4*Q4*T*T ≤ 88*(T*T*T) :=
    Int.le_trans h40 (Int.le_trans h10U h41)
  -- cancel 4*T^2
  have eL : 40*S*Q4*Q4*T*T = (10*(S*Q4*Q4))*(4*(T*T)) := by ac_rfl
  have eR : 88*(T*T*T) = (22*T)*(4*(T*T)) := by ac_rfl
  rw [eL, eR] at hchain
  have hpos : 0 < 4*(T*T) := Int.mul_pos (by decide : (0:Int) < 4) (Int.mul_pos hTpos hTpos)
  exact Int.le_of_mul_le_mul_right hchain hpos


theorem rxStepQ4_E_bounds (b : Rx) (xf : Nat) (hxf : xf < RB64)
    (hSlo : (RB64 : Int) ≤ rxToSigned b.normalize)
    (hShi : rxToSigned b.normalize ≤ 5 * (RB64 : Int))
    (hShi3 : 3 * (RB64 : Int) ≤ 2 * rxToSigned b.normalize)
    (hElo : 3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
      10 * (rxToSigned b.normalize * ((xf : Int) * (xf : Int))))
    (hEhi : 10 * (rxToSigned b.normalize * ((xf : Int) * (xf : Int))) ≤
      22 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int))) :
    3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
        10 * (rxToSigned b.normalize * rxStepQ4 b xf * rxStepQ4 b xf) ∧
      10 * (rxToSigned b.normalize * rxStepQ4 b xf * rxStepQ4 b xf) ≤
        22 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) := by
  let R : Int := (RB64 : Int)
  let S : Int := rxToSigned b.normalize
  let x : Int := (xf : Int)
  let Q : Int := rxStepQ4 b xf
  change 3*(R*R*R) ≤ 10*(S*Q*Q) ∧ 10*(S*Q*Q) ≤ 22*(R*R*R)
  have hR : 0 < R := by dsimp [R]; native_decide
  have hRval : R = 2^64 := by dsimp [R]
  have hx0 : 0 ≤ x := by dsimp [x]; exact Int.natCast_nonneg xf
  have hxR : x < R := by dsimp [x, R]; exact Int.ofNat_lt.mpr hxf
  have hElo' : 3*(R*R*R) ≤ 10*(S*(x*x)) := by dsimp [R, S, x]; exact hElo
  have hEhi' : 10*(S*(x*x)) ≤ 22*(R*R*R) := by dsimp [R, S, x]; exact hEhi
  have hShi' : S ≤ 5*R := by dsimp [R, S]; exact hShi
  have hSlo' : R ≤ S := by dsimp [R, S]; exact hSlo
  have hsh3' : 3*R ≤ 2*S := by dsimp [R, S]; exact hShi3
  have hL0 : 0 ≤ x*(3*(R*R*R) - S*(x*x)) - 8*(R*R*R) :=
    rxStepQ4_L_nonneg R S x hR hRval hx0 hShi' hElo' hEhi'
  have hclose := rxStepQ4_close_bounds b xf hxf hSlo hShi
  have hL' : x*(3*(R*R*R) - S*(x*x)) - 8*(R*R*R) ≤ 2*Q*(R*R*R) := hclose.1
  have hU' : 2*Q*(R*R*R) ≤ x*(3*(R*R*R) - S*(x*x)) + 8*(R*R*R) := hclose.2
  have hlow := e_preserve_lower_core R S x Q hR hRval hSlo' hShi' hx0 hxR hElo' hEhi' hL0 hL'
  have hup := e_preserve_upper_core R S x Q hR hRval hSlo' hShi' hx0 hxR hElo' hEhi' hL0 hL' hU'
  -- hlow : 3*(R*R*R) ≤10*(S*(Q*Q))? goal target grouping S*(Q*Q) matches
  constructor
  · exact hlow
  · exact hup


theorem rxSqrtStep_E_bounds (b : Rx) (xf : Nat) (hxf : xf < RB64)
    (hSlo : (RB64 : Int) ≤ rxToSigned b.normalize)
    (hShi : rxToSigned b.normalize < 5 * (RB64 : Int))
    (hShi3 : 3 * (RB64 : Int) ≤ 2 * rxToSigned b.normalize)
    (hElo : 3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
      10 * (rxToSigned b.normalize * ((xf : Int) * (xf : Int))))
    (hEhi : 10 * (rxToSigned b.normalize * ((xf : Int) * (xf : Int))) ≤
      22 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int))) :
    3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
        10 * (rxToSigned b.normalize * (rxSqrtStep b xf : Int) * (rxSqrtStep b xf : Int)) ∧
      10 * (rxToSigned b.normalize * (rxSqrtStep b xf : Int) * (rxSqrtStep b xf : Int)) ≤
        22 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) := by
  have hShi_le : rxToSigned b.normalize ≤ 5 * (RB64 : Int) := by omega
  have eL : rxToSigned b.normalize * (xf : Int) * (xf : Int) =
      rxToSigned b.normalize * ((xf : Int) * (xf : Int)) := by ac_rfl
  have hEloL : 3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
      10 * (rxToSigned b.normalize * (xf : Int) * (xf : Int)) := by rwa [eL]
  have hEhiL : 10 * (rxToSigned b.normalize * (xf : Int) * (xf : Int)) ≤
      22 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) := by rwa [eL]
  have hQ := rxStepQ4_E_bounds b xf hxf hSlo hShi_le hShi3 hElo hEhi
  have hstep := rxSqrtStep_eq_toNat b xf hxf hSlo hShi hShi3 hEloL hEhiL
  have hnb := rxStepQ4_num_bounds b xf hxf hSlo hShi_le hShi3 hEloL hEhiL
  have hq4b := rxStepQ4_bounds_of_num b xf hnb.1 hnb.2
  have hQ4nn : 0 ≤ rxStepQ4 b xf := hq4b.1
  have htoNat : ((rxStepQ4 b xf).toNat : Int) = rxStepQ4 b xf := Int.toNat_of_nonneg hQ4nn
  constructor
  · rw [hstep, htoNat]; exact hQ.1
  · rw [hstep, htoNat]; exact hQ.2

theorem rxSqrtInit_E_bounds (S : Int) (hSlo : (RB64 : Int) ≤ S)
    (hShi : S ≤ 5 * (RB64 : Int)) :
    3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
        10 * (S * ((rxSqrtInit : Int) * (rxSqrtInit : Int))) ∧
      10 * (S * ((rxSqrtInit : Int) * (rxSqrtInit : Int))) ≤
        22 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) := by
  let R : Int := (RB64 : Int)
  let x0 : Int := (rxSqrtInit : Int)
  change 3*(R*R*R) ≤ 10*(S*(x0*x0)) ∧ 10*(S*(x0*x0)) ≤ 22*(R*R*R)
  have hx2 : 0 ≤ x0*x0 := square_nonneg_int x0
  have h1 : R*(x0*x0) ≤ S*(x0*x0) :=
    Int.mul_le_mul_of_nonneg_right hSlo hx2
  have h2 : S*(x0*x0) ≤ (5*R)*(x0*x0) :=
    Int.mul_le_mul_of_nonneg_right hShi hx2
  have hc1 : 3*(R*R*R) ≤ 10*(R*(x0*x0)) := by
    dsimp [R, x0]; native_decide
  have hc2 : 10*((5*R)*(x0*x0)) ≤ 22*(R*R*R) := by
    dsimp [R, x0]; native_decide
  have hm1 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0:Int) ≤ 10)
  have hm2 := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0:Int) ≤ 10)
  constructor
  · have e : 10*(R*(x0*x0)) = 10*(R*(x0*x0)) := rfl
    exact Int.le_trans hc1 hm1
  · have e : 10*((5*R)*(x0*x0)) = 10*((5*R)*(x0*x0)) := rfl
    exact Int.le_trans hm2 hc2


theorem rxSqrt_lower_of_E (R S x : Int) (hR : 0 < R) (hRval : R = 2^64)
    (hShi : S ≤ 5*R) (hx0 : 0 ≤ x)
    (hElo : 3*(R*R*R) ≤ 10*(S*(x*x))) :
    (2^58 : Int) ≤ x := by
  have hR0 : 0 ≤ R := by omega
  have hx2 : 0 ≤ x*x := square_nonneg_int x
  have hSx : S*(x*x) ≤ (5*R)*(x*x) :=
    Int.mul_le_mul_of_nonneg_right hShi hx2
  have h10 := Int.mul_le_mul_of_nonneg_left hSx (by decide : (0:Int) ≤ 10)
  have hchain : 3*(R*R*R) ≤ (10*(5*R))*(x*x) := by
    have h := Int.le_trans hElo h10
    have eR : 10*((5*R)*(x*x)) = (10*(5*R))*(x*x) := by ac_rfl
    rw [eR] at h; exact h
  -- rewrite as R*(3*(R*R)) ≤ R*(50*(x*x))
  have hchain' : R*(3*(R*R)) ≤ R*(50*(x*x)) := by
    have eL : R*(3*(R*R)) = 3*(R*R*R) := by ac_rfl
    have eR : R*(50*(x*x)) = (10*(5*R))*(x*x) := by
      rw [← Int.mul_assoc R 50 (x*x)]
      have hcoef : R*50 = 10*(5*R) := by omega
      rw [hcoef]
    rw [eL, eR]; exact hchain
  have hcancel := Int.le_of_mul_le_mul_left hchain' hR
  -- hcancel : 3*(R*R) ≤ 50*(x*x)
  by_cases hge : (2^58 : Int) ≤ x
  · exact hge
  · exfalso
    have hlt : x < (2^58 : Int) := by omega
    have hsq := sq_lt_sq_of_lt_nn hx0 hlt
    have hclosed : 50*((2^58 : Int)*(2^58 : Int)) < 3*(R*R) := by
      rw [hRval]; native_decide
    -- chain: 3R² ≤50x² <50*(2^58)^2 <3R²
    have hlt2 : 50*(x*x) < 50*((2^58 : Int)*(2^58 : Int)) :=
      Int.mul_lt_mul_of_pos_left hsq (by decide : (0:Int) < 50)
    omega


theorem rxSqrtIter_E_bounds (b : Rx) (k : Nat)
    (hSlo : (RB64 : Int) ≤ rxToSigned b.normalize)
    (hShi : rxToSigned b.normalize < 5 * (RB64 : Int))
    (hShi3 : 3 * (RB64 : Int) ≤ 2 * rxToSigned b.normalize) :
    3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
        10 * (rxToSigned b.normalize * (rxSqrtIter k b rxSqrtInit : Int) *
          (rxSqrtIter k b rxSqrtInit : Int)) ∧
      10 * (rxToSigned b.normalize * (rxSqrtIter k b rxSqrtInit : Int) *
          (rxSqrtIter k b rxSqrtInit : Int)) ≤
        22 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) := by
  induction k with
  | zero =>
      have hShi_le : rxToSigned b.normalize ≤ 5 * (RB64 : Int) := by omega
      have h := rxSqrtInit_E_bounds (rxToSigned b.normalize) hSlo hShi_le
      have e : rxToSigned b.normalize * (rxSqrtInit : Int) * (rxSqrtInit : Int) =
          rxToSigned b.normalize * ((rxSqrtInit : Int) * (rxSqrtInit : Int)) := by ac_rfl
      simpa [rxSqrtIter, e] using h
  | succ k ih =>
      have hShi_le : rxToSigned b.normalize ≤ 5 * (RB64 : Int) := by omega
      have hElo0 : 3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
          10 * (rxToSigned b.normalize *
            ((rxSqrtIter k b rxSqrtInit : Int) * (rxSqrtIter k b rxSqrtInit : Int))) := by
        have e : rxToSigned b.normalize * (rxSqrtIter k b rxSqrtInit : Int) *
            (rxSqrtIter k b rxSqrtInit : Int) =
            rxToSigned b.normalize *
            ((rxSqrtIter k b rxSqrtInit : Int) * (rxSqrtIter k b rxSqrtInit : Int)) := by ac_rfl
        rw [← e]; exact ih.1
      have hEhi0 : 10 * (rxToSigned b.normalize *
            ((rxSqrtIter k b rxSqrtInit : Int) * (rxSqrtIter k b rxSqrtInit : Int))) ≤
          22 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) := by
        have e : rxToSigned b.normalize * (rxSqrtIter k b rxSqrtInit : Int) *
            (rxSqrtIter k b rxSqrtInit : Int) =
            rxToSigned b.normalize *
            ((rxSqrtIter k b rxSqrtInit : Int) * (rxSqrtIter k b rxSqrtInit : Int)) := by ac_rfl
        rw [← e]; exact ih.2
      have hxfk : rxSqrtIter k b rxSqrtInit < RB64 :=
        rxSqrtIter_lt_B64 k b rxSqrtInit rxSqrtInit_lt_B64
      have hnext := rxSqrtStep_E_bounds b (rxSqrtIter k b rxSqrtInit) hxfk hSlo hShi hShi3 hElo0 hEhi0
      simpa [rxSqrtIter] using hnext

theorem rxSqrtIter8_lower (b : Rx)
    (hSlo : (RB64 : Int) ≤ rxToSigned b.normalize)
    (hShi : rxToSigned b.normalize < 5 * (RB64 : Int))
    (hShi3 : 3 * (RB64 : Int) ≤ 2 * rxToSigned b.normalize) :
    (2^58 : Nat) ≤ rxSqrtIter 8 b rxSqrtInit := by
  have hE := (rxSqrtIter_E_bounds b 8 hSlo hShi hShi3).1
  have e : rxToSigned b.normalize * (rxSqrtIter 8 b rxSqrtInit : Int) *
      (rxSqrtIter 8 b rxSqrtInit : Int) =
      rxToSigned b.normalize * ((rxSqrtIter 8 b rxSqrtInit : Int) *
        (rxSqrtIter 8 b rxSqrtInit : Int)) := by ac_rfl
  have hElo : 3 * ((RB64 : Int) * (RB64 : Int) * (RB64 : Int)) ≤
      10 * (rxToSigned b.normalize * ((rxSqrtIter 8 b rxSqrtInit : Int) *
        (rxSqrtIter 8 b rxSqrtInit : Int))) := by rw [← e]; exact hE
  have hxlow : (2^58 : Int) ≤ (rxSqrtIter 8 b rxSqrtInit : Int) :=
    rxSqrt_lower_of_E (RB64 : Int) (rxToSigned b.normalize)
      (rxSqrtIter 8 b rxSqrtInit : Int)
      (by native_decide) rfl (by omega) (Int.natCast_nonneg _) hElo
  omega

theorem rxShr12_normalize_id (a : Rx) : (rxShr12 a).normalize = rxShr12 a := by
  have hlo_lt : a.lo % RB32 < RB32 := Nat.mod_lt _ (by native_decide)
  have hmid_lt : a.mid % RB32 < RB32 := Nat.mod_lt _ (by native_decide)
  have hhi_lt : a.hi % RB32 < RB32 := Nat.mod_lt _ (by native_decide)
  have hlo' : (a.lo % RB32) / 2^12 + ((a.mid % RB32) % 2^12) * 2^20 < RB32 := by
    have h1 : (a.lo % RB32) / 2^12 < 2^20 := by
      have : RB32 = 2^20 * 2^12 := by native_decide
      rw [this] at hlo_lt; exact Nat.div_lt_of_lt_mul hlo_lt
    have h2 : (a.mid % RB32) % 2^12 < 2^12 := Nat.mod_lt _ (by native_decide)
    have h3 : ((a.mid % RB32) % 2^12) * 2^20 ≤ (2^12 - 1) * 2^20 := Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt h2)
    have h4 : (2^20 - 1) + (2^12 - 1) * 2^20 < RB32 := by native_decide
    omega
  have hmid' : (a.mid % RB32) / 2^12 + ((a.hi % RB32) % 2^12) * 2^20 < RB32 := by
    have h1 : (a.mid % RB32) / 2^12 < 2^20 := by
      have : RB32 = 2^20 * 2^12 := by native_decide
      rw [this] at hmid_lt; exact Nat.div_lt_of_lt_mul hmid_lt
    have h2 : (a.hi % RB32) % 2^12 < 2^12 := Nat.mod_lt _ (by native_decide)
    have h3 : ((a.hi % RB32) % 2^12) * 2^20 ≤ (2^12 - 1) * 2^20 := Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt h2)
    have h4 : (2^20 - 1) + (2^12 - 1) * 2^20 < RB32 := by native_decide
    omega
  have hhi' : (a.hi % RB32) / 2^12 < RB32 := by
    have := Nat.div_le_self (a.hi % RB32) (2^12)
    omega
  have hlx : ((a.lo % RB32) / 2^12 + ((a.mid % RB32) % 2^12) * 2^20) % RB32 =
      (a.lo % RB32) / 2^12 + ((a.mid % RB32) % 2^12) * 2^20 := Nat.mod_eq_of_lt hlo'
  have hmx : ((a.mid % RB32) / 2^12 + ((a.hi % RB32) % 2^12) * 2^20) % RB32 =
      (a.mid % RB32) / 2^12 + ((a.hi % RB32) % 2^12) * 2^20 := Nat.mod_eq_of_lt hmid'
  have hhx : (a.hi % RB32) / 2^12 % RB32 = (a.hi % RB32) / 2^12 := Nat.mod_eq_of_lt hhi'
  unfold rxShr12 Rx.normalize
  dsimp only
  rw [hlx, hmx, hhx]


theorem rxSqrtIter8_lower_fips (a : Rx) (haLo : 6328 ≤ a.hi) (haHi : a.hi ≤ 16822) :
    (2^58 : Nat) ≤ rxSqrtIter 8 (rxShr12 (a.normalize)) rxSqrtInit := by
  let b : Rx := rxShr12 (a.normalize)
  have hbid : b.normalize = b := rxShr12_normalize_id (a.normalize)
  have hb := rxShr12_fips_signed_bounds a haLo haHi
  have hbeq : b = rxShr12 a.normalize := by
    dsimp [b]
  have hSlo : (RB64 : Int) ≤ rxToSigned b.normalize := by rw [hbid, hbeq]; exact hb.1
  have hShi : rxToSigned b.normalize < 5 * (RB64 : Int) := by rw [hbid, hbeq]; exact hb.2
  have hShi3 : 3 * (RB64 : Int) ≤ 2 * rxToSigned b.normalize := by
    have hs := rxShr12_fips_signed_ge_three_halves a haLo haHi
    rw [hbid, hbeq]; exact hs
  exact rxSqrtIter8_lower b hSlo hShi hShi3

theorem rxSqrtSpec_fips_hi_bounds_unconditional (a : Rx)
    (haLo : 6328 ≤ a.hi) (haHi : a.hi ≤ 16822) :
    0 < (rxSqrtSpec a).hi ∧ (rxSqrtSpec a).hi < 2^31 :=
  rxSqrtSpec_fips_hi_bounds_of_iter_low a haLo haHi (rxSqrtIter8_lower_fips a haLo haHi)



end FixedPoint
