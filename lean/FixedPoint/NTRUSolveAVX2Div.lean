/-
  FixedPoint/NTRUSolveAVX2Div.lean

  Register-level word model for `avx2_fxr_div_x4`: bitwise intrinsics,
  the front-end absolute-value theorem, the wrapping sign-tail lemmas,
  the quotient bound `divQrAbs_le`, and the loop equality
  `avx2FxrDivX4Word_eq_loopSigned` / `avx2FxrDivX4Word_eq_model`
  (modulo `B64`) to `innerFxrDivModel`.
-/

import FixedPoint.NTRUSolveAVX2Mul

namespace FixedPoint

def wordXor64 (a b : Nat) : Nat := (a ^^^ b) % B64

def wordOr64 (a b : Nat) : Nat := (a ||| b) % B64

theorem wordXor64_of_lt {a b : Nat} (ha : a < B64) (hb : b < B64) :
    wordXor64 a b = a ^^^ b := by
  unfold wordXor64
  have h : a ^^^ b < B64 := by
    have hB : B64 = 2 ^ 64 := by decide
    rw [hB]
    exact Nat.xor_lt_two_pow (by omega) (by omega)
  exact Nat.mod_eq_of_lt h

def regXor64 (a b : Reg256) : Reg256 := fun i => wordXor64 (a i) (b i)
def regOr64 (a b : Reg256) : Reg256 := fun i => wordOr64 (a i) (b i)

def signedRawOf (v : Nat) : Int :=
  if v < 9223372036854775808 then (v : Int)
  else (v : Int) - (B64 : Int)

theorem nat_xor_all_ones (n a : Nat) (ha : a < 2 ^ n) :
    a ^^^ (2 ^ n - 1) = (2 ^ n - 1) - a := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hxor : (a ^^^ (2 ^ n - 1)).testBit i = !a.testBit i := by
      have hall : (2 ^ n - 1).testBit i = true := by
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hi
      have := Nat.testBit_xor a (2 ^ n - 1) i
      rw [hall] at this
      simpa using this
    have hsub : ((2 ^ n - 1) - a).testBit i = !a.testBit i := by
      have hsucc : (2 ^ n - 1) - a = 2 ^ n - (a + 1) := by omega
      rw [hsucc]
      have h := Nat.testBit_two_pow_sub_succ (x := a) (n := n) (i := i) (by omega)
      simp [hi] at h
      exact h
    rw [hxor, hsub]
  · have hxor : (a ^^^ (2 ^ n - 1)).testBit i = false := by
      have hall : (2 ^ n - 1).testBit i = false := by
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_false (by omega)
      have ha_i : a.testBit i = false := by
        have hni : n <= i := Nat.le_of_not_lt hi
        have : a < 2 ^ i := by
          have ha2 : a < 2 ^ n := ha
          have hpow : 2 ^ n <= 2 ^ i := Nat.pow_le_pow_right (by decide) hni
          omega
        exact Nat.testBit_lt_two_pow this
      have := Nat.testBit_xor a (2 ^ n - 1) i
      rw [hall, ha_i] at this
      simpa using this
    have hsub : ((2 ^ n - 1) - a).testBit i = false := by
      have hni : n <= i := Nat.le_of_not_lt hi
      have hlt : (2 ^ n - 1) - a < 2 ^ i := by
        have h1 : (2 ^ n - 1) - a < 2 ^ n := by omega
        have hpow : 2 ^ n <= 2 ^ i := Nat.pow_le_pow_right (by decide) hni
        omega
      exact Nat.testBit_lt_two_pow hlt
    rw [hxor, hsub]

def avx2FxrDivX4Word (yn yd : Nat) : Nat :=
  let ysn := wordSub64 0 (wordSrli64 yn 63)
  let ysd := wordSub64 0 (wordSrli64 yd 63)
  let ynAbs := wordSub64 (wordXor64 yn ysn) ysn
  let ydAbs := wordSub64 (wordXor64 yd ysd) ysd
  let st := innerDivRawLoop ynAbs ydAbs 64 0 (ynAbs / 2 ^ 31)
  let qr := if ydAbs <= st.2 then st.1 + 1 else st.1
  let ysn2 := wordXor64 ysn ysd
  wordSub64 (wordXor64 qr ysn2) ysn2

theorem avx2FxrDivX4Word_abs (yn : Nat) (hyn : yn < B64) :
    wordSub64 (wordXor64 yn (wordSub64 0 (wordSrli64 yn 63)))
      (wordSub64 0 (wordSrli64 yn 63)) = (signedRawOf yn).natAbs := by
  by_cases h : yn < 9223372036854775808
  · have hsr : wordSrli64 yn 63 = 0 := by
      unfold wordSrli64
      have hpow : 2 ^ 63 = 9223372036854775808 := by decide
      have : yn / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
      simpa [hpow] using this
    have hysn : wordSub64 0 (wordSrli64 yn 63) = 0 := by
      unfold wordSub64; rw [hsr]; simp
    have hxor : wordXor64 yn 0 = yn := by
      unfold wordXor64
      rw [Nat.xor_zero]
      exact Nat.mod_eq_of_lt hyn
    rw [hysn, hxor]
    unfold wordSub64
    have heq : (yn + B64 - 0) % B64 = yn := by
      have : yn + B64 - 0 = B64 + yn := by omega
      rw [this]
      have : B64 + yn = 1 * B64 + yn := by omega
      rw [this]
      rw [Nat.mul_add_mod_self_right 1 B64 yn]
      exact Nat.mod_eq_of_lt hyn
    rw [heq]
    unfold signedRawOf
    rw [if_pos h]
    rfl
  · have hsr : wordSrli64 yn 63 = 1 := by
      unfold wordSrli64
      have hpow : 2 ^ 63 = 9223372036854775808 := by decide
      have h1 : 1 <= yn / 2 ^ 63 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
      have h2 : yn / 2 ^ 63 < 2 := Nat.div_lt_of_lt_mul hyn
      omega
    have hysn : wordSub64 0 (wordSrli64 yn 63) = B64 - 1 := by
      unfold wordSub64
      rw [hsr]
      have heq : 0 + B64 - 1 = B64 - 1 := by omega
      rw [heq]
      have hB : B64 - 1 < B64 := by omega
      exact Nat.mod_eq_of_lt hB
    have hxor : wordXor64 yn (B64 - 1) = B64 - 1 - yn := by
      unfold wordXor64
      have hcomp : yn ^^^ (B64 - 1) = (B64 - 1) - yn :=
        nat_xor_all_ones 64 yn (by omega)
      rw [hcomp]
      have hlt2 : (B64 - 1) - yn < B64 := by omega
      exact Nat.mod_eq_of_lt hlt2
    rw [hysn, hxor]
    unfold wordSub64
    have hnum : (B64 - 1 - yn) + B64 - (B64 - 1) = B64 - yn := by omega
    rw [hnum]
    have hlt : B64 - yn < B64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    unfold signedRawOf
    rw [if_neg h]
    grind

-- Sign-tail wrapping lemmas.
theorem avx2FxrDivX4_signTail_same (qr : Nat) (hqr : qr < B64) :
    wordSub64 (wordXor64 qr 0) 0 = qr := by
  have hxor : wordXor64 qr 0 = qr := by
    unfold wordXor64
    rw [Nat.xor_zero]
    exact Nat.mod_eq_of_lt hqr
  rw [hxor]
  unfold wordSub64
  have heq : (qr + B64 - 0) % B64 = qr := by
    have : qr + B64 - 0 = B64 + qr := by omega
    rw [this]
    have : B64 + qr = 1 * B64 + qr := by omega
    rw [this]
    rw [Nat.mul_add_mod_self_right 1 B64 qr]
    exact Nat.mod_eq_of_lt hqr
  exact heq

theorem avx2FxrDivX4_signTail_diff (qr : Nat) (hqr : 0 < qr) (hqr2 : qr < B64) :
    wordSub64 (wordXor64 qr (B64 - 1)) (B64 - 1) = B64 - qr := by
  have hxor : wordXor64 qr (B64 - 1) = B64 - 1 - qr := by
    unfold wordXor64
    have hcomp : qr ^^^ (B64 - 1) = (B64 - 1) - qr :=
      nat_xor_all_ones 64 qr (by omega)
    rw [hcomp]
    have hlt2 : (B64 - 1) - qr < B64 := by omega
    exact Nat.mod_eq_of_lt hlt2
  unfold wordSub64
  rw [hxor]
  have hnum : (B64 - 1 - qr) + B64 - (B64 - 1) = B64 - qr := by omega
  rw [hnum]
  have hlt : B64 - qr < B64 := by omega
  exact Nat.mod_eq_of_lt hlt

end FixedPoint




namespace FixedPoint

-- Helper: the signed model's result as a Nat (mod B64)

end FixedPoint


namespace FixedPoint

-- The full loop equality: avx2FxrDivX4Word reduces to the signed model.
-- Strategy: show the loop body is identical (via abs equality) and the
-- sign tail matches (via sign-tail lemmas).

end FixedPoint

namespace FixedPoint

end FixedPoint

namespace FixedPoint

-- Try using simp with zeta to unfold let bindings

end FixedPoint

namespace FixedPoint

end FixedPoint

namespace FixedPoint

end FixedPoint

namespace FixedPoint

end FixedPoint

namespace FixedPoint

-- Parameterized version: takes the sign masks as explicit arguments.
-- This allows the sign-tail lemmas to be applied directly.
def avx2FxrDivX4WordParam (qr ysn ysd : Nat) : Nat :=
  wordSub64 (wordXor64 qr (wordXor64 ysn ysd)) (wordXor64 ysn ysd)

-- avx2FxrDivX4Word equals avx2FxrDivX4WordParam applied to its
-- internally computed sign masks.
theorem avx2FxrDivX4Word_eq_param (yn yd : Nat) :
    avx2FxrDivX4Word yn yd =
      avx2FxrDivX4WordParam
        (let ynAbs := wordSub64 (wordXor64 yn (wordSub64 0 (wordSrli64 yn 63))) (wordSub64 0 (wordSrli64 yn 63))
         let ydAbs := wordSub64 (wordXor64 yd (wordSub64 0 (wordSrli64 yd 63))) (wordSub64 0 (wordSrli64 yd 63))
         let st := innerDivRawLoop ynAbs ydAbs 64 0 (ynAbs / 2 ^ 31)
         if ydAbs <= st.2 then st.1 + 1 else st.1)
        (wordSub64 0 (wordSrli64 yn 63))
        (wordSub64 0 (wordSrli64 yd 63)) := by
  unfold avx2FxrDivX4Word avx2FxrDivX4WordParam
  rfl

end FixedPoint

namespace FixedPoint

end FixedPoint

namespace FixedPoint

end FixedPoint

namespace FixedPoint

-- Sign mask is either 0 or B64-1.
theorem signMask_is_0_or_all (v : Nat) (hv : v < B64) :
    wordSub64 0 (wordSrli64 v 63) = 0 ∨
    wordSub64 0 (wordSrli64 v 63) = B64 - 1 := by
  by_cases h : v < 9223372036854775808
  · left
    unfold wordSub64 wordSrli64
    have hpow : 2 ^ 63 = 9223372036854775808 := by decide
    have : v / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
    simp [this]
  · right
    unfold wordSub64 wordSrli64
    have hpow : 2 ^ 63 = 9223372036854775808 := by decide
    have h1 : 1 <= v / 2 ^ 63 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
    have h2 : v / 2 ^ 63 < 2 := Nat.div_lt_of_lt_mul hv
    have : v / 2 ^ 63 = 1 := by omega
    simp [this]

-- The sign mask is 0 iff the value is non-negative (signed).
theorem signMask_zero_iff_nonneg (v : Nat) (hv : v < B64) :
    (wordSub64 0 (wordSrli64 v 63) = 0) ↔ (signedRawOf v >= 0) := by
  by_cases h : v < 9223372036854775808
  · constructor
    · intro _; unfold signedRawOf; rw [if_pos h]; omega
    · intro _; unfold wordSub64 wordSrli64
      have : v / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
  · constructor
    · intro h0; unfold wordSub64 wordSrli64 at h0
      have : v / 2 ^ 63 = 1 := by
        have hpow : 2 ^ 63 = 9223372036854775808 := by decide
        have h1 : 1 <= v / 2 ^ 63 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
        have h2 : v / 2 ^ 63 < 2 := Nat.div_lt_of_lt_mul hv
        omega
      simp [this] at h0
    · intro hneg; unfold signedRawOf at hneg
      by_cases hh : v < 9223372036854775808
      · simp [hh] at hneg; omega
      · omega

end FixedPoint

namespace FixedPoint

end FixedPoint

namespace FixedPoint

-- The sign-tail equals the signed model's sign application.

end FixedPoint

namespace FixedPoint

end FixedPoint

namespace FixedPoint

-- Try to prove by calc

end FixedPoint

namespace FixedPoint

end FixedPoint

namespace FixedPoint

end FixedPoint

namespace FixedPoint

-- Use conv to manually rewrite the sign masks

end FixedPoint

namespace FixedPoint

end FixedPoint

namespace FixedPoint

-- Use conv to manually rewrite

end FixedPoint

namespace FixedPoint

end FixedPoint


namespace FixedPoint

-- Restructured: expose qr as an explicit parameter.
-- avx2FxrDivX4WordParam qr ysn ysd is the sign-tail with explicit qr.
-- avx2FxrDivX4Word yn yd = avx2FxrDivX4WordParam (computed qr) (computed ysn) (computed ysd)
-- by definition (avx2FxrDivX4Word_eq_param, already proven).

-- Now prove that for any qr, ysn, ysd satisfying the right conditions,
-- the sign tail equals the signed model's sign application.

end FixedPoint

namespace FixedPoint

end FixedPoint

namespace FixedPoint

-- The sign masks are 0 or B64-1.
theorem signMask_values (v : Nat) (hv : v < B64) :
    wordSub64 0 (wordSrli64 v 63) = 0 ∨
    wordSub64 0 (wordSrli64 v 63) = B64 - 1 := by
  exact signMask_is_0_or_all v hv

-- The sign mask is 0 iff non-negative.
theorem signMask_zero (v : Nat) (hv : v < B64) :
    (wordSub64 0 (wordSrli64 v 63) = 0) ↔ (signedRawOf v ≥ 0) := by
  exact signMask_zero_iff_nonneg v hv

end FixedPoint

namespace FixedPoint

-- Define computed values as separate functions.
def avx2DivYsn (yn : Nat) : Nat := wordSub64 0 (wordSrli64 yn 63)
def avx2DivYsd (yd : Nat) : Nat := wordSub64 0 (wordSrli64 yd 63)
def avx2DivQr (yn yd : Nat) : Nat :=
  let ynAbs := (signedRawOf yn).natAbs
  let ydAbs := (signedRawOf yd).natAbs
  let st := innerDivRawLoop ynAbs ydAbs 64 0 (ynAbs / 2 ^ 31)
  if ydAbs <= st.2 then st.1 + 1 else st.1

-- The loop equality using the parameterized version.

end FixedPoint

namespace FixedPoint

-- Restructured version: qr is an explicit parameter.
-- The original avx2FxrDivX4Word computes qr internally;
-- this version takes it as an argument for easier proof.
def avx2FxrDivX4WordQr (yn yd qr : Nat) : Nat :=
  let ysn := wordSub64 0 (wordSrli64 yn 63)
  let ysd := wordSub64 0 (wordSrli64 yd 63)
  let ysn2 := wordXor64 ysn ysd
  wordSub64 (wordXor64 qr ysn2) ysn2

-- avx2FxrDivX4Word equals avx2FxrDivX4WordQr with the computed qr.
theorem avx2FxrDivX4Word_eq_Qr (yn yd : Nat) :
    avx2FxrDivX4Word yn yd =
      avx2FxrDivX4WordQr yn yd
        (let ynAbs := wordSub64 (wordXor64 yn (wordSub64 0 (wordSrli64 yn 63))) (wordSub64 0 (wordSrli64 yn 63))
         let ydAbs := wordSub64 (wordXor64 yd (wordSub64 0 (wordSrli64 yd 63))) (wordSub64 0 (wordSrli64 yd 63))
         let st := innerDivRawLoop ynAbs ydAbs 64 0 (ynAbs / 2 ^ 31)
         if ydAbs <= st.2 then st.1 + 1 else st.1) := by
  unfold avx2FxrDivX4Word avx2FxrDivX4WordQr
  rfl

end FixedPoint

namespace FixedPoint

theorem emod_nat_toNat (n : Nat) :
    (((n:Int) % (B64:Int))).toNat = n % B64 := by
  rw [← Int.natCast_emod]; exact Int.toNat_natCast _

theorem emod_neg_toNat (n : Nat) (hn : n ≤ B64) :
    (((-(n:Int)) % (B64:Int))).toNat = (B64 - n) % B64 := by
  have hcong : (-(n:Int)) % (B64:Int) = ((B64 - n : Nat) : Int) % (B64:Int) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    have hsub : (-(n:Int)) - ((B64 - n : Nat) : Int) = -(B64:Int) := by omega
    rw [hsub]
    apply Int.emod_eq_zero_of_dvd
    exact ⟨-1, by omega⟩
  rw [hcong, ← Int.natCast_emod]; exact Int.toNat_natCast _

theorem xor_sub_same_mod (qr : Nat) :
    wordSub64 (wordXor64 qr 0) 0 = qr % B64 := by
  unfold wordXor64 wordSub64
  rw [Nat.xor_zero]
  have h : (qr % B64 + B64 - 0) = (qr % B64) + B64 := by omega
  rw [h, Nat.add_mod_right, Nat.mod_mod]

theorem xor_sub_diff_mod (qr : Nat) (hqr : qr ≤ B64) :
    wordSub64 (wordXor64 qr (B64 - 1)) (B64 - 1) = (B64 - qr) % B64 := by
  by_cases hlt : qr < B64
  · by_cases h0 : qr = 0
    · subst h0
      have hx : wordXor64 0 (B64 - 1) = B64 - 1 := by decide
      rw [hx]
      have hz : wordSub64 (B64 - 1) (B64 - 1) = 0 := by decide
      rw [hz]; simp
    · have hpos : 0 < qr := Nat.pos_of_ne_zero h0
      rw [avx2FxrDivX4_signTail_diff qr hpos hlt]
      have : B64 - qr < B64 := by omega
      rw [Nat.mod_eq_of_lt this]
  · have heq : qr = B64 := by omega
    subst heq
    have hx : wordXor64 B64 (B64 - 1) = B64 - 1 := by decide
    rw [hx]
    have hz : wordSub64 (B64 - 1) (B64 - 1) = 0 := by decide
    rw [hz]; simp

theorem signTail_mod (qr ysn ysd : Nat) (hqr : qr ≤ B64)
    (hysn : ysn = 0 ∨ ysn = B64 - 1) (hysd : ysd = 0 ∨ ysd = B64 - 1) :
    wordSub64 (wordXor64 qr (wordXor64 ysn ysd)) (wordXor64 ysn ysd) =
      ((if (ysn = 0) = (ysd = 0) then (qr : Int) else -(qr : Int)) % (B64 : Int)).toNat := by
  have hne : (B64 - 1 : Nat) ≠ 0 := by decide
  rcases hysn with rfl | rfl <;> rcases hysd with rfl | rfl
  · have hx : wordXor64 0 0 = 0 := by decide
    rw [hx, xor_sub_same_mod]
    have hif : ((0 = 0) = (0 = 0)) := rfl
    rw [if_pos hif, emod_nat_toNat]
  · have hx : wordXor64 0 (B64 - 1) = B64 - 1 := by decide
    rw [hx, xor_sub_diff_mod qr hqr]
    have hif : ¬ (((0:Nat) = 0) = ((B64 - 1) = 0)) := by simp [hne]
    rw [if_neg hif, emod_neg_toNat qr hqr]
  · have hx : wordXor64 (B64 - 1) 0 = B64 - 1 := by decide
    rw [hx, xor_sub_diff_mod qr hqr]
    have hif : ¬ ((((B64 - 1):Nat) = 0) = ((0:Nat) = 0)) := by simp [hne]
    rw [if_neg hif, emod_neg_toNat qr hqr]
  · have hx : wordXor64 (B64 - 1) (B64 - 1) = 0 := by decide
    rw [hx, xor_sub_same_mod]
    have hif : ((((B64 - 1):Nat) = 0) = ((B64 - 1) = 0)) := rfl
    rw [if_pos hif, emod_nat_toNat]

def divQrAbs (n d : Int) : Nat :=
  let ax := n.natAbs
  let ay := d.natAbs
  let st := innerDivRawLoop ax ay 64 0 (ax / 2 ^ 31)
  if ay ≤ st.2 then st.1 + 1 else st.1

theorem divQrAbs_le (n d : Int) (hd : d ≠ 0)
    (hinit : n.natAbs / 2 ^ 31 < 2 * d.natAbs) :
    divQrAbs n d ≤ B64 := by
  unfold divQrAbs
  dsimp only
  have hay : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hgt : n.natAbs < 2 ^ 32 * d.natAbs := by
    have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 31)).mp hinit
    have he : 2 * d.natAbs * 2 ^ 31 = 2 ^ 32 * d.natAbs := by
      have h32 : (2:Nat) ^ 32 = 2 ^ 31 * 2 := by decide
      rw [h32]; ac_rfl
    rwa [he] at h
  have hlt2 : n.natAbs * 2 ^ 32 < B64 * d.natAbs := by
    have h1 := Nat.mul_lt_mul_of_pos_right hgt (by decide : 0 < 2 ^ 32)
    have he : (2 ^ 32 * d.natAbs) * 2 ^ 32 = B64 * d.natAbs := by
      have hB : B64 = 2 ^ 32 * 2 ^ 32 := by decide
      rw [hB]; ac_rfl
    rwa [he] at h1
  have hq0lt : (n.natAbs * 2 ^ 32) / d.natAbs < B64 :=
    (Nat.div_lt_iff_lt_mul hay).mpr hlt2
  have hfin := innerDivRawLoop_final n.natAbs d.natAbs hay hinit
  rw [hfin.1, hfin.2]
  by_cases hcond : d.natAbs ≤ 2 * ((n.natAbs * 2 ^ 32) % d.natAbs)
  · rw [if_pos hcond]; omega
  · rw [if_neg hcond]; omega


theorem avx2FxrDivX4Word_eq_loopSigned (yn yd : Nat)
    (hyn : yn < B64) (hyd : yd < B64) (hyd0 : yd ≠ 0)
    (hinit : (signedRawOf yn).natAbs / 2 ^ 31 < 2 * (signedRawOf yd).natAbs) :
    avx2FxrDivX4Word yn yd =
      (innerFxrDivLoopSigned (signedRawOf yn) (signedRawOf yd) % (B64 : Int)).toNat := by
  have ha := avx2FxrDivX4Word_abs yn hyn
  have hb := avx2FxrDivX4Word_abs yd hyd
  have hd0 : signedRawOf yd ≠ 0 := by
    unfold signedRawOf
    by_cases h : yd < 9223372036854775808
    · rw [if_pos h]; intro hh; apply hyd0; omega
    · rw [if_neg h]; intro hh; omega
  unfold avx2FxrDivX4Word
  dsimp only
  simp only [ha, hb]
  unfold innerFxrDivLoopSigned
  rw [dif_neg hd0]
  dsimp only
  change
    wordSub64
      (wordXor64 (divQrAbs (signedRawOf yn) (signedRawOf yd))
        (wordXor64 (wordSub64 0 (wordSrli64 yn 63)) (wordSub64 0 (wordSrli64 yd 63))))
      (wordXor64 (wordSub64 0 (wordSrli64 yn 63)) (wordSub64 0 (wordSrli64 yd 63))) =
    ((if (signedRawOf yn < 0) = (signedRawOf yd < 0) then
        (divQrAbs (signedRawOf yn) (signedRawOf yd) : Int)
      else -(divQrAbs (signedRawOf yn) (signedRawOf yd) : Int)) % (B64 : Int)).toNat
  let Q : Nat := divQrAbs (signedRawOf yn) (signedRawOf yd)
  change
    wordSub64
      (wordXor64 Q
        (wordXor64 (wordSub64 0 (wordSrli64 yn 63)) (wordSub64 0 (wordSrli64 yd 63))))
      (wordXor64 (wordSub64 0 (wordSrli64 yn 63)) (wordSub64 0 (wordSrli64 yd 63))) =
    ((if (signedRawOf yn < 0) = (signedRawOf yd < 0) then (Q : Int)
      else -(Q : Int)) % (B64 : Int)).toNat
  have hQle : Q ≤ B64 := divQrAbs_le _ _ hd0 hinit
  have hysn : wordSub64 0 (wordSrli64 yn 63) = 0 ∨ wordSub64 0 (wordSrli64 yn 63) = B64 - 1 :=
    signMask_is_0_or_all yn hyn
  have hysd : wordSub64 0 (wordSrli64 yd 63) = 0 ∨ wordSub64 0 (wordSrli64 yd 63) = B64 - 1 :=
    signMask_is_0_or_all yd hyd
  rw [signTail_mod Q (wordSub64 0 (wordSrli64 yn 63)) (wordSub64 0 (wordSrli64 yd 63)) hQle hysn hysd]
  have hcond : ((wordSub64 0 (wordSrli64 yn 63) = 0) = (wordSub64 0 (wordSrli64 yd 63) = 0)) ↔
      ((signedRawOf yn < 0) = (signedRawOf yd < 0)) := by
    have hy0 := signMask_zero_iff_nonneg yn hyn
    have hd0' := signMask_zero_iff_nonneg yd hyd
    by_cases hn : signedRawOf yn < 0 <;> by_cases hdn : signedRawOf yd < 0
    · have hynz : wordSub64 0 (wordSrli64 yn 63) ≠ 0 := by
        intro h; have := hy0.mp h; omega
      have hydz : wordSub64 0 (wordSrli64 yd 63) ≠ 0 := by
        intro h; have := hd0'.mp h; omega
      simp [hynz, hydz, hn, hdn]
    · have hynz : wordSub64 0 (wordSrli64 yn 63) ≠ 0 := by
        intro h; have := hy0.mp h; omega
      have hydz : wordSub64 0 (wordSrli64 yd 63) = 0 := by
        apply hd0'.mpr; omega
      simp [hynz, hydz, hn, hdn]
    · have hynz : wordSub64 0 (wordSrli64 yn 63) = 0 := by
        apply hy0.mpr; omega
      have hydz : wordSub64 0 (wordSrli64 yd 63) ≠ 0 := by
        intro h; have := hd0'.mp h; omega
      simp [hynz, hydz, hn, hdn]
    · have hynz : wordSub64 0 (wordSrli64 yn 63) = 0 := by
        apply hy0.mpr; omega
      have hydz : wordSub64 0 (wordSrli64 yd 63) = 0 := by
        apply hd0'.mpr; omega
      simp [hynz, hydz, hn, hdn]
  simp only [hcond]


theorem avx2FxrDivX4Word_eq_model (yn yd : Nat)
    (hyn : yn < B64) (hyd : yd < B64) (hyd0 : yd ≠ 0)
    (hinit : (signedRawOf yn).natAbs / 2 ^ 31 < 2 * (signedRawOf yd).natAbs) :
    avx2FxrDivX4Word yn yd =
      (innerFxrDivModel (signedRawOf yn) (signedRawOf yd) % (B64 : Int)).toNat := by
  rw [avx2FxrDivX4Word_eq_loopSigned yn yd hyn hyd hyd0 hinit,
      innerFxrDivLoopSigned_eq_model _ _ hinit]

end FixedPoint
