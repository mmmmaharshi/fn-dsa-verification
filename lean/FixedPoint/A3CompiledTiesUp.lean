/-
  FixedPoint/A3CompiledTiesUp.lean

  Ties-up configuration of the compiled fused multiply-reciprocal rounding
  (`FNDSA_FXP_TIES_UP = 1`): literal C rounding model, value theorem, and
  signed output equality.
-/

import FixedPoint.A3CompiledRange
import FixedPoint.ShrRn96
import FixedPoint.ShrRn96Exact

namespace FixedPoint

def roundShiftHalfUp (n : Nat) (a : Int) : Int :=
  let q := Int.fdiv a (pow2 n)
  let r := Int.fmod a (pow2 n)
  if pow2 (n - 1) ≤ r then q + 1 else q

def mulRecipModelHalfUp (a R : Int) (k : Nat) : Int :=
  roundShiftHalfUp 158 (a * R * pow2 k)

theorem roundShiftHalfUp_nat_eq (A n : Nat) (hn : 1 ≤ n) :
    roundShiftHalfUp n (A : Int) =
      ((A / 2 ^ n + roundIncrementTiesUp n A : Nat) : Int) := by
  unfold roundShiftHalfUp roundIncrementTiesUp
  have hden : pow2 n = ((2 ^ n : Nat) : Int) := (pow2_natCast n).symm
  have hhalf : pow2 (n - 1) = ((2 ^ (n - 1) : Nat) : Int) :=
    (pow2_natCast (n - 1)).symm
  rw [hden, fdiv_nat A (2 ^ n), fmod_nat A (2 ^ n), hhalf]
  have hrb := rb_char A n hn
  by_cases h : 2 ^ (n - 1) ≤ A % 2 ^ n
  · have hb : (A / 2 ^ (n - 1)) % 2 = 1 := by rw [hrb, if_pos h]
    have hcond : ((2 ^ (n - 1) : Nat) : Int) ≤ ((A % 2 ^ n : Nat) : Int) :=
      Int.ofNat_le.2 h
    rw [if_pos hcond, hb, Nat.add_one]
    simp [Int.natCast_add]
  · have hb : (A / 2 ^ (n - 1)) % 2 = 0 := by rw [hrb, if_neg h]
    have hcond : ¬ ((2 ^ (n - 1) : Nat) : Int) ≤ ((A % 2 ^ n : Nat) : Int) := by
      intro hh
      exact h (Int.ofNat_le.1 hh)
    rw [if_neg hcond, hb]
    simp

theorem roundShiftHalfUp_add_mul_pow256 (P m : Int) :
    roundShiftHalfUp 158 (P + m * pow2 256) =
      roundShiftHalfUp 158 P + m * pow2 98 := by
  let D := pow2 158
  let C := pow2 98
  have hDpos : 0 < D := pow2_pos 158
  have hDne : D ≠ 0 := by omega
  have hK : pow2 256 = C * D := by
    dsimp [C, D]
    exact (pow2_mul_pow2 98 158).symm
  have hfdiv : (P + m * pow2 256).fdiv D = P.fdiv D + m * C := by
    rw [hK]
    have hcomm : P + m * (C * D) = P + (m * C) * D := by
      rw [Int.mul_assoc]
    rw [hcomm, Int.add_mul_fdiv_right P (m * C) hDne]
  have hfmod : (P + m * pow2 256).fmod D = P.fmod D := by
    rw [hK]
    have hcomm : P + m * (C * D) = P + (m * C) * D := by
      rw [Int.mul_assoc]
    rw [hcomm, Int.add_mul_fmod_self_right]
  unfold roundShiftHalfUp
  dsimp only
  rw [show pow2 158 = D from rfl]
  rw [hfdiv, hfmod]
  let q := P.fdiv D
  let r := P.fmod D
  change (if pow2 157 ≤ r then q + m * C + 1 else q + m * C) =
    (if pow2 157 ≤ r then q + 1 else q) + m * C
  by_cases h : pow2 157 ≤ r
  · rw [if_pos h, if_pos h]
    omega
  · rw [if_neg h, if_neg h]

def round158UpC (p0 p1 p2 p3 p4 p5 p6 p7 : Nat) : List Nat :=
  let rb := cAnd (cShr p4 29) 1
  let stRaw := cOr (cOr (cOr p0 p1) (cOr p2 p3)) (cAnd p4 0x1FFFFFFF)
  let st := cShr (cOr stRaw (cNeg stRaw)) 31
  let q0 := cOr (cShr p4 30) (cShl p5 2)
  let q1 := cOr (cShr p5 30) (cShl p6 2)
  let q2 := cOr (cShr p6 30) (cShl p7 2)
  let inc := cAnd rb 1
  let cc0 := q0 + inc
  let cc1 := q1 + cShr cc0 32
  [cU32 cc0, cU32 cc1, cU32 (q2 + cShr cc1 32)]

def fxpMulRecipUpC (a0 a1 a2 k r0 r1 r2 r3 : Nat) : List Nat :=
  let o := mulRecipProdOut a0 a1 a2 k r0 r1 r2 r3
  round158UpC o.p0 o.p1 o.p2 o.p3 o.p4 o.p5 o.p6 o.p7

theorem round158UpC_value {p0 p1 p2 p3 p4 p5 p6 p7 : Nat}
    (hp0 : p0 < limbBase) (hp1 : p1 < limbBase) (hp2 : p2 < limbBase)
    (hp3 : p3 < limbBase) (hp4 : p4 < limbBase) (hp5 : p5 < limbBase)
    (hp6 : p6 < limbBase) (hp7 : p7 < limbBase) :
    let A := limbVal [p0, p1, p2, p3, p4, p5, p6, p7]
    limbVal (round158UpC p0 p1 p2 p3 p4 p5 p6 p7) =
      ((A / 2 ^ 158) + roundIncrementTiesUp 158 A) % 2 ^ 96 := by
  intro A
  let rb := cAnd (cShr p4 29) 1
  let q0 := cOr (cShr p4 30) (cShl p5 2)
  let q1 := cOr (cShr p5 30) (cShl p6 2)
  let q2 := cOr (cShr p6 30) (cShl p7 2)
  let inc := cAnd rb 1
  have hall8 : ∀ x ∈ [p0, p1, p2, p3, p4, p5, p6, p7],
      x < limbBase := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      assumption
  have hall4 : ∀ x ∈ [p4, p5, p6, p7], x < limbBase := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  let V := limbVal [p4, p5, p6, p7]
  have hA158 : A / 2 ^ 158 = V / 2 ^ 30 := by
    have h := limbVal_shift_div [p0, p1, p2, p3, p4, p5, p6, p7] 4 30 hall8
    have he : 32 * 4 + 30 = 158 := by decide
    rw [he] at h
    simpa [A, V] using h
  have hq0v : q0 = (V / 2 ^ 30) % limbBase := by
    dsimp [q0]
    rw [q0C_eq_qTerm]
    exact qTerm_eq_shift_mod p4 p5 30 [p6, p7] hp4 (by decide)
  have hq1v : q1 = ((V / 2 ^ 30) / limbBase) % limbBase := by
    dsimp [q1]
    rw [q1C_eq_qTerm]
    rw [qTerm_eq_shift_mod p5 p6 30 [p7] hp5 (by decide)]
    have hdiv : (V / 2 ^ 30) / limbBase = V / 2 ^ (32 * 1 + 30) := by
      rw [show limbBase = 2 ^ 32 from rfl, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have h := limbVal_shift_div [p4, p5, p6, p7] 1 30 hall4
    rw [hdiv]
    dsimp [V] at h ⊢
    simpa using (congrArg (fun x => x % limbBase) h).symm
  have hq2v : q2 = ((V / 2 ^ 30) / limbBase ^ 2) % limbBase := by
    dsimp [q2]
    rw [q2C_eq_qTerm]
    rw [qTerm_eq_shift_mod p6 p7 30 [] hp6 (by decide)]
    have hlb : limbBase ^ 2 = 2 ^ 64 := by
      change (2 ^ 32) ^ 2 = 2 ^ 64
      rw [← Nat.pow_mul]
    have hdiv : (V / 2 ^ 30) / limbBase ^ 2 = V / 2 ^ (32 * 2 + 30) := by
      rw [hlb, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have h := limbVal_shift_div [p4, p5, p6, p7] 2 30 hall4
    rw [hdiv]
    dsimp [V] at h ⊢
    simpa using (congrArg (fun x => x % limbBase) h).symm
  have hQlist : [q0, q1, q2] = splitLow96 (A / 2 ^ 158) := by
    rw [hA158]
    dsimp [splitLow96]
    rw [hq0v, hq1v, hq2v]
  have hrb : rb = (A / 2 ^ 157) % 2 := by
    dsimp [rb]
    rw [cAnd_one_eval, cShr_eq]
    have hbit := limbVal_shift_mod2 p4 [p5, p6, p7] 29 (by decide)
    have hA157 : A / 2 ^ 157 = V / 2 ^ 29 := by
      have h := limbVal_shift_div [p0, p1, p2, p3, p4, p5, p6, p7] 4 29 hall8
      have he : 32 * 4 + 29 = 157 := by decide
      rw [he] at h
      simpa [A, V] using h
    rw [hA157]
    exact hbit.symm
  have hinc : inc = roundIncrementTiesUp 158 A := by
    dsimp [inc, roundIncrementTiesUp]
    have hrb_lt : rb < 2 := by rw [hrb]; exact Nat.mod_lt _ (by decide)
    rw [cAnd_one_of_lt2 hrb_lt]
    exact hrb
  have hq0lt : q0 < limbBase := by
    dsimp [q0]
    apply cOr_lt (cShr_lt hp4 30) (cShl_lt _ 2)
  have hq1lt : q1 < limbBase := by
    dsimp [q1]
    apply cOr_lt (cShr_lt hp5 30) (cShl_lt _ 2)
  have hq2lt : q2 < limbBase := by
    dsimp [q2]
    apply cOr_lt (cShr_lt hp6 30) (cShl_lt _ 2)
  have hround_eq : round158UpC p0 p1 p2 p3 p4 p5 p6 p7 =
      cRoundCarry q0 q1 q2 inc := rfl
  have hcrc := cRoundCarry_eq_splitLow96 q0 q1 q2 inc hq0lt hq1lt hq2lt
  have hqlv : limbVal [q0, q1, q2] = (A / 2 ^ 158) % limbBase ^ 3 := by
    rw [hQlist]
    exact splitLow96_value (A / 2 ^ 158)
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  rw [hround_eq, hcrc]
  rw [splitLow96_value]
  rw [hqlv, hB3]
  rw [hinc]
  rw [Nat.mod_add_mod (A / 2 ^ 158) (2 ^ 96) (roundIncrementTiesUp 158 A)]

theorem fxpMulRecipUpC_value {a0 a1 a2 k r0 r1 r2 r3 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hk0 : 1 ≤ k) (hk31 : k ≤ 31)
    (hr0 : r0 < limbBase) (hr1 : r1 < limbBase)
    (hr2 : r2 < limbBase) (hr3 : r3 < limbBase) :
    ((limbVal (fxpMulRecipUpC a0 a1 a2 k r0 r1 r2 r3) : Nat) : Int) =
      Int.fmod (roundShiftHalfUp 158
        (signed96Limbs a0 a1 a2 *
          ((r0 + r1 * limbBase + r2 * limbBase ^ 2 +
            r3 * limbBase ^ 3 : Nat) : Int) * pow2 k)) (pow2 96) := by
  let o := mulRecipProdOut a0 a1 a2 k r0 r1 r2 r3
  have hb := mulRecipProdOut_bounds (a0 := a0) (a1 := a1) (a2 := a2)
    (k := k) (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3)
    ha0 ha1 ha2 hk0 hk31 hr0 hr1 hr2 hr3
  have hb' : o.p0 < limbBase ∧ o.p1 < limbBase ∧ o.p2 < limbBase ∧
      o.p3 < limbBase ∧ o.p4 < limbBase ∧ o.p5 < limbBase ∧
      o.p6 < limbBase ∧ o.p7 < limbBase := by
    dsimp [o]
    exact hb
  rcases hb' with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩
  have hround := round158UpC_value (p0 := o.p0) (p1 := o.p1) (p2 := o.p2)
    (p3 := o.p3) (p4 := o.p4) (p5 := o.p5) (p6 := o.p6) (p7 := o.p7)
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7
  dsimp only at hround
  let A := limbVal [o.p0, o.p1, o.p2, o.p3, o.p4, o.p5, o.p6, o.p7]
  have hround' : limbVal (round158UpC o.p0 o.p1 o.p2 o.p3 o.p4 o.p5 o.p6 o.p7) =
      ((A / 2 ^ 158) + roundIncrementTiesUp 158 A) % 2 ^ 96 := by
    dsimp [A]
    exact hround
  have hfxp_eq : fxpMulRecipUpC a0 a1 a2 k r0 r1 r2 r3 =
      round158UpC o.p0 o.p1 o.p2 o.p3 o.p4 o.p5 o.p6 o.p7 := rfl
  have hA_prod : A = limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) := rfl
  let N := A / 2 ^ 158 + roundIncrementTiesUp 158 A
  have hlimbval : limbVal (fxpMulRecipUpC a0 a1 a2 k r0 r1 r2 r3) =
      N % 2 ^ 96 := by
    rw [hfxp_eq, hround']
  have hNcast : ((N : Nat) : Int) = roundShiftHalfUp 158 (A : Int) := by
    have hnat := roundShiftHalfUp_nat_eq A 158 (by decide)
    exact hnat.symm
  have hfmodA : ((limbVal (fxpMulRecipUpC a0 a1 a2 k r0 r1 r2 r3) : Nat) : Int) =
      Int.fmod (roundShiftHalfUp 158 (A : Int)) (pow2 96) := by
    rw [hlimbval]
    rw [Int.ofNat_fmod]
    rw [pow2_natCast]
    rw [hNcast]
  rcases mulRecipProdC_signed_relation (a0 := a0) (a1 := a1) (a2 := a2)
      (k := k) (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3)
      ha0 ha1 ha2 hk0 hk31 hr0 hr1 hr2 hr3 with ⟨m, hm⟩
  let P : Int := signed96Limbs a0 a1 a2 *
    ((r0 + r1 * limbBase + r2 * limbBase ^ 2 +
      r3 * limbBase ^ 3 : Nat) : Int) * pow2 k
  have hA_int : (A : Int) = P + m * pow2 256 := by
    rw [hA_prod]
    exact hm
  rw [hfmodA, hA_int, roundShiftHalfUp_add_mul_pow256 P m]
  have hpow98 : pow2 98 = pow2 96 * 4 := by
    rw [show 98 = 96 + 2 by decide, ← pow2_mul_pow2 96 2]
    have h2 : pow2 2 = 4 := by decide
    rw [h2]
  have hadd : roundShiftHalfUp 158 P + m * pow2 98 =
      roundShiftHalfUp 158 P + (m * 4) * pow2 96 := by
    rw [hpow98]
    ac_rfl
  rw [hadd, Int.add_mul_fmod_self_right]

theorem fxpMulRecipUpC_signed_eq_mulRecipHalfUp {a0 a1 a2 k r0 r1 r2 r3 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hk0 : 1 ≤ k) (hk31 : k ≤ 31)
    (hr0 : r0 < limbBase) (hr1 : r1 < limbBase)
    (hr2 : r2 < limbBase) (hr3 : r3 < limbBase) :
    let a := signed96Limbs a0 a1 a2
    let R : Int := ((r0 + r1 * limbBase + r2 * limbBase ^ 2 +
      r3 * limbBase ^ 3 : Nat) : Int)
    let out := mulRecipModelHalfUp a R k
    Representable 96 out →
      toSigned 96
        ((limbVal (fxpMulRecipUpC a0 a1 a2 k r0 r1 r2 r3) : Nat) : Int) = out := by
  intro a R out hrep
  have hval := fxpMulRecipUpC_value (a0 := a0) (a1 := a1) (a2 := a2)
    (k := k) (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3)
    ha0 ha1 ha2 hk0 hk31 hr0 hr1 hr2 hr3
  have hval' : ((limbVal (fxpMulRecipUpC a0 a1 a2 k r0 r1 r2 r3) : Nat) : Int) =
      Int.fmod out (pow2 96) := by
    dsimp [out, mulRecipModelHalfUp, a, R]
    exact hval
  let x : Int := ((limbVal (fxpMulRecipUpC a0 a1 a2 k r0 r1 r2 r3) : Nat) : Int)
  have hxmod : x % pow2 96 = out % pow2 96 := by
    dsimp [x]
    rw [hval', Int.fmod_eq_emod_of_nonneg out (Int.le_of_lt (pow2_pos 96))]
    apply Int.emod_eq_of_lt
    · exact Int.emod_nonneg out (by have := pow2_pos 96; omega)
    · exact Int.emod_lt_of_pos out (pow2_pos 96)
  change toSigned 96 x = out
  have hts : toSigned 96 x = toSigned 96 out := by
    dsimp [toSigned]
    rw [hxmod]
  rw [hts]
  exact toSigned_of_representable hrep (by decide)

def fxpMulRecipCompiledModelHalfUp (a x : Int) : Int :=
  let X := x.toNat
  let sx0 := X % limbBase
  let sx1 := (X / limbBase) % limbBase
  let sx2 := (X / limbBase ^ 2) % limbBase
  let p := fxpBitlen96C sx0 sx1 sx2
  let k := 96 - p
  let d := tripleOfList (fxpShl96Lt96C sx0 sx1 sx2 k)
  let d0 := d.1
  let d1 := d.2.1
  let d2 := d.2.2
  let d32 := (d2 : Int)
  let d64 := d32 * pow2 32 + (d1 : Int)
  let d96 := d64 * pow2 32 + (d0 : Int)
  let R := fxpRecipFastR d32 d64 d96
  mulRecipModelHalfUp a R k

theorem roundShiftHalfUp_representable {P : Int}
    (hlo : -pow2 253 ≤ P) (hub : P ≤ pow2 253 - pow2 158) :
    -pow2 95 ≤ roundShiftHalfUp 158 P ∧ roundShiftHalfUp 158 P < pow2 95 := by
  let D := pow2 158
  let H := pow2 157
  let q := Int.fdiv P D
  let r := Int.fmod P D
  have hDpos : 0 < D := pow2_pos 158
  have hHpos : 0 < H := pow2_pos 157
  have hD : D = 2 * H := pow2_succ_eq 158 (by decide)
  have hdec : q * D + r = P := by
    dsimp [q, r, D]
    exact Int.fdiv_mul_add_fmod P (pow2 158)
  have hr0 : 0 ≤ r := by
    dsimp [r, D]
    exact Int.fmod_nonneg_of_pos P hDpos
  have hrD : r < D := by
    dsimp [r, D]
    exact Int.fmod_lt_of_pos P hDpos
  have hq_lb : -pow2 95 ≤ q := by
    by_cases h : -pow2 95 ≤ q
    · exact h
    · exfalso
      have hqle : q ≤ -pow2 95 - 1 := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hqle (Int.le_of_lt hDpos)
      have hneg : (-pow2 95 - 1 : Int) = -(pow2 95 + 1) := by omega
      have hconst : (-pow2 95 - 1) * D = -pow2 253 - D := by
        dsimp [D]
        rw [hneg, Int.neg_mul, Int.add_mul, Int.one_mul, pow2_mul_pow2 95 158]
        rw [Int.neg_add, Int.sub_eq_add_neg]
      rw [hconst] at hm
      omega
  have hq_ub : q ≤ pow2 95 - 1 := by
    by_cases h : q ≤ pow2 95 - 1
    · exact h
    · exfalso
      have hqge : pow2 95 ≤ q := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hqge (Int.le_of_lt hDpos)
      have hconst : pow2 95 * D = pow2 253 := by
        dsimp [D]
        rw [pow2_mul_pow2 95 158]
      rw [hconst] at hm
      omega
  have hout_lb : -pow2 95 ≤ (if H ≤ r then q + 1 else q) := by
    by_cases hc : H ≤ r
    · rw [if_pos hc]; omega
    · rw [if_neg hc]; omega
  have hout_ub : (if H ≤ r then q + 1 else q) < pow2 95 := by
    by_cases hc : H ≤ r
    · rw [if_pos hc]
      by_cases hq : q = pow2 95 - 1
      · exfalso
        have hqD : q * D = (pow2 95 - 1) * D := by rw [hq]
        have hconst : (pow2 95 - 1) * D = pow2 253 - D := by
          dsimp [D]
          rw [Int.sub_mul, Int.one_mul, pow2_mul_pow2 95 158]
        rw [hconst] at hqD
        omega
      · omega
    · rw [if_neg hc]; omega
  dsimp [roundShiftHalfUp]
  change -pow2 95 ≤ (if H ≤ r then q + 1 else q) ∧
    (if H ≤ r then q + 1 else q) < pow2 95
  exact ⟨hout_lb, hout_ub⟩

theorem fxpMulRecipCompiledModelHalfUp_representable {a x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95)
    (halo : -pow2 95 ≤ a) (hahi : a < pow2 95) :
    Representable 96 (fxpMulRecipCompiledModelHalfUp a x) := by
  have hP := fxpMulRecipCompiled_P_bounds hxlo hxhi halo hahi
  dsimp [fxpMulRecipCompiledModelHalfUp, mulRecipModelHalfUp]
  exact roundShiftHalfUp_representable hP.2.2.1 hP.2.2.2.1

end FixedPoint
