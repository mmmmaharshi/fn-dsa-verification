/-
  FixedPoint/A3CompiledFinal.lean

  Final limb-level bridge for the compiled fused multiply-reciprocal
  `fxp_mul_recip`: two's-complement translation and signed output equality.
-/

import FixedPoint.A3CompiledMulRecip

namespace FixedPoint

theorem roundShiftEven_add_mul_pow256 (P m : Int) :
    roundShiftEven 158 (P + m * pow2 256) =
      roundShiftEven 158 P + m * pow2 98 := by
  let D := pow2 158
  let C := pow2 98
  have hDpos : 0 < D := pow2_pos 158
  have hDne : D ≠ 0 := by omega
  have hK : pow2 256 = C * D := by
    dsimp [C, D]
    rw [pow2_mul_pow2 98 158]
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
  have hCeven : C = 2 * pow2 97 := by
    dsimp [C]
    exact pow2_succ_eq 98 (by decide)
  have hpar : ((P.fdiv D + m * C) % 2 = 0) ↔ (P.fdiv D % 2 = 0) := by
    have hmul : m * C = (m * pow2 97) * 2 := by
      rw [hCeven, Int.mul_comm (2 : Int) (pow2 97), Int.mul_assoc]
    rw [hmul, Int.add_mul_emod_self_right]
  unfold roundShiftEven
  dsimp only
  rw [show pow2 158 = D from rfl]
  rw [hfdiv, hfmod]
  let q := P.fdiv D
  let r := P.fmod D
  change (if 2 * r < D then q + m * C else
      if D < 2 * r then q + m * C + 1 else
      if (q + m * C) % 2 = 0 then q + m * C else q + m * C + 1) =
    (if 2 * r < D then q else
      if D < 2 * r then q + 1 else
      if q % 2 = 0 then q else q + 1) + m * C
  by_cases h1 : 2 * r < D
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : D < 2 * r
    · rw [if_pos h2, if_pos h2]
      omega
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : q % 2 = 0
      · have h3' : (q + m * C) % 2 = 0 := hpar.mpr h3
        rw [if_pos h3, if_pos h3']
      · have h3' : ¬ (q + m * C) % 2 = 0 := fun hh => h3 (hpar.mp hh)
        rw [if_neg h3, if_neg h3']
        omega

def signed96Limbs (a0 a1 a2 : Nat) : Int :=
  let u : Nat := a0 + a1 * limbBase + a2 * limbBase ^ 2
  if 2 ^ 31 ≤ a2 then (u : Int) - pow2 96 else (u : Int)

theorem limbBase_pow3 : limbBase ^ 3 = 2 ^ 96 := by
  change (2 ^ 32) ^ 3 = 2 ^ 96
  rw [← Nat.pow_mul]

theorem limbBase_pow4 : limbBase ^ 4 = 2 ^ 128 := by
  change (2 ^ 32) ^ 4 = 2 ^ 128
  rw [← Nat.pow_mul]

theorem limbBase_pow8 : limbBase ^ 8 = 2 ^ 256 := by
  change (2 ^ 32) ^ 8 = 2 ^ 256
  rw [← Nat.pow_mul]

theorem mulRecipProdC_signed_relation {a0 a1 a2 k r0 r1 r2 r3 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hk0 : 1 ≤ k) (hk31 : k ≤ 31)
    (hr0 : r0 < limbBase) (hr1 : r1 < limbBase)
    (hr2 : r2 < limbBase) (hr3 : r3 < limbBase) :
    ∃ m : Int,
      ((limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) : Nat) : Int) =
        signed96Limbs a0 a1 a2 *
          ((r0 + r1 * limbBase + r2 * limbBase ^ 2 +
            r3 * limbBase ^ 3 : Nat) : Int) * pow2 k + m * pow2 256 := by
  let B := limbBase
  let H := 2 ^ k
  let An := a0 + a1 * B + a2 * B ^ 2
  let Rnat := r0 + r1 * B + r2 * B ^ 2 + r3 * B ^ 3
  let s : Nat := if 2 ^ 31 ≤ a2 then 1 else 0
  have hBpos : 0 < B := by decide
  have hHpos : 0 < H := Nat.pow_pos (by decide : 0 < 2)
  have hHleB : H ≤ B := by
    dsimp [H, B, limbBase]
    have h1 : 2 ^ k ≤ 2 ^ 31 :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk31
    have h2 : (2 ^ 31 : Nat) ≤ 2 ^ 32 :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide)
    exact Nat.le_trans h1 h2
  have hAn_eq : An = limbVal [a0, a1, a2] := by
    dsimp [An, B, limbVal]
    rw [Nat.pow_two]
    simp only [Nat.mul_add, Nat.mul_assoc]
    ac_rfl
  have hAn_lt : An < B ^ 3 := by
    rw [hAn_eq]
    have hmem : ∀ x ∈ [a0, a1, a2], x < limbBase := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h := limbVal_lt_pow [a0, a1, a2] hmem
    simpa [B] using h
  have hR_eq : Rnat = limbVal [r0, r1, r2, r3] := by
    dsimp [Rnat, B]
    exact (limbVal4 r0 r1 r2 r3).symm
  have hR_lt : Rnat < B ^ 4 := by
    rw [hR_eq]
    have hmem : ∀ x ∈ [r0, r1, r2, r3], x < limbBase := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h := limbVal_lt_pow [r0, r1, r2, r3] hmem
    simpa [B] using h
  have hB8pos : 0 < B ^ 8 := Nat.pow_pos hBpos
  have hB4pos : 0 < B ^ 4 := Nat.pow_pos hBpos
  have hval : limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) =
      ((An * H * Rnat + s * B ^ 8) - s * (B ^ 3 * H * Rnat)) % B ^ 8 := by
    have h := mulRecipProdC_value (a0 := a0) (a1 := a1) (a2 := a2)
      (k := k) (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3)
      ha0 ha1 ha2 hk0 hk31 hr0 hr1 hr2 hr3
    dsimp [An, Rnat, H, B, s] at h ⊢
    exact h
  have hB3eq : B ^ 3 = 2 ^ 96 := by dsimp [B]; exact limbBase_pow3
  have hB8eq : B ^ 8 = 2 ^ 256 := by dsimp [B]; exact limbBase_pow8
  have hpow96 : (B : Int) ^ 3 = pow2 96 := by
    rw [← Int.natCast_pow, hB3eq, pow2_natCast]
  have hpow256 : (B : Int) ^ 8 = pow2 256 := by
    rw [← Int.natCast_pow, hB8eq, pow2_natCast]
  by_cases hsign : 2 ^ 31 ≤ a2
  · have hs : s = 1 := by dsimp [s]; rw [if_pos hsign]
    have hsigned : signed96Limbs a0 a1 a2 = (An : Int) - pow2 96 := by
      dsimp [signed96Limbs, An, B]
      rw [if_pos hsign]
    let U := An * H * Rnat
    let T := B ^ 3 * H * Rnat
    let X := (U + B ^ 8) - T
    have hAmod : limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) = X % B ^ 8 := by
      rw [hval, hs]
      dsimp [X, U, T]
      simp only [Nat.one_mul]
    have hUleT : U ≤ T := by
      dsimp [U, T]
      have h1 : An * H ≤ B ^ 3 * H :=
        Nat.mul_le_mul_right H (Nat.le_of_lt hAn_lt)
      exact Nat.mul_le_mul_right Rnat h1
    have hT_lt : T < B ^ 8 := by
      dsimp [T]
      have hHB3 : B ^ 3 * H ≤ B ^ 4 := by
        have h1 : B ^ 3 * H ≤ B ^ 3 * B :=
          Nat.mul_le_mul_left (B ^ 3) hHleB
        have h2 : B ^ 3 * B = B ^ 4 := by
          rw [show B ^ 4 = B ^ 3 * B by rw [Nat.pow_succ]]
        rwa [h2] at h1
      by_cases hR0 : Rnat = 0
      · rw [hR0, Nat.mul_zero]
        exact hB8pos
      · have hRpos : 0 < Rnat := by omega
        have h1 : B ^ 3 * H * Rnat ≤ B ^ 4 * Rnat :=
          Nat.mul_le_mul_right Rnat hHB3
        have h2 : B ^ 4 * Rnat < B ^ 4 * B ^ 4 :=
          Nat.mul_lt_mul_of_pos_left hR_lt hB4pos
        have h3 : B ^ 4 * B ^ 4 = B ^ 8 := by rw [← Nat.pow_add]
        omega
    have hX_le : X ≤ B ^ 8 := by
      dsimp [X]
      omega
    have hX_cast : (X : Int) = (U : Int) + (B ^ 8 : Int) - (T : Int) := by
      have hle : T ≤ U + B ^ 8 := by omega
      dsimp [X]
      rw [Int.ofNat_sub hle]
      simp [Int.natCast_add]
    have hU_cast : (U : Int) = (An : Int) * (H : Int) * (Rnat : Int) := by
      dsimp [U]
    have hT_cast : (T : Int) = (B : Int) ^ 3 * (H : Int) * (Rnat : Int) := by
      dsimp [T]
    have hHcast : (H : Int) = pow2 k := by
      dsimp [H]
    let P : Int := ((An : Int) - pow2 96) * (Rnat : Int) * pow2 k
    have hX_P : (X : Int) = P + (B ^ 8 : Int) := by
      dsimp [P]
      rw [hX_cast, hU_cast, hT_cast, hpow96, hHcast]
      have h1 : ((An : Int) - pow2 96) * pow2 k * (Rnat : Int) =
          (An : Int) * pow2 k * (Rnat : Int) -
            pow2 96 * pow2 k * (Rnat : Int) := by
        rw [Int.sub_mul, Int.sub_mul]
      have h2 : ((An : Int) - pow2 96) * pow2 k * (Rnat : Int) =
          ((An : Int) - pow2 96) * (Rnat : Int) * pow2 k := by
        ac_rfl
      rw [← h2, h1]
      omega
    have hfmodA : ((limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) : Nat) : Int) =
        Int.fmod (X : Int) ((B ^ 8 : Nat) : Int) := by
      rw [hAmod]
      exact Int.ofNat_fmod X (B ^ 8)
    have hfmodP : Int.fmod (X : Int) ((B ^ 8 : Nat) : Int) =
        Int.fmod P (pow2 256) := by
      have hmod : ((B ^ 8 : Nat) : Int) = (B : Int) ^ 8 := by
        rw [Int.natCast_pow]
      rw [hmod, hX_P, hpow256]
      rw [Int.add_fmod_right]
    have hRcast : ((Rnat : Nat) : Int) =
        ((r0 + r1 * limbBase + r2 * limbBase ^ 2 +
          r3 * limbBase ^ 3 : Nat) : Int) := by
      dsimp [Rnat, B]
    have htarget_cast :
        ((r0 + r1 * limbBase + r2 * limbBase ^ 2 +
          r3 * limbBase ^ 3 : Nat) : Int) =
          (r0 : Int) + (r1 : Int) * (limbBase : Int) +
            (r2 : Int) * (limbBase : Int) ^ 2 +
            (r3 : Int) * (limbBase : Int) ^ 3 := by
      simp [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    have hPtarget : P = signed96Limbs a0 a1 a2 *
        ((r0 + r1 * limbBase + r2 * limbBase ^ 2 +
          r3 * limbBase ^ 3 : Nat) : Int) * pow2 k := by
      dsimp [P]
      rw [← hsigned, hRcast, htarget_cast]
    refine ⟨-(P / pow2 256), ?_⟩
    rw [hfmodA, hfmodP, ← hPtarget]
    have hMpos : (0 : Int) < pow2 256 := pow2_pos 256
    rw [Int.fmod_eq_emod_of_nonneg P (Int.le_of_lt hMpos)]
    have hdecomp := Int.emod_add_mul_ediv P (pow2 256)
    have hmul : (-(P / pow2 256)) * pow2 256 =
        -(pow2 256 * (P / pow2 256)) := by
      rw [Int.neg_mul, Int.mul_comm]
    rw [hmul]
    have hsub : P - pow2 256 * (P / pow2 256) = P % pow2 256 := by
      have h := congrArg
        (fun y : Int => y - pow2 256 * (P / pow2 256)) hdecomp
      rw [Int.add_sub_cancel] at h
      exact h.symm
    rw [Int.sub_eq_add_neg] at hsub
    exact hsub.symm
  · have hs : s = 0 := by dsimp [s]; rw [if_neg hsign]
    have hsigned : signed96Limbs a0 a1 a2 = (An : Int) := by
      dsimp [signed96Limbs, An, B]
      rw [if_neg hsign]
    have hAnH_lt : An * H < B ^ 4 := by
      have h1 : An * H ≤ An * B := Nat.mul_le_mul_left An hHleB
      have h2 : An * B < B ^ 3 * B := Nat.mul_lt_mul_of_pos_right hAn_lt hBpos
      have h3 : B ^ 3 * B = B ^ 4 := by
        rw [show B ^ 4 = B ^ 3 * B by rw [Nat.pow_succ]]
      omega
    have hprod_lt : An * H * Rnat < B ^ 8 := by
      by_cases hR0 : Rnat = 0
      · rw [hR0, Nat.mul_zero]
        exact hB8pos
      · have hRpos : 0 < Rnat := by omega
        have h1 : (An * H) * Rnat < B ^ 4 * Rnat :=
          Nat.mul_lt_mul_of_pos_right hAnH_lt hRpos
        have h2 : B ^ 4 * Rnat < B ^ 4 * B ^ 4 :=
          Nat.mul_lt_mul_of_pos_left hR_lt hB4pos
        have h3 : B ^ 4 * B ^ 4 = B ^ 8 := by rw [← Nat.pow_add]
        omega
    have hA : limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) = An * H * Rnat := by
      rw [hval, hs]
      rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.sub_zero]
      exact Nat.mod_eq_of_lt hprod_lt
    refine ⟨0, ?_⟩
    rw [hsigned]
    have hcast : ((limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) : Nat) : Int) =
        (An : Int) * (H : Int) * (Rnat : Int) := by
      rw [hA]
      simp [Int.natCast_mul]
    have hHcast : (H : Int) = pow2 k := by
      dsimp [H]
    have hRcast : ((Rnat : Nat) : Int) =
        ((r0 + r1 * limbBase + r2 * limbBase ^ 2 +
          r3 * limbBase ^ 3 : Nat) : Int) := by
      dsimp [Rnat, B]
    rw [hcast, hHcast, hRcast, Int.zero_mul, Int.add_zero]
    ac_rfl

theorem mulRecipProdOut_bounds {a0 a1 a2 k r0 r1 r2 r3 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hk0 : 1 ≤ k) (hk31 : k ≤ 31)
    (hr0 : r0 < limbBase) (hr1 : r1 < limbBase)
    (hr2 : r2 < limbBase) (hr3 : r3 < limbBase) :
    let o := mulRecipProdOut a0 a1 a2 k r0 r1 r2 r3
    o.p0 < limbBase ∧ o.p1 < limbBase ∧ o.p2 < limbBase ∧
      o.p3 < limbBase ∧ o.p4 < limbBase ∧ o.p5 < limbBase ∧
      o.p6 < limbBase ∧ o.p7 < limbBase := by
  intro o
  let ms := signMask32 a2
  let am0 := cShl a0 k
  let am1 := cOr (cShl a1 k) (cShr a0 (32 - k))
  let am2 := cOr (cShl a2 k) (cShr a1 (32 - k))
  let am3 := cOr (cShl ms k) (cShr a2 (32 - k))
  let q := mul128Out am0 am1 am2 am3 r0 r1 r2 r3
  let c := corrHighOut ms q.p4 q.p5 q.p6 q.p7 r0 r1 r2 r3
  have ham_list : amLimbsC a0 a1 a2 k = [am0, am1, am2, am3] := rfl
  have ham_bounds := amLimbsC_bounds (a0 := a0) (a1 := a1) (a2 := a2)
    (k := k) ha0 ha1 ha2 hk0 hk31
  have ham0 : am0 < limbBase := ham_bounds am0 (by rw [ham_list]; simp)
  have ham1 : am1 < limbBase := ham_bounds am1 (by rw [ham_list]; simp)
  have ham2 : am2 < limbBase := ham_bounds am2 (by rw [ham_list]; simp)
  have ham3 : am3 < limbBase := ham_bounds am3 (by rw [ham_list]; simp)
  have hq_b := mul128Out_bounds am0 am1 am2 am3 r0 r1 r2 r3
    ham0 ham1 ham2 ham3 hr0 hr1 hr2 hr3
  have hq_b' : q.p0 < limbBase ∧ q.p1 < limbBase ∧ q.p2 < limbBase ∧
      q.p3 < limbBase ∧ q.p4 < limbBase ∧ q.p5 < limbBase ∧
      q.p6 < limbBase ∧ q.p7 < limbBase := by
    dsimp [q]
    exact hq_b
  rcases hq_b' with ⟨hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7⟩
  have hc_b := corrHighC_bounds ms q.p4 q.p5 q.p6 q.p7 r0 r1 r2 r3
  have hc_list : corrHighC ms q.p4 q.p5 q.p6 q.p7 r0 r1 r2 r3 =
      [c.q4, c.q5, c.q6, c.q7] := by
    dsimp [c]
    exact corrHighC_eq_out ms q.p4 q.p5 q.p6 q.p7 r0 r1 r2 r3
  have hc4 : c.q4 < limbBase := hc_b c.q4 (by rw [hc_list]; simp)
  have hc5 : c.q5 < limbBase := hc_b c.q5 (by rw [hc_list]; simp)
  have hc6 : c.q6 < limbBase := hc_b c.q6 (by rw [hc_list]; simp)
  have hc7 : c.q7 < limbBase := hc_b c.q7 (by rw [hc_list]; simp)
  have ho : o = { p0 := q.p0, p1 := q.p1, p2 := q.p2, p3 := q.p3, p4 := c.q4, p5 := c.q5, p6 := c.q6, p7 := c.q7 } := rfl
  rw [ho]
  exact ⟨hq0, hq1, hq2, hq3, hc4, hc5, hc6, hc7⟩

theorem fxpMulRecipC_value {a0 a1 a2 k r0 r1 r2 r3 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hk0 : 1 ≤ k) (hk31 : k ≤ 31)
    (hr0 : r0 < limbBase) (hr1 : r1 < limbBase)
    (hr2 : r2 < limbBase) (hr3 : r3 < limbBase) :
    ((limbVal (fxpMulRecipC a0 a1 a2 k r0 r1 r2 r3) : Nat) : Int) =
      Int.fmod (roundShiftEven 158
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
  have hround := round158C_value (p0 := o.p0) (p1 := o.p1) (p2 := o.p2)
    (p3 := o.p3) (p4 := o.p4) (p5 := o.p5) (p6 := o.p6) (p7 := o.p7)
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7
  dsimp only at hround
  let A := limbVal [o.p0, o.p1, o.p2, o.p3, o.p4, o.p5, o.p6, o.p7]
  have hround' : limbVal (round158C o.p0 o.p1 o.p2 o.p3 o.p4 o.p5 o.p6 o.p7) =
      ((A / 2 ^ 158) + cRoundIncrement 158 A) % 2 ^ 96 := by
    dsimp [A]
    exact hround
  have hfxp_eq : fxpMulRecipC a0 a1 a2 k r0 r1 r2 r3 =
      round158C o.p0 o.p1 o.p2 o.p3 o.p4 o.p5 o.p6 o.p7 := rfl
  have hA_prod : A = limbVal (mulRecipProdC a0 a1 a2 k r0 r1 r2 r3) := rfl
  let N := A / 2 ^ 158 + cRoundIncrement 158 A
  have hlimbval : limbVal (fxpMulRecipC a0 a1 a2 k r0 r1 r2 r3) =
      N % 2 ^ 96 := by
    rw [hfxp_eq, hround']
  have hNcast : ((N : Nat) : Int) = roundShiftEven 158 (A : Int) := by
    have hnat := roundShiftEven_nat_eq A 158 (by decide)
    exact hnat.symm
  have hfmodA : ((limbVal (fxpMulRecipC a0 a1 a2 k r0 r1 r2 r3) : Nat) : Int) =
      Int.fmod (roundShiftEven 158 (A : Int)) (pow2 96) := by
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
  rw [hfmodA, hA_int, roundShiftEven_add_mul_pow256 P m]
  have hpow98 : pow2 98 = pow2 96 * 4 := by
    rw [show 98 = 96 + 2 by decide, ← pow2_mul_pow2 96 2]
    have h2 : pow2 2 = 4 := by decide
    rw [h2]
  have hadd : roundShiftEven 158 P + m * pow2 98 =
      roundShiftEven 158 P + (m * 4) * pow2 96 := by
    rw [hpow98]
    ac_rfl
  rw [hadd, Int.add_mul_fmod_self_right]

theorem fxpMulRecipC_signed_eq_mulRecipModel {a0 a1 a2 k r0 r1 r2 r3 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hk0 : 1 ≤ k) (hk31 : k ≤ 31)
    (hr0 : r0 < limbBase) (hr1 : r1 < limbBase)
    (hr2 : r2 < limbBase) (hr3 : r3 < limbBase) :
    let a := signed96Limbs a0 a1 a2
    let R : Int := ((r0 + r1 * limbBase + r2 * limbBase ^ 2 +
      r3 * limbBase ^ 3 : Nat) : Int)
    let out := mulRecipModel a R k
    Representable 96 out →
      toSigned 96
        ((limbVal (fxpMulRecipC a0 a1 a2 k r0 r1 r2 r3) : Nat) : Int) = out := by
  intro a R out hrep
  have hval := fxpMulRecipC_value (a0 := a0) (a1 := a1) (a2 := a2)
    (k := k) (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3)
    ha0 ha1 ha2 hk0 hk31 hr0 hr1 hr2 hr3
  have hval' : ((limbVal (fxpMulRecipC a0 a1 a2 k r0 r1 r2 r3) : Nat) : Int) =
      Int.fmod out (pow2 96) := by
    dsimp [out, mulRecipModel, a, R]
    exact hval
  let x : Int := ((limbVal (fxpMulRecipC a0 a1 a2 k r0 r1 r2 r3) : Nat) : Int)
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


end FixedPoint
