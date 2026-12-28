/-
  FixedPoint/A3CompiledEntry.lean

  Compose the compiled A3 range bounds with the limb-level signed equality,
  discharging the Representable 96 hypothesis at the compiled entry for
  both ties-even and ties-up configurations.
-/

import FixedPoint.A3CompiledRange
import FixedPoint.A3CompiledTiesUp
import FixedPoint.A1Bounds

namespace FixedPoint

def compiledA3K (x : Int) : Nat :=
  let X := x.toNat
  let sx0 := X % limbBase
  let sx1 := (X / limbBase) % limbBase
  let sx2 := (X / limbBase ^ 2) % limbBase
  let p := fxpBitlen96C sx0 sx1 sx2
  96 - p

def compiledA3R (x : Int) : Int :=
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
  fxpRecipFastR d32 d64 d96

def compiledA3RLimbs (x : Int) : Nat × Nat × Nat × Nat :=
  let R := (compiledA3R x).toNat
  (R % limbBase, (R / limbBase) % limbBase,
    (R / limbBase ^ 2) % limbBase, (R / limbBase ^ 3) % limbBase)

theorem fxpMulRecipCompiledModel_eq_params (a x : Int) :
    fxpMulRecipCompiledModel a x =
      mulRecipModel a (compiledA3R x) (compiledA3K x) := by
  dsimp [fxpMulRecipCompiledModel, compiledA3R, compiledA3K]

theorem fxpMulRecipCompiledModelHalfUp_eq_params (a x : Int) :
    fxpMulRecipCompiledModelHalfUp a x =
      mulRecipModelHalfUp a (compiledA3R x) (compiledA3K x) := by
  dsimp [fxpMulRecipCompiledModelHalfUp, mulRecipModelHalfUp,
    compiledA3R, compiledA3K]

theorem compiledA3_facts {a x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95)
    (halo : -pow2 95 ≤ a) (hahi : a < pow2 95) :
    1 ≤ compiledA3K x ∧ compiledA3K x ≤ 31 ∧
      0 ≤ compiledA3R x ∧ compiledA3R x < pow2 128 ∧
      (-pow2 253) ≤ a * compiledA3R x * pow2 (compiledA3K x) ∧
        a * compiledA3R x * pow2 (compiledA3K x) ≤ pow2 253 - pow2 158 := by
  have h := fxpMulRecipCompiled_P_bounds hxlo hxhi halo hahi
  dsimp [compiledA3K, compiledA3R]
  exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩

theorem limbVal_limbs128 (N : Nat) (hN : N < limbBase ^ 4) :
    limbVal [N % limbBase, (N / limbBase) % limbBase,
      (N / limbBase ^ 2) % limbBase,
      (N / limbBase ^ 3) % limbBase] = N := by
  let B := limbBase
  let r0 := N % B
  let r1 := (N / B) % B
  let r2 := (N / B ^ 2) % B
  let r3 := (N / B ^ 3) % B
  have hB2 : B ^ 2 = B * B := by rw [Nat.pow_two]
  have hB3 : B ^ 3 = B * B * B := by
    rw [show (3 : Nat) = 2 + 1 by decide, Nat.pow_add, hB2]
    rw [Nat.pow_one]
  have hlow : limbVal [r0, r1, r2] = N % B ^ 3 := by
    have h := splitLow96_value N
    dsimp [splitLow96, r0, r1, r2, B] at h
    exact h
  have hq_lt : N / B ^ 3 < B := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < B) : 0 < B ^ 3)]
    have hB4 : B ^ 4 = B * B ^ 3 := by
      rw [show (4 : Nat) = 1 + 3 by decide, Nat.pow_add, Nat.pow_one]
    rw [hB4] at hN
    exact hN
  have hr3 : r3 = N / B ^ 3 := by
    dsimp [r3]
    exact Nat.mod_eq_of_lt hq_lt
  have hsplit4 : limbVal [r0, r1, r2, r3] =
      limbVal [r0, r1, r2] + B ^ 3 * r3 := by
    have h := limbVal_append [r0, r1, r2] [r3]
    have h3 : limbVal [r3] = r3 := by simp [limbVal]
    rw [h3] at h
    simpa [B] using h
  change limbVal [r0, r1, r2, r3] = N
  rw [hsplit4, hlow, hr3]
  have hdec := Nat.div_add_mod N (B ^ 3)
  rw [Nat.add_comm] at hdec
  exact hdec

theorem signed96Limbs_representable {a0 a1 a2 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase) :
    -pow2 95 ≤ signed96Limbs a0 a1 a2 ∧
      signed96Limbs a0 a1 a2 < pow2 95 := by
  let B := limbBase
  let U := a0 + a1 * B + a2 * B ^ 2
  have hB2 : B ^ 2 = 2 ^ 64 := by
    dsimp [B]
    change (2 ^ 32) ^ 2 = 2 ^ 64
    rw [← Nat.pow_mul]
  have hB3 : B ^ 3 = 2 ^ 96 := by
    dsimp [B]
    change (2 ^ 32) ^ 3 = 2 ^ 96
    rw [← Nat.pow_mul]
  have hU_lt : U < 2 ^ 96 := by
    have hUeq : U = limbVal [a0, a1, a2] := by
      dsimp [U, B, limbVal]
      rw [Nat.pow_two]
      simp only [Nat.mul_add, Nat.mul_assoc]
      ac_rfl
    rw [hUeq]
    have hmem : ∀ x ∈ [a0, a1, a2], x < limbBase := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h := limbVal_lt_pow [a0, a1, a2] hmem
    simpa [B, hB3] using h
  have hU_ge : 2 ^ 95 ≤ U → 2 ^ 95 ≤ U := fun h => h
  have hpow95 : pow2 95 = ((2 ^ 95 : Nat) : Int) := (pow2_natCast 95).symm
  have hpow96 : pow2 96 = ((2 ^ 96 : Nat) : Int) := (pow2_natCast 96).symm
  have hcast_eq : ((a0 + a1 * limbBase + a2 * limbBase ^ 2 : Nat) : Int) =
      (a0 : Int) + (a1 : Int) * (limbBase : Int) +
        (a2 : Int) * (limbBase : Int) ^ 2 := by
    simp [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  dsimp [signed96Limbs, U, B]
  by_cases hsign : 2 ^ 31 ≤ a2
  · rw [if_pos hsign]
    have hUge : 2 ^ 95 ≤ a0 + a1 * limbBase + a2 * limbBase ^ 2 := by
      have h1 : 2 ^ 31 * 2 ^ 64 ≤ a2 * limbBase ^ 2 := by
        have hB2' : limbBase ^ 2 = 2 ^ 64 := hB2
        rw [hB2']
        exact Nat.mul_le_mul_right (2 ^ 64) hsign
      have hpow : 2 ^ 31 * 2 ^ 64 = 2 ^ 95 := by rw [← Nat.pow_add]
      omega
    have hU_lt' : a0 + a1 * limbBase + a2 * limbBase ^ 2 < 2 ^ 96 := by
      simpa [U, B] using hU_lt
    rw [hpow96, hpow95]
    rw [← hcast_eq]
    constructor
    · have hcast : ((2 ^ 95 : Nat) : Int) ≤
          ((a0 + a1 * limbBase + a2 * limbBase ^ 2 : Nat) : Int) :=
        Int.ofNat_le.2 hUge
      have hcast96 : ((2 ^ 96 : Nat) : Int) =
          2 * ((2 ^ 95 : Nat) : Int) := by
        have h : (2 ^ 96 : Nat) = 2 ^ 95 * 2 := by
          rw [show (96 : Nat) = 95 + 1 by decide, Nat.pow_add, Nat.pow_one]
        rw [h, Int.natCast_mul]
        change ((2 ^ 95 : Nat) : Int) * (2 : Int) = 2 * ((2 ^ 95 : Nat) : Int)
        rw [Int.mul_comm]
      have hcast' : ((a0 + a1 * limbBase + a2 * limbBase ^ 2 : Nat) : Int) <
          ((2 ^ 96 : Nat) : Int) := Int.ofNat_lt.2 hU_lt'
      omega
    · have hcast' : ((a0 + a1 * limbBase + a2 * limbBase ^ 2 : Nat) : Int) <
          ((2 ^ 96 : Nat) : Int) := Int.ofNat_lt.2 hU_lt'
      have hp95 : (0 : Int) < ((2 ^ 95 : Nat) : Int) := by
        rw [← hpow95]
        exact pow2_pos 95
      have hcast96 : ((2 ^ 96 : Nat) : Int) =
          2 * ((2 ^ 95 : Nat) : Int) := by
        have h : (2 ^ 96 : Nat) = 2 ^ 95 * 2 := by
          rw [show (96 : Nat) = 95 + 1 by decide, Nat.pow_add, Nat.pow_one]
        rw [h, Int.natCast_mul]
        change ((2 ^ 95 : Nat) : Int) * (2 : Int) = 2 * ((2 ^ 95 : Nat) : Int)
        rw [Int.mul_comm]
      omega
  · rw [if_neg hsign]
    have hU_lt' : a0 + a1 * limbBase + a2 * limbBase ^ 2 < 2 ^ 95 := by
      have hd2le : a2 + 1 ≤ 2 ^ 31 := by omega
      have hrem_lt : a0 + a1 * limbBase < limbBase ^ 2 := by
        rw [Nat.pow_two]
        have hx0 : a0 ≤ limbBase - 1 := by omega
        have hx1 : a1 ≤ limbBase - 1 := by omega
        have hmul : limbBase * a1 ≤ limbBase * (limbBase - 1) :=
          Nat.mul_le_mul_left limbBase hx1
        have hconst : limbBase * (limbBase - 1) + (limbBase - 1) + 1 =
            limbBase * limbBase := by
          have hB1 : limbBase - 1 + 1 = limbBase := Nat.sub_add_cancel (by decide)
          calc
            limbBase * (limbBase - 1) + (limbBase - 1) + 1 =
                limbBase * (limbBase - 1) + ((limbBase - 1) + 1) := by omega
            _ = limbBase * (limbBase - 1) + limbBase := by rw [hB1]
            _ = limbBase * (limbBase - 1) + limbBase * 1 := by rw [Nat.mul_one]
            _ = limbBase * ((limbBase - 1) + 1) := by rw [Nat.mul_add]
            _ = limbBase * limbBase := by rw [hB1]
        have hcomm : a1 * limbBase = limbBase * a1 := Nat.mul_comm a1 limbBase
        omega
      have hsplit : a0 + a1 * limbBase + a2 * limbBase ^ 2 =
          a2 * limbBase ^ 2 + (a0 + a1 * limbBase) := by ac_rfl
      rw [hsplit]
      have hlt : a2 * limbBase ^ 2 + (a0 + a1 * limbBase) <
          (a2 + 1) * limbBase ^ 2 := by
        have h2 : (a2 + 1) * limbBase ^ 2 =
            a2 * limbBase ^ 2 + limbBase ^ 2 := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hle : (a2 + 1) * limbBase ^ 2 ≤ 2 ^ 31 * limbBase ^ 2 :=
        Nat.mul_le_mul_right (limbBase ^ 2) hd2le
      have hpow : 2 ^ 31 * limbBase ^ 2 = 2 ^ 95 := by
        rw [hB2, ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hlt (by rwa [hpow] at hle)
    rw [hpow95]
    constructor
    · have hp : (0 : Int) ≤ ((2 ^ 95 : Nat) : Int) := Int.natCast_nonneg _
      have hcast : (0 : Int) ≤
          ((a0 + a1 * limbBase + a2 * limbBase ^ 2 : Nat) : Int) :=
        Int.natCast_nonneg _
      have hneg : -((2 ^ 95 : Nat) : Int) ≤ 0 := by omega
      exact Int.le_trans hneg hcast
    · exact Int.ofNat_lt.2 hU_lt'

theorem compiledA3RLimbs_bounds_value {x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95) :
    let L := compiledA3RLimbs x
    L.1 < limbBase ∧ L.2.1 < limbBase ∧ L.2.2.1 < limbBase ∧
      L.2.2.2 < limbBase ∧
      ((limbVal [L.1, L.2.1, L.2.2.1, L.2.2.2] : Nat) : Int) =
        compiledA3R x := by
  intro L
  have h0lo : -pow2 95 ≤ (0 : Int) := by
    have hp := pow2_pos 95
    omega
  have h0hi : (0 : Int) < pow2 95 := pow2_pos 95
  have hf := compiledA3_facts (a := 0) hxlo hxhi h0lo h0hi
  have hR0 : 0 ≤ compiledA3R x := hf.2.2.1
  have hRlt : compiledA3R x < pow2 128 := hf.2.2.2.1
  let N := (compiledA3R x).toNat
  have hNlt : N < limbBase ^ 4 := by
    dsimp [N]
    rw [limbBase_pow4]
    have hRlt' : compiledA3R x < ((2 ^ 128 : Nat) : Int) := by
      rw [pow2_natCast 128]
      exact hRlt
    exact (Int.toNat_lt hR0).mpr hRlt' 
  have hval := limbVal_limbs128 N hNlt
  dsimp [L, compiledA3RLimbs]
  refine ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), ?_⟩
  rw [hval]
  dsimp [N]
  exact Int.toNat_of_nonneg hR0

theorem fxpMulRecipCompiledEntry_signed_eq {a0 a1 a2 : Nat} {x : Int}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95) :
    let L := compiledA3RLimbs x
    toSigned 96
      ((limbVal (fxpMulRecipC a0 a1 a2 (compiledA3K x)
        L.1 L.2.1 L.2.2.1 L.2.2.2) : Nat) : Int) =
      fxpMulRecipCompiledModel (signed96Limbs a0 a1 a2) x := by
  intro L
  have hL := compiledA3RLimbs_bounds_value hxlo hxhi
  rcases hL with ⟨hr0, hr1, hr2, hr3, hRval⟩
  have hsrep := signed96Limbs_representable ha0 ha1 ha2
  have hf := compiledA3_facts (a := signed96Limbs a0 a1 a2) hxlo hxhi
    hsrep.1 hsrep.2
  have hk1 : 1 ≤ compiledA3K x := hf.1
  have hk31 : compiledA3K x ≤ 31 := hf.2.1
  have hrep : Representable 96
      (mulRecipModel (signed96Limbs a0 a1 a2) (compiledA3R x)
        (compiledA3K x)) := by
    have h := fxpMulRecipCompiledModel_representable (a := signed96Limbs a0 a1 a2)
      hxlo hxhi hsrep.1 hsrep.2
    rwa [fxpMulRecipCompiledModel_eq_params] at h
  have hR_eq : ((L.1 + L.2.1 * limbBase + L.2.2.1 * limbBase ^ 2 +
      L.2.2.2 * limbBase ^ 3 : Nat) : Int) = compiledA3R x := by
    have h4 := limbVal4 L.1 L.2.1 L.2.2.1 L.2.2.2
    rw [← h4, hRval]
  have hrep' : Representable 96
      (mulRecipModel (signed96Limbs a0 a1 a2)
        ((L.1 + L.2.1 * limbBase + L.2.2.1 * limbBase ^ 2 +
          L.2.2.2 * limbBase ^ 3 : Nat) : Int) (compiledA3K x)) := by
    rw [hR_eq]
    exact hrep
  have hsigned := fxpMulRecipC_signed_eq_mulRecipModel
    (a0 := a0) (a1 := a1) (a2 := a2) (k := compiledA3K x)
    (r0 := L.1) (r1 := L.2.1) (r2 := L.2.2.1) (r3 := L.2.2.2)
    ha0 ha1 ha2 hk1 hk31 hr0 hr1 hr2 hr3 hrep'
  rw [fxpMulRecipCompiledModel_eq_params]
  rw [← hR_eq]
  exact hsigned

theorem fxpMulRecipCompiledEntryHalfUp_signed_eq {a0 a1 a2 : Nat} {x : Int}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95) :
    let L := compiledA3RLimbs x
    toSigned 96
      ((limbVal (fxpMulRecipUpC a0 a1 a2 (compiledA3K x)
        L.1 L.2.1 L.2.2.1 L.2.2.2) : Nat) : Int) =
      fxpMulRecipCompiledModelHalfUp (signed96Limbs a0 a1 a2) x := by
  intro L
  have hL := compiledA3RLimbs_bounds_value hxlo hxhi
  rcases hL with ⟨hr0, hr1, hr2, hr3, hRval⟩
  have hsrep := signed96Limbs_representable ha0 ha1 ha2
  have hf := compiledA3_facts (a := signed96Limbs a0 a1 a2) hxlo hxhi
    hsrep.1 hsrep.2
  have hk1 : 1 ≤ compiledA3K x := hf.1
  have hk31 : compiledA3K x ≤ 31 := hf.2.1
  have hrep : Representable 96
      (mulRecipModelHalfUp (signed96Limbs a0 a1 a2) (compiledA3R x)
        (compiledA3K x)) := by
    have h := fxpMulRecipCompiledModelHalfUp_representable
      (a := signed96Limbs a0 a1 a2) hxlo hxhi hsrep.1 hsrep.2
    rwa [fxpMulRecipCompiledModelHalfUp_eq_params] at h
  have hR_eq : ((L.1 + L.2.1 * limbBase + L.2.2.1 * limbBase ^ 2 +
      L.2.2.2 * limbBase ^ 3 : Nat) : Int) = compiledA3R x := by
    have h4 := limbVal4 L.1 L.2.1 L.2.2.1 L.2.2.2
    rw [← h4, hRval]
  have hrep' : Representable 96
      (mulRecipModelHalfUp (signed96Limbs a0 a1 a2)
        ((L.1 + L.2.1 * limbBase + L.2.2.1 * limbBase ^ 2 +
          L.2.2.2 * limbBase ^ 3 : Nat) : Int) (compiledA3K x)) := by
    rw [hR_eq]
    exact hrep
  have hsigned := fxpMulRecipUpC_signed_eq_mulRecipHalfUp
    (a0 := a0) (a1 := a1) (a2 := a2) (k := compiledA3K x)
    (r0 := L.1) (r1 := L.2.1) (r2 := L.2.2.1) (r3 := L.2.2.2)
    ha0 ha1 ha2 hk1 hk31 hr0 hr1 hr2 hr3 hrep'
  rw [fxpMulRecipCompiledModelHalfUp_eq_params]
  rw [← hR_eq]
  exact hsigned

end FixedPoint
