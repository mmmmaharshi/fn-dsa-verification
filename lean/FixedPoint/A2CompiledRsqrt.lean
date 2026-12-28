/-
  FixedPoint/A2CompiledRsqrt.lean

  Limb-level model of the compiled `fxp_rsqrt_fast` path in
  `fpr/fxp32.64/ops_c.c`: 96x64 multiply, 160-bit right shift to low
  96 bits, and the final full-96-bit Newton step.
-/

import FixedPoint.A2CompiledSqrt
import FixedPoint.CorrectionScan

namespace FixedPoint

/-- Generic limb-list valuation with an arbitrary base. -/
def limbValAt (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + B * limbValAt B xs

theorem limbValAt_limbBase (xs : List Nat) :
    limbValAt limbBase xs = limbVal xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp [limbValAt, limbVal]
    rw [ih]

theorem limbValAt_cons5 (B x0 x1 x2 x3 x4 x5 : Nat) :
    limbValAt B [x0, x1, x2, x3, x4, x5] =
      limbValAt B [x0, x1, x2, x3, x4] + x5 * B ^ 5 := by
  dsimp [limbValAt]
  have h5 : B ^ 5 = B * (B * (B * (B * B))) := by
    rw [show (5:Nat) = 1 + 4 by decide, Nat.pow_add, Nat.pow_one]
    rw [show (4:Nat) = 2 + 2 by decide, Nat.pow_add, Nat.pow_two]
    ac_rfl
  rw [h5]
  simp only [Nat.mul_add]
  ac_rfl

theorem limbValAt3 (B x0 x1 x2 : Nat) :
    limbValAt B [x0, x1, x2] = x0 + x1 * B + x2 * B ^ 2 := by
  dsimp [limbValAt]
  rw [Nat.pow_two]
  rw [Nat.mul_add]
  ac_rfl

theorem limbValAt2 (B x0 x1 : Nat) :
    limbValAt B [x0, x1] = x0 + x1 * B := by
  dsimp [limbValAt]
  ac_rfl

/-- Literal limb loop `umul96_64`: 96-bit `a` times 64-bit `b`
    (`b0 + b1 * 2^32`), five 32-bit output limbs. -/
def umul96_64_limbs (a0 a1 a2 b0 b1 : Nat) : List Nat :=
  let r0 := row0Of a0 b0 b1 0
  let r1 := row1Of a0 a1 b0 b1 0
  let r2 := row2Of a0 a1 a2 b0 b1 0
  [r0.q0, r1.q0, r2.q0, r2.q1, r2.q2]

theorem umul96_64_limbs_bounds {a0 a1 a2 b0 b1 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase) :
    ∀ x ∈ umul96_64_limbs a0 a1 a2 b0 b1, x < limbBase := by
  have h := mul96Model_bounds a0 a1 a2 b0 b1 0
    ha0 ha1 ha2 hb0 hb1 (by decide)
  intro x hx
  dsimp [umul96_64_limbs] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1

theorem umul96_64_limbs_lt_pow {a0 a1 a2 b0 b1 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase) :
    limbVal (umul96_64_limbs a0 a1 a2 b0 b1) < limbBase ^ 5 := by
  have hmem := umul96_64_limbs_bounds ha0 ha1 ha2 hb0 hb1
  have h := limbVal_lt_pow (umul96_64_limbs a0 a1 a2 b0 b1) hmem
  simpa [umul96_64_limbs] using h

theorem umul96_64_limbs_value {a0 a1 a2 b0 b1 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase)
    (ha_lt : a0 + a1 * limbBase + a2 * limbBase ^ 2 < limbBase ^ 3)
    (hb_lt : b0 + b1 * limbBase < limbBase ^ 2) :
    limbVal (umul96_64_limbs a0 a1 a2 b0 b1) =
      (a0 + a1 * limbBase + a2 * limbBase ^ 2) *
        (b0 + b1 * limbBase) := by
  let B := limbBase
  have hBpos : 0 < B := by dsimp [B, limbBase]; decide
  have hfull := mul96_value_explicit a0 a1 a2 b0 b1 0
  have hbval : b0 + b1 * B + 0 * B ^ 2 = b0 + b1 * B := by omega
  rw [hbval] at hfull
  have hcons : limbVal (mul96Model a0 a1 a2 b0 b1 0) =
      limbVal (umul96_64_limbs a0 a1 a2 b0 b1) +
        (row2Of a0 a1 a2 b0 b1 0).carry * B ^ 5 := by
    have h1 : limbValAt B (mul96Model a0 a1 a2 b0 b1 0) =
        limbValAt B [ (row0Of a0 b0 b1 0).q0, (row1Of a0 a1 b0 b1 0).q0,
          (row2Of a0 a1 a2 b0 b1 0).q0, (row2Of a0 a1 a2 b0 b1 0).q1,
          (row2Of a0 a1 a2 b0 b1 0).q2,
          (row2Of a0 a1 a2 b0 b1 0).carry ] := rfl
    have h2 := limbValAt_cons5 B
      (row0Of a0 b0 b1 0).q0 (row1Of a0 a1 b0 b1 0).q0
      (row2Of a0 a1 a2 b0 b1 0).q0 (row2Of a0 a1 a2 b0 b1 0).q1
      (row2Of a0 a1 a2 b0 b1 0).q2 (row2Of a0 a1 a2 b0 b1 0).carry
    have h3 : limbValAt B (umul96_64_limbs a0 a1 a2 b0 b1) =
        limbValAt B [ (row0Of a0 b0 b1 0).q0, (row1Of a0 a1 b0 b1 0).q0,
          (row2Of a0 a1 a2 b0 b1 0).q0, (row2Of a0 a1 a2 b0 b1 0).q1,
          (row2Of a0 a1 a2 b0 b1 0).q2 ] := rfl
    have h4 : limbVal (mul96Model a0 a1 a2 b0 b1 0) =
        limbValAt B (mul96Model a0 a1 a2 b0 b1 0) := by
      dsimp [B]
      exact (limbValAt_limbBase _).symm
    have h5 : limbVal (umul96_64_limbs a0 a1 a2 b0 b1) =
        limbValAt B (umul96_64_limbs a0 a1 a2 b0 b1) := by
      dsimp [B]
      exact (limbValAt_limbBase _).symm
    rw [h4, h1, h2]
    rw [h5, h3]
  have hprodlt : (a0 + a1 * B + a2 * B ^ 2) * (b0 + b1 * B) < B ^ 5 := by
    have hB3 : B ^ 3 * B ^ 2 = B ^ 5 := by
      rw [← Nat.pow_add]
    rw [← hB3]
    exact Nat.mul_lt_mul_of_lt_of_lt ha_lt hb_lt
  have humlt := umul96_64_limbs_lt_pow ha0 ha1 ha2 hb0 hb1
  have humlt' : limbVal (umul96_64_limbs a0 a1 a2 b0 b1) < B ^ 5 := by
    dsimp [B]
    exact humlt
  have hcarry0 : (row2Of a0 a1 a2 b0 b1 0).carry = 0 := by
    by_cases hc : (row2Of a0 a1 a2 b0 b1 0).carry = 0
    · exact hc
    · have hge : 1 ≤ (row2Of a0 a1 a2 b0 b1 0).carry := by omega
      have hmul : B ^ 5 ≤ (row2Of a0 a1 a2 b0 b1 0).carry * B ^ 5 := by
        have := Nat.mul_le_mul_right (B ^ 5) hge
        simpa [Nat.one_mul] using this
      have hval : limbVal (umul96_64_limbs a0 a1 a2 b0 b1) +
          (row2Of a0 a1 a2 b0 b1 0).carry * B ^ 5 =
          (a0 + a1 * B + a2 * B ^ 2) * (b0 + b1 * B) := by
        rw [← hcons]
        dsimp [B] at hfull ⊢
        exact hfull
      omega
  dsimp [B] at hfull hcons
  rw [hcons, hcarry0, Nat.zero_mul, Nat.add_zero] at hfull
  exact hfull


/-- Limb selection helper for the 5-limb 160-bit source. -/
def u160Limb (a0 a1 a2 a3 a4 i : Nat) : Nat :=
  match i with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | _ => 0

/-- Literal `u160_shr96`: low 96 bits of a 160-bit right shift. -/
def u160Shr96C (a0 a1 a2 a3 a4 n : Nat) : List Nat :=
  let wsh := n / 32
  let bsh := n % 32
  let lo (i : Nat) := u160Limb a0 a1 a2 a3 a4 (i + wsh)
  let hi (i : Nat) := u160Limb a0 a1 a2 a3 a4 (i + wsh + 1)
  let shr (i : Nat) :=
    if bsh = 0 then lo i
    else cOr (cShr (lo i) bsh) (cShl (hi i) (32 - bsh))
  [shr 0, shr 1, shr 2]

theorem cOr_comm_eq (x y : Nat) : cOr x y = cOr y x := by
  dsimp [cOr]
  exact Nat.or_comm x y

theorem u160Pair_eq {a b p : Nat}
    (ha : a < limbBase) (hb : b < limbBase) (hp0 : 0 < p) (hp : p < 32) :
    cOr (cShr a p) (cShl b (32 - p)) =
      a / 2 ^ p + 2 ^ (32 - p) * (b % 2 ^ p) := by
  let q := a / 2 ^ p
  let r := b % 2 ^ p
  let i := 32 - p
  have hi : i < 32 := by dsimp [i]; omega
  have hshr : cShr a p = q := by dsimp [q]; rw [cShr_eq]
  have hshl : cShl b (32 - p) = 2 ^ i * r := by
    dsimp [i, r]
    have hsub : 32 - (32 - p) = p := by omega
    have h := cShl_eq_pow_mul_mod b (32 - p) (by omega)
    rw [hsub] at h
    exact h
  have hqlt : q < 2 ^ i := by
    dsimp [q, i]
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))]
    have hpow : 2 ^ p * 2 ^ (32 - p) = 2 ^ 32 := by
      rw [← Nat.pow_add]
      have hsum : p + (32 - p) = 32 := by omega
      rw [hsum]
    have hB : limbBase = 2 ^ 32 := rfl
    have hpow' : 2 ^ (32 - p) * 2 ^ p = 2 ^ 32 := by
      rw [Nat.mul_comm, hpow]
    rw [hpow']
    omega
  have hor : 2 ^ i * r + q = 2 ^ i * r ||| q :=
    Nat.two_pow_add_eq_or_of_lt (i := i) hqlt r
  rw [hshr, hshl]
  dsimp [cOr]
  calc
    q ||| 2 ^ i * r = 2 ^ i * r ||| q := Nat.or_comm q (2 ^ i * r)
    _ = 2 ^ i * r + q := hor.symm
    _ = q + 2 ^ i * r := Nat.add_comm _ _

theorem u160Shr96C_eq_62 (a0 a1 a2 a3 a4 : Nat) :
    u160Shr96C a0 a1 a2 a3 a4 62 =
      [cOr (cShr a1 30) (cShl a2 2),
        cOr (cShr a2 30) (cShl a3 2),
        cOr (cShr a3 30) (cShl a4 2)] := by
  simp [u160Shr96C, u160Limb]

theorem u160Shr96C_eq_63 (a0 a1 a2 a3 a4 : Nat) :
    u160Shr96C a0 a1 a2 a3 a4 63 =
      [cOr (cShr a1 31) (cShl a2 1),
        cOr (cShr a2 31) (cShl a3 1),
        cOr (cShr a3 31) (cShl a4 1)] := by
  simp [u160Shr96C, u160Limb]

theorem u160Shr96C_eq_64 (a0 a1 a2 a3 a4 : Nat) :
    u160Shr96C a0 a1 a2 a3 a4 64 = [a2, a3, a4] := by
  simp [u160Shr96C, u160Limb]

theorem u160Shr96C_value_generic {p f shift : Nat}
    (hp0 : 0 < p) (hp : p < 32)
    (hf : f = 2 ^ (32 - p))
    (hPB : 2 ^ p * limbBase = shift)
    (hfP : f * 2 ^ p = limbBase)
    (hB2 : limbBase ^ 2 = f * shift)
    (a0 a1 a2 a3 a4 : Nat)
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (ha3 : a3 < limbBase) (ha4 : a4 < limbBase) :
    limbVal
      [cOr (cShr a1 p) (cShl a2 (32 - p)),
        cOr (cShr a2 p) (cShl a3 (32 - p)),
        cOr (cShr a3 p) (cShl a4 (32 - p))] =
      ((a0 + a1 * limbBase + a2 * limbBase ^ 2 +
        a3 * limbBase ^ 3 + a4 * limbBase ^ 4) / shift) % limbBase ^ 3 := by
  let B := limbBase
  let P2 := 2 ^ p
  let q1 := a1 / P2
  let r1 := a1 % P2
  let q2 := a2 / P2
  let r2 := a2 % P2
  let q3 := a3 / P2
  let r3 := a3 % P2
  let q4 := a4 / P2
  let r4 := a4 % P2
  let L0 := q1 + f * r2
  let L1 := q2 + f * r3
  let L2 := q3 + f * r4
  let L := L0 + B * L1 + B ^ 2 * L2
  have hBpos : 0 < B := by dsimp [B, limbBase]; decide
  have hP2pos : 0 < P2 := by dsimp [P2]; exact Nat.pow_pos (by decide : 0 < 2)
  have hP2eq : P2 = 2 ^ p := rfl
  have hPB' : P2 * B = shift := by
    dsimp [P2, B]
    exact hPB
  have hfP' : f * P2 = B := by
    dsimp [P2, B]
    exact hfP
  have hfpos : 0 < f := by
    rw [hf]
    exact Nat.pow_pos (by decide : 0 < 2)
  have hB2' : B ^ 2 = f * shift := by dsimp [B]; exact hB2
  have hq1 : P2 * q1 + r1 = a1 := by dsimp [q1, r1]; exact Nat.div_add_mod a1 P2
  have hq2 : P2 * q2 + r2 = a2 := by dsimp [q2, r2]; exact Nat.div_add_mod a2 P2
  have hq3 : P2 * q3 + r3 = a3 := by dsimp [q3, r3]; exact Nat.div_add_mod a3 P2
  have hq4 : P2 * q4 + r4 = a4 := by dsimp [q4, r4]; exact Nat.div_add_mod a4 P2
  have hr1 : r1 < P2 := by dsimp [r1]; exact Nat.mod_lt a1 hP2pos
  have hr2 : r2 < P2 := by dsimp [r2]; exact Nat.mod_lt a2 hP2pos
  have hr3 : r3 < P2 := by dsimp [r3]; exact Nat.mod_lt a3 hP2pos
  have hr4 : r4 < P2 := by dsimp [r4]; exact Nat.mod_lt a4 hP2pos
  -- pair equalities give the three limbs
  have hp1 := u160Pair_eq (a := a1) (b := a2) ha1 ha2 hp0 hp
  have hp2 := u160Pair_eq (a := a2) (b := a3) ha2 ha3 hp0 hp
  have hp3 := u160Pair_eq (a := a3) (b := a4) ha3 ha4 hp0 hp
  have hL0 : cOr (cShr a1 p) (cShl a2 (32 - p)) = L0 := by
    rw [hp1]
    dsimp [L0, q1, r2]
    rw [← hf]
  have hL1 : cOr (cShr a2 p) (cShl a3 (32 - p)) = L1 := by
    rw [hp2]
    dsimp [L1, q2, r3]
    rw [← hf]
  have hL2 : cOr (cShr a3 p) (cShl a4 (32 - p)) = L2 := by
    rw [hp3]
    dsimp [L2, q3, r4]
    rw [← hf]
  -- bounds on L limbs
  have hq1le : q1 ≤ f - 1 := by
    have hlt : q1 < f := by
      dsimp [q1]
      rw [Nat.div_lt_iff_lt_mul hP2pos]
      have hcomm : f * P2 = B := hfP'
      rw [hcomm]
      dsimp [B]
      exact ha1
    omega
  have hq2le : q2 ≤ f - 1 := by
    have hlt : q2 < f := by
      dsimp [q2]
      rw [Nat.div_lt_iff_lt_mul hP2pos]
      have hcomm : f * P2 = B := hfP'
      rw [hcomm]
      dsimp [B]
      exact ha2
    omega
  have hq3le : q3 ≤ f - 1 := by
    have hlt : q3 < f := by
      dsimp [q3]
      rw [Nat.div_lt_iff_lt_mul hP2pos]
      have hcomm : f * P2 = B := hfP'
      rw [hcomm]
      dsimp [B]
      exact ha3
    omega
  have hr2le : r2 ≤ P2 - 1 := by omega
  have hr3le : r3 ≤ P2 - 1 := by omega
  have hr4le : r4 ≤ P2 - 1 := by omega
  have hfr2le : f * r2 ≤ f * (P2 - 1) := Nat.mul_le_mul_left f hr2le
  have hfr3le : f * r3 ≤ f * (P2 - 1) := Nat.mul_le_mul_left f hr3le
  have hfr4le : f * r4 ≤ f * (P2 - 1) := Nat.mul_le_mul_left f hr4le
  have hfPsub : f * (P2 - 1) = B - f := by
    have hP2sub : P2 - 1 + 1 = P2 := Nat.sub_add_cancel (by omega : 1 ≤ P2)
    calc
      f * (P2 - 1) = f * (P2 - 1) + f - f := by omega
      _ = f * (P2 - 1 + 1) - f := by rw [Nat.mul_add, Nat.mul_one]
      _ = f * P2 - f := by rw [hP2sub]
      _ = B - f := by rw [hfP']
  have hfleB : f ≤ B := by
    have : f * 1 ≤ f * P2 := Nat.mul_le_mul_left f (by omega)
    rw [Nat.mul_one, hfP'] at this
    exact this
  have hL0lt : L0 < B := by
    dsimp [L0]
    omega
  have hL1lt : L1 < B := by
    dsimp [L1]
    omega
  have hL2lt : L2 < B := by
    dsimp [L2]
    omega
  have hLval : limbVal [L0, L1, L2] = L := by
    have h1 := limbValAt3 B L0 L1 L2
    have h2 : limbValAt B [L0, L1, L2] = limbVal [L0, L1, L2] := by
      dsimp [B]
      exact limbValAt_limbBase _
    rw [h2] at h1
    rw [h1]
    dsimp [L]
    ac_rfl
  have hLlt : L < B ^ 3 := by
    have hval := limbVal_lt_pow [L0, L1, L2]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
    rw [hLval] at hval
    simpa using hval
  -- A = shift*(L + B^3*q4) + (B*r1 + a0)
  have ha1B : a1 * B = q1 * shift + B * r1 := by
    calc
      a1 * B = (P2 * q1 + r1) * B := by rw [hq1]
      _ = P2 * q1 * B + r1 * B := Nat.add_mul _ _ _
      _ = q1 * (P2 * B) + B * r1 := by
            have e1 : P2 * q1 * B = q1 * (P2 * B) := by ac_rfl
            have e2 : r1 * B = B * r1 := by ac_rfl
            rw [e1, e2]
      _ = q1 * shift + B * r1 := by rw [hPB']
  have hfa2 : f * a2 = B * q2 + f * r2 := by
    calc
      f * a2 = f * (P2 * q2 + r2) := by rw [hq2]
      _ = f * (P2 * q2) + f * r2 := Nat.mul_add _ _ _
      _ = (f * P2) * q2 + f * r2 := by rw [Nat.mul_assoc]
      _ = B * q2 + f * r2 := by rw [hfP']
  have hfa3 : f * a3 = B * q3 + f * r3 := by
    calc
      f * a3 = f * (P2 * q3 + r3) := by rw [hq3]
      _ = f * (P2 * q3) + f * r3 := Nat.mul_add _ _ _
      _ = (f * P2) * q3 + f * r3 := by rw [Nat.mul_assoc]
      _ = B * q3 + f * r3 := by rw [hfP']
  have hfa4 : f * a4 = B * q4 + f * r4 := by
    calc
      f * a4 = f * (P2 * q4 + r4) := by rw [hq4]
      _ = f * (P2 * q4) + f * r4 := Nat.mul_add _ _ _
      _ = (f * P2) * q4 + f * r4 := by rw [Nat.mul_assoc]
      _ = B * q4 + f * r4 := by rw [hfP']
  have hfS : f * (a2 + B * a3 + B ^ 2 * a4) =
      f * r2 + B * L1 + B ^ 2 * L2 + B ^ 3 * q4 := by
    dsimp [L1, L2]
    calc
      f * (a2 + B * a3 + B ^ 2 * a4)
          = f * a2 + f * (B * a3) + f * (B ^ 2 * a4) := by
              rw [Nat.mul_add, Nat.mul_add]
      _ = f * a2 + B * (f * a3) + B ^ 2 * (f * a4) := by
              have e1 : f * (B * a3) = B * (f * a3) := by ac_rfl
              have e2 : f * (B ^ 2 * a4) = B ^ 2 * (f * a4) := by ac_rfl
              rw [e1, e2]
      _ = (B * q2 + f * r2) + B * (B * q3 + f * r3) +
            B ^ 2 * (B * q4 + f * r4) := by
              rw [hfa2, hfa3, hfa4]
      _ = f * r2 + B * (q2 + f * r3) + B ^ 2 * (q3 + f * r4) +
            B ^ 3 * q4 := by
              simp only [Nat.mul_add, Nat.add_mul]
              rw [Nat.pow_two]
              rw [show B ^ 3 = B * (B * B) by
                rw [show (3:Nat) = 2 + 1 by decide, Nat.pow_add, Nat.pow_one]
                rw [Nat.pow_two]
                ac_rfl]
              ac_rfl
  have h234 : B ^ 2 * a2 + B ^ 3 * a3 + B ^ 4 * a4 =
      shift * (f * r2 + B * L1 + B ^ 2 * L2 + B ^ 3 * q4) := by
    have hB3 : B ^ 3 = B * B ^ 2 := by
      rw [show (3:Nat) = 1 + 2 by decide, Nat.pow_add, Nat.pow_one]
    have hB4 : B ^ 4 = B ^ 2 * B ^ 2 := by
      rw [show (4:Nat) = 2 + 2 by decide, Nat.pow_add]
    calc
      B ^ 2 * a2 + B ^ 3 * a3 + B ^ 4 * a4
          = B ^ 2 * a2 + B ^ 2 * (B * a3) + B ^ 2 * (B ^ 2 * a4) := by
              rw [hB3, hB4]
              have e1 : B * B ^ 2 * a3 = B ^ 2 * (B * a3) := by ac_rfl
              have e2 : B ^ 2 * B ^ 2 * a4 = B ^ 2 * (B ^ 2 * a4) := by ac_rfl
              rw [e1, e2]
      _ = B ^ 2 * (a2 + B * a3 + B ^ 2 * a4) := by
              rw [← Nat.mul_add, ← Nat.mul_add]
      _ = (f * shift) * (a2 + B * a3 + B ^ 2 * a4) := by rw [hB2']
      _ = shift * (f * (a2 + B * a3 + B ^ 2 * a4)) := by ac_rfl
      _ = shift * (f * r2 + B * L1 + B ^ 2 * L2 + B ^ 3 * q4) := by rw [hfS]
  have hA : a0 + a1 * B + a2 * B ^ 2 + a3 * B ^ 3 + a4 * B ^ 4 =
      shift * (L + B ^ 3 * q4) + (B * r1 + a0) := by
    calc
      a0 + a1 * B + a2 * B ^ 2 + a3 * B ^ 3 + a4 * B ^ 4
          = a0 + a1 * B + (B ^ 2 * a2 + B ^ 3 * a3 + B ^ 4 * a4) := by ac_rfl
      _ = a0 + (q1 * shift + B * r1) +
            shift * (f * r2 + B * L1 + B ^ 2 * L2 + B ^ 3 * q4) := by
              rw [ha1B, h234]
      _ = shift * (L + B ^ 3 * q4) + (B * r1 + a0) := by
              dsimp [L, L0]
              simp only [Nat.mul_add]
              ac_rfl
  -- R < shift
  have hRlt : B * r1 + a0 < shift := by
    have hbr1 : B * r1 ≤ B * (P2 - 1) := Nat.mul_le_mul_left B (by omega)
    have hBP2 : B * P2 = shift := by rw [Nat.mul_comm, hPB']
    have hBP2sub : B * (P2 - 1) = B * P2 - B := by
      have hP2sub : P2 - 1 + 1 = P2 := Nat.sub_add_cancel (by omega : 1 ≤ P2)
      calc
        B * (P2 - 1) = B * (P2 - 1) + B - B := by omega
        _ = B * (P2 - 1 + 1) - B := by rw [Nat.mul_add, Nat.mul_one]
        _ = B * P2 - B := by rw [hP2sub]
    have ha0le : a0 ≤ B - 1 := by omega
    have hBle : B ≤ shift := by
      have h1 : B * 1 ≤ B * P2 := Nat.mul_le_mul_left B (by omega)
      rw [Nat.mul_one, hBP2] at h1
      exact h1
    omega
  have hshiftpos : 0 < shift := by
    have h1 : 0 < B * P2 := Nat.mul_pos hBpos hP2pos
    have hBP2 : B * P2 = shift := by rw [Nat.mul_comm, hPB']
    omega
  -- division and modulo
  have hdiv : (a0 + a1 * B + a2 * B ^ 2 + a3 * B ^ 3 + a4 * B ^ 4) / shift =
      L + B ^ 3 * q4 := by
    rw [hA]
    rw [Nat.mul_add_div hshiftpos]
    rw [Nat.div_eq_of_lt hRlt]
    omega
  rw [hL0, hL1, hL2, hdiv, hLval]
  rw [Nat.add_mul_mod_self_left]
  rw [Nat.mod_eq_of_lt hLlt]

theorem u160Shr96C_value_62 {a0 a1 a2 a3 a4 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (ha3 : a3 < limbBase) (ha4 : a4 < limbBase) :
    limbVal (u160Shr96C a0 a1 a2 a3 a4 62) =
      ((a0 + a1 * limbBase + a2 * limbBase ^ 2 +
        a3 * limbBase ^ 3 + a4 * limbBase ^ 4) / 2 ^ 62) % limbBase ^ 3 := by
  rw [u160Shr96C_eq_62]
  exact u160Shr96C_value_generic (p := 30) (f := 4) (shift := 2 ^ 62)
    (by decide) (by decide) (by decide)
    (by rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_add])
    (by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; rfl)
    (by decide)
    a0 a1 a2 a3 a4 ha0 ha1 ha2 ha3 ha4

theorem u160Shr96C_value_63 {a0 a1 a2 a3 a4 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (ha3 : a3 < limbBase) (ha4 : a4 < limbBase) :
    limbVal (u160Shr96C a0 a1 a2 a3 a4 63) =
      ((a0 + a1 * limbBase + a2 * limbBase ^ 2 +
        a3 * limbBase ^ 3 + a4 * limbBase ^ 4) / 2 ^ 63) % limbBase ^ 3 := by
  rw [u160Shr96C_eq_63]
  exact u160Shr96C_value_generic (p := 31) (f := 2) (shift := 2 ^ 63)
    (by decide) (by decide) (by decide)
    (by rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_add])
    (by rw [show (2 : Nat) = 2 ^ 1 by decide, ← Nat.pow_add]; rfl)
    (by decide)
    a0 a1 a2 a3 a4 ha0 ha1 ha2 ha3 ha4

theorem xor_all_eq_sub : ∀ (n x : Nat), x < 2 ^ n →
    (2 ^ n - 1) ^^^ x = 2 ^ n - 1 - x
  | 0, x, hx => by
      have hx0 : x = 0 := by omega
      subst hx0
      decide
  | n + 1, x, hx => by
      let y := x / 2
      let b := x % 2
      have hxeq : x = 2 * y + b := by
        dsimp [y, b]
        exact (Nat.div_add_mod x 2).symm
      have hb : b < 2 := by dsimp [b]; exact Nat.mod_lt x (by decide)
      have hy : y < 2 ^ n := by
        dsimp [y]
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [Nat.pow_succ]
        rw [← hpow]
        exact hx
      have hpowpos : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
      have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      have hCeq : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by omega
      have hCdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
        rw [hCeq, Nat.add_comm, Nat.add_mul_div_left 1 (2 ^ n - 1) (by decide)]
        rw [Nat.div_eq_of_lt (by decide : (1 : Nat) < 2), Nat.zero_add]
      have hnum : 2 ^ (n + 1) - 1 - x = (1 - b) + 2 * (2 ^ n - 1 - y) := by
        omega
      have hb1 : 1 - b < 2 := by omega
      have hih := xor_all_eq_sub n y hy
      have hdivL : ((2 ^ (n + 1) - 1) ^^^ x) / 2 = 2 ^ n - 1 - y := by
        rw [Nat.xor_div_two, hCdiv]
        dsimp [y]
        rw [hih]
      have hdivR : (2 ^ (n + 1) - 1 - x) / 2 = 2 ^ n - 1 - y := by
        rw [hnum, Nat.add_mul_div_left (1 - b) (2 ^ n - 1 - y) (by decide)]
        rw [Nat.div_eq_of_lt hb1, Nat.zero_add]
      have hmodL : ((2 ^ (n + 1) - 1) ^^^ x) % 2 = 1 - b := by
        have h := Nat.xor_mod_two_pow (a := 2 ^ (n + 1) - 1) (b := x) (n := 1)
        have hA : (2 ^ (n + 1) - 1) % 2 = 1 := by
          rw [hCeq]
          rw [show 2 * (2 ^ n - 1) + 1 = 1 + 2 * (2 ^ n - 1) by omega]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : (1 : Nat) < 2)]
        have hB : x % 2 = b := rfl
        rw [h, hA, hB]
        have hb01 : b = 0 ∨ b = 1 := by omega
        rcases hb01 with hb0 | hb1'
        · rw [hb0]; decide
        · rw [hb1']; decide
      have hmodR : (2 ^ (n + 1) - 1 - x) % 2 = 1 - b := by
        rw [hnum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb1]
      have hL := Nat.div_add_mod ((2 ^ (n + 1) - 1) ^^^ x) 2
      have hR := Nat.div_add_mod (2 ^ (n + 1) - 1 - x) 2
      omega

theorem cNot_eq_sub {x : Nat} (hx : x < limbBase) :
    cNot x = limbBase - 1 - x := by
  have hx32 : x < 2 ^ 32 := by simpa [limbBase] using hx
  have hxor := xor_all_eq_sub 32 x hx32
  have hcU : cU32 x = x := by
    dsimp [cU32, u32Mod]
    exact Nat.mod_eq_of_lt hx32
  dsimp [cNot]
  rw [hcU]
  dsimp [u32All, u32Mod, limbBase]
  exact hxor

theorem cNot_lt {x : Nat} (hx : x < limbBase) : cNot x < limbBase := by
  rw [cNot_eq_sub hx]
  omega

theorem cNot_add_one_eq {x : Nat} (hx : x < limbBase) :
    cNot x + (1 + x) = limbBase := by
  rw [cNot_eq_sub hx]
  omega

theorem cNot_sum_add_eq (b0 b1 b2 : Nat)
    (h0 : cNot b0 + (1 + b0) = limbBase)
    (h1 : cNot b1 + (1 + b1) = limbBase)
    (h2 : cNot b2 + (1 + b2) = limbBase) :
    cNot b0 + limbBase * cNot b1 + limbBase ^ 2 * cNot b2 +
      (b0 + limbBase * b1 + limbBase ^ 2 * b2) = limbBase ^ 3 - 1 := by
  let B := limbBase
  have hB : 1 ≤ B := by dsimp [B, limbBase]; decide
  have hB2 : B ^ 2 = B * B := by rw [Nat.pow_two]
  have hB3 : B ^ 3 = B ^ 2 * B := by
    rw [show (3:Nat) = 2 + 1 by decide, Nat.pow_add, Nat.pow_one]
  have hd0 : cNot b0 + b0 = B - 1 := by omega
  have hm1 : B * cNot b1 + B * (1 + b1) = B * B := by
    rw [← Nat.mul_add, h1]
  have hm1' : B * cNot b1 + (B + B * b1) = B * B := by
    rw [Nat.mul_add, Nat.mul_one] at hm1
    omega
  have hm2 : B ^ 2 * cNot b2 + B ^ 2 * (1 + b2) = B ^ 2 * B := by
    rw [← Nat.mul_add, h2]
  have hm2' : B ^ 2 * cNot b2 + (B ^ 2 + B ^ 2 * b2) = B ^ 2 * B := by
    rw [Nat.mul_add, Nat.mul_one] at hm2
    omega
  dsimp [B] at *
  omega

def fxpSubThreeQ94C (b0 b1 b2 : Nat) : List Nat :=
  let c0 := 1 + 0 + cNot b0
  let e0 := cU32 c0
  let c1 := c0 / limbBase + 0 + cNot b1
  let e1 := cU32 c1
  let c2 := c1 / limbBase + 0xC0000000 + cNot b2
  let e2 := cU32 c2
  [e0, e1, e2]

theorem fxpSubThreeQ94C_eq_addScan (b0 b1 b2 : Nat) :
    fxpSubThreeQ94C b0 b1 b2 =
      (addScan [0, 0, 0xC0000000] [cNot b0, cNot b1, cNot b2] 1).1 := by
  dsimp [fxpSubThreeQ94C, addScan]
  rfl

theorem fxpSubThreeQ94C_value {b0 b1 b2 : Nat}
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase) (hb2 : b2 < limbBase)
    (hbM : b0 + b1 * limbBase + b2 * limbBase ^ 2 ≤
      0xC0000000 * limbBase ^ 2) :
    limbVal (fxpSubThreeQ94C b0 b1 b2) =
      0xC0000000 * limbBase ^ 2 -
        (b0 + b1 * limbBase + b2 * limbBase ^ 2) := by
  let B := limbBase
  let M := 0xC0000000 * B ^ 2
  let b := b0 + b1 * B + b2 * B ^ 2
  have hBpos : 0 < B := by dsimp [B, limbBase]; decide
  have hB3pos : 0 < B ^ 3 := Nat.pow_pos hBpos
  have hC0 : cNot b0 < B := cNot_lt hb0
  have hC1 : cNot b1 < B := cNot_lt hb1
  have hC2 : cNot b2 < B := cNot_lt hb2
  have hthree_lt : ∀ x ∈ [0, 0, 0xC0000000], x < B := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have hnot_lt : ∀ x ∈ [cNot b0, cNot b1, cNot b2], x < B := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hscan := addScan_value [0, 0, 0xC0000000] [cNot b0, cNot b1, cNot b2] 1
    rfl (by decide) hthree_lt hnot_lt
  -- value of the three-limb constant M
  have hthree_val : limbVal [0, 0, 0xC0000000] = M := by
    have h1 := limbValAt3 B 0 0 0xC0000000
    have h2 : limbValAt B [0, 0, 0xC0000000] = limbVal [0, 0, 0xC0000000] := by
      dsimp [B]
      exact limbValAt_limbBase _
    rw [h2] at h1
    rw [h1]
    dsimp [M]
    omega
  -- bounds on b
  have hb_lt : b < B ^ 3 := by
    have h := limbVal_lt_pow [b0, b1, b2]
      (by intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
    have hval3 : limbVal [b0, b1, b2] = b := by
      have h1 := limbValAt3 B b0 b1 b2
      have h2 : limbValAt B [b0, b1, b2] = limbVal [b0, b1, b2] := by
        dsimp [B]
        exact limbValAt_limbBase _
      rw [h2] at h1
      rw [h1]
    rwa [hval3] at h
  -- value of the complemented limbs
  have hsum := cNot_sum_add_eq b0 b1 b2
    (cNot_add_one_eq hb0) (cNot_add_one_eq hb1) (cNot_add_one_eq hb2)
  have hnot_val : limbVal [cNot b0, cNot b1, cNot b2] =
      B ^ 3 - 1 - b := by
    have hval3 : limbVal [cNot b0, cNot b1, cNot b2] =
        cNot b0 + limbBase * cNot b1 + limbBase ^ 2 * cNot b2 := by
      have h1 := limbValAt3 B (cNot b0) (cNot b1) (cNot b2)
      have h2 : limbValAt B [cNot b0, cNot b1, cNot b2] =
          limbVal [cNot b0, cNot b1, cNot b2] := by
        dsimp [B]
        exact limbValAt_limbBase _
      rw [h2] at h1
      rw [h1]
      dsimp [B]
      ac_rfl
    rw [hval3]
    dsimp [B, b] at hsum hb_lt ⊢
    have hb_ord : b0 + b1 * limbBase + b2 * limbBase ^ 2 =
        b0 + limbBase * b1 + limbBase ^ 2 * b2 := by ac_rfl
    rw [hb_ord, Nat.sub_sub]
    omega
  -- bounds on b and M
  have hb_lt : b < B ^ 3 := by
    have h := limbVal_lt_pow [b0, b1, b2]
      (by intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
    have hval3 : limbVal [b0, b1, b2] = b := by
      have h1 := limbValAt3 B b0 b1 b2
      have h2 : limbValAt B [b0, b1, b2] = limbVal [b0, b1, b2] := by
        dsimp [B]
        exact limbValAt_limbBase _
      rw [h2] at h1
      rw [h1]
    rwa [hval3] at h
  have hM_lt : M < B ^ 3 := by
    dsimp [M]
    have hpow : B ^ 3 = B * B ^ 2 := by
      rw [show (3:Nat) = 1 + 2 by decide, Nat.pow_add, Nat.pow_one]
    rw [hpow]
    have hc : 0xC0000000 < B := by dsimp [B, limbBase]; decide
    exact Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hBpos)
  have hbM' : b ≤ M := by dsimp [b, M, B] at hbM ⊢; exact hbM
  -- rewrite addScan value to the C loop
  have hscan' : limbVal [0, 0, 0xC0000000] +
      limbVal [cNot b0, cNot b1, cNot b2] + 1 =
      limbVal (fxpSubThreeQ94C b0 b1 b2) +
        (addScan [0, 0, 0xC0000000] [cNot b0, cNot b1, cNot b2] 1).2 * B ^ 3 := by
    rw [fxpSubThreeQ94C_eq_addScan]
    exact hscan
  rw [hthree_val, hnot_val] at hscan'
  have hEq : limbVal (fxpSubThreeQ94C b0 b1 b2) +
      (addScan [0, 0, 0xC0000000] [cNot b0, cNot b1, cNot b2] 1).2 * B ^ 3 =
      M + B ^ 3 - b := by
    omega
  -- mod B^3 comparison eliminates the unknown carry
  have hmodL : (limbVal (fxpSubThreeQ94C b0 b1 b2) +
      (addScan [0, 0, 0xC0000000] [cNot b0, cNot b1, cNot b2] 1).2 * B ^ 3) % B ^ 3 =
      limbVal (fxpSubThreeQ94C b0 b1 b2) % B ^ 3 := by
    rw [Nat.mul_comm ((addScan [0, 0, 0xC0000000] [cNot b0, cNot b1, cNot b2] 1).2) (B ^ 3)]
    rw [Nat.add_mul_mod_self_left]
  have hmodR : (M + B ^ 3 - b) % B ^ 3 = M - b := by
    have hrew : M + B ^ 3 - b = (M - b) + B ^ 3 := by omega
    have h1 : ((M - b) + B ^ 3) % B ^ 3 = (M - b) % B ^ 3 := by
      have h := Nat.add_mul_mod_self_left (M - b) (B ^ 3) 1
      simpa using h
    rw [hrew, h1]
    exact Nat.mod_eq_of_lt (by omega)
  have heqmod : limbVal (fxpSubThreeQ94C b0 b1 b2) % B ^ 3 = M - b := by
    rw [← hmodL, hEq, hmodR]
  have h_lt : limbVal (fxpSubThreeQ94C b0 b1 b2) < B ^ 3 := by
    have hdigits : ∀ x ∈ fxpSubThreeQ94C b0 b1 b2, x < B := by
      intro x hx
      dsimp [fxpSubThreeQ94C] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        (dsimp [B, cU32, u32Mod]; exact Nat.mod_lt _ (by decide : 0 < limbBase))
    have h := limbVal_lt_pow (fxpSubThreeQ94C b0 b1 b2) hdigits
    have hlen : (fxpSubThreeQ94C b0 b1 b2).length = 3 := rfl
    have hBeq : limbBase = B := rfl
    rw [hlen, hBeq] at h
    exact h
  rw [Nat.mod_eq_of_lt h_lt] at heqmod
  dsimp [B, M, b] at heqmod ⊢
  exact heqmod

theorem limbValAt5_split (B x0 x1 x2 x3 x4 : Nat) :
    limbValAt B [x0, x1, x2, x3, x4] =
      (x0 + B * x1) + B ^ 2 * (x2 + B * x3 + B ^ 2 * x4) := by
  dsimp [limbValAt]
  rw [Nat.pow_two]
  have h2 : B * B = B ^ 2 := by rw [Nat.pow_two]
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

def umul96_64_low3 (a0 a1 a2 b0 b1 : Nat) : Nat × Nat × Nat :=
  let r2 := row2Of a0 a1 a2 b0 b1 0
  (r2.q0, r2.q1, r2.q2)

theorem umul96_64_low3_value {a0 a1 a2 b0 b1 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase)
    (ha_lt : a0 + a1 * limbBase + a2 * limbBase ^ 2 < limbBase ^ 3)
    (hb_lt : b0 + b1 * limbBase < limbBase ^ 2) :
    let p := umul96_64_low3 a0 a1 a2 b0 b1
    p.1 + p.2.1 * limbBase + p.2.2 * limbBase ^ 2 =
      ((a0 + a1 * limbBase + a2 * limbBase ^ 2) *
        (b0 + b1 * limbBase)) / limbBase ^ 2 := by
  let B := limbBase
  let r0 := row0Of a0 b0 b1 0
  let r1 := row1Of a0 a1 b0 b1 0
  let r2 := row2Of a0 a1 a2 b0 b1 0
  let p := umul96_64_low3 a0 a1 a2 b0 b1
  let A := p.1 + p.2.1 * B + p.2.2 * B ^ 2
  let low := r0.q0 + B * r1.q0
  have hBpos : 0 < B := by dsimp [B, limbBase]; decide
  have hB2pos : 0 < B ^ 2 := Nat.pow_pos hBpos
  have hbounds := mul96Model_bounds a0 a1 a2 b0 b1 0
    ha0 ha1 ha2 hb0 hb1 (by decide)
  have hr0q0 : r0.q0 < B := by dsimp [r0, B]; exact hbounds.1
  have hr1q0 : r1.q0 < B := by dsimp [r1, B]; exact hbounds.2.1
  have hr2q0 : r2.q0 < B := by dsimp [r2, B]; exact hbounds.2.2.1
  have hr2q1 : r2.q1 < B := by dsimp [r2, B]; exact hbounds.2.2.2.1
  have hr2q2 : r2.q2 < B := by dsimp [r2, B]; exact hbounds.2.2.2.2.1
  have hlow_lt : low < B ^ 2 := by
    dsimp [low]
    have hB2 : B ^ 2 = B * B := by rw [Nat.pow_two]
    have hx0 : r0.q0 ≤ B - 1 := by omega
    have hx1 : r1.q0 ≤ B - 1 := by omega
    have hmul : B * r1.q0 ≤ B * (B - 1) := Nat.mul_le_mul_left B hx1
    have hsub : B * (B - 1) + (B - 1) + 1 = B * B := by
      have hB1 : B - 1 + 1 = B := Nat.sub_add_cancel (by omega)
      calc
        B * (B - 1) + (B - 1) + 1 = B * (B - 1) + ((B - 1) + 1) := by omega
        _ = B * (B - 1) + B := by rw [hB1]
        _ = B * (B - 1) + B * 1 := by rw [Nat.mul_one]
        _ = B * ((B - 1) + 1) := by rw [Nat.mul_add]
        _ = B * B := by rw [hB1]
    rw [hB2]
    omega
  have hval := umul96_64_limbs_value (a0 := a0) (a1 := a1) (a2 := a2)
    (b0 := b0) (b1 := b1) ha0 ha1 ha2 hb0 hb1 ha_lt hb_lt
  have hsplit : limbVal (umul96_64_limbs a0 a1 a2 b0 b1) =
      low + B ^ 2 * A := by
    have hlist : umul96_64_limbs a0 a1 a2 b0 b1 =
        [r0.q0, r1.q0, r2.q0, r2.q1, r2.q2] := rfl
    have h1 : limbVal (umul96_64_limbs a0 a1 a2 b0 b1) =
        limbValAt B (umul96_64_limbs a0 a1 a2 b0 b1) := by
      dsimp [B]
      exact (limbValAt_limbBase _).symm
    rw [h1, hlist]
    have h5 := limbValAt5_split B r0.q0 r1.q0 r2.q0 r2.q1 r2.q2
    rw [h5]
    dsimp [low, A, p, umul96_64_low3, r2]
    rw [Nat.pow_two]
    ac_rfl
  have hprod : (a0 + a1 * limbBase + a2 * limbBase ^ 2) *
      (b0 + b1 * limbBase) = low + B ^ 2 * A := by
    rw [← hval, hsplit]
  have hdiv : ((a0 + a1 * limbBase + a2 * limbBase ^ 2) *
      (b0 + b1 * limbBase)) / B ^ 2 = A := by
    rw [hprod, Nat.add_mul_div_left low A hB2pos]
    rw [Nat.div_eq_of_lt hlow_lt, Nat.zero_add]
  dsimp [p, A, B] at hdiv ⊢
  exact hdiv.symm

def umul96_64_parts (a0 a1 a2 b0 b1 : Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  let r0 := row0Of a0 b0 b1 0
  let r1 := row1Of a0 a1 b0 b1 0
  let r2 := row2Of a0 a1 a2 b0 b1 0
  (r0.q0, r1.q0, r2.q0, r2.q1, r2.q2)

theorem umul96_64_parts_bounds {a0 a1 a2 b0 b1 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase) :
    let p := umul96_64_parts a0 a1 a2 b0 b1
    p.1 < limbBase ∧ p.2.1 < limbBase ∧ p.2.2.1 < limbBase ∧
      p.2.2.2.1 < limbBase ∧ p.2.2.2.2 < limbBase := by
  have h := mul96Model_bounds a0 a1 a2 b0 b1 0
    ha0 ha1 ha2 hb0 hb1 (by decide)
  dsimp [umul96_64_parts]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem umul96_64_parts_value {a0 a1 a2 b0 b1 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase)
    (ha_lt : a0 + a1 * limbBase + a2 * limbBase ^ 2 < limbBase ^ 3)
    (hb_lt : b0 + b1 * limbBase < limbBase ^ 2) :
    let p := umul96_64_parts a0 a1 a2 b0 b1
    p.1 + p.2.1 * limbBase + p.2.2.1 * limbBase ^ 2 +
        p.2.2.2.1 * limbBase ^ 3 + p.2.2.2.2 * limbBase ^ 4 =
      (a0 + a1 * limbBase + a2 * limbBase ^ 2) *
        (b0 + b1 * limbBase) := by
  let B := limbBase
  let p := umul96_64_parts a0 a1 a2 b0 b1
  change p.1 + p.2.1 * B + p.2.2.1 * B ^ 2 +
      p.2.2.2.1 * B ^ 3 + p.2.2.2.2 * B ^ 4 =
    (a0 + a1 * B + a2 * B ^ 2) * (b0 + b1 * B)
  have hval := umul96_64_limbs_value (a0 := a0) (a1 := a1) (a2 := a2)
    (b0 := b0) (b1 := b1) ha0 ha1 ha2 hb0 hb1 ha_lt hb_lt
  have hlist : umul96_64_limbs a0 a1 a2 b0 b1 =
      [p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2] := rfl
  have hsplit : limbVal (umul96_64_limbs a0 a1 a2 b0 b1) =
      (p.1 + B * p.2.1) + B ^ 2 * (p.2.2.1 + B * p.2.2.2.1 + B ^ 2 * p.2.2.2.2) := by
    have h1 : limbVal (umul96_64_limbs a0 a1 a2 b0 b1) =
        limbValAt B (umul96_64_limbs a0 a1 a2 b0 b1) := by
      dsimp [B]
      exact (limbValAt_limbBase _).symm
    rw [h1, hlist]
    exact limbValAt5_split B p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hprod : (a0 + a1 * B + a2 * B ^ 2) * (b0 + b1 * B) =
      (p.1 + B * p.2.1) + B ^ 2 * (p.2.2.1 + B * p.2.2.2.1 + B ^ 2 * p.2.2.2.2) := by
    rw [← hval, hsplit]
  -- show target expression equals the split expression
  have hpow2 : B ^ 2 = B * B := by rw [Nat.pow_two]
  have hpow3 : B ^ 3 = B ^ 2 * B := by
    rw [show (3:Nat) = 2 + 1 by decide, Nat.pow_add, Nat.pow_one]
  have hpow4 : B ^ 4 = B ^ 2 * B ^ 2 := by
    rw [show (4:Nat) = 2 + 2 by decide, Nat.pow_add]
  have hleft : p.1 + p.2.1 * B + p.2.2.1 * B ^ 2 +
      p.2.2.2.1 * B ^ 3 + p.2.2.2.2 * B ^ 4 =
      (p.1 + B * p.2.1) + B ^ 2 * (p.2.2.1 + B * p.2.2.2.1 + B ^ 2 * p.2.2.2.2) := by
    rw [hpow3, hpow4, hpow2]
    simp only [Nat.mul_add]
    ac_rfl
  rw [hleft]
  exact hprod.symm

def u160Shr96Umul96_64C_list (a0 a1 a2 b0 b1 n : Nat) : List Nat :=
  let p := umul96_64_parts a0 a1 a2 b0 b1
  u160Shr96C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 n

theorem u160Shr96Umul96_64C_list_val_62 {a0 a1 a2 b0 b1 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase)
    (ha_lt : a0 + a1 * limbBase + a2 * limbBase ^ 2 < limbBase ^ 3)
    (hb_lt : b0 + b1 * limbBase < limbBase ^ 2) :
    limbVal (u160Shr96Umul96_64C_list a0 a1 a2 b0 b1 62) =
      (((a0 + a1 * limbBase + a2 * limbBase ^ 2) *
        (b0 + b1 * limbBase)) / 2 ^ 62) % limbBase ^ 3 := by
  let p := umul96_64_parts a0 a1 a2 b0 b1
  have hb := umul96_64_parts_bounds ha0 ha1 ha2 hb0 hb1
  have hval := umul96_64_parts_value ha0 ha1 ha2 hb0 hb1 ha_lt hb_lt
  have h62 := u160Shr96C_value_62 (a0 := p.1) (a1 := p.2.1)
    (a2 := p.2.2.1) (a3 := p.2.2.2.1) (a4 := p.2.2.2.2)
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
  dsimp [u160Shr96Umul96_64C_list]
  change limbVal (u160Shr96C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 62) = _
  rw [h62]
  have hsum := hval
  dsimp [p] at hsum
  rw [hsum]

theorem u160Shr96Umul96_64C_list_val_63 {a0 a1 a2 b0 b1 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase)
    (ha_lt : a0 + a1 * limbBase + a2 * limbBase ^ 2 < limbBase ^ 3)
    (hb_lt : b0 + b1 * limbBase < limbBase ^ 2) :
    limbVal (u160Shr96Umul96_64C_list a0 a1 a2 b0 b1 63) =
      (((a0 + a1 * limbBase + a2 * limbBase ^ 2) *
        (b0 + b1 * limbBase)) / 2 ^ 63) % limbBase ^ 3 := by
  let p := umul96_64_parts a0 a1 a2 b0 b1
  have hb := umul96_64_parts_bounds ha0 ha1 ha2 hb0 hb1
  have hval := umul96_64_parts_value ha0 ha1 ha2 hb0 hb1 ha_lt hb_lt
  have h63 := u160Shr96C_value_63 (a0 := p.1) (a1 := p.2.1)
    (a2 := p.2.2.1) (a3 := p.2.2.2.1) (a4 := p.2.2.2.2)
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
  dsimp [u160Shr96Umul96_64C_list]
  change limbVal (u160Shr96C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 63) = _
  rw [h63]
  have hsum := hval
  dsimp [p] at hsum
  rw [hsum]

theorem u160Shr96C_bounds_62 {a0 a1 a2 a3 a4 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (ha3 : a3 < limbBase) (ha4 : a4 < limbBase) :
    ∀ x ∈ u160Shr96C a0 a1 a2 a3 a4 62, x < limbBase := by
  rw [u160Shr96C_eq_62]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact cOr_lt (cShr_lt ha1 30) (cShl_lt a2 2)
  · exact cOr_lt (cShr_lt ha2 30) (cShl_lt a3 2)
  · exact cOr_lt (cShr_lt ha3 30) (cShl_lt a4 2)

theorem u160Shr96C_bounds_63 {a0 a1 a2 a3 a4 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (ha3 : a3 < limbBase) (ha4 : a4 < limbBase) :
    ∀ x ∈ u160Shr96C a0 a1 a2 a3 a4 63, x < limbBase := by
  rw [u160Shr96C_eq_63]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact cOr_lt (cShr_lt ha1 31) (cShl_lt a2 1)
  · exact cOr_lt (cShr_lt ha2 31) (cShl_lt a3 1)
  · exact cOr_lt (cShr_lt ha3 31) (cShl_lt a4 1)

theorem umul96_64_low3_bounds {a0 a1 a2 b0 b1 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase) :
    let p := umul96_64_low3 a0 a1 a2 b0 b1
    p.1 < limbBase ∧ p.2.1 < limbBase ∧ p.2.2 < limbBase := by
  have h := row2Of_bounds a0 a1 a2 b0 b1 0
    ha0 ha1 ha2 hb0 hb1 (by decide)
  dsimp [umul96_64_low3]
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem u160Shr96Umul96_64C_list_bounds_62 {a0 a1 a2 b0 b1 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase) :
    ∀ x ∈ u160Shr96Umul96_64C_list a0 a1 a2 b0 b1 62, x < limbBase := by
  have hp := umul96_64_parts_bounds ha0 ha1 ha2 hb0 hb1
  dsimp [u160Shr96Umul96_64C_list]
  exact u160Shr96C_bounds_62 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2

theorem u160Shr96Umul96_64C_list_bounds_63 {a0 a1 a2 b0 b1 : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hb0 : b0 < limbBase) (hb1 : b1 < limbBase) :
    ∀ x ∈ u160Shr96Umul96_64C_list a0 a1 a2 b0 b1 63, x < limbBase := by
  have hp := umul96_64_parts_bounds ha0 ha1 ha2 hb0 hb1
  dsimp [u160Shr96Umul96_64C_list]
  exact u160Shr96C_bounds_63 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2

theorem fxpSubThreeQ94C_bounds (b0 b1 b2 : Nat) :
    ∀ x ∈ fxpSubThreeQ94C b0 b1 b2, x < limbBase := by
  intro x hx
  dsimp [fxpSubThreeQ94C] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    (dsimp [cU32, u32Mod]; exact Nat.mod_lt _ (by decide : 0 < limbBase))

theorem threeQ94_eq : 0xC0000000 * limbBase ^ 2 = 3 * 2 ^ 94 := by
  decide

def tripleOfList : List Nat → Nat × Nat × Nat
  | [a, b, c] => (a, b, c)
  | _ => (0, 0, 0)

theorem tripleOfList_bounds {l : List Nat}
    (h : ∀ x ∈ l, x < limbBase) :
    (tripleOfList l).1 < limbBase ∧
      (tripleOfList l).2.1 < limbBase ∧
      (tripleOfList l).2.2 < limbBase := by
  dsimp [tripleOfList]
  split
  · rename_i a b c
    exact ⟨h a (by simp), h b (by simp), h c (by simp)⟩
  · exact ⟨by decide, by decide, by decide⟩

theorem tripleOfList_val_eq_limbVal {l : List Nat} {x y z : Nat}
    (h : l = [x, y, z]) :
    let t := tripleOfList l
    t.1 + t.2.1 * limbBase + t.2.2 * limbBase ^ 2 = limbVal l := by
  rw [h]
  dsimp [tripleOfList, limbVal]
  rw [Nat.pow_two]
  rw [Nat.mul_add]
  ac_rfl

theorem u160Shr96Umul96_64C_list_eq_62 (a0 a1 a2 b0 b1 : Nat) :
    let p := umul96_64_parts a0 a1 a2 b0 b1
    u160Shr96Umul96_64C_list a0 a1 a2 b0 b1 62 =
      [cOr (cShr p.2.1 30) (cShl p.2.2.1 2),
        cOr (cShr p.2.2.1 30) (cShl p.2.2.2.1 2),
        cOr (cShr p.2.2.2.1 30) (cShl p.2.2.2.2 2)] := by
  dsimp [u160Shr96Umul96_64C_list]
  rw [u160Shr96C_eq_62]

theorem u160Shr96Umul96_64C_list_eq_63 (a0 a1 a2 b0 b1 : Nat) :
    let p := umul96_64_parts a0 a1 a2 b0 b1
    u160Shr96Umul96_64C_list a0 a1 a2 b0 b1 63 =
      [cOr (cShr p.2.1 31) (cShl p.2.2.1 1),
        cOr (cShr p.2.2.1 31) (cShl p.2.2.2.1 1),
        cOr (cShr p.2.2.2.1 31) (cShl p.2.2.2.2 1)] := by
  dsimp [u160Shr96Umul96_64C_list]
  rw [u160Shr96C_eq_63]

theorem rsqrtFinal96_eq_nat_of_le {m y : Nat}
    (hb_le : ((m * y / 2 ^ 64) * y / 2 ^ 62) ≤ 3 * 2 ^ 94) :
    rsqrtFinal96 (m : Int) (y : Int) =
      (((3 * 2 ^ 94 - ((m * y / 2 ^ 64) * y / 2 ^ 62)) * y) /
        2 ^ 63 : Nat) := by
  let aNat := m * y / 2 ^ 64
  let bNat := aNat * y / 2 ^ 62
  let eNat := 3 * 2 ^ 94 - bNat
  have hpow64 : pow2 64 = ((2 ^ 64 : Nat) : Int) := (pow2_natCast 64).symm
  have hpow62 : pow2 62 = ((2 ^ 62 : Nat) : Int) := (pow2_natCast 62).symm
  have hpow63 : pow2 63 = ((2 ^ 63 : Nat) : Int) := (pow2_natCast 63).symm
  have hpow94 : pow2 94 = ((2 ^ 94 : Nat) : Int) := (pow2_natCast 94).symm
  dsimp [rsqrtFinal96]
  rw [hpow64, hpow62, hpow63, hpow94]
  have ha : Int.fdiv ((m : Int) * (y : Int)) ((2 ^ 64 : Nat) : Int) =
      (aNat : Int) := by
    rw [show (m : Int) * (y : Int) = ((m * y : Nat) : Int) by simp, fdiv_nat]
  rw [ha]
  have hb : Int.fdiv ((aNat : Int) * (y : Int)) ((2 ^ 62 : Nat) : Int) =
      (bNat : Int) := by
    rw [show (aNat : Int) * (y : Int) = ((aNat * y : Nat) : Int) by simp, fdiv_nat]
  rw [hb]
  have he : (3 : Int) * ((2 ^ 94 : Nat) : Int) - (bNat : Int) = (eNat : Int) := by
    dsimp [eNat]
    change ((3 * 2 ^ 94 : Nat) : Int) - (bNat : Int) =
      ((3 * 2 ^ 94 - bNat : Nat) : Int)
    rw [← Int.ofNat_sub hb_le]
  rw [he]
  have hr : Int.fdiv ((eNat : Int) * (y : Int)) ((2 ^ 63 : Nat) : Int) =
      ((eNat * y / 2 ^ 63 : Nat) : Int) := by
    rw [show (eNat : Int) * (y : Int) = ((eNat * y : Nat) : Int) by simp, fdiv_nat]
  rw [hr]
  rfl

def fxpRsqrtStepFull96C (m0 m1 m2 y : Nat) : List Nat :=
  let y0 := y % limbBase
  let y1 := y / limbBase
  let a := umul96_64_low3 m0 m1 m2 y0 y1
  let b := tripleOfList (u160Shr96Umul96_64C_list a.1 a.2.1 a.2.2 y0 y1 62)
  let e := tripleOfList (fxpSubThreeQ94C b.1 b.2.1 b.2.2)
  u160Shr96Umul96_64C_list e.1 e.2.1 e.2.2 y0 y1 63

theorem fxpRsqrtStepFull96C_value {m0 m1 m2 y : Nat}
    (hm0 : m0 < limbBase) (hm1 : m1 < limbBase) (hm2 : m2 < limbBase)
    (hm_lt : m0 + m1 * limbBase + m2 * limbBase ^ 2 < limbBase ^ 3)
    (hy_lt : y < limbBase ^ 2)
    (hb_lt : (((m0 + m1 * limbBase + m2 * limbBase ^ 2) * y / 2 ^ 64) * y /
      2 ^ 62) < limbBase ^ 3)
    (hb_leM : (((m0 + m1 * limbBase + m2 * limbBase ^ 2) * y / 2 ^ 64) * y /
      2 ^ 62) ≤ 0xC0000000 * limbBase ^ 2)
    (hr_lt : rsqrtFinal96 ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int)
      (y : Int) < (limbBase ^ 3 : Int))
    (hr_nonneg : 0 ≤ rsqrtFinal96 ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int)
      (y : Int)) :
    limbVal (fxpRsqrtStepFull96C m0 m1 m2 y) =
      Int.toNat (rsqrtFinal96 ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int)
        (y : Int)) := by
  let B := limbBase
  let mVal := m0 + m1 * B + m2 * B ^ 2
  let y0 := y % B
  let y1 := y / B
  have hBpos : 0 < B := by dsimp [B, limbBase]; decide
  have hB2pos : 0 < B ^ 2 := Nat.pow_pos hBpos
  have hy0lt : y0 < B := by dsimp [y0]; exact Nat.mod_lt y hBpos
  have hy1lt : y1 < B := by
    dsimp [y1]
    rw [Nat.div_lt_iff_lt_mul hBpos]
    have hB2 : B * B = B ^ 2 := by rw [Nat.pow_two]
    rw [hB2]
    dsimp [B]
    exact hy_lt
  have hy_sum : y0 + y1 * B = y := by
    dsimp [y0, y1]
    have h := Nat.div_add_mod y B
    rw [Nat.mul_comm (y / B) B, Nat.add_comm]
    exact h
  have hm_lt' : mVal < B ^ 3 := by dsimp [mVal, B]; exact hm_lt
  have hy_lt' : y0 + y1 * B < B ^ 2 := by rw [hy_sum]; dsimp [B]; exact hy_lt
  have hB2pow : B ^ 2 = 2 ^ 64 := by
    rw [show B = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hB3pow : B ^ 3 = 2 ^ 96 := by
    rw [show B = 2 ^ 32 from rfl, ← Nat.pow_mul]
  -- first multiply
  let a := umul96_64_low3 m0 m1 m2 y0 y1
  have ha_b := umul96_64_low3_bounds hm0 hm1 hm2 hy0lt hy1lt
  have ha_val : a.1 + a.2.1 * B + a.2.2 * B ^ 2 = (mVal * y) / 2 ^ 64 := by
    have h := umul96_64_low3_value (a0 := m0) (a1 := m1) (a2 := m2)
      (b0 := y0) (b1 := y1) hm0 hm1 hm2 hy0lt hy1lt hm_lt' hy_lt'
    dsimp [a] at h
    rw [h, hy_sum]
    have hmVal : mVal = m0 + m1 * B + m2 * B ^ 2 := rfl
    rw [hmVal, hB2pow]
  have ha_lt : a.1 + a.2.1 * B + a.2.2 * B ^ 2 < B ^ 3 := by
    rw [ha_val, ← hB2pow]
    rw [Nat.div_lt_iff_lt_mul hB2pos]
    have hyB : y < B ^ 2 := by dsimp [B]; exact hy_lt
    have hprod := Nat.mul_lt_mul_of_lt_of_lt hm_lt' hyB
    rwa [show B ^ 3 * B ^ 2 = B ^ 3 * B ^ 2 from rfl] at hprod
  -- second multiply: b = floor(a*y / 2^62)
  let b_list := u160Shr96Umul96_64C_list a.1 a.2.1 a.2.2 y0 y1 62
  let b := tripleOfList b_list
  have hb_list_bounds := u160Shr96Umul96_64C_list_bounds_62
    ha_b.1 ha_b.2.1 ha_b.2.2 hy0lt hy1lt
  have hb_bounds : b.1 < B ∧ b.2.1 < B ∧ b.2.2 < B := by
    dsimp [b]
    exact tripleOfList_bounds hb_list_bounds
  have hb_list_eq : b_list =
      [cOr (cShr (umul96_64_parts a.1 a.2.1 a.2.2 y0 y1).2.1 30)
          (cShl (umul96_64_parts a.1 a.2.1 a.2.2 y0 y1).2.2.1 2),
        cOr (cShr (umul96_64_parts a.1 a.2.1 a.2.2 y0 y1).2.2.1 30)
          (cShl (umul96_64_parts a.1 a.2.1 a.2.2 y0 y1).2.2.2.1 2),
        cOr (cShr (umul96_64_parts a.1 a.2.1 a.2.2 y0 y1).2.2.2.1 30)
          (cShl (umul96_64_parts a.1 a.2.1 a.2.2 y0 y1).2.2.2.2 2)] := by
    dsimp [b_list]
    rw [u160Shr96Umul96_64C_list_eq_62]
  have hb_list_val := u160Shr96Umul96_64C_list_val_62
    ha_b.1 ha_b.2.1 ha_b.2.2 hy0lt hy1lt ha_lt hy_lt'
  have hb_lt_a : ((a.1 + a.2.1 * B + a.2.2 * B ^ 2) * y / 2 ^ 62) < limbBase ^ 3 := by
    rw [ha_val]
    have hb_lt_B : (((mVal * y) / 2 ^ 64) * y / 2 ^ 62) < limbBase ^ 3 := by
      dsimp [mVal, B]
      exact hb_lt
    exact hb_lt_B
  have hb_val : b.1 + b.2.1 * B + b.2.2 * B ^ 2 =
      ((a.1 + a.2.1 * B + a.2.2 * B ^ 2) * y) / 2 ^ 62 := by
    have htriple : b.1 + b.2.1 * B + b.2.2 * B ^ 2 = limbVal b_list := by
      dsimp [b, B]
      exact tripleOfList_val_eq_limbVal hb_list_eq
    rw [htriple, hb_list_val, hy_sum]
    exact Nat.mod_eq_of_lt (by simpa [B] using hb_lt_a)
  -- e = 3*2^94 - b
  let e_list := fxpSubThreeQ94C b.1 b.2.1 b.2.2
  let e := tripleOfList e_list
  have he_list_bounds := fxpSubThreeQ94C_bounds b.1 b.2.1 b.2.2
  have he_bounds : e.1 < B ∧ e.2.1 < B ∧ e.2.2 < B := by
    dsimp [e]
    exact tripleOfList_bounds he_list_bounds
  have hb_leM_a : ((a.1 + a.2.1 * B + a.2.2 * B ^ 2) * y / 2 ^ 62) ≤
      0xC0000000 * B ^ 2 := by
    rw [ha_val]
    dsimp [mVal, B]
    exact hb_leM
  have hb_leM_val : b.1 + b.2.1 * B + b.2.2 * B ^ 2 ≤
      0xC0000000 * B ^ 2 := by
    rw [hb_val]
    exact hb_leM_a
  have he_list_val : limbVal e_list =
      0xC0000000 * B ^ 2 - (b.1 + b.2.1 * B + b.2.2 * B ^ 2) := by
    dsimp [e_list, B]
    exact fxpSubThreeQ94C_value hb_bounds.1 hb_bounds.2.1 hb_bounds.2.2 hb_leM_val
  have he_list_eq : e_list =
      let c0 := 1 + 0 + cNot b.1
      let c1 := c0 / limbBase + 0 + cNot b.2.1
      let c2 := c1 / limbBase + 0xC0000000 + cNot b.2.2
      [cU32 c0, cU32 c1, cU32 c2] := rfl
  have he_val : e.1 + e.2.1 * B + e.2.2 * B ^ 2 =
      3 * 2 ^ 94 - (b.1 + b.2.1 * B + b.2.2 * B ^ 2) := by
    have htriple : e.1 + e.2.1 * B + e.2.2 * B ^ 2 = limbVal e_list := by
      dsimp [e, B]
      exact tripleOfList_val_eq_limbVal he_list_eq
    rw [htriple, he_list_val]
    have hM : 0xC0000000 * B ^ 2 = 3 * 2 ^ 94 := by
      dsimp [B]
      exact threeQ94_eq
    rw [hM]
  have he_val_lt : e.1 + e.2.1 * B + e.2.2 * B ^ 2 < B ^ 3 := by
    rw [he_val, hB3pow]
    have hle : b.1 + b.2.1 * B + b.2.2 * B ^ 2 ≤ 3 * 2 ^ 94 := by
      rw [show 3 * 2 ^ 94 = 0xC0000000 * B ^ 2 by
        dsimp [B]; exact threeQ94_eq.symm]
      exact hb_leM_val
    have hpow : (3 : Nat) * 2 ^ 94 < 2 ^ 96 := by decide
    omega
  -- third multiply: r = floor(e*y / 2^63)
  let r_list := u160Shr96Umul96_64C_list e.1 e.2.1 e.2.2 y0 y1 63
  have hr_list_val := u160Shr96Umul96_64C_list_val_63
    he_bounds.1 he_bounds.2.1 he_bounds.2.2 hy0lt hy1lt he_val_lt hy_lt'
  -- relate to rsqrtFinal96
  have hb_le_nat : ((mVal * y / 2 ^ 64) * y / 2 ^ 62) ≤ 3 * 2 ^ 94 := by
    have hle := hb_leM_a
    have hM : 0xC0000000 * B ^ 2 = 3 * 2 ^ 94 := by
      dsimp [B]
      exact threeQ94_eq
    rw [hM] at hle
    rw [ha_val] at hle
    dsimp [mVal, B] at hle ⊢
    exact hle
  have hr_final_eq := rsqrtFinal96_eq_nat_of_le (m := m0 + m1 * limbBase + m2 * limbBase ^ 2) (y := y) hb_le_nat
  have hb_model_eq : ((m0 + m1 * limbBase + m2 * limbBase ^ 2) * y / 2 ^ 64) * y / 2 ^ 62 =
      b.1 + b.2.1 * B + b.2.2 * B ^ 2 := by
    rw [hb_val, ha_val]
  have he_model_eq : 3 * 2 ^ 94 - ((m0 + m1 * limbBase + m2 * limbBase ^ 2) * y / 2 ^ 64) * y / 2 ^ 62 =
      e.1 + e.2.1 * B + e.2.2 * B ^ 2 := by
    rw [hb_model_eq, he_val]
  have hr_final_nat : rsqrtFinal96 ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int)
      (y : Int) =
      (((e.1 + e.2.1 * B + e.2.2 * B ^ 2) * y) / 2 ^ 63 : Nat) := by
    rw [hr_final_eq, he_model_eq]
  have hr_model_lt : ((e.1 + e.2.1 * B + e.2.2 * B ^ 2) * y) / 2 ^ 63 < limbBase ^ 3 := by
    rw [hr_final_nat] at hr_lt
    have hcast : (limbBase ^ 3 : Int) = ((limbBase ^ 3 : Nat) : Int) := by simp
    rw [hcast] at hr_lt
    exact (Int.ofNat_lt).1 hr_lt
  have hr_model_nonneg : 0 ≤ (rsqrtFinal96 ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int)
      (y : Int)) := hr_nonneg
  have htoNat : Int.toNat (rsqrtFinal96 ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int)
      (y : Int)) = ((e.1 + e.2.1 * B + e.2.2 * B ^ 2) * y) / 2 ^ 63 := by
    rw [hr_final_nat]
    exact Int.toNat_natCast _
  dsimp [fxpRsqrtStepFull96C]
  change limbVal (u160Shr96Umul96_64C_list e.1 e.2.1 e.2.2 y0 y1 63) = _
  rw [hr_list_val]
  have hmod_lt : (((e.1 + e.2.1 * B + e.2.2 * B ^ 2) * y) / 2 ^ 63) < limbBase ^ 3 := by
    dsimp [B] at hr_model_lt
    exact hr_model_lt
  rw [Nat.mod_eq_of_lt (by simpa [B, hy_sum] using hmod_lt)]
  rw [hy_sum]
  have hm_cast : ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int) =
      (m0 : Int) + (m1 : Int) * (limbBase : Int) + (m2 : Int) * (limbBase : Int) ^ 2 := by
    simp [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  rw [← hm_cast]
  exact htoNat.symm

theorem div_mul_le_div_mul (A y D : Nat) (hD : 0 < D) :
    (A / D) * y ≤ (A * y) / D := by
  rw [Nat.le_div_iff_mul_le hD]
  have h := Nat.mul_le_mul_right y (Nat.div_mul_le_self A D)
  calc
    (A / D) * y * D = (A / D * D) * y := by ac_rfl
    _ ≤ A * y := h

theorem rsqrtFinal96_Q94_error_bound_of_pre {m y : Int}
    (hm0 : 0 ≤ m) (hm96 : m < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y < pow2 64)
    (hpre : RsqrtPreBound m y) :
    let r := rsqrtFinal96 m y
    (-(pow2 206 + pow2 199)) ≤ m * r * r - pow2 284 ∧
      m * r * r - pow2 284 ≤ pow2 206 + pow2 199 := by
  let r := rsqrtFinal96 m y
  have hscaled := rsqrtFinal96_scaled_error_bound hm0 hm96 hy0 hy64 hpre
  have hEq : (m * r * r - pow2 284) * pow2 378 =
      m * (r * pow2 189) * (r * pow2 189) - pow2 662 := by
    have h1 : pow2 189 * pow2 189 = pow2 378 := by rw [pow2_mul_pow2 189 189]
    have h2 : pow2 284 * pow2 378 = pow2 662 := by rw [pow2_mul_pow2 284 378]
    calc
      (m * r * r - pow2 284) * pow2 378 =
          m * r * r * pow2 378 - pow2 284 * pow2 378 := by rw [Int.sub_mul]
      _ = m * r * r * pow2 378 - pow2 662 := by rw [h2]
      _ = m * (r * pow2 189) * (r * pow2 189) - pow2 662 := by
            congr 1
            calc
              m * r * r * pow2 378 = m * r * r * (pow2 189 * pow2 189) := by rw [h1]
              _ = m * (r * pow2 189) * (r * pow2 189) := by ac_rfl
  have hpow : (pow2 206 + pow2 199) * pow2 378 =
      pow2 584 + pow2 577 := by
    rw [Int.add_mul, pow2_mul_pow2 206 378, pow2_mul_pow2 199 378]
  have hP6pos : 0 < pow2 378 := pow2_pos 378
  constructor
  · apply Int.le_of_mul_le_mul_right (a := pow2 378)
    · rw [hEq]
      have hneg : (-(pow2 206 + pow2 199)) * pow2 378 =
          -(pow2 584 + pow2 577) := by
        rw [Int.neg_mul, hpow]
      rw [hneg]
      exact hscaled.1
    · exact hP6pos
  · apply Int.le_of_mul_le_mul_right (a := pow2 378)
    · rw [hEq, hpow]
      exact hscaled.2
    · exact hP6pos

theorem rsqrtPreBound_nat_upper {m y : Nat}
    (hpre : RsqrtPreBound (m : Int) (y : Int)) :
    m * y * y < 2 ^ 221 := by
  have hcast : (m : Int) * (y : Int) * (y : Int) = ((m * y * y : Nat) : Int) := by simp
  have h220 : pow2 220 = ((2 ^ 220 : Nat) : Int) := (pow2_natCast 220).symm
  have h181 : pow2 181 = ((2 ^ 181 : Nat) : Int) := (pow2_natCast 181).symm
  have h160 : pow2 160 = ((2 ^ 160 : Nat) : Int) := (pow2_natCast 160).symm
  have hupper := hpre.2
  rw [hcast, h220, h181, h160] at hupper
  have hle_int : ((m * y * y : Nat) : Int) ≤
      ((2 ^ 220 + 2 ^ 181 + 2 ^ 160 : Nat) : Int) := by
    have hsum : ((2 ^ 220 + 2 ^ 181 + 2 ^ 160 : Nat) : Int) =
        ((2 ^ 220 : Nat) : Int) + ((2 ^ 181 : Nat) : Int) + ((2 ^ 160 : Nat) : Int) := by
      simp
    rw [hsum]
    omega
  have hle_nat : m * y * y ≤ 2 ^ 220 + 2 ^ 181 + 2 ^ 160 := Int.ofNat_le.1 hle_int
  have hlt : 2 ^ 220 + 2 ^ 181 + 2 ^ 160 < 2 ^ 221 := by decide
  omega

theorem rsqrtFinal96_b_lt_limbBase3 {m y : Nat}
    (hpre : RsqrtPreBound (m : Int) (y : Int)) :
    ((m * y / 2 ^ 64) * y / 2 ^ 62) < limbBase ^ 3 := by
  let A := m * y
  let q := A / 2 ^ 64
  have hlt := rsqrtPreBound_nat_upper hpre
  have hqy_le : q * y ≤ (A * y) / 2 ^ 64 :=
    div_mul_le_div_mul A y (2 ^ 64) (by decide)
  have hdiv : (A * y) / 2 ^ 64 < 2 ^ 157 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)]
    have hpow : 2 ^ 157 * 2 ^ 64 = 2 ^ 221 := by rw [← Nat.pow_add]
    rw [hpow]
    have hA : A * y = m * y * y := by dsimp [A]
    rw [hA]
    exact hlt
  have hqy : q * y < 2 ^ 157 := Nat.lt_of_le_of_lt hqy_le hdiv
  have hb : q * y / 2 ^ 62 < 2 ^ 95 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 62)]
    have hpow : 2 ^ 95 * 2 ^ 62 = 2 ^ 157 := by rw [← Nat.pow_add]
    rw [hpow]
    exact hqy
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hltB3 : 2 ^ 95 < 2 ^ 96 := by decide
  dsimp [q, A] at hb ⊢
  omega

theorem rsqrtFinal96_b_le_threeQ94 {m y : Nat}
    (hpre : RsqrtPreBound (m : Int) (y : Int)) :
    ((m * y / 2 ^ 64) * y / 2 ^ 62) ≤ 0xC0000000 * limbBase ^ 2 := by
  have hb := rsqrtFinal96_b_lt_limbBase3 hpre
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hle : ((m * y / 2 ^ 64) * y / 2 ^ 62) < 2 ^ 95 := by
    have hlt : ((m * y / 2 ^ 64) * y / 2 ^ 62) < 2 ^ 96 := by
      rwa [hB3] at hb
    -- strengthen using the previous proof's bound; derive directly
    let A := m * y
    let q := A / 2 ^ 64
    have hlt0 := rsqrtPreBound_nat_upper hpre
    have hqy_le : q * y ≤ (A * y) / 2 ^ 64 :=
      div_mul_le_div_mul A y (2 ^ 64) (by decide)
    have hdiv : (A * y) / 2 ^ 64 < 2 ^ 157 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)]
      have hpow : 2 ^ 157 * 2 ^ 64 = 2 ^ 221 := by rw [← Nat.pow_add]
      rw [hpow]
      have hA : A * y = m * y * y := by dsimp [A]
      rw [hA]
      exact hlt0
    have hqy : q * y < 2 ^ 157 := Nat.lt_of_le_of_lt hqy_le hdiv
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 62)]
    have hpow : 2 ^ 95 * 2 ^ 62 = 2 ^ 157 := by rw [← Nat.pow_add]
    rw [hpow]
    exact hqy
  have hM : 0xC0000000 * limbBase ^ 2 = 3 * 2 ^ 94 := threeQ94_eq
  have hltM : 2 ^ 95 < 3 * 2 ^ 94 := by decide
  omega

theorem fxpRsqrtStepFull96C_value_of_pre {m0 m1 m2 y : Nat}
    (hm0 : m0 < limbBase) (hm1 : m1 < limbBase) (hm2 : m2 < limbBase)
    (hm_lt : m0 + m1 * limbBase + m2 * limbBase ^ 2 < limbBase ^ 3)
    (hm94 : pow2 94 ≤ ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int))
    (hy_lt : y < limbBase ^ 2)
    (hpre : RsqrtPreBound ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int)
      (y : Int)) :
    limbVal (fxpRsqrtStepFull96C m0 m1 m2 y) =
      Int.toNat (rsqrtFinal96 ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int)
        (y : Int)) := by
  let mVal := m0 + m1 * limbBase + m2 * limbBase ^ 2
  have hm0_int : 0 ≤ (mVal : Int) := by
    have hp : (0 : Int) < pow2 94 := pow2_pos 94
    omega
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hm96 : (mVal : Int) < pow2 96 := by
    have hcast : pow2 96 = ((2 ^ 96 : Nat) : Int) := (pow2_natCast 96).symm
    rw [hcast]
    exact Int.ofNat_lt.2 (by dsimp [mVal]; omega)
  have hy0 : 0 ≤ (y : Int) := Int.natCast_nonneg y
  have hB2 : limbBase ^ 2 = 2 ^ 64 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hy64 : (y : Int) < pow2 64 := by
    have hcast : pow2 64 = ((2 ^ 64 : Nat) : Int) := (pow2_natCast 64).symm
    rw [hcast]
    exact Int.ofNat_lt.2 (by dsimp [mVal]; omega)
  have hb_lt := rsqrtFinal96_b_lt_limbBase3 hpre
  have hb_leM := rsqrtFinal96_b_le_threeQ94 hpre
  have hres := rsqrtFinal96_Q94_error_bound_of_pre hm0_int hm96 hy0 hy64 hpre
  have hr_lt_pow : rsqrtFinal96 (mVal : Int) (y : Int) < pow2 96 := by
    apply rsqrtFinal96_lt_pow2_96 (m := mVal) (r := rsqrtFinal96 (mVal : Int) (y : Int))
    · exact hm94
    · exact hres
  have hr_lt : rsqrtFinal96 (mVal : Int) (y : Int) < (limbBase ^ 3 : Int) := by
    have hcast : pow2 96 = ((2 ^ 96 : Nat) : Int) := (pow2_natCast 96).symm
    have hB3int : ((limbBase : Int) ^ 3) = ((2 ^ 96 : Nat) : Int) := by
      rw [← Int.natCast_pow limbBase 3, hB3]
    rw [hcast] at hr_lt_pow
    rw [hB3int]
    exact hr_lt_pow
  have hr_nonneg : 0 ≤ rsqrtFinal96 (mVal : Int) (y : Int) :=
    rsqrtFinal96_nonneg_of_pre hm0_int hy0 hpre
  dsimp [mVal] at hb_lt hb_leM hr_lt hr_nonneg ⊢
  exact fxpRsqrtStepFull96C_value hm0 hm1 hm2 hm_lt hy_lt hb_lt hb_leM hr_lt hr_nonneg

def fxpRsqrtFastC (m0 m1 m2 : Nat) : List Nat :=
  let m64 := m2 * limbBase + m1
  let y := (rsqrtAfter64 (m64 : Int)).toNat
  fxpRsqrtStepFull96C m0 m1 m2 y

theorem fxpRsqrtFastC_value {m0 m1 m2 : Nat}
    (hm0 : m0 < limbBase) (hm1 : m1 < limbBase) (hm2 : m2 < limbBase)
    (hm94 : pow2 94 ≤ ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int))
    (hm96 : ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int) < pow2 96) :
    limbVal (fxpRsqrtFastC m0 m1 m2) =
      Int.toNat (rsqrtFinal96 ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int)
        (rsqrtAfter64 (Int.fdiv ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int)
          (pow2 32)))) := by
  let mVal := m0 + m1 * limbBase + m2 * limbBase ^ 2
  let m64 := m2 * limbBase + m1
  let yInt := rsqrtAfter64 (m64 : Int)
  let yNat := yInt.toNat
  have hBpos : 0 < limbBase := by decide
  have hB2 : limbBase ^ 2 = 2 ^ 64 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hm64_eq : mVal / 2 ^ 32 = m64 := by
    have hB : limbBase = 2 ^ 32 := rfl
    dsimp [mVal, m64]
    have hsplit : m0 + m1 * limbBase + m2 * limbBase ^ 2 =
        m0 + limbBase * (m2 * limbBase + m1) := by
      rw [Nat.pow_two, Nat.mul_add]
      have h1 : m1 * limbBase = limbBase * m1 := by ac_rfl
      have h2 : m2 * (limbBase * limbBase) = limbBase * (m2 * limbBase) := by ac_rfl
      rw [h1, h2]
      ac_rfl
    rw [hsplit, hB]
    rw [Nat.add_mul_div_left m0 (m2 * 2 ^ 32 + m1) (by decide : 0 < 2 ^ 32)]
    have hdiv0 : m0 / 2 ^ 32 = 0 := Nat.div_eq_of_lt hm0
    rw [hdiv0, Nat.zero_add]
  have hfdiv : Int.fdiv (mVal : Int) (pow2 32) = (m64 : Int) := by
    have hpow32 : pow2 32 = ((2 ^ 32 : Nat) : Int) := (pow2_natCast 32).symm
    rw [hpow32]
    have hnat : Int.fdiv (mVal : Int) ((2 ^ 32 : Nat) : Int) =
        ((mVal / 2 ^ 32 : Nat) : Int) := fdiv_nat mVal (2 ^ 32)
    rw [hnat, hm64_eq]
  have hy0 : 0 ≤ yInt := (rsqrtAfter64_bounds (m64 : Int)).1
  have hy64 : yInt < pow2 64 := (rsqrtAfter64_bounds (m64 : Int)).2
  have hyNat_cast : (yNat : Int) = yInt := Int.toNat_of_nonneg hy0
  have hy_lt : yNat < limbBase ^ 2 := by
    have hcast : pow2 64 = ((2 ^ 64 : Nat) : Int) := (pow2_natCast 64).symm
    rw [hcast] at hy64
    rw [← hyNat_cast] at hy64
    have hnat := Int.ofNat_lt.1 hy64
    rwa [hB2]
  have hm_lt : mVal < limbBase ^ 3 := by
    have hcast : pow2 96 = ((2 ^ 96 : Nat) : Int) := (pow2_natCast 96).symm
    rw [hcast] at hm96
    have hnat := Int.ofNat_lt.1 hm96
    rwa [hB3]
  have hpre : RsqrtPreBound (mVal : Int) (yNat : Int) := by
    rw [hyNat_cast]
    dsimp [yInt, m64]
    have h := rsqrtPreBound_of_normalized (m := mVal) hm94 hm96
    rw [hfdiv] at h
    exact h
  dsimp [fxpRsqrtFastC]
  change limbVal (fxpRsqrtStepFull96C m0 m1 m2 yNat) = _
  have hval := fxpRsqrtStepFull96C_value_of_pre hm0 hm1 hm2 hm_lt hm94 hy_lt hpre
  dsimp [mVal] at hval ⊢
  rw [hval]
  congr 1
  rw [hyNat_cast]
  dsimp [yInt]
  have hfdiv_exp : Int.fdiv
      ((m0 : Int) + (m1 : Int) * (limbBase : Int) + (m2 : Int) * (limbBase : Int) ^ 2)
      (pow2 32) = (m64 : Int) := by
    have hmcast : ((mVal : Nat) : Int) =
        (m0 : Int) + (m1 : Int) * (limbBase : Int) + (m2 : Int) * (limbBase : Int) ^ 2 := by
      dsimp [mVal]
    rw [← hmcast]
    exact hfdiv
  rw [hfdiv_exp]

theorem list_eq_splitLow96_of_value {l : List Nat} {X : Nat}
    (hlen : l.length = 3) (hdig : ∀ x ∈ l, x < limbBase)
    (hval : limbVal l = X) (hXlt : X < limbBase ^ 3) :
    l = splitLow96 X := by
  let B := limbBase
  have hBpos : 0 < B := by dsimp [B, limbBase]; decide
  have hB2pos : 0 < B ^ 2 := Nat.pow_pos hBpos
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · cases tl with
    | cons d rest => simp at hlen
    | nil =>
      have ha : a < B := by dsimp [B]; exact hdig a (by simp)
      have hb : b < B := by dsimp [B]; exact hdig b (by simp)
      have hc : c < B := by dsimp [B]; exact hdig c (by simp)
      have hX : X = a + B * (b + B * c) := by
        rw [← hval]
        dsimp [limbVal]
      have hB2 : B ^ 2 = B * B := by rw [Nat.pow_two]
      have hX2 : X = (a + B * b) + B ^ 2 * c := by
        rw [hX, hB2]
        simp only [Nat.mul_add, Nat.add_mul]
        ac_rfl
      have hab_lt : a + B * b < B ^ 2 := by
        rw [hB2]
        have hx : a ≤ B - 1 := by omega
        have hy : b ≤ B - 1 := by omega
        have hmul : B * b ≤ B * (B - 1) := Nat.mul_le_mul_left B hy
        have hconst : B * (B - 1) + (B - 1) + 1 = B * B := by
          have hB1 : B - 1 + 1 = B := Nat.sub_add_cancel (by omega)
          calc
            B * (B - 1) + (B - 1) + 1 = B * (B - 1) + ((B - 1) + 1) := by omega
            _ = B * (B - 1) + B := by rw [hB1]
            _ = B * (B - 1) + B * 1 := by rw [Nat.mul_one]
            _ = B * ((B - 1) + 1) := by rw [Nat.mul_add]
            _ = B * B := by rw [hB1]
        omega
      dsimp [splitLow96, B]
      have h0 : X % limbBase = a := by
        rw [hX]
        have h1 : (a + limbBase * (b + limbBase * c)) % limbBase = a % limbBase :=
          Nat.add_mul_mod_self_left a limbBase (b + limbBase * c)
        rw [h1, Nat.mod_eq_of_lt (by simpa [B] using ha)]
      have h1 : (X / limbBase) % limbBase = b := by
        rw [hX]
        rw [Nat.add_mul_div_left a (b + limbBase * c) (by simpa [B] using hBpos)]
        have hdiv0 : a / limbBase = 0 := Nat.div_eq_of_lt (by simpa [B] using ha)
        rw [hdiv0, Nat.zero_add]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by simpa [B] using hb)]
      have h2 : (X / limbBase ^ 2) % limbBase = c := by
        have hB2limb : B ^ 2 = limbBase ^ 2 := rfl
        rw [hX2, hB2limb]
        rw [Nat.add_mul_div_left (a + B * b) c hB2pos]
        have hdiv0 : (a + B * b) / limbBase ^ 2 = 0 := by
          apply Nat.div_eq_of_lt
          simpa [B] using hab_lt
        rw [hdiv0, Nat.zero_add, Nat.mod_eq_of_lt (by simpa [B] using hc)]
      rw [h0, h1, h2]

theorem fxpRsqrtStepFull96C_bounds {m0 m1 m2 y : Nat}
    (hm0 : m0 < limbBase) (hm1 : m1 < limbBase) (hm2 : m2 < limbBase)
    (hy_lt : y < limbBase ^ 2) :
    ∀ x ∈ fxpRsqrtStepFull96C m0 m1 m2 y, x < limbBase := by
  let B := limbBase
  let y0 := y % B
  let y1 := y / B
  have hBpos : 0 < B := by dsimp [B, limbBase]; decide
  have hy0lt : y0 < B := by dsimp [y0]; exact Nat.mod_lt y hBpos
  have hy1lt : y1 < B := by
    dsimp [y1]
    rw [Nat.div_lt_iff_lt_mul hBpos]
    have hB2 : B * B = B ^ 2 := by rw [Nat.pow_two]
    rw [hB2]
    dsimp [B]
    exact hy_lt
  let a := umul96_64_low3 m0 m1 m2 y0 y1
  have ha_b := umul96_64_low3_bounds hm0 hm1 hm2 hy0lt hy1lt
  let b := tripleOfList (u160Shr96Umul96_64C_list a.1 a.2.1 a.2.2 y0 y1 62)
  have hb_bounds : b.1 < B ∧ b.2.1 < B ∧ b.2.2 < B := by
    dsimp [b]
    exact tripleOfList_bounds (u160Shr96Umul96_64C_list_bounds_62
      ha_b.1 ha_b.2.1 ha_b.2.2 hy0lt hy1lt)
  let e := tripleOfList (fxpSubThreeQ94C b.1 b.2.1 b.2.2)
  have he_bounds : e.1 < B ∧ e.2.1 < B ∧ e.2.2 < B := by
    dsimp [e]
    exact tripleOfList_bounds (fxpSubThreeQ94C_bounds b.1 b.2.1 b.2.2)
  have hres := u160Shr96Umul96_64C_list_bounds_63
    he_bounds.1 he_bounds.2.1 he_bounds.2.2 hy0lt hy1lt
  dsimp [fxpRsqrtStepFull96C]
  change ∀ x ∈ u160Shr96Umul96_64C_list e.1 e.2.1 e.2.2 y0 y1 63, x < limbBase
  exact hres

theorem rsqrtFinal96_lt_limbBase3_of_pre {m y : Nat}
    (hm0 : 0 ≤ (m : Int)) (hm94 : pow2 94 ≤ (m : Int))
    (hm96 : (m : Int) < pow2 96)
    (hy64 : (y : Int) < pow2 64)
    (hpre : RsqrtPreBound (m : Int) (y : Int)) :
    rsqrtFinal96 (m : Int) (y : Int) < ((limbBase ^ 3 : Nat) : Int) := by
  have hy0 : 0 ≤ (y : Int) := Int.natCast_nonneg y
  have hres := rsqrtFinal96_Q94_error_bound_of_pre hm0 hm96 hy0 hy64 hpre
  have hr_lt_pow : rsqrtFinal96 (m : Int) (y : Int) < pow2 96 :=
    rsqrtFinal96_lt_pow2_96 (m := m) (r := rsqrtFinal96 (m : Int) (y : Int)) hm94 hres
  have hcast : pow2 96 = ((2 ^ 96 : Nat) : Int) := (pow2_natCast 96).symm
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  rw [hcast] at hr_lt_pow
  rw [hB3]
  exact hr_lt_pow

theorem fxpRsqrtStepFull96C_eq_splitLow96_of_pre {m0 m1 m2 y : Nat}
    (hm0 : m0 < limbBase) (hm1 : m1 < limbBase) (hm2 : m2 < limbBase)
    (hm_lt : m0 + m1 * limbBase + m2 * limbBase ^ 2 < limbBase ^ 3)
    (hm94 : pow2 94 ≤ ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int))
    (hy_lt : y < limbBase ^ 2)
    (hpre : RsqrtPreBound ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int)
      (y : Int)) :
    fxpRsqrtStepFull96C m0 m1 m2 y =
      splitLow96 (Int.toNat (rsqrtFinal96
        ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int) (y : Int))) := by
  let mVal := m0 + m1 * limbBase + m2 * limbBase ^ 2
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hB2 : limbBase ^ 2 = 2 ^ 64 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hm0_int : 0 ≤ (mVal : Int) := by
    have hp : (0 : Int) < pow2 94 := pow2_pos 94
    omega
  have hm96 : (mVal : Int) < pow2 96 := by
    have hcast : pow2 96 = ((2 ^ 96 : Nat) : Int) := (pow2_natCast 96).symm
    rw [hcast]
    exact Int.ofNat_lt.2 (by dsimp [mVal]; omega)
  have hy64 : (y : Int) < pow2 64 := by
    have hcast : pow2 64 = ((2 ^ 64 : Nat) : Int) := (pow2_natCast 64).symm
    rw [hcast]
    exact Int.ofNat_lt.2 (by dsimp [mVal]; omega)
  have hr_lt := rsqrtFinal96_lt_limbBase3_of_pre hm0_int hm94 hm96 hy64 hpre
  have hr_nonneg : 0 ≤ rsqrtFinal96 (mVal : Int) (y : Int) :=
    rsqrtFinal96_nonneg_of_pre hm0_int (Int.natCast_nonneg y) hpre
  have htoNat : Int.toNat (rsqrtFinal96 (mVal : Int) (y : Int)) < limbBase ^ 3 := by
    have hcast : ((Int.toNat (rsqrtFinal96 (mVal : Int) (y : Int)) : Nat) : Int) =
        rsqrtFinal96 (mVal : Int) (y : Int) := Int.toNat_of_nonneg hr_nonneg
    have hlt := hr_lt
    rw [← hcast] at hlt
    have hltNat := Int.ofNat_lt.1 hlt
    have hB3cast : ((limbBase ^ 3 : Nat) : Int) = ((limbBase ^ 3 : Nat) : Int) := rfl
    exact hltNat
  have hlen : (fxpRsqrtStepFull96C m0 m1 m2 y).length = 3 := rfl
  have hdig := fxpRsqrtStepFull96C_bounds hm0 hm1 hm2 hy_lt
  have hval := fxpRsqrtStepFull96C_value_of_pre hm0 hm1 hm2 hm_lt hm94 hy_lt hpre
  dsimp [mVal] at htoNat hval ⊢
  exact list_eq_splitLow96_of_value hlen hdig hval htoNat

theorem fxpRsqrtFastC_eq_splitLow96 {m0 m1 m2 : Nat}
    (hm0 : m0 < limbBase) (hm1 : m1 < limbBase) (hm2 : m2 < limbBase)
    (hm94 : pow2 94 ≤ ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int))
    (hm96 : ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int) < pow2 96) :
    fxpRsqrtFastC m0 m1 m2 =
      splitLow96 (Int.toNat (rsqrtFinal96
        ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int)
        (rsqrtAfter64 (Int.fdiv
          ((m0 + m1 * limbBase + m2 * limbBase ^ 2 : Nat) : Int) (pow2 32))))) := by
  let mVal := m0 + m1 * limbBase + m2 * limbBase ^ 2
  let m64 := m2 * limbBase + m1
  let yInt := rsqrtAfter64 (m64 : Int)
  let yNat := yInt.toNat
  have hB2 : limbBase ^ 2 = 2 ^ 64 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hm64_eq : mVal / 2 ^ 32 = m64 := by
    have hB : limbBase = 2 ^ 32 := rfl
    dsimp [mVal, m64]
    have hsplit : m0 + m1 * limbBase + m2 * limbBase ^ 2 =
        m0 + limbBase * (m2 * limbBase + m1) := by
      rw [Nat.pow_two, Nat.mul_add]
      have h1 : m1 * limbBase = limbBase * m1 := by ac_rfl
      have h2 : m2 * (limbBase * limbBase) = limbBase * (m2 * limbBase) := by ac_rfl
      rw [h1, h2]
      ac_rfl
    rw [hsplit, hB]
    rw [Nat.add_mul_div_left m0 (m2 * 2 ^ 32 + m1) (by decide : 0 < 2 ^ 32)]
    have hdiv0 : m0 / 2 ^ 32 = 0 := Nat.div_eq_of_lt hm0
    rw [hdiv0, Nat.zero_add]
  have hfdiv : Int.fdiv (mVal : Int) (pow2 32) = (m64 : Int) := by
    have hpow32 : pow2 32 = ((2 ^ 32 : Nat) : Int) := (pow2_natCast 32).symm
    rw [hpow32]
    have hnat : Int.fdiv (mVal : Int) ((2 ^ 32 : Nat) : Int) =
        ((mVal / 2 ^ 32 : Nat) : Int) := fdiv_nat mVal (2 ^ 32)
    rw [hnat, hm64_eq]
  have hy0 : 0 ≤ yInt := (rsqrtAfter64_bounds (m64 : Int)).1
  have hy64 : yInt < pow2 64 := (rsqrtAfter64_bounds (m64 : Int)).2
  have hyNat_cast : (yNat : Int) = yInt := Int.toNat_of_nonneg hy0
  have hy_lt : yNat < limbBase ^ 2 := by
    have hcast : pow2 64 = ((2 ^ 64 : Nat) : Int) := (pow2_natCast 64).symm
    rw [hcast] at hy64
    rw [← hyNat_cast] at hy64
    have hnat := Int.ofNat_lt.1 hy64
    rwa [hB2]
  have hm_lt : mVal < limbBase ^ 3 := by
    have hcast : pow2 96 = ((2 ^ 96 : Nat) : Int) := (pow2_natCast 96).symm
    rw [hcast] at hm96
    have hnat := Int.ofNat_lt.1 hm96
    rwa [hB3]
  have hpre : RsqrtPreBound (mVal : Int) (yNat : Int) := by
    rw [hyNat_cast]
    dsimp [yInt, m64]
    have h := rsqrtPreBound_of_normalized (m := mVal) hm94 hm96
    rw [hfdiv] at h
    exact h
  have heq := fxpRsqrtStepFull96C_eq_splitLow96_of_pre
    hm0 hm1 hm2 hm_lt hm94 hy_lt hpre
  dsimp [fxpRsqrtFastC]
  change fxpRsqrtStepFull96C m0 m1 m2 yNat = _
  rw [heq]
  have hfdiv_exp : Int.fdiv
      ((m0 : Int) + (m1 : Int) * (limbBase : Int) + (m2 : Int) * (limbBase : Int) ^ 2)
      (pow2 32) = (m64 : Int) := by
    have hmcast : ((mVal : Nat) : Int) =
        (m0 : Int) + (m1 : Int) * (limbBase : Int) + (m2 : Int) * (limbBase : Int) ^ 2 := by
      dsimp [mVal]
    rw [← hmcast]
    exact hfdiv
  have hyeq : (yNat : Int) = rsqrtAfter64 (Int.fdiv
      ((m0 : Int) + (m1 : Int) * (limbBase : Int) + (m2 : Int) * (limbBase : Int) ^ 2)
      (pow2 32)) := by
    rw [hyNat_cast]
    dsimp [yInt]
    rw [hfdiv_exp]
  dsimp [mVal]
  rw [hyeq]

theorem fxpShl96Lt96C_bounds {a0 a1 a2 n : Nat}
    (ha0 : a0 < limbBase) (ha1 : a1 < limbBase) (ha2 : a2 < limbBase)
    (hn : n < 32) :
    ∀ x ∈ fxpShl96Lt96C a0 a1 a2 n, x < limbBase := by
  rw [fxpShl96Lt96C_eq_lt32 ha0 ha1 ha2 hn]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact cShl_lt a0 n
  · apply cOr_lt (cShl_lt a1 n)
    exact cShr_lt (cShr_lt ha0 1) (31 - n)
  · apply cOr_lt (cShl_lt a2 n)
    exact cShr_lt (cShr_lt ha1 1) (31 - n)

theorem tripleOfList_eq_list_of_length3 {l : List Nat} (hlen : l.length = 3) :
    l = [(tripleOfList l).1, (tripleOfList l).2.1, (tripleOfList l).2.2] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · cases tl with
    | cons d rest => simp at hlen
    | nil => rfl

theorem tripleOfList_splitLow96 (R : Nat) :
    tripleOfList (splitLow96 R) =
      (R % limbBase, (R / limbBase) % limbBase, (R / limbBase ^ 2) % limbBase) := rfl

def fprSqrtEntryC (sx0 sx1 sx2 : Nat) : List Nat :=
  let p := fxpBitlen96C sx0 sx1 sx2
  let t0 := 95 - p
  let t := t0 + t0 % 2
  let m := tripleOfList (fxpShl96Lt96C sx0 sx1 sx2 t)
  let y := tripleOfList (fxpRsqrtFastC m.1 m.2.1 m.2.2)
  let sh := 110 - t / 2
  let r0 := row0Of sx0 y.1 y.2.1 y.2.2
  let r1 := row1Of sx0 sx1 y.1 y.2.1 y.2.2
  let r2 := row2Of sx0 sx1 sx2 y.1 y.2.1 y.2.2
  u192ShrRn96Ct r0.q0 r1.q0 r2.q0 r2.q1 r2.q2 r2.carry sh

theorem fprSqrtEntryC_eq_model {x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95) :
    let X := x.toNat
    let sx0 := X % limbBase
    let sx1 := (X / limbBase) % limbBase
    let sx2 := (X / limbBase ^ 2) % limbBase
    limbVal (fprSqrtEntryC sx0 sx1 sx2) = fprSqrtModel x := by
  intro X sx0 sx1 sx2
  have hx0 : 0 ≤ x := by
    have hp : (0 : Int) < pow2 64 := pow2_pos 64
    omega
  have hcast64 : ((2 ^ 64 : Nat) : Int) = pow2 64 := (pow2_natCast 64).symm
  have hcast95 : ((2 ^ 95 : Nat) : Int) = pow2 95 := (pow2_natCast 95).symm
  have hcast94 : ((2 ^ 94 : Nat) : Int) = pow2 94 := (pow2_natCast 94).symm
  have hcast96 : ((2 ^ 96 : Nat) : Int) = pow2 96 := (pow2_natCast 96).symm
  have hXlo : 2 ^ 64 ≤ X := by
    have htmp : ((2 ^ 64 : Nat) : Int) ≤ x := by rwa [hcast64]
    exact (Int.le_toNat (n := 2 ^ 64) hx0).2 htmp
  have hXhi : X < 2 ^ 95 := by
    have htmp : x < ((2 ^ 95 : Nat) : Int) := by rwa [hcast95]
    exact (Int.toNat_lt hx0).2 htmp
  have hB2 : limbBase ^ 2 = 2 ^ 64 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by
    rw [show limbBase = 2 ^ 32 from rfl, ← Nat.pow_mul]
  have hX_lt_B3 : X < limbBase ^ 3 := by rw [hB3]; omega
  let p := fxpBitlen96C sx0 sx1 sx2
  let t0 := 95 - p
  let t := t0 + t0 % 2
  let t' := fprSqrtT x
  have ht_eq : t = t' := by
    dsimp [t, t0, t', p]
    exact fprSqrtNormT_eq hxlo hxhi
  have htprops := fprSqrtT_props hxlo hxhi
  have ht_le30 : t ≤ 30 := by rw [ht_eq]; exact htprops.2.1
  have ht_lt32 : t < 32 := by omega
  have hm94_int : pow2 94 ≤ x * pow2 t := by
    rw [ht_eq]
    exact htprops.2.2.1
  have hm96_int : x * pow2 t < pow2 96 := by
    rw [ht_eq]
    exact htprops.2.2.2
  have hxX : (X : Int) = x := Int.toNat_of_nonneg hx0
  have hm_eq_int : x * pow2 t = ((X * 2 ^ t : Nat) : Int) := by
    rw [← hxX]
    simp [pow2]
  have hm94_nat : 2 ^ 94 ≤ X * 2 ^ t := by
    have h := hm94_int
    rw [hm_eq_int, ← hcast94] at h
    exact Int.ofNat_le.1 h
  have hm96_nat : X * 2 ^ t < 2 ^ 96 := by
    have h := hm96_int
    rw [hm_eq_int, ← hcast96] at h
    exact Int.ofNat_lt.1 h
  have hm94_int' : pow2 94 ≤ ((X * 2 ^ t : Nat) : Int) := by
    rw [← hm_eq_int]
    exact hm94_int
  have hm96_int' : ((X * 2 ^ t : Nat) : Int) < pow2 96 := by
    rw [← hm_eq_int]
    exact hm96_int
  -- normalization shift limbs
  let mList := fxpShl96Lt96C sx0 sx1 sx2 t
  let m := tripleOfList mList
  have hm_list_bounds := fxpShl96Lt96C_bounds (a0 := sx0) (a1 := sx1) (a2 := sx2)
    (n := t)
    (by dsimp [sx0]; exact Nat.mod_lt X (by decide : 0 < limbBase))
    (by dsimp [sx1]; exact Nat.mod_lt _ (by decide : 0 < limbBase))
    (by dsimp [sx2]; exact Nat.mod_lt _ (by decide : 0 < limbBase)) ht_lt32
  have hm_bounds : m.1 < limbBase ∧ m.2.1 < limbBase ∧ m.2.2 < limbBase := by
    dsimp [m]
    exact tripleOfList_bounds hm_list_bounds
  have hm_len : mList.length = 3 := rfl
  have hm_list_eq3 : mList = [m.1, m.2.1, m.2.2] := by
    dsimp [m]
    exact tripleOfList_eq_list_of_length3 hm_len
  have hm_val_list : limbVal mList = X * 2 ^ t := by
    dsimp [mList, sx0, sx1, sx2]
    exact fxpShl96Lt96C_value (X := X) (n := t) hX_lt_B3 ht_lt32 (by rw [hB3]; exact hm96_nat)
  have hm_val : m.1 + m.2.1 * limbBase + m.2.2 * limbBase ^ 2 = X * 2 ^ t := by
    have htriple : m.1 + m.2.1 * limbBase + m.2.2 * limbBase ^ 2 = limbVal mList := by
      dsimp [m]
      exact tripleOfList_val_eq_limbVal hm_list_eq3
    rw [htriple, hm_val_list]
  -- rsqrt limbs
  let yList := fxpRsqrtFastC m.1 m.2.1 m.2.2
  let y := tripleOfList yList
  have hm94_int_m : pow2 94 ≤
      ((m.1 + m.2.1 * limbBase + m.2.2 * limbBase ^ 2 : Nat) : Int) := by
    rw [hm_val]
    exact hm94_int'
  have hm96_int_m : ((m.1 + m.2.1 * limbBase + m.2.2 * limbBase ^ 2 : Nat) : Int) <
      pow2 96 := by
    rw [hm_val]
    exact hm96_int'
  have hy_split := fxpRsqrtFastC_eq_splitLow96 hm_bounds.1 hm_bounds.2.1 hm_bounds.2.2
    hm94_int_m hm96_int_m
  let m' := x * pow2 t'
  let y' := rsqrtAfter64 (Int.fdiv m' (pow2 32))
  let r' := rsqrtFinal96 m' y'
  let R' := r'.toNat
  have hy_split_R : yList = splitLow96 R' := by
    have h := hy_split
    rw [hm_val] at h
    rw [← hm_eq_int, ht_eq] at h
    exact h
  have hy_triple : y = (R' % limbBase, (R' / limbBase) % limbBase, (R' / limbBase ^ 2) % limbBase) := by
    dsimp [y]
    rw [hy_split_R]
    exact tripleOfList_splitLow96 R'
  have hy0eq : y.1 = R' % limbBase := by rw [hy_triple]
  have hy1eq : y.2.1 = (R' / limbBase) % limbBase := by rw [hy_triple]
  have hy2eq : y.2.2 = (R' / limbBase ^ 2) % limbBase := by rw [hy_triple]
  -- match the existing compiled tail theorem
  have htail := fprSqrt_compiled_tail_value_eq_model hxlo hxhi
  dsimp only at htail
  -- Our goal
  dsimp [fprSqrtEntryC]
  change limbVal (u192ShrRn96Ct
    (row0Of sx0 y.1 y.2.1 y.2.2).q0
    (row1Of sx0 sx1 y.1 y.2.1 y.2.2).q0
    (row2Of sx0 sx1 sx2 y.1 y.2.1 y.2.2).q0
    (row2Of sx0 sx1 sx2 y.1 y.2.1 y.2.2).q1
    (row2Of sx0 sx1 sx2 y.1 y.2.1 y.2.2).q2
    (row2Of sx0 sx1 sx2 y.1 y.2.1 y.2.2).carry (110 - t / 2)) = fprSqrtModel x
  rw [hy0eq, hy1eq, hy2eq, ht_eq]
  have hsh : 110 - t' / 2 = fprSqrtShift t' := rfl
  rw [hsh]
  -- rewrite htail to the same explicit form
  dsimp [t', m', y', r', R', fprSqrtShift] at htail
  exact htail

def fprSqrtEntryModel (x : Int) : Int :=
  let X := x.toNat
  limbVal (fprSqrtEntryC (X % limbBase) ((X / limbBase) % limbBase)
    ((X / limbBase ^ 2) % limbBase))

theorem fprSqrtEntryModel_eq {x : Int}
    (hxlo : pow2 64 ≤ x) (hxhi : x < pow2 95) :
    fprSqrtEntryModel x = fprSqrtModel x :=
  fprSqrtEntryC_eq_model hxlo hxhi

theorem fprSqrtEntryModel_satisfies_contract :
    SqrtContract fprSqrtEntryModel := by
  intro x hxlo hxhi
  have heq := fprSqrtEntryModel_eq hxlo hxhi
  have hc := fprSqrtModel_satisfies_contract x hxlo hxhi
  dsimp at hc ⊢
  rw [heq]
  exact hc

end FixedPoint
