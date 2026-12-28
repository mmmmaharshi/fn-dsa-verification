/-
  FixedPoint/ShrRn96.lean

  Limb-level model of the 192-bit right-shift and rounding path used by
  `u192_shr_rn96_ct`: the 192-bit value is extracted from six 32-bit limbs,
  rounded to nearest even after a right shift, and split back to three
  32-bit output limbs (the low 96 bits).
-/

import FixedPoint.LimbOps
import FixedPoint.FprInvModel

namespace FixedPoint

def splitLow96 (x : Nat) : List Nat :=
  [x % limbBase, (x / limbBase) % limbBase,
    (x / limbBase ^ 2) % limbBase]

theorem mod_eq_of_mul_add {x M q r : Nat}
    (h : x = M * q + r) (hr : r < M) : x % M = r := by
  rw [h, Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hr

theorem splitLow96_value (x : Nat) :
    limbVal (splitLow96 x) = x % (limbBase ^ 3) := by
  let B := limbBase
  have hBpos : 0 < B := by dsimp [B, limbBase]; decide
  have hB2pos : 0 < B * B := Nat.mul_pos hBpos hBpos
  have hB2eq : B ^ 2 = B * B := by dsimp [B]; decide
  have hB3eq : B ^ 3 = B * B * B := by
    rw [show (3:Nat) = 2 + 1 by decide, Nat.pow_add, hB2eq]
    rw [Nat.pow_one]
  have hB3pos : 0 < B * B * B := Nat.mul_pos hB2pos hBpos
  -- decompose x in base B
  have h0 : B * (x / B) + x % B = x := Nat.div_add_mod x B
  have h1 : B * ((x / B) / B) + (x / B) % B = x / B :=
    Nat.div_add_mod (x / B) B
  have hq2 : (x / B) / B = x / (B * B) := Nat.div_div_eq_div_mul x B B
  let r0 := x % B
  let r1 := (x / B) % B
  let q2 := x / (B * B)
  let low := B * r1 + r0
  have hr0 : r0 < B := Nat.mod_lt x hBpos
  have hr1 : r1 < B := Nat.mod_lt (x / B) hBpos
  have hlow_lt : low < B * B := by
    have hmul : B * r1 ≤ B * (B - 1) :=
      Nat.mul_le_mul_left B (by omega)
    have hconst : B * (B - 1) + r0 < B * B := by
      have hsub : B - 1 + 1 = B := Nat.sub_add_cancel (by omega)
      have hmul2 : B * (B - 1) + B = B * B := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, hsub]
      omega
    omega
  have hx_inside : x = B * B * q2 + low := by
    calc
      x = B * (x / B) + x % B := h0.symm
      _ = B * (B * ((x / B) / B) + (x / B) % B) + x % B :=
        congrArg (fun z => B * z + x % B) h1.symm
      _ = B * B * ((x / B) / B) + (B * ((x / B) % B) + x % B) := by
        rw [Nat.mul_add, Nat.mul_assoc]
        omega
      _ = B * B * q2 + low := by
        dsimp [q2, low, r0, r1]
        rw [hq2]
  have hmod2 : x % (B * B) = low := by
    have hx2 : B * B * q2 + x % (B * B) = x := Nat.div_add_mod x (B * B)
    have h1' : x = B * B * q2 + low := hx_inside
    omega
  -- decompose q2 in base B
  let r2 := q2 % B
  let q3 := q2 / B
  have hr2 : r2 < B := Nat.mod_lt q2 hBpos
  have hq3eq : q3 = x / (B * B * B) := by
    dsimp [q3, q2]
    rw [Nat.div_div_eq_div_mul x (B * B) B]
  have hq2decomp : B * q3 + r2 = q2 := by
    dsimp [q3, r2]
    exact Nat.div_add_mod q2 B
  let low3 := B * B * r2 + low
  have hlow3_lt : low3 < B * B * B := by
    have hmul : B * B * r2 ≤ B * B * (B - 1) :=
      Nat.mul_le_mul_left (B * B) (by omega)
    have hconst : B * B * (B - 1) + B * B = B * B * B := by
      have hsub : B - 1 + 1 = B := Nat.sub_add_cancel (by omega)
      have hstep : B * B * (B - 1) + B * B = B * B * ((B - 1) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hstep, hsub]
    omega
  have hx_inside3 : x = B * B * B * (x / (B * B * B)) + low3 := by
    have hx55 := hx_inside
    have hdecomp := hq2decomp
    have hq := hq3eq
    dsimp [low3]
    calc
      x = B * B * q2 + low := hx55
      _ = B * B * (B * q3 + r2) + low := by rw [hdecomp]
      _ = B * B * B * q3 + B * B * r2 + low := by
        rw [Nat.mul_add, Nat.mul_assoc (B * B) B q3]
      _ = B * B * B * (x / (B * B * B)) + (B * B * r2 + low) := by
        rw [hq]
        omega
  have hmod3 : x % (B * B * B) = low3 :=
    mod_eq_of_mul_add hx_inside3 hlow3_lt
  dsimp [splitLow96, limbVal]
  rw [hB3eq]
  change r0 + B * (r1 + B * r2) = x % (B * B * B)
  rw [hmod3]
  dsimp [low3, low]
  rw [Nat.mul_add B r1 (B * r2), Nat.mul_assoc B B r2]
  omega


theorem roundShiftEven_nonneg (n : Nat) (hn : 1 ≤ n) (a : Int) (ha : 0 ≤ a) :
    0 ≤ roundShiftEven n a := by
  dsimp only [roundShiftEven]
  have hDpos : 0 < pow2 n := pow2_pos n
  have hq0 : 0 ≤ Int.fdiv a (pow2 n) :=
    Int.fdiv_nonneg ha (Int.le_of_lt hDpos)
  by_cases h1 : 2 * Int.fmod a (pow2 n) < pow2 n
  · rw [if_pos h1]; exact hq0
  · rw [if_neg h1]
    by_cases h2 : pow2 n < 2 * Int.fmod a (pow2 n)
    · rw [if_pos h2]; omega
    · rw [if_neg h2]
      by_cases h3 : Int.fdiv a (pow2 n) % 2 = 0
      · rw [if_pos h3]; exact hq0
      · rw [if_neg h3]; omega

/-- Limb-list model of `u192_shr_rn96_ct`: read the 192-bit value from
    six 32-bit limbs, round the right shift to nearest even, and write
    the low 96 bits back as three 32-bit limbs. -/
def shrRn96Model (a : List Nat) (n : Nat) : List Nat :=
  splitLow96 (Int.toNat (roundShiftEven n (limbVal a : Int)))

theorem shrRn96Model_value (a : List Nat) (n : Nat) :
    limbVal (shrRn96Model a n) =
      Int.toNat (roundShiftEven n (limbVal a : Int)) % 2 ^ 96 := by
  unfold shrRn96Model
  have h := splitLow96_value (Int.toNat (roundShiftEven n (limbVal a : Int)))
  have hpow : limbBase ^ 3 = 2 ^ 96 := by decide
  rw [hpow] at h
  exact h

/-- C-style rounding increment from the round bit, sticky bit, and
    quotient parity (ties to even): `rb & (st | odd)`. -/
def cRoundIncrement (n A : Nat) : Nat :=
  if (A / 2 ^ (n - 1)) % 2 = 1 ∧
      (A % 2 ^ (n - 1) ≠ 0 ∨ (A / 2 ^ n) % 2 = 1)
    then 1 else 0

/-- The limb-level output, read as an integer, is the low 96 bits of
    `roundShiftEven` applied to the 192-bit value read from the limbs. -/
theorem fdiv_nat (A D : Nat) :
    Int.fdiv (A : Int) (D : Int) = ((A / D : Nat) : Int) := by
  rw [Int.fdiv_eq_ediv, Int.natCast_ediv]
  have hpos : 0 ≤ (D : Int) := Int.natCast_nonneg D
  simp [hpos]

theorem fmod_nat (A D : Nat) :
    Int.fmod (A : Int) (D : Int) = ((A % D : Nat) : Int) := by
  rw [Int.fmod_eq_emod, Int.natCast_emod]
  have hpos : 0 ≤ (D : Int) := Int.natCast_nonneg D
  simp [hpos]

theorem pow2_natCast (n : Nat) : (((2 ^ n : Nat) : Int)) = pow2 n := by
  dsimp [pow2]

theorem rb_char (A n : Nat) (hn : 1 ≤ n) :
    let H := 2 ^ (n - 1)
    let r := A % 2 ^ n
    (A / H) % 2 = if H ≤ r then 1 else 0 := by
  intro H r
  have hD : 2 ^ n = 2 * H := by
    dsimp [H]
    have hn' : n = (n - 1) + 1 := by omega
    calc
      2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (fun k => 2 ^ k) hn'
      _ = 2 ^ (n - 1) * 2 := Nat.pow_succ 2 (n - 1)
      _ = 2 * 2 ^ (n - 1) := Nat.mul_comm _ _
  have hHpos : 0 < H := Nat.pow_pos (by decide : 0 < 2)
  have hA : A = H * (2 * (A / (2 * H))) + A % (2 * H) := by
    have hdm := Nat.div_add_mod A (2 * H)
    calc
      A = (2 * H) * (A / (2 * H)) + A % (2 * H) := hdm.symm
      _ = H * (2 * (A / (2 * H))) + A % (2 * H) := by
        rw [Nat.mul_assoc 2 H (A / (2 * H))]
        rw [Nat.mul_left_comm 2 H (A / (2 * H))]
  have hrlt : A % (2 * H) < 2 * H := Nat.mod_lt A (by omega)
  have hrr : r = A % (2 * H) := by
    dsimp [r]
    rw [← hD]
  have hdiv : A / H = A % (2 * H) / H + 2 * (A / (2 * H)) := by
    have hA' : A = A % (2 * H) + H * (2 * (A / (2 * H))) := by omega
    calc
      A / H = (A % (2 * H) + H * (2 * (A / (2 * H)))) / H :=
        congrArg (fun t => t / H) hA'
      _ = A % (2 * H) / H + 2 * (A / (2 * H)) :=
        Nat.add_mul_div_left (A % (2 * H)) (2 * (A / (2 * H))) hHpos
  rw [hdiv]
  have hmod : (A % (2 * H) / H + 2 * (A / (2 * H))) % 2 =
      (A % (2 * H) / H) % 2 := Nat.add_mul_mod_self_left _ 2 _
  rw [hmod]
  by_cases hle : H ≤ r
  · rw [if_pos hle]
    have hr1 : A % (2 * H) / H = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    rw [hr1]
  · rw [if_neg hle]
    have hr0 : A % (2 * H) / H = 0 := Nat.div_eq_of_lt (by omega)
    rw [hr0]

theorem st_char (A n : Nat) (hn : 1 ≤ n) :
    let H := 2 ^ (n - 1)
    let r := A % 2 ^ n
    H ≤ r → (A % H ≠ 0 ↔ H < r) := by
  intro H r hle
  have hD : 2 ^ n = 2 * H := by
    dsimp [H]
    have hn' : n = (n - 1) + 1 := by omega
    calc
      2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (fun k => 2 ^ k) hn'
      _ = 2 ^ (n - 1) * 2 := Nat.pow_succ 2 (n - 1)
      _ = 2 * 2 ^ (n - 1) := Nat.mul_comm _ _
  have hHpos : 0 < H := Nat.pow_pos (by decide : 0 < 2)
  have hrlt : r < 2 * H := by
    dsimp [r]
    rw [hD]
    exact Nat.mod_lt A (by omega)
  have hA : A = H * (2 * (A / (2 * H))) + A % (2 * H) := by
    have hdm := Nat.div_add_mod A (2 * H)
    calc
      A = (2 * H) * (A / (2 * H)) + A % (2 * H) := hdm.symm
      _ = H * (2 * (A / (2 * H))) + A % (2 * H) := by
        rw [Nat.mul_assoc 2 H (A / (2 * H))]
        rw [Nat.mul_left_comm 2 H (A / (2 * H))]
  have hrr : r = A % (2 * H) := by
    dsimp [r]
    rw [← hD]
  have hmodH : A % H = r % H := by
    calc
      A % H = (H * (2 * (A / (2 * H))) + r) % H := by
        rw [hrr]
        exact congrArg (fun t => t % H) hA
      _ = r % H := Nat.mul_add_mod_self_left H (2 * (A / (2 * H))) r
  have hrmod : r % H = r - H := by
    calc
      r % H = (r - H) % H := Nat.mod_eq_sub_mod hle
      _ = r - H := Nat.mod_eq_of_lt (by omega)
  rw [hmodH, hrmod]
  omega

theorem cRoundIncrement_eq_branch (A n : Nat) (hn : 1 ≤ n) :
    cRoundIncrement n A =
      let H := 2 ^ (n - 1)
      let q := A / 2 ^ n
      let r := A % 2 ^ n
      if r < H then 0 else if H < r then 1 else if q % 2 = 0 then 0 else 1 := by
  dsimp only [cRoundIncrement]
  let H := 2 ^ (n - 1)
  let q := A / 2 ^ n
  let r := A % 2 ^ n
  have hHpos : 0 < H := Nat.pow_pos (by decide : 0 < 2)
  have hrb := rb_char A n hn
  dsimp only at hrb
  by_cases hlt : r < H
  · have hnot : ¬ H ≤ r := by omega
    have hrb0 : (A / H) % 2 = 0 := by
      rw [hrb, if_neg hnot]
    rw [if_pos hlt]
    rw [hrb0]
    simp
  · rw [if_neg hlt]
    by_cases hgt : H < r
    · rw [if_pos hgt]
      have hle : H ≤ r := by omega
      have hrb1 : (A / H) % 2 = 1 := by
        rw [hrb, if_pos hle]
      have hst : A % H ≠ 0 := (st_char A n hn hle).mpr hgt
      have hcond : (A / H) % 2 = 1 ∧ (A % H ≠ 0 ∨ q % 2 = 1) := by
        exact ⟨hrb1, Or.inl hst⟩
      rw [if_pos hcond]
    · rw [if_neg hgt]
      have heq : r = H := by omega
      have hle : H ≤ r := by omega
      have hrb1 : (A / H) % 2 = 1 := by
        rw [hrb, if_pos hle]
      have hstzero : A % H = 0 := by
        have hstiff := st_char A n hn hle
        have hnotgt : ¬ H < r := by omega
        have hnz : ¬ A % H ≠ 0 := by
          intro hne
          exact hnotgt (hstiff.mp hne)
        omega
      have hcond : ((A / H) % 2 = 1 ∧ (A % H ≠ 0 ∨ q % 2 = 1)) ↔ q % 2 = 1 := by
        constructor
        · intro h
          cases h.2 with
          | inl hst => contradiction
          | inr hq => exact hq
        · intro hq
          exact ⟨hrb1, Or.inr hq⟩
      by_cases hq : q % 2 = 0
      · rw [if_pos hq]
        have hqnot : ¬ q % 2 = 1 := by omega
        have hcnot : ¬ ((A / H) % 2 = 1 ∧ (A % H ≠ 0 ∨ q % 2 = 1)) := by
          intro hc
          exact hqnot (hcond.mp hc)
        rw [if_neg hcnot]
      · rw [if_neg hq]
        have hq1 : q % 2 = 1 := by omega
        have hc : (A / H) % 2 = 1 ∧ (A % H ≠ 0 ∨ q % 2 = 1) := hcond.mpr hq1
        rw [if_pos hc]

theorem roundShiftEven_nat_eq (A n : Nat) (hn : 1 ≤ n) :
    roundShiftEven n (A : Int) =
      ((A / 2 ^ n + cRoundIncrement n A : Nat) : Int) := by
  rw [cRoundIncrement_eq_branch A n hn]
  dsimp only
  unfold roundShiftEven
  dsimp only
  rw [← pow2_natCast n]
  rw [fdiv_nat A (2 ^ n), fmod_nat A (2 ^ n)]
  let H := 2 ^ (n - 1)
  let D := 2 ^ n
  let q := A / D
  let r := A % D
  change (if 2 * (r : Int) < (D : Int) then (q : Int) else
      if (D : Int) < 2 * (r : Int) then (q : Int) + 1
      else if (q : Int) % 2 = 0 then (q : Int) else (q : Int) + 1) =
    ((q + (if r < H then 0 else if H < r then 1
      else if q % 2 = 0 then 0 else 1) : Nat) : Int)
  have hD : D = 2 * H := by
    dsimp [D, H]
    have hn' : n = (n - 1) + 1 := by omega
    calc
      2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (fun k => 2 ^ k) hn'
      _ = 2 ^ (n - 1) * 2 := Nat.pow_succ 2 (n - 1)
      _ = 2 * 2 ^ (n - 1) := Nat.mul_comm _ _
  have hHpos : 0 < H := Nat.pow_pos (by decide : 0 < 2)
  have hrlt : r < D := by
    dsimp [r, D]
    exact Nat.mod_lt A (Nat.pow_pos (by decide : 0 < 2))
  by_cases hlt : r < H
  · have hc1 : 2 * (r : Int) < (D : Int) := by omega
    rw [if_pos hc1, if_pos hlt, Nat.add_zero]
  · rw [if_neg hlt]
    by_cases hgt : H < r
    · have hc1 : ¬ 2 * (r : Int) < (D : Int) := by omega
      have hc2 : (D : Int) < 2 * (r : Int) := by omega
      rw [if_neg hc1, if_pos hc2, if_pos hgt, Int.natCast_add]
      rfl
    · have heq : r = H := by omega
      have hc1 : ¬ 2 * (r : Int) < (D : Int) := by omega
      have hc2 : ¬ (D : Int) < 2 * (r : Int) := by omega
      rw [if_neg hc1, if_neg hc2, if_neg hgt]
      have hmodq : ((q : Int) % 2 = 0) ↔ q % 2 = 0 := by
        constructor
        · intro h
          have hc : ((q % 2 : Nat) : Int) = 0 := by
            rw [Int.natCast_emod]
            exact h
          have hlt2 : q % 2 < 2 := Nat.mod_lt q (by decide)
          omega
        · intro h
          have hh := Int.natCast_emod q 2
          rw [h, Int.natCast_zero] at hh
          exact hh.symm
      by_cases hq : q % 2 = 0
      · have hqi : (q : Int) % 2 = 0 := hmodq.mpr hq
        rw [if_pos hqi, if_pos hq, Nat.add_zero]
      · have hqi : ¬ (q : Int) % 2 = 0 := by
          intro h
          exact hq (hmodq.mp h)
        rw [if_neg hqi, if_neg hq, Int.natCast_add]
        rfl

theorem shrRn96Model_matches (a : List Nat) (n : Nat) (hn : 1 ≤ n) :
    ((limbVal (shrRn96Model a n) : Nat) : Int) =
      roundShiftEven n (limbVal a : Int) % (((2 ^ 96 : Nat) : Int)) := by
  have hval := shrRn96Model_value a n
  have hz : 0 ≤ roundShiftEven n (limbVal a : Int) :=
    roundShiftEven_nonneg n hn _ (by exact_mod_cast Nat.zero_le (limbVal a))
  have hcast : ((Int.toNat (roundShiftEven n (limbVal a : Int)) : Nat) : Int) =
      roundShiftEven n (limbVal a : Int) := Int.toNat_of_nonneg hz
  rw [hval, Int.natCast_emod, hcast]

end FixedPoint
