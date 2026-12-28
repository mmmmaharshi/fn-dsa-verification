import FixedPoint.A2RsqrtModel

namespace FixedPoint

theorem int_mul_bounds {a b Ba Bb : Int} (hBa : 0 ≤ Ba) (hBb : 0 ≤ Bb)
    (ha : -Ba ≤ a ∧ a ≤ Ba) (hb : -Bb ≤ b ∧ b ≤ Bb) :
    -(Ba * Bb) ≤ a * b ∧ a * b ≤ Ba * Bb := by
  by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
  · constructor
    · have hprod : 0 ≤ a * b := Int.mul_nonneg ha0 hb0
      have hBB : 0 ≤ Ba * Bb := Int.mul_nonneg hBa hBb
      omega
    · exact Int.mul_le_mul ha.2 hb.2 hb0 hBa
  · have hbnonpos : b ≤ 0 := by omega
    have hnb0 : 0 ≤ -b := by omega
    have hnb_le : -b ≤ Bb := by omega
    constructor
    · have hpos : a * (-b) ≤ Ba * Bb := Int.mul_le_mul ha.2 hnb_le hnb0 hBa
      have heq : a * b = -(a * (-b)) := by
        rw [Int.mul_neg, Int.neg_neg]
      rw [heq]
      omega
    · have hnonpos : a * b ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos ha0 hbnonpos
      have hBB : 0 ≤ Ba * Bb := Int.mul_nonneg hBa hBb
      omega
  · have hanonpos : a ≤ 0 := by omega
    have hna0 : 0 ≤ -a := by omega
    have hna_le : -a ≤ Ba := by omega
    constructor
    · have hpos : (-a) * b ≤ Ba * Bb := Int.mul_le_mul hna_le hb.2 hb0 hBa
      have heq : a * b = -((-a) * b) := by
        rw [Int.neg_mul, Int.neg_neg]
      rw [heq]
      omega
    · have hnonpos : a * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hanonpos hb0
      have hBB : 0 ≤ Ba * Bb := Int.mul_nonneg hBa hBb
      omega
  · have hanonpos : a ≤ 0 := by omega
    have hbnonpos : b ≤ 0 := by omega
    have hna0 : 0 ≤ -a := by omega
    have hnb0 : 0 ≤ -b := by omega
    have hna_le : -a ≤ Ba := by omega
    have hnb_le : -b ≤ Bb := by omega
    constructor
    · have hprod : 0 ≤ (-a) * (-b) := Int.mul_nonneg hna0 hnb0
      have heq : a * b = (-a) * (-b) := by
        rw [Int.neg_mul_neg]
      have hBB : 0 ≤ Ba * Bb := Int.mul_nonneg hBa hBb
      rw [heq]
      omega
    · have hprod : (-a) * (-b) ≤ Ba * Bb := Int.mul_le_mul hna_le hnb_le hnb0 hBa
      have heq : a * b = (-a) * (-b) := by
        rw [Int.neg_mul_neg]
      rw [heq]
      exact hprod

end FixedPoint

namespace FixedPoint

theorem pow2_lt_pow2_aux {a b : Nat} (h : a < b) : pow2 a < pow2 b := by
  have hb : pow2 b = pow2 a * pow2 (b - a) := by
    rw [pow2_mul_pow2 a (b - a), show a + (b - a) = b by omega]
  have hge2 : (2 : Int) ≤ pow2 (b - a) := by
    have hle : pow2 1 ≤ pow2 (b - a) := by
      have hb2 : pow2 (b - a) = pow2 1 * pow2 (b - a - 1) := by
        rw [pow2_mul_pow2 1 (b - a - 1), show 1 + (b - a - 1) = b - a by omega]
      have hpos : 1 ≤ pow2 (b - a - 1) := by
        have := pow2_pos (b - a - 1)
        omega
      have hpos1 : 0 ≤ pow2 1 := Int.le_of_lt (pow2_pos 1)
      calc
        pow2 1 = pow2 1 * 1 := by rw [Int.mul_one]
        _ ≤ pow2 1 * pow2 (b - a - 1) :=
          Int.mul_le_mul_of_nonneg_left hpos hpos1
        _ = pow2 (b - a) := hb2.symm
    have hp1 : pow2 1 = 2 := by decide
    omega
  calc
    pow2 a = pow2 a * 1 := by rw [Int.mul_one]
    _ < pow2 a * pow2 (b - a) :=
      Int.mul_lt_mul_of_pos_left (by omega : (1 : Int) < pow2 (b - a))
        (pow2_pos a)
    _ = pow2 b := hb.symm

theorem rsqrtFinal_preTerm_bound {m y : Int} (hpre : RsqrtPreBound m y) :
    let T := pow2 220
    let X := m * y * y
    (-(pow2 584)) ≤ (T - X) * (T - X) * (4 * T - X) ∧
      (T - X) * (T - X) * (4 * T - X) ≤ pow2 584 := by
  intro T X
  have hd := hpre
  dsimp [RsqrtPreBound] at hd
  let B := pow2 181 + pow2 160
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have h1 : (0 : Int) < pow2 181 := pow2_pos 181
    have h2 : (0 : Int) < pow2 160 := pow2_pos 160
    omega
  have hTX : -B ≤ T - X ∧ T - X ≤ B := by
    dsimp [T, X, B]
    omega
  have hBlt182 : B < pow2 182 := by
    dsimp [B]
    have h1 : pow2 181 + pow2 160 < pow2 182 := by decide
    exact h1
  have hB2eq : B * B = pow2 362 + pow2 342 + pow2 320 := by
    dsimp [B]
    let a := pow2 181
    let b := pow2 160
    have hsq : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      ac_rfl
    have hba : b * a = a * b := Int.mul_comm b a
    have h2ab : a * b + a * b = 2 * (a * b) := by omega
    have haa : a * a = pow2 362 := by
      dsimp [a]
      rw [pow2_mul_pow2 181 181]
    have hab : a * b = pow2 341 := by
      dsimp [a, b]
      rw [pow2_mul_pow2 181 160]
    have hbb : b * b = pow2 320 := by
      dsimp [b]
      rw [pow2_mul_pow2 160 160]
    have h2p : 2 * pow2 341 = pow2 342 := (pow2_succ_eq 342 (by decide)).symm
    rw [hsq, hba, haa, hab, hbb]
    omega
  have hB2le : B * B ≤ pow2 362 + pow2 343 := by
    rw [hB2eq]
    have hp343 : pow2 343 = 2 * pow2 342 := pow2_succ_eq 343 (by decide)
    have hlt : pow2 320 < pow2 342 := pow2_lt_pow2_aux (by decide : 320 < 342)
    omega
  have hsq := int_mul_bounds hB0 hB0 hTX hTX
  have hsq' : -(pow2 362 + pow2 343) ≤ (T - X) * (T - X) ∧
      (T - X) * (T - X) ≤ pow2 362 + pow2 343 := by
    have hpos : 0 ≤ pow2 362 + pow2 343 := by
      have h1 : (0 : Int) < pow2 362 := pow2_pos 362
      have h2 : (0 : Int) < pow2 343 := pow2_pos 343
      omega
    constructor <;> omega
  let D := 3 * pow2 220 + pow2 182
  have hD0 : 0 ≤ D := by
    dsimp [D]
    have h1 : (0 : Int) < pow2 220 := pow2_pos 220
    have h2 : (0 : Int) < pow2 182 := pow2_pos 182
    omega
  have h4line : -D ≤ 4 * T - X ∧ 4 * T - X ≤ D := by
    have hTpos : 0 < T := pow2_pos 220
    dsimp [T, X, B, D] at hTX hBlt182 hTpos ⊢
    omega
  have hBa0 : 0 ≤ pow2 362 + pow2 343 := by
    have h1 : (0 : Int) < pow2 362 := pow2_pos 362
    have h2 : (0 : Int) < pow2 343 := pow2_pos 343
    omega
  have hprod := int_mul_bounds hBa0 hD0 hsq' h4line
  have hpowle : (pow2 362 + pow2 343) * D ≤ pow2 584 := by
    dsimp [D]
    have hcalc : (pow2 362 + pow2 343) * (3 * pow2 220 + pow2 182) =
        3 * pow2 582 + 3 * pow2 563 + (pow2 544 + pow2 525) := by
      have h1 : (pow2 362 + pow2 343) * (3 * pow2 220 + pow2 182) =
          (pow2 362 + pow2 343) * (3 * pow2 220) +
            (pow2 362 + pow2 343) * pow2 182 := by
        rw [Int.mul_add]
      have h2 : (pow2 362 + pow2 343) * (3 * pow2 220) =
          3 * pow2 582 + 3 * pow2 563 := by
        rw [Int.add_mul]
        have ha : pow2 362 * (3 * pow2 220) = 3 * pow2 582 := by
          rw [Int.mul_left_comm, pow2_mul_pow2 362 220]
        have hb : pow2 343 * (3 * pow2 220) = 3 * pow2 563 := by
          rw [Int.mul_left_comm, pow2_mul_pow2 343 220]
        rw [ha, hb]
      have h3 : (pow2 362 + pow2 343) * pow2 182 =
          pow2 544 + pow2 525 := by
        rw [Int.add_mul, pow2_mul_pow2 362 182, pow2_mul_pow2 343 182]
      rw [h1, h2, h3]
    rw [hcalc]
    have hsmall : 3 * pow2 563 + pow2 544 + pow2 525 < pow2 582 := by
      have hp582 : pow2 582 = 2 * pow2 581 := pow2_succ_eq 582 (by decide)
      have h1 : 3 * pow2 563 < pow2 565 := by
        have hp565 : pow2 565 = 4 * pow2 563 := by
          have h : pow2 565 = 2 * pow2 564 := pow2_succ_eq 565 (by decide)
          have h2 : pow2 564 = 2 * pow2 563 := pow2_succ_eq 564 (by decide)
          omega
        rw [hp565]
        exact Int.mul_lt_mul_of_pos_right (by decide : (3 : Int) < 4)
          (pow2_pos 563)
      have h2 : pow2 544 + pow2 525 < pow2 545 := by
        have hp545 : pow2 545 = 2 * pow2 544 := pow2_succ_eq 545 (by decide)
        have hlt : pow2 525 < pow2 544 := pow2_lt_pow2_aux (by decide : 525 < 544)
        omega
      have h3 : pow2 565 + pow2 545 < pow2 582 := by
        have hp582' : pow2 582 = 2 * pow2 581 := pow2_succ_eq 582 (by decide)
        have hlt1 : pow2 565 < pow2 581 := pow2_lt_pow2_aux (by decide : 565 < 581)
        have hlt2 : pow2 545 < pow2 581 := pow2_lt_pow2_aux (by decide : 545 < 581)
        omega
      omega
    have hp584 : pow2 584 = 4 * pow2 582 := by
      have h1 : pow2 584 = 2 * pow2 583 := pow2_succ_eq 584 (by decide)
      have h2 : pow2 583 = 2 * pow2 582 := pow2_succ_eq 583 (by decide)
      omega
    omega
  have hprod' : -((pow2 362 + pow2 343) * D) ≤
      (T - X) * (T - X) * (4 * T - X) ∧
      (T - X) * (T - X) * (4 * T - X) ≤ (pow2 362 + pow2 343) * D := by
    simpa [Int.mul_assoc] using hprod
  constructor <;> omega

theorem rsqrtFinal96_scaled_error_bound {m y : Int}
    (hm0 : 0 ≤ m) (hm96 : m < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y < pow2 64)
    (hpre : RsqrtPreBound m y) :
    let T := pow2 220
    let X := m * y * y
    let a := Int.fdiv (m * y) (pow2 64)
    let fa := Int.fmod (m * y) (pow2 64)
    let b := Int.fdiv (a * y) (pow2 62)
    let fb := Int.fmod (a * y) (pow2 62)
    let e := 3 * pow2 94 - b
    let r := rsqrtFinal96 m y
    let fr := Int.fmod (e * y) (pow2 63)
    let N := y * (3 * T - X)
    let E := fa * y * y + fb * pow2 64 * y - fr * pow2 126
    (-(pow2 584 + pow2 577)) ≤ m * (r * pow2 189) * (r * pow2 189) - pow2 662 ∧
      m * (r * pow2 189) * (r * pow2 189) - pow2 662 ≤ pow2 584 + pow2 577 := by
  intro T X a fa b fb e r fr N E
  have hres := rsqrtFinal96_scaled_residual m y
  have hres' : m * (r * pow2 189) * (r * pow2 189) - pow2 662 =
      -((T - X) * (T - X) * (4 * T - X)) + m * E * (2 * N + E) := by
    simpa [T, X, N, E, a, fa, b, fb, e, r, fr] using hres
  have hNb := rsqrtFinal96_N_bound hy0 hy64 hpre
  dsimp only at hNb
  change (-(pow2 286)) ≤ N ∧ N ≤ pow2 286 at hNb
  have hEb := rsqrtFinal96_E_bounds m y hy0 hy64
  change (-(pow2 193)) ≤ E ∧ E ≤ pow2 193 at hEb
  have hpb := rsqrtFinal_preTerm_bound hpre
  change (-(pow2 584)) ≤ (T - X) * (T - X) * (4 * T - X) ∧
    (T - X) * (T - X) * (4 * T - X) ≤ pow2 584 at hpb
  have h2N : -(pow2 287) ≤ 2 * N ∧ 2 * N ≤ pow2 287 := by
    have hp : pow2 287 = 2 * pow2 286 := pow2_succ_eq 287 (by decide)
    omega
  have h2NE : -(pow2 288) ≤ 2 * N + E ∧ 2 * N + E ≤ pow2 288 := by
    have hp288 : pow2 288 = 2 * pow2 287 := pow2_succ_eq 288 (by decide)
    have hlt : pow2 193 < pow2 287 := pow2_lt_pow2_aux (by decide : 193 < 287)
    omega
  have hprodE := int_mul_bounds (Int.le_of_lt (pow2_pos 193))
    (Int.le_of_lt (pow2_pos 288)) hEb h2NE
  have hpowE : pow2 193 * pow2 288 = pow2 481 := by
    rw [pow2_mul_pow2 193 288]
  have hprodE' : -(pow2 481) ≤ E * (2 * N + E) ∧
      E * (2 * N + E) ≤ pow2 481 := by
    rwa [hpowE] at hprodE
  have hm_pair : -(pow2 96) ≤ m ∧ m ≤ pow2 96 := by omega
  have hprodM := int_mul_bounds (Int.le_of_lt (pow2_pos 96))
    (Int.le_of_lt (pow2_pos 481)) hm_pair hprodE'
  have hpowM : pow2 96 * pow2 481 = pow2 577 := by
    rw [pow2_mul_pow2 96 481]
  have hrem : -(pow2 577) ≤ m * E * (2 * N + E) ∧
      m * E * (2 * N + E) ≤ pow2 577 := by
    rw [← hpowM]
    simpa [Int.mul_assoc] using hprodM
  rw [hres']
  constructor <;> omega

end FixedPoint

namespace FixedPoint

def Rsqrt64ResidualBound (M Y : Int) : Prop :=
  (-(pow2 149)) ≤ M * Y * Y - pow2 188 ∧
    M * Y * Y - pow2 188 ≤ pow2 149

theorem rsqrtPreBound_of_rsqrt64 {m M low Y : Int}
    (hm : m = M * pow2 32 + low)
    (hlow0 : 0 ≤ low) (hlow32 : low < pow2 32)
    (hy0 : 0 ≤ Y) (hy64 : Y < pow2 64)
    (h64 : Rsqrt64ResidualBound M Y) :
    RsqrtPreBound m Y := by
  have hδ : -(pow2 149) ≤ M * Y * Y - pow2 188 ∧
      M * Y * Y - pow2 188 ≤ pow2 149 := h64
  have hpow32 : pow2 32 * pow2 188 = pow2 220 := by
    rw [pow2_mul_pow2 32 188]
  have hprod : (M * pow2 32 + low) * Y * Y =
      pow2 32 * (M * Y * Y) + low * (Y * Y) := by
    calc
      (M * pow2 32 + low) * Y * Y =
          (M * pow2 32 + low) * (Y * Y) := by rw [Int.mul_assoc]
      _ = (M * pow2 32) * (Y * Y) + low * (Y * Y) := by rw [Int.add_mul]
      _ = pow2 32 * (M * (Y * Y)) + low * (Y * Y) := by
            rw [Int.mul_comm M (pow2 32), Int.mul_assoc]
      _ = pow2 32 * (M * Y * Y) + low * (Y * Y) := by
            rw [Int.mul_assoc M Y Y]
  have hrewrite : m * Y * Y - pow2 220 =
      pow2 32 * (M * Y * Y - pow2 188) + low * (Y * Y) := by
    calc
      m * Y * Y - pow2 220 =
          (pow2 32 * (M * Y * Y) + low * (Y * Y)) - pow2 220 := by
            rw [hm, hprod]
      _ = pow2 32 * (M * Y * Y) + low * (Y * Y) -
            pow2 32 * pow2 188 := by rw [hpow32]
      _ = pow2 32 * (M * Y * Y - pow2 188) + low * (Y * Y) := by
            rw [Int.mul_sub]
            omega
  have hp32pos : 0 ≤ pow2 32 := Int.le_of_lt (pow2_pos 32)
  have hp142pos : 0 ≤ pow2 149 := Int.le_of_lt (pow2_pos 149)
  have hp32pair : -(pow2 32) ≤ pow2 32 ∧ pow2 32 ≤ pow2 32 := by
    have : (0 : Int) < pow2 32 := pow2_pos 32
    omega
  have hfirst := int_mul_bounds hp32pos hp142pos hp32pair hδ
  have hfirst' : -(pow2 181) ≤ pow2 32 * (M * Y * Y - pow2 188) ∧
      pow2 32 * (M * Y * Y - pow2 188) ≤ pow2 181 := by
    have hp : pow2 32 * pow2 149 = pow2 181 := by rw [pow2_mul_pow2 32 149]
    rwa [hp] at hfirst
  have hYY0 : 0 ≤ Y * Y := Int.mul_nonneg hy0 hy0
  have hYYlt : Y * Y < pow2 128 := by
    have hle : Y ≤ pow2 64 := by omega
    have h1 : Y * Y ≤ Y * pow2 64 := Int.mul_le_mul_of_nonneg_left hle hy0
    have h2 : Y * pow2 64 < pow2 64 * pow2 64 :=
      Int.mul_lt_mul_of_pos_right hy64 (pow2_pos 64)
    have h3 : pow2 64 * pow2 64 = pow2 128 := by rw [pow2_mul_pow2 64 64]
    omega
  have hlowpair : -(pow2 32) ≤ low ∧ low ≤ pow2 32 := by
    have : (0 : Int) < pow2 32 := pow2_pos 32
    omega
  have hYYpair : -(pow2 128) ≤ Y * Y ∧ Y * Y ≤ pow2 128 := by
    have : (0 : Int) < pow2 128 := pow2_pos 128
    omega
  have hsecond := int_mul_bounds hp32pos (Int.le_of_lt (pow2_pos 128)) hlowpair hYYpair
  have hsecond' : -(pow2 160) ≤ low * (Y * Y) ∧
      low * (Y * Y) ≤ pow2 160 := by
    have hp : pow2 32 * pow2 128 = pow2 160 := by rw [pow2_mul_pow2 32 128]
    rwa [hp] at hsecond
  have hsum : (-(pow2 181 + pow2 160)) ≤
      pow2 32 * (M * Y * Y - pow2 188) + low * (Y * Y) ∧
      pow2 32 * (M * Y * Y - pow2 188) + low * (Y * Y) ≤
        pow2 181 + pow2 160 := by
    have h1 : (0 : Int) < pow2 181 := pow2_pos 181
    have h2 : (0 : Int) < pow2 160 := pow2_pos 160
    omega
  dsimp [RsqrtPreBound]
  rw [hrewrite]
  exact hsum

end FixedPoint

namespace FixedPoint

def Rsqrt64InputBound (M Y : Int) : Prop :=
  (-(3 * pow2 169 + pow2 160)) ≤ M * Y * Y - pow2 190 ∧
    M * Y * Y - pow2 190 ≤ 3 * pow2 169 + pow2 160

theorem rsqrt64B_le_of_input {M Y : Int}
    (hm0 : 0 ≤ M) (hm64 : M < pow2 64)
    (hy0 : 0 ≤ Y) (hy64 : Y < pow2 64)
    (hpre : Rsqrt64InputBound M Y) :
    rsqrt64B M Y ≤ 3 * pow2 62 := by
  have hX : (-(3 * pow2 169 + pow2 160)) ≤ M * Y * Y - pow2 190 ∧
      M * Y * Y - pow2 190 ≤ 3 * pow2 169 + pow2 160 := hpre
  have ha := mulhi64_decomp M Y hm0 hm64 hy0 hy64
  change rsqrt64A M Y * pow2 64 +
      Int.fmod (M * Y) (pow2 64) = M * Y ∧
    0 ≤ Int.fmod (M * Y) (pow2 64) ∧
    Int.fmod (M * Y) (pow2 64) < pow2 64 at ha
  have ha0 : 0 ≤ rsqrt64A M Y ∧ rsqrt64A M Y < pow2 64 :=
    u64_bounds (Int.fdiv (M * Y) (pow2 64))
  have hb := mulhi64_decomp (rsqrt64A M Y) Y ha0.1 ha0.2 hy0 hy64
  change rsqrt64B M Y * pow2 64 +
      Int.fmod (rsqrt64A M Y * Y) (pow2 64) = rsqrt64A M Y * Y ∧
    0 ≤ Int.fmod (rsqrt64A M Y * Y) (pow2 64) ∧
    Int.fmod (rsqrt64A M Y * Y) (pow2 64) < pow2 64 at hb
  rcases ha with ⟨haeq, hra0, _⟩
  rcases hb with ⟨hbeq, hrb0, _⟩
  have hbY : rsqrt64B M Y * pow2 64 ≤ rsqrt64A M Y * Y := by omega
  have haY : rsqrt64A M Y * pow2 64 ≤ M * Y := by omega
  have hb64 : rsqrt64B M Y * pow2 64 * pow2 64 ≤
      rsqrt64A M Y * Y * pow2 64 :=
    Int.mul_le_mul_of_nonneg_right hbY (Int.le_of_lt (pow2_pos 64))
  have ha64 : rsqrt64A M Y * Y * pow2 64 ≤ M * Y * Y := by
    calc
      rsqrt64A M Y * Y * pow2 64 = (rsqrt64A M Y * pow2 64) * Y := by ac_rfl
      _ ≤ (M * Y) * Y := Int.mul_le_mul_of_nonneg_right haY hy0
      _ = M * Y * Y := by ac_rfl
  have hb128 : rsqrt64B M Y * pow2 128 ≤ M * Y * Y := by
    have h128 : pow2 64 * pow2 64 = pow2 128 := by rw [pow2_mul_pow2 64 64]
    calc
      rsqrt64B M Y * pow2 128 =
          rsqrt64B M Y * pow2 64 * pow2 64 := by rw [← h128]; ac_rfl
      _ ≤ rsqrt64A M Y * Y * pow2 64 := hb64
      _ ≤ M * Y * Y := ha64
  have hXlt : M * Y * Y < pow2 191 := by
    have hpow : pow2 191 = 2 * pow2 190 := pow2_succ_eq 191 (by decide)
    have hBsmall : 3 * pow2 169 + pow2 160 < pow2 190 := by
      have hp170 : pow2 170 = 2 * pow2 169 := pow2_succ_eq 170 (by decide)
      have hp171 : pow2 171 = 2 * pow2 170 := pow2_succ_eq 171 (by decide)
      have hlt1 : pow2 171 < pow2 190 := pow2_lt_pow2_aux (by decide : 171 < 190)
      have hlt0 : pow2 160 < pow2 169 := pow2_lt_pow2_aux (by decide : 160 < 169)
      omega
    omega
  have hb128lt : rsqrt64B M Y * pow2 128 < pow2 191 := by omega
  have h191 : pow2 63 * pow2 128 = pow2 191 := by rw [pow2_mul_pow2 63 128]
  have hb_lt : rsqrt64B M Y < pow2 63 := by
    apply Int.lt_of_mul_lt_mul_right (a := pow2 128)
    · rw [h191]
      exact hb128lt
    · exact Int.le_of_lt (pow2_pos 128)
  have hpowlt : pow2 63 < 3 * pow2 62 := by
    have hp63 : pow2 63 = 2 * pow2 62 := pow2_succ_eq 63 (by decide)
    rw [hp63]
    exact Int.mul_lt_mul_of_pos_right (by decide : (2 : Int) < 3) (pow2_pos 62)
  omega

theorem rsqrtStage64_output_bound {M Y : Int}
    (hm0 : 0 ≤ M) (hm64 : M < pow2 64)
    (hy0 : 0 ≤ Y) (hy64 : Y < pow2 64)
    (hpre : Rsqrt64InputBound M Y) :
    Rsqrt64ResidualBound M (rsqrt64Y M Y) := by
  have hb_le := rsqrt64B_le_of_input hm0 hm64 hy0 hy64 hpre
  let T := pow2 190
  let X := M * Y * Y
  let e := rsqrt64E M Y
  let y' := rsqrt64Y M Y
  let N := Y * (3 * T - X)
  let E := rsqrtStage64Corr M Y
  have hres := rsqrtStage64_scaled_residual M Y hm0 hm64 hy0 hy64 hb_le
  change M * (y' * pow2 192) * (y' * pow2 192) - pow2 572 =
    -((T - X) * (T - X) * (4 * T - X)) + M * E * (2 * N + E) at hres
  let B := 3 * pow2 169 + pow2 160
  have hTX : -B ≤ T - X ∧ T - X ≤ B := by
    have hp := hpre
    dsimp [Rsqrt64InputBound, T, X, B] at hp ⊢
    omega
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have h1 : (0 : Int) < pow2 169 := pow2_pos 169
    have h2 : (0 : Int) < pow2 160 := pow2_pos 160
    omega
  have hsq := int_mul_bounds hB0 hB0 hTX hTX
  have hB2eq : B * B = 9 * pow2 338 + 6 * pow2 329 + pow2 320 := by
    dsimp [B]
    let a := 3 * pow2 169
    let b := pow2 160
    have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      ac_rfl
    have hba : b * a = a * b := Int.mul_comm b a
    have haa : a * a = 9 * pow2 338 := by
      dsimp [a]
      calc
        (3 * pow2 169) * (3 * pow2 169) =
            3 * (pow2 169 * (3 * pow2 169)) := by rw [Int.mul_assoc]
        _ = 3 * (3 * (pow2 169 * pow2 169)) := by
              rw [Int.mul_left_comm (pow2 169) 3 (pow2 169)]
        _ = 9 * (pow2 169 * pow2 169) := by omega
        _ = 9 * pow2 338 := by rw [pow2_mul_pow2 169 169]
    have hab : a * b = 3 * pow2 329 := by
      dsimp [a, b]
      calc
        (3 * pow2 169) * pow2 160 =
            3 * (pow2 169 * pow2 160) := by rw [Int.mul_assoc]
        _ = 3 * pow2 329 := by rw [pow2_mul_pow2 169 160]
    have hbb : b * b = pow2 320 := by
      dsimp [b]
      rw [pow2_mul_pow2 160 160]
    rw [h1, hba, haa, hab, hbb]
    have h6 : 3 * pow2 329 + 3 * pow2 329 = 6 * pow2 329 := by omega
    omega
  have hB2le : B * B ≤ 10 * pow2 338 := by
    rw [hB2eq]
    have hsmall : 6 * pow2 329 + pow2 320 < pow2 338 := by
      have hp332 : pow2 332 = 8 * pow2 329 := by
        have h1 : pow2 332 = 2 * pow2 331 := pow2_succ_eq 332 (by decide)
        have h2 : pow2 331 = 2 * pow2 330 := pow2_succ_eq 331 (by decide)
        have h3 : pow2 330 = 2 * pow2 329 := pow2_succ_eq 330 (by decide)
        omega
      have hlt6 : 6 * pow2 329 < pow2 332 := by
        rw [hp332]
        exact Int.mul_lt_mul_of_pos_right (by decide : (6 : Int) < 8)
          (pow2_pos 329)
      have hlt320 : pow2 320 < pow2 332 := pow2_lt_pow2_aux (by decide : 320 < 332)
      have hlt337 : pow2 332 < pow2 337 := pow2_lt_pow2_aux (by decide : 332 < 337)
      have h6lt : 6 * pow2 329 < pow2 337 :=
        Int.lt_trans hlt6 hlt337
      have h320lt : pow2 320 < pow2 337 :=
        Int.lt_trans hlt320 hlt337
      have hsum2 : 6 * pow2 329 + pow2 320 < 2 * pow2 337 := by
        omega
      have hp338 : pow2 338 = 2 * pow2 337 := pow2_succ_eq 338 (by decide)
      omega
    have hp338 : pow2 338 = 2 * pow2 337 := pow2_succ_eq 338 (by decide)
    omega
  have hsq' : -(10 * pow2 338) ≤ (T - X) * (T - X) ∧
      (T - X) * (T - X) ≤ 10 * pow2 338 := by
    have hpos : 0 ≤ 10 * pow2 338 := by
      have h1 : (0 : Int) < pow2 338 := pow2_pos 338
      omega
    constructor <;> omega
  let D := 3 * pow2 190 + pow2 171
  have hD0 : 0 ≤ D := by
    dsimp [D]
    have h1 : (0 : Int) < pow2 190 := pow2_pos 190
    have h2 : (0 : Int) < pow2 171 := pow2_pos 171
    omega
  have h4line : -D ≤ 4 * T - X ∧ 4 * T - X ≤ D := by
    have hp := hpre
    have hTpos : 0 < T := pow2_pos 190
    have hBlt171 : B < pow2 171 := by
      dsimp [B]
      have h1 : 3 * pow2 169 + pow2 160 < pow2 171 := by
        have hp170 : pow2 170 = 2 * pow2 169 := pow2_succ_eq 170 (by decide)
        have hp171 : pow2 171 = 2 * pow2 170 := pow2_succ_eq 171 (by decide)
        have hlt : pow2 160 < pow2 169 := pow2_lt_pow2_aux (by decide : 160 < 169)
        omega
      exact h1
    dsimp [Rsqrt64InputBound, T, X, B, D] at hp hTX hBlt171 hTpos ⊢
    omega
  have hBa0 : 0 ≤ 10 * pow2 338 := by
    have h1 : (0 : Int) < pow2 338 := pow2_pos 338
    omega
  have hprod := int_mul_bounds hBa0 hD0 hsq' h4line
  have hprodEq : (10 * pow2 338) * D =
      30 * pow2 528 + 10 * pow2 509 := by
    dsimp [D]
    have h1 : (10 * pow2 338) * (3 * pow2 190 + pow2 171) =
        (10 * pow2 338) * (3 * pow2 190) + (10 * pow2 338) * pow2 171 := by
      rw [Int.mul_add]
    have h2 : (10 * pow2 338) * (3 * pow2 190) = 30 * pow2 528 := by
      calc
        (10 * pow2 338) * (3 * pow2 190) =
            10 * (pow2 338 * (3 * pow2 190)) := by rw [Int.mul_assoc]
        _ = 10 * (3 * (pow2 338 * pow2 190)) := by
              rw [Int.mul_left_comm (pow2 338) 3 (pow2 190)]
        _ = 30 * (pow2 338 * pow2 190) := by omega
        _ = 30 * pow2 528 := by rw [pow2_mul_pow2 338 190]
    have h3 : (10 * pow2 338) * pow2 171 = 10 * pow2 509 := by
      calc
        (10 * pow2 338) * pow2 171 = 10 * (pow2 338 * pow2 171) := by
          rw [Int.mul_assoc]
        _ = 10 * pow2 509 := by rw [pow2_mul_pow2 338 171]
    rw [h1, h2, h3]
  have hprodLe : (10 * pow2 338) * D ≤ 31 * pow2 528 := by
    rw [hprodEq]
    have hsmall : 10 * pow2 509 < pow2 528 := by
      have hp513 : pow2 513 = 16 * pow2 509 := by
        have h1 : pow2 513 = 2 * pow2 512 := pow2_succ_eq 513 (by decide)
        have h2 : pow2 512 = 2 * pow2 511 := pow2_succ_eq 512 (by decide)
        have h3 : pow2 511 = 2 * pow2 510 := pow2_succ_eq 511 (by decide)
        have h4 : pow2 510 = 2 * pow2 509 := pow2_succ_eq 510 (by decide)
        omega
      have hlt : 10 * pow2 509 < pow2 513 := by
        rw [hp513]
        exact Int.mul_lt_mul_of_pos_right (by decide : (10 : Int) < 16)
          (pow2_pos 509)
      have hlt2 : pow2 513 < pow2 528 := pow2_lt_pow2_aux (by decide : 513 < 528)
      omega
    omega
  have hpreB : -(31 * pow2 528) ≤ (T - X) * (T - X) * (4 * T - X) ∧
      (T - X) * (T - X) * (4 * T - X) ≤ 31 * pow2 528 := by
    have hprod' : -((10 * pow2 338) * D) ≤
        (T - X) * (T - X) * (4 * T - X) ∧
        (T - X) * (T - X) * (4 * T - X) ≤ (10 * pow2 338) * D := by
      simpa [Int.mul_assoc] using hprod
    have hpos : 0 ≤ 31 * pow2 528 := by
      have h1 : (0 : Int) < pow2 528 := pow2_pos 528
      omega
    constructor <;> omega
  have h3line : -(pow2 192) ≤ 3 * T - X ∧ 3 * T - X ≤ pow2 192 := by
    have hTpos : 0 < T := pow2_pos 190
    have hT191 : 2 * T = pow2 191 := by
      dsimp [T]
      exact (pow2_succ_eq 191 (by decide)).symm
    have h192 : pow2 192 = 2 * pow2 191 := pow2_succ_eq 192 (by decide)
    have hBlt : B < pow2 171 := by
      dsimp [B]
      have hp170 : pow2 170 = 2 * pow2 169 := pow2_succ_eq 170 (by decide)
      have hp171 : pow2 171 = 2 * pow2 170 := pow2_succ_eq 171 (by decide)
      have hlt : pow2 160 < pow2 169 := pow2_lt_pow2_aux (by decide : 160 < 169)
      omega
    have hsmall : pow2 171 < pow2 191 := pow2_lt_pow2_aux (by decide : 171 < 191)
    dsimp [T, X, B] at hTX hTpos hT191 hBlt hsmall ⊢
    omega
  have hYpair : -(pow2 64) ≤ Y ∧ Y ≤ pow2 64 := by
    have : (0 : Int) < pow2 64 := pow2_pos 64
    omega
  have hN := int_mul_bounds (Int.le_of_lt (pow2_pos 64))
    (Int.le_of_lt (pow2_pos 192)) hYpair h3line
  have hNpow : pow2 64 * pow2 192 = pow2 256 := by rw [pow2_mul_pow2 64 192]
  have hNB : -(pow2 256) ≤ N ∧ N ≤ pow2 256 := by
    rw [← hNpow]
    exact hN
  have h2N : -(pow2 257) ≤ 2 * N ∧ 2 * N ≤ pow2 257 := by
    have hp : pow2 257 = 2 * pow2 256 := pow2_succ_eq 257 (by decide)
    omega
  have hE := rsqrtStage64_E_bounds M Y hm0 hm64 hy0 hy64 hb_le
  change -(pow2 194) ≤ E ∧ E ≤ pow2 194 at hE
  have h2NE : -(pow2 258) ≤ 2 * N + E ∧ 2 * N + E ≤ pow2 258 := by
    have hp : pow2 258 = 2 * pow2 257 := pow2_succ_eq 258 (by decide)
    have hlt : pow2 194 < pow2 257 := pow2_lt_pow2_aux (by decide : 194 < 257)
    omega
  have hEN := int_mul_bounds (Int.le_of_lt (pow2_pos 194))
    (Int.le_of_lt (pow2_pos 258)) hE h2NE
  have hENpow : pow2 194 * pow2 258 = pow2 452 := by rw [pow2_mul_pow2 194 258]
  have hENB : -(pow2 452) ≤ E * (2 * N + E) ∧
      E * (2 * N + E) ≤ pow2 452 := by
    rwa [hENpow] at hEN
  have hMpair : -(pow2 64) ≤ M ∧ M ≤ pow2 64 := by
    have : (0 : Int) < pow2 64 := pow2_pos 64
    omega
  have hrem := int_mul_bounds (Int.le_of_lt (pow2_pos 64))
    (Int.le_of_lt (pow2_pos 452)) hMpair hENB
  have hrempow : pow2 64 * pow2 452 = pow2 516 := by rw [pow2_mul_pow2 64 452]
  have hremB : -(pow2 516) ≤ M * E * (2 * N + E) ∧
      M * E * (2 * N + E) ≤ pow2 516 := by
    rw [← hrempow]
    simpa [Int.mul_assoc] using hrem
  have htotal : -(pow2 533) ≤
      -((T - X) * (T - X) * (4 * T - X)) + M * E * (2 * N + E) ∧
      -((T - X) * (T - X) * (4 * T - X)) + M * E * (2 * N + E) ≤
        pow2 533 := by
    have hp533 : pow2 533 = 32 * pow2 528 := by
      have h1 : pow2 533 = pow2 5 * pow2 528 := by
        rw [pow2_mul_pow2 5 528]
      have h2 : pow2 5 = (32 : Int) := by decide
      rw [h1, h2]
    have hlt : 31 * pow2 528 + pow2 516 < 32 * pow2 528 := by
      have hsmall : pow2 516 < pow2 528 := pow2_lt_pow2_aux (by decide : 516 < 528)
      omega
    omega
  have hD : (M * y' * y' - pow2 188) * pow2 384 =
      M * (y' * pow2 192) * (y' * pow2 192) - pow2 572 := by
    have h192 : pow2 192 * pow2 192 = pow2 384 := by rw [pow2_mul_pow2 192 192]
    have h572 : pow2 188 * pow2 384 = pow2 572 := by rw [pow2_mul_pow2 188 384]
    calc
      (M * y' * y' - pow2 188) * pow2 384 =
          M * y' * y' * pow2 384 - pow2 188 * pow2 384 := by rw [Int.sub_mul]
      _ = M * y' * y' * pow2 384 - pow2 572 := by rw [h572]
      _ = M * (y' * pow2 192) * (y' * pow2 192) - pow2 572 := by
            congr 1
            calc
              M * y' * y' * pow2 384 =
                  M * y' * y' * (pow2 192 * pow2 192) := by rw [h192]
              _ = M * (y' * pow2 192) * (y' * pow2 192) := by ac_rfl
  have hDres : (M * y' * y' - pow2 188) * pow2 384 =
      -((T - X) * (T - X) * (4 * T - X)) + M * E * (2 * N + E) := by
    rw [hD, hres]
  have hDbound : -(pow2 533) ≤ (M * y' * y' - pow2 188) * pow2 384 ∧
      (M * y' * y' - pow2 188) * pow2 384 ≤ pow2 533 := by
    rw [hDres]
    exact htotal
  have hpow533 : pow2 533 = pow2 149 * pow2 384 := by rw [pow2_mul_pow2 149 384]
  have hDup : (M * y' * y' - pow2 188) * pow2 384 ≤
      pow2 149 * pow2 384 := by
    rw [← hpow533]
    exact hDbound.2
  have hDlow : (-pow2 149) * pow2 384 ≤
      (M * y' * y' - pow2 188) * pow2 384 := by
    have hneg : (-pow2 149) * pow2 384 = -(pow2 149 * pow2 384) := by
      rw [Int.neg_mul]
    rw [hneg, ← hpow533]
    exact hDbound.1
  have hD149 : -(pow2 149) ≤ M * y' * y' - pow2 188 ∧
      M * y' * y' - pow2 188 ≤ pow2 149 := by
    constructor
    · exact Int.le_of_mul_le_mul_right hDlow (pow2_pos 384)
    · exact Int.le_of_mul_le_mul_right hDup (pow2_pos 384)
  dsimp [Rsqrt64ResidualBound]
  simpa [y'] using hD149

end FixedPoint
