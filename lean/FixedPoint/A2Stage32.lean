import FixedPoint.A2ErrorBound

namespace FixedPoint

/-- Exact affine form of the compiled Q31 reciprocal-square-root seed on
    the normalized 32-bit domain `[2^30, 2^32)`. -/
theorem rsqrtSeed31_eq_affine {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    rsqrtSeed31 m =
      pow2 32 + 0x1B1B1B1B -
        Int.fdiv (0xAAAAAAAA * m) (pow2 32) := by
  let P := pow2 32
  let C3 : Int := 0x1B1B1B1B
  let C4 : Int := 0xAAAAAAAA
  let h := Int.fdiv (C4 * m) P
  have hPpos : 0 < P := pow2_pos 32
  have hmP' : m < P := hmP
  have hm30' : pow2 30 ≤ m := hm30
  have hC4pos : 0 < C4 := by decide
  have hm0' : 0 ≤ m := hm0
  have hprod0 : 0 ≤ C4 * m := Int.mul_nonneg (by decide) hm0'
  have hprodP : C4 * m < P * P := by
    have h1 : C4 * m ≤ C4 * P :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by decide : (0 : Int) ≤ C4)
    have h2 : C4 * P < P * P :=
      Int.mul_lt_mul_of_pos_right (by decide : C4 < P) hPpos
    exact Int.lt_of_le_of_lt h1 h2
  have hb := fdiv_bounds_aux (P := P) hPpos hprod0 hprodP
  have hh0 : 0 ≤ h := hb.1
  have hhP : h < P := hb.2
  have hdec := Int.fdiv_mul_add_fmod (C4 * m) P
  have hfmod0 : 0 ≤ Int.fmod (C4 * m) P := Int.fmod_nonneg_of_pos _ hPpos
  have hfmodP : Int.fmod (C4 * m) P < P := Int.fmod_lt_of_pos _ hPpos
  -- Lower bound on h from m >= 2^30.
  let q : Int := 0x2AAAAAAA
  have hC4half : C4 * pow2 30 = q * P + P / 2 := by decide
  have hC4m : C4 * pow2 30 ≤ C4 * m :=
    Int.mul_le_mul_of_nonneg_left hm30' (by decide : (0 : Int) ≤ C4)
  have hqle : q ≤ h := by
    have hmul : (q - 1) * P < h * P := by
      have hhP' : h * P = C4 * m - Int.fmod (C4 * m) P := by
        dsimp [h]
        omega
      rw [hhP']
      have hsub : (q - 1) * P = q * P - P := by
        rw [Int.sub_mul, Int.one_mul]
      have hP2 : P / 2 < P := by
        dsimp [P]
        decide
      rw [hsub]
      omega
    have hlt : q - 1 < h :=
      Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hPpos)
    omega
  have hC3lt : C3 < h := by
    have hq : C3 < q := by decide
    omega
  have hdiffneg : C3 - h < 0 := by omega
  have hdiffpos : -P < C3 - h := by omega
  have hmod : (C3 - h) % P = C3 - h + P := by
    have hrew : C3 - h = (C3 - h + P) + (-1) * P := by
      rw [Int.neg_one_mul]
      omega
    have h1 : (C3 - h) % P = ((C3 - h + P) + (-1) * P) % P :=
      congrArg (fun x => x % P) hrew
    rw [Int.add_mul_emod_self_right] at h1
    rw [h1]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hmulhi : mulhi32 C4 m = h := by
    dsimp [mulhi32, u32, h]
    exact Int.emod_eq_of_lt hh0 hhP
  change sub32 C3 (mulhi32 C4 m) = P + C3 - h
  rw [hmulhi]
  dsimp [sub32, u32]
  rw [hmod]
  omega

/-- Monotonicity of floor division by a positive power of two. -/
theorem rsqrt_fdiv_le_fdiv {a b : Int} (h : a ≤ b) :
    Int.fdiv a (pow2 32) ≤ Int.fdiv b (pow2 32) := by
  have hP : 0 < pow2 32 := pow2_pos 32
  rw [Int.fdiv_eq_ediv_of_nonneg a (Int.le_of_lt hP),
    Int.fdiv_eq_ediv_of_nonneg b (Int.le_of_lt hP)]
  exact Int.ediv_le_ediv hP h

/-- Interval bounds on the seed word. -/
theorem rsqrtSeed31_z_bounds {m L U : Int}
    (hmL : L ≤ m) (hmU : m ≤ U)
    (hm0 : 0 ≤ m) (hmP : m < pow2 32)
    (hLdom : pow2 30 ≤ L) (hUdom : U ≤ pow2 32) :
    let P := pow2 32
    let C3 : Int := 0x1B1B1B1B
    let C4 : Int := 0xAAAAAAAA
    let zlo := P + C3 - Int.fdiv (C4 * U) P
    let zhi := P + C3 - Int.fdiv (C4 * L) P
    zlo ≤ rsqrtSeed31 m ∧ rsqrtSeed31 m ≤ zhi ∧ 0 ≤ zlo ∧ 0 ≤ zhi := by
  intro P C3 C4 zlo zhi
  have hm30 : pow2 30 ≤ m := by omega
  have haff := rsqrtSeed31_eq_affine hm0 hmP hm30
  have hC4pos : 0 ≤ C4 := by decide
  have hLm : C4 * L ≤ C4 * m :=
    Int.mul_le_mul_of_nonneg_left hmL hC4pos
  have hmU : C4 * m ≤ C4 * U :=
    Int.mul_le_mul_of_nonneg_left hmU hC4pos
  have hfL : Int.fdiv (C4 * L) P ≤ Int.fdiv (C4 * m) P :=
    rsqrt_fdiv_le_fdiv hLm
  have hfU : Int.fdiv (C4 * m) P ≤ Int.fdiv (C4 * U) P :=
    rsqrt_fdiv_le_fdiv hmU
  have hzlo_le : zlo ≤ rsqrtSeed31 m := by
    rw [haff]
    dsimp [P, C3, C4, zlo] at hfU ⊢
    omega
  have hz_le_hi : rsqrtSeed31 m ≤ zhi := by
    rw [haff]
    dsimp [P, C3, C4, zhi] at hfL ⊢
    omega
  have hUP : U ≤ P := hUdom
  have hUle : Int.fdiv (C4 * U) P ≤ C4 := by
    have hUP' : C4 * U ≤ C4 * P :=
      Int.mul_le_mul_of_nonneg_left hUP hC4pos
    have hmono : Int.fdiv (C4 * U) P ≤ Int.fdiv (C4 * P) P :=
      rsqrt_fdiv_le_fdiv hUP'
    have hPeq : Int.fdiv (C4 * P) P = C4 := by
      have hPpos : 0 < P := pow2_pos 32
      have hPne : P ≠ 0 := by omega
      rw [Int.fdiv_eq_ediv_of_nonneg (C4 * P) (Int.le_of_lt hPpos)]
      rw [Int.mul_comm C4 P]
      exact Int.mul_ediv_cancel_left C4 hPne
    omega
  have hzlo0 : 0 ≤ zlo := by
    dsimp [P, C3, C4, zlo] at hUle ⊢
    have hpos : 0 ≤ pow2 32 + 454761243 - 2863311530 := by decide
    omega
  have hzhi0 : 0 ≤ zhi := by
    have hle : zlo ≤ zhi := by
      dsimp [zlo, zhi]
      omega
    omega
  exact ⟨hzlo_le, hz_le_hi, hzlo0, hzhi0⟩

/-- One interval of the piecewise seed certificate. -/
theorem rsqrtSeed31_interval_bound (m L U : Int)
    (hmL : L ≤ m) (hmU : m ≤ U)
    (hm0 : 0 ≤ m) (hmP : m < pow2 32)
    (hLdom : pow2 30 ≤ L) (hUdom : U ≤ pow2 32)
    (hlo : 3 * pow2 92 ≤
      L * (pow2 32 + 0x1B1B1B1B -
        Int.fdiv (0xAAAAAAAA * U) (pow2 32)) *
        (pow2 32 + 0x1B1B1B1B -
        Int.fdiv (0xAAAAAAAA * U) (pow2 32)))
    (hhi : U * (pow2 32 + 0x1B1B1B1B -
        Int.fdiv (0xAAAAAAAA * L) (pow2 32)) *
        (pow2 32 + 0x1B1B1B1B -
        Int.fdiv (0xAAAAAAAA * L) (pow2 32)) ≤
      5 * pow2 92) :
    3 * pow2 92 ≤ m * rsqrtSeed31 m * rsqrtSeed31 m ∧
      m * rsqrtSeed31 m * rsqrtSeed31 m ≤ 5 * pow2 92 := by
  let P := pow2 32
  let C3 : Int := 0x1B1B1B1B
  let C4 : Int := 0xAAAAAAAA
  let z := rsqrtSeed31 m
  let zlo := P + C3 - Int.fdiv (C4 * U) P
  let zhi := P + C3 - Int.fdiv (C4 * L) P
  have hz := rsqrtSeed31_z_bounds hmL hmU hm0 hmP hLdom hUdom
  change zlo ≤ z ∧ z ≤ zhi ∧ 0 ≤ zlo ∧ 0 ≤ zhi at hz
  have hz0 : 0 ≤ z := Int.le_trans hz.2.2.1 hz.1
  have hL0 : 0 ≤ L := by
    have hp : (0 : Int) < pow2 30 := pow2_pos 30
    omega
  have hU0 : 0 ≤ U := by
    have hp : (0 : Int) < pow2 30 := pow2_pos 30
    omega
  have hzlo_sq : zlo * zlo ≤ z * z :=
    Int.mul_le_mul hz.1 hz.1 hz.2.2.1 hz0
  have hz_sq : z * z ≤ zhi * zhi :=
    Int.mul_le_mul hz.2.1 hz.2.1 hz0 hz.2.2.2
  have hzsq0 : 0 ≤ z * z := Int.mul_nonneg hz0 hz0
  have hlow1 : L * (zlo * zlo) ≤ L * (z * z) :=
    Int.mul_le_mul_of_nonneg_left hzlo_sq hL0
  have hlow2 : L * (z * z) ≤ m * (z * z) :=
    Int.mul_le_mul_of_nonneg_right hmL hzsq0
  have hlow : 3 * pow2 92 ≤ m * (z * z) := by
    have hlo' : 3 * pow2 92 ≤ L * (zlo * zlo) := by
      dsimp [P, C3, C4, zlo]
      simpa [Int.mul_assoc] using hlo
    omega
  have hup1 : m * (z * z) ≤ U * (z * z) :=
    Int.mul_le_mul_of_nonneg_right hmU hzsq0
  have hup2 : U * (z * z) ≤ U * (zhi * zhi) :=
    Int.mul_le_mul_of_nonneg_left hz_sq hU0
  have hup : m * (z * z) ≤ 5 * pow2 92 := by
    have hhi' : U * (zhi * zhi) ≤ 5 * pow2 92 := by
      dsimp [P, C3, C4, zhi]
      simpa [Int.mul_assoc] using hhi
    omega
  have hmz : m * z * z = m * (z * z) := by rw [Int.mul_assoc]
  constructor
  · rw [hmz]
    exact hlow
  · rw [hmz]
    exact hup

/-- Universal seed residual bound: on the normalized 32-bit domain,
    the Q31 seed satisfies `3*2^92 <= m*z^2 <= 5*2^92`. -/
theorem rsqrtSeed31_residual_bound {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    3 * pow2 92 ≤ m * rsqrtSeed31 m * rsqrtSeed31 m ∧
      m * rsqrtSeed31 m * rsqrtSeed31 m ≤ 5 * pow2 92 := by
  have hpow30 : pow2 30 = (1073741824 : Int) := by decide
  have hpow32 : pow2 32 = (4294967296 : Int) := by decide
  by_cases h0 : m < 1124073472
  · exact rsqrtSeed31_interval_bound m 1073741824 1124073472
      (by omega) (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
  · have hL1 : 1124073472 ≤ m := by omega
    by_cases h1 : m < 1174405120
    · exact rsqrtSeed31_interval_bound m 1124073472 1174405120
        hL1 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
    · have hL2 : 1174405120 ≤ m := by omega
      by_cases h2 : m < 1224736768
      · exact rsqrtSeed31_interval_bound m 1174405120 1224736768
          hL2 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
      · have hL3 : 1224736768 ≤ m := by omega
        by_cases h3 : m < 1275068416
        · exact rsqrtSeed31_interval_bound m 1224736768 1275068416
            hL3 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
        · have hL4 : 1275068416 ≤ m := by omega
          by_cases h4 : m < 1325400064
          · exact rsqrtSeed31_interval_bound m 1275068416 1325400064
              hL4 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
          · have hL5 : 1325400064 ≤ m := by omega
            by_cases h5 : m < 1375731712
            · exact rsqrtSeed31_interval_bound m 1325400064 1375731712
                hL5 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
            · have hL6 : 1375731712 ≤ m := by omega
              by_cases h6 : m < 1426063360
              · exact rsqrtSeed31_interval_bound m 1375731712 1426063360
                  hL6 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
              · have hL7 : 1426063360 ≤ m := by omega
                by_cases h7 : m < 1476395008
                · exact rsqrtSeed31_interval_bound m 1426063360 1476395008
                    hL7 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                · have hL8 : 1476395008 ≤ m := by omega
                  by_cases h8 : m < 1526726656
                  · exact rsqrtSeed31_interval_bound m 1476395008 1526726656
                      hL8 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                  · have hL9 : 1526726656 ≤ m := by omega
                    by_cases h9 : m < 1577058304
                    · exact rsqrtSeed31_interval_bound m 1526726656 1577058304
                        hL9 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                    · have hL10 : 1577058304 ≤ m := by omega
                      by_cases h10 : m < 1627389952
                      · exact rsqrtSeed31_interval_bound m 1577058304 1627389952
                          hL10 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                      · have hL11 : 1627389952 ≤ m := by omega
                        by_cases h11 : m < 1677721600
                        · exact rsqrtSeed31_interval_bound m 1627389952 1677721600
                            hL11 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                        · have hL12 : 1677721600 ≤ m := by omega
                          by_cases h12 : m < 1728053248
                          · exact rsqrtSeed31_interval_bound m 1677721600 1728053248
                              hL12 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                          · have hL13 : 1728053248 ≤ m := by omega
                            by_cases h13 : m < 1778384896
                            · exact rsqrtSeed31_interval_bound m 1728053248 1778384896
                                hL13 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                            · have hL14 : 1778384896 ≤ m := by omega
                              by_cases h14 : m < 1828716544
                              · exact rsqrtSeed31_interval_bound m 1778384896 1828716544
                                  hL14 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                              · have hL15 : 1828716544 ≤ m := by omega
                                by_cases h15 : m < 1879048192
                                · exact rsqrtSeed31_interval_bound m 1828716544 1879048192
                                    hL15 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                · have hL16 : 1879048192 ≤ m := by omega
                                  by_cases h16 : m < 1929379840
                                  · exact rsqrtSeed31_interval_bound m 1879048192 1929379840
                                      hL16 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                  · have hL17 : 1929379840 ≤ m := by omega
                                    by_cases h17 : m < 1979711488
                                    · exact rsqrtSeed31_interval_bound m 1929379840 1979711488
                                        hL17 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                    · have hL18 : 1979711488 ≤ m := by omega
                                      by_cases h18 : m < 2030043136
                                      · exact rsqrtSeed31_interval_bound m 1979711488 2030043136
                                          hL18 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                      · have hL19 : 2030043136 ≤ m := by omega
                                        by_cases h19 : m < 2080374784
                                        · exact rsqrtSeed31_interval_bound m 2030043136 2080374784
                                            hL19 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                        · have hL20 : 2080374784 ≤ m := by omega
                                          by_cases h20 : m < 2130706432
                                          · exact rsqrtSeed31_interval_bound m 2080374784 2130706432
                                              hL20 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                          · have hL21 : 2130706432 ≤ m := by omega
                                            by_cases h21 : m < 2181038080
                                            · exact rsqrtSeed31_interval_bound m 2130706432 2181038080
                                                hL21 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                            · have hL22 : 2181038080 ≤ m := by omega
                                              by_cases h22 : m < 2231369728
                                              · exact rsqrtSeed31_interval_bound m 2181038080 2231369728
                                                  hL22 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                              · have hL23 : 2231369728 ≤ m := by omega
                                                by_cases h23 : m < 2281701376
                                                · exact rsqrtSeed31_interval_bound m 2231369728 2281701376
                                                    hL23 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                · have hL24 : 2281701376 ≤ m := by omega
                                                  by_cases h24 : m < 2332033024
                                                  · exact rsqrtSeed31_interval_bound m 2281701376 2332033024
                                                      hL24 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                  · have hL25 : 2332033024 ≤ m := by omega
                                                    by_cases h25 : m < 2382364672
                                                    · exact rsqrtSeed31_interval_bound m 2332033024 2382364672
                                                        hL25 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                    · have hL26 : 2382364672 ≤ m := by omega
                                                      by_cases h26 : m < 2432696320
                                                      · exact rsqrtSeed31_interval_bound m 2382364672 2432696320
                                                          hL26 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                      · have hL27 : 2432696320 ≤ m := by omega
                                                        by_cases h27 : m < 2483027968
                                                        · exact rsqrtSeed31_interval_bound m 2432696320 2483027968
                                                            hL27 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                        · have hL28 : 2483027968 ≤ m := by omega
                                                          by_cases h28 : m < 2533359616
                                                          · exact rsqrtSeed31_interval_bound m 2483027968 2533359616
                                                              hL28 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                          · have hL29 : 2533359616 ≤ m := by omega
                                                            by_cases h29 : m < 2583691264
                                                            · exact rsqrtSeed31_interval_bound m 2533359616 2583691264
                                                                hL29 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                            · have hL30 : 2583691264 ≤ m := by omega
                                                              by_cases h30 : m < 2634022912
                                                              · exact rsqrtSeed31_interval_bound m 2583691264 2634022912
                                                                  hL30 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                              · have hL31 : 2634022912 ≤ m := by omega
                                                                by_cases h31 : m < 2684354560
                                                                · exact rsqrtSeed31_interval_bound m 2634022912 2684354560
                                                                    hL31 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                · have hL32 : 2684354560 ≤ m := by omega
                                                                  by_cases h32 : m < 2734686208
                                                                  · exact rsqrtSeed31_interval_bound m 2684354560 2734686208
                                                                      hL32 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                  · have hL33 : 2734686208 ≤ m := by omega
                                                                    by_cases h33 : m < 2785017856
                                                                    · exact rsqrtSeed31_interval_bound m 2734686208 2785017856
                                                                        hL33 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                    · have hL34 : 2785017856 ≤ m := by omega
                                                                      by_cases h34 : m < 2835349504
                                                                      · exact rsqrtSeed31_interval_bound m 2785017856 2835349504
                                                                          hL34 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                      · have hL35 : 2835349504 ≤ m := by omega
                                                                        by_cases h35 : m < 2885681152
                                                                        · exact rsqrtSeed31_interval_bound m 2835349504 2885681152
                                                                            hL35 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                        · have hL36 : 2885681152 ≤ m := by omega
                                                                          by_cases h36 : m < 2936012800
                                                                          · exact rsqrtSeed31_interval_bound m 2885681152 2936012800
                                                                              hL36 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                          · have hL37 : 2936012800 ≤ m := by omega
                                                                            by_cases h37 : m < 2986344448
                                                                            · exact rsqrtSeed31_interval_bound m 2936012800 2986344448
                                                                                hL37 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                            · have hL38 : 2986344448 ≤ m := by omega
                                                                              by_cases h38 : m < 3036676096
                                                                              · exact rsqrtSeed31_interval_bound m 2986344448 3036676096
                                                                                  hL38 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                              · have hL39 : 3036676096 ≤ m := by omega
                                                                                by_cases h39 : m < 3087007744
                                                                                · exact rsqrtSeed31_interval_bound m 3036676096 3087007744
                                                                                    hL39 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                · have hL40 : 3087007744 ≤ m := by omega
                                                                                  by_cases h40 : m < 3137339392
                                                                                  · exact rsqrtSeed31_interval_bound m 3087007744 3137339392
                                                                                      hL40 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                  · have hL41 : 3137339392 ≤ m := by omega
                                                                                    by_cases h41 : m < 3187671040
                                                                                    · exact rsqrtSeed31_interval_bound m 3137339392 3187671040
                                                                                        hL41 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                    · have hL42 : 3187671040 ≤ m := by omega
                                                                                      by_cases h42 : m < 3238002688
                                                                                      · exact rsqrtSeed31_interval_bound m 3187671040 3238002688
                                                                                          hL42 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                      · have hL43 : 3238002688 ≤ m := by omega
                                                                                        by_cases h43 : m < 3288334336
                                                                                        · exact rsqrtSeed31_interval_bound m 3238002688 3288334336
                                                                                            hL43 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                        · have hL44 : 3288334336 ≤ m := by omega
                                                                                          by_cases h44 : m < 3338665984
                                                                                          · exact rsqrtSeed31_interval_bound m 3288334336 3338665984
                                                                                              hL44 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                          · have hL45 : 3338665984 ≤ m := by omega
                                                                                            by_cases h45 : m < 3388997632
                                                                                            · exact rsqrtSeed31_interval_bound m 3338665984 3388997632
                                                                                                hL45 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                            · have hL46 : 3388997632 ≤ m := by omega
                                                                                              by_cases h46 : m < 3439329280
                                                                                              · exact rsqrtSeed31_interval_bound m 3388997632 3439329280
                                                                                                  hL46 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                              · have hL47 : 3439329280 ≤ m := by omega
                                                                                                by_cases h47 : m < 3489660928
                                                                                                · exact rsqrtSeed31_interval_bound m 3439329280 3489660928
                                                                                                    hL47 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                · have hL48 : 3489660928 ≤ m := by omega
                                                                                                  by_cases h48 : m < 3539992576
                                                                                                  · exact rsqrtSeed31_interval_bound m 3489660928 3539992576
                                                                                                      hL48 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                  · have hL49 : 3539992576 ≤ m := by omega
                                                                                                    by_cases h49 : m < 3590324224
                                                                                                    · exact rsqrtSeed31_interval_bound m 3539992576 3590324224
                                                                                                        hL49 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                    · have hL50 : 3590324224 ≤ m := by omega
                                                                                                      by_cases h50 : m < 3640655872
                                                                                                      · exact rsqrtSeed31_interval_bound m 3590324224 3640655872
                                                                                                          hL50 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                      · have hL51 : 3640655872 ≤ m := by omega
                                                                                                        by_cases h51 : m < 3690987520
                                                                                                        · exact rsqrtSeed31_interval_bound m 3640655872 3690987520
                                                                                                            hL51 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                        · have hL52 : 3690987520 ≤ m := by omega
                                                                                                          by_cases h52 : m < 3741319168
                                                                                                          · exact rsqrtSeed31_interval_bound m 3690987520 3741319168
                                                                                                              hL52 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                          · have hL53 : 3741319168 ≤ m := by omega
                                                                                                            by_cases h53 : m < 3791650816
                                                                                                            · exact rsqrtSeed31_interval_bound m 3741319168 3791650816
                                                                                                                hL53 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                            · have hL54 : 3791650816 ≤ m := by omega
                                                                                                              by_cases h54 : m < 3841982464
                                                                                                              · exact rsqrtSeed31_interval_bound m 3791650816 3841982464
                                                                                                                  hL54 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                              · have hL55 : 3841982464 ≤ m := by omega
                                                                                                                by_cases h55 : m < 3892314112
                                                                                                                · exact rsqrtSeed31_interval_bound m 3841982464 3892314112
                                                                                                                    hL55 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                                · have hL56 : 3892314112 ≤ m := by omega
                                                                                                                  by_cases h56 : m < 3942645760
                                                                                                                  · exact rsqrtSeed31_interval_bound m 3892314112 3942645760
                                                                                                                      hL56 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                                  · have hL57 : 3942645760 ≤ m := by omega
                                                                                                                    by_cases h57 : m < 3992977408
                                                                                                                    · exact rsqrtSeed31_interval_bound m 3942645760 3992977408
                                                                                                                        hL57 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                                    · have hL58 : 3992977408 ≤ m := by omega
                                                                                                                      by_cases h58 : m < 4043309056
                                                                                                                      · exact rsqrtSeed31_interval_bound m 3992977408 4043309056
                                                                                                                          hL58 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                                      · have hL59 : 4043309056 ≤ m := by omega
                                                                                                                        by_cases h59 : m < 4093640704
                                                                                                                        · exact rsqrtSeed31_interval_bound m 4043309056 4093640704
                                                                                                                            hL59 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                                        · have hL60 : 4093640704 ≤ m := by omega
                                                                                                                          by_cases h60 : m < 4143972352
                                                                                                                          · exact rsqrtSeed31_interval_bound m 4093640704 4143972352
                                                                                                                              hL60 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                                          · have hL61 : 4143972352 ≤ m := by omega
                                                                                                                            by_cases h61 : m < 4194304000
                                                                                                                            · exact rsqrtSeed31_interval_bound m 4143972352 4194304000
                                                                                                                                hL61 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                                            · have hL62 : 4194304000 ≤ m := by omega
                                                                                                                              by_cases h62 : m < 4244635648
                                                                                                                              · exact rsqrtSeed31_interval_bound m 4194304000 4244635648
                                                                                                                                  hL62 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)
                                                                                                                              · have hL63 : 4244635648 ≤ m := by omega
                                                                                                                                exact rsqrtSeed31_interval_bound m 4244635648 4294967296
                                                                                                                                  hL63 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)

end FixedPoint

namespace FixedPoint

def rsqrtSeedP : Int := pow2 32
def rsqrtSeedC3 : Int := 0x1B1B1B1B
def rsqrtSeedC4 : Int := 0xAAAAAAAA
def rsqrtSeedA : Int := rsqrtSeedP + rsqrtSeedC3
def rsqrtSeedLin (m : Int) : Int :=
  rsqrtSeedA * rsqrtSeedP - rsqrtSeedC4 * m
def rsqrtSeedG (m : Int) : Int :=
  m * rsqrtSeedLin m * rsqrtSeedLin m

theorem rsqrtSeedG_diff (x y : Int) :
    rsqrtSeedG x - rsqrtSeedG y =
      (x - y) *
        (rsqrtSeedA * rsqrtSeedA * rsqrtSeedP * rsqrtSeedP -
          2 * rsqrtSeedA * rsqrtSeedP * rsqrtSeedC4 * (x + y) +
          rsqrtSeedC4 * rsqrtSeedC4 * (x * x + x * y + y * y)) := by
  dsimp [rsqrtSeedG, rsqrtSeedLin]
  simp [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add,
    Int.mul_comm, Int.mul_left_comm]
  have hx2 : x * (x * (rsqrtSeedA * (rsqrtSeedC4 * (rsqrtSeedP * 2)))) =
      2 * (x * (x * (rsqrtSeedA * (rsqrtSeedC4 * rsqrtSeedP)))) := by
    rw [show rsqrtSeedP * 2 = 2 * rsqrtSeedP by rw [Int.mul_comm]]
    simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hy2 : y * (y * (rsqrtSeedA * (rsqrtSeedC4 * (rsqrtSeedP * 2)))) =
      2 * (y * (y * (rsqrtSeedA * (rsqrtSeedC4 * rsqrtSeedP)))) := by
    rw [show rsqrtSeedP * 2 = 2 * rsqrtSeedP by rw [Int.mul_comm]]
    simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

end FixedPoint

namespace FixedPoint

def rsqrtSeedB (x y : Int) : Int :=
  rsqrtSeedA * rsqrtSeedA * rsqrtSeedP * rsqrtSeedP -
    2 * rsqrtSeedA * rsqrtSeedP * rsqrtSeedC4 * (x + y) +
    rsqrtSeedC4 * rsqrtSeedC4 * (x * x + x * y + y * y)

theorem rsqrtSeedB_diff_x (x x0 y : Int) :
    rsqrtSeedB x y - rsqrtSeedB x0 y =
      (x - x0) *
        (-(2 * rsqrtSeedA * rsqrtSeedP * rsqrtSeedC4) +
          rsqrtSeedC4 * rsqrtSeedC4 * (x + x0 + y)) := by
  dsimp [rsqrtSeedB]
  simp [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add,
    Int.mul_comm, Int.mul_left_comm]
  have hP2 : rsqrtSeedP * 2 = 2 * rsqrtSeedP := Int.mul_comm _ _
  have hxneg : x * -(rsqrtSeedA * (rsqrtSeedC4 * (rsqrtSeedP * 2))) =
      -(2 * (x * (rsqrtSeedA * (rsqrtSeedC4 * rsqrtSeedP)))) := by
    rw [Int.mul_neg]
    congr 1
    rw [hP2]
    ac_rfl
  have hx0neg : x0 * -(rsqrtSeedA * (rsqrtSeedC4 * (rsqrtSeedP * 2))) =
      -(2 * (x0 * (rsqrtSeedA * (rsqrtSeedC4 * rsqrtSeedP)))) := by
    rw [Int.mul_neg]
    congr 1
    rw [hP2]
    ac_rfl
  have hxpos : x * (rsqrtSeedA * (rsqrtSeedC4 * (rsqrtSeedP * 2))) =
      2 * (x * (rsqrtSeedA * (rsqrtSeedC4 * rsqrtSeedP))) := by
    rw [hP2]
    ac_rfl
  have hx0pos : x0 * (rsqrtSeedA * (rsqrtSeedC4 * (rsqrtSeedP * 2))) =
      2 * (x0 * (rsqrtSeedA * (rsqrtSeedC4 * rsqrtSeedP))) := by
    rw [hP2]
    ac_rfl
  omega

end FixedPoint

namespace FixedPoint

theorem rsqrtSeedG_lower {m : Int}
    (hm30 : pow2 30 ≤ m) (hmP : m < pow2 32) :
    789 * pow2 148 ≤ rsqrtSeedG m := by
  let P := rsqrtSeedP
  let C4 := rsqrtSeedC4
  let A := rsqrtSeedA
  let y : Int := pow2 30
  let half : Int := P / 2
  have hhalf : half = pow2 31 := by dsimp [half, P, rsqrtSeedP]; decide
  have hy : y = pow2 30 := rfl
  have hmP' : m < P := by dsimp [P, rsqrtSeedP]; exact hmP
  by_cases hcase : m ≤ half
  · -- Increasing branch: compare with y = 2^30.
    have hmy : y ≤ m := by dsimp [y]; exact hm30
    have hdiffB := rsqrtSeedB_diff_x m half y
    have hbracket_le :
        -(2 * A * P * C4) + C4 * C4 * (m + half + y) ≤
          -(2 * A * P * C4) + C4 * C4 * (P + y) := by
      have hC4sq : 0 ≤ C4 * C4 := by
        dsimp [C4, rsqrtSeedC4]
        decide
      have hle : m + half + y ≤ P + y := by omega
      exact Int.add_le_add_left
        (Int.mul_le_mul_of_nonneg_left hle hC4sq) _
    have hconst_neg : -(2 * A * P * C4) + C4 * C4 * (P + y) < 0 := by
      dsimp [A, P, C4, y, rsqrtSeedA, rsqrtSeedP, rsqrtSeedC4]
      decide
    have hbracket_neg : -(2 * A * P * C4) + C4 * C4 * (m + half + y) < 0 :=
      Int.lt_of_le_of_lt hbracket_le hconst_neg
    have hmhalf_le : m - half ≤ 0 := by omega
    have hprod_ge : 0 ≤ (m - half) *
        (-(2 * A * P * C4) + C4 * C4 * (m + half + y)) :=
      Int.mul_nonneg_of_nonpos_of_nonpos hmhalf_le (Int.le_of_lt hbracket_neg)
    have hBge : rsqrtSeedB half y ≤ rsqrtSeedB m y := by
      have hdiff' : rsqrtSeedB m y - rsqrtSeedB half y = (m - half) *
          (-(2 * A * P * C4) + C4 * C4 * (m + half + y)) := by
        simpa [A, P, C4] using hdiffB
      omega
    have hBhalf : 0 ≤ rsqrtSeedB half y := by
      dsimp [half, P, y, rsqrtSeedB, rsqrtSeedA, rsqrtSeedP, rsqrtSeedC3, rsqrtSeedC4]
      decide
    have hBm : 0 ≤ rsqrtSeedB m y := Int.le_trans hBhalf hBge
    have hGdiff := rsqrtSeedG_diff m y
    have hBm' : 0 ≤ rsqrtSeedB m y := hBm
    have hprod : 0 ≤ (m - y) * rsqrtSeedB m y :=
      Int.mul_nonneg (by omega) hBm'
    have hGge : rsqrtSeedG y ≤ rsqrtSeedG m := by
      have hdiff' : rsqrtSeedG m - rsqrtSeedG y =
          (m - y) * rsqrtSeedB m y := by
        simpa [rsqrtSeedB, A, P, C4] using hGdiff
      omega
    have hGy : 789 * pow2 148 ≤ rsqrtSeedG y := by
      dsimp [y, rsqrtSeedG, rsqrtSeedLin, rsqrtSeedA, rsqrtSeedP,
        rsqrtSeedC3, rsqrtSeedC4]
      decide
    exact Int.le_trans hGy hGge
  · -- Decreasing branch: compare with P.
    have hhalf_le : half ≤ m := by omega
    have hdiffB := rsqrtSeedB_diff_x m half P
    have hbracket_le :
        -(2 * A * P * C4) + C4 * C4 * (m + half + P) ≤
          -(2 * A * P * C4) + C4 * C4 * (P + half + P) := by
      have hC4sq : 0 ≤ C4 * C4 := by
        dsimp [C4, rsqrtSeedC4]
        decide
      have hle : m + half + P ≤ P + half + P := by omega
      exact Int.add_le_add_left
        (Int.mul_le_mul_of_nonneg_left hle hC4sq) _
    have hconst_neg :
        -(2 * A * P * C4) + C4 * C4 * (P + half + P) < 0 := by
      dsimp [A, P, C4, half, rsqrtSeedA, rsqrtSeedP, rsqrtSeedC4]
      decide
    have hbracket_neg : -(2 * A * P * C4) + C4 * C4 * (m + half + P) < 0 :=
      Int.lt_of_le_of_lt hbracket_le hconst_neg
    have hprod_le : (m - half) *
        (-(2 * A * P * C4) + C4 * C4 * (m + half + P)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (Int.le_of_lt hbracket_neg)
    have hBle : rsqrtSeedB m P ≤ rsqrtSeedB half P := by
      have hdiff' : rsqrtSeedB m P - rsqrtSeedB half P = (m - half) *
          (-(2 * A * P * C4) + C4 * C4 * (m + half + P)) := by
        simpa [A, P, C4] using hdiffB
      omega
    have hBhalf : rsqrtSeedB half P ≤ 0 := by
      dsimp [half, P, rsqrtSeedB, rsqrtSeedA, rsqrtSeedP, rsqrtSeedC3, rsqrtSeedC4]
      decide
    have hBm : rsqrtSeedB m P ≤ 0 := Int.le_trans hBle hBhalf
    have hGdiff := rsqrtSeedG_diff m P
    have hprod : 0 ≤ (m - P) * rsqrtSeedB m P :=
      Int.mul_nonneg_of_nonpos_of_nonpos (by omega) hBm
    have hGge : rsqrtSeedG P ≤ rsqrtSeedG m := by
      have hdiff' : rsqrtSeedG m - rsqrtSeedG P =
          (m - P) * rsqrtSeedB m P := by
        simpa [rsqrtSeedB, A, P, C4] using hGdiff
      omega
    have hGP : 789 * pow2 148 ≤ rsqrtSeedG P := by
      dsimp [P, rsqrtSeedG, rsqrtSeedLin, rsqrtSeedA, rsqrtSeedP,
        rsqrtSeedC3, rsqrtSeedC4]
      decide
    exact Int.le_trans hGP hGge

end FixedPoint

namespace FixedPoint

theorem rsqrtSeed31_tight_bounds {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    789 * pow2 84 ≤ m * rsqrtSeed31 m * rsqrtSeed31 m ∧
      m * rsqrtSeed31 m * rsqrtSeed31 m ≤ 5 * pow2 92 := by
  let P := pow2 32
  let C3 : Int := 0x1B1B1B1B
  let C4 : Int := 0xAAAAAAAA
  let A := P + C3
  let h := Int.fdiv (C4 * m) P
  let z := rsqrtSeed31 m
  have hPpos : 0 < P := pow2_pos 32
  have hz : z = A - h := by
    dsimp [z, A, h, P, C3, C4]
    exact rsqrtSeed31_eq_affine hm0 hmP hm30
  have hdec := Int.fdiv_mul_add_fmod (C4 * m) P
  have hr0 : 0 ≤ Int.fmod (C4 * m) P := Int.fmod_nonneg_of_pos _ hPpos
  have hhP : h * P ≤ C4 * m := by
    dsimp [h]
    omega
  have hAP : A * P = P * (P + C3) := by
    dsimp [A]
    rw [Int.mul_comm]
  have hPz_ge : A * P - C4 * m ≤ P * z := by
    rw [hz]
    have hPz : P * (A - h) = P * A - P * h := by rw [Int.mul_sub]
    have hPh : P * h = h * P := Int.mul_comm P h
    dsimp [A] at hAP hPz ⊢
    rw [hPz, hPh]
    -- P * (P + C3) = A*P
    omega
  have hLm0 : 0 ≤ A * P - C4 * m := by
    have hmle : m ≤ P := by omega
    have hC4nonneg : 0 ≤ C4 := by decide
    have hC4m : C4 * m ≤ C4 * P :=
      Int.mul_le_mul_of_nonneg_left hmle hC4nonneg
    have hAPgt : C4 * P < A * P := by
      have hposP : 0 < P := hPpos
      have hC3pos : 0 < C3 := by decide
      have hsub : 0 < A - C4 := by dsimp [A, C3, C4, P]; decide
      have hmul : C4 * P < A * P := by
        have := Int.mul_lt_mul_of_pos_right hsub hposP
        -- (A-C4)*P < A*P? Actually hsub*P = A*P - C4*P
        have hsubmul : (A - C4) * P = A * P - C4 * P := by rw [Int.sub_mul]
        omega
      exact hmul
    omega
  have hPz0 : 0 ≤ P * z := Int.le_trans hLm0 hPz_ge
  have hLm : A * P - C4 * m = rsqrtSeedLin m := by
    dsimp [rsqrtSeedLin, rsqrtSeedA, rsqrtSeedP, rsqrtSeedC3,
      rsqrtSeedC4, A, P, C3, C4]
  have hG := rsqrtSeedG_lower hm30 hmP
  have hsq : (A * P - C4 * m) * (A * P - C4 * m) ≤ (P * z) * (P * z) :=
    Int.mul_le_mul hPz_ge hPz_ge hLm0 hPz0
  have hm0' : 0 ≤ m := hm0
  have hmul_sq : m * ((A * P - C4 * m) * (A * P - C4 * m)) ≤
      m * ((P * z) * (P * z)) :=
    Int.mul_le_mul_of_nonneg_left hsq hm0'
  have hG' : 789 * pow2 148 ≤
      m * ((A * P - C4 * m) * (A * P - C4 * m)) := by
    have hG'' : rsqrtSeedG m =
        m * ((A * P - C4 * m) * (A * P - C4 * m)) := by
      dsimp [rsqrtSeedG, rsqrtSeedLin, rsqrtSeedA, rsqrtSeedP,
        rsqrtSeedC3, rsqrtSeedC4, A, P, C3, C4]
      ac_rfl
    rw [← hG'']
    exact hG
  have hbig : 789 * pow2 148 ≤ m * ((P * z) * (P * z)) :=
    Int.le_trans hG' hmul_sq
  have hfactor : (P * z) * (P * z) = P * P * (z * z) := by
    calc
      (P * z) * (P * z) = P * (z * (P * z)) := by rw [Int.mul_assoc]
      _ = P * (P * (z * z)) := by
            congr 1
            rw [Int.mul_left_comm z P z]
      _ = P * P * (z * z) := by rw [Int.mul_assoc]
  have hmul_big : m * ((P * z) * (P * z)) =
      (P * P) * (m * (z * z)) := by
    rw [hfactor]
    ac_rfl
  have hP2 : P * P = pow2 64 := by dsimp [P]; rw [pow2_mul_pow2 32 32]
  have htarget : (789 * pow2 84) * (P * P) ≤
      (m * (z * z)) * (P * P) := by
    have hleft : (789 * pow2 84) * (P * P) = 789 * pow2 148 := by
      rw [hP2]
      calc
        (789 * pow2 84) * pow2 64 = 789 * (pow2 84 * pow2 64) := by
          rw [Int.mul_assoc]
        _ = 789 * pow2 148 := by rw [pow2_mul_pow2 84 64]
    have hright : (m * (z * z)) * (P * P) = m * ((P * z) * (P * z)) := by
      calc
        (m * (z * z)) * (P * P) = (P * P) * (m * (z * z)) := by
          rw [Int.mul_comm]
        _ = m * ((P * z) * (P * z)) := hmul_big.symm
    rw [hleft, hright]
    exact hbig
  have hlow : 789 * pow2 84 ≤ m * (z * z) := by
    apply Int.le_of_mul_le_mul_right (a := P * P)
    · exact htarget
    · have : 0 < P := hPpos
      exact Int.mul_pos this this
  have hup := (rsqrtSeed31_residual_bound hm0 hmP hm30).2
  have hlow' : 789 * pow2 84 ≤ m * z * z := by
    have hmz : m * z * z = m * (z * z) := by rw [Int.mul_assoc]
    rw [hmz]
    exact hlow
  exact ⟨hlow', hup⟩

end FixedPoint

namespace FixedPoint

theorem rsqrt_int_sq_sub_expand (x y : Int) :
    (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hyx : y * x = x * y := Int.mul_comm y x
  rw [hyx]
  have h2 : x * y + x * y = 2 * (x * y) := by omega
  omega

theorem rsqrt_int_sq_add_expand (x y : Int) :
    (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hyx : y * x = x * y := Int.mul_comm y x
  rw [hyx]
  omega

theorem rsqrt_f_diff (T a b : Int) :
    b * b * (3 * T - b) - a * a * (3 * T - a) =
      (b - a) * (3 * T * (a + b) - (a * a + a * b + b * b)) := by
  simp [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Generic one-step 32-bit reciprocal-square-root residual transfer.

    The word-level equations are the three floor-division decompositions
    `a = floor(m*z/2^32)`, `b = floor(a*z/2^32)`,
    `w = floor(z*(C-b)/2^32)`.  The constants satisfy
    `C*2^64 = 3*T` and `Tw*2^192 = 4*T^3`, so `w` is the next Newton
    word at target `Tw`. -/
theorem rsqrtStep32_residual_bound
    {m z a b w ra rb rw T Tw C Rlo Rhi Olo Ohi : Int}
    (hTpos : 0 < T)
    (hm0 : 0 ≤ m) (hmP : m < pow2 32)
    (hz0 : 0 ≤ z) (hzP : z < pow2 32)
    (hb0 : 0 ≤ b) (hbP : b < pow2 32)
    (hw0 : 0 ≤ w) (hwP : w < pow2 32)
    (hra0 : 0 ≤ ra) (hraP : ra < pow2 32)
    (hrb0 : 0 ≤ rb) (hrbP : rb < pow2 32)
    (hrw0 : 0 ≤ rw) (hrwP : rw < pow2 32)
    (ha : a * pow2 32 + ra = m * z)
    (hb : b * pow2 32 + rb = a * z)
    (hw : w * pow2 32 + rw = z * (C - b))
    (hRlo : Rlo ≤ m * z * z - T)
    (hRhi : m * z * z - T ≤ Rhi)
    (hC : C * pow2 64 = 3 * T)
    (hTw : Tw * pow2 192 = 4 * T * T * T)
    (hRlo_le0 : Rlo ≤ 0)
    (hRhi_leT : Rhi ≤ T)
    (hOlo_neg :
      (-Rlo) * (-Rlo) * (3 * T - Rlo) +
          (4 * pow2 160 * (2 * T - Rlo) + 4 * pow2 32 * pow2 192) ≤
        Olo * pow2 192)
    (hOlo_pos :
      Rhi * Rhi * (3 * T - Rhi) +
          (4 * pow2 160 * (2 * T - Rlo) + 4 * pow2 32 * pow2 192) ≤
        Olo * pow2 192)
    (hOhi :
      4 * pow2 160 * (2 * T - Rlo) + 4 * pow2 32 * pow2 192 ≤
        Ohi * pow2 192) :
    -Olo ≤ m * w * w - Tw ∧ m * w * w - Tw ≤ Ohi := by
  let P := pow2 32
  let P2 := pow2 64
  let P3 := pow2 96
  let P5 := pow2 160
  let P6 := pow2 192
  let X := m * z * z
  let R := X - T
  let U := ra * z + rb * P
  let f := C - b
  let V := z * U - rw * P2
  let Ebound := 4 * P5 * (2 * T - Rlo) + 4 * P * P6
  change m < P at hmP
  change z < P at hzP
  change b < P at hbP
  change w < P at hwP
  change ra < P at hraP
  change rb < P at hrbP
  change rw < P at hrwP
  change a * P + ra = m * z at ha
  change b * P + rb = a * z at hb
  change w * P + rw = z * (C - b) at hw
  change C * P2 = 3 * T at hC
  change Tw * P6 = 4 * T * T * T at hTw
  change (-Rlo) * (-Rlo) * (3 * T - Rlo) +
      (4 * P5 * (2 * T - Rlo) + 4 * P * P6) ≤ Olo * P6 at hOlo_neg
  change Rhi * Rhi * (3 * T - Rhi) +
      (4 * P5 * (2 * T - Rlo) + 4 * P * P6) ≤ Olo * P6 at hOlo_pos
  change 4 * P5 * (2 * T - Rlo) + 4 * P * P6 ≤ Ohi * P6 at hOhi
  have hPpos : 0 < P := pow2_pos 32
  have hP2pos : 0 < P2 := pow2_pos 64
  have hP3pos : 0 < P3 := pow2_pos 96
  have hP6pos : 0 < P6 := pow2_pos 192
  have hP2eq : P * P = P2 := by dsimp [P, P2]; rw [pow2_mul_pow2 32 32]
  have hP3eq : P * P2 = P3 := by dsimp [P, P2, P3]; rw [pow2_mul_pow2 32 64]
  have hP5eq : P2 * P3 = P5 := by dsimp [P2, P3, P5]; rw [pow2_mul_pow2 64 96]
  have hP6eq : P3 * P3 = P6 := by dsimp [P3, P6]; rw [pow2_mul_pow2 96 96]
  have hXlo : T + Rlo ≤ X := by dsimp [X]; omega
  have hXhi : X ≤ T + Rhi := by dsimp [X]; omega
  have hRlo' : Rlo ≤ R := by dsimp [R]; omega
  have hRhi' : R ≤ Rhi := by dsimp [R]; omega
  -- The second high product satisfies `b*P^2 = X - U`.
  have hbP : b * P = a * z - rb := by omega
  have haP : a * P = m * z - ra := by omega
  have hbP2 : b * P2 = X - U := by
    calc
      b * P2 = b * P * P := by
        rw [← hP2eq, Int.mul_assoc]
      _ = (a * z - rb) * P := by rw [hbP]
      _ = a * z * P - rb * P := by rw [Int.sub_mul]
      _ = (a * P) * z - rb * P := by
            have hcomm : a * z * P = (a * P) * z := by ac_rfl
            rw [hcomm]
      _ = (m * z - ra) * z - rb * P := by rw [haP]
      _ = m * z * z - (ra * z + rb * P) := by
            rw [Int.sub_mul]
            omega
  have hU0 : 0 ≤ U := by
    dsimp [U]
    exact Int.add_nonneg (Int.mul_nonneg hra0 hz0)
      (Int.mul_nonneg hrb0 (Int.le_of_lt hPpos))
  have hU2 : U < 2 * P2 := by
    dsimp [U]
    have hraz : ra * z < P2 := by
      have h1 : ra * z ≤ ra * P :=
        Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hzP) hra0
      have h2 : ra * P < P * P :=
        Int.mul_lt_mul_of_pos_right hraP hPpos
      have h3 : P * P = P2 := hP2eq
      omega
    have hrbP : rb * P < P2 := by
      have h2 : rb * P < P * P :=
        Int.mul_lt_mul_of_pos_right hrbP hPpos
      have h3 : P * P = P2 := hP2eq
      omega
    omega
  have hfP2 : f * P2 = 3 * T - X + U := by
    dsimp [f]
    rw [Int.sub_mul, hC, hbP2]
    omega
  -- The third product gives `w*P^3 = z*(3T-X) + V`.
  have hwP3 : w * P3 = z * (f * P2) - rw * P2 := by
    have hmul : (w * P + rw) * P2 = (z * f) * P2 :=
      congrArg (fun t => t * P2) hw
    have hlhs : (w * P + rw) * P2 = w * P3 + rw * P2 := by
      rw [Int.add_mul]
      have hwP3eq : w * P * P2 = w * P3 := by
        rw [Int.mul_assoc, hP3eq]
      rw [hwP3eq]
    have hrhs : (z * f) * P2 = z * (f * P2) := by rw [Int.mul_assoc]
    omega
  have hwP3V : w * P3 = z * (3 * T - X) + V := by
    rw [hwP3, hfP2]
    dsimp [V]
    rw [Int.mul_add]
    rw [Int.mul_sub]
    omega
  -- Bound V.
  have hVupper : V ≤ 2 * P3 := by
    dsimp [V, U]
    have hzU : z * (ra * z + rb * P) ≤ z * (2 * P2) :=
      Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hU2) hz0
    have hz2P2 : z * (2 * P2) ≤ 2 * P3 := by
      have h2P2 : 0 ≤ 2 * P2 := by omega
      have h1 : z * (2 * P2) ≤ P * (2 * P2) :=
        Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hzP) h2P2
      have h2 : P * (2 * P2) = 2 * P3 := by
        calc
          P * (2 * P2) = 2 * (P * P2) := by ac_rfl
          _ = 2 * P3 := by rw [hP3eq]
      omega
    have hrw0 : 0 ≤ rw * P2 :=
      Int.mul_nonneg hrw0 (Int.le_of_lt hP2pos)
    omega
  have hVlower : -P3 ≤ V := by
    dsimp [V, U]
    have hzU0 : 0 ≤ z * (ra * z + rb * P) :=
      Int.mul_nonneg hz0 (by
        dsimp [U] at hU0
        exact hU0)
    have hrwP2 : rw * P2 < P3 := by
      have h1 : rw * P2 < P * P2 :=
        Int.mul_lt_mul_of_pos_right hrwP hP2pos
      have h2 : P * P2 = P3 := hP3eq
      omega
    omega
  have hVabs : -2 * P3 ≤ V ∧ V ≤ 2 * P3 := by omega
  -- Exact residual identity.
  have hRdef : X = T + R := by dsimp [R]; omega
  have hIdeal : (T + R) * (2 * T - R) * (2 * T - R) =
      4 * T * T * T - R * R * (3 * T - R) := by
    have hsq : (2 * T - R) * (2 * T - R) =
        4 * T * T - 4 * T * R + R * R := by
      have h := rsqrt_int_sq_sub_expand (2 * T) R
      have h4 : (2 * T) * (2 * T) = 4 * T * T := by
        calc
          (2 * T) * (2 * T) = 4 * (T * T) := by ac_rfl
          _ = 4 * T * T := by rw [Int.mul_assoc]
      have hcross : 2 * ((2 * T) * R) = 4 * T * R := by
        have h1 : (2 * T) * R = 2 * (T * R) := by ac_rfl
        rw [h1]
        calc
          2 * (2 * (T * R)) = (2 * 2) * (T * R) := by rw [Int.mul_assoc]
          _ = 4 * (T * R) := by rw [show (2 : Int) * 2 = 4 by decide]
          _ = 4 * T * R := by ac_rfl
      rw [h, h4, hcross]
    rw [show (T + R) * (2 * T - R) * (2 * T - R) =
        (T + R) * ((2 * T - R) * (2 * T - R)) by rw [Int.mul_assoc], hsq]
    simp [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have h3 : T * (R * (R * 3)) = 3 * T * R * R := by ac_rfl
    have h4 : T * (R * (R * 4)) = 4 * T * R * R := by ac_rfl
    have hk : T * (R * R) = T * R * R := by ac_rfl
    have hik : 3 * T * R * R = 3 * (T * R * R) := by ac_rfl
    have hjk : 4 * T * R * R = 4 * (T * R * R) := by ac_rfl
    omega
  have hwSq : (w * P3) * (w * P3) = w * w * P6 := by
    calc
      (w * P3) * (w * P3) = w * w * (P3 * P3) := by ac_rfl
      _ = w * w * P6 := by rw [hP6eq]
  have hwSqV : (w * P3) * (w * P3) =
      z * z * (3 * T - X) * (3 * T - X) +
        2 * z * (3 * T - X) * V + V * V := by
    rw [hwP3V]
    have h := rsqrt_int_sq_add_expand (z * (3 * T - X)) V
    rw [h]
    ac_rfl
  have hmulExpand : m * ((w * P3) * (w * P3)) =
      (T + R) * (3 * T - X) * (3 * T - X) +
        2 * m * z * (3 * T - X) * V + m * V * V := by
    rw [hwSqV]
    have hmz : m * (z * z * (3 * T - X) * (3 * T - X)) =
        (m * z * z) * (3 * T - X) * (3 * T - X) := by ac_rfl
    have hcross : m * (2 * z * (3 * T - X) * V) =
        2 * m * z * (3 * T - X) * V := by ac_rfl
    have hvsq : m * (V * V) = m * V * V := by ac_rfl
    have hfirst : (m * z * z) * (3 * T - X) * (3 * T - X) =
        (T + R) * (2 * T - R) * (2 * T - R) := by
      have h2 : 3 * T - X = 2 * T - R := by dsimp [R]; omega
      rw [h2]
      have h1 : m * z * z = T + R := by dsimp [X] at hRdef; exact hRdef
      rw [h1]
    calc
      m * (z * z * (3 * T - X) * (3 * T - X) +
          2 * z * (3 * T - X) * V + V * V) =
          m * (z * z * (3 * T - X) * (3 * T - X)) +
            m * (2 * z * (3 * T - X) * V) + m * (V * V) := by
              rw [Int.mul_add, Int.mul_add]
      _ = (m * z * z) * (3 * T - X) * (3 * T - X) +
            2 * m * z * (3 * T - X) * V + m * V * V := by
              rw [hmz, hcross, hvsq]
      _ = (T + R) * (2 * T - R) * (2 * T - R) +
            2 * m * z * (3 * T - X) * V + m * V * V := by
              rw [hfirst]
      _ = (T + R) * (3 * T - X) * (3 * T - X) +
            2 * m * z * (3 * T - X) * V + m * V * V := by
              have hsym : (T + R) * (2 * T - R) * (2 * T - R) =
                  (T + R) * (3 * T - X) * (3 * T - X) := by
                have h2 : 3 * T - X = 2 * T - R := by dsimp [R]; omega
                rw [h2]
              rw [hsym]
  have hEbound : -(Ebound) ≤ 2 * m * z * (3 * T - X) * V + m * V * V ∧
      2 * m * z * (3 * T - X) * V + m * V * V ≤ Ebound := by
    have hmz : 0 ≤ m * z := Int.mul_nonneg hm0 hz0
    have hmz_lt : m * z < P2 := by
      have h1 : m * z ≤ m * P :=
        Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hzP) hm0
      have h2 : m * P < P * P :=
        Int.mul_lt_mul_of_pos_right hmP hPpos
      have h3 : P * P = P2 := hP2eq
      omega
    have h3X0 : 0 ≤ 3 * T - X := by
      have hXhi' : X ≤ T + Rhi := hXhi
      have hRhiT : Rhi ≤ T := hRhi_leT
      omega
    have h3Xle : 3 * T - X ≤ 2 * T - Rlo := by omega
    have hC0 : 0 ≤ 2 * m * z * (3 * T - X) := by
      have h2mz : 0 ≤ 2 * (m * z) :=
        Int.mul_nonneg (by decide : (0 : Int) ≤ 2) hmz
      have h2mz' : 0 ≤ 2 * m * z := by simpa [Int.mul_assoc] using h2mz
      exact Int.mul_nonneg h2mz' h3X0
    have hCmax0 : 0 ≤ 2 * P2 * (2 * T - Rlo) := by
      have h2P2 : 0 ≤ 2 * P2 := by omega
      have h2TR : 0 ≤ 2 * T - Rlo := by omega
      exact Int.mul_nonneg h2P2 h2TR
    have h2P3nonneg : 0 ≤ 2 * P3 := by omega
    have hCle : 2 * m * z * (3 * T - X) ≤ 2 * P2 * (2 * T - Rlo) := by
      have h1 : m * z * (3 * T - X) ≤ P2 * (2 * T - Rlo) := by
        have hmzle : m * z ≤ P2 := Int.le_of_lt hmz_lt
        have h3Xle' : 3 * T - X ≤ 2 * T - Rlo := h3Xle
        exact Int.mul_le_mul hmzle h3Xle' h3X0 (by
          have hRlo0 : Rlo ≤ 0 := hRlo_le0
          omega)
      have h2 : 2 * (m * z * (3 * T - X)) ≤ 2 * (P2 * (2 * T - Rlo)) := by omega
      have hleft : 2 * m * z * (3 * T - X) = 2 * (m * z * (3 * T - X)) := by ac_rfl
      have hright : 2 * P2 * (2 * T - Rlo) = 2 * (P2 * (2 * T - Rlo)) := by ac_rfl
      rw [hleft, hright]
      exact h2
    have hcross_le : 2 * m * z * (3 * T - X) * V ≤
        2 * P2 * (2 * T - Rlo) * (2 * P3) := by
      have hVle : V ≤ 2 * P3 := hVabs.2
      have h1 : 2 * m * z * (3 * T - X) * V ≤
          2 * m * z * (3 * T - X) * (2 * P3) :=
        Int.mul_le_mul_of_nonneg_left hVle hC0
      have h2 : 2 * m * z * (3 * T - X) * (2 * P3) ≤
          2 * P2 * (2 * T - Rlo) * (2 * P3) :=
        Int.mul_le_mul hCle (Int.le_refl (2 * P3)) h2P3nonneg hCmax0
      exact Int.le_trans h1 h2
    have hcross_ge : -(2 * P2 * (2 * T - Rlo) * (2 * P3)) ≤
        2 * m * z * (3 * T - X) * V := by
      have hVge : -2 * P3 ≤ V := hVabs.1
      have h1 : 2 * m * z * (3 * T - X) * (-2 * P3) ≤
          2 * m * z * (3 * T - X) * V :=
        Int.mul_le_mul_of_nonneg_left hVge hC0
      have h2 : 2 * m * z * (3 * T - X) * (-2 * P3) =
          -(2 * m * z * (3 * T - X) * (2 * P3)) := by
        have hneg2 : -2 * P3 = -(2 * P3) := by omega
        rw [hneg2, Int.mul_neg]
      have h3 : 2 * m * z * (3 * T - X) * (2 * P3) ≤
          2 * P2 * (2 * T - Rlo) * (2 * P3) :=
        Int.mul_le_mul hCle (Int.le_refl (2 * P3)) h2P3nonneg hCmax0
      omega
    have hVsq0 : 0 ≤ m * V * V := by
      have hV2 : 0 ≤ V * V := by
        by_cases hV : 0 ≤ V
        · exact Int.mul_nonneg hV hV
        · have hn : 0 ≤ -V := by omega
          have := Int.mul_nonneg hn hn
          rwa [Int.neg_mul_neg] at this
      have hmV2 : m * (V * V) = m * V * V := by ac_rfl
      rw [← hmV2]
      exact Int.mul_nonneg hm0 hV2
    have hVsq_le : m * V * V ≤ 4 * P * P6 := by
      have hV2le : V * V ≤ (2 * P3) * (2 * P3) := by
        have h2P3 : 0 ≤ 2 * P3 := by omega
        by_cases hV : 0 ≤ V
        · have hVle : V ≤ 2 * P3 := hVabs.2
          exact Int.mul_le_mul hVle hVle hV h2P3
        · have hn : 0 ≤ -V := by omega
          have hnle : -V ≤ 2 * P3 := by omega
          have h := Int.mul_le_mul hnle hnle hn h2P3
          rwa [Int.neg_mul_neg] at h
      have h4P6 : (2 * P3) * (2 * P3) = 4 * P6 := by
        calc
          (2 * P3) * (2 * P3) = 4 * (P3 * P3) := by ac_rfl
          _ = 4 * P6 := by rw [hP6eq]
      have hmV2le : m * (V * V) ≤ P * (4 * P6) := by
        have hmle : m ≤ P := Int.le_of_lt hmP
        have hV2nonneg : 0 ≤ V * V := by
          by_cases hV : 0 ≤ V
          · exact Int.mul_nonneg hV hV
          · have hn : 0 ≤ -V := by omega
            have := Int.mul_nonneg hn hn
            rwa [Int.neg_mul_neg] at this
        have hV2le4 : V * V ≤ 4 * P6 := by
          rw [← h4P6]
          exact hV2le
        exact Int.mul_le_mul hmle hV2le4 hV2nonneg (Int.le_of_lt hPpos)
      have hmV2 : m * V * V = m * (V * V) := by ac_rfl
      rw [hmV2]
      calc
        m * (V * V) ≤ P * (4 * P6) := hmV2le
        _ = 4 * P * P6 := by ac_rfl
    have hcrossPow : 2 * P2 * (2 * T - Rlo) * (2 * P3) =
        4 * P5 * (2 * T - Rlo) := by
      calc
        2 * P2 * (2 * T - Rlo) * (2 * P3) =
            (2 * 2) * (P2 * P3) * (2 * T - Rlo) := by ac_rfl
        _ = 4 * (P2 * P3) * (2 * T - Rlo) := by
              rw [show (2 : Int) * 2 = 4 by decide]
        _ = 4 * P5 * (2 * T - Rlo) := by rw [hP5eq]
    constructor
    · have hge := hcross_ge
      rw [hcrossPow] at hge
      dsimp [Ebound]
      omega
    · have hle := hcross_le
      rw [hcrossPow] at hle
      dsimp [Ebound]
      omega
  -- Combine exact identity with the ideal residual bound.
  have hRw : m * ((w * P3) * (w * P3)) =
      4 * T * T * T - R * R * (3 * T - R) + (2 * m * z * (3 * T - X) * V + m * V * V) := by
    rw [hmulExpand]
    have hX3 : 3 * T - X = 2 * T - R := by dsimp [R]; omega
    rw [hX3]
    rw [← hIdeal]
    omega
  have hRwP6 : m * w * w * P6 = m * ((w * P3) * (w * P3)) := by
    rw [hwSq]
    ac_rfl
  -- Ideal residual bound by cases on the sign of R.
  have hfBound : R * R * (3 * T - R) ≤
      max ((-Rlo) * (-Rlo) * (3 * T - Rlo))
          (Rhi * Rhi * (3 * T - Rhi)) := by
    -- use explicit two cases and compare to the relevant endpoint
    by_cases hRnonneg : 0 ≤ R
    · have hRle : R ≤ Rhi := hRhi'
      have hRhi_nonneg : 0 ≤ Rhi := Int.le_trans hRnonneg hRle
      have hRhiT : Rhi ≤ T := hRhi_leT
      have hRleT : R ≤ T := Int.le_trans hRle hRhiT
      have hdiff := rsqrt_f_diff T R Rhi
      have hdiff' : Rhi * Rhi * (3 * T - Rhi) - R * R * (3 * T - R) =
          (Rhi - R) * (3 * T * (R + Rhi) - (R * R + R * Rhi + Rhi * Rhi)) := by
        simpa using hdiff
      have hR2le : R * R ≤ T * R := by
        have := Int.mul_le_mul_of_nonneg_right hRleT hRnonneg
        simpa [Int.mul_comm] using this
      have hRhi2le : Rhi * Rhi ≤ T * Rhi := by
        have := Int.mul_le_mul_of_nonneg_right hRhiT hRhi_nonneg
        simpa [Int.mul_comm] using this
      have hcrossle : R * Rhi ≤ T * Rhi := by
        have := Int.mul_le_mul_of_nonneg_right hRleT hRhi_nonneg
        simpa [Int.mul_comm] using this
      have hbracket : 0 ≤ 3 * T * (R + Rhi) - (R * R + R * Rhi + Rhi * Rhi) := by
        have hsum : R * R + R * Rhi + Rhi * Rhi ≤ 3 * T * (R + Rhi) := by
          -- each term bounded by T times one of R, Rhi
          have h1 : R * R + R * Rhi + Rhi * Rhi ≤
              T * R + T * Rhi + T * Rhi := by omega
          have h2 : T * R + T * Rhi + T * Rhi ≤ 3 * T * (R + Rhi) := by
            have hTR0 : 0 ≤ T * R :=
              Int.mul_nonneg (Int.le_of_lt hTpos) hRnonneg
            have hTRhi0 : 0 ≤ T * Rhi :=
              Int.mul_nonneg (Int.le_of_lt hTpos) hRhi_nonneg
            have h3 : 3 * T * (R + Rhi) = 3 * (T * R) + 3 * (T * Rhi) := by
              rw [Int.mul_add]
              ac_rfl
            rw [h3]
            omega
          omega
        omega
      have hprod : 0 ≤ (Rhi - R) * (3 * T * (R + Rhi) - (R * R + R * Rhi + Rhi * Rhi)) :=
        Int.mul_nonneg (by omega) hbracket
      have hle : R * R * (3 * T - R) ≤ Rhi * Rhi * (3 * T - Rhi) := by omega
      have hmax : Rhi * Rhi * (3 * T - Rhi) ≤
          max ((-Rlo) * (-Rlo) * (3 * T - Rlo))
              (Rhi * Rhi * (3 * T - Rhi)) := by
        -- max is one of the two; need a small helper
        exact Int.le_max_right _ _
      exact Int.le_trans hle hmax
    · have hRneg : R ≤ 0 := by omega
      let s := -R
      let S := -Rlo
      have hs0 : 0 ≤ s := by dsimp [s]; omega
      have hsS : s ≤ S := by dsimp [s, S]; omega
      have hS0 : 0 ≤ S := by dsimp [S]; omega
      have hsq : s * s ≤ S * S :=
        Int.mul_le_mul hsS hsS hs0 hS0
      have hlin : 3 * T + s ≤ 3 * T + S := by omega
      have h3T0 : 0 ≤ 3 * T + s := by omega
      have h3S0 : 0 ≤ 3 * T + S := by omega
      have hprod : s * s * (3 * T + s) ≤ S * S * (3 * T + S) := by
        have h1 : s * s * (3 * T + s) ≤ s * s * (3 * T + S) :=
          Int.mul_le_mul_of_nonneg_left hlin (Int.mul_nonneg hs0 hs0)
        have h2 : s * s * (3 * T + S) ≤ S * S * (3 * T + S) :=
          Int.mul_le_mul_of_nonneg_right hsq h3S0
        exact Int.le_trans h1 h2
      have hReq : R * R * (3 * T - R) = s * s * (3 * T + s) := by
        dsimp [s]
        rw [Int.neg_mul_neg]
        have : 3 * T - R = 3 * T + -R := by omega
        rw [this]
      have hSeq : (-Rlo) * (-Rlo) * (3 * T - Rlo) = S * S * (3 * T + S) := by
        dsimp [S]
        have : 3 * T - Rlo = 3 * T + -Rlo := by omega
        rw [this]
      have hle : R * R * (3 * T - R) ≤ (-Rlo) * (-Rlo) * (3 * T - Rlo) := by
        rw [hReq, hSeq]
        exact hprod
      exact Int.le_trans hle (Int.le_max_left _ _)
  have hIdealUpper : R * R * (3 * T - R) + Ebound ≤ Olo * P6 := by
    have hmax : max ((-Rlo) * (-Rlo) * (3 * T - Rlo))
        (Rhi * Rhi * (3 * T - Rhi)) ≤ Olo * P6 - Ebound := by
      apply Int.max_le.mpr
      constructor
      · have h := hOlo_neg
        omega
      · have h := hOlo_pos
        omega
    have hle : R * R * (3 * T - R) ≤
        max ((-Rlo) * (-Rlo) * (3 * T - Rlo))
          (Rhi * Rhi * (3 * T - Rhi)) := hfBound
    omega
  have hUpperR : (m * w * w - Tw) * P6 ≤ Ohi * P6 := by
    have hleft : (m * w * w - Tw) * P6 =
        m * w * w * P6 - Tw * P6 := by rw [Int.sub_mul]
    rw [hleft, hTw, hRwP6, hRw]
    have hEhi := hEbound.2
    have hIdealNonneg : 0 ≤ R * R * (3 * T - R) := by
      have hR2 : 0 ≤ R * R := by
        by_cases h : 0 ≤ R
        · exact Int.mul_nonneg h h
        · have hn : 0 ≤ -R := by omega
          have := Int.mul_nonneg hn hn
          rwa [Int.neg_mul_neg] at this
      have h3R : 0 ≤ 3 * T - R := by
        have hRleT : R ≤ Rhi := hRhi'
        have hRhiT : Rhi ≤ T := hRhi_leT
        omega
      exact Int.mul_nonneg hR2 h3R
    have hEhi' : 2 * m * z * (3 * T - X) * V + m * V * V ≤ Ohi * P6 :=
      Int.le_trans hEhi hOhi
    omega
  have hLowerR : (-Olo) * P6 ≤ (m * w * w - Tw) * P6 := by
    have hleft : (m * w * w - Tw) * P6 =
        m * w * w * P6 - Tw * P6 := by rw [Int.sub_mul]
    rw [hleft, hTw, hRwP6, hRw]
    have hRHS : 4 * T * T * T - R * R * (3 * T - R) +
          (2 * m * z * (3 * T - X) * V + m * V * V) - 4 * T * T * T =
        -(R * R * (3 * T - R)) +
          (2 * m * z * (3 * T - X) * V + m * V * V) := by omega
    rw [hRHS]
    have hnegO : (-Olo) * P6 = -(Olo * P6) := by rw [Int.neg_mul]
    rw [hnegO]
    have h1 : -(Olo * P6) ≤ -(R * R * (3 * T - R)) - Ebound := by omega
    have h2 : -(R * R * (3 * T - R)) - Ebound ≤
        -(R * R * (3 * T - R)) +
          (2 * m * z * (3 * T - X) * V + m * V * V) := by
      have hElo := hEbound.1
      omega
    exact Int.le_trans h1 h2
  have hUpper : m * w * w - Tw ≤ Ohi :=
    Int.le_of_mul_le_mul_right hUpperR hP6pos
  have hLower : -Olo ≤ m * w * w - Tw := by
    have hneg : (-Olo) * P6 = -(Olo * P6) := by rw [Int.neg_mul]
    -- hLowerR has (-Olo)*P6 on the left
    exact Int.le_of_mul_le_mul_right hLowerR hP6pos
  exact ⟨hLower, hUpper⟩


theorem rsqrtSeed31_interval_bound_tight (m L U : Int)
    (hmL : L ≤ m) (hmU : m ≤ U)
    (hm0 : 0 ≤ m) (hmP : m < pow2 32)
    (hLdom : pow2 30 ≤ L) (hUdom : U ≤ pow2 32)
    (hlo : 3 * pow2 92 ≤
      L * (pow2 32 + 0x1B1B1B1B -
        Int.fdiv (0xAAAAAAAA * U) (pow2 32)) *
        (pow2 32 + 0x1B1B1B1B -
        Int.fdiv (0xAAAAAAAA * U) (pow2 32)))
    (hhi : U * (pow2 32 + 0x1B1B1B1B -
        Int.fdiv (0xAAAAAAAA * L) (pow2 32)) *
        (pow2 32 + 0x1B1B1B1B -
        Int.fdiv (0xAAAAAAAA * L) (pow2 32)) ≤
      39 * pow2 89) :
    3 * pow2 92 ≤ m * rsqrtSeed31 m * rsqrtSeed31 m ∧
      m * rsqrtSeed31 m * rsqrtSeed31 m ≤ 39 * pow2 89 := by
  let P := pow2 32
  let C3 : Int := 0x1B1B1B1B
  let C4 : Int := 0xAAAAAAAA
  let z := rsqrtSeed31 m
  let zlo := P + C3 - Int.fdiv (C4 * U) P
  let zhi := P + C3 - Int.fdiv (C4 * L) P
  have hz := rsqrtSeed31_z_bounds hmL hmU hm0 hmP hLdom hUdom
  change zlo ≤ z ∧ z ≤ zhi ∧ 0 ≤ zlo ∧ 0 ≤ zhi at hz
  have hz0 : 0 ≤ z := Int.le_trans hz.2.2.1 hz.1
  have hL0 : 0 ≤ L := by
    have hp : (0 : Int) < pow2 30 := pow2_pos 30
    omega
  have hU0 : 0 ≤ U := by
    have hp : (0 : Int) < pow2 30 := pow2_pos 30
    omega
  have hzlo_sq : zlo * zlo ≤ z * z :=
    Int.mul_le_mul hz.1 hz.1 hz.2.2.1 hz0
  have hz_sq : z * z ≤ zhi * zhi :=
    Int.mul_le_mul hz.2.1 hz.2.1 hz0 hz.2.2.2
  have hzsq0 : 0 ≤ z * z := Int.mul_nonneg hz0 hz0
  have hlow1 : L * (zlo * zlo) ≤ L * (z * z) :=
    Int.mul_le_mul_of_nonneg_left hzlo_sq hL0
  have hlow2 : L * (z * z) ≤ m * (z * z) :=
    Int.mul_le_mul_of_nonneg_right hmL hzsq0
  have hlow : 3 * pow2 92 ≤ m * (z * z) := by
    have hlo' : 3 * pow2 92 ≤ L * (zlo * zlo) := by
      dsimp [P, C3, C4, zlo]
      simpa [Int.mul_assoc] using hlo
    omega
  have hup1 : m * (z * z) ≤ U * (z * z) :=
    Int.mul_le_mul_of_nonneg_right hmU hzsq0
  have hup2 : U * (z * z) ≤ U * (zhi * zhi) :=
    Int.mul_le_mul_of_nonneg_left hz_sq hU0
  have hup : m * (z * z) ≤ 39 * pow2 89 := by
    have hhi' : U * (zhi * zhi) ≤ 39 * pow2 89 := by
      dsimp [P, C3, C4, zhi]
      simpa [Int.mul_assoc] using hhi
    omega
  have hmz : m * z * z = m * (z * z) := by rw [Int.mul_assoc]
  constructor
  · rw [hmz]
    exact hlow
  · rw [hmz]
    exact hup


/-- Tighter upper seed certificate: `m*z^2 <= 39*2^89`. -/
theorem rsqrtSeed31_upper_tight {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    m * rsqrtSeed31 m * rsqrtSeed31 m ≤ 39 * pow2 89 := by
  have hpow30 : pow2 30 = (1073741824 : Int) := by decide
  have hpow32 : pow2 32 = (4294967296 : Int) := by decide
  by_cases h0 : m < 1098907648
  · exact (rsqrtSeed31_interval_bound_tight m 1073741824 1098907648
      (by omega) (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
  · have hL1 : 1098907648 ≤ m := by omega
    by_cases h1 : m < 1124073472
    · exact (rsqrtSeed31_interval_bound_tight m 1098907648 1124073472
        hL1 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
    · have hL2 : 1124073472 ≤ m := by omega
      by_cases h2 : m < 1149239296
      · exact (rsqrtSeed31_interval_bound_tight m 1124073472 1149239296
          hL2 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
      · have hL3 : 1149239296 ≤ m := by omega
        by_cases h3 : m < 1174405120
        · exact (rsqrtSeed31_interval_bound_tight m 1149239296 1174405120
            hL3 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
        · have hL4 : 1174405120 ≤ m := by omega
          by_cases h4 : m < 1199570944
          · exact (rsqrtSeed31_interval_bound_tight m 1174405120 1199570944
              hL4 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
          · have hL5 : 1199570944 ≤ m := by omega
            by_cases h5 : m < 1224736768
            · exact (rsqrtSeed31_interval_bound_tight m 1199570944 1224736768
                hL5 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
            · have hL6 : 1224736768 ≤ m := by omega
              by_cases h6 : m < 1249902592
              · exact (rsqrtSeed31_interval_bound_tight m 1224736768 1249902592
                  hL6 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
              · have hL7 : 1249902592 ≤ m := by omega
                by_cases h7 : m < 1275068416
                · exact (rsqrtSeed31_interval_bound_tight m 1249902592 1275068416
                    hL7 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                · have hL8 : 1275068416 ≤ m := by omega
                  by_cases h8 : m < 1300234240
                  · exact (rsqrtSeed31_interval_bound_tight m 1275068416 1300234240
                      hL8 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                  · have hL9 : 1300234240 ≤ m := by omega
                    by_cases h9 : m < 1325400064
                    · exact (rsqrtSeed31_interval_bound_tight m 1300234240 1325400064
                        hL9 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                    · have hL10 : 1325400064 ≤ m := by omega
                      by_cases h10 : m < 1350565888
                      · exact (rsqrtSeed31_interval_bound_tight m 1325400064 1350565888
                          hL10 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                      · have hL11 : 1350565888 ≤ m := by omega
                        by_cases h11 : m < 1375731712
                        · exact (rsqrtSeed31_interval_bound_tight m 1350565888 1375731712
                            hL11 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                        · have hL12 : 1375731712 ≤ m := by omega
                          by_cases h12 : m < 1400897536
                          · exact (rsqrtSeed31_interval_bound_tight m 1375731712 1400897536
                              hL12 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                          · have hL13 : 1400897536 ≤ m := by omega
                            by_cases h13 : m < 1426063360
                            · exact (rsqrtSeed31_interval_bound_tight m 1400897536 1426063360
                                hL13 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                            · have hL14 : 1426063360 ≤ m := by omega
                              by_cases h14 : m < 1451229184
                              · exact (rsqrtSeed31_interval_bound_tight m 1426063360 1451229184
                                  hL14 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                              · have hL15 : 1451229184 ≤ m := by omega
                                by_cases h15 : m < 1476395008
                                · exact (rsqrtSeed31_interval_bound_tight m 1451229184 1476395008
                                    hL15 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                · have hL16 : 1476395008 ≤ m := by omega
                                  by_cases h16 : m < 1501560832
                                  · exact (rsqrtSeed31_interval_bound_tight m 1476395008 1501560832
                                      hL16 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                  · have hL17 : 1501560832 ≤ m := by omega
                                    by_cases h17 : m < 1526726656
                                    · exact (rsqrtSeed31_interval_bound_tight m 1501560832 1526726656
                                        hL17 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                    · have hL18 : 1526726656 ≤ m := by omega
                                      by_cases h18 : m < 1551892480
                                      · exact (rsqrtSeed31_interval_bound_tight m 1526726656 1551892480
                                          hL18 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                      · have hL19 : 1551892480 ≤ m := by omega
                                        by_cases h19 : m < 1577058304
                                        · exact (rsqrtSeed31_interval_bound_tight m 1551892480 1577058304
                                            hL19 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                        · have hL20 : 1577058304 ≤ m := by omega
                                          by_cases h20 : m < 1602224128
                                          · exact (rsqrtSeed31_interval_bound_tight m 1577058304 1602224128
                                              hL20 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                          · have hL21 : 1602224128 ≤ m := by omega
                                            by_cases h21 : m < 1627389952
                                            · exact (rsqrtSeed31_interval_bound_tight m 1602224128 1627389952
                                                hL21 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                            · have hL22 : 1627389952 ≤ m := by omega
                                              by_cases h22 : m < 1652555776
                                              · exact (rsqrtSeed31_interval_bound_tight m 1627389952 1652555776
                                                  hL22 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                              · have hL23 : 1652555776 ≤ m := by omega
                                                by_cases h23 : m < 1677721600
                                                · exact (rsqrtSeed31_interval_bound_tight m 1652555776 1677721600
                                                    hL23 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                · have hL24 : 1677721600 ≤ m := by omega
                                                  by_cases h24 : m < 1702887424
                                                  · exact (rsqrtSeed31_interval_bound_tight m 1677721600 1702887424
                                                      hL24 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                  · have hL25 : 1702887424 ≤ m := by omega
                                                    by_cases h25 : m < 1728053248
                                                    · exact (rsqrtSeed31_interval_bound_tight m 1702887424 1728053248
                                                        hL25 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                    · have hL26 : 1728053248 ≤ m := by omega
                                                      by_cases h26 : m < 1753219072
                                                      · exact (rsqrtSeed31_interval_bound_tight m 1728053248 1753219072
                                                          hL26 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                      · have hL27 : 1753219072 ≤ m := by omega
                                                        by_cases h27 : m < 1778384896
                                                        · exact (rsqrtSeed31_interval_bound_tight m 1753219072 1778384896
                                                            hL27 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                        · have hL28 : 1778384896 ≤ m := by omega
                                                          by_cases h28 : m < 1803550720
                                                          · exact (rsqrtSeed31_interval_bound_tight m 1778384896 1803550720
                                                              hL28 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                          · have hL29 : 1803550720 ≤ m := by omega
                                                            by_cases h29 : m < 1828716544
                                                            · exact (rsqrtSeed31_interval_bound_tight m 1803550720 1828716544
                                                                hL29 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                            · have hL30 : 1828716544 ≤ m := by omega
                                                              by_cases h30 : m < 1853882368
                                                              · exact (rsqrtSeed31_interval_bound_tight m 1828716544 1853882368
                                                                  hL30 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                              · have hL31 : 1853882368 ≤ m := by omega
                                                                by_cases h31 : m < 1879048192
                                                                · exact (rsqrtSeed31_interval_bound_tight m 1853882368 1879048192
                                                                    hL31 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                · have hL32 : 1879048192 ≤ m := by omega
                                                                  by_cases h32 : m < 1904214016
                                                                  · exact (rsqrtSeed31_interval_bound_tight m 1879048192 1904214016
                                                                      hL32 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                  · have hL33 : 1904214016 ≤ m := by omega
                                                                    by_cases h33 : m < 1929379840
                                                                    · exact (rsqrtSeed31_interval_bound_tight m 1904214016 1929379840
                                                                        hL33 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                    · have hL34 : 1929379840 ≤ m := by omega
                                                                      by_cases h34 : m < 1954545664
                                                                      · exact (rsqrtSeed31_interval_bound_tight m 1929379840 1954545664
                                                                          hL34 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                      · have hL35 : 1954545664 ≤ m := by omega
                                                                        by_cases h35 : m < 1979711488
                                                                        · exact (rsqrtSeed31_interval_bound_tight m 1954545664 1979711488
                                                                            hL35 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                        · have hL36 : 1979711488 ≤ m := by omega
                                                                          by_cases h36 : m < 2004877312
                                                                          · exact (rsqrtSeed31_interval_bound_tight m 1979711488 2004877312
                                                                              hL36 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                          · have hL37 : 2004877312 ≤ m := by omega
                                                                            by_cases h37 : m < 2030043136
                                                                            · exact (rsqrtSeed31_interval_bound_tight m 2004877312 2030043136
                                                                                hL37 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                            · have hL38 : 2030043136 ≤ m := by omega
                                                                              by_cases h38 : m < 2055208960
                                                                              · exact (rsqrtSeed31_interval_bound_tight m 2030043136 2055208960
                                                                                  hL38 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                              · have hL39 : 2055208960 ≤ m := by omega
                                                                                by_cases h39 : m < 2080374784
                                                                                · exact (rsqrtSeed31_interval_bound_tight m 2055208960 2080374784
                                                                                    hL39 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                · have hL40 : 2080374784 ≤ m := by omega
                                                                                  by_cases h40 : m < 2105540608
                                                                                  · exact (rsqrtSeed31_interval_bound_tight m 2080374784 2105540608
                                                                                      hL40 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                  · have hL41 : 2105540608 ≤ m := by omega
                                                                                    by_cases h41 : m < 2130706432
                                                                                    · exact (rsqrtSeed31_interval_bound_tight m 2105540608 2130706432
                                                                                        hL41 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                    · have hL42 : 2130706432 ≤ m := by omega
                                                                                      by_cases h42 : m < 2155872256
                                                                                      · exact (rsqrtSeed31_interval_bound_tight m 2130706432 2155872256
                                                                                          hL42 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                      · have hL43 : 2155872256 ≤ m := by omega
                                                                                        by_cases h43 : m < 2181038080
                                                                                        · exact (rsqrtSeed31_interval_bound_tight m 2155872256 2181038080
                                                                                            hL43 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                        · have hL44 : 2181038080 ≤ m := by omega
                                                                                          by_cases h44 : m < 2206203904
                                                                                          · exact (rsqrtSeed31_interval_bound_tight m 2181038080 2206203904
                                                                                              hL44 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                          · have hL45 : 2206203904 ≤ m := by omega
                                                                                            by_cases h45 : m < 2231369728
                                                                                            · exact (rsqrtSeed31_interval_bound_tight m 2206203904 2231369728
                                                                                                hL45 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                            · have hL46 : 2231369728 ≤ m := by omega
                                                                                              by_cases h46 : m < 2256535552
                                                                                              · exact (rsqrtSeed31_interval_bound_tight m 2231369728 2256535552
                                                                                                  hL46 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                              · have hL47 : 2256535552 ≤ m := by omega
                                                                                                by_cases h47 : m < 2281701376
                                                                                                · exact (rsqrtSeed31_interval_bound_tight m 2256535552 2281701376
                                                                                                    hL47 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                · have hL48 : 2281701376 ≤ m := by omega
                                                                                                  by_cases h48 : m < 2306867200
                                                                                                  · exact (rsqrtSeed31_interval_bound_tight m 2281701376 2306867200
                                                                                                      hL48 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                  · have hL49 : 2306867200 ≤ m := by omega
                                                                                                    by_cases h49 : m < 2332033024
                                                                                                    · exact (rsqrtSeed31_interval_bound_tight m 2306867200 2332033024
                                                                                                        hL49 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                    · have hL50 : 2332033024 ≤ m := by omega
                                                                                                      by_cases h50 : m < 2357198848
                                                                                                      · exact (rsqrtSeed31_interval_bound_tight m 2332033024 2357198848
                                                                                                          hL50 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                      · have hL51 : 2357198848 ≤ m := by omega
                                                                                                        by_cases h51 : m < 2382364672
                                                                                                        · exact (rsqrtSeed31_interval_bound_tight m 2357198848 2382364672
                                                                                                            hL51 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                        · have hL52 : 2382364672 ≤ m := by omega
                                                                                                          by_cases h52 : m < 2407530496
                                                                                                          · exact (rsqrtSeed31_interval_bound_tight m 2382364672 2407530496
                                                                                                              hL52 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                          · have hL53 : 2407530496 ≤ m := by omega
                                                                                                            by_cases h53 : m < 2432696320
                                                                                                            · exact (rsqrtSeed31_interval_bound_tight m 2407530496 2432696320
                                                                                                                hL53 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                            · have hL54 : 2432696320 ≤ m := by omega
                                                                                                              by_cases h54 : m < 2457862144
                                                                                                              · exact (rsqrtSeed31_interval_bound_tight m 2432696320 2457862144
                                                                                                                  hL54 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                              · have hL55 : 2457862144 ≤ m := by omega
                                                                                                                by_cases h55 : m < 2483027968
                                                                                                                · exact (rsqrtSeed31_interval_bound_tight m 2457862144 2483027968
                                                                                                                    hL55 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                · have hL56 : 2483027968 ≤ m := by omega
                                                                                                                  by_cases h56 : m < 2508193792
                                                                                                                  · exact (rsqrtSeed31_interval_bound_tight m 2483027968 2508193792
                                                                                                                      hL56 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                  · have hL57 : 2508193792 ≤ m := by omega
                                                                                                                    by_cases h57 : m < 2533359616
                                                                                                                    · exact (rsqrtSeed31_interval_bound_tight m 2508193792 2533359616
                                                                                                                        hL57 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                    · have hL58 : 2533359616 ≤ m := by omega
                                                                                                                      by_cases h58 : m < 2558525440
                                                                                                                      · exact (rsqrtSeed31_interval_bound_tight m 2533359616 2558525440
                                                                                                                          hL58 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                      · have hL59 : 2558525440 ≤ m := by omega
                                                                                                                        by_cases h59 : m < 2583691264
                                                                                                                        · exact (rsqrtSeed31_interval_bound_tight m 2558525440 2583691264
                                                                                                                            hL59 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                        · have hL60 : 2583691264 ≤ m := by omega
                                                                                                                          by_cases h60 : m < 2608857088
                                                                                                                          · exact (rsqrtSeed31_interval_bound_tight m 2583691264 2608857088
                                                                                                                              hL60 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                          · have hL61 : 2608857088 ≤ m := by omega
                                                                                                                            by_cases h61 : m < 2634022912
                                                                                                                            · exact (rsqrtSeed31_interval_bound_tight m 2608857088 2634022912
                                                                                                                                hL61 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                            · have hL62 : 2634022912 ≤ m := by omega
                                                                                                                              by_cases h62 : m < 2659188736
                                                                                                                              · exact (rsqrtSeed31_interval_bound_tight m 2634022912 2659188736
                                                                                                                                  hL62 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                              · have hL63 : 2659188736 ≤ m := by omega
                                                                                                                                by_cases h63 : m < 2684354560
                                                                                                                                · exact (rsqrtSeed31_interval_bound_tight m 2659188736 2684354560
                                                                                                                                    hL63 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                · have hL64 : 2684354560 ≤ m := by omega
                                                                                                                                  by_cases h64 : m < 2709520384
                                                                                                                                  · exact (rsqrtSeed31_interval_bound_tight m 2684354560 2709520384
                                                                                                                                      hL64 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                  · have hL65 : 2709520384 ≤ m := by omega
                                                                                                                                    by_cases h65 : m < 2734686208
                                                                                                                                    · exact (rsqrtSeed31_interval_bound_tight m 2709520384 2734686208
                                                                                                                                        hL65 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                    · have hL66 : 2734686208 ≤ m := by omega
                                                                                                                                      by_cases h66 : m < 2759852032
                                                                                                                                      · exact (rsqrtSeed31_interval_bound_tight m 2734686208 2759852032
                                                                                                                                          hL66 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                      · have hL67 : 2759852032 ≤ m := by omega
                                                                                                                                        by_cases h67 : m < 2785017856
                                                                                                                                        · exact (rsqrtSeed31_interval_bound_tight m 2759852032 2785017856
                                                                                                                                            hL67 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                        · have hL68 : 2785017856 ≤ m := by omega
                                                                                                                                          by_cases h68 : m < 2810183680
                                                                                                                                          · exact (rsqrtSeed31_interval_bound_tight m 2785017856 2810183680
                                                                                                                                              hL68 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                          · have hL69 : 2810183680 ≤ m := by omega
                                                                                                                                            by_cases h69 : m < 2835349504
                                                                                                                                            · exact (rsqrtSeed31_interval_bound_tight m 2810183680 2835349504
                                                                                                                                                hL69 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                            · have hL70 : 2835349504 ≤ m := by omega
                                                                                                                                              by_cases h70 : m < 2860515328
                                                                                                                                              · exact (rsqrtSeed31_interval_bound_tight m 2835349504 2860515328
                                                                                                                                                  hL70 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                              · have hL71 : 2860515328 ≤ m := by omega
                                                                                                                                                by_cases h71 : m < 2885681152
                                                                                                                                                · exact (rsqrtSeed31_interval_bound_tight m 2860515328 2885681152
                                                                                                                                                    hL71 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                · have hL72 : 2885681152 ≤ m := by omega
                                                                                                                                                  by_cases h72 : m < 2910846976
                                                                                                                                                  · exact (rsqrtSeed31_interval_bound_tight m 2885681152 2910846976
                                                                                                                                                      hL72 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                  · have hL73 : 2910846976 ≤ m := by omega
                                                                                                                                                    by_cases h73 : m < 2936012800
                                                                                                                                                    · exact (rsqrtSeed31_interval_bound_tight m 2910846976 2936012800
                                                                                                                                                        hL73 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                    · have hL74 : 2936012800 ≤ m := by omega
                                                                                                                                                      by_cases h74 : m < 2961178624
                                                                                                                                                      · exact (rsqrtSeed31_interval_bound_tight m 2936012800 2961178624
                                                                                                                                                          hL74 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                      · have hL75 : 2961178624 ≤ m := by omega
                                                                                                                                                        by_cases h75 : m < 2986344448
                                                                                                                                                        · exact (rsqrtSeed31_interval_bound_tight m 2961178624 2986344448
                                                                                                                                                            hL75 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                        · have hL76 : 2986344448 ≤ m := by omega
                                                                                                                                                          by_cases h76 : m < 3011510272
                                                                                                                                                          · exact (rsqrtSeed31_interval_bound_tight m 2986344448 3011510272
                                                                                                                                                              hL76 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                          · have hL77 : 3011510272 ≤ m := by omega
                                                                                                                                                            by_cases h77 : m < 3036676096
                                                                                                                                                            · exact (rsqrtSeed31_interval_bound_tight m 3011510272 3036676096
                                                                                                                                                                hL77 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                            · have hL78 : 3036676096 ≤ m := by omega
                                                                                                                                                              by_cases h78 : m < 3061841920
                                                                                                                                                              · exact (rsqrtSeed31_interval_bound_tight m 3036676096 3061841920
                                                                                                                                                                  hL78 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                              · have hL79 : 3061841920 ≤ m := by omega
                                                                                                                                                                by_cases h79 : m < 3087007744
                                                                                                                                                                · exact (rsqrtSeed31_interval_bound_tight m 3061841920 3087007744
                                                                                                                                                                    hL79 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                · have hL80 : 3087007744 ≤ m := by omega
                                                                                                                                                                  by_cases h80 : m < 3112173568
                                                                                                                                                                  · exact (rsqrtSeed31_interval_bound_tight m 3087007744 3112173568
                                                                                                                                                                      hL80 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                  · have hL81 : 3112173568 ≤ m := by omega
                                                                                                                                                                    by_cases h81 : m < 3137339392
                                                                                                                                                                    · exact (rsqrtSeed31_interval_bound_tight m 3112173568 3137339392
                                                                                                                                                                        hL81 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                    · have hL82 : 3137339392 ≤ m := by omega
                                                                                                                                                                      by_cases h82 : m < 3162505216
                                                                                                                                                                      · exact (rsqrtSeed31_interval_bound_tight m 3137339392 3162505216
                                                                                                                                                                          hL82 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                      · have hL83 : 3162505216 ≤ m := by omega
                                                                                                                                                                        by_cases h83 : m < 3187671040
                                                                                                                                                                        · exact (rsqrtSeed31_interval_bound_tight m 3162505216 3187671040
                                                                                                                                                                            hL83 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                        · have hL84 : 3187671040 ≤ m := by omega
                                                                                                                                                                          by_cases h84 : m < 3212836864
                                                                                                                                                                          · exact (rsqrtSeed31_interval_bound_tight m 3187671040 3212836864
                                                                                                                                                                              hL84 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                          · have hL85 : 3212836864 ≤ m := by omega
                                                                                                                                                                            by_cases h85 : m < 3238002688
                                                                                                                                                                            · exact (rsqrtSeed31_interval_bound_tight m 3212836864 3238002688
                                                                                                                                                                                hL85 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                            · have hL86 : 3238002688 ≤ m := by omega
                                                                                                                                                                              by_cases h86 : m < 3263168512
                                                                                                                                                                              · exact (rsqrtSeed31_interval_bound_tight m 3238002688 3263168512
                                                                                                                                                                                  hL86 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                              · have hL87 : 3263168512 ≤ m := by omega
                                                                                                                                                                                by_cases h87 : m < 3288334336
                                                                                                                                                                                · exact (rsqrtSeed31_interval_bound_tight m 3263168512 3288334336
                                                                                                                                                                                    hL87 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                · have hL88 : 3288334336 ≤ m := by omega
                                                                                                                                                                                  by_cases h88 : m < 3313500160
                                                                                                                                                                                  · exact (rsqrtSeed31_interval_bound_tight m 3288334336 3313500160
                                                                                                                                                                                      hL88 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                  · have hL89 : 3313500160 ≤ m := by omega
                                                                                                                                                                                    by_cases h89 : m < 3338665984
                                                                                                                                                                                    · exact (rsqrtSeed31_interval_bound_tight m 3313500160 3338665984
                                                                                                                                                                                        hL89 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                    · have hL90 : 3338665984 ≤ m := by omega
                                                                                                                                                                                      by_cases h90 : m < 3363831808
                                                                                                                                                                                      · exact (rsqrtSeed31_interval_bound_tight m 3338665984 3363831808
                                                                                                                                                                                          hL90 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                      · have hL91 : 3363831808 ≤ m := by omega
                                                                                                                                                                                        by_cases h91 : m < 3388997632
                                                                                                                                                                                        · exact (rsqrtSeed31_interval_bound_tight m 3363831808 3388997632
                                                                                                                                                                                            hL91 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                        · have hL92 : 3388997632 ≤ m := by omega
                                                                                                                                                                                          by_cases h92 : m < 3414163456
                                                                                                                                                                                          · exact (rsqrtSeed31_interval_bound_tight m 3388997632 3414163456
                                                                                                                                                                                              hL92 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                          · have hL93 : 3414163456 ≤ m := by omega
                                                                                                                                                                                            by_cases h93 : m < 3439329280
                                                                                                                                                                                            · exact (rsqrtSeed31_interval_bound_tight m 3414163456 3439329280
                                                                                                                                                                                                hL93 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                            · have hL94 : 3439329280 ≤ m := by omega
                                                                                                                                                                                              by_cases h94 : m < 3464495104
                                                                                                                                                                                              · exact (rsqrtSeed31_interval_bound_tight m 3439329280 3464495104
                                                                                                                                                                                                  hL94 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                              · have hL95 : 3464495104 ≤ m := by omega
                                                                                                                                                                                                by_cases h95 : m < 3489660928
                                                                                                                                                                                                · exact (rsqrtSeed31_interval_bound_tight m 3464495104 3489660928
                                                                                                                                                                                                    hL95 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                · have hL96 : 3489660928 ≤ m := by omega
                                                                                                                                                                                                  by_cases h96 : m < 3514826752
                                                                                                                                                                                                  · exact (rsqrtSeed31_interval_bound_tight m 3489660928 3514826752
                                                                                                                                                                                                      hL96 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                  · have hL97 : 3514826752 ≤ m := by omega
                                                                                                                                                                                                    by_cases h97 : m < 3539992576
                                                                                                                                                                                                    · exact (rsqrtSeed31_interval_bound_tight m 3514826752 3539992576
                                                                                                                                                                                                        hL97 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                    · have hL98 : 3539992576 ≤ m := by omega
                                                                                                                                                                                                      by_cases h98 : m < 3565158400
                                                                                                                                                                                                      · exact (rsqrtSeed31_interval_bound_tight m 3539992576 3565158400
                                                                                                                                                                                                          hL98 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                      · have hL99 : 3565158400 ≤ m := by omega
                                                                                                                                                                                                        by_cases h99 : m < 3590324224
                                                                                                                                                                                                        · exact (rsqrtSeed31_interval_bound_tight m 3565158400 3590324224
                                                                                                                                                                                                            hL99 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                        · have hL100 : 3590324224 ≤ m := by omega
                                                                                                                                                                                                          by_cases h100 : m < 3615490048
                                                                                                                                                                                                          · exact (rsqrtSeed31_interval_bound_tight m 3590324224 3615490048
                                                                                                                                                                                                              hL100 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                          · have hL101 : 3615490048 ≤ m := by omega
                                                                                                                                                                                                            by_cases h101 : m < 3640655872
                                                                                                                                                                                                            · exact (rsqrtSeed31_interval_bound_tight m 3615490048 3640655872
                                                                                                                                                                                                                hL101 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                            · have hL102 : 3640655872 ≤ m := by omega
                                                                                                                                                                                                              by_cases h102 : m < 3665821696
                                                                                                                                                                                                              · exact (rsqrtSeed31_interval_bound_tight m 3640655872 3665821696
                                                                                                                                                                                                                  hL102 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                              · have hL103 : 3665821696 ≤ m := by omega
                                                                                                                                                                                                                by_cases h103 : m < 3690987520
                                                                                                                                                                                                                · exact (rsqrtSeed31_interval_bound_tight m 3665821696 3690987520
                                                                                                                                                                                                                    hL103 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                · have hL104 : 3690987520 ≤ m := by omega
                                                                                                                                                                                                                  by_cases h104 : m < 3716153344
                                                                                                                                                                                                                  · exact (rsqrtSeed31_interval_bound_tight m 3690987520 3716153344
                                                                                                                                                                                                                      hL104 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                  · have hL105 : 3716153344 ≤ m := by omega
                                                                                                                                                                                                                    by_cases h105 : m < 3741319168
                                                                                                                                                                                                                    · exact (rsqrtSeed31_interval_bound_tight m 3716153344 3741319168
                                                                                                                                                                                                                        hL105 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                    · have hL106 : 3741319168 ≤ m := by omega
                                                                                                                                                                                                                      by_cases h106 : m < 3766484992
                                                                                                                                                                                                                      · exact (rsqrtSeed31_interval_bound_tight m 3741319168 3766484992
                                                                                                                                                                                                                          hL106 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                      · have hL107 : 3766484992 ≤ m := by omega
                                                                                                                                                                                                                        by_cases h107 : m < 3791650816
                                                                                                                                                                                                                        · exact (rsqrtSeed31_interval_bound_tight m 3766484992 3791650816
                                                                                                                                                                                                                            hL107 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                        · have hL108 : 3791650816 ≤ m := by omega
                                                                                                                                                                                                                          by_cases h108 : m < 3816816640
                                                                                                                                                                                                                          · exact (rsqrtSeed31_interval_bound_tight m 3791650816 3816816640
                                                                                                                                                                                                                              hL108 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                          · have hL109 : 3816816640 ≤ m := by omega
                                                                                                                                                                                                                            by_cases h109 : m < 3841982464
                                                                                                                                                                                                                            · exact (rsqrtSeed31_interval_bound_tight m 3816816640 3841982464
                                                                                                                                                                                                                                hL109 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                            · have hL110 : 3841982464 ≤ m := by omega
                                                                                                                                                                                                                              by_cases h110 : m < 3867148288
                                                                                                                                                                                                                              · exact (rsqrtSeed31_interval_bound_tight m 3841982464 3867148288
                                                                                                                                                                                                                                  hL110 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                              · have hL111 : 3867148288 ≤ m := by omega
                                                                                                                                                                                                                                by_cases h111 : m < 3892314112
                                                                                                                                                                                                                                · exact (rsqrtSeed31_interval_bound_tight m 3867148288 3892314112
                                                                                                                                                                                                                                    hL111 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                · have hL112 : 3892314112 ≤ m := by omega
                                                                                                                                                                                                                                  by_cases h112 : m < 3917479936
                                                                                                                                                                                                                                  · exact (rsqrtSeed31_interval_bound_tight m 3892314112 3917479936
                                                                                                                                                                                                                                      hL112 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                  · have hL113 : 3917479936 ≤ m := by omega
                                                                                                                                                                                                                                    by_cases h113 : m < 3942645760
                                                                                                                                                                                                                                    · exact (rsqrtSeed31_interval_bound_tight m 3917479936 3942645760
                                                                                                                                                                                                                                        hL113 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                    · have hL114 : 3942645760 ≤ m := by omega
                                                                                                                                                                                                                                      by_cases h114 : m < 3967811584
                                                                                                                                                                                                                                      · exact (rsqrtSeed31_interval_bound_tight m 3942645760 3967811584
                                                                                                                                                                                                                                          hL114 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                      · have hL115 : 3967811584 ≤ m := by omega
                                                                                                                                                                                                                                        by_cases h115 : m < 3992977408
                                                                                                                                                                                                                                        · exact (rsqrtSeed31_interval_bound_tight m 3967811584 3992977408
                                                                                                                                                                                                                                            hL115 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                        · have hL116 : 3992977408 ≤ m := by omega
                                                                                                                                                                                                                                          by_cases h116 : m < 4018143232
                                                                                                                                                                                                                                          · exact (rsqrtSeed31_interval_bound_tight m 3992977408 4018143232
                                                                                                                                                                                                                                              hL116 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                          · have hL117 : 4018143232 ≤ m := by omega
                                                                                                                                                                                                                                            by_cases h117 : m < 4043309056
                                                                                                                                                                                                                                            · exact (rsqrtSeed31_interval_bound_tight m 4018143232 4043309056
                                                                                                                                                                                                                                                hL117 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                            · have hL118 : 4043309056 ≤ m := by omega
                                                                                                                                                                                                                                              by_cases h118 : m < 4068474880
                                                                                                                                                                                                                                              · exact (rsqrtSeed31_interval_bound_tight m 4043309056 4068474880
                                                                                                                                                                                                                                                  hL118 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                              · have hL119 : 4068474880 ≤ m := by omega
                                                                                                                                                                                                                                                by_cases h119 : m < 4093640704
                                                                                                                                                                                                                                                · exact (rsqrtSeed31_interval_bound_tight m 4068474880 4093640704
                                                                                                                                                                                                                                                    hL119 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                                · have hL120 : 4093640704 ≤ m := by omega
                                                                                                                                                                                                                                                  by_cases h120 : m < 4118806528
                                                                                                                                                                                                                                                  · exact (rsqrtSeed31_interval_bound_tight m 4093640704 4118806528
                                                                                                                                                                                                                                                      hL120 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                                  · have hL121 : 4118806528 ≤ m := by omega
                                                                                                                                                                                                                                                    by_cases h121 : m < 4143972352
                                                                                                                                                                                                                                                    · exact (rsqrtSeed31_interval_bound_tight m 4118806528 4143972352
                                                                                                                                                                                                                                                        hL121 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                                    · have hL122 : 4143972352 ≤ m := by omega
                                                                                                                                                                                                                                                      by_cases h122 : m < 4169138176
                                                                                                                                                                                                                                                      · exact (rsqrtSeed31_interval_bound_tight m 4143972352 4169138176
                                                                                                                                                                                                                                                          hL122 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                                      · have hL123 : 4169138176 ≤ m := by omega
                                                                                                                                                                                                                                                        by_cases h123 : m < 4194304000
                                                                                                                                                                                                                                                        · exact (rsqrtSeed31_interval_bound_tight m 4169138176 4194304000
                                                                                                                                                                                                                                                            hL123 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                                        · have hL124 : 4194304000 ≤ m := by omega
                                                                                                                                                                                                                                                          by_cases h124 : m < 4219469824
                                                                                                                                                                                                                                                          · exact (rsqrtSeed31_interval_bound_tight m 4194304000 4219469824
                                                                                                                                                                                                                                                              hL124 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                                          · have hL125 : 4219469824 ≤ m := by omega
                                                                                                                                                                                                                                                            by_cases h125 : m < 4244635648
                                                                                                                                                                                                                                                            · exact (rsqrtSeed31_interval_bound_tight m 4219469824 4244635648
                                                                                                                                                                                                                                                                hL125 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                                            · have hL126 : 4244635648 ≤ m := by omega
                                                                                                                                                                                                                                                              by_cases h126 : m < 4269801472
                                                                                                                                                                                                                                                              · exact (rsqrtSeed31_interval_bound_tight m 4244635648 4269801472
                                                                                                                                                                                                                                                                  hL126 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2
                                                                                                                                                                                                                                                              · have hL127 : 4269801472 ≤ m := by omega
                                                                                                                                                                                                                                                                exact (rsqrtSeed31_interval_bound_tight m 4269801472 4294967296
                                                                                                                                                                                                                                                                  hL127 (by omega) hm0 hmP (by decide) (by decide) (by decide) (by decide)).2

end FixedPoint

namespace FixedPoint

theorem mulhi32_decomp (a b : Int)
    (ha0 : 0 ≤ a) (ha : a < pow2 32)
    (hb0 : 0 ≤ b) (hb : b < pow2 32) :
    let q := mulhi32 a b
    let r := Int.fmod (a * b) (pow2 32)
    q * pow2 32 + r = a * b ∧ 0 ≤ r ∧ r < pow2 32 := by
  intro q r
  have hP : 0 < pow2 32 := pow2_pos 32
  have h1 : a * b ≤ a * pow2 32 :=
    Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hb) ha0
  have h2 : a * pow2 32 < pow2 32 * pow2 32 :=
    Int.mul_lt_mul_of_pos_right ha hP
  have hprodlt : a * b < pow2 32 * pow2 32 := Int.lt_of_le_of_lt h1 h2
  have hq := fdiv_bounds_aux (n := a * b) (P := pow2 32) hP
    (Int.mul_nonneg ha0 hb0) hprodlt
  have hqeq : u32 (Int.fdiv (a * b) (pow2 32)) =
      Int.fdiv (a * b) (pow2 32) := Int.emod_eq_of_lt hq.1 hq.2
  have hqdef : q = Int.fdiv (a * b) (pow2 32) := by
    dsimp [q, mulhi32]
    exact hqeq
  have hmod := Int.fdiv_mul_add_fmod (a * b) (pow2 32)
  have hr0 := Int.fmod_nonneg_of_pos (a * b) hP
  have hrP := Int.fmod_lt_of_pos (a * b) hP
  refine ⟨?_, hr0, hrP⟩
  rw [hqdef]
  dsimp [r]
  omega

theorem sub32_eq_of_nonneg_lt {a b : Int}
    (h0 : 0 ≤ a - b) (hP : a - b < pow2 32) :
    sub32 a b = a - b := by
  dsimp [sub32, u32]
  exact Int.emod_eq_of_lt h0 hP

/-- Compiled one-step wrapper: the three `mulhi32`/`sub32` words of one
    32-bit Newton step inherit the generic residual transfer once the
    subtraction does not wrap. -/
theorem rsqrtStep32_compiled_bound
    {m z T Tw C Rlo Rhi Olo Ohi : Int}
    (hTpos : 0 < T)
    (hm0 : 0 ≤ m) (hmP : m < pow2 32)
    (hz0 : 0 ≤ z) (hzP : z < pow2 32)
    (hC_lt : C < pow2 32)
    (hRlo : Rlo ≤ m * z * z - T)
    (hRhi : m * z * z - T ≤ Rhi)
    (hC : C * pow2 64 = 3 * T)
    (hTw : Tw * pow2 192 = 4 * T * T * T)
    (hRlo_le0 : Rlo ≤ 0)
    (hRhi_leT : Rhi ≤ T)
    (hOlo_neg :
      (-Rlo) * (-Rlo) * (3 * T - Rlo) +
          (4 * pow2 160 * (2 * T - Rlo) + 4 * pow2 32 * pow2 192) ≤
        Olo * pow2 192)
    (hOlo_pos :
      Rhi * Rhi * (3 * T - Rhi) +
          (4 * pow2 160 * (2 * T - Rlo) + 4 * pow2 32 * pow2 192) ≤
        Olo * pow2 192)
    (hOhi :
      4 * pow2 160 * (2 * T - Rlo) + 4 * pow2 32 * pow2 192 ≤
        Ohi * pow2 192)
    (hbC : mulhi32 (mulhi32 m z) z ≤ C) :
    let w := mulhi32 z (sub32 C (mulhi32 (mulhi32 m z) z));
    -Olo ≤ m * w * w - Tw ∧ m * w * w - Tw ≤ Ohi := by
  intro w
  let a := mulhi32 m z
  let b := mulhi32 a z
  let f := sub32 C b
  let ra := Int.fmod (m * z) (pow2 32)
  let rb := Int.fmod (a * z) (pow2 32)
  let rw := Int.fmod (z * f) (pow2 32)
  have ha_b : 0 ≤ a ∧ a < pow2 32 := by
    dsimp [a, mulhi32]
    exact u32_bounds _
  have hb_b : 0 ≤ b ∧ b < pow2 32 := by
    dsimp [b, mulhi32]
    exact u32_bounds _
  have hbC' : b ≤ C := hbC
  have hf_eq : f = C - b := by
    dsimp [f]
    exact sub32_eq_of_nonneg_lt (by omega) (by omega)
  have hf0 : 0 ≤ f := by omega
  have hfP : f < pow2 32 := by omega
  have hw_b : 0 ≤ w ∧ w < pow2 32 := by
    dsimp [w, mulhi32]
    exact u32_bounds _
  have ha_dec := mulhi32_decomp m z hm0 hmP hz0 hzP
  change a * pow2 32 + ra = m * z ∧
    0 ≤ ra ∧ ra < pow2 32 at ha_dec
  have hb_dec := mulhi32_decomp a z ha_b.1 ha_b.2 hz0 hzP
  change b * pow2 32 + rb = a * z ∧
    0 ≤ rb ∧ rb < pow2 32 at hb_dec
  have hw_dec := mulhi32_decomp z f hz0 hzP hf0 hfP
  change w * pow2 32 + rw = z * f ∧
    0 ≤ rw ∧ rw < pow2 32 at hw_dec
  have hfw : w * pow2 32 + rw = z * (C - b) := by
    rw [← hf_eq]
    exact hw_dec.1
  exact rsqrtStep32_residual_bound hTpos hm0 hmP hz0 hzP hb_b.1 hb_b.2
    hw_b.1 hw_b.2 ha_dec.2.1 ha_dec.2.2 hb_dec.2.1 hb_dec.2.2
    hw_dec.2.1 hw_dec.2.2 ha_dec.1 hb_dec.1 hfw hRlo hRhi hC hTw
    hRlo_le0 hRhi_leT hOlo_neg hOlo_pos hOhi

end FixedPoint

namespace FixedPoint

def rsqrt32A1 (m : Int) : Int := mulhi32 m (rsqrtSeed31 m)
def rsqrt32B1 (m : Int) : Int := mulhi32 (rsqrt32A1 m) (rsqrtSeed31 m)
def rsqrt32F1 (m : Int) : Int := sub32 0xC0000000 (rsqrt32B1 m)
def rsqrt32Z1 (m : Int) : Int := mulhi32 (rsqrtSeed31 m) (rsqrt32F1 m)

def rsqrt32A2 (m : Int) : Int := mulhi32 m (rsqrt32Z1 m)
def rsqrt32B2 (m : Int) : Int := mulhi32 (rsqrt32A2 m) (rsqrt32Z1 m)
def rsqrt32F2 (m : Int) : Int := sub32 0x30000000 (rsqrt32B2 m)
def rsqrt32W2 (m : Int) : Int := mulhi32 (rsqrt32Z1 m) (rsqrt32F2 m)
def rsqrt32Z2 (m : Int) : Int := u32 (rsqrt32W2 m * 16)

def rsqrt32A3 (m : Int) : Int := mulhi32 m (rsqrt32Z2 m)
def rsqrt32B3 (m : Int) : Int := mulhi32 (rsqrt32A3 m) (rsqrt32Z2 m)
def rsqrt32F3 (m : Int) : Int := sub32 0xC0000000 (rsqrt32B3 m)
def rsqrt32W3 (m : Int) : Int := mulhi32 (rsqrt32Z2 m) (rsqrt32F3 m)
def rsqrt32Z3 (m : Int) : Int := u32 (rsqrt32W3 m * 2)

theorem rsqrtStage32_eq_z3 (m : Int) :
    rsqrtStage32 m = rsqrt32Z3 m := by
  dsimp [rsqrtStage32, rsqrt32Z3, rsqrt32W3, rsqrt32F3, rsqrt32B3,
    rsqrt32A3, rsqrt32Z2, rsqrt32W2, rsqrt32F2, rsqrt32B2, rsqrt32A2,
    rsqrt32Z1, rsqrt32F1, rsqrt32B1, rsqrt32A1]

theorem rsqrt32_bP2_le {m z : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32)
    (hz0 : 0 ≤ z) (hzP : z < pow2 32) :
    let a := mulhi32 m z
    let b := mulhi32 a z
    b * pow2 64 ≤ m * z * z := by
  intro a b
  have ha_b : 0 ≤ a ∧ a < pow2 32 := by
    dsimp [a, mulhi32]
    exact u32_bounds _
  have hPpos : 0 < pow2 32 := pow2_pos 32
  have hP2 : pow2 32 * pow2 32 = pow2 64 := by rw [pow2_mul_pow2 32 32]
  have ha := mulhi32_decomp m z hm0 hmP hz0 hzP
  change a * pow2 32 + Int.fmod (m * z) (pow2 32) = m * z ∧
    0 ≤ Int.fmod (m * z) (pow2 32) ∧
    Int.fmod (m * z) (pow2 32) < pow2 32 at ha
  have hb := mulhi32_decomp a z ha_b.1 ha_b.2 hz0 hzP
  change b * pow2 32 + Int.fmod (a * z) (pow2 32) = a * z ∧
    0 ≤ Int.fmod (a * z) (pow2 32) ∧
    Int.fmod (a * z) (pow2 32) < pow2 32 at hb
  have haP : a * pow2 32 ≤ m * z := by omega
  have hbP : b * pow2 32 ≤ a * z := by omega
  have h1 : b * pow2 32 * pow2 32 ≤ a * z * pow2 32 :=
    Int.mul_le_mul_of_nonneg_right hbP (Int.le_of_lt hPpos)
  have h2 : a * z * pow2 32 = (a * pow2 32) * z := by ac_rfl
  have h3 : (a * pow2 32) * z ≤ (m * z) * z :=
    Int.mul_le_mul_of_nonneg_right haP hz0
  have h4 : b * pow2 64 = b * pow2 32 * pow2 32 := by
    rw [← hP2]
    ac_rfl
  have h5 : (m * z) * z = m * z * z := by ac_rfl
  rw [h4, h5]
  exact Int.le_trans h1 (by rw [h2]; exact h3)

end FixedPoint

namespace FixedPoint

theorem rsqrt32_step1_bound {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    (-(210557029060828516220665856)) ≤
        m * rsqrt32Z1 m * rsqrt32Z1 m - pow2 92 ∧
      m * rsqrt32Z1 m * rsqrt32Z1 m - pow2 92 ≤ pow2 66 := by
  have hz_b := rsqrtSeed31_bounds m
  have hz0 : 0 ≤ rsqrtSeed31 m := hz_b.1
  have hzP : rsqrtSeed31 m < pow2 32 := hz_b.2
  have hlow := (rsqrtSeed31_tight_bounds hm0 hmP hm30).1
  have hup := rsqrtSeed31_upper_tight hm0 hmP hm30
  have hRlo : -(235 * pow2 84) ≤
      m * rsqrtSeed31 m * rsqrtSeed31 m - pow2 94 := by
    have hp : pow2 94 = 1024 * pow2 84 := by decide
    omega
  have hRhi : m * rsqrtSeed31 m * rsqrtSeed31 m - pow2 94 ≤
      7 * pow2 89 := by
    have hp : pow2 94 = 32 * pow2 89 := by decide
    omega
  have hbP2 := rsqrt32_bP2_le hm0 hmP hz0 hzP
  change rsqrt32B1 m * pow2 64 ≤
    m * rsqrtSeed31 m * rsqrtSeed31 m at hbP2
  have hbC : rsqrt32B1 m ≤ 0xC0000000 := by
    have hCmul : (0xC0000000 : Int) * pow2 64 = 96 * pow2 89 := by decide
    have hle : rsqrt32B1 m * pow2 64 ≤
        (0xC0000000 : Int) * pow2 64 := by
      rw [hCmul]
      omega
    exact Int.le_of_mul_le_mul_right hle (pow2_pos 64)
  have hstep := rsqrtStep32_compiled_bound
    (m := m) (z := rsqrtSeed31 m)
    (T := pow2 94) (Tw := pow2 92) (C := 0xC0000000)
    (Rlo := -(235 * pow2 84)) (Rhi := 7 * pow2 89)
    (Olo := 210557029060828516220665856) (Ohi := pow2 66)
    (by decide) hm0 hmP hz0 hzP (by decide) hRlo hRhi
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hbC
  change -(210557029060828516220665856) ≤
      m * rsqrt32Z1 m * rsqrt32Z1 m - pow2 92 ∧
    m * rsqrt32Z1 m * rsqrt32Z1 m - pow2 92 ≤ pow2 66 at hstep
  exact hstep

end FixedPoint

namespace FixedPoint

theorem rsqrt_cubic_bound {T x : Int}
    (hT : 0 < T) (hx0 : 0 ≤ x) (hx2 : x ≤ 2 * T) :
    x * (3 * T - x) * (3 * T - x) ≤ 4 * T * T * T := by
  have hfac : 4 * T * T * T - x * (3 * T - x) * (3 * T - x) =
      (x - T) * (x - T) * (3 * T - (x - T)) := by
    simp [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have h1 : T * (x * (x * 3)) = 3 * (T * x * x) := by ac_rfl
    have h2 : T * (T * (x * 3)) = 3 * (T * T * x) := by ac_rfl
    have h3 : T * (T * (T * 3)) = 3 * (T * T * T) := by ac_rfl
    have h4 : T * (x * x) = T * x * x := by ac_rfl
    have h5 : T * (T * x) = T * T * x := by ac_rfl
    have h6 : T * (T * T) = T * T * T := by ac_rfl
    have h7 : T * (T * (T * 4)) = 4 * (T * T * T) := by ac_rfl
    have h8 : T * (T * (x * 9)) = 9 * (T * T * x) := by ac_rfl
    omega
  have hsq0 : 0 ≤ (x - T) * (x - T) := by
    by_cases h : 0 ≤ x - T
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -(x - T) := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  have hlin0 : 0 ≤ 3 * T - (x - T) := by omega
  have hprod0 : 0 ≤ (x - T) * (x - T) * (3 * T - (x - T)) :=
    Int.mul_nonneg hsq0 hlin0
  omega

end FixedPoint

namespace FixedPoint

theorem rsqrt32_w2_lt_large {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m)
    (hmlarge : pow2 30 + 17 ≤ m) :
    rsqrt32W2 m < pow2 28 := by
  let P := pow2 32
  let P2 := pow2 64
  let P3 := pow2 96
  let T := pow2 92
  let z := rsqrt32Z1 m
  let a := rsqrt32A2 m
  let b := rsqrt32B2 m
  let f := rsqrt32F2 m
  let w := rsqrt32W2 m
  have hPpos : 0 < P := pow2_pos 32
  have hP2eq : P * P = P2 := by dsimp [P, P2]; rw [pow2_mul_pow2 32 32]
  have hP3eq : P * P2 = P3 := by dsimp [P, P2, P3]; rw [pow2_mul_pow2 32 64]
  have hz_b : 0 ≤ z ∧ z < P := by
    dsimp [z, rsqrt32Z1, P, mulhi32]
    exact u32_bounds _
  have hstep1 := rsqrt32_step1_bound hm0 hmP hm30
  have hRlo : -(210557029060828516220665856) ≤ m * z * z - T := by
    dsimp [z, T]
    exact hstep1.1
  have hRhi : m * z * z - T ≤ pow2 66 := by
    dsimp [z, T]
    exact hstep1.2
  have hbP2 := rsqrt32_bP2_le hm0 hmP hz_b.1 hz_b.2 (z := z)
  change b * P2 ≤ m * z * z at hbP2
  have hbC : b ≤ 0x30000000 := by
    have hbP2r : b * P2 ≤ m * rsqrt32Z1 m * rsqrt32Z1 m := hbP2
    have hxup : m * rsqrt32Z1 m * rsqrt32Z1 m ≤ T + pow2 66 := by
      have h := hstep1.2
      dsimp [T]
      omega
    have hCmul : (0x30000000 : Int) * P2 = 3 * T := by
      dsimp [P2, T]
      decide
    have hle : b * P2 ≤ (0x30000000 : Int) * P2 := by
      rw [hCmul]
      have hp : pow2 66 < T := by dsimp [T]; decide
      have hx2T : m * rsqrt32Z1 m * rsqrt32Z1 m ≤ 2 * T := by omega
      have hb2T : b * P2 ≤ 2 * T := Int.le_trans hbP2r hx2T
      have h2T3T : 2 * T ≤ 3 * T := by
        have hT0 : 0 ≤ T := Int.le_of_lt (by dsimp [T]; exact pow2_pos 92)
        omega
      exact Int.le_trans hb2T h2T3T
    exact Int.le_of_mul_le_mul_right hle (pow2_pos 64)
  have hb0 : 0 ≤ b := by
    dsimp [b, rsqrt32B2, mulhi32]
    exact (u32_bounds _).1
  have hf_eq : f = 0x30000000 - b := by
    dsimp [f, rsqrt32F2]
    exact sub32_eq_of_nonneg_lt (by omega) (by
      have hlt : (0x30000000 : Int) < P := by dsimp [P]; decide
      omega)
  have hf0 : 0 ≤ f := by omega
  have hfP : f < P := by
    have hlt : (0x30000000 : Int) < P := by dsimp [P]; decide
    omega
  have ha_b : 0 ≤ a ∧ a < P := by
    dsimp [a, rsqrt32A2, mulhi32]
    exact u32_bounds _
  have hb_b : 0 ≤ b ∧ b < P := by
    dsimp [b, rsqrt32B2, mulhi32]
    exact u32_bounds _
  let ra := Int.fmod (m * z) P
  let rb := Int.fmod (a * z) P
  let rw := Int.fmod (z * f) P
  have hmP' : m < P := hmP
  have ha := mulhi32_decomp m z hm0 hmP' hz_b.1 hz_b.2
  change a * P + ra = m * z ∧ 0 ≤ ra ∧ ra < P at ha
  have hb := mulhi32_decomp a z ha_b.1 ha_b.2 hz_b.1 hz_b.2
  change b * P + rb = a * z ∧ 0 ≤ rb ∧ rb < P at hb
  have hw := mulhi32_decomp z f hz_b.1 hz_b.2 hf0 hfP
  change w * P + rw = z * f ∧ 0 ≤ rw ∧ rw < P at hw
  have haP : a * P ≤ m * z := by omega
  have hbP : b * P ≤ a * z := by omega
  -- `b * P^2` lies in `[x - 2*P^2, x]`.
  have hb_upper : b * P2 ≤ m * z * z := by
    have h1 : b * P * P ≤ a * z * P :=
      Int.mul_le_mul_of_nonneg_right hbP (Int.le_of_lt hPpos)
    have h2 : a * z * P = (a * P) * z := by ac_rfl
    have h3 : (a * P) * z ≤ (m * z) * z :=
      Int.mul_le_mul_of_nonneg_right haP hz_b.1
    have h4 : b * P2 = b * P * P := by rw [← hP2eq]; ac_rfl
    have h5 : (m * z) * z = m * z * z := by ac_rfl
    rw [h4, h5]
    exact Int.le_trans h1 (by rw [h2]; exact h3)
  have hU_lt : ra * z + rb * P < 2 * P2 := by
    have hraz : ra * z < P2 := by
      have h1 : ra * z ≤ ra * P :=
        Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hz_b.2) ha.2.1
      have h2 : ra * P < P * P :=
        Int.mul_lt_mul_of_pos_right ha.2.2 hPpos
      have h3 : P * P = P2 := hP2eq
      omega
    have hrbP : rb * P < P2 := by
      have h2 : rb * P < P * P :=
        Int.mul_lt_mul_of_pos_right hb.2.2 hPpos
      have h3 : P * P = P2 := hP2eq
      omega
    omega
  have hb_lower : m * z * z - 2 * P2 < b * P2 := by
    have hbeq : b * P2 = m * z * z - (ra * z + rb * P) := by
      have hbP_eq : b * P = a * z - rb := by omega
      have haP_eq : a * P = m * z - ra := by omega
      calc
        b * P2 = b * P * P := by rw [← hP2eq]; ac_rfl
        _ = (a * z - rb) * P := by rw [hbP_eq]
        _ = a * z * P - rb * P := by rw [Int.sub_mul]
        _ = (a * P) * z - rb * P := by
              have hcomm : a * z * P = (a * P) * z := by ac_rfl
              rw [hcomm]
        _ = (m * z - ra) * z - rb * P := by rw [haP_eq]
        _ = m * z * z - (ra * z + rb * P) := by rw [Int.sub_mul]; omega
    omega
  -- Upper bound on `w*P^3`.
  have hfP2 : f * P2 = 3 * T - b * P2 := by
    have hC2 : (0x30000000 : Int) * P2 = 3 * T := by dsimp [P2, T]; decide
    have hsub : (0x30000000 - b) * P2 =
        (0x30000000 : Int) * P2 - b * P2 := by rw [Int.sub_mul]
    rw [hf_eq, hsub, hC2]
  have hfP2_le : f * P2 ≤ 3 * T - m * z * z + 2 * P2 := by
    have : 3 * T - b * P2 < 3 * T - (m * z * z - 2 * P2) := by omega
    omega
  have hwP3 : w * P3 = z * (f * P2) - rw * P2 := by
    have hmul : (w * P + rw) * P2 = (z * f) * P2 :=
      congrArg (fun t => t * P2) hw.1
    have hlhs : (w * P + rw) * P2 = w * P3 + rw * P2 := by
      rw [Int.add_mul]
      have hwP3eq : w * P * P2 = w * P3 := by
        rw [Int.mul_assoc, hP3eq]
      rw [hwP3eq]
    have hrhs : (z * f) * P2 = z * (f * P2) := by rw [Int.mul_assoc]
    omega
  have hw_ineq : w * P3 ≤ z * (3 * T - m * z * z + 2 * P2) := by
    rw [hwP3]
    have hzle : z * (f * P2) ≤ z * (3 * T - m * z * z + 2 * P2) :=
      Int.mul_le_mul_of_nonneg_left hfP2_le hz_b.1
    have hrw0 : 0 ≤ rw * P2 :=
      Int.mul_nonneg hw.2.1 (Int.le_of_lt (pow2_pos 64))
    omega
  let x := m * z * z
  let g := z * (3 * T - x)
  have hx0 : 0 ≤ x := by
    dsimp [x]
    exact Int.mul_nonneg (Int.mul_nonneg hm0 hz_b.1) hz_b.1
  have hx2 : x ≤ 2 * T := by
    dsimp [x]
    have hxhi : m * z * z ≤ T + pow2 66 := by omega
    have hp : pow2 66 < T := by dsimp [T]; decide
    omega
  have hx_upper : x * (3 * T - x) * (3 * T - x) ≤ 4 * T * T * T :=
    rsqrt_cubic_bound (by dsimp [T]; decide) hx0 hx2
  have hmg2 : m * g * g ≤ 4 * T * T * T := by
    have hEq : m * g * g = x * (3 * T - x) * (3 * T - x) := by
      dsimp [g, x]
      ac_rfl
    rw [hEq]
    exact hx_upper
  let C : Int := pow2 28 - 2
  have hCpos : 0 ≤ C := by dsimp [C]; decide
  have hP3pos : 0 < P3 := pow2_pos 96
  have hthr : (pow2 30 + 17) * (C * P3) * (C * P3) >
      4 * T * T * T := by
    dsimp [C, P3, T]
    decide
  have hK0 : 0 ≤ (C * P3) * (C * P3) := by
    have hCP3 : 0 ≤ C * P3 := Int.mul_nonneg hCpos (Int.le_of_lt hP3pos)
    exact Int.mul_nonneg hCP3 hCP3
  have hmK : (pow2 30 + 17) * ((C * P3) * (C * P3)) ≤
      m * ((C * P3) * (C * P3)) :=
    Int.mul_le_mul_of_nonneg_right hmlarge hK0
  have hmKgt : 4 * T * T * T < m * ((C * P3) * (C * P3)) := by
    have hthr' : 4 * T * T * T <
        (pow2 30 + 17) * ((C * P3) * (C * P3)) := by
      have : (pow2 30 + 17) * (C * P3) * (C * P3) =
          (pow2 30 + 17) * ((C * P3) * (C * P3)) := by ac_rfl
      omega
    exact Int.lt_of_lt_of_le hthr' hmK
  have hg_lt : g < C * P3 := by
    by_cases hg : g < C * P3
    · exact hg
    · have hge : C * P3 ≤ g := by omega
      have hCP3_0 : 0 ≤ C * P3 := Int.mul_nonneg hCpos (Int.le_of_lt hP3pos)
      have hgsq : (C * P3) * (C * P3) ≤ g * g :=
        Int.mul_le_mul hge hge hCP3_0 (Int.le_trans hCP3_0 hge)
      have hmg2ge : m * ((C * P3) * (C * P3)) ≤ m * (g * g) :=
        Int.mul_le_mul_of_nonneg_left hgsq hm0
      have hmg2ge' : m * ((C * P3) * (C * P3)) ≤ m * g * g := by
        have : m * (g * g) = m * g * g := by ac_rfl
        omega
      omega
  have hextra : z * (2 * P2) < 2 * P3 := by
    have h2P2 : 0 < 2 * P2 := by omega
    have hzP : z * (2 * P2) < P * (2 * P2) :=
      Int.mul_lt_mul_of_pos_right hz_b.2 h2P2
    have hPeq : P * (2 * P2) = 2 * P3 := by
      calc
        P * (2 * P2) = 2 * (P * P2) := by ac_rfl
        _ = 2 * P3 := by rw [hP3eq]
    omega
  have hw_lt_num : w * P3 < pow2 28 * P3 := by
    have h1 : w * P3 ≤ g + z * (2 * P2) := by
      dsimp [g]
      have : z * (3 * T - x + 2 * P2) = z * (3 * T - x) + z * (2 * P2) := by
        rw [Int.mul_add]
      rw [this] at hw_ineq
      exact hw_ineq
    have hC2 : C + 2 = pow2 28 := by dsimp [C]; omega
    have hg2 : g + z * (2 * P2) < C * P3 + 2 * P3 := by omega
    have hsum : C * P3 + 2 * P3 = (C + 2) * P3 := by rw [Int.add_mul]
    have hpow : (C + 2) * P3 = pow2 28 * P3 := by rw [hC2]
    omega
  exact Int.lt_of_mul_lt_mul_right hw_lt_num (Int.le_of_lt hP3pos)

theorem rsqrt32_w2_lt_small {m : Int}
    (hm0 : 0 ≤ m) (hm30 : pow2 30 ≤ m)
    (hmsmall : m < pow2 30 + 17) :
    rsqrt32W2 m < pow2 28 := by
  have hpow30 : pow2 30 = (1073741824 : Int) := by decide
  have hpow28 : pow2 28 = (268435456 : Int) := by decide
  by_cases h0 : m < 1073741825
  · have hm : m = 1073741824 := by omega
    subst m
    decide
  · have hL1 : 1073741825 ≤ m := by omega
    by_cases h1 : m < 1073741826
    · have hm : m = 1073741825 := by omega
      subst m
      decide
    · have hL2 : 1073741826 ≤ m := by omega
      by_cases h2 : m < 1073741827
      · have hm : m = 1073741826 := by omega
        subst m
        decide
      · have hL3 : 1073741827 ≤ m := by omega
        by_cases h3 : m < 1073741828
        · have hm : m = 1073741827 := by omega
          subst m
          decide
        · have hL4 : 1073741828 ≤ m := by omega
          by_cases h4 : m < 1073741829
          · have hm : m = 1073741828 := by omega
            subst m
            decide
          · have hL5 : 1073741829 ≤ m := by omega
            by_cases h5 : m < 1073741830
            · have hm : m = 1073741829 := by omega
              subst m
              decide
            · have hL6 : 1073741830 ≤ m := by omega
              by_cases h6 : m < 1073741831
              · have hm : m = 1073741830 := by omega
                subst m
                decide
              · have hL7 : 1073741831 ≤ m := by omega
                by_cases h7 : m < 1073741832
                · have hm : m = 1073741831 := by omega
                  subst m
                  decide
                · have hL8 : 1073741832 ≤ m := by omega
                  by_cases h8 : m < 1073741833
                  · have hm : m = 1073741832 := by omega
                    subst m
                    decide
                  · have hL9 : 1073741833 ≤ m := by omega
                    by_cases h9 : m < 1073741834
                    · have hm : m = 1073741833 := by omega
                      subst m
                      decide
                    · have hL10 : 1073741834 ≤ m := by omega
                      by_cases h10 : m < 1073741835
                      · have hm : m = 1073741834 := by omega
                        subst m
                        decide
                      · have hL11 : 1073741835 ≤ m := by omega
                        by_cases h11 : m < 1073741836
                        · have hm : m = 1073741835 := by omega
                          subst m
                          decide
                        · have hL12 : 1073741836 ≤ m := by omega
                          by_cases h12 : m < 1073741837
                          · have hm : m = 1073741836 := by omega
                            subst m
                            decide
                          · have hL13 : 1073741837 ≤ m := by omega
                            by_cases h13 : m < 1073741838
                            · have hm : m = 1073741837 := by omega
                              subst m
                              decide
                            · have hL14 : 1073741838 ≤ m := by omega
                              by_cases h14 : m < 1073741839
                              · have hm : m = 1073741838 := by omega
                                subst m
                                decide
                              · have hL15 : 1073741839 ≤ m := by omega
                                by_cases h15 : m < 1073741840
                                · have hm : m = 1073741839 := by omega
                                  subst m
                                  decide
                                · have hL16 : 1073741840 ≤ m := by omega
                                  have hm : m = 1073741840 := by omega
                                  subst m
                                  decide

end FixedPoint

namespace FixedPoint

theorem rsqrt32_w2_lt {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    rsqrt32W2 m < pow2 28 := by
  by_cases h : m < pow2 30 + 17
  · exact rsqrt32_w2_lt_small hm0 hm30 h
  · exact rsqrt32_w2_lt_large hm0 hmP hm30 (by omega)

theorem rsqrt32_z2_eq {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    rsqrt32Z2 m = 16 * rsqrt32W2 m := by
  have hwlt := rsqrt32_w2_lt hm0 hmP hm30
  have hw0 : 0 ≤ rsqrt32W2 m := by
    dsimp [rsqrt32W2, mulhi32]
    exact (u32_bounds _).1
  have h16lt : rsqrt32W2 m * 16 < pow2 32 := by
    have h1 : rsqrt32W2 m * 16 < pow2 28 * 16 :=
      Int.mul_lt_mul_of_pos_right hwlt (by decide : (0 : Int) < 16)
    have h2 : pow2 28 * 16 = pow2 32 := by decide
    omega
  dsimp [rsqrt32Z2, u32]
  simpa [Int.mul_comm] using Int.emod_eq_of_lt (by omega) h16lt

theorem rsqrt32_step2_bound {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    (-(106417252651583622536608)) ≤
        m * rsqrt32W2 m * rsqrt32W2 m - pow2 86 ∧
      m * rsqrt32W2 m * rsqrt32W2 m - pow2 86 ≤ pow2 64 := by
  let z := rsqrt32Z1 m
  let a := rsqrt32A2 m
  let b := rsqrt32B2 m
  have hz_b : 0 ≤ z ∧ z < pow2 32 := by
    dsimp [z, rsqrt32Z1, mulhi32]
    exact u32_bounds _
  have hstep1 := rsqrt32_step1_bound hm0 hmP hm30
  have hRlo : -(210557029060828516220665856) ≤
      m * z * z - pow2 92 := by
    dsimp [z]
    exact hstep1.1
  have hRhi : m * z * z - pow2 92 ≤ pow2 66 := by
    dsimp [z]
    exact hstep1.2
  have hbP2 := rsqrt32_bP2_le hm0 hmP hz_b.1 hz_b.2 (z := z)
  change b * pow2 64 ≤ m * z * z at hbP2
  have hbC : b ≤ 0x30000000 := by
    have hbP2r : b * pow2 64 ≤
        m * rsqrt32Z1 m * rsqrt32Z1 m := hbP2
    have hxup : m * rsqrt32Z1 m * rsqrt32Z1 m ≤
        pow2 92 + pow2 66 := by
      have h := hstep1.2
      omega
    have hCmul : (0x30000000 : Int) * pow2 64 = 3 * pow2 92 := by decide
    have hle : b * pow2 64 ≤ (0x30000000 : Int) * pow2 64 := by
      rw [hCmul]
      have hp : pow2 66 < pow2 92 := by decide
      have hx2T : m * rsqrt32Z1 m * rsqrt32Z1 m ≤ 2 * pow2 92 := by omega
      have hb2T : b * pow2 64 ≤ 2 * pow2 92 :=
        Int.le_trans hbP2r hx2T
      have h2T3T : 2 * pow2 92 ≤ 3 * pow2 92 := by
        have hp0 : (0 : Int) < pow2 92 := pow2_pos 92
        omega
      exact Int.le_trans hb2T h2T3T
    exact Int.le_of_mul_le_mul_right hle (pow2_pos 64)
  have hstep := rsqrtStep32_compiled_bound
    (m := m) (z := rsqrt32Z1 m)
    (T := pow2 92) (Tw := pow2 86) (C := 0x30000000)
    (Rlo := -(210557029060828516220665856)) (Rhi := pow2 66)
    (Olo := 106417252651583622536608) (Ohi := pow2 64)
    (by decide) hm0 hmP hz_b.1 hz_b.2 (by decide) hRlo hRhi
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hbC
  change -(106417252651583622536608) ≤
      m * rsqrt32W2 m * rsqrt32W2 m - pow2 86 ∧
    m * rsqrt32W2 m * rsqrt32W2 m - pow2 86 ≤ pow2 64 at hstep
  exact hstep

theorem rsqrt32_step2_scaled_bound {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    (-(27242816678805407369371648)) ≤
        m * rsqrt32Z2 m * rsqrt32Z2 m - pow2 94 ∧
      m * rsqrt32Z2 m * rsqrt32Z2 m - pow2 94 ≤ pow2 72 := by
  have hstep := rsqrt32_step2_bound hm0 hmP hm30
  have hz2 := rsqrt32_z2_eq hm0 hmP hm30
  have hsq : m * rsqrt32Z2 m * rsqrt32Z2 m =
      256 * (m * rsqrt32W2 m * rsqrt32W2 m) := by
    rw [hz2]
    have h16 : (16 : Int) * 16 = 256 := by decide
    calc
      m * (16 * rsqrt32W2 m) * (16 * rsqrt32W2 m) =
          (16 * 16) * (m * rsqrt32W2 m * rsqrt32W2 m) := by ac_rfl
      _ = 256 * (m * rsqrt32W2 m * rsqrt32W2 m) := by rw [h16]
  have hT : pow2 94 = 256 * pow2 86 := by decide
  rw [hsq, hT]
  constructor
  · have h := Int.mul_le_mul_of_nonneg_left hstep.1 (by decide : (0 : Int) ≤ 256)
    rw [Int.mul_sub] at h
    have hleft : 256 * (-(106417252651583622536608)) =
        -(27242816678805407369371648) := by decide
    rw [hleft] at h
    exact h
  · have h := Int.mul_le_mul_of_nonneg_left hstep.2 (by decide : (0 : Int) ≤ 256)
    rw [Int.mul_sub] at h
    have hright : 256 * pow2 64 = pow2 72 := by decide
    rw [hright] at h
    exact h

end FixedPoint

namespace FixedPoint

theorem rsqrt32_w3_lt_large {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m)
    (hmlarge : pow2 30 + 3 ≤ m) :
    rsqrt32W3 m < pow2 31 := by
  let P := pow2 32
  let P2 := pow2 64
  let P3 := pow2 96
  let T := pow2 94
  let z := rsqrt32Z2 m
  let a := rsqrt32A3 m
  let b := rsqrt32B3 m
  let f := rsqrt32F3 m
  let w := rsqrt32W3 m
  have hPpos : 0 < P := pow2_pos 32
  have hP2eq : P * P = P2 := by dsimp [P, P2]; rw [pow2_mul_pow2 32 32]
  have hP3eq : P * P2 = P3 := by dsimp [P, P2, P3]; rw [pow2_mul_pow2 32 64]
  have hz_b : 0 ≤ z ∧ z < P := by
    dsimp [z, rsqrt32Z2, u32, P]
    exact u32_bounds _
  have hstep2 := rsqrt32_step2_scaled_bound hm0 hmP hm30
  have hRlo : -(27242816678805407369371648) ≤ m * z * z - T := by
    dsimp [z, T]
    exact hstep2.1
  have hRhi : m * z * z - T ≤ pow2 72 := by
    dsimp [z, T]
    exact hstep2.2
  have hbP2 := rsqrt32_bP2_le hm0 hmP hz_b.1 hz_b.2 (z := z)
  change b * P2 ≤ m * z * z at hbP2
  have hb0 : 0 ≤ b := by
    dsimp [b, rsqrt32B3, mulhi32]
    exact (u32_bounds _).1
  have hbC : b ≤ 0xC0000000 := by
    have hbP2r : b * P2 ≤ m * rsqrt32Z2 m * rsqrt32Z2 m := hbP2
    have hxup : m * rsqrt32Z2 m * rsqrt32Z2 m ≤ T + pow2 72 := by
      have h := hstep2.2
      dsimp [T]
      omega
    have hCmul : (0xC0000000 : Int) * P2 = 3 * T := by
      dsimp [P2, T]
      decide
    have hle : b * P2 ≤ (0xC0000000 : Int) * P2 := by
      rw [hCmul]
      have hp : pow2 72 < T := by dsimp [T]; decide
      have hx2T : m * rsqrt32Z2 m * rsqrt32Z2 m ≤ 2 * T := by omega
      have hb2T : b * P2 ≤ 2 * T := Int.le_trans hbP2r hx2T
      have h2T3T : 2 * T ≤ 3 * T := by
        have hT0 : 0 ≤ T := Int.le_of_lt (by dsimp [T]; exact pow2_pos 94)
        omega
      exact Int.le_trans hb2T h2T3T
    exact Int.le_of_mul_le_mul_right hle (pow2_pos 64)
  have hf_eq : f = 0xC0000000 - b := by
    dsimp [f, rsqrt32F3]
    exact sub32_eq_of_nonneg_lt (by omega) (by
      have hlt : (0xC0000000 : Int) < P := by dsimp [P]; decide
      omega)
  have hf0 : 0 ≤ f := by omega
  have hfP : f < P := by
    have hlt : (0xC0000000 : Int) < P := by dsimp [P]; decide
    omega
  have ha_b : 0 ≤ a ∧ a < P := by
    dsimp [a, rsqrt32A3, mulhi32]
    exact u32_bounds _
  have hb_b : 0 ≤ b ∧ b < P := by
    dsimp [b, rsqrt32B3, mulhi32]
    exact u32_bounds _
  let ra := Int.fmod (m * z) P
  let rb := Int.fmod (a * z) P
  let rw := Int.fmod (z * f) P
  have hmP' : m < P := hmP
  have ha := mulhi32_decomp m z hm0 hmP' hz_b.1 hz_b.2
  change a * P + ra = m * z ∧ 0 ≤ ra ∧ ra < P at ha
  have hb := mulhi32_decomp a z ha_b.1 ha_b.2 hz_b.1 hz_b.2
  change b * P + rb = a * z ∧ 0 ≤ rb ∧ rb < P at hb
  have hw := mulhi32_decomp z f hz_b.1 hz_b.2 hf0 hfP
  change w * P + rw = z * f ∧ 0 ≤ rw ∧ rw < P at hw
  have haP : a * P ≤ m * z := by omega
  have hbP : b * P ≤ a * z := by omega
  have hb_upper : b * P2 ≤ m * z * z := by
    have h1 : b * P * P ≤ a * z * P :=
      Int.mul_le_mul_of_nonneg_right hbP (Int.le_of_lt hPpos)
    have h2 : a * z * P = (a * P) * z := by ac_rfl
    have h3 : (a * P) * z ≤ (m * z) * z :=
      Int.mul_le_mul_of_nonneg_right haP hz_b.1
    have h4 : b * P2 = b * P * P := by rw [← hP2eq]; ac_rfl
    have h5 : (m * z) * z = m * z * z := by ac_rfl
    rw [h4, h5]
    exact Int.le_trans h1 (by rw [h2]; exact h3)
  have hU_lt : ra * z + rb * P < 2 * P2 := by
    have hraz : ra * z < P2 := by
      have h1 : ra * z ≤ ra * P :=
        Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hz_b.2) ha.2.1
      have h2 : ra * P < P * P :=
        Int.mul_lt_mul_of_pos_right ha.2.2 hPpos
      have h3 : P * P = P2 := hP2eq
      omega
    have hrbP : rb * P < P2 := by
      have h2 : rb * P < P * P :=
        Int.mul_lt_mul_of_pos_right hb.2.2 hPpos
      have h3 : P * P = P2 := hP2eq
      omega
    omega
  have hb_lower : m * z * z - 2 * P2 < b * P2 := by
    have hbeq : b * P2 = m * z * z - (ra * z + rb * P) := by
      have hbP_eq : b * P = a * z - rb := by omega
      have haP_eq : a * P = m * z - ra := by omega
      calc
        b * P2 = b * P * P := by rw [← hP2eq]; ac_rfl
        _ = (a * z - rb) * P := by rw [hbP_eq]
        _ = a * z * P - rb * P := by rw [Int.sub_mul]
        _ = (a * P) * z - rb * P := by
              have hcomm : a * z * P = (a * P) * z := by ac_rfl
              rw [hcomm]
        _ = (m * z - ra) * z - rb * P := by rw [haP_eq]
        _ = m * z * z - (ra * z + rb * P) := by rw [Int.sub_mul]; omega
    omega
  have hfP2 : f * P2 = 3 * T - b * P2 := by
    have hC1 : (0xC0000000 : Int) * P2 = 3 * T := by dsimp [P2, T]; decide
    have hsub : (0xC0000000 - b) * P2 =
        (0xC0000000 : Int) * P2 - b * P2 := by rw [Int.sub_mul]
    rw [hf_eq, hsub, hC1]
  have hfP2_le : f * P2 ≤ 3 * T - m * z * z + 2 * P2 := by
    have : 3 * T - b * P2 < 3 * T - (m * z * z - 2 * P2) := by omega
    omega
  have hwP3 : w * P3 = z * (f * P2) - rw * P2 := by
    have hmul : (w * P + rw) * P2 = (z * f) * P2 :=
      congrArg (fun t => t * P2) hw.1
    have hlhs : (w * P + rw) * P2 = w * P3 + rw * P2 := by
      rw [Int.add_mul]
      have hwP3eq : w * P * P2 = w * P3 := by
        rw [Int.mul_assoc, hP3eq]
      rw [hwP3eq]
    have hrhs : (z * f) * P2 = z * (f * P2) := by rw [Int.mul_assoc]
    omega
  have hw_ineq : w * P3 ≤ z * (3 * T - m * z * z + 2 * P2) := by
    rw [hwP3]
    have hzle : z * (f * P2) ≤ z * (3 * T - m * z * z + 2 * P2) :=
      Int.mul_le_mul_of_nonneg_left hfP2_le hz_b.1
    have hrw0 : 0 ≤ rw * P2 :=
      Int.mul_nonneg hw.2.1 (Int.le_of_lt (pow2_pos 64))
    omega
  let x := m * z * z
  let g := z * (3 * T - x)
  have hx0 : 0 ≤ x := by
    dsimp [x]
    exact Int.mul_nonneg (Int.mul_nonneg hm0 hz_b.1) hz_b.1
  have hx2 : x ≤ 2 * T := by
    dsimp [x]
    have hxhi : m * z * z ≤ T + pow2 72 := by omega
    have hp : pow2 72 < T := by dsimp [T]; decide
    omega
  have hx_upper : x * (3 * T - x) * (3 * T - x) ≤ 4 * T * T * T :=
    rsqrt_cubic_bound (by dsimp [T]; decide) hx0 hx2
  have hmg2 : m * g * g ≤ 4 * T * T * T := by
    have hEq : m * g * g = x * (3 * T - x) * (3 * T - x) := by
      dsimp [g, x]
      ac_rfl
    rw [hEq]
    exact hx_upper
  let C : Int := pow2 31 - 2
  have hCpos : 0 ≤ C := by dsimp [C]; decide
  have hP3pos : 0 < P3 := pow2_pos 96
  have hthr : (pow2 30 + 3) * (C * P3) * (C * P3) >
      4 * T * T * T := by
    dsimp [C, P3, T]
    decide
  have hK0 : 0 ≤ (C * P3) * (C * P3) := by
    have hCP3 : 0 ≤ C * P3 := Int.mul_nonneg hCpos (Int.le_of_lt hP3pos)
    exact Int.mul_nonneg hCP3 hCP3
  have hmK : (pow2 30 + 3) * ((C * P3) * (C * P3)) ≤
      m * ((C * P3) * (C * P3)) :=
    Int.mul_le_mul_of_nonneg_right hmlarge hK0
  have hmKgt : 4 * T * T * T < m * ((C * P3) * (C * P3)) := by
    have hthr' : 4 * T * T * T <
        (pow2 30 + 3) * ((C * P3) * (C * P3)) := by
      have : (pow2 30 + 3) * (C * P3) * (C * P3) =
          (pow2 30 + 3) * ((C * P3) * (C * P3)) := by ac_rfl
      omega
    exact Int.lt_of_lt_of_le hthr' hmK
  have hg_lt : g < C * P3 := by
    by_cases hg : g < C * P3
    · exact hg
    · have hge : C * P3 ≤ g := by omega
      have hCP3_0 : 0 ≤ C * P3 := Int.mul_nonneg hCpos (Int.le_of_lt hP3pos)
      have hgsq : (C * P3) * (C * P3) ≤ g * g :=
        Int.mul_le_mul hge hge hCP3_0 (Int.le_trans hCP3_0 hge)
      have hmg2ge : m * ((C * P3) * (C * P3)) ≤ m * (g * g) :=
        Int.mul_le_mul_of_nonneg_left hgsq hm0
      have hmg2ge' : m * ((C * P3) * (C * P3)) ≤ m * g * g := by
        have : m * (g * g) = m * g * g := by ac_rfl
        omega
      omega
  have hextra : z * (2 * P2) < 2 * P3 := by
    have h2P2 : 0 < 2 * P2 := by omega
    have hzP : z * (2 * P2) < P * (2 * P2) :=
      Int.mul_lt_mul_of_pos_right hz_b.2 h2P2
    have hPeq : P * (2 * P2) = 2 * P3 := by
      calc
        P * (2 * P2) = 2 * (P * P2) := by ac_rfl
        _ = 2 * P3 := by rw [hP3eq]
    omega
  have hw_lt_num : w * P3 < pow2 31 * P3 := by
    have h1 : w * P3 ≤ g + z * (2 * P2) := by
      dsimp [g]
      have : z * (3 * T - x + 2 * P2) = z * (3 * T - x) + z * (2 * P2) := by
        rw [Int.mul_add]
      rw [this] at hw_ineq
      exact hw_ineq
    have hC2 : C + 2 = pow2 31 := by dsimp [C]; omega
    have hg2 : g + z * (2 * P2) < C * P3 + 2 * P3 := by omega
    have hsum : C * P3 + 2 * P3 = (C + 2) * P3 := by rw [Int.add_mul]
    have hpow : (C + 2) * P3 = pow2 31 * P3 := by rw [hC2]
    omega
  exact Int.lt_of_mul_lt_mul_right hw_lt_num (Int.le_of_lt hP3pos)

end FixedPoint

namespace FixedPoint

theorem rsqrt32_w3_lt_small {m : Int}
    (hm30 : pow2 30 ≤ m) (hmsmall : m < pow2 30 + 3) :
    rsqrt32W3 m < pow2 31 := by
  have hpow30 : pow2 30 = (1073741824 : Int) := by decide
  have hpow31 : pow2 31 = (2147483648 : Int) := by decide
  by_cases h0 : m < 1073741825
  · have hm : m = 1073741824 := by omega
    subst m
    decide
  · have hL1 : 1073741825 ≤ m := by omega
    by_cases h1 : m < 1073741826
    · have hm : m = 1073741825 := by omega
      subst m
      decide
    · have hL2 : 1073741826 ≤ m := by omega
      have hm : m = 1073741826 := by omega
      subst m
      decide

theorem rsqrt32_w3_lt {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    rsqrt32W3 m < pow2 31 := by
  by_cases h : m < pow2 30 + 3
  · exact rsqrt32_w3_lt_small hm30 h
  · exact rsqrt32_w3_lt_large hm0 hmP hm30 (by omega)

theorem rsqrt32_z3_eq {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    rsqrt32Z3 m = 2 * rsqrt32W3 m := by
  have hwlt := rsqrt32_w3_lt hm0 hmP hm30
  have hw0 : 0 ≤ rsqrt32W3 m := by
    dsimp [rsqrt32W3, mulhi32]
    exact (u32_bounds _).1
  have h2lt : rsqrt32W3 m * 2 < pow2 32 := by
    have h1 : rsqrt32W3 m * 2 < pow2 31 * 2 :=
      Int.mul_lt_mul_of_pos_right hwlt (by decide : (0 : Int) < 2)
    have h2 : pow2 31 * 2 = pow2 32 := by decide
    omega
  dsimp [rsqrt32Z3, u32]
  simpa [Int.mul_comm] using Int.emod_eq_of_lt (by omega) h2lt

end FixedPoint

namespace FixedPoint

theorem rsqrt32_step3_bound {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    (-(7065776721768621755777)) ≤
        m * rsqrt32W3 m * rsqrt32W3 m - pow2 92 ∧
      m * rsqrt32W3 m * rsqrt32W3 m - pow2 92 ≤ pow2 66 := by
  let z := rsqrt32Z2 m
  let a := rsqrt32A3 m
  let b := rsqrt32B3 m
  have hz_b : 0 ≤ z ∧ z < pow2 32 := by
    dsimp [z, rsqrt32Z2, u32]
    exact u32_bounds _
  have hstep2 := rsqrt32_step2_scaled_bound hm0 hmP hm30
  have hRlo : -(27242816678805407369371648) ≤ m * z * z - pow2 94 := by
    dsimp [z]
    exact hstep2.1
  have hRhi : m * z * z - pow2 94 ≤ pow2 72 := by
    dsimp [z]
    exact hstep2.2
  have hbP2 := rsqrt32_bP2_le hm0 hmP hz_b.1 hz_b.2 (z := z)
  change b * pow2 64 ≤ m * z * z at hbP2
  have hbC : b ≤ 0xC0000000 := by
    have hbP2r : b * pow2 64 ≤
        m * rsqrt32Z2 m * rsqrt32Z2 m := hbP2
    have hxup : m * rsqrt32Z2 m * rsqrt32Z2 m ≤
        pow2 94 + pow2 72 := by
      have h := hstep2.2
      omega
    have hCmul : (0xC0000000 : Int) * pow2 64 = 3 * pow2 94 := by decide
    have hle : b * pow2 64 ≤ (0xC0000000 : Int) * pow2 64 := by
      rw [hCmul]
      have hp : pow2 72 < pow2 94 := by decide
      have hx2T : m * rsqrt32Z2 m * rsqrt32Z2 m ≤ 2 * pow2 94 := by omega
      have hb2T : b * pow2 64 ≤ 2 * pow2 94 :=
        Int.le_trans hbP2r hx2T
      have h2T3T : 2 * pow2 94 ≤ 3 * pow2 94 := by
        have hp0 : (0 : Int) < pow2 94 := pow2_pos 94
        omega
      exact Int.le_trans hb2T h2T3T
    exact Int.le_of_mul_le_mul_right hle (pow2_pos 64)
  have hstep := rsqrtStep32_compiled_bound
    (m := m) (z := rsqrt32Z2 m)
    (T := pow2 94) (Tw := pow2 92) (C := 0xC0000000)
    (Rlo := -(27242816678805407369371648)) (Rhi := pow2 72)
    (Olo := 7065776721768621755777) (Ohi := pow2 66)
    (by decide) hm0 hmP hz_b.1 hz_b.2 (by decide) hRlo hRhi
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hbC
  change -(7065776721768621755777) ≤
      m * rsqrt32W3 m * rsqrt32W3 m - pow2 92 ∧
    m * rsqrt32W3 m * rsqrt32W3 m - pow2 92 ≤ pow2 66 at hstep
  exact hstep

theorem rsqrt32_step3_scaled_bound {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    (-(28263106887074487023108)) ≤
        m * rsqrt32Z3 m * rsqrt32Z3 m - pow2 94 ∧
      m * rsqrt32Z3 m * rsqrt32Z3 m - pow2 94 ≤ pow2 68 := by
  have hstep := rsqrt32_step3_bound hm0 hmP hm30
  have hz3 := rsqrt32_z3_eq hm0 hmP hm30
  have hsq : m * rsqrt32Z3 m * rsqrt32Z3 m =
      4 * (m * rsqrt32W3 m * rsqrt32W3 m) := by
    rw [hz3]
    have h4 : (2 : Int) * 2 = 4 := by decide
    calc
      m * (2 * rsqrt32W3 m) * (2 * rsqrt32W3 m) =
          (2 * 2) * (m * rsqrt32W3 m * rsqrt32W3 m) := by ac_rfl
      _ = 4 * (m * rsqrt32W3 m * rsqrt32W3 m) := by rw [h4]
  rw [hsq]
  rw [show pow2 94 = 4 * pow2 92 by decide]
  constructor
  · have h := Int.mul_le_mul_of_nonneg_left hstep.1 (by decide : (0 : Int) ≤ 4)
    rw [Int.mul_sub] at h
    have hleft : 4 * (-(7065776721768621755777)) =
        -(28263106887074487023108) := by decide
    rw [hleft] at h
    exact h
  · have h := Int.mul_le_mul_of_nonneg_left hstep.2 (by decide : (0 : Int) ≤ 4)
    rw [Int.mul_sub] at h
    have hright : 4 * pow2 66 = pow2 68 := by decide
    rw [hright] at h
    exact h

theorem rsqrtStage32_residual_bound {m : Int}
    (hm0 : 0 ≤ m) (hmP : m < pow2 32) (hm30 : pow2 30 ≤ m) :
    (-(3 * pow2 73)) ≤
        m * rsqrtStage32 m * rsqrtStage32 m - pow2 94 ∧
      m * rsqrtStage32 m * rsqrtStage32 m - pow2 94 ≤ 3 * pow2 73 := by
  have h := rsqrt32_step3_scaled_bound hm0 hmP hm30
  have heq := rsqrtStage32_eq_z3 m
  rw [heq]
  have hlo : 28263106887074487023108 ≤ 3 * pow2 73 := by decide
  have hhi : pow2 68 ≤ 3 * pow2 73 := by decide
  constructor <;> omega

end FixedPoint

namespace FixedPoint

theorem Rsqrt64InputBound_of_stage32 {M : Int}
    (hMlo : pow2 62 ≤ M) (hMhi : M < pow2 64) :
    Rsqrt64InputBound M
      (rsqrtStage32 (Int.fdiv M (pow2 32)) * pow2 32) := by
  let P := pow2 32
  let P2 := pow2 64
  let P3 := pow2 96
  let m32 := Int.fdiv M P
  let low := Int.fmod M P
  let z := rsqrtStage32 m32
  let Y := z * P
  have hPpos : 0 < P := pow2_pos 32
  have hP2pos : 0 < P2 := pow2_pos 64
  have hP3pos : 0 < P3 := pow2_pos 96
  have hP2eq : P * P = P2 := by dsimp [P, P2]; rw [pow2_mul_pow2 32 32]
  have hP3eq : P * P2 = P3 := by dsimp [P, P2, P3]; rw [pow2_mul_pow2 32 64]
  have hdec := Int.fdiv_mul_add_fmod M P
  have hlow0 : 0 ≤ low := Int.fmod_nonneg_of_pos M hPpos
  have hlowP : low < P := Int.fmod_lt_of_pos M hPpos
  have hM0 : 0 ≤ M := by
    have hp : 0 < pow2 62 := pow2_pos 62
    omega
  have hMltP2 : M < P * P := by
    have hp : pow2 64 = P * P := by dsimp [P]; rw [← pow2_mul_pow2 32 32]
    rw [hp] at hMhi
    exact hMhi
  have hfdiv := fdiv_bounds_aux (n := M) (P := P) hPpos hM0 hMltP2
  have hm0 : 0 ≤ m32 := by dsimp [m32]; exact hfdiv.1
  have hmP : m32 < P := by dsimp [m32]; exact hfdiv.2
  have hm30 : pow2 30 ≤ m32 := by
    have hlowle : low ≤ P - 1 := by omega
    have hMge : pow2 62 ≤ m32 * P + low := by
      dsimp [m32, low]
      omega
    have hp62 : pow2 62 = pow2 30 * P := by dsimp [P]; rw [pow2_mul_pow2 30 32]
    have hge : pow2 30 * P ≤ m32 * P + low := by omega
    have hge2 : pow2 30 * P ≤ (m32 + 1) * P := by
      have : (m32 + 1) * P = m32 * P + P := by rw [Int.add_mul, Int.one_mul]
      omega
    have hle : pow2 30 ≤ m32 + 1 :=
      Int.le_of_mul_le_mul_right hge2 hPpos
    have hstrict : pow2 62 - P < m32 * P := by omega
    have hpowsub : pow2 62 - P = (pow2 30 - 1) * P := by
      rw [Int.sub_mul, Int.one_mul]
      omega
    have hlt : (pow2 30 - 1) * P < m32 * P := by
      rwa [hpowsub] at hstrict
    have hlt2 : pow2 30 - 1 < m32 :=
      Int.lt_of_mul_lt_mul_right hlt (Int.le_of_lt hPpos)
    omega
  have hres := rsqrtStage32_residual_bound hm0 hmP hm30
  have hz_b := rsqrtStage32_bounds m32
  have hz0 : 0 ≤ z := by dsimp [z]; exact hz_b.1
  have hzP : z < P := by dsimp [z, P]; exact hz_b.2
  have hY0 : 0 ≤ Y := Int.mul_nonneg hz0 (Int.le_of_lt hPpos)
  have hM_eq : M = m32 * P + low := by
    dsimp [m32, low]
    omega
  have hYsq : Y * Y = z * z * P2 := by
    dsimp [Y]
    calc
      (z * P) * (z * P) = z * z * (P * P) := by ac_rfl
      _ = z * z * P2 := by rw [hP2eq]
  have hMexp : M * Y * Y - pow2 190 =
      P3 * (m32 * z * z - pow2 94) + low * z * z * P2 := by
    have hMY : M * Y * Y = M * (Y * Y) := by rw [Int.mul_assoc]
    rw [hMY, hM_eq, hYsq]
    have hP2eq' : P2 = P * P := hP2eq.symm
    have hP3eq' : P3 = P * P2 := hP3eq.symm
    have hp190 : pow2 190 = P3 * pow2 94 := by
      dsimp [P3]
      rw [pow2_mul_pow2 96 94]
    rw [hp190]
    have hsub : (m32 * P + low) * (z * z * P2) =
        m32 * P * (z * z * P2) + low * (z * z * P2) := by rw [Int.add_mul]
    rw [hsub]
    have hterm1 : m32 * P * (z * z * P2) = P3 * (m32 * z * z) := by
      calc
        m32 * P * (z * z * P2) = m32 * z * z * (P * P2) := by ac_rfl
        _ = m32 * z * z * P3 := by rw [hP3eq]
        _ = P3 * (m32 * z * z) := by ac_rfl
    have hterm2 : low * (z * z * P2) = low * z * z * P2 := by ac_rfl
    rw [hterm1, hterm2]
    rw [Int.mul_sub]
    omega
  have hfirst_abs :
      -(P3 * (3 * pow2 73)) ≤ P3 * (m32 * z * z - pow2 94) ∧
        P3 * (m32 * z * z - pow2 94) ≤ P3 * (3 * pow2 73) := by
    constructor
    · have h := Int.mul_le_mul_of_nonneg_left hres.1 (Int.le_of_lt hP3pos)
      rw [Int.mul_neg] at h
      exact h
    · exact Int.mul_le_mul_of_nonneg_left hres.2 (Int.le_of_lt hP3pos)
  have hsecond_nonneg : 0 ≤ low * z * z * P2 := by
    have hzz : 0 ≤ z * z := Int.mul_nonneg hz0 hz0
    have hlowzz : 0 ≤ low * (z * z) := Int.mul_nonneg hlow0 hzz
    have h1 : low * z * z = low * (z * z) := by ac_rfl
    rw [h1]
    exact Int.mul_nonneg hlowzz (Int.le_of_lt hP2pos)
  have hsecond_le : low * z * z * P2 ≤ pow2 160 := by
    have hz2lt : z * z < P2 := by
      have h1 : z * z < P * P := by
        have hzz : z * z ≤ z * P :=
          Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hzP) hz0
        have h2 : z * P < P * P :=
          Int.mul_lt_mul_of_pos_right hzP hPpos
        exact Int.lt_of_le_of_lt hzz h2
      rwa [hP2eq] at h1
    have hlowzz : low * z * z < pow2 96 := by
      have h1 : low * z * z ≤ low * P2 := by
        have : low * z * z = low * (z * z) := by ac_rfl
        rw [this]
        exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hz2lt) hlow0
      have h2 : low * P2 < P * P2 :=
        Int.mul_lt_mul_of_pos_right hlowP hP2pos
      have h3 : P * P2 = P3 := hP3eq
      omega
    have hle : low * z * z ≤ P3 := Int.le_of_lt hlowzz
    have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hP2pos)
    have hpow : P3 * P2 = pow2 160 := by
      dsimp [P3, P2]; rw [pow2_mul_pow2 96 64]
    have hleft : low * z * z * P2 = (low * z * z) * P2 := by ac_rfl
    rw [hleft, hpow] at hmul
    exact hmul
  have hP3pow : P3 * (3 * pow2 73) = 3 * pow2 169 := by
    dsimp [P3]
    calc
      pow2 96 * (3 * pow2 73) = 3 * (pow2 73 * pow2 96) := by ac_rfl
      _ = 3 * pow2 169 := by rw [pow2_mul_pow2 73 96]
  have hP3bound : P3 * (3 * pow2 73) = 3 * pow2 169 := hP3pow
  have hbound :
      -((3 * pow2 169) + pow2 160) ≤
          P3 * (m32 * z * z - pow2 94) + low * z * z * P2 ∧
        P3 * (m32 * z * z - pow2 94) + low * z * z * P2 ≤
          (3 * pow2 169) + pow2 160 := by
    have hlo := hfirst_abs.1
    have hhi := hfirst_abs.2
    rw [hP3bound] at hlo hhi
    omega
  have hgoal : Rsqrt64InputBound M Y := by
    dsimp [Rsqrt64InputBound]
    rw [hMexp]
    exact hbound
  exact hgoal

end FixedPoint

namespace FixedPoint

theorem rsqrtStage64_eq_rsqrt64Y (m y : Int) :
    rsqrtStage64 m y = rsqrt64Y m y := by
  dsimp [rsqrtStage64, rsqrt64Y, rsqrt64E, rsqrt64B, rsqrt64A]
  have hC : (0xC000000000000000 : Int) = 3 * pow2 62 := by decide
  rw [hC]

theorem rsqrtAfter64_input_range {m : Int}
    (hm94 : pow2 94 ≤ m) (hm96 : m < pow2 96) :
    pow2 62 ≤ Int.fdiv m (pow2 32) ∧
      Int.fdiv m (pow2 32) < pow2 64 := by
  let P := pow2 32
  let M := Int.fdiv m P
  let low := Int.fmod m P
  have hPpos : 0 < P := pow2_pos 32
  have hdec : M * P + low = m := by
    dsimp [M, low, P]
    exact Int.fdiv_mul_add_fmod m (pow2 32)
  have hlow0 : 0 ≤ low := Int.fmod_nonneg_of_pos m hPpos
  have hlowP : low < P := Int.fmod_lt_of_pos m hPpos
  have hpow94 : pow2 94 = pow2 62 * P := by
    dsimp [P]; rw [pow2_mul_pow2 62 32]
  have hpow96 : pow2 96 = P * P * P := by
    dsimp [P]
    calc
      pow2 96 = pow2 32 * pow2 64 := by rw [pow2_mul_pow2 32 64]
      _ = pow2 32 * (pow2 32 * pow2 32) := by rw [pow2_mul_pow2 32 32]
      _ = pow2 32 * pow2 32 * pow2 32 := by ac_rfl
  have hlo : pow2 62 ≤ M := by
    have hstrict : pow2 94 - P < M * P := by omega
    have hpowsub : pow2 94 - P = (pow2 62 - 1) * P := by
      rw [hpow94, Int.sub_mul, Int.one_mul]
    have hlt : (pow2 62 - 1) * P < M * P := by
      rwa [hpowsub] at hstrict
    have hlt2 : pow2 62 - 1 < M :=
      Int.lt_of_mul_lt_mul_right hlt (Int.le_of_lt hPpos)
    omega
  have hhi : M < pow2 64 := by
    have hlt : M * P < P * P * P := by
      have hm_lt : M * P ≤ m := by omega
      omega
    have hP2eq : pow2 64 = P * P := by dsimp [P]; rw [pow2_mul_pow2 32 32]
    rw [hP2eq]
    have hlt' : M * P < (P * P) * P := by
      have hPP : P * P * P = (P * P) * P := by ac_rfl
      rwa [hPP] at hlt
    exact Int.lt_of_mul_lt_mul_right hlt' (Int.le_of_lt hPpos)
  exact ⟨hlo, hhi⟩

theorem rsqrtPreBound_of_normalized {m : Int}
    (hm94 : pow2 94 ≤ m) (hm96 : m < pow2 96) :
    RsqrtPreBound m (rsqrtAfter64 (Int.fdiv m (pow2 32))) := by
  let P := pow2 32
  let M := Int.fdiv m P
  let low := Int.fmod m P
  have hPpos : 0 < P := pow2_pos 32
  have hdec : M * P + low = m := by
    dsimp [M, low, P]
    exact Int.fdiv_mul_add_fmod m (pow2 32)
  have hlow0 : 0 ≤ low := Int.fmod_nonneg_of_pos m hPpos
  have hlowP : low < P := Int.fmod_lt_of_pos m hPpos
  have hrange := rsqrtAfter64_input_range hm94 hm96
  have hMlo : pow2 62 ≤ M := hrange.1
  have hMhi : M < pow2 64 := hrange.2
  have hM0 : 0 ≤ M := by
    have hp : (0 : Int) < pow2 62 := pow2_pos 62
    omega
  have hinput := Rsqrt64InputBound_of_stage32 hMlo hMhi
  let z := rsqrtStage32 (Int.fdiv M P)
  let Y := z * P
  have hz_b := rsqrtStage32_bounds (Int.fdiv M P)
  have hY0 : 0 ≤ Y := by
    dsimp [Y, z]
    exact Int.mul_nonneg hz_b.1 (Int.le_of_lt hPpos)
  have hY64 : Y < pow2 64 := by
    dsimp [Y, z, P]
    have h1 : rsqrtStage32 (Int.fdiv M (pow2 32)) * pow2 32 <
        pow2 32 * pow2 32 :=
      Int.mul_lt_mul_of_pos_right hz_b.2 (pow2_pos 32)
    have h2 : pow2 32 * pow2 32 = pow2 64 := by rw [pow2_mul_pow2 32 32]
    omega
  have hinput' : Rsqrt64InputBound M Y := by
    dsimp [Y, z, M, P]
    exact hinput
  have hstage64 := rsqrtStage64_output_bound hM0 hMhi hY0 hY64 hinput'
  have hYeq : rsqrt64Y M Y = rsqrtAfter64 M := by
    dsimp [Y, z, rsqrtAfter64]
    exact (rsqrtStage64_eq_rsqrt64Y M
      (rsqrtStage32 (Int.fdiv M P) * pow2 32)).symm
  have hstage64' : Rsqrt64ResidualBound M (rsqrtAfter64 M) := by
    rwa [hYeq] at hstage64
  have hpre := rsqrtPreBound_of_rsqrt64 (m := m) (M := M) (low := low)
    (Y := rsqrtAfter64 M) hdec.symm hlow0 hlowP
    (rsqrtAfter64_bounds M).1 (rsqrtAfter64_bounds M).2 hstage64'
  exact hpre

end FixedPoint

namespace FixedPoint

theorem rsqrtFinal96_scaled_error_bound_normalized {m : Int}
    (hm94 : pow2 94 ≤ m) (hm96 : m < pow2 96) :
    let y := rsqrtAfter64 (Int.fdiv m (pow2 32))
    let r := rsqrtFinal96 m y
    (-(pow2 584 + pow2 577)) ≤ m * (r * pow2 189) * (r * pow2 189) - pow2 662 ∧
      m * (r * pow2 189) * (r * pow2 189) - pow2 662 ≤ pow2 584 + pow2 577 := by
  let M := Int.fdiv m (pow2 32)
  let y := rsqrtAfter64 M
  have hm0 : 0 ≤ m := by
    have hp : (0 : Int) < pow2 94 := pow2_pos 94
    omega
  have hy0 : 0 ≤ y := (rsqrtAfter64_bounds M).1
  have hy64 : y < pow2 64 := (rsqrtAfter64_bounds M).2
  have hpre : RsqrtPreBound m y := rsqrtPreBound_of_normalized hm94 hm96
  exact rsqrtFinal96_scaled_error_bound hm0 hm96 hy0 hy64 hpre

end FixedPoint

namespace FixedPoint

theorem rsqrtFinal96_Q94_error_bound_normalized {m : Int}
    (hm94 : pow2 94 ≤ m) (hm96 : m < pow2 96) :
    let y := rsqrtAfter64 (Int.fdiv m (pow2 32))
    let r := rsqrtFinal96 m y
    (-(pow2 206 + pow2 199)) ≤ m * r * r - pow2 284 ∧
      m * r * r - pow2 284 ≤ pow2 206 + pow2 199 := by
  let y := rsqrtAfter64 (Int.fdiv m (pow2 32))
  let r := rsqrtFinal96 m y
  have hscaled := rsqrtFinal96_scaled_error_bound_normalized hm94 hm96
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

end FixedPoint
