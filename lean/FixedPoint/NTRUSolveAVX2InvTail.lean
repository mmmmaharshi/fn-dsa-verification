import FixedPoint.NTRUSolveAVX2Tail
namespace FixedPoint

-- Logical lanes of mp_iNTT8. Register permutes are not in this model.
def OctInRange (p : Int) (x : Oct) : Prop :=
  0 ≤ x.a0 ∧ x.a0 < p ∧ 0 ≤ x.a1 ∧ x.a1 < p ∧
  0 ≤ x.a2 ∧ x.a2 < p ∧ 0 ≤ x.a3 ∧ x.a3 < p ∧
  0 ≤ x.a4 ∧ x.a4 < p ∧ 0 ≤ x.a5 ∧ x.a5 < p ∧
  0 ≤ x.a6 ∧ x.a6 < p ∧ 0 ≤ x.a7 ∧ x.a7 < p

theorem wordBflyInverse_cong_of_inputs
    {p p0i s inv2 winv a b A B : Int}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (h2 : p ∣ 2 * inv2 - 1)
    (hs : p ∣ R32 * (inv2 * winv) - s)
    (ha0 : 0 ≤ a) (hap : a < p) (hb0 : 0 ≤ b) (hbp : b < p)
    (hA : p ∣ A - a) (hB : p ∣ B - b) :
    p ∣ (A + B) * inv2 - (wordBflyInverse p p0i s a b).1 ∧
    p ∣ (A - B) * inv2 * winv - (wordBflyInverse p p0i s a b).2 := by
  have hout := wordBflyInverse_cong (a := a) (b := b) (p := p)
    (p0i := p0i) (s := s) (inv2 := inv2) (winv := winv)
    hp0 hpodd hp0i h2 hs ha0 hap hb0 hbp
  have hsum : p ∣ (A + B) * inv2 - (a + b) * inv2 := by
    rcases hA with ⟨x, hx⟩
    rcases hB with ⟨y, hy⟩
    refine ⟨(x + y) * inv2, ?_⟩
    grind
  have hdiff : p ∣ (A - B) * inv2 * winv - (a - b) * inv2 * winv := by
    rcases hA with ⟨x, hx⟩
    rcases hB with ⟨y, hy⟩
    refine ⟨(x - y) * inv2 * winv, ?_⟩
    grind
  exact ⟨dvd_sub_trans hsum hout.1, dvd_sub_trans hdiff hout.2⟩

def invStage1Plain (inv2 w01 w23 w45 w67 : Int) (x : Oct) : Oct :=
  let q01 := ((x.a0 + x.a1) * inv2, (x.a0 - x.a1) * inv2 * w01)
  let q23 := ((x.a2 + x.a3) * inv2, (x.a2 - x.a3) * inv2 * w23)
  let q45 := ((x.a4 + x.a5) * inv2, (x.a4 - x.a5) * inv2 * w45)
  let q67 := ((x.a6 + x.a7) * inv2, (x.a6 - x.a7) * inv2 * w67)
  { a0 := q01.1, a1 := q01.2, a2 := q23.1, a3 := q23.2,
    a4 := q45.1, a5 := q45.2, a6 := q67.1, a7 := q67.2 }

def invStage1Word (p p0i s01 s23 s45 s67 : Int) (x : Oct) : Oct :=
  let q01 := wordBflyInverse p p0i s01 x.a0 x.a1
  let q23 := wordBflyInverse p p0i s23 x.a2 x.a3
  let q45 := wordBflyInverse p p0i s45 x.a4 x.a5
  let q67 := wordBflyInverse p p0i s67 x.a6 x.a7
  { a0 := q01.1, a1 := q01.2, a2 := q23.1, a3 := q23.2,
    a4 := q45.1, a5 := q45.2, a6 := q67.1, a7 := q67.2 }

theorem invStage1Word_range {p p0i s01 s23 s45 s67 : Int} {x : Oct}
    (hp0 : 0 < p) (hp_le : p ≤ R32 + 1)
    (hr : OctInRange p x)
    (hs01 : 0 ≤ s01 ∧ s01 < p) (hs23 : 0 ≤ s23 ∧ s23 < p)
    (hs45 : 0 ≤ s45 ∧ s45 < p) (hs67 : 0 ≤ s67 ∧ s67 < p) :
    OctInRange p (invStage1Word p p0i s01 s23 s45 s67 x) := by
  rcases hr with ⟨h0, h0p, h1, h1p, h2, h2p, h3, h3p, h4, h4p, h5, h5p, h6, h6p, h7, h7p⟩
  have q01 := wordBflyInverse_range (a := x.a0) (b := x.a1) (p := p)
    (p0i := p0i) (s := s01) hp0 hp_le h0 h0p h1 h1p hs01.1 hs01.2
  have q23 := wordBflyInverse_range (a := x.a2) (b := x.a3) (p := p)
    (p0i := p0i) (s := s23) hp0 hp_le h2 h2p h3 h3p hs23.1 hs23.2
  have q45 := wordBflyInverse_range (a := x.a4) (b := x.a5) (p := p)
    (p0i := p0i) (s := s45) hp0 hp_le h4 h4p h5 h5p hs45.1 hs45.2
  have q67 := wordBflyInverse_range (a := x.a6) (b := x.a7) (p := p)
    (p0i := p0i) (s := s67) hp0 hp_le h6 h6p h7 h7p hs67.1 hs67.2
  rcases q01 with ⟨q01_0, q01_0p, q01_1, q01_1p⟩
  rcases q23 with ⟨q23_0, q23_0p, q23_1, q23_1p⟩
  rcases q45 with ⟨q45_0, q45_0p, q45_1, q45_1p⟩
  rcases q67 with ⟨q67_0, q67_0p, q67_1, q67_1p⟩
  unfold invStage1Word
  dsimp
  exact ⟨q01_0, q01_0p, q01_1, q01_1p, q23_0, q23_0p, q23_1, q23_1p,
    q45_0, q45_0p, q45_1, q45_1p, q67_0, q67_0p, q67_1, q67_1p⟩

theorem invStage1Word_cong {p p0i inv2 s01 s23 s45 s67 w01 w23 w45 w67 : Int}
    {xp xw : Oct}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (h2 : p ∣ 2 * inv2 - 1)
    (hs01 : p ∣ R32 * (inv2 * w01) - s01)
    (hs23 : p ∣ R32 * (inv2 * w23) - s23)
    (hs45 : p ∣ R32 * (inv2 * w45) - s45)
    (hs67 : p ∣ R32 * (inv2 * w67) - s67)
    (hx : OctCong p xp xw) (hr : OctInRange p xw) :
    OctCong p (invStage1Plain inv2 w01 w23 w45 w67 xp)
      (invStage1Word p p0i s01 s23 s45 s67 xw) := by
  rcases hx with ⟨h0, h1, h2c, h3, h4, h5, h6, h7⟩
  rcases hr with ⟨ha0, ha0p, ha1, ha1p, ha2, ha2p, ha3, ha3p, ha4, ha4p, ha5, ha5p, ha6, ha6p, ha7, ha7p⟩
  have q01 := wordBflyInverse_cong_of_inputs (p := p) (p0i := p0i)
    (s := s01) (inv2 := inv2) (winv := w01)
    (a := xw.a0) (b := xw.a1) (A := xp.a0) (B := xp.a1)
    hp0 hpodd hp0i h2 hs01 ha0 ha0p ha1 ha1p h0 h1
  have q23 := wordBflyInverse_cong_of_inputs (p := p) (p0i := p0i)
    (s := s23) (inv2 := inv2) (winv := w23)
    (a := xw.a2) (b := xw.a3) (A := xp.a2) (B := xp.a3)
    hp0 hpodd hp0i h2 hs23 ha2 ha2p ha3 ha3p h2c h3
  have q45 := wordBflyInverse_cong_of_inputs (p := p) (p0i := p0i)
    (s := s45) (inv2 := inv2) (winv := w45)
    (a := xw.a4) (b := xw.a5) (A := xp.a4) (B := xp.a5)
    hp0 hpodd hp0i h2 hs45 ha4 ha4p ha5 ha5p h4 h5
  have q67 := wordBflyInverse_cong_of_inputs (p := p) (p0i := p0i)
    (s := s67) (inv2 := inv2) (winv := w67)
    (a := xw.a6) (b := xw.a7) (A := xp.a6) (B := xp.a7)
    hp0 hpodd hp0i h2 hs67 ha6 ha6p ha7 ha7p h6 h7
  rcases q01 with ⟨q01s, q01d⟩
  rcases q23 with ⟨q23s, q23d⟩
  rcases q45 with ⟨q45s, q45d⟩
  rcases q67 with ⟨q67s, q67d⟩
  unfold invStage1Plain invStage1Word
  dsimp
  exact ⟨q01s, q01d, q23s, q23d, q45s, q45d, q67s, q67d⟩

def invStage2Plain (inv2 w2a w2b : Int) (x : Oct) : Oct :=
  let q02 := ((x.a0 + x.a2) * inv2, (x.a0 - x.a2) * inv2 * w2a)
  let q13 := ((x.a1 + x.a3) * inv2, (x.a1 - x.a3) * inv2 * w2a)
  let q46 := ((x.a4 + x.a6) * inv2, (x.a4 - x.a6) * inv2 * w2b)
  let q57 := ((x.a5 + x.a7) * inv2, (x.a5 - x.a7) * inv2 * w2b)
  { a0 := q02.1, a1 := q13.1, a2 := q02.2, a3 := q13.2,
    a4 := q46.1, a5 := q57.1, a6 := q46.2, a7 := q57.2 }

def invStage2Word (p p0i s2a s2b : Int) (x : Oct) : Oct :=
  let q02 := wordBflyInverse p p0i s2a x.a0 x.a2
  let q13 := wordBflyInverse p p0i s2a x.a1 x.a3
  let q46 := wordBflyInverse p p0i s2b x.a4 x.a6
  let q57 := wordBflyInverse p p0i s2b x.a5 x.a7
  { a0 := q02.1, a1 := q13.1, a2 := q02.2, a3 := q13.2,
    a4 := q46.1, a5 := q57.1, a6 := q46.2, a7 := q57.2 }

theorem invStage2Word_range {p p0i s2a s2b : Int} {x : Oct}
    (hp0 : 0 < p) (hp_le : p ≤ R32 + 1)
    (hr : OctInRange p x)
    (hs2a : 0 ≤ s2a ∧ s2a < p) (hs2b : 0 ≤ s2b ∧ s2b < p) :
    OctInRange p (invStage2Word p p0i s2a s2b x) := by
  rcases hr with ⟨h0, h0p, h1, h1p, h2, h2p, h3, h3p, h4, h4p, h5, h5p, h6, h6p, h7, h7p⟩
  have q02 := wordBflyInverse_range (a := x.a0) (b := x.a2) (p := p)
    (p0i := p0i) (s := s2a) hp0 hp_le h0 h0p h2 h2p hs2a.1 hs2a.2
  have q13 := wordBflyInverse_range (a := x.a1) (b := x.a3) (p := p)
    (p0i := p0i) (s := s2a) hp0 hp_le h1 h1p h3 h3p hs2a.1 hs2a.2
  have q46 := wordBflyInverse_range (a := x.a4) (b := x.a6) (p := p)
    (p0i := p0i) (s := s2b) hp0 hp_le h4 h4p h6 h6p hs2b.1 hs2b.2
  have q57 := wordBflyInverse_range (a := x.a5) (b := x.a7) (p := p)
    (p0i := p0i) (s := s2b) hp0 hp_le h5 h5p h7 h7p hs2b.1 hs2b.2
  rcases q02 with ⟨q02_0, q02_0p, q02_1, q02_1p⟩
  rcases q13 with ⟨q13_0, q13_0p, q13_1, q13_1p⟩
  rcases q46 with ⟨q46_0, q46_0p, q46_1, q46_1p⟩
  rcases q57 with ⟨q57_0, q57_0p, q57_1, q57_1p⟩
  unfold invStage2Word
  dsimp
  exact ⟨q02_0, q02_0p, q13_0, q13_0p, q02_1, q02_1p, q13_1, q13_1p,
    q46_0, q46_0p, q57_0, q57_0p, q46_1, q46_1p, q57_1, q57_1p⟩

theorem invStage2Word_cong {p p0i inv2 s2a s2b w2a w2b : Int} {xp xw : Oct}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (h2 : p ∣ 2 * inv2 - 1)
    (hs2a : p ∣ R32 * (inv2 * w2a) - s2a)
    (hs2b : p ∣ R32 * (inv2 * w2b) - s2b)
    (hx : OctCong p xp xw) (hr : OctInRange p xw) :
    OctCong p (invStage2Plain inv2 w2a w2b xp)
      (invStage2Word p p0i s2a s2b xw) := by
  rcases hx with ⟨h0, h1, h2c, h3, h4, h5, h6, h7⟩
  rcases hr with ⟨ha0, ha0p, ha1, ha1p, ha2, ha2p, ha3, ha3p, ha4, ha4p, ha5, ha5p, ha6, ha6p, ha7, ha7p⟩
  have q02 := wordBflyInverse_cong_of_inputs (p := p) (p0i := p0i)
    (s := s2a) (inv2 := inv2) (winv := w2a)
    (a := xw.a0) (b := xw.a2) (A := xp.a0) (B := xp.a2)
    hp0 hpodd hp0i h2 hs2a ha0 ha0p ha2 ha2p h0 h2c
  have q13 := wordBflyInverse_cong_of_inputs (p := p) (p0i := p0i)
    (s := s2a) (inv2 := inv2) (winv := w2a)
    (a := xw.a1) (b := xw.a3) (A := xp.a1) (B := xp.a3)
    hp0 hpodd hp0i h2 hs2a ha1 ha1p ha3 ha3p h1 h3
  have q46 := wordBflyInverse_cong_of_inputs (p := p) (p0i := p0i)
    (s := s2b) (inv2 := inv2) (winv := w2b)
    (a := xw.a4) (b := xw.a6) (A := xp.a4) (B := xp.a6)
    hp0 hpodd hp0i h2 hs2b ha4 ha4p ha6 ha6p h4 h6
  have q57 := wordBflyInverse_cong_of_inputs (p := p) (p0i := p0i)
    (s := s2b) (inv2 := inv2) (winv := w2b)
    (a := xw.a5) (b := xw.a7) (A := xp.a5) (B := xp.a7)
    hp0 hpodd hp0i h2 hs2b ha5 ha5p ha7 ha7p h5 h7
  rcases q02 with ⟨q02s, q02d⟩
  rcases q13 with ⟨q13s, q13d⟩
  rcases q46 with ⟨q46s, q46d⟩
  rcases q57 with ⟨q57s, q57d⟩
  unfold invStage2Plain invStage2Word
  dsimp
  exact ⟨q02s, q13s, q02d, q13d, q46s, q57s, q46d, q57d⟩

def invStage3Plain (inv2 w3 : Int) (x : Oct) : Oct :=
  let q04 := ((x.a0 + x.a4) * inv2, (x.a0 - x.a4) * inv2 * w3)
  let q15 := ((x.a1 + x.a5) * inv2, (x.a1 - x.a5) * inv2 * w3)
  let q26 := ((x.a2 + x.a6) * inv2, (x.a2 - x.a6) * inv2 * w3)
  let q37 := ((x.a3 + x.a7) * inv2, (x.a3 - x.a7) * inv2 * w3)
  { a0 := q04.1, a1 := q15.1, a2 := q26.1, a3 := q37.1,
    a4 := q04.2, a5 := q15.2, a6 := q26.2, a7 := q37.2 }

def invStage3Word (p p0i s3 : Int) (x : Oct) : Oct :=
  let q04 := wordBflyInverse p p0i s3 x.a0 x.a4
  let q15 := wordBflyInverse p p0i s3 x.a1 x.a5
  let q26 := wordBflyInverse p p0i s3 x.a2 x.a6
  let q37 := wordBflyInverse p p0i s3 x.a3 x.a7
  { a0 := q04.1, a1 := q15.1, a2 := q26.1, a3 := q37.1,
    a4 := q04.2, a5 := q15.2, a6 := q26.2, a7 := q37.2 }

theorem invStage3Word_range {p p0i s3 : Int} {x : Oct}
    (hp0 : 0 < p) (hp_le : p ≤ R32 + 1)
    (hr : OctInRange p x) (hs3 : 0 ≤ s3 ∧ s3 < p) :
    OctInRange p (invStage3Word p p0i s3 x) := by
  rcases hr with ⟨h0, h0p, h1, h1p, h2, h2p, h3, h3p, h4, h4p, h5, h5p, h6, h6p, h7, h7p⟩
  have q04 := wordBflyInverse_range (a := x.a0) (b := x.a4) (p := p)
    (p0i := p0i) (s := s3) hp0 hp_le h0 h0p h4 h4p hs3.1 hs3.2
  have q15 := wordBflyInverse_range (a := x.a1) (b := x.a5) (p := p)
    (p0i := p0i) (s := s3) hp0 hp_le h1 h1p h5 h5p hs3.1 hs3.2
  have q26 := wordBflyInverse_range (a := x.a2) (b := x.a6) (p := p)
    (p0i := p0i) (s := s3) hp0 hp_le h2 h2p h6 h6p hs3.1 hs3.2
  have q37 := wordBflyInverse_range (a := x.a3) (b := x.a7) (p := p)
    (p0i := p0i) (s := s3) hp0 hp_le h3 h3p h7 h7p hs3.1 hs3.2
  rcases q04 with ⟨q04_0, q04_0p, q04_1, q04_1p⟩
  rcases q15 with ⟨q15_0, q15_0p, q15_1, q15_1p⟩
  rcases q26 with ⟨q26_0, q26_0p, q26_1, q26_1p⟩
  rcases q37 with ⟨q37_0, q37_0p, q37_1, q37_1p⟩
  unfold invStage3Word
  dsimp
  exact ⟨q04_0, q04_0p, q15_0, q15_0p, q26_0, q26_0p, q37_0, q37_0p,
    q04_1, q04_1p, q15_1, q15_1p, q26_1, q26_1p, q37_1, q37_1p⟩

theorem invStage3Word_cong {p p0i inv2 s3 w3 : Int} {xp xw : Oct}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (h2 : p ∣ 2 * inv2 - 1)
    (hs3 : p ∣ R32 * (inv2 * w3) - s3)
    (hx : OctCong p xp xw) (hr : OctInRange p xw) :
    OctCong p (invStage3Plain inv2 w3 xp) (invStage3Word p p0i s3 xw) := by
  rcases hx with ⟨h0, h1, h2c, h3, h4, h5, h6, h7⟩
  rcases hr with ⟨ha0, ha0p, ha1, ha1p, ha2, ha2p, ha3, ha3p, ha4, ha4p, ha5, ha5p, ha6, ha6p, ha7, ha7p⟩
  have q04 := wordBflyInverse_cong_of_inputs (p := p) (p0i := p0i)
    (s := s3) (inv2 := inv2) (winv := w3)
    (a := xw.a0) (b := xw.a4) (A := xp.a0) (B := xp.a4)
    hp0 hpodd hp0i h2 hs3 ha0 ha0p ha4 ha4p h0 h4
  have q15 := wordBflyInverse_cong_of_inputs (p := p) (p0i := p0i)
    (s := s3) (inv2 := inv2) (winv := w3)
    (a := xw.a1) (b := xw.a5) (A := xp.a1) (B := xp.a5)
    hp0 hpodd hp0i h2 hs3 ha1 ha1p ha5 ha5p h1 h5
  have q26 := wordBflyInverse_cong_of_inputs (p := p) (p0i := p0i)
    (s := s3) (inv2 := inv2) (winv := w3)
    (a := xw.a2) (b := xw.a6) (A := xp.a2) (B := xp.a6)
    hp0 hpodd hp0i h2 hs3 ha2 ha2p ha6 ha6p h2c h6
  have q37 := wordBflyInverse_cong_of_inputs (p := p) (p0i := p0i)
    (s := s3) (inv2 := inv2) (winv := w3)
    (a := xw.a3) (b := xw.a7) (A := xp.a3) (B := xp.a7)
    hp0 hpodd hp0i h2 hs3 ha3 ha3p ha7 ha7p h3 h7
  rcases q04 with ⟨q04s, q04d⟩
  rcases q15 with ⟨q15s, q15d⟩
  rcases q26 with ⟨q26s, q26d⟩
  rcases q37 with ⟨q37s, q37d⟩
  unfold invStage3Plain invStage3Word
  dsimp
  exact ⟨q04s, q15s, q26s, q37s, q04d, q15d, q26d, q37d⟩

def mpINTT8TailPlain (inv2 w01 w23 w45 w67 w2a w2b w3 : Int) (x : Oct) : Oct :=
  invStage3Plain inv2 w3
    (invStage2Plain inv2 w2a w2b
      (invStage1Plain inv2 w01 w23 w45 w67 x))

def mpINTT8TailWord (p p0i s01 s23 s45 s67 s2a s2b s3 : Int) (x : Oct) : Oct :=
  invStage3Word p p0i s3
    (invStage2Word p p0i s2a s2b
      (invStage1Word p p0i s01 s23 s45 s67 x))

theorem mpINTT8TailWord_range {p p0i s01 s23 s45 s67 s2a s2b s3 : Int} {x : Oct}
    (hp0 : 0 < p) (hp_le : p ≤ R32 + 1)
    (hr : OctInRange p x)
    (hs01 : 0 ≤ s01 ∧ s01 < p) (hs23 : 0 ≤ s23 ∧ s23 < p)
    (hs45 : 0 ≤ s45 ∧ s45 < p) (hs67 : 0 ≤ s67 ∧ s67 < p)
    (hs2a : 0 ≤ s2a ∧ s2a < p) (hs2b : 0 ≤ s2b ∧ s2b < p)
    (hs3 : 0 ≤ s3 ∧ s3 < p) :
    OctInRange p (mpINTT8TailWord p p0i s01 s23 s45 s67 s2a s2b s3 x) := by
  have hr1 := invStage1Word_range (p := p) (p0i := p0i) hp0 hp_le hr hs01 hs23 hs45 hs67
  have hr2 := invStage2Word_range (p := p) (p0i := p0i) hp0 hp_le hr1 hs2a hs2b
  exact invStage3Word_range (p := p) (p0i := p0i) hp0 hp_le hr2 hs3

theorem mpINTT8TailWord_cong {p p0i inv2 : Int}
    {w01 w23 w45 w67 w2a w2b w3 : Int}
    {s01 s23 s45 s67 s2a s2b s3 : Int}
    {xp xw : Oct}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hp_le : p ≤ R32 + 1)
    (h2 : p ∣ 2 * inv2 - 1)
    (h01 : p ∣ R32 * (inv2 * w01) - s01)
    (h23 : p ∣ R32 * (inv2 * w23) - s23)
    (h45 : p ∣ R32 * (inv2 * w45) - s45)
    (h67 : p ∣ R32 * (inv2 * w67) - s67)
    (h2a : p ∣ R32 * (inv2 * w2a) - s2a)
    (h2b : p ∣ R32 * (inv2 * w2b) - s2b)
    (h3 : p ∣ R32 * (inv2 * w3) - s3)
    (hr01 : 0 ≤ s01 ∧ s01 < p) (hr23 : 0 ≤ s23 ∧ s23 < p)
    (hr45 : 0 ≤ s45 ∧ s45 < p) (hr67 : 0 ≤ s67 ∧ s67 < p)
    (hr2a : 0 ≤ s2a ∧ s2a < p) (hr2b : 0 ≤ s2b ∧ s2b < p)
    (hx : OctCong p xp xw) (hr : OctInRange p xw) :
    OctCong p
      (mpINTT8TailPlain inv2 w01 w23 w45 w67 w2a w2b w3 xp)
      (mpINTT8TailWord p p0i s01 s23 s45 s67 s2a s2b s3 xw) := by
  have hr1 := invStage1Word_range (p := p) (p0i := p0i) hp0 hp_le hr hr01 hr23 hr45 hr67
  have hc1 := invStage1Word_cong (p := p) (p0i := p0i) (inv2 := inv2)
    hp0 hpodd hp0i h2 h01 h23 h45 h67 hx hr
  have hr2 := invStage2Word_range (p := p) (p0i := p0i) hp0 hp_le hr1 hr2a hr2b
  have hc2 := invStage2Word_cong (p := p) (p0i := p0i) (inv2 := inv2)
    hp0 hpodd hp0i h2 h2a h2b hc1 hr1
  exact invStage3Word_cong (p := p) (p0i := p0i) (inv2 := inv2)
    hp0 hpodd hp0i h2 h3 hc2 hr2

theorem mpINTT8TailWord_cong_p0 {inv2 : Int}
    {w01 w23 w45 w67 w2a w2b w3 : Int}
    {s01 s23 s45 s67 s2a s2b s3 : Int}
    {xp xw : Oct}
    (h2 : p0 ∣ 2 * inv2 - 1)
    (h01 : p0 ∣ R32 * (inv2 * w01) - s01)
    (h23 : p0 ∣ R32 * (inv2 * w23) - s23)
    (h45 : p0 ∣ R32 * (inv2 * w45) - s45)
    (h67 : p0 ∣ R32 * (inv2 * w67) - s67)
    (h2a : p0 ∣ R32 * (inv2 * w2a) - s2a)
    (h2b : p0 ∣ R32 * (inv2 * w2b) - s2b)
    (h3 : p0 ∣ R32 * (inv2 * w3) - s3)
    (hr01 : 0 ≤ s01 ∧ s01 < p0) (hr23 : 0 ≤ s23 ∧ s23 < p0)
    (hr45 : 0 ≤ s45 ∧ s45 < p0) (hr67 : 0 ≤ s67 ∧ s67 < p0)
    (hr2a : 0 ≤ s2a ∧ s2a < p0) (hr2b : 0 ≤ s2b ∧ s2b < p0)
    (hx : OctCong p0 xp xw) (hr : OctInRange p0 xw) :
    OctCong p0
      (mpINTT8TailPlain inv2 w01 w23 w45 w67 w2a w2b w3 xp)
      (mpINTT8TailWord p0 p0i s01 s23 s45 s67 s2a s2b s3 xw) :=
  mpINTT8TailWord_cong p0_pos p0_odd p0_mont p0_le
    h2 h01 h23 h45 h67 h2a h2b h3
    hr01 hr23 hr45 hr67 hr2a hr2b hx hr

theorem mpINTT8TailWord_range_p0 {s01 s23 s45 s67 s2a s2b s3 : Int} {x : Oct}
    (hr : OctInRange p0 x)
    (hs01 : 0 ≤ s01 ∧ s01 < p0) (hs23 : 0 ≤ s23 ∧ s23 < p0)
    (hs45 : 0 ≤ s45 ∧ s45 < p0) (hs67 : 0 ≤ s67 ∧ s67 < p0)
    (hs2a : 0 ≤ s2a ∧ s2a < p0) (hs2b : 0 ≤ s2b ∧ s2b < p0)
    (hs3 : 0 ≤ s3 ∧ s3 < p0) :
    OctInRange p0 (mpINTT8TailWord p0 p0i s01 s23 s45 s67 s2a s2b s3 x) :=
  mpINTT8TailWord_range p0_pos p0_le hr hs01 hs23 hs45 hs67 hs2a hs2b hs3

end FixedPoint
