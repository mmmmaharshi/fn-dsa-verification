import FixedPoint.NTRUSolveAVX2NTT
import FixedPoint.NTRUSolveRevNTT
namespace FixedPoint

structure Oct where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a5 : Int
  a6 : Int
  a7 : Int

def OctCong (p : Int) (xp xw : Oct) : Prop :=
  p ∣ xp.a0 - xw.a0 ∧ p ∣ xp.a1 - xw.a1 ∧
  p ∣ xp.a2 - xw.a2 ∧ p ∣ xp.a3 - xw.a3 ∧
  p ∣ xp.a4 - xw.a4 ∧ p ∣ xp.a5 - xw.a5 ∧
  p ∣ xp.a6 - xw.a6 ∧ p ∣ xp.a7 - xw.a7

theorem wordBfly_cong_of_inputs {p p0i s w a b aw bw : Int}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hw : p ∣ R32 * w - s)
    (ha : p ∣ aw - a) (hb : p ∣ bw - b) :
    p ∣ (aw + w * bw) - (wordBflyForward p p0i s a b).1 ∧
    p ∣ (aw - w * bw) - (wordBflyForward p p0i s a b).2 := by
  have hout := wordBflyForward_cong (a := a) (b := b) (p := p)
    (p0i := p0i) (s := s) (w := w) hp0 hpodd hp0i hw
  have hadd := dvd_lin_add (p := p) (A := aw) (a := a) (B := bw) (b := b)
    (w := w) ha hb
  have hsub := dvd_lin_sub (p := p) (A := aw) (a := a) (B := bw) (b := b)
    (w := w) ha hb
  exact ⟨dvd_sub_trans hadd hout.1, dvd_sub_trans hsub hout.2⟩

def stage1Plain (w : Int) (x : Oct) : Oct :=
  let q04 := (x.a0 + w * x.a4, x.a0 - w * x.a4)
  let q15 := (x.a1 + w * x.a5, x.a1 - w * x.a5)
  let q26 := (x.a2 + w * x.a6, x.a2 - w * x.a6)
  let q37 := (x.a3 + w * x.a7, x.a3 - w * x.a7)
  { a0 := q04.1, a1 := q15.1, a2 := q26.1, a3 := q37.1
    a4 := q04.2, a5 := q15.2, a6 := q26.2, a7 := q37.2 }

def stage1Word (p p0i s : Int) (x : Oct) : Oct :=
  let q04 := wordBflyForward p p0i s x.a0 x.a4
  let q15 := wordBflyForward p p0i s x.a1 x.a5
  let q26 := wordBflyForward p p0i s x.a2 x.a6
  let q37 := wordBflyForward p p0i s x.a3 x.a7
  { a0 := q04.1, a1 := q15.1, a2 := q26.1, a3 := q37.1
    a4 := q04.2, a5 := q15.2, a6 := q26.2, a7 := q37.2 }

theorem stage1Word_cong {p p0i s w : Int} {xp xw : Oct}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hw : p ∣ R32 * w - s) (hx : OctCong p xp xw) :
    OctCong p (stage1Plain w xp) (stage1Word p p0i s xw) := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have q04 := wordBfly_cong_of_inputs (p := p) (p0i := p0i)
    (s := s) (w := w) hp0 hpodd hp0i hw h0 h4
  have q15 := wordBfly_cong_of_inputs (p := p) (p0i := p0i)
    (s := s) (w := w) hp0 hpodd hp0i hw h1 h5
  have q26 := wordBfly_cong_of_inputs (p := p) (p0i := p0i)
    (s := s) (w := w) hp0 hpodd hp0i hw h2 h6
  have q37 := wordBfly_cong_of_inputs (p := p) (p0i := p0i)
    (s := s) (w := w) hp0 hpodd hp0i hw h3 h7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [stage1Plain, stage1Word, q04]
  · simp [stage1Plain, stage1Word, q15]
  · simp [stage1Plain, stage1Word, q26]
  · simp [stage1Plain, stage1Word, q37]
  · simp [stage1Plain, stage1Word, q04]
  · simp [stage1Plain, stage1Word, q15]
  · simp [stage1Plain, stage1Word, q26]
  · simp [stage1Plain, stage1Word, q37]

def stage2Plain (w2a w2b : Int) (x : Oct) : Oct :=
  let q02 := (x.a0 + w2a * x.a2, x.a0 - w2a * x.a2)
  let q13 := (x.a1 + w2a * x.a3, x.a1 - w2a * x.a3)
  let q46 := (x.a4 + w2b * x.a6, x.a4 - w2b * x.a6)
  let q57 := (x.a5 + w2b * x.a7, x.a5 - w2b * x.a7)
  { a0 := q02.1, a1 := q13.1, a2 := q02.2, a3 := q13.2
    a4 := q46.1, a5 := q57.1, a6 := q46.2, a7 := q57.2 }

def stage2Word (p p0i s2a s2b : Int) (x : Oct) : Oct :=
  let q02 := wordBflyForward p p0i s2a x.a0 x.a2
  let q13 := wordBflyForward p p0i s2a x.a1 x.a3
  let q46 := wordBflyForward p p0i s2b x.a4 x.a6
  let q57 := wordBflyForward p p0i s2b x.a5 x.a7
  { a0 := q02.1, a1 := q13.1, a2 := q02.2, a3 := q13.2
    a4 := q46.1, a5 := q57.1, a6 := q46.2, a7 := q57.2 }

theorem stage2Word_cong {p p0i s2a s2b w2a w2b : Int} {xp xw : Oct}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hwa : p ∣ R32 * w2a - s2a) (hwb : p ∣ R32 * w2b - s2b)
    (hx : OctCong p xp xw) :
    OctCong p (stage2Plain w2a w2b xp) (stage2Word p p0i s2a s2b xw) := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have q02 := wordBfly_cong_of_inputs (p := p) (p0i := p0i)
    (s := s2a) (w := w2a) hp0 hpodd hp0i hwa h0 h2
  have q13 := wordBfly_cong_of_inputs (p := p) (p0i := p0i)
    (s := s2a) (w := w2a) hp0 hpodd hp0i hwa h1 h3
  have q46 := wordBfly_cong_of_inputs (p := p) (p0i := p0i)
    (s := s2b) (w := w2b) hp0 hpodd hp0i hwb h4 h6
  have q57 := wordBfly_cong_of_inputs (p := p) (p0i := p0i)
    (s := s2b) (w := w2b) hp0 hpodd hp0i hwb h5 h7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [stage2Plain, stage2Word, q02]
  · simp [stage2Plain, stage2Word, q13]
  · simp [stage2Plain, stage2Word, q02]
  · simp [stage2Plain, stage2Word, q13]
  · simp [stage2Plain, stage2Word, q46]
  · simp [stage2Plain, stage2Word, q57]
  · simp [stage2Plain, stage2Word, q46]
  · simp [stage2Plain, stage2Word, q57]

def stage3Plain (w3a w3b w3c w3d : Int) (x : Oct) : Oct :=
  let q01 := (x.a0 + w3a * x.a1, x.a0 - w3a * x.a1)
  let q23 := (x.a2 + w3b * x.a3, x.a2 - w3b * x.a3)
  let q45 := (x.a4 + w3c * x.a5, x.a4 - w3c * x.a5)
  let q67 := (x.a6 + w3d * x.a7, x.a6 - w3d * x.a7)
  { a0 := q01.1, a1 := q01.2, a2 := q23.1, a3 := q23.2
    a4 := q45.1, a5 := q45.2, a6 := q67.1, a7 := q67.2 }

def stage3Word (p p0i s3a s3b s3c s3d : Int) (x : Oct) : Oct :=
  let q01 := wordBflyForward p p0i s3a x.a0 x.a1
  let q23 := wordBflyForward p p0i s3b x.a2 x.a3
  let q45 := wordBflyForward p p0i s3c x.a4 x.a5
  let q67 := wordBflyForward p p0i s3d x.a6 x.a7
  { a0 := q01.1, a1 := q01.2, a2 := q23.1, a3 := q23.2
    a4 := q45.1, a5 := q45.2, a6 := q67.1, a7 := q67.2 }

theorem stage3Word_cong {p p0i s3a s3b s3c s3d w3a w3b w3c w3d : Int}
    {xp xw : Oct}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hwa : p ∣ R32 * w3a - s3a) (hwb : p ∣ R32 * w3b - s3b)
    (hwc : p ∣ R32 * w3c - s3c) (hwd : p ∣ R32 * w3d - s3d)
    (hx : OctCong p xp xw) :
    OctCong p (stage3Plain w3a w3b w3c w3d xp)
      (stage3Word p p0i s3a s3b s3c s3d xw) := by
  rcases hx with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have q01 := wordBfly_cong_of_inputs (p := p) (p0i := p0i)
    (s := s3a) (w := w3a) hp0 hpodd hp0i hwa h0 h1
  have q23 := wordBfly_cong_of_inputs (p := p) (p0i := p0i)
    (s := s3b) (w := w3b) hp0 hpodd hp0i hwb h2 h3
  have q45 := wordBfly_cong_of_inputs (p := p) (p0i := p0i)
    (s := s3c) (w := w3c) hp0 hpodd hp0i hwc h4 h5
  have q67 := wordBfly_cong_of_inputs (p := p) (p0i := p0i)
    (s := s3d) (w := w3d) hp0 hpodd hp0i hwd h6 h7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [stage3Plain, stage3Word, q01]
  · simp [stage3Plain, stage3Word, q01]
  · simp [stage3Plain, stage3Word, q23]
  · simp [stage3Plain, stage3Word, q23]
  · simp [stage3Plain, stage3Word, q45]
  · simp [stage3Plain, stage3Word, q45]
  · simp [stage3Plain, stage3Word, q67]
  · simp [stage3Plain, stage3Word, q67]

def mpNTT8TailPlain (w1 w2a w2b w3a w3b w3c w3d : Int) (x : Oct) : Oct :=
  stage3Plain w3a w3b w3c w3d
    (stage2Plain w2a w2b (stage1Plain w1 x))

def mpNTT8TailWord (p p0i s1 s2a s2b s3a s3b s3c s3d : Int) (x : Oct) : Oct :=
  stage3Word p p0i s3a s3b s3c s3d
    (stage2Word p p0i s2a s2b (stage1Word p p0i s1 x))

theorem mpNTT8TailWord_cong {p p0i : Int}
    {w1 w2a w2b w3a w3b w3c w3d : Int}
    {s1 s2a s2b s3a s3b s3c s3d : Int}
    {xp xw : Oct}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (h1 : p ∣ R32 * w1 - s1)
    (h2a : p ∣ R32 * w2a - s2a) (h2b : p ∣ R32 * w2b - s2b)
    (h3a : p ∣ R32 * w3a - s3a) (h3b : p ∣ R32 * w3b - s3b)
    (h3c : p ∣ R32 * w3c - s3c) (h3d : p ∣ R32 * w3d - s3d)
    (hx : OctCong p xp xw) :
    OctCong p (mpNTT8TailPlain w1 w2a w2b w3a w3b w3c w3d xp)
      (mpNTT8TailWord p p0i s1 s2a s2b s3a s3b s3c s3d xw) := by
  have hstage1 := stage1Word_cong (p := p) (p0i := p0i)
    (s := s1) (w := w1) hp0 hpodd hp0i h1 hx
  have hstage2 := stage2Word_cong (p := p) (p0i := p0i)
    (s2a := s2a) (s2b := s2b) (w2a := w2a) (w2b := w2b)
    hp0 hpodd hp0i h2a h2b hstage1
  exact stage3Word_cong (p := p) (p0i := p0i)
    (s3a := s3a) (s3b := s3b) (s3c := s3c) (s3d := s3d)
    (w3a := w3a) (w3b := w3b) (w3c := w3c) (w3d := w3d)
    hp0 hpodd hp0i h3a h3b h3c h3d hstage2

theorem mpNTT8TailWord_cong_p0
    {w1 w2a w2b w3a w3b w3c w3d : Int}
    {s1 s2a s2b s3a s3b s3c s3d : Int}
    {xp xw : Oct}
    (h1 : p0 ∣ R32 * w1 - s1)
    (h2a : p0 ∣ R32 * w2a - s2a) (h2b : p0 ∣ R32 * w2b - s2b)
    (h3a : p0 ∣ R32 * w3a - s3a) (h3b : p0 ∣ R32 * w3b - s3b)
    (h3c : p0 ∣ R32 * w3c - s3c) (h3d : p0 ∣ R32 * w3d - s3d)
    (hx : OctCong p0 xp xw) :
    OctCong p0 (mpNTT8TailPlain w1 w2a w2b w3a w3b w3c w3d xp)
      (mpNTT8TailWord p0 p0i s1 s2a s2b s3a s3b s3c s3d xw) :=
  mpNTT8TailWord_cong p0_pos p0_odd p0_mont
    h1 h2a h2b h3a h3b h3c h3d hx

end FixedPoint
