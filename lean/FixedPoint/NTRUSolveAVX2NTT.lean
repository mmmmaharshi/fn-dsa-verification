import FixedPoint.NTRUSolveWordStage
namespace FixedPoint

abbrev Vec8 := Fin 8 → Int

def avx2Splat (s : Int) : Vec8 := fun _ => s

def avx2MmulX8 (p p0i : Int) (x y : Vec8) : Vec8 :=
  fun i => mpMmulModel (x i) (y i) p p0i

def avx2AddX8 (p : Int) (x y : Vec8) : Vec8 :=
  fun i => mpAddModel (x i) (y i) p

def avx2SubX8 (p : Int) (x y : Vec8) : Vec8 :=
  fun i => mpSubModel (x i) (y i) p

def avx2HalfX8 (p : Int) (x : Vec8) : Vec8 :=
  fun i => mpHalfModel (x i) p

def avx2BflyForward (p p0i s : Int) (x y : Vec8) : Vec8 × Vec8 :=
  let z := avx2MmulX8 p p0i y (avx2Splat s)
  (avx2AddX8 p x z, avx2SubX8 p x z)

def avx2BflyInverse (p p0i s : Int) (x y : Vec8) : Vec8 × Vec8 :=
  let sum := avx2HalfX8 p (avx2AddX8 p x y)
  let diff := avx2MmulX8 p p0i (avx2SubX8 p x y) (avx2Splat s)
  (sum, diff)

theorem avx2BflyForward_lane (p p0i s : Int) (x y : Vec8) (i : Fin 8) :
    (avx2BflyForward p p0i s x y).1 i =
        (wordBflyForward p p0i s (x i) (y i)).1 ∧
      (avx2BflyForward p p0i s x y).2 i =
        (wordBflyForward p p0i s (x i) (y i)).2 := by
  constructor <;> rfl

theorem avx2BflyInverse_lane (p p0i s : Int) (x y : Vec8) (i : Fin 8) :
    (avx2BflyInverse p p0i s x y).1 i =
        (wordBflyInverse p p0i s (x i) (y i)).1 ∧
      (avx2BflyInverse p p0i s x y).2 i =
        (wordBflyInverse p p0i s (x i) (y i)).2 := by
  constructor <;> rfl

theorem avx2BflyForward_range {p p0i s : Int} {x y : Vec8}
    (hp0 : 0 < p) (hp_le : p ≤ R32 + 1)
    (hx0 : ∀ i, 0 ≤ x i) (hxp : ∀ i, x i < p)
    (hy0 : ∀ i, 0 ≤ y i) (hyp : ∀ i, y i < p)
    (hs0 : 0 ≤ s) (hsp : s < p) :
    (∀ i, 0 ≤ (avx2BflyForward p p0i s x y).1 i ∧
      (avx2BflyForward p p0i s x y).1 i < p) ∧
    (∀ i, 0 ≤ (avx2BflyForward p p0i s x y).2 i ∧
      (avx2BflyForward p p0i s x y).2 i < p) := by
  constructor
  · intro i
    have h := wordBflyForward_range (a := x i) (b := y i) (p := p) (p0i := p0i)
      (s := s) hp0 hp_le (hx0 i) (hxp i) (hy0 i) (hyp i) hs0 hsp
    rw [(avx2BflyForward_lane p p0i s x y i).1]
    exact ⟨h.1, h.2.1⟩
  · intro i
    have h := wordBflyForward_range (a := x i) (b := y i) (p := p) (p0i := p0i)
      (s := s) hp0 hp_le (hx0 i) (hxp i) (hy0 i) (hyp i) hs0 hsp
    rw [(avx2BflyForward_lane p p0i s x y i).2]
    exact ⟨h.2.2.1, h.2.2.2⟩

theorem avx2BflyInverse_range {p p0i s : Int} {x y : Vec8}
    (hp0 : 0 < p) (hp_le : p ≤ R32 + 1)
    (hx0 : ∀ i, 0 ≤ x i) (hxp : ∀ i, x i < p)
    (hy0 : ∀ i, 0 ≤ y i) (hyp : ∀ i, y i < p)
    (hs0 : 0 ≤ s) (hsp : s < p) :
    (∀ i, 0 ≤ (avx2BflyInverse p p0i s x y).1 i ∧
      (avx2BflyInverse p p0i s x y).1 i < p) ∧
    (∀ i, 0 ≤ (avx2BflyInverse p p0i s x y).2 i ∧
      (avx2BflyInverse p p0i s x y).2 i < p) := by
  constructor
  · intro i
    have h := wordBflyInverse_range (a := x i) (b := y i) (p := p) (p0i := p0i)
      (s := s) hp0 hp_le (hx0 i) (hxp i) (hy0 i) (hyp i) hs0 hsp
    rw [(avx2BflyInverse_lane p p0i s x y i).1]
    exact ⟨h.1, h.2.1⟩
  · intro i
    have h := wordBflyInverse_range (a := x i) (b := y i) (p := p) (p0i := p0i)
      (s := s) hp0 hp_le (hx0 i) (hxp i) (hy0 i) (hyp i) hs0 hsp
    rw [(avx2BflyInverse_lane p p0i s x y i).2]
    exact ⟨h.2.2.1, h.2.2.2⟩

theorem avx2BflyForward_cong {p p0i s w : Int} {x y : Vec8}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hw : p ∣ R32 * w - s) :
    (∀ i, p ∣ (x i + w * y i) -
      (avx2BflyForward p p0i s x y).1 i) ∧
    (∀ i, p ∣ (x i - w * y i) -
      (avx2BflyForward p p0i s x y).2 i) := by
  constructor
  · intro i
    have h := wordBflyForward_cong (a := x i) (b := y i) (p := p)
      (p0i := p0i) (s := s) (w := w) hp0 hpodd hp0i hw
    rw [(avx2BflyForward_lane p p0i s x y i).1]
    exact h.1
  · intro i
    have h := wordBflyForward_cong (a := x i) (b := y i) (p := p)
      (p0i := p0i) (s := s) (w := w) hp0 hpodd hp0i hw
    rw [(avx2BflyForward_lane p p0i s x y i).2]
    exact h.2

theorem avx2BflyInverse_cong {p p0i s inv2 winv : Int} {x y : Vec8}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (h2 : p ∣ 2 * inv2 - 1)
    (hs : p ∣ R32 * (inv2 * winv) - s)
    (hx0 : ∀ i, 0 ≤ x i) (hxp : ∀ i, x i < p)
    (hy0 : ∀ i, 0 ≤ y i) (hyp : ∀ i, y i < p) :
    (∀ i, p ∣ (x i + y i) * inv2 -
      (avx2BflyInverse p p0i s x y).1 i) ∧
    (∀ i, p ∣ (x i - y i) * inv2 * winv -
      (avx2BflyInverse p p0i s x y).2 i) := by
  constructor
  · intro i
    have h := wordBflyInverse_cong (a := x i) (b := y i) (p := p)
      (p0i := p0i) (s := s) (inv2 := inv2) (winv := winv)
      hp0 hpodd hp0i h2 hs (hx0 i) (hxp i) (hy0 i) (hyp i)
    rw [(avx2BflyInverse_lane p p0i s x y i).1]
    exact h.1
  · intro i
    have h := wordBflyInverse_cong (a := x i) (b := y i) (p := p)
      (p0i := p0i) (s := s) (inv2 := inv2) (winv := winv)
      hp0 hpodd hp0i h2 hs (hx0 i) (hxp i) (hy0 i) (hyp i)
    rw [(avx2BflyInverse_lane p p0i s x y i).2]
    exact h.2

-- A complete SIMD radix-2 block layer: each block index k processes
-- eight contiguous left-half words against eight right-half words.
def avx2StageForward (p p0i : Int) {g : Nat} (s : Fin g → Int)
    (x y : Fin g → Vec8) : (Fin g → Vec8) × (Fin g → Vec8) :=
  ((fun k => (avx2BflyForward p p0i (s k) (x k) (y k)).1),
   (fun k => (avx2BflyForward p p0i (s k) (x k) (y k)).2))

def avx2StageInverse (p p0i : Int) {g : Nat} (s : Fin g → Int)
    (x y : Fin g → Vec8) : (Fin g → Vec8) × (Fin g → Vec8) :=
  ((fun k => (avx2BflyInverse p p0i (s k) (x k) (y k)).1),
   (fun k => (avx2BflyInverse p p0i (s k) (x k) (y k)).2))

theorem avx2StageForward_apply (p p0i : Int) {g : Nat} (s : Fin g → Int)
    (x y : Fin g → Vec8) (k : Fin g) :
    (avx2StageForward p p0i s x y).1 k =
      (fun i => (wordBflyForward p p0i (s k) (x k i) (y k i)).1) ∧
    (avx2StageForward p p0i s x y).2 k =
      (fun i => (wordBflyForward p p0i (s k) (x k i) (y k i)).2) := by
  constructor <;> rfl

theorem avx2StageInverse_apply (p p0i : Int) {g : Nat} (s : Fin g → Int)
    (x y : Fin g → Vec8) (k : Fin g) :
    (avx2StageInverse p p0i s x y).1 k =
      (fun i => (wordBflyInverse p p0i (s k) (x k i) (y k i)).1) ∧
    (avx2StageInverse p p0i s x y).2 k =
      (fun i => (wordBflyInverse p p0i (s k) (x k i) (y k i)).2) := by
  constructor <;> rfl

theorem avx2StageForward_range {p p0i : Int} {g : Nat} {s : Fin g → Int}
    {x y : Fin g → Vec8}
    (hp0 : 0 < p) (hp_le : p ≤ R32 + 1)
    (hs0 : ∀ k, 0 ≤ s k) (hsp : ∀ k, s k < p)
    (hx0 : ∀ k i, 0 ≤ x k i) (hxp : ∀ k i, x k i < p)
    (hy0 : ∀ k i, 0 ≤ y k i) (hyp : ∀ k i, y k i < p) :
    (∀ k i, 0 ≤ (avx2StageForward p p0i s x y).1 k i ∧
      (avx2StageForward p p0i s x y).1 k i < p) ∧
    (∀ k i, 0 ≤ (avx2StageForward p p0i s x y).2 k i ∧
      (avx2StageForward p p0i s x y).2 k i < p) := by
  constructor
  · intro k i
    have h := (avx2BflyForward_range (p := p) (p0i := p0i) (s := s k)
      (x := x k) (y := y k) hp0 hp_le
      (fun j => hx0 k j) (fun j => hxp k j)
      (fun j => hy0 k j) (fun j => hyp k j) (hs0 k) (hsp k)).1 i
    exact h
  · intro k i
    have h := (avx2BflyForward_range (p := p) (p0i := p0i) (s := s k)
      (x := x k) (y := y k) hp0 hp_le
      (fun j => hx0 k j) (fun j => hxp k j)
      (fun j => hy0 k j) (fun j => hyp k j) (hs0 k) (hsp k)).2 i
    exact h

theorem avx2StageInverse_range {p p0i : Int} {g : Nat} {s : Fin g → Int}
    {x y : Fin g → Vec8}
    (hp0 : 0 < p) (hp_le : p ≤ R32 + 1)
    (hs0 : ∀ k, 0 ≤ s k) (hsp : ∀ k, s k < p)
    (hx0 : ∀ k i, 0 ≤ x k i) (hxp : ∀ k i, x k i < p)
    (hy0 : ∀ k i, 0 ≤ y k i) (hyp : ∀ k i, y k i < p) :
    (∀ k i, 0 ≤ (avx2StageInverse p p0i s x y).1 k i ∧
      (avx2StageInverse p p0i s x y).1 k i < p) ∧
    (∀ k i, 0 ≤ (avx2StageInverse p p0i s x y).2 k i ∧
      (avx2StageInverse p p0i s x y).2 k i < p) := by
  constructor
  · intro k i
    have h := (avx2BflyInverse_range (p := p) (p0i := p0i) (s := s k)
      (x := x k) (y := y k) hp0 hp_le
      (fun j => hx0 k j) (fun j => hxp k j)
      (fun j => hy0 k j) (fun j => hyp k j) (hs0 k) (hsp k)).1 i
    exact h
  · intro k i
    have h := (avx2BflyInverse_range (p := p) (p0i := p0i) (s := s k)
      (x := x k) (y := y k) hp0 hp_le
      (fun j => hx0 k j) (fun j => hxp k j)
      (fun j => hy0 k j) (fun j => hyp k j) (hs0 k) (hsp k)).2 i
    exact h

theorem avx2StageForward_cong {p p0i : Int} {g : Nat}
    {s : Fin g → Int} {w : Fin g → Int} {x y : Fin g → Vec8}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (hw : ∀ k, p ∣ R32 * (w k) - s k) :
    (∀ k i, p ∣ (x k i + w k * y k i) -
      (avx2StageForward p p0i s x y).1 k i) ∧
    (∀ k i, p ∣ (x k i - w k * y k i) -
      (avx2StageForward p p0i s x y).2 k i) := by
  constructor
  · intro k i
    have h := (avx2BflyForward_cong (p := p) (p0i := p0i) (s := s k)
      (w := w k) (x := x k) (y := y k) hp0 hpodd hp0i (hw k)).1 i
    exact h
  · intro k i
    have h := (avx2BflyForward_cong (p := p) (p0i := p0i) (s := s k)
      (w := w k) (x := x k) (y := y k) hp0 hpodd hp0i (hw k)).2 i
    exact h

theorem avx2StageInverse_cong {p p0i : Int} {g : Nat}
    {s : Fin g → Int} {winv : Fin g → Int} {x y : Fin g → Vec8} {inv2 : Int}
    (hp0 : 0 < p) (hpodd : p % 2 = 1) (hp0i : R32 ∣ p * p0i + 1)
    (h2 : p ∣ 2 * inv2 - 1)
    (hs : ∀ k, p ∣ R32 * (inv2 * winv k) - s k)
    (hx0 : ∀ k i, 0 ≤ x k i) (hxp : ∀ k i, x k i < p)
    (hy0 : ∀ k i, 0 ≤ y k i) (hyp : ∀ k i, y k i < p) :
    (∀ k i, p ∣ (x k i + y k i) * inv2 -
      (avx2StageInverse p p0i s x y).1 k i) ∧
    (∀ k i, p ∣ (x k i - y k i) * inv2 * winv k -
      (avx2StageInverse p p0i s x y).2 k i) := by
  constructor
  · intro k i
    have h := (avx2BflyInverse_cong (p := p) (p0i := p0i) (s := s k)
      (inv2 := inv2) (winv := winv k) (x := x k) (y := y k)
      hp0 hpodd hp0i h2 (hs k)
      (fun j => hx0 k j) (fun j => hxp k j)
      (fun j => hy0 k j) (fun j => hyp k j)).1 i
    exact h
  · intro k i
    have h := (avx2BflyInverse_cong (p := p) (p0i := p0i) (s := s k)
      (inv2 := inv2) (winv := winv k) (x := x k) (y := y k)
      hp0 hpodd hp0i h2 (hs k)
      (fun j => hx0 k j) (fun j => hxp k j)
      (fun j => hy0 k j) (fun j => hyp k j)).2 i
    exact h

-- Concrete modulus p0 corollaries.
theorem avx2BflyForward_cong_p0 {s w : Int} {x y : Vec8}
    (hw : p0 ∣ R32 * w - s) :
    (∀ i, p0 ∣ (x i + w * y i) -
      (avx2BflyForward p0 p0i s x y).1 i) ∧
    (∀ i, p0 ∣ (x i - w * y i) -
      (avx2BflyForward p0 p0i s x y).2 i) :=
  avx2BflyForward_cong p0_pos p0_odd p0_mont hw

theorem avx2StageForward_cong_p0 {g : Nat} {s w : Fin g → Int}
    {x y : Fin g → Vec8} (hw : ∀ k, p0 ∣ R32 * (w k) - s k) :
    (∀ k i, p0 ∣ (x k i + w k * y k i) -
      (avx2StageForward p0 p0i s x y).1 k i) ∧
    (∀ k i, p0 ∣ (x k i - w k * y k i) -
      (avx2StageForward p0 p0i s x y).2 k i) :=
  avx2StageForward_cong p0_pos p0_odd p0_mont hw

end FixedPoint
