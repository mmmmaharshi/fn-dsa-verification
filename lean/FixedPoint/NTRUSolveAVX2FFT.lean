/-
  FixedPoint/NTRUSolveAVX2FFT.lean

  Semantic lane-level model of the AVX2 FFT kernels in `kgen_fxp.c`
  and `kgen_inner.h`: four-lane helpers (`fxr_mul_x4`, `fxr_sqr_x4`,
  `fxr_half_x4`, `fxc_mul_x4`, `avx2_fxr_div_x4`) and the block-loop
  vector kernels `avx2_vect_mul_fft`, `avx2_vect_adj_fft`,
  `avx2_vect_mul_selfadj_fft`, `avx2_vect_div_selfadj_fft`,
  `avx2_vect_norm_fft`, `avx2_vect_invnorm_fft`.

  Each kernel is modeled as processing blocks of four consecutive
  elements of the two half arrays (`re` and `im`), matching the C loop
  `for (i = 0; i < hn; i += 4)`.  The scalar fallback loops are modeled
  separately and every vector kernel is proved equal to its scalar
  reference pointwise.  Register-level intrinsic and lane-permutation
  semantics remain outside this module.
-/

import FixedPoint.NTRUSolveFFTLimbs

namespace FixedPoint

-- Scalar limb multiply used by the fallback `fxr_sqr`.
def fxrSqrLimbs (x : Fxr) : Fxr := fxrMulLimbs x x

theorem signedRaw_fxrSqrLimbs (x : Fxr)
    (hlo : -(2 ^ 63 : Int) ≤ fxrMulModel x x)
    (hhi : fxrMulModel x x < (2 ^ 63 : Int)) :
    signedRaw (fxrSqrLimbs x) = fxrMulModel x x :=
  signedRaw_fxrMulLimbs x x hlo hhi

-- `fxr_of((int32_t)1 << e)` for small nonnegative `e`.
def fxrOfPow2 (e : Nat) : Fxr := fxrOfNat (2 ^ (e + 32))

theorem signedRaw_fxrOfPow2 (e : Nat) (he : e ≤ 30) :
    signedRaw (fxrOfPow2 e) = (2 : Int) ^ (e + 32) := by
  have hlt63 : (2 : Nat) ^ (e + 32) < 2 ^ 63 := by
    have hle : e + 32 ≤ 62 := by omega
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hlt64 : (2 : Nat) ^ (e + 32) < B64 := by
    have h63 : (2 : Nat) ^ 63 = 2 ^ 63 := rfl
    have hB : (2 : Nat) ^ 63 < B64 := by decide
    have hle : 2 ^ (e + 32) ≤ 2 ^ 63 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hlargest : 2 ^ (e + 32) < 9223372036854775808 := by
    have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
    rw [← h63]; exact hlt63
  unfold fxrOfPow2 signedRaw
  rw [raw_fxrOfNat, Nat.mod_eq_of_lt hlt64, if_pos hlargest]
  rw [Int.natCast_pow]
  rfl

-- Four-lane semantic models of the AVX2 helpers.
abbrev Vec4 := Fin 4 → Fxr

def avx2FxrAddX4 (x y : Vec4) : Vec4 := fun i => fxrAdd (x i) (y i)

def avx2FxrSubX4 (x y : Vec4) : Vec4 := fun i => fxrSub (x i) (y i)

def avx2FxrNegX4 (x : Vec4) : Vec4 := fun i => fxrNeg (x i)

def avx2FxrMulX4 (x y : Vec4) : Vec4 := fun i => fxrMulLimbs (x i) (y i)

def avx2FxrSqrX4 (x : Vec4) : Vec4 := fun i => fxrSqrLimbs (x i)

def avx2FxrHalfX4 (x : Vec4) : Vec4 := fun i => fxrHalf (x i)

def avx2FxrDivX4 (x y : Vec4) : Vec4 := fun i => fxrDivFxr (x i) (y i)

def avx2FxcMulX4 (are aim bre bim : Vec4) : Vec4 × Vec4 :=
  let z0 := avx2FxrMulX4 are bre
  let z1 := avx2FxrMulX4 aim bim
  let z2 := avx2FxrMulX4 (avx2FxrAddX4 are aim) (avx2FxrAddX4 bre bim)
  (avx2FxrSubX4 z0 z1, avx2FxrSubX4 z2 (avx2FxrAddX4 z0 z1))

theorem avx2FxcMulX4_lane (are aim bre bim : Vec4) (i : Fin 4) :
    (avx2FxcMulX4 are aim bre bim).1 i =
        (fxcMul ⟨are i, aim i⟩ ⟨bre i, bim i⟩).re ∧
    (avx2FxcMulX4 are aim bre bim).2 i =
        (fxcMul ⟨are i, aim i⟩ ⟨bre i, bim i⟩).im := by
  constructor <;> rfl

theorem avx2FxrHalfX4_signedRaw (x : Vec4) (i : Fin 4) :
    signedRaw (avx2FxrHalfX4 x i) =
      Int.fdiv (signedRaw (x i) + 1) 2 :=
  signedRaw_fxrHalf (x i)

theorem avx2FxrMulX4_signedRaw (x y : Vec4)
    (hlo : ∀ i : Fin 4, -(2 ^ 63 : Int) ≤ fxrMulModel (x i) (y i))
    (hhi : ∀ i : Fin 4, fxrMulModel (x i) (y i) < (2 ^ 63 : Int))
    (i : Fin 4) :
    signedRaw (avx2FxrMulX4 x y i) = fxrMulModel (x i) (y i) :=
  signedRaw_fxrMulLimbs (x i) (y i) (hlo i) (hhi i)

theorem avx2FxrSqrX4_signedRaw (x : Vec4)
    (hlo : ∀ i : Fin 4, -(2 ^ 63 : Int) ≤ fxrMulModel (x i) (x i))
    (hhi : ∀ i : Fin 4, fxrMulModel (x i) (x i) < (2 ^ 63 : Int))
    (i : Fin 4) :
    signedRaw (avx2FxrSqrX4 x i) = fxrMulModel (x i) (x i) :=
  signedRaw_fxrSqrLimbs (x i) (hlo i) (hhi i)

theorem avx2FxrDivX4_signedRaw (x y : Vec4)
    (hlo : ∀ i : Fin 4,
      -(2 ^ 63 : Int) ≤ innerFxrDivModel (signedRaw (x i)) (signedRaw (y i)))
    (hhi : ∀ i : Fin 4,
      innerFxrDivModel (signedRaw (x i)) (signedRaw (y i)) < (2 ^ 63 : Int))
    (i : Fin 4) :
    signedRaw (avx2FxrDivX4 x y i) =
      innerFxrDivModel (signedRaw (x i)) (signedRaw (y i)) :=
  fxrDivFxr_signedRaw (x i) (y i) (hlo i) (hhi i)

-- Block decomposition of an index space of size `4 * m` into
-- `m` blocks of four lanes, matching the C `i += 4` loops.
def blockIndex {α : Type} {m : Nat} (a : Fin (4 * m) → α) (j : Fin m) :
    Fin 4 → α :=
  fun k => a ⟨4 * j.val + k.val, by
    have hj := j.isLt
    have hk := k.isLt
    omega⟩

def blockLane {m : Nat} (i : Fin (4 * m)) : Fin m :=
  ⟨i.val / 4, by
    have hi := i.isLt
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4)]
    omega⟩

def blockSlot {m : Nat} (i : Fin (4 * m)) : Fin 4 :=
  ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩

def packBlocks4 {m : Nat} (f : Fin m → Fin 4 → Fxr) : Fin (4 * m) → Fxr :=
  fun i => f (blockLane i) (blockSlot i)

theorem blockLane_at {m : Nat} (j : Fin m) (k : Fin 4) :
    blockLane (⟨4 * j.val + k.val, by
      have hj := j.isLt
      have hk := k.isLt
      omega⟩ : Fin (4 * m)) = j := by
  apply Fin.ext
  unfold blockLane
  dsimp only
  have hk := k.isLt
  have hkdiv : k.val / 4 = 0 := Nat.div_eq_of_lt hk
  rw [Nat.mul_add_div (by decide : 0 < 4), hkdiv]
  omega

theorem blockSlot_at {m : Nat} (j : Fin m) (k : Fin 4) :
    blockSlot (⟨4 * j.val + k.val, by
      have hj := j.isLt
      have hk := k.isLt
      omega⟩ : Fin (4 * m)) = k := by
  apply Fin.ext
  unfold blockSlot
  dsimp only
  rw [Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt k.isLt

theorem index_eq_block {m : Nat} (i : Fin (4 * m)) :
    i = ⟨4 * (i.val / 4) + i.val % 4, by
      have hi := i.isLt
      have := Nat.div_add_mod i.val 4
      omega⟩ := by
  apply Fin.ext
  dsimp only
  have := Nat.div_add_mod i.val 4
  omega

theorem packBlocks4_apply {m : Nat} (f : Fin m → Fin 4 → Fxr)
    (i : Fin (4 * m)) :
    packBlocks4 f i = f (blockLane i) (blockSlot i) := rfl

theorem blockIndex_apply_slot {α : Type} {m : Nat}
    (a : Fin (4 * m) → α) (i : Fin (4 * m)) :
    blockIndex a (blockLane i) (blockSlot i) = a i := by
  unfold blockIndex blockLane blockSlot
  congr 1
  apply Fin.ext
  dsimp only
  have := Nat.div_add_mod i.val 4
  omega

-- Scalar reference models on the paired re/im half arrays.
def scalarVectMulFFT {hn : Nat}
    (aRe aIm bRe bIm : Fin hn → Fxr) : (Fin hn → Fxr) × (Fin hn → Fxr) :=
  (fun i => (fxcMul ⟨aRe i, aIm i⟩ ⟨bRe i, bIm i⟩).re,
   fun i => (fxcMul ⟨aRe i, aIm i⟩ ⟨bRe i, bIm i⟩).im)

def scalarVectAdjFFT {hn : Nat} (aRe aIm : Fin hn → Fxr) :
    (Fin hn → Fxr) × (Fin hn → Fxr) :=
  (aRe, fun i => fxrNeg (aIm i))

def scalarVectMulSelfadjFFT {hn : Nat}
    (aRe aIm b : Fin hn → Fxr) : (Fin hn → Fxr) × (Fin hn → Fxr) :=
  (fun i => fxrMulLimbs (aRe i) (b i),
   fun i => fxrMulLimbs (aIm i) (b i))

def scalarVectDivSelfadjFFT {hn : Nat}
    (aRe aIm b : Fin hn → Fxr) : (Fin hn → Fxr) × (Fin hn → Fxr) :=
  (fun i => fxrDivFxr (aRe i) (b i),
   fun i => fxrDivFxr (aIm i) (b i))

def scalarVectNormFFT {hn : Nat}
    (aRe aIm bRe bIm : Fin hn → Fxr) : Fin hn → Fxr :=
  fun i => fxrAdd
    (fxrAdd (fxrSqrLimbs (aRe i)) (fxrSqrLimbs (aIm i)))
    (fxrAdd (fxrSqrLimbs (bRe i)) (fxrSqrLimbs (bIm i)))

def scalarVectInvnormFFT {hn : Nat} (fe : Fxr)
    (aRe aIm bRe bIm : Fin hn → Fxr) : Fin hn → Fxr :=
  fun i => fxrDivFxr fe (scalarVectNormFFT aRe aIm bRe bIm i)

-- Four-lane vector kernels over `m` blocks (`hn = 4 * m`).
def avx2VectMulFFT {m : Nat}
    (aRe aIm bRe bIm : Fin (4 * m) → Fxr) : (Fin (4 * m) → Fxr) × (Fin (4 * m) → Fxr) :=
  let res := fun j : Fin m =>
    avx2FxcMulX4 (blockIndex aRe j) (blockIndex aIm j)
      (blockIndex bRe j) (blockIndex bIm j)
  (packBlocks4 (fun j => (res j).1), packBlocks4 (fun j => (res j).2))

def avx2VectAdjFFT {m : Nat}
    (aRe aIm : Fin (4 * m) → Fxr) : (Fin (4 * m) → Fxr) × (Fin (4 * m) → Fxr) :=
  (aRe, packBlocks4 (fun j => avx2FxrNegX4 (blockIndex aIm j)))

def avx2VectMulSelfadjFFT {m : Nat}
    (aRe aIm b : Fin (4 * m) → Fxr) : (Fin (4 * m) → Fxr) × (Fin (4 * m) → Fxr) :=
  (packBlocks4 (fun j => avx2FxrMulX4 (blockIndex aRe j) (blockIndex b j)),
   packBlocks4 (fun j => avx2FxrMulX4 (blockIndex aIm j) (blockIndex b j)))

def avx2VectDivSelfadjFFT {m : Nat}
    (aRe aIm b : Fin (4 * m) → Fxr) : (Fin (4 * m) → Fxr) × (Fin (4 * m) → Fxr) :=
  (packBlocks4 (fun j => avx2FxrDivX4 (blockIndex aRe j) (blockIndex b j)),
   packBlocks4 (fun j => avx2FxrDivX4 (blockIndex aIm j) (blockIndex b j)))

def avx2VectNormFFT {m : Nat}
    (aRe aIm bRe bIm : Fin (4 * m) → Fxr) : Fin (4 * m) → Fxr :=
  packBlocks4 fun j =>
    let y0 := avx2FxrSqrX4 (blockIndex aRe j)
    let y1 := avx2FxrSqrX4 (blockIndex aIm j)
    let y2 := avx2FxrSqrX4 (blockIndex bRe j)
    let y3 := avx2FxrSqrX4 (blockIndex bIm j)
    avx2FxrAddX4 (avx2FxrAddX4 y0 y1) (avx2FxrAddX4 y2 y3)

def avx2VectInvnormFFT {m : Nat} (fe : Fxr)
    (aRe aIm bRe bIm : Fin (4 * m) → Fxr) : Fin (4 * m) → Fxr :=
  packBlocks4 fun j =>
    let y0 := avx2FxrSqrX4 (blockIndex aRe j)
    let y1 := avx2FxrSqrX4 (blockIndex aIm j)
    let y2 := avx2FxrSqrX4 (blockIndex bRe j)
    let y3 := avx2FxrSqrX4 (blockIndex bIm j)
    let yz := avx2FxrAddX4 (avx2FxrAddX4 y0 y1) (avx2FxrAddX4 y2 y3)
    avx2FxrDivX4 (fun _ => fe) yz

-- Pointwise equivalence with the scalar fallback loops.
theorem avx2VectMulFFT_eq_scalar {m : Nat}
    (aRe aIm bRe bIm : Fin (4 * m) → Fxr) (i : Fin (4 * m)) :
    (avx2VectMulFFT aRe aIm bRe bIm).1 i =
        (scalarVectMulFFT aRe aIm bRe bIm).1 i ∧
    (avx2VectMulFFT aRe aIm bRe bIm).2 i =
        (scalarVectMulFFT aRe aIm bRe bIm).2 i := by
  constructor <;>
  · dsimp only [avx2VectMulFFT, scalarVectMulFFT]
    rw [packBlocks4_apply]
    simp only [avx2FxcMulX4, avx2FxrMulX4, avx2FxrAddX4, avx2FxrSubX4,
      blockIndex_apply_slot, fxcMul]

theorem avx2VectAdjFFT_eq_scalar {m : Nat}
    (aRe aIm : Fin (4 * m) → Fxr) (i : Fin (4 * m)) :
    (avx2VectAdjFFT aRe aIm).1 i = (scalarVectAdjFFT aRe aIm).1 i ∧
    (avx2VectAdjFFT aRe aIm).2 i = (scalarVectAdjFFT aRe aIm).2 i := by
  constructor
  · dsimp only [avx2VectAdjFFT, scalarVectAdjFFT]
  · dsimp only [avx2VectAdjFFT, scalarVectAdjFFT]
    rw [packBlocks4_apply]
    simp only [avx2FxrNegX4, blockIndex_apply_slot]

theorem avx2VectMulSelfadjFFT_eq_scalar {m : Nat}
    (aRe aIm b : Fin (4 * m) → Fxr) (i : Fin (4 * m)) :
    (avx2VectMulSelfadjFFT aRe aIm b).1 i =
        (scalarVectMulSelfadjFFT aRe aIm b).1 i ∧
    (avx2VectMulSelfadjFFT aRe aIm b).2 i =
        (scalarVectMulSelfadjFFT aRe aIm b).2 i := by
  constructor <;>
  · dsimp only [avx2VectMulSelfadjFFT, scalarVectMulSelfadjFFT]
    rw [packBlocks4_apply]
    simp only [avx2FxrMulX4, blockIndex_apply_slot]

theorem avx2VectDivSelfadjFFT_eq_scalar {m : Nat}
    (aRe aIm b : Fin (4 * m) → Fxr) (i : Fin (4 * m)) :
    (avx2VectDivSelfadjFFT aRe aIm b).1 i =
        (scalarVectDivSelfadjFFT aRe aIm b).1 i ∧
    (avx2VectDivSelfadjFFT aRe aIm b).2 i =
        (scalarVectDivSelfadjFFT aRe aIm b).2 i := by
  constructor <;>
  · dsimp only [avx2VectDivSelfadjFFT, scalarVectDivSelfadjFFT]
    rw [packBlocks4_apply]
    simp only [avx2FxrDivX4, blockIndex_apply_slot]

theorem avx2VectNormFFT_eq_scalar {m : Nat}
    (aRe aIm bRe bIm : Fin (4 * m) → Fxr) (i : Fin (4 * m)) :
    avx2VectNormFFT aRe aIm bRe bIm i =
      scalarVectNormFFT aRe aIm bRe bIm i := by
  dsimp only [packBlocks4, avx2VectNormFFT, scalarVectNormFFT,
    avx2FxrAddX4, avx2FxrSqrX4]
  simp only [blockIndex_apply_slot]

theorem avx2VectInvnormFFT_eq_scalar {m : Nat} (fe : Fxr)
    (aRe aIm bRe bIm : Fin (4 * m) → Fxr) (i : Fin (4 * m)) :
    avx2VectInvnormFFT fe aRe aIm bRe bIm i =
      scalarVectInvnormFFT fe aRe aIm bRe bIm i := by
  dsimp only [packBlocks4, avx2VectInvnormFFT, scalarVectInvnormFFT,
    scalarVectNormFFT, avx2FxrAddX4, avx2FxrSqrX4, avx2FxrDivX4]
  simp only [blockIndex_apply_slot]

-- Connection of the scalar paired-half division model to the
-- `vectDivSelfadj` rounding bridge in `NTRUSolveFFTLimbs`.
def pairedToFxc {hn : Nat} (aRe aIm : Fin hn → Fxr) : Fin hn → Fxc :=
  fun i => ⟨aRe i, aIm i⟩

theorem scalarVectDivSelfadjFFT_re_eq_vectDivSelfadj {hn : Nat}
    (aRe aIm b : Fin hn → Fxr) (i : Fin hn) :
    (vectDivSelfadj (pairedToFxc aRe aIm) b i).re =
      (scalarVectDivSelfadjFFT aRe aIm b).1 i := rfl

theorem avx2VectDivSelfadjFFT_roundReal_eq_innerRoundDiv {m : Nat}
    (aRe aIm b : Fin (4 * m) → Fxr) (i : Fin (4 * m))
    (hlo : -(2 ^ 63 : Int) ≤
      innerFxrDivModel (signedRaw (aRe i)) (signedRaw (b i)))
    (hhi : innerFxrDivModel (signedRaw (aRe i)) (signedRaw (b i)) < (2 ^ 63 : Int))
    (hrlo : -(2 ^ 63 : Int) ≤
      innerFxrDivModel (signedRaw (aRe i)) (signedRaw (b i)) + 2147483648)
    (hrhi : innerFxrDivModel (signedRaw (aRe i)) (signedRaw (b i)) + 2147483648 <
      (2 ^ 63 : Int)) :
    fxrRoundLimbs ((avx2VectDivSelfadjFFT aRe aIm b).1 i) =
      innerFxrRoundDivArray (fun k => signedRaw (aRe k))
        (fun k => signedRaw (b k)) i := by
  have h := (avx2VectDivSelfadjFFT_eq_scalar aRe aIm b i).1
  rw [h]
  exact fxcRoundReal_div_eq_innerRoundDiv (pairedToFxc aRe aIm) b i hlo hhi hrlo hrhi

theorem avx2VectDivSelfadjFFT_roundImag_eq_innerRoundDiv {m : Nat}
    (aRe aIm b : Fin (4 * m) → Fxr) (i : Fin (4 * m))
    (hlo : -(2 ^ 63 : Int) ≤
      innerFxrDivModel (signedRaw (aIm i)) (signedRaw (b i)))
    (hhi : innerFxrDivModel (signedRaw (aIm i)) (signedRaw (b i)) < (2 ^ 63 : Int))
    (hrlo : -(2 ^ 63 : Int) ≤
      innerFxrDivModel (signedRaw (aIm i)) (signedRaw (b i)) + 2147483648)
    (hrhi : innerFxrDivModel (signedRaw (aIm i)) (signedRaw (b i)) + 2147483648 <
      (2 ^ 63 : Int)) :
    fxrRoundLimbs ((avx2VectDivSelfadjFFT aRe aIm b).2 i) =
      innerFxrRoundDivArray (fun k => signedRaw (aIm k))
        (fun k => signedRaw (b k)) i := by
  have h := (avx2VectDivSelfadjFFT_eq_scalar aRe aIm b i).2
  rw [h]
  exact fxcRoundImag_div_eq_innerRoundDiv (pairedToFxc aRe aIm) b i hlo hhi hrlo hrhi

end FixedPoint
