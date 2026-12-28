/-
  FixedPoint/NTRUSolveAVX2FFTFull.lean

  Full semantic models of the AVX2 forward and inverse FFT schedules
  in `kgen_fxp.c` (`avx2_vect_FFT`, `avx2_vect_iFFT`) on the flat complex
  array `Fin (2^(logn-1)) -> Fxc`.

  The scalar `vect_FFT`/`vect_iFFT` loops are modeled stage by stage.
  The AVX2 path uses four-lane vector stages for `lm = 1 .. logn-3`
  (forward) and `lm = logn-3 .. 1` (inverse), together with the fused
  eight-word `fxp_FFT4`/`fxp_iFFT4` kernels for the remaining two
  stages.  Both AVX2 branches are proved pointwise equal to the scalar
  flat schedules; the `logn < 4` fallback is the scalar loop itself.
-/

import FixedPoint.NTRUSolveAVX2FFT4
import FixedPoint.NTRUSolveFFTTable

namespace FixedPoint

def flatFFTSize (logn : Nat) : Nat := 2 ^ (logn - 1)

theorem flatStage_size_eq (logn lm : Nat) (h1 : 1 ≤ lm) (h2 : lm < logn) :
    2 ^ (lm - 1) * (2 * 2 ^ (logn - 1 - lm)) = flatFFTSize logn := by
  unfold flatFFTSize
  have hstep : 2 * 2 ^ (logn - 1 - lm) = 2 ^ (logn - lm) := by
    rw [show logn - lm = (logn - 1 - lm) + 1 by omega, Nat.pow_succ,
      Nat.mul_comm]
  rw [hstep, ← Nat.pow_add]
  congr 1
  omega

private theorem div_lt_of_mul_eq {j t hm n : Nat} (ht : 0 < t)
    (hsize : hm * t = n) (hj : j < n) : j / t < hm := by
  rw [Nat.div_lt_iff_lt_mul ht]
  rw [← hsize] at hj
  exact hj

private theorem two_pow_dvd_of_le {d e : Nat} (h : d ≤ e) :
    2 ^ d ∣ 2 ^ e := by
  have he : e = d + (e - d) := by omega
  rw [he, Nat.pow_add]
  exact ⟨2 ^ (e - d), by rw [Nat.mul_comm]⟩

private theorem four_dvd_two_pow_of_two_le {e : Nat} (h : 2 ≤ e) :
    4 ∣ 2 ^ e := by
  have h43 : (4 : Nat) = 2 ^ 2 := by decide
  rw [h43]
  exact two_pow_dvd_of_le h

private theorem eight_dvd_two_pow_of_three_le {e : Nat} (h : 3 ≤ e) :
    8 ∣ 2 ^ e := by
  have h83 : (8 : Nat) = 2 ^ 3 := by decide
  rw [h83]
  exact two_pow_dvd_of_le h

private theorem four_mul_div_eq_sub_mod (a : Nat) :
    4 * (a / 4) = a - a % 4 := by
  have hdm := Nat.div_add_mod a 4
  omega

private theorem four_lane_base_add_four_le {a b : Nat} (hlt : a < b)
    (h4 : 4 ∣ b) : a - a % 4 + 4 ≤ b := by
  have hb : b = 4 * (b / 4) := (Nat.mul_div_cancel' h4).symm
  have hdiv : a / 4 < b / 4 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4)]
    rw [Nat.mul_comm (b / 4) 4, ← hb]
    exact hlt
  have hsub : a - a % 4 = 4 * (a / 4) :=
    (four_mul_div_eq_sub_mod a).symm
  rw [hsub, show 4 * (a / 4) + 4 = 4 * (a / 4 + 1) by
    rw [Nat.left_distrib, Nat.mul_one], hb]
  exact Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hdiv)

-- Scalar flat stage with a generic butterfly and twiddle function.
def flatStageButterfly (logn lm : Nat) (h1 : 1 ≤ lm) (h2 : lm < logn)
    (bf : Fxc → Fxc → Fxc → Fxc × Fxc) (tw : Nat → Fxc)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  fun j =>
    let hm := 2 ^ (lm - 1)
    let ht := 2 ^ (logn - 1 - lm)
    let t := 2 * ht
    let block := j.val / t
    let r := j.val % t
    have htpos : 0 < t := by
      dsimp only [t, ht]
      exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have hsize : hm * t = flatFFTSize logn :=
      flatStage_size_eq logn lm h1 h2
    have hblock : block < hm := div_lt_of_mul_eq htpos hsize j.isLt
    let s := tw (2 ^ lm + block)
    if hr : r < ht then
      let x := a j
      let y : Fxc := a ⟨j.val + ht, by
        have hj_eq : j.val = block * t + r := by
          have hdm := Nat.div_add_mod j.val t
          rw [Nat.mul_comm t block] at hdm
          exact hdm.symm
        have ht2 : t = ht + ht := by
          dsimp only [t]
          omega
        have hlt1 : block * t + r + ht < block * t + t := by omega
        have hlt2 : block * t + r + ht < (block + 1) * t := by
          rw [Nat.succ_mul]
          exact hlt1
        have hle : (block + 1) * t ≤ hm * t :=
          Nat.mul_le_mul_right t (Nat.succ_le_of_lt hblock)
        have hcalc : block * t + r + ht < hm * t :=
          Nat.lt_of_lt_of_le hlt2 hle
        rw [hj_eq, ← hsize]
        exact hcalc
      ⟩
      (bf s x y).1
    else
      let x : Fxc :=
        a ⟨j.val - ht, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      let y := a j
      (bf s x y).2

def flatStageForward (logn lm : Nat) (h1 : 1 ≤ lm) (h2 : lm < logn)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  flatStageButterfly logn lm h1 h2
    (fun s x y => fftButterflyForward s x y) gmAt a

def flatStageInverse (logn lm : Nat) (h1 : 1 ≤ lm) (h2 : lm < logn)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  flatStageButterfly logn lm h1 h2
    (fun s x y => fftButterflyInverse s x y)
    (fun idx => fxcConj (gmAt idx)) a

-- Vector stage schedule for the forward AVX2 loops (`lm <= logn-3`).
def loadVec4 {n : Nat} (a : Fin n → Fxc) (base : Nat) (h : base + 4 ≤ n) :
    Vec4C :=
  fun k => a ⟨base + k.val, by
    have hk := k.isLt
    omega⟩

theorem loadVec4_apply {n : Nat} (a : Fin n → Fxc) (base : Nat)
    (h : base + 4 ≤ n) (k : Fin 4) :
    loadVec4 a base h k = a ⟨base + k.val, by
      have hk := k.isLt
      omega⟩ := rfl

def fourLaneForwardAt {n : Nat} (a : Fin n → Fxc) (base ht : Nat)
    (hbx : base + 4 ≤ n) (hby : base + ht + 4 ≤ n) (s : Fxc) :
    Vec4C × Vec4C :=
  let xLane := loadVec4 a base hbx
  let yLane := loadVec4 a (base + ht) hby
  let yMul := vec4MulC yLane (fun _ => s)
  (vec4AddC xLane yMul, vec4SubC xLane yMul)

def fourLaneInverseAt {n : Nat} (a : Fin n → Fxc) (base ht : Nat)
    (hbx : base + 4 ≤ n) (hby : base + ht + 4 ≤ n) (s : Fxc) :
    Vec4C × Vec4C :=
  let xLane := loadVec4 a base hbx
  let yLane := loadVec4 a (base + ht) hby
  let halfSum := vec4HalfC (vec4AddC xLane yLane)
  let halfDiff := vec4HalfC (vec4SubC xLane yLane)
  (halfSum, vec4MulC halfDiff (fun _ => fxcConj s))

def flatVectorStage (inv : Bool) (logn lm : Nat) (h1 : 1 ≤ lm)
    (h2 : lm ≤ logn - 3)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  fun j =>
    let hlt : lm < logn := by omega
    let hm := 2 ^ (lm - 1)
    let ht := 2 ^ (logn - 1 - lm)
    let t := 2 * ht
    let block := j.val / t
    let r := j.val % t
    have htpos : 0 < t := by
      dsimp only [t, ht]
      exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have hr_lt : r < t := Nat.mod_lt _ htpos
    have hsize : hm * t = flatFFTSize logn :=
      flatStage_size_eq logn lm h1 hlt
    have hblock : block < hm := div_lt_of_mul_eq htpos hsize j.isLt
    have h4ht : 4 ∣ ht := by
      dsimp only [ht]
      apply four_dvd_two_pow_of_two_le
      omega
    have hle_total : block * t + t ≤ flatFFTSize logn := by
      have hsucc : block * t + t = (block + 1) * t :=
        (Nat.succ_mul block t).symm
      rw [hsucc, ← hsize]
      exact Nat.mul_le_mul_right t (Nat.succ_le_of_lt hblock)
    have hbase_le : block * t + ht ≤ flatFFTSize logn := by
      have htle : ht ≤ t := by dsimp only [t]; omega
      exact Nat.le_trans (Nat.add_le_add_left htle (block * t)) hle_total
    let s := gmAt (2 ^ lm + block)
    if hr : r < ht then
      let q := r / 4
      let lane : Fin 4 := ⟨r % 4, Nat.mod_lt _ (by decide)⟩
      let base := block * t + 4 * q
      have hbase : base = block * t + (r - r % 4) := by
        dsimp only [base, q]
        rw [four_mul_div_eq_sub_mod r]
      have hgrp : base + 4 ≤ block * t + ht := by
        rw [hbase, Nat.add_assoc]
        exact Nat.add_le_add_left (four_lane_base_add_four_le hr h4ht) (block * t)
      have hx4 : base + 4 ≤ flatFFTSize logn :=
        Nat.le_trans hgrp hbase_le
      have hy4 : base + ht + 4 ≤ flatFFTSize logn := by
        have hre : base + ht + 4 = (base + 4) + ht := by omega
        rw [hre]
        have hsum := Nat.add_le_add_right hgrp ht
        have htot : (block * t + ht) + ht ≤ flatFFTSize logn := by
          have heq : (block * t + ht) + ht = block * t + t := by
            dsimp only [t]
            omega
          rw [heq]
          exact hle_total
        exact Nat.le_trans hsum htot
      let pair :=
        if inv then fourLaneInverseAt a base ht hx4 hy4 s
        else fourLaneForwardAt a base ht hx4 hy4 s
      pair.1 lane
    else
      let r0 := r - ht
      have hr0 : r0 < ht := by
        dsimp only [r0]
        have ht2 : t = ht + ht := by dsimp only [t]; omega
        omega
      let q := r0 / 4
      let lane : Fin 4 := ⟨r0 % 4, Nat.mod_lt _ (by decide)⟩
      let base := block * t + 4 * q
      have hbase : base = block * t + (r0 - r0 % 4) := by
        dsimp only [base, q]
        rw [four_mul_div_eq_sub_mod r0]
      have hgrp : base + 4 ≤ block * t + ht := by
        rw [hbase, Nat.add_assoc]
        exact Nat.add_le_add_left (four_lane_base_add_four_le hr0 h4ht) (block * t)
      have hx4 : base + 4 ≤ flatFFTSize logn :=
        Nat.le_trans hgrp hbase_le
      have hy4 : base + ht + 4 ≤ flatFFTSize logn := by
        have hre : base + ht + 4 = (base + 4) + ht := by omega
        rw [hre]
        have hsum := Nat.add_le_add_right hgrp ht
        have htot : (block * t + ht) + ht ≤ flatFFTSize logn := by
          have heq : (block * t + ht) + ht = block * t + t := by
            dsimp only [t]
            omega
          rw [heq]
          exact hle_total
        exact Nat.le_trans hsum htot
      let pair :=
        if inv then fourLaneInverseAt a base ht hx4 hy4 s
        else fourLaneForwardAt a base ht hx4 hy4 s
      pair.2 lane

def flatVectorStageForward (logn lm : Nat) (h1 : 1 ≤ lm) (h2 : lm ≤ logn - 3)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  flatVectorStage false logn lm h1 h2 a

def flatVectorStageInverse (logn lm : Nat) (h1 : 1 ≤ lm) (h2 : lm ≤ logn - 3)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  flatVectorStage true logn lm h1 h2 a

private theorem div_lt_div_eight_of_dvd {n : Nat} (hdvd : 8 ∣ n)
    (j : Fin n) : j.val / 8 < n / 8 := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 8)]
  have hn : 8 * (n / 8) = n := Nat.mul_div_cancel' hdvd
  rw [Nat.mul_comm (n / 8) 8, hn]
  exact j.isLt

private theorem chunk8_index_lt {n chunk l : Nat} (hdvd : 8 ∣ n)
    (hchunk : chunk < n / 8) (hl : l < 8) : 8 * chunk + l < n := by
  have hn : 8 * (n / 8) = n := Nat.mul_div_cancel' hdvd
  have hle : chunk + 1 ≤ n / 8 := Nat.succ_le_of_lt hchunk
  have hmul : 8 * (chunk + 1) ≤ 8 * (n / 8) :=
    Nat.mul_le_mul_left 8 hle
  rw [Nat.left_distrib, Nat.mul_one] at hmul
  omega

private theorem eight_dvd_flatFFTSize {logn : Nat} (h4 : 4 ≤ logn) :
    8 ∣ flatFFTSize logn := by
  unfold flatFFTSize
  apply eight_dvd_two_pow_of_three_le
  omega

-- Fused forward tail: last two scalar stages (`lm = logn-2`, `logn-1`).
def flatFusedFFT4Tail (logn : Nat) (h4 : 4 ≤ logn)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  fun j =>
    let hdvd : 8 ∣ flatFFTSize logn := eight_dvd_flatFFTSize h4
    let chunk := j.val / 8
    let lane : Fin 8 := ⟨j.val % 8, Nat.mod_lt _ (by decide)⟩
    have hchunk : chunk < flatFFTSize logn / 8 :=
      div_lt_div_eight_of_dvd hdvd j
    let k := 2 ^ (logn - 2) + 2 * chunk
    let sub : Fin 8 → Fxc := fun l =>
      a ⟨8 * chunk + l.val, by
        have hl := l.isLt
        exact chunk8_index_lt hdvd hchunk hl
      ⟩
    (fxpFFT4 sub k) lane

-- Fused inverse head: first two inverse stages (`lm = logn-1`, `logn-2`).
def flatFusedIFFT4Head (logn : Nat) (h4 : 4 ≤ logn)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  fun j =>
    let hdvd : 8 ∣ flatFFTSize logn := eight_dvd_flatFFTSize h4
    let chunk := j.val / 8
    let lane : Fin 8 := ⟨j.val % 8, Nat.mod_lt _ (by decide)⟩
    have hchunk : chunk < flatFFTSize logn / 8 :=
      div_lt_div_eight_of_dvd hdvd j
    let k := 2 ^ (logn - 2) + 2 * chunk
    let sub : Fin 8 → Fxc := fun l =>
      a ⟨8 * chunk + l.val, by
        have hl := l.isLt
        exact chunk8_index_lt hdvd hchunk hl
      ⟩
    (fxpIFFT4 sub k) lane

-- Flat scalar forward schedule (`lm = 1 .. logn-1`).
def flatForwardSteps (logn lm cnt : Nat) (h1 : 1 ≤ lm)
    (hbound : lm + cnt ≤ logn)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  match cnt with
  | 0 => a
  | c + 1 =>
      have hlt : lm < logn := by omega
      flatForwardSteps logn (lm + 1) c (by omega) (by omega)
        (flatStageForward logn lm h1 hlt a)

def scalarFlatFFTForward (logn : Nat)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  if h : 1 ≤ logn then
    flatForwardSteps logn 1 (logn - 1) (by decide) (by omega) a
  else a

-- Vector forward stages (`lm = 1 .. logn-3`).
def flatVectorForwardSteps (logn lm cnt : Nat) (h1 : 1 ≤ lm)
    (hbound : lm + cnt ≤ logn - 2)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  match cnt with
  | 0 => a
  | c + 1 =>
      have hstage : lm ≤ logn - 3 := by omega
      flatVectorForwardSteps logn (lm + 1) c (by omega) (by omega)
        (flatVectorStageForward logn lm h1 hstage a)

-- Flat scalar inverse schedule (`lm = logn-1 .. 1`).
def flatInverseFrom (logn lm : Nat) (hlt : lm < logn)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  match lm with
  | 0 => a
  | l + 1 =>
      flatInverseFrom logn l (by omega)
        (flatStageInverse logn (l + 1) (by omega) hlt a)

def scalarFlatFFTInverse (logn : Nat)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  if h : 1 ≤ logn then
    flatInverseFrom logn (logn - 1) (by omega) a
  else a

-- Vector inverse stages (`lm = logn-3 .. 1`).
def flatVectorInverseFrom (logn lm : Nat) (hbound : lm ≤ logn - 3)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  match lm with
  | 0 => a
  | l + 1 =>
      flatVectorInverseFrom logn l (by omega)
        (flatVectorStageInverse logn (l + 1) (by omega) hbound a)

-- Full AVX2 forward/inverse schedules with the `logn >= 4` branch.
def avx2VectFFT (logn : Nat)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  if h4 : 4 ≤ logn then
    let a1 := flatVectorForwardSteps logn 1 (logn - 3) (by decide)
      (by omega) a
    flatFusedFFT4Tail logn h4 a1
  else
    scalarFlatFFTForward logn a

def avx2VectIFFT (logn : Nat)
    (a : Fin (flatFFTSize logn) → Fxc) : Fin (flatFFTSize logn) → Fxc :=
  if h4 : 4 ≤ logn then
    let a1 := flatFusedIFFT4Head logn h4 a
    flatVectorInverseFrom logn (logn - 3) (by omega) a1
  else
    scalarFlatFFTInverse logn a

end FixedPoint

namespace FixedPoint

private theorem four_lane_x_index_eq (j t ht : Nat) (htpos : 0 < t)
    (hr : j % t < ht) :
    (j / t * t + 4 * ((j % t) / 4)) + (j % t) % 4 = j := by
  have hdm := Nat.div_add_mod j t
  rw [Nat.mul_comm t (j / t)] at hdm
  have h4 := Nat.div_add_mod (j % t) 4
  omega

private theorem four_lane_y_index_eq (j t ht : Nat) (htpos : 0 < t)
    (hr : j % t < ht) :
    ((j / t * t + 4 * ((j % t) / 4)) + ht) + (j % t) % 4 = j + ht := by
  have hdm := Nat.div_add_mod j t
  rw [Nat.mul_comm t (j / t)] at hdm
  have h4 := Nat.div_add_mod (j % t) 4
  omega

private theorem four_lane_x_index_eq_neg (j t ht : Nat) (htpos : 0 < t)
    (hr : ¬ j % t < ht) :
    (j / t * t + 4 * ((j % t - ht) / 4)) + (j % t - ht) % 4 = j - ht := by
  have hdm := Nat.div_add_mod j t
  rw [Nat.mul_comm t (j / t)] at hdm
  have h4 := Nat.div_add_mod (j % t - ht) 4
  have hmod : j % t < t := Nat.mod_lt _ htpos
  have hle : ht ≤ j % t := Nat.le_of_not_lt hr
  omega

private theorem four_lane_y_index_eq_neg (j t ht : Nat) (htpos : 0 < t)
    (hr : ¬ j % t < ht) :
    ((j / t * t + 4 * ((j % t - ht) / 4)) + ht) + (j % t - ht) % 4 = j := by
  have hdm := Nat.div_add_mod j t
  rw [Nat.mul_comm t (j / t)] at hdm
  have h4 := Nat.div_add_mod (j % t - ht) 4
  have hmod : j % t < t := Nat.mod_lt _ htpos
  have hle : ht ≤ j % t := Nat.le_of_not_lt hr
  omega

theorem flatVectorStageForward_eq_stage (logn lm : Nat) (h1 : 1 ≤ lm)
    (h2 : lm ≤ logn - 3) (a : Fin (flatFFTSize logn) → Fxc) :
    flatVectorStageForward logn lm h1 h2 a =
      flatStageForward logn lm h1 (by omega) a := by
  funext j
  unfold flatVectorStageForward flatVectorStage flatStageForward flatStageButterfly
  dsimp only
  have htpos : 0 < 2 * 2 ^ (logn - 1 - lm) :=
    Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  by_cases hr : j.val % (2 * 2 ^ (logn - 1 - lm)) < 2 ^ (logn - 1 - lm)
  · simp only [dif_pos hr, Bool.false_eq_true, ite_false]
    unfold fourLaneForwardAt loadVec4 vec4AddC vec4SubC vec4MulC fftButterflyForward
    dsimp only
    conv =>
      lhs
      arg 2
      rw [fxcMul_comm]
    congr 1
    · congr 1
      exact Fin.ext (four_lane_x_index_eq j.val (2 * 2 ^ (logn - 1 - lm))
        (2 ^ (logn - 1 - lm)) htpos hr)
    · congr 1
      congr 1
      exact Fin.ext (four_lane_y_index_eq j.val (2 * 2 ^ (logn - 1 - lm))
        (2 ^ (logn - 1 - lm)) htpos hr)
  · simp only [dif_neg hr, Bool.false_eq_true, ite_false]
    unfold fourLaneForwardAt loadVec4 vec4AddC vec4SubC vec4MulC fftButterflyForward
    dsimp only
    conv =>
      lhs
      arg 2
      rw [fxcMul_comm]
    congr 1
    · congr 1
      exact Fin.ext (four_lane_x_index_eq_neg j.val (2 * 2 ^ (logn - 1 - lm))
        (2 ^ (logn - 1 - lm)) htpos hr)
    · congr 1
      congr 1
      exact Fin.ext (four_lane_y_index_eq_neg j.val (2 * 2 ^ (logn - 1 - lm))
        (2 ^ (logn - 1 - lm)) htpos hr)

theorem flatVectorStageInverse_eq_stage (logn lm : Nat) (h1 : 1 ≤ lm)
    (h2 : lm ≤ logn - 3) (a : Fin (flatFFTSize logn) → Fxc) :
    flatVectorStageInverse logn lm h1 h2 a =
      flatStageInverse logn lm h1 (by omega) a := by
  funext j
  unfold flatVectorStageInverse flatVectorStage flatStageInverse flatStageButterfly
  dsimp only
  have htpos : 0 < 2 * 2 ^ (logn - 1 - lm) :=
    Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  by_cases hr : j.val % (2 * 2 ^ (logn - 1 - lm)) < 2 ^ (logn - 1 - lm)
  · simp only [dif_pos hr, ite_true]
    unfold fourLaneInverseAt loadVec4 vec4HalfC vec4AddC vec4SubC vec4MulC
      fftButterflyInverse
    dsimp only
    congr 1
    congr 1
    · congr 1
      exact Fin.ext (four_lane_x_index_eq j.val (2 * 2 ^ (logn - 1 - lm))
        (2 ^ (logn - 1 - lm)) htpos hr)
    · congr 1
      exact Fin.ext (four_lane_y_index_eq j.val (2 * 2 ^ (logn - 1 - lm))
        (2 ^ (logn - 1 - lm)) htpos hr)
  · simp only [dif_neg hr, ite_true]
    unfold fourLaneInverseAt loadVec4 vec4HalfC vec4AddC vec4SubC vec4MulC
      fftButterflyInverse
    dsimp only
    conv =>
      lhs
      rw [fxcMul_comm]
    congr 1
    congr 1
    congr 1
    · congr 1
      exact Fin.ext (four_lane_x_index_eq_neg j.val (2 * 2 ^ (logn - 1 - lm))
        (2 ^ (logn - 1 - lm)) htpos hr)
    · congr 1
      exact Fin.ext (four_lane_y_index_eq_neg j.val (2 * 2 ^ (logn - 1 - lm))
        (2 ^ (logn - 1 - lm)) htpos hr)

private theorem two_mul_pow_pred (logn : Nat) (h : 2 ≤ logn) :
    2 * 2 ^ (logn - 2) = 2 ^ (logn - 1) := by
  have h1 : logn - 1 = (logn - 2) + 1 := by omega
  rw [h1, Nat.pow_succ, Nat.mul_comm]


private theorem div4_eight_mul_add (c n : Nat) : (8 * c + n) / 4 = 2 * c + n / 4 := by omega
private theorem mod4_eight_mul_add (c n : Nat) : (8 * c + n) % 4 = n % 4 := by omega
private theorem div2_eight_mul_add (c n : Nat) : (8 * c + n) / 2 = 4 * c + n / 2 := by omega
private theorem mod2_eight_mul_add (c n : Nat) : (8 * c + n) % 2 = n % 2 := by omega
private theorem div8_eight_mul_add (c n : Nat) : (8 * c + n) / 8 = c + n / 8 := by omega
private theorem mod8_eight_mul_add (c n : Nat) : (8 * c + n) % 8 = n % 8 := by omega
private theorem div4_eight_mul (c : Nat) : (8 * c) / 4 = 2 * c := by omega
private theorem mod4_eight_mul (c : Nat) : (8 * c) % 4 = 0 := by omega
private theorem div2_eight_mul (c : Nat) : (8 * c) / 2 = 4 * c := by omega
private theorem mod2_eight_mul (c : Nat) : (8 * c) % 2 = 0 := by omega
private theorem div8_eight_mul (c : Nat) : (8 * c) / 8 = c := by omega
private theorem mod8_eight_mul (c : Nat) : (8 * c) % 8 = 0 := by omega

theorem flatFusedFFT4Tail_eq_stages (logn : Nat) (h4 : 4 ≤ logn)
    (a : Fin (flatFFTSize logn) → Fxc) :
    flatFusedFFT4Tail logn h4 a =
      flatStageForward logn (logn - 1) (by omega) (by omega)
        (flatStageForward logn (logn - 2) (by omega) (by omega) a) := by
  funext j
  unfold flatFusedFFT4Tail
  dsimp only
  rw [fxpFFT4_eq_scalar]
  unfold scalarFFT4Tail scalarFFT4StageA scalarFFT4StageB
  unfold flatStageForward flatStageButterfly
  dsimp only
  have hsub1 : logn - 1 - (logn - 1) = 0 := by omega
  have hsub2 : logn - 1 - (logn - 2) = 1 := by omega
  have hj : j.val = 8 * (j.val / 8) + j.val % 8 := by
    have hdm := Nat.div_add_mod j.val 8
    rw [Nat.mul_comm 8 (j.val / 8)] at hdm
    omega
  have hj_eq : j = ⟨8 * (j.val / 8) + j.val % 8, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_mk]
    exact hj
  rw [hj_eq]
  dsimp only
  rcases fin8_split (⟨j.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) with h | h | h | h | h | h | h | h
  all_goals
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      fin8_val_three, fin8_val_four, fin8_val_five, fin8_val_six, fin8_val_seven] at hv
    simp only [hv]
    simp only [Nat.add_assoc]
    simp only [div4_eight_mul_add, mod4_eight_mul_add, div2_eight_mul_add, mod2_eight_mul_add,
      div8_eight_mul_add, mod8_eight_mul_add,
      div4_eight_mul, mod4_eight_mul, div2_eight_mul, mod2_eight_mul,
      div8_eight_mul, mod8_eight_mul,
      hsub1, hsub2, Nat.pow_zero, Nat.pow_one,
      Nat.mul_one, Nat.one_mul, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.add_zero]
    simp
    try (simp only [div4_eight_mul_add, mod4_eight_mul_add, div2_eight_mul_add, mod2_eight_mul_add,
      div8_eight_mul_add, mod8_eight_mul_add,
      div4_eight_mul, mod4_eight_mul, div2_eight_mul, mod2_eight_mul,
      div8_eight_mul, mod8_eight_mul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul,
      Nat.mul_one, Nat.one_mul, Nat.add_assoc]; simp)
    unfold fftButterflyForward
    have hpow : 2 * 2 ^ (logn - 2) = 2 ^ (logn - 1) :=
      two_mul_pow_pred logn (by omega)
    have hgm : 2 * (2 ^ (logn - 2) + 2 * (j.val / 8)) =
        2 ^ (logn - 1) + 4 * (j.val / 8) := by omega
    simp only [fxcMul_comm, hgm, Nat.add_assoc]

theorem flatFusedIFFT4Head_eq_stages (logn : Nat) (h4 : 4 ≤ logn)
    (a : Fin (flatFFTSize logn) → Fxc) :
    flatFusedIFFT4Head logn h4 a =
      flatStageInverse logn (logn - 2) (by omega) (by omega)
        (flatStageInverse logn (logn - 1) (by omega) (by omega) a) := by
  funext j
  unfold flatFusedIFFT4Head
  dsimp only
  rw [fxpIFFT4_eq_scalar]
  unfold scalarIFFT4Tail scalarIFFT4StageA scalarIFFT4StageB
  unfold flatStageInverse flatStageButterfly
  dsimp only
  have hsub1 : logn - 1 - (logn - 1) = 0 := by omega
  have hsub2 : logn - 1 - (logn - 2) = 1 := by omega
  have hj : j.val = 8 * (j.val / 8) + j.val % 8 := by
    have hdm := Nat.div_add_mod j.val 8
    rw [Nat.mul_comm 8 (j.val / 8)] at hdm
    omega
  have hj_eq : j = ⟨8 * (j.val / 8) + j.val % 8, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_mk]
    exact hj
  rw [hj_eq]
  dsimp only
  rcases fin8_split (⟨j.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) with h | h | h | h | h | h | h | h
  all_goals
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      fin8_val_three, fin8_val_four, fin8_val_five, fin8_val_six, fin8_val_seven] at hv
    simp only [hv]
    simp only [Nat.add_assoc]
    simp only [div4_eight_mul_add, mod4_eight_mul_add, div2_eight_mul_add, mod2_eight_mul_add,
      div8_eight_mul_add, mod8_eight_mul_add,
      div4_eight_mul, mod4_eight_mul, div2_eight_mul, mod2_eight_mul,
      div8_eight_mul, mod8_eight_mul,
      hsub1, hsub2, Nat.pow_zero, Nat.pow_one,
      Nat.mul_one, Nat.one_mul, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.add_zero]
    simp
    try (simp only [div4_eight_mul_add, mod4_eight_mul_add, div2_eight_mul_add, mod2_eight_mul_add,
      div8_eight_mul_add, mod8_eight_mul_add,
      div4_eight_mul, mod4_eight_mul, div2_eight_mul, mod2_eight_mul,
      div8_eight_mul, mod8_eight_mul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul,
      Nat.mul_one, Nat.one_mul, Nat.add_assoc]; simp)
    unfold fftButterflyInverse
    have hpow : 2 * 2 ^ (logn - 2) = 2 ^ (logn - 1) :=
      two_mul_pow_pred logn (by omega)
    have hgm : 2 * (2 ^ (logn - 2) + 2 * (j.val / 8)) =
        2 ^ (logn - 1) + 4 * (j.val / 8) := by omega
    simp only [fxcMul_comm, hgm, Nat.add_assoc]

theorem flatVectorForwardSteps_eq_stages (logn lm cnt : Nat) (h1 : 1 ≤ lm)
    (hbound : lm + cnt ≤ logn - 2) (a : Fin (flatFFTSize logn) → Fxc) :
    flatVectorForwardSteps logn lm cnt h1 hbound a =
      flatForwardSteps logn lm cnt h1 (by omega) a := by
  induction cnt generalizing lm a with
  | zero => rfl
  | succ c ih =>
    unfold flatVectorForwardSteps flatForwardSteps
    dsimp only
    have hstage : lm ≤ logn - 3 := by omega
    rw [flatVectorStageForward_eq_stage logn lm h1 hstage]
    exact ih (lm + 1) (by omega) (by omega)
      (flatStageForward logn lm h1 (by omega) a)

theorem flatForwardSteps_append (logn lm c1 c2 : Nat) (h1 : 1 ≤ lm)
    (hbound : lm + c1 + c2 ≤ logn) (a : Fin (flatFFTSize logn) → Fxc) :
    flatForwardSteps logn lm (c1 + c2) h1 (by omega) a =
      flatForwardSteps logn (lm + c1) c2 (by omega) (by omega)
        (flatForwardSteps logn lm c1 h1 (by omega) a) := by
  induction c1 generalizing lm c2 a with
  | zero =>
    conv => lhs; arg 3; rw [Nat.zero_add]
    conv => rhs; arg 2; rw [Nat.add_zero]
    simp only [flatForwardSteps]
  | succ c ih =>
    have hh : (c + 1) + c2 = (c + c2) + 1 := by omega
    conv => lhs; arg 3; rw [hh]
    simp only [flatForwardSteps]
    have h := ih (lm + 1) c2 (by omega) (by omega)
      (flatStageForward logn lm h1 (by omega) a)
    conv => rhs; arg 2; rw [show lm + (c + 1) = lm + 1 + c by omega]
    exact h

theorem flatVectorInverseFrom_eq_stages (logn lm : Nat) (hbound : lm + 3 ≤ logn)
    (a : Fin (flatFFTSize logn) → Fxc) :
    flatVectorInverseFrom logn lm (by omega) a =
      flatInverseFrom logn lm (by omega) a := by
  induction lm generalizing a with
  | zero => rfl
  | succ l ih =>
    unfold flatVectorInverseFrom flatInverseFrom
    have hstage : l + 1 ≤ logn - 3 := by omega
    rw [flatVectorStageInverse_eq_stage logn (l + 1) (by omega) hstage]
    exact ih (by omega) (flatStageInverse logn (l + 1) (by omega) (by omega) a)

theorem flatInverseFrom_two (logn k : Nat) (hk : k + 2 < logn)
    (a : Fin (flatFFTSize logn) → Fxc) :
    flatInverseFrom logn (k + 2) (by omega) a =
      flatInverseFrom logn k (by omega)
        (flatStageInverse logn (k + 1) (by omega) (by omega)
          (flatStageInverse logn (k + 2) (by omega) (by omega) a)) := by
  cases k with
  | zero => simp only [Nat.zero_add, flatInverseFrom]
  | succ k => simp only [Nat.add_succ, flatInverseFrom]


theorem flatForwardSteps_two (logn lm : Nat) (h1 : 1 ≤ lm) (h2 : lm + 2 ≤ logn)
    (a : Fin (flatFFTSize logn) → Fxc) :
    flatForwardSteps logn lm 2 h1 h2 a =
      flatStageForward logn (lm + 1) (by omega) (by omega)
        (flatStageForward logn lm h1 (by omega) a) := by
  simp only [flatForwardSteps]

theorem avx2VectFFT_eq_scalarFlatFFTForward (logn : Nat) :
    avx2VectFFT logn = scalarFlatFFTForward logn := by
  funext a
  unfold avx2VectFFT scalarFlatFFTForward
  by_cases h4 : 4 ≤ logn
  · rw [dif_pos h4, dif_pos (by omega)]
    dsimp only
    have hv := flatVectorForwardSteps_eq_stages logn 1 (logn - 3)
      (by decide) (by omega) a
    rw [hv]
    have happ := flatForwardSteps_append logn 1 (logn - 3) 2
      (by decide) (by omega) a
    conv at happ => lhs; arg 3; rw [show (logn - 3) + 2 = logn - 1 by omega]
    conv at happ => rhs; arg 2; rw [show 1 + (logn - 3) = logn - 2 by omega]
    rw [happ]
    have htwo := flatForwardSteps_two logn (logn - 2) (by omega) (by omega)
      (flatForwardSteps logn 1 (logn - 3) (by decide) (by omega) a)
    conv at htwo => rhs; arg 2; rw [show logn - 2 + 1 = logn - 1 by omega]
    rw [htwo]
    rw [flatFusedFFT4Tail_eq_stages]
  · rw [dif_neg h4]

theorem flatInverseFrom_succ (logn l : Nat) (h : l + 1 < logn)
    (a : Fin (flatFFTSize logn) → Fxc) :
    flatInverseFrom logn (l + 1) (by omega) a =
      flatInverseFrom logn l (by omega)
        (flatStageInverse logn (l + 1) (by omega) (by omega) a) := by
  rfl

theorem flatInverseFrom_head_two (logn : Nat) (h4 : 4 ≤ logn)
    (a : Fin (flatFFTSize logn) → Fxc) :
    flatInverseFrom logn (logn - 1) (by omega) a =
      flatInverseFrom logn (logn - 3) (by omega)
        (flatStageInverse logn (logn - 2) (by omega) (by omega)
          (flatStageInverse logn (logn - 1) (by omega) (by omega) a)) := by
  have h1 : logn - 1 = (logn - 2) + 1 := by omega
  have h2 : logn - 2 = (logn - 3) + 1 := by omega
  have h3 : logn - 2 + 1 = logn - 1 := by omega
  have h4 : (logn - 3) + 1 = logn - 2 := by omega
  conv => lhs; arg 2; rw [h1]
  simp only [flatInverseFrom]
  conv => lhs; arg 2; rw [h2]
  conv => lhs; arg 4; arg 2; rw [h3]
  simp only [flatInverseFrom]
  conv => lhs; arg 4; arg 2; rw [h4]

theorem avx2VectIFFT_eq_scalarFlatFFTInverse (logn : Nat) :
    avx2VectIFFT logn = scalarFlatFFTInverse logn := by
  funext a
  unfold avx2VectIFFT scalarFlatFFTInverse
  by_cases h4 : 4 ≤ logn
  · rw [dif_pos h4, dif_pos (by omega)]
    dsimp only
    have hv := flatVectorInverseFrom_eq_stages logn (logn - 3)
      (by omega) (flatFusedIFFT4Head logn h4 a)
    rw [hv]
    rw [flatInverseFrom_head_two logn h4 a]
    rw [flatFusedIFFT4Head_eq_stages]
  · rw [dif_neg h4]
end FixedPoint
