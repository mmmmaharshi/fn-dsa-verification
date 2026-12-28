/-
  FixedPoint/NTRUSolveFXR.lean

  Fixed-point rounding models used by the compiled NTRUSolve reduction
  path (kgen_fxp.c / kgen_inner.h):
  * `fxrRoundModel` models `fxr_round`: round a Q32.32 value to an integer.
  * `fxrDivModel` models integer division on Q32.32 raw values rounded to
    the nearest raw quotient (ties toward +infinity; the C bit loop rounds
    ties away from zero, which differs by at most 1 LSB at exact ties).
  The error bounds below are the explicit fixed-point rounding contracts.
-/

import FixedPoint.NTRUSolveCompiled

namespace FixedPoint

def fxrRoundModel (x : Int) : Int :=
  Int.fdiv (x + pow2 31) (pow2 32)

theorem fxrRoundModel_error (x : Int) :
    -(pow2 31) ≤ fxrRoundModel x * pow2 32 - x ∧
      fxrRoundModel x * pow2 32 - x ≤ pow2 31 := by
  have h31 : pow2 31 = 2147483648 := by decide
  have h32 : pow2 32 = 4294967296 := by decide
  have hdec := Int.fdiv_mul_add_fmod (x + pow2 31) (pow2 32)
  have hr0 : 0 ≤ Int.fmod (x + pow2 31) (pow2 32) :=
    Int.fmod_nonneg_of_pos _ (pow2_pos 32)
  have hrlt : Int.fmod (x + pow2 31) (pow2 32) < pow2 32 :=
    Int.fmod_lt_of_pos _ (pow2_pos 32)
  dsimp [fxrRoundModel]
  rw [h31, h32] at hdec hr0 hrlt ⊢
  constructor <;> omega

def fxrDivModel (n d : Int) : Int :=
  if hd : d = 0 then 0 else
    let ad : Int := Int.natAbs d
    let sg : Int := if d < 0 then -1 else 1
    let ns : Int := n * sg
    let N : Int := ns * pow2 32
    let q0 := Int.fdiv N ad
    let r := Int.fmod N ad
    if 2 * r ≥ ad then q0 + 1 else q0

theorem fxrDivModel_contract (n d : Int) (hd : d ≠ 0) :
    ((fxrDivModel n d) * d - n * pow2 32).natAbs ≤ d.natAbs := by
  unfold fxrDivModel
  rw [dif_neg hd]
  let ad : Int := Int.natAbs d
  let sg : Int := if d < 0 then -1 else 1
  let ns : Int := n * sg
  let N : Int := ns * pow2 32
  let q0 := Int.fdiv N ad
  let r := Int.fmod N ad
  let q := if 2 * r ≥ ad then q0 + 1 else q0
  have had_pos : 0 < ad := by
    dsimp [ad]
    exact Int.natCast_pos.mpr (Int.natAbs_pos.mpr hd)
  have hsg_abs : sg = 1 ∨ sg = -1 := by
    dsimp [sg]
    split <;> simp
  have hsg_mul : sg * sg = (1 : Int) := by
    rcases hsg_abs with h | h <;> rw [h] <;> simp
  have hsg_natAbs : sg.natAbs = 1 := by
    rcases hsg_abs with h | h <;> rw [h] <;> decide
  have hd_eq : d = ad * sg := by
    dsimp [ad, sg]
    split
    · rename_i hneg
      have hle : d ≤ 0 := Int.le_of_lt hneg
      have hna : (Int.natAbs d : Int) = -d := Int.ofNat_natAbs_of_nonpos hle
      omega
    · rename_i hnneg
      have hge : 0 ≤ d := by omega
      have hna : (Int.natAbs d : Int) = d := Int.natAbs_of_nonneg hge
      omega
  have hdec : q0 * ad + r = N := Int.fdiv_mul_add_fmod N ad
  have hr0 : 0 ≤ r := Int.fmod_nonneg_of_pos N had_pos
  have hrlt : r < ad := Int.fmod_lt_of_pos N had_pos
  have hqerr : (q * ad - N).natAbs ≤ d.natAbs := by
    by_cases hround : 2 * r ≥ ad
    · have hq : q = q0 + 1 := by dsimp [q]; rw [if_pos hround]
      rw [hq]
      have herr : (q0 + 1) * ad - N = ad - r := by
        have : (q0 + 1) * ad = q0 * ad + ad := by grind
        omega
      rw [herr]
      have hnonneg : 0 ≤ ad - r := by omega
      have habs : ((ad - r).natAbs : Int) = ad - r :=
        Int.natAbs_of_nonneg hnonneg
      have hcast : ((ad - r).natAbs : Int) ≤ (d.natAbs : Int) := by
        have had_eq : ad = (d.natAbs : Int) := rfl
        omega
      exact Int.ofNat_le.mp hcast
    · have hq : q = q0 := by dsimp [q]; rw [if_neg hround]
      rw [hq]
      have herr : q0 * ad - N = -r := by omega
      rw [herr, Int.natAbs_neg]
      have hr_le : r.natAbs ≤ d.natAbs := by
        have hr_nonneg : r = (r.natAbs : Int) := by
          exact (Int.natAbs_of_nonneg hr0).symm
        have had_eq : ad = (d.natAbs : Int) := rfl
        omega
      exact hr_le
  have hfinal : q * d - n * pow2 32 = sg * (q * ad - N) := by
    rw [hd_eq]
    have hqad : q * (ad * sg) = (q * ad) * sg := by grind
    rw [hqad]
    dsimp [N, ns]
    grind
  have hfinal' : q * d - n * pow2 32 = sg * (q * ad - N) := hfinal
  rw [hfinal']
  have hmul_abs : (sg * (q * ad - N)).natAbs = (q * ad - N).natAbs := by
    rw [Int.natAbs_mul, hsg_natAbs]
    simp
  rw [hmul_abs]
  exact hqerr


theorem fxrRoundDivModel_contract (n d : Int) (hd : d ≠ 0) :
    (((fxrRoundModel (fxrDivModel n d) * d - n) * pow2 32).natAbs) ≤
      d.natAbs * (2147483648 + 1) := by
  let q := fxrDivModel n d
  let k := fxrRoundModel q
  have h32 : pow2 32 = 4294967296 := by decide
  have hround := fxrRoundModel_error q
  have hround_abs : (k * pow2 32 - q).natAbs ≤ 2147483648 := by
    have h1 : -(2147483648 : Int) ≤ k * pow2 32 - q := by
      have hp : pow2 31 = 2147483648 := by decide
      rw [← hp]; exact hround.1
    have h2 : k * pow2 32 - q ≤ (2147483648 : Int) := by
      have hp : pow2 31 = 2147483648 := by decide
      rw [← hp]; exact hround.2
    by_cases hx : 0 ≤ k * pow2 32 - q
    · have habs : ((k * pow2 32 - q).natAbs : Int) = k * pow2 32 - q :=
        Int.natAbs_of_nonneg hx
      have hInt : ((k * pow2 32 - q).natAbs : Int) ≤ (2147483648 : Int) := by
        omega
      exact Int.ofNat_le.mp hInt
    · have hxneg : k * pow2 32 - q ≤ 0 := by omega
      have habs : ((k * pow2 32 - q).natAbs : Int) = -(k * pow2 32 - q) :=
        Int.ofNat_natAbs_of_nonpos hxneg
      have hInt : ((k * pow2 32 - q).natAbs : Int) ≤ (2147483648 : Int) := by
        omega
      exact Int.ofNat_le.mp hInt
  have hdiv' : (q * d - n * pow2 32).natAbs ≤ d.natAbs := by
    dsimp [q]
    exact fxrDivModel_contract n d hd
  have hid : ((k * d - n) * pow2 32) =
      (k * pow2 32 - q) * d + (q * d - n * pow2 32) := by
    dsimp [q, k]
    rw [h32]
    grind
  rw [hid]
  have hsum := Int.natAbs_add_le ((k * pow2 32 - q) * d)
    (q * d - n * pow2 32)
  have hmul : ((k * pow2 32 - q) * d).natAbs =
      (k * pow2 32 - q).natAbs * d.natAbs := Int.natAbs_mul _ _
  rw [hmul] at hsum
  have hprod : (k * pow2 32 - q).natAbs * d.natAbs ≤
      2147483648 * d.natAbs := Nat.mul_le_mul_right d.natAbs hround_abs
  have hsum' : (k * pow2 32 - q).natAbs * d.natAbs +
      (q * d - n * pow2 32).natAbs ≤
      2147483648 * d.natAbs + d.natAbs := Nat.add_le_add hprod hdiv'
  have heq : 2147483648 * d.natAbs + d.natAbs =
      d.natAbs * (2147483648 + 1) := by
    rw [Nat.mul_comm d.natAbs (2147483648 + 1), Nat.add_mul,
      Nat.one_mul, Nat.mul_comm 2147483648 d.natAbs]
  have hle := Nat.le_trans hsum hsum'
  rwa [heq] at hle


def fxrRoundDivList (num den : List Int) : List Int :=
  List.zipWith (fun n d => fxrRoundModel (fxrDivModel n d)) num den

theorem getD_mem_of_lt {a : List Int} {i : Nat} (hi : i < a.length) :
    a.getD i 0 ∈ a := by
  induction a generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => simp [List.getD]
      | succ i =>
          simp only [List.length_cons] at hi
          simp only [List.getD]
          exact List.mem_cons_of_mem x (ih (by omega))

theorem zipWith_getD_lt (f : Int → Int → Int)
    {num den : List Int} (hlen : num.length = den.length)
    {i : Nat} (hi : i < num.length) :
    (List.zipWith f num den).getD i 0 =
      f (num.getD i 0) (den.getD i 0) := by
  induction num generalizing den i with
  | nil => simp at hi
  | cons a as ih =>
      cases den with
      | nil => simp at hlen
      | cons b bs =>
          have htail : as.length = bs.length := by
            simp only [List.length_cons] at hlen; omega
          cases i with
          | zero => simp [List.zipWith, List.getD]
          | succ i =>
              simp only [List.length_cons] at hi
              simp only [List.zipWith, List.getD]
              exact ih htail (by omega)

theorem fxrRoundDivList_contract {num den : List Int}
    (hlen : num.length = den.length) (hd : ∀ d ∈ den, d ≠ 0)
    {i : Nat} (hi : i < num.length) :
    let k := (fxrRoundDivList num den).getD i 0
    let n := num.getD i 0
    let d := den.getD i 0
    (((k * d - n) * pow2 32).natAbs) ≤ d.natAbs * (2147483648 + 1) := by
  intro k n d
  have hzi : (fxrRoundDivList num den).getD i 0 =
      fxrRoundModel (fxrDivModel (num.getD i 0) (den.getD i 0)) := by
    have h := zipWith_getD_lt
      (fun n d : Int => fxrRoundModel (fxrDivModel n d)) hlen hi
    simpa [fxrRoundDivList] using h
  have hdmem : den.getD i 0 ∈ den := by
    have hi' : i < den.length := by omega
    exact getD_mem_of_lt hi'
  have hdne : den.getD i 0 ≠ 0 := hd _ hdmem
  dsimp [k, n, d]
  rw [hzi]
  exact fxrRoundDivModel_contract (num.getD i 0) (den.getD i 0) hdne

def fxrBabaiK (num den : List Int) : List Int :=
  fxrRoundDivList num den

theorem fxrBabaiReduce_ntru_preserved (r : CRing) (z : r.R)
    (num den f g F G : List Int) {q : Int}
    (hntru : r.add (r.mul (ringEval r z f) (ringEval r z G))
      (r.neg (r.mul (ringEval r z g) (ringEval r z F))) = r.ofInt q) :
    let k := fxrBabaiK num den
    r.add (r.mul (ringEval r z f) (ringEval r z (polySub G (polyMul k g))))
      (r.neg (r.mul (ringEval r z g) (ringEval r z (polySub F (polyMul k f))))) =
      r.ofInt q := by
  intro k
  exact ringEval_polyReduce_ntru_preserved (k := k) (q := q) r z hntru

theorem fxrBabaiReduce_recomputeG (r : CRing) (z : r.R)
    (num den f g F G : List Int) {q : Int}
    (hntru : r.add (r.mul (ringEval r z f) (ringEval r z G))
      (r.neg (r.mul (ringEval r z g) (ringEval r z F))) = r.ofInt q) :
    let k := fxrBabaiK num den
    r.mul (ringEval r z f) (ringEval r z (polySub G (polyMul k g))) =
      r.add (r.ofInt q)
        (r.mul (ringEval r z g) (ringEval r z (polySub F (polyMul k f)))) := by
  intro k
  exact ringEval_recomputeG_eq (k := k) (q := q) r z hntru

end FixedPoint
