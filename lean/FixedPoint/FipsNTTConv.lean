/-
  FixedPoint/FipsNTTConv.lean

  Bridge between the concrete FIPS-modulus NTT and polynomial evaluation:
  `ringEval_zp_eq_zsum` and `nttForward_eval` show that forward NTT
  samples evaluate the input coefficient list at powers of the root.
  Consequently `nttForward_polyMul_eq` proves the pointwise-product law
  for ordinary `polyMul` when the product length stays below the NTT
  length.  The folded-modulus version for `foldMod` remains the next
  obligation.
-/

import FixedPoint.FipsNTT
import FixedPoint.NTRUSolveCompiled

namespace FixedPoint
namespace FipsQ


theorem zsum_cons (f : Nat → ZP) (m : Nat) :
    zsum f (m + 1) = zadd (f 0) (zsum (fun i => f (i + 1)) m) := by
  have hsplit := zsum_split f 1 m
  have h1 : zsum f 1 = f 0 := by
    change zadd zzero (f 0) = f 0
    rw [zadd_zero_left]
  have hshift : (fun j => f (1 + j)) = (fun i => f (i + 1)) := by
    funext j; congr 1; omega
  rw [hshift] at hsplit
  have hsplit' : zsum f (m + 1) = zadd (zsum f 1) (zsum (fun i => f (i + 1)) m) := by
    simpa [Nat.add_comm] using hsplit
  rw [hsplit', h1]

theorem ringEval_zp_eq_zsum (z : ZP) (l : List Int) :
    ringEval zpCRing z l =
      zsum (fun i => zmul (zpOfInt (l.getD i 0)) (zpow z i)) l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      change zadd (zpOfInt a) (zmul z (ringEval zpCRing z as)) =
        zsum (fun i => zmul (zpOfInt ((a :: as).getD i 0)) (zpow z i))
          (as.length + 1)
      rw [zsum_cons]
      have h0 : zmul (zpOfInt ((a :: as).getD 0 0)) (zpow z 0) = zpOfInt a := by
        change zmul (zpOfInt a) zone = zpOfInt a
        exact zmul_one _
      have htail : zsum (fun i => zmul (zpOfInt ((a :: as).getD (i + 1) 0))
          (zpow z (i + 1))) as.length = zmul z (ringEval zpCRing z as) := by
        rw [ih]
        rw [← zsum_scale z]
        apply zsum_congr
        intro i hi
        have hget : (a :: as).getD (i + 1) 0 = as.getD i 0 := by
          simp [List.getD]
        rw [hget, zpow_add, zpow_one]
        grind [zmul_assoc, zmul_comm]
      rw [h0, htail]

theorem zsum_tail_zero (f g : Nat → ZP) (m k : Nat)
    (_h : ∀ i, i < k → g i = zzero)
    (hf : ∀ i, m ≤ i → f i = zzero) :
    zsum f (m + k) = zsum f m := by
  rw [zsum_split f m k]
  have htail : zsum (fun j => f (m + j)) k = zzero := by
    have hzero : zsum (fun j => f (m + j)) k = zsum (fun _ : Nat => zzero) k := by
      apply zsum_congr
      intro j hj
      exact hf (m + j) (by omega)
    rw [hzero, zsum_zero_fun]
  rw [htail, zadd_zero]

theorem getD_zero_of_ge {l : List Int} {i : Nat} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
      cases i with
      | zero => simp at hi
      | succ i =>
          simp [List.getD]
          apply ih
          simpa using hi

theorem ringEval_zp_eq_zsum_n (z : ZP) (l : List Int) (n : Nat)
    (hlen : l.length ≤ n) :
    ringEval zpCRing z l =
      zsum (fun i => zmul (zpOfInt (l.getD i 0)) (zpow z i)) n := by
  rw [ringEval_zp_eq_zsum]
  have hzero : ∀ i, l.length ≤ i → zmul (zpOfInt (l.getD i 0)) (zpow z i) = zzero := by
    intro i hi
    have hget : l.getD i 0 = 0 := getD_zero_of_ge hi
    rw [hget, zpOfInt_zero]
    exact zmul_zero_left _
  have hn : l.length + (n - l.length) = n := by omega
  have htail := zsum_tail_zero (fun i => zmul (zpOfInt (l.getD i 0)) (zpow z i))
    (fun _ => zzero) l.length (n - l.length) (fun _ _ => rfl) hzero
  rw [hn] at htail
  exact htail.symm

theorem nttForward_eval (n : Nat) (root : ZP) (l : List Int) (k : Nat)
    (hlen : l.length ≤ n) :
    nttForward n root (fun i => zpOfInt (l.getD i 0)) k =
      ringEval zpCRing (zpow root (2 * k + 1)) l := by
  rw [ringEval_zp_eq_zsum_n (zpow root (2 * k + 1)) l n hlen]
  unfold nttForward
  apply zsum_congr
  intro i hi
  rw [zpow_mul_base]


theorem nttForward_polyMul_eq (n : Nat) (root : ZP)
    (a b : List Int) (k : Nat)
    (ha : a.length ≤ n) (hb : b.length ≤ n)
    (hab : (polyMul a b).length ≤ n) :
    nttForward n root (fun i => zpOfInt ((polyMul a b).getD i 0)) k =
      zmul (nttForward n root (fun i => zpOfInt (a.getD i 0)) k)
        (nttForward n root (fun i => zpOfInt (b.getD i 0)) k) := by
  rw [nttForward_eval n root a k ha, nttForward_eval n root b k hb,
    nttForward_eval n root (polyMul a b) k hab]
  exact ringEval_polyMul zpCRing (zpow root (2 * k + 1)) a b


theorem foldMod_length (n : Nat) (c : List Int) :
    (foldMod n c).length = n := by
  simp [foldMod]

theorem getD_foldMod_lt {n i : Nat} (hi : i < n) (c : List Int) :
    (foldMod n c).getD i 0 = c.getD i 0 - c.getD (i + n) 0 := by
  unfold foldMod
  have hlen : i < ((List.range n).map
      (fun j => c.getD j 0 - c.getD (j + n) 0)).length := by
    rw [List.length_map, List.length_range]
    exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp [List.getElem_map, List.getElem_range]

theorem zpOfInt_sub (a b : Int) :
    zpOfInt (a - b) = zadd (zpOfInt a) (zneg (zpOfInt b)) := by
  have h : a - b = a + (-b) := by omega
  rw [h, zpOfInt_add, zpOfInt_neg]

theorem zsum_neg (f : Nat → ZP) (n : Nat) :
    zsum (fun k => zneg (f k)) n = zneg (zsum f n) := by
  induction n with
  | zero =>
      change zzero = zneg zzero
      decide
  | succ n ih =>
      rw [zsum_succ, zsum_succ, ih, zneg_add]

theorem zmul_zneg_left (x y : ZP) :
    zmul (zneg x) y = zneg (zmul x y) := by
  rw [zmul_comm (zneg x) y, zneg_mul y x, zmul_comm y x]

theorem zpow_shift_neg (n r : Nat) (z : ZP)
    (hneg : zpow z n = zneg zone) :
    zpow z (n + r) = zneg (zpow z r) := by
  rw [zpow_add, hneg, zmul_zneg_left, zmul_comm zone (zpow z r), zmul_one]

theorem ringEval_foldMod_le (n : Nat) (z : ZP) (c : List Int)
    (hlen : c.length ≤ 2 * n) (hneg : zpow z n = zneg zone) :
    ringEval zpCRing z (foldMod n c) = ringEval zpCRing z c := by
  let term : Nat → ZP := fun j => zmul (zpOfInt (c.getD j 0)) (zpow z j)
  let G : Nat → ZP := fun i => zmul (zpOfInt (c.getD (i + n) 0)) (zpow z i)
  have hfold_len : (foldMod n c).length ≤ n := by
    rw [foldMod_length]
    exact Nat.le_refl n
  -- left side folded evaluation
  have hleft : ringEval zpCRing z (foldMod n c) =
      zadd (zsum term n) (zneg (zsum G n)) := by
    rw [ringEval_zp_eq_zsum_n z (foldMod n c) n hfold_len]
    have hterms : ∀ i, i < n →
        zmul (zpOfInt ((foldMod n c).getD i 0)) (zpow z i) =
          zadd (term i) (zneg (G i)) := by
      intro i hi
      rw [FipsQ.getD_foldMod_lt hi c, zpOfInt_sub, zadd_mul, zmul_zneg_left]
    rw [show zsum (fun i => zmul (zpOfInt ((foldMod n c).getD i 0)) (zpow z i)) n =
        zsum (fun i => zadd (term i) (zneg (G i))) n from zsum_congr hterms]
    rw [zsum_add, zsum_neg]
  -- right side padded and split
  have hterm_zero : ∀ j, c.length ≤ j → term j = zzero := by
    intro j hj
    have hget : c.getD j 0 = 0 := getD_zero_of_ge hj
    dsimp [term]
    rw [hget, zpOfInt_zero, zmul_zero_left]
  have hright_pad : ringEval zpCRing z c = zsum term (2 * n) := by
    rw [ringEval_zp_eq_zsum]
    have hpad := zsum_tail_zero term (fun _ => zzero) c.length (2 * n - c.length)
      (fun _ _ => rfl) hterm_zero
    have hsumlen : c.length + (2 * n - c.length) = 2 * n := by omega
    rw [hsumlen] at hpad
    exact hpad.symm
  have hright_split : zsum term (2 * n) = zadd (zsum term n) (zneg (zsum G n)) := by
    rw [show 2 * n = n + n by omega, zsum_split]
    congr 1
    have hfun : (fun j => term (n + j)) = (fun j => zneg (G j)) := by
      funext j
      dsimp [term, G]
      rw [zpow_shift_neg n j z hneg, zneg_mul, Nat.add_comm n j]
    rw [hfun, zsum_neg]
  rw [hleft, hright_pad, hright_split]

theorem polyAdd_length_le_max : ∀ (a b : List Int),
    (polyAdd a b).length ≤ max a.length b.length
  | [], b => by simp [polyAdd]
  | a :: as, [] => by simp [polyAdd]
  | a :: as, b :: bs => by
      simp only [polyAdd, List.length_cons]
      have h := polyAdd_length_le_max as bs
      omega

theorem polyMul_length_le : ∀ (a b : List Int),
    (polyMul a b).length ≤ a.length + b.length
  | [], b => by simp [polyMul]
  | a :: as, b => by
      simp only [polyMul]
      have hsc : (scalarMul a b).length = b.length := by simp [scalarMul]
      have hshift : (shiftX (polyMul as b)).length = (polyMul as b).length + 1 := rfl
      have hadd := polyAdd_length_le_max (scalarMul a b) (shiftX (polyMul as b))
      have ih := polyMul_length_le as b
      rw [hsc, hshift] at hadd
      simp only [List.length_cons]
      omega

theorem zpow_neg_one_odd (k : Nat) :
    zpow (zneg zone) (2 * k + 1) = zneg zone := by
  rw [zpow_add, zpow_neg_one_two_mul, zpow_one]
  exact zmul_one (zneg zone)

theorem zpow_odd_root_neg (n k : Nat) (root : ZP)
    (hneg : zpow root n = zneg zone) :
    zpow (zpow root (2 * k + 1)) n = zneg zone := by
  rw [← zpow_mul_base]
  rw [Nat.mul_comm (2 * k + 1) n, zpow_mul_base, hneg, zpow_neg_one_odd k]

def coeffZ (l : List Int) : Nat → ZP := fun i => zpOfInt (l.getD i 0)

theorem nttForward_foldMod_polyMul_eq (n : Nat) (root : ZP)
    (a b : List Int) (k : Nat)
    (ha : a.length ≤ n) (hb : b.length ≤ n)
    (hneg : zpow root n = zneg zone) :
    nttForward n root (coeffZ (foldMod n (polyMul a b))) k =
      zmul (nttForward n root (coeffZ a) k)
        (nttForward n root (coeffZ b) k) := by
  let z := zpow root (2 * k + 1)
  have hfoldlen : (foldMod n (polyMul a b)).length ≤ n := by
    rw [foldMod_length]
    exact Nat.le_refl n
  have hprodlen : (polyMul a b).length ≤ 2 * n := by
    have hl := polyMul_length_le a b
    omega
  have hzneg : zpow z n = zneg zone := by
    dsimp [z]
    exact zpow_odd_root_neg n k root hneg
  change nttForward n root
      (fun i => zpOfInt ((foldMod n (polyMul a b)).getD i 0)) k =
    zmul (nttForward n root (fun i => zpOfInt (a.getD i 0)) k)
      (nttForward n root (fun i => zpOfInt (b.getD i 0)) k)
  rw [nttForward_eval n root (foldMod n (polyMul a b)) k hfoldlen]
  rw [nttForward_eval n root a k ha]
  rw [nttForward_eval n root b k hb]
  have hfold := ringEval_foldMod_le n (zpow root (2 * k + 1)) (polyMul a b)
    hprodlen hzneg
  have hpoly := ringEval_polyMul zpCRing (zpow root (2 * k + 1)) a b
  exact hfold.trans hpoly

theorem nttInverse_foldMod_polyMul512 (a b : List Int)
    (ha : a.length ≤ 512) (hb : b.length ≤ 512)
    (i : Nat) (hi : i < 512) :
    nttInverse512
      (fun k => zmul (nttForward512 (coeffZ a) k)
        (nttForward512 (coeffZ b) k)) i =
      zpOfInt ((foldMod 512 (polyMul a b)).getD i 0) := by
  have hforward : (fun k => zmul (nttForward512 (coeffZ a) k)
      (nttForward512 (coeffZ b) k)) =
      nttForward512 (coeffZ (foldMod 512 (polyMul a b))) := by
    funext k
    dsimp [nttForward512]
    exact (nttForward_foldMod_polyMul_eq 512 zpRoot512 a b k ha hb
      zpRoot512_pow).symm
  rw [hforward]
  exact nttInverse_nttForward512 (coeffZ (foldMod 512 (polyMul a b))) i hi

theorem nttInverse_foldMod_polyMul1024 (a b : List Int)
    (ha : a.length ≤ 1024) (hb : b.length ≤ 1024)
    (i : Nat) (hi : i < 1024) :
    nttInverse1024
      (fun k => zmul (nttForward1024 (coeffZ a) k)
        (nttForward1024 (coeffZ b) k)) i =
      zpOfInt ((foldMod 1024 (polyMul a b)).getD i 0) := by
  have hforward : (fun k => zmul (nttForward1024 (coeffZ a) k)
      (nttForward1024 (coeffZ b) k)) =
      nttForward1024 (coeffZ (foldMod 1024 (polyMul a b))) := by
    funext k
    dsimp [nttForward1024]
    exact (nttForward_foldMod_polyMul_eq 1024 zpRoot1024 a b k ha hb
      zpRoot1024_pow).symm
  rw [hforward]
  exact nttInverse_nttForward1024 (coeffZ (foldMod 1024 (polyMul a b))) i hi



theorem natSmul_val (n : Nat) : (natSmul n).val = n % FP := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change ((natSmul n).val + zone.val) % FP = (n + 1) % FP
      have hzone : zone.val = 1 := rfl
      rw [ih, hzone]
      rw [Nat.add_mod n 1 FP]
      simp

theorem natSmul_eq (a : ZP) : natSmul a.val = a := by
  apply Fin.ext
  rw [natSmul_val]
  exact Nat.mod_eq_of_lt a.isLt

theorem zpOfInt_fp : zpOfInt (FP : Int) = zzero := by
  change natSmul FP = zzero
  apply Fin.ext
  rw [natSmul_val]
  simp [zzero]

theorem zpOfInt_ofNat_eq (n : Nat) : zpOfInt (Int.ofNat n) = natSmul n := rfl

theorem zpOfInt_sub_eq (a b : Int) :
    zpOfInt (a - b) = zadd (zpOfInt a) (zneg (zpOfInt b)) := by
  have h : a - b = a + (-b) := by omega
  rw [h, zpOfInt_add, zpOfInt_neg]

def zpLift (a : ZP) : Int :=
  if a.val ≤ 6144 then (a.val : Int) else (a.val : Int) - 12289

theorem zpLift_bounds (a : ZP) :
    -(6144 : Int) ≤ zpLift a ∧ zpLift a ≤ 6144 := by
  unfold zpLift
  have h : a.val < 12289 := a.isLt
  by_cases hlow : a.val ≤ 6144
  · rw [ite_eq_left hlow]
    constructor <;> omega
  · rw [ite_eq_right hlow]
    constructor <;> omega

theorem zpOfInt_zpLift (a : ZP) : zpOfInt (zpLift a) = a := by
  unfold zpLift
  have hFP : (12289 : Int) = (FP : Int) := rfl
  by_cases hlow : a.val ≤ 6144
  · rw [ite_eq_left hlow]
    change natSmul a.val = a
    exact natSmul_eq a
  · rw [ite_eq_right hlow]
    rw [zpOfInt_sub_eq, hFP, zpOfInt_fp]
    have hneg0 : zneg zzero = zzero := by decide
    rw [hneg0, zadd_zero]
    change natSmul a.val = a
    exact natSmul_eq a

def nttMul512 (a b : List Int) : List ZP :=
  (List.range 512).map (fun i =>
    nttInverse512 (fun k => zmul (nttForward512 (coeffZ a) k)
      (nttForward512 (coeffZ b) k)) i)

def nttMul1024 (a b : List Int) : List ZP :=
  (List.range 1024).map (fun i =>
    nttInverse1024 (fun k => zmul (nttForward1024 (coeffZ a) k)
      (nttForward1024 (coeffZ b) k)) i)

theorem getD_range_map (f : Nat → ZP) {n i : Nat} (hi : i < n) :
    ((List.range n).map f).getD i zzero = f i := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hi)]
  simp [List.getElem_map, List.getElem_range]

theorem nttMul512_getD (a b : List Int) (ha : a.length ≤ 512)
    (hb : b.length ≤ 512) (i : Nat) (hi : i < 512) :
    (nttMul512 a b).getD i zzero =
      zpOfInt ((foldMod 512 (polyMul a b)).getD i 0) := by
  unfold nttMul512
  rw [getD_range_map _ hi]
  exact nttInverse_foldMod_polyMul512 a b ha hb i hi

theorem nttMul1024_getD (a b : List Int) (ha : a.length ≤ 1024)
    (hb : b.length ≤ 1024) (i : Nat) (hi : i < 1024) :
    (nttMul1024 a b).getD i zzero =
      zpOfInt ((foldMod 1024 (polyMul a b)).getD i 0) := by
  unfold nttMul1024
  rw [getD_range_map _ hi]
  exact nttInverse_foldMod_polyMul1024 a b ha hb i hi

def liftNttMul512 (a b : List Int) : List Int :=
  (nttMul512 a b).map zpLift

def liftNttMul1024 (a b : List Int) : List Int :=
  (nttMul1024 a b).map zpLift

theorem liftNttMul512_zpOfInt (a b : List Int) (ha : a.length ≤ 512)
    (hb : b.length ≤ 512) (i : Nat) (hi : i < 512) :
    zpOfInt ((liftNttMul512 a b).getD i 0) =
      zpOfInt ((foldMod 512 (polyMul a b)).getD i 0) := by
  unfold liftNttMul512
  have hlen : (nttMul512 a b).length = 512 := by
    simp [nttMul512]
  have hlist : (List.map zpLift (nttMul512 a b)).getD i 0 =
      zpLift ((nttMul512 a b).getD i zzero) := by
    have hi' : i < (nttMul512 a b).length := by rw [hlen]; exact hi
    have hi_map : i < (List.map zpLift (nttMul512 a b)).length := by
      rw [List.length_map, hlen]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_map]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    simp only [List.getElem_map, Option.getD_some]
  rw [hlist, zpOfInt_zpLift, nttMul512_getD a b ha hb i hi]

theorem liftNttMul1024_zpOfInt (a b : List Int) (ha : a.length ≤ 1024)
    (hb : b.length ≤ 1024) (i : Nat) (hi : i < 1024) :
    zpOfInt ((liftNttMul1024 a b).getD i 0) =
      zpOfInt ((foldMod 1024 (polyMul a b)).getD i 0) := by
  unfold liftNttMul1024
  have hlen : (nttMul1024 a b).length = 1024 := by
    simp [nttMul1024]
  have hlist : (List.map zpLift (nttMul1024 a b)).getD i 0 =
      zpLift ((nttMul1024 a b).getD i zzero) := by
    have hi' : i < (nttMul1024 a b).length := by rw [hlen]; exact hi
    have hi_map : i < (List.map zpLift (nttMul1024 a b)).length := by
      rw [List.length_map, hlen]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_map]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    simp only [List.getElem_map, Option.getD_some]
  rw [hlist, zpOfInt_zpLift, nttMul1024_getD a b ha hb i hi]


theorem zneg_val (x : ZP) :
    (zneg x).val = if x.val = 0 then 0 else FP - x.val := by
  unfold zneg
  change (12289 - x.val) % 12289 = if x.val = 0 then 0 else 12289 - x.val
  have hx := x.isLt
  change x.val < 12289 at hx
  by_cases h0 : x.val = 0
  · rw [ite_eq_left h0, h0]
  · have hpos : 0 < x.val := by omega
    have hlt : 12289 - x.val < 12289 := by omega
    rw [ite_eq_right h0, Nat.mod_eq_of_lt hlt]

theorem zpOfInt_ofNat_val (n : Nat) :
    (zpOfInt (Int.ofNat n)).val = n % FP := natSmul_val n

theorem zpOfInt_negSucc_val (n : Nat) :
    (zpOfInt (Int.negSucc n)).val =
      if (n + 1) % FP = 0 then 0 else FP - (n + 1) % FP := by
  unfold zpOfInt
  rw [zneg_val, natSmul_val]

theorem zpLift_zpOfInt_of_bounds {a : Int}
    (hlo : -(6144 : Int) ≤ a) (hhi : a ≤ 6144) :
    zpLift (zpOfInt a) = a := by
  cases a with
  | ofNat n =>
      have hhiInt : (n : Int) ≤ 6144 := hhi
      have hn : n ≤ 6144 := by omega
      have hval : (zpOfInt (Int.ofNat n)).val = n := by
        rw [zpOfInt_ofNat_val]
        change n % 12289 = n
        exact Nat.mod_eq_of_lt (by omega)
      unfold zpLift
      rw [hval]
      change (if n ≤ 6144 then (n : Int) else (n : Int) - 12289) = Int.ofNat n
      rw [ite_eq_left hn]
      rfl
  | negSucc n =>
      have hloInt : -((n + 1 : Nat) : Int) ≥ -(6144 : Int) := by
        rw [Int.negSucc_eq] at hlo
        omega
      have hhiNz : ((n + 1 : Nat) : Int) ≤ 6144 := by omega
      have hn : n + 1 ≤ 6144 := by omega
      have hmod : (n + 1) % 12289 = n + 1 := Nat.mod_eq_of_lt (by omega)
      have hne : n + 1 ≠ 0 := by omega
      have hval : (zpOfInt (Int.negSucc n)).val = 12289 - (n + 1) := by
        rw [zpOfInt_negSucc_val]
        change (if (n + 1) % 12289 = 0 then 0 else 12289 - (n + 1) % 12289) = _
        rw [hmod]
        change (if n + 1 = 0 then 0 else 12289 - (n + 1)) = _
        rw [ite_eq_right hne]
      unfold zpLift
      have hnot : ¬ 12289 - (n + 1) ≤ 6144 := by omega
      rw [hval]
      change (if 12289 - (n + 1) ≤ 6144 then ((12289 - (n + 1) : Nat) : Int)
        else ((12289 - (n + 1) : Nat) : Int) - 12289) = Int.negSucc n
      rw [ite_eq_right hnot]
      have hle : n + 1 ≤ 12289 := by omega
      have hcast : ((12289 - (n + 1) : Nat) : Int) = (12289 : Int) - ((n + 1 : Nat) : Int) :=
        Int.natCast_sub hle
      rw [hcast, Int.negSucc_eq]
      omega

theorem natAbs_le_iff_bounds (x : Int) (N : Nat) :
    x.natAbs ≤ N ↔ -(N : Int) ≤ x ∧ x ≤ N := by
  cases x with
  | ofNat n =>
      constructor
      · intro h
        constructor <;> omega
      · intro h
        omega
  | negSucc n =>
      rw [Int.negSucc_eq]
      constructor
      · intro h
        have h' : n + 1 ≤ N := by omega
        omega
      · intro h
        omega

theorem zpLift_zpOfInt_natAbs_le (a : Int) :
    (zpLift (zpOfInt a)).natAbs ≤ a.natAbs := by
  by_cases hsmall : -(6144 : Int) ≤ a ∧ a ≤ 6144
  · rw [zpLift_zpOfInt_of_bounds hsmall.1 hsmall.2]
    omega
  · have hlarge : 6144 < a ∨ a < -6144 := by omega
    have hb := zpLift_bounds (zpOfInt a)
    have hy : (zpLift (zpOfInt a)).natAbs ≤ 6144 :=
      (natAbs_le_iff_bounds _ 6144).mpr hb
    have ha : 6145 ≤ a.natAbs := by
      by_cases hpos : 0 ≤ a
      · have ha' : (a.natAbs : Int) = a := Int.natAbs_of_nonneg hpos
        omega
      · have hneg : 0 ≤ -a := by omega
        have hneg' : ((-a).natAbs : Int) = -a := Int.natAbs_of_nonneg hneg
        rw [Int.natAbs_neg] at hneg'
        omega
    omega
end FipsQ

theorem getD_nil_int (i : Nat) : ([] : List Int).getD i 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [List.getD] using ih

theorem polyNeg_getD (a : List Int) (i : Nat) :
    (polyNeg a).getD i 0 = -(a.getD i 0) := by
  induction a generalizing i with
  | nil => simp [polyNeg, List.getD]
  | cons x xs ih =>
      cases i with
      | zero => simp [polyNeg, List.getD]
      | succ i =>
          simp only [polyNeg, List.map_cons, List.getD]
          exact ih i

theorem polyAdd_getD (a b : List Int) (i : Nat) :
    (polyAdd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction a generalizing b i with
  | nil =>
      rw [polyAdd, getD_nil_int i]
      omega
  | cons x xs ih =>
      cases b with
      | nil =>
          simp only [polyAdd]
          rw [getD_nil_int i]
          omega
      | cons y ys =>
          cases i with
          | zero => simp [polyAdd, List.getD]
          | succ i =>
              simp only [polyAdd, List.getD]
              exact ih ys i

theorem polySub_getD (a b : List Int) (i : Nat) :
    (polySub a b).getD i 0 = a.getD i 0 - b.getD i 0 := by
  unfold polySub
  rw [polyAdd_getD, polyNeg_getD]
  omega

theorem foldMod_polySub_getD (n : Nat) (a b : List Int) (i : Nat) :
    (foldMod n (polySub a b)).getD i 0 =
      (foldMod n a).getD i 0 - (foldMod n b).getD i 0 := by
  by_cases hi : i < n
  · rw [FipsQ.getD_foldMod_lt hi, FipsQ.getD_foldMod_lt hi, FipsQ.getD_foldMod_lt hi]
    rw [polySub_getD, polySub_getD]
    omega
  · have hge : n ≤ i := by omega
    have h0 : (foldMod n (polySub a b)).getD i 0 = 0 :=
      FipsQ.getD_zero_of_ge (by rw [FipsQ.foldMod_length]; exact hge)
    have h1 : (foldMod n a).getD i 0 = 0 :=
      FipsQ.getD_zero_of_ge (by rw [FipsQ.foldMod_length]; exact hge)
    have h2 : (foldMod n b).getD i 0 = 0 :=
      FipsQ.getD_zero_of_ge (by rw [FipsQ.foldMod_length]; exact hge)
    rw [h0, h1, h2]
    rfl

theorem foldMod_getD_of_length_le {n i : Nat} {a : List Int}
    (hlen : a.length ≤ n) (hi : i < n) :
    (foldMod n a).getD i 0 = a.getD i 0 := by
  rw [FipsQ.getD_foldMod_lt hi]
  have hzero : a.getD (i + n) 0 = 0 := by
    apply FipsQ.getD_zero_of_ge
    omega
  rw [hzero]
  exact Int.sub_zero _
end FixedPoint
