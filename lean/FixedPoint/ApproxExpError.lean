import FixedPoint.FipsRejectionWeights

namespace FixedPoint

def polyEval : List Rat → Rat → Rat
  | [], _ => 0
  | a :: p, z => a + z * polyEval p z

def addHead (c : Rat) : List Rat → List Rat
  | [] => [c]
  | x :: xs => (c + x) :: xs

theorem polyEval_addHead (c : Rat) (q : List Rat) (w : Rat) :
    polyEval (addHead c q) w = c + polyEval q w := by
  induction q with
  | nil => simp [addHead, polyEval]
  | cons x xs ih =>
      simp [addHead, polyEval]
      grind

def mulLinear : List Rat → Rat → List Rat
  | [], _ => []
  | a :: rest, m => (m * a) :: addHead a (mulLinear rest m)

theorem polyEval_mulLinear (q : List Rat) (m w : Rat) :
    polyEval (mulLinear q m) w = (m + w) * polyEval q w := by
  induction q with
  | nil => simp [mulLinear, polyEval]
  | cons a rest ih =>
      simp only [mulLinear, polyEval, polyEval_addHead, ih]
      grind

def shiftPoly : List Rat → Rat → List Rat
  | [], _ => []
  | a :: rest, m => addHead a (mulLinear (shiftPoly rest m) m)

theorem polyEval_shiftPoly (p : List Rat) (m w : Rat) :
    polyEval (shiftPoly p m) w = polyEval p (m + w) := by
  induction p with
  | nil => simp [shiftPoly, polyEval]
  | cons a rest ih =>
      simp only [shiftPoly, polyEval_addHead, polyEval_mulLinear, ih]
      simp only [polyEval]

def evalBound : List Rat → Rat → Rat
  | [], _ => 0
  | c :: rest, h => c.abs + h * evalBound rest h

theorem rat_le_neg_of_not_le {a : Rat} (h : ¬ 0 ≤ a) : a ≤ 0 := by
  rcases @Rat.le_total 0 a with hle | hle
  · exact absurd hle h
  · exact hle

theorem rat_abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  by_cases ha : 0 ≤ a
  · have haa : a.abs = a := Rat.abs_of_nonneg ha
    by_cases hb : 0 ≤ b
    · have hab : 0 ≤ a + b := by grind
      rw [Rat.abs_of_nonneg hab, haa, Rat.abs_of_nonneg hb]
      exact Rat.le_refl
    · have hbn : b ≤ 0 := rat_le_neg_of_not_le hb
      have hbb : b.abs = -b := Rat.abs_of_nonpos hbn
      by_cases hab : 0 ≤ a + b
      · rw [Rat.abs_of_nonneg hab, haa, hbb]; grind
      · have habn : a + b ≤ 0 := rat_le_neg_of_not_le hab
        rw [Rat.abs_of_nonpos habn, haa, hbb]; grind
  · have han : a ≤ 0 := rat_le_neg_of_not_le ha
    have haa : a.abs = -a := Rat.abs_of_nonpos han
    by_cases hb : 0 ≤ b
    · have hbb : b.abs = b := Rat.abs_of_nonneg hb
      by_cases hab : 0 ≤ a + b
      · rw [Rat.abs_of_nonneg hab, haa, hbb]; grind
      · have habn : a + b ≤ 0 := rat_le_neg_of_not_le hab
        rw [Rat.abs_of_nonpos habn, haa, hbb]; grind
    · have hbn : b ≤ 0 := rat_le_neg_of_not_le hb
      have hbb : b.abs = -b := Rat.abs_of_nonpos hbn
      have habn : a + b ≤ 0 := by grind
      rw [Rat.abs_of_nonpos habn, haa, hbb]; grind

theorem rat_abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  by_cases ha : 0 ≤ a
  · have haa : a.abs = a := Rat.abs_of_nonneg ha
    by_cases hb : 0 ≤ b
    · have hab : 0 ≤ a * b := Rat.mul_nonneg ha hb
      rw [Rat.abs_of_nonneg hab, haa, Rat.abs_of_nonneg hb]
    · have hbn : b ≤ 0 := rat_le_neg_of_not_le hb
      have hpb : 0 ≤ a * (-b) := Rat.mul_nonneg ha (by grind)
      have heq : a * b = -(a * (-b)) := by grind
      have hle : a * b ≤ 0 := by grind
      rw [Rat.abs_of_nonpos hle, haa, Rat.abs_of_nonpos hbn]; grind
  · have han : a ≤ 0 := rat_le_neg_of_not_le ha
    have haa : a.abs = -a := Rat.abs_of_nonpos han
    by_cases hb : 0 ≤ b
    · have hpb : 0 ≤ (-a) * b := Rat.mul_nonneg (by grind) hb
      have heq : a * b = -((-a) * b) := by grind
      have hle : a * b ≤ 0 := by grind
      rw [Rat.abs_of_nonpos hle, haa, Rat.abs_of_nonneg hb]; grind
    · have hbn : b ≤ 0 := rat_le_neg_of_not_le hb
      have hpb : 0 ≤ (-a) * (-b) := Rat.mul_nonneg (by grind) (by grind)
      have heq : a * b = (-a) * (-b) := by grind
      have hge : 0 ≤ a * b := by grind
      rw [Rat.abs_of_nonneg hge, haa, Rat.abs_of_nonpos hbn]; grind

theorem polyEval_abs_le_bound (q : List Rat) (w h : Rat)
    (hh : 0 ≤ h) (hw : w.abs ≤ h) :
    (polyEval q w).abs ≤ evalBound q h := by
  induction q with
  | nil => simp [polyEval, evalBound]
  | cons c rest ih =>
      have h1 : (polyEval (c :: rest) w).abs ≤ c.abs + (w * polyEval rest w).abs := by
        simp only [polyEval]
        exact rat_abs_add_le c (w * polyEval rest w)
      have h2 : (w * polyEval rest w).abs ≤ h * evalBound rest h := by
        rw [rat_abs_mul]
        have hM : 0 ≤ (polyEval rest w).abs := Rat.abs_nonneg
        have ha : w.abs * (polyEval rest w).abs ≤ h * (polyEval rest w).abs :=
          Rat.mul_le_mul_of_nonneg_right hw hM
        have hb : h * (polyEval rest w).abs ≤ h * evalBound rest h :=
          Rat.mul_le_mul_of_nonneg_left ih hh
        exact Rat.le_trans ha hb
      have := Rat.le_trans h1 (Rat.add_le_add_left.mpr h2)
      simpa [evalBound] using this

end FixedPoint

namespace FixedPoint

def pList13Lit : List Rat :=
  [ ((9223372036854775808 : Rat) / (2^63 : Nat)),
    (-(9223372036854728704 : Rat) / (2^63 : Nat)),
    ((4611686018427565056 : Rat) / (2^63 : Nat)),
    (-(1537228672812056320 : Rat) / (2^63 : Nat)),
    ((384307168197152512 : Rat) / (2^63 : Nat)),
    (-(76861433589428176 : Rat) / (2^63 : Nat)),
    ((12810238987800554 : Rat) / (2^63 : Nat)),
    (-(1830034511206115 : Rat) / (2^63 : Nat)),
    ((228754078003076 : Rat) / (2^63 : Nat)),
    (-(25415798087749 : Rat) / (2^63 : Nat)),
    ((2542029181962 : Rat) / (2^63 : Nat)),
    (-(233346759686 : Rat) / (2^63 : Nat)),
    ((19127174051 : Rat) / (2^63 : Nat)) ]

def pCoeffF (k : Nat) : Rat :=
  if k ≤ 12 then
    let c : Nat := fipsExpmCoeffs.getD (12 - k) 0
    if k % 2 = 0 then (c : Rat) / (2^63 : Nat) else (-(c : Rat)) / (2^63 : Nat)
  else 0

def pList13 : List Rat := (List.range 13).map pCoeffF

theorem pList13_eq_lit : pList13 = pList13Lit := by
  unfold pList13
  rw [show List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] by decide]
  simp [pCoeffF, fipsExpmCoeffs, pList13Lit]

def factF : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factF n

def eCoeffF (k : Nat) : Rat :=
  if k % 2 = 0 then (1 : Rat) / (factF k : Nat) else -((1 : Rat) / (factF k : Nat))

def eList48 : List Rat := (List.range 49).map eCoeffF

def qList48 : List Rat :=
  List.zipWith (fun a b => a - b) (pList13 ++ List.replicate 36 (0 : Rat)) eList48

def tailCoeffs : List Nat :=
  [ 233346759686,
    2542029181962,
    25415798087749,
    228754078003076,
    1830034511206115,
    12810238987800554,
    76861433589428176,
    384307168197152512,
    1537228672812056320,
    4611686018427565056,
    9223372036854728704,
    9223372036854775808 ]

def ratHornerFrom (cs : List Nat) (c0 : Nat) (z : Rat) : Rat :=
  cs.foldl (fun (y : Rat) (c : Nat) => (c : Rat) - y * z) (c0 : Rat)

theorem ratHornerFrom_eq_poly (z : Rat) :
    ratHornerFrom fipsExpmCoeffs.tail 0x00000004741183A3 z =
      (2^63 : Rat) * polyEval pList13 z := by
  rw [pList13_eq_lit]
  have htail : fipsExpmCoeffs.tail = tailCoeffs := by decide
  unfold ratHornerFrom
  rw [htail]
  simp only [tailCoeffs, List.foldl, pList13Lit, polyEval]
  grind

end FixedPoint

namespace FixedPoint

theorem rat_abs_le_of_bounds {x h : Rat} (_hh : 0 ≤ h)
    (hlo : -h ≤ x) (hhi : x ≤ h) : x.abs ≤ h := by
  by_cases hx : 0 ≤ x
  · rw [Rat.abs_of_nonneg hx]; exact hhi
  · have hxn : x ≤ 0 := rat_le_neg_of_not_le hx
    rw [Rat.abs_of_nonpos hxn]; grind

theorem exists_interval (z : Rat) (h0 : 0 ≤ z) (hL : z ≤ 7/10) :
    ∃ i : Nat, i < 14 ∧
      (z - (((2*i+1 : Nat) : Rat) / 40)).abs ≤ (1 : Rat) / 40 := by
  let k : Int := (z * 20).floor
  have hk_le : (k : Rat) ≤ z * 20 := by
    dsimp [k]; exact Rat.floor_le _
  have hk_lt : z * 20 < (k : Rat) + 1 := by
    dsimp [k]; have := Rat.lt_floor_add_one (z * 20); simpa using this
  have hk0 : (0 : Int) ≤ k := by
    have hmono := Rat.floor_monotone (a := (0 : Rat)) (b := z * 20) (by grind)
    have hf0 : ((0 : Rat).floor) = 0 := by decide
    rw [hf0] at hmono
    exact hmono
  have hk_upper : k ≤ 14 := by
    have : (k : Rat) < 15 := by grind
    have hk_int : k < (15 : Int) := by exact_mod_cast this
    omega
  by_cases h14 : k = 14
  · refine ⟨13, by decide, ?_⟩
    have hz_eq : z = (7 : Rat) / 10 := by
      have h1 : (k : Rat) = 14 := by rw [h14]; decide
      have h2 : (14 : Rat) ≤ z * 20 := by simpa [h1] using hk_le
      have h20le : z * 20 ≤ 14 := by
        have hm := Rat.mul_le_mul_of_nonneg_left hL (by grind : (0 : Rat) ≤ 20)
        have he : (20 : Rat) * ((7 : Rat) / 10) = 14 := by grind
        rw [he] at hm
        rw [Rat.mul_comm z 20]
        exact hm
      have heq : z * 20 = 14 := Rat.le_antisymm h20le h2
      grind
    rw [hz_eq]
    have hzabs : ((7 : Rat)/10 - (((2*13+1 : Nat)) : Rat)/40).abs = (1 : Rat)/40 := by
      have hval : (7 : Rat)/10 - (((2*13+1 : Nat)) : Rat)/40 = (1 : Rat)/40 := by grind
      rw [hval, Rat.abs_of_nonneg (by grind : (0 : Rat) ≤ (1 : Rat)/40)]
    rw [hzabs]
    exact Rat.le_refl
  · have hk13 : k ≤ 13 := by omega
    let i : Nat := k.toNat
    have hki : (i : Int) = k := by
      dsimp [i]
      exact Int.toNat_of_nonneg hk0
    have hkiRat : (i : Rat) = (k : Rat) := by
      exact_mod_cast hki
    refine ⟨i, ?_, ?_⟩
    · omega
    · apply rat_abs_le_of_bounds (by grind : (0 : Rat) ≤ (1 : Rat)/40)
      · have hlo : (i : Rat) ≤ z * 20 := by simpa [hkiRat] using hk_le
        -- -1/40 ≤ z - (2i+1)/40  <=> i <= 20 z
        grind
      · have hhi : z * 20 < (i : Rat) + 1 := by simpa [hkiRat] using hk_lt
        grind



def intervalMid (i : Nat) : Rat := ((2*i+1 : Nat) : Rat) / 40



def QInt64 : List Int :=
  (List.range 49).map (fun k =>
    let A : Int := if k ≤ 12 then ((2 * fipsExpmCoeffs.getD (12 - k) 0 : Nat) : Int) else 0
    let B : Int := (((2^64 : Nat) / factF k : Nat) : Int)
    let v := A - B
    if k % 2 = 0 then v else -v)

def DInt64 : Nat := 18446744073709551616


def toR (l : List Int) : List Rat := l.map (fun (a : Int) => (a : Rat))

def mulLinearInt (R : List Int) (p : Int) : List Int :=
  List.zipWith (· + ·) ((R.map (fun a => p * a)) ++ [0])
    (0 :: R.map (fun a => 40 * a))

def addToHeadInt (d : Int) : List Int → List Int
  | [] => [d]
  | a :: as => (a + d) :: as

def shiftScaleInt (p : Int) : List Int → List Int
  | [] => []
  | q :: rest =>
      addToHeadInt (q * (40 ^ rest.length)) (mulLinearInt (shiftScaleInt p rest) p)

theorem polyEval_zipWith_add (a b : List Rat) (w : Rat)
    (hlen : a.length = b.length) :
    polyEval (List.zipWith (· + ·) a b) w = polyEval a w + polyEval b w := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => simp [polyEval]; grind
      | cons y ys => simp at hlen
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.zipWith, polyEval]
          have hlen' : xs.length = ys.length := by simpa using hlen
          rw [ih ys hlen']
          grind

theorem polyEval_scale_map (c w : Rat) (l : List Rat) :
    polyEval (l.map (fun a => c * a)) w = c * polyEval l w := by
  induction l with
  | nil => simp [polyEval]
  | cons a rest ih =>
      simp only [List.map_cons, polyEval, ih]
      grind

theorem polyEval_append_zero (l : List Rat) (w : Rat) :
    polyEval (l ++ [0]) w = polyEval l w := by
  induction l with
  | nil => simp [polyEval]; grind
  | cons a rest ih =>
      simp only [List.cons_append, polyEval]
      rw [ih]

theorem toR_map_intMul (l : List Int) (p : Int) :
    toR (l.map (fun a => p * a)) = (toR l).map (fun a => (p : Rat) * a) := by
  unfold toR
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons]
      rw [Rat.intCast_mul, ih]

theorem toR_zipWith_addInt (l1 l2 : List Int) :
    toR (List.zipWith (· + ·) l1 l2) =
      List.zipWith (· + ·) (toR l1) (toR l2) := by
  unfold toR
  rw [List.map_zipWith]
  have h : List.zipWith (fun x y : Int => ((x + y : Int) : Rat)) l1 l2 =
      List.zipWith (fun x y : Int => (x : Rat) + (y : Rat)) l1 l2 := by
    revert l2
    induction l1 with
    | nil => intro l2; cases l2 <;> simp
    | cons x xs ih =>
        intro l2
        cases l2 with
        | nil => simp
        | cons y ys =>
            simp only [List.zipWith]
            rw [Rat.intCast_add, ih ys]
  rw [h]
  rw [List.zipWith_map]

theorem polyEval_toR_mulLinearInt (R : List Int) (p : Int) (w : Rat) :
    polyEval (toR (mulLinearInt R p)) w =
      ((p : Rat) + 40 * w) * polyEval (toR R) w := by
  unfold mulLinearInt
  rw [toR_zipWith_addInt]
  have hlen : (toR ((R.map (fun a => p * a)) ++ [0])).length =
      (toR (0 :: R.map (fun a => 40 * a))).length := by
    simp [toR]
  rw [polyEval_zipWith_add _ _ w hlen]
  -- eval first component
  have hfirst : polyEval (toR ((R.map (fun a => p * a)) ++ [0])) w =
      (p : Rat) * polyEval (toR R) w := by
    have h1 : toR ((R.map (fun a => p * a)) ++ [0]) =
        (toR (R.map (fun a => p * a))) ++ [(0 : Rat)] := by
      unfold toR
      simp [List.map_append]
    rw [h1, polyEval_append_zero, toR_map_intMul, polyEval_scale_map]
  have hsecond : polyEval (toR (0 :: R.map (fun a => 40 * a))) w =
      (40 : Rat) * w * polyEval (toR R) w := by
    have h2 : toR (0 :: R.map (fun a => 40 * a)) =
        (0 : Rat) :: toR (R.map (fun a => 40 * a)) := by simp [toR]
    rw [h2]
    simp only [polyEval, Rat.zero_add]
    rw [toR_map_intMul, polyEval_scale_map]
    grind
  rw [hfirst, hsecond]
  grind

theorem rat_natCast_pow (a n : Nat) : ((a ^ n : Nat) : Rat) = (a : Rat)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Nat.pow_succ, Rat.natCast_mul, ih, Rat.pow_succ]

theorem polyEval_toR_addToHeadInt (d : Int) (R : List Int) (w : Rat) :
    polyEval (toR (addToHeadInt d R)) w = (d : Rat) + polyEval (toR R) w := by
  cases R with
  | nil => simp [addToHeadInt, toR, polyEval]
  | cons a as =>
      simp only [addToHeadInt, toR, List.map_cons, polyEval]
      rw [Rat.intCast_add]
      grind

theorem polyEval_toR_shiftScaleInt (Q : List Int) (p : Int) (w : Rat) :
    polyEval (toR (shiftScaleInt p Q)) w =
      (40 : Rat)^(Q.length - 1) *
        polyEval (toR Q) (((p : Rat) + 40 * w) / 40) := by
  induction Q with
  | nil => simp [shiftScaleInt, toR, polyEval]
  | cons q rest ih =>
      cases rest with
      | nil =>
          simp [shiftScaleInt, addToHeadInt, mulLinearInt, toR, polyEval]
      | cons a as =>
          have hrest := ih
          have hexp : (a :: as).length - 1 = as.length := rfl
          simp only [hexp] at hrest
          change polyEval (toR (addToHeadInt (q * (40 ^ (a :: as).length))
            (mulLinearInt (shiftScaleInt p (a :: as)) p))) w = _
          rw [polyEval_toR_addToHeadInt, polyEval_toR_mulLinearInt]
          rw [hrest]
          have hqcast : ((q * (40 ^ (a :: as).length) : Int) : Rat) =
              (q : Rat) * (40 : Rat)^(a :: as).length := by
            rw [Rat.intCast_mul]
            exact congrArg (fun t : Rat => (q : Rat) * t)
              (rat_natCast_pow (40 : Nat) (a :: as).length)
          rw [hqcast]
          have hpoly : polyEval (toR (q :: a :: as)) (((p : Rat) + 40 * w) / 40) =
              (q : Rat) + (((p : Rat) + 40 * w) / 40) *
                polyEval (toR (a :: as)) (((p : Rat) + 40 * w) / 40) := rfl
          rw [hpoly]
          have hqa : (40 : Rat)^((a :: as).length) =
              (40 : Rat) * (40 : Rat)^as.length := by
            have hlen1 : (a :: as).length = as.length + 1 := by simp
            rw [hlen1, Rat.pow_succ, Rat.mul_comm]
          rw [hqa]
          have hlenq : (q :: a :: as).length - 1 = as.length + 1 := by simp
          rw [hlenq, Rat.pow_succ]
          grind



def absBoundPoly : List Int → Nat
  | [] => 0
  | a :: rest => a.natAbs * 40^rest.length + absBoundPoly rest

theorem rat_abs_intCast (a : Int) : ((a : Rat)).abs = (a.natAbs : Rat) := by
  cases a with
  | ofNat n =>
      have h : ((Int.ofNat n : Int) : Rat) = (n : Rat) := rfl
      rw [h]
      have hnn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
      rw [Rat.abs_of_nonneg hnn]
      rfl
  | negSucc n =>
      have h : ((Int.negSucc n : Int) : Rat) = -((n+1 : Nat) : Rat) := by
        rw [show Int.negSucc n = -(Int.ofNat (n+1)) by rfl]
        rfl
      rw [h, Rat.abs_neg]
      have hnn : (0 : Rat) ≤ ((n+1 : Nat) : Rat) := Rat.natCast_nonneg
      rw [Rat.abs_of_nonneg hnn]
      rfl

theorem evalBound_toR (S : List Int) :
    evalBound (toR S) ((1 : Rat)/40) =
      (absBoundPoly S : Rat) / (40 : Rat)^(S.length - 1) := by
  induction S with
  | nil => simp [toR, absBoundPoly, evalBound]; grind
  | cons a rest ih =>
      cases rest with
      | nil =>
          simp [toR, absBoundPoly, evalBound]
          rw [rat_abs_intCast]
          grind
      | cons b rs =>
          change ((a : Rat)).abs + ((1 : Rat)/40) *
              evalBound (toR (b :: rs)) ((1 : Rat)/40) =
            (absBoundPoly (a :: b :: rs) : Rat) /
              (40 : Rat)^((a :: b :: rs).length - 1)
          rw [rat_abs_intCast, ih]
          have hB : absBoundPoly (a :: b :: rs) =
              a.natAbs * 40^((b :: rs).length) + absBoundPoly (b :: rs) := rfl
          have hlen : (a :: b :: rs).length - 1 = (b :: rs).length := by simp
          rw [hB, hlen]
          have hlenRest : (b :: rs).length = rs.length + 1 := rfl
          have hlenSub : (b :: rs).length - 1 = rs.length := by simp
          have hpow : (40 : Rat)^((b :: rs).length) =
              (40 : Rat) * (40 : Rat)^((b :: rs).length - 1) := by
            rw [hlenSub, hlenRest, Rat.pow_succ, Rat.mul_comm]
          rw [hpow]
          have hcast : ((a.natAbs * 40 ^ (b :: rs).length : Nat) : Rat) =
              (a.natAbs : Rat) *
                ((40 : Rat) * (40 : Rat)^((b :: rs).length - 1)) := by
            rw [Rat.natCast_mul, rat_natCast_pow]
            change (a.natAbs : Rat) * (40 : Rat)^((b :: rs).length) = _
            rw [hpow]
          rw [Rat.natCast_add, hcast]
          have hpowpos : (0 : Rat) < (40 : Rat)^((b :: rs).length - 1) :=
            Rat.pow_pos (by grind : (0 : Rat) < 40)
          have hne : (40 : Rat)^((b :: rs).length - 1) ≠ 0 := Rat.ne_of_gt hpowpos
          have h40ne : (40 : Rat) ≠ 0 := by grind
          simp only [Rat.div_def]
          grind


def intervalCheckK (i : Nat) : Bool :=
  let p : Int := (2 * i + 1 : Nat)
  let S := shiftScaleInt p QInt64
  decide (absBoundPoly S * 2^49 ≤ DInt64 * 40^(2*48))

def checkAllK : Bool := (List.range 14).all intervalCheckK

set_option maxRecDepth 100000 in
theorem checkAllK_true : checkAllK = true := by decide


theorem polyEval_toR_abs_le (S : List Int) (w : Rat) (hw : w.abs ≤ (1 : Rat)/40) :
    (polyEval (toR S) w).abs ≤
      (absBoundPoly S : Rat) / (40 : Rat)^(S.length - 1) := by
  have hh : (0 : Rat) ≤ (1 : Rat)/40 := by grind
  have h := polyEval_abs_le_bound (toR S) w ((1 : Rat)/40) hh hw
  rwa [evalBound_toR S] at h

def Qrat64 : List Rat := QInt64.map (fun (a : Int) => (a : Rat) / (2^64 : Nat))

theorem qrat_eq_scaled (z : Rat) :
    polyEval Qrat64 z = polyEval (toR QInt64) z / (2^64 : Nat) := by
  have hlist : Qrat64 =
      (toR QInt64).map (fun a => ((1 : Rat)/(2^64 : Nat)) * a) := by
    unfold Qrat64 toR
    induction QInt64 with
    | nil => rfl
    | cons a as ih =>
        simp only [List.map_cons]
        have e : ((a : Rat) / (2^64 : Nat)) =
            ((1 : Rat)/(2^64 : Nat)) * (a : Rat) := by grind
        rw [e, ih]
  rw [hlist, polyEval_scale_map, Rat.div_def]
  grind

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (i : Nat)
    (d : β) (da : α) (hi : i < l.length) :
    (l.map f).getD i d = f (l.getD i da) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

theorem getD_range_lt (n i : Nat) (hi : i < n) (d : Nat) :
    (List.range n).getD i d = i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range hi]
  rfl

theorem getD_zipWith_lt {α β γ : Type} (f : α → β → γ) (l1 : List α) (l2 : List β)
    (i : Nat) (d1 : α) (d2 : β) (d3 : γ)
    (hlen : l1.length = l2.length) (hi : i < l1.length) :
    (List.zipWith f l1 l2).getD i d3 = f (l1.getD i d1) (l2.getD i d2) := by
  induction l1 generalizing l2 i with
  | nil => simp at hi
  | cons a as ih =>
      cases l2 with
      | nil => simp at hlen
      | cons b bs =>
          cases i with
          | zero => simp [List.zipWith]
          | succ j =>
              have hlen' : as.length = bs.length := by simpa using hlen
              have hj : j < as.length := by simpa using hi
              simp only [List.zipWith, List.getD]
              exact ih bs j hlen' hj

theorem qList_getD (i : Nat) (hi : i < 49) :
    qList48.getD i 0 = pCoeffF i - eCoeffF i := by
  have hlenp : (pList13 ++ List.replicate 36 (0 : Rat)).length = 49 := by
    unfold pList13; simp
  have hl : (pList13 ++ List.replicate 36 (0 : Rat)).length = eList48.length := by
    rw [hlenp]; unfold eList48; simp
  unfold qList48
  have hzip := getD_zipWith_lt (fun a b : Rat => a - b)
    (pList13 ++ List.replicate 36 (0 : Rat)) eList48 i 0 0 0 hl (by rw [hlenp]; exact hi)
  rw [hzip]
  have hp : (pList13 ++ List.replicate 36 (0 : Rat)).getD i 0 = pCoeffF i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append]
    by_cases hlt : i < pList13.length
    · have hlen13 : pList13.length = 13 := by unfold pList13; simp
      have hlt13 : i < 13 := by rwa [hlen13] at hlt
      rw [if_pos hlt]
      unfold pList13
      rw [List.getElem?_map, List.getElem?_range hlt13]
      rfl
    · have hlen13 : pList13.length = 13 := by unfold pList13; simp
      have hge : ¬ i < 13 := by rwa [hlen13] at hlt
      rw [if_neg (by rwa [hlen13]), hlen13]
      have hlt36 : i - 13 < 36 := by omega
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp only [List.getElem_replicate]
      unfold pCoeffF
      simp [show ¬ i ≤ 12 by omega]
  have he : eList48.getD i 0 = eCoeffF i := by
    unfold eList48
    rw [getD_map_lt eCoeffF (List.range 49) i 0 0 hi, getD_range_lt 49 i hi 0]
  rw [hp, he]

theorem factF_pos (n : Nat) : 0 < factF n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [factF]; exact Nat.mul_pos (Nat.succ_pos n) ih

theorem coeff_close (i : Nat) (hi : i < 49) :
    (qList48.getD i 0 - ((QInt64.getD i 0 : Rat) / (2^64 : Nat))).abs ≤
      (1 : Rat)/(2^64 : Nat) := by
  rw [qList_getD i hi]
  have hQm : QInt64.getD i 0 =
      (let A : Int := if i ≤ 12 then ((2 * fipsExpmCoeffs.getD (12 - i) 0 : Nat) : Int) else 0
       let B : Int := (((2^64 : Nat) / factF i : Nat) : Int)
       let v := A - B
       if i % 2 = 0 then v else -v) := by
    unfold QInt64
    rw [getD_map_lt (fun k =>
      let A : Int := if k ≤ 12 then ((2 * fipsExpmCoeffs.getD (12 - k) 0 : Nat) : Int) else 0
      let B : Int := (((2^64 : Nat) / factF k : Nat) : Int)
      let v := A - B
      if k % 2 = 0 then v else -v) (List.range 49) i (0:Int) 0 hi,
      getD_range_lt 49 i hi 0]
  let S : Nat := 2^64
  let f : Nat := factF i
  let A : Nat := if i ≤ 12 then 2 * fipsExpmCoeffs.getD (12 - i) 0 else 0
  let qn : Nat := S / f
  let rem : Nat := S % f
  let s : Rat := if i % 2 = 0 then 1 else -1
  have hf : 0 < f := factF_pos i
  have hS : 0 < S := by decide
  have hmod : f * qn + rem = S := Nat.div_add_mod S f
  have hremlt : rem < f := Nat.mod_lt S hf
  have hp : pCoeffF i = s * ((A : Rat) / (S : Rat)) := by
    unfold pCoeffF
    dsimp [s, A, S]
    by_cases h1 : i ≤ 12 <;> by_cases h2 : i % 2 = 0 <;> simp [h1, h2] <;> grind
  have he : eCoeffF i = s * ((1 : Rat) / (f : Rat)) := by
    unfold eCoeffF
    dsimp [s, f]
    by_cases h2 : i % 2 = 0 <;> simp [h2] <;> grind
  have hQ : (((QInt64.getD i 0 : Int) : Rat)) =
      s * ((A : Rat) - (qn : Rat)) := by
    rw [hQm]
    dsimp only [s, A, qn, S, f]
    by_cases h1 : i ≤ 12 <;> by_cases h2 : i % 2 = 0 <;>
      simp only [h1, h2, ite_true, ite_false, Rat.intCast_sub, Rat.intCast_neg, Rat.intCast_natCast] <;> try simp <;> grind
  have hdiv : (f : Rat) * (qn : Rat) + (rem : Rat) = (S : Rat) := by
    exact_mod_cast hmod
  have hfRpos : (0 : Rat) < (f : Rat) := by exact_mod_cast hf
  have hSRpos : (0 : Rat) < (S : Rat) := by exact_mod_cast hS
  have hfR : (f : Rat) ≠ 0 := Rat.ne_of_gt hfRpos
  have hSR : (S : Rat) ≠ 0 := Rat.ne_of_gt hSRpos
  rw [hp, he, hQ]
  have hdiff : s * ((A : Rat) / (S : Rat)) - s * ((1 : Rat) / (f : Rat)) -
      (s * ((A : Rat) - (qn : Rat))) / (S : Rat) =
      s * (-((rem : Rat) / ((f : Rat) * (S : Rat)))) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
    have hprod : ((f : Rat) * (S : Rat))⁻¹ = (S : Rat)⁻¹ * (f : Rat)⁻¹ := Rat.inv_mul_rev _ _
    rw [hprod]
    grind
  rw [hdiff, rat_abs_mul]
  have h1abs : (1 : Rat).abs = 1 := Rat.abs_of_nonneg (by grind : (0 : Rat) ≤ 1)
  have hsabs : s.abs = 1 := by
    dsimp [s]
    by_cases h2 : i % 2 = 0
    · simp [h2, h1abs]
    · simp [h2, Rat.abs_neg, h1abs]
  rw [hsabs, Rat.one_mul]
  have hnn : 0 ≤ (rem : Rat) / ((f : Rat) * (S : Rat)) := by
    rw [Rat.div_def]
    have hprod : ((f : Rat) * (S : Rat))⁻¹ = (S : Rat)⁻¹ * (f : Rat)⁻¹ := Rat.inv_mul_rev _ _
    rw [hprod]
    have hrem0 : (0 : Rat) ≤ (rem : Rat) := by exact_mod_cast Nat.zero_le rem
    have hinv : (0 : Rat) ≤ (S : Rat)⁻¹ * (f : Rat)⁻¹ :=
      Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hSRpos))
        (Rat.le_of_lt (Rat.inv_pos.mpr hfRpos))
    exact Rat.mul_nonneg hrem0 hinv
  rw [Rat.abs_neg, Rat.abs_of_nonneg hnn]
  have hremle : (rem : Rat) ≤ (f : Rat) := by
    exact_mod_cast Rat.le_of_lt (by exact_mod_cast hremlt : (rem : Rat) < (f : Rat))
  rw [Rat.div_def, Rat.div_def]
  dsimp only [S]
  have hprod : ((f : Rat) * (((2^64 : Nat)) : Rat))⁻¹ = (((2^64 : Nat)) : Rat)⁻¹ * (f : Rat)⁻¹ := Rat.inv_mul_rev _ _
  rw [hprod]
  have hinvf : (0 : Rat) ≤ (f : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hfRpos)
  have hinvS : (0 : Rat) ≤ (S : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hSRpos)
  have hmul1 : (rem : Rat) * (f : Rat)⁻¹ ≤ (f : Rat) * (f : Rat)⁻¹ :=
    Rat.mul_le_mul_of_nonneg_right hremle hinvf
  have hcancel : (f : Rat) * (f : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hfR
  have hmul1' : (rem : Rat) * (f : Rat)⁻¹ ≤ 1 := by rwa [hcancel] at hmul1
  have hmul2 : ((rem : Rat) * (f : Rat)⁻¹) * (S : Rat)⁻¹ ≤
      1 * (S : Rat)⁻¹ := Rat.mul_le_mul_of_nonneg_right hmul1' hinvS
  calc (rem : Rat) * ((S : Rat)⁻¹ * (f : Rat)⁻¹)
      = ((rem : Rat) * (f : Rat)⁻¹) * (S : Rat)⁻¹ := by grind
    _ ≤ 1 * (S : Rat)⁻¹ := hmul2
    _ = 1 * (((2^64 : Nat)) : Rat)⁻¹ := by rfl

theorem polyEval_sub_abs_le (l1 l2 : List Rat) (eps z : Rat)
    (hlen : l1.length = l2.length) (heps : 0 ≤ eps) (hz : z.abs ≤ 1)
    (h : ∀ i (hi : i < l1.length), (l1.getD i 0 - l2.getD i 0).abs ≤ eps) :
    (polyEval l1 z - polyEval l2 z).abs ≤ (l1.length : Rat) * eps := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => simp [polyEval]; grind
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases l2 with
      | nil => simp at hlen
      | cons b bs =>
          have hlen' : as.length = bs.length := by simpa using hlen
          have hstep : (a - b).abs ≤ eps := by
            have := h 0 (by simp)
            simpa using this
          have htail : ∀ i (hi : i < as.length),
              (as.getD i 0 - bs.getD i 0).abs ≤ eps := by
            intro i hi
            have := h (i+1) (by simp [hi])
            simpa using this
          have hih : (polyEval as z - polyEval bs z).abs ≤ (as.length : Rat) * eps := by
            exact ih bs hlen' htail
          have hprod : (z * (polyEval as z - polyEval bs z)).abs ≤
              (as.length : Rat) * eps := by
            rw [rat_abs_mul]
            have h1 : z.abs * (polyEval as z - polyEval bs z).abs ≤
                1 * (polyEval as z - polyEval bs z).abs :=
              Rat.mul_le_mul_of_nonneg_right hz Rat.abs_nonneg
            have h2 : 1 * (polyEval as z - polyEval bs z).abs ≤
                1 * ((as.length : Rat) * eps) :=
              Rat.mul_le_mul_of_nonneg_left hih (by grind)
            have h3 : 1 * ((as.length : Rat) * eps) = (as.length : Rat) * eps := Rat.one_mul _
            rw [h3] at h2
            exact Rat.le_trans h1 h2
          have heval : polyEval (a :: as) z - polyEval (b :: bs) z =
              (a - b) + z * (polyEval as z - polyEval bs z) := by
            simp only [polyEval]; grind
          rw [heval]
          have htri := rat_abs_add_le (a - b) (z * (polyEval as z - polyEval bs z))
          have hsum : eps + (as.length : Rat) * eps = ((a :: as).length : Rat) * eps := by
            rw [show (a :: as).length = as.length + 1 by simp]
            have hcast : ((as.length + 1 : Nat) : Rat) = (as.length : Rat) + 1 := by
              rw [Rat.natCast_add]; rfl
            rw [hcast, Rat.add_mul, Rat.one_mul]
            grind
          have h1 := Rat.add_le_add_right (c := (z * (polyEval as z - polyEval bs z)).abs) |>.mpr hstep
          have h2 := Rat.add_le_add_left (c := eps) |>.mpr hprod
          have h3 := Rat.le_trans htri (Rat.le_trans h1 h2)
          rw [hsum] at h3
          exact h3

theorem mulLinearInt_length (R : List Int) (p : Int) :
    (mulLinearInt R p).length = R.length + 1 := by
  unfold mulLinearInt
  rw [List.length_zipWith]
  simp

theorem addToHeadInt_length (d : Int) (R : List Int) :
    (addToHeadInt d R).length = if R.length = 0 then 1 else R.length := by
  cases R with
  | nil => simp [addToHeadInt]
  | cons a as => simp [addToHeadInt]

theorem shiftScaleInt_length (p : Int) (Q : List Int) :
    (shiftScaleInt p Q).length = Q.length := by
  induction Q with
  | nil => simp [shiftScaleInt]
  | cons q rest ih =>
      simp only [shiftScaleInt]
      rw [addToHeadInt_length]
      by_cases h : (mulLinearInt (shiftScaleInt p rest) p).length = 0
      · -- length never 0
        exfalso
        rw [mulLinearInt_length] at h
        omega
      · simp only [h, ite_false]
        rw [mulLinearInt_length, ih]
        simp [List.length_cons]

theorem rat_pow_add (a : Rat) (m n : Nat) : a^(m+n) = a^m * a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ]
      grind

theorem poly_qList_Qrat_bound (z : Rat) (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) :
    (polyEval Qrat64 z).abs ≤ (1 : Rat)/(2^49 : Nat) := by
  -- 1. interval selection
  obtain ⟨i, hi, hzi⟩ := exists_interval z hz0 hzL
  let p : Int := (2 * i + 1 : Nat)
  let w : Rat := z - intervalMid i
  have hw : w.abs ≤ (1 : Rat)/40 := hzi
  have hS : shiftScaleInt p QInt64 = shiftScaleInt p QInt64 := rfl
  have hcheck : intervalCheckK i = true := by
    have hall := checkAllK_true
    unfold checkAllK at hall
    exact (List.all_eq_true.mp hall) i (List.mem_range.mpr hi)
  unfold intervalCheckK at hcheck
  have hboundNat : absBoundPoly (shiftScaleInt p QInt64) * 2^49 ≤
      DInt64 * 40^(2*48) := of_decide_eq_true hcheck
  have hlenQ : QInt64.length = 49 := by decide
  have hshift := polyEval_toR_shiftScaleInt QInt64 p w
  have hpw : ((p : Rat) + 40 * w) / 40 = z := by
    dsimp [p, w]
    change ((((2 * i + 1 : Nat) : Int) : Rat) + 40 *
      (z - ((2 * i + 1 : Nat) : Rat) / 40)) / 40 = z
    have hcast : (((2 * i + 1 : Nat) : Int) : Rat) =
        ((2 * i + 1 : Nat) : Rat) := by rfl
    rw [hcast]
    grind
  rw [hpw, hlenQ] at hshift
  have habsS := polyEval_toR_abs_le (shiftScaleInt p QInt64) w hw
  -- combine
  have hpowpos : (0 : Rat) < (40 : Rat)^48 := Rat.pow_pos (by grind : (0:Rat)<40)
  have hevalq : (polyEval (toR QInt64) z).abs =
      (polyEval (toR (shiftScaleInt p QInt64)) w).abs / (40 : Rat)^48 := by
    rw [hshift, rat_abs_mul]
    have h40 : ((40 : Rat)^48).abs = (40 : Rat)^48 := Rat.abs_of_nonneg (Rat.le_of_lt hpowpos)
    rw [h40]
    have hne40 : (40 : Rat)^48 ≠ 0 := Rat.ne_of_gt hpowpos
    rw [Rat.div_def]
    have hc := Rat.mul_inv_cancel ((40 : Rat)^48) hne40
    grind
  -- bounds
  have hplain : (polyEval Qrat64 z).abs =
      (polyEval (toR QInt64) z).abs / (2^64 : Nat) := by
    rw [qrat_eq_scaled, Rat.div_def]
    have hpos2 : (0 : Rat) < (2^64 : Nat) := by grind
    have hinv : (0 : Rat) ≤ (((2^64 : Nat) : Rat))⁻¹ :=
      Rat.le_of_lt (Rat.inv_pos.mpr hpos2)
    have habs : ((((2^64 : Nat) : Rat))⁻¹).abs = (((2^64 : Nat) : Rat))⁻¹ :=
      Rat.abs_of_nonneg hinv
    rw [rat_abs_mul, habs, Rat.div_def]
  have hQbound : (polyEval (toR QInt64) z).abs ≤
      ((absBoundPoly (shiftScaleInt p QInt64) : Nat) : Rat) / (40 : Rat)^(2*48) := by
    have hb := habsS
    have hlenS : (shiftScaleInt p QInt64).length = 49 := by
      rw [shiftScaleInt_length, hlenQ]
    rw [hlenS] at hb
    rw [hevalq]
    have hinvpos : (0 : Rat) ≤ (((40 : Rat)^48))⁻¹ :=
      Rat.le_of_lt (Rat.inv_pos.mpr hpowpos)
    have hm := Rat.mul_le_mul_of_nonneg_right hb hinvpos
    have hne40 : (40 : Rat)^48 ≠ 0 := Rat.ne_of_gt hpowpos
    have hprod : (((absBoundPoly (shiftScaleInt p QInt64) : Nat) : Rat) /
          (40 : Rat)^48) * ((40 : Rat)^48)⁻¹ =
        ((absBoundPoly (shiftScaleInt p QInt64) : Nat) : Rat) /
          (40 : Rat)^(2*48) := by
      rw [Rat.div_def]
      have hpow2 : (40 : Rat)^(2*48) = (40 : Rat)^48 * (40 : Rat)^48 := by
        rw [show 2*48 = 48 + 48 by decide, rat_pow_add]
      rw [hpow2, Rat.div_def]
      grind
    rw [Rat.div_def]
    exact Rat.le_trans hm (by rw [hprod]; exact Rat.le_refl)
  have hBR : ((absBoundPoly (shiftScaleInt p QInt64) : Nat) : Rat) * ((2^49 : Nat) : Rat) ≤
      ((2^64 : Nat) : Rat) * (40 : Rat)^(2*48) := by
    have hc := Rat.natCast_le_natCast.mpr hboundNat
    rw [Rat.natCast_mul, Rat.natCast_mul] at hc
    have hp40 : (((40 ^ (2*48) : Nat)) : Rat) = (40 : Rat)^(2*48) :=
      rat_natCast_pow 40 (2*48)
    have hD : ((DInt64 : Nat) : Rat) = ((2^64 : Nat) : Rat) := by
      dsimp [DInt64]
    rw [hp40, hD] at hc
    exact hc
  rw [hplain]
  rw [Rat.div_def]
  have hpos2 : (0 : Rat) < (2^64 : Nat) := by grind
  have hm2 := Rat.mul_le_mul_of_nonneg_right hQbound
    (Rat.le_of_lt (Rat.inv_pos.mpr hpos2))
  have hfinal : (((absBoundPoly (shiftScaleInt p QInt64) : Nat) : Rat) /
        (40 : Rat)^(2*48)) * (((2^64 : Nat) : Rat))⁻¹ ≤
      ((1 : Rat)/(2^49 : Nat)) := by
    rw [Rat.div_def]
    have h2ne : (((2^64 : Nat)) : Rat) ≠ 0 := by grind
    have hpowne : (40 : Rat)^(2*48) ≠ 0 := by
      exact Rat.ne_of_gt (Rat.pow_pos (by grind : (0:Rat) < 40))
    have hc2 : (((2^49 : Nat)) : Rat) ≠ 0 := by grind
    rw [Rat.div_def]
    grind
  exact Rat.le_trans hm2 hfinal


theorem qList48_length : qList48.length = 49 := by decide

theorem Qrat64_length : Qrat64.length = 49 := by decide

theorem getD_Qrat64 (i : Nat) :
    Qrat64.getD i 0 = (QInt64.getD i 0 : Rat) / (2^64 : Nat) := by
  unfold Qrat64
  have h : (List.map (fun (a : Int) => (a : Rat) / (2^64 : Nat)) QInt64).getD i 0 =
      (fun (a : Int) => (a : Rat) / (2^64 : Nat)) (QInt64.getD i 0) := by
    induction QInt64 generalizing i with
    | nil => simp; grind
    | cons a as ih =>
        cases i with
        | zero => simp
        | succ j =>
            simp only [List.getD]
            simp only [List.getElem?_cons_succ, List.map]
            -- use ih
            have := ih j
            simpa [List.getD] using this
  exact h

theorem poly_qList48_bound_kernel (z : Rat) (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) :
    (polyEval qList48 z).abs ≤ (1 : Rat)/(2^48 : Nat) := by
  have hQ := poly_qList_Qrat_bound z hz0 hzL
  have hlen : qList48.length = Qrat64.length := by
    rw [qList48_length, Qrat64_length]
  have heps : (0 : Rat) ≤ (1 : Rat)/(2^64 : Nat) := by grind
  have hz1 : z.abs ≤ 1 := by
    rw [Rat.abs_of_nonneg hz0]
    grind
  have hclose : ∀ i (hi : i < qList48.length),
      (qList48.getD i 0 - Qrat64.getD i 0).abs ≤ (1 : Rat)/(2^64 : Nat) := by
    intro i hi
    have hlt : i < 49 := by rwa [qList48_length] at hi
    rw [getD_Qrat64]
    exact coeff_close i hlt
  have hdiff := polyEval_sub_abs_le qList48 Qrat64 ((1 : Rat)/(2^64 : Nat)) z
    hlen heps hz1 hclose
  have htri := rat_abs_add_le (polyEval qList48 z - polyEval Qrat64 z)
    (polyEval Qrat64 z)
  have heq : polyEval qList48 z - polyEval Qrat64 z + polyEval Qrat64 z =
      polyEval qList48 z := by grind
  rw [heq] at htri
  rw [qList48_length] at hdiff
  have hbound : (1 : Rat)/(2^49 : Nat) + (49 : Rat) * ((1 : Rat)/(2^64 : Nat)) ≤
      (1 : Rat)/(2^48 : Nat) := by grind
  have hsum2 : (polyEval Qrat64 z).abs + (polyEval qList48 z - polyEval Qrat64 z).abs ≤
      (1 : Rat)/(2^49 : Nat) + (49 : Rat) * ((1 : Rat)/(2^64 : Nat)) := by
    have hinner : (polyEval qList48 z - polyEval Qrat64 z).abs ≤
        (49 : Rat) * ((1 : Rat)/(2^64 : Nat)) := hdiff
    have h1 := Rat.add_le_add_right (c := (polyEval qList48 z - polyEval Qrat64 z).abs) |>.mpr hQ
    have h2 := Rat.add_le_add_left (c := (1 : Rat)/(2^49 : Nat)) |>.mpr hinner
    exact Rat.le_trans h1 h2
  exact Rat.le_trans htri (Rat.le_trans (by
    have hcomm : (polyEval qList48 z - polyEval Qrat64 z).abs +
        (polyEval Qrat64 z).abs = (polyEval Qrat64 z).abs +
        (polyEval qList48 z - polyEval Qrat64 z).abs := Rat.add_comm _ _
    rw [hcomm]; exact hsum2) hbound)



theorem polyEval_replicate_zero (n : Nat) (z : Rat) :
    polyEval (List.replicate n (0 : Rat)) z = 0 := by
  induction n with
  | zero => simp [polyEval]
  | succ n ih =>
      simp [List.replicate_succ, polyEval, ih]
      grind

theorem polyEval_append_zeros (p : List Rat) (n : Nat) (z : Rat) :
    polyEval (p ++ List.replicate n (0 : Rat)) z = polyEval p z := by
  induction p with
  | nil => simp [polyEval, polyEval_replicate_zero]
  | cons a rest ih =>
      simp only [List.cons_append, polyEval]
      rw [ih]

theorem polyEval_zipWith_sub (l1 l2 : List Rat) (z : Rat)
    (hlen : l1.length = l2.length) :
    polyEval (List.zipWith (fun a b => a - b) l1 l2) z
      = polyEval l1 z - polyEval l2 z := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => simp [polyEval]; grind
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases l2 with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.zipWith, polyEval]
          have hlen' : as.length = bs.length := by simpa using hlen
          rw [ih bs hlen']
          grind

theorem qList48_eq_zip :
    qList48 = List.zipWith (fun a b => a - b)
      (pList13 ++ List.replicate 36 (0 : Rat)) eList48 := rfl

theorem polyEval_qList48_eq (z : Rat) :
    polyEval qList48 z = polyEval pList13 z - polyEval eList48 z := by
  rw [qList48_eq_zip, polyEval_zipWith_sub]
  · rw [polyEval_append_zeros]
  · decide


def lowerBoundAt (coeffs : List Rat) (i : Nat) : Rat :=
  let s := shiftPoly coeffs (intervalMid i)
  polyEval s 0 - ((1 : Rat)/40) * evalBound s.tail ((1 : Rat)/40)

def lowerCheck (coeffs : List Rat) (B : Rat) : Bool :=
  (List.range 14).all (fun i => decide (B ≤ lowerBoundAt coeffs i))

theorem lowerCheck_sound (coeffs : List Rat) (B : Rat)
    (hall : lowerCheck coeffs B = true)
    (z : Rat) (h0 : 0 ≤ z) (hL : z ≤ 7/10) :
    B ≤ polyEval coeffs z := by
  obtain ⟨i, hi, hzi⟩ := exists_interval z h0 hL
  unfold lowerCheck at hall
  have hmem : i ∈ List.range 14 := List.mem_range.mpr hi
  have hcheck : decide (B ≤ lowerBoundAt coeffs i) = true :=
    (List.all_eq_true.mp hall) i hmem
  have hlow : B ≤ lowerBoundAt coeffs i := of_decide_eq_true hcheck
  have hh : (0 : Rat) ≤ (1 : Rat)/40 := by grind
  have heval : polyEval coeffs z =
      polyEval (shiftPoly coeffs (intervalMid i)) (z - intervalMid i) := by
    rw [polyEval_shiftPoly]; congr 1; grind
  rw [heval]
  -- general lower bound
  have hpiece : polyEval (shiftPoly coeffs (intervalMid i)) (z - intervalMid i) =
      polyEval (shiftPoly coeffs (intervalMid i)) 0 +
        (z - intervalMid i) * polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i) := by
    cases (shiftPoly coeffs (intervalMid i)) with
    | nil => simp [polyEval]; grind
    | cons c rest => simp [polyEval]; grind
  rw [hpiece]
  have htailbound : ((z - intervalMid i) *
      polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i)).abs ≤
      ((1 : Rat)/40) * evalBound (shiftPoly coeffs (intervalMid i)).tail ((1 : Rat)/40) := by
    rw [rat_abs_mul]
    have h1 : (z - intervalMid i).abs ≤ (1 : Rat)/40 := by exact hzi
    have h2 : (polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i)).abs ≤
        evalBound (shiftPoly coeffs (intervalMid i)).tail ((1 : Rat)/40) :=
      polyEval_abs_le_bound _ _ _ hh hzi
    have hm1 : (z - intervalMid i).abs *
        (polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i)).abs ≤
        ((1 : Rat)/40) *
        (polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i)).abs :=
      Rat.mul_le_mul_of_nonneg_right h1 (Rat.abs_nonneg)
    have hm2 : ((1 : Rat)/40) *
        (polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i)).abs ≤
        ((1 : Rat)/40) *
        evalBound (shiftPoly coeffs (intervalMid i)).tail ((1 : Rat)/40) :=
      Rat.mul_le_mul_of_nonneg_left h2 hh
    exact Rat.le_trans hm1 hm2
  have hneg : -(((1 : Rat)/40) * evalBound (shiftPoly coeffs (intervalMid i)).tail ((1 : Rat)/40)) ≤
      (z - intervalMid i) * polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i) := by
    have hb1 : - ( ((z - intervalMid i) *
      polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i)).abs ) ≤
      (z - intervalMid i) * polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i) := by
      have h := @Rat.le_total ((z - intervalMid i) *
        polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i)) 0
      rcases h with hnegx | hposx
      · have habs : ((z - intervalMid i) *
          polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i)).abs =
          -((z - intervalMid i) * polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i)) :=
          Rat.abs_of_nonpos hnegx
        rw [habs]; grind
      · have habs : ((z - intervalMid i) *
          polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i)).abs =
          (z - intervalMid i) * polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i) :=
          Rat.abs_of_nonneg hposx
        rw [habs]; grind
    have hb2 := Rat.neg_le_neg htailbound
    exact Rat.le_trans hb2 hb1
  have hbound : lowerBoundAt coeffs i ≤
      polyEval (shiftPoly coeffs (intervalMid i)) 0 +
        (z - intervalMid i) * polyEval (shiftPoly coeffs (intervalMid i)).tail (z - intervalMid i) := by
    unfold lowerBoundAt
    have hb := Rat.add_le_add_left (c := polyEval (shiftPoly coeffs (intervalMid i)) 0) |>.mpr hneg
    grind
  exact Rat.le_trans hlow hbound

abbrev factNatT : Nat → Nat := factF

abbrev expCoeffT (k : Nat) : Rat := eCoeffF k

def ePrefix (N : Nat) : List Rat := (List.range (N+1)).map expCoeffT

def expPartial (N : Nat) (z : Rat) : Rat := polyEval (ePrefix N) z

def absTerm (z : Rat) (k : Nat) : Rat := z^k / (factNatT k : Nat)

theorem factNatT_pos (n : Nat) : 0 < factNatT n := by
  induction n with
  | zero => decide
  | succ n ih =>
      simp only [factNatT]
      exact Nat.mul_pos (Nat.succ_pos n) ih

theorem polyEval_append_single (p : List Rat) (c z : Rat) :
    polyEval (p ++ [c]) z = polyEval p z + z ^ p.length * c := by
  induction p with
  | nil => simp [polyEval]; grind
  | cons a rest ih =>
      simp only [List.cons_append, polyEval, List.length_cons]
      rw [ih]
      rw [Rat.pow_succ]
      grind

theorem ePrefix_succ (N : Nat) :
    ePrefix (N+1) = ePrefix N ++ [expCoeffT (N+1)] := by
  unfold ePrefix
  rw [List.range_succ, List.map_append]
  simp

theorem ePrefix_length (N : Nat) : (ePrefix N).length = N+1 := by
  unfold ePrefix
  simp

theorem expPartial_succ (N : Nat) (z : Rat) :
    expPartial (N+1) z = expPartial N z + z^(N+1) * expCoeffT (N+1) := by
  unfold expPartial
  rw [ePrefix_succ, polyEval_append_single, ePrefix_length]

theorem absTerm_nonneg {z : Rat} (hz : 0 ≤ z) (k : Nat) : 0 ≤ absTerm z k := by
  unfold absTerm
  have hnum : 0 ≤ z^k := Rat.pow_nonneg hz
  have hden : (0 : Rat) < (factNatT k : Nat) := by
    exact_mod_cast factNatT_pos k
  rw [Rat.div_def]
  exact Rat.mul_nonneg hnum (Rat.le_of_lt (Rat.inv_pos.mpr hden))

theorem rat_div_le_of_le {a d : Rat} (hd : 0 < d) (h : a ≤ d) : a/d ≤ 1 := by
  have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hd))
  rw [Rat.div_def]
  have he : d * d⁻¹ = 1 := Rat.mul_inv_cancel d (Rat.ne_of_gt hd)
  have hm' : a * d⁻¹ ≤ 1 := by simpa [he] using hm
  exact hm'

-- test monotonic
theorem absTerm_succ_le {z : Rat} (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) (k : Nat) :
    absTerm z (k+1) ≤ absTerm z k := by
  unfold absTerm
  have hfac : factNatT (k+1) = (k+1) * factNatT k := rfl
  have hden : (0 : Rat) < (factNatT k : Nat) := by exact_mod_cast factNatT_pos k
  have hkpos : (0 : Rat) < ((k+1 : Nat) : Rat) := by
    have : 0 < (k+1 : Nat) := Nat.succ_pos k
    exact_mod_cast this
  have hzle : z ≤ ((k+1 : Nat) : Rat) := by
    have : ((1 : Nat) : Rat) ≤ ((k+1 : Nat) : Rat) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    grind
  have hratio : z / ((k+1 : Nat) : Rat) ≤ 1 := rat_div_le_of_le hkpos hzle
  have hratio0 : 0 ≤ z / ((k+1 : Nat) : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg hz0 (Rat.le_of_lt (Rat.inv_pos.mpr hkpos))
  have heq : absTerm z (k+1) = absTerm z k * (z / ((k+1 : Nat) : Rat)) := by
    unfold absTerm
    have hfacR : ((factNatT (k+1) : Nat) : Rat) =
        ((k+1 : Nat) : Rat) * ((factNatT k : Nat) : Rat) := by
      rw [hfac, Rat.natCast_mul]
    rw [Rat.pow_succ, hfacR]
    grind
  calc absTerm z (k+1) = absTerm z k * (z / ((k+1 : Nat) : Rat)) := heq
    _ ≤ absTerm z k * 1 := Rat.mul_le_mul_of_nonneg_left hratio (absTerm_nonneg hz0 k)
    _ = absTerm z k := Rat.mul_one _


def altSum (T : Nat → Rat) (k : Nat) : Nat → Rat
  | 0 => T k
  | m+1 => altSum T k m + (if (m+1) % 2 = 0 then (1 : Rat) else -1) * T (k + (m+1))

theorem altSum_bounds (T : Nat → Rat)
    (hnonneg : ∀ i, 0 ≤ T i) (hmono : ∀ i, T (i+1) ≤ T i)
    (k : Nat) : ∀ m : Nat,
    (m % 2 = 0 → T (k+m) ≤ altSum T k m ∧ altSum T k m ≤ T k) ∧
    (m % 2 = 1 → 0 ≤ altSum T k m ∧ altSum T k m ≤ T k - T (k+m)) := by
  intro m
  induction m with
  | zero =>
      constructor
      · intro _
        simp [altSum]
      · intro h; omega
  | succ m ih =>
      by_cases hm : m % 2 = 0
      · have hm1 : (m+1) % 2 = 1 := by omega
        have hm1ne : ¬ ((m+1) % 2 = 0) := by omega
        have hprev := ih.1 hm
        have hstep : altSum T k (m+1) = altSum T k m - T (k + (m+1)) := by
          simp [altSum, hm1ne]
          grind
        constructor
        · intro h; omega
        · intro _
          constructor
          · rw [hstep]
            have hle := hmono (k+m)
            grind
          · rw [hstep]
            grind
      · have hm1 : m % 2 = 1 := by omega
        have hm1e : (m+1) % 2 = 0 := by omega
        have hprev := ih.2 hm1
        have hstep : altSum T k (m+1) = altSum T k m + T (k + (m+1)) := by
          simp [altSum, hm1e]
        have hm1ne : ¬ ((m+1) % 2 = 1) := by omega
        constructor
        · intro _
          constructor
          · rw [hstep]; grind
          · rw [hstep]
            have hle := hmono (k+m)
            have hnon := hnonneg (k + (m+1))
            grind
        · intro h; omega

theorem expPartial_term_sign (k : Nat) (z : Rat) :
    z^k * expCoeffT k =
      if k % 2 = 0 then absTerm z k else -absTerm z k := by
  simp only [eCoeffF, absTerm, factNatT]
  by_cases hk : k % 2 = 0
  · simp [hk]
    grind
  · have hk1 : k % 2 = 1 := by omega
    simp [hk]
    grind


theorem rat_pow_le_pow {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Rat.pow_succ, Rat.pow_succ]
      have hb0 : 0 ≤ b := Rat.le_trans ha hab
      have hbn : 0 ≤ b^n := Rat.pow_nonneg hb0
      have h1 : a^n * a ≤ b^n * a := Rat.mul_le_mul_of_nonneg_right ih ha
      have h2 : b^n * a ≤ b^n * b := Rat.mul_le_mul_of_nonneg_left hab hbn
      exact Rat.le_trans h1 h2

theorem expPartial_sub_general (k d : Nat) (z : Rat) :
    expPartial (k + 1 + d) z - expPartial k z =
      (if (k+1) % 2 = 0 then (1 : Rat) else -1) * altSum (absTerm z) (k+1) d := by
  induction d with
  | zero =>
      rw [show k + 1 + 0 = k + 1 by omega, expPartial_succ k z]
      simp only [altSum]
      have hterm := expPartial_term_sign (k+1) z
      by_cases hk : (k+1) % 2 = 0
      · simp only [hk, ite_true] at hterm ⊢
        rw [hterm]
        grind
      · simp only [hk, ite_false] at hterm ⊢
        rw [hterm]
        grind
  | succ d ih =>
      have hidx : k + 1 + (d+1) = (k + 1 + d) + 1 := by omega
      rw [hidx, expPartial_succ (k+1+d) z]
      have hterm := expPartial_term_sign (k+1+d+1) z
      have harg : k + 1 + (d+1) = k + 1 + d + 1 := by omega
      have hstep : altSum (absTerm z) (k+1) (d+1) =
          altSum (absTerm z) (k+1) d +
            (if (d+1) % 2 = 0 then (1 : Rat) else -1) * absTerm z (k+1+d+1) := by
        simp only [altSum]
        rw [harg]
      have hsplit : expPartial (k+1+d) z + z^(k+1+d+1) * expCoeffT (k+1+d+1) - expPartial k z =
          (expPartial (k+1+d) z - expPartial k z) +
            z^(k+1+d+1) * expCoeffT (k+1+d+1) := by grind
      rw [hsplit, ih, hstep]
      -- compare signs
      have hmodadd : (k+1+d+1)%2 = ((k+1)%2 + (d+1)%2) % 2 := by
        have := Nat.add_mod (k+1) (d+1) 2
        simpa [Nat.add_assoc] using this
      by_cases hk : (k+1) % 2 = 0 <;> by_cases hd : (d+1) % 2 = 0
      · have hkm : (k+1+d+1) % 2 = 0 := by simp [hmodadd, hk, hd]
        have htk : z^(k+1+d+1) * expCoeffT (k+1+d+1) = absTerm z (k+1+d+1) := by
          simp only [hkm, ite_true] at hterm; exact hterm
        simp only [hk, hd, ite_true]
        rw [htk]; grind
      · have hd1 : (d+1) % 2 = 1 := by omega
        have hkm : (k+1+d+1) % 2 = 1 := by simp [hmodadd, hk, hd1]
        have htk : z^(k+1+d+1) * expCoeffT (k+1+d+1) = -absTerm z (k+1+d+1) := by
          simp only [hkm, ite_false] at hterm; exact hterm
        simp only [hk, hd, ite_true, ite_false]
        rw [htk]; grind
      · have hk1 : (k+1) % 2 = 1 := by omega
        have hkm : (k+1+d+1) % 2 = 1 := by simp [hmodadd, hk1, hd]
        have htk : z^(k+1+d+1) * expCoeffT (k+1+d+1) = -absTerm z (k+1+d+1) := by
          simp only [hkm, ite_false] at hterm; exact hterm
        simp only [hk, hd, ite_true, ite_false]
        rw [htk]; grind
      · have hk1 : (k+1) % 2 = 1 := by omega
        have hd1 : (d+1) % 2 = 1 := by omega
        have hkm : (k+1+d+1) % 2 = 0 := by simp [hmodadd, hk1, hd1]
        have htk : z^(k+1+d+1) * expCoeffT (k+1+d+1) = absTerm z (k+1+d+1) := by
          simp only [hkm, ite_true] at hterm; exact hterm
        simp only [hk, hd, ite_false]
        rw [htk]; grind

theorem expPartial_sub_48 (d : Nat) (z : Rat) :
    expPartial (49 + d) z - expPartial 48 z =
      - altSum (absTerm z) 49 d := by
  have h := expPartial_sub_general 48 d z
  have h49 : (48+1) % 2 = 1 := by decide
  rw [show 48 + 1 + d = 49 + d by omega, h49] at h
  have hne : ¬ ((1 : Nat) = 0) := by decide
  simp only [hne, ite_false] at h
  have hmul : (-1 : Rat) * altSum (absTerm z) 49 d = - altSum (absTerm z) 49 d := by grind
  rwa [hmul] at h

theorem expPartial_tail_bound (M : Nat) (hM : 49 ≤ M) (z : Rat)
    (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) :
    (expPartial M z - expPartial 48 z).abs ≤ absTerm z 49 := by
  let d := M - 49
  have hMd : M = 49 + d := by omega
  rw [hMd, expPartial_sub_48 d z, Rat.abs_neg]
  have hb := altSum_bounds (absTerm z) (absTerm_nonneg hz0)
    (absTerm_succ_le hz0 hzL) 49 d
  by_cases hd : d % 2 = 0
  · have h := hb.1 hd
    have hT0 := absTerm_nonneg hz0 (49 + d)
    have hnn : 0 ≤ altSum (absTerm z) 49 d := by grind
    rw [Rat.abs_of_nonneg hnn]
    exact h.2
  · have hd1 : d % 2 = 1 := by omega
    have h := hb.2 hd1
    have hT0 := absTerm_nonneg hz0 (49 + d)
    have hnn : 0 ≤ altSum (absTerm z) 49 d := h.1
    rw [Rat.abs_of_nonneg hnn]
    grind

theorem expPartial_tail_bound_const (M : Nat) (hM : 49 ≤ M) (z : Rat)
    (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) :
    (expPartial M z - expPartial 48 z).abs ≤
      ((7 : Rat)/10)^49 / (factNatT 49 : Nat) := by
  have h := expPartial_tail_bound M hM z hz0 hzL
  have hzpow : z^49 ≤ ((7:Rat)/10)^49 := rat_pow_le_pow hz0 hzL 49
  have hden : (0 : Rat) < (factNatT 49 : Nat) := by exact_mod_cast factNatT_pos 49
  unfold absTerm at h
  calc (expPartial M z - expPartial 48 z).abs
      ≤ z^49 / (factNatT 49 : Nat) := h
    _ = z^49 * ((factNatT 49 : Nat) : Rat)⁻¹ := by rw [Rat.div_def]
    _ ≤ ((7 : Rat)/10)^49 * ((factNatT 49 : Nat) : Rat)⁻¹ :=
        Rat.mul_le_mul_of_nonneg_right hzpow (Rat.le_of_lt (Rat.inv_pos.mpr hden))
    _ = ((7 : Rat)/10)^49 / (factNatT 49 : Nat) :=
        (Rat.div_def _ ((factNatT 49 : Nat) : Rat)).symm


theorem ePrefix48_eq_eList48 : ePrefix 48 = eList48 := rfl

theorem expPartial48_eq_eList48 (z : Rat) :
    expPartial 48 z = polyEval eList48 z := by
  unfold expPartial
  rw [ePrefix48_eq_eList48]

theorem expPartial_one (z : Rat) : expPartial 1 z = 1 - z := by
  unfold expPartial ePrefix
  rw [show List.range 2 = [0, 1] by decide]
  simp [eCoeffF, factF, polyEval]
  grind

theorem expPartial48_ge (z : Rat) (hz0 : 0 ≤ z) (hzL : z ≤ (7:Rat)/10) :
    (3 : Rat)/10 ≤ expPartial 48 z := by
  have hdiff := expPartial_sub_general 1 46 z
  have hidx : 1 + 1 + 46 = 48 := by decide
  have hmod : (1 + 1) % 2 = 0 := by decide
  rw [hidx, hmod] at hdiff
  simp only [ite_true] at hdiff
  have h041 : (46 : Nat) % 2 = 0 := by decide
  have hb := altSum_bounds (absTerm z) (absTerm_nonneg hz0)
    (absTerm_succ_le hz0 hzL) 2 46
  have h16 := hb.1 h041
  have hT0 := absTerm_nonneg hz0 48
  have hS : 0 ≤ altSum (absTerm z) 2 46 := by grind
  have hE1 := expPartial_one z
  have hE48 : expPartial 48 z = (1 - z) + altSum (absTerm z) 2 46 := by
    rw [hE1] at hdiff
    grind
  rw [hE48]
  grind


theorem eList48_ge (z : Rat) (h0 : 0 ≤ z) (hL : z ≤ (7:Rat)/10) :
    (3 : Rat)/10 ≤ polyEval eList48 z := by
  have h := expPartial48_ge z h0 hL
  simpa [expPartial, ePrefix, eList48, eCoeffF] using h

def zOf (x : Nat) : Rat := (x : Rat) / (2^64 : Nat)

theorem hiMul64_le_of_bounds {y prev c x : Nat}
    (hy : y ≤ prev) (hg : 7 * prev ≤ 10 * c) (hx : 10 * x ≤ 7 * 2^64) :
    hiMul64 y x ≤ c := by
  unfold hiMul64
  have h1 : (10 * x) * y ≤ (7 * 2^64) * y := Nat.mul_le_mul_right y hx
  have h2 : (7 * 2^64) * y = 7 * (y * 2^64) := by grind
  have h3 : 7 * (y * 2^64) ≤ 7 * (prev * 2^64) :=
    Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right (2^64) hy)
  have h4 : 7 * (prev * 2^64) ≤ 10 * (c * 2^64) := by
    have hg' := Nat.mul_le_mul_right (2^64) hg
    have e1 : (7 * prev) * 2^64 = 7 * (prev * 2^64) := by grind
    have e2 : (10 * c) * 2^64 = 10 * (c * 2^64) := by grind
    rw [e1, e2] at hg'
    exact hg'
  have h5 : 10 * (y * x) ≤ 10 * (c * 2^64) := by
    have e : (10 * x) * y = 10 * (y * x) := by grind
    rw [e] at h1
    have h24 : 7 * (y * 2^64) ≤ 10 * (c * 2^64) := Nat.le_trans h3 h4
    have h12 : 10 * (y * x) ≤ 7 * (y * 2^64) := by
      rw [← h2]
      exact h1
    exact Nat.le_trans h12 h24
  have hyx : y * x ≤ 2^64 * c := by
    have h := Nat.le_of_mul_le_mul_left h5 (by decide : 0 < 10)
    rwa [Nat.mul_comm c (2^64)] at h
  exact Nat.div_le_of_le_mul hyx


theorem horner_step_le (y x : Nat) (z : Rat) (hz : z = (x : Rat) / (2^64 : Nat)) :
    (hiMul64 y x : Rat) ≤ (y : Rat) * z := by
  have hdm := Nat.div_add_mod (y * x) (2^64)
  have hpos : (0 : Nat) < 2^64 := by decide
  have hcast : ((y * x : Nat) : Rat) =
      (hiMul64 y x : Rat) * (2^64 : Nat) + (((y * x) % 2^64 : Nat) : Rat) := by
    have hc := congrArg (fun n : Nat => (n : Rat)) hdm
    have hcR : ((2^64 : Nat) : Rat) * (hiMul64 y x : Rat) +
        (((y * x) % 2^64 : Nat) : Rat) = ((y * x : Nat) : Rat) := by
      unfold hiMul64
      simpa [Rat.natCast_add, Rat.natCast_mul] using hc
    rw [← hcR]
    grind
  have hzfac : (y : Rat) * z = ((y * x : Nat) : Rat) / (2^64 : Nat) := by
    rw [hz]
    grind
  rw [hzfac, hcast]
  have h2 : (0 : Rat) < (2^64 : Nat) := by grind
  have hrem0 : (0 : Rat) ≤ (((y * x) % 2^64 : Nat) : Rat) := by grind
  have hdiv : ((hiMul64 y x : Rat) * (2^64 : Nat) + (((y * x) % 2^64 : Nat) : Rat)) /
      (2^64 : Nat) = (hiMul64 y x : Rat) + (((y * x) % 2^64 : Nat) : Rat) / (2^64 : Nat) := by grind
  rw [hdiv]
  have : (0 : Rat) ≤ (((y * x) % 2^64 : Nat) : Rat) / (2^64 : Nat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg hrem0 (Rat.inv_pos.mpr h2 |> Rat.le_of_lt)
  grind

theorem horner_step_lt (y x : Nat) (z : Rat) (hz : z = (x : Rat) / (2^64 : Nat)) :
    (y : Rat) * z - (hiMul64 y x : Rat) < 1 := by
  have hdm := Nat.div_add_mod (y * x) (2^64)
  have hcast : ((y * x : Nat) : Rat) =
      (hiMul64 y x : Rat) * (2^64 : Nat) + (((y * x) % 2^64 : Nat) : Rat) := by
    have hc := congrArg (fun n : Nat => (n : Rat)) hdm
    have hcR : ((2^64 : Nat) : Rat) * (hiMul64 y x : Rat) +
        (((y * x) % 2^64 : Nat) : Rat) = ((y * x : Nat) : Rat) := by
      unfold hiMul64
      simpa [Rat.natCast_add, Rat.natCast_mul] using hc
    rw [← hcR]
    grind
  have hzfac : (y : Rat) * z = ((y * x : Nat) : Rat) / (2^64 : Nat) := by
    rw [hz]; grind
  rw [hzfac, hcast]
  have h2 : (0 : Rat) < (2^64 : Nat) := by grind
  have hdiv : ((hiMul64 y x : Rat) * (2^64 : Nat) + (((y * x) % 2^64 : Nat) : Rat)) /
      (2^64 : Nat) = (hiMul64 y x : Rat) + (((y * x) % 2^64 : Nat) : Rat) / (2^64 : Nat) := by grind
  rw [hdiv]
  have hmodlt : (((y * x) % 2^64 : Nat) : Rat) < (2^64 : Nat) := by
    have := Nat.mod_lt (y * x) (by decide : 0 < 2^64)
    exact_mod_cast this
  have hfrac : (((y * x) % 2^64 : Nat) : Rat) / (2^64 : Nat) < 1 := by
    rw [Rat.div_lt_iff h2]
    simpa using hmodlt
  grind


theorem zOf_nonneg (x : Nat) : 0 ≤ zOf x := by
  unfold zOf
  have hx : (0 : Rat) ≤ (x : Nat) := Rat.natCast_nonneg
  have hd : (0 : Rat) < (2^64 : Nat) := by grind
  rw [Rat.div_def]
  exact Rat.mul_nonneg hx (Rat.inv_pos.mpr hd |> Rat.le_of_lt)

theorem nat_cast_sub_of_le {a b : Nat} (h : b ≤ a) :
    ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have heq : a = (a - b) + b := by omega
  have hc := congrArg (fun n : Nat => (n : Rat)) heq
  have hc' : (a : Rat) = ((a - b : Nat) : Rat) + (b : Rat) := by
    simpa [Rat.natCast_add] using hc
  grind

theorem horner_step_error {y prev c x : Nat} {Y z : Rat}
    (hy : y ≤ prev) (hg : 7 * prev ≤ 10 * c) (hx : 10 * x ≤ 7 * 2^64)
    (hz : z = zOf x) (hzL : z ≤ 7/10)
    (hDabs : ((y : Rat) - Y).abs ≤ (10 : Rat)/3) :
    ((c - hiMul64 y x : Nat) - ((c : Rat) - Y * z)).abs ≤ (10 : Rat)/3 := by
  let q := hiMul64 y x
  have hq : q ≤ c := hiMul64_le_of_bounds hy hg hx
  have hz0 : 0 ≤ z := by rw [hz]; exact zOf_nonneg x
  have hqle : (q : Rat) ≤ (y : Rat) * z := by
    apply horner_step_le y x z
    rw [hz]; rfl
  have hqlt : (y : Rat) * z - (q : Rat) < 1 := by
    apply horner_step_lt y x z
    rw [hz]; rfl
  have hy'cast : ((c - q : Nat) : Rat) = (c : Rat) - (q : Rat) := nat_cast_sub_of_le hq
  have hfrac0 : 0 ≤ (y : Rat) * z - (q : Rat) := by grind
  have hdiff : ((c - q : Nat) : Rat) - ((c : Rat) - Y * z) =
      ((y : Rat) * z - (q : Rat)) + -(((y : Rat) - Y) * z) := by
    rw [hy'cast]
    simp only [Rat.sub_eq_add_neg, Rat.add_mul]
    grind
  have hDz : (((y : Rat) - Y) * z).abs ≤ (7 : Rat)/3 := by
    rw [rat_abs_mul]
    have hzabs : z.abs = z := Rat.abs_of_nonneg hz0
    rw [hzabs]
    have hm1 : ((y : Rat) - Y).abs * z ≤ ((10 : Rat)/3) * z :=
      Rat.mul_le_mul_of_nonneg_right hDabs hz0
    have hm2 : ((10 : Rat)/3) * z ≤ ((10 : Rat)/3) * ((7 : Rat)/10) :=
      Rat.mul_le_mul_of_nonneg_left hzL (by grind)
    have he : ((10 : Rat)/3) * ((7 : Rat)/10) = (7 : Rat)/3 := by grind
    rw [he] at hm2
    exact Rat.le_trans hm1 hm2
  have htri : (((y : Rat) * z - (q : Rat)) + -(((y : Rat) - Y) * z)).abs ≤
      (1 : Rat) + (7 : Rat)/3 := by
    have ht := rat_abs_add_le ((y : Rat) * z - (q : Rat)) (-(((y : Rat) - Y) * z))
    have h1 : ((y : Rat) * z - (q : Rat)).abs = (y : Rat) * z - (q : Rat) :=
      Rat.abs_of_nonneg hfrac0
    have h2 : (-(((y : Rat) - Y) * z)).abs = (((y : Rat) - Y) * z).abs := Rat.abs_neg
    rw [h1, h2] at ht
    have hq1 : (y : Rat) * z - (q : Rat) ≤ 1 := by grind
    exact Rat.le_trans ht (by grind)
  rw [hdiff]
  have hsum : (1 : Rat) + (7 : Rat)/3 = (10 : Rat)/3 := by grind
  rw [hsum] at htri
  -- htri now states abs ≤ 10/3 but with expression matching?
  exact htri

def GuardsFrom : Nat → List Nat → Prop
  | _, [] => True
  | prev, c :: rest => 7 * prev ≤ 10 * c ∧ GuardsFrom c rest

theorem foldl_error_aux (cs : List Nat) (x : Nat) (z : Rat)
    (hx : 10 * x ≤ 7 * 2^64) (hz : z = zOf x) (hzL : z ≤ 7/10)
    (prev y : Nat) (Y : Rat)
    (hy : y ≤ prev) (hD : ((y : Rat) - Y).abs ≤ (10 : Rat)/3)
    (hg : GuardsFrom prev cs) :
    let y' := cs.foldl (fun y c => c - hiMul64 y x) y
    let Y' := cs.foldl (fun (Y : Rat) (c : Nat) => (c : Rat) - Y * z) Y
    ((y' : Rat) - Y').abs ≤ (10 : Rat)/3 := by
  induction cs generalizing prev y Y with
  | nil => simpa [GuardsFrom] using hD
  | cons c rest ih =>
      rcases hg with ⟨hg1, hgres⟩
      have hstep := horner_step_error (y := y) (prev := prev) (c := c) (x := x)
        (Y := Y) (z := z) hy hg1 hx hz hzL hD
      have hy' : c - hiMul64 y x ≤ c := Nat.sub_le _ _
      have hrec := ih c (c - hiMul64 y x) ((c : Rat) - Y * z) hy' hstep hgres
      simpa [List.foldl] using hrec


theorem zOf_le_of_hx (x : Nat) (hx : 10 * x ≤ 7 * 2^64) :
    zOf x ≤ (7 : Rat)/10 := by
  unfold zOf
  have hxR : (10 : Rat) * (x : Rat) ≤ 7 * (2^64 : Nat) := by exact_mod_cast hx
  have hxb : (x : Rat) ≤ ((7 : Rat)/10) * (2^64 : Nat) := by
    apply Rat.le_of_mul_le_mul_left (c := 10)
    · have hright : (10 : Rat) * (((7 : Rat)/10) * (2^64 : Nat)) = 7 * (2^64 : Nat) := by grind
      rw [hright]; exact hxR
    · grind
  have h2pos : (0 : Rat) < (2^64 : Nat) := by grind
  rw [Rat.div_def]
  have hinv : (0 : Rat) ≤ ((2^64 : Nat) : Rat)⁻¹ :=
    Rat.le_of_lt (Rat.inv_pos.mpr h2pos)
  have hm := Rat.mul_le_mul_of_nonneg_right hxb hinv
  have he : (((7 : Rat)/10) * (2^64 : Nat)) * ((2^64 : Nat) : Rat)⁻¹ = (7 : Rat)/10 := by
    have hne : (((2^64 : Nat)) : Rat) ≠ 0 := by grind
    rw [Rat.mul_assoc, Rat.mul_inv_cancel (((2^64 : Nat)) : Rat) hne, Rat.mul_one]
  rw [he] at hm
  exact hm

def guardsFromB : Nat → List Nat → Bool
  | _, [] => true
  | prev, c :: rest => decide (7 * prev ≤ 10 * c) && guardsFromB c rest

theorem guardsFromB_sound (prev : Nat) (cs : List Nat)
    (h : guardsFromB prev cs = true) : GuardsFrom prev cs := by
  induction cs generalizing prev with
  | nil => trivial
  | cons c rest ih =>
      unfold guardsFromB at h
      rw [Bool.and_eq_true] at h
      exact ⟨of_decide_eq_true h.1, ih c h.2⟩

theorem guards_tail : GuardsFrom 0x00000004741183A3 tailCoeffs :=
  guardsFromB_sound _ _ (by decide)

theorem approxExpP63_horner_error (x : Nat) (hx : 10 * x ≤ 7 * 2^64) :
    let yi := fipsExpmCoeffs.tail.foldl (fun y c => c - hiMul64 y x) 0x00000004741183A3
    let Y := ratHornerFrom fipsExpmCoeffs.tail 0x00000004741183A3 (zOf x)
    ((yi : Rat) - Y).abs ≤ (10 : Rat)/3 := by
  have htail : fipsExpmCoeffs.tail = tailCoeffs := by decide
  have hzL := zOf_le_of_hx x hx
  have hD0 : (((0x00000004741183A3 : Nat) : Rat) - ((0x00000004741183A3 : Nat) : Rat)).abs ≤ (10 : Rat)/3 := by
    have hz : ((0x00000004741183A3 : Nat) : Rat) - ((0x00000004741183A3 : Nat) : Rat) = 0 := by grind
    rw [hz, Rat.abs_zero]
    grind
  have hres := foldl_error_aux tailCoeffs x (zOf x) hx rfl hzL
    0x00000004741183A3 0x00000004741183A3 (0x00000004741183A3 : Rat)
    (Nat.le_refl _) hD0 (by simpa using guards_tail)
  rw [← htail] at hres
  dsimp only [ratHornerFrom]
  exact hres

theorem approxExpP63_eq_horner (x ccs : Nat) :
    approxExpP63 x ccs =
      hiMul64 (fipsExpmCoeffs.tail.foldl (fun y c => c - hiMul64 y x)
        0x00000004741183A3) ccs := by
  unfold approxExpP63
  simp [fipsExpmCoeffs]

theorem pPoly_eq_e_add_q (z : Rat) :
    polyEval pList13 z = polyEval eList48 z + polyEval qList48 z := by
  rw [polyEval_qList48_eq]
  grind

theorem approxExpP63_relative_error_E
    (x ccs : Nat)
    (hx : 10 * x ≤ 7 * 2^64)
    (hcc_lo : 2^62 ≤ ccs) (hcc_hi : ccs < 2^64) :
    let z := zOf x
    let E := polyEval eList48 z
    let T := ((ccs : Rat)/2) * E
    0 < T ∧
    (((approxExpP63 x ccs : Nat) : Rat) - T).abs ≤ T * ((1 : Rat)/2^44) := by
  intro z E T
  have hz0 : 0 ≤ z := zOf_nonneg x
  have hzL : z ≤ (7 : Rat)/10 := zOf_le_of_hx x hx
  have hEge : (3 : Rat)/10 ≤ E := eList48_ge z hz0 hzL
  have hccpos : (0 : Rat) < (ccs : Rat) := by
    have : (0 : Nat) < ccs := by omega
    exact_mod_cast this
  have hTpos : 0 < T := by
    dsimp [T]
    have hhalf : 0 < (ccs : Rat)/2 := by grind
    exact Rat.mul_pos hhalf (by grind)
  refine ⟨hTpos, ?_⟩
  let yf := fipsExpmCoeffs.tail.foldl (fun y c => c - hiMul64 y x) 0x00000004741183A3
  let Yf := ratHornerFrom fipsExpmCoeffs.tail 0x00000004741183A3 z
  have hYerr : ((yf : Rat) - Yf).abs ≤ (10 : Rat)/3 := by
    dsimp [yf, Yf]
    exact approxExpP63_horner_error x hx
  have hYpoly : Yf = (2^63 : Rat) * polyEval pList13 z := by
    dsimp [Yf]
    exact ratHornerFrom_eq_poly z
  let A : Rat := (approxExpP63 x ccs : Nat)
  let Aid : Rat := ((yf : Rat) * (ccs : Rat)) / (2^64 : Nat)
  have hAeq : A = ((hiMul64 yf ccs : Nat) : Rat) := by
    dsimp [A, yf]
    rw [approxExpP63_eq_horner]
  have hfloor_le : A ≤ Aid := by
    dsimp [Aid]
    rw [hAeq]
    have h := horner_step_le yf ccs ((ccs : Rat)/(2^64 : Nat)) rfl
    have e : (yf : Rat) * ((ccs : Rat)/(2^64 : Nat)) =
        ((yf : Rat) * (ccs : Rat)) / (2^64 : Nat) := by grind
    rwa [e] at h
  have hfloor_lt : Aid - A < 1 := by
    dsimp [Aid]
    rw [hAeq]
    have h := horner_step_lt yf ccs ((ccs : Rat)/(2^64 : Nat)) rfl
    have e : (yf : Rat) * ((ccs : Rat)/(2^64 : Nat)) =
        ((yf : Rat) * (ccs : Rat)) / (2^64 : Nat) := by grind
    rwa [e] at h
  have hAid_A_abs : (A - Aid).abs ≤ 1 := by
    have hneg : A - Aid ≤ 0 := by grind
    rw [Rat.abs_of_nonpos hneg]
    grind
  let TP : Rat := ((ccs : Rat)/2) * polyEval pList13 z
  have hTP_sub : Aid - TP = ((ccs : Rat)/(2^64 : Nat)) * ((yf : Rat) - Yf) := by
    dsimp [Aid, TP]
    rw [hYpoly]
    grind
  have hccfrac_le : ((ccs : Rat)/(2^64 : Nat)).abs ≤ 1 := by
    have hdpos : (0 : Rat) < (2^64 : Nat) := by grind
    have hinvpos : (0 : Rat) < (((2^64 : Nat)) : Rat)⁻¹ := Rat.inv_pos.mpr hdpos
    have hnn : 0 ≤ (ccs : Rat)/(2^64 : Nat) := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.le_of_lt hccpos) (Rat.le_of_lt hinvpos)
    rw [Rat.abs_of_nonneg hnn, Rat.div_def]
    have hccle : (ccs : Rat) < (2^64 : Nat) := by exact_mod_cast hcc_hi
    have hm := Rat.mul_lt_mul_of_pos_right hccle hinvpos
    have he : (((2^64 : Nat)) : Rat) * (((2^64 : Nat)) : Rat)⁻¹ = 1 :=
      Rat.mul_inv_cancel _ (by grind : (((2^64 : Nat)) : Rat) ≠ 0)
    have he' : (((2^64 : Nat)) : Rat)⁻¹ * ((2^64 : Nat) : Rat) = 1 := by
      rw [Rat.mul_comm]; exact he
    have hlt : (ccs : Rat) * (((2^64 : Nat)) : Rat)⁻¹ < 1 := by
      calc (ccs : Rat) * (((2^64 : Nat)) : Rat)⁻¹
          < (((2^64 : Nat)) : Rat) * (((2^64 : Nat)) : Rat)⁻¹ := hm
        _ = 1 := he
    exact Rat.le_of_lt hlt
  have hAid_TP : (Aid - TP).abs ≤ (10 : Rat)/3 := by
    rw [hTP_sub, rat_abs_mul]
    have ha : ((ccs : Rat)/(2^64 : Nat)).abs * ((yf : Rat) - Yf).abs ≤
        1 * ((yf : Rat) - Yf).abs :=
      Rat.mul_le_mul_of_nonneg_right hccfrac_le (Rat.abs_nonneg)
    have hb : 1 * ((yf : Rat) - Yf).abs ≤ 1 * ((10 : Rat)/3) :=
      Rat.mul_le_mul_of_nonneg_left hYerr (by grind)
    have h1 := Rat.le_trans ha hb
    simpa using h1
  let Q := polyEval qList48 z
  have hQ : Q.abs ≤ (1 : Rat)/(2^48 : Nat) := poly_qList48_bound_kernel z hz0 hzL
  have hP_eq : polyEval pList13 z = E + Q := by
    dsimp [Q, E]
    rw [pPoly_eq_e_add_q]
  have hTP_T : (TP - T).abs = ((ccs : Rat)/2) * Q.abs := by
    dsimp [TP, T]
    rw [hP_eq]
    have hcc2 : 0 ≤ (ccs : Rat)/2 := by grind
    have hfactor : ((ccs : Rat)/2) * (E + Q) - ((ccs : Rat)/2) * E = ((ccs : Rat)/2) * Q := by grind
    rw [hfactor, rat_abs_mul, Rat.abs_of_nonneg hcc2]
  have hhalf1 : ((ccs : Rat)/2) ≤ (2 : Rat)^63 := by
    have hccle : (ccs : Rat) < (2^64 : Nat) := by exact_mod_cast hcc_hi
    have he : (((2^64 : Nat) : Rat)/2) = (2 : Rat)^63 := by grind
    have : (ccs : Rat)/2 < (2 : Rat)^63 := by
      calc (ccs : Rat)/2 < (((2^64 : Nat) : Rat))/2 := by grind
        _ = (2 : Rat)^63 := he
    exact Rat.le_of_lt this
  have hcc62 : (2^61 : Rat) ≤ (ccs : Rat)/2 := by
    have hR : ((2^62 : Nat) : Rat) ≤ (ccs : Rat) := by exact_mod_cast hcc_lo
    have hhalf : (((2^62 : Nat) : Rat)/2) = (2^61 : Rat) := by grind
    have h := Rat.mul_le_mul_of_nonneg_right hR (by grind : (0 : Rat) ≤ (1 : Rat)/2)
    calc (2^61 : Rat) = ((2^62 : Nat) : Rat) * ((1 : Rat)/2) := by grind
      _ ≤ (ccs : Rat) * ((1 : Rat)/2) := h
      _ = (ccs : Rat)/2 := by grind
  have hTlower : ((2^61 : Rat)) * ((3 : Rat)/10) ≤ T := by
    have hTlo : ((ccs : Rat)/2) * ((3 : Rat)/10) ≤ T := by
      dsimp [T]
      exact Rat.mul_le_mul_of_nonneg_left hEge (by grind)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hcc62 (by grind)) hTlo
  have hTbig : (2^59 : Rat) ≤ T := by
    have h2 : (2^59 : Rat) ≤ (2^61 : Rat)*((3 : Rat)/10) := by grind
    exact Rat.le_trans h2 hTlower
  have hTP_T_rel : (TP - T).abs ≤ T * ((1 : Rat)/2^45) := by
    rw [hTP_T]
    have hscalenonneg : (0 : Rat) ≤ (ccs : Rat)/2 := by grind
    have hQm := Rat.mul_le_mul_of_nonneg_left hQ hscalenonneg
    have hTlo : ((ccs : Rat)/2) * ((3 : Rat)/10) ≤ T := by
      dsimp [T]
      exact Rat.mul_le_mul_of_nonneg_left hEge hscalenonneg
    have hcoeff : (1 : Rat)/(2^48 : Nat) ≤ ((3 : Rat)/10) * ((1 : Rat)/2^45) := by grind
    have hscaleQ : ((ccs : Rat)/2) * ((1 : Rat)/(2^48 : Nat)) ≤
        (((ccs : Rat)/2) * ((3 : Rat)/10)) * ((1 : Rat)/2^45) := by
      calc ((ccs : Rat)/2) * ((1 : Rat)/(2^48 : Nat))
          ≤ ((ccs : Rat)/2) * (((3 : Rat)/10) * ((1 : Rat)/2^45)) :=
              Rat.mul_le_mul_of_nonneg_left hcoeff hscalenonneg
        _ = (((ccs : Rat)/2) * ((3 : Rat)/10)) * ((1 : Rat)/2^45) := by grind
    have hstep : (((ccs : Rat)/2) * ((3 : Rat)/10)) * ((1 : Rat)/2^45) ≤
        T * ((1 : Rat)/2^45) :=
      Rat.mul_le_mul_of_nonneg_right hTlo (by grind : (0 : Rat) ≤ (1 : Rat)/2^45)
    exact Rat.le_trans hQm (Rat.le_trans hscaleQ hstep)
  have htri1 : (A - T).abs ≤ (A - Aid).abs + (Aid - T).abs := by
    have h := rat_abs_add_le (A - Aid) (Aid - T)
    have e : (A - Aid) + (Aid - T) = A - T := by grind
    rwa [e] at h
  have hAid_T : (Aid - T).abs ≤ (Aid - TP).abs + (TP - T).abs := by
    have h := rat_abs_add_le (Aid - TP) (TP - T)
    have e : (Aid - TP) + (TP - T) = Aid - T := by grind
    rwa [e] at h
  have hAid_T2 : (Aid - T).abs ≤ (10 : Rat)/3 + T * ((1 : Rat)/2^45) := by
    refine Rat.le_trans hAid_T ?_
    have h := Rat.add_le_add_left (c := (Aid - TP).abs) |>.mpr hTP_T_rel
    refine Rat.le_trans h ?_
    have h2 := Rat.add_le_add_left (c := T * ((1 : Rat)/2^45)) |>.mpr hAid_TP
    simpa [Rat.add_comm] using h2
  have hsum : (A - T).abs ≤ 1 + (10 : Rat)/3 + T * ((1 : Rat)/2^45) := by
    have h := Rat.le_trans htri1 (Rat.add_le_add_left.mpr hAid_T2)
    have h2 := Rat.add_le_add_right (c := ((10 : Rat)/3 + T * ((1 : Rat)/2^45))) |>.mpr hAid_A_abs
    have h3 := Rat.le_trans h h2
    grind
  have hsmall : 1 + (10 : Rat)/3 + T * ((1 : Rat)/2^45) ≤ T * ((1 : Rat)/2^44) := by
    have hconst : (1 : Rat) + (10 : Rat)/3 ≤ T * ((1 : Rat)/2^45) := by
      have hc : (1 : Rat) + (10 : Rat)/3 ≤ (2^59 : Rat) * ((1 : Rat)/2^45) := by grind
      have hm := Rat.mul_le_mul_of_nonneg_right hTbig (by grind : (0 : Rat) ≤ (1 : Rat)/2^45)
      exact Rat.le_trans hc hm
    have hpow : ((1 : Rat)/2^44) = 2 * ((1 : Rat)/2^45) := by grind
    rw [hpow]
    have h2 : T * (2 * ((1 : Rat)/2^45)) =
        T * ((1 : Rat)/2^45) + T * ((1 : Rat)/2^45) := by grind
    rw [h2]
    grind
  exact Rat.le_trans hsum hsmall

end FixedPoint
