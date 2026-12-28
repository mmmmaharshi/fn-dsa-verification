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

def pList13 : List Rat :=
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
  have htail : fipsExpmCoeffs.tail = tailCoeffs := by decide
  unfold ratHornerFrom
  rw [htail]
  simp only [tailCoeffs, List.foldl, pList13, polyEval]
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
    native_decide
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



def qList48 : List Rat :=
[
  ((0 : Rat) / (1 : Nat)),
  ((23 : Rat) / (4503599627370496 : Nat)),
  ((173 : Rat) / (9007199254740992 : Nat)),
  ((-34301 : Rat) / (108086391056891904 : Nat)),
  ((-60115 : Rat) / (108086391056891904 : Nat)),
  ((47839021 : Rat) / (8646911284551352320 : Nat)),
  ((1073800721 : Rat) / (207525870829232455680 : Nat)),
  ((-118726502737 : Rat) / (2905362191609254379520 : Nat)),
  ((-14866739749 : Rat) / (726340547902313594880 : Nat)),
  ((3806459159521 : Rat) / (26148259724483289415680 : Nat)),
  ((2233317673691 : Rat) / (65370649311208223539200 : Nat)),
  ((-177898242537791 : Rat) / (719077142423290458931200 : Nat)),
  ((-59985413034467 : Rat) / (4314462854539742753587200 : Nat)),
  ((1 : Rat) / (6227020800 : Nat)),
  ((-1 : Rat) / (87178291200 : Nat)),
  ((1 : Rat) / (1307674368000 : Nat)),
  ((-1 : Rat) / (20922789888000 : Nat)),
  ((1 : Rat) / (355687428096000 : Nat)),
  ((-1 : Rat) / (6402373705728000 : Nat)),
  ((1 : Rat) / (121645100408832000 : Nat)),
  ((-1 : Rat) / (2432902008176640000 : Nat)),
  ((1 : Rat) / (51090942171709440000 : Nat)),
  ((-1 : Rat) / (1124000727777607680000 : Nat)),
  ((1 : Rat) / (25852016738884976640000 : Nat)),
  ((-1 : Rat) / (620448401733239439360000 : Nat)),
  ((1 : Rat) / (15511210043330985984000000 : Nat)),
  ((-1 : Rat) / (403291461126605635584000000 : Nat)),
  ((1 : Rat) / (10888869450418352160768000000 : Nat)),
  ((-1 : Rat) / (304888344611713860501504000000 : Nat)),
  ((1 : Rat) / (8841761993739701954543616000000 : Nat)),
  ((-1 : Rat) / (265252859812191058636308480000000 : Nat)),
  ((1 : Rat) / (8222838654177922817725562880000000 : Nat)),
  ((-1 : Rat) / (263130836933693530167218012160000000 : Nat)),
  ((1 : Rat) / (8683317618811886495518194401280000000 : Nat)),
  ((-1 : Rat) / (295232799039604140847618609643520000000 : Nat)),
  ((1 : Rat) / (10333147966386144929666651337523200000000 : Nat)),
  ((-1 : Rat) / (371993326789901217467999448150835200000000 : Nat)),
  ((1 : Rat) / (13763753091226345046315979581580902400000000 : Nat)),
  ((-1 : Rat) / (523022617466601111760007224100074291200000000 : Nat)),
  ((1 : Rat) / (20397882081197443358640281739902897356800000000 : Nat)),
  ((-1 : Rat) / (815915283247897734345611269596115894272000000000 : Nat)),
  ((1 : Rat) / (33452526613163807108170062053440751665152000000000 : Nat)),
  ((-1 : Rat) / (1405006117752879898543142606244511569936384000000000 : Nat)),
  ((1 : Rat) / (60415263063373835637355132068513997507264512000000000 : Nat)),
  ((-1 : Rat) / (2658271574788448768043625811014615890319638528000000000 : Nat)),
  ((1 : Rat) / (119622220865480194561963161495657715064383733760000000000 : Nat)),
  ((-1 : Rat) / (5502622159812088949850305428800254892961651752960000000000 : Nat)),
  ((1 : Rat) / (258623241511168180642964355153611979969197632389120000000000 : Nat)),
  ((-1 : Rat) / (12413915592536072670862289047373375038521486354677760000000000 : Nat)),
]


def intervalMid (i : Nat) : Rat := ((2*i+1 : Nat) : Rat) / 40



def QInt64 : List Int := [0, 94208, 354304, -5854037, -10259627, 102056578, 95448953, -753819065, -377567994, 2685332740, 630213100, -4563687479, -256471222, 2962370717, -211597908, 14106527, -881658, 51862, -2881, 152, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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

def closeCheckK : Bool :=
  (List.range 49).all (fun k =>
    decide ((qList48.getD k 0 - ((QInt64.getD k 0 : Rat) / (2^64 : Nat))).abs ≤
      (1 : Rat)/(2^64 : Nat)))

theorem closeCheckK_true : closeCheckK = true := by native_decide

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
    have hmem : i ∈ List.range 49 := List.mem_range.mpr hlt
    have hdec := (List.all_eq_true.mp closeCheckK_true) i hmem
    have hb := of_decide_eq_true hdec
    rw [getD_Qrat64]
    exact hb
  have hdiff := polyEval_sub_abs_le qList48 Qrat64 ((1 : Rat)/(2^64 : Nat)) z
    hlen heps hz1 hclose
  have htri := rat_abs_add_le (polyEval qList48 z - polyEval Qrat64 z)
    (polyEval Qrat64 z)
  have heq : polyEval qList48 z - polyEval Qrat64 z + polyEval Qrat64 z =
      polyEval qList48 z := by grind
  rw [heq] at htri
  rw [qList48_length] at hdiff
  have hbound : (1 : Rat)/(2^49 : Nat) + (49 : Rat) * ((1 : Rat)/(2^64 : Nat)) ≤
      (1 : Rat)/(2^48 : Nat) := by native_decide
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



def eList48 : List Rat :=
[
  ((1 : Rat) / (1 : Nat)),
  (-(1 : Rat) / (1 : Nat)),
  ((1 : Rat) / (2 : Nat)),
  (-(1 : Rat) / (6 : Nat)),
  ((1 : Rat) / (24 : Nat)),
  (-(1 : Rat) / (120 : Nat)),
  ((1 : Rat) / (720 : Nat)),
  (-(1 : Rat) / (5040 : Nat)),
  ((1 : Rat) / (40320 : Nat)),
  (-(1 : Rat) / (362880 : Nat)),
  ((1 : Rat) / (3628800 : Nat)),
  (-(1 : Rat) / (39916800 : Nat)),
  ((1 : Rat) / (479001600 : Nat)),
  (-(1 : Rat) / (6227020800 : Nat)),
  ((1 : Rat) / (87178291200 : Nat)),
  (-(1 : Rat) / (1307674368000 : Nat)),
  ((1 : Rat) / (20922789888000 : Nat)),
  (-(1 : Rat) / (355687428096000 : Nat)),
  ((1 : Rat) / (6402373705728000 : Nat)),
  (-(1 : Rat) / (121645100408832000 : Nat)),
  ((1 : Rat) / (2432902008176640000 : Nat)),
  (-(1 : Rat) / (51090942171709440000 : Nat)),
  ((1 : Rat) / (1124000727777607680000 : Nat)),
  (-(1 : Rat) / (25852016738884976640000 : Nat)),
  ((1 : Rat) / (620448401733239439360000 : Nat)),
  (-(1 : Rat) / (15511210043330985984000000 : Nat)),
  ((1 : Rat) / (403291461126605635584000000 : Nat)),
  (-(1 : Rat) / (10888869450418352160768000000 : Nat)),
  ((1 : Rat) / (304888344611713860501504000000 : Nat)),
  (-(1 : Rat) / (8841761993739701954543616000000 : Nat)),
  ((1 : Rat) / (265252859812191058636308480000000 : Nat)),
  (-(1 : Rat) / (8222838654177922817725562880000000 : Nat)),
  ((1 : Rat) / (263130836933693530167218012160000000 : Nat)),
  (-(1 : Rat) / (8683317618811886495518194401280000000 : Nat)),
  ((1 : Rat) / (295232799039604140847618609643520000000 : Nat)),
  (-(1 : Rat) / (10333147966386144929666651337523200000000 : Nat)),
  ((1 : Rat) / (371993326789901217467999448150835200000000 : Nat)),
  (-(1 : Rat) / (13763753091226345046315979581580902400000000 : Nat)),
  ((1 : Rat) / (523022617466601111760007224100074291200000000 : Nat)),
  (-(1 : Rat) / (20397882081197443358640281739902897356800000000 : Nat)),
  ((1 : Rat) / (815915283247897734345611269596115894272000000000 : Nat)),
  (-(1 : Rat) / (33452526613163807108170062053440751665152000000000 : Nat)),
  ((1 : Rat) / (1405006117752879898543142606244511569936384000000000 : Nat)),
  (-(1 : Rat) / (60415263063373835637355132068513997507264512000000000 : Nat)),
  ((1 : Rat) / (2658271574788448768043625811014615890319638528000000000 : Nat)),
  (-(1 : Rat) / (119622220865480194561963161495657715064383733760000000000 : Nat)),
  ((1 : Rat) / (5502622159812088949850305428800254892961651752960000000000 : Nat)),
  (-(1 : Rat) / (258623241511168180642964355153611979969197632389120000000000 : Nat)),
  ((1 : Rat) / (12413915592536072670862289047373375038521486354677760000000000 : Nat)),
]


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
      (pList13 ++ List.replicate 36 (0 : Rat)) eList48 := by native_decide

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

theorem eList48_lower : lowerCheck eList48 ((3 : Rat)/10) = true := by native_decide

theorem eList48_ge (z : Rat) (h0 : 0 ≤ z) (hL : z ≤ 7/10) :
    (3 : Rat)/10 ≤ polyEval eList48 z :=
  lowerCheck_sound eList48 ((3 : Rat)/10) eList48_lower z h0 hL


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
    (((approxExpP63 x ccs : Nat) : Rat) - T).abs ≤ T * ((1 : Rat)/2^43) := by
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
    have he : (((2^64 : Nat) : Rat)/2) = (2 : Rat)^63 := by native_decide
    have : (ccs : Rat)/2 < (2 : Rat)^63 := by
      calc (ccs : Rat)/2 < (((2^64 : Nat) : Rat))/2 := by grind
        _ = (2 : Rat)^63 := he
    exact Rat.le_of_lt this
  have hcc62 : (2^61 : Rat) ≤ (ccs : Rat)/2 := by
    have hR : ((2^62 : Nat) : Rat) ≤ (ccs : Rat) := by exact_mod_cast hcc_lo
    have hhalf : (((2^62 : Nat) : Rat)/2) = (2^61 : Rat) := by native_decide
    have h := Rat.mul_le_mul_of_nonneg_right hR (by grind : (0 : Rat) ≤ (1 : Rat)/2)
    calc (2^61 : Rat) = ((2^62 : Nat) : Rat) * ((1 : Rat)/2) := by native_decide
      _ ≤ (ccs : Rat) * ((1 : Rat)/2) := h
      _ = (ccs : Rat)/2 := by grind
  have hTlower : ((2^61 : Rat)) * ((3 : Rat)/10) ≤ T := by
    have hTlo : ((ccs : Rat)/2) * ((3 : Rat)/10) ≤ T := by
      dsimp [T]
      exact Rat.mul_le_mul_of_nonneg_left hEge (by grind)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hcc62 (by grind)) hTlo
  have hTbig : (2^59 : Rat) ≤ T := by
    have h2 : (2^59 : Rat) ≤ (2^61 : Rat)*((3 : Rat)/10) := by native_decide
    exact Rat.le_trans h2 hTlower
  have hTP_T_rel : (TP - T).abs ≤ T * ((1 : Rat)/2^44) := by
    rw [hTP_T]
    have hmul : ((ccs : Rat)/2) * Q.abs ≤ (2^63 : Rat) * ((1 : Rat)/(2^48 : Nat)) := by
      have h := Rat.mul_le_mul_of_nonneg_left hQ (show (0 : Rat) ≤ (ccs : Rat)/2 by grind)
      have h2 := Rat.mul_le_mul_of_nonneg_right hhalf1
        (Rat.le_of_lt (show (0 : Rat) < (1 : Rat)/(2^48 : Nat) by grind))
      exact Rat.le_trans h h2
    have hstep1 : ((ccs : Rat)/2) * Q.abs ≤ (2^15 : Rat) := by
      calc ((ccs : Rat)/2) * Q.abs
          ≤ (2^63 : Rat) * ((1 : Rat)/(2^48 : Nat)) := hmul
        _ = (2^15 : Rat) := by native_decide
    have hstep2 : (2^15 : Rat) ≤ T * ((1 : Rat)/2^44) := by
      have hinv2 : (0 : Rat) ≤ ((1 : Rat)/2^44) := by grind
      have hm := Rat.mul_le_mul_of_nonneg_right hTbig hinv2
      calc (2^15 : Rat) = (2^59 : Rat) * ((1 : Rat)/2^44) := by native_decide
        _ ≤ T * ((1 : Rat)/2^44) := hm
    exact Rat.le_trans hstep1 hstep2
  have htri1 : (A - T).abs ≤ (A - Aid).abs + (Aid - T).abs := by
    have h := rat_abs_add_le (A - Aid) (Aid - T)
    have e : (A - Aid) + (Aid - T) = A - T := by grind
    rwa [e] at h
  have hAid_T : (Aid - T).abs ≤ (Aid - TP).abs + (TP - T).abs := by
    have h := rat_abs_add_le (Aid - TP) (TP - T)
    have e : (Aid - TP) + (TP - T) = Aid - T := by grind
    rwa [e] at h
  have hAid_T2 : (Aid - T).abs ≤ (10 : Rat)/3 + T * ((1 : Rat)/2^44) := by
    refine Rat.le_trans hAid_T ?_
    have h := Rat.add_le_add_left (c := (Aid - TP).abs) |>.mpr hTP_T_rel
    refine Rat.le_trans h ?_
    have h2 := Rat.add_le_add_left (c := T * ((1 : Rat)/2^44)) |>.mpr hAid_TP
    simpa [Rat.add_comm] using h2
  have hsum : (A - T).abs ≤ 1 + (10 : Rat)/3 + T * ((1 : Rat)/2^44) := by
    have h := Rat.le_trans htri1 (Rat.add_le_add_left.mpr hAid_T2)
    have h2 := Rat.add_le_add_right (c := ((10 : Rat)/3 + T * ((1 : Rat)/2^44))) |>.mpr hAid_A_abs
    have h3 := Rat.le_trans h h2
    grind
  have hsmall : 1 + (10 : Rat)/3 + T * ((1 : Rat)/2^44) ≤ T * ((1 : Rat)/2^43) := by
    have hconst : (1 : Rat) + (10 : Rat)/3 ≤ T * ((1 : Rat)/2^44) := by
      have hc : (1 : Rat) + (10 : Rat)/3 ≤ (2^59 : Rat) * ((1 : Rat)/2^44) := by native_decide
      have hm := Rat.mul_le_mul_of_nonneg_right hTbig (by grind : (0 : Rat) ≤ (1 : Rat)/2^44)
      exact Rat.le_trans hc hm
    have hpow : ((1 : Rat)/2^43) = 2 * ((1 : Rat)/2^44) := by native_decide
    rw [hpow]
    have h2 : T * (2 * ((1 : Rat)/2^44)) =
        T * ((1 : Rat)/2^44) + T * ((1 : Rat)/2^44) := by grind
    rw [h2]
    grind
  exact Rat.le_trans hsum hsmall

end FixedPoint
