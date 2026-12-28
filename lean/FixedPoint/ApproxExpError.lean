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

def intervalBoundOk (coeffs : List Rat) (i : Nat) : Bool :=
  decide (evalBound (shiftPoly coeffs (intervalMid i)) ((1 : Rat) / 40) ≤
    (1 : Rat) / (2^48 : Nat))

def approxExpCheck (coeffs : List Rat) : Bool :=
  (List.range 14).all (intervalBoundOk coeffs)

theorem intervalBoundOk_sound {coeffs : List Rat} {i : Nat}
    (h : intervalBoundOk coeffs i = true) :
    evalBound (shiftPoly coeffs (intervalMid i)) ((1 : Rat)/40) ≤
      (1 : Rat) / (2^48 : Nat) := by
  unfold intervalBoundOk at h
  exact of_decide_eq_true h

theorem approxExpCheck_true : approxExpCheck qList48 = true := by native_decide

theorem poly_bound_of_check (coeffs : List Rat)
    (hall : approxExpCheck coeffs = true)
    (z : Rat) (h0 : 0 ≤ z) (hL : z ≤ 7/10) :
    (polyEval coeffs z).abs ≤ (1 : Rat) / (2^48 : Nat) := by
  obtain ⟨i, hi, hzi⟩ := exists_interval z h0 hL
  unfold approxExpCheck at hall
  have hmem : i ∈ List.range 14 := List.mem_range.mpr hi
  have hcheck : intervalBoundOk coeffs i = true :=
    (List.all_eq_true.mp hall) i hmem
  have hbound : evalBound (shiftPoly coeffs (intervalMid i)) ((1 : Rat)/40) ≤
      (1 : Rat) / (2^48 : Nat) := intervalBoundOk_sound hcheck
  have heval : polyEval coeffs z =
      polyEval (shiftPoly coeffs (intervalMid i)) (z - intervalMid i) := by
    rw [polyEval_shiftPoly]
    congr 1
    grind
  rw [heval]
  have hh : (0 : Rat) ≤ (1 : Rat)/40 := by grind
  exact Rat.le_trans (polyEval_abs_le_bound (shiftPoly coeffs (intervalMid i)) (z - intervalMid i) ((1:Rat)/40) hh hzi) hbound

theorem poly_qList48_bound (z : Rat) (h0 : 0 ≤ z) (hL : z ≤ 7/10) :
    (polyEval qList48 z).abs ≤ (1 : Rat) / (2^48 : Nat) :=
  poly_bound_of_check qList48 approxExpCheck_true z h0 hL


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
  have hQ : Q.abs ≤ (1 : Rat)/(2^48 : Nat) := poly_qList48_bound z hz0 hzL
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
