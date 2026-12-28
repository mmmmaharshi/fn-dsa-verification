import FixedPoint.CorrectionScan

namespace FixedPoint

def doubleLimbs (q : List Nat) : List Nat := (addScan q q 0).1


theorem subScan_cons (a b : Nat) (as bs : List Nat) (br : Nat) :
    subScan (a :: as) (b :: bs) br =
      (let br' := if a < b + br then 1 else 0
       let d := (a + limbBase - b - br) % limbBase
       let r := subScan as bs br'
       (d :: r.1, r.2)) := rfl

theorem doubleLimbs_value (q : List Nat)
    (hq : ∀ x ∈ q, x < limbBase)
    (h2 : 2 * limbVal q < limbBase ^ q.length) :
    limbVal (doubleLimbs q) = 2 * limbVal q := by
  have h := addScan_value q q 0 rfl (by decide) hq hq
  have hdigits := addScan_digits_lt q q 0 rfl
  have hlen := addScan_fst_length q q 0 rfl
  have houtlt : limbVal (addScan q q 0).1 < limbBase ^ q.length := by
    have := limbVal_lt_pow (addScan q q 0).1 hdigits
    rwa [hlen] at this
  have hcarry : (addScan q q 0).2 = 0 := by
    by_cases hc0 : (addScan q q 0).2 = 0
    · exact hc0
    · have hpos : 0 < (addScan q q 0).2 := by omega
      have hge : limbBase ^ q.length ≤ (addScan q q 0).2 * limbBase ^ q.length :=
        Nat.le_mul_of_pos_left (limbBase ^ q.length) hpos
      omega
  dsimp [doubleLimbs]
  dsimp only at h
  rw [hcarry] at h
  simp only [Nat.zero_mul, Nat.add_zero] at h
  omega

structure CorrLoopResult where
  a : List Nat
  b : List Nat
  up : Nat
  dn : Nat

def corrLoopAux (ca cb up dn : Nat) :
    List Nat → List Nat → List Nat → CorrLoopResult
  | t :: ts, x :: xs, c :: cs =>
    let s := ca + t + x
    let a := s % limbBase
    let ca' := s / limbBase
    let b := (t + limbBase - x - cb) % limbBase
    let cb' := if t < x + cb then 1 else 0
    let up' := if a < c + up then 1 else 0
    let dn' := if c < b + dn then 1 else 0
    let r := corrLoopAux ca' cb' up' dn' ts xs cs
    { a := a :: r.a, b := b :: r.b, up := r.up, dn := r.dn }
  | _, _, _ => { a := [], b := [], up := up, dn := dn }

theorem corrLoopAux_a (t xs cs : List Nat)
    (hlen1 : t.length = xs.length) (hlen2 : t.length = cs.length)
    (ca cb up dn : Nat) :
    (corrLoopAux ca cb up dn t xs cs).a = (addScan t xs ca).1 := by
  induction t generalizing xs cs ca cb up dn with
  | nil =>
    cases xs <;> cases cs <;> simp_all [corrLoopAux, addScan]
  | cons q qs ih =>
    cases xs with
    | nil => simp at hlen1
    | cons x xs =>
      cases cs with
      | nil => simp at hlen2
      | cons c cs =>
        have h1 : qs.length = xs.length := by simpa using hlen1
        have h2 : qs.length = cs.length := by simpa using hlen2
        have h := ih xs cs h1 h2 ((ca + q + x) / limbBase)
          (if q < x + cb then 1 else 0)
          (if (ca + q + x) % limbBase < c + up then 1 else 0)
          (if c < (q + limbBase - x - cb) % limbBase + dn then 1 else 0)
        dsimp [corrLoopAux]
        simp only [addScan]
        rw [h]

theorem corrLoopAux_b (t xs cs : List Nat)
    (hlen1 : t.length = xs.length) (hlen2 : t.length = cs.length)
    (ca cb up dn : Nat) :
    (corrLoopAux ca cb up dn t xs cs).b = (subScan t xs cb).1 := by
  induction t generalizing xs cs ca cb up dn with
  | nil =>
    cases xs <;> cases cs <;> simp_all [corrLoopAux, subScan]
  | cons q qs ih =>
    cases xs with
    | nil => simp at hlen1
    | cons x xs =>
      cases cs with
      | nil => simp at hlen2
      | cons c cs =>
        have h1 : qs.length = xs.length := by simpa using hlen1
        have h2 : qs.length = cs.length := by simpa using hlen2
        have h := ih xs cs h1 h2 ((ca + q + x) / limbBase)
          (if q < x + cb then 1 else 0)
          (if (ca + q + x) % limbBase < c + up then 1 else 0)
          (if c < (q + limbBase - x - cb) % limbBase + dn then 1 else 0)
        dsimp [corrLoopAux]
        simp only [subScan]
        rw [h]

theorem corrLoopAux_up (t xs cs : List Nat)
    (hlen1 : t.length = xs.length) (hlen2 : t.length = cs.length)
    (ca cb up dn : Nat) :
    (corrLoopAux ca cb up dn t xs cs).up =
      (subScan (corrLoopAux ca cb up dn t xs cs).a cs up).2 := by
  induction t generalizing xs cs ca cb up dn with
  | nil =>
    cases xs <;> cases cs <;> simp_all [corrLoopAux, subScan]
  | cons q qs ih =>
    cases xs with
    | nil => simp at hlen1
    | cons x xs =>
      cases cs with
      | nil => simp at hlen2
      | cons c cs =>
        have h1 : qs.length = xs.length := by simpa using hlen1
        have h2 : qs.length = cs.length := by simpa using hlen2
        have h := ih xs cs h1 h2 ((ca + q + x) / limbBase)
          (if q < x + cb then 1 else 0)
          (if (ca + q + x) % limbBase < c + up then 1 else 0)
          (if c < (q + limbBase - x - cb) % limbBase + dn then 1 else 0)
        dsimp [corrLoopAux]
        simp only [subScan]
        rw [h]

theorem corrLoopAux_dn (t xs cs : List Nat)
    (hlen1 : t.length = xs.length) (hlen2 : t.length = cs.length)
    (ca cb up dn : Nat) :
    (corrLoopAux ca cb up dn t xs cs).dn =
      (subScan cs (corrLoopAux ca cb up dn t xs cs).b dn).2 := by
  induction t generalizing xs cs ca cb up dn with
  | nil =>
    cases xs <;> cases cs <;> simp_all [corrLoopAux, subScan]
  | cons q qs ih =>
    cases xs with
    | nil => simp at hlen1
    | cons x xs =>
      cases cs with
      | nil => simp at hlen2
      | cons c cs =>
        have h1 : qs.length = xs.length := by simpa using hlen1
        have h2 : qs.length = cs.length := by simpa using hlen2
        have h := ih xs cs h1 h2 ((ca + q + x) / limbBase)
          (if q < x + cb then 1 else 0)
          (if (ca + q + x) % limbBase < c + up then 1 else 0)
          (if c < (q + limbBase - x - cb) % limbBase + dn then 1 else 0)
        dsimp [corrLoopAux]
        rw [subScan_cons]
        dsimp only
        rw [h]

theorem corrLoop_flags_eq (x d : Nat) (q xs : List Nat)
    (hlenq : q.length = 6) (hlen : q.length = xs.length)
    (hq : ∀ z ∈ q, z < limbBase) (hx : ∀ z ∈ xs, z < limbBase)
    (hQ : limbVal q = x * d) (hX : limbVal xs = x)
    (h2 : 2 * limbVal q < limbBase ^ 6)
    (hsumlt : 2 * (x * d) + x < limbBase ^ 6)
    (hsuble : x ≤ 2 * (x * d)) :
    let t := doubleLimbs q
    let r := corrLoopAux 0 0 0 0 t xs corrConstLimbs
    (((r.up : Nat) : Int), ((r.dn : Nat) : Int)) =
      (corrUpFlag (x : Int) (d : Int), corrDnFlag (x : Int) (d : Int)) := by
  let t := doubleLimbs q
  let r := corrLoopAux 0 0 0 0 t xs corrConstLimbs
  have ht_len : t.length = 6 := by
    dsimp [t, doubleLimbs]
    rw [addScan_fst_length q q 0 rfl, hlenq]
  have ht_bounds : ∀ z ∈ t, z < limbBase := by
    dsimp [t, doubleLimbs]
    exact addScan_digits_lt q q 0 rfl
  have htXlen : t.length = xs.length := by rw [ht_len, ← hlenq, hlen]
  have hconst_len : t.length = corrConstLimbs.length := by
    simp [ht_len, corrConstLimbs]
  have h2' : 2 * limbVal q < limbBase ^ q.length := by
    rw [hlenq]
    exact h2
  have ht_val : limbVal t = 2 * (x * d) := by
    dsimp [t]
    rw [doubleLimbs_value q hq h2', hQ]
  dsimp [r]
  have ha : (corrLoopAux 0 0 0 0 t xs corrConstLimbs).a =
      (addScan t xs 0).1 := corrLoopAux_a t xs corrConstLimbs htXlen hconst_len 0 0 0 0
  have hb : (corrLoopAux 0 0 0 0 t xs corrConstLimbs).b =
      (subScan t xs 0).1 := corrLoopAux_b t xs corrConstLimbs htXlen hconst_len 0 0 0 0
  have hup : (corrLoopAux 0 0 0 0 t xs corrConstLimbs).up =
      (subScan (corrLoopAux 0 0 0 0 t xs corrConstLimbs).a corrConstLimbs 0).2 :=
    corrLoopAux_up t xs corrConstLimbs htXlen hconst_len 0 0 0 0
  have hdn : (corrLoopAux 0 0 0 0 t xs corrConstLimbs).dn =
      (subScan corrConstLimbs (corrLoopAux 0 0 0 0 t xs corrConstLimbs).b 0).2 :=
    corrLoopAux_dn t xs corrConstLimbs htXlen hconst_len 0 0 0 0
  rw [hup, hdn, ha, hb]
  exact corrLimbFlags_eq_flags x d t xs htXlen ht_len ht_bounds hx ht_val hX
    hsumlt hsuble

end FixedPoint

namespace FixedPoint

theorem limbVal3pad (a b c : Nat) :
    limbVal [a, b, c, 0, 0, 0] = a + b * limbBase + c * limbBase ^ 2 := by
  dsimp [limbVal]
  rw [Nat.pow_two]
  simp only [Nat.add_zero, Nat.mul_zero, Nat.mul_add, Nat.mul_assoc]
  ac_rfl

theorem corrLoop_mul96_flags_eq (x0 x1 x2 d0 d1 d2 : Nat)
    (hx0 : x0 < limbBase) (hx1 : x1 < limbBase) (hx2 : x2 < limbBase)
    (hd0 : d0 < limbBase) (hd1 : d1 < limbBase) (hd2 : d2 < limbBase)
    (hsumlt : 2 * ((x0 + x1 * limbBase + x2 * limbBase ^ 2) *
        (d0 + d1 * limbBase + d2 * limbBase ^ 2)) +
        (x0 + x1 * limbBase + x2 * limbBase ^ 2) < limbBase ^ 6)
    (hsuble : (x0 + x1 * limbBase + x2 * limbBase ^ 2) ≤
      2 * ((x0 + x1 * limbBase + x2 * limbBase ^ 2) *
        (d0 + d1 * limbBase + d2 * limbBase ^ 2))) :
    let X := x0 + x1 * limbBase + x2 * limbBase ^ 2
    let D := d0 + d1 * limbBase + d2 * limbBase ^ 2
    let q := mul96Model x0 x1 x2 d0 d1 d2
    let xs := [x0, x1, x2, 0, 0, 0]
    let t := doubleLimbs q
    let r := corrLoopAux 0 0 0 0 t xs corrConstLimbs
    (((r.up : Nat) : Int), ((r.dn : Nat) : Int)) =
      (corrUpFlag (X : Int) (D : Int), corrDnFlag (X : Int) (D : Int)) := by
  let X := x0 + x1 * limbBase + x2 * limbBase ^ 2
  let D := d0 + d1 * limbBase + d2 * limbBase ^ 2
  let q := mul96Model x0 x1 x2 d0 d1 d2
  let xs := [x0, x1, x2, 0, 0, 0]
  have hq_len : q.length = 6 := rfl
  have hq_xs_len : q.length = xs.length := rfl
  have hq_bound : ∀ z ∈ q, z < limbBase := by
    have hb := mul96Model_bounds x0 x1 x2 d0 d1 d2 hx0 hx1 hx2 hd0 hd1 hd2
    intro z hz
    dsimp [q, mul96Model] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb.1
    · exact hb.2.1
    · exact hb.2.2.1
    · exact hb.2.2.2.1
    · exact hb.2.2.2.2.1
    · exact hb.2.2.2.2.2
  have hxs_bound : ∀ z ∈ xs, z < limbBase := by
    intro z hz
    dsimp [xs] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hx0
    · exact hx1
    · exact hx2
    · decide
    · decide
    · decide
  have hQ : limbVal q = X * D := by
    dsimp [q, X, D]
    exact mul96_value_explicit x0 x1 x2 d0 d1 d2
  have hX : limbVal xs = X := by
    dsimp [xs, X]
    exact limbVal3pad x0 x1 x2
  have h2 : 2 * limbVal q < limbBase ^ 6 := by
    rw [hQ]
    dsimp [X, D]
    omega
  have hsum' : 2 * (X * D) + X < limbBase ^ 6 := by
    dsimp [X, D] at hsumlt ⊢
    exact hsumlt
  have hsub' : X ≤ 2 * (X * D) := by
    dsimp [X, D] at hsuble ⊢
    exact hsuble
  dsimp only
  exact corrLoop_flags_eq X D q xs hq_len hq_xs_len hq_bound hxs_bound
    hQ hX h2 hsum' hsub'

end FixedPoint

namespace FixedPoint

theorem corrRange_of_bounds {X D : Nat}
    (hX0 : 0 < X) (hXhi : X < 2 ^ 95)
    (hDlo : 1 ≤ D) (hDhi : D < 2 ^ 95) :
    2 * (X * D) + X < limbBase ^ 6 ∧ X ≤ 2 * (X * D) := by
  have hXle : X ≤ 2 ^ 95 - 1 := by omega
  have hDle : D ≤ 2 ^ 95 - 1 := by omega
  have hprodle : X * D ≤ (2 ^ 95 - 1) * (2 ^ 95 - 1) :=
    Nat.mul_le_mul hXle hDle
  have hconst : 2 * ((2 ^ 95 - 1) * (2 ^ 95 - 1)) + (2 ^ 95 - 1) <
      2 ^ 192 := by decide
  have hB6 : limbBase ^ 6 = 2 ^ 192 := by decide
  have hsum : 2 * (X * D) + X < limbBase ^ 6 := by
    rw [hB6]
    have h1 : 2 * (X * D) ≤ 2 * ((2 ^ 95 - 1) * (2 ^ 95 - 1)) :=
      Nat.mul_le_mul_left 2 hprodle
    omega
  constructor
  · exact hsum
  · have hXD : X ≤ X * D := by
      rw [Nat.mul_comm]
      exact Nat.le_mul_of_pos_left X (by omega : 0 < D)
    omega

end FixedPoint
