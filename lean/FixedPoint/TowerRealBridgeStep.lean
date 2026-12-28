import FixedPoint.TowerRealBridge
namespace FixedPoint

theorem extend_fixed_re (b : RootedConj) (x : QuadExt b.rc.ring b.rc.root)
    (hx : (extendRootedConj b).conj x = x) :
    b.conj x.re = x.re := by
  have h := congrArg QuadExt.re hx
  dsimp [extendRootedConj, extendRooted, extConj] at h
  exact h

theorem extend_fixed_im_twisted (b : RootedConj) (x : QuadExt b.rc.ring b.rc.root)
    (hx : (extendRootedConj b).conj x = x) :
    Twisted b x.im := by
  let R := b.rc.ring
  let q := ringPow R b.rc.root (b.rc.n - 1)
  dsimp [Twisted, q, R]
  have h := congrArg QuadExt.im hx
  dsimp [extendRootedConj, extendRooted, extConj, quadCRing] at h
  exact h.symm

theorem extend_fixed_mul (b : RootedConj)
    (x y : (extendRootedConj b).rc.ring.R)
    (hx : (extendRootedConj b).conj x = x)
    (hy : (extendRootedConj b).conj y = y) :
    (extendRootedConj b).conj ((extendRootedConj b).rc.ring.mul x y) =
      (extendRootedConj b).rc.ring.mul x y := by
  let x' : QuadExt b.rc.ring b.rc.root := x
  let y' : QuadExt b.rc.ring b.rc.root := y
  have hx' : extConj b x' = x' := hx
  have hy' : extConj b y' = y' := hy
  change extConj b (QuadExt.mul x' y') = QuadExt.mul x' y'
  rw [extConj_mul b x' y', hx', hy']

theorem rootMul_oneMinusQ_sq (b : RootedConj) :
    let R := b.rc.ring
    let q := ringPow R b.rc.root (b.rc.n - 1)
    R.mul b.rc.root
        (R.mul (R.add R.one (R.neg q)) (R.add R.one (R.neg q))) =
      R.add (R.ofInt 2) (R.add b.rc.root (b.conj b.rc.root)) := by
  intro R q
  have h := congrArg QuadExt.re (towerStepS_sq b)
  dsimp [towerStepS, QuadExt.mul, QuadExt.add, QuadExt.ofInt, qEmbed,
    quadCRing] at h
  rw [CRing.zero_mul b.rc.ring, CRing.zero_add b.rc.ring] at h
  exact h


def bridgeRadicand (T : TowerRealBridge b) : T.field.ring.R :=
  T.field.ring.add (T.field.ring.ofInt 2) T.s

def successorField (T : TowerRealBridge b) : LinearOrderedField :=
  QuadOFG.linearOrderedFieldAuto (F := T.field) (a := bridgeRadicand T)
    T.radicand_pos T.plus_nonsquare

def successorVal (T : TowerRealBridge b)
    (x : {x : (extendRootedConj b).rc.ring.R // (extendRootedConj b).conj x = x}) :
    (successorField T).ring.R :=
  let x' : QuadExt b.rc.ring b.rc.root := x.1
  (⟨ T.val ⟨x'.re, extend_fixed_re b x' x.2⟩,
     T.val ⟨T.factor x'.im,
       T.factor_fixed x'.im (extend_fixed_im_twisted b x' x.2)⟩ ⟩ :
    QuadExt T.field.ring (bridgeRadicand T))

@[simp] theorem successorVal_re (T : TowerRealBridge b)
    (x : {x : (extendRootedConj b).rc.ring.R // (extendRootedConj b).conj x = x}) :
    (successorVal T x).re =
      T.val ⟨x.1.re, extend_fixed_re b x.1 x.2⟩ := rfl

@[simp] theorem successorVal_im (T : TowerRealBridge b)
    (x : {x : (extendRootedConj b).rc.ring.R // (extendRootedConj b).conj x = x}) :
    (successorVal T x).im =
      T.val ⟨T.factor x.1.im,
        T.factor_fixed x.1.im (extend_fixed_im_twisted b x.1 x.2)⟩ := rfl

theorem successorVal_zero (T : TowerRealBridge b) :
    successorVal T ⟨(extendRootedConj b).rc.ring.zero,
      (extendRootedConj b).isConj.conj_zero⟩ =
      (successorField T).ring.zero := by
  let z : {x : (extendRootedConj b).rc.ring.R //
      (extendRootedConj b).conj x = x} :=
    ⟨(extendRootedConj b).rc.ring.zero,
      (extendRootedConj b).isConj.conj_zero⟩
  change successorVal T z = (successorField T).ring.zero
  apply QuadExt.ext
  · change (successorVal T z).re = T.field.ring.zero
    rw [successorVal_re]
    exact T.val_zero
  · change (successorVal T z).im = T.field.ring.zero
    rw [successorVal_im]
    have hYtw : Twisted b ((z.1 : QuadExt b.rc.ring b.rc.root).im) :=
      extend_fixed_im_twisted b (z.1 : QuadExt b.rc.ring b.rc.root) z.2
    have hsub : (⟨T.factor ((z.1 : QuadExt b.rc.ring b.rc.root).im),
        T.factor_fixed ((z.1 : QuadExt b.rc.ring b.rc.root).im) hYtw⟩ :
        {u : b.rc.ring.R // b.conj u = u}) =
        ⟨b.rc.ring.zero, b.isConj.conj_zero⟩ := by
      apply Subtype.ext
      exact TowerRealBridge.factor_zero T
    rw [hsub]
    exact T.val_zero

theorem successorVal_one (T : TowerRealBridge b) :
    successorVal T ⟨(extendRootedConj b).rc.ring.one,
      (extendRootedConj b).isConj.conj_one⟩ =
      (successorField T).ring.one := by
  let z : {x : (extendRootedConj b).rc.ring.R //
      (extendRootedConj b).conj x = x} :=
    ⟨(extendRootedConj b).rc.ring.one,
      (extendRootedConj b).isConj.conj_one⟩
  change successorVal T z = (successorField T).ring.one
  apply QuadExt.ext
  · change (successorVal T z).re = T.field.ring.one
    rw [successorVal_re]
    exact T.val_one
  · change (successorVal T z).im = T.field.ring.zero
    rw [successorVal_im]
    have hYtw : Twisted b ((z.1 : QuadExt b.rc.ring b.rc.root).im) :=
      extend_fixed_im_twisted b (z.1 : QuadExt b.rc.ring b.rc.root) z.2
    have hsub : (⟨T.factor ((z.1 : QuadExt b.rc.ring b.rc.root).im),
        T.factor_fixed ((z.1 : QuadExt b.rc.ring b.rc.root).im) hYtw⟩ :
        {u : b.rc.ring.R // b.conj u = u}) =
        ⟨b.rc.ring.zero, b.isConj.conj_zero⟩ := by
      apply Subtype.ext
      exact TowerRealBridge.factor_zero T
    rw [hsub]
    exact T.val_zero

theorem successorVal_add (T : TowerRealBridge b)
    (x y : {x : (extendRootedConj b).rc.ring.R // (extendRootedConj b).conj x = x}) :
    successorVal T ⟨(extendRootedConj b).rc.ring.add x.1 y.1, by
      rw [(extendRootedConj b).isConj.conj_add, x.2, y.2]⟩ =
      (successorField T).ring.add (successorVal T x) (successorVal T y) := by
  let x' : QuadExt b.rc.ring b.rc.root := x.1
  let y' : QuadExt b.rc.ring b.rc.root := y.1
  let z : {u : (extendRootedConj b).rc.ring.R //
      (extendRootedConj b).conj u = u} :=
    ⟨(extendRootedConj b).rc.ring.add x.1 y.1, by
      rw [(extendRootedConj b).isConj.conj_add, x.2, y.2]⟩
  change successorVal T z =
    (successorField T).ring.add (successorVal T x) (successorVal T y)
  have hxY : Twisted b x'.im := extend_fixed_im_twisted b x' x.2
  have hyY : Twisted b y'.im := extend_fixed_im_twisted b y' y.2
  have hv_re := T.val_add
    (⟨x'.re, extend_fixed_re b x' x.2⟩ : {u : b.rc.ring.R // b.conj u = u})
    (⟨y'.re, extend_fixed_re b y' y.2⟩ : {u : b.rc.ring.R // b.conj u = u})
  have hv_im := T.val_add
    (⟨T.factor x'.im, T.factor_fixed x'.im hxY⟩ :
      {u : b.rc.ring.R // b.conj u = u})
    (⟨T.factor y'.im, T.factor_fixed y'.im hyY⟩ :
      {u : b.rc.ring.R // b.conj u = u})
  apply QuadExt.ext
  · change (successorVal T z).re =
      T.field.ring.add (T.val ⟨x'.re, extend_fixed_re b x' x.2⟩)
        (T.val ⟨y'.re, extend_fixed_re b y' y.2⟩)
    rw [successorVal_re]
    have hYz : Twisted b ((z.1 : QuadExt b.rc.ring b.rc.root).im) :=
      extend_fixed_im_twisted b (z.1 : QuadExt b.rc.ring b.rc.root) z.2
    have hs : (⟨(z.1 : QuadExt b.rc.ring b.rc.root).re,
        extend_fixed_re b (z.1 : QuadExt b.rc.ring b.rc.root) z.2⟩ :
        {u : b.rc.ring.R // b.conj u = u}) =
        ⟨b.rc.ring.add x'.re y'.re, by
          rw [b.isConj.conj_add, extend_fixed_re b x' x.2,
            extend_fixed_re b y' y.2]⟩ := rfl
    rw [hs]
    rw [hv_re]
  · change (successorVal T z).im =
      T.field.ring.add
        (T.val ⟨T.factor x'.im, T.factor_fixed x'.im hxY⟩)
        (T.val ⟨T.factor y'.im, T.factor_fixed y'.im hyY⟩)
    rw [successorVal_im]
    have hYz : Twisted b ((z.1 : QuadExt b.rc.ring b.rc.root).im) :=
      extend_fixed_im_twisted b (z.1 : QuadExt b.rc.ring b.rc.root) z.2
    have hfac := TowerRealBridge.factor_add T hxY hyY
    have hs : (⟨T.factor ((z.1 : QuadExt b.rc.ring b.rc.root).im),
        T.factor_fixed _ hYz⟩ :
        {u : b.rc.ring.R // b.conj u = u}) =
        ⟨b.rc.ring.add (T.factor x'.im) (T.factor y'.im), by
          rw [b.isConj.conj_add, T.factor_fixed x'.im hxY,
            T.factor_fixed y'.im hyY]⟩ := by
      apply Subtype.ext
      exact hfac
    rw [hs]
    simpa using hv_im

theorem successorVal_ofInt (T : TowerRealBridge b) (c : Int) :
    successorVal T ⟨(extendRootedConj b).rc.ring.ofInt c,
      (extendRootedConj b).isConj.conj_ofInt c⟩ =
      (successorField T).ring.ofInt c := by
  let z : {u : (extendRootedConj b).rc.ring.R //
      (extendRootedConj b).conj u = u} :=
    ⟨(extendRootedConj b).rc.ring.ofInt c,
      (extendRootedConj b).isConj.conj_ofInt c⟩
  change successorVal T z = (successorField T).ring.ofInt c
  apply QuadExt.ext
  · change (successorVal T z).re = T.field.ring.ofInt c
    rw [successorVal_re]
    exact T.val_ofInt c
  · change (successorVal T z).im = T.field.ring.zero
    rw [successorVal_im]
    have hYtw : Twisted b ((z.1 : QuadExt b.rc.ring b.rc.root).im) :=
      extend_fixed_im_twisted b (z.1 : QuadExt b.rc.ring b.rc.root) z.2
    have hsub : (⟨T.factor ((z.1 : QuadExt b.rc.ring b.rc.root).im),
        T.factor_fixed _ hYtw⟩ :
        {u : b.rc.ring.R // b.conj u = u}) =
        ⟨b.rc.ring.zero, b.isConj.conj_zero⟩ := by
      apply Subtype.ext
      exact TowerRealBridge.factor_zero T
    rw [hsub]
    exact T.val_zero


theorem successorVal_mul (T : TowerRealBridge b)
    (x y : {x : (extendRootedConj b).rc.ring.R // (extendRootedConj b).conj x = x}) :
    successorVal T ⟨(extendRootedConj b).rc.ring.mul x.1 y.1,
      extend_fixed_mul b x.1 y.1 x.2 y.2⟩ =
      (successorField T).ring.mul (successorVal T x) (successorVal T y) := by
  let R := b.rc.ring
  let a := b.rc.root
  let q := ringPow R a (b.rc.n - 1)
  let F := T.field
  let A := bridgeRadicand T
  let x' : QuadExt R a := x.1
  let y' : QuadExt R a := y.1
  let z : {u : (extendRootedConj b).rc.ring.R //
      (extendRootedConj b).conj u = u} :=
    ⟨(extendRootedConj b).rc.ring.mul x.1 y.1,
      extend_fixed_mul b x.1 y.1 x.2 y.2⟩
  change successorVal T z =
    (successorField T).ring.mul (successorVal T x) (successorVal T y)
  let X := x'.re
  let Y := x'.im
  let U := y'.re
  let V := y'.im
  let W := T.factor Y
  let Z := T.factor V
  have hX : b.conj X = X := extend_fixed_re b x' x.2
  have hU : b.conj U = U := extend_fixed_re b y' y.2
  have hYtw : Twisted b Y := extend_fixed_im_twisted b x' x.2
  have hVtw : Twisted b V := extend_fixed_im_twisted b y' y.2
  have hW : b.conj W = W := T.factor_fixed Y hYtw
  have hZ : b.conj Z = Z := T.factor_fixed V hVtw
  have hxyfixed : extConj b (QuadExt.mul x' y') = QuadExt.mul x' y' := by
    have h := extend_fixed_mul b x.1 y.1 x.2 y.2
    exact h
  have hYeq : R.mul (R.add R.one (R.neg q)) W = Y := T.factor_eq Y hYtw
  have hVeq : R.mul (R.add R.one (R.neg q)) Z = V := T.factor_eq V hVtw
  have hrootSum_fixed : b.conj (R.add b.rc.root (b.conj b.rc.root)) =
      R.add b.rc.root (b.conj b.rc.root) := conj_rootSum_fixed b
  have hsq : R.mul a (R.mul (R.add R.one (R.neg q))
      (R.add R.one (R.neg q))) =
      R.add (R.ofInt 2) (R.add b.rc.root (b.conj b.rc.root)) :=
    rootMul_oneMinusQ_sq b
  -- Valued components
  let vX : F.ring.R := T.val ⟨X, hX⟩
  let vU : F.ring.R := T.val ⟨U, hU⟩
  let vW : F.ring.R := T.val ⟨W, hW⟩
  let vZ : F.ring.R := T.val ⟨Z, hZ⟩
  have hval_XU : T.val ⟨R.mul X U, by
      rw [b.isConj.conj_mul, hX, hU]⟩ = F.ring.mul vX vU :=
    T.val_mul ⟨X, hX⟩ ⟨U, hU⟩
  have hval_WZ : T.val ⟨R.mul W Z, by
      rw [b.isConj.conj_mul, hW, hZ]⟩ = F.ring.mul vW vZ :=
    T.val_mul ⟨W, hW⟩ ⟨Z, hZ⟩
  have hfix_const : b.conj (R.add (R.ofInt 2)
      (R.add b.rc.root (b.conj b.rc.root))) =
      R.add (R.ofInt 2) (R.add b.rc.root (b.conj b.rc.root)) := by
    rw [b.isConj.conj_add, b.isConj.conj_ofInt, hrootSum_fixed]
  have hval_const : T.val ⟨R.add (R.ofInt 2)
      (R.add b.rc.root (b.conj b.rc.root)), hfix_const⟩ = A := by
    have hv := T.val_add
      (⟨R.ofInt 2, b.isConj.conj_ofInt 2⟩ : {u : R.R // b.conj u = u})
      (⟨R.add b.rc.root (b.conj b.rc.root), hrootSum_fixed⟩ :
        {u : R.R // b.conj u = u})
    have hof : T.val ⟨R.ofInt 2, b.isConj.conj_ofInt 2⟩ = F.ring.ofInt 2 :=
      T.val_ofInt 2
    have hroot : T.val ⟨R.add b.rc.root (b.conj b.rc.root),
        hrootSum_fixed⟩ = T.s := T.s_eq.symm
    dsimp [A, bridgeRadicand]
    rw [hv, hof, hroot]
  have hprod_aYV : R.mul a (R.mul Y V) =
      R.mul (R.add (R.ofInt 2) (R.add b.rc.root (b.conj b.rc.root)))
        (R.mul W Z) := by
    have hYV : R.mul Y V =
        R.mul (R.mul (R.add R.one (R.neg q)) W)
          (R.mul (R.add R.one (R.neg q)) Z) := by
      rw [hYeq, hVeq]
    rw [hYV]
    grind [R.mul_assoc, R.mul_comm, CRing.mul_left_comm R]
  have hfix_WZ : b.conj (R.mul W Z) = R.mul W Z := by
    rw [b.isConj.conj_mul, hW, hZ]
  have hfix_rhs : b.conj
      (R.mul (R.add (R.ofInt 2) (R.add b.rc.root (b.conj b.rc.root)))
        (R.mul W Z)) =
      R.mul (R.add (R.ofInt 2) (R.add b.rc.root (b.conj b.rc.root)))
        (R.mul W Z) := by
    rw [b.isConj.conj_mul, hfix_const, hfix_WZ]
  have hfix_aYV : b.conj (R.mul a (R.mul Y V)) =
      R.mul a (R.mul Y V) := by
    rw [hprod_aYV]
    exact hfix_rhs
  have hval_aYV : T.val ⟨R.mul a (R.mul Y V), hfix_aYV⟩ =
      F.ring.mul A (F.ring.mul vW vZ) := by
    have hsub : (⟨R.mul a (R.mul Y V), hfix_aYV⟩ :
        {u : R.R // b.conj u = u}) =
        ⟨R.mul (R.add (R.ofInt 2)
            (R.add b.rc.root (b.conj b.rc.root))) (R.mul W Z), hfix_rhs⟩ :=
      Subtype.ext hprod_aYV
    rw [hsub]
    have hvm := T.val_mul
      (⟨R.add (R.ofInt 2) (R.add b.rc.root (b.conj b.rc.root)),
        hfix_const⟩ : {u : R.R // b.conj u = u})
      (⟨R.mul W Z, hfix_WZ⟩ : {u : R.R // b.conj u = u})
    rw [hvm]
    have hconst' : T.val ⟨R.add (R.ofInt 2)
        (R.add b.rc.root (b.conj b.rc.root)), hfix_const⟩ = A := by
      simpa using hval_const
    have hWZ' : T.val ⟨R.mul W Z, hfix_WZ⟩ =
        F.ring.mul vW vZ := by
      simpa using hval_WZ
    rw [hconst', hWZ']
  have hfix_XU : b.conj (R.mul X U) = R.mul X U := by
    rw [b.isConj.conj_mul, hX, hU]
  have hfix_re : b.conj (R.add (R.mul X U) (R.mul a (R.mul Y V))) =
      R.add (R.mul X U) (R.mul a (R.mul Y V)) := by
    rw [b.isConj.conj_add, hfix_XU, hfix_aYV]
  have hval_re : T.val ⟨(QuadExt.mul x' y').re, by
      exact extend_fixed_re b (QuadExt.mul x' y') hxyfixed⟩ =
      F.ring.add (F.ring.mul vX vU) (F.ring.mul A (F.ring.mul vW vZ)) := by
    have hre_eq : (QuadExt.mul x' y').re =
        R.add (R.mul X U) (R.mul a (R.mul Y V)) := rfl
    have hfix_zre : b.conj (QuadExt.mul x' y').re =
        (QuadExt.mul x' y').re :=
      extend_fixed_re b (QuadExt.mul x' y') hxyfixed
    have hsub : (⟨(QuadExt.mul x' y').re, hfix_zre⟩ :
        {u : R.R // b.conj u = u}) =
        ⟨R.add (R.mul X U) (R.mul a (R.mul Y V)), hfix_re⟩ :=
      Subtype.ext hre_eq
    rw [hsub]
    have hv := T.val_add
      (⟨R.mul X U, hfix_XU⟩ : {u : R.R // b.conj u = u})
      (⟨R.mul a (R.mul Y V), hfix_aYV⟩ : {u : R.R // b.conj u = u})
    rw [hv]
    have hXU' : T.val ⟨R.mul X U, hfix_XU⟩ = F.ring.mul vX vU := by
      simpa using hval_XU
    have haYV' : T.val ⟨R.mul a (R.mul Y V), hfix_aYV⟩ =
        F.ring.mul A (F.ring.mul vW vZ) := hval_aYV
    rw [hXU', haYV']
  -- imaginary coordinate
  have hP_fixed : b.conj (R.add (R.mul X Z) (R.mul W U)) =
      R.add (R.mul X Z) (R.mul W U) := by
    rw [b.isConj.conj_add, b.isConj.conj_mul, b.isConj.conj_mul,
      hX, hZ, hW, hU]
  have hfac_im : T.factor (QuadExt.mul x' y').im =
      R.add (R.mul X Z) (R.mul W U) := by
    have him_eq : (QuadExt.mul x' y').im =
        R.add (R.mul X V) (R.mul Y U) := rfl
    have hmul_oneMinus : (QuadExt.mul x' y').im =
        R.mul (R.add R.one (R.neg q))
          (R.add (R.mul X Z) (R.mul W U)) := by
      rw [him_eq, ← hVeq, ← hYeq]
      grind [R.mul_add, cring_add_mul R, R.mul_assoc, R.mul_comm,
        CRing.mul_left_comm R]
    have hfac := TowerRealBridge.factor_oneMinusQ_fixed T hP_fixed
    rw [hmul_oneMinus]
    exact hfac
  have hfix_XZ : b.conj (R.mul X Z) = R.mul X Z := by
    rw [b.isConj.conj_mul, hX, hZ]
  have hfix_WU : b.conj (R.mul W U) = R.mul W U := by
    rw [b.isConj.conj_mul, hW, hU]
  have hfix_fac : b.conj (T.factor (QuadExt.mul x' y').im) =
      T.factor (QuadExt.mul x' y').im := by
    have htw : Twisted b (QuadExt.mul x' y').im :=
      extend_fixed_im_twisted b (QuadExt.mul x' y') hxyfixed
    exact T.factor_fixed _ htw
  have hval_im : T.val ⟨T.factor (QuadExt.mul x' y').im, hfix_fac⟩ =
      F.ring.add (F.ring.mul vX vZ) (F.ring.mul vW vU) := by
    have hsub : (⟨T.factor (QuadExt.mul x' y').im, hfix_fac⟩ :
        {u : R.R // b.conj u = u}) =
        ⟨R.add (R.mul X Z) (R.mul W U), hP_fixed⟩ :=
      Subtype.ext hfac_im
    rw [hsub]
    have hv := T.val_add
      (⟨R.mul X Z, hfix_XZ⟩ : {u : R.R // b.conj u = u})
      (⟨R.mul W U, hfix_WU⟩ : {u : R.R // b.conj u = u})
    rw [hv]
    have hXZ : T.val ⟨R.mul X Z, hfix_XZ⟩ = F.ring.mul vX vZ := by
      simpa using T.val_mul ⟨X, hX⟩ ⟨Z, hZ⟩
    have hWU : T.val ⟨R.mul W U, hfix_WU⟩ = F.ring.mul vW vU := by
      simpa using T.val_mul ⟨W, hW⟩ ⟨U, hU⟩
    rw [hXZ, hWU]
  apply QuadExt.ext
  · change (successorVal T z).re =
      F.ring.add
        (F.ring.mul (successorVal T x).re (successorVal T y).re)
        (F.ring.mul A (F.ring.mul (successorVal T x).im (successorVal T y).im))
    rw [successorVal_re]
    have hztw : Twisted b ((z.1 : QuadExt R a).im) :=
      extend_fixed_im_twisted b (z.1 : QuadExt R a) z.2
    have hzre : (z.1 : QuadExt R a).re = (QuadExt.mul x' y').re := rfl
    have hfix_zre : b.conj ((z.1 : QuadExt R a).re) =
        (z.1 : QuadExt R a).re :=
      extend_fixed_re b (z.1 : QuadExt R a) z.2
    have hfix_prod_re : b.conj (QuadExt.mul x' y').re =
        (QuadExt.mul x' y').re :=
      extend_fixed_re b (QuadExt.mul x' y') hxyfixed
    have hsub : (⟨(z.1 : QuadExt R a).re, hfix_zre⟩ :
        {u : R.R // b.conj u = u}) =
        ⟨(QuadExt.mul x' y').re, hfix_prod_re⟩ :=
      Subtype.ext hzre
    rw [hsub, hval_re]
    dsimp [vX, vU, vW, vZ]
  · change (successorVal T z).im =
      F.ring.add
        (F.ring.mul (successorVal T x).re (successorVal T y).im)
        (F.ring.mul (successorVal T x).im (successorVal T y).re)
    rw [successorVal_im]
    have hzim : (z.1 : QuadExt R a).im = (QuadExt.mul x' y').im := rfl
    have hfix_zi : Twisted b ((z.1 : QuadExt R a).im) :=
      extend_fixed_im_twisted b (z.1 : QuadExt R a) z.2
    have hfix_fac' : b.conj (T.factor ((z.1 : QuadExt R a).im)) =
        T.factor ((z.1 : QuadExt R a).im) :=
      T.factor_fixed _ hfix_zi
    have hsub : (⟨T.factor ((z.1 : QuadExt R a).im), hfix_fac'⟩ :
        {u : R.R // b.conj u = u}) =
        ⟨T.factor (QuadExt.mul x' y').im, hfix_fac⟩ := by
      apply Subtype.ext
      exact congrArg T.factor hzim
    rw [hsub, hval_im]
    dsimp [vX, vZ, vW, vU]


theorem plusFactor_sub_twisted (T : TowerRealBridge b) (X : b.rc.ring.R) :
    Twisted b (b.rc.ring.add X (b.rc.ring.neg (T.plusFactor X))) := by
  let R := b.rc.ring
  let q := ringPow R b.rc.root (b.rc.n - 1)
  let u := T.plusFactor X
  let z := R.add X (R.neg u)
  have huf : b.conj u = u := T.plusFactor_fixed X
  have hueq : R.add X (R.mul (b.conj X) q) =
      R.mul (R.add R.one q) u := T.plusFactor_eq X
  have hzero : R.add z (R.mul (b.conj z) q) = R.zero := by
    have hcz : b.conj z = R.add (b.conj X) (R.neg u) := by
      dsimp [z]
      rw [b.isConj.conj_add, b.isConj.conj_neg, huf]
    dsimp [z]
    rw [hcz]
    grind [R.add_assoc, R.add_comm, CRing.add_left_comm R,
      R.mul_add, cring_add_mul R, CRing.neg_mul R, cring_mul_neg_left R,
      cring_neg_neg R, R.add_neg, R.add_zero, CRing.zero_add R,
      R.mul_one, CRing.one_mul R, R.mul_comm]
  dsimp [Twisted, q, R]
  exact cring_eq_neg_of_add_eq_zero R hzero

def successorFactor (T : TowerRealBridge b)
    (v : (extendRootedConj b).rc.ring.R) :
    (extendRootedConj b).rc.ring.R :=
  let v' : QuadExt b.rc.ring b.rc.root := v
  (⟨T.plusFactor v'.re,
    b.rc.ring.add v'.re (b.rc.ring.neg (T.plusFactor v'.re))⟩ :
    QuadExt b.rc.ring b.rc.root)

theorem successorFactor_fixed (T : TowerRealBridge b)
    (v : (extendRootedConj b).rc.ring.R) :
    (extendRootedConj b).conj (successorFactor T v) = successorFactor T v := by
  let R := b.rc.ring
  let a := b.rc.root
  let q := ringPow R a (b.rc.n - 1)
  let v' : QuadExt R a := v
  let u := T.plusFactor v'.re
  let z := R.add v'.re (R.neg u)
  have huf : b.conj u = u := T.plusFactor_fixed v'.re
  have hzt : Twisted b z := plusFactor_sub_twisted T v'.re
  have hzt' : z = R.neg (R.mul (b.conj z) q) := hzt
  change (extendRootedConj b).conj (⟨u, z⟩ : QuadExt R a) =
    (⟨u, z⟩ : QuadExt R a)
  apply QuadExt.ext
  · change b.conj u = u
    exact huf
  · change R.neg (R.mul (b.conj z) q) = z
    exact hzt'.symm

theorem successorFactor_eq (T : TowerRealBridge b)
    (v : (extendRootedConj b).rc.ring.R)
    (hv : Twisted (extendRootedConj b) v) :
    let R' := (extendRootedConj b).rc.ring
    let q' := ringPow R' (extendRootedConj b).rc.root
      ((extendRootedConj b).rc.n - 1)
    R'.mul (R'.add R'.one (R'.neg q')) (successorFactor T v) = v := by
  intro R' q'
  let R := b.rc.ring
  let a := b.rc.root
  let q := ringPow R a (b.rc.n - 1)
  let v' : QuadExt R a := v
  let X := v'.re
  let Y := v'.im
  let u := T.plusFactor X
  let z := R.add X (R.neg u)
  have hcoords := ext_twisted_coords b v hv
  have hYrel : Y = R.neg (R.mul (b.conj X) q) := by
    simpa [v', X, Y, q, R] using hcoords.2
  have hq' : q' = (⟨R.zero, q⟩ : QuadExt R a) := by
    dsimp [q', R', q, extendRootedConj, extendRooted]
    exact towerQ_extend_eq b
  have heq : R.add X (R.mul (b.conj X) q) =
      R.mul (R.add R.one q) u := T.plusFactor_eq X
  have hfixu : b.conj u = u := T.plusFactor_fixed X
  have haq : R.mul a q = R.neg R.one := towerAQ_eq_neg_one b
  rw [hq']
  change QuadExt.mul
    (QuadExt.add (QuadExt.one (r := R) (a := a))
      (QuadExt.neg (⟨R.zero, q⟩ : QuadExt R a)))
    (⟨u, z⟩ : QuadExt R a) = v'
  apply QuadExt.ext
  · dsimp only [QuadExt.mul, QuadExt.add, QuadExt.neg, QuadExt.one]
    rw [CRing.neg_zero R, R.add_zero, CRing.zero_add R]
    rw [cring_mul_neg_left R q z, CRing.neg_mul R a,
      ← R.mul_assoc a q z, haq, cring_mul_neg_left R R.one z,
      cring_neg_neg R, CRing.one_mul R]
    rw [CRing.one_mul R]
    change R.add u z = X
    dsimp [z]
    grind [R.add_assoc, R.add_comm, CRing.add_left_comm R,
      R.add_neg, R.add_zero, CRing.zero_add R]
  · dsimp only [QuadExt.mul, QuadExt.add, QuadExt.neg, QuadExt.one]
    rw [CRing.neg_zero R, R.add_zero, CRing.zero_add R]
    rw [cring_mul_neg_left R q u, CRing.one_mul R]
    have hz1 : R.add z (R.neg (R.mul q u)) =
        R.add X (R.neg (R.mul (R.add R.one q) u)) := by
      dsimp [z]
      have huqu : R.mul (R.add R.one q) u = R.add u (R.mul q u) := by
        rw [cring_add_mul R, CRing.one_mul R]
      rw [huqu]
      grind [R.add_assoc, R.add_comm, CRing.add_left_comm R,
        CRing.neg_add R, R.add_neg, R.add_zero, CRing.zero_add R]
    have hgrp : R.add X (R.neg (R.add X (R.mul (b.conj X) q))) =
        R.neg (R.mul (b.conj X) q) := by
      grind [R.add_assoc, R.add_comm, CRing.add_left_comm R,
        CRing.neg_add R, R.add_neg, R.add_zero, CRing.zero_add R]
    calc
      R.add z (R.neg (R.mul q u)) =
          R.add X (R.neg (R.mul (R.add R.one q) u)) := hz1
      _ = R.add X (R.neg (R.add X (R.mul (b.conj X) q))) := by
          rw [← heq]
      _ = R.neg (R.mul (b.conj X) q) := hgrp
      _ = Y := hYrel.symm


theorem successorPlusV_twisted (T : TowerRealBridge b)
    (X Y : b.rc.ring.R) :
    let R := b.rc.ring
    let a := b.rc.root
    let U := R.add (T.plusFactor X) (T.plusFactor Y)
    Twisted b (R.add (R.add U (R.neg X)) (b.conj (R.mul Y a))) := by
  intro R a
  let q := ringPow R a (b.rc.n - 1)
  let U1 := T.plusFactor X
  let U2 := T.plusFactor Y
  let U := R.add U1 U2
  let V := R.add (R.add U (R.neg X)) (b.conj (R.mul Y a))
  have hU1f : b.conj U1 = U1 := T.plusFactor_fixed X
  have hU2f : b.conj U2 = U2 := T.plusFactor_fixed Y
  have hU1e : R.add X (R.mul (b.conj X) q) = R.mul (R.add R.one q) U1 :=
    T.plusFactor_eq X
  have hU2e : R.add Y (R.mul (b.conj Y) q) = R.mul (R.add R.one q) U2 :=
    T.plusFactor_eq Y
  have hUf : b.conj U = U := by
    dsimp [U]
    rw [b.isConj.conj_add, hU1f, hU2f]
  have hconj_a : b.conj a = R.neg q := conj_root_eq_neg_q b
  have hYconj : b.conj (R.mul Y a) = R.neg (R.mul (b.conj Y) q) := by
    rw [b.isConj.conj_mul, hconj_a, CRing.neg_mul R]
  have hUsum : R.mul (R.add R.one q) U =
      R.add (R.add X (R.mul (b.conj X) q))
        (R.add Y (R.mul (b.conj Y) q)) := by
    dsimp [U, U1, U2]
    rw [R.mul_add, ← hU1e, ← hU2e]
  have hUexpandR : R.add U (R.mul U q) =
      R.add (R.add X (R.mul (b.conj X) q))
        (R.add Y (R.mul (b.conj Y) q)) := by
    have h := hUsum
    rw [cring_add_mul R, CRing.one_mul R] at h
    rw [← h, R.mul_comm q U]
  have hVconj : b.conj V =
      R.add (R.add U (R.neg (b.conj X))) (R.mul Y a) := by
    dsimp [V]
    rw [b.isConj.conj_add, b.isConj.conj_add, b.isConj.conj_neg,
      hUf, b.isConj.conj_conj]
  have hVq : R.mul (b.conj V) q =
      R.add (R.add (R.mul U q) (R.neg (R.mul (b.conj X) q)))
        (R.mul (R.mul Y a) q) := by
    rw [hVconj, cring_add_mul R, cring_add_mul R,
      cring_mul_neg_left R (b.conj X) q]
  have hYaq : R.mul (R.mul Y a) q = R.neg Y := by
    rw [R.mul_assoc, towerAQ_eq_neg_one b, CRing.neg_mul R, R.mul_one]
  have hzero : R.add V (R.mul (b.conj V) q) = R.zero := by
    rw [hVq]
    dsimp [V]
    rw [hYconj, hYaq]
    exact cring_sum_sub_eq_zero R hUexpandR
  exact cring_eq_neg_of_add_eq_zero R hzero

def successorPlusFactor (T : TowerRealBridge b)
    (v : (extendRootedConj b).rc.ring.R) :
    (extendRootedConj b).rc.ring.R :=
  let v' : QuadExt b.rc.ring b.rc.root := v
  let U := b.rc.ring.add (T.plusFactor v'.re) (T.plusFactor v'.im)
  let V := b.rc.ring.add (b.rc.ring.add U (b.rc.ring.neg v'.re))
    (b.conj (b.rc.ring.mul v'.im b.rc.root))
  (⟨U, V⟩ : QuadExt b.rc.ring b.rc.root)

theorem successorPlusFactor_fixed (T : TowerRealBridge b)
    (v : (extendRootedConj b).rc.ring.R) :
    (extendRootedConj b).conj (successorPlusFactor T v) =
      successorPlusFactor T v := by
  let R := b.rc.ring
  let a := b.rc.root
  let v' : QuadExt R a := v
  let U := R.add (T.plusFactor v'.re) (T.plusFactor v'.im)
  let V := R.add (R.add U (R.neg v'.re))
    (b.conj (R.mul v'.im a))
  have hUf : b.conj U = U := by
    dsimp [U]
    rw [b.isConj.conj_add, T.plusFactor_fixed, T.plusFactor_fixed]
  have hVtw : Twisted b V :=
    successorPlusV_twisted T v'.re v'.im
  have hVt : V = R.neg (R.mul (b.conj V) (ringPow R a (b.rc.n - 1))) := hVtw
  change (extendRootedConj b).conj (⟨U, V⟩ : QuadExt R a) =
    (⟨U, V⟩ : QuadExt R a)
  apply QuadExt.ext
  · change b.conj U = U
    exact hUf
  · change R.neg (R.mul (b.conj V) (ringPow R a (b.rc.n - 1))) = V
    exact hVt.symm

theorem successorPlusFactor_eq (T : TowerRealBridge b)
    (v : (extendRootedConj b).rc.ring.R) :
    let R' := (extendRootedConj b).rc.ring
    let q' := ringPow R' (extendRootedConj b).rc.root
      ((extendRootedConj b).rc.n - 1)
    R'.add v (R'.mul ((extendRootedConj b).conj v) q') =
      R'.mul (R'.add R'.one q') (successorPlusFactor T v) := by
  intro R' q'
  let R := b.rc.ring
  let a := b.rc.root
  let q := ringPow R a (b.rc.n - 1)
  let v' : QuadExt R a := v
  let X := v'.re
  let Y := v'.im
  let U1 := T.plusFactor X
  let U2 := T.plusFactor Y
  let U := R.add U1 U2
  let V := R.add (R.add U (R.neg X)) (b.conj (R.mul Y a))
  have hU1f : b.conj U1 = U1 := T.plusFactor_fixed X
  have hU2f : b.conj U2 = U2 := T.plusFactor_fixed Y
  have hU1e : R.add X (R.mul (b.conj X) q) = R.mul (R.add R.one q) U1 :=
    T.plusFactor_eq X
  have hU2e : R.add Y (R.mul (b.conj Y) q) = R.mul (R.add R.one q) U2 :=
    T.plusFactor_eq Y
  have hUf : b.conj U = U := by
    dsimp [U]
    rw [b.isConj.conj_add, hU1f, hU2f]
  have hconj_a : b.conj a = R.neg q := conj_root_eq_neg_q b
  have hYconj : b.conj (R.mul Y a) = R.neg (R.mul (b.conj Y) q) := by
    rw [b.isConj.conj_mul, hconj_a, CRing.neg_mul R]
  have hUsum : R.mul (R.add R.one q) U =
      R.add (R.add X (R.mul (b.conj X) q))
        (R.add Y (R.mul (b.conj Y) q)) := by
    dsimp [U, U1, U2]
    rw [R.mul_add, ← hU1e, ← hU2e]
  have hUexpandR : R.add U (R.mul U q) =
      R.add (R.add X (R.mul (b.conj X) q))
        (R.add Y (R.mul (b.conj Y) q)) := by
    have h := hUsum
    rw [cring_add_mul R, CRing.one_mul R] at h
    rw [← h, R.mul_comm q U]
  have hVtw : Twisted b V := successorPlusV_twisted T X Y
  have hVt : V = R.neg (R.mul (b.conj V) q) := hVtw
  have hq2 : R.mul a (R.mul q q) = R.neg q := by
    have hroot : R.mul a (R.mul q q) = b.conj a := root_eq_conj_a_q_q b
    rw [hroot, hconj_a]
  have hterm : R.mul a (R.mul (R.neg (R.mul (b.conj Y) q)) q) =
      R.mul (b.conj Y) q := by
    rw [cring_mul_neg_left R (R.mul (b.conj Y) q) q, CRing.neg_mul R a]
    have hinner : R.mul a (R.mul (R.mul (b.conj Y) q) q) =
        R.neg (R.mul (b.conj Y) q) := by
      rw [R.mul_assoc (b.conj Y) q q,
        ← R.mul_assoc a (b.conj Y) (R.mul q q),
        R.mul_comm a (b.conj Y), R.mul_assoc (b.conj Y) a (R.mul q q),
        hq2, CRing.neg_mul R (b.conj Y) q]
    rw [hinner, cring_neg_neg R]
  have hVeq : V = R.add (R.add U (R.neg X))
      (R.neg (R.mul (b.conj Y) q)) := by
    dsimp [V]
    rw [hYconj]
  have hq' : q' = (⟨R.zero, q⟩ : QuadExt R a) := by
    dsimp [q', R', q, extendRootedConj, extendRooted]
    exact towerQ_extend_eq b
  rw [hq']
  change QuadExt.add (⟨X, Y⟩ : QuadExt R a)
    (QuadExt.mul ((extendRootedConj b).conj (⟨X, Y⟩ : QuadExt R a))
      (⟨R.zero, q⟩ : QuadExt R a)) =
    QuadExt.mul
      (QuadExt.add (QuadExt.one (r := R) (a := a))
        (⟨R.zero, q⟩ : QuadExt R a))
      (⟨U, V⟩ : QuadExt R a)
  apply QuadExt.ext
  · dsimp only [extendRootedConj, extendRooted, extConj, quadCRing,
      QuadExt.add, QuadExt.mul, QuadExt.neg, QuadExt.one]
    rw [R.mul_zero, CRing.zero_add R]
    rw [R.add_zero, CRing.zero_add R, CRing.one_mul R]
    rw [hterm]
    rw [← R.mul_assoc a q V, towerAQ_eq_neg_one b,
      cring_mul_neg_left R R.one V, CRing.one_mul R]
    rw [hVeq]
    rw [CRing.neg_add R, CRing.neg_add R, cring_neg_neg R, cring_neg_neg R]
    exact (cring_add_cancel_perm R U X (R.mul (b.conj Y) q)).symm
  · dsimp only [extendRootedConj, extendRooted, extConj, quadCRing,
      QuadExt.add, QuadExt.mul, QuadExt.neg, QuadExt.one]
    rw [R.mul_zero, CRing.zero_add R]
    rw [R.add_zero, R.add_zero, CRing.one_mul R]
    rw [hVeq, R.mul_comm q U]
    exact (cring_sub_add_eq R hUexpandR).symm


theorem successorCancel_plus (T : TowerRealBridge b)
    (u : (extendRootedConj b).rc.ring.R)
    (hfix : (extendRootedConj b).conj u = u) :
    let R' := (extendRootedConj b).rc.ring
    let q' := ringPow R' (extendRootedConj b).rc.root
      ((extendRootedConj b).rc.n - 1)
    R'.mul (R'.add R'.one q') u = R'.zero → u = R'.zero := by
  intro R' q' hzero
  let R := b.rc.ring
  let a := b.rc.root
  let q := ringPow R a (b.rc.n - 1)
  let u' : QuadExt R a := u
  let X := u'.re
  let Y := u'.im
  have hX : b.conj X = X := extend_fixed_re b u' hfix
  have hYtw : Twisted b Y := extend_fixed_im_twisted b u' hfix
  have hq' : q' = (⟨R.zero, q⟩ : QuadExt R a) := by
    dsimp [q', R', q, extendRootedConj, extendRooted]
    exact towerQ_extend_eq b
  have hz : QuadExt.mul
      (QuadExt.add (QuadExt.one (r := R) (a := a))
        (⟨R.zero, q⟩ : QuadExt R a)) u' = QuadExt.zero := by
    rw [hq'] at hzero
    exact hzero
  have hre := congrArg QuadExt.re hz
  have him := congrArg QuadExt.im hz
  dsimp [QuadExt.mul, QuadExt.add, QuadExt.one, QuadExt.zero, u'] at hre him
  rw [R.add_zero, CRing.zero_add R] at hre him
  have haq : R.mul a q = R.neg R.one := towerAQ_eq_neg_one b
  rw [CRing.one_mul R, ← R.mul_assoc a q Y, haq,
    cring_mul_neg_left R R.one Y, CRing.one_mul R] at hre
  change R.add X (R.neg Y) = R.zero at hre
  change R.add (R.mul R.one Y) (R.mul q X) = R.zero at him
  rw [CRing.one_mul R] at him
  have hXY : X = Y := by
    have h := cring_eq_neg_of_add_eq_zero R hre
    rw [cring_neg_neg R Y] at h
    exact h
  have hplusX : R.mul (R.add R.one q) X = R.zero := by
    rw [cring_add_mul R, CRing.one_mul R]
    rw [← hXY] at him
    exact him
  have hX0 : X = R.zero := T.cancel_plus X hX hplusX
  have hY0 : Y = R.zero := by rw [← hXY, hX0]
  have hwfixed : b.conj (T.factor Y) = T.factor Y := T.factor_fixed Y hYtw
  have hYeq : R.mul (R.add R.one (R.neg q)) (T.factor Y) = Y :=
    T.factor_eq Y hYtw
  have hw0 : T.factor Y = R.zero := by
    apply T.cancel_minus (T.factor Y) hwfixed
    rw [hYeq, hY0]
  have hX0' : u'.re = R.zero := hX0
  have hY0' : u'.im = R.zero := hY0
  have hu' : u' = (QuadExt.zero : QuadExt R a) := by
    apply QuadExt.ext
    · exact hX0'
    · exact hY0'
  exact hu'

theorem successorCancel_minus (T : TowerRealBridge b)
    (u : (extendRootedConj b).rc.ring.R)
    (hfix : (extendRootedConj b).conj u = u) :
    let R' := (extendRootedConj b).rc.ring
    let q' := ringPow R' (extendRootedConj b).rc.root
      ((extendRootedConj b).rc.n - 1)
    R'.mul (R'.add R'.one (R'.neg q')) u = R'.zero → u = R'.zero := by
  intro R' q' hzero
  let R := b.rc.ring
  let a := b.rc.root
  let q := ringPow R a (b.rc.n - 1)
  let u' : QuadExt R a := u
  let X := u'.re
  let Y := u'.im
  have hX : b.conj X = X := extend_fixed_re b u' hfix
  have hYtw : Twisted b Y := extend_fixed_im_twisted b u' hfix
  have hq' : q' = (⟨R.zero, q⟩ : QuadExt R a) := by
    dsimp [q', R', q, extendRootedConj, extendRooted]
    exact towerQ_extend_eq b
  have hz : QuadExt.mul
      (QuadExt.add (QuadExt.one (r := R) (a := a))
        (QuadExt.neg (⟨R.zero, q⟩ : QuadExt R a))) u' =
        QuadExt.zero := by
    rw [hq'] at hzero
    exact hzero
  have hre := congrArg QuadExt.re hz
  have him := congrArg QuadExt.im hz
  dsimp [QuadExt.mul, QuadExt.add, QuadExt.neg, QuadExt.one, QuadExt.zero,
    u'] at hre him
  rw [CRing.neg_zero R, R.add_zero, CRing.zero_add R] at hre him
  have haq : R.mul a q = R.neg R.one := towerAQ_eq_neg_one b
  rw [CRing.one_mul R, cring_mul_neg_left R q Y, CRing.neg_mul R a,
    ← R.mul_assoc a q Y, haq, cring_mul_neg_left R R.one Y,
    cring_neg_neg R, CRing.one_mul R] at hre
  change R.add X Y = R.zero at hre
  change R.add (R.mul R.one Y) (R.mul (R.neg q) X) = R.zero at him
  rw [CRing.one_mul R, cring_mul_neg_left R q X] at him
  change R.add Y (R.neg (R.mul q X)) = R.zero at him
  have hYX : Y = R.neg X := by
    have hcomm : R.add Y X = R.zero := by
      rw [R.add_comm]
      exact hre
    exact cring_eq_neg_of_add_eq_zero R hcomm
  have hplusXneg : R.mul (R.add R.one q) X = R.zero := by
    rw [hYX] at him
    have hpos : R.add X (R.mul q X) = R.zero := by
      have hneg := congrArg R.neg him
      rw [R.neg_zero, CRing.neg_add R, cring_neg_neg R, cring_neg_neg R] at hneg
      exact hneg
    rw [cring_add_mul R, CRing.one_mul R]
    exact hpos
  have hX0 : X = R.zero := T.cancel_plus X hX hplusXneg
  have hY0 : Y = R.zero := by rw [hYX, hX0, R.neg_zero]
  have hwfixed : b.conj (T.factor Y) = T.factor Y := T.factor_fixed Y hYtw
  have hYeq : R.mul (R.add R.one (R.neg q)) (T.factor Y) = Y :=
    T.factor_eq Y hYtw
  have hw0 : T.factor Y = R.zero := by
    apply T.cancel_minus (T.factor Y) hwfixed
    rw [hYeq, hY0]
  have hX0' : u'.re = R.zero := hX0
  have hY0' : u'.im = R.zero := hY0
  have hu' : u' = (QuadExt.zero : QuadExt R a) := by
    apply QuadExt.ext
    · exact hX0'
    · exact hY0'
  exact hu'


def successorS (T : TowerRealBridge b) : (successorField T).ring.R :=
  let F := T.field
  let A := bridgeRadicand T
  (⟨F.ring.zero, F.ring.one⟩ : QuadExt F.ring A)

theorem successor_two_add_S (T : TowerRealBridge b) :
    let F := T.field
    let A := bridgeRadicand T
    QuadExt.add (QuadExt.ofInt (r := F.ring) (a := A) 2) (successorS T) =
      (⟨F.ring.ofInt 2, F.ring.one⟩ : QuadExt F.ring A) := by
  intro F A
  apply QuadExt.ext
  · dsimp [successorS, QuadExt.add, QuadExt.ofInt, QuadExt.zero]
    rw [F.ring.add_zero]
  · dsimp [successorS, QuadExt.add, QuadExt.ofInt, QuadExt.zero]
    rw [CRing.zero_add F.ring]

theorem successor_two_sub_S (T : TowerRealBridge b) :
    let F := T.field
    let A := bridgeRadicand T
    QuadExt.add (QuadExt.ofInt (r := F.ring) (a := A) 2)
        (QuadExt.neg (successorS T)) =
      (⟨F.ring.ofInt 2, F.ring.neg F.ring.one⟩ : QuadExt F.ring A) := by
  intro F A
  apply QuadExt.ext
  · dsimp [successorS, QuadExt.add, QuadExt.neg, QuadExt.ofInt, QuadExt.zero]
    rw [CRing.neg_zero F.ring, F.ring.add_zero]
  · dsimp [successorS, QuadExt.add, QuadExt.neg, QuadExt.ofInt, QuadExt.zero]
    rw [CRing.zero_add F.ring]

theorem successorVal_rootSum (T : TowerRealBridge b) :
    successorVal T ⟨(extendRootedConj b).rc.ring.add
        (extendRootedConj b).rc.root
        ((extendRootedConj b).conj (extendRootedConj b).rc.root),
      conj_rootSum_fixed (extendRootedConj b)⟩ =
      successorS T := by
  let R := b.rc.ring
  let a := b.rc.root
  let q := ringPow R a (b.rc.n - 1)
  let x : {u : (extendRootedConj b).rc.ring.R //
      (extendRootedConj b).conj u = u} :=
    ⟨(extendRootedConj b).rc.ring.add (extendRootedConj b).rc.root
        ((extendRootedConj b).conj (extendRootedConj b).rc.root),
      conj_rootSum_fixed (extendRootedConj b)⟩
  change successorVal T x = successorS T
  have hxval : (x.1 : QuadExt R a) =
      (⟨R.zero, R.add R.one (R.neg q)⟩ : QuadExt R a) := by
    have hts := towerStepS_eq b
    -- x.1 is root + conj root = towerStepS b
    have hx : x.1 = towerStepS b := by
      have htmp : towerStepS b = QuadExt.add (towerRootT b) (extConj b (towerRootT b)) := hts
      -- both sides definitionally same
      exact htmp.symm
    rw [hx]
    rfl
  apply QuadExt.ext
  · change (successorVal T x).re = T.field.ring.zero
    rw [successorVal_re]
    have hfixX : b.conj ((x.1 : QuadExt R a).re) = (x.1 : QuadExt R a).re :=
      extend_fixed_re b (x.1 : QuadExt R a) x.2
    have hxre : (x.1 : QuadExt R a).re = R.zero := by
      rw [hxval]
    have hsub : (⟨(x.1 : QuadExt R a).re, hfixX⟩ :
        {u : R.R // b.conj u = u}) =
        ⟨R.zero, b.isConj.conj_zero⟩ := by
      apply Subtype.ext
      exact hxre
    rw [hsub]
    exact T.val_zero
  · change (successorVal T x).im = T.field.ring.one
    rw [successorVal_im]
    have hYtw : Twisted b ((x.1 : QuadExt R a).im) :=
      extend_fixed_im_twisted b (x.1 : QuadExt R a) x.2
    have hb : (x.1 : QuadExt R a).im = R.mul (R.add R.one (R.neg q)) R.one := by
      rw [hxval]
      rw [R.mul_one]
    have hfac : T.factor ((x.1 : QuadExt R a).im) = R.one := by
      rw [hb]
      exact TowerRealBridge.factor_oneMinusQ_fixed T b.isConj.conj_one
    have hsub : (⟨T.factor ((x.1 : QuadExt R a).im),
        T.factor_fixed _ hYtw⟩ : {u : R.R // b.conj u = u}) =
        ⟨R.one, b.isConj.conj_one⟩ := by
      apply Subtype.ext
      exact hfac
    rw [hsub]
    exact T.val_one

theorem successor_radicand_pos (T : TowerRealBridge b) :
    LinearOrderedField.lt (successorField T) (successorField T).ring.zero
      ((successorField T).ring.add ((successorField T).ring.ofInt 2)
        (successorS T)) := by
  let F := T.field
  let A := bridgeRadicand T
  let E := successorField T
  let x : QuadExt F.ring A :=
    (⟨F.ring.ofInt 2, F.ring.one⟩ : QuadExt F.ring A)
  have hxeq : E.ring.add (E.ring.ofInt 2) (successorS T) = x := by
    change QuadExt.add (QuadExt.ofInt (r := F.ring) (a := A) 2)
      (successorS T) = x
    exact successor_two_add_S T
  have hnorm : QuadOFG.norm (F := F) (a := A) x =
      F.ring.add (F.ring.ofInt 2) (F.ring.neg T.s) := by
    dsimp [x]
    simpa [A, bridgeRadicand] using norm_two_plus F T.s
  rw [hxeq]
  constructor
  · change QuadOFG.le (F := F) (a := A)
      (QuadExt.zero : QuadExt F.ring A) x
    have he : QuadExt.add x (QuadExt.neg (QuadExt.zero : QuadExt F.ring A)) = x := by
      apply QuadExt.ext <;> dsimp [QuadExt.add, QuadExt.neg, QuadExt.zero]
      · rw [CRing.neg_zero F.ring, F.ring.add_zero]
      · rw [CRing.neg_zero F.ring, F.ring.add_zero]
    change QuadOFG.nonneg (F := F) (a := A)
      (QuadExt.add x (QuadExt.neg (QuadExt.zero : QuadExt F.ring A)))
    rw [he]
    apply (QuadOFG.nonneg_iff_sign T.radicand_pos T.plus_nonsquare x).mpr
    left
    constructor
    · change LinearOrderedField.lt F F.ring.zero
        (QuadOFG.norm (F := F) (a := A) x)
      rw [hnorm]
      exact T.minus_radicand_pos
    · exact lf_two_pos F
  · intro hzeroEq
    have him := congrArg QuadExt.im hzeroEq
    dsimp [x, QuadExt.zero] at him
    exact F.zero_ne_one him

theorem successor_minus_radicand_pos (T : TowerRealBridge b) :
    LinearOrderedField.lt (successorField T) (successorField T).ring.zero
      ((successorField T).ring.add ((successorField T).ring.ofInt 2)
        ((successorField T).ring.neg (successorS T))) := by
  let F := T.field
  let A := bridgeRadicand T
  let E := successorField T
  let x : QuadExt F.ring A :=
    (⟨F.ring.ofInt 2, F.ring.neg F.ring.one⟩ : QuadExt F.ring A)
  have hxeq : E.ring.add (E.ring.ofInt 2) (E.ring.neg (successorS T)) = x := by
    change QuadExt.add (QuadExt.ofInt (r := F.ring) (a := A) 2)
      (QuadExt.neg (successorS T)) = x
    exact successor_two_sub_S T
  have hnorm : QuadOFG.norm (F := F) (a := A) x =
      F.ring.add (F.ring.ofInt 2) (F.ring.neg T.s) := by
    dsimp [x]
    simpa [A, bridgeRadicand] using norm_two_minus F T.s
  rw [hxeq]
  constructor
  · change QuadOFG.le (F := F) (a := A)
      (QuadExt.zero : QuadExt F.ring A) x
    have he : QuadExt.add x (QuadExt.neg (QuadExt.zero : QuadExt F.ring A)) = x := by
      apply QuadExt.ext <;> dsimp [QuadExt.add, QuadExt.neg, QuadExt.zero]
      · rw [CRing.neg_zero F.ring, F.ring.add_zero]
      · rw [CRing.neg_zero F.ring, F.ring.add_zero]
    change QuadOFG.nonneg (F := F) (a := A)
      (QuadExt.add x (QuadExt.neg (QuadExt.zero : QuadExt F.ring A)))
    rw [he]
    apply (QuadOFG.nonneg_iff_sign T.radicand_pos T.plus_nonsquare x).mpr
    left
    constructor
    · change LinearOrderedField.lt F F.ring.zero
        (QuadOFG.norm (F := F) (a := A) x)
      rw [hnorm]
      exact T.minus_radicand_pos
    · exact lf_two_pos F
  · intro hzeroEq
    have him := congrArg QuadExt.im hzeroEq
    dsimp [x, QuadExt.zero] at him
    change F.ring.zero = F.ring.neg F.ring.one at him
    have h0 : F.ring.zero = F.ring.neg F.ring.one := him
    have hneg := congrArg F.ring.neg h0
    rw [CRing.neg_zero F.ring, cring_neg_neg F.ring F.ring.one] at hneg
    exact F.zero_ne_one hneg

theorem successor_plus_nonsquare (T : TowerRealBridge b) :
    ∀ t : (successorField T).ring.R,
      (successorField T).ring.mul t t ≠
        (successorField T).ring.add ((successorField T).ring.ofInt 2)
          (successorS T) := by
  let F := T.field
  let A := bridgeRadicand T
  let E := successorField T
  let x : QuadExt F.ring A :=
    (⟨F.ring.ofInt 2, F.ring.one⟩ : QuadExt F.ring A)
  have hxeq : E.ring.add (E.ring.ofInt 2) (successorS T) = x :=
    successor_two_add_S T
  have hnorm : QuadOFG.norm (F := F) (a := A) x =
      F.ring.add (F.ring.ofInt 2) (F.ring.neg T.s) := by
    dsimp [x]
    simpa [A, bridgeRadicand] using norm_two_plus F T.s
  intro t ht
  rw [hxeq] at ht
  change QuadExt.mul t t = x at ht
  have hn := congrArg (QuadOFG.norm (F := F) (a := A)) ht
  have hmul := QuadOFG.norm_mul_generic (F := F) (a := A) (x := t) (y := t)
  have heq : F.ring.mul (QuadOFG.norm (F := F) (a := A) t)
      (QuadOFG.norm (F := F) (a := A) t) =
      F.ring.add (F.ring.ofInt 2) (F.ring.neg T.s) :=
    hmul.symm.trans (hn.trans hnorm)
  exact T.minus_nonsquare (QuadOFG.norm (F := F) (a := A) t) heq

theorem successor_minus_nonsquare (T : TowerRealBridge b) :
    ∀ t : (successorField T).ring.R,
      (successorField T).ring.mul t t ≠
        (successorField T).ring.add ((successorField T).ring.ofInt 2)
          ((successorField T).ring.neg (successorS T)) := by
  let F := T.field
  let A := bridgeRadicand T
  let E := successorField T
  let x : QuadExt F.ring A :=
    (⟨F.ring.ofInt 2, F.ring.neg F.ring.one⟩ : QuadExt F.ring A)
  have hxeq : E.ring.add (E.ring.ofInt 2) (E.ring.neg (successorS T)) = x :=
    successor_two_sub_S T
  have hnorm : QuadOFG.norm (F := F) (a := A) x =
      F.ring.add (F.ring.ofInt 2) (F.ring.neg T.s) := by
    dsimp [x]
    simpa [A, bridgeRadicand] using norm_two_minus F T.s
  intro t ht
  rw [hxeq] at ht
  change QuadExt.mul t t = x at ht
  have hn := congrArg (QuadOFG.norm (F := F) (a := A)) ht
  have hmul := QuadOFG.norm_mul_generic (F := F) (a := A) (x := t) (y := t)
  have heq : F.ring.mul (QuadOFG.norm (F := F) (a := A) t)
      (QuadOFG.norm (F := F) (a := A) t) =
      F.ring.add (F.ring.ofInt 2) (F.ring.neg T.s) :=
    hmul.symm.trans (hn.trans hnorm)
  exact T.minus_nonsquare (QuadOFG.norm (F := F) (a := A) t) heq


def successorBridge (T : TowerRealBridge b) :
    TowerRealBridge (extendRootedConj b) where
  field := successorField T
  val := successorVal T
  val_zero := successorVal_zero T
  val_one := successorVal_one T
  val_add := successorVal_add T
  val_mul := successorVal_mul T
  val_ofInt := successorVal_ofInt T
  s := successorS T
  s_eq := (successorVal_rootSum T).symm
  radicand_pos := successor_radicand_pos T
  minus_radicand_pos := successor_minus_radicand_pos T
  plus_nonsquare := successor_plus_nonsquare T
  minus_nonsquare := successor_minus_nonsquare T
  factor := successorFactor T
  factor_fixed := fun y _ => successorFactor_fixed T y
  factor_eq := fun y hy => successorFactor_eq T y hy
  plusFactor := successorPlusFactor T
  plusFactor_fixed := successorPlusFactor_fixed T
  plusFactor_eq := successorPlusFactor_eq T
  cancel_plus := successorCancel_plus T
  cancel_minus := successorCancel_minus T


def baseBridgeFactor (v : Cpx) : Cpx := (⟨v.re, 0⟩ : Cpx)

def baseBridgePlusFactor (v : Cpx) : Cpx :=
  (⟨v.re + v.im, 0⟩ : Cpx)

def baseBridgeVal (x : {x : Cpx // cpxConj x = x}) : Rat :=
  (x.1.re : Rat)

theorem baseTwisted_relation (v : Cpx)
    (hv : Twisted rootedBaseConj v) : v.im = -v.re := by
  have hv' : v = Cpx.neg (Cpx.mul (cpxConj v) (⟨0, 1⟩ : Cpx)) := by
    simpa [Twisted, rootedBaseConj, rootedBase, cpxCRing, ringPow,
      cpxConj, Cpx.mul, Cpx.neg, Cpx.add, Cpx.one, Cpx.zero] using hv
  have h := congrArg Cpx.im hv'
  dsimp [cpxConj, Cpx.mul, Cpx.neg] at h
  omega

theorem baseBridgeFactor_fixed (v : Cpx) (_hv : Twisted rootedBaseConj v) :
    cpxConj (baseBridgeFactor v) = baseBridgeFactor v := by
  apply Cpx.ext <;> dsimp [baseBridgeFactor, cpxConj]

theorem baseBridgeFactor_eq (v : Cpx) (hv : Twisted rootedBaseConj v) :
    let R := rootedBaseConj.rc.ring
    let q := ringPow R rootedBaseConj.rc.root (rootedBaseConj.rc.n - 1)
    R.mul (R.add R.one (R.neg q)) (baseBridgeFactor v) = v := by
  intro R q
  have hq : q = (⟨0, 1⟩ : Cpx) := by
    dsimp [q, R, rootedBaseConj, rootedBase, cpxCRing]
    rw [ringPow_one_eq]
  rw [hq]
  have hrel := baseTwisted_relation v hv
  apply Cpx.ext <;>
    dsimp [R, baseBridgeFactor, rootedBaseConj, rootedBase, cpxCRing,
      Cpx.mul, Cpx.add, Cpx.neg, Cpx.one] at hrel ⊢
  · omega
  · omega

theorem baseBridgePlusFactor_fixed (v : Cpx) :
    cpxConj (baseBridgePlusFactor v) = baseBridgePlusFactor v := by
  apply Cpx.ext <;> dsimp [baseBridgePlusFactor, cpxConj]

theorem baseBridgePlusFactor_eq (v : Cpx) :
    let R := rootedBaseConj.rc.ring
    let q := ringPow R rootedBaseConj.rc.root (rootedBaseConj.rc.n - 1)
    R.add v (R.mul (cpxConj v) q) =
      R.mul (R.add R.one q) (baseBridgePlusFactor v) := by
  intro R q
  have hq : q = (⟨0, 1⟩ : Cpx) := by
    dsimp [q, R, rootedBaseConj, rootedBase, cpxCRing]
    rw [ringPow_one_eq]
  rw [hq]
  apply Cpx.ext <;>
    dsimp [R, baseBridgePlusFactor, rootedBaseConj, rootedBase, cpxCRing,
      Cpx.mul, Cpx.add, Cpx.neg, Cpx.one, cpxConj]
  · omega
  · omega

theorem baseBridgeCancel_plus (u : Cpx) (hu : cpxConj u = u) :
    let R := rootedBaseConj.rc.ring
    let q := ringPow R rootedBaseConj.rc.root (rootedBaseConj.rc.n - 1)
    R.mul (R.add R.one q) u = R.zero → u = R.zero := by
  intro R q hzero
  have hq : q = (⟨0, 1⟩ : Cpx) := by
    dsimp [q, R, rootedBaseConj, rootedBase, cpxCRing]
    rw [ringPow_one_eq]
  rw [hq] at hzero
  have huim : u.im = 0 := cpx_fixed_im_zero u hu
  change u = (⟨0, 0⟩ : Cpx)
  apply Cpx.ext
  · try { change u.re = 0 }
    dsimp [R, rootedBaseConj, rootedBase, cpxCRing,
      Cpx.mul, Cpx.add, Cpx.one, Cpx.zero] at hzero
    have hre := congrArg Cpx.re hzero
    dsimp [Cpx.mul, Cpx.add, Cpx.one, Cpx.zero] at hre ⊢
    omega
  · try { change u.im = 0 }
    exact huim

theorem baseBridgeCancel_minus (u : Cpx) (hu : cpxConj u = u) :
    let R := rootedBaseConj.rc.ring
    let q := ringPow R rootedBaseConj.rc.root (rootedBaseConj.rc.n - 1)
    R.mul (R.add R.one (R.neg q)) u = R.zero → u = R.zero := by
  intro R q hzero
  have hq : q = (⟨0, 1⟩ : Cpx) := by
    dsimp [q, R, rootedBaseConj, rootedBase, cpxCRing]
    rw [ringPow_one_eq]
  rw [hq] at hzero
  have huim : u.im = 0 := cpx_fixed_im_zero u hu
  change u = (⟨0, 0⟩ : Cpx)
  apply Cpx.ext
  · try { change u.re = 0 }
    dsimp [R, rootedBaseConj, rootedBase, cpxCRing,
      Cpx.mul, Cpx.add, Cpx.neg, Cpx.one, Cpx.zero] at hzero
    have hre := congrArg Cpx.re hzero
    dsimp [Cpx.mul, Cpx.add, Cpx.neg, Cpx.one, Cpx.zero] at hre ⊢
    omega
  · try { change u.im = 0 }
    exact huim

theorem baseBridgeVal_zero :
    baseBridgeVal ⟨rootedBaseConj.rc.ring.zero,
      rootedBaseConj.isConj.conj_zero⟩ = ratLinearOrderedField.ring.zero := by
  dsimp [baseBridgeVal, rootedBaseConj, rootedBase, cpxCRing]
  rfl

theorem baseBridgeVal_one :
    baseBridgeVal ⟨rootedBaseConj.rc.ring.one,
      rootedBaseConj.isConj.conj_one⟩ = ratLinearOrderedField.ring.one := by
  dsimp [baseBridgeVal, rootedBaseConj, rootedBase, cpxCRing]
  rfl

theorem baseBridgeVal_add
    (x y : {x : rootedBaseConj.rc.ring.R // rootedBaseConj.conj x = x}) :
    baseBridgeVal ⟨rootedBaseConj.rc.ring.add x.1 y.1, by
      have hx : x.1.im = 0 := cpx_fixed_im_zero x.1 x.2
      have hy : y.1.im = 0 := cpx_fixed_im_zero y.1 y.2
      apply Cpx.ext <;>
        dsimp [rootedBaseConj, rootedBase, cpxCRing, cpxConj, Cpx.add] <;>
        omega⟩ =
      ratLinearOrderedField.ring.add (baseBridgeVal x) (baseBridgeVal y) := by
  change ((x.1.re + y.1.re : Int) : Rat) =
    (x.1.re : Rat) + (y.1.re : Rat)
  exact Rat.intCast_add x.1.re y.1.re

theorem baseBridgeVal_mul
    (x y : {x : rootedBaseConj.rc.ring.R // rootedBaseConj.conj x = x}) :
    baseBridgeVal ⟨rootedBaseConj.rc.ring.mul x.1 y.1, by
      have hx : x.1.im = 0 := cpx_fixed_im_zero x.1 x.2
      have hy : y.1.im = 0 := cpx_fixed_im_zero y.1 y.2
      apply Cpx.ext <;>
        dsimp [rootedBaseConj, rootedBase, cpxCRing, cpxConj, Cpx.mul] <;>
        rw [hx, hy] <;> omega⟩ =
      ratLinearOrderedField.ring.mul (baseBridgeVal x) (baseBridgeVal y) := by
  have hx : x.1.im = 0 := cpx_fixed_im_zero x.1 x.2
  have hy : y.1.im = 0 := cpx_fixed_im_zero y.1 y.2
  change ((x.1.re * y.1.re - x.1.im * y.1.im : Int) : Rat) =
    (x.1.re : Rat) * (y.1.re : Rat)
  rw [hx, hy]
  simp only [Int.mul_zero, Int.sub_zero]
  exact Rat.intCast_mul x.1.re y.1.re

theorem baseBridgeVal_ofInt (a : Int) :
    baseBridgeVal ⟨rootedBaseConj.rc.ring.ofInt a,
      rootedBaseConj.isConj.conj_ofInt a⟩ =
      ratLinearOrderedField.ring.ofInt a := by
  change (a : Rat) = (a : Rat)
  rfl

theorem baseBridge_s_eq :
    (0 : Rat) = baseBridgeVal ⟨rootedBaseConj.rc.ring.add
        rootedBaseConj.rc.root
        (rootedBaseConj.conj rootedBaseConj.rc.root),
      conj_rootSum_fixed rootedBaseConj⟩ := by
  dsimp [baseBridgeVal, rootedBaseConj, rootedBase, cpxCRing,
    Cpx.add, Cpx.neg, cpxConj]

theorem baseBridge_radicand_pos :
    LinearOrderedField.lt ratLinearOrderedField ratLinearOrderedField.ring.zero
      (ratLinearOrderedField.ring.add (ratLinearOrderedField.ring.ofInt 2)
        ratLinearOrderedField.ring.zero) := by
  have h := lf_two_pos ratLinearOrderedField
  rw [ratLinearOrderedField.ring.add_zero]
  exact h

theorem baseBridge_minus_radicand_pos :
    LinearOrderedField.lt ratLinearOrderedField ratLinearOrderedField.ring.zero
      (ratLinearOrderedField.ring.add (ratLinearOrderedField.ring.ofInt 2)
        (ratLinearOrderedField.ring.neg ratLinearOrderedField.ring.zero)) := by
  have h := lf_two_pos ratLinearOrderedField
  rw [CRing.neg_zero ratLinearOrderedField.ring, ratLinearOrderedField.ring.add_zero]
  exact h

theorem baseBridge_plus_nonsquare :
    ∀ t : ratLinearOrderedField.ring.R,
      ratLinearOrderedField.ring.mul t t ≠
        ratLinearOrderedField.ring.add
          (ratLinearOrderedField.ring.ofInt 2) ratLinearOrderedField.ring.zero := by
  intro t ht
  rw [ratLinearOrderedField.ring.add_zero] at ht
  change Rat at t
  have ht' : t * t = 2 := by
    simpa [ratLinearOrderedField, ratOrderedField, ratCRing] using ht
  exact rat_sqrt2_irrational t ht'

theorem baseBridge_minus_nonsquare :
    ∀ t : ratLinearOrderedField.ring.R,
      ratLinearOrderedField.ring.mul t t ≠
        ratLinearOrderedField.ring.add
          (ratLinearOrderedField.ring.ofInt 2)
          (ratLinearOrderedField.ring.neg ratLinearOrderedField.ring.zero) := by
  intro t ht
  rw [CRing.neg_zero ratLinearOrderedField.ring,
    ratLinearOrderedField.ring.add_zero] at ht
  change Rat at t
  have ht' : t * t = 2 := by
    simpa [ratLinearOrderedField, ratOrderedField, ratCRing] using ht
  exact rat_sqrt2_irrational t ht'

def baseBridge : TowerRealBridge rootedBaseConj where
  field := ratLinearOrderedField
  val := baseBridgeVal
  val_zero := baseBridgeVal_zero
  val_one := baseBridgeVal_one
  val_add := baseBridgeVal_add
  val_mul := baseBridgeVal_mul
  val_ofInt := baseBridgeVal_ofInt
  s := (0 : Rat)
  s_eq := baseBridge_s_eq
  radicand_pos := baseBridge_radicand_pos
  minus_radicand_pos := baseBridge_minus_radicand_pos
  plus_nonsquare := baseBridge_plus_nonsquare
  minus_nonsquare := baseBridge_minus_nonsquare
  factor := baseBridgeFactor
  factor_fixed := baseBridgeFactor_fixed
  factor_eq := baseBridgeFactor_eq
  plusFactor := baseBridgePlusFactor
  plusFactor_fixed := baseBridgePlusFactor_fixed
  plusFactor_eq := baseBridgePlusFactor_eq
  cancel_plus := baseBridgeCancel_plus
  cancel_minus := baseBridgeCancel_minus


def bridgeIterate : (n : Nat) → (b : RootedConj) →
    TowerRealBridge b → TowerRealBridge (iterateExtConj n b)
  | 0, _, T => T
  | n + 1, b, T =>
      bridgeIterate n (extendRootedConj b) (successorBridge T)

def rooted512Bridge : TowerRealBridge rooted512Conj :=
  bridgeIterate 8 rootedBaseConj baseBridge

def rooted1024Bridge : TowerRealBridge rooted1024Conj :=
  bridgeIterate 9 rootedBaseConj baseBridge

def TowerRealBridge.toRootRealModel (T : TowerRealBridge b) :
    RootRealModel b where
  field := T.field.toOrderedField
  val := T.val
  val_zero := T.val_zero
  val_one := T.val_one
  val_add := T.val_add
  val_mul := T.val_mul
  val_ofInt := T.val_ofInt

def rooted512RootRealModel : RootRealModel rooted512Conj :=
  rooted512Bridge.toRootRealModel

def rooted1024RootRealModel : RootRealModel rooted1024Conj :=
  rooted1024Bridge.toRootRealModel

end FixedPoint
