import FixedPoint.A1Bounds
import FixedPoint.DoubleC

namespace FixedPoint

theorem limbVal3_triple (a b c : Nat) :
    limbVal [a, b, c] = a + b * limbBase + c * limbBase ^ 2 := by
  dsimp [limbVal]
  rw [Nat.pow_two]
  simp only [Nat.add_zero, Nat.mul_zero, Nat.mul_add, Nat.mul_assoc]
  ac_rfl

theorem low3_value (X : Nat) (hX : X < limbBase ^ 3) :
    X % limbBase + ((X / limbBase) % limbBase) * limbBase +
      ((X / limbBase ^ 2) % limbBase) * limbBase ^ 2 = X := by
  have hsplit := splitLow96_value X
  have hlist : splitLow96 X =
      [X % limbBase, (X / limbBase) % limbBase,
        (X / limbBase ^ 2) % limbBase] := rfl
  rw [hlist, limbVal3_triple] at hsplit
  rw [Nat.mod_eq_of_lt hX] at hsplit
  exact hsplit

theorem fprInv_compiled_correction_flags {x : Int} {k : Nat} {d96 y : Int}
    (hxlo : pow2 64 ≤ x)
    (hk1 : 1 ≤ k) (hk31 : k ≤ 31)
    (hdrel : d96 = x * pow2 k)
    (hdlo : pow2 95 ≤ d96) (hdhi : d96 < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64)
    (hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d96 * y - pow2 158 ∧
      d96 * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107) :
    let X := Int.toNat x
    let D := Int.toNat (fprInvPre x k d96 y)
    let x0 := X % limbBase
    let x1 := (X / limbBase) % limbBase
    let x2 := (X / limbBase ^ 2) % limbBase
    let d0 := D % limbBase
    let d1 := (D / limbBase) % limbBase
    let d2 := (D / limbBase ^ 2) % limbBase
    let q := mul96Model x0 x1 x2 d0 d1 d2
    let xs := [x0, x1, x2, 0, 0, 0]
    let t := doubleLimbsC q
    let r := corrLoopAux 0 0 0 0 t xs corrConstLimbs
    (((r.up : Nat) : Int), ((r.dn : Nat) : Int)) =
      (corrUpFlag x (fprInvPre x k d96 y),
        corrDnFlag x (fprInvPre x k d96 y)) := by
  let X := Int.toNat x
  let D := Int.toNat (fprInvPre x k d96 y)
  let x0 := X % limbBase
  let x1 := (X / limbBase) % limbBase
  let x2 := (X / limbBase ^ 2) % limbBase
  let d0 := D % limbBase
  let d1 := (D / limbBase) % limbBase
  let d2 := (D / limbBase ^ 2) % limbBase
  let q := mul96Model x0 x1 x2 d0 d1 d2
  let xs := [x0, x1, x2, 0, 0, 0]
  have hb := fprInv_corrRange_bounds hxlo hk1 hk31 hdrel hdlo hdhi hy0 hy64 hE
  dsimp only at hb
  change 0 < X ∧ X < 2 ^ 95 ∧ 1 ≤ D ∧ D < 2 ^ 95 ∧
    2 * (X * D) + X < limbBase ^ 6 ∧ X ≤ 2 * (X * D) at hb
  obtain ⟨hXpos, hXhi, hDlo, hDhi, hsumlt, hsuble⟩ := hb
  have hB3 : limbBase ^ 3 = 2 ^ 96 := by decide
  have hXltB3 : X < limbBase ^ 3 := by rw [hB3]; omega
  have hDltB3 : D < limbBase ^ 3 := by rw [hB3]; omega
  have hXval : x0 + x1 * limbBase + x2 * limbBase ^ 2 = X := by
    dsimp [x0, x1, x2]
    exact low3_value X hXltB3
  have hDval : d0 + d1 * limbBase + d2 * limbBase ^ 2 = D := by
    dsimp [d0, d1, d2]
    exact low3_value D hDltB3
  have hx0 : x0 < limbBase := Nat.mod_lt _ limbBase_pos
  have hx1 : x1 < limbBase := Nat.mod_lt _ limbBase_pos
  have hx2 : x2 < limbBase := Nat.mod_lt _ limbBase_pos
  have hd0 : d0 < limbBase := Nat.mod_lt _ limbBase_pos
  have hd1 : d1 < limbBase := Nat.mod_lt _ limbBase_pos
  have hd2 : d2 < limbBase := Nat.mod_lt _ limbBase_pos
  have hsum' : 2 * ((x0 + x1 * limbBase + x2 * limbBase ^ 2) *
      (d0 + d1 * limbBase + d2 * limbBase ^ 2)) +
      (x0 + x1 * limbBase + x2 * limbBase ^ 2) < limbBase ^ 6 := by
    rw [hXval, hDval]; exact hsumlt
  have hsub' : (x0 + x1 * limbBase + x2 * limbBase ^ 2) ≤
      2 * ((x0 + x1 * limbBase + x2 * limbBase ^ 2) *
        (d0 + d1 * limbBase + d2 * limbBase ^ 2)) := by
    rw [hXval, hDval]; exact hsuble
  have hcorr := corrLoop_mul96_flags_eq x0 x1 x2 d0 d1 d2
    hx0 hx1 hx2 hd0 hd1 hd2 hsum' hsub'
  -- replace the doubling scan by the literal C shift/OR limbs
  have hq_bound : ∀ z ∈ q, z < limbBase := by
    have hbq := mul96Model_bounds x0 x1 x2 d0 d1 d2 hx0 hx1 hx2 hd0 hd1 hd2
    intro z hz
    dsimp [q, mul96Model] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hbq.1
    · exact hbq.2.1
    · exact hbq.2.2.1
    · exact hbq.2.2.2.1
    · exact hbq.2.2.2.2.1
    · exact hbq.2.2.2.2.2
  have hqC : doubleLimbs q = doubleLimbsC q := doubleLimbs_eq_C q hq_bound
  have hxd_cast : ((X : Nat) : Int) = x := Int.toNat_of_nonneg (by
    have hp : (0 : Int) < pow2 64 := by decide
    omega)
  have hDd_cast : ((D : Nat) : Int) = fprInvPre x k d96 y :=
    Int.toNat_of_nonneg (by
      have h := fprInvPre_bounds hxlo hk1 hk31 hdrel hdlo hdhi hy0 hy64 hE
      omega)
  have hcorr' := hcorr
  dsimp only at hcorr'
  rw [hXval, hDval] at hcorr'
  rw [hxd_cast, hDd_cast] at hcorr'
  rw [hqC] at hcorr'
  exact hcorr'

end FixedPoint

namespace FixedPoint

theorem fprInv_compiled_correction_value {x : Int} {k : Nat} {d96 y : Int}
    (hxlo : pow2 64 ≤ x)
    (hk1 : 1 ≤ k) (hk31 : k ≤ 31)
    (hdrel : d96 = x * pow2 k)
    (hdlo : pow2 95 ≤ d96) (hdhi : d96 < pow2 96)
    (hy0 : 0 ≤ y) (hy64 : y ≤ pow2 64)
    (hE : -(225 * pow2 118 + 32 * pow2 107) ≤ d96 * y - pow2 158 ∧
      d96 * y - pow2 158 ≤ 225 * pow2 118 + 32 * pow2 107)
    (hxpos : 0 < x) :
    fprInvPre x k d96 y +
      ((let X := Int.toNat x
        let D := Int.toNat (fprInvPre x k d96 y)
        let x0 := X % limbBase
        let x1 := (X / limbBase) % limbBase
        let x2 := (X / limbBase ^ 2) % limbBase
        let d0 := D % limbBase
        let d1 := (D / limbBase) % limbBase
        let d2 := (D / limbBase ^ 2) % limbBase
        let q := mul96Model x0 x1 x2 d0 d1 d2
        let xs := [x0, x1, x2, 0, 0, 0]
        let t := doubleLimbsC q
        (corrLoopAux 0 0 0 0 t xs corrConstLimbs).up : Nat) : Int) -
      ((let X := Int.toNat x
        let D := Int.toNat (fprInvPre x k d96 y)
        let x0 := X % limbBase
        let x1 := (X / limbBase) % limbBase
        let x2 := (X / limbBase ^ 2) % limbBase
        let d0 := D % limbBase
        let d1 := (D / limbBase) % limbBase
        let d2 := (D / limbBase ^ 2) % limbBase
        let q := mul96Model x0 x1 x2 d0 d1 d2
        let xs := [x0, x1, x2, 0, 0, 0]
        let t := doubleLimbsC q
        (corrLoopAux 0 0 0 0 t xs corrConstLimbs).dn : Nat) : Int) =
      fprInvCorrection x (fprInvPre x k d96 y) := by
  have hflags := fprInv_compiled_correction_flags hxlo hk1 hk31 hdrel hdlo hdhi
    hy0 hy64 hE
  dsimp only at hflags ⊢
  have hup : ((let X := Int.toNat x
        let D := Int.toNat (fprInvPre x k d96 y)
        let x0 := X % limbBase
        let x1 := (X / limbBase) % limbBase
        let x2 := (X / limbBase ^ 2) % limbBase
        let d0 := D % limbBase
        let d1 := (D / limbBase) % limbBase
        let d2 := (D / limbBase ^ 2) % limbBase
        let q := mul96Model x0 x1 x2 d0 d1 d2
        let xs := [x0, x1, x2, 0, 0, 0]
        let t := doubleLimbsC q
        (corrLoopAux 0 0 0 0 t xs corrConstLimbs).up : Nat) : Int) =
      corrUpFlag x (fprInvPre x k d96 y) := congrArg Prod.fst hflags
  have hdn : ((let X := Int.toNat x
        let D := Int.toNat (fprInvPre x k d96 y)
        let x0 := X % limbBase
        let x1 := (X / limbBase) % limbBase
        let x2 := (X / limbBase ^ 2) % limbBase
        let d0 := D % limbBase
        let d1 := (D / limbBase) % limbBase
        let d2 := (D / limbBase ^ 2) % limbBase
        let q := mul96Model x0 x1 x2 d0 d1 d2
        let xs := [x0, x1, x2, 0, 0, 0]
        let t := doubleLimbsC q
        (corrLoopAux 0 0 0 0 t xs corrConstLimbs).dn : Nat) : Int) =
      corrDnFlag x (fprInvPre x k d96 y) := congrArg Prod.snd hflags
  rw [hup, hdn]
  simpa [corrCompiledUpdate] using
    corrCompiledUpdate_eq_fprInvCorrection (x := x)
      (d := fprInvPre x k d96 y) hxpos

end FixedPoint
