/-
  FixedPoint/NTRUSolveCompiled.lean

  Compiled depth-0 NTRUSolve arithmetic pieces:
  * polynomial Reduce on coefficient lists preserves the NTRU equation;
  * the depth-0 modulus p0 = 2147473409, the coefficient envelope
    |(fG - gF) mod (x^n+1)| <= 4*n*127^2 < p0, and the integer recovery
    lemma: if every reduced coefficient is congruent modulo p0 to the
    constant q=12289, then the congruence lifts to equality over Int.
-/

import FixedPoint.NTRUFFTRing

namespace FixedPoint

def p0 : Int := 2147473409
def polyQ : Int := 12289

def listAbsLe (M : Nat) (a : List Int) : Prop :=
  ∀ x ∈ a, x.natAbs ≤ M

theorem listAbsLe_getD {a : List Int} {M : Nat} (ha : listAbsLe M a) :
    ∀ i : Nat, (a.getD i 0).natAbs ≤ M := by
  induction a with
  | nil => intro i; simp
  | cons x xs ih =>
      intro i
      cases i with
      | zero => simpa [List.getD] using ha x (by simp)
      | succ i =>
          have hrest : listAbsLe M xs := by
            intro y hy; exact ha y (by simp [hy])
          simpa [List.getD] using ih hrest i

theorem listAbsLe_nil {M : Nat} : listAbsLe M [] := by
  intro x hx; simp at hx

theorem listAbsLe_shift {M : Nat} {a : List Int} (ha : listAbsLe M a) :
    listAbsLe M (shiftX a) := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · rw [h]; exact Nat.zero_le M
  · exact ha x h

theorem listAbsLe_scalar {M N : Nat} {c : Int} {a : List Int}
    (hc : c.natAbs ≤ M) (ha : listAbsLe N a) :
    listAbsLe (M * N) (scalarMul c a) := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hc (ha y hy)

theorem listAbsLe_polyNeg {M : Nat} {a : List Int} (ha : listAbsLe M a) :
    listAbsLe M (polyNeg a) := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  simpa using ha y hy

theorem listAbsLe_polyAdd {M N : Nat} {u v : List Int}
    (hu : listAbsLe M u) (hv : listAbsLe N v) :
    listAbsLe (M + N) (polyAdd u v) := by
  induction u generalizing v with
  | nil =>
      intro x hx
      simp only [polyAdd] at hx
      exact Nat.le_trans (hv x hx) (Nat.le_add_left N M)
  | cons a as ih =>
      cases v with
      | nil =>
          intro x hx
          simp only [polyAdd] at hx
          exact Nat.le_trans (hu x hx) (Nat.le_add_right M N)
      | cons b bs =>
          intro x hx
          have ha : a.natAbs ≤ M := hu a (by simp)
          have hb : b.natAbs ≤ N := hv b (by simp)
          have has : listAbsLe M as := by
            intro y hy; exact hu y (by simp [hy])
          have hbs : listAbsLe N bs := by
            intro y hy; exact hv y (by simp [hy])
          simp only [polyAdd, List.mem_cons] at hx
          rcases hx with h | hmem
          · subst x
            have hle := Int.natAbs_add_le a b
            omega
          · exact Nat.le_trans (ih has hbs x hmem) (Nat.le_refl (M + N))

theorem listAbsLe_polyMul {M N : Nat} {f g : List Int}
    (hf : listAbsLe M f) (hg : listAbsLe N g) :
    listAbsLe (f.length * (M * N)) (polyMul f g) := by
  induction f with
  | nil => exact listAbsLe_nil
  | cons a as ih =>
      have ha : a.natAbs ≤ M := hf a (by simp)
      have has : listAbsLe M as := by
        intro x hx; exact hf x (by simp [hx])
      have hscalar : listAbsLe (M * N) (scalarMul a g) := by
        have h := listAbsLe_scalar ha hg
        simpa [Nat.mul_comm] using h
      have htail : listAbsLe (as.length * (M * N)) (shiftX (polyMul as g)) :=
        listAbsLe_shift (ih has)
      have hadd := listAbsLe_polyAdd hscalar htail
      have heq : M * N + as.length * (M * N) =
          (as.length + 1) * (M * N) := by
        rw [Nat.add_comm, ← Nat.succ_mul]
      rwa [heq] at hadd

theorem listAbsLe_polyReduce (k f F : List Int) {M N : Nat}
    (hk : listAbsLe M k) (hf : listAbsLe N f) (hF : listAbsLe N F) :
    listAbsLe (N + k.length * (M * N)) (polySub F (polyMul k f)) := by
  have hneg : listAbsLe (k.length * (M * N))
      (polyNeg (polyMul k f)) :=
    listAbsLe_polyNeg (listAbsLe_polyMul hk hf)
  have hadd := listAbsLe_polyAdd hF hneg
  have heq : N + k.length * (M * N) =
      N + k.length * (M * N) := rfl
  simpa [polySub] using hadd

theorem ringEval_polyReduce_ntru_preserved (r : CRing) (z : r.R)
    {f g F G k : List Int} {q : Int}
    (hntru : r.add (r.mul (ringEval r z f) (ringEval r z G))
      (r.neg (r.mul (ringEval r z g) (ringEval r z F))) = r.ofInt q) :
    r.add (r.mul (ringEval r z f)
        (ringEval r z (polySub G (polyMul k g))))
      (r.neg (r.mul (ringEval r z g)
        (ringEval r z (polySub F (polyMul k f))))) = r.ofInt q := by
  rw [ringEval_polySub, ringEval_polySub,
    ringEval_polyMul, ringEval_polyMul]
  grind [r.add_assoc, r.add_comm, CRing.add_left_comm r,
    r.mul_assoc, r.mul_comm, CRing.mul_left_comm r, r.neg_add,
    CRing.neg_mul r, r.add_neg, r.add_zero, r.mul_add]

def foldMod (n : Nat) (a : List Int) : List Int :=
  (List.range n).map (fun i => a.getD i 0 - a.getD (i + n) 0)

theorem foldMod_bound {n B : Nat} {a : List Int} (ha : listAbsLe B a) :
    listAbsLe (2 * B) (foldMod n a) := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
  have h1 := listAbsLe_getD ha i
  have h2 := listAbsLe_getD ha (i + n)
  have h3 := Int.natAbs_sub_le (a.getD i 0) (a.getD (i + n) 0)
  omega

theorem depth0_coeff_bound_512 {f g F G : List Int}
    (hf : listAbsLe 127 f) (hg : listAbsLe 127 g)
    (hF : listAbsLe 127 F) (hG : listAbsLe 127 G)
    (hfl : f.length ≤ 512) (hgl : g.length ≤ 512) :
    listAbsLe 33032192
      (foldMod 512 (polySub (polyMul f G) (polyMul g F))) := by
  have h1 : listAbsLe (f.length * (127 * 127)) (polyMul f G) :=
    listAbsLe_polyMul hf hG
  have h2 : listAbsLe (g.length * (127 * 127)) (polyMul g F) :=
    listAbsLe_polyMul hg hF
  have hsub : listAbsLe (f.length * (127 * 127) + g.length * (127 * 127))
      (polySub (polyMul f G) (polyMul g F)) := by
    have hn := listAbsLe_polyNeg h2
    have ha := listAbsLe_polyAdd h1 hn
    simpa [polySub] using ha
  have hfold := foldMod_bound (n := 512) hsub
  have hle : 2 * (f.length * (127 * 127) + g.length * (127 * 127)) ≤ 33032192 := by
    have hc : 127 * 127 = 16129 := by decide
    rw [hc]
    omega
  exact fun x hx => Nat.le_trans (hfold x hx) hle

theorem mod_eq_of_dvd_of_natAbs_lt {a b p : Int}
    (hp : 0 < p) (hdiv : ∃ h : Int, a - b = p * h)
    (hlt : (a - b).natAbs < p) : a = b := by
  rcases hdiv with ⟨h, hEq⟩
  have hh : (p * h).natAbs < p := by
    have h' := hlt
    rw [hEq] at h'
    exact h' 
  have hp0 : 0 < p.natAbs := by
    have : (p.natAbs : Int) = p := Int.natAbs_of_nonneg (Int.le_of_lt hp)
    omega
  have hzero : h = 0 := by
    by_cases hpos : 0 < h
    · have hge : 1 ≤ h := by omega
      have hmul : p ≤ p * h := by
        have := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hp)
        simpa using this
      have hnonneg : 0 ≤ p * h := Int.mul_nonneg (Int.le_of_lt hp) (Int.le_of_lt hpos)
      have habs : ((p * h).natAbs : Int) = p * h := Int.natAbs_of_nonneg hnonneg
      omega
    · by_cases hneg : h < 0
      · have hle : h ≤ -1 := by omega
        have hmul : p * h ≤ p * (-1) :=
          Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hp)
        have hnegprod : p * h < 0 := by
          have hp1 : 0 < p * 1 := by simpa using hp
          have : p * h ≤ -p := by
            have hpneg : p * (-1) = -p := by grind
            omega
          omega
        have habs : ((p * h).natAbs : Int) = -(p * h) :=
          Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hnegprod)
        omega
      · omega
  rw [hzero, Int.mul_zero] at hEq
  omega

theorem depth0_integer_recovery_512 {f g F G : List Int}
    (hf : listAbsLe 127 f) (hg : listAbsLe 127 g)
    (hF : listAbsLe 127 F) (hG : listAbsLe 127 G)
    (hfl : f.length ≤ 512) (hgl : g.length ≤ 512)
    (hmod : ∀ i : Nat, i < 512 →
      ∃ h : Int,
        (foldMod 512 (polySub (polyMul f G) (polyMul g F))).getD i 0 =
          (if i = 0 then (12289 : Int) else 0) + p0 * h)
    {i : Nat} (hi : i < 512) :
    (foldMod 512 (polySub (polyMul f G) (polyMul g F))).getD i 0 =
      (if i = 0 then (12289 : Int) else 0) := by
  let diff := foldMod 512 (polySub (polyMul f G) (polyMul g F))
  let qv : Int := if i = 0 then 12289 else 0
  have hbound : listAbsLe 33032192 diff :=
    depth0_coeff_bound_512 hf hg hF hG hfl hgl
  have hx : (diff.getD i 0).natAbs ≤ 33032192 := listAbsLe_getD hbound i
  have hqabs : qv.natAbs ≤ 12289 := by
    dsimp [qv]
    split <;> simp
  have hdiffabs : (diff.getD i 0 - qv).natAbs ≤ 33032192 + 12289 := by
    have h := Int.natAbs_sub_le (diff.getD i 0) qv
    omega
  have hdiffint : ((diff.getD i 0 - qv).natAbs : Int) ≤ 33032192 + 12289 :=
    Int.ofNat_le.mpr hdiffabs
  have hconst : ((33032192 + 12289 : Nat) : Int) < p0 := by decide
  have hlt : (diff.getD i 0 - qv).natAbs < p0 :=
    Int.lt_of_le_of_lt hdiffint hconst
  rcases hmod i hi with ⟨h, hh⟩
  have hmod' : ∃ h : Int, diff.getD i 0 - qv = p0 * h := by
    refine ⟨h, ?_⟩
    dsimp [diff, qv] at hh ⊢
    omega
  have heq := mod_eq_of_dvd_of_natAbs_lt (p := p0)
    (by decide : (0 : Int) < p0) hmod' hlt
  dsimp [qv] at heq
  exact heq


theorem ringEval_recomputeG_eq (r : CRing) (z : r.R)
    {f g F G k : List Int} {q : Int}
    (hntru : r.add (r.mul (ringEval r z f) (ringEval r z G))
      (r.neg (r.mul (ringEval r z g) (ringEval r z F))) = r.ofInt q) :
    r.mul (ringEval r z f)
        (ringEval r z (polySub G (polyMul k g))) =
      r.add (r.ofInt q)
        (r.mul (ringEval r z g)
          (ringEval r z (polySub F (polyMul k f)))) := by
  have heq := ringEval_polyReduce_ntru_preserved (k := k) (q := q) r z hntru
  grind [r.add_assoc, r.add_comm, CRing.add_left_comm r,
    r.mul_assoc, r.mul_comm, CRing.mul_left_comm r, r.neg_add,
    CRing.neg_mul r, r.add_neg, r.add_zero]


theorem depth0_coeff_bound (n : Nat) {f g F G : List Int}
    (hf : listAbsLe 127 f) (hg : listAbsLe 127 g)
    (hF : listAbsLe 127 F) (hG : listAbsLe 127 G)
    (hfl : f.length ≤ n) (hgl : g.length ≤ n) :
    listAbsLe (4 * n * 127 * 127)
      (foldMod n (polySub (polyMul f G) (polyMul g F))) := by
  have h1 : listAbsLe (f.length * (127 * 127)) (polyMul f G) :=
    listAbsLe_polyMul hf hG
  have h2 : listAbsLe (g.length * (127 * 127)) (polyMul g F) :=
    listAbsLe_polyMul hg hF
  have hsub : listAbsLe (f.length * (127 * 127) + g.length * (127 * 127))
      (polySub (polyMul f G) (polyMul g F)) := by
    have hn := listAbsLe_polyNeg h2
    have ha := listAbsLe_polyAdd h1 hn
    simpa [polySub] using ha
  have hfold := foldMod_bound (n := n) hsub
  have hle : 2 * (f.length * (127 * 127) + g.length * (127 * 127)) ≤
      4 * n * 127 * 127 := by
    have hc : 127 * 127 = 16129 := by decide
    rw [hc]
    omega
  exact fun x hx => Nat.le_trans (hfold x hx) hle

theorem depth0_integer_recovery (n B : Nat) {f g F G : List Int}
    (hbound : listAbsLe B (foldMod n (polySub (polyMul f G) (polyMul g F))))
    (hB : B + 12289 < p0.toNat)
    (hmod : ∀ i : Nat, i < n →
      ∃ h : Int,
        (foldMod n (polySub (polyMul f G) (polyMul g F))).getD i 0 =
          (if i = 0 then (12289 : Int) else 0) + p0 * h)
    {i : Nat} (hi : i < n) :
    (foldMod n (polySub (polyMul f G) (polyMul g F))).getD i 0 =
      (if i = 0 then (12289 : Int) else 0) := by
  let diff := foldMod n (polySub (polyMul f G) (polyMul g F))
  let qv : Int := if i = 0 then 12289 else 0
  have hx : (diff.getD i 0).natAbs ≤ B := listAbsLe_getD hbound i
  have hqabs : qv.natAbs ≤ 12289 := by
    dsimp [qv]; split <;> simp
  have hdiffabs : (diff.getD i 0 - qv).natAbs ≤ B + 12289 := by
    have h := Int.natAbs_sub_le (diff.getD i 0) qv
    omega
  have hdiffint : ((diff.getD i 0 - qv).natAbs : Int) ≤ (B + 12289 : Nat) :=
    Int.ofNat_le.mpr hdiffabs
  have hp0nat : p0.toNat = 2147473409 := by decide
  have hconst : ((B + 12289 : Nat) : Int) < p0 := by
    dsimp [p0]
    have : B + 12289 ≤ 2147473408 := by omega
    omega
  have hlt : (diff.getD i 0 - qv).natAbs < p0 :=
    Int.lt_of_le_of_lt hdiffint hconst
  rcases hmod i hi with ⟨h, hh⟩
  have hmod' : ∃ h : Int, diff.getD i 0 - qv = p0 * h := by
    refine ⟨h, ?_⟩
    dsimp [diff, qv] at hh ⊢
    omega
  have heq := mod_eq_of_dvd_of_natAbs_lt (p := p0)
    (by decide : (0 : Int) < p0) hmod' hlt
  dsimp [qv] at heq
  exact heq

theorem depth0_integer_recovery_1024 {f g F G : List Int}
    (hf : listAbsLe 127 f) (hg : listAbsLe 127 g)
    (hF : listAbsLe 127 F) (hG : listAbsLe 127 G)
    (hfl : f.length ≤ 1024) (hgl : g.length ≤ 1024)
    (hmod : ∀ i : Nat, i < 1024 →
      ∃ h : Int,
        (foldMod 1024 (polySub (polyMul f G) (polyMul g F))).getD i 0 =
          (if i = 0 then (12289 : Int) else 0) + p0 * h)
    {i : Nat} (hi : i < 1024) :
    (foldMod 1024 (polySub (polyMul f G) (polyMul g F))).getD i 0 =
      (if i = 0 then (12289 : Int) else 0) := by
  have hbound := depth0_coeff_bound 1024 hf hg hF hG hfl hgl
  have hB : 4 * 1024 * 127 * 127 + 12289 < p0.toNat := by decide
  exact depth0_integer_recovery 1024 _ hbound hB hmod hi

end FixedPoint
