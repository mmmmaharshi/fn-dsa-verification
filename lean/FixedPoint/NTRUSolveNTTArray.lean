/-
  FixedPoint/NTRUSolveNTTArray.lean

  Recursive modular radix-2 butterfly stage on arrays (represented as lists
  of pairs).  `bflyForward` applies (u + w*v, u - w*v) coefficientwise with
  a list of twiddles; `bflyInverse` applies the inverse formula with the
  inverse twiddles and 2^-1 modulo p.  `PairCong` is coefficientwise
  congruence modulo p, and `bflyForward_inverse_cong` proves the recursive
  stage is inverted up to congruence modulo p.
-/

import FixedPoint.NTRUSolveModular

namespace FixedPoint

inductive PairCong (p : Int) : List (Int × Int) → List (Int × Int) → Prop where
  | nil : PairCong p [] []
  | cons {a1 b1 a2 b2 : Int} {xs ys : List (Int × Int)}
      (h1 : p ∣ a1 - a2) (h2 : p ∣ b1 - b2)
      (htail : PairCong p xs ys) : PairCong p ((a1, b1) :: xs) ((a2, b2) :: ys)

theorem PairCong.refl (p : Int) : ∀ xs : List (Int × Int), PairCong p xs xs
  | [] => PairCong.nil
  | (a, b) :: rest =>
      PairCong.cons (p := p) (by simp) (by simp) (PairCong.refl p rest)

theorem PairCong.trans {p : Int} {xs ys zs : List (Int × Int)}
    (h1 : PairCong p xs ys) (h2 : PairCong p ys zs) : PairCong p xs zs := by
  induction h1 generalizing zs with
  | nil =>
      cases h2
      exact PairCong.nil
  | cons ha hb htail ih =>
      cases h2 with
      | cons ha' hb' htail' =>
          apply PairCong.cons
          · rcases ha with ⟨x, hx⟩
            rcases ha' with ⟨y, hy⟩
            refine ⟨x + y, ?_⟩
            grind
          · rcases hb with ⟨x, hx⟩
            rcases hb' with ⟨y, hy⟩
            refine ⟨x + y, ?_⟩
            grind
          · exact ih htail'

def bflyForward : List Int → List (Int × Int) → List (Int × Int)
  | [], _ => []
  | _, [] => []
  | w :: ws, (a, b) :: rest =>
      (a + w * b, a - w * b) :: bflyForward ws rest

def bflyInverse : List Int → Int → List (Int × Int) → List (Int × Int)
  | [], _, _ => []
  | _, _, [] => []
  | winv :: winvs, inv2, (a, b) :: rest =>
      ((a + b) * inv2, (a - b) * inv2 * winv) ::
        bflyInverse winvs inv2 rest

inductive TwiddleInv (p : Int) : List Int → List Int → Prop where
  | nil : TwiddleInv p [] []
  | cons {w winv : Int} {ws winvs : List Int}
      (h : p ∣ w * winv - 1) (htail : TwiddleInv p ws winvs) :
      TwiddleInv p (w :: ws) (winv :: winvs)

theorem TwiddleInv.length_eq {p : Int} {ws winvs : List Int}
    (h : TwiddleInv p ws winvs) : ws.length = winvs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem dvd_lin_comb (p a1 a2 b1 b2 c : Int)
    (ha : p ∣ a1 - a2) (hb : p ∣ b1 - b2) :
    p ∣ (a1 + c * b1) - (a2 + c * b2) ∧
      p ∣ (a1 - c * b1) - (a2 - c * b2) := by
  rcases ha with ⟨x, hx⟩
  rcases hb with ⟨y, hy⟩
  constructor
  · refine ⟨x + c * y, ?_⟩; grind
  · refine ⟨x - c * y, ?_⟩; grind

theorem bflyForward_inverse_cong (p inv2 : Int) (ws winvs : List Int)
    (xs : List (Int × Int))
    (h2 : p ∣ 2 * inv2 - 1)
    (htw : TwiddleInv p ws winvs)
    (hlen : xs.length = ws.length) :
    PairCong p xs (bflyInverse winvs inv2 (bflyForward ws xs)) := by
  induction htw generalizing xs with
  | nil =>
      have hxs : xs = [] := by
        cases xs with
        | nil => rfl
        | cons _ _ => simp at hlen
      subst xs
      exact PairCong.nil
  | @cons w winv ws winvs hw htail ih =>
      cases xs with
      | nil => simp at hlen
      | cons pair rest =>
          rcases pair with ⟨a, b⟩
          simp only [List.length_cons] at hlen
          have htail_len := TwiddleInv.length_eq htail
          have hrestlen : rest.length = ws.length := by omega
          have hih := ih rest hrestlen
          have hhead := butterfly_inverse_congruence p
            (a + w * b) (a - w * b) a b w winv inv2 h2 hw
            (by simp) (by simp)
          exact PairCong.cons hhead.1 hhead.2 hih

theorem bflyForward_cong {p : Int} (ws : List Int)
    {xs xs' : List (Int × Int)} (h : PairCong p xs xs') :
    PairCong p (bflyForward ws xs) (bflyForward ws xs') := by
  induction ws generalizing xs xs' with
  | nil => exact PairCong.nil
  | cons w ws ih =>
      cases h with
      | nil => exact PairCong.nil
      | cons ha hb htail =>
          apply PairCong.cons
          · exact (dvd_lin_comb p _ _ _ _ w ha hb).1
          · exact (dvd_lin_comb p _ _ _ _ w ha hb).2
          · exact ih htail

theorem bflyInverse_cong {p : Int} (winvs : List Int) (inv2 : Int)
    {ys ys' : List (Int × Int)} (h : PairCong p ys ys') :
    PairCong p (bflyInverse winvs inv2 ys) (bflyInverse winvs inv2 ys') := by
  induction winvs generalizing ys ys' with
  | nil => exact PairCong.nil
  | cons winv winvs ih =>
      cases h with
      | nil => exact PairCong.nil
      | cons ha hb htail =>
          apply PairCong.cons
          · rcases ha with ⟨x, hx⟩
            rcases hb with ⟨y, hy⟩
            refine ⟨(x + y) * inv2, ?_⟩
            grind
          · rcases ha with ⟨x, hx⟩
            rcases hb with ⟨y, hy⟩
            refine ⟨(x - y) * inv2 * winv, ?_⟩
            grind
          · exact ih htail


structure BflyStage where
  ws : List Int
  winvs : List Int

def networkForward : List BflyStage → List (Int × Int) → List (Int × Int)
  | [], xs => xs
  | s :: ss, xs => networkForward ss (bflyForward s.ws xs)

def networkInverse (inv2 : Int) : List BflyStage → List (Int × Int) → List (Int × Int)
  | [], xs => xs
  | s :: ss, xs => bflyInverse s.winvs inv2 (networkInverse inv2 ss xs)

theorem bflyForward_length (ws : List Int) (xs : List (Int × Int))
    (hlen : xs.length = ws.length) : (bflyForward ws xs).length = xs.length := by
  induction ws generalizing xs with
  | nil =>
      have hxs : xs = [] := by
        cases xs with
        | nil => rfl
        | cons _ _ => simp at hlen
      subst xs
      rfl
  | cons w ws ih =>
      cases xs with
      | nil => simp at hlen
      | cons pair rest =>
          rcases pair with ⟨a, b⟩
          simp only [List.length_cons] at hlen ⊢
          simp only [bflyForward, List.length_cons]
          have hrest := ih rest (by omega)
          omega

theorem network_inverse_cong (p inv2 : Int) (stages : List BflyStage)
    (xs : List (Int × Int))
    (h2 : p ∣ 2 * inv2 - 1)
    (htw : ∀ s ∈ stages, TwiddleInv p s.ws s.winvs)
    (hlen : ∀ s ∈ stages, s.ws.length = xs.length) :
    PairCong p xs (networkInverse inv2 stages (networkForward stages xs)) := by
  induction stages generalizing xs with
  | nil =>
      exact PairCong.refl p xs
  | cons s ss ih =>
      have htw_s : TwiddleInv p s.ws s.winvs := htw s (by simp)
      have hlen_s : s.ws.length = xs.length := hlen s (by simp)
      have htw_ss : ∀ t ∈ ss, TwiddleInv p t.ws t.winvs := by
        intro t ht; exact htw t (by simp [ht])
      let xs1 := bflyForward s.ws xs
      have hxs1len : xs1.length = xs.length := bflyForward_length s.ws xs hlen_s.symm
      have hlen_ss : ∀ t ∈ ss, t.ws.length = xs1.length := by
        intro t ht
        have := hlen t (by simp [ht])
        omega
      have hrec := ih xs1 htw_ss hlen_ss
      have hstage : PairCong p xs (bflyInverse s.winvs inv2 xs1) := by
        dsimp [xs1]
        exact bflyForward_inverse_cong p inv2 s.ws s.winvs xs h2 htw_s hlen_s.symm
      have hinv_cong := bflyInverse_cong s.winvs inv2 hrec
      -- hinv_cong : PairCong p (bflyInverse s.winvs inv2 xs1)
      --   (bflyInverse s.winvs inv2 (networkInverse inv2 ss (networkForward ss xs1)))
      have htrans := PairCong.trans hstage hinv_cong
      simpa [networkForward, networkInverse, xs1] using htrans

end FixedPoint
