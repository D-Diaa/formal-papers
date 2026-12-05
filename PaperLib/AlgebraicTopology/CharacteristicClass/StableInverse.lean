module

public import PaperLib.AlgebraicTopology.CharacteristicClass.DualStiefelWhitney
public import PaperLib.AlgebraicTopology.CharacteristicClass.StiefelWhitney
public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import PaperLib.AlgebraicTopology.Duality.PoincareDuality
public import Mathlib.Topology.Category.TopCat.Sphere
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.AlgebraicTopology.Cohomology.IntegralComparison
import TauCeti.AlgebraicTopology.Cohomology.Manifold
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing
import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Stable Inverse Stiefel–Whitney Sequences, Truncated Polynomial Models, and Mod-2 Reduction Parity

Develops Stiefel–Whitney stable inversion in characteristic-`2` graded rings, truncated polynomial
mod-`2` cohomology sharpness models, specializations to topological mod-`2` singular cohomology
rings, and the mod-`2` reduction parity theorem for integral singular cohomology and fundamental
classes.

## Main declarations

- `AlgebraicTopology.trivialSWSeq`, `AlgebraicTopology.invSWSeq`,
  `AlgebraicTopology.of_invSWSeq_eq_aeval_dualSWPoly`,
  `AlgebraicTopology.swWhitneySum_invSWSeq_eq_trivial`,
  `AlgebraicTopology.totalStiefelWhitney_mul_totalStiefelWhitney_invSWSeq_apply_of_le`,
  `AlgebraicTopology.totalStiefelWhitney_mul_totalStiefelWhitney_invSWSeq_eq_one_of_subsingleton`,
  `AlgebraicTopology.eq_invSWSeq_of_swWhitneySum_eq_zero`,
  `AlgebraicTopology.eq_invSWSeq_of_totalStiefelWhitney_mul_eq_one`,
  `AlgebraicTopology.complement_swSeq_eq`, `AlgebraicTopology.invSWSeq_eq_zero_of_rank_complement`,
  `AlgebraicTopology.invSWSeq_eq_zero_of_complement_splits_trivial`,
  `AlgebraicTopology.isOrientableSW_invSWSeq_iff`, `AlgebraicTopology.invSWSeq_swWhitneySum`.
- `AlgebraicTopology.lineSWSeq`, `AlgebraicTopology.singleDegTwoSWSeq`,
  `AlgebraicTopology.of_invSWSeq_singleDegTwoSWSeq_even`, `AlgebraicTopology.rp1Rp2SWSeq`,
  `AlgebraicTopology.totalStiefelWhitney_rp1Rp2SWSeq_sq`, `AlgebraicTopology.invSWSeq_rp1Rp2SWSeq`,
  `AlgebraicTopology.rp1Rp2CptSWSeq`, `AlgebraicTopology.of_invSWSeq_rp1Rp2CptSWSeq`,
  `AlgebraicTopology.monomial_notMem_span_X_pow`, `AlgebraicTopology.cpQuot_X_pow_ne_zero`,
  `AlgebraicTopology.cpGradedInvSW_ne_zero`, `AlgebraicTopology.rp1Rp2Quot_top_ne_zero`,
  `AlgebraicTopology.rp1Rp2GradedInvSW_three_ne_zero`,
  `AlgebraicTopology.rp1Rp2CptQuot_top_ne_zero`, `AlgebraicTopology.rp1Rp2CptGradedInvSW_ne_zero`.
- `TopCat.nontrivial_modTwoCohomology_zero_of_nonempty`,
  `TopCat.totalStiefelWhitney_ne_zero_of_isStiefelWhitneySeq`,
  `TopCat.nontrivial_modTwoCohomologyRing_sphere`,
  `TopCat.subsingleton_modTwoCohomology_of_compactSpace`,
  `TopCat.totalStiefelWhitney_mul_invSWSeq_eq_one_of_compactSpace`,
  `TopCat.invSWSeq_mul_totalStiefelWhitney_eq_one_of_compactSpace`.
- `TopCat.modTwoCohomologyReduction`, `TopCat.modTwoHomologyReduction`,
  `TopCat.singularKronecker_modTwoCohomologyReduction`,
  `TopCat.even_singularKronecker_of_modTwoCohomologyReduction_eq_zero`,
  `TopCat.modTwo_evalFundamentalClass`,
  `TopCat.even_evalFundamentalClass_of_modTwoCohomologyReduction_eq_zero`,
  `TopCat.modTwoHomologyReduction_fundamentalClass_ne_zero`,
  `TopCat.even_evalFundamentalClass_id_iff_of_projective_homology`,
  `TopCat.even_evalFundamentalClass_id_iff_of_le_one`,
  `TopCat.even_evalFundamentalClass_id_iff_of_poincareDuality`.
-/

public section
universe u

namespace AlgebraicTopology
open DirectSum MvPolynomial

/-! ### 1. Trivial and inverse Stiefel–Whitney sequences -/

section InvSWDefinitions
private lemma gmul_congr_idx {B : ℕ → Type u} [GradedMonoid.GMul B] {a b₁ b₂ c : ℕ}
    (x : B a) (y : ∀ i, B i) (hb : b₁ = b₂) (h₁ : a + b₁ = c) (h₂ : a + b₂ = c) :
    (h₁ ▸ GradedMonoid.GMul.mul x (y b₁) : B c) =
      (h₂ ▸ GradedMonoid.GMul.mul x (y b₂) : B c) := by subst hb; rfl

private lemma char_two_add_self {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

private lemma char_two_eq_of_add_eq_zero {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    {x y : M} (h : x + y = 0) : x = y := by
  rw [← add_zero x, ← char_two_add_self y, ← add_assoc, h, zero_add]

variable {A : ℕ → Type u} [∀ i, AddCommMonoid (A i)]
private lemma eq_rec_zero_si {a b : ℕ} (h : a = b) : (h ▸ (0 : A a) : A b) = 0 := by subst h; rfl

private lemma of_eq_rec_si {a b : ℕ} (h : a = b) (x : A a) :
    DirectSum.of A b (h ▸ x) = DirectSum.of A a x := by subst h; rfl

private lemma of_apply_eq_rec_si {a b : ℕ} (h : a = b) (x : A a) :
    DirectSum.of A a x b = h ▸ x := by subst h; exact DirectSum.of_eq_same a x

/-- The trivial Stiefel–Whitney sequence `1` in degree `0` and `0` in all positive degrees. -/
@[expose] def trivialSWSeq [GradedMonoid.GOne A] : ∀ i : ℕ, A i
  | 0 => GradedMonoid.GOne.one | _ + 1 => 0

theorem trivialSWSeq_def [GradedMonoid.GOne A] :
    ∀ i : ℕ, trivialSWSeq (A := A) i = match i with | 0 => GradedMonoid.GOne.one | _ + 1 => 0
  | 0 | _ + 1 => rfl

@[simp, grind =] theorem trivialSWSeq_zero [GradedMonoid.GOne A] :
    trivialSWSeq (A := A) 0 = GradedMonoid.GOne.one := rfl

@[simp, grind =] theorem trivialSWSeq_succ [GradedMonoid.GOne A] (n : ℕ) :
    trivialSWSeq (A := A) (n + 1) = 0 := rfl

/-- `trivialSWSeq` is a Stiefel–Whitney sequence of every rank `n : ℕ`. -/
instance instIsStiefelWhitneySeqTrivial [GradedMonoid.GOne A] (n : ℕ) :
    IsStiefelWhitneySeq n (trivialSWSeq (A := A)) := ⟨rfl, fun {i} hi ↦ by cases i <;> [omega; rfl]⟩

/-- `trivialSWSeq` is orientable. -/
instance instIsOrientableSWTrivial [GradedMonoid.GOne A] :
    IsOrientableSW (trivialSWSeq (A := A)) := ⟨rfl⟩

@[simp, grind =] theorem totalStiefelWhitney_trivialSWSeq [DirectSum.GSemiring A] (n : ℕ) :
    totalStiefelWhitney n (trivialSWSeq (A := A)) = 1 := by
  ext m; by_cases hm : m ≤ n
  · rw [totalStiefelWhitney_apply_of_le _ hm]; cases m with
    | zero => exact (DirectSum.of_eq_same 0 GradedMonoid.GOne.one).symm
    | succ k => exact (DirectSum.of_eq_of_ne 0 (k + 1) _ (Nat.succ_ne_zero k)).symm
  · rw [totalStiefelWhitney_apply_of_gt _ (Nat.lt_of_not_ge hm)]
    exact (DirectSum.of_eq_of_ne 0 m _ (by omega)).symm

/-- Recursive inverse (dual) Stiefel–Whitney sequence `w̄` associated with a rank-`d` sequence `w`:
`w̄ 0 = 1` and `w̄ (r + 1) = ∑_{j : Fin d, j + 1 ≤ r + 1} w (j + 1) · w̄ (r - j)`. -/
@[expose] def invSWSeq [GradedMonoid.GOne A] [GradedMonoid.GMul A] (d : ℕ) (w : ∀ i : ℕ, A i) :
    ∀ r : ℕ, A r
  | 0 => GradedMonoid.GOne.one
  | r + 1 => ∑ j : Fin d, if h : (j.1 + 1) + (r - j.1) = r + 1 then
      h ▸ GradedMonoid.GMul.mul (w (j.1 + 1)) (invSWSeq d w (r - j.1)) else 0

theorem invSWSeq_def [GradedMonoid.GOne A] [GradedMonoid.GMul A] (d : ℕ) (w : ∀ i : ℕ, A i) :
    ∀ r : ℕ, invSWSeq d w r = match r with
      | 0 => GradedMonoid.GOne.one
      | r + 1 => ∑ j : Fin d, if h : (j.1 + 1) + (r - j.1) = r + 1 then
          h ▸ GradedMonoid.GMul.mul (w (j.1 + 1)) (invSWSeq d w (r - j.1)) else 0
  | 0 | _ + 1 => by rw [invSWSeq]

@[simp, grind =] theorem invSWSeq_zero [GradedMonoid.GOne A] [GradedMonoid.GMul A] (d : ℕ)
    (w : ∀ i : ℕ, A i) : invSWSeq d w 0 = GradedMonoid.GOne.one := by rw [invSWSeq]

/-- Successor recurrence for `invSWSeq`. -/
theorem invSWSeq_succ [GradedMonoid.GOne A] [GradedMonoid.GMul A] (d : ℕ) (w : ∀ i : ℕ, A i)
    (r : ℕ) : invSWSeq d w (r + 1) = ∑ j : Fin d, if h : (j.1 + 1) + (r - j.1) = r + 1 then
      h ▸ GradedMonoid.GMul.mul (w (j.1 + 1)) (invSWSeq d w (r - j.1)) else 0 := by rw [invSWSeq]

/-- Positive-degree recurrence for `invSWSeq` when `1 ≤ r`. -/
theorem invSWSeq_recurrence [GradedMonoid.GOne A] [GradedMonoid.GMul A] (d : ℕ)
    (w : ∀ i : ℕ, A i) {r : ℕ} (hr : 1 ≤ r) :
    invSWSeq d w r = ∑ j : Fin d, if h : (j.1 + 1) + (r - (j.1 + 1)) = r then
      h ▸ GradedMonoid.GMul.mul (w (j.1 + 1)) (invSWSeq d w (r - (j.1 + 1))) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
  rw [invSWSeq_succ]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : (j.1 + 1) + (m - j.1) = m + 1
  · have h' : (j.1 + 1) + (m.succ - (j.1 + 1)) = m.succ := by omega
    rw [dite_eq_left h, dite_eq_left h']
    exact gmul_congr_idx (w (j.1 + 1)) (invSWSeq d w) (Nat.succ_sub_succ_eq_sub m j.1).symm h h'
  · rw [dite_eq_right h, dite_eq_right (by omega : ¬ (j.1 + 1) + (m.succ - (j.1 + 1)) = m.succ)]
end InvSWDefinitions

section InvSWSemiring
variable {A : ℕ → Type u} [∀ i, AddCommMonoid (A i)] [DirectSum.GSemiring A]
private lemma gMul_one_left_si (n : ℕ) (x : A n) :
    Nat.zero_add n ▸ GradedMonoid.GMul.mul (GradedMonoid.GOne.one : A 0) x = x :=
  eq_of_heq ((eqRec_heq (Nat.zero_add n) _).trans
    (Sigma.mk.inj (GradedMonoid.GMonoid.one_mul (GradedMonoid.mk n x))).2)

private lemma gMul_one_right_si (n : ℕ) (x : A n) :
    GradedMonoid.GMul.mul x (GradedMonoid.GOne.one : A 0) = x :=
  eq_of_heq (Sigma.mk.inj (GradedMonoid.GMonoid.mul_one (GradedMonoid.mk n x))).2

private lemma swWhitneySum_eq_sum_of_mul_apply (a b : ∀ i, A i) (m k : ℕ) (hk : k ≤ m) :
    ((∑ i ∈ Finset.range (m + 1), DirectSum.of A i (a i)) *
      (∑ j ∈ Finset.range (m + 1), DirectSum.of A j (b j))) k = swWhitneySum a b k := by
  rw [Finset.sum_mul_sum, DirectSum.sum_apply, swWhitneySum_apply]
  have hinner : ∀ i ∈ Finset.range (m + 1),
      (∑ j ∈ Finset.range (m + 1), DirectSum.of A i (a i) * DirectSum.of A j (b j)) k =
        swWhitneyTerm a b k i := fun i _ ↦ by
    rw [DirectSum.sum_apply]; by_cases hik : i ≤ k
    · rw [Finset.sum_eq_single (k - i)]
      · rw [DirectSum.of_mul_of, swWhitneyTerm_of_le _ _ k i hik]; exact of_apply_eq_rec_si _ _
      · intro j _ _; rw [DirectSum.of_mul_of]; exact DirectSum.of_eq_of_ne (i + j) k _ (by omega)
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [swWhitneyTerm_of_gt _ _ k i (Nat.lt_of_not_ge hik)]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [DirectSum.of_mul_of]; exact DirectSum.of_eq_of_ne (i + j) k _ (by omega)
  rw [Finset.sum_congr rfl hinner]; symm
  exact Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ m + 1)) fun i _ hnot ↦
    swWhitneyTerm_of_gt _ _ k i (by simp only [Finset.mem_range] at hnot; omega)

@[simp, grind =] theorem swWhitneySum_trivialSWSeq_right (w : ∀ i : ℕ, A i) :
    swWhitneySum w trivialSWSeq = w := funext fun m ↦ by
  rw [← swWhitneySum_eq_sum_of_mul_apply w trivialSWSeq m m le_rfl, ← totalStiefelWhitney_def,
    ← totalStiefelWhitney_def, totalStiefelWhitney_trivialSWSeq, mul_one,
    totalStiefelWhitney_apply_of_le _ le_rfl]

@[simp, grind =] theorem swWhitneySum_trivialSWSeq_left (w : ∀ i : ℕ, A i) :
    swWhitneySum trivialSWSeq w = w := funext fun m ↦ by
  rw [← swWhitneySum_eq_sum_of_mul_apply trivialSWSeq w m m le_rfl, ← totalStiefelWhitney_def,
    ← totalStiefelWhitney_def, totalStiefelWhitney_trivialSWSeq, one_mul,
    totalStiefelWhitney_apply_of_le _ le_rfl]

@[simp, grind =] theorem invSWSeq_one_of_pos {d : ℕ} (hd : 1 ≤ d) (w : ∀ i : ℕ, A i) :
    invSWSeq d w 1 = w 1 := by
  rw [invSWSeq_succ, Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp only [Nat.zero_add, Nat.sub_zero, invSWSeq_zero, ↓reduceDIte]
    exact gMul_one_right_si 1 (w 1)
  · exact fun j _ hne ↦
      dite_eq_right (fun h ↦ absurd h (by have : j.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0); omega))
  · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot

/-- For any rank-`d` Stiefel–Whitney sequence `w`, `invSWSeq d w 1 = w 1`. -/
theorem invSWSeq_one {d : ℕ} (w : ∀ i : ℕ, A i) [hw : IsStiefelWhitneySeq d w] :
    invSWSeq d w 1 = w 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [invSWSeq_succ, Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 j),
      hw.w_eq_zero_of_gt (by decide : 0 < 1)]
  · exact invSWSeq_one_of_pos hd w

/-- For any rank-`d` Stiefel–Whitney sequence `w`, `invSWSeq d w` is orientable iff `w` is. -/
theorem isOrientableSW_invSWSeq_iff {d : ℕ} (w : ∀ i : ℕ, A i) [IsStiefelWhitneySeq d w] :
    IsOrientableSW (invSWSeq d w) ↔ IsOrientableSW w := by
  rw [isOrientableSW_iff, isOrientableSW_iff, invSWSeq_one (d := d) w]

/-- Rank stabilization invariance of `invSWSeq`: if `w` has rank `d ≤ d'`, then
`invSWSeq d' w = invSWSeq d w`. -/
theorem invSWSeq_mono {d d' : ℕ} (hdd' : d ≤ d') (w : ∀ i : ℕ, A i)
    [hw : IsStiefelWhitneySeq d w] : invSWSeq d' w = invSWSeq d w := by
  funext r; induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero => simp
    | succ m =>
      rw [invSWSeq_succ, invSWSeq_succ]
      let term (k : ℕ) (j : Fin k) : A (m + 1) := if h : (j.1 + 1) + (m - j.1) = m + 1 then
        h ▸ GradedMonoid.GMul.mul (w (j.1 + 1)) (invSWSeq k w (m - j.1)) else 0
      change ∑ j : Fin d', term d' j = ∑ j : Fin d, term d j
      have hcast : ∑ j : Fin d', term d' j =
          ∑ j ∈ Finset.univ.image (Fin.castLE hdd'), term d' j := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
        have hdj : d < j.1 + 1 := by
          by_contra hle
          exact hnot (Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [term]; split_ifs with h
        · rw [hw.w_eq_zero_of_gt hdj, DirectSum.GNonUnitalNonAssocSemiring.zero_mul, eq_rec_zero_si]
        · rfl
      rw [hcast, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hdd' h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [term, Fin.val_castLE]
      split_ifs with h <;> [rw [ih (m - j.1) (Nat.lt_succ_of_le (Nat.sub_le m j.1))]; rfl]

@[simp, grind =] theorem invSWSeq_trivialSWSeq (d : ℕ) :
    invSWSeq d (trivialSWSeq (A := A)) = trivialSWSeq := funext fun r ↦ by
  rcases r with _ | m
  · simp
  · rw [invSWSeq_succ, trivialSWSeq_succ]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h <;>
      [rw [trivialSWSeq_succ, DirectSum.GNonUnitalNonAssocSemiring.zero_mul, eq_rec_zero_si]; rfl]

private lemma swWhitneySum_succ_eq_add_fin_sum {d : ℕ} {w w' : ∀ i : ℕ, A i}
    [hw : IsStiefelWhitneySeq d w] (m : ℕ) :
    swWhitneySum w w' (m + 1) = w' (m + 1) + ∑ j : Fin d,
      if h : (j.1 + 1) + (m - j.1) = m + 1 then
        h ▸ GradedMonoid.GMul.mul (w (j.1 + 1)) (w' (m - j.1)) else 0 := by
  rw [swWhitneySum_apply, Finset.sum_range_succ',
    show swWhitneyTerm w w' (m + 1) 0 = w' (m + 1) by
      rw [swWhitneyTerm_of_le _ _ (m + 1) 0 (Nat.zero_le _), hw.w_zero]
      exact gMul_one_left_si (m + 1) (w' (m + 1)),
    add_comm _ (w' (m + 1))]; congr 1; symm
  let g : ℕ → A (m + 1) := fun i ↦ if h : (i + 1) + (m - i) = m + 1 then
    h ▸ GradedMonoid.GMul.mul (w (i + 1)) (w' (m - i)) else 0
  have hrhs : (∑ j : Fin d, g j.1) = ∑ i ∈ Finset.range d, swWhitneyTerm w w' (m + 1) (i + 1) := by
    rw [Fin.sum_univ_eq_sum_range g d]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [g]
    by_cases him : i ≤ m
    · have h1 : (i + 1) + (m - i) = m + 1 := by omega
      have h2 : (i + 1) + (m + 1 - (i + 1)) = m + 1 := by omega
      rw [swWhitneyTerm_of_le _ _ (m + 1) (i + 1) (Nat.succ_le_succ him), dite_eq_left h1]
      exact gmul_congr_idx (w (i + 1)) w' (Nat.succ_sub_succ_eq_sub m i).symm h1 h2
    · rw [swWhitneyTerm_of_gt _ _ (m + 1) (i + 1) (by omega), dite_eq_right (fun h ↦ by omega)]
  change (∑ j : Fin d, g j.1) = _; rw [hrhs]
  by_cases hmd : m + 1 ≤ d
  · symm; refine Finset.sum_subset (Finset.range_mono hmd) fun i _ hnot ↦
      swWhitneyTerm_of_gt _ _ (m + 1) (i + 1) (by simp only [Finset.mem_range] at hnot; omega)
  · refine Finset.sum_subset (Finset.range_mono (by omega : d ≤ m + 1)) fun i hi hnot ↦ ?_
    rw [swWhitneyTerm_of_le _ _ (m + 1) (i + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi)),
      hw.w_eq_zero_of_gt (by simp only [Finset.mem_range] at hnot; omega),
      DirectSum.GNonUnitalNonAssocSemiring.zero_mul, eq_rec_zero_si]

variable [∀ i, Module (ZMod 2) (A i)]
/-- **Whitney sum inversion**: in a characteristic-`2` graded semiring, `w ⊕ invSWSeq d w = 1`. -/
theorem swWhitneySum_invSWSeq_eq_trivial {d : ℕ} (w : ∀ i : ℕ, A i)
    [hw : IsStiefelWhitneySeq d w] : swWhitneySum w (invSWSeq d w) = trivialSWSeq :=
  funext fun r ↦ match r with
  | 0 => by rw [swWhitneySum_zero, hw.w_zero, invSWSeq_zero, gMul_one_right_si, trivialSWSeq_zero]
  | m + 1 => by
    rw [swWhitneySum_succ_eq_add_fin_sum (d := d) m, ← invSWSeq_succ d w m, trivialSWSeq_succ]
    exact char_two_add_self (invSWSeq d w (m + 1))

/-- Degree-by-degree multiplicative inversion in `⨁ i, A i` up to any truncation `N`. -/
theorem totalStiefelWhitney_mul_totalStiefelWhitney_invSWSeq_apply_of_le {d : ℕ}
    (w : ∀ i : ℕ, A i) [IsStiefelWhitneySeq d w] (N : ℕ) {m : ℕ} (hm : m ≤ N) :
    (totalStiefelWhitney d w * totalStiefelWhitney N (invSWSeq d w)) m =
      (1 : ⨁ i : ℕ, A i) m := by
  let wN : ∀ i : ℕ, A i := fun i ↦ if i ≤ N then invSWSeq d w i else 0
  have hwN : IsStiefelWhitneySeq N wN := ⟨by simp [wN], fun hi ↦ by simp [wN, Nat.not_le.mpr hi]⟩
  have htot : totalStiefelWhitney N (invSWSeq d w) = totalStiefelWhitney N wN := by
    rw [totalStiefelWhitney_def, totalStiefelWhitney_def]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [wN, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)]
  rw [htot, ← totalStiefelWhitney_swWhitneySum (n₁ := d) (n₂ := N),
    totalStiefelWhitney_apply_of_le _ (le_trans hm (Nat.le_add_left N d))]
  have hsum_eq : swWhitneySum w wN m = swWhitneySum w (invSWSeq d w) m := by
    rw [swWhitneySum_apply, swWhitneySum_apply]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [swWhitneyTerm_of_le _ _ m i him, swWhitneyTerm_of_le _ _ m i him]
    simp only [wN, show m - i ≤ N by omega, ↓reduceIte]
  rw [hsum_eq, swWhitneySum_invSWSeq_eq_trivial w]; rcases m with _ | k
  · exact (DirectSum.of_eq_same 0 GradedMonoid.GOne.one).symm
  · exact (DirectSum.of_eq_of_ne 0 (k + 1) _ (Nat.succ_ne_zero k)).symm

/-- Right multiplicative inverse in `⨁ i, A i` when `A i` vanishes above degree `M`. -/
theorem totalStiefelWhitney_mul_totalStiefelWhitney_invSWSeq_eq_one_of_subsingleton {d M : ℕ}
    (w : ∀ i : ℕ, A i) [IsStiefelWhitneySeq d w] (hM : ∀ i : ℕ, M < i → Subsingleton (A i)) :
    totalStiefelWhitney d w * totalStiefelWhitney M (invSWSeq d w) = 1 := by
  ext m; by_cases hm : m ≤ M
  · exact totalStiefelWhitney_mul_totalStiefelWhitney_invSWSeq_apply_of_le w M hm
  · have := hM m (Nat.lt_of_not_ge hm); exact Subsingleton.elim _ _

/-- **Bounded-degree uniqueness of stable inverses**: if `w` has rank `d`, `w' 0 = 1`, and
`(w ⊕ w')_m = 0` for `1 ≤ m ≤ r`, then `w' m = invSWSeq d w m` for all `m ≤ r`. -/
theorem eq_invSWSeq_of_swWhitneySum_eq_zero {d r : ℕ} {w w' : ∀ i : ℕ, A i}
    [IsStiefelWhitneySeq d w] (hw'0 : w' 0 = GradedMonoid.GOne.one)
    (hvan : ∀ m : ℕ, 1 ≤ m → m ≤ r → swWhitneySum w w' m = 0) :
    ∀ m : ℕ, m ≤ r → w' m = invSWSeq d w m := by
  intro m hm; induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | k
    · exact hw'0.trans (invSWSeq_zero d w).symm
    · have h0 := hvan (k + 1) (Nat.succ_pos k) hm
      rw [swWhitneySum_succ_eq_add_fin_sum (d := d) k] at h0
      have hsum : (∑ j : Fin d, if h : (j.1 + 1) + (k - j.1) = k + 1 then
          h ▸ GradedMonoid.GMul.mul (w (j.1 + 1)) (w' (k - j.1)) else 0) =
          invSWSeq d w (k + 1) := by
        rw [invSWSeq_succ]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h <;> [rw [ih (k - j.1) (Nat.lt_succ_of_le (Nat.sub_le k j.1)) (by omega)];
          rfl]
      rw [hsum] at h0; exact char_two_eq_of_add_eq_zero h0

/-- **Global uniqueness of stable inverses**: if `w ⊕ w' = 1`, then `w' = invSWSeq d w`. -/
theorem eq_invSWSeq_of_swWhitneySum_eq_trivial {d : ℕ} {w w' : ∀ i : ℕ, A i}
    [hw : IsStiefelWhitneySeq d w] (hsum : swWhitneySum w w' = trivialSWSeq) :
    w' = invSWSeq d w := by
  have hw'0 : w' 0 = GradedMonoid.GOne.one := by
    have h0 := congrFun hsum 0; rw [swWhitneySum_zero, hw.w_zero, trivialSWSeq_zero] at h0
    exact (gMul_one_left_si 0 (w' 0)).symm.trans h0
  funext r; exact eq_invSWSeq_of_swWhitneySum_eq_zero hw'0 (fun m hm _ ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
    exact (congrFun hsum (k + 1)).trans (trivialSWSeq_succ k)) r le_rfl

/-- **Uniqueness from total Stiefel–Whitney inversion**: if `totalStiefelWhitney d w *
totalStiefelWhitney k w' = 1` in `⨁ i, A i`, then `w' = invSWSeq d w`. -/
theorem eq_invSWSeq_of_totalStiefelWhitney_mul_eq_one {d k : ℕ} {w w' : ∀ i : ℕ, A i}
    [IsStiefelWhitneySeq d w] [IsStiefelWhitneySeq k w']
    (hmul : totalStiefelWhitney d w * totalStiefelWhitney k w' = 1) : w' = invSWSeq d w := by
  apply eq_invSWSeq_of_swWhitneySum_eq_trivial (d := d); funext m
  have hcomp : totalStiefelWhitney (d + k) (swWhitneySum w w') m = (1 : ⨁ i : ℕ, A i) m := by
    rw [totalStiefelWhitney_swWhitneySum (n₁ := d) (n₂ := k), hmul]
  have : IsStiefelWhitneySeq (d + k) (swWhitneySum w w') :=
    IsStiefelWhitneySeq.swWhitneySum (n₁ := d) (n₂ := k)
  rw [IsStiefelWhitneySeq.totalStiefelWhitney_apply (n := d + k)] at hcomp; rw [hcomp]
  rcases m with _ | r
  · exact DirectSum.of_eq_same 0 GradedMonoid.GOne.one
  · exact DirectSum.of_eq_of_ne 0 (r + 1) _ (Nat.succ_ne_zero r)

/-- **Complement invariance**: any two stable complements of `w` have equal SW sequences. -/
theorem complement_swSeq_eq {d : ℕ} {w w₁' w₂' : ∀ i : ℕ, A i} [IsStiefelWhitneySeq d w]
    (h₁ : swWhitneySum w w₁' = trivialSWSeq) (h₂ : swWhitneySum w w₂' = trivialSWSeq) :
    w₁' = w₂' :=
  (eq_invSWSeq_of_swWhitneySum_eq_trivial (d := d) h₁).trans
    (eq_invSWSeq_of_swWhitneySum_eq_trivial (d := d) h₂).symm

/-- **Rank-bound obstruction**: if `w` admits a rank-`k` stable complement, `invSWSeq d w m = 0`
for every `m > k`. -/
theorem invSWSeq_eq_zero_of_rank_complement {d k : ℕ} {w w' : ∀ i : ℕ, A i}
    [IsStiefelWhitneySeq d w] [hw' : IsStiefelWhitneySeq k w']
    (hsum : swWhitneySum w w' = trivialSWSeq) {m : ℕ} (hm : k < m) : invSWSeq d w m = 0 := by
  rw [← eq_invSWSeq_of_swWhitneySum_eq_trivial (d := d) hsum]; exact hw'.w_eq_zero_of_gt hm

/-- **Trivial-summand splitting vanishing**: if a stable complement `w'` of `w` splits as
`swWhitneySum wF trivialSWSeq` for a rank-`r` sequence `wF`, then `w' m = invSWSeq d w m = 0` for
all `m > r`. -/
theorem invSWSeq_eq_zero_of_complement_splits_trivial {d r : ℕ} {w w' wF : ∀ i : ℕ, A i}
    [IsStiefelWhitneySeq d w] [hwF : IsStiefelWhitneySeq r wF]
    (hsplit : w' = swWhitneySum wF trivialSWSeq) (hsum : swWhitneySum w w' = trivialSWSeq)
    {m : ℕ} (hm : r < m) : w' m = 0 ∧ invSWSeq d w m = 0 := by
  rw [swWhitneySum_trivialSWSeq_right] at hsplit
  have h0 : w' m = 0 := by rw [hsplit]; exact hwF.w_eq_zero_of_gt hm
  exact ⟨h0, (congrFun (eq_invSWSeq_of_swWhitneySum_eq_trivial (d := d) hsum) m).symm.trans h0⟩
end InvSWSemiring

section InvSWComm
variable {A : ℕ → Type u} [∀ i, AddCommMonoid (A i)] [DirectSum.GCommSemiring A]
private lemma mul_sum_of_apply_eq_of_agree {z₁ z₂ : ⨁ i, A i} {c : ∀ i, A i} {m : ℕ}
    (hz : ∀ k ≤ m, z₁ k = z₂ k) :
    (z₁ * ∑ j ∈ Finset.range (m + 1), DirectSum.of A j (c j)) m =
      (z₂ * ∑ j ∈ Finset.range (m + 1), DirectSum.of A j (c j)) m := by
  have hcoord : ∀ (z : ⨁ i, A i) (j : ℕ) (d : A j), j ≤ m →
      (z * DirectSum.of A j d) m =
        (DirectSum.of A (m - j) (z (m - j)) * DirectSum.of A j d) m := fun z j d _ ↦ by
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      by_cases him : i = m - j
      · subst him; simp [DirectSum.of_eq_same]
      · rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne (i + j) m _ (by omega),
          DirectSum.of_eq_of_ne i (m - j) x (Ne.symm him), map_zero, zero_mul, DirectSum.zero_apply]
    | add u v hu hv =>
      rw [add_mul, DirectSum.add_apply, hu, hv, DirectSum.add_apply, map_add, add_mul,
        DirectSum.add_apply]
  simp only [Finset.mul_sum, DirectSum.sum_apply]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hcoord z₁ j (c j) hjm, hcoord z₂ j (c j) hjm, hz (m - j) (Nat.sub_le m j)]

private lemma swWhitneySum_comm (w₁ w₂ : ∀ i : ℕ, A i) : swWhitneySum w₁ w₂ = swWhitneySum w₂ w₁ :=
  funext fun m ↦ by rw [← swWhitneySum_eq_sum_of_mul_apply w₁ w₂ m m le_rfl,
    ← swWhitneySum_eq_sum_of_mul_apply w₂ w₁ m m le_rfl, mul_comm]

private lemma swWhitneySum_assoc (w₁ w₂ w₃ : ∀ i : ℕ, A i) :
    swWhitneySum (swWhitneySum w₁ w₂) w₃ = swWhitneySum w₁ (swWhitneySum w₂ w₃) := by
  funext m
  let S (a : ∀ i, A i) : ⨁ i, A i := ∑ i ∈ Finset.range (m + 1), DirectSum.of A i (a i)
  have hL : (S (swWhitneySum w₁ w₂) * S w₃) m = (S w₁ * S w₂ * S w₃) m :=
    mul_sum_of_apply_eq_of_agree fun k hk ↦ by
      rw [swWhitneySum_eq_sum_of_mul_apply w₁ w₂ m k hk]; exact totalStiefelWhitney_apply_of_le _ hk
  have hR : (S w₁ * S (swWhitneySum w₂ w₃)) m = (S w₁ * (S w₂ * S w₃)) m := by
    rw [mul_comm (S w₁), mul_comm (S w₁)]
    exact mul_sum_of_apply_eq_of_agree fun k hk ↦ by
      rw [swWhitneySum_eq_sum_of_mul_apply w₂ w₃ m k hk]; exact totalStiefelWhitney_apply_of_le _ hk
  rw [← swWhitneySum_eq_sum_of_mul_apply (swWhitneySum w₁ w₂) w₃ m m le_rfl,
    ← swWhitneySum_eq_sum_of_mul_apply w₁ (swWhitneySum w₂ w₃) m m le_rfl, hL, hR, mul_assoc]

variable [∀ i, Module (ZMod 2) (A i)]
/-- Left multiplicative inversion when `A i` vanishes above degree `M`. -/
theorem totalStiefelWhitney_invSWSeq_mul_totalStiefelWhitney_eq_one_of_subsingleton {d M : ℕ}
    (w : ∀ i : ℕ, A i) [IsStiefelWhitneySeq d w] (hM : ∀ i : ℕ, M < i → Subsingleton (A i)) :
    totalStiefelWhitney M (invSWSeq d w) * totalStiefelWhitney d w = 1 :=
  mul_comm (totalStiefelWhitney M (invSWSeq d w)) _ ▸
    totalStiefelWhitney_mul_totalStiefelWhitney_invSWSeq_eq_one_of_subsingleton w hM

/-- **Multiplicativity of `invSWSeq` under Whitney sum**:
`invSWSeq (d₁ + d₂) (swWhitneySum w₁ w₂) = swWhitneySum (invSWSeq d₁ w₁) (invSWSeq d₂ w₂)`. -/
theorem invSWSeq_swWhitneySum {d₁ d₂ : ℕ} (w₁ w₂ : ∀ i : ℕ, A i)
    [IsStiefelWhitneySeq d₁ w₁] [IsStiefelWhitneySeq d₂ w₂] :
    invSWSeq (d₁ + d₂) (swWhitneySum w₁ w₂) = swWhitneySum (invSWSeq d₁ w₁) (invSWSeq d₂ w₂) := by
  have : IsStiefelWhitneySeq (d₁ + d₂) (swWhitneySum w₁ w₂) :=
    IsStiefelWhitneySeq.swWhitneySum (n₁ := d₁) (n₂ := d₂)
  symm; apply eq_invSWSeq_of_swWhitneySum_eq_trivial (d := d₁ + d₂)
  rw [swWhitneySum_assoc, ← swWhitneySum_assoc w₂, swWhitneySum_comm w₂ (invSWSeq d₁ w₁),
    swWhitneySum_assoc, ← swWhitneySum_assoc, swWhitneySum_invSWSeq_eq_trivial w₁,
    swWhitneySum_invSWSeq_eq_trivial w₂, swWhitneySum_trivialSWSeq_left]
end InvSWComm

section UniversalDualEval
variable {A : ℕ → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module (ZMod 2) (A i)]
  [DirectSum.GCommRing A] [DirectSum.GAlgebra (ZMod 2) A]
/-- **Universal dual polynomial evaluation**: in `⨁ i, A i`, `DirectSum.of A r (invSWSeq d w r)`
equals the evaluation of `dualSWPoly d r` at `w 1, …, w d`. -/
theorem of_invSWSeq_eq_aeval_dualSWPoly (d : ℕ) (w : ∀ i : ℕ, A i) (r : ℕ) :
    DirectSum.of A r (invSWSeq d w r) =
      MvPolynomial.aeval (fun j : Fin d ↦ DirectSum.of A (j.1 + 1) (w (j.1 + 1)))
        (dualSWPoly d r) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    rcases r with _ | m
    · rw [invSWSeq_zero, dualSWPoly_zero, map_one]; rfl
    · rw [invSWSeq_succ, dualSWPoly_succ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjm : j.1 ≤ m
      · rw [dite_eq_left (by omega : (j.1 + 1) + (m - j.1) = m + 1), ite_eq_left hjm,
          of_eq_rec_si, ← DirectSum.of_mul_of, map_mul, aeval_X,
          ih (m - j.1) (Nat.lt_succ_of_le (Nat.sub_le m j.1))]
      · rw [dite_eq_right (fun h ↦ absurd h (by omega)), ite_eq_right hjm, map_zero, map_zero]
end UniversalDualEval

/-! ### 2. Abstract graded models and truncated polynomial sharpness algebras -/

section AbstractGradedModels
section ModelDefs
variable {A : ℕ → Type u} [∀ i, AddCommMonoid (A i)] [DirectSum.GSemiring A]
/-- Rank-`1` Stiefel–Whitney sequence `1 + x` determined by a degree-`1` class `x : A 1`. -/
@[expose] def lineSWSeq (x : A 1) : ∀ i : ℕ, A i | 0 => GradedMonoid.GOne.one | 1 => x | _ + 2 => 0

@[simp, grind =] theorem lineSWSeq_zero (x : A 1) : lineSWSeq x 0 = GradedMonoid.GOne.one := rfl

@[simp, grind =] theorem lineSWSeq_one (x : A 1) : lineSWSeq x 1 = x := rfl

@[simp, grind =] theorem lineSWSeq_add_two (x : A 1) (n : ℕ) : lineSWSeq x (n + 2) = 0 := rfl

/-- `lineSWSeq x` is a rank-`1` Stiefel–Whitney sequence. -/
instance instIsStiefelWhitneySeqLine (x : A 1) : IsStiefelWhitneySeq 1 (lineSWSeq x) :=
  ⟨rfl, fun {i} hi ↦ by match i with | 0 | 1 => omega | _ + 2 => rfl⟩

/-- Rank-`2` orientable Stiefel–Whitney sequence `1 + x` determined by `x : A 2`. -/
@[expose] def singleDegTwoSWSeq (x : A 2) : ∀ i : ℕ, A i
  | 0 => GradedMonoid.GOne.one | 2 => x | 1 => 0 | _ + 3 => 0

@[simp, grind =] theorem singleDegTwoSWSeq_zero (x : A 2) :
    singleDegTwoSWSeq x 0 = GradedMonoid.GOne.one := rfl

@[simp, grind =] theorem singleDegTwoSWSeq_one (x : A 2) : singleDegTwoSWSeq x 1 = 0 := rfl

@[simp, grind =] theorem singleDegTwoSWSeq_two (x : A 2) : singleDegTwoSWSeq x 2 = x := rfl

@[simp, grind =] theorem singleDegTwoSWSeq_add_three (x : A 2) (n : ℕ) :
    singleDegTwoSWSeq x (n + 3) = 0 := rfl

/-- `singleDegTwoSWSeq x` is a Stiefel–Whitney sequence of every rank `d ≥ 2`. -/
theorem isStiefelWhitneySeq_singleDegTwoSWSeq {d : ℕ} (hd : 2 ≤ d) (x : A 2) :
    IsStiefelWhitneySeq d (singleDegTwoSWSeq x) :=
  ⟨rfl, fun {i} hi ↦ by match i with | 0 | 1 | 2 => omega | _ + 3 => rfl⟩

/-- `singleDegTwoSWSeq x` is orientable. -/
instance instIsOrientableSWSingleDegTwo (x : A 2) : IsOrientableSW (singleDegTwoSWSeq x) := ⟨rfl⟩

/-- The rank-`3` orientable Whitney sum `w(ξ₁ ⊕ ξ₂ ⊕ (ξ₁ ⊗ ξ₂))` for degree-`1` classes `x, y`. -/
@[expose] def rp1Rp2SWSeq (x y : A 1) : ∀ i : ℕ, A i :=
  swWhitneySum (swWhitneySum (lineSWSeq x) (lineSWSeq y)) (lineSWSeq (x + y))

theorem rp1Rp2SWSeq_def (x y : A 1) :
    rp1Rp2SWSeq x y = swWhitneySum (swWhitneySum (lineSWSeq x) (lineSWSeq y)) (lineSWSeq (x + y)) :=
  rfl

/-- `rp1Rp2SWSeq x y` is a rank-`3` Stiefel–Whitney sequence. -/
instance instIsStiefelWhitneySeqRp1Rp2 (x y : A 1) : IsStiefelWhitneySeq 3 (rp1Rp2SWSeq x y) := by
  have : IsStiefelWhitneySeq 2 (swWhitneySum (lineSWSeq x) (lineSWSeq y)) :=
    IsStiefelWhitneySeq.swWhitneySum (n₁ := 1) (n₂ := 1)
  exact IsStiefelWhitneySeq.swWhitneySum (n₁ := 2) (n₂ := 1)

/-- The rank-`5` orientable Whitney sum `w(ξ₁ ⊕ ξ₂ ⊕ (ξ₁ ⊗ ξ₂) ⊕ ξ₃)`. -/
@[expose] def rp1Rp2CptSWSeq (x y : A 1) (z : A 2) : ∀ i : ℕ, A i :=
  swWhitneySum (rp1Rp2SWSeq x y) (singleDegTwoSWSeq z)

theorem rp1Rp2CptSWSeq_def (x y : A 1) (z : A 2) :
    rp1Rp2CptSWSeq x y z = swWhitneySum (rp1Rp2SWSeq x y) (singleDegTwoSWSeq z) := rfl

/-- `rp1Rp2CptSWSeq x y z` is a rank-`5` Stiefel–Whitney sequence. -/
instance instIsStiefelWhitneySeqRp1Rp2Cpt (x y : A 1) (z : A 2) :
    IsStiefelWhitneySeq 5 (rp1Rp2CptSWSeq x y z) := by
  have := isStiefelWhitneySeq_singleDegTwoSWSeq le_rfl z
  exact IsStiefelWhitneySeq.swWhitneySum (n₁ := 3) (n₂ := 2)
end ModelDefs

section ModelGCommSemiring
variable {A : ℕ → Type u} [∀ i, AddCommMonoid (A i)] [DirectSum.GCommSemiring A]
private lemma invSWSeq_singleDegTwo_step (x : A 2) (r : ℕ) :
    invSWSeq 2 (singleDegTwoSWSeq x) (r + 2) =
      (Nat.add_comm 2 r ▸ GradedMonoid.GMul.mul x (invSWSeq 2 (singleDegTwoSWSeq x) r)) := by
  have h1 : 2 + (r + 1 - 1) = r + 2 := by omega
  rw [invSWSeq_succ, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, singleDegTwoSWSeq_one, singleDegTwoSWSeq_two,
    DirectSum.GNonUnitalNonAssocSemiring.zero_mul, eq_rec_zero_si]
  rw [show (if h : 1 + (r + 1 - 0) = r + 2 then (0 : A (r + 2)) else 0) = 0 by split_ifs <;> rfl,
    zero_add, dite_eq_left h1]
  exact gmul_congr_idx x (invSWSeq 2 (singleDegTwoSWSeq x)) (by omega) h1 (Nat.add_comm 2 r)

/-- In every odd degree `2 * j + 1`, the inverse sequence of `singleDegTwoSWSeq x` vanishes. -/
theorem invSWSeq_singleDegTwoSWSeq_odd {d : ℕ} (hd : 2 ≤ d) (x : A 2) (j : ℕ) :
    invSWSeq d (singleDegTwoSWSeq x) (2 * j + 1) = 0 := by
  have := isStiefelWhitneySeq_singleDegTwoSWSeq le_rfl x
  rw [invSWSeq_mono hd (singleDegTwoSWSeq x)]; induction j with
  | zero => simp [invSWSeq_one_of_pos (by decide : 1 ≤ 2)]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, invSWSeq_singleDegTwo_step, ih,
      DirectSum.GNonUnitalNonAssocSemiring.mul_zero, eq_rec_zero_si]

/-- **Complex projective inverse Stiefel–Whitney calculation**: for `2 ≤ d` and every `j : ℕ`,
`DirectSum.of A (2 * j) (invSWSeq d (singleDegTwoSWSeq x) (2 * j)) = (DirectSum.of A 2 x) ^ j`. -/
theorem of_invSWSeq_singleDegTwoSWSeq_even {d : ℕ} (hd : 2 ≤ d) (x : A 2) (j : ℕ) :
    DirectSum.of A (2 * j) (invSWSeq d (singleDegTwoSWSeq x) (2 * j)) =
      (DirectSum.of A 2 x) ^ j := by
  have := isStiefelWhitneySeq_singleDegTwoSWSeq le_rfl x
  rw [invSWSeq_mono hd (singleDegTwoSWSeq x)]; induction j with
  | zero => simp; rfl
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, invSWSeq_singleDegTwo_step, of_eq_rec_si,
      ← DirectSum.of_mul_of, ih, pow_succ']

private lemma totalStiefelWhitney_rp1Rp2SWSeq (x y : A 1) :
    totalStiefelWhitney 3 (rp1Rp2SWSeq x y) =
      (1 + DirectSum.of A 1 x) * (1 + DirectSum.of A 1 y) *
        (1 + DirectSum.of A 1 x + DirectSum.of A 1 y) := by
  have hline : ∀ u : A 1, totalStiefelWhitney 1 (lineSWSeq u) = 1 + DirectSum.of A 1 u := fun u ↦ by
    rw [totalStiefelWhitney_def, Finset.sum_range_succ, Finset.sum_range_one]; rfl
  have : IsStiefelWhitneySeq 2 (swWhitneySum (lineSWSeq x) (lineSWSeq y)) :=
    IsStiefelWhitneySeq.swWhitneySum (n₁ := 1) (n₂ := 1)
  rw [rp1Rp2SWSeq_def, totalStiefelWhitney_swWhitneySum (n₁ := 2) (n₂ := 1),
    totalStiefelWhitney_swWhitneySum (n₁ := 1) (n₂ := 1), hline, hline, hline, map_add, add_assoc]
end ModelGCommSemiring

variable {A : ℕ → Type u} [∀ i, AddCommMonoid (A i)] [∀ i, Module (ZMod 2) (A i)]
  [DirectSum.GCommSemiring A]
/-- `rp1Rp2SWSeq x y` is orientable (`w₁ = x + y + (x + y) = 0`). -/
instance instIsOrientableSWRp1Rp2 (x y : A 1) : IsOrientableSW (rp1Rp2SWSeq x y) where
  w_one_eq_zero := by
    have : IsStiefelWhitneySeq 2 (swWhitneySum (lineSWSeq x) (lineSWSeq y)) :=
      IsStiefelWhitneySeq.swWhitneySum (n₁ := 1) (n₂ := 1)
    rw [rp1Rp2SWSeq_def, swWhitneySum_one (n₁ := 2) (n₂ := 1),
      swWhitneySum_one (n₁ := 1) (n₂ := 1), lineSWSeq_one, lineSWSeq_one, lineSWSeq_one]
    exact char_two_add_self (x + y)

private lemma totalStiefelWhitney_rp1Rp2SWSeq_of_sq_zero {x y : A 1}
    (hx2 : (DirectSum.of A 1 x) ^ 2 = 0) :
    totalStiefelWhitney 3 (rp1Rp2SWSeq x y) =
      1 + DirectSum.of A 1 x * DirectSum.of A 1 y + (DirectSum.of A 1 y) ^ 2 +
        DirectSum.of A 1 x * (DirectSum.of A 1 y) ^ 2 := by
  have h2 : ∀ z : ⨁ i : ℕ, A i, z + z = 0 := fun z ↦ by ext i; exact char_two_add_self (z i)
  let X := DirectSum.of A 1 x; let Y := DirectSum.of A 1 y
  have hX2 : X * X = 0 := by simpa [sq] using hx2
  rw [totalStiefelWhitney_rp1Rp2SWSeq]
  change (1 + X) * (1 + Y) * (1 + X + Y) = 1 + X * Y + Y ^ 2 + X * Y ^ 2
  calc (1 + X) * (1 + Y) * (1 + X + Y)
      = (1 + (X + X) + (Y + Y) + X * X + Y * Y + (X * Y + X * Y)) +
          (X * Y + X * X * Y + X * Y * Y) := by ring
    _ = 1 + X * Y + Y ^ 2 + X * Y ^ 2 := by
          rw [h2 X, h2 Y, h2 (X * Y), hX2, mul_assoc X Y Y, sq]; ring

/-- Under `x ^ 2 = 0`, the degree-`2` class of `rp1Rp2SWSeq x y` is `x y + y ^ 2`. -/
theorem of_rp1Rp2SWSeq_two {x y : A 1} (hx2 : (DirectSum.of A 1 x) ^ 2 = 0) :
    DirectSum.of A 2 (rp1Rp2SWSeq x y 2) =
      DirectSum.of A 1 x * DirectSum.of A 1 y + (DirectSum.of A 1 y) ^ 2 := by
  have hdeg2 := congrArg (fun p : ⨁ i : ℕ, A i ↦ DirectSum.of A 2 (p 2))
    (totalStiefelWhitney_rp1Rp2SWSeq_of_sq_zero (x := x) (y := y) hx2)
  rw [totalStiefelWhitney_apply_of_le _ (by decide : 2 ≤ 3)] at hdeg2
  refine hdeg2.trans ?_; simp only [DirectSum.add_apply, sq, DirectSum.of_mul_of, map_add]
  rw [show (1 : ⨁ i : ℕ, A i) 2 = 0 from DirectSum.of_eq_of_ne 0 2 _ (by decide),
    show (DirectSum.of A (1 + (1 + 1))
      (GradedMonoid.GMul.mul x (GradedMonoid.GMul.mul y y))) 2 = 0 from
      DirectSum.of_eq_of_ne 3 2 _ (by decide),
    map_zero, zero_add, add_zero, DirectSum.of_eq_same, DirectSum.of_eq_same]

/-- Under `x ^ 2 = 0`, the degree-`3` class of `rp1Rp2SWSeq x y` is `x y ^ 2`. -/
theorem of_rp1Rp2SWSeq_three {x y : A 1} (hx2 : (DirectSum.of A 1 x) ^ 2 = 0) :
    DirectSum.of A 3 (rp1Rp2SWSeq x y 3) = DirectSum.of A 1 x * (DirectSum.of A 1 y) ^ 2 := by
  have hdeg3 := congrArg (fun p : ⨁ i : ℕ, A i ↦ DirectSum.of A 3 (p 3))
    (totalStiefelWhitney_rp1Rp2SWSeq_of_sq_zero (x := x) (y := y) hx2)
  rw [totalStiefelWhitney_apply_of_le _ le_rfl] at hdeg3
  refine hdeg3.trans ?_; simp only [DirectSum.add_apply, sq, DirectSum.of_mul_of, map_add]
  have h3 : (DirectSum.of A (1 + (1 + 1))
      (GradedMonoid.GMul.mul x (GradedMonoid.GMul.mul y y))) 3 =
        GradedMonoid.GMul.mul x (GradedMonoid.GMul.mul y y) := DirectSum.of_eq_same 3 _
  rw [show (1 : ⨁ i : ℕ, A i) 3 = 0 from DirectSum.of_eq_of_ne 0 3 _ (by decide),
    show (DirectSum.of A (1 + 1) (GradedMonoid.GMul.mul x y)) 3 = 0 from
      DirectSum.of_eq_of_ne 2 3 _ (by decide),
    show (DirectSum.of A (1 + 1) (GradedMonoid.GMul.mul y y)) 3 = 0 from
      DirectSum.of_eq_of_ne 2 3 _ (by decide),
    h3, map_zero, add_zero, add_zero, zero_add]; rfl

/-- Under `x ^ 2 = 0` and `y ^ 3 = 0`, `(totalStiefelWhitney 3 (rp1Rp2SWSeq x y)) ^ 2 = 1`. -/
theorem totalStiefelWhitney_rp1Rp2SWSeq_sq {x y : A 1}
    (hx2 : (DirectSum.of A 1 x) ^ 2 = 0) (hy3 : (DirectSum.of A 1 y) ^ 3 = 0) :
    (totalStiefelWhitney 3 (rp1Rp2SWSeq x y)) ^ 2 = 1 := by
  have h2 : ∀ z : ⨁ i : ℕ, A i, z + z = 0 := fun z ↦ by ext i; exact char_two_add_self (z i)
  have hsq_add : ∀ a b : ⨁ i : ℕ, A i, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    calc (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2 (a * b), add_zero]
  have hy4 : ((DirectSum.of A 1 y) ^ 2) ^ 2 = 0 := by
    calc ((DirectSum.of A 1 y) ^ 2) ^ 2 = (DirectSum.of A 1 y) ^ 3 * DirectSum.of A 1 y := by ring
      _ = 0 := by rw [hy3, zero_mul]
  rw [totalStiefelWhitney_rp1Rp2SWSeq_of_sq_zero hx2, hsq_add, hsq_add, hsq_add, one_pow,
    mul_pow, hx2, zero_mul, add_zero, mul_pow, hx2, zero_mul, hy4, add_zero, add_zero]

/-- **Self-inversion of `rp1Rp2SWSeq`**: under `x ^ 2 = 0` and `y ^ 3 = 0`, for every `3 ≤ d`,
`invSWSeq d (rp1Rp2SWSeq x y) = rp1Rp2SWSeq x y`. -/
theorem invSWSeq_rp1Rp2SWSeq {d : ℕ} (hd : 3 ≤ d) {x y : A 1}
    (hx2 : (DirectSum.of A 1 x) ^ 2 = 0) (hy3 : (DirectSum.of A 1 y) ^ 3 = 0) :
    invSWSeq d (rp1Rp2SWSeq x y) = rp1Rp2SWSeq x y := by
  rw [invSWSeq_mono hd (rp1Rp2SWSeq x y)]
  exact (eq_invSWSeq_of_totalStiefelWhitney_mul_eq_one (d := 3) (k := 3)
    (by rw [← sq]; exact totalStiefelWhitney_rp1Rp2SWSeq_sq hx2 hy3)).symm

/-- `rp1Rp2CptSWSeq x y z` is orientable. -/
instance instIsOrientableSWRp1Rp2Cpt (x y : A 1) (z : A 2) :
    IsOrientableSW (rp1Rp2CptSWSeq x y z) := by
  have := isStiefelWhitneySeq_singleDegTwoSWSeq le_rfl z
  exact (isOrientableSW_swWhitneySum_iff_right (n₁ := 3) (n₂ := 2)).2 inferInstance

/-- **`ℝP^1 × ℝP^2 × ℂP^t` inverse Stiefel–Whitney calculation**: under `x ^ 2 = 0` and `y ^ 3 = 0`,
for `5 ≤ d`, `DirectSum.of A (2 * t + 3) (invSWSeq d (rp1Rp2CptSWSeq x y z) (2 * t + 3)) =
x y ^ 2 z ^ t`. -/
theorem of_invSWSeq_rp1Rp2CptSWSeq {d : ℕ} (hd : 5 ≤ d) {x y : A 1} (z : A 2)
    (hx2 : (DirectSum.of A 1 x) ^ 2 = 0) (hy3 : (DirectSum.of A 1 y) ^ 3 = 0) (t : ℕ) :
    DirectSum.of A (2 * t + 3) (invSWSeq d (rp1Rp2CptSWSeq x y z) (2 * t + 3)) =
      DirectSum.of A 1 x * (DirectSum.of A 1 y) ^ 2 * (DirectSum.of A 2 z) ^ t := by
  have := isStiefelWhitneySeq_singleDegTwoSWSeq le_rfl z
  rw [invSWSeq_mono hd (rp1Rp2CptSWSeq x y z), rp1Rp2CptSWSeq_def,
    invSWSeq_swWhitneySum (d₁ := 3) (d₂ := 2), invSWSeq_rp1Rp2SWSeq le_rfl hx2 hy3,
    swWhitneySum_apply]
  have hsingle : ∑ i ∈ Finset.range (2 * t + 3 + 1),
        swWhitneyTerm (rp1Rp2SWSeq x y) (invSWSeq 2 (singleDegTwoSWSeq z)) (2 * t + 3) i =
      swWhitneyTerm (rp1Rp2SWSeq x y) (invSWSeq 2 (singleDegTwoSWSeq z)) (2 * t + 3) 3 := by
    refine Finset.sum_eq_single 3 (fun i hi hne ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)
    rw [swWhitneyTerm_of_le _ _ _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    have hz_odd : ∀ (k m : ℕ) (hm : m = 2 * k + 1) (h : i + m = 2 * t + 3),
        h ▸ GradedMonoid.GMul.mul (rp1Rp2SWSeq x y i) (invSWSeq 2 (singleDegTwoSWSeq z) m) = 0 := by
      rintro k m rfl h; rw [invSWSeq_singleDegTwoSWSeq_odd le_rfl z k,
        DirectSum.GNonUnitalNonAssocSemiring.mul_zero, eq_rec_zero_si]
    rcases Nat.lt_trichotomy i 3 with hlt | rfl | hgt
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact hz_odd (t + 1) (2 * t + 3 - 0) (by omega) _
      · rw [(instIsOrientableSWRp1Rp2 x y).w_one_eq_zero,
          DirectSum.GNonUnitalNonAssocSemiring.zero_mul, eq_rec_zero_si]
      · exact hz_odd t (2 * t + 3 - 2) (by omega) _
    · exact absurd rfl hne
    · rw [(instIsStiefelWhitneySeqRp1Rp2 x y).w_eq_zero_of_gt hgt,
        DirectSum.GNonUnitalNonAssocSemiring.zero_mul, eq_rec_zero_si]
  rw [hsingle, swWhitneyTerm_of_le _ _ (2 * t + 3) 3 (by omega), of_eq_rec_si,
    ← DirectSum.of_mul_of, show 2 * t + 3 - 3 = 2 * t by omega,
    of_rp1Rp2SWSeq_three hx2, of_invSWSeq_singleDegTwoSWSeq_even le_rfl z t]
end AbstractGradedModels

section ConcreteQuotientModels
/-- **Monomial nonvanishing modulo pure-power ideals**: over any nontrivial commutative ring `R`, if
`d i < bound i` for all `i : σ`, then `monomial d 1 ∉ Ideal.span {X i ^ bound i | i : σ}`. -/
theorem monomial_notMem_span_X_pow {σ R : Type*} [CommRing R] [Nontrivial R]
    (bound : σ → ℕ) (d : σ →₀ ℕ) (hd : ∀ i, d i < bound i) :
    MvPolynomial.monomial d (1 : R) ∉
      Ideal.span (Set.range fun i : σ ↦ (MvPolynomial.X i : MvPolynomial σ R) ^ bound i) := by
  classical
  have hvan : ∀ q ∈ Ideal.span (Set.range fun i : σ ↦
      (MvPolynomial.X i : MvPolynomial σ R) ^ bound i),
      ∀ e : σ →₀ ℕ, (∀ i, e i < bound i) → q.coeff e = 0 := fun q hq ↦ by
    refine Submodule.span_induction ?_ (fun _ _ ↦ by simp)
      (fun _ _ _ _ ha hb e he ↦ by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha e he, hb e he, add_zero])
      (fun r a _ ha e he ↦ by
        rw [smul_eq_mul, coeff_mul]; exact Finset.sum_eq_zero fun ab hab ↦ by
          rw [ha ab.2 (fun i ↦ lt_of_le_of_lt
            (by rw [← Finset.mem_antidiagonal.mp hab, Finsupp.add_apply]; omega) (he i)), mul_zero])
      hq
    rintro _ ⟨i, rfl⟩ e he; dsimp only; rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right]
    intro hEq; have hi := congrFun (congrArg DFunLike.coe hEq) i
    simp only [Finsupp.single_eq_same] at hi; exact (he i).ne' hi
  intro hmem; have h0 := hvan _ hmem d hd
  rw [coeff_monomial, ite_eq_left rfl] at h0; exact one_ne_zero h0

/-- Pure-power ideal `Ideal.span (Set.range fun i ↦ X i ^ bound i)` in `MvPolynomial σ (ZMod 2)`. -/
@[expose] noncomputable def purePowerIdeal {σ : Type*} (bound : σ → ℕ) :
    Ideal (MvPolynomial σ (ZMod 2)) :=
  Ideal.span (Set.range fun i : σ ↦ (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) ^ bound i)

/-- Weighted homogeneous quotient piece of `MvPolynomial σ (ZMod 2) ⧸ purePowerIdeal bound`. -/
noncomputable abbrev purePowerGradedPiece {σ : Type*} (wt bound : σ → ℕ) (i : ℕ) :
    Submodule (ZMod 2) (MvPolynomial σ (ZMod 2) ⧸ purePowerIdeal bound) :=
  TauCeti.GradedAlgebra.quotientPiece (weightedHomogeneousSubmodule (ZMod 2) wt)
    (purePowerIdeal bound) i

/-- Graded generator `X̄ j` in degree `wt j` of `purePowerGradedPiece wt bound`. -/
@[expose] noncomputable def purePowerGradedGen {σ : Type*} (wt bound : σ → ℕ) (j : σ) :
    purePowerGradedPiece wt bound (wt j) :=
  ⟨Ideal.Quotient.mk (purePowerIdeal bound) (MvPolynomial.X j),
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (isWeightedHomogeneous_X (ZMod 2) wt j)⟩

private lemma purePowerGradedGen_pow_eq_zero {σ : Type*} (wt bound : σ → ℕ) (j : σ) :
    let _ := weightedGradedAlgebra (ZMod 2) wt
    let _ : SetLike.GradedMonoid (purePowerGradedPiece wt bound) := inferInstance
    (DirectSum.of (fun i ↦ purePowerGradedPiece wt bound i) (wt j)
      (purePowerGradedGen wt bound j)) ^ bound j = 0 := by
  let _ := weightedGradedAlgebra (ZMod 2) wt
  let _ : SetLike.GradedMonoid (purePowerGradedPiece wt bound) := inferInstance
  let _ : DirectSum.GCommSemiring fun i ↦ ↥(purePowerGradedPiece wt bound i) :=
    SetLike.gcommSemiring _
  have hhom : (purePowerIdeal bound).IsHomogeneous (weightedHomogeneousSubmodule (ZMod 2) wt) :=
    Ideal.homogeneous_span _ _ fun _ ⟨i, hi⟩ ↦
      ⟨bound i * wt i, hi ▸ by simpa [smul_eq_mul] using
        IsWeightedHomogeneous.pow (isWeightedHomogeneous_X (ZMod 2) wt i) (bound i)⟩
  apply (TauCeti.GradedAlgebra.isInternal_quotientPiece
    (weightedHomogeneousSubmodule (ZMod 2) wt) (purePowerIdeal bound) hhom).1
  rw [map_zero]; change DirectSum.coeRingHom (purePowerGradedPiece wt bound) _ = 0
  rw [map_pow, DirectSum.coeRingHom_of]; change (Ideal.Quotient.mk _ _) ^ bound j = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span ⟨j, rfl⟩

/-- Nonvanishing of the top generator `X ^ k` in `(ZMod 2)[X] ⧸ Ideal.span {X ^ (k + 1)}`. -/
theorem cpQuot_X_pow_ne_zero (k : ℕ) :
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ (k + 1)})
      Polynomial.X) ^ k ≠ 0 := by
  rw [← map_pow, ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff]
  intro h; have h0 := h k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_X_pow_self] at h0; exact one_ne_zero h0

/-- Degree-`i` graded piece of `(ZMod 2)[X₀] / (X₀^{k+1})` where `deg X₀ = 2`. -/
noncomputable abbrev cpGradedPiece (k : ℕ) (i : ℕ) :
    Submodule (ZMod 2)
      (MvPolynomial (Fin 1) (ZMod 2) ⧸ purePowerIdeal (fun _ : Fin 1 ↦ k + 1)) :=
  purePowerGradedPiece (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ k + 1) i

/-- The degree-`2` generator `x̄` of `cpGradedPiece k`. -/
noncomputable abbrev cpGradedGen (k : ℕ) : cpGradedPiece k 2 :=
  purePowerGradedGen (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ k + 1) 0

/-- In `(ZMod 2)[x] / (x^{k+1})` (`deg x = 2`), `invSWSeq d (1 + x) (2 * k) ≠ 0` for `d ≥ 2`. -/
theorem cpGradedInvSW_ne_zero {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    let _ := weightedGradedAlgebra (ZMod 2) (fun _ : Fin 1 ↦ 2)
    let _ : SetLike.GradedMonoid (cpGradedPiece k) := inferInstance
    invSWSeq (A := fun i ↦ cpGradedPiece k i) d
      (singleDegTwoSWSeq (cpGradedGen k)) (2 * k) ≠ 0 := by
  let _ := weightedGradedAlgebra (ZMod 2) (fun _ : Fin 1 ↦ 2)
  let _ : SetLike.GradedMonoid (cpGradedPiece k) := inferInstance
  let _ : DirectSum.GCommSemiring fun i ↦ ↥(cpGradedPiece k i) := SetLike.gcommSemiring _
  dsimp only; intro hinv
  have hev := congrArg (DirectSum.coeRingHom (cpGradedPiece k))
    (of_invSWSeq_singleDegTwoSWSeq_even (A := fun i ↦ cpGradedPiece k i) hd (cpGradedGen k) k)
  simp only [DirectSum.coeRingHom_of, map_pow] at hev; rw [hinv, ZeroMemClass.coe_zero] at hev
  have hpow : (Ideal.Quotient.mk (purePowerIdeal (fun _ : Fin 1 ↦ k + 1))
      (MvPolynomial.X 0)) ^ k = 0 := hev.symm
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, X_pow_eq_monomial] at hpow
  exact monomial_notMem_span_X_pow (fun _ : Fin 1 ↦ k + 1) (Finsupp.single 0 k)
    (fun i ↦ by fin_cases i; simp) hpow

/-- The defining ideal `(x ^ 2, y ^ 3)` of the mod-`2` cohomology model of `ℝP^1 × ℝP^2`. -/
noncomputable abbrev rp1Rp2Ideal : Ideal (MvPolynomial (Fin 2) (ZMod 2)) :=
  purePowerIdeal (fun i : Fin 2 ↦ if i = 0 then 2 else 3)

/-- Nonvanishing of `x y ^ 2` in `(ZMod 2)[x, y] / (x ^ 2, y ^ 3)`. -/
theorem rp1Rp2Quot_top_ne_zero :
    Ideal.Quotient.mk rp1Rp2Ideal (MvPolynomial.X 0) *
      (Ideal.Quotient.mk rp1Rp2Ideal (MvPolynomial.X 1)) ^ 2 ≠ 0 := by
  intro h0; rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, X, X_pow_eq_monomial,
    monomial_mul_monomial, one_mul] at h0
  exact monomial_notMem_span_X_pow (fun i : Fin 2 ↦ if i = 0 then 2 else 3)
    (Finsupp.single 0 1 + Finsupp.single 1 2) (fun i ↦ by fin_cases i <;> simp) h0

/-- Degree-`i` graded piece of `(ZMod 2)[x, y] / (x ^ 2, y ^ 3)` with `deg x = deg y = 1`. -/
noncomputable abbrev rp1Rp2GradedPiece (i : ℕ) :
    Submodule (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2) ⧸ rp1Rp2Ideal) :=
  purePowerGradedPiece (fun _ : Fin 2 ↦ 1) (fun i : Fin 2 ↦ if i = 0 then 2 else 3) i

/-- The degree-`1` generator `x̄` of `rp1Rp2GradedPiece`. -/
noncomputable abbrev rp1Rp2GenX : rp1Rp2GradedPiece 1 :=
  purePowerGradedGen (fun _ : Fin 2 ↦ 1) (fun i : Fin 2 ↦ if i = 0 then 2 else 3) 0

/-- The degree-`1` generator `ȳ` of `rp1Rp2GradedPiece`. -/
noncomputable abbrev rp1Rp2GenY : rp1Rp2GradedPiece 1 :=
  purePowerGradedGen (fun _ : Fin 2 ↦ 1) (fun i : Fin 2 ↦ if i = 0 then 2 else 3) 1

/-- In `(ZMod 2)[x, y] / (x ^ 2, y ^ 3)`, `invSWSeq d (rp1Rp2SWSeq x̄ ȳ) 3 ≠ 0` for `d ≥ 3`. -/
theorem rp1Rp2GradedInvSW_three_ne_zero {d : ℕ} (hd : 3 ≤ d) :
    let _ := weightedGradedAlgebra (ZMod 2) (fun _ : Fin 2 ↦ (1 : ℕ))
    let _ : SetLike.GradedMonoid rp1Rp2GradedPiece := inferInstance
    invSWSeq (A := fun i ↦ rp1Rp2GradedPiece i) d (rp1Rp2SWSeq rp1Rp2GenX rp1Rp2GenY) 3 ≠ 0 := by
  let _ := weightedGradedAlgebra (ZMod 2) (fun _ : Fin 2 ↦ (1 : ℕ))
  let _ : SetLike.GradedMonoid rp1Rp2GradedPiece := inferInstance
  let _ : DirectSum.GCommSemiring fun i ↦ ↥(rp1Rp2GradedPiece i) := SetLike.gcommSemiring _
  have hx2 : (DirectSum.of (fun i ↦ rp1Rp2GradedPiece i) 1 rp1Rp2GenX) ^ 2 = 0 := by
    simpa using purePowerGradedGen_pow_eq_zero (fun _ : Fin 2 ↦ 1)
      (fun i : Fin 2 ↦ if i = 0 then 2 else 3) 0
  have hy3 : (DirectSum.of (fun i ↦ rp1Rp2GradedPiece i) 1 rp1Rp2GenY) ^ 3 = 0 := by
    simpa using purePowerGradedGen_pow_eq_zero (fun _ : Fin 2 ↦ 1)
      (fun i : Fin 2 ↦ if i = 0 then 2 else 3) 1
  dsimp only; intro hinv
  have hdeg : DirectSum.of (fun i ↦ rp1Rp2GradedPiece i) 3
      (invSWSeq (A := fun i ↦ rp1Rp2GradedPiece i) d (rp1Rp2SWSeq rp1Rp2GenX rp1Rp2GenY) 3) =
      DirectSum.of (fun i ↦ rp1Rp2GradedPiece i) 1 rp1Rp2GenX *
        (DirectSum.of (fun i ↦ rp1Rp2GradedPiece i) 1 rp1Rp2GenY) ^ 2 := by
    rw [invSWSeq_rp1Rp2SWSeq (A := fun i ↦ rp1Rp2GradedPiece i) hd hx2 hy3]
    exact of_rp1Rp2SWSeq_three (A := fun i ↦ rp1Rp2GradedPiece i) (y := rp1Rp2GenY) hx2
  have hev := congrArg (DirectSum.coeRingHom rp1Rp2GradedPiece) hdeg
  simp only [DirectSum.coeRingHom_of, map_mul, map_pow] at hev
  rw [hinv, ZeroMemClass.coe_zero] at hev; exact rp1Rp2Quot_top_ne_zero hev.symm

/-- Weight vector `(1, 1, 2)` for `(ZMod 2)[x, y, z] / (x ^ 2, y ^ 3, z ^ (t + 1))`. -/
@[expose] def rp1Rp2CptWeight : Fin 3 → ℕ := fun i ↦ if i = 2 then 2 else 1

/-- Pure-power bound `(2, 3, t + 1)` for `(ZMod 2)[x, y, z] / (x ^ 2, y ^ 3, z ^ (t + 1))`. -/
@[expose] def rp1Rp2CptBound (t : ℕ) : Fin 3 → ℕ :=
  fun i ↦ if i = 0 then 2 else if i = 1 then 3 else t + 1

/-- The defining ideal `(x ^ 2, y ^ 3, z ^ (t + 1))` of `ℝP^1 × ℝP^2 × ℂP^t`. -/
noncomputable abbrev rp1Rp2CptIdeal (t : ℕ) : Ideal (MvPolynomial (Fin 3) (ZMod 2)) :=
  purePowerIdeal (rp1Rp2CptBound t)

/-- Nonvanishing of `x y ^ 2 z ^ t` in `(ZMod 2)[x, y, z] / (x ^ 2, y ^ 3, z ^ (t + 1))`. -/
theorem rp1Rp2CptQuot_top_ne_zero (t : ℕ) :
    Ideal.Quotient.mk (rp1Rp2CptIdeal t) (MvPolynomial.X 0) *
      (Ideal.Quotient.mk (rp1Rp2CptIdeal t) (MvPolynomial.X 1)) ^ 2 *
      (Ideal.Quotient.mk (rp1Rp2CptIdeal t) (MvPolynomial.X 2)) ^ t ≠ 0 := by
  intro h0; rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, X,
    X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial,
    one_mul, one_mul] at h0
  exact monomial_notMem_span_X_pow (rp1Rp2CptBound t)
    (Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 t)
    (fun i ↦ by fin_cases i <;> simp [rp1Rp2CptBound]) h0

/-- Degree-`i` graded piece of `(ZMod 2)[x, y, z] / (x ^ 2, y ^ 3, z ^ (t + 1))`. -/
noncomputable abbrev rp1Rp2CptGradedPiece (t : ℕ) (i : ℕ) :
    Submodule (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2) ⧸ rp1Rp2CptIdeal t) :=
  purePowerGradedPiece rp1Rp2CptWeight (rp1Rp2CptBound t) i

/-- The degree-`1` generator `x̄` of `rp1Rp2CptGradedPiece t`. -/
noncomputable abbrev rp1Rp2CptGenX (t : ℕ) : rp1Rp2CptGradedPiece t 1 :=
  purePowerGradedGen rp1Rp2CptWeight (rp1Rp2CptBound t) 0

/-- The degree-`1` generator `ȳ` of `rp1Rp2CptGradedPiece t`. -/
noncomputable abbrev rp1Rp2CptGenY (t : ℕ) : rp1Rp2CptGradedPiece t 1 :=
  purePowerGradedGen rp1Rp2CptWeight (rp1Rp2CptBound t) 1

/-- The degree-`2` generator `z̄` of `rp1Rp2CptGradedPiece t`. -/
noncomputable abbrev rp1Rp2CptGenZ (t : ℕ) : rp1Rp2CptGradedPiece t 2 :=
  purePowerGradedGen rp1Rp2CptWeight (rp1Rp2CptBound t) 2

/-- In `(ZMod 2)[x, y, z] / (x^2, y^3, z^{t+1})`, the degree-`(2t + 3)` inverse Stiefel–Whitney
class of `rp1Rp2CptSWSeq x̄ ȳ z̄` is nonzero for every rank `d ≥ 5`. -/
theorem rp1Rp2CptGradedInvSW_ne_zero {d : ℕ} (hd : 5 ≤ d) (t : ℕ) :
    let _ := weightedGradedAlgebra (ZMod 2) rp1Rp2CptWeight
    let _ : SetLike.GradedMonoid (rp1Rp2CptGradedPiece t) := inferInstance
    invSWSeq (A := fun i ↦ rp1Rp2CptGradedPiece t i) d
      (rp1Rp2CptSWSeq (rp1Rp2CptGenX t) (rp1Rp2CptGenY t) (rp1Rp2CptGenZ t)) (2 * t + 3) ≠ 0 := by
  let _ := weightedGradedAlgebra (ZMod 2) rp1Rp2CptWeight
  let _ : SetLike.GradedMonoid (rp1Rp2CptGradedPiece t) := inferInstance
  let _ : DirectSum.GCommSemiring fun i ↦ ↥(rp1Rp2CptGradedPiece t i) := SetLike.gcommSemiring _
  have hx2 : (DirectSum.of (fun i ↦ rp1Rp2CptGradedPiece t i) 1 (rp1Rp2CptGenX t)) ^ 2 = 0 :=
    purePowerGradedGen_pow_eq_zero rp1Rp2CptWeight (rp1Rp2CptBound t) 0
  have hy3 : (DirectSum.of (fun i ↦ rp1Rp2CptGradedPiece t i) 1 (rp1Rp2CptGenY t)) ^ 3 = 0 :=
    purePowerGradedGen_pow_eq_zero rp1Rp2CptWeight (rp1Rp2CptBound t) 1
  dsimp only; intro hinv
  have hev := congrArg (DirectSum.coeRingHom (rp1Rp2CptGradedPiece t))
    (of_invSWSeq_rp1Rp2CptSWSeq (A := fun i ↦ rp1Rp2CptGradedPiece t i) hd (rp1Rp2CptGenZ t)
      hx2 hy3 t)
  simp only [DirectSum.coeRingHom_of, map_mul, map_pow] at hev
  rw [hinv, ZeroMemClass.coe_zero] at hev; exact rp1Rp2CptQuot_top_ne_zero t hev.symm
end ConcreteQuotientModels
end AlgebraicTopology

/-! ### 3. Topological mod-`2` cohomology specializations and mod-`2` reduction parity -/

namespace TopCat

section ModTwoCohomologySpecializations

/-- For any nonempty topological space `X`, degree-`0` mod-`2` singular cohomology is nontrivial. -/
theorem nontrivial_modTwoCohomology_zero_of_nonempty (X : TopCat.{0}) [Nonempty X] :
    Nontrivial (X.modTwoCohomology 0) := by
  have := X.nontrivial_modTwoCohomologyRing_of_nonempty
  refine ⟨⟨X.singularCohomologyOne (ZMod 2), 0, fun h0 ↦ one_ne_zero
    (α := X.ModTwoCohomologyRing) (by rw [TopCat.modTwoCohomologyRing_one, h0, map_zero])⟩⟩

/-- On a nonempty space `X`, `totalStiefelWhitney d w ≠ 0` for any Stiefel–Whitney sequence `w`
in `X.modTwoCohomology`. -/
theorem totalStiefelWhitney_ne_zero_of_isStiefelWhitneySeq {X : TopCat.{0}} [Nonempty X] {d : ℕ}
    (w : ∀ i, X.modTwoCohomology i) [hw : AlgebraicTopology.IsStiefelWhitneySeq d w] :
    AlgebraicTopology.totalStiefelWhitney d w ≠ 0 := by
  have := X.nontrivial_modTwoCohomologyRing_of_nonempty
  intro h0
  have hdeg0 := congrArg (fun x : X.ModTwoCohomologyRing ↦
    DirectSum.of X.modTwoCohomology 0 (x 0)) h0
  rw [AlgebraicTopology.totalStiefelWhitney_apply_of_le w (Nat.zero_le d), DirectSum.zero_apply,
    map_zero, hw.w_zero] at hdeg0
  exact one_ne_zero (α := X.ModTwoCohomologyRing) (by
    rw [TopCat.modTwoCohomologyRing_one]; exact hdeg0)

/-- Concrete `[Nontrivial]` manifold witness: `ModTwoCohomologyRing` of `TopCat.sphere m` is
nontrivial for every `m : ℕ`. -/
theorem nontrivial_modTwoCohomologyRing_sphere (m : ℕ) :
    Nontrivial (TopCat.sphere.{0} m).ModTwoCohomologyRing :=
  nontrivial_modTwoCohomologyRing_of_nonempty (TopCat.sphere.{0} m)

section CompactManifold

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [CompactSpace M]

/-- Above the manifold dimension `n`, mod-`2` singular cohomology of a compact `n`-manifold is a
subsingleton. -/
theorem subsingleton_modTwoCohomology_of_compactSpace {n i : ℕ}
    (hn : Module.finrank ℝ E = n) (hi : n < i) :
    Subsingleton ((TopCat.of M).modTwoCohomology i) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : ∀ V : ModuleCat.{0} (ZMod 2), CategoryTheory.HasProjectiveDimensionLE V 1 :=
    _root_.ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing
  ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_compactSpace (k := ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2)) (ModuleCat.of (ZMod 2) (ZMod 2)) hn hi)

/-- In the mod-`2` cohomology ring of a compact `n`-manifold, the truncated inverse
Stiefel–Whitney class is a two-sided multiplicative inverse of `totalStiefelWhitney d w`. -/
theorem totalStiefelWhitney_mul_invSWSeq_eq_one_of_compactSpace {n d : ℕ}
    (hn : Module.finrank ℝ E = n) (w : ∀ i, (TopCat.of M).modTwoCohomology i)
    [AlgebraicTopology.IsStiefelWhitneySeq d w] :
    AlgebraicTopology.totalStiefelWhitney d w *
        AlgebraicTopology.totalStiefelWhitney n (AlgebraicTopology.invSWSeq d w) = 1 :=
  AlgebraicTopology.totalStiefelWhitney_mul_totalStiefelWhitney_invSWSeq_eq_one_of_subsingleton w
    fun _ hi ↦ subsingleton_modTwoCohomology_of_compactSpace (M := M) (E := E) hn hi

/-- Left-inverse form of `totalStiefelWhitney_mul_invSWSeq_eq_one_of_compactSpace`. -/
theorem invSWSeq_mul_totalStiefelWhitney_eq_one_of_compactSpace {n d : ℕ}
    (hn : Module.finrank ℝ E = n) (w : ∀ i, (TopCat.of M).modTwoCohomology i)
    [AlgebraicTopology.IsStiefelWhitneySeq d w] :
    AlgebraicTopology.totalStiefelWhitney n (AlgebraicTopology.invSWSeq d w) *
        AlgebraicTopology.totalStiefelWhitney d w = 1 :=
  AlgebraicTopology.totalStiefelWhitney_invSWSeq_mul_totalStiefelWhitney_eq_one_of_subsingleton w
    fun _ hi ↦ subsingleton_modTwoCohomology_of_compactSpace (M := M) (E := E) hn hi

end CompactManifold
end ModTwoCohomologySpecializations

section ModTwoReduction
open CategoryTheory TauCeti

private noncomputable abbrev modTwoRes : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars.{0} (algebraMap ℤ (ZMod 2))

private noncomputable def modTwoToMod2 {A : ModuleCat.{0} (ZMod 2)} : modTwoRes.obj A →ₗ[ℤ] A where
  toFun x := (show A from x)
  map_add' _ _ := rfl
  map_smul' r x := by
    rw [RingHom.id_apply, ModuleCat.restrictScalars.smul_def]
    exact Int.cast_smul_eq_zsmul (ZMod 2) r (show A from x)

private noncomputable def modTwoCoeffMor :
    ModuleCat.of ℤ ℤ ⟶ modTwoRes.obj (ModuleCat.of (ZMod 2) (ZMod 2)) :=
  ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toIntLinearMap ≫
    (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod 2) (ZMod 2)).inv

private noncomputable def modTwoLinearYonedaRestrictIso
    (K : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ) :
    K.linearYonedaObj ℤ (ModuleCat.of (ZMod 2) (ZMod 2)) ≅
      (modTwoRes.mapHomologicalComplex (.up ℕ)).obj
        (K.linearYonedaObj (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦
    { hom := ConcreteCategory.ofHom
        (X := (K.linearYonedaObj ℤ (ModuleCat.of (ZMod 2) (ZMod 2))).X n)
        (Y := modTwoRes.obj ((K.linearYonedaObj (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))).X n))
        { toFun := fun φ ↦ φ, map_add' := fun _ _ ↦ rfl
          map_smul' := fun r φ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
            change r • φ.hom x = (r : ZMod 2) • φ.hom x
            exact (Int.cast_smul_eq_zsmul (ZMod 2) r (φ.hom x)).symm }
      inv := ConcreteCategory.ofHom
        (X := modTwoRes.obj ((K.linearYonedaObj (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))).X n))
        (Y := (K.linearYonedaObj ℤ (ModuleCat.of (ZMod 2) (ZMod 2))).X n)
        { toFun := fun φ ↦ φ, map_add' := fun _ _ ↦ rfl
          map_smul' := fun r φ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
            change (r : ZMod 2) • φ.hom x = r • φ.hom x
            exact Int.cast_smul_eq_zsmul (ZMod 2) r (φ.hom x) }
      hom_inv_id := by ext; rfl
      inv_hom_id := by ext; rfl }) fun _ _ _ ↦ by ext; rfl

private noncomputable def modTwoCochainRestrictIso (X : TopCat.{0}) (k : ℕ) :
    X.singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) ℤ (ModuleCat.of (ZMod 2) (ZMod 2)) k ≅
      modTwoRes.obj (X.singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
        (ModuleCat.of (ZMod 2) (ZMod 2)) k) :=
  HomologicalComplex.homologyMapIso (modTwoLinearYonedaRestrictIso
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2)))) k ≪≫
    ((X.singularCochainComplex (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2))).sc k).mapHomologyIso modTwoRes

/-- Canonical mod-`2` coefficient reduction homomorphism `H^k(X; ℤ) →ₗ[ℤ] H^k(X; ℤ/2ℤ)`
induced by `Int.castRingHom (ZMod 2) : ℤ →+* ZMod 2`. -/
noncomputable def modTwoCohomologyReduction (X : TopCat.{0}) (k : ℕ) :
    X.integralCohomology k →ₗ[ℤ] X.modTwoCohomology k :=
  let φVal : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ModuleCat.of (ZMod 2) (ZMod 2)) :=
    ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toIntLinearMap
  let step1 := HomologicalComplex.homologyMap
    (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).linearYonedaObjMap
      ℤ φVal) k
  let step2 := X.singularCohomologyChainCoefficientMap ℤ
    (ModuleCat.of ℤ (ModuleCat.of (ZMod 2) (ZMod 2)))
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso.inv k
  let step3 := (TauCeti.singularCohomologyIntegralIso (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2)) X k).inv
  modTwoToMod2.comp (step1 ≫ step2 ≫ step3 ≫ (modTwoCochainRestrictIso X k).hom).hom

/-- Canonical mod-`2` homology coefficient reduction homomorphism `H_k(X; ℤ) →ₗ[ℤ] H_k(X; ℤ/2ℤ)`
induced by `Int.castRingHom (ZMod 2) : ℤ →+* ZMod 2`. -/
noncomputable def modTwoHomologyReduction (X : TopCat.{0}) (k : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X →ₗ[ℤ]
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj X :=
  let K := TopCat.toSSet.obj X
  let M₂ := ModuleCat.of (ZMod 2) (ZMod 2)
  let uHom := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).map
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso.hom).app X
  let α_chain : K.chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (modTwoRes.mapHomologicalComplex (.down ℕ)).obj (K.chainComplex M₂) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map modTwoCoeffMor).app K ≫
      (SSet.chainComplexFunctorObjCompMapIso modTwoRes M₂).inv.app K
  let red := HomologicalComplex.homologyMap α_chain k
  let isoH := ((K.chainComplex M₂).sc k).mapHomologyIso modTwoRes
  modTwoToMod2.comp (uHom ≫ red ≫ isoH.hom).hom

/-- **Kronecker compatibility of mod-`2` reduction**: pairing `modTwoCohomologyReduction c` with
`modTwoHomologyReduction μ` equals the mod-`2` reduction of the integral Kronecker pairing
`⟨c, μ⟩`. -/
theorem singularKronecker_modTwoCohomologyReduction (X : TopCat.{0}) (k : ℕ)
    (c : X.integralCohomology k)
    (μ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    (X.singularKronecker (ZMod 2) k (X.modTwoCohomologyReduction k c)).hom
        (X.modTwoHomologyReduction k μ) =
      (((X.singularKronecker ℤ k c).hom μ : ℤ) : ZMod 2) := by
  let K := TopCat.toSSet.obj X; let M₂ := ModuleCat.of (ZMod 2) (ZMod 2)
  let C_Z := K.chainComplex (ModuleCat.of ℤ ℤ); let C_2 := K.chainComplex M₂
  let φVal : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ M₂ :=
    ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toIntLinearMap
  let step1 := HomologicalComplex.homologyMap
    ((K.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).linearYonedaObjMap ℤ φVal) k
  let uIso := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  let step2 := X.singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ M₂) uIso.inv k
  let c₁ := step1 c; let c₂ := step2 c₁
  let c₃ := (TauCeti.singularCohomologyIntegralIso (ZMod 2) M₂ X k).inv c₂
  let c₄ : X.modTwoCohomology k := modTwoToMod2 ((modTwoCochainRestrictIso X k).hom c₃)
  change (X.singularKronecker (ZMod 2) k c₄).hom (X.modTwoHomologyReduction k μ) = _
  have h1 : (X.singularKronecker ℤ k c₁).hom μ =
      (((X.singularKronecker ℤ k c).hom μ : ℤ) : ZMod 2) :=
    congrArg (fun f : _ ⟶ ModuleCat.of ℤ M₂ ↦ f.hom μ)
      (TopCat.singularKronecker_coefficient_naturality X ℤ φVal k c)
  let uHom := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).map uIso.hom).app X
  let fU : C_Z ⟶ K.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map uIso.inv).app K
  have hkr := TauCeti.ChainComplex.kronecker_naturality (k := ℤ) (Y := ModuleCat.of ℤ M₂) fU k c₁
  have hu : uHom ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).map uIso.inv).app X =
      𝟙 _ := by
    rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, uIso.hom_inv_id,
      CategoryTheory.Functor.map_id]; rfl
  have h2 : (X.singularKronecker ℤ k c₂).hom (uHom μ) = (X.singularKronecker ℤ k c₁).hom μ := by
    rw [TopCat.singularKronecker_def, TopCat.singularKronecker_def]
    have hkr' := ConcreteCategory.congr_hom hkr (uHom μ)
    have hid : HomologicalComplex.homologyMap fU k (uHom μ) = μ := ConcreteCategory.congr_hom hu μ
    exact hkr'.trans (congrArg ((TauCeti.ChainComplex.kronecker ℤ
      (K.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))) (ModuleCat.of ℤ M₂) k c₁).hom) hid)
  rw [← h1, ← h2]
  let S_c := (C_2.linearYonedaObj (ZMod 2) M₂).sc k; let e := modTwoLinearYonedaRestrictIso C_2
  obtain ⟨φ₃, hφ₃⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    (X.singularCochainComplex M₂ (ZMod 2) M₂) k c₄
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective C_Z k (uHom μ)
  let φ₃res : modTwoRes.obj S_c.cycles := φ₃
  let φ₃' : (C_2.linearYonedaObj ℤ M₂).cycles k :=
    HomologicalComplex.cyclesMap e.inv k ((S_c.mapCyclesIso modTwoRes).inv φ₃res)
  have hc₃ : (C_2.linearYonedaObj ℤ M₂).homologyπ k φ₃' = c₃ := by
    have hSc : (S_c.mapCyclesIso modTwoRes).inv ≫ (S_c.map modTwoRes).homologyπ =
        modTwoRes.map S_c.homologyπ ≫ (S_c.mapHomologyIso modTwoRes).inv := by
      rw [Iso.inv_comp_eq, ← S_c.homologyπ_comp_mapHomologyIso_hom_assoc modTwoRes,
        Iso.hom_inv_id, Category.comp_id]
    have hiso : (modTwoCochainRestrictIso X k).inv ((modTwoCochainRestrictIso X k).hom c₃) = c₃ :=
      ConcreteCategory.congr_hom (modTwoCochainRestrictIso X k).hom_inv_id c₃
    rw [← hiso]; change _ = (modTwoCochainRestrictIso X k).inv c₄; rw [← hφ₃]
    have hnat := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality e.inv k)
      ((S_c.mapCyclesIso modTwoRes).inv φ₃res)
    have hSc' := congrArg (HomologicalComplex.homologyMap e.inv k)
      (ConcreteCategory.congr_hom hSc φ₃res)
    have hdef : HomologicalComplex.homologyMap e.inv k
        ((modTwoRes.map S_c.homologyπ ≫ (S_c.mapHomologyIso modTwoRes).inv) φ₃res) =
        (modTwoCochainRestrictIso X k).inv
          ((X.singularCochainComplex M₂ (ZMod 2) M₂).homologyπ k φ₃) := rfl
    exact hnat.symm.trans (hSc'.trans hdef)
  have hiφ₃' : ((C_2.linearYonedaObj ℤ M₂).iCycles k φ₃').hom =
      ((X.singularCochainComplex M₂ (ZMod 2) M₂).iCycles k φ₃).hom := by
    have h1' := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i e.inv k)
      ((S_c.mapCyclesIso modTwoRes).inv φ₃res)
    have h2' := ConcreteCategory.congr_hom
      ((S_c.mapCyclesIso modTwoRes).inv ≫= S_c.mapCyclesIso_hom_iCycles modTwoRes) φ₃res
    rw [Iso.inv_hom_id_assoc] at h2'
    exact (congrArg ModuleCat.Hom.hom h1').trans
      (congrArg (fun q ↦ (e.inv.f k q).hom) h2'.symm)
  have hc₂ : c₂ = (C_Z.linearYonedaObj ℤ (ModuleCat.of ℤ M₂)).homologyπ k
      (HomologicalComplex.cyclesMap
        (TauCeti.singularCochainComplexIntegralIso (ZMod 2) M₂ X).hom k φ₃') := by
    have hc₂' : (TauCeti.singularCohomologyIntegralIso (ZMod 2) M₂ X k).hom c₃ = c₂ :=
      ConcreteCategory.congr_hom
        (TauCeti.singularCohomologyIntegralIso (ZMod 2) M₂ X k).inv_hom_id c₂
    rw [← hc₂', ← hc₃, TauCeti.singularCohomologyIntegralIso_hom]
    exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
      (TauCeti.singularCochainComplexIntegralIso (ZMod 2) M₂ X).hom k) φ₃'
  let α_chain : C_Z ⟶ (modTwoRes.mapHomologicalComplex (.down ℕ)).obj C_2 :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map modTwoCoeffMor).app K ≫
      (SSet.chainComplexFunctorObjCompMapIso modTwoRes M₂).inv.app K
  let w : C_2.cycles k :=
    ((C_2.sc k).mapCyclesIso modTwoRes).hom (HomologicalComplex.cyclesMap α_chain k z)
  have hw : C_2.homologyπ k w = X.modTwoHomologyReduction k μ := by
    have hSc := ConcreteCategory.congr_hom ((C_2.sc k).homologyπ_comp_mapHomologyIso_hom modTwoRes)
      (HomologicalComplex.cyclesMap α_chain k z)
    have hnat := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality α_chain k) z
    have h0 : modTwoRes.map (C_2.homologyπ k) w =
        ((C_2.sc k).mapHomologyIso modTwoRes).hom (HomologicalComplex.homologyMap α_chain k
          (uHom μ)) := by
      rw [← hz]; exact hSc.symm.trans (congrArg (((C_2.sc k).mapHomologyIso modTwoRes).hom)
        hnat.symm)
    exact h0
  have hiw : C_2.iCycles k w = α_chain.f k (C_Z.iCycles k z) :=
    (ConcreteCategory.congr_hom ((C_2.sc k).mapCyclesIso_hom_iCycles modTwoRes)
      (HomologicalComplex.cyclesMap α_chain k z)).trans
      (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i α_chain k) z)
  have hL : (X.singularKronecker (ZMod 2) k
        ((X.singularCochainComplex M₂ (ZMod 2) M₂).homologyπ k φ₃)).hom (C_2.homologyπ k w) =
      ((X.singularCochainComplex M₂ (ZMod 2) M₂).iCycles k φ₃).hom (C_2.iCycles k w) :=
    ConcreteCategory.congr_hom (X.singularKronecker_homologyπ (ZMod 2) k φ₃) w
  let φZ := HomologicalComplex.cyclesMap
    (TauCeti.singularCochainComplexIntegralIso (ZMod 2) M₂ X).hom k φ₃'
  have hR : (X.singularKronecker ℤ k
        ((C_Z.linearYonedaObj ℤ (ModuleCat.of ℤ M₂)).homologyπ k φZ)).hom (C_Z.homologyπ k z) =
      ((C_Z.linearYonedaObj ℤ (ModuleCat.of ℤ M₂)).iCycles k φZ).hom (C_Z.iCycles k z) :=
    ConcreteCategory.congr_hom (X.singularKronecker_homologyπ ℤ k φZ) z
  have hφZ : (C_Z.linearYonedaObj ℤ (ModuleCat.of ℤ M₂)).iCycles k φZ =
      (TauCeti.singularCochainComplexIntegralIso (ZMod 2) M₂ X).hom.f k
        ((C_2.linearYonedaObj ℤ M₂).iCycles k φ₃') :=
    ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        (TauCeti.singularCochainComplexIntegralIso (ZMod 2) M₂ X).hom k) φ₃'
  rw [← hφ₃, ← hw, hc₂, ← hz]
  have hmid : ((X.singularCochainComplex M₂ (ZMod 2) M₂).iCycles k φ₃).hom (C_2.iCycles k w) =
      ((C_Z.linearYonedaObj ℤ (ModuleCat.of ℤ M₂)).iCycles k φZ).hom (C_Z.iCycles k z) := by
    rw [hiw, hφZ]
    let ψ : C_2.X k ⟶ M₂ := (C_2.linearYonedaObj ℤ M₂).iCycles k φ₃'
    let rHom : modTwoRes.obj M₂ ⟶ ModuleCat.of ℤ M₂ :=
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod 2) (ZMod 2)).hom
    have hagree : ((TauCeti.singularCochainComplexIntegralIso (ZMod 2) M₂ X).hom.f k ψ) =
        (α_chain.f k ≫ modTwoRes.map ψ ≫ rHom : C_Z.X k ⟶ ModuleCat.of ℤ M₂) := by
      refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext <| LinearMap.ext_ring ?_
      have hLHS := TauCeti.simplicialCochainComplexIntegralIso_hom_f_apply_ιChainComplex
        (k := ZMod 2) (M := M₂) (K := K) k ψ σ (1 : ℤ)
      rw [one_smul] at hLHS
      have hα : K.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ α_chain.f k =
          modTwoCoeffMor ≫ modTwoRes.map (K.ιChainComplex (R := M₂) σ) := by
        dsimp [α_chain]
        rw [SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc,
          SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f]
      have hα1 := ConcreteCategory.congr_hom hα (1 : ℤ)
      have hRHS : (K.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ α_chain.f k ≫
          modTwoRes.map ψ ≫ rHom).hom (1 : ℤ) =
          ψ.hom ((K.ιChainComplex (R := M₂) σ).hom (1 : ZMod 2)) := by
        change rHom (modTwoRes.map ψ ((K.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫
          α_chain.f k) (1 : ℤ))) = _
        rw [hα1]
        change (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod 2) (ZMod 2)).hom
          (ψ (K.ιChainComplex (R := M₂) σ
            ((ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod 2) (ZMod 2)).inv
              ((1 : ℤ) : ZMod 2)))) = _
        rw [ModuleCat.restrictScalarsAlgebraMapIso_inv_apply,
          ModuleCat.restrictScalarsAlgebraMapIso_hom_apply, Int.cast_one]
      exact hLHS.trans hRHS.symm
    have hval := ConcreteCategory.congr_hom hagree (C_Z.iCycles k z)
    have hrval : (α_chain.f k ≫ modTwoRes.map ψ ≫ rHom) (C_Z.iCycles k z) =
        ψ.hom (α_chain.f k (C_Z.iCycles k z)) := by
      change (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod 2) (ZMod 2)).hom
        (ψ.hom (α_chain.f k (C_Z.iCycles k z))) = _
      exact ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (ZMod 2) _
    exact (congrArg (fun f ↦ f (α_chain.f k (C_Z.iCycles k z))) hiφ₃').symm.trans
      (hrval.symm.trans hval.symm)
  exact hL.trans (hmid.trans hR.symm)

/-- **General mod-`2` reduction parity**: if `X.modTwoCohomologyReduction k c = 0`, then
`⟨c, μ⟩` is even for every integral homology class `μ ∈ H_k(X; ℤ)`. -/
theorem even_singularKronecker_of_modTwoCohomologyReduction_eq_zero {X : TopCat.{0}} {k : ℕ}
    {c : X.integralCohomology k} (hc : X.modTwoCohomologyReduction k c = 0)
    (μ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    Even ((X.singularKronecker ℤ k c).hom μ) := by
  have h0 : (((X.singularKronecker ℤ k c).hom μ : ℤ) : ZMod 2) = 0 := by
    rw [← X.singularKronecker_modTwoCohomologyReduction k c μ, hc, map_zero, ModuleCat.hom_zero,
      LinearMap.zero_apply]
  exact even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0)

section OrientedManifoldParity

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [CompactSpace M] {k : ℕ}
  (oM : TauCeti.HomologicalOrientation M E k) (hE : Module.finrank ℝ E = k)

/-- Mod-`2` evaluation of an integral cohomology class on the pushforward of a manifold's
fundamental class coincides with pairing the mod-`2` reductions. -/
theorem modTwo_evalFundamentalClass {X : Type} [TopologicalSpace X] (f : C(M, X))
    (c : (TopCat.of X).integralCohomology k) :
    ((oM.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) f c : ℤ) : ZMod 2) =
      ((TopCat.of X).singularKronecker (ZMod 2) k
          ((TopCat.of X).modTwoCohomologyReduction k c)).hom
        ((TopCat.of X).modTwoHomologyReduction k (oM.mapFundamentalClass hE f)) := by
  rw [oM.evalFundamentalClass_apply hE (ModuleCat.of ℤ ℤ) f c,
    (TopCat.of X).singularKronecker_modTwoCohomologyReduction k c (oM.mapFundamentalClass hE f)]

/-- If `modTwoCohomologyReduction k c = 0`, then `⟨c, f_*[M]⟩` is even. -/
theorem even_evalFundamentalClass_of_modTwoCohomologyReduction_eq_zero {X : Type}
    [TopologicalSpace X] (f : C(M, X)) {c : (TopCat.of X).integralCohomology k}
    (hc : (TopCat.of X).modTwoCohomologyReduction k c = 0) :
    Even (oM.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) f c) := by
  rw [oM.evalFundamentalClass_apply]
  exact even_singularKronecker_of_modTwoCohomologyReduction_eq_zero hc (oM.mapFundamentalClass hE f)

/-- On a compact connected oriented `k`-manifold `M`, the mod-`2` reduction of the fundamental
class `[M]` is nonzero in `H_k(M; ℤ/2ℤ)`. -/
theorem modTwoHomologyReduction_fundamentalClass_ne_zero [ConnectedSpace M] :
    (TopCat.of M).modTwoHomologyReduction k (oM.fundamentalClass hE) ≠ 0 := by
  intro h0
  let K := TopCat.toSSet.obj (TopCat.of M)
  let M₂ := ModuleCat.of (ZMod 2) (ZMod 2)
  let u1 := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso.hom
  let u2 := (ULift.moduleEquiv (R := ℤ) (M := ZMod 2)).toModuleIso.hom
  let rIso := (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod 2) (ZMod 2)).inv
  have hmor : u1 ≫ modTwoCoeffMor = (TauCeti.zmodCoefficientSequence.{0} 2).g ≫ u2 ≫ rIso := by
    ext x; rfl
  let F := AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k
  let μ₀ : (F.obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) := oM.fundamentalClass hE
  let isoH := ((K.chainComplex M₂).sc k).mapHomologyIso modTwoRes
  let isoChain := (SSet.chainComplexFunctorObjCompMapIso modTwoRes M₂).inv.app K
  have hred0 : (TopCat.of M).singularHomologyReductionModTwo k μ₀ = 0 := by
    have hα : HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map modTwoCoeffMor).app K ≫ isoChain) k =
        (F.map modTwoCoeffMor).app (TopCat.of M) ≫ HomologicalComplex.homologyMap isoChain k :=
      HomologicalComplex.homologyMap_comp _ _ _
    have h0' : isoH.hom (HomologicalComplex.homologyMap isoChain k
        (((F.map u1).app (TopCat.of M) ≫ (F.map modTwoCoeffMor).app (TopCat.of M)) μ₀)) = 0 := by
      change modTwoToMod2 (isoH.hom (HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map modTwoCoeffMor).app K ≫ isoChain) k
          ((F.map u1).app (TopCat.of M) μ₀))) = 0 at h0
      rw [hα] at h0
      exact h0
    have h1' : HomologicalComplex.homologyMap isoChain k
        (((F.map u1).app (TopCat.of M) ≫ (F.map modTwoCoeffMor).app (TopCat.of M)) μ₀) = 0 :=
      (ConcreteCategory.bijective_of_isIso isoH.hom).1 (h0'.trans (map_zero _).symm)
    have hcomp : ((F.map u1).app (TopCat.of M) ≫ (F.map modTwoCoeffMor).app (TopCat.of M)) μ₀ =
        0 :=
      (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap isoChain k)).1
        (h1'.trans (map_zero _).symm)
    have hcomp' : ((F.map (TauCeti.zmodCoefficientSequence.{0} 2).g).app (TopCat.of M) ≫
        (F.map (u2 ≫ rIso)).app (TopCat.of M)) μ₀ = 0 := by
      simpa only [← Functor.map_comp, ← NatTrans.comp_app, hmor] using hcomp
    exact (ConcreteCategory.bijective_of_isIso ((F.map (u2 ≫ rIso)).app (TopCat.of M))).1
      (hcomp'.trans (map_zero _).symm)
  have hker := SetLike.ext_iff.mp ((TopCat.of M).ker_singularHomologyReductionModTwo k) μ₀
  obtain ⟨γ, hγ⟩ := hker.mp hred0
  rw [LinearMap.lsmul_apply, two_smul] at hγ
  let eF : ℤ ≃ₗ[ℤ]
      (F.obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) := oM.fundamentalClassEquiv hE
  obtain ⟨d, hd⟩ := eF.surjective γ
  have h1 : eF 1 = μ₀ := (oM.fundamentalClassEquiv_apply hE 1).trans (one_smul ℤ _)
  have hdd : d + d = 1 := eF.injective ((eF.map_add d d).trans ((congrArg₂ (· + ·) hd hd).trans
    (hγ.trans h1.symm)))
  omega

private theorem even_evalFundamentalClass_id_iff_of_bijective_singularKronecker [ConnectedSpace M]
    (hb : Function.Bijective ((TopCat.of M).singularKronecker
      (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (M := ModuleCat.of ℤ ℤ) ℤ k))
    (c : (TopCat.of M).integralCohomology k) :
    Even (oM.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id M) c) ↔
      (TopCat.of M).modTwoCohomologyReduction k c = 0 := by
  refine ⟨fun hev ↦ ?_, fun hc ↦ even_evalFundamentalClass_of_modTwoCohomologyReduction_eq_zero
    oM hE (ContinuousMap.id M) hc⟩
  obtain ⟨m : ℤ, hm⟩ := hev
  let kr := (TopCat.of M).singularKronecker
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (M := ModuleCat.of ℤ ℤ) ℤ k
  let eF : ℤ ≃ₗ[ℤ] ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) := oM.fundamentalClassEquiv hE
  let μ₀ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) := oM.fundamentalClass hE
  have hev' : oM.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id M) c =
      (kr c).hom μ₀ := by
    rw [oM.evalFundamentalClass_apply, oM.mapFundamentalClass_id]
  have hm' : (kr c).hom μ₀ = m + m := hev'.symm.trans hm
  let g : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) ⟶ ModuleCat.of ℤ ℤ :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ ℤ m).comp eF.symm.toLinearMap)
  obtain ⟨c', hc'⟩ := hb.2 g
  have h2c' : kr (c' + c') = kr c := by
    ext γ; obtain ⟨d, hd⟩ := oM.exists_eq_zsmul_fundamentalClass hE γ
    have hd' : γ = d • μ₀ := hd
    have hgμ : g.hom μ₀ = m := by
      change (LinearMap.toSpanSingleton ℤ ℤ m) (eF.symm μ₀) = m
      have h1 : eF 1 = μ₀ := (oM.fundamentalClassEquiv_apply hE 1).trans (one_smul ℤ _)
      rw [← h1, eF.symm_apply_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
    rw [map_add, ModuleCat.hom_add, LinearMap.add_apply, hc', hd', map_zsmul, map_zsmul, hgμ, hm',
      smul_eq_mul, smul_eq_mul]
    ring
  have hc_eq : c' + c' = c := hb.1 h2c'
  rw [← hc_eq, map_add]
  have htwo := add_smul (1 : ZMod 2) (1 : ZMod 2) ((TopCat.of M).modTwoCohomologyReduction k c')
  rw [one_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] at htwo
  exact htwo.symm

/-- When `k = m + 1` and `H_m(M; ℤ)` is projective (so the integral Kronecker map is bijective),
`⟨c, [M]⟩` is even iff `modTwoCohomologyReduction k c = 0`. -/
theorem even_evalFundamentalClass_id_iff_of_projective_homology [ConnectedSpace M] {m : ℕ}
    (hk : k = m + 1)
    [Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))]
    (c : (TopCat.of M).integralCohomology k) :
    Even (oM.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id M) c) ↔
      (TopCat.of M).modTwoCohomologyReduction k c = 0 := by
  subst hk
  have : ∀ V : ModuleCat.{0} ℤ, CategoryTheory.HasProjectiveDimensionLE V 1 :=
    _root_.ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing
  have : Projective (((TopCat.toSSet.obj (TopCat.of M)).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).homology m) :=
    ‹Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))›
  refine even_evalFundamentalClass_id_iff_of_bijective_singularKronecker oM hE ?_ c
  rw [TopCat.singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_bijective_succ_of_projective_homology m

/-- For `k ≤ 1` on any compact connected oriented `k`-manifold `M`, `⟨c, [M]⟩` is even iff
`modTwoCohomologyReduction k c = 0`. -/
theorem even_evalFundamentalClass_id_iff_of_le_one [ConnectedSpace M] (hk : k ≤ 1)
    (c : (TopCat.of M).integralCohomology k) :
    Even (oM.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id M) c) ↔
      (TopCat.of M).modTwoCohomologyReduction k c = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact even_evalFundamentalClass_id_iff_of_bijective_singularKronecker oM hE
      ((TopCat.of M).singularKronecker_bijective_zero ℤ) c
  · have : Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :=
      _root_.ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)
    exact even_evalFundamentalClass_id_iff_of_projective_homology oM hE rfl c

/-- **Mod-`2` reduction parity theorem (Poincaré duality equivalence)**: on any compact connected
oriented `k`-manifold satisfying `IsPoincareDualitySpace (ZMod 2) k M`, `⟨c, [M]⟩` is even iff
`modTwoCohomologyReduction k c = 0`. -/
theorem even_evalFundamentalClass_id_iff_of_poincareDuality [ConnectedSpace M]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) k M]
    (c : (TopCat.of M).integralCohomology k) :
    Even (oM.evalFundamentalClass hE (ModuleCat.of ℤ ℤ) (ContinuousMap.id M) c) ↔
      (TopCat.of M).modTwoCohomologyReduction k c = 0 := by
  refine ⟨fun hev ↦ ?_, fun hc ↦ even_evalFundamentalClass_of_modTwoCohomologyReduction_eq_zero
    oM hE (ContinuousMap.id M) hc⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hμ₂ := modTwoHomologyReduction_fundamentalClass_ne_zero oM hE
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) hμ₂
  let β := ((TopCat.of M).singularCohomologyDualEquiv (k := ZMod 2) k).symm f
  have hβ : ((TopCat.of M).singularKronecker (ZMod 2) k β).hom
      ((TopCat.of M).modTwoHomologyReduction k (oM.fundamentalClass hE)) ≠ 0 := by
    simpa [β] using hf
  have hβ0 : β ≠ 0 := fun h ↦ hβ (by rw [h, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply])
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let x₀ : TopCat.of M := Classical.arbitrary M
  let sIso : ModuleCat.of (ZMod 2) (ZMod 2) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 0).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M) :=
    { hom := TauCeti.singularHomology₀Section (ModuleCat.of (ZMod 2) (ZMod 2)) x₀
      inv := (TopCat.of M).singularHomology₀ε (ModuleCat.of (ZMod 2) (ZMod 2))
      hom_inv_id := TauCeti.singularHomology₀Section_singularHomology₀ε _ x₀
      inv_hom_id := TauCeti.singularHomology₀ε_singularHomology₀Section _ x₀ }
  have epd := TopologicalSpace.poincareCapSubEquiv (ZMod 2) k M le_rfl
  rw [Nat.sub_self] at epd
  let e : (TopCat.of M).modTwoCohomology k ≃ₗ[ZMod 2] ZMod 2 :=
    epd.trans sIso.symm.toLinearEquiv
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
  have heβ : e β = 1 :=
    (h01 (e β)).resolve_left fun h ↦ hβ0 (e.injective (h.trans (map_zero e).symm))
  have hpair0 : ((TopCat.of M).singularKronecker (ZMod 2) k
      ((TopCat.of M).modTwoCohomologyReduction k c)).hom
      ((TopCat.of M).modTwoHomologyReduction k (oM.fundamentalClass hE)) = 0 := by
    rw [← oM.mapFundamentalClass_id hE, ← modTwo_evalFundamentalClass oM hE (ContinuousMap.id M) c]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by exact_mod_cast even_iff_two_dvd.mp hev)
  have heα : e ((TopCat.of M).modTwoCohomologyReduction k c) = 0 := by
    refine (h01 _).resolve_right fun h1 ↦ hβ ?_
    rwa [← e.injective (h1.trans heβ.symm)]
  exact e.injective (heα.trans (map_zero e).symm)

end OrientedManifoldParity
end ModTwoReduction
end TopCat
