module

public import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Stability
public import PaperLib.NumericalAnalysis.Interpolation.SplineInterpolation.Tensor
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Sequences

/-!
# Chebyshev Splines, Demko Collocation Nodes, and Mørken–Smith Optimality

Existence, uniqueness, mesh-independent `ℓ_∞` stability, and global `ℓ_∞` optimality of the
Chebyshev equioscillating B-spline and Demko collocation abscissae on arbitrary open knot vectors,
multivariate tensor-product optimality, and moment-fitting quadrature under standard Lean axioms.

## Main definitions

* `PaperLib.BSpline.splineEval`, `PaperLib.BSpline.splineSupNorm`,
  `PaperLib.BSpline.basisCondNumber`, `PaperLib.BSpline.alternatingCoeff`.
* `PaperLib.BSpline.IsChebyshevDemkoPair`, `PaperLib.BSpline.chebyshevSplineCoeff`,
  `PaperLib.BSpline.demkoNode`, `PaperLib.BSpline.tensorDemkoGrid`.
* `PaperLib.BSpline.quadratureWeight`, `PaperLib.BSpline.tensorQuadratureWeight`,
  `PaperLib.BSpline.EquioscillatingWeightNormConjecture`,
  `PaperLib.BSpline.KnotVector.cubicUnitSpan`.

## Main results

* `PaperLib.BSpline.basisCondNumber_le_dualL1Const`,
  `PaperLib.BSpline.not_exists_strictMono_alternating_succ`,
  `PaperLib.BSpline.existsUnique_isChebyshevDemkoPair`.
* `PaperLib.BSpline.norm_inv_collocationMatrix_demkoNode_le`,
  `PaperLib.BSpline.norm_inv_tensorCollocationMatrix_demkoNode_le_of_arbitrary_nodes`.
* `PaperLib.BSpline.sum_quadratureWeight_eq`,
  `PaperLib.BSpline.sum_abs_tensorQuadratureWeight_le_of_conjecture`.

## References

* S. G. Demko, *J. Approx. Theory* **43** (1985), 151–156, `doi:10.1016/0021-9045(85)90123-6`.
* C. de Boor, *J. Approx. Theory* **16** (1976), 28–42, `doi:10.1016/0021-9045(76)90093-9`.
* C. de Boor, *A Practical Guide to Splines*, Springer (1978), `doi:10.1007/978-1-4612-6333-3`.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed. (2007), `doi:10.1017/cbo9780511618994`.
-/

public section

open scoped Matrix

namespace PaperLib.BSpline

open _root_.BSpline

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
private lemma abs_neg_one_pow_mul (n : ℕ) (x : ℝ) : |(-1 : ℝ) ^ n * x| = |x| := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
private lemma inv_mulVec_mulVec {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (hA : IsUnit A.det) (v : I → ℝ) : A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
private lemma tendsto_sum_fin {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma continuousOn_sum_fin {ι : Type*} (s : Finset ι) {S : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun y ↦ ∑ i ∈ s, f i y) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma pi_norm_eq_sup' {I : Type*} [Fintype I] [Nonempty I] (v : I → ℝ) :
    ‖v‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i|) := by
  rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact (Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty NNReal.toReal fun _ _ ↦ rfl).trans
    (Finset.sup'_congr Finset.univ_nonempty rfl fun _ _ ↦ by simp)

/-! ### 1. Spline Evaluation, Uniform Norm, and Basis Condition Number -/

section BasisConditioning
/-- Pointwise evaluation `∑ j, c j * KnotVector.basisFun Ξ j y` of a univariate B-spline. -/
@[expose] noncomputable def splineEval (Ξ : KnotVector) (c : Fin Ξ.numBasis → ℝ) (y : ℝ) : ℝ :=
  ∑ j : Fin Ξ.numBasis, c j * KnotVector.basisFun Ξ j y
/-- Definitional formula for `PaperLib.BSpline.splineEval`. -/
theorem splineEval_def (Ξ : KnotVector) (c : Fin Ξ.numBasis → ℝ) :
    splineEval Ξ c = fun y ↦ ∑ j : Fin Ξ.numBasis, c j * KnotVector.basisFun Ξ j y := by rfl
/-- Evaluation formula for `PaperLib.BSpline.splineEval`. -/
@[grind =] theorem splineEval_apply (Ξ : KnotVector) (c : Fin Ξ.numBasis → ℝ) (y : ℝ) :
    splineEval Ξ c y = ∑ j : Fin Ξ.numBasis, c j * KnotVector.basisFun Ξ j y := by rfl
/-- Zero-coefficient vanishing of `PaperLib.BSpline.splineEval`. -/
theorem splineEval_zero (Ξ : KnotVector) (y : ℝ) :
    splineEval Ξ 0 y = 0 := by simp [splineEval_apply]
/-- Additivity of `PaperLib.BSpline.splineEval` in the coefficient vector. -/
theorem splineEval_add (Ξ : KnotVector) (c₁ c₂ : Fin Ξ.numBasis → ℝ) (y : ℝ) :
    splineEval Ξ (c₁ + c₂) y = splineEval Ξ c₁ y + splineEval Ξ c₂ y := by
  simp [splineEval_apply, add_mul, Finset.sum_add_distrib]
/-- Subtraction linearity of `PaperLib.BSpline.splineEval` in the coefficient vector. -/
theorem splineEval_sub (Ξ : KnotVector) (c₁ c₂ : Fin Ξ.numBasis → ℝ) (y : ℝ) :
    splineEval Ξ (c₁ - c₂) y = splineEval Ξ c₁ y - splineEval Ξ c₂ y := by
  simp [splineEval_apply, sub_mul, Finset.sum_sub_distrib]
/-- Scalar homogeneity of `PaperLib.BSpline.splineEval` in the coefficient vector. -/
theorem splineEval_smul (Ξ : KnotVector) (a : ℝ) (c : Fin Ξ.numBasis → ℝ) (y : ℝ) :
    splineEval Ξ (a • c) y = a * splineEval Ξ c y := by
  simp [splineEval_apply, mul_assoc, Finset.mul_sum]
/-- Constant-coefficient reproduction of `PaperLib.BSpline.splineEval` on `Ξ.paramInterval`. -/
theorem splineEval_const {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (a : ℝ) {y : ℝ}
    (hy : y ∈ Ξ.paramInterval) : splineEval Ξ (fun _ ↦ a) y = a := by
  rw [splineEval_apply, ← Finset.mul_sum, KnotVector.sum_basisFun_eq_one hΞ hy, mul_one]
/-- Matrix-vector evaluation of `collocationMatrix Ξ x` agrees with `splineEval` at `x`. -/
@[simp, grind =] theorem collocationMatrix_mulVec_apply (Ξ : KnotVector)
    (x c : Fin Ξ.numBasis → ℝ) (i : Fin Ξ.numBasis) :
    (collocationMatrix Ξ x *ᵥ c) i = splineEval Ξ c (x i) := by
  simp only [Matrix.mulVec, dotProduct, collocationMatrix_apply, splineEval_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Continuity of `PaperLib.BSpline.splineEval Ξ c` on `Ξ.paramInterval` when `1 ≤ Ξ.degree`. -/
theorem continuousOn_splineEval {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    (c : Fin Ξ.numBasis → ℝ) : ContinuousOn (splineEval Ξ c) Ξ.paramInterval := by
  rw [splineEval_def]
  exact continuousOn_sum_fin Finset.univ fun j _ ↦
    continuousOn_const.mul (KnotVector.continuousOn_basisFun hΞ hp j)
/-- Pointwise `L_∞ ≤ ℓ_∞` bound on `Ξ.paramInterval` via nonnegativity and partition of unity. -/
theorem abs_splineEval_le_norm {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (c : Fin Ξ.numBasis → ℝ) {y : ℝ}
    (hy : y ∈ Ξ.paramInterval) : |splineEval Ξ c y| ≤ ‖c‖ := by
  calc |splineEval Ξ c y| ≤ ∑ j, |c j * KnotVector.basisFun Ξ j y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖c‖ * KnotVector.basisFun Ξ j y := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (KnotVector.basisFun_nonneg hΞ j y)]
        exact mul_le_mul_of_nonneg_right (Real.norm_eq_abs (c j) ▸ norm_le_pi_norm c j)
          (KnotVector.basisFun_nonneg hΞ j y)
    _ = ‖c‖ := by rw [← Finset.mul_sum, KnotVector.sum_basisFun_eq_one hΞ hy, mul_one]
/-- Uniform supremum norm `sup_{y ∈ Ξ.paramInterval} |splineEval Ξ c y|` of a B-spline. -/
noncomputable def splineSupNorm (Ξ : KnotVector) (c : Fin Ξ.numBasis → ℝ) : ℝ :=
  sSup ((fun y ↦ |splineEval Ξ c y|) '' Ξ.paramInterval)
/-- Definitional formula for `PaperLib.BSpline.splineSupNorm`. -/
theorem splineSupNorm_def (Ξ : KnotVector) (c : Fin Ξ.numBasis → ℝ) :
    splineSupNorm Ξ c = sSup ((fun y ↦ |splineEval Ξ c y|) '' Ξ.paramInterval) := by rfl
private lemma paramInterval_nonempty {Ξ : KnotVector} (hΞ : Ξ.IsOpen) :
    Ξ.paramInterval.Nonempty :=
  ⟨Ξ.firstKnot, by
    rw [KnotVector.paramInterval_def]
    exact ⟨le_rfl, (KnotVector.IsOpen.firstKnot_lt_lastKnot hΞ).le⟩⟩
private lemma isCompact_paramInterval (Ξ : KnotVector) : IsCompact Ξ.paramInterval := by
  rw [KnotVector.paramInterval_def]; exact isCompact_Icc
/-- Nonnegativity of `PaperLib.BSpline.splineSupNorm`. -/
theorem splineSupNorm_nonneg (Ξ : KnotVector) (c : Fin Ξ.numBasis → ℝ) :
    0 ≤ splineSupNorm Ξ c := by
  rw [splineSupNorm_def]; exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
/-- Pointwise evaluation on `Ξ.paramInterval` is bounded by `PaperLib.BSpline.splineSupNorm`. -/
theorem abs_splineEval_le_splineSupNorm {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (c : Fin Ξ.numBasis → ℝ)
    {y : ℝ} (hy : y ∈ Ξ.paramInterval) : |splineEval Ξ c y| ≤ splineSupNorm Ξ c := by
  rw [splineSupNorm_def]
  exact le_csSup ⟨‖c‖, by rintro _ ⟨z, hz, rfl⟩; exact abs_splineEval_le_norm hΞ c hz⟩
    (Set.mem_image_of_mem _ hy)
/-- Least upper bound property of `PaperLib.BSpline.splineSupNorm` on `Ξ.paramInterval`. -/
theorem splineSupNorm_le_of_forall_le {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (c : Fin Ξ.numBasis → ℝ)
    {M : ℝ} (hM : ∀ y ∈ Ξ.paramInterval, |splineEval Ξ c y| ≤ M) : splineSupNorm Ξ c ≤ M := by
  rw [splineSupNorm_def]
  exact csSup_le ((paramInterval_nonempty hΞ).image _) (by rintro _ ⟨y, hy, rfl⟩; exact hM y hy)
/-- Contraction bound `splineSupNorm Ξ c ≤ ‖c‖` for open knot vectors. -/
theorem splineSupNorm_le_norm {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (c : Fin Ξ.numBasis → ℝ) :
    splineSupNorm Ξ c ≤ ‖c‖ :=
  splineSupNorm_le_of_forall_le hΞ c fun _ hy ↦ abs_splineEval_le_norm hΞ c hy
/-- Attainment of `PaperLib.BSpline.splineSupNorm` on `Ξ.paramInterval` when `1 ≤ Ξ.degree`. -/
theorem exists_mem_paramInterval_abs_splineEval_eq_splineSupNorm {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) (c : Fin Ξ.numBasis → ℝ) :
    ∃ y ∈ Ξ.paramInterval, |splineEval Ξ c y| = splineSupNorm Ξ c := by
  obtain ⟨y, hy, hmax⟩ := (isCompact_paramInterval Ξ).exists_isMaxOn (paramInterval_nonempty hΞ)
    (continuousOn_splineEval hΞ hp c).norm
  exact ⟨y, hy, le_antisymm (abs_splineEval_le_splineSupNorm hΞ c hy)
    (splineSupNorm_le_of_forall_le hΞ c fun z hz ↦ by simpa using hmax hz)⟩
/-- Strict positivity of `PaperLib.BSpline.splineSupNorm Ξ c` for any nonzero `c ≠ 0`. -/
theorem splineSupNorm_pos_of_ne_zero {Ξ : KnotVector} (hΞ : Ξ.IsOpen) {c : Fin Ξ.numBasis → ℝ}
    (hc : c ≠ 0) : 0 < splineSupNorm Ξ c := by
  by_contra hle; push Not at hle
  have hzero : ∀ y ∈ Ξ.paramInterval, splineEval Ξ c y = 0 := fun y hy ↦ abs_eq_zero.mp
    (le_antisymm ((abs_splineEval_le_splineSupNorm hΞ c hy).trans hle) (abs_nonneg _))
  have hlin := Fintype.linearIndependent_iff.mp
    (KnotVector.linearIndependent_basisFun_restrict hΞ) c
  exact hc (funext (hlin (funext fun y ↦ by simpa [splineEval_apply] using hzero y.1 y.2)))
private lemma norm_le_dualL1Const_mul_splineSupNorm {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (c : Fin Ξ.numBasis → ℝ) :
    ‖c‖ ≤ dualL1Const Ξ.degree ((Ξ.degree + 1 : ℕ) : ℝ) * splineSupNorm Ξ c := by
  have hpos := KnotVector.IsOpen.numBasis_pos hΞ
  have hnn : 0 ≤ dualL1Const Ξ.degree ((Ξ.degree + 1 : ℕ) : ℝ) * splineSupNorm Ξ c :=
    mul_nonneg (dualL1Const_pos Ξ.degree (by positivity)).le (splineSupNorm_nonneg Ξ c)
  refine (pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_
  let e : Fin (Ξ.numBasis - 1 + 1) ≃ Fin Ξ.numBasis := finCongr (Nat.sub_add_cancel hpos)
  have hkp := KnotVector.IsOpen.expandedKnot_eq_firstKnot_of_le hΞ le_rfl
  have hkn : Ξ.expandedKnot (Ξ.numBasis - 1 + 1) = Ξ.lastKnot :=
    KnotVector.IsOpen.expandedKnot_eq_lastKnot_of_ge hΞ (by omega)
  have hi_pos :
      Ξ.expandedKnot (e.symm i).val < Ξ.expandedKnot ((e.symm i).val + Ξ.degree + 1) := by
    simpa [e] using KnotVector.IsOpen.expandedKnot_lt_add_degree_add_one hΞ i.isLt
  have hb := abs_coeff_le_of_sum_clampedBasis_le (Ξ.expandedKnot_monotone hΞ.isAdmissible)
    (n := Ξ.numBasis - 1) (p := Ξ.degree)
    (fun j hj ↦ (KnotVector.IsOpen.expandedKnot_eq_firstKnot_of_le hΞ hj).trans hkp.symm)
    (fun j hj _ ↦ (KnotVector.IsOpen.expandedKnot_eq_lastKnot_of_ge hΞ (by omega)).trans hkn.symm)
    hi_pos (η := c ∘ e) (B := splineSupNorm Ξ c) fun x hx ↦ by
      have hx' : x ∈ Ξ.paramInterval := by rw [KnotVector.paramInterval_def]; rwa [hkp, hkn] at hx
      have hsum : (∑ m, (c ∘ e) m *
          clampedBasis Ξ.expandedKnot Ξ.degree (Ξ.numBasis - 1) m.val x) = splineEval Ξ c x := by
        rw [splineEval_apply, ← e.sum_comp]; exact Finset.sum_congr rfl fun m _ ↦ by
          rw [Function.comp_apply, KnotVector.basisFun_apply]; rfl
      rw [hsum]; exact abs_splineEval_le_splineSupNorm hΞ c hx'
  simpa [Real.norm_eq_abs, e] using hb
/-- Uniform B-spline basis condition number `sup_{c ≠ 0} ‖c‖_∞ / splineSupNorm Ξ c`. -/
noncomputable def basisCondNumber (Ξ : KnotVector) : ℝ :=
  sSup ((fun c : Fin Ξ.numBasis → ℝ ↦ ‖c‖ / splineSupNorm Ξ c) '' {c | c ≠ 0})
/-- Definitional formula for `PaperLib.BSpline.basisCondNumber`. -/
theorem basisCondNumber_def (Ξ : KnotVector) : basisCondNumber Ξ =
    sSup ((fun c : Fin Ξ.numBasis → ℝ ↦ ‖c‖ / splineSupNorm Ξ c) '' {c | c ≠ 0}) := by rfl
private lemma bddAbove_basisCondNumber {Ξ : KnotVector} (hΞ : Ξ.IsOpen) :
    BddAbove ((fun c : Fin Ξ.numBasis → ℝ ↦ ‖c‖ / splineSupNorm Ξ c) '' {c | c ≠ 0}) :=
  ⟨dualL1Const Ξ.degree ((Ξ.degree + 1 : ℕ) : ℝ), by
    rintro _ ⟨c, hc, rfl⟩
    exact (div_le_iff₀ (splineSupNorm_pos_of_ne_zero hΞ hc)).mpr
      (norm_le_dualL1Const_mul_splineSupNorm hΞ c)⟩
/-- Lower bound `1 ≤ basisCondNumber Ξ` tested on the constant-one coefficient vector. -/
theorem one_le_basisCondNumber {Ξ : KnotVector} (hΞ : Ξ.IsOpen) : 1 ≤ basisCondNumber Ξ := by
  let i₀ : Fin Ξ.numBasis := ⟨0, KnotVector.IsOpen.numBasis_pos hΞ⟩
  let c : Fin Ξ.numBasis → ℝ := fun _ ↦ 1
  have hc_ne : c ≠ 0 := fun h ↦ one_ne_zero (congrFun h i₀)
  have hnorm : ‖c‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [c])
    (by simpa [c] using norm_le_pi_norm c i₀)
  have hsup : splineSupNorm Ξ c = 1 := le_antisymm
    (splineSupNorm_le_of_forall_le hΞ c fun y hy ↦ by rw [splineEval_const hΞ 1 hy, abs_one])
    (by obtain ⟨y, hy⟩ := paramInterval_nonempty hΞ
        have h := abs_splineEval_le_splineSupNorm hΞ c hy
        rwa [splineEval_const hΞ 1 hy, abs_one] at h)
  rw [basisCondNumber_def]
  exact le_csSup (bddAbove_basisCondNumber hΞ) ⟨c, hc_ne, by dsimp; rw [hnorm, hsup, div_one]⟩
/-- **De Boor's mesh-independent `L_∞` condition number bound** by `dualL1Const p (p + 1)`. -/
theorem basisCondNumber_le_dualL1Const {Ξ : KnotVector} (hΞ : Ξ.IsOpen) :
    basisCondNumber Ξ ≤ dualL1Const Ξ.degree ((Ξ.degree + 1 : ℕ) : ℝ) := by
  have hne : ({c : Fin Ξ.numBasis → ℝ | c ≠ 0}).Nonempty :=
    ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h ⟨0, KnotVector.IsOpen.numBasis_pos hΞ⟩)⟩
  rw [basisCondNumber_def]; refine csSup_le (hne.image _) ?_; rintro _ ⟨c, hc, rfl⟩
  exact (div_le_iff₀ (splineSupNorm_pos_of_ne_zero hΞ hc)).mpr
    (norm_le_dualL1Const_mul_splineSupNorm hΞ c)
/-- Sharp coefficient stability inequality `‖c‖ ≤ basisCondNumber Ξ * splineSupNorm Ξ c`. -/
theorem norm_le_basisCondNumber_mul_splineSupNorm {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (c : Fin Ξ.numBasis → ℝ) : ‖c‖ ≤ basisCondNumber Ξ * splineSupNorm Ξ c := by
  by_cases hc : c = 0
  · subst hc; rw [norm_zero]
    exact mul_nonneg (zero_le_one.trans (one_le_basisCondNumber hΞ)) (splineSupNorm_nonneg Ξ 0)
  · refine (div_le_iff₀ (splineSupNorm_pos_of_ne_zero hΞ hc)).mp ?_
    rw [basisCondNumber_def]; exact le_csSup (bddAbove_basisCondNumber hΞ) ⟨c, hc, rfl⟩
end BasisConditioning

/-! ### 2. Alternating Spline, Inverse Collocation Norm, and Alternation Bound -/

section AlternatingSpline
open scoped Matrix.Norms.Operator
private lemma linfty_opNorm_eq_sup'_sum {I : Type*} [Fintype I] [Nonempty I] (M : Matrix I I ℝ) :
    ‖M‖ = Finset.univ.sup' Finset.univ_nonempty (fun i : I ↦ ∑ j : I, |M i j|) := by
  rw [Matrix.linfty_opNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact (Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty NNReal.toReal fun _ _ ↦ rfl).trans
    (Finset.sup'_congr Finset.univ_nonempty rfl fun _ _ ↦ by simp [NNReal.coe_sum])
/-- B-spline coefficient vector `(collocationMatrix Ξ x)⁻¹ *ᵥ (i ↦ (-1)^i)`. -/
@[expose] noncomputable def alternatingCoeff (Ξ : KnotVector) (x : Fin Ξ.numBasis → ℝ) :
    Fin Ξ.numBasis → ℝ := (collocationMatrix Ξ x)⁻¹ *ᵥ fun i ↦ (-1 : ℝ) ^ i.val
/-- Definitional formula for `PaperLib.BSpline.alternatingCoeff`. -/
theorem alternatingCoeff_def (Ξ : KnotVector) (x : Fin Ξ.numBasis → ℝ) :
    alternatingCoeff Ξ x = (collocationMatrix Ξ x)⁻¹ *ᵥ fun i ↦ (-1 : ℝ) ^ i.val := by rfl
/-- Evaluation formula for `PaperLib.BSpline.alternatingCoeff`. -/
@[grind =] theorem alternatingCoeff_apply (Ξ : KnotVector) (x : Fin Ξ.numBasis → ℝ)
    (j : Fin Ξ.numBasis) :
    alternatingCoeff Ξ x j = ((collocationMatrix Ξ x)⁻¹ *ᵥ fun i ↦ (-1 : ℝ) ^ i.val) j := by rfl
/-- When `collocationMatrix Ξ x` is invertible, `splineEval Ξ (alternatingCoeff Ξ x)` interpolates
`(-1)^i` at every node `x i`. -/
theorem splineEval_alternatingCoeff {Ξ : KnotVector} {x : Fin Ξ.numBasis → ℝ}
    (hdet : IsUnit (collocationMatrix Ξ x).det) (i : Fin Ξ.numBasis) :
    splineEval Ξ (alternatingCoeff Ξ x) (x i) = (-1 : ℝ) ^ i.val := by
  rw [← collocationMatrix_mulVec_apply, alternatingCoeff_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
/-- Under Schoenberg–Whitney, `(-1)^j * c_j` equals the `ℓ_1` norm of row `j` of `A⁻¹`. -/
theorem sign_mul_alternatingCoeff_eq_sum_abs {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {x : Fin Ξ.numBasis → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval) (hx_mono : StrictMono x)
    (hdiag : ∀ i, 0 < KnotVector.basisFun Ξ i (x i)) (j : Fin Ξ.numBasis) :
    (-1 : ℝ) ^ j.val * alternatingCoeff Ξ x j =
      ∑ i : Fin Ξ.numBasis, |(collocationMatrix Ξ x)⁻¹ j i| := by
  simp only [alternatingCoeff_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hchk := checkerboard_inv_collocationMatrix hΞ hp hx_mem hx_mono hdiag i j
  rw [show (-1 : ℝ) ^ j.val * ((collocationMatrix Ξ x)⁻¹ j i * (-1 : ℝ) ^ i.val) =
      (-1 : ℝ) ^ (i.val + j.val) * (collocationMatrix Ξ x)⁻¹ j i by rw [pow_add]; ring,
    ← abs_of_nonneg hchk, abs_neg_one_pow_mul]
/-- Strict sign alternation `0 < (-1)^j * alternatingCoeff Ξ x j` under Schoenberg–Whitney. -/
theorem sign_mul_alternatingCoeff_pos {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {x : Fin Ξ.numBasis → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval) (hx_mono : StrictMono x)
    (hdiag : ∀ i, 0 < KnotVector.basisFun Ξ i (x i)) (j : Fin Ξ.numBasis) :
    0 < (-1 : ℝ) ^ j.val * alternatingCoeff Ξ x j := by
  rw [sign_mul_alternatingCoeff_eq_sum_abs hΞ hp hx_mem hx_mono hdiag j]
  have hunit := (det_collocationMatrix_pos hΞ hp hx_mem hx_mono hdiag).ne'.isUnit
  have ⟨i₀, hi₀⟩ : ∃ i, (collocationMatrix Ξ x)⁻¹ j i ≠ 0 := by
    by_contra hall; push Not at hall
    have hmul := congrArg (fun M : Matrix (Fin Ξ.numBasis) (Fin Ξ.numBasis) ℝ ↦ M j j)
      (Matrix.nonsing_inv_mul (collocationMatrix Ξ x) hunit)
    simp [Matrix.mul_apply, hall] at hmul
  exact Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩
/-- Exact `ℓ_∞` norm equality `‖(collocationMatrix Ξ x)⁻¹‖ = ‖alternatingCoeff Ξ x‖` under
Schoenberg–Whitney conditions. -/
theorem norm_inv_collocationMatrix_eq_norm_alternatingCoeff {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) {x : Fin Ξ.numBasis → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval)
    (hx_mono : StrictMono x) (hdiag : ∀ i, 0 < KnotVector.basisFun Ξ i (x i)) :
    ‖(collocationMatrix Ξ x)⁻¹‖ = ‖alternatingCoeff Ξ x‖ := by
  have : Nonempty (Fin Ξ.numBasis) := ⟨⟨0, KnotVector.IsOpen.numBasis_pos hΞ⟩⟩
  rw [linfty_opNorm_eq_sup'_sum, pi_norm_eq_sup']
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  rw [← sign_mul_alternatingCoeff_eq_sum_abs hΞ hp hx_mem hx_mono hdiag j,
    ← abs_of_nonneg (sign_mul_alternatingCoeff_pos hΞ hp hx_mem hx_mono hdiag j).le,
    abs_neg_one_pow_mul]
/-- **No-`(n + 1)`-Point Strict Alternation Lemma**: no B-spline in the span of
`KnotVector.basisFun Ξ` can strictly alternate in sign across `Ξ.numBasis + 1` strictly increasing
points in `Ξ.paramInterval`. -/
theorem not_exists_strictMono_alternating_succ {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) : ¬ ∃ (z : Fin (Ξ.numBasis + 1) → ℝ) (c : Fin Ξ.numBasis → ℝ) (σ : ℝ),
      StrictMono z ∧ (∀ r, z r ∈ Ξ.paramInterval) ∧ σ ∈ ({1, -1} : Set ℝ) ∧
      ∀ r, 0 < σ * (-1 : ℝ) ^ r.val * splineEval Ξ c (z r) := by
  rintro ⟨z, c, σ, hz_mono, hz_mem, -, halt⟩
  let M : Matrix (Fin (Ξ.numBasis + 1)) (Fin (Ξ.numBasis + 1)) ℝ :=
    Matrix.of fun r k ↦
      Fin.cases (splineEval Ξ c (z r)) (fun j ↦ KnotVector.basisFun Ξ j (z r)) k
  have hdet0 : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨Fin.cases (-1) c, fun h0 ↦ by have := congrFun h0 0; norm_num at this, by
      ext r; simp [M, splineEval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]⟩
  have hsub : ∀ r : Fin (Ξ.numBasis + 1),
      M.submatrix r.succAbove Fin.succ = collocationMatrix Ξ (z ∘ r.succAbove) :=
    fun _ ↦ by ext; rfl
  have hexp := hdet0.symm.trans (Matrix.det_succ_column_zero M)
  have hmul0 : ∑ r : Fin (Ξ.numBasis + 1), (σ * (-1 : ℝ) ^ r.val * splineEval Ξ c (z r)) *
      (collocationMatrix Ξ (z ∘ r.succAbove)).det = 0 := by
    calc _ = σ * ∑ r : Fin (Ξ.numBasis + 1),
          (-1 : ℝ) ^ r.val * M r 0 * (M.submatrix r.succAbove Fin.succ).det := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hsub r]; simp only [M, Matrix.of_apply, Fin.cases_zero]; ring
      _ = 0 := by rw [← hexp, mul_zero]
  have hminor_nn : ∀ r : Fin (Ξ.numBasis + 1),
      0 ≤ (collocationMatrix Ξ (z ∘ r.succAbove)).det := fun r ↦
    det_submatrix_collocationMatrix_nonneg hΞ hp (fun i ↦ hz_mem (r.succAbove i))
      (hz_mono.comp (Fin.strictMono_succAbove r)) strictMono_id strictMono_id
  have hdiag_last := basisFun_pos_of_alternating hΞ hp (fun i ↦ hz_mem i.castSucc)
    (hz_mono.comp Fin.strictMono_castSucc) c (σ := σ) fun i ↦ by
      simpa [splineEval_apply] using halt i.castSucc
  have hminor_pos : 0 < (collocationMatrix Ξ (z ∘ (Fin.last Ξ.numBasis).succAbove)).det := by
    rw [Fin.succAbove_last]
    exact det_collocationMatrix_pos hΞ hp (fun i ↦ hz_mem i.castSucc)
      (hz_mono.comp Fin.strictMono_castSucc) hdiag_last
  exact (Finset.sum_pos' (fun r _ ↦ mul_nonneg (halt r).le (hminor_nn r))
    ⟨Fin.last Ξ.numBasis, Finset.mem_univ _, mul_pos (halt _) hminor_pos⟩).ne' hmul0
end AlternatingSpline

/-! ### 3. Demko–Mørken–Smith Existence and Uniqueness -/

section ChebyshevDemko
/-- Predicate characterizing the Chebyshev equioscillating B-spline coefficient vector `c` and the
Demko collocation abscissae `τ` on `Ξ`. -/
@[expose] def IsChebyshevDemkoPair (Ξ : KnotVector) (c τ : Fin Ξ.numBasis → ℝ) : Prop :=
  StrictMono τ ∧ (∀ i, τ i ∈ Ξ.paramInterval) ∧
    (∀ i, splineEval Ξ c (τ i) = (-1 : ℝ) ^ i.val) ∧ splineSupNorm Ξ c = 1
/-- Definitional formula for `PaperLib.BSpline.IsChebyshevDemkoPair`. -/
theorem isChebyshevDemkoPair_def (Ξ : KnotVector) :
    IsChebyshevDemkoPair Ξ = fun c τ ↦ StrictMono τ ∧ (∀ i, τ i ∈ Ξ.paramInterval) ∧
      (∀ i, splineEval Ξ c (τ i) = (-1 : ℝ) ^ i.val) ∧ splineSupNorm Ξ c = 1 := by rfl
/-- Equivalent characterization of `PaperLib.BSpline.IsChebyshevDemkoPair`. -/
theorem isChebyshevDemkoPair_iff (Ξ : KnotVector) (c τ : Fin Ξ.numBasis → ℝ) :
    IsChebyshevDemkoPair Ξ c τ ↔ StrictMono τ ∧ (∀ i, τ i ∈ Ξ.paramInterval) ∧
      (∀ i, splineEval Ξ c (τ i) = (-1 : ℝ) ^ i.val) ∧ splineSupNorm Ξ c = 1 := by rfl
private lemma diag_pos_and_eq_alternatingCoeff_of_eval {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) {c τ : Fin Ξ.numBasis → ℝ} (hτ_mono : StrictMono τ)
    (hτ_mem : ∀ i, τ i ∈ Ξ.paramInterval) (heval : ∀ i, splineEval Ξ c (τ i) = (-1 : ℝ) ^ i.val) :
    (∀ i, 0 < KnotVector.basisFun Ξ i (τ i)) ∧ c = alternatingCoeff Ξ τ := by
  have hdiag : ∀ i, 0 < KnotVector.basisFun Ξ i (τ i) :=
    basisFun_pos_of_alternating hΞ hp hτ_mem hτ_mono c (σ := 1) fun i ↦ by
      rw [← splineEval_apply, heval i, one_mul, neg_one_pow_mul_self]; exact zero_lt_one
  have hunit := (det_collocationMatrix_pos hΞ hp hτ_mem hτ_mono hdiag).ne'.isUnit
  have hmv : collocationMatrix Ξ τ *ᵥ c = fun i : Fin Ξ.numBasis ↦ (-1 : ℝ) ^ i.val := by
    ext i; rw [collocationMatrix_mulVec_apply, heval i]
  exact ⟨hdiag, by rw [alternatingCoeff_def, ← hmv, inv_mulVec_mulVec hunit]⟩
private lemma strictMono_update {n : ℕ} [DecidableEq (Fin n)] {τ : Fin n → ℝ} (hτ : StrictMono τ)
    (i₀ : Fin n) {y : ℝ} (hlo : ∀ j < i₀, τ j < y) (hhi : ∀ j > i₀, y < τ j) :
    StrictMono (Function.update τ i₀ y) := fun a b hab ↦ by
  by_cases ha : a = i₀
  · subst ha; rw [Function.update_self, Function.update_of_ne hab.ne']; exact hhi b hab
  · by_cases hb : b = i₀
    · subst hb; rw [Function.update_of_ne ha, Function.update_self]; exact hlo a hab
    · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hτ hab
private lemma exists_remez_single_exchange {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {τ c : Fin Ξ.numBasis → ℝ} (hτ_mono : StrictMono τ) (hτ_mem : ∀ i, τ i ∈ Ξ.paramInterval)
    (heval : ∀ i, splineEval Ξ c (τ i) = (-1 : ℝ) ^ i.val) {y : ℝ} (hy_mem : y ∈ Ξ.paramInterval)
    (hy_gt : 1 < |splineEval Ξ c y|) : ∃ i₀ : Fin Ξ.numBasis,
      StrictMono (Function.update τ i₀ y) ∧
      (-1 : ℝ) ^ i₀.val * splineEval Ξ c y = |splineEval Ξ c y| := by
  classical
  have hy_ne : ∀ i, y ≠ τ i := fun i heq ↦ by
    subst heq; rw [heval i, abs_pow, abs_neg, abs_one, one_pow] at hy_gt; exact lt_irrefl 1 hy_gt
  let sy : ℝ := if 0 ≤ splineEval Ξ c y then 1 else -1
  have hsy_or : sy = 1 ∨ sy = -1 := by
    dsimp [sy]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsy_mul : sy * splineEval Ξ c y = |splineEval Ξ c y| := by
    dsimp [sy]; split_ifs with h <;>
      [rw [one_mul, abs_of_nonneg h]; rw [neg_one_mul, abs_of_neg (not_le.mp h)]]
  let t : ℕ → ℝ := fun m ↦ if hm : m < Ξ.numBasis then τ ⟨m, hm⟩ else 0
  have ht : ∀ m (hm : m < Ξ.numBasis), t m = τ ⟨m, hm⟩ := fun _ hm ↦ dite_eq_left hm
  have hpos := KnotVector.IsOpen.numBasis_pos hΞ
  let i_first : Fin Ξ.numBasis := ⟨0, hpos⟩
  let i_last : Fin Ξ.numBasis := ⟨Ξ.numBasis - 1, Nat.sub_lt hpos Nat.one_pos⟩
  by_cases hlt0 : y < τ i_first
  · have hsy1 : sy = 1 := hsy_or.resolve_right fun hm1 ↦ by
      let z : Fin (Ξ.numBasis + 1) → ℝ := fun r ↦ if r.val = 0 then y else t (r.val - 1)
      refine not_exists_strictMono_alternating_succ hΞ hp ⟨z, c, -1,
        Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_, fun r ↦ ?_, by simp, fun r ↦ ?_⟩
      · dsimp only [z]; rw [Fin.val_castSucc, Fin.val_succ]
        by_cases hr0 : r.val = 0
        · rw [ite_eq_left hr0, ite_eq_right (by omega), show r.val + 1 - 1 = 0 by omega,
            ht 0 hpos]; exact hlt0
        · rw [ite_eq_right hr0, ite_eq_right (by omega), ht _ (by omega), ht _ (by omega)]
          exact hτ_mono (Fin.mk_lt_mk.mpr (by omega))
      · dsimp only [z]; split_ifs <;> [exact hy_mem; (rw [ht _ (by omega)]; exact hτ_mem _)]
      · dsimp only [z]; split_ifs with hr0
        · rw [hr0, pow_zero, mul_one, ← hm1, hsy_mul]; exact zero_lt_one.trans hy_gt
        · rw [ht _ (by omega), heval]; have hm : r.val = (r.val - 1) + 1 := by omega
          change 0 < -1 * (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ (r.val - 1)
          have hs : -1 * (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ (r.val - 1) = 1 := by
            conv_lhs => arg 1; arg 2; rw [hm]
            rw [pow_succ]; linear_combination neg_one_pow_mul_self (r.val - 1)
          rw [hs]; exact zero_lt_one
    exact ⟨i_first, strictMono_update hτ_mono i_first (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
      (fun _ hj ↦ hlt0.trans (hτ_mono hj)), by simpa [i_first, hsy1] using hsy_mul⟩
  · by_cases hgt_last : τ i_last < y
    · have hsy_last : sy = (-1 : ℝ) ^ i_last.val := by
        by_contra hne
        have hsy_neg : sy = -((-1 : ℝ) ^ i_last.val) := by
          rcases hsy_or with h1 | hm1 <;>
            rcases neg_one_pow_eq_or ℝ i_last.val with hp1 | hm1' <;> simp_all
        let z : Fin (Ξ.numBasis + 1) → ℝ := fun r ↦ if r.val < Ξ.numBasis then t r.val else y
        refine not_exists_strictMono_alternating_succ hΞ hp ⟨z, c, 1,
          Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_, fun r ↦ ?_, by simp, fun r ↦ ?_⟩
        · dsimp only [z]; rw [Fin.val_castSucc, Fin.val_succ]; split_ifs with h0 h1 <;> try omega
          · rw [ht _ h0, ht _ h1]; exact hτ_mono (Fin.mk_lt_mk.mpr (by omega))
          · have hr_eq : r.val = Ξ.numBasis - 1 := by omega
            simp_rw [hr_eq] at h0 ⊢; rw [ht _ h0]; exact hgt_last
        · dsimp only [z]; split_ifs with hr <;>
            [rw [ht _ hr]; skip] <;> [exact hτ_mem _; exact hy_mem]
        · dsimp only [z]; rw [one_mul]; split_ifs with hr
          · rw [ht _ hr, heval]; change 0 < (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ r.val
            rw [neg_one_pow_mul_self]; exact zero_lt_one
          · have hr_eq : r.val = i_last.val + 1 := by dsimp [i_last]; omega
            rw [hr_eq, pow_succ, show (-1 : ℝ) ^ i_last.val * -1 = sy by linarith, hsy_mul]
            exact zero_lt_one.trans hy_gt
      exact ⟨i_last, strictMono_update hτ_mono i_last (fun _ hj ↦ (hτ_mono hj).trans hgt_last)
        (fun j hj ↦ absurd hj (not_lt.mpr (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt)))),
        by rw [← hsy_last, hsy_mul]⟩
    · have hy_gt0 : τ i_first < y := lt_of_le_of_ne (not_lt.mp hlt0) (hy_ne i_first).symm
      have hy_lt_last : y < τ i_last := lt_of_le_of_ne (not_lt.mp hgt_last) (hy_ne i_last)
      let S : Finset (Fin Ξ.numBasis) := Finset.univ.filter fun j ↦ τ j < y
      have hS : S.Nonempty := ⟨i_first, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_gt0⟩⟩
      let k : Fin Ξ.numBasis := S.max' hS
      have hk_lt : τ k < y := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      have hk_not_last : k.val + 1 < Ξ.numBasis := by
        by_contra hge; have hk_eq : k = i_last := Fin.ext (by dsimp [i_last]; omega)
        exact (lt_irrefl y) (hy_lt_last.trans (hk_eq ▸ hk_lt))
      let k1 : Fin Ξ.numBasis := ⟨k.val + 1, hk_not_last⟩
      have hy_lt_k1 : y < τ k1 := lt_of_le_of_ne (by
        by_contra hlt; exact Nat.not_succ_le_self k.val
          (Finset.le_max' S k1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)))
        (hy_ne k1)
      by_cases hsy_k : sy = (-1 : ℝ) ^ k.val
      · exact ⟨k, strictMono_update hτ_mono k (fun _ hj ↦ (hτ_mono hj).trans hk_lt)
          (fun _ hj ↦ hy_lt_k1.trans_le (hτ_mono.monotone (Fin.mk_le_mk.mpr hj))),
          by rw [← hsy_k, hsy_mul]⟩
      · have hsy_k1 : sy = (-1 : ℝ) ^ k1.val := by
          change sy = (-1 : ℝ) ^ (k.val + 1); rw [pow_succ]
          rcases hsy_or with h1 | hm1 <;>
            rcases neg_one_pow_eq_or ℝ k.val with hp1 | hm1' <;> simp_all
        exact ⟨k1, strictMono_update hτ_mono k1 (fun _ hj ↦
            (hτ_mono.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hj))).trans_lt hk_lt)
          (fun _ hj ↦ hy_lt_k1.trans (hτ_mono hj)), by rw [← hsy_k1, hsy_mul]⟩
private lemma exists_isChebyshevDemkoPair {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree) :
    ∃ c τ : Fin Ξ.numBasis → ℝ, IsChebyshevDemkoPair Ξ c τ := by
  classical
  let U : Set (Fin Ξ.numBasis → ℝ) :=
    {x | (∀ i, x i ∈ Ξ.paramInterval) ∧ StrictMono x ∧ ∀ i, 0 < KnotVector.basisFun Ξ i (x i)}
  have hU_ne : U.Nonempty := ⟨grevilleNode Ξ, grevilleNode_mem_paramInterval hΞ hp,
    strictMono_grevilleNode hΞ hp, basisFun_grevilleNode_pos hΞ hp⟩
  let Φ : (Fin Ξ.numBasis → ℝ) → ℝ := fun x ↦ ∑ j, |alternatingCoeff Ξ x j|
  have hΦ_bdd : BddBelow (Φ '' U) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  let Φstar : ℝ := sInf (Φ '' U)
  have hseq_ex : ∀ k : ℕ, ∃ x ∈ U, Φ x < Φstar + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨x, hx, rfl⟩, hxk⟩ := exists_lt_of_csInf_lt (hU_ne.image Φ) (lt_add_of_pos_right
      Φstar (div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)))
    exact ⟨x, hx, hxk⟩
  choose xseq hxseq_mem hxseq_lt using hseq_ex
  let cseq : ℕ → Fin Ξ.numBasis → ℝ := fun k ↦ alternatingCoeff Ξ (xseq k)
  let K : Set ((Fin Ξ.numBasis → ℝ) × (Fin Ξ.numBasis → ℝ)) :=
    (Set.pi Set.univ fun _ ↦ Ξ.paramInterval) ×ˢ
      (Set.pi Set.univ fun _ ↦ Set.Icc (-(Φstar + 1)) (Φstar + 1))
  have hK_cpt : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_paramInterval Ξ).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hseq_K : ∀ k : ℕ, (xseq k, cseq k) ∈ K := fun k ↦ by
    refine ⟨fun i _ ↦ (hxseq_mem k).1 i, fun j _ ↦ abs_le.mp ?_⟩
    have h1 := Finset.single_le_sum (fun m _ ↦ abs_nonneg (cseq k m)) (Finset.mem_univ j)
    have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) k) zero_lt_one).le
    exact h1.trans ((hxseq_lt k).le.trans (by linarith))
  obtain ⟨⟨τ, cstar⟩, hτc_K, φ, hφ_mono, hφ_tend⟩ := hK_cpt.tendsto_subseq hseq_K
  have hτ_mem : ∀ i, τ i ∈ Ξ.paramInterval := fun i ↦ hτc_K.1 i (Set.mem_univ i)
  have hx_tend : ∀ i, Filter.Tendsto (fun k ↦ xseq (φ k) i) Filter.atTop (nhds (τ i)) := fun i ↦
    (continuous_apply i).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hφ_tend)
  have hc_tend : ∀ j, Filter.Tendsto (fun k ↦ cseq (φ k) j) Filter.atTop (nhds (cstar j)) :=
    fun j ↦ (continuous_apply j).continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hφ_tend)
  have heval : ∀ i, splineEval Ξ cstar (τ i) = (-1 : ℝ) ^ i.val := fun i ↦ by
    have hlim_lhs : Filter.Tendsto (fun k ↦ splineEval Ξ (cseq (φ k)) (xseq (φ k) i))
        Filter.atTop (nhds (splineEval Ξ cstar (τ i))) := by
      simp_rw [splineEval_apply]; refine tendsto_sum_fin Finset.univ fun j _ ↦ (hc_tend j).mul ?_
      exact ((KnotVector.continuousOn_basisFun hΞ hp j) (τ i) (hτ_mem i)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hx_tend i, Filter.Eventually.of_forall fun k ↦ (hxseq_mem (φ k)).1 i⟩)
    have hconst : ∀ k, splineEval Ξ (cseq (φ k)) (xseq (φ k) i) = (-1 : ℝ) ^ i.val := fun k ↦
      splineEval_alternatingCoeff ((det_collocationMatrix_pos hΞ hp (hxseq_mem (φ k)).1
        (hxseq_mem (φ k)).2.1 (hxseq_mem (φ k)).2.2).ne'.isUnit) i
    exact tendsto_nhds_unique hlim_lhs (by simp_rw [hconst]; exact tendsto_const_nhds)
  have hτ_monotone : Monotone τ := fun a b hab ↦
    le_of_tendsto_of_tendsto (hx_tend a) (hx_tend b)
      (Filter.Eventually.of_forall fun k ↦ (hxseq_mem (φ k)).2.1.monotone hab)
  have hτ_mono : StrictMono τ := fun a b hab ↦ by
    let a1 : Fin Ξ.numBasis := ⟨a.val + 1, (Nat.succ_le_of_lt hab).trans_lt b.isLt⟩
    have hne : τ a ≠ τ a1 := fun heq ↦ by
      have h2 := heval a1; rw [← heq, heval a] at h2
      change (-1 : ℝ) ^ a.val = (-1 : ℝ) ^ (a.val + 1) at h2; rw [pow_succ] at h2
      rcases neg_one_pow_eq_or ℝ a.val with hp1 | hm1 <;> linarith
    exact (lt_of_le_of_ne (hτ_monotone (Fin.mk_le_mk.mpr (Nat.le_succ _))) hne).trans_le
      (hτ_monotone (Fin.mk_le_mk.mpr hab))
  obtain ⟨hτ_diag, hc_eq⟩ := diag_pos_and_eq_alternatingCoeff_of_eval hΞ hp hτ_mono hτ_mem heval
  have hΦ_eq : Φ τ = Φstar := by
    have hlim1 : Filter.Tendsto (fun k ↦ Φ (xseq (φ k))) Filter.atTop (nhds (Φ τ)) := by
      dsimp only [Φ]; simp_rw [← hc_eq]
      exact tendsto_sum_fin Finset.univ fun j _ ↦ (hc_tend j).abs
    have hup : Filter.Tendsto (fun k ↦ Φstar + 1 / ((φ k : ℝ) + 1))
        Filter.atTop (nhds Φstar) := by
      have h0 : Filter.Tendsto (fun k ↦ Φstar + (1 : ℝ) / ((φ k : ℝ) + 1))
          Filter.atTop (nhds (Φstar + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
      rwa [add_zero] at h0
    exact tendsto_nhds_unique hlim1 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hup (fun k ↦ csInf_le hΦ_bdd (Set.mem_image_of_mem Φ (hxseq_mem (φ k))))
      (fun k ↦ (hxseq_lt (φ k)).le))
  refine ⟨cstar, τ, hτ_mono, hτ_mem, heval, le_antisymm ?_ ?_⟩
  · by_contra hgt1; push Not at hgt1
    obtain ⟨ystar, hy_mem, hy_eq⟩ :=
      exists_mem_paramInterval_abs_splineEval_eq_splineSupNorm hΞ hp cstar
    rw [← hy_eq] at hgt1
    obtain ⟨i₀, hτ'_mono, hi₀_val⟩ :=
      exists_remez_single_exchange hΞ hp hτ_mono hτ_mem heval hy_mem hgt1
    let τ' : Fin Ξ.numBasis → ℝ := Function.update τ i₀ ystar
    have hτ'_mem : ∀ i, τ' i ∈ Ξ.paramInterval := fun i ↦ by
      by_cases h : i = i₀ <;>
        [simpa [τ', h] using hy_mem; simpa [τ', Function.update_of_ne h] using hτ_mem i]
    have hτ'_diag : ∀ i, 0 < KnotVector.basisFun Ξ i (τ' i) :=
      basisFun_pos_of_alternating hΞ hp hτ'_mem hτ'_mono cstar (σ := 1) fun i ↦ by
        rw [← splineEval_apply, one_mul]
        by_cases h : i = i₀
        · subst h; rw [show τ' i = ystar from Function.update_self i ystar τ, hi₀_val]
          exact zero_lt_one.trans hgt1
        · rw [show τ' i = τ i from Function.update_of_ne h ystar τ, heval i, neg_one_pow_mul_self]
          exact zero_lt_one
    have hunit' := (det_collocationMatrix_pos hΞ hp hτ'_mem hτ'_mono hτ'_diag).ne'.isUnit
    let B' : Matrix (Fin Ξ.numBasis) (Fin Ξ.numBasis) ℝ := (collocationMatrix Ξ τ')⁻¹
    have hc_rep : cstar = B' *ᵥ fun i ↦ splineEval Ξ cstar (τ' i) := by
      have hmv : collocationMatrix Ξ τ' *ᵥ cstar = fun i ↦ splineEval Ξ cstar (τ' i) := by
        ext i; exact collocationMatrix_mulVec_apply Ξ τ' cstar i
      rw [← hmv, inv_mulVec_mulVec hunit']
    have hdiff_j : ∀ j, |cstar j| - |alternatingCoeff Ξ τ' j| =
        (|splineEval Ξ cstar ystar| - 1) * |B' j i₀| := fun j ↦ by
      have habs_c : |cstar j| = (-1 : ℝ) ^ j.val * cstar j := by
        rw [← abs_neg_one_pow_mul j.val,
          abs_of_nonneg (hc_eq ▸ sign_mul_alternatingCoeff_pos hΞ hp hτ_mem hτ_mono hτ_diag j).le]
      have habs_c' : |alternatingCoeff Ξ τ' j| = ∑ i, |B' j i| := by
        rw [← abs_neg_one_pow_mul j.val,
          abs_of_nonneg (sign_mul_alternatingCoeff_pos hΞ hp hτ'_mem hτ'_mono hτ'_diag j).le,
          sign_mul_alternatingCoeff_eq_sum_abs hΞ hp hτ'_mem hτ'_mono hτ'_diag j]
      rw [habs_c, habs_c', congrFun hc_rep j, Matrix.mulVec, dotProduct, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      have hterm : ∀ i, (-1 : ℝ) ^ j.val * (B' j i * splineEval Ξ cstar (τ' i)) - |B' j i| =
          |B' j i| * ((-1 : ℝ) ^ i.val * splineEval Ξ cstar (τ' i) - 1) := fun i ↦ by
        have hchk := checkerboard_inv_collocationMatrix hΞ hp hτ'_mem hτ'_mono hτ'_diag i j
        have hB' : |B' j i| = (-1 : ℝ) ^ (i.val + j.val) * B' j i := by
          rw [← abs_neg_one_pow_mul (i.val + j.val), abs_of_nonneg hchk]
        rw [hB', pow_add]
        linear_combination
          -((-1 : ℝ) ^ j.val * B' j i * splineEval Ξ cstar (τ' i) * neg_one_pow_mul_self i.val)
      simp_rw [hterm]; rw [Finset.sum_eq_single i₀]
      · rw [show τ' i₀ = ystar from Function.update_self i₀ ystar τ, hi₀_val, mul_comm]
      · intro i _ hi; rw [show τ' i = τ i from Function.update_of_ne hi ystar τ, heval i,
          neg_one_pow_mul_self, sub_self, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ i₀) h
    have ⟨j₀, hj₀⟩ : ∃ j, B' j i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hmul := congrArg (fun M : Matrix (Fin Ξ.numBasis) (Fin Ξ.numBasis) ℝ ↦ M i₀ i₀)
        (Matrix.mul_nonsing_inv (collocationMatrix Ξ τ') hunit')
      simp [B', Matrix.mul_apply, hall] at hmul
    have hsum : Φ τ - Φ τ' = (|splineEval Ξ cstar ystar| - 1) * ∑ j, |B' j i₀| := by
      dsimp only [Φ]; simp_rw [← hc_eq, ← Finset.sum_sub_distrib, hdiff_j, ← Finset.mul_sum]
    have hdiff_pos : 0 < Φ τ - Φ τ' := hsum ▸ mul_pos (sub_pos.mpr hgt1)
      (Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨j₀, Finset.mem_univ j₀, abs_pos.mpr hj₀⟩)
    linarith [csInf_le hΦ_bdd (Set.mem_image_of_mem Φ ⟨hτ'_mem, hτ'_mono, hτ'_diag⟩)]
  · let i₀ : Fin Ξ.numBasis := ⟨0, KnotVector.IsOpen.numBasis_pos hΞ⟩
    have h := abs_splineEval_le_splineSupNorm hΞ cstar (hτ_mem i₀)
    rwa [heval i₀, Fin.val_mk, pow_zero, abs_one] at h
private lemma eq_of_isChebyshevDemkoPair_coeff {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) {c₁ τ₁ c₂ τ₂ : Fin Ξ.numBasis → ℝ} (h₁ : IsChebyshevDemkoPair Ξ c₁ τ₁)
    (h₂ : IsChebyshevDemkoPair Ξ c₂ τ₂) : c₁ = c₂ := by
  have hle : ∀ {a b t : Fin Ξ.numBasis → ℝ}, splineSupNorm Ξ a = 1 → StrictMono t →
      (∀ i, t i ∈ Ξ.paramInterval) → (∀ i, splineEval Ξ b (t i) = (-1 : ℝ) ^ i.val) →
      ∀ j, (-1 : ℝ) ^ j.val * a j ≤ (-1 : ℝ) ^ j.val * b j := by
    intro a b t ha_norm ht_mono ht_mem hb_eval j
    obtain ⟨ht_diag, hb_eq⟩ :=
      diag_pos_and_eq_alternatingCoeff_of_eval hΞ hp ht_mono ht_mem hb_eval
    have hunit := (det_collocationMatrix_pos hΞ hp ht_mem ht_mono ht_diag).ne'.isUnit
    have ha_rep : a = (collocationMatrix Ξ t)⁻¹ *ᵥ fun i ↦ splineEval Ξ a (t i) := by
      have hmv : collocationMatrix Ξ t *ᵥ a = fun i ↦ splineEval Ξ a (t i) := by
        ext i; exact collocationMatrix_mulVec_apply Ξ t a i
      rw [← hmv, inv_mulVec_mulVec hunit]
    rw [hb_eq, sign_mul_alternatingCoeff_eq_sum_abs hΞ hp ht_mem ht_mono ht_diag j,
      congrFun ha_rep j, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs_a : |splineEval Ξ a (t i)| ≤ 1 :=
      ha_norm ▸ abs_splineEval_le_splineSupNorm hΞ a (ht_mem i)
    calc (-1 : ℝ) ^ j.val * ((collocationMatrix Ξ t)⁻¹ j i * splineEval Ξ a (t i))
        ≤ |(-1 : ℝ) ^ j.val * ((collocationMatrix Ξ t)⁻¹ j i * splineEval Ξ a (t i))| :=
          le_abs_self _
      _ = |(collocationMatrix Ξ t)⁻¹ j i| * |splineEval Ξ a (t i)| := by
          rw [abs_neg_one_pow_mul, abs_mul]
      _ ≤ |(collocationMatrix Ξ t)⁻¹ j i| := by
          simpa using mul_le_mul_of_nonneg_left habs_a (abs_nonneg _)
  ext j
  exact mul_left_cancel₀ (pow_ne_zero j.val (by norm_num))
    (le_antisymm (hle h₁.2.2.2 h₂.1 h₂.2.1 h₂.2.2.1 j) (hle h₂.2.2.2 h₁.1 h₁.2.1 h₁.2.2.1 j))
private lemma exists_ne_on_Ioo_of_alternatingCoeff {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) {c τ : Fin Ξ.numBasis → ℝ} (hτ_mono : StrictMono τ)
    (hτ_mem : ∀ i, τ i ∈ Ξ.paramInterval) (heval : ∀ i, splineEval Ξ c (τ i) = (-1 : ℝ) ^ i.val)
    {a b : ℝ} (hab : a < b) (ha : a ∈ Ξ.paramInterval) (hb : b ∈ Ξ.paramInterval) (val : ℝ) :
    ∃ v ∈ Set.Ioo a b, splineEval Ξ c v ≠ val := by
  by_contra hall; push Not at hall
  obtain ⟨hτ_diag, hc_eq⟩ := diag_pos_and_eq_alternatingCoeff_of_eval hΞ hp hτ_mono hτ_mem heval
  let k : ℕ → ℝ := Ξ.expandedKnot
  have hk_mono : Monotone k := Ξ.expandedKnot_monotone hΞ.isAdmissible
  have hkp : k Ξ.degree = Ξ.firstKnot :=
    KnotVector.IsOpen.expandedKnot_eq_firstKnot_of_le hΞ le_rfl
  have hkn : k Ξ.numBasis = Ξ.lastKnot :=
    KnotVector.IsOpen.expandedKnot_eq_lastKnot_of_ge hΞ le_rfl
  rw [KnotVector.paramInterval_def] at ha hb
  let f : ℕ → ℝ := fun q ↦ min b (max a (k q))
  have hfp : f Ξ.degree = a := by dsimp [f]; rw [hkp, max_eq_left ha.1, min_eq_right hab.le]
  have hfn : f Ξ.numBasis = b := by
    dsimp [f]; rw [hkn, max_eq_right (hab.le.trans hb.2), min_eq_left hb.2]
  have ⟨q, hq_mem, hfq⟩ : ∃ q ∈ Finset.Ico Ξ.degree Ξ.numBasis, f q < f (q + 1) := by
    by_contra hno; push Not at hno
    have hsum : (∑ q ∈ Finset.Ico Ξ.degree Ξ.numBasis, (f (q + 1) - f q)) ≤ 0 :=
      Finset.sum_nonpos fun q hq ↦ sub_nonpos.mpr (hno q hq)
    have hle_deg : Ξ.degree ≤ Ξ.numBasis := by
      have := KnotVector.IsOpen.degree_add_one_le_numBasis hΞ; omega
    rw [Finset.sum_Ico_sub f hle_deg, hfn, hfp] at hsum; linarith
  rw [Finset.mem_Ico] at hq_mem
  let u : ℝ := f q; let w : ℝ := f (q + 1)
  have hau : a ≤ u := le_min hab.le (le_max_left a (k q))
  have hwb : w ≤ b := min_le_left b _
  have hkqu : k q ≤ u := not_lt.mp fun hlt ↦
    lt_irrefl u (lt_min (hfq.trans_le hwb) (hlt.trans_le (le_max_right a (k q))))
  have hwkq1 : w ≤ k (q + 1) := not_lt.mp fun hlt ↦
    lt_irrefl w ((min_le_right b _).trans_lt (max_lt (hau.trans_lt hfq) hlt))
  have hkq_lt : k q < k (q + 1) := (hkqu.trans_lt hfq).trans_le hwkq1
  let P : Polynomial ℝ := ∑ j : Fin Ξ.numBasis,
    Polynomial.C (c j - val) * basisPoly k (k q) (k (q + 1)) Ξ.degree j.val
  have hP_zero : ∀ x ∈ Set.Ioo u w, P.eval x = 0 := fun x hx ↦ by
    have hx_ab : x ∈ Set.Ioo a b := ⟨hau.trans_lt hx.1, hx.2.trans_le hwb⟩
    have hx_param : x ∈ Ξ.paramInterval := by
      rw [KnotVector.paramInterval_def]; exact ⟨ha.1.trans hx_ab.1.le, hx_ab.2.le.trans hb.2⟩
    have hx_lt_last : x < k (Ξ.numBasis - 1 + 1) := by
      rw [Nat.sub_add_cancel (KnotVector.IsOpen.numBasis_pos hΞ)]
      exact (hx.2.trans_le hwkq1).trans_le (hk_mono hq_mem.2)
    have hfree : ∀ m, k m ≤ k q ∨ k (q + 1) ≤ k m := fun m ↦
      (le_or_gt m q).imp (hk_mono ·) (hk_mono ·)
    have hb_eq : ∀ j : Fin Ξ.numBasis,
        (basisPoly k (k q) (k (q + 1)) Ξ.degree j.val).eval x =
          KnotVector.basisFun Ξ j x := fun j ↦ by
      have hx_span : x ∈ Set.Ioo (k q) (k (q + 1)) := ⟨hkqu.trans_lt hx.1, hx.2.trans_le hwkq1⟩
      rw [← basis_eq_eval_basisPoly hfree Ξ.degree j.val hx_span, KnotVector.basisFun_apply,
        clampedBasis_eq_basis_of_lt _ _ _ _ hx_lt_last]
    have hev : P.eval x = ∑ j : Fin Ξ.numBasis, (c j - val) * KnotVector.basisFun Ξ j x := by
      change Polynomial.evalRingHom x P = _; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (Polynomial.C (c j - val) * basisPoly k (k q) (k (q + 1)) Ξ.degree j.val).eval x = _
      rw [Polynomial.eval_mul, Polynomial.eval_C, hb_eq j]
    rw [hev, Finset.sum_congr rfl fun j _ ↦ sub_mul (c j) val _, Finset.sum_sub_distrib,
      ← Finset.mul_sum, KnotVector.sum_basisFun_eq_one hΞ hx_param, mul_one, ← splineEval_apply,
      hall x hx_ab, sub_self]
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.Ioo_infinite hfq).mono fun x hx ↦ hP_zero x hx)
  have hcoeff : ∀ (idx : ℕ) (hidx : idx < Ξ.numBasis),
      idx ∈ activeSpanIndices Ξ.degree q → c ⟨idx, hidx⟩ = val := fun idx hidx hact ↦ by
    have h0 := congrArg (deBoorFixDual k Ξ.degree idx (k q)) hP0
    rw [deBoorFixDual_zero, deBoorFixDual_sum] at h0
    have ht : ∀ j : Fin Ξ.numBasis, deBoorFixDual k Ξ.degree idx (k q)
        (Polynomial.C (c j - val) * basisPoly k (k q) (k (q + 1)) Ξ.degree j.val) =
        (c j - val) * if idx = j.val then 1 else 0 := fun j ↦ by
      rw [← Polynomial.smul_eq_C_mul, deBoorFixDual_smul,
        deBoorFixDual_basisPoly hk_mono hq_mem.1 hkq_lt (k q) hact j.val]
    simp_rw [ht] at h0
    rw [Finset.sum_eq_single ⟨idx, hidx⟩
      (fun j _ hj ↦ by rw [ite_eq_right (fun h ↦ hj (Fin.ext h.symm)), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one] at h0
    exact sub_eq_zero.mp h0
  have hq1_lt : q - 1 < Ξ.numBasis := by omega
  have hp0 := hc_eq ▸ sign_mul_alternatingCoeff_pos hΞ hp hτ_mem hτ_mono hτ_diag ⟨q - 1, hq1_lt⟩
  have hp1 := hc_eq ▸ sign_mul_alternatingCoeff_pos hΞ hp hτ_mem hτ_mono hτ_diag ⟨q, hq_mem.2⟩
  rw [hcoeff (q - 1) hq1_lt (by rw [mem_activeSpanIndices]; omega), Fin.val_mk] at hp0
  rw [hcoeff q hq_mem.2 (by rw [mem_activeSpanIndices]; omega), Fin.val_mk,
    show q = (q - 1) + 1 by omega, pow_succ] at hp1
  linarith
private lemma not_lt_of_isChebyshevDemkoPair_node {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) {c τ₁ τ₂ : Fin Ξ.numBasis → ℝ} (h₁ : IsChebyshevDemkoPair Ξ c τ₁)
    (h₂ : IsChebyshevDemkoPair Ξ c τ₂) (i₀ : Fin Ξ.numBasis) : ¬ τ₁ i₀ < τ₂ i₀ := by
  classical
  intro hlt
  let t₁ : ℕ → ℝ := fun m ↦ if hm : m < Ξ.numBasis then τ₁ ⟨m, hm⟩ else 0
  let t₂ : ℕ → ℝ := fun m ↦ if hm : m < Ξ.numBasis then τ₂ ⟨m, hm⟩ else 0
  have ht₁ : ∀ m (hm : m < Ξ.numBasis), t₁ m = τ₁ ⟨m, hm⟩ := fun _ hm ↦ dite_eq_left hm
  have ht₂ : ∀ m (hm : m < Ξ.numBasis), t₂ m = τ₂ ⟨m, hm⟩ := fun _ hm ↦ dite_eq_left hm
  by_cases hov : ∃ h1 : i₀.val + 1 < Ξ.numBasis, τ₁ ⟨i₀.val + 1, h1⟩ ≤ τ₂ i₀
  · obtain ⟨h1, hle⟩ := hov
    have hlt' : τ₁ ⟨i₀.val + 1, h1⟩ < τ₂ i₀ := lt_of_le_of_ne hle fun heq ↦ by
      have e1 := h₁.2.2.1 ⟨i₀.val + 1, h1⟩; rw [heq, h₂.2.2.1 i₀] at e1
      change (-1 : ℝ) ^ i₀.val = (-1 : ℝ) ^ (i₀.val + 1) at e1; rw [pow_succ] at e1
      rcases neg_one_pow_eq_or ℝ i₀.val with hp1 | hm1 <;> linarith
    let z : Fin (Ξ.numBasis + 1) → ℝ := fun r ↦
      if r.val ≤ i₀.val + 1 then t₁ r.val else t₂ (r.val - 2)
    refine not_exists_strictMono_alternating_succ hΞ hp ⟨z, c, 1,
      Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_, fun r ↦ ?_, by simp, fun r ↦ ?_⟩
    · dsimp only [z]; rw [Fin.val_castSucc, Fin.val_succ]; split_ifs with c0 c1 <;> try omega
      · rw [ht₁ _ (by omega), ht₁ _ (by omega)]; exact h₁.1 (Fin.mk_lt_mk.mpr (by omega))
      · have hr_eq : r.val = i₀.val + 1 := by omega
        simp_rw [hr_eq, ht₁ _ h1, show i₀.val + 1 + 1 - 2 = i₀.val by omega, ht₂ _ i₀.isLt]
        exact hlt'
      · rw [ht₂ _ (by omega), ht₂ _ (by omega)]; exact h₂.1 (Fin.mk_lt_mk.mpr (by omega))
    · dsimp only [z]; split_ifs with hr <;>
        [rw [ht₁ _ (by omega)]; rw [ht₂ _ (by omega)]] <;> [exact h₁.2.1 _; exact h₂.2.1 _]
    · dsimp only [z]; rw [one_mul]; split_ifs with hr
      · rw [ht₁ _ (by omega), h₁.2.2.1]; change 0 < (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ r.val
        rw [neg_one_pow_mul_self]; exact zero_lt_one
      · rw [ht₂ _ (by omega), h₂.2.2.1]; change 0 < (-1 : ℝ) ^ r.val * (-1 : ℝ) ^ (r.val - 2)
        have hm : r.val = (r.val - 2) + 2 := by omega
        have hp2 : (-1 : ℝ) ^ r.val = (-1 : ℝ) ^ (r.val - 2) := by
          conv_lhs => rw [hm]
          rw [pow_add, neg_one_sq, mul_one]
        rw [hp2, neg_one_pow_mul_self]; exact zero_lt_one
  · push Not at hov
    obtain ⟨v, hv_mem, hv_ne⟩ := exists_ne_on_Ioo_of_alternatingCoeff hΞ hp h₁.1 h₁.2.1 h₁.2.2.1
      hlt (h₁.2.1 i₀) (h₂.2.1 i₀) ((-1 : ℝ) ^ i₀.val)
    have hv_param : v ∈ Ξ.paramInterval := by
      have ha := h₁.2.1 i₀; have hb := h₂.2.1 i₀; rw [KnotVector.paramInterval_def] at ha hb ⊢
      exact ⟨ha.1.trans hv_mem.1.le, hv_mem.2.le.trans hb.2⟩
    have hv_lt1 : (-1 : ℝ) ^ i₀.val * splineEval Ξ c v < 1 := lt_of_le_of_ne
      ((le_abs_self _).trans ((abs_neg_one_pow_mul _ _).trans_le
        (h₁.2.2.2 ▸ abs_splineEval_le_splineSupNorm hΞ c hv_param))) fun heq ↦ hv_ne <| by
        linear_combination
          (-1 : ℝ) ^ i₀.val * heq - splineEval Ξ c v * neg_one_pow_mul_self i₀.val
    let δ : ℝ := min ((1 - (-1 : ℝ) ^ i₀.val * splineEval Ξ c v) / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    let c' : Fin Ξ.numBasis → ℝ := c - fun _ ↦ (-1 : ℝ) ^ i₀.val * (1 - δ)
    have hc'_eval : ∀ y ∈ Ξ.paramInterval,
        splineEval Ξ c' y = splineEval Ξ c y - (-1 : ℝ) ^ i₀.val * (1 - δ) := fun y hy ↦ by
      rw [splineEval_sub, splineEval_const hΞ _ hy]
    let z : Fin (Ξ.numBasis + 1) → ℝ := fun r ↦
      if r.val ≤ i₀.val then t₁ r.val else if r.val = i₀.val + 1 then v
      else if r.val = i₀.val + 2 then τ₂ i₀ else t₁ (r.val - 2)
    refine not_exists_strictMono_alternating_succ hΞ hp ⟨z, c', 1,
      Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_, fun r ↦ ?_, by simp, fun r ↦ ?_⟩
    · dsimp only [z]; rw [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> try omega
      · rw [ht₁ _ (by omega), ht₁ _ (by omega)]; exact h₁.1 (Fin.mk_lt_mk.mpr (by omega))
      · have heq : r.val = i₀.val := by omega
        simp_rw [heq, ht₁ _ i₀.isLt]; exact hv_mem.1
      · exact hv_mem.2
      · have hi1 : i₀.val + 1 < Ξ.numBasis := by have := r.isLt; omega
        rw [show r.val + 1 - 2 = i₀.val + 1 by omega, ht₁ _ hi1]; exact hov hi1
      · rw [ht₁ _ (by omega), ht₁ _ (by omega)]; exact h₁.1 (Fin.mk_lt_mk.mpr (by omega))
    · dsimp only [z]; split_ifs <;>
        [rw [ht₁ _ (by omega)]; exact hv_param; exact h₂.2.1 i₀; rw [ht₁ _ (by omega)]] <;>
        exact h₁.2.1 _
    · have hτ₁_pos : ∀ j : Fin Ξ.numBasis, 0 < (-1 : ℝ) ^ j.val * splineEval Ξ c' (τ₁ j) := by
        intro j; rw [hc'_eval (τ₁ j) (h₁.2.1 j), h₁.2.2.1 j, mul_sub, neg_one_pow_mul_self,
          ← mul_assoc, ← pow_add]
        rcases neg_one_pow_eq_or ℝ (j.val + i₀.val) with hp1 | hm1 <;> [rw [hp1]; rw [hm1]] <;>
          linarith
      rw [one_mul]; dsimp only [z]; split_ifs with h1 h2 h3
      · rw [ht₁ _ (by omega)]; exact hτ₁_pos ⟨r.val, by omega⟩
      · rw [h2, hc'_eval v hv_param, pow_succ]
        have hδ_le1 : δ ≤ (1 - (-1 : ℝ) ^ i₀.val * splineEval Ξ c v) / 2 := min_le_left _ _
        have : (-1 : ℝ) ^ i₀.val * -1 * (splineEval Ξ c v - (-1 : ℝ) ^ i₀.val * (1 - δ)) =
            (1 - δ) - (-1 : ℝ) ^ i₀.val * splineEval Ξ c v := by
          linear_combination (1 - δ) * neg_one_pow_mul_self i₀.val
        linarith
      · rw [h3, hc'_eval (τ₂ i₀) (h₂.2.1 i₀), h₂.2.2.1 i₀, pow_add]
        have : (-1 : ℝ) ^ i₀.val * (-1 : ℝ) ^ 2 *
            ((-1 : ℝ) ^ i₀.val - (-1 : ℝ) ^ i₀.val * (1 - δ)) = δ := by
          linear_combination δ * neg_one_pow_mul_self i₀.val
        linarith
      · have hm : r.val = (r.val - 2) + 2 := by omega
        have hp2 : (-1 : ℝ) ^ r.val = (-1 : ℝ) ^ (r.val - 2) := by
          rw [hm, pow_add, neg_one_sq, mul_one, Nat.add_sub_cancel]
        rw [hp2, ht₁ _ (by omega)]; exact hτ₁_pos ⟨r.val - 2, by omega⟩
/-- **Demko–Mørken–Smith Theorem**: for every open knot vector `Ξ` of degree `1 ≤ Ξ.degree`, there
exists a unique pair `(c, τ)` of Chebyshev spline coefficients and Demko collocation abscissae. -/
theorem existsUnique_isChebyshevDemkoPair {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree) :
    ∃! p : (Fin Ξ.numBasis → ℝ) × (Fin Ξ.numBasis → ℝ), IsChebyshevDemkoPair Ξ p.1 p.2 := by
  obtain ⟨c, τ, hpair⟩ := exists_isChebyshevDemkoPair hΞ hp
  refine ⟨(c, τ), hpair, ?_⟩; rintro ⟨c', τ'⟩ hpair'
  have hc_eq : c' = c := eq_of_isChebyshevDemkoPair_coeff hΞ hp hpair' hpair; subst hc_eq
  exact Prod.ext rfl (funext fun i ↦ le_antisymm
    (not_lt.mp (not_lt_of_isChebyshevDemkoPair_node hΞ hp hpair hpair' i))
    (not_lt.mp (not_lt_of_isChebyshevDemkoPair_node hΞ hp hpair' hpair i)))
/-- Coefficient vector of the unique Chebyshev equioscillating B-spline on `Ξ` (or `0`). -/
noncomputable def chebyshevSplineCoeff (Ξ : KnotVector) : Fin Ξ.numBasis → ℝ := by
  classical
  exact if h : Ξ.IsOpen ∧ 1 ≤ Ξ.degree then (existsUnique_isChebyshevDemkoPair h.1 h.2).choose.1
    else 0
/-- Definitional formula for `PaperLib.BSpline.chebyshevSplineCoeff`. -/
theorem chebyshevSplineCoeff_def (Ξ : KnotVector) : chebyshevSplineCoeff Ξ = by
    classical
    exact if h : Ξ.IsOpen ∧ 1 ≤ Ξ.degree then
      (existsUnique_isChebyshevDemkoPair h.1 h.2).choose.1 else 0 := by rfl
/-- Unique Demko collocation abscissae (extrema of the Chebyshev spline) on `Ξ` (or `0`). -/
noncomputable def demkoNode (Ξ : KnotVector) : Fin Ξ.numBasis → ℝ := by
  classical
  exact if h : Ξ.IsOpen ∧ 1 ≤ Ξ.degree then (existsUnique_isChebyshevDemkoPair h.1 h.2).choose.2
    else 0
/-- Definitional formula for `PaperLib.BSpline.demkoNode`. -/
theorem demkoNode_def (Ξ : KnotVector) : demkoNode Ξ = by
    classical
    exact if h : Ξ.IsOpen ∧ 1 ≤ Ξ.degree then
      (existsUnique_isChebyshevDemkoPair h.1 h.2).choose.2 else 0 := by rfl
/-- Specification of `(chebyshevSplineCoeff Ξ, demkoNode Ξ)` as the Chebyshev–Demko pair. -/
theorem chebyshevSplineCoeff_demkoNode_spec {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree) :
    IsChebyshevDemkoPair Ξ (chebyshevSplineCoeff Ξ) (demkoNode Ξ) := by
  classical
  have h : Ξ.IsOpen ∧ 1 ≤ Ξ.degree := ⟨hΞ, hp⟩
  rw [chebyshevSplineCoeff_def, demkoNode_def, dite_eq_left h, dite_eq_left h]
  exact (existsUnique_isChebyshevDemkoPair hΞ hp).choose_spec.1
/-- Strict monotonicity of the Demko collocation abscissae `PaperLib.BSpline.demkoNode Ξ`. -/
theorem strictMono_demkoNode {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree) :
    StrictMono (demkoNode Ξ) := (chebyshevSplineCoeff_demkoNode_spec hΞ hp).1
/-- Every Demko collocation abscissa lies in `Ξ.paramInterval`. -/
theorem demkoNode_mem_paramInterval {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    (i : Fin Ξ.numBasis) : demkoNode Ξ i ∈ Ξ.paramInterval :=
  (chebyshevSplineCoeff_demkoNode_spec hΞ hp).2.1 i
/-- Equioscillation property `splineEval Ξ (chebyshevSplineCoeff Ξ) (demkoNode Ξ i) = (-1)^i`. -/
theorem splineEval_chebyshevSplineCoeff_demkoNode {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) (i : Fin Ξ.numBasis) :
    splineEval Ξ (chebyshevSplineCoeff Ξ) (demkoNode Ξ i) = (-1 : ℝ) ^ i.val :=
  (chebyshevSplineCoeff_demkoNode_spec hΞ hp).2.2.1 i
/-- Unit supremum norm `splineSupNorm Ξ (chebyshevSplineCoeff Ξ) = 1` of the Chebyshev spline. -/
theorem splineSupNorm_chebyshevSplineCoeff_eq_one {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) : splineSupNorm Ξ (chebyshevSplineCoeff Ξ) = 1 :=
  (chebyshevSplineCoeff_demkoNode_spec hΞ hp).2.2.2
/-- Diagonal positivity `0 < KnotVector.basisFun Ξ i (demkoNode Ξ i)` at Demko nodes. -/
theorem basisFun_demkoNode_pos {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    (i : Fin Ξ.numBasis) : 0 < KnotVector.basisFun Ξ i (demkoNode Ξ i) :=
  (diag_pos_and_eq_alternatingCoeff_of_eval hΞ hp (strictMono_demkoNode hΞ hp)
    (demkoNode_mem_paramInterval hΞ hp) (splineEval_chebyshevSplineCoeff_demkoNode hΞ hp)).1 i
/-- Unisolvence `IsUnit (collocationMatrix Ξ (demkoNode Ξ)).det` of Demko collocation nodes. -/
theorem isUnit_det_collocationMatrix_demkoNode {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) : IsUnit (collocationMatrix Ξ (demkoNode Ξ)).det :=
  (det_collocationMatrix_pos hΞ hp (demkoNode_mem_paramInterval hΞ hp)
    (strictMono_demkoNode hΞ hp) (basisFun_demkoNode_pos hΞ hp)).ne'.isUnit
/-- `chebyshevSplineCoeff Ξ` coincides with `alternatingCoeff Ξ (demkoNode Ξ)`. -/
theorem chebyshevSplineCoeff_eq_alternatingCoeff {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) : chebyshevSplineCoeff Ξ = alternatingCoeff Ξ (demkoNode Ξ) :=
  (diag_pos_and_eq_alternatingCoeff_of_eval hΞ hp (strictMono_demkoNode hΞ hp)
    (demkoNode_mem_paramInterval hΞ hp) (splineEval_chebyshevSplineCoeff_demkoNode hΞ hp)).2
/-- Uniqueness characterization of `chebyshevSplineCoeff Ξ` and `demkoNode Ξ`. -/
theorem eq_demkoNode_of_isChebyshevDemkoPair {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {c τ : Fin Ξ.numBasis → ℝ} (h : IsChebyshevDemkoPair Ξ c τ) :
    c = chebyshevSplineCoeff Ξ ∧ τ = demkoNode Ξ := by
  have heq := @ExistsUnique.unique _ (fun p ↦ IsChebyshevDemkoPair Ξ p.1 p.2)
    (existsUnique_isChebyshevDemkoPair hΞ hp) (c, τ) (chebyshevSplineCoeff Ξ, demkoNode Ξ)
    h (chebyshevSplineCoeff_demkoNode_spec hΞ hp)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
end ChebyshevDemko

/-! ### 4. Demko Stability and Mørken–Smith Optimality in 1D and `d`D -/

section StabilityAndOptimality
open scoped Matrix.Norms.Operator
/-- Exact `ℓ_∞` norm identity `‖(collocationMatrix Ξ (demkoNode Ξ))⁻¹‖` =
`‖chebyshevSplineCoeff Ξ‖`. -/
theorem norm_inv_collocationMatrix_demkoNode_eq {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) : ‖(collocationMatrix Ξ (demkoNode Ξ))⁻¹‖ = ‖chebyshevSplineCoeff Ξ‖ := by
  rw [chebyshevSplineCoeff_eq_alternatingCoeff hΞ hp]
  exact norm_inv_collocationMatrix_eq_norm_alternatingCoeff hΞ hp
    (demkoNode_mem_paramInterval hΞ hp) (strictMono_demkoNode hΞ hp)
    (basisFun_demkoNode_pos hΞ hp)
/-- **Demko's Collocation Stability Bound** by `basisCondNumber Ξ`. -/
theorem norm_inv_collocationMatrix_demkoNode_le_basisCondNumber {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) : ‖(collocationMatrix Ξ (demkoNode Ξ))⁻¹‖ ≤ basisCondNumber Ξ := by
  rw [norm_inv_collocationMatrix_demkoNode_eq hΞ hp]
  have h := norm_le_basisCondNumber_mul_splineSupNorm hΞ (chebyshevSplineCoeff Ξ)
  rwa [splineSupNorm_chebyshevSplineCoeff_eq_one hΞ hp, mul_one] at h
/-- **Mesh-Independent Demko Stability Bound** by `dualL1Const Ξ.degree (Ξ.degree + 1)`. -/
theorem norm_inv_collocationMatrix_demkoNode_le_dualL1Const {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) :
    ‖(collocationMatrix Ξ (demkoNode Ξ))⁻¹‖ ≤ dualL1Const Ξ.degree ((Ξ.degree + 1 : ℕ) : ℝ) :=
  (norm_inv_collocationMatrix_demkoNode_le_basisCondNumber hΞ hp).trans
    (basisCondNumber_le_dualL1Const hΞ)
/-- **1D Mørken–Smith Global Optimality**: the Demko abscissae minimize
`‖(collocationMatrix Ξ x)⁻¹‖` among all unisolvent node tuples `x` in `Ξ.paramInterval`. -/
theorem norm_inv_collocationMatrix_demkoNode_le {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) {x : Fin Ξ.numBasis → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval)
    (hdet : IsUnit (collocationMatrix Ξ x).det) :
    ‖(collocationMatrix Ξ (demkoNode Ξ))⁻¹‖ ≤ ‖(collocationMatrix Ξ x)⁻¹‖ := by
  let w : Fin Ξ.numBasis → ℝ := fun i ↦ splineEval Ξ (chebyshevSplineCoeff Ξ) (x i)
  have hw_norm : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    rw [Real.norm_eq_abs]
    exact (splineSupNorm_chebyshevSplineCoeff_eq_one hΞ hp) ▸
      abs_splineEval_le_splineSupNorm hΞ (chebyshevSplineCoeff Ξ) (hx_mem i)
  have hc_rep : (collocationMatrix Ξ x)⁻¹ *ᵥ w = chebyshevSplineCoeff Ξ := by
    have hmv : collocationMatrix Ξ x *ᵥ chebyshevSplineCoeff Ξ = w := by
      ext i; exact collocationMatrix_mulVec_apply Ξ x _ i
    rw [← hmv, inv_mulVec_mulVec hdet]
  rw [norm_inv_collocationMatrix_demkoNode_eq hΞ hp, ← hc_rep]
  exact (Matrix.linfty_opNorm_mulVec _ _).trans
    ((mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)).trans_eq (mul_one _))
/-- Cartesian tensor-product Demko collocation grid `(idx, r) ↦ demkoNode (Ξ r) (idx r)`. -/
@[expose] noncomputable def tensorDemkoGrid {d : ℕ} (Ξ : Fin d → KnotVector) :
    TensorIdx Ξ → Fin d → ℝ :=
  tensorGrid fun r ↦ demkoNode (Ξ r)
/-- Definitional formula for `PaperLib.BSpline.tensorDemkoGrid`. -/
theorem tensorDemkoGrid_def {d : ℕ} (Ξ : Fin d → KnotVector) :
    tensorDemkoGrid Ξ = tensorGrid fun r ↦ demkoNode (Ξ r) := by rfl
/-- Evaluation formula for `PaperLib.BSpline.tensorDemkoGrid`. -/
@[grind =] theorem tensorDemkoGrid_apply {d : ℕ} (Ξ : Fin d → KnotVector)
    (idx : TensorIdx Ξ) (r : Fin d) : tensorDemkoGrid Ξ idx r = demkoNode (Ξ r) (idx r) := by rfl
/-- Unisolvence of the `d`-dimensional tensor-product Demko collocation matrix. -/
theorem isUnit_det_tensorCollocationMatrix_demkoNode {d : ℕ} {Ξ : Fin d → KnotVector}
    (hΞ : ∀ r, (Ξ r).IsOpen) (hp : ∀ r, 1 ≤ (Ξ r).degree) :
    IsUnit (tensorCollocationMatrix Ξ (fun r ↦ demkoNode (Ξ r))).det := by
  rw [isUnit_det_tensorCollocationMatrix_iff hΞ hp
    (fun r ↦ demkoNode_mem_paramInterval (hΞ r) (hp r))
    (fun r ↦ strictMono_demkoNode (hΞ r) (hp r))]
  intro idx; rw [tensorBasisFun_apply]
  exact Finset.prod_pos fun r _ ↦ basisFun_demkoNode_pos (hΞ r) (hp r) (idx r)
/-- Exact multiplicativity of `‖(tensorCollocationMatrix Ξ x)⁻¹‖` across coordinate directions. -/
theorem norm_inv_tensorCollocationMatrix_eq_prod {d : ℕ} {Ξ : Fin d → KnotVector}
    (hΞ : ∀ r, (Ξ r).IsOpen) {x : ∀ r : Fin d, Fin (Ξ r).numBasis → ℝ}
    (hinv : ∀ r : Fin d, IsUnit (collocationMatrix (Ξ r) (x r)).det) :
    ‖(tensorCollocationMatrix Ξ x)⁻¹‖ = ∏ r : Fin d, ‖(collocationMatrix (Ξ r) (x r))⁻¹‖ := by
  have : Nonempty (TensorIdx Ξ) := ⟨fun r ↦ ⟨0, KnotVector.IsOpen.numBasis_pos (hΞ r)⟩⟩
  have hrow_eq : ∀ idx : TensorIdx Ξ, (∑ jdx, |(tensorCollocationMatrix Ξ x)⁻¹ idx jdx|) =
      ∏ r : Fin d, ∑ j : Fin (Ξ r).numBasis, |(collocationMatrix (Ξ r) (x r))⁻¹ (idx r) j| :=
    fun idx ↦ by
      simp_rw [inv_tensorCollocationMatrix_apply hinv idx, Finset.abs_prod]
      exact (Fintype.prod_sum fun r j ↦ |(collocationMatrix (Ξ r) (x r))⁻¹ (idx r) j|).symm
  have h1d_le : ∀ (r : Fin d) (i : Fin (Ξ r).numBasis),
      ∑ j, |(collocationMatrix (Ξ r) (x r))⁻¹ i j| ≤ ‖(collocationMatrix (Ξ r) (x r))⁻¹‖ :=
    fun r i ↦ by
      have : Nonempty (Fin (Ξ r).numBasis) := ⟨⟨0, KnotVector.IsOpen.numBasis_pos (hΞ r)⟩⟩
      rw [linfty_opNorm_eq_sup'_sum]
      exact Finset.le_sup'
        (fun k ↦ ∑ j, |(collocationMatrix (Ξ r) (x r))⁻¹ k j|) (Finset.mem_univ i)
  have h1d_eq : ∀ r : Fin d, ∃ i : Fin (Ξ r).numBasis,
      ∑ j, |(collocationMatrix (Ξ r) (x r))⁻¹ i j| = ‖(collocationMatrix (Ξ r) (x r))⁻¹‖ :=
    fun r ↦ by
      have : Nonempty (Fin (Ξ r).numBasis) := ⟨⟨0, KnotVector.IsOpen.numBasis_pos (hΞ r)⟩⟩
      rw [linfty_opNorm_eq_sup'_sum]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun k ↦ ∑ j, |(collocationMatrix (Ξ r) (x r))⁻¹ k j|)
      exact ⟨i, hi.symm⟩
  choose istar histar using h1d_eq; rw [linfty_opNorm_eq_sup'_sum]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun idx _ ↦ ?_) ?_
  · rw [hrow_eq idx]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      fun r _ ↦ h1d_le r (idx r)
  · have hle := Finset.le_sup' (fun idx ↦ ∑ jdx, |(tensorCollocationMatrix Ξ x)⁻¹ idx jdx|)
      (Finset.mem_univ istar)
    rwa [hrow_eq istar, Finset.prod_congr rfl fun r _ ↦ histar r] at hle
/-- **Multivariate Demko Stability Bound** by `∏ r, basisCondNumber (Ξ r)`. -/
theorem norm_inv_tensorCollocationMatrix_demkoNode_le {d : ℕ} {Ξ : Fin d → KnotVector}
    (hΞ : ∀ r, (Ξ r).IsOpen) (hp : ∀ r, 1 ≤ (Ξ r).degree) :
    ‖(tensorCollocationMatrix Ξ (fun r ↦ demkoNode (Ξ r)))⁻¹‖ ≤
      ∏ r : Fin d, basisCondNumber (Ξ r) := by
  rw [norm_inv_tensorCollocationMatrix_eq_prod hΞ
    (fun r ↦ isUnit_det_collocationMatrix_demkoNode (hΞ r) (hp r))]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦
    norm_inv_collocationMatrix_demkoNode_le_basisCondNumber (hΞ r) (hp r)
/-- **`d`D Mørken–Smith Global Optimality over Arbitrary Nodes**: the Cartesian Demko grid
minimizes the `ℓ_∞` inverse collocation norm among all unisolvent point families in the box. -/
theorem norm_inv_tensorCollocationMatrix_demkoNode_le_of_arbitrary_nodes {d : ℕ}
    {Ξ : Fin d → KnotVector} (hΞ : ∀ r, (Ξ r).IsOpen) (hp : ∀ r, 1 ≤ (Ξ r).degree)
    {pts : TensorIdx Ξ → Fin d → ℝ}
    (hpts : ∀ idx, pts idx ∈ Set.pi Set.univ fun r ↦ (Ξ r).paramInterval)
    (hdet : IsUnit (Matrix.of fun idx jdx ↦ tensorBasisFun Ξ jdx (pts idx)).det) :
    ‖(tensorCollocationMatrix Ξ (fun r ↦ demkoNode (Ξ r)))⁻¹‖ ≤
      ‖(Matrix.of fun idx jdx ↦ tensorBasisFun Ξ jdx (pts idx))⁻¹‖ := by
  have : Nonempty (TensorIdx Ξ) := ⟨fun r ↦ ⟨0, KnotVector.IsOpen.numBasis_pos (hΞ r)⟩⟩
  let A : Matrix (TensorIdx Ξ) (TensorIdx Ξ) ℝ :=
    Matrix.of fun idx jdx ↦ tensorBasisFun Ξ jdx (pts idx)
  let Cvec : TensorIdx Ξ → ℝ := fun jdx ↦ ∏ r : Fin d, chebyshevSplineCoeff (Ξ r) (jdx r)
  have h1d_attain : ∀ r : Fin d, ∃ j, |chebyshevSplineCoeff (Ξ r) j| =
      ‖chebyshevSplineCoeff (Ξ r)‖ := fun r ↦ by
    have : Nonempty (Fin (Ξ r).numBasis) := ⟨⟨0, KnotVector.IsOpen.numBasis_pos (hΞ r)⟩⟩
    rw [pi_norm_eq_sup']
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k ↦ |chebyshevSplineCoeff (Ξ r) k|)
    exact ⟨j, hj.symm⟩
  choose jstar hjstar using h1d_attain
  have hprod_le_C : ∏ r : Fin d, ‖chebyshevSplineCoeff (Ξ r)‖ ≤ ‖Cvec‖ := by
    calc ∏ r : Fin d, ‖chebyshevSplineCoeff (Ξ r)‖ = ‖Cvec jstar‖ := by
          simp only [Cvec, Real.norm_eq_abs, Finset.abs_prod]
          exact Finset.prod_congr rfl fun r _ ↦ (hjstar r).symm
      _ ≤ ‖Cvec‖ := norm_le_pi_norm Cvec jstar
  have hAC_norm : ‖A *ᵥ Cvec‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun idx ↦ by
    have heq : (A *ᵥ Cvec) idx =
        ∏ r : Fin d, splineEval (Ξ r) (chebyshevSplineCoeff (Ξ r)) (pts idx r) := by
      simp only [A, Cvec, Matrix.mulVec, dotProduct, Matrix.of_apply, tensorBasisFun_apply,
        ← Finset.prod_mul_distrib, splineEval_apply]
      rw [← Fintype.prod_sum
        fun r j ↦ KnotVector.basisFun (Ξ r) j (pts idx r) * chebyshevSplineCoeff (Ξ r) j]
      exact Finset.prod_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [Real.norm_eq_abs, heq, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦
      (splineSupNorm_chebyshevSplineCoeff_eq_one (hΞ r) (hp r)) ▸
        abs_splineEval_le_splineSupNorm (hΞ r) _ (hpts idx r (Set.mem_univ r))
  rw [norm_inv_tensorCollocationMatrix_eq_prod hΞ
    (fun r ↦ isUnit_det_collocationMatrix_demkoNode (hΞ r) (hp r))]
  simp_rw [norm_inv_collocationMatrix_demkoNode_eq (hΞ _) (hp _)]; change _ ≤ ‖A⁻¹‖
  calc ∏ r : Fin d, ‖chebyshevSplineCoeff (Ξ r)‖ ≤ ‖Cvec‖ := hprod_le_C
    _ = ‖A⁻¹ *ᵥ (A *ᵥ Cvec)‖ := by rw [inv_mulVec_mulVec hdet]
    _ ≤ ‖A⁻¹‖ * ‖A *ᵥ Cvec‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ ‖A⁻¹‖ := (mul_le_mul_of_nonneg_left hAC_norm (norm_nonneg _)).trans_eq (mul_one _)
/-- **`d`D Mørken–Smith Optimality on Tensor Grids**. -/
theorem norm_inv_tensorCollocationMatrix_demkoNode_le_tensor {d : ℕ} {Ξ : Fin d → KnotVector}
    (hΞ : ∀ r, (Ξ r).IsOpen) (hp : ∀ r, 1 ≤ (Ξ r).degree)
    {x : ∀ r : Fin d, Fin (Ξ r).numBasis → ℝ} (hx_mem : ∀ r i, x r i ∈ (Ξ r).paramInterval)
    (hdet : IsUnit (tensorCollocationMatrix Ξ x).det) :
    ‖(tensorCollocationMatrix Ξ (fun r ↦ demkoNode (Ξ r)))⁻¹‖ ≤
      ‖(tensorCollocationMatrix Ξ x)⁻¹‖ := by
  rw [tensorCollocationMatrix_def Ξ x] at hdet ⊢
  exact norm_inv_tensorCollocationMatrix_demkoNode_le_of_arbitrary_nodes hΞ hp
    (fun idx r _ ↦ hx_mem r (idx r)) hdet
end StabilityAndOptimality

/-! ### 5. Moment-Fitting Quadrature Weights, Conjecture, and Concrete Witnesses -/

section QuadratureAndConjecture
open scoped Matrix.Norms.Operator
/-- Moment-fitting B-spline quadrature weights `((collocationMatrix Ξ x)ᵀ)⁻¹ *ᵥ (i ↦ ∫ B_i)`. -/
@[expose] noncomputable def quadratureWeight (Ξ : KnotVector) (x : Fin Ξ.numBasis → ℝ) :
    Fin Ξ.numBasis → ℝ :=
  ((collocationMatrix Ξ x)ᵀ)⁻¹ *ᵥ
    fun i ↦ ∫ y in Ξ.firstKnot..Ξ.lastKnot, KnotVector.basisFun Ξ i y
/-- Definitional formula for `PaperLib.BSpline.quadratureWeight`. -/
theorem quadratureWeight_def (Ξ : KnotVector) (x : Fin Ξ.numBasis → ℝ) : quadratureWeight Ξ x =
    ((collocationMatrix Ξ x)ᵀ)⁻¹ *ᵥ
      fun i ↦ ∫ y in Ξ.firstKnot..Ξ.lastKnot, KnotVector.basisFun Ξ i y := by rfl
/-- Evaluation formula for `PaperLib.BSpline.quadratureWeight`. -/
@[grind =] theorem quadratureWeight_apply (Ξ : KnotVector) (x : Fin Ξ.numBasis → ℝ)
    (i : Fin Ξ.numBasis) : quadratureWeight Ξ x i = (((collocationMatrix Ξ x)ᵀ)⁻¹ *ᵥ
      fun j ↦ ∫ y in Ξ.firstKnot..Ξ.lastKnot, KnotVector.basisFun Ξ j y) i := by rfl
private lemma sum_intervalIntegral_eq {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∑ i ∈ s, ∫ y in a..b, f i y) = ∫ y in a..b, ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      intervalIntegral.integral_add (hf j (Finset.mem_insert_self j s))
        (IntervalIntegrable.congr (fun y _ ↦ Finset.sum_apply y s f)
          (IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))]
private lemma sum_integral_basisFun_eq {Ξ : KnotVector} (hΞ : Ξ.IsOpen) :
    (∑ j, ∫ y in Ξ.firstKnot..Ξ.lastKnot, KnotVector.basisFun Ξ j y) =
      Ξ.lastKnot - Ξ.firstKnot := by
  rw [sum_intervalIntegral_eq Finset.univ
    fun j _ ↦ KnotVector.intervalIntegrable_basisFun hΞ j _ _]
  have hcongr :
      ∫ y in Ξ.firstKnot..Ξ.lastKnot, (∑ j : Fin Ξ.numBasis, KnotVector.basisFun Ξ j y) =
      ∫ _ in Ξ.firstKnot..Ξ.lastKnot, (1 : ℝ) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le (KnotVector.IsOpen.firstKnot_lt_lastKnot hΞ).le] at hy
      exact KnotVector.sum_basisFun_eq_one hΞ (by rwa [KnotVector.paramInterval_def])
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
/-- Exact constant-reproduction identity `∑ i, quadratureWeight Ξ x i` =
`Ξ.lastKnot - Ξ.firstKnot`. -/
theorem sum_quadratureWeight_eq {Ξ : KnotVector} (hΞ : Ξ.IsOpen) {x : Fin Ξ.numBasis → ℝ}
    (hx_mem : ∀ i, x i ∈ Ξ.paramInterval) (hdet : IsUnit (collocationMatrix Ξ x).det) :
    ∑ i : Fin Ξ.numBasis, quadratureWeight Ξ x i = Ξ.lastKnot - Ξ.firstKnot := by
  have hdetT : IsUnit (collocationMatrix Ξ x)ᵀ.det := by rwa [Matrix.det_transpose]
  have hmom : (collocationMatrix Ξ x)ᵀ *ᵥ quadratureWeight Ξ x =
      fun j ↦ ∫ y in Ξ.firstKnot..Ξ.lastKnot, KnotVector.basisFun Ξ j y := by
    rw [quadratureWeight_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT,
      Matrix.one_mulVec]
  calc ∑ i, quadratureWeight Ξ x i
      = ∑ i, quadratureWeight Ξ x i * ∑ j, KnotVector.basisFun Ξ j (x i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [KnotVector.sum_basisFun_eq_one hΞ (hx_mem i), mul_one]
    _ = ∑ j, ((collocationMatrix Ξ x)ᵀ *ᵥ quadratureWeight Ξ x) j := by
        simp_rw [Finset.mul_sum, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          collocationMatrix_apply, mul_comm (KnotVector.basisFun Ξ _ _)]; exact Finset.sum_comm
    _ = Ξ.lastKnot - Ξ.firstKnot := by simp_rw [congrFun hmom]; exact sum_integral_basisFun_eq hΞ
/-- Two-sided `ℓ_1` quadrature weight norm bounds via `‖(collocationMatrix Ξ x)⁻¹‖`. -/
theorem sum_abs_quadratureWeight_le_norm_inv_mul {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    {x : Fin Ξ.numBasis → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval)
    (hdet : IsUnit (collocationMatrix Ξ x).det) :
    Ξ.lastKnot - Ξ.firstKnot ≤ ∑ i : Fin Ξ.numBasis, |quadratureWeight Ξ x i| ∧
      ∑ i : Fin Ξ.numBasis, |quadratureWeight Ξ x i| ≤
        ‖(collocationMatrix Ξ x)⁻¹‖ * (Ξ.lastKnot - Ξ.firstKnot) := by
  refine ⟨(sum_quadratureWeight_eq hΞ hx_mem hdet).symm.trans_le
    (Finset.sum_le_sum fun _ _ ↦ le_abs_self _), ?_⟩
  have : Nonempty (Fin Ξ.numBasis) := ⟨⟨0, KnotVector.IsOpen.numBasis_pos hΞ⟩⟩
  have hrow_le : ∀ j, ∑ i, |(collocationMatrix Ξ x)⁻¹ j i| ≤ ‖(collocationMatrix Ξ x)⁻¹‖ :=
    fun j ↦ by
      rw [linfty_opNorm_eq_sup'_sum]
      exact Finset.le_sup' (fun k ↦ ∑ i, |(collocationMatrix Ξ x)⁻¹ k i|) (Finset.mem_univ j)
  calc ∑ i, |quadratureWeight Ξ x i|
      ≤ ∑ i, ∑ j, |(collocationMatrix Ξ x)⁻¹ j i| *
          (∫ y in Ξ.firstKnot..Ξ.lastKnot, KnotVector.basisFun Ξ j y) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [quadratureWeight_apply, ← Matrix.transpose_nonsing_inv, Matrix.mulVec, dotProduct]
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by
            rw [Matrix.transpose_apply, abs_mul,
              abs_of_pos (KnotVector.integral_basisFun_pos hΞ j)]
    _ = ∑ j, (∫ y in Ξ.firstKnot..Ξ.lastKnot, KnotVector.basisFun Ξ j y) *
          ∑ i, |(collocationMatrix Ξ x)⁻¹ j i| := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∑ j, (∫ y in Ξ.firstKnot..Ξ.lastKnot, KnotVector.basisFun Ξ j y) *
          ‖(collocationMatrix Ξ x)⁻¹‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hrow_le j) (KnotVector.integral_basisFun_pos hΞ j).le
    _ = ‖(collocationMatrix Ξ x)⁻¹‖ * (Ξ.lastKnot - Ξ.firstKnot) := by
        rw [← Finset.sum_mul, sum_integral_basisFun_eq hΞ, mul_comm]
/-- Multivariate tensor-product moment-fitting quadrature weights on `TensorIdx Ξ`. -/
@[expose] noncomputable def tensorQuadratureWeight {d : ℕ} (Ξ : Fin d → KnotVector)
    (x : ∀ r : Fin d, Fin (Ξ r).numBasis → ℝ) : TensorIdx Ξ → ℝ :=
  ((tensorCollocationMatrix Ξ x)ᵀ)⁻¹ *ᵥ fun jdx ↦
    ∏ r : Fin d, ∫ y in (Ξ r).firstKnot..(Ξ r).lastKnot, KnotVector.basisFun (Ξ r) (jdx r) y
/-- Definitional formula for `PaperLib.BSpline.tensorQuadratureWeight`. -/
theorem tensorQuadratureWeight_def {d : ℕ} (Ξ : Fin d → KnotVector)
    (x : ∀ r : Fin d, Fin (Ξ r).numBasis → ℝ) :
    tensorQuadratureWeight Ξ x = ((tensorCollocationMatrix Ξ x)ᵀ)⁻¹ *ᵥ fun jdx ↦
      ∏ r : Fin d, ∫ y in (Ξ r).firstKnot..(Ξ r).lastKnot,
        KnotVector.basisFun (Ξ r) (jdx r) y := by rfl
/-- Evaluation formula for `PaperLib.BSpline.tensorQuadratureWeight`. -/
@[grind =] theorem tensorQuadratureWeight_apply {d : ℕ} (Ξ : Fin d → KnotVector)
    (x : ∀ r : Fin d, Fin (Ξ r).numBasis → ℝ) (idx : TensorIdx Ξ) :
    tensorQuadratureWeight Ξ x idx = (((tensorCollocationMatrix Ξ x)ᵀ)⁻¹ *ᵥ fun jdx ↦
      ∏ r : Fin d, ∫ y in (Ξ r).firstKnot..(Ξ r).lastKnot,
        KnotVector.basisFun (Ξ r) (jdx r) y) idx := by rfl
/-- Kronecker product factorization of `tensorQuadratureWeight` into univariate factors. -/
theorem tensorQuadratureWeight_eq_prod {d : ℕ} {Ξ : Fin d → KnotVector}
    {x : ∀ r : Fin d, Fin (Ξ r).numBasis → ℝ}
    (hinv : ∀ r : Fin d, IsUnit (collocationMatrix (Ξ r) (x r)).det) (idx : TensorIdx Ξ) :
    tensorQuadratureWeight Ξ x idx = ∏ r : Fin d, quadratureWeight (Ξ r) (x r) (idx r) := by
  rw [tensorQuadratureWeight_apply, ← Matrix.transpose_nonsing_inv, Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, inv_tensorCollocationMatrix_apply hinv,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun r k ↦ (collocationMatrix (Ξ r) (x r))⁻¹ k (idx r) *
    ∫ y in (Ξ r).firstKnot..(Ξ r).lastKnot, KnotVector.basisFun (Ξ r) k y]
  exact Finset.prod_congr rfl fun r _ ↦ by
    rw [quadratureWeight_apply, ← Matrix.transpose_nonsing_inv, Matrix.mulVec, dotProduct]; rfl
/-- **Voet–Sande Equioscillating Spline Quadrature Weight Norm Conjecture**: for every open knot
vector `Ξ` of degree `1 ≤ Ξ.degree` and strictly increasing Schoenberg–Whitney nodes `x` in
`Ξ.paramInterval`, `∑ i, |quadratureWeight Ξ x i|` is bounded by
`splineSupNorm Ξ (alternatingCoeff Ξ x) * (Ξ.lastKnot - Ξ.firstKnot)`.

Literature: Y. Voet and E. Sande, *On the prospects of interpolatory spline bases for accurate
mass lumping strategies in isogeometric analysis* (2025); S. Demko, *J. Approx. Theory* 43 (1985),
151–156; K. Mørken, *On two topics in spline theory*, Univ. of Oslo (1984); P. W. Smith, *On knots
and nodes for spline interpolation*, in *Algorithms for Approximation*, Oxford Univ. Press (1988).
-/
@[expose] def EquioscillatingWeightNormConjecture : Prop :=
  ∀ (Ξ : KnotVector), Ξ.IsOpen → 1 ≤ Ξ.degree → ∀ (x : Fin Ξ.numBasis → ℝ),
    (∀ i, x i ∈ Ξ.paramInterval) → StrictMono x → (∀ i, 0 < KnotVector.basisFun Ξ i (x i)) →
    ∑ i, |quadratureWeight Ξ x i| ≤
      splineSupNorm Ξ (alternatingCoeff Ξ x) * (Ξ.lastKnot - Ξ.firstKnot)
/-- Definitional formula for `PaperLib.BSpline.EquioscillatingWeightNormConjecture`. -/
theorem equioscillatingWeightNormConjecture_def : EquioscillatingWeightNormConjecture =
    ∀ (Ξ : KnotVector), Ξ.IsOpen → 1 ≤ Ξ.degree → ∀ (x : Fin Ξ.numBasis → ℝ),
      (∀ i, x i ∈ Ξ.paramInterval) → StrictMono x → (∀ i, 0 < KnotVector.basisFun Ξ i (x i)) →
      ∑ i, |quadratureWeight Ξ x i| ≤
        splineSupNorm Ξ (alternatingCoeff Ξ x) * (Ξ.lastKnot - Ξ.firstKnot) := by rfl
/-- Equivalent characterization of `PaperLib.BSpline.EquioscillatingWeightNormConjecture`. -/
@[grind =] theorem equioscillatingWeightNormConjecture_iff :
    EquioscillatingWeightNormConjecture ↔
    ∀ (Ξ : KnotVector), Ξ.IsOpen → 1 ≤ Ξ.degree → ∀ (x : Fin Ξ.numBasis → ℝ),
      (∀ i, x i ∈ Ξ.paramInterval) → StrictMono x → (∀ i, 0 < KnotVector.basisFun Ξ i (x i)) →
      ∑ i, |quadratureWeight Ξ x i| ≤
        splineSupNorm Ξ (alternatingCoeff Ξ x) * (Ξ.lastKnot - Ξ.firstKnot) := by rfl
/-- Tensor-product corollary of `EquioscillatingWeightNormConjecture` on Schoenberg–Whitney grids.
-/
theorem sum_abs_tensorQuadratureWeight_le_of_conjecture (h : EquioscillatingWeightNormConjecture)
    {d : ℕ} {Ξ : Fin d → KnotVector} (hΞ : ∀ r, (Ξ r).IsOpen) (hp : ∀ r, 1 ≤ (Ξ r).degree)
    {x : ∀ r : Fin d, Fin (Ξ r).numBasis → ℝ} (hx_mem : ∀ r i, x r i ∈ (Ξ r).paramInterval)
    (hx_mono : ∀ r, StrictMono (x r)) (hdiag : ∀ r i, 0 < KnotVector.basisFun (Ξ r) i (x r i)) :
    ∑ idx : TensorIdx Ξ, |tensorQuadratureWeight Ξ x idx| ≤
      (∏ r : Fin d, splineSupNorm (Ξ r) (alternatingCoeff (Ξ r) (x r))) *
        ∏ r : Fin d, ((Ξ r).lastKnot - (Ξ r).firstKnot) := by
  have hinv : ∀ r, IsUnit (collocationMatrix (Ξ r) (x r)).det := fun r ↦
    (det_collocationMatrix_pos (hΞ r) (hp r) (hx_mem r) (hx_mono r) (hdiag r)).ne'.isUnit
  simp_rw [tensorQuadratureWeight_eq_prod hinv, Finset.abs_prod]
  rw [← Fintype.prod_sum fun r i ↦ |quadratureWeight (Ξ r) (x r) i|, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun r _ ↦
    equioscillatingWeightNormConjecture_iff.mp h (Ξ r) (hΞ r) (hp r) (x r)
      (hx_mem r) (hx_mono r) (hdiag r)
/-- Conditional nonnegativity of univariate Demko quadrature weights under the conjecture. -/
theorem quadratureWeight_demkoNode_nonneg_of_conjecture (h : EquioscillatingWeightNormConjecture)
    {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree) (i : Fin Ξ.numBasis) :
    0 ≤ quadratureWeight Ξ (demkoNode Ξ) i := by
  have hb := equioscillatingWeightNormConjecture_iff.mp h Ξ hΞ hp (demkoNode Ξ)
    (demkoNode_mem_paramInterval hΞ hp) (strictMono_demkoNode hΞ hp)
    (basisFun_demkoNode_pos hΞ hp)
  rw [← chebyshevSplineCoeff_eq_alternatingCoeff hΞ hp,
    splineSupNorm_chebyshevSplineCoeff_eq_one hΞ hp, one_mul,
    ← sum_quadratureWeight_eq hΞ (demkoNode_mem_paramInterval hΞ hp)
      (isUnit_det_collocationMatrix_demkoNode hΞ hp)] at hb
  have hdiff :
      (∑ j, (|quadratureWeight Ξ (demkoNode Ξ) j| - quadratureWeight Ξ (demkoNode Ξ) j)) ≤ 0 := by
    rw [Finset.sum_sub_distrib]; linarith
  have hi := (Finset.single_le_sum
    (fun j _ ↦ sub_nonneg.mpr (le_abs_self (quadratureWeight Ξ (demkoNode Ξ) j)))
    (Finset.mem_univ i)).trans hdiff
  linarith [abs_nonneg (quadratureWeight Ξ (demkoNode Ξ) i)]
/-- Conditional nonnegativity of `d`D tensor-product Demko quadrature weights. -/
theorem tensorQuadratureWeight_demkoNode_nonneg_of_conjecture
    (h : EquioscillatingWeightNormConjecture) {d : ℕ} {Ξ : Fin d → KnotVector}
    (hΞ : ∀ r, (Ξ r).IsOpen) (hp : ∀ r, 1 ≤ (Ξ r).degree) (idx : TensorIdx Ξ) :
    0 ≤ tensorQuadratureWeight Ξ (fun r ↦ demkoNode (Ξ r)) idx := by
  rw [tensorQuadratureWeight_eq_prod fun r ↦ isUnit_det_collocationMatrix_demkoNode (hΞ r) (hp r)]
  exact Finset.prod_nonneg fun r _ ↦
    quadratureWeight_demkoNode_nonneg_of_conjecture h (hΞ r) (hp r) (idx r)
private lemma linearUnitSpan_basisFun_eval (j : Fin KnotVector.linearUnitSpan.numBasis) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    KnotVector.basisFun KnotVector.linearUnitSpan j y = if j.val = 0 then 1 - y else y := by
  have ⟨hopen, hnb⟩ := isOpen_linearUnitSpan
  have hf : KnotVector.linearUnitSpan.firstKnot = 0 := rfl
  have hl : KnotVector.linearUnitSpan.lastKnot = 1 := rfl
  have hd : KnotVector.linearUnitSpan.degree = 1 := rfl
  have hexp : ∀ idx : ℕ, KnotVector.linearUnitSpan.expandedKnot idx = if idx < 2 then 0 else 1 :=
    fun idx ↦ by
      split_ifs with h1
      · exact (KnotVector.IsOpen.expandedKnot_eq_firstKnot_of_le hopen (by omega)).trans hf
      · exact (KnotVector.IsOpen.expandedKnot_eq_lastKnot_of_ge hopen (by omega)).trans hl
  have hj : j.val < 2 := hnb ▸ j.isLt
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · have h1 := KnotVector.basisFun_lastKnot hopen j
    rw [hl, show KnotVector.linearUnitSpan.numBasis - 1 = 1 by omega] at h1; rw [h1]
    rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h <;> simp [h]
  · have hlt' : y < KnotVector.linearUnitSpan.expandedKnot
        (KnotVector.linearUnitSpan.numBasis - 1 + 1) := by
      rw [show KnotVector.linearUnitSpan.numBasis - 1 + 1 = 2 by omega, hexp 2]; simpa using hlt
    rw [KnotVector.basisFun_apply, clampedBasis_eq_basis_of_lt _ _ _ _ hlt', hd]
    rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h <;>
      simp [h, basis_succ_apply, basis_zero_apply, hexp, hy.1, hlt]
/-- **Unconditional Single-Span Linear Verification**: `EquioscillatingWeightNormConjecture` holds
unconditionally on `KnotVector.linearUnitSpan` (`p = 1`, `n = 2` on `[0, 1]`) for all `x`. -/
theorem sum_abs_quadratureWeight_linearUnitSpan_le
    {x : Fin KnotVector.linearUnitSpan.numBasis → ℝ}
    (hx_mem : ∀ i, x i ∈ KnotVector.linearUnitSpan.paramInterval) (hx_mono : StrictMono x) :
    ∑ i, |quadratureWeight KnotVector.linearUnitSpan x i| ≤
      splineSupNorm KnotVector.linearUnitSpan (alternatingCoeff KnotVector.linearUnitSpan x) *
        (KnotVector.linearUnitSpan.lastKnot - KnotVector.linearUnitSpan.firstKnot) := by
  have ⟨hopen, hnb⟩ := isOpen_linearUnitSpan
  have hf : KnotVector.linearUnitSpan.firstKnot = 0 := rfl
  have hl : KnotVector.linearUnitSpan.lastKnot = 1 := rfl
  have hd : KnotVector.linearUnitSpan.degree = 1 := rfl
  let e : Fin 2 ≃ Fin KnotVector.linearUnitSpan.numBasis := finCongr hnb.symm
  let a : ℝ := x (e 0); let b : ℝ := x (e 1)
  have hx_icc : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have h := hx_mem i; rwa [KnotVector.paramInterval_def, hf, hl] at h
  have ha := hx_icc (e 0); have hb := hx_icc (e 1)
  have hab : a < b := hx_mono (by simp [e, Fin.lt_def])
  have hba_pos : 0 < b - a := sub_pos.mpr hab; have hba_ne : b - a ≠ 0 := hba_pos.ne'
  have he0 : (e 0).val = 0 := rfl; have he1 : (e 1).val = 1 := rfl
  have hdiag : ∀ i, 0 < KnotVector.basisFun KnotVector.linearUnitSpan i (x i) := fun i ↦ by
    rw [linearUnitSpan_basisFun_eval i (hx_icc i)]; have hi : i.val < 2 := hnb ▸ i.isLt
    rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
    · have ieq : i = e 0 := Fin.ext hi0; rw [ieq, he0, ite_eq_left rfl]; linarith [hab, hb.2]
    · have ieq : i = e 1 := Fin.ext hi1; rw [ieq, he1, ite_eq_right one_ne_zero]
      linarith [ha.1, hab]
  have hdet := (det_collocationMatrix_pos hopen (by omega) hx_mem hx_mono hdiag).ne'.isUnit
  have hdetT : IsUnit (collocationMatrix KnotVector.linearUnitSpan x)ᵀ.det := by
    rwa [Matrix.det_transpose]
  have hint : ∀ j, ∫ y in KnotVector.linearUnitSpan.firstKnot..KnotVector.linearUnitSpan.lastKnot,
      KnotVector.basisFun KnotVector.linearUnitSpan j y = 1 / 2 := fun j ↦ by
    have hj : j.val < 2 := hnb ▸ j.isLt
    have he_l := (KnotVector.IsOpen.expandedKnot_eq_firstKnot_of_le hopen (idx := j.val)
      (by omega)).trans hf
    have he_r := (KnotVector.IsOpen.expandedKnot_eq_lastKnot_of_ge hopen
      (idx := j.val + KnotVector.linearUnitSpan.degree + 1) (by omega)).trans hl
    rw [KnotVector.integral_basisFun_eq hopen j, he_l, he_r, hd]; norm_num
  let w : Fin KnotVector.linearUnitSpan.numBasis → ℝ :=
    (![(2 * b - 1) / (2 * (b - a)), (1 - 2 * a) / (2 * (b - a))] : Fin 2 → ℝ) ∘ e.symm
  have hw_eq : quadratureWeight KnotVector.linearUnitSpan x = w := by
    have hmom : (collocationMatrix KnotVector.linearUnitSpan x)ᵀ *ᵥ w = fun j ↦
        ∫ y in KnotVector.linearUnitSpan.firstKnot..KnotVector.linearUnitSpan.lastKnot,
          KnotVector.basisFun KnotVector.linearUnitSpan j y := by
      ext j; rw [hint j, Matrix.mulVec, dotProduct, ← e.sum_comp, Fin.sum_univ_two]
      dsimp only [w, Function.comp_apply]
      simp only [Fin.isValue, Matrix.transpose_apply, collocationMatrix_apply,
        Equiv.symm_apply_apply, show x (e 0) = a from rfl, show x (e 1) = b from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [linearUnitSpan_basisFun_eval j ha, linearUnitSpan_basisFun_eval j hb]
      have hj : j.val < 2 := hnb ▸ j.isLt
      rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h <;>
        (simp only [h, ↓reduceIte, one_ne_zero]; field_simp [hba_ne]; ring)
    rw [quadratureWeight_def, ← hmom, inv_mulVec_mulVec hdetT]
  let c : Fin KnotVector.linearUnitSpan.numBasis → ℝ :=
    (![(a + b) / (b - a), -(2 - a - b) / (b - a)] : Fin 2 → ℝ) ∘ e.symm
  have hc_eq : alternatingCoeff KnotVector.linearUnitSpan x = c := by
    have hmv : collocationMatrix KnotVector.linearUnitSpan x *ᵥ c = fun i ↦ (-1 : ℝ) ^ i.val := by
      ext i; rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Fin.sum_univ_two]
      dsimp only [c, Function.comp_apply]
      simp only [Fin.isValue, collocationMatrix_apply, Equiv.symm_apply_apply,
        linearUnitSpan_basisFun_eval _ (hx_icc i), he0, he1, ↓reduceIte, one_ne_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hi : i.val < 2 := hnb ▸ i.isLt
      rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
      · rw [show i = e 0 from Fin.ext hi0, show x (e 0) = a from rfl, he0]
        field_simp [hba_ne]; ring
      · rw [show i = e 1 from Fin.ext hi1, show x (e 1) = b from rfl, he1]
        field_simp [hba_ne]; ring
    rw [alternatingCoeff_def, ← hmv, inv_mulVec_mulVec hdet]
  have hsup0 : (a + b) / (b - a) ≤ splineSupNorm KnotVector.linearUnitSpan c := by
    have h := abs_splineEval_le_splineSupNorm hopen c (y := 0)
      (by rw [KnotVector.paramInterval_def, hf, hl]; exact ⟨le_rfl, zero_le_one⟩)
    rw [splineEval_apply, ← e.sum_comp, Fin.sum_univ_two,
      linearUnitSpan_basisFun_eval _ ⟨le_rfl, zero_le_one⟩,
      linearUnitSpan_basisFun_eval _ ⟨le_rfl, zero_le_one⟩] at h
    exact (le_abs_self _).trans (by simpa [c, he0, he1] using h)
  have hsup1 : (2 - a - b) / (b - a) ≤ splineSupNorm KnotVector.linearUnitSpan c := by
    have h := abs_splineEval_le_splineSupNorm hopen c (y := 1)
      (by rw [KnotVector.paramInterval_def, hf, hl]; exact ⟨zero_le_one, le_rfl⟩)
    rw [splineEval_apply, ← e.sum_comp, Fin.sum_univ_two,
      linearUnitSpan_basisFun_eval _ ⟨zero_le_one, le_rfl⟩,
      linearUnitSpan_basisFun_eval _ ⟨zero_le_one, le_rfl⟩] at h
    have habs : |-(2 - a - b) / (b - a)| = (2 - a - b) / (b - a) := by
      rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg (by linarith [ha.2, hb.2]) hba_pos.le)]
    exact habs ▸ by simpa [c, he0, he1] using h
  rw [hw_eq, hc_eq, ← e.sum_comp, Fin.sum_univ_two, hl, hf, sub_zero, mul_one]
  dsimp only [w, Function.comp_apply]
  simp only [Fin.isValue, Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_div, abs_of_pos (mul_pos zero_lt_two hba_pos), ← add_div]
  refine (div_le_iff₀ (mul_pos zero_lt_two hba_pos)).mpr ?_
  have h1 := (div_le_iff₀ hba_pos).mp hsup0; have h2 := (div_le_iff₀ hba_pos).mp hsup1
  rcases abs_cases (2 * b - 1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (1 - 2 * a) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [ha.1, hb.2]
/-- Concrete open cubic (`degree = 3`) single-span knot vector on `[0, 1]` (`numBasis = 4`). -/
@[expose] noncomputable def KnotVector.cubicUnitSpan : KnotVector := ⟨1, ![0, 1], ![4, 4], 3⟩
/-- Definitional formula for `PaperLib.BSpline.KnotVector.cubicUnitSpan`. -/
theorem KnotVector.cubicUnitSpan_def : KnotVector.cubicUnitSpan = ⟨1, ![0, 1], ![4, 4], 3⟩ := rfl
/-- `KnotVector.cubicUnitSpan` is an open knot vector with `numBasis = 4`. -/
theorem isOpen_cubicUnitSpan :
    KnotVector.cubicUnitSpan.IsOpen ∧ KnotVector.cubicUnitSpan.numBasis = 4 := by
  have hopen : KnotVector.cubicUnitSpan.IsOpen := by
    refine ⟨⟨Nat.one_pos, fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide⟩, by decide, by decide, fun i hi0 hi1 ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        [exact absurd hij (lt_irrefl _);
         (change (![0, 1] : Fin 2 → ℝ) 0 < (![0, 1] : Fin 2 → ℝ) 1; norm_num);
         exact absurd hij (by decide); exact absurd hij (lt_irrefl _)]
    · exfalso; change 0 < i.val at hi0; change i.val < 1 at hi1; omega
  have htot : KnotVector.cubicUnitSpan.totalKnots = 8 := by
    rw [KnotVector.totalKnots_def]; change (∑ i : Fin 2, ![4, 4] i) = 8; norm_num
  exact ⟨hopen, by rw [KnotVector.numBasis_def, htot]; rfl⟩
private lemma cubicUnitSpan_basisFun_eval (j : Fin KnotVector.cubicUnitSpan.numBasis) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : KnotVector.basisFun KnotVector.cubicUnitSpan j y =
      if j.val = 0 then (1 - y) ^ 3 else if j.val = 1 then 3 * y * (1 - y) ^ 2
      else if j.val = 2 then 3 * y ^ 2 * (1 - y) else y ^ 3 := by
  let Ξ := KnotVector.cubicUnitSpan
  have hopen : Ξ.IsOpen := isOpen_cubicUnitSpan.1
  have hnb : Ξ.numBasis = 4 := isOpen_cubicUnitSpan.2
  have hexp : ∀ idx : ℕ, Ξ.expandedKnot idx = if idx < 4 then 0 else 1 := fun idx ↦ by
    split_ifs with h1
    · exact KnotVector.IsOpen.expandedKnot_eq_firstKnot_of_le hopen (by change idx ≤ 3; omega)
    · exact KnotVector.IsOpen.expandedKnot_eq_lastKnot_of_ge hopen (by omega)
  have hj : j.val < 4 := hnb ▸ j.isLt
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · have h1 := KnotVector.basisFun_lastKnot hopen j
    rw [show Ξ.lastKnot = 1 from rfl, show Ξ.numBasis - 1 = 3 by omega] at h1; rw [h1]
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with h | h | h | h <;>
      simp [h]
  · have hlt' : y < Ξ.expandedKnot (Ξ.numBasis - 1 + 1) := by
      rw [show Ξ.numBasis - 1 + 1 = 4 by omega, hexp 4]; simpa using hlt
    rw [KnotVector.basisFun_apply, clampedBasis_eq_basis_of_lt _ _ _ _ hlt']
    change basis Ξ.expandedKnot 3 j.val y = _
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with h | h | h | h <;>
      (simp [h, basis_succ_apply, basis_zero_apply, hexp, hy.1, hlt]; ring)
/-- **Exact Cubic Single-Span Demko Nodes**: `![0, 1/4, 3/4, 1]` on `KnotVector.cubicUnitSpan`. -/
theorem demkoNode_cubicUnitSpan (i : Fin 4) :
    demkoNode KnotVector.cubicUnitSpan (finCongr isOpen_cubicUnitSpan.2.symm i) =
      (![0, 1 / 4, 3 / 4, 1] : Fin 4 → ℝ) i := by
  have hopen := isOpen_cubicUnitSpan.1; have hp : 1 ≤ KnotVector.cubicUnitSpan.degree := by decide
  let e : Fin 4 ≃ Fin KnotVector.cubicUnitSpan.numBasis := finCongr isOpen_cubicUnitSpan.2.symm
  let c : Fin KnotVector.cubicUnitSpan.numBasis → ℝ := (![1, -5, 5, -1] : Fin 4 → ℝ) ∘ e.symm
  let τ : Fin KnotVector.cubicUnitSpan.numBasis → ℝ :=
    (![0, 1 / 4, 3 / 4, 1] : Fin 4 → ℝ) ∘ e.symm
  have hev : ∀ {y : ℝ}, y ∈ Set.Icc (0 : ℝ) 1 → splineEval KnotVector.cubicUnitSpan c y =
      4 * (1 - 2 * y) ^ 3 - 3 * (1 - 2 * y) := fun {y} hy ↦ by
    rw [splineEval_apply, ← e.sum_comp, Fin.sum_univ_four]; dsimp only [c, Function.comp_apply]
    simp only [Fin.isValue, Equiv.symm_apply_apply, cubicUnitSpan_basisFun_eval _ hy,
      show (e 0).val = 0 from rfl, show (e 1).val = 1 from rfl, show (e 2).val = 2 from rfl,
      show (e 3).val = 3 from rfl, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hpair : IsChebyshevDemkoPair KnotVector.cubicUnitSpan c τ := by
    refine ⟨fun a b hab ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, le_antisymm ?_ ?_⟩
    · have hab' : e.symm a < e.symm b := hab
      dsimp only [τ, Function.comp_apply]; revert hab'; generalize e.symm a = u, e.symm b = v
      fin_cases u <;> fin_cases v <;> intro huv <;>
        (try exact absurd huv (lt_irrefl _)) <;> (try exact absurd huv (by decide)) <;> norm_num
    · rw [KnotVector.paramInterval_def]; change (0 : ℝ) ≤ τ j ∧ τ j ≤ 1
      dsimp only [τ, Function.comp_apply]; generalize e.symm j = u; fin_cases u <;> norm_num
    · rw [hev (by dsimp [τ]; generalize e.symm j = u; fin_cases u <;> norm_num),
        show j.val = (e.symm j).val from rfl]
      dsimp only [τ, Function.comp_apply]; generalize e.symm j = u; fin_cases u <;> norm_num
    · refine splineSupNorm_le_of_forall_le hopen c fun y hy ↦ ?_
      rw [KnotVector.paramInterval_def] at hy; change y ∈ Set.Icc (0 : ℝ) 1 at hy; rw [hev hy]
      let u : ℝ := 4 * (1 - 2 * y) ^ 3 - 3 * (1 - 2 * y)
      change |u| ≤ 1
      have hid : 1 - u ^ 2 = 4 * y * (1 - y) * (4 * (1 - 2 * y) ^ 2 - 1) ^ 2 := by dsimp [u]; ring
      have hnn : 0 ≤ 4 * y * (1 - y) * (4 * (1 - 2 * y) ^ 2 - 1) ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith [hy.1]) (by linarith [hy.2])) (sq_nonneg _)
      by_contra hgt; push Not at hgt
      have hsq : (1 : ℝ) * 1 < |u| * |u| :=
        mul_lt_mul hgt hgt.le zero_lt_one (zero_le_one.trans hgt.le)
      rw [mul_one, ← sq, sq_abs] at hsq; linarith [hid]
    · have h0 := abs_splineEval_le_splineSupNorm hopen c (y := 0)
        (by rw [KnotVector.paramInterval_def]; exact ⟨le_rfl, zero_le_one⟩)
      rwa [hev ⟨le_rfl, zero_le_one⟩,
        show |(4 : ℝ) * (1 - 2 * 0) ^ 3 - 3 * (1 - 2 * 0)| = 1 by norm_num] at h0
  simpa [τ, e] using (congrFun (eq_demkoNode_of_isChebyshevDemkoPair hopen hp hpair).2 (e i)).symm
/-- **Exact Cubic Single-Span Demko Quadrature Weights**: `![1/18, 4/9, 4/9, 1/18]`. -/
theorem quadratureWeight_demkoNode_cubicUnitSpan (i : Fin 4) :
    quadratureWeight KnotVector.cubicUnitSpan (demkoNode KnotVector.cubicUnitSpan)
        (finCongr isOpen_cubicUnitSpan.2.symm i) =
      (![1 / 18, 4 / 9, 4 / 9, 1 / 18] : Fin 4 → ℝ) i := by
  let Ξ := KnotVector.cubicUnitSpan
  have hopen : Ξ.IsOpen := isOpen_cubicUnitSpan.1
  have hnb : Ξ.numBasis = 4 := isOpen_cubicUnitSpan.2
  have hd : Ξ.degree = 3 := rfl; have hp : 1 ≤ Ξ.degree := by decide
  let e : Fin 4 ≃ Fin Ξ.numBasis := finCongr hnb.symm
  let w : Fin Ξ.numBasis → ℝ := (![1 / 18, 4 / 9, 4 / 9, 1 / 18] : Fin 4 → ℝ) ∘ e.symm
  have hdetT : IsUnit (collocationMatrix Ξ (demkoNode Ξ))ᵀ.det := by
    rw [Matrix.det_transpose]; exact isUnit_det_collocationMatrix_demkoNode hopen hp
  have hint : ∀ j, ∫ y in Ξ.firstKnot..Ξ.lastKnot, KnotVector.basisFun Ξ j y = 1 / 4 := fun j ↦ by
    have hj : j.val < 4 := hnb ▸ j.isLt
    have he_l := KnotVector.IsOpen.expandedKnot_eq_firstKnot_of_le hopen (idx := j.val)
      (by rw [hd]; omega)
    have he_r := KnotVector.IsOpen.expandedKnot_eq_lastKnot_of_ge hopen
      (idx := j.val + Ξ.degree + 1) (by rw [hd]; omega)
    rw [KnotVector.integral_basisFun_eq hopen j, he_l, he_r]
    change (1 - 0) / ((3 : ℝ) + 1) = 1 / 4; norm_num
  have hmom : (collocationMatrix Ξ (demkoNode Ξ))ᵀ *ᵥ w =
      fun j ↦ ∫ y in Ξ.firstKnot..Ξ.lastKnot, KnotVector.basisFun Ξ j y := by
    ext j; rw [hint j, Matrix.mulVec, dotProduct, ← e.sum_comp, Fin.sum_univ_four]
    dsimp only [w, Function.comp_apply]
    simp only [Fin.isValue, Matrix.transpose_apply, collocationMatrix_apply,
      Equiv.symm_apply_apply]
    have hd_eq : ∀ k : Fin 4, demkoNode Ξ (e k) = (![0, 1 / 4, 3 / 4, 1] : Fin 4 → ℝ) k :=
      demkoNode_cubicUnitSpan
    rw [hd_eq 0, hd_eq 1, hd_eq 2, hd_eq 3]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [cubicUnitSpan_basisFun_eval j ⟨le_rfl, zero_le_one⟩,
      cubicUnitSpan_basisFun_eval j (by norm_num), cubicUnitSpan_basisFun_eval j (by norm_num),
      cubicUnitSpan_basisFun_eval j ⟨zero_le_one, le_rfl⟩]
    have hj : j.val < 4 := hnb ▸ j.isLt
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with h | h | h | h <;>
      simp only [h, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] <;> norm_num
  have hw_eq : quadratureWeight Ξ (demkoNode Ξ) = w := by
    rw [quadratureWeight_def, ← hmom, inv_mulVec_mulVec hdetT]
  simpa [w, e] using congrFun hw_eq (e i)
end QuadratureAndConjecture

end PaperLib.BSpline
