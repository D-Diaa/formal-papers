module

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Stability
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# $L^2$-Normalized Clamped Uniform B-Spline Bases and Gram Matrices

Develops the $L^2$-normalized (scaled) clamped uniform B-spline basis on a compact interval
`[a, b]` with `K` uniform subintervals and degree `p`:
$$\tilde N_{i, p, K}(x) = \sqrt{\frac{K}{b - a}}\, N_{i, p}(x), \qquad
  i \in \{0, \dots, K + p - 1\},$$
where $N_{i, p}$ is the right-clamped uniform B-spline basis of degree $p$ with $n = K + p - 1$.
Establishes pointwise bounds, scaled partition of unity, sum-of-squares bounds, span invariance,
measurability, uniform mesh-independent Rayleigh quotient and eigenvalue bounds in
$[\mathrm{rieszLowerConst}(p) / (p + 1),\, 1]$ for the Lebesgue Gram matrix, bounded-density
eigenvalue bounds for measure-weighted Gram matrices, and concrete non-vacuity and sharpness
witnesses. All results are proved under standard Lean axioms.

## Main declarations

* `BSpline.scaledClampedBasis`, `BSpline.scaledClampedBasisVec`,
  `BSpline.scaledClampedBasisDeriv`, `BSpline.scaledClampedBasisGrad`,
  `BSpline.splineSubspace`, `BSpline.scaledDesignMatrix`, `BSpline.scaledGramMatrix`,
  `BSpline.scaledWeightedGramMatrix`.
* `BSpline.scaledClampedBasis_nonneg`, `BSpline.scaledClampedBasis_le_sqrt`,
  `BSpline.sum_scaledClampedBasis_eq_sqrt`, `BSpline.sum_sq_scaledClampedBasis_le`,
  `BSpline.splineSubspace_eq_span_scaled`, `BSpline.measurable_scaledClampedBasis`.
* `BSpline.scaledGramMatrix_isHermitian`, `BSpline.scaledGramMatrix_eq_smul_gramMatrix`,
  `BSpline.dotProduct_scaledGramMatrix_mulVec_self`, `BSpline.scaledGramMatrix_posSemidef`,
  `BSpline.quad_scaledGramMatrix_bounds`, `BSpline.scaledGramMatrix_posDef`,
  `BSpline.eigenvalues_scaledGramMatrix_bounds`.
* `BSpline.scaledWeightedGramMatrix_isHermitian`, `BSpline.scaledWeightedGramMatrix_posSemidef`,
  `BSpline.eigenvalues_scaledWeightedGramMatrix_bounds`.
* `BSpline.exists_scaled_cubic_witness`, `BSpline.exists_scaled_piecewise_const_gram_eq_one`.
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace BSpline

/-! ### 1. Scaled Clamped Uniform B-Spline Basis, Derivatives, Subspace, and Matrices -/

/-- $L^2$-normalized (scaled) clamped uniform B-spline basis function of degree `p` on `[a, b]`
with `K` uniform subintervals, indexed by `i : Fin (K + p)`. -/
noncomputable def scaledClampedBasis (K p : ℕ) (a b : ℝ) (i : Fin (K + p)) (x : ℝ) : ℝ :=
  Real.sqrt ((K : ℝ) / (b - a)) *
    clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) i.val x

/-- Definitional formula for `BSpline.scaledClampedBasis`. -/
theorem scaledClampedBasis_def (K p : ℕ) (a b : ℝ) :
    scaledClampedBasis K p a b = fun i x ↦
      Real.sqrt ((K : ℝ) / (b - a)) *
        clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) i.val x := by rfl

@[simp]
theorem scaledClampedBasis_apply (K p : ℕ) (a b : ℝ) (i : Fin (K + p)) (x : ℝ) :
    scaledClampedBasis K p a b i x =
      Real.sqrt ((K : ℝ) / (b - a)) *
        clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) i.val x := by rfl

/-- Evaluation vector of all `K + p` scaled clamped uniform B-spline basis functions at `x`. -/
noncomputable def scaledClampedBasisVec (K p : ℕ) (a b : ℝ) (x : ℝ) : Fin (K + p) → ℝ :=
  fun i ↦ scaledClampedBasis K p a b i x

/-- Definitional formula for `BSpline.scaledClampedBasisVec`. -/
theorem scaledClampedBasisVec_def (K p : ℕ) (a b : ℝ) (x : ℝ) :
    scaledClampedBasisVec K p a b x = fun i ↦ scaledClampedBasis K p a b i x := by rfl

@[simp]
theorem scaledClampedBasisVec_apply (K p : ℕ) (a b : ℝ) (x : ℝ) (i : Fin (K + p)) :
    scaledClampedBasisVec K p a b x i = scaledClampedBasis K p a b i x := by rfl

/-- First derivative of the `i`-th scaled clamped uniform B-spline basis function at `x`. -/
noncomputable def scaledClampedBasisDeriv (K p : ℕ) (a b : ℝ) (i : Fin (K + p)) (x : ℝ) : ℝ :=
  deriv (scaledClampedBasis K p a b i) x

/-- Definitional formula for `BSpline.scaledClampedBasisDeriv`. -/
theorem scaledClampedBasisDeriv_def (K p : ℕ) (a b : ℝ) :
    scaledClampedBasisDeriv K p a b = fun i x ↦ deriv (scaledClampedBasis K p a b i) x := by rfl

@[simp]
theorem scaledClampedBasisDeriv_apply (K p : ℕ) (a b : ℝ) (i : Fin (K + p)) (x : ℝ) :
    scaledClampedBasisDeriv K p a b i x = deriv (scaledClampedBasis K p a b i) x := by rfl

/-- Vector of first derivatives of all `K + p` scaled clamped uniform B-spline basis functions
at `x`. -/
noncomputable def scaledClampedBasisGrad (K p : ℕ) (a b : ℝ) (x : ℝ) : Fin (K + p) → ℝ :=
  fun i ↦ scaledClampedBasisDeriv K p a b i x

/-- Definitional formula for `BSpline.scaledClampedBasisGrad`. -/
theorem scaledClampedBasisGrad_def (K p : ℕ) (a b : ℝ) (x : ℝ) :
    scaledClampedBasisGrad K p a b x = fun i ↦ scaledClampedBasisDeriv K p a b i x := by rfl

@[simp]
theorem scaledClampedBasisGrad_apply (K p : ℕ) (a b : ℝ) (x : ℝ) (i : Fin (K + p)) :
    scaledClampedBasisGrad K p a b x i = scaledClampedBasisDeriv K p a b i x := by rfl

/-- Real vector subspace of `ℝ → ℝ` spanned by the clamped uniform B-spline basis functions of
degree `p` on `[a, b]` with `K` uniform subintervals. -/
noncomputable def splineSubspace (K p : ℕ) (a b : ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun i : Fin (K + p) ↦
    clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) i.val)

/-- Definitional formula for `BSpline.splineSubspace`. -/
theorem splineSubspace_def (K p : ℕ) (a b : ℝ) :
    splineSubspace K p a b = Submodule.span ℝ (Set.range fun i : Fin (K + p) ↦
      clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) i.val) := by rfl

/-- Every unscaled clamped uniform B-spline basis function lies in `BSpline.splineSubspace`. -/
theorem clampedBasis_mem_splineSubspace (K p : ℕ) (a b : ℝ) (i : Fin (K + p)) :
    clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) i.val ∈
      splineSubspace K p a b :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Every scaled clamped uniform B-spline basis function lies in `BSpline.splineSubspace`. -/
theorem scaledClampedBasis_mem_splineSubspace (K p : ℕ) (a b : ℝ) (i : Fin (K + p)) :
    scaledClampedBasis K p a b i ∈ splineSubspace K p a b := by
  have heq : scaledClampedBasis K p a b i =
      Real.sqrt ((K : ℝ) / (b - a)) •
        clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) i.val := by
    ext x
    simp only [scaledClampedBasis_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact Submodule.smul_mem _ _ (clampedBasis_mem_splineSubspace K p a b i)

/-- Sample design matrix `Φ_{r, j} = scaledClampedBasis K p a b j (pts r)` at sample points
`pts : Fin m → ℝ`. -/
noncomputable def scaledDesignMatrix {m : ℕ} (K p : ℕ) (a b : ℝ) (pts : Fin m → ℝ) :
    Matrix (Fin m) (Fin (K + p)) ℝ :=
  Matrix.of fun r j ↦ scaledClampedBasis K p a b j (pts r)

/-- Definitional formula for `BSpline.scaledDesignMatrix`. -/
theorem scaledDesignMatrix_def {m : ℕ} (K p : ℕ) (a b : ℝ) (pts : Fin m → ℝ) :
    scaledDesignMatrix K p a b pts =
      Matrix.of fun r j ↦ scaledClampedBasis K p a b j (pts r) := by rfl

@[simp]
theorem scaledDesignMatrix_apply {m : ℕ} (K p : ℕ) (a b : ℝ) (pts : Fin m → ℝ)
    (r : Fin m) (j : Fin (K + p)) :
    scaledDesignMatrix K p a b pts r j = scaledClampedBasis K p a b j (pts r) := by rfl

/-- Lebesgue $L^2([a, b])$ Gram matrix of the scaled clamped uniform B-spline basis. -/
noncomputable def scaledGramMatrix (K p : ℕ) (a b : ℝ) :
    Matrix (Fin (K + p)) (Fin (K + p)) ℝ :=
  Matrix.of fun i j ↦
    ∫ x in a..b, scaledClampedBasis K p a b i x * scaledClampedBasis K p a b j x

/-- Definitional formula for `BSpline.scaledGramMatrix`. -/
theorem scaledGramMatrix_def (K p : ℕ) (a b : ℝ) :
    scaledGramMatrix K p a b = Matrix.of fun i j ↦
      ∫ x in a..b, scaledClampedBasis K p a b i x * scaledClampedBasis K p a b j x := by rfl

@[simp]
theorem scaledGramMatrix_apply (K p : ℕ) (a b : ℝ) (i j : Fin (K + p)) :
    scaledGramMatrix K p a b i j =
      ∫ x in a..b, scaledClampedBasis K p a b i x * scaledClampedBasis K p a b j x := by rfl

/-- Measure-weighted Gram matrix `G_{i, j} = ∫ ω, \tilde N_i(W ω) * \tilde N_j(W ω) ∂μ` of the
scaled clamped uniform B-spline basis composed with `W : Ω → ℝ`. -/
noncomputable def scaledWeightedGramMatrix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (K p : ℕ) (a b : ℝ) (W : Ω → ℝ) :
    Matrix (Fin (K + p)) (Fin (K + p)) ℝ :=
  weightedGramMatrix μ (fun i ω ↦ scaledClampedBasis K p a b i (W ω))

/-- Definitional formula for `BSpline.scaledWeightedGramMatrix`. -/
theorem scaledWeightedGramMatrix_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (K p : ℕ) (a b : ℝ) (W : Ω → ℝ) :
    scaledWeightedGramMatrix μ K p a b W =
      weightedGramMatrix μ (fun i ω ↦ scaledClampedBasis K p a b i (W ω)) := by rfl

@[simp]
theorem scaledWeightedGramMatrix_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (K p : ℕ) (a b : ℝ) (W : Ω → ℝ) (i j : Fin (K + p)) :
    scaledWeightedGramMatrix μ K p a b W i j =
      ∫ ω, scaledClampedBasis K p a b i (W ω) * scaledClampedBasis K p a b j (W ω) ∂μ :=
  weightedGramMatrix_apply μ (fun i ω ↦ scaledClampedBasis K p a b i (W ω)) i j

/-! ### 2. Pointwise Bounds, Scaled Partition of Unity, Span Invariance, and Measurability -/

/-- Global nonnegativity of the scaled clamped uniform B-spline basis whenever `a ≤ b`. -/
theorem scaledClampedBasis_nonneg {K p : ℕ} {a b : ℝ} (hab : a ≤ b)
    (i : Fin (K + p)) (x : ℝ) :
    0 ≤ scaledClampedBasis K p a b i x := by
  rw [scaledClampedBasis_apply]
  exact mul_nonneg (Real.sqrt_nonneg _)
    (clampedBasis_nonneg (monotone_clampedUniformKnot (K + p - 1) p hab) p (K + p - 1) i.val x)

/-- Pointwise upper bound `scaledClampedBasis K p a b i x ≤ √(K / (b - a))` whenever `a ≤ b`. -/
theorem scaledClampedBasis_le_sqrt {K p : ℕ} {a b : ℝ} (hab : a ≤ b)
    (i : Fin (K + p)) (x : ℝ) :
    scaledClampedBasis K p a b i x ≤ Real.sqrt ((K : ℝ) / (b - a)) := by
  rw [scaledClampedBasis_apply]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (clampedBasis_le_one (monotone_clampedUniformKnot (K + p - 1) p hab) p (K + p - 1) i.val x)

/-- Scaled partition of unity on `Set.Icc a b` for `1 ≤ K` and `a < b`:
`∑ i, scaledClampedBasis K p a b i x = √(K / (b - a))`. -/
theorem sum_scaledClampedBasis_eq_sqrt {K p : ℕ} (hK : 1 ≤ K) {a b : ℝ} (hab : a < b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∑ i : Fin (K + p), scaledClampedBasis K p a b i x = Real.sqrt ((K : ℝ) / (b - a)) := by
  simp_rw [scaledClampedBasis_apply]
  rw [← Finset.mul_sum]
  let e : Fin (K + p - 1 + 1) ≃ Fin (K + p) := finCongr (by omega)
  have hsum : ∑ i : Fin (K + p),
        clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) i.val x = 1 := by
    rw [← Equiv.sum_comp e]
    simpa [e] using sum_clampedBasis_clampedUniformKnot_eq_one
      (n := K + p - 1) (p := p) (by omega) hab hx
  rw [hsum, mul_one]

/-- Pointwise $\ell^2$ bound `∑ i, (scaledClampedBasis K p a b i x) ^ 2 ≤ K / (b - a)` on
`Set.Icc a b` for `1 ≤ K` and `a < b`. -/
theorem sum_sq_scaledClampedBasis_le {K p : ℕ} (hK : 1 ≤ K) {a b : ℝ} (hab : a < b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∑ i : Fin (K + p), (scaledClampedBasis K p a b i x) ^ 2 ≤ (K : ℝ) / (b - a) := by
  have hnn : ∀ i : Fin (K + p), 0 ≤ scaledClampedBasis K p a b i x :=
    fun i ↦ scaledClampedBasis_nonneg hab.le i x
  have hle_sq : ∑ i : Fin (K + p), (scaledClampedBasis K p a b i x) ^ 2 ≤
      (∑ i : Fin (K + p), scaledClampedBasis K p a b i x) ^ 2 := by
    calc ∑ i : Fin (K + p), (scaledClampedBasis K p a b i x) ^ 2
        = ∑ i : Fin (K + p), scaledClampedBasis K p a b i x * scaledClampedBasis K p a b i x :=
          Finset.sum_congr rfl fun _ _ ↦ sq _
      _ ≤ ∑ i : Fin (K + p),
            scaledClampedBasis K p a b i x *
              (∑ j : Fin (K + p), scaledClampedBasis K p a b j x) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)) (hnn i)
      _ = (∑ i : Fin (K + p), scaledClampedBasis K p a b i x) ^ 2 := by
          rw [← Finset.sum_mul, sq]
  calc ∑ i : Fin (K + p), (scaledClampedBasis K p a b i x) ^ 2
      ≤ (∑ i : Fin (K + p), scaledClampedBasis K p a b i x) ^ 2 := hle_sq
    _ = (Real.sqrt ((K : ℝ) / (b - a))) ^ 2 := by
        rw [sum_scaledClampedBasis_eq_sqrt hK hab hx]
    _ = (K : ℝ) / (b - a) :=
        Real.sq_sqrt (div_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hab.le))

/-- Scaling invariance of the spline subspace: for `1 ≤ K` and `a < b`, the scaled clamped uniform
B-spline basis spans `BSpline.splineSubspace K p a b`. -/
theorem splineSubspace_eq_span_scaled {K p : ℕ} (hK : 1 ≤ K) {a b : ℝ} (hab : a < b) :
    Submodule.span ℝ (Set.range fun i : Fin (K + p) ↦ scaledClampedBasis K p a b i) =
      splineSubspace K p a b := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact scaledClampedBasis_mem_splineSubspace K p a b i
  · rw [splineSubspace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hc_pos : 0 < Real.sqrt ((K : ℝ) / (b - a)) :=
      Real.sqrt_pos.mpr (div_pos (by positivity) (sub_pos.mpr hab))
    have hc_ne : Real.sqrt ((K : ℝ) / (b - a)) ≠ 0 := hc_pos.ne'
    have heq : clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) i.val =
        (Real.sqrt ((K : ℝ) / (b - a)))⁻¹ • scaledClampedBasis K p a b i := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, scaledClampedBasis_apply]
      rw [inv_mul_cancel_left₀ hc_ne]
    dsimp only
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Borel measurability of every scaled clamped uniform B-spline basis function. -/
theorem measurable_scaledClampedBasis (K p : ℕ) (a b : ℝ) (i : Fin (K + p)) :
    Measurable (scaledClampedBasis K p a b i) := by
  have heq : scaledClampedBasis K p a b i = fun x ↦
      Real.sqrt ((K : ℝ) / (b - a)) *
        clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) i.val x := by
    ext x
    exact scaledClampedBasis_apply K p a b i x
  rw [heq]
  exact measurable_const.mul (measurable_clampedBasis _ _ _ _)

/-! ### 3. Lebesgue Gram Matrix: Scaling Identity, Positivity, and Sharp Eigenvalue Bounds -/

private lemma intervalIntegrable_scaledClampedBasis_mul {K p : ℕ} {a b : ℝ} (hab : a ≤ b)
    (i j : Fin (K + p)) :
    IntervalIntegrable
      (fun x ↦ scaledClampedBasis K p a b i x * scaledClampedBasis K p a b j x) volume a b := by
  have hm : Measurable
      (fun x ↦ scaledClampedBasis K p a b i x * scaledClampedBasis K p a b j x) :=
    (measurable_scaledClampedBasis K p a b i).mul (measurable_scaledClampedBasis K p a b j)
  refine (IntegrableOn.of_bound measure_Icc_lt_top (hm.aestronglyMeasurable (μ := volume)).restrict
    ((K : ℝ) / (b - a)) (Filter.Eventually.of_forall fun x ↦ ?_)).intervalIntegrable
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (scaledClampedBasis_nonneg hab i x) (scaledClampedBasis_nonneg hab j x))]
  have hmul : scaledClampedBasis K p a b i x * scaledClampedBasis K p a b j x ≤
      Real.sqrt ((K : ℝ) / (b - a)) * Real.sqrt ((K : ℝ) / (b - a)) :=
    mul_le_mul (scaledClampedBasis_le_sqrt hab i x) (scaledClampedBasis_le_sqrt hab j x)
      (scaledClampedBasis_nonneg hab j x) (Real.sqrt_nonneg _)
  rwa [Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hab))] at hmul

private lemma eigenvalues_bounds_of_quad {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {c_lo c_hi : ℝ}
    (hquad : ∀ η : Fin m → ℝ, c_lo * ∑ i : Fin m, (η i) ^ 2 ≤ dotProduct η (A *ᵥ η) ∧
      dotProduct η (A *ᵥ η) ≤ c_hi * ∑ i : Fin m, (η i) ^ 2)
    (j : Fin m) : c_lo ≤ hA.eigenvalues j ∧ hA.eigenvalues j ≤ c_hi := by
  let v : Fin m → ℝ := hA.eigenvectorBasis j
  have hnorm : ∑ i : Fin m, (v i) ^ 2 = 1 := by
    have h2 : ‖hA.eigenvectorBasis j‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [v]
    rw [hA.eigenvectorBasis.orthonormal.1 j, one_pow] at h2
    exact h2.symm
  have heig : hA.eigenvalues j = dotProduct v (A *ᵥ v) := by
    simpa [v, star_trivial] using hA.eigenvalues_eq j
  simpa [hnorm, heig] using hquad v

private lemma posDef_of_quad_pos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    {c_lo : ℝ} (hc : 0 < c_lo)
    (hquad : ∀ η : Fin m → ℝ, c_lo * ∑ i : Fin m, (η i) ^ 2 ≤ dotProduct η (A *ᵥ η)) :
    A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA, fun η hη ↦ ?_⟩
  rw [star_trivial]
  obtain ⟨i, hi⟩ : ∃ i, η i ≠ 0 := by
    by_contra h
    push Not at h
    exact hη (funext h)
  exact lt_of_lt_of_le
    (mul_pos hc (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩))
    (hquad η)

/-- Symmetry (Hermitianness) of `BSpline.scaledGramMatrix K p a b`. -/
theorem scaledGramMatrix_isHermitian (K p : ℕ) (a b : ℝ) :
    (scaledGramMatrix K p a b).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, scaledGramMatrix_apply, mul_comm]

/-- Exact scaling identity relating `BSpline.scaledGramMatrix K p a b` to the unscaled Lebesgue
Gram matrix `MeasureTheory.gramMatrix a b` for `a ≤ b`. -/
theorem scaledGramMatrix_eq_smul_gramMatrix (K p : ℕ) {a b : ℝ} (hab : a ≤ b) :
    scaledGramMatrix K p a b =
      ((K : ℝ) / (b - a)) •
        gramMatrix a b
          (fun i : Fin (K + p) ↦
            clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) i.val) := by
  have hsq : Real.sqrt ((K : ℝ) / (b - a)) * Real.sqrt ((K : ℝ) / (b - a)) =
      (K : ℝ) / (b - a) :=
    Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hab))
  ext i j
  simp only [scaledGramMatrix_apply, scaledClampedBasis_apply, Matrix.smul_apply, smul_eq_mul,
    gramMatrix_apply]
  rw [show (fun x ↦ Real.sqrt ((K : ℝ) / (b - a)) *
        clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) i.val x *
        (Real.sqrt ((K : ℝ) / (b - a)) *
          clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) j.val x)) =
      fun x ↦ ((K : ℝ) / (b - a)) *
        (clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) i.val x *
          clampedBasis (clampedUniformKnot (K + p - 1) p a b) p (K + p - 1) j.val x) by
    ext x
    rw [mul_mul_mul_comm, hsq]]
  exact intervalIntegral.integral_const_mul _ _

/-- Quadratic form identity for `BSpline.scaledGramMatrix K p a b` whenever `a ≤ b`. -/
theorem dotProduct_scaledGramMatrix_mulVec_self (K p : ℕ) {a b : ℝ} (hab : a ≤ b)
    (η : Fin (K + p) → ℝ) :
    dotProduct η (scaledGramMatrix K p a b *ᵥ η) =
      ∫ x in a..b, (∑ i : Fin (K + p), η i * scaledClampedBasis K p a b i x) ^ 2 := by
  have hint (i j : Fin (K + p)) := intervalIntegrable_scaledClampedBasis_mul (K := K) (p := p)
    hab i j
  rw [show (fun x ↦ (∑ i : Fin (K + p), η i * scaledClampedBasis K p a b i x) ^ 2) =
        fun x ↦ ∑ i : Fin (K + p), ∑ j : Fin (K + p),
          (η i * η j) * (scaledClampedBasis K p a b i x * scaledClampedBasis K p a b j x) by
      ext x
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring,
    intervalIntegral.integral_finsetSum fun i _ ↦ by
      rw [show (fun x ↦ ∑ j : Fin (K + p), (η i * η j) *
            (scaledClampedBasis K p a b i x * scaledClampedBasis K p a b j x)) =
          ∑ j : Fin (K + p), fun x ↦
            (η i * η j) * (scaledClampedBasis K p a b i x * scaledClampedBasis K p a b j x) by
        ext x
        simp]
      exact IntervalIntegrable.sum Finset.univ fun j _ ↦ (hint i j).const_mul _]
  simp only [dotProduct, Matrix.mulVec, scaledGramMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hint i j).const_mul _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [intervalIntegral.integral_const_mul]
    ring

/-- Unconditional positive semidefiniteness of `BSpline.scaledGramMatrix K p a b` for `a ≤ b`. -/
theorem scaledGramMatrix_posSemidef (K p : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (scaledGramMatrix K p a b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (scaledGramMatrix_isHermitian K p a b)
    fun η ↦ ?_
  rw [star_trivial, dotProduct_scaledGramMatrix_mulVec_self K p hab η]
  exact intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

/-- Uniform mesh-independent two-sided Rayleigh quotient bounds for `BSpline.scaledGramMatrix`:
for `1 ≤ K`, `a < b`, and any coefficient vector `η : Fin (K + p) → ℝ`,
`(rieszLowerConst p / (p + 1)) * ∑ i, (η i) ^ 2 ≤ ηᵀ G η ≤ ∑ i, (η i) ^ 2`. -/
theorem quad_scaledGramMatrix_bounds {K p : ℕ} (hK : 1 ≤ K) {a b : ℝ} (hab : a < b)
    (η : Fin (K + p) → ℝ) :
    (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * ∑ i : Fin (K + p), (η i) ^ 2 ≤
        dotProduct η (scaledGramMatrix K p a b *ᵥ η) ∧
      dotProduct η (scaledGramMatrix K p a b *ᵥ η) ≤ ∑ i : Fin (K + p), (η i) ^ 2 := by
  let n : ℕ := K + p - 1
  have hpn : p ≤ n := by omega
  have hK_eq : n - p + 1 = K := by omega
  let e : Fin (n + 1) ≃ Fin (K + p) := finCongr (by omega)
  let η' : Fin (n + 1) → ℝ := η ∘ e
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hc_pos : 0 < (K : ℝ) / (b - a) := div_pos hK_pos hba_pos
  have hsum_sq : ∑ i : Fin (n + 1), (η' i) ^ 2 = ∑ i : Fin (K + p), (η i) ^ 2 :=
    Equiv.sum_comp e (fun i : Fin (K + p) ↦ (η i) ^ 2)
  have hquad_eq : dotProduct η (scaledGramMatrix K p a b *ᵥ η) =
      ((K : ℝ) / (b - a)) *
        ∫ x in a..b,
          (∑ i : Fin (n + 1),
            η' i * clampedBasis (clampedUniformKnot n p a b) p n i.val x) ^ 2 := by
    rw [dotProduct_scaledGramMatrix_mulVec_self K p hab.le η,
      ← intervalIntegral.integral_const_mul]
    congr 1
    ext x
    have hsum_b : ∑ i : Fin (K + p), η i * scaledClampedBasis K p a b i x =
        Real.sqrt ((K : ℝ) / (b - a)) *
          ∑ i : Fin (n + 1), η' i * clampedBasis (clampedUniformKnot n p a b) p n i.val x := by
      rw [← Equiv.sum_comp e (fun i : Fin (K + p) ↦ η i * scaledClampedBasis K p a b i x),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [η', Function.comp_apply, scaledClampedBasis_apply, n]
      rw [show (e i).val = i.val from rfl]
      ring
    rw [hsum_b, mul_pow, Real.sq_sqrt hc_pos.le]
  have ⟨hlo, hhi⟩ := l2_riesz_stability_clampedUniformKnot hpn hab.le η'
  rw [hK_eq, hsum_sq] at hlo hhi
  have hcancel : ((K : ℝ) / (b - a)) * ((b - a) / (K : ℝ)) = 1 := by
    field_simp [hK_pos.ne', hba_pos.ne']
  rw [hquad_eq]
  constructor
  · calc (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * ∑ i : Fin (K + p), (η i) ^ 2
        = ((K : ℝ) / (b - a)) *
            ((rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * ((b - a) / (K : ℝ)) *
              ∑ i : Fin (K + p), (η i) ^ 2) := by
          have : ((K : ℝ) / (b - a)) *
              ((rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * ((b - a) / (K : ℝ))) =
              rieszLowerConst p / ((p + 1 : ℕ) : ℝ) := by
            calc ((K : ℝ) / (b - a)) *
                  ((rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * ((b - a) / (K : ℝ)))
                = (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) *
                    (((K : ℝ) / (b - a)) * ((b - a) / (K : ℝ))) := by ring
              _ = rieszLowerConst p / ((p + 1 : ℕ) : ℝ) := by rw [hcancel, mul_one]
          rw [← mul_assoc, this]
      _ ≤ ((K : ℝ) / (b - a)) *
            ∫ x in a..b,
              (∑ i : Fin (n + 1),
                η' i * clampedBasis (clampedUniformKnot n p a b) p n i.val x) ^ 2 :=
          mul_le_mul_of_nonneg_left hlo hc_pos.le
  · calc ((K : ℝ) / (b - a)) *
          ∫ x in a..b,
            (∑ i : Fin (n + 1),
              η' i * clampedBasis (clampedUniformKnot n p a b) p n i.val x) ^ 2
        ≤ ((K : ℝ) / (b - a)) * (((b - a) / (K : ℝ)) * ∑ i : Fin (K + p), (η i) ^ 2) :=
          mul_le_mul_of_nonneg_left hhi hc_pos.le
      _ = ∑ i : Fin (K + p), (η i) ^ 2 := by rw [← mul_assoc, hcancel, one_mul]

/-- Positive definiteness of `BSpline.scaledGramMatrix K p a b` for `1 ≤ K` and `a < b`. -/
theorem scaledGramMatrix_posDef {K p : ℕ} (hK : 1 ≤ K) {a b : ℝ} (hab : a < b) :
    (scaledGramMatrix K p a b).PosDef :=
  posDef_of_quad_pos (scaledGramMatrix_isHermitian K p a b)
    (div_pos (rieszLowerConst_pos p) (by positivity))
    fun η ↦ (quad_scaledGramMatrix_bounds hK hab η).1

/-- Positive definiteness and uniform mesh-independent eigenvalue bounds
`rieszLowerConst p / (p + 1) ≤ λ_j ≤ 1` for `BSpline.scaledGramMatrix K p a b`. -/
theorem eigenvalues_scaledGramMatrix_bounds {K p : ℕ} (hK : 1 ≤ K) {a b : ℝ} (hab : a < b) :
    (scaledGramMatrix K p a b).PosDef ∧
      ∀ j : Fin (K + p),
        rieszLowerConst p / ((p + 1 : ℕ) : ℝ) ≤
          (scaledGramMatrix_isHermitian K p a b).eigenvalues j ∧
        (scaledGramMatrix_isHermitian K p a b).eigenvalues j ≤ 1 := by
  refine ⟨scaledGramMatrix_posDef hK hab, fun j ↦
    eigenvalues_bounds_of_quad (scaledGramMatrix_isHermitian K p a b) (fun η ↦ ?_) j⟩
  simpa only [one_mul] using quad_scaledGramMatrix_bounds hK hab η

/-! ### 4. Measure-Weighted Scaled Gram Matrix and Bounded-Density Eigenvalue Bounds -/

section WeightedScaledGram

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Symmetry (Hermitianness) of `BSpline.scaledWeightedGramMatrix μ K p a b W`. -/
theorem scaledWeightedGramMatrix_isHermitian (μ : Measure Ω) (K p : ℕ) (a b : ℝ) (W : Ω → ℝ) :
    (scaledWeightedGramMatrix μ K p a b W).IsHermitian :=
  weightedGramMatrix_isHermitian μ (fun i ω ↦ scaledClampedBasis K p a b i (W ω))

/-- Positive semidefiniteness of `BSpline.scaledWeightedGramMatrix μ K p a b W` under pairwise
integrability. -/
theorem scaledWeightedGramMatrix_posSemidef {μ : Measure Ω} {K p : ℕ} {a b : ℝ} {W : Ω → ℝ}
    (hint : ∀ i j : Fin (K + p),
      Integrable (fun ω ↦ scaledClampedBasis K p a b i (W ω) *
        scaledClampedBasis K p a b j (W ω)) μ) :
    (scaledWeightedGramMatrix μ K p a b W).PosSemidef :=
  weightedGramMatrix_posSemidef hint

private lemma integral_pushforward_density_bounds {P : Measure Ω} {W : Ω → ℝ}
    {a b f_min f_max : ℝ} {f : ℝ → ℝ}
    (hW : AEMeasurable W P) (hab : a ≤ b) (hf_min : 0 ≤ f_min)
    (hf_meas : AEMeasurable f (volume.restrict (Set.Icc a b)))
    (hmap : P.map W =
      (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_bd : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), f_min ≤ f x ∧ f x ≤ f_max)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {M : ℝ} (hg_bd : ∀ x, g x ≤ M) :
    Integrable (fun ω ↦ g (W ω)) P ∧
      f_min * (∫ x in a..b, g x) ≤ ∫ ω, g (W ω) ∂P ∧
      ∫ ω, g (W ω) ∂P ≤ f_max * (∫ x in a..b, g x) := by
  let μ := volume.restrict (Set.Icc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hf_lt_top : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hfg_int : Integrable (fun x ↦ f x * g x) μ := by
    refine Integrable.of_bound (μ := μ)
      (hf_meas.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable) (max |f_min| |f_max| * M) ?_
    filter_upwards [hf_bd] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn x)]
    have hf_abs : |f x| ≤ max |f_min| |f_max| := by
      rw [abs_of_nonneg (hf_min.trans hx.1)]
      exact hx.2.trans ((le_abs_self f_max).trans (le_max_right _ _))
    exact mul_le_mul hf_abs (hg_bd x) (hg_nn x) ((abs_nonneg _).trans (le_max_left _ _))
  have hg_int_μ : Integrable g μ := Integrable.of_bound hg_meas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)]
      exact hg_bd x)
  have htoReal : ∀ᵐ x ∂μ, (ENNReal.ofReal (f x)).toReal = f x :=
    hf_bd.mono fun _ hx ↦ ENNReal.toReal_ofReal (hf_min.trans hx.1)
  have hg_int_map : Integrable g (P.map W) := by
    rw [hmap, integrable_withDensity_iff_integrable_smul₀' hf_meas.ennreal_ofReal hf_lt_top]
    exact hfg_int.congr (htoReal.mono fun _ hx ↦ by simp [hx])
  have heq_int : ∫ ω, g (W ω) ∂P = ∫ x, f x * g x ∂μ := by
    rw [← integral_map hW hg_meas.aestronglyMeasurable, hmap,
      integral_withDensity_eq_integral_toReal_smul₀ hf_meas.ennreal_ofReal hf_lt_top]
    exact integral_congr_ae (htoReal.mono fun _ hx ↦ by simp [hx])
  have hIcc_eq : ∫ x in a..b, g x = ∫ x, g x ∂μ := by
    rw [intervalIntegral.integral_of_le hab]
    exact (setIntegral_congr_set Ioc_ae_eq_Icc.symm).symm
  refine ⟨(integrable_map_measure hg_int_map.aestronglyMeasurable hW).mp hg_int_map,
    by
      rw [heq_int, hIcc_eq, ← integral_const_mul]
      exact integral_mono_ae (hg_int_μ.const_mul f_min) hfg_int
        (hf_bd.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx.1 (hg_nn x)),
    by
      rw [heq_int, hIcc_eq, ← integral_const_mul]
      exact integral_mono_ae hfg_int (hg_int_μ.const_mul f_max)
        (hf_bd.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx.2 (hg_nn x))⟩

/-- **Bounded-density weighted Gram eigenvalue theorem** for the scaled clamped uniform B-spline
basis on `[a, b]`: if `P.map W` has density `f` on `Set.Icc a b` satisfying
`0 < f_min ≤ f ≤ f_max` almost everywhere, then `G = scaledWeightedGramMatrix P K p a b W` is
`PosDef` and its Rayleigh quotient and all eigenvalues lie in
`[(rieszLowerConst p / (p + 1)) * f_min, f_max]`. -/
theorem eigenvalues_scaledWeightedGramMatrix_bounds
    {P : Measure Ω} {W : Ω → ℝ} {K p : ℕ} {a b f_min f_max : ℝ} {f : ℝ → ℝ}
    (hW : AEMeasurable W P) (hK : 1 ≤ K) (hab : a < b) (hf_min : 0 < f_min)
    (hf_meas : AEMeasurable f (volume.restrict (Set.Icc a b)))
    (hmap : P.map W =
      (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_bd : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), f_min ≤ f x ∧ f x ≤ f_max) :
    let G := scaledWeightedGramMatrix P K p a b W
    G.PosDef ∧
      (∀ η : Fin (K + p) → ℝ,
        (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * f_min * ∑ i : Fin (K + p), (η i) ^ 2 ≤
          dotProduct η (G *ᵥ η) ∧
        dotProduct η (G *ᵥ η) ≤ f_max * ∑ i : Fin (K + p), (η i) ^ 2) ∧
      (∀ j : Fin (K + p),
        (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * f_min ≤
          (scaledWeightedGramMatrix_isHermitian P K p a b W).eigenvalues j ∧
        (scaledWeightedGramMatrix_isHermitian P K p a b W).eigenvalues j ≤ f_max) := by
  intro G
  have hsq_c : Real.sqrt ((K : ℝ) / (b - a)) * Real.sqrt ((K : ℝ) / (b - a)) =
      (K : ℝ) / (b - a) :=
    Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hab.le))
  have hint_prod (i j : Fin (K + p)) :
      Integrable (fun ω ↦ scaledClampedBasis K p a b i (W ω) *
        scaledClampedBasis K p a b j (W ω)) P :=
    (integral_pushforward_density_bounds hW hab.le hf_min.le hf_meas hmap hf_bd
      ((measurable_scaledClampedBasis K p a b i).mul (measurable_scaledClampedBasis K p a b j))
      (fun x ↦ mul_nonneg (scaledClampedBasis_nonneg hab.le i x)
        (scaledClampedBasis_nonneg hab.le j x))
      (M := (K : ℝ) / (b - a))
      (fun x ↦ by
        have hmul := mul_le_mul (scaledClampedBasis_le_sqrt hab.le i x)
          (scaledClampedBasis_le_sqrt hab.le j x)
          (scaledClampedBasis_nonneg hab.le j x) (Real.sqrt_nonneg _)
        rwa [hsq_c] at hmul)).1
  have hf_max_nn : 0 ≤ f_max := by
    have : (ae (volume.restrict (Set.Icc a b))).NeBot := ae_neBot.2 fun h0 ↦ by
      have hv : volume (Set.Icc a b) = 0 := by
        simpa using congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h0
      rw [Real.volume_Icc] at hv
      exact absurd (ENNReal.ofReal_eq_zero.mp hv) (not_le.mpr (sub_pos.mpr hab))
    obtain ⟨_, hx⟩ := hf_bd.exists
    exact (hf_min.le.trans hx.1).trans hx.2
  have hquad (η : Fin (K + p) → ℝ) :
      (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * f_min * ∑ i : Fin (K + p), (η i) ^ 2 ≤
        dotProduct η (G *ᵥ η) ∧
      dotProduct η (G *ᵥ η) ≤ f_max * ∑ i : Fin (K + p), (η i) ^ 2 := by
    rw [show G = weightedGramMatrix P (fun i ω ↦ scaledClampedBasis K p a b i (W ω)) from
        scaledWeightedGramMatrix_def P K p a b W,
      dotProduct_weightedGramMatrix_mulVec_self hint_prod]
    let g : ℝ → ℝ := fun x ↦ (∑ i : Fin (K + p), η i * scaledClampedBasis K p a b i x) ^ 2
    have hg_bd (x : ℝ) :
        g x ≤ (Real.sqrt ((K : ℝ) / (b - a)) * ∑ i : Fin (K + p), |η i|) ^ 2 := by
      have habs : |∑ i : Fin (K + p), η i * scaledClampedBasis K p a b i x| ≤
          Real.sqrt ((K : ℝ) / (b - a)) * ∑ i : Fin (K + p), |η i| := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (scaledClampedBasis_nonneg hab.le i x), mul_comm]
        exact mul_le_mul_of_nonneg_right (scaledClampedBasis_le_sqrt hab.le i x) (abs_nonneg _)
      dsimp only [g]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have ⟨_, hlo_P, hhi_P⟩ := integral_pushforward_density_bounds hW hab.le hf_min.le hf_meas
      hmap hf_bd (g := g)
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (measurable_scaledClampedBasis K p a b i)).pow_const 2)
      (fun _ ↦ sq_nonneg _) hg_bd
    have ⟨hlo_L, hhi_L⟩ := quad_scaledGramMatrix_bounds hK hab η
    rw [dotProduct_scaledGramMatrix_mulVec_self K p hab.le η] at hlo_L hhi_L
    exact ⟨((by ring :
        (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * f_min * ∑ i : Fin (K + p), (η i) ^ 2 =
          f_min * ((rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * ∑ i : Fin (K + p), (η i) ^ 2)
      ).trans_le (mul_le_mul_of_nonneg_left hlo_L hf_min.le)).trans hlo_P,
      hhi_P.trans (mul_le_mul_of_nonneg_left hhi_L hf_max_nn)⟩
  have hlo_pos : 0 < (rieszLowerConst p / ((p + 1 : ℕ) : ℝ)) * f_min :=
    mul_pos (div_pos (rieszLowerConst_pos p) (by positivity)) hf_min
  exact ⟨posDef_of_quad_pos (scaledWeightedGramMatrix_isHermitian P K p a b W) hlo_pos
      (fun η ↦ (hquad η).1),
    hquad,
    fun j ↦ eigenvalues_bounds_of_quad (scaledWeightedGramMatrix_isHermitian P K p a b W) hquad j⟩

end WeightedScaledGram

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- **Non-vacuity witness**: for cubic (`p = 3`) scaled clamped uniform B-splines on `[-1, 1]`
with `K = 2` uniform subintervals (where `√(K / (b - a)) = 1`), the scaled basis sums to `1` on
`[-1, 1]`, the scaled Gram matrix is positive definite, and all five eigenvalues lie in `(0, 1]`. -/
theorem exists_scaled_cubic_witness :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ∑ i : Fin (2 + 3), scaledClampedBasis 2 3 (-1) 1 i x = 1) ∧
    (scaledGramMatrix 2 3 (-1) 1).PosDef ∧
    (∀ j : Fin (2 + 3),
      0 < (scaledGramMatrix_isHermitian 2 3 (-1) 1).eigenvalues j ∧
      (scaledGramMatrix_isHermitian 2 3 (-1) 1).eigenvalues j ≤ 1) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have ⟨hpd, heig⟩ := eigenvalues_scaledGramMatrix_bounds (K := 2) (p := 3) (by decide) hab
  have hpos : (0 : ℝ) < rieszLowerConst 3 / ((3 + 1 : ℕ) : ℝ) :=
    div_pos (rieszLowerConst_pos 3) (by positivity)
  refine ⟨fun x hx ↦ ?_, hpd, fun j ↦ ⟨hpos.trans_le (heig j).1, (heig j).2⟩⟩
  have hsum := sum_scaledClampedBasis_eq_sqrt (K := 2) (p := 3) (by decide) hab hx
  have hsqrt : Real.sqrt (((2 : ℕ) : ℝ) / (1 - (-1 : ℝ))) = 1 := by norm_num
  rwa [hsqrt] at hsum

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  simp only [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- **Sharpness witness**: for piecewise constant (`p = 0`) scaled clamped uniform B-splines on
`[0, 2]` with `K = 2` uniform subintervals, `scaledGramMatrix 2 0 0 2 = 1`, attaining the upper
eigenvalue bound `1` sharply for every eigenvalue. -/
theorem exists_scaled_piecewise_const_gram_eq_one :
    scaledGramMatrix 2 0 0 2 = 1 ∧
      ∀ j : Fin (2 + 0), (scaledGramMatrix_isHermitian 2 0 0 2).eigenvalues j = 1 := by
  have hk0 : clampedUniformKnot 1 0 0 2 0 = 0 :=
    clampedUniformKnot_of_le 1 0 0 2 le_rfl
  have hk1 : clampedUniformKnot 1 0 0 2 1 = 1 := by
    rw [clampedUniformKnot_def]
    norm_num
  have hk2 : clampedUniformKnot 1 0 0 2 2 = 2 :=
    clampedUniformKnot_of_ge (by decide) 0 2 le_rfl
  have hsqrt : Real.sqrt (((2 : ℕ) : ℝ) / (2 - (0 : ℝ))) = 1 := by norm_num
  have hb0 (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
      scaledClampedBasis 2 0 0 2 (0 : Fin 2) x = if x < 1 then 1 else 0 := by
    rw [scaledClampedBasis_apply, hsqrt, one_mul]
    change clampedBasis (clampedUniformKnot 1 0 0 2) 0 1 0 x = if x < 1 then 1 else 0
    rw [clampedBasis_eq_basis_of_lt _ 0 1 0 (by rw [hk2]; exact hx.2),
      basis_zero_apply, hk0, hk1]
    simp [hx.1.le]
  have hb1 (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
      scaledClampedBasis 2 0 0 2 (1 : Fin 2) x = if 1 ≤ x then 1 else 0 := by
    rw [scaledClampedBasis_apply, hsqrt, one_mul]
    change clampedBasis (clampedUniformKnot 1 0 0 2) 0 1 1 x = if 1 ≤ x then 1 else 0
    rw [clampedBasis_eq_basis_of_lt _ 0 1 1 (by rw [hk2]; exact hx.2),
      basis_zero_apply, hk1, hk2]
    simp [hx.2]
  have hG : scaledGramMatrix 2 0 0 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · change scaledGramMatrix 2 0 0 2 (0 : Fin 2) 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      rw [scaledGramMatrix_apply, Matrix.one_apply_eq]
      have hint := intervalIntegrable_scaledClampedBasis_mul (K := 2) (p := 0) (a := 0) (b := 2)
        (by norm_num) (0 : Fin 2) (0 : Fin 2)
      have h1 : IntervalIntegrable
          (fun x ↦ scaledClampedBasis 2 0 0 2 (0 : Fin 2) x *
            scaledClampedBasis 2 0 0 2 (0 : Fin 2) x) volume 0 1 :=
        hint.mono_set (by
          rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc_right (by norm_num))
      have h2 : IntervalIntegrable
          (fun x ↦ scaledClampedBasis 2 0 0 2 (0 : Fin 2) x *
            scaledClampedBasis 2 0 0 2 (0 : Fin 2) x) volume 1 2 :=
        hint.mono_set (by
          rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc_left (by norm_num))
      have hA : ∫ x in (0 : ℝ)..1,
          scaledClampedBasis 2 0 0 2 (0 : Fin 2) x *
            scaledClampedBasis 2 0 0 2 (0 : Fin 2) x = 1 := by
        rw [intervalIntegral_congr_Ioo (by norm_num) (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ by
          rw [hb0 x ⟨hx.1, hx.2.trans (by norm_num)⟩]
          simp [hx.2]]
        simp
      have hB : ∫ x in (1 : ℝ)..2,
          scaledClampedBasis 2 0 0 2 (0 : Fin 2) x *
            scaledClampedBasis 2 0 0 2 (0 : Fin 2) x = 0 := by
        rw [intervalIntegral_congr_Ioo (by norm_num) (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
          rw [hb0 x ⟨(by norm_num : (0 : ℝ) < 1).trans hx.1, hx.2⟩]
          simp [not_lt.mpr hx.1.le]]
        simp
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hA, hB, add_zero]
    · change scaledGramMatrix 2 0 0 2 (0 : Fin 2) 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      rw [scaledGramMatrix_apply, Matrix.one_apply_ne (by decide)]
      rw [intervalIntegral_congr_Ioo (by norm_num) (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
          rw [hb0 x hx, hb1 x hx]
          split_ifs <;> linarith,
        intervalIntegral.integral_zero]
    · change scaledGramMatrix 2 0 0 2 (1 : Fin 2) 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      rw [scaledGramMatrix_apply, Matrix.one_apply_ne (by decide)]
      rw [intervalIntegral_congr_Ioo (by norm_num) (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
          rw [hb0 x hx, hb1 x hx]
          split_ifs <;> linarith,
        intervalIntegral.integral_zero]
    · change scaledGramMatrix 2 0 0 2 (1 : Fin 2) 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      rw [scaledGramMatrix_apply, Matrix.one_apply_eq]
      have hint := intervalIntegrable_scaledClampedBasis_mul (K := 2) (p := 0) (a := 0) (b := 2)
        (by norm_num) (1 : Fin 2) (1 : Fin 2)
      have h1 : IntervalIntegrable
          (fun x ↦ scaledClampedBasis 2 0 0 2 (1 : Fin 2) x *
            scaledClampedBasis 2 0 0 2 (1 : Fin 2) x) volume 0 1 :=
        hint.mono_set (by
          rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc_right (by norm_num))
      have h2 : IntervalIntegrable
          (fun x ↦ scaledClampedBasis 2 0 0 2 (1 : Fin 2) x *
            scaledClampedBasis 2 0 0 2 (1 : Fin 2) x) volume 1 2 :=
        hint.mono_set (by
          rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc_left (by norm_num))
      have hA : ∫ x in (0 : ℝ)..1,
          scaledClampedBasis 2 0 0 2 (1 : Fin 2) x *
            scaledClampedBasis 2 0 0 2 (1 : Fin 2) x = 0 := by
        rw [intervalIntegral_congr_Ioo (by norm_num) (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
          rw [hb1 x ⟨hx.1, hx.2.trans (by norm_num)⟩]
          simp [not_le.mpr hx.2]]
        simp
      have hB : ∫ x in (1 : ℝ)..2,
          scaledClampedBasis 2 0 0 2 (1 : Fin 2) x *
            scaledClampedBasis 2 0 0 2 (1 : Fin 2) x = 1 := by
        rw [intervalIntegral_congr_Ioo (by norm_num) (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ by
          rw [hb1 x ⟨(by norm_num : (0 : ℝ) < 1).trans hx.1, hx.2⟩]
          simp [hx.1.le]]
        simp; norm_num
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hA, hB, zero_add]
  refine ⟨hG, fun j ↦ ?_⟩
  have hbd := eigenvalues_bounds_of_quad (scaledGramMatrix_isHermitian 2 0 0 2) (c_lo := 1)
    (c_hi := 1) (fun η ↦ by
      rw [hG, Matrix.one_mulVec, one_mul]
      have heq : dotProduct η η = ∑ i : Fin (2 + 0), (η i) ^ 2 := by
        simp only [dotProduct, sq]
      rw [heq]
      exact ⟨le_rfl, le_rfl⟩) j
  exact le_antisymm hbd.2 hbd.1

end BSpline
