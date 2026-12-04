module

public import PaperLib.Probability.RandomMatrixUniversality.DeterminantalCorrelation
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Costin--Lebowitz / Soshnikov Determinantal Counting Central Limit Theorem

Under standard Lean axioms, finite-rank determinantal point process counting fluctuations via
Andréief's identity,
spectral diagonalization of the overlap matrix (the Hough--Krishnapur--Peres--Virág independent
Bernoulli characteristic function factorization), complex cumulant Taylor bounds, and Lévy's
continuity theorem.

## Main declarations

* `detProbMeasure`, `detPointCount`, `overlapMatrix`.
* `isProbabilityMeasure_detProbMeasure`, `detPointCount_eq_sum_indicator`.
* `isHermitian_overlapMatrix`, `posSemidef_overlapMatrix`, `posSemidef_one_sub_overlapMatrix`,
  `eigenvalues_overlapMatrix_mem_Icc`.
* `detPointCount_mean_eq_integral_gramKernel`, `detPointCount_mean_eq_sum_eigenvalues`,
  `detPointCount_variance_eq_double_integral`, `detPointCount_variance_eq_sum_eigenvalues`.
* `charFun_detPointCount_eq_prod_eigenvalues`, `norm_bernoulliCumulant_sub_quad_le`.
* `tendsto_law_detPointCount_gaussianReal`, `tendsto_cdf_detPointCount_gaussianReal`,
  `tendsto_tail_detPointCount_gaussianReal`, `tendsto_cdf_of_tendsto_gaussian_affine_perturb`,
  `tendsto_tail_of_tendsto_gaussian_affine_perturb`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Determinantal probability measure, counting function, and overlap matrix -/

/-- Determinantal probability measure on `ℝ^N` with density `detDensity φ` with respect to
Lebesgue measure. -/
def detProbMeasure {N : ℕ} (φ : Fin N → ℝ → ℝ) : Measure (Fin N → ℝ) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (detDensity φ x)

/-- Number of coordinates of `x : Fin N → ℝ` lying in `I : Set ℝ`. -/
def detPointCount {N : ℕ} (I : Set ℝ) (x : Fin N → ℝ) : ℕ :=
  {r : Fin N | x r ∈ I}.ncard

/-- `N × N` overlap matrix `A_{a,b} = ∫_{t ∈ I} φ_a(t) φ_b(t) dt` of `φ` on `I`. -/
def overlapMatrix {N : ℕ} (φ : Fin N → ℝ → ℝ) (I : Set ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b ↦ ∫ t in I, φ a t * φ b t

/-- Definitional expansion of `detProbMeasure` as `volume.withDensity` of `detDensity`. -/
theorem detProbMeasure_def {N : ℕ} (φ : Fin N → ℝ → ℝ) :
    detProbMeasure φ = volume.withDensity fun x ↦ ENNReal.ofReal (detDensity φ x) := by rfl

/-- Definitional expansion of `detPointCount` as cardinality of coordinates in `I`. -/
theorem detPointCount_def {N : ℕ} (I : Set ℝ) (x : Fin N → ℝ) :
    detPointCount I x = {r : Fin N | x r ∈ I}.ncard := by rfl

@[simp]
theorem overlapMatrix_apply {N : ℕ} (φ : Fin N → ℝ → ℝ) (I : Set ℝ) (a b : Fin N) :
    overlapMatrix φ I a b = ∫ t in I, φ a t * φ b t := by rfl

private lemma aemeasurable_detDensity {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume) :
    AEMeasurable (detDensity φ) volume :=
  (integrable_detDensity hL2).aemeasurable

/-- For an `L²(ℝ)`-orthonormal family `φ : Fin N → ℝ → ℝ`, `detProbMeasure φ` is a probability
measure on `Fin N → ℝ`. -/
theorem isProbabilityMeasure_detProbMeasure {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0) :
    IsProbabilityMeasure (detProbMeasure φ) := by
  refine ⟨?_⟩
  rw [detProbMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrable_detDensity hL2)
      (ae_of_all _ (detDensity_nonneg φ)),
    integral_detDensity_eq_one hL2 hortho, ENNReal.ofReal_one]

/-- Integral against `detProbMeasure φ` equals the Lebesgue integral weighted by `detDensity φ`. -/
theorem integral_detProbMeasure {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Fin N → ℝ → ℝ} (hL2 : ∀ j, MemLp (φ j) 2 volume) (g : (Fin N → ℝ) → E) :
    ∫ x, g x ∂(detProbMeasure φ) = ∫ x, detDensity φ x • g x := by
  rw [detProbMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    (aemeasurable_detDensity hL2).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (detDensity_nonneg φ x)]

/-- Indicator-sum representation of `detPointCount`: the cast `(detPointCount I x : ℝ)` equals
`∑ r : Fin N, I.indicator 1 (x r)` without any decidability assumption on `I`. -/
theorem detPointCount_eq_sum_indicator {N : ℕ} (I : Set ℝ) (x : Fin N → ℝ) :
    (detPointCount I x : ℝ) = ∑ r : Fin N, I.indicator (1 : ℝ → ℝ) (x r) := by
  classical
  rw [detPointCount_def, Set.ncard_eq_toFinset_card']
  have hfilter : ({r : Fin N | x r ∈ I} : Set (Fin N)).toFinset =
      Finset.univ.filter (fun r : Fin N ↦ x r ∈ I) := by
    ext r; simp
  rw [hfilter, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : x r ∈ I <;> simp [hr]

/-- Every point count `detPointCount I x` on `Fin N → ℝ` is bounded by `N`. -/
theorem detPointCount_le {N : ℕ} (I : Set ℝ) (x : Fin N → ℝ) :
    detPointCount I x ≤ N := by
  rw [detPointCount_def]
  simpa using Set.ncard_le_card {r : Fin N | x r ∈ I}

/-- Measurability of `detPointCount I` whenever `I` is measurable. -/
theorem measurable_detPointCount {N : ℕ} {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable (detPointCount I : (Fin N → ℝ) → ℕ) := by
  have heq : (detPointCount I : (Fin N → ℝ) → ℕ) =
      fun x ↦ ∑ r : Fin N, I.indicator (1 : ℝ → ℕ) (x r) := by
    funext x
    have h := detPointCount_eq_sum_indicator I x
    have hrhs : (∑ r : Fin N, I.indicator (1 : ℝ → ℝ) (x r)) =
        ((∑ r : Fin N, I.indicator (1 : ℝ → ℕ) (x r) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by by_cases hr : x r ∈ I <;> simp [hr]
    exact Nat.cast_injective (R := ℝ) (h.trans hrhs)
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun r _ ↦
    (measurable_const.indicator hI).comp (measurable_pi_apply r)

/-- `(detPointCount I · : ℝ)` belongs to `L²(detProbMeasure φ)` for any measurable `I`. -/
theorem memLp_detPointCount {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    {I : Set ℝ} (hI : MeasurableSet I) :
    MemLp (fun x ↦ (detPointCount I x : ℝ)) 2 (detProbMeasure φ) := by
  have _ : IsProbabilityMeasure (detProbMeasure φ) := isProbabilityMeasure_detProbMeasure hL2 hortho
  refine MemLp.of_bound
    (measurable_from_nat.comp (measurable_detPointCount hI)).aestronglyMeasurable (N : ℝ)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast detPointCount_le I x

/-! ### Spectral properties of the overlap matrix -/

/-- The overlap matrix `overlapMatrix φ I` is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_overlapMatrix {N : ℕ} (φ : Fin N → ℝ → ℝ) (I : Set ℝ) :
    (overlapMatrix φ I).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, overlapMatrix_apply]
  congr 1 with t; ring

/-- The overlap matrix `overlapMatrix φ I` is positive semidefinite for any `L²(ℝ)` family `φ`. -/
theorem posSemidef_overlapMatrix {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume) (I : Set ℝ) :
    (overlapMatrix φ I).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_overlapMatrix φ I, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, mulVec, overlapMatrix_apply]
  have hint_pair : ∀ a b : Fin N, IntegrableOn (fun t ↦ φ a t * φ b t) I volume :=
    fun a b ↦ ((hL2 a).integrable_mul (hL2 b)).integrableOn
  have hlin : ∑ a : Fin N, v a * ∑ b : Fin N, (∫ t in I, φ a t * φ b t) * v b =
      ∫ t in I, (∑ a : Fin N, v a * φ a t) ^ 2 := by
    have hsq : ∀ t : ℝ, (∑ a : Fin N, v a * φ a t) ^ 2 =
        ∑ a : Fin N, ∑ b : Fin N, v a * v b * (φ a t * φ b t) := fun t ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hsq]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hint_pair a b).const_mul (v a * v b)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦
      (hint_pair a b).const_mul (v a * v b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [MeasureTheory.integral_const_mul]; ring
  rw [hlin]
  exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- Complement identity: for an `L²(ℝ)`-orthonormal family `φ` and measurable `I`,
`1 - overlapMatrix φ I = overlapMatrix φ Iᶜ`. -/
theorem one_sub_overlapMatrix_eq_compl {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    {I : Set ℝ} (hI : MeasurableSet I) :
    (1 : Matrix (Fin N) (Fin N) ℝ) - overlapMatrix φ I = overlapMatrix φ Iᶜ := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.one_apply, overlapMatrix_apply]
  have hint : Integrable (fun t ↦ φ a t * φ b t) volume := (hL2 a).integrable_mul (hL2 b)
  have hadd := MeasureTheory.integral_add_compl hI hint
  rw [hortho a b] at hadd; linarith

/-- For an `L²(ℝ)`-orthonormal family `φ` and measurable `I`, `1 - overlapMatrix φ I` is
positive semidefinite. -/
theorem posSemidef_one_sub_overlapMatrix {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    {I : Set ℝ} (hI : MeasurableSet I) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) - overlapMatrix φ I).PosSemidef := by
  rw [one_sub_overlapMatrix_eq_compl hL2 hortho hI]
  exact posSemidef_overlapMatrix hL2 Iᶜ

/-- Every eigenvalue of `overlapMatrix φ I` for an `L²(ℝ)`-orthonormal family `φ` and measurable
`I` lies in `[0, 1]`. -/
theorem eigenvalues_overlapMatrix_mem_Icc {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    {I : Set ℝ} (hI : MeasurableSet I) (j : Fin N) :
    (isHermitian_overlapMatrix φ I).eigenvalues j ∈ Set.Icc (0 : ℝ) 1 := by
  set hH := isHermitian_overlapMatrix φ I
  refine ⟨(posSemidef_overlapMatrix hL2 I).eigenvalues_nonneg j, ?_⟩
  let u : Fin N → ℝ := ⇑(hH.eigenvectorBasis j)
  have hnorm : u ⬝ᵥ u = 1 := by
    have h1 := congrArg (· ^ 2) (hH.eigenvectorBasis.orthonormal.1 j)
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [u, dotProduct, sq] using h1
  have hu_eig : overlapMatrix φ I *ᵥ u = hH.eigenvalues j • u := hH.mulVec_eigenvectorBasis j
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (posSemidef_one_sub_overlapMatrix hL2 hortho hI)).2 u
  simp only [star_trivial, sub_mulVec, one_mulVec, hu_eig, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hnorm, mul_one] at hpsd
  linarith

/-! ### Exact mean and variance identities -/

private lemma trace_overlapMatrix_eq_integral_gramKernel {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume) (I : Set ℝ) :
    (overlapMatrix φ I).trace = ∫ t in I, gramKernel φ t t := by
  simp only [Matrix.trace, Matrix.diag_apply, overlapMatrix_apply, gramKernel_apply]
  exact (MeasureTheory.integral_finsetSum Finset.univ
    fun j _ ↦ ((hL2 j).integrable_mul (hL2 j)).integrableOn).symm

private lemma trace_overlapMatrix_mul_one_sub_eq_double_integral {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    {I : Set ℝ} (hI : MeasurableSet I) :
    (overlapMatrix φ I * (1 - overlapMatrix φ I)).trace =
      ∫ t in I, ∫ u in Iᶜ, gramKernel φ t u ^ 2 := by
  rw [one_sub_overlapMatrix_eq_compl hL2 hortho hI]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, overlapMatrix_apply,
    gramKernel_apply]
  have hi : ∀ (t : ℝ) (a b : Fin N),
      IntegrableOn (fun u ↦ (φ a t * φ b t) * (φ a u * φ b u)) Iᶜ volume :=
    fun _ a b ↦ (((hL2 a).integrable_mul (hL2 b)).integrableOn).const_mul _
  have ho : ∀ a b : Fin N,
      IntegrableOn (fun t ↦ (φ a t * φ b t) * ∫ u in Iᶜ, φ a u * φ b u) I volume :=
    fun a b ↦ (((hL2 a).integrable_mul (hL2 b)).integrableOn).mul_const _
  have hsq : ∀ t u : ℝ, (∑ j : Fin N, φ j t * φ j u) ^ 2 =
      ∑ a : Fin N, ∑ b : Fin N, (φ a t * φ b t) * (φ a u * φ b u) := fun _ _ ↦ by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsq]
  have hinner : ∀ t : ℝ,
      ∫ u in Iᶜ, ∑ a : Fin N, ∑ b : Fin N, (φ a t * φ b t) * (φ a u * φ b u) =
        ∑ a : Fin N, ∑ b : Fin N, (φ a t * φ b t) * ∫ u in Iᶜ, φ a u * φ b u := fun t ↦ by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hi t a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦ hi t a b]
    exact Finset.sum_congr rfl fun b _ ↦ MeasureTheory.integral_const_mul _ _
  simp_rw [hinner]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ ho a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦ ho a b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [MeasureTheory.integral_mul_const]; congr 2 with u; ring

private lemma trace_overlapMatrix_mul_one_sub_eq_sum_eigenvalues {N : ℕ}
    (φ : Fin N → ℝ → ℝ) (I : Set ℝ) :
    (overlapMatrix φ I * (1 - overlapMatrix φ I)).trace =
      ∑ j : Fin N, (isHermitian_overlapMatrix φ I).eigenvalues j *
        (1 - (isHermitian_overlapMatrix φ I).eigenvalues j) := by
  set hH := isHermitian_overlapMatrix φ I
  let U : Matrix (Fin N) (Fin N) ℝ := hH.eigenvectorUnitary
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal hH.eigenvalues
  have hspec : overlapMatrix φ I = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hUstar : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hA2 : overlapMatrix φ I * overlapMatrix φ I = U * (D * D) * star U := by
    calc overlapMatrix φ I * overlapMatrix φ I
        = U * D * (star U * U) * D * star U := by rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUstar, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htrA : (overlapMatrix φ I).trace = ∑ j : Fin N, hH.eigenvalues j := by
    simpa using hH.trace_eq_sum_eigenvalues
  have htrA2 : (overlapMatrix φ I * overlapMatrix φ I).trace =
      ∑ j : Fin N, hH.eigenvalues j ^ 2 := by
    rw [hA2, Matrix.trace_mul_cycle, hUstar, Matrix.one_mul]
    simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htrA, htrA2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Andréief / Fredholm determinant characteristic function -/

/-- **Andréief / Hough--Krishnapur--Peres--Virág characteristic function factorization**:
for every `s : ℝ`, the characteristic function of `detPointCount I` under `detProbMeasure φ`
factors as `∏ j : Fin N, (1 + (exp (i s) - 1) p_j)`, matching the sum of `N` independent
`Bernoulli(p_j)` random variables where `p_j` are the eigenvalues of `overlapMatrix φ I`. -/
theorem charFun_detPointCount_eq_prod_eigenvalues {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    {I : Set ℝ} (hI : MeasurableSet I) (s : ℝ) :
    ∫ x, Complex.exp (Complex.I * (s : ℂ) * (detPointCount I x : ℂ)) ∂(detProbMeasure φ) =
      ∏ j : Fin N, (1 + (Complex.exp (Complex.I * (s : ℂ)) - 1) *
        ((isHermitian_overlapMatrix φ I).eigenvalues j : ℂ)) := by
  let z : ℂ := Complex.exp (Complex.I * (s : ℂ)) - 1
  let w : ℝ → ℂ := fun u ↦ 1 + I.indicator (fun _ ↦ z) u
  have hwm : Measurable w := measurable_const.add (measurable_const.indicator hI)
  have hwb : ∀ u : ℝ, ‖w u‖ ≤ 1 + ‖z‖ := fun u ↦ by
    by_cases hu : u ∈ I
    · simp only [w, hu, Set.indicator_of_mem]; simpa using norm_add_le (1 : ℂ) z
    · simp [w, hu]
  have hexp_prod : ∀ x : Fin N → ℝ,
      Complex.exp (Complex.I * (s : ℂ) * (detPointCount I x : ℂ)) = ∏ r : Fin N, w (x r) :=
    fun x ↦ by
      have hcast : (detPointCount I x : ℂ) =
          ∑ r : Fin N, ((I.indicator (1 : ℝ → ℝ) (x r) : ℝ) : ℂ) := by
        exact_mod_cast detPointCount_eq_sum_indicator I x
      rw [hcast, Finset.mul_sum, Complex.exp_sum]
      exact Finset.prod_congr rfl fun r _ ↦ by by_cases hr : x r ∈ I <;> simp [w, z, hr]
  rw [integral_detProbMeasure hL2]
  have hperm : ∀ x : Fin N → ℝ,
      detDensity φ x • Complex.exp (Complex.I * (s : ℂ) * (detPointCount I x : ℂ)) =
        (((N.factorial : ℕ) : ℂ)⁻¹) *
          ∑ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
            (((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)) *
              ∏ r : Fin N, w (x r) * ((φ (p.1 r) (x r) : ℂ) * (φ (p.2 r) (x r) : ℂ)) := by
    intro x; rw [hexp_prod x, Complex.real_smul]
    have hdet_real : detDensity φ x = ((N.factorial : ℕ) : ℝ)⁻¹ *
        ∑ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
          (((Equiv.Perm.sign p.1 : ℤ) : ℝ) * ((Equiv.Perm.sign p.2 : ℤ) : ℝ)) *
            ∏ r : Fin N, (φ (p.1 r) (x r) * φ (p.2 r) (x r)) := by
      rw [detDensity_def]; congr 1; rw [← Matrix.det_transpose]
      simp only [sq, Matrix.det_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul,
        Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib]; ring
    have hdet : (detDensity φ x : ℂ) = (((N.factorial : ℕ) : ℂ)⁻¹) *
        ∑ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
          (((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)) *
            ∏ r : Fin N, ((φ (p.1 r) (x r) : ℂ) * (φ (p.2 r) (x r) : ℂ)) := by
      rw [hdet_real]; push_cast; rfl
    rw [hdet, mul_assoc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by ring)
  simp_rw [hperm]
  have hint_one : ∀ a b : Fin N,
      Integrable (fun u : ℝ ↦ w u * ((φ a u : ℂ) * (φ b u : ℂ))) volume := fun a b ↦ by
    have hreal : Integrable (fun u : ℝ ↦ φ a u * φ b u) volume := (hL2 a).integrable_mul (hL2 b)
    have h1 : Integrable (fun u : ℝ ↦ ((φ a u * φ b u : ℝ) : ℂ)) volume := hreal.ofReal
    simpa only [Complex.ofReal_mul] using h1.bdd_mul hwm.aestronglyMeasurable (ae_of_all _ hwb)
  have hint_prod : ∀ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
      Integrable (fun x : Fin N → ℝ ↦
        (((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)) *
          ∏ r : Fin N, w (x r) * ((φ (p.1 r) (x r) : ℂ) * (φ (p.2 r) (x r) : ℂ))) volume :=
    fun p ↦ by
      rw [show (volume : Measure (Fin N → ℝ)) = Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)
        from rfl]
      exact Integrable.const_mul
        (Integrable.fintype_prod_dep (μ := fun _ : Fin N ↦ (volume : Measure ℝ))
          fun r ↦ hint_one (p.1 r) (p.2 r)) _
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun p _ ↦ hint_prod p]
  let M : Matrix (Fin N) (Fin N) ℂ :=
    (1 : Matrix (Fin N) (Fin N) ℂ) + z • (overlapMatrix φ I).map Complex.ofRealHom
  have hentry : ∀ a b : Fin N,
      ∫ u : ℝ, w u * ((φ a u : ℂ) * (φ b u : ℂ)) = M a b := fun a b ↦ by
    dsimp only [M]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, overlapMatrix_apply, smul_eq_mul]
    have hreal : Integrable (fun u : ℝ ↦ φ a u * φ b u) volume := (hL2 a).integrable_mul (hL2 b)
    let f1 : ℝ → ℂ := fun u ↦ ((φ a u * φ b u : ℝ) : ℂ)
    let f2 : ℝ → ℂ := I.indicator fun u ↦ z * ((φ a u * φ b u : ℝ) : ℂ)
    have hf1 : Integrable f1 volume := hreal.ofReal
    have hf2 : Integrable f2 volume := (hreal.ofReal.const_mul z).indicator hI
    have hsplit : (fun u : ℝ ↦ w u * ((φ a u : ℂ) * (φ b u : ℂ))) = fun u ↦ f1 u + f2 u := by
      funext u; dsimp only [f1, f2]
      by_cases hu : u ∈ I <;> simp [w, hu, add_mul, Complex.ofReal_mul]
    rw [hsplit, MeasureTheory.integral_add hf1 hf2]
    dsimp only [f1, f2]
    rw [integral_complex_ofReal, hortho a b, MeasureTheory.integral_indicator hI,
      MeasureTheory.integral_const_mul, integral_complex_ofReal]
    by_cases hab : a = b <;> simp [hab]
  have hterm : ∀ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N),
      ∫ x : Fin N → ℝ, (((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)) *
        ∏ r : Fin N, w (x r) * ((φ (p.1 r) (x r) : ℂ) * (φ (p.2 r) (x r) : ℂ)) =
      (((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)) *
        ∏ r : Fin N, M (p.1 r) (p.2 r) := fun p ↦ by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun r u ↦ w u * ((φ (p.1 r) u : ℂ) * (φ (p.2 r) u : ℂ)))]
    simp_rw [hentry]
  simp_rw [hterm]; rw [Fintype.sum_prod_type]
  have hinner : ∀ σ : Equiv.Perm (Fin N),
      ∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ r : Fin N, M (σ r) (τ r) = M.det := fun σ ↦ by
    rw [← Equiv.sum_comp (Equiv.mulRight σ), ← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [show (Equiv.mulRight σ) π = π * σ from rfl]
    simp only [Equiv.Perm.mul_apply, map_mul, Units.val_mul, Int.cast_mul,
      Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [show (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ))) =
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
          ((Equiv.Perm.sign π : ℤ) : ℂ) by ring, hsign, one_mul]
    exact congrArg _ (Fintype.prod_equiv σ _ _ fun _ ↦ rfl)
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_mul]
  set hH := isHermitian_overlapMatrix φ I
  let Uℝ : Matrix (Fin N) (Fin N) ℝ := hH.eigenvectorUnitary
  let Uℂ : Matrix (Fin N) (Fin N) ℂ := Uℝ.map Complex.ofRealHom
  let Dℂ : Matrix (Fin N) (Fin N) ℂ := (Matrix.diagonal hH.eigenvalues).map Complex.ofRealHom
  have hspec : overlapMatrix φ I = Uℝ * Matrix.diagonal hH.eigenvalues * Uℝᵀ := by
    simpa [Uℝ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hU_mul' : Uℝ * Uℝᵀ = 1 := by
    simpa [Uℝ, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUC_tr : (Uℝᵀ).map Complex.ofRealHom = Uℂᵀ := by ext; rfl
  have hUC_mul' : Uℂ * Uℂᵀ = 1 := by
    rw [← hUC_tr, ← Matrix.map_mul, hU_mul', Matrix.map_one _ (map_zero _) (map_one _)]
  have hM_conj : M = Uℂ * (1 + z • Dℂ) * Uℂᵀ := by
    dsimp only [M]
    rw [hspec, Matrix.map_mul, Matrix.map_mul, hUC_tr, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hUC_mul', Matrix.mul_smul, Matrix.smul_mul]
  have hdet_U : Uℂ.det * Uℂᵀ.det = 1 := by rw [← Matrix.det_mul, hUC_mul', Matrix.det_one]
  calc M.det
      = (Uℂ.det * Uℂᵀ.det) * (1 + z • Dℂ).det := by
          rw [hM_conj]; simp only [Matrix.det_mul]; ring
    _ = (Matrix.diagonal fun j : Fin N ↦ 1 + z * (hH.eigenvalues j : ℂ)).det := by
          rw [hdet_U, one_mul]; congr 1; ext a b
          simp only [Dℂ, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
            Matrix.map_apply, Matrix.diagonal_apply, Complex.ofRealHom_eq_coe, smul_eq_mul]
          by_cases hab : a = b <;> simp [hab]
    _ = ∏ j : Fin N, (1 + z * (hH.eigenvalues j : ℂ)) := Matrix.det_diagonal

/-! ### Exact mean and variance identities -/

/-- Exact first-moment identity for `detPointCount`: the expected number of points in `I` under
`detProbMeasure φ` equals `∫_{t ∈ I} K(t, t) dt`. -/
theorem detPointCount_mean_eq_integral_gramKernel {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    {I : Set ℝ} (hI : MeasurableSet I) :
    ∫ x, (detPointCount I x : ℝ) ∂(detProbMeasure φ) = ∫ t in I, gramKernel φ t t := by
  let g1 : Fin 1 → ℝ → ℝ := fun _ ↦ I.indicator 1
  have hg1m : ∀ a : Fin 1, Measurable (g1 a) := fun _ ↦ measurable_const.indicator hI
  have hg1b : ∀ a : Fin 1, ∃ C, ∀ x, |g1 a x| ≤ C := fun _ ↦
    ⟨1, fun x ↦ by by_cases hx : x ∈ I <;> simp [g1, hx]⟩
  rw [integral_detProbMeasure hL2]
  have hlhs : (fun x : Fin N → ℝ ↦ detDensity φ x • (detPointCount I x : ℝ)) =
      fun x ↦ (∑ ι : Fin 1 ↪ Fin N, ∏ a : Fin 1, g1 a (x (ι a))) * detDensity φ x := by
    let e : (Fin 1 ↪ Fin N) ≃ Fin N :=
      ⟨fun f ↦ f 0, fun j ↦ ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩,
        fun f ↦ by ext r; rw [Fin.eq_zero r]; rfl, fun _ ↦ rfl⟩
    funext x
    rw [smul_eq_mul, mul_comm, detPointCount_eq_sum_indicator]
    exact congrArg (· * detDensity φ x) (Fintype.sum_equiv e _ _ fun f ↦ by simp [e, g1]).symm
  rw [hlhs, integral_sum_emb_mul_detDensity hL2 hortho hg1m hg1b]
  have hrhs : (fun y : Fin 1 → ℝ ↦ (∏ a : Fin 1, g1 a (y a)) *
      (gramKernelMatrix (gramKernel φ) y).det) =
      fun y ↦ ∏ a : Fin 1, I.indicator (fun t ↦ gramKernel φ t t) (y a) := by
    funext y
    simp only [Fin.prod_univ_one, Matrix.det_fin_one, gramKernelMatrix_apply, g1]
    by_cases hy : y 0 ∈ I <;> simp [hy]
  rw [hrhs, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun _ : Fin 1 ↦ I.indicator fun t ↦ gramKernel φ t t)]
  simp [MeasureTheory.integral_indicator hI]

/-- Spectral first-moment identity: `𝔼[detPointCount I] = ∑ j, p_j`, where `p_j` are the
eigenvalues of `overlapMatrix φ I`. -/
theorem detPointCount_mean_eq_sum_eigenvalues {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    {I : Set ℝ} (hI : MeasurableSet I) :
    ∫ x, (detPointCount I x : ℝ) ∂(detProbMeasure φ) =
      ∑ j : Fin N, (isHermitian_overlapMatrix φ I).eigenvalues j := by
  rw [detPointCount_mean_eq_integral_gramKernel hL2 hortho hI,
    ← trace_overlapMatrix_eq_integral_gramKernel hL2 I]
  simpa using (isHermitian_overlapMatrix φ I).trace_eq_sum_eigenvalues

/-- Spectral variance identity: `Var[detPointCount I] = ∑ j, p_j * (1 - p_j)`, where `p_j` are
the eigenvalues of `overlapMatrix φ I`. -/
theorem detPointCount_variance_eq_sum_eigenvalues {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    {I : Set ℝ} (hI : MeasurableSet I) :
    variance (fun x ↦ (detPointCount I x : ℝ)) (detProbMeasure φ) =
      ∑ j : Fin N, (isHermitian_overlapMatrix φ I).eigenvalues j *
        (1 - (isHermitian_overlapMatrix φ I).eigenvalues j) := by
  have _ : IsProbabilityMeasure (detProbMeasure φ) := isProbabilityMeasure_detProbMeasure hL2 hortho
  have hmem := memLp_detPointCount hL2 hortho hI
  rw [variance_eq_sub hmem, detPointCount_mean_eq_integral_gramKernel hL2 hortho hI]
  let g2 : Fin 2 → ℝ → ℝ := fun _ ↦ I.indicator 1
  have hg2m : ∀ a : Fin 2, Measurable (g2 a) := fun _ ↦ measurable_const.indicator hI
  have hg2_le : ∀ (a : Fin 2) (u : ℝ), |g2 a u| ≤ 1 := fun _ u ↦ by
    by_cases hu : u ∈ I <;> simp [g2, hu]
  have hpoint : ∀ x : Fin N → ℝ, (detPointCount I x : ℝ) ^ 2 =
      (detPointCount I x : ℝ) + ∑ ι : Fin 2 ↪ Fin N, ∏ a : Fin 2, g2 a (x (ι a)) := fun x ↦ by
    classical
    let e : (Fin 2 ↪ Fin N) ≃ {pq : Fin N × Fin N // pq.1 ≠ pq.2} :=
      ⟨fun f ↦ ⟨(f 0, f 1), f.injective.ne (by decide)⟩,
        fun pq ↦ ⟨![pq.1.1, pq.1.2], fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> simp_all [pq.2, pq.2.symm]⟩,
        fun f ↦ by ext r; fin_cases r <;> rfl, fun pq ↦ by ext <;> rfl⟩
    let F : Fin N × Fin N → ℝ := fun pq ↦
      I.indicator (1 : ℝ → ℝ) (x pq.1) * I.indicator (1 : ℝ → ℝ) (x pq.2)
    have hemb : (∑ ι : Fin 2 ↪ Fin N, ∏ a : Fin 2, g2 a (x (ι a))) =
        ∑ p : Fin N, ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p ≠ q),
          I.indicator (1 : ℝ → ℝ) (x p) * I.indicator (1 : ℝ → ℝ) (x q) := by
      rw [Fintype.sum_equiv e _ (fun pq ↦ F pq.1)
          (fun f ↦ by simp [e, F, g2, Fin.prod_univ_two]),
        ← Finset.sum_subtype (Finset.univ.filter fun pq : Fin N × Fin N ↦ pq.1 ≠ pq.2)
          (fun _ ↦ by simp),
        Finset.sum_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
    rw [hemb, detPointCount_eq_sum_indicator, sq, Finset.sum_mul]
    have hdiag : ∀ p : Fin N, I.indicator (1 : ℝ → ℝ) (x p) *
        (∑ q : Fin N, I.indicator (1 : ℝ → ℝ) (x q)) =
        I.indicator (1 : ℝ → ℝ) (x p) +
          ∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ p ≠ q),
            I.indicator (1 : ℝ → ℝ) (x p) * I.indicator (1 : ℝ → ℝ) (x q) := fun p ↦ by
      rw [Finset.mul_sum,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin N ↦ p = q)]
      rw [show Finset.univ.filter (fun q : Fin N ↦ p = q) = {p} by ext; simp [eq_comm],
        Finset.sum_singleton]
      by_cases hp : x p ∈ I <;> simp [hp]
    simp_rw [hdiag, Finset.sum_add_distrib]
  have hint_emb : Integrable
      (fun x : Fin N → ℝ ↦ ∑ ι : Fin 2 ↪ Fin N, ∏ a : Fin 2, g2 a (x (ι a)))
      (detProbMeasure φ) := by
    refine integrable_finsetSum Finset.univ fun ι _ ↦ ?_
    have hmeas : Measurable (fun x : Fin N → ℝ ↦ ∏ a : Fin 2, g2 a (x (ι a))) :=
      Finset.measurable_prod _ fun a _ ↦ (hg2m a).comp (measurable_pi_apply (ι a))
    exact (MemLp.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a _ ↦
        hg2_le a (x (ι a))).trans (by simp))).integrable one_le_two
  change (∫ x, (detPointCount I x : ℝ) ^ 2 ∂(detProbMeasure φ)) -
      (∫ t in I, gramKernel φ t t) ^ 2 = _
  rw [funext hpoint, MeasureTheory.integral_add (hmem.integrable one_le_two) hint_emb,
    detPointCount_mean_eq_integral_gramKernel hL2 hortho hI]
  have hemb_int : ∫ x, (∑ ι : Fin 2 ↪ Fin N, ∏ a : Fin 2, g2 a (x (ι a))) ∂(detProbMeasure φ) =
      (∫ t in I, gramKernel φ t t) ^ 2 -
        ((overlapMatrix φ I) * (overlapMatrix φ I)).trace := by
    rw [integral_detProbMeasure hL2,
      show (fun x : Fin N → ℝ ↦ detDensity φ x • ∑ ι : Fin 2 ↪ Fin N, ∏ a : Fin 2, g2 a (x (ι a))) =
        fun x ↦ (∑ ι : Fin 2 ↪ Fin N, ∏ a : Fin 2, g2 a (x (ι a))) * detDensity φ x
        by funext x; simp [mul_comm],
      integral_sum_emb_mul_detDensity hL2 hortho hg2m (fun a ↦ ⟨1, hg2_le a⟩)]
    have hdet2 : ∀ y : Fin 2 → ℝ,
        (∏ a : Fin 2, g2 a (y a)) * (gramKernelMatrix (gramKernel φ) y).det =
          (∏ a : Fin 2, I.indicator (fun t ↦ gramKernel φ t t) (y a)) -
          ∑ j : Fin N, ∑ k : Fin N,
            ∏ a : Fin 2, I.indicator (fun t ↦ φ j t * φ k t) (y a) := fun y ↦ by
      rw [Fin.prod_univ_two, Fin.prod_univ_two, Matrix.det_fin_two]
      simp only [gramKernelMatrix_apply, g2, Fin.prod_univ_two]
      rw [gramKernel_comm φ (y 1) (y 0)]
      have hKsq : gramKernel φ (y 0) (y 1) * gramKernel φ (y 0) (y 1) =
          ∑ j : Fin N, ∑ k : Fin N, (φ j (y 0) * φ k (y 0)) * (φ j (y 1) * φ k (y 1)) := by
        simp only [gramKernel_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      by_cases hy0 : y 0 ∈ I <;> by_cases hy1 : y 1 ∈ I <;> simp [hy0, hy1, hKsq]
    simp_rw [hdet2]
    have hvol2 : (volume : Measure (Fin 2 → ℝ)) =
        Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ) := rfl
    have hint1 : Integrable (fun y : Fin 2 → ℝ ↦
        ∏ a : Fin 2, I.indicator (fun t ↦ gramKernel φ t t) (y a)) volume := by
      rw [hvol2]
      refine Integrable.fintype_prod_dep (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ))
        (f := fun _ ↦ I.indicator fun s ↦ gramKernel φ s s) fun _ ↦ ?_
      rw [funext fun s ↦ gramKernel_apply φ s s]
      exact (integrable_finsetSum Finset.univ fun j _ ↦
        (hL2 j).integrable_mul (hL2 j)).indicator hI
    have hint2_term : ∀ j k : Fin N, Integrable (fun y : Fin 2 → ℝ ↦
        ∏ a : Fin 2, I.indicator (fun t ↦ φ j t * φ k t) (y a)) volume := fun j k ↦ by
      rw [hvol2]
      exact Integrable.fintype_prod_dep (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ))
        (f := fun _ ↦ I.indicator fun s ↦ φ j s * φ k s) fun _ ↦
          ((hL2 j).integrable_mul (hL2 k)).indicator hI
    rw [MeasureTheory.integral_sub hint1 (integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hint2_term j k)]
    congr 1
    · rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun _ : Fin 2 ↦ I.indicator (fun t ↦ gramKernel φ t t))]
      simp [MeasureTheory.integral_indicator hI, sq]
    · rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hint2_term j k]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, overlapMatrix_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint2_term j k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun _ : Fin 2 ↦ I.indicator (fun t ↦ φ j t * φ k t)),
        Fin.prod_univ_two, MeasureTheory.integral_indicator hI]
      congr 1; congr 1 with u; ring
  rw [hemb_int, ← trace_overlapMatrix_eq_integral_gramKernel hL2 I,
    ← trace_overlapMatrix_mul_one_sub_eq_sum_eigenvalues φ I,
    Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  ring

/-- Exact Costin--Lebowitz / Soshnikov variance identity: the variance of `detPointCount I` under
`detProbMeasure φ` equals `∫_{t ∈ I} ∫_{u ∈ Iᶜ} K(t, u)² du dt`. -/
theorem detPointCount_variance_eq_double_integral {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    {I : Set ℝ} (hI : MeasurableSet I) :
    variance (fun x ↦ (detPointCount I x : ℝ)) (detProbMeasure φ) =
      ∫ t in I, ∫ u in Iᶜ, gramKernel φ t u ^ 2 := by
  rw [detPointCount_variance_eq_sum_eigenvalues hL2 hortho hI,
    ← trace_overlapMatrix_mul_one_sub_eq_sum_eigenvalues φ I,
    trace_overlapMatrix_mul_one_sub_eq_double_integral hL2 hortho hI]

/-! ### Independent Bernoulli cumulant Taylor bound and Lévy CLT -/

private lemma hasDerivAt_exp_I_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I x := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
  simpa only [Function.comp_def, mul_comm] using
    HasDerivAt.comp x (Complex.hasDerivAt_exp (Complex.I * (x : ℂ))) h1

private lemma norm_exp_I_mul_sub_one_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ≤ |u| := by
  have hnorm : ∀ x : ℝ, ‖Complex.I * Complex.exp (Complex.I * (x : ℂ))‖ ≤ 1 := fun x ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hasDerivAt_exp_I_mul x).hasDerivWithinAt) (fun x _ ↦ hnorm x)
    (Set.mem_univ 0) (Set.mem_univ u)

private lemma norm_bernoulliTerm_le {p u : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hu : |u| ≤ 1 / 4) :
    ‖(Complex.exp (Complex.I * (u : ℂ)) - 1) * (p : ℂ)‖ ≤ 1 / 4 := by
  calc ‖(Complex.exp (Complex.I * (u : ℂ)) - 1) * (p : ℂ)‖
      = ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ * |p| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |u| * 1 := by
          gcongr
          · exact norm_exp_I_mul_sub_one_le u
          · rw [abs_of_nonneg hp.1]; exact hp.2
    _ ≤ 1 / 4 := by linarith

private lemma bernoulliFactor_mem_slitPlane {p u : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hu : |u| ≤ 1 / 4) :
    1 + (Complex.exp (Complex.I * (u : ℂ)) - 1) * (p : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one ((norm_bernoulliTerm_le hp hu).trans_lt (by norm_num))

private lemma three_quarters_le_norm_bernoulliFactor {p u : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hu : |u| ≤ 1 / 4) :
    (3 / 4 : ℝ) ≤ ‖1 + (Complex.exp (Complex.I * (u : ℂ)) - 1) * (p : ℂ)‖ := by
  have hsmall := norm_bernoulliTerm_le hp hu
  have htri : (1 : ℝ) ≤ ‖1 + (Complex.exp (Complex.I * (u : ℂ)) - 1) * (p : ℂ)‖ +
      ‖(Complex.exp (Complex.I * (u : ℂ)) - 1) * (p : ℂ)‖ := by
    simpa using norm_sub_le (1 + (Complex.exp (Complex.I * (u : ℂ)) - 1) * (p : ℂ))
      ((Complex.exp (Complex.I * (u : ℂ)) - 1) * (p : ℂ))
  linarith

/-- **Elementary Bernoulli cumulant Taylor bound**: for `p ∈ [0, 1]` and `|u| ≤ 1 / 4`,
`‖log(1 + (e^{iu} - 1) p) - (i u p - (u² / 2) p (1 - p))‖ ≤ |u|³ * p * (1 - p)`.
Crucially, the cubic remainder carries the exact variance factor `p * (1 - p)`. -/
theorem norm_bernoulliCumulant_sub_quad_le {p u : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hu : |u| ≤ 1 / 4) :
    ‖Complex.log (1 + (Complex.exp (Complex.I * (u : ℂ)) - 1) * (p : ℂ)) -
        (Complex.I * (u : ℂ) * (p : ℂ) -
          ((u : ℂ) ^ 2 / 2) * (p : ℂ) * (1 - (p : ℂ)))‖ ≤
      |u| ^ 3 * p * (1 - p) := by
  let S : Set ℝ := Set.Icc (-(1 / 4 : ℝ)) (1 / 4)
  have huS : u ∈ S := abs_le.mp hu
  have h0S : (0 : ℝ) ∈ S := ⟨by norm_num, by norm_num⟩
  have hS_sub : Set.uIcc 0 u ⊆ S := fun t ht ↦ by
    rcases le_total 0 u with hu0 | hu0
    · rw [Set.uIcc_of_le hu0] at ht; exact ⟨by linarith [ht.1, h0S.1], ht.2.trans huS.2⟩
    · rw [Set.uIcc_of_ge hu0] at ht; exact ⟨huS.1.trans ht.1, by linarith [ht.2, h0S.2]⟩
  let q : ℂ := (p : ℂ) * (1 - (p : ℂ))
  have hq_nonneg : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hq_norm : ‖q‖ = p * (1 - p) := by
    rw [show q = ((p * (1 - p) : ℝ) : ℂ) by dsimp [q]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hq_nonneg]
  let W : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ)) - 1
  let D : ℝ → ℂ := fun x ↦ 1 + W x * (p : ℂ)
  let g : ℝ → ℂ := fun x ↦ Complex.I * W x + (x : ℂ) + (p : ℂ) * (x : ℂ) * W x
  let g' : ℝ → ℂ := fun x ↦
    ((p : ℂ) - 1) * W x + Complex.I * (p : ℂ) * (x : ℂ) * Complex.exp (Complex.I * (x : ℂ))
  let R : ℝ → ℂ := fun x ↦
    Complex.log (D x) -
      (Complex.I * (x : ℂ) * (p : ℂ) - ((x : ℂ) ^ 2 / 2) * (p : ℂ) * (1 - (p : ℂ)))
  let R₁ : ℝ → ℂ := fun x ↦ q * g x * (D x)⁻¹
  have hW_deriv : ∀ x : ℝ, HasDerivAt W (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x :=
    fun x ↦ (hasDerivAt_exp_I_mul x).sub_const 1
  have hD_deriv : ∀ x : ℝ,
      HasDerivAt D ((p : ℂ) * Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := fun x ↦ by
    convert ((hW_deriv x).mul_const (p : ℂ)).const_add 1 using 1; ring
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have h1 := (hW_deriv x).const_mul Complex.I
    have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    convert (h1.add h2).add ((h2.const_mul (p : ℂ)).mul (hW_deriv x)) using 1
    dsimp only [g', W]
    calc ((p : ℂ) - 1) * (Complex.exp (Complex.I * (x : ℂ)) - 1) +
            Complex.I * (p : ℂ) * (x : ℂ) * Complex.exp (Complex.I * (x : ℂ))
        = (Complex.I * Complex.I) * Complex.exp (Complex.I * (x : ℂ)) + 1 +
            ((p : ℂ) * 1 * (Complex.exp (Complex.I * (x : ℂ)) - 1) +
              (p : ℂ) * (x : ℂ) * (Complex.I * Complex.exp (Complex.I * (x : ℂ)))) := by
            rw [Complex.I_mul_I]; ring
      _ = _ := by ring
  have hg'_norm : ∀ x : ℝ, ‖g' x‖ ≤ |x| := fun x ↦ by
    have h1 : ‖((p : ℂ) - 1) * W x‖ ≤ (1 - p) * |x| := by
      have hp1 : ‖(p : ℂ) - 1‖ = 1 - p := by
        rw [show ((p : ℂ) - 1) = ((p - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hp.2])]; ring
      rw [norm_mul, hp1]
      exact mul_le_mul_of_nonneg_left (norm_exp_I_mul_sub_one_le x) (sub_nonneg.mpr hp.2)
    have h2 : ‖Complex.I * (p : ℂ) * (x : ℂ) * Complex.exp (Complex.I * (x : ℂ))‖ = p * |x| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hp.1, Complex.norm_real, Real.norm_eq_abs,
        mul_comm Complex.I (x : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    calc ‖g' x‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ (1 - p) * |x| + p * |x| := by rw [h2]; linarith
      _ = |x| := by ring
  have hg_norm : ∀ x : ℝ, ‖g x‖ ≤ x ^ 2 / 2 := fun x ↦ by
    have hcont : Continuous g' := by dsimp only [g', W]; fun_prop
    have hftc : ∫ t in (0 : ℝ)..x, g' t = g x - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
        (hcont.intervalIntegrable 0 x)
    rw [show g 0 = 0 by simp [g, W], sub_zero] at hftc; rw [← hftc]
    rcases le_total 0 x with hx0 | hx0
    · calc ‖∫ t in (0 : ℝ)..x, g' t‖
          ≤ ∫ t in (0 : ℝ)..x, t :=
              intervalIntegral.norm_integral_le_of_norm_le hx0
                (Eventually.of_forall fun t ht ↦ by simpa [abs_of_pos ht.1] using hg'_norm t)
                (continuous_id.intervalIntegrable 0 x)
        _ = x ^ 2 / 2 := by rw [integral_id]; ring
    · rw [intervalIntegral.integral_symm, norm_neg]
      calc ‖∫ t in x..(0 : ℝ), g' t‖
          ≤ ∫ t in x..(0 : ℝ), (-1 : ℝ) * t :=
              intervalIntegral.norm_integral_le_of_norm_le hx0
                (Eventually.of_forall fun t ht ↦ by
                  have hle := hg'_norm t; rw [abs_of_nonpos ht.2] at hle; linarith)
                ((continuous_const.mul continuous_id).intervalIntegrable x 0)
        _ = x ^ 2 / 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hR_deriv : ∀ x ∈ S, HasDerivAt R (R₁ x) x := fun x hx ↦ by
    have hx_abs : |x| ≤ 1 / 4 := abs_le.mpr ⟨hx.1, hx.2⟩
    have hDx : D x ≠ 0 := Complex.slitPlane_ne_zero (bernoulliFactor_mem_slitPlane hp hx_abs)
    have hlog : HasDerivAt (fun t : ℝ ↦ Complex.log (D t))
        ((D x)⁻¹ * ((p : ℂ) * Complex.I * Complex.exp (Complex.I * (x : ℂ)))) x := by
      simpa only [Function.comp_def] using
        HasDerivAt.comp x (Complex.hasDerivAt_log (bernoulliFactor_mem_slitPlane hp hx_abs))
          (hD_deriv x)
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) * (p : ℂ))
        (Complex.I * (p : ℂ)) x := by
      simpa [mul_assoc] using
        (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).mul_const (p : ℂ)
    have hquad : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) ^ 2 / 2) * (p : ℂ) * (1 - (p : ℂ)))
        ((x : ℂ) * q) x := by
      have hsq' : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
        simpa [Complex.ofReal_pow] using (hasDerivAt_pow 2 x).ofReal_comp
      convert ((hsq'.div_const 2).mul_const (p : ℂ)).mul_const (1 - (p : ℂ)) using 1
      dsimp only [q]; ring
    convert hlog.sub (hlin.sub hquad) using 1
    have hexp_eq : Complex.exp (Complex.I * (x : ℂ)) = W x + 1 := by dsimp [W]; ring
    dsimp only [R₁, g, q]
    refine mul_right_cancel₀ hDx ?_
    calc (((p : ℂ) * (1 - (p : ℂ))) *
            (Complex.I * W x + (x : ℂ) + (p : ℂ) * (x : ℂ) * W x) * (D x)⁻¹) * D x
        = ((p : ℂ) * (1 - (p : ℂ))) *
            (Complex.I * W x + (x : ℂ) + (p : ℂ) * (x : ℂ) * W x) := by
            rw [mul_assoc, inv_mul_cancel₀ hDx, mul_one]
      _ = ((p : ℂ) * Complex.I * Complex.exp (Complex.I * (x : ℂ))) -
            (Complex.I * (p : ℂ) - (x : ℂ) * ((p : ℂ) * (1 - (p : ℂ)))) * D x := by
            rw [show D x = 1 + W x * (p : ℂ) from rfl, hexp_eq]; ring
      _ = ((D x)⁻¹ * D x) * ((p : ℂ) * Complex.I * Complex.exp (Complex.I * (x : ℂ))) -
            (Complex.I * (p : ℂ) - (x : ℂ) * ((p : ℂ) * (1 - (p : ℂ)))) * D x := by
            rw [inv_mul_cancel₀ hDx, one_mul]
      _ = ((D x)⁻¹ * ((p : ℂ) * Complex.I * Complex.exp (Complex.I * (x : ℂ))) -
            (Complex.I * (p : ℂ) - (x : ℂ) * ((p : ℂ) * (1 - (p : ℂ))))) * D x := by ring
  have hR₁_le : ∀ x ∈ S, ‖R₁ x‖ ≤ ((2 / 3) * (p * (1 - p))) * x ^ 2 := fun x hx ↦ by
    have hD_lb := three_quarters_le_norm_bernoulliFactor hp (abs_le.mpr ⟨hx.1, hx.2⟩)
    have hinv : ‖(D x)⁻¹‖ ≤ 4 / 3 := by
      rw [norm_inv]
      exact (inv_anti₀ (by norm_num) hD_lb).trans_eq (by norm_num)
    dsimp only [R₁]; rw [norm_mul, norm_mul, hq_norm]
    calc (p * (1 - p)) * ‖g x‖ * ‖(D x)⁻¹‖
        ≤ (p * (1 - p)) * (x ^ 2 / 2) * (4 / 3) := by gcongr; exact hg_norm x
      _ = ((2 / 3) * (p * (1 - p))) * x ^ 2 := by ring
  have hcontR₁ : ContinuousOn R₁ S := by
    refine ContinuousOn.mul (Continuous.continuousOn (by dsimp only [g, W]; fun_prop)) ?_
    exact ContinuousOn.inv₀ (Continuous.continuousOn (by dsimp only [D, W]; fun_prop)) fun x hx ↦
      Complex.slitPlane_ne_zero (bernoulliFactor_mem_slitPlane hp (abs_le.mpr ⟨hx.1, hx.2⟩))
  have hftcR : ∫ t in (0 : ℝ)..u, R₁ t = R u - R 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hR_deriv t (hS_sub ht)) ((hcontR₁.mono hS_sub).intervalIntegrable)
  rw [show R 0 = 0 by simp [R, D, W], sub_zero] at hftcR
  change ‖R u‖ ≤ |u| ^ 3 * p * (1 - p); rw [← hftcR]
  have h29 : (2 / 9) * (p * (1 - p)) * |u| ^ 3 ≤ |u| ^ 3 * p * (1 - p) := by
    have : 0 ≤ |u| ^ 3 * (p * (1 - p)) := mul_nonneg (pow_nonneg (abs_nonneg u) 3) hq_nonneg
    linarith
  rcases le_total 0 u with hu0 | hu0
  · refine le_trans ?_ h29
    calc ‖∫ t in (0 : ℝ)..u, R₁ t‖
        ≤ ∫ t in (0 : ℝ)..u, ((2 / 3) * (p * (1 - p))) * t ^ 2 :=
            intervalIntegral.norm_integral_le_of_norm_le hu0
              (Eventually.of_forall fun t ht ↦
                hR₁_le t (hS_sub (by rw [Set.uIcc_of_le hu0]; exact Set.Ioc_subset_Icc_self ht)))
              ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 u)
      _ = (2 / 9) * (p * (1 - p)) * |u| ^ 3 := by
            rw [intervalIntegral.integral_const_mul, integral_pow, abs_of_nonneg hu0]; ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine le_trans ?_ h29
    calc ‖∫ t in u..(0 : ℝ), R₁ t‖
        ≤ ∫ t in u..(0 : ℝ), ((2 / 3) * (p * (1 - p))) * t ^ 2 :=
            intervalIntegral.norm_integral_le_of_norm_le hu0
              (Eventually.of_forall fun t ht ↦
                hR₁_le t (hS_sub (by rw [Set.uIcc_of_ge hu0]; exact Set.Ioc_subset_Icc_self ht)))
              ((continuous_const.mul (continuous_pow 2)).intervalIntegrable u 0)
      _ = (2 / 9) * (p * (1 - p)) * |u| ^ 3 := by
            rw [intervalIntegral.integral_const_mul, integral_pow, abs_of_nonpos hu0]; ring

/-- Pointwise convergence of the characteristic function of the centered and variance-normalized
determinantal counting statistic `(detPointCount (I n) - μ_n) / √(σ_n²)` to the standard Gaussian
characteristic function `t ↦ exp(-t² / 2)` whenever `σ_n² → +∞`. -/
theorem tendsto_charFun_detPointCount_gaussianReal {N : ℕ → ℕ} {φ : ∀ n, Fin (N n) → ℝ → ℝ}
    (hL2 : ∀ n j, MemLp (φ n j) 2 volume)
    (hortho : ∀ n j k, ∫ x, φ n j x * φ n k x = if j = k then 1 else 0)
    {I : ℕ → Set ℝ} (hI : ∀ n, MeasurableSet (I n))
    (hv : Tendsto (fun n ↦ ∫ s in I n, ∫ u in (I n)ᶜ, gramKernel (φ n) s u ^ 2) atTop atTop)
    (t : ℝ) :
    Tendsto
      (fun n ↦ charFun ((detProbMeasure (φ n)).map fun x ↦
        ((detPointCount (I n) x : ℝ) - ∫ s in I n, gramKernel (φ n) s s) /
          Real.sqrt (∫ s in I n, ∫ u in (I n)ᶜ, gramKernel (φ n) s u ^ 2)) t)
      atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  let μ : ℕ → ℝ := fun n ↦ ∫ s in I n, gramKernel (φ n) s s
  let v : ℕ → ℝ := fun n ↦ ∫ s in I n, ∫ u in (I n)ᶜ, gramKernel (φ n) s u ^ 2
  let Z : ∀ n, (Fin (N n) → ℝ) → ℝ :=
    fun n x ↦ ((detPointCount (I n) x : ℝ) - μ n) / Real.sqrt (v n)
  have hZ_meas : ∀ n, Measurable (Z n) := fun n ↦
    ((measurable_from_nat.comp (measurable_detPointCount (hI n))).sub measurable_const).div
      measurable_const
  by_cases ht0 : t = 0
  · subst ht0
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have _ : IsProbabilityMeasure (detProbMeasure (φ n)) :=
      isProbabilityMeasure_detProbMeasure (hL2 n) (hortho n)
    simp
  have hsqrt_top : Tendsto (fun n ↦ Real.sqrt (v n)) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro B
    filter_upwards [hv.eventually_ge_atTop (max B 0 ^ 2)] with n hn
    exact (le_max_left B 0).trans ((Real.sqrt_sq (le_max_right B 0)).symm.le.trans
      (Real.sqrt_le_sqrt hn))
  have hu_zero : Tendsto (fun n ↦ t / Real.sqrt (v n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have hsmall : ∀ᶠ n in atTop, |t / Real.sqrt (v n)| ≤ 1 / 4 := by
    filter_upwards [hu_zero.eventually
      (Icc_mem_nhds (by norm_num : -(1 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4))] with n hn
    exact abs_le.mpr hn
  let err : ℕ → ℂ := fun n ↦
    ∑ j : Fin (N n),
      (Complex.log (1 + (Complex.exp (Complex.I * ((t / Real.sqrt (v n) : ℝ) : ℂ)) - 1) *
          ((isHermitian_overlapMatrix (φ n) (I n)).eigenvalues j : ℂ)) -
        (Complex.I * ((t / Real.sqrt (v n) : ℝ) : ℂ) *
            ((isHermitian_overlapMatrix (φ n) (I n)).eigenvalues j : ℂ) -
          (((t / Real.sqrt (v n) : ℝ) : ℂ) ^ 2 / 2) *
            ((isHermitian_overlapMatrix (φ n) (I n)).eigenvalues j : ℂ) *
            (1 - ((isHermitian_overlapMatrix (φ n) (I n)).eigenvalues j : ℂ))))
  have herr_zero : Tendsto err atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun n ↦ |t| ^ 3 / Real.sqrt (v n)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop hsqrt_top)
    filter_upwards [hv.eventually_gt_atTop 0, hsmall] with n hvn hu_le
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    set p := (isHermitian_overlapMatrix (φ n) (I n)).eigenvalues
    have hp := eigenvalues_overlapMatrix_mem_Icc (hL2 n) (hortho n) (hI n)
    have hv_sum : v n = ∑ j : Fin (N n), p j * (1 - p j) := by
      dsimp only [v]
      rw [← detPointCount_variance_eq_double_integral (hL2 n) (hortho n) (hI n),
        detPointCount_variance_eq_sum_eigenvalues (hL2 n) (hortho n) (hI n)]
    have hvn' : 0 < v n := hvn
    have hsqrt_pos : 0 < Real.sqrt (v n) := Real.sqrt_pos.mpr hvn'
    calc ‖err n‖
        ≤ ∑ j : Fin (N n), |t / Real.sqrt (v n)| ^ 3 * p j * (1 - p j) :=
          (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ norm_bernoulliCumulant_sub_quad_le (hp j) hu_le)
      _ = |t / Real.sqrt (v n)| ^ 3 * ∑ j : Fin (N n), p j * (1 - p j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = |t| ^ 3 / Real.sqrt (v n) := by
          rw [← hv_sum, abs_div, abs_of_pos hsqrt_pos, div_pow, pow_succ (Real.sqrt (v n)) 2,
            Real.sq_sqrt hvn'.le]
          field_simp [hvn'.ne', hsqrt_pos.ne']
  rw [show charFun (gaussianReal 0 1) t = Complex.exp (-((t : ℂ) ^ 2 / 2)) by
    rw [charFun_gaussianReal]; simp]
  have hsum_lim : Tendsto (fun n ↦ -((t : ℂ) ^ 2 / 2) + err n) atTop
      (𝓝 (-((t : ℂ) ^ 2 / 2))) := by
    have h := (tendsto_const_nhds (x := -((t : ℂ) ^ 2 / 2))).add herr_zero
    rwa [add_zero] at h
  refine ((Complex.continuous_exp.tendsto (-((t : ℂ) ^ 2 / 2))).comp hsum_lim).congr' ?_
  filter_upwards [hv.eventually_gt_atTop 0, hsmall] with n hvn hu_le
  set u : ℝ := t / Real.sqrt (v n)
  set p := (isHermitian_overlapMatrix (φ n) (I n)).eigenvalues
  have hp := eigenvalues_overlapMatrix_mem_Icc (hL2 n) (hortho n) (hI n)
  have hvn' : 0 < v n := hvn
  have hsqrt_ne : Real.sqrt (v n) ≠ 0 := (Real.sqrt_pos.mpr hvn').ne'
  have hμ_sum : μ n = ∑ j : Fin (N n), p j := by
    dsimp only [μ]
    rw [← detPointCount_mean_eq_integral_gramKernel (hL2 n) (hortho n) (hI n),
      detPointCount_mean_eq_sum_eigenvalues (hL2 n) (hortho n) (hI n)]
  have hv_sum : v n = ∑ j : Fin (N n), p j * (1 - p j) := by
    dsimp only [v]
    rw [← detPointCount_variance_eq_double_integral (hL2 n) (hortho n) (hI n),
      detPointCount_variance_eq_sum_eigenvalues (hL2 n) (hortho n) (hI n)]
  have hcf_map : charFun ((detProbMeasure (φ n)).map (Z n)) t =
      Complex.exp (-(Complex.I * (u : ℂ) * (μ n : ℂ))) *
        ∫ x, Complex.exp (Complex.I * (u : ℂ) * (detPointCount (I n) x : ℂ))
          ∂(detProbMeasure (φ n)) := by
    rw [charFun_apply_real,
      integral_map (hZ_meas n).aemeasurable (by fun_prop), ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [← Complex.exp_add]; congr 1; dsimp only [Z, u]; push_cast
    have hsc : (Real.sqrt (v n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_ne
    field_simp [hsc]; ring
  rw [hcf_map, charFun_detPointCount_eq_prod_eigenvalues (hL2 n) (hortho n) (hI n) u]
  have hprod_exp : (∏ j : Fin (N n),
        (1 + (Complex.exp (Complex.I * (u : ℂ)) - 1) * (p j : ℂ))) =
      Complex.exp (∑ j : Fin (N n),
        Complex.log (1 + (Complex.exp (Complex.I * (u : ℂ)) - 1) * (p j : ℂ))) := by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦
      (Complex.exp_log (Complex.slitPlane_ne_zero
        (bernoulliFactor_mem_slitPlane (hp j) hu_le))).symm
  rw [hprod_exp, ← Complex.exp_add]
  refine congr_arg Complex.exp ?_
  have hu2_v : (u : ℂ) ^ 2 * (v n : ℂ) = (t : ℂ) ^ 2 := by
    exact_mod_cast (show u ^ 2 * v n = t ^ 2 by
      dsimp only [u]; rw [div_pow, Real.sq_sqrt hvn'.le, div_mul_cancel₀ _ hvn'.ne'])
  have herr_expand : err n =
      (∑ j : Fin (N n),
        Complex.log (1 + (Complex.exp (Complex.I * (u : ℂ)) - 1) * (p j : ℂ))) -
        Complex.I * (u : ℂ) * (μ n : ℂ) + ((t : ℂ) ^ 2 / 2) := by
    dsimp only [err]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hsum1 : ∑ j : Fin (N n), Complex.I * (u : ℂ) * (p j : ℂ) =
        Complex.I * (u : ℂ) * (μ n : ℂ) := by
      rw [hμ_sum, Complex.ofReal_sum, Finset.mul_sum]
    have hsum2 : ∑ j : Fin (N n), ((u : ℂ) ^ 2 / 2) * (p j : ℂ) * (1 - (p j : ℂ)) =
        (t : ℂ) ^ 2 / 2 := by
      have hvC : (v n : ℂ) = ∑ j : Fin (N n), (p j : ℂ) * (1 - (p j : ℂ)) := by
        rw [hv_sum]; push_cast; rfl
      calc ∑ j : Fin (N n), ((u : ℂ) ^ 2 / 2) * (p j : ℂ) * (1 - (p j : ℂ))
          = ((u : ℂ) ^ 2 / 2) * ∑ j : Fin (N n), (p j : ℂ) * (1 - (p j : ℂ)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ((u : ℂ) ^ 2 * (v n : ℂ)) / 2 := by rw [← hvC]; ring
        _ = (t : ℂ) ^ 2 / 2 := by rw [hu2_v]
    rw [hsum1, hsum2]; ring
  change -((t : ℂ) ^ 2 / 2) + err n = _
  rw [herr_expand]; ring

/-- **Costin--Lebowitz / Soshnikov Central Limit Theorem (weak convergence of laws)**:
for any sequence of finite-rank determinantal point processes `detProbMeasure (φ n)` and measurable
sets `I n` whose counting variance `σ_n² = ∫_{I n} ∫_{(I n)ᶜ} K_n(s, u)² du ds` tends to `+∞`,
the law of `(detPointCount (I n) - μ_n) / √(σ_n²)` converges weakly in `ProbabilityMeasure ℝ`
to the standard Gaussian law `gaussianReal 0 1`. -/
theorem tendsto_law_detPointCount_gaussianReal {N : ℕ → ℕ} {φ : ∀ n, Fin (N n) → ℝ → ℝ}
    (hL2 : ∀ n j, MemLp (φ n j) 2 volume)
    (hortho : ∀ n j k, ∫ x, φ n j x * φ n k x = if j = k then 1 else 0)
    {I : ℕ → Set ℝ} (hI : ∀ n, MeasurableSet (I n))
    (hv : Tendsto (fun n ↦ ∫ s in I n, ∫ u in (I n)ᶜ, gramKernel (φ n) s u ^ 2) atTop atTop) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨(detProbMeasure (φ n)).map fun x ↦
          ((detPointCount (I n) x : ℝ) - ∫ s in I n, gramKernel (φ n) s s) /
            Real.sqrt (∫ s in I n, ∫ u in (I n)ᶜ, gramKernel (φ n) s u ^ 2), by
        have _ : IsProbabilityMeasure (detProbMeasure (φ n)) :=
          isProbabilityMeasure_detProbMeasure (hL2 n) (hortho n)
        infer_instance⟩)
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  simpa only [ProbabilityMeasure.coe_mk] using
    tendsto_charFun_detPointCount_gaussianReal hL2 hortho hI hv t

/-- **Costin--Lebowitz / Soshnikov Central Limit Theorem (CDF form)**:
whenever `σ_n² = ∫_{I n} ∫_{(I n)ᶜ} K_n(s, u)² du ds → +∞`, for every `t : ℝ`,
`ℙ_n((detPointCount (I n) - μ_n) / √(σ_n²) ≤ t) → Φ(t) = (gaussianReal 0 1).real (Set.Iic t)`. -/
theorem tendsto_cdf_detPointCount_gaussianReal {N : ℕ → ℕ} {φ : ∀ n, Fin (N n) → ℝ → ℝ}
    (hL2 : ∀ n j, MemLp (φ n j) 2 volume)
    (hortho : ∀ n j k, ∫ x, φ n j x * φ n k x = if j = k then 1 else 0)
    {I : ℕ → Set ℝ} (hI : ∀ n, MeasurableSet (I n))
    (hv : Tendsto (fun n ↦ ∫ s in I n, ∫ u in (I n)ᶜ, gramKernel (φ n) s u ^ 2) atTop atTop)
    (t : ℝ) :
    Tendsto
      (fun n ↦ (detProbMeasure (φ n)).real
        {x | ((detPointCount (I n) x : ℝ) - ∫ s in I n, gramKernel (φ n) s s) /
          Real.sqrt (∫ s in I n, ∫ u in (I n)ᶜ, gramKernel (φ n) s u ^ 2) ≤ t})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic t))) := by
  have hlaw := tendsto_law_detPointCount_gaussianReal hL2 hortho hI hv
  have hnull : (gaussianReal 0 1) (frontier (Set.Iic t)) = 0 := by
    have _ : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_mono_null (frontier_Iic_subset t) (measure_singleton t)
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlaw hnull
  refine ((ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic t))).comp
    hport).congr fun n ↦ ?_
  have hZ_meas : Measurable (fun x : Fin (N n) → ℝ ↦
      ((detPointCount (I n) x : ℝ) - ∫ s in I n, gramKernel (φ n) s s) /
        Real.sqrt (∫ s in I n, ∫ u in (I n)ᶜ, gramKernel (φ n) s u ^ 2)) :=
    ((measurable_from_nat.comp (measurable_detPointCount (hI n))).sub measurable_const).div
      measurable_const
  dsimp only [Function.comp_def, ProbabilityMeasure.coe_mk]
  rw [← measureReal_def, map_measureReal_apply hZ_meas measurableSet_Iic]; rfl

/-- **Costin--Lebowitz / Soshnikov Central Limit Theorem (upper-tail form)**:
whenever `σ_n² = ∫_{I n} ∫_{(I n)ᶜ} K_n(s, u)² du ds → +∞`, for every `t : ℝ`,
`ℙ_n(t ≤ (detPointCount (I n) - μ_n) / √(σ_n²)) → (gaussianReal 0 1).real (Set.Ici t)`. -/
theorem tendsto_tail_detPointCount_gaussianReal {N : ℕ → ℕ} {φ : ∀ n, Fin (N n) → ℝ → ℝ}
    (hL2 : ∀ n j, MemLp (φ n j) 2 volume)
    (hortho : ∀ n j k, ∫ x, φ n j x * φ n k x = if j = k then 1 else 0)
    {I : ℕ → Set ℝ} (hI : ∀ n, MeasurableSet (I n))
    (hv : Tendsto (fun n ↦ ∫ s in I n, ∫ u in (I n)ᶜ, gramKernel (φ n) s u ^ 2) atTop atTop)
    (t : ℝ) :
    Tendsto
      (fun n ↦ (detProbMeasure (φ n)).real
        {x | t ≤ ((detPointCount (I n) x : ℝ) - ∫ s in I n, gramKernel (φ n) s s) /
          Real.sqrt (∫ s in I n, ∫ u in (I n)ᶜ, gramKernel (φ n) s u ^ 2)})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Ici t))) := by
  have hlaw := tendsto_law_detPointCount_gaussianReal hL2 hortho hI hv
  have hnull : (gaussianReal 0 1) (frontier (Set.Ici t)) = 0 := by
    have _ : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [frontier_Ici]; exact measure_singleton t
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlaw hnull
  refine ((ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Ici t))).comp
    hport).congr fun n ↦ ?_
  have hZ_meas : Measurable (fun x : Fin (N n) → ℝ ↦
      ((detPointCount (I n) x : ℝ) - ∫ s in I n, gramKernel (φ n) s s) /
        Real.sqrt (∫ s in I n, ∫ u in (I n)ᶜ, gramKernel (φ n) s u ^ 2)) :=
    ((measurable_from_nat.comp (measurable_detPointCount (hI n))).sub measurable_const).div
      measurable_const
  dsimp only [Function.comp_def, ProbabilityMeasure.coe_mk]
  rw [← measureReal_def, map_measureReal_apply hZ_meas measurableSet_Ici]; rfl

/-! ### Slutsky affine perturbation helpers for Gaussian CDF and tail limits -/

private lemma tendsto_gaussianReal_Iic_sub (t : ℝ) :
    Tendsto (fun k : ℕ ↦ (gaussianReal 0 1).real (Set.Iic (t - 1 / ((k : ℝ) + 1))))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic t))) := by
  have _ : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  let A : ℕ → Set ℝ := fun k ↦ Set.Iic (t - 1 / ((k : ℝ) + 1))
  have hmono : Monotone A := fun _ _ hij _ hx ↦ hx.trans (sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)) t)
  have hunion : (⋃ k : ℕ, A k) = Set.Iio t := by
    ext x; simp only [A, Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
    refine ⟨fun ⟨k, hk⟩ ↦ lt_of_le_of_lt hk (sub_lt_self t (by positivity)), fun hxt ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (t - x))
    have hlt : 1 / ((k : ℝ) + 1) < t - x := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(div_lt_iff₀ (sub_pos.mpr hxt)).mp hk]
    exact ⟨k, by linarith⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := gaussianReal 0 1) hmono
  rw [hunion, measure_congr (Iio_ae_eq_Iic' (measure_singleton t))] at hlim
  exact (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic t))).comp hlim

private lemma tendsto_gaussianReal_Iic_add (t : ℝ) :
    Tendsto (fun k : ℕ ↦ (gaussianReal 0 1).real (Set.Iic (t + 1 / ((k : ℝ) + 1))))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic t))) := by
  let B : ℕ → Set ℝ := fun k ↦ Set.Iic (t + 1 / ((k : ℝ) + 1))
  have hanti : Antitone B := fun _ _ hij _ hx ↦ hx.trans (add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)) _)
  have hinter : (⋂ k : ℕ, B k) = Set.Iic t := by
    ext x; simp only [B, Set.mem_iInter, Set.mem_Iic]
    refine ⟨fun hx ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
      fun hxt _ ↦ hxt.trans (le_add_of_nonneg_right (by positivity))⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    exact (hx k).trans (add_le_add_right ((one_div_le hε (by positivity)).mp (by linarith)) _)
  have hlim := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1)
    (fun _ ↦ measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hlim
  exact (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic t))).comp hlim

/-- **Slutsky affine perturbation lemma for Gaussian CDF convergence**:
if `(X n - μ n) / σ n` converges in CDF to `gaussianReal 0 1`, and `(a n, b n)` are asymptotic
centering and scaling parameters satisfying `0 < b n` eventually, `(μ n - a n) / b n → 0`, and
`σ n / b n → 1`, then `(X n - a n) / b n` also converges in CDF to `gaussianReal 0 1`. -/
theorem tendsto_cdf_of_tendsto_gaussian_affine_perturb
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {μ σ a b : ℕ → ℝ}
    (hcdf : ∀ s : ℝ, Tendsto (fun n ↦ (P n).real {ω | (X n ω - μ n) / σ n ≤ s})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic s))))
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hshift : Tendsto (fun n ↦ (μ n - a n) / b n) atTop (𝓝 0))
    (hscale : Tendsto (fun n ↦ σ n / b n) atTop (𝓝 1)) (t : ℝ) :
    Tendsto (fun n ↦ (P n).real {ω | (X n ω - a n) / b n ≤ t})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic t))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp (tendsto_gaussianReal_Iic_sub t) (ε / 2) (half_pos hε)
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp (tendsto_gaussianReal_Iic_add t) (ε / 2) (half_pos hε)
  let k := max k₁ k₂
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hsub_close : |(gaussianReal 0 1).real (Set.Iic (t - δ)) -
      (gaussianReal 0 1).real (Set.Iic t)| < ε / 2 := by
    simpa [Real.dist_eq, δ] using hk₁ k (le_max_left k₁ k₂)
  have hadd_close : |(gaussianReal 0 1).real (Set.Iic (t + δ)) -
      (gaussianReal 0 1).real (Set.Iic t)| < ε / 2 := by
    simpa [Real.dist_eq, δ] using hk₂ k (le_max_right k₁ k₂)
  have hσ_pos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [hb, hscale.eventually (lt_mem_nhds zero_lt_one)] with n hbn hrat
    exact (div_pos_iff_of_pos_right hbn).mp hrat
  let c : ℕ → ℝ := fun n ↦ (σ n / b n)⁻¹ * (t - (μ n - a n) / b n)
  have hc_lim : Tendsto c atTop (𝓝 t) := by
    simpa [c] using (hscale.inv₀ one_ne_zero).mul (tendsto_const_nhds.sub hshift)
  have hc_in : ∀ᶠ n in atTop, t - δ ≤ c n ∧ c n ≤ t + δ :=
    hc_lim.eventually (Icc_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ))
  have hlow_ev : ∀ᶠ n in atTop, (gaussianReal 0 1).real (Set.Iic t) - ε <
      (P n).real {ω | (X n ω - μ n) / σ n ≤ t - δ} :=
    (hcdf (t - δ)).eventually (lt_mem_nhds (by linarith [(abs_lt.mp hsub_close).1]))
  have hhigh_ev : ∀ᶠ n in atTop, (P n).real {ω | (X n ω - μ n) / σ n ≤ t + δ} <
      (gaussianReal 0 1).real (Set.Iic t) + ε :=
    (hcdf (t + δ)).eventually (gt_mem_nhds (by linarith [(abs_lt.mp hadd_close).2]))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hb.and (hσ_pos.and (hc_in.and (hlow_ev.and hhigh_ev))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rcases hN₀ n hn with ⟨hbn, hσn, ⟨hc1, hc2⟩, hlo, hhi⟩
  have hsub1 : {ω | (X n ω - μ n) / σ n ≤ t - δ} ⊆ {ω | (X n ω - a n) / b n ≤ t} := by
    intro ω (hω : (X n ω - μ n) / σ n ≤ t - δ); change (X n ω - a n) / b n ≤ t
    have hmul := mul_le_mul_of_nonneg_right (hω.trans hc1) (div_pos hσn hbn).le
    rw [show (X n ω - μ n) / σ n * (σ n / b n) = (X n ω - μ n) / b n by
          field_simp [hσn.ne', hbn.ne'],
        show c n * (σ n / b n) = t - (μ n - a n) / b n by
          dsimp only [c]; rw [mul_right_comm, inv_mul_cancel₀ (div_pos hσn hbn).ne', one_mul]]
      at hmul
    linarith [show (X n ω - a n) / b n = (X n ω - μ n) / b n + (μ n - a n) / b n by ring]
  have hsub2 : {ω | (X n ω - a n) / b n ≤ t} ⊆ {ω | (X n ω - μ n) / σ n ≤ t + δ} := by
    intro ω (hω : (X n ω - a n) / b n ≤ t); change (X n ω - μ n) / σ n ≤ t + δ
    have h1 : (X n ω - μ n) / b n ≤ t - (μ n - a n) / b n := by
      linarith [show (X n ω - μ n) / b n = (X n ω - a n) / b n - (μ n - a n) / b n by ring]
    have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (div_pos hσn hbn).le)
    rw [show (X n ω - μ n) / b n * (σ n / b n)⁻¹ = (X n ω - μ n) / σ n by
          field_simp [hσn.ne', hbn.ne'],
        show (t - (μ n - a n) / b n) * (σ n / b n)⁻¹ = c n by dsimp only [c]; ring] at hmul
    exact hmul.trans hc2
  have hm1 := measureReal_mono (μ := P n) hsub1
  have hm2 := measureReal_mono (μ := P n) hsub2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Slutsky affine perturbation lemma for Gaussian upper-tail convergence**:
if `(X n - μ n) / σ n` converges in upper tail to `gaussianReal 0 1`, and `(a n, b n)` satisfy
`0 < b n` eventually, `(μ n - a n) / b n → 0`, and `σ n / b n → 1`, then `(X n - a n) / b n`
also converges in upper tail to `gaussianReal 0 1`. -/
theorem tendsto_tail_of_tendsto_gaussian_affine_perturb
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ} {μ σ a b : ℕ → ℝ}
    (htail : ∀ s : ℝ, Tendsto (fun n ↦ (P n).real {ω | s ≤ (X n ω - μ n) / σ n})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Ici s))))
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hshift : Tendsto (fun n ↦ (μ n - a n) / b n) atTop (𝓝 0))
    (hscale : Tendsto (fun n ↦ σ n / b n) atTop (𝓝 1)) (t : ℝ) :
    Tendsto (fun n ↦ (P n).real {ω | t ≤ (X n ω - a n) / b n})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Ici t))) := by
  have hsymm : ∀ s : ℝ, (gaussianReal 0 1).real (Set.Iic s) =
      (gaussianReal 0 1).real (Set.Ici (-s)) := fun s ↦ by
    have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic s = Set.Ici (-s) := by ext x; simp
    rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Iic, hneg]
  have hcdf_neg : ∀ s : ℝ, Tendsto (fun n ↦ (P n).real {ω | ((-X n ω) - (-μ n)) / σ n ≤ s})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) := fun s ↦ by
    rw [hsymm s]; refine (htail (-s)).congr fun n ↦ ?_
    congr 1; ext ω; change -s ≤ (X n ω - μ n) / σ n ↔ ((-X n ω) - (-μ n)) / σ n ≤ s
    rw [show ((-X n ω) - (-μ n)) / σ n = -((X n ω - μ n) / σ n) by ring, neg_le]
  have hshift_neg : Tendsto (fun n ↦ ((-μ n) - (-a n)) / b n) atTop (𝓝 0) := by
    have hneg0 : Tendsto (fun n ↦ -((μ n - a n) / b n)) atTop (𝓝 0) := by simpa using hshift.neg
    exact hneg0.congr fun n ↦ by ring
  have hres := tendsto_cdf_of_tendsto_gaussian_affine_perturb hcdf_neg hb hshift_neg hscale (-t)
  rw [hsymm (-t), neg_neg] at hres
  refine hres.congr fun n ↦ ?_
  congr 1; ext ω; change ((-X n ω) - (-a n)) / b n ≤ -t ↔ t ≤ (X n ω - a n) / b n
  rw [show ((-X n ω) - (-a n)) / b n = -((X n ω - a n) / b n) by ring, neg_le_neg_iff]

end ProbabilityTheory
