module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.Probability.Density

/-!
# Orthogonal Series Projection Estimators, Sobolev Ellipsoids, and Linear Shrinkage

This module develops Čencov orthogonal series projection density estimators, exact finite-sample
Parseval bias-variance decompositions of Mean Integrated Squared Error (MISE) on arbitrary measure
spaces, Sobolev ellipsoid truncation bounds and minimax-optimal polynomial rates, and modulated
diagonal linear shrinkage estimators with exact coordinatewise oracle weights.

## Main declarations

- `MeasureTheory.empiricalFourierCoeff`, `MeasureTheory.projectionEstimator`,
  `MeasureTheory.IsL2OrthonormalOn`: empirical Fourier coefficients
  $|\kappa|^{-1} \sum_{i \in \kappa} \varphi_j(x_i)$, Čencov orthogonal series projection
  estimator, and $L^2(\mu)$ orthonormality.
- `MeasureTheory.integral_projectionEstimator_sub_sq`,
  `MeasureTheory.integral_projectionEstimator_mise`,
  `MeasureTheory.integral_projectionEstimator_mise_le_of_ellipsoid`,
  `MeasureTheory.integral_projectionEstimator_mise_le_rpow_of_sobolev`: Parseval MISE identities,
  Sobolev ellipsoid truncation bound, and minimax polynomial rate.
- `MeasureTheory.modulatedProjectionEstimator`, `MeasureTheory.oracleShrinkageWeight`,
  `MeasureTheory.oracleShrinkage_quadratic_completion`,
  `MeasureTheory.integral_projectionEstimator_mise_sub_oracle`: modulated linear shrinkage
  estimator, oracle shrinkage weight, quadratic completion, and strict MISE improvement.
-/

@[expose] public section

noncomputable section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

/-! ### Empirical Fourier Coefficients, Čencov Projection Estimator, and $L^2$ Orthonormality -/

section Definitions

variable {α ι κ κ' : Type*}

/-- The empirical generalized Fourier coefficient of a sample `x : κ → α` along basis function
`φ j : α → ℝ`, defined by `(|κ| : ℝ)⁻¹ * ∑ i, φ j (x i)`. -/
def empiricalFourierCoeff [Fintype κ] (φ : ι → α → ℝ) (x : κ → α) (j : ι) : ℝ :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, φ j (x i)

/-- Unfolding lemma for `empiricalFourierCoeff`. -/
theorem empiricalFourierCoeff_def [Fintype κ] (φ : ι → α → ℝ) (x : κ → α) :
    empiricalFourierCoeff φ x = fun j ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, φ j (x i) := rfl

/-- Pointwise evaluation of `empiricalFourierCoeff`. -/
@[simp, grind =]
theorem empiricalFourierCoeff_apply [Fintype κ] (φ : ι → α → ℝ) (x : κ → α) (j : ι) :
    empiricalFourierCoeff φ x j = ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, φ j (x i) := rfl

/-- Reindexing the sample by an equivalence preserves every empirical generalized Fourier
coefficient. -/
theorem empiricalFourierCoeff_comp_equiv [Fintype κ] [Fintype κ']
    (e : κ' ≃ κ) (φ : ι → α → ℝ) (x : κ → α) (j : ι) :
    empiricalFourierCoeff φ (x ∘ e) j = empiricalFourierCoeff φ x j := by
  simp only [empiricalFourierCoeff_apply, Function.comp_apply, Fintype.card_congr e]
  exact congrArg (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ·) (e.sum_comp (fun i ↦ φ j (x i)))

/-- For a nonempty finite sample and strongly measurable `φ j`, `empiricalFourierCoeff φ x j`
equals the integral of `φ j` against `TauCeti.Probability.empiricalMeasureOfFintype x`. -/
theorem empiricalFourierCoeff_eq_integral_empiricalMeasureOfFintype [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] {φ : ι → α → ℝ} (x : κ → α) {j : ι}
    (hφ : StronglyMeasurable (φ j)) :
    empiricalFourierCoeff φ x j =
      ∫ y, φ j y ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hφ, smul_eq_mul,
    empiricalFourierCoeff_apply]

/-- Čencov's orthogonal series projection estimator over a finite model index set `S : Finset ι`,
defined by `∑ j ∈ S, empiricalFourierCoeff φ x j * φ j y`. -/
def projectionEstimator [Fintype κ] (φ : ι → α → ℝ) (S : Finset ι) (x : κ → α) (y : α) : ℝ :=
  ∑ j ∈ S, empiricalFourierCoeff φ x j * φ j y

/-- Unfolding lemma for `projectionEstimator`. -/
theorem projectionEstimator_def [Fintype κ] (φ : ι → α → ℝ) (S : Finset ι) (x : κ → α) :
    projectionEstimator φ S x = fun y ↦ ∑ j ∈ S, empiricalFourierCoeff φ x j * φ j y := rfl

/-- Pointwise evaluation of `projectionEstimator`. -/
@[simp, grind =] theorem projectionEstimator_apply [Fintype κ]
    (φ : ι → α → ℝ) (S : Finset ι) (x : κ → α) (y : α) :
    projectionEstimator φ S x y = ∑ j ∈ S, empiricalFourierCoeff φ x j * φ j y := rfl

/-- Over the empty model index set, `projectionEstimator` evaluates to $0$. -/
@[simp] theorem projectionEstimator_empty [Fintype κ] (φ : ι → α → ℝ) (x : κ → α) (y : α) :
    projectionEstimator φ ∅ x y = 0 := by simp only [projectionEstimator, Finset.sum_empty]

/-- Predicate that `(φ j)_{j ∈ S}` is a finite orthonormal family in $L^2(\mu)$: each `φ j` lies in
$L^2(\mu)$, has unit squared $L^2(\mu)$ integral, and distinct indices in `S` are orthogonal in
$L^2(\mu)$. -/
def IsL2OrthonormalOn [MeasurableSpace α] (φ : ι → α → ℝ) (S : Finset ι) (μ : Measure α) : Prop :=
  (∀ j ∈ S, MemLp (φ j) 2 μ) ∧
    (∀ j ∈ S, ∫ y, φ j y ^ 2 ∂μ = 1) ∧
    ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∫ y, φ j y * φ k y ∂μ = 0

/-- Unfolding lemma for `IsL2OrthonormalOn`. -/
theorem isL2OrthonormalOn_def [MeasurableSpace α]
    (φ : ι → α → ℝ) (S : Finset ι) (μ : Measure α) :
    IsL2OrthonormalOn φ S μ =
      ((∀ j ∈ S, MemLp (φ j) 2 μ) ∧
        (∀ j ∈ S, ∫ y, φ j y ^ 2 ∂μ = 1) ∧
        ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∫ y, φ j y * φ k y ∂μ = 0) := rfl

/-- Characterization of `IsL2OrthonormalOn`. -/
@[simp, grind =]
theorem isL2OrthonormalOn_iff [MeasurableSpace α]
    {φ : ι → α → ℝ} {S : Finset ι} {μ : Measure α} :
    IsL2OrthonormalOn φ S μ ↔
      (∀ j ∈ S, MemLp (φ j) 2 μ) ∧
        (∀ j ∈ S, ∫ y, φ j y ^ 2 ∂μ = 1) ∧
        ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∫ y, φ j y * φ k y ∂μ = 0 := Iff.rfl

/-- Every member of an `IsL2OrthonormalOn` family belongs to $L^2(\mu)$. -/
theorem IsL2OrthonormalOn.memLp [MeasurableSpace α]
    {φ : ι → α → ℝ} {S : Finset ι} {μ : Measure α}
    (h : IsL2OrthonormalOn φ S μ) {j : ι} (hj : j ∈ S) : MemLp (φ j) 2 μ := h.1 j hj

/-- Every member of an `IsL2OrthonormalOn` family has unit squared $L^2(\mu)$ integral. -/
theorem IsL2OrthonormalOn.integral_sq [MeasurableSpace α]
    {φ : ι → α → ℝ} {S : Finset ι} {μ : Measure α}
    (h : IsL2OrthonormalOn φ S μ) {j : ι} (hj : j ∈ S) : ∫ y, φ j y ^ 2 ∂μ = 1 := h.2.1 j hj

/-- Distinct members of an `IsL2OrthonormalOn` family are orthogonal in $L^2(\mu)$. -/
theorem IsL2OrthonormalOn.integral_mul_of_ne [MeasurableSpace α]
    {φ : ι → α → ℝ} {S : Finset ι} {μ : Measure α}
    (h : IsL2OrthonormalOn φ S μ) {j k : ι} (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k) :
    ∫ y, φ j y * φ k y ∂μ = 0 := h.2.2 j hj k hk hjk

private def twoIntervalStep : Bool → ℝ → ℝ
  | false => (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ 1)
  | true => (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ 1)

private lemma memLp_unitIoc_real (a : ℝ) :
    MemLp ((Set.Ioc a (a + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ))) 2 (volume : Measure ℝ) :=
  memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
    (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))

private lemma integral_sq_unitIoc_real (a : ℝ) :
    ∫ y, ((Set.Ioc a (a + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ)) y) ^ 2 ∂(volume : Measure ℝ) = 1 := by
  have hsq : (fun y : ℝ ↦ ((Set.Ioc a (a + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ)) y) ^ 2) =
      (Set.Ioc a (a + 1)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y; by_cases hy : y ∈ Set.Ioc a (a + 1) <;> simp [hy]
  rw [hsq, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_Ioc]
  norm_num

/-- Non-vacuity witness: on `(ℝ, volume)` there exists a two-element family indexed by `Bool`
satisfying `IsL2OrthonormalOn` on `Finset.univ`. -/
theorem exists_isL2OrthonormalOn_real :
    ∃ φ : Bool → ℝ → ℝ, IsL2OrthonormalOn φ Finset.univ (volume : Measure ℝ) := by
  refine ⟨twoIntervalStep, ?_, ?_, ?_⟩
  · rintro (_ | _) _
    · simpa [twoIntervalStep] using memLp_unitIoc_real 0
    · simpa [twoIntervalStep, show (1 : ℝ) + 1 = 2 by norm_num] using memLp_unitIoc_real 1
  · rintro (_ | _) _
    · simpa [twoIntervalStep] using integral_sq_unitIoc_real 0
    · simpa [twoIntervalStep, show (1 : ℝ) + 1 = 2 by norm_num] using integral_sq_unitIoc_real 1
  · have hdisj : ∀ y : ℝ,
        (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) y *
          (Set.Ioc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) y = 0 := fun y ↦ by
      by_cases hy : y ∈ Set.Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hy, Set.indicator_of_notMem (fun h ↦ by linarith [hy.2, h.1]),
          mul_zero]
      · rw [Set.indicator_of_notMem hy, zero_mul]
    rintro (_ | _) _ (_ | _) _ hbc
    · exact absurd rfl hbc
    · simp_rw [twoIntervalStep, hdisj, integral_zero]
    · simp_rw [twoIntervalStep, mul_comm, hdisj, integral_zero]
    · exact absurd rfl hbc

/-- Non-tautology witness: on `(ℝ, volume)` there exists a unit-norm $L^2$ family indexed by `Bool`
that fails `IsL2OrthonormalOn` on `Finset.univ` due to non-orthogonality. -/
theorem exists_not_isL2OrthonormalOn_real :
    ∃ φ : Bool → ℝ → ℝ,
      (∀ b : Bool, MemLp (φ b) 2 (volume : Measure ℝ)) ∧
        (∀ b : Bool, ∫ y, φ b y ^ 2 ∂(volume : Measure ℝ) = 1) ∧
        ¬ IsL2OrthonormalOn φ Finset.univ (volume : Measure ℝ) := by
  let ψ : ℝ → ℝ := (Set.Ioc (0 : ℝ) (0 + 1)).indicator (fun _ ↦ 1)
  refine ⟨fun _ ↦ ψ, fun _ ↦ memLp_unitIoc_real 0, fun _ ↦ integral_sq_unitIoc_real 0,
    fun horth ↦ ?_⟩
  have hzero := horth.integral_mul_of_ne (Finset.mem_univ false) (Finset.mem_univ true)
    Bool.false_ne_true
  rw [show (fun y : ℝ ↦ ψ y * ψ y) = fun y ↦ ψ y ^ 2 by ext y; ring,
    integral_sq_unitIoc_real 0] at hzero
  norm_num at hzero

end Definitions

/-! ### Exact Parseval Bias-Variance Decomposition of Mean Integrated Squared Error -/

section ParsevalHelpers

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma memLp_linearComb_of_isL2OrthonormalOn
    {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ) (c : ι → ℝ) :
    MemLp (fun y ↦ ∑ j ∈ S, c j * φ j y) 2 μ :=
  memLp_finsetSum S (fun j hj ↦ (horth.memLp hj).const_mul (c j))

private lemma integral_linearComb_sq_of_isL2OrthonormalOn
    {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ) (c : ι → ℝ) :
    ∫ y, (∑ j ∈ S, c j * φ j y) ^ 2 ∂μ = ∑ j ∈ S, c j ^ 2 := by
  simp_rw [show ∀ y, (∑ j ∈ S, c j * φ j y) ^ 2 =
      ∑ j ∈ S, ∑ k ∈ S, c j * c k * (φ j y * φ k y) from fun y ↦ by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  have hint_jk : ∀ j ∈ S, ∀ k ∈ S,
      Integrable (fun y ↦ c j * c k * (φ j y * φ k y)) μ := fun j hj k hk ↦
    ((horth.memLp hj).integrable_mul (horth.memLp hk)).const_mul (c j * c k)
  rw [integral_finsetSum S (fun j hj ↦ integrable_finsetSum S (fun k hk ↦ hint_jk j hj k hk))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum S (fun k hk ↦ hint_jk j hj k hk)]
  classical
  rw [Finset.sum_eq_single j]
  · rw [integral_const_mul, show (fun y ↦ φ j y * φ j y) = fun y ↦ φ j y ^ 2 by ext y; ring,
      horth.integral_sq hj]; ring
  · intro k hk hkj; rw [integral_const_mul, horth.integral_mul_of_ne hj hk hkj.symm, mul_zero]
  · exact fun hjS ↦ absurd hj hjS

private lemma integral_residual_mul_basis_eq_zero
    {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf : MemLp f 2 μ) {k : ι} (hk : k ∈ S) :
    ∫ y, (f y - ∑ j ∈ S, (∫ z, f z * φ j z ∂μ) * φ j y) * φ k y ∂μ = 0 := by
  let θ : ι → ℝ := fun j ↦ ∫ z, f z * φ j z ∂μ
  have hint_fφ : Integrable (fun y ↦ f y * φ k y) μ := hf.integrable_mul (horth.memLp hk)
  have hint_j : ∀ j ∈ S, Integrable (fun y ↦ θ j * (φ j y * φ k y)) μ := fun j hj ↦
    ((horth.memLp hj).integrable_mul (horth.memLp hk)).const_mul (θ j)
  have hexpand : (fun y ↦ (f y - ∑ j ∈ S, θ j * φ j y) * φ k y) =
      (fun y ↦ f y * φ k y - ∑ j ∈ S, θ j * (φ j y * φ k y)) := by
    ext y; rw [sub_mul, Finset.sum_mul]
    exact congrArg (f y * φ k y - ·)
      (Finset.sum_congr rfl fun j _ ↦ mul_assoc (θ j) (φ j y) (φ k y))
  change ∫ y, (f y - ∑ j ∈ S, θ j * φ j y) * φ k y ∂μ = 0
  rw [hexpand, integral_sub hint_fφ (integrable_finsetSum S hint_j), integral_finsetSum S hint_j]
  classical
  rw [Finset.sum_eq_single k]
  · rw [integral_const_mul, show (fun y ↦ φ k y * φ k y) = fun y ↦ φ k y ^ 2 by ext y; ring,
      horth.integral_sq hk, mul_one, sub_self]
  · intro j hj hjk; rw [integral_const_mul, horth.integral_mul_of_ne hj hk hjk, mul_zero]
  · exact fun hkS ↦ absurd hk hkS

private lemma integral_residual_mul_linearComb_eq_zero
    {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf : MemLp f 2 μ) (c : ι → ℝ) :
    ∫ y, (f y - ∑ j ∈ S, (∫ z, f z * φ j z ∂μ) * φ j y) * (∑ k ∈ S, c k * φ k y) ∂μ = 0 := by
  let r : α → ℝ := fun y ↦ f y - ∑ j ∈ S, (∫ z, f z * φ j z ∂μ) * φ j y
  have hr_lp : MemLp r 2 μ :=
    hf.sub (memLp_linearComb_of_isL2OrthonormalOn horth (fun j ↦ ∫ z, f z * φ j z ∂μ))
  have hint_k : ∀ k ∈ S, Integrable (fun y ↦ c k * (r y * φ k y)) μ := fun k hk ↦ by
    have hmul : Integrable (fun y ↦ r y * φ k y) μ := hr_lp.integrable_mul (horth.memLp hk)
    exact hmul.const_mul (c k)
  change ∫ y, r y * (∑ k ∈ S, c k * φ k y) ∂μ = 0
  simp_rw [show ∀ y, r y * (∑ k ∈ S, c k * φ k y) = ∑ k ∈ S, c k * (r y * φ k y) from fun y ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  rw [integral_finsetSum S hint_k]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [integral_const_mul, integral_residual_mul_basis_eq_zero horth hf hk, mul_zero]

private lemma integral_linearComb_sub_sq_of_isL2OrthonormalOn
    {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf : MemLp f 2 μ) (c : ι → ℝ) :
    ∫ y, ((∑ j ∈ S, c j * φ j y) - f y) ^ 2 ∂μ =
      (∫ y, (f y - ∑ j ∈ S, (∫ z, f z * φ j z ∂μ) * φ j y) ^ 2 ∂μ) +
        ∑ j ∈ S, (c j - ∫ y, f y * φ j y ∂μ) ^ 2 := by
  let θ : ι → ℝ := fun j ↦ ∫ z, f z * φ j z ∂μ
  let r : α → ℝ := fun y ↦ f y - ∑ j ∈ S, θ j * φ j y
  let d : α → ℝ := fun y ↦ ∑ j ∈ S, (c j - θ j) * φ j y
  have hr_lp : MemLp r 2 μ := hf.sub (memLp_linearComb_of_isL2OrthonormalOn horth θ)
  have hd_lp : MemLp d 2 μ := memLp_linearComb_of_isL2OrthonormalOn horth (fun j ↦ c j - θ j)
  have hpt : ∀ y, ((∑ j ∈ S, c j * φ j y) - f y) ^ 2 =
      (r y ^ 2 + d y ^ 2) - 2 * (r y * d y) := fun y ↦ by
    have hsub : ∑ j ∈ S, (c j - θ j) * φ j y =
        (∑ j ∈ S, c j * φ j y) - ∑ j ∈ S, θ j * φ j y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ sub_mul (c j) (θ j) (φ j y)
    rw [show (∑ j ∈ S, c j * φ j y) - f y = d y - r y by simp only [d, r]; linarith]; ring
  simp_rw [hpt]
  have hint_r2 : Integrable (fun y ↦ r y ^ 2) μ := hr_lp.integrable_sq
  have hint_d2 : Integrable (fun y ↦ d y ^ 2) μ := hd_lp.integrable_sq
  have hint_r2d2 : Integrable (fun y ↦ r y ^ 2 + d y ^ 2) μ := hint_r2.add hint_d2
  have hint_rd : Integrable (fun y ↦ 2 * (r y * d y)) μ := by
    have hmul : Integrable (fun y ↦ r y * d y) μ := hr_lp.integrable_mul hd_lp
    exact hmul.const_mul 2
  rw [integral_sub hint_r2d2 hint_rd, integral_add hint_r2 hint_d2, integral_const_mul,
    integral_residual_mul_linearComb_eq_zero horth hf (fun j ↦ c j - θ j),
    integral_linearComb_sq_of_isL2OrthonormalOn horth (fun j ↦ c j - θ j)]
  ring

end ParsevalHelpers

section ParsevalIdentity

variable {α Ω ι κ : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

private lemma memLp_comp_of_map_withDensity
    {μ : Measure α} {P : Measure Ω} {f : α → ℝ} {ψ : α → ℝ} {X : Ω → α}
    (hX : AEMeasurable X P)
    (hmap : P.map X = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hψQ : MemLp ψ 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))) :
    MemLp (fun ω ↦ ψ (X ω)) 2 P := by
  have hψ_asm : AEStronglyMeasurable ψ (P.map X) := by rw [hmap]; exact hψQ.aestronglyMeasurable
  exact (memLp_map_measure_iff hψ_asm hX).mp (hmap ▸ hψQ)

private lemma integral_comp_of_map_withDensity
    {μ : Measure α} {P : Measure Ω} {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {ψ : α → ℝ} {X : Ω → α} (hX : AEMeasurable X P)
    (hmap : P.map X = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hψQ : MemLp ψ 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))) :
    ∫ ω, ψ (X ω) ∂P = ∫ y, f y * ψ y ∂μ := by
  have hψ_asm : AEStronglyMeasurable ψ (P.map X) := by rw [hmap]; exact hψQ.aestronglyMeasurable
  rw [← integral_map hX hψ_asm, hmap,
    TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn]
  simp_rw [smul_eq_mul]

/-- Under a probability space `(Ω, P)` and observations `X : κ → Ω → α` each having marginal law
`μ.withDensity (fun y ↦ ENNReal.ofReal (f y))`, if `φ j ∈ L^2(Q)` then the empirical Fourier
coefficient `ω ↦ empiricalFourierCoeff φ (fun i ↦ X i ω) j` belongs to $L^2(P)$. -/
theorem memLp_empiricalFourierCoeff [Fintype κ]
    {μ : Measure α} {P : Measure Ω} {f : α → ℝ} {φ : ι → α → ℝ} {X : κ → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    {j : ι} (hφQ : MemLp (φ j) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))) :
    MemLp (fun ω ↦ empiricalFourierCoeff φ (fun i ↦ X i ω) j) 2 P :=
  (memLp_finsetSum Finset.univ
    (fun i _ ↦ memLp_comp_of_map_withDensity (hX i) (hmap i) hφQ)).const_mul _

/-- Under a nonempty finite sample of identically distributed observations from
`Q = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))`, each empirical Fourier coefficient is an
unbiased estimator of `∫ y, f y * φ j y ∂μ`. -/
theorem integral_empiricalFourierCoeff [Fintype κ] [Nonempty κ]
    {μ : Measure α} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {φ : ι → α → ℝ} {X : κ → Ω → α} (hX : ∀ i, AEMeasurable (X i) P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    {j : ι} (hφQ : MemLp (φ j) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))) :
    ∫ ω, empiricalFourierCoeff φ (fun i ↦ X i ω) j ∂P = ∫ y, f y * φ j y ∂μ := by
  have hmem_i : ∀ i : κ, MemLp (fun ω ↦ φ j (X i ω)) 2 P := fun i ↦
    memLp_comp_of_map_withDensity (hX i) (hmap i) hφQ
  have hexp_i : ∀ i : κ, ∫ ω, φ j (X i ω) ∂P = ∫ y, f y * φ j y ∂μ := fun i ↦
    integral_comp_of_map_withDensity hf_meas hf_nn (hX i) (hmap i) hφQ
  simp only [empiricalFourierCoeff_apply]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ (hmem_i i).integrable one_le_two)]
  simp_rw [hexp_i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [show ((Fintype.card κ : ℕ) : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- Under pairwise independent observations from `Q = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))`,
the variance of `empiricalFourierCoeff φ (fun i ↦ X i ω) j` equals
`(|κ| : ℝ)⁻¹ * (∫ y, φ j y ^ 2 * f y ∂μ - (∫ y, f y * φ j y ∂μ) ^ 2)`. -/
theorem variance_empiricalFourierCoeff [Fintype κ] [Nonempty κ]
    {μ : Measure α} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {φ : ι → α → ℝ} {X : κ → Ω → α} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    {j : ι} (hφQ : MemLp (φ j) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))) :
    Var[fun ω ↦ empiricalFourierCoeff φ (fun i ↦ X i ω) j; P] =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        (∫ y, φ j y ^ 2 * f y ∂μ - (∫ y, f y * φ j y ∂μ) ^ 2) := by
  let Q := μ.withDensity (fun y ↦ ENNReal.ofReal (f y))
  have hφ_am : AEMeasurable (φ j) Q := hφQ.aestronglyMeasurable.aemeasurable
  let g : α → ℝ := hφ_am.mk (φ j)
  have hg_meas : Measurable g := hφ_am.measurable_mk
  have hg_ae : ∀ᵐ y ∂Q, g y = φ j y := hφ_am.ae_eq_mk.symm
  have hmem_i : ∀ i : κ, MemLp (fun ω ↦ φ j (X i ω)) 2 P := fun i ↦
    memLp_comp_of_map_withDensity (hX i) (hmap i) hφQ
  have hexp_i : ∀ i : κ, ∫ ω, φ j (X i ω) ∂P = ∫ y, f y * φ j y ∂μ := fun i ↦
    integral_comp_of_map_withDensity hf_meas hf_nn (hX i) (hmap i) hφQ
  have hvar_i : ∀ i : κ, Var[fun ω ↦ φ j (X i ω); P] =
      ∫ y, φ j y ^ 2 * f y ∂μ - (∫ y, f y * φ j y ∂μ) ^ 2 := fun i ↦ by
    rw [variance_eq_sub (hmem_i i), hexp_i i]; congr 1
    have hsq_asm : AEStronglyMeasurable (fun y ↦ φ j y ^ 2) (P.map (X i)) := by
      rw [hmap i]; exact hφQ.aestronglyMeasurable.pow 2
    change (∫ ω, (φ j (X i ω)) ^ 2 ∂P) = ∫ y, φ j y ^ 2 * f y ∂μ
    rw [← integral_map (hX i) hsq_asm, hmap i,
      TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])
  have hindep_φ : Set.Pairwise (↑(Finset.univ : Finset κ)) fun i i' ↦
      IndepFun (fun ω ↦ φ j (X i ω)) (fun ω ↦ φ j (X i' ω)) P := fun i _ i' _ hii' ↦
    ((hindep hii').comp hg_meas hg_meas).congr
      (ae_of_ae_map (p := fun y ↦ g y = φ j y) (hX i) (by rw [hmap i]; exact hg_ae))
      (ae_of_ae_map (p := fun y ↦ g y = φ j y) (hX i') (by rw [hmap i']; exact hg_ae))
  simp only [empiricalFourierCoeff_apply]
  rw [variance_const_mul, show (fun ω ↦ ∑ i : κ, φ j (X i ω)) = ∑ i : κ, fun ω ↦ φ j (X i ω) by
    ext ω; simp, IndepFun.variance_sum (fun i _ ↦ hmem_i i) hindep_φ]
  simp_rw [hvar_i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [show ((Fintype.card κ : ℕ) : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- Mean squared error of an empirical Fourier coefficient equals its variance and takes the closed
form `(|κ| : ℝ)⁻¹ * (∫ y, φ j y ^ 2 * f y ∂μ - (∫ y, f y * φ j y ∂μ) ^ 2)`. -/
theorem integral_empiricalFourierCoeff_sub_sq [Fintype κ] [Nonempty κ]
    {μ : Measure α} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {φ : ι → α → ℝ} {X : κ → Ω → α} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    {j : ι} (hφQ : MemLp (φ j) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))) :
    ∫ ω, (empiricalFourierCoeff φ (fun i ↦ X i ω) j - ∫ y, f y * φ j y ∂μ) ^ 2 ∂P =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        (∫ y, φ j y ^ 2 * f y ∂μ - (∫ y, f y * φ j y ∂μ) ^ 2) := by
  have hmem := memLp_empiricalFourierCoeff hX hmap hφQ
  rw [← variance_empiricalFourierCoeff hf_meas hf_nn hX hindep hmap hφQ,
    variance_eq_integral hmem.aemeasurable]
  simp_rw [integral_empiricalFourierCoeff hf_meas hf_nn hX hmap hφQ]

/-- For any finite sample `x : κ → α`, if `(φ j)_{j ∈ S}` is $L^2(\mu)$-orthonormal and
`f ∈ L^2(μ)`, then `projectionEstimator φ S x - f` belongs to $L^2(\mu)$. -/
theorem memLp_projectionEstimator_sub [Fintype κ]
    {μ : Measure α} {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf : MemLp f 2 μ) (x : κ → α) :
    MemLp (fun y ↦ projectionEstimator φ S x y - f y) 2 μ :=
  (memLp_linearComb_of_isL2OrthonormalOn horth (empiricalFourierCoeff φ x)).sub hf

/-- Pythagorean $L^2(\mu)$ identity for orthogonal projection onto `span {φ j | j ∈ S}`:
`∫ y, (f y - ∑ j ∈ S, θ_j * φ j y) ^ 2 ∂μ = ∫ y, f y ^ 2 ∂μ - ∑ j ∈ S, θ_j ^ 2`. -/
theorem integral_sub_orthogonalProjection_sq
    {μ : Measure α} {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ y, (f y - ∑ j ∈ S, (∫ z, f z * φ j z ∂μ) * φ j y) ^ 2 ∂μ =
      ∫ y, f y ^ 2 ∂μ - ∑ j ∈ S, (∫ y, f y * φ j y ∂μ) ^ 2 := by
  have h0 := integral_linearComb_sub_sq_of_isL2OrthonormalOn horth hf (fun _ ↦ 0)
  rw [show ∫ y, ((∑ j ∈ S, (0 : ℝ) * φ j y) - f y) ^ 2 ∂μ = ∫ y, f y ^ 2 ∂μ from
      integral_congr_ae (ae_of_all _ fun _ ↦ by simp),
    show ∑ j ∈ S, ((0 : ℝ) - ∫ y, f y * φ j y ∂μ) ^ 2 = ∑ j ∈ S, (∫ y, f y * φ j y ∂μ) ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ by ring] at h0
  linarith

/-- Bessel's inequality in $L^2(\mu)$: the squared approximation bias
`∫ y, f y ^ 2 ∂μ - ∑ j ∈ S, (∫ y, f y * φ j y ∂μ) ^ 2` is nonnegative. -/
theorem sub_sum_fourierCoeff_sq_nonneg
    {μ : Measure α} {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    0 ≤ ∫ y, f y ^ 2 ∂μ - ∑ j ∈ S, (∫ y, f y * φ j y ∂μ) ^ 2 := by
  rw [← integral_sub_orthogonalProjection_sq horth hf]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Exact deterministic Parseval decomposition for Čencov's projection estimator at any sample
configuration `x : κ → α`. -/
theorem integral_projectionEstimator_sub_sq [Fintype κ]
    {μ : Measure α} {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf : MemLp f 2 μ) (x : κ → α) :
    ∫ y, (projectionEstimator φ S x y - f y) ^ 2 ∂μ =
      (∫ y, f y ^ 2 ∂μ - ∑ j ∈ S, (∫ y, f y * φ j y ∂μ) ^ 2) +
        ∑ j ∈ S, (empiricalFourierCoeff φ x j - ∫ y, f y * φ j y ∂μ) ^ 2 := by
  simp only [projectionEstimator_apply]
  rw [integral_linearComb_sub_sq_of_isL2OrthonormalOn horth hf (empiricalFourierCoeff φ x),
    integral_sub_orthogonalProjection_sq horth hf]

/-- Exact finite-sample Parseval bias-variance decomposition of Mean Integrated Squared Error
(MISE) for Čencov's orthogonal series projection estimator under pairwise independent observations
from $Q = f\,\mathrm{d}\mu$. -/
theorem integral_projectionEstimator_mise [Fintype κ] [Nonempty κ]
    {μ : Measure α} {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ)
    {X : κ → Ω → α} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hφQ : ∀ j ∈ S, MemLp (φ j) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))) :
    ∫ ω, (∫ y, (projectionEstimator φ S (fun i ↦ X i ω) y - f y) ^ 2 ∂μ) ∂P =
      (∫ y, f y ^ 2 ∂μ - ∑ j ∈ S, (∫ y, f y * φ j y ∂μ) ^ 2) +
        ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ S, (∫ y, φ j y ^ 2 * f y ∂μ - (∫ y, f y * φ j y ∂μ) ^ 2) := by
  simp_rw [integral_projectionEstimator_sub_sq horth hf]
  have hint_j : ∀ j ∈ S, Integrable
      (fun ω ↦ (empiricalFourierCoeff φ (fun i ↦ X i ω) j - ∫ y, f y * φ j y ∂μ) ^ 2) P :=
    fun j hj ↦ ((memLp_empiricalFourierCoeff hX hmap (hφQ j hj)).sub (memLp_const _)).integrable_sq
  rw [integral_add (integrable_const _) (integrable_finsetSum S hint_j), integral_const,
    probReal_univ, one_smul, integral_finsetSum S hint_j, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦
    integral_empiricalFourierCoeff_sub_sq hf_meas hf_nn hX hindep hmap (hφQ j hj)

end ParsevalIdentity

/-! ### Sobolev Ellipsoid Truncation Bound and Optimal Rate -/

section SobolevEllipsoid

variable {α Ω κ : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

private lemma memLp_withDensity_of_bounded
    {μ : Measure α} {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {ψ : α → ℝ} (hψ_lp : MemLp ψ 2 μ) {B : ℝ} (hbound : ∀ y, |ψ y| ≤ B)
    [IsFiniteMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))] :
    MemLp ψ 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) := by
  let Q := μ.withDensity (fun y ↦ ENNReal.ofReal (f y))
  have hψ_asm_Q : AEStronglyMeasurable ψ Q :=
    hψ_lp.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous μ _)
  rw [memLp_two_iff_integrable_sq hψ_asm_Q]
  have hf_int : Integrable f μ :=
    TauCeti.Probability.integrable_of_eq_withDensity rfl hf_meas hf_nn
  rw [show Q = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)) from rfl,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas hf_nn]
  refine Integrable.mono' (hf_int.const_mul (B ^ 2))
    (hf_meas.aestronglyMeasurable.smul (hψ_lp.aestronglyMeasurable.pow 2)) ?_
  filter_upwards [hf_nn] with y hy_nn
  have hsq : ψ y ^ 2 ≤ B ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbound y) 2
  rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy_nn (sq_nonneg (ψ y))),
    mul_comm (f y)]
  exact mul_le_mul_of_nonneg_right hsq hy_nn

/-- Weighted Sobolev ellipsoid MISE truncation bound: when `(φ j)_{j ∈ ℕ}` is orthonormal on
`Finset.range N`, `f` satisfies Parseval completeness `∑' j, θ_j^2 = ∫ f^2 ∂μ` and the ellipsoid
bound `∑' j, a_j^2 * θ_j^2 ≤ W` with `0 < a_N ≤ a_j` for `j ≥ N`, and `|φ j y| ≤ B` on
`Finset.range N`, the MISE of `projectionEstimator φ (Finset.range N)` is at most
`W / a N ^ 2 + B ^ 2 * N / |κ|`. -/
theorem integral_projectionEstimator_mise_le_of_ellipsoid [Fintype κ] [Nonempty κ]
    {μ : Measure α} {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → α → ℝ} {N : ℕ} (horth : IsL2OrthonormalOn φ (Finset.range N) μ)
    {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ)
    (hparseval : HasSum (fun j : ℕ ↦ (∫ y, f y * φ j y ∂μ) ^ 2) (∫ y, f y ^ 2 ∂μ))
    {a : ℕ → ℝ} {W : ℝ}
    (hsumm : Summable (fun j : ℕ ↦ a j ^ 2 * (∫ y, f y * φ j y ∂μ) ^ 2))
    (hellip : ∑' j : ℕ, a j ^ 2 * (∫ y, f y * φ j y ∂μ) ^ 2 ≤ W)
    (haN : 0 < a N) (ha_mono : ∀ j, N ≤ j → a N ≤ a j)
    {B : ℝ} (hbound : ∀ j ∈ Finset.range N, ∀ y, |φ j y| ≤ B)
    {X : κ → Ω → α} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) :
    ∫ ω, (∫ y, (projectionEstimator φ (Finset.range N) (fun i ↦ X i ω) y - f y) ^ 2 ∂μ) ∂P ≤
      W / a N ^ 2 + B ^ 2 * (N : ℝ) / (Fintype.card κ : ℝ) := by
  let i₀ : κ := Classical.arbitrary κ
  let Q := μ.withDensity (fun y ↦ ENNReal.ofReal (f y))
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    change (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) Set.univ = 1
    rw [← hmap i₀, Measure.map_apply_of_aemeasurable (hX i₀) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hφQ : ∀ j ∈ Finset.range N, MemLp (φ j) 2 Q := fun j hj ↦
    memLp_withDensity_of_bounded hf_meas hf_nn (horth.memLp hj) (hbound j hj)
  rw [integral_projectionEstimator_mise horth hf_meas hf_nn hf hX hindep hmap hφQ]
  let θ : ℕ → ℝ := fun j ↦ ∫ y, f y * φ j y ∂μ
  have hbias : ∫ y, f y ^ 2 ∂μ - ∑ j ∈ Finset.range N, θ j ^ 2 ≤ W / a N ^ 2 := by
    have hθ_summ : Summable (fun j ↦ θ j ^ 2) := hparseval.summable
    have htsum_I : ∑' j, θ j ^ 2 = ∫ y, f y ^ 2 ∂μ := hparseval.tsum_eq
    have hsplit := hθ_summ.sum_add_tsum_nat_add N
    rw [show ∫ y, f y ^ 2 ∂μ - ∑ j ∈ Finset.range N, θ j ^ 2 = ∑' k, θ (k + N) ^ 2 by linarith]
    have hshift_summ : Summable (fun k ↦ a (k + N) ^ 2 * θ (k + N) ^ 2) :=
      (summable_nat_add_iff N).mpr hsumm
    have htail_summ : Summable (fun k ↦ θ (k + N) ^ 2) := (summable_nat_add_iff N).mpr hθ_summ
    have hpt : ∀ k : ℕ, θ (k + N) ^ 2 ≤ a (k + N) ^ 2 * θ (k + N) ^ 2 / a N ^ 2 := fun k ↦ by
      have hak : a N ^ 2 ≤ a (k + N) ^ 2 :=
        sq_le_sq' (by linarith [ha_mono (k + N) (Nat.le_add_left N k)])
          (ha_mono (k + N) (Nat.le_add_left N k))
      rw [le_div_iff₀ (sq_pos_of_pos haN), mul_comm (θ (k + N) ^ 2)]
      exact mul_le_mul_of_nonneg_right hak (sq_nonneg _)
    have hdiv_summ : Summable (fun k ↦ a (k + N) ^ 2 * θ (k + N) ^ 2 / a N ^ 2) := by
      simp_rw [div_eq_mul_inv]; exact hshift_summ.mul_right (a N ^ 2)⁻¹
    have hle1 := htail_summ.tsum_le_tsum hpt hdiv_summ
    have hdiv_eq : ∑' k, (a (k + N) ^ 2 * θ (k + N) ^ 2 / a N ^ 2) =
        (∑' k, a (k + N) ^ 2 * θ (k + N) ^ 2) / a N ^ 2 := by
      simp_rw [div_eq_mul_inv]; exact tsum_mul_right
    have hsplit_a := hsumm.sum_add_tsum_nat_add N
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range N, a j ^ 2 * θ j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact (hle1.trans_eq hdiv_eq).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  have hvar_j : ∀ j ∈ Finset.range N, ∫ y, φ j y ^ 2 * f y ∂μ - θ j ^ 2 ≤ B ^ 2 := fun j hj ↦ by
    have hsq_le : ∀ y, φ j y ^ 2 ≤ B ^ 2 := fun y ↦ by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbound j hj y) 2
    have hint_eq : ∫ y, φ j y ^ 2 * f y ∂μ = ∫ y, φ j y ^ 2 ∂Q := by
      change ∫ y, φ j y ^ 2 * f y ∂μ =
        ∫ y, φ j y ^ 2 ∂(μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
      rw [TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])
    have hle_B2 : ∫ y, φ j y ^ 2 ∂Q ≤ B ^ 2 :=
      (integral_mono_ae (hφQ j hj).integrable_sq (integrable_const (B ^ 2))
        (ae_of_all _ hsq_le)).trans_eq (by simp)
    linarith [sq_nonneg (θ j)]
  have hvar_sum : ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range N, (∫ y, φ j y ^ 2 * f y ∂μ - θ j ^ 2) ≤
      B ^ 2 * (N : ℝ) / (Fintype.card κ : ℝ) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum hvar_j).trans_eq (by simp [mul_comm]))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact add_le_add hbias hvar_sum

/-- Minimax-optimal polynomial Sobolev rate: for polynomial weights `a j = ((j : ℝ) + 1) ^ β`
(`0 < β`) and uniformly bounded basis functions `|φ j y| ≤ B`, choosing
`N = Nat.ceil ((Fintype.card κ : ℝ) ^ (1 / (2 * β + 1)))` yields
`MISE ≤ (W + 2 * B ^ 2) * |κ| ^ (-2 * β / (2 * β + 1))`. -/
theorem integral_projectionEstimator_mise_le_rpow_of_sobolev [Fintype κ] [Nonempty κ]
    {μ : Measure α} {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → α → ℝ} (horth : ∀ N : ℕ, IsL2OrthonormalOn φ (Finset.range N) μ)
    {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ)
    (hparseval : HasSum (fun j : ℕ ↦ (∫ y, f y * φ j y ∂μ) ^ 2) (∫ y, f y ^ 2 ∂μ))
    {β W : ℝ} (hβ : 0 < β) (hW : 0 ≤ W)
    (hsumm : Summable (fun j : ℕ ↦ (((j : ℝ) + 1) ^ β) ^ 2 * (∫ y, f y * φ j y ∂μ) ^ 2))
    (hellip : ∑' j : ℕ, (((j : ℝ) + 1) ^ β) ^ 2 * (∫ y, f y * φ j y ∂μ) ^ 2 ≤ W)
    {B : ℝ} (hbound : ∀ j : ℕ, ∀ y, |φ j y| ≤ B)
    {X : κ → Ω → α} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) :
    let N : ℕ := Nat.ceil ((Fintype.card κ : ℝ) ^ (1 / (2 * β + 1)))
    ∫ ω, (∫ y, (projectionEstimator φ (Finset.range N) (fun i ↦ X i ω) y - f y) ^ 2 ∂μ) ∂P ≤
      (W + 2 * B ^ 2) * (Fintype.card κ : ℝ) ^ (-2 * β / (2 * β + 1)) := by
  intro N
  have haN : 0 < ((N : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
  have ha_mono : ∀ j : ℕ, N ≤ j → ((N : ℝ) + 1) ^ β ≤ ((j : ℝ) + 1) ^ β := fun j hNj ↦
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hNj 1) hβ.le
  have hellip_bound := integral_projectionEstimator_mise_le_of_ellipsoid
    (horth N) hf_meas hf_nn hf hparseval hsumm hellip haN ha_mono
    (fun j _ y ↦ hbound j y) hX hindep hmap
  have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := by linarith
  let r : ℝ := (Fintype.card κ : ℝ) ^ (1 / (2 * β + 1))
  have hr_ge_one : 1 ≤ r := Real.one_le_rpow hcard_ge_one (by positivity)
  have hr_pos : 0 < r := by linarith
  have hN_ge_r : r ≤ (N : ℝ) := Nat.le_ceil r
  have hN_le_two_r : (N : ℝ) ≤ 2 * r := by linarith [Nat.ceil_lt_add_one hr_pos.le]
  have hr_pow : r ^ (-(2 * β)) = (Fintype.card κ : ℝ) ^ (-2 * β / (2 * β + 1)) := by
    rw [← Real.rpow_mul hcard_pos.le]; congr 1; ring
  have hr_div : r / (Fintype.card κ : ℝ) = (Fintype.card κ : ℝ) ^ (-2 * β / (2 * β + 1)) := by
    calc
      r / (Fintype.card κ : ℝ)
        = (Fintype.card κ : ℝ) ^ (1 / (2 * β + 1)) / (Fintype.card κ : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (Fintype.card κ : ℝ) ^ (1 / (2 * β + 1) - 1) :=
          (Real.rpow_sub hcard_pos (1 / (2 * β + 1)) 1).symm
      _ = (Fintype.card κ : ℝ) ^ (-2 * β / (2 * β + 1)) := by
          congr 1; field_simp [show 2 * β + 1 ≠ 0 by linarith]; ring
  have hterm1 : W / (((N : ℝ) + 1) ^ β) ^ 2 ≤
      W * (Fintype.card κ : ℝ) ^ (-2 * β / (2 * β + 1)) := by
    have hpow_sq : (((N : ℝ) + 1) ^ β) ^ 2 = ((N : ℝ) + 1) ^ (2 * β) := by
      rw [← Real.rpow_natCast (((N : ℝ) + 1) ^ β) 2, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [hpow_sq, div_eq_mul_inv, ← Real.rpow_neg (by positivity), ← hr_pow]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr_pos (by linarith) (by linarith)) hW
  have hterm2 : B ^ 2 * (N : ℝ) / (Fintype.card κ : ℝ) ≤
      2 * B ^ 2 * (Fintype.card κ : ℝ) ^ (-2 * β / (2 * β + 1)) := by
    calc
      B ^ 2 * (N : ℝ) / (Fintype.card κ : ℝ)
        ≤ B ^ 2 * (2 * r) / (Fintype.card κ : ℝ) := by gcongr
      _ = 2 * B ^ 2 * (r / (Fintype.card κ : ℝ)) := by ring
      _ = 2 * B ^ 2 * (Fintype.card κ : ℝ) ^ (-2 * β / (2 * β + 1)) := by rw [hr_div]
  linarith

end SobolevEllipsoid

/-! ### Modulated Orthogonal Series Estimators and Oracle Shrinkage Dominance -/

section ModulatedShrinkage

variable {α Ω ι κ : Type*}

/-- Modulated orthogonal series estimator over finite model subset `S : Finset ι` with modulation
weights `γ : ι → ℝ`, defined by `∑ j ∈ S, γ j * empiricalFourierCoeff φ x j * φ j y`. -/
def modulatedProjectionEstimator [Fintype κ]
    (φ : ι → α → ℝ) (S : Finset ι) (γ : ι → ℝ) (x : κ → α) (y : α) : ℝ :=
  ∑ j ∈ S, γ j * empiricalFourierCoeff φ x j * φ j y

/-- Unfolding lemma for `modulatedProjectionEstimator`. -/
theorem modulatedProjectionEstimator_def [Fintype κ]
    (φ : ι → α → ℝ) (S : Finset ι) (γ : ι → ℝ) (x : κ → α) :
    modulatedProjectionEstimator φ S γ x =
      fun y ↦ ∑ j ∈ S, γ j * empiricalFourierCoeff φ x j * φ j y := rfl

/-- Pointwise evaluation of `modulatedProjectionEstimator`. -/
@[simp, grind =] theorem modulatedProjectionEstimator_apply [Fintype κ]
    (φ : ι → α → ℝ) (S : Finset ι) (γ : ι → ℝ) (x : κ → α) (y : α) :
    modulatedProjectionEstimator φ S γ x y =
      ∑ j ∈ S, γ j * empiricalFourierCoeff φ x j * φ j y := rfl

/-- Over the empty model index set, `modulatedProjectionEstimator` evaluates to $0$. -/
@[simp] theorem modulatedProjectionEstimator_empty [Fintype κ]
    (φ : ι → α → ℝ) (γ : ι → ℝ) (x : κ → α) (y : α) :
    modulatedProjectionEstimator φ ∅ γ x y = 0 := by
  simp only [modulatedProjectionEstimator, Finset.sum_empty]

/-- Constant unit modulation recovers Čencov's unshrunk projection estimator. -/
theorem modulatedProjectionEstimator_const_one [Fintype κ]
    (φ : ι → α → ℝ) (S : Finset ι) (x : κ → α) (y : α) :
    modulatedProjectionEstimator φ S (fun _ ↦ 1) x y = projectionEstimator φ S x y := by
  simp only [modulatedProjectionEstimator_apply, one_mul, projectionEstimator_apply]

/-- When `γ j = 1` for every `j ∈ S`, the modulated orthogonal series estimator coincides with
Čencov's unshrunk projection estimator. -/
theorem modulatedProjectionEstimator_eq_projectionEstimator [Fintype κ]
    {φ : ι → α → ℝ} {S : Finset ι} {γ : ι → ℝ} (hγ : ∀ j ∈ S, γ j = 1) (x : κ → α) (y : α) :
    modulatedProjectionEstimator φ S γ x y = projectionEstimator φ S x y := by
  simp only [modulatedProjectionEstimator_apply, projectionEstimator_apply]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hγ j hj, one_mul]

/-- The coordinatewise oracle linear shrinkage weight `γ*(θ, v)`, equal to `θ ^ 2 / (θ ^ 2 + v)`
when `θ ^ 2 + v ≠ 0` and `0` when `θ ^ 2 + v = 0`. -/
def oracleShrinkageWeight (θ v : ℝ) : ℝ :=
  if θ ^ 2 + v = 0 then 0 else θ ^ 2 / (θ ^ 2 + v)

/-- Unfolding lemma for `oracleShrinkageWeight`. -/
theorem oracleShrinkageWeight_def (θ v : ℝ) :
    oracleShrinkageWeight θ v = if θ ^ 2 + v = 0 then 0 else θ ^ 2 / (θ ^ 2 + v) := rfl

/-- Zero-denominator evaluation: `oracleShrinkageWeight θ v = 0` when `θ ^ 2 + v = 0`. -/
@[simp] theorem oracleShrinkageWeight_of_eq_zero {θ v : ℝ} (h : θ ^ 2 + v = 0) :
    oracleShrinkageWeight θ v = 0 := by simp only [oracleShrinkageWeight, h, ↓reduceIte]

/-- Nonzero-denominator evaluation: `oracleShrinkageWeight θ v = θ ^ 2 / (θ ^ 2 + v)`. -/
theorem oracleShrinkageWeight_of_ne_zero {θ v : ℝ} (h : θ ^ 2 + v ≠ 0) :
    oracleShrinkageWeight θ v = θ ^ 2 / (θ ^ 2 + v) := by
  simp only [oracleShrinkageWeight, h, ↓reduceIte]

/-- For nonnegative variance `v ≥ 0`, `oracleShrinkageWeight θ v` is nonnegative. -/
theorem oracleShrinkageWeight_nonneg (θ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ oracleShrinkageWeight θ v := by
  by_cases h : θ ^ 2 + v = 0
  · simp only [oracleShrinkageWeight_of_eq_zero h, le_refl]
  · rw [oracleShrinkageWeight_of_ne_zero h]
    exact div_nonneg (sq_nonneg θ) (add_nonneg (sq_nonneg θ) hv)

/-- For nonnegative variance `v ≥ 0`, `oracleShrinkageWeight θ v ≤ 1`. -/
theorem oracleShrinkageWeight_le_one (θ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    oracleShrinkageWeight θ v ≤ 1 := by
  by_cases h : θ ^ 2 + v = 0
  · simp only [oracleShrinkageWeight_of_eq_zero h, zero_le_one]
  · rw [oracleShrinkageWeight_of_ne_zero h,
      div_le_one (lt_of_le_of_ne (add_nonneg (sq_nonneg θ) hv) (Ne.symm h))]
    linarith

/-- Exact quadratic completion for coordinatewise linear shrinkage risk: for every `θ ∈ ℝ`,
`v ≥ 0`, and weight `w ∈ ℝ`,
`(1 - w)^2 θ^2 + w^2 v = ((1 - γ*)^2 θ^2 + (γ*)^2 v) + (θ^2 + v) (w - γ*)^2`. -/
theorem oracleShrinkage_quadratic_completion (θ : ℝ) {v : ℝ} (hv : 0 ≤ v) (w : ℝ) :
    (1 - w) ^ 2 * θ ^ 2 + w ^ 2 * v =
      ((1 - oracleShrinkageWeight θ v) ^ 2 * θ ^ 2 + oracleShrinkageWeight θ v ^ 2 * v) +
        (θ ^ 2 + v) * (w - oracleShrinkageWeight θ v) ^ 2 := by
  by_cases h : θ ^ 2 + v = 0
  · have hθ2 : θ ^ 2 = 0 := by linarith [sq_nonneg θ]
    have hv0 : v = 0 := by linarith
    simp [oracleShrinkageWeight, hθ2, hv0]
  · rw [oracleShrinkageWeight_of_ne_zero h]; field_simp [h]; ring

/-- Closed-form minimal coordinate risk attained at `oracleShrinkageWeight θ v`. -/
theorem oracleShrinkage_minimal_risk (θ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (1 - oracleShrinkageWeight θ v) ^ 2 * θ ^ 2 + oracleShrinkageWeight θ v ^ 2 * v =
      if θ ^ 2 + v = 0 then 0 else θ ^ 2 * v / (θ ^ 2 + v) := by
  by_cases h : θ ^ 2 + v = 0
  · have hθ2 : θ ^ 2 = 0 := by linarith [sq_nonneg θ]
    have hv0 : v = 0 := by linarith
    simp [oracleShrinkageWeight, hθ2, hv0]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, oracleShrinkageWeight_of_ne_zero h]
    field_simp [h]; ring

/-- The minimal coordinate risk of oracle linear shrinkage is at most `min (θ ^ 2) v` (improving
upon both complete shrinkage `w = 0` and unshrunk estimation `w = 1`). -/
theorem oracleShrinkage_minimal_risk_le_min (θ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (1 - oracleShrinkageWeight θ v) ^ 2 * θ ^ 2 + oracleShrinkageWeight θ v ^ 2 * v ≤
      min (θ ^ 2) v := by
  have hnn : 0 ≤ θ ^ 2 + v := add_nonneg (sq_nonneg θ) hv
  refine le_min ?_ ?_
  · linarith [oracleShrinkage_quadratic_completion θ hv 0,
      mul_nonneg hnn (sq_nonneg (0 - oracleShrinkageWeight θ v))]
  · linarith [oracleShrinkage_quadratic_completion θ hv 1,
      mul_nonneg hnn (sq_nonneg (1 - oracleShrinkageWeight θ v))]

section ModulatedMISE

variable [MeasurableSpace α] [MeasurableSpace Ω]

/-- For any modulation vector `γ : ι → ℝ` and sample `x : κ → α`, if `(φ j)_{j ∈ S}` is
$L^2(\mu)$-orthonormal and `f ∈ L^2(μ)`, then `modulatedProjectionEstimator φ S γ x - f` lies in
$L^2(\mu)$. -/
theorem memLp_modulatedProjectionEstimator_sub [Fintype κ]
    {μ : Measure α} {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf : MemLp f 2 μ) (γ : ι → ℝ) (x : κ → α) :
    MemLp (fun y ↦ modulatedProjectionEstimator φ S γ x y - f y) 2 μ :=
  (memLp_linearComb_of_isL2OrthonormalOn horth (fun j ↦ γ j * empiricalFourierCoeff φ x j)).sub hf

/-- Deterministic Parseval decomposition for the modulated orthogonal series estimator at any
sample configuration `x : κ → α`. -/
theorem integral_modulatedProjectionEstimator_sub_sq [Fintype κ]
    {μ : Measure α} {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf : MemLp f 2 μ) (γ : ι → ℝ) (x : κ → α) :
    ∫ y, (modulatedProjectionEstimator φ S γ x y - f y) ^ 2 ∂μ =
      (∫ y, f y ^ 2 ∂μ - ∑ j ∈ S, (∫ y, f y * φ j y ∂μ) ^ 2) +
        ∑ j ∈ S, (γ j * empiricalFourierCoeff φ x j - ∫ y, f y * φ j y ∂μ) ^ 2 := by
  simp only [modulatedProjectionEstimator_apply]
  rw [integral_linearComb_sub_sq_of_isL2OrthonormalOn horth hf
    (fun j ↦ γ j * empiricalFourierCoeff φ x j),
    integral_sub_orthogonalProjection_sq horth hf]

/-- Exact modulated MISE identity: for any weight vector `γ : ι → ℝ`, the MISE of
`modulatedProjectionEstimator φ S γ` decomposes into squared truncation bias plus
`∑ j ∈ S, ((1 - γ j) ^ 2 * θ_j ^ 2 + γ j ^ 2 * Var[θ̂_j; P])`. -/
theorem integral_modulatedProjectionEstimator_mise [Fintype κ] [Nonempty κ]
    {μ : Measure α} {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ)
    {X : κ → Ω → α} (hX : ∀ i, AEMeasurable (X i) P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hφQ : ∀ j ∈ S, MemLp (φ j) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))))
    (γ : ι → ℝ) :
    ∫ ω, (∫ y, (modulatedProjectionEstimator φ S γ (fun i ↦ X i ω) y - f y) ^ 2 ∂μ) ∂P =
      (∫ y, f y ^ 2 ∂μ - ∑ j ∈ S, (∫ y, f y * φ j y ∂μ) ^ 2) +
        ∑ j ∈ S, ((1 - γ j) ^ 2 * (∫ y, f y * φ j y ∂μ) ^ 2 +
          γ j ^ 2 * Var[fun ω ↦ empiricalFourierCoeff φ (fun i ↦ X i ω) j; P]) := by
  simp_rw [integral_modulatedProjectionEstimator_sub_sq horth hf γ]
  let θ : ι → ℝ := fun j ↦ ∫ y, f y * φ j y ∂μ
  let θhat : ι → Ω → ℝ := fun j ω ↦ empiricalFourierCoeff φ (fun i ↦ X i ω) j
  have hmem : ∀ j ∈ S, MemLp (θhat j) 2 P := fun j hj ↦
    memLp_empiricalFourierCoeff hX hmap (hφQ j hj)
  have hexp : ∀ j ∈ S, ∫ ω, θhat j ω ∂P = θ j := fun j hj ↦
    integral_empiricalFourierCoeff hf_meas hf_nn hX hmap (hφQ j hj)
  have hint_term : ∀ j ∈ S, Integrable (fun ω ↦ (γ j * θhat j ω - θ j) ^ 2) P := fun j hj ↦
    (((hmem j hj).const_mul (γ j)).sub (memLp_const (θ j))).integrable_sq
  rw [integral_add (integrable_const _) (integrable_finsetSum S hint_term), integral_const,
    probReal_univ, one_smul, integral_finsetSum S hint_term]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hsub_lp : MemLp (fun ω ↦ θhat j ω - θ j) 2 P := (hmem j hj).sub (memLp_const (θ j))
  have hint_c1 : Integrable (fun _ : Ω ↦ (1 - γ j) ^ 2 * θ j ^ 2) P := integrable_const _
  have hint_c2 : Integrable (fun ω ↦ γ j ^ 2 * (θhat j ω - θ j) ^ 2) P :=
    hsub_lp.integrable_sq.const_mul (γ j ^ 2)
  have hint_c12 : Integrable
      (fun ω ↦ (1 - γ j) ^ 2 * θ j ^ 2 + γ j ^ 2 * (θhat j ω - θ j) ^ 2) P :=
    hint_c1.add hint_c2
  have hint_cross : Integrable (fun ω ↦ (2 * γ j * (γ j - 1) * θ j) * (θhat j ω - θ j)) P :=
    (hsub_lp.integrable one_le_two).const_mul (2 * γ j * (γ j - 1) * θ j)
  change ∫ ω, (γ j * θhat j ω - θ j) ^ 2 ∂P =
    (1 - γ j) ^ 2 * θ j ^ 2 + γ j ^ 2 * Var[θhat j; P]
  simp_rw [show ∀ ω, (γ j * θhat j ω - θ j) ^ 2 =
      ((1 - γ j) ^ 2 * θ j ^ 2 + γ j ^ 2 * (θhat j ω - θ j) ^ 2) +
        (2 * γ j * (γ j - 1) * θ j) * (θhat j ω - θ j) from fun _ ↦ by ring]
  rw [integral_add hint_c12 hint_cross, integral_add hint_c1 hint_c2,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_sub ((hmem j hj).integrable one_le_two) (integrable_const _),
    integral_const, probReal_univ, one_smul, hexp j hj, sub_self, mul_zero, add_zero,
    variance_eq_integral (hmem j hj).aemeasurable]
  simp_rw [hexp j hj]

/-- Global MISE optimality of oracle linear shrinkage: setting
`γ*_j = oracleShrinkageWeight θ_j Var[θ̂_j; P]` minimizes the modulated MISE over all weight vectors
`γ : ι → ℝ`. -/
theorem integral_modulatedProjectionEstimator_mise_le_of_oracle [Fintype κ] [Nonempty κ]
    {μ : Measure α} {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ)
    {X : κ → Ω → α} (hX : ∀ i, AEMeasurable (X i) P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hφQ : ∀ j ∈ S, MemLp (φ j) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))))
    (γ : ι → ℝ) :
    let γStar : ι → ℝ := fun j ↦
      oracleShrinkageWeight (∫ y, f y * φ j y ∂μ)
        (Var[fun ω ↦ empiricalFourierCoeff φ (fun i ↦ X i ω) j; P])
    ∫ ω, (∫ y, (modulatedProjectionEstimator φ S γStar (fun i ↦ X i ω) y - f y) ^ 2 ∂μ) ∂P ≤
      ∫ ω, (∫ y, (modulatedProjectionEstimator φ S γ (fun i ↦ X i ω) y - f y) ^ 2 ∂μ) ∂P := by
  intro γStar
  rw [integral_modulatedProjectionEstimator_mise horth hf_meas hf_nn hf hX hmap hφQ γStar,
    integral_modulatedProjectionEstimator_mise horth hf_meas hf_nn hf hX hmap hφQ γ]
  have hsum :
      ∑ j ∈ S, ((1 - γStar j) ^ 2 * (∫ y, f y * φ j y ∂μ) ^ 2 +
          γStar j ^ 2 * Var[fun ω ↦ empiricalFourierCoeff φ (fun i ↦ X i ω) j; P]) ≤
        ∑ j ∈ S, ((1 - γ j) ^ 2 * (∫ y, f y * φ j y ∂μ) ^ 2 +
          γ j ^ 2 * Var[fun ω ↦ empiricalFourierCoeff φ (fun i ↦ X i ω) j; P]) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let θj := ∫ y, f y * φ j y ∂μ
    let vj := Var[fun ω ↦ empiricalFourierCoeff φ (fun i ↦ X i ω) j; P]
    have hvj : 0 ≤ vj := variance_nonneg _ _
    linarith [oracleShrinkage_quadratic_completion θj hvj (γ j),
      mul_nonneg (add_nonneg (sq_nonneg θj) hvj) (sq_nonneg (γ j - oracleShrinkageWeight θj vj))]
  linarith

/-- Exact MISE risk-improvement formula of oracle linear shrinkage over Čencov's unshrunk
projection estimator:
`MISE(f̂_S) - MISE(f̂_{S, γ*}) = ∑ j ∈ S, if θ_j^2 + v_j = 0 then 0 else v_j^2 / (θ_j^2 + v_j)`. -/
theorem integral_projectionEstimator_mise_sub_oracle [Fintype κ] [Nonempty κ]
    {μ : Measure α} {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ)
    {X : κ → Ω → α} (hX : ∀ i, AEMeasurable (X i) P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hφQ : ∀ j ∈ S, MemLp (φ j) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))) :
    let θ : ι → ℝ := fun j ↦ ∫ y, f y * φ j y ∂μ
    let v : ι → ℝ := fun j ↦ Var[fun ω ↦ empiricalFourierCoeff φ (fun i ↦ X i ω) j; P]
    let γStar : ι → ℝ := fun j ↦ oracleShrinkageWeight (θ j) (v j)
    (∫ ω, (∫ y, (projectionEstimator φ S (fun i ↦ X i ω) y - f y) ^ 2 ∂μ) ∂P) -
      (∫ ω, (∫ y, (modulatedProjectionEstimator φ S γStar (fun i ↦ X i ω) y - f y) ^ 2 ∂μ) ∂P) =
      ∑ j ∈ S, if θ j ^ 2 + v j = 0 then 0 else v j ^ 2 / (θ j ^ 2 + v j) := by
  intro θ v γStar
  simp_rw [← modulatedProjectionEstimator_const_one φ S]
  rw [
    integral_modulatedProjectionEstimator_mise horth hf_meas hf_nn hf hX hmap hφQ (fun _ ↦ 1),
    integral_modulatedProjectionEstimator_mise horth hf_meas hf_nn hf hX hmap hφQ γStar,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvj : 0 ≤ v j := variance_nonneg _ _
  have hcomp := oracleShrinkage_quadratic_completion (θ j) hvj 1
  have hdiff : ((1 - (1 : ℝ)) ^ 2 * θ j ^ 2 + (1 : ℝ) ^ 2 * v j) -
      ((1 - γStar j) ^ 2 * θ j ^ 2 + γStar j ^ 2 * v j) =
      (θ j ^ 2 + v j) * (1 - oracleShrinkageWeight (θ j) (v j)) ^ 2 := by
    change ((1 - (1 : ℝ)) ^ 2 * θ j ^ 2 + (1 : ℝ) ^ 2 * v j) -
        ((1 - oracleShrinkageWeight (θ j) (v j)) ^ 2 * θ j ^ 2 +
          oracleShrinkageWeight (θ j) (v j) ^ 2 * v j) = _; linarith
  rw [hdiff]
  by_cases h0 : θ j ^ 2 + v j = 0
  · simp [h0]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h0, oracleShrinkageWeight_of_ne_zero h0]
    field_simp [h0]; ring

/-- Strict oracle shrinkage dominance: whenever at least one coordinate `j ∈ S` has strictly
positive estimation variance `0 < Var[θ̂_j; P]`, the oracle shrinkage estimator strictly improves
upon Čencov's unshrunk projection estimator in MISE. -/
theorem integral_modulatedProjectionEstimator_mise_lt_of_oracle [Fintype κ] [Nonempty κ]
    {μ : Measure α} {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ι → α → ℝ} {S : Finset ι} (horth : IsL2OrthonormalOn φ S μ)
    {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ)
    {X : κ → Ω → α} (hX : ∀ i, AEMeasurable (X i) P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hφQ : ∀ j ∈ S, MemLp (φ j) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))))
    (hpos : ∃ j ∈ S, 0 < Var[fun ω ↦ empiricalFourierCoeff φ (fun i ↦ X i ω) j; P]) :
    let γStar : ι → ℝ := fun j ↦
      oracleShrinkageWeight (∫ y, f y * φ j y ∂μ)
        (Var[fun ω ↦ empiricalFourierCoeff φ (fun i ↦ X i ω) j; P])
    ∫ ω, (∫ y, (modulatedProjectionEstimator φ S γStar (fun i ↦ X i ω) y - f y) ^ 2 ∂μ) ∂P <
      ∫ ω, (∫ y, (projectionEstimator φ S (fun i ↦ X i ω) y - f y) ^ 2 ∂μ) ∂P := by
  intro γStar
  rw [← sub_pos, integral_projectionEstimator_mise_sub_oracle horth hf_meas hf_nn hf hX hmap hφQ]
  obtain ⟨j₀, hj₀S, hv₀⟩ := hpos
  let θ : ι → ℝ := fun j ↦ ∫ y, f y * φ j y ∂μ
  let v : ι → ℝ := fun j ↦ Var[fun ω ↦ empiricalFourierCoeff φ (fun i ↦ X i ω) j; P]
  change 0 < ∑ j ∈ S, if θ j ^ 2 + v j = 0 then 0 else v j ^ 2 / (θ j ^ 2 + v j)
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, hj₀S, ?_⟩
  · split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (sq_nonneg (v j)) (add_nonneg (sq_nonneg (θ j)) (variance_nonneg _ _))
  · have hden_pos : 0 < θ j₀ ^ 2 + v j₀ := add_pos_of_nonneg_of_pos (sq_nonneg _) hv₀
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hden_pos.ne']
    exact div_pos (sq_pos_of_pos hv₀) hden_pos

end ModulatedMISE

end ModulatedShrinkage

end MeasureTheory

end
