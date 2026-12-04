/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Statistics.HighDimensional.SparseMaximalCovering
public import PaperLib.Statistics.HighDimensional.WeightedSparsity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Bounded Orthonormal and Riesz Function Systems and Empirical Gram Deviations

This module develops bounded orthonormal and bounded Riesz function systems
$(\phi_j)_{j \in I}$ on general measure and probability spaces $(\Omega, \mu)$ with uniform
pointwise envelope $\sup_{t \in \Omega} \|\phi_j(t)\| \le K$, together with their population
and empirical Gram matrices, sparse empirical Gram deviations, exact equivalence with the complex
Restricted Isometry Property, dense-net measurability, and the quadratic evaluation Lipschitz
comparison (Foucart--Rauhut 2013, Ch. 12, §12.1 and Lemma 12.24; Rudelson--Vershynin 2008, §3).

## Main definitions

- `PaperLib.Statistics.HighDimensional.BoundedRiesz.IsBoundedFunctionSystem`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.IsRealBoundedFunctionSystem`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.IsComplexOrthonormalSystem`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.IsBoundedOrthonormalFunctionSystem`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.IsBoundedRieszFunctionSystem`:
  uniformly bounded, orthonormal, and Riesz function systems on $(\Omega, \mu)$.
- `PaperLib.Statistics.HighDimensional.BoundedRiesz.populationGramMatrix`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.evalMatrix`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.samplingMatrix`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.empiricalGramMatrix`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.hermitianQuadForm`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.sqEvalProfile`:
  population Gram matrix $G$, evaluation matrix $B(t)$, normalized sampling matrix
  $A(t) = m^{-1/2} B(t)$, empirical Gram matrix $A(t)^* A(t)$, real-part Hermitian quadratic form
  $\mathrm{Re}\,\langle x, M x \rangle$, and squared evaluation profile
  $g_x(s) = |\sum_j x_j \phi_j(s)|^2$.
- `PaperLib.Statistics.HighDimensional.BoundedRiesz.gramDeviationSup`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.sparseGramDeviation`,
  `PaperLib.Statistics.HighDimensional.BoundedRiesz.sparseRipConst`:
  uniform Gram deviation $\sup_{x \in T} |\mathrm{Re}\,\langle x, M x \rangle|$, sparse empirical
  Gram deviation $\Delta_s(A; G)$, and restricted isometry constant
  $\delta_s(A) = \sup_{\|x\|_0 \le s, \|x\|_2 \le 1} |\langle (A^* A - I) x, x \rangle|$.

## Main results

- `IsBoundedOrthonormalFunctionSystem.one_le_bound`,
  `IsBoundedRieszFunctionSystem.rieszLower_le_bound`,
  `IsBoundedOrthonormalFunctionSystem.integral_norm_sum_sq`,
  `IsBoundedOrthonormalFunctionSystem.toBoundedRiesz`,
  `isBoundedOrthonormalFunctionSystem_of_real` (in
  `PaperLib.Statistics.HighDimensional.BoundedRiesz`):
  envelope lower bounds, Parseval identity, and real-to-complex BOS bridge.
- `populationGramMatrix_isHermitian`, `populationGramMatrix_eq_one`,
  `hermitianQuadForm_populationGramMatrix`, `hermitianQuadForm_empiricalGramMatrix`,
  `hermitianQuadForm_empiricalGramMatrix_sub`,
  `sparseRipConst_le_iff_isComplexRestrictedIsometry`, `sparseGramDeviation_eq_sphere`,
  `gramDeviationSup_eq_dense`, `measurable_gramDeviationSup`, `measurable_sparseRipConst`:
  Gram quadratic identities, RIP equivalence, sphere equality, dense reduction, and measurability.
- `empiricalL2Dist_sqEvalProfile_le`, `norm_samplingMatrix_mulVec_le_sqrt_add`:
  quadratic evaluation Lipschitz comparison and bootstrap norm bound.

## References

- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Chapter 12, §12.1 and Lemma 12.24. DOI: 10.1007/978-0-8176-4948-7.
- M. Rudelson and R. Vershynin, *On sparse reconstruction from Fourier and Gaussian measurements*,
  Comm. Pure Appl. Math. 61 (2008), no. 8, 1025–1045. DOI: 10.1002/cpa.20227.
- S. Brugiapaglia, S. Dirksen, H. C. Jung, and H. Rauhut, *Sparse recovery in bounded Riesz
  systems with applications to numerical methods for PDEs*, Appl. Comput. Harmon. Anal. 53 (2021),
  231–269. DOI: 10.1016/j.acha.2021.01.004.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace PaperLib.Statistics.HighDimensional.BoundedRiesz

/-! ### 1. Bounded Orthonormal and Riesz Function Systems -/

section FunctionSystems

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- A complex function system $\phi : I \to \Omega \to \mathbb{C}$ is $K$-bounded if $K \ge 0$,
each $\phi_j$ is measurable, and $\|\phi_j(t)\| \le K$ for all $j \in I$ and $t \in \Omega$. -/
def IsBoundedFunctionSystem (φ : I → Ω → ℂ) (K : ℝ) : Prop :=
  0 ≤ K ∧ (∀ j : I, Measurable (φ j)) ∧ ∀ j : I, ∀ t : Ω, ‖φ j t‖ ≤ K

/-- Definitional expansion of `IsBoundedFunctionSystem`. -/
lemma isBoundedFunctionSystem_def (φ : I → Ω → ℂ) (K : ℝ) :
    IsBoundedFunctionSystem φ K =
      (0 ≤ K ∧ (∀ j : I, Measurable (φ j)) ∧ ∀ j : I, ∀ t : Ω, ‖φ j t‖ ≤ K) := by rfl

lemma IsBoundedFunctionSystem.bound_nonneg {φ : I → Ω → ℂ} {K : ℝ}
    (h : IsBoundedFunctionSystem φ K) : 0 ≤ K := h.1

lemma IsBoundedFunctionSystem.measurable {φ : I → Ω → ℂ} {K : ℝ}
    (h : IsBoundedFunctionSystem φ K) (j : I) : Measurable (φ j) := h.2.1 j

lemma IsBoundedFunctionSystem.norm_le {φ : I → Ω → ℂ} {K : ℝ}
    (h : IsBoundedFunctionSystem φ K) (j : I) (t : Ω) : ‖φ j t‖ ≤ K := h.2.2 j t

lemma IsBoundedFunctionSystem.mono {φ : I → Ω → ℂ} {K₁ K₂ : ℝ}
    (h : IsBoundedFunctionSystem φ K₁) (hK : K₁ ≤ K₂) : IsBoundedFunctionSystem φ K₂ :=
  ⟨h.1.trans hK, h.2.1, fun j t ↦ (h.2.2 j t).trans hK⟩

/-- A real function system $\psi : I \to \Omega \to \mathbb{R}$ is $K$-bounded if $K \ge 0$, each
$\psi_j$ is measurable, and $|\psi_j(t)| \le K$ for all $j \in I$ and $t \in \Omega$. -/
def IsRealBoundedFunctionSystem (ψ : I → Ω → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ (∀ j : I, Measurable (ψ j)) ∧ ∀ j : I, ∀ t : Ω, |ψ j t| ≤ K

/-- Definitional expansion of `IsRealBoundedFunctionSystem`. -/
lemma isRealBoundedFunctionSystem_def (ψ : I → Ω → ℝ) (K : ℝ) :
    IsRealBoundedFunctionSystem ψ K =
      (0 ≤ K ∧ (∀ j : I, Measurable (ψ j)) ∧ ∀ j : I, ∀ t : Ω, |ψ j t| ≤ K) := by rfl

lemma IsRealBoundedFunctionSystem.bound_nonneg {ψ : I → Ω → ℝ} {K : ℝ}
    (h : IsRealBoundedFunctionSystem ψ K) : 0 ≤ K := h.1

lemma IsRealBoundedFunctionSystem.measurable {ψ : I → Ω → ℝ} {K : ℝ}
    (h : IsRealBoundedFunctionSystem ψ K) (j : I) : Measurable (ψ j) := h.2.1 j

lemma IsRealBoundedFunctionSystem.abs_le {ψ : I → Ω → ℝ} {K : ℝ}
    (h : IsRealBoundedFunctionSystem ψ K) (j : I) (t : Ω) : |ψ j t| ≤ K := h.2.2 j t

lemma IsRealBoundedFunctionSystem.toComplex {ψ : I → Ω → ℝ} {K : ℝ}
    (h : IsRealBoundedFunctionSystem ψ K) :
    IsBoundedFunctionSystem (fun j t ↦ (ψ j t : ℂ)) K :=
  ⟨h.1, fun j ↦ Complex.continuous_ofReal.measurable.comp (h.2.1 j),
    fun j t ↦ by simpa [Complex.norm_real] using h.2.2 j t⟩

/-- Complex $L^2(\Omega, \mu)$-orthonormality of an a.e. strongly measurable function system
$\phi : I \to \Omega \to \mathbb{C}$. -/
def IsComplexOrthonormalSystem (μ : Measure Ω) (φ : I → Ω → ℂ) : Prop :=
  (∀ j : I, AEStronglyMeasurable (φ j) μ) ∧
    (∀ j : I, ∫ t, ‖φ j t‖ ^ 2 ∂μ = 1) ∧
    ∀ ⦃j l : I⦄, j ≠ l → ∫ t, star (φ j t) * φ l t ∂μ = 0

/-- Definitional expansion of `IsComplexOrthonormalSystem`. -/
lemma isComplexOrthonormalSystem_def (μ : Measure Ω) (φ : I → Ω → ℂ) :
    IsComplexOrthonormalSystem μ φ =
      ((∀ j : I, AEStronglyMeasurable (φ j) μ) ∧
        (∀ j : I, ∫ t, ‖φ j t‖ ^ 2 ∂μ = 1) ∧
        ∀ ⦃j l : I⦄, j ≠ l → ∫ t, star (φ j t) * φ l t ∂μ = 0) := by rfl

/-- A $K$-bounded orthonormal function system on $(\Omega, \mu)$: measurable, uniformly bounded
by $K$, and orthonormal in $L^2(\Omega, \mu)$. -/
def IsBoundedOrthonormalFunctionSystem (μ : Measure Ω) (φ : I → Ω → ℂ) (K : ℝ) : Prop :=
  IsBoundedFunctionSystem φ K ∧ IsComplexOrthonormalSystem μ φ

/-- Definitional expansion of `IsBoundedOrthonormalFunctionSystem`. -/
lemma isBoundedOrthonormalFunctionSystem_def (μ : Measure Ω) (φ : I → Ω → ℂ) (K : ℝ) :
    IsBoundedOrthonormalFunctionSystem μ φ K =
      (IsBoundedFunctionSystem φ K ∧ IsComplexOrthonormalSystem μ φ) := by rfl

lemma IsBoundedOrthonormalFunctionSystem.isBounded {μ : Measure Ω} {φ : I → Ω → ℂ} {K : ℝ}
    (h : IsBoundedOrthonormalFunctionSystem μ φ K) : IsBoundedFunctionSystem φ K := h.1

lemma IsBoundedOrthonormalFunctionSystem.isOrthonormal {μ : Measure Ω} {φ : I → Ω → ℂ} {K : ℝ}
    (h : IsBoundedOrthonormalFunctionSystem μ φ K) : IsComplexOrthonormalSystem μ φ := h.2

/-- A $(K, R_1, R_2)$-bounded Riesz function system on $(\Omega, \mu)$ for a finite index type $I$:
$K$-bounded with $0 < R_1 \le R_2$ and two-sided $L^2(\mu)$-frame bounds
$R_1^2 \|x\|_2^2 \le \int |\sum_j x_j \phi_j(t)|^2 \, d\mu(t) \le R_2^2 \|x\|_2^2$. -/
def IsBoundedRieszFunctionSystem [Fintype I] (μ : Measure Ω) (φ : I → Ω → ℂ) (K R₁ R₂ : ℝ) :
    Prop :=
  IsBoundedFunctionSystem φ K ∧ 0 < R₁ ∧ R₁ ≤ R₂ ∧
    ∀ x : I → ℂ,
      R₁ ^ 2 * (∑ j : I, ‖x j‖ ^ 2) ≤ ∫ t, ‖∑ j : I, x j * φ j t‖ ^ 2 ∂μ ∧
        ∫ t, ‖∑ j : I, x j * φ j t‖ ^ 2 ∂μ ≤ R₂ ^ 2 * (∑ j : I, ‖x j‖ ^ 2)

/-- Definitional expansion of `IsBoundedRieszFunctionSystem`. -/
lemma isBoundedRieszFunctionSystem_def [Fintype I] (μ : Measure Ω) (φ : I → Ω → ℂ)
    (K R₁ R₂ : ℝ) :
    IsBoundedRieszFunctionSystem μ φ K R₁ R₂ =
      (IsBoundedFunctionSystem φ K ∧ 0 < R₁ ∧ R₁ ≤ R₂ ∧
        ∀ x : I → ℂ,
          R₁ ^ 2 * (∑ j : I, ‖x j‖ ^ 2) ≤ ∫ t, ‖∑ j : I, x j * φ j t‖ ^ 2 ∂μ ∧
            ∫ t, ‖∑ j : I, x j * φ j t‖ ^ 2 ∂μ ≤ R₂ ^ 2 * (∑ j : I, ‖x j‖ ^ 2)) := by rfl

lemma IsBoundedRieszFunctionSystem.isBounded [Fintype I] {μ : Measure Ω} {φ : I → Ω → ℂ}
    {K R₁ R₂ : ℝ} (h : IsBoundedRieszFunctionSystem μ φ K R₁ R₂) :
    IsBoundedFunctionSystem φ K := h.1

lemma IsBoundedRieszFunctionSystem.rieszLower_pos [Fintype I] {μ : Measure Ω} {φ : I → Ω → ℂ}
    {K R₁ R₂ : ℝ} (h : IsBoundedRieszFunctionSystem μ φ K R₁ R₂) : 0 < R₁ := h.2.1

lemma IsBoundedRieszFunctionSystem.rieszLower_le_upper [Fintype I] {μ : Measure Ω} {φ : I → Ω → ℂ}
    {K R₁ R₂ : ℝ} (h : IsBoundedRieszFunctionSystem μ φ K R₁ R₂) : R₁ ≤ R₂ := h.2.2.1

private lemma integrable_star_mul_of_bdd {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) (j l : I) :
    Integrable (fun t ↦ star (φ j t) * φ l t) μ := by
  have hm : AEStronglyMeasurable (fun t ↦ star (φ j t) * φ l t) μ :=
    ((continuous_star.measurable.comp (hφ.measurable j)).mul (hφ.measurable l)).aestronglyMeasurable
  refine Integrable.of_bound hm (K ^ 2) (Filter.Eventually.of_forall fun t ↦ ?_)
  calc ‖star (φ j t) * φ l t‖ = ‖φ j t‖ * ‖φ l t‖ := by rw [norm_mul, norm_star]
    _ ≤ K * K := mul_le_mul (hφ.norm_le j t) (hφ.norm_le l t) (norm_nonneg _) hφ.bound_nonneg
    _ = K ^ 2 := (sq K).symm

private lemma integrable_norm_sq_of_bdd {μ : Measure Ω} [IsFiniteMeasure μ]
    {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) (j : I) :
    Integrable (fun t ↦ ‖φ j t‖ ^ 2) μ := by
  have hm : AEStronglyMeasurable (fun t ↦ ‖φ j t‖ ^ 2) μ :=
    ((hφ.measurable j).norm.pow_const 2).aestronglyMeasurable
  refine Integrable.of_bound hm (K ^ 2) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hφ.norm_le j t) 2

/-- On a probability space with nonempty index type $I$, every $K$-bounded orthonormal function
system satisfies $1 \le K$. -/
theorem IsBoundedOrthonormalFunctionSystem.one_le_bound [Nonempty I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : I → Ω → ℂ} {K : ℝ}
    (h : IsBoundedOrthonormalFunctionSystem μ φ K) : 1 ≤ K := by
  obtain ⟨j₀⟩ := ‹Nonempty I›
  have h1 : (1 : ℝ) ≤ K ^ 2 := by
    calc (1 : ℝ) = ∫ t, ‖φ j₀ t‖ ^ 2 ∂μ := (h.2.2.1 j₀).symm
      _ ≤ ∫ _ : Ω, K ^ 2 ∂μ :=
        integral_mono (integrable_norm_sq_of_bdd h.1 j₀) (integrable_const _)
          (fun t ↦ pow_le_pow_left₀ (norm_nonneg _) (h.1.norm_le j₀ t) 2)
      _ = K ^ 2 := by simp
  nlinarith [h.1.bound_nonneg]

/-- On a probability space with nonempty finite index type $I$, every $(K, R_1, R_2)$-bounded Riesz
function system satisfies $R_1 \le K$. -/
theorem IsBoundedRieszFunctionSystem.rieszLower_le_bound [Fintype I] [Nonempty I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : I → Ω → ℂ} {K R₁ R₂ : ℝ}
    (h : IsBoundedRieszFunctionSystem μ φ K R₁ R₂) : R₁ ≤ K := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty I›
  have hlow := (h.2.2.2 (Pi.single j₀ (1 : ℂ))).1
  have hsum : (∑ j : I, ‖(Pi.single j₀ (1 : ℂ) : I → ℂ) j‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hj; exact absurd (Finset.mem_univ j₀) hj
  have hcomb : ∀ t : Ω, ∑ j : I, (Pi.single j₀ (1 : ℂ) : I → ℂ) j * φ j t = φ j₀ t := by
    intro t
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hj; exact absurd (Finset.mem_univ j₀) hj
  simp_rw [hsum, mul_one, hcomb] at hlow
  have hle : R₁ ^ 2 ≤ K ^ 2 := hlow.trans <| by
    calc ∫ t, ‖φ j₀ t‖ ^ 2 ∂μ
        ≤ ∫ _ : Ω, K ^ 2 ∂μ :=
          integral_mono (integrable_norm_sq_of_bdd h.1 j₀) (integrable_const _)
            (fun t ↦ pow_le_pow_left₀ (norm_nonneg _) (h.1.norm_le j₀ t) 2)
      _ = K ^ 2 := by simp
  nlinarith [h.1.bound_nonneg, h.rieszLower_pos]

private lemma norm_sum_sq_eq_re_double_sum [Fintype I] (x : I → ℂ) (v : I → ℂ) :
    ‖∑ j : I, x j * v j‖ ^ 2 =
      (∑ j : I, ∑ l : I, (star (x j) * x l) * (star (v j) * v l)).re := by
  have hsq : (‖∑ j : I, x j * v j‖ ^ 2 : ℝ) =
      (star (∑ j : I, x j * v j) * (∑ l : I, x l * v l)).re := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsq, star_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [star_mul']
  ring

private lemma integrable_sum_aux {ι E : Type*} [NormedAddCommGroup E] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ t, (∑ i ∈ s, f i t) ∂μ = ∑ i ∈ s, ∫ t, f i t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_star_mul_self_of_bdd {μ : Measure Ω}
    {φ : I → Ω → ℂ} (j : I) :
    ∫ t, star (φ j t) * φ j t ∂μ = ((∫ t, ‖φ j t‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hpt : ∀ t, star (φ j t) * φ j t = (RCLike.ofReal (‖φ j t‖ ^ 2) : ℂ) := fun t ↦ by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]
  simp_rw [hpt]
  simpa only [RCLike.ofReal_eq_complex_ofReal] using
    (integral_ofReal (𝕜 := ℂ) (f := fun t ↦ ‖φ j t‖ ^ 2) (μ := μ))

/-- Parseval identity for finite linear combinations of a $K$-bounded orthonormal function system
on a finite measure space: $\int \|\sum_j x_j \phi_j(t)\|^2 \, d\mu(t) = \sum_j \|x_j\|^2$. -/
theorem IsBoundedOrthonormalFunctionSystem.integral_norm_sum_sq [Fintype I] {μ : Measure Ω}
    [IsFiniteMeasure μ] {φ : I → Ω → ℂ} {K : ℝ}
    (h : IsBoundedOrthonormalFunctionSystem μ φ K) (x : I → ℂ) :
    ∫ t, ‖∑ j : I, x j * φ j t‖ ^ 2 ∂μ = ∑ j : I, ‖x j‖ ^ 2 := by
  have hint_term : ∀ j l : I,
      Integrable (fun t ↦ (star (x j) * x l) * (star (φ j t) * φ l t)) μ :=
    fun j l ↦ (integrable_star_mul_of_bdd h.1 j l).const_mul _
  have hint_inner : ∀ j : I,
      Integrable (fun t ↦ ∑ l : I, (star (x j) * x l) * (star (φ j t) * φ l t)) μ :=
    fun j ↦ integrable_sum_aux Finset.univ fun l _ ↦ hint_term j l
  have hint_all :
      Integrable (fun t ↦ ∑ j : I, ∑ l : I, (star (x j) * x l) * (star (φ j t) * φ l t)) μ :=
    integrable_sum_aux Finset.univ fun j _ ↦ hint_inner j
  simp_rw [norm_sum_sq_eq_re_double_sum]
  change ∫ t, Complex.reCLM (∑ j : I, ∑ l : I, (star (x j) * x l) * (star (φ j t) * φ l t)) ∂μ =
    ∑ j : I, ‖x j‖ ^ 2
  rw [ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_all]
  rw [integral_sum_aux Finset.univ fun j _ ↦ hint_inner j]
  simp_rw [integral_sum_aux Finset.univ fun l _ ↦ hint_term _ l, integral_const_mul]
  rw [Complex.reCLM_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.re_sum, Finset.sum_eq_single j]
  · rw [integral_star_mul_self_of_bdd j, h.2.2.1 j, Complex.ofReal_one, mul_one,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro l _ hlj
    rw [h.2.2.2 (Ne.symm hlj), mul_zero, Complex.zero_re]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Every $K$-bounded orthonormal function system on a finite measure space is a
$(K, 1, 1)$-bounded Riesz function system. -/
theorem IsBoundedOrthonormalFunctionSystem.toBoundedRiesz [Fintype I] {μ : Measure Ω}
    [IsFiniteMeasure μ] {φ : I → Ω → ℂ} {K : ℝ}
    (h : IsBoundedOrthonormalFunctionSystem μ φ K) :
    IsBoundedRieszFunctionSystem μ φ K 1 1 := by
  refine ⟨h.1, zero_lt_one, le_rfl, fun x ↦ ?_⟩
  rw [h.integral_norm_sum_sq x]
  simp

/-- Bridge from a real weighted bounded orthonormal system
(`MeasureTheory.IsBoundedOrthonormalSystem`) with weights bounded by $K$ to a complex
$K$-bounded orthonormal function system. -/
theorem isBoundedOrthonormalFunctionSystem_of_real {μ : Measure Ω} {ψ : I → Ω → ℝ} {w : I → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (h : MeasureTheory.IsBoundedOrthonormalSystem μ ψ w)
    (hw : ∀ j : I, w j ≤ K) :
    IsBoundedOrthonormalFunctionSystem μ (fun j t ↦ (ψ j t : ℂ)) K := by
  refine ⟨⟨hK, fun j ↦ Complex.continuous_ofReal.measurable.comp (h.measurable j),
    fun j t ↦ by simpa [Complex.norm_real] using (h.abs_le j t).trans (hw j)⟩,
    fun j ↦ (Complex.continuous_ofReal.measurable.comp (h.measurable j)).aestronglyMeasurable,
    ?_, ?_⟩
  · intro j
    simpa [Complex.norm_real, sq_abs] using h.integral_sq j
  · intro j l hjl
    have hpt : ∀ t, star (ψ j t : ℂ) * (ψ l t : ℂ) = (RCLike.ofReal (ψ j t * ψ l t) : ℂ) :=
      fun t ↦ by simp
    simp_rw [hpt]
    rw [integral_ofReal (𝕜 := ℂ), h.integral_mul_of_ne hjl]
    simp

end FunctionSystems

/-! ### 2. Population and Empirical Gram Matrices and Quadratic Forms -/

section GramMatrices

variable {Ω I : Type*}

/-- Population Gram matrix $G(\mu, \phi)_{j, l} = \int_\Omega \overline{\phi_j(s)} \phi_l(s) \,
d\mu(s)$. -/
def populationGramMatrix [MeasurableSpace Ω] (μ : Measure Ω) (φ : I → Ω → ℂ) : Matrix I I ℂ :=
  Matrix.of fun j l ↦ ∫ t, star (φ j t) * φ l t ∂μ

/-- Definitional expansion of `populationGramMatrix`. -/
lemma populationGramMatrix_def [MeasurableSpace Ω] (μ : Measure Ω) (φ : I → Ω → ℂ) :
    populationGramMatrix μ φ = Matrix.of fun j l ↦ ∫ t, star (φ j t) * φ l t ∂μ := by rfl

@[simp, grind =]
lemma populationGramMatrix_apply [MeasurableSpace Ω] (μ : Measure Ω) (φ : I → Ω → ℂ) (j l : I) :
    populationGramMatrix μ φ j l = ∫ t, star (φ j t) * φ l t ∂μ := by rfl

/-- Evaluation matrix $B(t)_{k, j} = \phi_j(t_k)$ for $m$ samples
$t : \mathrm{Fin}\, m \to \Omega$. -/
def evalMatrix {m : ℕ} (φ : I → Ω → ℂ) (t : Fin m → Ω) : Matrix (Fin m) I ℂ :=
  Matrix.of fun k j ↦ φ j (t k)

/-- Definitional expansion of `evalMatrix`. -/
lemma evalMatrix_def {m : ℕ} (φ : I → Ω → ℂ) (t : Fin m → Ω) :
    evalMatrix φ t = Matrix.of fun k j ↦ φ j (t k) := by rfl

@[simp, grind =]
lemma evalMatrix_apply {m : ℕ} (φ : I → Ω → ℂ) (t : Fin m → Ω) (k : Fin m) (j : I) :
    evalMatrix φ t k j = φ j (t k) := by rfl

/-- Normalized $m$-sample matrix $A(t) = m^{-1/2} B(t)$ with entries
$m^{-1/2} \phi_j(t_k)$. -/
def samplingMatrix {m : ℕ} (φ : I → Ω → ℂ) (t : Fin m → Ω) : Matrix (Fin m) I ℂ :=
  ((Real.sqrt (m : ℝ))⁻¹ : ℂ) • evalMatrix φ t

/-- Definitional expansion of `samplingMatrix`. -/
lemma samplingMatrix_def {m : ℕ} (φ : I → Ω → ℂ) (t : Fin m → Ω) :
    samplingMatrix φ t = ((Real.sqrt (m : ℝ))⁻¹ : ℂ) • evalMatrix φ t := by rfl

@[simp, grind =]
lemma samplingMatrix_apply {m : ℕ} (φ : I → Ω → ℂ) (t : Fin m → Ω) (k : Fin m) (j : I) :
    samplingMatrix φ t k j = ((Real.sqrt (m : ℝ))⁻¹ : ℂ) * φ j (t k) := by rfl

/-- Empirical Gram matrix $A(t)^* A(t) \in \mathbb{C}^{I \times I}$. -/
def empiricalGramMatrix {m : ℕ} (φ : I → Ω → ℂ) (t : Fin m → Ω) : Matrix I I ℂ :=
  (samplingMatrix φ t)ᴴ * samplingMatrix φ t

/-- Definitional expansion of `empiricalGramMatrix`. -/
lemma empiricalGramMatrix_def {m : ℕ} (φ : I → Ω → ℂ) (t : Fin m → Ω) :
    empiricalGramMatrix φ t = (samplingMatrix φ t)ᴴ * samplingMatrix φ t := by rfl

/-- Real-part Hermitian quadratic form $q_M(x) = \mathrm{Re}\,\langle x, M x \rangle$ on
$\mathbb{C}^I$. -/
def hermitianQuadForm [Fintype I] (M : Matrix I I ℂ) (x : I → ℂ) : ℝ :=
  (star x ⬝ᵥ M.mulVec x).re

/-- Definitional expansion of `hermitianQuadForm`. -/
lemma hermitianQuadForm_def [Fintype I] (M : Matrix I I ℂ) (x : I → ℂ) :
    hermitianQuadForm M x = (star x ⬝ᵥ M.mulVec x).re := by rfl

@[simp, grind =]
lemma hermitianQuadForm_zero_left [Fintype I] (x : I → ℂ) :
    hermitianQuadForm (0 : Matrix I I ℂ) x = 0 := by
  simp [hermitianQuadForm_def]

@[simp, grind =]
lemma hermitianQuadForm_zero_right [Fintype I] (M : Matrix I I ℂ) :
    hermitianQuadForm M 0 = 0 := by
  simp [hermitianQuadForm_def]

lemma hermitianQuadForm_sub_left [Fintype I] (M N : Matrix I I ℂ) (x : I → ℂ) :
    hermitianQuadForm (M - N) x = hermitianQuadForm M x - hermitianQuadForm N x := by
  simp [hermitianQuadForm_def, Matrix.sub_mulVec, dotProduct_sub]

lemma hermitianQuadForm_smul_real [Fintype I] (M : Matrix I I ℂ) (c : ℝ) (x : I → ℂ) :
    hermitianQuadForm M ((c : ℂ) • x) = c ^ 2 * hermitianQuadForm M x := by
  rw [hermitianQuadForm_def, hermitianQuadForm_def, Matrix.mulVec_smul, dotProduct_smul,
    star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have h2 : (c : ℂ) * ((c : ℂ) * (star x ⬝ᵥ M.mulVec x)) =
      ((c ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ M.mulVec x) := by push_cast; ring
  rw [h2, Complex.re_ofReal_mul]

lemma hermitianQuadForm_one [Fintype I] [DecidableEq I] (x : I → ℂ) :
    hermitianQuadForm (1 : Matrix I I ℂ) x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [hermitianQuadForm_def, Matrix.one_mulVec, dotProduct, Complex.re_sum]
  have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ j : I, ‖x j‖ ^ 2 := by
    simpa using PiLp.norm_sq_eq_of_L2 (fun _ : I ↦ ℂ) (WithLp.toLp 2 x)
  rw [hnorm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Squared evaluation profile $g_x(s) = \bigl\|\sum_{j \in I} x_j \phi_j(s)\bigr\|^2$ of a
function system $\phi$ at coefficient vector $x \in \mathbb{C}^I$. -/
def sqEvalProfile [Fintype I] (φ : I → Ω → ℂ) (x : I → ℂ) (s : Ω) : ℝ :=
  ‖∑ j : I, x j * φ j s‖ ^ 2

/-- Definitional expansion of `sqEvalProfile`. -/
lemma sqEvalProfile_def [Fintype I] (φ : I → Ω → ℂ) (x : I → ℂ) (s : Ω) :
    sqEvalProfile φ x s = ‖∑ j : I, x j * φ j s‖ ^ 2 := by rfl

@[simp, grind =]
lemma sqEvalProfile_zero [Fintype I] (φ : I → Ω → ℂ) (s : Ω) :
    sqEvalProfile φ 0 s = 0 := by
  simp [sqEvalProfile_def]

lemma sqEvalProfile_nonneg [Fintype I] (φ : I → Ω → ℂ) (x : I → ℂ) (s : Ω) :
    0 ≤ sqEvalProfile φ x s := sq_nonneg _

lemma evalMatrix_mulVec_apply [Fintype I] {m : ℕ} (φ : I → Ω → ℂ) (t : Fin m → Ω)
    (x : I → ℂ) (k : Fin m) :
    (evalMatrix φ t).mulVec x k = ∑ j : I, x j * φ j (t k) := by
  simp only [Matrix.mulVec, dotProduct, evalMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

lemma norm_evalMatrix_mulVec_apply_sq [Fintype I] {m : ℕ} (φ : I → Ω → ℂ) (t : Fin m → Ω)
    (x : I → ℂ) (k : Fin m) :
    ‖(evalMatrix φ t).mulVec x k‖ ^ 2 = sqEvalProfile φ x (t k) := by
  rw [evalMatrix_mulVec_apply, sqEvalProfile_def]

/-- The population Gram matrix of any function system $\phi : I \to \Omega \to \mathbb{C}$ is
Hermitian. -/
theorem populationGramMatrix_isHermitian [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : I → Ω → ℂ) :
    (populationGramMatrix μ φ).IsHermitian := by
  ext j l
  simp only [Matrix.conjTranspose_apply, populationGramMatrix_apply]
  rw [Complex.star_def, ← integral_conj]
  congr 1
  ext t
  simp [mul_comm]

/-- For a $K$-bounded orthonormal function system, the population Gram matrix equals the identity
matrix $I$. -/
theorem populationGramMatrix_eq_one [MeasurableSpace Ω] [DecidableEq I] {μ : Measure Ω}
    {φ : I → Ω → ℂ} {K : ℝ} (h : IsBoundedOrthonormalFunctionSystem μ φ K) :
    populationGramMatrix μ φ = 1 := by
  ext j l
  by_cases hjl : j = l
  · subst hjl
    simp only [populationGramMatrix_apply, Matrix.one_apply_eq]
    rw [integral_star_mul_self_of_bdd j, h.2.2.1 j, Complex.ofReal_one]
  · simp only [populationGramMatrix_apply, Matrix.one_apply_ne hjl]
    exact h.2.2.2 hjl

/-- The population Gram quadratic form equals $\int_\Omega |\sum_j x_j \phi_j(s)|^2 \, d\mu(s)$. -/
theorem hermitianQuadForm_populationGramMatrix [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsFiniteMeasure μ] {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) (x : I → ℂ) :
    hermitianQuadForm (populationGramMatrix μ φ) x = ∫ s, sqEvalProfile φ x s ∂μ := by
  have hint_term : ∀ j l : I,
      Integrable (fun s ↦ (star (x j) * x l) * (star (φ j s) * φ l s)) μ :=
    fun j l ↦ (integrable_star_mul_of_bdd hφ j l).const_mul _
  have hint_inner : ∀ j : I,
      Integrable (fun s ↦ ∑ l : I, (star (x j) * x l) * (star (φ j s) * φ l s)) μ :=
    fun j ↦ integrable_sum_aux Finset.univ fun l _ ↦ hint_term j l
  have hint_all :
      Integrable (fun s ↦ ∑ j : I, ∑ l : I, (star (x j) * x l) * (star (φ j s) * φ l s)) μ :=
    integrable_sum_aux Finset.univ fun j _ ↦ hint_inner j
  simp_rw [sqEvalProfile_def, norm_sum_sq_eq_re_double_sum]
  change hermitianQuadForm (populationGramMatrix μ φ) x =
    ∫ s, Complex.reCLM (∑ j : I, ∑ l : I, (star (x j) * x l) * (star (φ j s) * φ l s)) ∂μ
  rw [ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_all]
  rw [integral_sum_aux Finset.univ fun j _ ↦ hint_inner j]
  simp_rw [integral_sum_aux Finset.univ fun l _ ↦ hint_term _ l, integral_const_mul]
  rw [Complex.reCLM_apply, hermitianQuadForm_def]
  congr 1
  simp only [dotProduct, Matrix.mulVec, populationGramMatrix_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- For any complex matrix $A \in \mathbb{C}^{\mathrm{Fin}\, m \times I}$,
$q_{A^* A}(x) = \|A x\|_2^2$. -/
theorem hermitianQuadForm_conjTranspose_mul_self [Fintype I] {m : ℕ}
    (A : Matrix (Fin m) I ℂ) (x : I → ℂ) :
    hermitianQuadForm (Aᴴ * A) x = ‖WithLp.toLp 2 (A.mulVec x)‖ ^ 2 := by
  have hnorm : ‖WithLp.toLp 2 (A.mulVec x)‖ ^ 2 = ∑ k : Fin m, ‖(A.mulVec x) k‖ ^ 2 := by
    simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℂ) (WithLp.toLp 2 (A.mulVec x))
  rw [hermitianQuadForm_def, hnorm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The empirical Gram quadratic form equals the empirical mean of squared
evaluations: $q_{A(t)^* A(t)}(x) = \|A(t) x\|_2^2 = m^{-1} \sum_k |\sum_j x_j \phi_j(t_k)|^2$. -/
theorem hermitianQuadForm_empiricalGramMatrix [Fintype I] {m : ℕ}
    (φ : I → Ω → ℂ) (t : Fin m → Ω) (x : I → ℂ) :
    hermitianQuadForm (empiricalGramMatrix φ t) x =
      (m : ℝ)⁻¹ * ∑ k : Fin m, sqEvalProfile φ x (t k) := by
  rw [empiricalGramMatrix_def, hermitianQuadForm_conjTranspose_mul_self]
  have hnorm : ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec x)‖ ^ 2 =
      ∑ k : Fin m, ‖((samplingMatrix φ t).mulVec x) k‖ ^ 2 := by
    simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℂ)
      (WithLp.toLp 2 ((samplingMatrix φ t).mulVec x))
  rw [hnorm, samplingMatrix_def, Matrix.smul_mulVec]
  have hsq : ((Real.sqrt (m : ℝ))⁻¹) ^ 2 = (m : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  calc ∑ k : Fin m, ‖(((Real.sqrt (m : ℝ))⁻¹ : ℂ) • (evalMatrix φ t).mulVec x) k‖ ^ 2
      = ∑ k : Fin m, ((Real.sqrt (m : ℝ))⁻¹) ^ 2 * ‖(evalMatrix φ t).mulVec x k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    _ = (m : ℝ)⁻¹ * ∑ k : Fin m, sqEvalProfile φ x (t k) := by
        rw [← Finset.mul_sum, hsq]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ norm_evalMatrix_mulVec_apply_sq φ t x k

/-- Empirical-minus-population Gram quadratic form identity. -/
theorem hermitianQuadForm_empiricalGramMatrix_sub [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : ℕ} {φ : I → Ω → ℂ} {K : ℝ}
    (hφ : IsBoundedFunctionSystem φ K) (t : Fin m → Ω) (x : I → ℂ) :
    hermitianQuadForm (empiricalGramMatrix φ t - populationGramMatrix μ φ) x =
      (m : ℝ)⁻¹ * (∑ k : Fin m, sqEvalProfile φ x (t k)) - ∫ s, sqEvalProfile φ x s ∂μ := by
  rw [hermitianQuadForm_sub_left, hermitianQuadForm_empiricalGramMatrix φ t x,
    hermitianQuadForm_populationGramMatrix hφ x]

/-- Empirical-minus-identity Gram quadratic form identity:
$q_{A(t)^* A(t) - I}(x) = m^{-1} \sum_k |\sum_j x_j \phi_j(t_k)|^2 - \|x\|_2^2$. -/
theorem hermitianQuadForm_empiricalGramMatrix_sub_one [Fintype I] [DecidableEq I] {m : ℕ}
    (φ : I → Ω → ℂ) (t : Fin m → Ω) (x : I → ℂ) :
    hermitianQuadForm (empiricalGramMatrix φ t - 1) x =
      (m : ℝ)⁻¹ * (∑ k : Fin m, sqEvalProfile φ x (t k)) - ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [hermitianQuadForm_sub_left, hermitianQuadForm_empiricalGramMatrix φ t x,
    hermitianQuadForm_one x]

end GramMatrices

/-! ### 3. Sparse Empirical Gram Deviations, RIP Equivalence, and Measurability -/

section SparseGramDeviation

variable {Ω I : Type*}

/-- Uniform Gram deviation $\Delta_T(M) = \sup_{x \in T} |q_M(x)|$ over a subset
$T \subseteq \mathbb{C}^I$. -/
def gramDeviationSup [Fintype I] (M : Matrix I I ℂ) (T : Set (I → ℂ)) : ℝ :=
  sSup ((fun x : I → ℂ ↦ |hermitianQuadForm M x|) '' T)

/-- Definitional expansion of `gramDeviationSup`. -/
lemma gramDeviationSup_def [Fintype I] (M : Matrix I I ℂ) (T : Set (I → ℂ)) :
    gramDeviationSup M T = sSup ((fun x : I → ℂ ↦ |hermitianQuadForm M x|) '' T) := by rfl

@[simp, grind =]
lemma gramDeviationSup_empty [Fintype I] (M : Matrix I I ℂ) :
    gramDeviationSup M ∅ = 0 := by
  simp [gramDeviationSup_def]

/-- Sparse empirical Gram deviation $\Delta_s(A; G) = \sup_{x \in D_{s, I}} |q_{A^* A - G}(x)|$. -/
def sparseGramDeviation [Fintype I] {m : ℕ} (A : Matrix (Fin m) I ℂ) (G : Matrix I I ℂ)
    (s : ℕ) : ℝ :=
  gramDeviationSup (Aᴴ * A - G) (Matrix.complexSparseUnitBall s I)

/-- Definitional expansion of `sparseGramDeviation`. -/
lemma sparseGramDeviation_def [Fintype I] {m : ℕ} (A : Matrix (Fin m) I ℂ) (G : Matrix I I ℂ)
    (s : ℕ) :
    sparseGramDeviation A G s =
      gramDeviationSup (Aᴴ * A - G) (Matrix.complexSparseUnitBall s I) := by rfl

/-- Complex $s$-sparse restricted isometry constant
$\delta_s(A) = \sup_{\|x\|_0 \le s, \|x\|_2 \le 1} |\langle (A^* A - I) x, x \rangle|$. -/
def sparseRipConst [Fintype I] [DecidableEq I] {m : ℕ} (A : Matrix (Fin m) I ℂ) (s : ℕ) : ℝ :=
  sparseGramDeviation A 1 s

/-- Definitional expansion of `sparseRipConst`. -/
lemma sparseRipConst_def [Fintype I] [DecidableEq I] {m : ℕ} (A : Matrix (Fin m) I ℂ) (s : ℕ) :
    sparseRipConst A s = sparseGramDeviation A 1 s := by rfl

private lemma continuous_hermitianQuadForm [Fintype I] (M : Matrix I I ℂ) :
    Continuous (hermitianQuadForm M) := by
  have h1 : Continuous (fun x : I → ℂ ↦ star x ⬝ᵥ M.mulVec x) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    fun_prop
  exact Complex.continuous_re.comp h1

private lemma abs_hermitianQuadForm_le [Fintype I] (M : Matrix I I ℂ) (x : I → ℂ) :
    |hermitianQuadForm M x| ≤ (∑ j : I, ∑ l : I, ‖M j l‖) * ‖x‖ ^ 2 := by
  rw [hermitianQuadForm_def]
  have h1 : |(star x ⬝ᵥ M.mulVec x).re| ≤ ‖star x ⬝ᵥ M.mulVec x‖ := Complex.abs_re_le_norm _
  refine h1.trans ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  calc ‖∑ j : I, star (x j) * ∑ l : I, M j l * x l‖
      ≤ ∑ j : I, ‖star (x j) * ∑ l : I, M j l * x l‖ := norm_sum_le _ _
    _ ≤ ∑ j : I, ∑ l : I, ‖M j l‖ * ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_star]
        calc ‖x j‖ * ‖∑ l : I, M j l * x l‖
            ≤ ‖x j‖ * ∑ l : I, ‖M j l * x l‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
          _ = ∑ l : I, ‖x j‖ * (‖M j l‖ * ‖x l‖) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by rw [norm_mul]
          _ ≤ ∑ l : I, ‖M j l‖ * ‖x‖ ^ 2 := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have hxj : ‖x j‖ ≤ ‖x‖ := norm_le_pi_norm x j
              have hxl : ‖x l‖ ≤ ‖x‖ := norm_le_pi_norm x l
              have hmul : ‖x j‖ * ‖x l‖ ≤ ‖x‖ ^ 2 := by
                rw [sq]; exact mul_le_mul hxj hxl (norm_nonneg _) (norm_nonneg _)
              calc ‖x j‖ * (‖M j l‖ * ‖x l‖) = ‖M j l‖ * (‖x j‖ * ‖x l‖) := by ring
                _ ≤ ‖M j l‖ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
    _ = (∑ j : I, ∑ l : I, ‖M j l‖) * ‖x‖ ^ 2 := by
        simp_rw [← Finset.sum_mul]

/-- Boundedness above of the image $\{|q_M(x)| : x \in T\}$ for any bounded set
$T \subseteq \mathbb{C}^I$. -/
lemma bddAbove_abs_hermitianQuadForm_image [Fintype I] (M : Matrix I I ℂ) {T : Set (I → ℂ)}
    (hT : Bornology.IsBounded T) :
    BddAbove ((fun x : I → ℂ ↦ |hermitianQuadForm M x|) '' T) := by
  obtain ⟨R, hR⟩ := hT.subset_closedBall (0 : I → ℂ)
  refine ⟨(∑ j : I, ∑ l : I, ‖M j l‖) * (max R 0) ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hnx : ‖x‖ ≤ max R 0 := by
    have := mem_closedBall_zero_iff.mp (hR hx)
    exact this.trans (le_max_left R 0)
  exact (abs_hermitianQuadForm_le M x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnx 2)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

/-- `Matrix.complexSparseUnitBall s I` is bounded in `I → ℂ`. -/
lemma isBounded_complexSparseUnitBall [Fintype I] (s : ℕ) :
    Bornology.IsBounded (Matrix.complexSparseUnitBall s I) := by
  refine Metric.isBounded_iff_subset_closedBall (0 : I → ℂ) |>.mpr ⟨1, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have h1 : ‖x j‖ ^ 2 ≤ ∑ l : I, ‖x l‖ ^ 2 :=
    Finset.single_le_sum (f := fun l ↦ ‖x l‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ l : I, ‖x l‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    simpa using (PiLp.norm_sq_eq_of_L2 (fun _ : I ↦ ℂ) (WithLp.toLp 2 x)).symm
  have h3 : ‖x j‖ ^ 2 ≤ 1 :=
    h1.trans (h2.le.trans (by nlinarith [hx.2, norm_nonneg (WithLp.toLp 2 x)]))
  nlinarith [norm_nonneg (x j)]

/-- Nonnegativity of `gramDeviationSup` for any bounded set $T$. -/
lemma gramDeviationSup_nonneg [Fintype I] (M : Matrix I I ℂ) {T : Set (I → ℂ)}
    (hT : Bornology.IsBounded T) : 0 ≤ gramDeviationSup M T := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact (abs_nonneg _).trans (le_csSup (bddAbove_abs_hermitianQuadForm_image M hT) ⟨x, hx, rfl⟩)

/-- Nonnegativity of `sparseGramDeviation`. -/
lemma sparseGramDeviation_nonneg [Fintype I] {m : ℕ} (A : Matrix (Fin m) I ℂ)
    (G : Matrix I I ℂ) (s : ℕ) : 0 ≤ sparseGramDeviation A G s :=
  gramDeviationSup_nonneg (Aᴴ * A - G) (isBounded_complexSparseUnitBall s)

/-- Nonnegativity of `sparseRipConst`. -/
lemma sparseRipConst_nonneg [Fintype I] [DecidableEq I] {m : ℕ} (A : Matrix (Fin m) I ℂ)
    (s : ℕ) : 0 ≤ sparseRipConst A s :=
  sparseGramDeviation_nonneg A 1 s

/-- Exact equivalence between $\delta_s(A) \le \delta$ and the complex $(s, \delta)$-Restricted
Isometry Property (`Matrix.IsComplexRestrictedIsometry A s δ`) for $\delta \ge 0$. -/
theorem sparseRipConst_le_iff_isComplexRestrictedIsometry [Fintype I] [DecidableEq I] {m : ℕ}
    (A : Matrix (Fin m) I ℂ) (s : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sparseRipConst A s ≤ δ ↔ Matrix.IsComplexRestrictedIsometry A s δ := by
  have hquad : ∀ x : I → ℂ,
      hermitianQuadForm (Aᴴ * A - 1) x =
        ‖WithLp.toLp 2 (A.mulVec x)‖ ^ 2 - ‖WithLp.toLp 2 x‖ ^ 2 := fun x ↦ by
    rw [hermitianQuadForm_sub_left, hermitianQuadForm_conjTranspose_mul_self,
      hermitianQuadForm_one]
  constructor
  · intro hle
    refine ⟨hδ, fun x hx ↦ ?_⟩
    by_cases h0 : ‖WithLp.toLp 2 x‖ = 0
    · have hx0 : x = 0 := by
        have : WithLp.toLp 2 x = 0 := norm_eq_zero.mp h0
        simpa using congrArg WithLp.ofLp this
      subst hx0; simp
    · have hpos : 0 < ‖WithLp.toLp 2 x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      let c : ℝ := ‖WithLp.toLp 2 x‖⁻¹
      let u : I → ℂ := (c : ℂ) • x
      have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
        have : WithLp.toLp 2 u = (c : ℂ) • WithLp.toLp 2 x := rfl
        rw [this, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ h0]
      have hu_mem : u ∈ Matrix.complexSparseUnitBall s I :=
        ⟨hx.smul (c : ℂ), hu_norm.le⟩
      have hu_le : |hermitianQuadForm (Aᴴ * A - 1) u| ≤ δ :=
        (le_csSup (bddAbove_abs_hermitianQuadForm_image (Aᴴ * A - 1)
          (isBounded_complexSparseUnitBall s)) ⟨u, hu_mem, rfl⟩).trans hle
      rw [hermitianQuadForm_smul_real, abs_mul, abs_of_nonneg (sq_nonneg c), hquad] at hu_le
      have hscaled : |‖WithLp.toLp 2 (A.mulVec x)‖ ^ 2 - ‖WithLp.toLp 2 x‖ ^ 2| ≤
          δ * ‖WithLp.toLp 2 x‖ ^ 2 := by
        have hpos2 : 0 < ‖WithLp.toLp 2 x‖ ^ 2 := sq_pos_of_pos hpos
        have := mul_le_mul_of_nonneg_right hu_le hpos2.le
        have hc2 : c ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 = 1 := by
          dsimp only [c]; rw [inv_pow, inv_mul_cancel₀ hpos2.ne']
        calc |‖WithLp.toLp 2 (A.mulVec x)‖ ^ 2 - ‖WithLp.toLp 2 x‖ ^ 2|
            = c ^ 2 * |‖WithLp.toLp 2 (A.mulVec x)‖ ^ 2 - ‖WithLp.toLp 2 x‖ ^ 2| *
                ‖WithLp.toLp 2 x‖ ^ 2 := by
              rw [mul_right_comm, hc2, one_mul]
          _ ≤ δ * ‖WithLp.toLp 2 x‖ ^ 2 := this
      rw [abs_le] at hscaled
      constructor <;> linarith
  · intro hrip
    refine csSup_le ⟨0, ⟨0, Matrix.zero_mem_complexSparseUnitBall, by simp⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [hquad]
    have ⟨hlo, hhi⟩ := hrip.2 x hx.1
    have hnx2 : ‖WithLp.toLp 2 x‖ ^ 2 ≤ 1 := by
      nlinarith [hx.2, norm_nonneg (WithLp.toLp 2 x)]
    rw [abs_le]
    constructor <;> nlinarith [hδ, hnx2]

/-- Sphere-versus-ball equality for `sparseGramDeviation`: when $s \ge 1$ and $I$ is nonempty,
the supremum over the $s$-sparse unit ball equals the supremum over the $s$-sparse unit sphere. -/
theorem sparseGramDeviation_eq_sphere [Fintype I] [Nonempty I] {m : ℕ}
    (A : Matrix (Fin m) I ℂ) (G : Matrix I I ℂ) {s : ℕ} (hs : 1 ≤ s) :
    sparseGramDeviation A G s =
      gramDeviationSup (Aᴴ * A - G)
        {x : I → ℂ | Matrix.IsComplexSparseVec s x ∧ ‖WithLp.toLp 2 x‖ = 1} := by
  classical
  set M := Aᴴ * A - G
  set B := Matrix.complexSparseUnitBall s I
  set S := {x : I → ℂ | Matrix.IsComplexSparseVec s x ∧ ‖WithLp.toLp 2 x‖ = 1}
  have hSB : S ⊆ B := fun x hx ↦ ⟨hx.1, hx.2.le⟩
  obtain ⟨j₀⟩ := ‹Nonempty I›
  have hSne : S.Nonempty := by
    refine ⟨Pi.single j₀ (1 : ℂ), ?_, ?_⟩
    · refine Matrix.isComplexSparseVec_of_support_subset (T := {j₀}) ?_ (by simpa using hs)
      rw [Matrix.complexSparseSupport_subset_iff]
      intro j hj
      exact Pi.single_eq_of_ne (by simpa using hj) _
    · have hsq : ‖WithLp.toLp 2 (Pi.single j₀ (1 : ℂ) : I → ℂ)‖ ^ 2 = 1 := by
        have hL2 := PiLp.norm_sq_eq_of_L2 (fun _ : I ↦ ℂ)
          (WithLp.toLp 2 (Pi.single j₀ (1 : ℂ) : I → ℂ))
        rw [Finset.sum_eq_single j₀] at hL2
        · rw [hL2]; simp [Pi.single_eq_same]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single j₀ (1 : ℂ) : I → ℂ))]
  have hBdd : BddAbove ((fun x ↦ |hermitianQuadForm M x|) '' B) :=
    bddAbove_abs_hermitianQuadForm_image M (isBounded_complexSparseUnitBall s)
  have hSdd : BddAbove ((fun x ↦ |hermitianQuadForm M x|) '' S) :=
    hBdd.mono (image_mono hSB)
  apply le_antisymm
  · refine csSup_le ⟨0, ⟨0, Matrix.zero_mem_complexSparseUnitBall, by simp⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases h0 : ‖WithLp.toLp 2 x‖ = 0
    · have hx0 : x = 0 := by
        have : WithLp.toLp 2 x = 0 := norm_eq_zero.mp h0
        simpa using congrArg WithLp.ofLp this
      subst hx0
      simp only [hermitianQuadForm_zero_right, abs_zero]
      obtain ⟨y, hy⟩ := hSne
      exact (abs_nonneg _).trans (le_csSup hSdd ⟨y, hy, rfl⟩)
    · have hpos : 0 < ‖WithLp.toLp 2 x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      let c : ℝ := ‖WithLp.toLp 2 x‖⁻¹
      let u : I → ℂ := (c : ℂ) • x
      have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
        have : WithLp.toLp 2 u = (c : ℂ) • WithLp.toLp 2 x := rfl
        rw [this, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ h0]
      have hu_mem : u ∈ S := ⟨hx.1.smul (c : ℂ), hu_norm⟩
      have hxeq : x = (‖WithLp.toLp 2 x‖ : ℂ) • u := by
        ext j
        simp only [u, c, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
        have : ((‖WithLp.toLp 2 x‖ : ℂ) * ((‖WithLp.toLp 2 x‖⁻¹ : ℝ) : ℂ)) = 1 := by
          norm_cast; exact mul_inv_cancel₀ h0
        rw [this, one_mul]
      have hle : |hermitianQuadForm M x| ≤ |hermitianQuadForm M u| := by
        conv_lhs => rw [hxeq]
        rw [hermitianQuadForm_smul_real, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hnx2 : ‖WithLp.toLp 2 x‖ ^ 2 ≤ 1 := by
          nlinarith [hx.2, norm_nonneg (WithLp.toLp 2 x)]
        exact mul_le_of_le_one_left (abs_nonneg _) hnx2
      exact hle.trans (le_csSup hSdd ⟨u, hu_mem, rfl⟩)
  · exact csSup_le_csSup hBdd (hSne.image _) (image_mono hSB)

/-- Dense-subset invariance of `gramDeviationSup` for any bounded $T \subseteq \mathbb{C}^I$. -/
theorem gramDeviationSup_eq_dense [Fintype I] (M : Matrix I I ℂ) {T D : Set (I → ℂ)}
    (hT : Bornology.IsBounded T) (hDT : D ⊆ T) (hdense : T ⊆ closure D) :
    gramDeviationSup M T = gramDeviationSup M D := by
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · have hTe : T = ∅ := Set.eq_empty_of_subset_empty (hdense.trans (by simp))
    simp [hTe]
  · have hBddT : BddAbove ((fun x ↦ |hermitianQuadForm M x|) '' T) :=
      bddAbove_abs_hermitianQuadForm_image M hT
    have hBddD : BddAbove ((fun x ↦ |hermitianQuadForm M x|) '' D) :=
      hBddT.mono (image_mono hDT)
    apply le_antisymm
    · refine csSup_le ((hDne.mono hDT).image _) ?_
      rintro _ ⟨x, hxT, rfl⟩
      have hcont : Continuous (fun y : I → ℂ ↦ |hermitianQuadForm M y|) :=
        continuous_abs.comp (continuous_hermitianQuadForm M)
      have hclosed : IsClosed {y : I → ℂ | |hermitianQuadForm M y| ≤ gramDeviationSup M D} :=
        isClosed_le hcont continuous_const
      have hDsub : D ⊆ {y : I → ℂ | |hermitianQuadForm M y| ≤ gramDeviationSup M D} :=
        fun y hyD ↦ le_csSup hBddD ⟨y, hyD, rfl⟩
      exact closure_minimal hDsub hclosed (hdense hxT)
    · exact csSup_le_csSup hBddT (hDne.image _) (image_mono hDT)

private lemma measurable_hermitianQuadForm_empiricalGram_sub [MeasurableSpace Ω] [Fintype I]
    {m : ℕ} {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) (G : Matrix I I ℂ)
    (x : I → ℂ) :
    Measurable (fun t : Fin m → Ω ↦
      |hermitianQuadForm (empiricalGramMatrix φ t - G) x|) := by
  have h1 : Measurable (fun t : Fin m → Ω ↦ hermitianQuadForm (empiricalGramMatrix φ t) x) := by
    have heq : (fun t : Fin m → Ω ↦ hermitianQuadForm (empiricalGramMatrix φ t) x) =
        fun t ↦ ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec x)‖ ^ 2 := by
      ext t; exact hermitianQuadForm_conjTranspose_mul_self _ _
    rw [heq]
    have hnorm : (fun t : Fin m → Ω ↦ ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec x)‖ ^ 2) =
        fun t ↦ ∑ k : Fin m, ‖((samplingMatrix φ t).mulVec x) k‖ ^ 2 := by
      ext t
      simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℂ)
        (WithLp.toLp 2 ((samplingMatrix φ t).mulVec x))
    rw [hnorm]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    have hk : Measurable (fun t : Fin m → Ω ↦ ((samplingMatrix φ t).mulVec x) k) := by
      simp only [Matrix.mulVec, dotProduct, samplingMatrix_apply]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact (measurable_const.mul ((hφ.measurable j).comp (measurable_pi_apply k))).mul
        measurable_const
    exact hk.norm.pow_const 2
  have hsub : (fun t : Fin m → Ω ↦ |hermitianQuadForm (empiricalGramMatrix φ t - G) x|) =
      fun t ↦ |hermitianQuadForm (empiricalGramMatrix φ t) x - hermitianQuadForm G x| := by
    ext t; rw [hermitianQuadForm_sub_left]
  rw [hsub]
  exact continuous_abs.measurable.comp (h1.sub measurable_const)

/-- Borel measurability of $t \mapsto \Delta_T(A(t)^* A(t) - G)$ on $\Omega^m$ for any bounded
subset $T \subseteq \mathbb{C}^I$ and any $K$-bounded function system $\phi$. -/
theorem measurable_gramDeviationSup [MeasurableSpace Ω] [Fintype I] {m : ℕ} {φ : I → Ω → ℂ}
    {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) (G : Matrix I I ℂ) {T : Set (I → ℂ)}
    (hT : Bornology.IsBounded T) :
    Measurable (fun t : Fin m → Ω ↦ gramDeviationSup (empiricalGramMatrix φ t - G) T) := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp [measurable_const]
  · obtain ⟨D, hDcount, hDT, hDdense⟩ := TopologicalSpace.exists_countable_dense_subset T
    have heq : (fun t : Fin m → Ω ↦ gramDeviationSup (empiricalGramMatrix φ t - G) T) =
        fun t ↦ ⨆ x : D, |hermitianQuadForm (empiricalGramMatrix φ t - G) x.1| := by
      ext t
      rw [gramDeviationSup_eq_dense _ hT hDT hDdense, gramDeviationSup_def, iSup]
      congr 1
      ext r
      simp
    rw [heq]
    have : Countable D := hDcount.to_subtype
    exact Measurable.iSup fun x : D ↦
      measurable_hermitianQuadForm_empiricalGram_sub hφ G x.1

/-- Borel measurability of the sparse empirical Gram deviation $t \mapsto \Delta_s(A(t); G)$. -/
theorem measurable_sparseGramDeviation [MeasurableSpace Ω] [Fintype I] {m : ℕ} {φ : I → Ω → ℂ}
    {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) (G : Matrix I I ℂ) (s : ℕ) :
    Measurable (fun t : Fin m → Ω ↦ sparseGramDeviation (samplingMatrix φ t) G s) := by
  simpa only [sparseGramDeviation_def, ← empiricalGramMatrix_def] using
    measurable_gramDeviationSup hφ G (isBounded_complexSparseUnitBall s)

/-- Borel measurability of the sparse restricted isometry constant $t \mapsto \delta_s(A(t))$. -/
theorem measurable_sparseRipConst [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {m : ℕ}
    {φ : I → Ω → ℂ} {K : ℝ} (hφ : IsBoundedFunctionSystem φ K) (s : ℕ) :
    Measurable (fun t : Fin m → Ω ↦ sparseRipConst (samplingMatrix φ t) s) :=
  measurable_sparseGramDeviation hφ 1 s

end SparseGramDeviation

/-! ### 4. Quadratic Evaluation Lipschitz Comparison (Foucart--Rauhut, Lemma 12.24) -/

section LipschitzComparison

variable {Ω I : Type*}

/-- **Quadratic evaluation Lipschitz comparison** (Foucart--Rauhut, Lemma 12.24;
Rudelson--Vershynin, Lemma 3.6): for $\beta \ge 0$ and $x, y \in \mathbb{C}^I$ with
$\|A(t) x\|_2 \le \beta$ and $\|A(t) y\|_2 \le \beta$,
$d_{2, t}(g_x, g_y) \le 2 \beta \|B(t) (x - y)\|_\infty$. -/
theorem empiricalL2Dist_sqEvalProfile_le [Fintype I] {m : ℕ}
    (φ : I → Ω → ℂ) (t : Fin m → Ω) {β : ℝ} (hβ : 0 ≤ β) {x y : I → ℂ}
    (hx : ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec x)‖ ≤ β)
    (hy : ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec y)‖ ≤ β) :
    ProbabilityTheory.empiricalL2Dist t (sqEvalProfile φ x) (sqEvalProfile φ y) ≤
      2 * β * Matrix.rowMaxSeminorm (evalMatrix φ t) (x - y) := by
  set B := evalMatrix φ t
  set D := Matrix.rowMaxSeminorm B (x - y)
  have hD : 0 ≤ D := Matrix.rowMaxSeminorm_nonneg B (x - y)
  have hsq_x : (m : ℝ)⁻¹ * ∑ k : Fin m, ‖B.mulVec x k‖ ^ 2 ≤ β ^ 2 := by
    have h1 := hermitianQuadForm_empiricalGramMatrix φ t x
    rw [empiricalGramMatrix_def, hermitianQuadForm_conjTranspose_mul_self] at h1
    have h2 : ∑ k : Fin m, ‖B.mulVec x k‖ ^ 2 = ∑ k : Fin m, sqEvalProfile φ x (t k) :=
      Finset.sum_congr rfl fun k _ ↦ norm_evalMatrix_mulVec_apply_sq φ t x k
    rw [h2, ← h1]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hsq_y : (m : ℝ)⁻¹ * ∑ k : Fin m, ‖B.mulVec y k‖ ^ 2 ≤ β ^ 2 := by
    have h1 := hermitianQuadForm_empiricalGramMatrix φ t y
    rw [empiricalGramMatrix_def, hermitianQuadForm_conjTranspose_mul_self] at h1
    have h2 : ∑ k : Fin m, ‖B.mulVec y k‖ ^ 2 = ∑ k : Fin m, sqEvalProfile φ y (t k) :=
      Finset.sum_congr rfl fun k _ ↦ norm_evalMatrix_mulVec_apply_sq φ t y k
    rw [h2, ← h1]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hpt : ∀ k : Fin m,
      (sqEvalProfile φ x (t k) - sqEvalProfile φ y (t k)) ^ 2 ≤
        D ^ 2 * (2 * ‖B.mulVec x k‖ ^ 2 + 2 * ‖B.mulVec y k‖ ^ 2) := by
    intro k
    rw [← norm_evalMatrix_mulVec_apply_sq φ t x k, ← norm_evalMatrix_mulVec_apply_sq φ t y k]
    set a := ‖B.mulVec x k‖
    set b := ‖B.mulVec y k‖
    have hab : |a - b| ≤ D := by
      have h1 : |a - b| ≤ ‖B.mulVec x k - B.mulVec y k‖ := abs_norm_sub_norm_le _ _
      have h2 : B.mulVec x k - B.mulVec y k = (B.mulVec (x - y)) k := by
        rw [Matrix.mulVec_sub]; rfl
      rw [h2] at h1
      exact h1.trans (norm_le_pi_norm (B.mulVec (x - y)) k)
    have hdiff : (a ^ 2 - b ^ 2) ^ 2 = (a - b) ^ 2 * (a + b) ^ 2 := by ring
    have hab2 : (a - b) ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hsum2 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    rw [hdiff]
    exact mul_le_mul hab2 hsum2 (sq_nonneg _) (sq_nonneg _)
  rw [ProbabilityTheory.empiricalL2Dist_def, ProbabilityTheory.empiricalExpectation_def]
  simp only [Fintype.card_fin]
  have hmean : (m : ℝ)⁻¹ * ∑ k : Fin m, (sqEvalProfile φ x (t k) - sqEvalProfile φ y (t k)) ^ 2 ≤
      (2 * β * D) ^ 2 := by
    calc (m : ℝ)⁻¹ * ∑ k : Fin m, (sqEvalProfile φ x (t k) - sqEvalProfile φ y (t k)) ^ 2
        ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, D ^ 2 * (2 * ‖B.mulVec x k‖ ^ 2 + 2 * ‖B.mulVec y k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpt k)
            (inv_nonneg.mpr (Nat.cast_nonneg m))
      _ = D ^ 2 * (2 * ((m : ℝ)⁻¹ * ∑ k : Fin m, ‖B.mulVec x k‖ ^ 2) +
            2 * ((m : ℝ)⁻¹ * ∑ k : Fin m, ‖B.mulVec y k‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ D ^ 2 * (2 * β ^ 2 + 2 * β ^ 2) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg D)
      _ = (2 * β * D) ^ 2 := by ring
  calc Real.sqrt ((m : ℝ)⁻¹ * ∑ k : Fin m, (sqEvalProfile φ x (t k) - sqEvalProfile φ y (t k)) ^ 2)
      ≤ Real.sqrt ((2 * β * D) ^ 2) := Real.sqrt_le_sqrt hmean
    _ = 2 * β * D := Real.sqrt_sq (by positivity)

/-- Bootstrap empirical norm bound on $D_{s, I}$ for a $(K, R_1, R_2)$-bounded Riesz function
system: every $z \in D_{s, I}$ satisfies $\|A(t) z\|_2 \le \sqrt{R_2^2 + \Delta_s(A(t); G)}$. -/
theorem norm_samplingMatrix_mulVec_le_sqrt_add [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : ℕ} {φ : I → Ω → ℂ} {K R₁ R₂ : ℝ}
    (h : IsBoundedRieszFunctionSystem μ φ K R₁ R₂) (t : Fin m → Ω) {s : ℕ} {z : I → ℂ}
    (hz : z ∈ Matrix.complexSparseUnitBall s I) :
    ‖WithLp.toLp 2 ((samplingMatrix φ t).mulVec z)‖ ≤
      Real.sqrt (R₂ ^ 2 +
        sparseGramDeviation (samplingMatrix φ t) (populationGramMatrix μ φ) s) := by
  set A := samplingMatrix φ t
  set G := populationGramMatrix μ φ
  have hq : ‖WithLp.toLp 2 (A.mulVec z)‖ ^ 2 =
      hermitianQuadForm G z + hermitianQuadForm (Aᴴ * A - G) z := by
    rw [hermitianQuadForm_sub_left, hermitianQuadForm_conjTranspose_mul_self]; ring
  have hGz : hermitianQuadForm G z ≤ R₂ ^ 2 := by
    rw [hermitianQuadForm_populationGramMatrix h.1 z]
    have hnorm : ∑ j : I, ‖z j‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := by
      simpa using (PiLp.norm_sq_eq_of_L2 (fun _ : I ↦ ℂ) (WithLp.toLp 2 z)).symm
    have hnz2 : ‖WithLp.toLp 2 z‖ ^ 2 ≤ 1 := by
      nlinarith [hz.2, norm_nonneg (WithLp.toLp 2 z)]
    have hup := (h.2.2.2 z).2
    rw [hnorm] at hup
    exact hup.trans (mul_le_of_le_one_right (sq_nonneg R₂) hnz2)
  have hdev : hermitianQuadForm (Aᴴ * A - G) z ≤ sparseGramDeviation A G s :=
    (le_abs_self _).trans <|
      le_csSup (bddAbove_abs_hermitianQuadForm_image (Aᴴ * A - G)
        (isBounded_complexSparseUnitBall s)) ⟨z, hz, rfl⟩
  have hsq : ‖WithLp.toLp 2 (A.mulVec z)‖ ^ 2 ≤ R₂ ^ 2 + sparseGramDeviation A G s := by
    linarith
  calc ‖WithLp.toLp 2 (A.mulVec z)‖
      = Real.sqrt (‖WithLp.toLp 2 (A.mulVec z)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (R₂ ^ 2 + sparseGramDeviation A G s) := Real.sqrt_le_sqrt hsq

end LipschitzComparison

/-! ### 5. Non-Vacuity and Sharpness Checks (Private) -/

section Checks

private example :
    ∃ (μ : Measure (Fin 2)) (_ : IsProbabilityMeasure μ) (φ : Fin 2 → Fin 2 → ℂ),
      IsBoundedOrthonormalFunctionSystem μ φ 1 ∧
      populationGramMatrix μ φ = 1 ∧
      sparseRipConst (samplingMatrix φ id) 2 = 0 := by
  let p : PMF (Fin 2) :=
    PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
      (by rw [Fin.sum_univ_two, ENNReal.add_halves])
  let μ : Measure (Fin 2) := p.toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure p
  have hreal : ∀ i : Fin 2, μ.real {i} = 1 / 2 := fun i ↦ by
    simp [μ, Measure.real, p]
  let φ : Fin 2 → Fin 2 → ℂ := fun j t ↦ if j = 1 ∧ t = 1 then (-1 : ℂ) else 1
  have hbos : IsBoundedOrthonormalFunctionSystem μ φ 1 := by
    refine ⟨⟨zero_le_one, fun _ ↦ measurable_of_finite _, fun j t ↦ ?_⟩,
      fun _ ↦ (measurable_of_finite _).aestronglyMeasurable, ?_, ?_⟩
    · fin_cases j <;> fin_cases t <;> simp [φ]
    · intro j
      rw [integral_fintype Integrable.of_finite]
      fin_cases j
      · simp [φ, hreal]
      · simp only [φ, Fin.sum_univ_two, hreal, Fin.isValue, zero_ne_one, and_false, ↓reduceIte,
          norm_one, one_pow, smul_eq_mul, mul_one]
        norm_num
    · intro j l hjl
      rw [integral_fintype Integrable.of_finite]
      fin_cases j <;> fin_cases l <;> simp [φ, Fin.sum_univ_two, hreal] at hjl ⊢
  refine ⟨μ, inferInstance, φ, hbos, populationGramMatrix_eq_one hbos, ?_⟩
  apply le_antisymm
  · rw [sparseRipConst_le_iff_isComplexRestrictedIsometry _ _ le_rfl]
    refine ⟨le_rfl, fun x _ ↦ ?_⟩
    have hnorm : ‖WithLp.toLp 2 ((samplingMatrix φ id).mulVec x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
      have h1 := hermitianQuadForm_empiricalGramMatrix φ id x
      rw [empiricalGramMatrix_def, hermitianQuadForm_conjTranspose_mul_self] at h1
      rw [h1]
      have h2 : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ j : Fin 2, ‖x j‖ ^ 2 := by
        simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ) (WithLp.toLp 2 x)
      rw [h2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [sqEvalProfile_def, id_eq, Fin.sum_univ_two, φ]
      norm_num [Complex.normSq_apply, Complex.sq_norm]
      ring
    simp [hnorm]
  · exact sparseRipConst_nonneg _ _

end Checks

end PaperLib.Statistics.HighDimensional.BoundedRiesz
