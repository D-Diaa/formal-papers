/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.MatrixLaplacian
public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.FunctionalLimit.PathConvergence
public import PaperLib.Probability.MarkovProcess.PathLawFamily

import PaperLib.Probability.Diffusion.FellerDiffusion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Stroock–Varadhan Martingale Problem Uniqueness for Uniformly Elliptic Diffusions

This module formalizes the canonical continuous-path Stroock–Varadhan martingale problem uniqueness
theory for uniformly elliptic, bounded-coefficient multivariate diffusions on Euclidean coordinates
and on Euclidean matrix-metric Riemannian manifolds `(EuclideanSpace ℝ (Fin n), g)`:

1. **Test domains and continuous-path extraction**:
   `ProbabilityTheory.CompactSupportC2Domain`, `ProbabilityTheory.BoundedC2Domain`, the
   inclusion `compactSupportC2Domain_subset_boundedC2Domain` on proper normed spaces, and the
   canonical continuous trajectory map `ProbabilityTheory.continuousPathOf` with Borel
   measurability / a.e.-measurability from adaptedness and sample-path continuity.
2. **Uniformly elliptic bounded diffusion coefficients and coordinate Riemannian Brownian motion**:
   `ProbabilityTheory.IsUniformlyEllipticBoundedDiffusion`, the coordinate divergence-form drift
   `ProbabilityTheory.laplaceBeltramiDrift`, the exact representation
   `(1 / 2) * Δ_g f = multivariateDiffusionGenerator (laplaceBeltramiDrift g) g⁻¹ f`, and the
   canonical predicate `ProbabilityTheory.IsEuclideanRiemannianBrownianMotion` on
   `TauCeti.WithMetric (matrixRiemannianMetric ...)`.
3. **Standard Lean axioms base cases and uniform-ellipticity sharpness**:
   zero-dimensional singleton path-law uniqueness
   (`stroock_varadhan_martingale_problem_uniqueness_fin_zero`),
   constant identity-coefficient uniform ellipticity verification
   (`isUniformlyEllipticBoundedDiffusion_zero_one`), and a Peano ODE non-uniqueness
   counterexample showing that dropping uniform ellipticity (`0 < lam`) breaks martingale-problem
   uniqueness even for bounded continuous coefficients
   (`exists_not_unique_martingaleProblem_of_not_uniformlyElliptic`).
4. **Canonical Stroock–Varadhan uniqueness megatheorem and Riemannian Brownian corollaries**:
   the Stroock–Varadhan multidimensional martingale problem uniqueness theorem
   (`ProbabilityTheory.stroock_varadhan_martingale_problem_uniqueness`, Stroock–Varadhan 1979,
   Theorem 7.2.1 & Corollary 6.2.4) together with `@[megatheorem_corollary]` consequences for
   `BoundedC2Domain`, `EuclideanSpace ℝ (Fin n)`, Riemannian Brownian motions, and generator
   identification.

## Main declarations

* `ProbabilityTheory.CompactSupportC2Domain`, `ProbabilityTheory.BoundedC2Domain`,
  `ProbabilityTheory.compactSupportC2Domain_subset_boundedC2Domain`.
* `ProbabilityTheory.continuousPathOf`, `ProbabilityTheory.aemeasurable_continuousPathOf`,
  `ProbabilityTheory.measurable_continuousPathOf`.
* `ProbabilityTheory.IsUniformlyEllipticBoundedDiffusion`,
  `ProbabilityTheory.laplaceBeltramiDrift`,
  `ProbabilityTheory.laplaceBeltramiDrift_eq_of_det_eq_const`,
  `ProbabilityTheory.half_laplaceBeltrami_eq_multivariateDiffusionGenerator`,
  `ProbabilityTheory.IsEuclideanRiemannianBrownianMotion`.
* `ProbabilityTheory.stroock_varadhan_martingale_problem_uniqueness_fin_zero`,
  `ProbabilityTheory.isUniformlyEllipticBoundedDiffusion_zero_one`,
  `ProbabilityTheory.exists_not_unique_martingaleProblem_of_not_uniformlyElliptic`.
* `ProbabilityTheory.stroock_varadhan_martingale_problem_uniqueness`,
  `ProbabilityTheory.eq_of_isMartingaleProblemSolution_boundedC2`,
  `ProbabilityTheory.eq_of_isMartingaleProblemSolution_euclidean`,
  `ProbabilityTheory.eq_of_isEuclideanRiemannianBrownianMotion`,
  `ProbabilityTheory.eq_isEuclideanRiemannianBrownianMotion_of_generator_eq`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Smooth Test-Function Domains and Continuous Path Extraction -/

section DomainsAndPaths

/-- The set $C^2_c(E)$ of twice continuously differentiable real-valued functions on a real normed
space $E$ with compact support. -/
def CompactSupportC2Domain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E → ℝ) :=
  {f | ContDiff ℝ 2 f ∧ HasCompactSupport f}

/-- Definitional unfolding of `ProbabilityTheory.CompactSupportC2Domain`. -/
theorem compactSupportC2Domain_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CompactSupportC2Domain E = {f | ContDiff ℝ 2 f ∧ HasCompactSupport f} := by rfl

/-- Membership characterization for `ProbabilityTheory.CompactSupportC2Domain`. -/
@[simp, grind =]
theorem mem_compactSupportC2Domain_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} :
    f ∈ CompactSupportC2Domain E ↔ ContDiff ℝ 2 f ∧ HasCompactSupport f := Iff.rfl

/-- The set $C^2_b(E)$ of twice continuously differentiable real-valued functions on a real normed
space $E$ whose values and first and second Fréchet derivatives are uniformly bounded. -/
def BoundedC2Domain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E → ℝ) :=
  {f | ContDiff ℝ 2 f ∧ (∃ M₀ : ℝ, ∀ x, |f x| ≤ M₀) ∧
    (∃ M₁ : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) ∧
    (∃ M₂ : ℝ, ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂)}

/-- Definitional unfolding of `ProbabilityTheory.BoundedC2Domain`. -/
theorem boundedC2Domain_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    BoundedC2Domain E =
      {f | ContDiff ℝ 2 f ∧ (∃ M₀ : ℝ, ∀ x, |f x| ≤ M₀) ∧
        (∃ M₁ : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) ∧
        (∃ M₂ : ℝ, ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂)} := by rfl

/-- Membership characterization for `ProbabilityTheory.BoundedC2Domain`. -/
@[simp, grind =]
theorem mem_boundedC2Domain_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} :
    f ∈ BoundedC2Domain E ↔
      ContDiff ℝ 2 f ∧ (∃ M₀ : ℝ, ∀ x, |f x| ≤ M₀) ∧
        (∃ M₁ : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) ∧
        (∃ M₂ : ℝ, ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂) := Iff.rfl

private lemma exists_norm_le_of_continuous_hasCompactSupport
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : E → F} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ∃ M : ℝ, ∀ x : E, ‖g x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hg_supp.isCompact.bddAbove_image hg_cont.norm.continuousOn
  refine ⟨max C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

/-- On any real normed space, every compactly supported $C^2$ function belongs to $C^2_b$. -/
theorem compactSupportC2Domain_subset_boundedC2Domain
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CompactSupportC2Domain E ⊆ BoundedC2Domain E := by
  intro f ⟨hf2, hfsupp⟩
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf2.fderiv_right (m := 1) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := exists_norm_le_of_continuous_hasCompactSupport hf2.continuous hfsupp
  obtain ⟨M₁, hM₁⟩ := exists_norm_le_of_continuous_hasCompactSupport
    hf1.continuous (hfsupp.fderiv ℝ)
  obtain ⟨M₂, hM₂⟩ := exists_norm_le_of_continuous_hasCompactSupport
    (hf1.continuous_fderiv one_ne_zero) ((hfsupp.fderiv ℝ).fderiv ℝ)
  exact ⟨hf2, ⟨M₀, fun x ↦ by simpa [Real.norm_eq_abs] using hM₀ x⟩, ⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩

/-- Canonical continuous-path representative of a stochastic process `X : ℝ≥0 → Ω → E`: at every
`om` whose sample path `t ↦ X t om` is continuous it returns that path in `C(ℝ≥0, E)`, defaulting
to the constant trajectory at `X 0 om` otherwise. -/
def continuousPathOf {Ω E : Type*} [TopologicalSpace E] (X : ℝ≥0 → Ω → E) (om : Ω) :
    C(ℝ≥0, E) :=
  @dite _ (Continuous (fun t ↦ X t om)) (Classical.propDecidable _)
    (fun h ↦ ⟨fun t ↦ X t om, h⟩)
    (fun _ ↦ ContinuousMap.const ℝ≥0 (X 0 om))

/-- Definitional unfolding of `ProbabilityTheory.continuousPathOf`. -/
theorem continuousPathOf_def {Ω E : Type*} [TopologicalSpace E] (X : ℝ≥0 → Ω → E) (om : Ω) :
    continuousPathOf X om =
      @dite _ (Continuous (fun t ↦ X t om)) (Classical.propDecidable _)
        (fun h ↦ ⟨fun t ↦ X t om, h⟩)
        (fun _ ↦ ContinuousMap.const ℝ≥0 (X 0 om)) := by rfl

/-- When `t ↦ X t om` is continuous, `continuousPathOf X om` equals the exact trajectory. -/
theorem continuousPathOf_eq_of_continuous {Ω E : Type*} [TopologicalSpace E]
    {X : ℝ≥0 → Ω → E} {om : Ω} (hom : Continuous (fun t ↦ X t om)) :
    continuousPathOf X om = ⟨fun t ↦ X t om, hom⟩ := by
  simp only [continuousPathOf_def, hom, ↓reduceDIte]

/-- Pointwise evaluation of `continuousPathOf X om` at `t` when `t ↦ X t om` is continuous. -/
theorem continuousPathOf_apply_of_continuous {Ω E : Type*} [TopologicalSpace E]
    {X : ℝ≥0 → Ω → E} {om : Ω} (hom : Continuous (fun t ↦ X t om)) (t : ℝ≥0) :
    continuousPathOf X om t = X t om := by
  simp [continuousPathOf_eq_of_continuous hom]

/-- At `t = 0`, `continuousPathOf X om 0 = X 0 om` unconditionally. -/
@[simp, grind =]
theorem continuousPathOf_zero {Ω E : Type*} [TopologicalSpace E]
    (X : ℝ≥0 → Ω → E) (om : Ω) :
    continuousPathOf X om 0 = X 0 om := by
  by_cases hom : Continuous (fun t ↦ X t om)
  · simp [continuousPathOf_apply_of_continuous hom]
  · simp [continuousPathOf_def, hom]

/-- If every time marginal `X t` is measurable and `X` has almost surely continuous sample paths,
then `continuousPathOf X : Ω → C(ℝ≥0, E)` is `P`-a.e. measurable. -/
theorem aemeasurable_continuousPathOf {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {X : ℝ≥0 → Ω → E}
    (hX_meas : ∀ t : ℝ≥0, Measurable (X t))
    (hX_cont : ∀ᵐ om ∂P, Continuous (fun t ↦ X t om)) :
    AEMeasurable (continuousPathOf X) P := by
  rw [ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ]
  intro t _
  refine (hX_meas t).aemeasurable.congr ?_
  filter_upwards [hX_cont] with om hom
  exact (continuousPathOf_apply_of_continuous hom t).symm

/-- If every time marginal `X t` is measurable and every sample path of `X` is continuous, then
`continuousPathOf X : Ω → C(ℝ≥0, E)` is Borel measurable. -/
theorem measurable_continuousPathOf {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {X : ℝ≥0 → Ω → E}
    (hX_meas : ∀ t : ℝ≥0, Measurable (X t))
    (hX_cont : ∀ om, Continuous (fun t ↦ X t om)) :
    Measurable (continuousPathOf X) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _
  have heq : (fun om ↦ continuousPathOf X om t) = X t := funext fun om ↦
    continuousPathOf_apply_of_continuous (hX_cont om) t
  rw [heq]
  exact hX_meas t

/-- For an adapted a.s.-continuous process, pushing `P` forward along `continuousPathOf X` gives
a Borel probability measure on `C(ℝ≥0, E)` whose time-`0` evaluation pushforward equals
`P.map (X 0)`. -/
theorem map_eval_zero_continuousPathOf {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → E} (had : Adapted ℱ X)
    (hcont : ∀ᵐ om ∂P, Continuous (fun t ↦ X t om)) :
    IsProbabilityMeasure (P.map (continuousPathOf X)) ∧
      (P.map (continuousPathOf X)).map (fun γ : C(ℝ≥0, E) ↦ γ 0) = P.map (X 0) := by
  have hm : ∀ t : ℝ≥0, Measurable (X t) := fun t ↦ (had t).mono (ℱ.le t) le_rfl
  have hae := aemeasurable_continuousPathOf hm hcont
  refine ⟨inferInstance, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_eval 0).aemeasurable hae]
  congr 1
  ext om
  simp

end DomainsAndPaths

/-! ### 2. Uniformly Elliptic Bounded Diffusions and Euclidean Riemannian Brownian Motion -/

section UniformlyEllipticAndRBM

/-- **Uniformly elliptic bounded diffusion coefficients** `(b, A)` on `ι → ℝ`:
1. `b : (ι → ℝ) → ι → ℝ` is Borel measurable and uniformly bounded,
2. `A : (ι → ℝ) → Matrix ι ι ℝ` is entrywise continuous, symmetric, and uniformly bounded, and
3. `A` satisfies a uniform lower ellipticity bound `λ ∑ i, ξ_i^2 ≤ ∑ i j, A(x)_{ij} ξ_i ξ_j` for
   some `λ > 0`. -/
def IsUniformlyEllipticBoundedDiffusion {ι : Type*} [Fintype ι]
    (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ) : Prop :=
  Measurable b ∧
    (∃ C_b : ℝ, ∀ x i, |b x i| ≤ C_b) ∧
    (∀ i j, Continuous (fun x ↦ A x i j)) ∧
    (∀ x, (A x).IsSymm) ∧
    (∃ C_A : ℝ, ∀ x i j, |A x i j| ≤ C_A) ∧
    ∃ lam : ℝ, 0 < lam ∧
      ∀ x (ξ : ι → ℝ), lam * ∑ i : ι, (ξ i) ^ 2 ≤ ∑ i : ι, ∑ j : ι, A x i j * ξ i * ξ j

/-- Definitional unfolding of `ProbabilityTheory.IsUniformlyEllipticBoundedDiffusion`. -/
theorem isUniformlyEllipticBoundedDiffusion_def {ι : Type*} [Fintype ι]
    (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ) :
    IsUniformlyEllipticBoundedDiffusion b A =
      (Measurable b ∧
        (∃ C_b : ℝ, ∀ x i, |b x i| ≤ C_b) ∧
        (∀ i j, Continuous (fun x ↦ A x i j)) ∧
        (∀ x, (A x).IsSymm) ∧
        (∃ C_A : ℝ, ∀ x i j, |A x i j| ≤ C_A) ∧
        ∃ lam : ℝ, 0 < lam ∧
          ∀ x (ξ : ι → ℝ), lam * ∑ i : ι, (ξ i) ^ 2 ≤
            ∑ i : ι, ∑ j : ι, A x i j * ξ i * ξ j) := by rfl

/-- Logical equivalence characterization of `IsUniformlyEllipticBoundedDiffusion`. -/
@[simp, grind =]
theorem isUniformlyEllipticBoundedDiffusion_iff {ι : Type*} [Fintype ι]
    (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ) :
    IsUniformlyEllipticBoundedDiffusion b A ↔
      Measurable b ∧
        (∃ C_b : ℝ, ∀ x i, |b x i| ≤ C_b) ∧
        (∀ i j, Continuous (fun x ↦ A x i j)) ∧
        (∀ x, (A x).IsSymm) ∧
        (∃ C_A : ℝ, ∀ x i j, |A x i j| ≤ C_A) ∧
        ∃ lam : ℝ, 0 < lam ∧
          ∀ x (ξ : ι → ℝ), lam * ∑ i : ι, (ξ i) ^ 2 ≤
            ∑ i : ι, ∑ j : ι, A x i j * ξ i * ξ j := Iff.rfl

/-- Effective coordinate Itô drift associated with `(1 / 2) Δ_g` on `EuclideanSpace ℝ (Fin n)`:
`b_j(x) = (2 * √(det g(x)))⁻¹ * ∑ i, ∂_i (√(det g) * (g⁻¹)_{ij})(x)`. -/
def laplaceBeltramiDrift {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  (2 * Real.sqrt (g x).det)⁻¹ *
    ∑ i : Fin n, fderiv ℝ (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j) x
      (EuclideanSpace.single i 1)

/-- Definitional unfolding of `ProbabilityTheory.laplaceBeltramiDrift`. -/
theorem laplaceBeltramiDrift_def {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    laplaceBeltramiDrift g x j =
      (2 * Real.sqrt (g x).det)⁻¹ *
        ∑ i : Fin n, fderiv ℝ (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j) x
          (EuclideanSpace.single i 1) := by rfl

/-- When `det (g z) = c` is constant across space, the volume-density factor cancels out of
`laplaceBeltramiDrift g`, reducing it to `(1 / 2) ∑ i, ∂_i ((g⁻¹)_{ij})(x)`. -/
theorem laplaceBeltramiDrift_eq_of_det_eq_const {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (hc : ∀ z, (g z).det = c) (hg_pos : ∀ z, (g z).PosDef)
    {m : ℕ∞ω} (hm : 1 ≤ m) (hg_smooth : ∀ i j, ContDiff ℝ m (fun z ↦ g z i j))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    laplaceBeltramiDrift g x j =
      (1 / 2 : ℝ) * ∑ i : Fin n, fderiv ℝ (fun z ↦ (g z)⁻¹ i j) x (EuclideanSpace.single i 1) := by
  have hc_pos : 0 < Real.sqrt c := by
    rw [← hc x]
    exact Real.sqrt_pos.mpr (hg_pos x).det_pos
  have hinv_diff (i : Fin n) : DifferentiableAt ℝ (fun z ↦ (g z)⁻¹ i j) x :=
    ((contDiff_matrix_inv_entry (fun a b ↦ (hg_smooth a b).of_le hm)
      (fun z ↦ (hg_pos z).det_pos.ne') i j).differentiable one_ne_zero x)
  rw [laplaceBeltramiDrift_def, hc x]
  have hterm (i : Fin n) :
      fderiv ℝ (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j) x (EuclideanSpace.single i 1) =
        Real.sqrt c * fderiv ℝ (fun z ↦ (g z)⁻¹ i j) x (EuclideanSpace.single i 1) := by
    have hfun : (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j) =
        (Real.sqrt c) • (fun z ↦ (g z)⁻¹ i j) := by
      ext z; simp [hc z, smul_eq_mul]
    rw [hfun, fderiv_const_smul (hinv_diff i), smul_apply, smul_eq_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  have hne : Real.sqrt c ≠ 0 := hc_pos.ne'
  field_simp [hne]

private lemma contDiff_matrixDet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {m : ℕ∞ω} {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiff ℝ m fun x ↦ M x i j) :
    ContDiff ℝ m fun x ↦ (M x).det := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ hM _ _)

private lemma coordPartial_comp_toLp_eq_fderiv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f) (x : Fin n → ℝ) (i : Fin n) :
    coordPartial i (fun u : Fin n → ℝ ↦ f (WithLp.toLp 2 u)) x =
      fderiv ℝ f (WithLp.toLp 2 x) (EuclideanSpace.single i 1) := by
  let L : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  have hL_single : L (Pi.single i (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [L, EuclideanSpace.single]
  have hf_comp : HasFDerivAt (fun u : Fin n → ℝ ↦ f (WithLp.toLp 2 u))
      ((fderiv ℝ f (WithLp.toLp 2 x)).comp L) x :=
    (hf (WithLp.toLp 2 x)).hasFDerivAt.comp x L.hasFDerivAt
  rw [coordPartial_apply, hf_comp.differentiableAt.lineDeriv_eq_fderiv, hf_comp.fderiv,
    ContinuousLinearMap.comp_apply, hL_single]

private lemma coordPartial_coordPartial_comp_toLp_eq_fderiv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin n → ℝ) (i j : Fin n) :
    coordPartial i (coordPartial j (fun u : Fin n → ℝ ↦ f (WithLp.toLp 2 u))) x =
      fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single j 1)) (WithLp.toLp 2 x)
        (EuclideanSpace.single i 1) := by
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hg_diff : Differentiable ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single j 1)) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  have hfun : coordPartial j (fun u : Fin n → ℝ ↦ f (WithLp.toLp 2 u)) =
      fun u : Fin n → ℝ ↦ fderiv ℝ f (WithLp.toLp 2 u) (EuclideanSpace.single j 1) :=
    funext fun u ↦ coordPartial_comp_toLp_eq_fderiv hf1 u j
  rw [hfun]
  exact coordPartial_comp_toLp_eq_fderiv hg_diff x i

/-- **Coordinate diffusion-generator representation of `(1 / 2) Δ_g`**: for every $C^1$
positive-definite matrix metric `g` on `EuclideanSpace ℝ (Fin n)` and every $C^2$ observable `f`,
`(1 / 2) Δ_g f (toLp x)` equals `multivariateDiffusionGenerator` applied to `f ∘ toLp` with
drift `laplaceBeltramiDrift g ∘ toLp` and diffusion matrix `g⁻¹ ∘ toLp`. -/
theorem half_laplaceBeltrami_eq_multivariateDiffusionGenerator {n : ℕ} {m : ℕ∞ω} (hm : 1 ≤ m)
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j))
    (hg_pos : ∀ x, (g x).PosDef)
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (EuclideanSpace ℝ (Fin n))
      (fun q : TauCeti.WithMetric
          (TauCeti.Manifold.matrixRiemannianMetric g hg_smooth hg_pos) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin n → ℝ) :
    (1 / 2 : ℝ) *
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (f ∘ TauCeti.WithMetric.ofWithMetric)
          (TauCeti.WithMetric.toWithMetric
            (TauCeti.Manifold.matrixRiemannianMetric g hg_smooth hg_pos) (WithLp.toLp 2 x)) =
      multivariateDiffusionGenerator
        (fun u i ↦ laplaceBeltramiDrift g (WithLp.toLp 2 u) i)
        (fun u ↦ (g (WithLp.toLp 2 u))⁻¹)
        (fun u ↦ f (WithLp.toLp 2 u)) x := by
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hsqrt_cd : ContDiff ℝ 1 (fun z ↦ Real.sqrt (g z).det) :=
    ContDiff.sqrt (contDiff_matrixDet fun i j ↦ (hg_smooth i j).of_le hm)
      fun z ↦ (hg_pos z).det_pos.ne'
  have hinv_cd : ∀ i j, ContDiff ℝ 1 (fun z ↦ (g z)⁻¹ i j) := fun i j ↦
    contDiff_matrix_inv_entry (fun a b ↦ (hg_smooth a b).of_le hm)
      (fun z ↦ (hg_pos z).det_pos.ne') i j
  have hdf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hdf_j (j : Fin n) : DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ f z (EuclideanSpace.single j 1)) x₀ :=
    (hdf1.clm_apply contDiff_const).differentiable one_ne_zero x₀
  have hcoef_cd (i j : Fin n) : ContDiff ℝ 1 (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j) :=
    hsqrt_cd.mul (hinv_cd i j)
  have hterm_diff (i j : Fin n) : DifferentiableAt ℝ
      (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j *
        fderiv ℝ f z (EuclideanSpace.single j 1)) x₀ :=
    ((hcoef_cd i j).differentiable one_ne_zero x₀).mul (hdf_j j)
  rw [laplaceBeltrami_withMetric_matrixRiemannianMetric (m := m) hm hf x₀]
  have hrew (i : Fin n) :
      (fun z ↦ Real.sqrt (g z).det *
        ∑ j : Fin n, (g z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1)) =
      fun z ↦ ∑ j : Fin n, Real.sqrt (g z).det * (g z)⁻¹ i j *
        fderiv ℝ f z (EuclideanSpace.single j 1) := by
    ext z; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hrew]
  have hderiv_sum (i : Fin n) :
      fderiv ℝ (fun z ↦ ∑ j : Fin n, Real.sqrt (g z).det * (g z)⁻¹ i j *
        fderiv ℝ f z (EuclideanSpace.single j 1)) x₀ (EuclideanSpace.single i 1) =
      ∑ j : Fin n, (fderiv ℝ (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j) x₀
          (EuclideanSpace.single i 1) * fderiv ℝ f x₀ (EuclideanSpace.single j 1) +
        Real.sqrt (g x₀).det * (g x₀)⁻¹ i j *
          fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single j 1)) x₀
            (EuclideanSpace.single i 1)) := by
    rw [fderiv_fun_sum fun j _ ↦ hterm_diff i j, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul := fderiv_fun_mul ((hcoef_cd i j).differentiable one_ne_zero x₀) (hdf_j j)
    rw [hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hderiv_sum, Finset.sum_add_distrib]
  have hsqrt_pos : 0 < Real.sqrt (g x₀).det := Real.sqrt_pos.mpr (hg_pos x₀).det_pos
  have hsqrt_ne : Real.sqrt (g x₀).det ≠ 0 := hsqrt_pos.ne'
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ fderiv ℝ (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j) x₀
      (EuclideanSpace.single i 1) * fderiv ℝ f x₀ (EuclideanSpace.single j 1))]
  have hpart1 (j : Fin n) :
      ∑ i : Fin n, fderiv ℝ (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j) x₀
        (EuclideanSpace.single i 1) * fderiv ℝ f x₀ (EuclideanSpace.single j 1) =
      (∑ i : Fin n, fderiv ℝ (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j) x₀
        (EuclideanSpace.single i 1)) * fderiv ℝ f x₀ (EuclideanSpace.single j 1) := by
    rw [Finset.sum_mul]
  simp_rw [hpart1, multivariateDiffusionGenerator_apply,
    coordPartial_comp_toLp_eq_fderiv (hf.differentiable two_ne_zero),
    coordPartial_coordPartial_comp_toLp_eq_fderiv hf, laplaceBeltramiDrift_def]
  simp only [x₀]
  have hscale1 : (1 / 2 : ℝ) * (Real.sqrt (g (WithLp.toLp 2 x)).det)⁻¹ *
      ∑ j : Fin n, (∑ i : Fin n, fderiv ℝ (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j)
        (WithLp.toLp 2 x) (EuclideanSpace.single i 1)) *
        fderiv ℝ f (WithLp.toLp 2 x) (EuclideanSpace.single j 1) =
      ∑ j : Fin n, ((2 * Real.sqrt (g (WithLp.toLp 2 x)).det)⁻¹ *
        ∑ i : Fin n, fderiv ℝ (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j)
          (WithLp.toLp 2 x) (EuclideanSpace.single i 1)) *
        fderiv ℝ f (WithLp.toLp 2 x) (EuclideanSpace.single j 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_inv]
    ring
  have hscale2 : (1 / 2 : ℝ) * (Real.sqrt (g (WithLp.toLp 2 x)).det)⁻¹ *
      ∑ i : Fin n, ∑ j : Fin n, Real.sqrt (g (WithLp.toLp 2 x)).det *
        (g (WithLp.toLp 2 x))⁻¹ i j *
        fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single j 1))
          (WithLp.toLp 2 x) (EuclideanSpace.single i 1) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (g (WithLp.toLp 2 x))⁻¹ i j *
        fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single j 1))
          (WithLp.toLp 2 x) (EuclideanSpace.single i 1) := by
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : Real.sqrt (g (WithLp.toLp 2 x)).det ≠ 0 := hsqrt_ne
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  calc (1 / 2 : ℝ) * ((Real.sqrt (g (WithLp.toLp 2 x)).det)⁻¹ *
        (∑ j : Fin n, (∑ i : Fin n, fderiv ℝ (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j)
            (WithLp.toLp 2 x) (EuclideanSpace.single i 1)) *
            fderiv ℝ f (WithLp.toLp 2 x) (EuclideanSpace.single j 1) +
          ∑ i : Fin n, ∑ j : Fin n, Real.sqrt (g (WithLp.toLp 2 x)).det *
            (g (WithLp.toLp 2 x))⁻¹ i j *
            fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single j 1))
              (WithLp.toLp 2 x) (EuclideanSpace.single i 1)))
      = ((1 / 2 : ℝ) * (Real.sqrt (g (WithLp.toLp 2 x)).det)⁻¹ *
          ∑ j : Fin n, (∑ i : Fin n, fderiv ℝ (fun z ↦ Real.sqrt (g z).det * (g z)⁻¹ i j)
            (WithLp.toLp 2 x) (EuclideanSpace.single i 1)) *
            fderiv ℝ f (WithLp.toLp 2 x) (EuclideanSpace.single j 1)) +
        ((1 / 2 : ℝ) * (Real.sqrt (g (WithLp.toLp 2 x)).det)⁻¹ *
          ∑ i : Fin n, ∑ j : Fin n, Real.sqrt (g (WithLp.toLp 2 x)).det *
            (g (WithLp.toLp 2 x))⁻¹ i j *
            fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single j 1))
              (WithLp.toLp 2 x) (EuclideanSpace.single i 1)) := by ring
    _ = _ := by rw [hscale1, hscale2]

/-- Standard **Riemannian Brownian motion** on `(EuclideanSpace ℝ (Fin n), g)`:
`P` is a probability measure, `X` is `ℱ`-adapted and a.s. continuous, and `X` solves the
Stroock–Varadhan martingale problem for `(1 / 2) Δ_g` over `CompactSupportC2Domain`. -/
def IsEuclideanRiemannianBrownianMotion {n : ℕ} {m : ℕ∞ω}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j))
    (hg_pos : ∀ x, (g x).PosDef)
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (EuclideanSpace ℝ (Fin n))
      (fun q : TauCeti.WithMetric
          (TauCeti.Manifold.matrixRiemannianMetric g hg_smooth hg_pos) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    Adapted ℱ X ∧
    (∀ᵐ om ∂P, Continuous (fun t ↦ X t om)) ∧
    IsMartingaleProblemSolution
      (fun f x ↦ (1 / 2 : ℝ) *
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (f ∘ TauCeti.WithMetric.ofWithMetric)
          (TauCeti.WithMetric.toWithMetric
            (TauCeti.Manifold.matrixRiemannianMetric g hg_smooth hg_pos) x))
      (CompactSupportC2Domain (EuclideanSpace ℝ (Fin n))) ℱ X P

/-- Logical characterization of `ProbabilityTheory.IsEuclideanRiemannianBrownianMotion`. -/
@[simp, grind =]
theorem isEuclideanRiemannianBrownianMotion_iff {n : ℕ} {m : ℕ∞ω}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j))
    (hg_pos : ∀ x, (g x).PosDef)
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (EuclideanSpace ℝ (Fin n))
      (fun q : TauCeti.WithMetric
          (TauCeti.Manifold.matrixRiemannianMetric g hg_smooth hg_pos) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (P : Measure Ω) :
    IsEuclideanRiemannianBrownianMotion g hg_smooth hg_pos ℱ X P ↔
      IsProbabilityMeasure P ∧
        Adapted ℱ X ∧
        (∀ᵐ om ∂P, Continuous (fun t ↦ X t om)) ∧
        IsMartingaleProblemSolution
          (fun f x ↦ (1 / 2 : ℝ) *
            TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
              (f ∘ TauCeti.WithMetric.ofWithMetric)
              (TauCeti.WithMetric.toWithMetric
                (TauCeti.Manifold.matrixRiemannianMetric g hg_smooth hg_pos) x))
          (CompactSupportC2Domain (EuclideanSpace ℝ (Fin n))) ℱ X P := Iff.rfl

end UniformlyEllipticAndRBM

/-! ### 3. Base Cases and Uniform-Ellipticity Sharpness (Standard Lean Axioms) -/

section BaseCasesAndSharpness

/-- **Base case (`n = 0`, standard Lean axioms)**: in zero spatial dimensions, `Fin 0 → ℝ` is
singleton and any two probability spaces carrying continuous trajectories have the exact same
continuous-path law `Measure.dirac (ContinuousMap.const ℝ≥0 0)`. -/
private lemma map_continuousPathOf_fin_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → (Fin 0 → ℝ)) :
    P.map (continuousPathOf X) = Measure.dirac (ContinuousMap.const ℝ≥0 (0 : Fin 0 → ℝ)) := by
  have hconst : continuousPathOf X = fun _ ↦ ContinuousMap.const ℝ≥0 (0 : Fin 0 → ℝ) := by
    ext om t i; exact Fin.elim0 i
  rw [hconst, Measure.map_const, measure_univ, one_smul]

theorem stroock_varadhan_martingale_problem_uniqueness_fin_zero
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    (b : (Fin 0 → ℝ) → Fin 0 → ℝ) (A : (Fin 0 → ℝ) → Matrix (Fin 0) (Fin 0) ℝ)
    {X₁ : ℝ≥0 → Ω₁ → (Fin 0 → ℝ)} {X₂ : ℝ≥0 → Ω₂ → (Fin 0 → ℝ)}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (_hX₁ : ∀ t, Measurable (X₁ t)) (_hX₂ : ∀ t, Measurable (X₂ t))
    (_hc₁ : ∀ᵐ om ∂P₁, Continuous (fun t ↦ X₁ t om))
    (_hc₂ : ∀ᵐ om ∂P₂, Continuous (fun t ↦ X₂ t om)) :
    IsUniformlyEllipticBoundedDiffusion b A ∧
      P₁.map (continuousPathOf X₁) = P₂.map (continuousPathOf X₂) := by
  have hcoeff : IsUniformlyEllipticBoundedDiffusion b A := by
    refine ⟨measurable_pi_iff.mpr fun i ↦ Fin.elim0 i, ⟨0, fun _ i ↦ Fin.elim0 i⟩,
      fun i ↦ Fin.elim0 i, fun _ ↦ by ext i; exact Fin.elim0 i,
      ⟨0, fun _ i ↦ Fin.elim0 i⟩, 1, zero_lt_one, fun _ _ ↦ by simp⟩
  exact ⟨hcoeff,
    (map_continuousPathOf_fin_zero P₁ X₁).trans (map_continuousPathOf_fin_zero P₂ X₂).symm⟩

/-- **Base case (`b = 0, A = 1`, standard Lean axioms)**: zero drift and the identity covariance
matrix satisfy `IsUniformlyEllipticBoundedDiffusion` in every dimension `n : ℕ`. -/
theorem isUniformlyEllipticBoundedDiffusion_zero_one (n : ℕ) :
    IsUniformlyEllipticBoundedDiffusion (0 : (Fin n → ℝ) → Fin n → ℝ)
      (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  refine ⟨measurable_const, ⟨0, fun _ _ ↦ by simp⟩, fun _ _ ↦ continuous_const,
    fun _ ↦ Matrix.isSymm_one, ⟨1, fun _ i j ↦ ?_⟩, 1, zero_lt_one, fun _ ξ ↦ ?_⟩
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    simp_rw [sq]
    exact le_rfl

/-- **Sharpness counterexample (`n = 1, A = 0`, standard Lean axioms)**: dropping uniform
ellipticity (`0 < lam`) breaks martingale-problem uniqueness even when `b` is continuous and
globally bounded (`|b(x)| ≤ 2`) and `A = 0` is symmetric, continuous, bounded, and positive
semidefinite. Specifically, `b(x) = 2 √(min (max 0 (x 0)) 1)` admits two distinct deterministic
solutions `X₁ ≡ 0` and `X₂(t) = if t ≤ 1 then t² else 2t - 1` starting from `0` that both solve
`IsMartingaleProblemSolution (multivariateDiffusionGenerator b 0) (CompactSupportC2Domain _)`. -/
theorem exists_not_unique_martingaleProblem_of_not_uniformlyElliptic :
    let b : (Fin 1 → ℝ) → Fin 1 → ℝ :=
      fun x _ ↦ 2 * Real.sqrt (min (max 0 (x 0)) 1)
    let A : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let ℱ : Filtration ℝ≥0 (⊤ : MeasurableSpace PUnit) :=
      Filtration.const ℝ≥0 (⊤ : MeasurableSpace PUnit) le_rfl
    let P : Measure PUnit := Measure.dirac PUnit.unit
    ∃ X₁ X₂ : ℝ≥0 → PUnit → (Fin 1 → ℝ),
      Continuous b ∧
      (∃ C_b, ∀ x i, |b x i| ≤ C_b) ∧
      (∀ i j, Continuous (fun x ↦ A x i j)) ∧
      (∀ x, (A x).IsSymm) ∧
      (∀ x, (A x).PosSemidef) ∧
      (∃ C_A, ∀ x i j, |A x i j| ≤ C_A) ∧
      P.map (X₁ 0) = P.map (X₂ 0) ∧
      IsMartingaleProblemSolution (multivariateDiffusionGenerator b A)
        (CompactSupportC2Domain (Fin 1 → ℝ)) ℱ X₁ P ∧
      IsMartingaleProblemSolution (multivariateDiffusionGenerator b A)
        (CompactSupportC2Domain (Fin 1 → ℝ)) ℱ X₂ P ∧
      P.map (continuousPathOf X₁) ≠ P.map (continuousPathOf X₂) := by
  intro b A ℱ P
  let x₂ : ℝ → ℝ := fun t ↦ if t ≤ 1 then t ^ 2 else 2 * t - 1
  let X₁ : ℝ≥0 → PUnit → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
  let X₂ : ℝ≥0 → PUnit → (Fin 1 → ℝ) := fun t _ _ ↦ x₂ (t : ℝ)
  have hx₂_deriv (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt x₂ (2 * Real.sqrt (min (max 0 (x₂ t)) 1)) t := by
    have hdx_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa [mul_one] using hasDerivAt_pow 2 t
    have hdx_lin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    by_cases ht_lt : t < 1
    · have hmem : Iio (1 : ℝ) ∈ 𝓝 t := Iio_mem_nhds ht_lt
      have hev : x₂ =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 :=
        eventually_of_mem hmem fun s hs ↦ by simp [x₂, le_of_lt hs]
      have hsq_le : t ^ 2 ≤ 1 := by nlinarith
      have hx_val : x₂ t = t ^ 2 := by simp [x₂, ht_lt.le]
      rw [hx_val, max_eq_right (sq_nonneg t), min_eq_left hsq_le, Real.sqrt_sq ht]
      exact hdx_sq.congr_of_eventuallyEq hev
    · by_cases ht_gt : 1 < t
      · have hmem : Ioi (1 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht_gt
        have hev : x₂ =ᶠ[𝓝 t] fun s : ℝ ↦ 2 * s - 1 :=
          eventually_of_mem hmem fun s (hs : 1 < s) ↦ by simp [x₂, not_le_of_gt hs]
        have hlin_ge : 1 ≤ 2 * t - 1 := by linarith
        have hx_val : x₂ t = 2 * t - 1 := by simp [x₂, not_le_of_gt ht_gt]
        rw [hx_val, max_eq_right (by linarith : 0 ≤ 2 * t - 1), min_eq_right hlin_ge,
          Real.sqrt_one]
        simpa using hdx_lin.congr_of_eventuallyEq hev
      · have ht1 : t = 1 := le_antisymm (not_lt.mp ht_gt) (not_lt.mp ht_lt)
        subst ht1
        have hx_val : x₂ 1 = 1 := by simp [x₂]
        rw [hx_val, max_eq_right zero_le_one, min_self, Real.sqrt_one, mul_one]
        rw [hasDerivAt_iff_tendsto_slope]
        have hslope : (fun s : ℝ ↦ slope x₂ 1 s) =ᶠ[𝓝[≠] 1]
            fun s : ℝ ↦ if s ≤ 1 then s + 1 else 2 := by
          filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
          rw [slope_def_field, hx_val]
          by_cases hs1 : s ≤ 1
          · simp only [x₂, hs1, ↓reduceIte]
            have hs0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
            field_simp [hs0]
            ring
          · simp only [x₂, hs1, ↓reduceIte]
            have hs0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
            field_simp [hs0]
            ring
        refine Filter.Tendsto.congr' hslope.symm ?_
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        refine ⟨ε, hε, fun s _ hsd ↦ ?_⟩
        rw [Real.dist_eq] at hsd ⊢
        by_cases hs1 : s ≤ 1
        · simp only [hs1, ↓reduceIte]
          simpa [show s + 1 - 2 = s - 1 by ring] using hsd
        · simp only [hs1, ↓reduceIte, sub_self, abs_zero]
          exact hε
  have hx₂_cont : Continuous x₂ := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    by_cases ht : t < 1
    · exact ((continuous_pow 2).continuousAt).congr (eventually_of_mem (Iio_mem_nhds ht)
        fun s hs ↦ by simp [x₂, le_of_lt hs])
    · by_cases hgt : 1 < t
      · exact (by fun_prop : Continuous fun s : ℝ ↦ 2 * s - 1).continuousAt.congr
          (eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by simp [x₂, not_le_of_gt hs])
      · have h1 : t = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp ht)
        subst h1
        exact (hx₂_deriv 1 zero_le_one).continuousAt
  have hb_cont : Continuous b := by
    refine continuous_pi fun _ ↦ continuous_const.mul ?_
    exact ((continuous_const.max (continuous_apply 0)).min continuous_const).sqrt
  have hb_bdd : ∃ C_b : ℝ, ∀ x i, |b x i| ≤ C_b := by
    refine ⟨2, fun x _ ↦ ?_⟩
    simp only [b, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hle1 : min (max 0 (x 0)) 1 ≤ 1 := min_le_right _ _
    nlinarith [Real.sqrt_le_sqrt hle1, Real.sqrt_one]
  have hsol₁ : IsMartingaleProblemSolution (multivariateDiffusionGenerator b A)
      (CompactSupportC2Domain (Fin 1 → ℝ)) ℱ X₁ P := by
    intro f ⟨hf2, _⟩
    have hL_zero (s : ℝ) (om : PUnit) :
        multivariateDiffusionGenerator b A f (X₁ s.toNNReal om) = 0 := by
      simp [X₁, A, multivariateDiffusionGenerator_apply, b]
    have hzero (t : ℝ≥0) : dynkinProcess (multivariateDiffusionGenerator b A) X₁ f t = 0 := by
      ext om
      simp [dynkinProcess_apply, X₁, A, multivariateDiffusionGenerator_apply, b]
    refine ⟨fun t ↦ .of_forall fun om ↦ ?_, ?_⟩
    · simp_rw [hL_zero]
      exact intervalIntegrable_const
    · simpa only [show dynkinProcess (multivariateDiffusionGenerator b A) X₁ f = 0 from
        funext fun t ↦ hzero t] using martingale_zero ℝ ℱ P
  have hsol₂ : IsMartingaleProblemSolution (multivariateDiffusionGenerator b A)
      (CompactSupportC2Domain (Fin 1 → ℝ)) ℱ X₂ P := by
    intro f ⟨hf2, _⟩
    have hL_eq (s : ℝ) (hs : 0 ≤ s) :
        multivariateDiffusionGenerator b A f (X₂ s.toNNReal PUnit.unit) =
          deriv (fun r : ℝ ↦ f (fun _ ↦ x₂ r)) s := by
      have hdiff_f : Differentiable ℝ f := hf2.differentiable two_ne_zero
      have hX_curve : HasDerivAt (fun r : ℝ ↦ (fun _ : Fin 1 ↦ x₂ r))
          (fun _ : Fin 1 ↦ 2 * Real.sqrt (min (max 0 (x₂ s)) 1)) s := by
        simpa only [Pi.smul_def, smul_eq_mul, mul_one] using
          (hx₂_deriv s hs).smul_const (fun _ : Fin 1 ↦ (1 : ℝ))
      have hcomp := (hdiff_f (fun _ ↦ x₂ s)).hasFDerivAt.comp_hasDerivAt s hX_curve
      have hvec : (fun _ : Fin 1 ↦ 2 * Real.sqrt (min (max 0 (x₂ s)) 1)) =
          (2 * Real.sqrt (min (max 0 (x₂ s)) 1)) • Pi.single (0 : Fin 1) (1 : ℝ) := by
        ext i; rw [Fin.eq_zero i]; simp
      have hderiv_eq : deriv (fun r : ℝ ↦ f (fun _ ↦ x₂ r)) s =
          (fderiv ℝ f (fun _ ↦ x₂ s)) (fun _ : Fin 1 ↦ 2 * Real.sqrt (min (max 0 (x₂ s)) 1)) := by
        change deriv (f ∘ fun r _ ↦ x₂ r) s = _
        exact hcomp.deriv
      rw [hderiv_eq, hvec, map_smul, smul_eq_mul]
      rw [multivariateDiffusionGenerator_apply, Fin.sum_univ_one]
      simp only [A, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, b,
        X₂, Real.coe_toNNReal s hs]
      rw [coordPartial_apply, (hdiff_f _).lineDeriv_eq_fderiv]
    have hdyn_zero (t : ℝ≥0) : dynkinProcess (multivariateDiffusionGenerator b A) X₂ f t = 0 := by
      ext om
      have hdiff_comp : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
          DifferentiableAt ℝ (fun r : ℝ ↦ f (fun _ ↦ x₂ r)) s := fun s hs ↦
        ((hf2.differentiable two_ne_zero) _).comp s
          (differentiableAt_pi.mpr fun _ ↦ (hx₂_deriv s hs.1).differentiableAt)
      have hderiv_cont : ContinuousOn (deriv (fun r : ℝ ↦ f (fun _ ↦ x₂ r))) (Icc 0 (t : ℝ)) := by
        have hEqOn : EqOn (deriv (fun r : ℝ ↦ f (fun _ ↦ x₂ r)))
            (fun r ↦ b (fun _ ↦ x₂ r) 0 *
              fderiv ℝ f (fun _ ↦ x₂ r) (Pi.single 0 1)) (Icc 0 (t : ℝ)) := fun s hs ↦ by
          rw [← hL_eq s hs.1, multivariateDiffusionGenerator_apply, Fin.sum_univ_one]
          simp [A, X₂, Real.coe_toNNReal s hs.1, coordPartial_apply,
            ((hf2.differentiable two_ne_zero) _).lineDeriv_eq_fderiv]
        have hc : Continuous (fun r : ℝ ↦
            b (fun _ ↦ x₂ r) 0 * fderiv ℝ f (fun _ ↦ x₂ r) (Pi.single 0 1)) := by
          have h1 : Continuous (fun r : ℝ ↦ b (fun _ ↦ x₂ r) 0) :=
            (continuous_apply 0).comp (hb_cont.comp (continuous_pi fun _ ↦ hx₂_cont))
          have h2 : Continuous (fun r : ℝ ↦ fderiv ℝ f (fun _ ↦ x₂ r) (Pi.single 0 1)) :=
            (ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).continuous.comp
              ((hf2.fderiv_right (m := 1) (by norm_num)).continuous.comp
                (continuous_pi fun _ ↦ hx₂_cont))
          exact h1.mul h2
        exact hc.continuousOn.congr hEqOn
      have hftc := intervalIntegral.integral_deriv_eq_sub'
        (fun r : ℝ ↦ f (fun _ ↦ x₂ r)) rfl
        (fun r hr ↦ hdiff_comp r (by simpa [uIcc_of_le t.coe_nonneg] using hr))
        (hderiv_cont.mono (uIcc_of_le t.coe_nonneg).subset)
      have hcongr : ∫ s in (0 : ℝ)..(t : ℝ),
          multivariateDiffusionGenerator b A f (X₂ s.toNNReal om) =
          ∫ s in (0 : ℝ)..(t : ℝ), deriv (fun r : ℝ ↦ f (fun _ ↦ x₂ r)) s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le t.coe_nonneg] at hs
        cases om
        exact hL_eq s hs.1
      rw [dynkinProcess_apply, hcongr, hftc]
      simp [X₂, sub_self]
    refine ⟨fun t ↦ .of_forall fun om ↦ ?_, ?_⟩
    · have hc : Continuous (fun r : ℝ ↦
          b (fun _ ↦ x₂ r) 0 * fderiv ℝ f (fun _ ↦ x₂ r) (Pi.single 0 1)) := by
        have h1 : Continuous (fun r : ℝ ↦ b (fun _ ↦ x₂ r) 0) :=
          (continuous_apply 0).comp (hb_cont.comp (continuous_pi fun _ ↦ hx₂_cont))
        have h2 : Continuous (fun r : ℝ ↦ fderiv ℝ f (fun _ ↦ x₂ r) (Pi.single 0 1)) :=
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).continuous.comp
            ((hf2.fderiv_right (m := 1) (by norm_num)).continuous.comp
              (continuous_pi fun _ ↦ hx₂_cont))
        exact h1.mul h2
      have hc_eq : EqOn (fun s ↦ multivariateDiffusionGenerator b A f (X₂ s.toNNReal om))
          (fun r ↦ b (fun _ ↦ x₂ r) 0 * fderiv ℝ f (fun _ ↦ x₂ r) (Pi.single 0 1))
          (Icc 0 (t : ℝ)) := fun s hs ↦ by
        dsimp only
        rw [multivariateDiffusionGenerator_apply, Fin.sum_univ_one]
        simp [A, X₂, Real.coe_toNNReal s hs.1, coordPartial_apply,
          ((hf2.differentiable two_ne_zero) _).lineDeriv_eq_fderiv]
      exact (hc.continuousOn.congr hc_eq).intervalIntegrable_of_Icc t.coe_nonneg
    · simpa only [show dynkinProcess (multivariateDiffusionGenerator b A) X₂ f = 0 from
        funext fun t ↦ hdyn_zero t] using martingale_zero ℝ ℱ P
  have hX₁_cont : ∀ om, Continuous (fun t ↦ X₁ t om) := fun _ ↦ continuous_const
  have hX₂_cont : ∀ om, Continuous (fun t ↦ X₂ t om) := fun _ ↦
    continuous_pi fun _ ↦ hx₂_cont.comp NNReal.continuous_coe
  have hne_law : P.map (continuousPathOf X₁) ≠ P.map (continuousPathOf X₂) := by
    intro heq
    have hev := congrArg (fun ν : Measure C(ℝ≥0, Fin 1 → ℝ) ↦
      ν {γ | γ 1 0 = 0}) heq
    have hm_eval : Measurable fun γ : C(ℝ≥0, Fin 1 → ℝ) ↦ γ 1 0 := by
      simpa only [Function.comp_def] using
        (continuous_apply (0 : Fin 1) : Continuous (fun p : Fin 1 → ℝ ↦ p 0)).measurable.comp
          (ContinuousMap.measurable_eval (1 : ℝ≥0))
    have hm_set : MeasurableSet {γ : C(ℝ≥0, Fin 1 → ℝ) | γ 1 0 = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage hm_eval
    rw [Measure.map_apply (measurable_continuousPathOf (fun _ ↦ measurable_const) hX₁_cont)
        hm_set,
      Measure.map_apply (measurable_continuousPathOf (fun _ ↦ measurable_const) hX₂_cont)
        hm_set] at hev
    have hX1_val : continuousPathOf X₁ PUnit.unit 1 0 = 0 := by
      rw [continuousPathOf_apply_of_continuous (hX₁_cont PUnit.unit)]
    have hX2_val : continuousPathOf X₂ PUnit.unit 1 0 = 1 := by
      rw [continuousPathOf_apply_of_continuous (hX₂_cont PUnit.unit)]
      simp [X₂, x₂]
    have hm1 : P (continuousPathOf X₁ ⁻¹' {γ | γ 1 0 = 0}) = 1 := by
      simp [P, hX1_val]
    have hm2 : P (continuousPathOf X₂ ⁻¹' {γ | γ 1 0 = 0}) = 0 := by
      simp [P, hX2_val]
    rw [hm1, hm2] at hev
    exact one_ne_zero hev
  exact ⟨X₁, X₂, hb_cont, hb_bdd, fun _ _ ↦ continuous_const, fun _ ↦ Matrix.isSymm_zero,
    fun _ ↦ Matrix.PosSemidef.zero, ⟨0, fun _ _ _ ↦ by simp [A]⟩,
    by congr 1; ext om i; simp [X₁, X₂, x₂], hsol₁, hsol₂, hne_law⟩

end BaseCasesAndSharpness

/-! ### 4. Stroock–Varadhan Martingale Problem Uniqueness Megatheorem & Corollaries -/

section CanonicalMegatheorem

/-- **Stroock–Varadhan Uniqueness Theorem for the Multidimensional Martingale Problem**:
let `b : (Fin n → ℝ) → Fin n → ℝ` be Borel measurable and uniformly bounded, and let
`A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ` be entrywise continuous, symmetric, uniformly
bounded, and uniformly elliptic (`IsUniformlyEllipticBoundedDiffusion b A`). If two filtered
probability spaces `(Ω₁, ℱ₁, P₁)` and `(Ω₂, ℱ₂, P₂)` carry adapted, almost surely continuous
processes `X₁, X₂` solving `IsMartingaleProblemSolution (multivariateDiffusionGenerator b A)`
over `CompactSupportC2Domain (Fin n → ℝ)` with equal initial distributions
`P₁.map (X₁ 0) = P₂.map (X₂ 0)`, then `X₁` and `X₂` have the exact same continuous-path law:
`P₁.map (continuousPathOf X₁) = P₂.map (continuousPathOf X₂)`.

References:
* D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Grundlehren math.
  Wiss. **233**, Springer-Verlag, Berlin–New York, 1979, Ch. 7, Theorem 7.2.1 (and Corollary 6.2.4,
  Theorem 6.3.2). -/
megatheorem stroock_varadhan_martingale_problem_uniqueness
    {n : ℕ} {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {b : (Fin n → ℝ) → Fin n → ℝ} {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hcoeff : IsUniformlyEllipticBoundedDiffusion b A)
    {X₁ : ℝ≥0 → Ω₁ → (Fin n → ℝ)} {X₂ : ℝ≥0 → Ω₂ → (Fin n → ℝ)}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (had₁ : Adapted ℱ₁ X₁) (had₂ : Adapted ℱ₂ X₂)
    (hcont₁ : ∀ᵐ om ∂P₁, Continuous (fun t ↦ X₁ t om))
    (hcont₂ : ∀ᵐ om ∂P₂, Continuous (fun t ↦ X₂ t om))
    (hinit : P₁.map (X₁ 0) = P₂.map (X₂ 0))
    (hsol₁ : IsMartingaleProblemSolution (multivariateDiffusionGenerator b A)
      (CompactSupportC2Domain (Fin n → ℝ)) ℱ₁ X₁ P₁)
    (hsol₂ : IsMartingaleProblemSolution (multivariateDiffusionGenerator b A)
      (CompactSupportC2Domain (Fin n → ℝ)) ℱ₂ X₂ P₂) :
    P₁.map (continuousPathOf X₁) = P₂.map (continuousPathOf X₂)

end CanonicalMegatheorem

/-! ### 5. `@[megatheorem_corollary]` Consequences and Riemannian Brownian Uniqueness -/

section MegatheoremCorollaries

/-- Uniqueness in law on `BoundedC2Domain (Fin n → ℝ)` under
`IsUniformlyEllipticBoundedDiffusion`. -/
@[megatheorem_corollary]
theorem eq_of_isMartingaleProblemSolution_boundedC2
    {n : ℕ} {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {b : (Fin n → ℝ) → Fin n → ℝ} {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hcoeff : IsUniformlyEllipticBoundedDiffusion b A)
    {X₁ : ℝ≥0 → Ω₁ → (Fin n → ℝ)} {X₂ : ℝ≥0 → Ω₂ → (Fin n → ℝ)}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (had₁ : Adapted ℱ₁ X₁) (had₂ : Adapted ℱ₂ X₂)
    (hcont₁ : ∀ᵐ om ∂P₁, Continuous (fun t ↦ X₁ t om))
    (hcont₂ : ∀ᵐ om ∂P₂, Continuous (fun t ↦ X₂ t om))
    (hinit : P₁.map (X₁ 0) = P₂.map (X₂ 0))
    (hsol₁ : IsMartingaleProblemSolution (multivariateDiffusionGenerator b A)
      (BoundedC2Domain (Fin n → ℝ)) ℱ₁ X₁ P₁)
    (hsol₂ : IsMartingaleProblemSolution (multivariateDiffusionGenerator b A)
      (BoundedC2Domain (Fin n → ℝ)) ℱ₂ X₂ P₂) :
    P₁.map (continuousPathOf X₁) = P₂.map (continuousPathOf X₂) :=
  stroock_varadhan_martingale_problem_uniqueness hcoeff had₁ had₂ hcont₁ hcont₂ hinit
    (hsol₁.mono (compactSupportC2Domain_subset_boundedC2Domain _))
    (hsol₂.mono (compactSupportC2Domain_subset_boundedC2Domain _))

private def euclideanToFunPath {n : ℕ} (γ : C(ℝ≥0, EuclideanSpace ℝ (Fin n))) :
    C(ℝ≥0, Fin n → ℝ) :=
  ⟨fun t ↦ (γ t).ofLp, (PiLp.continuous_ofLp 2 _).comp γ.continuous⟩

private def funToEuclideanPath {n : ℕ} (γ : C(ℝ≥0, Fin n → ℝ)) :
    C(ℝ≥0, EuclideanSpace ℝ (Fin n)) :=
  ⟨fun t ↦ WithLp.toLp 2 (γ t), (PiLp.continuous_toLp 2 _).comp γ.continuous⟩

private lemma measurable_funToEuclideanPath {n : ℕ} :
    Measurable (funToEuclideanPath (n := n)) :=
  (ContinuousMap.continuous_of_continuous_uncurry _
    ((PiLp.continuous_toLp 2 _).comp continuous_eval)).measurable

private lemma continuousPathOf_toLp_ofLp {Ω : Type*} {n : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} :
    (fun om ↦ funToEuclideanPath (continuousPathOf (fun t om ↦ (X t om).ofLp) om)) =
      continuousPathOf X := by
  ext om t i
  by_cases hcont : Continuous (fun s ↦ X s om)
  · have hcont' : Continuous (fun s ↦ (X s om).ofLp) := (PiLp.continuous_ofLp 2 _).comp hcont
    have h1 := continuousPathOf_apply_of_continuous (X := fun t om ↦ (X t om).ofLp) hcont' t
    have h2 := continuousPathOf_apply_of_continuous (X := X) hcont t
    simp [funToEuclideanPath, h1, h2]
  · have hnot : ¬ Continuous (fun s ↦ (X s om).ofLp) := fun hc ↦ hcont <| by
      have heq : (fun s ↦ X s om) = fun s ↦ WithLp.toLp 2 ((X s om).ofLp) :=
        funext fun s ↦ (WithLp.toLp_ofLp 2 (X s om)).symm
      rw [heq]
      exact (PiLp.continuous_toLp 2 _).comp hc
    have h1 : continuousPathOf (fun t om ↦ (X t om).ofLp) om =
        ContinuousMap.const ℝ≥0 (X 0 om).ofLp := by
      simp [continuousPathOf_def, hnot]
    have h2 : continuousPathOf X om = ContinuousMap.const ℝ≥0 (X 0 om) := by
      simp [continuousPathOf_def, hcont]
    simp [funToEuclideanPath, h1, h2]

/-- **Stroock–Varadhan uniqueness on `EuclideanSpace ℝ (Fin n)`**: if two adapted, a.s. continuous
processes on `EuclideanSpace ℝ (Fin n)` solve the martingale problem on
`CompactSupportC2Domain (EuclideanSpace ℝ (Fin n))` for an operator `Lᵢ` matching
`multivariateDiffusionGenerator` with uniformly elliptic bounded coefficients `(b, A)` on
`CompactSupportC2Domain (EuclideanSpace ℝ (Fin n))`, and share the same initial distribution, then
they have identical continuous-path laws in `C(ℝ≥0, EuclideanSpace ℝ (Fin n))`. -/
@[megatheorem_corollary]
theorem eq_of_isMartingaleProblemSolution_euclidean
    {n : ℕ} {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hcoeff : IsUniformlyEllipticBoundedDiffusion
      (fun u i ↦ (b (WithLp.toLp 2 u)).ofLp i)
      (fun u ↦ A (WithLp.toLp 2 u)))
    {L₁ L₂ : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL₁ : ∀ ⦃f : EuclideanSpace ℝ (Fin n) → ℝ⦄,
      f ∈ CompactSupportC2Domain (EuclideanSpace ℝ (Fin n)) → ∀ x,
        L₁ f (WithLp.toLp 2 x) = multivariateDiffusionGenerator
          (fun u i ↦ (b (WithLp.toLp 2 u)).ofLp i)
          (fun u ↦ A (WithLp.toLp 2 u))
          (fun u ↦ f (WithLp.toLp 2 u)) x)
    (hL₂ : ∀ ⦃f : EuclideanSpace ℝ (Fin n) → ℝ⦄,
      f ∈ CompactSupportC2Domain (EuclideanSpace ℝ (Fin n)) → ∀ x,
        L₂ f (WithLp.toLp 2 x) = multivariateDiffusionGenerator
          (fun u i ↦ (b (WithLp.toLp 2 u)).ofLp i)
          (fun u ↦ A (WithLp.toLp 2 u))
          (fun u ↦ f (WithLp.toLp 2 u)) x)
    {X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin n)} {X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin n)}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (had₁ : Adapted ℱ₁ X₁) (had₂ : Adapted ℱ₂ X₂)
    (hcont₁ : ∀ᵐ om ∂P₁, Continuous (fun t ↦ X₁ t om))
    (hcont₂ : ∀ᵐ om ∂P₂, Continuous (fun t ↦ X₂ t om))
    (hinit : P₁.map (X₁ 0) = P₂.map (X₂ 0))
    (hsol₁ : IsMartingaleProblemSolution L₁
      (CompactSupportC2Domain (EuclideanSpace ℝ (Fin n))) ℱ₁ X₁ P₁)
    (hsol₂ : IsMartingaleProblemSolution L₂
      (CompactSupportC2Domain (EuclideanSpace ℝ (Fin n))) ℱ₂ X₂ P₂) :
    P₁.map (continuousPathOf X₁) = P₂.map (continuousPathOf X₂) := by
  let b' : (Fin n → ℝ) → Fin n → ℝ := fun u i ↦ (b (WithLp.toLp 2 u)).ofLp i
  let A' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun u ↦ A (WithLp.toLp 2 u)
  let Φ : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) := fun z ↦ z.ofLp
  have hΦ_meas : Measurable Φ := (PiLp.continuous_ofLp 2 _).measurable
  have hdom : ∀ ⦃g : (Fin n → ℝ) → ℝ⦄, g ∈ CompactSupportC2Domain (Fin n → ℝ) →
      g ∘ Φ ∈ CompactSupportC2Domain (EuclideanSpace ℝ (Fin n)) := fun ⦃g⦄ hg ↦ by
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
    have hcomp_cd : ContDiff ℝ 2 (g ∘ e) := hg.1.comp e.contDiff
    have hcomp_supp : HasCompactSupport (g ∘ e) :=
      hg.2.comp_homeomorph e.toHomeomorph
    exact ⟨hcomp_cd, hcomp_supp⟩
  have hinter₁ : ∀ ⦃g : (Fin n → ℝ) → ℝ⦄, g ∈ CompactSupportC2Domain (Fin n → ℝ) →
      L₁ (g ∘ Φ) = multivariateDiffusionGenerator b' A' g ∘ Φ := fun g hg ↦ by
    ext z
    have h := hL₁ (hdom hg) z.ofLp
    simpa only [Φ, Function.comp_apply, WithLp.toLp_ofLp] using h
  have hinter₂ : ∀ ⦃g : (Fin n → ℝ) → ℝ⦄, g ∈ CompactSupportC2Domain (Fin n → ℝ) →
      L₂ (g ∘ Φ) = multivariateDiffusionGenerator b' A' g ∘ Φ := fun g hg ↦ by
    ext z
    have h := hL₂ (hdom hg) z.ofLp
    simpa only [Φ, Function.comp_apply, WithLp.toLp_ofLp] using h
  have had₁' : Adapted ℱ₁ (fun t om ↦ Φ (X₁ t om)) := fun t ↦ hΦ_meas.comp (had₁ t)
  have had₂' : Adapted ℱ₂ (fun t om ↦ Φ (X₂ t om)) := fun t ↦ hΦ_meas.comp (had₂ t)
  have hcont₁' : ∀ᵐ om ∂P₁, Continuous (fun t ↦ Φ (X₁ t om)) :=
    hcont₁.mono fun _ hc ↦ (PiLp.continuous_ofLp 2 _).comp hc
  have hcont₂' : ∀ᵐ om ∂P₂, Continuous (fun t ↦ Φ (X₂ t om)) :=
    hcont₂.mono fun _ hc ↦ (PiLp.continuous_ofLp 2 _).comp hc
  have hinit' : P₁.map (fun om ↦ Φ (X₁ 0 om)) = P₂.map (fun om ↦ Φ (X₂ 0 om)) := by
    have hm₁ : Measurable (X₁ 0) := (had₁ 0).mono (ℱ₁.le 0) le_rfl
    have hm₂ : Measurable (X₂ 0) := (had₂ 0).mono (ℱ₂.le 0) le_rfl
    change P₁.map (Φ ∘ X₁ 0) = P₂.map (Φ ∘ X₂ 0)
    rw [← Measure.map_map hΦ_meas hm₁, ← Measure.map_map hΦ_meas hm₂, hinit]
  have huniq := stroock_varadhan_martingale_problem_uniqueness hcoeff had₁' had₂' hcont₁' hcont₂'
    hinit' (hsol₁.map Φ hdom hinter₁) (hsol₂.map Φ hdom hinter₂)
  have hm₁' : AEMeasurable (continuousPathOf (fun t om ↦ Φ (X₁ t om))) P₁ :=
    aemeasurable_continuousPathOf (fun t ↦ (had₁' t).mono (ℱ₁.le t) le_rfl) hcont₁'
  have hm₂' : AEMeasurable (continuousPathOf (fun t om ↦ Φ (X₂ t om))) P₂ :=
    aemeasurable_continuousPathOf (fun t ↦ (had₂' t).mono (ℱ₂.le t) le_rfl) hcont₂'
  have hpush := congrArg (fun ν : Measure C(ℝ≥0, Fin n → ℝ) ↦
    ν.map (funToEuclideanPath (n := n))) huniq
  rw [AEMeasurable.map_map_of_aemeasurable measurable_funToEuclideanPath.aemeasurable hm₁',
    AEMeasurable.map_map_of_aemeasurable measurable_funToEuclideanPath.aemeasurable hm₂'] at hpush
  simpa only [Function.comp_def, continuousPathOf_toLp_ofLp] using hpush

/-- **Uniqueness in law of Euclidean Riemannian Brownian motion**: any two realizations
`X₁, X₂` of `IsEuclideanRiemannianBrownianMotion g` on `(EuclideanSpace ℝ (Fin n), g)` whose
effective drift `laplaceBeltramiDrift g` and inverse metric `g⁻¹` satisfy
`IsUniformlyEllipticBoundedDiffusion` and whose initial distributions coincide have the exact
same continuous-path law `P₁.map (continuousPathOf X₁) = P₂.map (continuousPathOf X₂)`. -/
@[megatheorem_corollary]
theorem eq_of_isEuclideanRiemannianBrownianMotion
    {n : ℕ} {m : ℕ∞ω} (hm : 1 ≤ m)
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j)}
    {hg_pos : ∀ x, (g x).PosDef}
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (EuclideanSpace ℝ (Fin n))
      (fun q : TauCeti.WithMetric
          (TauCeti.Manifold.matrixRiemannianMetric g hg_smooth hg_pos) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)]
    (hcoeff : IsUniformlyEllipticBoundedDiffusion
      (fun u i ↦ laplaceBeltramiDrift g (WithLp.toLp 2 u) i)
      (fun u ↦ (g (WithLp.toLp 2 u))⁻¹))
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin n)} {X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin n)}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    (hbm₁ : IsEuclideanRiemannianBrownianMotion g hg_smooth hg_pos ℱ₁ X₁ P₁)
    (hbm₂ : IsEuclideanRiemannianBrownianMotion g hg_smooth hg_pos ℱ₂ X₂ P₂)
    (hinit : P₁.map (X₁ 0) = P₂.map (X₂ 0)) :
    P₁.map (continuousPathOf X₁) = P₂.map (continuousPathOf X₂) := by
  have : IsProbabilityMeasure P₁ := hbm₁.1
  have : IsProbabilityMeasure P₂ := hbm₂.1
  let b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (laplaceBeltramiDrift g x)
  let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦ (g x)⁻¹
  have hid : ∀ ⦃f : EuclideanSpace ℝ (Fin n) → ℝ⦄,
      f ∈ CompactSupportC2Domain (EuclideanSpace ℝ (Fin n)) → ∀ x : Fin n → ℝ,
      (1 / 2 : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (f ∘ TauCeti.WithMetric.ofWithMetric)
          (TauCeti.WithMetric.toWithMetric
            (TauCeti.Manifold.matrixRiemannianMetric g hg_smooth hg_pos) (WithLp.toLp 2 x)) =
        multivariateDiffusionGenerator
          (fun u i ↦ (b (WithLp.toLp 2 u)).ofLp i)
          (fun u ↦ A (WithLp.toLp 2 u))
          (fun u ↦ f (WithLp.toLp 2 u)) x := fun ⦃_⦄ hf x ↦
    half_laplaceBeltrami_eq_multivariateDiffusionGenerator hm hg_smooth hg_pos hf.1 x
  exact eq_of_isMartingaleProblemSolution_euclidean hcoeff hid hid
    hbm₁.2.1 hbm₂.2.1 hbm₁.2.2.1 hbm₂.2.2.1 hinit hbm₁.2.2.2 hbm₂.2.2.2

/-- **Generator-to-Riemannian-Brownian-Motion Equivalence in Law**: if an adapted, a.s.
continuous process `X₁` solves the martingale problem on `BoundedC2Domain` (or
`CompactSupportC2Domain`) for an operator `L` coinciding with `(1 / 2) Δ_g` on
`CompactSupportC2Domain`, then `X₁` is a Riemannian Brownian motion on `(ℝ^n, g)` and agrees in
continuous-path law with any Riemannian Brownian motion `X₂` sharing its initial distribution. -/
@[megatheorem_corollary]
theorem eq_isEuclideanRiemannianBrownianMotion_of_generator_eq
    {n : ℕ} {m : ℕ∞ω} (hm : 1 ≤ m)
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j)}
    {hg_pos : ∀ x, (g x).PosDef}
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (EuclideanSpace ℝ (Fin n))
      (fun q : TauCeti.WithMetric
          (TauCeti.Manifold.matrixRiemannianMetric g hg_smooth hg_pos) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)]
    (hcoeff : IsUniformlyEllipticBoundedDiffusion
      (fun u i ↦ laplaceBeltramiDrift g (WithLp.toLp 2 u) i)
      (fun u ↦ (g (WithLp.toLp 2 u))⁻¹))
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {L : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    {X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin n)} {X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin n)}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁]
    (had₁ : Adapted ℱ₁ X₁) (hcont₁ : ∀ᵐ om ∂P₁, Continuous (fun t ↦ X₁ t om))
    (hsol₁ : IsMartingaleProblemSolution L (BoundedC2Domain (EuclideanSpace ℝ (Fin n))) ℱ₁ X₁ P₁)
    (hLop : ∀ f ∈ CompactSupportC2Domain (EuclideanSpace ℝ (Fin n)), ∀ x,
      L f x = (1 / 2 : ℝ) *
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (f ∘ TauCeti.WithMetric.ofWithMetric)
          (TauCeti.WithMetric.toWithMetric
            (TauCeti.Manifold.matrixRiemannianMetric g hg_smooth hg_pos) x))
    (hbm₂ : IsEuclideanRiemannianBrownianMotion g hg_smooth hg_pos ℱ₂ X₂ P₂)
    (hinit : P₁.map (X₁ 0) = P₂.map (X₂ 0)) :
    IsEuclideanRiemannianBrownianMotion g hg_smooth hg_pos ℱ₁ X₁ P₁ ∧
      P₁.map (continuousPathOf X₁) = P₂.map (continuousPathOf X₂) := by
  have hbm₁ : IsEuclideanRiemannianBrownianMotion g hg_smooth hg_pos ℱ₁ X₁ P₁ := by
    refine ⟨inferInstance, had₁, hcont₁, ?_⟩
    refine (hsol₁.mono (compactSupportC2Domain_subset_boundedC2Domain _)).congr_op fun f hf ↦ ?_
    ext x
    exact hLop f hf x
  exact ⟨hbm₁, eq_of_isEuclideanRiemannianBrownianMotion hm hcoeff hbm₁ hbm₂ hinit⟩

end MegatheoremCorollaries

end ProbabilityTheory
