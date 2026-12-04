module

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Convex-Domain Matrix-Weighted Brascamp--Lieb and Poincaré Inequality

This module formulates the convex-domain matrix-weighted Brascamp--Lieb / Poincaré hypothesis
(following Cordero-Erausquin 2019 on $\mathbb{R}^n$ and the convex-domain extension stated by
Akbas--Sra 2026), together with its real-valued Bochner-integral and normalized probability-density
conditional consequences under standard Lean axioms, an unconditional one-dimensional standard
Gaussian base-case witness, and unconditional sharpness counterexamples demonstrating that neither
domain convexity nor strict positivity of the curvature lower bound can be omitted.

## Main declarations

- `ProbabilityTheory.MatrixWeightedPoincareHypothesis`: canonical `Prop` formulation of the
  extended-real (`ENNReal`) convex-domain matrix-weighted Brascamp--Lieb / Poincaré inequality
  under the Bakry--Émery curvature bound `κ • matrixBlockMetric M g ≤ matrixCurvature M g`
  (`κ > 0`), with unfolding lemmas `ProbabilityTheory.matrixWeightedPoincareHypothesis_def` and
  `ProbabilityTheory.matrixWeightedPoincareHypothesis_iff`.
- `ProbabilityTheory.matrixWeightedVar_le_of_matrixCurvature`: real-valued Bochner-integral
  specialization conditional on `ProbabilityTheory.MatrixWeightedPoincareHypothesis` when the
  matrix-weighted Dirichlet energy is integrable on `Ω`.
- `ProbabilityTheory.matrixWeightedVar_smul_le_of_matrixCurvature`: normalized probability-density
  specialization conditional on `ProbabilityTheory.MatrixWeightedPoincareHypothesis` for weights
  `M g = ρ g • R g` with `∀ g ∈ Ω, 0 < ρ g` and `∫ g in Ω, ρ g = 1`.
- `ProbabilityTheory.poincare_gaussianReal_linear_witness`: unconditional witness under standard
  Lean axioms on `EuclideanSpace ℝ (Fin 1)` (`Ω = Set.univ`, `κ = 1`, standard Gaussian weight
  `M g = (2 * π) ^ (-1 / 2) * Real.exp (-‖g‖ ^ 2 / 2)`, linear observable `f g = fun _ ↦ g 0`).
- `ProbabilityTheory.not_matrixWeightedVar_le_of_nonconvex`: unconditional sharpness
  counterexample under standard Lean axioms showing that convexity of `Ω` is essential
  (`Ω = {g | g 0 ∈ (-2, -1) ∪ (1, 2)}`, Gaussian weight `M g = Real.exp (-‖g‖ ^ 2 / 2)`,
  locally constant indicator `f g = if 0 < g 0 then 1 else 0`).
- `ProbabilityTheory.not_matrixWeightedVar_le_of_zero_curvature`: unconditional sharpness
  counterexample under standard Lean axioms showing that `κ > 0` cannot be relaxed to `κ = 0`
  (`Ω = {g | g 0 ∈ (-2, 2)}`, flat unit weight `M g = 1`, linear observable `f g = fun _ ↦ g 0`).
- `ProbabilityTheory.gaussianReal_linear_witness_hypotheses`,
  `ProbabilityTheory.nonconvex_counterexample_hypotheses`,
  `ProbabilityTheory.zero_curvature_counterexample_hypotheses`: verification under standard Lean
  axioms that the witness and sharpness counterexamples satisfy all remaining standing hypotheses of
  `ProbabilityTheory.MatrixWeightedPoincareHypothesis`.
-/

public section

noncomputable section

open MeasureTheory Matrix Real
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Convex-Domain Matrix-Weighted Poincaré Inequality and Corollaries -/

/-- **Convex-domain matrix-weighted Brascamp--Lieb / Poincaré inequality** (Cordero-Erausquin
2019 on `ℝⁿ`; convex-domain extension of Akbas--Sra 2026). Let
`Ω ⊆ EuclideanSpace ℝ (Fin n)` be nonempty, open, and convex, and let
`M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ` be a smooth (`C^∞`) positive-definite
integrable matrix weight satisfying the matrix Bakry--Émery curvature bound
`κ • matrixBlockMetric M g ≤ matrixCurvature M g` on `Ω` for some `κ > 0`. Then every `C^1`
function `f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ` with finite weighted second moment satisfies
`matrixWeightedVar M Ω f ≤ (1 / κ) * ∫⁻ g in Ω, ∑ i, ∂_i f g ⬝ᵥ (M g *ᵥ ∂_i f g)`. -/
@[expose]
def MatrixWeightedPoincareHypothesis : Prop :=
  ∀ {n d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))},
    Ω.Nonempty → IsOpen Ω → Convex ℝ Ω →
    ∀ {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ},
      ContDiffOn ℝ ⊤ M Ω →
      (∀ g ∈ Ω, (M g).PosDef) →
      IntegrableOn M Ω volume →
      ∀ {κ : ℝ}, 0 < κ →
      (∀ g ∈ Ω, κ • matrixBlockMetric M g ≤ matrixCurvature M g) →
      ∀ {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ},
        ContDiffOn ℝ 1 f Ω →
        IntegrableOn (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) Ω volume →
        ENNReal.ofReal (matrixWeightedVar M Ω f) ≤
          ENNReal.ofReal (1 / κ) *
            ∫⁻ g in Ω, ENNReal.ofReal
              (∑ i : Fin n,
                fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
                  (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)))

/-- Definitional unfolding of `ProbabilityTheory.MatrixWeightedPoincareHypothesis`. -/
theorem matrixWeightedPoincareHypothesis_def :
    MatrixWeightedPoincareHypothesis =
      (∀ {n d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))},
        Ω.Nonempty → IsOpen Ω → Convex ℝ Ω →
        ∀ {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ},
          ContDiffOn ℝ ⊤ M Ω →
          (∀ g ∈ Ω, (M g).PosDef) →
          IntegrableOn M Ω volume →
          ∀ {κ : ℝ}, 0 < κ →
          (∀ g ∈ Ω, κ • matrixBlockMetric M g ≤ matrixCurvature M g) →
          ∀ {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ},
            ContDiffOn ℝ 1 f Ω →
            IntegrableOn (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) Ω volume →
            ENNReal.ofReal (matrixWeightedVar M Ω f) ≤
              ENNReal.ofReal (1 / κ) *
                ∫⁻ g in Ω, ENNReal.ofReal
                  (∑ i : Fin n,
                    fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
                      (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)))) :=
  rfl

/-- Equivalence characterization of `ProbabilityTheory.MatrixWeightedPoincareHypothesis`. -/
theorem matrixWeightedPoincareHypothesis_iff :
    MatrixWeightedPoincareHypothesis ↔
      ∀ {n d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))},
        Ω.Nonempty → IsOpen Ω → Convex ℝ Ω →
        ∀ {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ},
          ContDiffOn ℝ ⊤ M Ω →
          (∀ g ∈ Ω, (M g).PosDef) →
          IntegrableOn M Ω volume →
          ∀ {κ : ℝ}, 0 < κ →
          (∀ g ∈ Ω, κ • matrixBlockMetric M g ≤ matrixCurvature M g) →
          ∀ {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ},
            ContDiffOn ℝ 1 f Ω →
            IntegrableOn (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) Ω volume →
            ENNReal.ofReal (matrixWeightedVar M Ω f) ≤
              ENNReal.ofReal (1 / κ) *
                ∫⁻ g in Ω, ENNReal.ofReal
                  (∑ i : Fin n,
                    fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
                      (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) :=
  Iff.rfl

/-- Real-valued Bochner-integral form of the convex-domain matrix-weighted Brascamp--Lieb /
Poincaré inequality when the matrix-weighted Dirichlet energy is integrable on `Ω`, conditional on
`ProbabilityTheory.MatrixWeightedPoincareHypothesis`. -/
theorem matrixWeightedVar_le_of_matrixCurvature
    (hMBL : MatrixWeightedPoincareHypothesis)
    {n d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_diff : ContDiffOn ℝ ⊤ M Ω)
    (hM_pd : ∀ g ∈ Ω, (M g).PosDef)
    (hM_int : IntegrableOn M Ω volume)
    {κ : ℝ} (hκ : 0 < κ)
    (hcurv : ∀ g ∈ Ω, κ • matrixBlockMetric M g ≤ matrixCurvature M g)
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hf_diff : ContDiffOn ℝ 1 f Ω)
    (hf_int : IntegrableOn (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) Ω volume)
    (hgrad_int : IntegrableOn
      (fun g ↦ ∑ i : Fin n,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)))
      Ω volume) :
    matrixWeightedVar M Ω f ≤
      (1 / κ) * ∫ g in Ω,
        ∑ i : Fin n,
          fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) := by
  have h_enn := hMBL hΩ_ne hΩ_open hΩ_conv hM_diff hM_pd hM_int hκ hcurv hf_diff hf_int
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦
    ∑ i : Fin n,
      fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
        (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))
  have hψ_nonneg : 0 ≤ᵐ[volume.restrict Ω] ψ := by
    refine ae_restrict_of_forall_mem hΩ_open.measurableSet fun g hg ↦ ?_
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simpa using (hM_pd g hg).posSemidef.dotProduct_mulVec_nonneg
      (fderiv ℝ f g (EuclideanSpace.single i 1))
  have h_int_nonneg : 0 ≤ ∫ g in Ω, ψ g := integral_nonneg_of_ae hψ_nonneg
  have hκ_nonneg : 0 ≤ 1 / κ := one_div_nonneg.mpr hκ.le
  rw [← ofReal_integral_eq_lintegral_ofReal hgrad_int hψ_nonneg,
    ← ENNReal.ofReal_mul hκ_nonneg] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ_nonneg h_int_nonneg)).mp h_enn

/-- Normalized probability-density specialization of the convex-domain matrix-weighted
Brascamp--Lieb / Poincaré inequality for weights `M g = ρ g • R g` with `∀ g ∈ Ω, 0 < ρ g` and
`∫ g in Ω, ρ g = 1`, conditional on `ProbabilityTheory.MatrixWeightedPoincareHypothesis`. -/
theorem matrixWeightedVar_smul_le_of_matrixCurvature
    (hMBL : MatrixWeightedPoincareHypothesis)
    {n d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ_diff : ContDiffOn ℝ ⊤ ρ Ω)
    (hρ_pos : ∀ g ∈ Ω, 0 < ρ g)
    (hρ_mass : ∫ g in Ω, ρ g = 1)
    {R : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hR_diff : ContDiffOn ℝ ⊤ R Ω)
    (hR_pd : ∀ g ∈ Ω, (R g).PosDef)
    (hR_int : IntegrableOn (fun g ↦ ρ g • R g) Ω volume)
    {κ : ℝ} (hκ : 0 < κ)
    (hcurv : ∀ g ∈ Ω,
      κ • matrixBlockMetric (fun g ↦ ρ g • R g) g ≤
        matrixCurvature (fun g ↦ ρ g • R g) g)
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hf_diff : ContDiffOn ℝ 1 f Ω)
    (hf_int : IntegrableOn (fun g ↦ ρ g * (f g ⬝ᵥ (R g *ᵥ f g))) Ω volume)
    (hgrad_int : IntegrableOn
      (fun g ↦ ρ g * ∑ i : Fin n,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (R g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)))
      Ω volume) :
    let Z := ∫ g in Ω, ρ g • R g
    let mean := Z⁻¹ *ᵥ ∫ g in Ω, ρ g • (R g *ᵥ f g)
    (∫ g in Ω, ρ g * (f g ⬝ᵥ (R g *ᵥ f g))) - mean ⬝ᵥ (Z *ᵥ mean) ≤
      (1 / κ) * ∫ g in Ω,
        ρ g * ∑ i : Fin n,
          fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (R g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) := by
  have hΩ_ne : Ω.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, MeasureTheory.setIntegral_empty] at hρ_mass
    exact zero_ne_one hρ_mass
  set M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ := fun g ↦ ρ g • R g
  have hM_diff : ContDiffOn ℝ ⊤ M Ω := hρ_diff.smul hR_diff
  have hM_pd : ∀ g ∈ Ω, (M g).PosDef := fun g hg ↦ (hR_pd g hg).smul (hρ_pos g hg)
  have hf_int' : IntegrableOn (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) Ω volume := by
    refine hf_int.congr_fun (fun g _ ↦ ?_) hΩ_open.measurableSet
    simp [M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hgrad_int' : IntegrableOn
      (fun g ↦ ∑ i : Fin n,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)))
      Ω volume := by
    refine hgrad_int.congr_fun (fun g _ ↦ ?_) hΩ_open.measurableSet
    simp [M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  have h_ineq := matrixWeightedVar_le_of_matrixCurvature hMBL hΩ_ne hΩ_open hΩ_conv hM_diff hM_pd
    hR_int hκ hcurv hf_diff hf_int' hgrad_int'
  have h_var := matrixWeightedVar_eq_sub M Ω f hR_int hM_pd
    (hf_diff.continuousOn.aestronglyMeasurable hΩ_open.measurableSet) hf_int'
  have h_quad_eq :
      (∫ g in Ω, f g ⬝ᵥ (M g *ᵥ f g)) = ∫ g in Ω, ρ g * (f g ⬝ᵥ (R g *ᵥ f g)) := by
    refine setIntegral_congr_fun hΩ_open.measurableSet fun g _ ↦ ?_
    simp [M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h_mean_eq :
      matrixWeightedMean M Ω f =
        (∫ g in Ω, ρ g • R g)⁻¹ *ᵥ ∫ g in Ω, ρ g • (R g *ᵥ f g) := by
    rw [matrixWeightedMean_def, matrixWeightTotal_def]
    congr 1
    refine setIntegral_congr_fun hΩ_open.measurableSet fun g _ ↦ ?_
    simp [M, Matrix.smul_mulVec]
  have h_rhs_eq :
      (∫ g in Ω, ∑ i : Fin n,
        fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
          (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) =
        ∫ g in Ω, ρ g * ∑ i : Fin n,
          fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (R g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) := by
    refine setIntegral_congr_fun hΩ_open.measurableSet fun g _ ↦ ?_
    simp [M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  dsimp only
  rw [← h_quad_eq, ← h_mean_eq, ← matrixWeightTotal_def M Ω, ← h_var, ← h_rhs_eq]
  exact h_ineq

/-! ### 2. One-Dimensional Coordinate Transport and Gaussian Weight Curvature -/

section Helpers

private def coordZeroCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

@[simp]
private lemma coordZeroCLM_apply (g : EuclideanSpace ℝ (Fin 1)) :
    coordZeroCLM g = g 0 :=
  rfl

private lemma euclideanSpace_fin_one_norm_sq (g : EuclideanSpace ℝ (Fin 1)) :
    ‖g‖ ^ 2 = (g 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]

private noncomputable def realEquivEuclideanFinOne : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

@[simp]
private lemma realEquivEuclideanFinOne_apply (x : ℝ) :
    (realEquivEuclideanFinOne x) 0 = x :=
  rfl

@[simp]
private lemma realEquivEuclideanFinOne_symm_apply (g : EuclideanSpace ℝ (Fin 1)) :
    realEquivEuclideanFinOne.symm g = g 0 :=
  rfl

@[simp]
private lemma realEquivEuclideanFinOne_norm_sq (x : ℝ) :
    ‖realEquivEuclideanFinOne x‖ ^ 2 = x ^ 2 := by
  rw [euclideanSpace_fin_one_norm_sq, realEquivEuclideanFinOne_apply]

private lemma measurePreserving_realEquivEuclideanFinOne :
    MeasurePreserving realEquivEuclideanFinOne volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

private lemma setIntegral_preimage_realEquivEuclideanFinOne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set ℝ) (F : EuclideanSpace ℝ (Fin 1) → E) :
    ∫ g in {g : EuclideanSpace ℝ (Fin 1) | g 0 ∈ S}, F g =
      ∫ x in S, F (realEquivEuclideanFinOne x) := by
  have h_pre :
      {g : EuclideanSpace ℝ (Fin 1) | g 0 ∈ S} = realEquivEuclideanFinOne '' S := by
    rw [MeasurableEquiv.image_eq_preimage_symm]
    rfl
  rw [h_pre]
  exact measurePreserving_realEquivEuclideanFinOne.setIntegral_image_emb
    realEquivEuclideanFinOne.measurableEmbedding F S

private lemma integral_realEquivEuclideanFinOne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℝ (Fin 1) → E) :
    ∫ g : EuclideanSpace ℝ (Fin 1), F g = ∫ x : ℝ, F (realEquivEuclideanFinOne x) := by
  rw [← setIntegral_univ, ← setIntegral_univ]
  simpa using setIntegral_preimage_realEquivEuclideanFinOne Set.univ F

private lemma integrableOn_preimage_realEquivEuclideanFinOne
    {E : Type*} [NormedAddCommGroup E]
    (S : Set ℝ) (F : EuclideanSpace ℝ (Fin 1) → E) :
    IntegrableOn F {g : EuclideanSpace ℝ (Fin 1) | g 0 ∈ S} volume ↔
      IntegrableOn (fun x ↦ F (realEquivEuclideanFinOne x)) S volume := by
  have h_pre :
      {g : EuclideanSpace ℝ (Fin 1) | g 0 ∈ S} = realEquivEuclideanFinOne '' S := by
    rw [MeasurableEquiv.image_eq_preimage_symm]
    rfl
  rw [h_pre]
  exact measurePreserving_realEquivEuclideanFinOne.integrableOn_image
    realEquivEuclideanFinOne.measurableEmbedding

private lemma of_const_eq_smul_one (x : ℝ) :
    (fun _ _ : Fin 1 ↦ x) = x • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp

private lemma smul_one_inv {x : ℝ} (hx : x ≠ 0) :
    (x • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = x⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hx, one_smul]

private def constMat1CLM : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ where
  toFun x := fun _ _ ↦ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_id

private lemma constMat1CLM_apply (x : ℝ) :
    constMat1CLM x = fun _ _ : Fin 1 ↦ x :=
  rfl

private def coordMat1LM :
    ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ) where
  toFun t := constMat1CLM.comp ((ContinuousLinearMap.toSpanSingleton ℝ t).comp coordZeroCLM)
  map_add' t₁ t₂ := by
    ext v i j
    change v 0 * (t₁ + t₂) = v 0 * t₁ + v 0 * t₂
    ring
  map_smul' r t := by
    ext v i j
    change v 0 * (r * t) = r * (v 0 * t)
    ring

private def coordMat1CLM :
    ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ) :=
  ⟨coordMat1LM, coordMat1LM.continuous_of_finiteDimensional⟩

private lemma coordMat1CLM_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    coordMat1CLM t v = constMat1CLM (v 0 * t) := by
  ext i j
  simp [coordMat1CLM, coordMat1LM, constMat1CLM_apply]

private lemma hasDerivAt_gaussianWeight1D (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * Real.exp (-t ^ 2 / 2))
      (-x * (c * Real.exp (-x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
    norm_num
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ c * Real.exp (-t ^ 2 / 2))
      (c * (Real.exp (-x ^ 2 / 2) * (-x))) x :=
    (Real.hasDerivAt_exp _).comp x h1 |>.const_mul c
  convert h2 using 1
  ring

private lemma hasDerivAt_gaussianWeight1D_deriv (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -t * (c * Real.exp (-t ^ 2 / 2)))
      ((x ^ 2 - 1) * (c * Real.exp (-x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  have h2 := h1.mul (hasDerivAt_gaussianWeight1D c x)
  convert h2 using 1
  ring

private lemma gaussianWeight_contDiffOn (c : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 1))) :
    ContDiffOn ℝ ⊤
      (fun g : EuclideanSpace ℝ (Fin 1) ↦
        Matrix.of (fun _ _ : Fin 1 ↦ c * Real.exp (-‖g‖ ^ 2 / 2)))
      Ω := by
  have h_eq :
      (fun g : EuclideanSpace ℝ (Fin 1) ↦
          Matrix.of (fun _ _ : Fin 1 ↦ c * Real.exp (-‖g‖ ^ 2 / 2))) =
        ⇑constMat1CLM ∘ fun g ↦ c • Real.exp (-(coordZeroCLM g) ^ 2 / 2) := by
    ext g i j
    simp [constMat1CLM_apply, euclideanSpace_fin_one_norm_sq, smul_eq_mul]
  rw [h_eq]
  have h_inner : ContDiff ℝ ⊤ (fun g : EuclideanSpace ℝ (Fin 1) ↦ -(coordZeroCLM g) ^ 2 / 2) :=
    ((coordZeroCLM.contDiff.pow 2).neg).div_const 2
  exact (constMat1CLM.contDiff.comp (h_inner.exp.const_smul c)).contDiffOn

private lemma gaussianWeight_matrixCurvature {c : ℝ} (hc : c ≠ 0)
    (g : EuclideanSpace ℝ (Fin 1)) :
    let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun y _ _ ↦ c * Real.exp (-‖y‖ ^ 2 / 2)
    matrixCurvature M g = (1 : ℝ) • matrixBlockMetric M g := by
  intro M
  set ψ : ℝ → ℝ := fun t ↦ c * Real.exp (-t ^ 2 / 2)
  set ψ₁ : ℝ → ℝ := fun t ↦ -t * (c * Real.exp (-t ^ 2 / 2))
  set ψ₂ : ℝ → ℝ := fun t ↦ (t ^ 2 - 1) * (c * Real.exp (-t ^ 2 / 2))
  have hM_eq : M = fun y ↦ constMat1CLM (ψ (coordZeroCLM y)) := by
    ext y i j
    simp [M, ψ, constMat1CLM_apply, euclideanSpace_fin_one_norm_sq]
  have hfderiv_M :
      fderiv ℝ M = fun y ↦ coordMat1CLM (ψ₁ (coordZeroCLM y)) := by
    ext y v i j
    have h_comp : HasFDerivAt (fun z ↦ ψ (coordZeroCLM z))
        (ContinuousLinearMap.toSpanSingleton ℝ (ψ₁ (coordZeroCLM y)) ∘SL coordZeroCLM) y :=
      (hasDerivAt_gaussianWeight1D c (coordZeroCLM y)).hasFDerivAt.comp y coordZeroCLM.hasFDerivAt
    have hM_fderiv : HasFDerivAt M (coordMat1CLM (ψ₁ (coordZeroCLM y))) y := by
      rw [hM_eq]
      exact constMat1CLM.hasFDerivAt.comp y h_comp
    rw [hM_fderiv.fderiv]
  have h_pd1 : partialDerivMatrix M 0 g = constMat1CLM (ψ₁ (g 0)) := by
    rw [partialDerivMatrix_def, hfderiv_M, coordMat1CLM_apply]
    simp
  have h_pd2 : secondPartialDerivMatrix M 0 0 g = constMat1CLM (ψ₂ (g 0)) := by
    rw [secondPartialDerivMatrix_def, hfderiv_M]
    have h_comp1 : HasFDerivAt (fun z ↦ ψ₁ (coordZeroCLM z))
        (ContinuousLinearMap.toSpanSingleton ℝ (ψ₂ (coordZeroCLM g)) ∘SL coordZeroCLM) g :=
      (hasDerivAt_gaussianWeight1D_deriv c (coordZeroCLM g)).hasFDerivAt.comp g
        coordZeroCLM.hasFDerivAt
    have h_fderiv2 : HasFDerivAt (fun y ↦ coordMat1CLM (ψ₁ (coordZeroCLM y)))
        (coordMat1CLM.comp
          (ContinuousLinearMap.toSpanSingleton ℝ (ψ₂ (coordZeroCLM g)) ∘SL coordZeroCLM)) g :=
      coordMat1CLM.hasFDerivAt.comp g h_comp1
    rw [h_fderiv2.fderiv]
    simp [coordMat1CLM_apply]
  have hφ_ne : ψ (g 0) ≠ 0 := mul_ne_zero hc (Real.exp_ne_zero _)
  have hMg_smul : M g = ψ (g 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [← of_const_eq_smul_one]
    ext i j
    simp [M, ψ, euclideanSpace_fin_one_norm_sq]
  have hpd1_smul : partialDerivMatrix M 0 g = ψ₁ (g 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [h_pd1, constMat1CLM_apply, of_const_eq_smul_one]
  have hpd2_smul :
      secondPartialDerivMatrix M 0 0 g = ψ₂ (g 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [h_pd2, constMat1CLM_apply, of_const_eq_smul_one]
  have h_block : matrixCurvatureBlock M g 0 0 = M g := by
    rw [matrixCurvatureBlock_def, hpd1_smul, hMg_smul, smul_one_inv hφ_ne, hpd2_smul]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sub_smul]
    congr 1
    have h_ne : c * Real.exp (-(g 0) ^ 2 / 2) ≠ 0 := hφ_ne
    dsimp only [ψ, ψ₁, ψ₂]
    field_simp [h_ne]
    ring
  ext p q
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  fin_cases i
  fin_cases j
  simp [matrixCurvature_apply, matrixBlockMetric_apply, h_block]

private lemma linearObservable_fderiv (g : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ y 0) g =
      ContinuousLinearMap.pi (fun _ : Fin 1 ↦ coordZeroCLM) := by
  have h_eq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ y 0) =
      ⇑(ContinuousLinearMap.pi (fun _ : Fin 1 ↦ coordZeroCLM)) := rfl
  rw [h_eq, ContinuousLinearMap.fderiv]

private lemma linearObservable_contDiffOn (Ω : Set (EuclideanSpace ℝ (Fin 1))) :
    ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ y 0) Ω :=
  (ContinuousLinearMap.pi (fun _ : Fin 1 ↦ coordZeroCLM)).contDiff.contDiffOn

private lemma linearObservable_dirichlet_integrand
    (M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
    (g : EuclideanSpace ℝ (Fin 1)) :
    (∑ i : Fin 1,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ y 0) g
          (EuclideanSpace.single i 1) ⬝ᵥ
        (M g *ᵥ
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ y 0) g
            (EuclideanSpace.single i 1))) =
      M g 0 0 := by
  rw [linearObservable_fderiv, Fin.sum_univ_one]
  simp [dotProduct, Matrix.mulVec]

end Helpers

/-! ### 3. Unconditional Standard Gaussian Witness and Sharpness Counterexamples -/

/-- Verification under standard Lean axioms that the one-dimensional standard Gaussian linear
witness satisfies every hypothesis of `ProbabilityTheory.MatrixWeightedPoincareHypothesis` at
`κ = 1`. -/
theorem gaussianReal_linear_witness_hypotheses :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun g _ _ ↦ (2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2)
    let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun g _ ↦ g 0
    Ω.Nonempty ∧ IsOpen Ω ∧ Convex ℝ Ω ∧
      ContDiffOn ℝ ⊤ M Ω ∧ (∀ g ∈ Ω, (M g).PosDef) ∧ IntegrableOn M Ω volume ∧
      (∀ g ∈ Ω, (1 : ℝ) • matrixBlockMetric M g ≤ matrixCurvature M g) ∧
      ContDiffOn ℝ 1 f Ω ∧ IntegrableOn (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) Ω volume := by
  intro Ω M f
  have hc_pos : 0 < (2 * π) ^ (-(1 : ℝ) / 2) := by positivity
  have hM_pd : ∀ g ∈ Ω, (M g).PosDef := by
    intro g _
    have h_eq : M g = ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [← of_const_eq_smul_one]
    rw [h_eq]
    exact Matrix.PosDef.one.smul (mul_pos hc_pos (Real.exp_pos _))
  have hcurv : ∀ g ∈ Ω, (1 : ℝ) • matrixBlockMetric M g ≤ matrixCurvature M g := by
    intro g _
    exact (gaussianWeight_matrixCurvature hc_pos.ne' g).symm.le
  have hpdf_eq : ∀ x : ℝ,
      (2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 2) = gaussianPDFReal 0 1 x := by
    intro x
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    norm_num
  have hM_int : IntegrableOn M Ω volume := by
    rw [integrableOn_univ, ← measurePreserving_realEquivEuclideanFinOne.integrable_comp_emb
      realEquivEuclideanFinOne.measurableEmbedding]
    change Integrable (fun x ↦ M (realEquivEuclideanFinOne x)) volume
    have h_eq : (fun x ↦ M (realEquivEuclideanFinOne x)) =
        fun x ↦ constMat1CLM (gaussianPDFReal 0 1 x) := by
      ext x i j
      simp [M, constMat1CLM_apply, hpdf_eq x]
    rw [h_eq]
    exact constMat1CLM.integrable_comp (integrable_gaussianPDFReal 0 1)
  have hf_int : IntegrableOn (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) Ω volume := by
    rw [integrableOn_univ, ← measurePreserving_realEquivEuclideanFinOne.integrable_comp_emb
      realEquivEuclideanFinOne.measurableEmbedding]
    change Integrable
      (fun x ↦ f (realEquivEuclideanFinOne x) ⬝ᵥ
        (M (realEquivEuclideanFinOne x) *ᵥ f (realEquivEuclideanFinOne x))) volume
    have h_eq :
        (fun x ↦ f (realEquivEuclideanFinOne x) ⬝ᵥ
          (M (realEquivEuclideanFinOne x) *ᵥ f (realEquivEuclideanFinOne x))) =
          fun x ↦ gaussianPDFReal 0 1 x * x ^ 2 := by
      ext x
      simp [f, M, dotProduct, Matrix.mulVec, hpdf_eq x]
      ring
    rw [h_eq]
    have h_memLp : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    have h_sq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
      simpa [Real.norm_eq_abs, sq_abs] using h_memLp.integrable_norm_rpow two_ne_zero (by norm_num)
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num),
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h_sq_int
    simpa [toReal_gaussianPDF, smul_eq_mul, mul_comm] using h_sq_int
  have hM_diff : ContDiffOn ℝ ⊤ M Ω := by
    convert gaussianWeight_contDiffOn ((2 * π) ^ (-(1 : ℝ) / 2)) Ω using 1
    ext g i j
    simp [M]
  exact ⟨⟨0, Set.mem_univ 0⟩, isOpen_univ, convex_univ, hM_diff,
    hM_pd, hM_int, hcurv, linearObservable_contDiffOn Ω, hf_int⟩

/-- Unconditional one-dimensional standard Gaussian base-case witness for
`ProbabilityTheory.MatrixWeightedPoincareHypothesis` (`n = d = 1`, `Ω = Set.univ`, `κ = 1`,
`M g = (2 * π) ^ (-1 / 2) * Real.exp (-‖g‖ ^ 2 / 2)`, and `f g = fun _ ↦ g 0`): the unit
Bakry--Émery curvature bound and Poincaré inequality hold under standard Lean axioms. -/
theorem poincare_gaussianReal_linear_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun g _ _ ↦ (2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2)
    let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun g _ ↦ g 0
    (∀ g ∈ Ω, (1 : ℝ) • matrixBlockMetric M g ≤ matrixCurvature M g) ∧
      matrixWeightedVar M Ω f ≤
        (1 / 1) * ∫ g in Ω,
          ∑ i : Fin 1,
            fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
              (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) := by
  intro Ω M f
  have hc_pos : 0 < (2 * π) ^ (-(1 : ℝ) / 2) := by positivity
  have hcurv : ∀ g ∈ Ω, (1 : ℝ) • matrixBlockMetric M g ≤ matrixCurvature M g := by
    intro g _
    exact (gaussianWeight_matrixCurvature hc_pos.ne' g).symm.le
  have hpdf_eq : ∀ x : ℝ,
      (2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / 2) = gaussianPDFReal 0 1 x := by
    intro x
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    norm_num
  have h_mass : (∫ x : ℝ, gaussianPDFReal 0 1 x) = 1 :=
    integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have h_first : (∫ x : ℝ, gaussianPDFReal 0 1 x * x) = 0 := by
    have h := integral_id_gaussianReal (μ := 0) (v := 1)
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)] at h
    simpa [smul_eq_mul] using h
  have h_second : (∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ 2) = 1 := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
    simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, NNReal.coe_one] at hvar
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)] at hvar
    simpa [smul_eq_mul] using hvar
  have h_mean_int : (∫ g in Ω, M g *ᵥ f g) = 0 := by
    rw [setIntegral_univ, integral_realEquivEuclideanFinOne]
    ext i
    rw [Fin.eq_zero i]
    have h_eval := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).integral_comp_comm
      (by
        have h_int1 : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * x) := by
          have h := (memLp_id_gaussianReal 1 (μ := 0) (v := 1)).integrable le_rfl
          rw [gaussianReal_of_var_ne_zero 0 (by norm_num),
            integrable_withDensity_iff (measurable_gaussianPDF _ _)
              (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
          simpa [toReal_gaussianPDF, smul_eq_mul, mul_comm] using h
        have h_eq :
            (fun x ↦ M (realEquivEuclideanFinOne x) *ᵥ f (realEquivEuclideanFinOne x)) =
              fun x ↦ fun _ : Fin 1 ↦ gaussianPDFReal 0 1 x * x := by
          ext x j
          simp [M, f, Matrix.mulVec, dotProduct, hpdf_eq x]
        change Integrable
          (fun x ↦ M (realEquivEuclideanFinOne x) *ᵥ f (realEquivEuclideanFinOne x)) volume
        rw [h_eq]
        exact integrable_pi_iff.mpr fun _ ↦ h_int1)
    simp only [ContinuousLinearMap.proj_apply] at h_eval
    rw [← h_eval]
    have h_eq :
        (fun x ↦ (M (realEquivEuclideanFinOne x) *ᵥ f (realEquivEuclideanFinOne x)) 0) =
          fun x ↦ gaussianPDFReal 0 1 x * x := by
      ext x
      simp [M, f, Matrix.mulVec, dotProduct, hpdf_eq x]
    rw [h_eq, h_first]
    rfl
  have h_mean : matrixWeightedMean M Ω f = 0 := by
    rw [matrixWeightedMean_def, h_mean_int, mulVec_zero]
  have h_var : matrixWeightedVar M Ω f = 1 := by
    rw [matrixWeightedVar_def, h_mean]
    simp only [sub_zero]
    rw [setIntegral_univ, integral_realEquivEuclideanFinOne]
    have h_eq :
        (fun x ↦ f (realEquivEuclideanFinOne x) ⬝ᵥ
          (M (realEquivEuclideanFinOne x) *ᵥ f (realEquivEuclideanFinOne x))) =
          fun x ↦ gaussianPDFReal 0 1 x * x ^ 2 := by
      ext x
      simp [f, M, dotProduct, Matrix.mulVec, hpdf_eq x]
      ring
    rw [h_eq, h_second]
  have h_rhs :
      (1 / 1) * (∫ g in Ω,
        ∑ i : Fin 1,
          fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) = 1 := by
    have h_eq_integrand :
        (fun g ↦ ∑ i : Fin 1,
          fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) =
          fun g ↦ M g 0 0 := by
      ext g
      exact linearObservable_dirichlet_integrand M g
    rw [h_eq_integrand, setIntegral_univ, integral_realEquivEuclideanFinOne]
    have h_eq : (fun x ↦ M (realEquivEuclideanFinOne x) 0 0) = gaussianPDFReal 0 1 := by
      ext x
      simp [M, hpdf_eq x]
    rw [h_eq, h_mass]
    norm_num
  refine ⟨hcurv, ?_⟩
  rw [h_var, h_rhs]

private lemma nonconvex_domain_isOpen :
    IsOpen {g : EuclideanSpace ℝ (Fin 1) | g 0 ∈ Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2} :=
  (isOpen_Ioo.union isOpen_Ioo).preimage coordZeroCLM.continuous

private lemma nonconvex_indicator_fderiv
    {g : EuclideanSpace ℝ (Fin 1)}
    (hg : g ∈ {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2}) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ if 0 < y 0 then (1 : ℝ) else 0)
      g = 0 := by
  rcases hg with hg1 | hg2
  · have h_open : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 < 0} :=
      isOpen_Iio.preimage coordZeroCLM.continuous
    have hg_mem : g ∈ {y : EuclideanSpace ℝ (Fin 1) | y 0 < 0} := by
      change g 0 < 0
      linarith [hg1.2]
    have h_ev :
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ if 0 < y 0 then (1 : ℝ) else 0) =ᶠ[𝓝 g]
          fun _ ↦ (0 : Fin 1 → ℝ) := by
      filter_upwards [h_open.mem_nhds hg_mem] with y hy
      ext i
      have hy_not : ¬ (0 < y 0) := not_lt.mpr (le_of_lt hy)
      simp [hy_not]
    exact ((hasFDerivAt_const (0 : Fin 1 → ℝ) g).congr_of_eventuallyEq h_ev).fderiv
  · have h_open : IsOpen {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0} :=
      isOpen_Ioi.preimage coordZeroCLM.continuous
    have hg_mem : g ∈ {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0} := by
      change 0 < g 0
      linarith [hg2.1]
    have h_ev :
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ fun _ : Fin 1 ↦ if 0 < y 0 then (1 : ℝ) else 0) =ᶠ[𝓝 g]
          fun _ ↦ (1 : Fin 1 → ℝ) := by
      filter_upwards [h_open.mem_nhds hg_mem] with y hy
      ext i
      have hy_pos : 0 < y 0 := hy
      simp [hy_pos]
    exact ((hasFDerivAt_const (1 : Fin 1 → ℝ) g).congr_of_eventuallyEq h_ev).fderiv

/-- Verification under standard Lean axioms that the non-convex disconnected counterexample
domain, Gaussian weight, and locally constant indicator satisfy every hypothesis of
`ProbabilityTheory.MatrixWeightedPoincareHypothesis` at `κ = 1` except convexity of `Ω`. -/
theorem nonconvex_counterexample_hypotheses :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) :=
      {g : EuclideanSpace ℝ (Fin 1) | g 0 ∈ Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2}
    let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun g _ _ ↦ Real.exp (-‖g‖ ^ 2 / 2)
    let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ :=
      fun g _ ↦ if 0 < g 0 then (1 : ℝ) else 0
    Ω.Nonempty ∧ IsOpen Ω ∧ ¬ Convex ℝ Ω ∧
      ContDiffOn ℝ ⊤ M Ω ∧ (∀ g ∈ Ω, (M g).PosDef) ∧ IntegrableOn M Ω volume ∧
      (∀ g ∈ Ω, (1 : ℝ) • matrixBlockMetric M g ≤ matrixCurvature M g) ∧
      ContDiffOn ℝ 1 f Ω ∧ IntegrableOn (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) Ω volume := by
  intro Ω M f
  have hΩ_ne : Ω.Nonempty := ⟨realEquivEuclideanFinOne (3 / 2), Or.inr ⟨by norm_num, by norm_num⟩⟩
  have hΩ_open : IsOpen Ω := nonconvex_domain_isOpen
  have hΩ_not_conv : ¬ Convex ℝ Ω := by
    intro hconv
    have h1 : realEquivEuclideanFinOne (-3 / 2) ∈ Ω := Or.inl ⟨by norm_num, by norm_num⟩
    have h2 : realEquivEuclideanFinOne (3 / 2) ∈ Ω := Or.inr ⟨by norm_num, by norm_num⟩
    have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h0 : ((1 / 2 : ℝ) • realEquivEuclideanFinOne (-3 / 2) +
        (1 / 2 : ℝ) • realEquivEuclideanFinOne (3 / 2)) 0 = 0 := by
      simp [PiLp.add_apply, PiLp.smul_apply]
      ring
    change ((1 / 2 : ℝ) • realEquivEuclideanFinOne (-3 / 2) +
        (1 / 2 : ℝ) • realEquivEuclideanFinOne (3 / 2)) 0 ∈ Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2 at hmid
    rw [h0] at hmid
    rcases hmid with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> linarith
  have hM_pd : ∀ g ∈ Ω, (M g).PosDef := by
    intro g _
    have h_eq : M g = Real.exp (-‖g‖ ^ 2 / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [← of_const_eq_smul_one]
    rw [h_eq]
    exact Matrix.PosDef.one.smul (Real.exp_pos _)
  have hcurv : ∀ g ∈ Ω, (1 : ℝ) • matrixBlockMetric M g ≤ matrixCurvature M g := by
    intro g _
    simpa only [one_mul] using (gaussianWeight_matrixCurvature one_ne_zero g).symm.le
  have h_exp_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2))
      (Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2) volume := by
    have h_cont : Continuous (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) := by fun_prop
    exact (h_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (Set.union_subset (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num)))
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) le_rfl)))
  have hM_int : IntegrableOn M Ω volume := by
    rw [integrableOn_preimage_realEquivEuclideanFinOne]
    have h_eq : (fun x ↦ M (realEquivEuclideanFinOne x)) =
        fun x ↦ constMat1CLM (Real.exp (-x ^ 2 / 2)) := by
      ext x i j
      simp [M, constMat1CLM_apply]
    rw [h_eq]
    exact constMat1CLM.integrable_comp h_exp_int
  have hf_diff : ContDiffOn ℝ 1 f Ω := by
    intro g hg
    rcases hg with hg1 | hg2
    · have h_open : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 < 0} :=
        isOpen_Iio.preimage coordZeroCLM.continuous
      have hg_mem : g ∈ {y : EuclideanSpace ℝ (Fin 1) | y 0 < 0} := by
        change g 0 < 0
        linarith [hg1.2]
      have h_ev : f =ᶠ[𝓝 g] fun _ ↦ (0 : Fin 1 → ℝ) := by
        filter_upwards [h_open.mem_nhds hg_mem] with y hy
        ext i
        have hy_not : ¬ (0 < y 0) := not_lt.mpr (le_of_lt hy)
        simp [f, hy_not]
      exact (contDiffAt_const.congr_of_eventuallyEq h_ev).contDiffWithinAt
    · have h_open : IsOpen {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0} :=
        isOpen_Ioi.preimage coordZeroCLM.continuous
      have hg_mem : g ∈ {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0} := by
        change 0 < g 0
        linarith [hg2.1]
      have h_ev : f =ᶠ[𝓝 g] fun _ ↦ (1 : Fin 1 → ℝ) := by
        filter_upwards [h_open.mem_nhds hg_mem] with y hy
        ext i
        have hy_pos : 0 < y 0 := hy
        simp [f, hy_pos]
      exact (contDiffAt_const.congr_of_eventuallyEq h_ev).contDiffWithinAt
  have hf_int : IntegrableOn (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) Ω volume := by
    rw [integrableOn_preimage_realEquivEuclideanFinOne]
    refine h_exp_int.mono' ?_ ?_
    · have h_meas : Measurable (fun x : ℝ ↦
          f (realEquivEuclideanFinOne x) ⬝ᵥ
            (M (realEquivEuclideanFinOne x) *ᵥ f (realEquivEuclideanFinOne x))) := by
        simp only [f, M, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
          realEquivEuclideanFinOne_apply, realEquivEuclideanFinOne_norm_sq]
        exact (Measurable.ite measurableSet_Ioi measurable_const measurable_const).mul
          ((by fun_prop : Measurable (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2))).mul
            (Measurable.ite measurableSet_Ioi measurable_const measurable_const))
      exact h_meas.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      simp only [f, M, dotProduct, Matrix.mulVec, Fin.sum_univ_one, realEquivEuclideanFinOne_apply,
        realEquivEuclideanFinOne_norm_sq, Real.norm_eq_abs]
      split_ifs with hx
      · simp [hx, abs_of_pos (Real.exp_pos _)]
      · simp [hx, (Real.exp_pos _).le]
  have hM_diff : ContDiffOn ℝ ⊤ M Ω := by
    convert gaussianWeight_contDiffOn 1 Ω using 1
    ext g i j
    simp [M]
  exact ⟨hΩ_ne, hΩ_open, hΩ_not_conv, hM_diff, hM_pd, hM_int, hcurv, hf_diff, hf_int⟩

/-- Unconditional sharpness counterexample showing that convexity of `Ω` cannot be omitted from
`ProbabilityTheory.MatrixWeightedPoincareHypothesis`: on the disconnected open set
`Ω = {g : EuclideanSpace ℝ (Fin 1) | g 0 ∈ Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2}` with smooth
positive-definite integrable Gaussian weight `M g = fun _ _ ↦ Real.exp (-‖g‖ ^ 2 / 2)`
(satisfying `(1 : ℝ) • matrixBlockMetric M g ≤ matrixCurvature M g` on `Ω`) and smooth locally
constant indicator `f g = fun _ ↦ if 0 < g 0 then (1 : ℝ) else 0`, the Dirichlet energy vanishes
while `matrixWeightedVar M Ω f > 0`. -/
theorem not_matrixWeightedVar_le_of_nonconvex :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) :=
      {g : EuclideanSpace ℝ (Fin 1) | g 0 ∈ Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2}
    let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun g _ _ ↦ Real.exp (-‖g‖ ^ 2 / 2)
    let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ :=
      fun g _ ↦ if 0 < g 0 then (1 : ℝ) else 0
    ¬ (matrixWeightedVar M Ω f ≤
      (1 / 1) * ∫ g in Ω,
        ∑ i : Fin 1,
          fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) := by
  intro Ω M f
  have hΩ_open : IsOpen Ω := nonconvex_domain_isOpen
  set w : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / 2)
  set I : ℝ := ∫ x in Set.Ioo (1 : ℝ) 2, w x
  have hw_cont : Continuous w := by fun_prop
  have hw_int_pos : IntegrableOn w (Set.Ioo (1 : ℝ) 2) volume :=
    (hw_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hw_int_neg : IntegrableOn w (Set.Ioo (-2 : ℝ) (-1)) volume :=
    (hw_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hI_symm : (∫ x in Set.Ioo (-2 : ℝ) (-1), w x) = I := by
    have h_pre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo (-2 : ℝ) (-1) = Set.Ioo (1 : ℝ) 2 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have h_mp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding w (Set.Ioo (-2 : ℝ) (-1))
    rw [h_pre] at h_mp
    have h_even : (fun x : ℝ ↦ w (-x)) = w := by
      ext x
      simp [w]
    rw [h_even] at h_mp
    exact h_mp.symm
  have hI_pos : 0 < I := by
    have h_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (1 : ℝ) 2)] w :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun x _ ↦ (Real.exp_pos _).le
    have h_supp : Function.support w ∩ Set.Ioo (1 : ℝ) 2 = Set.Ioo (1 : ℝ) 2 := by
      ext x
      simp [w, (Real.exp_pos _).ne']
    rw [setIntegral_pos_iff_support_of_nonneg_ae h_nonneg hw_int_pos, h_supp, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have h_disj : Disjoint (Set.Ioo (-2 : ℝ) (-1)) (Set.Ioo (1 : ℝ) 2) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have h_total_mass : (∫ g in Ω, Real.exp (-‖g‖ ^ 2 / 2)) = 2 * I := by
    rw [setIntegral_preimage_realEquivEuclideanFinOne]
    have h_eq : (fun x ↦ Real.exp (-‖realEquivEuclideanFinOne x‖ ^ 2 / 2)) = w := by
      ext x
      simp [w]
    rw [h_eq, setIntegral_union h_disj measurableSet_Ioo hw_int_neg hw_int_pos, hI_symm]
    ring
  have hZ : matrixWeightTotal M Ω = (2 * I) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [matrixWeightTotal_def]
    have h_eq : M = fun g ↦ Real.exp (-‖g‖ ^ 2 / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext g i j
      rw [← of_const_eq_smul_one]
    rw [h_eq, integral_smul_const (fun g ↦ Real.exp (-‖g‖ ^ 2 / 2))
      (1 : Matrix (Fin 1) (Fin 1) ℝ), h_total_mass]
  have h_mf_int : (∫ g in Ω, M g *ᵥ f g) = fun _ : Fin 1 ↦ I := by
    rw [setIntegral_preimage_realEquivEuclideanFinOne]
    have h_eq :
        (fun x ↦ M (realEquivEuclideanFinOne x) *ᵥ f (realEquivEuclideanFinOne x)) =
          fun x ↦ if 0 < x then (fun _ : Fin 1 ↦ w x) else 0 := by
      funext x
      split_ifs with hx
      · ext i
        simp [M, f, Matrix.mulVec, dotProduct, hx, w]
      · ext i
        simp [M, f, Matrix.mulVec, dotProduct, hx]
    have h_int_pos_vec : IntegrableOn (fun x ↦ if 0 < x then (fun _ : Fin 1 ↦ w x) else 0)
        (Set.Ioo (1 : ℝ) 2) volume := by
      have h_base : IntegrableOn (fun x ↦ fun _ : Fin 1 ↦ w x) (Set.Ioo (1 : ℝ) 2) volume :=
        (integrable_pi_iff (μ := volume.restrict (Set.Ioo (1 : ℝ) 2))).mpr fun _ ↦ hw_int_pos
      refine h_base.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      have hx_pos : 0 < x := lt_trans zero_lt_one hx.1
      simp [hx_pos]
    have h_int_neg_vec : IntegrableOn (fun x ↦ if 0 < x then (fun _ : Fin 1 ↦ w x) else 0)
        (Set.Ioo (-2 : ℝ) (-1)) volume := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ioo (-2 : ℝ) (-1))).congr_fun
        (fun x hx ↦ ?_) measurableSet_Ioo
      have hx_not : ¬ (0 < x) := not_lt.mpr (by linarith [hx.2])
      simp [hx_not]
    rw [h_eq, setIntegral_union h_disj measurableSet_Ioo h_int_neg_vec h_int_pos_vec]
    have h_neg_zero :
        (∫ x in Set.Ioo (-2 : ℝ) (-1), if 0 < x then (fun _ : Fin 1 ↦ w x) else 0) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx_not : ¬ (0 < x) := not_lt.mpr (by linarith [hx.2])
      simp [hx_not]
    have h_pos_val :
        (∫ x in Set.Ioo (1 : ℝ) 2, if 0 < x then (fun _ : Fin 1 ↦ w x) else 0) =
          fun _ : Fin 1 ↦ I := by
      have h_congr :
          (∫ x in Set.Ioo (1 : ℝ) 2, if 0 < x then (fun _ : Fin 1 ↦ w x) else 0) =
            ∫ x in Set.Ioo (1 : ℝ) 2, (fun _ : Fin 1 ↦ w x) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have hx_pos : 0 < x := lt_trans zero_lt_one hx.1
        simp [hx_pos]
      rw [h_congr]
      ext i
      rw [Fin.eq_zero i]
      have h_proj :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).integral_comp_comm
          ((integrable_pi_iff (μ := volume.restrict (Set.Ioo (1 : ℝ) 2))).mpr fun _ ↦ hw_int_pos)
      simpa using h_proj.symm
    rw [h_neg_zero, zero_add, h_pos_val]
  have h_mean : matrixWeightedMean M Ω f = fun _ : Fin 1 ↦ 1 / 2 := by
    rw [matrixWeightedMean_def, hZ, h_mf_int, smul_one_inv (by positivity)]
    ext i
    simp [Matrix.smul_mulVec]
    field_simp [hI_pos.ne']
  have h_var : matrixWeightedVar M Ω f = I / 2 := by
    rw [matrixWeightedVar_def]
    have h_congr :
        (∫ g in Ω, (f g - matrixWeightedMean M Ω f) ⬝ᵥ
          (M g *ᵥ (f g - matrixWeightedMean M Ω f))) =
          ∫ g in Ω, (1 / 4 : ℝ) * Real.exp (-‖g‖ ^ 2 / 2) := by
      refine setIntegral_congr_fun hΩ_open.measurableSet fun g hg ↦ ?_
      rw [h_mean]
      simp only [f, M, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.sub_apply]
      rcases hg with hg1 | hg2
      · have hg_not : ¬ (0 < g 0) := not_lt.mpr (by linarith [hg1.2])
        simp [hg_not]
        ring
      · have hg_pos : 0 < g 0 := lt_trans zero_lt_one hg2.1
        simp [hg_pos]
        ring
    rw [h_congr, integral_const_mul, h_total_mass]
    ring
  have h_rhs :
      (1 / 1) * (∫ g in Ω,
        ∑ i : Fin 1,
          fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) = 0 := by
    have h_zero :
        (∫ g in Ω,
          ∑ i : Fin 1,
            fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
              (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun g hg ↦ ?_
      rw [nonconvex_indicator_fderiv hg]
      simp
    rw [h_zero, mul_zero]
  rw [h_var, h_rhs]
  linarith

/-- Verification under standard Lean axioms that the flat-weight zero-curvature counterexample
satisfies every hypothesis of `ProbabilityTheory.MatrixWeightedPoincareHypothesis` except
`κ > 0`. -/
theorem zero_curvature_counterexample_hypotheses :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) :=
      {g : EuclideanSpace ℝ (Fin 1) | g 0 ∈ Set.Ioo (-2) 2}
    let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun g _ ↦ g 0
    Ω.Nonempty ∧ IsOpen Ω ∧ Convex ℝ Ω ∧
      ContDiffOn ℝ ⊤ M Ω ∧ (∀ g ∈ Ω, (M g).PosDef) ∧ IntegrableOn M Ω volume ∧
      (∀ g ∈ Ω, matrixCurvature M g = 0) ∧
      ContDiffOn ℝ 1 f Ω ∧ IntegrableOn (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) Ω volume := by
  intro Ω M f
  have hΩ_ne : Ω.Nonempty := ⟨0, by simp [Ω]⟩
  have hΩ_open : IsOpen Ω := isOpen_Ioo.preimage coordZeroCLM.continuous
  have hΩ_conv : Convex ℝ Ω := (convex_Ioo (-2 : ℝ) 2).linear_preimage coordZeroCLM.toLinearMap
  have hM_diff : ContDiffOn ℝ ⊤ M Ω := contDiffOn_const
  have hM_pd : ∀ g ∈ Ω, (M g).PosDef := fun _ _ ↦ Matrix.PosDef.one
  have hM_int : IntegrableOn M Ω volume := by
    rw [integrableOn_preimage_realEquivEuclideanFinOne]
    exact integrableOn_const (C := (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hcurv : ∀ g ∈ Ω, matrixCurvature M g = 0 := by
    intro g _
    ext p q
    rcases p with ⟨i, a⟩
    rcases q with ⟨j, b⟩
    have hf1 : fderiv ℝ M = 0 := by
      ext y v r s
      change (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) y v)
        r s = 0
      rw [fderiv_const_apply]
      simp
    simp [matrixCurvature_apply, matrixCurvatureBlock_def, partialDerivMatrix_def,
      secondPartialDerivMatrix_def, hf1]
  have hf_int : IntegrableOn (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) Ω volume := by
    rw [integrableOn_preimage_realEquivEuclideanFinOne]
    have h_eq :
        (fun x ↦ f (realEquivEuclideanFinOne x) ⬝ᵥ
          (M (realEquivEuclideanFinOne x) *ᵥ f (realEquivEuclideanFinOne x))) =
          fun x ↦ x ^ 2 := by
      ext x
      simp [f, M, Matrix.one_mulVec, dotProduct]
      ring
    rw [h_eq]
    exact (continuous_pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
      Set.Ioo_subset_Icc_self
  exact ⟨hΩ_ne, hΩ_open, hΩ_conv, hM_diff, hM_pd, hM_int, hcurv,
    linearObservable_contDiffOn Ω, hf_int⟩

/-- Unconditional sharpness counterexample showing that strict positivity `κ > 0` of the curvature
lower bound cannot be relaxed to `κ = 0` in `ProbabilityTheory.MatrixWeightedPoincareHypothesis`:
on `Ω = {g : EuclideanSpace ℝ (Fin 1) | g 0 ∈ Set.Ioo (-2) 2}` with flat unit weight `M g = 1`
(`matrixCurvature M g = 0`) and `f g = fun _ ↦ g 0`, one has `matrixWeightedVar M Ω f = 16 / 3`
while the Dirichlet integral is `4`. -/
theorem not_matrixWeightedVar_le_of_zero_curvature :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) :=
      {g : EuclideanSpace ℝ (Fin 1) | g 0 ∈ Set.Ioo (-2) 2}
    let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun g _ ↦ g 0
    ¬ (matrixWeightedVar M Ω f ≤
      (1 / 1) * ∫ g in Ω,
        ∑ i : Fin 1,
          fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) := by
  intro Ω M f
  have hle : (-2 : ℝ) ≤ 2 := by norm_num
  have h_mf_int : (∫ g in Ω, M g *ᵥ f g) = 0 := by
    rw [setIntegral_preimage_realEquivEuclideanFinOne]
    have h_eq :
        (fun x ↦ M (realEquivEuclideanFinOne x) *ᵥ f (realEquivEuclideanFinOne x)) =
          fun x ↦ fun _ : Fin 1 ↦ x := by
      ext x i
      simp [M, f, Matrix.one_mulVec]
    rw [h_eq]
    ext i
    rw [Fin.eq_zero i]
    have h_int_id : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioo (-2 : ℝ) 2) volume :=
      continuous_id.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
        Set.Ioo_subset_Icc_self
    have h_proj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).integral_comp_comm
        ((integrable_pi_iff (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2))).mpr fun _ ↦ h_int_id)
    simp only [ContinuousLinearMap.proj_apply] at h_proj
    rw [← h_proj, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
      integral_id]
    norm_num
  have h_mean : matrixWeightedMean M Ω f = 0 := by
    rw [matrixWeightedMean_def, h_mf_int, mulVec_zero]
  have h_var : matrixWeightedVar M Ω f = 16 / 3 := by
    rw [matrixWeightedVar_def, h_mean]
    simp only [sub_zero]
    rw [setIntegral_preimage_realEquivEuclideanFinOne]
    have h_eq :
        (fun x ↦ f (realEquivEuclideanFinOne x) ⬝ᵥ
          (M (realEquivEuclideanFinOne x) *ᵥ f (realEquivEuclideanFinOne x))) =
          fun x ↦ x ^ 2 := by
      ext x
      simp [f, M, Matrix.one_mulVec, dotProduct]
      ring
    rw [h_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
      integral_pow]
    norm_num
  have h_rhs :
      (1 / 1) * (∫ g in Ω,
        ∑ i : Fin 1,
          fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) = 4 := by
    have h_eq_integrand :
        (fun g ↦ ∑ i : Fin 1,
          fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
            (M g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1))) =
          fun g ↦ M g 0 0 := by
      ext g
      exact linearObservable_dirichlet_integrand M g
    rw [h_eq_integrand, setIntegral_preimage_realEquivEuclideanFinOne]
    have h_eq : (fun x ↦ M (realEquivEuclideanFinOne x) 0 0) = fun _ : ℝ ↦ (1 : ℝ) := rfl
    rw [h_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_const]
    norm_num
  rw [h_var, h_rhs]
  norm_num

end ProbabilityTheory
