/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.TorusLogSobolev.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Multi-Player Pairwise Interactions, Cross-Hessian, and Uniform Constants on Flat Tori

This module defines $C^2$ multi-player pairwise interaction potentials on products of flat tori
$\prod_{i=1}^K \mathbb{T}^{d_i}$ (`Dynamics.EuclideanTorus (dims i)`), together with:

1. **Pairwise and multi-player convolutions**: `PairwiseInteraction`, `IsPairwiseZeroSum`,
   `playerLoss`, `interactionStar`, `signedInteractionStar`, `multiInteraction`, joint continuity,
   $C^2$ smoothing of convolutions against finite measures (`isTorusContDiff_interactionStar`,
   `isTorusContDiff_multiInteraction`), and differentiation under the integral
   (`torusGrad_interactionStar`, `torusGrad_multiInteraction`).
2. **Coordinate-free cross-Hessian**: `crossHessian`, lift evaluations (`crossHessian_mk`,
   `crossHessian_mk_mk`), joint continuity (`continuous_crossHessian`), and skew-adjointness
   `crossHessian I j i zⱼ zᵢ = -(crossHessian I i j zᵢ zⱼ).adjoint` under `IsPairwiseZeroSum`.
3. **Uniform interaction constants and bounds**: `interactionSupNorm`, `interactionCrossLipConst`,
   `interactionM0`, `interactionOsc`, `interactionM1`, `interactionM2`, `interactionGradLip`,
   row/column-sum bounds, `interactionOsc ≤ 2 * interactionM0`, and pointwise/gradient bounds
   for `interactionStar` and `multiInteraction`.

## Main declarations

* `PaperLib.ProbabilityTheory.PairwiseInteraction`,
  `PaperLib.ProbabilityTheory.IsPairwiseZeroSum`,
  `PaperLib.ProbabilityTheory.isPairwiseZeroSum_def`,
  `PaperLib.ProbabilityTheory.isPairwiseZeroSum_iff`,
  `PaperLib.ProbabilityTheory.isTorusContDiff_pot_left`,
  `PaperLib.ProbabilityTheory.isTorusContDiff_pot_right`,
  `PaperLib.ProbabilityTheory.continuous_pot`, `PaperLib.ProbabilityTheory.playerLoss`,
  `PaperLib.ProbabilityTheory.interactionStar`, `PaperLib.ProbabilityTheory.signedInteractionStar`,
  `PaperLib.ProbabilityTheory.multiInteraction`,
  `PaperLib.ProbabilityTheory.isTorusContDiff_interactionStar`,
  `PaperLib.ProbabilityTheory.torusGrad_interactionStar`,
  `PaperLib.ProbabilityTheory.isTorusContDiff_multiInteraction`,
  `PaperLib.ProbabilityTheory.torusGrad_multiInteraction`.
* `PaperLib.ProbabilityTheory.crossHessian`, `PaperLib.ProbabilityTheory.crossHessian_def`,
  `PaperLib.ProbabilityTheory.crossHessian_mk`, `PaperLib.ProbabilityTheory.crossHessian_mk_mk`,
  `PaperLib.ProbabilityTheory.continuous_crossHessian`,
  `PaperLib.ProbabilityTheory.IsPairwiseZeroSum.crossHessian_eq_neg_adjoint`,
  `PaperLib.ProbabilityTheory.IsPairwiseZeroSum.norm_crossHessian_symm`.
* `PaperLib.ProbabilityTheory.interactionSupNorm`,
  `PaperLib.ProbabilityTheory.interactionCrossLipConst`,
  `PaperLib.ProbabilityTheory.interactionM0`, `PaperLib.ProbabilityTheory.interactionOsc`,
  `PaperLib.ProbabilityTheory.interactionM1`, `PaperLib.ProbabilityTheory.interactionM2`,
  `PaperLib.ProbabilityTheory.interactionGradLip`,
  `PaperLib.ProbabilityTheory.IsPairwiseZeroSum.interactionCrossLipConst_symm`,
  `PaperLib.ProbabilityTheory.interactionOsc_le_two_mul_interactionM0`,
  `PaperLib.ProbabilityTheory.sum_interactionCrossLipConst_erase_le_interactionM2`,
  `IsPairwiseZeroSum.sum_interactionCrossLipConst_erase_left_le_interactionM2`,
  `PaperLib.ProbabilityTheory.abs_interactionStar_pot_le`,
  `PaperLib.ProbabilityTheory.abs_multiInteraction_le_interactionM0`,
  `PaperLib.ProbabilityTheory.norm_torusGrad_multiInteraction_le_interactionGradLip`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

section Helpers

private lemma continuous_prod_of_comp_isOpenQuotientMap {X Y Z W E : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    [TopologicalSpace E] [Nonempty X] [Nonempty Z] {f : X → Y} {g : Z → W}
    (hf : IsOpenQuotientMap f) (hg : IsOpenQuotientMap g) {F : Y × W → E}
    (hF : Continuous fun p : X × Z ↦ F (f p.1, g p.2)) : Continuous F :=
  (isOpenQuotientMap_prodMap_iff.mpr ⟨hf, hg⟩).continuous_comp_iff.mp hF

private lemma hasFDerivAt_integral_of_continuous_fderiv {E Y H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [SecondCountableTopology H]
    {μ : Measure Y} [IsFiniteMeasure μ] {F : E → Y → H} {F' : E → Y → E →L[ℝ] H}
    (hFc : Continuous (Function.uncurry F)) (hF'c : Continuous (Function.uncurry F'))
    (hdiff : ∀ x y, HasFDerivAt (fun u ↦ F u y) (F' x y) x) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ y, F x y ∂μ) (∫ y, F' x₀ y ∂μ) x₀ := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod isCompact_univ).bddAbove_image
    hF'c.norm.continuousOn
  have hF_int : ∀ x, Integrable (F x) μ := fun x ↦
    (hFc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ zero_lt_one)
    (.of_forall fun x ↦ (hF_int x).aestronglyMeasurable) (hF_int x₀)
    (hF'c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall fun y x hx ↦ hM ⟨(x, y), ⟨ball_subset_closedBall hx, mem_univ y⟩, rfl⟩)
    (integrable_const M) (.of_forall fun y x _ ↦ hdiff x y)

private lemma continuous_integral_of_continuous {E Y H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [SecondCountableTopology H]
    {μ : Measure Y} [IsFiniteMeasure μ] {F : E → Y → H}
    (hFc : Continuous (Function.uncurry F)) : Continuous fun x ↦ ∫ y, F x y ∂μ := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod isCompact_univ).bddAbove_image
    hFc.norm.continuousOn
  refine continuousAt_of_dominated (bound := fun _ ↦ max M 0)
    (eventually_of_mem (ball_mem_nhds x₀ zero_lt_one) fun x _ ↦
      (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (eventually_of_mem (ball_mem_nhds x₀ zero_lt_one) fun x hx ↦ .of_forall fun y ↦
      (hM ⟨(x, y), ⟨ball_subset_closedBall hx, mem_univ y⟩, rfl⟩).trans (le_max_left _ _))
    (integrable_const _) (.of_forall fun y ↦
      (hFc.comp (continuous_id.prodMk continuous_const)).continuousAt)

private lemma le_finset_sup_toNNReal {K : ℕ} {f : Fin K → ℝ} (hf : ∀ i, 0 ≤ f i) (i : Fin K) :
    f i ≤ ((Finset.univ.sup fun k : Fin K ↦ (f k).toNNReal : ℝ≥0) : ℝ) :=
  (Real.coe_toNNReal _ (hf i)).symm.le.trans <| NNReal.coe_le_coe.mpr <|
    Finset.le_sup (f := fun k : Fin K ↦ (f k).toNNReal) (Finset.mem_univ i)

end Helpers

/-- A $C^2$ multi-player pairwise interaction potential family $W_{ij} \in
C^2(\mathbb{T}^{d_i} \times \mathbb{T}^{d_j})$ indexed by `i j : Fin K`. -/
@[ext]
structure PairwiseInteraction (K : ℕ) (dims : Fin K → ℕ) where
  /-- Pairwise interaction potential `W_{ij} : 𝕋^{d_i} × 𝕋^{d_j} → ℝ`. -/
  pot : ∀ i j : Fin K, Dynamics.EuclideanTorus (dims i) → Dynamics.EuclideanTorus (dims j) → ℝ
  /-- Joint $C^2$ regularity of the periodic lift of `pot i j` for `i ≠ j`. -/
  contDiff_pot : ∀ (i j : Fin K), i ≠ j →
    ContDiff ℝ 2 fun p : EuclideanSpace ℝ (Fin (dims i)) × EuclideanSpace ℝ (Fin (dims j)) ↦
      pot i j (Dynamics.euclideanTorusMk (dims i) p.1) (Dynamics.euclideanTorusMk (dims j) p.2)

section PairwiseInteractionDefs

variable {K : ℕ} {dims : Fin K → ℕ}

/-- A pairwise interaction is **pairwise zero-sum** if $W_{ij}(x_i, x_j) = -W_{ji}(x_j, x_i)$
for all $i \ne j$ and all $x_i, x_j$. -/
@[expose] def IsPairwiseZeroSum (I : PairwiseInteraction K dims) : Prop :=
  ∀ i j : Fin K, i ≠ j →
    ∀ (x : Dynamics.EuclideanTorus (dims i)) (y : Dynamics.EuclideanTorus (dims j)),
      I.pot i j x y = -I.pot j i y x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsPairwiseZeroSum`. -/
lemma isPairwiseZeroSum_def (I : PairwiseInteraction K dims) :
    IsPairwiseZeroSum I = (∀ i j : Fin K, i ≠ j → ∀ x y, I.pot i j x y = -I.pot j i y x) := rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsPairwiseZeroSum`. -/
lemma isPairwiseZeroSum_iff (I : PairwiseInteraction K dims) :
    IsPairwiseZeroSum I ↔ (∀ i j : Fin K, i ≠ j → ∀ x y, I.pot i j x y = -I.pot j i y x) :=
  Iff.rfl

/-- Fixing the second argument of `I.pot i j` (`i ≠ j`) gives a $C^2$ torus function. -/
theorem isTorusContDiff_pot_left (I : PairwiseInteraction K dims) {i j : Fin K} (hij : i ≠ j)
    (y : Dynamics.EuclideanTorus (dims j)) : IsTorusContDiff 2 (fun x ↦ I.pot i j x y) := by
  obtain ⟨y₀, rfl⟩ := Dynamics.surjective_euclideanTorusMk (dims j) y
  exact (I.contDiff_pot i j hij).comp (contDiff_id.prodMk contDiff_const)

/-- Fixing the first argument of `I.pot i j` (`i ≠ j`) gives a $C^2$ torus function. -/
theorem isTorusContDiff_pot_right (I : PairwiseInteraction K dims) {i j : Fin K} (hij : i ≠ j)
    (x : Dynamics.EuclideanTorus (dims i)) : IsTorusContDiff 2 (fun y ↦ I.pot i j x y) := by
  obtain ⟨x₀, rfl⟩ := Dynamics.surjective_euclideanTorusMk (dims i) x
  exact (I.contDiff_pot i j hij).comp (contDiff_const.prodMk contDiff_id)

/-- For `i ≠ j`, `Function.uncurry (I.pot i j)` is jointly continuous on the product torus. -/
theorem continuous_pot (I : PairwiseInteraction K dims) {i j : Fin K} (hij : i ≠ j) :
    Continuous (Function.uncurry (I.pot i j)) :=
  continuous_prod_of_comp_isOpenQuotientMap QuotientAddGroup.isOpenQuotientMap_mk
    QuotientAddGroup.isOpenQuotientMap_mk (I.contDiff_pot i j hij).continuous

/-- Left-argument continuity of `I.pot i j` for `i ≠ j`. -/
theorem continuous_pot_left (I : PairwiseInteraction K dims) {i j : Fin K} (hij : i ≠ j)
    (y : Dynamics.EuclideanTorus (dims j)) : Continuous (fun x ↦ I.pot i j x y) :=
  (isTorusContDiff_pot_left I hij y).continuous

/-- Right-argument continuity of `I.pot i j` for `i ≠ j`. -/
theorem continuous_pot_right (I : PairwiseInteraction K dims) {i j : Fin K} (hij : i ≠ j)
    (x : Dynamics.EuclideanTorus (dims i)) : Continuous (fun y ↦ I.pot i j x y) :=
  (isTorusContDiff_pot_right I hij x).continuous

/-- The $i$-th player's full loss $U_i(x) = \sum_{j \ne i} W_{ij}(x_i, x_j)$. -/
@[expose] def playerLoss (I : PairwiseInteraction K dims) (i : Fin K)
    (x : ∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, I.pot i j (x i) (x j)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.playerLoss`. -/
lemma playerLoss_def (I : PairwiseInteraction K dims) (i : Fin K)
    (x : ∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) :
    playerLoss I i x = ∑ j ∈ Finset.univ.erase i, I.pot i j (x i) (x j) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.playerLoss`. -/
@[simp, grind =]
lemma playerLoss_apply (I : PairwiseInteraction K dims) (i : Fin K)
    (x : ∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) :
    playerLoss I i x = ∑ j ∈ Finset.univ.erase i, I.pot i j (x i) (x j) := rfl

/-- Continuity of `playerLoss I i` on the product torus $\prod_m \mathbb{T}^{d_m}$. -/
theorem continuous_playerLoss (I : PairwiseInteraction K dims) (i : Fin K) :
    Continuous (playerLoss I i) := by
  classical
  exact continuous_finsetSum _ fun j hj ↦
    (continuous_pot I (Finset.ne_of_mem_erase hj).symm).comp
      (Continuous.prodMk (continuous_apply i) (continuous_apply j))

/-- Pairwise convolution $(W \star \mu)(x) = \int W(x, y)\,d\mu(y)$. -/
@[expose] def interactionStar {d₁ d₂ : ℕ}
    (W : Dynamics.EuclideanTorus d₁ → Dynamics.EuclideanTorus d₂ → ℝ)
    (μ : Measure (Dynamics.EuclideanTorus d₂)) (x : Dynamics.EuclideanTorus d₁) : ℝ :=
  ∫ y, W x y ∂μ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.interactionStar`. -/
lemma interactionStar_def {d₁ d₂ : ℕ}
    (W : Dynamics.EuclideanTorus d₁ → Dynamics.EuclideanTorus d₂ → ℝ)
    (μ : Measure (Dynamics.EuclideanTorus d₂)) (x : Dynamics.EuclideanTorus d₁) :
    interactionStar W μ x = ∫ y, W x y ∂μ := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.interactionStar`. -/
@[simp, grind =]
lemma interactionStar_apply {d₁ d₂ : ℕ}
    (W : Dynamics.EuclideanTorus d₁ → Dynamics.EuclideanTorus d₂ → ℝ)
    (μ : Measure (Dynamics.EuclideanTorus d₂)) (x : Dynamics.EuclideanTorus d₁) :
    interactionStar W μ x = ∫ y, W x y ∂μ := rfl

/-- Signed pairwise convolution $(W \star (\mu - \mu'))(x) = (W \star \mu)(x) - (W \star \mu')(x)$.
-/
@[expose] def signedInteractionStar {d₁ d₂ : ℕ}
    (W : Dynamics.EuclideanTorus d₁ → Dynamics.EuclideanTorus d₂ → ℝ)
    (μ μ' : Measure (Dynamics.EuclideanTorus d₂)) (x : Dynamics.EuclideanTorus d₁) : ℝ :=
  interactionStar W μ x - interactionStar W μ' x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.signedInteractionStar`. -/
lemma signedInteractionStar_def {d₁ d₂ : ℕ}
    (W : Dynamics.EuclideanTorus d₁ → Dynamics.EuclideanTorus d₂ → ℝ)
    (μ μ' : Measure (Dynamics.EuclideanTorus d₂)) (x : Dynamics.EuclideanTorus d₁) :
    signedInteractionStar W μ μ' x = interactionStar W μ x - interactionStar W μ' x := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.signedInteractionStar`. -/
@[simp, grind =]
lemma signedInteractionStar_apply {d₁ d₂ : ℕ}
    (W : Dynamics.EuclideanTorus d₁ → Dynamics.EuclideanTorus d₂ → ℝ)
    (μ μ' : Measure (Dynamics.EuclideanTorus d₂)) (x : Dynamics.EuclideanTorus d₁) :
    signedInteractionStar W μ μ' x = interactionStar W μ x - interactionStar W μ' x := rfl

/-- Signed pairwise convolution vanishes when both measures agree. -/
lemma signedInteractionStar_self {d₁ d₂ : ℕ}
    (W : Dynamics.EuclideanTorus d₁ → Dynamics.EuclideanTorus d₂ → ℝ)
    (μ : Measure (Dynamics.EuclideanTorus d₂)) (x : Dynamics.EuclideanTorus d₁) :
    signedInteractionStar W μ μ x = 0 := sub_self _

/-- Multi-player mean-field potential $(U_i \star \nu^{-i})(x_i) = \sum_{j \ne i}
(W_{ij} \star \nu^j)(x_i)$. -/
@[expose] def multiInteraction (I : PairwiseInteraction K dims)
    (ν : ∀ j : Fin K, Measure (Dynamics.EuclideanTorus (dims j))) (i : Fin K)
    (x : Dynamics.EuclideanTorus (dims i)) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, interactionStar (I.pot i j) (ν j) x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.multiInteraction`. -/
lemma multiInteraction_def (I : PairwiseInteraction K dims)
    (ν : ∀ j : Fin K, Measure (Dynamics.EuclideanTorus (dims j))) (i : Fin K)
    (x : Dynamics.EuclideanTorus (dims i)) : multiInteraction I ν i x =
      ∑ j ∈ Finset.univ.erase i, interactionStar (I.pot i j) (ν j) x := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.multiInteraction`. -/
@[simp, grind =]
lemma multiInteraction_apply (I : PairwiseInteraction K dims)
    (ν : ∀ j : Fin K, Measure (Dynamics.EuclideanTorus (dims j))) (i : Fin K)
    (x : Dynamics.EuclideanTorus (dims i)) : multiInteraction I ν i x =
      ∑ j ∈ Finset.univ.erase i, interactionStar (I.pot i j) (ν j) x := rfl

private def potLift (I : PairwiseInteraction K dims) (i j : Fin K)
    (p : EuclideanSpace ℝ (Fin (dims i)) × EuclideanSpace ℝ (Fin (dims j))) : ℝ :=
  I.pot i j (Dynamics.euclideanTorusMk (dims i) p.1) (Dynamics.euclideanTorusMk (dims j) p.2)

private lemma potLift_fderiv_snd_periodic (I : PairwiseInteraction K dims) (i j : Fin K)
    (x : EuclideanSpace ℝ (Fin (dims i))) (y : EuclideanSpace ℝ (Fin (dims j))) :
    fderiv ℝ (potLift I i j) (x, Quotient.out (Dynamics.euclideanTorusMk (dims j) y)) =
      fderiv ℝ (potLift I i j) (x, y) := by
  let c := Quotient.out (Dynamics.euclideanTorusMk (dims j) y) - y
  have hc : c ∈ Dynamics.euclideanIntLattice (dims j) :=
    Dynamics.euclideanTorusMk_eq_iff.mp (Quotient.out_eq (Dynamics.euclideanTorusMk (dims j) y))
  have hper : Function.Periodic (potLift I i j) (0, c) := fun p ↦ by
    have hc0 : Dynamics.euclideanTorusMk (dims j) c = 0 :=
      Dynamics.euclideanTorusMk_eq_iff.mpr (by simpa using hc)
    simp [potLift, map_add, hc0]
  simpa [c, add_sub_cancel] using hper.fderiv (𝕜 := ℝ) (x, y)

private lemma potLift_fderiv_left (I : PairwiseInteraction K dims) {i j : Fin K} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin (dims i))) (y : Dynamics.EuclideanTorus (dims j)) :
    fderiv ℝ (fun u ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) u) y) x =
      (fderiv ℝ (potLift I i j) (x, Quotient.out y)).comp (ContinuousLinearMap.inl ℝ _ _) := by
  obtain ⟨y₀, rfl⟩ := Dynamics.surjective_euclideanTorusMk (dims j) y
  rw [potLift_fderiv_snd_periodic]
  have hφ : ContDiff ℝ 2 (potLift I i j) := I.contDiff_pot i j hij
  have hg : HasFDerivAt (fun u ↦ (u, y₀)) (ContinuousLinearMap.inl ℝ _ _) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y₀ x)
  exact ((hφ.differentiable (by norm_num) (x, y₀)).hasFDerivAt.comp x hg).fderiv

private lemma continuous_potLift_fderiv_left (I : PairwiseInteraction K dims) {i j : Fin K}
    (hij : i ≠ j) :
    Continuous (fun q : EuclideanSpace ℝ (Fin (dims i)) × Dynamics.EuclideanTorus (dims j) ↦
      fderiv ℝ (fun u ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) u) q.2) q.1) := by
  refine continuous_prod_of_comp_isOpenQuotientMap IsOpenQuotientMap.id
    QuotientAddGroup.isOpenQuotientMap_mk ?_
  change Continuous fun p : EuclideanSpace ℝ (Fin (dims i)) × EuclideanSpace ℝ (Fin (dims j)) ↦
    fderiv ℝ (fun u ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) u)
      (Dynamics.euclideanTorusMk (dims j) p.2)) p.1
  rw [show (fun p : EuclideanSpace ℝ (Fin (dims i)) × EuclideanSpace ℝ (Fin (dims j)) ↦
      fderiv ℝ (fun u ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) u)
        (Dynamics.euclideanTorusMk (dims j) p.2)) p.1) =
      fun p ↦ (fderiv ℝ (potLift I i j) p).comp (ContinuousLinearMap.inl ℝ _ _) from
    funext fun p ↦ by rw [potLift_fderiv_left I hij p.1 _, potLift_fderiv_snd_periodic]]
  exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (dims i))) _ ℝ).flip
    (ContinuousLinearMap.inl ℝ _ _)).continuous.comp
    ((I.contDiff_pot i j hij).continuous_fderiv (by norm_num))

private lemma continuous_potLift_fderiv2_left (I : PairwiseInteraction K dims) {i j : Fin K}
    (hij : i ≠ j) :
    Continuous (fun q : EuclideanSpace ℝ (Fin (dims i)) × Dynamics.EuclideanTorus (dims j) ↦
      fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ I.pot i j
        (Dynamics.euclideanTorusMk (dims i) w) q.2) u) q.1) := by
  refine continuous_prod_of_comp_isOpenQuotientMap IsOpenQuotientMap.id
    QuotientAddGroup.isOpenQuotientMap_mk ?_
  change Continuous fun p : EuclideanSpace ℝ (Fin (dims i)) × EuclideanSpace ℝ (Fin (dims j)) ↦
    fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) w)
      (Dynamics.euclideanTorusMk (dims j) p.2)) u) p.1
  let E₁ := EuclideanSpace ℝ (Fin (dims i))
  let E₂ := EuclideanSpace ℝ (Fin (dims j))
  let T : (E₁ × E₂ →L[ℝ] ℝ) →L[ℝ] (E₁ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip (ContinuousLinearMap.inl ℝ E₁ E₂)
  let S : (E₁ × E₂ →L[ℝ] (E₁ × E₂ →L[ℝ] ℝ)) →L[ℝ] (E₁ →L[ℝ] (E₁ →L[ℝ] ℝ)) :=
    { toFun := fun A ↦ T.comp (A.comp (ContinuousLinearMap.inl ℝ E₁ E₂))
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      cont := ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂ →L[ℝ] ℝ) (E₁ →L[ℝ] ℝ) T).comp
        ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) (E₁ × E₂ →L[ℝ] ℝ)).flip
          (ContinuousLinearMap.inl ℝ E₁ E₂))).continuous }
  have heq : (fun p : E₁ × E₂ ↦ fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ I.pot i j
      (Dynamics.euclideanTorusMk (dims i) w) (Dynamics.euclideanTorusMk (dims j) p.2)) u) p.1) =
      fun p ↦ S (fderiv ℝ (fderiv ℝ (potLift I i j)) p) := by
    ext p v w
    have hfd1 : (fun u ↦ fderiv ℝ (fun z ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) z)
        (Dynamics.euclideanTorusMk (dims j) p.2)) u) =
        fun u ↦ T (fderiv ℝ (potLift I i j) (u, p.2)) := by
      ext u z; rw [potLift_fderiv_left I hij u _, potLift_fderiv_snd_periodic]; rfl
    have hφ : ContDiff ℝ 2 (potLift I i j) := I.contDiff_pot i j hij
    have hg : HasFDerivAt (fun u ↦ (u, p.2)) (ContinuousLinearMap.inl ℝ E₁ E₂) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hd2 := ((hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
      (p.1, p.2)).hasFDerivAt.comp p.1 hg
    have hdT : HasFDerivAt (fun u ↦ T (fderiv ℝ (potLift I i j) (u, p.2)))
        (T.comp ((fderiv ℝ (fderiv ℝ (potLift I i j)) (p.1, p.2)).comp
          (ContinuousLinearMap.inl ℝ E₁ E₂))) p.1 := T.hasFDerivAt.comp p.1 hd2
    rw [hfd1, hdT.fderiv]; rfl
  rw [heq]
  exact S.continuous.comp
    (((I.contDiff_pot i j hij).fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)

private lemma hasFDerivAt_interactionStar_lift (I : PairwiseInteraction K dims) {i j : Fin K}
    (hij : i ≠ j) (μ : Measure (Dynamics.EuclideanTorus (dims j))) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin (dims i))) :
    HasFDerivAt (fun u ↦ ∫ y, I.pot i j (Dynamics.euclideanTorusMk (dims i) u) y ∂μ)
      (∫ y, fderiv ℝ (fun w ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) w) y) x ∂μ) x :=
  hasFDerivAt_integral_of_continuous_fderiv
    (F := fun u y ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) u) y)
    (F' := fun u y ↦ fderiv ℝ (fun w ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) w) y) u)
    ((continuous_pot I hij).comp
      (((Dynamics.continuous_euclideanTorusMk _).comp continuous_fst).prodMk continuous_snd))
    (continuous_potLift_fderiv_left I hij)
    (fun u y ↦ ((isTorusContDiff_pot_left I hij y).differentiable (by norm_num) u).hasFDerivAt) x

/-- For `i ≠ j` and a finite measure `μ` on `𝕋^{d_j}`, `interactionStar (I.pot i j) μ` is
$C^2$ (`IsTorusContDiff 2`). -/
theorem isTorusContDiff_interactionStar (I : PairwiseInteraction K dims) {i j : Fin K}
    (hij : i ≠ j) (μ : Measure (Dynamics.EuclideanTorus (dims j))) [IsFiniteMeasure μ] :
    IsTorusContDiff 2 (interactionStar (I.pot i j) μ) := by
  rw [isTorusContDiff_iff]
  let F' : EuclideanSpace ℝ (Fin (dims i)) → Dynamics.EuclideanTorus (dims j) →
      EuclideanSpace ℝ (Fin (dims i)) →L[ℝ] ℝ :=
    fun x y ↦ fderiv ℝ (fun u ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) u) y) x
  let F'' : EuclideanSpace ℝ (Fin (dims i)) → Dynamics.EuclideanTorus (dims j) →
      EuclideanSpace ℝ (Fin (dims i)) →L[ℝ] EuclideanSpace ℝ (Fin (dims i)) →L[ℝ] ℝ :=
    fun x y ↦ fderiv ℝ (fun u ↦ F' u y) x
  have hd1 := hasFDerivAt_interactionStar_lift I hij μ
  have hd2 : ∀ x, HasFDerivAt (fun u ↦ ∫ y, F' u y ∂μ) (∫ y, F'' x y ∂μ) x := fun x ↦
    hasFDerivAt_integral_of_continuous_fderiv (continuous_potLift_fderiv_left I hij)
      (continuous_potLift_fderiv2_left I hij) (fun u y ↦
        (((isTorusContDiff_pot_left I hij y).fderiv_right (m := 1) le_rfl).differentiable
          one_ne_zero u).hasFDerivAt) x
  rw [show (interactionStar (I.pot i j) μ ∘ Dynamics.euclideanTorusMk (dims i)) =
    fun u ↦ ∫ y, I.pot i j (Dynamics.euclideanTorusMk (dims i) u) y ∂μ from rfl,
    show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (hd1 x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [show fderiv ℝ (fun u ↦ ∫ y, I.pot i j (Dynamics.euclideanTorusMk (dims i) u) y ∂μ) =
      fun x ↦ ∫ y, F' x y ∂μ from funext fun x ↦ (hd1 x).fderiv,
    contDiff_one_iff_fderiv,
    show fderiv ℝ (fun u ↦ ∫ y, F' u y ∂μ) = fun x ↦ ∫ y, F'' x y ∂μ from
      funext fun x ↦ (hd2 x).fderiv]
  exact ⟨fun x ↦ (hd2 x).differentiableAt,
    continuous_integral_of_continuous (continuous_potLift_fderiv2_left I hij)⟩

/-- Differentiation under the integral for `torusGrad (interactionStar (I.pot i j) μ)`. -/
theorem torusGrad_interactionStar (I : PairwiseInteraction K dims) {i j : Fin K} (hij : i ≠ j)
    (μ : Measure (Dynamics.EuclideanTorus (dims j))) [IsFiniteMeasure μ]
    (x : Dynamics.EuclideanTorus (dims i)) :
    torusGrad (interactionStar (I.pot i j) μ) x =
      ∫ y, torusGrad (fun w ↦ I.pot i j w y) x ∂μ := by
  obtain ⟨x₀, rfl⟩ := Dynamics.surjective_euclideanTorusMk (dims i) x
  rw [torusGrad_mk]
  have hF'_int : Integrable
      (fun y ↦ fderiv ℝ (fun w ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) w) y) x₀) μ :=
    ((continuous_potLift_fderiv_left I hij).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin (dims i))) →L[ℝ]
      EuclideanSpace ℝ (Fin (dims i)) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin (dims i)))).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change L (fderiv ℝ (fun u ↦ ∫ y, I.pot i j (Dynamics.euclideanTorusMk (dims i) u) y ∂μ) x₀) = _
  rw [(hasFDerivAt_interactionStar_lift I hij μ x₀).fderiv, ← L.integral_comp_comm hF'_int]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  change (toDual ℝ _).symm
    (fderiv ℝ (fun w ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) w) y) x₀) = _
  rw [torusGrad_mk]; rfl

/-- Joint continuity of `(x, y) ↦ torusGrad (fun w ↦ I.pot i j w y) x` for `i ≠ j`. -/
theorem continuous_torusGrad_pot (I : PairwiseInteraction K dims) {i j : Fin K} (hij : i ≠ j) :
    Continuous (fun p : Dynamics.EuclideanTorus (dims i) × Dynamics.EuclideanTorus (dims j) ↦
      torusGrad (fun w ↦ I.pot i j w p.2) p.1) := by
  refine continuous_prod_of_comp_isOpenQuotientMap QuotientAddGroup.isOpenQuotientMap_mk
    QuotientAddGroup.isOpenQuotientMap_mk ?_
  change Continuous fun p : EuclideanSpace ℝ (Fin (dims i)) × EuclideanSpace ℝ (Fin (dims j)) ↦
    torusGrad (fun w ↦ I.pot i j w (Dynamics.euclideanTorusMk (dims j) p.2))
      (Dynamics.euclideanTorusMk (dims i) p.1)
  rw [show (fun p : EuclideanSpace ℝ (Fin (dims i)) × EuclideanSpace ℝ (Fin (dims j)) ↦
      torusGrad (fun w ↦ I.pot i j w (Dynamics.euclideanTorusMk (dims j) p.2))
        (Dynamics.euclideanTorusMk (dims i) p.1)) =
      fun p ↦ (toDual ℝ (EuclideanSpace ℝ (Fin (dims i)))).symm
        (fderiv ℝ (fun u ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) u)
          (Dynamics.euclideanTorusMk (dims j) p.2)) p.1) from
    funext fun p ↦ by rw [torusGrad_mk]; rfl]
  exact (toDual ℝ _).symm.continuous.comp ((continuous_potLift_fderiv_left I hij).comp
    (continuous_fst.prodMk ((Dynamics.continuous_euclideanTorusMk _).comp continuous_snd)))

/-- For finite measures `ν j`, `multiInteraction I ν i` is $C^2$ (`IsTorusContDiff 2`). -/
theorem isTorusContDiff_multiInteraction (I : PairwiseInteraction K dims)
    {ν : ∀ j : Fin K, Measure (Dynamics.EuclideanTorus (dims j))}
    (hν : ∀ j, IsFiniteMeasure (ν j)) (i : Fin K) :
    IsTorusContDiff 2 (multiInteraction I ν i) := by
  rw [isTorusContDiff_iff,
    show (multiInteraction I ν i ∘ Dynamics.euclideanTorusMk (dims i)) = fun x ↦
      ∑ j ∈ Finset.univ.erase i, (interactionStar (I.pot i j) (ν j) ∘
        Dynamics.euclideanTorusMk (dims i)) x from funext fun x ↦ by simp [multiInteraction_apply]]
  refine ContDiff.sum fun j hj ↦ ?_
  have hμ : IsFiniteMeasure (ν j) := hν j
  exact isTorusContDiff_interactionStar I (Finset.ne_of_mem_erase hj).symm (ν j)

/-- Exact gradient formula for `multiInteraction I ν i`. -/
theorem torusGrad_multiInteraction (I : PairwiseInteraction K dims)
    {ν : ∀ j : Fin K, Measure (Dynamics.EuclideanTorus (dims j))}
    (hν : ∀ j, IsFiniteMeasure (ν j)) (i : Fin K) (x : Dynamics.EuclideanTorus (dims i)) :
    torusGrad (multiInteraction I ν i) x =
      ∑ j ∈ Finset.univ.erase i, ∫ y, torusGrad (fun w ↦ I.pot i j w y) x ∂ν j := by
  obtain ⟨x₀, rfl⟩ := Dynamics.surjective_euclideanTorusMk (dims i) x
  rw [torusGrad_mk]
  have heq : (multiInteraction I ν i ∘ Dynamics.euclideanTorusMk (dims i)) =
      ∑ j ∈ Finset.univ.erase i,
        (interactionStar (I.pot i j) (ν j) ∘ Dynamics.euclideanTorusMk (dims i)) := by
    ext u; simp [multiInteraction_apply]
  have hdiff : ∀ j ∈ Finset.univ.erase i, DifferentiableAt ℝ
      (interactionStar (I.pot i j) (ν j) ∘ Dynamics.euclideanTorusMk (dims i)) x₀ := by
    intro j hj; have hμ : IsFiniteMeasure (ν j) := hν j
    exact (isTorusContDiff_interactionStar I (Finset.ne_of_mem_erase hj).symm
      (ν j)).differentiable (by norm_num) x₀
  rw [heq, gradient, fderiv_sum hdiff, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hμ : IsFiniteMeasure (ν j) := hν j
  have h_eq : (toDual ℝ (EuclideanSpace ℝ (Fin (dims i)))).symm
      (fderiv ℝ (interactionStar (I.pot i j) (ν j) ∘ Dynamics.euclideanTorusMk (dims i)) x₀) =
      torusGrad (interactionStar (I.pot i j) (ν j)) (Dynamics.euclideanTorusMk (dims i) x₀) := by
    rw [torusGrad_mk]; rfl
  rw [h_eq, torusGrad_interactionStar I (Finset.ne_of_mem_erase hj).symm (ν j)]

end PairwiseInteractionDefs

section CrossHessian

variable {K : ℕ} {dims : Fin K → ℕ}

/-- Coordinate-free cross-Hessian operator $\nabla_{x_i x_j}^2 W_{ij}(z_i, z_j) :
E_{d_j} \to_L E_{d_i}$. -/
@[expose] def crossHessian (I : PairwiseInteraction K dims) (i j : Fin K)
    (zᵢ : Dynamics.EuclideanTorus (dims i)) (zⱼ : Dynamics.EuclideanTorus (dims j)) :
    EuclideanSpace ℝ (Fin (dims j)) →L[ℝ] EuclideanSpace ℝ (Fin (dims i)) :=
  fderiv ℝ (fun yⱼ ↦
    torusGrad (fun wᵢ ↦ I.pot i j wᵢ (Dynamics.euclideanTorusMk (dims j) yⱼ)) zᵢ)
    (Quotient.out zⱼ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.crossHessian`. -/
lemma crossHessian_def (I : PairwiseInteraction K dims) (i j : Fin K)
    (zᵢ : Dynamics.EuclideanTorus (dims i)) (zⱼ : Dynamics.EuclideanTorus (dims j)) :
    crossHessian I i j zᵢ zⱼ = fderiv ℝ (fun yⱼ ↦ torusGrad
      (fun wᵢ ↦ I.pot i j wᵢ (Dynamics.euclideanTorusMk (dims j) yⱼ)) zᵢ) (Quotient.out zⱼ) := rfl

/-- Unconditional lift evaluation for the second argument of
`PaperLib.ProbabilityTheory.crossHessian`. -/
@[simp, grind =]
theorem crossHessian_mk (I : PairwiseInteraction K dims) (i j : Fin K)
    (zᵢ : Dynamics.EuclideanTorus (dims i)) (yⱼ : EuclideanSpace ℝ (Fin (dims j))) :
    crossHessian I i j zᵢ (Dynamics.euclideanTorusMk (dims j) yⱼ) =
      fderiv ℝ (fun uⱼ ↦
        torusGrad (fun wᵢ ↦ I.pot i j wᵢ (Dynamics.euclideanTorusMk (dims j) uⱼ)) zᵢ) yⱼ := by
  let c := Quotient.out (Dynamics.euclideanTorusMk (dims j) yⱼ) - yⱼ
  have hc : c ∈ Dynamics.euclideanIntLattice (dims j) :=
    Dynamics.euclideanTorusMk_eq_iff.mp (Quotient.out_eq (Dynamics.euclideanTorusMk (dims j) yⱼ))
  have hper : Function.Periodic (fun uⱼ ↦ torusGrad
      (fun wᵢ ↦ I.pot i j wᵢ (Dynamics.euclideanTorusMk (dims j) uⱼ)) zᵢ) c := fun u ↦ by
    have hc0 : Dynamics.euclideanTorusMk (dims j) c = 0 :=
      Dynamics.euclideanTorusMk_eq_iff.mpr (by simpa using hc)
    simp [map_add, hc0]
  rw [crossHessian_def, show Quotient.out (Dynamics.euclideanTorusMk (dims j) yⱼ) = yⱼ + c by
    dsimp [c]; abel]
  exact hper.fderiv (𝕜 := ℝ) yⱼ

/-- Lift evaluation for both arguments of `PaperLib.ProbabilityTheory.crossHessian`. -/
theorem crossHessian_mk_mk (I : PairwiseInteraction K dims) (i j : Fin K)
    (xᵢ : EuclideanSpace ℝ (Fin (dims i))) (yⱼ : EuclideanSpace ℝ (Fin (dims j))) :
    crossHessian I i j (Dynamics.euclideanTorusMk (dims i) xᵢ)
        (Dynamics.euclideanTorusMk (dims j) yⱼ) =
      fderiv ℝ (fun uⱼ ↦ ∇ (fun uᵢ ↦ I.pot i j (Dynamics.euclideanTorusMk (dims i) uᵢ)
        (Dynamics.euclideanTorusMk (dims j) uⱼ)) xᵢ) yⱼ := by
  rw [crossHessian_mk]; congr 1 with uⱼ; rw [torusGrad_mk]; rfl

private def leftDualProj (d₁ d₂ : ℕ) :
    (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin d₁) :=
  let E₁ := EuclideanSpace ℝ (Fin d₁)
  let E₂ := EuclideanSpace ℝ (Fin d₂)
  { toFun := fun L ↦ (toDual ℝ E₁).symm (L.comp (ContinuousLinearMap.inl ℝ E₁ E₂))
    map_add' := fun _ _ ↦ by simp
    map_smul' := fun _ _ ↦ by simp
    cont := (toDual ℝ E₁).symm.continuous.comp ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip
      (ContinuousLinearMap.inl ℝ E₁ E₂)).continuous }

private def crossHessianMap (d₁ d₂ : ℕ) :
    (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) →L[ℝ]
      (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) →L[ℝ] ℝ)) →L[ℝ]
      (EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₁)) :=
  let E₁ := EuclideanSpace ℝ (Fin d₁)
  let E₂ := EuclideanSpace ℝ (Fin d₂)
  { toFun := fun A ↦ (leftDualProj d₁ d₂).comp (A.comp (ContinuousLinearMap.inr ℝ E₁ E₂))
    map_add' := fun _ _ ↦ by ext; simp
    map_smul' := fun _ _ ↦ by ext; simp
    cont := ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂ →L[ℝ] ℝ) E₁ (leftDualProj d₁ d₂)).comp
      ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) (E₁ × E₂ →L[ℝ] ℝ)).flip
        (ContinuousLinearMap.inr ℝ E₁ E₂))).continuous }

private lemma crossHessian_mk_mk_eq_fderiv2 (I : PairwiseInteraction K dims) {i j : Fin K}
    (hij : i ≠ j) (xᵢ : EuclideanSpace ℝ (Fin (dims i)))
    (yⱼ : EuclideanSpace ℝ (Fin (dims j))) :
    crossHessian I i j (Dynamics.euclideanTorusMk (dims i) xᵢ)
        (Dynamics.euclideanTorusMk (dims j) yⱼ) =
      crossHessianMap (dims i) (dims j) (fderiv ℝ (fderiv ℝ (potLift I i j)) (xᵢ, yⱼ)) := by
  have hφ : ContDiff ℝ 2 (potLift I i j) := I.contDiff_pot i j hij
  have hgrad_eq : (fun uⱼ ↦ ∇ (fun uᵢ ↦ potLift I i j (uᵢ, uⱼ)) xᵢ) =
      fun uⱼ ↦ leftDualProj (dims i) (dims j) (fderiv ℝ (potLift I i j) (xᵢ, uⱼ)) := by
    ext1 uⱼ
    apply (toDual ℝ (EuclideanSpace ℝ (Fin (dims i)))).injective
    rw [toDual_gradient]
    ext vᵢ
    let g : EuclideanSpace ℝ (Fin (dims i)) →
        EuclideanSpace ℝ (Fin (dims i)) × EuclideanSpace ℝ (Fin (dims j)) := fun uᵢ ↦ (uᵢ, uⱼ)
    have hg : HasFDerivAt g (ContinuousLinearMap.inl ℝ _ _) xᵢ :=
      (hasFDerivAt_id xᵢ).prodMk (hasFDerivAt_const uⱼ xᵢ)
    have hcomp := (hφ.differentiable (by norm_num) (xᵢ, uⱼ)).hasFDerivAt.comp xᵢ hg
    change fderiv ℝ (fun uᵢ ↦ potLift I i j (uᵢ, uⱼ)) xᵢ vᵢ =
      (toDual ℝ _ (leftDualProj (dims i) (dims j) (fderiv ℝ (potLift I i j) (xᵢ, uⱼ)))) vᵢ
    rw [show (fun uᵢ ↦ potLift I i j (uᵢ, uⱼ)) = potLift I i j ∘ g from rfl, hcomp.fderiv]
    simp [leftDualProj]
  have hg₂ : HasFDerivAt (fun uⱼ ↦ (xᵢ, uⱼ)) (ContinuousLinearMap.inr ℝ _ _) yⱼ :=
    (hasFDerivAt_const xᵢ yⱼ).prodMk (hasFDerivAt_id yⱼ)
  have hd_fderiv := ((hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    (xᵢ, yⱼ)).hasFDerivAt.comp yⱼ hg₂
  have hd_comp : HasFDerivAt (fun uⱼ ↦ leftDualProj (dims i) (dims j)
      (fderiv ℝ (potLift I i j) (xᵢ, uⱼ)))
      ((leftDualProj (dims i) (dims j)).comp
        ((fderiv ℝ (fderiv ℝ (potLift I i j)) (xᵢ, yⱼ)).comp
          (ContinuousLinearMap.inr ℝ _ _))) yⱼ :=
    (leftDualProj (dims i) (dims j)).hasFDerivAt.comp yⱼ hd_fderiv
  rw [crossHessian_mk_mk, show (fun uⱼ ↦ ∇ (fun uᵢ ↦ I.pot i j
    (Dynamics.euclideanTorusMk (dims i) uᵢ) (Dynamics.euclideanTorusMk (dims j) uⱼ)) xᵢ) =
    fun uⱼ ↦ leftDualProj (dims i) (dims j) (fderiv ℝ (potLift I i j) (xᵢ, uⱼ)) from hgrad_eq,
    hd_comp.fderiv]
  rfl

/-- Continuity of `(zᵢ, zⱼ) ↦ crossHessian I i j zᵢ zⱼ` for `i ≠ j`. -/
theorem continuous_crossHessian (I : PairwiseInteraction K dims) {i j : Fin K} (hij : i ≠ j) :
    Continuous (fun p : Dynamics.EuclideanTorus (dims i) × Dynamics.EuclideanTorus (dims j) ↦
      crossHessian I i j p.1 p.2) := by
  refine continuous_prod_of_comp_isOpenQuotientMap QuotientAddGroup.isOpenQuotientMap_mk
    QuotientAddGroup.isOpenQuotientMap_mk ?_
  change Continuous fun p : EuclideanSpace ℝ (Fin (dims i)) × EuclideanSpace ℝ (Fin (dims j)) ↦
    crossHessian I i j (Dynamics.euclideanTorusMk (dims i) p.1)
      (Dynamics.euclideanTorusMk (dims j) p.2)
  rw [show (fun p : EuclideanSpace ℝ (Fin (dims i)) × EuclideanSpace ℝ (Fin (dims j)) ↦
      crossHessian I i j (Dynamics.euclideanTorusMk (dims i) p.1)
        (Dynamics.euclideanTorusMk (dims j) p.2)) =
      fun p ↦ crossHessianMap (dims i) (dims j) (fderiv ℝ (fderiv ℝ (potLift I i j)) p) from
    funext fun p ↦ crossHessian_mk_mk_eq_fderiv2 I hij p.1 p.2]
  exact (crossHessianMap (dims i) (dims j)).continuous.comp
    (((I.contDiff_pot i j hij).fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)

/-- Exact skew-adjointness of `crossHessian` under `IsPairwiseZeroSum`:
$\nabla_{x_j x_i}^2 W_{ji}(z_j, z_i) = -(\nabla_{x_i x_j}^2 W_{ij}(z_i, z_j))^*$. -/
theorem IsPairwiseZeroSum.crossHessian_eq_neg_adjoint {I : PairwiseInteraction K dims}
    (hI : IsPairwiseZeroSum I) {i j : Fin K} (hij : i ≠ j)
    (zᵢ : Dynamics.EuclideanTorus (dims i)) (zⱼ : Dynamics.EuclideanTorus (dims j)) :
    crossHessian I j i zⱼ zᵢ = -(crossHessian I i j zᵢ zⱼ).adjoint := by
  obtain ⟨xᵢ, rfl⟩ := Dynamics.surjective_euclideanTorusMk (dims i) zᵢ
  obtain ⟨yⱼ, rfl⟩ := Dynamics.surjective_euclideanTorusMk (dims j) zⱼ
  have hφ : ContDiff ℝ 2 (potLift I i j) := I.contDiff_pot i j hij
  have hsymm := (hφ.contDiffAt (x := (xᵢ, yⱼ))).isSymmSndFDerivAt (by simp)
  let S : EuclideanSpace ℝ (Fin (dims j)) × EuclideanSpace ℝ (Fin (dims i)) →L[ℝ]
      EuclideanSpace ℝ (Fin (dims i)) × EuclideanSpace ℝ (Fin (dims j)) :=
    (ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)
  have h_ij : ∀ vⱼ vᵢ, ⟪crossHessian I i j (Dynamics.euclideanTorusMk (dims i) xᵢ)
      (Dynamics.euclideanTorusMk (dims j) yⱼ) vⱼ, vᵢ⟫_ℝ =
      fderiv ℝ (fderiv ℝ (potLift I i j)) (xᵢ, yⱼ) (0, vⱼ) (vᵢ, 0) := fun vⱼ vᵢ ↦ by
    rw [crossHessian_mk_mk_eq_fderiv2 I hij xᵢ yⱼ]; simp [crossHessianMap, leftDualProj]
  have hψ_eq : potLift I j i = fun q ↦ -(potLift I i j (S q)) := by
    ext q; exact hI j i hij.symm _ _
  have h_ji : ∀ vᵢ vⱼ, ⟪crossHessian I j i (Dynamics.euclideanTorusMk (dims j) yⱼ)
      (Dynamics.euclideanTorusMk (dims i) xᵢ) vᵢ, vⱼ⟫_ℝ =
      -(fderiv ℝ (fderiv ℝ (potLift I i j)) (xᵢ, yⱼ) (vᵢ, 0) (0, vⱼ)) := fun vᵢ vⱼ ↦ by
    rw [crossHessian_mk_mk_eq_fderiv2 I hij.symm yⱼ xᵢ]
    have hfd1 : fderiv ℝ (fun q ↦ -(potLift I i j (S q))) =
        fun q ↦ -(fderiv ℝ (potLift I i j) (S q) ∘L S) := funext fun q ↦ by
      have hc : HasFDerivAt (fun q ↦ -(potLift I i j (S q)))
          (-(fderiv ℝ (potLift I i j) (S q) ∘L S)) q :=
        ((hφ.differentiable (by norm_num) (S q)).hasFDerivAt.comp q S.hasFDerivAt).neg
      exact hc.fderiv
    have hfd2 : HasFDerivAt (fun q ↦ -(fderiv ℝ (potLift I i j) (S q) ∘L S))
        (-((((ContinuousLinearMap.compL ℝ _ _ ℝ).flip S).comp
          (fderiv ℝ (fderiv ℝ (potLift I i j)) (S (yⱼ, xᵢ)))).comp S)) (yⱼ, xᵢ) := by
      have hd_inner := ((hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
        (S (yⱼ, xᵢ))).hasFDerivAt.comp (yⱼ, xᵢ) S.hasFDerivAt
      exact (((ContinuousLinearMap.compL ℝ _ _ ℝ).flip S).hasFDerivAt.comp
        (yⱼ, xᵢ) hd_inner).neg
    rw [hψ_eq, hfd1, hfd2.fderiv]
    simp [crossHessianMap, leftDualProj, S]
  ext1 vᵢ
  refine ext_inner_right ℝ fun vⱼ ↦ ?_
  rw [neg_apply, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
    h_ji vᵢ vⱼ, real_inner_comm, h_ij vⱼ vᵢ, hsymm.eq (0, vⱼ) (vᵢ, 0)]

/-- Symmetry of the cross-Hessian operator norm under `IsPairwiseZeroSum`. -/
theorem IsPairwiseZeroSum.norm_crossHessian_symm {I : PairwiseInteraction K dims}
    (hI : IsPairwiseZeroSum I) {i j : Fin K} (hij : i ≠ j)
    (zᵢ : Dynamics.EuclideanTorus (dims i)) (zⱼ : Dynamics.EuclideanTorus (dims j)) :
    ‖crossHessian I j i zⱼ zᵢ‖ = ‖crossHessian I i j zᵢ zⱼ‖ := by
  rw [hI.crossHessian_eq_neg_adjoint hij zᵢ zⱼ, norm_neg,
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]

end CrossHessian

section UniformBounds

variable {K : ℕ} {dims : Fin K → ℕ}

/-- Uniform supremum norm $\Vert U_i \Vert_\infty$ of player `i`'s full loss. -/
@[expose] def interactionSupNorm (I : PairwiseInteraction K dims) (i : Fin K) : ℝ :=
  sSup (Set.range fun x : (∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) ↦ |playerLoss I i x|)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.interactionSupNorm`. -/
lemma interactionSupNorm_def (I : PairwiseInteraction K dims) (i : Fin K) :
    interactionSupNorm I i = sSup (Set.range fun x :
      (∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) ↦ |playerLoss I i x|) := rfl

/-- Cross-Hessian Lipschitz constant $c_{ij} = \sup_{\mathcal{X}_i \times \mathcal{X}_j}
\Vert \nabla_{x_i x_j}^2 W_{ij} \Vert_{\mathrm{op}}$ (with $c_{ii} = 0$). -/
@[expose] def interactionCrossLipConst (I : PairwiseInteraction K dims) (i j : Fin K) : ℝ :=
  if i = j then 0 else sSup (Set.range fun p :
    Dynamics.EuclideanTorus (dims i) × Dynamics.EuclideanTorus (dims j) ↦
      ‖crossHessian I i j p.1 p.2‖)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.interactionCrossLipConst`. -/
lemma interactionCrossLipConst_def (I : PairwiseInteraction K dims) (i j : Fin K) :
    interactionCrossLipConst I i j = if i = j then 0 else sSup (Set.range fun p :
      Dynamics.EuclideanTorus (dims i) × Dynamics.EuclideanTorus (dims j) ↦
        ‖crossHessian I i j p.1 p.2‖) := rfl

/-- Diagonal cross-Hessian Lipschitz constants vanish (`c_{ii} = 0`). -/
@[simp]
lemma interactionCrossLipConst_self (I : PairwiseInteraction K dims) (i : Fin K) :
    interactionCrossLipConst I i i = 0 := ite_eq_left rfl

/-- Uniform potential supremum constant $M_0 = \max_i \Vert U_i \Vert_\infty$. -/
@[expose] def interactionM0 (I : PairwiseInteraction K dims) : ℝ :=
  ((Finset.univ.sup fun i : Fin K ↦ (interactionSupNorm I i).toNNReal : ℝ≥0) : ℝ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.interactionM0`. -/
lemma interactionM0_def (I : PairwiseInteraction K dims) : interactionM0 I =
    ((Finset.univ.sup fun i : Fin K ↦ (interactionSupNorm I i).toNNReal : ℝ≥0) : ℝ) := rfl

/-- Uniform oscillation constant $\mathrm{osc}(U) = \max_i (\sup U_i - \inf U_i)$. -/
@[expose] def interactionOsc (I : PairwiseInteraction K dims) : ℝ :=
  ((Finset.univ.sup fun i : Fin K ↦ (sSup (Set.range (playerLoss I i)) -
    sInf (Set.range (playerLoss I i))).toNNReal : ℝ≥0) : ℝ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.interactionOsc`. -/
lemma interactionOsc_def (I : PairwiseInteraction K dims) : interactionOsc I =
    ((Finset.univ.sup fun i : Fin K ↦ (sSup (Set.range (playerLoss I i)) -
      sInf (Set.range (playerLoss I i))).toNNReal : ℝ≥0) : ℝ) := rfl

/-- Sum of uniform loss norms $M_1 = \sum_{i=1}^K \Vert U_i \Vert_\infty$. -/
@[expose] def interactionM1 (I : PairwiseInteraction K dims) : ℝ :=
  ∑ i : Fin K, interactionSupNorm I i

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.interactionM1`. -/
lemma interactionM1_def (I : PairwiseInteraction K dims) :
    interactionM1 I = ∑ i : Fin K, interactionSupNorm I i := rfl

/-- Maximum row-sum of cross-Hessian Lipschitz constants $M_2 = \max_i \sum_{j \ne i} c_{ij}$. -/
@[expose] def interactionM2 (I : PairwiseInteraction K dims) : ℝ :=
  ((Finset.univ.sup fun i : Fin K ↦
    (∑ j ∈ Finset.univ.erase i, interactionCrossLipConst I i j).toNNReal : ℝ≥0) : ℝ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.interactionM2`. -/
lemma interactionM2_def (I : PairwiseInteraction K dims) : interactionM2 I =
    ((Finset.univ.sup fun i : Fin K ↦ (∑ j ∈ Finset.univ.erase i,
      interactionCrossLipConst I i j).toNNReal : ℝ≥0) : ℝ) := rfl

/-- Uniform spatial-gradient Lipschitz constant $L = \max_i \Vert \nabla_{x_i} U_i \Vert_\infty$. -/
@[expose] def interactionGradLip (I : PairwiseInteraction K dims) : ℝ :=
  ((Finset.univ.sup fun i : Fin K ↦
    (sSup (Set.range fun x : (∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) ↦
      ‖torusGrad (fun w ↦ playerLoss I i (Function.update x i w)) (x i)‖)).toNNReal : ℝ≥0) : ℝ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.interactionGradLip`. -/
lemma interactionGradLip_def (I : PairwiseInteraction K dims) : interactionGradLip I =
    ((Finset.univ.sup fun i : Fin K ↦ (sSup (Set.range fun x :
      (∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) ↦ ‖torusGrad
        (fun w ↦ playerLoss I i (Function.update x i w)) (x i)‖)).toNNReal : ℝ≥0) : ℝ) := rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.interactionSupNorm`. -/
lemma interactionSupNorm_nonneg (I : PairwiseInteraction K dims) (i : Fin K) :
    0 ≤ interactionSupNorm I i := Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _

/-- Nonnegativity of `PaperLib.ProbabilityTheory.interactionCrossLipConst`. -/
lemma interactionCrossLipConst_nonneg (I : PairwiseInteraction K dims) (i j : Fin K) :
    0 ≤ interactionCrossLipConst I i j := by
  rw [interactionCrossLipConst_def]; split_ifs
  · exact le_rfl
  · exact Real.sSup_nonneg fun _ ⟨_, hp⟩ ↦ hp ▸ norm_nonneg _

/-- Nonnegativity of `PaperLib.ProbabilityTheory.interactionM0`. -/
lemma interactionM0_nonneg (I : PairwiseInteraction K dims) : 0 ≤ interactionM0 I :=
  NNReal.coe_nonneg _

/-- Nonnegativity of `PaperLib.ProbabilityTheory.interactionOsc`. -/
lemma interactionOsc_nonneg (I : PairwiseInteraction K dims) : 0 ≤ interactionOsc I :=
  NNReal.coe_nonneg _

/-- Nonnegativity of `PaperLib.ProbabilityTheory.interactionM1`. -/
lemma interactionM1_nonneg (I : PairwiseInteraction K dims) : 0 ≤ interactionM1 I :=
  Finset.sum_nonneg fun i _ ↦ interactionSupNorm_nonneg I i

/-- Nonnegativity of `PaperLib.ProbabilityTheory.interactionM2`. -/
lemma interactionM2_nonneg (I : PairwiseInteraction K dims) : 0 ≤ interactionM2 I :=
  NNReal.coe_nonneg _

/-- Nonnegativity of `PaperLib.ProbabilityTheory.interactionGradLip`. -/
lemma interactionGradLip_nonneg (I : PairwiseInteraction K dims) : 0 ≤ interactionGradLip I :=
  NNReal.coe_nonneg _

/-- Operator norm bound for `crossHessian` by `interactionCrossLipConst`. -/
theorem norm_crossHessian_le_interactionCrossLipConst (I : PairwiseInteraction K dims)
    {i j : Fin K} (hij : i ≠ j)
    (x : Dynamics.EuclideanTorus (dims i)) (y : Dynamics.EuclideanTorus (dims j)) :
    ‖crossHessian I i j x y‖ ≤ interactionCrossLipConst I i j := by
  rw [interactionCrossLipConst_def, ite_eq_right hij]
  exact le_csSup (isCompact_range (continuous_crossHessian I hij).norm).bddAbove ⟨(x, y), rfl⟩

/-- Under `IsPairwiseZeroSum`, the cross-Hessian Lipschitz matrix is symmetric: $c_{ij} = c_{ji}$.
-/
theorem IsPairwiseZeroSum.interactionCrossLipConst_symm {I : PairwiseInteraction K dims}
    (hI : IsPairwiseZeroSum I) (i j : Fin K) :
    interactionCrossLipConst I i j = interactionCrossLipConst I j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [interactionCrossLipConst_def, ite_eq_right hij, interactionCrossLipConst_def,
      ite_eq_right (Ne.symm hij)]
    congr 1; ext r
    refine ⟨fun ⟨p, hp⟩ ↦ ⟨(p.2, p.1), ?_⟩, fun ⟨p, hp⟩ ↦ ⟨(p.2, p.1), ?_⟩⟩ <;>
    · dsimp only at hp ⊢
      rw [← hp, hI.norm_crossHessian_symm]
      first | exact hij | exact Ne.symm hij

/-- Single-player sup norm bound $\Vert U_i \Vert_\infty \le M_0$. -/
theorem interactionSupNorm_le_interactionM0 (I : PairwiseInteraction K dims) (i : Fin K) :
    interactionSupNorm I i ≤ interactionM0 I :=
  le_finset_sup_toNNReal (interactionSupNorm_nonneg I) i

/-- Pointwise player-loss bound $\lvert U_i(x) \rvert \le \Vert U_i \Vert_\infty$. -/
theorem abs_playerLoss_le_interactionSupNorm (I : PairwiseInteraction K dims) (i : Fin K)
    (x : ∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) :
    |playerLoss I i x| ≤ interactionSupNorm I i :=
  le_csSup (isCompact_range (continuous_playerLoss I i).abs).bddAbove ⟨x, rfl⟩

/-- Pointwise player-loss bound $\lvert U_i(x) \rvert \le M_0$. -/
theorem abs_playerLoss_le_interactionM0 (I : PairwiseInteraction K dims) (i : Fin K)
    (x : ∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) :
    |playerLoss I i x| ≤ interactionM0 I :=
  (abs_playerLoss_le_interactionSupNorm I i x).trans (interactionSupNorm_le_interactionM0 I i)

/-- Oscillation bound $\mathrm{osc}(U) \le 2 M_0$. -/
theorem interactionOsc_le_two_mul_interactionM0 (I : PairwiseInteraction K dims) :
    interactionOsc I ≤ 2 * interactionM0 I := by
  rw [interactionOsc_def]
  have hsup : (Finset.univ.sup fun i : Fin K ↦
      (sSup (Set.range (playerLoss I i)) - sInf (Set.range (playerLoss I i))).toNNReal) ≤
      (2 * interactionM0 I).toNNReal := by
    refine Finset.sup_le fun i _ ↦ Real.toNNReal_le_toNNReal ?_
    have hne : (Set.range (playerLoss I i)).Nonempty := ⟨playerLoss I i (fun _ ↦ 0), ⟨_, rfl⟩⟩
    have h1 : sSup (Set.range (playerLoss I i)) ≤ interactionM0 I :=
      csSup_le hne fun _ ⟨x, hx⟩ ↦ hx ▸ (abs_le.mp (abs_playerLoss_le_interactionM0 I i x)).2
    have h2 : -interactionM0 I ≤ sInf (Set.range (playerLoss I i)) :=
      le_csInf hne fun _ ⟨x, hx⟩ ↦ hx ▸ (abs_le.mp (abs_playerLoss_le_interactionM0 I i x)).1
    linarith
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq
    (Real.coe_toNNReal _ (mul_nonneg zero_le_two (interactionM0_nonneg I)))

/-- Row-sum bound $\sum_{j \ne i} c_{ij} \le M_2$. -/
theorem sum_interactionCrossLipConst_erase_le_interactionM2 (I : PairwiseInteraction K dims)
    (i : Fin K) :
    ∑ j ∈ Finset.univ.erase i, interactionCrossLipConst I i j ≤ interactionM2 I :=
  le_finset_sup_toNNReal
    (fun k ↦ Finset.sum_nonneg fun j _ ↦ interactionCrossLipConst_nonneg I k j) i

/-- Under `IsPairwiseZeroSum`, column sums are bounded by $M_2$: $\sum_{i \ne j} c_{ij} \le M_2$.
-/
theorem IsPairwiseZeroSum.sum_interactionCrossLipConst_erase_left_le_interactionM2
    {I : PairwiseInteraction K dims} (hI : IsPairwiseZeroSum I) (j : Fin K) :
    ∑ i ∈ Finset.univ.erase j, interactionCrossLipConst I i j ≤ interactionM2 I :=
  (Finset.sum_congr rfl fun i _ ↦ hI.interactionCrossLipConst_symm i j).le.trans
    (sum_interactionCrossLipConst_erase_le_interactionM2 I j)

/-- Pairwise convolution bound against a probability measure `μ`. -/
theorem abs_interactionStar_pot_le (I : PairwiseInteraction K dims) {i j : Fin K} (hij : i ≠ j)
    (μ : Measure (Dynamics.EuclideanTorus (dims j))) [IsProbabilityMeasure μ]
    (x : Dynamics.EuclideanTorus (dims i)) :
    |interactionStar (I.pot i j) μ x| ≤
      sSup (Set.range fun p :
        Dynamics.EuclideanTorus (dims i) × Dynamics.EuclideanTorus (dims j) ↦
          |I.pot i j p.1 p.2|) := by
  have hbdd := (isCompact_range (continuous_pot I hij).abs).bddAbove
  set M := sSup (Set.range fun p :
    Dynamics.EuclideanTorus (dims i) × Dynamics.EuclideanTorus (dims j) ↦ |I.pot i j p.1 p.2|)
  calc |interactionStar (I.pot i j) μ x| = ‖∫ y, I.pot i j x y ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖I.pot i j x y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, M ∂μ := integral_mono
        (((continuous_pot_right I hij x).norm).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (integrable_const M) fun y ↦ (Real.norm_eq_abs _).symm ▸ le_csSup hbdd ⟨(x, y), rfl⟩
    _ = M := by simp

/-- Mean-field potential values lie between the global infimum and supremum of `playerLoss I i`. -/
theorem multiInteraction_mem_Icc (I : PairwiseInteraction K dims)
    {ν : ∀ j : Fin K, Measure (Dynamics.EuclideanTorus (dims j))}
    (hν : ∀ j, IsProbabilityMeasure (ν j)) (i : Fin K) (x : Dynamics.EuclideanTorus (dims i)) :
    multiInteraction I ν i x ∈
      Icc (sInf (Set.range (playerLoss I i))) (sSup (Set.range (playerLoss I i))) := by
  classical
  have hmin : ∀ j : Fin K, ∃ y : Dynamics.EuclideanTorus (dims j),
      j ≠ i → ∀ w, I.pot i j x y ≤ I.pot i j x w := fun j ↦ by
    by_cases hji : j = i
    · exact ⟨0, fun h ↦ absurd hji h⟩
    · obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
        (continuous_pot_right I (Ne.symm hji) x).continuousOn
      exact ⟨y, fun _ w ↦ hy (mem_univ w)⟩
  have hmax : ∀ j : Fin K, ∃ y : Dynamics.EuclideanTorus (dims j),
      j ≠ i → ∀ w, I.pot i j x w ≤ I.pot i j x y := fun j ↦ by
    by_cases hji : j = i
    · exact ⟨0, fun h ↦ absurd hji h⟩
    · obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (continuous_pot_right I (Ne.symm hji) x).continuousOn
      exact ⟨y, fun _ w ↦ hy (mem_univ w)⟩
  choose y_min hy_min using hmin
  choose y_max hy_max using hmax
  have hloss : ∀ y : (∀ j : Fin K, Dynamics.EuclideanTorus (dims j)),
      playerLoss I i (Function.update y i x) = ∑ j ∈ Finset.univ.erase i, I.pot i j x (y j) :=
    fun y ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  refine ⟨(csInf_le (isCompact_range (continuous_playerLoss I i)).bddBelow
      ⟨Function.update y_min i x, hloss y_min⟩).trans (Finset.sum_le_sum fun j hj ↦ ?_),
    (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (le_csSup (isCompact_range (continuous_playerLoss I i)).bddAbove
        ⟨Function.update y_max i x, hloss y_max⟩)⟩
  · have hprob : IsProbabilityMeasure (ν j) := hν j
    have hint := (continuous_pot_right I (Finset.ne_of_mem_erase hj).symm
      x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := ν j)
    calc I.pot i j x (y_min j) = ∫ _, I.pot i j x (y_min j) ∂ν j := by simp
      _ ≤ ∫ w, I.pot i j x w ∂ν j :=
          integral_mono (integrable_const _) hint (hy_min j (Finset.ne_of_mem_erase hj))
  · have hprob : IsProbabilityMeasure (ν j) := hν j
    have hint := (continuous_pot_right I (Finset.ne_of_mem_erase hj).symm
      x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := ν j)
    calc ∫ w, I.pot i j x w ∂ν j ≤ ∫ _, I.pot i j x (y_max j) ∂ν j :=
          integral_mono hint (integrable_const _) (hy_max j (Finset.ne_of_mem_erase hj))
      _ = I.pot i j x (y_max j) := by simp

/-- Mean-field potential bound $\lvert (U_i \star \nu^{-i})(x_i) \rvert \le \Vert U_i \Vert_\infty$.
-/
theorem abs_multiInteraction_le_interactionSupNorm (I : PairwiseInteraction K dims)
    {ν : ∀ j : Fin K, Measure (Dynamics.EuclideanTorus (dims j))}
    (hν : ∀ j, IsProbabilityMeasure (ν j)) (i : Fin K) (x : Dynamics.EuclideanTorus (dims i)) :
    |multiInteraction I ν i x| ≤ interactionSupNorm I i := by
  have hmem := multiInteraction_mem_Icc I hν i x
  have hne : (Set.range (playerLoss I i)).Nonempty := ⟨playerLoss I i (fun _ ↦ 0), ⟨_, rfl⟩⟩
  have hup := csSup_le hne fun _ ⟨y, hy⟩ ↦
    hy ▸ (abs_le.mp (abs_playerLoss_le_interactionSupNorm I i y)).2
  have hdn := le_csInf hne fun _ ⟨y, hy⟩ ↦
    hy ▸ (abs_le.mp (abs_playerLoss_le_interactionSupNorm I i y)).1
  exact abs_le.mpr ⟨hdn.trans hmem.1, hmem.2.trans hup⟩

/-- Mean-field potential bound $\lvert (U_i \star \nu^{-i})(x_i) \rvert \le M_0$. -/
theorem abs_multiInteraction_le_interactionM0 (I : PairwiseInteraction K dims)
    {ν : ∀ j : Fin K, Measure (Dynamics.EuclideanTorus (dims j))}
    (hν : ∀ j, IsProbabilityMeasure (ν j)) (i : Fin K) (x : Dynamics.EuclideanTorus (dims i)) :
    |multiInteraction I ν i x| ≤ interactionM0 I :=
  (abs_multiInteraction_le_interactionSupNorm I hν i x).trans
    (interactionSupNorm_le_interactionM0 I i)

private lemma torusGrad_playerLoss_update (I : PairwiseInteraction K dims) (i : Fin K)
    (y : ∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) (x : Dynamics.EuclideanTorus (dims i)) :
    torusGrad (fun w ↦ playerLoss I i (Function.update y i w)) x =
      ∑ j ∈ Finset.univ.erase i, torusGrad (fun w ↦ I.pot i j w (y j)) x := by
  obtain ⟨x₀, rfl⟩ := Dynamics.surjective_euclideanTorusMk (dims i) x
  rw [torusGrad_mk]
  have heq : (fun w ↦ playerLoss I i (Function.update y i w)) ∘ Dynamics.euclideanTorusMk (dims i) =
      ∑ j ∈ Finset.univ.erase i,
        ((fun w ↦ I.pot i j w (y j)) ∘ Dynamics.euclideanTorusMk (dims i)) := by
    ext u; simp only [Function.comp_apply, playerLoss_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hdiff : ∀ j ∈ Finset.univ.erase i, DifferentiableAt ℝ
      ((fun w ↦ I.pot i j w (y j)) ∘ Dynamics.euclideanTorusMk (dims i)) x₀ := fun j hj ↦
    (isTorusContDiff_pot_left I (Finset.ne_of_mem_erase hj).symm (y j)).differentiable
      (by norm_num) x₀
  rw [heq, gradient, fderiv_sum hdiff, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h_eq : (toDual ℝ (EuclideanSpace ℝ (Fin (dims i)))).symm
      (fderiv ℝ ((fun w ↦ I.pot i j w (y j)) ∘ Dynamics.euclideanTorusMk (dims i)) x₀) =
      torusGrad (fun w ↦ I.pot i j w (y j)) (Dynamics.euclideanTorusMk (dims i) x₀) := by
    rw [torusGrad_mk]; rfl
  exact h_eq

/-- Uniform gradient bound $\Vert \nabla_{x_i} (U_i \star \nu^{-i}) \Vert_\infty \le L$. -/
theorem norm_torusGrad_multiInteraction_le_interactionGradLip (I : PairwiseInteraction K dims)
    {ν : ∀ j : Fin K, Measure (Dynamics.EuclideanTorus (dims j))}
    (hν : ∀ j, IsProbabilityMeasure (ν j)) (i : Fin K) (x : Dynamics.EuclideanTorus (dims i)) :
    ‖torusGrad (multiInteraction I ν i) x‖ ≤ interactionGradLip I := by
  classical
  have hprob : ∀ j, IsProbabilityMeasure (ν j) := hν
  have hfin : ∀ j, IsFiniteMeasure (ν j) := fun j ↦ inferInstance
  have hpi_prob : IsProbabilityMeasure (Measure.pi ν) := inferInstance
  rw [torusGrad_multiInteraction I hfin i x]
  have heval : ∀ j ∈ Finset.univ.erase i,
      ∫ y, torusGrad (fun w ↦ I.pot i j w y) x ∂ν j =
        ∫ y : (∀ m : Fin K, Dynamics.EuclideanTorus (dims m)),
          torusGrad (fun w ↦ I.pot i j w (y j)) x ∂Measure.pi ν := fun j hj ↦
    (integral_comp_eval (μ := ν) (i := j)
      ((continuous_torusGrad_pot I (Finset.ne_of_mem_erase hj).symm).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable).symm
  rw [Finset.sum_congr rfl heval, ← integral_finsetSum]
  swap
  · exact fun j hj ↦ ((continuous_torusGrad_pot I (Finset.ne_of_mem_erase hj).symm).comp
      (continuous_const.prodMk (continuous_apply j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcont_upd : Continuous (fun y : (∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) ↦
      torusGrad (fun w ↦ playerLoss I i (Function.update y i w)) (y i)) := by
    rw [show (fun y ↦ torusGrad (fun w ↦ playerLoss I i (Function.update y i w)) (y i)) =
        fun y ↦ ∑ j ∈ Finset.univ.erase i, torusGrad (fun w ↦ I.pot i j w (y j)) (y i) from
      funext fun y ↦ torusGrad_playerLoss_update I i y (y i)]
    exact continuous_finsetSum _ fun j hj ↦
      (continuous_torusGrad_pot I (Finset.ne_of_mem_erase hj).symm).comp
        (Continuous.prodMk (continuous_apply i) (continuous_apply j))
  have hbdd := (isCompact_range hcont_upd.norm).bddAbove
  have hpt : ∀ y : (∀ m : Fin K, Dynamics.EuclideanTorus (dims m)),
      ‖torusGrad (fun w ↦ playerLoss I i (Function.update y i w)) x‖ ≤ interactionGradLip I :=
    fun y ↦ by
      let y' := Function.update y i x
      have hy' : torusGrad (fun w ↦ playerLoss I i (Function.update y i w)) x =
          torusGrad (fun w ↦ playerLoss I i (Function.update y' i w)) (y' i) := by
        simp [y', Function.update_idem]
      have hsup1 : ‖torusGrad (fun w ↦ playerLoss I i (Function.update y' i w)) (y' i)‖ ≤
          sSup (Set.range fun z : (∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) ↦
            ‖torusGrad (fun w ↦ playerLoss I i (Function.update z i w)) (z i)‖) :=
        le_csSup hbdd ⟨y', rfl⟩
      rw [hy', interactionGradLip_def]
      exact hsup1.trans <| le_finset_sup_toNNReal
        (f := fun k : Fin K ↦ sSup (Set.range fun z :
          (∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) ↦
            ‖torusGrad (fun w ↦ playerLoss I k (Function.update z k w)) (z k)‖))
        (fun k ↦ Real.sSup_nonneg fun _ ⟨_, hz⟩ ↦ hz ▸ norm_nonneg _) i
  have hint_norm : Integrable (fun y : (∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) ↦
      ‖torusGrad (fun w ↦ playerLoss I i (Function.update y i w)) x‖) (Measure.pi ν) :=
    ((continuous_finsetSum _ fun j hj ↦
      (continuous_torusGrad_pot I (Finset.ne_of_mem_erase hj).symm).comp
        (continuous_const.prodMk (continuous_apply j))).congr fun y ↦
          (torusGrad_playerLoss_update I i y x).symm).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show (fun y : (∀ m : Fin K, Dynamics.EuclideanTorus (dims m)) ↦
      ∑ j ∈ Finset.univ.erase i, torusGrad (fun w ↦ I.pot i j w (y j)) x) =
      fun y ↦ torusGrad (fun w ↦ playerLoss I i (Function.update y i w)) x from
    funext fun y ↦ (torusGrad_playerLoss_update I i y x).symm]
  calc ‖∫ y, torusGrad (fun w ↦ playerLoss I i (Function.update y i w)) x ∂Measure.pi ν‖ ≤
        ∫ y, ‖torusGrad (fun w ↦ playerLoss I i (Function.update y i w)) x‖ ∂Measure.pi ν :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _, interactionGradLip I ∂Measure.pi ν := integral_mono hint_norm (integrable_const _) hpt
    _ = interactionGradLip I := by simp

end UniformBounds

end PaperLib.ProbabilityTheory
