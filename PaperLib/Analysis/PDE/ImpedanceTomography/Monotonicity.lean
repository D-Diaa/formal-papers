/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ImpedanceTomography.NeumannDirichlet
public import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov

import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# Variational Monotonicity and Conducting-Inclusion Energy Bounds

This module develops under standard Lean axioms the variational quadratic identities, Loewner
monotonicity laws, and interior Dirichlet-energy upper bounds for partial-boundary
Neumann-to-Dirichlet operators with perfectly conducting inclusions on bounded Lipschitz domains
`\Omega \subset \mathbb{R} \times E`:

1. **Perfectly conducting inclusions (`D_1 \subseteq D_2 \subseteq \Omega`)**:
   `PaperLib.ImpedanceTomography.localNeumannToDirichlet_sub_inner_self_eq`,
   `PaperLib.ImpedanceTomography.neumannToDirichlet_sub_localNeumannToDirichlet_inner_self_eq`,
   `PaperLib.ImpedanceTomography.localNeumannToDirichlet_mono`,
   `PaperLib.ImpedanceTomography.neumannToDirichlet_le_localNeumannToDirichlet_of_le`, and
   `PaperLib.ImpedanceTomography.localNeumannToDirichlet_sub_same_conductor_inner_self_le`.
2. **Connected-component decomposition and interior Dirichlet-energy upper bound**:
   `PaperLib.ImpedanceTomography.exists_finset_connected_components_of_isLipschitzDomainWith` and
   `PaperLib.ImpedanceTomography.exists_const_neumannToDirichlet_sub_localNeumannToDirichlet_le`.

## Main declarations

* `PaperLib.ImpedanceTomography.localNeumannToDirichlet_sub_inner_self_eq`,
  `PaperLib.ImpedanceTomography.neumannToDirichlet_sub_localNeumannToDirichlet_inner_self_eq`,
  `PaperLib.ImpedanceTomography.localNeumannToDirichlet_mono`,
  `PaperLib.ImpedanceTomography.neumannToDirichlet_le_localNeumannToDirichlet_of_le`,
  `PaperLib.ImpedanceTomography.localNeumannToDirichlet_sub_same_conductor_inner_self_le`.
* `PaperLib.ImpedanceTomography.exists_finset_connected_components_of_isLipschitzDomainWith`,
  `PaperLib.ImpedanceTomography.exists_const_neumannToDirichlet_sub_localNeumannToDirichlet_le`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TopologicalSpace
open Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace PaperLib.ImpedanceTomography

section Helpers

private lemma clm_le_of_isSelfAdjoint_sub_inner_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A B : H →L[ℝ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ∀ f : H, 0 ≤ ⟪(A - B) f, f⟫_ℝ) : B ≤ A := by
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  exact ⟨hA.sub hB, h⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma elliptic_bounds {S : Set (WithLp 2 (ℝ × E))} {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn S σ σ₀ Mσ) :
    0 < σ₀ ∧ σ₀ ≤ Mσ ∧ AEStronglyMeasurable σ (volume.restrict S) ∧
      ∀ᵐ x ∂volume.restrict S, 0 ≤ σ x ∧ σ x ≤ Mσ := by
  obtain ⟨hσ₀, hσM, hσm, hae⟩ := (isEllipticConductivityOn_iff S σ σ₀ Mσ).1 hσ
  exact ⟨hσ₀, hσM, hσm, hae.mono fun _ hx ↦ ⟨(hσ₀.trans_le hx.1).le, hx.2⟩⟩

private lemma integrable_mul_inner {Ω : Opens (WithLp 2 (ℝ × E))}
    {S : Set (WithLp 2 (ℝ × E))} {w : WithLp 2 (ℝ × E) → ℝ} {w₀ Mw : ℝ}
    (hw : IsEllipticConductivityOn S w w₀ Mw)
    (U V : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe Ω))) (hS : S ⊆ SetLike.coe Ω) :
    IntegrableOn (fun x ↦ w x * ⟪U x, V x⟫_ℝ) S volume := by
  obtain ⟨_, _, hwm, hwae⟩ := elliptic_bounds hw
  refine ((L2.integrable_inner (𝕜 := ℝ) U V).mono_measure
    (Measure.restrict_mono hS le_rfl)).bdd_mul hwm (c := Mw) ?_
  filter_upwards [hwae] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2

private lemma integrable_mul_norm_sq {Ω : Opens (WithLp 2 (ℝ × E))}
    {S : Set (WithLp 2 (ℝ × E))} {w : WithLp 2 (ℝ × E) → ℝ} {w₀ Mw : ℝ}
    (hw : IsEllipticConductivityOn S w w₀ Mw)
    (U : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe Ω))) (hS : S ⊆ SetLike.coe Ω) :
    IntegrableOn (fun x ↦ w x * ‖U x‖ ^ 2) S volume := by
  simpa only [real_inner_self_eq_norm_sq] using integrable_mul_inner hw U U hS

private lemma setIntegral_elliptic_nonneg {S : Set (WithLp 2 (ℝ × E))}
    {w : WithLp 2 (ℝ × E) → ℝ} {w₀ Mw : ℝ} (hw : IsEllipticConductivityOn S w w₀ Mw)
    (f : WithLp 2 (ℝ × E) → ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ ∫ x in S, w x * f x :=
  integral_nonneg_of_ae <| (elliptic_bounds hw).2.2.2.mono fun x hx ↦ mul_nonneg hx.1 (hf x)

private lemma setIntegral_elliptic_le_mul {Ω : Opens (WithLp 2 (ℝ × E))}
    {S : Set (WithLp 2 (ℝ × E))} (hS : S ⊆ SetLike.coe Ω)
    {w : WithLp 2 (ℝ × E) → ℝ} {w₀ Mw : ℝ} (hw : IsEllipticConductivityOn S w w₀ Mw)
    (u : W1p volume Ω 2) :
    ∫ x in S, w x * ‖W1p.gradient u x‖ ^ 2 ≤ Mw * ∫ x in S, ‖W1p.gradient u x‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_mul_norm_sq hw (W1p.gradient u) hS)
    (((Lp.memLp (W1p.gradient u)).norm.integrable_sq.mono_measure
      (Measure.restrict_mono hS le_rfl)).const_mul Mw) ?_
  filter_upwards [(elliptic_bounds hw).2.2.2] with x hx
  exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)

private lemma gradient_sub_eq {Ω : Opens (WithLp 2 (ℝ × E))} (u v : W1p volume Ω 2) :
    W1p.gradient (u - v) = W1p.gradient u - W1p.gradient v := by
  rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]

private lemma setIntegral_gradient_sub_norm_sq {Ω : Opens (WithLp 2 (ℝ × E))}
    {S : Set (WithLp 2 (ℝ × E))} (hS : S ⊆ SetLike.coe Ω)
    (w : WithLp 2 (ℝ × E) → ℝ) (u v : W1p volume Ω 2) :
    ∫ x in S, w x * ‖W1p.gradient u x - W1p.gradient v x‖ ^ 2 =
      ∫ x in S, w x * ‖W1p.gradient (u - v) x‖ ^ 2 := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hS
    (Lp.coeFn_sub (W1p.gradient u) (W1p.gradient v))] with x hx
  rw [gradient_sub_eq, hx, Pi.sub_apply]

private lemma quadratic_energy_algebra {Ω : Opens (WithLp 2 (ℝ × E))}
    {S₁ S₂ : Set (WithLp 2 (ℝ × E))} (hS₂₁ : S₂ ⊆ S₁) (hS₁ : S₁ ⊆ SetLike.coe Ω)
    (hS₂m : MeasurableSet S₂) {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn S₁ σ σ₀ Mσ) (hτ : IsEllipticConductivityOn S₂ τ τ₀ Mτ)
    (G₁ G₂ : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe Ω))) (E₁ E₂ : ℝ)
    (hE₁ : E₁ = ∫ x in S₁, σ x * ‖G₁ x‖ ^ 2) (hE₂ : E₂ = ∫ x in S₂, τ x * ‖G₂ x‖ ^ 2)
    (hC : ∫ x in S₂, σ x * ⟪G₁ x, G₂ x⟫_ℝ = E₂) :
    E₁ - E₂ = (∫ x in S₂, σ x * ‖G₁ x - G₂ x‖ ^ 2) +
      (∫ x in S₁ \ S₂, σ x * ‖G₁ x‖ ^ 2) + ∫ x in S₂, (τ x - σ x) * ‖G₂ x‖ ^ 2 := by
  have hσ₂ := hσ.mono hS₂₁; have hS₂Ω := hS₂₁.trans hS₁
  have hint_S₁ := integrable_mul_norm_sq hσ G₁ hS₁; have hint₁ := hint_S₁.mono_set hS₂₁
  have hint_cross := (integrable_mul_inner hσ₂ G₁ G₂ hS₂Ω).const_mul 2
  have hint₂σ := integrable_mul_norm_sq hσ₂ G₂ hS₂Ω
  have hsplit₁ := setIntegral_union (disjoint_sdiff_left : Disjoint (S₁ \ S₂) S₂) hS₂m
    (hint_S₁.mono_set sdiff_subset) hint₁
  rw [sdiff_union_of_subset hS₂₁, add_comm] at hsplit₁
  have hexpand : ∫ x in S₂, σ x * ‖G₁ x - G₂ x‖ ^ 2 =
      (∫ x in S₂, σ x * ‖G₁ x‖ ^ 2) - 2 * E₂ + ∫ x in S₂, σ x * ‖G₂ x‖ ^ 2 := by
    have hae : ∫ x in S₂, σ x * ‖G₁ x - G₂ x‖ ^ 2 =
        ∫ x in S₂, ((σ x * ‖G₁ x‖ ^ 2 - 2 * (σ x * ⟪G₁ x, G₂ x⟫_ℝ)) + σ x * ‖G₂ x‖ ^ 2) :=
      integral_congr_ae <| Eventually.of_forall fun _ ↦ by
        dsimp only; rw [norm_sub_sq_real]; ring
    have hadd : ∫ x in S₂,
        ((σ x * ‖G₁ x‖ ^ 2 - 2 * (σ x * ⟪G₁ x, G₂ x⟫_ℝ)) + σ x * ‖G₂ x‖ ^ 2) =
        (∫ x in S₂, (σ x * ‖G₁ x‖ ^ 2 - 2 * (σ x * ⟪G₁ x, G₂ x⟫_ℝ))) +
          ∫ x in S₂, σ x * ‖G₂ x‖ ^ 2 :=
      integral_add (hint₁.sub hint_cross) hint₂σ
    have hsub : ∫ x in S₂, (σ x * ‖G₁ x‖ ^ 2 - 2 * (σ x * ⟪G₁ x, G₂ x⟫_ℝ)) =
        (∫ x in S₂, σ x * ‖G₁ x‖ ^ 2) - ∫ x in S₂, 2 * (σ x * ⟪G₁ x, G₂ x⟫_ℝ) :=
      integral_sub hint₁ hint_cross
    rw [hae, hadd, hsub, integral_const_mul, hC]
  have hdiff_τσ : ∫ x in S₂, (τ x - σ x) * ‖G₂ x‖ ^ 2 =
      (∫ x in S₂, τ x * ‖G₂ x‖ ^ 2) - ∫ x in S₂, σ x * ‖G₂ x‖ ^ 2 := by
    rw [← integral_sub (integrable_mul_norm_sq hτ G₂ hS₂Ω) hint₂σ]
    exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by ring
  linarith

private lemma setIntegral_sdiff_bot_eq {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} (Ω : Opens α) (g : α → ℝ) :
    ∫ x in SetLike.coe Ω, g x ∂μ =
      ∫ x in SetLike.coe Ω \ SetLike.coe (⊥ : Opens α), g x ∂μ := by
  simp only [Opens.coe_bot, sdiff_empty]

private lemma l2MeanZero_inner_eq_of_coe_eq {Γ : Set (WithLp 2 (ℝ × E))}
    [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (f g₁ g₂ : l2MeanZeroSubmodule Γ)
    (h : (g₁ : Lp ℝ 2 (boundaryPatchMeasure Γ)) = (g₂ : Lp ℝ 2 (boundaryPatchMeasure Γ))) :
    ⟪f, g₁⟫_ℝ = ⟪f, g₂⟫_ℝ :=
  (Submodule.coe_inner (l2MeanZeroSubmodule Γ) f g₁).trans
    ((congrArg (⟪(f : Lp ℝ 2 (boundaryPatchMeasure Γ)), ·⟫_ℝ) h).trans
      (Submodule.coe_inner (l2MeanZeroSubmodule Γ) f g₂).symm)

end Helpers

/-! ### 1. Perfectly conducting inclusions: quadratic identities and Loewner monotonicity -/

section ConductorMonotonicity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sdiff_sdiff_eq_sdiff {D₁ D₂ : Opens (WithLp 2 (ℝ × E))} (hD₂ : D₂ ≤ Ω) :
    (SetLike.coe Ω \ SetLike.coe D₁) \ (SetLike.coe Ω \ SetLike.coe D₂) =
      SetLike.coe D₂ \ SetLike.coe D₁ := by
  ext x; simp only [Set.mem_sdiff]
  exact ⟨fun h ↦ ⟨by tauto, h.1.2⟩, fun h ↦ ⟨⟨hD₂ h.1, h.2⟩, fun h' ↦ h'.2 h.1⟩⟩

private lemma conductorPotential_mem_smaller
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {D₁ D₂ : Opens (WithLp 2 (ℝ × E))} (hD₁₂ : D₁ ≤ D₂) (hD₂ : D₂ ≤ Ω)
    (u₂ : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D₂ hD₂) :
    u₂.1 ∈ h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet
      D₁ (hD₁₂.trans hD₂) := by
  obtain ⟨htr, hgrad₂⟩ := (mem_h1ConductorSubmodule_iff
    hΩ hb hpatch.subset_frontier hpatch.measurableSet D₂ hD₂ u₂.1).1 u₂.2
  rw [mem_h1ConductorSubmodule_iff]; refine ⟨htr, ?_⟩
  rw [← W1p.restrictL_restrictL hD₂ hD₁₂ u₂.1, Lp.eq_zero_iff_ae_eq_zero]
  refine (W1p.gradient_restrictL_ae hD₁₂ (W1p.restrictL hD₂ u₂.1)).trans ?_
  have hz : (W1p.gradient (W1p.restrictL hD₂ u₂.1) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[
      volume.restrict (SetLike.coe D₂)] 0 := by
    rw [hgrad₂]; exact Lp.coeFn_zero (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe D₂))
  exact ae_restrict_of_ae_restrict_of_subset hD₁₂ hz

private lemma split_conductor_cross_integral
    {Ω D₁ D₂ : Opens (WithLp 2 (ℝ × E))} (hD₁₂ : D₁ ≤ D₂) (hD₂ : D₂ ≤ Ω)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D₁) σ σ₀ Mσ)
    (G₁ G₂ : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe Ω)))
    (hzero : G₂ =ᵐ[volume.restrict (SetLike.coe D₂)] 0) :
    ∫ x in SetLike.coe Ω \ SetLike.coe D₁, σ x * ⟪G₁ x, G₂ x⟫_ℝ =
      ∫ x in SetLike.coe Ω \ SetLike.coe D₂, σ x * ⟪G₁ x, G₂ x⟫_ℝ := by
  have hS₂₁ : (SetLike.coe Ω \ SetLike.coe D₂ : Set _) ⊆ SetLike.coe Ω \ SetLike.coe D₁ :=
    sdiff_subset_sdiff_right (SetLike.coe_subset_coe.2 hD₁₂)
  have hint₁ := integrable_mul_inner hσ G₁ G₂ sdiff_subset
  have hsplit := setIntegral_union
    (disjoint_sdiff_left : Disjoint ((SetLike.coe Ω \ SetLike.coe D₁) \
      (SetLike.coe Ω \ SetLike.coe D₂)) (SetLike.coe Ω \ SetLike.coe D₂))
    (Ω.isOpen.measurableSet.diff D₂.isOpen.measurableSet)
    (hint₁.mono_set sdiff_subset) (hint₁.mono_set hS₂₁)
  have hzero₂₁ : ∫ x in (SetLike.coe Ω \ SetLike.coe D₁) \ (SetLike.coe Ω \ SetLike.coe D₂),
      σ x * ⟪G₁ x, G₂ x⟫_ℝ = 0 := by
    rw [sdiff_sdiff_eq_sdiff hD₂]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hzero] with x hx
    simp only [hx, Pi.zero_apply, inner_zero_right, mul_zero]
  rw [sdiff_union_of_subset hS₂₁, hzero₂₁, zero_add] at hsplit
  exact hsplit

private lemma cross_energy_conductorPotentials_eq
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {D₁ D₂ : Opens (WithLp 2 (ℝ × E))} (hD₁₂ : D₁ ≤ D₂) (hD₂ : D₂ ≤ Ω)
    {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D₁) σ σ₀ Mσ)
    (hτ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D₂) τ τ₀ Mτ)
    (f : l2MeanZeroSubmodule Γ) :
    ∫ x in SetLike.coe Ω \ SetLike.coe D₂,
      σ x * ⟪W1p.gradient (conductorPotentialMap hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ f).1 x,
        W1p.gradient (conductorPotentialMap hΩ hb hconn hpatch D₂ hD₂ hτ f).1 x⟫_ℝ =
      ⟪localNeumannToDirichlet hΩ hb hconn hpatch D₂ hD₂ hτ f, f⟫_ℝ := by
  let u₁ := conductorPotentialMap hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ f
  let u₂ := conductorPotentialMap hΩ hb hconn hpatch D₂ hD₂ hτ f
  let u₂' : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet
      D₁ (hD₁₂.trans hD₂) := ⟨u₂.1, conductorPotential_mem_smaller hΩ hb hpatch hD₁₂ hD₂ u₂⟩
  have hres := split_conductor_cross_integral hD₁₂ hD₂ hσ
    (W1p.gradient u₁.1) (W1p.gradient u₂.1) (gradient_ae_eq_zero_of_mem_h1ConductorSubmodule u₂)
  have hform : ∫ x in SetLike.coe Ω \ SetLike.coe D₁,
      σ x * ⟪W1p.gradient u₁.1 x, W1p.gradient u₂'.1 x⟫_ℝ =
      ⟪f, meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet
        D₁ (hD₁₂.trans hD₂) u₂'⟫_ℝ :=
    (conductivityFormL_apply hΩ hb hpatch.subset_frontier hpatch.measurableSet
      D₁ (hD₁₂.trans hD₂) hσ.memLp_top u₁ u₂').symm.trans
      (conductivityFormL_conductorPotentialMap_eq
        hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ f u₂')
  have htr_coe : (meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet
      D₁ (hD₁₂.trans hD₂) u₂' : Lp ℝ 2 (boundaryPatchMeasure Γ)) =
      (meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D₂ hD₂ u₂ :
        Lp ℝ 2 (boundaryPatchMeasure Γ)) :=
    (coe_meanZeroConductorTraceL_apply hΩ hb hpatch.subset_frontier hpatch.measurableSet
        D₁ (hD₁₂.trans hD₂) u₂').trans
      (coe_meanZeroConductorTraceL_apply hΩ hb hpatch.subset_frontier hpatch.measurableSet
        D₂ hD₂ u₂).symm
  have hrhs : ⟪f, meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet
      D₁ (hD₁₂.trans hD₂) u₂'⟫_ℝ =
      ⟪localNeumannToDirichlet hΩ hb hconn hpatch D₂ hD₂ hτ f, f⟫_ℝ :=
    (l2MeanZero_inner_eq_of_coe_eq f _ _ htr_coe).trans ((real_inner_comm _ _).trans
      (congrArg (⟪·, f⟫_ℝ) (localNeumannToDirichlet_apply hΩ hb hconn hpatch D₂ hD₂ hτ f).symm))
  exact hres.symm.trans (hform.trans hrhs)

/-- **Exact quadratic identity for nested perfectly conducting inclusions**: for
`D_1 \subseteq D_2 \subseteq \Omega` and elliptic conductivities `\sigma` on `\Omega \setminus D_1`
and `\tau` on `\Omega \setminus D_2`,
`\langle (\Lambda_{D_1}(\sigma) - \Lambda_{D_2}(\tau)) f, f \rangle` decomposes into three
quadratic energy terms. -/
theorem localNeumannToDirichlet_sub_inner_self_eq
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {D₁ D₂ : Opens (WithLp 2 (ℝ × E))} (hD₁₂ : D₁ ≤ D₂) (hD₂ : D₂ ≤ Ω)
    {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D₁) σ σ₀ Mσ)
    (hτ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D₂) τ τ₀ Mτ)
    (f : l2MeanZeroSubmodule Γ) :
    ⟪(localNeumannToDirichlet hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ -
        localNeumannToDirichlet hΩ hb hconn hpatch D₂ hD₂ hτ) f, f⟫_ℝ =
      (∫ x in SetLike.coe Ω \ SetLike.coe D₂,
        σ x * ‖W1p.gradient
          (conductorPotentialMap hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ f).1 x -
          W1p.gradient (conductorPotentialMap hΩ hb hconn hpatch D₂ hD₂ hτ f).1 x‖ ^ 2) +
      (∫ x in SetLike.coe D₂ \ SetLike.coe D₁,
        σ x * ‖W1p.gradient
          (conductorPotentialMap hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ f).1 x‖ ^ 2) +
      ∫ x in SetLike.coe Ω \ SetLike.coe D₂,
        (τ x - σ x) * ‖W1p.gradient
          (conductorPotentialMap hΩ hb hconn hpatch D₂ hD₂ hτ f).1 x‖ ^ 2 := by
  let u₁ := conductorPotentialMap hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ f
  let u₂ := conductorPotentialMap hΩ hb hconn hpatch D₂ hD₂ hτ f
  have hsub : ⟪(localNeumannToDirichlet hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ -
      localNeumannToDirichlet hΩ hb hconn hpatch D₂ hD₂ hτ) f, f⟫_ℝ =
      ⟪localNeumannToDirichlet hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ f, f⟫_ℝ -
        ⟪localNeumannToDirichlet hΩ hb hconn hpatch D₂ hD₂ hτ f, f⟫_ℝ := by
    rw [sub_apply, inner_sub_left]
  have hid := quadratic_energy_algebra
    (sdiff_subset_sdiff_right (SetLike.coe_subset_coe.2 hD₁₂)) sdiff_subset
    (Ω.isOpen.measurableSet.diff D₂.isOpen.measurableSet) hσ hτ
    (W1p.gradient u₁.1) (W1p.gradient u₂.1)
    ⟪localNeumannToDirichlet hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ f, f⟫_ℝ
    ⟪localNeumannToDirichlet hΩ hb hconn hpatch D₂ hD₂ hτ f, f⟫_ℝ
    (localNeumannToDirichlet_inner_self_eq hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ f)
    (localNeumannToDirichlet_inner_self_eq hΩ hb hconn hpatch D₂ hD₂ hτ f)
    (cross_energy_conductorPotentials_eq hΩ hb hconn hpatch hD₁₂ hD₂ hσ hτ f)
  have hset : (∫ x in (SetLike.coe Ω \ SetLike.coe D₁) \ (SetLike.coe Ω \ SetLike.coe D₂),
      σ x * ‖W1p.gradient u₁.1 x‖ ^ 2) =
      ∫ x in SetLike.coe D₂ \ SetLike.coe D₁, σ x * ‖W1p.gradient u₁.1 x‖ ^ 2 := by
    rw [sdiff_sdiff_eq_sdiff hD₂]
  linarith

/-- **Specialization of the conducting quadratic identity to `D_1 = \emptyset`**. -/
theorem neumannToDirichlet_sub_localNeumannToDirichlet_inner_self_eq
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω)
    {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hτ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) τ τ₀ Mτ)
    (f : l2MeanZeroSubmodule Γ) :
    ⟪(neumannToDirichlet hΩ hb hconn hpatch hσ -
        localNeumannToDirichlet hΩ hb hconn hpatch D hD hτ) f, f⟫_ℝ =
      (∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x -
          W1p.gradient (conductorPotentialMap hΩ hb hconn hpatch D hD hτ f).1 x‖ ^ 2) +
      (∫ x in SetLike.coe D,
        σ x * ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2) +
      ∫ x in SetLike.coe Ω \ SetLike.coe D,
        (τ x - σ x) *
          ‖W1p.gradient (conductorPotentialMap hΩ hb hconn hpatch D hD hτ f).1 x‖ ^ 2 := by
  have hid := localNeumannToDirichlet_sub_inner_self_eq
    hΩ hb hconn hpatch (bot_le : (⊥ : Opens _) ≤ D) hD (hσ.mono sdiff_subset) hτ f
  simpa only [neumannToDirichlet_def, potentialMap_def, Opens.coe_bot, sdiff_empty] using hid

/-- **Loewner monotonicity for perfectly conducting inclusions**: if `D_1 \subseteq D_2 \subseteq
\Omega` and `\sigma \le \tau` almost everywhere on `\Omega \setminus D_2`, then
`\Lambda_{D_2}(\tau) \le \Lambda_{D_1}(\sigma)` in the Loewner order on `L_\diamond^2(\Gamma)`. -/
theorem localNeumannToDirichlet_mono
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {D₁ D₂ : Opens (WithLp 2 (ℝ × E))} (hD₁₂ : D₁ ≤ D₂) (hD₂ : D₂ ≤ Ω)
    {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D₁) σ σ₀ Mσ)
    (hτ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D₂) τ τ₀ Mτ)
    (hle : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω \ SetLike.coe D₂), σ x ≤ τ x) :
    localNeumannToDirichlet hΩ hb hconn hpatch D₂ hD₂ hτ ≤
      localNeumannToDirichlet hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ := by
  refine clm_le_of_isSelfAdjoint_sub_inner_nonneg
    (isSelfAdjoint_localNeumannToDirichlet hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ)
    (isSelfAdjoint_localNeumannToDirichlet hΩ hb hconn hpatch D₂ hD₂ hτ) fun f ↦ ?_
  have h1 := setIntegral_elliptic_nonneg
    (hσ.mono (sdiff_subset_sdiff_right (SetLike.coe_subset_coe.2 hD₁₂)))
    (fun x ↦ ‖W1p.gradient
      (conductorPotentialMap hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ f).1 x -
      W1p.gradient (conductorPotentialMap hΩ hb hconn hpatch D₂ hD₂ hτ f).1 x‖ ^ 2)
    fun _ ↦ sq_nonneg _
  have h2 := setIntegral_elliptic_nonneg
    (hσ.mono (sdiff_subset_sdiff_left (SetLike.coe_subset_coe.2 hD₂)))
    (fun x ↦ ‖W1p.gradient
      (conductorPotentialMap hΩ hb hconn hpatch D₁ (hD₁₂.trans hD₂) hσ f).1 x‖ ^ 2)
    fun _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ x in SetLike.coe Ω \ SetLike.coe D₂,
      (τ x - σ x) * ‖W1p.gradient
        (conductorPotentialMap hΩ hb hconn hpatch D₂ hD₂ hτ f).1 x‖ ^ 2 :=
    integral_nonneg_of_ae <| hle.mono fun _ hx ↦ mul_nonneg (sub_nonneg.2 hx) (sq_nonneg _)
  have hid := localNeumannToDirichlet_sub_inner_self_eq hΩ hb hconn hpatch hD₁₂ hD₂ hσ hτ f
  linarith

/-- **Loewner monotonicity comparing a conducting inclusion with the background operator**. -/
theorem neumannToDirichlet_le_localNeumannToDirichlet_of_le
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω)
    {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hτ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) τ τ₀ Mτ)
    (hle : ∀ᵐ x ∂volume.restrict (SetLike.coe Ω \ SetLike.coe D), σ x ≤ τ x) :
    localNeumannToDirichlet hΩ hb hconn hpatch D hD hτ ≤
      neumannToDirichlet hΩ hb hconn hpatch hσ := by
  rw [neumannToDirichlet_def]
  exact localNeumannToDirichlet_mono hΩ hb hconn hpatch
    (bot_le : (⊥ : Opens _) ≤ D) hD (hσ.mono sdiff_subset) hτ hle

/-- **Fixed-conductor upper quadratic bound**: for a fixed conducting inclusion `D \subseteq \Omega`
and two elliptic conductivities `\sigma, \tau` on `\Omega \setminus D`,
`\langle (\Lambda_D(\sigma) - \Lambda_D(\tau)) f, f \rangle \le
\int_{\Omega \setminus D} (\tau - \sigma) \|\nabla u_{D, \sigma}\|^2`. -/
theorem localNeumannToDirichlet_sub_same_conductor_inner_self_le
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω)
    {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ)
    (hτ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) τ τ₀ Mτ)
    (f : l2MeanZeroSubmodule Γ) :
    ⟪(localNeumannToDirichlet hΩ hb hconn hpatch D hD hσ -
        localNeumannToDirichlet hΩ hb hconn hpatch D hD hτ) f, f⟫_ℝ ≤
      ∫ x in SetLike.coe Ω \ SetLike.coe D,
        (τ x - σ x) * ‖W1p.gradient
          (conductorPotentialMap hΩ hb hconn hpatch D hD hσ f).1 x‖ ^ 2 := by
  have hid := localNeumannToDirichlet_sub_inner_self_eq hΩ hb hconn hpatch le_rfl hD hτ hσ f
  simp only [sdiff_self, Measure.restrict_empty, integral_zero_measure, add_zero] at hid
  have hflip : -⟪(localNeumannToDirichlet hΩ hb hconn hpatch D hD hσ -
      localNeumannToDirichlet hΩ hb hconn hpatch D hD hτ) f, f⟫_ℝ =
      ⟪(localNeumannToDirichlet hΩ hb hconn hpatch D hD hτ -
        localNeumannToDirichlet hΩ hb hconn hpatch D hD hσ) f, f⟫_ℝ := by
    rw [sub_apply, sub_apply, inner_sub_left, inner_sub_left, neg_sub]
  have h1 := setIntegral_elliptic_nonneg hτ
    (fun x ↦ ‖W1p.gradient (conductorPotentialMap hΩ hb hconn hpatch D hD hτ f).1 x -
      W1p.gradient (conductorPotentialMap hΩ hb hconn hpatch D hD hσ f).1 x‖ ^ 2)
    fun _ ↦ sq_nonneg _
  have hneg : -(∫ x in SetLike.coe Ω \ SetLike.coe D,
      (σ x - τ x) * ‖W1p.gradient
        (conductorPotentialMap hΩ hb hconn hpatch D hD hσ f).1 x‖ ^ 2) =
      ∫ x in SetLike.coe Ω \ SetLike.coe D,
        (τ x - σ x) * ‖W1p.gradient
          (conductorPotentialMap hΩ hb hconn hpatch D hD hσ f).1 x‖ ^ 2 := by
    rw [← integral_neg]; exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by ring
  linarith

end ConductorMonotonicity

/-! ### 2. Connected components of bounded Lipschitz open sets and conductor upper energy bound -/

section ConnectedComponents
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isConnected_upper_normalCylinder
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {φ : E → ℝ} {L : ℝ≥0} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ0 : φ 0 = 0) (hLip : LipschitzWith L φ)
    (hLb : (L : ℝ) * b < a) :
    IsConnected {x ∈ e ⁻¹' normalCylinder a b | φ (e x).snd < (e x).fst} := by
  have hφ_bd : ∀ y : E, ‖y‖ < b → -a < φ y ∧ φ y < a := fun y hy ↦ by
    have hdist : |φ y| ≤ (L : ℝ) * ‖y‖ := by
      simpa [Real.dist_eq, hφ0] using hLip.dist_le_mul y 0
    refine abs_lt.mp (hdist.trans_lt ?_)
    rcases eq_or_lt_of_le (NNReal.coe_nonneg L) with hL0 | hL0
    · rw [← hL0, zero_mul]; exact ha
    · exact (mul_lt_mul_of_pos_left hy hL0).trans hLb
  let g : ℝ × E → WithLp 2 (ℝ × E) :=
    fun p ↦ e.symm (WithLp.toLp 2 ((1 - p.1) * φ p.2 + p.1 * a, p.2))
  have hg_cont : Continuous g :=
    e.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 ℝ E).comp
      ((((continuous_const.sub continuous_fst).mul (hLip.continuous.comp continuous_snd)).add
        (continuous_fst.mul continuous_const)).prodMk continuous_snd))
  have hdom : IsConnected (Ioo (0 : ℝ) 1 ×ˢ ball (0 : E) b) :=
    IsConnected.prod ⟨⟨1 / 2, by norm_num⟩, isPreconnected_Ioo⟩
      ((convex_ball (0 : E) b).isConnected (nonempty_ball.2 hb))
  have himg : g '' (Ioo (0 : ℝ) 1 ×ˢ ball (0 : E) b) =
      {x ∈ e ⁻¹' normalCylinder a b | φ (e x).snd < (e x).fst} := by
    ext x; constructor
    · rintro ⟨⟨t, y⟩, ⟨⟨ht0, ht1⟩, hy⟩, rfl⟩
      rw [mem_ball_zero_iff] at hy; obtain ⟨hφ_lo, hφ_hi⟩ := hφ_bd y hy
      dsimp only [g, mem_ofPred_eq]
      rw [mem_preimage, mem_normalCylinder, e.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
      exact ⟨⟨by nlinarith, by nlinarith, hy⟩, by nlinarith⟩
    · rintro ⟨hxC, hxfst⟩
      have hx' := mem_normalCylinder.mp hxC
      obtain ⟨-, hφ_hi⟩ := hφ_bd (e x).snd hx'.2.2
      have hden : 0 < a - φ (e x).snd := by linarith
      refine ⟨(((e x).fst - φ (e x).snd) / (a - φ (e x).snd), (e x).snd),
        ⟨⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩,
          mem_ball_zero_iff.mpr hx'.2.2⟩, ?_⟩
      have hcalc : (1 - ((e x).fst - φ (e x).snd) / (a - φ (e x).snd)) * φ (e x).snd +
          ((e x).fst - φ (e x).snd) / (a - φ (e x).snd) * a = (e x).fst := by
        field_simp [hden.ne']; ring
      apply e.injective; rw [e.apply_symm_apply]
      exact (WithLp.ext_iff 2).mpr (Prod.ext hcalc rfl)
  exact himg ▸ hdom.image g hg_cont.continuousOn

private lemma exists_chart_upper_cylinder
    {D : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0} (hD : D.IsLipschitzDomainWith L)
    {y : WithLp 2 (ℝ × E)} (hyF : y ∈ frontier D) :
    ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b' : ℝ),
      e y = 0 ∧ 0 < a ∧ 0 < b' ∧ φ 0 = 0 ∧ LipschitzWith L φ ∧
      IsConnected ((e ⁻¹' normalCylinder a b') ∩ D) ∧
      ∀ z ∈ normalCylinder a b', e.symm z ∈ D ↔ φ z.snd < z.fst := by
  obtain ⟨_, hDf⟩ := (Set.isLipschitzDomainWith_iff D L).mp hD
  obtain ⟨e, φ, a, b, hey, hc⟩ := (Set.isLipschitzDomainAtWith_iff D L y).mp (hDf y hyF)
  obtain ⟨b', _, hc', h2Lb'⟩ := hc.exists_mono_radii_two_mul_lt
  obtain ⟨ha, hb', hφ0, hLip, hmem⟩ := (Set.isLipschitzChartWith_iff D L e φ a b').mp hc'
  have hLb' : (L : ℝ) * b' < a := by nlinarith [L.coe_nonneg, hb']
  have hinter : (e ⁻¹' normalCylinder a b') ∩ D =
      {z ∈ e ⁻¹' normalCylinder a b' | φ (e z).snd < (e z).fst} := by
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hzW, hzD⟩ ↦ ⟨hzW, (hc'.mem_iff hzW).1 hzD⟩,
      fun ⟨hzW, hlt⟩ ↦ ⟨hzW, (hc'.mem_iff hzW).2 hlt⟩⟩
  refine ⟨e, φ, a, b', hey, ha, hb', hφ0, hLip, ?_, hmem⟩
  rw [hinter]; exact isConnected_upper_normalCylinder e ha hb' hφ0 hLip hLb'

private lemma exists_nhd_inter_connected
    {D : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0} (hD : D.IsLipschitzDomainWith L)
    {x : WithLp 2 (ℝ × E)} (hx : x ∈ closure D) :
    ∃ W : Set (WithLp 2 (ℝ × E)), IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ D) := by
  obtain ⟨hDo, _⟩ := (Set.isLipschitzDomainWith_iff D L).mp hD
  by_cases hxD : x ∈ D
  · refine ⟨connectedComponentIn D x, hDo.connectedComponentIn, mem_connectedComponentIn hxD, ?_⟩
    rw [inter_eq_left.2 (connectedComponentIn_subset D x)]
    exact (isConnected_connectedComponentIn_iff.2 hxD).isPreconnected
  · have hxF : x ∈ frontier D := hDo.frontier_eq.symm ▸ (⟨hx, hxD⟩ : x ∈ closure D \ D)
    obtain ⟨e, φ, a, b', hex, ha, hb', _, _, hconn, _⟩ := exists_chart_upper_cylinder hD hxF
    refine ⟨e ⁻¹' normalCylinder a b', (isOpen_normalCylinder a b').preimage e.continuous, ?_,
      hconn.isPreconnected⟩
    rw [mem_preimage, hex]; exact zero_mem_normalCylinder ha hb'

/-- **Finite connected-component decomposition of a bounded Lipschitz open set**: every bounded
Lipschitz open set `D \subset \mathbb{R} \times E` decomposes into a finite family of pairwise
disjoint, nonempty, connected, bounded Lipschitz open components whose closures are pairwise
disjoint. -/
theorem exists_finset_connected_components_of_isLipschitzDomainWith
    [FiniteDimensional ℝ E] {D : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hD : (SetLike.coe D).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe D)) :
    ∃ (components : Finset (Opens (WithLp 2 (ℝ × E)))),
      (SetLike.coe D : Set (WithLp 2 (ℝ × E))) = ⋃ P ∈ components, (SetLike.coe P : Set _) ∧
      (components : Set (Opens (WithLp 2 (ℝ × E)))).PairwiseDisjoint
        (fun P ↦ (SetLike.coe P : Set _)) ∧
      (components : Set (Opens (WithLp 2 (ℝ × E)))).PairwiseDisjoint
        (fun P ↦ closure (SetLike.coe P : Set _)) ∧
      ∀ P ∈ components, (SetLike.coe P).Nonempty ∧ IsConnected (SetLike.coe P) ∧
        IsBounded (SetLike.coe P) ∧ (SetLike.coe P).IsLipschitzDomainWith L := by
  classical
  have : FiniteDimensional ℝ (WithLp 2 (ℝ × E)) :=
    Module.Finite.equiv (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toLinearEquiv
  have : ProperSpace (WithLp 2 (ℝ × E)) := FiniteDimensional.proper ℝ (WithLp 2 (ℝ × E))
  let Dset : Set (WithLp 2 (ℝ × E)) := SetLike.coe D
  choose W hWo hxW hWconn using fun x : closure Dset ↦ exists_nhd_inter_connected hD x.property
  obtain ⟨t, htcov⟩ :=
    (isCompact_of_isClosed_isBounded isClosed_closure hb.closure).elim_finite_subcover
      (fun x : closure Dset ↦ W x) (fun x ↦ hWo x) (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  let compOf : WithLp 2 (ℝ × E) → Opens (WithLp 2 (ℝ × E)) :=
    fun x ↦ ⟨connectedComponentIn Dset x, D.isOpen.connectedComponentIn⟩
  let cOf : closure Dset → Opens (WithLp 2 (ℝ × E)) := fun i ↦
    if hne : ∃ a, a ∈ W i ∩ Dset then compOf hne.choose else ⊥
  have hcOf : ∀ (i : closure Dset), ∀ y ∈ W i ∩ Dset, compOf y = cOf i := fun i y hy ↦ by
    have hne : ∃ a, a ∈ W i ∩ Dset := ⟨y, hy⟩
    change compOf y = dite (∃ a, a ∈ W i ∩ Dset) (fun h ↦ compOf h.choose) (fun _ ↦ ⊥)
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact Opens.ext (connectedComponentIn_eq (x := y) (y := hne.choose)
      ((hWconn i).subset_connectedComponentIn hy inter_subset_right hne.choose_spec))
  let components : Finset (Opens (WithLp 2 (ℝ × E))) :=
    (t.image cOf).filter (fun P ↦ (SetLike.coe P).Nonempty)
  have hmem_comp : ∀ x ∈ Dset, compOf x ∈ components := fun x hx ↦ by
    obtain ⟨i, hit, hxWi⟩ := mem_iUnion₂.1 (htcov (subset_closure hx))
    have heq : compOf x = cOf i := hcOf i x ⟨hxWi, hx⟩
    rw [heq, Finset.mem_filter]
    exact ⟨Finset.mem_image_of_mem cOf hit, heq ▸ ⟨x, mem_connectedComponentIn hx⟩⟩
  have hcomp_is : ∀ P ∈ components, ∃ x ∈ Dset, P = compOf x := fun P hP ↦ by
    rw [Finset.mem_filter] at hP
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP.1; obtain ⟨y, hy⟩ := hP.2
    by_cases hne : ∃ a, a ∈ W i ∩ Dset
    · exact ⟨hne.choose, hne.choose_spec.2, (hcOf i hne.choose hne.choose_spec).symm⟩
    · change y ∈ SetLike.coe (dite (∃ a, a ∈ W i ∩ Dset)
        (fun h ↦ compOf h.choose) (fun _ ↦ ⊥)) at hy
      rw [dite_eq_right_of_eq_false (eq_false hne)] at hy; exact hy.elim
  refine ⟨components, ?_, ?_, ?_, ?_⟩
  · ext x; simp only [mem_iUnion, exists_prop]
    exact ⟨fun hx ↦ ⟨compOf x, hmem_comp x hx, mem_connectedComponentIn hx⟩,
      fun ⟨P, hP, hxP⟩ ↦ let ⟨y, _, hyP⟩ := hcomp_is P hP
        have hset : SetLike.coe P = connectedComponentIn Dset y := congrArg SetLike.coe hyP
        connectedComponentIn_subset Dset y (hset ▸ hxP)⟩
  · intro P hP Q hQ hPQ
    obtain ⟨x, _, rfl⟩ := hcomp_is P hP; obtain ⟨y, _, rfl⟩ := hcomp_is Q hQ
    rw [Function.onFun, disjoint_left]; intro z hzP hzQ
    exact hPQ (Opens.ext ((connectedComponentIn_eq (x := x) (y := z) hzP).trans
      (connectedComponentIn_eq (x := y) (y := z) hzQ).symm))
  · intro P hP Q hQ hPQ
    obtain ⟨x, _, rfl⟩ := hcomp_is P hP; obtain ⟨y, _, rfl⟩ := hcomp_is Q hQ
    rw [Function.onFun, disjoint_left]; intro z hzP hzQ
    obtain ⟨W₀, hW₀o, hzW₀, hW₀conn⟩ :=
      exists_nhd_inter_connected hD (closure_mono (connectedComponentIn_subset Dset x) hzP)
    obtain ⟨u, huW₀, huP⟩ := mem_closure_iff.1 hzP W₀ hW₀o hzW₀
    obtain ⟨v, hvW₀, hvQ⟩ := mem_closure_iff.1 hzQ W₀ hW₀o hzW₀
    have hv_in : v ∈ connectedComponentIn Dset u :=
      hW₀conn.subset_connectedComponentIn ⟨huW₀, connectedComponentIn_subset Dset x huP⟩
        inter_subset_right ⟨hvW₀, connectedComponentIn_subset Dset y hvQ⟩
    exact hPQ (Opens.ext ((connectedComponentIn_eq (x := x) (y := u) huP).trans
      ((connectedComponentIn_eq (x := u) (y := v) hv_in).trans
        (connectedComponentIn_eq (x := y) (y := v) hvQ).symm)))
  · intro P hP
    obtain ⟨x, hx, rfl⟩ := hcomp_is P hP
    have hconnP : IsConnected (SetLike.coe (compOf x)) := isConnected_connectedComponentIn_iff.2 hx
    refine ⟨hconnP.nonempty, hconnP, hb.subset (connectedComponentIn_subset Dset x), ?_⟩
    rw [Set.isLipschitzDomainWith_iff]
    refine ⟨(compOf x).isOpen, fun y hyF ↦ ?_⟩
    have hy_cl : y ∈ closure (SetLike.coe (compOf x)) := frontier_subset_closure hyF
    have hy_not_D : y ∉ Dset := fun hyD ↦ by
      obtain ⟨w, hw_cy, hw_cx⟩ :=
        mem_closure_iff.1 hy_cl _ (compOf y).isOpen (mem_connectedComponentIn hyD)
      have hcy : compOf y = compOf x := Opens.ext
        ((connectedComponentIn_eq (x := y) (y := w) hw_cy).trans
          (connectedComponentIn_eq (x := x) (y := w) hw_cx).symm)
      exact ((compOf x).isOpen.frontier_eq ▸ hyF).2 (hcy ▸ mem_connectedComponentIn hyD)
    have hyF_D : y ∈ frontier Dset := D.isOpen.frontier_eq.symm ▸
      (⟨closure_mono (connectedComponentIn_subset Dset x) hy_cl, hy_not_D⟩ :
        y ∈ closure Dset \ Dset)
    obtain ⟨e, φ, a, b', hey, ha, hb', hφ0, hLip, hWconn, hmem⟩ :=
      exists_chart_upper_cylinder hD hyF_D
    let W := e ⁻¹' normalCylinder a b'
    obtain ⟨u, huW, hu_cx⟩ := mem_closure_iff.1 hy_cl W
      ((isOpen_normalCylinder a b').preimage e.continuous)
      (by change e y ∈ normalCylinder a b'; rw [hey]; exact zero_mem_normalCylinder ha hb')
    have hW_sub : W ∩ Dset ⊆ SetLike.coe (compOf x) := by
      have hsub := hWconn.isPreconnected.subset_connectedComponentIn
        ⟨huW, connectedComponentIn_subset Dset x hu_cx⟩ inter_subset_right
      change W ∩ Dset ⊆ connectedComponentIn Dset x
      rw [connectedComponentIn_eq (x := x) (y := u) hu_cx]; exact hsub
    have hW_eq : W ∩ Dset = W ∩ SetLike.coe (compOf x) :=
      Subset.antisymm (subset_inter inter_subset_left hW_sub)
        (inter_subset_inter_right _ (connectedComponentIn_subset Dset x))
    rw [Set.isLipschitzDomainAtWith_iff]
    refine ⟨e, φ, a, b', hey, (Set.isLipschitzChartWith_iff _ L e φ a b').2
      ⟨ha, hb', hφ0, hLip, fun z hzC ↦ ?_⟩⟩
    have hzW : e.symm z ∈ W := by simpa [W] using hzC
    rw [← hmem z hzC]
    exact ⟨fun hzP ↦ ((Set.ext_iff.1 hW_eq (e.symm z)).2 ⟨hzW, hzP⟩).2,
      fun hzD ↦ ((Set.ext_iff.1 hW_eq (e.symm z)).1 ⟨hzW, hzD⟩).2⟩

end ConnectedComponents

section ConductorEnergyUpperBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma exists_vanishing_gradient_extension
    {Ω D : Opens (WithLp 2 (ℝ × E))} (hDΩ : D ≤ Ω) {L_D : ℝ≥0}
    (hD : (SetLike.coe D).IsLipschitzDomainWith L_D) (hbD : IsBounded (SetLike.coe D)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2, ∃ w : W1p volume Ω 2,
      W1p.gradient w =ᵐ[volume.restrict (SetLike.coe D)] 0 ∧
      ‖W1p.gradient (w - u)‖ ^ 2 ≤ C * ∫ x in SetLike.coe D, ‖W1p.gradient u x‖ ^ 2 := by
  classical
  have : FiniteDimensional ℝ (WithLp 2 (ℝ × E)) :=
    Module.Finite.equiv (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toLinearEquiv
  have : ProperSpace (WithLp 2 (ℝ × E)) := FiniteDimensional.proper ℝ (WithLp 2 (ℝ × E))
  obtain ⟨components, hunion, _, hdisj_cl, hcomp_props⟩ :=
    exists_finset_connected_components_of_isLipschitzDomainWith hD hbD
  have hP_le_D : ∀ P ∈ components, P ≤ D := fun P hP x hx ↦ by
    change x ∈ (SetLike.coe D : Set _); rw [hunion]; exact mem_biUnion hP hx
  have hP_fin : ∀ P ∈ components, IsFiniteMeasure (volume.restrict (SetLike.coe P)) := fun P hP ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact (hcomp_props P hP).2.2.1.measure_lt_top⟩
  choose CPW hCPW_nn hCPW using fun P : components ↦ by
    obtain ⟨hne, hconnP, hbP, hLipP⟩ := hcomp_props P.1 P.2
    exact W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith (p := 2)
      hLipP hbP hconnP.isPreconnected subset_rfl (P.1.isOpen.measure_pos volume hne).ne'
  choose Ext hExt using fun P : components ↦
    W1p.exists_extensionL_of_isLipschitzDomainWith (p := 2)
      (hcomp_props P.1 P.2).2.2.2 (hcomp_props P.1 P.2).2.2.1
  have hCut_ex : ∀ P : components, ∃ (χ : WithLp 2 (ℝ × E) → ℝ) (M : ℝ),
      ContDiff ℝ ∞ χ ∧ 0 ≤ M ∧ closure (SetLike.coe P.1) ⊆ interior (χ ⁻¹' {1}) ∧
      tsupport χ ⊆ (⋃ Q ∈ components.erase P.1, closure (SetLike.coe Q))ᶜ ∧
      (∀ x, |χ x| ≤ M) ∧ (∀ x, ‖∇ χ x‖ ≤ M) := fun P ↦ by
    have hK := isCompact_of_isClosed_isBounded isClosed_closure (hcomp_props P.1 P.2).2.2.1.closure
    let U : Set (WithLp 2 (ℝ × E)) := (⋃ Q ∈ components.erase P.1, closure (SetLike.coe Q))ᶜ
    have hKU : closure (SetLike.coe P.1) ⊆ U := fun x hxP hx_u ↦ by
      obtain ⟨Q, hQ_erase, hxQ⟩ := mem_iUnion₂.1 hx_u
      obtain ⟨hQP, hQ⟩ := Finset.mem_erase.1 hQ_erase
      exact disjoint_left.1 (hdisj_cl P.2 hQ hQP.symm) hxP hxQ
    obtain ⟨χ, M, hχ, -, hχ1, -, hχts, hM, hχM, hgM⟩ := hK.exists_contDiff_cutoff_with_bounds
      (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure).isOpen_compl hKU
    exact ⟨χ, M, hχ, hM, hχ1, hχts, hχM, hgM⟩
  choose χ Mχ hχ hMχ_nn hχ_one hχ_ts hχ_bd hg_bd using hCut_ex
  let wgt : components → ℝ := fun P ↦ (2 * Mχ P) ^ 2 * ‖Ext P‖ ^ 2 * (CPW P ^ 2 + 1)
  let C : ℝ := (components.card : ℝ) * (∑ P : components, wgt P) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ P : components, wgt P := Finset.sum_nonneg fun P _ ↦ by
      have := hMχ_nn P; positivity
    dsimp [C]; positivity
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  let vP : ∀ P : components, W1p volume P.1 2 :=
    fun P ↦ W1p.restrictL ((hP_le_D P.1 P.2).trans hDΩ) u
  let wP : ∀ P : components, W1p volume P.1 2 := fun P ↦
    have : IsFiniteMeasure (volume.restrict (SetLike.coe P.1)) := hP_fin P.1 P.2
    vP P - W1p.const (⨍ y in SetLike.coe P.1, W1p.value (vP P) y)
  let v₀ : components → W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 := fun P ↦ Ext P (wP P)
  let term : components → W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 := fun P ↦
    W1p.contDiffSMul (χ P) (hχ P) (hMχ_nn P) (fun x _ ↦ hχ_bd P x) (fun x _ ↦ hg_bd P x) (v₀ P)
  let z_top : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 := ∑ P : components, term P
  let z : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) z_top
  have hsum_grad : W1p.gradient z_top = ∑ P : components, W1p.gradient (term P) := by
    simp only [z_top, ← W1p.gradientL_apply, map_sum]
  have hwP_grad : ∀ Q : components, W1p.gradient (wP Q) = W1p.gradient (vP Q) := fun Q ↦ by
    have : IsFiniteMeasure (volume.restrict (SetLike.coe Q.1)) := hP_fin Q.1 Q.2
    dsimp [wP]; simp
  refine ⟨u - z, ?_, ?_⟩
  · have hcomp_zero : ∀ Q : components,
        W1p.gradient (u - z) =ᵐ[volume.restrict (SetLike.coe Q.1)] 0 := fun Q ↦ by
      have hz_res := (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) z_top).filter_mono
        (ae_mono (Measure.restrict_mono ((hP_le_D Q.1 Q.2).trans hDΩ) le_rfl))
      have hterm_Q :
          W1p.gradient (term Q) =ᵐ[volume.restrict (SetLike.coe Q.1)] W1p.gradient u := by
        have hg_mul := (W1p.gradient_contDiffSMul_ae (hχ Q) (hMχ_nn Q)
          (fun x _ ↦ hχ_bd Q x) (fun x _ ↦ hg_bd Q x) (v₀ Q)).filter_mono
          (ae_mono (Measure.restrict_mono (Set.subset_univ (SetLike.coe Q.1)) le_rfl))
        have hv₀_res : W1p.restrictL (le_top : Q.1 ≤ ⊤) (v₀ Q) = wP Q := by
          simpa only [v₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
            DFunLike.congr_fun (hExt Q).1 (wP Q)
        have hv₀_grad : W1p.gradient (v₀ Q) =ᵐ[volume.restrict (SetLike.coe Q.1)]
            W1p.gradient u := by
          have hg1 := (W1p.gradient_restrictL_ae (le_top : Q.1 ≤ ⊤) (v₀ Q)).symm
          rw [hv₀_res, hwP_grad] at hg1
          exact hg1.trans (W1p.gradient_restrictL_ae ((hP_le_D Q.1 Q.2).trans hDΩ) u)
        filter_upwards [hg_mul, hv₀_grad, ae_restrict_mem Q.1.isOpen.measurableSet] with
            x hx1 hx2 hxQ
        have hev : χ Q =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
          Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 (hχ_one Q (subset_closure hxQ)))
            fun _ hy ↦ hy
        have hgχ0 : ∇ (χ Q) x = 0 := by rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
        rw [hx1, hev.eq_of_nhds, hgχ0, one_smul, smul_zero, add_zero, hx2]
      have hterm_ne : ∀ P : components, P ≠ Q →
          W1p.gradient (term P) =ᵐ[volume.restrict (SetLike.coe Q.1)] 0 := fun P hPQ ↦ by
        have hg_mul := (W1p.gradient_contDiffSMul_ae (hχ P) (hMχ_nn P)
          (fun x _ ↦ hχ_bd P x) (fun x _ ↦ hg_bd P x) (v₀ P)).filter_mono
          (ae_mono (Measure.restrict_mono (Set.subset_univ (SetLike.coe Q.1)) le_rfl))
        filter_upwards [hg_mul, ae_restrict_mem Q.1.isOpen.measurableSet] with x hx1 hxQ
        have hx_not_ts : x ∉ tsupport (χ P) := fun hts ↦ hχ_ts P hts
          (mem_biUnion (Finset.mem_erase.2 ⟨fun h ↦ hPQ (Subtype.ext h.symm), Q.2⟩)
            (subset_closure hxQ))
        rw [hx1, image_eq_zero_of_notMem_tsupport hx_not_ts,
          gradient, fderiv_of_notMem_tsupport ℝ hx_not_ts, map_zero,
          zero_smul, smul_zero, add_zero, Pi.zero_apply]
      have hfin_ae := (Lp.coeFn_fun_finsetSum (Finset.univ : Finset components)
        (fun P ↦ W1p.gradient (term P))).filter_mono
        (ae_mono (Measure.restrict_mono (Set.subset_univ (SetLike.coe Q.1)) le_rfl))
      have hall_ne : ∀ᵐ x ∂volume.restrict (SetLike.coe Q.1),
          ∀ P ∈ (Finset.univ.erase Q : Finset components), W1p.gradient (term P) x = 0 :=
        (ae_ball_iff (Finset.countable_toSet _)).2 fun P hP ↦
          hterm_ne P (Finset.mem_erase.1 hP).1
      filter_upwards [(Lp.coeFn_sub (W1p.gradient u) (W1p.gradient z)).filter_mono
        (ae_mono (Measure.restrict_mono ((hP_le_D Q.1 Q.2).trans hDΩ) le_rfl)),
        hz_res, hfin_ae, hterm_Q, hall_ne] with x hsub hx1 hx2 hxQ hxne
      rw [gradient_sub_eq, hsub, Pi.sub_apply, hx1, hsum_grad, hx2, Finset.sum_eq_single Q
        (fun P _ hPQ ↦ hxne P (Finset.mem_erase.2 ⟨hPQ, Finset.mem_univ P⟩))
        (fun h ↦ (h (Finset.mem_univ Q)).elim), hxQ, sub_self, Pi.zero_apply]
    rw [Filter.EventuallyEq, ae_restrict_iff' D.isOpen.measurableSet]
    have hall_Q := ae_all_iff.2 fun Q ↦ (ae_restrict_iff' Q.1.isOpen.measurableSet).1 (hcomp_zero Q)
    filter_upwards [hall_Q] with x hx hxD
    change x ∈ (SetLike.coe D : Set _) at hxD; rw [hunion] at hxD
    obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.1 hxD; exact hx ⟨Q, hQ⟩ hxQ
  · have hgrad_wu : ‖W1p.gradient ((u - z) - u)‖ ^ 2 = ‖W1p.gradient z‖ ^ 2 := by
      have : (u - z) - u = -z := by abel
      rw [this, ← W1p.gradientL_apply, map_neg, W1p.gradientL_apply, norm_neg]
    have hz_le_top : ‖W1p.gradient z‖ ^ 2 ≤ ‖W1p.gradient z_top‖ ^ 2 := by
      have hcongr_Ω : ∫ x in SetLike.coe Ω, ‖W1p.gradient z x‖ ^ 2 =
          ∫ x in SetLike.coe Ω, ‖W1p.gradient z_top x‖ ^ 2 :=
        integral_congr_ae <| (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) z_top).mono
          fun _ hx ↦ congrArg (· ^ 2) (congrArg norm hx)
      have hint_top : Integrable (fun x ↦ ‖W1p.gradient z_top x‖ ^ 2) volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          (Lp.memLp (W1p.gradient z_top)).norm.integrable_sq
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        ← show ∫ x, ‖W1p.gradient z_top x‖ ^ 2 = ‖W1p.gradient z_top‖ ^ 2 by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            W1p.integral_norm_gradient_sq_eq_norm_gradient_sq z_top,
        hcongr_Ω]
      exact setIntegral_le_integral hint_top (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have htop_sum : ‖W1p.gradient z_top‖ ^ 2 ≤
        (components.card : ℝ) * ∑ P : components, ‖W1p.gradient (term P)‖ ^ 2 := by
      rw [hsum_grad]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset components)
        (fun _ ↦ (1 : ℝ)) (fun P ↦ ‖W1p.gradient (term P)‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, mul_one] at hcs
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs
    have hterm_bound : ∀ P : components, ‖W1p.gradient (term P)‖ ^ 2 ≤
        wgt P * ∫ x in SetLike.coe P.1, ‖W1p.gradient u x‖ ^ 2 := fun P ↦ by
      have : IsFiniteMeasure (volume.restrict (SetLike.coe P.1)) := hP_fin P.1 P.2
      have hMχP := hMχ_nn P
      have h1 : ‖W1p.gradient (term P)‖ ≤ 2 * Mχ P * ‖v₀ P‖ :=
        (W1p.norm_gradient_le (term P)).trans (W1p.norm_contDiffSMul_le
          (hχ P) hMχP (fun x _ ↦ hχ_bd P x) (fun x _ ↦ hg_bd P x) (v₀ P))
      have hval_norm : ‖W1p.value (wP P)‖ ≤ CPW P * ‖W1p.gradient (vP P)‖ := by
        have hae : (W1p.value (wP P) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[
            volume.restrict (SetLike.coe P.1)]
            fun x ↦ W1p.value (vP P) x - ⨍ y in SetLike.coe P.1, W1p.value (vP P) y := by
          filter_upwards [W1p.value_sub_ae (vP P)
              (W1p.const (⨍ y in SetLike.coe P.1, W1p.value (vP P) y)),
            Lp.coeFn_const 2 (volume.restrict (SetLike.coe P.1))
              (⨍ y in SetLike.coe P.1, W1p.value (vP P) y)] with x h1 h2
          rw [h1, Pi.sub_apply, W1p.value_const, h2, Function.const_apply]
        have hen : ‖W1p.value (wP P)‖ₑ ≤ ENNReal.ofReal (CPW P) * ‖W1p.gradient (vP P)‖ₑ := by
          rw [Lp.eNorm_def, eLpNorm_congr_ae hae]; exact hCPW P (vP P)
        have htoReal := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hen
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hCPW_nn P),
          Lp.eNorm_def, ← Lp.norm_def, Lp.eNorm_def, ← Lp.norm_def] at htoReal
      have hv_sq : ‖wP P‖ ^ 2 ≤ (CPW P ^ 2 + 1) * ‖W1p.gradient (vP P)‖ ^ 2 := by
        calc ‖wP P‖ ^ 2 = ‖W1p.value (wP P)‖ ^ 2 + ‖W1p.gradient (wP P)‖ ^ 2 :=
              W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
          _ ≤ (CPW P * ‖W1p.gradient (vP P)‖) ^ 2 + ‖W1p.gradient (vP P)‖ ^ 2 := by
              rw [hwP_grad]; exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hval_norm 2) _
          _ = (CPW P ^ 2 + 1) * ‖W1p.gradient (vP P)‖ ^ 2 := by ring
      have hvP_int : ‖W1p.gradient (vP P)‖ ^ 2 =
          ∫ x in SetLike.coe P.1, ‖W1p.gradient u x‖ ^ 2 := by
        rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
        exact integral_congr_ae <| (W1p.gradient_restrictL_ae ((hP_le_D P.1 P.2).trans hDΩ) u).mono
          fun _ hx ↦ by dsimp only [vP]; rw [hx]
      have hprod : ‖W1p.gradient (term P)‖ ≤ (2 * Mχ P * ‖Ext P‖) * ‖wP P‖ :=
        h1.trans ((mul_le_mul_of_nonneg_left ((Ext P).le_opNorm _) (by positivity)).trans_eq
          (by ring))
      calc ‖W1p.gradient (term P)‖ ^ 2
          ≤ ((2 * Mχ P * ‖Ext P‖) * ‖wP P‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hprod 2
        _ ≤ (2 * Mχ P) ^ 2 * ‖Ext P‖ ^ 2 * ((CPW P ^ 2 + 1) * ‖W1p.gradient (vP P)‖ ^ 2) := by
              have hnn : 0 ≤ (2 * Mχ P) ^ 2 * ‖Ext P‖ ^ 2 := by positivity
              have := mul_le_mul_of_nonneg_left hv_sq hnn
              linarith [show ((2 * Mχ P * ‖Ext P‖) * ‖wP P‖) ^ 2 =
                (2 * Mχ P) ^ 2 * ‖Ext P‖ ^ 2 * ‖wP P‖ ^ 2 by ring]
        _ = wgt P * ∫ x in SetLike.coe P.1, ‖W1p.gradient u x‖ ^ 2 := by
              dsimp [wgt]; rw [hvP_int]; ring
    have hsum_int_le : ∑ P : components, ‖W1p.gradient (term P)‖ ^ 2 ≤
        (∑ P : components, wgt P) * ∫ x in SetLike.coe D, ‖W1p.gradient u x‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun P _ ↦ (hterm_bound P).trans ?_
      have := hMχ_nn P
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
        ((Lp.memLp (W1p.gradient u)).norm.integrable_sq.mono_measure
          (Measure.restrict_mono hDΩ le_rfl))
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall (hP_le_D P.1 P.2)))
        (by dsimp [wgt]; positivity)
    have hint_D_nn : 0 ≤ ∫ x in SetLike.coe D, ‖W1p.gradient u x‖ ^ 2 :=
      setIntegral_nonneg D.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
    rw [hgrad_wu]
    exact hz_le_top.trans (htop_sum.trans
      ((mul_le_mul_of_nonneg_left hsum_int_le (Nat.cast_nonneg _)).trans (by dsimp [C]; nlinarith)))

private lemma conductor_orth_pythagoras
    {Ω : Opens (WithLp 2 (ℝ × E))} (D : Opens (WithLp 2 (ℝ × E))) (hDΩ : D ≤ Ω)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (u uD w : W1p volume Ω 2)
    (hwD : W1p.gradient w =ᵐ[volume.restrict (SetLike.coe D)] 0)
    (hform : ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient u x, W1p.gradient (w - uD) x⟫_ℝ =
      ∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ⟪W1p.gradient uD x, W1p.gradient (w - uD) x⟫_ℝ)
    (hdiffD : W1p.gradient (w - uD) =ᵐ[volume.restrict (SetLike.coe D)] 0) :
    (∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ‖W1p.gradient u x - W1p.gradient uD x‖ ^ 2) +
      (∫ x in SetLike.coe D, σ x * ‖W1p.gradient u x‖ ^ 2) ≤
      Mσ * ‖W1p.gradient (w - u)‖ ^ 2 := by
  have hσS := hσ.mono (sdiff_subset : SetLike.coe Ω \ SetLike.coe D ⊆ SetLike.coe Ω)
  have horth_S : ∫ x in SetLike.coe Ω \ SetLike.coe D,
      σ x * ⟪W1p.gradient u x - W1p.gradient uD x,
        W1p.gradient uD x - W1p.gradient w x⟫_ℝ = 0 := by
    have hD_zero :
        ∫ x in SetLike.coe D, σ x * ⟪W1p.gradient u x, W1p.gradient (w - uD) x⟫_ℝ = 0 :=
      integral_eq_zero_of_ae <| hdiffD.mono fun _ hx ↦ by
        simp only [hx, Pi.zero_apply, inner_zero_right, mul_zero]
    have hintΩ := integrable_mul_inner hσ (W1p.gradient u) (W1p.gradient (w - uD)) subset_rfl
    have hsplit := setIntegral_union
      (disjoint_sdiff_left : Disjoint (SetLike.coe Ω \ SetLike.coe D) (SetLike.coe D))
      D.isOpen.measurableSet (hintΩ.mono_set sdiff_subset) (hintΩ.mono_set hDΩ)
    rw [sdiff_union_of_subset hDΩ, hD_zero, add_zero] at hsplit
    have heq_int : ∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ⟪W1p.gradient u x - W1p.gradient uD x, W1p.gradient uD x - W1p.gradient w x⟫_ℝ =
        -((∫ x in SetLike.coe Ω \ SetLike.coe D,
            σ x * ⟪W1p.gradient u x, W1p.gradient (w - uD) x⟫_ℝ) -
          (∫ x in SetLike.coe Ω \ SetLike.coe D,
            σ x * ⟪W1p.gradient uD x, W1p.gradient (w - uD) x⟫_ℝ)) := by
      rw [← integral_sub (hintΩ.mono_set sdiff_subset)
        ((integrable_mul_inner hσ (W1p.gradient uD) (W1p.gradient (w - uD)) subset_rfl).mono_set
          sdiff_subset), ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
        (Lp.coeFn_sub (W1p.gradient w) (W1p.gradient uD))] with x hsub
      rw [gradient_sub_eq, hsub, Pi.sub_apply, inner_sub_left,
        inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right]; ring
    rw [heq_int, hsplit.symm.trans hform, sub_self, neg_zero]
  have hae1 : Integrable (fun x ↦ σ x * ‖W1p.gradient u x - W1p.gradient uD x‖ ^ 2)
      (volume.restrict (SetLike.coe Ω \ SetLike.coe D)) :=
    (integrable_mul_norm_sq hσS (W1p.gradient (u - uD)) sdiff_subset).congr <| by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
        (Lp.coeFn_sub (W1p.gradient u) (W1p.gradient uD))] with x hx
      rw [gradient_sub_eq, hx, Pi.sub_apply]
  have hae2 : Integrable (fun x ↦ σ x * ‖W1p.gradient uD x - W1p.gradient w x‖ ^ 2)
      (volume.restrict (SetLike.coe Ω \ SetLike.coe D)) :=
    (integrable_mul_norm_sq hσS (W1p.gradient (uD - w)) sdiff_subset).congr <| by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
        (Lp.coeFn_sub (W1p.gradient uD) (W1p.gradient w))] with x hx
      rw [gradient_sub_eq, hx, Pi.sub_apply]
  have hcross_int : Integrable (fun x ↦ 2 * (σ x * ⟪W1p.gradient u x - W1p.gradient uD x,
      W1p.gradient uD x - W1p.gradient w x⟫_ℝ))
      (volume.restrict (SetLike.coe Ω \ SetLike.coe D)) :=
    ((integrable_mul_inner hσS (W1p.gradient (u - uD))
      (W1p.gradient (uD - w)) sdiff_subset).const_mul 2).congr <| by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
          (Lp.coeFn_sub (W1p.gradient u) (W1p.gradient uD)),
        ae_restrict_of_ae_restrict_of_subset sdiff_subset
          (Lp.coeFn_sub (W1p.gradient uD) (W1p.gradient w))] with x h1 h2
      rw [gradient_sub_eq, gradient_sub_eq, h1, h2, Pi.sub_apply, Pi.sub_apply]
  have hpyth : ∫ x in SetLike.coe Ω \ SetLike.coe D,
      σ x * ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 =
      (∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ‖W1p.gradient u x - W1p.gradient uD x‖ ^ 2) +
        (∫ x in SetLike.coe Ω \ SetLike.coe D,
          σ x * ‖W1p.gradient uD x - W1p.gradient w x‖ ^ 2) := by
    have hae_sum : ∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 =
        ∫ x in SetLike.coe Ω \ SetLike.coe D,
          (σ x * ‖W1p.gradient u x - W1p.gradient uD x‖ ^ 2 +
            σ x * ‖W1p.gradient uD x - W1p.gradient w x‖ ^ 2) +
          2 * (σ x * ⟪W1p.gradient u x - W1p.gradient uD x,
            W1p.gradient uD x - W1p.gradient w x⟫_ℝ) :=
      integral_congr_ae <| Eventually.of_forall fun x ↦ by
        have hv : W1p.gradient u x - W1p.gradient w x =
            (W1p.gradient u x - W1p.gradient uD x) + (W1p.gradient uD x - W1p.gradient w x) := by
          abel
        dsimp only; rw [hv, norm_add_sq_real]; ring
    have hadd1 : ∫ x in SetLike.coe Ω \ SetLike.coe D,
        ((σ x * ‖W1p.gradient u x - W1p.gradient uD x‖ ^ 2 +
            σ x * ‖W1p.gradient uD x - W1p.gradient w x‖ ^ 2) +
          2 * (σ x * ⟪W1p.gradient u x - W1p.gradient uD x,
            W1p.gradient uD x - W1p.gradient w x⟫_ℝ)) =
        (∫ x in SetLike.coe Ω \ SetLike.coe D,
          (σ x * ‖W1p.gradient u x - W1p.gradient uD x‖ ^ 2 +
            σ x * ‖W1p.gradient uD x - W1p.gradient w x‖ ^ 2)) +
          ∫ x in SetLike.coe Ω \ SetLike.coe D,
            2 * (σ x * ⟪W1p.gradient u x - W1p.gradient uD x,
              W1p.gradient uD x - W1p.gradient w x⟫_ℝ) :=
      integral_add (hae1.add hae2) hcross_int
    have hadd2 : ∫ x in SetLike.coe Ω \ SetLike.coe D,
        (σ x * ‖W1p.gradient u x - W1p.gradient uD x‖ ^ 2 +
          σ x * ‖W1p.gradient uD x - W1p.gradient w x‖ ^ 2) =
        (∫ x in SetLike.coe Ω \ SetLike.coe D,
          σ x * ‖W1p.gradient u x - W1p.gradient uD x‖ ^ 2) +
          ∫ x in SetLike.coe Ω \ SetLike.coe D,
            σ x * ‖W1p.gradient uD x - W1p.gradient w x‖ ^ 2 :=
      integral_add hae1 hae2
    rw [hae_sum, hadd1, hadd2, integral_const_mul, horth_S, mul_zero, add_zero]
  have hD_eq : ∫ x in SetLike.coe D, σ x * ‖W1p.gradient u x‖ ^ 2 =
      ∫ x in SetLike.coe D, σ x * ‖W1p.gradient w x - W1p.gradient u x‖ ^ 2 :=
    integral_congr_ae <| hwD.mono fun _ hx ↦ by
      dsimp only; rw [hx, Pi.zero_apply, zero_sub, norm_neg]
  have hS_eq : ∫ x in SetLike.coe Ω \ SetLike.coe D,
      σ x * ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 =
      ∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ‖W1p.gradient w x - W1p.gradient u x‖ ^ 2 :=
    integral_congr_ae <| Eventually.of_forall fun _ ↦ by dsimp only; rw [norm_sub_rev]
  have hint_Ω := integrable_mul_norm_sq hσ (W1p.gradient (w - u)) subset_rfl
  have hcongr_Ω : (∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ‖W1p.gradient w x - W1p.gradient u x‖ ^ 2) +
      (∫ x in SetLike.coe D, σ x * ‖W1p.gradient w x - W1p.gradient u x‖ ^ 2) =
      ∫ x in SetLike.coe Ω, σ x * ‖W1p.gradient (w - u) x‖ ^ 2 := by
    rw [setIntegral_gradient_sub_norm_sq sdiff_subset, setIntegral_gradient_sub_norm_sq hDΩ,
      ← setIntegral_union disjoint_sdiff_left D.isOpen.measurableSet
        (hint_Ω.mono_set sdiff_subset) (hint_Ω.mono_set hDΩ), sdiff_union_of_subset hDΩ]
  have hM_bound : ∫ x in SetLike.coe Ω, σ x * ‖W1p.gradient (w - u) x‖ ^ 2 ≤
      Mσ * ‖W1p.gradient (w - u)‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact setIntegral_elliptic_le_mul subset_rfl hσ (w - u)
  have hnn2 := setIntegral_elliptic_nonneg hσS
    (fun x ↦ ‖W1p.gradient uD x - W1p.gradient w x‖ ^ 2) fun _ ↦ sq_nonneg _
  linarith

private lemma conductor_weak_form_vanishing
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hDΩ : D ≤ Ω)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (f : l2MeanZeroSubmodule Γ) (w : W1p volume Ω 2)
    (hwD : W1p.gradient w =ᵐ[volume.restrict (SetLike.coe D)] 0) :
    (∫ x in SetLike.coe Ω,
        σ x * ⟪W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x,
          W1p.gradient (w -
            (conductorPotentialMap hΩ hb hconn hpatch D hDΩ (hσ.mono sdiff_subset) f).1) x⟫_ℝ =
      ∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ⟪W1p.gradient
            (conductorPotentialMap hΩ hb hconn hpatch D hDΩ (hσ.mono sdiff_subset) f).1 x,
          W1p.gradient (w -
            (conductorPotentialMap hΩ hb hconn hpatch D hDΩ (hσ.mono sdiff_subset) f).1) x⟫_ℝ) ∧
    W1p.gradient (w -
      (conductorPotentialMap hΩ hb hconn hpatch D hDΩ (hσ.mono sdiff_subset) f).1) =ᵐ[
      volume.restrict (SetLike.coe D)] 0 := by
  have : IsFiniteMeasure (volume.restrict (SetLike.coe Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  let u := potentialMap hΩ hb hconn hpatch hσ f
  let uD := conductorPotentialMap hΩ hb hconn hpatch D hDΩ (hσ.mono sdiff_subset) f
  let μΓ := boundaryPatchMeasure Γ
  have hμΓ_pos : 0 < μΓ.real univ :=
    ENNReal.toReal_pos (hpatch.boundaryPatchMeasure_pos hΩ).ne' (measure_ne_top μΓ univ)
  let c : ℝ := (μΓ.real univ)⁻¹ *
    ∫ x, (patchTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet w :
      WithLp 2 (ℝ × E) → ℝ) x ∂μΓ
  let wc : W1p volume Ω 2 := W1p.const c
  let w0 : W1p volume Ω 2 := w - wc
  have hgrad_w0 : W1p.gradient w0 = W1p.gradient w := by
    dsimp only [w0, wc]; rw [gradient_sub_eq, W1p.gradient_const, sub_zero]
  have hw0_mem :
      w0 ∈ h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hDΩ := by
    rw [mem_h1ConductorSubmodule_iff]; refine ⟨?_, ?_⟩
    · rw [← mem_l2MeanZeroSubmodule_iff, mem_l2MeanZeroSubmodule_iff_integral_eq_zero]
      have hwc_val : (W1p.value wc : WithLp 2 (ℝ × E) → ℝ) =ᵐ[
          volume.restrict (SetLike.coe Ω)] fun _ ↦ c :=
        (by dsimp only [wc]; rw [W1p.value_const] :
          (W1p.value wc : WithLp 2 (ℝ × E) → ℝ) = Lp.const 2 _ c) ▸ Lp.coeFn_const 2 _ c
      have htr_const : patchTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet wc =
          Lp.const 2 μΓ c :=
        Lp.ext <| (patchTraceL_ae_eq_of_continuousOn hΩ hb hpatch.subset_frontier
          hpatch.measurableSet (continuousOn_const (c := c)) hwc_val).trans
          (Lp.coeFn_const 2 μΓ c).symm
      have htr_sub : (patchTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet w0 :
          WithLp 2 (ℝ × E) → ℝ) =ᵐ[μΓ]
          fun x ↦ (patchTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet w :
            WithLp 2 (ℝ × E) → ℝ) x - c := by
        rw [(map_sub (patchTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet) w wc).trans
          (congrArg (patchTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet w - ·)
            htr_const)]
        filter_upwards [Lp.coeFn_sub
          (patchTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet w) (Lp.const 2 μΓ c),
          Lp.coeFn_const 2 μΓ c] with x h1 h2
        rw [h1, Pi.sub_apply, h2, Function.const_apply]
      rw [integral_congr_ae htr_sub, integral_sub
        ((Lp.memLp _).integrable one_le_two) (integrable_const c), integral_const, smul_eq_mul]
      dsimp [c]; rw [← mul_assoc, mul_inv_cancel₀ hμΓ_pos.ne', one_mul, sub_self]
    · rw [Lp.eq_zero_iff_ae_eq_zero]
      exact (W1p.gradient_restrictL_ae hDΩ w0).trans <| by rw [hgrad_w0]; exact hwD
  let diff : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hDΩ :=
    ⟨w0, hw0_mem⟩ - uD
  let diff₀ : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet ⊥ bot_le :=
    ⟨diff.1, conductorPotential_mem_smaller hΩ hb hpatch bot_le hDΩ diff⟩
  have hweak_u : ∫ x in SetLike.coe Ω \ SetLike.coe (⊥ : Opens _),
      σ x * ⟪W1p.gradient u.1 x, W1p.gradient diff.1 x⟫_ℝ =
      ⟪f, meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet
        ⊥ bot_le diff₀⟫_ℝ := by
    have hu0 : (conductorPotentialMap hΩ hb hconn hpatch ⊥ bot_le
        (hσ.mono sdiff_subset) f).1 = u.1 :=
      congrArg Subtype.val (DFunLike.congr_fun (potentialMap_def hΩ hb hconn hpatch hσ) f).symm
    exact (congrArg (fun p ↦ ∫ x in SetLike.coe Ω \ SetLike.coe (⊥ : Opens _),
      σ x * ⟪W1p.gradient p x, W1p.gradient diff.1 x⟫_ℝ) hu0.symm).trans
      ((conductivityFormL_apply hΩ hb hpatch.subset_frontier hpatch.measurableSet
        ⊥ bot_le (hσ.mono sdiff_subset).memLp_top
        (conductorPotentialMap hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset) f)
        diff₀).symm.trans
        (conductivityFormL_conductorPotentialMap_eq
          hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset) f diff₀))
  have hweak_uD : ∫ x in SetLike.coe Ω \ SetLike.coe D,
      σ x * ⟪W1p.gradient uD.1 x, W1p.gradient diff.1 x⟫_ℝ =
      ⟪f, meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hDΩ diff⟫_ℝ :=
    (conductivityFormL_apply hΩ hb hpatch.subset_frontier hpatch.measurableSet
      D hDΩ (hσ.mono sdiff_subset).memLp_top uD diff).symm.trans
      (conductivityFormL_conductorPotentialMap_eq
        hΩ hb hconn hpatch D hDΩ (hσ.mono sdiff_subset) f diff)
  have htr_coe : (meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet
      ⊥ bot_le diff₀ : Lp ℝ 2 (boundaryPatchMeasure Γ)) =
      (meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hDΩ diff :
        Lp ℝ 2 (boundaryPatchMeasure Γ)) :=
    (coe_meanZeroConductorTraceL_apply hΩ hb hpatch.subset_frontier hpatch.measurableSet
        ⊥ bot_le diff₀).trans
      (coe_meanZeroConductorTraceL_apply hΩ hb hpatch.subset_frontier hpatch.measurableSet
        D hDΩ diff).symm
  have hgrad_diff : W1p.gradient diff.1 = W1p.gradient (w - uD.1) :=
    (gradient_sub_eq w0 uD.1).trans
      ((congrArg (· - W1p.gradient uD.1) hgrad_w0).trans (gradient_sub_eq w uD.1).symm)
  have hbase : ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient u.1 x, W1p.gradient diff.1 x⟫_ℝ =
      ∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ⟪W1p.gradient uD.1 x, W1p.gradient diff.1 x⟫_ℝ :=
    (setIntegral_sdiff_bot_eq Ω _).trans
      (hweak_u.trans ((l2MeanZero_inner_eq_of_coe_eq f _ _ htr_coe).trans hweak_uD.symm))
  have hfun : (W1p.gradient (w - uD.1) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =
      (W1p.gradient diff.1 : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) :=
    congrArg
      (fun g : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe Ω)) ↦
        (g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)))
      hgrad_diff.symm
  have hae_fun : (W1p.gradient (w - uD.1) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[
      volume.restrict (SetLike.coe D)]
      (W1p.gradient diff.1 : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) :=
    Eventually.of_forall fun x ↦ congrFun hfun x
  exact ⟨(congrArg
      (fun g : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe Ω)) ↦
        ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient u.1 x, g x⟫_ℝ)
      hgrad_diff.symm).trans (hbase.trans (congrArg
        (fun g : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe Ω)) ↦
          ∫ x in SetLike.coe Ω \ SetLike.coe D, σ x * ⟪W1p.gradient uD.1 x, g x⟫_ℝ)
        hgrad_diff)),
    hae_fun.trans (gradient_ae_eq_zero_of_mem_h1ConductorSubmodule diff)⟩

/-- **Upper Dirichlet-energy bound for a perfectly conducting Lipschitz inclusion**: if
`D \subseteq \Omega` is a Lipschitz open set and `\sigma` is uniformly elliptic on `\Omega`, there
exists `K > 0` (independent of `\Gamma` and `f`) such that
`\langle (\Lambda(\sigma) - \Lambda_D(\sigma)) f, f \rangle \le K \int_D \|\nabla u_f\|^2`
for all `f \in L_\diamond^2(\Gamma)`. -/
theorem exists_const_neumannToDirichlet_sub_localNeumannToDirichlet_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hDΩ : D ≤ Ω) {L_D : ℝ≥0}
    (hD : (SetLike.coe D).IsLipschitzDomainWith L_D)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ) :
    ∃ K > 0, ∀ f : l2MeanZeroSubmodule Γ,
      ⟪(neumannToDirichlet hΩ hb hconn hpatch hσ -
          localNeumannToDirichlet hΩ hb hconn hpatch D hDΩ (hσ.mono sdiff_subset)) f, f⟫_ℝ ≤
        K * ∫ x in SetLike.coe D,
          ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2 := by
  let hσD := hσ.mono (sdiff_subset : SetLike.coe Ω \ SetLike.coe D ⊆ SetLike.coe Ω)
  change ∃ K > 0, ∀ f : l2MeanZeroSubmodule Γ,
    ⟪(neumannToDirichlet hΩ hb hconn hpatch hσ -
        localNeumannToDirichlet hΩ hb hconn hpatch D hDΩ hσD) f, f⟫_ℝ ≤
      K * ∫ x in SetLike.coe D,
        ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2
  obtain ⟨C, hC_pos, hExt⟩ := exists_vanishing_gradient_extension hDΩ hD (hb.subset hDΩ)
  have hσ_bd := elliptic_bounds hσ
  have hMσ_nn : 0 ≤ Mσ := hσ_bd.1.le.trans hσ_bd.2.1
  refine ⟨Mσ * C + 1, by positivity, fun f ↦ ?_⟩
  set u := (potentialMap hΩ hb hconn hpatch hσ f).1
  set uD := (conductorPotentialMap hΩ hb hconn hpatch D hDΩ hσD f).1
  obtain ⟨w, hwD, hw_est⟩ := hExt u
  obtain ⟨hform, hdiffD⟩ := conductor_weak_form_vanishing hΩ hb hconn hpatch D hDΩ hσ f w hwD
  have hid := neumannToDirichlet_sub_localNeumannToDirichlet_inner_self_eq
    hΩ hb hconn hpatch D hDΩ hσ hσD f
  change ⟪(neumannToDirichlet hΩ hb hconn hpatch hσ -
      localNeumannToDirichlet hΩ hb hconn hpatch D hDΩ hσD) f, f⟫_ℝ =
    (∫ x in SetLike.coe Ω \ SetLike.coe D, σ x * ‖W1p.gradient u x - W1p.gradient uD x‖ ^ 2) +
    (∫ x in SetLike.coe D, σ x * ‖W1p.gradient u x‖ ^ 2) +
    ∫ x in SetLike.coe Ω \ SetLike.coe D, (σ x - σ x) * ‖W1p.gradient uD x‖ ^ 2 at hid
  have hzero3 : ∫ x in SetLike.coe Ω \ SetLike.coe D,
      (σ x - σ x) * ‖W1p.gradient uD x‖ ^ 2 = 0 :=
    integral_eq_zero_of_ae
      (Eventually.of_forall fun _ ↦ by simp only [sub_self, zero_mul, Pi.zero_apply])
  have horth := conductor_orth_pythagoras D hDΩ hσ u uD w hwD hform hdiffD
  have hint_nn : 0 ≤ ∫ x in SetLike.coe D, ‖W1p.gradient u x‖ ^ 2 :=
    setIntegral_nonneg D.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  have hid0 : ⟪(neumannToDirichlet hΩ hb hconn hpatch hσ -
      localNeumannToDirichlet hΩ hb hconn hpatch D hDΩ hσD) f, f⟫_ℝ =
      (∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ‖W1p.gradient u x - W1p.gradient uD x‖ ^ 2) +
      ∫ x in SetLike.coe D, σ x * ‖W1p.gradient u x‖ ^ 2 :=
    hid.trans ((congrArg (_ + ·) hzero3).trans (add_zero _))
  clear_value u uD hσD
  exact (hid0.trans_le horth).trans
    ((mul_le_mul_of_nonneg_left hw_est hMσ_nn).trans (by nlinarith))

end ConductorEnergyUpperBound

end PaperLib.ImpedanceTomography
end
