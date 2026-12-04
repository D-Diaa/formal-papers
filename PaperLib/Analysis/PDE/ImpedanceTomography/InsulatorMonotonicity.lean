/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ImpedanceTomography.Monotonicity

import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov

/-!
# Perfectly Insulating Subdomains: Monotonicity, Thomson Bounds, and Exterior Energy Bounds

This module develops under standard Lean axioms the variational quadratic identities, Loewner
monotonicity laws, complementary Thomson upper bounds, exterior Dirichlet-energy estimates, and
planar benchmarks for perfectly insulating subdomains `U \subseteq \Omega` of bounded Lipschitz
domains `\Omega \subset \mathbb{R} \times E`:

1. **Perfectly insulating subdomains (`U \subseteq \Omega`)**:
   `PaperLib.ImpedanceTomography.IsOpenBoundaryPatch.of_disjoint_closure_diff`,
   `PaperLib.ImpedanceTomography.neumannToDirichlet_subdomain_sub_inner_self_eq`,
   `PaperLib.ImpedanceTomography.neumannToDirichlet_le_subdomain_of_le`,
   `PaperLib.ImpedanceTomography.neumannToDirichlet_subdomain_sub_same_domain_inner_self_le`, and
   `PaperLib.ImpedanceTomography.exists_const_neumannToDirichlet_subdomain_sub_le`.
2. **Planar benchmark on `TauCeti.unitSquareOpens`**:
   `PaperLib.ImpedanceTomography.exists_monotonicity_and_energy_bounds_unitSquareOpens`.

## Main declarations

* `PaperLib.ImpedanceTomography.IsOpenBoundaryPatch.of_disjoint_closure_diff`,
  `PaperLib.ImpedanceTomography.neumannToDirichlet_subdomain_sub_inner_self_eq`,
  `PaperLib.ImpedanceTomography.neumannToDirichlet_le_subdomain_of_le`,
  `PaperLib.ImpedanceTomography.neumannToDirichlet_subdomain_sub_same_domain_inner_self_le`,
  `PaperLib.ImpedanceTomography.exists_const_neumannToDirichlet_subdomain_sub_le`.
* `PaperLib.ImpedanceTomography.exists_monotonicity_and_energy_bounds_unitSquareOpens`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TopologicalSpace
open Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace PaperLib.ImpedanceTomography

section Helpers

private lemma real_cancel_sq_div {σ₀ Mσ r lhs rhs : ℝ} (hσ₀ : 0 < σ₀) (hv : 0 < r)
    (h : (σ₀ * r) ^ 2 ≤ Mσ ^ 2 * lhs * (r * rhs)) : r ≤ (Mσ ^ 2 / σ₀ ^ 2) * rhs * lhs := by
  have h1 : (σ₀ ^ 2 * r) * r ≤ (Mσ ^ 2 * rhs * lhs) * r := by nlinarith
  have h2 := le_of_mul_le_mul_right h1 hv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hσ₀)]; linarith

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

private lemma integrable_norm_gradient_sq {Ω : Opens (WithLp 2 (ℝ × E))} (u : W1p volume Ω 2) :
    Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2) (volume.restrict (SetLike.coe Ω)) :=
  (Lp.memLp (W1p.gradient u)).norm.integrable_sq

private lemma setIntegral_elliptic_le_mul {Ω : Opens (WithLp 2 (ℝ × E))}
    {S : Set (WithLp 2 (ℝ × E))} (hS : S ⊆ SetLike.coe Ω)
    {w : WithLp 2 (ℝ × E) → ℝ} {w₀ Mw : ℝ} (hw : IsEllipticConductivityOn S w w₀ Mw)
    (u : W1p volume Ω 2) :
    ∫ x in S, w x * ‖W1p.gradient u x‖ ^ 2 ≤ Mw * ∫ x in S, ‖W1p.gradient u x‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_mul_norm_sq hw (W1p.gradient u) hS)
    (((integrable_norm_gradient_sq u).mono_measure
      (Measure.restrict_mono hS le_rfl)).const_mul Mw) ?_
  filter_upwards [(elliptic_bounds hw).2.2.2] with x hx
  exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)

private lemma gradient_sub_eq {Ω : Opens (WithLp 2 (ℝ × E))} (u v : W1p volume Ω 2) :
    W1p.gradient (u - v) = W1p.gradient u - W1p.gradient v := by
  rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]

private lemma subdomain_energy_algebra {Ω : Opens (WithLp 2 (ℝ × E))}
    {S₁ S₂ : Set (WithLp 2 (ℝ × E))} (hS₂₁ : S₂ ⊆ S₁) (hS₁ : S₁ ⊆ SetLike.coe Ω)
    (hS₂m : MeasurableSet S₂) {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn S₁ σ σ₀ Mσ) (hτ : IsEllipticConductivityOn S₂ τ τ₀ Mτ)
    (G₁ G₂ : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe Ω))) (E₁ E₂ : ℝ)
    (hE₁ : E₁ = ∫ x in S₁, σ x * ‖G₁ x‖ ^ 2) (hE₂ : E₂ = ∫ x in S₂, τ x * ‖G₂ x‖ ^ 2)
    (hC : ∫ x in S₂, τ x * ⟪G₂ x, G₁ x⟫_ℝ = E₁) :
    E₂ - E₁ = (∫ x in S₂, τ x * ‖G₂ x - G₁ x‖ ^ 2) +
      (∫ x in S₁ \ S₂, σ x * ‖G₁ x‖ ^ 2) + ∫ x in S₂, (σ x - τ x) * ‖G₁ x‖ ^ 2 := by
  have hS₂Ω := hS₂₁.trans hS₁
  have hint_S₁ := integrable_mul_norm_sq hσ G₁ hS₁; have hint₁σ := hint_S₁.mono_set hS₂₁
  have hint₁τ := integrable_mul_norm_sq hτ G₁ hS₂Ω; have hint₂τ := integrable_mul_norm_sq hτ G₂ hS₂Ω
  have hint_cross := (integrable_mul_inner hτ G₂ G₁ hS₂Ω).const_mul 2
  have hsplit₁ := setIntegral_union (disjoint_sdiff_left : Disjoint (S₁ \ S₂) S₂) hS₂m
    (hint_S₁.mono_set sdiff_subset) hint₁σ
  rw [sdiff_union_of_subset hS₂₁, add_comm] at hsplit₁
  have hexpand : ∫ x in S₂, τ x * ‖G₂ x - G₁ x‖ ^ 2 =
      (∫ x in S₂, τ x * ‖G₂ x‖ ^ 2) - 2 * E₁ + ∫ x in S₂, τ x * ‖G₁ x‖ ^ 2 := by
    have hae : ∫ x in S₂, τ x * ‖G₂ x - G₁ x‖ ^ 2 =
        ∫ x in S₂, ((τ x * ‖G₂ x‖ ^ 2 - 2 * (τ x * ⟪G₂ x, G₁ x⟫_ℝ)) + τ x * ‖G₁ x‖ ^ 2) :=
      integral_congr_ae <| Eventually.of_forall fun _ ↦ by
        dsimp only; rw [norm_sub_sq_real]; ring
    have hadd : ∫ x in S₂,
        ((τ x * ‖G₂ x‖ ^ 2 - 2 * (τ x * ⟪G₂ x, G₁ x⟫_ℝ)) + τ x * ‖G₁ x‖ ^ 2) =
        (∫ x in S₂, (τ x * ‖G₂ x‖ ^ 2 - 2 * (τ x * ⟪G₂ x, G₁ x⟫_ℝ))) +
          ∫ x in S₂, τ x * ‖G₁ x‖ ^ 2 :=
      integral_add (hint₂τ.sub hint_cross) hint₁τ
    have hsub : ∫ x in S₂, (τ x * ‖G₂ x‖ ^ 2 - 2 * (τ x * ⟪G₂ x, G₁ x⟫_ℝ)) =
        (∫ x in S₂, τ x * ‖G₂ x‖ ^ 2) - ∫ x in S₂, 2 * (τ x * ⟪G₂ x, G₁ x⟫_ℝ) :=
      integral_sub hint₂τ hint_cross
    rw [hae, hadd, hsub, integral_const_mul, hC]
  have hdiff_στ : ∫ x in S₂, (σ x - τ x) * ‖G₁ x‖ ^ 2 =
      (∫ x in S₂, σ x * ‖G₁ x‖ ^ 2) - ∫ x in S₂, τ x * ‖G₁ x‖ ^ 2 := by
    rw [← integral_sub hint₁σ hint₁τ]
    exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by ring
  linarith

private lemma setIntegral_sdiff_bot_eq {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} (Ω : Opens α) (g : α → ℝ) :
    ∫ x in SetLike.coe Ω, g x ∂μ =
      ∫ x in SetLike.coe Ω \ SetLike.coe (⊥ : Opens α), g x ∂μ := by
  simp only [Opens.coe_bot, sdiff_empty]

end Helpers

/-! ### 1. Perfectly insulating subdomains: quadratic identities, Thomson & exterior bounds -/

section InsulatorMonotonicity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Open boundary patch preservation on subdomains**: if `U \le \Omega` is an open subdomain and
`\Gamma` is an open boundary patch of `\Omega` disjoint from `\overline{\Omega \setminus U}`,
then `\Gamma` is also an open boundary patch of `U`. -/
theorem IsOpenBoundaryPatch.of_disjoint_closure_diff
    {Ω U : Opens (WithLp 2 (ℝ × E))} {Γ : Set (WithLp 2 (ℝ × E))}
    (hUΩ : U ≤ Ω) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (hdisj : Disjoint Γ (closure (SetLike.coe Ω \ SetLike.coe U))) :
    IsOpenBoundaryPatch (SetLike.coe U) Γ := by
  obtain ⟨hΓF, hΓne, W, hWo, hΓW⟩ := (isOpenBoundaryPatch_iff _ _).1 hpatch
  have hΓU := subset_frontier_of_disjoint_closure_diff hUΩ hΓF hdisj
  rw [isOpenBoundaryPatch_iff]
  refine ⟨hΓU, hΓne, W ∩ (closure (SetLike.coe Ω \ SetLike.coe U))ᶜ,
    hWo.inter isClosed_closure.isOpen_compl, ?_⟩
  ext x; simp only [mem_inter_iff, mem_compl_iff]
  refine ⟨fun hx ↦ ⟨hΓU hx, (hΓW ▸ hx).2, disjoint_left.1 hdisj hx⟩, ?_⟩
  rintro ⟨hxFU, hxW, hxnotcl⟩; rw [hΓW]; refine ⟨?_, hxW⟩
  rw [U.isOpen.frontier_eq, Set.mem_sdiff] at hxFU; rw [Ω.isOpen.frontier_eq, Set.mem_sdiff]
  exact ⟨closure_mono hUΩ hxFU.1, fun hxΩ ↦ hxnotcl (subset_closure ⟨hxΩ, hxFU.2⟩)⟩

private lemma restrictL_mem_subdomain_conductor
    {Ω U : Opens (WithLp 2 (ℝ × E))} {L L_U : ℝ≥0}
    {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (hUΩ : U ≤ Ω) (hU : (SetLike.coe U).IsLipschitzDomainWith L_U)
    (hbU : IsBounded (SetLike.coe U)) (hpatchU : IsOpenBoundaryPatch (SetLike.coe U) Γ)
    (u : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet ⊥ bot_le) :
    W1p.restrictL hUΩ u.1 ∈
      h1ConductorSubmodule hU hbU hpatchU.subset_frontier hpatchU.measurableSet ⊥ bot_le := by
  rw [h1ConductorSubmodule_bot, mem_h1MeanZeroSubmodule_iff]
  have htr := DFunLike.congr_fun (patchTraceL_comp_restrictL hΩ hb hUΩ hU hbU
    hpatch.subset_frontier hpatchU.subset_frontier hpatch.measurableSet) u.1
  simp only [ContinuousLinearMap.comp_apply] at htr
  rw [htr]
  exact ((mem_h1ConductorSubmodule_iff hΩ hb hpatch.subset_frontier hpatch.measurableSet
    ⊥ bot_le u.1).1 u.2).1

private lemma cross_energy_subdomain_potentials_eq
    {Ω U : Opens (WithLp 2 (ℝ × E))} {L L_U : ℝ≥0}
    {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (hUΩ : U ≤ Ω) (hU : (SetLike.coe U).IsLipschitzDomainWith L_U)
    (hbU : IsBounded (SetLike.coe U)) (hconnU : IsPreconnected (SetLike.coe U))
    (hpatchU : IsOpenBoundaryPatch (SetLike.coe U) Γ)
    {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hτ : IsEllipticConductivityOn (SetLike.coe U) τ τ₀ Mτ)
    (f : l2MeanZeroSubmodule Γ) :
    ∫ x in SetLike.coe U,
      τ x * ⟪W1p.gradient (potentialMap hU hbU hconnU hpatchU hτ f).1 x,
        W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x⟫_ℝ =
      ⟪neumannToDirichlet hΩ hb hconn hpatch hσ f, f⟫_ℝ := by
  let uΩ := potentialMap hΩ hb hconn hpatch hσ f
  let uU := potentialMap hU hbU hconnU hpatchU hτ f
  let uΩ_U : h1ConductorSubmodule hU hbU hpatchU.subset_frontier hpatchU.measurableSet ⊥ bot_le :=
    ⟨W1p.restrictL hUΩ uΩ.1,
      restrictL_mem_subdomain_conductor hΩ hb hpatch hUΩ hU hbU hpatchU uΩ⟩
  have hlhs : ∫ x in SetLike.coe U,
      τ x * ⟪W1p.gradient uU.1 x, W1p.gradient uΩ.1 x⟫_ℝ =
      ∫ x in SetLike.coe U \ SetLike.coe (⊥ : Opens _),
        τ x * ⟪W1p.gradient uU.1 x, W1p.gradient uΩ_U.1 x⟫_ℝ := by
    have h2 : ∫ x in SetLike.coe U \ SetLike.coe (⊥ : Opens _),
        τ x * ⟪W1p.gradient uU.1 x, W1p.gradient uΩ.1 x⟫_ℝ =
        ∫ x in SetLike.coe U \ SetLike.coe (⊥ : Opens _),
          τ x * ⟪W1p.gradient uU.1 x, W1p.gradient uΩ_U.1 x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
        (W1p.gradient_restrictL_ae hUΩ uΩ.1)] with x hx
      exact congrArg (fun v ↦ τ x * ⟪W1p.gradient uU.1 x, v⟫_ℝ) hx.symm
    exact (setIntegral_sdiff_bot_eq U _).trans h2
  have hweak : ∫ x in SetLike.coe U \ SetLike.coe (⊥ : Opens _),
      τ x * ⟪W1p.gradient uU.1 x, W1p.gradient uΩ_U.1 x⟫_ℝ =
      ⟪f, meanZeroConductorTraceL hU hbU hpatchU.subset_frontier hpatchU.measurableSet
        ⊥ bot_le uΩ_U⟫_ℝ := by
    have hpotU : (conductorPotentialMap hU hbU hconnU hpatchU ⊥ bot_le
        (hτ.mono sdiff_subset) f).1 = uU.1 :=
      congrArg Subtype.val (DFunLike.congr_fun (potentialMap_def hU hbU hconnU hpatchU hτ) f).symm
    have hform := (conductivityFormL_apply hU hbU hpatchU.subset_frontier hpatchU.measurableSet
      ⊥ bot_le (hτ.mono sdiff_subset).memLp_top
      (conductorPotentialMap hU hbU hconnU hpatchU ⊥ bot_le (hτ.mono sdiff_subset) f)
      uΩ_U).symm.trans
      (conductivityFormL_conductorPotentialMap_eq
        hU hbU hconnU hpatchU ⊥ bot_le (hτ.mono sdiff_subset) f uΩ_U)
    exact (congrArg (fun p ↦ ∫ x in SetLike.coe U \ SetLike.coe (⊥ : Opens _),
      τ x * ⟪W1p.gradient p x, W1p.gradient uΩ_U.1 x⟫_ℝ) hpotU.symm).trans hform
  have htr_coe : (meanZeroConductorTraceL hU hbU hpatchU.subset_frontier hpatchU.measurableSet
      ⊥ bot_le uΩ_U : Lp ℝ 2 (boundaryPatchMeasure Γ)) =
      (neumannToDirichlet hΩ hb hconn hpatch hσ f : Lp ℝ 2 (boundaryPatchMeasure Γ)) := by
    have hcomp := DFunLike.congr_fun (patchTraceL_comp_restrictL hΩ hb hUΩ hU hbU
      hpatch.subset_frontier hpatchU.subset_frontier hpatch.measurableSet) uΩ.1
    exact (coe_meanZeroConductorTraceL_apply hU hbU hpatchU.subset_frontier
      hpatchU.measurableSet ⊥ bot_le uΩ_U).trans
      (hcomp.trans ((coe_meanZeroConductorTraceL_apply hΩ hb hpatch.subset_frontier
        hpatch.measurableSet ⊥ bot_le uΩ).symm.trans
        (congrArg Subtype.val (neumannToDirichlet_apply hΩ hb hconn hpatch hσ f).symm)))
  have hrhs : ⟪f, meanZeroConductorTraceL hU hbU hpatchU.subset_frontier hpatchU.measurableSet
      ⊥ bot_le uΩ_U⟫_ℝ = ⟪neumannToDirichlet hΩ hb hconn hpatch hσ f, f⟫_ℝ := by
    have hin : ⟪f, meanZeroConductorTraceL hU hbU hpatchU.subset_frontier hpatchU.measurableSet
        ⊥ bot_le uΩ_U⟫_ℝ = ⟪f, neumannToDirichlet hΩ hb hconn hpatch hσ f⟫_ℝ :=
      (Submodule.coe_inner (l2MeanZeroSubmodule Γ) f _).trans
        ((congrArg (⟪(f : Lp ℝ 2 (boundaryPatchMeasure Γ)), ·⟫_ℝ) htr_coe).trans
          (Submodule.coe_inner (l2MeanZeroSubmodule Γ) f _).symm)
    exact hin.trans (real_inner_comm _ _)
  exact hlhs.trans (hweak.trans hrhs)

private lemma subdomain_gradient_extension_ae
    {Ω U : Opens (WithLp 2 (ℝ × E))} (hUΩ : U ≤ Ω) {L_U : ℝ≥0}
    (hU : (SetLike.coe U).IsLipschitzDomainWith L_U) (hbU : IsBounded (SetLike.coe U)) :
    ∃ EU : W1p volume U 2 →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2,
      W1p.restrictL (le_top : U ≤ ⊤) ∘SL EU = ContinuousLinearMap.id ℝ (W1p volume U 2) ∧
      ∀ v : W1p volume U 2,
        W1p.gradient (W1p.restrictL (le_top : Ω ≤ ⊤) (EU v)) =ᵐ[volume.restrict (SetLike.coe U)]
          W1p.gradient v := by
  obtain ⟨EU, hEU, -⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := 2) hU hbU
  refine ⟨EU, hEU, fun v ↦ ?_⟩
  have h1 := (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) (EU v)).filter_mono
    (ae_mono (Measure.restrict_mono hUΩ le_rfl))
  have h2 := (W1p.gradient_restrictL_ae (le_top : U ≤ ⊤) (EU v)).symm
  have h3 : W1p.restrictL (le_top : U ≤ ⊤) (EU v) = v := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hEU v
  rw [h3] at h2; exact h1.trans h2

private lemma subdomain_potentials_energy_diff_eq
    {Ω U : Opens (WithLp 2 (ℝ × E))} (hUΩ : U ≤ Ω)
    {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hτ : IsEllipticConductivityOn (SetLike.coe U) τ τ₀ Mτ)
    (uΩ uU_Ω : W1p volume Ω 2) (uU : W1p volume U 2) (EΩ EU_val : ℝ)
    (hEΩ : EΩ = ∫ x in SetLike.coe Ω, σ x * ‖W1p.gradient uΩ x‖ ^ 2)
    (hEU_val : EU_val = ∫ x in SetLike.coe U, τ x * ‖W1p.gradient uU x‖ ^ 2)
    (hgrad_ae : W1p.gradient uU_Ω =ᵐ[volume.restrict (SetLike.coe U)] W1p.gradient uU)
    (hcross : ∫ x in SetLike.coe U, τ x * ⟪W1p.gradient uU_Ω x, W1p.gradient uΩ x⟫_ℝ = EΩ) :
    EU_val - EΩ =
      (∫ x in SetLike.coe U, τ x * ‖W1p.gradient uU x - W1p.gradient uΩ x‖ ^ 2) +
      (∫ x in SetLike.coe Ω \ SetLike.coe U, σ x * ‖W1p.gradient uΩ x‖ ^ 2) +
      ∫ x in SetLike.coe U, (σ x - τ x) * ‖W1p.gradient uΩ x‖ ^ 2 := by
  have he2 : EU_val = ∫ x in SetLike.coe U, τ x * ‖W1p.gradient uU_Ω x‖ ^ 2 :=
    hEU_val.trans (integral_congr_ae <| hgrad_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hid := subdomain_energy_algebra hUΩ subset_rfl
    U.isOpen.measurableSet hσ hτ
    (W1p.gradient uΩ) (W1p.gradient uU_Ω) EΩ EU_val hEΩ he2 hcross
  have hterm1 : ∫ x in SetLike.coe U, τ x * ‖W1p.gradient uU_Ω x - W1p.gradient uΩ x‖ ^ 2 =
      ∫ x in SetLike.coe U, τ x * ‖W1p.gradient uU x - W1p.gradient uΩ x‖ ^ 2 :=
    integral_congr_ae <| hgrad_ae.mono fun _ hx ↦ by dsimp only; rw [hx]
  exact hid.trans (congrArg
    (fun a ↦ a + (∫ x in SetLike.coe Ω \ SetLike.coe U, σ x * ‖W1p.gradient uΩ x‖ ^ 2) +
      ∫ x in SetLike.coe U, (σ x - τ x) * ‖W1p.gradient uΩ x‖ ^ 2)
    hterm1)

private lemma neumannToDirichlet_subdomain_sub_inner_self_eq_aux
    {Ω U : Opens (WithLp 2 (ℝ × E))} {L L_U : ℝ≥0}
    {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (hUΩ : U ≤ Ω) (hU : (SetLike.coe U).IsLipschitzDomainWith L_U)
    (hbU : IsBounded (SetLike.coe U)) (hconnU : IsPreconnected (SetLike.coe U))
    (hpatchU : IsOpenBoundaryPatch (SetLike.coe U) Γ)
    (EU : W1p volume U 2 →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hEU_grad : ∀ v : W1p volume U 2,
      W1p.gradient (W1p.restrictL (le_top : Ω ≤ ⊤) (EU v)) =ᵐ[volume.restrict (SetLike.coe U)]
        W1p.gradient v)
    {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hτ : IsEllipticConductivityOn (SetLike.coe U) τ τ₀ Mτ)
    (f : l2MeanZeroSubmodule Γ) :
    ⟪(neumannToDirichlet hU hbU hconnU hpatchU hτ -
        neumannToDirichlet hΩ hb hconn hpatch hσ) f, f⟫_ℝ =
      (∫ x in SetLike.coe U,
        τ x * ‖W1p.gradient (potentialMap hU hbU hconnU hpatchU hτ f).1 x -
          W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2) +
      (∫ x in SetLike.coe Ω \ SetLike.coe U,
        σ x * ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2) +
      ∫ x in SetLike.coe U,
        (σ x - τ x) * ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2 := by
  let uΩ := (potentialMap hΩ hb hconn hpatch hσ f).1
  let uU := (potentialMap hU hbU hconnU hpatchU hτ f).1
  let uU_Ω : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) (EU uU)
  have huU_grad_ae := hEU_grad uU
  have hsub : ⟪(neumannToDirichlet hU hbU hconnU hpatchU hτ -
      neumannToDirichlet hΩ hb hconn hpatch hσ) f, f⟫_ℝ =
      ⟪neumannToDirichlet hU hbU hconnU hpatchU hτ f, f⟫_ℝ -
        ⟪neumannToDirichlet hΩ hb hconn hpatch hσ f, f⟫_ℝ := by
    rw [sub_apply, inner_sub_left]
  have hcross : ∫ x in SetLike.coe U,
      τ x * ⟪W1p.gradient uU_Ω x, W1p.gradient uΩ x⟫_ℝ =
      ⟪neumannToDirichlet hΩ hb hconn hpatch hσ f, f⟫_ℝ :=
    (integral_congr_ae <| huU_grad_ae.mono fun x hx ↦
      congrArg (fun v ↦ τ x * ⟪v, W1p.gradient uΩ x⟫_ℝ) hx).trans
      (cross_energy_subdomain_potentials_eq
        hΩ hb hconn hpatch hUΩ hU hbU hconnU hpatchU hσ hτ f)
  exact hsub.trans (subdomain_potentials_energy_diff_eq hUΩ hσ hτ uΩ uU_Ω uU
    ⟪neumannToDirichlet hΩ hb hconn hpatch hσ f, f⟫_ℝ
    ⟪neumannToDirichlet hU hbU hconnU hpatchU hτ f, f⟫_ℝ
    (neumannToDirichlet_inner_self_eq hΩ hb hconn hpatch hσ f)
    (neumannToDirichlet_inner_self_eq hU hbU hconnU hpatchU hτ f)
    huU_grad_ae hcross)

/-- **Exact quadratic identity for a perfectly insulating subdomain**: for a connected bounded
Lipschitz subdomain `U \le \Omega` with `\Gamma \cap \overline{\Omega \setminus U} = \emptyset`
and elliptic conductivities `\sigma` on `\Omega` and `\tau` on `U`,
`\langle (\Lambda_U(\tau) - \Lambda_\Omega(\sigma)) f, f \rangle` decomposes into three quadratic
energy terms. -/
theorem neumannToDirichlet_subdomain_sub_inner_self_eq
    {Ω U : Opens (WithLp 2 (ℝ × E))} {L L_U : ℝ≥0}
    {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (hUΩ : U ≤ Ω) (hU : (SetLike.coe U).IsLipschitzDomainWith L_U)
    (hbU : IsBounded (SetLike.coe U)) (hconnU : IsPreconnected (SetLike.coe U))
    (hcompat : Disjoint Γ (closure (SetLike.coe Ω \ SetLike.coe U)))
    {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hτ : IsEllipticConductivityOn (SetLike.coe U) τ τ₀ Mτ)
    (f : l2MeanZeroSubmodule Γ) :
    ⟪(neumannToDirichlet hU hbU hconnU (hpatch.of_disjoint_closure_diff hUΩ hcompat) hτ -
        neumannToDirichlet hΩ hb hconn hpatch hσ) f, f⟫_ℝ =
      (∫ x in SetLike.coe U,
        τ x * ‖W1p.gradient
          (potentialMap hU hbU hconnU (hpatch.of_disjoint_closure_diff hUΩ hcompat) hτ f).1 x -
          W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2) +
      (∫ x in SetLike.coe Ω \ SetLike.coe U,
        σ x * ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2) +
      ∫ x in SetLike.coe U,
        (σ x - τ x) * ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2 := by
  let hExt := subdomain_gradient_extension_ae hUΩ hU hbU
  exact neumannToDirichlet_subdomain_sub_inner_self_eq_aux hΩ hb hconn hpatch hUΩ hU hbU hconnU
    (hpatch.of_disjoint_closure_diff hUΩ hcompat) hExt.choose hExt.choose_spec.2 hσ hτ f

/-- **Loewner monotonicity for a perfectly insulating subdomain**: if `\tau \le \sigma` almost
everywhere on `U`, then `\Lambda_\Omega(\sigma) \le \Lambda_U(\tau)` on `L_\diamond^2(\Gamma)`. -/
theorem neumannToDirichlet_le_subdomain_of_le
    {Ω U : Opens (WithLp 2 (ℝ × E))} {L L_U : ℝ≥0}
    {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (hUΩ : U ≤ Ω) (hU : (SetLike.coe U).IsLipschitzDomainWith L_U)
    (hbU : IsBounded (SetLike.coe U)) (hconnU : IsPreconnected (SetLike.coe U))
    (hcompat : Disjoint Γ (closure (SetLike.coe Ω \ SetLike.coe U)))
    {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hτ : IsEllipticConductivityOn (SetLike.coe U) τ τ₀ Mτ)
    (hle : ∀ᵐ x ∂volume.restrict (SetLike.coe U), τ x ≤ σ x) :
    neumannToDirichlet hΩ hb hconn hpatch hσ ≤
      neumannToDirichlet hU hbU hconnU (hpatch.of_disjoint_closure_diff hUΩ hcompat) hτ := by
  let hpatchU := hpatch.of_disjoint_closure_diff hUΩ hcompat
  refine clm_le_of_isSelfAdjoint_sub_inner_nonneg
    (isSelfAdjoint_neumannToDirichlet hU hbU hconnU hpatchU hτ)
    (isSelfAdjoint_neumannToDirichlet hΩ hb hconn hpatch hσ) fun f ↦ ?_
  have h1 := setIntegral_elliptic_nonneg hτ
    (fun x ↦ ‖W1p.gradient (potentialMap hU hbU hconnU hpatchU hτ f).1 x -
      W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2) fun _ ↦ sq_nonneg _
  have h2 := setIntegral_elliptic_nonneg
    (hσ.mono (sdiff_subset : SetLike.coe Ω \ SetLike.coe U ⊆ SetLike.coe Ω))
    (fun x ↦ ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2)
    fun _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ x in SetLike.coe U,
      (σ x - τ x) * ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2 :=
    integral_nonneg_of_ae <| hle.mono fun _ hx ↦ mul_nonneg (sub_nonneg.2 hx) (sq_nonneg _)
  have hid := neumannToDirichlet_subdomain_sub_inner_self_eq
    hΩ hb hconn hpatch hUΩ hU hbU hconnU hcompat hσ hτ f
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma thomson_pointwise_identity {s t : ℝ} (ht : t ≠ 0) (a b : WithLp 2 (ℝ × E)) :
    -s * ‖a - b‖ ^ 2 + (s - t) * ‖b‖ ^ 2 =
      (s * (s - t) / t) * ‖a‖ ^ 2 - t * ‖b - (s / t) • a‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, real_inner_comm b a,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [ht]; ring

private lemma thomson_integral_bound
    {U : Opens (WithLp 2 (ℝ × E))} {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe U) σ σ₀ Mσ)
    (hτ : IsEllipticConductivityOn (SetLike.coe U) τ τ₀ Mτ)
    (uσ uτ : W1p volume U 2) :
    -((∫ x in SetLike.coe U, σ x * ‖W1p.gradient uσ x - W1p.gradient uτ x‖ ^ 2) +
        (∫ x in SetLike.coe U, (τ x - σ x) * ‖W1p.gradient uτ x‖ ^ 2)) ≤
      ∫ x in SetLike.coe U, (σ x * (σ x - τ x) / τ x) * ‖W1p.gradient uσ x‖ ^ 2 := by
  have hint_a : Integrable (fun x ↦ σ x * ‖W1p.gradient uσ x - W1p.gradient uτ x‖ ^ 2)
      (volume.restrict (SetLike.coe U)) :=
    (integrable_mul_norm_sq hσ (W1p.gradient (uσ - uτ)) subset_rfl).congr <| by
      filter_upwards [Lp.coeFn_sub (W1p.gradient uσ) (W1p.gradient uτ)] with x hx
      rw [gradient_sub_eq, hx, Pi.sub_apply]
  have hint_b : Integrable (fun x ↦ (τ x - σ x) * ‖W1p.gradient uτ x‖ ^ 2)
      (volume.restrict (SetLike.coe U)) :=
    ((integrable_mul_norm_sq hτ (W1p.gradient uτ) subset_rfl).sub
      (integrable_mul_norm_sq hσ (W1p.gradient uτ) subset_rfl)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hneg_eq : -((∫ x in SetLike.coe U, σ x * ‖W1p.gradient uσ x - W1p.gradient uτ x‖ ^ 2) +
      (∫ x in SetLike.coe U, (τ x - σ x) * ‖W1p.gradient uτ x‖ ^ 2)) =
      ∫ x in SetLike.coe U, (-σ x * ‖W1p.gradient uσ x - W1p.gradient uτ x‖ ^ 2 +
        (σ x - τ x) * ‖W1p.gradient uτ x‖ ^ 2) := by
    rw [← integral_add hint_a hint_b, ← integral_neg]
    exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by ring
  obtain ⟨hτ₀, hτM, hτm, hτae⟩ := (isEllipticConductivityOn_iff (SetLike.coe U) τ τ₀ Mτ).1 hτ
  obtain ⟨hσ₀, hσM, hσm, hσae⟩ := (isEllipticConductivityOn_iff (SetLike.coe U) σ σ₀ Mσ).1 hσ
  have hMσ_nn : 0 ≤ Mσ := hσ₀.le.trans hσM
  have hMτ_nn : 0 ≤ Mτ := hτ₀.le.trans hτM
  have hint_thom : Integrable
      (fun x ↦ (σ x * (σ x - τ x) / τ x) * ‖W1p.gradient uσ x‖ ^ 2)
      (volume.restrict (SetLike.coe U)) := by
    refine (integrable_norm_gradient_sq uσ).bdd_mul
      ((hσm.mul (hσm.sub hτm)).mul hτm.inv₀) (c := Mσ * (Mσ + Mτ) / τ₀) ?_
    filter_upwards [hσae, hτae] with x hxσ hxτ
    have hσ_pos := hσ₀.trans_le hxσ.1
    have hτ_pos := hτ₀.trans_le hxτ.1
    have habs : |σ x - τ x| ≤ Mσ + Mτ := by rw [abs_le]; constructor <;> linarith
    have hbound : Mσ * (Mσ + Mτ) ≤ Mσ * (Mσ + Mτ) / τ₀ * τ x :=
      ((le_div_iff₀ hτ₀).2 (mul_le_mul_of_nonneg_left hxτ.1
        (mul_nonneg hMσ_nn (add_nonneg hMσ_nn hMτ_nn)))).trans_eq
          (div_mul_eq_mul_div (Mσ * (Mσ + Mτ)) τ₀ (τ x)).symm
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hτ_pos]; have hlo := (abs_le.1 habs).1; nlinarith [hσ_pos, hxσ.2]
    · rw [div_le_iff₀ hτ_pos]; have hhi := (abs_le.1 habs).2; nlinarith [hσ_pos, hxσ.2]
  have hint_lhs : Integrable (fun x ↦ -σ x * ‖W1p.gradient uσ x - W1p.gradient uτ x‖ ^ 2 +
      (σ x - τ x) * ‖W1p.gradient uτ x‖ ^ 2) (volume.restrict (SetLike.coe U)) :=
    ((hint_a.const_mul (-1)).add (hint_b.const_mul (-1))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  rw [hneg_eq]
  refine integral_mono_ae hint_lhs hint_thom ?_
  filter_upwards [hτae] with x hxτ
  rw [thomson_pointwise_identity (hτ₀.trans_le hxτ.1).ne']
  exact sub_le_self _ (mul_nonneg (hτ₀.trans_le hxτ.1).le (sq_nonneg _))

/-- **Complementary Thomson upper bound**: on a connected bounded Lipschitz domain `U`, for two
elliptic conductivities `\sigma, \tau` on `U` (`0 < \tau_0 \le \tau`),
`\langle (\Lambda_U(\tau) - \Lambda_U(\sigma)) f, f \rangle \le
\int_U \frac{\sigma(\sigma - \tau)}{\tau} \|\nabla \check{u}_{f, \sigma}\|^2`. -/
theorem neumannToDirichlet_subdomain_sub_same_domain_inner_self_le
    {U : Opens (WithLp 2 (ℝ × E))} {L_U : ℝ≥0}
    {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hU : (SetLike.coe U).IsLipschitzDomainWith L_U) (hbU : IsBounded (SetLike.coe U))
    (hconnU : IsPreconnected (SetLike.coe U)) (hpatchU : IsOpenBoundaryPatch (SetLike.coe U) Γ)
    {σ τ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ τ₀ Mτ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe U) σ σ₀ Mσ)
    (hτ : IsEllipticConductivityOn (SetLike.coe U) τ τ₀ Mτ)
    (f : l2MeanZeroSubmodule Γ) :
    ⟪(neumannToDirichlet hU hbU hconnU hpatchU hτ -
        neumannToDirichlet hU hbU hconnU hpatchU hσ) f, f⟫_ℝ ≤
      ∫ x in SetLike.coe U,
        (σ x * (σ x - τ x) / τ x) *
          ‖W1p.gradient (potentialMap hU hbU hconnU hpatchU hσ f).1 x‖ ^ 2 := by
  have hdisj : Disjoint Γ (closure (SetLike.coe U \ SetLike.coe U)) := by
    rw [sdiff_self, closure_empty]; exact disjoint_bot_right
  have hid := neumannToDirichlet_subdomain_sub_inner_self_eq
    hU hbU hconnU hpatchU le_rfl hU hbU hconnU hdisj hτ hσ f
  simp only [sdiff_self, Measure.restrict_empty, integral_zero_measure, add_zero] at hid
  have hflip : ⟪(neumannToDirichlet hU hbU hconnU hpatchU hτ -
      neumannToDirichlet hU hbU hconnU hpatchU hσ) f, f⟫_ℝ =
      -⟪(neumannToDirichlet hU hbU hconnU hpatchU hσ -
        neumannToDirichlet hU hbU hconnU hpatchU hτ) f, f⟫_ℝ := by
    rw [sub_apply, sub_apply, inner_sub_left, inner_sub_left, neg_sub]
  have hid' : ⟪(neumannToDirichlet hU hbU hconnU hpatchU hσ -
      neumannToDirichlet hU hbU hconnU hpatchU hτ) f, f⟫_ℝ =
      (∫ x in SetLike.coe U, σ x * ‖W1p.gradient
          (potentialMap hU hbU hconnU hpatchU hσ f).1 x -
          W1p.gradient (potentialMap hU hbU hconnU hpatchU hτ f).1 x‖ ^ 2) +
        ∫ x in SetLike.coe U, (τ x - σ x) *
          ‖W1p.gradient (potentialMap hU hbU hconnU hpatchU hτ f).1 x‖ ^ 2 := by
    exact hid
  exact (hflip.trans (congrArg Neg.neg hid')).trans_le (thomson_integral_bound hσ hτ _ _)

private lemma exists_poincare_h1MeanZeroSubmodule
    {U : Opens (WithLp 2 (ℝ × E))} {L_U : ℝ≥0}
    {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hU : (SetLike.coe U).IsLipschitzDomainWith L_U) (hbU : IsBounded (SetLike.coe U))
    (hconnU : IsPreconnected (SetLike.coe U)) (hpatchU : IsOpenBoundaryPatch (SetLike.coe U) Γ) :
    ∃ c > 0, ∀ v ∈ h1MeanZeroSubmodule hU hbU hpatchU.subset_frontier hpatchU.measurableSet,
      c * ‖v‖ ≤ ‖W1p.gradient v‖ := by
  let M := h1MeanZeroSubmodule hU hbU hpatchU.subset_frontier hpatchU.measurableSet
  let T := W1p.gradientL (mu := volume) (Omega := U) (p := 2)
  let K := W1p.valueL (mu := volume) (Omega := U) (p := 2)
  have hbound (w : W1p volume U 2) : ‖w‖ ≤ 1 * ‖T w‖ + ‖K w‖ := by
    rw [one_mul, add_comm]
    simpa only [T, K, W1p.gradientL_apply, W1p.valueL_apply] using
      W1p.norm_le_norm_value_add_norm_gradient w
  have hdisj : Disjoint T.ker M := by
    rw [Submodule.disjoint_def]; intro w hwT hwM
    have hgrad0 : W1p.gradient w = 0 := by
      simpa only [T, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, W1p.gradientL_apply] using hwT
    obtain ⟨k, hk⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconnU hgrad0
    have htr_k := patchTraceL_ae_eq_of_continuousOn hU hbU hpatchU.subset_frontier
      hpatchU.measurableSet (continuousOn_const (c := k)) hk
    have hint0 := (mem_h1MeanZeroSubmodule_iff_integral_eq_zero hU hbU hpatchU.subset_frontier
      hpatchU.measurableSet w).1 hwM
    rw [integral_congr_ae htr_k, integral_const, smul_eq_mul] at hint0
    have hmeas_pos : 0 < (boundaryPatchMeasure Γ).real univ :=
      ENNReal.toReal_pos (hpatchU.boundaryPatchMeasure_pos hU).ne'
        (measure_ne_top (boundaryPatchMeasure Γ) univ)
    have hk0 : k = 0 := (mul_eq_zero.1 hint0).resolve_left hmeas_pos.ne'
    have hval0 : W1p.value w = 0 := Lp.ext <| by
      filter_upwards [hk0 ▸ hk, Lp.coeFn_zero ℝ 2 (volume.restrict (SetLike.coe U))] with _ h1 h2
      exact h1.trans h2.symm
    exact W1p.ext_value <| by rw [hval0, ← W1p.valueL_apply, map_zero]
  obtain ⟨c, hc, hcM⟩ := T.exists_pos_mul_norm_le_of_compact_estimate
    (W1p.isCompactOperator_valueL_of_isLipschitzDomainWith (p := 2) hU hbU) hbound
    (isClosed_h1MeanZeroSubmodule hU hbU hpatchU.subset_frontier hpatchU.measurableSet) hdisj
  exact ⟨c, hc, fun w hw ↦ by simpa only [T, W1p.gradientL_apply] using hcM w hw⟩

private lemma setIntegral_mul_inner_sq_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {S : Set (WithLp 2 (ℝ × E))} (hS : S ⊆ SetLike.coe Ω)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (U V : W1p volume Ω 2) :
    (∫ x in S, σ x * ⟪W1p.gradient U x, W1p.gradient V x⟫_ℝ) ^ 2 ≤
      Mσ ^ 2 * (∫ x in S, ‖W1p.gradient U x‖ ^ 2) * ∫ x in S, ‖W1p.gradient V x‖ ^ 2 := by
  let μS := volume.restrict S
  let UN : Lp ℝ 2 μS :=
    ((Lp.memLp (W1p.gradient U)).mono_measure (Measure.restrict_mono hS le_rfl)).norm.toLp _
  let VN : Lp ℝ 2 μS :=
    ((Lp.memLp (W1p.gradient V)).mono_measure (Measure.restrict_mono hS le_rfl)).norm.toLp _
  have hUN_ae :=
    ((Lp.memLp (W1p.gradient U)).mono_measure (Measure.restrict_mono hS le_rfl)).norm.coeFn_toLp
  have hVN_ae :=
    ((Lp.memLp (W1p.gradient V)).mono_measure (Measure.restrict_mono hS le_rfl)).norm.coeFn_toLp
  have hUN_sq : ‖UN‖ ^ 2 = ∫ x in S, ‖W1p.gradient U x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hUN_ae] with x hx; rw [real_inner_self_eq_norm_sq, hx, Real.norm_eq_abs, sq_abs]
  have hVN_sq : ‖VN‖ ^ 2 = ∫ x in S, ‖W1p.gradient V x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hVN_ae] with x hx; rw [real_inner_self_eq_norm_sq, hx, Real.norm_eq_abs, sq_abs]
  have hae_prod : (fun x ↦ ⟪UN x, VN x⟫_ℝ) =ᵐ[μS]
      fun x ↦ ‖W1p.gradient U x‖ * ‖W1p.gradient V x‖ := by
    filter_upwards [hUN_ae, hVN_ae] with x hUx hVx
    rw [real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real, RCLike.re_to_real,
      hUx, hVx, mul_comm]
  have hσ_bd := elliptic_bounds (hσ.mono hS)
  have hMσ_nn : 0 ≤ Mσ := hσ_bd.1.le.trans hσ_bd.2.1
  have habs : |∫ x in S, σ x * ⟪W1p.gradient U x, W1p.gradient V x⟫_ℝ| ≤ Mσ * (‖UN‖ * ‖VN‖) := by
    calc |∫ x in S, σ x * ⟪W1p.gradient U x, W1p.gradient V x⟫_ℝ|
        = ‖∫ x in S, σ x * ⟪W1p.gradient U x, W1p.gradient V x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in S, ‖σ x * ⟪W1p.gradient U x, W1p.gradient V x⟫_ℝ‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ x in S, Mσ * (‖W1p.gradient U x‖ * ‖W1p.gradient V x‖) := by
          refine integral_mono_ae
            (integrable_mul_inner (hσ.mono hS) (W1p.gradient U) (W1p.gradient V) hS).norm
            (((L2.integrable_inner (𝕜 := ℝ) UN VN).congr hae_prod).const_mul Mσ) ?_
          filter_upwards [hσ_bd.2.2.2] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
          exact mul_le_mul hx.2 (abs_real_inner_le_norm _ _) (abs_nonneg _) hMσ_nn
      _ = Mσ * ⟪UN, VN⟫_ℝ := by rw [integral_const_mul, L2.inner_def, integral_congr_ae hae_prod]
      _ ≤ Mσ * (‖UN‖ * ‖VN‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm UN VN) hMσ_nn
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at hsq
  calc (∫ x in S, σ x * ⟪W1p.gradient U x, W1p.gradient V x⟫_ℝ) ^ 2
      ≤ (Mσ * (‖UN‖ * ‖VN‖)) ^ 2 := hsq
    _ = Mσ ^ 2 * ‖UN‖ ^ 2 * ‖VN‖ ^ 2 := by ring
    _ = Mσ ^ 2 * (∫ x in S, ‖W1p.gradient U x‖ ^ 2) * ∫ x in S, ‖W1p.gradient V x‖ ^ 2 := by
        rw [hUN_sq, hVN_sq]

private lemma subdomain_exterior_energy_step
    {Ω U : Opens (WithLp 2 (ℝ × E))} (hUΩ : U ≤ Ω)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    {cU Mext : ℝ} (hcU_pos : 0 < cU) (hMext_nn : 0 ≤ Mext)
    (uΩ v0 : W1p volume Ω 2) (uU : W1p volume U 2)
    (hv0_res : W1p.restrictL hUΩ v0 = uU - W1p.restrictL hUΩ uΩ)
    (hv_poinc : cU * ‖uU - W1p.restrictL hUΩ uΩ‖ ≤ ‖W1p.gradient (uU - W1p.restrictL hUΩ uΩ)‖)
    (hv0_norm : ‖W1p.gradient v0‖ ≤ Mext * ‖uU - W1p.restrictL hUΩ uΩ‖)
    (hU_eq_Ω : ∫ x in SetLike.coe U,
        σ x * ⟪W1p.gradient uU x, W1p.gradient (uU - W1p.restrictL hUΩ uΩ) x⟫_ℝ =
      ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient uΩ x, W1p.gradient v0 x⟫_ℝ) :
    ∫ x in SetLike.coe U, σ x * ‖W1p.gradient uU x - W1p.gradient uΩ x‖ ^ 2 ≤
      ((Mσ ^ 3 / σ₀ ^ 2) * (Mext / cU) ^ 2) *
        ∫ x in SetLike.coe Ω \ SetLike.coe U, ‖W1p.gradient uΩ x‖ ^ 2 := by
  let v := uU - W1p.restrictL hUΩ uΩ
  let Uset := SetLike.coe U; let Ωset := SetLike.coe Ω
  have hσ_bd := elliptic_bounds hσ
  have hMσ_nn : 0 ≤ Mσ := hσ_bd.1.le.trans hσ_bd.2.1
  have hint_Ω := integrable_mul_inner hσ (W1p.gradient uΩ) (W1p.gradient v0) subset_rfl
  have hsplit_Ω := setIntegral_union (disjoint_sdiff_left : Disjoint (Ωset \ Uset) Uset)
    U.isOpen.measurableSet (hint_Ω.mono_set sdiff_subset) (hint_Ω.mono_set hUΩ)
  rw [sdiff_union_of_subset hUΩ] at hsplit_Ω
  have hU_v0 : ∫ x in Uset, σ x * ⟪W1p.gradient uΩ x, W1p.gradient v0 x⟫_ℝ =
      ∫ x in Uset, σ x * ⟪W1p.gradient uΩ x, W1p.gradient v x⟫_ℝ := by
    refine integral_congr_ae ?_
    have hv0_grad := W1p.gradient_restrictL_ae hUΩ v0; rw [hv0_res] at hv0_grad
    filter_upwards [hv0_grad] with x hx; rw [hx]
  have hint_U_uΩv : Integrable (fun x ↦ σ x * ⟪W1p.gradient uΩ x, W1p.gradient v x⟫_ℝ)
      (volume.restrict Uset) :=
    (integrable_mul_inner (hσ.mono hUΩ)
      (W1p.gradient (W1p.restrictL hUΩ uΩ)) (W1p.gradient v) subset_rfl).congr <| by
      filter_upwards [W1p.gradient_restrictL_ae hUΩ uΩ] with x hx; rw [hx]
  have hv_sq_eq : ∫ x in Uset, σ x * ‖W1p.gradient v x‖ ^ 2 =
      ∫ x in Ωset \ Uset, σ x * ⟪W1p.gradient uΩ x, W1p.gradient v0 x⟫_ℝ := by
    have hsub_int : ∫ x in Uset, σ x * ‖W1p.gradient v x‖ ^ 2 =
        (∫ x in Uset, σ x * ⟪W1p.gradient uU x, W1p.gradient v x⟫_ℝ) -
          (∫ x in Uset, σ x * ⟪W1p.gradient uΩ x, W1p.gradient v x⟫_ℝ) := by
      rw [← integral_sub
        (integrable_mul_inner (hσ.mono hUΩ) (W1p.gradient uU) (W1p.gradient v) subset_rfl)
        hint_U_uΩv]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W1p.gradient uU) (W1p.gradient (W1p.restrictL hUΩ uΩ)),
        W1p.gradient_restrictL_ae hUΩ uΩ] with x hsub hres
      rw [gradient_sub_eq, hsub, Pi.sub_apply, hres,
        ← real_inner_self_eq_norm_sq, inner_sub_left]; ring
    linarith
  have hv_int_eq : ∫ x in Uset, σ x * ‖W1p.gradient uU x - W1p.gradient uΩ x‖ ^ 2 =
      ∫ x in Uset, σ x * ‖W1p.gradient v x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (W1p.gradient uU) (W1p.gradient (W1p.restrictL hUΩ uΩ)),
      W1p.gradient_restrictL_ae hUΩ uΩ] with x hsub hres
    rw [gradient_sub_eq, hsub, Pi.sub_apply, hres]
  rw [hv_int_eq]
  have hlower_v : σ₀ * ‖W1p.gradient v‖ ^ 2 ≤ ∫ x in Uset, σ x * ‖W1p.gradient v x‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
    refine integral_mono_ae ((integrable_norm_gradient_sq v).const_mul σ₀)
      (integrable_mul_norm_sq (hσ.mono hUΩ) (W1p.gradient v) subset_rfl) ?_
    filter_upwards [((isEllipticConductivityOn_iff Uset σ σ₀ Mσ).1 (hσ.mono hUΩ)).2.2.2] with x hx
    exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)
  have hupper_v : ∫ x in Uset, σ x * ‖W1p.gradient v x‖ ^ 2 ≤ Mσ * ‖W1p.gradient v‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact setIntegral_elliptic_le_mul subset_rfl (hσ.mono hUΩ) v
  have hint_ext_nn : 0 ≤ ∫ x in Ωset \ Uset, ‖W1p.gradient uΩ x‖ ^ 2 :=
    setIntegral_nonneg (Ω.isOpen.measurableSet.diff U.isOpen.measurableSet) fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le (norm_nonneg (W1p.gradient v)) with hv0 | hv_pos
  · have h0 : ‖W1p.gradient v‖ ^ 2 = 0 := by rw [← hv0]; norm_num
    exact (by simpa [h0] using hupper_v : ∫ x in Uset, σ x * ‖W1p.gradient v x‖ ^ 2 ≤ 0).trans
      (mul_nonneg (by positivity) hint_ext_nn)
  · have hv0_grad_le : ∫ x in Ωset \ Uset, ‖W1p.gradient v0 x‖ ^ 2 ≤
        ‖W1p.gradient v‖ ^ 2 * (Mext / cU) ^ 2 := by
      have h1 : ∫ x in Ωset \ Uset, ‖W1p.gradient v0 x‖ ^ 2 ≤ ‖W1p.gradient v0‖ ^ 2 := by
        rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
        exact setIntegral_mono_set (integrable_norm_gradient_sq v0)
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall sdiff_subset)
      have h3 : ‖v‖ ≤ ‖W1p.gradient v‖ / cU :=
        (le_div_iff₀ hcU_pos).2 ((mul_comm _ _).trans_le hv_poinc)
      have h4 : ‖W1p.gradient v0‖ ≤ (Mext / cU) * ‖W1p.gradient v‖ :=
        hv0_norm.trans ((mul_le_mul_of_nonneg_left h3 hMext_nn).trans_eq (by ring))
      exact h1.trans ((pow_le_pow_left₀ (norm_nonneg _) h4 2).trans_eq (by ring))
    have hsq_chain : (σ₀ * ‖W1p.gradient v‖ ^ 2) ^ 2 ≤
        Mσ ^ 2 * (∫ x in Ωset \ Uset, ‖W1p.gradient uΩ x‖ ^ 2) *
          (‖W1p.gradient v‖ ^ 2 * (Mext / cU) ^ 2) := by
      calc (σ₀ * ‖W1p.gradient v‖ ^ 2) ^ 2
          ≤ (∫ x in Ωset \ Uset, σ x * ⟪W1p.gradient uΩ x, W1p.gradient v0 x⟫_ℝ) ^ 2 := by
              rw [← hv_sq_eq]
              exact pow_le_pow_left₀ (mul_nonneg hσ_bd.1.le (sq_nonneg _)) hlower_v 2
        _ ≤ Mσ ^ 2 * (∫ x in Ωset \ Uset, ‖W1p.gradient uΩ x‖ ^ 2) *
              ∫ x in Ωset \ Uset, ‖W1p.gradient v0 x‖ ^ 2 :=
              setIntegral_mul_inner_sq_le (sdiff_subset : Ωset \ Uset ⊆ Ωset) hσ uΩ v0
        _ ≤ Mσ ^ 2 * (∫ x in Ωset \ Uset, ‖W1p.gradient uΩ x‖ ^ 2) *
              (‖W1p.gradient v‖ ^ 2 * (Mext / cU) ^ 2) :=
              mul_le_mul_of_nonneg_left hv0_grad_le (mul_nonneg (sq_nonneg Mσ) hint_ext_nn)
    have hdiv := real_cancel_sq_div hσ_bd.1 (sq_pos_of_pos hv_pos) hsq_chain
    calc ∫ x in Uset, σ x * ‖W1p.gradient v x‖ ^ 2
        ≤ Mσ * ‖W1p.gradient v‖ ^ 2 := hupper_v
      _ ≤ Mσ * ((Mσ ^ 2 / σ₀ ^ 2) * (Mext / cU) ^ 2 *
            ∫ x in Ωset \ Uset, ‖W1p.gradient uΩ x‖ ^ 2) := mul_le_mul_of_nonneg_left hdiv hMσ_nn
      _ = ((Mσ ^ 3 / σ₀ ^ 2) * (Mext / cU) ^ 2) *
            ∫ x in Ωset \ Uset, ‖W1p.gradient uΩ x‖ ^ 2 := by ring

private lemma subdomain_diff_weak_inner_eq
    {Ω U : Opens (WithLp 2 (ℝ × E))} {L L_U : ℝ≥0}
    {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (hUΩ : U ≤ Ω) (hU : (SetLike.coe U).IsLipschitzDomainWith L_U)
    (hbU : IsBounded (SetLike.coe U)) (hconnU : IsPreconnected (SetLike.coe U))
    (hpatchU : IsOpenBoundaryPatch (SetLike.coe U) Γ)
    (EU : W1p volume U 2 →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hEU : W1p.restrictL (le_top : U ≤ ⊤) ∘SL EU = ContinuousLinearMap.id ℝ (W1p volume U 2))
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hσU : IsEllipticConductivityOn (SetLike.coe U) σ σ₀ Mσ)
    (f : l2MeanZeroSubmodule Γ) :
    let uΩ := potentialMap hΩ hb hconn hpatch hσ f
    let uU := potentialMap hU hbU hconnU hpatchU hσU f
    let v : W1p volume U 2 := uU.1 - W1p.restrictL hUΩ uΩ.1
    let v0 : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) (EU v)
    v ∈ h1MeanZeroSubmodule hU hbU hpatchU.subset_frontier hpatchU.measurableSet ∧
      ∫ x in SetLike.coe U, σ x * ⟪W1p.gradient uU.1 x, W1p.gradient v x⟫_ℝ =
        ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient uΩ.1 x, W1p.gradient v0 x⟫_ℝ := by
  dsimp only
  let uΩ := potentialMap hΩ hb hconn hpatch hσ f
  let uU := potentialMap hU hbU hconnU hpatchU hσU f
  let v : W1p volume U 2 := uU.1 - W1p.restrictL hUΩ uΩ.1
  have hv_mem : v ∈ h1MeanZeroSubmodule hU hbU hpatchU.subset_frontier hpatchU.measurableSet := by
    rw [mem_h1MeanZeroSubmodule_iff]
    have huU_mem := ((mem_h1ConductorSubmodule_iff hU hbU hpatchU.subset_frontier
      hpatchU.measurableSet ⊥ bot_le uU.1).1 uU.2).1
    have huΩ_mem := ((mem_h1ConductorSubmodule_iff hU hbU hpatchU.subset_frontier
      hpatchU.measurableSet ⊥ bot_le (W1p.restrictL hUΩ uΩ.1)).1
      (restrictL_mem_subdomain_conductor hΩ hb hpatch hUΩ hU hbU hpatchU uΩ)).1
    dsimp [v]; rw [map_sub, inner_sub_right, huU_mem, huΩ_mem, sub_self]
  let v0 : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) (EU v)
  have hv0_res_U : W1p.restrictL hUΩ v0 = v := by
    dsimp [v0]; rw [W1p.restrictL_restrictL (le_top : Ω ≤ ⊤) hUΩ]
    exact DFunLike.congr_fun hEU v
  have hv0_mem : v0 ∈ h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet
      ⊥ bot_le := by
    rw [h1ConductorSubmodule_bot, mem_h1MeanZeroSubmodule_iff]
    have hcomp := DFunLike.congr_fun (patchTraceL_comp_restrictL hΩ hb hUΩ hU hbU
      hpatch.subset_frontier hpatchU.subset_frontier hpatch.measurableSet) v0
    simp only [ContinuousLinearMap.comp_apply, hv0_res_U] at hcomp; rw [← hcomp]
    exact (mem_h1MeanZeroSubmodule_iff hU hbU hpatchU.subset_frontier
      hpatchU.measurableSet v).1 hv_mem
  let vU_sub : h1ConductorSubmodule hU hbU hpatchU.subset_frontier hpatchU.measurableSet ⊥ bot_le :=
    ⟨v, by rw [h1ConductorSubmodule_bot]; exact hv_mem⟩
  let vΩ_sub : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet ⊥ bot_le :=
    ⟨v0, hv0_mem⟩
  have hweak_U : ∫ x in SetLike.coe U \ SetLike.coe (⊥ : Opens _),
      σ x * ⟪W1p.gradient uU.1 x, W1p.gradient v x⟫_ℝ =
      ⟪f, meanZeroConductorTraceL hU hbU hpatchU.subset_frontier hpatchU.measurableSet
        ⊥ bot_le vU_sub⟫_ℝ := by
    have hpotU : (conductorPotentialMap hU hbU hconnU hpatchU ⊥ bot_le
        (hσU.mono sdiff_subset) f).1 = uU.1 :=
      congrArg Subtype.val
        (DFunLike.congr_fun (potentialMap_def hU hbU hconnU hpatchU hσU) f).symm
    have hform := (conductivityFormL_apply hU hbU hpatchU.subset_frontier hpatchU.measurableSet
      ⊥ bot_le (hσU.mono sdiff_subset).memLp_top
      (conductorPotentialMap hU hbU hconnU hpatchU ⊥ bot_le (hσU.mono sdiff_subset) f)
      vU_sub).symm.trans
      (conductivityFormL_conductorPotentialMap_eq
        hU hbU hconnU hpatchU ⊥ bot_le (hσU.mono sdiff_subset) f vU_sub)
    exact (congrArg (fun p ↦ ∫ x in SetLike.coe U \ SetLike.coe (⊥ : Opens _),
      σ x * ⟪W1p.gradient p x, W1p.gradient vU_sub.1 x⟫_ℝ) hpotU.symm).trans hform
  have hweak_Ω : ∫ x in SetLike.coe Ω \ SetLike.coe (⊥ : Opens _),
      σ x * ⟪W1p.gradient uΩ.1 x, W1p.gradient v0 x⟫_ℝ =
      ⟪f, meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet
        ⊥ bot_le vΩ_sub⟫_ℝ := by
    have hpotΩ : (conductorPotentialMap hΩ hb hconn hpatch ⊥ bot_le
        (hσ.mono sdiff_subset) f).1 = uΩ.1 :=
      congrArg Subtype.val (DFunLike.congr_fun (potentialMap_def hΩ hb hconn hpatch hσ) f).symm
    have hform := (conductivityFormL_apply hΩ hb hpatch.subset_frontier hpatch.measurableSet
      ⊥ bot_le (hσ.mono sdiff_subset).memLp_top
      (conductorPotentialMap hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset) f)
      vΩ_sub).symm.trans
      (conductivityFormL_conductorPotentialMap_eq
        hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset) f vΩ_sub)
    exact (congrArg (fun p ↦ ∫ x in SetLike.coe Ω \ SetLike.coe (⊥ : Opens _),
      σ x * ⟪W1p.gradient p x, W1p.gradient vΩ_sub.1 x⟫_ℝ) hpotΩ.symm).trans hform
  have htr_coe : (meanZeroConductorTraceL hU hbU hpatchU.subset_frontier hpatchU.measurableSet
      ⊥ bot_le vU_sub : Lp ℝ 2 (boundaryPatchMeasure Γ)) =
      (meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet ⊥ bot_le vΩ_sub :
        Lp ℝ 2 (boundaryPatchMeasure Γ)) :=
    (coe_meanZeroConductorTraceL_apply hU hbU hpatchU.subset_frontier
      hpatchU.measurableSet ⊥ bot_le vU_sub).trans
      ((congrArg (patchTraceL hU hbU hpatchU.subset_frontier hpatchU.measurableSet)
        hv0_res_U.symm).trans
        ((DFunLike.congr_fun (patchTraceL_comp_restrictL hΩ hb hUΩ hU hbU
          hpatch.subset_frontier hpatchU.subset_frontier hpatch.measurableSet) v0).trans
          (coe_meanZeroConductorTraceL_apply hΩ hb hpatch.subset_frontier
            hpatch.measurableSet ⊥ bot_le vΩ_sub).symm))
  have htr_inner : ⟪f, meanZeroConductorTraceL hU hbU hpatchU.subset_frontier hpatchU.measurableSet
      ⊥ bot_le vU_sub⟫_ℝ =
      ⟪f, meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet
        ⊥ bot_le vΩ_sub⟫_ℝ :=
    (Submodule.coe_inner (l2MeanZeroSubmodule Γ) f _).trans
      ((congrArg (⟪(f : Lp ℝ 2 (boundaryPatchMeasure Γ)), ·⟫_ℝ) htr_coe).trans
        (Submodule.coe_inner (l2MeanZeroSubmodule Γ) f _).symm)
  exact ⟨hv_mem, (setIntegral_sdiff_bot_eq U _).trans
    (hweak_U.trans (htr_inner.trans (hweak_Ω.symm.trans (setIntegral_sdiff_bot_eq Ω _).symm)))⟩

private lemma exists_const_neumannToDirichlet_subdomain_sub_le_aux
    {Ω U : Opens (WithLp 2 (ℝ × E))} {L L_U : ℝ≥0}
    {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (hUΩ : U ≤ Ω) (hU : (SetLike.coe U).IsLipschitzDomainWith L_U)
    (hbU : IsBounded (SetLike.coe U)) (hconnU : IsPreconnected (SetLike.coe U))
    (hpatchU : IsOpenBoundaryPatch (SetLike.coe U) Γ)
    {cU : ℝ} (hcU_pos : 0 < cU)
    (hpoinc : ∀ v ∈ h1MeanZeroSubmodule hU hbU hpatchU.subset_frontier hpatchU.measurableSet,
      cU * ‖v‖ ≤ ‖W1p.gradient v‖)
    (EU : W1p volume U 2 →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2)
    (hEU : W1p.restrictL (le_top : U ≤ ⊤) ∘SL EU = ContinuousLinearMap.id ℝ (W1p volume U 2))
    (hEU_grad : ∀ v : W1p volume U 2,
      W1p.gradient (W1p.restrictL (le_top : Ω ≤ ⊤) (EU v)) =ᵐ[volume.restrict (SetLike.coe U)]
        W1p.gradient v)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hσU : IsEllipticConductivityOn (SetLike.coe U) σ σ₀ Mσ) :
    ∃ K₀ > 0, ∀ f : l2MeanZeroSubmodule Γ,
      ⟪(neumannToDirichlet hU hbU hconnU hpatchU hσU -
          neumannToDirichlet hΩ hb hconn hpatch hσ) f, f⟫_ℝ ≤
        K₀ * ∫ x in SetLike.coe Ω \ SetLike.coe U,
          ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2 := by
  have hσ_bd := elliptic_bounds hσ
  have hMσ_nn : 0 ≤ Mσ := hσ_bd.1.le.trans hσ_bd.2.1
  let K₀ : ℝ := Mσ + (Mσ ^ 3 / σ₀ ^ 2) * (‖EU‖ / cU) ^ 2 + 1
  refine ⟨K₀, by dsimp [K₀]; positivity, fun f ↦ ?_⟩
  let uΩ := potentialMap hΩ hb hconn hpatch hσ f
  let uU := potentialMap hU hbU hconnU hpatchU hσU f
  let v : W1p volume U 2 := uU.1 - W1p.restrictL hUΩ uΩ.1
  let v0 : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) (EU v)
  have hv0_res_U : W1p.restrictL hUΩ v0 = v := by
    dsimp [v0]; rw [W1p.restrictL_restrictL (le_top : Ω ≤ ⊤) hUΩ]
    exact DFunLike.congr_fun hEU v
  obtain ⟨hv_mem, hU_eq_Ω⟩ := subdomain_diff_weak_inner_eq
    hΩ hb hconn hpatch hUΩ hU hbU hconnU hpatchU EU hEU hσ hσU f
  have hv0_norm : ‖W1p.gradient v0‖ ≤ ‖EU‖ * ‖v‖ :=
    (W1p.norm_gradient_le v0).trans
      ((W1p.norm_restrictL_le (le_top : Ω ≤ ⊤) (EU v)).trans (EU.le_opNorm v))
  have hv_bound := subdomain_exterior_energy_step hUΩ hσ hcU_pos (norm_nonneg EU)
    uΩ.1 v0 uU.1 hv0_res_U (hpoinc v hv_mem) hv0_norm hU_eq_Ω
  have hid := neumannToDirichlet_subdomain_sub_inner_self_eq_aux
    hΩ hb hconn hpatch hUΩ hU hbU hconnU hpatchU EU hEU_grad hσ hσU f
  have hzero3 : ∫ x in SetLike.coe U,
      (σ x - σ x) * ‖W1p.gradient uΩ.1 x‖ ^ 2 = 0 :=
    integral_eq_zero_of_ae
      (Eventually.of_forall fun _ ↦ by simp only [sub_self, zero_mul, Pi.zero_apply])
  have hext_upper := setIntegral_elliptic_le_mul (sdiff_subset : SetLike.coe Ω \ SetLike.coe U ⊆ _)
    (hσ.mono sdiff_subset) uΩ.1
  have hint_ext_nn : 0 ≤ ∫ x in SetLike.coe Ω \ SetLike.coe U, ‖W1p.gradient uΩ.1 x‖ ^ 2 :=
    setIntegral_nonneg (Ω.isOpen.measurableSet.diff U.isOpen.measurableSet) fun _ _ ↦ sq_nonneg _
  have hsum_le : (∫ x in SetLike.coe U, σ x * ‖W1p.gradient uU.1 x - W1p.gradient uΩ.1 x‖ ^ 2) +
      ∫ x in SetLike.coe Ω \ SetLike.coe U, σ x * ‖W1p.gradient uΩ.1 x‖ ^ 2 ≤
      K₀ * ∫ x in SetLike.coe Ω \ SetLike.coe U, ‖W1p.gradient uΩ.1 x‖ ^ 2 := by
    calc (∫ x in SetLike.coe U, σ x * ‖W1p.gradient uU.1 x - W1p.gradient uΩ.1 x‖ ^ 2) +
          ∫ x in SetLike.coe Ω \ SetLike.coe U, σ x * ‖W1p.gradient uΩ.1 x‖ ^ 2
        ≤ ((Mσ ^ 3 / σ₀ ^ 2) * (‖EU‖ / cU) ^ 2) *
              (∫ x in SetLike.coe Ω \ SetLike.coe U, ‖W1p.gradient uΩ.1 x‖ ^ 2) +
            Mσ * ∫ x in SetLike.coe Ω \ SetLike.coe U, ‖W1p.gradient uΩ.1 x‖ ^ 2 :=
            add_le_add hv_bound hext_upper
      _ = ((Mσ ^ 3 / σ₀ ^ 2) * (‖EU‖ / cU) ^ 2 + Mσ) *
            ∫ x in SetLike.coe Ω \ SetLike.coe U, ‖W1p.gradient uΩ.1 x‖ ^ 2 := by ring
      _ ≤ K₀ * ∫ x in SetLike.coe Ω \ SetLike.coe U, ‖W1p.gradient uΩ.1 x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by dsimp [K₀]; linarith) hint_ext_nn
  have hid0 : ⟪(neumannToDirichlet hU hbU hconnU hpatchU hσU -
      neumannToDirichlet hΩ hb hconn hpatch hσ) f, f⟫_ℝ =
      (∫ x in SetLike.coe U, σ x * ‖W1p.gradient uU.1 x - W1p.gradient uΩ.1 x‖ ^ 2) +
      ∫ x in SetLike.coe Ω \ SetLike.coe U, σ x * ‖W1p.gradient uΩ.1 x‖ ^ 2 :=
    hid.trans ((congrArg (_ + ·) hzero3).trans (add_zero _))
  exact hid0.trans_le hsum_le

/-- **Exterior Dirichlet-energy bound for a perfectly insulating subdomain**: for a connected
bounded Lipschitz subdomain `U \le \Omega` with `\Gamma \cap \overline{\Omega \setminus U} =
\emptyset` and `\sigma` uniformly elliptic on `\Omega`, there exists `K_0 > 0` (independent of `f`)
such that `\langle (\Lambda_U(\sigma|_U) - \Lambda_\Omega(\sigma)) f, f \rangle \le
K_0 \int_{\Omega \setminus U} \|\nabla u_f\|^2` for all `f \in L_\diamond^2(\Gamma)`. -/
theorem exists_const_neumannToDirichlet_subdomain_sub_le
    {Ω U : Opens (WithLp 2 (ℝ × E))} {L L_U : ℝ≥0}
    {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (hUΩ : U ≤ Ω) (hU : (SetLike.coe U).IsLipschitzDomainWith L_U)
    (hbU : IsBounded (SetLike.coe U)) (hconnU : IsPreconnected (SetLike.coe U))
    (hcompat : Disjoint Γ (closure (SetLike.coe Ω \ SetLike.coe U)))
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ) :
    ∃ K₀ > 0, ∀ f : l2MeanZeroSubmodule Γ,
      ⟪(neumannToDirichlet hU hbU hconnU
          (hpatch.of_disjoint_closure_diff hUΩ hcompat) (hσ.mono hUΩ) -
          neumannToDirichlet hΩ hb hconn hpatch hσ) f, f⟫_ℝ ≤
        K₀ * ∫ x in SetLike.coe Ω \ SetLike.coe U,
          ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2 := by
  let hpatchU := hpatch.of_disjoint_closure_diff hUΩ hcompat
  let hP := exists_poincare_h1MeanZeroSubmodule hU hbU hconnU hpatchU
  let hExt := subdomain_gradient_extension_ae hUΩ hU hbU
  exact exists_const_neumannToDirichlet_subdomain_sub_le_aux hΩ hb hconn hpatch hUΩ hU hbU hconnU
    hpatchU hP.choose_spec.1 hP.choose_spec.2 hExt.choose hExt.choose_spec.1 hExt.choose_spec.2
    hσ (hσ.mono hUΩ)

end InsulatorMonotonicity

/-! ### 2. Concrete planar benchmark on `unitSquareOpens` -/

section PlanarBenchmark

private def unitSquareCenterConductor : Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨openRect (1 / 4) (3 / 4) (1 / 4) (3 / 4), isOpen_openRect _ _ _ _⟩

private def unitSquareLowerHalf : Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨openRect (0 : ℝ) 1 0 (1 / 2), isOpen_openRect _ _ _ _⟩

private lemma exists_unitSquareCenterConductor_lipschitz :
    ∃ L_D : ℝ≥0, (SetLike.coe unitSquareCenterConductor).IsLipschitzDomainWith L_D :=
  (isBoundedLipschitzPolyhedron_openRect
    (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    (by norm_num : (1 / 4 : ℝ) < 3 / 4)).exists_isLipschitzDomainWith

private lemma exists_unitSquareLowerHalf_lipschitz :
    ∃ L_U : ℝ≥0, (SetLike.coe unitSquareLowerHalf).IsLipschitzDomainWith L_U :=
  (isBoundedLipschitzPolyhedron_openRect
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)).exists_isLipschitzDomainWith

private lemma openRect_sub_unitSquareOpens (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) (hd : d ≤ 1) :
    (⟨openRect a b c d, isOpen_openRect a b c d⟩ : Opens (WithLp 2 (ℝ × ℝ))) ≤ unitSquareOpens := by
  intro x hx
  change x ∈ SetLike.coe unitSquareOpens; rw [unitSquareOpens_coe, mem_openRect_iff]
  change x ∈ openRect a b c d at hx; rw [mem_openRect_iff] at hx
  exact ⟨ha.trans_lt hx.1, hx.2.1.trans_le hb, hc.trans_lt hx.2.2.1, hx.2.2.2.trans_le hd⟩

private lemma disjoint_unitSquareBottomPatch_closure_diff :
    Disjoint unitSquareBottomPatch
      (closure (SetLike.coe unitSquareOpens \ SetLike.coe unitSquareLowerHalf)) := by
  rw [disjoint_left]; intro x hxΓ hxcl; rw [unitSquareBottomPatch_def] at hxΓ
  have hsub : SetLike.coe unitSquareOpens \ SetLike.coe unitSquareLowerHalf ⊆
      {y : WithLp 2 (ℝ × ℝ) | 1 / 2 ≤ y.snd} := fun y hy ↦ by
    have hy1 := mem_openRect_iff.1 (unitSquareOpens_coe ▸ hy.1)
    change 1 / 2 ≤ y.snd; by_contra hlt; push Not at hlt
    exact hy.2 (mem_openRect_iff.2 ⟨hy1.1, hy1.2.1, hy1.2.2.1, hlt⟩)
  have hge : 1 / 2 ≤ x.snd :=
    ((isClosed_le continuous_const (WithLp.continuous_snd 2 ℝ ℝ)).closure_subset_iff.2 hsub) hxcl
  linarith [hxΓ.2.2]

private lemma isEllipticConductivityOn_unitSquareOpens_linear :
    IsEllipticConductivityOn (SetLike.coe unitSquareOpens) (fun x ↦ 1 + x.fst) 1 2 := by
  rw [isEllipticConductivityOn_iff]
  refine ⟨one_pos, by norm_num,
    (continuous_const.add (WithLp.continuous_fst 2 ℝ ℝ)).aestronglyMeasurable, ?_⟩
  filter_upwards [ae_restrict_mem unitSquareOpens.isOpen.measurableSet] with x hx
  have hxsq : x ∈ openRect 0 1 0 1 := by simpa only [unitSquareOpens_coe] using hx
  rw [mem_openRect_iff] at hxsq; exact ⟨by linarith [hxsq.1], by linarith [hxsq.2.1]⟩

private lemma isEllipticConductivityOn_unitSquareOpens_diff_linear
    (D : Opens (WithLp 2 (ℝ × ℝ))) :
    IsEllipticConductivityOn (SetLike.coe unitSquareOpens \ SetLike.coe D)
      (fun x ↦ 2 + x.fst) 2 3 := by
  rw [isEllipticConductivityOn_iff]
  refine ⟨by norm_num, by norm_num,
    (continuous_const.add (WithLp.continuous_fst 2 ℝ ℝ)).aestronglyMeasurable, ?_⟩
  filter_upwards [ae_restrict_mem
    (unitSquareOpens.isOpen.measurableSet.diff D.isOpen.measurableSet)] with x hx
  have hxsq : x ∈ openRect 0 1 0 1 := by simpa only [unitSquareOpens_coe] using hx.1
  rw [mem_openRect_iff] at hxsq; exact ⟨by linarith [hxsq.1], by linarith [hxsq.2.1]⟩

/-- **Joint monotonicity and extreme-inclusion energy benchmark on `unitSquareOpens`**: on the unit
square `\Omega = (0, 1)^2` with bottom boundary patch `\Gamma = (0, 1) \times \{0\}`, conducting
square inclusion `D = (1/4, 3/4)^2`, insulating lower-half subdomain `U = (0, 1) \times (0, 1/2)`,
and ordered conductivities `\sigma(x) = 1 + x_1 \le 2 + x_1 = \tau(x)`, both Loewner monotonicity
laws and both extreme-inclusion quadratic energy upper bounds hold jointly. -/
theorem exists_monotonicity_and_energy_bounds_unitSquareOpens :
    ∃ (L L_D L_U : ℝ≥0)
      (hΩ : (SetLike.coe unitSquareOpens).IsLipschitzDomainWith L)
      (hb : IsBounded (SetLike.coe unitSquareOpens))
      (hconn : IsPreconnected (SetLike.coe unitSquareOpens))
      (hpatch : IsOpenBoundaryPatch (SetLike.coe unitSquareOpens) unitSquareBottomPatch)
      (_hμ : IsFiniteMeasure (boundaryPatchMeasure unitSquareBottomPatch))
      (D : Opens (WithLp 2 (ℝ × ℝ))) (hDΩ : D ≤ unitSquareOpens)
      (_hD : (SetLike.coe D).IsLipschitzDomainWith L_D)
      (U : Opens (WithLp 2 (ℝ × ℝ))) (hUΩ : U ≤ unitSquareOpens)
      (hU : (SetLike.coe U).IsLipschitzDomainWith L_U)
      (hbU : IsBounded (SetLike.coe U)) (hconnU : IsPreconnected (SetLike.coe U))
      (hcompat : Disjoint unitSquareBottomPatch
        (closure (SetLike.coe unitSquareOpens \ SetLike.coe U)))
      (hσ : IsEllipticConductivityOn (SetLike.coe unitSquareOpens) (fun x ↦ 1 + x.fst) 1 2)
      (hτ : IsEllipticConductivityOn (SetLike.coe unitSquareOpens \ SetLike.coe D)
        (fun x ↦ 2 + x.fst) 2 3)
      (K K₀ : ℝ),
      0 < K ∧ 0 < K₀ ∧
      localNeumannToDirichlet hΩ hb hconn hpatch D hDΩ hτ ≤
        neumannToDirichlet hΩ hb hconn hpatch hσ ∧
      neumannToDirichlet hΩ hb hconn hpatch hσ ≤
        neumannToDirichlet hU hbU hconnU
          (hpatch.of_disjoint_closure_diff hUΩ hcompat) (hσ.mono hUΩ) ∧
      (∀ f : l2MeanZeroSubmodule unitSquareBottomPatch,
        ⟪(neumannToDirichlet hΩ hb hconn hpatch hσ -
            localNeumannToDirichlet hΩ hb hconn hpatch D hDΩ (hσ.mono sdiff_subset)) f, f⟫_ℝ ≤
          K * ∫ x in SetLike.coe D,
            ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2) ∧
      (∀ f : l2MeanZeroSubmodule unitSquareBottomPatch,
        ⟪(neumannToDirichlet hU hbU hconnU
            (hpatch.of_disjoint_closure_diff hUΩ hcompat) (hσ.mono hUΩ) -
            neumannToDirichlet hΩ hb hconn hpatch hσ) f, f⟫_ℝ ≤
          K₀ * ∫ x in SetLike.coe unitSquareOpens \ SetLike.coe U,
            ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2) := by
  let hL := isBoundedLipschitzPolyhedron_unitSquareOpens.exists_isLipschitzDomainWith
  let L := hL.choose
  have hΩ := hL.choose_spec
  let hLD := exists_unitSquareCenterConductor_lipschitz
  let L_D := hLD.choose
  have hD := hLD.choose_spec
  let hLU := exists_unitSquareLowerHalf_lipschitz
  let L_U := hLU.choose
  have hU := hLU.choose_spec
  have hb := isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded
  have hconn := isBoundedLipschitzPolyhedron_unitSquareOpens.isPreconnected
  have hpatch := isOpenBoundaryPatch_unitSquareBottomPatch.1
  have hμ : IsFiniteMeasure (boundaryPatchMeasure unitSquareBottomPatch) :=
    hpatch.isFiniteMeasure hΩ hb
  have hU_poly := isBoundedLipschitzPolyhedron_openRect
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
  have hDΩ : unitSquareCenterConductor ≤ unitSquareOpens :=
    openRect_sub_unitSquareOpens _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hUΩ : unitSquareLowerHalf ≤ unitSquareOpens :=
    openRect_sub_unitSquareOpens _ _ _ _ le_rfl le_rfl le_rfl (by norm_num)
  let hK_ex := exists_const_neumannToDirichlet_sub_localNeumannToDirichlet_le
    hΩ hb hconn hpatch unitSquareCenterConductor hDΩ hD
    isEllipticConductivityOn_unitSquareOpens_linear
  let K := hK_ex.choose
  have hK_pos := hK_ex.choose_spec.1
  have hK_bd := hK_ex.choose_spec.2
  let hK₀_ex := exists_const_neumannToDirichlet_subdomain_sub_le
    hΩ hb hconn hpatch hUΩ hU hU_poly.isBounded hU_poly.isPreconnected
    disjoint_unitSquareBottomPatch_closure_diff isEllipticConductivityOn_unitSquareOpens_linear
  let K₀ := hK₀_ex.choose
  have hK₀_pos := hK₀_ex.choose_spec.1
  have hK₀_bd := hK₀_ex.choose_spec.2
  have hmono_D := neumannToDirichlet_le_localNeumannToDirichlet_of_le
    hΩ hb hconn hpatch unitSquareCenterConductor hDΩ
    isEllipticConductivityOn_unitSquareOpens_linear
    (isEllipticConductivityOn_unitSquareOpens_diff_linear unitSquareCenterConductor)
    (Eventually.of_forall fun _ ↦ by linarith)
  have hmono_U := neumannToDirichlet_le_subdomain_of_le
    hΩ hb hconn hpatch hUΩ hU hU_poly.isBounded hU_poly.isPreconnected
    disjoint_unitSquareBottomPatch_closure_diff
    isEllipticConductivityOn_unitSquareOpens_linear
    (isEllipticConductivityOn_unitSquareOpens_linear.mono hUΩ)
    (Eventually.of_forall fun _ ↦ le_rfl)
  exact ⟨L, L_D, L_U, hΩ, hb, hconn, hpatch, hμ,
    unitSquareCenterConductor, hDΩ, hD,
    unitSquareLowerHalf, hUΩ, hU, hU_poly.isBounded, hU_poly.isPreconnected,
    disjoint_unitSquareBottomPatch_closure_diff,
    isEllipticConductivityOn_unitSquareOpens_linear,
    isEllipticConductivityOn_unitSquareOpens_diff_linear unitSquareCenterConductor,
    K, K₀, hK_pos, hK₀_pos, hmono_D, hmono_U, hK_bd, hK₀_bd⟩

end PlanarBenchmark

end PaperLib.ImpedanceTomography
end
