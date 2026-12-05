/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.MeasureTheory.Function.Lp.BilinearMap
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Partial-Boundary Neumann-to-Dirichlet Operators and Finite-Basis Loewner Compressions

This module develops under standard Lean axioms partial-boundary Neumann-to-Dirichlet operators
with perfectly conducting extreme inclusions and finite-basis Loewner compressions on bounded
Lipschitz domains `\Omega \subset \mathbb{R} \times E`:

1. Surface measure `PaperLib.ImpedanceTomography.boundaryPatchMeasure`, relatively open boundary
   patches `PaperLib.ImpedanceTomography.IsOpenBoundaryPatch`, measurability, finiteness, strict
   positivity, infinite dimensionality of `L_\diamond^2(\Gamma)` when `\dim E \ge 1`, and
   `ℕ`-indexed Hilbert bases.
2. Mean-free spaces `PaperLib.ImpedanceTomography.l2MeanZeroSubmodule` and
   `PaperLib.ImpedanceTomography.h1MeanZeroSubmodule`, patch trace
   `PaperLib.ImpedanceTomography.patchTraceL`, conductor space
   `PaperLib.ImpedanceTomography.h1ConductorSubmodule`, and compact trace
   `PaperLib.ImpedanceTomography.meanZeroConductorTraceL`.
3. Elliptic conductivity `PaperLib.ImpedanceTomography.IsEllipticConductivityOn`, forms
   `PaperLib.ImpedanceTomography.w1pConductivityFormL` and
   `PaperLib.ImpedanceTomography.conductivityFormL`, coercivity
   `PaperLib.ImpedanceTomography.isCoercive_conductivityFormL`, potentials
   `PaperLib.ImpedanceTomography.conductorPotentialMap` and
   `PaperLib.ImpedanceTomography.potentialMap`, and compact self-adjoint positive
   Neumann-to-Dirichlet operators `PaperLib.ImpedanceTomography.localNeumannToDirichlet` and
   `PaperLib.ImpedanceTomography.neumannToDirichlet`.
4. Prefix projections `PaperLib.HilbertBasis.prefixProj`, strong convergence, Loewner congruence,
   negative-witness refutation, and planar benchmarks on `TauCeti.unitSquareOpens`.

## Main declarations

* `PaperLib.ImpedanceTomography.boundaryPatchMeasure`,
  `PaperLib.ImpedanceTomography.IsOpenBoundaryPatch`,
  `PaperLib.ImpedanceTomography.l2MeanZeroSubmodule`,
  `PaperLib.ImpedanceTomography.patchTraceL`,
  `PaperLib.ImpedanceTomography.h1MeanZeroSubmodule`,
  `PaperLib.ImpedanceTomography.h1ConductorSubmodule`,
  `PaperLib.ImpedanceTomography.meanZeroConductorTraceL`,
  `PaperLib.ImpedanceTomography.IsEllipticConductivityOn`,
  `PaperLib.ImpedanceTomography.w1pConductivityFormL`,
  `PaperLib.ImpedanceTomography.conductivityFormL`,
  `PaperLib.ImpedanceTomography.isCoercive_conductivityFormL`,
  `PaperLib.ImpedanceTomography.conductorPotentialMap`,
  `PaperLib.ImpedanceTomography.localNeumannToDirichlet`,
  `PaperLib.ImpedanceTomography.potentialMap`,
  `PaperLib.ImpedanceTomography.neumannToDirichlet`, `PaperLib.HilbertBasis.prefixProj`,
  `PaperLib.ImpedanceTomography.exists_localNeumannToDirichlet_witness_unitSquareOpens`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TopologicalSpace
open Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.ImpedanceTomography

/-! ### 1. Boundary patches and surface measure -/

section OpenBoundaryPatchTopology
variable {E : Type*} [NormedAddCommGroup E]

/-- **Relatively open boundary patch**: `\Gamma = \partial\Omega \cap U` is nonempty with `U`
open. -/
def IsOpenBoundaryPatch (Ω Γ : Set (WithLp 2 (ℝ × E))) : Prop :=
  Γ ⊆ frontier Ω ∧ Γ.Nonempty ∧ ∃ U : Set (WithLp 2 (ℝ × E)), IsOpen U ∧ Γ = frontier Ω ∩ U

/-- Definitional formula for `PaperLib.ImpedanceTomography.IsOpenBoundaryPatch`. -/
theorem isOpenBoundaryPatch_def (Ω Γ : Set (WithLp 2 (ℝ × E))) :
    IsOpenBoundaryPatch Ω Γ = (Γ ⊆ frontier Ω ∧ Γ.Nonempty ∧
      ∃ U : Set (WithLp 2 (ℝ × E)), IsOpen U ∧ Γ = frontier Ω ∩ U) := by rfl

@[grind =] theorem isOpenBoundaryPatch_iff (Ω Γ : Set (WithLp 2 (ℝ × E))) :
    IsOpenBoundaryPatch Ω Γ ↔ Γ ⊆ frontier Ω ∧ Γ.Nonempty ∧
      ∃ U : Set (WithLp 2 (ℝ × E)), IsOpen U ∧ Γ = frontier Ω ∩ U := by rfl

/-- Every open boundary patch of `\Omega` is contained in `\partial\Omega`. -/
theorem IsOpenBoundaryPatch.subset_frontier {Ω Γ : Set (WithLp 2 (ℝ × E))}
    (hΓ : IsOpenBoundaryPatch Ω Γ) : Γ ⊆ frontier Ω := hΓ.1

/-- Every open boundary patch is nonempty. -/
theorem IsOpenBoundaryPatch.nonempty {Ω Γ : Set (WithLp 2 (ℝ × E))}
    (hΓ : IsOpenBoundaryPatch Ω Γ) : Γ.Nonempty := hΓ.2.1

/-- Any set `\Omega` admitting an open boundary patch `\Gamma` is itself nonempty. -/
theorem IsOpenBoundaryPatch.domain_nonempty {Ω Γ : Set (WithLp 2 (ℝ × E))}
    (hΓ : IsOpenBoundaryPatch Ω Γ) : Ω.Nonempty :=
  closure_nonempty_iff.1 (hΓ.nonempty.mono (hΓ.subset_frontier.trans frontier_subset_closure))

/-- When `\partial\Omega` is nonempty, `\partial\Omega` itself is an open boundary patch. -/
theorem isOpenBoundaryPatch_frontier {Ω : Set (WithLp 2 (ℝ × E))} (hne : (frontier Ω).Nonempty) :
    IsOpenBoundaryPatch Ω (frontier Ω) := ⟨Subset.rfl, hne, univ, isOpen_univ, (inter_univ _).symm⟩

/-- **Frontier preservation under disjointness from a deleted closure**. -/
theorem subset_frontier_of_disjoint_closure_diff {Ω U : Opens (WithLp 2 (ℝ × E))}
    {Γ : Set (WithLp 2 (ℝ × E))} (hUΩ : U ≤ Ω) (hΓ : Γ ⊆ frontier (SetLike.coe Ω))
    (hdisj : Disjoint Γ (closure (SetLike.coe Ω \ SetLike.coe U))) :
    Γ ⊆ frontier (SetLike.coe U) := fun x hx ↦ by
  have hxF : x ∈ closure (SetLike.coe Ω) \ SetLike.coe Ω := by
    simpa only [Ω.isOpen.frontier_eq] using hΓ hx
  have hcl : closure (SetLike.coe Ω) =
      closure (SetLike.coe U) ∪ closure (SetLike.coe Ω \ SetLike.coe U) := by
    rw [← closure_union, union_sdiff_cancel hUΩ]
  rw [U.isOpen.frontier_eq]
  exact ⟨(hcl ▸ hxF.1).resolve_right (hdisj.notMem_of_mem_left hx), fun hxU ↦ hxF.2 (hUΩ hxU)⟩
end OpenBoundaryPatchTopology

section OpenBoundaryPatchChart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma exists_chart_subset_open_patch {Ω Γ : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΓ : IsOpenBoundaryPatch Ω Γ) (hΩ : Ω.IsLipschitzDomainWith L) :
    ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a' b' : ℝ),
      Ω.IsLipschitzChartWith L e φ a' b' ∧ frontier Ω ∩ e ⁻¹' normalCylinder a' b' ⊆ Γ := by
  obtain ⟨_, ⟨x₀, hx₀⟩, U, hUopen, hΓeq⟩ := hΓ
  obtain ⟨e, φ, a, b, hex₀, hc⟩ := (Set.isLipschitzDomainAtWith_iff ..).1
    (((Set.isLipschitzDomainWith_iff ..).1 hΩ).2 x₀ (hΓeq ▸ hx₀).1)
  have h0U : (0 : WithLp 2 (ℝ × E)) ∈ e.symm ⁻¹' U := by
    change e.symm 0 ∈ U; rw [← hex₀, e.symm_apply_apply]; exact (hΓeq ▸ hx₀).2
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hUopen.preimage e.symm.continuous) 0 h0U
  have ha' : 0 < min a (δ / 2) := lt_min hc.toIsLipschitzChart.height_pos (half_pos hδ)
  have hb' : 0 < min b (δ / 2) := lt_min hc.toIsLipschitzChart.radius_pos (half_pos hδ)
  refine ⟨e, φ, min a (δ / 2), min b (δ / 2),
    hc.mono_radii ha' hb' (min_le_left _ _) (min_le_left _ _), ?_⟩
  rw [hΓeq]; refine inter_subset_inter_right _ fun x hxC ↦ ?_
  rw [mem_preimage, mem_normalCylinder] at hxC
  have hfst : |(e x).fst| < δ / 2 := (abs_lt.2 ⟨hxC.1, hxC.2.1⟩).trans_le (min_le_right a (δ / 2))
  have hsnd : ‖(e x).snd‖ < δ / 2 := hxC.2.2.trans_le (min_le_right b (δ / 2))
  have hsplit : e x = WithLp.toLp 2 ((e x).fst, (0 : E)) + WithLp.toLp 2 ((0 : ℝ), (e x).snd) :=
    (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp))
  have hzball : e x ∈ ball (0 : WithLp 2 (ℝ × E)) δ := by
    rw [mem_ball, dist_zero_right, hsplit]
    calc ‖WithLp.toLp 2 ((e x).fst, (0 : E)) + WithLp.toLp 2 ((0 : ℝ), (e x).snd)‖
        ≤ ‖WithLp.toLp 2 ((e x).fst, (0 : E))‖ + ‖WithLp.toLp 2 ((0 : ℝ), (e x).snd)‖ :=
          norm_add_le _ _
      _ = |(e x).fst| + ‖(e x).snd‖ := by
          rw [WithLp.norm_toLp_fst, Real.norm_eq_abs, WithLp.norm_toLp_snd]
      _ < δ := by linarith
  have hsymm : e.symm (e x) ∈ U := hball hzball; rwa [e.symm_apply_apply] at hsymm
end OpenBoundaryPatchChart

section OpenBoundaryPatchMeasurable
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
/-- Every relatively open boundary patch `\Gamma` of `\Omega` is Borel measurable. -/
theorem IsOpenBoundaryPatch.measurableSet {Ω Γ : Set (WithLp 2 (ℝ × E))}
    (hΓ : IsOpenBoundaryPatch Ω Γ) : MeasurableSet Γ := by
  obtain ⟨_, _, U, hUo, rfl⟩ := hΓ; exact isClosed_frontier.measurableSet.inter hUo.measurableSet
end OpenBoundaryPatchMeasurable

section BoundaryPatchMeasure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Boundary patch surface measure**: normalized `(\dim E)`-dimensional Hausdorff measure on
`\Gamma`. -/
def boundaryPatchMeasure (Γ : Set (WithLp 2 (ℝ × E))) : Measure (WithLp 2 (ℝ × E)) :=
  (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict Γ

/-- Definitional formula for `TauCeti.boundaryPatchMeasure`. -/
theorem boundaryPatchMeasure_def (Γ : Set (WithLp 2 (ℝ × E))) :
    boundaryPatchMeasure Γ = (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict Γ := by rfl

@[simp] theorem boundaryPatchMeasure_empty :
    boundaryPatchMeasure (∅ : Set (WithLp 2 (ℝ × E))) = 0 := by simp [boundaryPatchMeasure]

@[simp] theorem boundaryPatchMeasure_restrict (Γ S : Set (WithLp 2 (ℝ × E)))
    (hS : MeasurableSet S) :
    (boundaryPatchMeasure Γ).restrict S = boundaryPatchMeasure (S ∩ Γ) := by
  rw [boundaryPatchMeasure_def, boundaryPatchMeasure_def, Measure.restrict_restrict hS]

/-- Restricting `boundaryPatchMeasure` to measurable `S \subseteq \Gamma` gives
`boundaryPatchMeasure S`. -/
theorem boundaryPatchMeasure_restrict_of_subset {Γ S : Set (WithLp 2 (ℝ × E))}
    (hS : MeasurableSet S) (hSΓ : S ⊆ Γ) :
    (boundaryPatchMeasure Γ).restrict S = boundaryPatchMeasure S := by
  rw [boundaryPatchMeasure_restrict Γ S hS, inter_eq_self_of_subset_left hSΓ]

/-- Every subset `\Gamma \subseteq \partial\Omega` of a bounded Lipschitz domain carries a finite
boundary surface measure. -/
theorem isFiniteMeasure_boundaryPatchMeasure_of_subset_frontier
    {Ω Γ : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : IsBounded Ω) (hΓ : Γ ⊆ frontier Ω) :
    IsFiniteMeasure (boundaryPatchMeasure Γ) := by
  have hΩo : IsOpen Ω := ((Set.isLipschitzDomainWith_iff ..).1 hΩ).1
  rw [boundaryPatchMeasure_def]
  exact isFiniteMeasure_restrict.2 (((measure_mono hΓ).trans_lt
    (frontier_euclideanHausdorffMeasure_lt_top (Ω := ⟨Ω, hΩo⟩) hΩ hb)).ne)

/-- **Finiteness of surface measure on an open boundary patch** of a bounded Lipschitz domain. -/
theorem IsOpenBoundaryPatch.isFiniteMeasure {Ω Γ : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΓ : IsOpenBoundaryPatch Ω Γ) (hΩ : Ω.IsLipschitzDomainWith L) (hb : IsBounded Ω) :
    IsFiniteMeasure (boundaryPatchMeasure Γ) :=
  isFiniteMeasure_boundaryPatchMeasure_of_subset_frontier hΩ hb hΓ.subset_frontier

/-- **Strict positivity of surface measure on an open boundary patch** of a Lipschitz domain. -/
theorem IsOpenBoundaryPatch.boundaryPatchMeasure_pos {Ω Γ : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΓ : IsOpenBoundaryPatch Ω Γ) (hΩ : Ω.IsLipschitzDomainWith L) :
    0 < boundaryPatchMeasure Γ univ := by
  obtain ⟨e, φ, a', b', hc', hsub⟩ := exists_chart_subset_open_patch hΓ hΩ
  have hWopen : IsOpen (normalGraphEmbedding φ ⁻¹' normalCylinder a' b') :=
    (isOpen_normalCylinder a' b').preimage hc'.lipschitzWith.normalGraphEmbedding.continuous
  have h0W : (0 : E) ∈ normalGraphEmbedding φ ⁻¹' normalCylinder a' b' := by
    change normalGraphEmbedding φ 0 ∈ normalCylinder a' b'
    simp [hc'.apply_zero, hc'.toIsLipschitzChart.height_pos, hc'.toIsLipschitzChart.radius_pos]
  rw [boundaryPatchMeasure_def, Measure.restrict_apply_univ]
  exact (hWopen.measure_pos volume ⟨0, h0W⟩).trans_le
    (hc'.volume_le_euclideanHausdorffMeasure_frontier_inter.trans (measure_mono hsub))

/-! ### 2. Mean-free spaces and boundary-patch trace -/

/-- **Mean-free boundary `L^2` space**
`L_\diamond^2(\Gamma) = \{f \in L^2(\Gamma) : \langle 1, f \rangle = 0\}`. -/
def l2MeanZeroSubmodule (Γ : Set (WithLp 2 (ℝ × E))) [IsFiniteMeasure (boundaryPatchMeasure Γ)] :
    Submodule ℝ (Lp ℝ 2 (boundaryPatchMeasure Γ)) :=
  LinearMap.ker (innerSL ℝ (Lp.const 2 (boundaryPatchMeasure Γ) (1 : ℝ))).toLinearMap

/-- Definitional formula for `TauCeti.l2MeanZeroSubmodule`. -/
theorem l2MeanZeroSubmodule_def (Γ : Set (WithLp 2 (ℝ × E)))
    [IsFiniteMeasure (boundaryPatchMeasure Γ)] : l2MeanZeroSubmodule Γ =
      LinearMap.ker (innerSL ℝ (Lp.const 2 (boundaryPatchMeasure Γ) (1 : ℝ))).toLinearMap := by rfl

@[simp, grind =] theorem mem_l2MeanZeroSubmodule_iff {Γ : Set (WithLp 2 (ℝ × E))}
    [IsFiniteMeasure (boundaryPatchMeasure Γ)] (f : Lp ℝ 2 (boundaryPatchMeasure Γ)) :
    f ∈ l2MeanZeroSubmodule Γ ↔
      ⟪Lp.const 2 (boundaryPatchMeasure Γ) (1 : ℝ), f⟫_ℝ = 0 := by simp [l2MeanZeroSubmodule]

/-- Integral characterization `f \in L_\diamond^2(\Gamma) \iff \int_\Gamma f \, d\mu_\Gamma = 0`. -/
theorem mem_l2MeanZeroSubmodule_iff_integral_eq_zero {Γ : Set (WithLp 2 (ℝ × E))}
    [IsFiniteMeasure (boundaryPatchMeasure Γ)] (f : Lp ℝ 2 (boundaryPatchMeasure Γ)) :
    f ∈ l2MeanZeroSubmodule Γ ↔
      ∫ x, (f : WithLp 2 (ℝ × E) → ℝ) x ∂boundaryPatchMeasure Γ = 0 := by
  rw [mem_l2MeanZeroSubmodule_iff, L2.inner_def]
  have hcongr : ∫ x, ⟪(Lp.const 2 (boundaryPatchMeasure Γ) (1 : ℝ) : _ → ℝ) x, f x⟫_ℝ
        ∂boundaryPatchMeasure Γ = ∫ x, (f : _ → ℝ) x ∂boundaryPatchMeasure Γ :=
    integral_congr_ae <| (Lp.coeFn_const 2 (boundaryPatchMeasure Γ) (1 : ℝ)).mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real, RCLike.re_to_real,
        hx, Function.const_apply, mul_one]
  rw [hcongr]

/-- The mean-free subspace `L_\diamond^2(\Gamma)` is closed in `L^2(\Gamma)`. -/
theorem isClosed_l2MeanZeroSubmodule (Γ : Set (WithLp 2 (ℝ × E)))
    [IsFiniteMeasure (boundaryPatchMeasure Γ)] :
    IsClosed (l2MeanZeroSubmodule Γ : Set (Lp ℝ 2 (boundaryPatchMeasure Γ))) :=
  (innerSL ℝ (Lp.const 2 (boundaryPatchMeasure Γ) (1 : ℝ))).isClosed_ker

/-- `L_\diamond^2(\Gamma)` is a complete real Hilbert space. -/
instance instCompleteSpaceL2MeanZeroSubmodule {Γ : Set (WithLp 2 (ℝ × E))}
    {_ : IsFiniteMeasure (boundaryPatchMeasure Γ)} : CompleteSpace (l2MeanZeroSubmodule Γ) :=
  (isClosed_l2MeanZeroSubmodule Γ).completeSpace_coe

/-- **Infinite-dimensionality of `L^2(\Gamma, \mu_\Gamma)`** when `\dim E \ge 1`. -/
theorem IsOpenBoundaryPatch.not_finiteDimensional_lp [Nontrivial E]
    {Ω Γ : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hΓ : IsOpenBoundaryPatch Ω Γ) (hΩ : Ω.IsLipschitzDomainWith L) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (boundaryPatchMeasure Γ)) := by
  obtain ⟨e, φ, a, b, hc, hpatch_sub⟩ := exists_chart_subset_open_patch hΓ hΩ
  have hUopen : IsOpen (normalGraphEmbedding φ ⁻¹' normalCylinder a b) :=
    (isOpen_normalCylinder a b).preimage hc.lipschitzWith.normalGraphEmbedding.continuous
  have h0U : (0 : E) ∈ normalGraphEmbedding φ ⁻¹' normalCylinder a b := by
    change normalGraphEmbedding φ 0 ∈ normalCylinder a b
    simp [hc.apply_zero, hc.toIsLipschitzChart.height_pos, hc.toIsLipschitzChart.radius_pos]
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUopen 0 h0U
  let B : ℕ → Set E := fun k ↦ ball (0 : E) (r / (k + 1)) \ closedBall (0 : E) (r / (k + 2))
  have hBU (k : ℕ) : B k ⊆ normalGraphEmbedding φ ⁻¹' normalCylinder a b := fun _ hy ↦
    hrU (ball_subset_ball (div_le_self hr.le (by linarith [k.cast_nonneg (α := ℝ)])) hy.1)
  have hBopen (k : ℕ) : IsOpen (B k) := isOpen_ball.sdiff isClosed_closedBall
  have hBne (k : ℕ) : (B k).Nonempty := by
    obtain ⟨v, hv⟩ := exists_norm_eq E (by positivity : 0 ≤ (r / (k + 1) + r / (k + 2)) / 2)
    have hlt := div_lt_div_of_pos_left hr (by positivity : (0 : ℝ) < k + 1)
      (by linarith : (k : ℝ) + 1 < k + 2)
    exact ⟨v, by rw [mem_ball, dist_zero_right, hv]; linarith,
      by rw [mem_closedBall, dist_zero_right, hv, not_le]; linarith⟩
  let patch := frontier Ω ∩ e ⁻¹' normalCylinder a b
  let A : ℕ → Set (WithLp 2 (ℝ × E)) := fun k ↦ patch ∩ (fun x ↦ (e x).snd) ⁻¹' B k
  have hAmeas (k : ℕ) : MeasurableSet (A k) :=
    (measurableSet_frontier_inter_preimage_normalCylinder _ e a b).inter
      (e.measurable_snd_apply (hBopen k).measurableSet)
  refine L2.not_finiteDimensional_of_pairwise_disjoint hAmeas (fun k ↦ ?_)
    (fun k ↦ measure_ne_top (boundaryPatchMeasure Γ) (A k)) ?_
  · rw [boundaryPatchMeasure_def, Measure.restrict_apply (hAmeas k),
      inter_eq_left.2 (inter_subset_left.trans hpatch_sub)]
    have himg : (fun y ↦ e.symm (normalGraphEmbedding φ y)) '' B k ⊆ A k := by
      rintro _ ⟨y, hyB, rfl⟩
      have hmem : e.symm (normalGraphEmbedding φ y) ∈ patch := by
        change e.symm (normalGraphEmbedding φ y) ∈ frontier Ω ∩ e ⁻¹' normalCylinder a b
        rw [← hc.image_boundaryParametrization]; exact ⟨y, hBU k hyB, rfl⟩
      exact ⟨hmem, by simpa using hyB⟩
    exact fun h0 ↦ ((hBopen k).measure_pos volume (hBne k)).ne'
      ((hc.euclideanHausdorffMeasure_image_boundaryParametrization_eq_zero_iff _).1
        (measure_mono_null himg h0))
  · intro j k hjk
    have hdisjB : Disjoint (B j) (B k) := by
      wlog hlt : j < k generalizing j k
      · exact (this hjk.symm ((Nat.lt_or_gt_of_ne hjk).resolve_left hlt)).symm
      refine Set.disjoint_left.2 fun y hyj hyk ↦ hyj.2 (ball_subset_closedBall ?_)
      have hjk' : (j : ℝ) + 2 ≤ k + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1
      exact ball_subset_ball (div_le_div_of_nonneg_left hr.le (by positivity) hjk') hyk.1
    exact Set.disjoint_left.2 fun _ hxj hxk ↦ Set.disjoint_left.1 hdisjB hxj.2 hxk.2

/-- **Infinite-dimensionality of `L_\diamond^2(\Gamma)`** on an open boundary patch when
`\dim E \ge 1`. -/
theorem IsOpenBoundaryPatch.not_finiteDimensional_l2MeanZero [Nontrivial E]
    {Ω Γ : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hΓ : IsOpenBoundaryPatch Ω Γ) (hΩ : Ω.IsLipschitzDomainWith L) :
    ¬ FiniteDimensional ℝ (l2MeanZeroSubmodule Γ) := by
  intro hfd
  let φ := (innerSL ℝ (Lp.const 2 (boundaryPatchMeasure Γ) (1 : ℝ))).toLinearMap
  have : Module.Finite ℝ (Lp ℝ 2 (boundaryPatchMeasure Γ) ⧸ l2MeanZeroSubmodule Γ) :=
    Module.Finite.equiv φ.quotKerEquivRange.symm
  exact hΓ.not_finiteDimensional_lp hΩ
    (@Module.Finite.of_submodule_quotient _ _ _ _ _ (l2MeanZeroSubmodule Γ) hfd this)

/-- **Existence of a `ℕ`-indexed Hilbert basis for `L_\diamond^2(\Gamma)`** when `\dim E \ge 1`. -/
theorem IsOpenBoundaryPatch.nonempty_hilbertBasis_nat [Nontrivial E]
    {Ω Γ : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hΓ : IsOpenBoundaryPatch Ω Γ) (hΩ : Ω.IsLipschitzDomainWith L) :
    Nonempty (HilbertBasis ℕ ℝ (l2MeanZeroSubmodule Γ)) := by
  have : FiniteDimensional ℝ (WithLp 2 (ℝ × E)) :=
    Module.Finite.equiv (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toLinearEquiv
  have : ProperSpace (WithLp 2 (ℝ × E)) := FiniteDimensional.proper ℝ (WithLp 2 (ℝ × E))
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨w, b, hb_coe⟩ := exists_hilbertBasis ℝ (l2MeanZeroSubmodule Γ)
  let U : w → Set (Lp ℝ 2 (boundaryPatchMeasure Γ)) :=
    fun x ↦ ball ((x : l2MeanZeroSubmodule Γ) : Lp ℝ 2 (boundaryPatchMeasure Γ)) (1 / 2)
  have hdisj : Pairwise (Disjoint on U) := fun x y hxy ↦ by
    refine ball_disjoint_ball ?_; have horth : ⟪b x, b y⟫_ℝ = 0 := b.orthonormal.2 hxy
    have hdist_sq : dist ((x : l2MeanZeroSubmodule Γ) : Lp ℝ 2 (boundaryPatchMeasure Γ))
        ((y : l2MeanZeroSubmodule Γ) : Lp ℝ 2 (boundaryPatchMeasure Γ)) ^ 2 = 2 := by
      rw [dist_eq_norm, ← Submodule.coe_sub, Submodule.norm_coe, ← congrFun hb_coe x,
        ← congrFun hb_coe y, @norm_sub_sq ℝ, b.orthonormal.1 x, b.orthonormal.1 y, horth]; norm_num
    nlinarith [dist_nonneg (x := ((x : l2MeanZeroSubmodule Γ) : Lp ℝ 2 (boundaryPatchMeasure Γ)))
      (y := ((y : l2MeanZeroSubmodule Γ) : Lp ℝ 2 (boundaryPatchMeasure Γ)))]
  have : Countable w := hdisj.countable_of_isOpen_disjoint
    (fun _ ↦ isOpen_ball) (fun _ ↦ nonempty_ball.2 (by norm_num))
  have : Infinite w := by
    rw [← not_finite_iff_infinite]; intro hfin; have := Fintype.ofFinite w
    exact hΓ.not_finiteDimensional_l2MeanZero hΩ
      (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := w)
  exact ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective)
    (by rw [e.surjective.range_comp, b.dense_span])⟩
end BoundaryPatchMeasure

section PatchTraceAndConductorSpaces
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

private lemma restrict_frontier_eq_patchMeasure {S Γ : Set (WithLp 2 (ℝ × E))}
    (hΓ : Γ ⊆ frontier S) (hΓm : MeasurableSet Γ) :
    ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier S)).restrict Γ =
      boundaryPatchMeasure Γ :=
  ((Measure.restrict_restrict hΓm).trans
    (congrArg _ (Set.inter_eq_self_of_subset_left hΓ))).trans (boundaryPatchMeasure_def Γ).symm

/-- **Boundary-patch Sobolev trace operator** `\gamma_\Gamma : H^1(\Omega) \to L^2(\Gamma)`
obtained by restricting `TauCeti.W1p.frontierTrace`. -/
def patchTraceL (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    {Γ : Set (WithLp 2 (ℝ × E))} (hΓ : Γ ⊆ frontier (SetLike.coe Ω)) (hΓm : MeasurableSet Γ) :
    W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (boundaryPatchMeasure Γ) :=
  (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (restrict_frontier_eq_patchMeasure hΓ hΓm)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((LpToLpRestrictCLM (WithLp 2 (ℝ × E)) ℝ ℝ
        ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (SetLike.coe Ω)))
        2 Γ).comp (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb))

section PatchTraceLemmas
variable (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))

/-- Almost-everywhere agreement on `\Gamma` between `patchTraceL` and `W1p.frontierTrace`. -/
theorem patchTraceL_coeFn_ae {Γ : Set (WithLp 2 (ℝ × E))}
    (hΓ : Γ ⊆ frontier (SetLike.coe Ω)) (hΓm : MeasurableSet Γ) (u : W1p volume Ω 2) :
    (patchTraceL hΩ hb hΓ hΓm u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[boundaryPatchMeasure Γ]
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u := by
  let σΩ := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (SetLike.coe Ω))
  have heq := restrict_frontier_eq_patchMeasure hΓ hΓm
  let g := LpToLpRestrictCLM (WithLp 2 (ℝ × E)) ℝ ℝ σΩ 2 Γ
    (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u)
  have hcast : (patchTraceL hΩ hb hΓ hΓm u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[boundaryPatchMeasure Γ]
      (g : WithLp 2 (ℝ × E) → ℝ) := Eventually.of_forall (coeFn_castLpₗᵢ heq g)
  refine hcast.trans ?_
  rw [← heq]; exact LpToLpRestrictCLM_coeFn (μ := σΩ) (p := 2) ℝ Γ _

/-- **Compactness of the boundary-patch trace operator** `patchTraceL`. -/
theorem isCompactOperator_patchTraceL {Γ : Set (WithLp 2 (ℝ × E))}
    (hΓ : Γ ⊆ frontier (SetLike.coe Ω)) (hΓm : MeasurableSet Γ) :
    IsCompactOperator (patchTraceL hΩ hb hΓ hΓm) := by
  let σΩ := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (SetLike.coe Ω))
  have heq := restrict_frontier_eq_patchMeasure hΓ hΓm
  let R : Lp ℝ 2 σΩ →L[ℝ] Lp ℝ 2 (boundaryPatchMeasure Γ) :=
    (castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) heq).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (LpToLpRestrictCLM (WithLp 2 (ℝ × E)) ℝ ℝ σΩ 2 Γ)
  have hcomp : patchTraceL hΩ hb hΓ hΓm =
      R.comp (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb) := by ext u; rfl
  rw [hcomp]; exact (W1p.isCompactOperator_frontierTrace hΩ hb).clm_comp R

/-- **Boundary-patch trace of a function continuous up to `\overline{\Omega}`**. -/
theorem patchTraceL_ae_eq_of_continuousOn {Γ : Set (WithLp 2 (ℝ × E))}
    (hΓ : Γ ⊆ frontier (SetLike.coe Ω)) (hΓm : MeasurableSet Γ) {u : W1p volume Ω 2}
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : ContinuousOn f (closure (SetLike.coe Ω)))
    (hu : W1p.value u =ᵐ[volume.restrict (SetLike.coe Ω)] f) :
    (patchTraceL hΩ hb hΓ hΓm u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[boundaryPatchMeasure Γ] f :=
  (patchTraceL_coeFn_ae hΩ hb hΓ hΓm u).trans <|
    (W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb hf hu).filter_mono
      (ae_mono (by rw [boundaryPatchMeasure_def]; exact Measure.restrict_mono hΓ le_rfl))

/-- **Compatibility of `patchTraceL` with domain restriction** to `U \le \Omega`. -/
theorem patchTraceL_comp_restrictL {U : Opens (WithLp 2 (ℝ × E))} {L' : ℝ≥0}
    (hUΩ : U ≤ Ω) (hU : (SetLike.coe U).IsLipschitzDomainWith L')
    (hbU : IsBounded (SetLike.coe U)) {Γ : Set (WithLp 2 (ℝ × E))}
    (hΓ : Γ ⊆ frontier (SetLike.coe Ω)) (hΓU : Γ ⊆ frontier (SetLike.coe U))
    (hΓm : MeasurableSet Γ) :
    (patchTraceL hU hbU hΓU hΓm).comp (W1p.restrictL hUΩ) = patchTraceL hΩ hb hΓ hΓm := by
  refine DFunLike.coe_injective <|
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top hΩ hb).equalizer
      ((patchTraceL hU hbU hΓU hΓm).comp (W1p.restrictL hUΩ)).continuous
      (patchTraceL hΩ hb hΓ hΓm).continuous (funext fun φ ↦ ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    W1p.restrictL_restrictL (le_top : Ω ≤ ⊤) hUΩ]
  exact Lp.ext <|
    (patchTraceL_ae_eq_of_continuousOn hU hbU hΓU hΓm φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)).trans
      (patchTraceL_ae_eq_of_continuousOn hΩ hb hΓ hΓm φ.continuous.continuousOn
        (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)).symm
end PatchTraceLemmas

section MeanZeroSubspaces
variable {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]

/-- **`\Gamma`-mean-free Sobolev subspace** `H_\diamond^1(\Omega)` of `H^1(\Omega)`. -/
def h1MeanZeroSubmodule (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L)
    (hb : IsBounded (SetLike.coe Ω)) (hΓ : Γ ⊆ frontier (SetLike.coe Ω)) (hΓm : MeasurableSet Γ) :
    Submodule ℝ (W1p volume Ω 2) :=
  LinearMap.ker ((innerSL ℝ (Lp.const 2 (boundaryPatchMeasure Γ) (1 : ℝ))).comp
    (patchTraceL hΩ hb hΓ hΓm)).toLinearMap

section H1MeanZeroLemmas
variable (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
  (hΓ : Γ ⊆ frontier (SetLike.coe Ω)) (hΓm : MeasurableSet Γ)
/-- Definitional formula for `TauCeti.h1MeanZeroSubmodule`. -/
theorem h1MeanZeroSubmodule_def : h1MeanZeroSubmodule hΩ hb hΓ hΓm =
    LinearMap.ker ((innerSL ℝ (Lp.const 2 (boundaryPatchMeasure Γ) (1 : ℝ))).comp
      (patchTraceL hΩ hb hΓ hΓm)).toLinearMap := by rfl

@[simp, grind =] theorem mem_h1MeanZeroSubmodule_iff (u : W1p volume Ω 2) :
    u ∈ h1MeanZeroSubmodule hΩ hb hΓ hΓm ↔
      ⟪Lp.const 2 (boundaryPatchMeasure Γ) (1 : ℝ), patchTraceL hΩ hb hΓ hΓm u⟫_ℝ = 0 := by
  simp [h1MeanZeroSubmodule]

/-- Membership in `H_\diamond^1(\Omega)` iff `\gamma_\Gamma u \in L_\diamond^2(\Gamma)`. -/
theorem mem_h1MeanZeroSubmodule_iff_patchTraceL_mem (u : W1p volume Ω 2) :
    u ∈ h1MeanZeroSubmodule hΩ hb hΓ hΓm ↔ patchTraceL hΩ hb hΓ hΓm u ∈ l2MeanZeroSubmodule Γ := by
  rw [mem_h1MeanZeroSubmodule_iff, mem_l2MeanZeroSubmodule_iff]

/-- Integral characterization of `H_\diamond^1(\Omega)`. -/
theorem mem_h1MeanZeroSubmodule_iff_integral_eq_zero (u : W1p volume Ω 2) :
    u ∈ h1MeanZeroSubmodule hΩ hb hΓ hΓm ↔
      ∫ x, (patchTraceL hΩ hb hΓ hΓm u : WithLp 2 (ℝ × E) → ℝ) x ∂boundaryPatchMeasure Γ = 0 := by
  rw [mem_h1MeanZeroSubmodule_iff_patchTraceL_mem, mem_l2MeanZeroSubmodule_iff_integral_eq_zero]

/-- The subspace `H_\diamond^1(\Omega)` is closed in `H^1(\Omega)`. -/
theorem isClosed_h1MeanZeroSubmodule :
    IsClosed (h1MeanZeroSubmodule hΩ hb hΓ hΓm : Set (W1p volume Ω 2)) :=
  ((innerSL ℝ (Lp.const 2 (boundaryPatchMeasure Γ) (1 : ℝ))).comp
    (patchTraceL hΩ hb hΓ hΓm)).isClosed_ker
end H1MeanZeroLemmas

/-- `H_\diamond^1(\Omega)` is a complete real Hilbert space. -/
instance instCompleteSpaceH1MeanZeroSubmodule {hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L}
    {hb : IsBounded (SetLike.coe Ω)} {hΓ : Γ ⊆ frontier (SetLike.coe Ω)} {hΓm : MeasurableSet Γ} :
    CompleteSpace (h1MeanZeroSubmodule hΩ hb hΓ hΓm) :=
  (isClosed_h1MeanZeroSubmodule hΩ hb hΓ hΓm).completeSpace_coe

/-- **Perfectly conducting inclusion trial space**
`H_{\diamond, D}^1(\Omega) = \{u \in H_\diamond^1(\Omega) : \nabla(u|_D) = 0\}` as a closed linear
subspace of `H^1(\Omega)`. -/
def h1ConductorSubmodule (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L)
    (hb : IsBounded (SetLike.coe Ω)) (hΓ : Γ ⊆ frontier (SetLike.coe Ω)) (hΓm : MeasurableSet Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω) :
    Submodule ℝ (W1p volume Ω 2) :=
  h1MeanZeroSubmodule hΩ hb hΓ hΓm ⊓
    LinearMap.ker ((W1p.gradientL (mu := volume) (Omega := D) (p := 2)).comp
      (W1p.restrictL hD)).toLinearMap

section H1ConductorLemmas
variable (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
  (hΓ : Γ ⊆ frontier (SetLike.coe Ω)) (hΓm : MeasurableSet Γ)
  (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω)
/-- Definitional formula for `TauCeti.h1ConductorSubmodule`. -/
theorem h1ConductorSubmodule_def : h1ConductorSubmodule hΩ hb hΓ hΓm D hD =
    h1MeanZeroSubmodule hΩ hb hΓ hΓm ⊓
      LinearMap.ker ((W1p.gradientL (mu := volume) (Omega := D) (p := 2)).comp
        (W1p.restrictL hD)).toLinearMap := by rfl

/-- Every element of `H_{\diamond, D}^1(\Omega)` belongs to `H_\diamond^1(\Omega)`. -/
theorem h1ConductorSubmodule_le :
    h1ConductorSubmodule hΩ hb hΓ hΓm D hD ≤ h1MeanZeroSubmodule hΩ hb hΓ hΓm :=
  inf_le_left

@[simp, grind =] theorem mem_h1ConductorSubmodule_iff (u : W1p volume Ω 2) :
    u ∈ h1ConductorSubmodule hΩ hb hΓ hΓm D hD ↔
      ⟪Lp.const 2 (boundaryPatchMeasure Γ) (1 : ℝ), patchTraceL hΩ hb hΓ hΓm u⟫_ℝ = 0 ∧
        W1p.gradient (W1p.restrictL hD u) = 0 := by
  simp [h1ConductorSubmodule]

/-- Membership in `H_{\diamond, D}^1(\Omega)` in terms of `H_\diamond^1(\Omega)` and vanishing weak
gradient on `D`. -/
theorem mem_h1ConductorSubmodule_iff_mem_h1MeanZero (u : W1p volume Ω 2) :
    u ∈ h1ConductorSubmodule hΩ hb hΓ hΓm D hD ↔
      u ∈ h1MeanZeroSubmodule hΩ hb hΓ hΓm ∧ W1p.gradient (W1p.restrictL hD u) = 0 := by
  simp [h1ConductorSubmodule]

/-- The conductor subspace `H_{\diamond, D}^1(\Omega)` is closed in `H^1(\Omega)`. -/
theorem isClosed_h1ConductorSubmodule :
    IsClosed (h1ConductorSubmodule hΩ hb hΓ hΓm D hD : Set (W1p volume Ω 2)) :=
  (isClosed_h1MeanZeroSubmodule hΩ hb hΓ hΓm).inter
    ((W1p.gradientL (mu := volume) (Omega := D) (p := 2)).comp
      (W1p.restrictL hD)).isClosed_ker

/-- **Mean-free conductor trace operator**
`\gamma_{\Gamma, D} : H_{\diamond, D}^1(\Omega) \to L_\diamond^2(\Gamma)`. -/
def meanZeroConductorTraceL : h1ConductorSubmodule hΩ hb hΓ hΓm D hD →L[ℝ] l2MeanZeroSubmodule Γ :=
  ContinuousLinearMap.codRestrict
    ((patchTraceL hΩ hb hΓ hΓm).comp (h1ConductorSubmodule hΩ hb hΓ hΓm D hD).subtypeL)
    (l2MeanZeroSubmodule Γ)
    fun u ↦ (mem_h1MeanZeroSubmodule_iff_patchTraceL_mem hΩ hb hΓ hΓm u.1).1
      (h1ConductorSubmodule_le hΩ hb hΓ hΓm D hD u.2)

/-- Definitional formula for `TauCeti.meanZeroConductorTraceL`. -/
theorem meanZeroConductorTraceL_def : meanZeroConductorTraceL hΩ hb hΓ hΓm D hD =
    ContinuousLinearMap.codRestrict
      ((patchTraceL hΩ hb hΓ hΓm).comp (h1ConductorSubmodule hΩ hb hΓ hΓm D hD).subtypeL)
      (l2MeanZeroSubmodule Γ)
      fun u ↦ (mem_h1MeanZeroSubmodule_iff_patchTraceL_mem hΩ hb hΓ hΓm u.1).1
        (h1ConductorSubmodule_le hΩ hb hΓ hΓm D hD u.2) := by rfl

@[simp, grind =] theorem coe_meanZeroConductorTraceL_apply
    (u : h1ConductorSubmodule hΩ hb hΓ hΓm D hD) :
    ((meanZeroConductorTraceL hΩ hb hΓ hΓm D hD u : l2MeanZeroSubmodule Γ) :
      Lp ℝ 2 (boundaryPatchMeasure Γ)) = patchTraceL hΩ hb hΓ hΓm u.1 := by rfl

/-- **Compactness of `meanZeroConductorTraceL`** into `L_\diamond^2(\Gamma)`. -/
theorem isCompactOperator_meanZeroConductorTraceL :
    IsCompactOperator (meanZeroConductorTraceL hΩ hb hΓ hΓm D hD) :=
  ((isCompactOperator_patchTraceL hΩ hb hΓ hΓm).comp_clm
    (h1ConductorSubmodule hΩ hb hΓ hΓm D hD).subtypeL).codRestrict
    (fun u ↦ (mem_h1MeanZeroSubmodule_iff_patchTraceL_mem hΩ hb hΓ hΓm u.1).1
      (h1ConductorSubmodule_le hΩ hb hΓ hΓm D hD u.2))
    (isClosed_l2MeanZeroSubmodule Γ)
end H1ConductorLemmas

/-- Every element of `h1ConductorSubmodule` has a.e. vanishing weak gradient on `D`. -/
theorem gradient_ae_eq_zero_of_mem_h1ConductorSubmodule
    {hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L} {hb : IsBounded (SetLike.coe Ω)}
    {hΓ : Γ ⊆ frontier (SetLike.coe Ω)} {hΓm : MeasurableSet Γ}
    {D : Opens (WithLp 2 (ℝ × E))} {hD : D ≤ Ω} (u : h1ConductorSubmodule hΩ hb hΓ hΓm D hD) :
    W1p.gradient u.1 =ᵐ[volume.restrict (SetLike.coe D)] 0 := by
  have hg0 : W1p.gradient (W1p.restrictL hD u.1) = 0 :=
    ((mem_h1ConductorSubmodule_iff hΩ hb hΓ hΓm D hD u.1).1 u.2).2
  refine (W1p.gradient_restrictL_ae hD u.1).symm.trans ?_; rw [hg0]; exact Lp.coeFn_zero _ 2 _

@[simp] theorem h1ConductorSubmodule_bot (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L)
    (hb : IsBounded (SetLike.coe Ω)) (hΓ : Γ ⊆ frontier (SetLike.coe Ω)) (hΓm : MeasurableSet Γ) :
    h1ConductorSubmodule hΩ hb hΓ hΓm ⊥ bot_le = h1MeanZeroSubmodule hΩ hb hΓ hΓm := by
  rw [h1ConductorSubmodule_def, inf_eq_left]; intro u _
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    W1p.gradientL_apply, Lp.eq_zero_iff_ae_eq_zero, Filter.EventuallyEq, ae_iff]
  simp

/-- `H_{\diamond, D}^1(\Omega)` is a complete real Hilbert space. -/
instance instCompleteSpaceH1ConductorSubmodule
    {hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L} {hb : IsBounded (SetLike.coe Ω)}
    {hΓ : Γ ⊆ frontier (SetLike.coe Ω)} {hΓm : MeasurableSet Γ}
    {D : Opens (WithLp 2 (ℝ × E))} {hD : D ≤ Ω} :
    CompleteSpace (h1ConductorSubmodule hΩ hb hΓ hΓm D hD) :=
  (isClosed_h1ConductorSubmodule hΩ hb hΓ hΓm D hD).completeSpace_coe
end MeanZeroSubspaces
end PatchTraceAndConductorSpaces

/-! ### 3. Conductivity bilinear form and local Neumann-to-Dirichlet operator -/

section EllipticConductivity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Uniformly elliptic and bounded conductivity on `S`**: `\sigma` is a.e. strongly measurable on
`S` and satisfies `0 < \sigma_0 \le \sigma(x) \le M_\sigma` for a.e. `x \in S`. -/
def IsEllipticConductivityOn (S : Set (WithLp 2 (ℝ × E)))
    (σ : WithLp 2 (ℝ × E) → ℝ) (σ₀ Mσ : ℝ) : Prop :=
  0 < σ₀ ∧ σ₀ ≤ Mσ ∧ AEStronglyMeasurable σ (volume.restrict S) ∧
    ∀ᵐ x ∂volume.restrict S, σ₀ ≤ σ x ∧ σ x ≤ Mσ

/-- Definitional formula for `PaperLib.ImpedanceTomography.IsEllipticConductivityOn`. -/
theorem isEllipticConductivityOn_def (S : Set (WithLp 2 (ℝ × E)))
    (σ : WithLp 2 (ℝ × E) → ℝ) (σ₀ Mσ : ℝ) :
    IsEllipticConductivityOn S σ σ₀ Mσ = (0 < σ₀ ∧ σ₀ ≤ Mσ ∧
      AEStronglyMeasurable σ (volume.restrict S) ∧
      ∀ᵐ x ∂volume.restrict S, σ₀ ≤ σ x ∧ σ x ≤ Mσ) := by rfl

@[grind =] theorem isEllipticConductivityOn_iff (S : Set (WithLp 2 (ℝ × E)))
    (σ : WithLp 2 (ℝ × E) → ℝ) (σ₀ Mσ : ℝ) :
    IsEllipticConductivityOn S σ σ₀ Mσ ↔ 0 < σ₀ ∧ σ₀ ≤ Mσ ∧
      AEStronglyMeasurable σ (volume.restrict S) ∧
      ∀ᵐ x ∂volume.restrict S, σ₀ ≤ σ x ∧ σ x ≤ Mσ := by rfl

/-- Essential boundedness `\sigma \in L^\infty(S)` of an elliptic conductivity on `S`. -/
theorem IsEllipticConductivityOn.memLp_top {S : Set (WithLp 2 (ℝ × E))}
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ} (hσ : IsEllipticConductivityOn S σ σ₀ Mσ) :
    MemLp σ ⊤ (volume.restrict S) :=
  memLp_top_of_bound hσ.2.2.1 Mσ <| hσ.2.2.2.mono fun _ hx ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (hσ.1.trans_le hx.1)]; exact hx.2

/-- Essential boundedness `\mathbf{1}_S \sigma \in L^\infty(\mathbb{R} \times E)` when `S` is
measurable and `\sigma` is elliptic on `S`. -/
theorem IsEllipticConductivityOn.memLp_indicator_top {S : Set (WithLp 2 (ℝ × E))}
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn S σ σ₀ Mσ) (hS : MeasurableSet S) :
    MemLp (S.indicator σ) ⊤ volume :=
  (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hσ.memLp_top

/-- Restricting an elliptic conductivity from `T` to `S \subseteq T` preserves the bounds. -/
theorem IsEllipticConductivityOn.mono {S T : Set (WithLp 2 (ℝ × E))}
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn T σ σ₀ Mσ) (hST : S ⊆ T) : IsEllipticConductivityOn S σ σ₀ Mσ :=
  ⟨hσ.1, hσ.2.1, hσ.2.2.1.mono_measure (Measure.restrict_mono hST le_rfl),
    ae_restrict_of_ae_restrict_of_subset hST hσ.2.2.2⟩

/-- Every positive constant `c > 0` defines an elliptic conductivity on any set `S`. -/
theorem isEllipticConductivityOn_const (S : Set (WithLp 2 (ℝ × E))) {c : ℝ} (hc : 0 < c) :
    IsEllipticConductivityOn S (fun _ ↦ c) c c :=
  ⟨hc, le_rfl, aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
end EllipticConductivity

section ConductivityFormAndND

private lemma smul_innerSL_apply_vec {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (r : ℝ) (u v : J) :
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (E := J))) r) u v = r * ⟪u, v⟫_ℝ := by
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply]

private lemma lpBilinearForm_smul_inner_eq {X J : Type*} [MeasurableSpace X]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] {μ : Measure X} {w : X → ℝ}
    (hw : MemLp w ⊤ μ) (U V : Lp J 2 μ) :
    lpBilinearMap μ
      ((((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (E := J))).comp_memLp' hw).toLp _) U V =
      ∫ x, w x * ⟪U x, V x⟫_ℝ ∂μ := by
  rw [lpBilinearMap_apply]
  refine integral_congr_ae <| ((((ContinuousLinearMap.id ℝ ℝ).smulRight
    (innerSL ℝ (E := J))).comp_memLp' hw).coeFn_toLp).mono fun _ hx ↦ ?_
  dsimp only; rw [hx, Function.comp_apply, smul_innerSL_apply_vec]

private lemma integrable_mul_inner_memLp {X J : Type*} [MeasurableSpace X]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] {μ : Measure X} {w : X → ℝ}
    (hw : MemLp w ⊤ μ) (U V : Lp J 2 μ) : Integrable (fun x ↦ w x * ⟪U x, V x⟫_ℝ) μ :=
  ((((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (E := J))).comp_memLp'
    hw).integrable_bilinear_apply (Lp.memLp U) (Lp.memLp V)).congr <|
    Eventually.of_forall fun _ ↦ by dsimp only; rw [Function.comp_apply, smul_innerSL_apply_vec]

section W1pConductivityForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Ambient `H^1(\Omega)` conductivity bilinear form** integrating
`\sigma \langle \nabla u, \nabla v \rangle` over `\Omega \setminus D` for `u, v \in H^1(\Omega)`. -/
def w1pConductivityFormL (Ω D : Opens (WithLp 2 (ℝ × E))) {σ : WithLp 2 (ℝ × E) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (SetLike.coe Ω \ SetLike.coe D))) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (lpBilinearMap (volume.restrict (SetLike.coe Ω))
    ((((ContinuousLinearMap.id ℝ ℝ).smulRight
      (innerSL ℝ (E := WithLp 2 (ℝ × E)))).comp_memLp'
        (((memLp_indicator_iff_restrict
          (Ω.isOpen.measurableSet.diff D.isOpen.measurableSet).nullMeasurableSet).2
            hσ).mono_measure Measure.restrict_le_self)).toLp _)).bilinearComp
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))

/-- Definitional formula for `TauCeti.w1pConductivityFormL` in terms of `TauCeti.lpBilinearForm`. -/
theorem w1pConductivityFormL_def (Ω D : Opens (WithLp 2 (ℝ × E))) {σ : WithLp 2 (ℝ × E) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (SetLike.coe Ω \ SetLike.coe D))) :
    w1pConductivityFormL Ω D hσ =
      (lpBilinearMap (volume.restrict (SetLike.coe Ω))
        ((((ContinuousLinearMap.id ℝ ℝ).smulRight
          (innerSL ℝ (E := WithLp 2 (ℝ × E)))).comp_memLp'
            (((memLp_indicator_iff_restrict
              (Ω.isOpen.measurableSet.diff D.isOpen.measurableSet).nullMeasurableSet).2
                hσ).mono_measure Measure.restrict_le_self)).toLp _)).bilinearComp
        (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
        (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) := by rfl

@[simp, grind =] theorem w1pConductivityFormL_apply (Ω D : Opens (WithLp 2 (ℝ × E)))
    {σ : WithLp 2 (ℝ × E) → ℝ} (hσ : MemLp σ ⊤ (volume.restrict (SetLike.coe Ω \ SetLike.coe D)))
    (u v : W1p volume Ω 2) :
    w1pConductivityFormL Ω D hσ u v =
      ∫ x in SetLike.coe Ω \ SetLike.coe D, σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
  let S := SetLike.coe Ω \ SetLike.coe D
  have hS : MeasurableSet S := Ω.isOpen.measurableSet.diff D.isOpen.measurableSet
  have hσ_ind : MemLp (S.indicator σ) ⊤ (volume.restrict (SetLike.coe Ω)) :=
    ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hσ).mono_measure Measure.restrict_le_self
  rw [w1pConductivityFormL, ContinuousLinearMap.bilinearComp_apply,
    W1p.gradientL_apply, W1p.gradientL_apply, lpBilinearForm_smul_inner_eq hσ_ind]
  have hind : (fun x ↦ S.indicator σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) =
      S.indicator (fun x ↦ σ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [hind, setIntegral_indicator hS, inter_eq_self_of_subset_right sdiff_subset]

/-- Quantitative upper bound `|w1pConductivityFormL \Omega D h\sigma u v| \le M_\sigma \|u\| \|v\|`
on `H^1(\Omega)`. -/
theorem abs_w1pConductivityFormL_le (Ω D : Opens (WithLp 2 (ℝ × E)))
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ) (u v : W1p volume Ω 2) :
    |w1pConductivityFormL Ω D hσ.memLp_top u v| ≤ Mσ * ‖u‖ * ‖v‖ := by
  let S := SetLike.coe Ω \ SetLike.coe D; let μΩ := volume.restrict (SetLike.coe Ω)
  have hS : MeasurableSet S := Ω.isOpen.measurableSet.diff D.isOpen.measurableSet
  have hMσ_nn : 0 ≤ Mσ := hσ.1.le.trans hσ.2.1
  have hσ_ind : MemLp (S.indicator σ) ⊤ μΩ :=
    (hσ.memLp_indicator_top hS).mono_measure Measure.restrict_le_self
  have haeS : ∀ᵐ x ∂volume, x ∈ S → |σ x| ≤ Mσ := (ae_restrict_iff' hS).1 <|
    hσ.2.2.2.mono fun _ hx ↦ by rw [abs_of_pos (hσ.1.trans_le hx.1)]; exact hx.2
  have hbd : ∀ᵐ x ∂μΩ, |S.indicator σ x| ≤ Mσ := (ae_restrict_of_ae haeS).mono fun x hx ↦ by
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]; exact hx hxS
    · rw [indicator_of_notMem hxS, abs_zero]; exact hMσ_nn
  let U := W1p.gradient u; let V := W1p.gradient v
  let UN : Lp ℝ 2 μΩ := (Lp.memLp U).norm.toLp _; let VN : Lp ℝ 2 μΩ := (Lp.memLp V).norm.toLp _
  have hnorm (W : Lp (WithLp 2 (ℝ × E)) 2 μΩ) : ‖(Lp.memLp W).norm.toLp _‖ = ‖W‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable W), ← Lp.norm_def]
  have hae_prod : (fun x ↦ ⟪UN x, VN x⟫_ℝ) =ᵐ[μΩ] fun x ↦ ‖U x‖ * ‖V x‖ := by
    filter_upwards [(Lp.memLp U).norm.coeFn_toLp, (Lp.memLp V).norm.coeFn_toLp] with x hUx hVx
    rw [real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real, RCLike.re_to_real,
      hUx, hVx, mul_comm]
  have hind_eq : w1pConductivityFormL Ω D hσ.memLp_top u v =
      ∫ x, S.indicator σ x * ⟪U x, V x⟫_ℝ ∂μΩ := by
    rw [w1pConductivityFormL_apply]
    have hind : (fun x ↦ S.indicator σ x * ⟪U x, V x⟫_ℝ) =
        S.indicator (fun x ↦ σ x * ⟪U x, V x⟫_ℝ) := by ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [hind, setIntegral_indicator hS, inter_eq_self_of_subset_right sdiff_subset]
  rw [hind_eq]
  calc |∫ x, S.indicator σ x * ⟪U x, V x⟫_ℝ ∂μΩ|
      = ‖∫ x, S.indicator σ x * ⟪U x, V x⟫_ℝ ∂μΩ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖S.indicator σ x * ⟪U x, V x⟫_ℝ‖ ∂μΩ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, Mσ * (‖U x‖ * ‖V x‖) ∂μΩ := by
        refine integral_mono_ae (integrable_mul_inner_memLp hσ_ind U V).norm
          (((L2.integrable_inner (𝕜 := ℝ) UN VN).congr hae_prod).const_mul Mσ) ?_
        filter_upwards [hbd] with x hx; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hx (abs_real_inner_le_norm (U x) (V x)) (abs_nonneg _) hMσ_nn
    _ = Mσ * ⟪UN, VN⟫_ℝ := by rw [integral_const_mul, L2.inner_def, integral_congr_ae hae_prod]
    _ ≤ Mσ * (‖UN‖ * ‖VN‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm UN VN) hMσ_nn
    _ = Mσ * ‖U‖ * ‖V‖ := by rw [hnorm U, hnorm V, mul_assoc]
    _ ≤ Mσ * ‖u‖ * ‖v‖ := mul_le_mul
        (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) hMσ_nn)
        (W1p.norm_gradient_le v) (norm_nonneg _) (mul_nonneg hMσ_nn (norm_nonneg _))
end W1pConductivityForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]

section ConductivityForm
variable (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
  (hΓ : Γ ⊆ frontier (SetLike.coe Ω)) (hΓm : MeasurableSet Γ)
  (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω)

/-- **Conductivity bilinear form** `\mathcal{B}_{\sigma, D}(u, v)` integrating
`\sigma \langle \nabla u, \nabla v \rangle` over `\Omega \setminus D` on
`H_{\diamond, D}^1(\Omega)`. -/
def conductivityFormL {σ : WithLp 2 (ℝ × E) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (SetLike.coe Ω \ SetLike.coe D))) :
    h1ConductorSubmodule hΩ hb hΓ hΓm D hD →L[ℝ]
      h1ConductorSubmodule hΩ hb hΓ hΓm D hD →L[ℝ] ℝ :=
  (w1pConductivityFormL Ω D hσ).bilinearComp
    (h1ConductorSubmodule hΩ hb hΓ hΓm D hD).subtypeL
    (h1ConductorSubmodule hΩ hb hΓ hΓm D hD).subtypeL

/-- Definitional formula for `TauCeti.conductivityFormL` via `TauCeti.w1pConductivityFormL`. -/
theorem conductivityFormL_def {σ : WithLp 2 (ℝ × E) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (SetLike.coe Ω \ SetLike.coe D))) :
    conductivityFormL hΩ hb hΓ hΓm D hD hσ =
      (w1pConductivityFormL Ω D hσ).bilinearComp
        (h1ConductorSubmodule hΩ hb hΓ hΓm D hD).subtypeL
        (h1ConductorSubmodule hΩ hb hΓ hΓm D hD).subtypeL := by rfl

@[simp, grind =] theorem conductivityFormL_apply {σ : WithLp 2 (ℝ × E) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (SetLike.coe Ω \ SetLike.coe D)))
    (u v : h1ConductorSubmodule hΩ hb hΓ hΓm D hD) :
    conductivityFormL hΩ hb hΓ hΓm D hD hσ u v =
      ∫ x in SetLike.coe Ω \ SetLike.coe D, σ x * ⟪W1p.gradient u.1 x, W1p.gradient v.1 x⟫_ℝ :=
  w1pConductivityFormL_apply Ω D hσ u.1 v.1

/-- When `\sigma \in L^\infty(\Omega)`, `conductivityFormL` equals the integral over `\Omega` since
`\nabla u = 0` a.e. on `D`. -/
theorem conductivityFormL_eq_setIntegral_domain {σ : WithLp 2 (ℝ × E) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (SetLike.coe Ω)))
    (u v : h1ConductorSubmodule hΩ hb hΓ hΓm D hD) :
    conductivityFormL hΩ hb hΓ hΓm D hD
        (hσ.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)) u v =
      ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient u.1 x, W1p.gradient v.1 x⟫_ℝ := by
  let F : WithLp 2 (ℝ × E) → ℝ := fun x ↦ σ x * ⟪W1p.gradient u.1 x, W1p.gradient v.1 x⟫_ℝ
  have hint : IntegrableOn F (SetLike.coe Ω) volume :=
    integrable_mul_inner_memLp hσ (W1p.gradient u.1) (W1p.gradient v.1)
  have hDzero : ∫ x in SetLike.coe D, F x = 0 := integral_eq_zero_of_ae <|
    (gradient_ae_eq_zero_of_mem_h1ConductorSubmodule u).mono fun _ hux ↦ by dsimp [F]; simp [hux]
  have hsplit := setIntegral_union (f := F) disjoint_sdiff_left D.isOpen.measurableSet
    (hint.mono_set sdiff_subset) (hint.mono_set hD)
  rw [sdiff_union_of_subset hD, hDzero, add_zero] at hsplit
  exact (conductivityFormL_apply hΩ hb hΓ hΓm D hD
    (hσ.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)) u v).trans hsplit.symm

/-- Symmetry of `conductivityFormL` on `H_{\diamond, D}^1(\Omega)`. -/
theorem conductivityFormL_symm {σ : WithLp 2 (ℝ × E) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (SetLike.coe Ω \ SetLike.coe D)))
    (u v : h1ConductorSubmodule hΩ hb hΓ hΓm D hD) :
    conductivityFormL hΩ hb hΓ hΓm D hD hσ u v = conductivityFormL hΩ hb hΓ hΓm D hD hσ v u :=
  (conductivityFormL_apply hΩ hb hΓ hΓm D hD hσ u v).trans <|
    (integral_congr_ae <| Eventually.of_forall fun x ↦
      congrArg (σ x * ·) (real_inner_comm (W1p.gradient v.1 x) (W1p.gradient u.1 x))).trans
      (conductivityFormL_apply hΩ hb hΓ hΓm D hD hσ v u).symm

/-- Diagonal energy formula for `conductivityFormL`. -/
theorem conductivityFormL_self_eq {σ : WithLp 2 (ℝ × E) → ℝ}
    (hσ : MemLp σ ⊤ (volume.restrict (SetLike.coe Ω \ SetLike.coe D)))
    (u : h1ConductorSubmodule hΩ hb hΓ hΓm D hD) :
    conductivityFormL hΩ hb hΓ hΓm D hD hσ u u =
      ∫ x in SetLike.coe Ω \ SetLike.coe D, σ x * ‖W1p.gradient u.1 x‖ ^ 2 :=
  (conductivityFormL_apply hΩ hb hΓ hΓm D hD hσ u u).trans <|
    integral_congr_ae <| Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_self_eq_norm_sq]

/-- Quantitative upper bound `|\mathcal{B}_{\sigma, D}(u, v)| \le M_\sigma \|u\| \|v\|`. -/
theorem abs_conductivityFormL_le {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ)
    (u v : h1ConductorSubmodule hΩ hb hΓ hΓm D hD) :
    |conductivityFormL hΩ hb hΓ hΓm D hD hσ.memLp_top u v| ≤ Mσ * ‖u‖ * ‖v‖ := by
  rw [conductivityFormL_apply, ← w1pConductivityFormL_apply Ω D hσ.memLp_top]
  simpa only [Submodule.norm_coe] using abs_w1pConductivityFormL_le Ω D hσ u.1 v.1

/-- Diagonal gradient lower bound
`\sigma_0 \|\nabla u\|_{L^2(\Omega)}^2 \le \mathcal{B}_{\sigma, D}(u, u)`. -/
theorem lower_bound_conductivityFormL_self {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ)
    (u : h1ConductorSubmodule hΩ hb hΓ hΓm D hD) :
    σ₀ * ‖W1p.gradient u.1‖ ^ 2 ≤ conductivityFormL hΩ hb hΓ hΓm D hD hσ.memLp_top u u := by
  let S := SetLike.coe Ω \ SetLike.coe D
  let G : WithLp 2 (ℝ × E) → ℝ := fun x ↦ ‖W1p.gradient u.1 x‖ ^ 2
  have hS : MeasurableSet S := Ω.isOpen.measurableSet.diff D.isOpen.measurableSet
  have hintΩ : IntegrableOn G (SetLike.coe Ω) volume := by
    change Integrable G (volume.restrict (SetLike.coe Ω))
    simpa only [G, real_inner_self_eq_norm_sq] using
      L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u.1) (W1p.gradient u.1)
  have hD0 : ∫ x in SetLike.coe D, G x = 0 := integral_eq_zero_of_ae <|
    (gradient_ae_eq_zero_of_mem_h1ConductorSubmodule u).mono fun _ hux ↦ by dsimp [G]; simp [hux]
  have hsplit := setIntegral_union (f := G) disjoint_sdiff_left D.isOpen.measurableSet
    (hintΩ.mono_set sdiff_subset) (hintΩ.mono_set hD)
  rw [sdiff_union_of_subset hD, hD0, add_zero] at hsplit
  have hnorm_eq : ‖W1p.gradient u.1‖ ^ 2 = ∫ x in S, G x :=
    (W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u.1).symm.trans hsplit
  have hint_rhs : Integrable (fun x ↦ σ x * G x) (volume.restrict S) := by
    have hσ_ind : MemLp (S.indicator σ) ⊤ (volume.restrict (SetLike.coe Ω)) :=
      (hσ.memLp_indicator_top hS).mono_measure Measure.restrict_le_self
    have h1 : IntegrableOn (fun x ↦ S.indicator σ x * G x) (SetLike.coe Ω) volume :=
      (integrable_mul_inner_memLp hσ_ind (W1p.gradient u.1) (W1p.gradient u.1)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [G]; rw [real_inner_self_eq_norm_sq])
    exact (h1.mono_set sdiff_subset).congr_fun
      (fun _ hx ↦ by dsimp only [S]; rw [indicator_of_mem hx]) hS
  have hle : σ₀ * ‖W1p.gradient u.1‖ ^ 2 ≤ ∫ x in S, σ x * G x := by
    rw [hnorm_eq, ← integral_const_mul]
    refine integral_mono_ae ((hintΩ.mono_set sdiff_subset).const_mul σ₀) hint_rhs ?_
    filter_upwards [hσ.2.2.2] with _ hx; exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)
  exact hle.trans_eq (conductivityFormL_self_eq hΩ hb hΓ hΓm D hD hσ.memLp_top u).symm
end ConductivityForm

private lemma exists_poincare_h1MeanZeroSubmodule
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ) :
    ∃ c > 0, ∀ w ∈ h1MeanZeroSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet,
      c * ‖w‖ ≤ ‖W1p.gradient w‖ := by
  let M := h1MeanZeroSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet
  let T := W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)
  let K := W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
  have hK : IsCompactOperator K :=
    W1p.isCompactOperator_valueL_of_isLipschitzDomainWith (p := 2) hΩ hb
  have hbound (w : W1p volume Ω 2) : ‖w‖ ≤ 1 * ‖T w‖ + ‖K w‖ := by
    rw [one_mul, add_comm]
    simpa only [T, K, W1p.gradientL_apply, W1p.valueL_apply] using
      W1p.norm_le_norm_value_add_norm_gradient w
  have hdisj : Disjoint T.ker M := by
    rw [Submodule.disjoint_def]; intro w hwT hwM
    have hgrad0 : W1p.gradient w = 0 := by
      simpa only [T, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, W1p.gradientL_apply] using hwT
    obtain ⟨k, hk⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad0
    have htr_k := patchTraceL_ae_eq_of_continuousOn hΩ hb hpatch.subset_frontier
      hpatch.measurableSet (continuousOn_const (c := k)) hk
    have hint0 := (mem_h1MeanZeroSubmodule_iff_integral_eq_zero hΩ hb hpatch.subset_frontier
      hpatch.measurableSet w).1 hwM
    rw [integral_congr_ae htr_k, integral_const, smul_eq_mul] at hint0
    have hmeas_pos : 0 < (boundaryPatchMeasure Γ).real univ :=
      ENNReal.toReal_pos (hpatch.boundaryPatchMeasure_pos hΩ).ne'
        (measure_ne_top (boundaryPatchMeasure Γ) univ)
    have hk0 : k = 0 := (mul_eq_zero.1 hint0).resolve_left hmeas_pos.ne'
    have hval0 : W1p.value w = 0 := Lp.ext <| by
      filter_upwards [hk0 ▸ hk, Lp.coeFn_zero ℝ 2 (volume.restrict (SetLike.coe Ω))] with _ h1 h2
      exact h1.trans h2.symm
    exact W1p.ext_value <| by rw [hval0, ← W1p.valueL_apply, map_zero]
  obtain ⟨c, hc, hcM⟩ := T.exists_pos_mul_norm_le_of_compact_estimate hK hbound
    (isClosed_h1MeanZeroSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet) hdisj
  exact ⟨c, hc, fun w hw ↦ by simpa only [T, W1p.gradientL_apply] using hcM w hw⟩

/-- **Coercivity of `conductivityFormL`** on `H_{\diamond, D}^1(\Omega)` for a preconnected bounded
Lipschitz domain `\Omega` with open boundary patch `\Gamma` and elliptic conductivity `\sigma`. -/
theorem isCoercive_conductivityFormL
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ) :
    IsCoercive
      (conductivityFormL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD hσ.memLp_top) := by
  obtain ⟨c, hc, hcM⟩ := exists_poincare_h1MeanZeroSubmodule hΩ hb hconn hpatch
  refine ⟨σ₀ * c ^ 2, mul_pos hσ.1 (sq_pos_of_pos hc), fun u ↦ ?_⟩
  have hpoinc : c ^ 2 * ‖u‖ ^ 2 ≤ ‖W1p.gradient u.1‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _))
      (hcM u.1 (h1ConductorSubmodule_le hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD u.2))
      2
    simpa only [mul_pow, Submodule.norm_coe] using hsq
  calc σ₀ * c ^ 2 * ‖u‖ * ‖u‖ = σ₀ * (c ^ 2 * ‖u‖ ^ 2) := by ring
    _ ≤ σ₀ * ‖W1p.gradient u.1‖ ^ 2 := mul_le_mul_of_nonneg_left hpoinc hσ.1.le
    _ ≤ conductivityFormL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD
          hσ.memLp_top u u :=
        lower_bound_conductivityFormL_self hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD
          hσ u

/-- **Lax--Milgram conductor potential operator** `f \mapsto u_f \in H_{\diamond, D}^1(\Omega)`. -/
def conductorPotentialMap (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L)
    (hb : IsBounded (SetLike.coe Ω)) (hconn : IsPreconnected (SetLike.coe Ω))
    (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ) (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ) :
    l2MeanZeroSubmodule Γ →L[ℝ]
      h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD :=
  (isCoercive_conductivityFormL hΩ hb hconn hpatch D hD hσ).solutionOfFunctional.comp
    (ContinuousLinearMap.toSesqForm
      (meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD))

/-- **Local Neumann-to-Dirichlet operator** `\Lambda_D(\sigma)` on `L_\diamond^2(\Gamma)` with
perfectly conducting inclusion `D`. -/
def localNeumannToDirichlet (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L)
    (hb : IsBounded (SetLike.coe Ω)) (hconn : IsPreconnected (SetLike.coe Ω))
    (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ) (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ) :
    l2MeanZeroSubmodule Γ →L[ℝ] l2MeanZeroSubmodule Γ :=
  (meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD).comp
    (conductorPotentialMap hΩ hb hconn hpatch D hD hσ)

section LocalNDLemmas
variable (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
  (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
  (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
  (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ)

/-- Definitional formula for `TauCeti.conductorPotentialMap` via `solutionOfFunctional`. -/
theorem conductorPotentialMap_def : conductorPotentialMap hΩ hb hconn hpatch D hD hσ =
    (isCoercive_conductivityFormL hΩ hb hconn hpatch D hD hσ).solutionOfFunctional.comp
      (ContinuousLinearMap.toSesqForm
        (meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD)) := by rfl

/-- Agreement between `conductorPotentialMap` and `IsCoercive.formSolutionMap`. -/
theorem conductorPotentialMap_eq_formSolutionMap :
    conductorPotentialMap hΩ hb hconn hpatch D hD hσ =
      (isCoercive_conductivityFormL hΩ hb hconn hpatch D hD hσ).formSolutionMap
        (meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD) :=
  ContinuousLinearMap.ext fun f ↦
    ((isCoercive_conductivityFormL hΩ hb hconn hpatch D hD hσ).formSolutionMap_apply
      (meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD) f).symm

/-- Variational equation solved by `conductorPotentialMap`. -/
@[grind =] theorem conductivityFormL_conductorPotentialMap_eq (f : l2MeanZeroSubmodule Γ)
    (v : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD) :
    conductivityFormL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD hσ.memLp_top
        (conductorPotentialMap hΩ hb hconn hpatch D hD hσ f) v =
      ⟪f, meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD v⟫_ℝ := by
  have heq := DFunLike.congr_fun
    (conductorPotentialMap_eq_formSolutionMap hΩ hb hconn hpatch D hD hσ) f
  exact (congrArg (fun u ↦ conductivityFormL hΩ hb hpatch.subset_frontier hpatch.measurableSet D
    hD hσ.memLp_top u v) heq).trans <|
    (isCoercive_conductivityFormL hΩ hb hconn hpatch D hD hσ).apply_formSolutionMap
      (meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD) f v

/-- **Uniqueness of the conductor potential** solving the weak Neumann problem. -/
theorem eq_conductorPotentialMap {f : l2MeanZeroSubmodule Γ}
    {u : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD}
    (hu : ∀ v : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD,
      conductivityFormL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD hσ.memLp_top u v =
        ⟪f, meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD v⟫_ℝ) :
    u = conductorPotentialMap hΩ hb hconn hpatch D hD hσ f :=
  ((isCoercive_conductivityFormL hΩ hb hconn hpatch D hD hσ).eq_formSolutionMap
    (meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD) hu).trans
    (DFunLike.congr_fun
      (conductorPotentialMap_eq_formSolutionMap hΩ hb hconn hpatch D hD hσ) f).symm

/-- Definitional formula for `TauCeti.localNeumannToDirichlet`. -/
theorem localNeumannToDirichlet_def : localNeumannToDirichlet hΩ hb hconn hpatch D hD hσ =
    (meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD).comp
      (conductorPotentialMap hΩ hb hconn hpatch D hD hσ) := by rfl

@[simp, grind =] theorem localNeumannToDirichlet_apply (f : l2MeanZeroSubmodule Γ) :
    localNeumannToDirichlet hΩ hb hconn hpatch D hD hσ f =
      meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD
        (conductorPotentialMap hΩ hb hconn hpatch D hD hσ f) := by rfl

/-- **Bilinear energy identity for `localNeumannToDirichlet`**. -/
theorem localNeumannToDirichlet_inner_eq (f g : l2MeanZeroSubmodule Γ) :
    ⟪localNeumannToDirichlet hΩ hb hconn hpatch D hD hσ f, g⟫_ℝ =
      conductivityFormL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD hσ.memLp_top
        (conductorPotentialMap hΩ hb hconn hpatch D hD hσ f)
        (conductorPotentialMap hΩ hb hconn hpatch D hD hσ g) := by
  let uf := conductorPotentialMap hΩ hb hconn hpatch D hD hσ f
  let ug := conductorPotentialMap hΩ hb hconn hpatch D hD hσ g
  have h1 : ⟪localNeumannToDirichlet hΩ hb hconn hpatch D hD hσ f, g⟫_ℝ =
      ⟪g, meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD uf⟫_ℝ :=
    (congrArg (⟪·, g⟫_ℝ) (localNeumannToDirichlet_apply hΩ hb hconn hpatch D hD hσ f)).trans
      (real_inner_comm g _)
  exact h1.trans <|
    (conductivityFormL_conductorPotentialMap_eq hΩ hb hconn hpatch D hD hσ g uf).symm.trans
      (conductivityFormL_symm hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD
        hσ.memLp_top ug uf)

/-- **Quadratic power identity for `localNeumannToDirichlet`**. -/
theorem localNeumannToDirichlet_inner_self_eq (f : l2MeanZeroSubmodule Γ) :
    ⟪localNeumannToDirichlet hΩ hb hconn hpatch D hD hσ f, f⟫_ℝ =
      ∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ‖W1p.gradient (conductorPotentialMap hΩ hb hconn hpatch D hD hσ f).1 x‖ ^ 2 :=
  (localNeumannToDirichlet_inner_eq hΩ hb hconn hpatch D hD hσ f f).trans
    (conductivityFormL_self_eq hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD
      hσ.memLp_top (conductorPotentialMap hΩ hb hconn hpatch D hD hσ f))

/-- **Self-adjointness of `localNeumannToDirichlet`** on `L_\diamond^2(\Gamma)`. -/
theorem isSelfAdjoint_localNeumannToDirichlet :
    IsSelfAdjoint (localNeumannToDirichlet hΩ hb hconn hpatch D hD hσ) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun f g ↦ ?_
  let uf := conductorPotentialMap hΩ hb hconn hpatch D hD hσ f
  let ug := conductorPotentialMap hΩ hb hconn hpatch D hD hσ g
  exact (localNeumannToDirichlet_inner_eq hΩ hb hconn hpatch D hD hσ f g).trans <|
    (conductivityFormL_symm hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD
      hσ.memLp_top uf ug).trans <|
    (localNeumannToDirichlet_inner_eq hΩ hb hconn hpatch D hD hσ g f).symm.trans
      (real_inner_comm _ _)

/-- **Loewner positivity (`0 \le \Lambda_D(\sigma)`) of `localNeumannToDirichlet`**. -/
theorem isPositive_localNeumannToDirichlet :
    0 ≤ localNeumannToDirichlet hΩ hb hconn hpatch D hD hσ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_localNeumannToDirichlet hΩ hb hconn hpatch D hD hσ, fun f ↦ ?_⟩
  exact ((isCoercive_conductivityFormL hΩ hb hconn hpatch D hD hσ).apply_self_nonneg
    (conductorPotentialMap hΩ hb hconn hpatch D hD hσ f)).trans_eq
    (localNeumannToDirichlet_inner_eq hΩ hb hconn hpatch D hD hσ f f).symm

/-- **Compactness of `localNeumannToDirichlet`** on `L_\diamond^2(\Gamma)`. -/
theorem isCompactOperator_localNeumannToDirichlet :
    IsCompactOperator (localNeumannToDirichlet hΩ hb hconn hpatch D hD hσ) :=
  (isCompactOperator_meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D
    hD).comp_clm (conductorPotentialMap hΩ hb hconn hpatch D hD hσ)
end LocalNDLemmas

/-- Unique solvability of the weak partial-boundary conductivity problem with inclusion `D`. -/
theorem existsUnique_conductorPotential
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    (D : Opens (WithLp 2 (ℝ × E))) (hD : D ≤ Ω) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ)
    (f : l2MeanZeroSubmodule Γ) :
    ∃! u : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD,
      ∀ v : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD,
        conductivityFormL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD hσ.memLp_top u v =
          ⟪f, meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet D hD v⟫_ℝ :=
  ⟨conductorPotentialMap hΩ hb hconn hpatch D hD hσ f,
    conductivityFormL_conductorPotentialMap_eq hΩ hb hconn hpatch D hD hσ f,
    fun _ hu ↦ eq_conductorPotentialMap hΩ hb hconn hpatch D hD hσ hu⟩

/-- **Full-domain Lax--Milgram potential operator** (`D = \bot`). -/
def potentialMap (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ) :
    l2MeanZeroSubmodule Γ →L[ℝ]
      h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet ⊥ bot_le :=
  conductorPotentialMap hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset)

/-- **Full-domain Neumann-to-Dirichlet operator** `\Lambda(\sigma)` (`D = \bot`). -/
def neumannToDirichlet (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L)
    (hb : IsBounded (SetLike.coe Ω)) (hconn : IsPreconnected (SetLike.coe Ω))
    (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ) {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ) :
    l2MeanZeroSubmodule Γ →L[ℝ] l2MeanZeroSubmodule Γ :=
  localNeumannToDirichlet hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset)

section FullNDLemmas
variable (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
  (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
  {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ} (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
/-- Definitional formula for `TauCeti.potentialMap` at `D = ⊥`. -/
theorem potentialMap_def : potentialMap hΩ hb hconn hpatch hσ =
    conductorPotentialMap hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset) := by rfl

/-- Definitional formula for `TauCeti.neumannToDirichlet` at `D = ⊥`. -/
theorem neumannToDirichlet_def : neumannToDirichlet hΩ hb hconn hpatch hσ =
    localNeumannToDirichlet hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset) := by rfl

@[simp, grind =] theorem neumannToDirichlet_apply (f : l2MeanZeroSubmodule Γ) :
    neumannToDirichlet hΩ hb hconn hpatch hσ f =
      meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet ⊥ bot_le
        (potentialMap hΩ hb hconn hpatch hσ f) := by rfl

/-- Quadratic power identity for `neumannToDirichlet` over `\Omega`. -/
theorem neumannToDirichlet_inner_self_eq (f : l2MeanZeroSubmodule Γ) :
    ⟪neumannToDirichlet hΩ hb hconn hpatch hσ f, f⟫_ℝ =
      ∫ x in SetLike.coe Ω,
        σ x * ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ f).1 x‖ ^ 2 := by
  have h1 : ⟪neumannToDirichlet hΩ hb hconn hpatch hσ f, f⟫_ℝ =
      ⟪localNeumannToDirichlet hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset) f, f⟫_ℝ :=
    congrArg (⟪·, f⟫_ℝ) (DFunLike.congr_fun (neumannToDirichlet_def hΩ hb hconn hpatch hσ) f)
  have hpot : (conductorPotentialMap hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset) f).1 =
      (potentialMap hΩ hb hconn hpatch hσ f).1 :=
    congrArg Subtype.val (DFunLike.congr_fun (potentialMap_def hΩ hb hconn hpatch hσ) f).symm
  refine h1.trans ((localNeumannToDirichlet_inner_self_eq hΩ hb hconn hpatch ⊥ bot_le
    (hσ.mono sdiff_subset) f).trans ?_)
  exact congrArg₂ (fun (S : Set (WithLp 2 (ℝ × E))) (g : WithLp 2 (ℝ × E) → ℝ) ↦ ∫ x in S, g x)
    (by simp) (funext fun x ↦ congrArg (fun u ↦ σ x * ‖W1p.gradient u x‖ ^ 2) hpot)

/-- Self-adjointness of `neumannToDirichlet`. -/
theorem isSelfAdjoint_neumannToDirichlet :
    IsSelfAdjoint (neumannToDirichlet hΩ hb hconn hpatch hσ) := by
  rw [neumannToDirichlet_def]
  exact isSelfAdjoint_localNeumannToDirichlet hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset)

/-- Loewner positivity (`0 \le \Lambda(\sigma)`) of `neumannToDirichlet`. -/
theorem isPositive_neumannToDirichlet : 0 ≤ neumannToDirichlet hΩ hb hconn hpatch hσ := by
  rw [neumannToDirichlet_def]
  exact isPositive_localNeumannToDirichlet hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset)

/-- Compactness of `neumannToDirichlet`. -/
theorem isCompactOperator_neumannToDirichlet :
    IsCompactOperator (neumannToDirichlet hΩ hb hconn hpatch hσ) := by
  rw [neumannToDirichlet_def]
  exact isCompactOperator_localNeumannToDirichlet hΩ hb hconn hpatch ⊥ bot_le (hσ.mono sdiff_subset)
end FullNDLemmas
end ConductivityFormAndND
end PaperLib.ImpedanceTomography

/-! ### 4. Finite-basis prefix projections and Loewner compression -/

namespace PaperLib.HilbertBasis
section PrefixProj
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Orthogonal projection `\mathcal{P}_M` onto the first `M` vectors of a `ℕ`-indexed real
Hilbert basis**: `0` at `M = 0`, and `b.finiteProjection n` at `M = n + 1`. -/
def prefixProj (b : _root_.HilbertBasis ℕ ℝ H) (M : ℕ) : H →L[ℝ] H :=
  match M with | 0 => 0 | n + 1 => b.finiteProjection n

/-- Definitional formula for `PaperLib.HilbertBasis.prefixProj`. -/
theorem prefixProj_def (b : _root_.HilbertBasis ℕ ℝ H) (M : ℕ) :
    prefixProj b M = match M with | 0 => 0 | n + 1 => b.finiteProjection n := by rfl

@[simp, grind =] theorem prefixProj_zero (b : _root_.HilbertBasis ℕ ℝ H) :
    prefixProj b 0 = 0 := by rfl

@[simp, grind =] theorem prefixProj_succ (b : _root_.HilbertBasis ℕ ℝ H) (n : ℕ) :
    prefixProj b (n + 1) = b.finiteProjection n := by rfl

/-- Explicit expansion `prefixProj b M x = \sum_{i < M} \langle b_i, x \rangle b_i`. -/
theorem prefixProj_apply_eq_sum_range (b : _root_.HilbertBasis ℕ ℝ H) (M : ℕ) (x : H) :
    prefixProj b M x = ∑ i ∈ Finset.range M, b.repr x i • b i := by
  cases M with
  | zero => simp
  | succ n =>
      rw [prefixProj_succ, b.finiteProjection_apply]
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ b.repr x i • b i) (n + 1)

@[simp] theorem adjoint_prefixProj (b : _root_.HilbertBasis ℕ ℝ H) (M : ℕ) :
    (prefixProj b M).adjoint = prefixProj b M := by
  cases M with | zero => simp | succ n => exact b.adjoint_finiteProjection n

/-- Every finite-basis prefix projection `prefixProj b M` is self-adjoint. -/
theorem isSelfAdjoint_prefixProj (b : _root_.HilbertBasis ℕ ℝ H) (M : ℕ) :
    IsSelfAdjoint (prefixProj b M) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_prefixProj]

@[simp] theorem prefixProj_comp_self (b : _root_.HilbertBasis ℕ ℝ H) (M : ℕ) :
    prefixProj b M ∘L prefixProj b M = prefixProj b M := by
  cases M with | zero => simp | succ n => exact b.finiteProjection_comp_self n

/-- Every finite-basis prefix projection is contractive (`\|\mathcal{P}_M\| \le 1`). -/
theorem norm_prefixProj_le (b : _root_.HilbertBasis ℕ ℝ H) (M : ℕ) : ‖prefixProj b M‖ ≤ 1 := by
  cases M with | zero => simp | succ n => exact b.norm_finiteProjection_le n

/-- **Strong convergence of finite-basis prefix projections**: `\mathcal{P}_M x \to x` as
`M \to \infty` for every `x \in H`. -/
theorem tendsto_prefixProj (b : _root_.HilbertBasis ℕ ℝ H) (x : H) :
    Tendsto (fun M ↦ prefixProj b M x) atTop (𝓝 x) :=
  (tendsto_add_atTop_iff_nat 1).1 (b.tendsto_finiteProjection x)

/-- Matrix-element identity for two-sided compression by `prefixProj b M`. -/
theorem inner_prefixProj_conj_apply (b : _root_.HilbertBasis ℕ ℝ H) (A : H →L[ℝ] H) (M : ℕ)
    (x y : H) :
    ⟪(prefixProj b M ∘L A ∘L prefixProj b M) x, y⟫_ℝ =
      ⟪A (prefixProj b M x), prefixProj b M y⟫_ℝ := by
  simp only [ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left (prefixProj b M), adjoint_prefixProj]

/-- **Loewner congruence preservation under prefix projections**: if `0 \le A`, then
`0 \le \mathcal{P}_M A \mathcal{P}_M` for every `M \in \mathbb{N}`. -/
theorem nonneg_prefixProj_conj (b : _root_.HilbertBasis ℕ ℝ H) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    (M : ℕ) :
    0 ≤ prefixProj b M ∘L A ∘L prefixProj b M := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hA ⊢
  simpa only [adjoint_prefixProj b M, ContinuousLinearMap.comp_assoc] using
    hA.conj_adjoint (prefixProj b M)

/-- Quadratic-form characterization of `0 \le \mathcal{P}_M A \mathcal{P}_M` for self-adjoint `A`.
-/
theorem nonneg_prefixProj_conj_iff_of_isSelfAdjoint
    (b : _root_.HilbertBasis ℕ ℝ H) {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (M : ℕ) :
    0 ≤ prefixProj b M ∘L A ∘L prefixProj b M ↔
      ∀ g : H, 0 ≤ ⟪A (prefixProj b M g), prefixProj b M g⟫_ℝ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  have hsa : IsSelfAdjoint (prefixProj b M ∘L A ∘L prefixProj b M) := by
    simpa only [adjoint_prefixProj b M, ContinuousLinearMap.comp_assoc] using
      hA.conj_adjoint (prefixProj b M)
  simp only [hsa, true_and, inner_prefixProj_conj_apply]

/-- **Negative-witness refutation for compressed Loewner positivity**. -/
theorem not_nonneg_prefixProj_conj_of_inner_lt_zero
    (b : _root_.HilbertBasis ℕ ℝ H) {A : H →L[ℝ] H} {M : ℕ} {g : H}
    (hA : IsSelfAdjoint A) (hlt : ⟪A (prefixProj b M g), prefixProj b M g⟫_ℝ < 0) :
    ¬ (0 ≤ prefixProj b M ∘L A ∘L prefixProj b M) := by
  rw [nonneg_prefixProj_conj_iff_of_isSelfAdjoint b hA M]
  exact fun hpos ↦ (hpos g).not_gt hlt
end PrefixProj
end PaperLib.HilbertBasis

/-! ### 5. Concrete planar benchmarks on `unitSquareOpens` -/

namespace PaperLib.ImpedanceTomography

open TauCeti

private lemma mem_frontier_unitSquareOpens {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hnot : ¬ (0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1)) :
    WithLp.toLp 2 (a, b) ∈ frontier (SetLike.coe unitSquareOpens) := by
  rw [unitSquareOpens_coe, (isOpen_openRect 0 1 0 1).frontier_eq,
    closure_openRect zero_lt_one zero_lt_one]
  simpa only [Set.mem_sdiff, mem_ofPred_eq, mem_openRect_iff, WithLp.toLp_fst, WithLp.toLp_snd]
    using ⟨⟨ha0, ha1, hb0, hb1⟩, hnot⟩

/-- Open bottom-edge patch `\{(x_1, 0) : 0 < x_1 < 1\}` of `TauCeti.unitSquareOpens`. -/
def unitSquareBottomPatch : Set (WithLp 2 (ℝ × ℝ)) :=
  frontier (SetLike.coe unitSquareOpens) ∩
    {x : WithLp 2 (ℝ × ℝ) | (0 < x.fst ∧ x.fst < 1) ∧ x.snd < 1 / 2}

/-- Definitional formula for `PaperLib.ImpedanceTomography.unitSquareBottomPatch`. -/
theorem unitSquareBottomPatch_def :
    unitSquareBottomPatch = frontier (SetLike.coe unitSquareOpens) ∩
      {x : WithLp 2 (ℝ × ℝ) | (0 < x.fst ∧ x.fst < 1) ∧ x.snd < 1 / 2} := by rfl

/-- `unitSquareBottomPatch` is a strict partial-data open boundary patch of `unitSquareOpens`. -/
theorem isOpenBoundaryPatch_unitSquareBottomPatch :
    IsOpenBoundaryPatch (SetLike.coe unitSquareOpens) unitSquareBottomPatch ∧
      unitSquareBottomPatch ≠ frontier (SetLike.coe unitSquareOpens) := by
  let U : Set (WithLp 2 (ℝ × ℝ)) := {x | (0 < x.fst ∧ x.fst < 1) ∧ x.snd < 1 / 2}
  have hUopen : IsOpen U := (isOpen_Ioo.preimage (WithLp.continuous_fst 2 ℝ ℝ)).inter
    (isOpen_Iio.preimage (WithLp.continuous_snd 2 ℝ ℝ))
  have hmidF := mem_frontier_unitSquareOpens (a := 1 / 2) (b := 0)
    (by norm_num) (by norm_num) le_rfl zero_le_one (by norm_num)
  have hmidU : WithLp.toLp 2 (1 / 2, (0 : ℝ)) ∈ U := by
    simp only [U, mem_ofPred_eq, WithLp.toLp_fst, WithLp.toLp_snd]; norm_num
  have htopF := mem_frontier_unitSquareOpens (a := 1 / 2) (b := 1)
    (by norm_num) (by norm_num) zero_le_one le_rfl (by norm_num)
  refine ⟨⟨inter_subset_left, ⟨WithLp.toLp 2 (1 / 2, 0), hmidF, hmidU⟩, U, hUopen, rfl⟩,
    fun heq ↦ ?_⟩
  have htopPatch : WithLp.toLp 2 (1 / 2, (1 : ℝ)) ∈ unitSquareBottomPatch := heq ▸ htopF
  rw [unitSquareBottomPatch_def] at htopPatch
  have hlt := htopPatch.2; simp only [mem_ofPred_eq, WithLp.toLp_snd] at hlt; linarith [hlt.2]

/-- **Negative boundary-patch benchmark**: the singleton corner `\{(0, 0)\}` of `unitSquareOpens`
fails `IsOpenBoundaryPatch`. -/
theorem not_isOpenBoundaryPatch_singleton_unitSquareOpens :
    ¬ IsOpenBoundaryPatch (SetLike.coe unitSquareOpens) {WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))} := by
  rintro ⟨_, _, U, hUopen, hUeq⟩
  have h0U : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈ U :=
    (hUeq ▸ mem_singleton (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))).2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUopen _ h0U
  set t := min (r / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr) (by norm_num)
  let pt : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (t, 0)
  have hptF : pt ∈ frontier (SetLike.coe unitSquareOpens) :=
    mem_frontier_unitSquareOpens ht_pos.le ((min_le_right _ _).trans (by norm_num))
      le_rfl zero_le_one (fun h ↦ lt_irrefl 0 h.2.2.1)
  have hptU : pt ∈ U := hball <| by
    rw [mem_ball, dist_eq_norm]
    have hsub : pt - WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = WithLp.toLp 2 (t, (0 : ℝ)) :=
      (WithLp.ext_iff 2).2 (Prod.ext (by simp [pt]) (by simp [pt]))
    rw [hsub, WithLp.norm_toLp_fst, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hmem : pt ∈ frontier (SetLike.coe unitSquareOpens) ∩ U := ⟨hptF, hptU⟩
  rw [← hUeq, mem_singleton_iff] at hmem
  exact ht_pos.ne' (by simpa [pt] using congrArg WithLp.fst hmem)

/-- **Negative conductivity benchmark**: `\sigma \equiv 0` fails `IsEllipticConductivityOn` on
`unitSquareOpens` for every `\sigma_0, M_\sigma \in \mathbb{R}`. -/
theorem not_isEllipticConductivityOn_zero_unitSquareOpens (σ₀ Mσ : ℝ) :
    ¬ IsEllipticConductivityOn (SetLike.coe unitSquareOpens) (fun _ ↦ 0) σ₀ Mσ := by
  rintro ⟨hσ₀, _, _, hae⟩
  have hpos : 0 < volume (SetLike.coe unitSquareOpens) :=
    unitSquareOpens.isOpen.measure_pos volume isBoundedLipschitzPolyhedron_unitSquareOpens.nonempty
  have h0 : volume.restrict (SetLike.coe unitSquareOpens) univ = 0 :=
    measure_mono_null (fun _ _ ↦ not_false)
      (ae_iff.1 (hae.mono fun _ hx ↦ (hσ₀.trans_le hx.1).false))
  rw [Measure.restrict_apply_univ] at h0; exact hpos.ne' h0

/-- **Joint intended-domain benchmark on `unitSquareOpens`**: with partial boundary patch
`unitSquareBottomPatch`, interior perfectly conducting inclusion `D = (1/4, 3/4)^2`, and variable
conductivity `\sigma(x) = 1 + x_1`, all hypotheses of `localNeumannToDirichlet` and
`PaperLib.HilbertBasis.prefixProj` are jointly satisfied. -/
theorem exists_localNeumannToDirichlet_witness_unitSquareOpens :
    ∃ (L : ℝ≥0) (hΩ : (SetLike.coe unitSquareOpens).IsLipschitzDomainWith L)
      (D : Opens (WithLp 2 (ℝ × ℝ))) (hD : D ≤ unitSquareOpens),
      (SetLike.coe D).Nonempty ∧
      let hpatch := isOpenBoundaryPatch_unitSquareBottomPatch.1
      let hb := isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded
      let hconn := isBoundedLipschitzPolyhedron_unitSquareOpens.isConnected.isPreconnected
      let _ : IsFiniteMeasure (boundaryPatchMeasure unitSquareBottomPatch) :=
        hpatch.isFiniteMeasure hΩ hb
      ∃ (hσ : IsEllipticConductivityOn (SetLike.coe unitSquareOpens \ SetLike.coe D)
          (fun x ↦ 1 + x.fst) 1 2)
        (b : HilbertBasis ℕ ℝ (l2MeanZeroSubmodule unitSquareBottomPatch)),
        let Λ := localNeumannToDirichlet hΩ hb hconn hpatch D hD hσ
        IsSelfAdjoint Λ ∧ 0 ≤ Λ ∧ IsCompactOperator Λ ∧
        (∀ M : ℕ, 0 ≤ PaperLib.HilbertBasis.prefixProj b M ∘L Λ ∘L
          PaperLib.HilbertBasis.prefixProj b M) ∧
        ¬ (0 ≤ PaperLib.HilbertBasis.prefixProj b 1 ∘L
          (-ContinuousLinearMap.id ℝ (l2MeanZeroSubmodule unitSquareBottomPatch)) ∘L
          PaperLib.HilbertBasis.prefixProj b 1) := by
  have hsq := isBoundedLipschitzPolyhedron_unitSquareOpens
  obtain ⟨L, hΩ⟩ := hsq.exists_isLipschitzDomainWith
  let D : Opens (WithLp 2 (ℝ × ℝ)) :=
    ⟨openRect (1 / 4) (3 / 4) (1 / 4) (3 / 4), isOpen_openRect _ _ _ _⟩
  have hD : D ≤ unitSquareOpens := fun x hx ↦ by
    change x ∈ SetLike.coe unitSquareOpens; rw [unitSquareOpens_coe, mem_openRect_iff]
    change x ∈ openRect (1 / 4) (3 / 4) (1 / 4) (3 / 4) at hx; rw [mem_openRect_iff] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
  have hDne : (SetLike.coe D).Nonempty := ⟨WithLp.toLp 2 (1 / 2, 1 / 2), by
    simp only [D, Opens.coe_mk, mem_openRect_iff, WithLp.toLp_fst, WithLp.toLp_snd]; norm_num⟩
  let hpatch := isOpenBoundaryPatch_unitSquareBottomPatch.1
  have : IsFiniteMeasure (boundaryPatchMeasure unitSquareBottomPatch) :=
    hpatch.isFiniteMeasure hΩ hsq.isBounded
  have hσ : IsEllipticConductivityOn (SetLike.coe unitSquareOpens \ SetLike.coe D)
      (fun x ↦ 1 + x.fst) 1 2 := by
    refine ⟨one_pos, by norm_num,
      (continuous_const.add (WithLp.continuous_fst 2 ℝ ℝ)).aestronglyMeasurable, ?_⟩
    filter_upwards [ae_restrict_mem
      (unitSquareOpens.isOpen.measurableSet.diff D.isOpen.measurableSet)] with x hx
    have hxsq : x ∈ openRect 0 1 0 1 := by simpa only [unitSquareOpens_coe] using hx.1
    rw [mem_openRect_iff] at hxsq; exact ⟨by linarith [hxsq.1], by linarith [hxsq.2.1]⟩
  obtain ⟨b⟩ := hpatch.nonempty_hilbertBasis_nat hΩ
  refine ⟨L, hΩ, D, hD, hDne, hσ, b,
    isSelfAdjoint_localNeumannToDirichlet _ _ _ _ _ _ _,
    isPositive_localNeumannToDirichlet _ _ _ _ _ _ _,
    isCompactOperator_localNeumannToDirichlet _ _ _ _ _ _ _,
    fun M ↦ PaperLib.HilbertBasis.nonneg_prefixProj_conj b
      (isPositive_localNeumannToDirichlet _ _ _ _ _ _ _) M, ?_⟩
  let A := -ContinuousLinearMap.id ℝ (l2MeanZeroSubmodule unitSquareBottomPatch)
  have hAsa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    simp [A, ContinuousLinearMap.adjoint_id]
  refine PaperLib.HilbertBasis.not_nonneg_prefixProj_conj_of_inner_lt_zero b (g := b 0) hAsa ?_
  have hb0 : PaperLib.HilbertBasis.prefixProj b 1 (b 0) = b 0 := by
    rw [PaperLib.HilbertBasis.prefixProj_succ b 0, b.finiteProjection_basis 0 0]; simp
  rw [hb0]
  simp only [neg_apply, ContinuousLinearMap.id_apply, inner_neg_left,
    real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  norm_num

end PaperLib.ImpedanceTomography
end
