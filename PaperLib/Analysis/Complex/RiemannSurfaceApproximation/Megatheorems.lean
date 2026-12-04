/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.RiemannSurfaceApproximation.Defs
public import PaperLib.Analysis.Complex.RiemannSurfaceApproximation.PoleCarleman
public import PaperLib.Meta.Megatheorem
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Normed.Module.Connected
import PaperLib.Analysis.Complex.RiemannSurfaceApproximation.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.IsLocalHomeomorph

/-!
# Canonical Holomorphic and Carleman Approximation Pillars on Open Riemann Surfaces

This module provides the global-approximation theorems on open (connected, noncompact, Hausdorff,
second-countable) Riemann surfaces together with their standard `@[megatheorem_corollary]`
consequences:

1. **Bishop's local Mergelyan neighborhood holomorphization theorem** (`bishop_local_mergelyan`):
   proved as a `@[megatheorem_corollary]` specialization of
   `PaperLib.RiemannSurface.pole_carleman_approx_iff` at `P = (L ∪ H)ᶜ` together with local
   coordinate-ball Mergelyan approximation on `L ∪ H` (`holes L = ∅`).
2. **Boivin's Carleman approximation characterization** (`boivin_carleman_approx_iff`) for proper
   closed subsets `E ≠ Set.univ`: proved as a `@[megatheorem_corollary]` specialization of
   `PaperLib.RiemannSurface.pole_carleman_approx_iff` at `P = ∅`, together with the unrestricted
   closed-set sufficiency corollary `boivin_carleman_approx`.
3. **Forstnerič's non-critical Runge approximation theorem** (`forstneric_noncritical_runge_holes`)
   on hole-free compact sets, together with the **Gunning–Narasimhan theorem**
   (`exists_global_isNonCritical`) producing a globally non-critical holomorphic map `X → ℂ`.
4. **Biholomorphic displacement of boundary points**
   (`exists_biholomorph_displace_boundary_points` and
   `exists_biholomorph_displace_boundary_points_sSup`), shifting any compact set `K ⊆ U` by an
   arbitrarily small biholomorphism `γ : V → γ '' V` off finitely many boundary points of `K` via
   local translations of a Gunning–Narasimhan immersion.

Unmarked planar base cases and hypothesis-sharpness counterexamples in Lean under standard Lean
axioms are developed in `PaperLib.Analysis.Complex.RiemannSurfaceApproximation.Witnesses` and
`PaperLib.Analysis.Complex.RiemannSurfaceApproximation.PoleCarleman`.

## Main declarations

* `PaperLib.RiemannSurface.bishop_local_mergelyan`,
  `PaperLib.RiemannSurface.boivin_carleman_approx_iff`,
  `PaperLib.RiemannSurface.forstneric_noncritical_runge_holes`
* `PaperLib.RiemannSurface.boivin_carleman_approx`,
  `PaperLib.RiemannSurface.exists_global_isNonCritical`
* `PaperLib.RiemannSurface.exists_biholomorph_displace_boundary_points`,
  `PaperLib.RiemannSurface.exists_biholomorph_displace_boundary_points_sSup`
-/

public section

open Filter Function Metric RiemannSurface Set Topology
open scoped Manifold

universe u

namespace PaperLib.RiemannSurface

/-! ### Canonical Missing-Pillar Megatheorems and Prescribed-Pole Specializations -/

section Megatheorems

/-- **Bishop's Local Mergelyan Neighborhood Holomorphization Theorem** (Bishop 1958,
*Pacific J. Math.* 8, 29–50, Theorems 5–6; Rudin 1987, Theorem 20.5; Boivin 1986,
*Math. Ann.* 275, 57–70): on an open Riemann surface `X`, if `L` and `H` are compact with
`holes L = ∅`, `U₀` is an open neighborhood of `H`, and `f : X → ℂ` is continuous on `L ∪ H`,
holomorphic on `interior L`, and holomorphic on `U₀`, then for every `ε > 0` there exist an open
neighborhood `Ω` of `L ∪ H` and a holomorphic function `h` on `Ω` uniformly `ε`-close to `f` on
`L ∪ H`. -/
@[megatheorem_corollary]
theorem bishop_local_mergelyan
    {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (hOpen : ¬ CompactSpace X)
    {L H U₀ : Set X} (hL : IsCompact L) (hL_holes : holes L = ∅) (hH : IsCompact H)
    (hU₀ : IsOpen U₀) (hHU₀ : H ⊆ U₀) {f : X → ℂ} (hfc : ContinuousOn f (L ∪ H))
    (hfi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (interior L))
    (hfU₀ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ω : Set X, ∃ h : X → ℂ, IsOpen Ω ∧ L ∪ H ⊆ Ω ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h Ω ∧ ∀ p ∈ L ∪ H, ‖h p - f p‖ < ε := by
  have hLH_comp : IsCompact (L ∪ H) := hL.union hH
  have hLH_closed : IsClosed (L ∪ H) := hLH_comp.isClosed
  have hProper : L ∪ H ≠ Set.univ := fun h ↦ hOpen (isCompact_univ_iff.mp (h ▸ hLH_comp))
  have hcar : PaperLib.RiemannSurface.IsPoleCarlemanApproxSet (L ∪ H) (L ∪ H)ᶜ :=
    (PaperLib.RiemannSurface.pole_carleman_approx_iff hOpen hLH_closed hProper subset_rfl).mpr
      ⟨PaperLib.RiemannSurface.holesAvoiding_compl_right (L ∪ H),
        PaperLib.RiemannSurface.hasBEHPropertyAvoiding_compl_right hLH_closed,
        hasConditionG_of_isCompact hLH_comp⟩
  have hf_loc : PaperLib.RiemannSurface.IsLocallyHolomorphicApproxOn f (L ∪ H) :=
    PaperLib.RiemannSurface.isLocallyHolomorphicApproxOn_union_of_holes_eq_empty
      hL.isClosed hL_holes hH.isClosed hU₀ hHU₀ hfc hfi hfU₀
  obtain ⟨Ω, h, hΩo, hsub, _, hmd, hclose⟩ :=
    (PaperLib.RiemannSurface.isPoleCarlemanApproxSet_iff.mp hcar).2
      f hf_loc (fun _ ↦ ε) continuousOn_const (fun _ _ ↦ hε)
  exact ⟨Ω, h, hΩo, hsub, hmd, hclose⟩

/-- **Boivin's Carleman Approximation Theorem** (Boivin 1986, *Math. Ann.* 275, 57–70, Theorem 1):
on an open Riemann surface `X`, a proper closed subset `E ≠ Set.univ` is a set of Carleman
approximation if and only if its complement in the one-point compactification `OnePoint X` is
connected and locally connected and `E` satisfies condition `(G)`. -/
@[megatheorem_corollary]
theorem boivin_carleman_approx_iff
    {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (hOpen : ¬ CompactSpace X)
    {E : Set X} (hE : IsClosed E) (hProper : E ≠ Set.univ) :
    IsCarlemanApproxSet E ↔
      IsConnected (((OnePoint.some '' E)ᶜ : Set (OnePoint X))) ∧
        LocallyConnectedSpace ↥((OnePoint.some '' E)ᶜ : Set (OnePoint X)) ∧
        HasConditionG E := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  rw [← holes_eq_empty_iff_isConnected_compl_onePoint hE,
    ← hasBEHProperty_iff_locallyConnectedSpace_compl_onePoint hE]
  have hpole := PaperLib.RiemannSurface.pole_carleman_approx_iff hOpen hE hProper (empty_subset Eᶜ)
  rw [PaperLib.RiemannSurface.holesAvoiding_empty_right,
    PaperLib.RiemannSurface.hasBEHPropertyAvoiding_empty_right] at hpole
  constructor
  · intro hcar
    refine hpole.mp (PaperLib.RiemannSurface.isPoleCarlemanApproxSet_iff.mpr ⟨hE, ?_⟩)
    intro f hf ε hεc hεpos
    obtain ⟨F, hF_md, hF_close⟩ :=
      (isCarlemanApproxSet_iff.mp hcar).2 f hf.memClassA ε hεc hεpos
    exact ⟨Set.univ, F, isOpen_univ, subset_univ E, by simp, hF_md.mdifferentiableOn, hF_close⟩
  · rintro ⟨hholes, hbeh, hG⟩
    have hcar_pole := hpole.mpr ⟨hholes, hbeh, hG⟩
    refine isCarlemanApproxSet_iff.mpr ⟨hE, fun f hf ε hεc hεpos ↦ ?_⟩
    have hf_loc :=
      PaperLib.RiemannSurface.isLocallyHolomorphicApproxOn_of_holes_eq_empty hE hholes hf
    obtain ⟨Ω, h, _, _, hΩc, hmd, hclose⟩ :=
      (PaperLib.RiemannSurface.isPoleCarlemanApproxSet_iff.mp hcar_pole).2 f hf_loc ε hεc hεpos
    have hΩ_univ : Ω = Set.univ := by
      rw [← compl_empty_iff]
      exact subset_empty_iff.mp hΩc
    rw [hΩ_univ, mdifferentiableOn_univ] at hmd
    exact ⟨h, hmd, hclose⟩

/-- **Forstnerič's Non-Critical Runge Approximation Theorem** (Forstnerič 2003, *Acta Math.* 191,
143–189, Theorem 2.1): on an open Riemann surface `X`, every function `f : X → ℂ` non-critical on
an open neighborhood of a hole-free compact set `K` can be uniformly approximated on `K` within
any `ε > 0` by a globally non-critical holomorphic function `F : X → ℂ`. -/
megatheorem forstneric_noncritical_runge_holes
    {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (hOpen : ¬ CompactSpace X)
    {K : Set X} (hK : IsCompact K) (hK_holes : holes K = ∅)
    {f : X → ℂ} (hf : IsNonCriticalOnNhd f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : X → ℂ, IsNonCritical F ∧ ∀ p ∈ K, ‖F p - f p‖ < ε

end Megatheorems

/-! ### Direct Megatheorem Corollaries -/

section DirectCorollaries

/-- **Carleman sufficiency for all closed subsets**: on an open Riemann surface `X`, every closed
subset `E : Set X` (including `E = Set.univ`) whose complement in `OnePoint X` is connected and
locally connected and which satisfies condition `(G)` is a Carleman approximation set. -/
@[megatheorem_corollary]
theorem boivin_carleman_approx
    {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (hOpen : ¬ CompactSpace X)
    {E : Set X} (hE : IsClosed E)
    (hConn : IsConnected (((OnePoint.some '' E)ᶜ : Set (OnePoint X))))
    (hLocConn : LocallyConnectedSpace ↥((OnePoint.some '' E)ᶜ : Set (OnePoint X)))
    (hG : HasConditionG E) :
    IsCarlemanApproxSet E := by
  by_cases hProper : E = Set.univ
  · subst hProper
    refine isCarlemanApproxSet_iff.mpr ⟨isClosed_univ, fun f hf ε _ hε ↦ ⟨f, ?_, fun p hp ↦ ?_⟩⟩
    · rw [← mdifferentiableOn_univ]
      simpa [interior_univ] using (memClassA_iff.mp hf).2
    · simpa using hε p hp
  · exact (boivin_carleman_approx_iff hOpen hE hProper).mpr ⟨hConn, hLocConn, hG⟩

/-- **Gunning–Narasimhan Theorem** (Gunning–Narasimhan 1967, *Math. Ann.* 174, 103–108): every
open (connected, noncompact, Hausdorff, second-countable) Riemann surface admits a globally
non-critical holomorphic function `F : X → ℂ`. -/
@[megatheorem_corollary]
theorem exists_global_isNonCritical
    {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (hOpen : ¬ CompactSpace X) :
    ∃ F : X → ℂ, IsNonCritical F := by
  obtain ⟨F, hF, -⟩ :=
    forstneric_noncritical_runge_holes hOpen isCompact_empty
      (holes_empty_of_not_compactSpace hOpen) (isNonCriticalOnNhd_empty (fun _ ↦ 0)) zero_lt_one
  exact ⟨F, hF⟩

end DirectCorollaries

/-! ### Biholomorphic Displacement of Boundary Points -/

section BiholomorphicDisplacement

private lemma exists_mem_iInter_of_finite {α : Type*} [TopologicalSpace α] {B : Set α}
    (hBo : IsOpen B) (hBne : B.Nonempty) {ι : Type*} [Finite ι] {U : ι → Set α}
    (hU_open : ∀ j, IsOpen (U j))
    (hU_dense : ∀ j (O : Set α), IsOpen O → O ⊆ B → O.Nonempty → (O ∩ U j).Nonempty) :
    (B ∩ ⋂ j, U j).Nonempty := by
  cases nonempty_fintype ι
  classical
  have hfin : ∀ S : Finset ι,
      IsOpen (B ∩ ⋂ j ∈ S, U j) ∧ (B ∩ ⋂ j ∈ S, U j) ⊆ B ∧ (B ∩ ⋂ j ∈ S, U j).Nonempty := by
    intro S
    induction S using Finset.induction with
    | empty =>
      exact ⟨by simpa using hBo, by simp, by simpa using hBne⟩
    | @insert j S _ ih =>
      obtain ⟨hSo, hSsub, hSne⟩ := ih
      have heq : (B ∩ ⋂ k ∈ insert j S, U k) = (B ∩ ⋂ k ∈ S, U k) ∩ U j := by
        ext x
        simp only [mem_inter_iff, mem_iInter, Finset.mem_insert]
        exact ⟨fun ⟨hxB, h⟩ ↦ ⟨⟨hxB, fun k hk ↦ h k (Or.inr hk)⟩, h j (Or.inl rfl)⟩,
          fun ⟨⟨hxB, h⟩, hxj⟩ ↦ ⟨hxB, fun k hk ↦ hk.elim (fun hkj ↦ hkj ▸ hxj) (h k)⟩⟩
      rw [heq]
      exact ⟨hSo.inter (hU_open j), inter_subset_left.trans hSsub,
        hU_dense j _ hSo hSsub hSne⟩
  have huniv := (hfin Finset.univ).2.2
  simpa using huniv

private lemma isLocalDiffeomorph_of_isNonCritical
    {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {π : X → ℂ} (hπ : IsNonCritical π) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 π := by
  have hcmd : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 π := hπ.mdifferentiable.contMDiff
  intro x
  have hinj : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) π x) := by
    obtain ⟨v₀, hv₀⟩ := DFunLike.ne_iff.mp (isNonCritical_iff.mp hπ x).mfderiv_ne_zero
    have hv₀_ne : v₀ ≠ 0 := by rintro rfl; exact hv₀ (map_zero _)
    have hfin : Module.finrank ℂ (TangentSpace 𝓘(ℂ) x) = 1 := Module.finrank_self ℂ
    refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_)
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v₀ hv₀_ne).mp hfin w
    have hc : c • mfderiv 𝓘(ℂ) 𝓘(ℂ) π x v₀ = 0 := by simpa using hw
    rcases smul_eq_zero.mp hc with rfl | h0
    · simp
    · exact False.elim (hv₀ h0)
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hcmd.contMDiffOn isOpen_univ
    (mem_univ x) BoundarylessManifold.isInteriorPoint le_rfl hinj rfl

private lemma localInverse_add_eq
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {π : X → ℂ} (hld : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 π) {x₁ x₂ q : X} {τ : ℝ} (hτ : 0 < τ)
    (hq₁ : q ∈ (hld x₁).localInverse.target) (hq₂ : q ∈ (hld x₂).localInverse.target)
    (hsrc₁ : ∀ t ∈ ball (0 : ℂ) τ, π q + t ∈ (hld x₁).localInverse.source)
    (hsrc₂ : ∀ t ∈ ball (0 : ℂ) τ, π q + t ∈ (hld x₂).localInverse.source) :
    ∀ t ∈ ball (0 : ℂ) τ,
      (hld x₁).localInverse (π q + t) = (hld x₂).localInverse (π q + t) := by
  let L₁ := (hld x₁).localInverse
  let L₂ := (hld x₂).localInverse
  have hsep : IsSeparatedMap π := T2Space.isSeparatedMap π
  have hinj : IsLocallyInjective π := hld.isLocalHomeomorph.isLocallyInjective
  have hadd : Continuous (fun t : ℂ ↦ π q + t) := continuous_const.add continuous_id
  have hc₁ : ContinuousOn (fun t : ℂ ↦ L₁ (π q + t)) (ball (0 : ℂ) τ) :=
    L₁.toOpenPartialHomeomorph.continuousOn.comp hadd.continuousOn hsrc₁
  have hc₂ : ContinuousOn (fun t : ℂ ↦ L₂ (π q + t)) (ball (0 : ℂ) τ) :=
    L₂.toOpenPartialHomeomorph.continuousOn.comp hadd.continuousOn hsrc₂
  have hcomp : EqOn (π ∘ fun t : ℂ ↦ L₁ (π q + t)) (π ∘ fun t : ℂ ↦ L₂ (π q + t))
      (ball (0 : ℂ) τ) := fun t ht ↦ by
    change π ((hld x₁).localInverse (π q + t)) = π ((hld x₂).localInverse (π q + t))
    rw [(hld x₁).localInverse_right_inv (hsrc₁ t ht),
      (hld x₂).localInverse_right_inv (hsrc₂ t ht)]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) τ := mem_ball_self hτ
  have heq0 : L₁ (π q + 0) = L₂ (π q + 0) := by
    simp [L₁, L₂, (hld x₁).localInverse_left_inv hq₁, (hld x₂).localInverse_left_inv hq₂]
  exact hsep.eqOn_of_comp_eqOn hinj isPreconnected_ball hc₁ hc₂ hcomp h0 heq0

private lemma exists_local_radius_cover
    {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
    {π : X → ℂ} (hld : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 π) {K : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ (r : X → ℝ) (s : Finset X),
      (∀ x, 0 < r x) ∧
      (∀ x, ball (π x) (2 * r x) ⊆ (hld x).localInverse.source) ∧
      s.Nonempty ∧
      K ⊆ ⋃ x ∈ s, (hld x).localInverse '' ball (π x) (r x / 4) := by
  have hr_ex : ∀ x : X, ∃ rx : ℝ, 0 < rx ∧ ball (π x) (2 * rx) ⊆ (hld x).localInverse.source := by
    intro x
    obtain ⟨ρ, hρ, hsub⟩ :=
      Metric.isOpen_iff.mp (hld x).localInverse_open_source (π x) (hld x).localInverse_mem_source
    refine ⟨ρ / 2, half_pos hρ, ?_⟩
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hsub
  choose r hr_pos hr_sub using hr_ex
  let B₄ : X → Set X := fun x ↦ (hld x).localInverse '' ball (π x) (r x / 4)
  have hB₄_open : ∀ x : X, IsOpen (B₄ x) := fun x ↦
    (hld x).localInverse.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball (by linarith [hr_pos x])).trans (hr_sub x))
  have hx_mem : ∀ x : X, x ∈ B₄ x := fun x ↦
    ⟨π x, mem_ball_self (by linarith [hr_pos x]),
      (hld x).localInverse_left_inv (hld x).localInverse_mem_target⟩
  obtain ⟨s, hKsub⟩ :=
    hK.elim_finite_subcover B₄ hB₄_open fun x _ ↦ mem_iUnion.mpr ⟨x, hx_mem x⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hKne
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.mp (hKsub hq₀)
    exact ⟨x, hx⟩
  exact ⟨r, s, hr_pos, hr_sub, hs_ne, hKsub⟩

private lemma exists_local_translation_flow
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    {π : X → ℂ} (hπ : IsNonCritical π) (hld : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 π)
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ (r : X → ℝ) (s : Finset X) (τ₀ : ℝ) (V₄ V₂ V₁ : Set X) (Φ : ℂ → X → X),
      (∀ x, 0 < r x) ∧
      (∀ x, ball (π x) (2 * r x) ⊆ (hld x).localInverse.source) ∧
      0 < τ₀ ∧ (∀ x ∈ s, τ₀ ≤ r x) ∧
      IsOpen V₄ ∧ IsOpen V₂ ∧ IsOpen V₁ ∧
      K ⊆ V₄ ∧ V₄ ⊆ V₂ ∧ V₂ ⊆ V₁ ∧
      V₄ = (⋃ x ∈ s, (hld x).localInverse '' ball (π x) (r x / 4)) ∧
      (∀ {x : X}, x ∈ s → ∀ {q : X}, q ∈ (hld x).localInverse '' ball (π x) (r x) →
        ∀ {t : ℂ}, t ∈ ball (0 : ℂ) τ₀ →
          π q + t ∈ (hld x).localInverse.source ∧
            Φ t q = (hld x).localInverse (π q + t)) ∧
      (∀ q ∈ V₁, Φ 0 q = q) ∧
      (∀ {t : ℂ} {q : X}, t ∈ ball (0 : ℂ) τ₀ → q ∈ V₁ →
        ContinuousAt (fun tq : ℂ × X ↦ Φ tq.1 tq.2) (t, q)) ∧
      (∀ {t : ℂ}, t ∈ ball (0 : ℂ) τ₀ → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (Φ t) V₁) ∧
      (∀ {t : ℂ} {q : X}, t ∈ ball (0 : ℂ) (τ₀ / 2) → q ∈ V₂ →
        Φ t q ∈ V₁ ∧ Φ (-t) (Φ t q) = q) ∧
      (∀ {t : ℂ} {q : X}, t ∈ ball (0 : ℂ) (τ₀ / 4) → q ∈ V₄ → Φ t q ∈ V₂) := by
  classical
  obtain ⟨r, s, hr_pos, hr_sub, hs_ne, hKsub⟩ := exists_local_radius_cover hld hK hKne
  let L : X → PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ X 1 := fun x ↦ (hld x).localInverse
  let B₄ : X → Set X := fun x ↦ L x '' ball (π x) (r x / 4)
  let B₂ : X → Set X := fun x ↦ L x '' ball (π x) (r x / 2)
  let B₁ : X → Set X := fun x ↦ L x '' ball (π x) (r x)
  have hB₄_sub_B₂ : ∀ x, B₄ x ⊆ B₂ x := fun x ↦
    image_mono (ball_subset_ball (by linarith [hr_pos x]))
  have hB₂_sub_B₁ : ∀ x, B₂ x ⊆ B₁ x := fun x ↦
    image_mono (ball_subset_ball (by linarith [hr_pos x]))
  have hB_open : ∀ (c : ℝ), 0 < c → c ≤ 2 → ∀ x : X, IsOpen (L x '' ball (π x) (c * r x)) :=
    fun c _ hc2 x ↦
      (L x).toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
        ((ball_subset_ball (by nlinarith [hr_pos x])).trans (hr_sub x))
  have hB₄_open : ∀ x, IsOpen (B₄ x) := fun x ↦ by
    simpa [B₄, div_eq_inv_mul] using hB_open (1 / 4) (by norm_num) (by norm_num) x
  have hB₂_open : ∀ x, IsOpen (B₂ x) := fun x ↦ by
    simpa [B₂, div_eq_inv_mul] using hB_open (1 / 2) (by norm_num) (by norm_num) x
  have hB₁_open : ∀ x, IsOpen (B₁ x) := fun x ↦ by
    simpa [B₁] using hB_open 1 (by norm_num) (by norm_num) x
  let V₄ : Set X := ⋃ x ∈ s, B₄ x
  let V₂ : Set X := ⋃ x ∈ s, B₂ x
  let V₁ : Set X := ⋃ x ∈ s, B₁ x
  have hV₄_open : IsOpen V₄ := isOpen_biUnion fun x _ ↦ hB₄_open x
  have hV₂_open : IsOpen V₂ := isOpen_biUnion fun x _ ↦ hB₂_open x
  have hV₁_open : IsOpen V₁ := isOpen_biUnion fun x _ ↦ hB₁_open x
  have hV₄_sub_V₂ : V₄ ⊆ V₂ := iUnion₂_mono fun x _ ↦ hB₄_sub_B₂ x
  have hV₂_sub_V₁ : V₂ ⊆ V₁ := iUnion₂_mono fun x _ ↦ hB₂_sub_B₁ x
  let τ₀ : ℝ := s.inf' hs_ne r
  have hτ₀_pos : 0 < τ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hr_pos x
  have hτ₀_le : ∀ x ∈ s, τ₀ ≤ r x := fun x hx ↦ Finset.inf'_le r hx
  have hB₁_props : ∀ {x q : X}, q ∈ B₁ x → q ∈ (L x).target ∧ π q ∈ ball (π x) (r x) := by
    rintro x _ ⟨w, hw, rfl⟩
    have hw_src : w ∈ (L x).source := (ball_subset_ball (by linarith [hr_pos x])) hw |> hr_sub x
    have hπw : π (L x w) = w := (hld x).localInverse_right_inv hw_src
    exact ⟨(L x).map_source hw_src, by rwa [hπw]⟩
  have hadd_src : ∀ {x : X}, x ∈ s → ∀ {q : X}, q ∈ B₁ x → ∀ {t : ℂ},
      t ∈ ball (0 : ℂ) τ₀ → π q + t ∈ (L x).source := by
    intro x hx q hq t ht
    obtain ⟨-, hπq⟩ := hB₁_props hq
    apply hr_sub x
    rw [mem_ball, dist_eq_norm] at hπq ht ⊢
    have hle := hτ₀_le x hx
    calc ‖π q + t - π x‖ = ‖(π q - π x) + t‖ := by ring_nf
      _ ≤ ‖π q - π x‖ + ‖t‖ := norm_add_le _ _
      _ < r x + r x := by simpa using add_lt_add_of_lt_of_le hπq (ht.le.trans hle)
      _ = 2 * r x := by ring
  have hex_idx : ∀ q, q ∈ V₁ → ∃ x ∈ s, q ∈ B₁ x := by
    intro q hq
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.mp hq
    exact ⟨x, hx, hqx⟩
  choose xOf hxOf_mem hq_xOf using hex_idx
  let Φ : ℂ → X → X := fun t q ↦
    if hq : q ∈ V₁ then L (xOf q hq) (π q + t) else q
  have hΦ_eq : ∀ {x : X}, x ∈ s → ∀ {q : X}, q ∈ B₁ x → ∀ {t : ℂ},
      t ∈ ball (0 : ℂ) τ₀ → Φ t q = L x (π q + t) := by
    intro x hx q hq t ht
    have hqV₁ : q ∈ V₁ := mem_biUnion hx hq
    simp only [Φ, hqV₁, ↓reduceDIte]
    exact localInverse_add_eq hld hτ₀_pos (hB₁_props (hq_xOf q hqV₁)).1 (hB₁_props hq).1
      (fun _ ht' ↦ hadd_src (hxOf_mem q hqV₁) (hq_xOf q hqV₁) ht')
      (fun _ ht' ↦ hadd_src hx hq ht') t ht
  refine ⟨r, s, τ₀, V₄, V₂, V₁, Φ, hr_pos, hr_sub, hτ₀_pos, hτ₀_le, hV₄_open, hV₂_open,
    hV₁_open, hKsub, hV₄_sub_V₂, hV₂_sub_V₁, rfl,
    by intro x hx q hq t ht; exact ⟨hadd_src hx hq ht, hΦ_eq hx hq ht⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.mp hq
    rw [hΦ_eq hx hqx (mem_ball_self hτ₀_pos), add_zero]
    exact (hld x).localInverse_left_inv (hB₁_props hqx).1
  · intro t q ht hq
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.mp hq
    have hloc : (fun tq : ℂ × X ↦ L x (π tq.2 + tq.1)) =ᶠ[𝓝 (t, q)]
        (fun tq : ℂ × X ↦ Φ tq.1 tq.2) := by
      filter_upwards [(isOpen_ball.prod (hB₁_open x)).mem_nhds ⟨ht, hqx⟩] with ⟨t', q'⟩ ⟨ht', hq'⟩
      exact (hΦ_eq hx hq' ht').symm
    have hinner : ContinuousAt (fun tq : ℂ × X ↦ π tq.2 + tq.1) (t, q) :=
      (ContinuousAt.comp (x := (t, q)) (hπ.mdifferentiable q).continuousAt continuousAt_snd).add
        continuousAt_fst
    exact (ContinuousAt.comp (x := (t, q))
      ((L x).toOpenPartialHomeomorph.continuousAt (hadd_src hx hqx ht)) hinner).congr hloc
  · intro t ht q hq
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.mp hq
    have hloc : Φ t =ᶠ[𝓝 q] ((L x) ∘ (fun w : ℂ ↦ w + t) ∘ π) := by
      filter_upwards [(hB₁_open x).mem_nhds hqx] with q' hq'
      exact hΦ_eq hx hq' ht
    have hadd_mdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ w + t) (π q) :=
      (differentiableAt_id.add (differentiableAt_const t)).mdifferentiableAt
    have hL_mdiff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (L x) (π q + t) :=
      (L x).mdifferentiableAt one_ne_zero (hadd_src hx hqx ht)
    exact ((hL_mdiff.comp q (hadd_mdiff.comp q (hπ.mdifferentiable q))).congr_of_eventuallyEq
      hloc).mdifferentiableWithinAt
  · intro t q ht hq
    obtain ⟨x, hx, ⟨w, hw, rfl⟩⟩ := mem_iUnion₂.mp hq
    have hw_src : w ∈ (L x).source := (ball_subset_ball (by linarith [hr_pos x])) hw |> hr_sub x
    have hπw : π (L x w) = w := (hld x).localInverse_right_inv hw_src
    have ht₀ : t ∈ ball (0 : ℂ) τ₀ := ball_subset_ball (by linarith) ht
    have hnt₀ : -t ∈ ball (0 : ℂ) τ₀ := by
      rw [mem_ball_zero_iff, norm_neg]
      exact (mem_ball_zero_iff.mp ht).trans (by linarith)
    have hq_B₁ : L x w ∈ B₁ x := hB₂_sub_B₁ x ⟨w, hw, rfl⟩
    have hwt_ball : w + t ∈ ball (π x) (r x) := by
      rw [mem_ball, dist_eq_norm] at hw ht ⊢
      have hle := hτ₀_le x hx
      calc ‖w + t - π x‖ = ‖(w - π x) + t‖ := by ring_nf
        _ ≤ ‖w - π x‖ + ‖t‖ := norm_add_le _ _
        _ < r x / 2 + τ₀ / 2 := add_lt_add hw (by simpa using ht)
        _ ≤ r x / 2 + r x / 2 := by linarith
        _ = r x := by ring
    have hΦtq : Φ t (L x w) = L x (w + t) := by rw [hΦ_eq hx hq_B₁ ht₀, hπw]
    have hΦtq_B₁ : Φ t (L x w) ∈ B₁ x := hΦtq ▸ ⟨w + t, hwt_ball, rfl⟩
    refine ⟨mem_biUnion hx hΦtq_B₁, ?_⟩
    have hwt_src : w + t ∈ (L x).source :=
      (ball_subset_ball (by linarith [hr_pos x])) hwt_ball |> hr_sub x
    rw [hΦ_eq hx hΦtq_B₁ hnt₀, hΦtq, (hld x).localInverse_right_inv hwt_src, add_neg_cancel_right]
  · intro t q ht hq
    obtain ⟨x, hx, ⟨w, hw, rfl⟩⟩ := mem_iUnion₂.mp hq
    have hw_src : w ∈ (L x).source := (ball_subset_ball (by linarith [hr_pos x])) hw |> hr_sub x
    have hπw : π (L x w) = w := (hld x).localInverse_right_inv hw_src
    have ht₀ : t ∈ ball (0 : ℂ) τ₀ := ball_subset_ball (by linarith) ht
    have hq_B₁ : L x w ∈ B₁ x := hB₂_sub_B₁ x (hB₄_sub_B₂ x ⟨w, hw, rfl⟩)
    rw [hΦ_eq hx hq_B₁ ht₀, hπw]
    refine mem_biUnion hx ⟨w + t, ?_, rfl⟩
    rw [mem_ball, dist_eq_norm] at hw ht ⊢
    have hle := hτ₀_le x hx
    calc ‖w + t - π x‖ = ‖(w - π x) + t‖ := by ring_nf
      _ ≤ ‖w - π x‖ + ‖t‖ := norm_add_le _ _
      _ < r x / 4 + τ₀ / 4 := add_lt_add hw (by simpa using ht)
      _ ≤ r x / 4 + r x / 4 := by linarith
      _ = r x / 2 := by ring

private theorem exists_biholomorph_displace_of_isNonCritical
    {X : Type u} [MetricSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {π : X → ℂ} (hπ : IsNonCritical π) {K U : Set X} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {δ : ℝ} (hδ : 0 < δ) {ι : Type*} [Finite ι] {p : ι → X} (hpK : ∀ j, p j ∈ K)
    (hp_bdry : ∀ j, ∃ W : Set X, IsOpen W ∧ p j ∈ W ∧ W ∩ K ⊆ frontier K) :
    ∃ V : Set X, ∃ γ γ_inv : X → X,
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ IsOpen (γ '' V) ∧ Set.BijOn γ V (γ '' V) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) γ V ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) γ_inv (γ '' V) ∧
        (∀ x ∈ V, γ_inv (γ x) = x) ∧ (∀ y ∈ γ '' V, γ (γ_inv y) = y) ∧
        (∃ c : ℝ, 0 ≤ c ∧ c < δ ∧ ∀ x ∈ V, dist (γ x) x ≤ c) ∧
        ∀ j : ι, p j ∉ γ '' K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨∅, id, id, isOpen_empty, empty_subset _, empty_subset _, by simp,
      by simp, mdifferentiableOn_empty, by simp, fun _ hx ↦ False.elim hx,
      by simp, ⟨0, le_rfl, hδ, fun _ hx ↦ False.elim hx⟩, fun j ↦ False.elim (hpK j)⟩
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  have hld : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 π := isLocalDiffeomorph_of_isNonCritical hπ
  obtain ⟨r, s, τ₀, V₄, V₂, V₁, Φ, hr_pos, _, hτ₀_pos, _, hV₄_open, hV₂_open, _,
    hKsub, hV₄_sub_V₂, hV₂_sub_V₁, hV₄_def, hΦ_chart, hΦ_zero, hΦ_joint_contAt,
    hΦ_mdiff, hΦ_inv_V₂, hΦ_V₄_to_V₂⟩ := exists_local_translation_flow hπ hld hK hKne
  obtain ⟨V, hVo, hKV, hVcl_sub, hVcl_comp⟩ :=
    exists_open_between_and_isCompact_closure hK (hU.inter hV₄_open) (subset_inter hKU hKsub)
  have hVcl_V₄ : closure V ⊆ V₄ := hVcl_sub.trans inter_subset_right
  have hV_U : V ⊆ U := subset_closure.trans (hVcl_sub.trans inter_subset_left)
  choose W hWo hpW hWK using hp_bdry
  have hev_dist : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ q ∈ closure V, dist (Φ t q) q < δ / 2 := by
    refine hVcl_comp.eventually_forall_of_forall_eventually fun q hq ↦ ?_
    have hqV₁ : q ∈ V₁ := hV₂_sub_V₁ (hV₄_sub_V₂ (hVcl_V₄ hq))
    have hc : ContinuousAt (fun tq : ℂ × X ↦ dist (Φ tq.1 tq.2) tq.2) (0, q) :=
      (hΦ_joint_contAt (mem_ball_self hτ₀_pos) hqV₁).dist continuousAt_snd
    exact hc.eventually (gt_mem_nhds (by simp [hΦ_zero q hqV₁, half_pos hδ]))
  have hev_W : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j : ι, Φ t (p j) ∈ W j := by
    refine eventually_all.mpr fun j ↦ ?_
    have hpV₁ : p j ∈ V₁ := hV₂_sub_V₁ (hV₄_sub_V₂ (hKsub (hpK j)))
    have hpair : ContinuousAt (fun t : ℂ ↦ (t, p j)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have hc : ContinuousAt (fun t : ℂ ↦ Φ t (p j)) 0 :=
      (hΦ_joint_contAt (mem_ball_self hτ₀_pos) hpV₁).comp_of_eq hpair rfl
    exact hc.eventually ((hWo j).mem_nhds (by simpa [hΦ_zero (p j) hpV₁] using hpW j))
  have hmem_nhds : {t : ℂ | t ∈ ball (0 : ℂ) (τ₀ / 4) ∧
      (∀ q ∈ closure V, dist (Φ t q) q < δ / 2) ∧ ∀ j : ι, Φ t (p j) ∈ W j} ∈ 𝓝 (0 : ℂ) :=
    inter_mem (ball_mem_nhds (0 : ℂ) (by linarith)) (inter_mem hev_dist hev_W)
  obtain ⟨τ, hτ_pos, hτ_spec⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  let B : Set ℂ := ball (0 : ℂ) τ
  have hB_sub_τ₄ : B ⊆ ball (0 : ℂ) (τ₀ / 4) := fun t ht ↦ (hτ_spec ht).1
  let U_good : ι → Set ℂ := fun j ↦ {t ∈ B | Φ t (p j) ∉ K}
  have hU_good_open : ∀ j : ι, IsOpen (U_good j) := by
    intro j
    have hpV₁ : p j ∈ V₁ := hV₂_sub_V₁ (hV₄_sub_V₂ (hKsub (hpK j)))
    have hcont : ContinuousOn (fun t : ℂ ↦ Φ t (p j)) B := fun t ht ↦ by
      have hpair : ContinuousAt (fun t' : ℂ ↦ (t', p j)) t :=
        continuousAt_id.prodMk continuousAt_const
      exact ((hΦ_joint_contAt (ball_subset_ball (by linarith) (hB_sub_τ₄ ht)) hpV₁).comp_of_eq
        hpair rfl).continuousWithinAt
    exact hcont.isOpen_inter_preimage isOpen_ball hK.isClosed.isOpen_compl
  have hU_good_dense : ∀ (j : ι) (O : Set ℂ),
      IsOpen O → O ⊆ B → O.Nonempty → (O ∩ U_good j).Nonempty := by
    intro j O hOo hOB ⟨t₁, ht₁⟩
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp (hV₄_def ▸ hKsub (hpK j))
    have hp_B₁ : p j ∈ (hld x).localInverse '' ball (π x) (r x) :=
      image_mono (ball_subset_ball (by linarith [hr_pos x])) hpx
    let Lx := (hld x).localInverse
    let O' : Set ℂ := (fun t : ℂ ↦ π (p j) + t) '' O
    have hO'_open : IsOpen O' := isOpenMap_add_left (π (p j)) O hOo
    have hO'_sub : O' ⊆ Lx.source := by
      rintro _ ⟨t, htO, rfl⟩
      exact (hΦ_chart hx hp_B₁ (ball_subset_ball (by linarith) (hB_sub_τ₄ (hOB htO)))).1
    let M : Set X := Lx '' O'
    have hM_open : IsOpen M :=
      Lx.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO'_open hO'_sub
    have hM_ne : M.Nonempty := ⟨Lx (π (p j) + t₁), π (p j) + t₁, ⟨t₁, ht₁, rfl⟩, rfl⟩
    have hM_eq : ∀ {t : ℂ}, t ∈ O → Lx (π (p j) + t) = Φ t (p j) := fun htO ↦
      (hΦ_chart hx hp_B₁ (ball_subset_ball (by linarith) (hB_sub_τ₄ (hOB htO)))).2.symm
    have hM_not_sub : ¬ M ⊆ K := by
      intro hMK
      obtain ⟨y, hyM⟩ := hM_ne
      have hy_int : y ∈ interior K := interior_maximal hMK hM_open hyM
      obtain ⟨_, ⟨t, htO, rfl⟩, rfl⟩ := hyM
      have hyW : Lx (π (p j) + t) ∈ W j := by
        rw [hM_eq htO]
        exact (hτ_spec (hOB htO)).2.2 j
      have hy_fr : Lx (π (p j) + t) ∈ frontier K := hWK j ⟨hyW, hMK ⟨_, ⟨t, htO, rfl⟩, rfl⟩⟩
      exact hy_fr.2 hy_int
    obtain ⟨_, ⟨_, ⟨t₂, ht₂O, rfl⟩, rfl⟩, ht₂K⟩ := not_subset.mp hM_not_sub
    rw [hM_eq ht₂O] at ht₂K
    exact ⟨t₂, ht₂O, hOB ht₂O, ht₂K⟩
  obtain ⟨t₀, ht₀B, ht₀_all⟩ :=
    exists_mem_iInter_of_finite isOpen_ball (nonempty_ball.mpr hτ_pos) hU_good_open hU_good_dense
  have hnt₀B : -t₀ ∈ B := by
    rw [mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.mp ht₀B
  have ht₀_τ₄ : t₀ ∈ ball (0 : ℂ) (τ₀ / 4) := hB_sub_τ₄ ht₀B
  have hnt₀_τ₄ : -t₀ ∈ ball (0 : ℂ) (τ₀ / 4) := hB_sub_τ₄ hnt₀B
  have ht₀_τ₂ : t₀ ∈ ball (0 : ℂ) (τ₀ / 2) := ball_subset_ball (by linarith) ht₀_τ₄
  have hnt₀_τ₂ : -t₀ ∈ ball (0 : ℂ) (τ₀ / 2) := ball_subset_ball (by linarith) hnt₀_τ₄
  have ht₀_τ₀ : t₀ ∈ ball (0 : ℂ) τ₀ := ball_subset_ball (by linarith) ht₀_τ₂
  have hnt₀_τ₀ : -t₀ ∈ ball (0 : ℂ) τ₀ := ball_subset_ball (by linarith) hnt₀_τ₂
  let γ : X → X := Φ (-t₀)
  let γ_inv : X → X := Φ t₀
  have hV_V₄ : V ⊆ V₄ := subset_closure.trans hVcl_V₄
  have hleft_inv : ∀ x ∈ V, γ_inv (γ x) = x := fun x hx ↦ by
    simpa [γ, γ_inv] using (hΦ_inv_V₂ hnt₀_τ₂ (hV₄_sub_V₂ (hV_V₄ hx))).2
  have himg_eq : γ '' V = V₂ ∩ γ_inv ⁻¹' V := by
    ext y
    constructor
    · rintro ⟨x, hxV, rfl⟩
      exact ⟨hΦ_V₄_to_V₂ hnt₀_τ₄ (hV_V₄ hxV),
        mem_preimage.mpr (by rw [hleft_inv x hxV]; exact hxV)⟩
    · rintro ⟨hyV₂, hyV⟩
      exact ⟨γ_inv y, hyV, (hΦ_inv_V₂ ht₀_τ₂ hyV₂).2⟩
  have himg_open : IsOpen (γ '' V) := by
    rw [himg_eq]
    exact ((hΦ_mdiff ht₀_τ₀).continuousOn.mono hV₂_sub_V₁).isOpen_inter_preimage hV₂_open hVo
  have hright_inv : ∀ y ∈ γ '' V, γ (γ_inv y) = y := by
    rintro _ ⟨x, hxV, rfl⟩
    exact congrArg γ (hleft_inv x hxV)
  have hinj_V : InjOn γ V := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    rw [← hleft_inv x₁ hx₁, ← hleft_inv x₂ hx₂, heq]
  refine ⟨V, γ, γ_inv, hVo, hKV, hV_U, himg_open,
    ⟨mapsTo_image γ V, hinj_V, surjOn_image γ V⟩,
    (hΦ_mdiff hnt₀_τ₀).mono (hV_V₄.trans (hV₄_sub_V₂.trans hV₂_sub_V₁)),
    (hΦ_mdiff ht₀_τ₀).mono (himg_eq.subset.trans (inter_subset_left.trans hV₂_sub_V₁)),
    hleft_inv, hright_inv,
    ⟨δ / 2, by linarith, by linarith, fun x hx ↦
      ((hτ_spec hnt₀B).2.1 x (subset_closure hx)).le⟩, ?_⟩
  intro j ⟨q, hqK, hγq⟩
  have hq_eq : q = Φ t₀ (p j) := by
    have := hleft_inv q (hKV hqK)
    simpa [γ, γ_inv, hγq] using this.symm
  exact (mem_iInter.mp ht₀_all j).2 (hq_eq ▸ hqK)

/-- **Biholomorphic displacement of boundary points**: on an open Riemann surface `X` equipped
with a compatible metric, given a compact subset `K ⊆ U` (`U` open), `δ > 0`, and finitely many
points `p j ∈ K` admitting open neighborhoods `W j` with `W j ∩ K ⊆ frontier K`, there exist an
open neighborhood `V` of `K` inside `U` and mutually inverse holomorphic maps `γ : V → γ '' V`
and `γ_inv : γ '' V → V` onto an open subset `γ '' V` such that `dist (γ x) x ≤ c < δ` uniformly
on `V` and `p j ∉ γ '' K` for all `j`. -/
@[megatheorem_corollary]
theorem exists_biholomorph_displace_boundary_points
    {X : Type u} [MetricSpace X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (hOpen : ¬ CompactSpace X)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {δ : ℝ} (hδ : 0 < δ) {ι : Type*} [Finite ι] {p : ι → X} (hpK : ∀ j, p j ∈ K)
    (hp_bdry : ∀ j, ∃ W : Set X, IsOpen W ∧ p j ∈ W ∧ W ∩ K ⊆ frontier K) :
    ∃ V : Set X, ∃ γ γ_inv : X → X,
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ IsOpen (γ '' V) ∧ Set.BijOn γ V (γ '' V) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) γ V ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) γ_inv (γ '' V) ∧
        (∀ x ∈ V, γ_inv (γ x) = x) ∧ (∀ y ∈ γ '' V, γ (γ_inv y) = y) ∧
        (∃ c : ℝ, 0 ≤ c ∧ c < δ ∧ ∀ x ∈ V, dist (γ x) x ≤ c) ∧
        ∀ j : ι, p j ∉ γ '' K := by
  obtain ⟨π, hπ⟩ := exists_global_isNonCritical hOpen
  exact exists_biholomorph_displace_of_isNonCritical hπ hK hU hKU hδ hpK hp_bdry

/-- Supremum-form wrapper for `exists_biholomorph_displace_boundary_points`, recording boundedness
above together with `sSup ((fun x ↦ dist (γ x) x) '' V) < δ`. -/
@[megatheorem_corollary]
theorem exists_biholomorph_displace_boundary_points_sSup
    {X : Type u} [MetricSpace X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (hOpen : ¬ CompactSpace X)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {δ : ℝ} (hδ : 0 < δ) {ι : Type*} [Finite ι] {p : ι → X} (hpK : ∀ j, p j ∈ K)
    (hp_bdry : ∀ j, ∃ W : Set X, IsOpen W ∧ p j ∈ W ∧ W ∩ K ⊆ frontier K) :
    ∃ V : Set X, ∃ γ γ_inv : X → X,
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ IsOpen (γ '' V) ∧ Set.BijOn γ V (γ '' V) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) γ V ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) γ_inv (γ '' V) ∧
        (∀ x ∈ V, γ_inv (γ x) = x) ∧ (∀ y ∈ γ '' V, γ (γ_inv y) = y) ∧
        BddAbove ((fun x ↦ dist (γ x) x) '' V) ∧
        sSup ((fun x ↦ dist (γ x) x) '' V) < δ ∧
        ∀ j : ι, p j ∉ γ '' K := by
  obtain ⟨V, γ, γ_inv, hVo, hKV, hVU, himg_o, hbij, hγ, hγ_inv, hleft, hright,
    ⟨c, _, hc_lt, hc⟩, hdisj⟩ :=
    exists_biholomorph_displace_boundary_points hOpen hK hU hKU hδ hpK hp_bdry
  refine ⟨V, γ, γ_inv, hVo, hKV, hVU, himg_o, hbij, hγ, hγ_inv, hleft, hright,
    ⟨c, by rintro _ ⟨x, hx, rfl⟩; exact hc x hx⟩, ?_, hdisj⟩
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · simpa using hδ
  · refine (csSup_le (hVne.image _) ?_).trans_lt hc_lt
    rintro _ ⟨x, hx, rfl⟩
    exact hc x hx

end BiholomorphicDisplacement

end PaperLib.RiemannSurface

end
