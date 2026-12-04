/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.ProductSpacetime

import PaperLib.Geometry.Lorentzian.TemporalSmoothing
import PaperLib.Topology.Manifold.Contractible
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Circle

/-!
# The Bernal--Sánchez Smooth Spacetime Splitting Theorem

This module proves the Bernal--Sánchez smooth orthogonal splitting theorem for globally hyperbolic
Lorentzian spacetimes in arbitrary spatial dimension `n : ℕ` (under standard Lean axioms), together
with a direct `1`-manifold classification proof of the `(0 + 1)`-dimensional case, product-spacetime
witnesses, `[Nontrivial]` hypothesis-sharpness counterexamples, and smooth Cauchy-surface
uniqueness consequences:

1. **Direct `(0 + 1)`-dimensional splitting & sharpness counterexamples**:
   - `TauCeti.Manifold.not_compactSpace_of_isCausalSpacetime_zero`: no connected compact Hausdorff
     second-countable smooth `1`-manifold admits a causal Lorentzian spacetime structure.
   - `TauCeti.Manifold.hasSmoothSpacetimeSplitting_zero_of_isCausalSpacetime` and
     `TauCeti.Manifold.globallyHyperbolicSplitting_zero`: every connected Hausdorff
     second-countable smooth `1`-manifold equipped with a causal (in particular globally
     hyperbolic) Lorentzian metric of signature `(0, 1)` and time orientation admits a smooth
     spacetime splitting under standard Lean axioms.
   - `TauCeti.Manifold.exists_globallyHyperbolic_hasSmoothSpacetimeSplitting`: active
     product-spacetime witnesses on `EuclideanSpace ℝ (Fin (n + 1))` for every `n : ℕ`.
   - `TauCeti.Manifold.exists_compact_lorentzian_not_hasSmoothSpacetimeSplitting`: `[Nontrivial]`
     sharpness counterexample on `Circle` showing that dropping `IsGloballyHyperbolic`
     (specifically causality) refutes `HasSmoothSpacetimeSplitting`.
   - `TauCeti.Manifold.isEmpty_connected_prod_real_homeomorph_bool_prod_real`: `[Nontrivial]`
     sharpness counterexample showing that dropping `ConnectedSpace` refutes splitting over a
     single connected Cauchy manifold.
2. **General Bernal--Sánchez smooth spacetime splitting theorem**:
   - `TauCeti.Manifold.bernal_sanchez_splitting`: every connected Hausdorff second-countable smooth
     `(n + 1)`-dimensional globally hyperbolic spacetime admits a smooth spacetime splitting,
     proved via smooth Cauchy temporal function existence (`TemporalSmoothing`) and unit-speed
     timelike gradient flow (`TemporalSplitting`).
3. **Connected slice & smooth Cauchy-surface consequences**:
   - `TauCeti.Manifold.hasSmoothSpacetimeSplitting_of_isGloballyHyperbolic`
   - `TauCeti.Manifold.exists_connected_isSmoothSpacetimeSplitting_of_isGloballyHyperbolic`
   - `TauCeti.Manifold.diffeomorph_of_isCauchySurface_of_isGloballyHyperbolic`
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function Manifold Metric Module Set Topology
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

universe u

/-! ### 1. `(0 + 1)`-Dimensional Splitting & Hypothesis-Sharpness Counterexamples (under standard
  Lean axioms) -/

section StandardLeanAxiomsZeroDimAndSharpness

/-- On a `1`-dimensional tangent space (`finrank = 1`), every tangent vector is a scalar multiple
of the nowhere-vanishing time-orientation vector `τ x`. -/
private theorem exists_eq_smul_timeOrientation_of_finrank_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : finrank ℝ E = 1)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g)
    (x : X) (v : TangentSpace I x) :
    ∃ c : ℝ, v = c • τ x := by
  have hrank : finrank ℝ (TangentSpace I x) = 1 := hdim
  have htop : Submodule.span ℝ {τ x} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton (τ.apply_ne_zero x), hrank]
  have hv : v ∈ Submodule.span ℝ {τ x} := htop ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨c, hc.symm⟩

/-- On a `1`-dimensional tangent space, any nonzero vector whose `g`-pairing with `τ x` is negative
is future-pointing timelike. -/
private theorem isFutureTimelikeVector_of_pairing_neg_of_finrank_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : finrank ℝ E = 1)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {x : X} {v : TangentSpace I x} (hneg : g x (τ x) v < 0) :
    IsFutureTimelikeVector τ x v := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_timeOrientation_of_finrank_one hdim τ x v
  have hτ : g x (τ x) (τ x) < 0 := τ.timelike x
  have hc : 0 < c := by
    rw [map_smul, smul_eq_mul] at hneg
    exact pos_of_mul_neg_left hneg hτ.le
  exact (τ.isFutureTimelikeVector_self x).smul hc

/-- Along a smooth curve `γ : ℝ → X`, the pairing `t ↦ g (γ t) (τ (γ t)) (curveVelocity I γ t)` is
continuous. -/
private theorem continuous_pairing_timeOrientation_curveVelocity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g)
    {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    Continuous (fun t : ℝ ↦ g (γ t) (τ (γ t)) (curveVelocity I γ t)) := by
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have hlift₀ : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (curveVelocityLift I γ) := by
    rw [← contMDiffOn_univ, ← curveVelocityLiftWithin_univ]
    exact hγ.contMDiffOn.contMDiffOn_curveVelocityLiftWithin
      (m := (∞ : ℕ∞ω)) (by simp) uniqueMDiffOn_univ
  have hlift : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) :=
    hlift₀.congr fun t ↦ TotalSpace.ext (by rw [curveVelocityLift_proj])
      (by rw [curveVelocityLift_snd]; rfl)
  have hτ : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t : ℝ ↦ TotalSpace.mk' E (γ t) (τ (γ t))) :=
    (τ.contMDiff.comp hγ).congr fun _ ↦ rfl
  rw [continuous_iff_continuousAt]
  intro t₀
  let x₀ := γ t₀
  let e := trivializationAt E (fun y : X ↦ TangentSpace I y) x₀
  have hG_cont : ContinuousAt
      (fun s : ℝ ↦ tangentBilinFormInCoordinates x₀ (γ s) (g (γ s))) t₀ :=
    continuousAt_tangentBilinFormInCoordinates (g.contMDiff.comp hγ).continuous.continuousAt
  have hu_cont : ContinuousAt (fun s : ℝ ↦ (e ⟨γ s, τ (γ s)⟩).2) t₀ :=
    ((FiberBundle.continuousAt_totalSpace E _).mp hτ.continuous.continuousAt).2
  have hv_cont : ContinuousAt (fun s : ℝ ↦ (e ⟨γ s, curveVelocity I γ s⟩).2) t₀ :=
    ((FiberBundle.continuousAt_totalSpace E _).mp hlift.continuous.continuousAt).2
  have hcoord_cont : ContinuousAt
      (fun s : ℝ ↦ tangentBilinFormInCoordinates x₀ (γ s) (g (γ s))
        (e ⟨γ s, τ (γ s)⟩).2 (e ⟨γ s, curveVelocity I γ s⟩).2) t₀ :=
    (hG_cont.clm_apply hu_cont).clm_apply hv_cont
  refine hcoord_cont.congr ?_
  have hnhds : ∀ᶠ s : ℝ in 𝓝 t₀, γ s ∈ e.baseSet :=
    hγ.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x₀))
  filter_upwards [hnhds] with s hs
  rw [tangentBilinFormInCoordinates_apply x₀ hs]
  have hsymm_eval : ∀ w : TangentSpace I (γ s), e.symm (γ s) (e ⟨γ s, w⟩).2 = w := fun w ↦ by
    rw [← e.symmL_apply (R := ℝ) hs,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hs,
      e.symmL_continuousLinearMapAt hs]
  rw [hsymm_eval, hsymm_eval]

/-- On a `1`-dimensional smooth manifold, along any smooth curve `γ : ℝ → X` with nowhere-vanishing
velocity, either `γ` or `t ↦ γ (-t)` is a globally smooth future-pointing timelike curve. -/
private theorem isFutureTimelikeCurve_or_comp_neg_of_finrank_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : finrank ℝ E = 1)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g)
    {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hvel : ∀ t : ℝ, curveVelocity I γ t ≠ 0) :
    IsFutureTimelikeCurve τ γ ∨ IsFutureTimelikeCurve τ (fun t : ℝ ↦ γ (-t)) := by
  let φ : ℝ → ℝ := fun t ↦ g (γ t) (τ (γ t)) (curveVelocity I γ t)
  have hφ_cont : Continuous φ := continuous_pairing_timeOrientation_curveVelocity τ hγ
  have hφ_ne : ∀ t : ℝ, φ t ≠ 0 := by
    intro t
    obtain ⟨c, hc⟩ := exists_eq_smul_timeOrientation_of_finrank_one hdim τ (γ t)
      (curveVelocity I γ t)
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp only [zero_smul] at hc
      exact hvel t hc
    dsimp only [φ]
    rw [hc, map_smul, smul_eq_mul]
    exact mul_ne_zero hc0 (τ.timelike (γ t)).ne
  rcases lt_or_gt_of_ne (hφ_ne 0) with hneg0 | hpos0
  · refine Or.inl ((isFutureTimelikeCurve_iff τ γ).mpr
      ⟨hγ, fun t ↦ isFutureTimelikeVector_of_pairing_neg_of_finrank_one hdim ?_⟩)
    by_contra hge
    have hgt : 0 < φ t := lt_of_le_of_ne (not_lt.mp hge) (hφ_ne t).symm
    have hmem : (0 : ℝ) ∈ φ '' univ :=
      isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ t)
        hφ_cont.continuousOn ⟨hneg0.le, hgt.le⟩
    rcases hmem with ⟨s, -, hs⟩
    exact hφ_ne s hs
  · refine Or.inr ((isFutureTimelikeCurve_iff τ _).mpr ⟨hγ.comp contDiff_neg.contMDiff, fun t ↦ ?_⟩)
    have hpos_all : φ (-t) > 0 := by
      by_contra hle
      have hlt : φ (-t) < 0 := lt_of_le_of_ne (not_lt.mp hle) (hφ_ne (-t))
      have hmem : (0 : ℝ) ∈ φ '' univ :=
        isPreconnected_univ.intermediate_value (mem_univ (-t)) (mem_univ 0)
          hφ_cont.continuousOn ⟨hlt.le, hpos0.le⟩
      rcases hmem with ⟨s, -, hs⟩
      exact hφ_ne s hs
    have hcomp := curveVelocity_comp (I := I) (γ := γ) (φ := fun s : ℝ ↦ -s) (c := (-1 : ℝ))
      (t := t) (hasDerivAt_neg t) (hγ.mdifferentiable (by simp) (-t))
    rw [neg_one_smul] at hcomp
    refine isFutureTimelikeVector_of_pairing_neg_of_finrank_one hdim ?_
    change g (γ (-t)) (τ (γ (-t))) (curveVelocity I (γ ∘ fun s : ℝ ↦ -s) t) < 0
    rw [hcomp, map_neg]
    exact neg_neg_of_pos hpos_all

/-- **No compact causal `(0 + 1)`-dimensional spacetime.** No connected compact Hausdorff
second-countable smooth `1`-manifold admits a smooth nondegenerate metric and time orientation
whose causal preorder is antisymmetric. -/
theorem not_compactSpace_of_isCausalSpacetime_zero
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y] [IsManifold (𝓡 1) ∞ Y]
    {g : ContMDiffNondegenerateMetric (I := 𝓡 1) (M := Y)} {τ : TimeOrientation g}
    (hcausal : IsCausalSpacetime τ) : ¬ CompactSpace Y := by
  intro hcomp
  obtain ⟨γ, hγ_loc, hγ_surj, -⟩ :=
    PaperLib.Topology.Manifold.exists_surjective_localDiffeomorph_periodic_of_connected_one
      (M := Y)
  have hnot_inj : ¬ Function.Injective γ := by
    intro hinj
    let Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓡 1⟯ Y := hγ_loc.diffeomorphOfBijective ⟨hinj, hγ_surj⟩
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ))
      Φ.symm.toHomeomorph.compactSpace
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨t₁, t₂, heq, hne⟩ := hnot_inj
  have hvel : ∀ t : ℝ, curveVelocity (𝓡 1) γ t ≠ 0 := by
    intro t h0
    rw [curveVelocity_apply] at h0
    have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) 1 =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 := by
      rw [map_zero]; exact h0
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (((hγ_loc t).isInvertible_mfderiv (by simp)).injective h1)
  have hno := (isCausalSpacetime_iff_no_closed_futureCausalCurve τ).mp hcausal
  rcases isFutureTimelikeCurve_or_comp_neg_of_finrank_one finrank_euclideanSpace_fin τ
      hγ_loc.contMDiff hvel with hpos | hneg
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno γ t₁ t₂ (hpos.isFutureCausalCurveOn hlt) heq
    · exact hno γ t₂ t₁ (hpos.isFutureCausalCurveOn hgt) heq.symm
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno (fun t : ℝ ↦ γ (-t)) (-t₂) (-t₁)
        (hneg.isFutureCausalCurveOn (neg_lt_neg hlt)) (by simpa using heq.symm)
    · exact hno (fun t : ℝ ↦ γ (-t)) (-t₁) (-t₂)
        (hneg.isFutureCausalCurveOn (neg_lt_neg hgt)) (by simpa using heq)

/-- Smooth reflection diffeomorphism `t ↦ -t` on `ℝ`. -/
private def negRealDiffeomorph : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toEquiv := Equiv.neg ℝ
  contMDiff_toFun := contDiff_neg.contMDiff
  contMDiff_invFun := contDiff_neg.contMDiff

/-- Smooth diffeomorphism `(M × ℝ) ≃ₘ^∞ ℝ` via `Prod.snd` for
`M = ULift.{u} (EuclideanSpace ℝ (Fin 0))`. -/
private def uliftZeroProdRealDiffeomorph :
    let e0 : ULift.{u} (EuclideanSpace ℝ (Fin 0)) ≃ₜ EuclideanSpace ℝ (Fin 0) := Homeomorph.ulift
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (ULift.{u} (EuclideanSpace ℝ (Fin 0))) :=
      e0.pullbackChartedSpace
    (ULift.{u} (EuclideanSpace ℝ (Fin 0)) × ℝ) ≃ₘ^∞⟮(𝓡 0).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ := by
  let e0 : ULift.{u} (EuclideanSpace ℝ (Fin 0)) ≃ₜ EuclideanSpace ℝ (Fin 0) := Homeomorph.ulift
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (ULift.{u} (EuclideanSpace ℝ (Fin 0))) :=
    e0.pullbackChartedSpace
  have hsub : Subsingleton (ULift.{u} (EuclideanSpace ℝ (Fin 0))) := e0.injective.subsingleton
  exact
    { toFun := fun p ↦ p.2
      invFun := fun t ↦ (⟨0⟩, t)
      left_inv := fun ⟨x, t⟩ ↦ Prod.ext (hsub.elim _ _) rfl
      right_inv := fun _ ↦ rfl
      contMDiff_toFun := contMDiff_snd
      contMDiff_invFun := contMDiff_const.prodMk contMDiff_id }

/-- **Unconditional standard Lean axioms `(0 + 1)`-dimensional spacetime splitting from causality.**
Every connected Hausdorff second-countable smooth `1`-manifold equipped with a causal Lorentzian
metric of signature `(0, 1)` and time orientation admits a smooth spacetime splitting. -/
theorem hasSmoothSpacetimeSplitting_zero_of_isCausalSpacetime
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y] [IsManifold (𝓡 1) ∞ Y]
    {g : ContMDiffNondegenerateMetric (I := 𝓡 1) (M := Y)} {τ : TimeOrientation g}
    (hcausal : IsCausalSpacetime τ) :
    HasSmoothSpacetimeSplitting 0 g τ := by
  have hnc : ¬ CompactSpace Y := not_compactSpace_of_isCausalSpacetime_zero hcausal
  obtain ⟨Φ₁⟩ :=
    PaperLib.Topology.Manifold.diffeomorph_real_of_connected_noncompact_one (M := Y) hnc
  have hvel_fwd : ∀ t : ℝ, curveVelocity (𝓡 1) Φ₁ t ≠ 0 := by
    intro t h0
    rw [curveVelocity_apply] at h0
    have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Φ₁ t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) 1 =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Φ₁ t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 := by
      rw [map_zero]; exact h0
    exact (one_ne_zero : (1 : ℝ) ≠ 0) ((Φ₁.isInvertible_mfderiv (x := t) (by simp)).injective h1)
  have hex_orient : ∃ Ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓡 1⟯ Y, IsFutureTimelikeCurve τ Ψ := by
    rcases isFutureTimelikeCurve_or_comp_neg_of_finrank_one finrank_euclideanSpace_fin τ
        Φ₁.contMDiff hvel_fwd with hpos | hneg
    · exact ⟨Φ₁, hpos⟩
    · exact ⟨negRealDiffeomorph.trans Φ₁, hneg⟩
  obtain ⟨Ψ, hΨ_tl⟩ := hex_orient
  have hΨ_vel_neg : ∀ t : ℝ, g (Ψ t) (τ (Ψ t)) (curveVelocity (𝓡 1) Ψ t) < 0 := fun t ↦
    (isFutureTimelikeVector_iff _ _ _).mp (((isFutureTimelikeCurve_iff τ Ψ).mp hΨ_tl).2 t) |>.2
  have hcauchy_pt : ∀ t₀ : ℝ, IsCauchySurface τ {Ψ t₀} := by
    intro t₀
    rw [isCauchySurface_iff]
    intro σ hσ
    rw [isInextendibleFutureCausalCurve_iff] at hσ
    obtain ⟨hσ_fc, hσ_top, hσ_bot⟩ := hσ
    let β : ℝ → ℝ := Ψ.symm ∘ σ
    have hσ_eq : σ = Ψ ∘ β := funext fun s ↦ (Ψ.apply_symm_apply (σ s)).symm
    have hβ_strict : StrictMono β := by
      intro a b hab
      have hpiece : IsFutureCausalCurveOn τ (Ψ ∘ β) a b := hσ_eq ▸ hσ_fc a b hab
      refine hpiece.induction_on (P := fun u v ↦ β u < β v)
        (fun u v huv hsm hvel ↦ ?_)
        (fun _ _ _ _ _ h1 h2 ↦ h1.trans h2)
      have hβ_sm : ContDiffOn ℝ ∞ β (Icc u v) :=
        contMDiffOn_iff_contDiffOn.mp
          ((Ψ.symm.contMDiff.comp_contMDiffOn hsm).congr fun s _ ↦
            (Ψ.symm_apply_apply (β s)).symm)
      have hmono := strictMonoOn_of_deriv_pos (convex_Icc u v) hβ_sm.continuousOn fun s hs ↦ by
        rw [interior_Icc] at hs
        have hmem : Icc u v ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
        have hfc : IsFutureCausalVector τ ((Ψ ∘ β) s)
            (curveVelocityWithin (𝓡 1) (Ψ ∘ β) (Icc u v) s) :=
          hvel s (Ioo_subset_Icc_self hs)
        have hda : HasDerivAt β (deriv β s) s :=
          ((hβ_sm.differentiableOn (by simp) s (Ioo_subset_Icc_self hs)).differentiableAt
            hmem).hasDerivAt
        have hcw : curveVelocityWithin (𝓡 1) (Ψ ∘ β) (Icc u v) s =
            (deriv β s) • curveVelocity (𝓡 1) Ψ (β s) := by
          rw [curveVelocityWithin_of_mem_nhds hmem]
          exact curveVelocity_comp hda (Ψ.contMDiff.mdifferentiable (by simp) (β s))
        have hv_neg : g (Ψ (β s)) (τ (Ψ (β s)))
            (curveVelocityWithin (𝓡 1) (Ψ ∘ β) (Icc u v) s) < 0 :=
          (isFutureCausalVector_iff _ _ _).mp hfc |>.2
        rw [hcw, map_smul, smul_eq_mul] at hv_neg
        exact pos_of_mul_neg_left hv_neg (hΨ_vel_neg (β s)).le
      exact hmono (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
    have hβ_cont : Continuous β := by
      rw [continuous_iff_continuousAt]
      intro s
      exact (Ψ.symm.continuous.comp_continuousOn
        (hσ_fc (s - 1) (s + 1) (by linarith)).continuousOn).continuousAt
        (Icc_mem_nhds (by linarith) (by linarith))
    have hnot_bddAbove : ¬ BddAbove (range β) := by
      intro hbdd
      have htend : Tendsto β atTop (𝓝 (sSup (range β))) :=
        tendsto_atTop_ciSup hβ_strict.monotone hbdd
      exact hσ_top ⟨Ψ (sSup (range β)), hσ_eq ▸ Ψ.continuous.continuousAt.tendsto.comp htend⟩
    have hnot_bddBelow : ¬ BddBelow (range β) := by
      intro hbdd
      have htend : Tendsto β atBot (𝓝 (sInf (range β))) :=
        tendsto_atBot_ciInf hβ_strict.monotone hbdd
      exact hσ_bot ⟨Ψ (sInf (range β)), hσ_eq ▸ Ψ.continuous.continuousAt.tendsto.comp htend⟩
    obtain ⟨_, ⟨b, rfl⟩, hs₂⟩ := not_bddAbove_iff.mp hnot_bddAbove t₀
    obtain ⟨_, ⟨a, rfl⟩, hs₁⟩ := not_bddBelow_iff.mp hnot_bddBelow t₀
    have hab : a < b := hβ_strict.lt_iff_lt.mp (hs₁.trans hs₂)
    have hmem : t₀ ∈ β '' Icc a b :=
      intermediate_value_Icc hab.le hβ_cont.continuousOn ⟨hs₁.le, hs₂.le⟩
    rcases hmem with ⟨s₀, -, hs₀⟩
    refine ⟨s₀, ?_, fun s hs ↦ ?_⟩
    · change σ s₀ = Ψ t₀
      rw [← hs₀]
      exact (Ψ.apply_symm_apply (σ s₀)).symm
    · apply hβ_strict.injective
      rw [hs₀]
      change Ψ.symm (σ s) = t₀
      have hs' : σ s = Ψ t₀ := hs
      rw [hs', Ψ.symm_apply_apply]
  let M : Type u := ULift.{u} (EuclideanSpace ℝ (Fin 0))
  let e0 : M ≃ₜ EuclideanSpace ℝ (Fin 0) := Homeomorph.ulift
  let cM : ChartedSpace (EuclideanSpace ℝ (Fin 0)) M := e0.pullbackChartedSpace
  have sM : IsManifold (𝓡 0) ∞ M := e0.pullback_isManifold (𝓡 0) ∞
  have t2M : T2Space M := e0.isEmbedding.t2Space
  have scM : SecondCountableTopology M := e0.isEmbedding.secondCountableTopology
  let Φprod : (M × ℝ) ≃ₘ^∞⟮(𝓡 0).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ := uliftZeroProdRealDiffeomorph.{u}
  let h : (M × ℝ) ≃ₘ^∞⟮(𝓡 0).prod 𝓘(ℝ, ℝ), 𝓡 1⟯ Y := Φprod.trans Ψ
  refine (hasSmoothSpacetimeSplitting_iff 0 g τ).mpr ⟨M, inferInstance, t2M, scM, cM, sM, h, ?_⟩
  rw [isSmoothSpacetimeSplitting_iff]
  have hsubM : Subsingleton M := e0.injective.subsingleton
  have hnonM : Nonempty M := ⟨e0.symm 0⟩
  have hΦprod_snd : ∀ (x : M) (t : ℝ), Φprod (x, t) = t := fun _ _ ↦ rfl
  refine ⟨fun t ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · rw [isSpacelikeEmbedding_iff]
    refine ⟨h.contMDiff.comp (contMDiff_id.prodMk contMDiff_const), ?_, fun x v hv ↦ ?_⟩
    · refine ⟨Topology.IsInducing.of_subsingleton _, fun x₁ x₂ _ ↦ hsubM.elim x₁ x₂⟩
    · have hsubT : Subsingleton (TangentSpace (𝓡 0) x) := by
        change Subsingleton (EuclideanSpace ℝ (Fin 0))
        infer_instance
      exact (hv (hsubT.elim v 0)).elim
  · obtain ⟨x₀⟩ := hnonM
    have hrange : range (fun x : M ↦ h (x, t)) = {Ψ t} := by
      ext y
      simp only [mem_range, mem_singleton_iff]
      refine ⟨?_, fun hy ↦ ⟨x₀, by change Ψ (Φprod (x₀, t)) = y; rw [hΦprod_snd, hy]⟩⟩
      rintro ⟨x, rfl⟩
      change Ψ (Φprod (x, t)) = Ψ t
      rw [hΦprod_snd]
    rw [hrange]
    exact hcauchy_pt t
  · have hcurve : (fun t : ℝ ↦ h (x, t)) = Ψ :=
      funext fun t ↦ congrArg Ψ (hΦprod_snd x t)
    rwa [hcurve]

/-- **Unconditional standard Lean axioms `(0 + 1)`-dimensional Bernal--Sánchez smooth splitting.**
Every connected Hausdorff second-countable smooth `1`-manifold equipped with a globally hyperbolic
Lorentzian metric of signature `(0, 1)` and time orientation admits a smooth spacetime
splitting. -/
theorem globallyHyperbolicSplitting_zero : GloballyHyperbolicSplitting.{u} 0 :=
  (globallyHyperbolicSplitting_iff 0).mpr fun _ _ _ _ _ _ _ g τ hgh ↦
    hasSmoothSpacetimeSplitting_zero_of_isCausalSpacetime
      ((isGloballyHyperbolic_iff 0 g τ).mp hgh).2.1

/-- **Active product-spacetime witness in every spatial dimension `n`. (under standard Lean
  axioms)**
For every `n : ℕ`, `(n + 1)`-dimensional Euclidean space `ℝⁿ⁺¹` carries a globally hyperbolic
Lorentzian metric `g` of signature `(n, 1)` and time orientation `τ` admitting a smooth spacetime
splitting. -/
theorem exists_globallyHyperbolic_hasSmoothSpacetimeSplitting (n : ℕ) :
    ∃ (g : ContMDiffNondegenerateMetric (I := 𝓡 (n + 1)) (M := EuclideanSpace ℝ (Fin (n + 1))))
      (τ : TimeOrientation g),
      Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) ∧
      IsGloballyHyperbolic n g τ ∧ HasSmoothSpacetimeSplitting n g τ := by
  let Φ := PaperLib.Topology.Manifold.euclideanProdRealDiffeomorph n
  obtain ⟨g, τ, hgh, hsplit⟩ := exists_isGloballyHyperbolic_isSmoothSpacetimeSplitting Φ
  rw [finrank_euclideanSpace_fin] at hgh
  exact ⟨g, τ, inferInstance, hgh,
    (hasSmoothSpacetimeSplitting_iff n g τ).mpr
      ⟨EuclideanSpace ℝ (Fin n), inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, Φ, hsplit⟩⟩

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) (dropping global
  hyperbolicity / causality).**
There exist a nontrivial connected compact Hausdorff second-countable smooth `1`-manifold `Y`
(namely `Circle`), a smooth Lorentzian metric `g` of signature `(0, 1)`, and a time orientation `τ`
such that `(Y, g, τ)` is neither causal nor globally hyperbolic and admits no smooth spacetime
splitting. -/
theorem exists_compact_lorentzian_not_hasSmoothSpacetimeSplitting :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : SecondCountableTopology Y)
      (_ : ConnectedSpace Y) (_ : CompactSpace Y)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (0 + 1))) Y) (_ : IsManifold (𝓡 (0 + 1)) ∞ Y)
      (g : ContMDiffNondegenerateMetric (I := 𝓡 (0 + 1)) (M := Y)) (τ : TimeOrientation g),
      Nontrivial Y ∧ IsLorentzianMetric 0 g ∧ ¬ IsCausalSpacetime τ ∧
      ¬ IsGloballyHyperbolic 0 g τ ∧ ¬ HasSmoothSpacetimeSplitting 0 g τ := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  let cS : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle :=
    instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle
  have sS : IsManifold (𝓡 1) ∞ Circle := inferInstance
  have hConnC : ConnectedSpace Circle :=
    Function.Surjective.connectedSpace Circle.exp_surjective Circle.exp.continuous
  obtain ⟨g, τ, hlor, hnot_c, hnot_gh⟩ := exists_lorentzian_not_causal_witness
  have hNontriv : Nontrivial Circle :=
    ⟨1, -1, fun h ↦ by
      have hval := congrArg (Subtype.val : Circle → ℂ) h
      norm_num at hval⟩
  refine ⟨Circle, inferInstance, inferInstance, inferInstance, hConnC, inferInstance,
    cS, sS, g, τ, hNontriv, hlor, hnot_c, hnot_gh, ?_⟩
  rw [hasSmoothSpacetimeSplitting_iff]
  rintro ⟨M, tM, _, _, _, _, h, -⟩
  have hsurj : Surjective (Prod.snd ∘ h.symm) := fun t ↦
    ⟨h ((h.symm 1).1, t), by simp⟩
  have hcompR : CompactSpace ℝ :=
    ⟨by rw [← range_eq_univ.mpr hsurj]
        exact isCompact_range (continuous_snd.comp h.symm.continuous)⟩
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) hcompR

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) (dropping connectedness).**
No connected topological space `M` has a product `M × ℝ` homeomorphic to the nontrivial
disconnected `1`-manifold `Bool × ℝ`. -/
theorem isEmpty_connected_prod_real_homeomorph_bool_prod_real
    {M : Type*} [TopologicalSpace M] [ConnectedSpace M] :
    Nontrivial (Bool × ℝ) ∧ IsEmpty ((M × ℝ) ≃ₜ (Bool × ℝ)) := by
  refine ⟨inferInstance, ⟨fun e ↦ ?_⟩⟩
  have hconn : ConnectedSpace (Bool × ℝ) := e.surjective.connectedSpace e.continuous
  have hconnB : ConnectedSpace Bool :=
    (Prod.fst_surjective (α := Bool) (β := ℝ)).connectedSpace continuous_fst
  have hpre : IsPreconnected (univ : Set Bool) := isPreconnected_univ
  rcases hpre {true} {false} (isOpen_discrete _) (isOpen_discrete _)
      (fun b _ ↦ by cases b <;> simp) ⟨true, mem_univ _, rfl⟩ ⟨false, mem_univ _, rfl⟩ with
    ⟨b, -, hb1, hb2⟩
  exact Bool.true_eq_false_eq_False (hb1.symm.trans hb2)

end StandardLeanAxiomsZeroDimAndSharpness

/-! ### 2. General Bernal--Sánchez Smooth Splitting Theorem & Consequences -/

section BernalSanchezSplitting

/-- **Bernal--Sánchez smooth splitting theorem.** Every connected Hausdorff second-countable smooth
`(n + 1)`-manifold equipped with a globally hyperbolic Lorentzian metric of signature `(n, 1)` and
a time orientation admits a smooth spacetime splitting `M × ℝ ≃ₘ^∞ Y` whose horizontal slices
`M × {t}` are smooth spacelike Cauchy surfaces and whose vertical curves `{x} × ℝ` are
future-pointing timelike curves. -/
theorem bernal_sanchez_splitting (n : ℕ) :
    GloballyHyperbolicSplitting.{u} n := by
  rw [globallyHyperbolicSplitting_iff]
  intro Y _ _ _ _ _ _ g τ hgh
  obtain ⟨T, hT⟩ := Lorentzian.exists_isSmoothCauchyTemporalFunction_of_isGloballyHyperbolic hgh
  exact Lorentzian.hasSmoothSpacetimeSplitting_of_isSmoothCauchyTemporalFunction
    ((isGloballyHyperbolic_iff n g τ).mp hgh).1 hT

/-- Direct smooth spacetime splitting of any globally hyperbolic connected Hausdorff
second-countable smooth `(n + 1)`-dimensional spacetime. -/
theorem hasSmoothSpacetimeSplitting_of_isGloballyHyperbolic
    {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y]
    [IsManifold (𝓡 (n + 1)) ∞ Y]
    {g : ContMDiffNondegenerateMetric (I := 𝓡 (n + 1)) (M := Y)} {τ : TimeOrientation g}
    (hgh : IsGloballyHyperbolic n g τ) :
    HasSmoothSpacetimeSplitting n g τ :=
  (bernal_sanchez_splitting.{u} n).hasSmoothSpacetimeSplitting hgh

/-- Every connected Hausdorff second-countable smooth `(n + 1)`-dimensional globally hyperbolic
spacetime `(Y, g, τ)` splits smoothly as `(M × ℝ) ≃ₘ^∞ Y` over a **connected** Hausdorff
second-countable smooth `n`-manifold `M`. -/
theorem exists_connected_isSmoothSpacetimeSplitting_of_isGloballyHyperbolic
    {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y]
    [IsManifold (𝓡 (n + 1)) ∞ Y]
    {g : ContMDiffNondegenerateMetric (I := 𝓡 (n + 1)) (M := Y)} {τ : TimeOrientation g}
    (hgh : IsGloballyHyperbolic n g τ) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (h : (M × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ Y),
      IsSmoothSpacetimeSplitting g τ h := by
  obtain ⟨M, tM, t2M, scM, cM, sM, h, hh⟩ :=
    (hasSmoothSpacetimeSplitting_iff n g τ).mp
      (hasSmoothSpacetimeSplitting_of_isGloballyHyperbolic hgh)
  have hconnM : ConnectedSpace M :=
    ((Prod.fst_surjective (α := M) (β := ℝ)).comp h.symm.surjective).connectedSpace
      (continuous_fst.comp h.symm.continuous)
  exact ⟨M, tM, t2M, scM, hconnM, cM, sM, h, hh⟩

/-- **Smooth uniqueness of spacelike Cauchy surfaces in globally hyperbolic spacetimes.**
Any two smooth `n`-dimensional spacelike Cauchy surfaces in a connected Hausdorff second-countable
globally hyperbolic `(n + 1)`-dimensional spacetime `(Y, g, τ)` are smoothly diffeomorphic to each
other. -/
theorem diffeomorph_of_isCauchySurface_of_isGloballyHyperbolic
    {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y]
    [IsManifold (𝓡 (n + 1)) ∞ Y]
    {g : ContMDiffNondegenerateMetric (I := 𝓡 (n + 1)) (M := Y)} {τ : TimeOrientation g}
    (hgh : IsGloballyHyperbolic n g τ)
    {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S₁]
    [IsManifold (𝓡 n) ∞ S₁]
    {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S₂]
    [IsManifold (𝓡 n) ∞ S₂]
    {ι₁ : S₁ → Y} (hι₁ : IsSpacelikeEmbedding g (J := 𝓡 n) ι₁)
    (hCauchy₁ : IsCauchySurface τ (range ι₁))
    {ι₂ : S₂ → Y} (hι₂ : IsSpacelikeEmbedding g (J := 𝓡 n) ι₂)
    (hCauchy₂ : IsCauchySurface τ (range ι₂)) :
    Nonempty (S₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S₂) := by
  obtain ⟨M, _, _, _, _, _, _, h, hh⟩ :=
    exists_connected_isSmoothSpacetimeSplitting_of_isGloballyHyperbolic hgh
  obtain ⟨e₁⟩ := diffeomorph_of_isCauchySurface_of_splitting hh rfl hι₁ hCauchy₁
  obtain ⟨e₂⟩ := diffeomorph_of_isCauchySurface_of_splitting hh rfl hι₂ hCauchy₂
  exact ⟨e₁.trans e₂.symm⟩

end BernalSanchezSplitting

end TauCeti.Manifold

end
