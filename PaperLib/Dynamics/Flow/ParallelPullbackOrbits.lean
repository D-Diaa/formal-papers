/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.PlanarPolynomial.GlobalEquivalence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Orbit, Completeness, and End-Extension Helpers for Planar Pullback Vector Fields

This module develops foundational analytical and topological lemmas for $C^1$ local
diffeomorphisms $F : \mathbb{R}^2 \to \mathbb{R}^2$ and the pullback vector field
$F^* X$ of a $C^1$ planar vector field $X$:

1. **Local diffeomorphism and pullback integral curves**: openness, local injectivity,
   continuity of `planarPullbackVF`, and pushforward / local pullback of integral curves.
2. **ODE uniqueness, maximal extension, and compact-orbit completeness**: uniqueness of
   integral curves on overlapping intervals, existence of maximal extensions, and global
   completeness ($I = \mathbb{R}$) for maximal pullback orbits with compact image.
3. **Canonical model orbits and singular-point restriction**: explicit maximal integral
   curves and orbits for `stripField`, `radialField`, and `annularField`, together with
   restriction of a global topological equivalence to the complement of an isolated
   singularity.
4. **Punctured-plane homeomorphism end-extension**: Euclidean norm utilities, inversion
   on $\mathbb{R}^2 \setminus \{0\}$, and extension of any homeomorphism
   $\mathbb{R}^2 \setminus \{p\} \simeq \mathbb{R}^2 \setminus \{0\}$ (possibly after
   inversion) to a homeomorphism of $\mathbb{R}^2$ sending $p$ to $0$.

## Main definitions

* `PaperLib.Dynamics.eucNorm`: Euclidean norm on $\mathbb{R}^2$.
* `PaperLib.Dynamics.planeInversion`: inversion homeomorphism on $\mathbb{R}^2 \setminus \{0\}$.

## Main results

* `PaperLib.Dynamics.isOpenMap_of_contDiff_isInvertible`,
  `PaperLib.Dynamics.locallyInjective_of_contDiff_isInvertible`: local diffeomorphism properties.
* `PaperLib.Dynamics.continuous_planarPullbackVF`, `PaperLib.Dynamics.pushforward_integralCurve`,
  `PaperLib.Dynamics.pullback_integralCurve_local`: continuity and integral-curve transport.
* `PaperLib.Dynamics.integralCurve_eq_of_eq_at`,
  `PaperLib.Dynamics.exists_maximalIntegralCurve_extension`,
  `PaperLib.Dynamics.domain_eq_univ_of_compact_maximal_pullback`: ODE uniqueness, maximal
  extension, and compact-orbit completeness.
* `PaperLib.Dynamics.maximalIntegralCurve_stripField_eq`,
  `PaperLib.Dynamics.maximalIntegralCurve_radialField_eq`,
  `PaperLib.Dynamics.orbit_annularField_eq_circle`: canonical model orbit classifications.
* `PaperLib.Dynamics.restrict_equiv_compl_singular`: restriction of topological equivalence to the
  complement of a singular point.
* `PaperLib.Dynamics.puncturedPlane_homeomorph_extend`: end-extension of punctured-plane
  homeomorphisms.

## References

* F. Braun and J. Llibre, *Parallel vector fields and global injectivity in two dimensions*,
  Pacific J. Math. **333** (2024), 1--15.
-/

public section

open Filter Set Topology
open scoped ContDiff Real

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### 1. Local diffeomorphism, open-map, and pullback integral-curve helpers -/

/-- A $C^1$ planar map whose Fréchet derivative is invertible at every point is an open map. -/
theorem isOpenMap_of_contDiff_isInvertible {F : ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ 1 F) (hinv : ∀ z, (fderiv ℝ F z).IsInvertible) : IsOpenMap F :=
  isOpenMap_of_hasStrictFDerivAt_equiv (f' := fun z ↦ (hinv z).choose) fun z ↦ by
    have hd : HasFDerivAt F (fderiv ℝ F z) z :=
      ((hF.contDiffAt (x := z)).differentiableAt one_ne_zero).hasFDerivAt
    rw [← (hinv z).choose_spec] at hd
    exact hF.contDiffAt.hasStrictFDerivAt hd one_ne_zero

/-- A $C^1$ planar map with everywhere invertible Fréchet derivative is locally injective around
every point. -/
theorem locallyInjective_of_contDiff_isInvertible {F : ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ 1 F) (hinv : ∀ z, (fderiv ℝ F z).IsInvertible) (z₀ : ℝ × ℝ) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ z₀ ∈ U ∧ Set.InjOn F U := by
  obtain ⟨Θ, hΘ_eq, hz₀, -, -, -⟩ :=
    exists_localConjugation_planarPullbackVF (X := fun _ ↦ 0)
      hF.contDiffOn isOpen_univ (Set.mem_univ z₀) (hinv z₀)
  exact ⟨Θ.source, Θ.open_source, hz₀, by simpa [hΘ_eq] using Θ.injOn⟩

/-- The pullback vector field $F^* X$ of a $C^1$ planar vector field $X$ by a $C^1$ local
diffeomorphism $F$ is continuous on $\mathbb{R}^2$. -/
theorem continuous_planarPullbackVF {F X : ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ 1 F) (hinv : ∀ z, (fderiv ℝ F z).IsInvertible) (hX : ContDiff ℝ 1 X) :
    Continuous (planarPullbackVF F X) := by
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  obtain ⟨Θ, hΘ_eq, hz₀, -, hsymm_c1, -⟩ :=
    exists_localConjugation_planarPullbackVF (X := X)
      hF.contDiffOn isOpen_univ (Set.mem_univ z₀) (hinv z₀)
  have hEq : planarPullbackVF F X =ᶠ[𝓝 z₀]
      fun z ↦ fderiv ℝ Θ.symm (F z) (X (F z)) := by
    refine Filter.eventually_of_mem (Θ.open_source.mem_nhds hz₀) fun z hz ↦ ?_
    obtain ⟨e, he⟩ := hinv z
    have hFz : F z ∈ Θ.target := hΘ_eq ▸ Θ.map_source hz
    have hF_d : HasFDerivAt F (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) z :=
      he ▸ ((hF.contDiffAt (x := z)).differentiableAt one_ne_zero).hasFDerivAt
    have hS_d : HasFDerivAt Θ.symm (fderiv ℝ Θ.symm (F z)) (F z) :=
      ((hsymm_c1.contDiffAt (Θ.open_target.mem_nhds hFz)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hid : Θ.symm ∘ F =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (Θ.open_source.mem_nhds hz) fun w hw ↦ by
        simpa [hΘ_eq] using Θ.left_inv hw
    have hcomp := ((hS_d.comp z hF_d).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id z)
    have hinv_eq : (fderiv ℝ F z).inverse = fderiv ℝ Θ.symm (F z) := by
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact ContinuousLinearMap.ext fun v ↦ by
        have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L (e.symm v)) hcomp
        simpa using this.symm
    rw [planarPullbackVF_apply, hinv_eq]
  refine ContinuousAt.congr ?_ hEq.symm
  have hS_cont : ContinuousAt (fderiv ℝ Θ.symm) (F z₀) :=
    (hsymm_c1.continuousOn_fderiv_of_isOpen Θ.open_target le_rfl).continuousAt
      (Θ.open_target.mem_nhds (hΘ_eq ▸ Θ.map_source hz₀))
  exact (hS_cont.comp hF.continuous.continuousAt).clm_apply
    (hX.continuous.continuousAt.comp hF.continuous.continuousAt)

/-- Composing an integral curve of $F^* X$ with $F$ yields an integral curve of $X$. -/
theorem pushforward_integralCurve {F X : ℝ × ℝ → ℝ × ℝ} {U V : Set (ℝ × ℝ)}
    (hF : ContDiff ℝ 1 F) (hinv : ∀ z, (fderiv ℝ F z).IsInvertible)
    {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hγ : IsPlanarIntegralCurveOn (planarPullbackVF F X) U γ I)
    (hmaps : ∀ t ∈ I, F (γ t) ∈ V) :
    IsPlanarIntegralCurveOn X V (F ∘ γ) I := by
  refine ⟨hγ.1, hγ.2.1, fun t ht ↦ ⟨hmaps t ht, ?_⟩⟩
  have hFd : HasFDerivAt F (fderiv ℝ F (γ t)) (γ t) :=
    ((hF.contDiffAt (x := γ t)).differentiableAt one_ne_zero).hasFDerivAt
  have hc := hFd.comp_hasDerivAt t (hγ.2.2 t ht).2
  rwa [fderiv_planarPullbackVF (hinv (γ t))] at hc

/-- Pulling back an integral curve of $X$ along a local $C^1$ inverse of $F$ yields an integral
curve of $F^* X$. -/
theorem pullback_integralCurve_local {F X : ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ 1 F) (hinv : ∀ z, (fderiv ℝ F z).IsInvertible)
    (Θ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hΘ_eq : (Θ : ℝ × ℝ → ℝ × ℝ) = F) (hsymm_c1 : ContDiffOn ℝ 1 Θ.symm Θ.target)
    {η : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hη : IsPlanarIntegralCurveOn X Θ.target η I) :
    IsPlanarIntegralCurveOn (planarPullbackVF F X) Θ.source (Θ.symm ∘ η) I := by
  refine ⟨hη.1, hη.2.1, fun t ht ↦ ?_⟩
  have hm : η t ∈ Θ.target := (hη.2.2 t ht).1
  have hz : Θ.symm (η t) ∈ Θ.source := Θ.map_target hm
  refine ⟨hz, ?_⟩
  obtain ⟨e, he⟩ := hinv (Θ.symm (η t))
  have hF_d : HasFDerivAt F (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (Θ.symm (η t)) :=
    he ▸ ((hF.contDiffAt (x := Θ.symm (η t))).differentiableAt one_ne_zero).hasFDerivAt
  have hS_d : HasFDerivAt Θ.symm (fderiv ℝ Θ.symm (η t)) (η t) :=
    ((hsymm_c1.contDiffAt (Θ.open_target.mem_nhds hm)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hright : F (Θ.symm (η t)) = η t := by rw [← hΘ_eq]; exact Θ.right_inv hm
  have hid : Θ.symm ∘ F =ᶠ[𝓝 (Θ.symm (η t))] id :=
    Filter.eventually_of_mem (Θ.open_source.mem_nhds hz) fun w hw ↦ by
      simpa [hΘ_eq] using Θ.left_inv hw
  have hcomp := (((hright ▸ hS_d).comp (Θ.symm (η t)) hF_d).congr_of_eventuallyEq
    hid.symm).unique (hasFDerivAt_id _)
  have hinv_eq : fderiv ℝ Θ.symm (η t) = (fderiv ℝ F (Θ.symm (η t))).inverse := by
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact ContinuousLinearMap.ext fun v ↦ by
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L (e.symm v)) hcomp
      simpa [hright] using this
  have hd := hS_d.comp_hasDerivAt t (hη.2.2 t ht).2
  simpa [planarPullbackVF_apply, hinv_eq, hright] using hd

/-! ### 2. ODE uniqueness, maximal extension, and compact-orbit completeness -/

private lemma hasDerivAt_comp_neg {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ v (-t)) : HasDerivAt (fun s ↦ γ (-s)) (-v) t := by
  have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (-t) h).comp t
    (hasDerivAt_neg t)
  have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (-t) h).comp t
    (hasDerivAt_neg t)
  have h1' : HasDerivAt (fun s ↦ (γ (-s)).1) (-v.1) t := by
    have heq : (fun s ↦ (γ (-s)).1) = (ContinuousLinearMap.fst ℝ ℝ ℝ ∘ γ) ∘ Neg.neg := rfl
    rw [heq]
    simpa using h1
  have h2' : HasDerivAt (fun s ↦ (γ (-s)).2) (-v.2) t := by
    have heq : (fun s ↦ (γ (-s)).2) = (ContinuousLinearMap.snd ℝ ℝ ℝ ∘ γ) ∘ Neg.neg := rfl
    rw [heq]
    simpa using h2
  exact h1'.prodMk h2'

/-- Two integral curves of a $C^1$ planar vector field that agree at a common time agree on
the entire intersection of their domains. -/
theorem integralCurve_eq_of_eq_at {X : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hX : ContDiff ℝ 1 X) {γ₁ γ₂ : ℝ → ℝ × ℝ} {I₁ I₂ : Set ℝ}
    (h₁ : IsPlanarIntegralCurveOn X U γ₁ I₁)
    (h₂ : IsPlanarIntegralCurveOn X U γ₂ I₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I₁ ∩ I₂) (heq₀ : γ₁ t₀ = γ₂ t₀) :
    ∀ t ∈ I₁ ∩ I₂, γ₁ t = γ₂ t := by
  let J := I₁ ∩ I₂
  have hJo : IsOpen J := h₁.1.inter h₂.1
  have hJc : Convex ℝ J := h₁.2.1.inter h₂.2.1
  have hJconn : IsPreconnected J := hJc.isPreconnected
  let S : Set ℝ := {t ∈ J | γ₁ t = γ₂ t}
  have hγ₁c : ContinuousOn γ₁ J := fun t ht ↦
    (h₁.2.2 t ht.1).2.continuousAt.continuousWithinAt
  have hγ₂c : ContinuousOn γ₂ J := fun t ht ↦
    (h₂.2.2 t ht.2).2.continuousAt.continuousWithinAt
  have hSclosed : IsClosed {t : J | γ₁ t = γ₂ t} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hγ₁c)
      (continuousOn_iff_continuous_domRestrict.mp hγ₂c)
  have hSopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro s ⟨hsJ, hseq⟩
    obtain ⟨K, N, hN, hLip⟩ := (hX.contDiffAt (x := γ₁ s)).exists_lipschitzOnWith
    have hγ₁s : ContinuousAt γ₁ s := (h₁.2.2 s hsJ.1).2.continuousAt
    have hγ₂s : ContinuousAt γ₂ s := (h₂.2.2 s hsJ.2).2.continuousAt
    have hnhd : J ∩ γ₁ ⁻¹' N ∩ γ₂ ⁻¹' N ∈ 𝓝 s :=
      Filter.inter_mem (Filter.inter_mem (hJo.mem_nhds hsJ) (hγ₁s.preimage_mem_nhds hN))
        (hγ₂s.preimage_mem_nhds (hseq ▸ hN))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhd
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have htJ : t ∈ J := (hball ht).1.1
    refine ⟨htJ, ?_⟩
    rcases le_total s t with hst | hts
    · have hsub : Icc s t ⊆ Metric.ball s δ := fun u ⟨hsu, hut⟩ ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
        have ht' : |t - s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        linarith [abs_of_nonneg (sub_nonneg.mpr hst)]
      have hdist := dist_le_of_trajectories_ODE_of_mem (a := s) (b := t) (K := K) (δ := 0)
        (v := fun _ ↦ X) (s := fun _ ↦ N)
        (fun _ _ ↦ hLip)
        (hγ₁c.mono fun u hu ↦ (hball (hsub hu)).1.1)
        (fun u hu ↦ (h₁.2.2 u (hball (hsub ⟨hu.1, hu.2.le⟩)).1.1.1).2.hasDerivWithinAt)
        (fun u hu ↦ (hball (hsub ⟨hu.1, hu.2.le⟩)).1.2)
        (hγ₂c.mono fun u hu ↦ (hball (hsub hu)).1.1)
        (fun u hu ↦ (h₂.2.2 u (hball (hsub ⟨hu.1, hu.2.le⟩)).1.1.2).2.hasDerivWithinAt)
        (fun u hu ↦ (hball (hsub ⟨hu.1, hu.2.le⟩)).2)
        (by rw [hseq, dist_self]) t ⟨hst, le_rfl⟩
      rw [zero_mul] at hdist
      exact dist_le_zero.mp hdist
    · have hsub : Icc (-s) (-t) ⊆ (fun u ↦ -u) ⁻¹' Metric.ball s δ := fun u ⟨hsu, hut⟩ ↦ by
        simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq]
        have ht' : |t - s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        rw [abs_of_nonpos (by linarith)] at ht' ⊢
        linarith
      have hLipNeg : LipschitzOnWith K (fun z ↦ -X z) N := fun x hx y hy ↦ by
        simpa [edist_neg_neg] using hLip hx hy
      have hrev₁ : ∀ u ∈ Ico (-s) (-t),
          HasDerivWithinAt (fun r ↦ γ₁ (-r)) (-X (γ₁ (-u))) (Ici u) u := fun u hu ↦
        (hasDerivAt_comp_neg (h₁.2.2 (-u) (hball (hsub ⟨hu.1, hu.2.le⟩)).1.1.1).2).hasDerivWithinAt
      have hrev₂ : ∀ u ∈ Ico (-s) (-t),
          HasDerivWithinAt (fun r ↦ γ₂ (-r)) (-X (γ₂ (-u))) (Ici u) u := fun u hu ↦
        (hasDerivAt_comp_neg (h₂.2.2 (-u) (hball (hsub ⟨hu.1, hu.2.le⟩)).1.1.2).2).hasDerivWithinAt
      have hdist := dist_le_of_trajectories_ODE_of_mem (a := -s) (b := -t) (K := K) (δ := 0)
        (v := fun _ z ↦ -X z) (s := fun _ ↦ N)
        (fun _ _ ↦ hLipNeg)
        (hγ₁c.comp continuousOn_neg fun u hu ↦ (hball (hsub hu)).1.1)
        hrev₁ (fun u hu ↦ (hball (hsub ⟨hu.1, hu.2.le⟩)).1.2)
        (hγ₂c.comp continuousOn_neg fun u hu ↦ (hball (hsub hu)).1.1)
        hrev₂ (fun u hu ↦ (hball (hsub ⟨hu.1, hu.2.le⟩)).2)
        (by simp [hseq]) (-t) ⟨neg_le_neg hts, le_rfl⟩
      simp only [Function.comp_apply, neg_neg, zero_mul] at hdist
      exact dist_le_zero.mp hdist
  have hSclopen : IsClopen {t : J | γ₁ t = γ₂ t} := by
    refine ⟨hSclosed, ?_⟩
    have : {t : J | γ₁ t = γ₂ t} = Subtype.val ⁻¹' S := by
      ext ⟨t, ht⟩; simp [S]
    rw [this]
    exact hSopen.preimage continuous_subtype_val
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJconn
  have hall := hSclopen.eq_univ ⟨⟨t₀, ht₀⟩, heq₀⟩
  intro t ht
  have : (⟨t, ht⟩ : J) ∈ ({x : J | γ₁ x = γ₂ x} : Set J) := hall ▸ Set.mem_univ _
  exact this

/-- Every integral curve of a $C^1$ planar vector field on a nonempty open interval extends to
a maximal integral curve. -/
theorem exists_maximalIntegralCurve_extension {X : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hX : ContDiff ℝ 1 X) {α : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hα : IsPlanarIntegralCurveOn X U α I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ∃ (δ : ℝ → ℝ × ℝ) (J : Set ℝ),
      IsPlanarMaximalIntegralCurve X U δ J ∧
      I ⊆ J ∧ ∀ t ∈ I, δ t = α t := by
  classical
  let P (γ : ℝ → ℝ × ℝ) (K : Set ℝ) : Prop :=
    IsPlanarIntegralCurveOn X U γ K ∧ t₀ ∈ K ∧ γ t₀ = α t₀
  let J : Set ℝ := {t : ℝ | ∃ γ K, P γ K ∧ t ∈ K}
  have hIsub : I ⊆ J := fun t ht ↦ ⟨α, I, ⟨hα, ht₀, rfl⟩, ht⟩
  have hJo : IsOpen J := by
    rw [isOpen_iff_forall_mem_open]
    rintro t ⟨γ, K, hP, htK⟩
    exact ⟨K, fun s hs ↦ ⟨γ, K, hP, hs⟩, hP.1.1, htK⟩
  have hJc : Convex ℝ J := by
    rw [convex_iff_ordConnected]
    refine ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ ?_⟩
    rcases ht₁ with ⟨γ₁, K₁, hP₁, ht₁K⟩
    rcases ht₂ with ⟨γ₂, K₂, hP₂, ht₂K⟩
    rcases le_total t t₀ with htt₀ | ht₀t
    · exact ⟨γ₁, K₁, hP₁, hP₁.1.2.1.ordConnected.out ht₁K hP₁.2.1 ⟨ht.1, htt₀⟩⟩
    · exact ⟨γ₂, K₂, hP₂, hP₂.1.2.1.ordConnected.out hP₂.2.1 ht₂K ⟨ht₀t, ht.2⟩⟩
  let δ : ℝ → ℝ × ℝ := fun t ↦ if ht : t ∈ J then ht.choose t else 0
  have hδ_eq : ∀ {γ K}, P γ K → ∀ t ∈ K, δ t = γ t := fun {γ K} hP t htK ↦ by
    have htJ : t ∈ J := ⟨γ, K, hP, htK⟩
    simp only [δ, htJ, ↓reduceDIte]
    obtain ⟨K', hP', htK'⟩ := htJ.choose_spec
    exact integralCurve_eq_of_eq_at hX hP'.1 hP.1 ⟨hP'.2.1, hP.2.1⟩
      (hP'.2.2.trans hP.2.2.symm) t ⟨htK', htK⟩
  have hδ_curve : IsPlanarIntegralCurveOn X U δ J := by
    refine ⟨hJo, hJc, fun t htJ ↦ ?_⟩
    rcases htJ with ⟨γ, K, hP, htK⟩
    have hEq : δ =ᶠ[𝓝 t] γ := Filter.eventually_of_mem (hP.1.1.mem_nhds htK) (hδ_eq hP)
    rw [hδ_eq hP t htK]
    exact ⟨(hP.1.2.2 t htK).1, (hP.1.2.2 t htK).2.congr_of_eventuallyEq hEq⟩
  refine ⟨δ, J, ⟨hδ_curve, ⟨t₀, hIsub ht₀⟩, fun γ' J' hγ' hJsub heq ↦ ?_⟩,
    hIsub, hδ_eq ⟨hα, ht₀, rfl⟩⟩
  refine Set.Subset.antisymm (fun t ht ↦ ?_) hJsub
  have ht₀J : t₀ ∈ J := hIsub ht₀
  exact ⟨γ', J', ⟨hγ', hJsub ht₀J, (heq t₀ ht₀J).trans (hδ_eq ⟨hα, ht₀, rfl⟩ t₀ ht₀)⟩, ht⟩

private lemma not_bddAbove_of_compact_maximal_pullback {F X : ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ 1 F) (hinv : ∀ z, (fderiv ℝ F z).IsInvertible)
    (hX : ContDiff ℝ 1 X) {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hmax : IsPlanarMaximalIntegralCurve (planarPullbackVF F X) Set.univ γ I)
    (hcomp : IsCompact (γ '' I)) : ¬ BddAbove I := by
  classical
  intro hbdd
  set Y := planarPullbackVF F X
  obtain ⟨t₀, ht₀⟩ := hmax.2.1
  set b := sSup I
  have hIo : IsOpen I := hmax.1.1
  have hIc : Convex ℝ I := hmax.1.2.1
  have hb_not : b ∉ I := by
    intro hbI
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hIo b hbI
    have hmem : b + ε / 2 ∈ I := hball (by
      simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      rw [abs_of_pos (half_pos hε)]; linarith)
    linarith [le_csSup hbdd hmem]
  have ht₀_lt : t₀ < b := lt_of_le_of_ne (le_csSup hbdd ht₀) (fun h ↦ hb_not (h ▸ ht₀))
  have hIco_sub : Ico t₀ b ⊆ I := by
    intro t ⟨ht₁, ht₂⟩
    obtain ⟨s, hsI, hts⟩ := exists_lt_of_lt_csSup hmax.2.1 ht₂
    exact hIc.ordConnected.out ht₀ hsI ⟨ht₁, hts.le⟩
  have hYcont : Continuous Y := continuous_planarPullbackVF hF hinv hX
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ γ '' I, ‖Y z‖ ≤ M := by
    obtain ⟨C, hC⟩ := (hcomp.image hYcont.norm).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max C 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have h1 := hC ⟨z, hz, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_norm] at h1
    exact h1.trans (le_max_left _ _)
  have hLip : ∀ u ∈ Ico t₀ b, ∀ v ∈ Ico t₀ b, dist (γ u) (γ v) ≤ M * |u - v| := by
    intro u hu v hv
    wlog huv : u ≤ v generalizing u v
    · rw [dist_comm, abs_sub_comm]; exact this v hv u hu (le_of_not_ge huv)
    have hsub : Icc u v ⊆ I := fun s hs ↦
      hIco_sub ⟨hu.1.trans hs.1, lt_of_le_of_lt hs.2 hv.2⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ)
      (f' := fun s ↦ Y (γ s)) (C := M) (s := Icc u v)
      (fun s hs ↦ (hmax.1.2.2 s (hsub hs)).2.hasDerivWithinAt)
      (fun s hs ↦ hM.2 (γ s) ⟨s, hsub hs, rfl⟩)
      (convex_Icc u v) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
    rw [dist_comm]
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hmv
  let seq : ℕ → ℝ := fun n ↦ b - (b - t₀) / ((n : ℝ) + 2)
  have hseq_mem : ∀ n, seq n ∈ Ico t₀ b := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv : (b - t₀) / ((n : ℝ) + 2) ≤ b - t₀ :=
      div_le_self (sub_nonneg.mpr ht₀_lt.le) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith [div_pos (sub_pos.mpr ht₀_lt) hpos]⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝 b) := by
    have h0 : Tendsto (fun n : ℕ ↦ (b - t₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.sub h0
  have hcauchy : CauchySeq (γ ∘ seq) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpos : 0 < M + 1 := by linarith [hM.1]
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hseq_tendsto.cauchySeq) (ε / (M + 1))
      (div_pos hε hpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc dist (γ (seq m)) (γ (seq n)) ≤ M * |seq m - seq n| :=
          hLip _ (hseq_mem m) _ (hseq_mem n)
      _ ≤ (M + 1) * |seq m - seq n| := by gcongr; linarith
      _ < (M + 1) * (ε / (M + 1)) := by
          gcongr; simpa [Real.dist_eq] using hN m hm n hn
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  obtain ⟨z_b, hz_b⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdist_lim : ∀ t ∈ Ico t₀ b, dist (γ t) z_b ≤ M * (b - t) := fun t ht ↦ by
    have h1 : Tendsto (fun n ↦ dist (γ t) (γ (seq n))) atTop (𝓝 (dist (γ t) z_b)) :=
      tendsto_const_nhds.dist hz_b
    have h2 : Tendsto (fun n ↦ M * |t - seq n|) atTop (𝓝 (M * |t - b|)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub hseq_tendsto).abs)
    have hle := le_of_tendsto_of_tendsto h1 h2
      (Filter.Eventually.of_forall fun n ↦ hLip t ht (seq n) (hseq_mem n))
    rwa [abs_of_nonpos (sub_nonpos.mpr ht.2.le), neg_sub] at hle
  have hγ_tendsto : Tendsto γ (𝓝[<] b) (𝓝 z_b) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpos : 0 < M + 1 := by linarith [hM.1]
    have hδ : 0 < min (b - t₀) (ε / (M + 1)) := lt_min (sub_pos.mpr ht₀_lt) (div_pos hε hpos)
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self b hδ)] with t ⟨ht1, ht2⟩
    have htI : t ∈ Ico t₀ b := ⟨by linarith [min_le_left (b - t₀) (ε / (M + 1))], ht2⟩
    calc dist (γ t) z_b ≤ M * (b - t) := hdist_lim t htI
      _ ≤ (M + 1) * (b - t) := by gcongr; linarith
      _ < (M + 1) * (ε / (M + 1)) := by
          gcongr; linarith [min_le_right (b - t₀) (ε / (M + 1))]
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  obtain ⟨Θ, hΘ_eq, hz_b_src, -, hsymm_c1, -⟩ :=
    exists_localConjugation_planarPullbackVF (X := X)
      hF.contDiffOn isOpen_univ (Set.mem_univ z_b) (hinv z_b)
  obtain ⟨ε, hε, a, r, L, Kpl, hr, hPL⟩ :=
    IsPicardLindelof.of_contDiffAt_one (hX.contDiffAt (x := F z_b))
  obtain ⟨η, hηb, hηd⟩ := (hPL b).exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self hr.le)
  have hη_cont : ContinuousOn η (Icc (b - ε) (b + ε)) :=
    fun t ht ↦ (hηd t ht).continuousWithinAt
  have hη_at : ContinuousAt η b :=
    hη_cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨Kx, N, hN, hLipX⟩ := (hX.contDiffAt (x := F z_b)).exists_lipschitzOnWith
  have htarget_mem : Θ.target ∈ 𝓝 (F z_b) :=
    Θ.open_target.mem_nhds (hΘ_eq ▸ Θ.map_source hz_b_src)
  have hη_ev : ∀ᶠ t in 𝓝 b, η t ∈ Θ.target ∩ N :=
    hη_at.preimage_mem_nhds (hηb ▸ Filter.inter_mem htarget_mem hN)
  have hγ_ev : ∀ᶠ t in 𝓝[<] b, γ t ∈ Θ.source ∧ F (γ t) ∈ N :=
    (hγ_tendsto.eventually (Θ.open_source.mem_nhds hz_b_src)).and
      ((hF.continuous.continuousAt.tendsto.comp hγ_tendsto).eventually hN)
  obtain ⟨δ₁, hδ₁, hδ₁_η⟩ := Metric.eventually_nhds_iff.mp hη_ev
  obtain ⟨δ₂, hδ₂, hδ₂_γ⟩ := Metric.mem_nhdsWithin_iff.mp hγ_ev
  set δ := min (min ε (b - t₀)) (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min (lt_min hε (sub_pos.mpr ht₀_lt)) (lt_min hδ₁ hδ₂)
  have hγ_on_Ioo : ∀ r ∈ Ioo (b - δ) b, γ r ∈ Θ.source ∧ F (γ r) ∈ N := fun r ⟨hr1, hr2⟩ ↦
    hδ₂_γ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩, hr2⟩
  have hη_curve : IsPlanarIntegralCurveOn X Θ.target η (Ioo (b - δ) (b + δ)) := by
    refine ⟨isOpen_Ioo, convex_Ioo _ _, fun t ⟨ht1, ht2⟩ ↦ ?_⟩
    have ht_dist : dist t b < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith, by linarith⟩
    have ht_Icc : t ∈ Icc (b - ε) (b + ε) := by
      have h1 : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
      exact ⟨by linarith, by linarith⟩
    have ht_nhd : Icc (b - ε) (b + ε) ∈ 𝓝 t := by
      have h1 : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
      exact Icc_mem_nhds (by linarith) (by linarith)
    exact ⟨(hδ₁_η ht_dist).1, (hηd t ht_Icc).hasDerivAt ht_nhd⟩
  have hFγ_eq : ∀ t ∈ Ioo (b - δ) b, F (γ t) = η t := fun t ⟨ht1, ht2⟩ ↦ by
    have hFγ_tendsto : Tendsto (fun s ↦ F (γ s)) (𝓝[<] b) (𝓝 (F z_b)) :=
      hF.continuous.continuousAt.tendsto.comp hγ_tendsto
    have hη_tendsto : Tendsto η (𝓝[<] b) (𝓝 (F z_b)) :=
      hηb ▸ hη_at.tendsto.mono_left nhdsWithin_le_nhds
    have hrhs : Tendsto (fun s ↦ dist (F (γ s)) (η s) * Real.exp (Kx * (s - t)))
        (𝓝[<] b) (𝓝 0) := by
      have h := (hFγ_tendsto.dist hη_tendsto).mul
        (Real.continuous_exp.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := (Kx : ℝ))).mul
            ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub (tendsto_const_nhds (x := t)))))
      simpa [dist_self] using h
    have hle_ev : ∀ᶠ s in 𝓝[<] b,
        dist (F (γ t)) (η t) ≤ dist (F (γ s)) (η s) * Real.exp (Kx * (s - t)) := by
      filter_upwards [Ioo_mem_nhdsLT ht2] with s ⟨hts, hsb⟩
      have hLipNeg : LipschitzOnWith Kx (fun z ↦ -X z) N := fun x hx y hy ↦ by
        simpa [edist_neg_neg] using hLipX hx hy
      have hsub_I : ∀ u ∈ Icc (-s) (-t), -u ∈ Ioo (b - δ) b := fun u ⟨hu1, hu2⟩ ↦
        ⟨by linarith, by linarith⟩
      have hmem_I : ∀ r ∈ Ioo (b - δ) b, r ∈ I := fun r ⟨hr1, hr2⟩ ↦
        hIco_sub ⟨by linarith [((min_le_left _ _).trans (min_le_right _ _) : δ ≤ b - t₀)], hr2⟩
      have hmem_N_γ : ∀ r ∈ Ioo (b - δ) b, F (γ r) ∈ N := fun r hr ↦ (hγ_on_Ioo r hr).2
      have hmem_N_η : ∀ r ∈ Ioo (b - δ) b, η r ∈ N := fun r ⟨hr1, hr2⟩ ↦
        (hδ₁_η (by
          rw [Real.dist_eq, abs_lt]
          have h1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
          exact ⟨by linarith, by linarith⟩)).2
      have hFγ_c := pushforward_integralCurve hF hinv hmax.1 (V := Set.univ) (fun _ _ ↦ trivial)
      have hdist := dist_le_of_trajectories_ODE_of_mem (a := -s) (b := -t) (K := Kx)
        (δ := dist (F (γ s)) (η s)) (v := fun _ z ↦ -X z) (s := fun _ ↦ N)
        (fun _ _ ↦ hLipNeg)
        (fun u hu ↦ (hasDerivAt_comp_neg
          (hFγ_c.2.2 (-u) (hmem_I (-u) (hsub_I u hu))).2).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hasDerivAt_comp_neg
          (hFγ_c.2.2 (-u) (hmem_I (-u) (hsub_I u ⟨hu.1, hu.2.le⟩))).2).hasDerivWithinAt)
        (fun u hu ↦ hmem_N_γ (-u) (hsub_I u ⟨hu.1, hu.2.le⟩))
        (fun u hu ↦ (hasDerivAt_comp_neg (hη_curve.2.2 (-u) ⟨(hsub_I u hu).1,
          (hsub_I u hu).2.trans (by linarith)⟩).2).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hasDerivAt_comp_neg (hη_curve.2.2 (-u) ⟨(hsub_I u ⟨hu.1, hu.2.le⟩).1,
          (hsub_I u ⟨hu.1, hu.2.le⟩).2.trans (by linarith)⟩).2).hasDerivWithinAt)
        (fun u hu ↦ hmem_N_η (-u) (hsub_I u ⟨hu.1, hu.2.le⟩))
        (by simp) (-t) ⟨neg_le_neg hts.le, le_rfl⟩
      simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hdist
    exact dist_le_zero.mp (ge_of_tendsto hrhs hle_ev)
  have hγ_eq_pb : ∀ t ∈ Ioo (b - δ) b, γ t = Θ.symm (η t) := fun t ht ↦ by
    have hsrc : γ t ∈ Θ.source := (hγ_on_Ioo t ht).1
    rw [← hFγ_eq t ht, ← hΘ_eq, Θ.left_inv hsrc]
  have hpb_curve := pullback_integralCurve_local hF hinv Θ hΘ_eq hsymm_c1 hη_curve
  let I' : Set ℝ := I ∪ Ioo (b - δ) (b + δ)
  let γ' : ℝ → ℝ × ℝ := fun t ↦ if t ∈ I then γ t else Θ.symm (η t)
  have hγ'_on_Ioo : ∀ t ∈ Ioo (b - δ) (b + δ), γ' t = Θ.symm (η t) := fun t ht ↦ by
    dsimp [γ']
    split_ifs with htI
    · exact hγ_eq_pb t ⟨ht.1, lt_of_le_of_ne (le_csSup hbdd htI) (fun h ↦ hb_not (h ▸ htI))⟩
    · rfl
  have hI'_conv : Convex ℝ I' := by
    rw [convex_iff_ordConnected]
    refine ⟨fun x hx y hy z hz ↦ ?_⟩
    have hmid : b - δ / 2 ∈ I := hIco_sub
      ⟨by linarith [((min_le_left _ _).trans (min_le_right _ _) : δ ≤ b - t₀)], by linarith⟩
    rcases hx with hxI | hxO <;> rcases hy with hyI | hyO
    · exact Or.inl (hIc.ordConnected.out hxI hyI hz)
    · rcases le_total z (b - δ / 2) with hzm | hmz
      · exact Or.inl (hIc.ordConnected.out hxI hmid ⟨hz.1, hzm⟩)
      · exact Or.inr ⟨by linarith, hz.2.trans_lt hyO.2⟩
    · have hy_lt : y < b := lt_of_le_of_ne (le_csSup hbdd hyI) (fun h ↦ hb_not (h ▸ hyI))
      exact Or.inr ⟨hxO.1.trans_le hz.1, hz.2.trans_lt (hy_lt.trans (by linarith))⟩
    · exact Or.inr ⟨hxO.1.trans_le hz.1, hz.2.trans_lt hyO.2⟩
  have hγ'_curve : IsPlanarIntegralCurveOn Y Set.univ γ' I' := by
    refine ⟨hIo.union isOpen_Ioo, hI'_conv, fun t ht ↦ ⟨trivial, ?_⟩⟩
    rcases ht with htI | htO
    · have hEq : γ' =ᶠ[𝓝 t] γ := Filter.eventually_of_mem (hIo.mem_nhds htI) fun s hs ↦ by
        simp [γ', hs]
      rw [show γ' t = γ t by simp [γ', htI]]
      exact (hmax.1.2.2 t htI).2.congr_of_eventuallyEq hEq
    · have hEq : γ' =ᶠ[𝓝 t] (Θ.symm ∘ η) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htO) fun s hs ↦ hγ'_on_Ioo s hs
      have hd := (hpb_curve.2.2 t htO).2.congr_of_eventuallyEq hEq
      dsimp only [Function.comp_apply] at hd
      rwa [← hγ'_on_Ioo t htO] at hd
  have hEqI : I' = I :=
    hmax.2.2 γ' I' hγ'_curve Set.subset_union_left (fun t ht ↦ by simp [γ', ht])
  exact hb_not (hEqI ▸ Or.inr ⟨by linarith, by linarith⟩)

/-- A maximal integral curve of the pullback vector field $F^* X$ whose orbit image is compact
is defined on all of $\mathbb{R}$. -/
theorem domain_eq_univ_of_compact_maximal_pullback {F X : ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ 1 F) (hinv : ∀ z, (fderiv ℝ F z).IsInvertible)
    (hX : ContDiff ℝ 1 X) {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hmax : IsPlanarMaximalIntegralCurve (planarPullbackVF F X) Set.univ γ I)
    (hcomp : IsCompact (γ '' I)) : I = Set.univ := by
  have hnbAbove : ¬ BddAbove I :=
    not_bddAbove_of_compact_maximal_pullback hF hinv hX hmax hcomp
  have hnbBelow : ¬ BddBelow I := by
    intro hbdd
    have hYneg : planarPullbackVF F (fun z ↦ -X z) =
        fun z ↦ -planarPullbackVF F X z := by
      ext z <;> simp [planarPullbackVF_apply]
    let γr : ℝ → ℝ × ℝ := fun t ↦ γ (-t)
    let Ir : Set ℝ := (fun t ↦ -t) ⁻¹' I
    have hIr_curve : IsPlanarIntegralCurveOn
        (planarPullbackVF F (fun z ↦ -X z)) Set.univ γr Ir := by
      rw [hYneg]
      refine ⟨hmax.1.1.preimage continuous_neg, hmax.1.2.1.neg, fun t ht ↦ ⟨trivial, ?_⟩⟩
      exact hasDerivAt_comp_neg (hmax.1.2.2 (-t) ht).2
    have hIr_max : IsPlanarMaximalIntegralCurve
        (planarPullbackVF F (fun z ↦ -X z)) Set.univ γr Ir := by
      refine ⟨hIr_curve, let ⟨t₀, ht₀⟩ := hmax.2.1; ⟨-t₀, by simpa [Ir] using ht₀⟩,
        fun γ' I' hγ' hsub heq ↦ ?_⟩
      have hrev : IsPlanarIntegralCurveOn
          (planarPullbackVF F X) Set.univ (fun t ↦ γ' (-t))
          ((fun t ↦ -t) ⁻¹' I') := by
        refine ⟨hγ'.1.preimage continuous_neg, hγ'.2.1.neg, fun t ht ↦ ⟨trivial, ?_⟩⟩
        have hd := (hγ'.2.2 (-t) ht).2
        rw [hYneg] at hd
        simpa using hasDerivAt_comp_neg hd
      have hsub' : I ⊆ (fun t ↦ -t) ⁻¹' I' := fun t ht ↦ hsub (by simpa [Ir] using ht)
      have heq' : ∀ t ∈ I, γ' (-t) = γ t := fun t ht ↦ by
        simpa [γr] using heq (-t) (by simpa [Ir] using ht)
      have hI'eq := hmax.2.2 _ _ hrev hsub' heq'
      ext t
      have := Set.ext_iff.mp hI'eq (-t)
      simpa [Ir] using this
    have himg : γr '' Ir = γ '' I := by
      ext z; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨-t, ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨-t, by simpa [Ir] using ht, by simp [γr]⟩
    have hbddr : BddAbove Ir := by
      obtain ⟨c, hc⟩ := hbdd
      exact ⟨-c, fun t ht ↦ le_neg.mp (hc ht)⟩
    exact not_bddAbove_of_compact_maximal_pullback hF hinv hX.neg hIr_max (himg ▸ hcomp) hbddr
  ext t
  simp only [Set.mem_univ, iff_true]
  obtain ⟨u, huI, hut⟩ : ∃ u ∈ I, t < u := by
    by_contra h; push Not at h; exact hnbAbove ⟨t, h⟩
  obtain ⟨l, hlI, hlt⟩ : ∃ l ∈ I, l < t := by
    by_contra h; push Not at h; exact hnbBelow ⟨t, h⟩
  exact hmax.1.2.1.ordConnected.out hlI huI ⟨hlt.le, hut.le⟩

/-! ### 3. Canonical model orbits and restriction of topological equivalences -/

/-- The Euclidean norm $\sqrt{x^2 + y^2}$ on $\mathbb{R}^2$. -/
@[expose]
noncomputable def eucNorm (w : ℝ × ℝ) : ℝ := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)

/-- Defining formula for `eucNorm`. -/
theorem eucNorm_eq_sqrt (w : ℝ × ℝ) : eucNorm w = Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := rfl

/-- The Euclidean norm is nonnegative. -/
theorem eucNorm_nonneg (w : ℝ × ℝ) : 0 ≤ eucNorm w := Real.sqrt_nonneg _

/-- The square of the Euclidean norm is the sum of squared coordinates. -/
theorem eucNorm_sq (w : ℝ × ℝ) : eucNorm w ^ 2 = w.1 ^ 2 + w.2 ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The Euclidean norm vanishes if and only if the point is the origin. -/
@[simp]
theorem eucNorm_eq_zero_iff {w : ℝ × ℝ} : eucNorm w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have hsq : w.1 ^ 2 + w.2 ^ 2 = 0 := by rw [← eucNorm_sq, h, sq, mul_zero]
    have h1 : w.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])
    have h2 : w.2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])
    exact Prod.ext h1 h2
  · rintro rfl; simp [eucNorm]

/-- The Euclidean norm is strictly positive if and only if the point is nonzero. -/
theorem eucNorm_pos_iff {w : ℝ × ℝ} : 0 < eucNorm w ↔ w ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, eucNorm_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨eucNorm_nonneg w, h⟩⟩

/-- The Euclidean norm is continuous on $\mathbb{R}^2$. -/
theorem continuous_eucNorm : Continuous eucNorm := by
  unfold eucNorm; fun_prop

/-- The product supremum norm is bounded above by the Euclidean norm. -/
theorem norm_le_eucNorm (w : ℝ × ℝ) : ‖w‖ ≤ eucNorm w := by
  rw [Prod.norm_def, max_le_iff]
  constructor <;>
  · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])

/-- Positive homogeneity of the Euclidean norm. -/
theorem eucNorm_smul {r : ℝ} (hr : 0 ≤ r) (w : ℝ × ℝ) :
    eucNorm (r • w) = r * eucNorm w := by
  unfold eucNorm
  have : (r * w.1) ^ 2 + (r * w.2) ^ 2 = r ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by ring
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, this, Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq hr]

/-- The Euclidean norm is bounded above by $\sqrt{2}$ times the product supremum norm. -/
theorem eucNorm_le_sqrt_two_mul_norm (w : ℝ × ℝ) : eucNorm w ≤ Real.sqrt 2 * ‖w‖ := by
  have h1 : w.1 ^ 2 ≤ ‖w‖ ^ 2 := by
    have : |w.1| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_fst_le w
    nlinarith [sq_abs w.1, abs_nonneg w.1]
  have h2 : w.2 ^ 2 ≤ ‖w‖ ^ 2 := by
    have : |w.2| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_snd_le w
    nlinarith [sq_abs w.2, abs_nonneg w.2]
  calc eucNorm w = Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := rfl
    _ ≤ Real.sqrt (2 * ‖w‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * ‖w‖ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg w)]

/-- Every vertical line $t \mapsto (a, t)$ is a maximal integral curve of `stripField`. -/
theorem isMaximal_stripField_line (a : ℝ) :
    IsPlanarMaximalIntegralCurve stripField Set.univ (fun t ↦ (a, t)) Set.univ :=
  isPlanarMaximalIntegralCurve_univ fun t ↦
    ⟨trivial, (hasDerivAt_const t a).prodMk (hasDerivAt_id t)⟩

/-- Every maximal integral curve of `stripField` is defined on all of $\mathbb{R}$ and is a
vertical line $t \mapsto (a, t + c)$. -/
theorem maximalIntegralCurve_stripField_eq {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hmax : IsPlanarMaximalIntegralCurve stripField Set.univ γ I) :
    I = Set.univ ∧ ∃ a c : ℝ, ∀ t : ℝ, γ t = (a, t + c) := by
  obtain ⟨t₀, ht₀⟩ := hmax.2.1
  let a := (γ t₀).1
  let c := (γ t₀).2 - t₀
  let γ' : ℝ → ℝ × ℝ := fun t ↦ (a, t + c)
  have hEq : ∀ t ∈ I, γ t = γ' t := fun t ht ↦ by
    have h1 : (γ t).1 = a :=
      hmax.1.1.is_const_of_deriv_eq_zero hmax.1.2.1.isPreconnected
        (fun s hs ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hmax.1.2.2 s hs).2).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hmax.1.2.2 s hs).2).deriv) ht ht₀
    have h2 : (γ t).2 - t = (γ t₀).2 - t₀ :=
      hmax.1.1.is_const_of_deriv_eq_zero hmax.1.2.1.isPreconnected
        (fun s hs ↦ (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hmax.1.2.2 s hs).2).sub (hasDerivAt_id s)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
            (hmax.1.2.2 s hs).2).sub (hasDerivAt_id s)
          simpa using hd.deriv) ht ht₀
    exact Prod.ext h1 (by dsimp [γ', c]; linarith)
  have hγ'_curve : IsPlanarIntegralCurveOn stripField Set.univ γ' Set.univ :=
    ⟨isOpen_univ, convex_univ, fun t _ ↦
      ⟨trivial, (hasDerivAt_const t a).prodMk ((hasDerivAt_id t).add_const c)⟩⟩
  have hI : Set.univ = I := hmax.2.2 γ' Set.univ hγ'_curve (Set.subset_univ I)
    fun t ht ↦ (hEq t ht).symm
  exact ⟨hI.symm, a, c, fun t ↦ hEq t (hI ▸ Set.mem_univ t)⟩

/-- Every open ray $t \mapsto e^t u$ ($u \ne 0$) is a maximal integral curve of `radialField`
on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem isMaximal_radialField_ray {u : ℝ × ℝ} (hu : u ≠ 0) :
    IsPlanarMaximalIntegralCurve radialField {(0, 0)}ᶜ (fun t ↦ Real.exp t • u) Set.univ :=
  isPlanarMaximalIntegralCurve_univ fun t ↦
    ⟨fun h0 ↦ by
      have h0' : Real.exp t • u = 0 := Set.mem_singleton_iff.mp h0
      exact hu ((smul_eq_zero.mp h0').resolve_left (Real.exp_pos t).ne'),
      ((Real.hasDerivAt_exp t).mul_const u.1).prodMk ((Real.hasDerivAt_exp t).mul_const u.2)⟩

/-- Every maximal integral curve of `radialField` on $\mathbb{R}^2 \setminus \{0\}$ is defined
on all of $\mathbb{R}$ and has the form $t \mapsto e^t u$ for some $u \ne 0$. -/
theorem maximalIntegralCurve_radialField_eq {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hmax : IsPlanarMaximalIntegralCurve radialField {(0, 0)}ᶜ γ I) :
    I = Set.univ ∧ ∃ u : ℝ × ℝ, u ≠ 0 ∧ ∀ t : ℝ, γ t = Real.exp t • u := by
  obtain ⟨t₀, ht₀⟩ := hmax.2.1
  let w : ℝ → ℝ × ℝ := fun t ↦ Real.exp (-t) • γ t
  have hw_deriv : ∀ s ∈ I, HasDerivAt w 0 s := fun s hs ↦ by
    have hd := (hmax.1.2.2 s hs).2
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
    have he := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    have h1' : HasDerivAt (fun t ↦ Real.exp (-t) * (γ t).1) 0 s := by
      have hf : (fun t ↦ Real.exp (-t) * (γ t).1) =
          (Real.exp ∘ Neg.neg) * (ContinuousLinearMap.fst ℝ ℝ ℝ ∘ γ) := rfl
      have hval : Real.exp (-s) * -1 * (γ s).1 + Real.exp (-s) * (γ s).1 = 0 := by ring
      rw [hf, ← hval]
      exact he.mul h1
    have h2' : HasDerivAt (fun t ↦ Real.exp (-t) * (γ t).2) 0 s := by
      have hf : (fun t ↦ Real.exp (-t) * (γ t).2) =
          (Real.exp ∘ Neg.neg) * (ContinuousLinearMap.snd ℝ ℝ ℝ ∘ γ) := rfl
      have hval : Real.exp (-s) * -1 * (γ s).2 + Real.exp (-s) * (γ s).2 = 0 := by ring
      rw [hf, ← hval]
      exact he.mul h2
    exact h1'.prodMk h2'
  have hw_const : ∀ t ∈ I, w t = w t₀ := fun t ht ↦
    hmax.1.1.is_const_of_deriv_eq_zero hmax.1.2.1.isPreconnected
      (fun s hs ↦ (hw_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hw_deriv s hs).deriv) ht ht₀
  let u := w t₀
  have hu : u ≠ 0 := fun h0 ↦ (hmax.1.2.2 t₀ ht₀).1 (by
    have hγ0 : γ t₀ = 0 := (smul_eq_zero.mp h0).resolve_left (Real.exp_pos (-t₀)).ne'
    exact Set.mem_singleton_iff.mpr hγ0)
  have hEq : ∀ t ∈ I, γ t = Real.exp t • u := fun t ht ↦ by
    have hwt := hw_const t ht
    calc γ t = Real.exp t • (Real.exp (-t) • γ t) := by
          rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
      _ = Real.exp t • u := congrArg (Real.exp t • ·) hwt
  have hI : Set.univ = I :=
    hmax.2.2 _ Set.univ (isMaximal_radialField_ray hu).1 (Set.subset_univ I)
      fun t ht ↦ (hEq t ht).symm
  exact ⟨hI.symm, u, hu, fun t ↦ hEq t (hI ▸ Set.mem_univ t)⟩

/-- For every $r > 0$, the circle parametrization $t \mapsto (r \cos t, r \sin t)$ is a maximal
integral curve of `annularField` on $\mathbb{R}^2 \setminus \{0\}$. -/
theorem isMaximal_annularField_circle {r : ℝ} (hr : 0 < r) :
    IsPlanarMaximalIntegralCurve annularField {(0, 0)}ᶜ
      (fun t ↦ (r * Real.cos t, r * Real.sin t)) Set.univ :=
  isPlanarMaximalIntegralCurve_univ fun t ↦
    ⟨fun h0 ↦ by
      have h0' : (r * Real.cos t, r * Real.sin t) = (0, 0) := Set.mem_singleton_iff.mp h0
      have h1 : Real.cos t = 0 := (mul_eq_zero.mp (congrArg Prod.fst h0')).resolve_left hr.ne'
      have h2 : Real.sin t = 0 := (mul_eq_zero.mp (congrArg Prod.snd h0')).resolve_left hr.ne'
      nlinarith [Real.cos_sq_add_sin_sq t],
     by
      have hd1 : HasDerivAt (fun s ↦ r * Real.cos s) (-(r * Real.sin t)) t := by
        simpa [mul_neg] using (Real.hasDerivAt_cos t).const_mul r
      have hd2 : HasDerivAt (fun s ↦ r * Real.sin s) (r * Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_mul r
      exact hd1.prodMk hd2⟩

/-- The image of $t \mapsto (r \cos t, r \sin t)$ is the Euclidean circle of radius $r > 0$. -/
theorem image_annularField_circle {r : ℝ} (hr : 0 < r) :
    (fun t ↦ (r * Real.cos t, r * Real.sin t)) '' Set.univ =
      {w : ℝ × ℝ | eucNorm w = r} := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, h⟩
    have hx : r * Real.cos t = x := congrArg Prod.fst h
    have hy : r * Real.sin t = y := congrArg Prod.snd h
    rw [eucNorm_eq_sqrt, ← hx, ← hy]
    have : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq t]
    rw [this, Real.sqrt_sq hr.le]
  · intro h
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hz_norm : ‖z‖ = r := by
      rw [← h, eucNorm_eq_sqrt, Complex.norm_eq_sqrt_sq_add_sq]
      simp [z]
    refine ⟨Complex.arg z, ?_⟩
    have hc := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz_norm; linarith)
    have hs := Complex.sin_arg z
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hc hs
    rw [hz_norm] at hc hs
    exact Prod.ext (by rw [hc, mul_div_cancel₀ _ hr.ne']) (by rw [hs, mul_div_cancel₀ _ hr.ne'])

/-- Every orbit of `annularField` on $\mathbb{R}^2 \setminus \{0\}$ is a Euclidean circle of
some positive radius $r > 0$. -/
theorem orbit_annularField_eq_circle {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPlanarOrbit annularField {(0, 0)}ᶜ Γ) :
    ∃ r > 0, Γ = {w : ℝ × ℝ | eucNorm w = r} := by
  rcases hΓ with ⟨γ, I, ⟨⟨hIo, hIc, hI⟩, ⟨t₀, ht₀⟩, hmax⟩, rfl⟩
  let r := eucNorm (γ t₀)
  have hr : 0 < r := eucNorm_pos_iff.mpr (hI t₀ ht₀).1
  obtain ⟨α, hα⟩ : ∃ α : ℝ, (r * Real.cos α, r * Real.sin α) = γ t₀ := by
    have hmem : γ t₀ ∈ {w : ℝ × ℝ | eucNorm w = r} := rfl
    rw [← image_annularField_circle hr] at hmem
    obtain ⟨α, -, hα⟩ := hmem
    exact ⟨α, hα⟩
  let γ' : ℝ → ℝ × ℝ := fun t ↦ (r * Real.cos (t - t₀ + α), r * Real.sin (t - t₀ + α))
  have hγ'_curve : IsPlanarIntegralCurveOn annularField {(0, 0)}ᶜ γ' Set.univ := by
    refine ⟨isOpen_univ, convex_univ, fun t _ ↦ ⟨fun h0 ↦ ?_, ?_⟩⟩
    · have h0' : (r * Real.cos (t - t₀ + α), r * Real.sin (t - t₀ + α)) = (0, 0) :=
        Set.mem_singleton_iff.mp h0
      have h1 : Real.cos (t - t₀ + α) = 0 :=
        (mul_eq_zero.mp (congrArg Prod.fst h0')).resolve_left hr.ne'
      have h2 : Real.sin (t - t₀ + α) = 0 :=
        (mul_eq_zero.mp (congrArg Prod.snd h0')).resolve_left hr.ne'
      nlinarith [Real.cos_sq_add_sin_sq (t - t₀ + α)]
    · have ht1 : HasDerivAt (fun s ↦ s - t₀ + α) 1 t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).add_const α
      have hd1 : HasDerivAt (fun s ↦ r * Real.cos (s - t₀ + α))
          (-(r * Real.sin (t - t₀ + α))) t := by
        simpa [mul_neg] using ((Real.hasDerivAt_cos (t - t₀ + α)).comp t ht1).const_mul r
      have hd2 : HasDerivAt (fun s ↦ r * Real.sin (s - t₀ + α))
          (r * Real.cos (t - t₀ + α)) t := by
        simpa using ((Real.hasDerivAt_sin (t - t₀ + α)).comp t ht1).const_mul r
      exact hd1.prodMk hd2
  have hX_c1 : ContDiff ℝ 1 (annularField (R := ℝ)) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (-p.2, p.1))
    fun_prop
  have hEq : ∀ t ∈ I, γ' t = γ t := fun t ht ↦
    integralCurve_eq_of_eq_at hX_c1 hγ'_curve ⟨hIo, hIc, hI⟩ ⟨Set.mem_univ t₀, ht₀⟩
      (by simp [γ', hα]) t ⟨Set.mem_univ t, ht⟩
  have hIuniv : Set.univ = I := hmax γ' Set.univ hγ'_curve (Set.subset_univ I) hEq
  refine ⟨r, hr, ?_⟩
  rw [← hIuniv, show γ = γ' from funext fun t ↦ (hEq t (hIuniv ▸ Set.mem_univ t)).symm]
  rw [← image_annularField_circle hr]
  ext w; simp only [Set.mem_image, Set.mem_univ, true_and, γ']
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t - t₀ + α, ht⟩,
    fun ⟨s, hs⟩ ↦ ⟨s + t₀ - α, by rw [show s + t₀ - α - t₀ + α = s by ring]; exact hs⟩⟩

/-- A maximal integral curve of $F^* X$ in $\mathbb{R}^2 \setminus \{q_0\}$, where $q_0$ is a
singular point of $F^* X$, remains maximal in all of $\mathbb{R}^2$. -/
theorem maximal_on_compl_to_univ_pullback {F X : ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ 1 F) (hinv : ∀ z, (fderiv ℝ F z).IsInvertible)
    (hX : ContDiff ℝ 1 X) {q₀ : ℝ × ℝ}
    (hq₀ : planarPullbackVF F X q₀ = 0)
    {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hmax : IsPlanarMaximalIntegralCurve (planarPullbackVF F X) (Set.univ \ {q₀}) γ I) :
    IsPlanarMaximalIntegralCurve (planarPullbackVF F X) Set.univ γ I := by
  refine ⟨⟨hmax.1.1, hmax.1.2.1, fun t ht ↦ ⟨trivial, (hmax.1.2.2 t ht).2⟩⟩, hmax.2.1,
    fun γ' I' hγ' hsub heq ↦ ?_⟩
  have hne : ∀ t ∈ I', γ' t ≠ q₀ := by
    intro t₁ ht₁ hhit
    have hXFq : X (F q₀) = 0 :=
      (planarPullbackVF_eq_zero_iff (hinv q₀)).mp hq₀
    have hFγ' := pushforward_integralCurve hF hinv hγ' (V := Set.univ) (fun _ _ ↦ trivial)
    have hconst : IsPlanarIntegralCurveOn X Set.univ (fun _ ↦ F q₀) Set.univ :=
      ⟨isOpen_univ, convex_univ, fun t _ ↦
        ⟨trivial, by simpa [hXFq] using hasDerivAt_const t (F q₀)⟩⟩
    have hFeq : ∀ t ∈ I', F (γ' t) = F q₀ := fun t ht ↦
      integralCurve_eq_of_eq_at hX hFγ' hconst ⟨ht₁, trivial⟩ (by simp [hhit]) t ⟨ht, trivial⟩
    have hγ'c : ContinuousOn γ' I' := fun t ht ↦ (hγ'.2.2 t ht).2.continuousAt.continuousWithinAt
    let S : Set I' := {t : I' | γ' t = q₀}
    have hSclosed : IsClosed S :=
      isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hγ'c) continuous_const
    have hSopen : IsOpen S := by
      rw [isOpen_iff_forall_mem_open]
      intro t ht
      obtain ⟨U, hUo, hqU, hUinj⟩ := locallyInjective_of_contDiff_isInvertible hF hinv q₀
      have hopen_pre : IsOpen ((Subtype.val : I' → ℝ) ⁻¹' (I' ∩ γ' ⁻¹' U)) := by
        have h1 : IsOpen (I' ∩ γ' ⁻¹' U) := hγ'c.isOpen_inter_preimage hγ'.1 hUo
        exact h1.preimage continuous_subtype_val
      refine ⟨(Subtype.val : I' → ℝ) ⁻¹' (I' ∩ γ' ⁻¹' U), ?_, hopen_pre,
        ⟨t.2, by simpa [show γ' t.1 = q₀ from ht] using hqU⟩⟩
      intro s hs
      exact hUinj hs.2 hqU (hFeq s.1 s.2)
    have : PreconnectedSpace I' := isPreconnected_iff_preconnectedSpace.mp hγ'.2.1.isPreconnected
    have hall := IsClopen.eq_univ ⟨hSclosed, hSopen⟩ ⟨⟨t₁, ht₁⟩, hhit⟩
    obtain ⟨t₀, ht₀⟩ := hmax.2.1
    have ht₀' : γ' t₀ = q₀ := by
      have : (⟨t₀, hsub ht₀⟩ : I') ∈ S := hall ▸ Set.mem_univ _
      exact this
    exact (hmax.1.2.2 t₀ ht₀).1.2 (heq t₀ ht₀ ▸ ht₀')
  exact hmax.2.2 γ' I'
    ⟨hγ'.1, hγ'.2.1, fun t ht ↦ ⟨⟨trivial, hne t ht⟩, (hγ'.2.2 t ht).2⟩⟩ hsub heq

/-- A maximal integral curve of a $C^1$ planar vector field $X$ in $\mathbb{R}^2 \setminus \{p\}$,
where $p$ is a singular point of $X$, remains maximal in all of $\mathbb{R}^2$. -/
theorem maximal_on_compl_to_univ {X : ℝ × ℝ → ℝ × ℝ}
    (hX : ContDiff ℝ 1 X) {p : ℝ × ℝ} (hp : X p = 0) {γ : ℝ → ℝ × ℝ} {I : Set ℝ}
    (hmax : IsPlanarMaximalIntegralCurve X (Set.univ \ {p}) γ I) :
    IsPlanarMaximalIntegralCurve X Set.univ γ I := by
  have hYid : planarPullbackVF id X = X := by
    ext z <;> simp [planarPullbackVF_apply]
  have hinv_id : ∀ z : ℝ × ℝ, (fderiv ℝ (id : ℝ × ℝ → ℝ × ℝ) z).IsInvertible := fun z ↦
    ⟨ContinuousLinearEquiv.refl ℝ (ℝ × ℝ), by simp⟩
  rw [← hYid] at hmax ⊢
  exact maximal_on_compl_to_univ_pullback contDiff_id hinv_id hX (by rwa [hYid]) hmax

/-- A global topological equivalence between $F^* X$ and $X$ restricts to a topological
equivalence between $\mathbb{R}^2 \setminus \{q_0\}$ and $\mathbb{R}^2 \setminus \{p\}$ for a
singular point $q_0$ of $F^* X$ corresponding to any given singular point $p$ of $X$. -/
theorem restrict_equiv_compl_singular {F X : ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ 1 F) (hinv : ∀ z, (fderiv ℝ F z).IsInvertible)
    (hX : ContDiff ℝ 1 X) {p : ℝ × ℝ} (hXp : X p = 0)
    (heq : IsPlanarTopologicallyEquivalent (planarPullbackVF F X) Set.univ X Set.univ) :
    ∃ q₀ : ℝ × ℝ, planarPullbackVF F X q₀ = 0 ∧
      IsPlanarTopologicallyEquivalent
        (planarPullbackVF F X) (Set.univ \ {q₀}) X (Set.univ \ {p}) := by
  set Y := planarPullbackVF F X
  rcases heq with ⟨e, hfwd, hbwd⟩
  let q₀ : ℝ × ℝ := (e.symm ⟨p, trivial⟩).1
  have hq₀_eq : e ⟨q₀, trivial⟩ = ⟨p, trivial⟩ := by
    have : (⟨q₀, trivial⟩ : (Set.univ : Set (ℝ × ℝ))) = e.symm ⟨p, trivial⟩ := rfl
    rw [this, e.apply_symm_apply]
  have hYq₀ : Y q₀ = 0 := by
    have hconst := isPlanarMaximalIntegralCurve_univ (X := X) (U := Set.univ)
      (γ := fun _ ↦ p) fun t ↦ ⟨trivial, by simpa [hXp] using hasDerivAt_const t p⟩
    obtain ⟨γ, I, σ, hγ, -, hbij, hconj⟩ := hbwd _ Set.univ hconst
    have hI : γ '' I = {q₀} := by
      ext z; constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨t, -, rfl⟩ := hbij.surjOn hs
        exact (hconj t trivial).symm
      · rintro rfl
        exact ⟨σ 0, hbij.mapsTo trivial, (hconj 0 trivial).symm⟩
    exact (isPlanarOrbit_singleton_iff.mp ⟨γ, I, hγ, hI.symm⟩).2
  have hmem_fwd : ∀ x : (Set.univ \ {q₀} : Set (ℝ × ℝ)),
      (e ⟨x.1, trivial⟩).1 ∈ (Set.univ \ {p} : Set (ℝ × ℝ)) := fun ⟨x, _, hxq⟩ ↦
    ⟨trivial, fun hxp ↦ hxq (Set.mem_singleton_iff.mpr (congrArg Subtype.val
      (e.injective (Subtype.ext (Set.mem_singleton_iff.mp hxp) |>.trans hq₀_eq.symm))))⟩
  have hmem_bwd : ∀ y : (Set.univ \ {p} : Set (ℝ × ℝ)),
      (e.symm ⟨y.1, trivial⟩).1 ∈ (Set.univ \ {q₀} : Set (ℝ × ℝ)) := fun ⟨y, _, hyp⟩ ↦
    ⟨trivial, fun hyq ↦ hyp (Set.mem_singleton_iff.mpr (congrArg Subtype.val
      (e.symm.injective (Subtype.ext (Set.mem_singleton_iff.mp hyq)))))⟩
  let e' : (Set.univ \ {q₀} : Set (ℝ × ℝ)) ≃ₜ (Set.univ \ {p} : Set (ℝ × ℝ)) :=
    { toFun := fun x ↦ ⟨(e ⟨x.1, trivial⟩).1, hmem_fwd x⟩
      invFun := fun y ↦ ⟨(e.symm ⟨y.1, trivial⟩).1, hmem_bwd y⟩
      left_inv := fun ⟨x, _⟩ ↦
        Subtype.ext (by change (e.symm (e ⟨x, trivial⟩)).1 = x; rw [e.symm_apply_apply])
      right_inv := fun ⟨y, _⟩ ↦
        Subtype.ext (by change (e (e.symm ⟨y, trivial⟩)).1 = y; rw [e.apply_symm_apply])
      continuous_toFun :=
        (continuous_subtype_val.comp (e.continuous.comp
          (continuous_subtype_val.subtype_mk fun _ ↦ trivial))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (e.symm.continuous.comp
          (continuous_subtype_val.subtype_mk fun _ ↦ trivial))).subtype_mk _ }
  refine ⟨q₀, hYq₀, e', fun γ I hγ ↦ ?_, fun δ J hδ ↦ ?_⟩
  · have hγ_univ := maximal_on_compl_to_univ_pullback hF hinv hX hYq₀ hγ
    obtain ⟨δ, J, τ, hδ, hmono, hbij, hconj⟩ := hfwd γ I hγ_univ
    have hδ_ne : ∀ s ∈ J, δ s ≠ p := fun s hs ↦ by
      obtain ⟨t, ht, rfl⟩ := hbij.surjOn hs
      rw [← hconj t ht]
      exact (hmem_fwd ⟨γ t, (hγ.1.2.2 t ht).1⟩).2
    have hδ_compl : IsPlanarMaximalIntegralCurve X (Set.univ \ {p}) δ J :=
      ⟨⟨hδ.1.1, hδ.1.2.1, fun s hs ↦ ⟨⟨trivial, hδ_ne s hs⟩, (hδ.1.2.2 s hs).2⟩⟩, hδ.2.1,
        fun δ' J' hδ' hsub heq ↦ hδ.2.2 δ' J'
          ⟨hδ'.1, hδ'.2.1, fun s hs ↦ ⟨trivial, (hδ'.2.2 s hs).2⟩⟩ hsub heq⟩
    exact ⟨δ, J, τ, hδ_compl, hmono, hbij, fun t ht ↦ hconj t ht⟩
  · have hδ_univ := maximal_on_compl_to_univ hX hXp hδ
    obtain ⟨γ, I, σ, hγ, hmono, hbij, hconj⟩ := hbwd δ J hδ_univ
    have hγ_ne : ∀ t ∈ I, γ t ≠ q₀ := fun t ht ↦ by
      obtain ⟨s, hs, rfl⟩ := hbij.surjOn ht
      rw [← hconj s hs]
      exact (hmem_bwd ⟨δ s, (hδ.1.2.2 s hs).1⟩).2
    have hγ_compl : IsPlanarMaximalIntegralCurve Y (Set.univ \ {q₀}) γ I :=
      ⟨⟨hγ.1.1, hγ.1.2.1, fun t ht ↦ ⟨⟨trivial, hγ_ne t ht⟩, (hγ.1.2.2 t ht).2⟩⟩, hγ.2.1,
        fun γ' I' hγ' hsub heq ↦ hγ.2.2 γ' I'
          ⟨hγ'.1, hγ'.2.1, fun t ht ↦ ⟨trivial, (hγ'.2.2 t ht).2⟩⟩ hsub heq⟩
    exact ⟨γ, I, σ, hγ_compl, hmono, hbij, fun s hs ↦ hconj s hs⟩

/-! ### 4. Punctured-plane homeomorphism end-extension lemma -/

private lemma isConnected_ball_sdiff_singleton (p : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsConnected (Metric.ball p δ \ {p}) := by
  let S₁ : Set (ℝ × ℝ) := {w ∈ Metric.ball p δ | p.1 < w.1}
  let S₂ : Set (ℝ × ℝ) := {w ∈ Metric.ball p δ | w.1 < p.1}
  let S₃ : Set (ℝ × ℝ) := {w ∈ Metric.ball p δ | p.2 < w.2}
  let S₄ : Set (ℝ × ℝ) := {w ∈ Metric.ball p δ | w.2 < p.2}
  have hball_conv : Convex ℝ (Metric.ball p δ) := convex_ball p δ
  have hfst : IsLinearMap ℝ (fun w : ℝ × ℝ ↦ w.1) := (LinearMap.fst ℝ ℝ ℝ).isLinear
  have hsnd : IsLinearMap ℝ (fun w : ℝ × ℝ ↦ w.2) := (LinearMap.snd ℝ ℝ ℝ).isLinear
  have hS₁ : IsConnected S₁ := ⟨⟨(p.1 + δ / 2, p.2), by
    simp [S₁, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos (half_pos hδ), hδ]⟩,
    (hball_conv.inter (convex_halfSpace_gt hfst p.1)).isPreconnected⟩
  have hS₂ : IsConnected S₂ := ⟨⟨(p.1 - δ / 2, p.2), by
    simp [S₂, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos (half_pos hδ), hδ]⟩,
    (hball_conv.inter (convex_halfSpace_lt hfst p.1)).isPreconnected⟩
  have hS₃ : IsConnected S₃ := ⟨⟨(p.1, p.2 + δ / 2), by
    simp [S₃, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos (half_pos hδ), hδ]⟩,
    (hball_conv.inter (convex_halfSpace_gt hsnd p.2)).isPreconnected⟩
  have hS₄ : IsConnected S₄ := ⟨⟨(p.1, p.2 - δ / 2), by
    simp [S₄, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos (half_pos hδ), hδ]⟩,
    (hball_conv.inter (convex_halfSpace_lt hsnd p.2)).isPreconnected⟩
  have h13 : (S₁ ∩ S₃).Nonempty := ⟨(p.1 + δ / 2, p.2 + δ / 2), by
    simp [S₁, S₃, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos (half_pos hδ), hδ]⟩
  have h132 : ((S₁ ∪ S₃) ∩ S₂).Nonempty := ⟨(p.1 - δ / 2, p.2 + δ / 2),
    Or.inr (by simp [S₃, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos (half_pos hδ),
      hδ]),
    by simp [S₂, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos (half_pos hδ), hδ]⟩
  have h1324 : (((S₁ ∪ S₃) ∪ S₂) ∩ S₄).Nonempty := ⟨(p.1 - δ / 2, p.2 - δ / 2),
    Or.inr (by simp [S₂, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos (half_pos hδ),
      hδ]),
    by simp [S₄, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos (half_pos hδ), hδ]⟩
  have hunion : Metric.ball p δ \ {p} = ((S₁ ∪ S₃) ∪ S₂) ∪ S₄ := by
    ext ⟨x, y⟩
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union, S₁, S₂, S₃, S₄,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hb, hne⟩
      by_cases h1 : x = p.1
      · rcases lt_or_gt_of_ne (fun hy ↦ hne (Prod.ext h1 hy)) with hlt | hgt
        · exact Or.inr ⟨hb, hlt⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hb, hgt⟩))
      · rcases lt_or_gt_of_ne h1 with hlt | hgt
        · exact Or.inl (Or.inr ⟨hb, hlt⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨hb, hgt⟩))
    · rintro (((⟨hb, h⟩ | ⟨hb, h⟩) | ⟨hb, h⟩) | ⟨hb, h⟩)
      · exact ⟨hb, fun h0 ↦ h.ne (congrArg Prod.fst h0).symm⟩
      · exact ⟨hb, fun h0 ↦ h.ne (congrArg Prod.snd h0).symm⟩
      · exact ⟨hb, fun h0 ↦ h.ne (congrArg Prod.fst h0)⟩
      · exact ⟨hb, fun h0 ↦ h.ne (congrArg Prod.snd h0)⟩
  rw [hunion]
  exact ((hS₁.union h13 hS₃).union h132 hS₂).union h1324 hS₄

/-- Planar inversion $w \mapsto \|w\|_2^{-2} w$ as a self-homeomorphism of
$\mathbb{R}^2 \setminus \{0\}$. -/
@[expose]
noncomputable def planeInversion :
    ({(0, 0)}ᶜ : Set (ℝ × ℝ)) ≃ₜ ({(0, 0)}ᶜ : Set (ℝ × ℝ)) := by
  let f : ({(0, 0)}ᶜ : Set (ℝ × ℝ)) → ({(0, 0)}ᶜ : Set (ℝ × ℝ)) := fun w ↦
    ⟨(w.1.1 ^ 2 + w.1.2 ^ 2)⁻¹ • w.1, by
      have hpos : 0 < w.1.1 ^ 2 + w.1.2 ^ 2 := by
        rw [← eucNorm_sq]; exact sq_pos_of_pos (eucNorm_pos_iff.mpr w.2)
      exact smul_ne_zero (inv_ne_zero hpos.ne') w.2⟩
  have hinv : ∀ w, f (f w) = w := fun w ↦ by
    apply Subtype.ext
    have hpos : 0 < w.1.1 ^ 2 + w.1.2 ^ 2 := by
      rw [← eucNorm_sq]; exact sq_pos_of_pos (eucNorm_pos_iff.mpr w.2)
    have hsq : ((w.1.1 ^ 2 + w.1.2 ^ 2)⁻¹ * w.1.1) ^ 2 +
        ((w.1.1 ^ 2 + w.1.2 ^ 2)⁻¹ * w.1.2) ^ 2 = (w.1.1 ^ 2 + w.1.2 ^ 2)⁻¹ := by
      field_simp [hpos.ne']
    simp only [f, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hsq, inv_inv]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hcont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have hne : ∀ w : ({(0, 0)}ᶜ : Set (ℝ × ℝ)), w.1.1 ^ 2 + w.1.2 ^ 2 ≠ 0 := fun w ↦ by
      rw [← eucNorm_sq]; exact (sq_pos_of_pos (eucNorm_pos_iff.mpr w.2)).ne'
    exact ((continuous_fst.comp continuous_subtype_val).pow 2 |>.add
      ((continuous_snd.comp continuous_subtype_val).pow 2) |>.inv₀ hne).smul
      continuous_subtype_val
  exact { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv,
          continuous_toFun := hcont, continuous_invFun := hcont }

/-- Explicit formula for the underlying planar coordinates of `planeInversion`. -/
@[simp]
theorem planeInversion_apply (w : ({(0, 0)}ᶜ : Set (ℝ × ℝ))) :
    (planeInversion w).1 = (w.1.1 ^ 2 + w.1.2 ^ 2)⁻¹ • w.1 := rfl

/-- `planeInversion` reciprocates the Euclidean norm. -/
theorem eucNorm_planeInversion (w : ({(0, 0)}ᶜ : Set (ℝ × ℝ))) :
    eucNorm (planeInversion w).1 = (eucNorm w.1)⁻¹ := by
  have hpos : 0 < eucNorm w.1 := eucNorm_pos_iff.mpr w.2
  rw [planeInversion_apply, ← eucNorm_sq, eucNorm_smul (inv_nonneg.mpr (sq_nonneg _))]
  field_simp [hpos.ne']

private lemma puncturedPlane_homeomorph_dichotomy {p q : ℝ × ℝ}
    (e : ({p}ᶜ : Set (ℝ × ℝ)) ≃ₜ ({q}ᶜ : Set (ℝ × ℝ))) :
    Tendsto (fun z : ({p}ᶜ : Set (ℝ × ℝ)) ↦ (e z : ℝ × ℝ))
      (comap Subtype.val (𝓝[≠] p)) (𝓝 q) ∨
    Tendsto (fun z : ({p}ᶜ : Set (ℝ × ℝ)) ↦ eucNorm ((e z : ℝ × ℝ) - q))
      (comap Subtype.val (𝓝[≠] p)) atTop := by
  have hsep : ∀ R : ℝ, 1 ≤ R → ∃ δ > 0,
      (∀ z : ({p}ᶜ : Set (ℝ × ℝ)), dist z.1 p < δ → eucNorm ((e z : ℝ × ℝ) - q) < 1 / R) ∨
      (∀ z : ({p}ᶜ : Set (ℝ × ℝ)), dist z.1 p < δ → R < eucNorm ((e z : ℝ × ℝ) - q)) := by
    intro R hR
    let A : Set ({q}ᶜ : Set (ℝ × ℝ)) :=
      {w | 1 / R ≤ eucNorm (w.1 - q) ∧ eucNorm (w.1 - q) ≤ R}
    have hA_img : Subtype.val '' A =
        {w : ℝ × ℝ | 1 / R ≤ eucNorm (w - q) ∧ eucNorm (w - q) ≤ R} := by
      ext w; constructor
      · rintro ⟨⟨x, _⟩, hx, hxw⟩; exact hxw ▸ hx
      · intro hw
        have hne : w ≠ q := fun h0 ↦ by
          subst h0
          have : 1 / R ≤ 0 := by simpa [eucNorm] using hw.1
          linarith [one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hR)]
        exact ⟨⟨w, hne⟩, hw, rfl⟩
    have hA_comp : IsCompact A := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff, hA_img]
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_le continuous_const
          (continuous_eucNorm.comp (continuous_id.sub continuous_const))).inter
          (isClosed_le (continuous_eucNorm.comp (continuous_id.sub continuous_const))
            continuous_const)) ?_
      rw [Metric.isBounded_iff_subset_closedBall q]
      exact ⟨R, fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_le_eucNorm (w - q)).trans hw.2⟩
    have hK_comp : IsCompact (Subtype.val '' (e.symm '' A)) :=
      (hA_comp.image e.symm.continuous).image continuous_subtype_val
    have hp_not : p ∉ Subtype.val '' (e.symm '' A) := by
      rintro ⟨⟨z, hz⟩, -, hzp⟩; exact hz hzp
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK_comp.isClosed.isOpen_compl p hp_not
    refine ⟨δ, hδ, ?_⟩
    let U : Set ({p}ᶜ : Set (ℝ × ℝ)) := {z | dist z.1 p < δ}
    have hU_img : Subtype.val '' U = Metric.ball p δ \ {p} := by
      ext z; constructor
      · rintro ⟨⟨x, hx⟩, hdx, hxz⟩; exact hxz ▸ ⟨hdx, hx⟩
      · rintro ⟨hdz, hz⟩; exact ⟨⟨z, hz⟩, hdz, rfl⟩
    have hU_conn : IsConnected U := by
      have hc := isConnected_ball_sdiff_singleton p hδ
      rw [← hU_img] at hc
      exact ⟨Set.image_nonempty.mp hc.nonempty,
        Topology.IsInducing.subtypeVal.isPreconnected_image.mp hc.isPreconnected⟩
    let g : ({p}ᶜ : Set (ℝ × ℝ)) → ℝ := fun z ↦ eucNorm ((e z : ℝ × ℝ) - q)
    have hg_cont : Continuous g :=
      continuous_eucNorm.comp ((continuous_subtype_val.comp e.continuous).sub continuous_const)
    have hconn : IsConnected (g '' U) := hU_conn.image g hg_cont.continuousOn
    have hdisj : g '' U ⊆ Iio (1 / R) ∪ Ioi R := by
      rintro _ ⟨z, hz, rfl⟩
      by_contra hnot
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or, not_lt] at hnot
      exact hball hz ⟨z, ⟨e z, hnot, e.symm_apply_apply z⟩, rfl⟩
    have hRle : 1 / R ≤ R := (div_le_one (by linarith)).mpr hR |>.trans hR
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected
        (Iic (1 / R)) (Ici R) isClosed_Iic isClosed_Ici
        (fun x hx ↦ (hdisj hx).imp le_of_lt le_of_lt)
        (by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hgx h1 h2
          rcases hdisj hgx with hl | hr
          · have : x < 1 / R := hl; linarith
          · have : R < x := hr; linarith) with hleft | hright
    · exact Or.inl fun z hz ↦ (hdisj ⟨z, hz, rfl⟩).resolve_right fun hr ↦ by
        have hle : g z ≤ 1 / R := hleft ⟨z, hz, rfl⟩
        have hgt : R < g z := hr
        linarith
    · exact Or.inr fun z hz ↦ (hdisj ⟨z, hz, rfl⟩).resolve_left fun hl ↦ by
        have hge : R ≤ g z := hright ⟨z, hz, rfl⟩
        have hlt : g z < 1 / R := hl
        linarith
  have hnear : ∀ {δ₁ δ₂ : ℝ}, 0 < δ₁ → 0 < δ₂ →
      ∃ z : ({p}ᶜ : Set (ℝ × ℝ)), dist z.1 p < δ₁ ∧ dist z.1 p < δ₂ := fun {δ₁ δ₂} h1 h2 ↦ by
    set η := min δ₁ δ₂ / 2
    have hη : 0 < η := half_pos (lt_min h1 h2)
    have hdist : dist (p.1 + η, p.2) p = η := by
      rw [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hη, dist_self,
        max_eq_left hη.le]
    have hlt : η < min δ₁ δ₂ := half_lt_self (lt_min h1 h2)
    exact ⟨⟨(p.1 + η, p.2), fun h0 ↦ hη.ne' (by linarith [congrArg Prod.fst h0])⟩,
      hdist ▸ lt_of_lt_of_le hlt (min_le_left _ _),
      hdist ▸ lt_of_lt_of_le hlt (min_le_right _ _)⟩
  obtain ⟨δ₁, hδ₁, hcase₁⟩ := hsep 1 le_rfl
  rcases hcase₁ with hsmall | hlarge
  · left
    rw [Metric.tendsto_nhds]
    intro ε hε
    set R := max 1 (2 / ε)
    obtain ⟨δ, hδ, hcase⟩ := hsep R (le_max_left _ _)
    have hsmallR : ∀ z : ({p}ᶜ : Set (ℝ × ℝ)), dist z.1 p < δ →
        eucNorm ((e z : ℝ × ℝ) - q) < 1 / R := hcase.resolve_right fun h ↦ by
      obtain ⟨z, hz1, hz2⟩ := hnear hδ hδ₁
      have h1 := hsmall z hz2; have h2 := h z hz1
      simp only [div_one] at h1
      linarith [le_max_left (1 : ℝ) (2 / ε)]
    refine Filter.mem_comap.mpr ⟨Metric.ball p δ \ {p},
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ)) self_mem_nhdsWithin, fun z hz ↦ ?_⟩
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc dist (e z : ℝ × ℝ) q = ‖(e z : ℝ × ℝ) - q‖ := dist_eq_norm _ _
      _ ≤ eucNorm ((e z : ℝ × ℝ) - q) := norm_le_eucNorm _
      _ < 1 / R := hsmallR z hz.1
      _ ≤ ε / 2 := by
          rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 2), one_mul]
          have := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (2 / ε)) hε.le
          rwa [mul_div_cancel₀ _ hε.ne'] at this
      _ < ε := half_lt_self hε
  · right
    rw [Filter.tendsto_atTop]
    intro M
    set R := max 1 M
    obtain ⟨δ, hδ, hcase⟩ := hsep R (le_max_left _ _)
    have hlargeR : ∀ z : ({p}ᶜ : Set (ℝ × ℝ)), dist z.1 p < δ →
        R < eucNorm ((e z : ℝ × ℝ) - q) := hcase.resolve_left fun h ↦ by
      obtain ⟨z, hz1, hz2⟩ := hnear hδ hδ₁
      have h1 := hlarge z hz2; have h2 := h z hz1
      have hle : 1 / R ≤ 1 := (div_le_one (by linarith [le_max_left (1 : ℝ) M])).mpr
        (le_max_left _ _)
      linarith
    refine Filter.mem_comap.mpr ⟨Metric.ball p δ \ {p},
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ)) self_mem_nhdsWithin,
      fun z hz ↦ (le_max_right 1 M).trans (hlargeR z hz.1).le⟩

/-- Any homeomorphism $\mathbb{R}^2 \setminus \{p\} \simeq \mathbb{R}^2 \setminus \{0\}$
extends (either directly or after post-composition with `planeInversion`) to a homeomorphism
$\varphi : \mathbb{R}^2 \simeq \mathbb{R}^2$ mapping $p$ to $0$. -/
theorem puncturedPlane_homeomorph_extend {p : ℝ × ℝ}
    (e : ({p}ᶜ : Set (ℝ × ℝ)) ≃ₜ ({(0, 0)}ᶜ : Set (ℝ × ℝ))) :
    ∃ (φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (inv : Bool),
      φ p = 0 ∧
      ∀ z (hz : z ≠ p),
        φ z = if inv then (planeInversion (e ⟨z, hz⟩)).1 else (e ⟨z, hz⟩).1 := by
  have hdich := puncturedPlane_homeomorph_dichotomy e
  have hex : ∃ (e' : ({p}ᶜ : Set (ℝ × ℝ)) ≃ₜ ({(0, 0)}ᶜ : Set (ℝ × ℝ))) (inv : Bool),
      (∀ z, e' z = if inv then planeInversion (e z) else e z) ∧
      Tendsto (fun z : ({p}ᶜ : Set (ℝ × ℝ)) ↦ (e' z : ℝ × ℝ))
        (comap Subtype.val (𝓝[≠] p)) (𝓝 0) := by
    rcases hdich with h0 | hinf
    · exact ⟨e, false, fun _ ↦ rfl, h0⟩
    · refine ⟨e.trans planeInversion, true, fun _ ↦ rfl, ?_⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      have htop : ∀ᶠ z : ({p}ᶜ : Set (ℝ × ℝ)) in comap Subtype.val (𝓝[≠] p),
          2 / ε ≤ eucNorm ((e z : ℝ × ℝ) - 0) :=
        (Filter.tendsto_atTop.mp hinf) (2 / ε)
      filter_upwards [htop] with z hz
      simp only [sub_zero] at hz
      calc dist ((planeInversion (e z)).1) (0 : ℝ × ℝ)
          = ‖(planeInversion (e z)).1‖ := dist_zero_right _
        _ ≤ eucNorm (planeInversion (e z)).1 := norm_le_eucNorm _
        _ = (eucNorm (e z : ℝ × ℝ))⁻¹ := eucNorm_planeInversion (e z)
        _ ≤ (2 / ε)⁻¹ := inv_anti₀ (div_pos (by norm_num) hε) hz
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  obtain ⟨e', inv, he'_eq, he'_tendsto⟩ := hex
  have hsymm_tendsto : Tendsto (fun w : ({(0, 0)}ᶜ : Set (ℝ × ℝ)) ↦ (e'.symm w : ℝ × ℝ))
      (comap Subtype.val (𝓝[≠] (0 : ℝ × ℝ))) (𝓝 p) := by
    rcases puncturedPlane_homeomorph_dichotomy e'.symm with h | hinf
    · exact h
    · exfalso
      obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp ((Filter.tendsto_atTop.mp hinf) 1)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
      have hev := (Metric.tendsto_nhds.mp he'_tendsto) δ hδ
      obtain ⟨V, hV, hVsub⟩ := Filter.mem_comap.mp hev
      obtain ⟨η, hη, hVball⟩ := Metric.mem_nhdsWithin_iff.mp hV
      set t := min η (1 / 2) / 2
      have ht : 0 < t := half_pos (lt_min hη (by norm_num))
      have ht_lt : t < min η (1 / 2) := half_lt_self (lt_min hη (by norm_num))
      let z : ({p}ᶜ : Set (ℝ × ℝ)) :=
        ⟨(p.1 + t, p.2), fun h0 ↦ ht.ne' (by linarith [congrArg Prod.fst h0])⟩
      have hzV : z.1 ∈ V := hVball ⟨by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht,
          dist_self, max_eq_left ht.le]
        exact lt_of_lt_of_le ht_lt (min_le_left _ _), z.2⟩
      have hezU : (e' z : ℝ × ℝ) ∈ U := hball ⟨Metric.mem_ball.mpr (hVsub (a := z) hzV), (e' z).2⟩
      have hge : 1 ≤ eucNorm ((e'.symm (e' z) : ℝ × ℝ) - p) := hsub (a := e' z) hezU
      rw [e'.symm_apply_apply] at hge
      have hlt : eucNorm (z.1 - p) < 1 := by
        have : z.1 - p = (t, 0) := by ext <;> simp [z]
        rw [this, eucNorm_eq_sqrt, zero_pow two_ne_zero, add_zero, Real.sqrt_sq ht.le]
        linarith [min_le_right η (1 / 2)]
      linarith
  let toFun : ℝ × ℝ → ℝ × ℝ := fun z ↦ if hz : z = p then (0, 0) else (e' ⟨z, hz⟩).1
  let invFun : ℝ × ℝ → ℝ × ℝ := fun w ↦ if hw : w = (0, 0) then p else (e'.symm ⟨w, hw⟩).1
  have hleft : Function.LeftInverse invFun toFun := fun z ↦ by
    by_cases hz : z = p
    · subst hz; simp [toFun, invFun]
    · have hne : (e' ⟨z, hz⟩).1 ≠ (0, 0) := (e' ⟨z, hz⟩).2
      simp only [toFun, hz, ↓reduceDIte, invFun, hne]
      exact congrArg Subtype.val (e'.symm_apply_apply ⟨z, hz⟩)
  have hright : Function.RightInverse invFun toFun := fun w ↦ by
    by_cases hw : w = (0, 0)
    · subst hw; simp [toFun, invFun]
    · have hne : (e'.symm ⟨w, hw⟩).1 ≠ p := (e'.symm ⟨w, hw⟩).2
      simp only [invFun, hw, ↓reduceDIte, toFun, hne]
      exact congrArg Subtype.val (e'.apply_symm_apply ⟨w, hw⟩)
  have hcont_to : Continuous toFun := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = p
    · subst hz
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp ((Metric.tendsto_nhds.mp he'_tendsto) ε hε)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
      refine ⟨δ, hδ, fun w hw ↦ ?_⟩
      by_cases hwp : w = z
      · subst hwp; simpa [toFun] using hε
      · have h1 : dist (e' ⟨w, hwp⟩ : ℝ × ℝ) 0 < ε :=
          hsub (a := ⟨w, hwp⟩) (hball ⟨Metric.mem_ball.mpr hw, hwp⟩)
        simp only [toFun, hwp, ↓reduceDIte]
        exact h1
    · have hcont_compl : ContinuousAt (fun x : ({p}ᶜ : Set (ℝ × ℝ)) ↦ (e' x : ℝ × ℝ)) ⟨z, hz⟩ :=
        (continuous_subtype_val.comp e'.continuous).continuousAt
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_compl ε hε
      refine ⟨min δ (dist z p), lt_min hδ (dist_pos.mpr hz), fun w hw ↦ ?_⟩
      have hwp : w ≠ p := fun h0 ↦ by
        subst h0; rw [dist_comm] at hw; linarith [min_le_right δ (dist z w)]
      have h1 : dist (⟨w, hwp⟩ : ({p}ᶜ : Set (ℝ × ℝ))) ⟨z, hz⟩ < δ :=
        lt_of_lt_of_le hw (min_le_left _ _)
      simpa [toFun, hz, hwp] using hball h1
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w = (0, 0)
    · subst hw
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp ((Metric.tendsto_nhds.mp hsymm_tendsto) ε hε)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
      refine ⟨δ, hδ, fun u hu ↦ ?_⟩
      by_cases hu0 : u = (0, 0)
      · subst hu0; simpa [invFun] using hε
      · have h1 : dist (e'.symm ⟨u, hu0⟩ : ℝ × ℝ) p < ε :=
          hsub (a := ⟨u, hu0⟩) (hball ⟨Metric.mem_ball.mpr hu, hu0⟩)
        simp only [invFun, hu0, ↓reduceDIte]
        exact h1
    · have hcont_compl :
          ContinuousAt (fun x : ({(0, 0)}ᶜ : Set (ℝ × ℝ)) ↦ (e'.symm x : ℝ × ℝ)) ⟨w, hw⟩ :=
        (continuous_subtype_val.comp e'.symm.continuous).continuousAt
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_compl ε hε
      refine ⟨min δ (dist w (0, 0)), lt_min hδ (dist_pos.mpr hw), fun u hu ↦ ?_⟩
      have hu0 : u ≠ (0, 0) := fun h0 ↦ by
        rw [h0, dist_comm] at hu; linarith [min_le_right δ (dist w (0, 0))]
      have h1 : dist (⟨u, hu0⟩ : ({(0, 0)}ᶜ : Set (ℝ × ℝ))) ⟨w, hw⟩ < δ :=
        lt_of_lt_of_le hu (min_le_left _ _)
      simpa [invFun, hw, hu0] using hball h1
  refine ⟨{ toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
            continuous_toFun := hcont_to, continuous_invFun := hcont_inv }, inv,
          by simp [toFun], fun z hz ↦ ?_⟩
  cases inv <;> simp [toFun, hz, he'_eq]

end PaperLib.Dynamics
