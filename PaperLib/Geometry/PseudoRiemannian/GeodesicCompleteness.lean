/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry

import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.Geometry.Manifold.GroupAction.Orbit
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LocalIsometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface

/-!
# Geodesic Completeness of Compact Homogeneous Pseudo-Riemannian Manifolds

This file establishes Marsden's completeness theorem and the Elshafei--Ferreira--Sánchez--Zeghib
(EFSZ) Riemannian first-integral construction for compact homogeneous pseudo-Riemannian manifolds
and compact Lie groups equipped with left-invariant metrics of arbitrary signature.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry.symm_diffeomorph`,
  `IsLocalIsometry.isPseudoGeodesicCurveOn_comp`,
  `IsLocalIsometry.isPseudoGeodesicCurveOnFrom_comp`,
  `pseudoGeodesicInterval_eq_of_diffeomorph`, `isPseudoGeodesicComplete_iff_of_diffeomorph`:
  isometry invariance of pseudo-Riemannian geodesics, maximal intervals, and completeness.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric` Killing-field & Noether lemmas
  (`isKillingField_leviCivitaConnection_iff_apply_self`,
  `IsKillingField.apply_curveVelocityWithin_const_of_isPseudoGeodesicCurveOn`).
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsGeodesicEnergyFirstIntegral`,
  `efszRiemannianMetric`, `exists_riemannian_firstIntegral_of_spanning_killingFields`:
  smooth positive-definite Riemannian metric `gbar_x(v, w) = ∑ i, g_x(X_i(x), v) g_x(X_i(x), w)`
  whose quadratic energy on `TM` is constant along every geodesic velocity lift of `g`.
- `PseudoRiemannian.isCompact_sublevel_riemannianEnergy`,
  `ContMDiffNondegenerateMetric.isPseudoGeodesicComplete_and_bounded_of_compact_spanning_killing`:
  compactness of Riemannian energy sublevel sets on a compact manifold and Marsden's geodesic
  completeness and uniform velocity-lift boundedness theorem.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.isKillingField_fundamentalVectorField`,
  `isKillingField_mulRightInvariantVectorField`,
  `span_fundamentalVectorField_eq_top_of_isPretransitive`,
  `span_fundamentalVectorField_eq_top_of_lindelofSpace`,
  `isPseudoGeodesicComplete_leftInvariant_of_compactSpace`,
  `isPseudoGeodesicComplete_of_compact_transitive_lieAction`:
  Killing property of fundamental vector fields and completeness for compact Lie groups and
  compact homogeneous pseudo-Riemannian manifolds.
- `PseudoRiemannian.torusLorentzianMetric`,
  `PseudoRiemannian.isPseudoGeodesicComplete_torusLorentzianMetric`:
  concrete Lorentzian signature `(1, 1)` left-invariant witness on `Circle × Circle`.
-/

public section
open Bundle CovariantDerivative Filter Function Manifold Module Set
open scoped BigOperators Bundle ContDiff Manifold Topology
noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 1. Isometry invariance of pseudo-Riemannian geodesics and completeness -/

section LocalIsometryDiffeomorph

variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}

/-- The inverse of a smooth diffeomorphism that is a local isometry from `g` to `g'` is a local
isometry from `g'` to `g`. -/
theorem IsLocalIsometry.symm_diffeomorph {Φ : M ≃ₘ⟮I, J⟯ N} (hΦ : g.IsLocalIsometry g' Φ) :
    g'.IsLocalIsometry g Φ.symm where
  contMDiff := Φ.symm.contMDiff
  isInvertible_mfderiv _ := Φ.symm.isInvertible_mfderiv (by simp)
  apply_mfderiv y u w := by
    have h₁ := Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y u
    have h₂ := Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y w
    have hss : Φ.symm.symm = Φ := Diffeomorph.ext fun _ ↦ rfl
    rw [hss] at h₁ h₂
    rw [← hΦ.apply_mfderiv (Φ.symm y), h₁, h₂]
    have key : ∀ z : N, z = y → g' z u w = g' y u w := by rintro _ rfl; rfl
    exact key (Φ (Φ.symm y)) (Φ.apply_symm_apply y)

end LocalIsometryDiffeomorph

section IsometryGeodesics

variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := J) (M := N)}

/-- A local isometry of smooth nondegenerate metrics carries pseudo-Riemannian geodesics on `s` to
pseudo-Riemannian geodesics on `s`. -/
theorem IsLocalIsometry.isPseudoGeodesicCurveOn_comp {f : M → N} (hf : g.IsLocalIsometry g' f)
    {γ : ℝ → M} {s : Set ℝ} (h : g.IsPseudoGeodesicCurveOn γ s) :
    g'.IsPseudoGeodesicCurveOn (f ∘ γ) s where
  uniqueDiffOn := h.uniqueDiffOn
  contMDiffOn := (hf.contMDiff.of_le (by simp)).comp_contMDiffOn h.contMDiffOn
  accelerationWithin_eq_zero t ht :=
    (hf.accelerationWithin_comp_eq_zero_iff g.isLeviCivitaConnection_leviCivitaConnection
      g'.isLeviCivitaConnection_leviCivitaConnection h.uniqueDiffOn h.contMDiffOn ht).2
      (h.accelerationWithin_eq_zero t ht)

/-- A local isometry carries a geodesic with initial data `(p, v)` on `s` to a geodesic with
initial data `(f p, df_p v)` on `s`. -/
theorem IsLocalIsometry.isPseudoGeodesicCurveOnFrom_comp {f : M → N} (hf : g.IsLocalIsometry g' f)
    {γ : ℝ → M} {s : Set ℝ} {p : M} {v : TangentSpace I p}
    (h : g.IsPseudoGeodesicCurveOnFrom γ s p v) :
    g'.IsPseudoGeodesicCurveOnFrom (f ∘ γ) s (f p) (mfderiv I J f p v) where
  isPseudoGeodesicCurveOn := hf.isPseudoGeodesicCurveOn_comp h.isPseudoGeodesicCurveOn
  zero_mem := h.zero_mem
  initial_eq := by
    have hinit := congrArg (tangentMap I J f) h.initial_eq
    calc
      TotalSpace.mk' F ((f ∘ γ) 0) (curveVelocityWithin J (f ∘ γ) s 0) =
          curveVelocityLiftWithin J (f ∘ γ) s 0 :=
        (curveVelocityLiftWithin_apply (I := J) (f ∘ γ) s 0).symm
      _ = tangentMap I J f (curveVelocityLiftWithin I γ s 0) :=
        (tangentMap_curveVelocityLiftWithin (hf.contMDiff.mdifferentiableAt (by simp))
          (h.isPseudoGeodesicCurveOn.mdifferentiableOn 0 h.zero_mem)
          (h.isPseudoGeodesicCurveOn.uniqueDiffOn 0 h.zero_mem).uniqueMDiffWithinAt).symm
      _ = tangentMap I J f (TotalSpace.mk' E p v) := by
        simpa only [curveVelocityLiftWithin_apply] using hinit
      _ = TotalSpace.mk' F (f p) (mfderiv I J f p v) :=
        TotalSpace.ext tangentMap_proj (heq_of_eq tangentMap_snd)

/-- A local isometry maps the maximal geodesic interval at `(p, v)` into that at `(f p, df_p v)`. -/
theorem IsLocalIsometry.subset_pseudoGeodesicInterval {f : M → N} (hf : g.IsLocalIsometry g' f)
    (p : M) (v : TangentSpace I p) :
    g.pseudoGeodesicInterval p v ⊆ g'.pseudoGeodesicInterval (f p) (mfderiv I J f p v) := by
  intro t ht
  rw [mem_pseudoGeodesicInterval_iff] at ht ⊢
  obtain ⟨γ, a, b, hγ, ht⟩ := ht
  exact ⟨f ∘ γ, a, b, hf.isPseudoGeodesicCurveOnFrom_comp hγ, ht⟩

/-- **Isometry invariance of maximal geodesic intervals.** A smooth diffeomorphism `Φ` that is a
local isometry from `g` to `g'` preserves maximal geodesic intervals. -/
theorem pseudoGeodesicInterval_eq_of_diffeomorph {Φ : M ≃ₘ⟮I, J⟯ N}
    (hΦ : g.IsLocalIsometry g' Φ) (p : M) (v : TangentSpace I p) :
    g'.pseudoGeodesicInterval (Φ p) (mfderiv I J Φ p v) = g.pseudoGeodesicInterval p v := by
  apply Subset.antisymm
  · intro t ht
    have ht' := hΦ.symm_diffeomorph.subset_pseudoGeodesicInterval (Φ p) (mfderiv I J Φ p v) ht
    rw [mem_pseudoGeodesicInterval_iff] at ht' ⊢
    obtain ⟨γ, a, b, hγ, ht'⟩ := ht'
    refine ⟨γ, a, b, ⟨hγ.isPseudoGeodesicCurveOn, hγ.zero_mem, hγ.initial_eq.trans ?_⟩, ht'⟩
    have key : ∀ (q : M) (w : E), q = p → w = v →
        TotalSpace.mk' E q w = TotalSpace.mk' E p v := by rintro _ _ rfl rfl; rfl
    exact key (Φ.symm (Φ p)) (mfderiv J I Φ.symm (Φ p) (mfderiv I J Φ p v))
      (Φ.symm_apply_apply p) (Φ.mfderiv_symm_apply_mfderiv_apply (by simp) p v)
  · exact hΦ.subset_pseudoGeodesicInterval p v

/-- A smooth isometric diffeomorphism transports pseudo-Riemannian geodesic completeness forward. -/
theorem IsPseudoGeodesicComplete.of_diffeomorph {Φ : M ≃ₘ⟮I, J⟯ N}
    (hΦ : g.IsLocalIsometry g' Φ) (hg : g.IsPseudoGeodesicComplete) :
    g'.IsPseudoGeodesicComplete := by
  rw [isPseudoGeodesicComplete_def] at hg ⊢
  intro q w
  rw [← pseudoGeodesicInterval_eq_of_diffeomorph hΦ.symm_diffeomorph q w]
  exact hg (Φ.symm q) (mfderiv J I Φ.symm q w)

/-- **Isometry invariance of geodesic completeness.** Two pseudo-Riemannian manifolds related by a
smooth isometric diffeomorphism are simultaneously geodesically complete. -/
theorem isPseudoGeodesicComplete_iff_of_diffeomorph {Φ : M ≃ₘ⟮I, J⟯ N}
    (hΦ : g.IsLocalIsometry g' Φ) :
    g.IsPseudoGeodesicComplete ↔ g'.IsPseudoGeodesicComplete :=
  ⟨fun hg ↦ hg.of_diffeomorph hΦ, fun hg' ↦ hg'.of_diffeomorph hΦ.symm_diffeomorph⟩

end IsometryGeodesics

/-! ### 2. Killing vector fields and Noether geodesic first integrals -/

section KillingFirstIntegral

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {X : ∀ x : M, TangentSpace I x}

/-- Diagonal form of the Killing equation for the Levi-Civita connection:
`g_x(∇_v X, v) = 0` for all `v ∈ T_x M`. -/
theorem IsKillingField.apply_leviCivitaConnection_self
    (h : g.IsKillingField g.leviCivitaConnection X) (x : M) (v : TangentSpace I x) :
    g x (g.leviCivitaConnection X x v) v = 0 := by
  have hd := (g.isKillingField_iff_apply g.leviCivitaConnection X).1 h x v v
  rw [g.apply_comm x v (g.leviCivitaConnection X x v)] at hd
  linarith

/-- **Diagonal characterization of Killing fields for the Levi-Civita connection.**
`g.IsKillingField g.leviCivitaConnection X` holds if and only if `g_x(∇_v X, v) = 0` for all
`x : M` and `v : TangentSpace I x`. -/
theorem isKillingField_leviCivitaConnection_iff_apply_self :
    g.IsKillingField g.leviCivitaConnection X ↔
      ∀ (x : M) (v : TangentSpace I x), g x (g.leviCivitaConnection X x v) v = 0 := by
  rw [g.isKillingField_iff_apply]
  refine ⟨fun h x v ↦ ?_, fun h x v w ↦ ?_⟩
  · have hd := h x v v
    rw [g.apply_comm x v (g.leviCivitaConnection X x v)] at hd
    linarith
  · have hd := h x (v + w)
    simp only [map_add, add_apply, h] at hd
    rw [g.apply_comm x (g.leviCivitaConnection X x w) v] at hd
    linarith

/-- Along any geodesic `γ` of `g` on `s`, `t ↦ g(X(γ(t)), γ'(t))` has zero within-set derivative
at every parameter in `s` when `X` is a smooth Killing field. -/
theorem IsKillingField.hasDerivWithinAt_apply_curveVelocityWithin_eq_zero
    (hX_sm : ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X x)))
    (hX : g.IsKillingField g.leviCivitaConnection X) {γ : ℝ → M} {s : Set ℝ}
    (hγ : g.IsPseudoGeodesicCurveOn γ s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ g (γ r) (X (γ r)) (curveVelocityWithin I γ s r)) 0 s t := by
  have hlift : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2 (fun r ↦ TotalSpace.mk' E (γ r) (X (γ r))) s :=
    (hX_sm.of_le (by simp)).comp_contMDiffOn hγ.contMDiffOn
  have hXcoord : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (fun r ↦ X (γ r)) (γ t)) s t :=
    differentiableWithinAt_sectionCoord γ (fun r ↦ X (γ r))
      ((hlift t ht).mdifferentiableWithinAt (by norm_num))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hVcoord : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (curveVelocityWithin I γ s) (γ t)) s t :=
    differentiableWithinAt_sectionCoord_curveVelocityWithin γ hγ.uniqueDiffOn hγ.contMDiffOn ht
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hprod := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.hasDerivWithinAt_apply_alongCurveWithin (hγ.mdifferentiableOn t ht) hXcoord hVcoord
  have hpull : alongCurveWithin g.leviCivitaConnection γ (fun r ↦ X (γ r)) s t =
      g.leviCivitaConnection X (γ t) (curveVelocityWithin I γ s t) :=
    alongCurveWithin_pullback_curveVelocityWithin g.leviCivitaConnection γ X
      (hγ.uniqueDiffOn t ht) (hγ.mdifferentiableOn t ht)
      (hX_sm.mdifferentiable (by simp) (γ t))
  simpa only [hpull, hX.apply_leviCivitaConnection_self, ← accelerationWithin_def,
    hγ.accelerationWithin_eq_zero t ht, map_zero, add_zero] using hprod

/-- **Noether's geodesic first-integral lemma.** If `X` is a smooth Killing field of `g` and `γ` is
a geodesic of `g` on a preconnected parameter set `s`, then the linear momentum pairing
`t ↦ g (γ t) (X (γ t)) (curveVelocityWithin I γ s t)` is constant on `s`. -/
theorem IsKillingField.apply_curveVelocityWithin_const_of_isPseudoGeodesicCurveOn
    (hX_sm : ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X x)))
    (hX : g.IsKillingField g.leviCivitaConnection X) {γ : ℝ → M} {s : Set ℝ}
    (hγ : g.IsPseudoGeodesicCurveOn γ s) (hconn : IsPreconnected s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    g (γ a) (X (γ a)) (curveVelocityWithin I γ s a) =
      g (γ b) (X (γ b)) (curveVelocityWithin I γ s b) :=
  IsPreconnected.eq_of_hasDerivWithinAt_zero hconn
    (fun _ ht ↦ hX.hasDerivWithinAt_apply_curveVelocityWithin_eq_zero hX_sm hγ ht) ha hb

end KillingFirstIntegral

/-! ### 3. The EFSZ first-integral Riemannian metric construction -/

section EFSZMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private theorem contMDiff_rankOneDual {Y : ∀ x : M, TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (Y x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x
        ((g x (Y x)).smulRight (g x (Y x)))) := by
  intro x
  have hα : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y
        (g y (Y y))) x :=
    (g.contMDiff x).clm_bundle_apply (hY x)
  rw [contMDiffAt_section_iff] at hα ⊢
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have hp := ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).contDiff.comp_contMDiffAt
    hα).clm_apply hα
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  have hy' : y ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) x).baseSet := by simpa using hy
  ext u w
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hy']
  dsimp only
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]

variable [FiniteDimensional ℝ E]

/-- A smooth Riemannian metric `gbar` is a **geodesic energy first integral** of `g` if its
quadratic energy `z ↦ gbar.inner z.proj z.2 z.2` on `TangentBundle I M` is constant along the
velocity lift of every geodesic of `g` on a preconnected parameter set. -/
def IsGeodesicEnergyFirstIntegral
    (gbar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, g.IsPseudoGeodesicCurveOn γ s → IsPreconnected s →
    ∀ ⦃a b : ℝ⦄, a ∈ s → b ∈ s →
      gbar.inner (curveVelocityLiftWithin I γ s a).proj
          (curveVelocityLiftWithin I γ s a).2 (curveVelocityLiftWithin I γ s a).2 =
        gbar.inner (curveVelocityLiftWithin I γ s b).proj
          (curveVelocityLiftWithin I γ s b).2 (curveVelocityLiftWithin I γ s b).2

theorem isGeodesicEnergyFirstIntegral_def
    {gbar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} :
    g.IsGeodesicEnergyFirstIntegral gbar ↔
      ∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, g.IsPseudoGeodesicCurveOn γ s → IsPreconnected s →
        ∀ ⦃a b : ℝ⦄, a ∈ s → b ∈ s →
          gbar.inner (curveVelocityLiftWithin I γ s a).proj
              (curveVelocityLiftWithin I γ s a).2 (curveVelocityLiftWithin I γ s a).2 =
            gbar.inner (curveVelocityLiftWithin I γ s b).proj
              (curveVelocityLiftWithin I γ s b).2 (curveVelocityLiftWithin I γ s b).2 :=
  Iff.rfl

@[simp, grind =]
theorem isGeodesicEnergyFirstIntegral_iff
    {gbar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} :
    g.IsGeodesicEnergyFirstIntegral gbar ↔
      ∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, g.IsPseudoGeodesicCurveOn γ s → IsPreconnected s →
        ∀ ⦃a b : ℝ⦄, a ∈ s → b ∈ s →
          gbar.inner (curveVelocityLiftWithin I γ s a).proj
              (curveVelocityLiftWithin I γ s a).2 (curveVelocityLiftWithin I γ s a).2 =
            gbar.inner (curveVelocityLiftWithin I γ s b).proj
              (curveVelocityLiftWithin I γ s b).2 (curveVelocityLiftWithin I γ s b).2 :=
  Iff.rfl

/-- **The EFSZ Riemannian metric** associated with a finite pointwise-spanning family `X` of smooth
vector fields on `(M, g)`: `gbar_x(v, w) = ∑ i, g_x(X_i(x), v) g_x(X_i(x), w)`. -/
def efszRiemannianMetric {ι : Type*} [Fintype ι] {X : ι → ∀ x : M, TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X i x)))
    (hspan : ∀ x : M, Submodule.span ℝ (Set.range (fun i ↦ X i x)) = ⊤) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) := by
  let B : BilinearSection I E (fun x : M ↦ TangentSpace I x) ℝ ∞ :=
    ⟨fun x ↦ ∑ i : ι, (g x (X i x)).smulRight (g x (X i x)),
      ContMDiff.sum_section (s := Finset.univ)
        (t := fun i x ↦ (g x (X i x)).smulRight (g x (X i x)))
        fun i _ ↦ g.contMDiff_rankOneDual (hX i)⟩
  have hBeval (x : M) (v w : TangentSpace I x) :
      B x v w = ∑ i : ι, g x (X i x) v * g x (X i x) w := by
    change (∑ i : ι, (g x (X i x)).smulRight (g x (X i x))) v w = _
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  refine ContMDiffRiemannianMetric.ofPositiveDefiniteSection B ?_
  rw [mem_positiveDefiniteBilinearSections]
  refine ⟨(mem_symmetricBilinearSections B).2 fun x v w ↦ ?_, fun x v hv ↦ ?_⟩
  · simp only [hBeval, mul_comm]
  · rw [hBeval]
    have hnonneg : 0 ≤ ∑ i : ι, g x (X i x) v * g x (X i x) v :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    refine hnonneg.lt_of_ne' fun hzero ↦ hv ?_
    have hall : ∀ i : ι, g x (X i x) v = 0 := fun i ↦
      mul_self_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg _)).mp hzero i
          (Finset.mem_univ i)
    let φ : TangentSpace I x →ₗ[ℝ] ℝ := (g x).toBilinForm.flip v
    have hrange : Set.range (fun i ↦ X i x) ⊆ (LinearMap.ker φ : Set (TangentSpace I x)) := by
      rintro _ ⟨i, rfl⟩; exact hall i
    have hker : LinearMap.ker φ = ⊤ := top_unique ((hspan x) ▸ Submodule.span_le.mpr hrange)
    refine (g.nondegenerate x).1 v fun u ↦ ?_
    have hu : u ∈ LinearMap.ker φ := hker ▸ Submodule.mem_top
    rw [ContinuousLinearMap.toBilinForm_apply, g.apply_comm x v u]
    exact hu

@[simp]
theorem efszRiemannianMetric_inner {ι : Type*} [Fintype ι] {X : ι → ∀ x : M, TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X i x)))
    (hspan : ∀ x : M, Submodule.span ℝ (Set.range (fun i ↦ X i x)) = ⊤)
    (x : M) (v w : TangentSpace I x) :
    (g.efszRiemannianMetric hX hspan).inner x v w = ∑ i : ι, g x (X i x) v * g x (X i x) w := by
  rw [efszRiemannianMetric, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  change (∑ i : ι, (g x (X i x)).smulRight (g x (X i x))) v w = _
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

variable {g}

/-- When `X` is a finite spanning family of smooth Killing fields of `g`, `g.efszRiemannianMetric`
is a geodesic energy first integral of `g`. -/
theorem isGeodesicEnergyFirstIntegral_efszRiemannianMetric {ι : Type*} [Fintype ι]
    {X : ι → ∀ x : M, TangentSpace I x}
    (hX_sm : ∀ i, ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X i x)))
    (hX : ∀ i, g.IsKillingField g.leviCivitaConnection (X i))
    (hspan : ∀ x : M, Submodule.span ℝ (Set.range (fun i ↦ X i x)) = ⊤) :
    g.IsGeodesicEnergyFirstIntegral (g.efszRiemannianMetric hX_sm hspan) := by
  intro γ s hγ hconn a b ha hb
  rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply]
  dsimp only
  rw [efszRiemannianMetric_inner, efszRiemannianMetric_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [(hX i).apply_curveVelocityWithin_const_of_isPseudoGeodesicCurveOn (hX_sm i) hγ hconn ha hb]

/-- **EFSZ first-integral Riemannian metric theorem.** If `X` is a finite family of smooth Killing
vector fields of `g` spanning `T_x M` at every `x : M`, then
`gbar_x(v, w) = ∑ i, g_x(X_i(x), v) g_x(X_i(x), w)` defines a smooth positive-definite Riemannian
metric on `M` whose quadratic energy on `TM` is constant along every geodesic velocity lift. -/
theorem exists_riemannian_firstIntegral_of_spanning_killingFields
    {ι : Type*} [Fintype ι] {X : ι → ∀ x : M, TangentSpace I x}
    (hX_sm : ∀ i, ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X i x)))
    (hX : ∀ i, g.IsKillingField g.leviCivitaConnection (X i))
    (hspan : ∀ x : M, Submodule.span ℝ (Set.range (fun i ↦ X i x)) = ⊤) :
    ∃ gbar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      (∀ (x : M) (v w : TangentSpace I x),
        gbar.inner x v w = ∑ i : ι, g x (X i x) v * g x (X i x) w) ∧
      g.IsGeodesicEnergyFirstIntegral gbar :=
  ⟨g.efszRiemannianMetric hX_sm hspan,
    g.efszRiemannianMetric_inner hX_sm hspan,
    isGeodesicEnergyFirstIntegral_efszRiemannianMetric hX_sm hX hspan⟩

end EFSZMetric
end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 4. Marsden's geodesic completeness and uniform orbit boundedness -/

namespace PseudoRiemannian
section SublevelCompactness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [CompactSpace M]

/-- On a compact manifold, every sublevel set
`{z : TangentBundle I M | gbar.inner z.proj z.2 z.2 ≤ C}` of the quadratic energy of a smooth
Riemannian metric `gbar` is compact in `TangentBundle I M`. -/
theorem isCompact_sublevel_riemannianEnergy
    (gbar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (C : ℝ) :
    IsCompact {z : TangentBundle I M | gbar.inner z.proj z.2 z.2 ≤ C} := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gbar.toRiemannianMetric⟩
  have hcont : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) := inferInstance
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hcont.toIsContinuousRiemannianBundle
  rcases lt_or_ge C 0 with hC | hC
  · convert isCompact_empty using 1
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    have hsq : ‖z.2‖ ^ 2 = gbar.inner z.proj z.2 z.2 := gbar.norm_sq z.proj z.2
    linarith [sq_nonneg ‖z.2‖]
  · convert isCompact_univ.norm_le_bundle (F := E) (E := fun x : M ↦ TangentSpace I x) √C using 1
    ext z
    have hsq : ‖z.2‖ ^ 2 = gbar.inner z.proj z.2 z.2 := gbar.norm_sq z.proj z.2
    simp only [mem_ofPred_eq, mem_univ, true_and, ← hsq]
    exact ⟨fun h ↦ Real.le_sqrt_of_sq_le h, fun h ↦ by
      have h2 := mul_self_le_mul_self (norm_nonneg z.2) h
      rwa [← sq, Real.mul_self_sqrt hC] at h2⟩

end SublevelCompactness
end PseudoRiemannian

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section MarsdenCompleteness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- If a compact boundaryless Hausdorff pseudo-Riemannian manifold `(M, g)` admits a smooth
Riemannian metric `gbar` that is a geodesic energy first integral of `g`, then `g` is geodesically
complete and every maximal geodesic velocity lift stays in a compact sublevel set of `TM`. -/
theorem isPseudoGeodesicComplete_of_riemannian_firstIntegral
    (gbar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hconst : g.IsGeodesicEnergyFirstIntegral gbar) :
    g.IsPseudoGeodesicComplete ∧
      ∀ (p : M) (v : TangentSpace I p),
        IsCompact {z : TangentBundle I M | gbar.inner z.proj z.2 z.2 ≤ gbar.inner p v v} ∧
          ∀ t : ℝ, curveVelocityLift I (g.maximalPseudoGeodesic p v) t ∈
            {z : TangentBundle I M | gbar.inner z.proj z.2 z.2 ≤ gbar.inner p v v} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hdom_all (p : M) (v : TangentSpace I p) : g.pseudoGeodesicInterval p v = Set.univ := by
    let K : Set (TangentBundle I M) :=
      {z : TangentBundle I M | gbar.inner z.proj z.2 z.2 ≤ gbar.inner p v v}
    have hK : IsCompact K := PseudoRiemannian.isCompact_sublevel_riemannianEnergy gbar _
    have hdom := g.maximalIntegralCurveInterval_geodesicSpray p v
    have hz : IsMIntegralCurveOn
        (maximalIntegralCurve g.geodesicSpray (TotalSpace.mk' E p v)) g.geodesicSpray
        (g.pseudoGeodesicInterval p v) := by
      rw [← hdom]; exact isMIntegralCurveOn_maximalIntegralCurve g.contMDiff_one_geodesicSpray
    have hgeo := g.isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic p v
    have hconn : IsPreconnected (g.pseudoGeodesicInterval p v) :=
      (g.ordConnected_pseudoGeodesicInterval p v).isPreconnected
    have hmaps : MapsTo (maximalIntegralCurve g.geodesicSpray (TotalSpace.mk' E p v))
        (maximalIntegralCurveInterval g.geodesicSpray (TotalSpace.mk' E p v)) K := by
      rw [hdom]; intro t ht
      have hlift := g.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn
        ((g.isOpen_pseudoGeodesicInterval p v).uniqueDiffOn t ht) hz ht
      have hmax_eq :
          (fun r ↦ (maximalIntegralCurve g.geodesicSpray (TotalSpace.mk' E p v) r).proj) =
            g.maximalPseudoGeodesic p v :=
        funext fun r ↦ (g.maximalPseudoGeodesic_def p v r).symm
      rw [hmax_eq] at hlift
      have heq := hconst hgeo.isPseudoGeodesicCurveOn hconn ht hgeo.zero_mem
      have h0 : gbar.inner
          (curveVelocityLiftWithin I (g.maximalPseudoGeodesic p v)
            (g.pseudoGeodesicInterval p v) 0).proj
          (curveVelocityLiftWithin I (g.maximalPseudoGeodesic p v)
            (g.pseudoGeodesicInterval p v) 0).2
          (curveVelocityLiftWithin I (g.maximalPseudoGeodesic p v)
            (g.pseudoGeodesicInterval p v) 0).2 = gbar.inner p v v := by
        rw [curveVelocityLiftWithin_apply]
        exact congrArg (fun z : TangentBundle I M ↦ gbar.inner z.proj z.2 z.2) hgeo.initial_eq
      change gbar.inner (maximalIntegralCurve g.geodesicSpray (TotalSpace.mk' E p v) t).proj
          (maximalIntegralCurve g.geodesicSpray (TotalSpace.mk' E p v) t).2
          (maximalIntegralCurve g.geodesicSpray (TotalSpace.mk' E p v) t).2 ≤ gbar.inner p v v
      rw [hlift, heq, h0]
    rw [← hdom]
    exact maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo
      g.contMDiff_one_geodesicSpray hK hmaps
  refine ⟨fun p v ↦ hdom_all p v,
    fun p v ↦ ⟨PseudoRiemannian.isCompact_sublevel_riemannianEnergy gbar _, fun t ↦ ?_⟩⟩
  have hgeo := g.isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic p v
  rw [hdom_all p v] at hgeo
  have heq := hconst hgeo.isPseudoGeodesicCurveOn isPreconnected_univ (mem_univ t) (mem_univ 0)
  change gbar.inner (curveVelocityLift I (g.maximalPseudoGeodesic p v) t).proj
      (curveVelocityLift I (g.maximalPseudoGeodesic p v) t).2
      (curveVelocityLift I (g.maximalPseudoGeodesic p v) t).2 ≤ gbar.inner p v v
  rw [← curveVelocityLiftWithin_univ, heq, curveVelocityLiftWithin_apply]
  exact (congrArg (fun z : TangentBundle I M ↦ gbar.inner z.proj z.2 z.2) hgeo.initial_eq).le

variable {g}

/-- **Marsden's geodesic completeness and uniform orbit boundedness theorem.** On a compact
boundaryless Hausdorff manifold `(M, g)`, if `X` is a finite family of smooth Killing vector fields
of `g` spanning `T_x M` at every `x : M`, then `g` is geodesically complete and admits a smooth
Riemannian metric `gbar` whose quadratic energy is a first integral of the geodesic flow, confining
every maximal geodesic velocity lift to a compact subset of `TM`. -/
theorem isPseudoGeodesicComplete_and_bounded_of_compact_spanning_killing
    {ι : Type*} [Fintype ι] {X : ι → ∀ x : M, TangentSpace I x}
    (hX_sm : ∀ i, ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X i x)))
    (hX : ∀ i, g.IsKillingField g.leviCivitaConnection (X i))
    (hspan : ∀ x : M, Submodule.span ℝ (Set.range (fun i ↦ X i x)) = ⊤) :
    g.IsPseudoGeodesicComplete ∧
      ∃ gbar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
        (∀ (x : M) (v w : TangentSpace I x),
          gbar.inner x v w = ∑ i : ι, g x (X i x) v * g x (X i x) w) ∧
        g.IsGeodesicEnergyFirstIntegral gbar ∧
        ∀ (p : M) (v : TangentSpace I p),
          ∃ K : Set (TangentBundle I M), IsCompact K ∧
            ∀ t : ℝ, curveVelocityLift I (g.maximalPseudoGeodesic p v) t ∈ K := by
  let gbar := g.efszRiemannianMetric hX_sm hspan
  have hconst := isGeodesicEnergyFirstIntegral_efszRiemannianMetric hX_sm hX hspan
  have hmain := g.isPseudoGeodesicComplete_of_riemannian_firstIntegral gbar hconst
  exact ⟨hmain.1, gbar, g.efszRiemannianMetric_inner hX_sm hspan, hconst,
    fun p v ↦ ⟨_, (hmain.2 p v).1, (hmain.2 p v).2⟩⟩

end MarsdenCompleteness

/-! ### 5. Isometric Lie group actions, compact Lie groups, and homogeneous spaces -/

section LieActionSpan

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E_G H_G G E H M : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G} [TopologicalSpace G]
  [ChartedSpace H_G G] [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]

private theorem span_fundamentalVectorField_finBasis [FiniteDimensional ℝ E_G]
    (hspan : ∀ x : M, Submodule.span ℝ (Set.range fun ξ : GroupLieAlgebra I_G G ↦
      fundamentalVectorField I ξ x) = ⊤)
    (x : M) :
    Submodule.span ℝ (Set.range fun i ↦
      fundamentalVectorField I (Module.finBasis ℝ (GroupLieAlgebra I_G G) i) x) = ⊤ := by
  let b := Module.finBasis ℝ (GroupLieAlgebra I_G G)
  let ev : GroupLieAlgebra I_G G →ₗ[ℝ] TangentSpace I x :=
    { toFun ξ := fundamentalVectorField I ξ x
      map_add' ξ η := by rw [fundamentalVectorField_add, Pi.add_apply]
      map_smul' c ξ := by rw [fundamentalVectorField_smul, Pi.smul_apply]; rfl }
  have hcomp : (fun i ↦ fundamentalVectorField I (b i) x) = ev ∘ b := rfl
  rw [hcomp, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  have hrange : LinearMap.range ev = Submodule.span ℝ (Set.range ev) := by
    rw [← LinearMap.coe_range, Submodule.span_eq]
  rw [hrange]; exact hspan x

/-- **Propagation of infinitesimal transitivity.** If a smooth Lie group action is transitive on
`M` and its fundamental vector fields span `T_{x₀} M` at some point `x₀`, they span `T_x M`
everywhere. -/
theorem span_fundamentalVectorField_eq_top_of_isPretransitive
    [LieGroup I_G ∞ G] [ContMDiffSMul I_G I ∞ G M] [MulAction.IsPretransitive G M] {x₀ : M}
    (hx₀ : Submodule.span ℝ (Set.range fun ξ : GroupLieAlgebra I_G G ↦
      fundamentalVectorField I ξ x₀) = ⊤) (x : M) :
    Submodule.span ℝ (Set.range fun ξ : GroupLieAlgebra I_G G ↦
      fundamentalVectorField I ξ x) = ⊤ := by
  have : LieGroup I_G 1 G := LieGroup.of_le (n := ∞) (by simp)
  have : ContMDiffSMul I_G I 1 G M := ContMDiffSMul.of_le (m := ∞) (by simp)
  obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G x₀ x
  let ev (y : M) : GroupLieAlgebra I_G G →ₗ[ℝ] TangentSpace I y :=
    { toFun ξ := fundamentalVectorField I ξ y
      map_add' ξ η := by rw [fundamentalVectorField_add, Pi.add_apply]
      map_smul' c ξ := by rw [fundamentalVectorField_smul, Pi.smul_apply]; rfl }
  have hrange (y : M) :
      Submodule.span ℝ (Set.range fun ξ : GroupLieAlgebra I_G G ↦
        fundamentalVectorField I ξ y) = LinearMap.range (ev y) := by
    change Submodule.span ℝ (Set.range (ev y)) = LinearMap.range (ev y)
    rw [← LinearMap.coe_range, Submodule.span_eq]
  rw [hrange] at hx₀ ⊢
  rw [eq_top_iff]; intro v _
  let Φ : M ≃ₘ⟮I, I⟯ M := Diffeomorph.smul I_G I ∞ a
  obtain ⟨v₀, rfl⟩ := (Φ.isInvertible_mfderiv (by simp) (x := x₀)).surjective v
  obtain ⟨ξ, hξ⟩ := LinearMap.mem_range.mp (hx₀ ▸ Submodule.mem_top : v₀ ∈ LinearMap.range (ev x₀))
  refine LinearMap.mem_range.mpr ⟨Lie.adjointContinuousLinearMap a ξ, ?_⟩
  have hΦ_coe : (Φ : M → M) = (a • ·) := rfl
  change fundamentalVectorField I (Lie.adjointContinuousLinearMap a ξ) (a • x₀) =
    mfderiv I I Φ x₀ v₀
  rw [hΦ_coe, ← hξ]
  exact (mfderiv_smul_fundamentalVectorField (I := I_G) (I' := I) a ξ x₀).symm

end LieActionSpan

section LieActionKilling

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E_G H_G G E H M : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  [FiniteDimensional ℝ E_G] [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction G M] [ContMDiffSMul I_G I ∞ G M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- **Fundamental vector fields of an isometric Lie group action are Killing fields.** If a smooth
finite-dimensional Lie group `G` acts smoothly on a boundaryless pseudo-Riemannian manifold
`(M, g)` by local isometries, then every `fundamentalVectorField I ξ` is a Killing field. -/
theorem isKillingField_fundamentalVectorField [I.Boundaryless]
    (hiso : ∀ a : G, g.IsLocalIsometry g (a • ·)) (ξ : GroupLieAlgebra I_G G) :
    g.IsKillingField g.leviCivitaConnection (fundamentalVectorField I ξ) := by
  have : CompleteSpace E_G := FiniteDimensional.completeSpace ℝ E_G
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ContMDiffMul I_G 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  have : LieGroup I_G 3 G := LieGroup.of_le (n := ∞) (by simp)
  have : BoundarylessManifold I_G G := ContMDiffMul.boundarylessManifold
  have : T2Space G := I_G.t2Space_of_lieGroup ∞
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  let X : ∀ y : M, TangentSpace I y := fundamentalVectorField I ξ
  have hX : ContMDiff I I.tangent ∞ (fun y ↦ TotalSpace.mk' E y (X y)) :=
    contMDiff_fundamentalVectorField (I := I_G) (I' := I) (m := ∞) (n := ∞) (by simp) ξ
  rw [isKillingField_leviCivitaConnection_iff_apply_self]
  intro x u
  obtain ⟨a, b, _, h0, γ, hγ⟩ := g.exists_pseudoGeodesicCurveOnFrom_Ioo x u
  have hγ_c2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 :=
    hγ.isPseudoGeodesicCurveOn.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds h0)
  have hinit : TotalSpace.mk' E (γ 0) (curveVelocity I γ 0) = TotalSpace.mk' E x u := by
    rw [← curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0)]; exact hγ.initial_eq
  let S (t q : ℝ) : M := mulInvariantExp (t • ξ) • γ q
  have hexp : ContMDiff 𝓘(ℝ, ℝ) I_G ∞ (fun t : ℝ ↦ mulInvariantExp (t • ξ)) :=
    contMDiff_mulInvariantExp_smul (I := I_G) (G := G) ξ
  have hS : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ S z.1 z.2) (0, 0) := by
    have h₁ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I_G 2 (fun z : ℝ × ℝ ↦ mulInvariantExp (z.1 • ξ)) (0, 0) :=
      (hexp.of_le (by simp)).contMDiffAt.comp (0, 0)
        (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt
    have h₂ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ γ z.2) (0, 0) :=
      hγ_c2.comp (0, 0) (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt
    exact ((ContMDiffSMul.contMDiff_smul (I := I_G) (I' := I) (G := G) (M := M) (n := ∞)).of_le
      (by simp)).contMDiffAt.comp (0, 0) (h₁.prodMk h₂)
  have hS_min : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (minSmoothness ℝ 2)
      (fun z : ℝ × ℝ ↦ S z.1 z.2) (0, 0) := by rwa [minSmoothness_of_isRCLikeNormedField]
  let c : ℝ → M := fun t ↦ S t 0
  let V : ∀ t, TangentSpace I (c t) := fun t ↦ curveVelocity I (S t) 0
  have hV_eq (t : ℝ) :
      V t = mfderiv I I (mulInvariantExp (t • ξ) • ·) (γ 0) (curveVelocity I γ 0) := by
    have hmap := curveVelocityWithin_map (s := Set.univ)
      ((hiso (mulInvariantExp (t • ξ))).contMDiff.mdifferentiableAt (by simp))
      uniqueDiffWithinAt_univ (hγ_c2.mdifferentiableAt two_ne_zero).mdifferentiableWithinAt
    simpa only [curveVelocityWithin_univ, V, S, Function.comp_def] using hmap
  have hconst : (fun t ↦ g (c t) (V t) (V t)) =
      fun _ ↦ g (γ 0) (curveVelocity I γ 0) (curveVelocity I γ 0) := by
    funext t; rw [hV_eq t]; exact (hiso (mulInvariantExp (t • ξ))).apply_mfderiv (γ 0) _ _
  have hc_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I c 0 :=
    (((ContMDiffSMul.contMDiff_smul_const (I := I_G) (I' := I) (n := ∞) (γ 0)).comp
      hexp).mdifferentiableAt (by simp))
  have hVcoord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) c V (c 0)) 0 :=
    hS.differentiableAt_sectionCoord_curveVelocity_snd
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (c 0))
  have hprod := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.hasDerivAt_apply_alongCurve hc_diff hVcoord hVcoord
  rw [hconst] at hprod
  have hsum_zero := hprod.unique (hasDerivAt_const 0 _)
  rw [g.apply_comm (c 0) (V 0) (alongCurve g.leviCivitaConnection c V 0)] at hsum_zero
  have halong_zero : g (c 0) (alongCurve g.leviCivitaConnection c V 0) (V 0) = 0 := by linarith
  have hswap := (alongCurve_curveVelocity_comm g.leviCivitaConnection
    ((isTorsionFree_iff_torsion_eq_zero _).2 g.isLeviCivitaConnection_leviCivitaConnection.torsion)
    (f := S) (u := 0) (v := 0) hS_min).symm
  have htime (q : ℝ) : curveVelocity I (fun t ↦ S t q) 0 = X (S 0 q) := by
    have hcurve := isMIntegralCurve_mulInvariantExp_smul_smul (I := I_G) (I' := I) ξ (γ q) 0
    simpa only [curveVelocityWithin_univ, S, X] using
      curveVelocityWithin_eq_of_hasMFDerivWithinAt hcurve.hasMFDerivWithinAt uniqueDiffWithinAt_univ
  have hS0 : S 0 = γ := funext fun q ↦ by simp [S]
  have hS0_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I (S 0) 0 := by
    rw [hS0]; exact hγ_c2.mdifferentiableAt two_ne_zero
  have hpull := alongCurve_pullback g.leviCivitaConnection (S 0) X
    (hasMFDerivAt_curveVelocity hS0_diff) (hX.mdifferentiableAt (by simp))
  rw [show alongCurve g.leviCivitaConnection c V 0 =
      alongCurve g.leviCivitaConnection (S 0) (fun q ↦ curveVelocity I (fun t ↦ S t q) 0) 0 from
      hswap,
    funext htime, hpull] at halong_zero
  have hmk : TotalSpace.mk' E (S 0 0) (curveVelocity I (S 0) 0) = TotalSpace.mk' E x u := by
    rw [congrArg (fun f : ℝ → M ↦ TotalSpace.mk' E (f 0) (curveVelocity I f 0)) hS0]; exact hinit
  exact (congrArg (fun z : TangentBundle I M ↦ g z.proj (g.leviCivitaConnection X z.proj z.2) z.2)
    hmk).symm.trans halong_zero

/-- **Automatic infinitesimal transitivity on Lindelöf Lie groups.** By Sard's theorem, for any
smooth transitive action of a Lindelöf boundaryless finite-dimensional Lie group `G` on `M`, the
fundamental vector fields span `T_x M` at every `x : M`. -/
theorem span_fundamentalVectorField_eq_top_of_lindelofSpace
    [I_G.Boundaryless] [LindelofSpace G] [MulAction.IsPretransitive G M] (x : M) :
    Submodule.span ℝ (Set.range fun ξ : GroupLieAlgebra I_G G ↦
      fundamentalVectorField I ξ x) = ⊤ := by
  have : Nonempty M := ⟨x⟩
  have : CompleteSpace E_G := FiniteDimensional.completeSpace ℝ E_G
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let orb : G → M := (· • x)
  have horb : ContMDiff I_G I ∞ orb := ContMDiffSMul.contMDiff_smul_const x
  obtain ⟨y, hy⟩ := (horb.dense_isRegularValue (by simp)).nonempty
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G x y
  have hy_reg : IsRegularValue I_G I orb y := hy
  have hsurj : Surjective (mfderiv I_G I orb a) :=
    isRegularPoint_iff.mp (hy_reg.isRegularPoint ha)
  have htop_ax : (InfinitesimalAction.fundamental I_G G I M).orbitTangent (a • x) = ⊤ := by
    rw [← range_mfderiv_smul_const (I := I_G) (I' := I) x a]
    exact LinearMap.range_eq_top.mpr hsurj
  have hspan_ax : Submodule.span ℝ (Set.range fun ξ : GroupLieAlgebra I_G G ↦
      fundamentalVectorField I ξ (a • x)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v ∈ (InfinitesimalAction.fundamental I_G G I M).orbitTangent (a • x) := by
      rw [htop_ax]; trivial
    obtain ⟨ξ, hξ⟩ :=
      ((InfinitesimalAction.fundamental I_G G I M).mem_orbitTangent_iff (a • x)).mp hv
    rw [InfinitesimalAction.fundamental_apply] at hξ
    rw [← hξ]; exact Submodule.subset_span ⟨ξ, rfl⟩
  exact span_fundamentalVectorField_eq_top_of_isPretransitive hspan_ax x

/-- **Completeness of compact manifolds under spanning isometric Lie group actions.** -/
theorem isPseudoGeodesicComplete_of_compact_spanning_lieAction
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (hiso : ∀ a : G, g.IsLocalIsometry g (a • ·))
    (hspan : ∀ x : M, Submodule.span ℝ (Set.range fun ξ : GroupLieAlgebra I_G G ↦
      fundamentalVectorField I ξ x) = ⊤) :
    g.IsPseudoGeodesicComplete ∧
      ∃ gbar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
        g.IsGeodesicEnergyFirstIntegral gbar ∧
        ∀ (p : M) (v : TangentSpace I p),
          ∃ K : Set (TangentBundle I M), IsCompact K ∧
            ∀ t : ℝ, curveVelocityLift I (g.maximalPseudoGeodesic p v) t ∈ K := by
  let b := Module.finBasis ℝ (GroupLieAlgebra I_G G)
  let X_i (i : _) : ∀ y : M, TangentSpace I y := fundamentalVectorField I (b i)
  have hkill_sm : ∀ i, ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (X_i i x)) :=
    fun i ↦ contMDiff_fundamentalVectorField (I := I_G) (I' := I) (m := ∞) (n := ∞) (by simp) (b i)
  have hkill : ∀ i, g.IsKillingField g.leviCivitaConnection (fundamentalVectorField I (b i)) :=
    fun i ↦ isKillingField_fundamentalVectorField hiso (b i)
  obtain ⟨hcomp, gbar, _, hconst, hbnd⟩ :=
    isPseudoGeodesicComplete_and_bounded_of_compact_spanning_killing hkill_sm hkill
      (span_fundamentalVectorField_finBasis hspan)
  exact ⟨hcomp, gbar, hconst, hbnd⟩

/-- **Marsden's theorem for transitive isometric Lie group actions.** Every compact boundaryless
Hausdorff pseudo-Riemannian manifold `(M, g)` admitting a smooth transitive action by local
isometries of a Lindelöf boundaryless finite-dimensional Lie group `G` is geodesically complete and
admits a smooth Riemannian metric whose energy is a first integral of the geodesic flow. -/
theorem isPseudoGeodesicComplete_of_compact_transitive_lieAction
    [I_G.Boundaryless] [LindelofSpace G] [MulAction.IsPretransitive G M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (hiso : ∀ a : G, g.IsLocalIsometry g (a • ·)) :
    g.IsPseudoGeodesicComplete ∧
      ∃ gbar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
        g.IsGeodesicEnergyFirstIntegral gbar ∧
        ∀ (p : M) (v : TangentSpace I p),
          ∃ K : Set (TangentBundle I M), IsCompact K ∧
            ∀ t : ℝ, curveVelocityLift I (g.maximalPseudoGeodesic p v) t ∈ K :=
  isPseudoGeodesicComplete_of_compact_spanning_lieAction hiso
    (span_fundamentalVectorField_eq_top_of_lindelofSpace (I_G := I_G) (G := G))

end LieActionKilling

section CompactLieGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K]

/-- On a smooth Lie group `K`, a nondegenerate metric `g` has left translations as local isometries
iff left-invariant vector fields have constant `g`-pairings equal to their pairing at `1`. -/
theorem isLocalIsometry_mul_left_iff (g : ContMDiffNondegenerateMetric (I := I) (M := K)) :
    (∀ k : K, g.IsLocalIsometry g (k * ·)) ↔
      ∀ (x : K) (a c : TangentSpace I (1 : K)),
        g x (mulInvariantVectorField a x) (mulInvariantVectorField c x) = g 1 a c := by
  have : ContMDiffMul I 1 K := ContMDiffMul.of_le (n := ∞) (by simp)
  constructor
  · intro hL x a c
    have hx := (hL x).apply_mfderiv 1 a c
    have key : ∀ y : K, y = x →
        g y (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
          g x (mulInvariantVectorField a x) (mulInvariantVectorField c x) := by rintro _ rfl; rfl
    exact (key (x * 1) (mul_one x)).symm.trans hx
  · intro hL k
    refine ⟨contMDiff_mul_left, fun x ↦ (Diffeomorph.smul I I ∞ k).isInvertible_mfderiv (by simp),
      fun x v w ↦ ?_⟩
    obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
    obtain ⟨c, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
    rw [mfderiv_mul_left_mulInvariantVectorField, mfderiv_mul_left_mulInvariantVectorField,
      hL, hL]

variable [FiniteDimensional ℝ E]

/-- On a boundaryless smooth Lie group `K` with a left-invariant nondegenerate metric `g`, every
right-invariant vector field `mulRightInvariantVectorField ξ` is a Killing field of `g`. -/
theorem isKillingField_mulRightInvariantVectorField [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := K)}
    (hL : ∀ k : K, g.IsLocalIsometry g (k * ·)) (ξ : GroupLieAlgebra I K) :
    g.IsKillingField g.leviCivitaConnection (mulRightInvariantVectorField ξ) := by
  rw [← TauCeti.fundamentalVectorField_eq_mulRightInvariantVectorField]
  exact isKillingField_fundamentalVectorField hL ξ

/-- **Completeness of left-invariant pseudo-Riemannian metrics on compact Lie groups.** Every
left-invariant smooth nondegenerate metric `g` of arbitrary signature on a compact boundaryless
Lie group `K` is geodesically complete and admits a smooth Riemannian metric whose quadratic energy
is a first integral of the geodesic flow of `g`. -/
theorem isPseudoGeodesicComplete_leftInvariant_of_compactSpace [I.Boundaryless] [CompactSpace K]
    {g : ContMDiffNondegenerateMetric (I := I) (M := K)}
    (hL : ∀ k : K, g.IsLocalIsometry g (k * ·)) :
    g.IsPseudoGeodesicComplete ∧
      ∃ gbar : ContMDiffRiemannianMetric I ∞ E (fun x : K ↦ TangentSpace I x),
        g.IsGeodesicEnergyFirstIntegral gbar ∧
        ∀ (p : K) (v : TangentSpace I p),
          ∃ C : Set (TangentBundle I K), IsCompact C ∧
            ∀ t : ℝ, curveVelocityLift I (g.maximalPseudoGeodesic p v) t ∈ C := by
  have : T2Space K := I.t2Space_of_lieGroup ∞
  have : ContMDiffMul I 1 K := ContMDiffMul.of_le (n := ∞) (by simp)
  have hspan₁ : Submodule.span ℝ (Set.range fun ξ : GroupLieAlgebra I K ↦
      fundamentalVectorField I ξ (1 : K)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    refine Submodule.subset_span ⟨v, ?_⟩
    exact (congrFun (TauCeti.fundamentalVectorField_eq_mulRightInvariantVectorField
      (I := I) v) (1 : K)).trans (mulRightInvariantVectorField_one v)
  exact isPseudoGeodesicComplete_of_compact_spanning_lieAction (G := K) hL
    (span_fundamentalVectorField_eq_top_of_isPretransitive hspan₁)

end CompactLieGroup
end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace PseudoRiemannian
open TauCeti.Manifold
section LeftInvariantWitness

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- For any symmetric nondegenerate bilinear form `b` on `T₁K` of a compact boundaryless Lie group
`K`, `leftInvariantNondegenerateMetric b hsymm hnd` is geodesically complete. -/
theorem isPseudoGeodesicComplete_leftInvariantNondegenerateMetric_of_compactSpace
    {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace K]
    [ChartedSpace H K] [Group K] [LieGroup I ∞ K] [CompactSpace K]
    (b : TangentSpace I (1 : K) →L[ℝ] TangentSpace I (1 : K) →L[ℝ] ℝ)
    (hsymm : b.toBilinForm.IsSymm) (hnd : b.toBilinForm.Nondegenerate) :
    (leftInvariantNondegenerateMetric b hsymm hnd).IsPseudoGeodesicComplete := by
  refine (ContMDiffNondegenerateMetric.isPseudoGeodesicComplete_leftInvariant_of_compactSpace
    ?_).1
  rw [ContMDiffNondegenerateMetric.isLocalIsometry_mul_left_iff]
  intro x a c
  rw [leftInvariantNondegenerateMetric_mulInvariantVectorField,
    leftInvariantNondegenerateMetric_one]

/-! ### 6. Concrete Lorentzian witness on the compact Lie group `Circle × Circle` -/

/-- The Lorentzian signature `(1, 1)` continuous bilinear form
`(u, v) ↦ u.1 0 * v.1 0 - u.2 0 * v.2 0` on the Lie algebra `T₁(Circle × Circle)`. -/
def torusLorentzianBilin :
    TangentSpace ((𝓡 1).prod (𝓡 1)) (1 : Circle × Circle) →L[ℝ]
      TangentSpace ((𝓡 1).prod (𝓡 1)) (1 : Circle × Circle) →L[ℝ] ℝ :=
  let p₁L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ] ℝ :=
    { toFun u := u.1 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let p₂L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ] ℝ :=
    { toFun u := u.2 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  p₁L.toContinuousLinearMap.smulRight p₁L.toContinuousLinearMap -
    p₂L.toContinuousLinearMap.smulRight p₂L.toContinuousLinearMap

@[simp]
theorem torusLorentzianBilin_apply
    (u v : TangentSpace ((𝓡 1).prod (𝓡 1)) (1 : Circle × Circle)) :
    torusLorentzianBilin u v =
      (u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).1 0 *
        (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).1 0 -
      (u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).2 0 *
        (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).2 0 := by
  rfl

/-- Symmetry of `torusLorentzianBilin`. -/
theorem isSymm_torusLorentzianBilin : torusLorentzianBilin.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, torusLorentzianBilin_apply]; ring⟩

/-- Nondegeneracy of `torusLorentzianBilin`. -/
theorem nondegenerate_torusLorentzianBilin : torusLorentzianBilin.toBilinForm.Nondegenerate := by
  have hleft : ∀ u, (∀ v, torusLorentzianBilin.toBilinForm u v = 0) → u = 0 := by
    intro u hu
    let u' : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := u
    let w : TangentSpace ((𝓡 1).prod (𝓡 1)) (1 : Circle × Circle) := (u'.1, -u'.2)
    have htest : torusLorentzianBilin u w = 0 := hu w
    rw [torusLorentzianBilin_apply] at htest
    change u'.1 0 * u'.1 0 - u'.2 0 * (-u'.2) 0 = 0 at htest
    simp only [PiLp.neg_apply, mul_neg, sub_neg_eq_add] at htest
    have hu1 : u'.1 0 = 0 := by nlinarith [mul_self_nonneg (u'.1 0), mul_self_nonneg (u'.2 0)]
    have hu2 : u'.2 0 = 0 := by nlinarith [mul_self_nonneg (u'.1 0), mul_self_nonneg (u'.2 0)]
    change u' = 0
    ext i <;> fin_cases i
    · exact hu1
    · exact hu2
  exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ (isSymm_torusLorentzianBilin.eq v u).trans (hv u)⟩

/-- Concrete left-invariant Lorentzian metric of signature `(1, 1)` on `Circle × Circle`. -/
def torusLorentzianMetric :
    ContMDiffNondegenerateMetric (I := (𝓡 1).prod (𝓡 1)) (M := Circle × Circle) :=
  leftInvariantNondegenerateMetric (I := (𝓡 1).prod (𝓡 1)) (G := Circle × Circle)
    torusLorentzianBilin isSymm_torusLorentzianBilin nondegenerate_torusLorentzianBilin

/-- **Non-vacuity and completeness of the Lorentzian compact Lie group witness.** On the nontrivial
compact Lie group `Circle × Circle`, `torusLorentzianMetric` is geodesically complete (and
lightlike geodesically complete) while genuinely indefinite at every point: every tangent space
contains spacelike, timelike, and nonzero lightlike vectors. -/
theorem isPseudoGeodesicComplete_torusLorentzianMetric :
    Nontrivial (Circle × Circle) ∧
      torusLorentzianMetric.IsPseudoGeodesicComplete ∧
      torusLorentzianMetric.IsLightlikeGeodesicComplete ∧
      ∀ x : Circle × Circle,
        (∃ v, torusLorentzianMetric.IsSpacelikeAt x v) ∧
        (∃ v, torusLorentzianMetric.IsTimelikeAt x v) ∧
        (∃ v, v ≠ 0 ∧ torusLorentzianMetric.IsNullAt x v) := by
  have hnt : Nontrivial (Circle × Circle) :=
    ⟨(Circle.exp Real.pi, 1), (1, 1), fun h ↦ Circle.exp_pi_ne_one (Prod.mk.inj h).1⟩
  have hcomp : torusLorentzianMetric.IsPseudoGeodesicComplete :=
    isPseudoGeodesicComplete_leftInvariantNondegenerateMetric_of_compactSpace
      torusLorentzianBilin isSymm_torusLorentzianBilin nondegenerate_torusLorentzianBilin
  refine ⟨hnt, hcomp, hcomp.isLightlikeGeodesicComplete, fun x ↦ ?_⟩
  have : ContMDiffMul ((𝓡 1).prod (𝓡 1)) 1 (Circle × Circle) :=
    ContMDiffMul.of_le (n := ∞) (by simp)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let vPos : TangentSpace ((𝓡 1).prod (𝓡 1)) (1 : Circle × Circle) := (e₀, 0)
  let vNeg : TangentSpace ((𝓡 1).prod (𝓡 1)) (1 : Circle × Circle) := (0, e₀)
  let vNull : TangentSpace ((𝓡 1).prod (𝓡 1)) (1 : Circle × Circle) := (e₀, e₀)
  refine ⟨⟨mulInvariantVectorField vPos x, ?_⟩, ⟨mulInvariantVectorField vNeg x, ?_⟩,
    ⟨mulInvariantVectorField vNull x, ?_, ?_⟩⟩
  · rw [ContMDiffNondegenerateMetric.isSpacelikeAt_iff, torusLorentzianMetric,
      leftInvariantNondegenerateMetric_mulInvariantVectorField, torusLorentzianBilin_apply]
    simp [vPos, e₀]
  · rw [ContMDiffNondegenerateMetric.isTimelikeAt_iff, torusLorentzianMetric,
      leftInvariantNondegenerateMetric_mulInvariantVectorField, torusLorentzianBilin_apply]
    simp [vNeg, e₀]
  · intro h0
    have hv : vNull = 0 := by
      have h1 := congrArg (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (x⁻¹ * ·) x) h0
      rw [map_zero, mfderiv_mul_left_mulInvariantVectorField, inv_mul_cancel,
        mulInvariantVectorField_one] at h1
      exact h1
    have h00 : (1 : ℝ) = 0 :=
      congrArg (fun u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ u.1 0) hv
    norm_num at h00
  · rw [ContMDiffNondegenerateMetric.isNullAt_iff, torusLorentzianMetric,
      leftInvariantNondegenerateMetric_mulInvariantVectorField, torusLorentzianBilin_apply]
    simp [vNull, e₀]

end LeftInvariantWitness
end PseudoRiemannian
