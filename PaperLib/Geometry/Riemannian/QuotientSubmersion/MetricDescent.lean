/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.QuotientSubmersion.Manifold
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Descent of G-Invariant Riemannian Metrics along Quotient Submersions

Given a smooth action of a finite-dimensional real Lie group `G` on a finite-dimensional smooth
Hausdorff boundaryless manifold `M` equipped with a `G`-invariant `C^n` Riemannian metric, and a
smooth quotient manifold structure on `M / G` making the orbit projection `π : M → M / G` a `C^∞`
submersion, this module constructs the descended `C^n` Riemannian metric on `M / G`, proves that
`π` is a Riemannian submersion, establishes uniqueness of the quotient metric, and proves
horizontality and projection compatibility for Riemannian gradients.

## Main declarations

- `TauCeti.Manifold.IsInvariantRiemannianMetric`,
  `TauCeti.Manifold.isInvariantRiemannianMetric_def`,
  `TauCeti.Manifold.isInvariantRiemannianMetric_iff_norm`: characterization of `G`-invariant
  Riemannian metrics.
- `TauCeti.Manifold.quotientRiemannianMetric`,
  `TauCeti.Manifold.quotientRiemannianMetric_inner_horizontal`: descended `C^n` Riemannian metric
  on `M / G` (`n : ℕ∞ω`).
- `TauCeti.Manifold.isRiemannianSubmersion_quotientMk`,
  `TauCeti.Manifold.isRiemannianSubmersion_quotientMkWithMetric`,
  `TauCeti.Manifold.quotientRiemannianMetric_unique`: Riemannian submersion theorem and uniqueness
  of the quotient metric.
- `TauCeti.Manifold.mgradient_quotient_comp`,
  `TauCeti.Manifold.mfderiv_mgradient_quotient_comp`,
  `TauCeti.Manifold.norm_mgradient_quotient_comp`,
  `TauCeti.Manifold.mgradient_invariant_mem_horizontal`: gradient horizontality and projection.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix Real Topology

namespace TauCeti.Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. G-Invariant Riemannian Metrics -/

section InvariantMetric

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  (G M : Type*) [Monoid G] [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]

/-- A Riemannian metric on a `G`-manifold `M` is `G`-invariant if left multiplication by every
`g : G` preserves tangent inner products:
`⟪d(g • ·)_x u, d(g • ·)_x v⟫ = ⟪u, v⟫` for all `g : G`, `x : M`, and `u, v ∈ T_x M`. -/
def IsInvariantRiemannianMetric : Prop :=
  ∀ (g : G) (x : M) (u v : TangentSpace I' x),
    inner ℝ (mfderiv I' I' (fun y : M ↦ g • y) x u)
      (mfderiv I' I' (fun y : M ↦ g • y) x v) = inner ℝ u v

/-- Definitional unfolding of `IsInvariantRiemannianMetric`. -/
theorem isInvariantRiemannianMetric_def :
    IsInvariantRiemannianMetric I' G M ↔
      ∀ (g : G) (x : M) (u v : TangentSpace I' x),
        inner ℝ (mfderiv I' I' (fun y : M ↦ g • y) x u)
          (mfderiv I' I' (fun y : M ↦ g • y) x v) = inner ℝ u v := by
  rw [IsInvariantRiemannianMetric]

/-- A Riemannian metric on `M` is `G`-invariant if and only if every action map preserves all
tangent vector norms. -/
theorem isInvariantRiemannianMetric_iff_norm :
    IsInvariantRiemannianMetric I' G M ↔
      ∀ (g : G) (x : M) (u : TangentSpace I' x),
        ‖mfderiv I' I' (fun y : M ↦ g • y) x u‖ = ‖u‖ := by
  refine ⟨fun h g x u ↦ ?_, fun h g x u v ↦ ?_⟩
  · rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h g x u u]
  · have hpol (z : M) (a b : TangentSpace I' z) :
        inner ℝ a b = (‖a + b‖ ^ 2 - ‖a - b‖ ^ 2) / 4 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_add_right,
        inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm b a]
      ring
    have hadd : ‖mfderiv I' I' (fun y : M ↦ g • y) x u +
        mfderiv I' I' (fun y : M ↦ g • y) x v‖ = ‖u + v‖ := by
      rw [← map_add]; exact h g x (u + v)
    have hsub : ‖mfderiv I' I' (fun y : M ↦ g • y) x u -
        mfderiv I' I' (fun y : M ↦ g • y) x v‖ = ‖u - v‖ := by
      rw [← map_sub]; exact h g x (u - v)
    have hpol₁ := hpol (g • x) (mfderiv I' I' (fun y : M ↦ g • y) x u)
      (mfderiv I' I' (fun y : M ↦ g • y) x v)
    have hpol₂ := hpol x u v
    rw [hpol₁, hpol₂, hadd, hsub]

end InvariantMetric

/-! ### 2. Horizontal Lift and Metric Descent -/

section HorizontalCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (G : Type*) [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  [ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M)]

variable (E) in
private noncomputable def restrictedSubmersionDeriv (x : M) :
    (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) x).kerᗮ →L[ℝ]
      TangentSpace (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M) x) :=
  (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x).comp
    (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) x).kerᗮ.subtypeL

variable {G I'}

private lemma restrictedSubmersionDeriv_bijective [FiniteDimensional ℝ E']
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M))) (x : M) :
    Bijective (restrictedSubmersionDeriv E G I' x) := by
  let _ : FiniteDimensional ℝ (TangentSpace I' x) := inferInstanceAs (FiniteDimensional ℝ E')
  let D := mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_ker : (v : TangentSpace I' x) ∈ D.ker := hv
    have hv_orth : (v : TangentSpace I' x) ∈ D.kerᗮ := v.2
    have hbot : (v : TangentSpace I' x) ∈ (⊥ : Submodule ℝ (TangentSpace I' x)) := by
      rw [← D.ker.inf_orthogonal_eq_bot]
      exact ⟨hv_ker, hv_orth⟩
    exact Subtype.ext ((Submodule.mem_bot ℝ).1 hbot)
  · intro w
    obtain ⟨u, rfl⟩ := hsub.surjective_mfderiv (by simp) x w
    let v : D.kerᗮ := ⟨D.kerᗮ.starProjection u, by simp⟩
    refine ⟨v, ?_⟩
    have hsum : D.ker.starProjection u + D.kerᗮ.starProjection u = u :=
      Submodule.starProjection_add_starProjection_orthogonal u
    have hker : D (D.ker.starProjection u) = 0 :=
      LinearMap.mem_ker.1 (by simp)
    calc restrictedSubmersionDeriv E G I' x v
        = D (D.kerᗮ.starProjection u) := rfl
      _ = D (D.ker.starProjection u) + D (D.kerᗮ.starProjection u) := by rw [hker, zero_add]
      _ = D (D.ker.starProjection u + D.kerᗮ.starProjection u) := (map_add _ _ _).symm
      _ = D u := by rw [hsum]

private noncomputable def restrictedSubmersionEquiv [FiniteDimensional ℝ E']
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M))) (x : M) :
    (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) x).kerᗮ ≃L[ℝ]
      TangentSpace (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M) x) :=
  (LinearEquiv.ofBijective (restrictedSubmersionDeriv E G I' x).toLinearMap
    (restrictedSubmersionDeriv_bijective hsub x)).toContinuousLinearEquiv

private noncomputable def horizontalLiftAt [FiniteDimensional ℝ E']
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M))) (x : M) :
    TangentSpace (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M) x) →L[ℝ]
      TangentSpace I' x :=
  (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) x).kerᗮ.subtypeL.comp
    (restrictedSubmersionEquiv hsub x).symm.toContinuousLinearMap

private lemma horizontalLiftAt_mem_orthogonal [FiniteDimensional ℝ E']
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M))) (x : M)
    (v : TangentSpace (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M) x)) :
    horizontalLiftAt hsub x v ∈
      (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) x).kerᗮ :=
  Subtype.coe_prop _

private lemma mfderiv_horizontalLiftAt [FiniteDimensional ℝ E']
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M))) (x : M)
    (v : TangentSpace (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M) x)) :
    mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x
      (horizontalLiftAt hsub x v) = v := by
  change restrictedSubmersionEquiv hsub x ((restrictedSubmersionEquiv hsub x).symm v) = v
  exact (restrictedSubmersionEquiv hsub x).apply_symm_apply v

private lemma eq_horizontalLiftAt_of_mem_of_mfderiv_eq [FiniteDimensional ℝ E']
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M))) (x : M)
    {u : TangentSpace I' x}
    {v : TangentSpace (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M) x)}
    (hu : u ∈ (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) x).kerᗮ)
    (hdu : mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) x u = v) :
    u = horizontalLiftAt hsub x v := by
  let _ : FiniteDimensional ℝ (TangentSpace I' x) := inferInstanceAs (FiniteDimensional ℝ E')
  let D := mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x
  let w := horizontalLiftAt hsub x v
  have hw_orth : w ∈ D.kerᗮ := horizontalLiftAt_mem_orthogonal hsub x v
  have hdiff_ker : u - w ∈ D.ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hdu,
      mfderiv_horizontalLiftAt hsub x v, sub_self]
  have hdiff_orth : u - w ∈ D.kerᗮ := D.kerᗮ.sub_mem hu hw_orth
  have hbot : u - w ∈ (⊥ : Submodule ℝ (TangentSpace I' x)) := by
    rw [← D.ker.inf_orthogonal_eq_bot]
    exact ⟨hdiff_ker, hdiff_orth⟩
  exact sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 hbot)

private noncomputable def horizontalLiftOut [FiniteDimensional ℝ E']
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (q : MulAction.orbitRel.Quotient G M) :
    TangentSpace (𝓘(ℝ, QuotientModel E E')) q →L[ℝ] TangentSpace I' q.out :=
  (horizontalLiftAt hsub q.out).comp
    ((tangentSpaceCastModel (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M) q.out)).symm.toContinuousLinearMap.comp
      (tangentSpaceCastModel (𝓘(ℝ, QuotientModel E E')) q).toContinuousLinearMap)

private lemma horizontalLiftOut_apply [FiniteDimensional ℝ E']
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (q : MulAction.orbitRel.Quotient G M)
    (v : TangentSpace (𝓘(ℝ, QuotientModel E E')) q) :
    horizontalLiftOut hsub q v = horizontalLiftAt hsub q.out v := rfl

private noncomputable def quotientInner [FiniteDimensional ℝ E']
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (q : MulAction.orbitRel.Quotient G M) :
    TangentSpace (𝓘(ℝ, QuotientModel E E')) q →L[ℝ]
      TangentSpace (𝓘(ℝ, QuotientModel E E')) q →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (horizontalLiftOut hsub q)).comp
    ((innerSL ℝ (E := TangentSpace I' q.out)).comp (horizontalLiftOut hsub q))

private lemma quotientInner_apply [FiniteDimensional ℝ E']
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (q : MulAction.orbitRel.Quotient G M)
    (v w : TangentSpace (𝓘(ℝ, QuotientModel E E')) q) :
    quotientInner hsub q v w =
      inner ℝ (horizontalLiftAt hsub q.out v) (horizontalLiftAt hsub q.out w) := by
  simp only [quotientInner, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    horizontalLiftOut_apply]
  rfl

end HorizontalCore

section ActionDerivHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] [ContMDiffConstSMul I' ∞ G M]

private lemma mdifferentiableAt_const_smul_act (g : G) (x : M) :
    MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
  (contMDiff_const_smul (I := I') (M := M) (n := ∞) g).mdifferentiableAt (by simp)

private lemma mfderiv_smul_comp_mfderiv_inv_smul (g : G) (x : M) :
    (mfderiv I' I' (fun y : M ↦ g • y) (g⁻¹ • x)).comp
        (mfderiv I' I' (fun y : M ↦ g⁻¹ • y) x) =
      ContinuousLinearMap.id ℝ (TangentSpace I' x) := by
  have hg : MDifferentiableAt I' I' (fun y : M ↦ g • y) (g⁻¹ • x) :=
    mdifferentiableAt_const_smul_act (I' := I') g (g⁻¹ • x)
  have hginv : MDifferentiableAt I' I' (fun y : M ↦ g⁻¹ • y) x :=
    mdifferentiableAt_const_smul_act (I' := I') g⁻¹ x
  have hcomp : (fun y : M ↦ g • y) ∘ (fun y : M ↦ g⁻¹ • y) = id :=
    funext fun y ↦ smul_inv_smul g y
  rw [← mfderiv_comp x hg hginv, hcomp, mfderiv_id]

private lemma mfderiv_quotientMk_comp_smul
    [ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M)]
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M))) (g : G) (x : M) (u : TangentSpace I' x) :
    (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) (g • x)
        (mfderiv I' I' (fun y : M ↦ g • y) x u) : QuotientModel E E') =
      (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x u :
        QuotientModel E E') := by
  have hg : MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
    mdifferentiableAt_const_smul_act (I' := I') g x
  have hπ : MDifferentiableAt I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) (g • x) :=
    (hsub.contMDiff.mdifferentiableAt (by simp))
  have hcomp : Quotient.mk (MulAction.orbitRel G M) ∘ (fun y : M ↦ g • y) =
      Quotient.mk (MulAction.orbitRel G M) :=
    funext fun y ↦ Quotient.sound (⟨g, rfl⟩ : MulAction.orbitRel G M (g • y) y)
  have hmf := DFunLike.congr_fun (mfderiv_comp x hπ hg) u
  rw [hcomp] at hmf
  exact hmf.symm

end ActionDerivHelpers

section EquivariantLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] [ContMDiffConstSMul I' ∞ G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  [ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M)]

omit [FiniteDimensional ℝ E'] in
private lemma mfderiv_smul_mem_orthogonal_ker
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M) (g : G) (x : M) {u : TangentSpace I' x}
    (hu : u ∈ (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) x).kerᗮ) :
    mfderiv I' I' (fun y : M ↦ g • y) x u ∈
      (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) (g • x)).kerᗮ := by
  intro w hw
  let w' : TangentSpace I' x := mfderiv I' I' (fun y : M ↦ g⁻¹ • y) (g • x) w
  have hw'_ker : w' ∈ (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) x).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hπinv := mfderiv_quotientMk_comp_smul hsub g⁻¹ (g • x) w
    have haux : ∀ {z : M} (hz : z = x) (v : E'),
        (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) z v :
          QuotientModel E E') =
          (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x v :
            QuotientModel E E') := by
      rintro z rfl v
      rfl
    have hgx : g⁻¹ • (g • x) = x := inv_smul_smul g x
    have hπinv' : (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
          (Quotient.mk (MulAction.orbitRel G M)) (g⁻¹ • (g • x)) (w' : E') :
          QuotientModel E E') =
        (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M))
          (g • x) w : QuotientModel E E') := hπinv
    rw [haux hgx w'] at hπinv'
    have h0 : (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M))
        (g • x) w : QuotientModel E E') = 0 := LinearMap.mem_ker.1 hw
    exact hπinv'.trans h0
  have hrec : mfderiv I' I' (fun y : M ↦ g • y) x w' = w := by
    have hcomp := DFunLike.congr_fun
      (mfderiv_smul_comp_mfderiv_inv_smul (I' := I') g (g • x)) w
    have haux2 : ∀ {z : M} (hz : z = x)
        (v : TangentSpace I' z) (v' : TangentSpace I' x), (v : E') = (v' : E') →
        (mfderiv I' I' (fun y : M ↦ g • y) z v : E') =
          (mfderiv I' I' (fun y : M ↦ g • y) x v' : E') := by
      rintro z rfl v v' hv
      change v = v' at hv
      rw [hv]
    have hgx : g⁻¹ • (g • x) = x := inv_smul_smul g x
    change (mfderiv I' I' (fun y : M ↦ g • y) x w' : E') = (w : E')
    rw [← haux2 hgx (mfderiv I' I' (fun y : M ↦ g⁻¹ • y) (g • x) w) w' rfl]
    exact hcomp
  calc inner ℝ w (mfderiv I' I' (fun y : M ↦ g • y) x u)
      = inner ℝ (mfderiv I' I' (fun y : M ↦ g • y) x w')
          (mfderiv I' I' (fun y : M ↦ g • y) x u) := by rw [hrec]
    _ = inner ℝ w' u := hinv g x w' u
    _ = 0 := hu w' hw'_ker

private lemma mfderiv_smul_horizontalLiftAt
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M) (g : G) (x : M) (v : QuotientModel E E') :
    mfderiv I' I' (fun y : M ↦ g • y) x (horizontalLiftAt hsub x v) =
      horizontalLiftAt hsub (g • x) v := by
  refine eq_horizontalLiftAt_of_mem_of_mfderiv_eq hsub (g • x)
    (mfderiv_smul_mem_orthogonal_ker hsub hinv g x
      (horizontalLiftAt_mem_orthogonal hsub x v)) ?_
  rw [mfderiv_quotientMk_comp_smul hsub g x]
  exact mfderiv_horizontalLiftAt hsub x v

private lemma inner_horizontalLiftAt_eq_of_mk_eq
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M)
    {x y : M} (hxy : Quotient.mk (MulAction.orbitRel G M) x =
      Quotient.mk (MulAction.orbitRel G M) y) (v w : QuotientModel E E') :
    inner ℝ (horizontalLiftAt hsub x v) (horizontalLiftAt hsub x w) =
      inner ℝ (horizontalLiftAt hsub y v) (horizontalLiftAt hsub y w) := by
  obtain ⟨g, hg⟩ := Quotient.exact hxy
  dsimp only at hg
  subst hg
  rw [← mfderiv_smul_horizontalLiftAt hsub hinv g y v,
    ← mfderiv_smul_horizontalLiftAt hsub hinv g y w, hinv g y]

private lemma quotientInner_eq_of_mk
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M) (x : M)
    (v w : TangentSpace (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M) x)) :
    quotientInner hsub (Quotient.mk (MulAction.orbitRel G M) x) v w =
      inner ℝ (horizontalLiftAt hsub x v) (horizontalLiftAt hsub x w) := by
  rw [quotientInner_apply]
  exact inner_horizontalLiftAt_eq_of_mk_eq hsub hinv (Quotient.out_eq _) v w

private lemma contMDiffAt_matrix_det {EB HB N ι : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace N] [ChartedSpace HB N]
    {n : ℕ∞ω} {x₀ : N} [Fintype ι] [DecidableEq ι]
    {A : N → Matrix ι ι ℝ} (hA : ∀ i j, ContMDiffAt IB 𝓘(ℝ) n (fun x ↦ A x i j) x₀) :
    ContMDiffAt IB 𝓘(ℝ) n (fun x ↦ (A x).det) x₀ := by
  simp_rw [Matrix.det_apply']
  exact ContMDiffAt.sum fun σ _ ↦
    contMDiffAt_const.mul (ContMDiffAt.prod fun i _ ↦ hA _ _)

private lemma contMDiffAt_matrix_inv_entry {EB HB N ι : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace N] [ChartedSpace HB N]
    {n : ℕ∞ω} {x₀ : N} [Fintype ι] [DecidableEq ι]
    {A : N → Matrix ι ι ℝ} (hA : ∀ i j, ContMDiffAt IB 𝓘(ℝ) n (fun x ↦ A x i j) x₀)
    (hdet : (A x₀).det ≠ 0) (i j : ι) :
    ContMDiffAt IB 𝓘(ℝ) n (fun x ↦ (A x)⁻¹ i j) x₀ := by
  have hadj : ContMDiffAt IB 𝓘(ℝ) n (fun x ↦ (A x).adjugate i j) x₀ := by
    simp_rw [Matrix.adjugate_apply]
    refine contMDiffAt_matrix_det fun k l ↦ ?_
    by_cases hk : k = j
    · subst hk
      simpa [Matrix.updateRow_self] using contMDiffAt_const
    · simpa [Matrix.updateRow_ne hk] using hA k l
  have hdet_smooth : ContMDiffAt IB 𝓘(ℝ) n (fun x ↦ (A x).det) x₀ :=
    contMDiffAt_matrix_det hA
  have hinv_eq : (fun x ↦ (A x)⁻¹ i j) = fun x ↦ (A x).det⁻¹ * (A x).adjugate i j := by
    ext x
    simp [Matrix.inv_def, smul_eq_mul]
  rw [hinv_eq]
  exact (hdet_smooth.inv₀ hdet).mul hadj

end EquivariantLift

section MetricDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [IsCancelSMul G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  [ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M)]
  [IsManifold (𝓘(ℝ, QuotientModel E E')) ∞ (MulAction.orbitRel.Quotient G M)]
  [hQ1 : IsManifold (𝓘(ℝ, QuotientModel E E')) 1 (MulAction.orbitRel.Quotient G M)]

include I hQ1 in
private lemma contMDiff_quotientInner (n : ℕ∞ω) (hn : n ≤ ∞)
    [IsContMDiffRiemannianBundle I' n E' (fun x : M ↦ TangentSpace I' x)]
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M) :
    ContMDiff (𝓘(ℝ, QuotientModel E E'))
      ((𝓘(ℝ, QuotientModel E E')).prod 𝓘(ℝ, QuotientModel E E' →L[ℝ] QuotientModel E E' →L[ℝ] ℝ)) n
      (fun q ↦ TotalSpace.mk' (QuotientModel E E' →L[ℝ] QuotientModel E E' →L[ℝ] ℝ) q
        (quotientInner hsub q)) := by
  let _ : ContMDiffConstSMul I' ∞ G M :=
    ⟨fun g ↦ (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).comp
      (contMDiff_const.prodMk contMDiff_id)⟩
  intro q₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  rw [TauCeti.contMDiffAt_clm_apply]
  intro u
  rw [TauCeti.contMDiffAt_clm_apply]
  intro v
  let x₀ : M := q₀.out
  obtain ⟨U, hU, hqx₀, s, hsx₀, hs, hπs⟩ :=
    (hsub.isSubmersionAt x₀).exists_contMDiffOn_section
  have hq₀U : q₀ ∈ U := by simpa only [x₀, Quotient.out_eq] using hqx₀
  have hs_smooth : ContMDiffAt (𝓘(ℝ, QuotientModel E E')) I' ∞ s q₀ :=
    hs.contMDiffAt (hU.mem_nhds hq₀U)
  let e := trivializationAt (QuotientModel E E')
    (TangentSpace (𝓘(ℝ, QuotientModel E E'))) q₀
  have hq₀e : q₀ ∈ e.baseSet :=
    mem_baseSet_trivializationAt (QuotientModel E E')
      (TangentSpace (𝓘(ℝ, QuotientModel E E'))) q₀
  let τ : QuotientModel E E' → MulAction.orbitRel.Quotient G M →
      TangentBundle (𝓘(ℝ, QuotientModel E E')) (MulAction.orbitRel.Quotient G M) :=
    fun w q ↦ TotalSpace.mk' (QuotientModel E E') q (e.symm q w)
  have hτ_smooth (w : QuotientModel E E') :
      ContMDiffAt (𝓘(ℝ, QuotientModel E E')) (𝓘(ℝ, QuotientModel E E')).tangent ∞
        (τ w) q₀ :=
    (TauCeti.Manifold.contMDiffOn_symm_baseSet (I := 𝓘(ℝ, QuotientModel E E')) (e := e) w
      ).contMDiffAt (e.open_baseSet.mem_nhds hq₀e)
  let σ₂ (w : QuotientModel E E') (q : MulAction.orbitRel.Quotient G M) :
      TangentSpace I' (s q) :=
    mfderiv (𝓘(ℝ, QuotientModel E E')) I' s q (e.symm q w)
  have hσ_smooth (w : QuotientModel E E') :
      ContMDiffAt (𝓘(ℝ, QuotientModel E E')) I'.tangent ∞
        (fun q ↦ TotalSpace.mk' E' (s q) (σ₂ w q)) q₀ :=
    (hs_smooth.contMDiffAt_tangentMap le_rfl).comp q₀ (hτ_smooth w)
  let d := Module.finrank ℝ (GroupLieAlgebra I G)
  let b : Module.Basis (Fin d) ℝ (GroupLieAlgebra I G) :=
    Module.finBasis ℝ (GroupLieAlgebra I G)
  let k : Fin d → ∀ q, TangentSpace I' (s q) :=
    fun i q ↦ fundamentalVectorField I' (b i) (s q)
  let ξ : Fin d → MulAction.orbitRel.Quotient G M → TangentBundle I' M :=
    fun i q ↦ TotalSpace.mk' E' (s q) (k i q)
  have hξ_smooth (i : Fin d) :
      ContMDiffAt (𝓘(ℝ, QuotientModel E E')) I'.tangent ∞ (ξ i) q₀ := by
    have _ : IsManifold I 1 G := IsManifold.of_le (n := ∞) (by simp)
    have _ : IsManifold I' 1 M := IsManifold.of_le (n := ∞) (by simp)
    exact (TauCeti.contMDiff_fundamentalVectorField (I := I) (I' := I') (m := ∞) (n := ∞)
      (by simp) (b i) (s q₀)).comp q₀ hs_smooth
  let A : MulAction.orbitRel.Quotient G M → Matrix (Fin d) (Fin d) ℝ :=
    fun q i j ↦ inner ℝ (k i q) (k j q)
  have hA_smooth (i j : Fin d) :
      ContMDiffAt (𝓘(ℝ, QuotientModel E E')) 𝓘(ℝ) n (fun q ↦ A q i j) q₀ :=
    ContMDiffAt.inner_bundle (IM := 𝓘(ℝ, QuotientModel E E')) (IB := I') (F := E')
      (E := fun y : M ↦ TangentSpace I' y) (b := s)
      ((hξ_smooth i).of_le hn) ((hξ_smooth j).of_le hn)
  have hA_posDef (q : MulAction.orbitRel.Quotient G M) : (A q).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c hc ↦ ?_⟩
    · ext i j
      change ⟪k j q, k i q⟫_ℝ = ⟪k i q, k j q⟫_ℝ
      exact real_inner_comm _ _
    · have hlin : LinearIndependent ℝ (fun i : Fin d ↦ k i q) := by
        let ev := (InfinitesimalAction.fundamental I G I' M).eval (s q)
        have hinj : Injective ev := injective_eval_fundamental_of_isCancelSMul (I := I) (s q)
        have hlin_ev : LinearIndependent ℝ (fun i : Fin d ↦ ev (b i)) :=
          b.linearIndependent.map' ev (LinearMap.ker_eq_bot.2 hinj)
        simpa only [ev, k, InfinitesimalAction.eval_apply,
          InfinitesimalAction.fundamental_apply] using hlin_ev
      have hne : ∑ i : Fin d, c i • k i q ≠ 0 := by
        intro h0
        apply hc
        ext i
        exact (linearIndependent_iff'.1 hlin) Finset.univ c h0 i (Finset.mem_univ i)
      have hsq : dotProduct c (A q *ᵥ c) = ‖∑ i : Fin d, c i • k i q‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [A, real_inner_smul_left, real_inner_smul_right]
        ring
      simpa only [star_trivial, hsq] using pow_pos (norm_pos_iff.2 hne) 2
  have hdet0 : (A q₀).det ≠ 0 := (hA_posDef q₀).det_pos.ne'
  have hAinv_smooth (i j : Fin d) :
      ContMDiffAt (𝓘(ℝ, QuotientModel E E')) 𝓘(ℝ) n (fun q ↦ (A q)⁻¹ i j) q₀ :=
    contMDiffAt_matrix_inv_entry hA_smooth hdet0 i j
  have hinner_uv : ContMDiffAt (𝓘(ℝ, QuotientModel E E')) 𝓘(ℝ) n
      (fun q ↦ inner ℝ (σ₂ u q) (σ₂ v q)) q₀ :=
    ContMDiffAt.inner_bundle (IM := 𝓘(ℝ, QuotientModel E E')) (IB := I') (F := E')
      (E := fun y : M ↦ TangentSpace I' y) (b := s)
      ((hσ_smooth u).of_le hn) ((hσ_smooth v).of_le hn)
  have hinner_ku (i : Fin d) : ContMDiffAt (𝓘(ℝ, QuotientModel E E')) 𝓘(ℝ) n
      (fun q ↦ inner ℝ (k i q) (σ₂ u q)) q₀ :=
    ContMDiffAt.inner_bundle (IM := 𝓘(ℝ, QuotientModel E E')) (IB := I') (F := E')
      (E := fun y : M ↦ TangentSpace I' y) (b := s)
      ((hξ_smooth i).of_le hn) ((hσ_smooth u).of_le hn)
  have hinner_kv (j : Fin d) : ContMDiffAt (𝓘(ℝ, QuotientModel E E')) 𝓘(ℝ) n
      (fun q ↦ inner ℝ (k j q) (σ₂ v q)) q₀ :=
    ContMDiffAt.inner_bundle (IM := 𝓘(ℝ, QuotientModel E E')) (IB := I') (F := E')
      (E := fun y : M ↦ TangentSpace I' y) (b := s)
      ((hξ_smooth j).of_le hn) ((hσ_smooth v).of_le hn)
  have hrhs_smooth : ContMDiffAt (𝓘(ℝ, QuotientModel E E')) 𝓘(ℝ) n
      (fun q ↦ inner ℝ (σ₂ u q) (σ₂ v q) -
        ∑ i : Fin d, ∑ j : Fin d,
          (A q)⁻¹ i j * inner ℝ (k i q) (σ₂ u q) * inner ℝ (k j q) (σ₂ v q)) q₀ :=
    hinner_uv.sub (ContMDiffAt.sum fun i _ ↦ ContMDiffAt.sum fun j _ ↦
      ((hAinv_smooth i j).mul (hinner_ku i)).mul (hinner_kv j))
  refine hrhs_smooth.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hq₀U, e.open_baseSet.mem_nhds hq₀e] with q hqU hqe
  rw [inCoordinates_apply_eq₂ (F₁ := QuotientModel E E') (F₂ := QuotientModel E E')
    (F₃ := ℝ)
    (E₁ := fun b : MulAction.orbitRel.Quotient G M ↦
      TangentSpace (𝓘(ℝ, QuotientModel E E')) b)
    (E₂ := fun b : MulAction.orbitRel.Quotient G M ↦
      TangentSpace (𝓘(ℝ, QuotientModel E E')) b)
    (E₃ := Bundle.Trivial (MulAction.orbitRel.Quotient G M) ℝ)
    hqe hqe (Set.mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  have hπsq : Quotient.mk (MulAction.orbitRel G M) (s q) = q := hπs q hqU
  let uq : TangentSpace (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M) (s q)) :=
    e.symm q u
  let vq : TangentSpace (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M) (s q)) :=
    e.symm q v
  have hquot_eq : quotientInner hsub q (e.symm q u) (e.symm q v) =
      inner ℝ (horizontalLiftAt hsub (s q) uq)
        (horizontalLiftAt hsub (s q) vq) := by
    have haux : ∀ {r : MulAction.orbitRel.Quotient G M} (hr : r = q)
        (a b : QuotientModel E E'),
        quotientInner hsub q a b = quotientInner hsub r a b := by
      rintro r rfl a b; rfl
    rw [haux hπsq (e.symm q u) (e.symm q v)]
    exact quotientInner_eq_of_mk hsub hinv (s q) uq vq
  change quotientInner hsub q (e.symm q u) (e.symm q v) = _
  rw [hquot_eq]
  let ul : TangentSpace I' (s q) := σ₂ u q
  let vl : TangentSpace I' (s q) := σ₂ v q
  let uh : TangentSpace I' (s q) := horizontalLiftAt hsub (s q) uq
  let vh : TangentSpace I' (s q) := horizontalLiftAt hsub (s q) vq
  have hdπ_id : ∀ w : QuotientModel E E',
      mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) (s q)
        (mfderiv (𝓘(ℝ, QuotientModel E E')) I' s q w) = w := by
    intro w
    have hπs_ev : Quotient.mk (MulAction.orbitRel G M) ∘ s =ᶠ[𝓝 q] id := by
      filter_upwards [hU.mem_nhds hqU] with z hz
      exact hπs z hz
    have hdiff_s : MDifferentiableAt (𝓘(ℝ, QuotientModel E E')) I' s q :=
      (hs.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
    have hdiff_π : MDifferentiableAt I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) (s q) :=
      hsub.contMDiff.mdifferentiableAt (by simp)
    have hchain := mfderiv_comp q hdiff_π hdiff_s
    have hcomp_deriv : mfderiv (𝓘(ℝ, QuotientModel E E')) (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M) ∘ s) q =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓘(ℝ, QuotientModel E E')) q) := by
      ext v; rw [EventuallyEq.mfderiv_eq hπs_ev, mfderiv_id]; rfl
    rw [hcomp_deriv] at hchain
    exact DFunLike.congr_fun hchain.symm w
  have hker_span : ∀ x_tan ∈ (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) (s q)).ker,
      ∃ c : Fin d → ℝ, x_tan = ∑ i : Fin d, c i • k i q := by
    intro x_tan hx_tan
    rw [ker_mfderiv_eq_orbitTangent_of_isSubmersion I G I' hsub (s q)] at hx_tan
    obtain ⟨η, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hx_tan
    refine ⟨fun i ↦ b.repr η i, ?_⟩
    have hη : η = ∑ i : Fin d, b.repr η i • b i := (b.sum_repr η).symm
    conv_lhs => rw [hη]
    simp only [InfinitesimalAction.fundamental_apply, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, k]
  have hu_ker : ul - uh ∈ (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) (s q)).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
    have hul : mfderiv I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) (s q) ul = uq :=
      hdπ_id (e.symm q u)
    have huh : mfderiv I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) (s q) uh = uq :=
      mfderiv_horizontalLiftAt hsub (s q) uq
    change (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) (s q) ul : QuotientModel E E') -
      (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) (s q) uh : QuotientModel E E') = 0
    rw [hul, huh, sub_self]
  have hv_ker : vl - vh ∈ (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) (s q)).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
    have hvl : mfderiv I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) (s q) vl = vq :=
      hdπ_id (e.symm q v)
    have hvh : mfderiv I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) (s q) vh = vq :=
      mfderiv_horizontalLiftAt hsub (s q) vq
    change (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) (s q) vl : QuotientModel E E') -
      (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) (s q) vh : QuotientModel E E') = 0
    rw [hvl, hvh, sub_self]
  obtain ⟨cu, hcu⟩ := hker_span (ul - uh) hu_ker
  obtain ⟨cv, hcv⟩ := hker_span (vl - vh) hv_ker
  have hk_ker (i : Fin d) : k i q ∈ (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) (s q)).ker := by
    rw [ker_mfderiv_eq_orbitTangent_of_isSubmersion I G I' hsub (s q)]
    exact (InfinitesimalAction.mem_orbitTangent_iff _ _).2
      ⟨b i, congrFun (InfinitesimalAction.fundamental_apply (b i)) (s q)⟩
  have huh_orth : uh ∈ (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) (s q)).kerᗮ :=
    horizontalLiftAt_mem_orthogonal hsub (s q) uq
  have hvh_orth : vh ∈ (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) (s q)).kerᗮ :=
    horizontalLiftAt_mem_orthogonal hsub (s q) vq
  have huk (i : Fin d) : inner ℝ (k i q) uh = 0 := huh_orth (k i q) (hk_ker i)
  have hvk (j : Fin d) : inner ℝ (k j q) vh = 0 := hvh_orth (k j q) (hk_ker j)
  have hu_decomp : ul = uh + ∑ i : Fin d, cu i • k i q := eq_add_of_sub_eq' hcu
  have hv_decomp : vl = vh + ∑ j : Fin d, cv j • k j q := eq_add_of_sub_eq' hcv
  have hAu : ∀ i : Fin d, (A q *ᵥ cu) i = inner ℝ (k i q) ul := by
    intro i
    rw [hu_decomp, inner_add_right, huk i, zero_add, inner_sum]
    simp only [Matrix.mulVec, dotProduct, A, real_inner_smul_right, mul_comm (cu _)]
  have hAv : ∀ j : Fin d, (A q *ᵥ cv) j = inner ℝ (k j q) vl := by
    intro j
    rw [hv_decomp, inner_add_right, hvk j, zero_add, inner_sum]
    simp only [Matrix.mulVec, dotProduct, A, real_inner_smul_right, mul_comm (cv _)]
  have hcu_eq : cu = (A q)⁻¹ *ᵥ (fun i ↦ inner ℝ (k i q) ul) := by
    have h1 : A q *ᵥ cu = fun i ↦ inner ℝ (k i q) ul := funext hAu
    have hdet : IsUnit (A q).det := isUnit_iff_ne_zero.2 (hA_posDef q).det_pos.ne'
    calc cu = 1 *ᵥ cu := (Matrix.one_mulVec cu).symm
      _ = ((A q)⁻¹ * A q) *ᵥ cu := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (A q)⁻¹ *ᵥ (A q *ᵥ cu) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (A q)⁻¹ *ᵥ (fun i ↦ inner ℝ (k i q) ul) := by rw [h1]
  have huv_eq : inner ℝ ul vl = inner ℝ uh vh +
      ∑ i : Fin d, ∑ j : Fin d, cu i * cv j * A q i j := by
    conv_lhs => rw [hu_decomp, hv_decomp]
    rw [inner_add_left, inner_add_right, inner_add_right]
    have h1 : inner ℝ uh (∑ j : Fin d, cv j • k j q) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm, huk j, mul_zero]
    have h2 : inner ℝ (∑ i : Fin d, cu i • k i q) vh = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_smul_left, hvk i, mul_zero]
    rw [h1, add_zero, h2, zero_add, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [A, real_inner_smul_left, real_inner_smul_right]
    ring
  have hsum_eq : ∑ i : Fin d, ∑ j : Fin d, cu i * cv j * A q i j =
      ∑ i : Fin d, ∑ j : Fin d,
        (A q)⁻¹ i j * inner ℝ (k i q) ul * inner ℝ (k j q) vl := by
    have hsymm : (A q)⁻¹.IsSymm := (hA_posDef q).inv.isHermitian
    have hstep1 : ∑ i : Fin d, ∑ j : Fin d, cu i * cv j * A q i j =
        ∑ i : Fin d, cu i * (∑ j : Fin d, A q i j * cv j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hstep2 : ∑ i : Fin d, cu i * (∑ j : Fin d, A q i j * cv j) =
        ∑ i : Fin d, cu i * inner ℝ (k i q) vl := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hAvi := hAv i
      simp only [Matrix.mulVec, dotProduct] at hAvi
      rw [hAvi]
    rw [hstep1, hstep2]
    calc ∑ i : Fin d, cu i * inner ℝ (k i q) vl
        = ∑ i : Fin d, (∑ j : Fin d, (A q)⁻¹ i j * inner ℝ (k j q) ul) *
            inner ℝ (k i q) vl := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [congrFun hcu_eq i]
          rfl
      _ = ∑ j : Fin d, ∑ i : Fin d,
            (A q)⁻¹ j i * inner ℝ (k j q) ul * inner ℝ (k i q) vl := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hij : (A q)⁻¹ i j = (A q)⁻¹ j i := congrFun (congrFun hsymm j) i
          rw [hij]
      _ = _ := rfl
  linarith [huv_eq, hsum_eq]

include I hQ1 in
/-- **Quotient Riemannian metric**: for a `G`-invariant `C^n` Riemannian metric (`n ≤ ∞`) on `M`
under a free smooth Lie group action and a smooth quotient manifold structure on `M / G` making the
orbit projection `π` a `C^∞` submersion, there is a canonical `C^n` Riemannian metric on `M / G`
whose fiber inner product at `π x` is the ambient inner product of horizontal lifts at `x`. -/
noncomputable def quotientRiemannianMetric (n : ℕ∞ω) (hn : n ≤ ∞)
    [IsContMDiffRiemannianBundle I' n E' (fun x : M ↦ TangentSpace I' x)]
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M) :
    Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, QuotientModel E E')) n (QuotientModel E E')
      (fun q : MulAction.orbitRel.Quotient G M ↦
        TangentSpace (𝓘(ℝ, QuotientModel E E')) q) where
  inner := quotientInner hsub
  symm q v w := by
    simp only [quotientInner_apply, real_inner_comm]
  pos q v hv := by
    rw [quotientInner_apply, real_inner_self_pos]
    intro h0
    apply hv
    have h1 := mfderiv_horizontalLiftAt hsub q.out v
    rw [h0, map_zero] at h1
    exact h1.symm
  isVonNBounded q := by
    let _ : NormedAddCommGroup (TangentSpace (𝓘(ℝ, QuotientModel E E')) q) :=
      inferInstanceAs (NormedAddCommGroup (QuotientModel E E'))
    let _ : NormedSpace ℝ (TangentSpace (𝓘(ℝ, QuotientModel E E')) q) :=
      inferInstanceAs (NormedSpace ℝ (QuotientModel E E'))
    let A : TangentSpace (𝓘(ℝ, QuotientModel E E')) q →L[ℝ] TangentSpace I' q.out :=
      horizontalLiftOut hsub q
    have hA_inj : Injective A := by
      intro v₁ v₂ hv
      have h1 := mfderiv_horizontalLiftAt hsub q.out v₁
      have h2 := mfderiv_horizontalLiftAt hsub q.out v₂
      change mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) q.out
          (A v₁) = v₁ at h1
      change mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) q.out
          (A v₂) = v₂ at h2
      rw [← h1, ← h2, hv]
    obtain ⟨K, -, hK⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hA_inj)
    refine NormedSpace.isVonNBounded_of_isBounded ℝ
      ((hK.isBounded_preimage
        ((NormedSpace.isVonNBounded_iff ℝ).mp (RiemannianBundle.g.isVonNBounded q.out))).subset
        fun v hv ↦ ?_)
    change inner ℝ (horizontalLiftOut hsub q v) (horizontalLiftOut hsub q v) < 1
    simpa only [Set.mem_ofPred_eq, quotientInner_apply, horizontalLiftOut_apply] using hv
  contMDiff := contMDiff_quotientInner I G I' n hn hsub hinv

/-- The descended quotient inner product at `π x` equals the inner product of horizontal tangent
vectors at any representative `x` of the orbit. -/
theorem quotientRiemannianMetric_inner_horizontal (n : ℕ∞ω) (hn : n ≤ ∞)
    [IsContMDiffRiemannianBundle I' n E' (fun x : M ↦ TangentSpace I' x)]
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M) (x : M) {u₁ u₂ : TangentSpace I' x}
    (hu₁ : u₁ ∈ (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) x).kerᗮ)
    (hu₂ : u₂ ∈ (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) x).kerᗮ) :
    (quotientRiemannianMetric I G I' n hn hsub hinv).inner
        (Quotient.mk (MulAction.orbitRel G M) x)
        (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x u₁)
        (mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x u₂) =
      inner ℝ u₁ u₂ := by
  let _ : ContMDiffConstSMul I' ∞ G M :=
    ⟨fun g ↦ (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).comp
      (contMDiff_const.prodMk contMDiff_id)⟩
  change quotientInner hsub (Quotient.mk (MulAction.orbitRel G M) x) _ _ = _
  rw [quotientInner_eq_of_mk hsub hinv x,
    ← eq_horizontalLiftAt_of_mem_of_mfderiv_eq hsub x hu₁ rfl,
    ← eq_horizontalLiftAt_of_mem_of_mfderiv_eq hsub x hu₂ rfl]

/-- **Quotient Riemannian submersion theorem**: equipping `M / G` with `quotientRiemannianMetric`
makes the orbit projection `π : M → M / G` a Riemannian submersion. -/
theorem isRiemannianSubmersion_quotientMk (n : ℕ∞ω) (hn : n ≤ ∞)
    [IsContMDiffRiemannianBundle I' n E' (fun x : M ↦ TangentSpace I' x)]
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M) :
    let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient G M ↦
        TangentSpace (𝓘(ℝ, QuotientModel E E')) q) :=
      ⟨(quotientRiemannianMetric I G I' n hn hsub hinv).toRiemannianMetric⟩
    TauCeti.IsRiemannianSubmersion I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) := by
  intro r
  let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient G M ↦
      TangentSpace (𝓘(ℝ, QuotientModel E E')) q) := r
  refine ⟨hsub, fun x u hu ↦ ?_⟩
  let v := mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x u
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  have hinner : inner ℝ v v =
      (quotientRiemannianMetric I G I' n hn hsub hinv).inner
        (Quotient.mk (MulAction.orbitRel G M) x) v v := rfl
  rw [hinner, quotientRiemannianMetric_inner_horizontal I G I' n hn hsub hinv x hu hu]

/-- **WithMetric quotient Riemannian submersion theorem**: the orbit projection composed with
`WithMetric.toWithMetric` into `TauCeti.WithMetric (quotientRiemannianMetric ...)` is a Riemannian
submersion. -/
theorem isRiemannianSubmersion_quotientMkWithMetric (n : ℕ∞ω) (hn : n ≤ ∞)
    [IsContMDiffRiemannianBundle I' n E' (fun x : M ↦ TangentSpace I' x)]
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M) :
    TauCeti.IsRiemannianSubmersion I' (𝓘(ℝ, QuotientModel E E'))
      (TauCeti.WithMetric.toWithMetric (quotientRiemannianMetric I G I' n hn hsub hinv) ∘
        Quotient.mk (MulAction.orbitRel G M)) := by
  let gQ := quotientRiemannianMetric I G I' n hn hsub hinv
  have hcomp_deriv (x : M) (w : TangentSpace I' x) :
      (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
          (TauCeti.WithMetric.toWithMetric gQ ∘ Quotient.mk (MulAction.orbitRel G M)) x w :
          QuotientModel E E') =
        (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
          (Quotient.mk (MulAction.orbitRel G M)) x w : QuotientModel E E') := by
    let qx := Quotient.mk (MulAction.orbitRel G M) x
    have hπ_diff : MDifferentiableAt I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) x :=
      (hsub.contMDiff.mdifferentiableAt (by simp))
    have hc := DFunLike.congr_fun
      (mfderiv_comp x (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := gQ) qx).mdifferentiableAt
        hπ_diff) w
    change (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
        (TauCeti.WithMetric.toWithMetric gQ ∘ Quotient.mk (MulAction.orbitRel G M)) x w :
        QuotientModel E E') =
      (mfderiv (𝓘(ℝ, QuotientModel E E')) (𝓘(ℝ, QuotientModel E E'))
          (TauCeti.WithMetric.toWithMetric gQ) qx
        (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
          (Quotient.mk (MulAction.orbitRel G M)) x w) : QuotientModel E E') at hc
    rw [hc, (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := gQ) qx).mfderiv]
    rfl
  have hsubW : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (TauCeti.WithMetric.toWithMetric gQ ∘ Quotient.mk (MulAction.orbitRel G M)) := by
    refine (((TauCeti.WithMetric.contMDiff_toWithMetric (g := gQ) (k := ∞)).comp
      hsub.contMDiff).isSubmersionOfComplement_of_surjective_mfderiv (by simp) fun x v ↦ ?_
      ).isSubmersion
    obtain ⟨w, hw⟩ := hsub.surjective_mfderiv (by simp) x v
    exact ⟨w, (hcomp_deriv x w).trans hw⟩
  refine ⟨hsubW, fun x u hu ↦ ?_⟩
  let qx := Quotient.mk (MulAction.orbitRel G M) x
  have hu' : u ∈ (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
      (Quotient.mk (MulAction.orbitRel G M)) x).kerᗮ := by
    intro w hw
    apply hu w
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw ⊢
    exact (hcomp_deriv x w).trans hw
  let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient G M ↦
      TangentSpace (𝓘(ℝ, QuotientModel E E')) q) := ⟨gQ.toRiemannianMetric⟩
  have hr := (isRiemannianSubmersion_quotientMk I G I' n hn hsub hinv).norm_mfderiv x u hu'
  rw [norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply, hcomp_deriv x u, ← hr]
  rfl

include hQ1 in
/-- **Uniqueness of the quotient Riemannian metric**: any `C^n` Riemannian metric on `M / G`
making the orbit projection `π` a Riemannian submersion equals `quotientRiemannianMetric`. -/
theorem quotientRiemannianMetric_unique {n : ℕ∞ω} (hn : n ≤ ∞)
    [IsContMDiffRiemannianBundle I' n E' (fun x : M ↦ TangentSpace I' x)]
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M)
    (g' : Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, QuotientModel E E')) n (QuotientModel E E')
      (fun q : MulAction.orbitRel.Quotient G M ↦
        TangentSpace (𝓘(ℝ, QuotientModel E E')) q))
    (hsub' : let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient G M ↦
          TangentSpace (𝓘(ℝ, QuotientModel E E')) q) :=
        ⟨g'.toRiemannianMetric⟩
      TauCeti.IsRiemannianSubmersion I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M))) :
    g' = quotientRiemannianMetric I G I' n hn hsub hinv := by
  ext q v w
  suffices hdiag : ∀ (x : M)
      (u : TangentSpace (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M) x)),
      g'.inner (Quotient.mk (MulAction.orbitRel G M) x) u u =
        (quotientRiemannianMetric I G I' n hn hsub hinv).inner
          (Quotient.mk (MulAction.orbitRel G M) x) u u by
    induction q using Quotient.inductionOn with
    | h x =>
      have hpol (b : TangentSpace (𝓘(ℝ, QuotientModel E E'))
            (Quotient.mk (MulAction.orbitRel G M) x) →L[ℝ]
          TangentSpace (𝓘(ℝ, QuotientModel E E'))
            (Quotient.mk (MulAction.orbitRel G M) x) →L[ℝ] ℝ)
          (hb : ∀ a c, b a c = b c a) :
          b v w = (b (v + w) (v + w) - b (v - w) (v - w)) / 4 := by
        simp only [map_add, map_sub, add_apply, sub_apply, hb w v]
        ring
      rw [hpol (g'.inner (Quotient.mk (MulAction.orbitRel G M) x))
          (g'.symm (Quotient.mk (MulAction.orbitRel G M) x)),
        hpol ((quotientRiemannianMetric I G I' n hn hsub hinv).inner
            (Quotient.mk (MulAction.orbitRel G M) x))
          ((quotientRiemannianMetric I G I' n hn hsub hinv).symm
            (Quotient.mk (MulAction.orbitRel G M) x)),
        hdiag x (v + w), hdiag x (v - w)]
  intro x u
  let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient G M ↦
      TangentSpace (𝓘(ℝ, QuotientModel E E')) q) :=
    ⟨g'.toRiemannianMetric⟩
  have hnorm := hsub'.norm_mfderiv x (horizontalLiftAt hsub x u)
    (horizontalLiftAt_mem_orthogonal hsub x u)
  have hmf := mfderiv_horizontalLiftAt hsub x u
  have h1 : g'.inner (Quotient.mk (MulAction.orbitRel G M) x) u u =
      ‖horizontalLiftAt hsub x u‖ ^ 2 := by
    conv_lhs => rw [← hmf]
    have hnorm_sq : ‖mfderiv I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) x (horizontalLiftAt hsub x u)‖ ^ 2 =
        ‖horizontalLiftAt hsub x u‖ ^ 2 := congrArg (· ^ 2) hnorm
    change inner ℝ (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) x (horizontalLiftAt hsub x u))
        (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
          (Quotient.mk (MulAction.orbitRel G M)) x (horizontalLiftAt hsub x u)) =
      ‖horizontalLiftAt hsub x u‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
    exact hnorm_sq
  have h2 : (quotientRiemannianMetric I G I' n hn hsub hinv).inner
        (Quotient.mk (MulAction.orbitRel G M) x) u u =
      ‖horizontalLiftAt hsub x u‖ ^ 2 := by
    conv_lhs => rw [← hmf]
    rw [quotientRiemannianMetric_inner_horizontal I G I' n hn hsub hinv x
        (horizontalLiftAt_mem_orthogonal hsub x u)
        (horizontalLiftAt_mem_orthogonal hsub x u),
      real_inner_self_eq_norm_sq]
  exact h1.trans h2.symm

end MetricDescent

/-! ### 3. Gradient Horizontality and Projection Compatibility -/

section GradientCompatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [IsCancelSMul G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  [ChartedSpace (QuotientModel E E') (MulAction.orbitRel.Quotient G M)]
  [IsManifold (𝓘(ℝ, QuotientModel E E')) ∞ (MulAction.orbitRel.Quotient G M)]
  [IsManifold (𝓘(ℝ, QuotientModel E E')) 1 (MulAction.orbitRel.Quotient G M)]

/-- The Riemannian gradient of a pullback `h ∘ π` on `M` is the horizontal lift of the Riemannian
gradient of `h` on `M / G`. -/
theorem mgradient_quotient_comp (n : ℕ∞ω) (hn : n ≤ ∞)
    [IsContMDiffRiemannianBundle I' n E' (fun x : M ↦ TangentSpace I' x)]
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M)
    {h : MulAction.orbitRel.Quotient G M → ℝ} {x : M}
    (hh : MDifferentiableAt (𝓘(ℝ, QuotientModel E E')) 𝓘(ℝ) h
      (Quotient.mk (MulAction.orbitRel G M) x)) :
    let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient G M ↦
        TangentSpace (𝓘(ℝ, QuotientModel E E')) q) :=
      ⟨(quotientRiemannianMetric I G I' n hn hsub hinv).toRiemannianMetric⟩
    Manifold.mgradient I' (h ∘ Quotient.mk (MulAction.orbitRel G M)) x =
      (isRiemannianSubmersion_quotientMk I G I' n hn hsub hinv).horizontalLift x
        (Manifold.mgradient (𝓘(ℝ, QuotientModel E E')) h
          (Quotient.mk (MulAction.orbitRel G M) x)) := by
  intro r
  let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient G M ↦
      TangentSpace (𝓘(ℝ, QuotientModel E E')) q) := r
  exact (isRiemannianSubmersion_quotientMk I G I' n hn hsub hinv).mgradient_comp hh

/-- The differential of `π` maps the Riemannian gradient of `h ∘ π` to the Riemannian gradient
of `h` on `M / G`. -/
theorem mfderiv_mgradient_quotient_comp (n : ℕ∞ω) (hn : n ≤ ∞)
    [IsContMDiffRiemannianBundle I' n E' (fun x : M ↦ TangentSpace I' x)]
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M)
    {h : MulAction.orbitRel.Quotient G M → ℝ} {x : M}
    (hh : MDifferentiableAt (𝓘(ℝ, QuotientModel E E')) 𝓘(ℝ) h
      (Quotient.mk (MulAction.orbitRel G M) x)) :
    let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient G M ↦
        TangentSpace (𝓘(ℝ, QuotientModel E E')) q) :=
      ⟨(quotientRiemannianMetric I G I' n hn hsub hinv).toRiemannianMetric⟩
    mfderiv I' (𝓘(ℝ, QuotientModel E E')) (Quotient.mk (MulAction.orbitRel G M)) x
        (Manifold.mgradient I' (h ∘ Quotient.mk (MulAction.orbitRel G M)) x) =
      Manifold.mgradient (𝓘(ℝ, QuotientModel E E')) h
        (Quotient.mk (MulAction.orbitRel G M) x) := by
  intro r
  let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient G M ↦
      TangentSpace (𝓘(ℝ, QuotientModel E E')) q) := r
  exact (isRiemannianSubmersion_quotientMk I G I' n hn hsub hinv).mfderiv_mgradient_comp hh

/-- The Riemannian gradient of `h ∘ π` on `M` has the same norm as the Riemannian gradient of `h`
on `M / G`. -/
theorem norm_mgradient_quotient_comp (n : ℕ∞ω) (hn : n ≤ ∞)
    [IsContMDiffRiemannianBundle I' n E' (fun x : M ↦ TangentSpace I' x)]
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M)
    {h : MulAction.orbitRel.Quotient G M → ℝ} {x : M}
    (hh : MDifferentiableAt (𝓘(ℝ, QuotientModel E E')) 𝓘(ℝ) h
      (Quotient.mk (MulAction.orbitRel G M) x)) :
    let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient G M ↦
        TangentSpace (𝓘(ℝ, QuotientModel E E')) q) :=
      ⟨(quotientRiemannianMetric I G I' n hn hsub hinv).toRiemannianMetric⟩
    ‖Manifold.mgradient I' (h ∘ Quotient.mk (MulAction.orbitRel G M)) x‖ =
      ‖Manifold.mgradient (𝓘(ℝ, QuotientModel E E')) h
        (Quotient.mk (MulAction.orbitRel G M) x)‖ := by
  intro r
  let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient G M ↦
      TangentSpace (𝓘(ℝ, QuotientModel E E')) q) := r
  rw [mgradient_quotient_comp I G I' n hn hsub hinv hh]
  exact ((isRiemannianSubmersion_quotientMk I G I' n hn hsub hinv).horizontalLift x).norm_map _

/-- The Riemannian gradient of any `G`-invariant differentiable function `f : M → ℝ` is horizontal
(orthogonal to the orbit tangent space `𝔤 · x`) and equals the horizontal lift of the gradient of
its descent to `M / G`. -/
theorem mgradient_invariant_mem_horizontal (n : ℕ∞ω) (hn : n ≤ ∞)
    [IsContMDiffRiemannianBundle I' n E' (fun x : M ↦ TangentSpace I' x)]
    (hsub : Manifold.IsSubmersion I' (𝓘(ℝ, QuotientModel E E')) ∞
      (Quotient.mk (MulAction.orbitRel G M)))
    (hinv : IsInvariantRiemannianMetric I' G M) {f : M → ℝ}
    (hf_inv : ∀ (a : G) (x : M), f (a • x) = f x) {x : M}
    (hf : MDifferentiableAt I' 𝓘(ℝ) f x) :
    (Manifold.mgradient I' f x ∈
        (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
          (Quotient.mk (MulAction.orbitRel G M)) x).kerᗮ) ∧
      (Manifold.mgradient I' f x ∈
        ((InfinitesimalAction.fundamental I G I' M).orbitTangent x)ᗮ) := by
  let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient G M ↦
      TangentSpace (𝓘(ℝ, QuotientModel E E')) q) :=
    ⟨(quotientRiemannianMetric I G I' n hn hsub hinv).toRiemannianMetric⟩
  let fbar : MulAction.orbitRel.Quotient G M → ℝ :=
    Quotient.lift f fun a b (h : (MulAction.orbitRel G M) a b) ↦ by
      obtain ⟨g, hg⟩ := h
      dsimp only at hg
      rw [← hg, hf_inv]
  have hfbar : MDifferentiableAt (𝓘(ℝ, QuotientModel E E')) 𝓘(ℝ) fbar
      (Quotient.mk (MulAction.orbitRel G M) x) := by
    obtain ⟨U, hU, hqx, s, hsx, hs, hπs⟩ :=
      (hsub.isSubmersionAt x).exists_contMDiffOn_section
    have hcomp : fbar =ᶠ[𝓝 (Quotient.mk (MulAction.orbitRel G M) x)] f ∘ s := by
      filter_upwards [hU.mem_nhds hqx] with q hq
      rw [Function.comp_apply]
      conv_lhs => rw [← hπs q hq]
      rfl
    exact (hf.comp_of_eq (Quotient.mk (MulAction.orbitRel G M) x)
      ((hs.contMDiffAt (hU.mem_nhds hqx)).mdifferentiableAt (by simp))
      hsx).congr_of_eventuallyEq hcomp
  have hf_eq : f = fbar ∘ Quotient.mk (MulAction.orbitRel G M) := rfl
  have hmgrad : Manifold.mgradient I' f x =
      (isRiemannianSubmersion_quotientMk I G I' n hn hsub hinv).horizontalLift x
        (Manifold.mgradient (𝓘(ℝ, QuotientModel E E')) fbar
          (Quotient.mk (MulAction.orbitRel G M) x)) := by
    rw [hf_eq]
    exact mgradient_quotient_comp I G I' n hn hsub hinv hfbar
  have hhor : Manifold.mgradient I' f x ∈
      (mfderiv I' (𝓘(ℝ, QuotientModel E E'))
        (Quotient.mk (MulAction.orbitRel G M)) x).kerᗮ := by
    rw [hmgrad]
    exact (isRiemannianSubmersion_quotientMk I G I' n hn hsub hinv
      ).horizontalLift_mem_orthogonal_ker x _
  refine ⟨hhor, ?_⟩
  rwa [← ker_mfderiv_eq_orbitTangent_of_isSubmersion I G I' hsub x]

end GradientCompatibility

end TauCeti.Manifold
