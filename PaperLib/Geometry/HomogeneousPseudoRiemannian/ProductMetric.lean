/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HomogeneousPseudoRiemannian.IsometryAction
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorField.Prod

import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Orthogonal Product Pseudo-Riemannian Metrics, Geodesic Splitting, and Product Homogeneity

This module constructs orthogonal products of smooth pseudo-Riemannian manifolds and proves
componentwise signature additivity, Levi-Civita and geodesic splittings, slice closed-geodesic
inclusions, product isometries, and homogeneity of orthogonal products:

1. **Orthogonal product metric and signature** (`ContMDiffNondegenerateMetric.prod`):
   smooth sum of pullbacks of `g₁` and `g₂` along `Prod.fst` and `Prod.snd`, componentwise
   signature additivity `(g₁.prod g₂).signature p = g₁.signature p.1 + g₂.signature p.2`, and
   preservation of Lorentzian signature (`IsLorentzianMetric`) under orthogonal products with
   `(n, 0)` Riemannian metrics (`prod_of_signature_right`, `prod_of_signature_left`,
   `prod_ofRiemannianBundle_right`, `prod_ofRiemannianBundle_left`).
2. **Levi-Civita and geodesic splitting**: Koszul and Levi-Civita connection splitting on product
   vector fields (`koszul_prodVectorField`, `leviCivitaConnection_prodVectorField`), componentwise
   covariant differentiation and acceleration along curves (`alongCurveWithin_prod`,
   `tangentSpaceProdEquiv_accelerationWithin_prod`, `accelerationWithin_prod_eq_zero_iff`,
   `acceleration_prod_eq_zero_iff`), two-way `iff`s for within-set and all-time geodesics
   (`isPseudoGeodesicCurveOn_prod_iff`, `isPseudoGeodesicCurve_prod_iff`), and slice periodic and
   closed geodesic equivalences and inclusions (general, spacelike, timelike, and null).
3. **Product isometries and homogeneity** (`PseudoRiemannianIsometry.prodCongr`,
   `PseudoRiemannianIsometry.prodCongrHom`, `instIsHomogeneousPseudoRiemannianProd`): product
   pseudo-Riemannian isometries, continuity of `prodCongrHom` in the compact-open subspace topology
   on locally compact factors, preservation of identity components, and homogeneity of orthogonal
   products of homogeneous pseudo-Riemannian manifolds.

## Main declarations

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.prod`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_prod`
* `TauCeti.Manifold.IsLorentzianMetric.prod_of_signature_right`,
  `TauCeti.Manifold.IsLorentzianMetric.prod_of_signature_left`,
  `TauCeti.Manifold.IsLorentzianMetric.prod_ofRiemannianBundle_right`,
  `TauCeti.Manifold.IsLorentzianMetric.prod_ofRiemannianBundle_left`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.leviCivitaConnection_prodVectorField`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.accelerationWithin_prod_eq_zero_iff`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.acceleration_prod_eq_zero_iff`
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isPseudoGeodesicCurveOn_prod_iff`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.isPseudoGeodesicCurve_prod_iff`
* `TauCeti.Manifold.PseudoRiemannianIsometry.prodCongr`,
  `TauCeti.Manifold.PseudoRiemannianIsometry.prodCongrHom`
* `TauCeti.Manifold.instIsHomogeneousPseudoRiemannianProd`
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

private theorem curveVelocity_const_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x₀ : M) (t : ℝ) :
    curveVelocity I (fun _ : ℝ ↦ x₀) t = 0 := by
  rw [curveVelocity_apply, mfderiv_const]; rfl

/-! ### Orthogonal Products: Signature, Levi-Civita Splitting, Geodesics, and Homogeneity -/

section ProductMetric

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

private theorem mfderiv_fst_eq_prodEquiv (p : M₁ × M₂) (u : TangentSpace (I₁.prod I₂) p) :
    mfderiv (I₁.prod I₂) I₁ Prod.fst p u = (tangentSpaceProdEquiv p u).1 := by
  rw [mfderiv_fst, tangentSpaceProdEquiv_apply]; rfl

private theorem mfderiv_snd_eq_prodEquiv (p : M₁ × M₂) (u : TangentSpace (I₁.prod I₂) p) :
    mfderiv (I₁.prod I₂) I₂ Prod.snd p u = (tangentSpaceProdEquiv p u).2 := by
  rw [mfderiv_snd, tangentSpaceProdEquiv_apply]; rfl

namespace ContMDiffNondegenerateMetric

/-- Within-set velocity of a curve in `M₁ × M₂` splits into the velocities of its projections. -/
theorem tangentSpaceProdEquiv_curveVelocityWithin
    {γ : ℝ → M₁ × M₂} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I₁.prod I₂) γ s t) :
    tangentSpaceProdEquiv (γ t) (curveVelocityWithin (I₁.prod I₂) γ s t) =
      (curveVelocityWithin I₁ (Prod.fst ∘ γ) s t,
        curveVelocityWithin I₂ (Prod.snd ∘ γ) s t) :=
  Prod.ext ((mfderiv_fst_eq_prodEquiv _ _).symm.trans
      (curveVelocityWithin_map mdifferentiableAt_fst hs hγ).symm)
    ((mfderiv_snd_eq_prodEquiv _ _).symm.trans
      (curveVelocityWithin_map mdifferentiableAt_snd hs hγ).symm)

/-- Velocity of a differentiable curve in `M₁ × M₂` splits into the velocities of its
projections. -/
theorem tangentSpaceProdEquiv_curveVelocity
    {γ : ℝ → M₁ × M₂} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (I₁.prod I₂) γ t) :
    tangentSpaceProdEquiv (γ t) (curveVelocity (I₁.prod I₂) γ t) =
      (curveVelocity I₁ (Prod.fst ∘ γ) t, curveVelocity I₂ (Prod.snd ∘ γ) t) := by
  rw [← curveVelocityWithin_univ, ← curveVelocityWithin_univ, ← curveVelocityWithin_univ]
  exact tangentSpaceProdEquiv_curveVelocityWithin uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt

private theorem tangentSpaceProdEquiv_curveVelocity_prod_mk_right (x₀ : M₁) {γ₂ : ℝ → M₂} {t : ℝ}
    (hγ₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ t) :
    tangentSpaceProdEquiv (x₀, γ₂ t) (curveVelocity (I₁.prod I₂) (fun r ↦ (x₀, γ₂ r)) t) =
      (0, curveVelocity I₂ γ₂ t) := by
  simpa [Function.comp_def, curveVelocity_const_eq_zero] using
    tangentSpaceProdEquiv_curveVelocity (mdifferentiable_const.mdifferentiableAt.prodMk hγ₂)

private theorem tangentSpaceProdEquiv_curveVelocity_prod_mk_left {γ₁ : ℝ → M₁} (y₀ : M₂) {t : ℝ}
    (hγ₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ t) :
    tangentSpaceProdEquiv (γ₁ t, y₀) (curveVelocity (I₁.prod I₂) (fun r ↦ (γ₁ r, y₀)) t) =
      (curveVelocity I₁ γ₁ t, 0) := by
  simpa [Function.comp_def, curveVelocity_const_eq_zero] using
    tangentSpaceProdEquiv_curveVelocity (hγ₁.prodMk mdifferentiable_const.mdifferentiableAt)

end ContMDiffNondegenerateMetric

variable [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂]

namespace ContMDiffNondegenerateMetric

/-- The **orthogonal product metric** $g_1 \oplus g_2$ on `M₁ × M₂`, defined as the sum of the
smooth pullbacks of `g₁` along `Prod.fst` and `g₂` along `Prod.snd`. -/
def prod (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)) :
    ContMDiffNondegenerateMetric (I := I₁.prod I₂) (M := M₁ × M₂) where
  toContMDiffSection :=
    pullbackBilinSection (I₁ := I₁.prod I₂) (I₂ := I₁) Prod.fst contMDiff_fst
      g₁.toContMDiffSection +
      pullbackBilinSection (I₁ := I₁.prod I₂) (I₂ := I₂) Prod.snd contMDiff_snd
        g₂.toContMDiffSection
  symm p := ⟨fun u v ↦ by
    change g₁ p.1 _ _ + g₂ p.2 _ _ = g₁ p.1 _ _ + g₂ p.2 _ _; rw [g₁.apply_comm, g₂.apply_comm]⟩
  nondegenerate p := by
    have hside : ∀ u : TangentSpace (I₁.prod I₂) p,
        (∀ v, g₁ p.1 (mfderiv (I₁.prod I₂) I₁ Prod.fst p u)
            (mfderiv (I₁.prod I₂) I₁ Prod.fst p v) +
          g₂ p.2 (mfderiv (I₁.prod I₂) I₂ Prod.snd p u)
            (mfderiv (I₁.prod I₂) I₂ Prod.snd p v) = 0) →
        u = 0 := fun u hu ↦ by
      apply (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).injective
      rw [map_zero]
      refine Prod.ext ((g₁.nondegenerate p.1).1 _ fun w₁ ↦ ?_)
        ((g₂.nondegenerate p.2).1 _ fun w₂ ↦ ?_)
      · have h := hu ((tangentSpaceProdEquiv p).symm (w₁, 0))
        rw [mfderiv_fst_eq_prodEquiv, mfderiv_fst_eq_prodEquiv, mfderiv_snd_eq_prodEquiv,
          mfderiv_snd_eq_prodEquiv, ContinuousLinearEquiv.apply_symm_apply] at h
        simpa using h
      · have h := hu ((tangentSpaceProdEquiv p).symm (0, w₂))
        rw [mfderiv_fst_eq_prodEquiv, mfderiv_fst_eq_prodEquiv, mfderiv_snd_eq_prodEquiv,
          mfderiv_snd_eq_prodEquiv, ContinuousLinearEquiv.apply_symm_apply] at h
        simpa using h
    refine ⟨hside, fun u hu ↦ hside u fun v ↦ ?_⟩
    rw [g₁.apply_comm, g₂.apply_comm]; exact hu v

theorem prod_def (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)) :
    (g₁.prod g₂).toContMDiffSection =
      pullbackBilinSection (I₁ := I₁.prod I₂) (I₂ := I₁) Prod.fst contMDiff_fst
        g₁.toContMDiffSection +
      pullbackBilinSection (I₁ := I₁.prod I₂) (I₂ := I₂) Prod.snd contMDiff_snd
        g₂.toContMDiffSection := rfl

@[simp, grind =] theorem prod_apply (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    (p : M₁ × M₂) (u v : TangentSpace (I₁.prod I₂) p) :
    (g₁.prod g₂) p u v =
      g₁ p.1 (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 +
        g₂ p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  change g₁ p.1 (mfderiv (I₁.prod I₂) I₁ Prod.fst p u) (mfderiv (I₁.prod I₂) I₁ Prod.fst p v) +
      g₂ p.2 (mfderiv (I₁.prod I₂) I₂ Prod.snd p u) (mfderiv (I₁.prod I₂) I₂ Prod.snd p v) = _
  rw [mfderiv_fst_eq_prodEquiv, mfderiv_fst_eq_prodEquiv, mfderiv_snd_eq_prodEquiv,
    mfderiv_snd_eq_prodEquiv]

/-- **Signature additivity on product pseudo-Riemannian manifolds**:
$\mathrm{sig}_{(x, y)}(g_1 \oplus g_2) = \mathrm{sig}_x(g_1) + \mathrm{sig}_y(g_2)$
componentwise in `ℕ × ℕ`. -/
@[simp, grind =] theorem signature_prod [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)) (p : M₁ × M₂) :
    (g₁.prod g₂).signature p = g₁.signature p.1 + g₂.signature p.2 := by
  have : IsManifold I₁ 1 M₁ := IsManifold.of_le (n := ∞) (by norm_num)
  have : IsManifold I₂ 1 M₂ := IsManifold.of_le (n := ∞) (by norm_num)
  let e₁ := (trivializationAt E₁ (TangentSpace I₁) p.1).continuousLinearEquivAt ℝ p.1
    (FiberBundle.mem_baseSet_trivializationAt E₁ (TangentSpace I₁) p.1)
  let e₂ := (trivializationAt E₂ (TangentSpace I₂) p.2).continuousLinearEquivAt ℝ p.2
    (FiberBundle.mem_baseSet_trivializationAt E₂ (TangentSpace I₂) p.2)
  have : FiniteDimensional ℝ (TangentSpace I₁ p.1) := e₁.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ (TangentSpace I₂ p.2) := e₂.symm.toLinearEquiv.finiteDimensional
  let Q₁ : QuadraticForm ℝ (TangentSpace I₁ p.1) := (g₁ p.1).toBilinForm.toQuadraticMap
  let Q₂ : QuadraticForm ℝ (TangentSpace I₂ p.2) := (g₂ p.2).toBilinForm.toQuadraticMap
  have heq : QuadraticMap.Equivalent ((g₁.prod g₂) p).toBilinForm.toQuadraticMap (Q₁.prod Q₂) :=
    ⟨{ toLinearEquiv := (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).toLinearEquiv
       map_app' := fun v ↦ by
         simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
           QuadraticMap.prod_apply, Q₁, Q₂]
         exact (g₁.prod_apply g₂ p v v).symm }⟩
  refine Prod.ext ?_ ?_
  · rw [signature_fst, Prod.fst_add, signature_fst, signature_fst, heq.sigPos_eq]
    exact QuadraticForm.sigPos_prod Q₁ Q₂
  · rw [signature_snd, Prod.snd_add, signature_snd, signature_snd, heq.sigNeg_eq]
    exact QuadraticForm.sigNeg_prod Q₁ Q₂

end ContMDiffNondegenerateMetric

/-- Orthogonal product of a Lorentzian metric of signature `(n₁, 1)` with a Riemannian metric of
signature `(n₂, 0)` is Lorentzian of signature `(n₁ + n₂, 1)`. -/
theorem IsLorentzianMetric.prod_of_signature_right [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)} {n₁ n₂ : ℕ}
    (hg₁ : IsLorentzianMetric n₁ g₁) (hg₂ : ∀ y : M₂, g₂.signature y = (n₂, 0)) :
    IsLorentzianMetric (n₁ + n₂) (g₁.prod g₂) := by
  rw [isLorentzianMetric_iff] at hg₁ ⊢
  intro p; rw [ContMDiffNondegenerateMetric.signature_prod, hg₁ p.1, hg₂ p.2]
  exact Prod.ext rfl (add_zero 1)

/-- Orthogonal product of a Riemannian metric of signature `(n₁, 0)` with a Lorentzian metric of
signature `(n₂, 1)` is Lorentzian of signature `(n₁ + n₂, 1)`. -/
theorem IsLorentzianMetric.prod_of_signature_left [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)} {n₁ n₂ : ℕ}
    (hg₁ : ∀ x : M₁, g₁.signature x = (n₁, 0)) (hg₂ : IsLorentzianMetric n₂ g₂) :
    IsLorentzianMetric (n₁ + n₂) (g₁.prod g₂) := by
  rw [isLorentzianMetric_iff] at hg₂ ⊢
  intro p; rw [ContMDiffNondegenerateMetric.signature_prod, hg₁ p.1, hg₂ p.2]
  exact Prod.ext rfl (zero_add 1)

/-- Orthogonal product of a Lorentzian metric `g₁` of signature `(n₁, 1)` with a smooth Riemannian
bundle metric `ofRiemannianBundle I₂ M₂` is Lorentzian of signature
`(n₁ + Module.finrank ℝ E₂, 1)`. -/
theorem IsLorentzianMetric.prod_ofRiemannianBundle_right
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)} {n₁ : ℕ}
    (hg₁ : IsLorentzianMetric n₁ g₁) :
    IsLorentzianMetric (n₁ + Module.finrank ℝ E₂)
      (g₁.prod (ContMDiffNondegenerateMetric.ofRiemannianBundle I₂ M₂)) :=
  hg₁.prod_of_signature_right ContMDiffNondegenerateMetric.signature_ofRiemannianBundle

/-- Orthogonal product of a smooth Riemannian bundle metric `ofRiemannianBundle I₁ M₁` with a
Lorentzian metric `g₂` of signature `(n₂, 1)` is Lorentzian of signature
`(Module.finrank ℝ E₁ + n₂, 1)`. -/
theorem IsLorentzianMetric.prod_ofRiemannianBundle_left
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)} {n₂ : ℕ}
    (hg₂ : IsLorentzianMetric n₂ g₂) :
    IsLorentzianMetric (Module.finrank ℝ E₁ + n₂)
      ((ContMDiffNondegenerateMetric.ofRiemannianBundle I₁ M₁).prod g₂) :=
  hg₂.prod_of_signature_left ContMDiffNondegenerateMetric.signature_ofRiemannianBundle

namespace ContMDiffNondegenerateMetric

/-- Koszul expression of `g₁.prod g₂` evaluated on product vector fields splits as the sum of the
factor Koszul expressions. -/
theorem koszul_prodVectorField [CompleteSpace E₁] [CompleteSpace E₂]
    (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    {X₁ Y₁ Z₁ : Π x : M₁, TangentSpace I₁ x} {X₂ Y₂ Z₂ : Π y : M₂, TangentSpace I₂ y}
    {p : M₁ × M₂}
    (hX₁ : MDiffAt (T% X₁) p.1) (hY₁ : MDiffAt (T% Y₁) p.1) (hZ₁ : MDiffAt (T% Z₁) p.1)
    (hX₂ : MDiffAt (T% X₂) p.2) (hY₂ : MDiffAt (T% Y₂) p.2) (hZ₂ : MDiffAt (T% Z₂) p.2) :
    (g₁.prod g₂).koszul (prodVectorField X₁ X₂) (prodVectorField Y₁ Y₂)
        (prodVectorField Z₁ Z₂) p =
      g₁.koszul X₁ Y₁ Z₁ p.1 + g₂.koszul X₂ Y₂ Z₂ p.2 := by
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by norm_num
  have hmin : minSmoothness ℝ 2 ≤ ∞ := by rw [minSmoothness_of_isRCLikeNormedField]; norm_num
  have : IsManifold I₁ (minSmoothness ℝ 2) M₁ := IsManifold.of_le (n := ∞) hmin
  have : IsManifold I₂ (minSmoothness ℝ 2) M₂ := IsManifold.of_le (n := ∞) hmin
  have : IsManifold I₁ 1 M₁ := IsManifold.of_le (n := ∞) h1
  have : IsManifold I₂ 1 M₂ := IsManifold.of_le (n := ∞) h1
  have hmderiv (A₁ B₁ C₁ : Π x : M₁, TangentSpace I₁ x) (A₂ B₂ C₂ : Π y : M₂, TangentSpace I₂ y)
      (hA₁ : MDiffAt (T% A₁) p.1) (hB₁ : MDiffAt (T% B₁) p.1)
      (hA₂ : MDiffAt (T% A₂) p.2) (hB₂ : MDiffAt (T% B₂) p.2) :
      mvfderiv (I₁.prod I₂)
          (fun q ↦ (g₁.prod g₂) q (prodVectorField A₁ A₂ q) (prodVectorField B₁ B₂ q))
          p (prodVectorField C₁ C₂ p) =
        mvfderiv I₁ (fun x ↦ g₁ x (A₁ x) (B₁ x)) p.1 (C₁ p.1) +
          mvfderiv I₂ (fun y ↦ g₂ y (A₂ y) (B₂ y)) p.2 (C₂ p.2) := by
    have hpair : (fun q ↦ (g₁.prod g₂) q (prodVectorField A₁ A₂ q) (prodVectorField B₁ B₂ q)) =
        ((fun x ↦ g₁ x (A₁ x) (B₁ x)) ∘ Prod.fst) +
          ((fun y ↦ g₂ y (A₂ y) (B₂ y)) ∘ Prod.snd) := funext fun q ↦ by simp [prod_apply]
    rw [hpair, mvfderiv_add ((g₁.mdifferentiableAt_apply hA₁ hB₁).comp p mdifferentiableAt_fst)
        ((g₂.mdifferentiableAt_apply hA₂ hB₂).comp p mdifferentiableAt_snd),
      add_apply, TauCeti.mvfderiv_comp_fst_apply, TauCeti.mvfderiv_comp_snd_apply,
      prodVectorField_fst, prodVectorField_snd]
  rw [koszul_apply, koszul_apply, koszul_apply,
    hmderiv Y₁ Z₁ X₁ Y₂ Z₂ X₂ hY₁ hZ₁ hY₂ hZ₂, hmderiv Z₁ X₁ Y₁ Z₂ X₂ Y₂ hZ₁ hX₁ hZ₂ hX₂,
    hmderiv X₁ Y₁ Z₁ X₂ Y₂ Z₂ hX₁ hY₁ hX₂ hY₂, mlieBracket_prodVectorField hX₁ hY₁ hX₂ hY₂,
    mlieBracket_prodVectorField hX₁ hZ₁ hX₂ hZ₂, mlieBracket_prodVectorField hY₁ hZ₁ hY₂ hZ₂]
  simp only [prod_apply, tangentSpaceProdEquiv_prodVectorField]; ring

/-- Any Levi-Civita connection of `g₁.prod g₂` differentiates a differentiable product vector field
`prodVectorField Y₁ Y₂` componentwise. -/
theorem leviCivitaConnection_prodVectorField
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    {cov : CovariantDerivative (I₁.prod I₂) (E₁ × E₂)
      (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p)}
    {cov₁ : CovariantDerivative I₁ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)}
    {cov₂ : CovariantDerivative I₂ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)}
    (hcov : (g₁.prod g₂).IsLeviCivitaConnection cov)
    (hcov₁ : g₁.IsLeviCivitaConnection cov₁) (hcov₂ : g₂.IsLeviCivitaConnection cov₂)
    {Y₁ : Π x : M₁, TangentSpace I₁ x} {Y₂ : Π y : M₂, TangentSpace I₂ y} {p : M₁ × M₂}
    (hY₁ : MDiffAt (T% Y₁) p.1) (hY₂ : MDiffAt (T% Y₂) p.2)
    (v : TangentSpace (I₁.prod I₂) p) :
    cov (prodVectorField Y₁ Y₂) p v =
      (tangentSpaceProdEquiv p).symm
        (cov₁ Y₁ p.1 (tangentSpaceProdEquiv p v).1,
          cov₂ Y₂ p.2 (tangentSpaceProdEquiv p v).2) := by
  have : IsManifold I₁ 1 M₁ := IsManifold.of_le (n := ∞) (by norm_num)
  have : IsManifold I₂ 1 M₂ := IsManifold.of_le (n := ∞) (by norm_num)
  rw [← sub_eq_zero]
  refine ((g₁.prod g₂).nondegenerate p).1 _ fun w ↦ ?_
  set v₁ := (tangentSpaceProdEquiv p v).1; set v₂ := (tangentSpaceProdEquiv p v).2
  set w₁ := (tangentSpaceProdEquiv p w).1; set w₂ := (tangentSpaceProdEquiv p w).2
  let X₁ := FiberBundle.extend E₁ v₁; let X₂ := FiberBundle.extend E₂ v₂
  let Z₁ := FiberBundle.extend E₁ w₁; let Z₂ := FiberBundle.extend E₂ w₂
  have hX₁ : MDiffAt (T% X₁) p.1 := FiberBundle.mdifferentiableAt_extend I₁ E₁ v₁
  have hX₂ : MDiffAt (T% X₂) p.2 := FiberBundle.mdifferentiableAt_extend I₂ E₂ v₂
  have hZ₁ : MDiffAt (T% Z₁) p.1 := FiberBundle.mdifferentiableAt_extend I₁ E₁ w₁
  have hZ₂ : MDiffAt (T% Z₂) p.2 := FiberBundle.mdifferentiableAt_extend I₂ E₂ w₂
  have hv_eq : prodVectorField X₁ X₂ p = v := (tangentSpaceProdEquiv p).injective <| by
    rw [tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext (FiberBundle.extend_apply_self E₁ v₁) (FiberBundle.extend_apply_self E₂ v₂)
  have hw_eq : prodVectorField Z₁ Z₂ p = w := (tangentSpaceProdEquiv p).injective <| by
    rw [tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext (FiberBundle.extend_apply_self E₁ w₁) (FiberBundle.extend_apply_self E₂ w₂)
  have hk := hcov.two_apply_eq_koszul (mdifferentiableAt_prodVectorField hX₁ hX₂)
    (mdifferentiableAt_prodVectorField hY₁ hY₂) (mdifferentiableAt_prodVectorField hZ₁ hZ₂)
  have hk₁ := hcov₁.two_apply_eq_koszul hX₁ hY₁ hZ₁
  have hk₂ := hcov₂.two_apply_eq_koszul hX₂ hY₂ hZ₂
  rw [koszul_prodVectorField g₁ g₂ hX₁ hY₁ hZ₁ hX₂ hY₂ hZ₂, hv_eq, hw_eq, prod_apply] at hk
  simp only [X₁, X₂, Z₁, Z₂, FiberBundle.extend_apply_self] at hk₁ hk₂
  change (g₁.prod g₂) p (cov (prodVectorField Y₁ Y₂) p v -
    (tangentSpaceProdEquiv p).symm (cov₁ Y₁ p.1 v₁, cov₂ Y₂ p.2 v₂)) w = 0
  rw [map_sub, sub_apply, prod_apply, prod_apply, ContinuousLinearEquiv.apply_symm_apply]
  linarith

private theorem apply_vel_zero_prod_mk_right [FiniteDimensional ℝ E₂]
    (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    (x₀ : M₁) {γ₂ : ℝ → M₂} {T : ℝ} (hT : g₂.IsPeriodicPseudoGeodesic γ₂ T) :
    (g₁.prod g₂) (x₀, γ₂ 0) (curveVelocity (I₁.prod I₂) (fun r ↦ (x₀, γ₂ r)) 0)
        (curveVelocity (I₁.prod I₂) (fun r ↦ (x₀, γ₂ r)) 0) =
      g₂ (γ₂ 0) (curveVelocity I₂ γ₂ 0) (curveVelocity I₂ γ₂ 0) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ 0 := by
    rw [← mdifferentiableWithinAt_univ]; exact hT.2.1.mdifferentiableOn 0 (mem_univ 0)
  rw [prod_apply, tangentSpaceProdEquiv_curveVelocity_prod_mk_right x₀ hmd]; simp

private theorem apply_vel_zero_prod_mk_left [FiniteDimensional ℝ E₁]
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    {γ₁ : ℝ → M₁} (y₀ : M₂) {T : ℝ} (hT : g₁.IsPeriodicPseudoGeodesic γ₁ T) :
    (g₁.prod g₂) (γ₁ 0, y₀) (curveVelocity (I₁.prod I₂) (fun r ↦ (γ₁ r, y₀)) 0)
        (curveVelocity (I₁.prod I₂) (fun r ↦ (γ₁ r, y₀)) 0) =
      g₁ (γ₁ 0) (curveVelocity I₁ γ₁ 0) (curveVelocity I₁ γ₁ 0) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ 0 := by
    rw [← mdifferentiableWithinAt_univ]; exact hT.2.1.mdifferentiableOn 0 (mem_univ 0)
  rw [prod_apply, tangentSpaceProdEquiv_curveVelocity_prod_mk_left y₀ hmd]; simp

section ProductGeodesics

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]

/-- Along a differentiable curve `γ : ℝ → M₁ × M₂`, covariant differentiation along `γ` for a
Levi-Civita connection of `g₁.prod g₂` splits into the covariant derivatives along `Prod.fst ∘ γ`
and `Prod.snd ∘ γ`. -/
theorem alongCurveWithin_prod
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    {cov : CovariantDerivative (I₁.prod I₂) (E₁ × E₂)
      (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p)}
    {cov₁ : CovariantDerivative I₁ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)}
    {cov₂ : CovariantDerivative I₂ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)}
    (hcov : (g₁.prod g₂).IsLeviCivitaConnection cov)
    (hcov₁ : g₁.IsLeviCivitaConnection cov₁) (hcov₂ : g₂.IsLeviCivitaConnection cov₂)
    {γ : ℝ → M₁ × M₂} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    {V : ∀ r, TangentSpace (I₁.prod I₂) (γ r)}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I₁.prod I₂) γ s t)
    (hV : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E₁ × E₂) γ V (γ t)) s t) :
    tangentSpaceProdEquiv (γ t) (alongCurveWithin cov γ V s t) =
      (alongCurveWithin cov₁ (Prod.fst ∘ γ) (fun r ↦ (tangentSpaceProdEquiv (γ r) (V r)).1) s t,
       alongCurveWithin cov₂ (Prod.snd ∘ γ) (fun r ↦ (tangentSpaceProdEquiv (γ r) (V r)).2) s t) :=
  by
  have : IsManifold I₁ 1 M₁ := IsManifold.of_le (n := ∞) (by norm_num)
  have : IsManifold I₂ 1 M₂ := IsManifold.of_le (n := ∞) (by norm_num)
  have hγ₁ := mdifferentiableAt_fst.comp_mdifferentiableWithinAt t hγ
  have hγ₂ := mdifferentiableAt_snd.comp_mdifferentiableWithinAt t hγ
  have hfstV : (fun r ↦ (tangentSpaceProdEquiv (γ r) (V r)).1) =
      fun r ↦ mfderiv (I₁.prod I₂) I₁ Prod.fst (γ r) (V r) :=
    funext fun r ↦ (mfderiv_fst_eq_prodEquiv (γ r) (V r)).symm
  have hsndV : (fun r ↦ (tangentSpaceProdEquiv (γ r) (V r)).2) =
      fun r ↦ mfderiv (I₁.prod I₂) I₂ Prod.snd (γ r) (V r) :=
    funext fun r ↦ (mfderiv_snd_eq_prodEquiv (γ r) (V r)).symm
  have hV₁ : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E₁) (Prod.fst ∘ γ)
      (fun r ↦ (tangentSpaceProdEquiv (γ r) (V r)).1) ((Prod.fst ∘ γ) t)) s t := by
    rw [hfstV]
    exact (contMDiff_fst (n := ∞)).contMDiffAt.differentiableWithinAt_sectionCoord_mfderiv
      (by norm_num) hγ hV
  have hV₂ : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E₂) (Prod.snd ∘ γ)
      (fun r ↦ (tangentSpaceProdEquiv (γ r) (V r)).2) ((Prod.snd ∘ γ) t)) s t := by
    rw [hsndV]
    exact (contMDiff_snd (n := ∞)).contMDiffAt.differentiableWithinAt_sectionCoord_mfderiv
      (by norm_num) hγ hV
  have h0M₁ : MDiffAt (T% (0 : Π x : M₁, TangentSpace I₁ x)) (γ t).1 :=
    (contMDiff_zeroSection ℝ (TangentSpace I₁) (n := ∞)).mdifferentiableAt (by simp)
  have h0M₂ : MDiffAt (T% (0 : Π y : M₂, TangentSpace I₂ y)) (γ t).2 :=
    (contMDiff_zeroSection ℝ (TangentSpace I₂) (n := ∞)).mdifferentiableAt (by simp)
  have hvel₁ :
      (tangentSpaceProdEquiv (γ t) (curveVelocityWithin (I₁.prod I₂) γ s t)).1 =
        curveVelocityWithin I₁ (Prod.fst ∘ γ) s t :=
    congrArg Prod.fst (tangentSpaceProdEquiv_curveVelocityWithin hs hγ)
  have hvel₂ :
      (tangentSpaceProdEquiv (γ t) (curveVelocityWithin (I₁.prod I₂) γ s t)).2 =
        curveVelocityWithin I₂ (Prod.snd ∘ γ) s t :=
    congrArg Prod.snd (tangentSpaceProdEquiv_curveVelocityWithin hs hγ)
  refine Prod.ext (g₁.injective_apply_mdifferentiableAt_vectorField (γ t).1 ?_)
      (g₂.injective_apply_mdifferentiableAt_vectorField (γ t).2 ?_)
  · ext Y₁ hY₁; dsimp only
    let Y : Π p : M₁ × M₂, TangentSpace (I₁.prod I₂) p := prodVectorField Y₁ 0
    have hY : MDiffAt (T% Y) (γ t) := mdifferentiableAt_prodVectorField hY₁ h0M₂
    have hprod := hcov.isMetricCompatible.derivWithin_apply_alongCurveWithin hγ hV
      (differentiableWithinAt_sectionCoord γ (fun r ↦ Y (γ r))
        (hY.comp_mdifferentiableWithinAt t hγ)
        (FiberBundle.mem_baseSet_trivializationAt _ _ (γ t)))
    have hfac := hcov₁.isMetricCompatible.derivWithin_apply_alongCurveWithin hγ₁ hV₁
      (differentiableWithinAt_sectionCoord (Prod.fst ∘ γ) (fun r ↦ Y₁ ((Prod.fst ∘ γ) r))
        (hY₁.comp_mdifferentiableWithinAt t hγ₁)
        (FiberBundle.mem_baseSet_trivializationAt _ _ ((Prod.fst ∘ γ) t)))
    have hder : derivWithin (fun r ↦ (g₁.prod g₂) (γ r) (V r) (Y (γ r))) s t =
        derivWithin (fun r ↦ g₁ ((Prod.fst ∘ γ) r)
          (tangentSpaceProdEquiv (γ r) (V r)).1 (Y₁ ((Prod.fst ∘ γ) r))) s t :=
      congrArg (derivWithin · s t) (funext fun r ↦ by simp [Y, prod_apply])
    have hsecond : (g₁.prod g₂) (γ t) (V t) (alongCurveWithin cov γ (fun r ↦ Y (γ r)) s t) =
        g₁ (γ t).1 (tangentSpaceProdEquiv (γ t) (V t)).1
          (alongCurveWithin cov₁ (Prod.fst ∘ γ) (fun r ↦ Y₁ ((Prod.fst ∘ γ) r)) s t) := by
      rw [alongCurveWithin_pullback_curveVelocityWithin cov γ Y hs hγ hY,
        alongCurveWithin_pullback_curveVelocityWithin cov₁ (Prod.fst ∘ γ) Y₁ hs hγ₁ hY₁,
        leviCivitaConnection_prodVectorField hcov hcov₁ hcov₂ hY₁ h0M₂, prod_apply,
        ContinuousLinearEquiv.apply_symm_apply, cov₂.isCovariantDerivativeOnUniv.zero (mem_univ _),
        zero_apply, map_zero, add_zero, hvel₁]; rfl
    have hfirst : (g₁.prod g₂) (γ t) (alongCurveWithin cov γ V s t) (Y (γ t)) =
        g₁ (γ t).1 (tangentSpaceProdEquiv (γ t) (alongCurveWithin cov γ V s t)).1 (Y₁ (γ t).1) := by
      simp [Y, prod_apply]
    rw [hder, hfirst, hsecond] at hprod
    simp only [Function.comp_apply] at hfac hprod ⊢; linarith
  · ext Y₂ hY₂; dsimp only
    let Y : Π p : M₁ × M₂, TangentSpace (I₁.prod I₂) p := prodVectorField 0 Y₂
    have hY : MDiffAt (T% Y) (γ t) := mdifferentiableAt_prodVectorField h0M₁ hY₂
    have hprod := hcov.isMetricCompatible.derivWithin_apply_alongCurveWithin hγ hV
      (differentiableWithinAt_sectionCoord γ (fun r ↦ Y (γ r))
        (hY.comp_mdifferentiableWithinAt t hγ)
        (FiberBundle.mem_baseSet_trivializationAt _ _ (γ t)))
    have hfac := hcov₂.isMetricCompatible.derivWithin_apply_alongCurveWithin hγ₂ hV₂
      (differentiableWithinAt_sectionCoord (Prod.snd ∘ γ) (fun r ↦ Y₂ ((Prod.snd ∘ γ) r))
        (hY₂.comp_mdifferentiableWithinAt t hγ₂)
        (FiberBundle.mem_baseSet_trivializationAt _ _ ((Prod.snd ∘ γ) t)))
    have hder : derivWithin (fun r ↦ (g₁.prod g₂) (γ r) (V r) (Y (γ r))) s t =
        derivWithin (fun r ↦ g₂ ((Prod.snd ∘ γ) r)
          (tangentSpaceProdEquiv (γ r) (V r)).2 (Y₂ ((Prod.snd ∘ γ) r))) s t :=
      congrArg (derivWithin · s t) (funext fun r ↦ by simp [Y, prod_apply])
    have hsecond : (g₁.prod g₂) (γ t) (V t) (alongCurveWithin cov γ (fun r ↦ Y (γ r)) s t) =
        g₂ (γ t).2 (tangentSpaceProdEquiv (γ t) (V t)).2
          (alongCurveWithin cov₂ (Prod.snd ∘ γ) (fun r ↦ Y₂ ((Prod.snd ∘ γ) r)) s t) := by
      rw [alongCurveWithin_pullback_curveVelocityWithin cov γ Y hs hγ hY,
        alongCurveWithin_pullback_curveVelocityWithin cov₂ (Prod.snd ∘ γ) Y₂ hs hγ₂ hY₂,
        leviCivitaConnection_prodVectorField hcov hcov₁ hcov₂ h0M₁ hY₂, prod_apply,
        ContinuousLinearEquiv.apply_symm_apply, cov₁.isCovariantDerivativeOnUniv.zero (mem_univ _),
        zero_apply, map_zero, zero_add, hvel₂]; rfl
    have hfirst : (g₁.prod g₂) (γ t) (alongCurveWithin cov γ V s t) (Y (γ t)) =
        g₂ (γ t).2 (tangentSpaceProdEquiv (γ t) (alongCurveWithin cov γ V s t)).2 (Y₂ (γ t).2) := by
      simp [Y, prod_apply]
    rw [hder, hfirst, hsecond] at hprod
    simp only [Function.comp_apply] at hfac hprod ⊢; linarith

/-- **Componentwise covariant acceleration on a product pseudo-Riemannian manifold**. -/
theorem tangentSpaceProdEquiv_accelerationWithin_prod
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    {cov : CovariantDerivative (I₁.prod I₂) (E₁ × E₂)
      (fun p : M₁ × M₂ ↦ TangentSpace (I₁.prod I₂) p)}
    {cov₁ : CovariantDerivative I₁ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)}
    {cov₂ : CovariantDerivative I₂ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)}
    (hcov : (g₁.prod g₂).IsLeviCivitaConnection cov)
    (hcov₁ : g₁.IsLeviCivitaConnection cov₁) (hcov₂ : g₂.IsLeviCivitaConnection cov₂)
    {γ : ℝ → M₁ × M₂} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (I₁.prod I₂) 2 γ s) (ht : t ∈ s) :
    tangentSpaceProdEquiv (γ t) (accelerationWithin cov γ s t) =
      (accelerationWithin cov₁ (Prod.fst ∘ γ) s t,
        accelerationWithin cov₂ (Prod.snd ∘ γ) s t) := by
  have : IsManifold I₁ 1 M₁ := IsManifold.of_le (n := ∞) (by norm_num)
  have : IsManifold I₂ 1 M₂ := IsManifold.of_le (n := ∞) (by norm_num)
  have hmdiff := hγ.mdifferentiableOn (by norm_num)
  have hV := differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs hγ ht
    (FiberBundle.mem_baseSet_trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) (γ t))
  have halong := alongCurveWithin_prod hcov hcov₁ hcov₂ (hs t ht) (hmdiff t ht) hV
  have hcongr₁ :
      (fun r ↦ (tangentSpaceProdEquiv (γ r) (curveVelocityWithin (I₁.prod I₂) γ s r)).1) =ᶠ[𝓝[s] t]
        curveVelocityWithin I₁ (Prod.fst ∘ γ) s := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact congrArg Prod.fst (tangentSpaceProdEquiv_curveVelocityWithin (hs r hr) (hmdiff r hr))
  have hcongr₂ :
      (fun r ↦ (tangentSpaceProdEquiv (γ r) (curveVelocityWithin (I₁.prod I₂) γ s r)).2) =ᶠ[𝓝[s] t]
        curveVelocityWithin I₂ (Prod.snd ∘ γ) s := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact congrArg Prod.snd (tangentSpaceProdEquiv_curveVelocityWithin (hs r hr) (hmdiff r hr))
  rw [accelerationWithin_def, halong, accelerationWithin_def, accelerationWithin_def,
    alongCurveWithin_congr cov₁ (Prod.fst ∘ γ) _ hcongr₁ (hcongr₁.self_of_nhdsWithin ht),
    alongCurveWithin_congr cov₂ (Prod.snd ∘ γ) _ hcongr₂ (hcongr₂.self_of_nhdsWithin ht)]

section ExplicitFactors

variable (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
  (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂))

/-- Within-set Levi-Civita acceleration of `γ` on `M₁ × M₂` vanishes iff both component
accelerations vanish. -/
theorem accelerationWithin_prod_eq_zero_iff
    {γ : ℝ → M₁ × M₂} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (I₁.prod I₂) 2 γ s) (ht : t ∈ s) :
    accelerationWithin (g₁.prod g₂).leviCivitaConnection γ s t = 0 ↔
      accelerationWithin g₁.leviCivitaConnection (Prod.fst ∘ γ) s t = 0 ∧
        accelerationWithin g₂.leviCivitaConnection (Prod.snd ∘ γ) s t = 0 := by
  rw [← (tangentSpaceProdEquiv (γ t)).map_eq_zero_iff,
    tangentSpaceProdEquiv_accelerationWithin_prod
      (g₁.prod g₂).isLeviCivitaConnection_leviCivitaConnection
      g₁.isLeviCivitaConnection_leviCivitaConnection
      g₂.isLeviCivitaConnection_leviCivitaConnection hs hγ ht,
    Prod.mk_eq_zero]

/-- Unrestricted Levi-Civita acceleration of `γ` on `M₁ × M₂` vanishes iff both component
accelerations vanish. -/
theorem acceleration_prod_eq_zero_iff
    {γ : ℝ → M₁ × M₂} (hγ : ContMDiff 𝓘(ℝ, ℝ) (I₁.prod I₂) 2 γ) (t : ℝ) :
    acceleration (g₁.prod g₂).leviCivitaConnection γ t = 0 ↔
      acceleration g₁.leviCivitaConnection (Prod.fst ∘ γ) t = 0 ∧
        acceleration g₂.leviCivitaConnection (Prod.snd ∘ γ) t = 0 := by
  rw [← accelerationWithin_univ, ← accelerationWithin_univ, ← accelerationWithin_univ]
  exact g₁.accelerationWithin_prod_eq_zero_iff g₂ uniqueDiffOn_univ hγ.contMDiffOn (mem_univ t)

/-- **Componentwise geodesic splitting on a product pseudo-Riemannian manifold (within-set form)**:
a curve `γ : ℝ → M₁ × M₂` is a geodesic of `g₁.prod g₂` on `s` if and only if `Prod.fst ∘ γ` is a
geodesic of `g₁` on `s` and `Prod.snd ∘ γ` is a geodesic of `g₂` on `s`. -/
@[simp, grind =] theorem isPseudoGeodesicCurveOn_prod_iff {γ : ℝ → M₁ × M₂} {s : Set ℝ} :
    (g₁.prod g₂).IsPseudoGeodesicCurveOn γ s ↔
      g₁.IsPseudoGeodesicCurveOn (Prod.fst ∘ γ) s ∧
        g₂.IsPseudoGeodesicCurveOn (Prod.snd ∘ γ) s := by
  constructor
  · intro h
    refine ⟨⟨h.uniqueDiffOn, contMDiff_fst.comp_contMDiffOn h.contMDiffOn, fun r hr ↦
        ((g₁.accelerationWithin_prod_eq_zero_iff g₂ h.uniqueDiffOn h.contMDiffOn hr).mp
          (h.accelerationWithin_eq_zero r hr)).1⟩,
      ⟨h.uniqueDiffOn, contMDiff_snd.comp_contMDiffOn h.contMDiffOn, fun r hr ↦
        ((g₁.accelerationWithin_prod_eq_zero_iff g₂ h.uniqueDiffOn h.contMDiffOn hr).mp
          (h.accelerationWithin_eq_zero r hr)).2⟩⟩
  · rintro ⟨h₁, h₂⟩
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (I₁.prod I₂) 2 γ s := h₁.contMDiffOn.prodMk h₂.contMDiffOn
    exact ⟨h₁.uniqueDiffOn, hγ, fun r hr ↦
      (g₁.accelerationWithin_prod_eq_zero_iff g₂ h₁.uniqueDiffOn hγ hr).mpr
        ⟨h₁.accelerationWithin_eq_zero r hr, h₂.accelerationWithin_eq_zero r hr⟩⟩

/-- **Componentwise geodesic splitting on a product pseudo-Riemannian manifold (all-time form)**:
a curve `γ : ℝ → M₁ × M₂` is an all-time geodesic of `g₁.prod g₂` if and only if `Prod.fst ∘ γ` is
an all-time geodesic of `g₁` and `Prod.snd ∘ γ` is an all-time geodesic of `g₂`. -/
@[simp, grind =] theorem isPseudoGeodesicCurve_prod_iff {γ : ℝ → M₁ × M₂} :
    (g₁.prod g₂).IsPseudoGeodesicCurve γ ↔
      g₁.IsPseudoGeodesicCurve (Prod.fst ∘ γ) ∧ g₂.IsPseudoGeodesicCurve (Prod.snd ∘ γ) :=
  g₁.isPseudoGeodesicCurveOn_prod_iff g₂

/-- Right-slice characterization of periodic geodesics on `M₁ × M₂`: `t ↦ (x₀, γ₂ t)` is a
`T`-periodic geodesic of `g₁.prod g₂` iff `γ₂` is a `T`-periodic geodesic of `g₂`. -/
theorem isPeriodicPseudoGeodesic_prod_mk_right_iff (x₀ : M₁) {γ₂ : ℝ → M₂} {T : ℝ} :
    (g₁.prod g₂).IsPeriodicPseudoGeodesic (fun t ↦ (x₀, γ₂ t)) T ↔
      g₂.IsPeriodicPseudoGeodesic γ₂ T := by
  simp only [isPeriodicPseudoGeodesic_iff, isPseudoGeodesicCurve_prod_iff]
  refine ⟨fun ⟨hT, ⟨_, hgeo₂⟩, hper, hv₀⟩ ↦ ⟨hT, hgeo₂, fun t ↦ congrArg Prod.snd (hper t), ?_⟩,
    fun ⟨hT, hgeo₂, hper, hv₀⟩ ↦ ⟨hT, ⟨g₁.isPseudoGeodesicCurveOn_const uniqueDiffOn_univ x₀,
      hgeo₂⟩, fun t ↦ Prod.ext rfl (hper t), ?_⟩⟩
  · have hmd₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ 0 := by
      rw [← mdifferentiableWithinAt_univ]; exact hgeo₂.mdifferentiableOn 0 (mem_univ 0)
    intro h0; apply hv₀; apply (tangentSpaceProdEquiv (x₀, γ₂ 0)).injective
    rw [tangentSpaceProdEquiv_curveVelocity_prod_mk_right x₀ hmd₂, h0, map_zero]; rfl
  · have hmd₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ 0 := by
      rw [← mdifferentiableWithinAt_univ]; exact hgeo₂.mdifferentiableOn 0 (mem_univ 0)
    intro h0; apply hv₀
    have heq := tangentSpaceProdEquiv_curveVelocity_prod_mk_right (I₁ := I₁) x₀ hmd₂
    rw [h0, map_zero] at heq; exact (congrArg Prod.snd heq).symm

/-- Left-slice characterization of periodic geodesics on `M₁ × M₂`: `t ↦ (γ₁ t, y₀)` is a
`T`-periodic geodesic of `g₁.prod g₂` iff `γ₁` is a `T`-periodic geodesic of `g₁`. -/
theorem isPeriodicPseudoGeodesic_prod_mk_left_iff {γ₁ : ℝ → M₁} (y₀ : M₂) {T : ℝ} :
    (g₁.prod g₂).IsPeriodicPseudoGeodesic (fun t ↦ (γ₁ t, y₀)) T ↔
      g₁.IsPeriodicPseudoGeodesic γ₁ T := by
  simp only [isPeriodicPseudoGeodesic_iff, isPseudoGeodesicCurve_prod_iff]
  refine ⟨fun ⟨hT, ⟨hgeo₁, _⟩, hper, hv₀⟩ ↦ ⟨hT, hgeo₁, fun t ↦ congrArg Prod.fst (hper t), ?_⟩,
    fun ⟨hT, hgeo₁, hper, hv₀⟩ ↦ ⟨hT, ⟨hgeo₁,
      g₂.isPseudoGeodesicCurveOn_const uniqueDiffOn_univ y₀⟩, fun t ↦ Prod.ext (hper t) rfl, ?_⟩⟩
  · have hmd₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ 0 := by
      rw [← mdifferentiableWithinAt_univ]; exact hgeo₁.mdifferentiableOn 0 (mem_univ 0)
    intro h0; apply hv₀; apply (tangentSpaceProdEquiv (γ₁ 0, y₀)).injective
    rw [tangentSpaceProdEquiv_curveVelocity_prod_mk_left y₀ hmd₁, h0, map_zero]; rfl
  · have hmd₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ 0 := by
      rw [← mdifferentiableWithinAt_univ]; exact hgeo₁.mdifferentiableOn 0 (mem_univ 0)
    intro h0; apply hv₀
    have heq := tangentSpaceProdEquiv_curveVelocity_prod_mk_left (I₂ := I₂) y₀ hmd₁
    rw [h0, map_zero] at heq; exact (congrArg Prod.fst heq).symm

/-- Right-slice characterization of closed geodesics on `M₁ × M₂`. -/
theorem isClosedPseudoGeodesic_prod_mk_right_iff (x₀ : M₁) {γ₂ : ℝ → M₂} :
    (g₁.prod g₂).IsClosedPseudoGeodesic (fun t ↦ (x₀, γ₂ t)) ↔ g₂.IsClosedPseudoGeodesic γ₂ :=
  exists_congr fun _ ↦ g₁.isPeriodicPseudoGeodesic_prod_mk_right_iff g₂ x₀

/-- Left-slice characterization of closed geodesics on `M₁ × M₂`. -/
theorem isClosedPseudoGeodesic_prod_mk_left_iff {γ₁ : ℝ → M₁} (y₀ : M₂) :
    (g₁.prod g₂).IsClosedPseudoGeodesic (fun t ↦ (γ₁ t, y₀)) ↔ g₁.IsClosedPseudoGeodesic γ₁ :=
  exists_congr fun _ ↦ g₁.isPeriodicPseudoGeodesic_prod_mk_left_iff g₂ y₀

end ExplicitFactors

section RightSlice

variable (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
  {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}

/-- Right-slice inclusion for periodic geodesics. -/
theorem IsPeriodicPseudoGeodesic.prod_mk_right (x₀ : M₁) {γ₂ : ℝ → M₂} {T : ℝ}
    (hγ₂ : g₂.IsPeriodicPseudoGeodesic γ₂ T) :
    (g₁.prod g₂).IsPeriodicPseudoGeodesic (fun t ↦ (x₀, γ₂ t)) T :=
  (g₁.isPeriodicPseudoGeodesic_prod_mk_right_iff g₂ x₀).mpr hγ₂

/-- Right-slice inclusion for closed geodesics. -/
theorem IsClosedPseudoGeodesic.prod_mk_right (x₀ : M₁) {γ₂ : ℝ → M₂}
    (hγ₂ : g₂.IsClosedPseudoGeodesic γ₂) :
    (g₁.prod g₂).IsClosedPseudoGeodesic (fun t ↦ (x₀, γ₂ t)) :=
  (g₁.isClosedPseudoGeodesic_prod_mk_right_iff g₂ x₀).mpr hγ₂

/-- Right-slice inclusion of closed geodesic existence along a basepoint `x₀ : M₁`. -/
theorem HasClosedPseudoGeodesic.prod_right [Nonempty M₁]
    (h : g₂.HasClosedPseudoGeodesic) : (g₁.prod g₂).HasClosedPseudoGeodesic :=
  let ⟨x₀⟩ := ‹Nonempty M₁›; let ⟨γ₂, hγ₂⟩ := h; ⟨fun t ↦ (x₀, γ₂ t), hγ₂.prod_mk_right g₁ x₀⟩

/-- Right-slice inclusion of spacelike closed geodesics into `g₁.prod g₂`. -/
theorem HasSpacelikeClosedPseudoGeodesic.prod_right [Nonempty M₁]
    (h : g₂.HasSpacelikeClosedPseudoGeodesic) : (g₁.prod g₂).HasSpacelikeClosedPseudoGeodesic := by
  obtain ⟨x₀⟩ := ‹Nonempty M₁›; obtain ⟨γ₂, ⟨T, hT⟩, hsp⟩ := h
  refine ⟨fun t ↦ (x₀, γ₂ t), ⟨T, hT.prod_mk_right g₁ x₀⟩, ?_⟩
  rwa [isSpacelikeAt_iff, apply_vel_zero_prod_mk_right g₁ x₀ hT, ← isSpacelikeAt_iff]

/-- Right-slice inclusion of timelike closed geodesics into `g₁.prod g₂`. -/
theorem HasTimelikeClosedPseudoGeodesic.prod_right [Nonempty M₁]
    (h : g₂.HasTimelikeClosedPseudoGeodesic) : (g₁.prod g₂).HasTimelikeClosedPseudoGeodesic := by
  obtain ⟨x₀⟩ := ‹Nonempty M₁›; obtain ⟨γ₂, ⟨T, hT⟩, htl⟩ := h
  refine ⟨fun t ↦ (x₀, γ₂ t), ⟨T, hT.prod_mk_right g₁ x₀⟩, ?_⟩
  rwa [isTimelikeAt_iff, apply_vel_zero_prod_mk_right g₁ x₀ hT, ← isTimelikeAt_iff]

/-- Right-slice inclusion of null closed geodesics into `g₁.prod g₂`. -/
theorem HasNullClosedPseudoGeodesic.prod_right [Nonempty M₁]
    (h : g₂.HasNullClosedPseudoGeodesic) : (g₁.prod g₂).HasNullClosedPseudoGeodesic := by
  obtain ⟨x₀⟩ := ‹Nonempty M₁›; obtain ⟨γ₂, ⟨T, hT⟩, hnl⟩ := h
  refine ⟨fun t ↦ (x₀, γ₂ t), ⟨T, hT.prod_mk_right g₁ x₀⟩, ?_⟩
  rwa [isNullAt_iff, apply_vel_zero_prod_mk_right g₁ x₀ hT, ← isNullAt_iff]

end RightSlice

section LeftSlice

variable {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
  (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂))

/-- Left-slice inclusion for periodic geodesics. -/
theorem IsPeriodicPseudoGeodesic.prod_mk_left {γ₁ : ℝ → M₁} (y₀ : M₂) {T : ℝ}
    (hγ₁ : g₁.IsPeriodicPseudoGeodesic γ₁ T) :
    (g₁.prod g₂).IsPeriodicPseudoGeodesic (fun t ↦ (γ₁ t, y₀)) T :=
  (g₁.isPeriodicPseudoGeodesic_prod_mk_left_iff g₂ y₀).mpr hγ₁

/-- Left-slice inclusion for closed geodesics. -/
theorem IsClosedPseudoGeodesic.prod_mk_left {γ₁ : ℝ → M₁} (y₀ : M₂)
    (hγ₁ : g₁.IsClosedPseudoGeodesic γ₁) :
    (g₁.prod g₂).IsClosedPseudoGeodesic (fun t ↦ (γ₁ t, y₀)) :=
  (g₁.isClosedPseudoGeodesic_prod_mk_left_iff g₂ y₀).mpr hγ₁

/-- Left-slice inclusion of closed geodesic existence along a basepoint `y₀ : M₂`. -/
theorem HasClosedPseudoGeodesic.prod_left [Nonempty M₂]
    (h : g₁.HasClosedPseudoGeodesic) : (g₁.prod g₂).HasClosedPseudoGeodesic :=
  let ⟨y₀⟩ := ‹Nonempty M₂›; let ⟨γ₁, hγ₁⟩ := h; ⟨fun t ↦ (γ₁ t, y₀), hγ₁.prod_mk_left g₂ y₀⟩

/-- Left-slice inclusion of spacelike closed geodesics into `g₁.prod g₂`. -/
theorem HasSpacelikeClosedPseudoGeodesic.prod_left [Nonempty M₂]
    (h : g₁.HasSpacelikeClosedPseudoGeodesic) : (g₁.prod g₂).HasSpacelikeClosedPseudoGeodesic := by
  obtain ⟨y₀⟩ := ‹Nonempty M₂›; obtain ⟨γ₁, ⟨T, hT⟩, hsp⟩ := h
  refine ⟨fun t ↦ (γ₁ t, y₀), ⟨T, hT.prod_mk_left g₂ y₀⟩, ?_⟩
  rwa [isSpacelikeAt_iff, apply_vel_zero_prod_mk_left g₂ y₀ hT, ← isSpacelikeAt_iff]

/-- Left-slice inclusion of timelike closed geodesics into `g₁.prod g₂`. -/
theorem HasTimelikeClosedPseudoGeodesic.prod_left [Nonempty M₂]
    (h : g₁.HasTimelikeClosedPseudoGeodesic) : (g₁.prod g₂).HasTimelikeClosedPseudoGeodesic := by
  obtain ⟨y₀⟩ := ‹Nonempty M₂›; obtain ⟨γ₁, ⟨T, hT⟩, htl⟩ := h
  refine ⟨fun t ↦ (γ₁ t, y₀), ⟨T, hT.prod_mk_left g₂ y₀⟩, ?_⟩
  rwa [isTimelikeAt_iff, apply_vel_zero_prod_mk_left g₂ y₀ hT, ← isTimelikeAt_iff]

/-- Left-slice inclusion of null closed geodesics into `g₁.prod g₂`. -/
theorem HasNullClosedPseudoGeodesic.prod_left [Nonempty M₂]
    (h : g₁.HasNullClosedPseudoGeodesic) : (g₁.prod g₂).HasNullClosedPseudoGeodesic := by
  obtain ⟨y₀⟩ := ‹Nonempty M₂›; obtain ⟨γ₁, ⟨T, hT⟩, hnl⟩ := h
  refine ⟨fun t ↦ (γ₁ t, y₀), ⟨T, hT.prod_mk_left g₂ y₀⟩, ?_⟩
  rwa [isNullAt_iff, apply_vel_zero_prod_mk_left g₂ y₀ hT, ← isNullAt_iff]

end LeftSlice

end ProductGeodesics

end ContMDiffNondegenerateMetric

namespace PseudoRiemannianIsometry

section ProductIsometries

variable
  {E₁' : Type*} [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁']
  {H₁' : Type*} [TopologicalSpace H₁'] {I₁' : ModelWithCorners ℝ E₁' H₁'}
  {M₁' : Type*} [TopologicalSpace M₁'] [ChartedSpace H₁' M₁'] [IsManifold I₁' ∞ M₁']
  {E₂' : Type*} [NormedAddCommGroup E₂'] [NormedSpace ℝ E₂']
  {H₂' : Type*} [TopologicalSpace H₂'] {I₂' : ModelWithCorners ℝ E₂' H₂'}
  {M₂' : Type*} [TopologicalSpace M₂'] [ChartedSpace H₂' M₂'] [IsManifold I₂' ∞ M₂']
  {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
  {g₁' : ContMDiffNondegenerateMetric (I := I₁') (M := M₁')}
  {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
  {g₂' : ContMDiffNondegenerateMetric (I := I₂') (M := M₂')}

/-- Product `Φ₁ × Φ₂` of two pseudo-Riemannian isometries. -/
def prodCongr (Φ₁ : PseudoRiemannianIsometry g₁ g₁') (Φ₂ : PseudoRiemannianIsometry g₂ g₂') :
    PseudoRiemannianIsometry (g₁.prod g₂) (g₁'.prod g₂') where
  toDiffeomorph :=
    { toEquiv := Φ₁.toDiffeomorph.toEquiv.prodCongr Φ₂.toDiffeomorph.toEquiv
      contMDiff_toFun := (Φ₁.contMDiff.comp contMDiff_fst).prodMk (Φ₂.contMDiff.comp contMDiff_snd)
      contMDiff_invFun :=
        (Φ₁.symm.contMDiff.comp contMDiff_fst).prodMk (Φ₂.symm.contMDiff.comp contMDiff_snd) }
  apply_mfderiv' p u v := by
    change (g₁'.prod g₂') (Prod.map Φ₁ Φ₂ p)
      (mfderiv (I₁.prod I₂) (I₁'.prod I₂') (Prod.map Φ₁ Φ₂) p u)
      (mfderiv (I₁.prod I₂) (I₁'.prod I₂') (Prod.map Φ₁ Φ₂) p v) = (g₁.prod g₂) p u v
    rw [ContMDiffNondegenerateMetric.prod_apply, ContMDiffNondegenerateMetric.prod_apply,
      mfderiv_prodMap (Φ₁.mdifferentiableAt p.1) (Φ₂.mdifferentiableAt p.2)]
    simp only [tangentSpaceProdEquiv_apply]
    exact congrArg₂ (· + ·) (Φ₁.apply_mfderiv p.1 u.1 v.1) (Φ₂.apply_mfderiv p.2 u.2 v.2)

theorem prodCongr_def (Φ₁ : PseudoRiemannianIsometry g₁ g₁')
    (Φ₂ : PseudoRiemannianIsometry g₂ g₂') :
    (Φ₁.prodCongr Φ₂ : M₁ × M₂ → M₁' × M₂') = Prod.map Φ₁ Φ₂ := rfl

@[simp, grind =] theorem prodCongr_apply (Φ₁ : PseudoRiemannianIsometry g₁ g₁')
    (Φ₂ : PseudoRiemannianIsometry g₂ g₂') (p : M₁ × M₂) :
    Φ₁.prodCongr Φ₂ p = (Φ₁ p.1, Φ₂ p.2) := rfl

@[simp, grind =] theorem prodCongr_symm (Φ₁ : PseudoRiemannianIsometry g₁ g₁')
    (Φ₂ : PseudoRiemannianIsometry g₂ g₂') :
    (Φ₁.prodCongr Φ₂).symm = Φ₁.symm.prodCongr Φ₂.symm := ext fun _ ↦ rfl

end ProductIsometries

@[simp, grind =] theorem prodCongr_refl
    (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)) :
    (PseudoRiemannianIsometry.refl g₁).prodCongr (PseudoRiemannianIsometry.refl g₂) =
      PseudoRiemannianIsometry.refl (g₁.prod g₂) := ext fun _ ↦ rfl

/-- Group homomorphism from `g₁.PseudoIsom × g₂.PseudoIsom` into `(g₁.prod g₂).PseudoIsom`. -/
def prodCongrHom (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)) :
    g₁.PseudoIsom × g₂.PseudoIsom →* (g₁.prod g₂).PseudoIsom where
  toFun Φ := Φ.1.prodCongr Φ.2
  map_one' := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl

theorem prodCongrHom_def (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    (Φ : g₁.PseudoIsom × g₂.PseudoIsom) : prodCongrHom g₁ g₂ Φ = Φ.1.prodCongr Φ.2 := rfl

@[simp, grind =] theorem prodCongrHom_apply (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    (Φ : g₁.PseudoIsom × g₂.PseudoIsom) (p : M₁ × M₂) :
    prodCongrHom g₁ g₂ Φ p = (Φ.1 p.1, Φ.2 p.2) := rfl

/-- On locally compact factors, `prodCongrHom g₁ g₂` is continuous in the compact-open subspace
topologies. -/
theorem continuous_prodCongrHom [LocallyCompactSpace M₁] [LocallyCompactSpace M₂]
    (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)) :
    Continuous (prodCongrHom g₁ g₂) := by
  refine ContMDiffNondegenerateMetric.continuous_pseudoIsom_of_continuous_uncurry ?_
  have h₁ : Continuous fun q : (g₁.PseudoIsom × g₂.PseudoIsom) × (M₁ × M₂) ↦ q.1.1 • q.2.1 :=
    continuous_smul.comp (continuous_fst.fst.prodMk continuous_snd.fst)
  have h₂ : Continuous fun q : (g₁.PseudoIsom × g₂.PseudoIsom) × (M₁ × M₂) ↦ q.1.2 • q.2.2 :=
    continuous_smul.comp (continuous_fst.snd.prodMk continuous_snd.snd)
  exact (h₁.prodMk h₂).congr fun _ ↦ by simp

/-- On locally compact factors, `prodCongrHom g₁ g₂` carries pairs in
`g₁.isomIdentityComponent × g₂.isomIdentityComponent` into `(g₁.prod g₂).isomIdentityComponent`. -/
theorem prodCongrHom_mem_isomIdentityComponent [LocallyCompactSpace M₁] [LocallyCompactSpace M₂]
    (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂))
    {Φ₁ : g₁.PseudoIsom} {Φ₂ : g₂.PseudoIsom}
    (h₁ : Φ₁ ∈ g₁.isomIdentityComponent) (h₂ : Φ₂ ∈ g₂.isomIdentityComponent) :
    prodCongrHom g₁ g₂ (Φ₁, Φ₂) ∈ (g₁.prod g₂).isomIdentityComponent :=
  ContMDiffNondegenerateMetric.apply_mem_isomIdentityComponent_of_continuous
    (G := g₁.isomIdentityComponent × g₂.isomIdentityComponent)
    (φ := (prodCongrHom g₁ g₂).comp
      (g₁.isomIdentityComponent.subtype.prodMap g₂.isomIdentityComponent.subtype))
    ((continuous_prodCongrHom g₁ g₂).comp
      (continuous_subtype_val.prodMap continuous_subtype_val))
    (⟨Φ₁, h₁⟩, ⟨Φ₂, h₂⟩)

end PseudoRiemannianIsometry

/-- **Orthogonal products of homogeneous pseudo-Riemannian manifolds are homogeneous.** -/
instance instIsHomogeneousPseudoRiemannianProd
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    [IsHomogeneousPseudoRiemannian g₁] [IsHomogeneousPseudoRiemannian g₂] :
    IsHomogeneousPseudoRiemannian (g₁.prod g₂) where
  isPretransitive := ⟨fun p q ↦ by
    obtain ⟨Φ₁, hΦ₁⟩ := exists_pseudoIsom_apply_eq (g := g₁) p.1 q.1
    obtain ⟨Φ₂, hΦ₂⟩ := exists_pseudoIsom_apply_eq (g := g₂) p.2 q.2
    exact ⟨Φ₁.prodCongr Φ₂, by simp [hΦ₁, hΦ₂]⟩⟩

end ProductMetric

end TauCeti.Manifold

end
