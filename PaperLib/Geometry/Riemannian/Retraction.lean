/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Retractions, vector transports, and geodesic convexity on Riemannian manifolds

This module formalizes foundational definitions and first-order inequalities for smooth
optimization on Riemannian manifolds: retractions `R : T M → M`, inverse retractions on
subsets, linear vector transports `𝒯 : T M ⊕ T M → T M` along retractions together with their
adjoints and inverses, geodesic convexity of sets and functions, first-order supporting
inequalities for smooth geodesically convex functions, geodesic `L`-smoothness, and
`L`-retraction-smoothness.

## Main declarations

* `RiemannianOptimization.Retraction`: smooth map `R : ∀ x : M, TangentSpace I x → M` satisfying
  `R x 0 = x` and `D(R x)(0) = id`.
* `RiemannianOptimization.Retraction.euclidean`: the canonical addition retraction on a normed
  vector space.
* `RiemannianOptimization.InverseRetraction`: local inverse `R_x⁻¹` on a subset `s ⊆ M`, jointly
  continuous on `s ×ˢ s`.
* `RiemannianOptimization.VectorTransport`, `RiemannianOptimization.IsAdjointVectorTransport`,
  and `RiemannianOptimization.IsInverseVectorTransport`: linear vector transport along a
  retraction, its metric adjoint, and its inverse.
* `RiemannianOptimization.GeodesicallyConvexSetOn` and
  `RiemannianOptimization.GeodesicallyConvexOn`: geodesic convexity along retraction curves.
* `RiemannianOptimization.GeodesicallyConvexOn.inner_mgradient_le_sub`: first-order lower bound
  `⟪mgradient I h x, invR.inv x y⟫_ℝ ≤ h y - h x` for differentiable geodesically convex
  functions.
* `RiemannianOptimization.IsGeodesicallyLSmooth` and
  `RiemannianOptimization.IsRetractionLSmooth`: quadratic descent upper bounds along geodesics
  and retractions.

## References

* P.-A. Absil, R. Mahony, and R. Sepulchre, *Optimization Algorithms on Matrix Manifolds*,
  Princeton University Press, 2008, Ch. 4 & 8.
* H. Sato, *Riemannian Optimization and Its Applications*, Springer, 2021, Ch. 3.
* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, Cambridge University Press,
  2023, Ch. 3, 10, 11.
* M. Weber and S. Sra, "Riemannian optimization via Frank-Wolfe methods", *Math. Program.*,
  199 (2023), 525–556.
-/

public section

open Bundle Filter Manifold Set Topology
open scoped Bundle ContDiff Manifold Topology

noncomputable section

namespace RiemannianOptimization

section Retraction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I M) in
/-- A smooth **retraction** on a smooth manifold `M` is a family of smooth maps
`R x : TangentSpace I x → M` satisfying `R x 0 = x` and `D(R x)(0) = id_{T_x M}`. -/
structure Retraction where
  /-- The underlying map `x ↦ v ↦ R_x(v)` from tangent spaces to the manifold. -/
  toFun : ∀ x : M, TangentSpace I x → M
  /-- Smoothness of `v ↦ R_x(v)` at every base point `x`. -/
  contMDiff_apply : ∀ x : M, ContMDiff 𝓘(ℝ, E) I ∞ (fun v : E ↦ toFun x v)
  /-- Centring condition `R_x(0) = x`. -/
  zero_apply : ∀ x : M, toFun x 0 = x
  /-- Local rigidity `D(R_x)(0) = id_{T_x M}`. -/
  mfderiv_zero_apply : ∀ (x : M) (v : TangentSpace I x),
    mfderiv 𝓘(ℝ, E) I (fun w : E ↦ toFun x w) 0 v = (v : TangentSpace I (toFun x 0))

namespace Retraction

@[ext]
theorem ext {R₁ R₂ : Retraction I M} (h : ∀ x v, R₁.toFun x v = R₂.toFun x v) : R₁ = R₂ := by
  cases R₁
  cases R₂
  congr
  funext x v
  exact h x v

/-- Differentiability of `v ↦ R x v` on the manifold at every tangent vector `v`. -/
theorem mdifferentiableAt_apply (R : Retraction I M) (x : M) (v : TangentSpace I x) :
    MDifferentiableAt 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x w) v :=
  (R.contMDiff_apply x).mdifferentiable (by simp) v

/-- The directional derivative of `t ↦ R x (t • v)` at `t = 0` is `v`. -/
theorem mfderiv_smul_zero (R : Retraction I M) (x : M) (v : TangentSpace I x) :
    mfderiv 𝓘(ℝ) I (fun t : ℝ ↦ R.toFun x (t • v)) 0 (1 : ℝ) =
      (v : TangentSpace I (R.toFun x 0)) := by
  let vE : E := v
  have hline : HasFDerivAt (fun t : ℝ ↦ t • vE)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight vE) 0 := by
    simpa using (hasFDerivAt_id (0 : ℝ)).smul_const vE
  have hR : HasMFDerivAt 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x w) ((0 : ℝ) • vE)
      (mfderiv 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x w) 0) := by
    rw [zero_smul]
    exact (R.mdifferentiableAt_apply x 0).hasMFDerivAt
  have hcomp : HasMFDerivAt 𝓘(ℝ) I ((fun w : E ↦ R.toFun x w) ∘ fun t : ℝ ↦ t • vE) 0
      ((mfderiv 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x w) 0).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight vE)) :=
    hR.comp 0 hline.hasMFDerivAt
  change mfderiv 𝓘(ℝ) I ((fun w : E ↦ R.toFun x w) ∘ fun t : ℝ ↦ t • vE) 0 (1 : ℝ) = _
  rw [hcomp.mfderiv]
  change mfderiv 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x w) 0 ((1 : ℝ) • vE) = _
  rw [one_smul]
  exact R.mfderiv_zero_apply x v

/-- On any normed space `F`, `R_x(v) = x + v` defines a canonical retraction. -/
def euclidean (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Retraction 𝓘(ℝ, F) F where
  toFun x v := x + NormedSpace.fromTangentSpace x v
  contMDiff_apply x := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_const.add contDiff_id
  zero_apply x := add_zero x
  mfderiv_zero_apply x v := by
    have hf : HasFDerivAt (fun w : F ↦ x + w) (ContinuousLinearMap.id ℝ F) 0 := by
      have h0 : HasFDerivAt (fun w : F ↦ x + w) ((0 : F →L[ℝ] F) + ContinuousLinearMap.id ℝ F) 0 :=
        (hasFDerivAt_const x (0 : F)).add (hasFDerivAt_id (0 : F))
      rwa [zero_add] at h0
    change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun w : F ↦ x + w) 0 v = _
    rw [hf.hasMFDerivAt.mfderiv]
    rfl

@[simp]
theorem euclidean_apply (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    (euclidean F).toFun x v = x + NormedSpace.fromTangentSpace x v := by
  simp [euclidean]

end Retraction

variable {R : Retraction I M}

/-- An **inverse retraction** `R_x⁻¹` on a subset `s ⊆ M`, inverting `R x` on `s` and jointly
continuous on `s ×ˢ s`. -/
structure InverseRetraction [IsManifold I 1 M] (R : Retraction I M) (s : Set M) where
  /-- The inverse map `(x, y) ↦ R_x⁻¹(y) ∈ T_x M`. -/
  inv : ∀ x : M, M → TangentSpace I x
  /-- Right inverse property `R_x(R_x⁻¹(y)) = y` for `x, y ∈ s`. -/
  right_inv : ∀ {x y : M}, x ∈ s → y ∈ s → R.toFun x (inv x y) = y
  /-- Left inverse property `R_x⁻¹(R_x(v)) = v` whenever `x ∈ s` and `R_x(v) ∈ s`. -/
  left_inv : ∀ {x : M} {v : TangentSpace I x}, x ∈ s → R.toFun x v ∈ s → inv x (R.toFun x v) = v
  /-- Joint continuity of `(x, y) ↦ (x, R_x⁻¹(y))` in the tangent bundle on `s ×ˢ s`. -/
  continuousOn_bundle :
    ContinuousOn (fun p : M × M ↦ (TotalSpace.mk' E p.1 (inv p.1 p.2) : TangentBundle I M))
      (s ×ˢ s)

namespace InverseRetraction

/-- At any `x ∈ s`, `R_x⁻¹(x) = 0`. -/
@[simp]
theorem inv_self [IsManifold I 1 M] {s : Set M} (invR : InverseRetraction R s)
    {x : M} (hx : x ∈ s) :
    invR.inv x x = 0 := by
  have h0 : R.toFun x (0 : TangentSpace I x) ∈ s := by
    rw [R.zero_apply]
    exact hx
  calc
    invR.inv x x = invR.inv x (R.toFun x 0) := by rw [R.zero_apply]
    _ = 0 := invR.left_inv hx h0

/-- The canonical inverse retraction `R_x⁻¹(y) = y - x` on any subset `s` of a normed space `F`. -/
def euclidean (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Set F) :
    InverseRetraction (Retraction.euclidean F) s where
  inv x y := (NormedSpace.fromTangentSpace x).symm (y - x)
  right_inv {_ _} _ _ := by
    simp [Retraction.euclidean]
  left_inv {_ _} _ _ := by
    simp [Retraction.euclidean]
  continuousOn_bundle := by
    let triv := trivializationAt F (TangentSpace 𝓘(ℝ, F)) (0 : F)
    have htriv : triv.baseSet = univ := by simp [triv]
    have hsymm : ContinuousOn
        (fun z : F × F ↦ (⟨z.1, triv.symm z.1 z.2⟩ : TangentBundle 𝓘(ℝ, F) F)) univ := by
      simpa [htriv] using triv.continuousOn_symm
    have hmap : Continuous (fun p : F × F ↦ (p.1, p.2 - p.1)) :=
      continuous_fst.prodMk (continuous_snd.sub continuous_fst)
    have hcomp : ContinuousOn
        (fun p : F × F ↦ (⟨p.1, triv.symm p.1 (p.2 - p.1)⟩ : TangentBundle 𝓘(ℝ, F) F))
        (s ×ˢ s) :=
      hsymm.comp (hmap.continuousOn (s := s ×ˢ s)) (fun _ _ ↦ mem_univ _)
    have heq : (fun p : F × F ↦ (⟨p.1, triv.symm p.1 (p.2 - p.1)⟩ : TangentBundle 𝓘(ℝ, F) F)) =
        (fun p : F × F ↦
          (TotalSpace.mk' F p.1 ((NormedSpace.fromTangentSpace p.1).symm (p.2 - p.1)) :
            TangentBundle 𝓘(ℝ, F) F)) := by
      funext ⟨p₁, p₂⟩
      ext
      · rfl
      · have happ :
            triv ⟨p₁, (NormedSpace.fromTangentSpace p₁).symm (p₂ - p₁)⟩ = (p₁, p₂ - p₁) := by
          ext
          · rfl
          · dsimp [triv]
            simp only [map_sub, trivializationAt_model_space_apply]
            unfold NormedSpace.fromTangentSpace
            rfl
        have hsymm_eq := congrArg TotalSpace.snd
          (triv.symm_apply_apply
            (x := (TotalSpace.mk' F p₁ ((NormedSpace.fromTangentSpace p₁).symm (p₂ - p₁)) :
              TangentBundle 𝓘(ℝ, F) F)) (by simp [triv]))
        rw [happ, ← triv.mk_symm (mem_univ p₁) (p₂ - p₁)] at hsymm_eq
        exact heq_of_eq hsymm_eq
    rwa [heq] at hcomp

@[simp]
theorem euclidean_inv (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Set F)
    (x y : F) :
    (euclidean F s).inv x y = (NormedSpace.fromTangentSpace x).symm (y - x) := by
  simp [euclidean]

end InverseRetraction

/-- A **vector transport** `𝒯` associated with a retraction `R` is a family of linear maps
`𝒯_{x, d} : T_x M →ₗ[ℝ] T_{R_x(d)} M` satisfying `𝒯_{x, 0} = id`. -/
structure VectorTransport (R : Retraction I M) where
  /-- Transport of `ξ ∈ T_x M` along `d ∈ T_x M` to `T_{R_x(d)} M`. -/
  trans : ∀ (x : M) (d : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R.toFun x d)
  /-- Transport along the zero vector is the identity. -/
  zero_apply : ∀ (x : M) (ξ : TangentSpace I x),
    trans x 0 ξ = (ξ : TangentSpace I (R.toFun x 0))

/-- Predicate asserting that `𝒯Adj` is the metric adjoint of a vector transport `𝒯`. -/
def IsAdjointVectorTransport [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (𝒯 : VectorTransport R)
    (𝒯Adj : ∀ (x : M) (d : TangentSpace I x),
      TangentSpace I (R.toFun x d) →ₗ[ℝ] TangentSpace I x) : Prop :=
  ∀ (x : M) (d : TangentSpace I x) (ξ : TangentSpace I (R.toFun x d)) (ζ : TangentSpace I x),
    inner ℝ ξ (𝒯.trans x d ζ) = inner ℝ (𝒯Adj x d ξ) ζ

/-- Predicate asserting that `𝒯Inv` is the fibrewise inverse of a vector transport `𝒯`. -/
def IsInverseVectorTransport (𝒯 : VectorTransport R)
    (𝒯Inv : ∀ (x : M) (d : TangentSpace I x),
      TangentSpace I (R.toFun x d) →ₗ[ℝ] TangentSpace I x) : Prop :=
  ∀ (x : M) (d : TangentSpace I x) (ζ : TangentSpace I x),
    𝒯Inv x d (𝒯.trans x d ζ) = ζ

/-- On a normed space `F`, the identity transport `𝒯_{x, d}(ξ) = ξ` is a vector transport. -/
def VectorTransport.euclidean (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    VectorTransport (Retraction.euclidean F) where
  trans _ _ := LinearMap.id
  zero_apply _ _ := rfl

section GeodesicConvexity

variable [IsManifold I 1 M] {s : Set M} {invR : InverseRetraction R s}

/-- A subset `s ⊆ M` is **geodesically convex** with respect to `(R, invR)` if for every
`x, y ∈ s` and `t ∈ [0, 1]`, the interpolating curve point `R_x(t • R_x⁻¹(y))` lies in `s`. -/
@[expose]
def GeodesicallyConvexSetOn (R : Retraction I M) (invR : InverseRetraction R s)
    (s : Set M) : Prop :=
  ∀ ⦃x y : M⦄, x ∈ s → y ∈ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
    R.toFun x (t • invR.inv x y) ∈ s

/-- A function `h : M → ℝ` is **geodesically convex** on `s` with respect to `(R, invR)` if for
all `x, y ∈ s` and `t ∈ [0, 1]`, `h(R_x(t • R_x⁻¹(y))) ≤ (1 - t) h(x) + t h(y)`. -/
@[expose]
def GeodesicallyConvexOn (R : Retraction I M) (invR : InverseRetraction R s)
    (s : Set M) (h : M → ℝ) : Prop :=
  GeodesicallyConvexSetOn R invR s ∧
    ∀ ⦃x y : M⦄, x ∈ s → y ∈ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
      h (R.toFun x (t • invR.inv x y)) ≤ (1 - t) * h x + t * h y

namespace GeodesicallyConvexOn

/-- Jensen inequality along retraction curves (`Proposition 2.2`). -/
theorem apply_retraction_le {h : M → ℝ}
    (hh : GeodesicallyConvexOn R invR s h) {x y : M} (hx : x ∈ s) (hy : y ∈ s)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    h (R.toFun x (t • invR.inv x y)) ≤ (1 - t) * h x + t * h y :=
  hh.2 hx hy ht₀ ht₁

/-- On a normed space `F`, ordinary convexity `ConvexOn ℝ s h` implies geodesic convexity with
respect to the Euclidean retraction. -/
theorem euclidean_of_convexOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set F} {h : F → ℝ} (hh : ConvexOn ℝ s h) :
    GeodesicallyConvexOn (Retraction.euclidean F) (InverseRetraction.euclidean F s) s h := by
  refine ⟨fun {x y} hx hy {t} ht₀ ht₁ ↦ ?_, fun {x y} hx hy {t} ht₀ ht₁ ↦ ?_⟩
  · have hpt : (Retraction.euclidean F).toFun x
        (t • (InverseRetraction.euclidean F s).inv x y) = (1 - t) • x + t • y := by
      simp only [Retraction.euclidean_apply, InverseRetraction.euclidean_inv, map_smul]
      change x + t • (y - x) = (1 - t) • x + t • y
      module
    rw [hpt]
    exact hh.1 hx hy (sub_nonneg.2 ht₁) ht₀ (sub_add_cancel 1 t)
  · have hpt : (Retraction.euclidean F).toFun x
        (t • (InverseRetraction.euclidean F s).inv x y) = (1 - t) • x + t • y := by
      simp only [Retraction.euclidean_apply, InverseRetraction.euclidean_inv, map_smul]
      change x + t • (y - x) = (1 - t) • x + t • y
      module
    rw [hpt]
    simpa [smul_eq_mul] using hh.2 hx hy (sub_nonneg.2 ht₁) ht₀ (sub_add_cancel 1 t)

/-- **First-order supporting inequality** for differentiable geodesically convex functions
(`Proposition 2.1`): `⟪mgradient I h x, R_x⁻¹(y)⟫_ℝ ≤ h(y) - h(x)` for all `x, y ∈ s`. -/
theorem inner_mgradient_le_sub
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {h : M → ℝ}
    (hh : GeodesicallyConvexOn R invR s h)
    {x y : M} (hx : x ∈ s) (hy : y ∈ s)
    (hdiff : MDifferentiableAt I 𝓘(ℝ) h x) :
    inner ℝ (TauCeti.Manifold.mgradient I h x) (invR.inv x y) ≤ h y - h x := by
  let v : TangentSpace I x := invR.inv x y
  let vE : E := v
  set γ : ℝ → M := fun t ↦ R.toFun x (t • vE) with hγ_def
  let φ : ℝ → ℝ := h ∘ γ
  have hγ0 : γ 0 = x := by
    simp only [hγ_def, zero_smul]
    exact R.zero_apply x
  have hline : HasFDerivAt (fun t : ℝ ↦ t • vE)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight vE) 0 := by
    simpa using (hasFDerivAt_id (0 : ℝ)).smul_const vE
  have hR0 : HasMFDerivAt 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x w) ((0 : ℝ) • vE)
      (mfderiv 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x w) 0) := by
    rw [zero_smul]
    exact (R.mdifferentiableAt_apply x 0).hasMFDerivAt
  have hγ_deriv : HasMFDerivAt 𝓘(ℝ) I ((fun w : E ↦ R.toFun x w) ∘ fun t : ℝ ↦ t • vE) 0
      ((mfderiv 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x w) 0).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight vE)) :=
    hR0.comp 0 hline.hasMFDerivAt
  have hh0 : HasMFDerivAt I 𝓘(ℝ) h (γ 0) (mfderiv I 𝓘(ℝ) h (γ 0)) := by
    rw [hγ0]
    exact hdiff.hasMFDerivAt
  have hφ_mderiv : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) φ 0
      ((mfderiv I 𝓘(ℝ) h (γ 0)).comp
        ((mfderiv 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x w) 0).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight vE))) :=
    hh0.comp 0 hγ_deriv
  have hφ_hasDeriv : HasDerivAt φ
      (((mfderiv I 𝓘(ℝ) h (γ 0)).comp
        ((mfderiv 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x w) 0).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight vE))) (1 : ℝ)) 0 := by
    have hfd := by
      simpa using hφ_mderiv.2
    exact hfd.hasDerivAt
  have hderiv_eq :
      ((mfderiv I 𝓘(ℝ) h (γ 0)).comp
        ((mfderiv 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x w) 0).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight vE))) (1 : ℝ) =
      inner ℝ (TauCeti.Manifold.mgradient I h x) v := by
    change mfderiv I 𝓘(ℝ) h (γ 0)
      (mfderiv 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x w) 0 ((1 : ℝ) • vE)) = _
    rw [one_smul, R.mfderiv_zero_apply]
    have h_dep : ∀ y : M, y = x →
        mfderiv I 𝓘(ℝ) h y (v : TangentSpace I y) =
          inner ℝ (TauCeti.Manifold.mgradient I h x) v := by
      rintro y rfl
      rw [TauCeti.Manifold.inner_mgradient]
      rfl
    exact h_dep (γ 0) hγ0
  rw [hderiv_eq] at hφ_hasDeriv
  have hslope : Tendsto (slope φ 0) (𝓝[≠] 0)
      (𝓝 (inner ℝ (TauCeti.Manifold.mgradient I h x) v)) :=
    (hasDerivAt_iff_tendsto_slope.1 hφ_hasDeriv)
  have hslope_nhds : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0)
      (𝓝 (inner ℝ (TauCeti.Manifold.mgradient I h x) v)) := by
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht)
    refine (hslope.mono_left hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_field]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (φ t - φ 0) / t ≤ h y - h x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hh.2 hx hy (le_of_lt ht.1) (le_of_lt ht.2)
    have hφ0 : φ 0 = h x := by simp [φ, hγ0]
    rw [hφ0, div_le_iff₀ ht.1]
    have hφt : φ t ≤ (1 - t) * h x + t * h y := hconv
    linarith
  exact le_of_tendsto hslope_nhds hev

end GeodesicallyConvexOn

section Smoothness

variable [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A function `f : M → ℝ` is **geodesically `L`-smooth** on `s` with respect to `(R, invR)`
and a metric `dist` if `f(y) ≤ f(x) + ⟪mgradient I f x, R_x⁻¹(y)⟫_ℝ + (L / 2) dist(x, y)^2` for
all `x, y ∈ s`. -/
@[expose]
def IsGeodesicallyLSmooth [Dist M] (R : Retraction I M) (invR : InverseRetraction R s)
    (s : Set M) (L : ℝ) (f : M → ℝ) : Prop :=
  ∀ ⦃x y : M⦄, x ∈ s → y ∈ s →
    f y ≤ f x + inner ℝ (TauCeti.Manifold.mgradient I f x) (invR.inv x y) +
      (L / 2) * dist x y ^ 2

/-- A function `f : M → ℝ` is **`L`-retraction-smooth** on `s` with respect to `R` if for every
`x ∈ s` and `η ∈ T_x M` with `R_x(η) ∈ s`,
`f(R_x(η)) ≤ f(x) + ⟪mgradient I f x, η⟫_ℝ + (L / 2) ‖η‖^2`. -/
@[expose]
def IsRetractionLSmooth (R : Retraction I M) (s : Set M) (L : ℝ) (f : M → ℝ) : Prop :=
  ∀ ⦃x : M⦄, x ∈ s → ∀ ⦃η : TangentSpace I x⦄, R.toFun x η ∈ s →
    f (R.toFun x η) ≤ f x + inner ℝ (TauCeti.Manifold.mgradient I f x) η +
      (L / 2) * ‖η‖ ^ 2

end Smoothness

end GeodesicConvexity

end Retraction

end RiemannianOptimization
