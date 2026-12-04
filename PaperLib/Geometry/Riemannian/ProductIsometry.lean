/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Sphere.Connected

/-!
# Product Isometry Splitting and Compact-Factor Quotient Projections

This module proves under standard Lean axioms that the full Riemannian isometry group of a
Riemannian product `(M × N, g_M ⊕ g_N)` of smooth, connected, Hausdorff, finite-dimensional
Einstein manifolds with distinct Ricci curvature constants `c₁ ≠ c₂` splits canonically as the
direct product `Isom(M × N) ≃* Isom(M) × Isom(N)`, instantiates this splitting on classical
constant-curvature model products, and develops the projection theory of properly discontinuous
product actions with compact first factor.

## Main definitions

* `PaperLib.Manifold.riemannianIsometryProd`: product of two Riemannian isometries.
* `PaperLib.Manifold.isomProdHom`: canonical group homomorphism
  `TauCeti.Isom I M × TauCeti.Isom J N →* TauCeti.Isom (I.prod J) (M × N)`.
* `PaperLib.Manifold.isomProdMulEquiv`: canonical splitting group isomorphism
  `TauCeti.Isom (I.prod J) (M × N) ≃* TauCeti.Isom I M × TauCeti.Isom J N` under distinct
  constant Ricci curvatures `c₁ ≠ c₂`.
* `PaperLib.Manifold.sphereEuclideanIsomProdMulEquiv`,
  `PaperLib.Manifold.sphereUpperHalfSpaceIsomProdMulEquiv`,
  `PaperLib.Manifold.euclideanUpperHalfSpaceIsomProdMulEquiv`,
  `PaperLib.Manifold.sphereThreeRealIsomProdMulEquiv`,
  `PaperLib.Manifold.sphereTwoEuclideanTwoIsomProdMulEquiv`,
  `PaperLib.Manifold.sphereTwoHyperbolicPlaneIsomProdMulEquiv`: model-product instantiations.
* `PaperLib.Manifold.isomProdSndHom`: second-factor projection
  `TauCeti.Isom (I.prod J) (M × N) →* TauCeti.Isom J N` induced by `isomProdMulEquiv`.

## Main results

* `PaperLib.Manifold.isomProdHom_injective`: injectivity of `isomProdHom` on nonempty manifolds.
* `PaperLib.Manifold.mfderiv_fst_vertical_eq_zero_of_ricci_ne`,
  `PaperLib.Manifold.mfderiv_snd_horizontal_eq_zero_of_ricci_ne`: preservation of the horizontal
  and vertical tangent distributions under distinct constant Ricci curvatures.
* `PaperLib.Manifold.existsUnique_isomProdHom_eq_of_ricci_ne`,
  `PaperLib.Manifold.isomProdHom_bijective_of_ricci_ne`: unique product splitting and bijectivity
  of `isomProdHom`.
* `PaperLib.Manifold.ricciTensor_sphere_self`, `PaperLib.Manifold.ricciTensor_euclidean_self`,
  `PaperLib.Manifold.ricciTensor_upperHalfSpace_self`,
  `PaperLib.Manifold.ricciTensor_upperHalfPlane_self`: constant-Ricci diagonal formulas for
  round spheres, Euclidean spaces, and hyperbolic upper half-spaces.
* `PaperLib.Manifold.finite_ker_snd_comp_subtype`,
  `PaperLib.Manifold.properlyDiscontinuousSMul_range_snd_comp_subtype`,
  `PaperLib.Manifold.compactSpace_orbitRel_quotient_range_snd_comp_subtype`: finite kernel,
  properly discontinuous projected action, and compact quotient descent for product actions with
  compact first factor, together with their `TauCeti.Isom` corollaries
  `PaperLib.Manifold.finite_ker_isomProdSndHom_comp_subtype`,
  `PaperLib.Manifold.properlyDiscontinuousSMul_range_isomProdSndHom_comp_subtype`, and
  `PaperLib.Manifold.compactSpace_orbitRel_quotient_range_isomProdSndHom_comp_subtype`.

## References

* P. Petersen, *Riemannian Geometry*, 2nd ed., Graduate Texts in Mathematics **171**, Springer,
  New York, 2006, DOI `10.1007/978-0-387-29403-2`.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics
  **176**, Springer, Cham, 2018, DOI `10.1007/978-3-319-91755-9`.
* A. L. Besse, *Einstein Manifolds*, Springer-Verlag, Berlin, 1987,
  DOI `10.1007/978-3-540-74311-8`.
* P. Scott, *The geometries of 3-manifolds*, Bull. London Math. Soc. **15** (1983), no. 5,
  401–487, DOI `10.1112/blms/15.5.401`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Module Set TauCeti TauCeti.Manifold
  Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace PaperLib.Manifold

/-! ### 1. Product of Riemannian Isometries -/

section ProductHom

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']
  [RiemannianBundle (fun y : N' ↦ TangentSpace J' y)]

private def diffeomorphProd
    (Φ₁ : TauCeti.RiemannianIsometry I I' M M')
    (Φ₂ : TauCeti.RiemannianIsometry J J' N N') :
    (M × N) ≃ₘ^∞⟮I.prod J, I'.prod J'⟯ (M' × N') where
  toFun := Prod.map Φ₁ Φ₂
  invFun := Prod.map Φ₁.symm Φ₂.symm
  left_inv p := Prod.ext (Φ₁.symm_apply_apply p.fst) (Φ₂.symm_apply_apply p.snd)
  right_inv p := Prod.ext (Φ₁.apply_symm_apply p.fst) (Φ₂.apply_symm_apply p.snd)
  contMDiff_toFun :=
    (Φ₁.toDiffeomorph.contMDiff.comp contMDiff_fst).prodMk
      (Φ₂.toDiffeomorph.contMDiff.comp contMDiff_snd)
  contMDiff_invFun :=
    (Φ₁.symm.toDiffeomorph.contMDiff.comp contMDiff_fst).prodMk
      (Φ₂.symm.toDiffeomorph.contMDiff.comp contMDiff_snd)

private lemma tangentSpaceProdEquiv_mfderiv_diffeomorphProd
    (Φ₁ : TauCeti.RiemannianIsometry I I' M M')
    (Φ₂ : TauCeti.RiemannianIsometry J J' N N')
    (p : M × N) (v : TangentSpace (I.prod J) p) :
    tangentSpaceProdEquiv (Φ₁ p.fst, Φ₂ p.snd)
        (mfderiv (I.prod J) (I'.prod J') (diffeomorphProd Φ₁ Φ₂) p v) =
      (mfderiv I I' Φ₁ p.fst (tangentSpaceProdEquiv p v).fst,
       mfderiv J J' Φ₂ p.snd (tangentSpaceProdEquiv p v).snd) := by
  have hΦ₁ : MDifferentiableAt I I' Φ₁ p.fst :=
    Φ₁.toDiffeomorph.contMDiff.mdifferentiable (by simp) p.fst
  have hΦ₂ : MDifferentiableAt J J' Φ₂ p.snd :=
    Φ₂.toDiffeomorph.contMDiff.mdifferentiable (by simp) p.snd
  have h1 : MDifferentiableAt (I.prod J) I' (fun q : M × N ↦ Φ₁ q.fst) p :=
    hΦ₁.comp p mdifferentiableAt_fst
  have h2 : MDifferentiableAt (I.prod J) J' (fun q : M × N ↦ Φ₂ q.snd) p :=
    hΦ₂.comp p mdifferentiableAt_snd
  have hfun : (⇑(diffeomorphProd Φ₁ Φ₂) : M × N → M' × N') =
      fun q ↦ (Φ₁ q.fst, Φ₂ q.snd) := rfl
  have hcomp1 : mfderiv (I.prod J) I' (fun q : M × N ↦ Φ₁ q.fst) p =
      (mfderiv I I' Φ₁ p.fst).comp (mfderiv (I.prod J) I Prod.fst p) :=
    mfderiv_comp p hΦ₁ mdifferentiableAt_fst
  have hcomp2 : mfderiv (I.prod J) J' (fun q : M × N ↦ Φ₂ q.snd) p =
      (mfderiv J J' Φ₂ p.snd).comp (mfderiv (I.prod J) J Prod.snd p) :=
    mfderiv_comp p hΦ₂ mdifferentiableAt_snd
  have hprod := mfderiv_prodMk h1 h2
  rw [hfun, hprod, hcomp1, hcomp2, mfderiv_fst, mfderiv_snd,
    tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply]
  rfl

/-- Product of two Riemannian isometries `Φ₁ : M → M'` and `Φ₂ : N → N'` acting componentwise
on the Riemannian product `M × N → M' × N'`. -/
def riemannianIsometryProd
    (Φ₁ : TauCeti.RiemannianIsometry I I' M M')
    (Φ₂ : TauCeti.RiemannianIsometry J J' N N') :
    TauCeti.RiemannianIsometry (I.prod J) (I'.prod J') (M × N) (M' × N') where
  toDiffeomorph := diffeomorphProd Φ₁ Φ₂
  inner_mfderiv' p v w := by
    rw [inner_tangentSpace_prod, inner_tangentSpace_prod]
    have hv := tangentSpaceProdEquiv_mfderiv_diffeomorphProd Φ₁ Φ₂ p v
    have hw := tangentSpaceProdEquiv_mfderiv_diffeomorphProd Φ₁ Φ₂ p w
    change inner ℝ
        (tangentSpaceProdEquiv (Φ₁ p.fst, Φ₂ p.snd)
          (mfderiv (I.prod J) (I'.prod J') (diffeomorphProd Φ₁ Φ₂) p v)).fst
        (tangentSpaceProdEquiv (Φ₁ p.fst, Φ₂ p.snd)
          (mfderiv (I.prod J) (I'.prod J') (diffeomorphProd Φ₁ Φ₂) p w)).fst +
      inner ℝ
        (tangentSpaceProdEquiv (Φ₁ p.fst, Φ₂ p.snd)
          (mfderiv (I.prod J) (I'.prod J') (diffeomorphProd Φ₁ Φ₂) p v)).snd
        (tangentSpaceProdEquiv (Φ₁ p.fst, Φ₂ p.snd)
          (mfderiv (I.prod J) (I'.prod J') (diffeomorphProd Φ₁ Φ₂) p w)).snd = _
    rw [hv, hw, Φ₁.inner_mfderiv, Φ₂.inner_mfderiv]

/-- Pointwise evaluation of `riemannianIsometryProd`. -/
@[simp]
theorem riemannianIsometryProd_apply
    (Φ₁ : TauCeti.RiemannianIsometry I I' M M')
    (Φ₂ : TauCeti.RiemannianIsometry J J' N N') (p : M × N) :
    riemannianIsometryProd Φ₁ Φ₂ p = (Φ₁ p.fst, Φ₂ p.snd) := by
  rfl

/-- The inverse of a product Riemannian isometry is the product of the inverses. -/
@[simp]
theorem riemannianIsometryProd_symm
    (Φ₁ : TauCeti.RiemannianIsometry I I' M M')
    (Φ₂ : TauCeti.RiemannianIsometry J J' N N') :
    (riemannianIsometryProd Φ₁ Φ₂).symm = riemannianIsometryProd Φ₁.symm Φ₂.symm := by
  apply TauCeti.RiemannianIsometry.ext
  rintro ⟨x, y⟩
  apply (riemannianIsometryProd Φ₁ Φ₂).injective
  change (riemannianIsometryProd Φ₁ Φ₂) ((riemannianIsometryProd Φ₁ Φ₂).symm (x, y)) =
    (riemannianIsometryProd Φ₁ Φ₂) ((riemannianIsometryProd Φ₁.symm Φ₂.symm) (x, y))
  rw [TauCeti.RiemannianIsometry.apply_symm_apply, riemannianIsometryProd_apply,
    riemannianIsometryProd_apply, Φ₁.apply_symm_apply, Φ₂.apply_symm_apply]

/-- Canonical group homomorphism `Isom(M) × Isom(N) →* Isom(M × N)` sending `(Φ₁, Φ₂)` to
the product isometry `Φ₁ × Φ₂`. -/
def isomProdHom :
    TauCeti.Isom I M × TauCeti.Isom J N →* TauCeti.Isom (I.prod J) (M × N) where
  toFun Φ := riemannianIsometryProd Φ.fst Φ.snd
  map_one' := by
    apply TauCeti.RiemannianIsometry.ext
    rintro ⟨x, y⟩
    simp only [riemannianIsometryProd_apply, Prod.fst_one, Prod.snd_one,
      TauCeti.RiemannianIsometry.one_apply]
  map_mul' Φ Ψ := by
    apply TauCeti.RiemannianIsometry.ext
    rintro ⟨x, y⟩
    simp [TauCeti.RiemannianIsometry.mul_apply]

/-- Pointwise evaluation of `isomProdHom`. -/
@[simp]
theorem isomProdHom_apply (Φ : TauCeti.Isom I M × TauCeti.Isom J N) (p : M × N) :
    isomProdHom Φ p = (Φ.fst p.fst, Φ.snd p.snd) := by
  rfl

/-- On nonempty Riemannian manifolds `M` and `N`, the product isometry homomorphism
`Isom(M) × Isom(N) →* Isom(M × N)` is injective. -/
theorem isomProdHom_injective [Nonempty M] [Nonempty N] :
    Injective (isomProdHom (I := I) (J := J) (M := M) (N := N)) := by
  intro ⟨Φ₁, Φ₂⟩ ⟨Ψ₁, Ψ₂⟩ h
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨y₀⟩ := ‹Nonempty N›
  apply Prod.ext
  · apply TauCeti.RiemannianIsometry.ext
    intro x
    exact congrArg Prod.fst (DFunLike.congr_fun h (x, y₀))
  · apply TauCeti.RiemannianIsometry.ext
    intro y
    exact congrArg Prod.snd (DFunLike.congr_fun h (x₀, y))

end ProductHom

/-! ### 2. Product Isometry Splitting via Distinct Constant Ricci Curvatures -/

section ProdMfderivHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

private lemma mfderiv_prodMk_const_id (x : M) (y : N) (w : TangentSpace J y) :
    mfderiv J (I.prod J) (fun y' : N ↦ (x, y')) y w =
      (tangentSpaceProdEquiv (x, y)).symm (0, w) := by
  have h := mfderiv_prodMk (I := J) (I' := I) (I'' := J)
    (mdifferentiableAt_const (c := x) (x := y)) (mdifferentiableAt_id (I := J) (x := y))
  change mfderiv J (I.prod J) (fun y' : N ↦ (x, id y')) y w = _
  rw [h, tangentSpaceProdEquiv_symm_apply]
  change (mfderiv J I (fun _ : N ↦ x) y w, mfderiv J J id y w) = (0, w)
  rw [mfderiv_const, mfderiv_id]
  rfl

private lemma mfderiv_prodMk_id_const (x : M) (y : N) (v : TangentSpace I x) :
    mfderiv I (I.prod J) (fun x' : M ↦ (x', y)) x v =
      (tangentSpaceProdEquiv (x, y)).symm (v, 0) := by
  have h := mfderiv_prodMk (I := I) (I' := I) (I'' := J)
    (mdifferentiableAt_id (I := I) (x := x)) (mdifferentiableAt_const (c := y) (x := x))
  change mfderiv I (I.prod J) (fun x' : M ↦ (id x', y)) x v = _
  rw [h, tangentSpaceProdEquiv_symm_apply]
  change (mfderiv I I id x v, mfderiv I J (fun _ : M ↦ y) x v) = (v, 0)
  rw [mfderiv_id, mfderiv_const]
  rfl

end ProdMfderivHelpers

section DistinctConstantRicci

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- If `M` and `N` have distinct constant Ricci curvatures `c₁ ≠ c₂`, then the differential of
every Riemannian isometry `Φ : Isom(M × N)` maps vertical tangent vectors `(0, w)` into vertical
tangent vectors (vanishing `M`-component). -/
theorem mfderiv_fst_vertical_eq_zero_of_ricci_ne {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂)
    (Φ : TauCeti.Isom (I.prod J) (M × N)) (p : M × N) (w : TangentSpace J p.snd) :
    (tangentSpaceProdEquiv (Φ p)
      (mfderiv (I.prod J) (I.prod J) Φ p ((tangentSpaceProdEquiv p).symm (0, w)))).fst = 0 := by
  let v₀ : TangentSpace (I.prod J) p := (tangentSpaceProdEquiv p).symm (0, w)
  let u : TangentSpace (I.prod J) (Φ p) := mfderiv (I.prod J) (I.prod J) Φ p v₀
  have hric : (leviCivitaConnection (I.prod J) (M × N)).ricciTensor (Φ p) u u =
      (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p v₀ v₀ :=
    Φ.isLocalRiemannianIsometry.ricciTensor_mfderiv p v₀ v₀
  rw [ricciTensor_leviCivitaConnection_prod, ricciTensor_leviCivitaConnection_prod,
    hM, hN, hM, hN] at hric
  simp only [v₀, ContinuousLinearEquiv.apply_symm_apply, norm_zero, zero_pow two_ne_zero,
    mul_zero, zero_add] at hric
  have hnorm : inner ℝ u u = inner ℝ v₀ v₀ := Φ.inner_mfderiv p v₀ v₀
  rw [inner_tangentSpace_prod, inner_tangentSpace_prod] at hnorm
  simp only [v₀, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, zero_add,
    real_inner_self_eq_norm_sq] at hnorm
  have hsq : (c₁ - c₂) * ‖(tangentSpaceProdEquiv (Φ p) u).fst‖ ^ 2 = 0 := by
    calc (c₁ - c₂) * ‖(tangentSpaceProdEquiv (Φ p) u).fst‖ ^ 2
        = (c₁ * ‖(tangentSpaceProdEquiv (Φ p) u).fst‖ ^ 2 +
            c₂ * ‖(tangentSpaceProdEquiv (Φ p) u).snd‖ ^ 2) -
          c₂ * (‖(tangentSpaceProdEquiv (Φ p) u).fst‖ ^ 2 +
            ‖(tangentSpaceProdEquiv (Φ p) u).snd‖ ^ 2) := by ring
      _ = c₂ * ‖w‖ ^ 2 - c₂ * ‖w‖ ^ 2 := by rw [hric, hnorm]
      _ = 0 := sub_self _
  have hnorm0 : ‖(tangentSpaceProdEquiv (Φ p) u).fst‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hsq).resolve_left (sub_ne_zero.mpr hc)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

/-- If `M` and `N` have distinct constant Ricci curvatures `c₁ ≠ c₂`, then the differential of
every Riemannian isometry `Φ : Isom(M × N)` maps horizontal tangent vectors `(v, 0)` into
horizontal tangent vectors (vanishing `N`-component). -/
theorem mfderiv_snd_horizontal_eq_zero_of_ricci_ne {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂)
    (Φ : TauCeti.Isom (I.prod J) (M × N)) (p : M × N) (v : TangentSpace I p.fst) :
    (tangentSpaceProdEquiv (Φ p)
      (mfderiv (I.prod J) (I.prod J) Φ p ((tangentSpaceProdEquiv p).symm (v, 0)))).snd = 0 := by
  let v₀ : TangentSpace (I.prod J) p := (tangentSpaceProdEquiv p).symm (v, 0)
  let u : TangentSpace (I.prod J) (Φ p) := mfderiv (I.prod J) (I.prod J) Φ p v₀
  have hric : (leviCivitaConnection (I.prod J) (M × N)).ricciTensor (Φ p) u u =
      (leviCivitaConnection (I.prod J) (M × N)).ricciTensor p v₀ v₀ :=
    Φ.isLocalRiemannianIsometry.ricciTensor_mfderiv p v₀ v₀
  rw [ricciTensor_leviCivitaConnection_prod, ricciTensor_leviCivitaConnection_prod,
    hM, hN, hM, hN] at hric
  simp only [v₀, ContinuousLinearEquiv.apply_symm_apply, norm_zero, zero_pow two_ne_zero,
    mul_zero, add_zero] at hric
  have hnorm : inner ℝ u u = inner ℝ v₀ v₀ := Φ.inner_mfderiv p v₀ v₀
  rw [inner_tangentSpace_prod, inner_tangentSpace_prod] at hnorm
  simp only [v₀, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, add_zero,
    real_inner_self_eq_norm_sq] at hnorm
  have hsq : (c₂ - c₁) * ‖(tangentSpaceProdEquiv (Φ p) u).snd‖ ^ 2 = 0 := by
    calc (c₂ - c₁) * ‖(tangentSpaceProdEquiv (Φ p) u).snd‖ ^ 2
        = (c₁ * ‖(tangentSpaceProdEquiv (Φ p) u).fst‖ ^ 2 +
            c₂ * ‖(tangentSpaceProdEquiv (Φ p) u).snd‖ ^ 2) -
          c₁ * (‖(tangentSpaceProdEquiv (Φ p) u).fst‖ ^ 2 +
            ‖(tangentSpaceProdEquiv (Φ p) u).snd‖ ^ 2) := by ring
      _ = c₁ * ‖v‖ ^ 2 - c₁ * ‖v‖ ^ 2 := by rw [hric, hnorm]
      _ = 0 := sub_self _
  have hnorm0 : ‖(tangentSpaceProdEquiv (Φ p) u).snd‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hsq).resolve_left (sub_ne_zero.mpr hc.symm)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

private lemma fst_apply_eq_of_ricci_ne [ConnectedSpace N] {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂) (Φ : TauCeti.Isom (I.prod J) (M × N)) (x : M) (y₁ y₂ : N) :
    (Φ (x, y₁)).fst = (Φ (x, y₂)).fst := by
  let g : N → M := fun y ↦ (Φ (x, y)).fst
  have hg_diff : MDifferentiable J I g := fun y ↦
    mdifferentiableAt_fst.comp y
      ((Φ.toDiffeomorph.contMDiff.mdifferentiable (by simp) (x, y)).comp y
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
  refine hg_diff.apply_eq_of_mfderiv_eq_zero (fun y ↦ ?_) y₁ y₂
  ext w
  have hpair_diff : MDifferentiableAt J (I.prod J) (fun y' : N ↦ (x, y')) y :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hΦ_diff : MDifferentiableAt (I.prod J) (I.prod J) Φ (x, y) :=
    Φ.toDiffeomorph.contMDiff.mdifferentiable (by simp) (x, y)
  have h1 : mfderiv J I g y =
      (mfderiv (I.prod J) I Prod.fst (Φ (x, y))).comp
        ((mfderiv (I.prod J) (I.prod J) Φ (x, y)).comp
          (mfderiv J (I.prod J) (fun y' : N ↦ (x, y')) y)) := by
    change mfderiv J I (Prod.fst ∘ (Φ ∘ fun y' : N ↦ (x, y'))) y = _
    rw [mfderiv_comp y mdifferentiableAt_fst (hΦ_diff.comp y hpair_diff),
      mfderiv_comp y hΦ_diff hpair_diff]
    rfl
  rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    mfderiv_prodMk_const_id, mfderiv_fst]
  have hzero := mfderiv_fst_vertical_eq_zero_of_ricci_ne hM hN hc Φ (x, y) w
  rw [tangentSpaceProdEquiv_apply] at hzero
  exact hzero

private lemma snd_apply_eq_of_ricci_ne [ConnectedSpace M] {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂) (Φ : TauCeti.Isom (I.prod J) (M × N)) (x₁ x₂ : M) (y : N) :
    (Φ (x₁, y)).snd = (Φ (x₂, y)).snd := by
  let g : M → N := fun x ↦ (Φ (x, y)).snd
  have hg_diff : MDifferentiable I J g := fun x ↦
    mdifferentiableAt_snd.comp x
      ((Φ.toDiffeomorph.contMDiff.mdifferentiable (by simp) (x, y)).comp x
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
  refine hg_diff.apply_eq_of_mfderiv_eq_zero (fun x ↦ ?_) x₁ x₂
  ext v
  have hpair_diff : MDifferentiableAt I (I.prod J) (fun x' : M ↦ (x', y)) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hΦ_diff : MDifferentiableAt (I.prod J) (I.prod J) Φ (x, y) :=
    Φ.toDiffeomorph.contMDiff.mdifferentiable (by simp) (x, y)
  have h1 : mfderiv I J g x =
      (mfderiv (I.prod J) J Prod.snd (Φ (x, y))).comp
        ((mfderiv (I.prod J) (I.prod J) Φ (x, y)).comp
          (mfderiv I (I.prod J) (fun x' : M ↦ (x', y)) x)) := by
    change mfderiv I J (Prod.snd ∘ (Φ ∘ fun x' : M ↦ (x', y))) x = _
    rw [mfderiv_comp x mdifferentiableAt_snd (hΦ_diff.comp x hpair_diff),
      mfderiv_comp x hΦ_diff hpair_diff]
    rfl
  rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    mfderiv_prodMk_id_const, mfderiv_snd]
  have hzero := mfderiv_snd_horizontal_eq_zero_of_ricci_ne hM hN hc Φ (x, y) v
  rw [tangentSpaceProdEquiv_apply] at hzero
  exact hzero

private lemma isomProdHom_surjective_of_ricci_ne [ConnectedSpace M] [ConnectedSpace N]
    {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂) :
    Surjective (isomProdHom (I := I) (J := J) (M := M) (N := N)) := by
  intro Φ
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty N)
  let f₁ : M → M := fun x ↦ (Φ (x, y₀)).fst
  let f₁' : M → M := fun x ↦ (Φ.symm (x, y₀)).fst
  let f₂ : N → N := fun y ↦ (Φ (x₀, y)).snd
  let f₂' : N → N := fun y ↦ (Φ.symm (x₀, y)).snd
  have hΦ_eq : ∀ x y, Φ (x, y) = (f₁ x, f₂ y) := fun x y ↦ Prod.ext
    (fst_apply_eq_of_ricci_ne hM hN hc Φ x y y₀)
    (snd_apply_eq_of_ricci_ne hM hN hc Φ x x₀ y)
  have hΦs_eq : ∀ x y, Φ.symm (x, y) = (f₁' x, f₂' y) := fun x y ↦ Prod.ext
    (fst_apply_eq_of_ricci_ne hM hN hc Φ.symm x y y₀)
    (snd_apply_eq_of_ricci_ne hM hN hc Φ.symm x x₀ y)
  have hleft₁ : LeftInverse f₁' f₁ := fun x ↦ by
    have h := Φ.symm_apply_apply (x, y₀)
    rw [hΦ_eq, hΦs_eq] at h
    exact congrArg Prod.fst h
  have hright₁ : RightInverse f₁' f₁ := fun x ↦ by
    have h := Φ.apply_symm_apply (x, y₀)
    rw [hΦs_eq, hΦ_eq] at h
    exact congrArg Prod.fst h
  have hleft₂ : LeftInverse f₂' f₂ := fun y ↦ by
    have h := Φ.symm_apply_apply (x₀, y)
    rw [hΦ_eq, hΦs_eq] at h
    exact congrArg Prod.snd h
  have hright₂ : RightInverse f₂' f₂ := fun y ↦ by
    have h := Φ.apply_symm_apply (x₀, y)
    rw [hΦs_eq, hΦ_eq] at h
    exact congrArg Prod.snd h
  have hf₁_sm : ContMDiff I I ∞ f₁ :=
    contMDiff_fst.comp (Φ.toDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  have hf₁'_sm : ContMDiff I I ∞ f₁' :=
    contMDiff_fst.comp (Φ.symm.toDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  have hf₂_sm : ContMDiff J J ∞ f₂ :=
    contMDiff_snd.comp (Φ.toDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hf₂'_sm : ContMDiff J J ∞ f₂' :=
    contMDiff_snd.comp (Φ.symm.toDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  let d₁ : M ≃ₘ^∞⟮I, I⟯ M :=
    { toFun := f₁
      invFun := f₁'
      left_inv := hleft₁
      right_inv := hright₁
      contMDiff_toFun := hf₁_sm
      contMDiff_invFun := hf₁'_sm }
  let d₂ : N ≃ₘ^∞⟮J, J⟯ N :=
    { toFun := f₂
      invFun := f₂'
      left_inv := hleft₂
      right_inv := hright₂
      contMDiff_toFun := hf₂_sm
      contMDiff_invFun := hf₂'_sm }
  let Φ₁ : TauCeti.Isom I M :=
    { toDiffeomorph := d₁
      inner_mfderiv' := fun x v w ↦ by
        let v' : TangentSpace (I.prod J) (x, y₀) := (tangentSpaceProdEquiv (x, y₀)).symm (v, 0)
        let w' : TangentSpace (I.prod J) (x, y₀) := (tangentSpaceProdEquiv (x, y₀)).symm (w, 0)
        have hcomp : ∀ z : TangentSpace I x,
            mfderiv I I f₁ x z =
              (tangentSpaceProdEquiv (Φ (x, y₀))
                (mfderiv (I.prod J) (I.prod J) Φ (x, y₀)
                  ((tangentSpaceProdEquiv (x, y₀)).symm (z, 0)))).fst := fun z ↦ by
          have hp : MDifferentiableAt I (I.prod J) (fun x' : M ↦ (x', y₀)) x :=
            mdifferentiableAt_id.prodMk mdifferentiableAt_const
          have hΦd : MDifferentiableAt (I.prod J) (I.prod J) Φ (x, y₀) :=
            Φ.toDiffeomorph.contMDiff.mdifferentiable (by simp) (x, y₀)
          have hmf : mfderiv I I f₁ x =
              (mfderiv (I.prod J) I Prod.fst (Φ (x, y₀))).comp
                ((mfderiv (I.prod J) (I.prod J) Φ (x, y₀)).comp
                  (mfderiv I (I.prod J) (fun x' : M ↦ (x', y₀)) x)) := by
            change mfderiv I I (Prod.fst ∘ (Φ ∘ fun x' : M ↦ (x', y₀))) x = _
            rw [mfderiv_comp x mdifferentiableAt_fst (hΦd.comp x hp), mfderiv_comp x hΦd hp]
            rfl
          rw [hmf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            mfderiv_prodMk_id_const, mfderiv_fst, tangentSpaceProdEquiv_apply]
          rfl
        have hv2 : (tangentSpaceProdEquiv (Φ (x, y₀))
            (mfderiv (I.prod J) (I.prod J) Φ (x, y₀) v')).snd = 0 :=
          mfderiv_snd_horizontal_eq_zero_of_ricci_ne hM hN hc Φ (x, y₀) v
        have hw2 : (tangentSpaceProdEquiv (Φ (x, y₀))
            (mfderiv (I.prod J) (I.prod J) Φ (x, y₀) w')).snd = 0 :=
          mfderiv_snd_horizontal_eq_zero_of_ricci_ne hM hN hc Φ (x, y₀) w
        have hiso := Φ.inner_mfderiv (x, y₀) v' w'
        rw [inner_tangentSpace_prod, inner_tangentSpace_prod] at hiso
        simp only [v', w', ContinuousLinearEquiv.apply_symm_apply, inner_zero_left,
          add_zero] at hiso
        rw [hv2, hw2, inner_zero_left, add_zero] at hiso
        change inner ℝ (mfderiv I I f₁ x v) (mfderiv I I f₁ x w) = inner ℝ v w
        rw [hcomp v, hcomp w]
        exact hiso }
  let Φ₂ : TauCeti.Isom J N :=
    { toDiffeomorph := d₂
      inner_mfderiv' := fun y v w ↦ by
        let v' : TangentSpace (I.prod J) (x₀, y) := (tangentSpaceProdEquiv (x₀, y)).symm (0, v)
        let w' : TangentSpace (I.prod J) (x₀, y) := (tangentSpaceProdEquiv (x₀, y)).symm (0, w)
        have hcomp : ∀ z : TangentSpace J y,
            mfderiv J J f₂ y z =
              (tangentSpaceProdEquiv (Φ (x₀, y))
                (mfderiv (I.prod J) (I.prod J) Φ (x₀, y)
                  ((tangentSpaceProdEquiv (x₀, y)).symm (0, z)))).snd := fun z ↦ by
          have hp : MDifferentiableAt J (I.prod J) (fun y' : N ↦ (x₀, y')) y :=
            mdifferentiableAt_const.prodMk mdifferentiableAt_id
          have hΦd : MDifferentiableAt (I.prod J) (I.prod J) Φ (x₀, y) :=
            Φ.toDiffeomorph.contMDiff.mdifferentiable (by simp) (x₀, y)
          have hmf : mfderiv J J f₂ y =
              (mfderiv (I.prod J) J Prod.snd (Φ (x₀, y))).comp
                ((mfderiv (I.prod J) (I.prod J) Φ (x₀, y)).comp
                  (mfderiv J (I.prod J) (fun y' : N ↦ (x₀, y')) y)) := by
            change mfderiv J J (Prod.snd ∘ (Φ ∘ fun y' : N ↦ (x₀, y'))) y = _
            rw [mfderiv_comp y mdifferentiableAt_snd (hΦd.comp y hp), mfderiv_comp y hΦd hp]
            rfl
          rw [hmf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            mfderiv_prodMk_const_id, mfderiv_snd, tangentSpaceProdEquiv_apply]
          rfl
        have hv1 : (tangentSpaceProdEquiv (Φ (x₀, y))
            (mfderiv (I.prod J) (I.prod J) Φ (x₀, y) v')).fst = 0 :=
          mfderiv_fst_vertical_eq_zero_of_ricci_ne hM hN hc Φ (x₀, y) v
        have hw1 : (tangentSpaceProdEquiv (Φ (x₀, y))
            (mfderiv (I.prod J) (I.prod J) Φ (x₀, y) w')).fst = 0 :=
          mfderiv_fst_vertical_eq_zero_of_ricci_ne hM hN hc Φ (x₀, y) w
        have hiso := Φ.inner_mfderiv (x₀, y) v' w'
        rw [inner_tangentSpace_prod, inner_tangentSpace_prod] at hiso
        simp only [v', w', ContinuousLinearEquiv.apply_symm_apply, inner_zero_left,
          zero_add] at hiso
        rw [hv1, hw1, inner_zero_left, zero_add] at hiso
        change inner ℝ (mfderiv J J f₂ y v) (mfderiv J J f₂ y w) = inner ℝ v w
        rw [hcomp v, hcomp w]
        exact hiso }
  refine ⟨(Φ₁, Φ₂), ?_⟩
  apply TauCeti.RiemannianIsometry.ext
  rintro ⟨x, y⟩
  exact (hΦ_eq x y).symm

/-- Bijectivity of `isomProdHom : Isom(M) × Isom(N) →* Isom(M × N)` when `M` and `N` are
connected, Hausdorff, finite-dimensional smooth Riemannian manifolds with distinct constant
Ricci curvatures `c₁ ≠ c₂`. -/
theorem isomProdHom_bijective_of_ricci_ne [ConnectedSpace M] [ConnectedSpace N]
    {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂) :
    Bijective (isomProdHom (I := I) (J := J) (M := M) (N := N)) :=
  ⟨isomProdHom_injective, isomProdHom_surjective_of_ricci_ne hM hN hc⟩

/-- Every Riemannian isometry `Φ : Isom(M × N)` of a product of connected Einstein manifolds with
distinct Ricci constants `c₁ ≠ c₂` splits uniquely as `Φ = isomProdHom (Φ₁, Φ₂)`. -/
theorem existsUnique_isomProdHom_eq_of_ricci_ne [ConnectedSpace M] [ConnectedSpace N]
    {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂) (Φ : TauCeti.Isom (I.prod J) (M × N)) :
    ∃! p : TauCeti.Isom I M × TauCeti.Isom J N, isomProdHom p = Φ :=
  (isomProdHom_bijective_of_ricci_ne hM hN hc).existsUnique Φ

/-- Canonical splitting group isomorphism `Isom(M × N) ≃* Isom(M) × Isom(N)` for smooth,
connected, Hausdorff, finite-dimensional Riemannian manifolds with distinct constant Ricci
curvatures `c₁ ≠ c₂`. -/
def isomProdMulEquiv [ConnectedSpace M] [ConnectedSpace N]
    {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂) :
    TauCeti.Isom (I.prod J) (M × N) ≃* TauCeti.Isom I M × TauCeti.Isom J N :=
  (MulEquiv.ofBijective (isomProdHom (I := I) (J := J) (M := M) (N := N))
    (isomProdHom_bijective_of_ricci_ne hM hN hc)).symm

/-- The inverse of `isomProdMulEquiv` acts componentwise on `M × N`. -/
@[simp]
theorem isomProdMulEquiv_symm_apply [ConnectedSpace M] [ConnectedSpace N]
    {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂)
    (Ψ : TauCeti.Isom I M × TauCeti.Isom J N) (p : M × N) :
    (isomProdMulEquiv hM hN hc).symm Ψ p = (Ψ.fst p.fst, Ψ.snd p.snd) := by
  simp only [isomProdMulEquiv, MulEquiv.symm_symm, MulEquiv.ofBijective_apply, isomProdHom_apply]

/-- Evaluation formula for the split components `isomProdMulEquiv hM hN hc Φ`. -/
theorem isomProdMulEquiv_apply [ConnectedSpace M] [ConnectedSpace N]
    {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂) (Φ : TauCeti.Isom (I.prod J) (M × N)) (p : M × N) :
    Φ p = ((isomProdMulEquiv hM hN hc Φ).fst p.fst,
      (isomProdMulEquiv hM hN hc Φ).snd p.snd) := by
  have h := (isomProdMulEquiv hM hN hc).symm_apply_apply Φ
  simpa only [isomProdMulEquiv_symm_apply] using (DFunLike.congr_fun h p).symm

end DistinctConstantRicci

/-! ### 3. Constant-Ricci Model Instantiations -/

section ModelSpaces

/-- On the unit round `m`-sphere `S^m ⊂ E` (`dim E = m + 1`), the Ricci quadratic form satisfies
`Ric(v, v) = (m - 1) ‖v‖²`. -/
theorem ricciTensor_sphere_self
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    (x : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 m) x) :
    (leviCivitaConnection (𝓡 m) (Metric.sphere (0 : E) 1)).ricciTensor x v v =
      ((m : ℝ) - 1) * ‖v‖ ^ 2 := by
  rw [TauCeti.ricciTensor_sphere, real_inner_self_eq_norm_sq]

/-- On any finite-dimensional real inner product space `F`, the Ricci quadratic form vanishes
identically. -/
theorem ricciTensor_euclidean_self
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    (leviCivitaConnection 𝓘(ℝ, F) F).ricciTensor x v v = 0 := by
  rw [TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space]
  rfl

/-- On the hyperbolic upper half-space `ℍ^{d+1}` over a `d`-dimensional real inner product
space `F`, the Ricci quadratic form satisfies `Ric(v, v) = -d ‖v‖²`. -/
theorem ricciTensor_upperHalfSpace_self
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (x : TauCeti.UpperHalfSpace F) (v : TangentSpace 𝓘(ℝ, WithLp 2 (F × ℝ)) x) :
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (F × ℝ)) (TauCeti.UpperHalfSpace F)).ricciTensor x v v =
      (-(Module.finrank ℝ F : ℝ)) * ‖v‖ ^ 2 := by
  rw [TauCeti.UpperHalfSpace.ricciTensor_eq, real_inner_self_eq_norm_sq]

/-- On the hyperbolic plane `ℍ² = TauCeti.UpperHalfSpace ℝ`, the Ricci quadratic form satisfies
`Ric(v, v) = -‖v‖²`. -/
theorem ricciTensor_upperHalfPlane_self
    (x : TauCeti.UpperHalfSpace ℝ) (v : TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x) :
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (TauCeti.UpperHalfSpace ℝ)).ricciTensor x v v =
      (-1 : ℝ) * ‖v‖ ^ 2 := by
  simpa only [Module.finrank_self, Nat.cast_one] using ricciTensor_upperHalfSpace_self (F := ℝ) x v

/-- Product isometry splitting `Isom(S^m × F) ≃* Isom(S^m) × Isom(F)` for any unit round sphere
`S^m` (`m ≥ 2`) and finite-dimensional real inner product space `F`. -/
def sphereEuclideanIsomProdMulEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)] (hm : 2 ≤ m)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    TauCeti.Isom ((𝓡 m).prod 𝓘(ℝ, F)) (Metric.sphere (0 : E) 1 × F) ≃*
      TauCeti.Isom (𝓡 m) (Metric.sphere (0 : E) 1) × TauCeti.Isom 𝓘(ℝ, F) F := by
  have : NeZero m := ⟨by omega⟩
  have : ConnectedSpace (Metric.sphere (0 : E) 1) := TauCeti.connectedSpace_sphere m
  refine isomProdMulEquiv
    (c₁ := (m : ℝ) - 1) (c₂ := 0)
    (fun x v ↦ ricciTensor_sphere_self x v)
    (fun y w ↦ by rw [ricciTensor_euclidean_self, zero_mul])
    ?_
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

/-- Product isometry splitting `Isom(S^m × ℍ^{d+1}) ≃* Isom(S^m) × Isom(ℍ^{d+1})` for any unit
round sphere `S^m` (`m ≥ 1`) and hyperbolic upper half-space `ℍ^{d+1}` over a nontrivial
finite-dimensional real inner product space `F`. -/
def sphereUpperHalfSpaceIsomProdMulEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)] (hm : 1 ≤ m)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [Nontrivial F] :
    TauCeti.Isom ((𝓡 m).prod 𝓘(ℝ, WithLp 2 (F × ℝ)))
        (Metric.sphere (0 : E) 1 × TauCeti.UpperHalfSpace F) ≃*
      TauCeti.Isom (𝓡 m) (Metric.sphere (0 : E) 1) ×
        TauCeti.Isom 𝓘(ℝ, WithLp 2 (F × ℝ)) (TauCeti.UpperHalfSpace F) := by
  have : NeZero m := ⟨by omega⟩
  have : ConnectedSpace (Metric.sphere (0 : E) 1) := TauCeti.connectedSpace_sphere m
  refine isomProdMulEquiv
    (c₁ := (m : ℝ) - 1) (c₂ := -(Module.finrank ℝ F : ℝ))
    (fun x v ↦ ricciTensor_sphere_self x v)
    (fun y w ↦ ricciTensor_upperHalfSpace_self y w)
    ?_
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : (0 : ℝ) < (Module.finrank ℝ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := F)
  linarith

/-- Product isometry splitting `Isom(E × ℍ^{d+1}) ≃* Isom(E) × Isom(ℍ^{d+1})` for any
finite-dimensional real inner product spaces `E` and nontrivial `F`. -/
def euclideanUpperHalfSpaceIsomProdMulEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [Nontrivial F] :
    TauCeti.Isom (𝓘(ℝ, E).prod 𝓘(ℝ, WithLp 2 (F × ℝ)))
        (E × TauCeti.UpperHalfSpace F) ≃*
      TauCeti.Isom 𝓘(ℝ, E) E ×
        TauCeti.Isom 𝓘(ℝ, WithLp 2 (F × ℝ)) (TauCeti.UpperHalfSpace F) := by
  refine isomProdMulEquiv
    (c₁ := 0) (c₂ := -(Module.finrank ℝ F : ℝ))
    (fun x v ↦ by rw [ricciTensor_euclidean_self, zero_mul])
    (fun y w ↦ ricciTensor_upperHalfSpace_self y w)
    ?_
  have hpos : (0 : ℝ) < (Module.finrank ℝ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := F)
  linarith

/-- Canonical product isometry splitting `Isom(S³ × ℝ) ≃* Isom(S³) × Isom(ℝ)`. -/
def sphereThreeRealIsomProdMulEquiv :
    TauCeti.Isom ((𝓡 3).prod 𝓘(ℝ, ℝ))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) ≃*
      TauCeti.Isom (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ×
        TauCeti.Isom 𝓘(ℝ, ℝ) ℝ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact sphereEuclideanIsomProdMulEquiv (E := EuclideanSpace ℝ (Fin 4)) (m := 3)
    (by decide) (F := ℝ)

/-- Canonical product isometry splitting `Isom(S² × ℝ²) ≃* Isom(S²) × Isom(ℝ²)`. -/
def sphereTwoEuclideanTwoIsomProdMulEquiv :
    TauCeti.Isom ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ≃*
      TauCeti.Isom (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ×
        TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact sphereEuclideanIsomProdMulEquiv (E := EuclideanSpace ℝ (Fin 3)) (m := 2)
    (by decide) (F := EuclideanSpace ℝ (Fin 2))

/-- Canonical product isometry splitting `Isom(S² × ℍ²) ≃* Isom(S²) × Isom(ℍ²)`. -/
def sphereTwoHyperbolicPlaneIsomProdMulEquiv :
    TauCeti.Isom ((𝓡 2).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ)))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × TauCeti.UpperHalfSpace ℝ) ≃*
      TauCeti.Isom (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ×
        TauCeti.Isom 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (TauCeti.UpperHalfSpace ℝ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact sphereUpperHalfSpaceIsomProdMulEquiv (E := EuclideanSpace ℝ (Fin 3)) (m := 2)
    (by decide) (F := ℝ)

end ModelSpaces

/-! ### 4. Compact-First-Factor Properly Discontinuous Quotient Projections -/

section CompactFactorProjection

variable
  {G : Type*} [Group G] {H : Type*} [Group H]
  {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  [MulAction G X] [MulAction H Y]

/-- If `X` is compact and nonempty, `Y` is nonempty, and a subgroup `Γ ≤ G × H` acts properly
discontinuously on `X × Y` via the componentwise action, then the kernel of the second-factor
projection `Γ →* H` is finite. -/
theorem finite_ker_snd_comp_subtype
    [CompactSpace X] [Nonempty X] [Nonempty Y]
    (Γ : Subgroup (G × H)) [MulAction Γ (X × Y)]
    (hsmul : ∀ (γ : Γ) (p : X × Y), γ • p = (γ.val.fst • p.fst, γ.val.snd • p.snd))
    [ProperlyDiscontinuousSMul Γ (X × Y)] :
    Finite ((MonoidHom.snd G H).comp Γ.subtype).ker := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let C : Set (X × Y) := (Set.univ : Set X) ×ˢ ({y₀} : Set Y)
  have hC : IsCompact C := isCompact_univ.prod isCompact_singleton
  have hfin : {γ : Γ | ((fun p : X × Y ↦ γ • p) '' C ∩ C).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hC hC
  have hsub : (((MonoidHom.snd G H).comp Γ.subtype).ker : Set Γ) ⊆
      {γ : Γ | ((fun p : X × Y ↦ γ • p) '' C ∩ C).Nonempty} := by
    intro γ hγ
    have hγ2 : γ.val.snd = 1 := hγ
    refine ⟨γ • (x₀, y₀), ⟨(x₀, y₀), ⟨trivial, rfl⟩, rfl⟩, ?_⟩
    rw [hsmul, hγ2, one_smul]
    exact ⟨trivial, rfl⟩
  exact (hfin.subset hsub).to_subtype

/-- If `X` is compact and nonempty and a subgroup `Γ ≤ G × H` acts properly discontinuously on
`X × Y` via the componentwise action, then the projected subgroup
`Λ = range (snd ∘ Γ.subtype) ≤ H` acts properly discontinuously on `Y`. -/
theorem properlyDiscontinuousSMul_range_snd_comp_subtype
    [CompactSpace X] [Nonempty X]
    (Γ : Subgroup (G × H)) [MulAction Γ (X × Y)]
    (hsmul : ∀ (γ : Γ) (p : X × Y), γ • p = (γ.val.fst • p.fst, γ.val.snd • p.snd))
    [ProperlyDiscontinuousSMul Γ (X × Y)] :
    ProperlyDiscontinuousSMul ((MonoidHom.snd G H).comp Γ.subtype).range Y := by
  refine ⟨fun {K L} hK hL ↦ ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let K' : Set (X × Y) := (Set.univ : Set X) ×ˢ K
  let L' : Set (X × Y) := (Set.univ : Set X) ×ˢ L
  have hK' : IsCompact K' := isCompact_univ.prod hK
  have hL' : IsCompact L' := isCompact_univ.prod hL
  have hS : {γ : Γ | ((fun p : X × Y ↦ γ • p) '' K' ∩ L').Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK' hL'
  let proj : Γ → ((MonoidHom.snd G H).comp Γ.subtype).range :=
    fun γ ↦ ⟨((MonoidHom.snd G H).comp Γ.subtype) γ, ⟨γ, rfl⟩⟩
  have hsub : {l : ((MonoidHom.snd G H).comp Γ.subtype).range |
      ((fun y : Y ↦ l • y) '' K ∩ L).Nonempty} ⊆
      proj '' {γ : Γ | ((fun p : X × Y ↦ γ • p) '' K' ∩ L').Nonempty} := by
    rintro ⟨h, γ, rfl⟩ ⟨_, ⟨y, hyK, rfl⟩, hyL⟩
    refine ⟨γ, ?_, rfl⟩
    refine ⟨γ • (x₀, y), ⟨(x₀, y), ⟨trivial, hyK⟩, rfl⟩, ?_⟩
    rw [hsmul]
    exact ⟨trivial, hyL⟩
  exact (hS.image proj).subset hsub

/-- If `X` is nonempty and the orbit quotient of `X × Y` by a subgroup `Γ ≤ G × H` acting
componentwise is compact, then the orbit quotient of `Y` by the projected subgroup
`Λ = range (snd ∘ Γ.subtype) ≤ H` is compact. -/
theorem compactSpace_orbitRel_quotient_range_snd_comp_subtype
    [Nonempty X]
    (Γ : Subgroup (G × H)) [MulAction Γ (X × Y)]
    (hsmul : ∀ (γ : Γ) (p : X × Y), γ • p = (γ.val.fst • p.fst, γ.val.snd • p.snd))
    [CompactSpace (MulAction.orbitRel.Quotient Γ (X × Y))] :
    CompactSpace
      (MulAction.orbitRel.Quotient ((MonoidHom.snd G H).comp Γ.subtype).range Y) := by
  let Λ := ((MonoidHom.snd G H).comp Γ.subtype).range
  let f : X × Y → MulAction.orbitRel.Quotient Λ Y :=
    fun p ↦ Quotient.mk'' p.snd
  have hf_inv : ∀ a b : X × Y, MulAction.orbitRel Γ (X × Y) a b → f a = f b := by
    intro a b ⟨γ, hγ⟩
    apply Quotient.sound
    refine ⟨⟨((MonoidHom.snd G H).comp Γ.subtype) γ, ⟨γ, rfl⟩⟩, ?_⟩
    have h := congrArg Prod.snd hγ
    dsimp only at h
    rw [hsmul] at h
    exact h
  let qMap : MulAction.orbitRel.Quotient Γ (X × Y) → MulAction.orbitRel.Quotient Λ Y :=
    Quotient.lift f hf_inv
  have hq_cont : Continuous qMap :=
    Continuous.quotient_lift (continuous_quotient_mk'.comp continuous_snd) hf_inv
  have hq_surj : Surjective qMap := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    intro q
    induction q using Quotient.inductionOn' with
    | h y => exact ⟨Quotient.mk'' (x₀, y), rfl⟩
  rw [← isCompact_univ_iff, ← hq_surj.range_eq]
  exact isCompact_range hq_cont

end CompactFactorProjection

section RiemannianIsometryProjection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ConnectedSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Second-factor projection homomorphism `Isom(M × N) →* Isom(N)` induced by the distinct
constant-Ricci splitting isomorphism `isomProdMulEquiv`. -/
def isomProdSndHom {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂) :
    TauCeti.Isom (I.prod J) (M × N) →* TauCeti.Isom J N :=
  (MonoidHom.snd (TauCeti.Isom I M) (TauCeti.Isom J N)).comp
    (isomProdMulEquiv hM hN hc).toMonoidHom

private lemma properlyDiscontinuousSMul_map_isomProdMulEquiv
    {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂)
    (Γ : Subgroup (TauCeti.Isom (I.prod J) (M × N)))
    [ProperlyDiscontinuousSMul Γ (M × N)] :
    let e := isomProdMulEquiv hM hN hc
    let Γ' : Subgroup (TauCeti.Isom I M × TauCeti.Isom J N) := Γ.map e.toMonoidHom
    let _ : MulAction Γ' (M × N) :=
      MulAction.compHom (M × N) (e.symm.toMonoidHom.comp Γ'.subtype)
    ProperlyDiscontinuousSMul Γ' (M × N) := by
  intro e Γ' instAct
  let eΓ : Γ ≃* Γ' := MulEquiv.subgroupMap e Γ
  refine ⟨fun {K L} hK hL ↦ ?_⟩
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK hL
  have hsub : {γ' : Γ' | ((fun p : M × N ↦ γ' • p) '' K ∩ L).Nonempty} ⊆
      eΓ '' {γ : Γ | ((fun p : M × N ↦ γ • p) '' K ∩ L).Nonempty} := by
    intro γ' ⟨q, ⟨p, hpK, hpq⟩, hqL⟩
    refine ⟨eΓ.symm γ', ?_, eΓ.apply_symm_apply γ'⟩
    have heq : (eΓ.symm γ').val = e.symm γ'.val := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact congrArg Subtype.val (eΓ.apply_symm_apply γ')
    refine ⟨q, ⟨p, hpK, ?_⟩, hqL⟩
    change (eΓ.symm γ').val p = q
    rw [heq]
    exact hpq
  exact (hfin.image eΓ).subset hsub

/-- Under distinct constant Ricci curvatures with `M` compact, the second-factor projection of any
properly discontinuous subgroup `Γ ≤ Isom(M × N)` has finite kernel. -/
theorem finite_ker_isomProdSndHom_comp_subtype [CompactSpace M]
    {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂)
    (Γ : Subgroup (TauCeti.Isom (I.prod J) (M × N)))
    [ProperlyDiscontinuousSMul Γ (M × N)] :
    Finite ((isomProdSndHom hM hN hc).comp Γ.subtype).ker := by
  let e := isomProdMulEquiv hM hN hc
  let Γ' : Subgroup (TauCeti.Isom I M × TauCeti.Isom J N) := Γ.map e.toMonoidHom
  let eΓ : Γ ≃* Γ' := MulEquiv.subgroupMap e Γ
  let _ : MulAction Γ' (M × N) :=
    MulAction.compHom (M × N) (e.symm.toMonoidHom.comp Γ'.subtype)
  have hsmul : ∀ (γ : Γ') (p : M × N), γ • p = (γ.val.fst • p.fst, γ.val.snd • p.snd) :=
    fun γ p ↦ isomProdMulEquiv_symm_apply hM hN hc γ.val p
  have _ : ProperlyDiscontinuousSMul Γ' (M × N) :=
    properlyDiscontinuousSMul_map_isomProdMulEquiv hM hN hc Γ
  have _ : Finite ((MonoidHom.snd _ _).comp Γ'.subtype).ker :=
    finite_ker_snd_comp_subtype Γ' hsmul
  refine Finite.of_injective
    (fun x : ((isomProdSndHom hM hN hc).comp Γ.subtype).ker ↦
      (⟨eΓ x.val, x.property⟩ : ((MonoidHom.snd _ _).comp Γ'.subtype).ker)) ?_
  intro a b hab
  exact Subtype.ext (eΓ.injective (congrArg Subtype.val hab))

/-- Under distinct constant Ricci curvatures with `M` compact, the second-factor projection of any
properly discontinuous subgroup `Γ ≤ Isom(M × N)` acts properly discontinuously on `N`. -/
theorem properlyDiscontinuousSMul_range_isomProdSndHom_comp_subtype [CompactSpace M]
    {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂)
    (Γ : Subgroup (TauCeti.Isom (I.prod J) (M × N)))
    [ProperlyDiscontinuousSMul Γ (M × N)] :
    ProperlyDiscontinuousSMul ((isomProdSndHom hM hN hc).comp Γ.subtype).range N := by
  let e := isomProdMulEquiv hM hN hc
  let Γ' : Subgroup (TauCeti.Isom I M × TauCeti.Isom J N) := Γ.map e.toMonoidHom
  let eΓ : Γ ≃* Γ' := MulEquiv.subgroupMap e Γ
  let _ : MulAction Γ' (M × N) :=
    MulAction.compHom (M × N) (e.symm.toMonoidHom.comp Γ'.subtype)
  have hsmul : ∀ (γ : Γ') (p : M × N), γ • p = (γ.val.fst • p.fst, γ.val.snd • p.snd) :=
    fun γ p ↦ isomProdMulEquiv_symm_apply hM hN hc γ.val p
  have _ : ProperlyDiscontinuousSMul Γ' (M × N) :=
    properlyDiscontinuousSMul_map_isomProdMulEquiv hM hN hc Γ
  have hrange : ((isomProdSndHom hM hN hc).comp Γ.subtype).range =
      ((MonoidHom.snd (TauCeti.Isom I M) (TauCeti.Isom J N)).comp Γ'.subtype).range := by
    ext g
    constructor
    · rintro ⟨γ, rfl⟩
      exact ⟨eΓ γ, rfl⟩
    · rintro ⟨γ', rfl⟩
      refine ⟨eΓ.symm γ', ?_⟩
      change (e (eΓ.symm γ').val).snd = γ'.val.snd
      exact congrArg (fun p : TauCeti.Isom I M × TauCeti.Isom J N ↦ p.snd)
        (congrArg Subtype.val (eΓ.apply_symm_apply γ'))
  rw [hrange]
  exact properlyDiscontinuousSMul_range_snd_comp_subtype Γ' hsmul

/-- Under distinct constant Ricci curvatures, if `Γ ≤ Isom(M × N)` has compact orbit quotient
`Γ \ (M × N)`, then its second-factor projection `Λ ≤ Isom(N)` has compact orbit quotient
`Λ \ N`. -/
theorem compactSpace_orbitRel_quotient_range_isomProdSndHom_comp_subtype
    {c₁ c₂ : ℝ}
    (hM : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v v = c₁ * ‖v‖ ^ 2)
    (hN : ∀ (y : N) (w : TangentSpace J y),
      (leviCivitaConnection J N).ricciTensor y w w = c₂ * ‖w‖ ^ 2)
    (hc : c₁ ≠ c₂)
    (Γ : Subgroup (TauCeti.Isom (I.prod J) (M × N)))
    [CompactSpace (MulAction.orbitRel.Quotient Γ (M × N))] :
    CompactSpace
      (MulAction.orbitRel.Quotient ((isomProdSndHom hM hN hc).comp Γ.subtype).range N) := by
  let Λ := ((isomProdSndHom hM hN hc).comp Γ.subtype).range
  let f : M × N → MulAction.orbitRel.Quotient Λ N := fun p ↦ Quotient.mk'' p.snd
  have hf_inv : ∀ a b : M × N, MulAction.orbitRel Γ (M × N) a b → f a = f b := by
    intro a b ⟨γ, hγ⟩
    apply Quotient.sound
    refine ⟨⟨((isomProdSndHom hM hN hc).comp Γ.subtype) γ, ⟨γ, rfl⟩⟩, ?_⟩
    have h := congrArg Prod.snd hγ
    dsimp only at h
    have hsplit : (γ • b).snd = (isomProdMulEquiv hM hN hc γ.val).snd b.snd := by
      change (γ.val b).snd = _
      rw [isomProdMulEquiv_apply hM hN hc γ.val b]
    rw [← h, hsplit]
    rfl
  let qMap : MulAction.orbitRel.Quotient Γ (M × N) → MulAction.orbitRel.Quotient Λ N :=
    Quotient.lift f hf_inv
  have hq_cont : Continuous qMap :=
    Continuous.quotient_lift (continuous_quotient_mk'.comp continuous_snd) hf_inv
  have hq_surj : Surjective qMap := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    intro q
    induction q using Quotient.inductionOn' with
    | h y => exact ⟨Quotient.mk'' (x₀, y), rfl⟩
  rw [← isCompact_univ_iff, ← hq_surj.range_eq]
  exact isCompact_range hq_cont

end RiemannianIsometryProjection

/-! ### 5. Private Non-Vacuity and Sharpness Checks -/

section Examples

/-- Non-vacuity: the splitting isomorphism on `S² × ℍ²` sends `1` to `(1, 1)` and its inverse
sends `(1, 1)` to the identity isometry. -/
example (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × TauCeti.UpperHalfSpace ℝ) :
    sphereTwoHyperbolicPlaneIsomProdMulEquiv (1 : _) = (1, 1) ∧
      (sphereTwoHyperbolicPlaneIsomProdMulEquiv.symm (1, 1)) p = p :=
  ⟨map_one _, by
    change (sphereTwoHyperbolicPlaneIsomProdMulEquiv.symm 1) p = p
    rw [map_one]
    exact TauCeti.RiemannianIsometry.one_apply p⟩

/-- Sharpness of `c₁ ≠ c₂`: on `ℝ × ℝ` (`c₁ = c₂ = 0`), the coordinate swap `(x, y) ↦ (y, x)`
is a Riemannian isometry outside the range of `isomProdHom`. -/
private theorem not_mem_range_isomProdHom_swap_real :
    ∃ Φ : TauCeti.Isom (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ℝ × ℝ),
      Φ ∉ Set.range (isomProdHom (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (M := ℝ) (N := ℝ)) := by
  let d : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ (ℝ × ℝ) :=
    { toFun := Prod.swap
      invFun := Prod.swap
      left_inv := Prod.swap_swap
      right_inv := Prod.swap_swap
      contMDiff_toFun := contMDiff_snd.prodMk contMDiff_fst
      contMDiff_invFun := contMDiff_snd.prodMk contMDiff_fst }
  let Φ : TauCeti.Isom (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ℝ × ℝ) :=
    { toDiffeomorph := d
      inner_mfderiv' := fun p v w ↦ by
        have hmf : ∀ z : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p,
            tangentSpaceProdEquiv (Prod.swap p)
              (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) d p z) =
              ((tangentSpaceProdEquiv p z).snd, (tangentSpaceProdEquiv p z).fst) := fun z ↦ by
          have hprod := mfderiv_prodMk
            (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
            (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (x := p))
            (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (x := p))
          change tangentSpaceProdEquiv (Prod.swap p)
            (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
              (fun q : ℝ × ℝ ↦ (q.snd, q.fst)) p z) = _
          rw [hprod, mfderiv_snd, mfderiv_fst,
            tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply]
          rfl
        rw [inner_tangentSpace_prod, inner_tangentSpace_prod]
        change inner ℝ
            (tangentSpaceProdEquiv (Prod.swap p)
              (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) d p v)).fst
            (tangentSpaceProdEquiv (Prod.swap p)
              (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) d p w)).fst +
          inner ℝ
            (tangentSpaceProdEquiv (Prod.swap p)
              (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) d p v)).snd
            (tangentSpaceProdEquiv (Prod.swap p)
              (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) d p w)).snd = _
        rw [hmf v, hmf w, add_comm] }
  refine ⟨Φ, ?_⟩
  rintro ⟨⟨Φ₁, Φ₂⟩, h⟩
  have h00 := congrArg Prod.fst (DFunLike.congr_fun h (0, 0))
  have h01 := congrArg Prod.fst (DFunLike.congr_fun h (0, 1))
  simp only [isomProdHom_apply] at h00 h01
  change Φ₁ 0 = (0 : ℝ) at h00
  change Φ₁ 0 = (1 : ℝ) at h01
  linarith

/-- Non-vacuity of the compact-first-factor projection theorems on `S³ × ℝ`. -/
example :
    ∃ (h : TauCeti.Isom ((𝓡 3).prod 𝓘(ℝ, ℝ))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) →*
          TauCeti.Isom 𝓘(ℝ, ℝ) ℝ),
      let Γ : Subgroup (TauCeti.Isom ((𝓡 3).prod 𝓘(ℝ, ℝ))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ)) := ⊥
      Finite (h.comp Γ.subtype).ker ∧ ProperlyDiscontinuousSMul (h.comp Γ.subtype).range ℝ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TauCeti.connectedSpace_sphere 3
  have hS : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v : TangentSpace (𝓡 3) x),
      (leviCivitaConnection (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).ricciTensor
        x v v = (2 : ℝ) * ‖v‖ ^ 2 := fun x v ↦ by
    rw [ricciTensor_sphere_self (E := EuclideanSpace ℝ (Fin 4)) (m := 3) x v]
    norm_num
  have hR : ∀ (y : ℝ) (w : TangentSpace 𝓘(ℝ, ℝ) y),
      (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor y w w = (0 : ℝ) * ‖w‖ ^ 2 := fun y w ↦ by
    rw [ricciTensor_euclidean_self, zero_mul]
  have hc : (2 : ℝ) ≠ 0 := by norm_num
  refine ⟨isomProdSndHom hS hR hc, ?_, ?_⟩
  · exact finite_ker_isomProdSndHom_comp_subtype hS hR hc ⊥
  · exact properlyDiscontinuousSMul_range_isomProdSndHom_comp_subtype hS hR hc ⊥

end Examples

end PaperLib.Manifold

end
