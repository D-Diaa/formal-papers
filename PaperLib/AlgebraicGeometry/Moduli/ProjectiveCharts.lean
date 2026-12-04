/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ModuliNumerics
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Projective Chart Overlap Involution, Linear Automorphisms, and Curve Loci

This module provides general projective-geometry and prestable-curve infrastructure over arbitrary
commutative rings and fields under standard Lean axioms:

1. **Projective chart overlap involution** (`projChartOverlapEquiv`): for any commutative ring
   `R` and positive projective dimension `r`, the canonical `R`-algebra involution on
   `Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin r) R)` exchanging the two standard
   affine charts `D₊(Z₀)` and `D₊(Z₁)` of `ℙʳ_R` (`X 0 ↦ (X 0)⁻¹`, `X j ↦ X j / X 0` for
   `j ≠ 0`), together with base-change naturality (`projChartOverlapEquiv_map`,
   `projChartOverlapEquiv_C_mul_map`) and general localization transport (`localizationAwayCast`).
2. **Projective linear automorphisms** (`projSpaceLinearAut`): every `k`-linear automorphism of
   `Fin (r + 1) → k` induces a `Spec k`-automorphism of `projectiveSpace k r` preserving
   `IsNonDegenerateProjectiveEmbedding` and `IsUnobstructedInProjectiveSpace`, together with
   canonical pullback isomorphisms for ideal sheaves (`pullbackIdealSheafIsoComap`), conormal
   sheaves (`pullbackKerSheafCompIso`), and tangent sheaves (`pullbackTangentSheafIsoOfIso`).
3. **Finiteness of singular and hyperplane loci**: on any prestable curve `X` over `Spec k`, the
   singular locus `(X.singularLocus k).support` is finite (`finite_support_singularLocus`), and the
   complement of the nonvanishing locus of any global section of an invertible sheaf avoiding the
   generic point of every irreducible component of `X` is finite
   (`finite_compl_nonvanishingLocus_of_avoids_genericPoints`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Moduli.projChartOverlapBaseHom`,
  `PaperLib.AlgebraicGeometry.Moduli.projChartOverlapAlgHom`,
  `PaperLib.AlgebraicGeometry.Moduli.projChartOverlapEquiv`,
  `PaperLib.AlgebraicGeometry.Moduli.localizationAwayCast`.
* `PaperLib.AlgebraicGeometry.Moduli.projSpaceLinearCoord`,
  `PaperLib.AlgebraicGeometry.Moduli.projSpaceLinearHom`,
  `PaperLib.AlgebraicGeometry.Moduli.projSpaceLinearAut`,
  `PaperLib.AlgebraicGeometry.Moduli.pullbackTwistingIsoProjSpaceLinearAut`,
  `PaperLib.AlgebraicGeometry.Moduli.pullbackIdealSheafIsoComap`,
  `PaperLib.AlgebraicGeometry.Moduli.pullbackKerSheafCompIso`,
  `PaperLib.AlgebraicGeometry.Moduli.pullbackTangentSheafIsoOfIso`.

## Main results

* `PaperLib.AlgebraicGeometry.Moduli.projChartOverlapEquiv_map`,
  `PaperLib.AlgebraicGeometry.Moduli.projChartOverlapEquiv_C_mul_map`,
  `PaperLib.AlgebraicGeometry.Moduli.localizationAwayCast_algebraMap`.
* `PaperLib.AlgebraicGeometry.Moduli.projSpaceLinearHom_comp`,
  `PaperLib.AlgebraicGeometry.Moduli.projSpaceLinearHom_refl`,
  `PaperLib.AlgebraicGeometry.Moduli.projSpaceLinearAut_preimage_basicOpen`,
  `PaperLib.AlgebraicGeometry.Moduli.injective_pullbackSectionsLE_of_iso`,
  `PaperLib.AlgebraicGeometry.Moduli.isNonDegenerateProjectiveEmbedding_comp_projSpaceLinearAut`,
  `PaperLib.AlgebraicGeometry.Moduli.isUnobstructedInProjectiveSpace_comp_projSpaceLinearAut`.
* `PaperLib.AlgebraicGeometry.Moduli.finite_support_singularLocus`,
  `PaperLib.AlgebraicGeometry.Moduli.finite_compl_nonvanishingLocus_of_avoids_genericPoints`.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  New York, 1977, `doi:10.1007/978-1-4757-3849-0`.
* E. Sernesi, *Deformations of Algebraic Schemes*, Grundlehren der mathematischen Wissenschaften
  **334**, Springer-Verlag, Berlin, 2006, `doi:10.1007/978-3-540-30615-3`.
* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  *Publ. Math. IHÉS* **36** (1969), 75–109, `doi:10.1007/bf02684599`.
* R. Hartshorne and A. Hirschowitz, *Smoothing algebraic space curves*, in *Algebraic Geometry,
  Sitges (Barcelona), 1983*, Lecture Notes in Math. **1124**, Springer, Berlin, 1985, pp. 98–131,
  `doi:10.1007/bfb0074998`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.Moduli

open _root_.AlgebraicGeometry

universe u

/-! ### Section 1: Projective Chart Overlap Involution -/

section ChartOverlapInvolution

/-- The `R`-algebra homomorphism `MvPolynomial (Fin r) R →ₐ[R] Localization.Away (X 0)` sending
`X 0 ↦ (X 0)⁻¹` and `X j ↦ X j / X 0` for `j ≠ 0`. -/
def projChartOverlapBaseHom (R : Type*) [CommRing R] (r : ℕ) [NeZero r] :
    MvPolynomial (Fin r) R →ₐ[R]
      Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R) :=
  MvPolynomial.aeval fun j : Fin r =>
    if j = 0 then
      IsLocalization.Away.invSelf (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R)
    else
      algebraMap (MvPolynomial (Fin r) R)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R))
          (MvPolynomial.X j) *
        IsLocalization.Away.invSelf (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R)

@[simp]
lemma projChartOverlapBaseHom_X_zero (R : Type*) [CommRing R] (r : ℕ) [NeZero r] :
    projChartOverlapBaseHom R r (MvPolynomial.X 0) =
      IsLocalization.Away.invSelf (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R) := by
  simp [projChartOverlapBaseHom]

@[simp]
lemma projChartOverlapBaseHom_X_ne_zero (R : Type*) [CommRing R] (r : ℕ) [NeZero r]
    {j : Fin r} (hj : j ≠ 0) :
    projChartOverlapBaseHom R r (MvPolynomial.X j) =
      algebraMap (MvPolynomial (Fin r) R)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R))
          (MvPolynomial.X j) *
        IsLocalization.Away.invSelf (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R) := by
  simp [projChartOverlapBaseHom, hj]

/-- The `R`-algebra endomorphism of `Localization.Away (X 0)` exchanging standard charts `D₊(Z₀)`
and `D₊(Z₁)` of `ℙʳ_R`. -/
def projChartOverlapAlgHom (R : Type*) [CommRing R] (r : ℕ) [NeZero r] :
    Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R) →ₐ[R]
      Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R) :=
  let P := MvPolynomial (Fin r) R
  let x₀ : P := MvPolynomial.X 0
  have hu : IsUnit (projChartOverlapBaseHom R r x₀) := by
    rw [projChartOverlapBaseHom_X_zero]
    exact IsUnit.of_mul_eq_one (algebraMap P (Localization.Away x₀) x₀)
      (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf x₀)
  IsLocalization.Away.liftAlgHom (S := Localization.Away x₀)
    (f := projChartOverlapBaseHom R r) x₀ hu

@[simp]
lemma projChartOverlapAlgHom_algebraMap (R : Type*) [CommRing R] (r : ℕ) [NeZero r]
    (p : MvPolynomial (Fin r) R) :
    projChartOverlapAlgHom R r (algebraMap _ _ p) = projChartOverlapBaseHom R r p := by
  dsimp [projChartOverlapAlgHom]
  exact IsLocalization.Away.lift_eq (S := Localization.Away (MvPolynomial.X (0 : Fin r) :
    MvPolynomial (Fin r) R)) (MvPolynomial.X 0) _ p

@[simp]
lemma projChartOverlapAlgHom_invSelf (R : Type*) [CommRing R] (r : ℕ) [NeZero r] :
    projChartOverlapAlgHom R r
        (IsLocalization.Away.invSelf (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R)) =
      algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R))
        (MvPolynomial.X 0) := by
  let P := MvPolynomial (Fin r) R
  let x₀ : P := MvPolynomial.X 0
  have hmul :
      projChartOverlapAlgHom R r (algebraMap P (Localization.Away x₀) x₀) *
        projChartOverlapAlgHom R r (IsLocalization.Away.invSelf x₀) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf x₀, map_one]
  rw [projChartOverlapAlgHom_algebraMap, projChartOverlapBaseHom_X_zero] at hmul
  have h1 : algebraMap P (Localization.Away x₀) x₀ *
      (IsLocalization.Away.invSelf x₀ *
        projChartOverlapAlgHom R r (IsLocalization.Away.invSelf x₀)) =
      algebraMap P (Localization.Away x₀) x₀ := by
    rw [hmul, mul_one]
  rw [← mul_assoc, IsLocalization.Away.mul_invSelf x₀, one_mul] at h1
  exact h1

lemma projChartOverlapAlgHom_comp_self (R : Type*) [CommRing R] (r : ℕ) [NeZero r] :
    (projChartOverlapAlgHom R r).comp (projChartOverlapAlgHom R r) = AlgHom.id R _ := by
  let P := MvPolynomial (Fin r) R
  let x₀ : P := MvPolynomial.X 0
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers x₀)
  apply MvPolynomial.ringHom_ext
  · intro c
    change projChartOverlapAlgHom R r
        (projChartOverlapAlgHom R r (algebraMap P _ (MvPolynomial.C c))) =
      algebraMap P _ (MvPolynomial.C c)
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply R P (Localization.Away x₀),
      AlgHom.commutes, AlgHom.commutes]
  · intro j
    change projChartOverlapAlgHom R r
        (projChartOverlapAlgHom R r (algebraMap P _ (MvPolynomial.X j))) =
      algebraMap P _ (MvPolynomial.X j)
    rw [projChartOverlapAlgHom_algebraMap]
    by_cases hj : j = 0
    · subst hj
      rw [projChartOverlapBaseHom_X_zero, projChartOverlapAlgHom_invSelf]
    · rw [projChartOverlapBaseHom_X_ne_zero R r hj, map_mul, projChartOverlapAlgHom_algebraMap,
        projChartOverlapBaseHom_X_ne_zero R r hj, projChartOverlapAlgHom_invSelf, mul_assoc,
        mul_comm (IsLocalization.Away.invSelf x₀), IsLocalization.Away.mul_invSelf x₀, mul_one]

/-- The canonical `R`-algebra involution `Localization.Away (X 0) ≃ₐ[R] Localization.Away (X 0)`
exchanging the two standard projective charts `D₊(Z₀)` and `D₊(Z₁)` of `ℙʳ_R`. -/
def projChartOverlapEquiv (R : Type*) [CommRing R] (r : ℕ) [NeZero r] :
    Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R) ≃ₐ[R]
      Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R) :=
  AlgEquiv.ofAlgHom (projChartOverlapAlgHom R r) (projChartOverlapAlgHom R r)
    (projChartOverlapAlgHom_comp_self R r) (projChartOverlapAlgHom_comp_self R r)

@[simp]
lemma projChartOverlapEquiv_algebraMap (R : Type*) [CommRing R] (r : ℕ) [NeZero r]
    (p : MvPolynomial (Fin r) R) :
    projChartOverlapEquiv R r (algebraMap _ _ p) = projChartOverlapBaseHom R r p :=
  projChartOverlapAlgHom_algebraMap R r p

@[simp]
lemma projChartOverlapEquiv_invSelf (R : Type*) [CommRing R] (r : ℕ) [NeZero r] :
    projChartOverlapEquiv R r
        (IsLocalization.Away.invSelf (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R)) =
      algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R))
        (MvPolynomial.X 0) :=
  projChartOverlapAlgHom_invSelf R r

@[simp]
lemma projChartOverlapEquiv_symm (R : Type*) [CommRing R] (r : ℕ) [NeZero r] :
    (projChartOverlapEquiv R r).symm = projChartOverlapEquiv R r := by
  ext z
  rfl

@[simp]
lemma projChartOverlapEquiv_apply_apply (R : Type*) [CommRing R] (r : ℕ) [NeZero r]
    (z : Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R)) :
    projChartOverlapEquiv R r (projChartOverlapEquiv R r z) = z :=
  (projChartOverlapEquiv R r).left_inv z

/-- Naturality of `projChartOverlapEquiv` with respect to any ring homomorphism `f : R →+* S`. -/
lemma projChartOverlapEquiv_map {R S : Type*} [CommRing R] [CommRing S] (r : ℕ) [NeZero r]
    (f : R →+* S) :
    (IsLocalization.map
        (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S))
        (MvPolynomial.map f)
        (show Submonoid.powers (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R) ≤
            (Submonoid.powers (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S)).comap
              (MvPolynomial.map f) by
          rintro _ ⟨n, rfl⟩
          exact ⟨n, by simp⟩)).comp (projChartOverlapEquiv R r).toRingHom =
      (projChartOverlapEquiv S r).toRingHom.comp
        (IsLocalization.map
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S))
          (MvPolynomial.map f)
          (show Submonoid.powers (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R) ≤
              (Submonoid.powers (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S)).comap
                (MvPolynomial.map f) by
            rintro _ ⟨n, rfl⟩
            exact ⟨n, by simp⟩)) := by
  have hsub : Submonoid.powers (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R) ≤
      (Submonoid.powers (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S)).comap
        (MvPolynomial.map f) := by
    rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩
  let φ : Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R) →+*
      Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S) :=
    IsLocalization.map (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S))
      (MvPolynomial.map f) hsub
  have hφ_alg : ∀ p : MvPolynomial (Fin r) R,
      φ (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.map f p) := fun p =>
    IsLocalization.map_eq hsub p
  have hφ_inv :
      φ (IsLocalization.Away.invSelf (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R)) =
      IsLocalization.Away.invSelf (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S) := by
    have hmul : algebraMap (MvPolynomial (Fin r) S)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S))
          (MvPolynomial.X 0) *
        φ (IsLocalization.Away.invSelf
          (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R)) = 1 := by
      have hx : φ (algebraMap _ _ (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R)) =
          algebraMap _ _ (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S) := by
        rw [hφ_alg, MvPolynomial.map_X]
      rw [← hx, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    have h1 := congrArg
      (IsLocalization.Away.invSelf (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S) * ·) hmul
    rw [← mul_assoc, mul_comm (IsLocalization.Away.invSelf _),
      IsLocalization.Away.mul_invSelf, one_mul, mul_one] at h1
    exact h1
  apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X (0 : Fin r) :
    MvPolynomial (Fin r) R))
  apply MvPolynomial.ringHom_ext
  · intro c
    change φ (projChartOverlapEquiv R r (algebraMap _ _ (MvPolynomial.C c))) =
      projChartOverlapEquiv S r (φ (algebraMap _ _ (MvPolynomial.C c)))
    have hCR : projChartOverlapBaseHom R r (MvPolynomial.C c) =
        algebraMap (MvPolynomial (Fin r) R) _ (MvPolynomial.C c) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        IsScalarTower.algebraMap_apply R (MvPolynomial (Fin r) R), MvPolynomial.algebraMap_eq]
    have hCS : projChartOverlapBaseHom S r (MvPolynomial.C (f c)) =
        algebraMap (MvPolynomial (Fin r) S) _ (MvPolynomial.C (f c)) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        IsScalarTower.algebraMap_apply S (MvPolynomial (Fin r) S), MvPolynomial.algebraMap_eq]
    rw [projChartOverlapEquiv_algebraMap, hCR, hφ_alg, MvPolynomial.map_C,
      projChartOverlapEquiv_algebraMap, hCS]
  · intro j
    change φ (projChartOverlapEquiv R r (algebraMap _ _ (MvPolynomial.X j))) =
      projChartOverlapEquiv S r (φ (algebraMap _ _ (MvPolynomial.X j)))
    rw [projChartOverlapEquiv_algebraMap, hφ_alg, MvPolynomial.map_X,
      projChartOverlapEquiv_algebraMap]
    by_cases hj : j = 0
    · subst hj
      rw [projChartOverlapBaseHom_X_zero, projChartOverlapBaseHom_X_zero]
      exact hφ_inv
    · rw [projChartOverlapBaseHom_X_ne_zero R r hj, projChartOverlapBaseHom_X_ne_zero S r hj,
        map_mul, hφ_alg, MvPolynomial.map_X, hφ_inv]

/-- Compatibility of `projChartOverlapEquiv` with scalar-multiple base-change maps
`z ↦ MvPolynomial.C c * IsLocalization.map _ (MvPolynomial.map f) hsub z`, covering square-zero
and top-degree nilpotent extension embeddings on the chart overlap. -/
lemma projChartOverlapEquiv_C_mul_map {R S : Type*} [CommRing R] [CommRing S] (r : ℕ) [NeZero r]
    (f : R →+* S) (c : S)
    (hsub : Submonoid.powers (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R) ≤
      (Submonoid.powers (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S)).comap
        (MvPolynomial.map f))
    (z : Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) R)) :
    projChartOverlapEquiv S r
        (algebraMap (MvPolynomial (Fin r) S)
            (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S))
            (MvPolynomial.C c) *
          IsLocalization.map
            (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S))
            (MvPolynomial.map f) hsub z) =
      algebraMap (MvPolynomial (Fin r) S)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S))
          (MvPolynomial.C c) *
        IsLocalization.map
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S))
          (MvPolynomial.map f) hsub (projChartOverlapEquiv R r z) := by
  have hC :
      projChartOverlapEquiv S r
          (algebraMap (MvPolynomial (Fin r) S)
            (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S))
            (MvPolynomial.C c)) =
        algebraMap (MvPolynomial (Fin r) S)
          (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) S))
          (MvPolynomial.C c) := by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply S (MvPolynomial (Fin r) S)]
    exact (projChartOverlapEquiv S r).commutes c
  rw [map_mul, hC]
  congr 1
  exact (RingHom.congr_fun (projChartOverlapEquiv_map r f) z).symm

/-- Transport a `Localization.Away` `R`-algebra along an equality of the inverted element. -/
def localizationAwayCast {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a b : A} (h : a = b) :
    Localization.Away a ≃ₐ[R] Localization.Away b := by
  subst h
  exact AlgEquiv.refl

@[simp]
lemma localizationAwayCast_algebraMap (R : Type*) {A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {a b : A} (h : a = b) (p : A) :
    localizationAwayCast (R := R) h (algebraMap A _ p) = algebraMap A _ p := by
  subst h
  rfl

end ChartOverlapInvolution

/-! ### Section 2: Projective Space Linear Automorphisms -/

section ProjectiveSpaceAut

variable (k : Type u) [Field k] (r : ℕ)

/-- The transformed global coordinate section `∑ l, e (Pi.single j 1) l • Z_l` on `ℙʳ_k`. -/
def projSpaceLinearCoord (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k)) (j : Fin (r + 1)) :
    Γ((projectiveSpaceTwistingOne k r).obj, ⊤) :=
  ((symUniversalPair k (Fin (r + 1) → k)).pullback
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin (r + 1)))).inv).linearMap
    (e (Pi.single j 1))

lemma projSpaceLinearCoord_eq_sum (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k))
    (j : Fin (r + 1)) :
    projSpaceLinearCoord k r e j =
      ∑ l : Fin (r + 1),
        (e (Pi.single j 1) l) • projectiveSpaceCoordSection k r l := by
  let p₀ := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin (r + 1)))
  let Lmap := ((symUniversalPair k (Fin (r + 1) → k)).pullback p₀.inv).linearMap
  have hvec : e (Pi.single j 1) =
      ∑ l : Fin (r + 1), (e (Pi.single j 1) l) • Pi.single l (1 : k) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  change Lmap (e (Pi.single j 1)) = _
  conv_lhs => rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul]; rfl

lemma isGeneratingSectionFamily_projSpaceLinearCoord
    (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k)) :
    (projectiveSpaceTwistingOne k r).IsGeneratingSectionFamily (projSpaceLinearCoord k r e) := by
  let p₀ := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin (r + 1)))
  let Lmap := ((symUniversalPair k (Fin (r + 1) → k)).pullback p₀.inv).linearMap
  rw [InvertibleSheaf.isGeneratingSectionFamily_iff, eq_top_iff]
  intro x hxtop
  have hcov := iSup_projectiveSpaceBasicOpen k r
  have hx : x ∈ ⨆ l : Fin (r + 1), projectiveSpaceBasicOpen k r l := by rw [hcov]; exact hxtop
  rw [Opens.mem_iSup] at hx
  obtain ⟨l, hxl⟩ := hx
  rw [← nonvanishingLocus_projectiveSpaceCoordSection k r l] at hxl
  have hback : Pi.single l (1 : k) =
      ∑ j : Fin (r + 1), (e.symm (Pi.single l 1) j) • e (Pi.single j 1) := by
    have h1 : e.symm (Pi.single l 1) =
        ∑ j : Fin (r + 1), (e.symm (Pi.single l 1) j) • Pi.single j 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← e.apply_symm_apply (Pi.single l 1), h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have hsec : projectiveSpaceCoordSection k r l =
      ∑ j : Fin (r + 1),
        (e.symm (Pi.single l 1) j) • projSpaceLinearCoord k r e j := by
    change Lmap (Pi.single l 1) = _
    conv_lhs => rw [hback, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  by_contra hnot
  rw [Opens.mem_iSup, not_exists] at hnot
  let M := (projectiveSpaceTwistingOne k r).obj
  have htop : Submodule.span ((projectiveSpace k r).presheaf.stalk x)
      {M.presheaf.germ ⊤ x hxtop (projectiveSpaceCoordSection k r l)} = ⊤ :=
    (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hxtop).mp hxl
  have hbij := Scheme.Modules.bijective_toSpanSingleton_of_span_eq_top M x htop
  let g₀ := M.presheaf.germ ⊤ x hxtop (projectiveSpaceCoordSection k r l)
  have hmem_m : ∀ j : Fin (r + 1),
      ∃ a : (projectiveSpace k r).presheaf.stalk x,
        a ∈ IsLocalRing.maximalIdeal ((projectiveSpace k r).presheaf.stalk x) ∧
        M.presheaf.germ ⊤ x hxtop (projSpaceLinearCoord k r e j) = a • g₀ := by
    intro j
    obtain ⟨a, ha⟩ := hbij.2 (M.presheaf.germ ⊤ x hxtop (projSpaceLinearCoord k r e j))
    refine ⟨a, ?_, ha.symm⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hnot j
    rw [Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hxtop, ← ha]
    change Submodule.span _ {a • g₀} = ⊤
    rw [Submodule.span_singleton_smul_eq hu, htop]
  choose a ha_m ha_eq using hmem_m
  have h1 : g₀ =
      (∑ j : Fin (r + 1),
        ((projectiveSpace k r).presheaf.germ ⊤ x hxtop
          (((projectiveSpace k r).baseRingToStructurePresheaf k).app (op ⊤)
            (e.symm (Pi.single l 1) j))) * a j) • g₀ := by
    rw [Finset.sum_smul]
    conv_lhs => change M.presheaf.germ ⊤ x hxtop (projectiveSpaceCoordSection k r l)
    rw [hsec, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      Scheme.Modules.germ_smul, ha_eq j, mul_smul]
  have hone : (1 : (projectiveSpace k r).presheaf.stalk x) =
      ∑ j : Fin (r + 1),
        ((projectiveSpace k r).presheaf.germ ⊤ x hxtop
          (((projectiveSpace k r).baseRingToStructurePresheaf k).app (op ⊤)
            (e.symm (Pi.single l 1) j))) * a j :=
    hbij.1 (by
      rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, one_smul]
      exact h1)
  have hone_m : (1 : (projectiveSpace k r).presheaf.stalk x) ∈
      IsLocalRing.maximalIdeal ((projectiveSpace k r).presheaf.stalk x) := by
    rw [hone]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (ha_m j)
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hone_m isUnit_one)

/-- The `Spec k`-endomorphism of `projectiveSpace k r` associated to a linear equivalence `e`. -/
def projSpaceLinearHom (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k)) :
    projectiveSpace k r ⟶ projectiveSpace k r :=
  (projectiveSpaceTwistingOne k r).toProjectiveSpace k (projSpaceLinearCoord k r e)
    (isGeneratingSectionFamily_projSpaceLinearCoord k r e)

instance instIsOverProjSpaceLinearHom (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k)) :
    Scheme.Hom.IsOver (projSpaceLinearHom k r e) (Spec (.of k)) :=
  inferInstanceAs (Scheme.Hom.IsOver ((projectiveSpaceTwistingOne k r).toProjectiveSpace k _ _) _)

private lemma pullbackId_hom_app_pullbackSectionsLE {Y : Scheme.{u}} (M : Y.Modules)
    (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackId Y).hom.app M).app ⊤
      (Scheme.Hom.pullbackSectionsLE (𝟙 Y) M ⊤ ⊤ (Scheme.Hom.preimage_top (𝟙 Y)).ge s) = s := by
  have hid' : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y)).unit.app M ≫
      (Scheme.Modules.pushforward (𝟙 Y)).map ((Scheme.Modules.pullbackId Y).hom.app M) =
      (Scheme.Modules.pushforwardId Y).inv.app M := by
    have hc := Scheme.Modules.conjugateEquiv_pullbackId_hom Y
    have hu := CategoryTheory.unit_conjugateEquiv (Adjunction.id (C := Y.Modules))
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y))
      (Scheme.Modules.pullbackId Y).hom M
    rw [hc] at hu
    exact hu.symm
  have happ := congrArg (fun φ : M ⟶ (Scheme.Modules.pushforward (𝟙 Y)).obj M => φ.app ⊤ s) hid'
  have h1 : (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y)).unit.app M ≫
      (Scheme.Modules.pushforward (𝟙 Y)).map
        ((Scheme.Modules.pullbackId Y).hom.app M)).app ⊤) s =
      ((Scheme.Modules.pullbackId Y).hom.app M).app ⊤
        (Scheme.Hom.pullbackSectionsLE (𝟙 Y) M ⊤ ⊤ (Scheme.Hom.preimage_top (𝟙 Y)).ge s) := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforward_map_app, ← Scheme.Hom.pullbackSections_apply,
      ← Scheme.Hom.pullbackSectionsLE_self]
    rfl
  exact h1.symm.trans happ

private lemma eqToHom_comp_app_top_id {Y : Scheme.{u}} {A B C : Y.Modules}
    (e : A = B) (ψ : B ⟶ C) {s : Γ(A, ⊤)} {s' : Γ(B, ⊤)} (hs : HEq s s') :
    (eqToHom e ≫ ψ).app ⊤ s = ψ.app ⊤ s' := by
  cases e
  cases eq_of_heq hs
  rw [eqToHom_refl, Category.id_comp]

lemma projSpaceLinearHom_comp (e₁ e₂ : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k)) :
    projSpaceLinearHom k r e₁ ≫ projSpaceLinearHom k r e₂ =
      projSpaceLinearHom k r (e₂.trans e₁) := by
  let f₁ := projSpaceLinearHom k r e₁
  let f₂ := projSpaceLinearHom k r e₂
  let L := projectiveSpaceTwistingOne k r
  have hrec := InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r)
    (f₁ ≫ f₂)
  rw [← hrec]
  let η₂ : (InvertibleSheaf.pullback f₂).obj L ≅ L :=
    L.pullbackTwistingIsoOfToProjectiveSpace k (projSpaceLinearCoord k r e₂)
      (isGeneratingSectionFamily_projSpaceLinearCoord k r e₂)
  let η₁ : (InvertibleSheaf.pullback f₁).obj L ≅ L :=
    L.pullbackTwistingIsoOfToProjectiveSpace k (projSpaceLinearCoord k r e₁)
      (isGeneratingSectionFamily_projSpaceLinearCoord k r e₁)
  let φ : (InvertibleSheaf.pullback (f₁ ≫ f₂)).obj L ≅ L :=
    (InvertibleSheaf.pullbackComp f₁ f₂).symm.app L ≪≫
      (InvertibleSheaf.pullback f₁).mapIso η₂ ≪≫ η₁
  refine InvertibleSheaf.toProjectiveSpace_eq_of_iso _ _ φ fun j => ?_
  let η₂' : (Scheme.Modules.pullback f₂).obj L.obj ⟶ L.obj :=
    eqToHom (InvertibleSheaf.pullback_obj_obj f₂ L).symm ≫ η₂.hom.hom
  let η₁' : (Scheme.Modules.pullback f₁).obj L.obj ⟶ L.obj :=
    eqToHom (InvertibleSheaf.pullback_obj_obj f₁ L).symm ≫ η₁.hom.hom
  have hη₂_app : ∀ s : Γ((Scheme.Modules.pullback f₂).obj L.obj, ⊤),
      η₂'.app ⊤ s = η₂.hom.hom.app ⊤ s := fun _ =>
    eqToHom_comp_app_top_id (InvertibleSheaf.pullback_obj_obj f₂ L).symm η₂.hom.hom HEq.rfl
  have hη₁_app : ∀ s : Γ((Scheme.Modules.pullback f₁).obj L.obj, ⊤),
      η₁'.app ⊤ s = η₁.hom.hom.app ⊤ s := fun _ =>
    eqToHom_comp_app_top_id (InvertibleSheaf.pullback_obj_obj f₁ L).symm η₁.hom.hom HEq.rfl
  have hη₂_coord : ∀ l : Fin (r + 1), η₂'.app ⊤
      (f₂.pullbackSectionsLE L.obj ⊤ ⊤ f₂.preimage_top.ge (projectiveSpaceCoordSection k r l)) =
      projSpaceLinearCoord k r e₂ l := fun l =>
    (hη₂_app _).trans (L.pullbackTwistingIsoOfToProjectiveSpace_hom_app_top
      (projSpaceLinearCoord k r e₂) (isGeneratingSectionFamily_projSpaceLinearCoord k r e₂) l)
  have hη₁_coord : ∀ l : Fin (r + 1), η₁'.app ⊤
      (f₁.pullbackSectionsLE L.obj ⊤ ⊤ f₁.preimage_top.ge (projectiveSpaceCoordSection k r l)) =
      projSpaceLinearCoord k r e₁ l := fun l =>
    (hη₁_app _).trans (L.pullbackTwistingIsoOfToProjectiveSpace_hom_app_top
      (projSpaceLinearCoord k r e₁) (isGeneratingSectionFamily_projSpaceLinearCoord k r e₁) l)
  have hφ_hom : φ.hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj (f₁ ≫ f₂) L) ≫
        ((Scheme.Modules.pullbackComp f₁ f₂).inv.app L.obj ≫
          (Scheme.Modules.pullback f₁).map η₂' ≫ η₁') := by
    change (((InvertibleSheaf.pullbackComp f₁ f₂).inv.app L) ≫
        (InvertibleSheaf.pullback f₁).map η₂.hom ≫ η₁.hom).hom = _
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      InvertibleSheaf.pullbackComp_inv_app_hom, InvertibleSheaf.pullback_map]
    simp only [η₂', η₁', Functor.map_comp, Category.assoc]
    congr 2
    rw [← Category.assoc]
    congr 1
    rw [eqToHom_trans, CategoryTheory.eqToHom_map]
  have hcomp_app :
      φ.hom.hom.app ⊤ (((projectiveSpaceUniversalFamily k r).pullback (f₁ ≫ f₂)).sections j) =
      η₁'.app ⊤ (((Scheme.Modules.pullback f₁).map η₂').app ⊤
        (((Scheme.Modules.pullbackComp f₁ f₂).inv.app L.obj).app ⊤
          ((f₁ ≫ f₂).pullbackSectionsLE L.obj ⊤ ⊤ (f₁ ≫ f₂).preimage_top.ge
            (projectiveSpaceCoordSection k r j)))) := by
    have hsec : HEq (((projectiveSpaceUniversalFamily k r).pullback (f₁ ≫ f₂)).sections j)
        ((f₁ ≫ f₂).pullbackSectionsLE L.obj ⊤ ⊤ (f₁ ≫ f₂).preimage_top.ge
          (projectiveSpaceCoordSection k r j)) := by
      rw [GeneratingSectionFamily.pullback_sections_apply, projectiveSpaceUniversalFamily_sections]
      exact HEq.rfl
    have hstep := eqToHom_comp_app_top_id (InvertibleSheaf.pullback_obj_obj (f₁ ≫ f₂) L)
      ((Scheme.Modules.pullbackComp f₁ f₂).inv.app L.obj ≫
        (Scheme.Modules.pullback f₁).map η₂' ≫ η₁') hsec
    rw [hφ_hom]
    exact hstep.trans (by
      rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
      rfl)
  refine hcomp_app.trans ?_
  rw [Scheme.Hom.pullbackSectionsLE_comp f₂ L.obj ⊤ f₁ ⊤ f₂.preimage_top.ge f₁.preimage_top.ge,
    Scheme.Hom.pullbackSectionsLE_naturality, hη₂_coord]
  rw [projSpaceLinearCoord_eq_sum k r e₂ j, map_sum, map_sum]
  have hsum : ∀ l : Fin (r + 1),
      η₁'.app ⊤ (f₁.pullbackSectionsLE L.obj ⊤ ⊤ f₁.preimage_top.ge
        ((e₂ (Pi.single j 1) l) • projectiveSpaceCoordSection k r l)) =
      (e₂ (Pi.single j 1) l) • projSpaceLinearCoord k r e₁ l := fun l => by
    have hsmul : f₁.pullbackSectionsLE L.obj ⊤ ⊤ f₁.preimage_top.ge
        ((e₂ (Pi.single j 1) l) • projectiveSpaceCoordSection k r l) =
        (((projectiveSpace k r).baseRingToStructurePresheaf k).app (op ⊤)
          (e₂ (Pi.single j 1) l)) •
          f₁.pullbackSectionsLE L.obj ⊤ ⊤ f₁.preimage_top.ge
            (projectiveSpaceCoordSection k r l) := by
      rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
        map_smulₛₗ]
      congr 1
      have h1 := Scheme.Modules.app_baseRingToStructurePresheaf k f₁ ⊤ (e₂ (Pi.single j 1) l)
      rw [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
      exact (congrArg ((projectiveSpace k r).presheaf.map
          (homOfLE f₁.preimage_top.ge).op).hom h1).trans
        (ConcreteCategory.congr_hom
          (((projectiveSpace k r).baseRingToStructurePresheaf k).naturality
            (homOfLE f₁.preimage_top.ge).op) (e₂ (Pi.single j 1) l))
    rw [hsmul, Scheme.Modules.Hom.app_smul, hη₁_coord,
      ← Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
  simp_rw [hsum]
  let p₀ := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin (r + 1)))
  let Lmap := ((symUniversalPair k (Fin (r + 1) → k)).pullback p₀.inv).linearMap
  have heq : (e₂.trans e₁) (Pi.single j 1) =
      ∑ l : Fin (r + 1), (e₂ (Pi.single j 1) l) • e₁ (Pi.single l 1) := by
    have h1 : e₂ (Pi.single j 1) =
        ∑ l : Fin (r + 1), (e₂ (Pi.single j 1) l) • Pi.single l 1 := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    change e₁ (e₂ (Pi.single j 1)) = _
    conv_lhs => rw [h1, map_sum]
    refine Finset.sum_congr rfl fun l _ => map_smul _ _ _
  change _ = Lmap ((e₂.trans e₁) (Pi.single j 1))
  rw [heq, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul]; rfl

lemma projSpaceLinearHom_refl :
    projSpaceLinearHom k r (LinearEquiv.refl k (Fin (r + 1) → k)) = 𝟙 (projectiveSpace k r) := by
  have hrec := InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r)
    (𝟙 (projectiveSpace k r))
  rw [← hrec]
  let L := projectiveSpaceTwistingOne k r
  symm
  refine InvertibleSheaf.toProjectiveSpace_eq_of_iso _ _
    ((InvertibleSheaf.pullbackId (projectiveSpace k r)).app L) fun j => ?_
  change (((InvertibleSheaf.pullbackId (projectiveSpace k r)).hom.app L).hom).app ⊤
    (((projectiveSpaceUniversalFamily k r).pullback (𝟙 (projectiveSpace k r))).sections j) = _
  rw [InvertibleSheaf.pullbackId_hom_app_hom]
  have hsec : HEq
      (((projectiveSpaceUniversalFamily k r).pullback (𝟙 (projectiveSpace k r))).sections j)
      (Scheme.Hom.pullbackSectionsLE (𝟙 (projectiveSpace k r)) L.obj ⊤ ⊤
        (Scheme.Hom.preimage_top (𝟙 (projectiveSpace k r))).ge
        (projectiveSpaceCoordSection k r j)) := by
    rw [GeneratingSectionFamily.pullback_sections_apply, projectiveSpaceUniversalFamily_sections]
    exact HEq.rfl
  exact (eqToHom_comp_app_top_id (InvertibleSheaf.pullback_obj_obj (𝟙 (projectiveSpace k r)) L)
    ((Scheme.Modules.pullbackId (projectiveSpace k r)).hom.app L.obj) hsec).trans
    (pullbackId_hom_app_pullbackSectionsLE L.obj (projectiveSpaceCoordSection k r j))

/-- The `Spec k`-automorphism of `projectiveSpace k r` induced by a linear automorphism `e` of
`Fin (r + 1) → k`. -/
def projSpaceLinearAut (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k)) :
    projectiveSpace k r ≅ projectiveSpace k r where
  hom := projSpaceLinearHom k r e
  inv := projSpaceLinearHom k r e.symm
  hom_inv_id := by
    rw [projSpaceLinearHom_comp, LinearEquiv.symm_trans_self, projSpaceLinearHom_refl]
  inv_hom_id := by
    rw [projSpaceLinearHom_comp, LinearEquiv.self_trans_symm, projSpaceLinearHom_refl]

@[simp]
lemma projSpaceLinearAut_hom (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k)) :
    (projSpaceLinearAut k r e).hom = projSpaceLinearHom k r e := by
  rfl

@[simp]
lemma projSpaceLinearAut_inv (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k)) :
    (projSpaceLinearAut k r e).inv = projSpaceLinearHom k r e.symm := by
  rfl

instance instIsOverProjSpaceLinearAutHom (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k)) :
    Scheme.Hom.IsOver (projSpaceLinearAut k r e).hom (Spec (.of k)) :=
  instIsOverProjSpaceLinearHom k r e

instance instIsOverProjSpaceLinearAutInv (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k)) :
    Scheme.Hom.IsOver (projSpaceLinearAut k r e).inv (Spec (.of k)) :=
  instIsOverProjSpaceLinearHom k r e.symm

/-- Preimage of the `j`-th standard chart under `projSpaceLinearAut k r e` is the nonvanishing
locus of `projSpaceLinearCoord k r e j`. -/
lemma projSpaceLinearAut_preimage_basicOpen (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k))
    (j : Fin (r + 1)) :
    (projSpaceLinearAut k r e).hom ⁻¹ᵁ projectiveSpaceBasicOpen k r j =
      (projectiveSpaceTwistingOne k r).obj.nonvanishingLocus (projSpaceLinearCoord k r e j) :=
  (projectiveSpaceTwistingOne k r).toProjectiveSpace_preimage_basicOpen
    (projSpaceLinearCoord k r e) (isGeneratingSectionFamily_projSpaceLinearCoord k r e) j

/-- Pullback of `𝒪(1)` along `projSpaceLinearAut k r e` is isomorphic to `𝒪(1)`. -/
def pullbackTwistingIsoProjSpaceLinearAut (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k)) :
    (InvertibleSheaf.pullback (projSpaceLinearAut k r e).hom).obj
      (projectiveSpaceTwistingOne k r) ≅ projectiveSpaceTwistingOne k r :=
  (projectiveSpaceTwistingOne k r).pullbackTwistingIsoOfToProjectiveSpace k
    (projSpaceLinearCoord k r e) (isGeneratingSectionFamily_projSpaceLinearCoord k r e)

/-- Pulling back global sections along any scheme isomorphism `α : Y ≅ Y'` is injective. -/
lemma injective_pullbackSectionsLE_of_iso {Y Y' : Scheme.{u}} (α : Y ≅ Y') (M : Y'.Modules) :
    Function.Injective (α.hom.pullbackSectionsLE M ⊤ ⊤ α.hom.preimage_top.ge) := by
  have h1 : ∀ s : Γ(M, ⊤),
      ((Scheme.Modules.pullbackId Y').hom.app M).app ⊤
        (((Scheme.Modules.pullbackCongr α.inv_hom_id).hom.app M).app ⊤
          (((Scheme.Modules.pullbackComp α.inv α.hom).hom.app M).app ⊤
            (α.inv.pullbackSectionsLE ((Scheme.Modules.pullback α.hom).obj M) ⊤ ⊤
              α.inv.preimage_top.ge
              (α.hom.pullbackSectionsLE M ⊤ ⊤ α.hom.preimage_top.ge s)))) = s := by
    intro s
    rw [Scheme.Hom.pullbackSectionsLE_comp_hom,
      Scheme.Hom.pullbackSectionsLE_congr (α.inv ≫ α.hom) M ⊤ ⊤ _ α.inv_hom_id]
    exact pullbackId_hom_app_pullbackSectionsLE M s
  intro s₁ s₂ hs
  rw [← h1 s₁, ← h1 s₂, hs]

/-- Precomposing a non-degenerate projective embedding with `projSpaceLinearAut` preserves
`IsNonDegenerateProjectiveEmbedding`. -/
theorem isNonDegenerateProjectiveEmbedding_comp_projSpaceLinearAut
    {d : ℤ} {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {i : X ⟶ projectiveSpace k r}
    (hnd : IsNonDegenerateProjectiveEmbedding k r d i)
    (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k)) :
    IsNonDegenerateProjectiveEmbedding k r d (i ≫ (projSpaceLinearAut k r e).hom) := by
  let α := projSpaceLinearAut k r e
  obtain ⟨hcl, hover, hdeg, hinj⟩ := (isNonDegenerateProjectiveEmbedding_iff k r d i).mp hnd
  rw [isNonDegenerateProjectiveEmbedding_iff]
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · let η : (InvertibleSheaf.pullback (i ≫ α.hom)).obj (projectiveSpaceTwistingOne k r) ≅
        (InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne k r) :=
      (InvertibleSheaf.pullbackComp i α.hom).symm.app (projectiveSpaceTwistingOne k r) ≪≫
        (InvertibleSheaf.pullback i).mapIso (pullbackTwistingIsoProjSpaceLinearAut k r e)
    let ηObj : ((InvertibleSheaf.pullback (i ≫ α.hom)).obj (projectiveSpaceTwistingOne k r)).obj ≅
        ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne k r)).obj :=
      (SheafOfModules.isInvertible X).ι.mapIso η
    rw [InvertibleSheaf.eulerDegree_congr k ηObj, hdeg]
  · intro s₁ s₂ hs
    have hcomp := fun s => Scheme.Hom.pullbackSectionsLE_comp α.hom
      (projectiveSpaceTwistingOne k r).obj ⊤ i ⊤ α.hom.preimage_top.ge i.preimage_top.ge s
    have h1 : i.pullbackSectionsLE _ ⊤ ⊤ i.preimage_top.ge
          (α.hom.pullbackSectionsLE _ ⊤ ⊤ α.hom.preimage_top.ge s₁) =
        i.pullbackSectionsLE _ ⊤ ⊤ i.preimage_top.ge
          (α.hom.pullbackSectionsLE _ ⊤ ⊤ α.hom.preimage_top.ge s₂) := by
      rw [← hcomp s₁, ← hcomp s₂, hs]
    let φIso := pullbackTwistingIsoProjSpaceLinearAut k r e
    let φ : (Scheme.Modules.pullback α.hom).obj (projectiveSpaceTwistingOne k r).obj ⟶
        (projectiveSpaceTwistingOne k r).obj := φIso.hom.hom
    have hnat := fun s => Scheme.Hom.pullbackSectionsLE_naturality i _ ⊤ ⊤ i.preimage_top.ge φ s
    have h2 : i.pullbackSectionsLE _ ⊤ ⊤ i.preimage_top.ge
          (φ.app ⊤ (α.hom.pullbackSectionsLE _ ⊤ ⊤ α.hom.preimage_top.ge s₁)) =
        i.pullbackSectionsLE _ ⊤ ⊤ i.preimage_top.ge
          (φ.app ⊤ (α.hom.pullbackSectionsLE _ ⊤ ⊤ α.hom.preimage_top.ge s₂)) := by
      rw [← hnat, ← hnat, h1]
    have h3 := hinj h2
    have hφ_iso : IsIso (φ.app ⊤) := by
      let ψ : (projectiveSpaceTwistingOne k r).obj ⟶
          (Scheme.Modules.pullback α.hom).obj (projectiveSpaceTwistingOne k r).obj := φIso.inv.hom
      refine ⟨⟨ψ.app ⊤, ?_, ?_⟩⟩
      · rw [← Scheme.Modules.Hom.comp_app]
        have h : φ ≫ ψ = 𝟙 _ := congrArg (fun f => f.hom) φIso.hom_inv_id
        rw [h]; rfl
      · rw [← Scheme.Modules.Hom.comp_app]
        have h : ψ ≫ φ = 𝟙 _ := congrArg (fun f => f.hom) φIso.inv_hom_id
        rw [h]; rfl
    have hφ_inj : Function.Injective (φ.app ⊤) := (ConcreteCategory.bijective_of_isIso (φ.app ⊤)).1
    exact injective_pullbackSectionsLE_of_iso α (projectiveSpaceTwistingOne k r).obj (hφ_inj h3)

/-- Pullback of an ideal sheaf along a scheme isomorphism `α : Y ≅ Y'` is canonically isomorphic
to its inverse image ideal sheaf `I.comap α.hom`. -/
def pullbackIdealSheafIsoComap {Y Y' : Scheme.{u}} (I : Y'.IdealSheafData) (α : Y ≅ Y') :
    (Scheme.Modules.pullback α.hom).obj I.sheaf ≅ (I.comap α.hom).sheaf := by
  let J := I.comap α.hom
  let φ : I.sheaf.restrict α.hom ⟶ 𝟙_ Y.Modules :=
    (Scheme.Modules.restrictFunctor α.hom).map I.sheafι ≫ (Scheme.Modules.restrictUnitIso α.hom).hom
  have hφ_app : ∀ (U : Y.Opens) (t : Γ(I.sheaf.restrict α.hom, U)),
      φ.app U t = (α.hom.appIso U).hom (I.sheafι.app (α.hom ''ᵁ U) t) := fun _ _ => rfl
  have hmem : ∀ (U : Y.Opens) (t : Γ(I.sheaf.restrict α.hom, U)), φ.app U t ∈ J.sections U := by
    intro U t
    rw [hφ_app, Scheme.Hom.appIso_hom]
    exact J.map_mem_sections (eqToHom (α.hom.preimage_image_eq U).symm)
      (I.app_mem_sections_comap α.hom (I.sheafι_app_mem (α.hom ''ᵁ U) t))
  let ψ : I.sheaf.restrict α.hom ⟶ J.sheaf := J.sheafLift φ hmem
  have hψ_comp : ∀ (U : Y.Opens) (t : Γ(I.sheaf.restrict α.hom, U)),
      J.sheafι.app U (ψ.app U t) = φ.app U t := fun U t => by
    have h := congrArg (fun f : I.sheaf.restrict α.hom ⟶ 𝟙_ Y.Modules => f.app U t)
      (J.sheafLift_ι φ hmem)
    exact h
  have hψ_iso : IsIso ψ := by
    refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U => ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · intro t₁ t₂ ht
      have h1 := congrArg (J.sheafι.app U) ht
      rw [hψ_comp U t₁, hψ_comp U t₂, hφ_app, hφ_app] at h1
      have h3 := (α.hom.appIso U).commRingCatIsoToRingEquiv.injective h1
      exact I.sheafι_app_injective (α.hom ''ᵁ U) h3
    · intro s
      let r0 : Γ(Y', α.hom ''ᵁ U) := (α.hom.appIso U).inv (J.sheafι.app U s)
      have hpre : α.hom ''ᵁ U = α.inv ⁻¹ᵁ U := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          change α.inv (α.hom x) ∈ U
          have hinv : α.inv (α.hom x) = x := by
            simp
          rwa [hinv]
        · intro hy
          refine ⟨α.inv y, hy, ?_⟩
          simp
      have hr0_eq :
          r0 = Y'.presheaf.map (eqToHom hpre).op (α.inv.app U (J.sheafι.app U s)) := by
        apply (α.hom.appIso U).commRingCatIsoToRingEquiv.injective
        have hL : (α.hom.appIso U).commRingCatIsoToRingEquiv r0 = J.sheafι.app U s :=
          (α.hom.appIso U).inv_hom_id_apply (J.sheafι.app U s)
        have hcomp :
            α.inv.app U ≫ Y'.presheaf.map (eqToHom hpre).op ≫ (α.hom.appIso U).hom =
              𝟙 Γ(Y, U) := by
          have h1 : α.inv.app U ≫ Y'.presheaf.map (eqToHom hpre).op =
              α.inv.appLE U (α.hom ''ᵁ U) hpre.le := by
            rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
          have h2 : (α.hom.appIso U).hom =
              α.hom.appLE (α.hom ''ᵁ U) U (Scheme.Hom.preimage_image_eq α.hom U).ge := by
            rw [Scheme.Hom.appIso_hom, Scheme.Hom.appLE]
            rfl
          rw [← Category.assoc, h1, h2, Scheme.Hom.appLE_comp_appLE]
          have happ : ∀ (g : Y ⟶ Y) (hg : g = 𝟙 Y) (hle : U ≤ g ⁻¹ᵁ U),
              g.appLE U U hle = 𝟙 Γ(Y, U) := fun _ hg _ => by
            subst hg
            simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
            exact (Category.id_comp _).trans (Y.presheaf.map_id (op U))
          exact happ (α.hom ≫ α.inv) α.hom_inv_id _
        have hR : (α.hom.appIso U).commRingCatIsoToRingEquiv
            (Y'.presheaf.map (eqToHom hpre).op (α.inv.app U (J.sheafι.app U s))) =
            J.sheafι.app U s :=
          ConcreteCategory.congr_hom hcomp (J.sheafι.app U s)
        exact hL.trans hR.symm
      have hr0 : r0 ∈ I.sections (α.hom ''ᵁ U) := by
        have hJ : J.comap α.inv = I := by
          change (I.comap α.hom).comap α.inv = I
          rw [← Scheme.IdealSheafData.comap_comp, α.inv_hom_id, Scheme.IdealSheafData.comap_id]
        have h1 : α.inv.app U (J.sheafι.app U s) ∈ (J.comap α.inv).sections (α.inv ⁻¹ᵁ U) :=
          J.app_mem_sections_comap α.inv (J.sheafι_app_mem U s)
        have h2 := (J.comap α.inv).map_mem_sections (eqToHom hpre) h1
        rw [hJ] at h2
        rwa [hr0_eq]
      refine ⟨I.sectionMk r0 hr0, ?_⟩
      apply J.sheafι_app_injective U
      refine (hψ_comp U (I.sectionMk r0 hr0)).trans ?_
      refine (hφ_app U (I.sectionMk r0 hr0)).trans ?_
      change (α.hom.appIso U).hom (I.sheafι.app (α.hom ''ᵁ U) (I.sectionMk r0 hr0)) = _
      rw [Scheme.IdealSheafData.sheafι_app_sectionMk]
      exact (α.hom.appIso U).inv_hom_id_apply (J.sheafι.app U s)
  exact ((Scheme.Modules.restrictFunctorIsoPullback α.hom).app I.sheaf).symm ≪≫
    @asIso _ _ _ _ ψ hψ_iso

/-- Composing a closed immersion with an isomorphism preserves `ker.sheaf` up to pullback iso. -/
def pullbackKerSheafCompIso {X Y Y' : Scheme.{u}} (i : X ⟶ Y) (α : Y ≅ Y') :
    (Scheme.Modules.pullback α.hom).obj (i ≫ α.hom).ker.sheaf ≅ i.ker.sheaf :=
  pullbackIdealSheafIsoComap (i ≫ α.hom).ker α ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.sheaf
      (Scheme.Hom.comap_ker_comp_of_isClosedImmersion i α.hom))

/-- Pullback of the tangent sheaf along a `Spec k`-isomorphism `α : Y ≅ Y'` is isomorphic to the
tangent sheaf of `Y`. -/
def pullbackTangentSheafIsoOfIso {Y Y' : Scheme.{u}} [Scheme.Over Y (Spec (.of k))]
    [Scheme.Over Y' (Spec (.of k))] [LocallyOfFinitePresentation (Y' ↘ Spec (.of k))]
    (α : Y ≅ Y') [α.hom.IsOver (Spec (.of k))] :
    (Scheme.Modules.pullback α.hom).obj (Y'.tangentSheaf k) ≅ Y.tangentSheaf k := by
  let _ : IsOpenImmersion α.hom := inferInstance
  let _ : Flat α.hom := inferInstance
  let _ : (Y'.relativeDifferentials k).IsQuasicoherent := inferInstance
  let _ : (Y'.relativeDifferentials k).IsFinitePresentation := inferInstance
  have hIso : IsIso ((pullbackIhomComparison (Y'.relativeDifferentials k) α.hom).app
      (𝟙_ Y'.Modules)) :=
    Scheme.Hom.isIso_pullbackIhomComparison_app α.hom (Y'.relativeDifferentials k) (𝟙_ Y'.Modules)
  let e1 : (Scheme.Modules.pullback α.hom).obj (Y'.tangentSheaf k) ≅
      (ihom ((Scheme.Modules.pullback α.hom).obj (Y'.relativeDifferentials k))).obj
        ((Scheme.Modules.pullback α.hom).obj (𝟙_ Y'.Modules)) :=
    @asIso _ _ _ _ ((pullbackIhomComparison (Y'.relativeDifferentials k) α.hom).app (𝟙_ Y'.Modules))
      hIso
  let eΩ : (Scheme.Modules.pullback α.hom).obj (Y'.relativeDifferentials k) ≅
      Y.relativeDifferentials k :=
    ((Scheme.Modules.restrictFunctorIsoPullback α.hom).app (Y'.relativeDifferentials k)).symm ≪≫
      relativeDifferentialsRestrictIso k α.hom
  let e2 : (ihom ((Scheme.Modules.pullback α.hom).obj (Y'.relativeDifferentials k))).obj
        ((Scheme.Modules.pullback α.hom).obj (𝟙_ Y'.Modules)) ≅
      (ihom (Y.relativeDifferentials k)).obj (𝟙_ Y.Modules) :=
    { hom := (ihom _).map (Scheme.Modules.pullbackObjUnitIso α.hom).hom ≫
        (MonoidalClosed.pre eΩ.inv).app (𝟙_ Y.Modules)
      inv := (MonoidalClosed.pre eΩ.hom).app (𝟙_ Y.Modules) ≫
        (ihom _).map (Scheme.Modules.pullbackObjUnitIso α.hom).inv
      hom_inv_id := by
        rw [Category.assoc, ← Category.assoc ((MonoidalClosed.pre eΩ.inv).app _)]
        have hpre : (MonoidalClosed.pre eΩ.inv).app (𝟙_ Y.Modules) ≫
            (MonoidalClosed.pre eΩ.hom).app (𝟙_ Y.Modules) = 𝟙 _ := by
          rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
            MonoidalClosed.pre_id, NatTrans.id_app]
        rw [hpre, Category.id_comp, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id]
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc ((ihom _).map _),
          ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp,
          ← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id,
          MonoidalClosed.pre_id, NatTrans.id_app] }
  exact e1 ≪≫ e2

/-- Precomposing an unobstructed embedding with `projSpaceLinearAut` preserves
`IsUnobstructedInProjectiveSpace`. -/
theorem isUnobstructedInProjectiveSpace_comp_projSpaceLinearAut
    {X : Scheme.{u}} {i : X ⟶ projectiveSpace k r}
    (hunob : IsUnobstructedInProjectiveSpace k r i)
    (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k)) :
    IsUnobstructedInProjectiveSpace k r (i ≫ (projSpaceLinearAut k r e).hom) := by
  let α := projSpaceLinearAut k r e
  obtain ⟨hN, hT⟩ := (isUnobstructedInProjectiveSpace_iff k r i).mp hunob
  have _ : Subsingleton ((Scheme.Modules.cohomologyFunctor X 1).obj i.normalSheaf) := hN
  have _ : Subsingleton ((Scheme.Modules.cohomologyFunctor X 1).obj
      ((Scheme.Modules.pullback i).obj ((projectiveSpace k r).tangentSheaf k))) := hT
  rw [isUnobstructedInProjectiveSpace_iff]
  let eConorm : (Scheme.Modules.pullback (i ≫ α.hom)).obj (i ≫ α.hom).ker.sheaf ≅
      (Scheme.Modules.pullback i).obj i.ker.sheaf :=
    (Scheme.Modules.pullbackComp i α.hom).symm.app (i ≫ α.hom).ker.sheaf ≪≫
      (Scheme.Modules.pullback i).mapIso (pullbackKerSheafCompIso i α)
  let eNorm : (i ≫ α.hom).normalSheaf ≅ i.normalSheaf :=
    { hom := (MonoidalClosed.pre eConorm.inv).app (𝟙_ X.Modules)
      inv := (MonoidalClosed.pre eConorm.hom).app (𝟙_ X.Modules)
      hom_inv_id := by
        change (MonoidalClosed.pre eConorm.inv).app (𝟙_ X.Modules) ≫
            (MonoidalClosed.pre eConorm.hom).app (𝟙_ X.Modules) = 𝟙 _
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
          MonoidalClosed.pre_id, NatTrans.id_app]
      inv_hom_id := by
        change (MonoidalClosed.pre eConorm.hom).app (𝟙_ X.Modules) ≫
            (MonoidalClosed.pre eConorm.inv).app (𝟙_ X.Modules) = 𝟙 _
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id,
          MonoidalClosed.pre_id, NatTrans.id_app] }
  let eTang : (Scheme.Modules.pullback (i ≫ α.hom)).obj ((projectiveSpace k r).tangentSheaf k) ≅
      (Scheme.Modules.pullback i).obj ((projectiveSpace k r).tangentSheaf k) :=
    (Scheme.Modules.pullbackComp i α.hom).symm.app ((projectiveSpace k r).tangentSheaf k) ≪≫
      (Scheme.Modules.pullback i).mapIso (pullbackTangentSheafIsoOfIso k α)
  refine ⟨?_, ?_⟩
  · have hbij := ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.cohomologyFunctor X 1).mapIso eNorm).hom)
    exact hbij.1.subsingleton
  · have hbij := ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.cohomologyFunctor X 1).mapIso eTang).hom)
    exact hbij.1.subsingleton

end ProjectiveSpaceAut

/-! ### Section 3: Finiteness of Singular Locus and Hyperplane Complements -/

section FinitenessLoci

variable (k : Type u) [Field k]

/-- On a prestable curve `X` over `Spec k`, the singular locus `(X.singularLocus k).support` is
finite. -/
theorem finite_support_singularLocus (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [hP : PrestableFamily (X ↘ Spec (.of k))] :
    ((X.singularLocus k).support : Set X).Finite := by
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k)) :=
    hP.atWorstNodalOfRelativeDimensionOne
  have hAffine : AffineAtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k)) :=
    (atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec _ (Iso.refl _)).mp hnodal
  let Z := (X.singularLocus k).subscheme
  let g : Z ⟶ Spec (.of k) := (X.singularLocus k).subschemeι ≫ (X ↘ Spec (.of k))
  let _ : Unramified g := hAffine.unramified_singularLocus
  let _ : LocallyQuasiFinite g := inferInstance
  let _ : QuasiCompact g := inferInstance
  have hcomp : IsCompact (Set.univ : Set Z) := by
    rw [← Set.preimage_univ (f := g)]
    exact QuasiCompact.isCompact_preimage (f := g) Set.univ isOpen_univ isCompact_univ
  have hsub_fin : (Set.univ : Set Z).Finite := by
    by_cases hne : Nonempty Z
    · obtain ⟨z₀⟩ := hne
      have hpre : g ⁻¹' {g z₀} = Set.univ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact Subsingleton.elim (g z) (g z₀)
      have hdisc : _root_.IsDiscrete (Set.univ : Set Z) :=
        hpre ▸ g.isDiscrete_preimage_singleton (g z₀)
      exact hcomp.finite hdisc
    · have hempty : (Set.univ : Set Z) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z _ => hne ⟨z⟩
      rw [hempty]
      exact Set.finite_empty
  rw [← Scheme.IdealSheafData.range_subschemeι]
  simpa using hsub_fin.image (X.singularLocus k).subschemeι

/-- On a prestable curve `X` over `Spec k`, the complement of the nonvanishing locus of a global
section `s` of an invertible sheaf `L` that avoids the generic point of every irreducible component
of `X` is finite. -/
theorem finite_compl_nonvanishingLocus_of_avoids_genericPoints
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [hP : PrestableFamily (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (hav : ∀ C (hC : C ∈ irreducibleComponents X),
      hC.1.genericPoint ∈ L.obj.nonvanishingLocus s) :
    ((L.obj.nonvanishingLocus s : Set X)ᶜ).Finite := by
  let _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have hdim : topologicalKrullDim X ≤ 1 :=
    ((familyOfCurves_iff_of_field (X ↘ Spec (.of k))).mp
      (PrestableFamily.familyOfCurves (X ↘ Spec (.of k)))).2
  set Z : Set X := (L.obj.nonvanishingLocus s : Set X)ᶜ
  have hZ_closed : IsClosed Z := (L.obj.nonvanishingLocus s).isOpen.isClosed_compl
  have hZ_eq : Z = ⋃ D ∈ irreducibleComponents Z, Subtype.val '' D := by
    ext x
    constructor
    · intro hx
      exact Set.mem_biUnion (irreducibleComponent_mem_irreducibleComponents (⟨x, hx⟩ : Z))
        ⟨⟨x, hx⟩, mem_irreducibleComponent, rfl⟩
    · rintro ⟨_, ⟨D, rfl⟩, _, ⟨_, rfl⟩, ⟨y, _, rfl⟩⟩
      exact y.2
  rw [hZ_eq]
  refine (NoetherianSpace.finite_irreducibleComponents (α := Z)).biUnion fun D hD => ?_
  have hD_irred : IsIrreducible (Subtype.val '' D : Set X) :=
    hD.1.image Subtype.val continuous_subtype_val.continuousOn
  have hD_closed : IsClosed (Subtype.val '' D : Set X) :=
    hZ_closed.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_mem_irreducibleComponents D hD)
  obtain ⟨C, hC_mem, hDC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hD_irred
  have hC_irred : IsIrreducible C := hC_mem.1
  have hC_closed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC_mem
  let ηC := hC_irred.genericPoint
  let ηD := hD_irred.genericPoint
  have hηC_gp : IsGenericPoint ηC C := hC_irred.isGenericPoint_genericPoint hC_closed
  have hηD_gp : IsGenericPoint ηD (Subtype.val '' D) :=
    hD_irred.isGenericPoint_genericPoint hD_closed
  have hηD_mem : ηD ∈ Subtype.val '' D := hηD_gp.mem
  have hηD_Z : ηD ∈ Z := by
    obtain ⟨y, _, hy⟩ := hηD_mem
    exact hy ▸ y.2
  have hne : ηD ≠ ηC := fun heq => hηD_Z (heq ▸ hav C hC_mem)
  have hspec_CD : ηC ⤳ ηD := hηC_gp.specializes (hDC hηD_mem)
  have hlt_DC : ηD < ηC := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hspec_CD) fun hge =>
    hne (Inseparable.eq (inseparable_iff_specializes_and.mpr
      ⟨Scheme.le_iff_specializes.mp hge, hspec_CD⟩))
  suffices hsing : (Subtype.val '' D : Set X) ⊆ {ηD} from (Set.finite_singleton ηD).subset hsing
  intro z hz
  have hspec_Dz : ηD ⤳ z := hηD_gp.specializes hz
  by_contra hzne
  have hlt_zD : z < ηD := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hspec_Dz) fun hge =>
    hzne (Inseparable.eq (inseparable_iff_specializes_and.mpr
      ⟨Scheme.le_iff_specializes.mp hge, hspec_Dz⟩))
  have hcoheight : (2 : ℕ∞) ≤ Order.coheight z := by
    let p : LTSeries X :=
      { length := 2
        toFun := ![z, ηD, ηC]
        step := fun i => by
          fin_cases i
          · exact hlt_zD
          · exact hlt_DC }
    rw [Order.coheight_eq_iSup_head_eq z]
    exact le_iSup₂ (f := fun (q : LTSeries X) (_ : q.head = z) => (q.length : ℕ∞)) p rfl
  have hdim_ge : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
    exact (WithBot.coe_le_coe.mpr hcoheight).trans
      (le_iSup (fun x : X => (Order.coheight x : WithBot ℕ∞)) z)
  have h21 : (2 : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) := hdim_ge.trans hdim
  exact absurd h21 (by decide)

end FinitenessLoci

end PaperLib.AlgebraicGeometry.Moduli
