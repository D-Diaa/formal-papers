/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Normal
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic

import Mathlib.Tactic.Ring

/-!
# General Linear Coordinate Hopf Algebras and Borel / Parabolic Quotients

This module connects the localized general linear coordinate Hopf algebra
(`TauCeti.GeneralLinear.CoordinateRing`, `TauCeti.GeneralLinear.coordinateRingMap`,
`TauCeti.GeneralLinear.comul`), the standard Borel upper-triangular quotient
(`TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal`,
`TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra`), and the dynamic weight-parabolic
Levi and unipotent decompositions (`TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicHopfIdeal`,
`TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal`,
`TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicCoordinateIso`,
`TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicGroupSchemeIso`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Algebra.GLHopfParabolicInterop.borelFromCoordRing`: canonical `R`-algebra homomorphism
  from the localized general linear coordinate ring `O(GL_n)` onto the standard upper-triangular
  Borel coordinate Hopf algebra `O(B_n)`.

## Main results

* `PaperLib.Algebra.GLHopfParabolicInterop.borelFromCoordRing_surjective`,
  `PaperLib.Algebra.GLHopfParabolicInterop.borelQuotient_X_eq_zero_of_lt`: surjectivity of
  `O(GL_n) → O(B_n)` and vanishing of strictly subdiagonal matrix coordinates.
* `PaperLib.Algebra.GLHopfParabolicInterop.borelQuotient_comul_compat`,
  `PaperLib.Algebra.GLHopfParabolicInterop.borelQuotient_counit_compat`,
  `PaperLib.Algebra.GLHopfParabolicInterop.borelQuotient_antipode_compat`: compatibility of the
  Borel quotient with the localized `GL_n` comultiplication, counit, and antipode.
* `PaperLib.Algebra.GLHopfParabolicInterop.borelQuotient_comul_X_upper`,
  `PaperLib.Algebra.GLHopfParabolicInterop.isGroupLikeElem_borelQuotient_diag`: upper-triangular
  collapse of matrix-entry comultiplication in `O(B_n)` and group-likeness of diagonal entries.
* `PaperLib.Algebra.GLHopfParabolicInterop.parabolicLevi_hopfIdeal_exact`,
  `PaperLib.Algebra.GLHopfParabolicInterop.parabolicLevi_hopfIdeal_kerOfSurjective`,
  `PaperLib.Algebra.GLHopfParabolicInterop.parabolicLevi_coordinateIso_compat`,
  `PaperLib.Algebra.GLHopfParabolicInterop.parabolicUnipotent_hopfIdeal_exact`: exactness of the
  relative Levi and unipotent Hopf ideals inside the weight-parabolic coordinate Hopf algebra
  `O(P(w))`.
* `PaperLib.Algebra.GLHopfParabolicInterop.parabolicLevi_sup_unipotent_eq_augmentation`:
  scheme-level disjointness `L(w) ∩ U(w) = 1` inside `P(w)`, expressed as
  `I_{L ⊂ P}(w) ⊔ I_{U ⊂ P}(w) = I_{P(w)}`.
* `PaperLib.Algebra.GLHopfParabolicInterop.borelRestriction_weightParabolic_le`,
  `PaperLib.Algebra.GLHopfParabolicInterop.dynamicLevi_groupScheme_borelRestriction`,
  `PaperLib.Algebra.GLHopfParabolicInterop.weightLeviToParabolic_comp_borelInclusion`,
  `PaperLib.Algebra.GLHopfParabolicInterop.borel_inclusion_weightParabolic`: canonical closed
  immersions from `B_n` into Borel-compatible weight parabolics `P(w)` and restriction of dynamic
  Levi quotients to `B_n`.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes* (1979), Springer, Ch. 2, §§2.1--2.4; Ch.
  9, §9.1, doi:10.1007/978-1-4612-6217-6, ISBN 978-0-387-90421-4.
* J. C. Jantzen, *Representations of Algebraic Groups* (2003), American Mathematical Society, Part
  I, Ch. 1--2, ISBN 978-0-8218-3527-2.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field* (2017),
  Cambridge University Press, Ch. 4, Prop. 4.1; Ch. 12--13, doi:10.1017/9781316711736, ISBN
  978-1-107-16748-3.

## Tags

general linear group, Hopf algebra, Borel subgroup, parabolic subgroup, Levi decomposition,
unipotent radical, Hopf ideal
-/

public section

open CategoryTheory

namespace PaperLib.Algebra.GLHopfParabolicInterop

/-! ### 1. Borel Quotient Compatibility from `CoordinateRing` -/

section BorelCompatibility

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Canonical `R`-algebra homomorphism from `CoordinateRing R n` onto
`UpperTriangular.coordinateHopfAlgebra R n`. -/
noncomputable def borelFromCoordRing :
    TauCeti.GeneralLinear.CoordinateRing R n →ₐ[R]
      TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R n :=
  (TauCeti.GeneralLinear.UpperTriangular.coordinateMap R n).hom.toAlgHom.comp
    (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R n).toAlgHom

/-- Definitional unfolding of `borelFromCoordRing`. -/
theorem borelFromCoordRing_def :
    borelFromCoordRing R n =
      (TauCeti.GeneralLinear.UpperTriangular.coordinateMap R n).hom.toAlgHom.comp
        (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R n).toAlgHom := by rfl

variable {R n}

/-- Evaluation of `borelFromCoordRing` on an element `x : CoordinateRing R n`. -/
theorem borelFromCoordRing_apply (x : TauCeti.GeneralLinear.CoordinateRing R n) :
    borelFromCoordRing R n x =
      (TauCeti.GeneralLinear.UpperTriangular.coordinateMap R n).hom
        (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R n x) := by rfl

/-- Surjectivity of `borelFromCoordRing`. -/
theorem borelFromCoordRing_surjective :
    Function.Surjective (borelFromCoordRing R n) := by
  have h1 : Function.Surjective
      (TauCeti.GeneralLinear.UpperTriangular.coordinateMap R n).hom := by
    rw [TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def]
    exact CommHopfAlgCat.mkQuotient_surjective _ _
  exact h1.comp (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R n).surjective

/-- Strictly subdiagonal matrix coordinates vanish in `UpperTriangular.coordinateHopfAlgebra`. -/
@[simp]
theorem borelQuotient_X_eq_zero_of_lt {i j : Fin n} (hji : j < i) :
    borelFromCoordRing R n
        (TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (i, j))) = 0 := by
  rw [borelFromCoordRing_apply]
  exact TauCeti.GeneralLinear.weightParabolicCoordinateMap_X R
    (TauCeti.GeneralLinear.UpperTriangular.weights n)
    ((TauCeti.GeneralLinear.UpperTriangular.weights_lt_weights_iff n i j).mpr hji)

variable (R n)

/-- **Borel quotient comultiplication compatibility**: passing from `CoordinateRing R n` into
`UpperTriangular.coordinateHopfAlgebra R n` intertwines `TauCeti.GeneralLinear.comul R n` with
the Hopf comultiplication on `O(B_n)`. -/
theorem borelQuotient_comul_compat (x : TauCeti.GeneralLinear.CoordinateRing R n) :
    Coalgebra.comul (R := R)
        (A := TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R n)
        (borelFromCoordRing R n x) =
      Algebra.TensorProduct.map (borelFromCoordRing R n) (borelFromCoordRing R n)
        (TauCeti.GeneralLinear.comul R n x) := by
  rw [borelFromCoordRing_apply,
    ← CoalgHomClass.map_comp_comul_apply
      (TauCeti.GeneralLinear.UpperTriangular.coordinateMap R n).hom,
    TauCeti.GeneralLinear.coordinateHopfAlgebra_comul_apply,
    borelFromCoordRing_def, Algebra.TensorProduct.map_comp]
  rfl

/-- Compatibility of the Borel quotient with the localized counit `TauCeti.GeneralLinear.counit`. -/
@[simp]
theorem borelQuotient_counit_compat (x : TauCeti.GeneralLinear.CoordinateRing R n) :
    Coalgebra.counit (R := R)
        (A := TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R n)
        (borelFromCoordRing R n x) =
      TauCeti.GeneralLinear.counit R n x := by
  rw [borelFromCoordRing_apply,
    CoalgHomClass.counit_comp_apply
      (TauCeti.GeneralLinear.UpperTriangular.coordinateMap R n).hom,
    TauCeti.GeneralLinear.coordinateHopfAlgebra_counit_apply]

/-- Compatibility of the Borel quotient with `TauCeti.GeneralLinear.antipode`. -/
@[simp]
theorem borelQuotient_antipode_compat (x : TauCeti.GeneralLinear.CoordinateRing R n) :
    HopfAlgebra.antipode R
        (A := TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R n)
        (borelFromCoordRing R n x) =
      borelFromCoordRing R n (TauCeti.GeneralLinear.antipode R n x) := by
  rw [borelFromCoordRing_apply,
    ← BialgHomClass.map_antipode
      (TauCeti.GeneralLinear.UpperTriangular.coordinateMap R n).hom,
    TauCeti.GeneralLinear.coordinateHopfAlgebra_antipode_apply,
    borelFromCoordRing_apply]

variable {R n}

/-- In `O(B_n)`, comultiplication of `X_{ij}` collapses to the upper-triangular interval
`i ≤ k ≤ j`. -/
theorem borelQuotient_comul_X_upper (i j : Fin n) :
    Coalgebra.comul (R := R)
        (A := TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R n)
        (borelFromCoordRing R n
          (TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (i, j)))) =
      ∑ k ∈ Finset.Icc i j,
        borelFromCoordRing R n
            (TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (i, k))) ⊗ₜ[R]
          borelFromCoordRing R n
            (TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (k, j))) := by
  rw [borelQuotient_comul_compat, TauCeti.GeneralLinear.comul_X, map_sum]
  simp only [Algebra.TensorProduct.map_tmul]
  refine (Finset.sum_subset (Finset.subset_univ (Finset.Icc i j)) fun k _ hk ↦ ?_).symm
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hki | hjk
  · rw [borelQuotient_X_eq_zero_of_lt hki, TensorProduct.zero_tmul]
  · rw [borelQuotient_X_eq_zero_of_lt hjk, TensorProduct.tmul_zero]

/-- Diagonal coordinate entries `X_{ii}` become group-like elements in `O(B_n)`. -/
theorem isGroupLikeElem_borelQuotient_diag (i : Fin n) :
    IsGroupLikeElem (A := TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R n) R
      (borelFromCoordRing R n
        (TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (i, i)))) := by
  constructor
  · rw [borelQuotient_counit_compat, TauCeti.GeneralLinear.counit_X]
    simp
  · rw [borelQuotient_comul_X_upper, Finset.Icc_self, Finset.sum_singleton]

end BorelCompatibility

/-! ### 2. Parabolic Levi/Unipotent Exactness and Borel Restriction -/

section ParabolicLeviBorel

universe u

variable (R : Type u) [CommRing R]

private theorem quotientMapOfLe_exact_of_comapOfSurjective {N : ℕ} (w : Fin N → ℤ)
    (I : TauCeti.HopfIdeal R (TauCeti.GeneralLinear.coordinateHopfAlgebra R N))
    (J : TauCeti.HopfIdeal R (TauCeti.GeneralLinear.weightParabolicCoordinateHopfAlgebra R w))
    (hle : TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal R w ≤ I)
    (hcomap : J.comapOfSurjective (TauCeti.GeneralLinear.weightParabolicCoordinateMap R w).hom
      (TauCeti.GeneralLinear.weightParabolicCoordinateMap_surjective R w) = I) :
    Function.Surjective
        (CommHopfAlgCat.quotientMapOfLe
          (TauCeti.GeneralLinear.coordinateHopfAlgebra R N) hle).hom ∧
      RingHom.ker
          (CommHopfAlgCat.quotientMapOfLe
            (TauCeti.GeneralLinear.coordinateHopfAlgebra R N) hle).hom.toAlgHom.toRingHom =
        J.toIdeal := by
  refine ⟨CommHopfAlgCat.quotientMapOfLe_surjective _ hle, ?_⟩
  have hker := CommHopfAlgCat.kerOfSurjective_quotientMapOfLe
    (TauCeti.GeneralLinear.coordinateHopfAlgebra R N) hle
  have hq_eq :
      (TauCeti.GeneralLinear.weightParabolicCoordinateMap R w).hom =
        Bialgebra.Quotient.mkBialgHom
          (TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal R w).toIdeal := by
    rw [TauCeti.GeneralLinear.weightParabolicCoordinateMap_def, CommHopfAlgCat.hom_mkQuotient]
  have hmap :
      I.map (Bialgebra.Quotient.mkBialgHom
          (TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal R w).toIdeal) = J := by
    rw [← hq_eq, ← hcomap]
    exact TauCeti.HopfIdeal.map_comapOfSurjective J
      (TauCeti.GeneralLinear.weightParabolicCoordinateMap R w).hom
      (TauCeti.GeneralLinear.weightParabolicCoordinateMap_surjective R w)
  rw [hmap] at hker
  have hkerIdeal := congrArg TauCeti.HopfIdeal.toIdeal hker
  rw [TauCeti.HopfIdeal.kerOfSurjective_toIdeal] at hkerIdeal
  exact hkerIdeal

private def counitShiftSubalgebra {H K : Type u} [CommRing H] [CommRing K]
    [HopfAlgebra R H] [HopfAlgebra R K] (q : H →ₐc[R] K) (J : TauCeti.HopfIdeal R K) :
    Subalgebra R H where
  carrier := {x | q (x - algebraMap R H (Coalgebra.counit (R := R) x)) ∈ J}
  mul_mem' {a b} ha hb := by
    have ha' : q (a - algebraMap R H (Coalgebra.counit (R := R) a)) ∈ J.toIdeal :=
      TauCeti.HopfIdeal.mem_toIdeal.mp ha
    have hb' : q (b - algebraMap R H (Coalgebra.counit (R := R) b)) ∈ J.toIdeal :=
      TauCeti.HopfIdeal.mem_toIdeal.mp hb
    have hc : a * b - algebraMap R H (Coalgebra.counit (R := R) (a * b)) =
        a * (b - algebraMap R H (Coalgebra.counit (R := R) b)) +
          algebraMap R H (Coalgebra.counit (R := R) b) *
            (a - algebraMap R H (Coalgebra.counit (R := R) a)) := by
      simp only [_root_.Bialgebra.counit_mul, map_mul]
      ring
    change q (a * b - algebraMap R H (Coalgebra.counit (R := R) (a * b))) ∈ J
    rw [hc, map_add, map_mul, map_mul, ← TauCeti.HopfIdeal.mem_toIdeal]
    exact J.toIdeal.add_mem (J.toIdeal.mul_mem_left _ hb') (J.toIdeal.mul_mem_left _ ha')
  one_mem' := by
    change q (1 - algebraMap R H (Coalgebra.counit (R := R) 1)) ∈ J
    simp only [_root_.Bialgebra.counit_one, map_one, sub_self, map_zero]
    rw [← TauCeti.HopfIdeal.mem_toIdeal]
    exact J.toIdeal.zero_mem
  add_mem' {a b} ha hb := by
    have ha' : q (a - algebraMap R H (Coalgebra.counit (R := R) a)) ∈ J.toIdeal :=
      TauCeti.HopfIdeal.mem_toIdeal.mp ha
    have hb' : q (b - algebraMap R H (Coalgebra.counit (R := R) b)) ∈ J.toIdeal :=
      TauCeti.HopfIdeal.mem_toIdeal.mp hb
    have hc : a + b - algebraMap R H (Coalgebra.counit (R := R) (a + b)) =
        (a - algebraMap R H (Coalgebra.counit (R := R) a)) +
          (b - algebraMap R H (Coalgebra.counit (R := R) b)) := by
      simp only [map_add]
      ring
    change q (a + b - algebraMap R H (Coalgebra.counit (R := R) (a + b))) ∈ J
    rw [hc, map_add, ← TauCeti.HopfIdeal.mem_toIdeal]
    exact J.toIdeal.add_mem ha' hb'
  zero_mem' := by
    change q (0 - algebraMap R H (Coalgebra.counit (R := R) 0)) ∈ J
    simp only [map_zero, sub_self]
    rw [← TauCeti.HopfIdeal.mem_toIdeal]
    exact J.toIdeal.zero_mem
  algebraMap_mem' r := by
    change q (algebraMap R H r - algebraMap R H (Coalgebra.counit (R := R)
      (algebraMap R H r))) ∈ J
    simp only [_root_.Bialgebra.counit_algebraMap, sub_self, map_zero]
    rw [← TauCeti.HopfIdeal.mem_toIdeal]
    exact J.toIdeal.zero_mem

private theorem counitShiftSubalgebra_antipode_mem {H K : Type u} [CommRing H] [CommRing K]
    [HopfAlgebra R H] [HopfAlgebra R K] (q : H →ₐc[R] K) (J : TauCeti.HopfIdeal R K)
    {x : H} (hx : x ∈ counitShiftSubalgebra R q J) :
    HopfAlgebra.antipode R x ∈ counitShiftSubalgebra R q J := by
  change q (HopfAlgebra.antipode R x -
    algebraMap R H (Coalgebra.counit (R := R) (HopfAlgebra.antipode R x))) ∈ J
  have hcomm : q (HopfAlgebra.antipode R x -
      algebraMap R H (Coalgebra.counit (R := R) (HopfAlgebra.antipode R x))) =
      HopfAlgebra.antipode R
        (q (x - algebraMap R H (Coalgebra.counit (R := R) x))) := by
    simp only [map_sub, BialgHomClass.map_antipode, HopfAlgebra.counit_antipode,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, HopfAlgebra.antipode_one]
  rw [hcomm]
  exact J.antipode_mem hx

/-- **Parabolic-to-Levi Hopf-ideal exactness**: for every integer weight `w : Fin N → ℤ`, the
coordinate map `O(P(w)) ⟶ O(L(w))` is surjective and its ring kernel equals the underlying ideal
of `weightLeviInParabolicHopfIdeal R w`. -/
theorem parabolicLevi_hopfIdeal_exact {N : ℕ} (w : Fin N → ℤ) :
    Function.Surjective (TauCeti.GeneralLinear.Dynamic.weightLeviToParabolicCoordinateMap R w).hom ∧
      RingHom.ker
          (TauCeti.GeneralLinear.Dynamic.weightLeviToParabolicCoordinateMap
            R w).hom.toAlgHom.toRingHom =
        (TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicHopfIdeal R w).toIdeal := by
  rw [TauCeti.GeneralLinear.Dynamic.weightLeviToParabolicCoordinateMap_def]
  exact quotientMapOfLe_exact_of_comapOfSurjective R w _ _
    (TauCeti.GeneralLinear.Dynamic.weightParabolicDefiningHopfIdeal_le_weightLevi R w)
    (TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicHopfIdeal_comapOfSurjective R w)

/-- Hopf-ideal kernel identification for `weightLeviToParabolicCoordinateMap`. -/
theorem parabolicLevi_hopfIdeal_kerOfSurjective {N : ℕ} (w : Fin N → ℤ) :
    TauCeti.HopfIdeal.kerOfSurjective
        (TauCeti.GeneralLinear.Dynamic.weightLeviToParabolicCoordinateMap R w).hom
        (parabolicLevi_hopfIdeal_exact R w).1 =
      TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicHopfIdeal R w := by
  apply TauCeti.HopfIdeal.ext
  intro x
  rw [TauCeti.HopfIdeal.mem_kerOfSurjective, ← TauCeti.HopfIdeal.mem_toIdeal,
    ← (parabolicLevi_hopfIdeal_exact R w).2, RingHom.mem_ker]
  rfl

/-- Compatibility between `weightLeviToParabolicCoordinateMap` and
`weightLeviInParabolicCoordinateIso`. -/
theorem parabolicLevi_coordinateIso_compat {N : ℕ} (w : Fin N → ℤ) :
    TauCeti.GeneralLinear.Dynamic.weightLeviToParabolicCoordinateMap R w ≫
        (TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicCoordinateIso R w).hom =
      CommHopfAlgCat.mkQuotient
        (TauCeti.GeneralLinear.weightParabolicCoordinateHopfAlgebra R w)
        (TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicHopfIdeal R w) := by
  apply CommHopfAlgCat.mkQuotient_hom_ext
  have hle := TauCeti.GeneralLinear.Dynamic.weightParabolicDefiningHopfIdeal_le_weightLevi R w
  have hiso :=
    TauCeti.GeneralLinear.Dynamic.mkQuotient_weightLevi_comp_weightLeviInParabolicCoordinateIso_hom
      R w
  calc
    CommHopfAlgCat.mkQuotient (TauCeti.GeneralLinear.coordinateHopfAlgebra R N)
          (TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal R w) ≫
        (TauCeti.GeneralLinear.Dynamic.weightLeviToParabolicCoordinateMap R w ≫
          (TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicCoordinateIso R w).hom) =
        (CommHopfAlgCat.mkQuotient (TauCeti.GeneralLinear.coordinateHopfAlgebra R N)
            (TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal R w) ≫
          CommHopfAlgCat.quotientMapOfLe
            (TauCeti.GeneralLinear.coordinateHopfAlgebra R N) hle) ≫
          (TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicCoordinateIso R w).hom := by
      rw [TauCeti.GeneralLinear.Dynamic.weightLeviToParabolicCoordinateMap_def, Category.assoc]
    _ = CommHopfAlgCat.mkQuotient (TauCeti.GeneralLinear.coordinateHopfAlgebra R N)
            (TauCeti.GeneralLinear.weightLeviDefiningHopfIdeal R w) ≫
          (TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicCoordinateIso R w).hom := by
      rw [CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe]
    _ = TauCeti.GeneralLinear.weightParabolicCoordinateMap R w ≫
          CommHopfAlgCat.mkQuotient
            (TauCeti.GeneralLinear.weightParabolicCoordinateHopfAlgebra R w)
            (TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicHopfIdeal R w) := hiso
    _ = CommHopfAlgCat.mkQuotient (TauCeti.GeneralLinear.coordinateHopfAlgebra R N)
            (TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal R w) ≫
          CommHopfAlgCat.mkQuotient
            (TauCeti.GeneralLinear.weightParabolicCoordinateHopfAlgebra R w)
            (TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicHopfIdeal R w) := by
      rw [TauCeti.GeneralLinear.weightParabolicCoordinateMap_def]

/-- Exactness of the relative unipotent quotient inside the weight parabolic `O(P(w))`. -/
theorem parabolicUnipotent_hopfIdeal_exact {N : ℕ} (w : Fin N → ℤ) :
    Function.Surjective
        (CommHopfAlgCat.quotientMapOfLe
          (TauCeti.GeneralLinear.coordinateHopfAlgebra R N)
          (TauCeti.GeneralLinear.Dynamic.weightParabolicDefiningHopfIdeal_le_weightUnipotent R
            w)).hom ∧
      RingHom.ker
          (CommHopfAlgCat.quotientMapOfLe
            (TauCeti.GeneralLinear.coordinateHopfAlgebra R N)
            (TauCeti.GeneralLinear.Dynamic.weightParabolicDefiningHopfIdeal_le_weightUnipotent R
              w)).hom.toAlgHom.toRingHom =
        (TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal R w).toIdeal :=
  quotientMapOfLe_exact_of_comapOfSurjective R w _ _
    (TauCeti.GeneralLinear.Dynamic.weightParabolicDefiningHopfIdeal_le_weightUnipotent R w)
    (TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal_comapOfSurjective R w)

/-- **Scheme-level intersection `L(w) ∩ U(w) = 1` inside `P(w)`**: the join of the relative
weight-Levi and weight-unipotent Hopf ideals equals the augmentation Hopf ideal of `O(P(w))`. -/
theorem parabolicLevi_sup_unipotent_eq_augmentation {N : ℕ} (w : Fin N → ℤ) :
    TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicHopfIdeal R w ⊔
        TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal R w =
      TauCeti.HopfIdeal.augmentation R
        (TauCeti.GeneralLinear.weightParabolicCoordinateHopfAlgebra R w) := by
  apply le_antisymm
  · exact sup_le (TauCeti.HopfIdeal.le_augmentation R _ _)
      (TauCeti.HopfIdeal.le_augmentation R _ _)
  · let q := (TauCeti.GeneralLinear.weightParabolicCoordinateMap R w).hom
    let J := TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicHopfIdeal R w ⊔
      TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal R w
    let S := counitShiftSubalgebra R q J
    -- Step 1: Every generic matrix coordinate `X_{ij}` lies in `S`, by trichotomy on `w i`, `w j`.
    have hgen : ∀ i j : Fin N,
        TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R N
          (TauCeti.GeneralLinear.coordinateRingMap R N (MvPolynomial.X (i, j))) ∈ S := by
      intro i j
      let x := TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R N
        (TauCeti.GeneralLinear.coordinateRingMap R N (MvPolynomial.X (i, j)))
      change q (x - algebraMap R _ (Coalgebra.counit (R := R) x)) ∈ J
      have hx_counit : Coalgebra.counit (R := R) x = if i = j then 1 else 0 :=
        TauCeti.GeneralLinear.coordinateHopfAlgebra_counit_X R N i j
      rcases lt_trichotomy (w i) (w j) with hij | hij | hij
      · have hne : i ≠ j := fun h ↦ hij.ne (congrArg w h)
        have hqx : q x = 0 := TauCeti.GeneralLinear.weightParabolicCoordinateMap_X R w hij
        simp only [hx_counit, hne, ↓reduceIte, map_zero, sub_zero, hqx]
        rw [← TauCeti.HopfIdeal.mem_toIdeal]
        exact J.toIdeal.zero_mem
      · have hxU : x - algebraMap R _ (Coalgebra.counit (R := R) x) ∈
            TauCeti.GeneralLinear.weightUnipotentDefiningHopfIdeal R w := by
          rw [← TauCeti.HopfIdeal.mem_toIdeal,
            TauCeti.GeneralLinear.weightUnipotentDefiningHopfIdeal_toIdeal]
          refine Ideal.subset_span ?_
          rw [TauCeti.GeneralLinear.mem_weightUnipotentRelationSet_iff]
          refine ⟨i, j, hij.le, ?_⟩
          rw [hx_counit, TauCeti.GeneralLinear.genericMatrix_apply]
          simp only [Matrix.one_apply, apply_ite, map_one, map_zero]
          by_cases h_eq : i = j <;> simp [h_eq, x]
        rw [← TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal_comapOfSurjective
          R w, TauCeti.HopfIdeal.mem_comapOfSurjective] at hxU
        exact TauCeti.HopfIdeal.le_def.mp le_sup_right hxU
      · have hne : i ≠ j := fun h ↦ hij.ne' (congrArg w h)
        have hxL : x ∈ TauCeti.GeneralLinear.weightLeviDefiningHopfIdeal R w := by
          rw [TauCeti.GeneralLinear.weightLeviDefiningHopfIdeal_def]
          refine TauCeti.HopfIdeal.le_def.mp le_sup_right ?_
          rw [← TauCeti.HopfIdeal.mem_toIdeal,
            TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal_toIdeal]
          exact Ideal.subset_span
            (TauCeti.GeneralLinear.X_mem_weightParabolicRelationSet R (-w) (by simpa using hij))
        rw [← TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicHopfIdeal_comapOfSurjective R w,
          TauCeti.HopfIdeal.mem_comapOfSurjective] at hxL
        simp only [hx_counit, hne, ↓reduceIte, map_zero, sub_zero]
        exact TauCeti.HopfIdeal.le_def.mp le_sup_left hxL
    -- Step 2: Since `O(GL_N)` is generated by `X_{ij}` and `S(X_{ij})`, `S = ⊤`.
    have hS_top : S = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← TauCeti.GeneralLinear.adjoin_coordinateHopfAlgebra_X_union_antipode_X R N,
        Algebra.adjoin_le_iff]
      rintro z (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
      · exact hgen i j
      · exact counitShiftSubalgebra_antipode_mem R q J (hgen i j)
    -- Step 3: Lift every element of the augmentation ideal along `q`.
    intro y hy
    rw [TauCeti.HopfIdeal.mem_augmentation] at hy
    obtain ⟨x, rfl⟩ := TauCeti.GeneralLinear.weightParabolicCoordinateMap_surjective R w y
    have hxS : x ∈ S := hS_top.symm ▸ Algebra.mem_top
    have hq_eq : q (x - algebraMap R _ (Coalgebra.counit (R := R) x)) = q x := by
      rw [map_sub, AlgHomClass.commutes, ← CoalgHomClass.counit_comp_apply q x, hy, map_zero,
        sub_zero]
    exact hq_eq ▸ hxS

/-- Containment of defining Hopf ideals whenever `w : Fin n → ℤ` is antitone compatible with
`j < i`. -/
theorem borelRestriction_weightParabolic_le {n : ℕ} (w : Fin n → ℤ)
    (hw : ∀ i j : Fin n, w i < w j → j < i) :
    TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal R w ≤
      TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal R n := by
  change TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal R w ≤
    TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal R
      (TauCeti.GeneralLinear.UpperTriangular.weights n)
  exact TauCeti.GeneralLinear.weightParabolicDefiningHopfIdeal_mono R fun i j h ↦
    (TauCeti.GeneralLinear.UpperTriangular.weights_lt_weights_iff n i j).mpr (hw i j h)

/-- **Dynamic Levi group-scheme restriction to the Borel subgroup**: for
`UpperTriangular.weights n`, the relative Levi quotient spectrum inside `O(B_n)` factors
canonically through `weightLeviToParabolic` and `UpperTriangular.inclusion` to `weightLeviInclusion`
in `GL_n`. -/
theorem dynamicLevi_groupScheme_borelRestriction (n : ℕ) :
    TauCeti.CommHopfAlgCat.quotientSpecι
          (TauCeti.GeneralLinear.weightParabolicCoordinateHopfAlgebra R
            (TauCeti.GeneralLinear.UpperTriangular.weights n))
          (TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicHopfIdeal R
            (TauCeti.GeneralLinear.UpperTriangular.weights n)) ≫
        TauCeti.GeneralLinear.UpperTriangular.inclusion R n =
      (TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicGroupSchemeIso R
            (TauCeti.GeneralLinear.UpperTriangular.weights n)).hom ≫
          TauCeti.GeneralLinear.weightLeviInclusion R
            (TauCeti.GeneralLinear.UpperTriangular.weights n) := by
  have hcomp :=
    TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicGroupSchemeIso_hom_comp_weightLeviToParabolic
      R (TauCeti.GeneralLinear.UpperTriangular.weights n)
  rw [← hcomp, Category.assoc]
  exact congrArg
    ((TauCeti.GeneralLinear.Dynamic.weightLeviInParabolicGroupSchemeIso R _).hom ≫ ·)
    (TauCeti.GeneralLinear.Dynamic.weightLeviToParabolic_comp_inclusion R
      (TauCeti.GeneralLinear.UpperTriangular.weights n))

/-- The dynamic Levi-to-parabolic closed immersion at `UpperTriangular.weights n` composes with
`UpperTriangular.inclusion` to `weightLeviInclusion`. -/
theorem weightLeviToParabolic_comp_borelInclusion (n : ℕ) :
    TauCeti.GeneralLinear.Dynamic.weightLeviToParabolic R
          (TauCeti.GeneralLinear.UpperTriangular.weights n) ≫
        TauCeti.GeneralLinear.UpperTriangular.inclusion R n =
      TauCeti.GeneralLinear.weightLeviInclusion R
        (TauCeti.GeneralLinear.UpperTriangular.weights n) :=
  TauCeti.GeneralLinear.Dynamic.weightLeviToParabolic_comp_inclusion R
    (TauCeti.GeneralLinear.UpperTriangular.weights n)

/-- Every Borel-compatible weight parabolic `P(w)` receives a canonical closed immersion from
`UpperTriangular.groupScheme R n`. -/
theorem borel_inclusion_weightParabolic {n : ℕ} (w : Fin n → ℤ)
    (hw : ∀ i j : Fin n, w i < w j → j < i) :
    TauCeti.CommHopfAlgCat.quotientSpecMapOfLe (TauCeti.GeneralLinear.coordinateHopfAlgebra R n)
          (borelRestriction_weightParabolic_le R w hw) ≫
        TauCeti.GeneralLinear.weightParabolicInclusion R w =
      TauCeti.GeneralLinear.UpperTriangular.inclusion R n := by
  change TauCeti.CommHopfAlgCat.quotientSpecMapOfLe
        (TauCeti.GeneralLinear.coordinateHopfAlgebra R n)
        (borelRestriction_weightParabolic_le R w hw) ≫
      TauCeti.GeneralLinear.weightParabolicInclusion R w =
    TauCeti.GeneralLinear.weightParabolicInclusion R
      (TauCeti.GeneralLinear.UpperTriangular.weights n)
  rw [TauCeti.GeneralLinear.weightParabolicInclusion_def,
    TauCeti.GeneralLinear.weightParabolicInclusion_def, ← Category.assoc,
    TauCeti.CommHopfAlgCat.quotientSpecMapOfLe_comp_quotientSpecι]

end ParabolicLeviBorel

end PaperLib.Algebra.GLHopfParabolicInterop

end
