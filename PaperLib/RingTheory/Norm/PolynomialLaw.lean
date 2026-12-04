/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PolynomialLaw.BaseChange
public import PaperLib.RingTheory.PolynomialLaw.Determinant
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.DividedPowerAlgebra.RobyAlgebra
public import TauCeti.RingTheory.Norm.Projective

import PaperLib.RingTheory.Norm.Projective
import Mathlib.Algebra.Ring.Ext
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Projective Determinant and Norm Polynomial Laws and Roby Algebras

This file lifts `LinearMap.projectiveDet` and `Algebra.projectiveNorm` on finite projective modules
and algebras over an arbitrary commutative ring `R` to multiplicative Roby polynomial laws,
establishes invariance, binary product, base-change, and constant-rank homogeneity criteria,
constructs the universal classifying `R`-algebra homomorphisms out of
`DividedPowerAlgebra.RobyAlgebra`, and exhibits separation and noncommutative witnesses over
`ℚ × ℚ` and `Matrix (Fin 2) (Fin 2) ℤ`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LinearMap.projectiveDetPolynomialLaw`, `PaperLib.Algebra.projectiveNormPolynomialLaw`:
  projective determinant and algebra norm polynomial laws.
* `PaperLib.LinearMap.projectiveDetRobyAlgHom`, `PaperLib.LinearMap.detRobyAlgHom`,
  `PaperLib.Algebra.projectiveNormRobyAlgHom`, `PaperLib.Algebra.normRobyAlgHom`:
  classifying `R`-algebra homomorphisms out of `DividedPowerAlgebra.RobyAlgebra`.

## Main results

* `PaperLib.LinearMap.ground_projectiveDetPolynomialLaw`,
  `PaperLib.LinearMap.isMultiplicative_projectiveDetPolynomialLaw`,
  `PaperLib.LinearMap.projectiveDetPolynomialLaw_eq_detPolynomialLaw`,
  `PaperLib.LinearMap.projectiveDetPolynomialLaw_comp_conj`,
  `PaperLib.LinearMap.isHomogeneousOfDegree_projectiveDetPolynomialLaw_iff`:
  ground map, multiplicativity, free comparison, conjugation invariance, and constant-rank
  homogeneity criterion for `PaperLib.LinearMap.projectiveDetPolynomialLaw`.
* `PaperLib.Algebra.ground_projectiveNormPolynomialLaw`,
  `PaperLib.Algebra.isMultiplicative_projectiveNormPolynomialLaw`,
  `PaperLib.Algebra.projectiveNormPolynomialLaw_eq_normPolynomialLaw`,
  `PaperLib.Algebra.projectiveNormPolynomialLaw_comp_algEquiv`,
  `PaperLib.Algebra.projectiveNormPolynomialLaw_prod`,
  `PaperLib.Algebra.rid_comp_baseChange_projectiveNormPolynomialLaw`,
  `PaperLib.Algebra.isHomogeneousOfDegree_projectiveNormPolynomialLaw_iff`:
  ground map, multiplicativity, free comparison, isomorphism invariance, binary products,
  base-change compatibility, and constant-rank homogeneity criterion for
  `PaperLib.Algebra.projectiveNormPolynomialLaw`.
* `PaperLib.LinearMap.toPolynomialLaw_comp_gamma_projectiveDetRobyAlgHom`,
  `PaperLib.LinearMap.eq_projectiveDetRobyAlgHom_of_comp_gamma`,
  `PaperLib.LinearMap.projectiveDetRobyAlgHom_eq_detRobyAlgHom`,
  `PaperLib.Algebra.toPolynomialLaw_comp_gamma_projectiveNormRobyAlgHom`,
  `PaperLib.Algebra.eq_projectiveNormRobyAlgHom_of_comp_gamma`,
  `PaperLib.Algebra.projectiveNormRobyAlgHom_eq_normRobyAlgHom`:
  universal recovery, uniqueness, and free comparisons for Roby homomorphisms.
* `PaperLib.Algebra.exists_nonHomogeneous_projectiveNormPolynomialLaw_rat_prod`,
  `PaperLib.Algebra.normRobyAlgHom_matrix_fin_two_int_ground_gamma`,
  `PaperLib.Algebra.projectiveNormRobyAlgHom_matrix_fin_two_int_ground_gamma`,
  `PaperLib.Algebra.rankAtStalk_matrix_fin_two_int`:
  non-homogeneous separation witness over `ℚ × ℚ` and noncommutative rank-`4` Roby norm
  witnesses over `ℤ`.

## References

* O. Goldman, *Determinants in projective modules* (1961), Nagoya Mathematical Journal 18, 27--36.
* [N. Roby, *Lois polynômes et lois formelles en théorie des modules*][Roby-1963] (1963), Annales
  scientifiques de l'École Normale Supérieure 80(3), 213--348, Chapitre I,
  doi:10.24033/asens.1124.
* N. Roby, *Lois polynômes multiplicatives universelles* (1980), C. R. Acad. Sci. Paris 290.
* [N. M. Katz and B. Mazur, *Arithmetic moduli of elliptic curves*][katz_mazur] (1985),
  Annals of Mathematics Studies 108, Princeton University Press, 1.8, ISBN 0-691-08349-5,
  doi:10.1515/9781400881710.
* [N. Bourbaki, *Algebra I. Chapters 1--3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  §9, ISBN 3-540-64243-9, Zbl 0904.00001.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tag 0BIF (the norm of a
  finite locally free algebra).

## Tags

polynomial law, projective determinant, algebra norm, Roby algebra, divided power
-/

public section

noncomputable section

universe u

open TensorProduct
open scoped Polynomial

namespace PaperLib

namespace LinearMap

section ProjectiveDetPolynomialLaw

private def splitConjLinearMap {R : Type*} [CommSemiring R] {M F : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid F] [Module R F]
    (π : F →ₗ[R] M) (σ : M →ₗ[R] F) : Module.End R M →ₗ[R] Module.End R F where
  toFun u := σ ∘ₗ u ∘ₗ π
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

private theorem tensorProductEnd_baseChange_splitConjLinearMap {R : Type*} [CommSemiring R]
    {M F : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid F] [Module R F]
    (π : F →ₗ[R] M) (σ : M →ₗ[R] F) {S : Type*} [CommSemiring S] [Algebra R S]
    (w : S ⊗[R] Module.End R M) :
    LinearMap.tensorProductEnd R S F ((splitConjLinearMap π σ).baseChange S w) =
      σ.baseChange S ∘ₗ LinearMap.tensorProductEnd R S M w ∘ₗ π.baseChange S := by
  induction w using TensorProduct.inductionOn with
  | tmul s u => exact TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by simp [splitConjLinearMap]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; ext; simp

private theorem projectiveDet_tensorProductEnd_eq_split_detPolynomialLaw {R : Type u} [CommRing R]
    {M F : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F]
    (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = LinearMap.id)
    (S : Type*) [CommRing S] [Algebra R S] (w : S ⊗[R] Module.End R M) :
    LinearMap.projectiveDet (LinearMap.tensorProductEnd R S M w) ⊗ₜ[R] (1 : R) =
      ((LinearMap.detPolynomialLaw R F).comp
        ((splitConjLinearMap π σ).toPolynomialLaw +
          PolynomialLaw.const R (Module.End R M) (1 - σ ∘ₗ π))).toFun S w := by
  have hS : π.baseChange S ∘ₗ σ.baseChange S = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_id]
  have hid : LinearMap.tensorProductEnd R S F ((1 : S) ⊗ₜ[R] (1 - σ ∘ₗ π)) =
      1 - σ.baseChange S ∘ₗ π.baseChange S := by
    rw [LinearMap.tensorProductEnd_tmul, one_smul, LinearMap.baseChange_sub,
      Module.End.one_eq_id, LinearMap.baseChange_id, LinearMap.baseChange_comp,
      ← Module.End.one_eq_id]
  rw [PolynomialLaw.toFun_comp_apply, PolynomialLaw.toFun_add, Pi.add_apply,
    LinearMap.toPolynomialLaw_toFun, PolynomialLaw.const_toFun, LinearMap.detPolynomialLaw_toFun,
    map_add, tensorProductEnd_baseChange_splitConjLinearMap, hid,
    ← LinearMap.projectiveDet_eq_det_of_comp_eq_id (π.baseChange S) (σ.baseChange S) hS]

private theorem rankAtStalk_eq_of_tensorProductEnd_X_id {R : Type u} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (p : PrimeSpectrum R) {d : ℕ}
    (hval : LinearMap.projectiveDet (M := (Localization.AtPrime p.asIdeal)[X] ⊗[R] M)
        (LinearMap.tensorProductEnd R (Localization.AtPrime p.asIdeal)[X] M
          ((Polynomial.X : (Localization.AtPrime p.asIdeal)[X]) ⊗ₜ[R] LinearMap.id)) ⊗ₜ[R]
      (1 : R) = ((Polynomial.X : (Localization.AtPrime p.asIdeal)[X]) ^ d) ⊗ₜ[R] (1 : R)) :
    Module.rankAtStalk (R := R) M p = d := by
  let L := Localization.AtPrime p.asIdeal
  let S := L[X]
  have : Module.Free L (L ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  let e : S ⊗[L] (L ⊗[R] M) ≃ₗ[S] S ⊗[R] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange R L S S M
  have : Module.Free S (S ⊗[R] M) := Module.Free.of_equiv e
  have hfinS : Module.finrank S (S ⊗[R] M) = Module.rankAtStalk (R := R) M p := by
    rw [← e.finrank_eq, Module.finrank_baseChange,
      ← Module.rankAtStalk_eq_finrank_tensorProduct (M := M) p]
  rw [LinearMap.tensorProductEnd_tmul, LinearMap.baseChange_id, LinearMap.projectiveDet_eq_det,
    LinearMap.det_smul, LinearMap.det_id, mul_one, hfinS] at hval
  have hX := congrArg (TensorProduct.rid R S) hval
  simp only [TensorProduct.rid_tmul, one_smul] at hX
  simpa using congrArg (fun q : S ↦ q.coeff (Module.rankAtStalk (R := R) M p)) hX

variable (R : Type u) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The projective endomorphism determinant polynomial law `Module.End R M →ₚₗ[R] R` on a finite
projective `R`-module `M`, sending `w : S ⊗[R] Module.End R M` at any commutative `R`-algebra `S`
to `LinearMap.projectiveDet (LinearMap.tensorProductEnd R S M w) ⊗ₜ[R] 1`. -/
def projectiveDetPolynomialLaw : Module.End R M →ₚₗ[R] R where
  toFun' S _ _ w :=
    let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
    LinearMap.projectiveDet (LinearMap.tensorProductEnd R S M w) ⊗ₜ[R] (1 : R)
  isCompat' {S} _ _ {S'} _ _ φ := by
    obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
    let hsplit := (LinearMap.detPolynomialLaw R (Fin n → R)).comp
      ((splitConjLinearMap π σ).toPolynomialLaw +
        PolynomialLaw.const R (Module.End R M) (1 - σ ∘ₗ π))
    have hT (T : Type u) [CommSemiring T] [Algebra R T] (w : T ⊗[R] Module.End R M) :
        (let _ : CommRing T := RingHom.commSemiringToCommRing (algebraMap R T)
         LinearMap.projectiveDet (LinearMap.tensorProductEnd R T M w) ⊗ₜ[R] (1 : R)) =
          hsplit.toFun' T w := by
      let _ : CommRing T := RingHom.commSemiringToCommRing (algebraMap R T)
      rw [PolynomialLaw.toFun'_eq_toFun]
      exact projectiveDet_tensorProductEnd_eq_split_detPolynomialLaw π σ h T w
    ext w
    simp only [Function.comp_apply, hT S, hT S', PolynomialLaw.isCompat_apply']

/-- Definitional formula for `(PaperLib.LinearMap.projectiveDetPolynomialLaw R M).toFun'`. -/
theorem projectiveDetPolynomialLaw_def (S : Type u) [inst : CommRing S] [Algebra R S]
    (w : S ⊗[R] Module.End R M) :
    (PaperLib.LinearMap.projectiveDetPolynomialLaw R M).toFun' S w =
      LinearMap.projectiveDet (LinearMap.tensorProductEnd R S M w) ⊗ₜ[R] (1 : R) := by
  have hS : RingHom.commSemiringToCommRing (algebraMap R S) = inst := CommRing.ext rfl rfl
  dsimp only [projectiveDetPolynomialLaw]
  congr!

/-- Component of `PaperLib.LinearMap.projectiveDetPolynomialLaw R M` at a commutative `R`-algebra
`S : Type u`. -/
@[grind =] theorem projectiveDetPolynomialLaw_toFun' (S : Type u) [CommRing S] [Algebra R S]
    (w : S ⊗[R] Module.End R M) :
    (PaperLib.LinearMap.projectiveDetPolynomialLaw R M).toFun' S w =
      LinearMap.projectiveDet (LinearMap.tensorProductEnd R S M w) ⊗ₜ[R] (1 : R) :=
  projectiveDetPolynomialLaw_def R M S w

private theorem projectiveDetPolynomialLaw_eq_split {F : Type*} [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = LinearMap.id) :
    PaperLib.LinearMap.projectiveDetPolynomialLaw R M =
      (LinearMap.detPolynomialLaw R F).comp
        ((splitConjLinearMap π σ).toPolynomialLaw +
          PolynomialLaw.const R (Module.End R M) (1 - σ ∘ₗ π)) := by
  ext S _ _ w
  let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
  rw [projectiveDetPolynomialLaw_toFun', PolynomialLaw.toFun'_eq_toFun]
  exact projectiveDet_tensorProductEnd_eq_split_detPolynomialLaw π σ h S w

/-- Component of `PaperLib.LinearMap.projectiveDetPolynomialLaw R M` at a commutative `R`-algebra
`S` in any universe. -/
@[simp, grind =] theorem projectiveDetPolynomialLaw_toFun (S : Type*) [CommRing S] [Algebra R S]
    (w : S ⊗[R] Module.End R M) :
    (PaperLib.LinearMap.projectiveDetPolynomialLaw R M).toFun S w =
      LinearMap.projectiveDet (LinearMap.tensorProductEnd R S M w) ⊗ₜ[R] (1 : R) := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  rw [projectiveDetPolynomialLaw_eq_split R M π σ h,
    ← projectiveDet_tensorProductEnd_eq_split_detPolynomialLaw π σ h S w]

/-- The ground map of `PaperLib.LinearMap.projectiveDetPolynomialLaw R M` is
`LinearMap.projectiveDet`. -/
@[simp, grind =] theorem ground_projectiveDetPolynomialLaw (u : Module.End R M) :
    (PaperLib.LinearMap.projectiveDetPolynomialLaw R M).ground u = LinearMap.projectiveDet u := by
  rw [PolynomialLaw.ground_apply, projectiveDetPolynomialLaw_toFun',
    LinearMap.tensorProductEnd_tmul, one_smul, LinearMap.projectiveDet_baseChange,
    Algebra.algebraMap_self, RingHom.id_apply, TensorProduct.lid_tmul, smul_eq_mul, mul_one]

/-- `PaperLib.LinearMap.projectiveDetPolynomialLaw R M` is multiplicative. -/
theorem isMultiplicative_projectiveDetPolynomialLaw :
    (PaperLib.LinearMap.projectiveDetPolynomialLaw R M).IsMultiplicative where
  toFun'_one S _ _ := by
    let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
    rw [projectiveDetPolynomialLaw_toFun', map_one, Module.End.one_eq_id,
      LinearMap.projectiveDet_id, Algebra.TensorProduct.one_def]
  toFun'_mul {S} _ _ x y := by
    let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
    rw [projectiveDetPolynomialLaw_toFun', projectiveDetPolynomialLaw_toFun',
      projectiveDetPolynomialLaw_toFun', map_mul, map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one]

variable {R M} in
/-- Conjugation invariance of `PaperLib.LinearMap.projectiveDetPolynomialLaw` across
`e : M ≃ₗ[R] N`. -/
theorem projectiveDetPolynomialLaw_comp_conj {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] (e : M ≃ₗ[R] N) :
    (PaperLib.LinearMap.projectiveDetPolynomialLaw R N).comp e.conj.toLinearMap.toPolynomialLaw =
      PaperLib.LinearMap.projectiveDetPolynomialLaw R M := by
  ext S _ _ w
  let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
  rw [PolynomialLaw.comp_toFun', Function.comp_apply, LinearMap.toPolynomialLaw_toFun',
    projectiveDetPolynomialLaw_toFun', projectiveDetPolynomialLaw_toFun']
  have hconj : LinearMap.tensorProductEnd R S N (e.conj.toLinearMap.baseChange S w) =
      ((e.baseChange R S M N : S ⊗[R] M →ₗ[S] S ⊗[R] N) ∘ₗ LinearMap.tensorProductEnd R S M w ∘ₗ
        ((e.baseChange R S M N).symm : S ⊗[R] N →ₗ[S] S ⊗[R] M)) := by
    induction w using TensorProduct.inductionOn with
    | tmul s u => exact TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; ext; simp
  rw [hconj, LinearMap.projectiveDet_conj]

variable {R M} in
/-- Constant-rank homogeneity equivalence for `PaperLib.LinearMap.projectiveDetPolynomialLaw`:
homogeneity of degree `d` holds iff `Module.rankAtStalk M p = d` for all `p : PrimeSpectrum R`. -/
theorem isHomogeneousOfDegree_projectiveDetPolynomialLaw_iff {d : ℕ} :
    (PaperLib.LinearMap.projectiveDetPolynomialLaw R M).IsHomogeneousOfDegree d ↔
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d := by
  refine ⟨fun hhom p ↦ rankAtStalk_eq_of_tensorProductEnd_X_id p ?_, fun hd ↦ ?_⟩
  · let S := (Localization.AtPrime p.asIdeal)[X]
    have h := hhom.toFun_smul (Polynomial.X : S) ((1 : S) ⊗ₜ[R] (LinearMap.id : Module.End R M))
    rw [PaperLib.LinearMap.projectiveDetPolynomialLaw_toFun,
      PaperLib.LinearMap.projectiveDetPolynomialLaw_toFun, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, LinearMap.tensorProductEnd_tmul (1 : S), one_smul, LinearMap.baseChange_id,
      LinearMap.projectiveDet_id, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
    exact h
  · rw [PolynomialLaw.isHomogeneousOfDegree_iff]
    intro S _ _ s w
    let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
    have hdS : ∀ q : PrimeSpectrum S, Module.rankAtStalk (R := S) (S ⊗[R] M) q = d := fun q ↦ by
      rw [Module.rankAtStalk_baseChange, hd]
    rw [PaperLib.LinearMap.projectiveDetPolynomialLaw_toFun',
      PaperLib.LinearMap.projectiveDetPolynomialLaw_toFun', map_smul,
      LinearMap.projectiveDet_smul hdS, TensorProduct.smul_tmul', smul_eq_mul]

end ProjectiveDetPolynomialLaw

section FreeDetPolynomialLaw

/-- On a finite free `R`-module `M`, `PaperLib.LinearMap.projectiveDetPolynomialLaw` equals
`LinearMap.detPolynomialLaw`. -/
theorem projectiveDetPolynomialLaw_eq_detPolynomialLaw (R : Type u) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] :
    PaperLib.LinearMap.projectiveDetPolynomialLaw R M = LinearMap.detPolynomialLaw R M := by
  ext S _ _ w
  let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
  rw [projectiveDetPolynomialLaw_toFun', LinearMap.detPolynomialLaw_toFun',
    LinearMap.projectiveDet_eq_det]

end FreeDetPolynomialLaw

section RobyAlgHom

variable {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The projective determinant Roby homomorphism classifying
`PaperLib.LinearMap.projectiveDetPolynomialLaw R M` when `M` has constant stalk rank `d`. -/
def projectiveDetRobyAlgHom [Module.Finite R M] [Module.Projective R M] {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d) :
    DividedPowerAlgebra.RobyAlgebra R (Module.End R M) d →ₐ[R] R :=
  (DividedPowerAlgebra.RobyAlgebra.algHomEquiv R (Module.End R M) d R).symm
    ⟨PaperLib.LinearMap.projectiveDetPolynomialLaw R M,
      PaperLib.LinearMap.isHomogeneousOfDegree_projectiveDetPolynomialLaw_iff.mpr hd,
      PaperLib.LinearMap.isMultiplicative_projectiveDetPolynomialLaw R M⟩

/-- Definitional characterization of `PaperLib.LinearMap.projectiveDetRobyAlgHom`. -/
theorem projectiveDetRobyAlgHom_def [Module.Finite R M] [Module.Projective R M] {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d) :
    PaperLib.LinearMap.projectiveDetRobyAlgHom hd =
      (DividedPowerAlgebra.RobyAlgebra.algHomEquiv R (Module.End R M) d R).symm
        ⟨PaperLib.LinearMap.projectiveDetPolynomialLaw R M,
          PaperLib.LinearMap.isHomogeneousOfDegree_projectiveDetPolynomialLaw_iff.mpr hd,
          PaperLib.LinearMap.isMultiplicative_projectiveDetPolynomialLaw R M⟩ := (rfl)

/-- Universal polynomial-law recovery for `PaperLib.LinearMap.projectiveDetRobyAlgHom`. -/
@[simp, grind =] theorem toPolynomialLaw_comp_gamma_projectiveDetRobyAlgHom [Module.Finite R M]
    [Module.Projective R M] {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d) :
    (PaperLib.LinearMap.projectiveDetRobyAlgHom hd).toLinearMap.toPolynomialLaw.comp
        (DividedPowerAlgebra.RobyAlgebra.gamma R (Module.End R M) d) =
      PaperLib.LinearMap.projectiveDetPolynomialLaw R M := by
  rw [projectiveDetRobyAlgHom_def]
  simpa only [DividedPowerAlgebra.RobyAlgebra.coe_algHomEquiv_apply] using
    congrArg Subtype.val ((DividedPowerAlgebra.RobyAlgebra.algHomEquiv R _ d R).apply_symm_apply _)

/-- Divided-power evaluation for `PaperLib.LinearMap.projectiveDetRobyAlgHom` on `γ_d(f)`. -/
@[simp, grind =]
theorem projectiveDetRobyAlgHom_ground_gamma [Module.Finite R M] [Module.Projective R M] {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d) (f : Module.End R M) :
    PaperLib.LinearMap.projectiveDetRobyAlgHom hd
        ((DividedPowerAlgebra.RobyAlgebra.gamma R (Module.End R M) d).ground f) =
      LinearMap.projectiveDet f := by
  rw [projectiveDetRobyAlgHom_def,
    DividedPowerAlgebra.RobyAlgebra.algHomEquiv_symm_apply_ground_gamma,
    PaperLib.LinearMap.ground_projectiveDetPolynomialLaw]

/-- Uniqueness of `PaperLib.LinearMap.projectiveDetRobyAlgHom` via universal composition with
`gamma`. -/
theorem eq_projectiveDetRobyAlgHom_of_comp_gamma [Module.Finite R M] [Module.Projective R M]
    {d : ℕ} (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d)
    {φ : DividedPowerAlgebra.RobyAlgebra R (Module.End R M) d →ₐ[R] R}
    (hφ : φ.toLinearMap.toPolynomialLaw.comp
        (DividedPowerAlgebra.RobyAlgebra.gamma R (Module.End R M) d) =
      PaperLib.LinearMap.projectiveDetPolynomialLaw R M) :
    φ = PaperLib.LinearMap.projectiveDetRobyAlgHom hd :=
  DividedPowerAlgebra.RobyAlgebra.algHom_ext
    (hφ.trans (toPolynomialLaw_comp_gamma_projectiveDetRobyAlgHom hd).symm)

variable (R M) in
/-- The free determinant Roby homomorphism classifying `LinearMap.detPolynomialLaw R M` on a finite
free `R`-module `M`. -/
def detRobyAlgHom [Module.Free R M] [Module.Finite R M] :
    DividedPowerAlgebra.RobyAlgebra R (Module.End R M) (Module.finrank R M) →ₐ[R] R :=
  (DividedPowerAlgebra.RobyAlgebra.algHomEquiv R (Module.End R M) (Module.finrank R M) R).symm
    ⟨LinearMap.detPolynomialLaw R M, LinearMap.isHomogeneousOfDegree_detPolynomialLaw R M,
      LinearMap.isMultiplicative_detPolynomialLaw R M⟩

variable (R M) in
/-- Definitional characterization of `PaperLib.LinearMap.detRobyAlgHom`. -/
theorem detRobyAlgHom_def [Module.Free R M] [Module.Finite R M] :
    PaperLib.LinearMap.detRobyAlgHom R M =
      (DividedPowerAlgebra.RobyAlgebra.algHomEquiv R (Module.End R M) (Module.finrank R M) R).symm
        ⟨LinearMap.detPolynomialLaw R M, LinearMap.isHomogeneousOfDegree_detPolynomialLaw R M,
          LinearMap.isMultiplicative_detPolynomialLaw R M⟩ := (rfl)

variable (R M) in
/-- Universal polynomial-law recovery for `PaperLib.LinearMap.detRobyAlgHom`. -/
@[simp, grind =]
theorem toPolynomialLaw_comp_gamma_detRobyAlgHom [Module.Free R M] [Module.Finite R M] :
    (PaperLib.LinearMap.detRobyAlgHom R M).toLinearMap.toPolynomialLaw.comp
        (DividedPowerAlgebra.RobyAlgebra.gamma R (Module.End R M) (Module.finrank R M)) =
      LinearMap.detPolynomialLaw R M := by
  rw [detRobyAlgHom_def]
  simpa only [DividedPowerAlgebra.RobyAlgebra.coe_algHomEquiv_apply] using
    congrArg Subtype.val ((DividedPowerAlgebra.RobyAlgebra.algHomEquiv R _ _ R).apply_symm_apply _)

/-- Divided-power evaluation for `PaperLib.LinearMap.detRobyAlgHom` on `γ_{finrank R M}(f)`. -/
@[simp, grind =]
theorem detRobyAlgHom_ground_gamma [Module.Free R M] [Module.Finite R M] (f : Module.End R M) :
    PaperLib.LinearMap.detRobyAlgHom R M
        ((DividedPowerAlgebra.RobyAlgebra.gamma R (Module.End R M)
          (Module.finrank R M)).ground f) =
      LinearMap.det f := by
  rw [detRobyAlgHom_def, DividedPowerAlgebra.RobyAlgebra.algHomEquiv_symm_apply_ground_gamma,
    LinearMap.ground_detPolynomialLaw]

/-- On a finite free `R`-module `M`, `PaperLib.LinearMap.projectiveDetRobyAlgHom` agrees with
`PaperLib.LinearMap.detRobyAlgHom`. -/
theorem projectiveDetRobyAlgHom_eq_detRobyAlgHom [Module.Free R M] [Module.Finite R M]
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = Module.finrank R M) :
    PaperLib.LinearMap.projectiveDetRobyAlgHom hd = PaperLib.LinearMap.detRobyAlgHom R M :=
  (eq_projectiveDetRobyAlgHom_of_comp_gamma hd
    ((toPolynomialLaw_comp_gamma_detRobyAlgHom R M).trans
      (projectiveDetPolynomialLaw_eq_detPolynomialLaw R M).symm)).symm

end RobyAlgHom

end LinearMap

namespace Algebra

section ProjectiveNormPolynomialLaw

variable (R : Type u) [CommRing R] (A : Type*) [Ring A] [Algebra R A]
  [Module.Finite R A] [Module.Projective R A]

/-- The projective algebra norm polynomial law `A →ₚₗ[R] R` on a finite projective `R`-algebra `A`,
composing `PaperLib.LinearMap.projectiveDetPolynomialLaw R A` with `Algebra.lmul R A`. -/
def projectiveNormPolynomialLaw : A →ₚₗ[R] R :=
  (LinearMap.projectiveDetPolynomialLaw R A).comp (Algebra.lmul R A).toLinearMap.toPolynomialLaw

/-- Definitional characterization of `PaperLib.Algebra.projectiveNormPolynomialLaw`. -/
theorem projectiveNormPolynomialLaw_def :
    PaperLib.Algebra.projectiveNormPolynomialLaw R A =
      (LinearMap.projectiveDetPolynomialLaw R A).comp
        (Algebra.lmul R A).toLinearMap.toPolynomialLaw := (rfl)

/-- Component of `PaperLib.Algebra.projectiveNormPolynomialLaw R A` at a commutative `R`-algebra `S`
in any universe. -/
@[simp, grind =]
theorem projectiveNormPolynomialLaw_toFun (S : Type*) [CommRing S] [Algebra R S] (z : S ⊗[R] A) :
    (PaperLib.Algebra.projectiveNormPolynomialLaw R A).toFun S z =
      Algebra.projectiveNorm S z ⊗ₜ[R] (1 : R) := by
  rw [projectiveNormPolynomialLaw_def, PolynomialLaw.toFun_comp_apply,
    LinearMap.toPolynomialLaw_toFun, LinearMap.projectiveDetPolynomialLaw_toFun,
    Algebra.tensorProductEnd_baseChange_lmul, ← Algebra.projectiveNorm_apply]

/-- Same-universe component `toFun'` of `PaperLib.Algebra.projectiveNormPolynomialLaw R A` at a
commutative `R`-algebra `S`. -/
@[grind =] theorem projectiveNormPolynomialLaw_toFun' (S : Type u) [CommRing S] [Algebra R S]
    (z : S ⊗[R] A) : (PaperLib.Algebra.projectiveNormPolynomialLaw R A).toFun' S z =
      Algebra.projectiveNorm S z ⊗ₜ[R] (1 : R) := by
  rw [PolynomialLaw.toFun'_eq_toFun, projectiveNormPolynomialLaw_toFun]

/-- The ground map of `PaperLib.Algebra.projectiveNormPolynomialLaw R A` is
`⇑(Algebra.projectiveNorm R)`. -/
@[simp, grind =] theorem ground_projectiveNormPolynomialLaw :
    (PaperLib.Algebra.projectiveNormPolynomialLaw R A).ground = ⇑(Algebra.projectiveNorm R) := by
  ext a
  rw [projectiveNormPolynomialLaw_def, PolynomialLaw.ground_comp_apply,
    LinearMap.ground_toPolynomialLaw, LinearMap.ground_projectiveDetPolynomialLaw,
    AlgHom.toLinearMap_apply, ← Algebra.projectiveNorm_apply]

/-- Pointwise evaluation of the ground map of `PaperLib.Algebra.projectiveNormPolynomialLaw R A`. -/
@[grind =] theorem ground_projectiveNormPolynomialLaw_apply (a : A) :
    (PaperLib.Algebra.projectiveNormPolynomialLaw R A).ground a = Algebra.projectiveNorm R a :=
  congrFun (ground_projectiveNormPolynomialLaw R A) a

/-- `PaperLib.Algebra.projectiveNormPolynomialLaw R A` is multiplicative. -/
theorem isMultiplicative_projectiveNormPolynomialLaw :
    (PaperLib.Algebra.projectiveNormPolynomialLaw R A).IsMultiplicative :=
  (LinearMap.isMultiplicative_projectiveDetPolynomialLaw R A).comp
    (Algebra.lmul R A).isMultiplicative_toPolynomialLaw

variable {R A} in
/-- Invariance of `PaperLib.Algebra.projectiveNormPolynomialLaw` across an `R`-algebra isomorphism
`φ : A ≃ₐ[R] B` of finite projective `R`-algebras. -/
theorem projectiveNormPolynomialLaw_comp_algEquiv {B : Type*} [Ring B] [Algebra R B]
    [Module.Finite R B] [Module.Projective R B] (φ : A ≃ₐ[R] B) :
    (PaperLib.Algebra.projectiveNormPolynomialLaw R B).comp φ.toLinearMap.toPolynomialLaw =
      PaperLib.Algebra.projectiveNormPolynomialLaw R A := by
  ext S _ _ z
  let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
  rw [PolynomialLaw.comp_toFun', Function.comp_apply, LinearMap.toPolynomialLaw_toFun',
    projectiveNormPolynomialLaw_toFun', projectiveNormPolynomialLaw_toFun']
  let eS : S ⊗[R] A ≃ₐ[S] S ⊗[R] B :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) φ
  have hz : φ.toLinearMap.baseChange S z = eS z := by
    induction z using TensorProduct.inductionOn with
    | tmul s a => simp [eS]
    | add x y hx hy => simp [hx, hy]
  rw [hz, Algebra.projectiveNorm_eq_of_algEquiv eS]

/-- Binary product decomposition of `PaperLib.Algebra.projectiveNormPolynomialLaw` in
`A × B →ₚₗ[R] R`. -/
theorem projectiveNormPolynomialLaw_prod (B : Type*) [Ring B] [Algebra R B]
    [Module.Finite R B] [Module.Projective R B] :
    PaperLib.Algebra.projectiveNormPolynomialLaw R (A × B) =
      (PaperLib.Algebra.projectiveNormPolynomialLaw R A).comp
          (LinearMap.fst R A B).toPolynomialLaw *
        (PaperLib.Algebra.projectiveNormPolynomialLaw R B).comp
          (LinearMap.snd R A B).toPolynomialLaw := by
  ext S _ _ z
  let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
  rw [projectiveNormPolynomialLaw_toFun', PolynomialLaw.toFun'_mul,
    PolynomialLaw.comp_toFun', PolynomialLaw.comp_toFun', Function.comp_apply, Function.comp_apply,
    LinearMap.toPolynomialLaw_toFun', LinearMap.toPolynomialLaw_toFun',
    projectiveNormPolynomialLaw_toFun', projectiveNormPolynomialLaw_toFun',
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  let e : S ⊗[R] (A × B) ≃ₐ[S] (S ⊗[R] A) × (S ⊗[R] B) :=
    Algebra.TensorProduct.prodRight R S S A B
  have he (w : S ⊗[R] (A × B)) :
      e w = ((LinearMap.fst R A B).baseChange S w, (LinearMap.snd R A B).baseChange S w) := by
    induction w using TensorProduct.inductionOn with
    | tmul s ab => simp [e, Algebra.TensorProduct.prodRight_tmul]
    | add x y hx hy => simp_all
  rw [← Algebra.projectiveNorm_eq_of_algEquiv e z, he z, Algebra.projectiveNorm_prod_apply]

private theorem rid_comp_baseChange_projectiveNormPolynomialLaw_aux
    {C : Type*} [CommRing C] [Algebra R C]
    {T : Type*} [CommRing T] [Algebra R T] [Algebra C T] [IsScalarTower R C T]
    (z : T ⊗[C] (C ⊗[R] A)) :
    ((TensorProduct.AlgebraTensorModule.rid R C C).toLinearMap.toPolynomialLaw.comp
        ((PaperLib.Algebra.projectiveNormPolynomialLaw R A).baseChange C)).toFun T z =
      (PaperLib.Algebra.projectiveNormPolynomialLaw C (C ⊗[R] A)).toFun T z := by
  rw [PolynomialLaw.toFun_comp_apply, LinearMap.toPolynomialLaw_toFun,
    PolynomialLaw.baseChange_toFun, projectiveNormPolynomialLaw_toFun,
    projectiveNormPolynomialLaw_toFun]
  let eA : T ⊗[C] (C ⊗[R] A) ≃ₐ[T] T ⊗[R] A :=
    TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R C A T
  have heA : eA z = TensorProduct.AlgebraTensorModule.cancelBaseChange R C T T A z := by
    induction z using TensorProduct.inductionOn with
    | tmul t y =>
      induction y using TensorProduct.inductionOn with
      | tmul c a => simp [eA]
      | add y₁ y₂ hy₁ hy₂ => simp [tmul_add, hy₁, hy₂]
    | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  rw [← heA, Algebra.projectiveNorm_eq_of_algEquiv eA z]
  simp [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]

/-- Scalar-extension compatibility of `PaperLib.Algebra.projectiveNormPolynomialLaw` along any
commutative `R`-algebra `C`. -/
theorem rid_comp_baseChange_projectiveNormPolynomialLaw (C : Type*) [CommRing C] [Algebra R C] :
    (TensorProduct.AlgebraTensorModule.rid R C C).toLinearMap.toPolynomialLaw.comp
        ((PaperLib.Algebra.projectiveNormPolynomialLaw R A).baseChange C) =
      PaperLib.Algebra.projectiveNormPolynomialLaw C (C ⊗[R] A) := by
  ext T _ _ z
  rw [PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun'_eq_toFun]
  let algRT : Algebra R T := RingHom.toAlgebra ((algebraMap C T).comp (algebraMap R C))
  have hST : @IsScalarTower R C T _ Algebra.toSMul algRT.toSMul :=
    @IsScalarTower.of_algebraMap_eq' R C T _ _ _ _ _ algRT rfl
  exact @rid_comp_baseChange_projectiveNormPolynomialLaw_aux R _ A _ _ _ _ C _ _
    T (RingHom.commSemiringToCommRing (algebraMap C T)) algRT _ hST z

variable {R A} in
/-- Constant-rank homogeneity equivalence for `PaperLib.Algebra.projectiveNormPolynomialLaw`:
homogeneity of degree `d` holds iff `Module.rankAtStalk A p = d` for all `p : PrimeSpectrum R`. -/
theorem isHomogeneousOfDegree_projectiveNormPolynomialLaw_iff {d : ℕ} :
    (PaperLib.Algebra.projectiveNormPolynomialLaw R A).IsHomogeneousOfDegree d ↔
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) A p = d := by
  refine ⟨fun hhom p ↦ LinearMap.rankAtStalk_eq_of_tensorProductEnd_X_id p ?_, fun hd ↦ ?_⟩
  · let S := (Localization.AtPrime p.asIdeal)[X]
    have h := hhom.toFun_smul (Polynomial.X : S) ((1 : S) ⊗ₜ[R] (1 : A))
    have hlmul : Algebra.lmul S (S ⊗[R] A) ((Polynomial.X : S) ⊗ₜ[R] (1 : A)) =
        LinearMap.tensorProductEnd R S A ((Polynomial.X : S) ⊗ₜ[R] LinearMap.id) := by
      ext z
      simp [TensorProduct.smul_tmul']
    rw [PaperLib.Algebra.projectiveNormPolynomialLaw_toFun,
      PaperLib.Algebra.projectiveNormPolynomialLaw_toFun, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, ← Algebra.TensorProduct.one_def, map_one, Algebra.projectiveNorm_apply, hlmul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
    exact h
  · rw [PaperLib.Algebra.projectiveNormPolynomialLaw_def]
    simpa only [one_mul] using
      ((LinearMap.isHomogeneousOfDegree_projectiveDetPolynomialLaw_iff.mpr hd).comp
        (Algebra.lmul R A).toLinearMap.isHomogeneousOfDegree_toPolynomialLaw)

end ProjectiveNormPolynomialLaw

section FreeNormPolynomialLaw

/-- On a finite free `R`-algebra `A`, `PaperLib.Algebra.projectiveNormPolynomialLaw` equals
`Algebra.normPolynomialLaw`. -/
theorem projectiveNormPolynomialLaw_eq_normPolynomialLaw (R : Type u) [CommRing R] (A : Type*)
    [Ring A] [Algebra R A] [Module.Free R A] [Module.Finite R A] :
    PaperLib.Algebra.projectiveNormPolynomialLaw R A = Algebra.normPolynomialLaw R A := by
  rw [projectiveNormPolynomialLaw_def, Algebra.normPolynomialLaw_def,
    LinearMap.projectiveDetPolynomialLaw_eq_detPolynomialLaw]

end FreeNormPolynomialLaw

section RobyAlgHom

variable {R : Type u} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- The projective norm Roby homomorphism classifying
`PaperLib.Algebra.projectiveNormPolynomialLaw R A` when `A` has constant stalk rank `d`. -/
def projectiveNormRobyAlgHom [Module.Finite R A] [Module.Projective R A] {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) A p = d) :
    DividedPowerAlgebra.RobyAlgebra R A d →ₐ[R] R :=
  (DividedPowerAlgebra.RobyAlgebra.algHomEquiv R A d R).symm
    ⟨PaperLib.Algebra.projectiveNormPolynomialLaw R A,
      PaperLib.Algebra.isHomogeneousOfDegree_projectiveNormPolynomialLaw_iff.mpr hd,
      PaperLib.Algebra.isMultiplicative_projectiveNormPolynomialLaw R A⟩

/-- Definitional unfolding of `PaperLib.Algebra.projectiveNormRobyAlgHom`. -/
theorem projectiveNormRobyAlgHom_def [Module.Finite R A] [Module.Projective R A] {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) A p = d) :
    PaperLib.Algebra.projectiveNormRobyAlgHom hd =
      (DividedPowerAlgebra.RobyAlgebra.algHomEquiv R A d R).symm
        ⟨PaperLib.Algebra.projectiveNormPolynomialLaw R A,
          PaperLib.Algebra.isHomogeneousOfDegree_projectiveNormPolynomialLaw_iff.mpr hd,
          PaperLib.Algebra.isMultiplicative_projectiveNormPolynomialLaw R A⟩ := (rfl)

/-- Universal polynomial-law recovery for `PaperLib.Algebra.projectiveNormRobyAlgHom`. -/
@[simp, grind =] theorem toPolynomialLaw_comp_gamma_projectiveNormRobyAlgHom [Module.Finite R A]
    [Module.Projective R A] {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) A p = d) :
    (PaperLib.Algebra.projectiveNormRobyAlgHom hd).toLinearMap.toPolynomialLaw.comp
        (DividedPowerAlgebra.RobyAlgebra.gamma R A d) =
      PaperLib.Algebra.projectiveNormPolynomialLaw R A := by
  rw [projectiveNormRobyAlgHom_def]
  simpa only [DividedPowerAlgebra.RobyAlgebra.coe_algHomEquiv_apply] using
    congrArg Subtype.val ((DividedPowerAlgebra.RobyAlgebra.algHomEquiv R A d R).apply_symm_apply _)

/-- Divided-power evaluation for `PaperLib.Algebra.projectiveNormRobyAlgHom` on `γ_d(a)`. -/
@[simp, grind =]
theorem projectiveNormRobyAlgHom_ground_gamma [Module.Finite R A] [Module.Projective R A] {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) A p = d) (a : A) :
    PaperLib.Algebra.projectiveNormRobyAlgHom hd
        ((DividedPowerAlgebra.RobyAlgebra.gamma R A d).ground a) =
      Algebra.projectiveNorm R a := by
  rw [projectiveNormRobyAlgHom_def,
    DividedPowerAlgebra.RobyAlgebra.algHomEquiv_symm_apply_ground_gamma,
    PaperLib.Algebra.ground_projectiveNormPolynomialLaw]

/-- Uniqueness of `PaperLib.Algebra.projectiveNormRobyAlgHom` via universal composition with
`gamma`. -/
theorem eq_projectiveNormRobyAlgHom_of_comp_gamma [Module.Finite R A] [Module.Projective R A]
    {d : ℕ} (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) A p = d)
    {φ : DividedPowerAlgebra.RobyAlgebra R A d →ₐ[R] R}
    (hφ : φ.toLinearMap.toPolynomialLaw.comp (DividedPowerAlgebra.RobyAlgebra.gamma R A d) =
      PaperLib.Algebra.projectiveNormPolynomialLaw R A) :
    φ = PaperLib.Algebra.projectiveNormRobyAlgHom hd :=
  DividedPowerAlgebra.RobyAlgebra.algHom_ext
    (hφ.trans (toPolynomialLaw_comp_gamma_projectiveNormRobyAlgHom hd).symm)

variable (R A) in
/-- The free norm Roby homomorphism classifying `Algebra.normPolynomialLaw R A` on a finite free
`R`-algebra `A`. -/
def normRobyAlgHom [Module.Free R A] [Module.Finite R A] :
    DividedPowerAlgebra.RobyAlgebra R A (Module.finrank R A) →ₐ[R] R :=
  (DividedPowerAlgebra.RobyAlgebra.algHomEquiv R A (Module.finrank R A) R).symm
    ⟨Algebra.normPolynomialLaw R A, Algebra.isHomogeneousOfDegree_normPolynomialLaw R A,
      Algebra.isMultiplicative_normPolynomialLaw R A⟩

variable (R A) in
/-- Definitional unfolding of `PaperLib.Algebra.normRobyAlgHom`. -/
theorem normRobyAlgHom_def [Module.Free R A] [Module.Finite R A] :
    PaperLib.Algebra.normRobyAlgHom R A =
      (DividedPowerAlgebra.RobyAlgebra.algHomEquiv R A (Module.finrank R A) R).symm
        ⟨Algebra.normPolynomialLaw R A, Algebra.isHomogeneousOfDegree_normPolynomialLaw R A,
          Algebra.isMultiplicative_normPolynomialLaw R A⟩ := (rfl)

variable (R A) in
/-- Universal polynomial-law recovery for `PaperLib.Algebra.normRobyAlgHom`. -/
@[simp, grind =]
theorem toPolynomialLaw_comp_gamma_normRobyAlgHom [Module.Free R A] [Module.Finite R A] :
    (PaperLib.Algebra.normRobyAlgHom R A).toLinearMap.toPolynomialLaw.comp
        (DividedPowerAlgebra.RobyAlgebra.gamma R A (Module.finrank R A)) =
      Algebra.normPolynomialLaw R A := by
  rw [normRobyAlgHom_def]
  simpa only [DividedPowerAlgebra.RobyAlgebra.coe_algHomEquiv_apply] using
    congrArg Subtype.val ((DividedPowerAlgebra.RobyAlgebra.algHomEquiv R A _ R).apply_symm_apply _)

/-- Divided-power evaluation for `PaperLib.Algebra.normRobyAlgHom` on `γ_{finrank R A}(a)`. -/
@[simp, grind =] theorem normRobyAlgHom_ground_gamma [Module.Free R A] [Module.Finite R A] (a : A) :
    PaperLib.Algebra.normRobyAlgHom R A
        ((DividedPowerAlgebra.RobyAlgebra.gamma R A (Module.finrank R A)).ground a) =
      Algebra.norm R a := by
  rw [normRobyAlgHom_def, DividedPowerAlgebra.RobyAlgebra.algHomEquiv_symm_apply_ground_gamma,
    Algebra.ground_normPolynomialLaw]

/-- On a finite free `R`-algebra `A`, `PaperLib.Algebra.projectiveNormRobyAlgHom` agrees with
`PaperLib.Algebra.normRobyAlgHom`. -/
theorem projectiveNormRobyAlgHom_eq_normRobyAlgHom [Module.Free R A] [Module.Finite R A]
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) A p = Module.finrank R A) :
    PaperLib.Algebra.projectiveNormRobyAlgHom hd = PaperLib.Algebra.normRobyAlgHom R A :=
  (eq_projectiveNormRobyAlgHom_of_comp_gamma hd
    ((toPolynomialLaw_comp_gamma_normRobyAlgHom R A).trans
      (projectiveNormPolynomialLaw_eq_normPolynomialLaw R A).symm)).symm

end RobyAlgHom

section ProdFirstProjectionWitness

variable {K : Type u} [CommRing K] [Nontrivial K]

/-- Over `R = K × K` and `A = K` via `RingHom.fst K K`,
`PaperLib.Algebra.projectiveNormPolynomialLaw` is not homogeneous of degree `d` for any
`d : ℕ`. -/
theorem not_isHomogeneousOfDegree_projectiveNormPolynomialLaw_of_fst
    [Algebra (K × K) K] [Module.Finite (K × K) K] [Module.Projective (K × K) K]
    (halg : algebraMap (K × K) K = RingHom.fst K K) (d : ℕ) :
    ¬ (PaperLib.Algebra.projectiveNormPolynomialLaw (K × K) K).IsHomogeneousOfDegree d := by
  intro hhom
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h := hhom.ground_smul ((0 : K), (1 : K)) (1 : K)
    have h0 : (((0 : K), (1 : K)) • (1 : K)) = 0 := by
      rw [_root_.Algebra.smul_def, halg, RingHom.coe_fst, zero_mul]
    rw [h0, pow_zero, one_smul, ground_projectiveNormPolynomialLaw_apply,
      ground_projectiveNormPolynomialLaw_apply,
      PaperLib.Algebra.projectiveNorm_of_algebraMap_eq_fst halg,
      PaperLib.Algebra.projectiveNorm_of_algebraMap_eq_fst halg] at h
    exact zero_ne_one (congrArg Prod.fst h)
  · have h := hhom.ground_zero_of_ne_zero hd.ne'
    rw [ground_projectiveNormPolynomialLaw_apply,
      PaperLib.Algebra.projectiveNorm_of_algebraMap_eq_fst halg] at h
    exact one_ne_zero (congrArg Prod.snd h)

/-- Over `R = K × K` and `A = K` endowed with `RingHom.fst K K`, the degree-`0` homogeneous
component of `PaperLib.Algebra.projectiveNormPolynomialLaw (K × K) K` is nonzero. -/
theorem homogeneousComponent_zero_projectiveNormPolynomialLaw_ne_zero_of_fst
    [Algebra (K × K) K] [Module.Finite (K × K) K] [Module.Projective (K × K) K]
    (halg : algebraMap (K × K) K = RingHom.fst K K) :
    (PaperLib.Algebra.projectiveNormPolynomialLaw (K × K) K).homogeneousComponent 0 ≠ 0 := by
  intro h0
  have hg := congrArg (fun f : K →ₚₗ[K × K] K × K ↦ f.ground 0) h0
  rw [PolynomialLaw.ground_homogeneousComponent_zero, PolynomialLaw.ground_zero, Pi.zero_apply,
    ground_projectiveNormPolynomialLaw_apply,
    PaperLib.Algebra.projectiveNorm_of_algebraMap_eq_fst halg] at hg
  exact one_ne_zero (congrArg Prod.snd hg)

/-- Over `R = K × K` and `A = K` endowed with `RingHom.fst K K`, the degree-`1` homogeneous
component of `PaperLib.Algebra.projectiveNormPolynomialLaw (K × K) K` is nonzero. -/
theorem homogeneousComponent_one_projectiveNormPolynomialLaw_ne_zero_of_fst
    [Algebra (K × K) K] [Module.Finite (K × K) K] [Module.Projective (K × K) K]
    (halg : algebraMap (K × K) K = RingHom.fst K K) :
    (PaperLib.Algebra.projectiveNormPolynomialLaw (K × K) K).homogeneousComponent 1 ≠ 0 := by
  intro h1
  -- Step 1: realize the projective norm via a splitting of `K` into `K × K` to bound degree ≤ 1.
  let π : (K × K) →ₗ[K × K] K := (_root_.Algebra.ofId (K × K) K).toLinearMap
  let σ : K →ₗ[K × K] (K × K) :=
    { toFun := fun x ↦ (x, 0)
      map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm
      map_smul' := fun r _ ↦ Prod.ext (by rw [_root_.Algebra.smul_def, halg]; rfl)
        (mul_zero r.2).symm }
  have hπσ : π ∘ₗ σ = LinearMap.id := LinearMap.ext fun x ↦ by simp [π, σ, halg]
  let f := PaperLib.Algebra.projectiveNormPolynomialLaw (K × K) K
  have hdeg1 : f.HasDegreeLe 1 := by
    have hf : f =
        ((_root_.LinearMap.detPolynomialLaw (K × K) (K × K)).comp
          ((LinearMap.splitConjLinearMap π σ).toPolynomialLaw +
            PolynomialLaw.const (K × K) (Module.End (K × K) K) (1 - σ ∘ₗ π))).comp
          (_root_.Algebra.lmul (K × K) K).toLinearMap.toPolynomialLaw := by
      change PaperLib.Algebra.projectiveNormPolynomialLaw (K × K) K = _
      rw [PaperLib.Algebra.projectiveNormPolynomialLaw_def,
        LinearMap.projectiveDetPolynomialLaw_eq_split (K × K) K π σ hπσ]
    have hdet1 : (_root_.LinearMap.detPolynomialLaw (K × K) (K × K)).HasDegreeLe 1 :=
      (Module.finrank_self (K × K) ▸
        _root_.LinearMap.isHomogeneousOfDegree_detPolynomialLaw (K × K) (K × K)).hasDegreeLe le_rfl
    have haff1 : ((LinearMap.splitConjLinearMap π σ).toPolynomialLaw +
        PolynomialLaw.const (K × K) (Module.End (K × K) K) (1 - σ ∘ₗ π)).HasDegreeLe 1 :=
      ((LinearMap.splitConjLinearMap π σ).isHomogeneousOfDegree_toPolynomialLaw.hasDegreeLe
        le_rfl).add ((PolynomialLaw.isHomogeneousOfDegree_const _).hasDegreeLe (Nat.zero_le 1))
    rw [hf]
    simpa using (hdet1.comp haff1).comp
      ((_root_.Algebra.lmul (K × K) K).toLinearMap.isHomogeneousOfDegree_toPolynomialLaw.hasDegreeLe
        le_rfl)
  -- Step 2: deduce degree-0 homogeneity when degree-1 vanishes, contradicting non-homogeneity.
  have hsum := hdeg1.sum_range_homogeneousComponent
  rw [Finset.sum_range_succ, Finset.sum_range_one, h1, add_zero] at hsum
  have hhom0 : f.IsHomogeneousOfDegree 0 :=
    hsum ▸ PolynomialLaw.isHomogeneousOfDegree_homogeneousComponent 0 f
  exact not_isHomogeneousOfDegree_projectiveNormPolynomialLaw_of_fst halg 0 hhom0

/-- Closed separation witness on `R = ℚ × ℚ` and `A = ℚ` via `(RingHom.fst ℚ ℚ).toAlgebra`:
`PaperLib.Algebra.projectiveNormPolynomialLaw` is multiplicative, non-homogeneous in every degree,
and has nonzero degree-`0` and degree-`1` homogeneous components. -/
theorem exists_nonHomogeneous_projectiveNormPolynomialLaw_rat_prod :
    let alg : Algebra (ℚ × ℚ) ℚ := (RingHom.fst ℚ ℚ).toAlgebra
    ∃ (hfin : @Module.Finite (ℚ × ℚ) ℚ _ _ alg.toModule)
      (hproj : @Module.Projective (ℚ × ℚ) _ ℚ _ alg.toModule),
      let f := @PaperLib.Algebra.projectiveNormPolynomialLaw (ℚ × ℚ) _ ℚ _ alg hfin hproj
      f.IsMultiplicative ∧ (∀ d : ℕ, ¬ f.IsHomogeneousOfDegree d) ∧
        f.homogeneousComponent 0 ≠ 0 ∧ f.homogeneousComponent 1 ≠ 0 := by
  let alg : Algebra (ℚ × ℚ) ℚ := (RingHom.fst ℚ ℚ).toAlgebra
  have hfin : @Module.Finite (ℚ × ℚ) ℚ _ _ alg.toModule :=
    @PaperLib.Algebra.finite_of_algebraMap_eq_fst ℚ _ alg rfl
  have hproj : @Module.Projective (ℚ × ℚ) _ ℚ _ alg.toModule :=
    @PaperLib.Algebra.projective_of_algebraMap_eq_fst ℚ _ alg rfl
  exact ⟨hfin, hproj,
    @PaperLib.Algebra.isMultiplicative_projectiveNormPolynomialLaw (ℚ × ℚ) _ ℚ _ alg hfin hproj,
    @PaperLib.Algebra.not_isHomogeneousOfDegree_projectiveNormPolynomialLaw_of_fst
      ℚ _ _ alg hfin hproj rfl,
    @PaperLib.Algebra.homogeneousComponent_zero_projectiveNormPolynomialLaw_ne_zero_of_fst
      ℚ _ _ alg hfin hproj rfl,
    @PaperLib.Algebra.homogeneousComponent_one_projectiveNormPolynomialLaw_ne_zero_of_fst
      ℚ _ _ alg hfin hproj rfl⟩

end ProdFirstProjectionWitness

section MatrixIntWitness

private theorem norm_matrix_fin_two_int (M : Matrix (Fin 2) (Fin 2) ℤ) :
    _root_.Algebra.norm ℤ M = M.det ^ 2 := by
  let e : Matrix (Fin 2) (Fin 2) ℤ ≃ₗ[ℤ] (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
    { toFun X := (fun i ↦ X i 0, fun i ↦ X i 1)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun uv i j := if j = 0 then uv.1 i else uv.2 i
      left_inv X := by ext i j; fin_cases j <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext i <;> rfl }
  have he_apply (X : Matrix (Fin 2) (Fin 2) ℤ) : e X = (fun i ↦ X i 0, fun i ↦ X i 1) := rfl
  have hconj : (e : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] _) ∘ₗ
      _root_.Algebra.lmul ℤ (Matrix (Fin 2) (Fin 2) ℤ) M ∘ₗ (e.symm : _ →ₗ[ℤ] _) =
      LinearMap.prodMap (Matrix.toLin' M) (Matrix.toLin' M) := by
    refine LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, _root_.Algebra.coe_lmul_eq_mul,
          LinearMap.mul_apply', he_apply, LinearMap.prodMap_apply, Matrix.toLin'_apply,
          Matrix.mulVec, dotProduct]
        rw [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        rfl
  have hdet := _root_.LinearMap.projectiveDet_conj
    (_root_.Algebra.lmul ℤ (Matrix (Fin 2) (Fin 2) ℤ) M) e
  rw [hconj, _root_.LinearMap.projectiveDet_eq_det, _root_.LinearMap.projectiveDet_eq_det,
    _root_.LinearMap.det_prodMap, _root_.LinearMap.det_toLin', ← sq] at hdet
  rw [_root_.Algebra.norm_apply, ← hdet]

/-- Noncommutative rank-`4` Roby norm witness over `ℤ`: on `A = Matrix (Fin 2) (Fin 2) ℤ`,
`PaperLib.Algebra.normRobyAlgHom ℤ (Matrix (Fin 2) (Fin 2) ℤ)` maps `γ_{finrank}(M)` to
`M.det ^ 2`. -/
theorem normRobyAlgHom_matrix_fin_two_int_ground_gamma (M : Matrix (Fin 2) (Fin 2) ℤ) :
    PaperLib.Algebra.normRobyAlgHom ℤ (Matrix (Fin 2) (Fin 2) ℤ)
        ((DividedPowerAlgebra.RobyAlgebra.gamma ℤ (Matrix (Fin 2) (Fin 2) ℤ)
          (Module.finrank ℤ (Matrix (Fin 2) (Fin 2) ℤ))).ground M) =
      M.det ^ 2 := by
  rw [PaperLib.Algebra.normRobyAlgHom_ground_gamma, norm_matrix_fin_two_int]

/-- Explicit degree-`4` projective Roby norm evaluation on `Matrix (Fin 2) (Fin 2) ℤ` mapping
`γ_4(M)` to `M.det ^ 2`. -/
theorem projectiveNormRobyAlgHom_matrix_fin_two_int_ground_gamma
    (hd : ∀ p : PrimeSpectrum ℤ, Module.rankAtStalk (R := ℤ) (Matrix (Fin 2) (Fin 2) ℤ) p = 4)
    (M : Matrix (Fin 2) (Fin 2) ℤ) :
    PaperLib.Algebra.projectiveNormRobyAlgHom hd
        ((DividedPowerAlgebra.RobyAlgebra.gamma ℤ (Matrix (Fin 2) (Fin 2) ℤ) 4).ground M) =
      M.det ^ 2 := by
  rw [PaperLib.Algebra.projectiveNormRobyAlgHom_ground_gamma,
    _root_.Algebra.projectiveNorm_eq_norm, norm_matrix_fin_two_int]

/-- Every stalk of `Matrix (Fin 2) (Fin 2) ℤ` over `PrimeSpectrum ℤ` has rank `4`. -/
theorem rankAtStalk_matrix_fin_two_int (p : PrimeSpectrum ℤ) :
    Module.rankAtStalk (R := ℤ) (Matrix (Fin 2) (Fin 2) ℤ) p = 4 := by
  rw [congrFun (Module.rankAtStalk_eq_finrank_of_free (R := ℤ) (M := Matrix (Fin 2) (Fin 2) ℤ)) p,
    Pi.natCast_apply, Module.finrank_matrix, Module.finrank_self]
  decide

end MatrixIntWitness

end Algebra

end PaperLib

end
