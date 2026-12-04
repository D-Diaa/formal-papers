/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.BrauerGroup.AzumayaBrauer
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.Algebra.Module.Projective.Reduction
import TauCeti.Algebra.Quaternion.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Henselian.Semiperfect
import TauCeti.RingTheory.Idempotents.Matrix
import TauCeti.RingTheory.Idempotents.Semiperfect
import TauCeti.RingTheory.Jacobson.Finite
import TauCeti.RingTheory.Morita.Corner
import TauCeti.RingTheory.PowerSeries.Hensel
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Picard Injectivity, Local Morita Corners, and Azumaya-Brauer Rigidity over Henselian Rings

This module develops the module-theoretic and Azumaya-Brauer theory of Jacobson ideals, Henselian
pairs, and Henselian local rings under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Projective isomorphism lifting and Picard injectivity**: over any ring `S` and left ideal
   `J ≤ Ring.jacobson S`, every `S`-linear equivalence `(P ⧸ J • ⊤) ≃ₗ[S] (Q ⧸ J • ⊤)` between
   reductions of finitely generated projective left `S`-modules lifts to `P ≃ₗ[S] Q`, and over a
   commutative ring `R` and `I ≤ Ring.jacobson R` (hence `[HenselianRing R I]`),
   `CommRing.Pic.mapAlgebra R (R ⧸ I)` is injective.
2. **Local Morita corners, Brauer injectivity, strict Henselian vanishing, and isomorphism
   rigidity**: over a local ring `R` (`κ = IsLocalRing.ResidueField R`), every Azumaya `R`-algebra
   `A` is finite free over `R` with `Ring.jacobson A = (IsLocalRing.maximalIdeal R).map (algebraMap
   R A)`. Over a Henselian local ring `R`, `A` is semiperfect with a full idempotent `e` whose
   corner `he.Corner` is local, finite free of positive `R`-rank, and `R`-Morita equivalent to `A`;
   `[A] = 1` in `AzumayaBrauerGroup R` iff `A ≃ₐ[R] M_n(R)` iff `κ ⊗[R] A` is Brauer-trivial;
   `AzumayaBrauerGroup R →* BrauerGroup κ` is injective (and vanishes under `[IsSepClosed κ]`); and
   equal-rank Azumaya `R`-algebras are isomorphic over `R` iff their `κ`-fibers are isomorphic.
3. **Concrete witnesses over `ℝ⟦X⟧` and `ℂ⟦X⟧`**: `ℍ[ℝ⟦X⟧]` is an Azumaya `ℝ⟦X⟧`-algebra and
   noncommutative local ring of exact order `2` in `AzumayaBrauerGroup ℝ⟦X⟧`, whereas
   `AzumayaBrauerGroup ℂ⟦X⟧` is trivial and `ℍ[ℂ⟦X⟧] ≃ₐ[ℂ⟦X⟧] Matrix (Fin 2) (Fin 2) ℂ⟦X⟧`.

## Main definitions

* `PaperLib.RingTheory.Henselian.quotientMaximalIdealAlgEquivResidueField`: canonical
  `R`-algebra isomorphism `(A ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R A)) ≃ₐ[R]
  (IsLocalRing.ResidueField R ⊗[R] A)`.
* `PaperLib.RingTheory.Henselian.toResidueBrauerGroup`: scalar-extension homomorphism
  `AzumayaBrauerGroup R →* BrauerGroup (IsLocalRing.ResidueField R)`.
* `PaperLib.RingTheory.Henselian.realPowerSeriesQuaternion`: Hamilton's quaternion algebra
  `ℍ[ℝ⟦X⟧]` bundled in `AzumayaAlg.{0, 0} ℝ⟦X⟧`.

## Main results

* `PaperLib.RingTheory.Henselian.exists_linearEquiv_lift_quotient_smul_top`,
  `PaperLib.RingTheory.Henselian.nonempty_linearEquiv_iff_quotient_smul_top`,
  `PaperLib.RingTheory.Henselian.exists_linearEquiv_baseChange_quotient_of_le_jacobson`,
  `PaperLib.RingTheory.Henselian.exists_linearEquiv_baseChange_quotient_of_henselianRing`,
  `PaperLib.RingTheory.Henselian.nonempty_linearEquiv_iff_baseChange_quotient_of_le_jacobson`,
  `PaperLib.RingTheory.Henselian.nonempty_linearEquiv_iff_baseChange_quotient_of_henselianRing`:
  Nakayama isomorphism lifting for finitely generated projective modules.
* `PaperLib.RingTheory.Henselian.picMapAlgebra_quotient_injective_of_le_jacobson`,
  `PaperLib.RingTheory.Henselian.picMapAlgebra_quotient_injective_of_henselianRing`,
  `PaperLib.RingTheory.Henselian.invertible_free_iff_free_baseChange_quotient_of_le_jacobson`,
  `PaperLib.RingTheory.Henselian.invertible_free_iff_free_baseChange_quotient_of_henselianRing`:
  Picard injectivity and freeness reflection along Jacobson and Henselian ideals.
* `PaperLib.RingTheory.Henselian.moduleFree_of_isAzumaya_of_isLocalRing`,
  `PaperLib.RingTheory.Henselian.jacobson_eq_maximalIdeal_map_of_isAzumaya`,
  `PaperLib.RingTheory.Henselian.isSemiperfectRing_of_isAzumaya_of_henselianLocalRing`,
  `PaperLib.RingTheory.Henselian.exists_isIdempotentElem_full_isLocalRing_corner_of_isAzumaya`,
  `PaperLib.RingTheory.Henselian.nonempty_algEquiv_matrix_of_residueField_split`,
  `PaperLib.RingTheory.Henselian.exists_algEquiv_matrix_iff_exists_matrix_residueField`:
  Jacobson radical, semiperfectness, local Morita corner, and matrix-splitting descent.
* `PaperLib.RingTheory.Henselian.azumayaBrauer_mk_eq_one_tfae`,
  `PaperLib.RingTheory.Henselian.toResidueBrauerGroup_injective`,
  `PaperLib.RingTheory.Henselian.baseChange_residueField_injective`,
  `PaperLib.RingTheory.Henselian.subsingleton_azumayaBrauerGroup_of_isSepClosed_residueField`,
  `PaperLib.RingTheory.Henselian.exists_algEquiv_matrix_of_isSepClosed_residueField`,
  `PaperLib.RingTheory.Henselian.nonempty_algEquiv_iff_residueField_baseChange`:
  Azumaya-Brauer triviality criteria, reduction injectivity, strict Henselian vanishing, and
  equal-rank isomorphism rigidity.
* `PaperLib.RingTheory.Henselian.isAzumaya_quaternion_powerSeries`,
  `PaperLib.RingTheory.Henselian.orderOf_mk_realPowerSeriesQuaternion`,
  `PaperLib.RingTheory.Henselian.nontrivial_azumayaBrauerGroup_powerSeries_real`,
  `PaperLib.RingTheory.Henselian.isLocalRing_quaternion_powerSeries_real`,
  `PaperLib.RingTheory.Henselian.not_nonempty_algEquiv_quaternion_matrix_two_powerSeries_real`,
  `PaperLib.RingTheory.Henselian.subsingleton_azumayaBrauerGroup_powerSeries_complex`,
  `PaperLib.RingTheory.Henselian.nonempty_algEquiv_quaternion_matrix_two_powerSeries_complex`:
  concrete Azumaya-Brauer witnesses over `ℝ⟦X⟧` and `ℂ⟦X⟧`.

## References

* M. Auslander and O. Goldman, *The Brauer group of a commutative ring* (1960), Transactions of the
  American Mathematical Society 97(3), 367-409, Sections 6-7, doi:10.1090/s0002-9947-1960-0121392-6,
  MR121392.
* F. DeMeyer and E. Ingraham, *Separable Algebras over Commutative Rings* (1971), Lecture Notes in
  Mathematics 181, doi:10.1007/bfb0061226.
* [B. Farb and R. K. Dennis, *Noncommutative Algebra*][bensonfarb1993] (1993), Graduate Texts in
  Mathematics 144, Chapter 4, doi:10.1007/978-1-4612-0889-1.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics 189,
  Chapter 7, Sections 18-24, doi:10.1007/978-1-4612-0525-8.

## Tags

Henselian ring, Azumaya algebra, Brauer group, Picard group, Morita equivalence, local corner
-/

public section

namespace PaperLib.RingTheory.Henselian

open scoped TensorProduct Quaternion PowerSeries
open MulOpposite

universe u v w

/-! ### 1. Projective isomorphism reflection and Picard injectivity along Jacobson ideals -/

section ProjectiveAndPicard

/-- **Nakayama isomorphism lifting**: over any ring `S` and left ideal `J ≤ Ring.jacobson S`, every
`S`-linear equivalence `e₀ : (P ⧸ J • ⊤) ≃ₗ[S] (Q ⧸ J • ⊤)` between reductions of finitely generated
projective left `S`-modules lifts to `e : P ≃ₗ[S] Q` intertwining `(J • ⊤).mkQ`. -/
theorem exists_linearEquiv_lift_quotient_smul_top {S : Type u} [Ring S] {J : Ideal S}
    (hJ : J ≤ Ring.jacobson S) {P : Type v} {Q : Type w}
    [AddCommGroup P] [Module S P] [Module.Finite S P] [Module.Projective S P]
    [AddCommGroup Q] [Module S Q] [Module.Finite S Q] [Module.Projective S Q]
    (e₀ : (P ⧸ J • (⊤ : Submodule S P)) ≃ₗ[S] (Q ⧸ J • (⊤ : Submodule S Q))) :
    ∃ e : P ≃ₗ[S] Q, (J • (⊤ : Submodule S Q)).mkQ ∘ₗ e.toLinearMap =
      e₀.toLinearMap ∘ₗ (J • (⊤ : Submodule S P)).mkQ := by
  have hcovP : TauCeti.IsProjectiveCover (e₀.toLinearMap ∘ₗ (J • (⊤ : Submodule S P)).mkQ) :=
    (TauCeti.isProjectiveCover_mkQ_iff_le_jacobson.mpr
      ((Submodule.smul_mono hJ le_rfl).trans (Ring.jacobson_smul_top_le S P))).comp
      e₀.surjective (by rw [LinearMap.ker_eq_bot.mpr e₀.injective]; exact TauCeti.isSuperfluous_bot)
  have hcovQ : TauCeti.IsProjectiveCover (J • (⊤ : Submodule S Q)).mkQ :=
    TauCeti.isProjectiveCover_mkQ_iff_le_jacobson.mpr
      ((Submodule.smul_mono hJ le_rfl).trans (Ring.jacobson_smul_top_le S Q))
  exact hcovP.exists_linearEquiv hcovQ

/-- Finitely generated projective left `S`-modules `P` and `Q` are isomorphic over `S` iff their
quotients modulo `J ≤ Ring.jacobson S` are isomorphic over `S`. -/
theorem nonempty_linearEquiv_iff_quotient_smul_top {S : Type u} [Ring S] {J : Ideal S}
    (hJ : J ≤ Ring.jacobson S) (P : Type v) (Q : Type w)
    [AddCommGroup P] [Module S P] [Module.Finite S P] [Module.Projective S P]
    [AddCommGroup Q] [Module S Q] [Module.Finite S Q] [Module.Projective S Q] :
    Nonempty (P ≃ₗ[S] Q) ↔
      Nonempty ((P ⧸ J • (⊤ : Submodule S P)) ≃ₗ[S] (Q ⧸ J • (⊤ : Submodule S Q))) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨Submodule.Quotient.equiv _ _ e ?_⟩,
    Ideal.nonempty_linearEquiv_of_quotient_smul_top J P Q hJ⟩
  rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]

variable {R : Type u} [CommRing R]

/-- Along `I ≤ Ring.jacobson R`, every `(R ⧸ I)`-linear equivalence
`e₀ : ((R ⧸ I) ⊗[R] P) ≃ₗ[R ⧸ I] ((R ⧸ I) ⊗[R] Q)` between scalar extensions of finitely generated
projective `R`-modules lifts to `e : P ≃ₗ[R] Q` with `id_{R/I} ⊗ e = e₀`. -/
theorem exists_linearEquiv_baseChange_quotient_of_le_jacobson {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) {P : Type v} {Q : Type w}
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (e₀ : ((R ⧸ I) ⊗[R] P) ≃ₗ[R ⧸ I] ((R ⧸ I) ⊗[R] Q)) :
    ∃ e : P ≃ₗ[R] Q,
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (R ⧸ I) (R ⧸ I)) e = e₀ := by
  let qP := TensorProduct.quotTensorEquivQuotSMul P I
  let qQ := TensorProduct.quotTensorEquivQuotSMul Q I
  obtain ⟨e, he⟩ := exists_linearEquiv_lift_quotient_smul_top hI
    ((qP.symm.trans (e₀.restrictScalars R)).trans qQ)
  refine ⟨e, LinearEquiv.toLinearMap_injective (LinearMap.restrictScalars_injective R ?_)⟩
  refine TensorProduct.ext' fun q p ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h1p : e₀ ((1 : R ⧸ I) ⊗ₜ[R] p) = (1 : R ⧸ I) ⊗ₜ[R] e p :=
    qQ.injective (by simpa [qP, qQ] using (LinearMap.congr_fun he p).symm)
  have hrP : (Ideal.Quotient.mk I r ⊗ₜ[R] p : (R ⧸ I) ⊗[R] P) =
      Ideal.Quotient.mk I r • (1 ⊗ₜ[R] p) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hrQ : (Ideal.Quotient.mk I r ⊗ₜ[R] e p : (R ⧸ I) ⊗[R] Q) =
      Ideal.Quotient.mk I r • (1 ⊗ₜ[R] e p) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change Ideal.Quotient.mk I r ⊗ₜ[R] e p = e₀ (Ideal.Quotient.mk I r ⊗ₜ[R] p)
  rw [hrP, map_smul, h1p, ← hrQ]

/-- Over `[HenselianRing R I]`, every `(R ⧸ I)`-linear isomorphism between reductions of finitely
generated projective `R`-modules lifts to `P ≃ₗ[R] Q`. -/
theorem exists_linearEquiv_baseChange_quotient_of_henselianRing {I : Ideal R} [HenselianRing R I]
    {P : Type v} {Q : Type w}
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q]
    (e₀ : ((R ⧸ I) ⊗[R] P) ≃ₗ[R ⧸ I] ((R ⧸ I) ⊗[R] Q)) :
    ∃ e : P ≃ₗ[R] Q,
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (R ⧸ I) (R ⧸ I)) e = e₀ :=
  exists_linearEquiv_baseChange_quotient_of_le_jacobson (HenselianRing.jac (R := R) (I := I)) e₀

/-- Along `I ≤ Ring.jacobson R`, finitely generated projective `R`-modules `P` and `Q` are
isomorphic over `R` iff `(R ⧸ I) ⊗[R] P` and `(R ⧸ I) ⊗[R] Q` are isomorphic over `R ⧸ I`. -/
theorem nonempty_linearEquiv_iff_baseChange_quotient_of_le_jacobson {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) (P : Type v) (Q : Type w)
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q] :
    Nonempty (P ≃ₗ[R] Q) ↔ Nonempty (((R ⧸ I) ⊗[R] P) ≃ₗ[R ⧸ I] ((R ⧸ I) ⊗[R] Q)) :=
  ⟨fun ⟨e⟩ ↦ ⟨TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (R ⧸ I) (R ⧸ I)) e⟩,
   fun ⟨e₀⟩ ↦ let ⟨e, _⟩ := exists_linearEquiv_baseChange_quotient_of_le_jacobson hI e₀; ⟨e⟩⟩

/-- Over `[HenselianRing R I]`, finitely generated projective `R`-modules `P` and `Q` are
isomorphic over `R` iff `(R ⧸ I) ⊗[R] P` and `(R ⧸ I) ⊗[R] Q` are isomorphic over `R ⧸ I`. -/
theorem nonempty_linearEquiv_iff_baseChange_quotient_of_henselianRing (I : Ideal R)
    [HenselianRing R I] (P : Type v) (Q : Type w)
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Projective R Q] :
    Nonempty (P ≃ₗ[R] Q) ↔ Nonempty (((R ⧸ I) ⊗[R] P) ≃ₗ[R ⧸ I] ((R ⧸ I) ⊗[R] Q)) :=
  nonempty_linearEquiv_iff_baseChange_quotient_of_le_jacobson
    (HenselianRing.jac (R := R) (I := I)) P Q

/-- Along `I ≤ Ring.jacobson R`, an invertible `R`-module `M` is isomorphic to `R` over `R` iff
`(R ⧸ I) ⊗[R] M` is isomorphic to `R ⧸ I` over `R ⧸ I`. -/
theorem invertible_nonempty_linearEquiv_self_iff_baseChange_quotient_of_le_jacobson
    {I : Ideal R} (hI : I ≤ Ring.jacobson R) (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    Nonempty (M ≃ₗ[R] R) ↔ Nonempty (((R ⧸ I) ⊗[R] M) ≃ₗ[R ⧸ I] (R ⧸ I)) := by
  rw [nonempty_linearEquiv_iff_baseChange_quotient_of_le_jacobson hI M R]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.trans (TensorProduct.AlgebraTensorModule.rid R (R ⧸ I) (R ⧸ I))⟩,
    fun ⟨e⟩ ↦ ⟨e.trans (TensorProduct.AlgebraTensorModule.rid R (R ⧸ I) (R ⧸ I)).symm⟩⟩

/-- Over `[HenselianRing R I]`, an invertible `R`-module `M` is isomorphic to `R` over `R` iff
`(R ⧸ I) ⊗[R] M` is isomorphic to `R ⧸ I` over `R ⧸ I`. -/
theorem invertible_nonempty_linearEquiv_self_iff_baseChange_quotient_of_henselianRing
    (I : Ideal R) [HenselianRing R I] (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    Nonempty (M ≃ₗ[R] R) ↔ Nonempty (((R ⧸ I) ⊗[R] M) ≃ₗ[R ⧸ I] (R ⧸ I)) :=
  invertible_nonempty_linearEquiv_self_iff_baseChange_quotient_of_le_jacobson
    (HenselianRing.jac (R := R) (I := I)) M

/-- Along `I ≤ Ring.jacobson R`, an invertible `R`-module `M` is free over `R` iff `(R ⧸ I) ⊗[R] M`
is free over `R ⧸ I`. -/
theorem invertible_free_iff_free_baseChange_quotient_of_le_jacobson {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) (M : Type v) [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    Module.Free R M ↔ Module.Free (R ⧸ I) ((R ⧸ I) ⊗[R] M) := by
  rw [Module.Invertible.free_iff_linearEquiv, Module.Invertible.free_iff_linearEquiv]
  exact invertible_nonempty_linearEquiv_self_iff_baseChange_quotient_of_le_jacobson hI M

/-- Over `[HenselianRing R I]`, an invertible `R`-module `M` is free over `R` iff `(R ⧸ I) ⊗[R] M`
is free over `R ⧸ I`. -/
theorem invertible_free_iff_free_baseChange_quotient_of_henselianRing (I : Ideal R)
    [HenselianRing R I] (M : Type v) [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    Module.Free R M ↔ Module.Free (R ⧸ I) ((R ⧸ I) ⊗[R] M) :=
  invertible_free_iff_free_baseChange_quotient_of_le_jacobson
    (HenselianRing.jac (R := R) (I := I)) M

/-- Along `I ≤ Ring.jacobson R`, `(CommRing.Pic.mapAlgebra R (R ⧸ I)).ker = ⊥`. -/
theorem ker_picMapAlgebra_quotient_of_le_jacobson {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) : (CommRing.Pic.mapAlgebra R (R ⧸ I)).ker = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rw [MonoidHom.mem_ker, CommRing.Pic.mapAlgebra_apply, CommRing.Pic.mk_eq_one_iff_free,
    ← invertible_free_iff_free_baseChange_quotient_of_le_jacobson hI x,
    ← CommRing.Pic.mk_eq_one_iff_free, CommRing.Pic.mk_eq_self] at hx
  exact (Subgroup.mem_bot).mpr hx

/-- Along `I ≤ Ring.jacobson R`, `CommRing.Pic.mapAlgebra R (R ⧸ I)` is injective. -/
theorem picMapAlgebra_quotient_injective_of_le_jacobson {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) : Function.Injective (CommRing.Pic.mapAlgebra R (R ⧸ I)) :=
  (MonoidHom.ker_eq_bot_iff _).mp (ker_picMapAlgebra_quotient_of_le_jacobson hI)

/-- Over `[HenselianRing R I]`, `(CommRing.Pic.mapAlgebra R (R ⧸ I)).ker = ⊥`
(simp-scoped in `PaperLib.RingTheory.Henselian`). -/
@[scoped simp]
theorem ker_picMapAlgebra_quotient_of_henselianRing (I : Ideal R) [HenselianRing R I] :
    (CommRing.Pic.mapAlgebra R (R ⧸ I)).ker = ⊥ :=
  ker_picMapAlgebra_quotient_of_le_jacobson (HenselianRing.jac (R := R) (I := I))

/-- Over `[HenselianRing R I]`, `CommRing.Pic.mapAlgebra R (R ⧸ I)` is injective. -/
theorem picMapAlgebra_quotient_injective_of_henselianRing (I : Ideal R)
    [HenselianRing R I] : Function.Injective (CommRing.Pic.mapAlgebra R (R ⧸ I)) :=
  picMapAlgebra_quotient_injective_of_le_jacobson (HenselianRing.jac (R := R) (I := I))

end ProjectiveAndPicard

/-! ### 2. Local Morita corners, Brauer injectivity, and Azumaya isomorphism rigidity -/

section AzumayaHelpers

variable {R : Type u} [CommRing R]

private def quotientMapAlgEquivBaseChangeR (A : Type v) [Ring A] [Algebra R A] (I : Ideal R) :
    (A ⧸ I.map (algebraMap R A)) ≃ₐ[R] ((R ⧸ I) ⊗[R] A) :=
  let incl : A →ₐ[R] (R ⧸ I) ⊗[R] A := Algebra.TensorProduct.includeRight
  let fwd : (A ⧸ I.map (algebraMap R A)) →ₐ[R] ((R ⧸ I) ⊗[R] A) :=
    Ideal.Quotient.liftₐ (I.map (algebraMap R A)) incl fun _ ha ↦
      (Ideal.map_le_iff_le_comap (K := RingHom.ker incl.toRingHom)).mpr (fun r hr ↦ by
        rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          incl.commutes]
        change Ideal.Quotient.mk I r ⊗ₜ[R] (1 : A) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, TensorProduct.zero_tmul]) ha
  let bwdR : (R ⧸ I) →ₐ[R] (A ⧸ I.map (algebraMap R A)) :=
    Ideal.Quotient.liftₐ I (Algebra.ofId R _)
      fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)
  let bwd : ((R ⧸ I) ⊗[R] A) →ₐ[R] (A ⧸ I.map (algebraMap R A)) :=
    Algebra.TensorProduct.lift bwdR (Ideal.Quotient.mkₐ R (I.map (algebraMap R A))) fun q a ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk _ (algebraMap R A r) * Ideal.Quotient.mk _ a =
        Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ (algebraMap R A r)
      rw [← map_mul, ← map_mul, Algebra.commutes]
  AlgEquiv.ofAlgHom fwd bwd
    (Algebra.TensorProduct.ext
      (AlgHom.ext fun q ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply,
          bwd, Algebra.TensorProduct.lift_tmul, map_one, mul_one, bwdR, fwd]
        exact incl.commutes r)
      (AlgHom.ext fun a ↦ by
        have hb : bwd ((1 : R ⧸ I) ⊗ₜ[R] a) = Ideal.Quotient.mk (I.map (algebraMap R A)) a := by
          simp [bwd, bwdR]
        change fwd (bwd ((1 : R ⧸ I) ⊗ₜ[R] a)) = (1 : R ⧸ I) ⊗ₜ[R] a; rw [hb]; rfl))
    (AlgHom.ext fun z ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hf : fwd (Ideal.Quotient.mk (I.map (algebraMap R A)) a) = (1 : R ⧸ I) ⊗ₜ[R] a := rfl
      change bwd (fwd (Ideal.Quotient.mk (I.map (algebraMap R A)) a)) = _
      rw [hf]; simp [bwd, bwdR])

private lemma surjective_of_baseChange_residueField_surjective [IsLocalRing R]
    {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    {f : M →ₗ[R] N} (hf : Function.Surjective (f.baseChange (IsLocalRing.ResidueField R))) :
    Function.Surjective f := by
  let K := IsLocalRing.ResidueField R
  rw [← LinearMap.range_eq_top, ← IsLocalRing.map_tensorProduct_mk_eq_top (R := R) (M := N),
    eq_top_iff]
  intro z _; obtain ⟨w, rfl⟩ := hf z
  induction w using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)
  | tmul k a =>
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective k
    have h1 : (IsLocalRing.residue R r ⊗ₜ[R] f a : K ⊗[R] N) = (1 : K) ⊗ₜ[R] (r • f a) := by
      rw [TensorProduct.tmul_smul]
      change IsLocalRing.residue R r ⊗ₜ[R] f a = (r • (1 : K)) ⊗ₜ[R] f a
      rw [Algebra.smul_def, mul_one]; rfl
    have heq : (f.baseChange K) (IsLocalRing.residue R r ⊗ₜ[R] a) =
        TensorProduct.mk R K N 1 (f (r • a)) := by rw [LinearMap.baseChange_tmul, h1, map_smul]; rfl
    exact heq ▸ ⟨f (r • a), ⟨r • a, rfl⟩, rfl⟩

private noncomputable def algEquivOfFinrankEq [IsLocalRing R]
    {A : Type v} {B : Type w} [Ring A] [Algebra R A] [IsAzumaya R A]
    [Ring B] [Algebra R B] [Module.Finite R B] [Module.Free R B]
    (α : A →ₐ[R] B) (hrk : Module.finrank R A = Module.finrank R B) : A ≃ₐ[R] B := by
  let K := IsLocalRing.ResidueField R
  have _ : Module.Free R A := Module.free_of_flat_of_isLocalRing
  have _ : IsSimpleRing (K ⊗[R] A) :=
    (IsAzumaya.isSimpleRing_iff_isField (R := K) (A := K ⊗[R] A)).mpr (Field.toIsField K)
  have _ : Nontrivial (K ⊗[R] A) :=
    (IsAzumaya.nontrivial_iff (R := K) (A := K ⊗[R] A)).mpr inferInstance
  have hdim : Module.finrank K (K ⊗[R] A) = Module.finrank K (K ⊗[R] B) := by
    rw [Module.finrank_baseChange, Module.finrank_baseChange, hrk]
  have _ : Nontrivial (K ⊗[R] B) := Module.nontrivial_of_finrank_pos (hdim ▸ Module.finrank_pos)
  let αK : (K ⊗[R] A) →ₐ[K] (K ⊗[R] B) := Algebra.TensorProduct.map (AlgHom.id K K) α
  have hαK_surj : Function.Surjective αK.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp αK.toRingHom.injective
  have heq : α.toLinearMap.baseChange K = αK.toLinearMap := by ext; rfl
  have hsurj : Function.Surjective α.toLinearMap :=
    surjective_of_baseChange_residueField_surjective (f := α.toLinearMap) (heq.symm ▸ hαK_surj)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex R A) =
      Fintype.card (Module.Free.ChooseBasisIndex R B) := by
    simpa only [Module.finrank_eq_card_chooseBasisIndex] using hrk
  let eBA : B ≃ₗ[R] A := (Module.Free.chooseBasis R B).equiv (Module.Free.chooseBasis R A)
    (Fintype.equivOfCardEq hcard).symm
  have hEndInj : Function.Injective (eBA ∘ α) := OrzechProperty.injective_of_surjective_endomorphism
    (eBA.toLinearMap ∘ₗ α.toLinearMap) (eBA.surjective.comp hsurj)
  exact AlgEquiv.ofBijective α ⟨Function.Injective.of_comp hEndInj, hsurj⟩

private lemma projective_of_isAzumaya_of_projective_base
    (S M : Type*) [Ring S] [Algebra R S] [IsAzumaya R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Projective R M] :
    Module.Projective S M := by
  obtain ⟨τ, hτ⟩ := Module.Projective.exists_linearMap_one_eq_one R S
  let mulLR : (S ⊗[R] Sᵐᵒᵖ) ≃ₐ[R] Module.End R S :=
    AlgEquiv.ofBijective (AlgHom.mulLeftRight R S) IsAzumaya.bij
  let w : S ⊗[R] Sᵐᵒᵖ := mulLR.symm ((Algebra.linearMap R S).comp τ)
  have hw_eq : AlgHom.mulLeftRight R S w = (Algebra.linearMap R S).comp τ :=
    mulLR.apply_symm_apply _
  have hw_comm : ∀ s : S, (s ⊗ₜ[R] (1 : Sᵐᵒᵖ)) * w = (1 ⊗ₜ[R] op s) * w := fun s ↦ by
    apply mulLR.injective; ext x
    change (AlgHom.mulLeftRight R S ((s ⊗ₜ[R] 1) * w)) x =
      (AlgHom.mulLeftRight R S ((1 ⊗ₜ[R] op s) * w)) x
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    simp only [LinearMap.comp_apply, hw_eq, AlgHom.mulLeftRight_apply, unop_one, mul_one,
      one_mul, unop_op, Algebra.linearMap_apply]
    exact (Algebra.commutes (τ x) s).symm
  let act : S ⊗[R] M →ₗ[S] M := TensorProduct.AlgebraTensorModule.lift
    ⟨⟨fun s ↦ Algebra.lsmul R R M s, map_add _⟩, fun s₁ s₂ ↦ LinearMap.ext (mul_smul s₁ s₂)⟩
  let env : (S ⊗[R] Sᵐᵒᵖ) →ₗ[R] M →ₗ[R] S ⊗[R] M := TensorProduct.lift
    (((LinearMap.llcomp R M M (S ⊗[R] M)).comp (TensorProduct.mk R S M)).compl₂
      ((Algebra.lsmul R R M).toLinearMap.comp (MulOpposite.opLinearEquiv R).symm.toLinearMap))
  have henv_l : ∀ (z : S ⊗[R] Sᵐᵒᵖ) (s : S) (m : M), env ((s ⊗ₜ[R] 1) * z) m = s • env z m :=
    fun z _ _ ↦ TensorProduct.inductionOn z
      (fun _ _ ↦ by simp [env, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul'])
      (fun _ _ hx hy ↦ by simp [mul_add, map_add, smul_add, hx, hy])
  have henv_r : ∀ (z : S ⊗[R] Sᵐᵒᵖ) (s : S) (m : M), env ((1 ⊗ₜ[R] op s) * z) m = env z (s • m) :=
    fun z _ _ ↦ TensorProduct.inductionOn z
      (fun _ _ ↦ by simp [env, Algebra.TensorProduct.tmul_mul_tmul, -MulOpposite.op_mul])
      (fun _ _ hx hy ↦ by simp [mul_add, map_add, hx, hy])
  have hact_env : ∀ (z : S ⊗[R] Sᵐᵒᵖ) (m : M),
      act (env z m) = (AlgHom.mulLeftRight R S z 1) • m := fun z _ ↦ TensorProduct.inductionOn z
    (fun _ _ ↦ by simp [act, env, AlgHom.mulLeftRight_apply, mul_smul])
    (fun _ _ hx hy ↦ by simp [map_add, add_smul, hx, hy])
  refine Module.Projective.of_split
    ⟨⟨env w, map_add (env w)⟩,
      fun s m ↦ by dsimp only [RingHom.id_apply]; rw [← henv_r, ← hw_comm s, henv_l]⟩
    act (LinearMap.ext fun m ↦ ?_)
  change act (env w m) = m; rw [hact_env, hw_eq]; simp [hτ]

private noncomputable def rightMulIdemRangeBaseChangeEquiv (K : Type w) [Field K] [Algebra R K]
    {A : Type v} [Ring A] [Algebra R A] {e : A} (he : IsIdempotentElem e) {n : ℕ} (i0 : Fin n)
    (φ₀ : (K ⊗[R] A) ≃ₐ[K] Matrix (Fin n) (Fin n) K)
    (hφ0_e : φ₀ ((1 : K) ⊗ₜ[R] e) = Matrix.single i0 i0 1) :
    (K ⊗[R] LinearMap.range (LinearMap.mulRight R e)) ≃ₗ[K] (Fin n → K) := by
  let rMul : A →ₗ[R] A := LinearMap.mulRight R e
  let P := LinearMap.range rMul; let E0 : Matrix (Fin n) (Fin n) K := Matrix.single i0 i0 1
  have hrMul_idem : ∀ x : P, rMul x.1 = x.1 := by
    rintro ⟨_, ⟨a, rfl⟩⟩; change a * e * e = a * e; rw [mul_assoc, he.eq]
  let colProj : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin n → K) :=
    ⟨⟨fun M i ↦ M i i0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let colIncl : (Fin n → K) →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun v ↦ Matrix.of fun i j ↦ if j = i0 then v i else 0
      map_add' := fun _ _ ↦ by
        ext; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply]; split_ifs <;> simp }
  let fwdKP := colProj ∘ₗ φ₀.toLinearMap ∘ₗ P.subtype.baseChange K
  let bwdKP := rMul.rangeRestrict.baseChange K ∘ₗ φ₀.symm.toLinearMap ∘ₗ colIncl
  have hconj : ∀ z : K ⊗[R] A, φ₀ (rMul.baseChange K z) = φ₀ z * E0 := fun z ↦
    TensorProduct.inductionOn z
      (fun k a ↦ by
        have hmul : (k ⊗ₜ[R] (a * e) : K ⊗[R] A) = (k ⊗ₜ[R] a) * ((1 : K) ⊗ₜ[R] e) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        change φ₀ (k ⊗ₜ[R] (a * e)) = φ₀ (k ⊗ₜ[R] a) * E0; rw [hmul, map_mul, hφ0_e])
      (fun _ _ hx hy ↦ by simp [hx, hy, add_mul])
  have hsub : ∀ y : K ⊗[R] A,
      P.subtype.baseChange K (rMul.rangeRestrict.baseChange K y) = rMul.baseChange K y := fun y ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]; rfl
  have hfb : ∀ v : Fin n → K, fwdKP (bwdKP v) = v := fun v ↦ by
    ext i
    have h1 : φ₀ (P.subtype.baseChange K (bwdKP v)) = colIncl v * E0 := by simp [bwdKP, hsub, hconj]
    change colProj (φ₀ (P.subtype.baseChange K (bwdKP v))) i = v i
    rw [h1]; change ((Matrix.of fun i' j' ↦ if j' = i0 then v i' else 0) * E0) i i0 = v i
    simp [Matrix.mul_apply, E0, Matrix.single_apply]
  have hbf : ∀ z : K ⊗[R] P, bwdKP (fwdKP z) = z := fun z ↦ by
    have hspK : (rMul.rangeRestrict.baseChange K) ∘ₗ (P.subtype.baseChange K) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp,
        show rMul.rangeRestrict ∘ₗ P.subtype = LinearMap.id from
          LinearMap.ext fun x ↦ Subtype.ext (hrMul_idem x), LinearMap.baseChange_id]
    have hinj : Function.Injective (P.subtype.baseChange K) :=
      Function.HasLeftInverse.injective ⟨_, LinearMap.congr_fun hspK⟩
    apply hinj; apply φ₀.injective
    have h1 : φ₀ (P.subtype.baseChange K (bwdKP (fwdKP z))) =
        (Matrix.of fun i j ↦ if j = i0 then φ₀ (P.subtype.baseChange K z) i i0 else 0) * E0 := by
      simp only [bwdKP, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hsub, hconj,
        AlgEquiv.apply_symm_apply]; rfl
    have hfix : ∀ w : K ⊗[R] P,
        φ₀ (P.subtype.baseChange K w) * E0 = φ₀ (P.subtype.baseChange K w) := fun w ↦
      TensorProduct.inductionOn w
        (fun k x ↦ by
          rw [← hconj]; change φ₀ (k ⊗ₜ[R] rMul x.1) = φ₀ (k ⊗ₜ[R] x.1); rw [hrMul_idem x])
        (fun _ _ hx hy ↦ by simp [hx, hy, add_mul])
    rw [h1, ← hfix z]; ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, E0, Matrix.single_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l = i0
    · subst hl; simp
    · simp [hl, Ne.symm hl]
  exact LinearEquiv.ofLinearMap fwdKP bwdKP (LinearMap.ext hfb) (LinearMap.ext hbf)

private noncomputable def algEquivMatrixOfIdemSplit [IsLocalRing R]
    {A : Type v} [Ring A] [Algebra R A] [IsAzumaya R A]
    {e : A} (he : IsIdempotentElem e) {n : ℕ} [NeZero n]
    (φ₀ : (IsLocalRing.ResidueField R ⊗[R] A) ≃ₐ[IsLocalRing.ResidueField R]
      Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField R))
    (hφ0_e : φ₀ ((1 : IsLocalRing.ResidueField R) ⊗ₜ[R] e) =
      Matrix.single ⟨0, NeZero.pos n⟩ ⟨0, NeZero.pos n⟩ 1) :
    A ≃ₐ[R] Matrix (Fin n) (Fin n) R := by
  let K := IsLocalRing.ResidueField R; let i0 : Fin n := ⟨0, NeZero.pos n⟩
  let rMul : A →ₗ[R] A := LinearMap.mulRight R e; let P := LinearMap.range rMul
  have hrMul_idem : ∀ x : P, rMul x.1 = x.1 := by
    rintro ⟨_, ⟨a, rfl⟩⟩; change a * e * e = a * e; rw [mul_assoc, he.eq]
  have _ : Module.Finite R P :=
    Module.Finite.of_surjective rMul.rangeRestrict rMul.surjective_rangeRestrict
  have _ : Module.Projective R P := Module.Projective.of_split P.subtype rMul.rangeRestrict
    (LinearMap.ext fun x ↦ Subtype.ext (hrMul_idem x))
  have _ : Module.Free R P := Module.free_of_flat_of_isLocalRing
  have _ : Module.Free R A := Module.free_of_flat_of_isLocalRing
  have hrkP : Module.finrank R P = n := by
    have h1 : Module.finrank K (K ⊗[R] P) = Module.finrank R P := Module.finrank_baseChange
    rw [← h1, (rightMulIdemRangeBaseChangeEquiv K he i0 φ₀ hφ0_e).finrank_eq,
      Module.finrank_pi_fintype]
    simp [Module.finrank_self]
  let lam : A →ₐ[R] Module.End R P := AlgHom.mk'
    { toFun := fun a ↦ ⟨⟨fun x ↦ ⟨a * x.1, let ⟨b, hb⟩ := x.2; ⟨a * b, by
          change (a * b) * e = a * x.1; rw [mul_assoc]; exact congrArg (a * ·) hb⟩⟩,
          fun x y ↦ Subtype.ext (mul_add a x.1 y.1)⟩,
          fun r x ↦ Subtype.ext (Algebra.mul_smul_comm r a x.1)⟩
      map_one' := LinearMap.ext fun x ↦ Subtype.ext (one_mul x.1)
      map_mul' := fun a b ↦ LinearMap.ext fun x ↦ Subtype.ext (mul_assoc a b x.1)
      map_zero' := LinearMap.ext fun x ↦ Subtype.ext (zero_mul x.1)
      map_add' := fun a b ↦ LinearMap.ext fun x ↦ Subtype.ext (add_mul a b x.1) }
    fun r a ↦ LinearMap.ext fun x ↦ Subtype.ext (Algebra.smul_mul_assoc r a x.1)
  refine algEquivOfFinrankEq ((algEquivMatrix (Module.finBasisOfFinrankEq R P hrkP)).toAlgHom.comp
    lam) ?_
  have h1 : Module.finrank K (K ⊗[R] A) = Module.finrank R A := Module.finrank_baseChange
  rw [← h1, φ₀.toLinearEquiv.finrank_eq, Module.finrank_matrix, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, Module.finrank_self]

end AzumayaHelpers

section QuotientMaximalIdeal

variable (R : Type u) [CommRing R] [IsLocalRing R] (A : Type v) [Ring A] [Algebra R A]

/-- Canonical `R`-algebra isomorphism of `A ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R A)`
with the residue-field fiber `IsLocalRing.ResidueField R ⊗[R] A`. -/
def quotientMaximalIdealAlgEquivResidueField :
    (A ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R A)) ≃ₐ[R]
      (IsLocalRing.ResidueField R ⊗[R] A) :=
  quotientMapAlgEquivBaseChangeR A (IsLocalRing.maximalIdeal R)

/-- Evaluation of `quotientMaximalIdealAlgEquivResidueField R A` on a quotient coset
`Ideal.Quotient.mk _ a`. -/
@[simp, grind =]
theorem quotientMaximalIdealAlgEquivResidueField_mk (a : A) :
    quotientMaximalIdealAlgEquivResidueField R A
      (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R A)) a) =
      (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] a := by rfl

/-- Inverse of `quotientMaximalIdealAlgEquivResidueField R A` on a pure tensor
`IsLocalRing.residue R r ⊗ₜ[R] a`. -/
@[simp, grind =]
theorem quotientMaximalIdealAlgEquivResidueField_symm_tmul (r : R) (a : A) :
    (quotientMaximalIdealAlgEquivResidueField R A).symm
      (IsLocalRing.residue R r ⊗ₜ[R] a) =
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R A)) (r • a) := by
  change Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R A))
      (algebraMap R A r) *
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R A)) a = _
  rw [← map_mul, Algebra.smul_def]

/-- Inverse of `quotientMaximalIdealAlgEquivResidueField R A` on
`(1 : IsLocalRing.ResidueField R) ⊗ₜ[R] a`. -/
@[simp, grind =]
theorem quotientMaximalIdealAlgEquivResidueField_symm_one_tmul (a : A) :
    (quotientMaximalIdealAlgEquivResidueField R A).symm
      ((1 : IsLocalRing.ResidueField R) ⊗ₜ[R] a) =
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R A)) a := by
  simpa using quotientMaximalIdealAlgEquivResidueField_symm_tmul R A 1 a

end QuotientMaximalIdeal

section LocalAndHenselianCorner

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A] [IsAzumaya R A]

/-- Over a local ring `R`, every Azumaya `R`-algebra `A` is free as an `R`-module. -/
theorem moduleFree_of_isAzumaya_of_isLocalRing [IsLocalRing R] : Module.Free R A :=
  Module.free_of_flat_of_isLocalRing

/-- Over a local ring `(R, 𝔪)`, `Ring.jacobson A = 𝔪.map (algebraMap R A)` for any Azumaya
`R`-algebra `A`. -/
theorem jacobson_eq_maximalIdeal_map_of_isAzumaya [IsLocalRing R] :
    Ring.jacobson A = (IsLocalRing.maximalIdeal R).map (algebraMap R A) := by
  let m := IsLocalRing.maximalIdeal R; let K := IsLocalRing.ResidueField R
  refine le_antisymm ?_ ?_
  · let π : A →+* A ⧸ m.map (algebraMap R A) := Ideal.Quotient.mk (m.map (algebraMap R A))
    have : RingHomSurjective π := ⟨Ideal.Quotient.mk_surjective⟩
    have : IsSimpleRing (K ⊗[R] A) :=
      (IsAzumaya.isSimpleRing_iff_isField (R := K) (A := K ⊗[R] A)).mpr (Field.toIsField K)
    have : IsArtinianRing (K ⊗[R] A) := IsArtinianRing.of_finite K _
    have _ : IsSemisimpleRing (A ⧸ m.map (algebraMap R A)) :=
      (quotientMaximalIdealAlgEquivResidueField R A).toRingEquiv.symm.isSemisimpleRing_iff.mp
        inferInstance
    have hle := Ring.le_comap_jacobson π
    rw [IsSemisimpleRing.jacobson_eq_bot (A ⧸ m.map (algebraMap R A))] at hle
    exact hle.trans (by rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker])
  · rw [Ideal.map_le_iff_le_comap]
    exact fun _ hr ↦ TauCeti.Ring.algebraMap_mem_jacobson
      ((IsLocalRing.ringJacobson_eq_maximalIdeal R).symm ▸ hr)

/-- Over a Henselian local ring `R`, every Azumaya `R`-algebra `A` is a semiperfect ring. -/
theorem isSemiperfectRing_of_isAzumaya_of_henselianLocalRing [HenselianLocalRing R] :
    TauCeti.IsSemiperfectRing A :=
  TauCeti.IsSemiperfectRing.of_henselianRing R A

/-- **Local Morita corner decomposition**: over a Henselian local ring `R`, every Azumaya
`R`-algebra `A` contains a full idempotent `e ∈ A` (`TwoSidedIdeal.span {e} = ⊤`) whose corner
`he.Corner` is local, finite free of positive `R`-rank, and `R`-Morita equivalent to `A`. -/
theorem exists_isIdempotentElem_full_isLocalRing_corner_of_isAzumaya [HenselianLocalRing R] :
    ∃ (e : A) (he : IsIdempotentElem e), TwoSidedIdeal.span {e} = ⊤ ∧ IsLocalRing he.Corner ∧
      Module.Finite R he.Corner ∧ Module.Free R he.Corner ∧ 0 < Module.finrank R he.Corner ∧
      IsMoritaEquivalent R A he.Corner := by
  have _ : TauCeti.IsSemiperfectRing A := isSemiperfectRing_of_isAzumaya_of_henselianLocalRing R A
  obtain ⟨n, f, hf, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := A)
  have _ : Nontrivial A := (IsAzumaya.nontrivial_iff (R := R) (A := A)).mpr inferInstance
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; exact zero_ne_one (by simpa using hf.complete : (0 : A) = 1)
  let e := f ⟨0, hn⟩; have he : IsIdempotentElem e := hf.idem ⟨0, hn⟩
  have hloc0 : IsLocalRing he.Corner := hloc ⟨0, hn⟩
  let π := Ideal.Quotient.mk (Ring.jacobson A)
  have hπe_ne : π e ≠ 0 := fun h0 ↦
    (Ring.jacobson_lt_top he.Corner).ne (Ideal.eq_top_of_isUnit_mem _
      (he.mem_jacobson_corner_iff.mpr (Ideal.Quotient.eq_zero_iff_mem.mp h0)) isUnit_one)
  let eqvJ : (A ⧸ Ring.jacobson A) ≃+* (IsLocalRing.ResidueField R ⊗[R] A) :=
    (Ideal.quotEquivOfEq (jacobson_eq_maximalIdeal_map_of_isAzumaya R A)).trans
      (quotientMaximalIdealAlgEquivResidueField R A).toRingEquiv
  have _ : IsSimpleRing (A ⧸ Ring.jacobson A) := IsSimpleRing.of_ringEquiv eqvJ.symm
    ((IsAzumaya.isSimpleRing_iff_isField (R := IsLocalRing.ResidueField R)
      (A := IsLocalRing.ResidueField R ⊗[R] A)).mpr (Field.toIsField _))
  have hfull_mk : TwoSidedIdeal.span {π e} = ⊤ :=
    (eq_bot_or_eq_top (TwoSidedIdeal.span {π e})).resolve_left fun hbot ↦ hπe_ne <| by
      simpa using (hbot ▸ TwoSidedIdeal.subset_span rfl : π e ∈ (⊥ : TwoSidedIdeal _))
  have hfull : TwoSidedIdeal.span {e} = ⊤ :=
    (π.twoSidedIdeal_span_image_eq_top_iff Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]) {e}).mp (by simpa using hfull_mk)
  let iC : he.Corner →ₗ[R] A := ⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let rC : A →ₗ[R] he.Corner := ⟨⟨he.compress, he.compress_add⟩, he.compress_smul⟩
  have hfin : Module.Finite R he.Corner :=
    Module.Finite.of_surjective rC (Function.HasRightInverse.surjective ⟨iC, he.compress_val⟩)
  have _ : Module.Projective R he.Corner :=
    Module.Projective.of_split iC rC (LinearMap.ext he.compress_val)
  have hfree : Module.Free R he.Corner := Module.free_of_flat_of_isLocalRing
  have hpos : 0 < Module.finrank R he.Corner := by
    rw [Module.finrank_eq_card_chooseBasisIndex]
    have := (Module.Free.chooseBasis R he.Corner).index_nonempty
    exact Fintype.card_pos
  exact ⟨e, he, hfull, hloc0, hfin, hfree, hpos, he.isMoritaEquivalent_corner R hfull⟩

/-- **Residue-splitting descent**: over a Henselian local ring `R`, if `κ ⊗[R] A ≃ₐ[κ] M_n(κ)` for
`n ≥ 1`, then `A ≃ₐ[R] M_n(R)`. -/
theorem nonempty_algEquiv_matrix_of_residueField_split [HenselianLocalRing R] (n : ℕ) [NeZero n]
    (hsplit : Nonempty ((IsLocalRing.ResidueField R ⊗[R] A) ≃ₐ[IsLocalRing.ResidueField R]
      Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField R))) :
    Nonempty (A ≃ₐ[R] Matrix (Fin n) (Fin n) R) := by
  obtain ⟨φ₀⟩ := hsplit
  have _ : TauCeti.IsSemiperfectRing A := isSemiperfectRing_of_isAzumaya_of_henselianLocalRing R A
  let eqvJ : (A ⧸ Ring.jacobson A) ≃+* Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField R) :=
    ((Ideal.quotEquivOfEq (jacobson_eq_maximalIdeal_map_of_isAzumaya R A)).trans
      (quotientMaximalIdealAlgEquivResidueField R A).toRingEquiv).trans φ₀.toRingEquiv
  let i0 : Fin n := ⟨0, NeZero.pos n⟩
  let E0 : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField R) := Matrix.single i0 i0 1
  obtain ⟨e, he, hπe⟩ := TauCeti.IsSemiperfectRing.exists_isIdempotentElem_eq (eqvJ.symm E0)
    ((Matrix.isIdempotentElem_single_one i0).map eqvJ.symm)
  exact ⟨algEquivMatrixOfIdemSplit he φ₀ (by
    change eqvJ (Ideal.Quotient.mk (Ring.jacobson A) e) = E0
    rw [hπe, RingEquiv.apply_symm_apply])⟩

/-- Over a Henselian local ring `R`, `A ≃ₐ[R] M_n(R)` for some `n ≥ 1` iff its residue-field fiber
is isomorphic to `M_n(IsLocalRing.ResidueField R)` for some `n ≥ 1`. -/
theorem exists_algEquiv_matrix_iff_exists_matrix_residueField [HenselianLocalRing R] :
    (∃ (n : ℕ) (_ : NeZero n), Nonempty (A ≃ₐ[R] Matrix (Fin n) (Fin n) R)) ↔
      ∃ (n : ℕ) (_ : NeZero n),
        Nonempty ((IsLocalRing.ResidueField R ⊗[R] A) ≃ₐ[IsLocalRing.ResidueField R]
          Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField R)) := by
  let K := IsLocalRing.ResidueField R
  refine ⟨fun ⟨n, hn, ⟨e⟩⟩ ↦ ⟨n, hn, ⟨?_⟩⟩, fun ⟨n, hn, hsplit⟩ ↦
    ⟨n, hn, nonempty_algEquiv_matrix_of_residueField_split R A n hsplit⟩⟩
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e).trans
    ((TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv R K (Fin n) R).trans
      (AlgEquiv.mapMatrix (Algebra.TensorProduct.rid R K K)))

end LocalAndHenselianCorner

/-! ### 3. Triviality criteria and injectivity of the Azumaya-Brauer reduction map -/

section LocalReduction

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- Bundled scalar-extension group homomorphism from `AzumayaBrauerGroup R` over a local ring `R`
to the classical Brauer group `TauCeti.BrauerGroup (IsLocalRing.ResidueField R)` of the residue
field. -/
noncomputable def toResidueBrauerGroup :
    AzumayaBrauerGroup R →* BrauerGroup.{u, u} (IsLocalRing.ResidueField R) :=
  (AzumayaBrauerGroup.equivBrauerGroup (IsLocalRing.ResidueField R)).toMonoidHom.comp
    (AzumayaBrauerGroup.baseChange R (IsLocalRing.ResidueField R))

/-- Unfolding characterization of `toResidueBrauerGroup`. -/
theorem toResidueBrauerGroup_def :
    toResidueBrauerGroup R =
      (AzumayaBrauerGroup.equivBrauerGroup (IsLocalRing.ResidueField R)).toMonoidHom.comp
        (AzumayaBrauerGroup.baseChange R (IsLocalRing.ResidueField R)) :=
  (rfl)

/-- Evaluation of `toResidueBrauerGroup R` on a class `AzumayaBrauerGroup.mk A`. -/
@[simp, grind =]
theorem toResidueBrauerGroup_mk (A : AzumayaAlg.{u, u} R) :
    toResidueBrauerGroup R (AzumayaBrauerGroup.mk A) =
      TauCeti.BrauerGroup.mk (A.baseChange (IsLocalRing.ResidueField R)).toCSA := by
  rw [toResidueBrauerGroup_def, MonoidHom.comp_apply, AzumayaBrauerGroup.baseChange_mk,
    MulEquiv.coe_toMonoidHom, AzumayaBrauerGroup.equivBrauerGroup_mk]

end LocalReduction

section HenselianReduction

variable (R : Type u) [CommRing R] [HenselianLocalRing R]

private lemma exists_matrix_of_isBrauerTrivial_residueField {A : AzumayaAlg.{u, u} R}
    (htriv : TauCeti.IsBrauerTrivial (A.baseChange (IsLocalRing.ResidueField R)).toCSA) :
    ∃ (n : ℕ) (_ : NeZero n), Nonempty (A ≃ₐ[R] Matrix (Fin n) (Fin n) R) := by
  let K := IsLocalRing.ResidueField R
  have _ : IsSimpleRing (K ⊗[R] A) :=
    (IsAzumaya.isSimpleRing_iff_isField (R := K) (A := K ⊗[R] A)).mpr (Field.toIsField K)
  obtain ⟨n, ⟨φ₀⟩⟩ := (TauCeti.Algebra.isSplittingField_self_iff K (K ⊗[R] A)).mp
    (TauCeti.Algebra.isSplittingField_self_of_isBrauerTrivial K (K ⊗[R] A) htriv)
  have hn : NeZero n := ⟨by
    rintro rfl
    have : Nontrivial (K ⊗[R] A) :=
      (IsAzumaya.nontrivial_iff (R := K) (A := K ⊗[R] A)).mpr inferInstance
    exact not_subsingleton (K ⊗[R] A) φ₀.toEquiv.subsingleton⟩
  exact ⟨n, hn, nonempty_algEquiv_matrix_of_residueField_split R A n ⟨φ₀⟩⟩

variable {R} in
/-- Over a Henselian local ring `R`, `AzumayaBrauerGroup.mk A = 1` in `AzumayaBrauerGroup R` iff
the residue-field central simple algebra `(A.baseChange (IsLocalRing.ResidueField R)).toCSA` is
Brauer-trivial. -/
theorem azumayaBrauer_mk_eq_one_iff_isBrauerTrivial_residueField {A : AzumayaAlg.{u, u} R} :
    AzumayaBrauerGroup.mk A = 1 ↔
      TauCeti.IsBrauerTrivial (A.baseChange (IsLocalRing.ResidueField R)).toCSA := by
  refine ⟨fun h ↦ ?_, fun htriv ↦ ?_⟩
  · have himg := congrArg (toResidueBrauerGroup R) h
    rw [map_one, toResidueBrauerGroup_mk] at himg
    exact TauCeti.BrauerGroup.mk_eq_one_iff.mp himg
  · obtain ⟨n, _, ⟨e⟩⟩ := exists_matrix_of_isBrauerTrivial_residueField R htriv
    rw [AzumayaBrauerGroup.mk_eq_mk_of_algEquiv (A := A) (B := AzumayaAlg.matrix R n) e,
      AzumayaBrauerGroup.mk_matrix]

variable {R} in
/-- Over a Henselian local ring `R`, `AzumayaBrauerGroup.mk A = 1` in `AzumayaBrauerGroup R` iff
`A ≃ₐ[R] Matrix (Fin n) (Fin n) R` for some `n ≥ 1`. -/
theorem azumayaBrauer_mk_eq_one_iff_exists_matrix {A : AzumayaAlg.{u, u} R} :
    AzumayaBrauerGroup.mk A = 1 ↔
      ∃ (n : ℕ) (_ : NeZero n), Nonempty (A ≃ₐ[R] Matrix (Fin n) (Fin n) R) :=
  ⟨fun h ↦ exists_matrix_of_isBrauerTrivial_residueField R
    (azumayaBrauer_mk_eq_one_iff_isBrauerTrivial_residueField.mp h),
   fun ⟨n, _, ⟨e⟩⟩ ↦ by
     rw [AzumayaBrauerGroup.mk_eq_mk_of_algEquiv (A := A) (B := AzumayaAlg.matrix R n) e,
       AzumayaBrauerGroup.mk_matrix]⟩

variable {R} in
/-- Over a Henselian local ring `R`, `AzumayaBrauerGroup.mk A = 1` in `AzumayaBrauerGroup R` iff
`IsLocalRing.ResidueField R ⊗[R] A` is isomorphic to `M_n(IsLocalRing.ResidueField R)` (`n ≥ 1`). -/
theorem azumayaBrauer_mk_eq_one_iff_exists_matrix_residueField {A : AzumayaAlg.{u, u} R} :
    AzumayaBrauerGroup.mk A = 1 ↔ ∃ (n : ℕ) (_ : NeZero n),
      Nonempty ((IsLocalRing.ResidueField R ⊗[R] A) ≃ₐ[IsLocalRing.ResidueField R]
        Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField R)) :=
  azumayaBrauer_mk_eq_one_iff_exists_matrix.trans
    (exists_algEquiv_matrix_iff_exists_matrix_residueField R A)

variable {R} in
/-- Four-way `TFAE` triviality criterion for `A : AzumayaAlg.{u, u} R` over a Henselian local ring
`R`. -/
theorem azumayaBrauer_mk_eq_one_tfae (A : AzumayaAlg.{u, u} R) :
    List.TFAE [AzumayaBrauerGroup.mk A = 1,
      ∃ (n : ℕ) (_ : NeZero n), Nonempty (A ≃ₐ[R] Matrix (Fin n) (Fin n) R),
      TauCeti.IsBrauerTrivial (A.baseChange (IsLocalRing.ResidueField R)).toCSA,
      ∃ (n : ℕ) (_ : NeZero n),
        Nonempty ((IsLocalRing.ResidueField R ⊗[R] A) ≃ₐ[IsLocalRing.ResidueField R]
          Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField R))] := by
  tfae_have 1 ↔ 2 := azumayaBrauer_mk_eq_one_iff_exists_matrix
  tfae_have 1 ↔ 3 := azumayaBrauer_mk_eq_one_iff_isBrauerTrivial_residueField
  tfae_have 1 ↔ 4 := azumayaBrauer_mk_eq_one_iff_exists_matrix_residueField
  tfae_finish

/-- `(toResidueBrauerGroup R).ker = ⊥` over any Henselian local ring `R`. -/
@[simp, grind =]
theorem ker_toResidueBrauerGroup : (toResidueBrauerGroup R).ker = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  induction x using AzumayaBrauerGroup.inductionOn with
  | h A =>
    rw [MonoidHom.mem_ker, toResidueBrauerGroup_mk, TauCeti.BrauerGroup.mk_eq_one_iff] at hx
    exact (Subgroup.mem_bot).mpr (azumayaBrauer_mk_eq_one_iff_isBrauerTrivial_residueField.mpr hx)

/-- **Injectivity of the Azumaya-Brauer reduction map**: over a Henselian local ring `R`,
`AzumayaBrauerGroup R →* BrauerGroup (IsLocalRing.ResidueField R)` is injective. -/
theorem toResidueBrauerGroup_injective : Function.Injective (toResidueBrauerGroup R) :=
  (MonoidHom.ker_eq_bot_iff _).mp (ker_toResidueBrauerGroup R)

/-- Over a Henselian local ring `R`, `AzumayaBrauerGroup.baseChange R (IsLocalRing.ResidueField R)`
is injective. -/
theorem baseChange_residueField_injective :
    Function.Injective (AzumayaBrauerGroup.baseChange R (IsLocalRing.ResidueField R)) :=
  Function.Injective.of_comp
    (f := AzumayaBrauerGroup.equivBrauerGroup (IsLocalRing.ResidueField R))
    (toResidueBrauerGroup_injective R)

/-- `(AzumayaBrauerGroup.baseChange R (IsLocalRing.ResidueField R)).ker = ⊥` over any Henselian
local ring `R` (simp-scoped in `PaperLib.RingTheory.Henselian`). -/
@[scoped simp, scoped grind =]
theorem ker_baseChange_residueField :
    (AzumayaBrauerGroup.baseChange R (IsLocalRing.ResidueField R)).ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff _).mpr (baseChange_residueField_injective R)

end HenselianReduction

/-! ### 4. Strict Henselian vanishing and equal-rank isomorphism rigidity -/

section SeparablyClosedAndRigidity

/-- **Strict Henselian Brauer vanishing**: over a Henselian local ring `R` with separably closed
residue field (`[IsSepClosed (IsLocalRing.ResidueField R)]`), `AzumayaBrauerGroup R` is trivial. -/
theorem subsingleton_azumayaBrauerGroup_of_isSepClosed_residueField (R : Type u) [CommRing R]
    [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)] :
    Subsingleton (AzumayaBrauerGroup R) := by
  let K := IsLocalRing.ResidueField R
  have : Subsingleton (BrauerGroup.{u, u} K) :=
    TauCeti.subsingleton_brauerGroup_of_forall_isSplittingField K fun A ↦
      TauCeti.Algebra.isSplittingField_of_isSepClosed K A K
  exact (toResidueBrauerGroup_injective R).subsingleton

/-- Over a strictly Henselian local ring `R`, every Azumaya `R`-algebra `A` is `R`-algebra
isomorphic to `Matrix (Fin n) (Fin n) R` for some `n ≥ 1`. -/
theorem exists_algEquiv_matrix_of_isSepClosed_residueField (R : Type u) [CommRing R]
    [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (A : Type v) [Ring A] [Algebra R A] [IsAzumaya R A] :
    ∃ (n : ℕ) (_ : NeZero n), Nonempty (A ≃ₐ[R] Matrix (Fin n) (Fin n) R) := by
  let K := IsLocalRing.ResidueField R
  have : IsSimpleRing (K ⊗[R] A) :=
    (IsAzumaya.isSimpleRing_iff_isField (R := K) (A := K ⊗[R] A)).mpr (Field.toIsField K)
  obtain ⟨n, hn, -, hsplit⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isSepClosed K (K ⊗[R] A)
  exact ⟨n, hn, nonempty_algEquiv_matrix_of_residueField_split R A n hsplit⟩

variable {R : Type u} [CommRing R]

/-- Over a local ring `R`, Azumaya `R`-algebras `A` and `B` have equal finite free `R`-rank iff
their residue-field fibers have equal `IsLocalRing.ResidueField R`-dimension. -/
theorem finrank_eq_iff_finrank_residueField_baseChange_eq [IsLocalRing R]
    (A : Type v) (B : Type w) [Ring A] [Algebra R A] [IsAzumaya R A]
    [Ring B] [Algebra R B] [IsAzumaya R B] :
    Module.finrank R A = Module.finrank R B ↔
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] A) =
        Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] B) := by
  have _ : Module.Free R A := moduleFree_of_isAzumaya_of_isLocalRing R A
  have _ : Module.Free R B := moduleFree_of_isAzumaya_of_isLocalRing R B
  rw [Module.finrank_baseChange, Module.finrank_baseChange]

private lemma mem_map_smul_top_of_one_tmul_eq_zero [IsLocalRing R]
    (S : Type*) [Ring S] [Algebra R S]
    (N : Type*) [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    {x : N} (hx : (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] x = 0) :
    x ∈ ((IsLocalRing.maximalIdeal R).map (algebraMap R S)) • (⊤ : Submodule S N) := by
  have hker_map : RingHom.ker (algebraMap R (IsLocalRing.ResidueField R)) =
      IsLocalRing.maximalIdeal R := by
    ext r
    simp [RingHom.mem_ker, IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]
  have hker := TensorProduct.ker_mk_one_of_surjective (M := N)
    (S := IsLocalRing.ResidueField R)
    (IsLocalRing.ResidueField.algebraMap_eq (R := R) ▸ IsLocalRing.residue_surjective)
  have hmem : x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R N) := by
    rw [← hker_map, ← hker]
    exact hx
  exact Submodule.smul_induction_on hmem
    (fun r hr n _ ↦ by
      rw [← algebraMap_smul S r n]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) Submodule.mem_top)
    (fun _ _ ↦ add_mem)

private lemma nonempty_algEquiv_of_tensorOp_matrix [HenselianLocalRing R]
    (A B : Type u) [Ring A] [Algebra R A] [IsAzumaya R A]
    [Ring B] [Algebra R B] [IsAzumaya R B] {d m : ℕ} [NeZero m]
    (hdA : Module.finrank R A = d) (hdB : Module.finrank R B = d)
    (Φ : A ⊗[R] Bᵐᵒᵖ ≃ₐ[R] Matrix (Fin m) (Fin m) R) : Nonempty (A ≃ₐ[R] B) := by
  let K := IsLocalRing.ResidueField R
  have _ : Module.Free R A := moduleFree_of_isAzumaya_of_isLocalRing R A
  have _ : Module.Free R B := moduleFree_of_isAzumaya_of_isLocalRing R B
  have _ : Module.Free R Bᵐᵒᵖ := moduleFree_of_isAzumaya_of_isLocalRing R Bᵐᵒᵖ
  -- Step 1: Match `R`-ranks (`d = m`) by comparing `K`-dimensions of `K ⊗[R] (A ⊗[R] Bᵐᵒᵖ)`.
  have hdm : d = m := by
    let eLHS : K ⊗[R] (A ⊗[R] Bᵐᵒᵖ) ≃ₐ[K] (K ⊗[R] A) ⊗[K] (K ⊗[R] B)ᵐᵒᵖ :=
      (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R K A Bᵐᵒᵖ).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl
          (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv R K B))
    have hrk1 : Module.finrank K (K ⊗[R] (A ⊗[R] Bᵐᵒᵖ)) = d * d := by
      rw [eLHS.toLinearEquiv.finrank_eq, Module.finrank_tensorProduct,
        LinearEquiv.finrank_eq (MulOpposite.opLinearEquiv K).symm, Module.finrank_baseChange,
        Module.finrank_baseChange, hdA, hdB]
    have hrk2 : Module.finrank K (K ⊗[R] (A ⊗[R] Bᵐᵒᵖ)) = m * m := by
      rw [(Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) Φ).toLinearEquiv.finrank_eq,
        Module.finrank_tensorProduct, Module.finrank_self, one_mul, Module.finrank_matrix,
        Fintype.card_fin, Module.finrank_self, mul_one]
    exact Nat.mul_self_inj.mp (hrk1.symm.trans hrk2)
  subst hdm
  -- Step 2: View `M := Fin d → R` as a finite projective left `S := Bᵐᵒᵖ`-module via `Φ`.
  let Ψ : A ⊗[R] Bᵐᵒᵖ ≃ₐ[R] Module.End R (Fin d → R) := Φ.trans Matrix.toLinAlgEquiv'
  let S : Type u := Bᵐᵒᵖ
  let ψB : S →ₐ[R] Module.End R (Fin d → R) := Ψ.toAlgHom.comp Algebra.TensorProduct.includeRight
  let _ : Module S (Fin d → R) := Module.compHom (Fin d → R) ψB.toRingHom
  have : IsScalarTower R S (Fin d → R) := ⟨fun r b x ↦ by
    change ψB (r • b) x = r • (ψB b x); rw [map_smul, LinearMap.smul_apply]⟩
  have _ : Module.Projective S (Fin d → R) :=
    projective_of_isAzumaya_of_projective_base (R := R) S (Fin d → R)
  have _ : Module.Finite S (Fin d → R) := Module.Finite.of_restrictScalars_finite R S (Fin d → R)
  -- Step 3: Lift a `K ⊗[R] S`-isomorphism `(K ⊗[R] M) ≃ (K ⊗[R] S)` to `M ≃ₗ[S] S`.
  let ρM : (K ⊗[R] S) →ₐ[K] Module.End K (K ⊗[R] (Fin d → R)) :=
    (LinearMap.baseChangeEndAlgEquiv R K (Fin d → R)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K K) (Algebra.lsmul R R (Fin d → R)))
  let M_KS := K ⊗[R] (Fin d → R)
  let _ : Module (K ⊗[R] S) M_KS := Module.compHom M_KS ρM.toRingHom
  have : IsScalarTower K (K ⊗[R] S) M_KS := ⟨fun k z w ↦ by
    change ρM (k • z) w = k • (ρM z w); rw [map_smul, LinearMap.smul_apply]⟩
  have : IsSimpleRing (K ⊗[R] S) :=
    (IsAzumaya.isSimpleRing_iff_isField (R := K) (A := K ⊗[R] S)).mpr (Field.toIsField K)
  have hrk_eq : Module.finrank K M_KS = Module.finrank K (K ⊗[R] S) := by
    change Module.finrank K (K ⊗[R] (Fin d → R)) = Module.finrank K (K ⊗[R] S)
    rw [Module.finrank_baseChange, Module.finrank_baseChange, Module.finrank_pi_fintype,
      LinearEquiv.finrank_eq (MulOpposite.opLinearEquiv R).symm, hdB]
    simp [Module.finrank_self]
  obtain ⟨eKS⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq K (R := K ⊗[R] S)
    (M := M_KS) (N := K ⊗[R] S) hrk_eq
  let incS : S →ₐ[R] (K ⊗[R] S) := Algebra.TensorProduct.includeRight
  let _ : Module S M_KS := Module.compHom M_KS (ρM.toRingHom.comp incS.toRingHom)
  let _ : Module S (K ⊗[R] S) := Module.compHom (K ⊗[R] S) incS.toRingHom
  let πM : (Fin d → R) →ₗ[S] M_KS := ⟨⟨TensorProduct.mk R K _ 1, map_add _⟩, fun s v ↦ by
    change (1 : K) ⊗ₜ[R] (s • v) =
      LinearMap.baseChangeEndAlgEquiv R K (Fin d → R)
        (1 ⊗ₜ[R] Algebra.lsmul R R (Fin d → R) s) (1 ⊗ₜ[R] v)
    rw [LinearMap.baseChangeEndAlgEquiv_tmul_apply, one_mul]; rfl⟩
  let πS : S →ₗ[S] (K ⊗[R] S) := ⟨⟨TensorProduct.mk R K S 1, map_add _⟩, fun s₁ s₂ ↦ by
    change (1 : K) ⊗ₜ[R] (s₁ * s₂) = ((1 : K) ⊗ₜ[R] s₁) * ((1 : K) ⊗ₜ[R] s₂)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]⟩
  let eS : M_KS ≃ₗ[S] (K ⊗[R] S) :=
    { toFun := eKS
      invFun := eKS.symm
      left_inv := eKS.left_inv
      right_inv := eKS.right_inv
      map_add' := eKS.map_add
      map_smul' := fun s z ↦ eKS.map_smul ((1 : K) ⊗ₜ[R] s) z }
  have hJ : (IsLocalRing.maximalIdeal R).map (algebraMap R S) ≤ Ring.jacobson S :=
    (jacobson_eq_maximalIdeal_map_of_isAzumaya R S).symm.le
  have hcovM : TauCeti.IsProjectiveCover (eS.toLinearMap ∘ₗ πM) :=
    { projective := ‹_›
      surjective := eS.surjective.comp
        (TensorProduct.mk_surjective R _ K IsLocalRing.residue_surjective)
      isSuperfluous_ker := TauCeti.isSuperfluous_of_le_jacobson fun x hx ↦
        Ring.jacobson_smul_top_le S _ <| Submodule.smul_mono hJ le_rfl <|
          mem_map_smul_top_of_one_tmul_eq_zero S _ (eS.injective (hx.trans (map_zero eS).symm)) }
  have hcovS : TauCeti.IsProjectiveCover πS :=
    { projective := inferInstance
      surjective := TensorProduct.mk_surjective R S K IsLocalRing.residue_surjective
      isSuperfluous_ker := TauCeti.isSuperfluous_of_le_jacobson fun x hx ↦
        Ring.jacobson_smul_top_le S S <| Submodule.smul_mono hJ le_rfl <|
          mem_map_smul_top_of_one_tmul_eq_zero S S hx }
  obtain ⟨eMS, -⟩ := hcovM.exists_linearEquiv hcovS
  -- Step 4: Turn the `S`-commuting `A`-action on `M ≃ₗ[S] S` into `α : A ≃ₐ[R] B`.
  let v₀ : Fin d → R := eMS.symm 1
  have hv₀_smul : ∀ (a : A) (y : S), Ψ (a ⊗ₜ[R] 1) (y • v₀) = y • Ψ (a ⊗ₜ[R] 1) v₀ := fun a y ↦ by
    change (Ψ (a ⊗ₜ[R] 1) * Ψ (1 ⊗ₜ[R] y)) v₀ = (Ψ (1 ⊗ₜ[R] y) * Ψ (a ⊗ₜ[R] 1)) v₀
    rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, one_mul, mul_one]
  let α : A →ₐ[R] B := AlgHom.mk'
    { toFun := fun a ↦ (eMS (Ψ (a ⊗ₜ[R] 1) v₀)).unop
      map_one' := by
        change (eMS (Ψ (1 : A ⊗[R] S) v₀)).unop = 1
        rw [map_one, one_apply_eq_self, eMS.apply_symm_apply, unop_one]
      map_mul' := fun a₁ a₂ ↦ by
        have ha12 : (a₁ * a₂) ⊗ₜ[R] (1 : S) = (a₁ ⊗ₜ[R] 1) * (a₂ ⊗ₜ[R] 1) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        have hy2 : Ψ (a₂ ⊗ₜ[R] 1) v₀ = eMS (Ψ (a₂ ⊗ₜ[R] 1) v₀) • v₀ := by
          dsimp only [v₀]; rw [← eMS.symm.map_smul, smul_eq_mul, mul_one, eMS.symm_apply_apply]
        have hstep : Ψ ((a₁ * a₂) ⊗ₜ[R] 1) v₀ = eMS (Ψ (a₂ ⊗ₜ[R] 1) v₀) • Ψ (a₁ ⊗ₜ[R] 1) v₀ := by
          rw [ha12, map_mul, mul_apply_eq_comp]; conv_lhs => rw [hy2]
          exact hv₀_smul a₁ (eMS (Ψ (a₂ ⊗ₜ[R] 1) v₀))
        rw [hstep, eMS.map_smul, smul_eq_mul, unop_mul]
      map_zero' := by simp
      map_add' := fun _ _ ↦ by
        rw [TensorProduct.add_tmul, map_add, LinearMap.add_apply, map_add, unop_add] }
    fun r a ↦ by
      dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply,
        ← algebraMap_smul S r, eMS.map_smul, algebraMap_smul, unop_smul]
  exact ⟨algEquivOfFinrankEq α (hdA.trans hdB.symm)⟩

/-- **Isomorphism rigidity for equal-rank Azumaya algebras over a Henselian local ring**: two
Azumaya `R`-algebras `A, B : Type u` over a Henselian local ring `R` satisfying
`Module.finrank R A = Module.finrank R B` are isomorphic as `R`-algebras iff their residue-field
fibers are isomorphic as `IsLocalRing.ResidueField R`-algebras. -/
theorem nonempty_algEquiv_iff_residueField_baseChange [HenselianLocalRing R]
    (A B : Type u) [Ring A] [Algebra R A] [IsAzumaya R A]
    [Ring B] [Algebra R B] [IsAzumaya R B] (hrank : Module.finrank R A = Module.finrank R B) :
    Nonempty (A ≃ₐ[R] B) ↔
      Nonempty ((IsLocalRing.ResidueField R ⊗[R] A) ≃ₐ[IsLocalRing.ResidueField R]
        (IsLocalRing.ResidueField R ⊗[R] B)) := by
  let K := IsLocalRing.ResidueField R
  refine ⟨fun ⟨e⟩ ↦ ⟨Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e⟩, fun ⟨e₀⟩ ↦ ?_⟩
  let AzA : AzumayaAlg.{u, u} R := AzumayaAlg.of R A
  let AzB : AzumayaAlg.{u, u} R := AzumayaAlg.of R B
  have hAB : AzumayaBrauerGroup.mk AzA = AzumayaBrauerGroup.mk AzB :=
    baseChange_residueField_injective R (by
      rw [AzumayaBrauerGroup.baseChange_mk, AzumayaBrauerGroup.baseChange_mk]
      exact AzumayaBrauerGroup.mk_eq_mk_of_algEquiv e₀)
  have hTensor1 : AzumayaBrauerGroup.mk (AzumayaAlg.tensorProduct AzA AzB.op) = 1 := by
    rw [AzumayaBrauerGroup.mk_tensorProduct, AzumayaBrauerGroup.mk_op, hAB, mul_inv_cancel]
  obtain ⟨m, _, ⟨Φ⟩⟩ := azumayaBrauer_mk_eq_one_iff_exists_matrix.mp hTensor1
  exact nonempty_algEquiv_of_tensorOp_matrix A B rfl hrank.symm Φ

end SeparablyClosedAndRigidity

/-! ### 5. Concrete Azumaya-Brauer witnesses over `ℝ⟦X⟧` and `ℂ⟦X⟧` -/

section PowerSeriesWitnesses

private noncomputable def quaternionBaseChangeEquiv (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] : S ⊗[R] ℍ[R] ≃ₐ[S] ℍ[S] :=
  (TauCeti.QuaternionAlgebra.baseChangeTwoParams R S (-1) (-1)).trans
    (AlgEquiv.cast (A := fun t ↦ ℍ[S, t, t]) (by rw [map_neg, map_one]))

/-- For any field `K` in which `2` is invertible, `ℍ[K⟦X⟧]` is an Azumaya `K⟦X⟧`-algebra. -/
theorem isAzumaya_quaternion_powerSeries (K : Type*) [Field K] [Invertible (2 : K)] :
    IsAzumaya K⟦X⟧ ℍ[K⟦X⟧] := by
  have : IsSimpleRing ℍ[K] := TauCeti.QuaternionAlgebra.instIsSimpleRing (-1 : Kˣ) (-1 : Kˣ)
  let _ : IsAzumaya K ℍ[K] := IsSimpleRing.isAzumaya K ℍ[K]
  exact IsAzumaya.of_AlgEquiv K⟦X⟧ (K⟦X⟧ ⊗[K] ℍ[K]) ℍ[K⟦X⟧] (quaternionBaseChangeEquiv K K⟦X⟧)

/-- Hamilton's quaternion algebra `ℍ[ℝ⟦X⟧]` bundled as an Azumaya `ℝ⟦X⟧`-algebra. -/
noncomputable abbrev realPowerSeriesQuaternion : AzumayaAlg.{0, 0} ℝ⟦X⟧ :=
  let _ : IsAzumaya ℝ⟦X⟧ ℍ[ℝ⟦X⟧] := isAzumaya_quaternion_powerSeries ℝ
  AzumayaAlg.of ℝ⟦X⟧ ℍ[ℝ⟦X⟧]

/-- The Azumaya-Brauer class `[ℍ[ℝ⟦X⟧]]_Az` in `AzumayaBrauerGroup ℝ⟦X⟧` is nontrivial (`≠ 1`). -/
theorem mk_realPowerSeriesQuaternion_ne_one :
    AzumayaBrauerGroup.mk realPowerSeriesQuaternion ≠ 1 := fun h1 ↦ by
  let _ : IsAzumaya ℝ ℍ[ℝ] := isAzumaya_quaternion_real
  let _ : IsAzumaya ℝ⟦X⟧ ℍ[ℝ⟦X⟧] := isAzumaya_quaternion_powerSeries ℝ
  let _ : Algebra ℝ⟦X⟧ ℝ := PowerSeries.constantCoeff.toAlgebra
  have himg := congrArg (AzumayaBrauerGroup.baseChange ℝ⟦X⟧ ℝ) h1
  rw [map_one, AzumayaBrauerGroup.baseChange_mk] at himg
  exact AzumayaBrauerGroup.mk_realQuaternion_ne_one
    ((AzumayaBrauerGroup.mk_eq_mk_of_algEquiv (quaternionBaseChangeEquiv ℝ⟦X⟧ ℝ)).symm.trans himg)

/-- The Azumaya-Brauer class `[ℍ[ℝ⟦X⟧]]_Az` has exact order `2` in `AzumayaBrauerGroup ℝ⟦X⟧`. -/
@[grind =]
theorem orderOf_mk_realPowerSeriesQuaternion :
    orderOf (AzumayaBrauerGroup.mk realPowerSeriesQuaternion) = 2 := by
  let _ : IsAzumaya ℝ⟦X⟧ ℍ[ℝ⟦X⟧] := isAzumaya_quaternion_powerSeries ℝ
  set x := AzumayaBrauerGroup.mk realPowerSeriesQuaternion
  have hinv : x⁻¹ = x := by
    rw [← AzumayaBrauerGroup.mk_op]
    exact AzumayaBrauerGroup.mk_eq_mk_of_algEquiv
      (A := realPowerSeriesQuaternion.op) (B := realPowerSeriesQuaternion)
      Quaternion.starAe.symm
  have hsq : x ^ 2 = 1 := by
    calc x ^ 2 = x * x := sq x
      _ = x⁻¹ * x := by nth_rw 1 [← hinv]
      _ = 1 := inv_mul_cancel x
  exact orderOf_eq_prime hsq mk_realPowerSeriesQuaternion_ne_one

/-- `AzumayaBrauerGroup ℝ⟦X⟧` is nontrivial. -/
theorem nontrivial_azumayaBrauerGroup_powerSeries_real : Nontrivial (AzumayaBrauerGroup ℝ⟦X⟧) :=
  ⟨⟨AzumayaBrauerGroup.mk realPowerSeriesQuaternion, 1, mk_realPowerSeriesQuaternion_ne_one⟩⟩

/-- Hamilton's quaternion algebra `ℍ[ℝ⟦X⟧]` over `ℝ⟦X⟧` is a noncommutative local ring. -/
theorem isLocalRing_quaternion_powerSeries_real : IsLocalRing ℍ[ℝ⟦X⟧] := by
  let _ : IsAzumaya ℝ⟦X⟧ ℍ[ℝ⟦X⟧] := isAzumaya_quaternion_powerSeries ℝ
  let _ : Algebra ℝ⟦X⟧ ℝ := PowerSeries.constantCoeff.toAlgebra
  let resToR : IsLocalRing.ResidueField ℝ⟦X⟧ ≃ₐ[ℝ⟦X⟧] ℝ :=
    { PowerSeries.residueFieldOfPowerSeries with commutes' := fun _ ↦ rfl }
  let eqvH : (ℍ[ℝ⟦X⟧] ⧸ Ring.jacobson ℍ[ℝ⟦X⟧]) ≃+* ℍ[ℝ] :=
    ((Ideal.quotEquivOfEq (jacobson_eq_maximalIdeal_map_of_isAzumaya ℝ⟦X⟧ ℍ[ℝ⟦X⟧])).trans
      (quotientMaximalIdealAlgEquivResidueField ℝ⟦X⟧ ℍ[ℝ⟦X⟧]).toRingEquiv).trans
      (((Algebra.TensorProduct.congr resToR
        (AlgEquiv.refl : ℍ[ℝ⟦X⟧] ≃ₐ[ℝ⟦X⟧] ℍ[ℝ⟦X⟧])).toRingEquiv).trans
        (quaternionBaseChangeEquiv ℝ⟦X⟧ ℝ).toRingEquiv)
  have : IsLocalRing ℍ[ℝ] :=
    { isUnit_or_isUnit_of_add_one := fun {a _} hab ↦ by
        by_cases ha : a = 0
        · subst ha; rw [zero_add] at hab; exact Or.inr (hab ▸ isUnit_one)
        · exact Or.inl (IsUnit.mk0 a ha) }
  have : Nontrivial (ℍ[ℝ⟦X⟧] ⧸ Ring.jacobson ℍ[ℝ⟦X⟧]) := eqvH.symm.injective.nontrivial
  have : IsLocalRing (ℍ[ℝ⟦X⟧] ⧸ Ring.jacobson ℍ[ℝ⟦X⟧]) :=
    IsLocalRing.of_surjective' eqvH.symm.toRingHom eqvH.symm.surjective
  exact (Ideal.Quotient.mk (Ring.jacobson ℍ[ℝ⟦X⟧])).domain_isLocalRing

/-- `ℍ[ℝ⟦X⟧]` is not isomorphic to `Matrix (Fin 2) (Fin 2) ℝ⟦X⟧` as an `ℝ⟦X⟧`-algebra. -/
theorem not_nonempty_algEquiv_quaternion_matrix_two_powerSeries_real :
    ¬ Nonempty (ℍ[ℝ⟦X⟧] ≃ₐ[ℝ⟦X⟧] Matrix (Fin 2) (Fin 2) ℝ⟦X⟧) := fun ⟨e⟩ ↦
  mk_realPowerSeriesQuaternion_ne_one
    (azumayaBrauer_mk_eq_one_iff_exists_matrix.mpr ⟨2, inferInstance, ⟨e⟩⟩)

/-- Over the strictly Henselian ring `ℂ⟦X⟧`, `AzumayaBrauerGroup ℂ⟦X⟧` is trivial. -/
theorem subsingleton_azumayaBrauerGroup_powerSeries_complex :
    Subsingleton (AzumayaBrauerGroup ℂ⟦X⟧) := by
  have : IsSepClosed (IsLocalRing.ResidueField ℂ⟦X⟧) :=
    IsSepClosed.of_ringEquiv (PowerSeries.residueFieldOfPowerSeries (k := ℂ)).symm
  exact subsingleton_azumayaBrauerGroup_of_isSepClosed_residueField ℂ⟦X⟧

/-- Over the strictly Henselian ring `ℂ⟦X⟧`, `ℍ[ℂ⟦X⟧] ≃ₐ[ℂ⟦X⟧] Matrix (Fin 2) (Fin 2) ℂ⟦X⟧`. -/
theorem nonempty_algEquiv_quaternion_matrix_two_powerSeries_complex :
    Nonempty (ℍ[ℂ⟦X⟧] ≃ₐ[ℂ⟦X⟧] Matrix (Fin 2) (Fin 2) ℂ⟦X⟧) := by
  let _ : IsAzumaya ℂ⟦X⟧ ℍ[ℂ⟦X⟧] := isAzumaya_quaternion_powerSeries ℂ
  have : IsSepClosed (IsLocalRing.ResidueField ℂ⟦X⟧) :=
    IsSepClosed.of_ringEquiv (PowerSeries.residueFieldOfPowerSeries (k := ℂ)).symm
  obtain ⟨n, _, ⟨e⟩⟩ := exists_algEquiv_matrix_of_isSepClosed_residueField ℂ⟦X⟧ ℍ[ℂ⟦X⟧]
  have hrkM : Module.finrank ℂ⟦X⟧ ℍ[ℂ⟦X⟧] = n * n := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
      mul_one]
  have hn2 : n = 2 := Nat.mul_self_inj.mp (hrkM.symm.trans (Quaternion.finrank_eq_four (R := ℂ⟦X⟧)))
  subst hn2; exact ⟨e⟩

end PowerSeriesWitnesses

end PaperLib.RingTheory.Henselian
