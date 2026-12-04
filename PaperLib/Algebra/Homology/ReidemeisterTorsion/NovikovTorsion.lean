/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.Algebra.Homology.ModuleCat.HomotopyCofiber
public import TauCeti.GroupTheory.OrderOfElement.Basic
public import TauCeti.RingTheory.NovikovSeries.Examples.PartialAcyclicity
public import TauCeti.RingTheory.NovikovSeries.Norm
public import TauCeti.RingTheory.NovikovSeries.OrbitZeta.Basic
public import TauCeti.RingTheory.NovikovSeries.TorsionClass

import TauCeti.Algebra.Homology.ModuleCat.Finrank
import TauCeti.Algebra.Homology.ReidemeisterTorsion.MappingCone
import TauCeti.RingTheory.NovikovSeries.LogDet
import TauCeti.RingTheory.NovikovSeries.OrbitZeta.Norm
import TauCeti.RingTheory.NovikovSeries.OrbitZeta.ReturnMap

/-!
# Signed-Monomial Torsion Classes, Novikov Torsion, and the Hutchings--Lee Zeta Product

This module develops signed-monomial Reidemeister torsion classes for based chain complexes over
fields, group rings, and Novikov rings, proves the injective comparison between group-ring and
Novikov componentwise torsion classes in total quotient rings, establishes the finite-cover norm
law, Euler product formulas, linearized return-map formulas, and trace--determinant cancellation
for the Hutchings--Lee torsion--zeta invariant, and exhibits concrete partial-acyclicity and
three-way trichotomy witnesses over $\mathrm{Nov}(\mathbb{Z}, \mathbb{Z}/2\mathbb{Z}, 0)$.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.HomologicalComplex.componentwiseReidemeisterTorsionClass`,
  `PaperLib.HomologicalComplex.reidemeisterTorsionClass`: signed-monomial componentwise and field
  Reidemeister torsion classes of based `ℤ`-graded chain complexes.
* `PaperLib.HomologicalComplex.groupRingReidemeisterTorsionClass`,
  `PaperLib.HomologicalComplex.novikovReidemeisterTorsionClass`,
  `PaperLib.HomologicalComplex.novikovSeriesReidemeisterTorsionClass`: group-ring and Novikov
  componentwise Reidemeister torsion classes in reduced Artinian quotient algebras.
* `PaperLib.NovikovSeries.torsionZetaProduct`, `PaperLib.NovikovSeries.torsionZetaClass`:
  the Hutchings--Lee torsion--zeta product `τ * ζ` and its signed-monomial torsion class.
* `PaperLib.NovikovSeries.PartialAcyclicityExample.novikovTorsionClass`,
  `PaperLib.NovikovSeries.PartialAcyclicityExample.ratProdDeckUnitsHom`,
  `PaperLib.NovikovSeries.PartialAcyclicityExample.ratProdTorsionClass`: explicit torsion-class
  and deck-unit constructions over `Nov(ℤ, ZMod 2, 0)` and `ℚ × ℚ`.

## Main results

* `PaperLib.ReidemeisterTorsion.neg_one_mem_signedMonomialSubgroup`,
  `PaperLib.TorsionClass.mk_neg_one`, `PaperLib.TorsionClass.isUnit_mk_iff`,
  `PaperLib.TorsionClass.mk_finprod_of_mem_signedMonomialSubgroup`,
  `PaperLib.TorsionClass.mk_finprod_neg_one_pow`,
  `PaperLib.TorsionClass.mk_finprod_neg_one_pow_mul`: sign, unit, and finite-product laws in
  `TauCeti.TorsionClass`.
* `PaperLib.HomologicalComplex.componentwiseReidemeisterTorsionClass_eq_zero_iff`,
  `PaperLib.HomologicalComplex.isUnit_componentwiseReidemeisterTorsionClass_iff`,
  `PaperLib.HomologicalComplex.componentwiseReidemeisterTorsionClass_id`,
  `PaperLib.HomologicalComplex.map_componentwiseReidemeisterTorsionClass`,
  `PaperLib.HomologicalComplex.componentwiseReidemeisterTorsionClass_eq_of_toMatrix_eq`:
  acyclicity detection, field specialization, and naturality of componentwise torsion classes.
* `PaperLib.HomologicalComplex.reidemeisterTorsionClass_eq_zero_iff`,
  `PaperLib.HomologicalComplex.isUnit_reidemeisterTorsionClass_iff`,
  `PaperLib.HomologicalComplex.reidemeisterTorsionClass_eq_of_mem_signedMonomialSubgroup`,
  `PaperLib.HomologicalComplex.reidemeisterTorsionClass_reindex`,
  `PaperLib.HomologicalComplex.reidemeisterTorsionClass_unitsSMul`,
  `PaperLib.HomologicalComplex.reidemeisterTorsionClass_shift`,
  `PaperLib.HomologicalComplex.reidemeisterTorsionClass_homotopyCofiber`,
  `PaperLib.HomologicalComplex.reidemeisterTorsionClass_eq_mul_of_quasiIso`:
  basis-change invariance and sign-free mapping-cone formulas over fields.
* `PaperLib.HomologicalComplex.torsionClassOfAddMonoidAlgebra_groupRingReidemeisterTorsionClass`,
  `PaperLib.HomologicalComplex.novikovReidemeisterTorsionClass_eq_iff`: injective comparison
  between group-ring and Novikov torsion classes in total quotient rings.
* `PaperLib.NovikovSeries.torsionZetaClass_eq_mul`,
  `PaperLib.NovikovSeries.algebraNorm_orbitZeta_liftClass`,
  `PaperLib.NovikovSeries.algebraNorm_torsionZetaProduct_orbitZeta`,
  `PaperLib.NovikovSeries.torsionZetaProduct_orbitZeta_eq_mul_eulerProduct`,
  `PaperLib.NovikovSeries.torsionZetaProduct_orbitZeta_returnMap_eq_mul_eulerProduct`,
  `PaperLib.NovikovSeries.torsionZetaProduct_orbitZeta_returnMap_eq_mul_eulerProduct_finrank`,
  `PaperLib.NovikovSeries.summable_trace_mul_pow_of_mem_posIdeal`,
  `PaperLib.NovikovSeries.torsionZetaProduct_exp_tsum_trace_aeval_charpolyRev`,
  `PaperLib.NovikovSeries.torsionZetaClass_exp_tsum_trace_aeval_charpolyRev`: finite-cover
  norm compatibility, Euler product and return-map formulas, and matrix-pencil cancellation for
  the Hutchings--Lee invariant.
* `PaperLib.NovikovSeries.PartialAcyclicityExample.novikovTorsionClass_ne_zero`,
  `PaperLib.NovikovSeries.PartialAcyclicityExample.not_isUnit_novikovTorsionClass`,
  `PaperLib.NovikovSeries.PartialAcyclicityExample.ratProdTorsionClass_ne_zero`,
  `PaperLib.NovikovSeries.PartialAcyclicityExample.not_isUnit_ratProdTorsionClass`,
  `PaperLib.NovikovSeries.PartialAcyclicityExample.exists_novikovTorsionClass_trichotomy`:
  partial-acyclicity and three-way unit / nonzero-non-unit / zero witnesses over
  `Nov(ℤ, ZMod 2, 0)`.

## References

* [M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geometry & Topology 3 (1999), 369--396, doi:10.2140/gt.1999.3.369,
  Sections 1--2.][hutchings_lee_1999]
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Mathematicum 14 (2002),
  Section 2.
* V. Turaev, *Introduction to Combinatorial Torsions*, Birkhäuser, Basel (2001), Chapter I,
  Sections 2--3, ISBN 3-7643-6403-3.
* [H. Cartan and S. Eilenberg, *Homological Algebra*][cartan-eilenberg-1956] (1956), Princeton
  University Press, Princeton, NJ, Ch. IV--V, MR77480.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Ch. 8, MR242802.

## Tags

reidemeister torsion, torsion class, novikov ring, orbit zeta function, hutchings-lee invariant
-/

public section

noncomputable section

open CategoryTheory Filter Module Polynomial

namespace PaperLib

/-! ### Signed-monomial unit and finite-product lemmas in `TorsionClass` -/

namespace ReidemeisterTorsion
section SignedMonomial

open TauCeti

variable {G A : Type*} [Group G] [CommRing A] (m : G →* Aˣ)

/-- `-1` belongs to the signed deck-monomial subgroup for every deck homomorphism `m`. -/
theorem neg_one_mem_signedMonomialSubgroup : (-1 : Aˣ) ∈ signedMonomialSubgroup m := by
  rw [mem_signedMonomialSubgroup]
  exact ⟨1, Or.inr (by simp)⟩

end SignedMonomial
end ReidemeisterTorsion

namespace TorsionClass
section SignedMonomial

open TauCeti TauCeti.TorsionClass

variable {G A : Type*} [Group G] [CommRing A] (m : G →* Aˣ)

private theorem mk_of_mem_signedMonomialSubgroup {u : Aˣ} (hu : u ∈ signedMonomialSubgroup m) :
    mk m (u : A) = 1 := by
  rw [← map_one (mk m)]
  exact (mk_eq_mk_iff_exists_unit m).2 ⟨u, hu, by simp⟩

/-- `-1` represents the identity class `1` in `TauCeti.TorsionClass m`. -/
@[scoped grind =] theorem mk_neg_one : mk m (-1 : A) = 1 := by rw [mk_neg, map_one]

/-- A scalar `a : A` represents a unit in `TauCeti.TorsionClass m` if and only if `a` is a unit in
`A`. -/
@[scoped simp, scoped grind =]
theorem isUnit_mk_iff {a : A} : IsUnit (mk m a) ↔ IsUnit a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (mk m)⟩
  rcases h with ⟨u, hu⟩
  obtain ⟨b, hb⟩ := mk_surjective m (↑u⁻¹ : TauCeti.TorsionClass m)
  have hab1 : mk m (a * b) = mk m 1 := by rw [map_mul, ← hu, hb, Units.mul_inv, map_one]
  obtain ⟨v, _, hv⟩ := (mk_eq_mk_iff_exists_unit m).1 hab1
  rw [mul_one] at hv
  exact isUnit_of_mul_isUnit_left (hv ▸ v.isUnit)

/-- Any `finprod` of scalars represented by units in `signedMonomialSubgroup m` has class `1`. -/
theorem mk_finprod_of_mem_signedMonomialSubgroup {ι : Type*} {f : ι → A}
    (hf : ∀ i, ∃ u ∈ signedMonomialSubgroup m, f i = (u : A)) :
    mk m (∏ᶠ i : ι, f i) = 1 := by
  by_cases hsupp : Function.HasFiniteMulSupport f
  · rw [map_finprod (mk m) hsupp]
    refine finprod_eq_one_of_forall_eq_one fun i ↦ ?_
    obtain ⟨u, hu, hfi⟩ := hf i
    rw [hfi]
    exact mk_of_mem_signedMonomialSubgroup m hu
  · rw [finprod_of_infinite_mulSupport hsupp, map_one]

/-- Any finite product of powers of `-1` represents the identity class `1` in
`TauCeti.TorsionClass m`. -/
@[scoped simp] theorem mk_finprod_neg_one_pow {ι : Type*} (k : ι → ℕ) :
    mk m (∏ᶠ i : ι, (-1 : A) ^ k i) = 1 :=
  mk_finprod_of_mem_signedMonomialSubgroup m fun i ↦
    ⟨(-1 : Aˣ) ^ k i, pow_mem (ReidemeisterTorsion.neg_one_mem_signedMonomialSubgroup m) (k i),
      by simp⟩

/-- Multiplying by a finite product of powers of `-1` leaves a class in `TauCeti.TorsionClass m`
unchanged. -/
theorem mk_finprod_neg_one_pow_mul {ι : Type*} (k : ι → ℕ) (a : A) :
    mk m ((∏ᶠ i : ι, (-1 : A) ^ k i) * a) = mk m a := by
  rw [map_mul, mk_finprod_neg_one_pow, one_mul]

end SignedMonomial
end TorsionClass

/-! ### Signed-monomial Reidemeister torsion classes of based chain complexes -/

namespace HomologicalComplex

attribute [local instance] Ideal.Quotient.field

section ComponentwiseTorsionClass

variable {G A : Type*} [Group G] [CommRing A]
  (C : ChainComplex (ModuleCat A) ℤ) {n : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) A (C.X i))
  {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q] (f : A →+* Q) (m : G →* Qˣ)

/-- The componentwise Reidemeister torsion class of `(C, c)` along `f : A →+* Q` modulo `±m(G)`. -/
def componentwiseReidemeisterTorsionClass : TauCeti.TorsionClass m :=
  TauCeti.TorsionClass.mk m (C.componentwiseReidemeisterTorsion c f)

/-- Definitional unfolding of
`PaperLib.HomologicalComplex.componentwiseReidemeisterTorsionClass`. -/
theorem componentwiseReidemeisterTorsionClass_def :
    componentwiseReidemeisterTorsionClass C c f m =
      TauCeti.TorsionClass.mk m (C.componentwiseReidemeisterTorsion c f) := by rfl

variable {C c f m}

/-- An unbounded based complex has vanishing componentwise Reidemeister torsion class. -/
@[simp, grind =]
theorem componentwiseReidemeisterTorsionClass_of_not_finite (hn : ¬{i | n i ≠ 0}.Finite) :
    componentwiseReidemeisterTorsionClass C c f m = 0 := by
  rw [componentwiseReidemeisterTorsionClass_def,
    _root_.HomologicalComplex.componentwiseReidemeisterTorsion_of_not_finite hn,
    TauCeti.TorsionClass.mk_zero]

/-- For bounded `(C, c)`, the componentwise torsion class in `Q` vanishes iff the base change of
`C` to every residue field `Q ⧸ p` is non-acyclic. -/
theorem componentwiseReidemeisterTorsionClass_eq_zero_iff (hn : {i | n i ≠ 0}.Finite) :
    componentwiseReidemeisterTorsionClass C c f m = 0 ↔
      ∀ p : MaximalSpectrum Q,
        ¬(C.matrixBaseChange c ((Ideal.Quotient.mk p.asIdeal).comp f)).Acyclic := by
  rw [componentwiseReidemeisterTorsionClass_def, TauCeti.TorsionClass.mk_eq_zero_iff,
    _root_.HomologicalComplex.componentwiseReidemeisterTorsion_eq_zero_iff hn]

/-- For bounded `(C, c)`, the componentwise torsion class in `Q` is a unit iff the base change of
`C` to every residue field `Q ⧸ p` is acyclic. -/
theorem isUnit_componentwiseReidemeisterTorsionClass_iff (hn : {i | n i ≠ 0}.Finite) :
    IsUnit (componentwiseReidemeisterTorsionClass C c f m) ↔
      ∀ p : MaximalSpectrum Q,
        (C.matrixBaseChange c ((Ideal.Quotient.mk p.asIdeal).comp f)).Acyclic := by
  rw [componentwiseReidemeisterTorsionClass_def, TorsionClass.isUnit_mk_iff,
    _root_.HomologicalComplex.isUnit_componentwiseReidemeisterTorsion_iff hn]

/-- Naturality of componentwise torsion classes along deck-compatible homomorphisms of reduced
Artinian rings. -/
theorem map_componentwiseReidemeisterTorsionClass {Q' : Type*} [CommRing Q'] [IsArtinianRing Q']
    [IsReduced Q'] {m' : G →* Q'ˣ} (g : Q →+* Q') (hg : ∀ h, Units.map g (m h) = m' h) :
    TauCeti.TorsionClass.map g hg (componentwiseReidemeisterTorsionClass C c f m) =
      componentwiseReidemeisterTorsionClass C c (g.comp f) m' := by
  rw [componentwiseReidemeisterTorsionClass_def, componentwiseReidemeisterTorsionClass_def,
    TauCeti.TorsionClass.map_mk,
    _root_.HomologicalComplex.map_componentwiseReidemeisterTorsion]

/-- Invariance of componentwise torsion classes under coefficient changes preserving differential
matrices in the chosen bases. -/
theorem componentwiseReidemeisterTorsionClass_eq_of_toMatrix_eq {A' : Type*} [CommRing A']
    {C' : ChainComplex (ModuleCat A') ℤ} {c' : ∀ i, Basis (Fin (n i)) A' (C'.X i)} (h : A →+* A')
    (hd : ∀ i, LinearMap.toMatrix (c' (i + 1)) (c' i) (C'.d (i + 1) i).hom =
      (LinearMap.toMatrix (c (i + 1)) (c i) (C.d (i + 1) i).hom).map h)
    (f' : A' →+* Q) (m : G →* Qˣ) :
    componentwiseReidemeisterTorsionClass C' c' f' m =
      componentwiseReidemeisterTorsionClass C c (f'.comp h) m := by
  rw [componentwiseReidemeisterTorsionClass_def, componentwiseReidemeisterTorsionClass_def,
    _root_.HomologicalComplex.componentwiseReidemeisterTorsion_eq_of_toMatrix_eq h hd f']

end ComponentwiseTorsionClass

section FieldTorsionClass

variable {G F : Type*} [Group G] [Field F]
  (C : ChainComplex (ModuleCat F) ℤ) {n : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i))
  (m : G →* Fˣ)

/-- The Reidemeister torsion class of a based `ℤ`-graded chain complex `(C, c)` over a field `F`. -/
def reidemeisterTorsionClass : TauCeti.TorsionClass m :=
  TauCeti.TorsionClass.mk m (C.reidemeisterTorsion c)

/-- Definitional unfolding of `PaperLib.HomologicalComplex.reidemeisterTorsionClass`. -/
theorem reidemeisterTorsionClass_def :
    reidemeisterTorsionClass C c m =
      TauCeti.TorsionClass.mk m (C.reidemeisterTorsion c) := by rfl

/-- A non-acyclic based complex over a field has vanishing Reidemeister torsion class. -/
@[simp, grind =] theorem reidemeisterTorsionClass_of_not_acyclic (h : ¬C.Acyclic) :
    reidemeisterTorsionClass C c m = 0 := by
  rw [reidemeisterTorsionClass_def,
    _root_.HomologicalComplex.reidemeisterTorsion_of_not_acyclic C c h,
    TauCeti.TorsionClass.mk_zero]

/-- An unbounded based complex over a field has vanishing Reidemeister torsion class. -/
@[simp, grind =] theorem reidemeisterTorsionClass_of_not_finite (hn : ¬{i | n i ≠ 0}.Finite) :
    reidemeisterTorsionClass C c m = 0 := by
  rw [reidemeisterTorsionClass_def,
    _root_.HomologicalComplex.reidemeisterTorsion_of_not_finite C c hn,
    TauCeti.TorsionClass.mk_zero]

/-- Over a field `F`, the componentwise torsion class along `RingHom.id F` equals the field
Reidemeister torsion class. -/
@[simp, grind =] theorem componentwiseReidemeisterTorsionClass_id :
    componentwiseReidemeisterTorsionClass C c (RingHom.id F) m =
      reidemeisterTorsionClass C c m := by
  rw [componentwiseReidemeisterTorsionClass_def, reidemeisterTorsionClass_def,
    _root_.HomologicalComplex.componentwiseReidemeisterTorsion_id]

/-- Over a field `F`, the componentwise torsion class along `f : A →+* F` equals the field torsion
class of `D.matrixBaseChange d f`. -/
theorem componentwiseReidemeisterTorsionClass_matrixBaseChange {A : Type*} [CommRing A]
    (D : ChainComplex (ModuleCat A) ℤ) {r : ℤ → ℕ} (d : ∀ i, Basis (Fin (r i)) A (D.X i))
    (f : A →+* F) (m : G →* Fˣ) :
    componentwiseReidemeisterTorsionClass D d f m =
      reidemeisterTorsionClass (D.matrixBaseChange d f) (D.matrixBaseChangeBasis d f) m := by
  open _root_.HomologicalComplex in
  rw [componentwiseReidemeisterTorsionClass_def, reidemeisterTorsionClass_def,
    componentwiseReidemeisterTorsion_eq_reidemeisterTorsion_matrixBaseChange]

/-- **Basis-change invariance:** if `(c i).det (c' i) ∈ TauCeti.signedMonomialSubgroup m` for all
`i : ℤ`, then `(C, c')` and `(C, c)` have equal Reidemeister torsion classes. -/
theorem reidemeisterTorsionClass_eq_of_mem_signedMonomialSubgroup
    (c' : ∀ i, Basis (Fin (n i)) F (C.X i))
    (hc : ∀ i, Units.mk0 ((c i).det (c' i)) ((c i).isUnit_det (c' i)).ne_zero ∈
      TauCeti.signedMonomialSubgroup m) :
    reidemeisterTorsionClass C c' m = reidemeisterTorsionClass C c m := by
  rw [reidemeisterTorsionClass_def, reidemeisterTorsionClass_def,
    _root_.HomologicalComplex.reidemeisterTorsion_eq_mul_finprod_det C c c', map_mul,
    TorsionClass.mk_finprod_of_mem_signedMonomialSubgroup m fun i ↦
      ⟨Units.mk0 ((c i).det (c' i)) ((c i).isUnit_det (c' i)).ne_zero ^ (i.negOnePow : ℤ),
        zpow_mem (hc i) _, by simp [Units.val_zpow_eq_zpow_val]⟩,
    mul_one]

/-- Reordering the chain bases by arbitrary permutations leaves the torsion class unchanged. -/
@[simp]
theorem reidemeisterTorsionClass_reindex (σ : ∀ i, Equiv.Perm (Fin (n i))) :
    reidemeisterTorsionClass C (fun i ↦ (c i).reindex (σ i)) m =
      reidemeisterTorsionClass C c m := by
  refine reidemeisterTorsionClass_eq_of_mem_signedMonomialSubgroup C c m _ fun i ↦ ?_
  have hdet : (c i).det ((c i).reindex (σ i)) = ((Equiv.Perm.sign (σ i) : ℤ) : F) := by
    rw [Basis.coe_reindex, AlternatingMap.map_perm, Basis.det_self, Equiv.Perm.sign_symm,
      Units.smul_def, zsmul_one]
  rw [TauCeti.mem_signedMonomialSubgroup]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (σ i)) with hσ | hσ
  · refine ⟨1, Or.inl (Units.ext ?_)⟩
    rw [Units.val_mk0, hdet, hσ]
    simp
  · refine ⟨1, Or.inr (Units.ext ?_)⟩
    rw [Units.val_mk0, hdet, hσ]
    simp

/-- Rescaling the chain basis vectors by signed deck monomials leaves the torsion class
unchanged. -/
theorem reidemeisterTorsionClass_unitsSMul (w : ∀ i, Fin (n i) → Fˣ)
    (hw : ∀ i k, w i k ∈ TauCeti.signedMonomialSubgroup m) :
    reidemeisterTorsionClass C (fun i ↦ (c i).unitsSMul (w i)) m =
      reidemeisterTorsionClass C c m := by
  refine reidemeisterTorsionClass_eq_of_mem_signedMonomialSubgroup C c m _ fun i ↦ ?_
  have hu : ∏ k, w i k ∈ TauCeti.signedMonomialSubgroup m := prod_mem fun k _ ↦ hw i k
  have hval : (Units.mk0 ((c i).det ((c i).unitsSMul (w i)))
      ((c i).isUnit_det ((c i).unitsSMul (w i))).ne_zero : Fˣ) = ∏ k, w i k :=
    Units.ext (by simp)
  rwa [hval]

variable {C c m}

/-- The Reidemeister torsion class of a bounded acyclic complex over a field is nonzero. -/
theorem reidemeisterTorsionClass_ne_zero (hn : {i | n i ≠ 0}.Finite) (h : C.Acyclic) :
    reidemeisterTorsionClass C c m ≠ 0 := by
  rw [reidemeisterTorsionClass_def, ne_eq, TauCeti.TorsionClass.mk_eq_zero_iff]
  exact C.reidemeisterTorsion_ne_zero c hn h

/-- For a bounded based complex over a field, the torsion class vanishes iff `¬C.Acyclic`. -/
theorem reidemeisterTorsionClass_eq_zero_iff (hn : {i | n i ≠ 0}.Finite) :
    reidemeisterTorsionClass C c m = 0 ↔ ¬C.Acyclic := by
  rw [reidemeisterTorsionClass_def, TauCeti.TorsionClass.mk_eq_zero_iff,
    C.reidemeisterTorsion_eq_zero_iff c hn]

/-- For a bounded based complex over a field, the torsion class is a unit iff `C.Acyclic`. -/
theorem isUnit_reidemeisterTorsionClass_iff (hn : {i | n i ≠ 0}.Finite) :
    IsUnit (reidemeisterTorsionClass C c m) ↔ C.Acyclic := by
  rw [reidemeisterTorsionClass_def, TorsionClass.isUnit_mk_iff, isUnit_iff_ne_zero, ne_eq,
    C.reidemeisterTorsion_eq_zero_iff c hn, not_not]

/-- Scalar extension of field torsion classes along a deck-compatible field homomorphism. -/
theorem map_reidemeisterTorsionClass {K : Type*} [Field K] {m' : G →* Kˣ}
    (φ : F →+* K) (hφ : ∀ g, Units.map φ (m g) = m' g)
    {D : ChainComplex (ModuleCat K) ℤ} {e : ∀ i, Basis (Fin (n i)) K (D.X i)}
    (hd : ∀ i, LinearMap.toMatrix (e (i + 1)) (e i) (D.d (i + 1) i).hom =
      (LinearMap.toMatrix (c (i + 1)) (c i) (C.d (i + 1) i).hom).map φ) :
    TauCeti.TorsionClass.map φ hφ (reidemeisterTorsionClass C c m) =
      reidemeisterTorsionClass D e m' := by
  rw [reidemeisterTorsionClass_def, reidemeisterTorsionClass_def, TauCeti.TorsionClass.map_mk,
    _root_.HomologicalComplex.map_reidemeisterTorsion φ hd]

end FieldTorsionClass

section SignFreeCone

variable {G F : Type*} [Group G] [Field F] (m : G →* Fˣ)

/-- **Sign-free torsion class of a shifted complex:** shifting `C` up by one degree with negated
differentials sends its torsion class to `[τ(C, c)⁻¹]_m` without boundary-dimension signs. -/
theorem reidemeisterTorsionClass_shift {C D : ChainComplex (ModuleCat F) ℤ}
    (e : ∀ i, D.X (i + 1) ≃ₗ[F] C.X i)
    (he : ∀ i x, e i ((D.d (i + 1 + 1) (i + 1)).hom x) = -(C.d (i + 1) i).hom (e (i + 1) x))
    {n r : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i))
    (d : ∀ i, Basis (Fin (r i)) F (D.X i)) (hr : ∀ i, r (i + 1) = n i)
    (hd : ∀ i k, e i (d (i + 1) k) = c i (Fin.cast (hr i) k)) :
    reidemeisterTorsionClass D d m = TauCeti.TorsionClass.mk m (C.reidemeisterTorsion c)⁻¹ := by
  rw [reidemeisterTorsionClass_def,
    _root_.HomologicalComplex.reidemeisterTorsion_eq_mul_inv_of_shift e he c d hr hd,
    TorsionClass.mk_finprod_neg_one_pow_mul]

open _root_.HomologicalComplex.homotopyCofiber in
/-- **Sign-free mapping cone torsion class formula:** `[τ](cone φ) = [τ](L) * [τ(K)⁻¹]_m` for
acyclic `K`. -/
theorem reidemeisterTorsionClass_homotopyCofiber {K L : ChainComplex (ModuleCat F) ℤ} (φ : K ⟶ L)
    {nK nL : ℤ → ℕ} (cK : ∀ i, Basis (Fin (nK i)) F (K.X i))
    (cL : ∀ i, Basis (Fin (nL i)) F (L.X i)) (hK : K.Acyclic) :
    reidemeisterTorsionClass (_root_.HomologicalComplex.homotopyCofiber φ) (basis φ cK cL) m =
      reidemeisterTorsionClass L cL m *
        TauCeti.TorsionClass.mk m (K.reidemeisterTorsion cK)⁻¹ := by
  rw [reidemeisterTorsionClass_def, reidemeisterTorsionClass_def,
    _root_.HomologicalComplex.reidemeisterTorsion_homotopyCofiber φ cK cL hK,
    TorsionClass.mk_finprod_neg_one_pow_mul, map_mul]

open _root_.HomologicalComplex.homotopyCofiber in
/-- **Sign-free quasi-isomorphism torsion class formula:** `[τ](L) = [τ](cone φ) * [τ](K)` for any
quasi-isomorphism `φ : K ⟶ L` with `K` bounded. -/
theorem reidemeisterTorsionClass_eq_mul_of_quasiIso {K L : ChainComplex (ModuleCat F) ℤ}
    (φ : K ⟶ L) [QuasiIso φ] {nK nL : ℤ → ℕ}
    (cK : ∀ i, Basis (Fin (nK i)) F (K.X i))
    (cL : ∀ i, Basis (Fin (nL i)) F (L.X i)) (hn : {i | nK i ≠ 0}.Finite) :
    reidemeisterTorsionClass L cL m =
      reidemeisterTorsionClass (_root_.HomologicalComplex.homotopyCofiber φ) (basis φ cK cL) m *
        reidemeisterTorsionClass K cK m := by
  rw [reidemeisterTorsionClass_def, reidemeisterTorsionClass_def, reidemeisterTorsionClass_def,
    _root_.HomologicalComplex.reidemeisterTorsion_eq_mul_of_quasiIso φ cK cL hn,
    TorsionClass.mk_finprod_neg_one_pow_mul, map_mul]

end SignFreeCone

/-! ### Group-ring and Novikov componentwise torsion classes and injective comparison -/

section GroupRingAndNovikovTorsion

variable {R H : Type*} [CommRing R] [AddCommGroup H]

section Defs

variable (C : ChainComplex (ModuleCat (AddMonoidAlgebra R H)) ℤ)
  {n : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) (AddMonoidAlgebra R H) (C.X i))

/-- Componentwise Reidemeister torsion class of `(C, c)` over `AddMonoidAlgebra R H` in a reduced
Artinian `AddMonoidAlgebra R H`-algebra `Q₀`. -/
def groupRingReidemeisterTorsionClass (Q₀ : Type*) [CommRing Q₀] [IsArtinianRing Q₀] [IsReduced Q₀]
    [Algebra (AddMonoidAlgebra R H) Q₀] :
    TauCeti.TorsionClass
      (AddMonoidAlgebra.deckUnitsHom R (algebraMap (AddMonoidAlgebra R H) Q₀)) :=
  componentwiseReidemeisterTorsionClass C c (algebraMap (AddMonoidAlgebra R H) Q₀)
    (AddMonoidAlgebra.deckUnitsHom R (algebraMap (AddMonoidAlgebra R H) Q₀))

/-- Definitional unfolding of
`PaperLib.HomologicalComplex.groupRingReidemeisterTorsionClass`. -/
theorem groupRingReidemeisterTorsionClass_def (Q₀ : Type*) [CommRing Q₀] [IsArtinianRing Q₀]
    [IsReduced Q₀] [Algebra (AddMonoidAlgebra R H) Q₀] :
    groupRingReidemeisterTorsionClass C c Q₀ =
      componentwiseReidemeisterTorsionClass C c (algebraMap (AddMonoidAlgebra R H) Q₀)
        (AddMonoidAlgebra.deckUnitsHom R (algebraMap (AddMonoidAlgebra R H) Q₀)) := by rfl

/-- Novikov componentwise Reidemeister torsion class of `(C, c)` over `AddMonoidAlgebra R H` in a
reduced Artinian `NovikovSeries R H N`-algebra `Q`. -/
def novikovReidemeisterTorsionClass (N : H →+ ℝ) (Q : Type*) [CommRing Q] [IsArtinianRing Q]
    [IsReduced Q] [Algebra (TauCeti.NovikovSeries R H N) Q] :
    TauCeti.NovikovSeries.TorsionClass R N Q :=
  componentwiseReidemeisterTorsionClass C c
    ((algebraMap (TauCeti.NovikovSeries R H N) Q).comp TauCeti.NovikovSeries.ofAddMonoidAlgebra)
    (AddMonoidAlgebra.deckUnitsHom R
      ((algebraMap (TauCeti.NovikovSeries R H N) Q).comp TauCeti.NovikovSeries.ofAddMonoidAlgebra))

/-- Definitional unfolding of
`PaperLib.HomologicalComplex.novikovReidemeisterTorsionClass`. -/
theorem novikovReidemeisterTorsionClass_def (N : H →+ ℝ) (Q : Type*) [CommRing Q]
    [IsArtinianRing Q] [IsReduced Q] [Algebra (TauCeti.NovikovSeries R H N) Q] :
    novikovReidemeisterTorsionClass C c N Q =
      componentwiseReidemeisterTorsionClass C c
        ((algebraMap (TauCeti.NovikovSeries R H N) Q).comp
          TauCeti.NovikovSeries.ofAddMonoidAlgebra)
        (AddMonoidAlgebra.deckUnitsHom R
          ((algebraMap (TauCeti.NovikovSeries R H N) Q).comp
            TauCeti.NovikovSeries.ofAddMonoidAlgebra)) := by rfl

variable {C c}

/-- An unbounded based complex over `AddMonoidAlgebra R H` has vanishing group-ring torsion class.
-/
@[simp, grind =]
theorem groupRingReidemeisterTorsionClass_of_not_finite (Q₀ : Type*) [CommRing Q₀]
    [IsArtinianRing Q₀] [IsReduced Q₀] [Algebra (AddMonoidAlgebra R H) Q₀]
    (hn : ¬{i | n i ≠ 0}.Finite) : groupRingReidemeisterTorsionClass C c Q₀ = 0 :=
  componentwiseReidemeisterTorsionClass_of_not_finite hn

/-- An unbounded based complex over `AddMonoidAlgebra R H` has vanishing Novikov torsion class. -/
@[simp, grind =]
theorem novikovReidemeisterTorsionClass_of_not_finite (N : H →+ ℝ) (Q : Type*) [CommRing Q]
    [IsArtinianRing Q] [IsReduced Q] [Algebra (TauCeti.NovikovSeries R H N) Q]
    (hn : ¬{i | n i ≠ 0}.Finite) : novikovReidemeisterTorsionClass C c N Q = 0 :=
  componentwiseReidemeisterTorsionClass_of_not_finite hn

end Defs

/-- Componentwise Reidemeister torsion class of a based complex `(D, d)` defined directly over
`NovikovSeries R H N` in a reduced Artinian `NovikovSeries R H N`-algebra `Q`. -/
def novikovSeriesReidemeisterTorsionClass {N : H →+ ℝ}
    (D : ChainComplex (ModuleCat (TauCeti.NovikovSeries R H N)) ℤ)
    {n : ℤ → ℕ} (d : ∀ i, Basis (Fin (n i)) (TauCeti.NovikovSeries R H N) (D.X i))
    (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
    [Algebra (TauCeti.NovikovSeries R H N) Q] :
    TauCeti.NovikovSeries.TorsionClass R N Q :=
  componentwiseReidemeisterTorsionClass D d (algebraMap (TauCeti.NovikovSeries R H N) Q)
    (AddMonoidAlgebra.deckUnitsHom R
      ((algebraMap (TauCeti.NovikovSeries R H N) Q).comp TauCeti.NovikovSeries.ofAddMonoidAlgebra))

/-- Definitional unfolding of
`PaperLib.HomologicalComplex.novikovSeriesReidemeisterTorsionClass`. -/
theorem novikovSeriesReidemeisterTorsionClass_def {N : H →+ ℝ}
    (D : ChainComplex (ModuleCat (TauCeti.NovikovSeries R H N)) ℤ)
    {n : ℤ → ℕ} (d : ∀ i, Basis (Fin (n i)) (TauCeti.NovikovSeries R H N) (D.X i))
    (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
    [Algebra (TauCeti.NovikovSeries R H N) Q] :
    novikovSeriesReidemeisterTorsionClass D d Q =
      componentwiseReidemeisterTorsionClass D d (algebraMap (TauCeti.NovikovSeries R H N) Q)
        (AddMonoidAlgebra.deckUnitsHom R
          ((algebraMap (TauCeti.NovikovSeries R H N) Q).comp
            TauCeti.NovikovSeries.ofAddMonoidAlgebra)) := by rfl

section Comparison

variable [NoZeroDivisors R] [AddGroup.FG H]
  (C : ChainComplex (ModuleCat (AddMonoidAlgebra R H)) ℤ)
  {n : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) (AddMonoidAlgebra R H) (C.X i))
  (Q₀ : Type*) [CommRing Q₀] [IsArtinianRing Q₀] [IsReduced Q₀]
  [Algebra (AddMonoidAlgebra R H) Q₀] [IsFractionRing (AddMonoidAlgebra R H) Q₀]

/-- **Compatibility of group-ring and Novikov torsion classes:** `torsionClassOfAddMonoidAlgebra`
maps `groupRingReidemeisterTorsionClass C c Q₀` to `novikovReidemeisterTorsionClass C c N Q`. -/
theorem torsionClassOfAddMonoidAlgebra_groupRingReidemeisterTorsionClass {N : H →+ ℝ}
    (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
    [Algebra (TauCeti.NovikovSeries R H N) Q] [IsFractionRing (TauCeti.NovikovSeries R H N) Q] :
    TauCeti.NovikovSeries.torsionClassOfAddMonoidAlgebra Q₀
        (groupRingReidemeisterTorsionClass C c Q₀) =
      novikovReidemeisterTorsionClass C c N Q := by
  rw [groupRingReidemeisterTorsionClass_def, componentwiseReidemeisterTorsionClass_def,
    TauCeti.NovikovSeries.torsionClassOfAddMonoidAlgebra_mk,
    _root_.HomologicalComplex.map_componentwiseReidemeisterTorsion, IsLocalization.map_comp,
    ← componentwiseReidemeisterTorsionClass_def, ← novikovReidemeisterTorsionClass_def]

/-- **Injective comparison of group-ring and Novikov torsion classes:** two based complexes over
`AddMonoidAlgebra R H` have equal Novikov torsion classes in `Q` iff they have equal group-ring
torsion classes in `Q₀`. -/
theorem novikovReidemeisterTorsionClass_eq_iff
    (C' : ChainComplex (ModuleCat (AddMonoidAlgebra R H)) ℤ)
    {n' : ℤ → ℕ} (c' : ∀ i, Basis (Fin (n' i)) (AddMonoidAlgebra R H) (C'.X i))
    (N : H →+ ℝ) (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
    [Algebra (TauCeti.NovikovSeries R H N) Q] [IsFractionRing (TauCeti.NovikovSeries R H N) Q] :
    novikovReidemeisterTorsionClass C c N Q = novikovReidemeisterTorsionClass C' c' N Q ↔
      groupRingReidemeisterTorsionClass C c Q₀ = groupRingReidemeisterTorsionClass C' c' Q₀ := by
  rw [← torsionClassOfAddMonoidAlgebra_groupRingReidemeisterTorsionClass C c Q₀ Q,
    ← torsionClassOfAddMonoidAlgebra_groupRingReidemeisterTorsionClass C' c' Q₀ Q,
    (TauCeti.NovikovSeries.torsionClassOfAddMonoidAlgebra_injective Q₀).eq_iff]

end Comparison
end GroupRingAndNovikovTorsion
end HomologicalComplex

/-! ### The Hutchings--Lee torsion--zeta product, norm law, Euler products, and LogDet -/

namespace NovikovSeries

open TauCeti (NovikovSeries)
open TauCeti.NovikovSeries

section TorsionZetaProduct

/-- The **Hutchings--Lee torsion--zeta product** `I(τ, ζ) = τ * ζ`. -/
def torsionZetaProduct {S : Type*} [Mul S] (τ ζ : S) : S := τ * ζ

/-- Definitional unfolding of `PaperLib.NovikovSeries.torsionZetaProduct`. -/
theorem torsionZetaProduct_def {S : Type*} [Mul S] (τ ζ : S) :
    torsionZetaProduct τ ζ = τ * ζ := by rfl

/-- Left unit law for `PaperLib.NovikovSeries.torsionZetaProduct`. -/
@[simp, grind =] theorem torsionZetaProduct_one_left {S : Type*} [MulOneClass S] (ζ : S) :
    torsionZetaProduct 1 ζ = ζ := one_mul ζ

/-- Right unit law for `PaperLib.NovikovSeries.torsionZetaProduct`. -/
@[simp, grind =] theorem torsionZetaProduct_one_right {S : Type*} [MulOneClass S] (τ : S) :
    torsionZetaProduct τ 1 = τ := mul_one τ

/-- Left zero absorption for `PaperLib.NovikovSeries.torsionZetaProduct`. -/
@[simp, grind =] theorem torsionZetaProduct_zero_left {S : Type*} [MulZeroClass S] (ζ : S) :
    torsionZetaProduct 0 ζ = 0 := zero_mul ζ

/-- Right zero absorption for `PaperLib.NovikovSeries.torsionZetaProduct`. -/
@[simp, grind =] theorem torsionZetaProduct_zero_right {S : Type*} [MulZeroClass S] (τ : S) :
    torsionZetaProduct τ 0 = 0 := mul_zero τ

/-- Multiplicative homomorphisms preserve `PaperLib.NovikovSeries.torsionZetaProduct`. -/
theorem map_torsionZetaProduct {S T F : Type*} [Mul S] [Mul T] [FunLike F S T] [MulHomClass F S T]
    (φ : F) (τ ζ : S) : φ (torsionZetaProduct τ ζ) = torsionZetaProduct (φ τ) (φ ζ) := by
  rw [torsionZetaProduct_def, torsionZetaProduct_def, _root_.map_mul]

/-- Pairwise multiplicativity of `PaperLib.NovikovSeries.torsionZetaProduct` in a commutative
semigroup. -/
theorem torsionZetaProduct_mul_mul_comm {S : Type*} [CommSemigroup S] (τ₁ τ₂ ζ₁ ζ₂ : S) :
    torsionZetaProduct (τ₁ * τ₂) (ζ₁ * ζ₂) =
      torsionZetaProduct τ₁ ζ₁ * torsionZetaProduct τ₂ ζ₂ := by
  rw [torsionZetaProduct_def, torsionZetaProduct_def, torsionZetaProduct_def]
  exact mul_mul_mul_comm τ₁ τ₂ ζ₁ ζ₂

/-- In a commutative monoid, `torsionZetaProduct τ ζ` is a unit iff both `τ` and `ζ` are units. -/
@[grind =] theorem isUnit_torsionZetaProduct_iff {S : Type*} [CommMonoid S] {τ ζ : S} :
    IsUnit (torsionZetaProduct τ ζ) ↔ IsUnit τ ∧ IsUnit ζ := by
  rw [torsionZetaProduct_def, IsUnit.mul_iff]

/-- The **signed-monomial Hutchings--Lee torsion--zeta class** `[τ * ζ]_m` in
`TauCeti.TorsionClass m`. -/
def torsionZetaClass {G S : Type*} [Group G] [CommRing S] (m : G →* Sˣ) (τ ζ : S) :
    TauCeti.TorsionClass m :=
  TauCeti.TorsionClass.mk m (torsionZetaProduct τ ζ)

/-- Definitional unfolding of `PaperLib.NovikovSeries.torsionZetaClass`. -/
theorem torsionZetaClass_def {G S : Type*} [Group G] [CommRing S] (m : G →* Sˣ) (τ ζ : S) :
    torsionZetaClass m τ ζ = TauCeti.TorsionClass.mk m (torsionZetaProduct τ ζ) := by rfl

/-- Multiplicativity `[I(τ, ζ)]_m = [τ]_m * [ζ]_m` in `TauCeti.TorsionClass m`. -/
theorem torsionZetaClass_eq_mul {G S : Type*} [Group G] [CommRing S] (m : G →* Sˣ) (τ ζ : S) :
    torsionZetaClass m τ ζ = TauCeti.TorsionClass.mk m τ * TauCeti.TorsionClass.mk m ζ := by
  rw [torsionZetaClass_def, torsionZetaProduct_def, _root_.map_mul]

section TorsionZetaClassSimp
variable {G S : Type*} [Group G] [CommRing S] (m : G →* Sˣ)

/-- Evaluating `torsionZetaClass m 1 ζ` recovers `TauCeti.TorsionClass.mk m ζ`. -/
@[simp, grind =] theorem torsionZetaClass_one_left (ζ : S) :
    torsionZetaClass m 1 ζ = TauCeti.TorsionClass.mk m ζ := by
  rw [torsionZetaClass_def, torsionZetaProduct_one_left]

/-- Evaluating `torsionZetaClass m τ 1` recovers `TauCeti.TorsionClass.mk m τ`. -/
@[simp, grind =] theorem torsionZetaClass_one_right (τ : S) :
    torsionZetaClass m τ 1 = TauCeti.TorsionClass.mk m τ := by
  rw [torsionZetaClass_def, torsionZetaProduct_one_right]

/-- Left zero absorption for `PaperLib.NovikovSeries.torsionZetaClass`. -/
@[simp, grind =] theorem torsionZetaClass_zero_left (ζ : S) : torsionZetaClass m 0 ζ = 0 := by
  rw [torsionZetaClass_def, torsionZetaProduct_zero_left, TauCeti.TorsionClass.mk_zero]

/-- Right zero absorption for `PaperLib.NovikovSeries.torsionZetaClass`. -/
@[simp, grind =] theorem torsionZetaClass_zero_right (τ : S) : torsionZetaClass m τ 0 = 0 := by
  rw [torsionZetaClass_def, torsionZetaProduct_zero_right, TauCeti.TorsionClass.mk_zero]

/-- Sign invariance in the first argument of `PaperLib.NovikovSeries.torsionZetaClass`. -/
@[simp, grind =] theorem torsionZetaClass_neg_left (τ ζ : S) :
    torsionZetaClass m (-τ) ζ = torsionZetaClass m τ ζ := by
  rw [torsionZetaClass_eq_mul, torsionZetaClass_eq_mul, TauCeti.TorsionClass.mk_neg]

/-- Sign invariance in the second argument of `PaperLib.NovikovSeries.torsionZetaClass`. -/
@[simp, grind =] theorem torsionZetaClass_neg_right (τ ζ : S) :
    torsionZetaClass m τ (-ζ) = torsionZetaClass m τ ζ := by
  rw [torsionZetaClass_eq_mul, torsionZetaClass_eq_mul, TauCeti.TorsionClass.mk_neg]

/-- Deck-monomial invariance in the first argument of `PaperLib.NovikovSeries.torsionZetaClass`. -/
@[simp, grind =] theorem torsionZetaClass_monomial_mul_left (g : G) (τ ζ : S) :
    torsionZetaClass m ((m g : S) * τ) ζ = torsionZetaClass m τ ζ := by
  rw [torsionZetaClass_eq_mul, torsionZetaClass_eq_mul, TauCeti.TorsionClass.mk_monomial_mul]

/-- `torsionZetaClass m τ ζ` vanishes if and only if `torsionZetaProduct τ ζ = 0`. -/
@[simp, grind =] theorem torsionZetaClass_eq_zero_iff {m : G →* Sˣ} {τ ζ : S} :
    torsionZetaClass m τ ζ = 0 ↔ torsionZetaProduct τ ζ = 0 := by
  rw [torsionZetaClass_def, TauCeti.TorsionClass.mk_eq_zero_iff]

/-- `torsionZetaClass m τ ζ` is a unit if and only if both `τ` and `ζ` are units. -/
@[grind =] theorem isUnit_torsionZetaClass_iff {m : G →* Sˣ} {τ ζ : S} :
    IsUnit (torsionZetaClass m τ ζ) ↔ IsUnit τ ∧ IsUnit ζ := by
  rw [torsionZetaClass_def, TorsionClass.isUnit_mk_iff, isUnit_torsionZetaProduct_iff]

end TorsionZetaClassSimp

/-- Functoriality of `torsionZetaClass` along deck-compatible ring homomorphisms. -/
@[simp, grind =]
theorem map_torsionZetaClass {G S T : Type*} [Group G] [CommRing S] [CommRing T]
    {m : G →* Sˣ} {n : G →* Tˣ} (f : S →+* T) (hf : ∀ g, Units.map f (m g) = n g) (τ ζ : S) :
    TauCeti.TorsionClass.map f hf (torsionZetaClass m τ ζ) = torsionZetaClass n (f τ) (f ζ) := by
  rw [torsionZetaClass_def, torsionZetaClass_def, TauCeti.TorsionClass.map_mk,
    map_torsionZetaProduct]

end TorsionZetaProduct

section FiniteCoverNorm

variable {ι H K : Type*} [AddCommGroup H] {N : H →+ ℝ} {γ : ι → H}
  [CommRing K] [Algebra ℚ K] (K₀ : AddSubgroup H) [K₀.FiniteIndex]

/-- Along a finite-index subgroup `K₀ ≤ H`, `Algebra.norm` maps `orbitZeta K N γ ε` to the
`ι`-indexed orbit zeta function over `K₀` with lifted classes `K₀.liftClass (γ i)` and scaled
iterate signs `([H : K₀] / d_i) * ε i (d_i * n)`. -/
theorem algebraNorm_orbitZeta_liftClass (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i ↦ N (γ i)) cofinite atTop) (ε : ι → ℕ → ℤ) :
    Algebra.norm (NovikovSeries K K₀ (N.comp K₀.subtype)) (orbitZeta K N γ ε) =
      orbitZeta K (N.comp K₀.subtype) (fun i ↦ K₀.liftClass (γ i))
        (fun i n ↦ ((K₀.index / addOrderOf (γ i : H ⧸ K₀) : ℕ) : ℤ) *
          ε i (addOrderOf (γ i : H ⧸ K₀) * n)) :=
  (algebraNorm_orbitZeta K₀ hpos hfin ε).trans
    (orbitZeta_sigma (K := K) (N := N.comp K₀.subtype) (γ := fun i ↦ K₀.liftClass (γ i))
      (fun i n ↦ ε i (addOrderOf (γ i : H ⧸ K₀) * n))
      fun i ↦ K₀.index / addOrderOf (γ i : H ⧸ K₀))

/-- **Finite-cover norm compatibility for the Hutchings--Lee torsion--zeta product.** -/
theorem algebraNorm_torsionZetaProduct_orbitZeta
    {τH : NovikovSeries K H N} {τK₀ : NovikovSeries K K₀ (N.comp K₀.subtype)}
    (hτ : τK₀ = Algebra.norm (NovikovSeries K K₀ (N.comp K₀.subtype)) τH)
    (hpos : ∀ i, 0 < N (γ i)) (hfin : Tendsto (fun i ↦ N (γ i)) cofinite atTop)
    (ε : ι → ℕ → ℤ) :
    Algebra.norm (NovikovSeries K K₀ (N.comp K₀.subtype))
        (torsionZetaProduct τH (orbitZeta K N γ ε)) =
      torsionZetaProduct τK₀
        (orbitZeta K (N.comp K₀.subtype) (fun i ↦ K₀.liftClass (γ i))
          (fun i n ↦ ((K₀.index / addOrderOf (γ i : H ⧸ K₀) : ℕ) : ℤ) *
            ε i (addOrderOf (γ i : H ⧸ K₀) * n))) := by
  rw [map_torsionZetaProduct, hτ, algebraNorm_orbitZeta_liftClass K₀ hpos hfin ε]

end FiniteCoverNorm

section EulerProductAndReturnMap

variable {ι H : Type*} [AddCommMonoid H] {N : H →+ ℝ} {γ : ι → H}
  {K : Type*} [CommRing K] [Algebra ℚ K] (τ : NovikovSeries K H N)
  (hpos : ∀ i, 0 < N (γ i)) (hfin : Tendsto (fun i ↦ N (γ i)) cofinite atTop)

include hfin in
/-- **Geometric-sign Euler product formula** for `torsionZetaProduct τ (orbitZeta K N γ ε)`. -/
theorem torsionZetaProduct_orbitZeta_eq_mul_eulerProduct (ε : ι → ℕ → ℤ) (σ : ι → ℤˣ)
    (hε : ∀ i k, ε i (k + 1) = ε i 1 * σ i ^ k) :
    torsionZetaProduct τ (orbitZeta K N γ ε) =
      τ * eulerProduct γ hpos (fun i ↦ ((σ i : ℤ) : K)) (fun i ↦ -(ε i 1 * σ i)) := by
  rw [torsionZetaProduct_def, orbitZeta_eq_eulerProduct hpos hfin ε σ hε]

section ReturnMap

variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
  [∀ i, FiniteDimensional ℝ (V i)] (f : ∀ i, Module.End ℝ (V i))
  (hf : ∀ i (k : ℕ), (1 - f i ^ (k + 1)).det ≠ 0)

include hfin hf in
/-- **Linearized return-map Euler product formula** for `torsionZetaProduct` in terms of root
counts `i₊(f_i)` and `i₋(f_i)`. -/
theorem torsionZetaProduct_orbitZeta_returnMap_eq_mul_eulerProduct :
    torsionZetaProduct τ (orbitZeta K N γ (fun i k ↦ SignType.sign (1 - f i ^ k).det)) =
      τ * eulerProduct γ hpos (fun i ↦ (-1) ^ ((f i).charpoly.roots.filter (· < -1)).card)
        (fun i ↦ -(-1) ^ (((f i).charpoly.roots.filter (1 < ·)).card +
          ((f i).charpoly.roots.filter (· < -1)).card)) := by
  rw [torsionZetaProduct_def, orbitZeta_sign_det_one_sub_pow_eq_eulerProduct hpos hfin f hf]

include hfin hf in
/-- **Linearized return-map Euler product formula with dimension exponents**
`(-1) ^ (finrank ℝ (V i) + i₀(f_i) + 1)` for `torsionZetaProduct`. -/
theorem torsionZetaProduct_orbitZeta_returnMap_eq_mul_eulerProduct_finrank :
    torsionZetaProduct τ (orbitZeta K N γ (fun i k ↦ SignType.sign (1 - f i ^ k).det)) =
      τ * eulerProduct γ hpos (fun i ↦ (-1) ^ ((f i).charpoly.roots.filter (· < -1)).card)
        (fun i ↦ (-1) ^ (Module.finrank ℝ (V i) +
          ((f i).charpoly.roots.filter (|·| < 1)).card + 1)) := by
  rw [torsionZetaProduct_def, orbitZeta_sign_det_one_sub_pow_eq_eulerProduct_finrank hpos hfin f hf]

end ReturnMap
end EulerProductAndReturnMap

section TraceDetCancellation

variable {H K : Type*} [AddCommMonoid H] {N : H →+ ℝ} [CommRing K] [IsDomain K] [Algebra ℚ K]
  {n : Type*} [Fintype n] [DecidableEq n] {a : nonnegSubring K N}

/-- Summability of the power-trace series `∑' k, tr(A^(k+1)) a^(k+1) / (k + 1)` for
`a ∈ posIdeal K N` (guarding `tsum` against non-summable default values). -/
theorem summable_trace_mul_pow_of_mem_posIdeal (ha : a ∈ posIdeal K N) (A : Matrix n n K) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ)⁻¹ •
      ((A ^ (k + 1)).trace • (a : NovikovSeries K H N) ^ (k + 1))) :=
  ((hasSum_log_aeval_charpolyRev ha A).neg.map (nonnegSubring K N).subtype
    continuous_subtype_val).summable.congr fun _ ↦ by simp

/-- **Two-term matrix pencil trace--determinant cancellation:** for `a ∈ posIdeal K N` and
`A : Matrix n n K`, `torsionZetaProduct (exp (∑' k, tr(A^(k+1)) a^(k+1)/(k+1))) (det(I - aA)) = 1`.
-/
theorem torsionZetaProduct_exp_tsum_trace_aeval_charpolyRev (ha : a ∈ posIdeal K N)
    (A : Matrix n n K) :
    torsionZetaProduct
      (NormedSpace.exp (∑' k : ℕ, ((k + 1 : ℕ) : ℚ)⁻¹ •
        ((A ^ (k + 1)).trace • (a : NovikovSeries K H N) ^ (k + 1))))
      (aeval (a : NovikovSeries K H N) A.charpolyRev) = 1 := by
  rw [torsionZetaProduct_def, exp_tsum_trace_mul_aeval_charpolyRev ha A]

/-- Torsion--zeta class form of two-term matrix pencil trace--determinant cancellation. -/
theorem torsionZetaClass_exp_tsum_trace_aeval_charpolyRev {G : Type*} [Group G]
    (m : G →* (NovikovSeries K H N)ˣ) (ha : a ∈ posIdeal K N) (A : Matrix n n K) :
    torsionZetaClass m
      (NormedSpace.exp (∑' k : ℕ, ((k + 1 : ℕ) : ℚ)⁻¹ •
        ((A ^ (k + 1)).trace • (a : NovikovSeries K H N) ^ (k + 1))))
      (aeval (a : NovikovSeries K H N) A.charpolyRev) = 1 := by
  rw [torsionZetaClass_def, torsionZetaProduct_exp_tsum_trace_aeval_charpolyRev ha A,
    _root_.map_one]

end TraceDetCancellation

/-! ### Partial-acyclicity witnesses over `Nov(ℤ, ℤ/2ℤ, 0)` -/

namespace PartialAcyclicityExample

open TauCeti.NovikovSeries.PartialAcyclicityExample

/-- The Novikov Reidemeister torsion class of `twoTermComplex` (`Λ → Λ` with differential `1 - g`)
in `TauCeti.NovikovSeries.TorsionClass ℤ 0 (FractionRing (NovikovSeries ℤ (ZMod 2) 0))`. -/
def novikovTorsionClass :
    TauCeti.NovikovSeries.TorsionClass ℤ (0 : ZMod 2 →+ ℝ)
      (FractionRing (NovikovSeries ℤ (ZMod 2) 0)) :=
  HomologicalComplex.novikovSeriesReidemeisterTorsionClass (R := ℤ) (H := ZMod 2) (N := 0)
    twoTermComplex twoTermBasis (FractionRing (NovikovSeries ℤ (ZMod 2) 0))

/-- Definitional unfolding of
`PaperLib.NovikovSeries.PartialAcyclicityExample.novikovTorsionClass`. -/
theorem novikovTorsionClass_def :
    novikovTorsionClass =
      TauCeti.TorsionClass.mk
        (AddMonoidAlgebra.deckUnitsHom ℤ
          ((algebraMap (NovikovSeries ℤ (ZMod 2) 0)
            (FractionRing (NovikovSeries ℤ (ZMod 2) 0))).comp ofAddMonoidAlgebra))
        (twoTermComplex.componentwiseReidemeisterTorsion twoTermBasis
          (algebraMap _ (FractionRing (NovikovSeries ℤ (ZMod 2) 0)))) := by rfl

/-- **Nonzero partially acyclic witness:** `novikovTorsionClass ≠ 0`. -/
theorem novikovTorsionClass_ne_zero : novikovTorsionClass ≠ 0 := by
  rw [novikovTorsionClass_def, ne_eq, TauCeti.TorsionClass.mk_eq_zero_iff]
  exact componentwiseReidemeisterTorsion_ne_zero

/-- **Non-unit partially acyclic witness:** `¬IsUnit novikovTorsionClass`. -/
theorem not_isUnit_novikovTorsionClass : ¬IsUnit novikovTorsionClass := by
  rw [novikovTorsionClass_def, TorsionClass.isUnit_mk_iff]
  exact not_isUnit_componentwiseReidemeisterTorsion

/-- Deck-unit homomorphism on `ℚ × ℚ` induced from `Nov(ℤ, ℤ/2ℤ, 0)` via `fractionRingEquiv`. -/
def ratProdDeckUnitsHom : Multiplicative (ZMod 2) →* (ℚ × ℚ)ˣ :=
  AddMonoidAlgebra.deckUnitsHom ℤ
    ((fractionRingEquiv.toRingHom.comp
      (algebraMap (NovikovSeries ℤ (ZMod 2) 0)
        (FractionRing (NovikovSeries ℤ (ZMod 2) 0)))).comp ofAddMonoidAlgebra)

/-- Pointwise evaluation of `ratProdDeckUnitsHom` in `ℚ × ℚ`. -/
@[simp, grind =]
theorem ratProdDeckUnitsHom_apply (h : Multiplicative (ZMod 2)) :
    (ratProdDeckUnitsHom h : ℚ × ℚ) = if h.toAdd = 0 then (1, 1) else (1, -1) := by
  rw [ratProdDeckUnitsHom, AddMonoidAlgebra.coe_deckUnitsHom]
  have hval : h.toAdd.val = 0 ∨ h.toAdd.val = 1 := by
    have hlt := ZMod.val_lt h.toAdd
    omega
  rcases hval with hv | hv
  · have h0 : h.toAdd = 0 := Fin.ext hv
    simp [h0]
  · have h1 : h.toAdd = 1 := Fin.ext hv
    simp [h1, ofAddMonoidAlgebra_single, fractionCharacter_algebraMap]

private theorem units_map_fractionRingEquiv_deckUnitsHom (h : Multiplicative (ZMod 2)) :
    Units.map fractionRingEquiv.toRingHom.toMonoidHom
      (AddMonoidAlgebra.deckUnitsHom ℤ
        ((algebraMap (NovikovSeries ℤ (ZMod 2) 0)
          (FractionRing (NovikovSeries ℤ (ZMod 2) 0))).comp ofAddMonoidAlgebra) h) =
      ratProdDeckUnitsHom h := by
  ext1
  simp [ratProdDeckUnitsHom]

/-- The signed-monomial torsion class of `twoTermComplex` transported to `ℚ × ℚ`. -/
def ratProdTorsionClass : TauCeti.TorsionClass ratProdDeckUnitsHom :=
  TauCeti.TorsionClass.map fractionRingEquiv.toRingHom
    units_map_fractionRingEquiv_deckUnitsHom novikovTorsionClass

/-- In `ℚ × ℚ`, `ratProdTorsionClass` equals the signed-monomial class of `(0, 1/2)`. -/
theorem ratProdTorsionClass_eq_mk :
    ratProdTorsionClass = TauCeti.TorsionClass.mk ratProdDeckUnitsHom (0, 2⁻¹) := by
  rw [ratProdTorsionClass, novikovTorsionClass_def, TauCeti.TorsionClass.map_mk,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    fractionRingEquiv_componentwiseReidemeisterTorsion]

/-- In `ℚ × ℚ`, `ratProdTorsionClass` is nonzero. -/
theorem ratProdTorsionClass_ne_zero : ratProdTorsionClass ≠ 0 := by
  rw [ratProdTorsionClass_eq_mk, ne_eq, TauCeti.TorsionClass.mk_eq_zero_iff]
  simp

/-- In `ℚ × ℚ`, `ratProdTorsionClass` is not a unit. -/
theorem not_isUnit_ratProdTorsionClass : ¬IsUnit ratProdTorsionClass := by
  rw [ratProdTorsionClass_eq_mk, TorsionClass.isUnit_mk_iff, Prod.isUnit_iff]
  simp

private def rankTwoTwoTerm (i : ℤ) : ℕ := if i = 0 ∨ i = 1 then 2 else 0

private def idTwoTermMatrix (i : ℤ) :
    Matrix (Fin (rankTwoTwoTerm i)) (Fin (rankTwoTwoTerm (i + 1))) (NovikovSeries ℤ (ZMod 2) 0) :=
  if i = 0 then Matrix.of fun r c ↦ if (r : ℕ) = (c : ℕ) then 1 else 0 else 0

private theorem idTwoTermMatrix_mul (i : ℤ) : idTwoTermMatrix i * idTwoTermMatrix (i + 1) = 0 := by
  by_cases hi : i = 0
  · subst hi; simp [idTwoTermMatrix]
  · simp [idTwoTermMatrix, hi]

private def unitTwoTermComplex : ChainComplex (ModuleCat.{0} (NovikovSeries ℤ (ZMod 2) 0)) ℤ :=
  ChainComplex.of (fun i ↦ ModuleCat.of _ (Fin (rankTwoTwoTerm i) → NovikovSeries ℤ (ZMod 2) 0))
    (fun i ↦ ModuleCat.ofHom (Matrix.toLin' (idTwoTermMatrix i))) fun i ↦ by
      ext1; simp [← Matrix.toLin'_mul, idTwoTermMatrix_mul]

private def unitTwoTermBasis (i : ℤ) :
    Basis (Fin (rankTwoTwoTerm i)) (NovikovSeries ℤ (ZMod 2) 0) (unitTwoTermComplex.X i) :=
  Pi.basisFun _ (Fin (rankTwoTwoTerm i))

private theorem toMatrix_unitTwoTermComplex_d (i : ℤ) :
    LinearMap.toMatrix (unitTwoTermBasis (i + 1)) (unitTwoTermBasis i)
        (unitTwoTermComplex.d (i + 1) i).hom = idTwoTermMatrix i := by
  simp only [unitTwoTermComplex, ChainComplex.of_d, ModuleCat.hom_ofHom]
  exact LinearMap.toMatrix_toLin (Pi.basisFun _ (Fin (rankTwoTwoTerm (i + 1))))
    (Pi.basisFun _ (Fin (rankTwoTwoTerm i))) _

private theorem acyclic_unitTwoTerm_matrixBaseChange {K : Type*} [Field K]
    (φ : NovikovSeries ℤ (ZMod 2) 0 →+* K) :
    (unitTwoTermComplex.matrixBaseChange unitTwoTermBasis φ).Acyclic := by
  let D := unitTwoTermComplex.matrixBaseChange unitTwoTermBasis φ
  let b := unitTwoTermComplex.matrixBaseChangeBasis unitTwoTermBasis φ
  -- Step 1: show the differential `D.d 1 0` is surjective, so its range has dimension `2`.
  have htop : LinearMap.range (D.d (0 + 1) 0).hom = ⊤ := by
    rw [eq_top_iff, ← (b 0).span_eq, Submodule.span_le, Set.range_subset_iff]
    intro k
    let c' : Fin (rankTwoTwoTerm (0 + 1)) :=
      ⟨k.val, by have hk := k.isLt; simp only [rankTwoTwoTerm] at hk ⊢; exact hk⟩
    refine ⟨b (0 + 1) c', (b 0).repr.injective ?_⟩
    ext r
    rw [← LinearMap.toMatrix_apply, _root_.HomologicalComplex.toMatrix_matrixBaseChange_d,
      toMatrix_unitTwoTermComplex_d, Matrix.map_apply, Basis.repr_self, Finsupp.single_apply]
    by_cases hkr : k = r
    · subst hkr
      have hrc : (k : ℕ) = (c' : ℕ) := rfl
      simp [idTwoTermMatrix, hrc]
    · have hrc : (r : ℕ) ≠ (c' : ℕ) := fun h ↦ hkr (Fin.ext h.symm)
      simp [idTwoTermMatrix, hkr, hrc]
  rw [zero_add] at htop
  -- Step 2: verify exactness at `i = 0`, `i = 1`, and all remaining degrees via `finrank`.
  intro i
  have (k : ℤ) : Module.Finite K (D.X k) := Module.Finite.of_basis (b k)
  have hX (k : ℤ) : finrank K (D.X k) = rankTwoTwoTerm k := by
    rw [finrank_eq_card_basis (b k), Fintype.card_fin]
  have hrange10 : finrank K (LinearMap.range (D.d 1 0).hom) = 2 := by
    rw [htop, finrank_top, hX 0]
    rfl
  refine (_root_.HomologicalComplex.exactAt_iff_finrank_add_finrank D (ChainComplex.prev ℤ i)
    (ChainComplex.next ℤ i)).2 ?_
  by_cases hi0 : i = 0
  · subst hi0
    have hout : finrank K (LinearMap.range (D.d 0 (-1)).hom) = 0 :=
      Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans (by simp [hX, rankTwoTwoTerm]))
    rw [zero_add, zero_sub, hrange10, hout, hX 0]
    rfl
  · by_cases hi1 : i = 1
    · subst hi1
      have hin : finrank K (LinearMap.range (D.d 2 1).hom) = 0 :=
        Nat.eq_zero_of_le_zero
          ((LinearMap.finrank_range_le _).trans (by simp [hX, rankTwoTwoTerm]))
      rw [show (1 : ℤ) + 1 = 2 from rfl, sub_self, hin, hrange10, hX 1]
      rfl
    · have h0 : rankTwoTwoTerm i = 0 := by simp [rankTwoTwoTerm, hi0, hi1]
      have hin : finrank K (LinearMap.range (D.d (i + 1) i).hom) = 0 :=
        Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans (by simp [hX, h0]))
      have hout : finrank K (LinearMap.range (D.d i (i - 1)).hom) = 0 :=
        Nat.eq_zero_of_le_zero ((LinearMap.finrank_range_le _).trans (by simp [hX, h0]))
      simp [hin, hout, hX, h0]

private def rankTwoDegZero (i : ℤ) : ℕ := if i = 0 then 2 else 0

private def zeroDiffComplex : ChainComplex (ModuleCat.{0} (NovikovSeries ℤ (ZMod 2) 0)) ℤ :=
  ChainComplex.of (fun i ↦ ModuleCat.of _ (Fin (rankTwoDegZero i) → NovikovSeries ℤ (ZMod 2) 0))
    (fun _ ↦ 0) (fun _ ↦ rfl)

private def zeroDiffBasis (i : ℤ) :
    Basis (Fin (rankTwoDegZero i)) (NovikovSeries ℤ (ZMod 2) 0) (zeroDiffComplex.X i) :=
  Pi.basisFun _ (Fin (rankTwoDegZero i))

private theorem not_acyclic_zeroDiff_matrixBaseChange {K : Type*} [Field K]
    (φ : NovikovSeries ℤ (ZMod 2) 0 →+* K) :
    ¬(zeroDiffComplex.matrixBaseChange zeroDiffBasis φ).Acyclic := by
  intro hp
  let D := zeroDiffComplex.matrixBaseChange zeroDiffBasis φ
  let b := zeroDiffComplex.matrixBaseChangeBasis zeroDiffBasis φ
  have (k : ℤ) : Module.Finite K (D.X k) := Module.Finite.of_basis (b k)
  have hX (k : ℤ) : finrank K (D.X k) = rankTwoDegZero k := by
    rw [finrank_eq_card_basis (b k), Fintype.card_fin]
  have hin : finrank K (LinearMap.range (D.d (0 + 1) 0).hom) = 0 :=
    Nat.eq_zero_of_le_zero ((LinearMap.finrank_range_le _).trans (by simp [hX, rankTwoDegZero]))
  have hout : finrank K (LinearMap.range (D.d 0 (0 - 1)).hom) = 0 :=
    Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans (by simp [hX, rankTwoDegZero]))
  have hex := (_root_.HomologicalComplex.exactAt_iff_finrank_add_finrank D
    (ChainComplex.prev ℤ 0) (ChainComplex.next ℤ 0)).1 (hp 0)
  rw [hX 0, hin, hout] at hex
  simp [rankTwoDegZero] at hex

attribute [local instance] Ideal.Quotient.field in
/-- **Three-way non-vacuity trichotomy over `Nov(ℤ, ℤ/2ℤ, 0)`:** bounded based complexes over the
nontrivial ring `NovikovSeries ℤ (ZMod 2) 0` realize (1) a unit Novikov torsion class (`IsUnit`),
(2) a nonzero non-unit Novikov torsion class (`≠ 0 ∧ ¬IsUnit`), and (3) the zero class (`= 0`). -/
theorem exists_novikovTorsionClass_trichotomy :
    (∃ (n : ℤ → ℕ) (C : ChainComplex (ModuleCat.{0} (NovikovSeries ℤ (ZMod 2) 0)) ℤ)
        (c : ∀ i, Basis (Fin (n i)) (NovikovSeries ℤ (ZMod 2) 0) (C.X i)),
      {i | n i ≠ 0}.Finite ∧ n 0 = 2 ∧
        IsUnit (HomologicalComplex.novikovSeriesReidemeisterTorsionClass (R := ℤ) (H := ZMod 2)
          (N := 0) C c (FractionRing (NovikovSeries ℤ (ZMod 2) 0)))) ∧
    (∃ (n : ℤ → ℕ) (C : ChainComplex (ModuleCat.{0} (NovikovSeries ℤ (ZMod 2) 0)) ℤ)
        (c : ∀ i, Basis (Fin (n i)) (NovikovSeries ℤ (ZMod 2) 0) (C.X i)),
      {i | n i ≠ 0}.Finite ∧
        HomologicalComplex.novikovSeriesReidemeisterTorsionClass (R := ℤ) (H := ZMod 2) (N := 0) C c
          (FractionRing (NovikovSeries ℤ (ZMod 2) 0)) ≠ 0 ∧
        ¬IsUnit (HomologicalComplex.novikovSeriesReidemeisterTorsionClass (R := ℤ) (H := ZMod 2)
          (N := 0) C c (FractionRing (NovikovSeries ℤ (ZMod 2) 0)))) ∧
    (∃ (n : ℤ → ℕ) (C : ChainComplex (ModuleCat.{0} (NovikovSeries ℤ (ZMod 2) 0)) ℤ)
        (c : ∀ i, Basis (Fin (n i)) (NovikovSeries ℤ (ZMod 2) 0) (C.X i)),
      {i | n i ≠ 0}.Finite ∧ n 0 = 2 ∧
        HomologicalComplex.novikovSeriesReidemeisterTorsionClass (R := ℤ) (H := ZMod 2) (N := 0) C c
          (FractionRing (NovikovSeries ℤ (ZMod 2) 0)) = 0) := by
  have hfin2 : {i | rankTwoTwoTerm i ≠ 0}.Finite :=
    (Set.toFinite ({0, 1} : Set ℤ)).subset fun i hi ↦ by
      by_contra h01
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h01
      exact hi (ite_eq_right_iff.2 fun h' ↦ (h01 h').elim)
  have hfin1 : {i | twoTermRank i ≠ 0}.Finite := by
    by_contra hnf
    exact novikovTorsionClass_ne_zero
      (HomologicalComplex.componentwiseReidemeisterTorsionClass_of_not_finite hnf)
  have hfin0 : {i | rankTwoDegZero i ≠ 0}.Finite :=
    (Set.finite_singleton 0).subset fun i hi ↦ by
      by_contra h0
      exact hi (ite_eq_right_iff.2 fun h' ↦ (h0 h').elim)
  refine ⟨⟨rankTwoTwoTerm, unitTwoTermComplex, unitTwoTermBasis, hfin2, rfl, ?_⟩,
    ⟨twoTermRank, twoTermComplex, twoTermBasis, hfin1,
      novikovTorsionClass_ne_zero, not_isUnit_novikovTorsionClass⟩,
    ⟨rankTwoDegZero, zeroDiffComplex, zeroDiffBasis, hfin0, rfl, ?_⟩⟩
  · rw [HomologicalComplex.novikovSeriesReidemeisterTorsionClass_def,
      HomologicalComplex.isUnit_componentwiseReidemeisterTorsionClass_iff hfin2]
    exact fun _ ↦ acyclic_unitTwoTerm_matrixBaseChange _
  · rw [HomologicalComplex.novikovSeriesReidemeisterTorsionClass_def,
      HomologicalComplex.componentwiseReidemeisterTorsionClass_eq_zero_iff hfin0]
    exact fun _ ↦ not_acyclic_zeroDiff_matrixBaseChange _

end PartialAcyclicityExample
end NovikovSeries

end PaperLib
