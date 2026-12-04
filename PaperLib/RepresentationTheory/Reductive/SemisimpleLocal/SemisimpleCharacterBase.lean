/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import PaperLib.RepresentationTheory.AlgebraicGroup.BorelCovering
import PaperLib.RepresentationTheory.AlgebraicGroup.SolvableTorusCover
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Connected.Product
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Commutative
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.Algebra.AlgebraicGroup.Smooth.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
import TauCeti.Algebra.AlgebraicGroup.Solvable.CharacterKernel
import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.TensorProduct.PointSeparation

/-!
# Maximal Torus Conjugacy in Solvable Groups and Torus-Trivial Characters

This module proves, under standard Lean axioms over an algebraically closed field `K` of arbitrary
characteristic, the conjugacy of maximal tori in smooth connected solvable affine algebraic groups
and the triviality of algebraic characters vanishing on a maximal torus.

## Main results

* `PaperLib.RepresentationTheory.SemisimpleLocal.isMaximalTorus_map_of_le`: the image of a maximal
  torus Hopf ideal in a closed subgroup containing it remains a maximal torus.
* `PaperLib.RepresentationTheory.SemisimpleLocal.isMaximalTorus_conjugate`: any rational conjugate
  of a maximal torus Hopf ideal is a maximal torus.
* `SemisimpleLocal.exists_conjugate_eq_of_isMaximalTorus_of_isSolvable`: any two maximal tori in a
  smooth connected solvable affine algebraic group over an algebraically closed field are conjugate
  by a rational point.
* `PaperLib.RepresentationTheory.SemisimpleLocal.groupLike_eq_one_of_torus_trivial`: every
  group-like element of a smooth connected affine algebraic group over an algebraically closed
  field whose restriction to a maximal torus is `1` equals `1`.

## References

* A. Borel, *Linear Algebraic Groups* (1991), Graduate Texts in Mathematics 126, Theorem 10.6(4),
  doi:10.1007/978-1-4612-0941-6.
* J. S. Milne, *Algebraic Groups* (2017), Cambridge Studies in Advanced Mathematics 170,
  Theorem 16.33, doi:10.1017/9781316711736.
* T. A. Springer, *Linear Algebraic Groups* (1998), Progress in Mathematics 9, Theorem 6.3.5(iv),
  doi:10.1007/978-0-8176-4840-4.

## Tags

solvable algebraic group, maximal torus, conjugacy, group-like element, character
-/

public section

namespace PaperLib.RepresentationTheory.SemisimpleLocal

open CategoryTheory WithConv TauCeti
open scoped TensorProduct

universe u

section BasicHelpers

private lemma isSolvable_of_injective_monoidHom {G H : Type*} [Group G] [Group H]
    [Group.IsSolvable H] (f : G →* H) (hf : Function.Injective f) : Group.IsSolvable G := by
  let e : G ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  exact Group.isSolvable_of_ker_le_range (f := (1 : Unit →* G)) (g := e.toMonoidHom)
    fun g hg ↦ ⟨(), (e.injective (by simpa using hg)).symm⟩

private lemma isSolvable_of_geometricallySolvable {K : Type u} [Field K]
    (H : CommHopfAlgCat.{u} K) (h : geometricallySolvablePointsCommHopfAlgProperty K H) :
    Group.IsSolvable (WithConv (H →ₐ[K] K)) := by
  have : Group.IsSolvable (WithConv (H →ₐ[K] AlgebraicClosure K)) :=
    (geometricallySolvablePointsCommHopfAlgProperty_iff K H).mp h
  refine isSolvable_of_injective_monoidHom (HopfAlgebra.mapPoints (H := H)
    (CommAlgCat.ofHom (Algebra.ofId K (AlgebraicClosure K)))).hom fun g₁ g₂ heq ↦ ?_
  apply WithConv.ofConv_injective; ext a
  have ha := congrArg (fun f : WithConv (H →ₐ[K] AlgebraicClosure K) ↦ f.ofConv a) heq
  rw [HopfAlgebra.mapPoints_apply, HopfAlgebra.mapPoints_apply] at ha
  exact (algebraMap K (AlgebraicClosure K)).injective ha

private lemma isDomain_of_smooth_of_connected {K : Type u} [Field K] [IsAlgClosed K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) [Algebra.Smooth K H.obj]
    [ConnectedSpace (PrimeSpectrum H.obj)] : IsDomain H.obj := by
  have : IsReduced H.obj := TauCeti.isReduced_of_smooth K H.obj
  have : IrreducibleSpace (PrimeSpectrum H.obj) :=
    CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace K H.obj
  have hbot : (⊥ : Ideal H.obj).IsPrime := by
    simpa [nilradical_eq_zero] using
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical (R := H.obj)).mp inferInstance
  have : Nontrivial H.obj := ⟨⟨0, 1, fun h01 ↦ hbot.ne_top
    (Ideal.eq_top_of_isUnit_mem _ (by rw [← h01]; exact Ideal.zero_mem _) isUnit_one)⟩⟩
  have : NoZeroDivisors H.obj := ⟨fun {a b} hab ↦ by
    simpa [Ideal.mem_bot] using hbot.mem_or_mem (show a * b ∈ (⊥ : Ideal H.obj) by simpa using hab)⟩
  exact NoZeroDivisors.to_isDomain H.obj

private lemma isDomain_splitTorus {K : Type u} [Field K] [IsAlgClosed K] (n : ℕ) :
    IsDomain (MonoidAlgebra K (SplitTorus.characterGroup (ULift.{u, 0} (Fin n)))) := by
  let X := SplitTorus.characterGroup (ULift.{u, 0} (Fin n))
  have hT := (splitTorusCommHopfAlgProperty_coordinateRing K X).torus K _
  have : Algebra.Smooth K (DiagonalizableGroup.coordinateRing K X).obj :=
    (smoothCommHopfAlgProperty_iff _).mp (hT.smooth K _)
  have : ConnectedSpace (PrimeSpectrum (DiagonalizableGroup.coordinateRing K X).obj) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K _).mp
      (hT.geometricallyConnected K _)
  exact isDomain_of_smooth_of_connected (DiagonalizableGroup.coordinateRing K X)

private lemma conv_mul_apply_groupLike {K H A : Type u} [CommRing K] [CommRing H] [HopfAlgebra K H]
    [CommRing A] [Algebra K A] (f g : WithConv (H →ₐ[K] A)) (x : GroupLike K H) :
    (f * g).ofConv x.1 = f.ofConv x.1 * g.ofConv x.1 := by
  change (LinearMap.mul' K A ∘ₗ TensorProduct.map f.ofConv.toLinearMap g.ofConv.toLinearMap ∘ₗ
    Coalgebra.comul) x.1 = _
  simp only [LinearMap.comp_apply, x.2.comul_eq_tmul_self, TensorProduct.map_tmul,
    AlgHom.toLinearMap_apply, LinearMap.mul'_apply]

private lemma conv_one_apply_groupLike {K H A : Type u} [CommRing K] [CommRing H] [HopfAlgebra K H]
    [CommRing A] [Algebra K A] (x : GroupLike K H) :
    (1 : WithConv (H →ₐ[K] A)).ofConv x.1 = 1 := by
  change Algebra.ofId K A (Coalgebra.counit (R := K) x.1) = 1; rw [x.2.counit_eq_one, map_one]

private lemma conv_conj_apply_groupLike {K H A : Type u} [CommRing K] [CommRing H]
    [HopfAlgebra K H] [CommRing A] [Algebra K A]
    (a b : WithConv (H →ₐ[K] A)) (x : GroupLike K H) :
    (a * b * a⁻¹).ofConv x.1 = b.ofConv x.1 := by
  have hinv : a.ofConv x.1 * a⁻¹.ofConv x.1 = 1 := by
    rw [← conv_mul_apply_groupLike, mul_inv_cancel, conv_one_apply_groupLike]
  rw [conv_mul_apply_groupLike, conv_mul_apply_groupLike, mul_right_comm, hinv, one_mul]

private lemma conjugationAlgHom_groupLike {K H : Type u} [CommRing K] [CommRing H]
    [HopfAlgebra K H] (x : GroupLike K H) :
    HopfAlgebra.conjugationAlgHom (R := K) (H := H) x.1 = 1 ⊗ₜ[K] x.1 := by
  simpa [conv_conj_apply_groupLike] using congrArg
    (fun f : WithConv (H →ₐ[K] H ⊗[K] H) ↦ f.ofConv x.1) (HopfAlgebra.toConv_conjugationAlgHom)

private lemma pointConjugationAlgHom_groupLike {K H : Type u} [CommRing K] [CommRing H]
    [HopfAlgebra K H] (g : WithConv (H →ₐ[K] K)) (x : GroupLike K H) :
    HopfAlgebra.pointConjugationAlgHom g x.1 = x.1 := by
  simpa [conv_conj_apply_groupLike] using congrArg
    (fun f : WithConv (H →ₐ[K] H) ↦ f.ofConv x.1) (HopfAlgebra.toConv_pointConjugationAlgHom g)

private lemma mkBialgHom_surjective {K H : Type u} [CommRing K] [CommRing H] [HopfAlgebra K H]
    (I : HopfIdeal K H) : Function.Surjective (Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal) :=
  Ideal.Quotient.mk_surjective

private noncomputable def quotientComapIso {K : Type u} [Field K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) (I : HopfIdeal K H.obj)
    (J : HopfIdeal K (H.quotient I).obj) :
    H.quotient (J.comapOfSurjective (Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal)
      (mkBialgHom_surjective I)) ≅ (H.quotient I).quotient J := by
  let q := Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal
  let J' := J.comapOfSurjective q (mkBialgHom_surjective I)
  have hker : J'.toIdeal ≤
      RingHom.ker ((Bialgebra.Quotient.mkBialgHom (R := K) J.toIdeal).comp q).toAlgHom.toRingHom :=
    fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      ((HopfIdeal.mem_comapOfSurjective (I := J) (f := q)).mp ha)
  let f := Bialgebra.Quotient.liftBialgHom J'.toIdeal
    ((Bialgebra.Quotient.mkBialgHom (R := K) J.toIdeal).comp q) hker
  let e : (H.quotient J').obj ≃ₐc[K] ((H.quotient I).quotient J).obj :=
    BialgEquiv.ofBijective f
      ⟨fun u v huv ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
        rw [Ideal.Quotient.eq]
        have h1 : Ideal.Quotient.mk J.toIdeal (q (a - b)) = 0 := by
          simp only [f, Bialgebra.Quotient.liftBialgHom_mk, BialgHom.comp_apply] at huv
          change Ideal.Quotient.mk J.toIdeal (q a) = Ideal.Quotient.mk J.toIdeal (q b) at huv
          rw [map_sub, map_sub, sub_eq_zero]; exact huv
        exact (HopfIdeal.mem_comapOfSurjective (I := J) (f := q)).mpr
          (Ideal.Quotient.eq_zero_iff_mem.mp h1),
       fun w ↦ by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective w
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
        exact ⟨Ideal.Quotient.mk J'.toIdeal a,
          Bialgebra.Quotient.liftBialgHom_mk J'.toIdeal _ hker a⟩⟩
  exact ObjectProperty.isoMk _ (CommHopfAlgCat.isoMk e)

private noncomputable def quotientMapIso {K : Type u} [Field K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) {I J : HopfIdeal K H.obj} (hle : I ≤ J) :
    (H.quotient I).quotient (J.map (Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal)) ≅
      H.quotient J := by
  let q := Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal
  let Jbar := J.map q
  have hkerI : I.toIdeal ≤
      RingHom.ker (Bialgebra.Quotient.mkBialgHom (R := K) J.toIdeal).toAlgHom.toRingHom :=
    fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha)
  let g := Bialgebra.Quotient.liftBialgHom I.toIdeal
    (Bialgebra.Quotient.mkBialgHom (R := K) J.toIdeal) hkerI
  have hkerJ : Jbar.toIdeal ≤ RingHom.ker g.toAlgHom.toRingHom := fun u hu ↦ by
    obtain ⟨a, ha, rfl⟩ := (HopfIdeal.mem_map_iff_of_surjective (mkBialgHom_surjective I)).mp hu
    change g (Ideal.Quotient.mk I.toIdeal a) = 0
    rw [Bialgebra.Quotient.liftBialgHom_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let e : ((H.quotient I).quotient Jbar).obj ≃ₐc[K] (H.quotient J).obj :=
    BialgEquiv.ofBijective (Bialgebra.Quotient.liftBialgHom Jbar.toIdeal g hkerJ)
      ⟨fun u v huv ↦ by
        obtain ⟨u', rfl⟩ := Ideal.Quotient.mk_surjective u
        obtain ⟨v', rfl⟩ := Ideal.Quotient.mk_surjective v
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u'
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v'
        rw [Ideal.Quotient.eq]
        have hab : a - b ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
          simp only [Bialgebra.Quotient.liftBialgHom_mk, g] at huv
          rw [map_sub, sub_eq_zero]; exact huv)
        simpa [q, map_sub] using HopfIdeal.mem_map_of_mem q hab,
       fun w ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
        exact ⟨Ideal.Quotient.mk Jbar.toIdeal (Ideal.Quotient.mk I.toIdeal a), by
          simp only [Bialgebra.Quotient.liftBialgHom_mk, g]; rfl⟩⟩
  exact ObjectProperty.isoMk _ (CommHopfAlgCat.isoMk e)

/-- The image of a maximal torus Hopf ideal in a closed subgroup containing it is a maximal
torus of that subgroup. -/
theorem isMaximalTorus_map_of_le {K : Type u} [Field K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) {I_B I_T : HopfIdeal K H.obj}
    (hT : HopfIdeal.IsMaximalTorus K H.obj I_T) (hBT : I_B ≤ I_T) :
    HopfIdeal.IsMaximalTorus K (H.quotient I_B).obj
      (I_T.map (Bialgebra.Quotient.mkBialgHom (R := K) I_B.toIdeal)) := by
  let qB := Bialgebra.Quotient.mkBialgHom (R := K) I_B.toIdeal
  have ⟨hT_torus, hT_max⟩ := (HopfIdeal.isMaximalTorus_iff K H.obj I_T).mp hT
  rw [HopfIdeal.isMaximalTorus_iff]
  refine ⟨(torusCommHopfAlgProperty K).prop_of_iso (quotientMapIso H hBT).symm hT_torus,
    fun J hJ hJle u hu ↦ ?_⟩
  let J' := J.comapOfSurjective qB (mkBialgHom_surjective I_B)
  have hJ'_le : J' ≤ I_T := fun a ha ↦ by
    obtain ⟨b, hb, hba⟩ := (HopfIdeal.mem_map_iff_of_surjective (mkBialgHom_surjective I_B)).mp
      (hJle ((HopfIdeal.mem_comapOfSurjective (I := J)).mp ha))
    simpa using I_T.toIdeal.sub_mem hb (hBT (Ideal.Quotient.eq.mp hba))
  obtain ⟨a, ha, rfl⟩ := (HopfIdeal.mem_map_iff_of_surjective (mkBialgHom_surjective I_B)).mp hu
  exact (HopfIdeal.mem_comapOfSurjective (I := J)).mp (hT_max J'
    ((torusCommHopfAlgProperty K).prop_of_iso (quotientComapIso H I_B J).symm hJ) hJ'_le ha)

/-- Any rational conjugate of a maximal torus Hopf ideal is a maximal torus. -/
theorem isMaximalTorus_conjugate {K : Type u} [Field K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) {I : HopfIdeal K H.obj}
    (hT : HopfIdeal.IsMaximalTorus K H.obj I) (g : WithConv (H.obj →ₐ[K] K)) :
    HopfIdeal.IsMaximalTorus K H.obj (I.conjugate g) := by
  have ⟨hT_torus, hT_max⟩ := (HopfIdeal.isMaximalTorus_iff K H.obj I).mp hT
  rw [HopfIdeal.isMaximalTorus_iff]
  refine ⟨(torusCommHopfAlgProperty K).prop_of_iso (I.quotientConjugationIso _ g rfl).symm hT_torus,
    fun J hJ hJle ↦ ?_⟩
  simpa [HopfIdeal.conjugate_conjugate_inv] using HopfIdeal.conjugate_mono g
    (hT_max (J.conjugate g⁻¹) ((torusCommHopfAlgProperty K).prop_of_iso
      (J.quotientConjugationIso _ g⁻¹ rfl).symm hJ)
      (by rw [← I.conjugate_inv_conjugate g]; exact HopfIdeal.conjugate_mono g⁻¹ hJle))

private lemma exists_ne_zero_mem_range_conjugation {K : Type u} [Field K] [IsAlgClosed K]
    (B : FiniteTypeCommHopfAlgCat.{u, u} K)
    [Algebra.Smooth K B.obj] [ConnectedSpace (PrimeSpectrum B.obj)]
    (C : HopfIdeal K B.obj)
    (hdom : Function.Injective (AlgebraicGroup.conjugationQuotientAlgHom (k := K) (H := B.obj) C)) :
    ∃ f : B.obj, f ≠ 0 ∧ ∀ b₀ : WithConv (B.obj →ₐ[K] K), b₀.ofConv f ≠ 0 →
      ∃ (x : WithConv (B.obj →ₐ[K] K)) (c : WithConv ((B.obj ⧸ C.toIdeal) →ₐ[K] K)),
        x * BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom C.toIdeal) c * x⁻¹ = b₀ := by
  have : IsDomain B.obj := isDomain_of_smooth_of_connected B
  have : IsNoetherianRing B.obj := Algebra.FiniteType.isNoetherianRing K B.obj
  have hftProd : Algebra.FiniteType K (B.obj ⊗[K] (B.obj ⧸ C.toIdeal)) :=
    (B.tensorProduct (B.quotient C)).property
  let φ := AlgebraicGroup.conjugationQuotientAlgHom (k := K) (H := B.obj) C
  have hfp : φ.toRingHom.FinitePresentation := by
    have hcomp : φ.toRingHom.comp (algebraMap K B.obj) =
        algebraMap K (B.obj ⊗[K] (B.obj ⧸ C.toIdeal)) := by ext r; exact AlgHom.commutes φ r
    have hft : φ.toRingHom.FiniteType := RingHom.FiniteType.of_comp_finiteType
      (hcomp.symm ▸ (RingHom.finiteType_algebraMap).mpr hftProd)
    let _ : Algebra B.obj (B.obj ⊗[K] (B.obj ⧸ C.toIdeal)) := φ.toRingHom.toAlgebra
    change (algebraMap B.obj (B.obj ⊗[K] (B.obj ⧸ C.toIdeal))).FinitePresentation
    rw [RingHom.finitePresentation_algebraMap]
    exact Algebra.FinitePresentation.of_finiteType.mp (RingHom.finiteType_algebraMap.mp hft)
  have hdense : closure (Set.range (PrimeSpectrum.comap φ.toRingHom)) = Set.univ := by
    have hker : RingHom.ker φ.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp hdom
    rw [PrimeSpectrum.closure_range_comap, hker]; ext; simp
  have hne_int : (interior (Set.range (PrimeSpectrum.comap φ.toRingHom))).Nonempty := by
    have hnd := (PrimeSpectrum.isConstructible_range_comap hfp).isNowhereDense_frontier
    rw [frontier, hdense, ← Set.compl_eq_univ_sdiff] at hnd
    have hint : interior (interior (Set.range (PrimeSpectrum.comap φ.toRingHom)))ᶜ = ∅ := by
      simpa [IsNowhereDense, isOpen_interior.isClosed_compl.closure_eq] using hnd
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.compl_empty, interior_univ] at hint; exact Set.univ_nonempty.ne_empty hint
  obtain ⟨P₀, hP₀⟩ := hne_int
  obtain ⟨_, ⟨f, rfl⟩, hP₀f, hf_sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp isOpen_interior P₀ hP₀
  refine ⟨f, fun hf0 ↦ by simp [hf0] at hP₀f, fun b₀ hb₀ ↦ ?_⟩
  obtain ⟨Q, hQ⟩ : b₀.ofConv.kernelPoint ∈ Set.range (PrimeSpectrum.comap φ.toRingHom) :=
    interior_subset (hf_sub (by
      change f ∉ b₀.ofConv.kernelPoint.asIdeal
      rw [AlgHom.kernelPoint_asIdeal]; simpa [RingHom.mem_ker] using hb₀))
  obtain ⟨ψ, hQ_le, _⟩ := TauCeti.exists_algHom_apply_ne_zero_of_notMem_radical (k := K) (K := K)
    Q.asIdeal (by rw [Q.isPrime.radical]; exact Q.isPrime.one_notMem)
  have hcomap_eq : RingHom.ker (ψ.comp φ).toRingHom = RingHom.ker b₀.ofConv.toRingHom := by
    have hle : RingHom.ker b₀.ofConv.toRingHom ≤ RingHom.ker (ψ.comp φ).toRingHom := by
      have h1 : Ideal.comap φ.toRingHom Q.asIdeal = RingHom.ker b₀.ofConv.toRingHom := by
        have := congrArg PrimeSpectrum.asIdeal hQ; rwa [AlgHom.kernelPoint_asIdeal] at this
      rw [← h1]; exact fun a ha ↦ hQ_le ha
    exact ((AlgHom.ker_isMaximal b₀.ofConv).eq_of_le (AlgHom.ker_isMaximal (ψ.comp φ)).ne_top
      hle).symm
  let x : WithConv (B.obj →ₐ[K] K) := WithConv.toConv (ψ.comp Algebra.TensorProduct.includeLeft)
  let c : WithConv ((B.obj ⧸ C.toIdeal) →ₐ[K] K) :=
    WithConv.toConv (ψ.comp Algebra.TensorProduct.includeRight)
  refine ⟨x, c, WithConv.ofConv_injective ?_⟩
  have hψ_prod : ψ = Algebra.TensorProduct.productMap x.ofConv c.ofConv := by
    apply Algebra.TensorProduct.ext'; intro a b; simp [x, c]
  have hcomp : ψ.comp φ = b₀.ofConv := by
    ext a
    have hsub : a - algebraMap K B.obj (b₀.ofConv a) ∈ RingHom.ker (ψ.comp φ).toRingHom :=
      hcomap_eq.symm ▸ (by simp [RingHom.mem_ker])
    have hzero : ψ (φ (a - algebraMap K B.obj (b₀.ofConv a))) = 0 := hsub
    rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes] at hzero; exact sub_eq_zero.mp hzero
  have hmul := AlgebraicGroup.productMap_comp_conjugationQuotientAlgHom (k := K) (H := B.obj) C x c
  rw [← hψ_prod] at hmul; exact hmul.symm.trans hcomp

private lemma splitTorus_surjection_of_torus {K : Type u} [Field K] [IsAlgClosed K]
    {H : FiniteTypeCommHopfAlgCat.{u, u} K} {I : HopfIdeal K H.obj}
    (hT : torusCommHopfAlgProperty K (H.quotient I)) :
    ∃ (n : ℕ)
      (π : H.obj →ₐc[K] MonoidAlgebra K (SplitTorus.characterGroup (ULift.{u, 0} (Fin n))))
      (hπ : Function.Surjective π), HopfIdeal.kerOfSurjective π hπ = I := by
  obtain ⟨n, ⟨iso⟩⟩ := (splitTorusCommHopfAlgProperty_iff K (H.quotient I)).mp
    (hT.split K (H.quotient I))
  let e : (H.quotient I).obj ≃ₐc[K]
      MonoidAlgebra K (SplitTorus.characterGroup (ULift.{u, 0} (Fin n))) :=
    BialgEquiv.ofBijective (FiniteTypeCommHopfAlgCat.toBialgHom iso.inv)
      (ConcreteCategory.bijective_of_isIso iso.inv.hom)
  let π := e.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal)
  have hπ : Function.Surjective π := e.surjective.comp (mkBialgHom_surjective I)
  refine ⟨n, π, hπ, ?_⟩
  ext x; rw [HopfIdeal.mem_kerOfSurjective]
  change e (Ideal.Quotient.mk I.toIdeal x) = 0 ↔ x ∈ I.toIdeal
  rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]

private lemma isSemisimplePoint_splitTorus {K : Type u} [Field K] [IsAlgClosed K] (n : ℕ)
    (t : WithConv (MonoidAlgebra K (SplitTorus.characterGroup (ULift.{u, 0} (Fin n))) →ₐ[K] K)) :
    HopfAlgebra.IsSemisimplePoint t := by
  let X := SplitTorus.characterGroup (ULift.{u, 0} (Fin n))
  have hT := (splitTorusCommHopfAlgProperty_coordinateRing K X).torus K _
  have : Algebra.Smooth K (DiagonalizableGroup.coordinateRing K X).obj :=
    (smoothCommHopfAlgProperty_iff _).mp (hT.smooth K _)
  have : IsReduced (DiagonalizableGroup.coordinateRing K X).obj := TauCeti.isReduced_of_smooth K _
  exact ((DiagonalizableGroup.groupLikeSpannedProperty_iff_isCocomm_and_forall_isSemisimplePoint
    (DiagonalizableGroup.coordinateRing K X)).mp
      ((splitTorusCommHopfAlgProperty_coordinateRing K X).groupLikeSpanned K _)).2 t

private lemma torus_of_injective_tensor_splitTorus {K : Type u} [Field K] [IsAlgClosed K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) (n₁ n₂ : ℕ)
    (ι : H.obj →ₐc[K]
      ((DiagonalizableGroup.coordinateRing K
          (SplitTorus.characterGroup (ULift.{u, 0} (Fin n₁)))).tensorProduct
        (DiagonalizableGroup.coordinateRing K
          (SplitTorus.characterGroup (ULift.{u, 0} (Fin n₂))))).obj)
    (hι : Function.Injective ι) : torusCommHopfAlgProperty K H := by
  let X₁ := SplitTorus.characterGroup (ULift.{u, 0} (Fin n₁))
  let X₂ := SplitTorus.characterGroup (ULift.{u, 0} (Fin n₂))
  let P := (DiagonalizableGroup.coordinateRing K X₁).tensorProduct
    (DiagonalizableGroup.coordinateRing K X₂)
  have hT₁ := (splitTorusCommHopfAlgProperty_coordinateRing K X₁).torus K _
  have hT₂ := (splitTorusCommHopfAlgProperty_coordinateRing K X₂).torus K _
  have : Algebra.Smooth K P.obj := (smoothCommHopfAlgProperty_iff P.obj).mp
    (smoothCommHopfAlgProperty.tensorProduct _ _ (hT₁.smooth K _) (hT₂.smooth K _))
  have : ConnectedSpace (PrimeSpectrum P.obj) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K P.obj).mp
      (geometricallyConnectedCommHopfAlgProperty.tensorProduct _ _
        (hT₁.geometricallyConnected K _) (hT₂.geometricallyConnected K _))
  have : IsDomain P.obj := isDomain_of_smooth_of_connected P
  have : IsDomain H.obj := hι.isDomain ι.toAlgHom.toRingHom
  have hH_cocomm : Coalgebra.IsCocomm K H.obj := by
    have hPc : Coalgebra.IsCocomm K P.obj := inferInstance
    constructor; ext u
    have hmap_inj : Function.Injective (TensorProduct.map ι.toLinearMap ι.toLinearMap) := by
      rw [show TensorProduct.map ι.toLinearMap ι.toLinearMap =
          (LinearMap.lTensor P.obj ι.toLinearMap).comp
            (LinearMap.rTensor H.obj ι.toLinearMap) by ext x y; rfl]
      exact (Module.Flat.lTensor_preserves_injective_linearMap _ hι).comp
        (Module.Flat.rTensor_preserves_injective_linearMap _ hι)
    apply hmap_inj
    change TensorProduct.map ι.toLinearMap ι.toLinearMap
        (TensorProduct.comm K _ _ (Coalgebra.comul u)) =
      TensorProduct.map ι.toLinearMap ι.toLinearMap (Coalgebra.comul u)
    have hcomm_nat : ∀ t : H.obj ⊗[K] H.obj,
        TensorProduct.map ι.toLinearMap ι.toLinearMap (TensorProduct.comm K _ _ t) =
          TensorProduct.comm K _ _ (TensorProduct.map ι.toLinearMap ι.toLinearMap t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul _ _ => rfl | add _ _ hx hy => simp only [map_add, hx, hy]
    rw [hcomm_nat, show TensorProduct.map ι.toLinearMap ι.toLinearMap (Coalgebra.comul u) =
      Coalgebra.comul (ι u) from LinearMap.congr_fun ι.map_comp_comul u]
    exact LinearMap.congr_fun hPc.comm_comp_comul (ι u)
  have hH_ss : ∀ g : WithConv (H.obj →ₐ[K] K), HopfAlgebra.IsSemisimplePoint g := fun g ↦ by
    let fH : H.obj ⟶ P.obj := CommHopfAlgCat.ofHom ι
    have hker_bot : HopfIdeal.ker fH.hom = ⊥ := by
      ext u; rw [HopfIdeal.mem_ker]
      exact ⟨fun h ↦ by
        have h0 : u = 0 := hι (by simpa [fH] using h)
        rw [h0]; exact Ideal.zero_mem _,
       fun h ↦ by
        have h0 : u = 0 := Ideal.mem_bot.mp h
        rw [h0, map_zero]⟩
    have : Algebra.FiniteType K P.obj := P.property
    have : Algebra.IsGeometricallyReduced K P.obj :=
      TauCeti.isGeometricallyReduced_of_smooth K P.obj
    have hmk_iso : IsIso (CommHopfAlgCat.mkImage fH) := by
      let eBot : H.obj.quotient (HopfIdeal.ker fH.hom) ≅ H.obj :=
        eqToIso (congrArg (CommHopfAlgCat.quotient H.obj) hker_bot) ≪≫
          CommHopfAlgCat.quotientBotIso H.obj
      rw [show CommHopfAlgCat.mkImage fH = eBot.inv by
        change CommHopfAlgCat.mkQuotient H.obj (HopfIdeal.ker fH.hom) =
          (CommHopfAlgCat.quotientBotIso H.obj).inv ≫
            eqToHom (congrArg (CommHopfAlgCat.quotient H.obj) hker_bot.symm)
        rw [CommHopfAlgCat.quotientBotIso_inv, CommHopfAlgCat.mkQuotient_comp_eqToHom hker_bot]]
      infer_instance
    have hff : fH.hom.toAlgHom.toRingHom.FaithfullyFlat := by
      rw [← CommHopfAlgCat.mkImage_comp_imageι fH]
      have h1 := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
        (RingHom.FaithfullyFlat.of_bijective ((CommHopfAlgCat.ofIso
          (asIso (CommHopfAlgCat.mkImage fH))).toAlgEquiv.toRingEquiv).bijective)
      have h2 := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
        (CommHopfAlgCat.faithfullyFlat_imageι fH)
      rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
      refine ⟨h1.1.comp h2.1, fun p ↦ ?_⟩
      obtain ⟨q, rfl⟩ := h1.2 p; obtain ⟨r, rfl⟩ := h2.2 q; exact ⟨r, rfl⟩
    obtain ⟨p, rfl⟩ := AlgebraicGroup.surjective_mapDomain_of_faithfullyFlat fH hff g
    exact ((HopfAlgebra.isSemisimplePoint_pointsMulEquiv_iff p).mpr
      ⟨isSemisimplePoint_splitTorus n₁ _, isSemisimplePoint_splitTorus n₂ _⟩).mapDomain fH.hom
  have hH_gl :=
    (DiagonalizableGroup.groupLikeSpannedProperty_iff_isCocomm_and_forall_isSemisimplePoint H).mpr
      ⟨hH_cocomm, hH_ss⟩
  exact (splitTorusCommHopfAlgProperty.of_groupLikeSetSpan_eq_top H
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff K H).mp hH_gl)).torus K H

private lemma exists_mapDomain_eq_of_mem_kerOfSurjective {K : Type u} [Field K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) {X : Type u} [CommGroup X]
    (π : H.obj →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
    {t : WithConv (H.obj →ₐ[K] K)}
    (ht : t ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj
      (HopfIdeal.kerOfSurjective π hπ) (CommAlgCat.of K K)) :
    ∃ tT : WithConv (MonoidAlgebra K X →ₐ[K] K), π.mapDomain tT = t := by
  have hker : RingHom.ker π.toAlgHom.toRingHom ≤ RingHom.ker t.ofConv.toRingHom := fun a ha ↦
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H.obj _ (CommAlgCat.of K K) t).mp ht a
      ((HopfIdeal.mem_kerOfSurjective π hπ).mpr ha)
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := (π : H.obj →ₐ[K] MonoidAlgebra K X)) hπ
  let q := Ideal.Quotient.liftₐ (RingHom.ker π.toAlgHom.toRingHom) t.ofConv (fun a ha ↦ hker ha)
  refine ⟨WithConv.toConv (q.comp e.symm.toAlgHom), ?_⟩
  rw [BialgHom.mapDomain_apply]; apply WithConv.ofConv_injective; ext a
  change q (e.symm (π a)) = t.ofConv a
  rw [show e.symm (π a) = Ideal.Quotient.mk _ a by apply e.injective; simp [e]; rfl]; rfl

private lemma centralizer_identityComponent_le_of_le_ker {K : Type u} [Field K] [IsAlgClosed K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) {X : Type u} [CommGroup X]
    (π : H.obj →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
    {I : HopfIdeal K H.obj} (hT : torusCommHopfAlgProperty K (H.quotient I))
    (hle : I ≤ HopfIdeal.kerOfSurjective π hπ) :
    π.centralizerHopfIdeal.identityComponent ≤ I := by
  have : Coalgebra.IsCocomm K (H.quotient I).obj := hT.isCocomm K _
  have : Algebra.Smooth K (H.quotient I).obj := (smoothCommHopfAlgProperty_iff _).mp (hT.smooth K _)
  have : IsReduced (H.quotient I).obj := TauCeti.isReduced_of_smooth K (H.quotient I).obj
  refine HopfIdeal.identityComponent_le_of_le (H := H) ?_ (hT.geometricallyConnected K _)
  let qI := Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal
  have hkerI : I.toIdeal ≤ RingHom.ker π.toAlgHom.toRingHom := fun a ha ↦
    (HopfIdeal.mem_kerOfSurjective π hπ).mp (hle ha)
  have hψ : (Bialgebra.Quotient.liftBialgHom I.toIdeal π hkerI).toAlgHom.comp qI.toAlgHom =
      π.toAlgHom := by
    apply AlgHom.ext; intro a; exact Bialgebra.Quotient.liftBialgHom_mk I.toIdeal π hkerI a
  refine HopfIdeal.le_of_quotientPointsSubgroup_le (k := K) (K := K) fun g hg ↦ ?_
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]; intro a ha
  refine (BialgHom.centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq π g).mpr ?_ ha
  let gQ : WithConv ((H.obj ⧸ I.toIdeal) →ₐ[K] K) := WithConv.toConv (Ideal.Quotient.liftₐ I.toIdeal
    g.ofConv (fun b hb ↦ (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H.obj I
      (CommAlgCat.of K K) g).mp hg b hb))
  have hgq : qI.mapDomain gQ = g := by
    rw [BialgHom.mapDomain_apply]; apply WithConv.ofConv_injective; ext b; rfl
  rw [← hψ, ← hgq, AlgHom.comp_assoc,
    BialgHom.comp_pointConjugationAlgHom_mapDomain_of_isCocomm qI gQ]

end BasicHelpers

section SolvableTorusConjugacy

private lemma commute_of_mem_centralizer {K : Type u} [Field K]
    (B : FiniteTypeCommHopfAlgCat.{u, u} K) {X : Type u} [CommGroup X]
    (π : B.obj →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
    {t c : WithConv (B.obj →ₐ[K] K)}
    (ht : t ∈ CommHopfAlgCat.quotientPointsSubgroup B.obj
      (HopfIdeal.kerOfSurjective π hπ) (CommAlgCat.of K K))
    (hc : c ∈ CommHopfAlgCat.quotientPointsSubgroup B.obj
      π.centralizerHopfIdeal (CommAlgCat.of K K)) : Commute c t := by
  have hconj := (BialgHom.centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq π c).mp
    (fun a ha ↦ (CommHopfAlgCat.mem_quotientPointsSubgroup_iff B.obj π.centralizerHopfIdeal
      (CommAlgCat.of K K) c).mp hc a ha)
  obtain ⟨tT, rfl⟩ := exists_mapDomain_eq_of_mem_kerOfSurjective B π hπ ht
  have hmul : c * π.mapDomain tT * c⁻¹ = π.mapDomain tT := by
    rw [← HopfAlgebra.comp_pointConjugationAlgHom_self, BialgHom.mapDomain_apply]
    apply WithConv.ofConv_injective
    change (tT.ofConv.comp π.toAlgHom).comp (HopfAlgebra.pointConjugationAlgHom c) = _
    rw [AlgHom.comp_assoc, hconj]
  calc c * π.mapDomain tT = (c * π.mapDomain tT * c⁻¹) * c := by group
    _ = π.mapDomain tT * c := by rw [hmul]

private lemma torus_le_of_le_centralizer_identityComponent {K : Type u} [Field K] [IsAlgClosed K]
    (B : FiniteTypeCommHopfAlgCat.{u, u} K)
    {I_T : HopfIdeal K B.obj} (hT_max : HopfIdeal.IsMaximalTorus K B.obj I_T)
    {X : Type u} [CommGroup X]
    (π : B.obj →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
    (hker : HopfIdeal.kerOfSurjective π hπ = I_T)
    {I_T' : HopfIdeal K B.obj} (hT' : torusCommHopfAlgProperty K (B.quotient I_T'))
    (hle : π.centralizerHopfIdeal.identityComponent ≤ I_T') : I_T ≤ I_T' := by
  have ⟨hT_torus, hT_maximal⟩ := (HopfIdeal.isMaximalTorus_iff K B.obj I_T).mp hT_max
  obtain ⟨n₁, π₁, hπ₁, hker₁⟩ := splitTorus_surjection_of_torus hT_torus
  obtain ⟨n₂, π₂, hπ₂, hker₂⟩ := splitTorus_surjection_of_torus hT'
  let X₁ := SplitTorus.characterGroup (ULift.{u, 0} (Fin n₁))
  let X₂ := SplitTorus.characterGroup (ULift.{u, 0} (Fin n₂))
  let P := (DiagonalizableGroup.coordinateRing K X₁).tensorProduct
    (DiagonalizableGroup.coordinateRing K X₂)
  have : Algebra.FiniteType K P.obj := P.property
  let inlB : MonoidAlgebra K X₁ →ₐc[K] P.obj := TauCeti.Bialgebra.TensorProduct.includeLeft
  let inrB : MonoidAlgebra K X₂ →ₐc[K] P.obj := TauCeti.Bialgebra.TensorProduct.includeRight
  let μ_alg : B.obj →ₐ[K] P.obj :=
    (Algebra.TensorProduct.map π₁.toAlgHom π₂.toAlgHom).comp (Bialgebra.comulAlgHom K B.obj)
  have hcomm_pts : ∀ (t₁ : WithConv (MonoidAlgebra K X₁ →ₐ[K] K))
      (t₂ : WithConv (MonoidAlgebra K X₂ →ₐ[K] K)),
      Commute (π₂.mapDomain t₂) (π₁.mapDomain t₁) := by
    intro t₁ t₂; refine commute_of_mem_centralizer B π hπ ?_ ?_
    · rw [hker, ← hker₁, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro a ha; rw [HopfIdeal.mem_kerOfSurjective] at ha; rw [BialgHom.mapDomain_apply]
      change t₁.ofConv (π₁ a) = 0; rw [ha, map_zero]
    · rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]; intro a ha
      have ha' := ((HopfIdeal.le_identityComponent (H := B) _).trans hle) ha
      rw [← hker₂, HopfIdeal.mem_kerOfSurjective] at ha'; rw [BialgHom.mapDomain_apply]
      change t₂.ofConv (π₂ a) = 0; rw [ha', map_zero]
  have hpt_eval : ∀ (p : WithConv (P.obj →ₐ[K] K)),
      WithConv.toConv (p.ofConv.comp μ_alg) =
        π₁.mapDomain (inlB.mapDomain p) * π₂.mapDomain (inrB.mapDomain p) := by
    intro p; apply WithConv.ofConv_injective; ext a
    let p₁ := (inlB.mapDomain p).ofConv
    let p₂ := (inrB.mapDomain p).ofConv
    have hpe : p.ofConv = Algebra.TensorProduct.productMap p₁ p₂ := by
      apply Algebra.TensorProduct.ext'; intro u v
      simp only [Algebra.TensorProduct.productMap_apply_tmul, p₁, p₂, BialgHom.mapDomain_apply,
        WithConv.ofConv_toConv, AlgHom.comp_apply]
      rw [← map_mul]
      change p.ofConv (u ⊗ₜ[K] v) = p.ofConv (inlB u * inrB v)
      rw [TauCeti.Bialgebra.TensorProduct.includeLeft_apply,
        TauCeti.Bialgebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [BialgHom.mapDomain_apply π₁, BialgHom.mapDomain_apply π₂]
    change p.ofConv (Algebra.TensorProduct.map π₁.toAlgHom π₂.toAlgHom (Coalgebra.comul a)) =
      (LinearMap.mul' K K ∘ₗ TensorProduct.map (p₁.comp π₁.toAlgHom).toLinearMap
        (p₂.comp π₂.toAlgHom).toLinearMap) (Coalgebra.comul a)
    rw [hpe]; generalize Coalgebra.comul (R := K) a = t
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      rw [Algebra.TensorProduct.map_tmul]
      exact Algebra.TensorProduct.productMap_apply_tmul p₁ p₂ (π₁ u) (π₂ v)
    | add x y hx hy => simp only [map_add, hx, hy]
  have hdomP : IsDomain P.obj := by
    have hT₁ := (splitTorusCommHopfAlgProperty_coordinateRing K X₁).torus K _
    have hT₂ := (splitTorusCommHopfAlgProperty_coordinateRing K X₂).torus K _
    have : Algebra.Smooth K P.obj := (smoothCommHopfAlgProperty_iff P.obj).mp
      (smoothCommHopfAlgProperty.tensorProduct _ _ (hT₁.smooth K _) (hT₂.smooth K _))
    have : ConnectedSpace (PrimeSpectrum P.obj) :=
      (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K P.obj).mp
        (geometricallyConnectedCommHopfAlgProperty.tensorProduct _ _
          (hT₁.geometricallyConnected K _) (hT₂.geometricallyConnected K _))
    exact isDomain_of_smooth_of_connected P
  have hμ_counit : ∀ a : B.obj, Coalgebra.counit (R := K) (μ_alg a) = Coalgebra.counit (R := K) a :=
    fun a ↦ by
    have h1 := congrArg (fun f : WithConv (B.obj →ₐ[K] K) ↦ f.ofConv a)
      (hpt_eval (1 : WithConv (P.obj →ₐ[K] K)))
    simpa [map_one, mul_one] using h1
  have hμ_comul : ∀ a : B.obj,
      Coalgebra.comul (R := K) (μ_alg a) =
        TensorProduct.map μ_alg.toLinearMap μ_alg.toLinearMap (Coalgebra.comul (R := K) a) := by
    intro a; apply sub_eq_zero.mp
    apply TauCeti.tensor_eq_zero_of_forall_productMap_eq_zero
      (f := fun p : P.obj →ₐ[K] K ↦ p) (g := fun q : P.obj →ₐ[K] K ↦ q)
      (fun u hu ↦ TauCeti.eq_of_forall_algHom_apply_eq (k := K) (K := K) (by simpa using hu))
      (fun v hv ↦ TauCeti.eq_of_forall_algHom_apply_eq (k := K) (K := K) (by simpa using hv))
    intro p q; rw [map_sub, sub_eq_zero]
    let p' : WithConv (P.obj →ₐ[K] K) := WithConv.toConv p
    let q' : WithConv (P.obj →ₐ[K] K) := WithConv.toConv q
    have heval : ∀ {A : Type u} [CommRing A] [HopfAlgebra K A]
        (u v : A →ₐ[K] K) (z : A ⊗[K] A),
        (Algebra.TensorProduct.productMap u v) z =
          (LinearMap.mul' K K ∘ₗ TensorProduct.map u.toLinearMap v.toLinearMap) z := fun u v z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul x y => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    have hlhs : (Algebra.TensorProduct.productMap p q) (Coalgebra.comul (R := K) (μ_alg a)) =
        (p' * q').ofConv (μ_alg a) := heval p q _
    have hrhs : (Algebra.TensorProduct.productMap p q)
        (TensorProduct.map μ_alg.toLinearMap μ_alg.toLinearMap (Coalgebra.comul (R := K) a)) =
        (WithConv.toConv (p'.ofConv.comp μ_alg) *
          WithConv.toConv (q'.ofConv.comp μ_alg)).ofConv a :=
      by
      rw [heval p q _]
      change (LinearMap.mul' K K ∘ₗ TensorProduct.map p.toLinearMap q.toLinearMap)
          (TensorProduct.map μ_alg.toLinearMap μ_alg.toLinearMap (Coalgebra.comul a)) =
        (LinearMap.mul' K K ∘ₗ TensorProduct.map (p.comp μ_alg).toLinearMap
          (q.comp μ_alg).toLinearMap) (Coalgebra.comul a)
      generalize Coalgebra.comul (R := K) a = t
      induction t using TensorProduct.inductionOn with
      | tmul x y => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hlhs, hrhs]
    change (WithConv.toConv ((p' * q').ofConv.comp μ_alg)).ofConv a = _
    refine congrArg (fun f : WithConv (B.obj →ₐ[K] K) ↦ f.ofConv a) ?_
    rw [hpt_eval (p' * q'), hpt_eval p', hpt_eval q', map_mul, map_mul, map_mul, map_mul]
    exact (hcomm_pts _ _).symm.mul_mul_mul_comm _ _
  let μ : B.obj →ₐc[K] P.obj :=
    { toFun := μ_alg, map_one' := μ_alg.map_one, map_mul' := μ_alg.map_mul,
      map_add' := μ_alg.map_add, map_smul' := fun r a ↦ map_smul μ_alg r a,
      counit_comp := by ext a; exact hμ_counit a,
      map_comp_comul := by ext a; exact (hμ_comul a).symm }
  let J : HopfIdeal K B.obj := HopfIdeal.ker μ
  have hJ_ker : J.toIdeal ≤ RingHom.ker μ.toAlgHom.toRingHom :=
    fun a ha ↦ (HopfIdeal.mem_ker μ).mp ha
  let ιJ : (B.quotient J).obj →ₐc[K] P.obj := Bialgebra.Quotient.liftBialgHom J.toIdeal μ hJ_ker
  have hJ_inj : Function.Injective ιJ := by
    intro u v huv
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [Ideal.Quotient.eq]
    have hμeq : μ a = μ b := by simpa [ιJ, Bialgebra.Quotient.liftBialgHom_mk] using huv
    exact (HopfIdeal.mem_ker μ).mpr (by rw [map_sub, sub_eq_zero]; exact hμeq)
  have hJ_torus : torusCommHopfAlgProperty K (B.quotient J) :=
    torus_of_injective_tensor_splitTorus (B.quotient J) n₁ n₂ ιJ hJ_inj
  have hJ_le_T : J ≤ I_T := by
    rw [← hker₁]; intro a ha; rw [HopfIdeal.mem_kerOfSurjective]
    let pr1 : P.obj →ₐ[K] MonoidAlgebra K X₁ :=
      Algebra.TensorProduct.productMap (AlgHom.id K _)
        ((Algebra.ofId K _).comp (Bialgebra.counitAlgHom K _))
    have h1 : pr1 (μ a) = 0 := by rw [(HopfIdeal.mem_ker μ).mp ha, map_zero]
    have h3 : (TensorProduct.rid K B.obj)
        ((LinearMap.lTensor B.obj (Coalgebra.counit (R := K))) (Coalgebra.comul a)) = a := by
      have := congrArg (TensorProduct.rid K B.obj)
        (LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := K) (A := B.obj)) a)
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        TensorProduct.rid_tmul, one_smul] at this; exact this
    have h4 : pr1 (μ a) = π₁ ((TensorProduct.rid K B.obj)
        ((LinearMap.lTensor B.obj (Coalgebra.counit (R := K))) (Coalgebra.comul a))) := by
      change pr1 (Algebra.TensorProduct.map π₁.toAlgHom π₂.toAlgHom (Coalgebra.comul a)) = _
      generalize Coalgebra.comul (R := K) a = t
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        have hc2 : Coalgebra.counit (R := K) (π₂ v) = Coalgebra.counit (R := K) v :=
          LinearMap.congr_fun π₂.counit_comp v
        rw [Algebra.TensorProduct.map_tmul]
        change pr1 (π₁ u ⊗ₜ[K] π₂ v) = _
        rw [Algebra.TensorProduct.productMap_apply_tmul]
        simp only [AlgHom.coe_id, id_eq, AlgHom.coe_comp, Function.comp_apply,
          Bialgebra.counitAlgHom_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
          mul_smul_comm, mul_one, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, hc2]
      | add x y hx hy => simp only [map_add, hx, hy]
    rwa [h4, h3] at h1
  have hJ_le_T' : J ≤ I_T' := by
    rw [← hker₂]; intro a ha; rw [HopfIdeal.mem_kerOfSurjective]
    let pr2 : P.obj →ₐ[K] MonoidAlgebra K X₂ :=
      Algebra.TensorProduct.productMap ((Algebra.ofId K _).comp (Bialgebra.counitAlgHom K _))
        (AlgHom.id K _)
    have h1 : pr2 (μ a) = 0 := by rw [(HopfIdeal.mem_ker μ).mp ha, map_zero]
    have h3 : (TensorProduct.lid K B.obj)
        ((LinearMap.rTensor B.obj (Coalgebra.counit (R := K))) (Coalgebra.comul a)) = a := by
      have := congrArg (TensorProduct.lid K B.obj)
        (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := K) (A := B.obj)) a)
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.lid_tmul,
        one_smul] at this; exact this
    have h4 : pr2 (μ a) = π₂ ((TensorProduct.lid K B.obj)
        ((LinearMap.rTensor B.obj (Coalgebra.counit (R := K))) (Coalgebra.comul a))) := by
      change pr2 (Algebra.TensorProduct.map π₁.toAlgHom π₂.toAlgHom (Coalgebra.comul a)) = _
      generalize Coalgebra.comul (R := K) a = t
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        have hc1 : Coalgebra.counit (R := K) (π₁ u) = Coalgebra.counit (R := K) u :=
          LinearMap.congr_fun π₁.counit_comp u
        rw [Algebra.TensorProduct.map_tmul]
        change pr2 (π₁ u ⊗ₜ[K] π₂ v) = _
        rw [Algebra.TensorProduct.productMap_apply_tmul]
        simp only [AlgHom.coe_id, id_eq, AlgHom.coe_comp, Function.comp_apply,
          Bialgebra.counitAlgHom_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, hc1]
      | add x y hx hy => simp only [map_add, hx, hy]
    rwa [h4, h3] at h1
  exact (hT_maximal J hJ_torus hJ_le_T).trans hJ_le_T'

private lemma semisimplePart_mem_torus_of_mem_centralizer_identityComponent
    {K : Type u} [Field K] [IsAlgClosed K]
    (B : FiniteTypeCommHopfAlgCat.{u, u} K)
    [Algebra.Smooth K B.obj] [Group.IsSolvable (WithConv (B.obj →ₐ[K] K))]
    {I_T : HopfIdeal K B.obj} (hT_max : HopfIdeal.IsMaximalTorus K B.obj I_T)
    {X : Type u} [CommGroup X]
    (π : B.obj →ₐc[K] MonoidAlgebra K X) (hπ : Function.Surjective π)
    (hker : HopfIdeal.kerOfSurjective π hπ = I_T)
    (c : WithConv ((B.obj ⧸ π.centralizerHopfIdeal.identityComponent.toIdeal) →ₐ[K] K)) :
    let qC := Bialgebra.Quotient.mkBialgHom (R := K)
      π.centralizerHopfIdeal.identityComponent.toIdeal
    HopfAlgebra.Point.semisimplePart K B.obj K (qC.mapDomain c) ∈
      CommHopfAlgCat.quotientPointsSubgroup B.obj I_T (CommAlgCat.of K K) := by
  intro qC
  let I_C := π.centralizerHopfIdeal.identityComponent
  let C := B.quotient I_C
  have : Algebra.Smooth K (B.quotient π.centralizerHopfIdeal).obj :=
    (smoothCommHopfAlgProperty_iff _).mp
      (BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal π)
  have hsm_C : Algebra.Smooth K C.obj := HopfIdeal.smooth_identityComponent (H := B) _
  have hconn_C : ConnectedSpace (PrimeSpectrum C.obj) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K C.obj).mp
      (HopfIdeal.geometricallyConnected_identityComponent (H := B) _)
  have hsolv_C : Group.IsSolvable (WithConv (C.obj →ₐ[K] K)) := by
    let φ : WithConv (C.obj →ₐ[K] K) →* WithConv (B.obj →ₐ[K] K) :=
      { toFun := fun g ↦ qC.mapDomain g, map_one' := map_one _,
        map_mul' := fun _ _ ↦ map_mul _ _ _ }
    refine isSolvable_of_injective_monoidHom φ fun g₁ g₂ h ↦ ?_
    apply WithConv.ofConv_injective; ext u
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    simpa [φ, BialgHom.mapDomain_apply, qC] using
      congrArg (fun f : WithConv (B.obj →ₐ[K] K) ↦ f.ofConv a) h
  let c_s := HopfAlgebra.Point.semisimplePart K C.obj K c
  obtain ⟨I_S, hS_torus, hcs_mem⟩ :=
    AlgebraicGroup.exists_torus_quotientPointsSubgroup_mem_of_isSolvable
      C ((smoothCommHopfAlgProperty_iff C.obj).mpr hsm_C) hconn_C hsolv_C c_s
      ((HopfAlgebra.isSemisimplePoint_def c_s).mpr
        (HopfAlgebra.Point.isSemisimple_pointsAction_semisimplePart K C.obj K c))
  let I_T' : HopfIdeal K B.obj := I_S.comapOfSurjective qC (mkBialgHom_surjective I_C)
  have hC_le_T' : I_C ≤ I_T' := fun a ha ↦ by
    change a ∈ I_S.comapOfSurjective qC (mkBialgHom_surjective I_C)
    rw [HopfIdeal.mem_comapOfSurjective]
    change Ideal.Quotient.mk I_C.toIdeal a ∈ I_S
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show a ∈ I_C.toIdeal from ha)]
    exact I_S.toIdeal.zero_mem
  have hT_le_T' := torus_le_of_le_centralizer_identityComponent B hT_max π hπ hker
    ((torusCommHopfAlgProperty K).prop_of_iso (quotientComapIso B I_C I_S).symm hS_torus) hC_le_T'
  rw [HopfAlgebra.Point.semisimplePart_mapDomain, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro a ha; rw [BialgHom.mapDomain_apply]
  exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff C.obj I_S (CommAlgCat.of K K) c_s).mp
    hcs_mem (qC a) ((HopfIdeal.mem_comapOfSurjective (I := I_S)).mp (hT_le_T' ha))

private lemma exists_unit_pow_ne_one {K : Type u} [Field K] [IsAlgClosed K]
    {m : ℕ} (hm : m ≠ 0) : ∃ u : Kˣ, u ^ m ≠ 1 := by
  classical
  have hp_ne : (Polynomial.X ^ m - 1 : Polynomial K) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : Polynomial K ↦ p.coeff m) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one,
      hm, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hfin : ({0} ∪ {a : K | a ^ m = 1}).Finite :=
    (Set.finite_singleton (0 : K)).union
      (((Polynomial.X ^ m - 1 : Polynomial K).roots.toFinset.finite_toSet).subset fun a ha ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
        simpa [Polynomial.IsRoot, sub_eq_zero] using ha)
  obtain ⟨a, _, ha⟩ := ((Set.infinite_univ (α := K)).sdiff hfin).nonempty
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or] at ha
  exact ⟨Units.mk0 a ha.1, fun h1 ↦ ha.2 (by simpa using congrArg Units.val h1)⟩

private lemma exists_clearDenoms {ι : Type*} (s : Finset ι) (v : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i ∈ s, ∃ k : ℤ, (D : ℚ) * v i = (k : ℚ) := by
  classical
  refine ⟨∏ i ∈ s, (v i).den, Finset.prod_pos fun i _ ↦ (v i).den_pos, fun i hi ↦ ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j ↦ (v j).den) hi
  refine ⟨(v i).num * (q : ℤ), ?_⟩
  rw [hq, Nat.cast_mul, mul_assoc, mul_comm ((q : ℕ) : ℚ), ← mul_assoc,
    mul_comm (((v i).den : ℕ) : ℚ), Rat.mul_den_eq_num]
  push_cast; ring

private lemma exists_pow_mem_range_groupLike_of_isSolvable
    {K : Type u} [Field K] [IsAlgClosed K]
    (B : FiniteTypeCommHopfAlgCat.{u, u} K)
    [IsReduced B.obj] [ConnectedSpace (PrimeSpectrum B.obj)]
    [Group.IsSolvable (WithConv (B.obj →ₐ[K] K))]
    {n : ℕ}
    (π : B.obj →ₐc[K] MonoidAlgebra K (SplitTorus.characterGroup (ULift.{u, 0} (Fin n))))
    (hπ : Function.Surjective π)
    (α : SplitTorus.characterGroup (ULift.{u, 0} (Fin n))) :
    ∃ (m : ℕ) (y : GroupLike K B.obj),
      m ≠ 0 ∧ π y.1 = MonoidAlgebra.single (α ^ m) (1 : K) := by
  classical
  let σ := ULift.{u, 0} (Fin n)
  let X := SplitTorus.characterGroup σ
  let toVec : X → (σ → ℚ) := fun χ i ↦ ((Multiplicative.toAdd χ : σ →₀ ℤ) i : ℚ)
  have htoVec_mul : ∀ χ₁ χ₂ : X, toVec (χ₁ * χ₂) = toVec χ₁ + toVec χ₂ := fun χ₁ χ₂ ↦ by
    ext i; change ((Multiplicative.toAdd (χ₁ * χ₂) : σ →₀ ℤ) i : ℚ) = _
    rw [toAdd_mul, Finsupp.add_apply, Int.cast_add]; rfl
  have htoVec_zpow : ∀ (χ : X) (z : ℤ), toVec (χ ^ z) = (z : ℚ) • toVec χ := fun χ z ↦ by
    ext i; change ((Multiplicative.toAdd (χ ^ z) : σ →₀ ℤ) i : ℚ) = (z : ℚ) * _
    rw [toAdd_zpow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  have htoVec_inj : Function.Injective toVec := fun χ₁ χ₂ h ↦
    Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ Int.cast_injective (congrFun h i))
  let φ : GroupLike K B.obj →* X :=
    { toFun := fun y ↦ TauCeti.MonoidAlgebra.groupLikeEquiv K (π.mapGroupLike y)
      map_one' := by
        rw [TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff, BialgHom.val_mapGroupLike]
        change π 1 = MonoidAlgebra.single 1 1; rw [map_one, MonoidAlgebra.one_def]
      map_mul' := fun y₁ y₂ ↦ by
        rw [TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff, BialgHom.val_mapGroupLike]
        have h1 : π y₁.1 = MonoidAlgebra.single
            (TauCeti.MonoidAlgebra.groupLikeEquiv K (π.mapGroupLike y₁)) 1 := by
          rw [← BialgHom.val_mapGroupLike]
          exact (TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff K (π.mapGroupLike y₁) _).mp rfl
        have h2 : π y₂.1 = MonoidAlgebra.single
            (TauCeti.MonoidAlgebra.groupLikeEquiv K (π.mapGroupLike y₂)) 1 := by
          rw [← BialgHom.val_mapGroupLike]
          exact (TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff K (π.mapGroupLike y₂) _).mp rfl
        rw [show (y₁ * y₂).1 = y₁.1 * y₂.1 from rfl, map_mul, h1, h2,
          MonoidAlgebra.single_mul_single, one_mul] }
  let L : Submodule ℚ (σ → ℚ) :=
    Submodule.span ℚ (Set.range fun y : GroupLike K B.obj ↦ toVec (φ y))
  have hmem : toVec α ∈ L := by
    by_contra hnot
    have hneq : Submodule.mkQ L (toVec α) ≠ 0 := by
      simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hnot
    let bQ := Module.Basis.ofVectorSpace ℚ ((σ → ℚ) ⧸ L)
    obtain ⟨idx, hidx⟩ : ∃ idx, bQ.repr (Submodule.mkQ L (toVec α)) idx ≠ 0 := by
      by_contra hall; push Not at hall
      exact hneq (bQ.repr.injective (by rw [map_zero]; exact Finsupp.ext hall))
    let f : (σ → ℚ) →ₗ[ℚ] ℚ :=
      ((Finsupp.lapply idx).comp bQ.repr.toLinearMap).comp (Submodule.mkQ L)
    have hf_L : ∀ y : GroupLike K B.obj, f (toVec (φ y)) = 0 := fun y ↦ by
      change ((Finsupp.lapply idx).comp bQ.repr.toLinearMap) (Submodule.mkQ L _) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr
        (Submodule.subset_span ⟨y, rfl⟩), map_zero]
    obtain ⟨D, hD_pos, hD⟩ := exists_clearDenoms Finset.univ (fun i : σ ↦ f (Pi.single i 1))
    choose k hk using fun i : σ ↦ hD i (Finset.mem_univ i)
    let g : X →* Multiplicative ℤ :=
      { toFun := fun χ ↦ Multiplicative.ofAdd
          (∑ i : σ, (Multiplicative.toAdd χ : σ →₀ ℤ) i * k i)
        map_one' := by simp
        map_mul' := fun χ₁ χ₂ ↦ by
          change Multiplicative.ofAdd (∑ i : σ,
            ((Multiplicative.toAdd χ₁ : σ →₀ ℤ) i + (Multiplicative.toAdd χ₂ : σ →₀ ℤ) i) * k i) =
            Multiplicative.ofAdd ((∑ i : σ, (Multiplicative.toAdd χ₁ : σ →₀ ℤ) i * k i) +
              (∑ i : σ, (Multiplicative.toAdd χ₂ : σ →₀ ℤ) i * k i))
          congr 1; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ add_mul _ _ _ }
    have hg_eq : ∀ χ : X, ((Multiplicative.toAdd (g χ) : ℤ) : ℚ) = (D : ℚ) * f (toVec χ) := by
      intro χ
      rw [show toVec χ = ∑ i : σ, ((Multiplicative.toAdd χ : σ →₀ ℤ) i : ℚ) • Pi.single i 1 by
        ext j; simp [toVec, Pi.single_apply], map_sum, Finset.mul_sum]
      change ((∑ i : σ, (Multiplicative.toAdd χ : σ →₀ ℤ) i * k i : ℤ) : ℚ) = _
      push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_comm (D : ℚ), mul_assoc, hk i]
    have hgα_ne : Multiplicative.toAdd (g α) ≠ 0 := fun h0 ↦ by
      have hq0 : (D : ℚ) * f (toVec α) = 0 := by rw [← hg_eq α, h0, Int.cast_zero]
      exact (mul_eq_zero.mp hq0).elim (fun hD0 ↦ hD_pos.ne' (Nat.cast_eq_zero.mp hD0)) hidx
    obtain ⟨u, hu⟩ := exists_unit_pow_ne_one (K := K) (Int.natAbs_ne_zero.mpr hgα_ne)
    let χpt : X →* Kˣ :=
      { toFun := fun χ ↦ u ^ (Multiplicative.toAdd (g χ)), map_one' := by simp,
        map_mul' := fun _ _ ↦ by simp [zpow_add] }
    let tT : WithConv (MonoidAlgebra K X →ₐ[K] K) :=
      TauCeti.DiagonalizableGroup.pointsMulEquiv.symm χpt
    have htT_single : ∀ χ : X, tT.ofConv (MonoidAlgebra.single χ (1 : K)) = (χpt χ : K) :=
      fun χ ↦ by
      simp [tT, TauCeti.DiagonalizableGroup.pointsMulEquiv_symm_apply,
        TauCeti.DiagonalizableGroup.point]
    let t : WithConv (B.obj →ₐ[K] K) := π.mapDomain tT
    have ht_unip : HopfAlgebra.IsUnipotentPoint t := by
      rw [HopfAlgebra.isUnipotentPoint_iff_forall_apply_groupLike_eq_one]; intro y
      change (π.mapDomain tT).ofConv y.1 = 1
      rw [BialgHom.mapDomain_apply]; change tT.ofConv (π y.1) = 1
      have hπy : π y.1 = MonoidAlgebra.single (φ y) (1 : K) := by
        rw [← BialgHom.val_mapGroupLike]
        exact (TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff K (π.mapGroupLike y) (φ y)).mp rfl
      rw [hπy, htT_single]
      have hgβ : Multiplicative.toAdd (g (φ y)) = 0 :=
        Int.cast_eq_zero.mp (by rw [hg_eq (φ y), hf_L y, mul_zero])
      simp [χpt, hgβ]
    have ht_eq_one : t = 1 := by
      have ht_ss : HopfAlgebra.IsSemisimplePoint t :=
        (isSemisimplePoint_splitTorus n tT).mapDomain π
      rw [← HopfAlgebra.Point.semisimplePart_eq_self K B.obj K
          ((HopfAlgebra.isSemisimplePoint_def t).mp ht_ss),
        HopfAlgebra.Point.semisimplePart_eq_one_of_isUnipotent K B.obj K ht_unip]
    have ht_one_apply : tT.ofConv (MonoidAlgebra.single α (1 : K)) = 1 := by
      obtain ⟨b, hb⟩ := hπ (MonoidAlgebra.single α (1 : K))
      have h1 : (π.mapDomain tT).ofConv b = (1 : WithConv (B.obj →ₐ[K] K)).ofConv b :=
        congrArg (fun f : WithConv (B.obj →ₐ[K] K) ↦ f.ofConv b) ht_eq_one
      rw [BialgHom.mapDomain_apply] at h1
      change tT.ofConv (π b) = Coalgebra.counit (R := K) b at h1
      have hc : Coalgebra.counit (R := K) b = Coalgebra.counit (R := K) (π b) :=
        (LinearMap.congr_fun π.counit_comp b).symm
      rw [hb] at h1 hc; rw [h1, hc]
      exact (MonoidAlgebra.isGroupLikeElem_single_one (R := K) (A := K) α).counit_eq_one
    have hu_zpow : u ^ (Multiplicative.toAdd (g α)) = 1 :=
      Units.ext (by change (χpt α : K) = 1; rw [← htT_single α, ht_one_apply])
    rcases Int.natAbs_eq (Multiplicative.toAdd (g α)) with hpos | hneg
    · exact hu (by rw [← zpow_natCast, ← hpos, hu_zpow])
    · exact hu (by
        have h1 : (u ^ (Multiplicative.toAdd (g α)).natAbs)⁻¹ = 1 := by
          rw [← zpow_natCast, ← zpow_neg, ← hneg, hu_zpow]
        exact inv_eq_one.mp h1)
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨c, hc⟩ := hmem
  obtain ⟨M, hM_pos, hM⟩ := exists_clearDenoms c.support c
  have hkz : ∀ y : GroupLike K B.obj, ∃ k : ℤ, (M : ℚ) * c y = (k : ℚ) := fun y ↦
    if hy : y ∈ c.support then hM y hy
    else ⟨0, by rw [Finsupp.notMem_support_iff.mp hy, mul_zero, Int.cast_zero]⟩
  choose kz hkz using hkz
  let y₀ : GroupLike K B.obj := ∏ y ∈ c.support, y ^ (kz y)
  refine ⟨M, y₀, hM_pos.ne', ?_⟩
  have hφy₀ : φ y₀ = α ^ M := by
    apply htoVec_inj
    rw [show toVec (α ^ M) = (M : ℚ) • toVec α by simpa using htoVec_zpow α (M : ℤ)]
    have hprod : toVec (φ y₀) = ∑ y ∈ c.support, (kz y : ℚ) • toVec (φ y) := by
      change toVec (φ (∏ y ∈ c.support, y ^ (kz y))) = _; rw [map_prod]
      induction c.support using Finset.induction_on with
      | empty => ext i; simp [toVec]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, htoVec_mul, ih, map_zpow, htoVec_zpow]
    rw [hprod, ← hc, Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_smul, ← hkz y]
  rw [← hφy₀, ← BialgHom.val_mapGroupLike]
  exact (TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff K (π.mapGroupLike y₀) (φ y₀)).mp rfl

private lemma exists_regular_element_of_isMaximalTorus
    {K : Type u} [Field K] [IsAlgClosed K]
    (B : FiniteTypeCommHopfAlgCat.{u, u} K)
    [Algebra.Smooth K B.obj] [ConnectedSpace (PrimeSpectrum B.obj)]
    [Group.IsSolvable (WithConv (B.obj →ₐ[K] K))]
    {n : ℕ}
    (π : B.obj →ₐc[K] MonoidAlgebra K (SplitTorus.characterGroup (ULift.{u, 0} (Fin n))))
    (hπ : Function.Surjective π) :
    have : Module.Finite K (TauCeti.Bialgebra.CotangentSpace K B.obj) := inferInstance
    ∃ h : B.obj, h ≠ 0 ∧
      ∀ (b₀ x : WithConv (B.obj →ₐ[K] K))
        (c : WithConv ((B.obj ⧸ π.centralizerHopfIdeal.identityComponent.toIdeal) →ₐ[K] K)),
        b₀.ofConv h ≠ 0 →
        x * BialgHom.mapDomain
          (Bialgebra.Quotient.mkBialgHom π.centralizerHopfIdeal.identityComponent.toIdeal) c *
          x⁻¹ = b₀ →
        ∀ (tT : WithConv
          (MonoidAlgebra K (SplitTorus.characterGroup (ULift.{u, 0} (Fin n))) →ₐ[K] K)),
        π.mapDomain tT = HopfAlgebra.Point.semisimplePart K B.obj K
          (BialgHom.mapDomain
            (Bialgebra.Quotient.mkBialgHom π.centralizerHopfIdeal.identityComponent.toIdeal) c) →
        ∀ α ∈ Derivation.nontrivialAdjointWeights π,
          tT.ofConv (MonoidAlgebra.single α (1 : K)) ≠ 1 := by
  classical
  have : IsReduced B.obj := TauCeti.isReduced_of_smooth K B.obj
  have : IsDomain B.obj := isDomain_of_smooth_of_connected B
  let X := SplitTorus.characterGroup (ULift.{u, 0} (Fin n))
  choose m y hm hy using fun α : X ↦ exists_pow_mem_range_groupLike_of_isSolvable B π hπ α
  have hfin := Derivation.finite_nontrivialAdjointWeights π
  let S : Finset X := hfin.toFinset
  let h : B.obj := ∏ α ∈ S, ((y α).1 - 1)
  have hne : h ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro α hα h0
    have hα_ne : α ≠ 1 :=
      ((Derivation.mem_nontrivialAdjointWeights (π := π)).mp (hfin.mem_toFinset.mp hα)).1
    have hαm_ne : α ^ m α ≠ 1 := fun h1 ↦ by
      have hadd : (m α : ℕ) • (Multiplicative.toAdd α : ULift.{u, 0} (Fin n) →₀ ℤ) = 0 := by
        rw [← toAdd_pow, h1, toAdd_one]
      exact hα_ne (Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ by
        have hi := congrArg (fun f : ULift.{u, 0} (Fin n) →₀ ℤ ↦ f i) hadd
        simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Finsupp.coe_zero,
          Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_left (Int.natCast_ne_zero.mpr (hm α))))
    have hπ0 : π ((y α).1 - 1) = 0 := by rw [h0, map_zero]
    rw [map_sub, map_one, hy α, MonoidAlgebra.one_def, sub_eq_zero] at hπ0
    have hcoeff := congrArg (fun p : MonoidAlgebra K X ↦ p.coeff (α ^ m α)) hπ0
    rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single] at hcoeff
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hαm_ne] at hcoeff
    exact one_ne_zero hcoeff
  refine ⟨h, hne, fun b₀ x c hb₀ hconj tT htT α hα hval ↦ ?_⟩
  have hα_ne : b₀.ofConv (y α).1 - 1 ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp (by simpa [h, map_prod] using hb₀)) α (hfin.mem_toFinset.mpr hα)
  rw [sub_ne_zero] at hα_ne; apply hα_ne
  let cB := BialgHom.mapDomain
    (Bialgebra.Quotient.mkBialgHom π.centralizerHopfIdeal.identityComponent.toIdeal) c
  rw [show b₀.ofConv (y α).1 = cB.ofConv (y α).1 by
    rw [← hconj]; exact conv_conj_apply_groupLike _ _ _]
  rw [(HopfAlgebra.Point.semisimplePart_mul_unipotentPart K B.obj K cB).symm,
    conv_mul_apply_groupLike]
  have hunip : (HopfAlgebra.Point.unipotentPart K B.obj K cB).ofConv (y α).1 = 1 := by
    rw [← HopfAlgebra.Point.jordanDecomposition_snd K B.obj K cB]
    exact (HopfAlgebra.isUnipotentPoint_iff_forall_apply_groupLike_eq_one _).mp
      (HopfAlgebra.Point.jordanDecomposition_spec K B.obj K cB).2.1 (y α)
  rw [hunip, mul_one, ← htT, BialgHom.mapDomain_apply]
  change tT.ofConv (π (y α).1) = 1; rw [hy α]
  have hpow_single : MonoidAlgebra.single (α ^ m α) (1 : K) =
      (MonoidAlgebra.single α (1 : K)) ^ m α := by
    induction m α with
    | zero => simp [MonoidAlgebra.one_def]
    | succ k ih => rw [pow_succ, pow_succ, ← ih, MonoidAlgebra.single_mul_single, one_mul]
  rw [hpow_single, map_pow, hval, one_pow]

/-- **Conjugacy of maximal tori in smooth connected solvable groups.** Any two maximal tori of a
smooth connected solvable affine algebraic group over an algebraically closed field of arbitrary
characteristic are conjugate by a rational point. -/
theorem exists_conjugate_eq_of_isMaximalTorus_of_isSolvable
    {K : Type u} [Field K] [IsAlgClosed K]
    (B : FiniteTypeCommHopfAlgCat.{u, u} K)
    [Algebra.Smooth K B.obj] [ConnectedSpace (PrimeSpectrum B.obj)]
    [Group.IsSolvable (WithConv (B.obj →ₐ[K] K))]
    {I₁ I₂ : HopfIdeal K B.obj}
    (hT₁ : HopfIdeal.IsMaximalTorus K B.obj I₁)
    (hT₂ : HopfIdeal.IsMaximalTorus K B.obj I₂) :
    ∃ b : WithConv (B.obj →ₐ[K] K), I₂.conjugate b = I₁ := by
  have : IsReduced B.obj := TauCeti.isReduced_of_smooth K B.obj
  have : IsDomain B.obj := isDomain_of_smooth_of_connected B
  have hsmB : smoothCommHopfAlgProperty K B.obj :=
    (smoothCommHopfAlgProperty_iff B.obj).mpr inferInstance
  have ⟨hT₁_torus, _⟩ := (HopfIdeal.isMaximalTorus_iff K B.obj I₁).mp hT₁
  have ⟨hT₂_torus, _⟩ := (HopfIdeal.isMaximalTorus_iff K B.obj I₂).mp hT₂
  obtain ⟨n₁, π₁, hπ₁, hker₁⟩ := splitTorus_surjection_of_torus hT₁_torus
  obtain ⟨n₂, π₂, hπ₂, hker₂⟩ := splitTorus_surjection_of_torus hT₂_torus
  let X₁ := SplitTorus.characterGroup (ULift.{u, 0} (Fin n₁))
  let X₂ := SplitTorus.characterGroup (ULift.{u, 0} (Fin n₂))
  let C₁ : HopfIdeal K B.obj := π₁.centralizerHopfIdeal.identityComponent
  let C₂ : HopfIdeal K B.obj := π₂.centralizerHopfIdeal.identityComponent
  have : IsDomain (MonoidAlgebra K X₁) := isDomain_splitTorus n₁
  have : IsDomain (MonoidAlgebra K X₂) := isDomain_splitTorus n₂
  have : Algebra.Smooth K (B.quotient π₁.centralizerHopfIdeal).obj :=
    (smoothCommHopfAlgProperty_iff _).mp
      (BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal π₁)
  have : Algebra.Smooth K (B.quotient π₂.centralizerHopfIdeal).obj :=
    (smoothCommHopfAlgProperty_iff _).mp
      (BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal π₂)
  have hsmC₁ : Algebra.Smooth K (B.quotient C₁).obj := HopfIdeal.smooth_identityComponent (H := B) _
  have hsmC₂ : Algebra.Smooth K (B.quotient C₂).obj := HopfIdeal.smooth_identityComponent (H := B) _
  obtain ⟨f₁, hf₁_ne, hf₁⟩ := exists_ne_zero_mem_range_conjugation B C₁
    (AlgebraicGroup.conjugationQuotientAlgHom_injective_of_le_centralizer B hsmB inferInstance
      π₁ hπ₁ C₁ ((smoothCommHopfAlgProperty_iff _).mpr hsmC₁) le_rfl)
  obtain ⟨f₂, hf₂_ne, hf₂⟩ := exists_ne_zero_mem_range_conjugation B C₂
    (AlgebraicGroup.conjugationQuotientAlgHom_injective_of_le_centralizer B hsmB inferInstance
      π₂ hπ₂ C₂ ((smoothCommHopfAlgProperty_iff _).mpr hsmC₂) le_rfl)
  obtain ⟨h₁, hh₁_ne, hh₁⟩ := exists_regular_element_of_isMaximalTorus B π₁ hπ₁
  obtain ⟨b₀_alg, hb₀_ne⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := K) (K := K)
    (mul_ne_zero (mul_ne_zero hf₁_ne hf₂_ne) hh₁_ne)
  let b₀ : WithConv (B.obj →ₐ[K] K) := WithConv.toConv b₀_alg
  obtain ⟨x, c₁, hx⟩ := hf₁ b₀ (fun h0 ↦ hb₀_ne (by simp [b₀, h0]))
  obtain ⟨y, c₂, hy⟩ := hf₂ b₀ (fun h0 ↦ hb₀_ne (by simp [b₀, h0]))
  let c₁B := BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom C₁.toIdeal) c₁
  let c₂B := BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom C₂.toIdeal) c₂
  let t₁ := HopfAlgebra.Point.semisimplePart K B.obj K c₁B
  let t₂ := HopfAlgebra.Point.semisimplePart K B.obj K c₂B
  let s₀ := HopfAlgebra.Point.semisimplePart K B.obj K b₀
  have ht₁_mem :=
    semisimplePart_mem_torus_of_mem_centralizer_identityComponent B hT₁ π₁ hπ₁ hker₁ c₁
  have ht₂_mem :=
    semisimplePart_mem_torus_of_mem_centralizer_identityComponent B hT₂ π₂ hπ₂ hker₂ c₂
  have hconj_ss : ∀ (g u : WithConv (B.obj →ₐ[K] K)),
      HopfAlgebra.Point.semisimplePart K B.obj K (g * u * g⁻¹) =
        g * HopfAlgebra.Point.semisimplePart K B.obj K u * g⁻¹ := fun g u ↦ by
    have h1 := HopfAlgebra.Point.semisimplePart_mapDomain (k := K) (K := K)
      (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom u
    simpa [HopfAlgebra.mapDomain_pointConjugationBialgEquiv,
      HopfAlgebra.comp_pointConjugationAlgHom_self] using h1
  have hs₀_eq₁ : s₀ = x * t₁ * x⁻¹ := by
    change HopfAlgebra.Point.semisimplePart K B.obj K b₀ = _; rw [← hx]; exact hconj_ss x c₁B
  have hs₀_eq₂ : s₀ = y * t₂ * y⁻¹ := by
    change HopfAlgebra.Point.semisimplePart K B.obj K b₀ = _; rw [← hy]; exact hconj_ss y c₂B
  obtain ⟨X_D, π_D, hπ_D, hker_D, ht₁_D⟩ :=
    AlgebraicGroup.exists_diagonalizable_surjection_of_isSemisimplePoint B t₁
      ((HopfAlgebra.isSemisimplePoint_def t₁).mpr
        (HopfAlgebra.Point.isSemisimple_pointsAction_semisimplePart K B.obj K c₁B))
  have hI₁_le_D : I₁ ≤ HopfIdeal.kerOfSurjective π_D hπ_D := by
    rw [hker_D, HopfIdeal.le_vanishingIdeal_iff, Subgroup.zpowers_le]; exact ht₁_mem
  have hI₁_ker : I₁.toIdeal ≤ RingHom.ker π₁.toAlgHom.toRingHom := fun a ha ↦
    (HopfIdeal.mem_kerOfSurjective π₁ hπ₁).mp (hker₁.symm ▸ (show a ∈ I₁ from ha))
  let eB : (B.quotient I₁).obj ≃ₐc[K] MonoidAlgebra K X₁ :=
    BialgEquiv.ofBijective (Bialgebra.Quotient.liftBialgHom I₁.toIdeal π₁ hI₁_ker)
      ⟨fun u v huv ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
        rw [Ideal.Quotient.eq]
        have hπeq : π₁ a = π₁ b := by simpa [Bialgebra.Quotient.liftBialgHom_mk] using huv
        exact hker₁ ▸ (HopfIdeal.mem_kerOfSurjective π₁ hπ₁).mpr
          (by rw [map_sub, sub_eq_zero]; exact hπeq),
       fun w ↦ by
        obtain ⟨a, rfl⟩ := hπ₁ w
        exact ⟨Ideal.Quotient.mk _ a, Bialgebra.Quotient.liftBialgHom_mk I₁.toIdeal π₁ hI₁_ker a⟩⟩
  have heB_mk : ∀ a : B.obj, eB (Ideal.Quotient.mk I₁.toIdeal a) = π₁ a :=
    fun a ↦ Bialgebra.Quotient.liftBialgHom_mk I₁.toIdeal π₁ hI₁_ker a
  let liftT₁ : (B.obj ⧸ I₁.toIdeal) →ₐ[K] K :=
    Ideal.Quotient.liftₐ I₁.toIdeal t₁.ofConv (fun a ha ↦
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff B.obj I₁ (CommAlgCat.of K K) t₁).mp
        ht₁_mem a ha)
  let tT : WithConv (MonoidAlgebra K X₁ →ₐ[K] K) :=
    WithConv.toConv (liftT₁.comp eB.symm.toBialgHom.toAlgHom)
  have htT : π₁.mapDomain tT = t₁ := by
    rw [BialgHom.mapDomain_apply]; apply WithConv.ofConv_injective; ext a
    change liftT₁ (eB.symm (π₁ a)) = t₁.ofConv a
    rw [← heB_mk a, eB.symm_apply_apply]; rfl
  have htT_reg := hh₁ b₀ x c₁ (fun h0 ↦ hb₀_ne (by simp [b₀, h0])) hx tT htT
  have hI₁_kerD : I₁.toIdeal ≤ RingHom.ker π_D.toAlgHom.toRingHom := fun a ha ↦
    (HopfIdeal.mem_kerOfSurjective π_D hπ_D).mp (hI₁_le_D ha)
  let ρ : MonoidAlgebra K X₁ →ₐc[K] MonoidAlgebra K X_D :=
    (Bialgebra.Quotient.liftBialgHom I₁.toIdeal π_D hI₁_kerD).comp eB.symm.toBialgHom
  have hρπ : ρ.comp π₁ = π_D := by
    apply BialgHom.coe_toAlgHom_injective; apply AlgHom.ext; intro a
    change Bialgebra.Quotient.liftBialgHom I₁.toIdeal π_D hI₁_kerD (eB.symm (π₁ a)) = π_D a
    rw [← heB_mk a, eB.symm_apply_apply, Bialgebra.Quotient.liftBialgHom_mk]
  let q : X₁ →* X_D :=
    { toFun := fun χ ↦ TauCeti.MonoidAlgebra.groupLikeEquiv K
        (ρ.mapGroupLike ⟨MonoidAlgebra.single χ 1, MonoidAlgebra.isGroupLikeElem_single_one χ⟩)
      map_one' := by
        rw [TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff, BialgHom.val_mapGroupLike]
        change ρ (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
        rw [← MonoidAlgebra.one_def, map_one, MonoidAlgebra.one_def]
      map_mul' := fun χ₁ χ₂ ↦ by
        rw [TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff, BialgHom.val_mapGroupLike]
        let g₁ : GroupLike K (MonoidAlgebra K X₁) :=
          ⟨MonoidAlgebra.single χ₁ 1, MonoidAlgebra.isGroupLikeElem_single_one χ₁⟩
        let g₂ : GroupLike K (MonoidAlgebra K X₁) :=
          ⟨MonoidAlgebra.single χ₂ 1, MonoidAlgebra.isGroupLikeElem_single_one χ₂⟩
        have h1 : ρ g₁.1 = MonoidAlgebra.single
            (TauCeti.MonoidAlgebra.groupLikeEquiv K (ρ.mapGroupLike g₁)) 1 := by
          rw [← BialgHom.val_mapGroupLike]
          exact (TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff K (ρ.mapGroupLike g₁) _).mp rfl
        have h2 : ρ g₂.1 = MonoidAlgebra.single
            (TauCeti.MonoidAlgebra.groupLikeEquiv K (ρ.mapGroupLike g₂)) 1 := by
          rw [← BialgHom.val_mapGroupLike]
          exact (TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff K (ρ.mapGroupLike g₂) _).mp rfl
        change ρ (MonoidAlgebra.single (χ₁ * χ₂) 1) = _
        rw [show MonoidAlgebra.single (χ₁ * χ₂) (1 : K) = g₁.1 * g₂.1 by
              change MonoidAlgebra.single (χ₁ * χ₂) 1 =
                MonoidAlgebra.single χ₁ 1 * MonoidAlgebra.single χ₂ 1
              rw [MonoidAlgebra.single_mul_single, one_mul],
          map_mul, h1, h2, MonoidAlgebra.single_mul_single, one_mul] }
  have hq : π_D = (MonoidAlgebra.mapDomainBialgHom K q).comp π₁ := by
    have hρ_eq : ρ = MonoidAlgebra.mapDomainBialgHom K q := by
      apply BialgHom.coe_toAlgHom_injective; apply MonoidAlgebra.algHom_ext
      · intro χ
        change ρ (MonoidAlgebra.single χ 1) =
          (MonoidAlgebra.mapDomainBialgHom K q) (MonoidAlgebra.single χ 1)
        rw [show (MonoidAlgebra.mapDomainBialgHom K q) (MonoidAlgebra.single χ (1 : K)) =
            MonoidAlgebra.single (q χ) (1 : K) by simp [MonoidAlgebra.mapDomainBialgHom]]
        rw [← BialgHom.val_mapGroupLike ρ ⟨MonoidAlgebra.single χ 1,
          MonoidAlgebra.isGroupLikeElem_single_one χ⟩]
        exact (TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff K _ _).mp rfl
      · exact Subsingleton.elim _ _
    rw [← hρπ, hρ_eq]
  have hCD_eq_C₁ : π_D.centralizerHopfIdeal.identityComponent = C₁ := by
    let C_D := π_D.centralizerHopfIdeal.identityComponent
    have hCD_le_C₁ : C_D ≤ C₁ := by
      have hle_cent : π_D.centralizerHopfIdeal ≤ π₁.centralizerHopfIdeal := by
        rw [hq]
        exact BialgHom.centralizerHopfIdeal_comp_le π₁ (MonoidAlgebra.mapDomainBialgHom K q)
      exact HopfIdeal.identityComponent_le_of_le (H := B)
        (hle_cent.trans (HopfIdeal.le_identityComponent (H := B) _))
        (HopfIdeal.geometricallyConnected_identityComponent (H := B) _)
    have hlie_eq : C_D.lieSubalgebra (B := K) = C₁.lieSubalgebra (B := K) := by
      rw [HopfIdeal.lieSubalgebra_identityComponent, HopfIdeal.lieSubalgebra_identityComponent]
      apply LieSubalgebra.toSubmodule_injective
      rw [hq, BialgHom.lieSubalgebra_centralizerHopfIdeal_mapDomainBialgHom_comp_toSubmodule,
        BialgHom.lieSubalgebra_centralizerHopfIdeal_toSubmodule]
      congr 1; apply le_antisymm
      · refine iSup₂_le fun α hα ↦ ?_
        by_cases hα1 : α = 1
        · rw [hα1]
        · have hnot : α ∉ Derivation.nontrivialAdjointWeights π₁ := fun hmem ↦ by
            apply htT_reg α hmem
            obtain ⟨b, hb⟩ := hπ₁ (MonoidAlgebra.single α (1 : K))
            have h1 : t₁.ofConv b = tT.ofConv (MonoidAlgebra.single α (1 : K)) := by
              rw [← htT, BialgHom.mapDomain_apply, ← hb]; rfl
            have h2 : π_D (b - 1) = 0 := by
              rw [map_sub, map_one, hq, BialgHom.comp_apply, hb,
                show MonoidAlgebra.mapDomainBialgHom K q (MonoidAlgebra.single α (1 : K)) =
                  MonoidAlgebra.single (q α) (1 : K) by simp [MonoidAlgebra.mapDomainBialgHom],
                show q α = 1 from hα, ← MonoidAlgebra.one_def, sub_self]
            have ht₁_sub :=
              (CommHopfAlgCat.mem_quotientPointsSubgroup_iff B.obj _ (CommAlgCat.of K K) t₁).mp
                ht₁_D (b - 1) (by rw [← hker_D, HopfIdeal.mem_kerOfSurjective]; exact h2)
            rw [map_sub, map_one, sub_eq_zero] at ht₁_sub; rw [← h1, ht₁_sub]
          rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights hα1 hnot]
          exact bot_le
      · exact le_iSup₂_of_le 1 (map_one q) le_rfl
    have : Algebra.Smooth K (B.quotient π_D.centralizerHopfIdeal).obj :=
      (smoothCommHopfAlgProperty_iff _).mp
        (BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal π_D)
    have : Algebra.Smooth K (B.quotient C_D).obj := HopfIdeal.smooth_identityComponent (H := B) _
    have : ConnectedSpace (PrimeSpectrum (B.quotient C_D).obj) :=
      (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K _).mp
        (HopfIdeal.geometricallyConnected_identityComponent (H := B) _)
    let qCD := Bialgebra.Quotient.mkBialgHom (R := K) C_D.toIdeal
    let Jbar : HopfIdeal K (B.quotient C_D).obj := C₁.map qCD
    have : Algebra.Smooth K ((B.quotient C_D).obj ⧸ Jbar.toIdeal) :=
      (smoothCommHopfAlgProperty_iff _).mp
        ((smoothCommHopfAlgProperty K).prop_of_iso
          (ObjectProperty.ι _ |>.mapIso (quotientMapIso B hCD_le_C₁).symm)
          ((smoothCommHopfAlgProperty_iff _).mpr hsmC₁))
    have hJbar_lie : Jbar.lieSubalgebra (B := K) = ⊤ := by
      rw [eq_top_iff]; intro d _
      have hd_CD : TauCeti.derivationComp (B := K) qCD d ∈ C_D.lieSubalgebra (B := K) := by
        rw [HopfIdeal.mem_lieSubalgebra_iff]
        intro a ha
        rw [TauCeti.derivationComp_apply]
        change d (Ideal.Quotient.mk C_D.toIdeal a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
      rw [hlie_eq, HopfIdeal.mem_lieSubalgebra_iff] at hd_CD
      rw [HopfIdeal.mem_lieSubalgebra_iff]
      intro u hu
      obtain ⟨a, ha, rfl⟩ := (HopfIdeal.mem_map_iff_of_surjective (mkBialgHom_surjective C_D)).mp hu
      have hda := hd_CD a ha
      rwa [TauCeti.derivationComp_apply] at hda
    have hJbar_bot := HopfIdeal.eq_bot_of_lieSubalgebra_eq_top (H := B.quotient C_D) Jbar hJbar_lie
    exact le_antisymm hCD_le_C₁ fun a ha ↦ by
      have h0 : qCD a ∈ Jbar := HopfIdeal.mem_map_of_mem qCD ha
      rw [hJbar_bot] at h0; exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  let I₂' : HopfIdeal K B.obj := I₂.conjugate (x⁻¹ * y)
  have hT₂'_mem_t₁ : t₁ ∈ CommHopfAlgCat.quotientPointsSubgroup B.obj I₂' (CommAlgCat.of K K) := by
    have h1 : t₁ = (x⁻¹ * y) * t₂ * (x⁻¹ * y)⁻¹ := by
      have hxy : x * t₁ * x⁻¹ = y * t₂ * y⁻¹ := hs₀_eq₁.symm.trans hs₀_eq₂
      calc t₁ = x⁻¹ * (x * t₁ * x⁻¹) * x := by group
        _ = x⁻¹ * (y * t₂ * y⁻¹) * x := by rw [hxy]
        _ = (x⁻¹ * y) * t₂ * (x⁻¹ * y)⁻¹ := by group
    rw [h1]; exact (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff I₂ (x⁻¹ * y) t₂).mpr ht₂_mem
  have hI₂'_le_D : I₂' ≤ HopfIdeal.kerOfSurjective π_D hπ_D := by
    rw [hker_D, HopfIdeal.le_vanishingIdeal_iff, Subgroup.zpowers_le]; exact hT₂'_mem_t₁
  have hT₂'_torus : torusCommHopfAlgProperty K (B.quotient I₂') :=
    (torusCommHopfAlgProperty K).prop_of_iso (I₂.quotientConjugationIso I₂' (x⁻¹ * y) rfl).symm
      hT₂_torus
  have hCD_le_I₂' : π_D.centralizerHopfIdeal.identityComponent ≤ I₂' :=
    centralizer_identityComponent_le_of_le_ker B π_D hπ_D hT₂'_torus hI₂'_le_D
  rw [hCD_eq_C₁] at hCD_le_I₂'
  have hI₁_le_I₂' :=
    torus_le_of_le_centralizer_identityComponent B hT₁ π₁ hπ₁ hker₁ hT₂'_torus hCD_le_I₂'
  have hT₂'_max := isMaximalTorus_conjugate B hT₂ (x⁻¹ * y)
  exact ⟨x⁻¹ * y, le_antisymm
    (((HopfIdeal.isMaximalTorus_iff K B.obj I₂').mp hT₂'_max).2 I₁ hT₁_torus hI₁_le_I₂')
    hI₁_le_I₂'⟩

end SolvableTorusConjugacy

section TrivialOnTorus

/-- **Torus-trivial characters are trivial.** Let `H` be a smooth connected affine algebraic group
over an algebraically closed field `K`, with a maximal torus `T` contained in a Borel subgroup
`B` satisfying `C_H(T)^0 ≤ B`. Any group-like element of `H` whose restriction to `T` is `1`
equals `1`. -/
theorem groupLike_eq_one_of_torus_trivial
    {K : Type u} [Field K] [IsAlgClosed K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K)
    (hsm : smoothCommHopfAlgProperty K H.obj)
    (hconn : ConnectedSpace (PrimeSpectrum H.obj))
    {r : ℕ}
    (π_H : H.obj →ₐc[K] MonoidAlgebra K (SplitTorus.characterGroup (ULift.{u, 0} (Fin r))))
    (hπ_H : Function.Surjective π_H)
    (hT_max : HopfIdeal.IsMaximalTorus K H.obj (HopfIdeal.kerOfSurjective π_H hπ_H))
    {I_B : HopfIdeal K H.obj} (hB : HopfIdeal.IsBorelOverAlgClosed K H I_B)
    (hBC : I_B ≤ π_H.centralizerHopfIdeal.identityComponent)
    (hBT : I_B ≤ HopfIdeal.kerOfSurjective π_H hπ_H)
    (x : GroupLike K H.obj) (hxT : x.1 - 1 ∈ HopfIdeal.kerOfSurjective π_H hπ_H) : x = 1 := by
  obtain ⟨hBsm, hBgc, hBsolv⟩ := (HopfIdeal.isBorelCandidate_iff K H I_B).mp
    ((HopfIdeal.isBorelOverAlgClosed_iff K H I_B).mp hB).2.prop
  let B := H.quotient I_B
  have : Algebra.Smooth K B.obj := (smoothCommHopfAlgProperty_iff B.obj).mp hBsm
  have : IsReduced B.obj := TauCeti.isReduced_of_smooth K B.obj
  have : ConnectedSpace (PrimeSpectrum B.obj) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K B.obj).mp hBgc
  have : Group.IsSolvable (WithConv (B.obj →ₐ[K] K)) :=
    isSolvable_of_geometricallySolvable B.obj hBsolv
  let qB := Bialgebra.Quotient.mkBialgHom (R := K) I_B.toIdeal
  let I_TB : HopfIdeal K B.obj := (HopfIdeal.kerOfSurjective π_H hπ_H).map qB
  have hTB_max := isMaximalTorus_map_of_le H hT_max hBT
  obtain ⟨n, π, hπ, hker⟩ :=
    splitTorus_surjection_of_torus ((HopfIdeal.isMaximalTorus_iff K B.obj I_TB).mp hTB_max).1
  let C : HopfIdeal K B.obj := π.centralizerHopfIdeal.identityComponent
  have : Algebra.Smooth K (B.quotient π.centralizerHopfIdeal).obj :=
    (smoothCommHopfAlgProperty_iff _).mp
      (BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal π)
  have hsmC : Algebra.Smooth K (B.quotient C).obj := HopfIdeal.smooth_identityComponent (H := B) _
  have : IsReduced (B.obj ⧸ C.toIdeal) := TauCeti.isReduced_of_smooth K (B.quotient C).obj
  let xB : GroupLike K B.obj := qB.mapGroupLike x
  have hxB_C : xB.1 - 1 ∈ C.toIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply TauCeti.eq_of_forall_algHom_apply_eq (k := K) (K := K)
    intro c_alg
    let c : WithConv ((B.obj ⧸ C.toIdeal) →ₐ[K] K) := WithConv.toConv c_alg
    let cB := BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (R := K) C.toIdeal) c
    rw [map_zero]
    have hval : c_alg (Ideal.Quotient.mk C.toIdeal (xB.1 - 1)) = cB.ofConv (xB.1 - 1) := by
      dsimp only [cB]; rw [BialgHom.mapDomain_apply]; rfl
    rw [hval, map_sub, map_one, sub_eq_zero,
      (HopfAlgebra.Point.semisimplePart_mul_unipotentPart K B.obj K cB).symm,
      conv_mul_apply_groupLike]
    have hunip : (HopfAlgebra.Point.unipotentPart K B.obj K cB).ofConv xB.1 = 1 := by
      rw [← HopfAlgebra.Point.jordanDecomposition_snd K B.obj K cB]
      exact (HopfAlgebra.isUnipotentPoint_iff_forall_apply_groupLike_eq_one _).mp
        (HopfAlgebra.Point.jordanDecomposition_spec K B.obj K cB).2.1 xB
    have hss_mem :=
      semisimplePart_mem_torus_of_mem_centralizer_identityComponent B hTB_max π hπ hker c
    have hxB_TB : xB.1 - 1 ∈ I_TB := by
      rw [BialgHom.val_mapGroupLike, ← map_one qB, ← map_sub]
      exact HopfIdeal.mem_map_of_mem qB hxT
    have hss_eq :=
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff B.obj I_TB (CommAlgCat.of K K) _).mp
        hss_mem (xB.1 - 1) hxB_TB
    rw [map_sub, map_one, sub_eq_zero] at hss_eq; rw [hss_eq, hunip, mul_one]
  have : IsDomain (MonoidAlgebra K (SplitTorus.characterGroup (ULift.{u, 0} (Fin n)))) :=
    isDomain_splitTorus n
  have hxB_eq : xB.1 - 1 = 0 := by
    apply AlgebraicGroup.conjugationQuotientAlgHom_injective_of_le_centralizer B hBsm inferInstance
      π hπ C ((smoothCommHopfAlgProperty_iff _).mpr hsmC) le_rfl
    rw [map_zero, AlgebraicGroup.conjugationQuotientAlgHom_def, AlgHom.comp_apply, map_sub,
      map_one, conjugationAlgHom_groupLike xB, map_sub, map_one,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change 1 ⊗ₜ[K] Ideal.Quotient.mk C.toIdeal xB.1 - 1 ⊗ₜ[K] 1 = 0
    rw [← TensorProduct.tmul_sub, ← map_one (Ideal.Quotient.mk C.toIdeal), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem.mpr hxB_C, TensorProduct.tmul_zero]
  have hx_B : x.1 - 1 ∈ I_B := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change qB (x.1 - 1) = 0; rw [map_sub, map_one, ← BialgHom.val_mapGroupLike]; exact hxB_eq)
  have : Algebra.Smooth K H.obj := (smoothCommHopfAlgProperty_iff H.obj).mp hsm
  have : IsReduced H.obj := TauCeti.isReduced_of_smooth K H.obj
  have : IsDomain (MonoidAlgebra K (SplitTorus.characterGroup (ULift.{u, 0} (Fin r)))) :=
    isDomain_splitTorus r
  apply GroupLike.ext; apply TauCeti.eq_of_forall_algHom_apply_eq (k := K) (K := K)
  intro g_alg
  let g : WithConv (H.obj →ₐ[K] K) := WithConv.toConv g_alg
  obtain ⟨w, hw⟩ := AlgebraicGroup.exists_conjugate_mem_isBorelOverAlgClosed_of_le_centralizer
    H hsm hconn π_H hπ_H I_B hB hBC g
  have h1 : (w⁻¹ * g * w).ofConv (x.1 - 1) = 0 :=
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H.obj I_B (CommAlgCat.of K K) _).mp
      hw (x.1 - 1) hx_B
  rw [map_sub, map_one, sub_eq_zero] at h1
  have h2 : (w⁻¹ * g * w).ofConv x.1 = g.ofConv x.1 := by
    simpa [inv_inv] using conv_conj_apply_groupLike w⁻¹ g x
  rw [h2] at h1; simpa [g] using h1

end TrivialOnTorus

/-- Non-vacuity witness: in the 1-dimensional split torus `𝔾_m` over an algebraically closed field,
the trivial Hopf ideal `⊥` is a maximal torus and is self-conjugate. -/
private example (K : Type u) [Field K] [IsAlgClosed K] :
    let B := DiagonalizableGroup.coordinateRing K (SplitTorus.characterGroup (ULift.{u, 0} (Fin 1)))
    have hT := (splitTorusCommHopfAlgProperty_coordinateRing K
      (SplitTorus.characterGroup (ULift.{u, 0} (Fin 1)))).torus K _
    have : Algebra.Smooth K B.obj := (smoothCommHopfAlgProperty_iff _).mp (hT.smooth K _)
    have : ConnectedSpace (PrimeSpectrum B.obj) :=
      (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K _).mp
        (hT.geometricallyConnected K _)
    have : Group.IsSolvable (WithConv (B.obj →ₐ[K] K)) := Group.isSolvable_of_comm mul_comm
    have : HopfIdeal.IsMaximalTorus K B.obj ⊥ :=
      (HopfIdeal.isMaximalTorus_iff K B.obj ⊥).mpr
        ⟨(torusCommHopfAlgProperty K).prop_of_iso
          (ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBotIso B.obj)).symm hT,
          fun _ _ h ↦ le_bot_iff.mp h ▸ le_rfl⟩
    ∃ b : WithConv (B.obj →ₐ[K] K), (⊥ : HopfIdeal K B.obj).conjugate b = ⊥ := by
  intro B _ _ _ _ hmax
  exact exists_conjugate_eq_of_isMaximalTorus_of_isSolvable B hmax hmax

end PaperLib.RepresentationTheory.SemisimpleLocal
