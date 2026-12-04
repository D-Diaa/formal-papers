/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic

import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import PaperLib.RepresentationTheory.AlgebraicGroup.BorelOrbit
import PaperLib.RepresentationTheory.AlgebraicGroup.RankZeroUnipotent
import PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.SemisimpleCharacterBase
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Commutative
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.RationalPoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedPoints
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.FixedPoint.Existence
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points
import TauCeti.Algebra.AlgebraicGroup.Smooth.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Semisimple.Basic
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Triviality of Characters of Semisimple Algebraic Groups

This module proves under standard Lean axioms that every group-like element (algebraic character)
of a semisimple affine algebraic group over an arbitrary field `F` is trivial (`x = 1`), uniformly
in characteristic zero and positive characteristic.

## Main results

* `PaperLib.RepresentationTheory.SemisimpleLocal.semisimple_groupLike_eq_one`: every group-like
  element of a semisimple finite-type commutative Hopf algebra over a field `F` equals `1`.

## References

* A. Borel, *Linear Algebraic Groups* (1991), Graduate Texts in Mathematics 126, §§10.6, 11.10, 14,
  doi:10.1007/978-1-4612-0941-6.
* J. S. Milne, *Algebraic Groups* (2017), Cambridge Studies in Advanced Mathematics 170, Ch. 16–21,
  doi:10.1017/9781316711736.
* T. A. Springer, *Linear Algebraic Groups* (1998), Progress in Mathematics 9, §8.1,
  doi:10.1007/978-0-8176-4840-4.

## Tags

semisimple algebraic group, character, group-like element, maximal torus, Weyl group
-/

public section

namespace PaperLib.RepresentationTheory.SemisimpleLocal

open CategoryTheory WithConv TauCeti
open scoped TensorProduct

universe u

section LocalHelpers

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


end LocalHelpers

section NontrivialOnTorus

private lemma eval_weight_sum_limit {K M : Type u} [Field K] [IsAlgClosed K]
    [AddCommGroup M] [Module K M]
    (S : Finset ℤ) (v : ℤ → M) (k₀ : ℤ) (hk₀_mem : k₀ ∈ S) (hk₀_le : ∀ k ∈ S, k₀ ≤ k)
    {n : ℕ} {s : SymmetricAlgebra K (Module.Dual K M)}
    (hs : s ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K M) n)
    (hvan : ∀ u : Kˣ, SymmetricAlgebra.lift
      (Module.Dual.eval K M (∑ k ∈ S, (u : K) ^ k • v k)) s = 0) :
    SymmetricAlgebra.lift (Module.Dual.eval K M (v k₀)) s = 0 := by
  classical
  let e : Module.Dual K M →ₗ[K] Polynomial K :=
    { toFun := fun φ ↦ ∑ k ∈ S, Polynomial.C (φ (v k)) * Polynomial.X ^ (k - k₀).toNat
      map_add' := fun _ _ ↦ by
        simp only [LinearMap.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
          ← Finset.mul_sum, Polynomial.smul_eq_C_mul] }
  let p : Polynomial K := SymmetricAlgebra.lift e s
  have heval_u : ∀ u : Kˣ, Polynomial.eval (u : K) p = 0 := fun u ↦ by
    have hcomp : (Polynomial.aeval (u : K)).comp (SymmetricAlgebra.lift e) =
        SymmetricAlgebra.lift ((u : K) ^ (-k₀) •
          Module.Dual.eval K M (∑ k ∈ S, (u : K) ^ k • v k)) := by
      apply SymmetricAlgebra.algHom_ext; ext φ
      change (Polynomial.aeval (u : K)) ((SymmetricAlgebra.lift e) (SymmetricAlgebra.ι K _ φ)) =
        (SymmetricAlgebra.lift ((u : K) ^ (-k₀) •
          Module.Dual.eval K M (∑ k ∈ S, (u : K) ^ k • v k))) (SymmetricAlgebra.ι K _ φ)
      rw [SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply]
      change (Polynomial.aeval (u : K))
          (∑ k ∈ S, Polynomial.C (φ (v k)) * Polynomial.X ^ (k - k₀).toNat) =
        (u : K) ^ (-k₀) * φ (∑ k ∈ S, (u : K) ^ k • v k)
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
        RingHom.id_apply, map_smul, smul_eq_mul, ← zpow_natCast,
        Int.toNat_of_nonneg (sub_nonneg.mpr (hk₀_le k hk)), ← mul_assoc, ← zpow_add₀ u.ne_zero,
        add_comm (-k₀) k, ← sub_eq_add_neg, mul_comm]
    have h1 := AlgHom.congr_fun hcomp s
    simp only [AlgHom.comp_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Algebra.algebraMap_self, Polynomial.map_id] at h1
    change Polynomial.eval (u : K) p = _ at h1
    rw [h1, TauCeti.SymmetricAlgebra.lift_smul_of_mem_homogeneousSubmodule K (Module.Dual K M) _ _
      hs, hvan u, smul_zero]
  have hp0 : p = 0 := by
    by_contra hp_ne
    have hroots : ({a : K | Polynomial.eval a p = 0}).Finite :=
      (p.roots.toFinset.finite_toSet).subset fun a (ha : Polynomial.eval a p = 0) ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]; exact ha
    have hfin : ({a : K | a = 0 ∨ Polynomial.eval a p = 0}).Finite :=
      (Set.finite_singleton (0 : K)).union hroots
    obtain ⟨a, _, ha⟩ := ((Set.infinite_univ (α := K)).sdiff hfin).nonempty
    simp only [Set.mem_ofPred_eq, not_or] at ha
    exact ha.2 (heval_u (Units.mk0 a ha.1))
  have hcomp0 : (Polynomial.aeval (0 : K)).comp (SymmetricAlgebra.lift e) =
      SymmetricAlgebra.lift (Module.Dual.eval K M (v k₀)) := by
    apply SymmetricAlgebra.algHom_ext; ext φ
    change (Polynomial.aeval (0 : K)) ((SymmetricAlgebra.lift e) (SymmetricAlgebra.ι K _ φ)) =
      (SymmetricAlgebra.lift _) (SymmetricAlgebra.ι K _ φ)
    simp only [SymmetricAlgebra.lift_ι_apply, map_sum, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply, e, LinearMap.coe_mk,
      AddHom.coe_mk, Module.Dual.eval_apply]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k hk hne
      have hpos : (k - k₀).toNat ≠ 0 := by
        have hlt : 0 < k - k₀ := sub_pos.mpr (lt_of_le_of_ne (hk₀_le k hk) hne.symm)
        omega
      rw [zero_pow hpos, mul_zero]
    · intro h; exact absurd hk₀_mem h
  have h0 := AlgHom.congr_fun hcomp0 s
  simp only [AlgHom.comp_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    Algebra.algebraMap_self, Polynomial.map_id] at h0
  rw [show p = SymmetricAlgebra.lift e s from rfl] at hp0
  rw [hp0, Polynomial.eval_zero] at h0; exact h0.symm

private lemma exists_weylInvariant_cocharacter {K : Type u} [Field K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) {r : ℕ}
    (π : H.obj →ₐc[K] MonoidAlgebra K (SplitTorus.characterGroup (ULift.{u, 0} (Fin r))))
    (hπ : Function.Surjective π) (x : GroupLike K H.obj)
    (hxT : x.1 - 1 ∉ HopfIdeal.kerOfSurjective π hπ) :
    ∃ ψ : SplitTorus.characterGroup (ULift.{u, 0} (Fin r)) →* Multiplicative ℤ,
      (∀ (n : π.normalizerPoints hπ) (u : Kˣ),
        (n : WithConv (H.obj →ₐ[K] K)) * Cocharacter.pointsHom K (π.cocharacter ψ) u *
          (n : WithConv (H.obj →ₐ[K] K))⁻¹ = Cocharacter.pointsHom K (π.cocharacter ψ) u) ∧
      π.cocharacter ψ (x.1 - 1) ≠ 0 := by
  classical
  let σ := ULift.{u, 0} (Fin r)
  let X := SplitTorus.characterGroup σ
  let χ : X := TauCeti.MonoidAlgebra.groupLikeEquiv K (π.mapGroupLike x)
  have hπx : π x.1 = MonoidAlgebra.single χ (1 : K) := by
    rw [← BialgHom.val_mapGroupLike]
    exact (TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff K (π.mapGroupLike x) χ).mp rfl
  have hχ_ne : χ ≠ 1 := fun h1 ↦ hxT (by
    rw [HopfIdeal.mem_kerOfSurjective, map_sub, map_one, hπx, h1, ← MonoidAlgebra.one_def,
      sub_self])
  have hχ_weyl : ∀ w ∈ π.weylGroup hπ, w χ = χ := fun w hw ↦ by
    obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff π hπ).mp hw
    have h1 : π (HopfAlgebra.pointConjugationAlgHom g⁻¹ x.1) =
        MonoidAlgebra.domCongr K K w (π x.1) := AlgHom.congr_fun hg x.1
    rw [pointConjugationAlgHom_groupLike, hπx] at h1
    have hcoeff := congrArg (fun p : MonoidAlgebra K X ↦ p.coeff χ) h1
    rw [MonoidAlgebra.coeff_domCongr, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hcoeff
    by_contra hne
    have hne' : w.symm χ ≠ χ := fun heq ↦ hne (by simpa using congrArg w heq.symm)
    rw [Finsupp.single_eq_of_ne hne'] at hcoeff; exact one_ne_zero hcoeff
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : σ, (Multiplicative.toAdd χ : σ →₀ ℤ) i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hχ_ne (Multiplicative.toAdd.injective (Finsupp.ext hall))
  let ψ₀ : X →* Multiplicative ℤ :=
    { toFun := fun α ↦ Multiplicative.ofAdd ((Multiplicative.toAdd α : σ →₀ ℤ) i₀)
      map_one' := by simp
      map_mul' := fun α₁ α₂ ↦ by
        change Multiplicative.ofAdd ((Multiplicative.toAdd (α₁ * α₂) : σ →₀ ℤ) i₀) =
          Multiplicative.ofAdd ((Multiplicative.toAdd α₁ : σ →₀ ℤ) i₀ +
            (Multiplicative.toAdd α₂ : σ →₀ ℤ) i₀)
        rw [toAdd_mul, Finsupp.add_apply] }
  let _ : Fintype (π.weylGroup hπ) := Fintype.ofFinite _
  let ψ : X →* Multiplicative ℤ := ∏ w : π.weylGroup hπ, ψ₀.comp w.1.toMonoidHom
  have hψ_apply : ∀ α : X, ψ α = ∏ w : π.weylGroup hπ, ψ₀ (w.1 α) := fun α ↦ by
    change (∏ w : π.weylGroup hπ, ψ₀.comp w.1.toMonoidHom) α = _
    induction (Finset.univ : Finset (π.weylGroup hπ)) using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.prod_insert ha]
  have hψ_inv : ∀ w : π.weylGroup hπ, ψ.comp w.1.toMonoidHom = ψ := fun w ↦ by
    apply MonoidHom.ext; intro α
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, hψ_apply]
    exact Fintype.prod_equiv (Equiv.mulRight w) _ _ fun _ ↦ rfl
  have hψχ_ne : Multiplicative.toAdd (ψ χ) ≠ 0 := by
    have hval : ψ χ = (ψ₀ χ) ^ Fintype.card (π.weylGroup hπ) := by
      rw [hψ_apply]
      trans ∏ _ : π.weylGroup hπ, ψ₀ χ
      · exact Finset.prod_congr rfl fun w _ ↦ congrArg ψ₀ (hχ_weyl w.1 w.2)
      · rw [Finset.prod_const, Finset.card_univ]
    rw [hval, toAdd_pow, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hi₀
  refine ⟨ψ, fun n u ↦ ?_, fun h0 ↦ ?_⟩
  · have h1 := BialgHom.pointsHom_conjCocharacter (A := K) (π.cocharacter ψ) n.1 u
    have h2 : (π.cocharacter ψ).conjCocharacter n.1 = π.cocharacter ψ := by
      rw [BialgHom.conjCocharacter_cocharacter π hπ n ψ]
      have hw : (π.normalizerCharacterHom hπ n⁻¹ : MulAut X) ∈ π.weylGroup hπ := by
        rw [← BialgHom.coe_normalizerQuotientCentralizerEquiv_mk]
        exact ((π.normalizerQuotientCentralizerEquiv hπ) _).2
      congr 1; exact hψ_inv ⟨_, hw⟩
    rw [h2] at h1; simpa using h1.symm
  · rw [map_sub, map_one, sub_eq_zero] at h0
    have hlx : π.cocharacter ψ x.1 = AddMonoidAlgebra.single (Multiplicative.toAdd (ψ χ)) (1 : K) :=
      by
      rw [← BialgHom.cocharacter_id_comp π ψ, BialgHom.comp_apply, hπx,
        BialgHom.cocharacter_id_single]
    rw [hlx] at h0
    have h1 : (1 : LaurentPolynomial K) = AddMonoidAlgebra.single (0 : ℤ) (1 : K) := rfl
    rw [h1] at h0
    have hcoeff := congrArg (fun p : LaurentPolynomial K ↦ p.coeff (Multiplicative.toAdd (ψ χ))) h0
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hψχ_ne] at hcoeff
    exact one_ne_zero hcoeff

private lemma cocharacter_weight_decomposition {K : Type u} [Field K] [IsAlgClosed K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) {X : Type u} [CommGroup X]
    (π : H.obj →ₐc[K] MonoidAlgebra K X) (ψ : X →* Multiplicative ℤ)
    (M : Type u) [AddCommGroup M] [Module K M] [Comodule K H.obj M] [Module.Finite K M] :
    let lM : H.obj →ₐc[K] MonoidAlgebra K (Multiplicative ℤ) :=
      (MonoidAlgebra.mapDomainBialgHom K ψ).comp π
    let _ : Comodule K (MonoidAlgebra K (Multiplicative ℤ)) M := Comodule.Corestrict lM.toCoalgHom
    let Mwt : ℤ → Submodule K M := fun k ↦
      Comodule.weightSpace K (Multiplicative ℤ) M (Multiplicative.ofAdd k)
    ∃ (S_all : Finset ℤ) (comp : ℤ → M →ₗ[K] M),
      (∀ k v, comp k v ∈ Mwt k) ∧
      (∀ v, ∑ k ∈ S_all, comp k v = v) ∧
      (∀ (u : Kˣ) (k : ℤ) {v : M}, v ∈ Mwt k →
        (Comodule.basePointsRepresentation M (Cocharacter.pointsHom K (π.cocharacter ψ) u)) v =
          (u : K) ^ k • v) ∧
      (∀ {k₁ k₂ : ℤ} {v : M}, v ∈ Mwt k₁ → v ∈ Mwt k₂ → v ≠ 0 → k₁ = k₂) ∧
      (∀ {v : M}, (∀ u : Kˣ, ∃ c : K,
        (Comodule.basePointsRepresentation M (Cocharacter.pointsHom K (π.cocharacter ψ) u)) v =
          c • v) → v ≠ 0 → ∃ k₀ : ℤ, v ∈ Mwt k₀) ∧
      (∀ {v : M} {k : ℤ}, (∀ u : Kˣ,
        (Comodule.basePointsRepresentation M (Cocharacter.pointsHom K (π.cocharacter ψ) u)) v =
          (u : K) ^ k • v) → v ∈ Mwt k) := by
  classical
  let lM : H.obj →ₐc[K] MonoidAlgebra K (Multiplicative ℤ) :=
    (MonoidAlgebra.mapDomainBialgHom K ψ).comp π
  let _ : Comodule K (MonoidAlgebra K (Multiplicative ℤ)) M := Comodule.Corestrict lM.toCoalgHom
  obtain ⟨ι, _, b, wt, hwt⟩ := Comodule.exists_basis_mem_weightSpace K (Multiplicative ℤ) M
  let Mwt : ℤ → Submodule K M := fun k ↦
    Comodule.weightSpace K (Multiplicative ℤ) M (Multiplicative.ofAdd k)
  let S_all : Finset ℤ := Finset.univ.image (fun i : ι ↦ Multiplicative.toAdd (wt i))
  let comp : ℤ → M →ₗ[K] M := fun k ↦
    ∑ i ∈ Finset.univ.filter (fun i : ι ↦ Multiplicative.toAdd (wt i) = k),
      (b.coord i).smulRight (b i)
  have hcomp_mem : ∀ k v, comp k v ∈ Mwt k := fun k v ↦ by
    dsimp only [comp, Mwt]; rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    rw [LinearMap.smulRight_apply]
    refine Submodule.smul_mem _ _ ?_
    have h1 : wt i = Multiplicative.ofAdd k := by
      simpa using congrArg Multiplicative.ofAdd (Finset.mem_filter.mp hi).2
    rw [← h1]; exact hwt i
  have hsum_comp : ∀ v : M, ∑ k ∈ S_all, comp k v = v := fun v ↦ by
    simp only [comp, LinearMap.sum_apply, LinearMap.smulRight_apply, Module.Basis.coord_apply]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset ι)) (t := S_all)
      (g := fun i : ι ↦ Multiplicative.toAdd (wt i))
      (f := fun i : ι ↦ b.repr v i • b i)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [hfib]; exact b.sum_repr v
  have hcomp_unique : ∀ (k : ℤ) (v : M), v ∈ Mwt k → ∀ i : ι,
      Multiplicative.toAdd (wt i) ≠ k → b.repr v i = 0 := by
    intro k v hv i hne
    have hco := (Comodule.mem_weightSpace (R := K) (G := Multiplicative ℤ)).mp hv
    have hco2 : Comodule.coact (R := K) (C := MonoidAlgebra K (Multiplicative ℤ)) v =
        ∑ j : ι, (b.repr v j • b j) ⊗ₜ[K] MonoidAlgebra.single (wt j) (1 : K) := by
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, (Comodule.mem_weightSpace (R := K) (G := Multiplicative ℤ)).mp (hwt j),
        TensorProduct.smul_tmul']
    let ev : M ⊗[K] MonoidAlgebra K (Multiplicative ℤ) →ₗ[K] K :=
      TensorProduct.lift (LinearMap.mk₂ K (fun m p ↦ b.coord i m * p.coeff (wt i))
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
    have h1 := congrArg ev (hco.symm.trans hco2)
    have hne' : Multiplicative.ofAdd k ≠ wt i := fun heq ↦
      hne (by simpa using congrArg Multiplicative.toAdd heq.symm)
    simp only [ev, map_sum, TensorProduct.lift.tmul, LinearMap.smul_apply, LinearMap.mk₂_apply,
      Module.Basis.coord_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne'.symm,
      mul_zero, map_smul, smul_eq_mul, Module.Basis.repr_self] at h1
    rw [Finset.sum_eq_single i] at h1
    · simp only [Finsupp.single_eq_same, mul_one] at h1; exact h1.symm
    · intro j _ hji; rw [Finsupp.single_eq_of_ne hji.symm, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hlam_act : ∀ (u : Kˣ) (k : ℤ) {v : M}, v ∈ Mwt k →
      (Comodule.basePointsRepresentation M (Cocharacter.pointsHom K (π.cocharacter ψ) u)) v =
        (u : K) ^ k • v := by
    intro u k v hv
    let ptU : WithConv (MonoidAlgebra K (Multiplicative ℤ) →ₐ[K] K) :=
      DiagonalizableGroup.pointsMulEquiv.symm (zpowersHom Kˣ u)
    have hpt_eq : Cocharacter.pointsHom K (π.cocharacter ψ) u = lM.mapDomain ptU := by
      rw [Cocharacter.pointsHom_apply]
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [BialgHom.mapDomain_apply, BialgHom.mapDomain_apply]
      change (TauCeti.laurentEval u) ((π.cocharacter ψ) a) =
        ptU.ofConv ((MonoidAlgebra.mapDomainBialgHom K ψ) (π a))
      rw [← BialgHom.cocharacter_id_comp π ψ, BialgHom.comp_apply]
      generalize π a = p
      induction p using MonoidAlgebra.induction_on with
      | of g =>
        rw [MonoidAlgebra.of_apply, BialgHom.cocharacter_id_single,
          show AddMonoidAlgebra.single (Multiplicative.toAdd (ψ g)) (1 : K) =
            LaurentPolynomial.T (Multiplicative.toAdd (ψ g)) from rfl,
          TauCeti.laurentEval_T]
        have hmd : (MonoidAlgebra.mapDomainBialgHom K ψ) (MonoidAlgebra.single g (1 : K)) =
            MonoidAlgebra.single (ψ g) (1 : K) := MonoidAlgebra.mapDomain_single
        rw [hmd]
        simp [ptU, DiagonalizableGroup.pointsMulEquiv_symm_apply, DiagonalizableGroup.point]
      | add x y hx hy => simp only [map_add, hx, hy]
      | smul r x hx => simp only [map_smul, hx]
    rw [hpt_eq, Comodule.basePointsRepresentation_apply, BialgHom.mapDomain_apply]
    have hwt_diag : v ∈ DiagonalizableGroup.weightSpace M lM.toCoalgHom (Multiplicative.ofAdd k) :=
      by
      rw [DiagonalizableGroup.mem_weightSpace]
      exact (Comodule.mem_weightSpace (R := K) (G := Multiplicative ℤ)).mp hv
    rw [DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace M lM ptU.ofConv (1 : K) hwt_diag,
      one_mul, TensorProduct.lid_tmul]
    simp [ptU, DiagonalizableGroup.pointsMulEquiv_symm_apply, DiagonalizableGroup.point]
  have hdisj : ∀ {k₁ k₂ : ℤ} {v : M}, v ∈ Mwt k₁ → v ∈ Mwt k₂ → v ≠ 0 → k₁ = k₂ := by
    intro k₁ k₂ v hv₁ hv₂ hv0; by_contra hne; apply hv0; rw [← b.sum_repr v]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : Multiplicative.toAdd (wt i) = k₁
    · rw [hcomp_unique k₂ v hv₂ i (hi.symm ▸ hne), zero_smul]
    · rw [hcomp_unique k₁ v hv₁ i hi, zero_smul]
  have hscalar_comp : ∀ (v : M) (u : Kˣ) (c : K),
      (Comodule.basePointsRepresentation M (Cocharacter.pointsHom K (π.cocharacter ψ) u)) v =
        c • v → ∀ j ∈ S_all, comp j v ≠ 0 → (u : K) ^ j = c := by
    intro v u c hc j hj hne0
    have hdiff : ∑ r ∈ S_all, ((u : K) ^ r - c) • comp r v = 0 := by
      have hl : (Comodule.basePointsRepresentation M
          (Cocharacter.pointsHom K (π.cocharacter ψ) u)) v =
          ∑ r ∈ S_all, (u : K) ^ r • comp r v := by
        conv_lhs => rw [← hsum_comp v]
        rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ hlam_act u r (hcomp_mem r v)
      simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ← hl, hsum_comp v, hc,
        sub_self]
    obtain ⟨i, hi⟩ : ∃ i : ι, b.repr (comp j v) i ≠ 0 := by
      by_contra hall'; push Not at hall'
      exact hne0 (b.repr.injective (by rw [map_zero]; exact Finsupp.ext hall'))
    have hwi : Multiplicative.toAdd (wt i) = j := by
      by_contra hwi'; exact hi (hcomp_unique j (comp j v) (hcomp_mem j v) i hwi')
    have hrep := congrArg (fun m ↦ b.coord i m) hdiff
    rw [map_sum, map_zero] at hrep
    rw [Finset.sum_eq_single j] at hrep
    · rw [map_smul, smul_eq_mul, Module.Basis.coord_apply] at hrep
      exact sub_eq_zero.mp ((mul_eq_zero.mp hrep).resolve_right hi)
    · intro r _ hrj
      rw [map_smul, smul_eq_mul, Module.Basis.coord_apply,
        hcomp_unique r (comp r v) (hcomp_mem r v) i (hwi.symm ▸ hrj.symm), mul_zero]
    · intro h; exact absurd hj h
  have hzpow_inj : ∀ {j k : ℤ}, (∀ u : Kˣ, (u : K) ^ j = (u : K) ^ k) → j = k := fun {j k} h ↦ by
    by_contra hne
    obtain ⟨u, hu⟩ := exists_unit_pow_ne_one (K := K) (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne))
    have hu1 : u ^ (j - k) = 1 := Units.ext (by
      simpa [zpow_sub₀ u.ne_zero, h u] using div_self (zpow_ne_zero k u.ne_zero))
    rcases Int.natAbs_eq (j - k) with hpos | hneg
    · exact hu (by rw [← zpow_natCast, ← hpos, hu1])
    · exact hu (inv_eq_one.mp (by rw [← zpow_natCast, ← zpow_neg, ← hneg, hu1]))
  refine ⟨S_all, comp, hcomp_mem, hsum_comp, hlam_act, hdisj, ?_, ?_⟩
  · intro v hscal hv_ne
    obtain ⟨k₀, hk₀, hk₀_ne⟩ : ∃ k₀ ∈ S_all, comp k₀ v ≠ 0 := by
      by_contra hall; push Not at hall; apply hv_ne; rw [← hsum_comp v]
      exact Finset.sum_eq_zero hall
    refine ⟨k₀, ?_⟩
    rw [← hsum_comp v]; refine Submodule.sum_mem _ fun j hj ↦ ?_
    by_cases hj0 : comp j v = 0
    · rw [hj0]; exact Submodule.zero_mem _
    · have hjk : j = k₀ := hzpow_inj fun u ↦ by
        obtain ⟨c, hc⟩ := hscal u
        rw [hscalar_comp v u c hc j hj hj0, hscalar_comp v u c hc k₀ hk₀ hk₀_ne]
      rw [hjk]; exact hcomp_mem k₀ v
  · intro v k hact
    rw [← hsum_comp v]; refine Submodule.sum_mem _ fun j hj ↦ ?_
    by_cases hj0 : comp j v = 0
    · rw [hj0]; exact Submodule.zero_mem _
    · rw [hzpow_inj fun u ↦ hscalar_comp v u ((u : K) ^ k) (hact u) j hj hj0]
      exact hcomp_mem k v

private lemma conjugate_eq_of_map_conjugate_eq {K : Type u} [Field K] [IsAlgClosed K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K)
    {I_B I_T : HopfIdeal K H.obj} (hT_tor : torusCommHopfAlgProperty K (H.quotient I_T))
    (g : WithConv (H.obj →ₐ[K] K))
    (hBT : I_B ≤ I_T) (hIB_le_conj : I_B ≤ I_T.conjugate g⁻¹)
    (b : WithConv ((H.quotient I_B).obj →ₐ[K] K))
    (hb : ((I_T.conjugate g⁻¹).map (Bialgebra.Quotient.mkBialgHom (R := K) I_B.toIdeal)).conjugate b
      = I_T.map (Bialgebra.Quotient.mkBialgHom (R := K) I_B.toIdeal)) :
    I_T.conjugate ((Bialgebra.Quotient.mkBialgHom (R := K) I_B.toIdeal).mapDomain b * g⁻¹) = I_T :=
  by
  let qB := Bialgebra.Quotient.mkBialgHom (R := K) I_B.toIdeal
  let bH : WithConv (H.obj →ₐ[K] K) := qB.mapDomain b
  have hbH_mem : bH ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I_B (CommAlgCat.of K K) := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]; intro a ha
    dsimp only [bH]; rw [BialgHom.mapDomain_apply]
    change b.ofConv (Ideal.Quotient.mk I_B.toIdeal a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show a ∈ I_B.toIdeal from ha), map_zero]
  have : Algebra.Smooth K (H.quotient I_T).obj :=
    (smoothCommHopfAlgProperty_iff _).mp (hT_tor.smooth K _)
  have : IsReduced (H.quotient I_T).obj := TauCeti.isReduced_of_smooth K _
  have htorC := (torusCommHopfAlgProperty K).prop_of_iso
    (I_T.quotientConjugationIso _ (bH * g⁻¹) rfl).symm hT_tor
  have : Algebra.Smooth K (H.quotient (I_T.conjugate (bH * g⁻¹))).obj :=
    (smoothCommHopfAlgProperty_iff _).mp (htorC.smooth K _)
  have : IsReduced (H.quotient (I_T.conjugate (bH * g⁻¹))).obj := TauCeti.isReduced_of_smooth K _
  have hliftB : ∀ {u : WithConv (H.obj →ₐ[K] K)},
      u ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I_B (CommAlgCat.of K K) →
      ∃ uB : WithConv ((H.quotient I_B).obj →ₐ[K] K), qB.mapDomain uB = u := fun {u} hu ↦
    ⟨WithConv.toConv (Ideal.Quotient.liftₐ I_B.toIdeal u.ofConv (fun a ha ↦
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H.obj I_B (CommAlgCat.of K K) u).mp hu a ha)),
     by rw [BialgHom.mapDomain_apply]; apply WithConv.ofConv_injective; ext a; rfl⟩
  have hmem_map : ∀ {J : HopfIdeal K H.obj} (uB : WithConv ((H.quotient I_B).obj →ₐ[K] K)),
      uB ∈ CommHopfAlgCat.quotientPointsSubgroup (H.quotient I_B).obj (J.map qB)
        (CommAlgCat.of K K) ↔
      qB.mapDomain uB ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of K K) :=
    fun {J} uB ↦ by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    refine ⟨fun h a ha ↦ ?_, fun h u hu ↦ ?_⟩
    · rw [BialgHom.mapDomain_apply]; exact h (qB a) (HopfIdeal.mem_map_of_mem qB ha)
    · obtain ⟨a, ha, rfl⟩ := (HopfIdeal.mem_map_iff_of_surjective (mkBialgHom_surjective I_B)).mp hu
      have := h a ha; rwa [BialgHom.mapDomain_apply] at this
  have hconj_mem : ∀ (J : HopfIdeal K H.obj) (x y : WithConv (H.obj →ₐ[K] K)),
      y ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj (J.conjugate x) (CommAlgCat.of K K) ↔
      x⁻¹ * y * x ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of K K) :=
    fun J x y ↦ by
    have := CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff (H := H.obj) J x (x⁻¹ * y * x)
    have heq : x * (x⁻¹ * y * x) * x⁻¹ = y := by group
    rw [heq] at this; exact this
  have hpts_eq : ∀ s : WithConv (H.obj →ₐ[K] K),
      s ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj (I_T.conjugate (bH * g⁻¹))
        (CommAlgCat.of K K) ↔
      s ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I_T (CommAlgCat.of K K) := fun s ↦ by
    constructor
    · intro hs
      have hs_conj : bH⁻¹ * s * bH ∈
          CommHopfAlgCat.quotientPointsSubgroup H.obj (I_T.conjugate g⁻¹) (CommAlgCat.of K K) := by
        rw [hconj_mem I_T (bH * g⁻¹) s] at hs
        rw [hconj_mem I_T g⁻¹ (bH⁻¹ * s * bH)]
        rwa [show g⁻¹⁻¹ * (bH⁻¹ * s * bH) * g⁻¹ = (bH * g⁻¹)⁻¹ * s * (bH * g⁻¹) by group]
      have hs_B : s ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I_B (CommAlgCat.of K K) := by
        have h1 := CommHopfAlgCat.quotientPointsSubgroup_antitone H.obj (CommAlgCat.of K K)
          hIB_le_conj hs_conj
        simpa [mul_assoc] using Subgroup.mul_mem _ (Subgroup.mul_mem _ hbH_mem h1)
          (Subgroup.inv_mem _ hbH_mem)
      obtain ⟨sB, hsB⟩ := hliftB hs_B
      rw [← hsB] at hs_conj ⊢
      have hsB_conj : b⁻¹ * sB * b ∈ CommHopfAlgCat.quotientPointsSubgroup (H.quotient I_B).obj
          ((I_T.conjugate g⁻¹).map qB) (CommAlgCat.of K K) := by
        rw [hmem_map, map_mul, map_mul, map_inv]; exact hs_conj
      have hsB_T : sB ∈ CommHopfAlgCat.quotientPointsSubgroup (H.quotient I_B).obj
          (((I_T.conjugate g⁻¹).map qB).conjugate b) (CommAlgCat.of K K) := by
        have := (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff (H := (H.quotient I_B).obj)
          ((I_T.conjugate g⁻¹).map qB) b (b⁻¹ * sB * b)).mpr hsB_conj
        rwa [show b * (b⁻¹ * sB * b) * b⁻¹ = sB by group] at this
      rw [hb] at hsB_T; exact (hmem_map sB).mp hsB_T
    · intro hs
      have hs_B := CommHopfAlgCat.quotientPointsSubgroup_antitone H.obj (CommAlgCat.of K K) hBT hs
      obtain ⟨sB, hsB⟩ := hliftB hs_B
      rw [← hsB] at hs ⊢
      have hsB_T : sB ∈ CommHopfAlgCat.quotientPointsSubgroup (H.quotient I_B).obj
          (((I_T.conjugate g⁻¹).map qB).conjugate b) (CommAlgCat.of K K) := by
        rw [hb]; exact (hmem_map sB).mpr hs
      have hsB_conj : b⁻¹ * sB * b ∈ CommHopfAlgCat.quotientPointsSubgroup (H.quotient I_B).obj
          ((I_T.conjugate g⁻¹).map qB) (CommAlgCat.of K K) := by
        have := (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff (H := (H.quotient I_B).obj)
          ((I_T.conjugate g⁻¹).map qB) b (b⁻¹ * sB * b)).mp
            (by rwa [show b * (b⁻¹ * sB * b) * b⁻¹ = sB by group])
        exact this
      have hs_conj : bH⁻¹ * qB.mapDomain sB * bH ∈
          CommHopfAlgCat.quotientPointsSubgroup H.obj (I_T.conjugate g⁻¹) (CommAlgCat.of K K) := by
        simpa [map_mul, map_inv, bH] using (hmem_map _).mp hsB_conj
      rw [hconj_mem I_T g⁻¹ _] at hs_conj
      rw [hconj_mem I_T (bH * g⁻¹) _]
      rwa [show (bH * g⁻¹)⁻¹ * qB.mapDomain sB * (bH * g⁻¹) =
        g⁻¹⁻¹ * (bH⁻¹ * qB.mapDomain sB * bH) * g⁻¹ by group]
  exact le_antisymm
    (HopfIdeal.le_of_quotientPointsSubgroup_le (k := K) (K := K) fun s hs ↦ (hpts_eq s).mpr hs)
    (HopfIdeal.le_of_quotientPointsSubgroup_le (k := K) (K := K) fun s hs ↦ (hpts_eq s).mp hs)

private lemma not_torus_nontrivial_of_semisimple
    {K : Type u} [Field K] [IsAlgClosed K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K)
    (hsm : smoothCommHopfAlgProperty K H.obj)
    (hss_aug : ∀ (I : HopfIdeal K H.obj), I.IsNormal →
      geometricallyConnectedCommHopfAlgProperty K (H.quotient I).obj →
      Algebra.Smooth K (H.quotient I).obj →
      geometricallySolvablePointsCommHopfAlgProperty K (H.quotient I).obj →
      I = HopfIdeal.augmentation K H.obj)
    {r : ℕ}
    (π : H.obj →ₐc[K] MonoidAlgebra K (SplitTorus.characterGroup (ULift.{u, 0} (Fin r))))
    (hπ : Function.Surjective π)
    (hT_max : HopfIdeal.IsMaximalTorus K H.obj (HopfIdeal.kerOfSurjective π hπ))
    {I_B : HopfIdeal K H.obj} (hB : HopfIdeal.IsBorelOverAlgClosed K H I_B)
    (hBT : I_B ≤ HopfIdeal.kerOfSurjective π hπ)
    (x : GroupLike K H.obj) (hxT : x.1 - 1 ∉ HopfIdeal.kerOfSurjective π hπ) : False := by
  classical
  have : Algebra.Smooth K H.obj := (smoothCommHopfAlgProperty_iff H.obj).mp hsm
  have : IsReduced H.obj := TauCeti.isReduced_of_smooth K H.obj
  let X := SplitTorus.characterGroup (ULift.{u, 0} (Fin r))
  let I_T := HopfIdeal.kerOfSurjective π hπ
  obtain ⟨ψ, hlam_comm_norm, hlx_ne⟩ := exists_weylInvariant_cocharacter H π hπ x hxT
  let l : H.obj →ₐc[K] LaurentPolynomial K := π.cocharacter ψ
  let lamPt : Kˣ →* WithConv (H.obj →ₐ[K] K) := Cocharacter.pointsHom K l
  obtain ⟨M, _, _, _, _, v₀, hv₀, hZ_closed, hStab⟩ :=
    AlgebraicGroup.exists_closed_projectiveOrbit_of_isBorelOverAlgClosed H hsm I_B hB
  let Z := Set.range (Comodule.projectiveOrbitMap (R := K) (H := H.obj) v₀ hv₀)
  let lM : H.obj →ₐc[K] MonoidAlgebra K (Multiplicative ℤ) :=
    (MonoidAlgebra.mapDomainBialgHom K ψ).comp π
  let _ : Comodule K (MonoidAlgebra K (Multiplicative ℤ)) M := Comodule.Corestrict lM.toCoalgHom
  let Mwt : ℤ → Submodule K M := fun k ↦
    Comodule.weightSpace K (Multiplicative ℤ) M (Multiplicative.ofAdd k)
  obtain ⟨S_all, comp, hcomp_mem, hsum_comp, hlam_act, hdisj, hmem_of_scal, hmem_of_zpow⟩ :=
    cocharacter_weight_decomposition H π ψ M
  have hlam_mem_B : ∀ u : Kˣ, lamPt u ∈
      CommHopfAlgCat.quotientPointsSubgroup H.obj I_B (CommAlgCat.of K K) := fun u ↦ by
    refine CommHopfAlgCat.quotientPointsSubgroup_antitone H.obj (CommAlgCat.of K K) hBT ?_
    rw [BialgHom.pointsHom_cocharacter, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro a ha; rw [HopfIdeal.mem_kerOfSurjective] at ha
    rw [BialgHom.mapDomain_apply]
    change ((DiagonalizableGroup.cocharPoints ψ) _).ofConv (π a) = 0; rw [ha, map_zero]
  have hne_of_uni : ∀ {m : M}, Module.IsUnimodular K m → m ≠ 0 := fun {m} hm h0 ↦ by
    obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hm; rw [h0, map_zero] at hφ; exact zero_ne_one hφ
  have huni_of_ne : ∀ {m : M}, m ≠ 0 → Module.IsUnimodular K m := fun {m} hm ↦ by
    let bM := Module.Basis.ofVectorSpace K M
    obtain ⟨i, hi⟩ : ∃ i, bM.repr m i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hm (bM.repr.injective (by rw [map_zero]; exact Finsupp.ext hall))
    exact Module.isUnimodular_of_apply_eq_one (f := (bM.repr m i)⁻¹ • bM.coord i)
      (by simp [inv_mul_cancel₀ hi])
  obtain ⟨k₀, hv₀_wt⟩ : ∃ k₀ : ℤ, v₀ ∈ Mwt k₀ := by
    refine hmem_of_scal (fun u ↦ ?_) (hne_of_uni hv₀)
    have hspan := (Comodule.projectiveOrbitMap_kernelPoint_eq_one_iff v₀ hv₀ (lamPt u)).mp
      ((hStab (lamPt u)).mp (hlam_mem_B u))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self v₀))
    exact ⟨c, hc.symm⟩
  obtain ⟨hBsm, hBgc, hBsolv⟩ := (HopfIdeal.isBorelCandidate_iff K H I_B).mp
    ((HopfIdeal.isBorelOverAlgClosed_iff K H I_B).mp hB).2.prop
  let B := H.quotient I_B
  have : Algebra.Smooth K B.obj := (smoothCommHopfAlgProperty_iff B.obj).mp hBsm
  have : ConnectedSpace (PrimeSpectrum B.obj) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K B.obj).mp hBgc
  have : Group.IsSolvable (WithConv (B.obj →ₐ[K] K)) :=
    isSolvable_of_geometricallySolvable B.obj hBsolv
  let qB := Bialgebra.Quotient.mkBialgHom (R := K) I_B.toIdeal
  have hfixed_in_k₀ : ∀ y ∈ Z, y ∈ closedPoints _ →
      (∀ t : WithConv (MonoidAlgebra K X →ₐ[K] K),
        (Comodule.projectivePointTranslation (π.mapDomain t)).hom y = y) →
      ∀ φ : Module.Dual K M, (∀ w ∈ Mwt k₀, φ w = 0) →
        SymmetricAlgebra.ι K (Module.Dual K M) φ ∈ y.asHomogeneousIdeal := by
    intro y hyZ hyCl hyFix φ hφ
    have hyMem : y ∈ Set.range (fun g : WithConv (H.obj →ₐ[K] K) ↦
        Comodule.projectiveOrbitMap v₀ hv₀ g.ofConv.kernelPoint) := by
      rw [Comodule.range_projectiveOrbitMap_kernelPoint_eq_range_inter_closedPoints]
      exact ⟨hyZ, hyCl⟩
    obtain ⟨g, rfl⟩ := hyMem
    have hT_tor := ((HopfIdeal.isMaximalTorus_iff K H.obj I_T).mp hT_max).1
    have hIB_le_conj : I_B ≤ I_T.conjugate g⁻¹ := by
      have hconj_tor := (torusCommHopfAlgProperty K).prop_of_iso
        (I_T.quotientConjugationIso _ g⁻¹ rfl).symm hT_tor
      have : Algebra.Smooth K (H.quotient (I_T.conjugate g⁻¹)).obj :=
        (smoothCommHopfAlgProperty_iff _).mp (hconj_tor.smooth K _)
      have : IsReduced (H.quotient (I_T.conjugate g⁻¹)).obj := TauCeti.isReduced_of_smooth K _
      refine HopfIdeal.le_of_quotientPointsSubgroup_le (k := K) (K := K) fun s hs ↦ ?_
      have hs' : g * s * g⁻¹ ∈
          CommHopfAlgCat.quotientPointsSubgroup H.obj I_T (CommAlgCat.of K K) :=
        (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff (H := H.obj) I_T g⁻¹ (g * s * g⁻¹)).mp
          (by rwa [show g⁻¹ * (g * s * g⁻¹) * g⁻¹⁻¹ = s by group])
      obtain ⟨tT, htT⟩ := exists_mapDomain_eq_of_mem_kerOfSurjective H π hπ hs'
      have hfix := congrArg (Comodule.projectivePointTranslation g⁻¹).hom (hyFix tT)
      rw [htT, Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint,
        Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint,
        Comodule.projectivePointTranslation_projectiveOrbitMap_kernelPoint] at hfix
      rw [show g⁻¹ * (g * s * g⁻¹ * g) = s by group, inv_mul_cancel] at hfix
      exact (hStab s).mpr hfix
    obtain ⟨b, hb⟩ := exists_conjugate_eq_of_isMaximalTorus_of_isSolvable B
      (isMaximalTorus_map_of_le H hT_max hBT)
      (isMaximalTorus_map_of_le H (isMaximalTorus_conjugate H hT_max g⁻¹) hIB_le_conj)
    let bH : WithConv (H.obj →ₐ[K] K) := qB.mapDomain b
    have hbH_mem : bH ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I_B (CommAlgCat.of K K) := by
      rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]; intro a ha
      dsimp only [bH]; rw [BialgHom.mapDomain_apply]
      change b.ofConv (Ideal.Quotient.mk I_B.toIdeal a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show a ∈ I_B.toIdeal from ha), map_zero]
    have hconj_eq : I_T.conjugate (bH * g⁻¹) = I_T :=
      conjugate_eq_of_map_conjugate_eq H hT_tor g hBT hIB_le_conj b hb
    let n : WithConv (H.obj →ₐ[K] K) := g * bH⁻¹
    have hn_norm : n ∈ π.normalizerPoints hπ := by
      rw [BialgHom.mem_normalizerPoints]
      have := congrArg (fun J : HopfIdeal K H.obj ↦ J.conjugate n) hconj_eq
      rw [show bH * g⁻¹ = n⁻¹ by simp [n], HopfIdeal.conjugate_conjugate_inv] at this
      exact this.symm
    have hnv₀_wt : (Comodule.basePointsRepresentation M n) v₀ ∈ Mwt k₀ := hmem_of_zpow fun u ↦ by
      have hmul : lamPt u * n = n * lamPt u := by
        calc lamPt u * n = (n * lamPt u * n⁻¹) * n := by rw [hlam_comm_norm ⟨n, hn_norm⟩ u]
          _ = n * lamPt u := by group
      have h1 : (Comodule.basePointsRepresentation M (lamPt u))
          ((Comodule.basePointsRepresentation M n) v₀) =
          (Comodule.basePointsRepresentation M (lamPt u * n)) v₀ := by
        rw [map_mul (Comodule.basePointsRepresentation M) (lamPt u) n, mul_apply_eq_comp]
      rw [h1, hmul, map_mul (Comodule.basePointsRepresentation M) n (lamPt u), mul_apply_eq_comp,
        hlam_act u k₀ hv₀_wt, map_smul]
    rw [Comodule.ι_mem_projectiveOrbitMap_kernelPoint_iff]
    have hbH_span := (Comodule.projectiveOrbitMap_kernelPoint_eq_one_iff v₀ hv₀ bH).mp
      ((hStab bH).mp hbH_mem)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hbH_span ▸ Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self v₀))
    rw [show g = n * bH by simp [n], map_mul, mul_apply_eq_comp]
    rw [← hc, map_smul, map_smul, hφ _ hnv₀_wt, smul_zero]
  have hconj_in_B : ∀ (g : WithConv (H.obj →ₐ[K] K)) (u : Kˣ),
      g * lamPt u * g⁻¹ ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I_B (CommAlgCat.of K K) := by
    intro g u
    let v := (Comodule.basePointsRepresentation M g⁻¹) v₀
    let S := S_all.filter (fun k ↦ comp k v ≠ 0)
    have hv_ne : v ≠ 0 := fun h0 ↦ (hne_of_uni hv₀) (by
      simpa [v, ← mul_apply_eq_comp, ← map_mul] using
        congrArg (Comodule.basePointsRepresentation M g) h0)
    have hS_ne : S.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hv_ne
      rw [← hsum_comp v]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      by_contra hne; exact Finset.notMem_empty k (hemp ▸ Finset.mem_filter.mpr ⟨hk, hne⟩)
    have hv_sum : v = ∑ k ∈ S, comp k v := by
      conv_lhs => rw [← hsum_comp v]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_).symm
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hk, hne⟩)
    have hk_eq_k₀ : ∀ (k : ℤ), k ∈ S →
        (∃ (hvk : Module.IsUnimodular K (comp k v)),
          Comodule.projectiveOrbitMap (comp k v) hvk (Bialgebra.counitAlgHom K H.obj).kernelPoint ∈
            Z) → k = k₀ := by
      intro k hk ⟨hvk, hmemZ⟩
      let J_k : Set (SymmetricAlgebra K (Module.Dual K M)) :=
        {s | ∃ φ : Module.Dual K M, (∀ w ∈ Mwt k, φ w = 0) ∧ s = SymmetricAlgebra.ι K _ φ}
      let Z_k := Z ∩ ProjectiveSpectrum.zeroLocus _ J_k
      have hZk_closed : IsClosed Z_k := hZ_closed.inter (ProjectiveSpectrum.isClosed_zeroLocus _ _)
      have hZk_ne : Z_k.Nonempty := ⟨_, hmemZ, by
        rintro _ ⟨φ, hφ, rfl⟩
        change SymmetricAlgebra.ι K (Module.Dual K M) φ ∈
          (Comodule.projectiveOrbitMap (comp k v) hvk
            (1 : WithConv (H.obj →ₐ[K] K)).ofConv.kernelPoint).asHomogeneousIdeal
        rw [Comodule.ι_mem_projectiveOrbitMap_kernelPoint_iff, map_one]
        exact hφ (comp k v) (hcomp_mem k v)⟩
      let _ : Comodule K (MonoidAlgebra K X) M := Comodule.Corestrict π.toCoalgHom
      have : IsDomain (MonoidAlgebra K X) := isDomain_splitTorus r
      have : Algebra.FiniteType K (MonoidAlgebra K X) :=
        (DiagonalizableGroup.coordinateRing K X).property
      have : Group.IsSolvable (WithConv (MonoidAlgebra K X →ₐ[K] K)) :=
        Group.isSolvable_of_comm mul_comm
      have hrep_eq : ∀ t : WithConv (MonoidAlgebra K X →ₐ[K] K),
          Comodule.basePointsRepresentation (H := MonoidAlgebra K X) M t =
            Comodule.basePointsRepresentation (H := H.obj) M (π.mapDomain t) := fun t ↦ by
        ext m
        rw [Comodule.basePointsRepresentation_apply, Comodule.basePointsRepresentation_apply,
          BialgHom.mapDomain_apply, Comodule.endOfPoint_tmul,
          DiagonalizableGroup.endOfPoint_tmul_comp]
        rfl
      have htrans : ∀ t : WithConv (MonoidAlgebra K X →ₐ[K] K),
          (Comodule.projectivePointTranslation (H := MonoidAlgebra K X) (M := M) t).hom =
            (Comodule.projectivePointTranslation (H := H.obj) (M := M) (π.mapDomain t)).hom :=
        fun t ↦ by
        rw [Comodule.projectivePointTranslation_hom (H := MonoidAlgebra K X) (M := M),
          Comodule.projectivePointTranslation_hom (H := H.obj) (M := M)]
        congr 1; exact congrArg (fun ρ ↦ SymmetricAlgebra.gradedMap K (LinearMap.dualMap ρ))
          (hrep_eq t)
      have hT_pres_Mwt : ∀ (t : WithConv (MonoidAlgebra K X →ₐ[K] K)) {w : M},
          w ∈ Mwt k →
            (Comodule.basePointsRepresentation (H := H.obj) M (π.mapDomain t)) w ∈ Mwt k :=
        fun t w hw ↦ hmem_of_zpow fun u' ↦ by
          have hcomm : lamPt u' * π.mapDomain t = π.mapDomain t * lamPt u' := by
            rw [BialgHom.pointsHom_cocharacter, ← map_mul, ← map_mul, mul_comm]
          have h1 : (Comodule.basePointsRepresentation M (lamPt u'))
              ((Comodule.basePointsRepresentation M (π.mapDomain t)) w) =
              (Comodule.basePointsRepresentation M (lamPt u' * π.mapDomain t)) w := by
            rw [map_mul, mul_apply_eq_comp]
          rw [h1, hcomm, map_mul, mul_apply_eq_comp, hlam_act u' k hw, map_smul]
      have hT_inv : ∀ t : WithConv (MonoidAlgebra K X →ₐ[K] K),
          Set.MapsTo (Comodule.projectivePointTranslation (H := MonoidAlgebra K X) t).hom Z_k Z_k :=
        by
        intro t y ⟨hyZ, hyLk⟩
        rw [htrans t]
        refine ⟨by
          change (Comodule.projectivePointTranslation (π.mapDomain t)).hom y ∈
            Set.range (Comodule.projectiveOrbitMap (R := K) (H := H.obj) v₀ hv₀)
          rw [← Comodule.image_projectivePointTranslation_range_projectiveOrbitMap
            (π.mapDomain t) v₀ hv₀]; exact ⟨y, hyZ, rfl⟩, ?_⟩
        rintro _ ⟨φ, hφ, rfl⟩; by_contra hnot
        have hpre := Comodule.projectivePointTranslation_preimage_basicOpen (H := H.obj) (M := M)
          (π.mapDomain t) (SymmetricAlgebra.ι K (Module.Dual K M) φ)
        have hy_open : y ∈ AlgebraicGeometry.Proj.basicOpen _ (SymmetricAlgebra.ι K
            (Module.Dual K M) (LinearMap.dualMap (Comodule.basePointsRepresentation M
              (π.mapDomain t)) φ)) := by
          rw [← SymmetricAlgebra.map_apply_ι]
          exact (Set.ext_iff.mp (congrArg SetLike.coe hpre) y).mp hnot
        exact hy_open (hyLk ⟨LinearMap.dualMap (Comodule.basePointsRepresentation M
          (π.mapDomain t)) φ, fun w hw ↦ hφ _ (hT_pres_Mwt t hw), rfl⟩)
      obtain ⟨y, ⟨hyZ, hyLk⟩, hyCl, hyFix⟩ :=
        Comodule.exists_fixed_mem_of_isClosed_of_isSolvable (k := K) (H := MonoidAlgebra K X)
          (M := M) hZk_closed hZk_ne hT_inv
      have hmem_k₀ := hfixed_in_k₀ y hyZ hyCl (fun t ↦ by rw [← htrans t]; exact hyFix t)
      obtain ⟨m, hm, rfl⟩ := (ProjectiveSpectrum.mem_closedPoints_iff_exists_projectiveOrbitMap_eq
        (H := H.obj) y).mp hyCl
      have hm_in : ∀ (W : Submodule K M),
          (∀ φ : Module.Dual K M, (∀ w ∈ W, φ w = 0) → φ m = 0) → m ∈ W := fun W hW ↦ by
        by_contra hnot
        let bW := Module.Basis.ofVectorSpace K (M ⧸ W)
        have hq_ne : Submodule.mkQ W m ≠ 0 := by simpa [Submodule.Quotient.mk_eq_zero] using hnot
        obtain ⟨idx, hidx⟩ : ∃ idx, bW.repr (Submodule.mkQ W m) idx ≠ 0 := by
          by_contra hall'; push Not at hall'
          exact hq_ne (bW.repr.injective (by rw [map_zero]; exact Finsupp.ext hall'))
        exact hidx (hW (((Finsupp.lapply idx).comp bW.repr.toLinearMap).comp (Submodule.mkQ W))
          fun w hw ↦ by
            change ((Finsupp.lapply idx).comp bW.repr.toLinearMap) (Submodule.mkQ W w) = 0
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero])
      have hm_k : m ∈ Mwt k := hm_in (Mwt k) fun φ hφ ↦ by
        have hmem : SymmetricAlgebra.ι K (Module.Dual K M) φ ∈
            (Comodule.projectiveOrbitMap m hm
              (1 : WithConv (H.obj →ₐ[K] K)).ofConv.kernelPoint).asHomogeneousIdeal :=
          hyLk ⟨φ, hφ, rfl⟩
        rwa [Comodule.ι_mem_projectiveOrbitMap_kernelPoint_iff, map_one] at hmem
      have hm_k₀ : m ∈ Mwt k₀ := hm_in (Mwt k₀) fun φ hφ ↦ by
        have hmem : SymmetricAlgebra.ι K (Module.Dual K M) φ ∈
            (Comodule.projectiveOrbitMap m hm
              (1 : WithConv (H.obj →ₐ[K] K)).ofConv.kernelPoint).asHomogeneousIdeal :=
          hmem_k₀ φ hφ
        rwa [Comodule.ι_mem_projectiveOrbitMap_kernelPoint_iff, map_one] at hmem
      exact hdisj hm_k hm_k₀ (hne_of_uni hm)
    have hlimit_Z : ∀ (S' : Finset ℤ) (w : ℤ → M) (k_ext : ℤ),
        k_ext ∈ S' → (∀ j ∈ S', k_ext ≤ j) → w k_ext ≠ 0 →
        (∀ u' : Kˣ, ∃ g' : WithConv (H.obj →ₐ[K] K),
          ∑ j ∈ S', (u' : K) ^ j • w j = (Comodule.basePointsRepresentation M g') v₀) →
        ∃ hw : Module.IsUnimodular K (w k_ext),
          Comodule.projectiveOrbitMap (w k_ext) hw (Bialgebra.counitAlgHom K H.obj).kernelPoint ∈
            Z := by
      intro S' w k_ext hk_mem hk_le hw_ne hact_all
      have hw_uni : Module.IsUnimodular K (w k_ext) := huni_of_ne hw_ne
      refine ⟨hw_uni, ?_⟩
      obtain ⟨sSet, hsSet⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus _ Z).mp hZ_closed
      rw [hsSet]; intro s hs
      rw [← DirectSum.sum_support_decompose
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K M)) s]
      refine Ideal.sum_mem _ fun d _ ↦ ?_
      change (DirectSum.decompose
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K M))
          s d : SymmetricAlgebra K (Module.Dual K M)) ∈
        (Comodule.projectiveOrbitMap (w k_ext) hw_uni
          (1 : WithConv (H.obj →ₐ[K] K)).ofConv.kernelPoint).asHomogeneousIdeal
      rw [Comodule.mem_projectiveOrbitMap_kernelPoint_iff _ _ _ (SetLike.coe_mem _), map_one]
      refine eval_weight_sum_limit S' w k_ext hk_mem hk_le (SetLike.coe_mem _) fun u' ↦ ?_
      obtain ⟨g', hg'⟩ := hact_all u'
      rw [hg', ← Comodule.mem_projectiveOrbitMap_kernelPoint_iff v₀ hv₀ g' (SetLike.coe_mem _)]
      have hz : Comodule.projectiveOrbitMap v₀ hv₀ g'.ofConv.kernelPoint ∈ Z := ⟨_, rfl⟩
      rw [hsSet] at hz
      exact (Comodule.projectiveOrbitMap v₀ hv₀ _).asHomogeneousIdeal.isHomogeneous d (hz hs)
    have hmin_eq : S.min' hS_ne = k₀ := hk_eq_k₀ (S.min' hS_ne) (S.min'_mem hS_ne)
      (hlimit_Z S (fun k ↦ comp k v) (S.min' hS_ne) (S.min'_mem hS_ne) (fun k hk ↦ S.min'_le k hk)
        (Finset.mem_filter.mp (S.min'_mem hS_ne)).2 fun u' ↦ ⟨lamPt u' * g⁻¹, by
          rw [map_mul, mul_apply_eq_comp]
          change _ = (Comodule.basePointsRepresentation M (lamPt u')) v
          conv_rhs => rw [hv_sum, map_sum]
          exact Finset.sum_congr rfl fun k _ ↦ (hlam_act u' k (hcomp_mem k v)).symm⟩)
    have hmax_eq : S.max' hS_ne = k₀ := hk_eq_k₀ (S.max' hS_ne) (S.max'_mem hS_ne) (by
      have hlim := hlimit_Z (S.image Neg.neg) (fun k ↦ comp (-k) v) (-(S.max' hS_ne))
        (Finset.mem_image_of_mem _ (S.max'_mem hS_ne))
        (fun k hk ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk; exact neg_le_neg (S.le_max' j hj))
        (by simpa using (Finset.mem_filter.mp (S.max'_mem hS_ne)).2)
        (fun u' ↦ ⟨lamPt u'⁻¹ * g⁻¹, by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h), map_mul, mul_apply_eq_comp]
          change _ = (Comodule.basePointsRepresentation M (lamPt u'⁻¹)) v
          conv_rhs => rw [hv_sum, map_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [neg_neg, hlam_act u'⁻¹ k (hcomp_mem k v)]; simp [zpow_neg]⟩)
      simpa using hlim)
    have hv_in_k₀ : v ∈ Mwt k₀ := by
      rw [hv_sum]; refine Submodule.sum_mem _ fun k hk ↦ ?_
      have hk_eq : k = k₀ := le_antisymm (hmax_eq ▸ S.le_max' k hk) (hmin_eq ▸ S.min'_le k hk)
      rw [hk_eq]; exact hcomp_mem k₀ v
    refine (hStab (g * lamPt u * g⁻¹)).mpr ?_
    rw [Comodule.projectiveOrbitMap_kernelPoint_eq_one_iff]
    have hact : (Comodule.basePointsRepresentation M (g * lamPt u * g⁻¹)) v₀ =
        (u : K) ^ k₀ • v₀ := by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
      change (Comodule.basePointsRepresentation M g)
        ((Comodule.basePointsRepresentation M (lamPt u)) v) = _
      rw [hlam_act u k₀ hv_in_k₀, map_smul, show (Comodule.basePointsRepresentation M g) v = v₀ by
        simp [v, ← mul_apply_eq_comp, ← map_mul]]
    rw [Submodule.map_span_singleton, hact]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (zpow_ne_zero k₀ u.ne_zero)) v₀
  let S_grp : Subgroup (WithConv (H.obj →ₐ[K] K)) :=
    Subgroup.closure {h | ∃ (g : WithConv (H.obj →ₐ[K] K)) (u : Kˣ), h = g * lamPt u * g⁻¹}
  have hS_le_B : S_grp ≤ CommHopfAlgCat.quotientPointsSubgroup H.obj I_B (CommAlgCat.of K K) :=
    (Subgroup.closure_le _).mpr (by rintro _ ⟨g, u, rfl⟩; exact hconj_in_B g u)
  have hS_conj : ∀ (g : WithConv (H.obj →ₐ[K] K)) {s}, s ∈ S_grp → g * s * g⁻¹ ∈ S_grp := by
    intro g s hs
    induction hs using Subgroup.closure_induction with
    | mem _ h => obtain ⟨x, u, rfl⟩ := h; exact Subgroup.subset_closure ⟨g * x, u, by group⟩
    | one => simp
    | mul a b _ _ ha hb =>
      rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]
      exact S_grp.mul_mem ha hb
    | inv a _ ha =>
      rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]; exact S_grp.inv_mem ha
  let I_S : HopfIdeal K H.obj := HopfIdeal.vanishingIdeal S_grp
  have : IsReduced (H.obj ⧸ I_S.toIdeal) := HopfIdeal.isReduced_quotient_vanishingIdeal S_grp
  have hIS_norm : I_S.IsNormal := HopfIdeal.isNormal_of_forall_le_conjugate I_S fun g a ha ↦ by
    rw [HopfIdeal.mem_conjugate, HopfIdeal.mem_vanishingIdeal]
    rw [HopfIdeal.mem_vanishingIdeal] at ha
    intro s
    have h1 : (g * s.1 * g⁻¹).ofConv a = 0 := ha ⟨g * s.1 * g⁻¹, hS_conj g s.2⟩
    rwa [← HopfAlgebra.comp_pointConjugationAlgHom_self] at h1
  let I_S0 : HopfIdeal K H.obj := I_S.identityComponent
  have : Algebra.Smooth K (H.quotient I_S).obj :=
    (smoothCommHopfAlgProperty_iff _).mp
      (TauCeti.smoothCommHopfAlgProperty_of_isAlgClosed_of_isReduced K (H.quotient I_S).obj)
  have hIS0_sm : Algebra.Smooth K (H.quotient I_S0).obj :=
    HopfIdeal.smooth_identityComponent (H := H) I_S
  have hIB_le_IS0 : I_B ≤ I_S0 :=
    ((HopfIdeal.le_vanishingIdeal_iff (I := I_B) (S := S_grp)).mpr hS_le_B).trans
      (HopfIdeal.le_identityComponent (H := H) I_S)
  have hIS0_solv : geometricallySolvablePointsCommHopfAlgProperty K (H.quotient I_S0).obj := by
    rw [geometricallySolvablePointsCommHopfAlgProperty_iff]
    have : Group.IsSolvable (WithConv (B.obj →ₐ[K] AlgebraicClosure K)) :=
      (geometricallySolvablePointsCommHopfAlgProperty_iff K B.obj).mp hBsolv
    let pBS : B.obj →ₐc[K] (H.quotient I_S0).obj := Bialgebra.Quotient.liftBialgHom I_B.toIdeal
      (Bialgebra.Quotient.mkBialgHom (R := K) I_S0.toIdeal)
      (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hIB_le_IS0 ha))
    let φ : WithConv ((H.quotient I_S0).obj →ₐ[K] AlgebraicClosure K) →*
        WithConv (B.obj →ₐ[K] AlgebraicClosure K) :=
      { toFun := pBS.mapDomain, map_one' := map_one _, map_mul' := fun _ _ ↦ map_mul _ _ _ }
    refine isSolvable_of_injective_monoidHom φ fun g₁ g₂ heq ↦ ?_
    apply WithConv.ofConv_injective; ext u
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    have ha := congrArg (fun f : WithConv (B.obj →ₐ[K] AlgebraicClosure K) ↦
      f.ofConv (Ideal.Quotient.mk I_B.toIdeal a)) heq
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, BialgHom.mapDomain_apply, WithConv.ofConv_toConv,
      AlgHom.comp_apply, BialgHom.coe_toAlgHom] at ha
    have hmk : pBS (Ideal.Quotient.mk I_B.toIdeal a) = Ideal.Quotient.mk I_S0.toIdeal a :=
      Bialgebra.Quotient.liftBialgHom_mk I_B.toIdeal
        (Bialgebra.Quotient.mkBialgHom (R := K) I_S0.toIdeal) _ a
    simpa [hmk] using ha
  have hIS0_aug : I_S0 = HopfIdeal.augmentation K H.obj := hss_aug I_S0 hIS_norm.identityComponent
    (HopfIdeal.geometricallyConnected_identityComponent (H := H) I_S) hIS0_sm hIS0_solv
  have hIS_le_kerl : I_S ≤ HopfIdeal.ker l := fun a ha ↦ by
    rw [HopfIdeal.mem_ker]
    have : IsReduced (LaurentPolynomial K) := inferInstance
    have : Algebra.FiniteType K (LaurentPolynomial K) := by
      refine ⟨⟨{LaurentPolynomial.T 1, LaurentPolynomial.T (-1)}, eq_top_iff.mpr fun p _ ↦ ?_⟩⟩
      induction p using LaurentPolynomial.induction_on' with
      | C_mul_T n r =>
        refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) ?_
        rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
        · rw [show LaurentPolynomial.T (m : ℤ) = (LaurentPolynomial.T 1) ^ m by
            induction m with
            | zero => simp
            | succ k ih => rw [Nat.cast_succ, LaurentPolynomial.T_add, ih trivial, pow_succ]]
          exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _
        · rw [show LaurentPolynomial.T (-(m : ℤ)) = (LaurentPolynomial.T (-1)) ^ m by
            induction m with
            | zero => simp
            | succ k ih =>
              rw [Nat.cast_succ, neg_add, LaurentPolynomial.T_add, ih trivial, pow_succ]]
          exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _
      | add p q hp hq => exact Subalgebra.add_mem _ (hp trivial) (hq trivial)
    apply TauCeti.eq_of_forall_algHom_apply_eq (k := K) (K := K); intro f
    let u : Kˣ := TauCeti.laurentEvalEquiv.symm f
    have hf : lamPt u = WithConv.toConv (f.comp l.toAlgHom) := by
      change Cocharacter.pointsHom K l u = _
      rw [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply,
        TauCeti.laurentEval_laurentEvalEquiv_symm]
    rw [map_zero]
    have h1 := (HopfIdeal.mem_vanishingIdeal S_grp a).mp ha
      ⟨lamPt u, Subgroup.subset_closure ⟨1, u, by simp⟩⟩
    change (lamPt u).ofConv a = 0 at h1
    rw [hf] at h1; exact h1
  have hIS0_le_kerl : I_S0 ≤ HopfIdeal.ker l := by
    have hkerl_le : (HopfIdeal.ker l).toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom := fun a ha ↦
      (HopfIdeal.mem_ker l).mp ha
    have hkerl_inj : Function.Injective
        (Bialgebra.Quotient.liftBialgHom (HopfIdeal.ker l).toIdeal l hkerl_le) := fun u v huv ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
      rw [Ideal.Quotient.eq]
      have ha := Bialgebra.Quotient.liftBialgHom_mk (HopfIdeal.ker l).toIdeal l hkerl_le a
      have hb := Bialgebra.Quotient.liftBialgHom_mk (HopfIdeal.ker l).toIdeal l hkerl_le b
      rw [ha, hb] at huv
      exact (HopfIdeal.mem_ker l).mpr (by rw [map_sub, sub_eq_zero]; exact huv)
    have : IsDomain (H.quotient (HopfIdeal.ker l)).obj := hkerl_inj.isDomain _
    have : ConnectedSpace (PrimeSpectrum (H.quotient (HopfIdeal.ker l)).obj) := inferInstance
    exact HopfIdeal.identityComponent_le_of_le (H := H) hIS_le_kerl
      ((geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K _).mpr inferInstance)
  have hx_aug : x.1 - 1 ∈ HopfIdeal.augmentation K H.obj := by
    rw [HopfIdeal.mem_augmentation, map_sub, x.2.counit_eq_one, Bialgebra.counit_one, sub_self]
  rw [← hIS0_aug] at hx_aug
  exact hlx_ne ((HopfIdeal.mem_ker l).mp (hIS0_le_kerl hx_aug))

end NontrivialOnTorus

/-- **Triviality of algebraic characters of semisimple algebraic groups.** Every group-like element
of a semisimple finite-type commutative Hopf algebra over an arbitrary field `F` is equal to `1`. -/
theorem semisimple_groupLike_eq_one
    (F : Type u) [Field F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    (x : GroupLike F G.obj) : x = 1 := by
  let K := AlgebraicClosure F
  let H : FiniteTypeCommHopfAlgCat.{u, u} K := G.baseChange
  have : Algebra.Smooth F G.obj := hG.smooth
  have hsm : smoothCommHopfAlgProperty K H.obj :=
    (smoothCommHopfAlgProperty_iff H.obj).mpr
      (Algebra.Smooth.baseChange (R := F) (A := G.obj) (B := K))
  have hconn : ConnectedSpace (PrimeSpectrum H.obj) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K H.obj).mp
      (hG.geometricallyConnected.baseChange (K := K))
  let xK : GroupLike K H.obj :=
    ⟨(1 : K) ⊗ₜ[F] x.1, ⟨by
      change (TensorProduct.rid F K) ((LinearMap.lTensor K (Coalgebra.counit (R := F)))
        ((1 : K) ⊗ₜ[F] x.1)) = 1
      rw [LinearMap.lTensor_tmul, x.2.counit_eq_one, TensorProduct.rid_tmul, one_smul], by
      rw [TauCeti.Coalgebra.baseChange_comul_tmul K (1 : K) x.1, x.2.comul_eq_tmul_self]; rfl⟩⟩
  obtain ⟨r, π, hπ, I_B, hT_max, hB, hBC⟩ :=
    AlgebraicGroup.exists_isBorelOverAlgClosed_le_centralizer_identityComponent H hsm
  have hBT : I_B ≤ HopfIdeal.kerOfSurjective π hπ :=
    hBC.trans (centralizer_identityComponent_le_of_le_ker H π hπ
      ((HopfIdeal.isMaximalTorus_iff K H.obj _).mp hT_max).1 le_rfl)
  have hxK_eq : xK = 1 := by
    by_cases hxT : xK.1 - 1 ∈ HopfIdeal.kerOfSurjective π hπ
    · exact groupLike_eq_one_of_torus_trivial H hsm hconn π hπ hT_max hB hBC hBT xK hxT
    · exact (not_torus_nontrivial_of_semisimple H hsm hG.eq_augmentation π hπ hT_max hB hBT
        xK hxT).elim
  have htmul : (1 : K) ⊗ₜ[F] x.1 = (1 : K) ⊗ₜ[F] (1 : G.obj) := by
    have h1 : xK.1 = (1 : H.obj) := congrArg (fun g : GroupLike K H.obj ↦ g.1) hxK_eq
    change (1 : K) ⊗ₜ[F] x.1 = (1 : K ⊗[F] G.obj) at h1
    rwa [Algebra.TensorProduct.one_def] at h1
  let bK := Module.Basis.ofVectorSpace F K
  obtain ⟨idx, hidx⟩ : ∃ idx, bK.repr (1 : K) idx ≠ 0 := by
    by_contra hall; push Not at hall
    exact one_ne_zero (bK.repr.injective (by rw [map_zero]; exact Finsupp.ext hall))
  let proj : K ⊗[F] G.obj →ₗ[F] G.obj :=
    TensorProduct.lid F G.obj ∘ₗ
      LinearMap.rTensor G.obj ((Finsupp.lapply idx).comp bK.repr.toLinearMap)
  have hproj := congrArg proj htmul
  simp only [proj, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    Finsupp.lapply_apply, TensorProduct.lid_tmul] at hproj
  exact GroupLike.ext (smul_right_injective G.obj hidx hproj)

/-- Non-vacuity witness: `SL₂` over any field satisfies `semisimpleCommHopfAlgProperty`, so every
group-like element of its coordinate Hopf algebra is `1`. -/
private example (F : Type u) [Field F]
    (x : GroupLike F (SpecialLinear.finiteTypeCoordinateHopfAlgebra F 2).obj) : x = 1 :=
  semisimple_groupLike_eq_one F (SpecialLinear.finiteTypeCoordinateHopfAlgebra F 2)
    (SpecialLinear.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra F 2) x

end PaperLib.RepresentationTheory.SemisimpleLocal
