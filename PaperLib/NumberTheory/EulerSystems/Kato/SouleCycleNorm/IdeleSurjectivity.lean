/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.IdeleVanishing
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.GaloisModule
public import TauCeti.NumberTheory.ClassFieldTheory.Global.RelativeBrauerLocalization
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive

import PaperLib.NumberTheory.GaloisCohomology.BrauerTorsionSequence
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ClassFieldTheory.ClassField
import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Splitting
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Colimit
import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.CoeffMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-!
# Single-Place `S`-Idele Surjectivity and `H³(W, Q0SUnits)` Torsion Vanishing
-/

public section

noncomputable section

open PaperLib

open CategoryTheory Function IntermediateField IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
open NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology ValuativeRel
open PaperLib.Iwasawa.TateChernBijection
open scoped AdeleGaloisAction AdicCompletionExtension NumberField TensorProduct Topology

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Cyclotomic Root Witnesses in Finite Layers over `W` -/

section CyclotomicRootWitness

/-- Every open normal subgroup `U₀` of `W` refines to `U ≤ U₀` whose top field `q0TopField p N W U`
contains a primitive `(p ^ r)`-th root of unity. -/
theorem exists_openNormalSubgroup_le_isPrimitiveRoot (p N : ℕ) [hp : Fact p.Prime]
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U₀ : OpenNormalSubgroup W.toSubgroup) (r : ℕ) :
    ∃ (U : OpenNormalSubgroup W.toSubgroup) (_ : U ≤ U₀) (ζ : q0TopField p N W U),
      IsPrimitiveRoot ζ (p ^ r) := by
  have _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) (p ^ r)
  let ι := IsScalarTower.toAlgHom ℚ (SeparableClosure ℚ) (AlgebraicClosure ℚ)
  have hζ_memM : ι ζ₀ ∈ sRamifiedMaximalField ℚ (ratModularRamifiedSet p N) :=
    rootOfUnity_mem_sRamifiedMaximalField (sPrimesAboveSet_le_ratModularRamifiedSet p N) r
      (by rw [← map_pow, hζ₀.pow_eq_one, map_one])
  let M := FiniteGaloisIntermediateField.adjoin ℚ {ζ₀}
  have hkerM : sepSRamifiedKer p N ≤ M.toIntermediateField.fixingSubgroup := by
    have hker_adj : sepSRamifiedKer p N ≤ (adjoin ℚ {ζ₀}).fixingSubgroup := by
      rw [ker_le_fixingSubgroup_iff_map_le, IntermediateField.adjoin_map, Set.image_singleton,
        adjoin_le_iff, Set.singleton_subset_iff]
      exact hζ_memM
    change sepSRamifiedKer p N ≤ (normalClosure ℚ (adjoin ℚ {ζ₀}) _).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_normalClosure]
    exact Subgroup.normal_le_normalCore.mpr hker_adj
  have hN_norm : M.toIntermediateField.fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois M.toIntermediateField).mpr inferInstance
  let N_Q0 : Subgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) :=
    M.toIntermediateField.fixingSubgroup.map (QuotientGroup.mk' (sepSRamifiedKer p N))
  have hN_Q0_norm : N_Q0.Normal := Subgroup.Normal.map hN_norm _ QuotientGroup.mk_surjective
  have hN_Q0_pre : QuotientGroup.mk' (sepSRamifiedKer p N) ⁻¹'
      (N_Q0 : Set (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) =
      (M.toIntermediateField.fixingSubgroup : Set (TauCeti.AbsoluteGaloisGroup ℚ)) := by
    ext g
    simp only [Set.mem_preimage, SetLike.mem_coe, N_Q0, Subgroup.mem_map]
    refine ⟨fun ⟨h, hh, hgh⟩ ↦ ?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
    have hinv : h⁻¹ * g ∈ sepSRamifiedKer p N := QuotientGroup.eq.mp hgh
    have hmul := M.toIntermediateField.fixingSubgroup.mul_mem hh (hkerM hinv)
    rwa [mul_inv_cancel_left] at hmul
  have hN_Q0_open : IsOpen (N_Q0 : Set (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) := by
    rw [← (QuotientGroup.isQuotientMap_mk (N := sepSRamifiedKer p N)).isOpen_preimage]
    change IsOpen (QuotientGroup.mk' (sepSRamifiedKer p N) ⁻¹'
      (N_Q0 : Set (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)))
    rw [hN_Q0_pre]
    exact M.toIntermediateField.fixingSubgroup_isOpen
  let U₁ : OpenNormalSubgroup W.toSubgroup :=
    { toSubgroup := N_Q0.subgroupOf W.toSubgroup
      isOpen' := hN_Q0_open.preimage continuous_subtype_val
      isNormal' := Subgroup.normal_subgroupOf }
  let U : OpenNormalSubgroup W.toSubgroup := U₀ ⊓ U₁
  have hζ_memTop : ζ₀ ∈ q0TopField p N W U := by
    rw [q0TopField_eq]
    intro ⟨g, hg⟩
    obtain ⟨w, hwU, hwg⟩ := (show QuotientGroup.mk' (sepSRamifiedKer p N) g ∈
        U.toSubgroup.map W.toSubgroup.subtype from hg)
    have hgW : QuotientGroup.mk g ∈ W.toSubgroup :=
      (show (w : TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N) =
        QuotientGroup.mk g from hwg) ▸ w.2
    have hgU : (⟨QuotientGroup.mk g, hgW⟩ : W.toSubgroup) ∈ U.toSubgroup := by
      have hw_eq : w = ⟨QuotientGroup.mk g, hgW⟩ := Subtype.ext hwg
      rwa [← hw_eq]
    have hgN : QuotientGroup.mk' (sepSRamifiedKer p N) g ∈ N_Q0 :=
      Subgroup.mem_subgroupOf.mp ((inf_le_right : U.toSubgroup ≤ U₁.toSubgroup) hgU)
    have hgM : g ∈ M.toIntermediateField.fixingSubgroup := by
      change g ∈ (M.toIntermediateField.fixingSubgroup : Set _)
      rw [← hN_Q0_pre]
      exact hgN
    exact hgM ⟨ζ₀, FiniteGaloisIntermediateField.subset_adjoin ℚ _ rfl⟩
  refine ⟨U, inf_le_left, ⟨ζ₀, hζ_memTop⟩, ?_⟩
  exact hζ₀.of_map_of_injective (q0TopField p N W U).val.injective

/-- Over any number-field extension `E / F` containing a primitive `(p ^ r)`-th root of unity,
every place `v` of `F` admits a place `w` of `E` above `v` whose local completion degree inherits
any `(p ^ k)`-divisibility holding across all `(p ^ r)`-cyclotomic extensions of `F`. -/
theorem exists_liesOver_dvd_finrank_adicCompletion {F E : Type}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {p r k : ℕ} [hp : Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ (p ^ r))
    (v : HeightOneSpectrum (𝓞 F))
    (hcyc : ∀ (C : Type) [Field C] [NumberField C] [Algebra F C]
      [IsCyclotomicExtension {p ^ r} F C]
      (wC : HeightOneSpectrum (𝓞 C)) [wC.asIdeal.LiesOver v.asIdeal],
      p ^ k ∣ Module.finrank (v.adicCompletion F) (wC.adicCompletion C)) :
    ∃ (w : HeightOneSpectrum (𝓞 E)) (_ : w.asIdeal.LiesOver v.asIdeal),
      p ^ k ∣ Module.finrank (v.adicCompletion F) (w.adicCompletion E) := by
  have _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  let C : IntermediateField F E := adjoin F {b : E | b ^ (p ^ r) = 1}
  have _ : NumberField C := NumberField.of_intermediateField C
  have _ : IsCyclotomicExtension {p ^ r} F C := hζ.isCyclotomicExtension_adjoin_nth_roots
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 E) v
  let _ : Algebra (𝓞 F) (𝓞 C) := (RingOfIntegers.mapRingHom (algebraMap F C)).toAlgebra
  let _ : Algebra (𝓞 C) (𝓞 E) := (RingOfIntegers.mapRingHom (algebraMap C E)).toAlgebra
  have _ : IsScalarTower (𝓞 F) (𝓞 C) (𝓞 E) := IsScalarTower.of_algebraMap_eq fun x ↦
    Subtype.ext (IsScalarTower.algebraMap_apply F C E (x : F))
  let wC : HeightOneSpectrum (𝓞 C) := w.under (𝓞 C)
  have hwC_under : wC.under (𝓞 F) = v := by
    refine HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
    have h1 : x ∈ (wC.under (𝓞 F)).asIdeal ↔
        algebraMap (𝓞 C) (𝓞 E) (algebraMap (𝓞 F) (𝓞 C) x) ∈ w.asIdeal := Iff.rfl
    have h2 : x ∈ v.asIdeal ↔ algebraMap (𝓞 F) (𝓞 E) x ∈ w.asIdeal := by
      rw [← hw]
      rfl
    rw [h1, h2, IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 C) (𝓞 E)]
  have _ : wC.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hwC_under.symm⟩
  have hw_over : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
  have _ : w.asIdeal.LiesOver wC.asIdeal := ⟨rfl⟩
  have _ : Finite (𝓞 C ⧸ wC.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient wC.ne_bot
  have _ : Finite (𝓞 E ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have hdvdC : p ^ k ∣ Module.finrank (v.adicCompletion F) (wC.adicCompletion C) := hcyc C wC
  rw [HeightOneSpectrum.finrank_adicCompletion] at hdvdC
  refine ⟨w, hw_over, ?_⟩
  rw [HeightOneSpectrum.finrank_adicCompletion, Ideal.ramificationIdx_tower wC.asIdeal w.asIdeal,
    Ideal.inertiaDeg_tower wC.asIdeal w.asIdeal]
  exact hdvdC.trans ⟨w.asIdeal.ramificationIdx (𝓞 C) * w.asIdeal.inertiaDeg (𝓞 C), by ring⟩

/-- Every open normal subgroup `U₁` of `W` refines to `U ≤ U₁` admitting a place `w₀` of
`q0TopField p N W U` above `v₀` whose local degree over `q0FixedField p N W` is divisible by
`p ^ k`. -/
theorem exists_openNormalSubgroup_le_dvd_finrank_adicCompletion (p N : ℕ) [hp : Fact p.Prime]
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U₁ : OpenNormalSubgroup W.toSubgroup) (k : ℕ)
    (v₀ : HeightOneSpectrum (𝓞 (q0FixedField p N W))) :
    ∃ (U : OpenNormalSubgroup W.toSubgroup) (_ : U ≤ U₁)
      (w₀ : HeightOneSpectrum (𝓞 (q0TopField p N W U))) (_ : w₀.asIdeal.LiesOver v₀.asIdeal),
      p ^ k ∣ Module.finrank (v₀.adicCompletion (q0FixedField p N W))
        (w₀.adicCompletion (q0TopField p N W U)) := by
  obtain ⟨r, hr⟩ :=
    (IsCyclotomicExtension.eventually_pow_dvd_finrank_adicCompletion.{0} hp.out k v₀).exists
  obtain ⟨U, hUU₁, _, hζ⟩ := exists_openNormalSubgroup_le_isPrimitiveRoot p N W U₁ r
  obtain ⟨w₀, hw₀, hdvd⟩ := exists_liesOver_dvd_finrank_adicCompletion hζ v₀ hr
  exact ⟨U, hUU₁, w₀, hw₀, hdvd⟩

end CyclotomicRootWitness

/-! ### 2. Single-Place Idele-Class Surjectivity and Vanishing of `(H³(W, Q0SUnits))[p^∞]` -/

section SinglePlaceSurjectivity

private theorem eq_zero_of_coprime_nsmul_of_pow_nsmul {A : Type*} [AddCommGroup A]
    {m p k : ℕ} (hcop : m.Coprime p) {x : A} (hm : m • x = 0) (hpk : p ^ k • x = 0) :
    x = 0 := by
  have hgcd : Nat.gcd m (p ^ k) = 1 := (hcop.pow_right k).gcd_eq_one
  have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m (p ^ k) + (p ^ k : ℕ) * Nat.gcdB m (p ^ k) := by
    rw [← Nat.cast_one, ← hgcd]
    exact Nat.gcd_eq_gcd_ab m (p ^ k)
  calc x = (1 : ℤ) • x := (one_zsmul x).symm
    _ = ((m : ℤ) * Nat.gcdA m (p ^ k) + (p ^ k : ℕ) * Nat.gcdB m (p ^ k)) • x := by rw [← hbez]
    _ = 0 := by
      rw [add_zsmul, mul_comm (m : ℤ), mul_comm ((p ^ k : ℕ) : ℤ), mul_zsmul, mul_zsmul,
        natCast_zsmul, natCast_zsmul, hm, hpk, zsmul_zero, zsmul_zero, add_zero]

private theorem eq_zero_of_primaryComponent_eq_bot {A : Type} [AddCommGroup A] {p : ℕ}
    (h : AddCommGroup.primaryComponent A p = ⊥) {z : A} (hz : p • z = 0) :
    z = 0 := by
  have hmem : z ∈ AddCommGroup.primaryComponent A p := ⟨1, by rwa [pow_one]⟩
  rwa [h, AddSubgroup.mem_bot] at hmem

private theorem finite_and_natCard_torsionBy_le_of_injective_addCircle
    {A : Type} [AddCommGroup A] (f : A →+ AddCircle (1 : ℚ)) (hf : Function.Injective f)
    (n : ℕ) [NeZero n] :
    Finite (AddSubgroup.torsionBy A n) ∧ Nat.card (AddSubgroup.torsionBy A n) ≤ n := by
  let fn : AddSubgroup.torsionBy A n →+ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n :=
    { toFun := fun x ↦ ⟨f x.1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1) }
  have hfn : Function.Injective fn := fun x y h ↦
    Subtype.ext (hf (congrArg Subtype.val h))
  let eZ := GaloisCohomology.BrauerTorsion.addCircleTorsionEquivZMod n
  have _ : Finite (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n) :=
    Finite.of_equiv (ZMod n) eZ.toEquiv
  have hfin : Finite (AddSubgroup.torsionBy A n) := Finite.of_injective fn hfn
  have hcard_cod : Nat.card (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n) = n := by
    rw [← Nat.card_congr eZ.toEquiv, Nat.card_zmod]
  have hle := Nat.card_le_card_of_injective (⇑fn) hfn
  rw [hcard_cod] at hle
  exact ⟨hfin, hle⟩

private theorem natCard_torsionBy_eq_of_range_addCircle
    {A : Type} [AddCommGroup A] (f : A →+ AddCircle (1 : ℚ)) (hf : Function.Injective f)
    {d n : ℕ} [NeZero n]
    (hrange : Set.range f = (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) d : Set _))
    (hdvd : n ∣ d) :
    Nat.card (AddSubgroup.torsionBy A n) = n := by
  obtain ⟨q, hq⟩ := hdvd
  let fn : AddSubgroup.torsionBy A n →+ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n :=
    { toFun := fun x ↦ ⟨f x.1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1) }
  have hbij : Function.Bijective fn := by
    refine ⟨fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h)), fun r ↦ ?_⟩
    have hrd : r.1 ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) d := by
      rw [AddSubgroup.torsionBy.nsmul_iff, hq, mul_comm n q, mul_nsmul',
        AddSubgroup.torsionBy.nsmul_iff.mp r.2, smul_zero]
    have hmem : r.1 ∈ Set.range f := by
      rw [hrange]
      exact hrd
    obtain ⟨a, ha⟩ := hmem
    have han : n • a = 0 := hf <| by
      rw [map_nsmul, ha, AddSubgroup.torsionBy.nsmul_iff.mp r.2, map_zero]
    exact ⟨⟨a, AddSubgroup.torsionBy.nsmul_iff.mpr han⟩, Subtype.ext ha⟩
  let eZ := GaloisCohomology.BrauerTorsion.addCircleTorsionEquivZMod n
  rw [Nat.card_congr (AddEquiv.ofBijective fn hbij).toEquiv,
    ← Nat.card_congr eZ.toEquiv, Nat.card_zmod]

private theorem sIdelesToIdeleClass_eq {K L : Type}
    [Field K] [Field L] [NumberField L] [Algebra K L]
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    sIdelesToIdeleClass (K := K) L S =
      sIdelesToIdeles (K := K) L S ≫ idelesToIdeleClass K L := by
  ext (x : Additive (GlobalNumberFields.sIdeles (K := K) L S))
  exact (sIdelesToIdeleClass_hom_apply (K := K) L S x).trans
    ((congrArg (idelesToIdeleClass K L).hom (sIdelesToIdeles_hom_apply (K := K) L S x)).trans
      (idelesToIdeleClass_hom_apply (K := K) L _)).symm

private theorem isoGroupCohomology_inv_map_hom {G : Type} [Group G] [Fintype G] {X Y : Rep ℤ G}
    (f : X ⟶ Y) (n : ℕ) [NeZero n] (q : tateCohomology X n) :
    ((_root_.TateCohomology.isoGroupCohomology (R := ℤ) (G := G) n).inv.app Y).hom
      ((groupCohomology.map (A := X) (B := Y) (MonoidHom.id G) f n).hom
        (((_root_.TateCohomology.isoGroupCohomology (R := ℤ) (G := G) n).hom.app X).hom q)) =
      ((tateCohomologyFunctor (R := ℤ) (G := G) (n : ℤ)).map f).hom q := by
  let e := _root_.TateCohomology.isoGroupCohomology (R := ℤ) (G := G) n
  rw [← groupCohomology.functor_map]
  have hnat := ConcreteCategory.congr_hom (e.inv.naturality f) ((e.hom.app X).hom q)
  simp only [ConcreteCategory.comp_apply] at hnat
  have hcancel : (e.inv.app X).hom ((e.hom.app X).hom q) = q :=
    (e.app X).hom_inv_id_apply q
  exact hnat.trans (congrArg ((tateCohomologyFunctor (R := ℤ) (G := G) (n : ℤ)).map f).hom hcancel)

private def singlePlaceTuple {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (v₀ : HeightOneSpectrum (𝓞 K))
    (b : tateCohomology (semilocalUnitsRep L v₀) 2) :
    ∀ i : S ⊕ {v' : HeightOneSpectrum (𝓞 K) // v' ∉ S},
      tateCohomology (Sum.elim (fun v : S ↦ semilocalUnitsRep L v.1)
        (fun v : {v' // v' ∉ S} ↦ semilocalIntegralUnitsRep L v.1) i) 2 :=
  Sum.rec
    (fun v : S ↦
      if hv : v.1 = v₀ then (hv.symm ▸ b : tateCohomology (semilocalUnitsRep L v.1) 2) else 0)
    (fun _ ↦ 0)

private theorem singlePlaceTuple_inl {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (v₀ : HeightOneSpectrum (𝓞 K))
    (b : tateCohomology (semilocalUnitsRep L v₀) 2) (v : S) :
    singlePlaceTuple S v₀ b (Sum.inl v) =
      if hv : v.1 = v₀ then (hv.symm ▸ b : tateCohomology (semilocalUnitsRep L v.1) 2) else 0 :=
  (rfl)

private def singlePlaceTateToSIdeles {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (v₀ : HeightOneSpectrum (𝓞 K)) :
    tateCohomology (semilocalUnitsRep L v₀) 2 →+
      tateCohomology (sIdelesRep (K := K) L S) 2 where
  toFun b :=
    ((tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[K] L) (2 : ℤ)).map
      (finiteSIdelesToSIdeles L S)).hom
      (((tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[K] L) (2 : ℤ)).map
        (finiteSIdelesPiIso L S).inv).hom
        ((TateCohomology.linearEquivPi
          (Sum.elim (fun v : S ↦ semilocalUnitsRep L v.1)
            (fun v : {v' // v' ∉ S} ↦ semilocalIntegralUnitsRep L v.1)) 2).symm
          (singlePlaceTuple S v₀ b)))
  map_zero' := by
    have h0 : singlePlaceTuple S v₀ (0 : tateCohomology (semilocalUnitsRep L v₀) 2) = 0 := by
      funext i
      rcases i with v | v
      · rw [singlePlaceTuple_inl]
        by_cases hv : v.1 = v₀
        · obtain ⟨v1, hvS⟩ := v
          dsimp at hv
          subst hv
          simp only [↓reduceDIte]
          rfl
        · simp only [hv, ↓reduceDIte]
          rfl
      · rfl
    rw [h0, map_zero, map_zero, map_zero]
  map_add' a b := by
    have hadd : singlePlaceTuple S v₀ (a + b) =
        singlePlaceTuple S v₀ a + singlePlaceTuple S v₀ b := by
      funext i
      rcases i with v | v
      · dsimp only [Pi.add_apply]
        rw [singlePlaceTuple_inl, singlePlaceTuple_inl, singlePlaceTuple_inl]
        by_cases hv : v.1 = v₀
        · obtain ⟨v1, hvS⟩ := v
          dsimp at hv
          subst hv
          simp only [↓reduceDIte]
          rfl
        · simp only [hv, ↓reduceDIte]
          exact (zero_add 0).symm
      · exact (zero_add 0).symm
    rw [hadd, map_add, map_add, map_add]

private theorem singlePlaceTateToSIdeles_semilocal {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {v₀ : HeightOneSpectrum (𝓞 K)} (hv₀ : v₀ ∈ S)
    (b : tateCohomology (semilocalUnitsRep L v₀) 2) (v : HeightOneSpectrum (𝓞 K)) :
    ((tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[K] L) (2 : ℤ)).map
      (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v)).hom
        (singlePlaceTateToSIdeles S v₀ b) =
      if hvv₀ : v = v₀ then (hvv₀.symm ▸ b : tateCohomology (semilocalUnitsRep L v) 2) else 0 := by
  let F := tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[K] L) (2 : ℤ)
  have hF {X Y Z : Rep ℤ (L ≃ₐ[K] L)} (f : X ⟶ Y) (g : Y ⟶ Z) (q : tateCohomology X 2) :
      (F.map g).hom ((F.map f).hom q) = (F.map (f ≫ g)).hom q := by
    rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  by_cases hv : v ∈ S
  · have hcomp : sIdelesToFiniteSIdeles L S ≫ (finiteSIdelesPiIso L S).hom ≫
        Rep.piProj _ (Sum.inl ⟨v, hv⟩) =
        sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v := by
      ext (u : Additive (GlobalNumberFields.sIdeles (K := K) L S))
      have h : (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v).hom u =
          Additive.ofMul (finiteIdeleSemilocalHom L v
            (IdeleGroup.toFiniteIdele (𝓞 L) L u.toMul.1)) :=
        (congrArg (idelesToSemilocalUnits L v).hom
          (sIdelesToIdeles_hom_apply (K := K) L S u)).trans
            (idelesToSemilocalUnits_hom_apply L v _)
      exact ((Rep.piProj_hom_apply _ _).trans <|
        (congrArg (fun q ↦ (finiteSIdelesPiIso L S).hom.hom q (Sum.inl ⟨v, hv⟩))
          (sIdelesToFiniteSIdeles_hom_apply L S u)).trans
            (finiteSIdelesPiIso_hom_apply_inl L S _ ⟨v, hv⟩)).trans h.symm
    have hlhs : (F.map (sIdelesToFiniteSIdeles L S ≫ (finiteSIdelesPiIso L S).hom ≫
        Rep.piProj _ (Sum.inl ⟨v, hv⟩))).hom (singlePlaceTateToSIdeles S v₀ b) =
        singlePlaceTuple S v₀ b (Sum.inl ⟨v, hv⟩) := by
      change (F.map _).hom ((F.map (finiteSIdelesToSIdeles L S)).hom _) = _
      rw [← hF, hF (finiteSIdelesToSIdeles L S) (sIdelesToFiniteSIdeles L S),
        finiteSIdelesToSIdeles_comp_sIdelesToFiniteSIdeles, F.map_id, ModuleCat.hom_id,
        LinearMap.id_apply, hF, Iso.inv_hom_id_assoc, ← TateCohomology.linearEquivPi_apply,
        LinearEquiv.apply_symm_apply]
    exact ((congrArg (fun φ ↦ (F.map φ).hom (singlePlaceTateToSIdeles S v₀ b)) hcomp).symm.trans
      hlhs).trans (singlePlaceTuple_inl S v₀ b ⟨v, hv⟩)
  · have hvv₀ : v ≠ v₀ := fun h ↦ hv (h ▸ hv₀)
    let v_out : {v' : HeightOneSpectrum (𝓞 K) // v' ∉ S} := ⟨v, hv⟩
    let f_inr : sIdelesRep (K := K) L S ⟶ semilocalIntegralUnitsRep L v :=
      sIdelesToFiniteSIdeles L S ≫ (finiteSIdelesPiIso L S).hom ≫ Rep.piProj _ (Sum.inr v_out)
    have hcomp : f_inr ≫ semilocalIntegralUnitsIncl L v =
        sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v := by
      ext (u : Additive (GlobalNumberFields.sIdeles (K := K) L S))
      have h1 : f_inr.hom u =
          Additive.ofMul (⟨finiteIdeleSemilocalHom L v
            (IdeleGroup.toFiniteIdele (𝓞 L) L u.toMul.1),
            mem_finiteSIdeles_iff.1 (toFiniteIdele_mem_finiteSIdeles_iff.2 u.toMul.2) v hv⟩ :
            semilocalIntegralUnits L v) :=
        (Rep.piProj_hom_apply _ _).trans <|
          (congrArg (fun q ↦ (finiteSIdelesPiIso L S).hom.hom q (Sum.inr v_out))
            (sIdelesToFiniteSIdeles_hom_apply L S u)).trans
              (finiteSIdelesPiIso_hom_apply_inr L S _ v_out)
      have h2 : (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v).hom u =
          Additive.ofMul (finiteIdeleSemilocalHom L v
            (IdeleGroup.toFiniteIdele (𝓞 L) L u.toMul.1)) :=
        (congrArg (idelesToSemilocalUnits L v).hom
          (sIdelesToIdeles_hom_apply (K := K) L S u)).trans
            (idelesToSemilocalUnits_hom_apply L v _)
      exact ((congrArg (semilocalIntegralUnitsIncl L v).hom h1).trans
        (semilocalIntegralUnitsIncl_apply v _)).trans h2.symm
    have hinr0 : (F.map f_inr).hom (singlePlaceTateToSIdeles S v₀ b) = 0 := by
      change (F.map (sIdelesToFiniteSIdeles L S ≫ (finiteSIdelesPiIso L S).hom ≫
        Rep.piProj _ (Sum.inr v_out))).hom ((F.map (finiteSIdelesToSIdeles L S)).hom _) = 0
      rw [← hF, hF (finiteSIdelesToSIdeles L S) (sIdelesToFiniteSIdeles L S),
        finiteSIdelesToSIdeles_comp_sIdelesToFiniteSIdeles, F.map_id, ModuleCat.hom_id,
        LinearMap.id_apply, hF, Iso.inv_hom_id_assoc, ← TateCohomology.linearEquivPi_apply,
        LinearEquiv.apply_symm_apply]
      rfl
    refine (congrArg (fun φ ↦ (F.map φ).hom (singlePlaceTateToSIdeles S v₀ b)) hcomp).symm.trans ?_
    rw [← hF, hinr0, map_zero]
    simp [hvv₀]

private theorem singlePlaceTateToSIdeles_infinite {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (v₀ : HeightOneSpectrum (𝓞 K))
    (b : tateCohomology (semilocalUnitsRep L v₀) 2) (w : InfinitePlace K) :
    ((tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[K] L) (2 : ℤ)).map
      (sIdelesToIdeles (K := K) L S ≫ idelesToInfiniteSemilocalUnits L w)).hom
        (singlePlaceTateToSIdeles S v₀ b) = 0 := by
  let F := tateCohomologyFunctor (R := ℤ) (G := L ≃ₐ[K] L) (2 : ℤ)
  have hF {X Y Z : Rep ℤ (L ≃ₐ[K] L)} (f : X ⟶ Y) (g : Y ⟶ Z) (q : tateCohomology X 2) :
      (F.map g).hom ((F.map f).hom q) = (F.map (f ≫ g)).hom q := by
    rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  have hcomp_inf : sIdelesToIdeles (K := K) L S ≫ idelesToInfiniteSemilocalUnits L w =
      (sIdelesToIdeles (K := K) L S ≫ idelesToInfiniteIdeles K L) ≫
        (GlobalNumberFields.infiniteIdelesPiIso K L).hom ≫ Rep.piProj _ w := by
    ext (q : Additive (GlobalNumberFields.sIdeles (K := K) L S))
    apply (Additive.toMul (α := (w.Completion ⊗[K] L)ˣ)).injective
    apply Units.ext
    have h1 : (Additive.toMul (α := (w.Completion ⊗[K] L)ˣ)
        ((sIdelesToIdeles (K := K) L S ≫ idelesToInfiniteSemilocalUnits L w).hom q) :
          w.Completion ⊗[K] L) =
        GlobalNumberFields.infiniteAdeleSemilocalHom L w (q.toMul.1 : AdeleRing (𝓞 L) L).1 :=
      (congrArg (fun z ↦ (Additive.toMul (α := (w.Completion ⊗[K] L)ˣ)
          ((idelesToInfiniteSemilocalUnits L w).hom z) : w.Completion ⊗[K] L))
        (sIdelesToIdeles_hom_apply (K := K) L S q)).trans
          (coe_idelesToInfiniteSemilocalUnits_hom_apply L w _)
    have h2 : (Additive.toMul (α := (w.Completion ⊗[K] L)ˣ)
        (((sIdelesToIdeles (K := K) L S ≫ idelesToInfiniteIdeles K L) ≫
          (GlobalNumberFields.infiniteIdelesPiIso K L).hom ≫ Rep.piProj _ w).hom q) :
          w.Completion ⊗[K] L) =
        GlobalNumberFields.infiniteAdeleSemilocalHom L w (q.toMul.1 : AdeleRing (𝓞 L) L).1 :=
      (congrArg (fun z ↦ ((Additive.toMul (α := (w.Completion ⊗[K] L)ˣ) z : _) :
          w.Completion ⊗[K] L)) (Rep.piProj_hom_apply _ _)).trans <|
        (GlobalNumberFields.coe_infiniteIdelesPiIso_hom_apply _ w).trans <|
          congrArg (GlobalNumberFields.infiniteAdeleSemilocalHom L w) <|
            congrArg (fun z ↦ ((Additive.toMul z : (InfiniteAdeleRing L)ˣ) :
              InfiniteAdeleRing L)) <|
              (congrArg (idelesToInfiniteIdeles K L).hom
                (sIdelesToIdeles_hom_apply (K := K) L S q)).trans
                  (idelesToInfiniteIdeles_hom_apply L _)
    exact h1.trans h2.symm
  refine (congrArg (fun φ ↦ (F.map φ).hom (singlePlaceTateToSIdeles S v₀ b)) hcomp_inf).trans ?_
  rw [← hF]
  have hz0 : (F.map (sIdelesToIdeles (K := K) L S ≫ idelesToInfiniteIdeles K L)).hom
      (singlePlaceTateToSIdeles S v₀ b) = 0 := by
    change (F.map _).hom ((F.map (finiteSIdelesToSIdeles L S)).hom _) = 0
    rw [hF, finiteSIdelesToSIdeles_comp_idelesToInfiniteIdeles, F.map_zero,
      ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [hz0, map_zero]

private theorem semilocal_eq_zero_at_of_away {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (v₀ : HeightOneSpectrum (𝓞 K))
    (u : groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K), v ≠ v₀ →
      (groupCohomology.map (MonoidHom.id _)
        (unitsToIdeles K L ≫ idelesToSemilocalUnits L v) 2).hom u = 0)
    (hinf : ∀ w : InfinitePlace K,
      (groupCohomology.map (MonoidHom.id _)
        (unitsToIdeles K L ≫ idelesToInfiniteSemilocalUnits L w) 2).hom u = 0) :
    (groupCohomology.map (MonoidHom.id _)
      (unitsToIdeles K L ≫ idelesToSemilocalUnits L v₀) 2).hom u = 0 := by
  let σK : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let β : Br K := relBrInfl K L σK u
  have hfin_ne (v : HeightOneSpectrum (𝓞 K)) (hvv₀ : v ≠ v₀) : finiteInvAt K v β = 0 := by
    rw [finiteInvAt_eq_zero_iff,
      ← map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero σK u]
    exact hfin v hvv₀
  have hinf_all (w : InfinitePlace K) : infiniteInvAt K w β = 0 :=
    (infiniteInvAt_eq_zero_iff K w β).mpr <|
      (map_unitsToIdeles_idelesToInfiniteSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero
        σK u).mp (hinf w)
  have hsum0 : finiteInvAt K v₀ β = 0 := by
    have htot := sumLocalInv_brLocalization_eq_zero K β
    rw [sumLocalInv_brLocalization K β (S := {v₀})] at htot
    · simp only [Finset.sum_singleton, hinf_all, Finset.sum_const_zero, add_zero] at htot
      exact htot
    · intro v hv
      exact Finset.mem_singleton.mpr
        (Classical.byContradiction fun hvv₀ ↦ (mem_brauerSupport K).mp hv (hfin_ne v hvv₀))
  exact (map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero σK u).mpr
    ((finiteInvAt_eq_zero_iff K v₀ β).mp hsum0)

private theorem singlePlaceTateToIdeleClass_injective {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {v₀ : HeightOneSpectrum (𝓞 K)} (hv₀ : v₀ ∈ S) :
    Function.Injective
      ((groupCohomology.map (A := sIdelesRep (K := K) L S) (B := ideleClassRep K L)
        (MonoidHom.id (L ≃ₐ[K] L)) (sIdelesToIdeleClass (K := K) L S) 2).hom.toAddMonoidHom.comp
        (((_root_.TateCohomology.isoGroupCohomology (R := ℤ) (G := L ≃ₐ[K] L) 2).hom.app
          (sIdelesRep (K := K) L S)).hom.toAddMonoidHom.comp (singlePlaceTateToSIdeles S v₀))) := by
  let e := _root_.TateCohomology.isoGroupCohomology (R := ℤ) (G := L ≃ₐ[K] L) 2
  rw [injective_iff_map_eq_zero]
  intro b hb0
  let yS : groupCohomology (sIdelesRep (K := K) L S) 2 :=
    (e.hom.app (sIdelesRep (K := K) L S)).hom (singlePlaceTateToSIdeles S v₀ b)
  let x : groupCohomology (idelesRep K L) 2 :=
    (groupCohomology.map (A := sIdelesRep (K := K) L S) (B := idelesRep K L)
      (MonoidHom.id _) (sIdelesToIdeles (K := K) L S) 2).hom yS
  have hx_cls0 : (groupCohomology.map (MonoidHom.id _) (idelesToIdeleClass K L) 2).hom x = 0 := by
    change (groupCohomology.map (MonoidHom.id _) (idelesToIdeleClass K L) 2).hom
      ((groupCohomology.map (MonoidHom.id _) (sIdelesToIdeles (K := K) L S) 2).hom yS) = 0
    rw [← ModuleCat.comp_apply, ← groupCohomology.map_id_comp, ← sIdelesToIdeleClass_eq]
    exact hb0
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    (groupCohomology.mapShortComplex₂_exact (principalIdeleShortComplex_shortExact K L) 2)
  obtain ⟨u₀, hu₀⟩ := hex x hx_cls0
  let u : groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) 2 := u₀
  have hu : (groupCohomology.map (MonoidHom.id _) (unitsToIdeles K L) 2).hom u = x := hu₀
  have hu_v0 : (groupCohomology.map (MonoidHom.id _)
      (unitsToIdeles K L ≫ idelesToSemilocalUnits L v₀) 2).hom u = 0 := by
    refine semilocal_eq_zero_at_of_away v₀ u (fun v hvv₀ ↦ ?_) (fun w ↦ ?_)
    · rw [groupCohomology.map_id_comp, ModuleCat.comp_apply, hu]
      refine (e.app _).symm.toLinearEquiv.injective (Eq.trans ?_ (e.inv.app _).hom.map_zero.symm)
      change (e.inv.app _).hom
        ((groupCohomology.map (MonoidHom.id _) (idelesToSemilocalUnits L v) 2).hom
          ((groupCohomology.map (MonoidHom.id _) (sIdelesToIdeles (K := K) L S) 2).hom yS)) = 0
      have hcomp_v :
          (groupCohomology.map (MonoidHom.id _) (idelesToSemilocalUnits L v) 2).hom
            ((groupCohomology.map (MonoidHom.id _) (sIdelesToIdeles (K := K) L S) 2).hom yS) =
          (groupCohomology.map (MonoidHom.id _)
            (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v) 2).hom yS := by
        rw [groupCohomology.map_id_comp, ModuleCat.comp_apply]
      rw [hcomp_v]
      exact (isoGroupCohomology_inv_map_hom _ 2 _).trans
        (by simpa [hvv₀] using singlePlaceTateToSIdeles_semilocal hv₀ b v)
    · rw [groupCohomology.map_id_comp, ModuleCat.comp_apply, hu]
      refine (e.app _).symm.toLinearEquiv.injective (Eq.trans ?_ (e.inv.app _).hom.map_zero.symm)
      change (e.inv.app _).hom
        ((groupCohomology.map (MonoidHom.id _) (idelesToInfiniteSemilocalUnits L w) 2).hom
          ((groupCohomology.map (MonoidHom.id _) (sIdelesToIdeles (K := K) L S) 2).hom yS)) = 0
      have hcomp_w :
          (groupCohomology.map (MonoidHom.id _) (idelesToInfiniteSemilocalUnits L w) 2).hom
            ((groupCohomology.map (MonoidHom.id _) (sIdelesToIdeles (K := K) L S) 2).hom yS) =
          (groupCohomology.map (MonoidHom.id _)
            (sIdelesToIdeles (K := K) L S ≫ idelesToInfiniteSemilocalUnits L w) 2).hom yS := by
        rw [groupCohomology.map_id_comp, ModuleCat.comp_apply]
      rw [hcomp_w]
      exact (isoGroupCohomology_inv_map_hom _ 2 _).trans
        (singlePlaceTateToSIdeles_infinite S v₀ b w)
  have hx_v0 :
      (groupCohomology.map (MonoidHom.id _) (idelesToSemilocalUnits L v₀) 2).hom x = 0 := by
    rw [groupCohomology.map_id_comp, ModuleCat.comp_apply, hu] at hu_v0
    exact hu_v0
  have h1 : (e.inv.app _).hom
      ((groupCohomology.map (MonoidHom.id _)
        (sIdelesToIdeles (K := K) L S ≫ idelesToSemilocalUnits L v₀) 2).hom yS) = 0 := by
    rw [groupCohomology.map_id_comp, ModuleCat.comp_apply]
    change (e.inv.app _).hom
      ((groupCohomology.map (MonoidHom.id _) (idelesToSemilocalUnits L v₀) 2).hom x) = 0
    rw [hx_v0]
    exact (e.inv.app _).hom.map_zero
  have h2 := (isoGroupCohomology_inv_map_hom _ 2 _).symm.trans h1
  simpa using (singlePlaceTateToSIdeles_semilocal hv₀ b v₀).symm.trans h2

/-- Over a finite Galois extension `L / K` of number fields, if a place `w₀` above `v₀ ∈ S` has
local degree `[L_{w₀} : K_{v₀}]` divisible by `n`, then `sIdelesToIdeleClass` is surjective on
`n`-torsion in `H²`. -/
theorem surjective_torsionBy_sIdelesToIdeleClass {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {v₀ : HeightOneSpectrum (𝓞 K)} (hv₀ : v₀ ∈ S)
    {n : ℕ} [NeZero n]
    (w₀ : HeightOneSpectrum (𝓞 L)) [w₀.asIdeal.LiesOver v₀.asIdeal]
    (hdvd : n ∣ Module.finrank (v₀.adicCompletion K) (w₀.adicCompletion L))
    (c : groupCohomology (ideleClassRep K L) 2) (hc : n • c = 0) :
    ∃ z : groupCohomology (sIdelesRep (K := K) L S) 2,
      n • z = 0 ∧
      groupCohomology.map (A := sIdelesRep (K := K) L S) (B := ideleClassRep K L)
        (MonoidHom.id (L ≃ₐ[K] L)) (sIdelesToIdeleClass (K := K) L S) 2 z = c := by
  classical
  let e := _root_.TateCohomology.isoGroupCohomology (R := ℤ) (G := L ≃ₐ[K] L) 2
  let ι_s : tateCohomology (semilocalUnitsRep L v₀) 2 →+
      groupCohomology (sIdelesRep (K := K) L S) 2 :=
    (e.hom.app _).hom.toAddMonoidHom.comp (singlePlaceTateToSIdeles S v₀)
  let π_cls : groupCohomology (sIdelesRep (K := K) L S) 2 →+
      groupCohomology (ideleClassRep K L) 2 :=
    (groupCohomology.map (A := sIdelesRep (K := K) L S) (B := ideleClassRep K L)
      (MonoidHom.id (L ≃ₐ[K] L)) (sIdelesToIdeleClass (K := K) L S) 2).hom.toAddMonoidHom
  let Φ : AddSubgroup.torsionBy (tateCohomology (semilocalUnitsRep L v₀) 2) n →+
      AddSubgroup.torsionBy (groupCohomology (ideleClassRep K L) 2) n :=
    { toFun := fun b ↦ ⟨π_cls (ι_s b.1), AddSubgroup.torsionBy.nsmul_iff.mpr <| by
        have hb0 : n • b.1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp b.2
        rw [← map_nsmul, ← map_nsmul, hb0, map_zero, map_zero]⟩
      map_zero' := Subtype.ext <| by
        change π_cls (ι_s 0) = 0
        rw [map_zero, map_zero]
      map_add' := fun a b ↦ Subtype.ext <| by
        change π_cls (ι_s (a.1 + b.1)) = π_cls (ι_s a.1) + π_cls (ι_s b.1)
        rw [map_add, map_add] }
  have hΦ_inj : Function.Injective Φ := fun a b hab ↦
    Subtype.ext (singlePlaceTateToIdeleClass_injective hv₀ (congrArg Subtype.val hab))
  let L_glob := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)
  let σK : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let inv_glob : groupCohomology (ideleClassRep K L) 2 →+ AddCircle (1 : ℚ) :=
    ((globalClassFormation K).inv L_glob).comp
      (globalLayerCohomologyEquiv σK 2).symm.toAddMonoidHom
  have hinv_glob_inj : Function.Injective inv_glob :=
    ((globalClassFormation K).inv_injective L_glob).comp
      (globalLayerCohomologyEquiv σK 2).symm.injective
  obtain ⟨hfin_cod, hcard_cod_le⟩ :=
    finite_and_natCard_torsionBy_le_of_injective_addCircle inv_glob hinv_glob_inj n
  let A_loc := Rep.ofAlgebraAutOnUnits (v₀.adicCompletion K) (w₀.adicCompletion L)
  let L_loc := NormalLayer.ofOpenNormal
    (fixingOpenNormalSubgroup (v₀.adicCompletion K) (w₀.adicCompletion L))
  let iso_loc : tateCohomology (semilocalUnitsRep L v₀) 2 ≅ groupCohomology A_loc 2 :=
    v₀.semilocalUnitsTateCohomologyIsoPos w₀ 2 ≪≫
      (_root_.TateCohomology.isoGroupCohomology 2).app A_loc
  let σ_loc : w₀.adicCompletion L →ₐ[v₀.adicCompletion K] SeparableClosure (v₀.adicCompletion K) :=
    IsSepClosed.lift
  let inv_loc : tateCohomology (semilocalUnitsRep L v₀) 2 →+ AddCircle (1 : ℚ) :=
    ((localClassFormation (v₀.adicCompletion K)).inv L_loc).comp <|
      (layerCohomologyEquiv σ_loc 2).symm.toAddMonoidHom.comp iso_loc.hom.hom.toAddMonoidHom
  have hiso_loc_bij : Function.Bijective iso_loc.hom.hom.toAddMonoidHom :=
    iso_loc.toLinearEquiv.bijective
  have hinv_loc_inj : Function.Injective inv_loc :=
    ((localClassFormation (v₀.adicCompletion K)).inv_injective L_loc).comp <|
      (layerCohomologyEquiv σ_loc 2).symm.injective.comp hiso_loc_bij.1
  have hinv_loc_range :
      Set.range inv_loc = (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) L_loc.degree : Set _) := by
    have hsurj : Function.Surjective
        ((layerCohomologyEquiv σ_loc 2).symm.toAddMonoidHom.comp iso_loc.hom.hom.toAddMonoidHom) :=
      (layerCohomologyEquiv σ_loc 2).symm.surjective.comp hiso_loc_bij.2
    change Set.range (((localClassFormation (v₀.adicCompletion K)).inv L_loc) ∘ _) = _
    rw [Set.range_comp, hsurj.range_eq, Set.image_univ,
      (localClassFormation (v₀.adicCompletion K)).range_inv]
  have hdeg_loc : L_loc.degree =
      Module.finrank (v₀.adicCompletion K) (w₀.adicCompletion L) := by
    rw [L_loc.degree_eq_natCard_gal,
      Nat.card_congr (NormalLayer.galOfOpenNormalEquiv _).toEquiv,
      ← Subgroup.index_eq_card, fixingOpenNormalSubgroup_toSubgroup σ_loc,
      ← galoisSubgroup_toSubgroup (v₀.adicCompletion K) (w₀.adicCompletion L) σ_loc,
      galoisSubgroup_index]
  have _ := (finite_and_natCard_torsionBy_le_of_injective_addCircle inv_loc hinv_loc_inj n).1
  have hcard_dom :
      Nat.card (AddSubgroup.torsionBy (tateCohomology (semilocalUnitsRep L v₀) 2) n) = n :=
    natCard_torsionBy_eq_of_range_addCircle inv_loc hinv_loc_inj hinv_loc_range
      (hdeg_loc.symm ▸ hdvd)
  have hcard_eq :
      Nat.card (AddSubgroup.torsionBy (tateCohomology (semilocalUnitsRep L v₀) 2) n) =
        Nat.card (AddSubgroup.torsionBy (groupCohomology (ideleClassRep K L) 2) n) :=
    le_antisymm (Nat.card_le_card_of_injective (⇑Φ) hΦ_inj) (hcard_dom.symm ▸ hcard_cod_le)
  have hΦ_bij : Function.Bijective Φ :=
    (Nat.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_eq⟩
  obtain ⟨b, hb⟩ := hΦ_bij.2 ⟨c, AddSubgroup.torsionBy.nsmul_iff.mpr hc⟩
  exact ⟨ι_s b.1,
    by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp b.2, map_zero],
    congrArg Subtype.val hb⟩

private def fixedPointsMapEquiv {G M N : Type}
    [Group G] [AddCommGroup M] [DistribMulAction G M]
    [AddCommGroup N] [DistribMulAction G N]
    (U : Subgroup G) [U.Normal] (f : M →+[G] N) :
    FixedPoints.addSubgroup U M →+[G ⧸ U] FixedPoints.addSubgroup U N where
  toFun m := ⟨f m.1, (FixedPoints.mem_addSubgroup _ _ _).mpr fun u ↦ by
    change u.1 • f m.1 = f m.1
    rw [← map_smul f u.1 m.1]
    exact congrArg f ((FixedPoints.mem_addSubgroup _ _ _).mp m.2 u)⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a.1 b.1)
  map_smul' q m := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Subtype.ext (map_smul f g m.1)

private theorem explicitInfl2_explicitCoeff2_fixedPoints {G M N : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (U : OpenNormalSubgroup G) (f : M →+[G] N)
    (x : H2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)) :
    explicitInfl2 G N U.toSubgroup
      (explicitCoeff2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
        (fixedPointsMapEquiv U.toSubgroup f) continuous_of_discreteTopology x) =
      explicitCoeff2 G M f continuous_of_discreteTopology (explicitInfl2 G M U.toSubgroup x) := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitCoeff2_mk, explicitInfl2_mk, explicitInfl2_mk, explicitCoeff2_mk]
    refine congrArg (fun z : Z2 G N ↦ (z : H2 G N)) (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    let c₁ := cocyclesMap2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
      (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup N)
      (ContinuousMonoidHom.id (G ⧸ U.toSubgroup))
      (fixedPointsMapEquiv U.toSubgroup f).toAddMonoidHom continuous_of_discreteTopology
      (fun q m ↦ map_smul (fixedPointsMapEquiv U.toSubgroup f) q m) c
    let c₂ := cocyclesMap2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M) G M
      U.toSubgroup.quotientMkContinuousMonoidHom
      (FixedPoints.addSubgroup U.toSubgroup M).subtype
      (continuous_fixedPoints_addSubgroup_subtype _ _ _)
      U.toSubgroup.fixedPoints_subtype_quotientMk_smul c
    have h1 := cocyclesMap2_apply (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup N) G N
      U.toSubgroup.quotientMkContinuousMonoidHom
      (FixedPoints.addSubgroup U.toSubgroup N).subtype
      (continuous_fixedPoints_addSubgroup_subtype _ _ _)
      U.toSubgroup.fixedPoints_subtype_quotientMk_smul c₁ g h
    have h2 := cocyclesMap2_apply (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
      (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup N)
      (ContinuousMonoidHom.id (G ⧸ U.toSubgroup))
      (fixedPointsMapEquiv U.toSubgroup f).toAddMonoidHom continuous_of_discreteTopology
      (fun q m ↦ map_smul (fixedPointsMapEquiv U.toSubgroup f) q m) c
      (U.toSubgroup.quotientMkContinuousMonoidHom g)
      (U.toSubgroup.quotientMkContinuousMonoidHom h)
    have h3 := cocyclesMap2_apply G M G N (ContinuousMonoidHom.id G) f.toAddMonoidHom
      continuous_of_discreteTopology (fun q m ↦ map_smul f q m) c₂ g h
    have h4 := cocyclesMap2_apply (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M) G M
      U.toSubgroup.quotientMkContinuousMonoidHom
      (FixedPoints.addSubgroup U.toSubgroup M).subtype
      (continuous_fixedPoints_addSubgroup_subtype _ _ _)
      U.toSubgroup.fixedPoints_subtype_quotientMk_smul c g h
    exact (h1.trans (congrArg Subtype.val h2)).trans (h3.trans (congrArg f h4)).symm

private theorem explicitCoeff2_comp_apply {G B C D : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C]
    [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    [DistribMulAction G D] [ContinuousSMul G D]
    (f : B →+[G] C) (g : C →+[G] D) (z : H2 G B) :
    explicitCoeff2 G C g continuous_of_discreteTopology
      (explicitCoeff2 G B f continuous_of_discreteTopology z) =
      explicitCoeff2 G B (g.comp f) continuous_of_discreteTopology z := by
  induction z using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitCoeff2_mk, explicitCoeff2_mk, explicitCoeff2_mk]
    refine congrArg (fun z : Z2 G D ↦ (z : H2 G D)) (Subtype.ext (funext fun ⟨x, y⟩ ↦ ?_))
    let cf := cocyclesMap2 G B G C (ContinuousMonoidHom.id G) f.toAddMonoidHom
      continuous_of_discreteTopology (fun u m ↦ map_smul f u m) c
    have h1 := cocyclesMap2_apply G C G D (ContinuousMonoidHom.id G) g.toAddMonoidHom
      continuous_of_discreteTopology (fun u m ↦ map_smul g u m) cf x y
    have h2 := cocyclesMap2_apply G B G C (ContinuousMonoidHom.id G) f.toAddMonoidHom
      continuous_of_discreteTopology (fun u m ↦ map_smul f u m) c x y
    have h3 := cocyclesMap2_apply G B G D (ContinuousMonoidHom.id G) (g.comp f).toAddMonoidHom
      continuous_of_discreteTopology (fun u m ↦ map_smul (g.comp f) u m) c x y
    exact (h1.trans (congrArg g h2)).trans h3.symm

private theorem exists_torsionBy_explicitCoeff2_of_forall_openNormalSubgroup
    {G M N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] N) {n : ℕ} (y : H2 G N) (hy : n • y = 0)
    (P : OpenNormalSubgroup G → Prop)
    (hP_ex : ∀ U₁ : OpenNormalSubgroup G, ∃ (U : OpenNormalSubgroup G) (_ : U ≤ U₁), P U)
    (hP_lift : ∀ U : OpenNormalSubgroup G, P U →
      ∀ yU : H2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup N), n • yU = 0 →
        ∃ zU : H2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M),
          n • zU = 0 ∧
          explicitCoeff2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)
            (fixedPointsMapEquiv U.toSubgroup f) continuous_of_discreteTopology zU = yU) :
    ∃ z : H2 G M, n • z = 0 ∧ explicitCoeff2 G M f continuous_of_discreteTopology z = y := by
  obtain ⟨U₀, y₀, rfl⟩ := exists_explicitInfl2_eq y
  have hy₀_infl : (explicitInfl2 G N U₀.toSubgroup) (n • y₀) = 0 := by
    rw [map_nsmul, hy]
  obtain ⟨U₁, hU₁U₀, hy₁0⟩ := exists_explicitFiniteQuotientTransition2_eq_zero U₀ _ hy₀_infl
  let y₁ := explicitFiniteQuotientTransition2 G N U₀ U₁ hU₁U₀ y₀
  have hy₁_tor : n • y₁ = 0 := by rwa [← map_nsmul]
  obtain ⟨U, hUU₁, hPU⟩ := hP_ex U₁
  let yU := explicitFiniteQuotientTransition2 G N U₁ U hUU₁ y₁
  have hyU_tor : n • yU = 0 := by rw [← map_nsmul, hy₁_tor, map_zero]
  obtain ⟨zU, hzU_tor, hzU_map⟩ := hP_lift U hPU yU hyU_tor
  refine ⟨explicitInfl2 G M U.toSubgroup zU,
    by rw [← map_nsmul, hzU_tor, map_zero], ?_⟩
  rw [← explicitInfl2_explicitCoeff2_fixedPoints U f zU, hzU_map,
    explicitInfl2_explicitFiniteQuotientTransition2,
    explicitInfl2_explicitFiniteQuotientTransition2]

private theorem primaryComponent_h3_eq_bot_of_two_shortExact {p : ℕ} (hp : p.Prime)
    {G A B C D Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C]
    [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    [DistribMulAction G D] [ContinuousSMul G D]
    [AddCommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [DistribMulAction G Q] [ContinuousSMul G Q]
    (S₁ : DiscreteShortExact G A B C) (S₂ : DiscreteShortExact G C D Q)
    [Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ G B))]
    (hQ : ∀ q : Q, ∃ m : ℕ, m.Coprime p ∧ m • q = 0)
    (fBD : B →+[G] D)
    (hfBD : ∀ b : B, fBD b = S₂.incl (S₁.proj b))
    (hsurj : ∀ (k : ℕ) (y : H2 G D), (p ^ k) • y = 0 →
      ∃ z : H2 G B, (p ^ k) • z = 0 ∧
        explicitCoeff2 G B fBD continuous_of_discreteTopology z = y) :
    AddCommGroup.primaryComponent (continuousCohomology 3 (ofDiscreteModule ℤ G A)) p = ⊥ := by
  let proj₁ : B →+[G] C :=
    { toFun := S₁.proj
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := S₁.proj_equivariant }
  let incl₂ : C →+[G] D :=
    { toFun := S₂.incl
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := S₂.incl_equivariant }
  have hfBD_eq : incl₂.comp proj₁ = fBD := by
    ext b
    exact (hfBD b).symm
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_
  have hx_s0 : TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S₁.incl.toIntLinearMap S₁.incl_equivariant) 3 x = 0 :=
    Subsingleton.elim _ 0
  obtain ⟨w₀, rfl⟩ := (S₁.longExact_exact₁ 2 x).mp hx_s0
  obtain ⟨w, hw_prim, hδw⟩ := exists_mem_primaryComponent_apply_eq (S₁.delta 2).hom hp
    (TauCeti.ContinuousCohomology.isAddTorsion_continuousCohomology 1 w₀)
    (by simpa only [← AddCommGroup.primaryComponent_toAddSubmonoid,
      AddSubgroup.mem_toAddSubmonoid] using hx)
  rw [← AddCommGroup.primaryComponent_toAddSubmonoid, AddSubgroup.mem_toAddSubmonoid] at hw_prim
  obtain ⟨k, hwk⟩ := hw_prim
  let y := TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap S₂.incl.toIntLinearMap S₂.incl_equivariant) 2 w
  let eD := explicitH2AddEquivContinuousCohomology G D
  let eC := explicitH2AddEquivContinuousCohomology G C
  let eB := explicitH2AddEquivContinuousCohomology G B
  obtain ⟨z', _, hz'_eq⟩ := hsurj k (eD.symm y)
    (by rw [← map_nsmul, ← map_nsmul, hwk, map_zero, map_zero])
  let z := eB z'
  let w' := TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap S₁.proj.toIntLinearMap S₁.proj_equivariant) 2 z
  have hw'_cls : TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S₂.incl.toIntLinearMap S₂.incl_equivariant) 2 w' = y := by
    have hw'_eq : w' =
        eC (explicitCoeff2 G B proj₁ continuous_of_discreteTopology z') :=
      explicitH2AddEquivContinuousCohomology_coeffMap G B C proj₁ z'
    rw [hw'_eq]
    refine (explicitH2AddEquivContinuousCohomology_coeffMap G C D incl₂
      (explicitCoeff2 G B proj₁ continuous_of_discreteTopology z')).trans ?_
    rw [explicitCoeff2_comp_apply, hfBD_eq, hz'_eq, eD.apply_symm_apply]
  have hdiff_ker : TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap S₂.incl.toIntLinearMap S₂.incl_equivariant) 2 (w - w') = 0 := by
    rw [map_sub, hw'_cls, sub_self]
  obtain ⟨q_c, hq_c⟩ := (S₂.longExact_exact₁ 1 (w - w')).mp hdiff_ker
  obtain ⟨m, hm_cop, hm0⟩ := exists_coprime_nsmul_continuousCohomology_eq_zero p hQ 1 q_c
  have hm_diff : m • (w - w') = 0 := by rw [← hq_c, ← map_nsmul, hm0, map_zero]
  have hδ_diff : S₁.delta 2 (w - w') = S₁.delta 2 w := by
    rw [map_sub, (S₁.longExact_exact₃ 2).apply_apply_eq_zero z, sub_zero]
  have hm_δw : m • (S₁.delta 2 w) = 0 := by rw [← hδ_diff, ← map_nsmul, hm_diff, map_zero]
  have hpk_δw : (p ^ k) • (S₁.delta 2 w) = 0 := by rw [← map_nsmul, hwk, map_zero]
  rw [← hδw]
  exact eq_zero_of_coprime_nsmul_of_pow_nsmul hm_cop hm_δw hpk_δw

private theorem addEquiv_symm_smul_of_mulAction {G H M : Type} [Group G] [Group H]
    {A : Type} [CommGroup A] [MulDistribMulAction H A]
    [AddCommGroup M] [DistribMulAction G M]
    (φ : G ≃* H) (ψ : Additive A ≃+ M)
    (hψ : ∀ (h : H) (a : A), ψ (.ofMul (h • a)) = φ.symm h • ψ (.ofMul a))
    (g : G) (m : M) :
    ψ.symm (g • m) = (Rep.ofMulDistribMulAction H A).ρ (φ g) (ψ.symm m) := by
  apply ψ.injective
  rw [ψ.apply_symm_apply, Rep.ofMulDistribMulAction_ρ_apply_apply, hψ,
    φ.symm_apply_apply, ofMul_toMul, ψ.apply_symm_apply]

private theorem addEquiv_symm_trans_smul {L_gal G H M : Type}
    [Group L_gal] [Group G] [Group H] [AddCommGroup M] [DistribMulAction G M]
    (R₁ : Rep ℤ L_gal) (R₂ : Rep ℤ H)
    (e₁ : L_gal ≃* G) (e₂ : G ≃* H)
    (ψ₁ : R₁.V ≃+ M) (ψ₂ : R₂.V ≃+ R₁.V)
    (h₁ : ∀ (l : L_gal) (x : R₁.V), ψ₁ (R₁.ρ l x) = e₁ l • ψ₁ x)
    (h₂ : ∀ (h : H) (c : R₂.V), ψ₂ (R₂.ρ h c) = R₁.ρ ((e₁.trans e₂).symm h) (ψ₂ c))
    (g : G) (m : M) :
    (ψ₁.symm.trans ψ₂.symm) (g • m) = R₂.ρ (e₂ g) ((ψ₁.symm.trans ψ₂.symm) m) := by
  change ψ₂.symm (ψ₁.symm (g • m)) = R₂.ρ (e₂ g) (ψ₂.symm (ψ₁.symm m))
  have h1' : ψ₁.symm (g • m) = R₁.ρ (e₁.symm g) (ψ₁.symm m) := by
    apply ψ₁.injective
    rw [ψ₁.apply_symm_apply, h₁, e₁.apply_symm_apply, ψ₁.apply_symm_apply]
  rw [h1']
  apply ψ₂.injective
  have he : (e₁.trans e₂).symm (e₂ g) = e₁.symm g := by
    apply (e₁.trans e₂).injective
    rw [MulEquiv.apply_symm_apply, MulEquiv.trans_apply, e₁.apply_symm_apply]
  rw [ψ₂.apply_symm_apply, h₂ (e₂ g), he, ψ₂.apply_symm_apply]

private theorem surjective_torsionBy_explicitCoeff2_via_groupCohomology
    {G H M N : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Group H]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
    {B C : Rep ℤ H} (φ : G ≃* H) (ψ : B.V ≃+ M) (χ : N ≃+ C.V)
    (hψ : ∀ g m, ψ.symm (g • m) = B.ρ (φ g) (ψ.symm m))
    (hχ : ∀ g n, χ (g • n) = C.ρ (φ g) (χ n))
    (f : M →+[G] N) (F : B ⟶ C)
    (hF_fwd : ∀ b : B.V, χ (f (ψ b)) = F.hom b)
    {n : ℕ} (yU : H2 G N) (hyU : n • yU = 0)
    (hsurj_B : ∀ (c : groupCohomology C 2), n • c = 0 →
      ∃ z_E : groupCohomology B 2, n • z_E = 0 ∧
        (groupCohomology.map (MonoidHom.id H) F 2).hom z_E = c) :
    ∃ zU : H2 G M, n • zU = 0 ∧
      explicitCoeff2 G M f continuous_of_discreteTopology zU = yU := by
  let eN := explicitH2AddEquivGroupCohomology φ χ hχ
  let eM := explicitH2AddEquivGroupCohomology φ ψ.symm hψ
  obtain ⟨z_E, hz_E_tor, hz_E_eq⟩ := hsurj_B (eN yU)
    (by rw [← map_nsmul, hyU, map_zero])
  have hF : ∀ m : M, χ (f m) = F.hom (ψ.symm m) := fun m ↦ by
    rw [← hF_fwd (ψ.symm m), ψ.apply_symm_apply]
  refine ⟨eM.symm z_E, by rw [← map_nsmul, hz_E_tor, map_zero], ?_⟩
  apply eN.injective
  refine (explicitH2AddEquivGroupCohomology_explicitCoeff2 φ ψ.symm χ hψ hχ
    f continuous_of_discreteTopology F hF _).trans ?_
  change (groupCohomology.map (MonoidHom.id H) F 2).hom (eM (eM.symm z_E)) = eN yU
  rw [eM.apply_symm_apply]
  exact hz_E_eq

private theorem fixedField_q0NormalLayer_top (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    fixedField (q0NormalLayer p N W U).top.toSubgroup = q0TopField p N W U :=
  (congrArg fixedField (congrArg OpenSubgroup.toSubgroup
    (q0NormalLayer_top p N W U))).trans (q0TopField_eq p N W U).symm

private def q0IdeleClassDirectLayerEquiv (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) :
    FixedPoints.addSubgroup U.toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ)) ≃+
      (ideleClassRep (q0FixedField p N W) (q0TopField p N W U)).V :=
  (q0IdeleClassLayerCoeffEquiv p N W U).symm.trans
    (ideleClassLevelEquiv (fixedField_q0NormalLayer_top p N W U)).symm

private theorem q0IdeleClassDirectLayerEquiv_smul (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (q : W.toSubgroup ⧸ U.toSubgroup)
    (m : FixedPoints.addSubgroup U.toSubgroup
      (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ))) :
    q0IdeleClassDirectLayerEquiv p N W U (q • m) =
      (ideleClassRep (q0FixedField p N W) (q0TopField p N W U)).ρ
        (q0QuotEquivGal p N W U q) (q0IdeleClassDirectLayerEquiv p N W U m) :=
  addEquiv_symm_trans_smul
    ((q0NormalLayer p N W U).rep (globalFormation ℚ))
    (ideleClassRep (q0FixedField p N W) (q0TopField p N W U))
    (q0LayerGalEquivQuot p N W U) (q0QuotEquivGal p N W U)
    (q0IdeleClassLayerCoeffEquiv p N W U)
    (ideleClassLevelEquiv (fixedField_q0NormalLayer_top p N W U))
    (q0IdeleClassLayerCoeffEquiv_smul p N W U)
    ((q0NormalLayer p N W U).ideleClassLevelEquiv_ρ (fixedField_q0NormalLayer_top p N W U)
      (coe_q0QuotEquivGal_mk_apply p N W U)) q m

private def q0SIdelesToIdeleClassMap (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    q0SIdelesAddSubgroup p N →+[W.toSubgroup]
      FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ) where
  toFun a := (q0ClassQuotShortExact p N).incl ((q0SIdeleShortExact p N).proj a)
  map_zero' := by rw [map_zero, map_zero]
  map_add' a b := by rw [map_add, map_add]
  map_smul' w a := by
    change (q0ClassQuotShortExact p N).incl ((q0SIdeleShortExact p N).proj (w.1 • a)) =
      w.1 • (q0ClassQuotShortExact p N).incl ((q0SIdeleShortExact p N).proj a)
    rw [(q0SIdeleShortExact p N).proj_equivariant w.1 a,
      (q0ClassQuotShortExact p N).incl_equivariant w.1 _]

private theorem q0SIdelesToIdeleClassMap_eq_incl_proj (p N : ℕ)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (a : q0SIdelesAddSubgroup p N) :
    q0SIdelesToIdeleClassMap p N W a =
      ((q0ClassQuotShortExact p N).restrict W.toSubgroup).incl
        (((q0SIdeleShortExact p N).restrict W.toSubgroup).proj a) := by
  rw [DiscreteShortExact.restrict_incl, DiscreteShortExact.restrict_proj]
  rfl

private theorem q0SIdelesToIdeleClass_fwd (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup)
    (a : (sIdelesRep (K := q0FixedField p N W) (q0TopField p N W U)
      (q0RamifiedFinset p N hN W)).V) :
    q0IdeleClassDirectLayerEquiv p N W U
      (fixedPointsMapEquiv U.toSubgroup (q0SIdelesToIdeleClassMap p N W)
        (q0SIdelesLayerCoeffEquiv p N hN W U a)) =
      (sIdelesToIdeleClass (K := q0FixedField p N W) (q0TopField p N W U)
        (q0RamifiedFinset p N hN W)).hom a :=
  (ideleClassLevelEquiv (fixedField_q0NormalLayer_top p N W U)).injective <|
    ((ideleClassLevelEquiv (fixedField_q0NormalLayer_top p N W U)).apply_symm_apply _).trans <|
      (q0IdeleClassLayerCoeffEquiv p N W U).injective <|
        ((q0IdeleClassLayerCoeffEquiv p N W U).apply_symm_apply _).trans <|
          Subtype.ext <| Subtype.ext <|
            (coe_q0ClassQuot_incl_q0SIdele_proj p N _).trans <|
              (congrArg (ideleClassMk ℚ)
                (coe_q0SIdelesLayerCoeffEquiv_apply p N hN W U a)).trans <|
                (ideleClassCoeffEquivGlobalFormation ℚ).injective <|
                  (ideleClassLevelEquiv_mk (fixedField_q0NormalLayer_top p N W U)
                    a.toMul.1).symm.trans <|
                    (congrArg (fun z ↦
                        (ideleClassLevelEquiv (fixedField_q0NormalLayer_top p N W U) z).1)
                      (sIdelesToIdeleClass_hom_apply (K := q0FixedField p N W)
                        (q0TopField p N W U) (q0RamifiedFinset p N hN W) a).symm).trans <|
                      ((ideleClassCoeffEquivGlobalFormation ℚ).apply_symm_apply _).symm.trans <|
                        congrArg (ideleClassCoeffEquivGlobalFormation ℚ)
                          (coe_q0IdeleClassLayerCoeffEquiv_apply p N W U _).symm

private theorem q0SIdelesLayerCoeffEquiv_symm_smul (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) (q : W.toSubgroup ⧸ U.toSubgroup)
    (m : FixedPoints.addSubgroup U.toSubgroup (q0SIdelesAddSubgroup p N)) :
    (q0SIdelesLayerCoeffEquiv p N hN W U).symm (q • m) =
      (sIdelesRep (K := q0FixedField p N W) (q0TopField p N W U)
        (q0RamifiedFinset p N hN W)).ρ (q0QuotEquivGal p N W U q)
          ((q0SIdelesLayerCoeffEquiv p N hN W U).symm m) :=
  addEquiv_symm_smul_of_mulAction (q0QuotEquivGal p N W U)
    (q0SIdelesLayerCoeffEquiv p N hN W U)
    (q0SIdelesLayerCoeffEquiv_smul p N hN W U) q m

private theorem exists_torsionBy_q0SIdeles_layer (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) {k : ℕ} [NeZero (p ^ k)]
    {v₀ : HeightOneSpectrum (𝓞 (q0FixedField p N W))}
    (hv₀ : v₀ ∈ q0RamifiedFinset p N hN W)
    (w₀ : HeightOneSpectrum (𝓞 (q0TopField p N W U))) [w₀.asIdeal.LiesOver v₀.asIdeal]
    (hdvd : p ^ k ∣ Module.finrank (v₀.adicCompletion (q0FixedField p N W))
      (w₀.adicCompletion (q0TopField p N W U)))
    (yU : H2 (W.toSubgroup ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ))))
    (hyU : (p ^ k) • yU = 0) :
    ∃ zU : H2 (W.toSubgroup ⧸ U.toSubgroup)
        (FixedPoints.addSubgroup U.toSubgroup (q0SIdelesAddSubgroup p N)),
      (p ^ k) • zU = 0 ∧
      explicitCoeff2 (W.toSubgroup ⧸ U.toSubgroup) _
        (fixedPointsMapEquiv U.toSubgroup (q0SIdelesToIdeleClassMap p N W))
        continuous_of_discreteTopology zU = yU :=
  surjective_torsionBy_explicitCoeff2_via_groupCohomology
    (q0QuotEquivGal p N W U)
    (q0SIdelesLayerCoeffEquiv p N hN W U)
    (q0IdeleClassDirectLayerEquiv p N W U)
    (q0SIdelesLayerCoeffEquiv_symm_smul p N hN W U)
    (q0IdeleClassDirectLayerEquiv_smul p N W U)
    (fixedPointsMapEquiv U.toSubgroup (q0SIdelesToIdeleClassMap p N W))
    (sIdelesToIdeleClass (K := q0FixedField p N W) (q0TopField p N W U)
      (q0RamifiedFinset p N hN W))
    (q0SIdelesToIdeleClass_fwd p N hN W U) yU hyU
    (surjective_torsionBy_sIdelesToIdeleClass hv₀ w₀ hdvd)

private theorem nsmul_explicitFiniteQuotientTransition2_eq_zero {G M : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M]
    {U₁ U : OpenNormalSubgroup G} (hUU₁ : U ≤ U₁) {n : ℕ}
    {y₁ : H2 (G ⧸ U₁.toSubgroup) (FixedPoints.addSubgroup U₁.toSubgroup M)}
    (hy₁ : n • y₁ = 0) :
    n • explicitFiniteQuotientTransition2 G M U₁ U hUU₁ y₁ = 0 := by
  rw [← map_nsmul, hy₁, map_zero]

private theorem compactSpace_openSubgroup {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (W : OpenSubgroup G) : CompactSpace W.toSubgroup :=
  isCompact_iff_compactSpace.mp W.isClosed.isCompact

private theorem totallyDisconnectedSpace_openSubgroup {G : Type} [Group G] [TopologicalSpace G]
    [TotallyDisconnectedSpace G] (W : OpenSubgroup G) :
    TotallyDisconnectedSpace W.toSubgroup :=
  Subtype.totallyDisconnectedSpace

private def HasRamifiedPrimePowerLocalDegree (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (U : OpenNormalSubgroup W.toSubgroup) (k : ℕ) : Prop :=
  ∃ v₀ ∈ q0RamifiedFinset p N hN W,
    ∃ (w₀ : HeightOneSpectrum (𝓞 (q0TopField p N W U))) (_ : w₀.asIdeal.LiesOver v₀.asIdeal),
      p ^ k ∣ Module.finrank (v₀.adicCompletion (q0FixedField p N W))
        (w₀.adicCompletion (q0TopField p N W U))

private theorem exists_openNormalSubgroup_le_hasLocalDegree
    (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (k : ℕ) (U₁ : OpenNormalSubgroup W.toSubgroup) :
    ∃ (U : OpenNormalSubgroup W.toSubgroup) (_ : U ≤ U₁),
      HasRamifiedPrimePowerLocalDegree p N hN W U k := by
  obtain ⟨v₀, hv₀⟩ := nonempty_q0RamifiedFinset p N hN W
  obtain ⟨U, hUU₁, w₀, hw₀, hdvd⟩ :=
    exists_openNormalSubgroup_le_dvd_finrank_adicCompletion p N W U₁ k v₀
  exact ⟨U, hUU₁, v₀, hv₀, w₀, hw₀, hdvd⟩

private theorem exists_torsionBy_q0SIdeles_of_hasLocalDegree
    (p N : ℕ) [hp : Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (k : ℕ) (U : OpenNormalSubgroup W.toSubgroup)
    (hdeg : HasRamifiedPrimePowerLocalDegree p N hN W U k)
    (yU : H2 (W.toSubgroup ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup
        (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ))))
    (hyU : (p ^ k) • yU = 0) :
    ∃ zU : H2 (W.toSubgroup ⧸ U.toSubgroup)
        (FixedPoints.addSubgroup U.toSubgroup (q0SIdelesAddSubgroup p N)),
      (p ^ k) • zU = 0 ∧
      explicitCoeff2 (W.toSubgroup ⧸ U.toSubgroup) _
        (fixedPointsMapEquiv U.toSubgroup (q0SIdelesToIdeleClassMap p N W))
        continuous_of_discreteTopology zU = yU := by
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  rcases hdeg with ⟨v₀, hv₀, w₀, _, hdvd⟩
  exact exists_torsionBy_q0SIdeles_layer p N hN W U hv₀ w₀ hdvd yU hyU

private theorem surjective_torsionBy_h2_q0SIdeles_to_q0IdeleClass
    (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (k : ℕ)
    (y : H2 W.toSubgroup (FixedPoints.addSubgroup (sepSRamifiedKer p N) (IdeleClassCoeff ℚ)))
    (hy : (p ^ k) • y = 0) :
    ∃ z : H2 W.toSubgroup (q0SIdelesAddSubgroup p N),
      (p ^ k) • z = 0 ∧
      explicitCoeff2 W.toSubgroup (q0SIdelesAddSubgroup p N)
        (q0SIdelesToIdeleClassMap p N W) continuous_of_discreteTopology z = y := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  have _ : TotallyDisconnectedSpace W.toSubgroup := totallyDisconnectedSpace_openSubgroup W
  exact exists_torsionBy_explicitCoeff2_of_forall_openNormalSubgroup
    (q0SIdelesToIdeleClassMap p N W) y hy
    (fun U ↦ HasRamifiedPrimePowerLocalDegree p N hN W U k)
    (exists_openNormalSubgroup_le_hasLocalDegree p N hN W k)
    (exists_torsionBy_q0SIdeles_of_hasLocalDegree p N hN W k)

/-- Vanishing of the `p`-primary component of `H³(W, Q0SUnits)` for every open subgroup
`W : OpenSubgroup Q₀`. -/
theorem primaryComponent_h3_q0SUnits_eq_bot (p N : ℕ) [hp : Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N)) :
    AddCommGroup.primaryComponent
      (continuousCohomology 3 (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N))) p =
      ⊥ := by
  have _ : CompactSpace W.toSubgroup := compactSpace_openSubgroup W
  have _ : Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ W.toSubgroup (q0SIdelesAddSubgroup p N))) :=
    subsingleton_h3_q0SIdeles p N hN W
  exact primaryComponent_h3_eq_bot_of_two_shortExact hp.out
    ((q0SIdeleShortExact p N).restrict W.toSubgroup)
    ((q0ClassQuotShortExact p N).restrict W.toSubgroup)
    (exists_coprime_nsmul_q0ClassQuot_eq_zero p N)
    (q0SIdelesToIdeleClassMap p N W)
    (q0SIdelesToIdeleClassMap_eq_incl_proj p N W)
    (surjective_torsionBy_h2_q0SIdeles_to_q0IdeleClass p N hN W)

/-- Any `p`-torsion element of `H³(W, Q0SUnits)` vanishes. -/
theorem eq_zero_of_nsmul_h3_q0SUnits (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (W : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (z : continuousCohomology 3 (ofDiscreteModule ℤ W.toSubgroup (q0SUnitsAddSubgroup p N)))
    (hz : p • z = 0) :
    z = 0 :=
  eq_zero_of_primaryComponent_eq_bot (primaryComponent_h3_q0SUnits_eq_bot p N hN W) hz

end SinglePlaceSurjectivity

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
