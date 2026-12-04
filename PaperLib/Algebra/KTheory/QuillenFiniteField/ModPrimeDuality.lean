/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.AlgebraicTopology.Cohomology.Basic

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Singular.Relative

/-!
# Field Cohomology–Homology Duality and Mod-$\ell$ Integral Homology Recognition

Establishes universal-coefficient duality over arbitrary fields (without finiteness hypotheses) and
Quillen's mod-$\ell$ cohomological criterion for integral homology equivalences between arbitrary
path-connected spaces (without simple connectivity):

1. **Field Cohomology–Homology Duality** (`bijective_of_bijective_dual_transpose`,
   `isIso_singularHomologyMap_of_isIso_singularCohomologyMap`,
   `isIso_singularHomologyMap_zmodInt_of_cohomology`).
2. **Nakayama Torsion Criterion** (`isAddTorsion_of_fg_of_prime_surjective`,
   `isAddTorsion_of_fg_of_isZero_singularHomology_zmod`).
3. **Mod-$\ell$ Cohomology + Char-$p$ Vanishing $\implies$ Integral Homology Equivalence**
   (`isIso_singularHomologyMap_int_of_torsion_modPrime`,
   `isIso_singularHomologyMap_int_of_torsion_modPrime_cohomology`,
   `isIso_singularHomologyMap_int_of_fg_modPrime_cohomology`).

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Lemma 9 and §9.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.1 and §3.A.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Set Topology TauCeti
open scoped ContinuousMap Topology Topology.Homotopy

namespace PaperLib.Algebra.KTheory.QuillenFiniteField.ModPrimeDuality

/-! ### 1. Field Cohomology–Homology Duality -/

section FieldCohomologyDuality

universe w

/-- Over a field `k`, a linear map `f : V →ₗ[k] W` is bijective if and only if its dual transpose
`Module.Dual.transpose f : Dual k W →ₗ[k] Dual k V` is bijective (with no finite-dimensionality
hypothesis) (`\label{prop:hw-duality}`). -/
theorem bijective_of_bijective_dual_transpose {k : Type w} [Field k]
    {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (h : Function.Bijective (Module.Dual.transpose (R := k) f)) :
    Function.Bijective f := by
  have exists_dual_eq_one : ∀ {U : Type w} [AddCommGroup U] [Module k U] {u : U}, u ≠ 0 →
      ∃ φ : Module.Dual k U, φ u = 1 := by
    intro U _ _ u hu
    let s : Submodule k U := Submodule.span k ({u} : Set U)
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl s
    let p : U →ₗ[k] s := Submodule.projectionOnto s Q hQ
    let f₀ : k →ₗ[k] s := LinearMap.codRestrict s (LinearMap.toSpanSingleton k U u) fun c ↦
      Submodule.smul_mem s c (Submodule.subset_span (Set.mem_singleton u))
    have hf₀_bij : Function.Bijective f₀ := by
      refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
      · have h1 : c₁ • u = c₂ • u := congrArg Subtype.val h
        have h2 : (c₁ - c₂) • u = 0 := by
          rw [sub_smul, h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hu)
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
        exact ⟨c, Subtype.ext hc⟩
    let e : k ≃ₗ[k] s := LinearEquiv.ofBijective f₀ hf₀_bij
    refine ⟨e.symm.toLinearMap.comp p, ?_⟩
    have hpu : p u = ⟨u, Submodule.subset_span (Set.mem_singleton u)⟩ :=
      Submodule.projectionOnto_apply_left hQ ⟨u, Submodule.subset_span (Set.mem_singleton u)⟩
    have he1 : e 1 = ⟨u, Submodule.subset_span (Set.mem_singleton u)⟩ :=
      Subtype.ext (one_smul k u)
    rw [LinearMap.comp_apply, hpu, ← he1, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    obtain ⟨φ, hφ⟩ := exists_dual_eq_one hv0
    obtain ⟨ψ, hψ⟩ := h.2 φ
    have h0 : φ v = 0 := by
      rw [← hψ, Module.Dual.transpose_apply, LinearMap.comp_apply, hv, map_zero]
    exact one_ne_zero (hφ.symm.trans h0)
  · intro w
    by_contra hw
    have hw' : w ∉ LinearMap.range f := fun ⟨v, hv⟩ ↦ hw ⟨v, hv⟩
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f)
    let pQ : W →ₗ[k] Q := Submodule.projectionOnto Q (LinearMap.range f) hQ.symm
    have hpQ_w : pQ w ≠ 0 := by
      intro hp0
      have hker : w ∈ LinearMap.ker pQ := hp0
      rw [Submodule.ker_projectionOnto] at hker
      exact hw' hker
    obtain ⟨α, hα⟩ := exists_dual_eq_one hpQ_w
    let ψ : Module.Dual k W := α.comp pQ
    have htr : Module.Dual.transpose (R := k) f ψ = 0 := by
      ext v
      simp only [Module.Dual.transpose_apply, LinearMap.comp_apply, LinearMap.zero_apply, ψ]
      have hfv : pQ (f v) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto]
        exact LinearMap.mem_range_self f v
      rw [hfv, map_zero]
    have hψ0 : ψ = 0 := h.1 (htr.trans (map_zero _).symm)
    have h1 : ψ w = 1 := hα
    rw [hψ0, LinearMap.zero_apply] at h1
    exact zero_ne_one h1

/-- Over any field `k`, if `f : X ⟶ Y` induces an isomorphism on degree-`n` singular cohomology
`H^n(-; k)`, then it induces an isomorphism on degree-`n` singular homology `H_n(-; k)`
(`\label{prop:hw-duality}`). -/
theorem isIso_singularHomologyMap_of_isIso_singularCohomologyMap {k : Type w} [Field k]
    {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (hCoh : IsIso (TopCat.singularCohomologyMap
      (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) f n)) :
    IsIso (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map f) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine bijective_of_bijective_dual_transpose
    (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map f).hom ?_
  have hbijCoh : Function.Bijective (TopCat.singularCohomologyMap
      (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) f n) :=
    (ConcreteCategory.isIso_iff_bijective _).1 hCoh
  have hcomp : Module.Dual.transpose (R := k)
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map f).hom =
      (X.singularCohomologyDualEquiv (k := k) n) ∘
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          f n) ∘
        (Y.singularCohomologyDualEquiv (k := k) n).symm := by
    funext φ
    simp only [Function.comp_apply]
    rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap, LinearEquiv.apply_symm_apply]
  change Function.Bijective (⇑(Module.Dual.transpose (R := k)
    (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map f).hom))
  rw [hcomp]
  exact (X.singularCohomologyDualEquiv n).bijective.comp
    (hbijCoh.comp (Y.singularCohomologyDualEquiv n).symm.bijective)

private def singularHomologyRestrictZModIso (ℓ : ℕ) (n : ℕ) :
    (singularHomologyFunctor.{0} (ModuleCat.{0} (ZMod ℓ)) n).obj
        (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) ⋙
      ModuleCat.restrictScalars.{0} (algebraMap ℤ (ZMod ℓ)) ≅
    (singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ZMod ℓ)) :=
  Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{0} (algebraMap ℤ (ZMod ℓ)))
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) n ≪≫
    (singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) n).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod ℓ) (ZMod ℓ))

/-- For any prime `ℓ`, a degree-`n` mod-`ℓ` singular cohomology isomorphism induces an isomorphism
on degree-`n` singular homology with `ℤ`-module coefficients `ZMod ℓ`
(`\label{prop:hw-duality}`). -/
theorem isIso_singularHomologyMap_zmodInt_of_cohomology {ℓ : ℕ} [Fact ℓ.Prime]
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (hCoh : IsIso (TopCat.singularCohomologyMap
      (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (k := ZMod ℓ)
      (M := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) f n)) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ZMod ℓ))).map f) := by
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} (ZMod ℓ)) n).obj
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ))).map f) :=
    isIso_singularHomologyMap_of_isIso_singularCohomologyMap f n hCoh
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} (ZMod ℓ)) n).obj
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) ⋙
      ModuleCat.restrictScalars.{0} (algebraMap ℤ (ZMod ℓ))).map f) :=
    Functor.map_isIso (ModuleCat.restrictScalars.{0} (algebraMap ℤ (ZMod ℓ))) _
  let natIso := singularHomologyRestrictZModIso ℓ n
  rw [← NatIso.naturality_1 natIso f]
  infer_instance

end FieldCohomologyDuality

/-! ### 2. Mod-`ℓ` Cohomology + Char-`p` Vanishing → Integral Homology Equivalence -/

section ModPrimeIntegralEquiv

/-- **Nakayama Torsion Criterion**: a finitely generated abelian group `A` on which multiplication
by a prime `p` is surjective is a torsion abelian group (`\label{lem:hw-nakayama}`). -/
theorem isAddTorsion_of_fg_of_prime_surjective {A : Type*} [AddCommGroup A]
    (hFG : AddGroup.FG A) {p : ℕ} (hp : p.Prime)
    (hSurj : Function.Surjective (fun a : A ↦ p • a)) : IsAddTorsion A := by
  have hFin : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr hFG
  have hTopFG : (⊤ : Submodule ℤ A).FG := Module.Finite.fg_top
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hLe : (⊤ : Submodule ℤ A) ≤ I • (⊤ : Submodule ℤ A) := by
    intro a _
    obtain ⟨b, rfl⟩ := hSurj a
    have hpMem : (p : ℤ) ∈ I := Ideal.subset_span (Set.mem_singleton (p : ℤ))
    have hsmul : p • b = (p : ℤ) • b := (natCast_zsmul b p).symm
    dsimp only
    rw [hsmul]
    exact Submodule.smul_mem_smul hpMem Submodule.mem_top
  obtain ⟨r, hrI, hrAnn⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I ⊤ hTopFG hLe
  have hrNe : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_sub] at hrI
    have hdvd : (p : ℤ) ∣ (-1 : ℤ) := Ideal.mem_span_singleton.mp hrI
    have hnat : p ∣ 1 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using this
    exact hp.not_dvd_one hnat
  intro a
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨r.natAbs, Int.natAbs_pos.mpr hrNe, ?_⟩
  have hzero : r • a = 0 := hrAnn a Submodule.mem_top
  rcases Int.natAbs_eq r with hr | hr
  · rw [← natCast_zsmul, ← hr, hzero]
  · have hneg : (r.natAbs : ℤ) = -r := by omega
    rw [← natCast_zsmul, hneg, neg_zsmul, hzero, neg_zero]

private abbrev zmodCoeffSeq (ℓ : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk ((ℓ : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
    (ModuleCat.ofHom (Int.castAddHom (ZMod ℓ)).toIntLinearMap)
    (by
      ext
      simp)

private lemma zmodCoeffSeq_shortExact (ℓ : ℕ) [NeZero ℓ] :
    (zmodCoeffSeq ℓ).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro a
    constructor
    · intro ha
      obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a ℓ).mp ha
      exact ⟨b, by simpa [zmodCoeffSeq] using hb.symm⟩
    · rintro ⟨b, rfl⟩
      simp [zmodCoeffSeq]
  · intro a b hab
    simpa [zmodCoeffSeq, NeZero.ne ℓ] using hab
  · intro a
    exact ZMod.intCast_surjective a

/-- If `X : TopCat.{0}` has finitely generated `H_n(X; ℤ)` and vanishing `H_n(X; ZMod p)` for a
prime `p`, then `H_n(X; ℤ)` is torsion (`\label{lem:hw-nakayama}`). -/
theorem isAddTorsion_of_fg_of_isZero_singularHomology_zmod (X : TopCat.{0}) {p : ℕ}
    (hp : p.Prime) (n : ℕ)
    (hFG : AddGroup.FG (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).obj X))
    (hZero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ZMod p))).obj X)) :
    IsAddTorsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).obj X) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hSE := (zmodCoeffSeq_shortExact p).map_simplicialChains (TopCat.toSSet.obj X)
  have hEx := hSE.homology_exact₂ n
  have hg0 : HomologicalComplex.homologyMap
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (zmodCoeffSeq p).g).app
        (TopCat.toSSet.obj X)) n = 0 :=
    hZero.eq_of_tgt _ _
  have hEpi : Epi (HomologicalComplex.homologyMap
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (zmodCoeffSeq p).f).app
        (TopCat.toSSet.obj X)) n) :=
    hEx.epi_f hg0
  have hSurjMap := (ModuleCat.epi_iff_surjective _).mp hEpi
  have hEq : (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (zmodCoeffSeq p).f).app
      (TopCat.toSSet.obj X)) =
      (p : ℤ) • 𝟙 (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.toSSet.obj X)) := by
    refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
    refine Limits.Sigma.hom_ext _ _ fun σ ↦ ?_
    have hMap : Sigma.ι (fun _ ↦ ModuleCat.of ℤ ℤ) σ ≫
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (zmodCoeffSeq p).f).app
          (TopCat.toSSet.obj X)).f k =
        (zmodCoeffSeq p).f ≫ Sigma.ι (fun _ ↦ ModuleCat.of ℤ ℤ) σ := by
      simp [SSet.chainComplexFunctor]
    rw [hMap]
    change ((p : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) ≫ Sigma.ι (fun _ ↦ ModuleCat.of ℤ ℤ) σ =
      Sigma.ι (fun _ ↦ ModuleCat.of ℤ ℤ) σ ≫ ((p : ℤ) • 𝟙 _)
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp]
    exact congrArg ((p : ℤ) • ·) (Category.comp_id _).symm
  refine isAddTorsion_of_fg_of_prime_surjective hFG hp fun a ↦ ?_
  obtain ⟨b, hb⟩ := hSurjMap a
  refine ⟨b, ?_⟩
  have hsm : HomologicalComplex.homologyMap
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (zmodCoeffSeq p).f).app
        (TopCat.toSSet.obj X)) n = (p : ℤ) • 𝟙 _ := by
    rw [hEq]
    change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) _ n).map ((p : ℤ) • 𝟙 _) = _
    rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]
    rfl
  rw [← hb, hsm]
  change p • b = (p : ℤ) • b
  rw [natCast_zsmul]

private lemma subsingleton_of_isAddTorsion_of_prime_nsmul_injective {A : Type*} [AddCommGroup A]
    (hTor : IsAddTorsion A)
    (hInj : ∀ ℓ : ℕ, ℓ.Prime → Function.Injective (fun a : A ↦ ℓ • a)) : Subsingleton A := by
  refine subsingleton_of_forall_eq 0 fun a ↦ ?_
  by_contra ha
  have hPos : 0 < addOrderOf a := addOrderOf_pos_iff.mpr (hTor a)
  have hNe1 : addOrderOf a ≠ 1 := fun h1 ↦ ha (by
    have h := addOrderOf_nsmul_eq_zero (x := a)
    rwa [h1, one_nsmul] at h)
  obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hNe1
  obtain ⟨k, hk⟩ := hℓdvd
  have hka : k • a ≠ 0 := fun h0 ↦ by
    have hdvd : addOrderOf a ∣ k := addOrderOf_dvd_of_nsmul_eq_zero h0
    have hkpos : 0 < k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [mul_zero] at hk
        exact False.elim (hPos.ne' hk)
      · exact Nat.pos_of_ne_zero hk0
    have hle : addOrderOf a ≤ k := Nat.le_of_dvd hkpos hdvd
    have h1 : 2 ≤ ℓ := hℓ.two_le
    nlinarith
  have hℓk : ℓ • (k • a) = ℓ • (0 : A) := by
    rw [smul_zero, ← mul_nsmul', ← hk, addOrderOf_nsmul_eq_zero]
  exact hka (hInj ℓ hℓ hℓk)

private lemma isAddTorsion_of_exact_between_torsion {A B C : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C)
    (hex : g.ker ≤ f.range) (hA : IsAddTorsion A) (hC : IsAddTorsion C) : IsAddTorsion B := by
  intro b
  obtain ⟨k, hkpos, hkb⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hC (g b))
  have hmem : k • b ∈ f.range := hex (by rw [AddMonoidHom.mem_ker, map_nsmul, hkb])
  obtain ⟨a, ha⟩ := hmem
  obtain ⟨m, hmpos, hma⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hA a)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * k, Nat.mul_pos hmpos hkpos, by
    rw [mul_nsmul', ← ha, ← map_nsmul, hma, map_zero]⟩

private lemma isZero_mappingCylinder_zmod {X Y : TopCat.{0}} (f : X ⟶ Y) (ℓ n : ℕ)
    (hIso : ∀ k : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ZMod ℓ))).map f)) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (MappingCylinder f.hom))
      (Set.range (MappingCylinder.incl f.hom))).singularHomology
      (ModuleCat.of ℤ (ZMod ℓ)) n) := by
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod ℓ)
  let H := fun k ↦ (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj M
  let P : TopPair.{0} := TopPair.ofSubset (X := TopCat.of (MappingCylinder f.hom))
    (Set.range (MappingCylinder.incl f.hom))
  let ψ := MappingCylinder.inclHomeomorph f.hom
  let ψHom : X ⟶ P.snd := TopCat.ofHom (ψ : C(X, Set.range (MappingCylinder.incl f.hom)))
  let projHom : P.fst ⟶ Y := TopCat.ofHom (MappingCylinder.proj f.hom)
  have hψ_iso (k : ℕ) : IsIso ((H k).map ψHom) :=
    (ψ.toHomotopyEquiv.isWeakHomotopyEquivalence).isIso_singularHomologyMap M k
  have hproj_iso (k : ℕ) : IsIso ((H k).map projHom) :=
    (MappingCylinder.homotopyEquiv_toFun (f := f.hom) ▸
      (MappingCylinder.homotopyEquiv f.hom).isWeakHomotopyEquivalence).isIso_singularHomologyMap M k
  have hfac (k : ℕ) : (H k).map f = (H k).map ψHom ≫ (H k).map P.map ≫ (H k).map projHom := by
    have hcomp : ψHom ≫ P.map ≫ projHom = f := by
      ext x
      exact DFunLike.congr_fun
        (MappingCylinder.proj_comp_subtypeVal_comp_inclHomeomorph (f := f.hom)) x
    rw [← hcomp, Functor.map_comp, Functor.map_comp]
  have hPmap_iso (k : ℕ) : IsIso ((H k).map P.map) := by
    have _ := hIso k
    have _ := hψ_iso k
    have _ := hproj_iso k
    have hEq : (H k).map P.map = inv ((H k).map ψHom) ≫ (H k).map f ≫ inv ((H k).map projHom) := by
      simp [hfac]
    rw [hEq]
    infer_instance
  cases n with
  | zero =>
    have _ : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) M 0) :=
      @IsIso.epi_of_iso _ _ _ _ _ (hPmap_iso 0)
    exact P.isZero_singularHomology_zero_of_epi M inferInstance
  | succ m =>
    have _ : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) M (m + 1)) :=
      @IsIso.epi_of_iso _ _ _ _ _ (hPmap_iso (m + 1))
    have _ : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) M m) :=
      @IsIso.mono_of_iso _ _ _ _ _ (hPmap_iso m)
    have hπ0 : P.singularHomologyπ M (m + 1) = 0 :=
      (cancel_epi (SSet.homologyMap (TopCat.toSSet.map P.map) M (m + 1))).1 <|
        (P.homologyMap_comp_singularHomologyπ M (m + 1)).trans Limits.comp_zero.symm
    have hδ0 : P.singularHomologyδ M (m + 1) m rfl = 0 :=
      (cancel_mono (SSet.homologyMap (TopCat.toSSet.map P.map) M m)).1 <|
        (P.singularHomologyδ_comp M (m + 1) m rfl).trans Limits.zero_comp.symm
    have _ : Mono (P.singularHomologyδ M (m + 1) m rfl) :=
      (P.singularHomology_exact_relative M (m + 1) m rfl).mono_g hπ0
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (P.singularHomologyδ M (m + 1) m rfl)).1
    rw [Category.id_comp, Limits.zero_comp, hδ0]

private abbrev topPairZModShortComplex (P : TopPair.{0}) (ℓ : ℕ) :
    ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  let Q := TopPair.toSSetPair.obj P
  let S := zmodCoeffSeq ℓ
  ShortComplex.mk
    (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.f).app Q)
    (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.g).app Q)
    (by
      apply (cancel_epi (Q.chainComplexπ S.X₁)).1
      have hπf : Q.chainComplexπ S.X₁ ≫
          ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.f).app Q =
          ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.f).app Q.right ≫
            Q.chainComplexπ S.X₂ :=
        (congrArg (fun η ↦ η.app Q)
          ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).naturality S.f)).symm
      have hπg : Q.chainComplexπ S.X₂ ≫
          ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.g).app Q =
          ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.g).app Q.right ≫
            Q.chainComplexπ S.X₃ :=
        (congrArg (fun η ↦ η.app Q)
          ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).naturality S.g)).symm
      have hfgR : ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.f).app Q.right ≫
          ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.g).app Q.right = 0 :=
        (S.map ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).flip.obj Q.right)).zero
      change Q.chainComplexπ S.X₁ ≫
          (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.f).app Q ≫
            ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.g).app Q) =
        Q.chainComplexπ S.X₁ ≫ 0
      rw [← Category.assoc, hπf, Category.assoc, hπg, ← Category.assoc, hfgR, zero_comp, comp_zero])

private lemma shortExact_topPair_zmodCoefficientSequence (P : TopPair.{0}) (ℓ : ℕ) [NeZero ℓ] :
    (topPairZModShortComplex P ℓ).ShortExact := by
  classical
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let Q := TopPair.toSSetPair.obj P
  let ι : Q.left.obj (Opposite.op (SimplexCategory.mk n)) →
      Q.right.obj (Opposite.op (SimplexCategory.mk n)) := Q.hom.app _
  have hι_inj : Function.Injective ι :=
    (mono_iff_injective (Q.hom.app (Opposite.op (SimplexCategory.mk n)))).mp inferInstance
  let S := zmodCoeffSeq ℓ
  let retr (R : ModuleCat.{0} ℤ) :
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R).obj Q.right).X n ⟶
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R).obj Q.left).X n :=
    Sigma.desc fun σ ↦
      if h : ∃ τ, ι τ = σ then Sigma.ι (fun _ ↦ R) h.choose else 0
  have hRetr_sec (R : ModuleCat.{0} ℤ) :
      (SSet.chainComplexMap Q.hom R).f n ≫ retr R = 𝟙 _ := by
    refine Limits.Sigma.hom_ext _ _ fun τ ↦ ?_
    change Sigma.ι (fun _ ↦ R) τ ≫ (SSet.chainComplexMap Q.hom R).f n ≫ retr R =
      Sigma.ι (fun _ ↦ R) τ ≫ 𝟙 _
    have hMap : Sigma.ι (fun _ ↦ R) τ ≫ (SSet.chainComplexMap Q.hom R).f n =
        Sigma.ι (fun _ ↦ R) (ι τ) :=
      SSet.ι_chainComplexMap_f (X := Q.left) (Y := Q.right) (f := Q.hom) (R := R) τ
    rw [← Category.assoc, hMap, Category.comp_id]
    simp only [retr, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app]
    have hmem : ∃ a, ι a = ι τ := ⟨τ, rfl⟩
    rw [dite_eq_left hmem, hι_inj hmem.choose_spec]
    rfl
  have hRetr_nat {R₁ R₂ : ModuleCat.{0} ℤ} (g : R₁ ⟶ R₂) :
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map g).app Q.right).f n ≫ retr R₂ =
        retr R₁ ≫ (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map g).app Q.left).f n := by
    refine Limits.Sigma.hom_ext _ _ fun σ ↦ ?_
    change (Sigma.ι _ σ ≫ (((SSet.chainComplexFunctor _).map g).app Q.right).f n) ≫ retr R₂ =
      (Sigma.ι _ σ ≫ retr R₁) ≫ (((SSet.chainComplexFunctor _).map g).app Q.left).f n
    have hMapR : ∀ (A : SSet.{0}) (x : A.obj (Opposite.op (SimplexCategory.mk n))),
        Sigma.ι (fun _ ↦ R₁) x ≫ (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map g).app A).f n =
          g ≫ Sigma.ι (fun _ ↦ R₂) x := fun A x ↦ by
      simp [SSet.chainComplexFunctor]
    rw [hMapR Q.right σ, Category.assoc]
    simp only [retr, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app]
    split_ifs with h
    · rw [hMapR Q.left h.choose]
    · simp
  let split (R : ModuleCat.{0} ℤ) :
      (Q.chainComplex R).X n ⟶
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R).obj Q.right).X n :=
    (Q.isColimitCokernelCoforkChainComplexX R n).desc
      (CokernelCofork.ofπ (𝟙 _ - retr R ≫ (SSet.chainComplexMap Q.hom R).f n) (by
        rw [Preadditive.comp_sub]
        change (SSet.chainComplexMap Q.hom R).f n ≫ 𝟙 _ -
          (SSet.chainComplexMap Q.hom R).f n ≫ retr R ≫ (SSet.chainComplexMap Q.hom R).f n = 0
        rw [Category.comp_id, ← Category.assoc, hRetr_sec R, Category.id_comp, sub_self]))
  have hπSplit (R : ModuleCat.{0} ℤ) :
      (Q.chainComplexπ R).f n ≫ split R =
        𝟙 _ - retr R ≫ (SSet.chainComplexMap Q.hom R).f n :=
    (Q.isColimitCokernelCoforkChainComplexX R n).fac _ WalkingParallelPair.one
  have hSplit_sec (R : ModuleCat.{0} ℤ) : split R ≫ (Q.chainComplexπ R).f n = 𝟙 _ := by
    apply (cancel_epi ((Q.chainComplexπ R).f n)).1
    rw [← Category.assoc, hπSplit R, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      Q.chainComplex_condition_f R n, comp_zero, sub_zero, Category.comp_id]
  have hπNatFn : ∀ {R₁ R₂ : ModuleCat.{0} ℤ} (g : R₁ ⟶ R₂),
      (Q.chainComplexπ R₁).f n ≫
          (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map g).app Q).f n =
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map g).app Q.right).f n ≫
          (Q.chainComplexπ R₂).f n := fun g ↦
    (congrArg (fun φ ↦ φ.f n)
      (congrArg (fun η ↦ η.app Q)
        ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).naturality g))).symm
  have hSplit_nat {R₁ R₂ : ModuleCat.{0} ℤ} (g : R₁ ⟶ R₂) :
      (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map g).app Q).f n ≫ split R₂ =
        split R₁ ≫ (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map g).app Q.right).f n := by
    apply (cancel_epi ((Q.chainComplexπ R₁).f n)).1
    have hMapNat : (SSet.chainComplexMap Q.hom R₁).f n ≫
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map g).app Q.right).f n =
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map g).app Q.left).f n ≫
          (SSet.chainComplexMap Q.hom R₂).f n := by
      refine Limits.Sigma.hom_ext _ _ fun τ ↦ ?_
      change Sigma.ι (fun _ ↦ R₁) τ ≫ (SSet.chainComplexMap Q.hom R₁).f n ≫ _ =
        Sigma.ι (fun _ ↦ R₁) τ ≫ _ ≫ (SSet.chainComplexMap Q.hom R₂).f n
      have hMapR : ∀ (A : SSet.{0}) (x : A.obj (Opposite.op (SimplexCategory.mk n))),
          Sigma.ι (fun _ ↦ R₁) x ≫
              (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map g).app A).f n =
            g ≫ Sigma.ι (fun _ ↦ R₂) x := fun A x ↦ by
        simp [SSet.chainComplexFunctor]
      have hMap1 : Sigma.ι (fun _ ↦ R₁) τ ≫ (SSet.chainComplexMap Q.hom R₁).f n =
          Sigma.ι (fun _ ↦ R₁) (ι τ) :=
        SSet.ι_chainComplexMap_f (X := Q.left) (Y := Q.right) (f := Q.hom) (R := R₁) τ
      have hMap2 : Sigma.ι (fun _ ↦ R₂) τ ≫ (SSet.chainComplexMap Q.hom R₂).f n =
          Sigma.ι (fun _ ↦ R₂) (ι τ) :=
        SSet.ι_chainComplexMap_f (X := Q.left) (Y := Q.right) (f := Q.hom) (R := R₂) τ
      rw [← Category.assoc, hMap1, hMapR Q.right (ι τ), ← Category.assoc]
      have hMapL : Sigma.ι (fun _ ↦ R₁) τ ≫
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map g).app Q.left).f n =
          g ≫ Sigma.ι (fun _ ↦ R₂) τ := hMapR Q.left τ
      rw [hMapL, Category.assoc, hMap2]
    rw [← Category.assoc, hπNatFn g, Category.assoc, hπSplit R₂, ← Category.assoc, hπSplit R₁,
      Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
      ← Category.assoc, hRetr_nat g, Category.assoc, Category.assoc, hMapNat]
  have hFstSE : ((S.map ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).flip.obj Q.right)).map
      (HomologicalComplex.eval _ _ n)).ShortExact :=
    ((zmodCoeffSeq_shortExact ℓ).map_simplicialChains Q.right).map_of_exact
      (HomologicalComplex.eval _ _ n)
  let T := (topPairZModShortComplex P ℓ).map (HomologicalComplex.eval _ _ n)
  have hMonoF : Mono T.f := by
    have _ : Mono ((((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.f).app Q.right).f n) :=
      hFstSE.mono_f
    have hfac : T.f ≫ split S.X₂ =
        split S.X₁ ≫ (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.f).app Q.right).f n :=
      hSplit_nat S.f
    have _ : IsSplitMono (split S.X₁) := ⟨⟨(Q.chainComplexπ S.X₁).f n, hSplit_sec S.X₁⟩⟩
    have _ : Mono (T.f ≫ split S.X₂) := by
      rw [hfac]
      infer_instance
    exact mono_of_mono T.f (split S.X₂)
  have hEpiG : Epi T.g := by
    have _ : Epi ((((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.g).app Q.right).f n) :=
      hFstSE.epi_g
    have _ : Epi ((Q.chainComplexπ S.X₃).f n) := inferInstance
    have _ : Epi ((Q.chainComplexπ S.X₂).f n ≫ T.g) := by
      change Epi ((Q.chainComplexπ S.X₂).f n ≫
        (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.g).app Q).f n)
      rw [hπNatFn S.g]
      infer_instance
    exact epi_of_epi ((Q.chainComplexπ S.X₂).f n) T.g
  refine ShortComplex.ShortExact.mk ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  have hy' : ((((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.g).app Q.right).f n)
      (split S.X₂ y) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← hSplit_nat S.g, ConcreteCategory.comp_apply,
      show (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.g).app Q).f n y = 0 from hy,
      map_zero]
  obtain ⟨x', hx'⟩ := (ShortComplex.moduleCat_exact_iff _).mp hFstSE.exact (split S.X₂ y) hy'
  change (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.f).app Q.right).f n x' =
    split S.X₂ y at hx'
  refine ⟨(Q.chainComplexπ S.X₁).f n x', ?_⟩
  change (((Q.chainComplexπ S.X₁).f n ≫
      (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map S.f).app Q).f n) x') = y
  rw [hπNatFn S.f, ConcreteCategory.comp_apply, hx', ← ConcreteCategory.comp_apply, hSplit_sec S.X₂]
  rfl

theorem isIso_singularHomology_zero_pathConnected {X Y : TopCat.{0}}
    [PathConnectedSpace X] [PathConnectedSpace Y] (M : ModuleCat.{0} ℤ) (f : X ⟶ Y) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj M).map f) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hεX : IsIso (X.singularHomology₀ε M) :=
    ⟨⟨TauCeti.singularHomology₀Section M x₀,
      TauCeti.singularHomology₀ε_singularHomology₀Section M x₀,
      TauCeti.singularHomology₀Section_singularHomology₀ε M x₀⟩⟩
  have _ : IsIso (Y.singularHomology₀ε M) :=
    ⟨⟨TauCeti.singularHomology₀Section M (f x₀),
      TauCeti.singularHomology₀ε_singularHomology₀Section M (f x₀),
      TauCeti.singularHomology₀Section_singularHomology₀ε M (f x₀)⟩⟩
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj M).map f ≫
      Y.singularHomology₀ε M) := by
    rw [TauCeti.singularHomologyMap_singularHomology₀ε]
    exact hεX
  exact IsIso.of_isIso_comp_right _ (Y.singularHomology₀ε M)

/-- **Path-Connected Torsion Mod-`ℓ` Integral Homology Criterion**: for any path-connected spaces
`X, Y : TopCat.{0}` (no simple-connectivity hypothesis) with torsion positive-degree integral
homology, a map `f : X ⟶ Y` inducing isomorphisms on `H_k(-
ZMod ℓ)` for every prime `ℓ` and
degree `k` induces isomorphisms on `H_n(-
ℤ)` for all `n` (`\label{thm:hw-mod-int}`). -/
theorem isIso_singularHomologyMap_int_of_torsion_modPrime
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    (hTorX : ∀ k : ℕ, IsAddTorsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj X))
    (hTorY : ∀ k : ℕ, IsAddTorsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj Y))
    (f : X ⟶ Y)
    (hMod : ∀ (ℓ : ℕ), ℓ.Prime → ∀ k : ℕ,
      IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ZMod ℓ))).map f)) :
    ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map f) := by
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let P : TopPair.{0} := TopPair.ofSubset (X := TopCat.of (MappingCylinder f.hom))
    (Set.range (MappingCylinder.incl f.hom))
  let ψ := MappingCylinder.inclHomeomorph f.hom
  let ψHom : X ⟶ P.snd := TopCat.ofHom (ψ : C(X, Set.range (MappingCylinder.incl f.hom)))
  let projHom : P.fst ⟶ Y := TopCat.ofHom (MappingCylinder.proj f.hom)
  have hψ_iso (k : ℕ) : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Z).map ψHom) :=
    (ψ.toHomotopyEquiv.isWeakHomotopyEquivalence).isIso_singularHomologyMap Z k
  have hproj_iso (k : ℕ) :
      IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Z).map projHom) :=
    (MappingCylinder.homotopyEquiv_toFun (f := f.hom) ▸
      (MappingCylinder.homotopyEquiv f.hom).isWeakHomotopyEquivalence).isIso_singularHomologyMap Z k
  have hfac (k : ℕ) : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Z).map f =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Z).map ψHom ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Z).map P.map ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Z).map projHom := by
    have hcomp : ψHom ≫ P.map ≫ projHom = f := by
      ext x
      exact DFunLike.congr_fun
        (MappingCylinder.proj_comp_subtypeVal_comp_inclHomeomorph (f := f.hom)) x
    rw [← hcomp, Functor.map_comp, Functor.map_comp]
  have hIso0 : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj Z).map f) :=
    isIso_singularHomology_zero_pathConnected Z f
  have hPmap0 : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj Z).map P.map) := by
    have _ := hψ_iso 0
    have _ := hproj_iso 0
    have hEq : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj Z).map P.map =
        inv (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj Z).map ψHom) ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj Z).map f ≫
            inv (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj Z).map projHom) := by
      simp [hfac]
    rw [hEq]
    infer_instance
  have hTorRel : ∀ n : ℕ, IsAddTorsion (P.singularHomology (C := ModuleCat.{0} ℤ) Z n) := fun n ↦ by
    cases n with
    | zero =>
      have _ : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) Z 0) :=
        @IsIso.epi_of_iso _ _ _ _ _ hPmap0
      have h0 : IsZero (P.singularHomology Z 0) :=
        P.isZero_singularHomology_zero_of_epi Z inferInstance
      have _ := ModuleCat.isZero_iff_subsingleton.mp h0
      exact fun x ↦ by
        rw [Subsingleton.elim x 0]
        exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, nsmul_zero 1⟩
    | succ m =>
      have hTorFst : IsAddTorsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Z).obj
          P.fst) := by
        have _ := hproj_iso (m + 1)
        exact IsAddTorsion.of_surjective
          (f := (inv (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Z).map
            projHom)).hom.toAddMonoidHom)
          (ConcreteCategory.bijective_of_isIso
            (inv (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Z).map projHom))).2
          (hTorY m)
      cases m with
      | zero =>
        have _ : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) Z 0) :=
          @IsIso.mono_of_iso _ _ _ _ _ hPmap0
        have hδ0 : P.singularHomologyδ Z 1 0 rfl = 0 :=
          (cancel_mono (SSet.homologyMap (TopCat.toSSet.map P.map) Z 0)).1 <|
            (P.singularHomologyδ_comp Z 1 0 rfl).trans Limits.zero_comp.symm
        have hEpi : Epi (P.singularHomologyπ Z 1) :=
          (P.singularHomology_exact_relative Z 1 0 rfl).epi_f hδ0
        exact IsAddTorsion.of_surjective (f := (P.singularHomologyπ Z 1).hom.toAddMonoidHom)
          ((ModuleCat.epi_iff_surjective _).mp hEpi) hTorFst
      | succ k =>
        have hTorSnd : IsAddTorsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj Z).obj
            P.snd) := by
          have _ := hψ_iso (k + 1)
          exact IsAddTorsion.of_surjective
            (f := (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj Z).map
              ψHom).hom.toAddMonoidHom)
            (ConcreteCategory.bijective_of_isIso
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj Z).map ψHom)).2
            (hTorX k)
        refine isAddTorsion_of_exact_between_torsion
          (P.singularHomologyπ Z (k + 2)).hom.toAddMonoidHom
          (P.singularHomologyδ Z (k + 2) (k + 1) rfl).hom.toAddMonoidHom ?_ hTorFst hTorSnd
        intro x hx
        exact (ShortComplex.moduleCat_exact_iff _).mp
          (P.singularHomology_exact_relative Z (k + 2) (k + 1) rfl) x hx
  have hInjPrime : ∀ (n ℓ : ℕ), ℓ.Prime →
      Function.Injective (fun a : P.singularHomology (C := ModuleCat.{0} ℤ) Z n ↦ ℓ • a) :=
      fun n ℓ hℓ ↦ by
    have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have hSE := shortExact_topPair_zmodCoefficientSequence P ℓ
    have hZeroMod : IsZero (P.singularHomology (ModuleCat.of ℤ (ZMod ℓ)) (n + 1)) :=
      isZero_mappingCylinder_zmod f ℓ (n + 1) (hMod ℓ hℓ)
    have hEx := hSE.homology_exact₁ (n + 1) n rfl
    have hδ0 : hSE.δ (n + 1) n rfl = 0 := hZeroMod.eq_of_src _ _
    have hMono : Mono (HomologicalComplex.homologyMap (topPairZModShortComplex P ℓ).f n) :=
      hEx.mono_g hδ0
    have hInj := (ModuleCat.mono_iff_injective _).mp hMono
    have hEqSmul : ∀ a : P.singularHomology (C := ModuleCat.{0} ℤ) Z n,
        (HomologicalComplex.homologyMap (topPairZModShortComplex P ℓ).f n) a = ℓ • a := fun a ↦ by
      have hmap : (topPairZModShortComplex P ℓ).f = (ℓ : ℤ) • 𝟙 (P.singularChainComplex Z) := by
        let Q := TopPair.toSSetPair.obj P
        apply (cancel_epi (Q.chainComplexπ Z)).1
        refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
        have hπf : Q.chainComplexπ Z ≫
            ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map (zmodCoeffSeq ℓ).f).app Q =
            ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (zmodCoeffSeq ℓ).f).app Q.right ≫
              Q.chainComplexπ Z :=
          (congrArg (fun η ↦ η.app Q)
            ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).naturality
              (zmodCoeffSeq ℓ).f)).symm
        change (Q.chainComplexπ Z ≫
            ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map
              (zmodCoeffSeq ℓ).f).app Q).f k =
          (Q.chainComplexπ Z ≫ ((ℓ : ℤ) • 𝟙 (P.singularChainComplex Z))).f k
        rw [hπf]
        simp only [HomologicalComplex.comp_f, Preadditive.comp_zsmul]
        refine Limits.Sigma.hom_ext _ _ fun σ ↦ ?_
        have hMapR : Sigma.ι (fun _ ↦ Z) σ ≫
            (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map
              (zmodCoeffSeq ℓ).f).app Q.right).f k =
            (zmodCoeffSeq ℓ).f ≫ Sigma.ι (fun _ ↦ Z) σ := by
          simp [SSet.chainComplexFunctor, Z]
        rw [← Category.assoc, hMapR]
        change (((ℓ : ℤ) • 𝟙 Z) ≫ Sigma.ι (fun _ ↦ Z) σ) ≫ (Q.chainComplexπ Z).f k =
          Sigma.ι (fun _ ↦ Z) σ ≫ ((ℓ : ℤ) • (Q.chainComplexπ Z).f k)
        simp
      have hsm : HomologicalComplex.homologyMap (topPairZModShortComplex P ℓ).f n =
          (ℓ : ℤ) • 𝟙 _ := by
        rw [hmap]
        change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) _ n).map ((ℓ : ℤ) • 𝟙 _) = _
        rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]
        rfl
      rw [hsm]
      change (ℓ : ℤ) • a = ℓ • a
      rw [natCast_zsmul]
    intro a b hab
    exact hInj ((hEqSmul a).trans (hab.trans (hEqSmul b).symm))
  have hRelZero : ∀ n : ℕ, IsZero (P.singularHomology Z n) := fun n ↦
    ModuleCat.isZero_iff_subsingleton.mpr
      (subsingleton_of_isAddTorsion_of_prime_nsmul_injective (hTorRel n) (hInjPrime n))
  intro n
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z).map P.map) :=
    P.isIso_homologyMap_map_of_isZero Z (hRelZero (n + 1)) (hRelZero n)
  have _ := hψ_iso n
  have _ := hproj_iso n
  rw [hfac n]
  infer_instance

/-- **Quillen Mod-`ℓ` Cohomology + Char-`p` Vanishing Integral Homology Criterion (Torsion Form)**:
if `X, Y` are path-connected with torsion positive-degree integral homology, vanishing
positive-degree `ZMod p` homology for a prime `p`, and `f` induces mod-`ℓ` singular cohomology
isomorphisms for every prime `ℓ ≠ p` and every degree `k`, then `f` is an integral homology
equivalence (`\label{thm:hw-mod-int}`). -/
theorem isIso_singularHomologyMap_int_of_torsion_modPrime_cohomology
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y] {p : ℕ} (hp : p.Prime)
    (hTorX : ∀ k : ℕ, IsAddTorsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj X))
    (hTorY : ∀ k : ℕ, IsAddTorsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj Y))
    (hVanX : ∀ k : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ (ZMod p))).obj X))
    (hVanY : ∀ k : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ (ZMod p))).obj Y))
    (f : X ⟶ Y)
    (hCoh : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ∀ k : ℕ,
      IsIso (TopCat.singularCohomologyMap
        (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (k := ZMod ℓ)
        (M := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) f k)) :
    ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map f) := by
  refine isIso_singularHomologyMap_int_of_torsion_modPrime hTorX hTorY f fun ℓ hℓ k ↦ ?_
  by_cases hℓp : ℓ = p
  · subst hℓp
    cases k with
    | zero => exact isIso_singularHomology_zero_pathConnected (ModuleCat.of ℤ (ZMod ℓ)) f
    | succ m => exact (hVanX m).isIso (hVanY m) _
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    exact isIso_singularHomologyMap_zmodInt_of_cohomology f k (hCoh ℓ hℓp k)

/-- **Quillen Mod-`ℓ` Cohomology + Char-`p` Vanishing Integral Homology Criterion (FG Form)**:
same conclusion assuming finitely generated positive-degree integral homology instead of torsion
(torsion is derived unconditionally via Nakayama from vanishing positive-degree `ZMod p` homology)
(`\label{thm:hw-mod-int}`). -/
theorem isIso_singularHomologyMap_int_of_fg_modPrime_cohomology
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y] {p : ℕ} (hp : p.Prime)
    (hFGX : ∀ k : ℕ, AddGroup.FG (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj X))
    (hFGY : ∀ k : ℕ, AddGroup.FG (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj Y))
    (hVanX : ∀ k : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ (ZMod p))).obj X))
    (hVanY : ∀ k : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ (ZMod p))).obj Y))
    (f : X ⟶ Y)
    (hCoh : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ∀ k : ℕ,
      IsIso (TopCat.singularCohomologyMap
        (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (k := ZMod ℓ)
        (M := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) f k)) :
    ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map f) :=
  isIso_singularHomologyMap_int_of_torsion_modPrime_cohomology hp
    (fun k ↦ isAddTorsion_of_fg_of_isZero_singularHomology_zmod X hp (k + 1) (hFGX k) (hVanX k))
    (fun k ↦ isAddTorsion_of_fg_of_isZero_singularHomology_zmod Y hp (k + 1) (hFGY k) (hVanY k))
    hVanX hVanY f hCoh

end ModPrimeIntegralEquiv

end PaperLib.Algebra.KTheory.QuillenFiniteField.ModPrimeDuality
