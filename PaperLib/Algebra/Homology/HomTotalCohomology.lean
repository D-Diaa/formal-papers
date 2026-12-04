/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Homology.HomTotalComplex
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Universal Coefficient Theorem for the Hom Total Cochain Complex

Building on `PaperLib.Algebra.Homology.HomTotalComplex` (`ChainComplex.totHom`,
`ChainComplex.totHomIsoLinearHomComplex`, and `ChainComplex.zeroDiffHomologyIso`), this module
proves the Universal Coefficient Theorem for the Hom total cochain complex `ChainComplex.totHom P Q`
of a `ℤ`-graded chain complex `P` and a `ℤ`-graded cochain complex `Q` of `R`-modules
(Weibel, *An Introduction to Homological Algebra*, Exercise 3.6.3; Mac Lane, *Homology*, Ch. III):

1. **Universal Coefficient Theorem for `Tot(Hom(P, Q))`**
   (`PaperLib.ChainComplex.hom_total_cohomology_shortExact`): whenever every `P_n` and every
   boundary module `d_P(P_n)` is projective, there is a short exact sequence
   `0 → ∏_{p+q=n-1} Ext¹_R(H_p(P), H^q(Q)) → H^n(Tot(Hom(P, Q)))`
   `  → ∏_{p+q=n} Hom_R(H_p(P), H^q(Q)) → 0`
   in `ModuleCat R` for every `n : ℤ`.
2. **Principal ideal domain and projective-homology specializations**:
   - over any principal ideal domain `R` (`[NoZeroDivisors R] [IsPrincipalIdealRing R]`), boundary
     projectivity is automatic from degreewise projectivity of `P`
     (`PaperLib.ChainComplex.hom_total_cohomology_shortExact_of_isPrincipalIdealRing`);
   - when in addition every `H_p(P)` is projective (for instance, over a field), the `Ext¹` product
     vanishes and `H^n(Tot(Hom(P, Q))) ≅ ∏_{p + q = n} Hom_R(H_p(P), H^q(Q))`
     (`PaperLib.ChainComplex.hom_total_cohomology_iso_of_projective_homology`).
3. **Concrete two-term integer resolution**:
   - `PaperLib.ChainComplex.intTwoComplex` defines the two-term free resolution
     `0 → ℤ --(·2)--> ℤ → 0` of `ℤ/2ℤ` with degreewise evaluations and projectivity.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ChainComplex.intTwoComplex`: concrete two-term free resolution `0 → ℤ --(·2)--> ℤ → 0`
  of `ℤ/2ℤ`.

## Main results

* `PaperLib.ChainComplex.hom_total_cohomology_shortExact`: Universal Coefficient Theorem for the Hom
  total cochain complex.
* `PaperLib.ChainComplex.hom_total_cohomology_shortExact_of_isPrincipalIdealRing`: PID
  specialization requiring only degreewise projectivity of `P`.
* `PaperLib.ChainComplex.hom_total_cohomology_iso_of_projective_homology`: isomorphism with the
  `Hom` product when the homology of `P` is projective.
* `PaperLib.ChainComplex.intTwoComplex_X_zero`, `PaperLib.ChainComplex.intTwoComplex_X_one`,
  `PaperLib.ChainComplex.intTwoComplex_d_one_zero`,
  `PaperLib.ChainComplex.intTwoComplex_projective`,
  `PaperLib.ChainComplex.intTwoComplex_d_eq_zero_of_ne_one`: basic term, differential, and
  projectivity API for `PaperLib.ChainComplex.intTwoComplex`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra* (1994), Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, Section 3.6, Exercise 3.6.3, ISBN 0-521-43500-5.
* S. Mac Lane, *Homology* (1995), Classics in Mathematics, Springer-Verlag, Berlin, Chapter III,
  ISBN 3-540-58662-8.
* [H. Cartan and S. Eilenberg, *Homological Algebra*][cartan-eilenberg-1956] (1956), Princeton
  University Press, Princeton, NJ, Ch. V--VI, MR77480.

## Tags

homological algebra, total complex, universal coefficient theorem, Ext, cochain complex
-/

public section

open CategoryTheory Limits

namespace PaperLib.ChainComplex

open _root_.ChainComplex (TotHomObj totHom totHom_d_apply totHomMapLeft totHomMapLeft_f_apply
  totHom_iCycles_comp_d_eq_zero zeroDiffCyclesToProd zeroDiffCyclesToProd_apply
  zeroDiffHomologyToProd homologyπ_comp_zeroDiffHomologyToProd zeroDiffHomologyIso
  zeroDiffHomologyIso_hom)

universe v u

section UniversalCoefficient

variable {R : Type u} [CommRing R]

private lemma up_rel_succ (m : ℤ) : (ComplexShape.up ℤ).Rel m (m + 1) := rfl

private abbrev BObj (P : ChainComplex (ModuleCat.{v} R) ℤ) (p : ℤ) : ModuleCat.{v} R :=
  ModuleCat.of R (LinearMap.range (P.d p (p - 1)).hom)

private def πMap (P : ChainComplex (ModuleCat.{v} R) ℤ) (p : ℤ) : P.X p ⟶ BObj P p :=
  ModuleCat.ofHom (P.d p (p - 1)).hom.rangeRestrict

private instance epi_πMap (P : ChainComplex (ModuleCat.{v} R) ℤ) (p : ℤ) : Epi (πMap P p) :=
  (ModuleCat.epi_iff_surjective _).mpr (LinearMap.surjective_rangeRestrict _)

private def ιMap (P : ChainComplex (ModuleCat.{v} R) ℤ) (p : ℤ) : BObj P p ⟶ P.X (p - 1) :=
  ModuleCat.ofHom (LinearMap.range (P.d p (p - 1)).hom).subtype

private instance mono_ιMap (P : ChainComplex (ModuleCat.{v} R) ℤ) (p : ℤ) : Mono (ιMap P p) :=
  (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective

@[reassoc]
private lemma πMap_comp_ιMap (P : ChainComplex (ModuleCat.{v} R) ℤ) (p : ℤ) :
    πMap P p ≫ ιMap P p = P.d p (p - 1) := by ext x; rfl

private noncomputable def jMapOfEq (P : ChainComplex (ModuleCat.{v} R) ℤ) (n p : ℤ)
    (hn : n - 1 = p) : BObj P n ⟶ P.cycles p := by
  subst hn
  exact P.liftCycles (ιMap P n) (n - 1 - 1) (by simp only [_root_.ChainComplex.next]) (by
    rw [← cancel_epi (πMap P n), πMap_comp_ιMap_assoc, HomologicalComplex.d_comp_d, comp_zero])

private noncomputable abbrev jMap (P : ChainComplex (ModuleCat.{v} R) ℤ) (p : ℤ) :
    BObj P p ⟶ P.cycles (p - 1) :=
  jMapOfEq P p (p - 1) rfl

@[reassoc]
private lemma jMap_comp_iCycles (P : ChainComplex (ModuleCat.{v} R) ℤ) (p : ℤ) :
    jMap P p ≫ P.iCycles (p - 1) = ιMap P p := by
  dsimp [jMap, jMapOfEq]
  exact P.liftCycles_i _ _ _ _

private instance mono_jMapOfEq (P : ChainComplex (ModuleCat.{v} R) ℤ) (n p : ℤ)
    (hn : n - 1 = p) : Mono (jMapOfEq P n p hn) := by
  subst hn
  exact mono_of_mono_fac (jMap_comp_iCycles P n)

@[reassoc]
private lemma πMap_comp_jMapOfEq (P : ChainComplex (ModuleCat.{v} R) ℤ) (n p : ℤ)
    (hn : n - 1 = p) : πMap P n ≫ jMapOfEq P n p hn = P.toCycles n p := by
  subst hn
  rw [← cancel_mono (P.iCycles (n - 1)), Category.assoc, jMap_comp_iCycles,
    HomologicalComplex.toCycles_i, πMap_comp_ιMap]

@[reassoc]
private lemma jMapOfEq_comp_homologyπ (P : ChainComplex (ModuleCat.{v} R) ℤ) (n p : ℤ)
    (hn : n - 1 = p) : jMapOfEq P n p hn ≫ P.homologyπ p = 0 := by
  rw [← cancel_epi (πMap P n), comp_zero, πMap_comp_jMapOfEq_assoc,
    HomologicalComplex.toCycles_comp_homologyπ]

private noncomputable abbrev bzhShortComplex (P : ChainComplex (ModuleCat.{v} R) ℤ) (n p : ℤ)
    (hn : n - 1 = p) : ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk (jMapOfEq P n p hn) (P.homologyπ p) (jMapOfEq_comp_homologyπ P n p hn)

private lemma bzhShortComplex_shortExact (P : ChainComplex (ModuleCat.{v} R) ℤ) (n p : ℤ)
    (hn : n - 1 = p) : (bzhShortComplex P n p hn).ShortExact := by
  refine { exact := ?_ }
  refine (bzhShortComplex P n p hn).exact_of_g_is_cokernel ?_
  refine CokernelCofork.IsColimit.ofπ' _ _ (fun {A} k hk ↦ ?_)
  have hk' : P.toCycles n p ≫ k = 0 := by
    rw [← πMap_comp_jMapOfEq P n p hn, Category.assoc, hk, comp_zero]
  exact CokernelCofork.IsColimit.desc'
    (P.homologyIsCokernel n p (by simp only [_root_.ChainComplex.prev]; omega)) k hk'

private noncomputable def extDeltaLinearMap [Small.{v} R] (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (n p : ℤ) (hn : n - 1 = p) (Y : ModuleCat.{v} R) :
    (BObj P n ⟶ Y) →ₗ[R] CategoryTheory.Abelian.Ext (P.homology p) Y 1 :=
  (CategoryTheory.Abelian.Ext.precompOfLinear
      (bzhShortComplex_shortExact P n p hn).extClass R Y (add_zero 1)).comp
    (CategoryTheory.Abelian.Ext.linearEquiv₀ (R := R) (X := BObj P n) (Y := Y)).symm.toLinearMap

private lemma extDeltaLinearMap_surjective [Small.{v} R] (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (n p : ℤ) (hn : n - 1 = p) [Projective (P.cycles p)] (Y : ModuleCat.{v} R) :
    Function.Surjective (extDeltaLinearMap P n p hn Y) := fun z ↦ by
  have hz :
      (CategoryTheory.Abelian.Ext.mk₀ (bzhShortComplex P n p hn).g).comp z (zero_add 1) = 0 :=
    CategoryTheory.Abelian.Ext.eq_zero_of_projective _
  obtain ⟨x₁, hx₁⟩ := CategoryTheory.Abelian.Ext.contravariant_sequence_exact₃
    (bzhShortComplex_shortExact P n p hn) Y z hz (add_zero 1)
  refine ⟨CategoryTheory.Abelian.Ext.linearEquiv₀ (R := R) x₁, ?_⟩
  change (bzhShortComplex_shortExact P n p hn).extClass.comp
    (CategoryTheory.Abelian.Ext.mk₀ (CategoryTheory.Abelian.Ext.linearEquiv₀ (R := R) x₁))
    (add_zero 1) = z
  rwa [CategoryTheory.Abelian.Ext.mk₀_linearEquiv₀_apply]

private lemma extDeltaLinearMap_eq_zero_iff [Small.{v} R] (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (n p : ℤ) (hn : n - 1 = p) (Y : ModuleCat.{v} R) (β : BObj P n ⟶ Y) :
    extDeltaLinearMap P n p hn Y β = 0 ↔
      ∃ α : P.cycles p ⟶ Y, jMapOfEq P n p hn ≫ α = β := by
  dsimp [extDeltaLinearMap]
  change (bzhShortComplex_shortExact P n p hn).extClass.comp
      (CategoryTheory.Abelian.Ext.mk₀ β) (add_zero 1) = 0 ↔ _
  constructor
  · intro h
    obtain ⟨x₂, hx₂⟩ := CategoryTheory.Abelian.Ext.contravariant_sequence_exact₁
      (bzhShortComplex_shortExact P n p hn) Y (CategoryTheory.Abelian.Ext.mk₀ β) (add_zero 1) h
    refine ⟨CategoryTheory.Abelian.Ext.linearEquiv₀ (R := R) x₂, ?_⟩
    apply CategoryTheory.Abelian.Ext.addEquiv₀.symm.injective
    rw [CategoryTheory.Abelian.Ext.addEquiv₀_symm_apply,
      ← CategoryTheory.Abelian.Ext.mk₀_comp_mk₀,
      CategoryTheory.Abelian.Ext.mk₀_linearEquiv₀_apply]
    exact hx₂
  · rintro ⟨α, rfl⟩
    rw [← CategoryTheory.Abelian.Ext.mk₀_comp_mk₀]
    exact ShortComplex.ShortExact.extClass_comp_assoc
      (bzhShortComplex_shortExact P n p hn) (CategoryTheory.Abelian.Ext.mk₀ α)

private lemma exists_homologyπ_comp_iff (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (n p : ℤ) (hn : n - 1 = p) {Y : ModuleCat.{v} R} (α : P.cycles p ⟶ Y) :
    (∃ γ : P.homology p ⟶ Y, P.homologyπ p ≫ γ = α) ↔ jMapOfEq P n p hn ≫ α = 0 := by
  constructor
  · rintro ⟨γ, rfl⟩
    rw [← Category.assoc, jMapOfEq_comp_homologyπ, zero_comp]
  · intro h
    have hcok := (bzhShortComplex_shortExact P n p hn).gIsCokernel
    exact ⟨(CokernelCofork.IsColimit.desc' hcok α h).1,
      (CokernelCofork.IsColimit.desc' hcok α h).2⟩

private noncomputable def secB (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (p : ℤ) :
    BObj P p ⟶ P.X p :=
  have := hdP p
  have : Projective (BObj P p) := inferInstance
  Projective.factorThru (𝟙 (BObj P p)) (πMap P p)

@[reassoc]
private lemma secB_comp_πMap (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (p : ℤ) :
    secB P hdP p ≫ πMap P p = 𝟙 (BObj P p) :=
  have := hdP p
  Projective.factorThru_comp (𝟙 (BObj P p)) (πMap P p)

private noncomputable def retZ (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (p : ℤ) :
    P.X p ⟶ P.cycles p :=
  P.liftCycles (𝟙 (P.X p) - πMap P p ≫ secB P hdP p) (p - 1)
    (by simp only [_root_.ChainComplex.next]) (by
      rw [Preadditive.sub_comp, Category.id_comp, ← πMap_comp_ιMap P p, Category.assoc,
        secB_comp_πMap_assoc, sub_self])

@[reassoc]
private lemma retZ_comp_iCycles (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (p : ℤ) :
    retZ P hdP p ≫ P.iCycles p = 𝟙 (P.X p) - πMap P p ≫ secB P hdP p :=
  P.liftCycles_i _ _ _ _

private lemma split_id_PX (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (p : ℤ) :
    retZ P hdP p ≫ P.iCycles p + πMap P p ≫ secB P hdP p = 𝟙 (P.X p) := by
  rw [retZ_comp_iCycles]; abel

@[reassoc]
private lemma iCycles_comp_πMap (P : ChainComplex (ModuleCat.{v} R) ℤ) (p : ℤ) :
    P.iCycles p ≫ πMap P p = 0 := by
  rw [← cancel_mono (ιMap P p), zero_comp, Category.assoc, πMap_comp_ιMap,
    HomologicalComplex.iCycles_d]

@[reassoc]
private lemma iCycles_comp_retZ (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (p : ℤ) :
    P.iCycles p ≫ retZ P hdP p = 𝟙 (P.cycles p) := by
  rw [← cancel_mono (P.iCycles p), Category.assoc, retZ_comp_iCycles, Preadditive.comp_sub,
    Category.comp_id, Category.id_comp, iCycles_comp_πMap_assoc, zero_comp, sub_zero]

private lemma cycles_projective (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (hP : ∀ n : ℤ, Module.Projective R (P.X n))
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (p : ℤ) :
    Module.Projective R (P.cycles p) :=
  have := hP p
  Module.Projective.of_split (P.iCycles p).hom (retZ P hdP p).hom
    (congrArg ModuleCat.Hom.hom (iCycles_comp_retZ P hdP p))

private noncomputable abbrev zComplex (P : ChainComplex (ModuleCat.{v} R) ℤ) :
    ChainComplex (ModuleCat.{v} R) ℤ :=
  HomologicalComplex.graded (ComplexShape.down ℤ) (fun p ↦ P.cycles p)

private lemma zComplex_d (P : ChainComplex (ModuleCat.{v} R) ℤ) (i j : ℤ) :
    (zComplex P).d i j = 0 :=
  HomologicalComplex.graded_d (ComplexShape.down ℤ) (fun p ↦ P.cycles p) i j

private noncomputable abbrev bComplex (P : ChainComplex (ModuleCat.{v} R) ℤ) :
    ChainComplex (ModuleCat.{v} R) ℤ :=
  HomologicalComplex.graded (ComplexShape.down ℤ) (BObj P)

private lemma bComplex_d (P : ChainComplex (ModuleCat.{v} R) ℤ) (i j : ℤ) :
    (bComplex P).d i j = 0 :=
  HomologicalComplex.graded_d (ComplexShape.down ℤ) (BObj P) i j

private noncomputable def iChain (P : ChainComplex (ModuleCat.{v} R) ℤ) : zComplex P ⟶ P where
  f p := P.iCycles p
  comm' i j hij := by subst hij; rw [zComplex_d, zero_comp, HomologicalComplex.iCycles_d]

private noncomputable def πChain (P : ChainComplex (ModuleCat.{v} R) ℤ) : P ⟶ bComplex P where
  f p := πMap P p
  comm' i j hij := by
    subst hij
    rw [bComplex_d, comp_zero, ← cancel_mono (ιMap P j), zero_comp, Category.assoc,
      πMap_comp_ιMap, HomologicalComplex.d_comp_d]

private noncomputable abbrev totHomShortComplex (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ) :=
  ShortComplex.mk (totHomMapLeft (πChain P) Q) (totHomMapLeft (iChain P) Q) (by
    ext n φ : 3; funext pq
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.zero_f_apply]
    refine (totHomMapLeft_f_apply (iChain P) Q n _ pq).trans ?_
    rw [totHomMapLeft_f_apply (πChain P) Q n φ pq]
    exact (iCycles_comp_πMap_assoc P pq.1.1 (φ pq)).trans zero_comp)

private noncomputable def piPrecompHom {ι : Type*} {A B C : ι → ModuleCat.{v} R}
    (α : ∀ i, A i ⟶ B i) :
    ModuleCat.of R (∀ i, B i ⟶ C i) ⟶ ModuleCat.of R (∀ i, A i ⟶ C i) :=
  ModuleCat.ofHom
    { toFun := fun φ i ↦ α i ≫ φ i
      map_add' := fun _ _ ↦ by funext i; simp only [Pi.add_apply, Preadditive.comp_add]
      map_smul' := fun _ _ ↦ by
        funext i; simp only [Pi.smul_apply, RingHom.id_apply, Linear.comp_smul] }

private lemma totHomShortComplex_shortExact (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom))
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) :
    (totHomShortComplex P Q).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun n ↦ ?_)
  have : Mono ((totHomShortComplex P Q).map (HomologicalComplex.eval _ _ n)).f := by
    rw [ModuleCat.mono_iff_injective]
    intro φ₁ φ₂ h; funext pq
    have hpq : πMap P pq.1.1 ≫ φ₁ pq = πMap P pq.1.1 ≫ φ₂ pq :=
      (totHomMapLeft_f_apply (πChain P) Q n φ₁ pq).symm.trans
        ((congrFun h pq).trans (totHomMapLeft_f_apply (πChain P) Q n φ₂ pq))
    exact (cancel_epi (πMap P pq.1.1)).mp hpq
  have : Epi ((totHomShortComplex P Q).map (HomologicalComplex.eval _ _ n)).g := by
    rw [ModuleCat.epi_iff_surjective]
    intro ψ
    refine ⟨fun pq ↦ retZ P hdP pq.1.1 ≫ ψ pq, ?_⟩
    funext pq
    refine (totHomMapLeft_f_apply (iChain P) Q n (fun pq ↦ retZ P hdP pq.1.1 ≫ ψ pq) pq).trans ?_
    exact iCycles_comp_retZ_assoc P hdP pq.1.1 (ψ pq)
  refine { exact := ?_ }
  rw [ShortComplex.moduleCat_exact_iff]
  intro φ hφ
  refine ⟨fun pq ↦ secB P hdP pq.1.1 ≫ φ pq, ?_⟩
  funext pq
  refine (totHomMapLeft_f_apply (πChain P) Q n (fun pq ↦ secB P hdP pq.1.1 ≫ φ pq) pq).trans ?_
  have h0 : P.iCycles pq.1.1 ≫ φ pq = 0 :=
    (totHomMapLeft_f_apply (iChain P) Q n φ pq).symm.trans (congrFun hφ pq)
  have hid := congrArg (fun k ↦ k ≫ φ pq) (split_id_PX P hdP pq.1.1)
  rwa [Preadditive.add_comp, Category.id_comp, Category.assoc, h0, comp_zero, zero_add] at hid

private noncomputable def totHomδLiftX₁ (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (m : ℤ) :
    (totHom (zComplex P) Q).cycles m ⟶ (totHom (bComplex P) Q).X (m + 1) :=
  let iCycles := (totHom (zComplex P) Q).iCycles m
  ModuleCat.ofHom
    ({ toFun := fun c pq ↦
         -m.negOnePow •
           (jMap P pq.1.1 ≫ iCycles.hom c ⟨⟨pq.1.1 - 1, pq.1.2⟩, by have := pq.2; omega⟩)
       map_add' := fun c₁ c₂ ↦ by
         funext pq; rw [map_add]
         let pq' : { pq : ℤ × ℤ // pq.1 + pq.2 = m } :=
           ⟨⟨pq.1.1 - 1, pq.1.2⟩, by have := pq.2; omega⟩
         change -m.negOnePow • (jMap P pq.1.1 ≫ (iCycles.hom c₁ pq' + iCycles.hom c₂ pq')) =
           -m.negOnePow • (jMap P pq.1.1 ≫ iCycles.hom c₁ pq') +
             -m.negOnePow • (jMap P pq.1.1 ≫ iCycles.hom c₂ pq')
         rw [Preadditive.comp_add, smul_add]
       map_smul' := fun r c ↦ by
         funext pq; rw [map_smul]
         let pq' : { pq : ℤ × ℤ // pq.1 + pq.2 = m } :=
           ⟨⟨pq.1.1 - 1, pq.1.2⟩, by have := pq.2; omega⟩
         change -m.negOnePow • (jMap P pq.1.1 ≫ (r • iCycles.hom c pq')) =
           r • (-m.negOnePow • (jMap P pq.1.1 ≫ iCycles.hom c pq'))
         rw [Linear.comp_smul, smul_comm] } :
      (totHom (zComplex P) Q).cycles m →ₗ[R] (totHom (bComplex P) Q).X (m + 1))

private lemma totHom_δ_apply (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom))
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (m : ℤ)
    (x : (totHom (zComplex P) Q).homology m)
    (p q : ℤ) (hpq : p + q = m + 1) :
    (zeroDiffHomologyToProd (bComplex P) Q (bComplex_d P) (m + 1)).hom
      (((totHomShortComplex_shortExact P hdP Q).δ m (m + 1) (up_rel_succ m)).hom x) ⟨⟨p, q⟩, hpq⟩ =
      -m.negOnePow •
        (jMap P p ≫ (zeroDiffHomologyToProd (zComplex P) Q (zComplex_d P) m).hom x
          ⟨⟨p - 1, q⟩, by omega⟩) := by
  -- Step 1: lift `x` to a cocycle `c` and construct the snake-lemma preimages `x₂` and `x₁`
  obtain ⟨c, rfl⟩ :=
    ((ModuleCat.epi_iff_surjective ((totHom (zComplex P) Q).homologyπ m)).mp inferInstance) x
  let hS := totHomShortComplex_shortExact P hdP Q
  have : Mono (totHomShortComplex P Q).f := hS.mono_f
  let A := (totHom (zComplex P) Q).cycles m
  let x₃ : A ⟶ (totHom (zComplex P) Q).X m := (totHom (zComplex P) Q).iCycles m
  let x₂ : A ⟶ (totHom P Q).X m := x₃ ≫ piPrecompHom (fun pq ↦ retZ P hdP pq.1.1)
  let x₁ : A ⟶ (totHom (bComplex P) Q).X (m + 1) := totHomδLiftX₁ P Q m
  have hx₃ : x₃ ≫ (totHom (zComplex P) Q).d m (m + 1) = 0 := HomologicalComplex.iCycles_d _ _ _
  -- Step 2: check the snake-lemma compatibility equations for `x₂` and `x₁`
  have hx₂ : x₂ ≫ (totHomShortComplex P Q).g.f m = x₃ := by
    ext c' : 2; funext pq
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    refine (totHomMapLeft_f_apply (iChain P) Q m (x₂.hom c') pq).trans ?_
    exact iCycles_comp_retZ_assoc P hdP pq.1.1 (x₃.hom c' pq)
  have hx₁ : x₁ ≫ (totHomShortComplex P Q).f.f (m + 1) = x₂ ≫ (totHom P Q).d m (m + 1) := by
    ext c' : 2; funext ⟨⟨p', q'⟩, hpq'⟩
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    refine (totHomMapLeft_f_apply (πChain P) Q (m + 1) (x₁.hom c') ⟨⟨p', q'⟩, hpq'⟩).trans ?_
    rw [totHom_d_apply P Q m (m + 1) rfl (x₂.hom c') p' q' hpq']
    have hterm1 : x₂.hom c' ⟨⟨p', q' - 1⟩, by omega⟩ ≫ Q.d (q' - 1) q' = 0 := by
      change (retZ P hdP p' ≫ x₃.hom c' ⟨⟨p', q' - 1⟩, by omega⟩) ≫ Q.d (q' - 1) q' = 0
      rw [Category.assoc]
      have h0 := totHom_iCycles_comp_d_eq_zero (zComplex P) Q (zComplex_d P) m c'
        ⟨⟨p', q' - 1⟩, by omega⟩
      suffices ∀ (q'' : ℤ) (hq'' : q' - 1 + 1 = q''),
          x₃.hom c' ⟨⟨p', q' - 1⟩, by omega⟩ ≫ Q.d (q' - 1) q'' = 0 by
        rw [this q' (by omega), comp_zero]
      rintro _ rfl; exact h0
    rw [hterm1, zero_sub]
    change πMap P p' ≫ (-m.negOnePow • (jMap P p' ≫ x₃.hom c' ⟨⟨p' - 1, q'⟩, by omega⟩)) =
      -(m.negOnePow • (P.d p' (p' - 1) ≫ retZ P hdP (p' - 1) ≫
        x₃.hom c' ⟨⟨p' - 1, q'⟩, by omega⟩))
    rw [Units.neg_smul, Preadditive.comp_neg, Linear.comp_units_smul]
    congr 2
    rw [← πMap_comp_ιMap P p', ← jMap_comp_iCycles P p', Category.assoc, Category.assoc,
      iCycles_comp_retZ_assoc]
  -- Step 3: apply `hS.δ_eq` and transport through `zeroDiffHomologyToProd`
  have hδ :=
    hS.δ_eq m (m + 1) (up_rel_succ m) x₃ hx₃ x₂ hx₂ x₁ hx₁ (m + 1 + 1)
      (by simp only [CochainComplex.next])
  have hlift₃ :
      (totHom (zComplex P) Q).liftCycles x₃ (m + 1) (by simp only [CochainComplex.next]) hx₃ =
        𝟙 A := by
    rw [← cancel_mono ((totHom (zComplex P) Q).iCycles m), HomologicalComplex.liftCycles_i,
      Category.id_comp]
  rw [hlift₃, Category.id_comp] at hδ
  have hδ' := hδ =≫ zeroDiffHomologyToProd (bComplex P) Q (bComplex_d P) (m + 1)
  rw [Category.assoc, Category.assoc, homologyπ_comp_zeroDiffHomologyToProd] at hδ'
  have hrhs : (zeroDiffHomologyToProd (zComplex P) Q (zComplex_d P) m).hom
      (((totHom (zComplex P) Q).homologyπ m).hom c) ⟨⟨p - 1, q⟩, by omega⟩ =
      (zeroDiffCyclesToProd (zComplex P) Q (zComplex_d P) m).hom c ⟨⟨p - 1, q⟩, by omega⟩ :=
    congrArg (fun k ↦ k.hom c ⟨⟨p - 1, q⟩, by omega⟩)
      (homologyπ_comp_zeroDiffHomologyToProd (zComplex P) Q (zComplex_d P) m)
  have hlhs : (zeroDiffHomologyToProd (bComplex P) Q (bComplex_d P) (m + 1)).hom
      ((hS.δ m (m + 1) (up_rel_succ m)).hom (((totHom (zComplex P) Q).homologyπ m).hom c))
      ⟨⟨p, q⟩, hpq⟩ =
      (zeroDiffCyclesToProd (bComplex P) Q (bComplex_d P) (m + 1)).hom
        (((totHom (bComplex P) Q).liftCycles x₁ (m + 1 + 1)
          (by simp only [CochainComplex.next]) _).hom c) ⟨⟨p, q⟩, hpq⟩ :=
    congrArg (fun k ↦ k.hom c ⟨⟨p, q⟩, hpq⟩) hδ'
  rw [hrhs, hlhs, zeroDiffCyclesToProd_apply, zeroDiffCyclesToProd_apply]
  rw [← Category.assoc, Units.neg_smul, ← Linear.units_smul_comp, ← Preadditive.neg_comp]
  congr 1
  rw [← cancel_mono (Q.iCycles q), HomologicalComplex.liftCycles_i, Preadditive.neg_comp,
    Linear.units_smul_comp, Category.assoc, HomologicalComplex.liftCycles_i, ← Units.neg_smul]
  change (((totHom (bComplex P) Q).liftCycles x₁ (m + 1 + 1)
    (by simp only [CochainComplex.next]) _ ≫
    (totHom (bComplex P) Q).iCycles (m + 1)).hom c) ⟨⟨p, q⟩, hpq⟩ = _
  rw [HomologicalComplex.liftCycles_i]; rfl

private lemma totHom_δ_apply_ofEq (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom))
    (Q : CochainComplex (ModuleCat.{v} R) ℤ)
    (m m' : ℤ) (hmm' : m + 1 = m')
    (x : (totHom (zComplex P) Q).homology m)
    (p' p q : ℤ) (hp : p' - 1 = p) (hpq' : p' + q = m') :
    (zeroDiffHomologyToProd (bComplex P) Q (bComplex_d P) m').hom
      (((totHomShortComplex_shortExact P hdP Q).δ m m' hmm').hom x) ⟨⟨p', q⟩, hpq'⟩ =
      -m.negOnePow •
        (jMapOfEq P p' p hp ≫
          (zeroDiffHomologyToProd (zComplex P) Q (zComplex_d P) m).hom x
            ⟨⟨p, q⟩, by omega⟩) := by
  subst hmm'; subst hp
  exact totHom_δ_apply P hdP Q m x p' q hpq'

private lemma shortExact_of_five_term_factor
    {A₁ A₂ A₃ E H : ModuleCat.{v} R}
    (u : A₁ ⟶ A₂) (v : A₂ ⟶ A₃)
    (q₁ : A₁ ⟶ E) (ι₂ : H ⟶ A₃)
    (hq₁_surj : Function.Surjective q₁.hom)
    (hq₁_ker : ∀ x : A₁, q₁.hom x = 0 ↔ u.hom x = 0)
    (hι₂_inj : Function.Injective ι₂.hom)
    (hι₂_range : ∀ z : A₃, (∃ y : A₂, v.hom y = z) ↔ (∃ w : H, ι₂.hom w = z))
    (huv_exact : ∀ y : A₂, v.hom y = 0 ↔ ∃ x : A₁, u.hom x = y) :
    ∃ (f : E ⟶ A₂) (g : A₂ ⟶ H) (hfg : f ≫ g = 0),
      (ShortComplex.mk f g hfg).ShortExact := by
  -- Step 1: factor `u` through the quotient `E ≃ A₁ / ker q₁` to construct `f : E ⟶ A₂`
  have hkeq : LinearMap.ker q₁.hom ≤ LinearMap.ker u.hom := fun x hx ↦
    (hq₁_ker x).mp hx
  let e₁ : (A₁ ⧸ LinearMap.ker q₁.hom) ≃ₗ[R] E :=
    LinearMap.quotKerEquivOfSurjective q₁.hom hq₁_surj
  let f : E ⟶ A₂ :=
    ModuleCat.ofHom ((Submodule.liftQ (LinearMap.ker q₁.hom) u.hom hkeq).comp e₁.symm.toLinearMap)
  have hqf : ∀ x : A₁, f.hom (q₁.hom x) = u.hom x := fun x ↦ by
    change Submodule.liftQ (LinearMap.ker q₁.hom) u.hom hkeq (e₁.symm (q₁.hom x)) = u.hom x
    have hqeq : e₁.symm (q₁.hom x) = Submodule.Quotient.mk x := by
      apply e₁.injective
      simp only [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk, e₁]
    rw [hqeq, Submodule.liftQ_apply]
  -- Step 2: corestrict `v` into `H ≃ range ι₂` to construct `g : A₂ ⟶ H`
  have hreq : LinearMap.range v.hom ≤ LinearMap.range ι₂.hom := by
    rintro z ⟨y, rfl⟩; exact (hι₂_range (v.hom y)).mp ⟨y, rfl⟩
  let e₂ : H ≃ₗ[R] LinearMap.range ι₂.hom := LinearEquiv.ofInjective ι₂.hom hι₂_inj
  let g : A₂ ⟶ H := ModuleCat.ofHom
    (e₂.symm.toLinearMap.comp
      (LinearMap.codRestrict (LinearMap.range ι₂.hom) v.hom (fun y ↦ hreq ⟨y, rfl⟩)))
  have hgι : ∀ y : A₂, ι₂.hom (g.hom y) = v.hom y := fun y ↦ by
    change (e₂ (e₂.symm ⟨v.hom y, hreq ⟨y, rfl⟩⟩)).1 = v.hom y
    simp only [LinearEquiv.apply_symm_apply]
  -- Step 3: verify `f ≫ g = 0`, monicity of `f`, epicity of `g`, and middle exactness
  have hfg : f ≫ g = 0 := by
    ext w
    obtain ⟨x, rfl⟩ := hq₁_surj w
    apply hι₂_inj
    change ι₂.hom (g.hom (f.hom (q₁.hom x))) = ι₂.hom 0
    rw [map_zero, hgι, hqf]
    exact (huv_exact (u.hom x)).mpr ⟨x, rfl⟩
  refine ⟨f, g, hfg, ?_⟩
  have : Mono f := by
    rw [ModuleCat.mono_iff_injective]
    intro w₁ w₂ hw
    obtain ⟨x₁, rfl⟩ := hq₁_surj w₁
    obtain ⟨x₂, rfl⟩ := hq₁_surj w₂
    have hu0 : u.hom (x₁ - x₂) = 0 := by rw [map_sub, ← hqf, ← hqf, hw, sub_self]
    have hq0 : q₁.hom (x₁ - x₂) = 0 := (hq₁_ker _).mpr hu0
    rwa [map_sub, sub_eq_zero] at hq0
  have : Epi g := by
    rw [ModuleCat.epi_iff_surjective]
    intro w
    obtain ⟨y, hy⟩ := (hι₂_range (ι₂.hom w)).mpr ⟨w, rfl⟩
    exact ⟨y, hι₂_inj (by rw [hgι, hy])⟩
  refine { exact := ?_ }
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hgy
  obtain ⟨x, rfl⟩ := (huv_exact y).mp (by rw [← hgι, hgy, map_zero])
  exact ⟨q₁.hom x, hqf x⟩

private lemma neg_negOnePow_smul_self {M : Type*} [AddCommGroup M] (k : ℤ) (x : M) :
    (-k.negOnePow) • ((-k.negOnePow) • x) = x := by
  rcases Int.units_eq_one_or (-k.negOnePow) with h | h <;> rw [h] <;>
    simp only [one_smul, Units.neg_smul, smul_neg, neg_neg]

private lemma moduleCat_exact_iff_mem (S : ShortComplex (ModuleCat.{v} R)) (hS : S.Exact)
    (x₂ : S.X₂) :
    S.g.hom x₂ = 0 ↔ ∃ x₁ : S.X₁, S.f.hom x₁ = x₂ :=
  ⟨(ShortComplex.moduleCat_exact_iff S).mp hS x₂,
   fun ⟨x₁, hx₁⟩ ↦ by rw [← hx₁]; exact congrArg (fun k ↦ k.hom x₁) S.zero⟩

private noncomputable def uctQuotMap [Small.{v} R]
    (P : ChainComplex (ModuleCat.{v} R) ℤ) (Q : CochainComplex (ModuleCat.{v} R) ℤ)
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (n : ℤ) :
    (totHom (bComplex P) Q).homology n ⟶
      ModuleCat.of R (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n - 1 },
        CategoryTheory.Abelian.Ext (P.homology pq.1.1) (Q.homology pq.1.2) 1) :=
  (zeroDiffHomologyIso (bComplex P) Q (bComplex_d P) hdP n).hom ≫
    ModuleCat.ofHom
      ({ toFun := fun φ pq ↦
           extDeltaLinearMap P (pq.1.1 + 1) pq.1.1 (by omega) (Q.homology pq.1.2)
             (φ ⟨⟨pq.1.1 + 1, pq.1.2⟩, by omega⟩)
         map_add' := fun _ _ ↦ by funext pq; simp only [Pi.add_apply, map_add]
         map_smul' := fun _ _ ↦ by
           funext pq; simp only [Pi.smul_apply, RingHom.id_apply, map_smul] } :
        (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n }, (BObj P pq.1.1 ⟶ Q.homology pq.1.2)) →ₗ[R]
        (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n - 1 },
          CategoryTheory.Abelian.Ext (P.homology pq.1.1) (Q.homology pq.1.2) 1))

private lemma uctQuotMap_surjective [Small.{v} R]
    (P : ChainComplex (ModuleCat.{v} R) ℤ) (Q : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : ∀ n : ℤ, Module.Projective R (P.X n))
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (n : ℤ) :
    Function.Surjective (uctQuotMap P Q hdP n).hom := fun η ↦ by
  let eB := zeroDiffHomologyIso (bComplex P) Q (bComplex_d P) hdP n
  have hsurj : ∀ pq' : { pq' : ℤ × ℤ // pq'.1 + pq'.2 = n },
      ∃ φ : BObj P pq'.1.1 ⟶ Q.homology pq'.1.2,
        extDeltaLinearMap P pq'.1.1 (pq'.1.1 - 1) rfl (Q.homology pq'.1.2) φ =
          η ⟨⟨pq'.1.1 - 1, pq'.1.2⟩, by omega⟩ := fun pq' ↦ by
    have := cycles_projective P hP hdP (pq'.1.1 - 1)
    have : Projective (P.cycles (pq'.1.1 - 1)) := inferInstance
    exact extDeltaLinearMap_surjective P pq'.1.1 (pq'.1.1 - 1) rfl (Q.homology pq'.1.2)
      (η ⟨⟨pq'.1.1 - 1, pq'.1.2⟩, by omega⟩)
  choose φ₀ hφ₀ using hsurj
  refine ⟨eB.inv.hom φ₀, ?_⟩
  funext ⟨⟨p, q⟩, hpq⟩
  have heB : eB.hom.hom (eB.inv.hom φ₀) = φ₀ := congrArg (fun k ↦ k.hom φ₀) eB.inv_hom_id
  change extDeltaLinearMap P (p + 1) p (by omega) (Q.homology q)
    ((eB.hom.hom (eB.inv.hom φ₀)) ⟨⟨p + 1, q⟩, by omega⟩) = η ⟨⟨p, q⟩, hpq⟩
  rw [heB]
  suffices ∀ (p₀ : ℤ) (hp₀ : p + 1 - 1 = p₀) (hpq₀ : p₀ + q = n - 1),
      extDeltaLinearMap P (p + 1) p₀ hp₀ (Q.homology q)
        (φ₀ ⟨⟨p + 1, q⟩, by omega⟩) = η ⟨⟨p₀, q⟩, hpq₀⟩ from this p (by omega) hpq
  rintro _ rfl hpq₀
  exact hφ₀ ⟨⟨p + 1, q⟩, by omega⟩

private lemma uctQuotMap_ker_iff [Small.{v} R]
    (P : ChainComplex (ModuleCat.{v} R) ℤ) (Q : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : ∀ n : ℤ, Module.Projective R (P.X n))
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (n : ℤ)
    (a₁ : (totHom (bComplex P) Q).homology n) :
    (uctQuotMap P Q hdP n).hom a₁ = 0 ↔
      (HomologicalComplex.homologyMap (totHomShortComplex P Q).f n).hom a₁ = 0 := by
  let hS := totHomShortComplex_shortExact P hdP Q
  let eB := zeroDiffHomologyIso (bComplex P) Q (bComplex_d P) hdP n
  let eZ := zeroDiffHomologyIso (zComplex P) Q (zComplex_d P) (cycles_projective P hP hdP) (n - 1)
  have hrel : n - 1 + 1 = n := sub_add_cancel n 1
  refine Iff.trans ?_ ((moduleCat_exact_iff_mem _ (hS.homology_exact₁ (n - 1) n hrel) a₁).symm)
  constructor
  · intro hq
    have hex : ∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n - 1 },
        ∃ ψ : P.cycles pq.1.1 ⟶ Q.homology pq.1.2,
          jMapOfEq P (pq.1.1 + 1) pq.1.1 (by omega) ≫ ψ =
            eB.hom.hom a₁ ⟨⟨pq.1.1 + 1, pq.1.2⟩, by omega⟩ := fun pq ↦ by
      rw [← extDeltaLinearMap_eq_zero_iff P (pq.1.1 + 1) pq.1.1 (by omega) (Q.homology pq.1.2)]
      exact congrFun hq pq
    choose ψ₀ hψ₀ using hex
    let z : (totHom (zComplex P) Q).homology (n - 1) :=
      eZ.inv.hom (fun pq ↦ -(n - 1).negOnePow • ψ₀ pq)
    have heZ : eZ.hom.hom z = fun pq ↦ -(n - 1).negOnePow • ψ₀ pq :=
      congrArg (fun k ↦ k.hom (fun pq ↦ -(n - 1).negOnePow • ψ₀ pq)) eZ.inv_hom_id
    refine ⟨z, ?_⟩
    apply (ModuleCat.mono_iff_injective eB.hom).mp inferInstance
    funext ⟨⟨p', q'⟩, hpq'⟩
    suffices ∀ (p : ℤ) (hp : p' - 1 + 1 = p) (hpq : p + q' = n),
        eB.hom.hom ((hS.δ (n - 1) n hrel).hom z) ⟨⟨p, q'⟩, hpq⟩ =
          eB.hom.hom a₁ ⟨⟨p, q'⟩, hpq⟩ from this p' (by omega) hpq'
    rintro _ rfl hpq
    let pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n - 1 } := ⟨⟨p' - 1, q'⟩, by omega⟩
    have heB_eq : eB.hom = zeroDiffHomologyToProd (bComplex P) Q (bComplex_d P) n :=
      zeroDiffHomologyIso_hom _ _ _ _ _
    have heZ_eq : eZ.hom = zeroDiffHomologyToProd (zComplex P) Q (zComplex_d P) (n - 1) :=
      zeroDiffHomologyIso_hom _ _ _ _ _
    rw [heB_eq, totHom_δ_apply_ofEq P hdP Q (n - 1) n hrel z (pq.1.1 + 1) pq.1.1 pq.1.2
      (by omega) hpq, ← heZ_eq, heZ]
    dsimp only
    rw [Linear.comp_units_smul, neg_negOnePow_smul_self, ← heB_eq, hψ₀ pq]
  · rintro ⟨z, rfl⟩
    funext pq
    have heB_eq : eB.hom = zeroDiffHomologyToProd (bComplex P) Q (bComplex_d P) n :=
      zeroDiffHomologyIso_hom _ _ _ _ _
    dsimp only [uctQuotMap, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.coe_mk, AddHom.coe_mk]
    change extDeltaLinearMap P (pq.1.1 + 1) pq.1.1 (by omega) (Q.homology pq.1.2)
      (eB.hom.hom ((hS.δ (n - 1) n hrel).hom z) ⟨⟨pq.1.1 + 1, pq.1.2⟩, by omega⟩) = 0
    rw [heB_eq, totHom_δ_apply_ofEq P hdP Q (n - 1) n hrel z (pq.1.1 + 1) pq.1.1 pq.1.2
      (by omega) (by omega), extDeltaLinearMap_eq_zero_iff]
    refine ⟨-(n - 1).negOnePow •
      ((zeroDiffHomologyToProd (zComplex P) Q (zComplex_d P) (n - 1)).hom z pq), ?_⟩
    rw [Units.neg_smul, Preadditive.comp_neg, Linear.comp_units_smul, Units.neg_smul]

private noncomputable def uctInclMap
    (P : ChainComplex (ModuleCat.{v} R) ℤ) (Q : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : ∀ n : ℤ, Module.Projective R (P.X n))
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (n : ℤ) :
    ModuleCat.of R (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n },
      (P.homology pq.1.1 ⟶ Q.homology pq.1.2)) ⟶ (totHom (zComplex P) Q).homology n :=
  piPrecompHom (C := fun pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n } ↦ Q.homology pq.1.2)
      (fun pq ↦ P.homologyπ pq.1.1) ≫
    (zeroDiffHomologyIso (zComplex P) Q (zComplex_d P) (cycles_projective P hP hdP) n).inv

private lemma uctInclMap_comp_eZ_apply
    (P : ChainComplex (ModuleCat.{v} R) ℤ) (Q : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : ∀ n : ℤ, Module.Projective R (P.X n))
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (n : ℤ)
    (ψ : ∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n }, (P.homology pq.1.1 ⟶ Q.homology pq.1.2)) :
    (zeroDiffHomologyIso (zComplex P) Q (zComplex_d P) (cycles_projective P hP hdP) n).hom.hom
      ((uctInclMap P Q hP hdP n).hom ψ) = fun pq ↦ P.homologyπ pq.1.1 ≫ ψ pq := by
  change (uctInclMap P Q hP hdP n ≫
    (zeroDiffHomologyIso (zComplex P) Q (zComplex_d P) (cycles_projective P hP hdP) n).hom).hom ψ =
    _
  rw [uctInclMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private lemma uctInclMap_injective
    (P : ChainComplex (ModuleCat.{v} R) ℤ) (Q : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : ∀ n : ℤ, Module.Projective R (P.X n))
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (n : ℤ) :
    Function.Injective (uctInclMap P Q hP hdP n).hom := fun ψ₁ ψ₂ hψ ↦ by
  let eZ := zeroDiffHomologyIso (zComplex P) Q (zComplex_d P) (cycles_projective P hP hdP) n
  have hψ' := congrArg eZ.hom.hom hψ
  rw [uctInclMap_comp_eZ_apply, uctInclMap_comp_eZ_apply] at hψ'
  funext pq
  exact (cancel_epi (P.homologyπ pq.1.1)).mp (congrFun hψ' pq)

private lemma uctInclMap_range_iff
    (P : ChainComplex (ModuleCat.{v} R) ℤ) (Q : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : ∀ n : ℤ, Module.Projective R (P.X n))
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom)) (n : ℤ)
    (a₃ : (totHom (zComplex P) Q).homology n) :
    (∃ y : (totHom P Q).homology n,
        (HomologicalComplex.homologyMap (totHomShortComplex P Q).g n).hom y = a₃) ↔
      ∃ w, (uctInclMap P Q hP hdP n).hom w = a₃ := by
  let hS := totHomShortComplex_shortExact P hdP Q
  let eZ := zeroDiffHomologyIso (zComplex P) Q (zComplex_d P) (cycles_projective P hP hdP) n
  let eB := zeroDiffHomologyIso (bComplex P) Q (bComplex_d P) hdP (n + 1)
  refine Iff.trans
    ((moduleCat_exact_iff_mem _ (hS.homology_exact₃ n (n + 1) (up_rel_succ n)) a₃).symm) ?_
  constructor
  · intro hδ₁
    have hex : ∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n },
        ∃ ψ : P.homology pq.1.1 ⟶ Q.homology pq.1.2,
          P.homologyπ pq.1.1 ≫ ψ = eZ.hom.hom a₃ pq := fun pq ↦ by
      rw [exists_homologyπ_comp_iff P (pq.1.1 + 1) pq.1.1 (by omega) (eZ.hom.hom a₃ pq)]
      have h0 : (zeroDiffHomologyToProd (bComplex P) Q (bComplex_d P) (n + 1)).hom
          ((hS.δ n (n + 1) (up_rel_succ n)).hom a₃) ⟨⟨pq.1.1 + 1, pq.1.2⟩, by omega⟩ = 0 := by
        rw [hδ₁, map_zero]; rfl
      rw [totHom_δ_apply_ofEq P hdP Q n (n + 1) rfl a₃ (pq.1.1 + 1) pq.1.1 pq.1.2
        (by omega) (by omega)] at h0
      have h0' := congrArg (fun x ↦ -n.negOnePow • x) h0
      dsimp only at h0'
      rw [smul_zero, neg_negOnePow_smul_self] at h0'
      rwa [zeroDiffHomologyIso_hom]
    choose ψ₀ hψ₀ using hex
    refine ⟨ψ₀, (ModuleCat.mono_iff_injective eZ.hom).mp inferInstance ?_⟩
    rw [uctInclMap_comp_eZ_apply]
    funext pq; exact hψ₀ pq
  · rintro ⟨ψ₀, rfl⟩
    apply (ModuleCat.mono_iff_injective eB.hom).mp inferInstance
    rw [map_zero]
    funext ⟨⟨p', q'⟩, hpq'⟩
    have heB_eq : eB.hom = zeroDiffHomologyToProd (bComplex P) Q (bComplex_d P) (n + 1) :=
      zeroDiffHomologyIso_hom _ _ _ _ _
    have heZ_eq : eZ.hom = zeroDiffHomologyToProd (zComplex P) Q (zComplex_d P) n :=
      zeroDiffHomologyIso_hom _ _ _ _ _
    suffices ∀ (p : ℤ) (hp : p' - 1 + 1 = p) (hpq : p + q' = n + 1),
        (zeroDiffHomologyToProd (bComplex P) Q (bComplex_d P) (n + 1)).hom
          ((hS.δ n (n + 1) (up_rel_succ n)).hom ((uctInclMap P Q hP hdP n).hom ψ₀))
          ⟨⟨p, q'⟩, hpq⟩ = 0 by
      have h := this p' (by omega) hpq'
      rw [← heB_eq] at h
      exact h
    rintro _ rfl hpq
    let pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n } := ⟨⟨p' - 1, q'⟩, by omega⟩
    rw [totHom_δ_apply_ofEq P hdP Q n (n + 1) rfl ((uctInclMap P Q hP hdP n).hom ψ₀)
      (pq.1.1 + 1) pq.1.1 pq.1.2 (by omega) hpq, ← heZ_eq, uctInclMap_comp_eZ_apply]
    dsimp only
    rw [jMapOfEq_comp_homologyπ_assoc, zero_comp, smul_zero]

/-- **Universal Coefficient Theorem for the Hom total cochain complex**: if `P` is a chain complex
of `R`-modules such that `P_n` and `d_P(P_n)` are projective for every `n : ℤ`, and `Q` is a
cochain complex of `R`-modules, then for every `n : ℤ` there is a short exact sequence
`0 → ∏_{p + q = n - 1} Ext¹_R(H_p(P), H^q(Q)) → H^n(Tot(Hom(P, Q)))`
`  → ∏_{p + q = n} Hom_R(H_p(P), H^q(Q)) → 0`. -/
theorem hom_total_cohomology_shortExact [Small.{v} R]
    (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : ∀ n : ℤ, Module.Projective R (P.X n))
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom))
    (n : ℤ) :
    ∃ (f : ModuleCat.of R (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n - 1 },
             CategoryTheory.Abelian.Ext (P.homology pq.1.1) (Q.homology pq.1.2) 1) ⟶
           (totHom P Q).homology n)
      (g : (totHom P Q).homology n ⟶
           ModuleCat.of R (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n },
             (P.homology pq.1.1 ⟶ Q.homology pq.1.2)))
      (hfg : f ≫ g = 0),
      (ShortComplex.mk f g hfg).ShortExact :=
  shortExact_of_five_term_factor
    (HomologicalComplex.homologyMap (totHomShortComplex P Q).f n)
    (HomologicalComplex.homologyMap (totHomShortComplex P Q).g n)
    (uctQuotMap P Q hdP n)
    (uctInclMap P Q hP hdP n)
    (uctQuotMap_surjective P Q hP hdP n)
    (uctQuotMap_ker_iff P Q hP hdP n)
    (uctInclMap_injective P Q hP hdP n)
    (uctInclMap_range_iff P Q hP hdP n)
    (moduleCat_exact_iff_mem _ ((totHomShortComplex_shortExact P hdP Q).homology_exact₂ n))

/-- **Principal ideal domain specialization**: over a principal ideal domain `R`, boundary
projectivity is automatic, so degreewise projectivity of `P` suffices for the Hom total cohomology
short exact sequence. -/
theorem hom_total_cohomology_shortExact_of_isPrincipalIdealRing
    [NoZeroDivisors R] [IsPrincipalIdealRing R] [Small.{v} R]
    (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : ∀ n : ℤ, Module.Projective R (P.X n))
    (n : ℤ) :
    ∃ (f : ModuleCat.of R (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n - 1 },
             CategoryTheory.Abelian.Ext (P.homology pq.1.1) (Q.homology pq.1.2) 1) ⟶
           (totHom P Q).homology n)
      (g : (totHom P Q).homology n ⟶
           ModuleCat.of R (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n },
             (P.homology pq.1.1 ⟶ Q.homology pq.1.2)))
      (hfg : f ≫ g = 0),
      (ShortComplex.mk f g hfg).ShortExact := by
  refine hom_total_cohomology_shortExact P Q hP (fun m ↦ ?_) n
  have := hP (m - 1)
  have : Module.Free R (LinearMap.range (P.d m (m - 1)).hom) :=
    Submodule.free_of_projective_of_isPrincipalIdealRing _
  infer_instance

/-- **Projective-homology specialization**: when `P_n`, `d_P(P_n)`, and `H_n(P)` are projective for
all `n : ℤ` (for instance, over any field), the `Ext¹` product vanishes and
`H^n(Tot(Hom(P, Q)))` is isomorphic to `∏_{p + q = n} Hom_R(H_p(P), H^q(Q))`. -/
theorem hom_total_cohomology_iso_of_projective_homology [Small.{v} R]
    (P : ChainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : ∀ n : ℤ, Module.Projective R (P.X n))
    (hdP : ∀ n : ℤ, Module.Projective R (LinearMap.range (P.d n (n - 1)).hom))
    (hH : ∀ p : ℤ, Module.Projective R (P.homology p))
    (n : ℤ) :
    Nonempty ((totHom P Q).homology n ≅
      ModuleCat.of R (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n },
        (P.homology pq.1.1 ⟶ Q.homology pq.1.2))) := by
  obtain ⟨f, g, hfg, hSE⟩ := hom_total_cohomology_shortExact P Q hP hdP n
  have hsubE : Subsingleton (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n - 1 },
      CategoryTheory.Abelian.Ext (P.homology pq.1.1) (Q.homology pq.1.2) 1) := by
    refine ⟨fun a b ↦ ?_⟩
    funext pq
    have := hH pq.1.1
    have : Projective (P.homology pq.1.1) := inferInstance
    rw [CategoryTheory.Abelian.Ext.eq_zero_of_projective (a pq),
      CategoryTheory.Abelian.Ext.eq_zero_of_projective (b pq)]
  have : Mono g := by
    rw [ModuleCat.mono_iff_injective]
    intro x₁ x₂ hx
    obtain ⟨e, he⟩ := (moduleCat_exact_iff_mem _ hSE.exact (x₁ - x₂)).mp
      (by rw [map_sub, hx, sub_self])
    rw [Subsingleton.elim e 0, map_zero] at he
    exact sub_eq_zero.mp he.symm
  have : Epi g := hSE.epi_g
  have : IsIso g := (isIso_iff_mono_and_epi g).mpr ⟨inferInstance, inferInstance⟩
  exact ⟨asIso g⟩

end UniversalCoefficient

section Examples

/-- Concrete two-term free resolution `0 → ℤ --(·2)--> ℤ → 0` of `ℤ/2ℤ` concentrated in chain
degrees `1` and `0`. -/
@[expose]
def intTwoComplex : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X
    | 0 => ModuleCat.of ℤ ℤ
    | 1 => ModuleCat.of ℤ ℤ
    | _ => ModuleCat.of ℤ PUnit
  d
    | 1, 0 => ModuleCat.ofHom (2 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
    | _, _ => 0
  shape n m hnm := by
    match n, m with
    | 1, 0 => exact absurd (by simp) hnm
    | 0, _ | 1, (Int.ofNat (_ + 1)) | 1, (Int.negSucc _)
    | (Int.ofNat (_ + 2)), _ | (Int.negSucc _), _ => rfl
  d_comp_d' i j k _ _ := by
    match i, j, k with
    | 1, 0, _ => exact comp_zero
    | 0, _, _ | 1, (Int.ofNat (_ + 1)), _ | 1, (Int.negSucc _), _
    | (Int.ofNat (_ + 2)), _, _ | (Int.negSucc _), _, _ => exact zero_comp

/-- Degree-`0` module of `intTwoComplex` is `ℤ`. -/
@[simp]
lemma intTwoComplex_X_zero : intTwoComplex.X 0 = ModuleCat.of ℤ ℤ := rfl

/-- Degree-`1` module of `intTwoComplex` is `ℤ`. -/
@[simp]
lemma intTwoComplex_X_one : intTwoComplex.X 1 = ModuleCat.of ℤ ℤ := rfl

/-- The differential `intTwoComplex.d 1 0` is multiplication by `2` on `ℤ`. -/
@[simp]
lemma intTwoComplex_d_one_zero :
    intTwoComplex.d 1 0 = ModuleCat.ofHom (2 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := rfl

/-- Every term of `intTwoComplex` is a projective `ℤ`-module. -/
lemma intTwoComplex_projective (n : ℤ) : Module.Projective ℤ (intTwoComplex.X n) := by
  match n with
  | 0 => exact inferInstanceAs (Module.Projective ℤ ℤ)
  | 1 => exact inferInstanceAs (Module.Projective ℤ ℤ)
  | (Int.ofNat (_ + 2)) => exact inferInstanceAs (Module.Projective ℤ PUnit)
  | (Int.negSucc _) => exact inferInstanceAs (Module.Projective ℤ PUnit)

/-- All differentials of `intTwoComplex` leaving degrees `p ≠ 1` vanish. -/
@[simp]
lemma intTwoComplex_d_eq_zero_of_ne_one {p : ℤ} (hp : p ≠ 1) (m : ℤ) :
    intTwoComplex.d p m = 0 := by
  match p with
  | 1 => exact absurd rfl hp
  | 0 | (Int.ofNat (_ + 2)) | (Int.negSucc _) => rfl

private lemma intTwoComplex_homology_subsingleton_of_ne_zero (p : ℤ) (hp : p ≠ 0) :
    Subsingleton (intTwoComplex.homology p) := by
  by_cases hp1 : p = 1
  · subst hp1
    have hd_inj : Function.Injective (intTwoComplex.d 1 0).hom := fun (x : ℤ) (y : ℤ) hxy ↦ by
      have h' : (2 : ℤ) * x = (2 : ℤ) * y := hxy
      change x = y; omega
    have : Subsingleton (intTwoComplex.cycles 1) := ⟨fun c₁ c₂ ↦ by
      apply (ModuleCat.mono_iff_injective (intTwoComplex.iCycles 1)).mp inferInstance
      apply hd_inj
      have h1 : ((intTwoComplex.iCycles 1 ≫ intTwoComplex.d 1 0).hom c₁) = 0 := by
        rw [HomologicalComplex.iCycles_d]; rfl
      have h2 : ((intTwoComplex.iCycles 1 ≫ intTwoComplex.d 1 0).hom c₂) = 0 := by
        rw [HomologicalComplex.iCycles_d]; rfl
      exact h1.trans h2.symm⟩
    exact Function.Surjective.subsingleton
      ((ModuleCat.epi_iff_surjective (intTwoComplex.homologyπ 1)).mp inferInstance)
  · have : Subsingleton (intTwoComplex.X p) := by
      match p with
      | 0 => exact absurd rfl hp
      | 1 => exact absurd rfl hp1
      | (Int.ofNat (_ + 2)) | (Int.negSucc _) => exact inferInstanceAs (Subsingleton PUnit)
    have : Subsingleton (intTwoComplex.cycles p) :=
      Function.Injective.subsingleton
        ((ModuleCat.mono_iff_injective (intTwoComplex.iCycles p)).mp inferInstance)
    exact Function.Surjective.subsingleton
      ((ModuleCat.epi_iff_surjective (intTwoComplex.homologyπ p)).mp inferInstance)

private lemma projective_of_subsingleton {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Subsingleton M] :
    Module.Projective R M :=
  Module.Projective.of_split (0 : M →ₗ[R] PUnit.{1}) (0 : PUnit.{1} →ₗ[R] M)
    (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

private noncomputable def zmod2UnitCochain :
    TotHomObj intTwoComplex
      ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of ℤ (ZMod 2))) 1
  | ⟨⟨1, 0⟩, _⟩ =>
    ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ (ZMod 2))).inv
  | _ => 0

private lemma intTwoComplex_totHom_zmod2_d_zero_one :
    let Q : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
      (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of ℤ (ZMod 2))
    (totHom intTwoComplex Q).d 0 1 = 0 := by
  intro Q
  ext f : 2; funext ⟨⟨p, q⟩, hpq⟩
  change ((totHom intTwoComplex Q).d 0 1).hom f ⟨⟨p, q⟩, hpq⟩ = 0
  rw [totHom_d_apply intTwoComplex Q 0 1 (by omega) f p q hpq,
    HomologicalComplex.single_obj_d, comp_zero, zero_sub]
  by_cases hp1 : p = 1
  · subst hp1
    have hq0 : q = 0 := by omega
    subst hq0
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    let k : ℤ := x
    let y : intTwoComplex.X 0 := x
    have h2 : (intTwoComplex.d 1 0).hom x = y + y := show (2 : ℤ) * k = k + k by omega
    have htwo : ∀ z : Q.X 0, z + z = 0 := fun z ↦ by
      let eQ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ (ZMod 2))
      apply (ModuleCat.mono_iff_injective eQ.hom).mp inferInstance
      rw [map_add, map_zero]; exact CharTwo.add_self_eq_zero (eQ.hom.hom z)
    let f00 : intTwoComplex.X 0 ⟶ Q.X 0 := f ⟨⟨0, 0⟩, by omega⟩
    change -(((0 : ℤ).negOnePow • (intTwoComplex.d 1 0 ≫ f00)).hom x) = 0
    simp only [Int.negOnePow_zero, one_smul, ModuleCat.hom_comp, LinearMap.comp_apply,
      h2, map_add, htwo, neg_zero]
  · rw [intTwoComplex_d_eq_zero_of_ne_one hp1, zero_comp, smul_zero, neg_zero]

private lemma intTwoComplex_totHom_zmod2_d_one_two :
    let Q : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
      (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of ℤ (ZMod 2))
    (totHom intTwoComplex Q).d 1 2 = 0 := by
  intro Q
  ext f : 2; funext ⟨⟨p, q⟩, hpq⟩
  change ((totHom intTwoComplex Q).d 1 2).hom f ⟨⟨p, q⟩, hpq⟩ = 0
  rw [totHom_d_apply intTwoComplex Q 1 2 (by omega) f p q hpq,
    HomologicalComplex.single_obj_d, comp_zero, zero_sub]
  by_cases hp1 : p = 1
  · have hQ0 : IsZero (Q.X q) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ (ZMod 2))
        q (by omega)
    rw [hQ0.eq_of_tgt (intTwoComplex.d p (p - 1) ≫ _) 0, smul_zero, neg_zero]
  · rw [intTwoComplex_d_eq_zero_of_ne_one hp1, zero_comp, smul_zero, neg_zero]

private theorem totHom_int_single_zero_witness :
    let P : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
      (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ)
    let Q : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
      (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)
    Nontrivial ((totHom P Q).homology 0) ∧
      Nontrivial (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = 0 },
        (P.homology pq.1.1 ⟶ Q.homology pq.1.2)) ∧
      Subsingleton (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = -1 },
        CategoryTheory.Abelian.Ext (P.homology pq.1.1) (Q.homology pq.1.2) 1) := by
  intro P Q
  -- Step 1: verify degreewise projectivity of `P`, `H_*(P)`, and boundaries `d_P(P_n)`
  have hP : ∀ n : ℤ, Module.Projective ℤ (P.X n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      exact Module.Projective.of_equiv
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
          (ModuleCat.of ℤ ℤ)).toLinearEquiv.symm
    · have : Subsingleton (P.X n) :=
        (ModuleCat.isZero_iff_subsingleton (M := P.X n)).mp
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 (ModuleCat.of ℤ ℤ) n hn)
      exact projective_of_subsingleton (R := ℤ) _
  have hH : ∀ p : ℤ, Module.Projective ℤ (P.homology p) := fun p ↦ by
    by_cases hp : p = 0
    · subst hp
      exact Module.Projective.of_equiv
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) 0
          (ModuleCat.of ℤ ℤ)).toLinearEquiv.symm
    · have : Subsingleton (P.homology p) :=
        (ModuleCat.isZero_iff_subsingleton (M := P.homology p)).mp
          (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℤ) 0
            (ModuleCat.of ℤ ℤ) p hp)
      exact projective_of_subsingleton (R := ℤ) _
  obtain ⟨e⟩ := hom_total_cohomology_iso_of_projective_homology P Q hP (fun n ↦ by
    have hd0 : P.d n (n - 1) = 0 :=
      HomologicalComplex.single_obj_d (ComplexShape.down ℤ) 0 (ModuleCat.of ℤ ℤ) n (n - 1)
    have : Subsingleton (LinearMap.range (P.d n (n - 1)).hom) :=
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (by
        rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; simp [hd0])⟩
    exact @projective_of_subsingleton ℤ _ _ _ (LinearMap.range (P.d n (n - 1)).hom).module _) hH 0
  -- Step 2: exhibit a nonzero `(0, 0)` homomorphism and subsingleton `Ext¹` factor
  have hntH : Nontrivial (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = 0 },
      (P.homology pq.1.1 ⟶ Q.homology pq.1.2)) := by
    let eP := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) 0 (ModuleCat.of ℤ ℤ)
    let eQ := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)
    let φ : ∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = 0 }, (P.homology pq.1.1 ⟶ Q.homology pq.1.2) :=
      fun pq ↦
        if h : pq.1.1 = 0 ∧ pq.1.2 = 0 then by
          rcases pq with ⟨⟨p, q⟩, hpq⟩; rcases h with ⟨rfl, rfl⟩; exact eP.hom ≫ eQ.inv
        else 0
    refine ⟨⟨φ, 0, fun h ↦ ?_⟩⟩
    have h00 := congrFun h ⟨⟨0, 0⟩, by omega⟩
    simp only [φ, and_self, ↓reduceDIte] at h00
    have h1 := congrArg (fun k ↦ (eP.inv ≫ k ≫ eQ.hom).hom (1 : ℤ)) h00
    simp only [Pi.zero_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      comp_zero, zero_comp, ModuleCat.hom_id, ModuleCat.hom_zero,
      LinearMap.id_apply, LinearMap.zero_apply] at h1
    exact one_ne_zero h1
  have hsubE : Subsingleton (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = -1 },
      CategoryTheory.Abelian.Ext (P.homology pq.1.1) (Q.homology pq.1.2) 1) := ⟨fun a b ↦ by
    funext pq
    have := hH pq.1.1
    have : Projective (P.homology pq.1.1) := inferInstance
    rw [CategoryTheory.Abelian.Ext.eq_zero_of_projective (a pq),
      CategoryTheory.Abelian.Ext.eq_zero_of_projective (b pq)]⟩
  exact ⟨e.toLinearEquiv.toEquiv.nontrivial, hntH, hsubE⟩

private theorem totHom_int_zmod2_ext_witness :
    let Q : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
      (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of ℤ (ZMod 2))
    (∀ n : ℤ, Module.Projective ℤ (intTwoComplex.X n)) ∧
      Nontrivial ((totHom intTwoComplex Q).homology 1) ∧
      Subsingleton (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = 1 },
        (intTwoComplex.homology pq.1.1 ⟶ Q.homology pq.1.2)) ∧
      Nontrivial (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = 0 },
        CategoryTheory.Abelian.Ext (intTwoComplex.homology pq.1.1) (Q.homology pq.1.2) 1) := by
  intro Q
  refine ⟨intTwoComplex_projective, ?_⟩
  -- Step 1: show the degree-1 `Hom` product vanishes by support separation
  have hsubH : Subsingleton (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = 1 },
      (intTwoComplex.homology pq.1.1 ⟶ Q.homology pq.1.2)) := ⟨fun a b ↦ by
    funext ⟨⟨p, q⟩, hpq⟩
    by_cases hp : p = 0
    · subst hp
      have : Subsingleton (Q.homology q) :=
        (ModuleCat.isZero_iff_subsingleton (M := Q.homology q)).mp
          (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0
            (ModuleCat.of ℤ (ZMod 2)) q (by omega))
      ext x; exact Subsingleton.elim _ _
    · have : Subsingleton (intTwoComplex.homology p) :=
        intTwoComplex_homology_subsingleton_of_ne_zero p hp
      ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  -- Step 2: show `H¹(Tot(Hom(intTwoComplex, Q)))` is isomorphic to the nontrivial `Tot¹`
  have hd01 : (totHom intTwoComplex Q).d 0 1 = 0 := intTwoComplex_totHom_zmod2_d_zero_one
  have hd12 : (totHom intTwoComplex Q).d 1 2 = 0 := intTwoComplex_totHom_zmod2_d_one_two
  have hntX1 : Nontrivial ((totHom intTwoComplex Q).X 1) := by
    let eQ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ (ZMod 2))
    refine ⟨⟨zmod2UnitCochain, 0, fun h ↦ ?_⟩⟩
    have h10 : zmod2UnitCochain ⟨⟨1, 0⟩, rfl⟩ = 0 := congrFun h ⟨⟨1, 0⟩, rfl⟩
    have h1 := congrArg (fun k ↦ (k ≫ eQ.hom).hom (1 : ℤ)) h10
    change ((ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap ≫
      eQ.inv ≫ eQ.hom).hom (1 : ℤ)) = 0 at h1
    rw [Iso.inv_hom_id, Category.comp_id] at h1
    exact one_ne_zero (h1 : (1 : ZMod 2) = 0)
  have := (totHom intTwoComplex Q).isIso_homologyπ 0 1 (by simp) hd01
  have := (totHom intTwoComplex Q).isIso_iCycles 1 2 (by simp) hd12
  let hIsoH1 : (totHom intTwoComplex Q).homology 1 ≅ (totHom intTwoComplex Q).X 1 :=
    (asIso ((totHom intTwoComplex Q).homologyπ 1)).symm ≪≫
      asIso ((totHom intTwoComplex Q).iCycles 1)
  have : Nontrivial ((totHom intTwoComplex Q).homology 1) :=
    hIsoH1.toLinearEquiv.toEquiv.nontrivial
  -- Step 3: conclude nontriviality of the `Ext¹` product via the PID UCT short exact sequence
  obtain ⟨f, g, hfg, hSE⟩ :=
    hom_total_cohomology_shortExact_of_isPrincipalIdealRing intTwoComplex Q
      intTwoComplex_projective 1
  have hntE : Nontrivial (∀ pq : { pq : ℤ × ℤ // pq.1 + pq.2 = 0 },
      CategoryTheory.Abelian.Ext (intTwoComplex.homology pq.1.1) (Q.homology pq.1.2) 1) := by
    obtain ⟨y₁, y₂, hy⟩ := exists_pair_ne ((totHom intTwoComplex Q).homology 1)
    obtain ⟨e₁, rfl⟩ := (moduleCat_exact_iff_mem _ hSE.exact y₁).mp (Subsingleton.elim _ _)
    obtain ⟨e₂, rfl⟩ := (moduleCat_exact_iff_mem _ hSE.exact y₂).mp (Subsingleton.elim _ _)
    exact ⟨⟨e₁, e₂, fun he ↦ hy (congrArg f.hom he)⟩⟩
  exact ⟨inferInstance, hsubH, hntE⟩

end Examples

end PaperLib.ChainComplex
