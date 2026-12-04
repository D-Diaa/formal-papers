/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.AuslanderReiten.GorensteinProjective.Defs
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Homology.GorensteinProjective.Basic
public import TauCeti.Algebra.Homology.GorensteinProjective.TotallyReflexive

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import TauCeti.Algebra.Homology.GorensteinProjective.Presentation
import TauCeti.Algebra.Homology.GorensteinProjective.Projective
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.CategoryTheory.Preadditive.Indecomposable
import TauCeti.CategoryTheory.Skeletal
import TauCeti.LinearAlgebra.Exact

/-!
# Duality, Retract Stability, and `Ext` Symmetry for Gorenstein Projective Modules

This module develops Auslander–Bridger duality and retract stability for finitely generated
Gorenstein projective modules over associative unital rings, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Retract stability**: retract closure of `TauCeti.IsTotallyReflexive` over any ring `A`,
   yielding retract stability `(TauCeti.IsGorensteinProjective.{u} A).IsStableUnderRetracts` over
   two-sided Noetherian rings (`[IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]`).
2. **Dual complete resolutions and categorical duality**: dualizing a totally acyclic complex
   `P` at shifted degrees `-1 - n` produces a complete resolution of `M* = Hom_A(M, A)` over
   `Aᵐᵒᵖ`, establishing `PaperLib.IsGorensteinProjective.opDual` and the categorical duality
   `PaperLib.GorensteinProjectiveModuleCat.dualEquivalence :`
   `TauCeti.GorensteinProjectiveModuleCat.{u} A ≌`
   `(TauCeti.GorensteinProjectiveModuleCat.{u} Aᵐᵒᵖ)ᵒᵖ` over any ring `A`.
3. **Positive-degree `Ext` duality and CM-finite symmetry**: dimension shifting along complete
   resolutions gives `Ext^{k+1}_A(M, N) ≃+ Ext^{k+1}_{Aᵐᵒᵖ}(N*, M*)` for all Gorenstein
   projective modules `M, N` and `k : ℕ`, implying self-orthogonality duality
   (`PaperLib.IsGorensteinProjective.isSelfOrthogonal_opDual_iff`) and left–right symmetry of
   CM-finiteness (`PaperLib.isCMFinite_mulOpposite_iff`).

## Main declarations

* `PaperLib.IsTotallyReflexive.of_retract`,
  `PaperLib.instIsStableUnderRetractsIsGorensteinProjective`.
* `PaperLib.IsGorensteinProjective.opDual`, `PaperLib.IsGorensteinProjective.unopDual`.
* `PaperLib.GorensteinProjectiveModuleCat.dualFunctor`,
  `PaperLib.GorensteinProjectiveModuleCat.unopDualFunctor`,
  `PaperLib.GorensteinProjectiveModuleCat.unopDualEvalMap`,
  `PaperLib.GorensteinProjectiveModuleCat.unopDualEvalMap_bijective`,
  `PaperLib.GorensteinProjectiveModuleCat.dualEquivalence`.
* `PaperLib.IsGorensteinProjective.extAddEquivOpDual`,
  `PaperLib.IsGorensteinProjective.ext_eq_zero_opDual_iff`,
  `PaperLib.IsGorensteinProjective.isSelfOrthogonal_opDual_iff`,
  `PaperLib.isCMFinite_mulOpposite_iff`.

## References

* M. Auslander and M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. **94**,
  American Mathematical Society, 1969, `doi:10.1090/memo/0094`.
* E. E. Enochs and O. M. G. Jenda, *Relative Homological Algebra*, Walter de Gruyter, 2000,
  `doi:10.1515/9783110803662`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**,
  Springer-Verlag, 1999, `doi:10.1007/978-1-4612-0525-8`.

## Tags

Gorenstein projective module, Auslander–Bridger duality, totally reflexive module,
retract stability, Cohen–Macaulay finite
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti

universe u

namespace PaperLib

/-! ### 1. Retract Stability of Totally Reflexive and Gorenstein Projective Modules -/

section Retract

variable {A : Type u} [Ring A]

/-- Totally reflexive modules are closed under retracts over any ring `A`. -/
theorem IsTotallyReflexive.of_retract {M N : ModuleCat.{u} A} (r : Retract M N)
    (hN : IsTotallyReflexive A N) : IsTotallyReflexive A M := by
  have := hN.finite
  have hMfin : Module.Finite A M :=
    Module.Finite.of_surjective r.r.hom fun x ↦
      ⟨r.i.hom x, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom r.retract) x⟩
  have hbij : Function.Bijective (opDualEval A M) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun F ↦ ?_⟩
    · have hix : opDualEval A N (r.i.hom x) = 0 := by
        rw [opDualEval_naturality, hx, map_zero]
      have hix0 : r.i.hom x = 0 :=
        hN.bijective_opDualEval.1 (hix.trans (map_zero (opDualEval A N)).symm)
      have hretract := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom r.retract) x
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
        LinearMap.id_apply] at hretract
      rw [← hretract, hix0, map_zero]
    · obtain ⟨y, hy⟩ :=
        hN.bijective_opDualEval.2 ((r.i.hom.lcomp Aᵐᵒᵖ A).lcomp A A F)
      refine ⟨r.r.hom y, LinearMap.ext fun φ ↦ ?_⟩
      have hyφ := LinearMap.congr_fun hy (φ ∘ₗ r.r.hom)
      simp only [opDualEval_apply] at hyφ ⊢
      have hcomp : (φ ∘ₗ r.r.hom) ∘ₗ r.i.hom = φ := by
        ext z
        have hretract := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom r.retract) z
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
          LinearMap.id_apply] at hretract
        simp [hretract]
      change φ (r.r.hom y) = F φ
      have hhy : (φ ∘ₗ r.r.hom) y = F ((r.i.hom.lcomp Aᵐᵒᵖ A) (φ ∘ₗ r.r.hom)) := hyφ
      have hl : (r.i.hom.lcomp Aᵐᵒᵖ A) (φ ∘ₗ r.r.hom) = (φ ∘ₗ r.r.hom) ∘ₗ r.i.hom := rfl
      rw [hl, hcomp] at hhy
      exact hhy
  have hExt : ∀ (k : ℕ) (e : Ext.{u} M (ModuleCat.of A A) (k + 1)), e = 0 :=
    fun k ↦ (ObjectProperty.posExtLeftOrthogonalObj_iff (ModuleCat.of A A) M).mp
      ((ObjectProperty.posExtLeftOrthogonalObj (ModuleCat.of A A)).prop_of_retract r
        ((ObjectProperty.posExtLeftOrthogonalObj_iff (ModuleCat.of A A) N).mpr hN.ext_eq_zero)) k
  let rDual : Retract (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M))
      (ModuleCat.of Aᵐᵒᵖ (Module.Dual A N)) :=
    { i := ModuleCat.ofHom (r.r.hom.lcomp Aᵐᵒᵖ A)
      r := ModuleCat.ofHom (r.i.hom.lcomp Aᵐᵒᵖ A)
      retract := by
        ext φ x
        have hretract := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom r.retract) x
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
          LinearMap.id_apply] at hretract
        simp [hretract] }
  have hExtDual :
      ∀ (k : ℕ)
        (e : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M)) (ModuleCat.of Aᵐᵒᵖ A) (k + 1)),
        e = 0 :=
    fun k ↦ (ObjectProperty.posExtLeftOrthogonalObj_iff (ModuleCat.of Aᵐᵒᵖ A) _).mp
      ((ObjectProperty.posExtLeftOrthogonalObj (ModuleCat.of Aᵐᵒᵖ A)).prop_of_retract rDual
        ((ObjectProperty.posExtLeftOrthogonalObj_iff (ModuleCat.of Aᵐᵒᵖ A) _).mpr
          hN.ext_dual_eq_zero)) k
  exact ⟨hMfin, hbij, hExt, hExtDual⟩

end Retract

/-- Over a left and right Noetherian ring, Gorenstein projective modules are closed under retracts
(direct summands). -/
scoped instance instIsStableUnderRetractsIsGorensteinProjective (A : Type u) [Ring A]
    [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ] :
    (IsGorensteinProjective.{u} A).IsStableUnderRetracts where
  of_retract r hN :=
    (IsTotallyReflexive.of_retract r hN.isTotallyReflexive).isGorensteinProjective

/-! ### 2. Opposite Duals of Complete Resolutions -/

section DualComplex

private noncomputable def doubleOpDualEquiv (A : Type u) [Ring A] (M : Type u) [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Module.Projective A M] :
    M ≃ₛₗ[RingHomClass.toRingHom (RingEquiv.opOp A)]
      Module.Dual Aᵐᵒᵖ (Module.Dual A M) :=
  (opDualEvalEquiv A M).trans (opDualCodomainEquiv A (Module.Dual A M))

@[simp]
private lemma doubleOpDualEquiv_apply {A : Type u} [Ring A] {M : Type u} [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Module.Projective A M] (x : M) (φ : Module.Dual A M) :
    doubleOpDualEquiv A M x φ = MulOpposite.op (φ x) := by
  simp [doubleOpDualEquiv]

variable {A : Type u} [Ring A]

private noncomputable abbrev opDualComplex (P : CochainComplex (ModuleCat.{u} A) ℤ) :
    CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ where
  X n := ModuleCat.of Aᵐᵒᵖ (Module.Dual A (P.X (-1 - n)))
  d i j :=
    if _h : i + 1 = j then
      ModuleCat.ofHom ((P.d (-1 - j) (-1 - i)).hom.lcomp Aᵐᵒᵖ A)
    else 0
  shape i j hij := by
    have hij' : ¬(i + 1 = j) := hij
    simp [hij']
  d_comp_d' i j k hij hjk := by
    have hij' : i + 1 = j := hij
    have hjk' : j + 1 = k := hjk
    simp only [hij', hjk', ↓reduceDIte]
    ext φ x
    have hcomp := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (P.d_comp_d (-1 - k) (-1 - j) (-1 - i))) x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hcomp
    simp [hcomp]

private lemma opDualComplex_d_apply {P : CochainComplex (ModuleCat.{u} A) ℤ} {i j : ℤ}
    (h : i + 1 = j) (φ : Module.Dual A (P.X (-1 - i))) (x : P.X (-1 - j)) :
    ((opDualComplex P).d i j).hom φ x = φ ((P.d (-1 - j) (-1 - i)).hom x) := by
  simp [h]

private theorem isTotallyAcyclic_opDualComplex {P : CochainComplex (ModuleCat.{u} A) ℤ}
    (hP : P.IsTotallyAcyclic) : (opDualComplex P).IsTotallyAcyclic where
  finite n := by
    have := hP.finite (-1 - n)
    have : Projective (P.X (-1 - n)) := hP.projective (-1 - n)
    have : Module.Projective A (P.X (-1 - n)) := (P.X (-1 - n)).projective_of_module_projective
    exact oppositeDual_finite
  projective n := by
    have := hP.finite (-1 - n)
    have : Projective (P.X (-1 - n)) := hP.projective (-1 - n)
    have : Module.Projective A (P.X (-1 - n)) := (P.X (-1 - n)).projective_of_module_projective
    exact ModuleCat.projective_of_categoryTheory_projective _
  acyclic n := by
    rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
    refine (ShortComplex.moduleCat_exact_iff _).mpr fun φ hφ ↦ ?_
    let φ' : Module.Dual A (P.X (-1 - n)) := φ
    have hφ' : LinearMap.lcomp Aᵐᵒᵖ A (P.d (-1 - (n + 1)) (-1 - n)).hom φ' = 0 := by
      ext x
      have hφx : ((opDualComplex P).d n (n + 1)).hom φ' x = 0 := LinearMap.congr_fun hφ x
      rw [opDualComplex_d_apply rfl φ' x] at hφx
      exact hφx
    obtain ⟨ψ, hψ⟩ :=
      (hP.exact_dual (-1 - (n + 1)) (-1 - n) (-1 - (n - 1)) (by omega) (by omega) φ').mp hφ'
    refine ⟨ψ, ?_⟩
    apply LinearMap.ext
    intro x
    change ((opDualComplex P).d (n - 1) n).hom ψ x = φ' x
    rw [opDualComplex_d_apply (sub_add_cancel n 1) ψ x]
    exact LinearMap.congr_fun hψ x
  exact_dual i j k hij hjk := by
    have hij' : i + 1 = j := hij
    have hjk' : j + 1 = k := hjk
    have := hP.finite (-1 - i)
    have : Projective (P.X (-1 - i)) := hP.projective (-1 - i)
    have : Module.Projective A (P.X (-1 - i)) := (P.X (-1 - i)).projective_of_module_projective
    have := hP.finite (-1 - j)
    have : Projective (P.X (-1 - j)) := hP.projective (-1 - j)
    have : Module.Projective A (P.X (-1 - j)) := (P.X (-1 - j)).projective_of_module_projective
    have := hP.finite (-1 - k)
    have : Projective (P.X (-1 - k)) := hP.projective (-1 - k)
    have : Module.Projective A (P.X (-1 - k)) := (P.X (-1 - k)).projective_of_module_projective
    let ei := doubleOpDualEquiv A (P.X (-1 - i))
    let ej := doubleOpDualEquiv A (P.X (-1 - j))
    let ek := doubleOpDualEquiv A (P.X (-1 - k))
    have hex : ∀ x : P.X (-1 - j), (P.d (-1 - j) (-1 - i)).hom x = 0 →
        ∃ y : P.X (-1 - k), (P.d (-1 - k) (-1 - j)).hom y = x := by
      have ha := hP.acyclic (-1 - j)
      rw [HomologicalComplex.exactAt_iff' _ (-1 - k) (-1 - j) (-1 - i)
        (by simp; omega) (by simp; omega), ShortComplex.moduleCat_exact_iff] at ha
      exact ha
    intro F
    constructor
    · intro hF
      have hy : (P.d (-1 - j) (-1 - i)).hom (ej.symm F) = 0 := by
        apply ei.injective
        rw [map_zero]
        ext φ
        have hFφ : F (((opDualComplex P).d i j).hom φ) = 0 := by
          have h1 := LinearMap.congr_fun hF φ
          rw [LinearMap.lcomp_apply', LinearMap.comp_apply, LinearMap.zero_apply] at h1
          exact h1
        have hF' : (doubleOpDualEquiv A (P.X (-1 - j)) (ej.symm F))
            (((opDualComplex P).d i j).hom φ) =
            F (((opDualComplex P).d i j).hom φ) :=
          LinearMap.congr_fun (ej.apply_symm_apply F) (((opDualComplex P).d i j).hom φ)
        rw [doubleOpDualEquiv_apply, opDualComplex_d_apply hij'] at hF'
        rw [doubleOpDualEquiv_apply, hF', hFφ]
        rfl
      obtain ⟨x, hx⟩ := hex (ej.symm F) hy
      refine ⟨ek x, ?_⟩
      ext φ
      change (doubleOpDualEquiv A (P.X (-1 - k)) x) (((opDualComplex P).d j k).hom φ) = F φ
      rw [doubleOpDualEquiv_apply, opDualComplex_d_apply hjk', hx]
      have hF' : (doubleOpDualEquiv A (P.X (-1 - j)) (ej.symm F)) φ = F φ :=
        LinearMap.congr_fun (ej.apply_symm_apply F) φ
      rw [doubleOpDualEquiv_apply] at hF'
      exact hF'
    · rintro ⟨G, rfl⟩
      ext φ
      rw [LinearMap.lcomp_apply', LinearMap.lcomp_apply', LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.zero_apply]
      have hdd := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (P.d_comp_d (-1 - k) (-1 - j) (-1 - i))) (ek.symm G)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at hdd
      have hG' : (doubleOpDualEquiv A (P.X (-1 - k)) (ek.symm G))
          (((opDualComplex P).d j k).hom (((opDualComplex P).d i j).hom φ)) =
          G (((opDualComplex P).d j k).hom (((opDualComplex P).d i j).hom φ)) :=
        LinearMap.congr_fun (ek.apply_symm_apply G) _
      rw [← hG', doubleOpDualEquiv_apply, opDualComplex_d_apply hjk',
        opDualComplex_d_apply hij', hdd, map_zero, MulOpposite.op_zero]

private noncomputable def opDualComplexCyclesZeroIso {P : CochainComplex (ModuleCat.{u} A) ℤ}
    (hP : P.IsTotallyAcyclic) :
    (opDualComplex P).cycles 0 ≅ ModuleCat.of Aᵐᵒᵖ (Module.Dual A (P.cycles 0)) := by
  have hS : (ShortComplex.mk (P.iCycles (-1)) (P.toCycles (-1) 0)
      (P.iCycles_toCycles (-1) 0)).ShortExact :=
    P.shortExact_mk_iCycles_toCycles (-1) 0 (by simp) (hP.acyclic 0)
  have hSdual := hS.moduleCatOpDual (hP.exists_extend_iCycles (-1))
  have hSc := ((opDualComplex P).sc' (-1) 0 1).moduleCatCyclesIso
  have hcyc := (opDualComplex P).cyclesIsoSc' (-1) 0 1 (by simp) (by simp)
  have hepi21 : Epi (P.toCycles (-2) (-1)) := by
    have hEx1 : (P.sc' (-2) (-1) 0).Exact := by
      have ha := hP.acyclic (-1)
      rwa [HomologicalComplex.exactAt_iff' P (-2) (-1) 0 (by simp) (by simp)] at ha
    have heq : P.toCycles (-2) (-1) =
        (P.sc' (-2) (-1) 0).toCycles ≫ (P.cyclesIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv := by
      apply (cancel_mono (P.iCycles (-1))).mp
      rw [P.toCycles_i, Category.assoc, P.cyclesIsoSc'_inv_iCycles, ShortComplex.toCycles_i]
      rfl
    rw [heq]
    have := hEx1.epi_toCycles
    infer_instance
  have hsurj21 : Function.Surjective (P.toCycles (-2) (-1)).hom :=
    (ModuleCat.epi_iff_surjective _).mp hepi21
  have hinj21 : Function.Injective ((P.toCycles (-2) (-1)).hom.lcomp Aᵐᵒᵖ A) :=
    LinearMap.lcomp_injective_of_surjective _ hsurj21
  have hker : LinearMap.ker ((opDualComplex P).d 0 1).hom =
      LinearMap.range ((P.toCycles (-1) 0).hom.lcomp Aᵐᵒᵖ A) := by
    have hdualExact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      hSdual.exact
    have hkerDual := hdualExact.linearMap_ker_eq
    change LinearMap.ker (LinearMap.lcomp Aᵐᵒᵖ A (P.iCycles (-1)).hom) =
        LinearMap.range (LinearMap.lcomp Aᵐᵒᵖ A (P.toCycles (-1) 0).hom) at hkerDual
    rw [← hkerDual]
    ext φ
    simp only [LinearMap.mem_ker]
    have hgapp : ((opDualComplex P).d 0 1).hom φ = ((P.d (-2) (-1)).hom.lcomp Aᵐᵒᵖ A) φ := by
      ext x
      exact opDualComplex_d_apply rfl φ x
    have hd : (P.d (-2) (-1)).hom = (P.iCycles (-1)).hom ∘ₗ (P.toCycles (-2) (-1)).hom := by
      rw [← ModuleCat.hom_comp, P.toCycles_i]
    rw [hgapp, hd]
    have hcomp : ((P.iCycles (-1)).hom ∘ₗ (P.toCycles (-2) (-1)).hom).lcomp Aᵐᵒᵖ A =
        (P.toCycles (-2) (-1)).hom.lcomp Aᵐᵒᵖ A ∘ₗ (P.iCycles (-1)).hom.lcomp Aᵐᵒᵖ A := by
      ext ψ x
      rfl
    rw [hcomp, LinearMap.comp_apply]
    exact ⟨fun h ↦ hinj21 (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
  have hinj10 : Function.Injective ((P.toCycles (-1) 0).hom.lcomp Aᵐᵒᵖ A) :=
    LinearMap.lcomp_injective_of_surjective _ hS.moduleCat_surjective_g
  let eq0 : LinearMap.ker ((opDualComplex P).sc' (-1) 0 1).g.hom ≃ₗ[Aᵐᵒᵖ]
      LinearMap.ker ((opDualComplex P).d 0 1).hom :=
    LinearEquiv.ofEq _ _ rfl
  let eq1 : LinearMap.ker ((opDualComplex P).d 0 1).hom ≃ₗ[Aᵐᵒᵖ]
      LinearMap.range ((P.toCycles (-1) 0).hom.lcomp Aᵐᵒᵖ A) :=
    LinearEquiv.ofEq _ _ hker
  let eq2 : Module.Dual A (P.cycles 0) ≃ₗ[Aᵐᵒᵖ]
      LinearMap.range ((P.toCycles (-1) 0).hom.lcomp Aᵐᵒᵖ A) :=
    LinearEquiv.ofInjective _ hinj10
  exact hcyc ≪≫ hSc ≪≫ (eq0.trans (eq1.trans eq2.symm)).toModuleIso

/-- If `M` is a finitely generated Gorenstein projective left `A`-module, then its opposite dual
`M* = Hom_A(M, A)` is a finitely generated Gorenstein projective left `Aᵐᵒᵖ`-module (over any ring
`A`). -/
theorem IsGorensteinProjective.opDual {M : ModuleCat.{u} A} (hM : IsGorensteinProjective A M) :
    IsGorensteinProjective Aᵐᵒᵖ (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M)) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := (isGorensteinProjective_iff M).mp hM
  rw [isGorensteinProjective_iff]
  refine ⟨opDualComplex P, isTotallyAcyclic_opDualComplex hP,
    ⟨opDualComplexCyclesZeroIso hP ≪≫
      (LinearEquiv.congrLeft A Aᵐᵒᵖ e.toLinearEquiv).toModuleIso⟩⟩

private noncomputable abbrev unopDualComplex (P : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ) :
    CochainComplex (ModuleCat.{u} A) ℤ where
  X n := ModuleCat.of A (P.X (-1 - n) →ₗ[Aᵐᵒᵖ] A)
  d i j :=
    if _h : i + 1 = j then
      ModuleCat.ofHom ((P.d (-1 - j) (-1 - i)).hom.lcomp A A)
    else 0
  shape i j hij := by
    have hij' : ¬(i + 1 = j) := hij
    simp [hij']
  d_comp_d' i j k hij hjk := by
    have hij' : i + 1 = j := hij
    have hjk' : j + 1 = k := hjk
    simp only [hij', hjk', ↓reduceDIte]
    ext φ x
    have hcomp := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (P.d_comp_d (-1 - k) (-1 - j) (-1 - i))) x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hcomp
    simp [hcomp]

private lemma unopDualComplex_d_apply {P : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ} {i j : ℤ}
    (h : i + 1 = j) (φ : P.X (-1 - i) →ₗ[Aᵐᵒᵖ] A) (x : P.X (-1 - j)) :
    ((unopDualComplex P).d i j).hom φ x = φ ((P.d (-1 - j) (-1 - i)).hom x) := by
  simp [h]

private theorem isTotallyAcyclic_unopDualComplex {P : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ}
    (hP : P.IsTotallyAcyclic) : (unopDualComplex P).IsTotallyAcyclic where
  finite n := by
    have := hP.finite (-1 - n)
    have : Projective (P.X (-1 - n)) := hP.projective (-1 - n)
    have : Module.Projective Aᵐᵒᵖ (P.X (-1 - n)) := (P.X (-1 - n)).projective_of_module_projective
    exact unopDual_finite A (P.X (-1 - n))
  projective n := by
    have := hP.finite (-1 - n)
    have : Projective (P.X (-1 - n)) := hP.projective (-1 - n)
    have : Module.Projective Aᵐᵒᵖ (P.X (-1 - n)) := (P.X (-1 - n)).projective_of_module_projective
    have : Module.Projective A (P.X (-1 - n) →ₗ[Aᵐᵒᵖ] A) := unopDual_projective A (P.X (-1 - n))
    exact ModuleCat.projective_of_categoryTheory_projective _
  acyclic n := by
    rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
    refine (ShortComplex.moduleCat_exact_iff _).mpr fun φ hφ ↦ ?_
    let φ' : P.X (-1 - n) →ₗ[Aᵐᵒᵖ] A := φ
    have hφ' : LinearMap.lcomp (Aᵐᵒᵖ)ᵐᵒᵖ Aᵐᵒᵖ (P.d (-1 - (n + 1)) (-1 - n)).hom
        (opDualCodomainEquiv A (P.X (-1 - n)) φ') = 0 := by
      ext x
      have hφx : ((unopDualComplex P).d n (n + 1)).hom φ' x = 0 := LinearMap.congr_fun hφ x
      rw [unopDualComplex_d_apply rfl φ' x] at hφx
      simp only [LinearMap.lcomp_apply', LinearMap.comp_apply, opDualCodomainEquiv_apply,
        LinearMap.zero_apply, hφx, MulOpposite.op_zero]
    obtain ⟨ψ, hψ⟩ :=
      (hP.exact_dual (-1 - (n + 1)) (-1 - n) (-1 - (n - 1)) (by omega) (by omega)
        (opDualCodomainEquiv A (P.X (-1 - n)) φ')).mp hφ'
    refine ⟨(opDualCodomainEquiv A (P.X (-1 - (n - 1)))).symm ψ, ?_⟩
    apply LinearMap.ext
    intro x
    change ((unopDualComplex P).d (n - 1) n).hom
      ((opDualCodomainEquiv A (P.X (-1 - (n - 1)))).symm ψ) x = φ' x
    rw [unopDualComplex_d_apply (sub_add_cancel n 1), opDualCodomainEquiv_symm_apply]
    have hψx := LinearMap.congr_fun hψ x
    simp only [LinearMap.lcomp_apply', LinearMap.comp_apply, opDualCodomainEquiv_apply] at hψx
    rw [hψx, MulOpposite.unop_op]
  exact_dual i j k hij hjk := by
    have hij' : i + 1 = j := hij
    have hjk' : j + 1 = k := hjk
    have := hP.finite (-1 - i)
    have : Projective (P.X (-1 - i)) := hP.projective (-1 - i)
    have : Module.Projective Aᵐᵒᵖ (P.X (-1 - i)) := (P.X (-1 - i)).projective_of_module_projective
    have := hP.finite (-1 - j)
    have : Projective (P.X (-1 - j)) := hP.projective (-1 - j)
    have : Module.Projective Aᵐᵒᵖ (P.X (-1 - j)) := (P.X (-1 - j)).projective_of_module_projective
    have := hP.finite (-1 - k)
    have : Projective (P.X (-1 - k)) := hP.projective (-1 - k)
    have : Module.Projective Aᵐᵒᵖ (P.X (-1 - k)) := (P.X (-1 - k)).projective_of_module_projective
    let ei := unopDualEvalEquiv A (P.X (-1 - i))
    let ej := unopDualEvalEquiv A (P.X (-1 - j))
    let ek := unopDualEvalEquiv A (P.X (-1 - k))
    have hex : ∀ x : P.X (-1 - j), (P.d (-1 - j) (-1 - i)).hom x = 0 →
        ∃ y : P.X (-1 - k), (P.d (-1 - k) (-1 - j)).hom y = x := by
      have ha := hP.acyclic (-1 - j)
      rw [HomologicalComplex.exactAt_iff' _ (-1 - k) (-1 - j) (-1 - i)
        (by simp; omega) (by simp; omega), ShortComplex.moduleCat_exact_iff] at ha
      exact ha
    intro F
    constructor
    · intro hF
      have hy : (P.d (-1 - j) (-1 - i)).hom (ej.symm F) = 0 := by
        apply ei.injective
        rw [map_zero]
        ext φ
        have hFφ : F (((unopDualComplex P).d i j).hom φ) = 0 := LinearMap.congr_fun hF φ
        have hF' := LinearMap.congr_fun (ej.apply_symm_apply F) (((unopDualComplex P).d i j).hom φ)
        have hd : ((unopDualComplex P).d i j).hom φ (ej.symm F) =
            φ ((P.d (-1 - j) (-1 - i)).hom (ej.symm F)) :=
          unopDualComplex_d_apply hij' φ (ej.symm F)
        rw [unopDualEvalEquiv_apply, hd] at hF'
        rw [unopDualEvalEquiv_apply, hF', hFφ, LinearMap.zero_apply]
      obtain ⟨x, hx⟩ := hex (ej.symm F) hy
      refine ⟨ek x, ?_⟩
      ext φ
      rw [LinearMap.lcomp_apply', LinearMap.comp_apply, unopDualEvalEquiv_apply]
      have hd : ((unopDualComplex P).d j k).hom φ x =
          φ ((P.d (-1 - k) (-1 - j)).hom x) :=
        unopDualComplex_d_apply hjk' φ x
      rw [hd, hx]
      exact apply_unopDualEvalEquiv_symm A _ F φ
    · rintro ⟨G, rfl⟩
      ext φ
      rw [LinearMap.lcomp_apply', LinearMap.lcomp_apply', LinearMap.zero_apply]
      have hdd := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (P.d_comp_d (-1 - k) (-1 - j) (-1 - i))) (ek.symm G)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at hdd
      have hG' := LinearMap.congr_fun (ek.apply_symm_apply G)
        (((unopDualComplex P).d j k).hom (((unopDualComplex P).d i j).hom φ))
      have hd1 : ((unopDualComplex P).d j k).hom (((unopDualComplex P).d i j).hom φ) (ek.symm G) =
          φ ((P.d (-1 - j) (-1 - i)).hom ((P.d (-1 - k) (-1 - j)).hom (ek.symm G))) := by
        rw [unopDualComplex_d_apply hjk', unopDualComplex_d_apply hij']
      rw [unopDualEvalEquiv_apply, hd1, hdd, map_zero] at hG'
      exact hG'.symm

private noncomputable def unopDualComplexCyclesZeroIso
    {P : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ} (hP : P.IsTotallyAcyclic) :
    (unopDualComplex P).cycles 0 ≅ ModuleCat.of A (P.cycles 0 →ₗ[Aᵐᵒᵖ] A) := by
  have hS : (ShortComplex.mk (P.iCycles (-1)) (P.toCycles (-1) 0)
      (P.iCycles_toCycles (-1) 0)).ShortExact :=
    P.shortExact_mk_iCycles_toCycles (-1) 0 (by simp) (hP.acyclic 0)
  have hexDual : Function.Exact ((P.toCycles (-1) 0).hom.lcomp A A)
      ((P.iCycles (-1)).hom.lcomp A A) :=
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      hS.exact).lcomp_of_surjective A hS.moduleCat_surjective_g
  have hSc := ((unopDualComplex P).sc' (-1) 0 1).moduleCatCyclesIso
  have hcyc := (unopDualComplex P).cyclesIsoSc' (-1) 0 1 (by simp) (by simp)
  have hepi21 : Epi (P.toCycles (-2) (-1)) := by
    have hEx1 : (P.sc' (-2) (-1) 0).Exact := by
      have ha := hP.acyclic (-1)
      rwa [HomologicalComplex.exactAt_iff' P (-2) (-1) 0 (by simp) (by simp)] at ha
    have heq : P.toCycles (-2) (-1) =
        (P.sc' (-2) (-1) 0).toCycles ≫ (P.cyclesIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv := by
      apply (cancel_mono (P.iCycles (-1))).mp
      rw [P.toCycles_i, Category.assoc, P.cyclesIsoSc'_inv_iCycles, ShortComplex.toCycles_i]
      rfl
    rw [heq]
    have := hEx1.epi_toCycles
    infer_instance
  have hsurj21 : Function.Surjective (P.toCycles (-2) (-1)).hom :=
    (ModuleCat.epi_iff_surjective _).mp hepi21
  have hinj21 : Function.Injective ((P.toCycles (-2) (-1)).hom.lcomp A A) :=
    LinearMap.lcomp_injective_of_surjective _ hsurj21
  have hker : LinearMap.ker ((unopDualComplex P).d 0 1).hom =
      LinearMap.range ((P.toCycles (-1) 0).hom.lcomp A A) := by
    rw [← hexDual.linearMap_ker_eq]
    ext φ
    simp only [LinearMap.mem_ker]
    have hgapp : ((unopDualComplex P).d 0 1).hom φ = ((P.d (-2) (-1)).hom.lcomp A A) φ := by
      ext x
      exact unopDualComplex_d_apply rfl φ x
    have hd : (P.d (-2) (-1)).hom = (P.iCycles (-1)).hom ∘ₗ (P.toCycles (-2) (-1)).hom := by
      rw [← ModuleCat.hom_comp, P.toCycles_i]
    rw [hgapp, hd]
    have hcomp : ((P.iCycles (-1)).hom ∘ₗ (P.toCycles (-2) (-1)).hom).lcomp A A =
        (P.toCycles (-2) (-1)).hom.lcomp A A ∘ₗ (P.iCycles (-1)).hom.lcomp A A := by
      ext ψ x
      rfl
    rw [hcomp, LinearMap.comp_apply]
    exact ⟨fun h ↦ hinj21 (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩
  have hinj10 : Function.Injective ((P.toCycles (-1) 0).hom.lcomp A A) :=
    LinearMap.lcomp_injective_of_surjective _ hS.moduleCat_surjective_g
  let eq0 : LinearMap.ker ((unopDualComplex P).sc' (-1) 0 1).g.hom ≃ₗ[A]
      LinearMap.ker ((unopDualComplex P).d 0 1).hom :=
    LinearEquiv.ofEq _ _ rfl
  let eq1 : LinearMap.ker ((unopDualComplex P).d 0 1).hom ≃ₗ[A]
      LinearMap.range ((P.toCycles (-1) 0).hom.lcomp A A) :=
    LinearEquiv.ofEq _ _ hker
  let eq2 : (P.cycles 0 →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A]
      LinearMap.range ((P.toCycles (-1) 0).hom.lcomp A A) :=
    LinearEquiv.ofInjective _ hinj10
  exact hcyc ≪≫ hSc ≪≫ (eq0.trans (eq1.trans eq2.symm)).toModuleIso

/-- If `N` is a finitely generated Gorenstein projective right `A`-module (left `Aᵐᵒᵖ`-module),
then its `A`-valued dual `Hom_{Aᵐᵒᵖ}(N, A)` is a finitely generated Gorenstein projective left
`A`-module (over any ring `A`). -/
theorem IsGorensteinProjective.unopDual {N : ModuleCat.{u} Aᵐᵒᵖ}
    (hN : IsGorensteinProjective Aᵐᵒᵖ N) :
    IsGorensteinProjective A (ModuleCat.of A (N →ₗ[Aᵐᵒᵖ] A)) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := (isGorensteinProjective_iff N).mp hN
  rw [isGorensteinProjective_iff]
  let eqDual : (P.cycles 0 →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] (N →ₗ[Aᵐᵒᵖ] A) :=
    { toFun := fun φ ↦ φ ∘ₗ e.inv.hom
      invFun := fun ψ ↦ ψ ∘ₗ e.hom.hom
      left_inv := fun φ ↦ by
        ext x
        have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) x
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
          LinearMap.id_apply] at h
        simp [h]
      right_inv := fun ψ ↦ by
        ext y
        have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) y
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
          LinearMap.id_apply] at h
        simp [h]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨unopDualComplex P, isTotallyAcyclic_unopDualComplex hP,
    ⟨unopDualComplexCyclesZeroIso hP ≪≫ eqDual.toModuleIso⟩⟩

end DualComplex

/-! ### 3. Categorical Duality Between Left and Right Gorenstein Projectives -/

namespace GorensteinProjectiveModuleCat

section DualEquivalence

variable (A : Type u) [Ring A]

/-- Contravariant functor `(-)* = Hom_A(-, A)` from finitely generated Gorenstein projective
left `A`-modules to the opposite of finitely generated Gorenstein projective right `A`-modules. -/
@[expose]
noncomputable def dualFunctor :
    TauCeti.GorensteinProjectiveModuleCat.{u} A ⥤
      (TauCeti.GorensteinProjectiveModuleCat.{u} Aᵐᵒᵖ)ᵒᵖ where
  obj M := Opposite.op
    ⟨ModuleCat.of Aᵐᵒᵖ (Module.Dual A M.obj), IsGorensteinProjective.opDual M.property⟩
  map f := Quiver.Hom.op (ObjectProperty.homMk (ModuleCat.ofHom (f.hom.hom.lcomp Aᵐᵒᵖ A)))
  map_id _ := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    ext φ x
    rfl
  map_comp _ _ := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    ext φ x
    rfl

/-- Contravariant quasi-inverse functor `Hom_{Aᵐᵒᵖ}(-, A)` from the opposite of finitely
generated Gorenstein projective right `A`-modules to finitely generated Gorenstein projective
left `A`-modules. -/
@[expose]
noncomputable def unopDualFunctor :
    (TauCeti.GorensteinProjectiveModuleCat.{u} Aᵐᵒᵖ)ᵒᵖ ⥤
      TauCeti.GorensteinProjectiveModuleCat.{u} A where
  obj N :=
    ⟨ModuleCat.of A (N.unop.obj →ₗ[Aᵐᵒᵖ] A), IsGorensteinProjective.unopDual N.unop.property⟩
  map f := ObjectProperty.homMk (ModuleCat.ofHom (f.unop.hom.hom.lcomp A A))
  map_id _ := by
    apply ObjectProperty.hom_ext
    ext φ x
    rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    ext φ x
    rfl

variable {A}

@[simp]
theorem dualFunctor_obj (M : TauCeti.GorensteinProjectiveModuleCat.{u} A) :
    (dualFunctor A).obj M =
      Opposite.op ⟨ModuleCat.of Aᵐᵒᵖ (Module.Dual A M.obj),
        IsGorensteinProjective.opDual M.property⟩ :=
  rfl

@[simp]
theorem dualFunctor_map {M N : TauCeti.GorensteinProjectiveModuleCat.{u} A} (f : M ⟶ N) :
    (dualFunctor A).map f =
      Quiver.Hom.op (ObjectProperty.homMk (ModuleCat.ofHom (f.hom.hom.lcomp Aᵐᵒᵖ A))) :=
  rfl

@[simp]
theorem unopDualFunctor_obj (N : (TauCeti.GorensteinProjectiveModuleCat.{u} Aᵐᵒᵖ)ᵒᵖ) :
    (unopDualFunctor A).obj N =
      ⟨ModuleCat.of A (N.unop.obj →ₗ[Aᵐᵒᵖ] A),
        IsGorensteinProjective.unopDual N.unop.property⟩ :=
  rfl

@[simp]
theorem unopDualFunctor_map {M N : (TauCeti.GorensteinProjectiveModuleCat.{u} Aᵐᵒᵖ)ᵒᵖ}
    (f : M ⟶ N) :
    (unopDualFunctor A).map f =
      ObjectProperty.homMk (ModuleCat.ofHom (f.unop.hom.hom.lcomp A A)) :=
  rfl

instance instAdditiveDualFunctor : (dualFunctor A).Additive where
  map_add := by
    intro X Y f g
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    let φ' : Module.Dual A Y.obj := φ
    apply LinearMap.ext
    intro x
    change φ' (f.hom.hom x + g.hom.hom x) = φ' (f.hom.hom x) + φ' (g.hom.hom x)
    exact map_add φ' _ _

instance instAdditiveUnopDualFunctor : (unopDualFunctor A).Additive where
  map_add := by
    intro X Y f g
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    let φ' : X.unop.obj →ₗ[Aᵐᵒᵖ] A := φ
    apply LinearMap.ext
    intro x
    change φ' (f.unop.hom.hom x + g.unop.hom.hom x) = φ' (f.unop.hom.hom x) + φ' (g.unop.hom.hom x)
    exact map_add φ' _ _

/-- Evaluation map from a right `A`-module `N` to `(N →ₗ[Aᵐᵒᵖ] A)* = Hom_A(Hom_{Aᵐᵒᵖ}(N, A),
A)`. -/
@[expose]
def unopDualEvalMap (N : ModuleCat.{u} Aᵐᵒᵖ) :
    N →ₗ[Aᵐᵒᵖ] Module.Dual A (N →ₗ[Aᵐᵒᵖ] A) where
  toFun x :=
    { toFun := fun φ ↦ φ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r φ ↦ by
        change (r • φ) x = r • (φ x)
        rfl }
  map_add' x y := by
    ext φ
    exact φ.map_add x y
  map_smul' r x := by
    ext φ
    change φ (r • x) = r • (φ x)
    exact φ.map_smul r x

/-- Evaluation into `(N →ₗ[Aᵐᵒᵖ] A)*` is bijective whenever `N` is Gorenstein projective. -/
theorem unopDualEvalMap_bijective {N : ModuleCat.{u} Aᵐᵒᵖ}
    (hN : IsGorensteinProjective Aᵐᵒᵖ N) : Function.Bijective (unopDualEvalMap N) := by
  let e := (opDualCodomainEquiv A N).symm
  let c : Aᵐᵒᵖ ≃ₛₗ[RingHomClass.toRingHom (RingEquiv.opOp A).symm] A :=
    { __ := MulOpposite.opAddEquiv.symm
      map_smul' := fun _ _ ↦ rfl }
  let t : (Module.Dual Aᵐᵒᵖ N →ₗ[Aᵐᵒᵖᵐᵒᵖ] Aᵐᵒᵖ) ≃ₗ[Aᵐᵒᵖ] Module.Dual A (N →ₗ[Aᵐᵒᵖ] A) :=
    { __ := e.arrowCongrAddEquiv c
      map_smul' := by
        intro r F
        ext φ
        simp [LinearEquiv.arrowCongrAddEquiv, c, e] }
  have hcomp : unopDualEvalMap N = t.toLinearMap ∘ₗ opDualEval Aᵐᵒᵖ N := by
    ext x φ
    simp [unopDualEvalMap, t, LinearEquiv.arrowCongrAddEquiv, c, e]
  rw [hcomp]
  exact t.bijective.comp hN.isTotallyReflexive.bijective_opDualEval

variable (A)

/-- **Duality between left and right Gorenstein projective modules** (over any ring `A`):
`(-)* = Hom_A(-, A)` is an equivalence `TauCeti.GorensteinProjectiveModuleCat A ≌
(TauCeti.GorensteinProjectiveModuleCat Aᵐᵒᵖ)ᵒᵖ`. -/
@[expose]
noncomputable def dualEquivalence :
    TauCeti.GorensteinProjectiveModuleCat.{u} A ≌
      (TauCeti.GorensteinProjectiveModuleCat.{u} Aᵐᵒᵖ)ᵒᵖ where
  functor := dualFunctor A
  inverse := unopDualFunctor A
  unitIso := NatIso.ofComponents
    (fun M ↦
      ObjectProperty.isoMk _
        (LinearEquiv.ofBijective (opDualEval A M.obj)
          M.property.isTotallyReflexive.bijective_opDualEval).toModuleIso)
    (fun {M M'} f ↦ by
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let x' : M.obj := x
      change opDualEval A M'.obj (f.hom.hom x') =
        (f.hom.hom.lcomp Aᵐᵒᵖ A).lcomp A A (opDualEval A M.obj x')
      exact opDualEval_naturality A f.hom.hom x')
  counitIso := NatIso.ofComponents
    (fun N ↦
      (ObjectProperty.isoMk _
        (LinearEquiv.ofBijective (unopDualEvalMap N.unop.obj)
          (unopDualEvalMap_bijective N.unop.property)).toModuleIso).op)
    (fun {M N} f ↦ by
      apply Quiver.Hom.unop_inj
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let x' : N.unop.obj := x
      apply LinearMap.ext
      intro φ
      let φ' : M.unop.obj →ₗ[Aᵐᵒᵖ] A := φ
      change unopDualEvalMap N.unop.obj x' (φ' ∘ₗ f.unop.hom.hom) =
        unopDualEvalMap M.unop.obj (f.unop.hom.hom x') φ'
      rfl)
  functor_unitIso_comp M := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    let φ' : Module.Dual A M.obj := φ
    apply LinearMap.ext
    intro x
    change opDualEval A M.obj x φ' = φ' x
    exact opDualEval_apply A M.obj x φ'

@[simp]
theorem dualEquivalence_functor : (dualEquivalence A).functor = dualFunctor A :=
  rfl

@[simp]
theorem dualEquivalence_inverse : (dualEquivalence A).inverse = unopDualFunctor A :=
  rfl

noncomputable instance instIsEquivalenceDualFunctor : (dualFunctor A).IsEquivalence :=
  (dualEquivalence A).isEquivalence_functor

noncomputable instance instIsEquivalenceUnopDualFunctor : (unopDualFunctor A).IsEquivalence :=
  (dualEquivalence A).isEquivalence_inverse

end DualEquivalence

end GorensteinProjectiveModuleCat

/-! ### 4. Higher `Ext` Duality, Self-Orthogonality Symmetry, and CM-Finiteness -/

section ExtDuality

variable {A : Type u} [Ring A]

private noncomputable def extOneAddEquivOpDual {M N : ModuleCat.{u} A}
    (hM : IsGorensteinProjective A M) (hN : IsGorensteinProjective A N) :
    Ext.{u} M N 1 ≃+
      Ext.{u} (ModuleCat.of Aᵐᵒᵖ (Module.Dual A N))
        (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M)) 1 := by
  have hex := hM.exists_projectivePresentation
  let S₀ := hex.choose
  have hS₀spec := hex.choose_spec
  have hS₀ : S₀.ShortExact := hS₀spec.1
  let eM : S₀.X₃ ≅ M := hS₀spec.2.1.some
  have hPfin : Module.Finite A S₀.X₂ := hS₀spec.2.2.1
  have hPproj : Projective S₀.X₂ := hS₀spec.2.2.2.1
  have hK : IsGorensteinProjective A S₀.X₁ := hS₀spec.2.2.2.2
  let S : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk S₀.f (S₀.g ≫ eM.hom) (by rw [← Category.assoc, S₀.zero, zero_comp])
  have hS : S.ShortExact :=
    ShortComplex.shortExact_of_iso (S₁ := S₀) (S₂ := S)
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eM (by simp [S]) (by simp [S])) hS₀
  have hSdual : S.moduleCatOpDual.ShortExact :=
    hS.moduleCatOpDual fun φ ↦ by
      obtain ⟨g, hg⟩ := hM.exists_extend hS (ModuleCat.of A A) (ModuleCat.ofHom φ)
      exact ⟨g.hom, congrArg ModuleCat.Hom.hom hg⟩
  let opDualHom {X Y : ModuleCat.{u} A} (f : X ⟶ Y) :
      ModuleCat.of Aᵐᵒᵖ (Module.Dual A Y) ⟶ ModuleCat.of Aᵐᵒᵖ (Module.Dual A X) :=
    ModuleCat.ofHom (f.hom.lcomp Aᵐᵒᵖ A)
  have opDualHom_bijective :
      ∀ {X Y : ModuleCat.{u} A}, IsGorensteinProjective A X → IsGorensteinProjective A Y →
        Function.Bijective (opDualHom (X := X) (Y := Y)) := by
    intro X Y hX hY
    constructor
    · intro f g hfg
      have hmap : (GorensteinProjectiveModuleCat.dualFunctor A).map
          (ObjectProperty.homMk f :
            (⟨X, hX⟩ : TauCeti.GorensteinProjectiveModuleCat A) ⟶ ⟨Y, hY⟩) =
          (GorensteinProjectiveModuleCat.dualFunctor A).map
            (ObjectProperty.homMk g :
              (⟨X, hX⟩ : TauCeti.GorensteinProjectiveModuleCat A) ⟶ ⟨Y, hY⟩) := by
        apply Quiver.Hom.unop_inj
        exact ObjectProperty.hom_ext _ hfg
      exact congrArg InducedCategory.Hom.hom
        ((GorensteinProjectiveModuleCat.dualFunctor A).map_injective hmap)
    · intro ψ
      let ψ' : (GorensteinProjectiveModuleCat.dualFunctor A).obj ⟨X, hX⟩ ⟶
          (GorensteinProjectiveModuleCat.dualFunctor A).obj ⟨Y, hY⟩ :=
        Quiver.Hom.op (ObjectProperty.homMk ψ)
      let f' := (GorensteinProjectiveModuleCat.dualFunctor A).preimage ψ'
      refine ⟨f'.hom, ?_⟩
      have hspec : (GorensteinProjectiveModuleCat.dualFunctor A).map f' = ψ' :=
        (GorensteinProjectiveModuleCat.dualFunctor A).map_preimage ψ'
      exact congrArg InducedCategory.Hom.hom (Quiver.Hom.op_inj hspec)
  let ψ₁ : (S.X₁ ⟶ N) →+ Ext.{u} S.X₃ N 1 :=
    { toFun := fun f ↦ hS.extClass.comp (Ext.mk₀ f) (add_zero 1)
      map_zero' := by rw [Ext.mk₀_zero, Ext.comp_zero]
      map_add' := fun f g ↦ by rw [Ext.mk₀_add, Ext.comp_add] }
  have hψ₁_surj : Function.Surjective ψ₁ := fun e ↦ by
    obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS N e (Ext.eq_zero_of_projective _)
      (n₀ := 0) (by omega)
    refine ⟨Ext.addEquiv₀ x₁, ?_⟩
    change hS.extClass.comp (Ext.mk₀ (Ext.addEquiv₀ x₁)) (add_zero 1) = e
    rw [Ext.mk₀_addEquiv₀_apply, hx₁]
  let opDualToX₃ (f : S.X₁ ⟶ N) :
      ModuleCat.of Aᵐᵒᵖ (Module.Dual A N) ⟶ S.moduleCatOpDual.X₃ :=
    opDualHom f
  let opDualToX₂ (g : S.X₂ ⟶ N) :
      ModuleCat.of Aᵐᵒᵖ (Module.Dual A N) ⟶ S.moduleCatOpDual.X₂ :=
    opDualHom g
  let ψ₂ : (S.X₁ ⟶ N) →+
      Ext.{u} (ModuleCat.of Aᵐᵒᵖ (Module.Dual A N)) S.moduleCatOpDual.X₁ 1 :=
    { toFun := fun f ↦ (Ext.mk₀ (opDualToX₃ f)).comp hSdual.extClass rfl
      map_zero' := by
        have h0 : opDualToX₃ 0 = 0 := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro ψ
          apply LinearMap.ext
          intro x
          change ψ ((0 : S.X₁ ⟶ N).hom x) = 0
          simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
        rw [h0, Ext.mk₀_zero, Ext.zero_comp]
      map_add' := fun f g ↦ by
        have hadd : opDualToX₃ (f + g) = opDualToX₃ f + opDualToX₃ g := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro ψ
          apply LinearMap.ext
          intro x
          change ψ ((f + g).hom x) = ψ (f.hom x) + ψ (g.hom x)
          simp only [ModuleCat.hom_add, LinearMap.add_apply, map_add]
        rw [hadd, Ext.mk₀_add, Ext.add_comp] }
  have hψ₂_surj : Function.Surjective ψ₂ := fun e ↦ by
    have hkill : e.comp (Ext.mk₀ S.moduleCatOpDual.f) (add_zero 1) = 0 :=
      (IsGorensteinProjective.opDual hN).ext_eq_zero S.moduleCatOpDual.X₂ _
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ _ hSdual e hkill rfl
    let χ : ModuleCat.of Aᵐᵒᵖ (Module.Dual A N) ⟶ S.moduleCatOpDual.X₃ :=
      Ext.addEquiv₀ x₃
    obtain ⟨f, hf⟩ := (opDualHom_bijective hK hN).2 χ
    refine ⟨f, ?_⟩
    change (Ext.mk₀ (opDualToX₃ f)).comp hSdual.extClass rfl = e
    have hf' : opDualToX₃ f = Ext.addEquiv₀ x₃ := hf
    rw [hf', Ext.mk₀_addEquiv₀_apply, hx₃]
  have hker_eq : ψ₁.ker = ψ₂.ker := by
    ext f
    simp only [AddMonoidHom.mem_ker]
    have h₁ : ψ₁ f = 0 ↔ ∃ g : S.X₂ ⟶ N, S.f ≫ g = f := by
      constructor
      · intro hf
        obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS N (Ext.mk₀ f) (n₁ := 1) rfl hf
        refine ⟨Ext.addEquiv₀ x₂, (Ext.mk₀_bijective _ _).1 ?_⟩
        rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
        exact hx₂
      · rintro ⟨g, rfl⟩
        change hS.extClass.comp (Ext.mk₀ (S.f ≫ g)) (add_zero 1) = 0
        rw [← Ext.mk₀_comp_mk₀]
        exact hS.extClass_comp_assoc (Ext.mk₀ g)
    have h₂ : ψ₂ f = 0 ↔ ∃ g : S.X₂ ⟶ N, S.f ≫ g = f := by
      constructor
      · intro hf
        obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃
          (X := ModuleCat.of Aᵐᵒᵖ (Module.Dual A N)) hSdual
          (Ext.mk₀ (opDualToX₃ f)) rfl hf
        let χ₂ : ModuleCat.of Aᵐᵒᵖ (Module.Dual A N) ⟶ S.moduleCatOpDual.X₂ :=
          Ext.addEquiv₀ x₂
        have hχ₂ : χ₂ ≫ S.moduleCatOpDual.g = opDualToX₃ f := by
          apply (Ext.mk₀_bijective _ _).1
          rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply, hx₂]
        obtain ⟨g, hg⟩ :=
          (opDualHom_bijective (isGorensteinProjective_of_projective S.X₂) hN).2 χ₂
        refine ⟨g, (opDualHom_bijective hK hN).1 ?_⟩
        have hgf : opDualHom (S.f ≫ g) = opDualHom g ≫ S.moduleCatOpDual.g := by
          ext η x
          rfl
        rw [hgf, hg]
        exact hχ₂
      · rintro ⟨g, rfl⟩
        change (Ext.mk₀ (opDualToX₃ (S.f ≫ g))).comp hSdual.extClass rfl = 0
        have hcomp : opDualToX₃ (S.f ≫ g) = opDualToX₂ g ≫ S.moduleCatOpDual.g := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro η
          apply LinearMap.ext
          intro x
          rfl
        rw [hcomp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
        have hzero : (Ext.mk₀ S.moduleCatOpDual.g).comp hSdual.extClass (zero_add 1) = 0 := by
          exact hSdual.comp_extClass
        rw [hzero, Ext.comp_zero]
    exact h₁.trans h₂.symm
  let eqKer : (S.X₁ ⟶ N) ⧸ ψ₁.ker ≃+ (S.X₁ ⟶ N) ⧸ ψ₂.ker :=
    QuotientAddGroup.quotientAddEquivOfEq hker_eq
  let eqOut : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (Module.Dual A N)) S.moduleCatOpDual.X₁ 1 ≃+
      Ext.{u} (ModuleCat.of Aᵐᵒᵖ (Module.Dual A N)) (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M)) 1 :=
    extAddEquivOfIso (Iso.refl _) (eqToIso (ShortComplex.moduleCatOpDual_X₁ S)) 1
  exact ((QuotientAddGroup.quotientKerEquivOfSurjective ψ₁ hψ₁_surj).symm.trans
    (eqKer.trans (QuotientAddGroup.quotientKerEquivOfSurjective ψ₂ hψ₂_surj))).trans eqOut

/-- For finitely generated Gorenstein projective left `A`-modules `M` and `N`, positive-degree
`Ext` groups satisfy Auslander–Bridger duality
$\mathrm{Ext}^{k+1}_A(M, N) \simeq+ \mathrm{Ext}^{k+1}_{A^{\mathrm{op}}}(N^*, M^*)$ over any
ring `A`. -/
noncomputable def IsGorensteinProjective.extAddEquivOpDual {M N : ModuleCat.{u} A}
    (hM : IsGorensteinProjective A M) (hN : IsGorensteinProjective A N) (k : ℕ) :
    Ext.{u} M N (k + 1) ≃+
      Ext.{u} (ModuleCat.of Aᵐᵒᵖ (Module.Dual A N))
        (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M)) (k + 1) := by
  induction k generalizing M with
  | zero => exact extOneAddEquivOpDual hM hN
  | succ k ih =>
    have hex := hM.exists_projectivePresentation
    let S₀ := hex.choose
    have hS₀spec := hex.choose_spec
    have hS₀ : S₀.ShortExact := hS₀spec.1
    let eM : S₀.X₃ ≅ M := hS₀spec.2.1.some
    have hPfin : Module.Finite A S₀.X₂ := hS₀spec.2.2.1
    have hPproj : Projective S₀.X₂ := hS₀spec.2.2.2.1
    have hK : IsGorensteinProjective A S₀.X₁ := hS₀spec.2.2.2.2
    let S : ShortComplex (ModuleCat.{u} A) :=
      ShortComplex.mk S₀.f (S₀.g ≫ eM.hom) (by rw [← Category.assoc, S₀.zero, zero_comp])
    have hS : S.ShortExact :=
      ShortComplex.shortExact_of_iso (S₁ := S₀) (S₂ := S)
        (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) eM (by simp [S]) (by simp [S])) hS₀
    have hSdual : S.moduleCatOpDual.ShortExact :=
      hS.moduleCatOpDual fun φ ↦ by
        obtain ⟨g, hg⟩ := hM.exists_extend hS (ModuleCat.of A A) (ModuleCat.ofHom φ)
        exact ⟨g.hom, congrArg ModuleCat.Hom.hom hg⟩
    let eLeft : Ext.{u} S.X₁ N (k + 1) ≃+ Ext.{u} M N (k + 2) :=
      AddEquiv.ofBijective (Ext.precomp hS.extClass N (show 1 + (k + 1) = k + 2 by omega))
        (TauCeti.precomp_extClass_bijective hS N k)
    have hsub1 : Subsingleton (Ext.{u} (ModuleCat.of Aᵐᵒᵖ (Module.Dual A N))
        S.moduleCatOpDual.X₂ (k + 1)) :=
      ⟨fun a b ↦ by
        rw [(IsGorensteinProjective.opDual hN).ext_eq_zero S.moduleCatOpDual.X₂ a,
          (IsGorensteinProjective.opDual hN).ext_eq_zero S.moduleCatOpDual.X₂ b]⟩
    have hsub2 : Subsingleton (Ext.{u} (ModuleCat.of Aᵐᵒᵖ (Module.Dual A N))
        S.moduleCatOpDual.X₂ (k + 2)) :=
      ⟨fun a b ↦ by
        rw [(IsGorensteinProjective.opDual hN).ext_eq_zero S.moduleCatOpDual.X₂ a,
          (IsGorensteinProjective.opDual hN).ext_eq_zero S.moduleCatOpDual.X₂ b]⟩
    let eRight : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (Module.Dual A N)) S.moduleCatOpDual.X₃ (k + 1) ≃+
        Ext.{u} (ModuleCat.of Aᵐᵒᵖ (Module.Dual A N)) S.moduleCatOpDual.X₁ (k + 2) :=
      AddEquiv.ofBijective
        (hSdual.extClass.postcomp (ModuleCat.of Aᵐᵒᵖ (Module.Dual A N)) rfl)
        (hSdual.extClass_postcomp_bijective (ModuleCat.of Aᵐᵒᵖ (Module.Dual A N)) rfl hsub1 hsub2)
    exact (eLeft.symm.trans (ih hK)).trans eRight

/-- Positive-degree `Ext` vanishing between Gorenstein projective modules transfers across
opposite dualization `(-)* = Hom_A(-, A)`. -/
theorem IsGorensteinProjective.ext_eq_zero_opDual_iff {M N : ModuleCat.{u} A}
    (hM : IsGorensteinProjective A M) (hN : IsGorensteinProjective A N) (k : ℕ) :
    (∀ e : Ext.{u} M N (k + 1), e = 0) ↔
      (∀ e : Ext.{u} (ModuleCat.of Aᵐᵒᵖ (Module.Dual A N))
        (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M)) (k + 1), e = 0) := by
  let e := IsGorensteinProjective.extAddEquivOpDual hM hN k
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [h x, map_zero]
  · intro h x
    exact e.injective ((h (e x)).trans (map_zero e).symm)

/-- A finitely generated Gorenstein projective module `M` is self-orthogonal if and only if its
opposite dual `M* = Hom_A(M, A)` is self-orthogonal. -/
theorem IsGorensteinProjective.isSelfOrthogonal_opDual_iff {M : ModuleCat.{u} A}
    (hM : IsGorensteinProjective A M) :
    IsSelfOrthogonal M ↔ IsSelfOrthogonal (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M)) := by
  rw [isSelfOrthogonal_iff.{u}, isSelfOrthogonal_iff.{u}]
  exact forall_congr' fun k ↦ IsGorensteinProjective.ext_eq_zero_opDual_iff hM hM k

end ExtDuality

/-! ### 5. Left–Right Symmetry of CM-Finiteness -/

section CMFiniteSymmetry

private theorem indecomposable_dual {A : Type u} [Ring A] {M : ModuleCat.{u} A}
    (hM : IsGorensteinProjective A M) (hind : Indecomposable M) :
    Indecomposable (ModuleCat.of Aᵐᵒᵖ (Module.Dual A M)) := by
  let dual := GorensteinProjectiveModuleCat.dualEquivalence A
  let M' : TauCeti.GorensteinProjectiveModuleCat.{u} A := ⟨M, hM⟩
  refine TauCeti.indecomposable_of_idempotent_eq_zero_or_id (C := ModuleCat.{u} Aᵐᵒᵖ) ?_ ?_
  · intro hD0
    have hD0' : IsZero ((GorensteinProjectiveModuleCat.dualFunctor A).obj M') := by
      apply (IsZero.iff_id_eq_zero _).mpr
      apply Quiver.Hom.unop_inj
      apply ObjectProperty.hom_ext
      exact hD0.eq_of_src _ _
    have hM0' : IsZero M' :=
      ((dual.unitIso.app M').isZero_iff).mpr
        (dual.inverse.map_isZero (by simpa [dual] using hD0'))
    have hM0 : IsZero M := by
      apply (IsZero.iff_id_eq_zero M).mpr
      exact congrArg InducedCategory.Hom.hom ((IsZero.iff_id_eq_zero M').mp hM0')
    exact hind.1 hM0
  · intro e he
    let e' : Opposite.unop ((GorensteinProjectiveModuleCat.dualFunctor A).obj M') ⟶
        Opposite.unop ((GorensteinProjectiveModuleCat.dualFunctor A).obj M') :=
      ObjectProperty.homMk e
    let f' : M' ⟶ M' := (GorensteinProjectiveModuleCat.dualFunctor A).preimage (Quiver.Hom.op e')
    have hf'map : (GorensteinProjectiveModuleCat.dualFunctor A).map f' = Quiver.Hom.op e' :=
      (GorensteinProjectiveModuleCat.dualFunctor A).map_preimage _
    have hf'idem : f'.hom ≫ f'.hom = f'.hom := by
      have hidem' : f' ≫ f' = f' := by
        apply (GorensteinProjectiveModuleCat.dualFunctor A).map_injective
        rw [Functor.map_comp, hf'map]
        apply Quiver.Hom.unop_inj
        apply ObjectProperty.hom_ext
        exact he
      exact congrArg InducedCategory.Hom.hom hidem'
    rcases TauCeti.idempotent_eq_zero_or_id_of_indecomposable hind hf'idem with h0 | h1
    · have hmap := congrArg (fun g ↦ g.unop.hom.hom) hf'map
      refine Or.inl ?_
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro φ
      apply LinearMap.ext
      intro x
      have hx := LinearMap.congr_fun (LinearMap.congr_fun hmap.symm φ) x
      change e.hom φ x = φ (f'.hom.hom x) at hx
      rw [hx, h0, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, ModuleCat.hom_zero,
        LinearMap.zero_apply, LinearMap.zero_apply]
    · have hmap := congrArg (fun g ↦ g.unop.hom.hom) hf'map
      refine Or.inr ?_
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro φ
      apply LinearMap.ext
      intro x
      have hx := LinearMap.congr_fun (LinearMap.congr_fun hmap.symm φ) x
      change e.hom φ x = φ (f'.hom.hom x) at hx
      rw [hx, h1, ModuleCat.hom_id, LinearMap.id_apply]
      rfl

private theorem indecomposable_unopDual {A : Type u} [Ring A] {N : ModuleCat.{u} Aᵐᵒᵖ}
    (hN : IsGorensteinProjective Aᵐᵒᵖ N) (hind : Indecomposable N) :
    Indecomposable (ModuleCat.of A (N →ₗ[Aᵐᵒᵖ] A)) := by
  let dual := GorensteinProjectiveModuleCat.dualEquivalence A
  let N' : TauCeti.GorensteinProjectiveModuleCat.{u} Aᵐᵒᵖ := ⟨N, hN⟩
  refine TauCeti.indecomposable_of_idempotent_eq_zero_or_id (C := ModuleCat.{u} A) ?_ ?_
  · intro hU0
    have hU0' :
        IsZero ((GorensteinProjectiveModuleCat.unopDualFunctor A).obj (Opposite.op N')) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      apply ObjectProperty.hom_ext
      exact hU0.eq_of_src _ _
    have hN0' : IsZero (Opposite.op N') :=
      ((dual.counitIso.app (Opposite.op N')).isZero_iff).mp
        (dual.functor.map_isZero (by simpa [dual] using hU0'))
    have hN0 : IsZero N := by
      apply (IsZero.iff_id_eq_zero N).mpr
      exact congrArg InducedCategory.Hom.hom
        (Quiver.Hom.op_inj ((IsZero.iff_id_eq_zero (Opposite.op N')).mp hN0'))
    exact hind.1 hN0
  · intro e he
    let e' : (GorensteinProjectiveModuleCat.unopDualFunctor A).obj (Opposite.op N') ⟶
        (GorensteinProjectiveModuleCat.unopDualFunctor A).obj (Opposite.op N') :=
      ObjectProperty.homMk e
    let f' : Opposite.op N' ⟶ Opposite.op N' :=
      (GorensteinProjectiveModuleCat.unopDualFunctor A).preimage e'
    have hf'map : (GorensteinProjectiveModuleCat.unopDualFunctor A).map f' = e' :=
      (GorensteinProjectiveModuleCat.unopDualFunctor A).map_preimage _
    have hf'idem : f'.unop.hom ≫ f'.unop.hom = f'.unop.hom := by
      have hidem' : f' ≫ f' = f' := by
        apply (GorensteinProjectiveModuleCat.unopDualFunctor A).map_injective
        rw [Functor.map_comp, hf'map]
        apply ObjectProperty.hom_ext
        exact he
      exact congrArg (fun x ↦ x.unop.hom) hidem'
    rcases TauCeti.idempotent_eq_zero_or_id_of_indecomposable hind hf'idem with h0 | h1
    · have hmap := congrArg (fun g ↦ g.hom.hom) hf'map
      refine Or.inl ?_
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro φ
      apply LinearMap.ext
      intro x
      have hx := LinearMap.congr_fun (LinearMap.congr_fun hmap.symm φ) x
      change e.hom φ x = φ (f'.unop.hom.hom x) at hx
      rw [hx, h0, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, ModuleCat.hom_zero,
        LinearMap.zero_apply, LinearMap.zero_apply]
    · have hmap := congrArg (fun g ↦ g.hom.hom) hf'map
      refine Or.inr ?_
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro φ
      apply LinearMap.ext
      intro x
      have hx := LinearMap.congr_fun (LinearMap.congr_fun hmap.symm φ) x
      change e.hom φ x = φ (f'.unop.hom.hom x) at hx
      rw [hx, h1, ModuleCat.hom_id, LinearMap.id_apply]
      rfl

/-- **Left–right symmetry of CM-finiteness**: `Aᵐᵒᵖ` is CM-finite if and only if `A` is CM-finite
(for finitely generated Gorenstein projective modules in the ring's universe `u`). -/
@[simp high]
theorem isCMFinite_mulOpposite_iff (A : Type u) [Ring A] :
    IsCMFinite.{u} Aᵐᵒᵖ ↔ IsCMFinite.{u} A := by
  let PA : ObjectProperty (ModuleCat.{u} A) :=
    fun M ↦ IsGorensteinProjective.{u} A M ∧ Indecomposable M
  let Pop : ObjectProperty (ModuleCat.{u} Aᵐᵒᵖ) :=
    fun N ↦ IsGorensteinProjective.{u} Aᵐᵒᵖ N ∧ Indecomposable N
  rw [isCMFinite_iff, isCMFinite_iff]
  constructor
  · intro hop
    let f : Skeleton PA.FullSubcategory → Skeleton Pop.FullSubcategory :=
      PA.skeletonLift
        (fun X ↦ toSkeleton ⟨ModuleCat.of Aᵐᵒᵖ (Module.Dual A X.obj),
          IsGorensteinProjective.opDual X.property.1,
          indecomposable_dual X.property.1 X.property.2⟩)
        fun X Y hiso ↦
          (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso Pop _ _).mpr <| by
            obtain ⟨i⟩ := hiso
            exact ⟨(LinearEquiv.congrLeft A Aᵐᵒᵖ i.toLinearEquiv).toModuleIso⟩
    have hinj : Function.Injective f := by
      intro a b hab
      rw [← toSkeleton_fromSkeleton_obj a, ← toSkeleton_fromSkeleton_obj b] at hab ⊢
      simp only [f, ObjectProperty.skeletonLift_toSkeleton] at hab
      obtain ⟨e⟩ := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso Pop _ _).mp hab
      let a' : TauCeti.GorensteinProjectiveModuleCat.{u} A :=
        ⟨((fromSkeleton PA.FullSubcategory).obj a).obj,
          ((fromSkeleton PA.FullSubcategory).obj a).property.1⟩
      let b' : TauCeti.GorensteinProjectiveModuleCat.{u} A :=
        ⟨((fromSkeleton PA.FullSubcategory).obj b).obj,
          ((fromSkeleton PA.FullSubcategory).obj b).property.1⟩
      let ed : (GorensteinProjectiveModuleCat.dualFunctor A).obj b' ≅
          (GorensteinProjectiveModuleCat.dualFunctor A).obj a' :=
        (ObjectProperty.isoMk _ e).op
      let i' : b' ≅ a' := (GorensteinProjectiveModuleCat.dualFunctor A).preimageIso ed
      exact (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso PA _ _).mpr
        ⟨((IsGorensteinProjective A).ι.mapIso i').symm⟩
    exact @Finite.of_injective _ _ hop f hinj
  · intro hA
    let g : Skeleton Pop.FullSubcategory → Skeleton PA.FullSubcategory :=
      Pop.skeletonLift
        (fun X ↦ toSkeleton ⟨ModuleCat.of A (X.obj →ₗ[Aᵐᵒᵖ] A),
          IsGorensteinProjective.unopDual X.property.1,
          indecomposable_unopDual X.property.1 X.property.2⟩)
        fun X Y hiso ↦
          (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso PA _ _).mpr <| by
            obtain ⟨i⟩ := hiso
            let e : (X.obj →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] (Y.obj →ₗ[Aᵐᵒᵖ] A) :=
              { toFun := fun φ ↦ φ ∘ₗ i.inv.hom
                invFun := fun ψ ↦ ψ ∘ₗ i.hom.hom
                left_inv := fun φ ↦ by
                  ext y
                  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom i.hom_inv_id) y
                  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
                    LinearMap.id_apply] at h
                  simp [h]
                right_inv := fun ψ ↦ by
                  ext y
                  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom i.inv_hom_id) y
                  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
                    LinearMap.id_apply] at h
                  simp [h]
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            exact ⟨e.toModuleIso⟩
    have hinj : Function.Injective g := by
      intro a b hab
      rw [← toSkeleton_fromSkeleton_obj a, ← toSkeleton_fromSkeleton_obj b] at hab ⊢
      simp only [g, ObjectProperty.skeletonLift_toSkeleton] at hab
      obtain ⟨e⟩ := (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso PA _ _).mp hab
      let a' : (TauCeti.GorensteinProjectiveModuleCat.{u} Aᵐᵒᵖ)ᵒᵖ :=
        Opposite.op ⟨((fromSkeleton Pop.FullSubcategory).obj a).obj,
          ((fromSkeleton Pop.FullSubcategory).obj a).property.1⟩
      let b' : (TauCeti.GorensteinProjectiveModuleCat.{u} Aᵐᵒᵖ)ᵒᵖ :=
        Opposite.op ⟨((fromSkeleton Pop.FullSubcategory).obj b).obj,
          ((fromSkeleton Pop.FullSubcategory).obj b).property.1⟩
      let eu : (GorensteinProjectiveModuleCat.unopDualFunctor A).obj a' ≅
          (GorensteinProjectiveModuleCat.unopDualFunctor A).obj b' :=
        ObjectProperty.isoMk _ e
      let i' : a' ≅ b' := (GorensteinProjectiveModuleCat.unopDualFunctor A).preimageIso eu
      exact (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso Pop _ _).mpr
        ⟨((IsGorensteinProjective Aᵐᵒᵖ).ι.mapIso i'.unop).symm⟩
    exact @Finite.of_injective _ _ hA g hinj

end CMFiniteSymmetry

end PaperLib
