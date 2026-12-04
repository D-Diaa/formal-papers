/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HidaOrdinaryKlingenCongruence.KlingenCuspCongruence
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import PaperLib.NumberTheory.ModularityLifting.HidaFamily.Iwasawa
public import TauCeti.RingTheory.PowerSeries.AdicComplete
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
public import TauCeti.NumberTheory.ModularForms.LevelOne.Hecke
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Ordinary Hida Klingen Eisenstein Congruences and Characteristic Ideal Bounds

This module combines the adic Hida ordinary projector (`HidaOrdinary.adicOrdinaryProjector`,
`HidaOrdinary.adicOrdinaryHeckeSubmodule`) with cuspidal congruence lifting and
characteristic-ideal divisibility (`HidaOrdinary.cuspFormLiftCongruence`,
`HidaOrdinary.charIdeal_cuspidalEisenstein_le`) to prove end-to-end ordinary Klingen Eisenstein
congruence theorems over `I`-adically complete Noetherian rings and Noetherian UFDs:

1. **Ordinary projections and end-to-end congruence theorems**: `HidaOrdinary.adicOrdinaryHeckeProj`
   maps boundary spaces into `adicOrdinaryHeckeSubmodule`,
   `HidaOrdinary.heckeCongruenceIdeal_le_of_submodule` relates congruence ideals along submodule
   annihilator quotients, and `HidaOrdinary.ordinary_klingen_congruence_of_adically_complete`,
   `HidaOrdinary.ordinary_klingen_heightOneLength_ge_of_adically_complete`,
   `HidaOrdinary.ordinary_klingen_charIdeal_le_of_adically_complete`, and
   `HidaOrdinary.ordinary_klingen_charIdeal_le_of_primitiveCoeffIdeal` deduce cuspidal Hecke
   algebra surjections, height-one length bounds, and characteristic-ideal divisibilities on
   `S^ord`.
2. **Weight-12 Ramanujan congruence witness modulo `691`**: `HidaOrdinary.eisensteinTwelve`,
   `HidaOrdinary.eisensteinTwelve_def`, `HidaOrdinary.e₄Cube`, `HidaOrdinary.e₄Cube_def`,
   `HidaOrdinary.qExpansion_e₄Cube`, `HidaOrdinary.eisenstein_twelve_eq_E4_cube_sub_discriminant`,
   `HidaOrdinary.heckeTLevelOne_eisensteinTwelve`, `HidaOrdinary.ramanujan_tau_mod_691`,
   `HidaOrdinary.sixNineOne_dvd_ramanujanTau_sub_sigma`, `HidaOrdinary.heckeTLevelOne_e₄Cube`,
   `HidaOrdinary.finite_padicInt_quot_maxIdeal`, and
   `HidaOrdinary.weight12OrdinaryKlingen_mod_691_witness`.
3. **Two-variable Iwasawa congruence witness over `ℤ_[p]⟦X⟧`**:
   `HidaOrdinary.finite_iwasawa_quot_maxIdeal` and
   `HidaOrdinary.iwasawaOrdinaryKlingen_charIdeal_witness` at the arithmetic weight-3 height-one
   prime `(X - p)` where Hida's ordinary projector annihilates a non-ordinary summand.
-/

noncomputable section

open UpperHalfPlane
open scoped MatrixGroups ModularForm Polynomial

public section

namespace HidaOrdinary

section AdicOrdinaryCongruence

/-- Projection onto the `I`-adic ordinary `T`-submodule `adicOrdinaryHeckeSubmodule I u_C hu_C`. -/
@[expose]
def adicOrdinaryHeckeProj {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [Finite (R ⧸ I)] {T C : Type*} [CommRing T] [Algebra R T]
    [AddCommGroup C] [Module R C] [Module.Finite R C] [IsAdicComplete I C]
    [Module T C] [IsScalarTower R T C] (u_C : C →ₗ[R] C)
    (hu_C : ∀ (t : T) (z : C), t • u_C z = u_C (t • z)) :
    C →ₗ[R] adicOrdinaryHeckeSubmodule I u_C hu_C where
  toFun z := ⟨adicOrdinaryProjector I u_C z,
    (mem_adicOrdinaryHeckeSubmodule_iff I u_C hu_C).2
      (adicOrdinaryProjector_apply_adicOrdinaryProjector I u_C z)⟩
  map_add' x y := Subtype.ext ((adicOrdinaryProjector I u_C).map_add x y)
  map_smul' r x := Subtype.ext ((adicOrdinaryProjector I u_C).map_smul r x)

/-- Definitional expansion of `adicOrdinaryHeckeProj`. -/
theorem adicOrdinaryHeckeProj_def {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [Finite (R ⧸ I)] {T C : Type*} [CommRing T] [Algebra R T]
    [AddCommGroup C] [Module R C] [Module.Finite R C] [IsAdicComplete I C]
    [Module T C] [IsScalarTower R T C] (u_C : C →ₗ[R] C)
    (hu_C : ∀ (t : T) (z : C), t • u_C z = u_C (t • z)) :
    adicOrdinaryHeckeProj I u_C hu_C =
      { toFun := fun z ↦ ⟨adicOrdinaryProjector I u_C z,
          (mem_adicOrdinaryHeckeSubmodule_iff I u_C hu_C).2
            (adicOrdinaryProjector_apply_adicOrdinaryProjector I u_C z)⟩
        map_add' := fun x y ↦ Subtype.ext ((adicOrdinaryProjector I u_C).map_add x y)
        map_smul' := fun r x ↦ Subtype.ext ((adicOrdinaryProjector I u_C).map_smul r x) } :=
  rfl

/-- Application formula for `adicOrdinaryHeckeProj`. -/
@[simp]
theorem adicOrdinaryHeckeProj_apply {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [Finite (R ⧸ I)] {T C : Type*} [CommRing T] [Algebra R T]
    [AddCommGroup C] [Module R C] [Module.Finite R C] [IsAdicComplete I C]
    [Module T C] [IsScalarTower R T C] (u_C : C →ₗ[R] C)
    (hu_C : ∀ (t : T) (z : C), t • u_C z = u_C (t • z)) (z : C) :
    ((adicOrdinaryHeckeProj I u_C hu_C z : adicOrdinaryHeckeSubmodule I u_C hu_C) : C) =
      adicOrdinaryProjector I u_C z :=
  rfl

/-- Compatibility of `adicOrdinaryHeckeProj` with `adicOrdinaryHeckeMap res` on `M^ord`. -/
theorem adicOrdinaryHeckeProj_eq_map {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [Finite (R ⧸ I)] {T M C : Type*} [CommRing T] [Algebra R T]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [IsAdicComplete I M]
    [Module T M] [IsScalarTower R T M]
    [AddCommGroup C] [Module R C] [Module.Finite R C] [IsAdicComplete I C]
    [Module T C] [IsScalarTower R T C]
    (u_M : M →ₗ[R] M) (u_C : C →ₗ[R] C)
    (hu_M : ∀ (t : T) (x : M), t • u_M x = u_M (t • x))
    (hu_C : ∀ (t : T) (z : C), t • u_C z = u_C (t • z))
    (res : M →ₗ[T] C)
    (hres_u : (res : M →ₗ[R] C) ∘ₗ u_M = u_C ∘ₗ (res : M →ₗ[R] C))
    {E : M} (hE : E ∈ adicOrdinaryHeckeSubmodule I u_M hu_M) :
    adicOrdinaryHeckeProj I u_C hu_C (res E) =
      adicOrdinaryHeckeMap I u_M hu_M u_C hu_C res hres_u ⟨E, hE⟩ := by
  apply Subtype.ext
  rw [adicOrdinaryHeckeProj_apply, adicOrdinaryHeckeMap_apply]
  have hcomm := LinearMap.congr_fun
    (comp_adicOrdinaryProjector_of_semiconj I u_M u_C (res : M →ₗ[R] C) hres_u) E
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars] at hcomm
  rw [← hcomm, (mem_adicOrdinaryHeckeSubmodule_iff I u_M hu_M).1 hE]

/-- Any Hecke algebra quotient `T →ₐ[R] T_S` acting coherently on `S` has congruence ideal at `χ`
contained in that of the faithful quotient `T ⧸ Module.annihilator T S₀` for any `T`-submodule
`S₀ ≤ S`. -/
theorem heckeCongruenceIdeal_le_of_submodule {R T T_S S : Type*}
    [CommRing R] [CommRing T] [Algebra R T] [CommRing T_S] [Algebra R T_S]
    (π_S : T →ₐ[R] T_S) (χ : T →ₐ[R] R)
    [AddCommGroup S] [Module T S] [Module T_S S]
    (hact : ∀ (t : T) (x : S), π_S t • x = t • x) (S₀ : Submodule T S) :
    heckeCongruenceIdeal π_S χ ≤
      heckeCongruenceIdeal (Ideal.Quotient.mkₐ R (Module.annihilator T S₀)) χ := by
  intro r hr
  rw [mem_heckeCongruenceIdeal_iff] at hr ⊢
  rcases hr with ⟨t, hker, hχ⟩
  refine ⟨t, ?_, hχ⟩
  change Ideal.Quotient.mk (Module.annihilator T S₀) t = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
  intro x
  ext
  change t • (x : S) = 0
  rw [← hact t (x : S), hker, zero_smul]

private def annihilatorQuotientAlgHom (R T M : Type*) [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M] :
    (T ⧸ Module.annihilator T M) →ₐ[R] Module.End R M :=
  Ideal.Quotient.liftₐ (Module.annihilator T M) (heckeActionHom R T M)
    (fun _ ht ↦ RingHom.mem_ker.1 ((ker_heckeActionHom R T M).symm ▸ ht))

@[instance_reducible]
private def annihilatorQuotientModule (R T M : Type*) [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M] :
    Module (T ⧸ Module.annihilator T M) M :=
  Module.compHom M (annihilatorQuotientAlgHom R T M).toRingHom

private lemma annihilatorQuotient_act (R T M : Type*) [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M]
    (t : T) (x : M) :
    @SMul.smul (T ⧸ Module.annihilator T M) M (annihilatorQuotientModule R T M).toSMul
      (Ideal.Quotient.mkₐ R (Module.annihilator T M) t) x = t • x :=
  heckeActionHom_apply R T M t x

private lemma exact_ordinary_res_mem_smul_top {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [Finite (R ⧸ I)] {T M C : Type*} [CommRing T] [Algebra R T]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [IsAdicComplete I M]
    [Module T M] [IsScalarTower R T M]
    [AddCommGroup C] [Module R C] [Module.Finite R C] [IsAdicComplete I C]
    [Module T C] [IsScalarTower R T C]
    (u_M : M →ₗ[R] M) (hu_M : ∀ (t : T) (x : M), t • u_M x = u_M (t • x))
    (u_C : C →ₗ[R] C) (hu_C : ∀ (t : T) (z : C), t • u_C z = u_C (t • z))
    (res : M →ₗ[T] C)
    (hres_u : (res : M →ₗ[R] C) ∘ₗ u_M = u_C ∘ₗ (res : M →ₗ[R] C))
    {J : Ideal R} {E : M} (hE_ord : E ∈ adicOrdinaryHeckeSubmodule I u_M hu_M)
    (hresE : res E ∈ J • (⊤ : Submodule R C)) :
    adicOrdinaryHeckeMap I u_M hu_M u_C hu_C res hres_u ⟨E, hE_ord⟩ ∈
      J • (⊤ : Submodule R (adicOrdinaryHeckeSubmodule I u_C hu_C)) := by
  have hle : J • (⊤ : Submodule R C) ≤
      (J • (⊤ : Submodule R (adicOrdinaryHeckeSubmodule I u_C hu_C))).comap
        (adicOrdinaryHeckeProj I u_C hu_C) := by
    rw [Submodule.smul_le]
    intro r hr c _
    change adicOrdinaryHeckeProj I u_C hu_C (r • c) ∈
      J • (⊤ : Submodule R (adicOrdinaryHeckeSubmodule I u_C hu_C))
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  rw [← adicOrdinaryHeckeProj_eq_map I u_M u_C hu_M hu_C res hres_u hE_ord]
  exact hle hresE

/-- **End-to-end `I`-adic ordinary Klingen Eisenstein congruence theorem**:
Given a short exact `T`-linear sequence `0 → S → M → C → 0` of finitely generated `I`-adically
complete `R`-modules equipped with commuting Hecke endomorphisms `u_S, u_M, u_C`, and an
ordinary `T`-eigenform `E ∈ M` (`u_M E = α • E` with `IsUnit α`, `∀ t, t • E = χ t • E`)
whose boundary `res E` lies in `J • ⊤` and whose evaluation `a₀ E` is a unit modulo `J`,
the Hida ordinary sequence `0 → S^ord → M^ord → C^ord → 0` is exact, `E ∈ M^ord`, there exists an
ordinary cusp form `f ∈ S^ord` congruent to `E` modulo `J • ⊤` with unit value `a₀ (ι f)` mod `J`,
the ordinary cuspidal congruence ideal is contained in `J`, and `T_S^ord ⧸ I_S^ord` surjects onto
`R ⧸ J`. -/
theorem ordinary_klingen_congruence_of_adically_complete
    {R T S M C : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) [Finite (R ⧸ I)]
    [CommRing T] [Algebra R T]
    [AddCommGroup S] [Module R S] [Module T S] [IsScalarTower R T S]
    [Module.Finite R S] [IsAdicComplete I S]
    [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M]
    [Module.Finite R M] [IsAdicComplete I M]
    [AddCommGroup C] [Module R C] [Module T C] [IsScalarTower R T C]
    [Module.Finite R C] [IsAdicComplete I C]
    (u_S : S →ₗ[R] S) (hu_S : ∀ (t : T) (x : S), t • u_S x = u_S (t • x))
    (u_M : M →ₗ[R] M) (hu_M : ∀ (t : T) (x : M), t • u_M x = u_M (t • x))
    (u_C : C →ₗ[R] C) (hu_C : ∀ (t : T) (x : C), t • u_C x = u_C (t • x))
    (ι : S →ₗ[T] M) (hι_u : (ι : S →ₗ[R] M) ∘ₗ u_S = u_M ∘ₗ (ι : S →ₗ[R] M))
    (hι : Function.Injective ι)
    (res : M →ₗ[T] C) (hres_u : (res : M →ₗ[R] C) ∘ₗ u_M = u_C ∘ₗ (res : M →ₗ[R] C))
    (hres : Function.Surjective res) (hex : Function.Exact ι res)
    (χ : T →ₐ[R] R) {J : Ideal R} {E : M} {α : R} (hα : IsUnit α) (huE : u_M E = α • E)
    (hE : ∀ t : T, t • E = χ t • E) (hresE : res E ∈ J • (⊤ : Submodule R C))
    (a₀ : M →ₗ[R] R) (ha₀ : IsUnit (Ideal.Quotient.mk J (a₀ E))) :
    let S_ord := adicOrdinaryHeckeSubmodule I u_S hu_S
    let M_ord := adicOrdinaryHeckeSubmodule I u_M hu_M
    let π_ord := Ideal.Quotient.mkₐ R (Module.annihilator T S_ord)
    E ∈ M_ord ∧
      (Function.Injective (adicOrdinaryHeckeMap I u_S hu_S u_M hu_M ι hι_u) ∧
        Function.Surjective (adicOrdinaryHeckeMap I u_M hu_M u_C hu_C res hres_u) ∧
        Function.Exact (adicOrdinaryHeckeMap I u_S hu_S u_M hu_M ι hι_u)
          (adicOrdinaryHeckeMap I u_M hu_M u_C hu_C res hres_u)) ∧
      (∃ f : S_ord, ι f.1 - E ∈ J • (⊤ : Submodule R M) ∧
        a₀ (ι f.1) - a₀ E ∈ J ∧ IsUnit (Ideal.Quotient.mk J (a₀ (ι f.1)))) ∧
      heckeCongruenceIdeal π_ord χ ≤ J ∧
      ∃ φ : ((T ⧸ Module.annihilator T S_ord) ⧸ cuspidalEisensteinIdeal π_ord χ) →ₐ[R]
          (R ⧸ J),
        Function.Surjective φ := by
  intro S_ord M_ord π_ord
  have hE_ord : E ∈ M_ord := mem_adicOrdinaryHeckeSubmodule_of_unit_smul I u_M hu_M hα huE
  have hord_ex := adicOrdinaryHeckeMap_exact I u_S hu_S u_M hu_M u_C hu_C
    ι hι_u res hres_u hex hι hres
  have hres_ord : adicOrdinaryHeckeMap I u_M hu_M u_C hu_C res hres_u ⟨E, hE_ord⟩ ∈
      J • (⊤ : Submodule R (adicOrdinaryHeckeSubmodule I u_C hu_C)) :=
    exact_ordinary_res_mem_smul_top I u_M hu_M u_C hu_C res hres_u hE_ord hresE
  have hE_eig_ord : ∀ t : T, t • (⟨E, hE_ord⟩ : M_ord) = χ t • (⟨E, hE_ord⟩ : M_ord) :=
    fun t ↦ Subtype.ext (hE t)
  let incl : M_ord →ₗ[R] M :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let a₀_ord : M_ord →ₗ[R] R := a₀.comp incl
  have hlift := @cuspFormLiftCongruence R T (T ⧸ Module.annihilator T S_ord) S_ord M_ord
    (adicOrdinaryHeckeSubmodule I u_C hu_C)
    _ _ _ _ _ π_ord χ _ _ (annihilatorQuotientModule R T S_ord)
    (annihilatorQuotient_act R T S_ord)
    _ _ _ _ _ _ _ _
    (adicOrdinaryHeckeMap I u_S hu_S u_M hu_M ι hι_u)
    (adicOrdinaryHeckeMap I u_M hu_M u_C hu_C res hres_u)
    hord_ex.2.1 hord_ex.2.2 J ⟨E, hE_ord⟩ hE_eig_ord hres_ord a₀_ord ha₀
  refine ⟨hE_ord, hord_ex, ?_, hlift.2,
    cuspEisensteinQuotientSurj π_ord Ideal.Quotient.mk_surjective χ hlift.2,
    cuspEisensteinQuotientSurj_surjective π_ord Ideal.Quotient.mk_surjective χ hlift.2⟩
  rcases hlift.1 with ⟨f, hdiff_ord, ha₀_diff, ha₀_unit⟩
  have hincl_le : J • (⊤ : Submodule R M_ord) ≤ (J • (⊤ : Submodule R M)).comap incl := by
    rw [Submodule.smul_le]
    intro r hr x _
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  have hmap_val : (adicOrdinaryHeckeMap I u_S hu_S u_M hu_M ι hι_u f : M) = ι f.1 :=
    adicOrdinaryHeckeMap_apply I u_S hu_S u_M hu_M ι hι_u f
  have hdiff_mem : ι f.1 - E ∈ J • (⊤ : Submodule R M) := by
    rw [← hmap_val]
    exact hincl_le hdiff_ord
  have ha₀_mem : a₀ (ι f.1) - a₀ E ∈ J := by
    simpa only [a₀_ord, incl, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      hmap_val] using ha₀_diff
  have ha₀_u : IsUnit (Ideal.Quotient.mk J (a₀ (ι f.1))) := by
    simpa only [a₀_ord, incl, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      hmap_val] using ha₀_unit
  exact ⟨f, hdiff_mem, ha₀_mem, ha₀_u⟩

/-- **Height-one ordinary length lower bound**:
Under the exact ordinary setup over an integrally closed Noetherian domain `A`, if
`res E ∈ (L_Eis) • ⊤` and `l E ∉ m_P` for some `l : M →ₗ[A] Localization.AtPrime P` at a
height-one prime `P`, then `heightOneOrder P L_Eis` bounds below the length of
`(T_S^ord / I_S^ord)_P`. -/
theorem ordinary_klingen_heightOneLength_ge_of_adically_complete
    {A T S M C : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (I : Ideal A) [Finite (A ⧸ I)] [CommRing T] [Algebra A T]
    [AddCommGroup S] [Module A S] [Module T S] [IsScalarTower A T S]
    [Module.Finite A S] [IsAdicComplete I S]
    [AddCommGroup M] [Module A M] [Module T M] [IsScalarTower A T M]
    [Module.Finite A M] [IsAdicComplete I M]
    [AddCommGroup C] [Module A C] [Module T C] [IsScalarTower A T C]
    [Module.Finite A C] [IsAdicComplete I C]
    (u_S : S →ₗ[A] S) (hu_S : ∀ (t : T) (x : S), t • u_S x = u_S (t • x))
    (u_M : M →ₗ[A] M) (hu_M : ∀ (t : T) (x : M), t • u_M x = u_M (t • x))
    (u_C : C →ₗ[A] C) (hu_C : ∀ (t : T) (x : C), t • u_C x = u_C (t • x))
    (ι : S →ₗ[T] M) (hι_u : (ι : S →ₗ[A] M) ∘ₗ u_S = u_M ∘ₗ (ι : S →ₗ[A] M))
    (hι : Function.Injective ι)
    (res : M →ₗ[T] C) (hres_u : (res : M →ₗ[A] C) ∘ₗ u_M = u_C ∘ₗ (res : M →ₗ[A] C))
    (hres : Function.Surjective res) (hex : Function.Exact ι res)
    (χ : T →ₐ[A] A) {L_Eis : A} {E : M} {α : A} (hα : IsUnit α) (huE : u_M E = α • E)
    (hE : ∀ t : T, t • E = χ t • E) (hresE : res E ∈ Ideal.span {L_Eis} • (⊤ : Submodule A C))
    (P : Ideal A) [P.IsPrime] (hP_ht : P.height = 1)
    (l : M →ₗ[A] Localization.AtPrime P)
    (hlE : l E ∉ IsLocalRing.maximalIdeal (Localization.AtPrime P)) :
    let S_ord := adicOrdinaryHeckeSubmodule I u_S hu_S
    let π_ord := Ideal.Quotient.mkₐ A (Module.annihilator T S_ord)
    TauCeti.Iwasawa.heightOneOrder P L_Eis ≤
      Module.length (Localization.AtPrime P)
        (LocalizedModule P.primeCompl
          ((T ⧸ Module.annihilator T S_ord) ⧸ cuspidalEisensteinIdeal π_ord χ)) := by
  intro S_ord π_ord
  have hE_ord : E ∈ adicOrdinaryHeckeSubmodule I u_M hu_M :=
    mem_adicOrdinaryHeckeSubmodule_of_unit_smul I u_M hu_M hα huE
  have hord_ex := adicOrdinaryHeckeMap_exact I u_S hu_S u_M hu_M u_C hu_C
    ι hι_u res hres_u hex hι hres
  have hres_ord := exact_ordinary_res_mem_smul_top I u_M hu_M u_C hu_C res hres_u hE_ord hresE
  have hE_eig_ord : ∀ t : T, t • (⟨E, hE_ord⟩ : adicOrdinaryHeckeSubmodule I u_M hu_M) =
      χ t • (⟨E, hE_ord⟩ : adicOrdinaryHeckeSubmodule I u_M hu_M) :=
    fun t ↦ Subtype.ext (hE t)
  let l_ord : adicOrdinaryHeckeSubmodule I u_M hu_M →ₗ[A] Localization.AtPrime P :=
    { toFun := fun x ↦ l x.1
      map_add' := fun _ _ ↦ l.map_add _ _
      map_smul' := fun r x ↦ l.map_smul r x.1 }
  exact @heightOneLength_cuspidalEisenstein_ge A T (T ⧸ Module.annihilator T S_ord)
    S_ord (adicOrdinaryHeckeSubmodule I u_M hu_M) (adicOrdinaryHeckeSubmodule I u_C hu_C)
    _ _ _ _ _ _ _ _ π_ord Ideal.Quotient.mk_surjective χ _ _
    (annihilatorQuotientModule A T S_ord) (annihilatorQuotient_act A T S_ord) _ _ _ _ _ _ _ _
    (adicOrdinaryHeckeMap I u_S hu_S u_M hu_M ι hι_u)
    (adicOrdinaryHeckeMap I u_M hu_M u_C hu_C res hres_u)
    hord_ex.2.1 hord_ex.2.2 L_Eis ⟨E, hE_ord⟩ hE_eig_ord hres_ord P _ hP_ht l_ord hlE

/-- **End-to-end `I`-adic ordinary Klingen characteristic-ideal divisibility**:
Over an integrally closed Noetherian UFD `A`, if `E` is `u_M`-ordinary (`u_M E = α • E` with
`IsUnit α`), `res E ∈ (L_Eis) • ⊤` with `L_Eis ≠ 0`, `T` has an element killing `S^ord` with
nonzero Eisenstein eigenvalue, and `E` is locally primitive at every height-one prime dividing
`L_Eis`, then `charIdeal A (T_S^ord ⧸ cuspidalEisensteinIdeal π_ord χ) ≤ Ideal.span {L_Eis}`. -/
theorem ordinary_klingen_charIdeal_le_of_adically_complete
    {A T S M C : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A]
    (I : Ideal A) [Finite (A ⧸ I)] [CommRing T] [Algebra A T]
    [AddCommGroup S] [Module A S] [Module T S] [IsScalarTower A T S]
    [Module.Finite A S] [IsAdicComplete I S]
    [AddCommGroup M] [Module A M] [Module T M] [IsScalarTower A T M]
    [Module.Finite A M] [IsAdicComplete I M]
    [AddCommGroup C] [Module A C] [Module T C] [IsScalarTower A T C]
    [Module.Finite A C] [IsAdicComplete I C]
    (u_S : S →ₗ[A] S) (hu_S : ∀ (t : T) (x : S), t • u_S x = u_S (t • x))
    (u_M : M →ₗ[A] M) (hu_M : ∀ (t : T) (x : M), t • u_M x = u_M (t • x))
    (u_C : C →ₗ[A] C) (hu_C : ∀ (t : T) (x : C), t • u_C x = u_C (t • x))
    (ι : S →ₗ[T] M) (hι_u : (ι : S →ₗ[A] M) ∘ₗ u_S = u_M ∘ₗ (ι : S →ₗ[A] M))
    (hι : Function.Injective ι)
    (res : M →ₗ[T] C) (hres_u : (res : M →ₗ[A] C) ∘ₗ u_M = u_C ∘ₗ (res : M →ₗ[A] C))
    (hres : Function.Surjective res) (hex : Function.Exact ι res)
    (χ : T →ₐ[A] A) {L_Eis : A} (hL : L_Eis ≠ 0) {E : M} {α : A}
    (hα : IsUnit α) (huE : u_M E = α • E)
    (hE : ∀ t : T, t • E = χ t • E) (hresE : res E ∈ Ideal.span {L_Eis} • (⊤ : Submodule A C))
    (hnt : ∃ t : T, (∀ x : adicOrdinaryHeckeSubmodule I u_S hu_S, t • x = 0) ∧ χ t ≠ 0)
    (hcoprime : ∀ (𝔭 : PrimeSpectrum A), 𝔭.asIdeal.height = 1 → L_Eis ∈ 𝔭.asIdeal →
      ∃ l : M →ₗ[A] Localization.AtPrime 𝔭.asIdeal,
        l E ∉ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭.asIdeal)) :
    let S_ord := adicOrdinaryHeckeSubmodule I u_S hu_S
    let π_ord := Ideal.Quotient.mkₐ A (Module.annihilator T S_ord)
    TauCeti.Iwasawa.charIdeal A
        ((T ⧸ Module.annihilator T S_ord) ⧸ cuspidalEisensteinIdeal π_ord χ) ≤
      Ideal.span {L_Eis} := by
  intro S_ord π_ord
  have hE_ord : E ∈ adicOrdinaryHeckeSubmodule I u_M hu_M :=
    mem_adicOrdinaryHeckeSubmodule_of_unit_smul I u_M hu_M hα huE
  have hord_ex := adicOrdinaryHeckeMap_exact I u_S hu_S u_M hu_M u_C hu_C
    ι hι_u res hres_u hex hι hres
  have hres_ord := exact_ordinary_res_mem_smul_top I u_M hu_M u_C hu_C res hres_u hE_ord hresE
  have hE_eig_ord : ∀ t : T, t • (⟨E, hE_ord⟩ : adicOrdinaryHeckeSubmodule I u_M hu_M) =
      χ t • (⟨E, hE_ord⟩ : adicOrdinaryHeckeSubmodule I u_M hu_M) :=
    fun t ↦ Subtype.ext (hE t)
  have hnt_ord : ∃ t : T, π_ord t = 0 ∧ χ t ≠ 0 := by
    rcases hnt with ⟨t, ht_kill, ht_eig⟩
    refine ⟨t, ?_, ht_eig⟩
    change Ideal.Quotient.mk (Module.annihilator T S_ord) t = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
    exact ht_kill
  have hcoprime_ord : ∀ (𝔭 : PrimeSpectrum A), 𝔭.asIdeal.height = 1 → L_Eis ∈ 𝔭.asIdeal →
      ∃ l : adicOrdinaryHeckeSubmodule I u_M hu_M →ₗ[A] Localization.AtPrime 𝔭.asIdeal,
        l ⟨E, hE_ord⟩ ∉ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭.asIdeal) := by
    intro 𝔭 h𝔭 hmem
    rcases hcoprime 𝔭 h𝔭 hmem with ⟨l, hl⟩
    exact ⟨{ toFun := fun x ↦ l x.1
             map_add' := fun _ _ ↦ l.map_add _ _
             map_smul' := fun r x ↦ l.map_smul r x.1 }, hl⟩
  exact @charIdeal_cuspidalEisenstein_le A T (T ⧸ Module.annihilator T S_ord)
    S_ord (adicOrdinaryHeckeSubmodule I u_M hu_M) (adicOrdinaryHeckeSubmodule I u_C hu_C)
    _ _ _ _ _ _ _ _ π_ord Ideal.Quotient.mk_surjective χ _ _
    (annihilatorQuotientModule A T S_ord) (annihilatorQuotient_act A T S_ord) _ _ _ _ _ _ _ _
    (adicOrdinaryHeckeMap I u_S hu_S u_M hu_M ι hι_u)
    (adicOrdinaryHeckeMap I u_M hu_M u_C hu_C res hres_u)
    hord_ex.2.1 hord_ex.2.2 L_Eis hL ⟨E, hE_ord⟩ hE_eig_ord hres_ord hnt_ord hcoprime_ord

/-- Primitive-coefficient-ideal formulation of
`ordinary_klingen_charIdeal_le_of_adically_complete`: if `primitiveCoeffIdeal A M E` is not
contained in any height-one prime containing `L_Eis`, then
`charIdeal A (T_S^ord ⧸ cuspidalEisensteinIdeal π_ord χ) ≤ Ideal.span {L_Eis}`. -/
theorem ordinary_klingen_charIdeal_le_of_primitiveCoeffIdeal
    {A T S M C : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A]
    (I : Ideal A) [Finite (A ⧸ I)] [CommRing T] [Algebra A T]
    [AddCommGroup S] [Module A S] [Module T S] [IsScalarTower A T S]
    [Module.Finite A S] [IsAdicComplete I S]
    [AddCommGroup M] [Module A M] [Module T M] [IsScalarTower A T M]
    [Module.Finite A M] [IsAdicComplete I M]
    [AddCommGroup C] [Module A C] [Module T C] [IsScalarTower A T C]
    [Module.Finite A C] [IsAdicComplete I C]
    (u_S : S →ₗ[A] S) (hu_S : ∀ (t : T) (x : S), t • u_S x = u_S (t • x))
    (u_M : M →ₗ[A] M) (hu_M : ∀ (t : T) (x : M), t • u_M x = u_M (t • x))
    (u_C : C →ₗ[A] C) (hu_C : ∀ (t : T) (x : C), t • u_C x = u_C (t • x))
    (ι : S →ₗ[T] M) (hι_u : (ι : S →ₗ[A] M) ∘ₗ u_S = u_M ∘ₗ (ι : S →ₗ[A] M))
    (hι : Function.Injective ι)
    (res : M →ₗ[T] C) (hres_u : (res : M →ₗ[A] C) ∘ₗ u_M = u_C ∘ₗ (res : M →ₗ[A] C))
    (hres : Function.Surjective res) (hex : Function.Exact ι res)
    (χ : T →ₐ[A] A) {L_Eis : A} (hL : L_Eis ≠ 0) {E : M} {α : A}
    (hα : IsUnit α) (huE : u_M E = α • E)
    (hE : ∀ t : T, t • E = χ t • E) (hresE : res E ∈ Ideal.span {L_Eis} • (⊤ : Submodule A C))
    (hnt : ∃ t : T, (∀ x : adicOrdinaryHeckeSubmodule I u_S hu_S, t • x = 0) ∧ χ t ≠ 0)
    (hprim : ∀ (𝔭 : PrimeSpectrum A), 𝔭.asIdeal.height = 1 → L_Eis ∈ 𝔭.asIdeal →
      ¬ primitiveCoeffIdeal A M E ≤ 𝔭.asIdeal) :
    let S_ord := adicOrdinaryHeckeSubmodule I u_S hu_S
    let π_ord := Ideal.Quotient.mkₐ A (Module.annihilator T S_ord)
    TauCeti.Iwasawa.charIdeal A
        ((T ⧸ Module.annihilator T S_ord) ⧸ cuspidalEisensteinIdeal π_ord χ) ≤
      Ideal.span {L_Eis} := by
  refine ordinary_klingen_charIdeal_le_of_adically_complete I u_S hu_S u_M hu_M u_C hu_C
    ι hι_u hι res hres_u hres hex χ hL hα huE hE hresE hnt fun 𝔭 h𝔭 hmem ↦ ?_
  have hnot := hprim 𝔭 h𝔭 hmem
  rw [primitiveCoeffIdeal_def, Ideal.span_le] at hnot
  obtain ⟨r, ⟨l, rfl⟩, hl⟩ := Set.not_subset.mp hnot
  have hl' : l E ∈ 𝔭.asIdeal.primeCompl := hl
  refine ⟨(Algebra.linearMap A (Localization.AtPrime 𝔭.asIdeal)).comp l, ?_⟩
  exact IsLocalRing.notMem_maximalIdeal.mpr
    (IsLocalization.map_units (Localization.AtPrime 𝔭.asIdeal) ⟨l E, hl'⟩)

end AdicOrdinaryCongruence

section CongruenceSplittingHelper

/-- Action of `CongruenceSplitRing R ϖ` on `R × R` via upper-triangular/lower-triangular
congruence matrices `((a, 0), (μ c, a + ϖ c))`. -/
def congruenceSplitProdAlgHom {R : Type*} [CommRing R] (ϖ μ : R) :
    CongruenceSplitRing R ϖ →ₐ[R] Module.End R (R × R) where
  toFun a :=
    { toFun := fun x ↦ (a.fst * x.1, μ * a.diff * x.1 + (a.fst + ϖ * a.diff) * x.2)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp <;> ring
  commutes' r := by ext <;> simp [algebraMap]

/-- Definitional expansion of `congruenceSplitProdAlgHom` as an `R`-linear endomorphism. -/
theorem congruenceSplitProdAlgHom_def {R : Type*} [CommRing R] (ϖ μ : R)
    (a : CongruenceSplitRing R ϖ) :
    (congruenceSplitProdAlgHom ϖ μ a : (R × R) →ₗ[R] (R × R)) =
      { toFun := fun x ↦ (a.fst * x.1, μ * a.diff * x.1 + (a.fst + ϖ * a.diff) * x.2)
        map_add' := fun _ _ ↦ by ext <;> simp <;> ring
        map_smul' := fun _ _ ↦ by ext <;> simp <;> ring } := by
  rw [congruenceSplitProdAlgHom]
  rfl

/-- Application formula for `congruenceSplitProdAlgHom`. -/
@[simp]
theorem congruenceSplitProdAlgHom_apply {R : Type*} [CommRing R] (ϖ μ : R)
    (a : CongruenceSplitRing R ϖ) (x : R × R) :
    congruenceSplitProdAlgHom ϖ μ a x =
      (a.fst * x.1, μ * a.diff * x.1 + (a.fst + ϖ * a.diff) * x.2) := by
  rw [congruenceSplitProdAlgHom]
  rfl

/-- `CongruenceSplitRing R ϖ`-module structure on `R × R` via `congruenceSplitProdAlgHom`. -/
@[instance_reducible]
def congruenceSplitProdModule {R : Type*} [CommRing R] (ϖ μ : R) :
    Module (CongruenceSplitRing R ϖ) (R × R) :=
  Module.compHom (R × R) (congruenceSplitProdAlgHom ϖ μ).toRingHom

/-- Definitional expansion of `congruenceSplitProdModule`. -/
theorem congruenceSplitProdModule_def {R : Type*} [CommRing R] (ϖ μ : R) :
    congruenceSplitProdModule ϖ μ =
      Module.compHom (R × R) (congruenceSplitProdAlgHom ϖ μ).toRingHom := by
  rw [congruenceSplitProdModule]

/-- Scalar multiplication formula for `congruenceSplitProdModule`. -/
@[simp]
theorem congruenceSplitProdModule_smul {R : Type*} [CommRing R] (ϖ μ : R)
    (a : CongruenceSplitRing R ϖ) (x : R × R) :
    @SMul.smul (CongruenceSplitRing R ϖ) (R × R) (congruenceSplitProdModule ϖ μ).toSMul a x =
      (a.fst * x.1, μ * a.diff * x.1 + (a.fst + ϖ * a.diff) * x.2) := by
  rw [congruenceSplitProdModule]
  exact congruenceSplitProdAlgHom_apply ϖ μ a x

/-- `IsScalarTower` compatibility between `R` and `CongruenceSplitRing R ϖ` on `R × R`. -/
theorem congruenceSplitProdTower {R : Type*} [CommRing R] (ϖ μ : R) :
    @IsScalarTower R (CongruenceSplitRing R ϖ) (R × R) _
      (congruenceSplitProdModule ϖ μ).toSMul _ := by
  refine @IsScalarTower.mk R (CongruenceSplitRing R ϖ) (R × R) _
    (congruenceSplitProdModule ϖ μ).toSMul _ fun r a x ↦ ?_
  change (congruenceSplitProdAlgHom ϖ μ (r • a)) x =
    r • (congruenceSplitProdAlgHom ϖ μ a) x
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  rfl

/-- Cuspidal `CongruenceSplitRing R ϖ`-module structure on `R` via `congruenceSplitSndAlgHom`. -/
@[instance_reducible]
def congruenceSplitCuspModule {R : Type*} [CommRing R] (ϖ : R) :
    Module (CongruenceSplitRing R ϖ) R :=
  Module.compHom R (congruenceSplitSndAlgHom ϖ).toRingHom

/-- Definitional expansion of `congruenceSplitCuspModule`. -/
theorem congruenceSplitCuspModule_def {R : Type*} [CommRing R] (ϖ : R) :
    congruenceSplitCuspModule ϖ = Module.compHom R (congruenceSplitSndAlgHom ϖ).toRingHom := by
  rw [congruenceSplitCuspModule]

/-- Scalar multiplication formula for `congruenceSplitCuspModule`. -/
@[simp]
theorem congruenceSplitCuspModule_smul {R : Type*} [CommRing R] (ϖ : R)
    (a : CongruenceSplitRing R ϖ) (y : R) :
    @SMul.smul (CongruenceSplitRing R ϖ) R (congruenceSplitCuspModule ϖ).toSMul a y =
      (a.fst + ϖ * a.diff) * y := by
  rw [congruenceSplitCuspModule]
  exact congrArg (· * y) (congruenceSplitSndAlgHom_apply ϖ a)

/-- `IsScalarTower` compatibility between `R` and `CongruenceSplitRing R ϖ` on cuspidal `R`. -/
theorem congruenceSplitCuspTower {R : Type*} [CommRing R] (ϖ : R) :
    @IsScalarTower R (CongruenceSplitRing R ϖ) R _
      (congruenceSplitCuspModule ϖ).toSMul _ := by
  refine @IsScalarTower.mk R (CongruenceSplitRing R ϖ) R _
    (congruenceSplitCuspModule ϖ).toSMul _ fun r a y ↦ ?_
  change (congruenceSplitSndAlgHom ϖ (r • a)) * y = r * ((congruenceSplitSndAlgHom ϖ a) * y)
  rw [Algebra.smul_def r a, map_mul, AlgHom.commutes]
  simp [mul_assoc]

@[instance_reducible]
private def congruenceSplitQuotModule {R : Type*} [CommRing R] (ϖ : R) :
    Module (CongruenceSplitRing R ϖ) R :=
  Module.compHom R (congruenceSplitFstAlgHom ϖ).toRingHom

private theorem congruenceSplitQuotTower {R : Type*} [CommRing R] (ϖ : R) :
    @IsScalarTower R (CongruenceSplitRing R ϖ) R _
      (congruenceSplitQuotModule ϖ).toSMul _ := by
  refine @IsScalarTower.mk R (CongruenceSplitRing R ϖ) R _
    (congruenceSplitQuotModule ϖ).toSMul _ fun r a x ↦ ?_
  change (congruenceSplitFstAlgHom ϖ (r • a)) * x = r * ((congruenceSplitFstAlgHom ϖ a) * x)
  rw [Algebra.smul_def r a, map_mul, AlgHom.commutes]
  simp [mul_assoc]

private lemma compatOfTowers (R : Type*) {T M₁ M₂ : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (m₁ : Module T M₁) (m₂ : Module T M₂)
    (t₁ : @IsScalarTower R T M₁ _ m₁.toSMul _) (t₂ : @IsScalarTower R T M₂ _ m₂.toSMul _) :
    @LinearMap.CompatibleSMul M₁ M₂ _ _ R T _ _ m₁ _ m₂ := by
  let _ := m₁
  let _ := m₂
  let _ := t₁
  let _ := t₂
  exact ⟨fun f r x ↦ by simp⟩

end CongruenceSplittingHelper

section Weight12RamanujanMod691

/-- Level-1 weight-12 Eisenstein series `E_{12} : ModularForm 𝒮ℒ 12`. -/
@[expose]
def eisensteinTwelve : ModularForm 𝒮ℒ 12 :=
  ModularForm.E (by norm_num : 3 ≤ 12)

/-- Definitional expansion of `eisensteinTwelve`. -/
theorem eisensteinTwelve_def :
    eisensteinTwelve = ModularForm.E (by norm_num : 3 ≤ 12) :=
  rfl

/-- Cube of the level-1 weight-4 Eisenstein series, cast to weight `12`. -/
@[expose]
def e₄Cube : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by norm_num : ((3 : ℕ) : ℤ) * 4 = 12) (ModularForm.E₄.pow 3)

/-- Definitional expansion of `e₄Cube`. -/
theorem e₄Cube_def :
    e₄Cube = ModularForm.mcast (by norm_num : ((3 : ℕ) : ℤ) * 4 = 12) (ModularForm.E₄.pow 3) :=
  rfl

/-- `q`-expansion of `e₄Cube` equals the cube of the `q`-expansion of `E₄`. -/
theorem qExpansion_e₄Cube :
    qExpansion 1 e₄Cube = qExpansion 1 ModularForm.E₄ ^ 3 := by
  rw [e₄Cube_def, ModularForm.qExpansion_mcast (by norm_num) rfl (ModularForm.E₄.pow 3)]
  exact ModularForm.qExpansion_pow zero_lt_one one_mem_strictPeriods_SL ModularForm.E₄ 3

/-- Exact relation in `M_{12}(\mathrm{SL}_2(\mathbb{Z}))`:
`691 • E_{12} = 691 • E_4^3 - 432000 • Δ`. -/
theorem eisenstein_twelve_eq_E4_cube_sub_discriminant :
    (691 : ℂ) • eisensteinTwelve =
      (691 : ℂ) • e₄Cube - (432000 : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant := by
  have h0 : (qExpansion 1 (eisensteinTwelve - e₄Cube)).coeff 0 = 0 := by
    rw [ModularForm.qExpansion_sub zero_lt_one one_mem_strictPeriods_SL, map_sub,
      eisensteinTwelve_def, TauCeti.ModularForm.E_twelve_qExpansion_coeff 0,
      qExpansion_e₄Cube, TauCeti.ModularForm.E₄_cube_qExpansion_coeff_zero]
    simp only [↓reduceIte, sub_self]
  obtain ⟨c, hc⟩ :=
    CuspForm.exists_smul_discriminant_of_weight_eq_twelve
      (ModularForm.toCuspForm (eisensteinTwelve - e₄Cube) h0)
  have hmod : eisensteinTwelve =
      e₄Cube + c • CuspForm.toModularFormₗ CuspForm.discriminant := by
    have hc' : (c • CuspForm.toModularFormₗ CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
        eisensteinTwelve - e₄Cube := by
      ext z
      have hcz := congrArg (fun f : CuspForm 𝒮ℒ 12 ↦ f z) hc
      simpa [CuspForm.toModularFormₗ_apply, ModularForm.toCuspForm_apply] using hcz
    rw [hc']
    exact (add_sub_cancel e₄Cube eisensteinTwelve).symm
  have hcoeff1 : (65520 / 691 : ℂ) = 720 + c := by
    have hq := congrArg (fun f : ModularForm 𝒮ℒ 12 ↦
      (ModularForm.qExpansionAddHom zero_lt_one one_mem_strictPeriods_SL 12 f).coeff 1) hmod
    simp only [map_add, ModularForm.qExpansionAddHom_apply, FunLike.coe_smul,
      ModularForm.qExpansion_smul zero_lt_one one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul, qExpansion_e₄Cube,
      TauCeti.ModularForm.E₄_cube_qExpansion_coeff_one] at hq
    have hE12 : (qExpansion 1 eisensteinTwelve).coeff 1 = (65520 / 691 : ℂ) := by
      rw [eisensteinTwelve_def, TauCeti.ModularForm.E_twelve_qExpansion_coeff 1]
      simp
    have hΔ1 : (qExpansion 1 (CuspForm.toModularFormₗ CuspForm.discriminant)).coeff 1 = 1 := by
      change (qExpansion 1 ModularForm.discriminant).coeff 1 = 1
      rw [← ModularForm.coe_ramanujanTau 1, ModularForm.ramanujanTau_one]
      norm_num
    rw [hE12, hΔ1, mul_one] at hq
    exact hq
  have hc_val : c = (-432000 / 691 : ℂ) := by linear_combination -hcoeff1
  have hscaled := congrArg (fun f : ModularForm 𝒮ℒ 12 ↦ (691 : ℂ) • f) hmod
  rw [smul_add, smul_smul, hc_val] at hscaled
  have hmul : (691 : ℂ) * (-432000 / 691 : ℂ) = -432000 := by norm_num
  rw [hmul, _root_.neg_smul, ← sub_eq_add_neg] at hscaled
  exact hscaled

/-- `E_{12}` is a normalized Hecke eigenform for `heckeTLevelOne 12 n` with eigenvalue
`σ_{11}(n)` for every `n ≥ 1`. -/
theorem heckeTLevelOne_eisensteinTwelve (n : ℕ) [NeZero n] :
    TauCeti.heckeTLevelOne 12 n eisensteinTwelve =
      (ArithmeticFunction.sigma 11 n : ℂ) • eisensteinTwelve := by
  let f : ModularForm 𝒮ℒ 12 :=
    TauCeti.heckeTLevelOne 12 n eisensteinTwelve -
      (ArithmeticFunction.sigma 11 n : ℂ) • eisensteinTwelve
  have hf_sub : qExpansion 1 f =
      qExpansion 1 (TauCeti.heckeTLevelOne 12 n eisensteinTwelve) -
        (ArithmeticFunction.sigma 11 n : ℂ) • qExpansion 1 eisensteinTwelve := by
    dsimp [f]
    rw [← ModularForm.qExpansionAddHom_apply zero_lt_one one_mem_strictPeriods_SL 12,
      map_sub, ModularForm.qExpansionAddHom_apply, ModularForm.qExpansionAddHom_apply,
      FunLike.coe_smul, ModularForm.qExpansion_smul zero_lt_one one_mem_strictPeriods_SL]
  have hf0 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [hf_sub, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
      TauCeti.qExpansion_coeff_zero_heckeTLevelOne 12 n eisensteinTwelve]
    have hE0 : (qExpansion 1 eisensteinTwelve).coeff 0 = 1 := by
      rw [eisensteinTwelve_def, TauCeti.ModularForm.E_twelve_qExpansion_coeff 0]
      simp
    have hsum : (∑ d ∈ n.divisors, (d : ℂ) ^ ((12 : ℤ) - 1)) =
        (ArithmeticFunction.sigma 11 n : ℂ) := by
      rw [ArithmeticFunction.sigma_apply]
      push_cast
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      norm_cast
    rw [hE0, hsum, mul_one, sub_self]
  have hf1 : (qExpansion 1 f).coeff 1 = 0 := by
    rw [hf_sub, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
      TauCeti.qExpansion_coeff_one_heckeTLevelOne 12 n eisensteinTwelve]
    have hEn : (qExpansion 1 eisensteinTwelve).coeff n =
        (65520 / 691 : ℂ) * (ArithmeticFunction.sigma 11 n : ℂ) := by
      rw [eisensteinTwelve_def, TauCeti.ModularForm.E_twelve_qExpansion_coeff n]
      simp only [NeZero.ne n, ↓reduceIte]
    have hE1 : (qExpansion 1 eisensteinTwelve).coeff 1 = (65520 / 691 : ℂ) := by
      rw [eisensteinTwelve_def, TauCeti.ModularForm.E_twelve_qExpansion_coeff 1]
      simp
    rw [hEn, hE1, mul_comm, sub_self]
  have hord : ((12 / 12 : ℕ) : ℕ∞) < (qExpansion 1 f).order := by
    have hle2 : (2 : ℕ∞) ≤ (qExpansion 1 f).order := by
      refine PowerSeries.nat_le_order _ 2 fun i hi ↦ ?_
      interval_cases i
      · exact hf0
      · exact hf1
    exact lt_of_lt_of_le (by decide : ((12 / 12 : ℕ) : ℕ∞) < 2) hle2
  exact sub_eq_zero.1 (ModularForm.sturm_bound_levelOne_nat (k := 12) hord)

/-- **Ramanujan's congruence modulo 691**:
`τ(m) ≡ σ_{11}(m) (mod 691)` in `ZMod 691` for all `m ≥ 1`. -/
theorem ramanujan_tau_mod_691 {m : ℕ} (hm : 1 ≤ m) :
    (ModularForm.ramanujanTau m : ZMod 691) = (ArithmeticFunction.sigma 11 m : ZMod 691) := by
  have hm0 : m ≠ 0 := by omega
  let P4 : PowerSeries ℤ := 1 + 240 * TauCeti.divisorSumSeries (R := ℤ) 3
  have hE4_cube : qExpansion 1 e₄Cube = (P4 ^ 3).map (Int.castRingHom ℂ) := by
    rw [qExpansion_e₄Cube, TauCeti.ModularForm.qExpansion_E₄_eq, map_pow]
  have hq := congrArg (fun f : ModularForm 𝒮ℒ 12 ↦
    (ModularForm.qExpansionAddHom zero_lt_one one_mem_strictPeriods_SL 12 f).coeff m)
    eisenstein_twelve_eq_E4_cube_sub_discriminant
  simp only [map_sub, ModularForm.qExpansionAddHom_apply, FunLike.coe_smul,
    ModularForm.qExpansion_smul zero_lt_one one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul, smul_eq_mul, hE4_cube, PowerSeries.coeff_map, eq_intCast] at hq
  have hE12m : (qExpansion 1 eisensteinTwelve).coeff m =
      (65520 / 691 : ℂ) * (ArithmeticFunction.sigma 11 m : ℂ) := by
    rw [eisensteinTwelve_def, TauCeti.ModularForm.E_twelve_qExpansion_coeff m]
    simp only [hm0, ↓reduceIte]
  have hΔm : (qExpansion 1 (CuspForm.toModularFormₗ CuspForm.discriminant)).coeff m =
      (ModularForm.ramanujanTau m : ℂ) := by
    change (qExpansion 1 ModularForm.discriminant).coeff m = (ModularForm.ramanujanTau m : ℂ)
    exact (ModularForm.coe_ramanujanTau m).symm
  rw [hE12m, hΔm] at hq
  have hC : ((65520 * (ArithmeticFunction.sigma 11 m : ℤ) : ℤ) : ℂ) =
      ((691 * (P4 ^ 3).coeff m - 432000 * ModularForm.ramanujanTau m : ℤ) : ℂ) := by
    push_cast
    linear_combination hq
  have hZ : (65520 : ℤ) * (ArithmeticFunction.sigma 11 m : ℤ) =
      691 * (P4 ^ 3).coeff m - 432000 * ModularForm.ramanujanTau m :=
    Int.cast_injective hC
  have hmod := congrArg (Int.cast (R := ZMod 691)) hZ
  push_cast at hmod
  have h691 : (691 : ZMod 691) = 0 := by decide
  have hcoeff : (-432000 : ZMod 691) = (65520 : ZMod 691) := by decide
  rw [h691, zero_mul, zero_sub, ← neg_mul, hcoeff] at hmod
  have hunit : IsUnit (65520 : ZMod 691) :=
    (ZMod.isUnit_iff_coprime 65520 691).2 (by decide)
  exact (hunit.mul_left_cancel hmod).symm

/-- Integer divisibility form of Ramanujan's congruence: `691 ∣ τ(m) - σ_{11}(m)` for all
`m ≥ 1`. -/
theorem sixNineOne_dvd_ramanujanTau_sub_sigma {m : ℕ} (hm : 1 ≤ m) :
    (691 : ℤ) ∣ ModularForm.ramanujanTau m - (ArithmeticFunction.sigma 11 m : ℤ) := by
  have hmod : ((ModularForm.ramanujanTau m - (ArithmeticFunction.sigma 11 m : ℤ) : ℤ) :
      ZMod 691) = 0 := by
    push_cast
    rw [ramanujan_tau_mod_691 hm, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 691).1 hmod

/-- Hecke action on `E_4^3` in `M_{12}(\mathrm{SL}_2(\mathbb{Z}))`:
`T_n(E_4^3) = σ_{11}(n) • E_4^3 + 432000 * ((τ(n) - σ_{11}(n)) / 691) • Δ`. -/
theorem heckeTLevelOne_e₄Cube (n : ℕ) [NeZero n] :
    TauCeti.heckeTLevelOne 12 n e₄Cube =
      (ArithmeticFunction.sigma 11 n : ℂ) • e₄Cube +
        ((432000 * ((ModularForm.ramanujanTau n - (ArithmeticFunction.sigma 11 n : ℤ)) / 691) :
          ℤ) : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant := by
  have h1 : (691 : ℂ) • e₄Cube =
      (691 : ℂ) • eisensteinTwelve +
        (432000 : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant := by
    rw [eisenstein_twelve_eq_E4_cube_sub_discriminant]
    abel
  have h2 := congrArg (TauCeti.heckeTLevelOne 12 n) h1
  rw [map_smul, map_add, map_smul, map_smul, heckeTLevelOne_eisensteinTwelve n,
    CuspForm.toModularFormₗ_eq_coe, TauCeti.heckeTLevelOne_coe_cuspForm,
    TauCeti.heckeTCuspLevelOne_discriminant n, ← CuspForm.toModularFormₗ_eq_coe, map_smul,
    smul_comm (691 : ℂ) _ eisensteinTwelve,
    eisenstein_twelve_eq_E4_cube_sub_discriminant] at h2
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))
  set c : ℤ := (ModularForm.ramanujanTau n - (ArithmeticFunction.sigma 11 n : ℤ)) / 691
  have hc : (691 : ℤ) * c = ModularForm.ramanujanTau n - (ArithmeticFunction.sigma 11 n : ℤ) :=
    Int.mul_ediv_cancel' (sixNineOne_dvd_ramanujanTau_sub_sigma hn1)
  have hcℂ : (691 : ℂ) * (c : ℂ) =
      (ModularForm.ramanujanTau n : ℂ) - (ArithmeticFunction.sigma 11 n : ℂ) := by
    exact_mod_cast hc
  have hrhs : (691 : ℂ) • (TauCeti.heckeTLevelOne 12 n e₄Cube) =
      (691 : ℂ) • ((ArithmeticFunction.sigma 11 n : ℂ) • e₄Cube +
        ((432000 * c : ℤ) : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant) := by
    rw [h2]
    ext τ
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    push_cast
    linear_combination -432000 * (CuspForm.toModularFormₗ CuspForm.discriminant) τ * hcℂ
  dsimp only [c] at hrhs
  exact smul_right_injective (ModularForm 𝒮ℒ 12) (by norm_num : (691 : ℂ) ≠ 0) hrhs

/-- Finiteness of the residue field `ℤ_[p] ⧸ maximalIdeal` for prime `p`. -/
theorem finite_padicInt_quot_maxIdeal (p : ℕ) [Fact p.Prime] :
    Finite (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) :=
  Finite.of_equiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv

private def algQuotEquivOfEq {R : Type*} [CommRing R] {I J : Ideal R} (h : I = J) :
    (R ⧸ I) ≃ₐ[R] (R ⧸ J) := by
  subst h
  exact AlgEquiv.refl

private lemma algQuotEquivOfEq_mk {R : Type*} [CommRing R] {I J : Ideal R} (h : I = J)
    (r : R) : algQuotEquivOfEq h (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r := by
  subst h
  rfl

private def congruenceSplitIncl {R : Type*} [CommRing R] (ϖ μ : R) :
    @LinearMap (CongruenceSplitRing R ϖ) (CongruenceSplitRing R ϖ) _ _
      (RingHom.id _) R (R × R) _ _
      (congruenceSplitCuspModule ϖ) (congruenceSplitProdModule ϖ μ) := by
  let _ := congruenceSplitCuspModule ϖ
  let _ := congruenceSplitProdModule ϖ μ
  exact
    { toFun := fun y ↦ (0, y)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun a y ↦ by
        change (0, (a.fst + ϖ * a.diff) * y) =
          (a.fst * 0, μ * a.diff * 0 + (a.fst + ϖ * a.diff) * y)
        ext <;> simp }

private def congruenceSplitRes {R : Type*} [CommRing R] (ϖ μ : R) :
    @LinearMap (CongruenceSplitRing R ϖ) (CongruenceSplitRing R ϖ) _ _
      (RingHom.id _) (R × R) R _ _
      (congruenceSplitProdModule ϖ μ) (congruenceSplitQuotModule ϖ) := by
  let _ := congruenceSplitProdModule ϖ μ
  let _ := congruenceSplitQuotModule ϖ
  exact
    { toFun := fun x ↦ x.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- **Weight-12 `691`-adic Hida ordinary congruence witness**:
Realizes the integral weight-12 lattice `ℤ E_4^3 ⊕ ℤ Δ ↪ M_{12}(\mathrm{SL}_2(\mathbb{Z}))`
and its `691`-adic completion `M = ℤ_[691] × ℤ_[691]` with actual Hecke operators `T_n` matching
`heckeTLevelOne 12 n`, Eisenstein generator `E = 691 E_{12} = (691, -432000)`, boundary constant
term `res`, `q^1`-coefficient `a₀(x, y) = 720 x + y` (`a₀(E) = 65520 ∈ ℤ_[691]ˣ`), and ordinary
operator `u = T_{691}` (`σ_{11}(691) ∈ ℤ_[691]ˣ`). Applying
`ordinary_klingen_congruence_of_adically_complete` yields `E ∈ M^ord`, exact ordinary sequence,
cuspidal congruence `f ∈ S^ord` mod `691` with `q^1`-unit, `heckeCongruenceIdeal π_S χ = (691)`,
and `Nontrivial (T_S ⧸ I_S)` with `T_S ⧸ I_S ≃ₐ[ℤ_[691]] ℤ_[691] ⧸ (691)`. -/
theorem weight12OrdinaryKlingen_mod_691_witness (p : ℕ) [Fact p.Prime] (hp : p = 691) :
    let R := ℤ_[p]
    let ϖ : R := (691 : R)
    let μ : R := (432000 : R)
    let T := CongruenceSplitRing R ϖ
    let χ : T →ₐ[R] R := congruenceSplitFstAlgHom ϖ
    let π_S : T →ₐ[R] R := congruenceSplitSndAlgHom ϖ
    let a₀ : (R × R) →ₗ[R] R :=
      { toFun := fun x ↦ 720 * x.1 + x.2
        map_add' := fun x₁ x₂ ↦ by simp; ring
        map_smul' := fun r x ↦ by simp; ring }
    let heckeMatZ : ∀ (n : ℕ) [NeZero n], (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := fun n _ ↦
      { toFun := fun v ↦
          ((ArithmeticFunction.sigma 11 n : ℤ) * v.1,
            432000 * ((ModularForm.ramanujanTau n - (ArithmeticFunction.sigma 11 n : ℤ)) / 691) *
              v.1 + ModularForm.ramanujanTau n * v.2)
        map_add' := fun v₁ v₂ ↦ by ext <;> simp <;> ring
        map_smul' := fun r v ↦ by ext <;> simp <;> ring }
    let embed12 : (ℤ × ℤ) →ₗ[ℤ] ModularForm 𝒮ℒ 12 :=
      { toFun := fun v ↦
          (v.1 : ℂ) • e₄Cube + (v.2 : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant
        map_add' := fun v₁ v₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, add_smul]
          abel
        map_smul' := fun r v ↦ by
          ext τ
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_mul,
            add_apply, smul_apply, RingHom.id_apply]
          ring }
    let T691 : T :=
      ⟨(ArithmeticFunction.sigma 11 691 : R),
        (((ModularForm.ramanujanTau 691 - (ArithmeticFunction.sigma 11 691 : ℤ)) / 691 : ℤ) : R)⟩
    let u_S : R →ₗ[R] R := (π_S T691) • LinearMap.id
    let hu_S : ∀ (t : T) (y : R),
        @SMul.smul T R (congruenceSplitCuspModule ϖ).toSMul t (u_S y) =
          u_S (@SMul.smul T R (congruenceSplitCuspModule ϖ).toSMul t y) := fun t y ↦ by
      change (π_S t) * ((π_S T691) * y) = (π_S T691) * ((π_S t) * y)
      ring
    let u_M : (R × R) →ₗ[R] (R × R) := congruenceSplitProdAlgHom ϖ μ T691
    let hu_M : ∀ (t : T) (x : R × R),
        @SMul.smul T (R × R) (congruenceSplitProdModule ϖ μ).toSMul t (u_M x) =
          u_M (@SMul.smul T (R × R) (congruenceSplitProdModule ϖ μ).toSMul t x) := fun t x ↦ by
      change (congruenceSplitProdAlgHom ϖ μ t * congruenceSplitProdAlgHom ϖ μ T691) x =
        (congruenceSplitProdAlgHom ϖ μ T691 * congruenceSplitProdAlgHom ϖ μ t) x
      rw [← map_mul, ← map_mul, mul_comm]
    let E : R × R := (ϖ, -μ)
    (Function.Injective embed12 ∧
      (∀ (n : ℕ) [NeZero n] (v : ℤ × ℤ),
        TauCeti.heckeTLevelOne 12 n (embed12 v) = embed12 (heckeMatZ n v)) ∧
      embed12 (691, -432000) = (691 : ℂ) • eisensteinTwelve) ∧
      (E ∈ @adicOrdinaryHeckeSubmodule R _ _ (IsLocalRing.maximalIdeal R)
          (finite_padicInt_quot_maxIdeal p) T (R × R) _ _ _ _ _
          (isAdicComplete_prod (IsLocalRing.maximalIdeal R))
          (congruenceSplitProdModule ϖ μ) (congruenceSplitProdTower ϖ μ) u_M hu_M ∧
      (∃ f : @adicOrdinaryHeckeSubmodule R _ _ (IsLocalRing.maximalIdeal R)
          (finite_padicInt_quot_maxIdeal p) T R _ _ _ _ _ _
          (congruenceSplitCuspModule ϖ) (congruenceSplitCuspTower ϖ) u_S hu_S,
        (0, f.1) - E ∈ Ideal.span {ϖ} • (⊤ : Submodule R (R × R)) ∧
          a₀ (0, f.1) - a₀ E ∈ Ideal.span {ϖ} ∧
          IsUnit (Ideal.Quotient.mk (Ideal.span {ϖ}) (a₀ (0, f.1)))) ∧
      heckeCongruenceIdeal π_S χ = Ideal.span {ϖ} ∧
      Nontrivial (R ⧸ cuspidalEisensteinIdeal π_S χ) ∧
      ∃ e : (R ⧸ cuspidalEisensteinIdeal π_S χ) ≃ₐ[R] (R ⧸ Ideal.span {ϖ}),
        e (Ideal.Quotient.mk _ (π_S ⟨2049, -3⟩)) = Ideal.Quotient.mk _ (2049 : R)) := by
  subst hp
  intro R ϖ μ T χ π_S a₀ heckeMatZ embed12 T691 u_S hu_S u_M hu_M E
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- Injectivity of `ℤ E_4^3 ⊕ ℤ Δ ↪ M_{12}(SL_2(ℤ))`
    intro v₁ v₂ hv
    have heq : (v₁.1 : ℂ) • e₄Cube + (v₁.2 : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant =
        (v₂.1 : ℂ) • e₄Cube + (v₂.2 : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant := hv
    have hq0 := congrArg (fun f : ModularForm 𝒮ℒ 12 ↦
      (ModularForm.qExpansionAddHom zero_lt_one one_mem_strictPeriods_SL 12 f).coeff 0) heq
    have hq1 := congrArg (fun f : ModularForm 𝒮ℒ 12 ↦
      (ModularForm.qExpansionAddHom zero_lt_one one_mem_strictPeriods_SL 12 f).coeff 1) heq
    have hΔ0 : (qExpansion 1 (CuspForm.toModularFormₗ CuspForm.discriminant)).coeff 0 = 0 := by
      change (qExpansion 1 ModularForm.discriminant).coeff 0 = 0
      rw [← ModularForm.coe_ramanujanTau 0, ModularForm.ramanujanTau_zero]
      norm_num
    have hΔ1 : (qExpansion 1 (CuspForm.toModularFormₗ CuspForm.discriminant)).coeff 1 = 1 := by
      change (qExpansion 1 ModularForm.discriminant).coeff 1 = 1
      rw [← ModularForm.coe_ramanujanTau 1, ModularForm.ramanujanTau_one]
      norm_num
    simp only [map_add, ModularForm.qExpansionAddHom_apply, FunLike.coe_smul,
      ModularForm.qExpansion_smul zero_lt_one one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul, qExpansion_e₄Cube,
      TauCeti.ModularForm.E₄_cube_qExpansion_coeff_zero,
      TauCeti.ModularForm.E₄_cube_qExpansion_coeff_one, hΔ0, hΔ1,
      mul_zero, mul_one, add_zero] at hq0 hq1
    have h1 : v₁.1 = v₂.1 := Int.cast_injective hq0
    have h2 : v₁.2 = v₂.2 := by
      have : (v₁.2 : ℂ) = (v₂.2 : ℂ) := by linear_combination hq1 - 720 * hq0
      exact Int.cast_injective this
    exact Prod.ext h1 h2
  · -- Hecke invariance of the weight-12 integral lattice
    intro n _ v
    change TauCeti.heckeTLevelOne 12 n
        ((v.1 : ℂ) • e₄Cube + (v.2 : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant) =
      (((ArithmeticFunction.sigma 11 n : ℤ) * v.1 : ℤ) : ℂ) • e₄Cube +
        (((432000 * ((ModularForm.ramanujanTau n - (ArithmeticFunction.sigma 11 n : ℤ)) / 691) *
            v.1 + ModularForm.ramanujanTau n * v.2 : ℤ) : ℂ) •
          CuspForm.toModularFormₗ CuspForm.discriminant)
    have hΔ_hecke :
        TauCeti.heckeTLevelOne 12 n (CuspForm.toModularFormₗ CuspForm.discriminant) =
          (ModularForm.ramanujanTau n : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant := by
      rw [CuspForm.toModularFormₗ_eq_coe, TauCeti.heckeTLevelOne_coe_cuspForm,
        TauCeti.heckeTCuspLevelOne_discriminant n]
      ext τ; rfl
    rw [map_add, map_smul, map_smul, heckeTLevelOne_e₄Cube n, hΔ_hecke]
    push_cast
    rw [smul_add, smul_smul, smul_smul, smul_smul, add_assoc]
    congr 1
    · rw [mul_comm]
    · rw [← add_smul]
      congr 1
      ring
  · -- `691 E_{12}` inside the integral lattice
    dsimp [embed12]
    push_cast
    rw [eisenstein_twelve_eq_E4_cube_sub_discriminant, sub_eq_add_neg, _root_.neg_smul]
  · -- Congruence and ordinary projection in `M_{12}(ℤ_[691])`
    let u_C : R →ₗ[R] R := (ArithmeticFunction.sigma 11 691 : R) • LinearMap.id
    let hu_C : ∀ (t : T) (x : R),
        @SMul.smul T R (congruenceSplitQuotModule ϖ).toSMul t (u_C x) =
          u_C (@SMul.smul T R (congruenceSplitQuotModule ϖ).toSMul t x) := fun t x ↦ by
      change t.fst * ((ArithmeticFunction.sigma 11 691 : R) * x) =
        (ArithmeticFunction.sigma 11 691 : R) * (t.fst * x)
      ring
    let ι := congruenceSplitIncl ϖ μ
    let res := congruenceSplitRes ϖ μ
    have hι_u : @LinearMap.restrictScalars R T R (R × R) _ _ _ _ _ _
          (congruenceSplitCuspModule ϖ) (congruenceSplitProdModule ϖ μ)
          (compatOfTowers R (congruenceSplitCuspModule ϖ) (congruenceSplitProdModule ϖ μ)
            (congruenceSplitCuspTower ϖ) (congruenceSplitProdTower ϖ μ)) ι ∘ₗ u_S =
        u_M ∘ₗ @LinearMap.restrictScalars R T R (R × R) _ _ _ _ _ _
          (congruenceSplitCuspModule ϖ) (congruenceSplitProdModule ϖ μ)
          (compatOfTowers R (congruenceSplitCuspModule ϖ) (congruenceSplitProdModule ϖ μ)
            (congruenceSplitCuspTower ϖ) (congruenceSplitProdTower ϖ μ)) ι := by
      refine LinearMap.ext fun y ↦ Prod.ext ?_ ?_
      · change (0 : R) = T691.fst * 0
        ring
      · change (congruenceSplitSndAlgHom ϖ T691) * y =
          μ * T691.diff * 0 + (T691.fst + ϖ * T691.diff) * y
        rw [congruenceSplitSndAlgHom_apply]
        ring
    have hres_u : @LinearMap.restrictScalars R T (R × R) R _ _ _ _ _ _
          (congruenceSplitProdModule ϖ μ) (congruenceSplitQuotModule ϖ)
          (compatOfTowers R (congruenceSplitProdModule ϖ μ) (congruenceSplitQuotModule ϖ)
            (congruenceSplitProdTower ϖ μ) (congruenceSplitQuotTower ϖ)) res ∘ₗ u_M =
        u_C ∘ₗ @LinearMap.restrictScalars R T (R × R) R _ _ _ _ _ _
          (congruenceSplitProdModule ϖ μ) (congruenceSplitQuotModule ϖ)
          (compatOfTowers R (congruenceSplitProdModule ϖ μ) (congruenceSplitQuotModule ϖ)
            (congruenceSplitProdTower ϖ μ) (congruenceSplitQuotTower ϖ)) res :=
      LinearMap.ext fun x ↦ by
        change T691.fst * x.1 = (ArithmeticFunction.sigma 11 691 : R) * x.1
        rfl
    have hι : Function.Injective ι := fun _ _ h ↦ congrArg Prod.snd h
    have hres : Function.Surjective res := fun x ↦ ⟨(x, 0), rfl⟩
    have hex : Function.Exact ι res := by
      intro x
      constructor
      · intro hx
        change x.1 = 0 at hx
        exact ⟨x.2, Prod.ext hx.symm rfl⟩
      · rintro ⟨y, rfl⟩
        rfl
    have hsig_cop : Nat.Coprime 691 (ArithmeticFunction.sigma 11 691) := by
      have hp691 : Nat.Prime 691 := Fact.out
      rw [hp691.coprime_iff_not_dvd, ArithmeticFunction.sigma_apply, hp691.divisors]
      intro hdvd
      simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 691), one_pow] at hdvd
      have h1 : 691 ∣ 1 :=
        (Nat.dvd_add_iff_left (dvd_pow_self 691 (by decide : 11 ≠ 0))).2 hdvd
      exact absurd (Nat.le_of_dvd Nat.zero_lt_one h1) (by decide)
    have hα : IsUnit (ArithmeticFunction.sigma 11 691 : R) :=
      PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hsig_cop)
    have huE : u_M E = (ArithmeticFunction.sigma 11 691 : R) • E := by
      change (T691.fst * ϖ, μ * T691.diff * ϖ + (T691.fst + ϖ * T691.diff) * (-μ)) =
        ((ArithmeticFunction.sigma 11 691 : R) * ϖ,
          (ArithmeticFunction.sigma 11 691 : R) * (-μ))
      exact Prod.ext rfl (by dsimp [T691]; ring)
    have hE : ∀ t : T,
        @SMul.smul T (R × R) (congruenceSplitProdModule ϖ μ).toSMul t E = χ t • E := by
      intro t
      change (t.fst * ϖ, μ * t.diff * ϖ + (t.fst + ϖ * t.diff) * (-μ)) =
        (t.fst * ϖ, t.fst * (-μ))
      exact Prod.ext rfl (by ring)
    have hresE : res E ∈ Ideal.span {ϖ} • (⊤ : Submodule R R) := by
      change ϖ ∈ Ideal.span {ϖ} • (⊤ : Submodule R R)
      simpa only [smul_eq_mul, mul_one] using
        Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton ϖ))
          (Submodule.mem_top : (1 : R) ∈ ⊤)
    have ha₀_val : a₀ E = (65520 : R) := by dsimp [a₀, E, ϖ, μ]; norm_num
    have ha₀_unitR : IsUnit (65520 : R) :=
      PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by decide))
    have ha₀ : IsUnit (Ideal.Quotient.mk (Ideal.span {ϖ}) (a₀ E)) := by
      rw [ha₀_val]
      exact ha₀_unitR.map _
    have hcong := @ordinary_klingen_congruence_of_adically_complete R T R (R × R) R _ _
      (IsLocalRing.maximalIdeal R) (finite_padicInt_quot_maxIdeal 691) _ _ _ _
      (congruenceSplitCuspModule ϖ) (congruenceSplitCuspTower ϖ) _ _ _ _
      (congruenceSplitProdModule ϖ μ) (congruenceSplitProdTower ϖ μ) _
      (isAdicComplete_prod (IsLocalRing.maximalIdeal R)) _ _
      (congruenceSplitQuotModule ϖ) (congruenceSplitQuotTower ϖ) _ _
      u_S hu_S u_M hu_M u_C hu_C ι hι_u hι res hres_u hres hex χ
      (Ideal.span {ϖ}) E (ArithmeticFunction.sigma 11 691 : R) hα huE hE hresE a₀ ha₀
    have hle_ord : heckeCongruenceIdeal π_S χ ≤ Ideal.span {ϖ} := by
      have hact : ∀ (t : T) (y : R), π_S t • y =
          @SMul.smul T R (congruenceSplitCuspModule ϖ).toSMul t y := fun _ _ ↦ rfl
      have hsub := @heckeCongruenceIdeal_le_of_submodule R T R R _ _ _ _ _ π_S χ _
        (congruenceSplitCuspModule ϖ) _ hact
        (@adicOrdinaryHeckeSubmodule R _ _ (IsLocalRing.maximalIdeal R)
          (finite_padicInt_quot_maxIdeal 691) T R _ _ _ _ _ _
          (congruenceSplitCuspModule ϖ) (congruenceSplitCuspTower ϖ) u_S hu_S)
      exact hsub.trans hcong.2.2.2.1
    have h_eq : heckeCongruenceIdeal π_S χ = Ideal.span {ϖ} := by
      apply le_antisymm hle_ord
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have hmem2073 : (2073 : R) ∈ heckeCongruenceIdeal π_S χ := by
        rw [mem_heckeCongruenceIdeal_iff]
        refine ⟨⟨2049, -3⟩ - algebraMap R T (-24 : R), ?_, ?_⟩
        · rw [map_sub, AlgHom.commutes]
          change (2049 : R) + ϖ * (-3 : R) - (-24 : R) = 0
          dsimp [ϖ]; norm_num
        · rw [map_sub, AlgHom.commutes]
          change (2049 : R) - (-24 : R) = (2073 : R)
          norm_num
      have hunit3 : IsUnit (3 : R) :=
        PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by decide))
      rcases hunit3 with ⟨u3, hu3⟩
      have hmul := (heckeCongruenceIdeal π_S χ).mul_mem_left ((u3⁻¹ : Rˣ) : R) hmem2073
      have h2073 : (2073 : R) = (3 : R) * ϖ := by dsimp [ϖ]; norm_num
      rw [h2073, ← hu3, ← mul_assoc, Units.inv_mul, one_mul] at hmul
      exact hmul
    have hπ_surj : Function.Surjective π_S := fun r ↦ ⟨⟨r, 0⟩, by
      change r + ϖ * 0 = r; ring⟩
    let e_alg : (R ⧸ cuspidalEisensteinIdeal π_S χ) ≃ₐ[R] (R ⧸ Ideal.span {ϖ}) :=
      (eisensteinQuotientAlgEquiv π_S hπ_surj χ).trans (algQuotEquivOfEq h_eq)
    have hϖ_nonunit : ¬ IsUnit ϖ := by
      rw [PadicInt.isUnit_iff]
      change ‖((691 : ℕ) : ℤ_[691])‖ ≠ 1
      rw [PadicInt.norm_p]
      norm_num
    have hnt_span : Nontrivial (R ⧸ Ideal.span {ϖ}) :=
      Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ hϖ_nonunit
        (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp htop)))
    have hnt_quot : Nontrivial (R ⧸ cuspidalEisensteinIdeal π_S χ) :=
      @Equiv.nontrivial _ _ e_alg.toEquiv hnt_span
    refine ⟨hcong.1, ?_, h_eq, hnt_quot, e_alg, ?_⟩
    · rcases hcong.2.2.1 with ⟨f, h1, h2, h3⟩
      exact ⟨f, h1, h2, h3⟩
    · change algQuotEquivOfEq h_eq
          (eisensteinQuotientAlgEquiv π_S hπ_surj χ (Ideal.Quotient.mk _ (π_S ⟨2049, -3⟩))) =
        Ideal.Quotient.mk _ (2049 : R)
      rw [eisensteinQuotientAlgEquiv_mk π_S hπ_surj χ ⟨2049, -3⟩, algQuotEquivOfEq_mk]
      rfl

end Weight12RamanujanMod691

section IwasawaOrdinaryCongruence

/-- Finiteness of the residue field `ℤ_[p]⟦X⟧ ⧸ maximalIdeal` for prime `p`. -/
theorem finite_iwasawa_quot_maxIdeal (p : ℕ) [Fact p.Prime] :
    Finite (PowerSeries ℤ_[p] ⧸ IsLocalRing.maximalIdeal (PowerSeries ℤ_[p])) :=
  Finite.of_equiv (ZMod p)
    ((TauCeti.PowerSeries.residueFieldEquiv (R := ℤ_[p])).trans
      (PadicInt.residueField (p := p))).symm.toEquiv

/-- Algebra action of `CongruenceSplitRing R ϖ` on `R × R` preserving the cuspidal/Eisenstein
product splitting `(y, z) ↦ ((a + ϖ c) y, a z)`. -/
def congruenceSplitExtCuspAlgHom {R : Type*} [CommRing R] (ϖ : R) :
    CongruenceSplitRing R ϖ →ₐ[R] Module.End R (R × R) where
  toFun a :=
    { toFun := fun s ↦ ((a.fst + ϖ * a.diff) * s.1, a.fst * s.2)
      map_add' := fun _ _ ↦ Prod.ext (by simp; ring) (by simp; ring)
      map_smul' := fun _ _ ↦ Prod.ext (by simp; ring) (by simp; ring) }
  map_one' := LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)
  map_mul' a b := LinearMap.ext fun _ ↦ Prod.ext (by simp; ring) (by simp; ring)
  map_zero' := LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)
  map_add' a b := LinearMap.ext fun _ ↦ Prod.ext (by simp; ring) (by simp; ring)
  commutes' r := LinearMap.ext fun _ ↦ Prod.ext (by simp [algebraMap]) (by simp [algebraMap])

/-- Definitional expansion of `congruenceSplitExtCuspAlgHom` as an `R`-linear endomorphism. -/
theorem congruenceSplitExtCuspAlgHom_def {R : Type*} [CommRing R] (ϖ : R)
    (a : CongruenceSplitRing R ϖ) :
    (congruenceSplitExtCuspAlgHom ϖ a : (R × R) →ₗ[R] (R × R)) =
      { toFun := fun s ↦ ((a.fst + ϖ * a.diff) * s.1, a.fst * s.2)
        map_add' := fun _ _ ↦ Prod.ext (by simp; ring) (by simp; ring)
        map_smul' := fun _ _ ↦ Prod.ext (by simp; ring) (by simp; ring) } := by
  rw [congruenceSplitExtCuspAlgHom]
  rfl

/-- Application formula for `congruenceSplitExtCuspAlgHom`. -/
@[simp]
theorem congruenceSplitExtCuspAlgHom_apply {R : Type*} [CommRing R] (ϖ : R)
    (a : CongruenceSplitRing R ϖ) (s : R × R) :
    congruenceSplitExtCuspAlgHom ϖ a s = ((a.fst + ϖ * a.diff) * s.1, a.fst * s.2) := by
  rw [congruenceSplitExtCuspAlgHom]
  rfl

/-- `CongruenceSplitRing R ϖ`-module structure on `R × R` via `congruenceSplitExtCuspAlgHom`. -/
@[instance_reducible]
def congruenceSplitExtCuspModule {R : Type*} [CommRing R] (ϖ : R) :
    Module (CongruenceSplitRing R ϖ) (R × R) :=
  Module.compHom (R × R) (congruenceSplitExtCuspAlgHom ϖ).toRingHom

/-- Definitional expansion of `congruenceSplitExtCuspModule`. -/
theorem congruenceSplitExtCuspModule_def {R : Type*} [CommRing R] (ϖ : R) :
    congruenceSplitExtCuspModule ϖ =
      Module.compHom (R × R) (congruenceSplitExtCuspAlgHom ϖ).toRingHom := by
  rw [congruenceSplitExtCuspModule]

/-- Scalar multiplication formula for `congruenceSplitExtCuspModule`. -/
@[simp]
theorem congruenceSplitExtCuspModule_smul {R : Type*} [CommRing R] (ϖ : R)
    (a : CongruenceSplitRing R ϖ) (s : R × R) :
    @SMul.smul (CongruenceSplitRing R ϖ) (R × R) (congruenceSplitExtCuspModule ϖ).toSMul a s =
      ((a.fst + ϖ * a.diff) * s.1, a.fst * s.2) := by
  rw [congruenceSplitExtCuspModule]
  exact congruenceSplitExtCuspAlgHom_apply ϖ a s

/-- `IsScalarTower` compatibility between `R` and `CongruenceSplitRing R ϖ` on `R × R`. -/
theorem congruenceSplitExtCuspTower {R : Type*} [CommRing R] (ϖ : R) :
    @IsScalarTower R (CongruenceSplitRing R ϖ) (R × R) _
      (congruenceSplitExtCuspModule ϖ).toSMul _ := by
  refine @IsScalarTower.mk R (CongruenceSplitRing R ϖ) (R × R) _
    (congruenceSplitExtCuspModule ϖ).toSMul _ fun r a s ↦ ?_
  change (congruenceSplitExtCuspAlgHom ϖ (r • a)) s =
    r • (congruenceSplitExtCuspAlgHom ϖ a) s
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  rfl

private def congruenceSplitExtProdAlgHom {R : Type*} [CommRing R] (ϖ μ : R) :
    CongruenceSplitRing R ϖ →ₐ[R] Module.End R ((R × R) × R) where
  toFun a :=
    { toFun := fun x ↦
        ((a.fst * x.1.1, μ * a.diff * x.1.1 + (a.fst + ϖ * a.diff) * x.1.2), a.fst * x.2)
      map_add' := fun _ _ ↦ Prod.ext (Prod.ext (by simp; ring) (by simp; ring)) (by simp; ring)
      map_smul' := fun _ _ ↦
        Prod.ext (Prod.ext (by simp; ring) (by simp; ring)) (by simp; ring) }
  map_one' := LinearMap.ext fun _ ↦ Prod.ext (Prod.ext (by simp) (by simp)) (by simp)
  map_mul' a b :=
    LinearMap.ext fun _ ↦ Prod.ext (Prod.ext (by simp; ring) (by simp; ring)) (by simp; ring)
  map_zero' := LinearMap.ext fun _ ↦ Prod.ext (Prod.ext (by simp) (by simp)) (by simp)
  map_add' a b :=
    LinearMap.ext fun _ ↦ Prod.ext (Prod.ext (by simp; ring) (by simp; ring)) (by simp; ring)
  commutes' r :=
    LinearMap.ext fun _ ↦
      Prod.ext (Prod.ext (by simp [algebraMap]) (by simp [algebraMap])) (by simp [algebraMap])

@[instance_reducible]
private def congruenceSplitExtProdModule {R : Type*} [CommRing R] (ϖ μ : R) :
    Module (CongruenceSplitRing R ϖ) ((R × R) × R) :=
  Module.compHom ((R × R) × R) (congruenceSplitExtProdAlgHom ϖ μ).toRingHom

private theorem congruenceSplitExtProdTower {R : Type*} [CommRing R] (ϖ μ : R) :
    @IsScalarTower R (CongruenceSplitRing R ϖ) ((R × R) × R) _
      (congruenceSplitExtProdModule ϖ μ).toSMul _ := by
  refine @IsScalarTower.mk R (CongruenceSplitRing R ϖ) ((R × R) × R) _
    (congruenceSplitExtProdModule ϖ μ).toSMul _ fun r a x ↦ ?_
  change (congruenceSplitExtProdAlgHom ϖ μ (r • a)) x =
    r • (congruenceSplitExtProdAlgHom ϖ μ a) x
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  rfl

private def congruenceSplitExtIncl {R : Type*} [CommRing R] (ϖ μ : R) :
    @LinearMap (CongruenceSplitRing R ϖ) (CongruenceSplitRing R ϖ) _ _
      (RingHom.id _) (R × R) ((R × R) × R) _ _
      (congruenceSplitExtCuspModule ϖ) (congruenceSplitExtProdModule ϖ μ) := by
  let _ := congruenceSplitExtCuspModule ϖ
  let _ := congruenceSplitExtProdModule ϖ μ
  exact
    { toFun := fun s ↦ ((0, s.1), s.2)
      map_add' := fun _ _ ↦ Prod.ext (Prod.ext (by simp) rfl) rfl
      map_smul' := fun a s ↦ by
        change ((0, (a.fst + ϖ * a.diff) * s.1), a.fst * s.2) =
          ((a.fst * 0, μ * a.diff * 0 + (a.fst + ϖ * a.diff) * s.1), a.fst * s.2)
        refine Prod.ext (Prod.ext (by simp) (by ring)) rfl }

private def congruenceSplitExtRes {R : Type*} [CommRing R] (ϖ μ : R) :
    @LinearMap (CongruenceSplitRing R ϖ) (CongruenceSplitRing R ϖ) _ _
      (RingHom.id _) ((R × R) × R) R _ _
      (congruenceSplitExtProdModule ϖ μ) (congruenceSplitQuotModule ϖ) := by
  let _ := congruenceSplitExtProdModule ϖ μ
  let _ := congruenceSplitQuotModule ϖ
  exact
    { toFun := fun x ↦ x.1.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma mem_range_adicOrdinaryProjector_iter {R T S : Type*} [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) [Finite (R ⧸ I)] [CommRing T] [Algebra R T]
    [AddCommGroup S] [Module R S] [Module.Finite R S] [IsAdicComplete I S]
    [Module T S] [IsScalarTower R T S] (u : S →ₗ[R] S) (hu : ∀ (t : T) (x : S), t • u x = u (t • x))
    {x : S} (hx : x ∈ adicOrdinaryHeckeSubmodule I u hu) (n : ℕ) :
    ∃ y : S, (u ^ n) y = x := by
  have hx_eq : adicOrdinaryProjector I u x = x :=
    (mem_adicOrdinaryHeckeSubmodule_iff I u hu).1 hx
  have hrec : ∀ k : ℕ, ∀ z : S, adicOrdinaryProjector I u z = z → ∃ y : S, (u ^ k) y = z := by
    intro k
    induction k with
    | zero => intro z _; exact ⟨z, rfl⟩
    | succ k ih =>
      intro z hz
      have hw : adicOrdinaryProjector I u (adicOrdinaryInverse I u z) =
          adicOrdinaryInverse I u z := by
        simpa only [LinearMap.comp_apply] using
          LinearMap.congr_fun (adicOrdinaryProjector_comp_adicOrdinaryInverse I u) z
      rcases ih (adicOrdinaryInverse I u z) hw with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hy]
      have huw := LinearMap.congr_fun (u_comp_adicOrdinaryInverse_eq I u) z
      simp only [LinearMap.comp_apply] at huw
      rw [huw, hz]
  exact hrec n x hx_eq

/-- **Two-variable Iwasawa ordinary Klingen congruence and characteristic-ideal witness**:
Over the Iwasawa algebra `Λ = ℤ_[p]⟦X⟧` with maximal ideal `I = (p, X)` and height-one arithmetic
weight-3 prime `P = (L)` (`L = arithmeticWeightSeries p 3 1 = X - p`), constructs a congruence
splitting algebra `T` acting faithfully on `S_full = Λ × Λ` (`Module.annihilator T S_full = ⊥`)
sitting in `0 → S_full → M_full → Λ → 0`, together with the `U_p`-type operator `u` multiplying
the non-ordinary `Λ`-summand by `p ∈ I`. Applying
`ordinary_klingen_heightOneLength_ge_of_adically_complete` and
`ordinary_klingen_charIdeal_le_of_adically_complete` shows that `S_full^ord` kills the
non-ordinary summand, giving `(m : ℕ∞) ≤ length_{Λ_P}((T_S^ord / I_S^ord)_P)` and
`charIdeal Λ (T_S^ord ⧸ cuspidalEisensteinIdeal π_ord χ) ≤ Ideal.span {L ^ m}` for every `m ≥ 1`. -/
theorem iwasawaOrdinaryKlingen_charIdeal_witness (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    let Λ := PowerSeries ℤ_[p]
    let I := IsLocalRing.maximalIdeal Λ
    let L := HidaFamily.arithmeticWeightSeries p 3 1
    let ϖ := L ^ m
    let T := CongruenceSplitRing Λ ϖ
    let χ : T →ₐ[Λ] Λ := congruenceSplitFstAlgHom ϖ
    let P : Ideal Λ := Ideal.span {L}
    let u_S : (Λ × Λ) →ₗ[Λ] (Λ × Λ) :=
      { toFun := fun s ↦ (s.1, PowerSeries.C (p : ℤ_[p]) * s.2)
        map_add' := fun _ _ ↦ Prod.ext rfl (mul_add _ _ _)
        map_smul' := fun _ _ ↦
          Prod.ext rfl (by simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) }
    let hu_S : ∀ (t : T) (s : Λ × Λ),
        @SMul.smul T (Λ × Λ) (congruenceSplitExtCuspModule ϖ).toSMul t (u_S s) =
          u_S (@SMul.smul T (Λ × Λ) (congruenceSplitExtCuspModule ϖ).toSMul t s) := fun t s ↦ by
      change ((t.fst + ϖ * t.diff) * s.1, t.fst * (PowerSeries.C (p : ℤ_[p]) * s.2)) =
        ((t.fst + ϖ * t.diff) * s.1, PowerSeries.C (p : ℤ_[p]) * (t.fst * s.2))
      exact Prod.ext rfl (mul_left_comm _ _ _)
    let S_ord := @adicOrdinaryHeckeSubmodule Λ _ _ I (finite_iwasawa_quot_maxIdeal p) T (Λ × Λ)
      _ _ _ _ _ (isAdicComplete_prod I)
      (congruenceSplitExtCuspModule ϖ) (congruenceSplitExtCuspTower ϖ) u_S hu_S
    let π_ord := Ideal.Quotient.mkₐ Λ (Module.annihilator T S_ord)
    P.IsPrime ∧ P.height = 1 ∧ ϖ ∈ P ∧
      (@Module.annihilator T (Λ × Λ) _ _ (congruenceSplitExtCuspModule ϖ) = ⊥) ∧
      (∀ x : S_ord, x.1.2 = 0) ∧
      Nontrivial ((T ⧸ Module.annihilator T S_ord) ⧸ cuspidalEisensteinIdeal π_ord χ) ∧
      (∀ [P.IsPrime], (m : ℕ∞) ≤ Module.length (Localization.AtPrime P)
        (LocalizedModule P.primeCompl
          ((T ⧸ Module.annihilator T S_ord) ⧸ cuspidalEisensteinIdeal π_ord χ))) ∧
      TauCeti.Iwasawa.charIdeal Λ
        ((T ⧸ Module.annihilator T S_ord) ⧸ cuspidalEisensteinIdeal π_ord χ) ≤ Ideal.span {ϖ} := by
  intro Λ I L ϖ T χ P u_S hu_S S_ord π_ord
  let μ : Λ := -1
  have hP_prime : P.IsPrime := HidaFamily.isPrime_span_arithmeticWeightSeries_one p 3
  have hL_ne : L ≠ 0 := HidaFamily.arithmeticWeightSeries_ne_zero p 3 1
  have hL_mem_I : L ∈ I := by
    have hL_eq : L = PowerSeries.X - PowerSeries.C (p : ℤ_[p]) := by
      dsimp [L]; rw [HidaFamily.arithmeticWeightSeries_eq p 3 1]; simp
    rw [hL_eq]
    dsimp [I]
    rw [HidaFamily.maximalIdeal_iwasawaPowerSeries p]
    exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  have hL_nonunit : ¬ IsUnit L := (IsLocalRing.mem_maximalIdeal L).1 hL_mem_I
  have hP_ht : P.height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hL_ne) hL_nonunit
  have hϖ_mem_P : ϖ ∈ P :=
    Ideal.pow_le_self (by omega)
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton L)) m)
  have hfaith : @Module.annihilator T (Λ × Λ) _ _ (congruenceSplitExtCuspModule ϖ) = ⊥ := by
    rw [eq_bot_iff]
    intro t ht
    rw [@Module.mem_annihilator T (Λ × Λ) _ _ (congruenceSplitExtCuspModule ϖ)] at ht
    have hfst : t.fst = 0 := by
      have hsnd0 := congrArg Prod.snd (ht (0, 1))
      change t.fst * 1 = 0 at hsnd0
      simpa using hsnd0
    have hsnd : ϖ * t.diff = 0 := by
      have hfst0 := congrArg Prod.fst (ht (1, 0))
      change (t.fst + ϖ * t.diff) * 1 = 0 at hfst0
      simpa [hfst] using hfst0
    exact CongruenceSplitRing.ext hfst ((mul_eq_zero.1 hsnd).resolve_left (pow_ne_zero m hL_ne))
  have hS_ord_snd : ∀ x : S_ord, x.1.2 = 0 := by
    intro x
    refine IsHausdorff.haus (inferInstance : IsHausdorff I Λ) x.1.2 fun n ↦ ?_
    rw [SModEq.sub_mem, sub_zero]
    rcases @mem_range_adicOrdinaryProjector_iter Λ T (Λ × Λ) _ _ I
        (finite_iwasawa_quot_maxIdeal p) _ _ _ _ _ (isAdicComplete_prod I)
        (congruenceSplitExtCuspModule ϖ) (congruenceSplitExtCuspTower ϖ) u_S hu_S x.1 x.2 n with
      ⟨y, hy⟩
    have hu_pow : ∀ k : ℕ, (u_S ^ k) y = (y.1, (PowerSeries.C (p : ℤ_[p])) ^ k * y.2) := by
      intro k
      induction k with
      | zero => exact Prod.ext rfl (by simp)
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]
        exact Prod.ext rfl (by simp [u_S, pow_succ', mul_assoc])
    have hy2 : (PowerSeries.C (p : ℤ_[p])) ^ n * y.2 = x.1.2 := by
      have := congrArg Prod.snd (hy.symm.trans (hu_pow n))
      simpa using this.symm
    rw [← hy2]
    have hCp_mem : PowerSeries.C (p : ℤ_[p]) ∈ I := by
      dsimp [I]
      rw [HidaFamily.maximalIdeal_iwasawaPowerSeries p]
      exact Ideal.subset_span (by simp)
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hCp_mem n)
      (Submodule.mem_top : y.2 ∈ ⊤)
  let u_M : ((Λ × Λ) × Λ) →ₗ[Λ] ((Λ × Λ) × Λ) :=
    { toFun := fun x ↦ (x.1, PowerSeries.C (p : ℤ_[p]) * x.2)
      map_add' := fun _ _ ↦ Prod.ext rfl (mul_add _ _ _)
      map_smul' := fun _ _ ↦
        Prod.ext rfl (by simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) }
  let hu_M : ∀ (t : T) (x : (Λ × Λ) × Λ),
      @SMul.smul T ((Λ × Λ) × Λ) (congruenceSplitExtProdModule ϖ μ).toSMul t (u_M x) =
        u_M (@SMul.smul T ((Λ × Λ) × Λ) (congruenceSplitExtProdModule ϖ μ).toSMul t x) :=
    fun _ _ ↦ Prod.ext rfl (mul_left_comm _ _ _)
  let u_C : Λ →ₗ[Λ] Λ := LinearMap.id
  let hu_C : ∀ (t : T) (x : Λ),
      @SMul.smul T Λ (congruenceSplitQuotModule ϖ).toSMul t (u_C x) =
        u_C (@SMul.smul T Λ (congruenceSplitQuotModule ϖ).toSMul t x) := fun _ _ ↦ rfl
  let ι := congruenceSplitExtIncl ϖ μ
  let res := congruenceSplitExtRes ϖ μ
  have hι_u : @LinearMap.restrictScalars Λ T (Λ × Λ) ((Λ × Λ) × Λ) _ _ _ _ _ _
        (congruenceSplitExtCuspModule ϖ) (congruenceSplitExtProdModule ϖ μ)
        (compatOfTowers Λ (congruenceSplitExtCuspModule ϖ) (congruenceSplitExtProdModule ϖ μ)
          (congruenceSplitExtCuspTower ϖ) (congruenceSplitExtProdTower ϖ μ)) ι ∘ₗ u_S =
      u_M ∘ₗ @LinearMap.restrictScalars Λ T (Λ × Λ) ((Λ × Λ) × Λ) _ _ _ _ _ _
        (congruenceSplitExtCuspModule ϖ) (congruenceSplitExtProdModule ϖ μ)
        (compatOfTowers Λ (congruenceSplitExtCuspModule ϖ) (congruenceSplitExtProdModule ϖ μ)
          (congruenceSplitExtCuspTower ϖ) (congruenceSplitExtProdTower ϖ μ)) ι :=
    LinearMap.ext fun _ ↦ rfl
  have hres_u : @LinearMap.restrictScalars Λ T ((Λ × Λ) × Λ) Λ _ _ _ _ _ _
        (congruenceSplitExtProdModule ϖ μ) (congruenceSplitQuotModule ϖ)
        (compatOfTowers Λ (congruenceSplitExtProdModule ϖ μ) (congruenceSplitQuotModule ϖ)
          (congruenceSplitExtProdTower ϖ μ) (congruenceSplitQuotTower ϖ)) res ∘ₗ u_M =
      u_C ∘ₗ @LinearMap.restrictScalars Λ T ((Λ × Λ) × Λ) Λ _ _ _ _ _ _
        (congruenceSplitExtProdModule ϖ μ) (congruenceSplitQuotModule ϖ)
        (compatOfTowers Λ (congruenceSplitExtProdModule ϖ μ) (congruenceSplitQuotModule ϖ)
          (congruenceSplitExtProdTower ϖ μ) (congruenceSplitQuotTower ϖ)) res :=
    LinearMap.ext fun _ ↦ rfl
  have hι : Function.Injective ι := fun _ _ h ↦
    Prod.ext (congrArg (fun x : (Λ × Λ) × Λ ↦ x.1.2) h) (congrArg (fun x : (Λ × Λ) × Λ ↦ x.2) h)
  have hres : Function.Surjective res := fun x ↦ ⟨((x, 0), 0), rfl⟩
  have hex : Function.Exact ι res := by
    intro x
    constructor
    · intro hx
      change x.1.1 = 0 at hx
      exact ⟨(x.1.2, x.2), Prod.ext (Prod.ext hx.symm rfl) rfl⟩
    · rintro ⟨s, rfl⟩
      rfl
  let E : (Λ × Λ) × Λ := ((ϖ, 1), 0)
  have huE : u_M E = (1 : Λ) • E :=
    Prod.ext (Prod.ext (by simp [u_M, E]) (by simp [u_M, E])) (by simp [u_M, E])
  have hE : ∀ t : T,
      @SMul.smul T ((Λ × Λ) × Λ) (congruenceSplitExtProdModule ϖ μ).toSMul t E = χ t • E := by
    intro t
    refine Prod.ext (Prod.ext rfl ?_) (by change t.fst * 0 = t.fst * 0; rfl)
    change μ * t.diff * ϖ + (t.fst + ϖ * t.diff) * 1 = t.fst * 1
    dsimp [μ]
    ring
  have hresE : res E ∈ Ideal.span {ϖ} • (⊤ : Submodule Λ Λ) := by
    change ϖ ∈ Ideal.span {ϖ} • (⊤ : Submodule Λ Λ)
    simpa only [smul_eq_mul, mul_one] using
      Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton ϖ))
        (Submodule.mem_top : (1 : Λ) ∈ ⊤)
  have hnt_aux : ∃ t : T, (∀ x : S_ord,
      @SMul.smul T (Λ × Λ) (congruenceSplitExtCuspModule ϖ).toSMul t x.1 = 0) ∧
      χ t ≠ 0 := by
    refine ⟨⟨-ϖ, 1⟩, ?_, ?_⟩
    · intro x
      apply Prod.ext
      · change (-ϖ + ϖ * 1) * x.1.1 = 0; ring
      · change (-ϖ) * x.1.2 = 0; rw [hS_ord_snd x, mul_zero]
    · change -ϖ ≠ 0; exact neg_ne_zero.2 (pow_ne_zero m hL_ne)
  have hM_comp : IsAdicComplete I ((Λ × Λ) × Λ) := by
    let _ : IsAdicComplete I (Λ × Λ) := isAdicComplete_prod I
    exact isAdicComplete_prod I
  let a₀_global : ((Λ × Λ) × Λ) →ₗ[Λ] Λ :=
    { toFun := fun x ↦ x.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have ha₀_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {ϖ}) (a₀_global E)) := by
    change IsUnit (Ideal.Quotient.mk (Ideal.span {ϖ}) (1 : Λ))
    rw [map_one]
    exact isUnit_one
  have hcong := @ordinary_klingen_congruence_of_adically_complete Λ T (Λ × Λ) ((Λ × Λ) × Λ) Λ _ _
    I (finite_iwasawa_quot_maxIdeal p) _ _ _ _
    (congruenceSplitExtCuspModule ϖ) (congruenceSplitExtCuspTower ϖ) _ (isAdicComplete_prod I)
    _ _ (congruenceSplitExtProdModule ϖ μ) (congruenceSplitExtProdTower ϖ μ) _ hM_comp
    _ _ (congruenceSplitQuotModule ϖ) (congruenceSplitQuotTower ϖ) _ _
    u_S hu_S u_M hu_M u_C hu_C ι hι_u hι res hres_u hres hex χ
    (Ideal.span {ϖ}) E 1 isUnit_one huE hE hresE a₀_global ha₀_unit
  have hle_P : heckeCongruenceIdeal π_ord χ ≤ P :=
    hcong.2.2.2.1.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hϖ_mem_P))
  have hnt_cong : Nontrivial (Λ ⧸ heckeCongruenceIdeal π_ord χ) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
      hP_prime.ne_top (top_le_iff.mp (htop ▸ hle_P))
  have hnt_quot :
      Nontrivial ((T ⧸ Module.annihilator T S_ord) ⧸ cuspidalEisensteinIdeal π_ord χ) :=
    @Equiv.nontrivial _ _
      (eisensteinQuotientAlgEquiv π_ord Ideal.Quotient.mk_surjective χ).toEquiv hnt_cong
  have hlen : ∀ [P.IsPrime], (m : ℕ∞) ≤ Module.length (Localization.AtPrime P)
      (LocalizedModule P.primeCompl
        ((T ⧸ Module.annihilator T S_ord) ⧸ cuspidalEisensteinIdeal π_ord χ)) := by
    intro hP_inst
    have hlen_ge := @ordinary_klingen_heightOneLength_ge_of_adically_complete
      Λ T (Λ × Λ) ((Λ × Λ) × Λ) Λ _ _ _ _ I (finite_iwasawa_quot_maxIdeal p) _ _ _ _
      (congruenceSplitExtCuspModule ϖ) (congruenceSplitExtCuspTower ϖ) _
      (isAdicComplete_prod I) _ _
      (congruenceSplitExtProdModule ϖ μ) (congruenceSplitExtProdTower ϖ μ) _
      hM_comp _ _
      (congruenceSplitQuotModule ϖ) (congruenceSplitQuotTower ϖ) _ _
      u_S hu_S u_M hu_M u_C hu_C ι hι_u hι res hres_u hres hex χ ϖ E 1 isUnit_one huE hE hresE
      P hP_inst hP_ht
      { toFun := fun x ↦ algebraMap Λ (Localization.AtPrime P) x.1.2
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp [Algebra.smul_def] }
      (by simp [E])
    have hm_le_ord : (m : ℕ∞) ≤ TauCeti.Iwasawa.heightOneOrder P ϖ := by
      rw [TauCeti.Iwasawa.le_heightOneOrder_iff]
      change algebraMap Λ (Localization.AtPrime P) (L ^ m) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ m
      rw [map_pow]
      refine Ideal.pow_mem_pow ?_ m
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton L))
    exact hm_le_ord.trans hlen_ge
  have hchar := @ordinary_klingen_charIdeal_le_of_adically_complete
    Λ T (Λ × Λ) ((Λ × Λ) × Λ) Λ _ _ _ _ I (finite_iwasawa_quot_maxIdeal p) _ _ _ _
    (congruenceSplitExtCuspModule ϖ) (congruenceSplitExtCuspTower ϖ) _
    (isAdicComplete_prod I) _ _
    (congruenceSplitExtProdModule ϖ μ) (congruenceSplitExtProdTower ϖ μ) _
    hM_comp _ _
    (congruenceSplitQuotModule ϖ) (congruenceSplitQuotTower ϖ) _ _
    u_S hu_S u_M hu_M u_C hu_C ι hι_u hι res hres_u hres hex χ ϖ (pow_ne_zero m hL_ne)
    E 1 isUnit_one huE hE hresE
    ⟨hnt_aux.choose, fun x ↦ Subtype.ext (hnt_aux.choose_spec.1 x), hnt_aux.choose_spec.2⟩
    fun 𝔭 _ _ ↦ ⟨
      { toFun := fun x ↦ algebraMap Λ (Localization.AtPrime 𝔭.asIdeal) x.1.2
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp [Algebra.smul_def] },
      by simp [E]⟩
  exact ⟨hP_prime, hP_ht, hϖ_mem_P, hfaith, hS_ord_snd, hnt_quot, hlen, hchar⟩

end IwasawaOrdinaryCongruence

end HidaOrdinary

end
