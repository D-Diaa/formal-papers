module

/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinGlobal
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic

import all PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.BrauerArtin

import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.Analysis.Meromorphic.Continuation

/-!
# Global Artin Root Numbers, Completed Artin `L`-Functions, and Artin Holomorphy

Under standard Lean axioms, this module constructs completed global Artin `L`-functions, global
Artin root numbers of virtual Galois characters, and the canonical statement and one-dimensional /
conditional corollaries of Artin's holomorphy conjecture:

1. **Completed Artin `L`-functions and global Artin root numbers (`completedArtinL`,
   `artinRootNumber`)**: defined via Brauer monomial induction and canonical ray-class completed
   `L`-functions and Gauss-sum root numbers `rayClassRootNumber`.
2. **Brauer–Tate well-definedness, inductivity, functional equation, and self-dual `±1` sign**:
   independence of Brauer monomial decomposition (`completedArtinL_eq_prod_of_one_lt_re`,
   `artinRootNumber_eq_prod_of_monomialIndHom_eq`), unit modulus `‖W(χ)‖ = 1`, additivity,
   monomial inductivity `W(Ind_H^G ψ) = W(ψ̃)`, conjugation symmetry `conj W(χ) = W(conj ∘ χ)`,
   global meromorphic functional equation `Λ(s, χ) = W(χ) Λ(1 - s, conj ∘ χ)` on all of `ℂ`, and
   real-valued character sign `W(χ) ∈ {+1, -1}`.
3. **Artin's Holomorphy Conjecture (`ArtinHolomorphyConjecture`)**: canonical `Prop` predicate for
   nontrivial irreducible complex Galois characters, unconditional proof in degree `1` over
   arbitrary (possibly non-abelian) finite Galois extensions, and conditional deduction of
   holomorphy on `ℂ \ {1}` for every finite-dimensional representation `X : FDRep ℂ Gal(L/F)`.

## Main declarations

* `NumberTheory.ArtinL.subCharPrim`, `NumberTheory.ArtinL.subCharCompleted`,
  `NumberTheory.ArtinL.completedArtinL`, `NumberTheory.ArtinL.artinRootNumber`.
* `NumberTheory.ArtinL.completedArtinL_eq_toMeromorphicNFOn_of_monomialIndHom_eq`,
  `NumberTheory.ArtinL.artinRootNumber_eq_prod_of_monomialIndHom_eq`,
  `NumberTheory.ArtinL.completedArtinL_functional_equation`,
  `NumberTheory.ArtinL.artinRootNumber_eq_one_or_neg_one_of_conj_eq`.
* `NumberTheory.ArtinL.ArtinHolomorphyConjecture`,
  `NumberTheory.ArtinL.differentiable_artinLFunction_of_degree_one`,
  `NumberTheory.ArtinL.analyticOnNhd_artinLFunction_compl_one_of_artinHolomorphy`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace Set
open scoped BigOperators ComplexConjugate NumberField Topology

namespace NumberTheory.ArtinL

open PaperLib.LSeries TauCeti.LFunctions

/-! ### 1. Completed Artin `L`-Functions and Global Artin Root Numbers -/

section ArtinRootNumbers

variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L] [IsGalois F L]

/-- Primitive ray class character attached to `(H ≤ Gal(L/F), ψ : H →* ℂˣ)` over `L^H`. -/
def subCharPrim (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ) :
    PrimitiveRayClassCharacter (IntermediateField.fixedField H) :=
  TauCeti.ClassFieldTheory.primitiveArtinCharacter (IntermediateField.fixedField H)
    (subCharField F L H ψ) (subCharDescend F L H ψ)

/-- Completed Hecke `L`-function `Λ(s, ψ̃)` attached to `(H ≤ Gal(L/F), ψ : H →* ℂˣ)`. -/
def subCharCompleted (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ) : ℂ → ℂ :=
  (rayClassLFunctionData (subCharPrim F L H ψ)).completed

private theorem subCharPrim_inv (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ) :
    subCharPrim F L H ψ⁻¹ = (subCharPrim F L H ψ)⁻¹ := by
  let K_H := IntermediateField.fixedField H
  let _ : IsScalarTower F K_H L := K_H.isScalarTower_mid'
  have hker : (subCharLift F L H ψ⁻¹).ker = (subCharLift F L H ψ).ker := by
    ext τ
    simp only [MonoidHom.mem_ker, subCharLift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MonoidHom.inv_apply, inv_eq_one]
  have hEq : subCharField F L H ψ = subCharField F L H ψ⁻¹ :=
    congrArg IntermediateField.fixedField hker.symm
  let f : subCharField F L H ψ →ₐ[K_H] subCharField F L H ψ⁻¹ :=
    IntermediateField.inclusion (le_of_eq hEq)
  apply PrimitiveRayClassCharacter.eq_of_ofRayClassCharacter_eq
  let _ : IsAbelianGalois K_H (subCharField F L H ψ) := instIsAbelianGaloisSubCharField F L H ψ
  let _ : IsAbelianGalois K_H (subCharField F L H ψ⁻¹) :=
    instIsAbelianGaloisSubCharField F L H ψ⁻¹
  have hL : TauCeti.GlobalNumberFields.HeckeCharacter.ofRayClassCharacter
        (subCharPrim F L H ψ⁻¹).conductor (subCharPrim F L H ψ⁻¹).character =
      TauCeti.ClassFieldTheory.artinHeckeCharacter K_H (subCharField F L H ψ⁻¹)
        (subCharDescend F L H ψ⁻¹) :=
    TauCeti.ClassFieldTheory.ofRayClassCharacter_character_primitiveArtinCharacter _ _ _
  have hR : TauCeti.GlobalNumberFields.HeckeCharacter.ofRayClassCharacter
        (subCharPrim F L H ψ).conductor (subCharPrim F L H ψ).character =
      TauCeti.ClassFieldTheory.artinHeckeCharacter K_H (subCharField F L H ψ)
        (subCharDescend F L H ψ) :=
    TauCeti.ClassFieldTheory.ofRayClassCharacter_character_primitiveArtinCharacter _ _ _
  have hinv_gen (p : PrimitiveRayClassCharacter K_H) :
      TauCeti.GlobalNumberFields.HeckeCharacter.ofRayClassCharacter
        p⁻¹.conductor p⁻¹.character =
      (TauCeti.GlobalNumberFields.HeckeCharacter.ofRayClassCharacter
        p.conductor p.character)⁻¹ := by
    rcases p with ⟨𝔣, χ, hχ⟩
    exact map_inv (TauCeti.GlobalNumberFields.HeckeCharacter.ofRayClassCharacter 𝔣) χ
  rw [hL, hinv_gen, hR, ← map_inv]
  ext c
  rw [TauCeti.ClassFieldTheory.artinHeckeCharacter_apply,
    TauCeti.ClassFieldTheory.artinHeckeCharacter_apply]
  change (subCharDescend F L H ψ⁻¹
      (TauCeti.ClassFieldTheory.ideleClassArtinMap K_H (subCharField F L H ψ⁻¹) c) : ℂ) =
    ((subCharDescend F L H ψ
      (TauCeti.ClassFieldTheory.ideleClassArtinMap K_H (subCharField F L H ψ) c) : ℂˣ)⁻¹ : ℂˣ)
  rw [← TauCeti.ClassFieldTheory.restrictNormalHom_ideleClassArtinMap
    K_H (subCharField F L H ψ⁻¹) f c]
  set σ := TauCeti.ClassFieldTheory.ideleClassArtinMap K_H (subCharField F L H ψ⁻¹) c
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective L σ
  rw [← hτ]
  have hfτ : f.restrictNormalHom (AlgEquiv.restrictNormalHom (subCharField F L H ψ⁻¹) τ) =
      AlgEquiv.restrictNormalHom (subCharField F L H ψ) τ := by
    ext ⟨x, hx⟩
    have h1 := congrArg Subtype.val (f.restrictNormalHom_commutes
      (AlgEquiv.restrictNormalHom (subCharField F L H ψ⁻¹) τ) ⟨x, hx⟩)
    have h3 : (((AlgEquiv.restrictNormalHom (subCharField F L H ψ⁻¹) τ)
        (f ⟨x, hx⟩)) : L) = τ x :=
      AlgEquiv.restrictNormalHom_apply (subCharField F L H ψ⁻¹) τ (f ⟨x, hx⟩)
    have h4 : (((AlgEquiv.restrictNormalHom (subCharField F L H ψ) τ) ⟨x, hx⟩) : L) = τ x :=
      AlgEquiv.restrictNormalHom_apply (subCharField F L H ψ) τ ⟨x, hx⟩
    exact h1.trans (h3.trans h4.symm)
  rw [hfτ, subCharDescend_restrictNormalHom, subCharDescend_restrictNormalHom]
  simp [subCharLift]

private theorem meromorphic_subCharCompleted (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ) :
    Meromorphic (subCharCompleted F L H ψ) :=
  (rayClassLFunctionData_hasMeromorphicContinuation (subCharPrim F L H ψ)).meromorphic

private theorem analyticAt_subCharCompleted (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) : AnalyticAt ℂ (subCharCompleted F L H ψ) s := by
  refine (rayClassLFunctionData_hasMeromorphicContinuation (subCharPrim F L H ψ)).analyticAt s ?_
  by_cases h1 : subCharPrim F L H ψ = 1 <;> simp [h1, Ne.symm hs0, Ne.symm hs1]

private theorem subCharCompleted_eq_of_one_lt_re (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ)
    {s : ℂ} (hs : 1 < s.re) :
    subCharCompleted F L H ψ s =
      (((rayClassLFunctionData (subCharPrim F L H ψ)).conductor : ℕ) : ℂ) ^ (s / 2) *
        (rayClassLFunctionData (subCharPrim F L H ψ)).gammaFactor s * subCharL F L H ψ s := by
  let χ₀ := subCharPrim F L H ψ
  let _ : IsAbelianGalois (IntermediateField.fixedField H) (subCharField F L H ψ) :=
    instIsAbelianGaloisSubCharField F L H ψ
  have hD := rayClassLFunctionData_hasDirichletAgreement χ₀
  have hM := rayClassLFunctionData_hasMeromorphicContinuation χ₀
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hp : (rayClassLFunctionData χ₀).polarOrder s = 0 := by
    by_cases h1 : χ₀ = 1 <;> simp [h1, Ne.symm hs0, Ne.symm hs1]
  have hγ := rayClassLFunctionData_gammaFactor_ne_zero χ₀ (zero_lt_one.trans hs)
  have hl : lFunction (rayClassLFunctionData χ₀) s = subCharL F L H ψ s := by
    rw [rayClassLFunctionData_lFunction_eq_heckeLFunctionC]
    exact congrFun (abelianHeckeL_def (IntermediateField.fixedField H)
      (subCharField F L H ψ) (subCharDescend F L H ψ)).symm s
  rw [subCharCompleted, hD.completed_eq s hs,
    ← PaperLib.LSeries.HasDirichletAgreement.lFunction_eq_LSeries hD hM hs hp hγ, hl]

private theorem subCharL_ne_zero_of_one_lt_re (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ)
    {s : ℂ} (hs : 1 < s.re) : subCharL F L H ψ s ≠ 0 := by
  have hS := (exp_tsum_artinLocalLog_ind F L H ψ hs).2
  rw [← hS]; exact Complex.exp_ne_zero _

private theorem subCharCompleted_ne_zero_of_one_lt_re (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ)
    {s : ℂ} (hs : 1 < s.re) : subCharCompleted F L H ψ s ≠ 0 := by
  rw [subCharCompleted_eq_of_one_lt_re F L H ψ hs]
  have hN : (((rayClassLFunctionData (subCharPrim F L H ψ)).conductor : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (rayClassLFunctionData (subCharPrim F L H ψ)).conductor.2.ne'
  exact mul_ne_zero
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hN))
      (rayClassLFunctionData_gammaFactor_ne_zero _ (zero_lt_one.trans hs)))
    (subCharL_ne_zero_of_one_lt_re F L H ψ hs)

private theorem subCharCompleted_functional_equation_conj (H : Subgroup Gal(L/F))
    (ψ : H →* ℂˣ) (s : ℂ) :
    subCharCompleted F L H ψ s =
      rayClassRootNumber (subCharPrim F L H ψ) *
        conj (subCharCompleted F L H ψ (1 - conj s)) := by
  have hfe := (rayClassFEPair (subCharPrim F L H ψ)).functional_equation (1 - s)
  rw [rayClassFEPair_k, Complex.ofReal_one, sub_sub_cancel, rayClassFEPair_ε,
    rayClassFEPair_symm_Λ, map_sub, map_one, smul_eq_mul] at hfe
  simpa only [subCharCompleted, rayClassLFunctionData_completed] using hfe

/-- Brauer product `∏ p ∈ c.support, Λ(s, ψ̃_p) ^ c(p)`. -/
def completedProd (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) (s : ℂ) : ℂ :=
  ∏ p ∈ c.support, (subCharCompleted F L p.1 p.2 s) ^ (c p)

/-- Brauer root-number product `∏ p ∈ c.support, W(ψ̃_p) ^ c(p)`. -/
private def rootNumberProd (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) : ℂ :=
  ∏ p ∈ c.support, (rayClassRootNumber (subCharPrim F L p.1 p.2)) ^ (c p)

private theorem meromorphic_completedProd (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) :
    Meromorphic (completedProd F L c) := fun z ↦ by
  classical
  change MeromorphicAt (fun w ↦ ∏ p ∈ c.support, (subCharCompleted F L p.1 p.2 w) ^ (c p)) z
  induction c.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact ((meromorphic_subCharCompleted F L a.1 a.2 z).zpow (c a)).mul ih

private theorem analyticAt_completedProd_of_one_lt_re
    (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (completedProd F L c) s ∧ completedProd F L c s ≠ 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hana : AnalyticAt ℂ (completedProd F L c) s := by
    change AnalyticAt ℂ (fun w ↦ ∏ p ∈ c.support, (subCharCompleted F L p.1 p.2 w) ^ (c p)) s
    exact Finset.analyticAt_fun_prod c.support fun p _ ↦
      (analyticAt_subCharCompleted F L p.1 p.2 hs0 hs1).zpow
        (subCharCompleted_ne_zero_of_one_lt_re F L p.1 p.2 hs)
  refine ⟨hana, Finset.prod_ne_zero_iff.mpr fun p _ ↦
    zpow_ne_zero _ (subCharCompleted_ne_zero_of_one_lt_re F L p.1 p.2 hs)⟩

private theorem completedProd_functional_equation_conj
    (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) (s : ℂ) :
    completedProd F L c s =
      rootNumberProd F L c * conj (completedProd F L c (1 - conj s)) := by
  simp only [completedProd, rootNumberProd, map_prod, map_zpow₀, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by
    rw [subCharCompleted_functional_equation_conj F L p.1 p.2 s, mul_zpow]

private theorem norm_rootNumberProd (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) :
    ‖rootNumberProd F L c‖ = 1 := by
  rw [rootNumberProd, norm_prod]
  exact Finset.prod_eq_one fun p _ ↦ by rw [norm_zpow, norm_rayClassRootNumber, one_zpow]

private theorem analyticAt_completedProd_of_re_lt_zero
    (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) {s : ℂ} (hs : s.re < 0) :
    AnalyticAt ℂ (completedProd F L c) s ∧ completedProd F L c s ≠ 0 := by
  have hs' : 1 < (1 - conj s).re := by simp; linarith
  obtain ⟨hana', hne'⟩ := analyticAt_completedProd_of_one_lt_re F L c hs'
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ completedProd F L c (1 - z)) (conj s) :=
    hana'.comp (analyticAt_const.sub analyticAt_id)
  have h2 : AnalyticAt ℂ (conj ∘ (fun z : ℂ ↦ completedProd F L c (1 - z)) ∘ conj) s :=
    TauCeti.analyticAt_conj_conj_iff.mpr h1
  have heq : completedProd F L c =
      fun z ↦ rootNumberProd F L c *
        (conj ∘ (fun w : ℂ ↦ completedProd F L c (1 - w)) ∘ conj) z :=
    funext (completedProd_functional_equation_conj F L c)
  have hw_ne : rootNumberProd F L c ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_rootNumberProd]; exact one_ne_zero)
  rw [heq]
  exact ⟨analyticAt_const.mul h2, mul_ne_zero hw_ne (by simpa using hne')⟩

private def invSubCharPair :
    (Σ H : Subgroup Gal(L/F), H →* ℂˣ) ≃ (Σ H : Subgroup Gal(L/F), H →* ℂˣ) where
  toFun p := ⟨p.1, p.2⁻¹⟩
  invFun p := ⟨p.1, p.2⁻¹⟩
  left_inv p := by obtain ⟨H, ψ⟩ := p; exact Sigma.ext rfl (heq_of_eq (inv_inv ψ))
  right_inv p := by obtain ⟨H, ψ⟩ := p; exact Sigma.ext rfl (heq_of_eq (inv_inv ψ))

omit [IsGalois F L] in
private theorem conj_indClassFun_linear (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ) (g : Gal(L/F)) :
    conj (H.indClassFun (fun h ↦ (ψ h : ℂ)) g) = H.indClassFun (fun h ↦ (ψ⁻¹ h : ℂ)) g := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (Gal(L/F) ⧸ H) := Fintype.ofFinite _
  simp only [Subgroup.indClassFun_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : (Quotient.out q)⁻¹ * g * Quotient.out q ∈ H
  · rw [dite_eq_left hq, dite_eq_left hq]
    set u : ℂˣ := ψ ⟨_, hq⟩
    have hnorm : ‖(u : ℂ)‖ = 1 := norm_monoidHom_units_eq_one ψ ⟨_, hq⟩
    have hmul : (u : ℂ) * conj (u : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
    exact mul_left_cancel₀ u.ne_zero (hmul.trans (Units.mul_inv u).symm)
  · rw [dite_eq_right hq, dite_eq_right hq, map_zero]

omit [IsGalois F L] in
private theorem monomialIndHom_embDomain_invSubCharPair
    (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) :
    monomialIndHom Gal(L/F) (c.embDomain (invSubCharPair F L).toEmbedding) =
      starRingEnd ℂ ∘ monomialIndHom Gal(L/F) c := by
  ext g; simp only [Function.comp_apply]
  rw [monomialIndHom_apply, monomialIndHom_apply, map_sum]
  change (c.embDomain (invSubCharPair F L).toEmbedding).sum
      (fun p n ↦ (n : ℂ) * p.1.indClassFun (fun h ↦ (p.2 h : ℂ)) g) =
    ∑ p ∈ c.support, conj ((c p : ℂ) * p.1.indClassFun (fun h ↦ (p.2 h : ℂ)) g)
  rw [Finsupp.sum_embDomain]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_mul, map_intCast, conj_indClassFun_linear]
  rfl

omit [IsGalois F L] in
private theorem monomialIndHom_mem_virtualCharacters'
    (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) :
    monomialIndHom Gal(L/F) c ∈ TauCeti.virtualCharacters ℂ Gal(L/F) := by
  rw [show monomialIndHom Gal(L/F) c =
      ∑ p ∈ c.support, (c p) • p.1.indClassFun (fun h ↦ (p.2 h : ℂ)) from by
        ext g; simp [monomialIndHom_apply, zsmul_eq_mul]]
  exact AddSubgroup.sum_mem _ fun p _ ↦
    AddSubgroup.zsmul_mem _ (indClassFun_linear_mem_virtualCharacters p.1 p.2) _

/-- **Key kernel lemma (Brauer–Tate analytic trick)**: if `monomialIndHom Gal(L/F) c = 0`, then
`completedProd F L c s = 1` on `{1 < s.re}` and `rootNumberProd F L c = 1`. -/
private theorem completedProd_and_rootNumberProd_eq_one_of_monomialIndHom_eq_zero
    {c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ} (hc : monomialIndHom Gal(L/F) c = 0) :
    (∀ s : ℂ, 1 < s.re → completedProd F L c s = 1) ∧ rootNumberProd F L c = 1 := by
  let uExp (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) : ℕ :=
    nrRealPlaces (IntermediateField.fixedField p.1) -
      (subCharPrim F L p.1 p.2).conductor.infinitePart.card +
      nrComplexPlaces (IntermediateField.fixedField p.1)
  let vExp (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) : ℕ :=
    (subCharPrim F L p.1 p.2).conductor.infinitePart.card +
      nrComplexPlaces (IntermediateField.fixedField p.1)
  have huv (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) :
      (uExp p : ℤ) + (vExp p : ℤ) =
        (Module.finrank ℚ F : ℤ) * (p.1.index : ℤ) := by
    classical
    let K_H := IntermediateField.fixedField p.1
    let _ : IsScalarTower ℚ F K_H :=
      IsScalarTower.of_algebraMap_eq (fun q ↦ (map_ratCast (algebraMap F K_H) q).symm)
    let _ : IsScalarTower F K_H L := K_H.isScalarTower_mid'
    have hle : (subCharPrim F L p.1 p.2).conductor.infinitePart.card ≤ nrRealPlaces K_H := by
      have h1 : (subCharPrim F L p.1 p.2).conductor.infinitePart.card ≤
          Fintype.card {w : InfinitePlace K_H // w.IsReal} := Finset.card_le_univ _
      simpa [nrRealPlaces, Nat.card_eq_fintype_card] using h1
    have hsum_nat : uExp p + vExp p = Module.finrank ℚ K_H := by
      have hrk := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K_H
      dsimp only [uExp, vExp]
      change nrRealPlaces K_H - (subCharPrim F L p.1 p.2).conductor.infinitePart.card +
          nrComplexPlaces K_H +
          ((subCharPrim F L p.1 p.2).conductor.infinitePart.card + nrComplexPlaces K_H) =
        Module.finrank ℚ K_H
      omega
    have hidx : Module.finrank F K_H = p.1.index := by
      have hmul := Module.finrank_mul_finrank F K_H L
      have hgal := IsGalois.card_aut_eq_finrank F L
      have htop : Module.finrank K_H L = Nat.card p.1 := by
        rw [← IsGalois.card_aut_eq_finrank K_H L]
        exact Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv p.1).symm.toEquiv
      have hlag := Subgroup.index_mul_card p.1
      have hprod : Module.finrank F K_H * Nat.card p.1 = p.1.index * Nat.card p.1 := by
        calc Module.finrank F K_H * Nat.card p.1
            = Module.finrank F K_H * Module.finrank K_H L := by rw [htop]
          _ = Module.finrank F L := hmul
          _ = Nat.card Gal(L/F) := hgal.symm
          _ = p.1.index * Nat.card p.1 := hlag.symm
      exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := p.1)) hprod
    have htot : Module.finrank ℚ K_H = Module.finrank ℚ F * p.1.index := by
      rw [← Module.finrank_mul_finrank ℚ F K_H, hidx]
    exact_mod_cast hsum_nat.trans htot
  set a : ℤ := ∑ p ∈ c.support, c p * (uExp p : ℤ)
  set b : ℤ := ∑ p ∈ c.support, c p * (vExp p : ℤ)
  have hab : a + b = 0 := by
    have hc1 : (monomialIndHom Gal(L/F) c 1).re = 0 := by rw [hc]; simp
    have hind1 (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) :
        (p.1.indClassFun (fun h ↦ (p.2 h : ℂ)) 1).re = (p.1.index : ℝ) := by
      classical
      let _ : Fintype (Gal(L/F) ⧸ p.1) := Fintype.ofFinite _
      have hmem (q : Gal(L/F) ⧸ p.1) : (Quotient.out q)⁻¹ * 1 * Quotient.out q ∈ p.1 := by
        rw [mul_one, inv_mul_cancel]; exact p.1.one_mem
      have hterm (q : Gal(L/F) ⧸ p.1) :
          (if h : (Quotient.out q)⁻¹ * 1 * Quotient.out q ∈ p.1 then
            (p.2 ⟨(Quotient.out q)⁻¹ * 1 * Quotient.out q, h⟩ : ℂ) else 0) = 1 := by
        rw [dite_eq_left (hmem q)]
        have h1 : (⟨(Quotient.out q)⁻¹ * 1 * Quotient.out q, hmem q⟩ : p.1) = 1 :=
          Subtype.ext (by simp)
        rw [h1, map_one, Units.val_one]
      rw [Subgroup.indClassFun_apply]
      simp_rw [hterm]
      simp [Subgroup.index, Nat.card_eq_fintype_card]
    have hidx_sum : ∑ p ∈ c.support, c p * (p.1.index : ℤ) = 0 := by
      rw [monomialIndHom_apply] at hc1
      simp only [Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        zero_mul, sub_zero, hind1] at hc1
      exact_mod_cast hc1
    calc a + b = ∑ p ∈ c.support, c p * ((uExp p : ℤ) + (vExp p : ℤ)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_add _ _ _).symm
      _ = ∑ p ∈ c.support, (Module.finrank ℚ F : ℤ) * (c p * (p.1.index : ℤ)) :=
          Finset.sum_congr rfl fun p _ ↦ by rw [huv p]; ring
      _ = (Module.finrank ℚ F : ℤ) * ∑ p ∈ c.support, c p * (p.1.index : ℤ) :=
          (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hidx_sum, mul_zero]
  have hb_eq : b = -a := eq_neg_of_add_eq_zero_right hab
  set A : ℝ := ∏ p ∈ c.support,
    ((rayClassLFunctionData (subCharPrim F L p.1 p.2)).conductor : ℝ) ^ (c p)
  have hA_pos : 0 < A := Finset.prod_pos fun p _ ↦
    zpow_pos (Nat.cast_pos.mpr (rayClassLFunctionData (subCharPrim F L p.1 p.2)).conductor.2) _
  let G : ℂ → ℂ := fun z ↦ (A : ℂ) ^ (z / 2) * (Gammaℝ z) ^ a * (Gammaℝ (z + 1)) ^ (-a)
  have hFG_half {s : ℂ} (hs : 1 < s.re) : completedProd F L c s = G s := by
    have hL1 : ∏ p ∈ c.support, (subCharL F L p.1 p.2 s) ^ (c p) = 1 := by
      rw [(prod_subCharL_zpow_eq_exp_tsum_artinLocalLog F L c hs).2, hc]
      simp
    have hcond_prod : ∏ p ∈ c.support,
        ((((rayClassLFunctionData (subCharPrim F L p.1 p.2)).conductor : ℕ) : ℂ) ^ (s / 2)) ^
          (c p) = (A : ℂ) ^ (s / 2) := by
      have hrpos (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) :
          (0 : ℝ) < ((rayClassLFunctionData (subCharPrim F L p.1 p.2)).conductor : ℝ) :=
        Nat.cast_pos.mpr (rayClassLFunctionData (subCharPrim F L p.1 p.2)).conductor.2
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hA_pos.ne'),
        ← Complex.ofReal_log hA_pos.le, Real.log_prod (fun p _ ↦ (zpow_pos (hrpos p) _).ne')]
      simp_rw [Real.log_zpow]
      rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hp_ne : (((rayClassLFunctionData (subCharPrim F L p.1 p.2)).conductor : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (rayClassLFunctionData (subCharPrim F L p.1 p.2)).conductor.2.ne'
      have hnat_real :
          (((rayClassLFunctionData (subCharPrim F L p.1 p.2)).conductor : ℕ) : ℂ) =
            (((rayClassLFunctionData (subCharPrim F L p.1 p.2)).conductor : ℝ) : ℂ) := by
        simp only [Complex.ofReal_natCast]
      rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.exp_int_mul, hnat_real,
        ← Complex.ofReal_log (hrpos p).le]
      congr 1; push_cast; ring
    have hγ_ne0 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs)
    have hγ1_ne0 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have zpow_finsetSum {w : ℂ} (hw : w ≠ 0) (f : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) → ℤ) :
        ∏ p ∈ c.support, w ^ f p = w ^ (∑ p ∈ c.support, f p) := by
      classical
      induction c.support using Finset.induction_on with
      | empty => simp
      | insert x t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add₀ hw, ih]
    have hγ_prod : ∏ p ∈ c.support,
        ((rayClassLFunctionData (subCharPrim F L p.1 p.2)).gammaFactor s) ^ (c p) =
        (Gammaℝ s) ^ a * (Gammaℝ (s + 1)) ^ (-a) := by
      have hfac (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) :
          (rayClassLFunctionData (subCharPrim F L p.1 p.2)).gammaFactor s =
            (Gammaℝ s) ^ uExp p * (Gammaℝ (s + 1)) ^ vExp p := by
        rw [rayClassLFunctionData_gammaFactor, ← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_pow]
        dsimp only [uExp, vExp]; rw [pow_add, pow_add]; ring
      simp_rw [hfac, mul_zpow, Finset.prod_mul_distrib, ← zpow_natCast, ← zpow_mul,
        mul_comm _ (c _)]
      rw [zpow_finsetSum hγ_ne0, zpow_finsetSum hγ1_ne0, ← hb_eq]
    calc completedProd F L c s
        = ∏ p ∈ c.support,
            ((((rayClassLFunctionData (subCharPrim F L p.1 p.2)).conductor : ℕ) : ℂ) ^ (s / 2) *
              (rayClassLFunctionData (subCharPrim F L p.1 p.2)).gammaFactor s *
              subCharL F L p.1 p.2 s) ^ (c p) :=
            Finset.prod_congr rfl fun p _ ↦ by rw [subCharCompleted_eq_of_one_lt_re F L p.1 p.2 hs]
      _ = (∏ p ∈ c.support,
            ((((rayClassLFunctionData (subCharPrim F L p.1 p.2)).conductor : ℕ) : ℂ) ^
              (s / 2)) ^ (c p)) *
          (∏ p ∈ c.support,
            ((rayClassLFunctionData (subCharPrim F L p.1 p.2)).gammaFactor s) ^ (c p)) *
          (∏ p ∈ c.support, (subCharL F L p.1 p.2 s) ^ (c p)) := by
            simp_rw [mul_zpow, Finset.prod_mul_distrib]
      _ = G s := by
          rw [hcond_prod, hγ_prod, hL1, mul_one]
          exact (mul_assoc _ _ _).symm
  have hM_G : Meromorphic G := fun z ↦ by
    have hA_ana : AnalyticAt ℂ (fun w : ℂ ↦ (A : ℂ) ^ (w / 2)) z :=
      (Differentiable.const_cpow (differentiable_id.div_const 2)
        (Or.inl (Complex.ofReal_ne_zero.mpr hA_pos.ne'))).analyticAt z
    have hγ_mer (w : ℂ) : MeromorphicAt Gammaℝ w := by
      have h : MeromorphicAt (fun x : ℂ ↦ (Gammaℝ x)⁻¹)⁻¹ w :=
        (Complex.differentiable_Gammaℝ_inv.analyticAt w).meromorphicAt.inv
      convert h using 1; ext x; simp
    have hγ1_mer : MeromorphicAt (fun w : ℂ ↦ Gammaℝ (w + 1)) z := by
      have h : MeromorphicAt (fun w : ℂ ↦ (Gammaℝ (w + 1))⁻¹)⁻¹ z :=
        ((Complex.differentiable_Gammaℝ_inv.comp
          (differentiable_id.add (differentiable_const 1))).analyticAt z).meromorphicAt.inv
      convert h using 1; ext x; simp
    exact (hA_ana.meromorphicAt.mul ((hγ_mer z).zpow a)).mul (hγ1_mer.zpow (-a))
  have hev2 : completedProd F L c =ᶠ[𝓝[≠] (2 : ℂ)] G := by
    filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re))] with z hz using hFG_half hz
  have hev_all (z : ℂ) : completedProd F L c =ᶠ[𝓝[≠] z] G :=
    (meromorphic_completedProd F L c).meromorphicOn.eventuallyEq_of_isPreconnected
      hM_G.meromorphicOn isPreconnected_univ (Set.mem_univ 2) (Set.mem_univ z) hev2
  have ha0 : a = 0 := by
    obtain ⟨hF_ana, hF_ne⟩ := analyticAt_completedProd_of_re_lt_zero F L c
      (s := -2) (by norm_num)
    have hF_tend : Tendsto (completedProd F L c) (𝓝[≠] (-2)) (𝓝 (completedProd F L c (-2))) :=
      hF_ana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hres_neg2 : Tendsto (fun z : ℂ ↦ (z + 2) * Gammaℝ z) (𝓝[≠] (-2))
        (𝓝 (-(2 * Real.pi : ℂ))) := by
      have hcomp : Tendsto (fun z : ℂ ↦ z + 2) (𝓝[≠] (-2)) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by
            have hc2 : ContinuousAt (fun z : ℂ ↦ z + 2) (-2) := by fun_prop
            have ht := hc2.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(-2 : ℂ)} : Set ℂ)ᶜ))
            rwa [show (-2 : ℂ) + 2 = 0 by ring] at ht,
           eventually_mem_nhdsWithin.mono fun z hz h0 ↦
             (Set.mem_compl_singleton_iff.mp hz) (by
               change z + 2 = 0 at h0; exact eq_neg_of_add_eq_zero_left h0)⟩
      have h1 : Tendsto (fun z : ℂ ↦ ((z + 2) * Gammaℝ (z + 2)) * (2 * Real.pi / z))
          (𝓝[≠] (-2)) (𝓝 (2 * (2 * Real.pi / (-2 : ℂ)))) :=
        (Complex.Gammaℝ_residue_zero.comp hcomp).mul
          ((continuousAt_const.div continuousAt_id (by norm_num)).tendsto.mono_left
            nhdsWithin_le_nhds)
      have hev : (fun z : ℂ ↦ ((z + 2) * Gammaℝ (z + 2)) * (2 * Real.pi / z)) =ᶠ[𝓝[≠] (-2)]
          fun z : ℂ ↦ (z + 2) * Gammaℝ z := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds
          (by norm_num : (-2 : ℂ) ≠ 0))] with z hz
        have hz0 : z ≠ 0 := hz
        rw [Complex.Gammaℝ_add_two hz0]
        field_simp [hz0, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      exact (h1.congr' hev).trans_eq (congrArg 𝓝 (by ring))
    have hγ_neg1_ne : Gammaℝ (-1) ≠ 0 := by
      rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]; rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp only [Complex.neg_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
        Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at hre
      have hn_int : (-1 : ℝ) = -((2 * n : ℕ) : ℝ) := by simpa [Nat.cast_mul] using hre
      have : (2 * n : ℕ) = 1 := by exact_mod_cast neg_inj.mp hn_int.symm
      omega
    have hγ_neg1_tend : Tendsto (fun z : ℂ ↦ Gammaℝ (z + 1)) (𝓝[≠] (-2)) (𝓝 (Gammaℝ (-1))) := by
      have hinv : ContinuousAt (fun z : ℂ ↦ (Gammaℝ (z + 1))⁻¹) (-2) :=
        (Complex.differentiable_Gammaℝ_inv.continuous.comp
          (continuous_id.add continuous_const)).continuousAt
      have hne1 : (Gammaℝ ((-2 : ℂ) + 1))⁻¹ ≠ 0 := by norm_num; exact hγ_neg1_ne
      have h : Tendsto (fun z : ℂ ↦ (Gammaℝ (z + 1))⁻¹⁻¹) (𝓝[≠] (-2))
          (𝓝 ((Gammaℝ ((-2 : ℂ) + 1))⁻¹⁻¹)) :=
        (hinv.inv₀ hne1).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [inv_inv, show (-2 : ℂ) + 1 = -1 by ring] using h
    have hA_tend : Tendsto (fun z : ℂ ↦ (A : ℂ) ^ (z / 2)) (𝓝[≠] (-2))
        (𝓝 ((A : ℂ) ^ ((-2 : ℂ) / 2))) :=
      (Differentiable.const_cpow (differentiable_id.div_const 2)
        (Or.inl (Complex.ofReal_ne_zero.mpr
          hA_pos.ne'))).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    set L₀ : ℂ := (A : ℂ) ^ ((-2 : ℂ) / 2) * (-(2 * Real.pi : ℂ)) ^ a * (Gammaℝ (-1)) ^ (-a)
    have hL₀_ne : L₀ ≠ 0 := mul_ne_zero
      (mul_ne_zero
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hA_pos.ne')))
        (zpow_ne_zero _ (neg_ne_zero.mpr
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))))
      (zpow_ne_zero _ hγ_neg1_ne)
    have hG_scaled : Tendsto (fun z : ℂ ↦ (z + 2) ^ a * G z) (𝓝[≠] (-2)) (𝓝 L₀) := by
      have ht : Tendsto (fun z : ℂ ↦ (A : ℂ) ^ (z / 2) * ((z + 2) * Gammaℝ z) ^ a *
          (Gammaℝ (z + 1)) ^ (-a)) (𝓝[≠] (-2)) (𝓝 L₀) :=
        (hA_tend.mul (hres_neg2.zpow₀ a (Or.inl (neg_ne_zero.mpr
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))))).mul
          (hγ_neg1_tend.zpow₀ (-a) (Or.inl hγ_neg1_ne))
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z _
      dsimp only [G]; rw [mul_zpow]; ring
    have hF_scaled : Tendsto (fun z : ℂ ↦ (z + 2) ^ a * completedProd F L c z)
        (𝓝[≠] (-2)) (𝓝 L₀) :=
      hG_scaled.congr' ((hev_all (-2)).symm.mono fun z hz ↦ by rw [hz])
    rcases lt_trichotomy a 0 with hneg | ha_eq | hpos
    · lift -a to ℕ using (by omega) with k hk
      have hk_pos : k ≠ 0 := by omega
      have h0_pow : Tendsto (fun z : ℂ ↦ (z + 2) ^ k) (𝓝[≠] (-2)) (𝓝 0) := by
        have hc_pow : ContinuousAt (fun z : ℂ ↦ (z + 2) ^ k) (-2) := by fun_prop
        simpa [zero_pow hk_pos] using hc_pow.tendsto.mono_left nhdsWithin_le_nhds
      have hprod0 : Tendsto (fun z : ℂ ↦ completedProd F L c z) (𝓝[≠] (-2)) (𝓝 0) := by
        have hm := (h0_pow.mul hF_scaled).congr' (eventually_mem_nhdsWithin.mono fun z hz ↦ by
          have hz2 : z + 2 ≠ 0 := fun h ↦
            (Set.mem_compl_singleton_iff.mp hz) (eq_neg_of_add_eq_zero_left h)
          rw [← zpow_natCast, ← mul_assoc, ← zpow_add₀ hz2, hk, neg_add_cancel, zpow_zero,
            one_mul])
        simpa [zero_mul] using hm
      exact (hF_ne (tendsto_nhds_unique hF_tend hprod0)).elim
    · exact ha_eq
    · lift a to ℕ using hpos.le with k hk
      have hk_pos : k ≠ 0 := by omega
      have h0_pow : Tendsto (fun z : ℂ ↦ (z + 2) ^ k) (𝓝[≠] (-2)) (𝓝 0) := by
        have hc_pow : ContinuousAt (fun z : ℂ ↦ (z + 2) ^ k) (-2) := by fun_prop
        simpa [zero_pow hk_pos] using hc_pow.tendsto.mono_left nhdsWithin_le_nhds
      have hprod0 : Tendsto (fun z : ℂ ↦ (z + 2) ^ (k : ℤ) * completedProd F L c z)
          (𝓝[≠] (-2)) (𝓝 0) := by
        simpa [← zpow_natCast] using h0_pow.mul hF_tend
      have hF_scaled' : Tendsto (fun z : ℂ ↦ (z + 2) ^ (k : ℤ) * completedProd F L c z)
          (𝓝[≠] (-2)) (𝓝 L₀) := hk ▸ hF_scaled
      exact (hL₀_ne (tendsto_nhds_unique hF_scaled' hprod0)).elim
  have hG_simp (z : ℂ) : G z = (A : ℂ) ^ (z / 2) := by simp [G, ha0]
  obtain ⟨hF_ana1, _⟩ := analyticAt_completedProd_of_re_lt_zero F L c (s := -1) (by norm_num)
  have hF_neg1 : completedProd F L c (-1) = (A : ℂ) ^ ((-1 : ℂ) / 2) := by
    have hG_eq : G = fun z : ℂ ↦ (A : ℂ) ^ (z / 2) := funext hG_simp
    have hGt : Tendsto G (𝓝[≠] (-1)) (𝓝 ((A : ℂ) ^ ((-1 : ℂ) / 2))) := by
      rw [hG_eq]
      exact (Differentiable.const_cpow (differentiable_id.div_const 2)
        (Or.inl (Complex.ofReal_ne_zero.mpr
          hA_pos.ne'))).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hF_ana1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hGt.congr' (hev_all (-1)).symm)
  have hF_2 : completedProd F L c 2 = (A : ℂ) := by
    rw [hFG_half (by norm_num : (1 : ℝ) < (2 : ℂ).re), hG_simp, div_self two_ne_zero,
      Complex.cpow_one]
  have hfe_neg1 := completedProd_functional_equation_conj F L c (-1)
  rw [map_neg, map_one, show (1 : ℂ) - (-1) = 2 by ring, hF_neg1, hF_2,
    Complex.conj_ofReal] at hfe_neg1
  have hnorm_eq : A ^ ((-1 : ℝ) / 2) = A := by
    have hn := congrArg Norm.norm hfe_neg1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hA_pos, norm_mul, norm_rootNumberProd, one_mul,
      Complex.norm_of_nonneg hA_pos.le] at hn
    simpa using hn
  have hA1 : A = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 1 < A ^ ((-1 : ℝ) / 2) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hA_pos hlt
        (by norm_num)
      linarith
    · have : A ^ ((-1 : ℝ) / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hgt (by norm_num)
      linarith
  have hW1 : rootNumberProd F L c = 1 := by simpa [hA1] using hfe_neg1.symm
  exact ⟨fun s hs ↦ by rw [hFG_half hs, hG_simp, hA1, Complex.ofReal_one, Complex.one_cpow], hW1⟩

private theorem completedProd_add (c₁ c₂ : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    completedProd F L (c₁ + c₂) s = completedProd F L c₁ s * completedProd F L c₂ s := by
  change (c₁ + c₂).prod (fun p n ↦ (subCharCompleted F L p.1 p.2 s) ^ n) =
    c₁.prod (fun p n ↦ (subCharCompleted F L p.1 p.2 s) ^ n) *
      c₂.prod (fun p n ↦ (subCharCompleted F L p.1 p.2 s) ^ n)
  exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _)
    (fun p a b ↦ zpow_add₀ (subCharCompleted_ne_zero_of_one_lt_re F L p.1 p.2 hs) a b)

private theorem rootNumberProd_add (c₁ c₂ : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ) :
    rootNumberProd F L (c₁ + c₂) = rootNumberProd F L c₁ * rootNumberProd F L c₂ := by
  change (c₁ + c₂).prod (fun p n ↦ (rayClassRootNumber (subCharPrim F L p.1 p.2)) ^ n) =
    c₁.prod (fun p n ↦ (rayClassRootNumber (subCharPrim F L p.1 p.2)) ^ n) *
      c₂.prod (fun p n ↦ (rayClassRootNumber (subCharPrim F L p.1 p.2)) ^ n)
  exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _)
    (fun p a b ↦ zpow_add₀ (rayClassRootNumber_ne_zero (subCharPrim F L p.1 p.2)) a b)

/-- **Completed global Artin `L`-function** `Λ_Artin(F, L, χ, s)` in meromorphic normal form. -/
def completedArtinL (χ : Gal(L/F) → ℂ) (s : ℂ) : ℂ := by
  classical
  exact if hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F) then
    let c := (mem_range_monomialIndHom_of_mem_virtualCharacters hχ).choose
    toMeromorphicNFOn (completedProd F L c) Set.univ s
  else 1

/-- **Global Artin root number** `W_Artin(F, L, χ) ∈ ℂ` of a virtual character `χ`. -/
def artinRootNumber (χ : Gal(L/F) → ℂ) : ℂ := by
  classical
  exact if hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F) then
    rootNumberProd F L (mem_range_monomialIndHom_of_mem_virtualCharacters hχ).choose
  else 1

theorem completedArtinL_meromorphicNFOn (χ : Gal(L/F) → ℂ) :
    MeromorphicNFOn (completedArtinL F L χ) Set.univ := by
  classical
  by_cases hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)
  · rw [show completedArtinL F L χ =
        toMeromorphicNFOn (completedProd F L
          (mem_range_monomialIndHom_of_mem_virtualCharacters hχ).choose) Set.univ from by
      ext s; simp [completedArtinL, hχ]]
    exact meromorphicNFOn_toMeromorphicNFOn _ Set.univ
  · rw [show completedArtinL F L χ = fun _ ↦ 1 from by ext s; simp [completedArtinL, hχ]]
    exact (analyticOnNhd_const (v := (1 : ℂ))).meromorphicNFOn

/-- **Well-definedness of `completedArtinL`**: independent of Brauer monomial decomposition. -/
theorem completedArtinL_eq_toMeromorphicNFOn_of_monomialIndHom_eq {χ : Gal(L/F) → ℂ}
    {c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ} (hc : monomialIndHom Gal(L/F) c = χ) :
    completedArtinL F L χ = toMeromorphicNFOn (completedProd F L c) Set.univ := by
  classical
  have hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F) :=
    hc ▸ monomialIndHom_mem_virtualCharacters' F L c
  set c₀ := (mem_range_monomialIndHom_of_mem_virtualCharacters hχ).choose
  have hc₀ : monomialIndHom Gal(L/F) c₀ = χ :=
    (mem_range_monomialIndHom_of_mem_virtualCharacters hχ).choose_spec
  have hdiff : monomialIndHom Gal(L/F) (c - c₀) = 0 := by rw [map_sub, hc, hc₀, sub_self]
  have h1 := (completedProd_and_rootNumberProd_eq_one_of_monomialIndHom_eq_zero F L hdiff).1
  rw [show completedArtinL F L χ = toMeromorphicNFOn (completedProd F L c₀) Set.univ from by
    ext s; simp [completedArtinL, hχ, c₀]]
  refine TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane (σ := 1)
    (meromorphicNFOn_toMeromorphicNFOn _ Set.univ)
    (meromorphicNFOn_toMeromorphicNFOn _ Set.univ) fun z hz ↦ ?_
  have hz' : 1 < z.re := hz
  rw [TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_completedProd F L c₀)
      (analyticAt_completedProd_of_one_lt_re F L c₀ hz').1,
    TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_completedProd F L c)
      (analyticAt_completedProd_of_one_lt_re F L c hz').1]
  have hmul := completedProd_add F L (c - c₀) c₀ hz'
  rw [sub_add_cancel, h1 z hz', one_mul] at hmul
  exact hmul.symm

/-- Pointwise evaluation of `completedArtinL` on `{1 < s.re}` for any Brauer decomposition `c`. -/
theorem completedArtinL_eq_prod_of_one_lt_re {χ : Gal(L/F) → ℂ}
    {c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ} (hc : monomialIndHom Gal(L/F) c = χ)
    {s : ℂ} (hs : 1 < s.re) :
    completedArtinL F L χ s =
      ∏ p ∈ c.support, (subCharCompleted F L p.1 p.2 s) ^ (c p) := by
  rw [completedArtinL_eq_toMeromorphicNFOn_of_monomialIndHom_eq F L hc,
    TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_completedProd F L c)
      (analyticAt_completedProd_of_one_lt_re F L c hs).1]
  rfl

/-- **Well-definedness of `artinRootNumber`**: independent of Brauer monomial decomposition. -/
theorem artinRootNumber_eq_prod_of_monomialIndHom_eq {χ : Gal(L/F) → ℂ}
    {c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ} (hc : monomialIndHom Gal(L/F) c = χ) :
    artinRootNumber F L χ =
      ∏ p ∈ c.support, (rayClassRootNumber (subCharPrim F L p.1 p.2)) ^ (c p) := by
  classical
  have hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F) :=
    hc ▸ monomialIndHom_mem_virtualCharacters' F L c
  set c₀ := (mem_range_monomialIndHom_of_mem_virtualCharacters hχ).choose
  have hc₀ : monomialIndHom Gal(L/F) c₀ = χ :=
    (mem_range_monomialIndHom_of_mem_virtualCharacters hχ).choose_spec
  have hdiff : monomialIndHom Gal(L/F) (c - c₀) = 0 := by rw [map_sub, hc, hc₀, sub_self]
  have h1 := (completedProd_and_rootNumberProd_eq_one_of_monomialIndHom_eq_zero F L hdiff).2
  have hmul := rootNumberProd_add F L (c - c₀) c₀
  rw [sub_add_cancel, h1, one_mul] at hmul
  simpa [artinRootNumber, hχ, c₀, rootNumberProd] using hmul.symm

/-- Every global Artin root number has unit complex modulus `‖W_Artin(F, L, χ)‖ = 1`. -/
@[simp, grind =]
theorem norm_artinRootNumber (χ : Gal(L/F) → ℂ) : ‖artinRootNumber F L χ‖ = 1 := by
  classical
  by_cases hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)
  · simpa [artinRootNumber, hχ] using
      norm_rootNumberProd F L (mem_range_monomialIndHom_of_mem_virtualCharacters hχ).choose
  · simp [artinRootNumber, hχ]

theorem artinRootNumber_ne_zero (χ : Gal(L/F) → ℂ) : artinRootNumber F L χ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_artinRootNumber]; exact one_ne_zero)

/-- Additivity `W_Artin(F, L, χ₁ + χ₂) = W_Artin(F, L, χ₁) * W_Artin(F, L, χ₂)`. -/
theorem artinRootNumber_add {χ₁ χ₂ : Gal(L/F) → ℂ}
    (hχ₁ : χ₁ ∈ TauCeti.virtualCharacters ℂ Gal(L/F))
    (hχ₂ : χ₂ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)) :
    artinRootNumber F L (χ₁ + χ₂) = artinRootNumber F L χ₁ * artinRootNumber F L χ₂ := by
  obtain ⟨c₁, rfl⟩ := mem_range_monomialIndHom_of_mem_virtualCharacters hχ₁
  obtain ⟨c₂, rfl⟩ := mem_range_monomialIndHom_of_mem_virtualCharacters hχ₂
  rw [← map_add, artinRootNumber_eq_prod_of_monomialIndHom_eq F L rfl,
    artinRootNumber_eq_prod_of_monomialIndHom_eq F L rfl,
    artinRootNumber_eq_prod_of_monomialIndHom_eq F L rfl]
  exact rootNumberProd_add F L c₁ c₂

/-- **Inductivity of global Artin root numbers**: `W_Artin(F, L, Ind_H^G ψ) = W(ψ̃)`. -/
theorem artinRootNumber_ind (H : Subgroup Gal(L/F)) (ψ : H →* ℂˣ) :
    artinRootNumber F L (H.indClassFun (fun h ↦ (ψ h : ℂ))) =
      rayClassRootNumber (subCharPrim F L H ψ) := by
  let c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ := Finsupp.single ⟨H, ψ⟩ 1
  rw [artinRootNumber_eq_prod_of_monomialIndHom_eq F L (c := c) (monomialIndHom_single _ H ψ)]
  simp [c]

/-- Conjugation and inversion symmetry:
`conj (W_Artin(F, L, χ)) = W_Artin(F, L, conj ∘ χ) = (W_Artin(F, L, χ))⁻¹`. -/
theorem conj_artinRootNumber {χ : Gal(L/F) → ℂ}
    (hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)) :
    conj (artinRootNumber F L χ) = artinRootNumber F L (starRingEnd ℂ ∘ χ) ∧
    artinRootNumber F L (starRingEnd ℂ ∘ χ) = (artinRootNumber F L χ)⁻¹ := by
  obtain ⟨c, rfl⟩ := mem_range_monomialIndHom_of_mem_virtualCharacters hχ
  have h1 : conj (artinRootNumber F L (monomialIndHom Gal(L/F) c)) =
      artinRootNumber F L (starRingEnd ℂ ∘ monomialIndHom Gal(L/F) c) := by
    rw [← monomialIndHom_embDomain_invSubCharPair F L c,
      artinRootNumber_eq_prod_of_monomialIndHom_eq F L rfl,
      artinRootNumber_eq_prod_of_monomialIndHom_eq F L rfl, map_prod]
    change ∏ p ∈ c.support, conj ((rayClassRootNumber (subCharPrim F L p.1 p.2)) ^ (c p)) =
      (c.embDomain (invSubCharPair F L).toEmbedding).prod
        (fun p n ↦ (rayClassRootNumber (subCharPrim F L p.1 p.2)) ^ n)
    rw [Finsupp.prod_embDomain]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [map_zpow₀, conj_rayClassRootNumber, ← subCharPrim_inv]
    rfl
  refine ⟨h1, ?_⟩
  rw [← h1]
  have hmul : artinRootNumber F L (monomialIndHom Gal(L/F) c) *
      conj (artinRootNumber F L (monomialIndHom Gal(L/F) c)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_artinRootNumber, one_pow,
      Complex.ofReal_one]
  exact mul_left_cancel₀ (artinRootNumber_ne_zero F L _)
    (hmul.trans (mul_inv_cancel₀ (artinRootNumber_ne_zero F L _)).symm)

private theorem meromorphicNFOn_conj_conj {g : ℂ → ℂ} (hg : MeromorphicNFOn g Set.univ) :
    MeromorphicNFOn (fun z : ℂ ↦ conj (g (conj z))) Set.univ := fun s _ ↦ by
  have hs := hg (Set.mem_univ (conj s))
  rw [meromorphicNFAt_iff_analyticAt_or] at hs ⊢
  rcases hs with ha | ⟨hm, ho, hz⟩
  · exact Or.inl (TauCeti.analyticAt_conj_conj_iff.mpr ha)
  · refine Or.inr ⟨TauCeti.meromorphicAt_conj_conj_iff.mpr hm, ?_, by simp [hz]⟩
    change meromorphicOrderAt (conj ∘ g ∘ conj) s < 0
    rwa [TauCeti.meromorphicOrderAt_conj_conj]

private theorem meromorphicNFOn_const_mul_comp_one_sub {g : ℂ → ℂ} {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    (hg : MeromorphicNFOn g Set.univ) :
    MeromorphicNFOn (fun z : ℂ ↦ w₀ * g (1 - z)) Set.univ := fun s _ ↦ by
  rcases hg (Set.mem_univ (1 - s)) with h0 | ⟨n, h, hha, hhne, hev⟩
  · refine Or.inl ?_
    change (fun z : ℂ ↦ w₀ * g (1 - z)) =ᶠ[𝓝 s] 0
    filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually h0] with z hz
    change g (1 - z) = 0 at hz
    change w₀ * g (1 - z) = 0
    rw [hz, mul_zero]
  · refine Or.inr ⟨n, fun z ↦ w₀ * (-1 : ℂ) ^ n * h (1 - z),
      analyticAt_const.mul (hha.comp (analyticAt_const.sub analyticAt_id)),
      mul_ne_zero (mul_ne_zero hw₀ (zpow_ne_zero n (by norm_num))) hhne, ?_⟩
    filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually hev] with z hz
    change g (1 - z) = ((1 - z) - (1 - s)) ^ n • h (1 - z) at hz
    change w₀ * g (1 - z) = (z - s) ^ n • (w₀ * (-1 : ℂ) ^ n * h (1 - z))
    rw [hz, smul_eq_mul, smul_eq_mul, show (1 - z) - (1 - s) = (-1 : ℂ) * (z - s) by ring,
      mul_zpow]
    ring

/-- **Schwarz reflection for `completedArtinL`**:
`Λ_Artin(F, L, conj ∘ χ, s) = conj (Λ_Artin(F, L, χ, conj s))` for all `s : ℂ`. -/
theorem completedArtinL_conj {χ : Gal(L/F) → ℂ}
    (hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)) (s : ℂ) :
    completedArtinL F L (starRingEnd ℂ ∘ χ) s = conj (completedArtinL F L χ (conj s)) := by
  obtain ⟨c, rfl⟩ := mem_range_monomialIndHom_of_mem_virtualCharacters hχ
  let c' := c.embDomain (invSubCharPair F L).toEmbedding
  have hc' := monomialIndHom_embDomain_invSubCharPair F L c
  refine congrFun (TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane (σ := 1)
    (completedArtinL_meromorphicNFOn F L _)
    (meromorphicNFOn_conj_conj (completedArtinL_meromorphicNFOn F L _)) fun z hz ↦ ?_) s
  have hz' : 1 < z.re := hz
  have hcz : 1 < (conj z).re := by simpa using hz'
  rw [completedArtinL_eq_toMeromorphicNFOn_of_monomialIndHom_eq F L hc',
    completedArtinL_eq_toMeromorphicNFOn_of_monomialIndHom_eq F L rfl,
    TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_completedProd F L c')
      (analyticAt_completedProd_of_one_lt_re F L c' hz').1,
    TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_completedProd F L c)
      (analyticAt_completedProd_of_one_lt_re F L c hcz).1]
  have hsub (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) :
      subCharCompleted F L p.1 p.2⁻¹ z = conj (subCharCompleted F L p.1 p.2 (conj z)) := by
    rw [subCharCompleted_eq_of_one_lt_re F L p.1 p.2⁻¹ hz',
      subCharCompleted_eq_of_one_lt_re F L p.1 p.2 hcz, map_mul, map_mul]
    have hcond : (((rayClassLFunctionData (subCharPrim F L p.1 p.2⁻¹)).conductor : ℕ) : ℂ) ^
        (z / 2) = conj ((((rayClassLFunctionData (subCharPrim F L p.1 p.2)).conductor : ℕ) : ℂ) ^
          (conj z / 2)) := by
      rw [rayClassLFunctionData_conductor, rayClassLFunctionData_conductor, subCharPrim_inv,
        PrimitiveRayClassCharacter.conductor_inv]
      have hp := TauCeti.ofReal_cpow_conj
        (Nat.cast_nonneg ((NumberField.discr (IntermediateField.fixedField p.1)).natAbs *
          Ideal.absNorm (subCharPrim F L p.1 p.2).conductor.finitePart)) (conj z / 2)
      simpa only [Complex.ofReal_natCast, map_div₀, map_ofNat, Complex.conj_conj] using hp
    have hgam : (rayClassLFunctionData (subCharPrim F L p.1 p.2⁻¹)).gammaFactor z =
        conj ((rayClassLFunctionData (subCharPrim F L p.1 p.2)).gammaFactor (conj z)) := by
      rw [rayClassLFunctionData_gammaFactor, rayClassLFunctionData_gammaFactor, subCharPrim_inv,
        PrimitiveRayClassCharacter.conductor_inv]
      simp [map_mul, map_pow, ← Complex.Gammaℝ_conj, ← Complex.Gammaℂ_conj]
    have hl : subCharL F L p.1 p.2⁻¹ z = conj (subCharL F L p.1 p.2 (conj z)) := by
      rw [← (exp_tsum_artinLocalLog_ind F L p.1 p.2⁻¹ hz').2,
        ← (exp_tsum_artinLocalLog_ind F L p.1 p.2 hcz).2, ← Complex.exp_conj]
      congr 1
      rw [Complex.conj_tsum]
      congr 1; ext 𝔭
      rw [artinLocalLog_def, artinLocalLog_def, Complex.conj_tsum]
      refine tsum_congr fun m ↦ ?_
      have hq := (TauCeti.ofReal_cpow_conj (Nat.cast_nonneg (Ideal.absNorm 𝔭.asIdeal))
        (-conj z)).symm
      rw [Complex.ofReal_natCast, map_neg, Complex.conj_conj] at hq
      have hfrob : conj (artinFrobAvgPow F L (p.1.indClassFun (fun h ↦ (p.2 h : ℂ))) 𝔭 (m + 1)) =
          artinFrobAvgPow F L (p.1.indClassFun (fun h ↦ (p.2⁻¹ h : ℂ))) 𝔭 (m + 1) := by
        classical
        obtain ⟨Q_id, hQ_le, hQ_prime, hQ_under⟩ :=
          Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) 𝔭.asIdeal ⊥ (by simp)
        have : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
        have : Q_id.LiesOver 𝔭.asIdeal := ⟨hQ_under.symm⟩
        have : Q_id.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q_id 𝔭.asIdeal
        let Q : HeightOneSpectrum (𝓞 L) :=
          ⟨Q_id, hQ_prime, Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q_id⟩
        have : Q.asIdeal.LiesOver 𝔭.asIdeal := ‹_›
        obtain ⟨φ_Q, hφ_Q⟩ := NumberField.exists_isArithFrobAt F Q.asIdeal Q.ne_bot
        let _ : Fintype (Q.asIdeal.inertia Gal(L/F)) := Fintype.ofFinite _
        have hcf₁ := TauCeti.virtualCharacters_le_classFunction
          (indClassFun_linear_mem_virtualCharacters p.1 p.2)
        have hcf₂ := TauCeti.virtualCharacters_le_classFunction
          (indClassFun_linear_mem_virtualCharacters p.1 p.2⁻¹)
        rw [artinFrobAvgPow_eq_of_isArithFrobAt F L hcf₁ Q hφ_Q (m + 1),
          artinFrobAvgPow_eq_of_isArithFrobAt F L hcf₂ Q hφ_Q (m + 1)]
        simp only [map_mul, map_inv₀, map_natCast, map_sum, conj_indClassFun_linear]
      rw [map_mul, map_div₀, hfrob, map_pow, ← hq]; simp
    rw [hcond, hgam, hl]
  change c'.prod (fun p n ↦ (subCharCompleted F L p.1 p.2 z) ^ n) =
    conj (∏ p ∈ c.support, (subCharCompleted F L p.1 p.2 (conj z)) ^ (c p))
  rw [Finsupp.prod_embDomain, map_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [map_zpow₀]
  exact congrArg (· ^ c p) (hsub p)

/-- **Global Artin functional equation** on all of `ℂ` (in meromorphic normal form, and pointwise
on `1 < s.re` and `s.re < 0`):
`Λ_Artin(F, L, χ, s) = W_Artin(F, L, χ) · Λ_Artin(F, L, conj ∘ χ, 1 - s)`. -/
theorem completedArtinL_functional_equation {χ : Gal(L/F) → ℂ}
    (hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)) (s : ℂ) :
    completedArtinL F L χ s =
      artinRootNumber F L χ * completedArtinL F L (starRingEnd ℂ ∘ χ) (1 - s) := by
  obtain ⟨c, hc⟩ := mem_range_monomialIndHom_of_mem_virtualCharacters hχ
  refine congrFun (TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane (σ := 1)
    (completedArtinL_meromorphicNFOn F L χ)
    (meromorphicNFOn_const_mul_comp_one_sub (artinRootNumber_ne_zero F L χ)
      (completedArtinL_meromorphicNFOn F L (starRingEnd ℂ ∘ χ))) fun z hz ↦ ?_) s
  have hz' : 1 < z.re := hz
  have h1z : (1 - conj z).re < 0 := by simp; linarith
  change completedArtinL F L χ z =
    artinRootNumber F L χ * completedArtinL F L (starRingEnd ℂ ∘ χ) (1 - z)
  rw [completedArtinL_conj F L hχ (1 - z), map_sub, map_one,
    completedArtinL_eq_toMeromorphicNFOn_of_monomialIndHom_eq F L hc,
    artinRootNumber_eq_prod_of_monomialIndHom_eq F L hc,
    TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_completedProd F L c)
      (analyticAt_completedProd_of_one_lt_re F L c hz').1,
    TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_completedProd F L c)
      (analyticAt_completedProd_of_re_lt_zero F L c h1z).1]
  exact completedProd_functional_equation_conj F L c z

/-- **Self-dual Artin root number sign theorem**: if `χ = conj ∘ χ` is a real-valued virtual
character, then `artinRootNumber F L χ ∈ {+1, -1}`. -/
theorem artinRootNumber_eq_one_or_neg_one_of_conj_eq {χ : Gal(L/F) → ℂ}
    (hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F)) (hreal : starRingEnd ℂ ∘ χ = χ) :
    artinRootNumber F L χ = 1 ∨ artinRootNumber F L χ = -1 := by
  have hinv := (conj_artinRootNumber F L hχ).2
  rw [hreal] at hinv
  refine sq_eq_one_iff.mp ?_
  calc (artinRootNumber F L χ) ^ 2
      = artinRootNumber F L χ * artinRootNumber F L χ := sq _
    _ = artinRootNumber F L χ * (artinRootNumber F L χ)⁻¹ := by
        conv_lhs => rhs; rw [hinv]
    _ = 1 := mul_inv_cancel₀ (artinRootNumber_ne_zero F L χ)

end ArtinRootNumbers

/-! ### 2. Artin's Holomorphy Conjecture and One-Dimensional / Conditional Corollaries -/

section ArtinHolomorphy

/-- **Artin's Holomorphy Conjecture** (E. Artin, *Math. Ann.* **89** (1923), 147–156;
*Abh. Math. Sem. Univ. Hamburg* **8** (1930), 292–306): for every finite Galois extension `L / F`
of number fields and every nontrivial irreducible complex character `χ` of `Gal(L/F)`,
`artinLFunction F L χ` extends to an entire holomorphic function on `ℂ`. -/
def ArtinHolomorphyConjecture : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (χ : Gal(L/F) → ℂ),
    χ ∈ TauCeti.irreducibleCharacters ℂ Gal(L/F) → χ ≠ (fun _ ↦ 1) →
      Differentiable ℂ (artinLFunction F L χ)

theorem artinHolomorphyConjecture_def :
    ArtinHolomorphyConjecture ↔
      ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
        [IsGalois F L] (χ : Gal(L/F) → ℂ),
        χ ∈ TauCeti.irreducibleCharacters ℂ Gal(L/F) → χ ≠ (fun _ ↦ 1) →
          Differentiable ℂ (artinLFunction F L χ) := Iff.rfl

/-- **Unconditional one-dimensional case of Artin's conjecture** (Hecke): for any finite Galois
extension `L / F` (abelian or non-abelian) and any nontrivial degree-`1` irreducible character
`χ` of `Gal(L/F)` (`χ 1 = 1`), `artinLFunction F L χ` is entire on `ℂ`. -/
theorem differentiable_artinLFunction_of_degree_one (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] {χ : Gal(L/F) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ Gal(L/F)) (hdeg : χ 1 = 1)
    (hne : χ ≠ (fun _ ↦ 1)) : Differentiable ℂ (artinLFunction F L χ) := by
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_of_mem_irreducibleCharacters_deg_one hχ hdeg
  have hχ_eq : χ = fun g ↦ (ψ g : ℂ) := funext hψ
  rw [hχ_eq]
  let ψ_top : (⊤ : Subgroup Gal(L/F)) →* ℂˣ := ψ.comp (⊤ : Subgroup Gal(L/F)).subtype
  have hind : (⊤ : Subgroup Gal(L/F)).indClassFun (fun h ↦ (ψ_top h : ℂ)) =
      fun g ↦ (ψ g : ℂ) := by
    classical
    let _ : Fintype (Gal(L/F) ⧸ (⊤ : Subgroup Gal(L/F))) := Fintype.ofFinite _
    let _ : Unique (Gal(L/F) ⧸ (⊤ : Subgroup Gal(L/F))) := ⟨⟨1⟩, fun x ↦ by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
    ext g
    simp only [Subgroup.indClassFun_apply, Subgroup.mem_top, ↓reduceDIte, ψ_top,
      MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul, map_inv]
    rw [Fintype.sum_unique]
    have hcomm : (ψ (Quotient.out (default : Gal(L/F) ⧸ (⊤ : Subgroup Gal(L/F)))))⁻¹ * ψ g *
        ψ (Quotient.out (default : Gal(L/F) ⧸ (⊤ : Subgroup Gal(L/F)))) = ψ g := by
      rw [mul_right_comm, inv_mul_cancel, one_mul]
    exact congrArg Units.val hcomm
  have hL_eq : (fun s ↦ artinLFunction F L (fun g ↦ (ψ g : ℂ)) s) =
      heckeLFunctionC (subCharPrim F L ⊤ ψ_top).character := by
    funext s
    rw [← hind, artinLFunction_ind F L ⊤ ψ_top s]
    exact congrFun (abelianHeckeL_def _ _ _) s
  have hchar_ne : (subCharPrim F L ⊤ ψ_top).character ≠ 1 := by
    let _ : IsAbelianGalois (IntermediateField.fixedField (⊤ : Subgroup Gal(L/F)))
        (subCharField F L ⊤ ψ_top) := instIsAbelianGaloisSubCharField F L ⊤ ψ_top
    rw [subCharPrim]
    exact (TauCeti.ClassFieldTheory.character_primitiveArtinCharacter_eq_one_iff
        _ _).not.mpr <| by
      rw [subCharDescend_eq_one_iff]
      intro hψ1; apply hne; rw [hχ_eq]; ext g
      have hg := DFunLike.congr_fun hψ1 ⟨g, Subgroup.mem_top g⟩
      simpa [ψ_top] using congrArg Units.val hg
  change Differentiable ℂ (fun s ↦ artinLFunction F L (fun g ↦ (ψ g : ℂ)) s)
  rw [hL_eq]
  exact differentiable_heckeLFunctionC hchar_ne

/-- **Conditional Artin holomorphy for arbitrary finite-dimensional Galois representations**:
assuming `ArtinHolomorphyConjecture`, `artinLFunction F L X.character` is analytic on `ℂ \ {1}`
for every `X : FDRep ℂ Gal(L/F)`. -/
theorem analyticOnNhd_artinLFunction_compl_one_of_artinHolomorphy
    (hArtin : ArtinHolomorphyConjecture) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (X : FDRep ℂ Gal(L/F)) :
    AnalyticOnNhd ℂ (artinLFunction F L X.character) {(1 : ℂ)}ᶜ := by
  let _ : Invertible (Nat.card Gal(L/F) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hadd {χ₁ χ₂ : Gal(L/F) → ℂ}
      (h₁ : χ₁ ∈ TauCeti.virtualCharacters ℂ Gal(L/F))
      (h₂ : χ₂ ∈ TauCeti.virtualCharacters ℂ Gal(L/F))
      (ha₁ : AnalyticOnNhd ℂ (artinLFunction F L χ₁) {(1 : ℂ)}ᶜ)
      (ha₂ : AnalyticOnNhd ℂ (artinLFunction F L χ₂) {(1 : ℂ)}ᶜ) :
      AnalyticOnNhd ℂ (artinLFunction F L (χ₁ + χ₂)) {(1 : ℂ)}ᶜ := fun s hs ↦ by
    have hprod := (ha₁ s hs).mul (ha₂ s hs)
    have hev := (((artinLFunction_meromorphicNFOn F L (χ₁ + χ₂)
        (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      hprod.meromorphicNFAt).mp (artinLFunction_add_eventuallyEq F L h₁ h₂ s))
    exact hprod.congr hev.symm
  have h0_eq : artinLFunction F L 0 = fun _ ↦ 1 := funext fun s ↦ by
    have hm1 : Meromorphic (fun _ : ℂ ↦ (1 : ℂ)) := fun _ ↦ analyticAt_const.meromorphicAt
    rw [artinLFunction_eq_toMeromorphicNFOn_of_monomialIndHom_eq F L (c := 0) (map_zero _)]
    simpa using TauCeti.toMeromorphicNFOn_apply_of_analyticAt hm1 (analyticAt_const (x := s))
  have h0_ana : AnalyticOnNhd ℂ (artinLFunction F L 0) {(1 : ℂ)}ᶜ := by
    rw [h0_eq]; exact analyticOnNhd_const
  have hnsmul {χ : Gal(L/F) → ℂ} (hχ : χ ∈ TauCeti.virtualCharacters ℂ Gal(L/F))
      (ha : AnalyticOnNhd ℂ (artinLFunction F L χ) {(1 : ℂ)}ᶜ) (m : ℕ) :
      AnalyticOnNhd ℂ (artinLFunction F L (m • χ)) {(1 : ℂ)}ᶜ := by
    induction m with
    | zero => simpa [zero_smul] using h0_ana
    | succ k ih =>
      rw [succ_nsmul]
      exact hadd (AddSubgroup.nsmul_mem _ hχ k) hχ ih ha
  let _ : Fintype Gal(L/F) := Fintype.ofFinite Gal(L/F)
  rw [TauCeti.character_eq_sum_nsmul_irreducibleCharacter (G := Gal(L/F)) X]
  classical
  have hsum : ∀ t : Finset (Fin (Nat.card (ConjClasses Gal(L/F)))),
      (∑ i ∈ t, Module.finrank ℂ (Representation.IntertwiningMap X.ρ
        (TauCeti.irreducibleRepresentation (G := Gal(L/F)) ℂ i)) •
          TauCeti.irreducibleCharacter (G := Gal(L/F)) ℂ i) ∈
        TauCeti.virtualCharacters ℂ Gal(L/F) ∧
      AnalyticOnNhd ℂ (artinLFunction F L (∑ i ∈ t,
        Module.finrank ℂ (Representation.IntertwiningMap X.ρ
          (TauCeti.irreducibleRepresentation (G := Gal(L/F)) ℂ i)) •
            TauCeti.irreducibleCharacter (G := Gal(L/F)) ℂ i))
        {(1 : ℂ)}ᶜ := by
    intro t; induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨AddSubgroup.zero_mem _, h0_ana⟩
    | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      have hirr := TauCeti.irreducibleCharacter_mem (G := Gal(L/F)) ℂ i
      have hvirt : TauCeti.irreducibleCharacter (G := Gal(L/F)) ℂ i ∈
          TauCeti.virtualCharacters ℂ Gal(L/F) :=
        TauCeti.virtualCharacters_eq_closure_irreducibleCharacters (k := ℂ) (G := Gal(L/F)) ▸
          AddSubgroup.subset_closure hirr
      have hana_i : AnalyticOnNhd ℂ (artinLFunction F L (TauCeti.irreducibleCharacter ℂ i))
          {(1 : ℂ)}ᶜ := by
        by_cases h1 : TauCeti.irreducibleCharacter (G := Gal(L/F)) ℂ i = fun _ ↦ 1
        · rw [h1]
          have htriv : (fun s ↦ artinLFunction F L (fun _ ↦ 1) s) = dedekindZetaC F := by
            funext s
            have hind1 : (⊤ : Subgroup Gal(L/F)).indClassFun (fun _ ↦ ((1 : ℂˣ) : ℂ)) =
                fun _ ↦ 1 := by
              let _ : Fintype (Gal(L/F) ⧸ (⊤ : Subgroup Gal(L/F))) := Fintype.ofFinite _
              let _ : Unique (Gal(L/F) ⧸ (⊤ : Subgroup Gal(L/F))) := ⟨⟨1⟩, fun x ↦ by
                obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
                exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
              ext g; simp [Subgroup.indClassFun_apply]
            have hind1' : (⊤ : Subgroup Gal(L/F)).indClassFun
                (fun h ↦ ((1 : (⊤ : Subgroup Gal(L/F)) →* ℂˣ) h : ℂ)) = fun _ ↦ 1 := hind1
            rw [← hind1', artinLFunction_ind F L ⊤ 1 s, subCharL_one]
            let eTop : IntermediateField.fixedField (⊤ : Subgroup Gal(L/F)) ≃ₐ[F] F :=
              (IntermediateField.equivOfEq (IsGalois.fixedField_top (F := F) (E := L))).trans
                (IntermediateField.botEquiv F L)
            exact congrFun (dedekindZetaC_eq_of_ringEquiv eTop.toRingEquiv) s
          change AnalyticOnNhd ℂ (fun s ↦ artinLFunction F L (fun _ ↦ 1) s) {(1 : ℂ)}ᶜ
          rw [htriv]
          exact analyticOnNhd_dedekindZetaC_compl_one
        · exact (hArtin F L _ hirr h1).differentiableOn.analyticOnNhd isOpen_compl_singleton
      exact ⟨AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ hvirt _) ih.1,
        hadd (AddSubgroup.nsmul_mem _ hvirt _) ih.1 (hnsmul hvirt hana_i _) ih.2⟩
  exact (hsum Finset.univ).2

end ArtinHolomorphy

end NumberTheory.ArtinL
