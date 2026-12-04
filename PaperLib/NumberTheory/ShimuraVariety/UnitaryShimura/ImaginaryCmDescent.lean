/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KroneckerConductor

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Universe-Polymorphic CM Fixed-Field Descent and Exact Period-Height Realization

Bridges universe-polymorphic finite abelian CM extensions `{K E : Type u}` containing an imaginary
quadratic subfield `K` (`NumberField.discr K < 0`) to `Type 0` Kronecker–Weber Artin reciprocity and
canonical `CmPeriodBasis` covolumes:

1. **CM Quotient Half-Degree and Universe-`0` Fixed-Field Descent**: proves
   `two_mul_cmSubgroupQuotientDegree_eq_card_quotient` and
   `exists_fixedField_typeZero_cm_descent`, descending `IntermediateField.fixedField H_sub` for
   `H_sub ≤ cmInflatedSubgroup ιK` to a `Type 0` abelian CM number field `L₀` with
   `2 * d = Module.finrank ℚ L₀` and `|discr L₀| ∣ |discr E|`.
2. **Quotient Artin Frobenius Compatibility and Exact Normalized Period Height**: proves
   `exists_quotient_artin_hom_of_cm_descent` and `exists_quotient_artin_hom_of_cm_descent`.

## Main declarations

In `namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent`:

* `two_mul_cmSubgroupQuotientDegree_eq_card_quotient`,
  `exists_fixedField_typeZero_cm_descent`.
* `exists_quotient_artin_hom_of_cm_descent`,
  `exists_quotient_artin_hom_of_cm_descent`.
-/

public section

open IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KroneckerConductor
open scoped IntermediateField IsMulCommutative NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent

/-! ### 1. CM Quotient Half-Degree and Universe-`0` Fixed-Field Descent -/

private theorem cmConjAut_mul_self_aux (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    cmConjAut E * cmConjAut E = 1 := by
  let φ : E →+* ℂ := Classical.arbitrary (E →+* ℂ)
  refine AlgEquiv.ext fun x ↦ φ.injective ?_
  change φ (cmConjAut E (cmConjAut E x)) = φ x
  rw [cmConjAut_apply, NumberField.IsCMField.complexEmbedding_complexConj, cmConjAut_apply,
    NumberField.IsCMField.complexEmbedding_complexConj, RingHomCompTriple.comp_apply,
    RingHom.id_apply]

/-- **CM Subgroup Quotient Half-Degree Identity**: when `K` is an imaginary quadratic field
(`NumberField.discr K < 0`) embedded via `ιK : K →ₐ[ℚ] E` into a CM field `E` and
`H_sub ≤ cmInflatedSubgroup ιK`, twice `|Φ_K| / max 1 |H_sub|` equals the quotient cardinality
`Nat.card ((E ≃ₐ[ℚ] E) ⧸ H_sub)`. -/
theorem two_mul_cmSubgroupQuotientDegree_eq_card_quotient.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E]
    (hdiscr : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (hH_sub : H_sub ≤ cmInflatedSubgroup ιK) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    let H_fin := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ H_sub) (Classical.decPred _)
      (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
    let Φ_fin := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
      (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
    2 * (Φ_fin.card / max 1 H_fin.card) = Nat.card ((E ≃ₐ[ℚ] E) ⧸ H_sub) := by
  intro instFT H_fin Φ_fin
  have hcard_filter : ∀ S : Subgroup (E ≃ₐ[ℚ] E),
      (@Finset.filter (E ≃ₐ[ℚ] E) (· ∈ S) (Classical.decPred _)
        (@Finset.univ (E ≃ₐ[ℚ] E) instFT)).card = Nat.card S := fun S ↦ by
    set S_fin := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ S) (Classical.decPred _)
      (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
    let eS : S_fin ≃ S :=
      { toFun := fun x ↦ ⟨x.1, ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp x.2).2⟩
        invFun := fun y ↦ ⟨y.1, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨@Finset.mem_univ _ instFT y.1, y.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_fin S_fin.card, ← Nat.card_congr (Finset.equivFin S_fin), Nat.card_congr eS]
  have hH_card : H_fin.card = Nat.card H_sub := hcard_filter H_sub
  have hΦ_card : Φ_fin.card = Nat.card (cmInflatedSubgroup ιK) :=
    hcard_filter (cmInflatedSubgroup ιK)
  set Φ_bar := @Finset.filter (E ≃ₐ[ℚ] E) (· ∉ cmInflatedSubgroup ιK) (Classical.decPred _)
    (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
  have hmul_c_mem : ∀ σ : E ≃ₐ[ℚ] E,
      σ * cmConjAut E ∈ cmInflatedSubgroup ιK ↔ σ ∉ cmInflatedSubgroup ιK := fun σ ↦ by
    have hpart := cmReflexPartner_mem_cmInflatedSubgroup_iff hdiscr ιK (Subgroup.one_mem _) σ⁻¹
    rw [cmReflexPartner_apply, one_mul, inv_inv, Subgroup.inv_mem_iff] at hpart
    exact hpart
  have hΦ_eq_bar : Φ_fin.card = Φ_bar.card := by
    refine Finset.card_bij (fun σ _ ↦ σ * cmConjAut E) (fun σ hσ ↦ ?_)
      (fun _ _ _ _ h ↦ mul_right_cancel h) (fun τ hτ ↦ ?_)
    · have hmem := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨@Finset.mem_univ _ instFT _, fun hc ↦ (hmul_c_mem σ).mp hc hmem⟩
    · have hnot := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ).2
      have hmul_self : (τ * cmConjAut E) * cmConjAut E = τ := by
        rw [mul_assoc, cmConjAut_mul_self_aux E, mul_one]
      refine ⟨τ * cmConjAut E, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨@Finset.mem_univ _ instFT _, ?_⟩, hmul_self⟩
      by_contra hnot2
      have hin := (hmul_c_mem (τ * cmConjAut E)).mpr hnot2
      rw [hmul_self] at hin
      exact hnot hin
  have hsum_univ : Φ_fin.card + Φ_bar.card = Nat.card (E ≃ₐ[ℚ] E) := by
    let _ : DecidableEq (E ≃ₐ[ℚ] E) := Classical.decEq _
    have hdisj : Disjoint Φ_fin Φ_bar := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h2).2
        (((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h1).2)
    have hunion : Φ_fin ∪ Φ_bar = @Finset.univ (E ≃ₐ[ℚ] E) instFT := by
      ext σ
      rw [Finset.mem_union, @Finset.mem_filter _ _ (Classical.decPred _),
        @Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨fun _ ↦ @Finset.mem_univ _ instFT σ, fun h ↦
        (em (σ ∈ cmInflatedSubgroup ιK)).imp (fun hm ↦ ⟨h, hm⟩) (fun hnm ↦ ⟨h, hnm⟩)⟩
    have hcardG : (@Finset.univ (E ≃ₐ[ℚ] E) instFT).card = Nat.card (E ≃ₐ[ℚ] E) := by
      rw [@Finset.card_univ _ instFT, @Nat.card_eq_fintype_card _ instFT]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcardG]
  have htwo_Φ : 2 * Nat.card (cmInflatedSubgroup ιK) = Nat.card (E ≃ₐ[ℚ] E) := by
    omega
  let H_in_Φ : Subgroup (cmInflatedSubgroup ιK) := H_sub.subgroupOf (cmInflatedSubgroup ιK)
  have hcard_HinΦ : Nat.card H_in_Φ = Nat.card H_sub := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hH_sub y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hlag_Φ := Subgroup.card_eq_card_quotient_mul_card_subgroup H_in_Φ
  rw [hcard_HinΦ] at hlag_Φ
  have hlag_G := Subgroup.card_eq_card_quotient_mul_card_subgroup H_sub
  have hH_pos : 0 < Nat.card H_sub := Nat.card_pos
  rw [hH_card, hΦ_card, max_eq_right hH_pos, hlag_Φ, Nat.mul_div_cancel _ hH_pos]
  rw [hlag_Φ, hlag_G] at htwo_Φ
  exact Nat.eq_of_mul_eq_mul_right hH_pos (by linarith)

/-- **Universe-`0` CM Fixed-Field Descent**: for `H_sub ≤ cmInflatedSubgroup ιK` inside an abelian
CM extension `E / ℚ` containing an imaginary quadratic field `K` (`NumberField.discr K < 0`),
`IntermediateField.fixedField H_sub` is isomorphic over `ℚ` to a `Type 0` abelian CM number field
`L₀` of degree `2 * d` whose discriminant divides `(NumberField.discr E).natAbs`. -/
theorem exists_fixedField_typeZero_cm_descent.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    (hdiscr : NumberField.discr K < 0) (ιK : K →ₐ[ℚ] E)
    (H_sub : Subgroup (E ≃ₐ[ℚ] E)) (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {d : ℕ} (hcard_quot : 2 * d = Nat.card ((E ≃ₐ[ℚ] E) ⧸ H_sub)) :
    ∃ (L₀ : Type) (_ : Field L₀) (_ : NumberField L₀) (_ : IsCMField L₀)
      (_ : IsAbelianGalois ℚ L₀) (j : L₀ →ₐ[ℚ] E),
      2 * d = Module.finrank ℚ L₀ ∧
      (NumberField.discr L₀).natAbs ∣ (NumberField.discr E).natAbs ∧
      (∀ σ : E ≃ₐ[ℚ] E, (∀ x : L₀, σ (j x) = j x) ↔ σ ∈ H_sub) := by
  let L : IntermediateField ℚ E := IntermediateField.fixedField H_sub
  let _ : NumberField L := NumberField.of_intermediateField L
  let _ : IsAbelianGalois ℚ L := IsAbelianGalois.tower_bot ℚ L E
  have hrankL : 2 * d = Module.finrank ℚ L := by
    have hmul := Module.finrank_mul_finrank ℚ L E
    have hLE : Module.finrank L E = Nat.card H_sub :=
      IntermediateField.finrank_fixedField_eq_card H_sub
    have hQE : Module.finrank ℚ E = Nat.card (E ≃ₐ[ℚ] E) :=
      (IsGalois.card_aut_eq_finrank ℚ E).symm
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H_sub
    have hH_pos : 0 < Nat.card H_sub := Nat.card_pos
    rw [hLE, hQE, hlag, ← hcard_quot] at hmul
    exact (Nat.eq_of_mul_eq_mul_right hH_pos hmul).symm
  have hcmL : IsCMField L := by
    let τ_L : L ≃ₐ[ℚ] L := (cmConjAut E).restrictNormal L
    refine (NumberField.isCMField_iff_exists_aut_conj L).mpr ⟨τ_L, fun heq ↦ ?_, fun σ x ↦ ?_⟩
    · apply cmConjAut_notMem_cmInflatedSubgroup hdiscr ιK
      rw [mem_cmInflatedSubgroup_iff]
      intro y
      have hy_L : ιK y ∈ L := by
        rw [IntermediateField.mem_fixedField_iff]
        intro h hh
        exact hH_sub hh y
      have hcomm := AlgEquiv.restrictNormal_commutes (cmConjAut E) L ⟨ιK y, hy_L⟩
      have h1 : τ_L ⟨ιK y, hy_L⟩ = ⟨ιK y, hy_L⟩ := DFunLike.congr_fun heq ⟨ιK y, hy_L⟩
      exact hcomm.symm.trans (congrArg Subtype.val h1)
    · have _ : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.of_finite L E
      let φ : E →+* ℂ := NumberField.ComplexEmbedding.lift E σ
      have hlift : ∀ z : L, φ (algebraMap L E z) = σ z :=
        NumberField.ComplexEmbedding.lift_algebraMap_apply E σ
      rw [← hlift (τ_L x), AlgEquiv.restrictNormal_commutes, cmConjAut_apply, RCLike.star_def,
        NumberField.IsCMField.complexEmbedding_complexConj, hlift x]
  let _ : IsCMField L := hcmL
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ L
  have hint_α : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  let _ : Fact (Irreducible (minpoly ℚ α)) := ⟨minpoly.irreducible hint_α⟩
  let L₀ : Type := AdjoinRoot (minpoly ℚ α)
  let eL : L₀ ≃ₐ[ℚ] L :=
    (IntermediateField.adjoinRootEquivAdjoin ℚ hint_α).trans
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  let _ : FiniteDimensional ℚ L₀ := Module.Finite.equiv eL.symm.toLinearEquiv
  let instNFL₀ : NumberField L₀ := ⟨⟩
  let _ : IsGalois ℚ L₀ := IsGalois.of_algEquiv eL.symm
  let _ : IsMulCommutative (L₀ ≃ₐ[ℚ] L₀) :=
    ⟨⟨fun a b ↦ eL.autCongr.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  let instAbL₀ : IsAbelianGalois ℚ L₀ := ⟨⟩
  have hcmL₀ : IsCMField L₀ := by
    obtain ⟨τ_L, hτ_ne, hτ_conj⟩ := (NumberField.isCMField_iff_exists_aut_conj L).mp hcmL
    refine (NumberField.isCMField_iff_exists_aut_conj L₀).mpr
      ⟨eL.symm.autCongr τ_L,
        fun h1 ↦ hτ_ne (eL.symm.autCongr.injective (h1.trans (map_one _).symm)),
        fun σ₀ x ↦ ?_⟩
    let σ : L →+* ℂ := σ₀.comp eL.symm.toRingHom
    have h1 : σ₀ ((eL.symm.autCongr τ_L) x) = σ (τ_L (eL x)) := by
      change σ₀ (eL.symm (τ_L (eL.symm.symm x))) = σ₀ (eL.symm (τ_L (eL x)))
      rw [AlgEquiv.symm_symm]
    have h2 : σ (eL x) = σ₀ x := by
      change σ₀ (eL.symm (eL x)) = σ₀ x
      rw [eL.symm_apply_apply]
    rw [h1, hτ_conj σ (eL x), h2]
  let instCML₀ : IsCMField L₀ := hcmL₀
  let j : L₀ →ₐ[ℚ] E := L.val.comp eL.toAlgHom
  refine ⟨L₀, inferInstance, instNFL₀, instCML₀, instAbL₀, j, ?_, ?_, ?_⟩
  · exact hrankL.trans eL.symm.toLinearEquiv.finrank_eq
  · have hdiscr_eq : NumberField.discr L₀ = NumberField.discr L :=
      NumberField.discr_eq_discr_of_algEquiv L₀ eL
    have htower :=
      NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow L (𝓞 L) E (𝓞 E)
    have hpos : 1 ≤ Module.finrank L E := Module.finrank_pos
    rw [hdiscr_eq, htower]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  · intro σ
    have hiff_L : (∀ x : L₀, σ (j x) = j x) ↔ σ ∈ L.fixingSubgroup := by
      refine ⟨fun hx y ↦ ?_, fun hσ x ↦ hσ (eL x)⟩
      obtain ⟨x, rfl⟩ := eL.surjective y
      exact hx x
    rwa [IntermediateField.fixingSubgroup_fixedField H_sub] at hiff_L

/-! ### 2. Quotient Artin Frobenius Compatibility and Exact Normalized Period Height -/

private theorem isArithFrobAt_of_coset_one {E : Type*} [Field E] [NumberField E] {p : ℕ}
    {σ : E ≃ₐ[ℚ] E} (hcoset : isPrimePowFrobeniusCoset E p 1 σ) :
    ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal ∧ IsArithFrobAt ℤ σ P.asIdeal := by
  obtain ⟨P, frob, u_in, hpP, hfrob, hu_in, hσ_eq⟩ := hcoset
  rw [pow_one] at hσ_eq
  refine ⟨P, hpP, fun x ↦ ?_⟩
  have hf : RingOfIntegers.mapAlgEquiv frob x - x ^ Nat.card (ℤ ⧸ P.asIdeal.under ℤ) ∈ P.asIdeal :=
    hfrob x
  have hu : u_in (RingOfIntegers.mapAlgEquiv frob x) - RingOfIntegers.mapAlgEquiv frob x ∈
      P.asIdeal :=
    Ideal.mem_inertia.mp hu_in (RingOfIntegers.mapAlgEquiv frob x)
  have hact : MulSemiringAction.toAlgHom ℤ (𝓞 E) σ x =
      u_in (RingOfIntegers.mapAlgEquiv frob x) := by
    have h1 : MulSemiringAction.toAlgHom ℤ (𝓞 E) σ x = RingOfIntegers.mapAlgEquiv σ x :=
      Subtype.ext rfl
    rw [h1, hσ_eq]
    rfl
  rw [hact, show u_in (RingOfIntegers.mapAlgEquiv frob x) - x ^ Nat.card (ℤ ⧸ P.asIdeal.under ℤ) =
    (u_in (RingOfIntegers.mapAlgEquiv frob x) - RingOfIntegers.mapAlgEquiv frob x) +
      (RingOfIntegers.mapAlgEquiv frob x - x ^ Nat.card (ℤ ⧸ P.asIdeal.under ℤ)) by ring]
  exact P.asIdeal.add_mem hu hf

private theorem isArithFrobAt_comap_algHom {L₀ : Type} {E : Type*} [Field L₀] [NumberField L₀]
    [Field E] [NumberField E] (j : L₀ →ₐ[ℚ] E) {P : Ideal (𝓞 E)} {σ : E ≃ₐ[ℚ] E} {τ : L₀ ≃ₐ[ℚ] L₀}
    (hcomm : ∀ x : L₀, j (τ x) = σ (j x)) (hσ : IsArithFrobAt ℤ σ P) :
    IsArithFrobAt ℤ τ (P.comap (RingOfIntegers.mapRingHom j.toRingHom)) := by
  set fO : 𝓞 L₀ →+* 𝓞 E := RingOfIntegers.mapRingHom j.toRingHom
  set Q : Ideal (𝓞 L₀) := P.comap fO
  have hunder : Q.under ℤ = P.under ℤ := by
    ext n
    simp only [Ideal.mem_comap, Q, Ideal.under]
    change fO (algebraMap ℤ (𝓞 L₀) n) ∈ P ↔ algebraMap ℤ (𝓞 E) n ∈ P
    rw [eq_intCast, eq_intCast, map_intCast]
  intro x
  rw [Ideal.mem_comap, map_sub, map_pow, hunder]
  have hsmul : fO (MulSemiringAction.toAlgHom ℤ (𝓞 L₀) τ x) =
      MulSemiringAction.toAlgHom ℤ (𝓞 E) σ (fO x) := by
    apply Subtype.ext
    change j (τ x.1) = σ (j x.1)
    exact hcomm x.1
  rw [hsmul]
  exact hσ (fO x)

/-- **Quotient Artin Reciprocity Homomorphism from `Type 0` CM Descent**: given an abelian CM
descent `j : L₀ →ₐ[ℚ] E` cut out by `H_sub ≤ E ≃ₐ[ℚ] E`, the minimal cyclotomic conductor
`cond = Ideal.absNorm (abelianConductor ℚ L₀).finitePart` admits a surjective Artin homomorphism
`π_Q : (ZMod cond)ˣ →* ((E ≃ₐ[ℚ] E) ⧸ H_sub)` sending `-1` to
`QuotientGroup.mk' H_sub (cmConjAut E)` and `p mod cond` (`p.Coprime cond`) to
`QuotientGroup.mk' H_sub σ` for every Frobenius–inertia coset element
`isPrimePowFrobeniusCoset E p 1 σ`. -/
theorem exists_quotient_artin_hom_of_cm_descent.{u}
    {E : Type u} [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    (H_sub : Subgroup (E ≃ₐ[ℚ] E))
    (L₀ : Type) [Field L₀] [NumberField L₀] [IsCMField L₀] [IsAbelianGalois ℚ L₀]
    (j : L₀ →ₐ[ℚ] E) (hfix : ∀ σ : E ≃ₐ[ℚ] E, (∀ x : L₀, σ (j x) = j x) ↔ σ ∈ H_sub) :
    let cond : ℕ := Ideal.absNorm (TauCeti.ClassFieldTheory.abelianConductor ℚ L₀).finitePart
    ∃ (_ : NeZero cond) (π_Q : (ZMod cond)ˣ →* ((E ≃ₐ[ℚ] E) ⧸ H_sub)),
      Function.Surjective π_Q ∧
      π_Q (-1) = QuotientGroup.mk' H_sub (cmConjAut E) ∧
      ∀ {p : ℕ} (_hp : p.Prime) (hcop : Nat.Coprime p cond) (σ : E ≃ₐ[ℚ] E),
        isPrimePowFrobeniusCoset E p 1 σ →
        π_Q (ZMod.unitOfCoprime p hcop) = QuotientGroup.mk' H_sub σ := by
  intro cond
  obtain ⟨instNZ, π₀, hπ₀_surj, hπ₀_conj, hπ₀_frob⟩ := exists_cm_cyclotomic_artin_surjection L₀
  let L' : IntermediateField ℚ E := j.fieldRange
  let ej : L₀ ≃ₐ[ℚ] L' := AlgEquiv.ofInjectiveField j
  let _ : IsGalois ℚ L' := IsGalois.of_algEquiv ej
  let resE : (E ≃ₐ[ℚ] E) →* (L₀ ≃ₐ[ℚ] L₀) :=
    ej.symm.autCongr.toMonoidHom.comp (AlgEquiv.restrictNormalHom L')
  have hresE_comm : ∀ (σ : E ≃ₐ[ℚ] E) (x : L₀), j (resE σ x) = σ (j x) := fun σ x ↦ by
    have h1 : ej (resE σ x) = (σ.restrictNormal L') (ej x) := by
      change ej (ej.symm ((σ.restrictNormal L') (ej.symm.symm x))) = (σ.restrictNormal L') (ej x)
      rw [ej.apply_symm_apply, AlgEquiv.symm_symm]
    exact (congrArg Subtype.val h1).trans (AlgEquiv.restrictNormal_commutes σ L' (ej x))
  have hresE_surj : Function.Surjective resE :=
    ej.symm.autCongr.surjective.comp (AlgEquiv.restrictNormalHom_surjective E)
  have hker_eq : resE.ker = H_sub := by
    ext σ
    rw [MonoidHom.mem_ker, ← hfix σ]
    refine ⟨fun h1 x ↦ ?_, fun hx ↦ AlgEquiv.ext fun x ↦ j.injective ?_⟩
    · rw [← hresE_comm σ x, h1, AlgEquiv.one_apply]
    · change j (resE σ x) = j x
      rw [hresE_comm σ x, hx x]
  let _ : H_sub.Normal := ⟨fun g hg h ↦ by rwa [mul_comm' h g, mul_inv_cancel_right]⟩
  let eQuot : ((E ≃ₐ[ℚ] E) ⧸ H_sub) ≃* (L₀ ≃ₐ[ℚ] L₀) :=
    (QuotientGroup.quotientMulEquivOfEq hker_eq.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective resE hresE_surj)
  have heQuot_mk : ∀ σ : E ≃ₐ[ℚ] E, eQuot (QuotientGroup.mk' H_sub σ) = resE σ := fun σ ↦ rfl
  let π_Q : (ZMod cond)ˣ →* ((E ≃ₐ[ℚ] E) ⧸ H_sub) := eQuot.symm.toMonoidHom.comp π₀
  refine ⟨instNZ, π_Q, eQuot.symm.surjective.comp hπ₀_surj, ?_, ?_⟩
  · apply eQuot.injective
    dsimp only [π_Q, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [MulEquiv.apply_symm_apply, heQuot_mk, hπ₀_conj]
    let φ_E : E →+* ℂ := Classical.arbitrary (E →+* ℂ)
    let φ₀ : L₀ →+* ℂ := φ_E.comp j.toRingHom
    refine AlgEquiv.ext fun x ↦ φ₀.injective ?_
    have h1 : φ₀ (cmConjAut L₀ x) = star (φ₀ x) := by
      rw [cmConjAut_apply, RCLike.star_def, NumberField.IsCMField.complexEmbedding_complexConj]
    have h2 : φ₀ (resE (cmConjAut E) x) = star (φ₀ x) := by
      change φ_E (j (resE (cmConjAut E) x)) = star (φ_E (j x))
      rw [hresE_comm, cmConjAut_apply, RCLike.star_def,
        NumberField.IsCMField.complexEmbedding_complexConj]
    exact h1.trans h2.symm
  · intro p hp hcop σ hcoset
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, hpP, hσ_frob⟩ := isArithFrobAt_of_coset_one hcoset
    let p_int : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hp_max : p_int.IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    have hp_le : p_int ≤ P.asIdeal.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.under, Ideal.mem_comap, eq_intCast,
        Int.cast_natCast]
      exact hpP
    have hP_over : P.asIdeal.LiesOver p_int :=
      ⟨hp_max.eq_of_le (P.isPrime.comap _).ne_top hp_le⟩
    set Q₀ : Ideal (𝓞 L₀) := P.asIdeal.comap (RingOfIntegers.mapRingHom j.toRingHom)
    let _ : Q₀.IsPrime := Ideal.comap_isPrime _ P.asIdeal
    have hQ₀_under : Q₀.under ℤ = P.asIdeal.under ℤ := by
      ext n
      simp only [Q₀, Ideal.under, Ideal.mem_comap]
      change RingOfIntegers.mapRingHom j.toRingHom (algebraMap ℤ (𝓞 L₀) n) ∈ P.asIdeal ↔
        algebraMap ℤ (𝓞 E) n ∈ P.asIdeal
      rw [eq_intCast, eq_intCast, map_intCast]
    let _ : Q₀.LiesOver p_int := ⟨(hP_over.over).trans hQ₀_under.symm⟩
    have hres_frob : IsArithFrobAt ℤ (resE σ) Q₀ :=
      isArithFrobAt_comap_algHom j (hresE_comm σ) hσ_frob
    have hπ₀_eq : π₀ (ZMod.unitOfCoprime p hcop) = resE σ :=
      hπ₀_frob hcop Q₀ (resE σ) hres_frob
    apply eQuot.injective
    dsimp only [π_Q, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [MulEquiv.apply_symm_apply, heQuot_mk, hπ₀_eq]


end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent
