module

public import PaperLib.NumberTheory.Chebotarev.Bauer.Density

import TauCeti.Algebra.Group.ConjFinite
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.FieldTheory.Galois.GaloisClosure
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.FieldTheory.Normal.Closure
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.NumberField.SplittingField

/-!
# Bauer's Inclusion Theorem, Normal-Closure Classification, and Sharpness Witnesses

This module establishes Bauer's field-inclusion theorem (`bauer_inclusion_tfae`) characterizing
inclusions `F ≤ E` into an arbitrary intermediate field `E` from a normal intermediate field `F`
via degree-one base prime sets, deduces the normal-closure classification via completely split
prime sets (`normalClosure_le_tfae`) and Galois subextension uniqueness (`eq_of_normal_tfae`), and
proves general non-normal and explicit cubic (`X ^ 3 - 2` over `ℚ`) sharpness witnesses showing
the strict necessity of normality in Bauer's theorem.

## Main declarations

- `NumberField.Chebotarev.bauer_inclusion_tfae`,
  `NumberField.Chebotarev.le_iff_finite_sdiff_degreeOnePrimeSet`,
  `NumberField.Chebotarev.le_iff_hasNaturalDensity_sdiff_degreeOnePrimeSet_zero`,
  `NumberField.Chebotarev.le_iff_hasDirichletDensity_sdiff_degreeOnePrimeSet_zero`: Bauer's
  inclusion theorem (`F ≤ E` for normal `F`).
- `NumberField.Chebotarev.normalClosure_le_tfae`,
  `NumberField.Chebotarev.normalClosure_le_iff_splitCompletelyPrimeSet_subset`,
  `NumberField.Chebotarev.normalClosure_le_iff_finite_sdiff_splitCompletelyPrimeSet`,
  `NumberField.Chebotarev.normalClosure_le_iff_hasDirichletDensity_sdiff_zero`: normal-closure
  inclusion via completely split primes.
- `NumberField.Chebotarev.eq_of_normal_tfae`,
  `NumberField.Chebotarev.eq_iff_splitCompletelyPrimeSet_eq`,
  `NumberField.Chebotarev.eq_iff_finite_symmDiff_splitCompletelyPrimeSet`,
  `NumberField.Chebotarev.eq_iff_hasDirichletDensity_symmDiff_zero`: uniqueness of Galois
  subextensions from their completely split prime sets.
- `NumberField.Chebotarev.exists_map_not_le_and_sdiff_degreeOnePrimeSet_eq_empty_of_not_normal`,
  `NumberField.Chebotarev.exists_cubic_splittingField_degreeOnePrimeSet_eq_not_le`: general
  non-normal and explicit cubic (`X ^ 3 - 2` over `ℚ`) sharpness witnesses.
-/

public section

open _root_.Ideal IntermediateField IsDedekindDomain
open scoped NumberField symmDiff

namespace NumberField.Chebotarev

/-! ### Bauer's inclusion theorem, normal-closure classification, and Galois uniqueness -/

section BauerInclusion

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra K M] [IsGalois K M]

private theorem normal_iff_fixingSubgroup_normal (E : IntermediateField K M) :
    Normal K E ↔ E.fixingSubgroup.Normal := by
  refine ⟨fun hN ↦ ?_, fun hN ↦ ?_⟩
  · let _ : IsGalois K E :=
      { to_isSeparable := Algebra.isSeparable_tower_bot_of_isSeparable K E M, to_normal := hN }
    exact inferInstance
  · have _ : IsGalois K (fixedField E.fixingSubgroup) := inferInstance
    exact Normal.of_algEquiv (IntermediateField.equivOfEq (IsGalois.fixedField_fixingSubgroup E))

private theorem index_fixingSubgroup_eq_finrank (E : IntermediateField K M) :
    E.fixingSubgroup.index = Module.finrank K E := by
  let _ : IsScalarTower K E M := E.isScalarTower_mid'
  have hm := E.fixingSubgroup.card_mul_index
  rw [IsGalois.card_fixingSubgroup_eq_finrank E, IsGalois.card_aut_eq_finrank K M,
    ← Module.finrank_mul_finrank K E M, mul_comm (Module.finrank K E)] at hm
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hm

/-- **Bauer's inclusion theorem (`TFAE`)**: for any intermediate field `E` and any *normal*
intermediate field `F` of a finite Galois extension `M / K` of number fields, `F ≤ E` is equivalent
to `degreeOnePrimeSet K E \ splitCompletelyPrimeSet K F ⊆ ramifiedPrimes K M`, to finiteness of
`degreeOnePrimeSet K E \ degreeOnePrimeSet K F`, and to vanishing of its natural or Dirichlet
density. -/
theorem bauer_inclusion_tfae (E F : IntermediateField K M) [Normal K F] :
    List.TFAE [
      F ≤ E,
      degreeOnePrimeSet K E \ splitCompletelyPrimeSet K F ⊆
        (ramifiedPrimes K M : Set (HeightOneSpectrum (𝓞 K))),
      (degreeOnePrimeSet K E \ degreeOnePrimeSet K F).Finite,
      NumberField.Set.HasNaturalDensity (degreeOnePrimeSet K E \ degreeOnePrimeSet K F) 0,
      NumberField.Set.HasDirichletDensity (degreeOnePrimeSet K E \ degreeOnePrimeSet K F) 0] := by
  let _ : IsGalois K F :=
    { to_isSeparable := Algebra.isSeparable_tower_bot_of_isSeparable K F M
      to_normal := inferInstance }
  tfae_have 1 → 2 := fun hFE ↦ by
    let _ : Algebra F E := RingHom.toAlgebra (IntermediateField.inclusion hFE).toRingHom
    have _ : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower K F M := F.isScalarTower_mid'
    have hsub3 : (ramifiedPrimes K F : Set (HeightOneSpectrum (𝓞 K))) ⊆
        (ramifiedPrimes K M : Set (HeightOneSpectrum (𝓞 K))) := by
      exact_mod_cast ramifiedPrimes_subset_ramifiedPrimes (K := K) (L := F) (M := M)
    exact fun 𝔭 ⟨hE, hnF⟩ ↦ hsub3 (symmDiff_degreeOnePrimeSet_splitCompletelyPrimeSet_subset K F
      (Or.inl ⟨degreeOnePrimeSet_anti_tower K F E hE, hnF⟩))
  tfae_have 2 → 3 := fun h2 ↦
    (ramifiedPrimes K M).finite_toSet.subset fun 𝔭 ⟨hE, hnF⟩ ↦
      h2 ⟨hE, fun hsp ↦ hnF (splitCompletelyPrimeSet_subset_degreeOnePrimeSet K F hsp)⟩
  tfae_have 3 → 4 := NumberField.Set.hasNaturalDensity_of_finite
  tfae_have 4 → 5 := NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
  tfae_have 5 → 1 := fun h5 ↦ by
    rw [← IsGalois.fixedField_fixingSubgroup E,
      IntermediateField.le_fixedField_iff_le_fixingSubgroup]
    intro σ hσE
    let C := ConjClasses.mk σ
    have hCFrob := hasDirichletDensity_frobeniusPrimeSet K M C
    have hpos : 0 < (Nat.card C.carrier : ℝ) / (Nat.card (M ≃ₐ[K] M) : ℝ) :=
      div_pos (Nat.cast_pos.mpr C.card_carrier_pos) (Nat.cast_pos.mpr Nat.card_pos)
    have hsubE : frobeniusPrimeSet K M C ⊆ degreeOnePrimeSet K E := fun 𝔭 h𝔭 ↦ by
      rw [degreeOnePrimeSet_congr
        (IntermediateField.equivOfEq (IsGalois.fixedField_fixingSubgroup E)).symm]
      exact mem_degreeOnePrimeSet_iff.mpr
        ((exists_inertiaDeg_eq_iff_of_mem_frobeniusPrimeSet h𝔭).mpr
          ⟨σ, ConjClasses.mem_carrier_mk,
            Subgroup.relIndex_eq_one.mpr (Subgroup.zpowers_le.mpr hσE)⟩)
    have hnotSub : ¬ frobeniusPrimeSet K M C ⊆
        degreeOnePrimeSet K E \ degreeOnePrimeSet K F := fun hsub ↦
      hpos.ne' (hCFrob.unique (h5.zero_of_subset hsub))
    obtain ⟨𝔭, h𝔭C, h𝔭not⟩ := Set.not_subset.mp hnotSub
    have h𝔭F : 𝔭 ∈ degreeOnePrimeSet K F := by
      by_contra hnF; exact h𝔭not ⟨hsubE h𝔭C, hnF⟩
    rw [degreeOnePrimeSet_congr
      (IntermediateField.equivOfEq (IsGalois.fixedField_fixingSubgroup F)).symm,
      mem_degreeOnePrimeSet_iff] at h𝔭F
    obtain ⟨τ, hτC, hτrel⟩ := (exists_inertiaDeg_eq_iff_of_mem_frobeniusPrimeSet h𝔭C).mp h𝔭F
    have hτF : τ ∈ F.fixingSubgroup :=
      Subgroup.zpowers_le.mp (Subgroup.relIndex_eq_one.mp hτrel)
    obtain ⟨g, rfl⟩ := isConj_iff.mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hτC))
    exact (inferInstance : F.fixingSubgroup.Normal).conj_mem τ hτF g
  tfae_finish

/-- Bauer's inclusion criterion via finiteness of
`degreeOnePrimeSet K E \ degreeOnePrimeSet K F`. -/
theorem le_iff_finite_sdiff_degreeOnePrimeSet (E F : IntermediateField K M) [Normal K F] :
    F ≤ E ↔ (degreeOnePrimeSet K E \ degreeOnePrimeSet K F).Finite :=
  (bauer_inclusion_tfae E F).out 1 3

/-- Bauer's inclusion criterion via natural density zero of
`degreeOnePrimeSet K E \ degreeOnePrimeSet K F`. -/
theorem le_iff_hasNaturalDensity_sdiff_degreeOnePrimeSet_zero (E F : IntermediateField K M)
    [Normal K F] :
    F ≤ E ↔ NumberField.Set.HasNaturalDensity (degreeOnePrimeSet K E \ degreeOnePrimeSet K F) 0 :=
  (bauer_inclusion_tfae E F).out 1 4

/-- Bauer's inclusion criterion via Dirichlet density zero of
`degreeOnePrimeSet K E \ degreeOnePrimeSet K F`. -/
theorem le_iff_hasDirichletDensity_sdiff_degreeOnePrimeSet_zero (E F : IntermediateField K M)
    [Normal K F] :
    F ≤ E ↔ NumberField.Set.HasDirichletDensity (degreeOnePrimeSet K E \ degreeOnePrimeSet K F) 0 :=
  (bauer_inclusion_tfae E F).out 1 5

private theorem splitCompletelyPrimeSet_normalClosure_eq (E : IntermediateField K M) :
    splitCompletelyPrimeSet K ↥(normalClosure K E M) = splitCompletelyPrimeSet K E := by
  ext 𝔭
  rw [mem_splitCompletelyPrimeSet_iff, mem_splitCompletelyPrimeSet_iff]
  exact _root_.Ideal.ncard_primesOver_normalClosure_eq_finrank_iff 𝔭.asIdeal E

/-- **Normal-closure inclusion via completely split primes (`TFAE`)**: for any intermediate fields
`E₁, E₂` of `M / K`, `normalClosure K E₂ M ≤ normalClosure K E₁ M` is equivalent to exact,
up-to-finite-set, or up-to-Dirichlet-density-zero inclusion
`splitCompletelyPrimeSet K E₁ ⊆ splitCompletelyPrimeSet K E₂`. -/
theorem normalClosure_le_tfae (E₁ E₂ : IntermediateField K M) :
    List.TFAE [
      normalClosure K E₂ M ≤ normalClosure K E₁ M,
      splitCompletelyPrimeSet K E₁ ⊆ splitCompletelyPrimeSet K E₂,
      (splitCompletelyPrimeSet K E₁ \ splitCompletelyPrimeSet K E₂).Finite,
      NumberField.Set.HasDirichletDensity
        (splitCompletelyPrimeSet K E₁ \ splitCompletelyPrimeSet K E₂) 0] := by
  let N₁ := normalClosure K E₁ M
  let N₂ := normalClosure K E₂ M
  have _ : IsGalois K N₁ := IsGalois.normalClosure K E₁ M
  have _ : IsGalois K N₂ := IsGalois.normalClosure K E₂ M
  tfae_have 1 → 2 := fun hle ↦ by
    let _ : Algebra N₂ N₁ := RingHom.toAlgebra (IntermediateField.inclusion hle).toRingHom
    have _ : IsScalarTower K N₂ N₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    rw [← splitCompletelyPrimeSet_normalClosure_eq E₁,
      ← splitCompletelyPrimeSet_normalClosure_eq E₂]
    exact splitCompletelyPrimeSet_anti_tower K N₂ N₁
  tfae_have 2 → 3 := fun hsub ↦ by
    rw [Set.sdiff_eq_empty.mpr hsub]
    exact Set.finite_empty
  tfae_have 3 → 4 := NumberField.Set.hasDirichletDensity_of_finite
  tfae_have 4 → 1 := fun h4 ↦ by
    rw [← splitCompletelyPrimeSet_normalClosure_eq E₁,
      ← splitCompletelyPrimeSet_normalClosure_eq E₂] at h4
    have h0₁ := NumberField.Set.hasDirichletDensity_of_finite
      (finite_symmDiff_degreeOnePrimeSet_splitCompletelyPrimeSet K N₁)
    have hsub : degreeOnePrimeSet K N₁ \ degreeOnePrimeSet K N₂ ⊆
        splitCompletelyPrimeSet K N₁ \ splitCompletelyPrimeSet K N₂ ∪
          ((degreeOnePrimeSet K N₁ ∆ splitCompletelyPrimeSet K N₁) \
            (splitCompletelyPrimeSet K N₁ \ splitCompletelyPrimeSet K N₂)) := by
      intro 𝔭 ⟨h1, h2⟩
      by_cases hsp₁ : 𝔭 ∈ splitCompletelyPrimeSet K N₁
      · exact Or.inl ⟨hsp₁, fun hsp₂ ↦
          h2 (splitCompletelyPrimeSet_subset_degreeOnePrimeSet K N₂ hsp₂)⟩
      · exact Or.inr ⟨Or.inl ⟨h1, hsp₁⟩, fun ⟨h, _⟩ ↦ hsp₁ h⟩
    have h0_union := h4.union (h0₁.zero_of_subset Set.sdiff_subset) disjoint_sdiff_self_right
    rw [add_zero] at h0_union
    exact (le_iff_hasDirichletDensity_sdiff_degreeOnePrimeSet_zero N₁ N₂).mpr
      (h0_union.zero_of_subset hsub)
  tfae_finish

/-- Normal-closure inclusion `normalClosure K E₂ M ≤ normalClosure K E₁ M` is equivalent to
`splitCompletelyPrimeSet K E₁ ⊆ splitCompletelyPrimeSet K E₂`. -/
theorem normalClosure_le_iff_splitCompletelyPrimeSet_subset (E₁ E₂ : IntermediateField K M) :
    normalClosure K E₂ M ≤ normalClosure K E₁ M ↔
      splitCompletelyPrimeSet K E₁ ⊆ splitCompletelyPrimeSet K E₂ :=
  (normalClosure_le_tfae E₁ E₂).out 1 2

/-- Normal-closure inclusion is equivalent to finiteness of
`splitCompletelyPrimeSet K E₁ \ splitCompletelyPrimeSet K E₂`. -/
theorem normalClosure_le_iff_finite_sdiff_splitCompletelyPrimeSet (E₁ E₂ : IntermediateField K M) :
    normalClosure K E₂ M ≤ normalClosure K E₁ M ↔
      (splitCompletelyPrimeSet K E₁ \ splitCompletelyPrimeSet K E₂).Finite :=
  (normalClosure_le_tfae E₁ E₂).out 1 3

/-- Normal-closure inclusion is equivalent to Dirichlet density zero of
`splitCompletelyPrimeSet K E₁ \ splitCompletelyPrimeSet K E₂`. -/
theorem normalClosure_le_iff_hasDirichletDensity_sdiff_zero (E₁ E₂ : IntermediateField K M) :
    normalClosure K E₂ M ≤ normalClosure K E₁ M ↔
      NumberField.Set.HasDirichletDensity
        (splitCompletelyPrimeSet K E₁ \ splitCompletelyPrimeSet K E₂) 0 :=
  (normalClosure_le_tfae E₁ E₂).out 1 4

/-- **Uniqueness of Galois subextensions (`TFAE`)**: two normal intermediate fields `F₁, F₂` of
`M / K` are equal if and only if their completely split prime sets agree, agree up to a finite set,
or have symmetric difference of Dirichlet density zero. -/
theorem eq_of_normal_tfae (F₁ F₂ : IntermediateField K M) [Normal K F₁] [Normal K F₂] :
    List.TFAE [
      F₁ = F₂,
      splitCompletelyPrimeSet K F₁ = splitCompletelyPrimeSet K F₂,
      (splitCompletelyPrimeSet K F₁ ∆ splitCompletelyPrimeSet K F₂).Finite,
      NumberField.Set.HasDirichletDensity
        (splitCompletelyPrimeSet K F₁ ∆ splitCompletelyPrimeSet K F₂) 0] := by
  have hnc₁ : normalClosure K F₁ M = F₁ := normalClosure_of_normal F₁
  have hnc₂ : normalClosure K F₂ M = F₂ := normalClosure_of_normal F₂
  tfae_have 1 → 2 := fun h ↦ h ▸ rfl
  tfae_have 2 → 3 := fun heq ↦ by rw [heq, symmDiff_self]; exact Set.finite_empty
  tfae_have 3 → 4 := NumberField.Set.hasDirichletDensity_of_finite
  tfae_have 4 → 1 := fun h4 ↦ by
    have h12 : F₂ ≤ F₁ := by
      rw [← hnc₁, ← hnc₂, normalClosure_le_iff_hasDirichletDensity_sdiff_zero]
      exact h4.zero_of_subset fun _ hx ↦ Or.inl hx
    have h21 : F₁ ≤ F₂ := by
      rw [← hnc₁, ← hnc₂, normalClosure_le_iff_hasDirichletDensity_sdiff_zero]
      exact h4.zero_of_subset fun _ hx ↦ Or.inr hx
    exact le_antisymm h21 h12
  tfae_finish

/-- Normal intermediate fields of `M / K` are uniquely determined by their completely split prime
sets. -/
theorem eq_iff_splitCompletelyPrimeSet_eq (F₁ F₂ : IntermediateField K M)
    [Normal K F₁] [Normal K F₂] :
    F₁ = F₂ ↔ splitCompletelyPrimeSet K F₁ = splitCompletelyPrimeSet K F₂ :=
  (eq_of_normal_tfae F₁ F₂).out 1 2

/-- Normal intermediate fields of `M / K` are uniquely determined by their completely split prime
sets up to finite exceptions. -/
theorem eq_iff_finite_symmDiff_splitCompletelyPrimeSet (F₁ F₂ : IntermediateField K M)
    [Normal K F₁] [Normal K F₂] :
    F₁ = F₂ ↔ (splitCompletelyPrimeSet K F₁ ∆ splitCompletelyPrimeSet K F₂).Finite :=
  (eq_of_normal_tfae F₁ F₂).out 1 3

/-- Normal intermediate fields of `M / K` are uniquely determined by their completely split prime
sets up to sets of Dirichlet density zero. -/
theorem eq_iff_hasDirichletDensity_symmDiff_zero (F₁ F₂ : IntermediateField K M)
    [Normal K F₁] [Normal K F₂] :
    F₁ = F₂ ↔ NumberField.Set.HasDirichletDensity
      (splitCompletelyPrimeSet K F₁ ∆ splitCompletelyPrimeSet K F₂) 0 :=
  (eq_of_normal_tfae F₁ F₂).out 1 4

/-! ### Non-normal sharpness witnesses for Bauer's theorem -/

/-- **General non-normal failure of Bauer's reverse implication**: if `E / K` is a non-normal
intermediate field of `M / K`, there exists `σ : M ≃ₐ[K] M` such that `¬ E.map σ ≤ E` while
`degreeOnePrimeSet K E \ degreeOnePrimeSet K (E.map σ) = ∅`. -/
theorem exists_map_not_le_and_sdiff_degreeOnePrimeSet_eq_empty_of_not_normal
    {E : IntermediateField K M} (hE : ¬ Normal K E) :
    ∃ σ : M ≃ₐ[K] M, ¬ E.map (σ : M →ₐ[K] M) ≤ E ∧
      degreeOnePrimeSet K E \ degreeOnePrimeSet K ↥(E.map (σ : M →ₐ[K] M)) = ∅ := by
  have hnotall : ¬ ∀ σ : M ≃ₐ[K] M, E.map (σ : M →ₐ[K] M) = E :=
    mt E.normal_iff_forall_map_eq'.mpr hE
  push Not at hnotall
  obtain ⟨σ, hσne⟩ := hnotall
  refine ⟨σ, fun hle ↦ hσne ?_, ?_⟩
  · exact eq_of_le_of_finrank_eq hle (E.equivMap (σ : M →ₐ[K] M)).toLinearEquiv.finrank_eq.symm
  · rw [degreeOnePrimeSet_map_algEquiv, Set.sdiff_self]

end BauerInclusion

/-- **Explicit cubic splitting-field witness (`X ^ 3 - 2` over `ℚ`)**: in the degree-`6` splitting
field `M` of `X ^ 3 - 2` over `ℚ`, there exist two distinct degree-`3` intermediate fields `E₁, E₂`
satisfying `degreeOnePrimeSet ℚ E₁ = degreeOnePrimeSet ℚ E₂` and
`HasNaturalDensity (degreeOnePrimeSet ℚ E₁) (2 / 3)` while `¬ E₂ ≤ E₁`, demonstrating the strict
necessity of normality of the target field in Bauer's inclusion theorem. -/
theorem exists_cubic_splittingField_degreeOnePrimeSet_eq_not_le :
    let M := (Polynomial.X ^ 3 - 2 : Polynomial ℚ).SplittingField
    Module.finrank ℚ M = 6 ∧
    ∃ E₁ E₂ : IntermediateField ℚ M,
      Module.finrank ℚ E₁ = 3 ∧
      Module.finrank ℚ E₂ = 3 ∧
      degreeOnePrimeSet ℚ E₁ = degreeOnePrimeSet ℚ E₂ ∧
      NumberField.Set.HasNaturalDensity (degreeOnePrimeSet ℚ E₁) (2 / 3) ∧
      ¬ E₂ ≤ E₁ := by
  let f : Polynomial ℚ := Polynomial.X ^ 3 - 2
  let M := f.SplittingField
  let _ : IsGalois ℚ M :=
    IsGalois.of_separable_splitting_field TauCeti.irreducible_X_pow_three_sub_two.separable
  have hdegM : Module.finrank ℚ M = 6 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact TauCeti.natCard_gal_X_pow_three_sub_two
  refine ⟨hdegM, ?_⟩
  have hsep : f.Separable := TauCeti.irreducible_X_pow_three_sub_two.separable
  have hcard : Fintype.card (f.rootSet M) = 3 := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (Polynomial.SplittingField.splits f)]
    dsimp [f]; compute_degree; norm_num
  obtain ⟨⟨b, hb⟩⟩ : Nonempty (f.rootSet M) :=
    Fintype.card_pos_iff.mp (by rw [hcard]; norm_num)
  let E₁ : IntermediateField ℚ M := ℚ⟮b⟯
  have hmin : minpoly ℚ b = f :=
    (minpoly.eq_of_irreducible_of_monic TauCeti.irreducible_X_pow_three_sub_two
      (Polynomial.mem_rootSet.mp hb).2 (by monicity!)).symm
  have hdegE₁ : Module.finrank ℚ E₁ = 3 := by
    have hdegf : f.natDegree = 3 := by dsimp [f]; compute_degree!
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral b), hmin, hdegf]
  have hnc_top : normalClosure ℚ E₁ M = ⊤ := by
    rw [TauCeti.normalClosure_adjoin_simple_eq_adjoin_rootSet (Algebra.IsIntegral.isIntegral b),
      hmin]
    exact ((isSplittingField_iff_intermediateField (p := f) (K := ℚ) (L := M)).mp inferInstance).2
  have hnotNorm : ¬ Normal ℚ E₁ := fun hN ↦ by
    have heq : normalClosure ℚ E₁ M = E₁ := normalClosure_of_normal E₁
    rw [hnc_top] at heq
    have htopdeg : Module.finrank ℚ (⊤ : IntermediateField ℚ M) = 6 := by
      rw [IntermediateField.topEquiv.toLinearEquiv.finrank_eq, hdegM]
    rw [heq, hdegE₁] at htopdeg; omega
  obtain ⟨σ, hnotle, -⟩ :=
    exists_map_not_le_and_sdiff_degreeOnePrimeSet_eq_empty_of_not_normal hnotNorm
  let E₂ : IntermediateField ℚ M := E₁.map (σ : M →ₐ[ℚ] M)
  have hdegE₂ : Module.finrank ℚ E₂ = 3 := by
    rw [← (E₁.equivMap (σ : M →ₐ[ℚ] M)).toLinearEquiv.finrank_eq, hdegE₁]
  let H := E₁.fixingSubgroup
  have hcardH : Nat.card H = 2 := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    have hmul := Module.finrank_mul_finrank ℚ E₁ M
    rw [hdegE₁, hdegM] at hmul; omega
  have hidxN : (Subgroup.normalizer (H : Set (M ≃ₐ[ℚ] M))).index = 3 := by
    have h1 := H.ncard_orbit_mul_relIndex_normalizer
    rw [← H.index_normalizer_eq_ncard_orbit, index_fixingSubgroup_eq_finrank E₁, hdegE₁] at h1
    rcases (Nat.dvd_prime Nat.prime_three).mp ⟨_, h1.symm⟩ with h1' | h3'
    · exfalso
      have hHnorm : H.Normal := Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp h1')
      exact hnotNorm ((normal_iff_fixingSubgroup_normal E₁).mpr hHnorm)
    · exact h3'
  have hncard4 : H.conjUnion.ncard = 4 := by
    have h := Subgroup.ncard_conjUnion_eq_one_add_index_normalizer_mul_of_prime
      (hcardH ▸ Nat.prime_two)
    rw [hidxN, hcardH] at h; omega
  have hdens : NumberField.Set.HasNaturalDensity (degreeOnePrimeSet ℚ E₁) (2 / 3) := by
    have hnat := hasNaturalDensity_degreeOnePrimeSet E₁
    have hcardG : Nat.card (M ≃ₐ[ℚ] M) = 6 := IsGalois.card_aut_eq_finrank ℚ M ▸ hdegM
    have hval : ((H.conjUnion.ncard : ℝ) / (Nat.card (M ≃ₐ[ℚ] M) : ℝ)) = 2 / 3 := by
      rw [hncard4, hcardG]; norm_num
    rwa [hval] at hnat
  exact ⟨E₁, E₂, hdegE₁, hdegE₂, (degreeOnePrimeSet_map_algEquiv E₁ σ).symm, hdens, hnotle⟩

end NumberField.Chebotarev
