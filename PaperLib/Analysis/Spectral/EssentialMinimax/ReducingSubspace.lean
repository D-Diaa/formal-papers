/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.EssentialMinimax.UpperMinimax
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Orthogonal Reducing-Subspace Splitting of Spectra and Eigenvalue Counts

Uses Mathlib's canonical unitary equivalence
`U.orthogonalDecomposition : H ≃ₗᵢ[ℂ] WithLp 2 (U × Uᗮ)` for closed reducing subspaces `U` of
bounded self-adjoint operators `T : H →L[ℂ] H` to establish exact splitting of `spectrum`,
`essentialSpectrum`, `essentialInf`, `essentialSup`, eigenspace dimensions,
`eigenvalueCountBelow`, and `eigenvalueCountAbove`.

## Main declarations

* `ContinuousLinearMap.invariant_orthogonal_of_isSelfAdjoint`
* `ContinuousLinearMap.conj_restrict_eq_withLpProdMap`
* `ContinuousLinearMap.spectrum_eq_union_restrict`
* `ContinuousLinearMap.essentialSpectrum_eq_union_restrict`
* `ContinuousLinearMap.realEssentialSpectrum_eq_union_restrict`
* `ContinuousLinearMap.essentialInf_eq_min_restrict`
* `ContinuousLinearMap.essentialSup_eq_max_restrict`
* `ContinuousLinearMap.finrank_ker_eq_add_restrict`
* `ContinuousLinearMap.eigenvalueCountBelow_eq_add_restrict`
* `ContinuousLinearMap.eigenvalueCountAbove_eq_add_restrict`
-/

public section

noncomputable section

open Filter Set Submodule Function
open scoped Topology ENNReal NNReal InnerProductSpace lp

namespace ContinuousLinearMap

section ReducingSubspaceSplit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `U` reduces self-adjoint `T`, then `Uᗮ` is also `T`-invariant. -/
theorem invariant_orthogonal_of_isSelfAdjoint {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {U : Submodule ℂ H} (hU : ∀ x ∈ U, T x ∈ U) : ∀ x ∈ Uᗮ, T x ∈ Uᗮ :=
  ((isSelfAdjoint_iff_isSymmetric.mp hT).isReducing_iff_mem_invtSubmodule U).mpr hU
    |>.orthogonal_mem_invtSubmodule

/-- Conjugating `T` by `U.orthogonalDecomposition` produces the orthogonal block sum
`(T.restrict hU).withLpProdMap 2 (T.restrict hUᗮ)`. -/
theorem conj_restrict_eq_withLpProdMap {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {U : Submodule ℂ H} [CompleteSpace U] (hU : ∀ x ∈ U, T x ∈ U) :
    U.orthogonalDecomposition.conjStarAlgEquiv T =
      (T.restrict hU).withLpProdMap 2
        (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) := by
  have : CompleteSpace Uᗮ := U.isClosed_orthogonal.completeSpace_coe
  ext p
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply, comp_apply, withLpProdMap_apply]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
  · have h1 := U.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T p.fst, hU p.fst p.fst.2⟩
    have h2 : U.orthogonalProjectionOnto (T p.snd) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
        (invariant_orthogonal_of_isSelfAdjoint hT hU p.snd p.snd.2)
    simp [Submodule.orthogonalDecomposition_apply, Submodule.orthogonalDecomposition_symm_apply,
      h1, h2]
    rfl
  · have h1 : Uᗮ.orthogonalProjectionOnto (T p.fst) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
        ((Submodule.orthogonal_orthogonal U).ge (hU p.fst p.fst.2))
    have h2 := Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨T p.snd, invariant_orthogonal_of_isSelfAdjoint hT hU p.snd p.snd.2⟩
    simp [Submodule.orthogonalDecomposition_apply, Submodule.orthogonalDecomposition_symm_apply,
      h1, h2]
    rfl

private def lpInl (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] :
    E₁ →L[ℂ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℂ E₁ E₂

private def lpInr (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] :
    E₂ →L[ℂ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℂ E₁ E₂

private def lpFst (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] :
    WithLp 2 (E₁ × E₂) →L[ℂ] E₁ :=
  WithLp.fstL 2 ℂ E₁ E₂

private def lpSnd (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] :
    WithLp 2 (E₁ × E₂) →L[ℂ] E₂ :=
  WithLp.sndL 2 ℂ E₁ E₂

private lemma isUnit_withLpProdMap_gen_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (A : E₁ →L[ℂ] E₁) (B : E₂ →L[ℂ] E₂) :
    IsUnit (A.withLpProdMap 2 B) ↔ IsUnit A ∧ IsUnit B :=
  isUnit_withLpProdMap_iff

private lemma isCompactOperator_withLpProdMap_self {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {K₁ : E₁ →L[ℂ] E₁} {K₂ : E₂ →L[ℂ] E₂}
    (h1 : IsCompactOperator K₁) (h2 : IsCompactOperator K₂) :
    IsCompactOperator (K₁.withLpProdMap 2 K₂) := by
  have hfac : K₁.withLpProdMap 2 K₂ =
      lpInl E₁ E₂ ∘L K₁ ∘L lpFst E₁ E₂ + lpInr E₁ E₂ ∘L K₂ ∘L lpSnd E₁ E₂ := by
    ext x; refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp [lpInl, lpInr, lpFst, lpSnd]
  rw [hfac]
  exact ((h1.comp_clm (lpFst E₁ E₂)).clm_comp (lpInl E₁ E₂)).add
    ((h2.comp_clm (lpSnd E₁ E₂)).clm_comp (lpInr E₁ E₂))

private lemma isFredholm_withLpProdMap_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    (A : E₁ →L[ℂ] E₁) (B : E₂ →L[ℂ] E₂) :
    (A.withLpProdMap 2 B).IsFredholm ↔ A.IsFredholm ∧ B.IsFredholm := by
  constructor
  · intro hF
    obtain ⟨S, hSA, hAS⟩ := (TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one).mp hF
    refine ⟨TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one.mpr
        ⟨lpFst E₁ E₂ ∘L S ∘L lpInl E₁ E₂, ?_, ?_⟩,
      TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one.mpr
        ⟨lpSnd E₁ E₂ ∘L S ∘L lpInr E₁ E₂, ?_, ?_⟩⟩
    · have h : (lpFst E₁ E₂ ∘L S ∘L lpInl E₁ E₂).comp A - 1 =
          lpFst E₁ E₂ ∘L (S.comp (A.withLpProdMap 2 B) - 1) ∘L lpInl E₁ E₂ := by
        ext x; simp [lpFst, lpInl]
      exact h ▸ (hSA.comp_clm (lpInl E₁ E₂)).clm_comp (lpFst E₁ E₂)
    · have h : A.comp (lpFst E₁ E₂ ∘L S ∘L lpInl E₁ E₂) - 1 =
          lpFst E₁ E₂ ∘L ((A.withLpProdMap 2 B).comp S - 1) ∘L lpInl E₁ E₂ := by
        ext x; simp [lpFst, lpInl]
      exact h ▸ (hAS.comp_clm (lpInl E₁ E₂)).clm_comp (lpFst E₁ E₂)
    · have h : (lpSnd E₁ E₂ ∘L S ∘L lpInr E₁ E₂).comp B - 1 =
          lpSnd E₁ E₂ ∘L (S.comp (A.withLpProdMap 2 B) - 1) ∘L lpInr E₁ E₂ := by
        ext x; simp [lpSnd, lpInr]
      exact h ▸ (hSA.comp_clm (lpInr E₁ E₂)).clm_comp (lpSnd E₁ E₂)
    · have h : B.comp (lpSnd E₁ E₂ ∘L S ∘L lpInr E₁ E₂) - 1 =
          lpSnd E₁ E₂ ∘L ((A.withLpProdMap 2 B).comp S - 1) ∘L lpInr E₁ E₂ := by
        ext x; simp [lpSnd, lpInr]
      exact h ▸ (hAS.comp_clm (lpInr E₁ E₂)).clm_comp (lpSnd E₁ E₂)
  · rintro ⟨hA, hB⟩
    obtain ⟨S1, hS1A, hAS1⟩ :=
      (TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one).mp hA
    obtain ⟨S2, hS2B, hBS2⟩ :=
      (TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one).mp hB
    refine TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one.mpr
      ⟨S1.withLpProdMap 2 S2, ?_, ?_⟩
    · have h : (S1.withLpProdMap 2 S2).comp (A.withLpProdMap 2 B) - 1 =
          (S1.comp A - 1).withLpProdMap 2 (S2.comp B - 1) := by
        ext x; refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp
      exact h ▸ isCompactOperator_withLpProdMap_self hS1A hS2B
    · have h : (A.withLpProdMap 2 B).comp (S1.withLpProdMap 2 S2) - 1 =
          (A.comp S1 - 1).withLpProdMap 2 (B.comp S2 - 1) := by
        ext x; refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp
      exact h ▸ isCompactOperator_withLpProdMap_self hAS1 hBS2

private lemma withLpProdMap_sub_smul_one {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (A : E₁ →L[ℂ] E₁) (B : E₂ →L[ℂ] E₂) (μ : ℂ) :
    A.withLpProdMap 2 B - μ • (1 : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂)) =
      (A - μ • (1 : E₁ →L[ℂ] E₁)).withLpProdMap 2 (B - μ • (1 : E₂ →L[ℂ] E₂)) := by
  ext x; refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp [sub_apply, smul_apply]

private lemma isUnit_sub_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (μ : ℂ) :
    IsUnit (A - μ • (1 : E →L[ℂ] E)) ↔ IsUnit (μ • (1 : E →L[ℂ] E) - A) := by
  rw [← IsUnit.neg_iff, neg_sub]

/-- The spectrum of self-adjoint `T` splits across a closed reducing subspace `U` and `Uᗮ`. -/
theorem spectrum_eq_union_restrict {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {U : Submodule ℂ H} [CompleteSpace U] (hU : ∀ x ∈ U, T x ∈ U) :
    spectrum ℂ T = spectrum ℂ (T.restrict hU) ∪
      spectrum ℂ (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) := by
  let e := U.orthogonalDecomposition
  have hspec_conj : spectrum ℂ (e.conjStarAlgEquiv T) = spectrum ℂ T :=
    AlgEquiv.spectrum_eq e.conjStarAlgEquiv.toAlgEquiv T
  rw [← hspec_conj, conj_restrict_eq_withLpProdMap hT hU]
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_union,
    ← not_and_or, not_iff_not]
  rw [show μ • (1 : WithLp 2 (U × Uᗮ) →L[ℂ] WithLp 2 (U × Uᗮ)) -
      (T.restrict hU).withLpProdMap 2 (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) =
      -((T.restrict hU).withLpProdMap 2 (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) -
        μ • (1 : WithLp 2 (U × Uᗮ) →L[ℂ] WithLp 2 (U × Uᗮ))) by abel,
    IsUnit.neg_iff, withLpProdMap_sub_smul_one, isUnit_withLpProdMap_gen_iff,
    isUnit_sub_smul_iff, isUnit_sub_smul_iff]

/-- The essential spectrum of self-adjoint `T` splits across a closed reducing subspace `U` and
`Uᗮ`. -/
theorem essentialSpectrum_eq_union_restrict {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {U : Submodule ℂ H} [CompleteSpace U] (hU : ∀ x ∈ U, T x ∈ U) :
    essentialSpectrum ℂ T = essentialSpectrum ℂ (T.restrict hU) ∪
      essentialSpectrum ℂ (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) := by
  let e := U.orthogonalDecomposition
  have hess_conj := essentialSpectrum_conj e T
  rw [← hess_conj, conj_restrict_eq_withLpProdMap hT hU]
  ext μ
  simp only [mem_essentialSpectrum_iff, Set.mem_union, ← not_and_or,
    withLpProdMap_sub_smul_one, isFredholm_withLpProdMap_iff]

/-- The real essential spectrum of self-adjoint `T` splits across a closed reducing subspace `U`
and `Uᗮ`. -/
theorem realEssentialSpectrum_eq_union_restrict {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {U : Submodule ℂ H} [CompleteSpace U] (hU : ∀ x ∈ U, T x ∈ U) :
    realEssentialSpectrum T = realEssentialSpectrum (T.restrict hU) ∪
      realEssentialSpectrum (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) := by
  ext x; simp only [mem_realEssentialSpectrum_iff, Set.mem_union,
    essentialSpectrum_eq_union_restrict hT hU]

/-- `essentialInf T = min (essentialInf T|_U) (essentialInf T|_{Uᗮ})` when both `U` and `Uᗮ`
are infinite-dimensional. -/
theorem essentialInf_eq_min_restrict {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {U : Submodule ℂ H} [CompleteSpace U] (hU : ∀ x ∈ U, T x ∈ U)
    (hU_inf : ¬ FiniteDimensional ℂ U) (hUperp_inf : ¬ FiniteDimensional ℂ Uᗮ) :
    essentialInf T = min (essentialInf (T.restrict hU))
      (essentialInf (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU))) := by
  have hT_U : IsSelfAdjoint (T.restrict hU) :=
    isSelfAdjoint_iff_isSymmetric.mpr ((isSelfAdjoint_iff_isSymmetric.mp hT).restrict_invariant hU)
  have hT_Up : IsSelfAdjoint (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) :=
    isSelfAdjoint_iff_isSymmetric.mpr ((isSelfAdjoint_iff_isSymmetric.mp hT).restrict_invariant
      (invariant_orthogonal_of_isSelfAdjoint hT hU))
  have hH_inf : ¬ FiniteDimensional ℂ H := fun _ ↦ hU_inf inferInstance
  have hmin1 := (isLeast_realEssentialSpectrum_essentialInf hU_inf hT_U).1
  have hmin2 := (isLeast_realEssentialSpectrum_essentialInf hUperp_inf hT_Up).1
  have hminT := isLeast_realEssentialSpectrum_essentialInf hH_inf hT
  refine le_antisymm (le_min ?_ ?_) ?_
  · exact hminT.2 (by rw [realEssentialSpectrum_eq_union_restrict hT hU]; exact Or.inl hmin1)
  · exact hminT.2 (by rw [realEssentialSpectrum_eq_union_restrict hT hU]; exact Or.inr hmin2)
  · simp only [essentialInf_def]
    refine le_csInf (realEssentialSpectrum_nonempty hH_inf hT) ?_
    rw [realEssentialSpectrum_eq_union_restrict hT hU]
    rintro x (hx | hx)
    · exact (min_le_left _ _).trans (csInf_le (bddBelow_realEssentialSpectrum _) hx)
    · exact (min_le_right _ _).trans (csInf_le (bddBelow_realEssentialSpectrum _) hx)

/-- `essentialSup T = max (essentialSup T|_U) (essentialSup T|_{Uᗮ})` when both `U` and `Uᗮ`
are infinite-dimensional. -/
theorem essentialSup_eq_max_restrict {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {U : Submodule ℂ H} [CompleteSpace U] (hU : ∀ x ∈ U, T x ∈ U)
    (hU_inf : ¬ FiniteDimensional ℂ U) (hUperp_inf : ¬ FiniteDimensional ℂ Uᗮ) :
    essentialSup T = max (essentialSup (T.restrict hU))
      (essentialSup (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU))) := by
  have hT_U : IsSelfAdjoint (T.restrict hU) :=
    isSelfAdjoint_iff_isSymmetric.mpr ((isSelfAdjoint_iff_isSymmetric.mp hT).restrict_invariant hU)
  have hT_Up : IsSelfAdjoint (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) :=
    isSelfAdjoint_iff_isSymmetric.mpr ((isSelfAdjoint_iff_isSymmetric.mp hT).restrict_invariant
      (invariant_orthogonal_of_isSelfAdjoint hT hU))
  have hH_inf : ¬ FiniteDimensional ℂ H := fun _ ↦ hU_inf inferInstance
  have hmax1 := (isGreatest_realEssentialSpectrum_essentialSup hU_inf hT_U).1
  have hmax2 := (isGreatest_realEssentialSpectrum_essentialSup hUperp_inf hT_Up).1
  have hmaxT := isGreatest_realEssentialSpectrum_essentialSup hH_inf hT
  refine le_antisymm ?_ (max_le ?_ ?_)
  · simp only [essentialSup_def]
    refine csSup_le (realEssentialSpectrum_nonempty hH_inf hT) ?_
    rw [realEssentialSpectrum_eq_union_restrict hT hU]
    rintro x (hx | hx)
    · exact (le_csSup (bddAbove_realEssentialSpectrum _) hx).trans (le_max_left _ _)
    · exact (le_csSup (bddAbove_realEssentialSpectrum _) hx).trans (le_max_right _ _)
  · exact hmaxT.2 (by rw [realEssentialSpectrum_eq_union_restrict hT hU]; exact Or.inl hmax1)
  · exact hmaxT.2 (by rw [realEssentialSpectrum_eq_union_restrict hT hU]; exact Or.inr hmax2)

/-- Eigenspace multiplicity splits additively across a closed reducing subspace `U` and `Uᗮ`
whenever `(T - μ • 1).ker` is finite-dimensional. -/
theorem finrank_ker_eq_add_restrict {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {U : Submodule ℂ H} [CompleteSpace U] (hU : ∀ x ∈ U, T x ∈ U) (μ : ℂ)
    (hfin : FiniteDimensional ℂ (T - μ • (1 : H →L[ℂ] H)).ker) :
    Module.finrank ℂ (T - μ • (1 : H →L[ℂ] H)).ker =
      Module.finrank ℂ ((T.restrict hU) - μ • (1 : U →L[ℂ] U)).ker +
        Module.finrank ℂ ((T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) -
          μ • (1 : Uᗮ →L[ℂ] Uᗮ)).ker := by
  let hUp := invariant_orthogonal_of_isSelfAdjoint hT hU
  let e := U.orthogonalDecomposition
  have hmap_e (x : H) :
      ((e.conjStarAlgEquiv T) - μ • (1 : WithLp 2 (U × Uᗮ) →L[ℂ] WithLp 2 (U × Uᗮ))) (e x) =
        e ((T - μ • (1 : H →L[ℂ] H)) x) := by
    simp [sub_apply, smul_apply]
  have hmap_esymm (y : WithLp 2 (U × Uᗮ)) :
      (T - μ • (1 : H →L[ℂ] H)) (e.symm y) =
        e.symm (((e.conjStarAlgEquiv T) -
          μ • (1 : WithLp 2 (U × Uᗮ) →L[ℂ] WithLp 2 (U × Uᗮ))) y) := by
    simp [sub_apply, smul_apply]
  have hker_conj : (T - μ • (1 : H →L[ℂ] H)).ker ≃ₗ[ℂ]
      ((e.conjStarAlgEquiv T) - μ • (1 : WithLp 2 (U × Uᗮ) →L[ℂ] WithLp 2 (U × Uᗮ))).ker :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, LinearMap.mem_ker.mpr (by
        have hx0 : (T - μ • (1 : H →L[ℂ] H)) x = 0 := LinearMap.mem_ker.mp hx
        change ((e.conjStarAlgEquiv T) -
          μ • (1 : WithLp 2 (U × Uᗮ) →L[ℂ] WithLp 2 (U × Uᗮ))) (e x) = 0
        rw [hmap_e, hx0, map_zero])⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, LinearMap.mem_ker.mpr (by
        have hy0 : ((e.conjStarAlgEquiv T) -
            μ • (1 : WithLp 2 (U × Uᗮ) →L[ℂ] WithLp 2 (U × Uᗮ))) y = 0 :=
          LinearMap.mem_ker.mp hy
        change (T - μ • (1 : H →L[ℂ] H)) (e.symm y) = 0
        rw [hmap_esymm, hy0, map_zero])⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  have hker_prod : ((T.restrict hU).withLpProdMap 2 (T.restrict hUp) -
        μ • (1 : WithLp 2 (U × Uᗮ) →L[ℂ] WithLp 2 (U × Uᗮ))).ker ≃ₗ[ℂ]
      ((T.restrict hU) - μ • (1 : U →L[ℂ] U)).ker ×
        ((T.restrict hUp) - μ • (1 : Uᗮ →L[ℂ] Uᗮ)).ker := by
    rw [withLpProdMap_sub_smul_one]
    exact
      { toFun := fun ⟨p, hp⟩ ↦
          (⟨p.fst, by
              have h := congrArg WithLp.fst (LinearMap.mem_ker.mp hp)
              simpa using h⟩,
            ⟨p.snd, by
              have h := congrArg WithLp.snd (LinearMap.mem_ker.mp hp)
              simpa using h⟩)
        invFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨WithLp.toLp 2 (u, v), by
          rw [LinearMap.mem_ker]
          refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
          · simpa using hu
          · simpa using hv⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨p, _⟩ ↦ Subtype.ext ((WithLp.ext_iff 2).2 (Prod.ext rfl rfl))
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hfin0 : Module.Finite ℂ (T - μ • (1 : H →L[ℂ] H)).ker := hfin
  have hfin_conj : Module.Finite ℂ
      ((e.conjStarAlgEquiv T) - μ • (1 : WithLp 2 (U × Uᗮ) →L[ℂ] WithLp 2 (U × Uᗮ))).ker :=
    Module.Finite.equiv hker_conj
  have hfin_blk : Module.Finite ℂ
      ((T.restrict hU).withLpProdMap 2 (T.restrict hUp) -
        μ • (1 : WithLp 2 (U × Uᗮ) →L[ℂ] WithLp 2 (U × Uᗮ))).ker :=
    conj_restrict_eq_withLpProdMap hT hU ▸ hfin_conj
  have hfin_prod : Module.Finite ℂ
      (((T.restrict hU) - μ • (1 : U →L[ℂ] U)).ker ×
        ((T.restrict hUp) - μ • (1 : Uᗮ →L[ℂ] Uᗮ)).ker) :=
    Module.Finite.equiv hker_prod
  have hfin1 : Module.Finite ℂ ((T.restrict hU) - μ • (1 : U →L[ℂ] U)).ker :=
    Module.Finite.of_surjective
      (f := LinearMap.fst ℂ ((T.restrict hU) - μ • (1 : U →L[ℂ] U)).ker
        ((T.restrict hUp) - μ • (1 : Uᗮ →L[ℂ] Uᗮ)).ker)
      Prod.fst_surjective
  have hfin2 : Module.Finite ℂ ((T.restrict hUp) - μ • (1 : Uᗮ →L[ℂ] Uᗮ)).ker :=
    Module.Finite.of_surjective
      (f := LinearMap.snd ℂ ((T.restrict hU) - μ • (1 : U →L[ℂ] U)).ker
        ((T.restrict hUp) - μ • (1 : Uᗮ →L[ℂ] Uᗮ)).ker)
      Prod.snd_surjective
  rw [hker_conj.finrank_eq, conj_restrict_eq_withLpProdMap hT hU, hker_prod.finrank_eq]
  exact Module.finrank_prod

/-- Additivity of `eigenvalueCountBelow` across a closed reducing subspace `U` and `Uᗮ` when
both restrictions share the same `essentialInf`. -/
theorem eigenvalueCountBelow_eq_add_restrict {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {U : Submodule ℂ H} [CompleteSpace U] (hU : ∀ x ∈ U, T x ∈ U)
    (hU_inf : ¬ FiniteDimensional ℂ U) (hUperp_inf : ¬ FiniteDimensional ℂ Uᗮ)
    (hSame : essentialInf (T.restrict hU) =
      essentialInf (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU))) :
    let hT_U : IsSelfAdjoint (T.restrict hU) :=
      isSelfAdjoint_iff_isSymmetric.mpr
        ((isSelfAdjoint_iff_isSymmetric.mp hT).restrict_invariant hU)
    let hT_Up : IsSelfAdjoint (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) :=
      isSelfAdjoint_iff_isSymmetric.mpr ((isSelfAdjoint_iff_isSymmetric.mp hT).restrict_invariant
        (invariant_orthogonal_of_isSelfAdjoint hT hU))
    eigenvalueCountBelow T hT =
      eigenvalueCountBelow (T.restrict hU) hT_U +
        eigenvalueCountBelow (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) hT_Up := by
  intro hT_U hT_Up
  have hH_inf : ¬ FiniteDimensional ℂ H := fun _ ↦ hU_inf inferInstance
  have hessT : essentialInf T = essentialInf (T.restrict hU) := by
    rw [essentialInf_eq_min_restrict hT hU hU_inf hUperp_inf, ← hSame, min_self]
  rw [eigenvalueCountBelow_eq_tsum_finrank_ker hH_inf hT,
    eigenvalueCountBelow_eq_tsum_finrank_ker hU_inf hT_U,
    eigenvalueCountBelow_eq_tsum_finrank_ker hUperp_inf hT_Up]
  classical
  have hker_zero_1 : ∀ μ : ℝ, μ ∈ discreteEigenvaluesBelow T →
      μ ∉ discreteEigenvaluesBelow (T.restrict hU) →
      Module.finrank ℂ ((T.restrict hU) - (μ : ℂ) • (1 : U →L[ℂ] U)).ker = 0 := fun μ hμ hn ↦ by
    have hbot : ((T.restrict hU) - (μ : ℂ) • (1 : U →L[ℂ] U)).ker = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      by_contra hv0
      apply hn
      have hμspec : (μ : ℂ) ∈ spectrum ℂ (T.restrict hU) := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; rintro ⟨u, hu⟩
        have hv' : ((T.restrict hU) - (μ : ℂ) • (1 : U →L[ℂ] U)) v = 0 := hv
        have h0 : (u : U →L[ℂ] U) v = 0 := by
          rw [hu, sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero]
          exact (sub_eq_zero.mp hv').symm
        have hinv : (↑u⁻¹ : U →L[ℂ] U) ((↑u : U →L[ℂ] U) v) = v :=
          congrArg (fun f : U →L[ℂ] U ↦ f v) u.inv_mul
        rw [h0, map_zero] at hinv
        exact hv0 hinv.symm
      have hμ_mem := mem_discreteEigenvaluesBelow_iff.mp hμ
      have hμness : (μ : ℂ) ∉ essentialSpectrum ℂ (T.restrict hU) := fun hess ↦
        (mem_discreteSpectrum_iff.mp (mem_realDiscreteSpectrum_iff.mp hμ_mem.1)).2
          (by rw [essentialSpectrum_eq_union_restrict hT hU]; exact Or.inl hess)
      exact mem_discreteEigenvaluesBelow_iff.mpr
        ⟨mem_realDiscreteSpectrum_iff.mpr (mem_discreteSpectrum_iff.mpr ⟨hμspec, hμness⟩),
          hessT ▸ hμ_mem.2⟩
    rw [hbot, finrank_bot]
  have hker_zero_2 : ∀ μ : ℝ, μ ∈ discreteEigenvaluesBelow T →
      μ ∉ discreteEigenvaluesBelow (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) →
      Module.finrank ℂ ((T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) -
        (μ : ℂ) • (1 : Uᗮ →L[ℂ] Uᗮ)).ker = 0 := fun μ hμ hn ↦ by
    have hbot : ((T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) -
        (μ : ℂ) • (1 : Uᗮ →L[ℂ] Uᗮ)).ker = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      by_contra hv0
      apply hn
      have hμspec : (μ : ℂ) ∈ spectrum ℂ
          (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; rintro ⟨u, hu⟩
        have hv' : ((T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) -
            (μ : ℂ) • (1 : Uᗮ →L[ℂ] Uᗮ)) v = 0 := hv
        have h0 : (u : Uᗮ →L[ℂ] Uᗮ) v = 0 := by
          rw [hu, sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero]
          exact (sub_eq_zero.mp hv').symm
        have hinv : (↑u⁻¹ : Uᗮ →L[ℂ] Uᗮ) ((↑u : Uᗮ →L[ℂ] Uᗮ) v) = v :=
          congrArg (fun f : Uᗮ →L[ℂ] Uᗮ ↦ f v) u.inv_mul
        rw [h0, map_zero] at hinv
        exact hv0 hinv.symm
      have hμ_mem := mem_discreteEigenvaluesBelow_iff.mp hμ
      have hμness : (μ : ℂ) ∉ essentialSpectrum ℂ
          (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) := fun hess ↦
        (mem_discreteSpectrum_iff.mp (mem_realDiscreteSpectrum_iff.mp hμ_mem.1)).2
          (by rw [essentialSpectrum_eq_union_restrict hT hU]; exact Or.inr hess)
      exact mem_discreteEigenvaluesBelow_iff.mpr
        ⟨mem_realDiscreteSpectrum_iff.mpr (mem_discreteSpectrum_iff.mpr ⟨hμspec, hμness⟩),
          by linarith [hμ_mem.2]⟩
    rw [hbot, finrank_bot]
  have hsub1 : discreteEigenvaluesBelow (T.restrict hU) ⊆ discreteEigenvaluesBelow T := by
    intro μ hμ
    rcases mem_discreteEigenvaluesBelow_iff.mp hμ with ⟨h1, h3⟩
    have h1' := mem_discreteSpectrum_iff.mp (mem_realDiscreteSpectrum_iff.mp h1)
    refine mem_discreteEigenvaluesBelow_iff.mpr ⟨mem_realDiscreteSpectrum_iff.mpr
      (mem_discreteSpectrum_iff.mpr ⟨?_, fun hess ↦ ?_⟩), hessT.symm ▸ h3⟩
    · rw [spectrum_eq_union_restrict hT hU]; exact Or.inl h1'.1
    · rw [essentialSpectrum_eq_union_restrict hT hU] at hess
      rcases hess with hess | hess
      · exact h1'.2 hess
      · have hle := (isLeast_realEssentialSpectrum_essentialInf hUperp_inf hT_Up).2
          (mem_realEssentialSpectrum_iff.mpr hess)
        linarith
  have hsub2 : discreteEigenvaluesBelow
      (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) ⊆
      discreteEigenvaluesBelow T := by
    intro μ hμ
    rcases mem_discreteEigenvaluesBelow_iff.mp hμ with ⟨h1, h3⟩
    have h1' := mem_discreteSpectrum_iff.mp (mem_realDiscreteSpectrum_iff.mp h1)
    refine mem_discreteEigenvaluesBelow_iff.mpr ⟨mem_realDiscreteSpectrum_iff.mpr
      (mem_discreteSpectrum_iff.mpr ⟨?_, fun hess ↦ ?_⟩), by linarith⟩
    · rw [spectrum_eq_union_restrict hT hU]; exact Or.inr h1'.1
    · rw [essentialSpectrum_eq_union_restrict hT hU] at hess
      rcases hess with hess | hess
      · have hle := (isLeast_realEssentialSpectrum_essentialInf hU_inf hT_U).2
          (mem_realEssentialSpectrum_iff.mpr hess)
        linarith
      · exact h1'.2 hess
  let f1 (μ : ℝ) : ℕ∞ :=
    if μ ∈ discreteEigenvaluesBelow (T.restrict hU) then
      (Module.finrank ℂ ((T.restrict hU) - (μ : ℂ) • (1 : U →L[ℂ] U)).ker : ℕ∞) else 0
  let f2 (μ : ℝ) : ℕ∞ :=
    if μ ∈ discreteEigenvaluesBelow (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) then
      (Module.finrank ℂ ((T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) -
        (μ : ℂ) • (1 : Uᗮ →L[ℂ] Uᗮ)).ker : ℕ∞) else 0
  have hts1 : (∑' μ : discreteEigenvaluesBelow (T.restrict hU),
      (Module.finrank ℂ ((T.restrict hU) - (μ.1 : ℂ) • (1 : U →L[ℂ] U)).ker : ℕ∞)) =
      ∑' μ : discreteEigenvaluesBelow T, f1 μ.1 := by
    have hs1 : Function.support f1 ⊆ discreteEigenvaluesBelow (T.restrict hU) := fun μ hμ ↦ by
      by_contra hnot; exact hμ (by simp only [f1, hnot, ↓reduceIte])
    have hL : (∑' μ : discreteEigenvaluesBelow (T.restrict hU),
        (Module.finrank ℂ ((T.restrict hU) - (μ.1 : ℂ) • (1 : U →L[ℂ] U)).ker : ℕ∞)) =
        ∑' μ : discreteEigenvaluesBelow (T.restrict hU), f1 μ.1 :=
      tsum_congr fun μ ↦ by simp only [f1, μ.2, ↓reduceIte]
    rw [hL, tsum_subtype_eq_of_support_subset hs1,
      ← tsum_subtype_eq_of_support_subset (hs1.trans hsub1)]
  have hts2 : (∑' μ : discreteEigenvaluesBelow
        (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)),
      (Module.finrank ℂ ((T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) -
        (μ.1 : ℂ) • (1 : Uᗮ →L[ℂ] Uᗮ)).ker : ℕ∞)) =
      ∑' μ : discreteEigenvaluesBelow T, f2 μ.1 := by
    have hs2 : Function.support f2 ⊆
        discreteEigenvaluesBelow (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) :=
      fun μ hμ ↦ by by_contra hnot; exact hμ (by simp only [f2, hnot, ↓reduceIte])
    have hL : (∑' μ : discreteEigenvaluesBelow
          (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)),
        (Module.finrank ℂ ((T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) -
          (μ.1 : ℂ) • (1 : Uᗮ →L[ℂ] Uᗮ)).ker : ℕ∞)) =
        ∑' μ : discreteEigenvaluesBelow
          (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)), f2 μ.1 :=
      tsum_congr fun μ ↦ by simp only [f2, μ.2, ↓reduceIte]
    rw [hL, tsum_subtype_eq_of_support_subset hs2,
      ← tsum_subtype_eq_of_support_subset (hs2.trans hsub2)]
  rw [hts1, hts2, ← tsum_add]
  refine tsum_congr fun μ ↦ ?_
  have hfinμ : FiniteDimensional ℂ (T - (μ.1 : ℂ) • (1 : H →L[ℂ] H)).ker :=
    finiteDimensional_ker_of_mem_realDiscreteSpectrum hT (mem_discreteEigenvaluesBelow_iff.mp μ.2).1
  rw [finrank_ker_eq_add_restrict hT hU (μ.1 : ℂ) hfinμ, Nat.cast_add]
  congr 1
  · by_cases hμ : μ.1 ∈ discreteEigenvaluesBelow (T.restrict hU)
    · simp only [f1, hμ, ↓reduceIte]
    · simp only [f1, hμ, ↓reduceIte, hker_zero_1 μ.1 μ.2 hμ, Nat.cast_zero]
  · by_cases hμ : μ.1 ∈
        discreteEigenvaluesBelow (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU))
    · simp only [f2, hμ, ↓reduceIte]
    · simp only [f2, hμ, ↓reduceIte, hker_zero_2 μ.1 μ.2 hμ, Nat.cast_zero]

private lemma eigenvalueCountBelow_congr_op {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T₁ T₂ : E →L[ℂ] E}
    (h₁ : IsSelfAdjoint T₁) (h₂ : IsSelfAdjoint T₂) (heq : T₁ = T₂) :
    eigenvalueCountBelow T₁ h₁ = eigenvalueCountBelow T₂ h₂ := by
  subst heq; rfl

/-- Additivity of `eigenvalueCountAbove` across a closed reducing subspace `U` and `Uᗮ` when
both restrictions share the same `essentialSup`. -/
theorem eigenvalueCountAbove_eq_add_restrict {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {U : Submodule ℂ H} [CompleteSpace U] (hU : ∀ x ∈ U, T x ∈ U)
    (hU_inf : ¬ FiniteDimensional ℂ U) (hUperp_inf : ¬ FiniteDimensional ℂ Uᗮ)
    (hSame : essentialSup (T.restrict hU) =
      essentialSup (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU))) :
    let hT_U : IsSelfAdjoint (T.restrict hU) :=
      isSelfAdjoint_iff_isSymmetric.mpr
        ((isSelfAdjoint_iff_isSymmetric.mp hT).restrict_invariant hU)
    let hT_Up : IsSelfAdjoint (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) :=
      isSelfAdjoint_iff_isSymmetric.mpr
        ((isSelfAdjoint_iff_isSymmetric.mp hT).restrict_invariant
          (invariant_orthogonal_of_isSelfAdjoint hT hU))
    eigenvalueCountAbove T hT =
      eigenvalueCountAbove (T.restrict hU) hT_U +
        eigenvalueCountAbove (T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) hT_Up := by
  intro hT_U hT_Up
  have hU_neg : ∀ x ∈ U, (-T) x ∈ U := fun x hx ↦ U.neg_mem (hU x hx)
  have h1 : (-T).restrict hU_neg = -(T.restrict hU) := by ext x; simp
  have h2 : (-T).restrict (invariant_orthogonal_of_isSelfAdjoint hT.neg hU_neg) =
      -(T.restrict (invariant_orthogonal_of_isSelfAdjoint hT hU)) := by ext x; simp
  have hSame_neg : essentialInf ((-T).restrict hU_neg) =
      essentialInf ((-T).restrict (invariant_orthogonal_of_isSelfAdjoint hT.neg hU_neg)) := by
    rw [h1, h2, essentialInf_neg, essentialInf_neg, hSame]
  have h := eigenvalueCountBelow_eq_add_restrict hT.neg hU_neg hU_inf hUperp_inf hSame_neg
  rw [eigenvalueCountAbove_def, eigenvalueCountAbove_def, eigenvalueCountAbove_def, h,
    eigenvalueCountBelow_congr_op _ hT_U.neg h1, eigenvalueCountBelow_congr_op _ hT_Up.neg h2]

end ReducingSubspaceSplit

end ContinuousLinearMap
