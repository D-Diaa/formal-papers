module

public import PaperLib.Analysis.OperatorTheory.NormAttaining.Characterization
public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Operator-Norm Closures of `𝒜𝒩` and `𝒜ℳ` and Canonical Positive Decompositions

This module characterizes the operator-norm closures `closure 𝒜𝒩` and `closure 𝒜ℳ` of the
absolutely norm-attaining and absolutely minimum-attaining bounded operators on complex Hilbert
spaces, proves their coincidence `closure 𝒜𝒩 = closure 𝒜ℳ`, and establishes uniqueness of the
canonical positive decomposition `T = α • 1 - K₁ + K₂`.

## Main declarations

In `PaperLib.ContinuousLinearMap`:
* Finite-dimensional membership:
  `mem_closure_isAbsolutelyNormAttaining_of_finiteDimensional`,
  `mem_closure_isAbsolutelyMinimumAttaining_of_finiteDimensional`.
* Positive closure 4-way TFAE and uniqueness:
  `IsPositive.mem_closure_isAbsolutelyNormAttaining_tfae`,
  `IsPositive.mem_closure_an_iff_mem_closure_am`,
  `IsPositive.mem_closure_an_iff_essentialSpectrum_eq_singleton`,
  `IsPositive.mem_closure_an_iff_subsingleton_essentialSpectrum`,
  `IsPositive.mem_closure_an_iff_exists_compact_sub_compact`,
  `eq_of_eq_smul_sub_add`.
* General Hilbert-space closure coincidence and modulus / Gram reductions:
  `closure_isAbsolutelyNormAttaining_eq_closure_isAbsolutelyMinimumAttaining`,
  `mem_closure_isAbsolutelyNormAttaining_iff_modulus`,
  `mem_closure_isAbsolutelyNormAttaining_iff_adjoint_comp_self`.

In `PaperLib`:
* Finite-rank and compact-operator membership:
  `PaperLib.LinearMap.HasFiniteRange.isAbsolutelyMinimumAttaining`,
  `PaperLib.IsCompactOperator.mem_closure_isAbsolutelyMinimumAttaining`.
-/

public section

open Filter Set Submodule Topology _root_.ContinuousLinearMap
open scoped InnerProduct InnerProductSpace NNReal

namespace PaperLib

namespace ContinuousLinearMap

/-! ### Section 1: Finite-dimensional and compact operator membership -/

section FiniteDimAndCompact

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- On a finite-dimensional Hilbert space, every bounded operator lies in the closure of
`𝒜𝒩(H₁, H₂)`. -/
theorem mem_closure_isAbsolutelyNormAttaining_of_finiteDimensional [FiniteDimensional 𝕜 H₁]
    (T : H₁ →L[𝕜] H₂) :
    T ∈ closure {S : H₁ →L[𝕜] H₂ | IsAbsolutelyNormAttaining S} :=
  subset_closure (isAbsolutelyNormAttaining_of_finiteDimensional T)

/-- On a finite-dimensional Hilbert space, every bounded operator lies in the closure of
`𝒜ℳ(H₁, H₂)`. -/
theorem mem_closure_isAbsolutelyMinimumAttaining_of_finiteDimensional [FiniteDimensional 𝕜 H₁]
    (T : H₁ →L[𝕜] H₂) :
    T ∈ closure {S : H₁ →L[𝕜] H₂ | IsAbsolutelyMinimumAttaining S} :=
  subset_closure (isAbsolutelyMinimumAttaining_of_finiteDimensional T)

end FiniteDimAndCompact

end ContinuousLinearMap

section FiniteRankAndCompact

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Every bounded finite-rank operator between Hilbert spaces is absolutely minimum-attaining. -/
theorem LinearMap.HasFiniteRange.isAbsolutelyMinimumAttaining {F : H₁ →L[𝕜] H₂}
    (hF : (F : H₁ →ₗ[𝕜] H₂).HasFiniteRange) :
    ContinuousLinearMap.IsAbsolutelyMinimumAttaining F := by
  rw [ContinuousLinearMap.isAbsolutelyMinimumAttaining_iff]
  intro M hMcl hMne
  have : CompleteSpace M := hMcl.completeSpace_coe
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
  by_cases hMfin : FiniteDimensional 𝕜 M
  · exact (ContinuousLinearMap.isAbsolutelyMinimumAttaining_of_finiteDimensional
      (F ∘L M.subtypeL)).isMinimumAttaining
  · have hFR : ((F ∘L M.subtypeL : M →L[𝕜] H₂) : M →ₗ[𝕜] H₂).HasFiniteRange :=
      hF.comp_right (M.subtypeL : M →ₗ[𝕜] H₁)
    have hker : (F ∘L M.subtypeL).ker ≠ ⊥ := by
      intro hbot
      have : FiniteDimensional 𝕜 (F ∘L M.subtypeL : M →ₗ[𝕜] H₂).range := .of_fg hFR
      exact hMfin (FiniteDimensional.of_injective (F ∘L M.subtypeL : M →ₗ[𝕜] H₂).rangeRestrict
        fun a b hab ↦ (LinearMap.ker_eq_bot.mp hbot) (congrArg Subtype.val hab))
    exact (ContinuousLinearMap.isMinimumAttaining_of_ker_ne_bot hker).2

end FiniteRankAndCompact

section CompactClosure

/-- Every compact operator between complex Hilbert spaces lies in the operator-norm closure of
`𝒜ℳ(H₁, H₂)`. -/
theorem IsCompactOperator.mem_closure_isAbsolutelyMinimumAttaining
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {K : H₁ →L[ℂ] H₂} (hK : IsCompactOperator K) :
    K ∈ closure {S : H₁ →L[ℂ] H₂ | ContinuousLinearMap.IsAbsolutelyMinimumAttaining S} := by
  obtain ⟨R, hR, hRK⟩ :=
    tendsto_singularValue_nhds_zero_iff.mp (IsCompactOperator.tendsto_singularValue hK)
  refine mem_closure_of_tendsto hRK (.of_forall fun n ↦ ?_)
  have : Module.Finite ℂ (LinearMap.range (R n : H₁ →ₗ[ℂ] H₂)) :=
    Module.rank_lt_aleph0_iff.mp ((hR n).trans_lt Cardinal.natCast_lt_aleph0)
  exact LinearMap.HasFiniteRange.isAbsolutelyMinimumAttaining (Module.Finite.iff_fg.mp this)

end CompactClosure

namespace ContinuousLinearMap

/-! ### Section 2: General Hilbert helpers for CFC, positive parts, and spectral truncations -/

section CFCHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance instCalkinCFC : ContinuousFunctionalCalculus ℂ (CalkinAlgebra ℂ H) IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus

private lemma isSelfAdjoint_real_smul_one_clm (c : ℝ) :
    IsSelfAdjoint ((c : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]

omit [CompleteSpace H] in
private lemma algebraMap_real_eq_smul (r : ℝ) :
    algebraMap ℝ (H →L[ℂ] H) r = (r : ℂ) • (1 : H →L[ℂ] H) := by
  rw [IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H), Algebra.algebraMap_eq_smul_one,
    Complex.coe_algebraMap]

private lemma calkinMk_eq_smul_of_essentialSpectrum_eq_singleton
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {α : ℝ} (hess : essentialSpectrum ℂ T = {(α : ℂ)}) :
    calkinMk ℂ H T = (α : ℂ) • (1 : CalkinAlgebra ℂ H) := by
  rw [← calkinStarAlgHom_apply]
  have hspec : spectrum ℂ (calkinStarAlgHom H T) ⊆ {(α : ℂ)} := by
    rw [calkinStarAlgHom_apply, ← essentialSpectrum_eq_spectrum_calkinMk, hess]
  have := hT.isStarNormal.map (calkinStarAlgHom H)
  have heq := CFC.eq_algebraMap_of_spectrum_subset_singleton (calkinStarAlgHom H T) (α : ℂ) hspec
  simpa [Algebra.algebraMap_eq_smul_one] using heq

private lemma isCompactOperator_posPart_and_negPart {A : H →L[ℂ] H}
    (hA : IsCompactOperator A) (hAsa : IsSelfAdjoint A) :
    IsCompactOperator (A⁺ : H →L[ℂ] H) ∧ IsCompactOperator (A⁻ : H →L[ℂ] H) := by
  have hA2_comp : IsCompactOperator (A * A) := hA.comp_clm A
  have hA2_0 : (0 : H →L[ℂ] H) ≤ A * A := by
    have h := star_mul_self_nonneg A
    rwa [hAsa.star_eq] at h
  have hsqrt : IsCompactOperator (CFC.sqrt (A * A) : H →L[ℂ] H) := by
    have hsq0 : (calkinMk ℂ H (CFC.sqrt (A * A))) * (calkinMk ℂ H (CFC.sqrt (A * A))) = 0 := by
      rw [← map_mul, CFC.sqrt_mul_sqrt_self (A * A) hA2_0, calkinMk_eq_zero_iff]
      exact hA2_comp
    have hsqrt_sa : IsSelfAdjoint (CFC.sqrt (A * A)) := (CFC.sqrt_nonneg (A * A)).isSelfAdjoint
    have hc_sa : IsSelfAdjoint (calkinMk ℂ H (CFC.sqrt (A * A))) := by
      rw [IsSelfAdjoint, star_calkinMk, hsqrt_sa.star_eq]
    have hstar0 : star (calkinMk ℂ H (CFC.sqrt (A * A))) *
        calkinMk ℂ H (CFC.sqrt (A * A)) = 0 := by
      rwa [hc_sa.star_eq]
    rw [← calkinMk_eq_zero_iff]
    exact IsProperStar.eq_zero_of_star_mul_self_eq_zero hstar0
  have habs : CFC.abs A = CFC.sqrt (A * A) := by
    rw [CFC.abs, hAsa.star_eq]
  have hpos_eq : (2 : ℂ) • (A⁺ : H →L[ℂ] H) = CFC.sqrt (A * A) + A := by
    have h1 := (CFC.abs_add_self A hAsa).symm
    have h2 : (2 : ℕ) • (A⁺ : H →L[ℂ] H) = (2 : ℂ) • (A⁺ : H →L[ℂ] H) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ 2 A⁺]; norm_num
    rw [← habs, ← h2]; exact h1
  have hneg_eq : (2 : ℂ) • (A⁻ : H →L[ℂ] H) = CFC.sqrt (A * A) - A := by
    have h1 := (CFC.abs_sub_self A hAsa).symm
    have h2 : (2 : ℕ) • (A⁻ : H →L[ℂ] H) = (2 : ℂ) • (A⁻ : H →L[ℂ] H) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ 2 A⁻]; norm_num
    rw [← habs, ← h2]; exact h1
  have hpos' : (A⁺ : H →L[ℂ] H) = (2 : ℂ)⁻¹ • (CFC.sqrt (A * A) + A) := by
    rw [← hpos_eq, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hneg' : (A⁻ : H →L[ℂ] H) = (2 : ℂ)⁻¹ • (CFC.sqrt (A * A) - A) := by
    rw [← hneg_eq, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  exact ⟨hpos' ▸ (hsqrt.add hA).smul _, hneg' ▸ (hsqrt.sub hA).smul _⟩

private lemma continuousOn_indicator_of_isClosed {S A B : Set ℝ}
    (hSA : IsClosed (S ∩ A)) (hSB : IsClosed (S ∩ B)) (hAB : ∀ x ∈ S, x ∈ A ↔ x ∉ B) :
    ContinuousOn (Set.indicator A (fun _ ↦ (1 : ℝ))) S := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_isClosed.mpr fun U _ ↦ ?_
  have hpre : S.domRestrict (Set.indicator A (fun _ ↦ (1 : ℝ))) ⁻¹' U =
      (if (1 : ℝ) ∈ U then Subtype.val ⁻¹' (S ∩ A) else ∅) ∪
      (if (0 : ℝ) ∈ U then Subtype.val ⁻¹' (S ∩ B) else ∅) := by
    ext x; simp only [Set.mem_preimage, Set.domRestrict_apply, Set.mem_union]
    by_cases hx : (x : ℝ) ∈ A
    · have hxB : (x : ℝ) ∉ B := (hAB x x.2).mp hx
      rw [Set.indicator_of_mem hx]; simp [hx, hxB]
    · have hxB : (x : ℝ) ∈ B := by_contra fun h ↦ hx ((hAB x x.2).mpr h)
      rw [Set.indicator_of_notMem hx]; simp [hx, hxB]
  rw [hpre]
  refine IsClosed.union ?_ ?_
  · split_ifs
    · exact hSA.preimage continuous_subtype_val
    · exact isClosed_empty
  · split_ifs
    · exact hSB.preimage continuous_subtype_val
    · exact isClosed_empty

private lemma exists_spectral_truncation_seq {K : H →L[ℂ] H}
    (hK : K.IsPositive) (hK_comp : IsCompactOperator K) :
    ∃ F : ℕ → H →L[ℂ] H,
      (∀ n, (F n).IsPositive) ∧
      (∀ n, (F n : H →ₗ[ℂ] H).HasFiniteRange) ∧
      (∀ n, F n ≤ K) ∧
      Tendsto F atTop (𝓝 K) ∧
      (∀ R : H →L[ℂ] H, Commute R K → ∀ n, Commute R (F n)) := by
  have hKsa : IsSelfAdjoint K := hK.isSelfAdjoint
  have hK0 : (0 : H →L[ℂ] H) ≤ K := nonneg_iff_isPositive.mpr hK
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let g : ℕ → ℝ → ℝ := fun n t ↦ max 0 (t - ε n)
  let F : ℕ → H →L[ℂ] H := fun n ↦ cfcₙ (g n) K
  have hg_cont : ∀ n, Continuous (g n) := fun n ↦ by fun_prop
  have hg0 : ∀ n, g n 0 = 0 := fun n ↦ by
    simp only [g, ε, zero_sub, max_eq_left_iff, neg_nonpos]; positivity
  refine ⟨F, fun n ↦ nonneg_iff_isPositive.mp (cfcₙ_nonneg fun t _ ↦ le_max_left _ _),
    fun n ↦ ?_, fun n ↦ ?_, ?_, fun R hR n ↦ (hR.symm.cfcₙ_real (g n)).symm⟩
  · have hεpos : 0 < ε n := by positivity
    have hεhalf : 0 < ε n / 2 := by positivity
    let S_set : Set ℝ := {μ : ℝ | μ ∈ spectrum ℝ K ∧ ε n ≤ μ}
    have hS_fin : S_set.Finite := by
      have hC : {z : ℂ | z ∈ spectrum ℂ K ∧ ε n ≤ ‖z‖}.Finite :=
        hK_comp.finite_spectrum_norm_ge hεpos
      refine (hC.preimage Complex.ofReal_injective.injOn).subset fun μ hμ ↦ ?_
      refine ⟨spectrum.algebraMap_mem ℂ hμ.1, ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (hεpos.le.trans hμ.2)]
      exact hμ.2
    let S : Finset ℝ := hS_fin.toFinset
    let T0_set : Set ℝ := {μ : ℝ | μ ∈ spectrum ℝ K ∧ ε n / 2 ≤ μ ∧ μ < ε n}
    have hT0_fin : T0_set.Finite := by
      have hC : {z : ℂ | z ∈ spectrum ℂ K ∧ ε n / 2 ≤ ‖z‖}.Finite :=
        hK_comp.finite_spectrum_norm_ge hεhalf
      refine (hC.preimage Complex.ofReal_injective.injOn).subset fun μ hμ ↦ ?_
      refine ⟨spectrum.algebraMap_mem ℂ hμ.1, ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (hεhalf.le.trans hμ.2.1)]
      exact hμ.2.1
    have hspec_closed : IsClosed (spectrum ℝ K) := spectrum.isClosed K
    have hbelow_closed : IsClosed (spectrum ℝ K ∩ Set.Iio (ε n)) := by
      have heq : spectrum ℝ K ∩ Set.Iio (ε n) =
          (spectrum ℝ K ∩ Set.Iic (ε n / 2)) ∪ T0_set := by
        ext μ; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Iic, Set.mem_union,
          T0_set, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hμ, hlt⟩
          rcases le_or_gt μ (ε n / 2) with hle | hgt
          · exact Or.inl ⟨hμ, hle⟩
          · exact Or.inr ⟨hμ, hgt.le, hlt⟩
        · rintro (⟨hμ, hle⟩ | ⟨hμ, _, hlt⟩)
          · exact ⟨hμ, hle.trans_lt (by linarith)⟩
          · exact ⟨hμ, hlt⟩
      rw [heq]
      exact (hspec_closed.inter isClosed_Iic).union hT0_fin.isClosed
    have hIci_closed : IsClosed (spectrum ℝ K ∩ Set.Ici (ε n)) :=
      hspec_closed.inter isClosed_Ici
    let ind : ℝ → ℝ := Set.indicator (Set.Ici (ε n)) (fun _ ↦ (1 : ℝ))
    have hind_cont : ContinuousOn ind (spectrum ℝ K) :=
      continuousOn_indicator_of_isClosed hIci_closed hbelow_closed fun x _ ↦
        Set.notMem_Iio.symm
    let P : H →L[ℂ] H := cfc ind K
    have hPF : P ∘L F n = F n := by
      change P * F n = F n
      rw [show F n = cfc (g n) K from
          cfcₙ_eq_cfc (hg_cont n).continuousOn (hg0 n),
        ← cfc_mul ind (g n) K hind_cont (hg_cont n).continuousOn]
      refine cfc_congr fun t _ ↦ ?_
      by_cases ht : ε n ≤ t
      · simp [ind, Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
      · simp [ind, Set.indicator_of_notMem (Set.notMem_Ici.mpr (not_le.mp ht)),
          g, sub_nonpos.mpr (not_le.mp ht).le]
    have hind_sum : ∀ t ∈ spectrum ℝ K,
        ind t = ∑ μ ∈ S, Set.indicator {μ} (fun _ ↦ (1 : ℝ)) t := by
      intro t ht
      by_cases hts : ε n ≤ t
      · have htS : t ∈ S := hS_fin.mem_toFinset.mpr ⟨ht, hts⟩
        rw [Finset.sum_eq_single t]
        · simp [ind, Set.indicator_of_mem (Set.mem_Ici.mpr hts)]
        · intro b _ hbt; simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hbt.symm)]
        · intro hcon; exact absurd htS hcon
      · rw [Finset.sum_eq_zero]
        · simp [ind, Set.indicator_of_notMem (Set.notMem_Ici.mpr (not_le.mp hts))]
        · intro b hb
          have hb_ge : ε n ≤ b := (hS_fin.mem_toFinset.mp hb).2
          have hne : t ≠ b := fun heq ↦ hts (heq ▸ hb_ge)
          simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
    have hiso_cont : ∀ μ ∈ S,
        ContinuousOn (Set.indicator ({μ} : Set ℝ) (fun _ ↦ (1 : ℝ))) (spectrum ℝ K) := by
      intro μ hμ
      have hμ_ge : ε n ≤ μ := (hS_fin.mem_toFinset.mp hμ).2
      have hμ_closed : IsClosed (spectrum ℝ K ∩ {μ}) := hspec_closed.inter isClosed_singleton
      have hcompl_closed : IsClosed (spectrum ℝ K ∩ ({μ} : Set ℝ)ᶜ) := by
        have heq : spectrum ℝ K ∩ ({μ} : Set ℝ)ᶜ =
            ((spectrum ℝ K ∩ Set.Iic (ε n / 2)) ∪ T0_set) ∪ (S.erase μ : Set ℝ) := by
          ext ν
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union,
            Set.mem_Iic, T0_set, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase]
          constructor
          · rintro ⟨hν, hne⟩
            rcases lt_or_ge ν (ε n) with hlt | hge
            · rcases le_or_gt ν (ε n / 2) with hle | hgt
              · exact Or.inl (Or.inl ⟨hν, hle⟩)
              · exact Or.inl (Or.inr ⟨hν, hgt.le, hlt⟩)
            · exact Or.inr ⟨hne, hS_fin.mem_toFinset.mpr ⟨hν, hge⟩⟩
          · rintro ((⟨hν, hle⟩ | ⟨hν, _, hlt⟩) | ⟨hne, hνS⟩)
            · exact ⟨hν, fun heq ↦ by linarith [heq ▸ hμ_ge]⟩
            · exact ⟨hν, fun heq ↦ by linarith [heq ▸ hμ_ge]⟩
            · exact ⟨(hS_fin.mem_toFinset.mp hνS).1, hne⟩
        rw [heq]
        exact ((hspec_closed.inter isClosed_Iic).union hT0_fin.isClosed).union
          (S.erase μ).finite_toSet.isClosed
      exact continuousOn_indicator_of_isClosed hμ_closed hcompl_closed fun _ _ ↦ not_not.symm
    have hP_eq : P = ∑ μ ∈ S, cfc (Set.indicator ({μ} : Set ℝ) (fun _ ↦ (1 : ℝ))) K := by
      dsimp only [P]
      have hsum_fun : (∑ μ ∈ S, Set.indicator ({μ} : Set ℝ) (fun _ ↦ (1 : ℝ))) =
          fun t ↦ ∑ μ ∈ S, Set.indicator ({μ} : Set ℝ) (fun _ ↦ (1 : ℝ)) t := by
        ext t; simp
      rw [cfc_congr (g := ∑ μ ∈ S, Set.indicator ({μ} : Set ℝ) (fun _ ↦ (1 : ℝ)))
          fun t ht ↦ by rw [hsum_fun]; exact hind_sum t ht,
        cfc_sum _ K S (fun μ hμ ↦ hiso_cont μ hμ)]
    have hP_fr : (P : H →ₗ[ℂ] H).HasFiniteRange := by
      have hrange : LinearMap.range (P : H →ₗ[ℂ] H) ≤
          ⨆ μ ∈ S, LinearMap.ker ((K - (μ : ℂ) • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) := by
        rw [hP_eq]
        rintro _ ⟨x, rfl⟩
        change (∑ μ ∈ S, cfc (Set.indicator ({μ} : Set ℝ) (fun _ ↦ (1 : ℝ))) K) x ∈ _
        rw [sum_apply]
        refine Submodule.sum_mem _ fun μ hμ ↦ Submodule.mem_iSup_of_mem μ
          (Submodule.mem_iSup_of_mem hμ ?_)
        have hmul0 : (K - (μ : ℂ) • (1 : H →L[ℂ] H)) ∘L
            cfc (Set.indicator ({μ} : Set ℝ) (fun _ ↦ (1 : ℝ))) K = 0 := by
          have hsub_eq : K - (μ : ℂ) • (1 : H →L[ℂ] H) = cfc (fun t : ℝ ↦ t - μ) K := by
            rw [cfc_sub (fun t : ℝ ↦ t) (fun _ ↦ μ) K continuousOn_id continuousOn_const,
              cfc_id' ℝ K, cfc_const μ K hKsa, algebraMap_real_eq_smul μ]
          change (K - (μ : ℂ) • (1 : H →L[ℂ] H)) *
            cfc (Set.indicator ({μ} : Set ℝ) (fun _ ↦ (1 : ℝ))) K = 0
          rw [hsub_eq, ← cfc_mul (fun t : ℝ ↦ t - μ) _ K (continuousOn_id.sub continuousOn_const)
            (hiso_cont μ hμ), ← cfc_zero K (R := ℝ)]
          refine cfc_congr fun t _ ↦ ?_
          by_cases ht : t = μ
          · simp [ht]
          · simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr ht)]
        exact DFunLike.congr_fun hmul0 x
      have hfin_each : ∀ μ ∈ S,
          FiniteDimensional ℂ ↥(LinearMap.ker ((K - (μ : ℂ) • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) := by
        intro μ hμ
        have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hεpos.trans_le
          (hS_fin.mem_toFinset.mp hμ).2).ne'
        have hfe := IsCompactOperator.finiteDimensional_eigenspace hK_comp hμ_ne
        have heq : LinearMap.ker ((K - (μ : ℂ) • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) =
            Module.End.eigenspace (K : Module.End ℂ H) (μ : ℂ) := by
          ext x; simp [sub_eq_zero]
        rwa [heq]
      have : FiniteDimensional ℂ
          ↥(⨆ μ ∈ S, LinearMap.ker ((K - (μ : ℂ) • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) := by
        classical
        suffices ∀ T : Finset ℝ,
            (∀ μ ∈ T, FiniteDimensional ℂ
              ↥(LinearMap.ker ((K - (μ : ℂ) • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H))) →
            FiniteDimensional ℂ
              ↥(⨆ μ ∈ T, LinearMap.ker ((K - (μ : ℂ) • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) from
          this S hfin_each
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          have hbot : (⨆ μ ∈ (∅ : Finset ℝ),
              LinearMap.ker ((K - (μ : ℂ) • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) = ⊥ := by simp
          rw [hbot]; infer_instance
        | @insert a s _ ih =>
          intro hs
          have := hs a (Finset.mem_insert_self a s)
          have := ih fun μ hμ ↦ hs μ (Finset.mem_insert_of_mem hμ)
          rw [Finset.iSup_insert]; infer_instance
      have : FiniteDimensional ℂ (LinearMap.range (P : H →ₗ[ℂ] H)) :=
        Submodule.finiteDimensional_of_le hrange
      exact Module.Finite.iff_fg.mp inferInstance
    rw [← hPF]
    exact hP_fr.comp_right (F n : H →ₗ[ℂ] H)
  · dsimp only [F]
    conv_rhs => rw [← cfcₙ_id ℝ K]
    refine (cfcₙ_le_iff (g n) id K (hg_cont n).continuousOn continuousOn_id
      (hg0 n) rfl hKsa).mpr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg K hK0 t ht
    change max 0 (t - ε n) ≤ t
    exact max_le ht0 (by linarith [show 0 < ε n by positivity])
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hdiff : K - F n = cfcₙ (fun t : ℝ ↦ t - g n t) K := by
      dsimp only [F]
      nth_rw 1 [← cfcₙ_id ℝ K]
      exact (cfcₙ_sub id (g n) K continuousOn_id rfl (hg_cont n).continuousOn (hg0 n)).symm
    rw [norm_sub_rev, hdiff]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg K hK0 t ht
    rw [Real.norm_eq_abs, abs_le]
    have hle : g n t ≤ t := max_le ht0 (by linarith [show 0 < ε n by positivity])
    have hge : t - ε n ≤ g n t := le_max_right _ _
    constructor <;> linarith [show 0 < ε n by positivity]

private lemma comp_eq_zero_of_le_of_comp_eq_zero {F K₁ K₂ : H →L[ℂ] H}
    (hF : F.IsPositive) (hK₁ : K₁.IsPositive) (hK₂ : K₂.IsPositive)
    (hFK : F ≤ K₁) (hK : K₁ ∘L K₂ = 0) : K₂ ∘L F = 0 := by
  have hK20 : (0 : H →L[ℂ] H) ≤ K₂ := nonneg_iff_isPositive.mpr hK₂
  have hconj := (CFC.sqrt_nonneg K₂).isSelfAdjoint.conjugate_le_conjugate hFK
  have hK_adj : K₂ * K₁ = 0 := by
    have h := congrArg adjoint hK
    rwa [adjoint_comp, hK₂.isSelfAdjoint.adjoint_eq, hK₁.isSelfAdjoint.adjoint_eq, map_zero] at h
  have hsqrtK : CFC.sqrt K₂ * K₁ = 0 := by
    have h2 : star (CFC.sqrt K₂ * K₁) * (CFC.sqrt K₂ * K₁) = 0 := by
      rw [star_mul, hK₁.isSelfAdjoint.star_eq, (CFC.sqrt_nonneg K₂).isSelfAdjoint.star_eq,
        mul_assoc, ← mul_assoc (CFC.sqrt K₂) (CFC.sqrt K₂), CFC.sqrt_mul_sqrt_self K₂ hK20,
        hK_adj, mul_zero]
    exact IsProperStar.eq_zero_of_star_mul_self_eq_zero h2
  have hzero : CFC.sqrt K₂ * K₁ * CFC.sqrt K₂ = 0 := by rw [hsqrtK, zero_mul]
  rw [hzero] at hconj
  have h0le : (0 : H →L[ℂ] H) ≤ CFC.sqrt K₂ * F * CFC.sqrt K₂ := by
    have := (CFC.sqrt_nonneg K₂).isSelfAdjoint.conjugate_le_conjugate (nonneg_iff_isPositive.mpr hF)
    simpa only [mul_zero, zero_mul] using this
  have hmid : CFC.sqrt K₂ * F * CFC.sqrt K₂ = 0 := le_antisymm hconj h0le
  have hsq : star (CFC.sqrt F * CFC.sqrt K₂) * (CFC.sqrt F * CFC.sqrt K₂) = 0 := by
    rw [star_mul, (CFC.sqrt_nonneg K₂).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg F).isSelfAdjoint.star_eq, mul_assoc,
      ← mul_assoc (CFC.sqrt F) (CFC.sqrt F),
      CFC.sqrt_mul_sqrt_self F (nonneg_iff_isPositive.mpr hF), ← mul_assoc, hmid]
  have hroot : CFC.sqrt F * CFC.sqrt K₂ = 0 := IsProperStar.eq_zero_of_star_mul_self_eq_zero hsq
  have hFK2 : F * K₂ = 0 := by
    calc F * K₂ = (CFC.sqrt F * CFC.sqrt F) * (CFC.sqrt K₂ * CFC.sqrt K₂) := by
          rw [CFC.sqrt_mul_sqrt_self F (nonneg_iff_isPositive.mpr hF),
            CFC.sqrt_mul_sqrt_self K₂ hK20]
      _ = CFC.sqrt F * (CFC.sqrt F * CFC.sqrt K₂) * CFC.sqrt K₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hroot, mul_zero, zero_mul]
  have h := congrArg adjoint hFK2
  rwa [_root_.ContinuousLinearMap.mul_def, adjoint_comp, hK₂.isSelfAdjoint.adjoint_eq,
    hF.isSelfAdjoint.adjoint_eq, map_zero] at h

end CFCHelpers

/-! ### Section 3: Positive closure 4-way TFAE and uniqueness -/

section PositiveClosure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma continuous_modulus_complex {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] :
    Continuous (modulus : (H₁ →L[ℂ] H₂) → H₁ →L[ℂ] H₁) := by
  have hg : Continuous fun T : H₁ →L[ℂ] H₂ ↦ T† ∘L T :=
    (adjoint (𝕜 := ℂ) (E := H₁) (F := H₂)).continuous.clm_comp continuous_id
  refine (CFC.continuousOn_sqrt.comp_continuous hg fun T ↦ ?_).congr fun T ↦ ?_
  · exact nonneg_iff_isPositive.mpr T.isPositive_adjoint_comp_self
  · exact (modulus_eq_sqrt T).symm

private lemma isCompactOperator_of_ess_singleton {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {α : ℝ} (hess : essentialSpectrum ℂ T = {(α : ℂ)}) :
    IsCompactOperator (T - (α : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [← calkinMk_eq_zero_iff, map_sub, map_smul, map_one,
    calkinMk_eq_smul_of_essentialSpectrum_eq_singleton hT hess, sub_self]

private lemma essentialSpectrum_eq_singleton_of_calkinMk_eq (hH : ¬ FiniteDimensional ℂ H)
    {Q : H →L[ℂ] H} {c : ℝ} (hc : calkinMk ℂ H Q = (c : ℂ) • (1 : CalkinAlgebra ℂ H)) :
    essentialSpectrum ℂ Q = {(c : ℂ)} := by
  have hcomp : IsCompactOperator (Q - (c : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [← calkinMk_eq_zero_iff, map_sub, map_smul, map_one, hc, sub_self]
  have hQeq : Q = (c : ℂ) • (1 : H →L[ℂ] H) + (Q - (c : ℂ) • (1 : H →L[ℂ] H)) := by abel
  rw [hQeq, essentialSpectrum_add_of_isCompactOperator _ hcomp,
    ← zero_add ((c : ℂ) • (1 : H →L[ℂ] H)),
    essentialSpectrum_add_smul (0 : H →L[ℂ] H) (c : ℂ),
    essentialSpectrum_zero_of_not_finiteDimensional hH, Set.image_singleton, zero_add]

private lemma essentialSpectrum_eq_singleton_of_closure_an_or_am (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : T.IsPositive)
    (hmem : T ∈ closure {S : H →L[ℂ] H | IsAbsolutelyNormAttaining S} ∨
      T ∈ closure {S : H →L[ℂ] H | IsAbsolutelyMinimumAttaining S}) :
    ∃ α : ℝ, 0 ≤ α ∧ essentialSpectrum ℂ T = {(α : ℂ)} := by
  have hc_cont : Continuous (calkinMk ℂ H) :=
    continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {y} hy ↦ by
        rw [dist_eq_norm, ← map_sub, norm_calkinMk]
        exact (essentialNorm_le_opNorm _).trans_lt (by simpa [dist_eq_norm] using hy)⟩
  have hmod_tend : ∀ {S : ℕ → H →L[ℂ] H}, Tendsto S atTop (𝓝 T) →
      Tendsto (fun n ↦ (S n).modulus) atTop (𝓝 T) := fun hS ↦ by
    simpa only [Function.comp_def, hT.modulus_eq] using
      continuous_modulus_complex.continuousAt.tendsto.comp hS
  have extract : ∀ {S : ℕ → H →L[ℂ] H}, Tendsto S atTop (𝓝 T) →
      (∀ n, ∃ αn : ℝ, 0 ≤ αn ∧ essentialSpectrum ℂ ((S n).modulus) = {(αn : ℂ)}) →
      ∃ α : ℝ, 0 ≤ α ∧ essentialSpectrum ℂ T = {(α : ℂ)} := by
    intro S hS hex
    choose αn hαn_nn hαn_ess using hex
    have hc_lim : Tendsto (fun n ↦ calkinMk ℂ H ((S n).modulus)) atTop (𝓝 (calkinMk ℂ H T)) :=
      hc_cont.continuousAt.tendsto.comp (hmod_tend hS)
    have hαn_eq : ∀ n, calkinMk ℂ H ((S n).modulus) = (αn n : ℂ) • (1 : CalkinAlgebra ℂ H) :=
      fun n ↦ calkinMk_eq_smul_of_essentialSpectrum_eq_singleton
        (S n).isSelfAdjoint_modulus (hαn_ess n)
    have hαn_eq' : ∀ n, calkinMk ℂ H ((S n).modulus) =
        calkinMk ℂ H ((αn n : ℂ) • (1 : H →L[ℂ] H)) := fun n ↦ by
      rw [map_smul, map_one, hαn_eq n]
    have hnorm_lim : Tendsto αn atTop (𝓝 T.essentialNorm) := by
      have hnt := continuous_norm.continuousAt.tendsto.comp hc_lim
      rw [norm_calkinMk] at hnt
      refine hnt.congr fun n ↦ ?_
      change ‖calkinMk ℂ H ((S n).modulus)‖ = αn n
      rw [hαn_eq' n, norm_calkinMk, essentialNorm_smul]
      change ‖(αn n : ℂ)‖ * (1 : H →L[ℂ] H).essentialNorm = αn n
      rw [one_def, essentialNorm_id hH, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hαn_nn n)]
    have hsmul_lim : Tendsto (fun n ↦ calkinMk ℂ H ((αn n : ℂ) • (1 : H →L[ℂ] H))) atTop
        (𝓝 (calkinMk ℂ H ((T.essentialNorm : ℂ) • (1 : H →L[ℂ] H)))) :=
      hc_cont.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hnorm_lim).smul_const
          (1 : H →L[ℂ] H))
    have hlim_eq : calkinMk ℂ H T = (T.essentialNorm : ℂ) • (1 : CalkinAlgebra ℂ H) := by
      rw [← map_one (calkinMk ℂ H), ← map_smul]
      exact tendsto_nhds_unique hc_lim (hsmul_lim.congr fun n ↦ (hαn_eq' n).symm)
    exact ⟨T.essentialNorm, essentialNorm_nonneg T,
      essentialSpectrum_eq_singleton_of_calkinMk_eq hH hlim_eq⟩
  rcases hmem with hAN | hAM
  · obtain ⟨S, hS_mem, hS_lim⟩ := mem_closure_iff_seq_limit.mp hAN
    exact extract hS_lim fun n ↦ essentialSpectrum_eq_singleton_of_isAbsolutelyNormAttaining hH
      (S n).isPositive_modulus ((isAbsolutelyNormAttaining_modulus_iff (S n)).mpr (hS_mem n))
  · obtain ⟨S, hS_mem, hS_lim⟩ := mem_closure_iff_seq_limit.mp hAM
    exact extract hS_lim fun n ↦ essentialSpectrum_eq_singleton_of_isAbsolutelyMinimumAttaining hH
      (S n).isPositive_modulus ((isAbsolutelyMinimumAttaining_modulus_iff (S n)).mpr (hS_mem n))

private lemma closure_iii_to_iv {T : H →L[ℂ] H} (hT : T.IsPositive) {α : ℝ} (hα : 0 ≤ α)
    (hess : essentialSpectrum ℂ T = {(α : ℂ)}) :
    ∃ (α : ℝ) (K₁ K₂ : H →L[ℂ] H), 0 ≤ α ∧ K₁.IsPositive ∧ K₂.IsPositive ∧
      IsCompactOperator K₁ ∧ IsCompactOperator K₂ ∧ K₁ ∘L K₂ = 0 ∧
      K₁ ≤ (α : ℂ) • (1 : H →L[ℂ] H) ∧ T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂ := by
  let A : H →L[ℂ] H := T - (α : ℂ) • (1 : H →L[ℂ] H)
  have hAsa : IsSelfAdjoint A := hT.isSelfAdjoint.sub (isSelfAdjoint_real_smul_one_clm α)
  have hAcomp : IsCompactOperator A := isCompactOperator_of_ess_singleton hT.isSelfAdjoint hess
  obtain ⟨hpos_c, hneg_c⟩ := isCompactOperator_posPart_and_negPart hAcomp hAsa
  let K₁ : H →L[ℂ] H := A⁻
  let K₂ : H →L[ℂ] H := A⁺
  have hK₁_pos : K₁.IsPositive := nonneg_iff_isPositive.mp (CFC.negPart_nonneg A)
  have hK₂_pos : K₂.IsPositive := nonneg_iff_isPositive.mp (CFC.posPart_nonneg A)
  have hK₁K₂ : K₁ ∘L K₂ = 0 := CFC.negPart_mul_posPart A
  have hT_eq : T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂ := by
    have hsub : (K₂ : H →L[ℂ] H) - K₁ = A := CFC.posPart_sub_negPart A hAsa
    calc T = (α : ℂ) • (1 : H →L[ℂ] H) + A := by dsimp only [A]; abel
      _ = (α : ℂ) • (1 : H →L[ℂ] H) + (K₂ - K₁) := by rw [hsub]
      _ = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂ := by abel
  have hK₁_le : K₁ ≤ (α : ℂ) • (1 : H →L[ℂ] H) := by
    have hspec : ∀ r ∈ spectrum ℝ A, -α ≤ r := by
      have h0 : (0 : H →L[ℂ] H) ≤ T := nonneg_iff_isPositive.mpr hT
      have hle : algebraMap ℝ (H →L[ℂ] H) (-α) ≤ A := by
        rw [algebraMap_real_eq_smul (-α), _root_.ContinuousLinearMap.le_def, Complex.ofReal_neg,
          neg_smul, sub_neg_eq_add]
        have heq : A + (α : ℂ) • (1 : H →L[ℂ] H) = T := by dsimp only [A]; abel
        rwa [heq]
      exact (algebraMap_le_iff_le_spectrum (a := A)).mp hle
    have hcfc_le : cfc (fun r : ℝ ↦ (-r) ⊔ 0) A ≤ algebraMap ℝ (H →L[ℂ] H) α := by
      refine (cfc_le_algebraMap_iff (fun r : ℝ ↦ (-r) ⊔ 0) α A
        (by fun_prop) hAsa).mpr fun r hr ↦ ?_
      exact sup_le (by linarith [hspec r hr]) hα
    have hK₁_eq : K₁ = cfc (fun r : ℝ ↦ (-r) ⊔ 0) A := by
      change (A⁻ : H →L[ℂ] H) = _
      rw [CFC.negPart_def, cfcₙ_eq_cfc (by fun_prop) (by simp)]
      rfl
    rwa [← hK₁_eq, algebraMap_real_eq_smul α] at hcfc_le
  exact ⟨α, K₁, K₂, hα, hK₁_pos, hK₂_pos, hneg_c, hpos_c, hK₁K₂, hK₁_le, hT_eq⟩

private lemma closure_iv_to_i_and_ii (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hdec : ∃ (α : ℝ) (K₁ K₂ : H →L[ℂ] H), 0 ≤ α ∧ K₁.IsPositive ∧ K₂.IsPositive ∧
      IsCompactOperator K₁ ∧ IsCompactOperator K₂ ∧ K₁ ∘L K₂ = 0 ∧
      K₁ ≤ (α : ℂ) • (1 : H →L[ℂ] H) ∧ T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂) :
    T ∈ closure {S : H →L[ℂ] H | IsAbsolutelyNormAttaining S} ∧
      T ∈ closure {S : H →L[ℂ] H | IsAbsolutelyMinimumAttaining S} := by
  obtain ⟨α, K₁, K₂, hα, hK₁_pos, hK₂_pos, hK₁_c, hK₂_c, hK₁K₂, hK₁_le, hT_eq⟩ := hdec
  obtain ⟨F₁, hF₁_pos, hF₁_fr, hF₁_le, hF₁_lim, _⟩ := exists_spectral_truncation_seq hK₁_pos hK₁_c
  obtain ⟨F₂, hF₂_pos, hF₂_fr, hF₂_le, hF₂_lim, _⟩ := exists_spectral_truncation_seq hK₂_pos hK₂_c
  have hK₂K₁ : K₂ ∘L K₁ = 0 := by
    have h := congrArg adjoint hK₁K₂
    rwa [adjoint_comp, hK₂_pos.isSelfAdjoint.adjoint_eq, hK₁_pos.isSelfAdjoint.adjoint_eq,
      map_zero] at h
  refine ⟨?_, ?_⟩
  · let A : ℕ → H →L[ℂ] H := fun n ↦ (α : ℂ) • (1 : H →L[ℂ] H) + K₂ - F₁ n
    have hA_lim : Tendsto A atTop (𝓝 T) := by
      rw [hT_eq]
      have heq : (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂ =
          (α : ℂ) • (1 : H →L[ℂ] H) + K₂ - K₁ := by abel
      rw [heq]
      exact tendsto_const_nhds.sub hF₁_lim
    refine mem_closure_of_tendsto hA_lim (.of_forall fun n ↦ ?_)
    have hF₁_le_α : F₁ n ≤ (α : ℂ) • (1 : H →L[ℂ] H) := (hF₁_le n).trans hK₁_le
    have hK₂F₁ : K₂ ∘L F₁ n = 0 :=
      comp_eq_zero_of_le_of_comp_eq_zero (hF₁_pos n) hK₁_pos hK₂_pos (hF₁_le n) hK₁K₂
    have hAn_pos : (A n).IsPositive := by
      have heq : A n = ((α : ℂ) • (1 : H →L[ℂ] H) - F₁ n) + K₂ := by dsimp only [A]; abel
      rw [heq]
      exact (nonneg_iff_isPositive.mp (sub_nonneg.mpr hF₁_le_α)).add hK₂_pos
    exact (IsPositive.isAbsolutelyNormAttaining_iff_exists_compact_sub_finiteRank hH hAn_pos).mpr
      ⟨α, K₂, F₁ n, hα, hK₂_pos, hK₂_c, hF₁_pos n, hF₁_fr n, hF₁_le_α, hK₂F₁, rfl⟩
  · let B : ℕ → H →L[ℂ] H := fun n ↦ (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + F₂ n
    have hB_lim : Tendsto B atTop (𝓝 T) := by
      rw [hT_eq]; exact tendsto_const_nhds.add hF₂_lim
    refine mem_closure_of_tendsto hB_lim (.of_forall fun n ↦ ?_)
    have hK₁F₂ : K₁ ∘L F₂ n = 0 :=
      comp_eq_zero_of_le_of_comp_eq_zero (hF₂_pos n) hK₂_pos hK₁_pos (hF₂_le n) hK₂K₁
    have hBn_pos : (B n).IsPositive :=
      (nonneg_iff_isPositive.mp (sub_nonneg.mpr hK₁_le)).add (hF₂_pos n)
    exact (IsPositive.isAbsolutelyMinimumAttaining_iff_exists_sub_compact_add_finiteRank hH
        hBn_pos).mpr
      ⟨α, K₁, F₂ n, hα, hK₁_pos, hK₁_c, hK₁_le, hF₂_pos n, hF₂_fr n, hK₁F₂, rfl⟩

/-- **4-way TFAE characterization of positive operators in `closure 𝒜𝒩` and `closure 𝒜ℳ`**: on an
infinite-dimensional complex Hilbert space `H`, for a positive operator `T : H →L[ℂ] H`, the
following are equivalent:
1. `T ∈ closure {S | IsAbsolutelyNormAttaining S}`;
2. `T ∈ closure {S | IsAbsolutelyMinimumAttaining S}`;
3. `essentialSpectrum ℂ T = {α}` for some `α ≥ 0`;
4. `T = α • 1 - K₁ + K₂` for some `α ≥ 0`, positive compact `K₁, K₂` with `K₁ ∘L K₂ = 0` and
   `K₁ ≤ α • 1`. -/
theorem IsPositive.mem_closure_isAbsolutelyNormAttaining_tfae (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : T.IsPositive) :
    List.TFAE
      [T ∈ closure {S : H →L[ℂ] H | IsAbsolutelyNormAttaining S},
       T ∈ closure {S : H →L[ℂ] H | IsAbsolutelyMinimumAttaining S},
       ∃ α : ℝ, 0 ≤ α ∧ essentialSpectrum ℂ T = {(α : ℂ)},
       ∃ (α : ℝ) (K₁ K₂ : H →L[ℂ] H), 0 ≤ α ∧ K₁.IsPositive ∧ K₂.IsPositive ∧
         IsCompactOperator K₁ ∧ IsCompactOperator K₂ ∧ K₁ ∘L K₂ = 0 ∧
         K₁ ≤ (α : ℂ) • (1 : H →L[ℂ] H) ∧ T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂] := by
  tfae_have 1 → 3 := fun h ↦ essentialSpectrum_eq_singleton_of_closure_an_or_am hH hT (Or.inl h)
  tfae_have 2 → 3 := fun h ↦ essentialSpectrum_eq_singleton_of_closure_an_or_am hH hT (Or.inr h)
  tfae_have 3 → 4 := fun ⟨_, hα, hess⟩ ↦ closure_iii_to_iv hT hα hess
  tfae_have 4 → 1 := fun h ↦ (closure_iv_to_i_and_ii hH h).1
  tfae_have 4 → 2 := fun h ↦ (closure_iv_to_i_and_ii hH h).2
  tfae_finish

/-- A positive operator on an infinite-dimensional complex Hilbert space lies in `closure 𝒜𝒩` iff
it lies in `closure 𝒜ℳ`. -/
theorem IsPositive.mem_closure_an_iff_mem_closure_am (hH : ¬ FiniteDimensional ℂ H)
    {T : H →L[ℂ] H} (hT : T.IsPositive) :
    T ∈ closure {S : H →L[ℂ] H | IsAbsolutelyNormAttaining S} ↔
      T ∈ closure {S : H →L[ℂ] H | IsAbsolutelyMinimumAttaining S} :=
  (IsPositive.mem_closure_isAbsolutelyNormAttaining_tfae hH hT).out 1 2

/-- A positive operator on an infinite-dimensional complex Hilbert space lies in `closure 𝒜𝒩` iff
its essential spectrum is a nonnegative real singleton `{α}`. -/
theorem IsPositive.mem_closure_an_iff_essentialSpectrum_eq_singleton
    (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : T.IsPositive) :
    T ∈ closure {S : H →L[ℂ] H | IsAbsolutelyNormAttaining S} ↔
      ∃ α : ℝ, 0 ≤ α ∧ essentialSpectrum ℂ T = {(α : ℂ)} :=
  (IsPositive.mem_closure_isAbsolutelyNormAttaining_tfae hH hT).out 1 3

/-- A positive operator on an infinite-dimensional complex Hilbert space lies in `closure 𝒜𝒩` iff
its essential spectrum is a subsingleton. -/
theorem IsPositive.mem_closure_an_iff_subsingleton_essentialSpectrum
    (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : T.IsPositive) :
    T ∈ closure {S : H →L[ℂ] H | IsAbsolutelyNormAttaining S} ↔
      (essentialSpectrum ℂ T).Subsingleton := by
  rw [IsPositive.mem_closure_an_iff_essentialSpectrum_eq_singleton hH hT]
  refine ⟨fun ⟨α, _, h⟩ ↦ h ▸ Set.subsingleton_singleton, fun hsub ↦ ?_⟩
  obtain ⟨z, hz⟩ := essentialSpectrum_nonempty hH T
  have hz_spec : z ∈ spectrum ℂ T := essentialSpectrum_subset_spectrum T hz
  have hz_re : z.re ∈ realEssentialSpectrum T := by
    rw [mem_realEssentialSpectrum_iff, ← hT.isSelfAdjoint.mem_spectrum_eq_re hz_spec]; exact hz
  have : Nontrivial H := by
    by_contra h
    have : Subsingleton H := not_nontrivial_iff_subsingleton.mp h
    exact hH inferInstance
  have hz_nn : 0 ≤ z.re :=
    ((IsPositive.isLeast_realSpectrum_minimumModulus hT).2
      (realEssentialSpectrum_subset_realSpectrum T hz_re)).trans' (minimumModulus_nonneg T)
  refine ⟨z.re, hz_nn, hsub.eq_singleton_of_mem ?_⟩
  rw [← hT.isSelfAdjoint.mem_spectrum_eq_re hz_spec]; exact hz

/-- A positive operator on an infinite-dimensional complex Hilbert space lies in `closure 𝒜𝒩` iff
it admits a canonical decomposition `α • 1 - K₁ + K₂`. -/
theorem IsPositive.mem_closure_an_iff_exists_compact_sub_compact
    (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : T.IsPositive) :
    T ∈ closure {S : H →L[ℂ] H | IsAbsolutelyNormAttaining S} ↔
      ∃ (α : ℝ) (K₁ K₂ : H →L[ℂ] H), 0 ≤ α ∧ K₁.IsPositive ∧ K₂.IsPositive ∧
        IsCompactOperator K₁ ∧ IsCompactOperator K₂ ∧ K₁ ∘L K₂ = 0 ∧
        K₁ ≤ (α : ℂ) • (1 : H →L[ℂ] H) ∧ T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂ :=
  (IsPositive.mem_closure_isAbsolutelyNormAttaining_tfae hH hT).out 1 4

/-- **Uniqueness of the canonical positive decomposition**: if `T = α • 1 - K₁ + K₂` with
`K₁, K₂` positive compact satisfying `K₁ ∘L K₂ = 0` on an infinite-dimensional complex Hilbert
space `H`, then `essentialSpectrum ℂ T = {α}`, `α = essentialMinimumModulus T`,
`K₁ = (T - α • 1)⁻`, and `K₂ = (T - α • 1)⁺`. In particular, any two such triples coincide. -/
theorem eq_of_eq_smul_sub_add (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H}
    (hT : T.IsPositive) {α α' : ℝ} {K₁ K₂ K₁' K₂' : H →L[ℂ] H}
    (hK₁ : K₁.IsPositive) (hK₂ : K₂.IsPositive)
    (hK₁_c : IsCompactOperator K₁) (hK₂_c : IsCompactOperator K₂) (hK₁K₂ : K₁ ∘L K₂ = 0)
    (hK₁' : K₁'.IsPositive) (hK₂' : K₂'.IsPositive)
    (hK₁'_c : IsCompactOperator K₁') (hK₂'_c : IsCompactOperator K₂') (hK₁'K₂' : K₁' ∘L K₂' = 0)
    (hT_eq : T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂)
    (hT_eq' : T = (α' : ℂ) • (1 : H →L[ℂ] H) - K₁' + K₂') :
    α = α' ∧ K₁ = K₁' ∧ K₂ = K₂' ∧
      essentialSpectrum ℂ T = {(α : ℂ)} ∧ α = essentialMinimumModulus T ∧
      K₁ = (T - (α : ℂ) • (1 : H →L[ℂ] H))⁻ ∧ K₂ = (T - (α : ℂ) • (1 : H →L[ℂ] H))⁺ := by
  have hess_of : ∀ {β : ℝ} {A B : H →L[ℂ] H},
      IsCompactOperator A → IsCompactOperator B → T = (β : ℂ) • (1 : H →L[ℂ] H) - A + B →
      essentialSpectrum ℂ T = {(β : ℂ)} := fun {β A B} hAc hBc hEq ↦ by
    have hEq' : T = (β : ℂ) • (1 : H →L[ℂ] H) + (B - A) := by rw [hEq]; abel
    rw [hEq', essentialSpectrum_add_of_isCompactOperator _ (hBc.sub hAc),
      ← zero_add ((β : ℂ) • (1 : H →L[ℂ] H)),
      essentialSpectrum_add_smul (0 : H →L[ℂ] H) (β : ℂ),
      essentialSpectrum_zero_of_not_finiteDimensional hH, Set.image_singleton, zero_add]
  have hess1 : essentialSpectrum ℂ T = {(α : ℂ)} := hess_of hK₁_c hK₂_c hT_eq
  have hess2 : essentialSpectrum ℂ T = {(α' : ℂ)} := hess_of hK₁'_c hK₂'_c hT_eq'
  have hα_eq : α = α' :=
    Complex.ofReal_injective (Set.singleton_eq_singleton_iff.mp (hess1.symm.trans hess2))
  have hα_em : α = essentialMinimumModulus T := by
    rw [IsPositive.essentialMinimumModulus_eq_essentialInf hT, essentialInf_def]
    have hreal : realEssentialSpectrum T = {α} := by
      ext x
      rw [mem_realEssentialSpectrum_iff, hess1, Set.mem_singleton_iff, Set.mem_singleton_iff,
        Complex.ofReal_inj]
    rw [hreal, csInf_singleton]
  have uniq_parts : ∀ {A B : H →L[ℂ] H}, A.IsPositive → B.IsPositive → A ∘L B = 0 →
      T = (α : ℂ) • (1 : H →L[ℂ] H) - A + B →
      B = (T - (α : ℂ) • (1 : H →L[ℂ] H))⁺ ∧ A = (T - (α : ℂ) • (1 : H →L[ℂ] H))⁻ := by
    intro A B hA hB hAB hEq
    have hBA : B * A = 0 := by
      have h := congrArg adjoint hAB
      rwa [adjoint_comp, hB.isSelfAdjoint.adjoint_eq, hA.isSelfAdjoint.adjoint_eq, map_zero] at h
    have hsub : T - (α : ℂ) • (1 : H →L[ℂ] H) = B - A := by rw [hEq]; abel
    have huniq := CFC.posPart_negPart_unique hsub hBA
      (nonneg_iff_isPositive.mpr hB) (nonneg_iff_isPositive.mpr hA)
    exact ⟨huniq.1.symm, huniq.2.symm⟩
  obtain ⟨hK₂_pos_part, hK₁_neg_part⟩ := uniq_parts hK₁ hK₂ hK₁K₂ hT_eq
  subst hα_eq
  obtain ⟨hK₂'_pos_part, hK₁'_neg_part⟩ := uniq_parts hK₁' hK₂' hK₁'K₂' hT_eq'
  exact ⟨rfl, hK₁_neg_part.trans hK₁'_neg_part.symm, hK₂_pos_part.trans hK₂'_pos_part.symm,
    hess1, hα_em, hK₁_neg_part, hK₂_pos_part⟩

end PositiveClosure

/-! ### Section 4: General Hilbert-space closure coincidence and modulus / Gram reductions -/

section GeneralClosure

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma commute_starProjection_ker_of_eq_smul_sub_add
    {P K₁ K₂ : H₁ →L[ℂ] H₁} {α : ℝ} (hα : 0 ≤ α) (hK₁ : K₁.IsPositive) (hK₂ : K₂.IsPositive)
    (hK₁K₂ : K₁ ∘L K₂ = 0) (hP_eq : P = (α : ℂ) • (1 : H₁ →L[ℂ] H₁) - K₁ + K₂) :
    Commute P.ker.starProjection K₁ ∧ Commute P.ker.starProjection K₂ ∧
      (∀ x ∈ P.ker, K₂ x = 0 ∧ K₁ x = (α : ℂ) • x) := by
  have hK₂K₁ : K₂ ∘L K₁ = 0 := by
    have h := congrArg adjoint hK₁K₂
    rwa [adjoint_comp, hK₂.isSelfAdjoint.adjoint_eq, hK₁.isSelfAdjoint.adjoint_eq, map_zero] at h
  have hmem : ∀ x ∈ P.ker, K₂ x = 0 ∧ K₁ x = (α : ℂ) • x := by
    intro x hx
    have hPx : (α : ℂ) • x - K₁ x + K₂ x = 0 := by
      have hx0 : P x = 0 := LinearMap.mem_ker.mp hx
      simpa only [hP_eq, add_apply, sub_apply, smul_apply, one_apply_eq_self] using hx0
    have hK₂_eq : (α : ℂ) • K₂ x + K₂ (K₂ x) = 0 := by
      have h := congrArg K₂ hPx
      have hK₂K₁x : K₂ (K₁ x) = 0 := congrArg (fun S : H₁ →L[ℂ] H₁ ↦ S x) hK₂K₁
      simp only [map_add, map_sub, map_smul, map_zero, hK₂K₁x, sub_zero] at h
      exact h
    have hinn : α * (⟪K₂ x, x⟫_ℂ).re + ‖K₂ x‖ ^ 2 = 0 := by
      have hre := congrArg (fun z : H₁ ↦ (⟪z, x⟫_ℂ).re) hK₂_eq
      simp only [inner_add_left, Complex.add_re, inner_smul_left, Complex.conj_ofReal,
        Complex.re_ofReal_mul, inner_zero_left, Complex.zero_re] at hre
      have hsym : (⟪K₂ (K₂ x), x⟫_ℂ).re = ‖K₂ x‖ ^ 2 := by
        have h1 : ⟪K₂ (K₂ x), x⟫_ℂ = ⟪K₂ x, K₂ x⟫_ℂ := hK₂.isSymmetric (K₂ x) x
        rw [h1]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (K₂ x)
      rw [hsym] at hre
      simpa only [RCLike.re_eq_complex_re] using hre
    have hK₂x0 : K₂ x = 0 := by
      have h1 : 0 ≤ α * (⟪K₂ x, x⟫_ℂ).re := mul_nonneg hα (hK₂.re_inner_nonneg_left x)
      have h2 : 0 ≤ ‖K₂ x‖ ^ 2 := sq_nonneg _
      have hsq : ‖K₂ x‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    refine ⟨hK₂x0, ?_⟩
    rw [hK₂x0, add_zero, sub_eq_zero] at hPx
    exact hPx.symm
  have hK₁_inv : P.ker ∈ Module.End.invtSubmodule (K₁ : Module.End ℂ H₁) := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    change K₁ x ∈ P.ker
    rw [(hmem x hx).2]
    exact P.ker.smul_mem _ hx
  have hK₂_inv : P.ker ∈ Module.End.invtSubmodule (K₂ : Module.End ℂ H₁) := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    change K₂ x ∈ P.ker
    rw [(hmem x hx).1]
    exact P.ker.zero_mem
  have hK₁_red : P.ker.IsReducing (K₁ : Module.End ℂ H₁) :=
    (hK₁.isSymmetric.isReducing_iff_mem_invtSubmodule P.ker).mpr hK₁_inv
  have hK₂_red : P.ker.IsReducing (K₂ : Module.End ℂ H₁) :=
    (hK₂.isSymmetric.isReducing_iff_mem_invtSubmodule P.ker).mpr hK₂_inv
  have h1 : Commute P.ker.starProjection.toLinearMap (K₁ : Module.End ℂ H₁) :=
    (P.ker.isReducing_iff_commute_starProjection _).mp hK₁_red
  have h2 : Commute P.ker.starProjection.toLinearMap (K₂ : Module.End ℂ H₁) :=
    (P.ker.isReducing_iff_commute_starProjection _).mp hK₂_red
  refine ⟨?_, ?_, hmem⟩
  · ext x; exact congrArg (fun f : H₁ →ₗ[ℂ] H₁ ↦ f x) h1.eq
  · ext x; exact congrArg (fun f : H₁ →ₗ[ℂ] H₁ ↦ f x) h2.eq

private lemma isPositive_proj_comp_of_commute {A Q : H₁ →L[ℂ] H₁} (hA : A.IsPositive)
    (hQ : IsStarProjection Q) (hcomm : Commute Q A) : (A ∘L Q).IsPositive := by
  have hAQ : A ∘L Q = Q† ∘L A ∘L Q := by
    rw [hQ.isSelfAdjoint.adjoint_eq]
    ext x
    change A (Q x) = Q (A (Q x))
    have h1 := congrArg (fun S : H₁ →L[ℂ] H₁ ↦ S (Q x)) hcomm.eq
    have h2 : Q (Q x) = Q x := congrArg (fun S : H₁ →L[ℂ] H₁ ↦ S x) hQ.isIdempotentElem.eq
    change Q (A (Q x)) = A (Q (Q x)) at h1
    rw [h1, h2]
  rw [hAQ]
  exact hA.adjoint_conj Q

private lemma closure_an_to_am_general (hH₁ : ¬ FiniteDimensional ℂ H₁) {T : H₁ →L[ℂ] H₂}
    (hmod : T.modulus ∈ closure {S : H₁ →L[ℂ] H₁ | IsAbsolutelyNormAttaining S}) :
    T ∈ closure {S : H₁ →L[ℂ] H₂ | IsAbsolutelyNormAttaining S} ∧
      T ∈ closure {S : H₁ →L[ℂ] H₂ | IsAbsolutelyMinimumAttaining S} := by
  obtain ⟨α, K₁, K₂, hα, hK₁_pos, hK₂_pos, hK₁_c, hK₂_c, hK₁K₂, hK₁_le, hmod_eq⟩ :=
    (IsPositive.mem_closure_an_iff_exists_compact_sub_compact hH₁ T.isPositive_modulus).mp hmod
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hK₁_0 : K₁ = 0 :=
      le_antisymm (by simpa only [Complex.ofReal_zero, zero_smul] using hK₁_le)
        (nonneg_iff_isPositive.mpr hK₁_pos)
    have hmod_c : IsCompactOperator T.modulus := by
      have heq : T.modulus = K₂ := by
        rw [hmod_eq, hK₁_0, Complex.ofReal_zero, zero_smul, sub_zero, zero_add]
      rw [heq]; exact hK₂_c
    have hT_c : IsCompactOperator T := by
      rw [← T.polarFactor_comp_modulus]; exact hmod_c.clm_comp T.polarFactor
    exact ⟨subset_closure (PaperLib.IsCompactOperator.isAbsolutelyNormAttaining hT_c),
      PaperLib.IsCompactOperator.mem_closure_isAbsolutelyMinimumAttaining hT_c⟩
  · obtain ⟨hcomm₁, hcomm₂, _⟩ :=
      commute_starProjection_ker_of_eq_smul_sub_add hα hK₁_pos hK₂_pos hK₁K₂ hmod_eq
    have hker_eq : T.modulus.ker = T.ker := T.ker_modulus
    let Q := T.ker.starProjection
    let P₀ := T.kerᗮ.starProjection
    have hQ_eq : Q = T.modulus.ker.starProjection := by simp only [Q, hker_eq]
    have hcomm₁' : Commute Q K₁ := hQ_eq ▸ hcomm₁
    have hcomm₂' : Commute Q K₂ := hQ_eq ▸ hcomm₂
    have hP₀_eq : P₀ = 1 - Q := by
      ext x; simp [P₀, Q, Submodule.starProjection_orthogonal_val]
    have hQ_sp : IsStarProjection Q := isStarProjection_starProjection
    have hP₀_sp : IsStarProjection P₀ := isStarProjection_starProjection
    have hP₀_comm₁ : Commute P₀ K₁ := by rw [hP₀_eq]; exact (Commute.one_left K₁).sub_left hcomm₁'
    have hP₀_comm₂ : Commute P₀ K₂ := by rw [hP₀_eq]; exact (Commute.one_left K₂).sub_left hcomm₂'
    have hker_fin : FiniteDimensional ℂ T.ker := by
      have hess : essentialSpectrum ℂ T.modulus = {(α : ℂ)} := by
        have h1 : T.modulus = (α : ℂ) • (1 : H₁ →L[ℂ] H₁) + (K₂ - K₁) := by rw [hmod_eq]; abel
        rw [h1, essentialSpectrum_add_of_isCompactOperator _ (hK₂_c.sub hK₁_c),
          ← zero_add ((α : ℂ) • (1 : H₁ →L[ℂ] H₁)),
          essentialSpectrum_add_smul (0 : H₁ →L[ℂ] H₁) (α : ℂ),
          essentialSpectrum_zero_of_not_finiteDimensional hH₁, Set.image_singleton, zero_add]
      have hfred : T.modulus.IsFredholm := by
        have hnot : (0 : ℂ) ∉ essentialSpectrum ℂ T.modulus := by
          rw [hess, Set.mem_singleton_iff]
          exact (Complex.ofReal_ne_zero.mpr hα_pos.ne').symm
        rw [mem_essentialSpectrum_iff, not_not, zero_smul, sub_zero] at hnot
        exact hnot
      rw [← hker_eq]
      exact hfred.finite_ker
    have hQ_fr : (Q : H₁ →ₗ[ℂ] H₁).HasFiniteRange := by
      have : FiniteDimensional ℂ (Q : H₁ →ₗ[ℂ] H₁).range := by
        rw [Submodule.range_starProjection]; exact hker_fin
      exact Module.Finite.iff_fg.mp inferInstance
    have hP₀_mod : P₀ ∘L T.modulus ∘L P₀ = T.modulus := by
      ext x
      have hx_eq := T.ker.starProjection_add_starProjection_orthogonal x
      have hxQ : T.modulus (Q x) = 0 := LinearMap.mem_ker.mp
        (hker_eq ▸ T.ker.starProjection_apply_mem x)
      have hxP₀ : T.modulus (P₀ x) = T.modulus x := by
        have h := congrArg T.modulus hx_eq
        rw [map_add] at h
        change T.modulus (Q x) + T.modulus (P₀ x) = T.modulus x at h
        rwa [hxQ, zero_add] at h
      have hmem : T.modulus x ∈ T.kerᗮ := by
        rw [← T.orthogonal_range_modulus]
        exact Submodule.le_orthogonal_orthogonal T.modulus.range
          (LinearMap.mem_range.mpr ⟨x, rfl⟩)
      change P₀ (T.modulus (P₀ x)) = T.modulus x
      rw [hxP₀, T.kerᗮ.starProjection_eq_self_iff.mpr hmem]
    obtain ⟨F₁, hF₁_pos, hF₁_fr, hF₁_le, hF₁_lim, hF₁_comm⟩ :=
      exists_spectral_truncation_seq hK₁_pos hK₁_c
    obtain ⟨F₂, hF₂_pos, hF₂_fr, hF₂_le, hF₂_lim, hF₂_comm⟩ :=
      exists_spectral_truncation_seq hK₂_pos hK₂_c
    have hK₂K₁ : K₂ ∘L K₁ = 0 := by
      have h := congrArg adjoint hK₁K₂
      rwa [adjoint_comp, hK₂_pos.isSelfAdjoint.adjoint_eq, hK₁_pos.isSelfAdjoint.adjoint_eq,
        map_zero] at h
    have hP₀F₁_comm : ∀ n, Commute P₀ (F₁ n) := fun n ↦ hF₁_comm P₀ hP₀_comm₁ n
    have hP₀F₂_comm : ∀ n, Commute P₀ (F₂ n) := fun n ↦ hF₂_comm P₀ hP₀_comm₂ n
    have hQF₂_comm : ∀ n, Commute Q (F₂ n) := fun n ↦ hF₂_comm Q hcomm₂' n
    have hP₀_comm_conj : ∀ {X : H₁ →L[ℂ] H₁}, Commute P₀ X → P₀ ∘L X ∘L P₀ = X ∘L P₀ := by
      intro X hcomm
      rw [← comp_assoc, ← _root_.ContinuousLinearMap.mul_def P₀ X, hcomm.eq,
        _root_.ContinuousLinearMap.mul_def, comp_assoc,
        ← _root_.ContinuousLinearMap.mul_def P₀ P₀, hP₀_sp.isIdempotentElem.eq]
    have hproj_sub : ∀ {X : H₁ →L[ℂ] H₁}, Commute P₀ X →
        (α : ℂ) • (1 : H₁ →L[ℂ] H₁) - (X ∘L P₀ + (α : ℂ) • Q) =
          P₀ ∘L ((α : ℂ) • (1 : H₁ →L[ℂ] H₁) - X) ∘L P₀ := fun {X} hcomm ↦ by
      have hP₀_idem : P₀ ∘L P₀ = P₀ := hP₀_sp.isIdempotentElem.eq
      have hXP₀ : P₀ ∘L X ∘L P₀ = X ∘L P₀ := hP₀_comm_conj hcomm
      ext x
      have hP₀x : P₀ (P₀ x) = P₀ x := congrArg (fun S : H₁ →L[ℂ] H₁ ↦ S x) hP₀_idem
      have hP₀_add_Q : P₀ x + Q x = x := by
        rw [add_comm]; exact T.ker.starProjection_add_starProjection_orthogonal x
      have h2 : (α : ℂ) • x - (α : ℂ) • Q x = (α : ℂ) • P₀ x := by
        rw [← smul_sub, (eq_sub_of_add_eq hP₀_add_Q).symm]
      have hXx : P₀ (X (P₀ x)) = (X ∘L P₀) x := congrArg (fun S : H₁ →L[ℂ] H₁ ↦ S x) hXP₀
      simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, comp_apply,
        map_sub, map_smul, hP₀x]
      rw [hXx]; simp only [comp_apply]; rw [← h2]; abel
    let A' : ℕ → H₁ →L[ℂ] H₁ := fun n ↦
      (α : ℂ) • (1 : H₁ →L[ℂ] H₁) + K₂ ∘L P₀ - (F₁ n ∘L P₀ + (α : ℂ) • Q)
    let B' : ℕ → H₁ →L[ℂ] H₁ := fun n ↦
      (α : ℂ) • (1 : H₁ →L[ℂ] H₁) - (K₁ ∘L P₀ + (α : ℂ) • Q) + F₂ n ∘L P₀
    have hA'_eq : ∀ n, A' n = P₀ ∘L ((α : ℂ) • (1 : H₁ →L[ℂ] H₁) + K₂ - F₁ n) ∘L P₀ := fun n ↦ by
      have h1 : A' n = K₂ ∘L P₀ + ((α : ℂ) • (1 : H₁ →L[ℂ] H₁) - (F₁ n ∘L P₀ + (α : ℂ) • Q)) := by
        dsimp only [A']; abel
      rw [h1, hproj_sub (hP₀F₁_comm n), ← hP₀_comm_conj hP₀_comm₂]
      ext x; simp only [add_apply, sub_apply, comp_apply, map_add, map_sub]; abel
    have hB'_eq : ∀ n, B' n = P₀ ∘L ((α : ℂ) • (1 : H₁ →L[ℂ] H₁) - K₁ + F₂ n) ∘L P₀ := fun n ↦ by
      have h1 : B' n = ((α : ℂ) • (1 : H₁ →L[ℂ] H₁) - (K₁ ∘L P₀ + (α : ℂ) • Q)) + F₂ n ∘L P₀ := rfl
      rw [h1, hproj_sub hP₀_comm₁, ← hP₀_comm_conj (hP₀F₂_comm n)]
      ext x; simp only [add_apply, sub_apply, comp_apply, map_add, map_sub]
    have hconj_lim : ∀ {C : ℕ → H₁ →L[ℂ] H₁}, Tendsto C atTop (𝓝 T.modulus) →
        Tendsto (fun n ↦ T.polarFactor ∘L (P₀ ∘L C n ∘L P₀)) atTop (𝓝 T) := fun {C} hC ↦ by
      have hmul_left : Continuous (fun X : H₁ →L[ℂ] H₁ ↦ P₀ ∘L X) :=
        continuous_const.clm_comp continuous_id
      have hmul_right : Continuous (fun X : H₁ →L[ℂ] H₁ ↦ X ∘L P₀) :=
        continuous_id.clm_comp continuous_const
      have hmul_pf : Continuous (fun X : H₁ →L[ℂ] H₁ ↦ T.polarFactor ∘L X) :=
        continuous_const.clm_comp continuous_id
      have hcomp : Tendsto (fun n ↦ P₀ ∘L C n ∘L P₀) atTop (𝓝 T.modulus) := by
        rw [← hP₀_mod]
        exact hmul_left.continuousAt.tendsto.comp (hmul_right.continuousAt.tendsto.comp hC)
      have hfin := hmul_pf.continuousAt.tendsto.comp hcomp
      simpa only [Function.comp_def, T.polarFactor_comp_modulus] using hfin
    have hA'_lim : Tendsto (fun n ↦ T.polarFactor ∘L A' n) atTop (𝓝 T) := by
      refine (hconj_lim (C := fun n ↦ (α : ℂ) • (1 : H₁ →L[ℂ] H₁) + K₂ - F₁ n) ?_).congr
        fun n ↦ by rw [hA'_eq n]
      rw [hmod_eq, show (α : ℂ) • (1 : H₁ →L[ℂ] H₁) - K₁ + K₂ =
        (α : ℂ) • (1 : H₁ →L[ℂ] H₁) + K₂ - K₁ from by abel]
      exact tendsto_const_nhds.sub hF₁_lim
    have hB'_lim : Tendsto (fun n ↦ T.polarFactor ∘L B' n) atTop (𝓝 T) := by
      refine (hconj_lim (C := fun n ↦ (α : ℂ) • (1 : H₁ →L[ℂ] H₁) - K₁ + F₂ n) ?_).congr
        fun n ↦ by rw [hB'_eq n]
      rw [hmod_eq]; exact tendsto_const_nhds.add hF₂_lim
    have hK₂P₀_pos : (K₂ ∘L P₀).IsPositive :=
      isPositive_proj_comp_of_commute hK₂_pos hP₀_sp hP₀_comm₂
    have hK₁P₀_pos : (K₁ ∘L P₀).IsPositive :=
      isPositive_proj_comp_of_commute hK₁_pos hP₀_sp hP₀_comm₁
    have hQ_pos : Q.IsPositive := nonneg_iff_isPositive.mp hQ_sp.nonneg
    have hP₀Q : P₀ ∘L Q = 0 := by
      rw [hP₀_eq, sub_comp, ← _root_.ContinuousLinearMap.mul_def 1 Q, one_mul,
        ← _root_.ContinuousLinearMap.mul_def Q Q, hQ_sp.isIdempotentElem.eq, sub_self]
    have hQP₀ : Q ∘L P₀ = 0 := by
      rw [hP₀_eq, comp_sub, ← _root_.ContinuousLinearMap.mul_def Q 1, mul_one,
        ← _root_.ContinuousLinearMap.mul_def Q Q, hQ_sp.isIdempotentElem.eq, sub_self]
    have hA'_pos : ∀ n, (A' n).IsPositive := fun n ↦ by
      rw [hA'_eq n]
      have hF₁_le_α : F₁ n ≤ (α : ℂ) • (1 : H₁ →L[ℂ] H₁) := (hF₁_le n).trans hK₁_le
      have hmid : ((α : ℂ) • (1 : H₁ →L[ℂ] H₁) + K₂ - F₁ n).IsPositive := by
        rw [show (α : ℂ) • (1 : H₁ →L[ℂ] H₁) + K₂ - F₁ n =
          ((α : ℂ) • (1 : H₁ →L[ℂ] H₁) - F₁ n) + K₂ from by abel]
        exact (nonneg_iff_isPositive.mp (sub_nonneg.mpr hF₁_le_α)).add hK₂_pos
      simpa only [hP₀_sp.isSelfAdjoint.adjoint_eq] using hmid.adjoint_conj P₀
    have hB'_pos : ∀ n, (B' n).IsPositive := fun n ↦ by
      rw [hB'_eq n]
      have hmid : ((α : ℂ) • (1 : H₁ →L[ℂ] H₁) - K₁ + F₂ n).IsPositive :=
        (nonneg_iff_isPositive.mp (sub_nonneg.mpr hK₁_le)).add (hF₂_pos n)
      simpa only [hP₀_sp.isSelfAdjoint.adjoint_eq] using hmid.adjoint_conj P₀
    have hmod_proj : ∀ {X : H₁ →L[ℂ] H₁} {C : H₁ →L[ℂ] H₁}, X.IsPositive →
        X = P₀ ∘L C ∘L P₀ → (T.polarFactor ∘L X).modulus = X := fun {X C} hX hXC ↦ by
      refine (eq_modulus_iff.mpr ⟨hX, ?_⟩).symm
      have hPFX : (T.polarFactor† ∘L T.polarFactor) ∘L X = X := by
        rw [hXC, ← comp_assoc, ← comp_assoc]
        change ((T.polarFactor† ∘L T.polarFactor) ∘L T.kerᗮ.starProjection) ∘L C ∘L P₀ = _
        rw [T.adjoint_polarFactor_comp_polarFactor]
        change (P₀ ∘L P₀) ∘L C ∘L P₀ = P₀ ∘L C ∘L P₀
        rw [← _root_.ContinuousLinearMap.mul_def P₀ P₀, hP₀_sp.isIdempotentElem.eq]
      calc X ∘L X
          = X ∘L ((T.polarFactor† ∘L T.polarFactor) ∘L X) := by rw [hPFX]
        _ = (T.polarFactor ∘L X)† ∘L (T.polarFactor ∘L X) := by
            rw [adjoint_comp, hX.isSelfAdjoint.adjoint_eq, comp_assoc, comp_assoc]
    refine ⟨mem_closure_of_tendsto hA'_lim (.of_forall fun n ↦ ?_),
      mem_closure_of_tendsto hB'_lim (.of_forall fun n ↦ ?_)⟩
    · change IsAbsolutelyNormAttaining (T.polarFactor ∘L A' n)
      rw [← isAbsolutelyNormAttaining_modulus_iff (T.polarFactor ∘L A' n),
        hmod_proj (hA'_pos n) (hA'_eq n)]
      have hF₁P₀_pos : (F₁ n ∘L P₀).IsPositive :=
        isPositive_proj_comp_of_commute (hF₁_pos n) hP₀_sp (hP₀F₁_comm n)
      have hF_pos : (F₁ n ∘L P₀ + (α : ℂ) • Q).IsPositive :=
        hF₁P₀_pos.add (hQ_pos.smul_of_nonneg (Complex.zero_le_real.mpr hα))
      have hF_fr : ((F₁ n ∘L P₀ + (α : ℂ) • Q : H₁ →L[ℂ] H₁) : H₁ →ₗ[ℂ] H₁).HasFiniteRange :=
        ((hF₁_fr n).comp_right (P₀ : H₁ →ₗ[ℂ] H₁)).add (hQ_fr.smul (α : ℂ))
      have hK₂F : (K₂ ∘L P₀) ∘L (F₁ n ∘L P₀ + (α : ℂ) • Q) = 0 := by
        have hK₂F₁ : K₂ ∘L F₁ n = 0 :=
          comp_eq_zero_of_le_of_comp_eq_zero (hF₁_pos n) hK₁_pos hK₂_pos (hF₁_le n) hK₁K₂
        rw [comp_add, comp_assoc, ← comp_assoc P₀ (F₁ n) P₀,
          ← _root_.ContinuousLinearMap.mul_def P₀ (F₁ n), (hP₀F₁_comm n).eq,
          _root_.ContinuousLinearMap.mul_def, comp_assoc, ← comp_assoc K₂ (F₁ n), hK₂F₁, zero_comp,
          comp_smul, comp_assoc, hP₀Q, comp_zero, smul_zero, add_zero]
      have hF_le : F₁ n ∘L P₀ + (α : ℂ) • Q ≤ (α : ℂ) • (1 : H₁ →L[ℂ] H₁) := by
        rw [← sub_nonneg, nonneg_iff_isPositive, hproj_sub (hP₀F₁_comm n)]
        have hmid : ((α : ℂ) • (1 : H₁ →L[ℂ] H₁) - F₁ n).IsPositive :=
          nonneg_iff_isPositive.mp (sub_nonneg.mpr ((hF₁_le n).trans hK₁_le))
        simpa only [hP₀_sp.isSelfAdjoint.adjoint_eq] using hmid.adjoint_conj P₀
      exact (IsPositive.isAbsolutelyNormAttaining_iff_exists_compact_sub_finiteRank hH₁
          (hA'_pos n)).mpr
        ⟨α, K₂ ∘L P₀, F₁ n ∘L P₀ + (α : ℂ) • Q, hα, hK₂P₀_pos, hK₂_c.comp_clm P₀,
          hF_pos, hF_fr, hF_le, hK₂F, rfl⟩
    · change IsAbsolutelyMinimumAttaining (T.polarFactor ∘L B' n)
      rw [← isAbsolutelyMinimumAttaining_modulus_iff (T.polarFactor ∘L B' n),
        hmod_proj (hB'_pos n) (hB'_eq n)]
      have hF₂P₀_pos : (F₂ n ∘L P₀).IsPositive :=
        isPositive_proj_comp_of_commute (hF₂_pos n) hP₀_sp (hP₀F₂_comm n)
      have hK_pos : (K₁ ∘L P₀ + (α : ℂ) • Q).IsPositive :=
        hK₁P₀_pos.add (hQ_pos.smul_of_nonneg (Complex.zero_le_real.mpr hα))
      have hK_c : IsCompactOperator (K₁ ∘L P₀ + (α : ℂ) • Q) :=
        (hK₁_c.comp_clm P₀).add (hQ_fr.isCompactOperator.smul _)
      have hK_le : K₁ ∘L P₀ + (α : ℂ) • Q ≤ (α : ℂ) • (1 : H₁ →L[ℂ] H₁) := by
        rw [← sub_nonneg, nonneg_iff_isPositive, hproj_sub hP₀_comm₁]
        have hmid : ((α : ℂ) • (1 : H₁ →L[ℂ] H₁) - K₁).IsPositive :=
          nonneg_iff_isPositive.mp (sub_nonneg.mpr hK₁_le)
        simpa only [hP₀_sp.isSelfAdjoint.adjoint_eq] using hmid.adjoint_conj P₀
      have hKF₂ : (K₁ ∘L P₀ + (α : ℂ) • Q) ∘L (F₂ n ∘L P₀) = 0 := by
        have hK₁F₂ : K₁ ∘L F₂ n = 0 :=
          comp_eq_zero_of_le_of_comp_eq_zero (hF₂_pos n) hK₂_pos hK₁_pos (hF₂_le n) hK₂K₁
        rw [add_comp, comp_assoc, ← comp_assoc P₀ (F₂ n) P₀,
          ← _root_.ContinuousLinearMap.mul_def P₀ (F₂ n), (hP₀F₂_comm n).eq,
          _root_.ContinuousLinearMap.mul_def, comp_assoc, ← comp_assoc K₁ (F₂ n), hK₁F₂, zero_comp,
          smul_comp, ← comp_assoc Q (F₂ n) P₀, ← _root_.ContinuousLinearMap.mul_def Q (F₂ n),
          (hQF₂_comm n).eq, _root_.ContinuousLinearMap.mul_def, comp_assoc, hQP₀, comp_zero,
          smul_zero, add_zero]
      exact (IsPositive.isAbsolutelyMinimumAttaining_iff_exists_sub_compact_add_finiteRank hH₁
          (hB'_pos n)).mpr
        ⟨α, K₁ ∘L P₀ + (α : ℂ) • Q, F₂ n ∘L P₀, hα, hK_pos, hK_c, hK_le, hF₂P₀_pos,
          (hF₂_fr n).comp_right (P₀ : H₁ →ₗ[ℂ] H₁), hKF₂, rfl⟩

/-- **Modulus characterization of `closure 𝒜𝒩`**: a bounded operator `T : H₁ →L[ℂ] H₂` lies in
`closure 𝒜𝒩(H₁, H₂)` iff its modulus `T.modulus` lies in `closure 𝒜𝒩(H₁)`. -/
theorem mem_closure_isAbsolutelyNormAttaining_iff_modulus (T : H₁ →L[ℂ] H₂) :
    T ∈ closure {S : H₁ →L[ℂ] H₂ | IsAbsolutelyNormAttaining S} ↔
      T.modulus ∈ closure {S : H₁ →L[ℂ] H₁ | IsAbsolutelyNormAttaining S} := by
  by_cases hH₁ : FiniteDimensional ℂ H₁
  · exact iff_of_true (mem_closure_isAbsolutelyNormAttaining_of_finiteDimensional T)
      (mem_closure_isAbsolutelyNormAttaining_of_finiteDimensional T.modulus)
  · refine ⟨fun hT ↦ ?_, fun hmod ↦ (closure_an_to_am_general hH₁ hmod).1⟩
    obtain ⟨S, hS_mem, hS_lim⟩ := mem_closure_iff_seq_limit.mp hT
    refine mem_closure_of_tendsto (continuous_modulus_complex.continuousAt.tendsto.comp hS_lim)
      (.of_forall fun n ↦ (isAbsolutelyNormAttaining_modulus_iff (S n)).mpr (hS_mem n))

/-- **Coincidence of closures**: for arbitrary complex Hilbert spaces `H₁` and `H₂`, the
operator-norm closures of `𝒜𝒩(H₁, H₂)` and `𝒜ℳ(H₁, H₂)` coincide. -/
theorem closure_isAbsolutelyNormAttaining_eq_closure_isAbsolutelyMinimumAttaining :
    closure {T : H₁ →L[ℂ] H₂ | IsAbsolutelyNormAttaining T} =
      closure {T : H₁ →L[ℂ] H₂ | IsAbsolutelyMinimumAttaining T} := by
  ext T
  by_cases hH₁ : FiniteDimensional ℂ H₁
  · exact iff_of_true (mem_closure_isAbsolutelyNormAttaining_of_finiteDimensional T)
      (mem_closure_isAbsolutelyMinimumAttaining_of_finiteDimensional T)
  · constructor
    · intro hT
      exact (closure_an_to_am_general hH₁
        ((mem_closure_isAbsolutelyNormAttaining_iff_modulus T).mp hT)).2
    · intro hT
      obtain ⟨S, hS_mem, hS_lim⟩ := mem_closure_iff_seq_limit.mp hT
      have hmod_am : T.modulus ∈ closure {R : H₁ →L[ℂ] H₁ | IsAbsolutelyMinimumAttaining R} :=
        mem_closure_of_tendsto (continuous_modulus_complex.continuousAt.tendsto.comp hS_lim)
          (.of_forall fun n ↦ (isAbsolutelyMinimumAttaining_modulus_iff (S n)).mpr (hS_mem n))
      have hmod_an : T.modulus ∈ closure {R : H₁ →L[ℂ] H₁ | IsAbsolutelyNormAttaining R} :=
        (IsPositive.mem_closure_an_iff_mem_closure_am hH₁ T.isPositive_modulus).mpr hmod_am
      exact (mem_closure_isAbsolutelyNormAttaining_iff_modulus T).mpr hmod_an

private lemma calkinMk_sq_eq_smul_iff (hH : ¬ FiniteDimensional ℂ H) {P : H →L[ℂ] H}
    (hP : P.IsPositive) :
    (∃ α : ℝ, 0 ≤ α ∧ essentialSpectrum ℂ P = {(α : ℂ)}) ↔
      ∃ β : ℝ, 0 ≤ β ∧ essentialSpectrum ℂ (P ∘L P) = {(β : ℂ)} := by
  let _ := CStarAlgebra.spectralOrder (CalkinAlgebra ℂ H)
  have _ := CStarAlgebra.spectralOrderedRing (CalkinAlgebra ℂ H)
  have _ : NonUnitalContinuousFunctionalCalculus ℝ (CalkinAlgebra ℂ H) IsSelfAdjoint :=
    IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
  have _ : NonnegSpectrumClass ℝ (CalkinAlgebra ℂ H) :=
    CStarAlgebra.instNonnegSpectrumClass'
  have hP2 : (P ∘L P).IsPositive := by
    simpa only [hP.isSelfAdjoint.adjoint_eq] using isPositive_adjoint_comp_self P
  constructor
  · rintro ⟨α, hα, hess⟩
    refine ⟨α ^ 2, sq_nonneg α, essentialSpectrum_eq_singleton_of_calkinMk_eq hH ?_⟩
    change calkinMk ℂ H (P * P) = _
    rw [map_mul, calkinMk_eq_smul_of_essentialSpectrum_eq_singleton hP.isSelfAdjoint hess,
      ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, ← map_mul,
      ← Complex.ofReal_mul, ← sq]
  · rintro ⟨β, hβ, hess'⟩
    refine ⟨Real.sqrt β, Real.sqrt_nonneg β, essentialSpectrum_eq_singleton_of_calkinMk_eq hH ?_⟩
    have hc_sq : calkinMk ℂ H P * calkinMk ℂ H P = ((β : ℂ) • (1 : CalkinAlgebra ℂ H)) := by
      rw [← map_mul]
      exact calkinMk_eq_smul_of_essentialSpectrum_eq_singleton hP2.isSelfAdjoint hess'
    have hc_nn : (0 : CalkinAlgebra ℂ H) ≤ calkinMk ℂ H P := by
      have h0 : (0 : H →L[ℂ] H) ≤ P := nonneg_iff_isPositive.mpr hP
      have hsqrtP := CFC.sqrt_mul_sqrt_self P h0
      have hsqrt_sa : IsSelfAdjoint (CFC.sqrt P) := (CFC.sqrt_nonneg P).isSelfAdjoint
      have hstar : star (calkinMk ℂ H (CFC.sqrt P)) * calkinMk ℂ H (CFC.sqrt P) =
          calkinMk ℂ H P := by
        rw [star_calkinMk, hsqrt_sa.star_eq, ← map_mul, hsqrtP]
      rw [← hstar]
      exact star_mul_self_nonneg _
    have hc_sqrt : CFC.sqrt (calkinMk ℂ H P * calkinMk ℂ H P) = calkinMk ℂ H P :=
      CFC.sqrt_unique (a := calkinMk ℂ H P * calkinMk ℂ H P) (b := calkinMk ℂ H P) rfl hc_nn
    have hsmul_nn : (0 : CalkinAlgebra ℂ H) ≤ (Real.sqrt β : ℂ) • (1 : CalkinAlgebra ℂ H) := by
      let r : ℂ := (Real.sqrt (Real.sqrt β) : ℂ)
      have h : star (calkinMk ℂ H (r • (1 : H →L[ℂ] H))) *
          calkinMk ℂ H (r • (1 : H →L[ℂ] H)) = (Real.sqrt β : ℂ) • (1 : CalkinAlgebra ℂ H) := by
        rw [star_calkinMk, ← map_mul, star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
          smul_mul_smul_comm, mul_one, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (Real.sqrt_nonneg β), map_smul, map_one]
      rw [← h]; exact star_mul_self_nonneg _
    have hsmul_sq : ((Real.sqrt β : ℂ) • (1 : CalkinAlgebra ℂ H)) *
        ((Real.sqrt β : ℂ) • (1 : CalkinAlgebra ℂ H)) =
        (β : ℂ) • (1 : CalkinAlgebra ℂ H) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, ← map_mul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
    have hsmul_sqrt : CFC.sqrt ((β : ℂ) • (1 : CalkinAlgebra ℂ H)) =
        (Real.sqrt β : ℂ) • (1 : CalkinAlgebra ℂ H) :=
      CFC.sqrt_unique (a := (β : ℂ) • (1 : CalkinAlgebra ℂ H))
        (b := (Real.sqrt β : ℂ) • (1 : CalkinAlgebra ℂ H)) hsmul_sq hsmul_nn
    rw [← hc_sqrt, hc_sq, hsmul_sqrt]

/-- **Gram operator characterization of `closure 𝒜𝒩`**: a bounded operator `T : H₁ →L[ℂ] H₂` lies
in `closure 𝒜𝒩(H₁, H₂)` iff `T† ∘L T` lies in `closure 𝒜𝒩(H₁)`. -/
theorem mem_closure_isAbsolutelyNormAttaining_iff_adjoint_comp_self (T : H₁ →L[ℂ] H₂) :
    T ∈ closure {S : H₁ →L[ℂ] H₂ | IsAbsolutelyNormAttaining S} ↔
      (T† ∘L T) ∈ closure {S : H₁ →L[ℂ] H₁ | IsAbsolutelyNormAttaining S} := by
  by_cases hH₁ : FiniteDimensional ℂ H₁
  · exact iff_of_true (mem_closure_isAbsolutelyNormAttaining_of_finiteDimensional T)
      (mem_closure_isAbsolutelyNormAttaining_of_finiteDimensional (T† ∘L T))
  · rw [mem_closure_isAbsolutelyNormAttaining_iff_modulus,
      IsPositive.mem_closure_an_iff_essentialSpectrum_eq_singleton hH₁ T.isPositive_modulus,
      IsPositive.mem_closure_an_iff_essentialSpectrum_eq_singleton hH₁
        (isPositive_adjoint_comp_self T),
      ← T.modulus_comp_modulus]
    exact calkinMk_sq_eq_smul_iff hH₁ T.isPositive_modulus

end GeneralClosure

end ContinuousLinearMap

end PaperLib
