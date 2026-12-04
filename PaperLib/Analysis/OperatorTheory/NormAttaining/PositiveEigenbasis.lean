module

public import PaperLib.Analysis.OperatorTheory.NormAttaining.Characterization

import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.Normed.Lp.Diagonal.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Essential-Minimum-Modulus Characterization and Spectral Eigenbasis for Positive `𝒜𝒩` Operators

This module establishes the essential-minimum-modulus characterization of positive absolutely
norm-attaining (`𝒜𝒩`) operators on infinite-dimensional complex Hilbert spaces, the spectral
eigenbasis diagonalization theorem for positive `𝒜𝒩` operators across arbitrary dimensions,
spectral accumulation-point and decreasing-sequence structure theorems, and a concrete harmonic
example on `ℓ²(ℕ, ℂ)` via `harmonicDiagOp`.

## Main declarations

In `PaperLib.ContinuousLinearMap`:
* Essential-minimum-modulus characterizations:
  `IsPositive.essentialSpectrum_eq_singleton_essentialMinimumModulus`,
  `IsPositive.isAbsolutelyNormAttaining_iff_essentialSpectrum_singleton_essentialMinimumModulus`.
* Spectral eigenbasis diagonalization:
  `IsPositive.exists_hilbertBasis_eigenvectors_of_isAbsolutelyNormAttaining`.
* Spectral accumulation-point and decreasing-sequence structure:
  `IsPositive.accPt_spectrum_unique_of_isAbsolutelyNormAttaining`,
  `IsPositive.exists_strictAnti_tendsto_of_accPt_spectrum_of_isAbsolutelyNormAttaining`,
  `IsPositive.accPt_eq_of_not_finiteDimensional_ker_of_isAbsolutelyNormAttaining`.
* Concrete harmonic example:
  `PaperLib.ContinuousLinearMap.accPt_zero_spectrum_harmonicDiagOp`.
-/

public section

open Filter Metric Set Submodule Topology _root_.ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ENNReal lp

namespace PaperLib.ContinuousLinearMap

universe u

namespace IsPositive

section EssentialMinMod

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma not_finiteDimensional_iff_nontrivial_local (hH : ¬ FiniteDimensional ℂ H) :
    Nontrivial H := by
  by_contra h
  exact hH (have := not_nontrivial_iff_subsingleton.mp h; inferInstance)

/-- On an infinite-dimensional complex Hilbert space, every positive absolutely norm-attaining
operator has essential spectrum equal to the singleton `{essentialMinimumModulus P}`. -/
theorem essentialSpectrum_eq_singleton_essentialMinimumModulus
    (hH : ¬ FiniteDimensional ℂ H) {P : H →L[ℂ] H} (hP : P.IsPositive)
    (hAN : IsAbsolutelyNormAttaining P) :
    essentialSpectrum ℂ P = {(essentialMinimumModulus P : ℂ)} := by
  obtain ⟨α, _, hα, _⟩ :=
    (isAbsolutelyNormAttaining_iff_essentialSpectrum_singleton hH hP).mp hAN
  have hmem : (essentialMinimumModulus P : ℂ) ∈ essentialSpectrum ℂ P := by
    rw [← mem_realEssentialSpectrum_iff]
    have hm := mem_realEssentialSpectrum_modulus_essentialMinimumModulus hH P
    rwa [hP.modulus_eq] at hm
  rw [hα, mem_singleton_iff] at hmem
  rw [hα, hmem]

/-- **Ramesh essential-minimum-modulus characterization**: on an infinite-dimensional complex
Hilbert space, a positive operator `P` is absolutely norm-attaining iff `essentialSpectrum ℂ P` is
a singleton `{α}` and `realSpectrum P ∩ [minimumModulus P, essentialMinimumModulus P)` is
finite. -/
theorem isAbsolutelyNormAttaining_iff_essentialSpectrum_singleton_essentialMinimumModulus
    (hH : ¬ FiniteDimensional ℂ H) {P : H →L[ℂ] H} (hP : P.IsPositive) :
    IsAbsolutelyNormAttaining P ↔
      (∃ α : ℝ, essentialSpectrum ℂ P = {(α : ℂ)}) ∧
        (realSpectrum P ∩ Set.Ico (minimumModulus P) (essentialMinimumModulus P)).Finite := by
  rw [isAbsolutelyNormAttaining_iff_essentialSpectrum_singleton hH hP]
  have hnt : Nontrivial H := not_finiteDimensional_iff_nontrivial_local hH
  have hmem_ess : (essentialMinimumModulus P : ℂ) ∈ essentialSpectrum ℂ P := by
    rw [← mem_realEssentialSpectrum_iff]
    have hm := mem_realEssentialSpectrum_modulus_essentialMinimumModulus hH P
    rwa [hP.modulus_eq] at hm
  constructor
  · rintro ⟨α, _, hα, hfin⟩
    have hα_eq : essentialMinimumModulus P = α := by
      have hm := hmem_ess
      rw [hα, mem_singleton_iff] at hm
      exact Complex.ofReal_injective hm
    refine ⟨⟨α, hα⟩, hfin.subset ?_⟩
    intro t ⟨ht_spec, ht_lo, ht_hi⟩
    exact ⟨ht_spec, (minimumModulus_nonneg P).trans ht_lo, hα_eq ▸ ht_hi⟩
  · rintro ⟨⟨α, hα⟩, hfin⟩
    have hα_eq : essentialMinimumModulus P = α := by
      have hm := hmem_ess
      rw [hα, mem_singleton_iff] at hm
      exact Complex.ofReal_injective hm
    refine ⟨α, hα_eq ▸ essentialMinimumModulus_nonneg hH P, hα, hfin.subset ?_⟩
    intro t ⟨ht_spec, _, ht_hi⟩
    exact ⟨ht_spec, (isLeast_realSpectrum_minimumModulus hP).2 ht_spec, hα_eq.symm ▸ ht_hi⟩

end EssentialMinMod

section SpectralEigenbasis

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSelfAdjoint_real_smul_one (c : ℝ) :
    IsSelfAdjoint ((c : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]

/-- **Pandey--Paulsen spectral eigenbasis and diagonalization theorem**: every positive absolutely
norm-attaining operator `P` on a complex Hilbert space `H` (of arbitrary dimension) admits a
Hilbert basis `b` of eigenvectors with nonnegative real eigenvalues `β` such that `P` expands as
the eigenbasis series, every nonempty subset of indices attains its maximum eigenvalue,
`spectrum ℂ P` is the closure of `β`, and the range of `β` is countable. -/
theorem exists_hilbertBasis_eigenvectors_of_isAbsolutelyNormAttaining
    {P : H →L[ℂ] H} (hP : P.IsPositive) (hAN : IsAbsolutelyNormAttaining P) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (β : ι → ℝ),
      (∀ i, 0 ≤ β i ∧ P (b i) = (β i : ℂ) • b i) ∧
      (∀ x : H, HasSum (fun i ↦ ((β i : ℂ) * ⟪b i, x⟫_ℂ) • b i) (P x)) ∧
      (∀ Γ : Set ι, Γ.Nonempty → ∃ i ∈ Γ, ∀ j ∈ Γ, β j ≤ β i) ∧
      closure (Complex.ofReal '' Set.range β) = spectrum ℂ P ∧
      (Set.range β).Countable := by
  obtain ⟨α, hA_comp⟩ : ∃ α : ℝ, IsCompactOperator (P - (α : ℂ) • (1 : H →L[ℂ] H)) := by
    by_cases hH : FiniteDimensional ℂ H
    · refine ⟨0, ?_⟩
      have hfr : (P : H →ₗ[ℂ] H).HasFiniteRange :=
        Module.Finite.iff_fg.mp (inferInstance : FiniteDimensional ℂ (P : H →ₗ[ℂ] H).range)
      simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using hfr.isCompactOperator
    · obtain ⟨α, K, F, _, _, hK_comp, _, hF_fr, _, _, hP_eq⟩ :=
        (isAbsolutelyNormAttaining_iff_exists_compact_sub_finiteRank hH hP).mp hAN
      refine ⟨α, ?_⟩
      have hsub : P - (α : ℂ) • (1 : H →L[ℂ] H) = K - F := by rw [hP_eq]; abel
      rw [hsub]
      exact hK_comp.sub hF_fr.isCompactOperator
  let A : H →L[ℂ] H := P - (α : ℂ) • (1 : H →L[ℂ] H)
  have hA_sa : IsSelfAdjoint A := hP.isSelfAdjoint.sub (isSelfAdjoint_real_smul_one α)
  have hA_symm : (A : H →ₗ[ℂ] H).IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hA_sa
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    _root_.ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hA_comp hA_symm
  have hb_eval : ∀ i : s, (b i : H) = (i : H) := fun i ↦ congrArg (fun f ↦ f i) hb_coe
  have hP_eig_c : ∀ i : s, P (b i) = (nu i + (α : ℂ)) • b i := fun i ↦ by
    have hmem := (Module.End.hasEigenvector_iff.mp (hev i)).1
    have hA_eq : A (b i) = nu i • b i := by
      rw [hb_eval i]
      exact Module.End.mem_eigenspace_iff.mp hmem
    have hP_eq : P (b i) = A (b i) + (α : ℂ) • b i := by
      dsimp only [A]
      simp only [sub_apply, smul_apply, one_apply_eq_self, sub_add_cancel]
    rw [hP_eq, hA_eq, add_smul]
  let β : s → ℝ := fun i ↦ (⟪b i, P (b i)⟫_ℂ).re
  have hinner_eq : ∀ i : s, ⟪b i, P (b i)⟫_ℂ = nu i + (α : ℂ) := fun i ↦ by
    rw [hP_eig_c i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hβ_cast : ∀ i : s, (β i : ℂ) = nu i + (α : ℂ) := fun i ↦ by
    have hsym : starRingEnd ℂ ⟪b i, P (b i)⟫_ℂ = ⟪b i, P (b i)⟫_ℂ := by
      rw [inner_conj_symm]
      exact hP.isSymmetric (b i) (b i)
    have him : (⟪b i, P (b i)⟫_ℂ).im = 0 := by
      have h1 := congrArg Complex.im hsym
      rw [Complex.conj_im] at h1
      linarith
    rw [← hinner_eq i]
    exact Complex.ext rfl him.symm
  have hPb : ∀ i : s, P (b i) = (β i : ℂ) • b i := fun i ↦ by
    rw [hβ_cast i]; exact hP_eig_c i
  have hβ_nn : ∀ i : s, 0 ≤ β i := fun i ↦ by
    simpa [β, RCLike.re_eq_complex_re] using hP.re_inner_nonneg_right (b i)
  refine ⟨s, b, β, fun i ↦ ⟨hβ_nn i, hPb i⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    have hsum := P.hasSum_smul_repr_of_apply_eq_smul b (fun i ↦ (β i : ℂ)) hPb x
    refine hsum.congr_fun fun i ↦ ?_
    rw [b.repr_apply_apply x i, smul_smul]
  · intro Γ hΓ
    let M : Submodule ℂ H := (Submodule.span ℂ (b '' Γ)).topologicalClosure
    have hMcl : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
    have hb_in_M : ∀ j ∈ Γ, b j ∈ M := fun j hj ↦
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    obtain ⟨k₀, hk₀⟩ := hΓ
    have hMne : M ≠ ⊥ := fun hbot ↦ by
      have h0 : b k₀ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hb_in_M k₀ hk₀)
      have h1 := b.orthonormal.1 k₀
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hntM : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
    let PM : M →L[ℂ] H := P ∘L M.subtypeL
    obtain ⟨u, hu1, hPu⟩ := (isNormAttaining_iff_exists_norm_eq_one PM).mp
      ((isAbsolutelyNormAttaining_iff P).mp hAN M hMcl hMne)
    have hu1_H : ‖(u : H)‖ = 1 := hu1
    have hnot_mem : ∀ i ∉ Γ, ⟪b i, (u : H)⟫_ℂ = 0 := fun i hi ↦ by
      let W : Submodule ℂ H := (innerSL ℂ (b i)).ker
      have hWcl : IsClosed (W : Set H) := (innerSL ℂ (b i)).isClosed_ker
      have hspan_le : Submodule.span ℂ (b '' Γ) ≤ W := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        change (innerSL ℂ (b i)) (b j) = 0
        rw [innerSL_apply_apply]
        exact b.orthonormal.2 fun h ↦ hi (h ▸ hj)
      have hM_le : M ≤ W := Submodule.topologicalClosure_minimal _ hspan_le hWcl
      change (innerSL ℂ (b i)) (u : H) = 0
      exact hM_le u.2
    have hP_orth : Pairwise fun i j ↦ ⟪P (b i), P (b j)⟫_ℂ = 0 := fun i j hij ↦ by
      dsimp only
      rw [hPb i, hPb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero,
        mul_zero]
    have hPbi_norm : ∀ i : s, ‖P (b i)‖ = β i := fun i ↦ by
      rw [hPb i, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hβ_nn i), b.orthonormal.1 i,
        mul_one]
    have hpyth := b.hasSum_norm_sq_inner_mul_norm_sq_apply hP_orth (u : H)
    simp_rw [hPbi_norm] at hpyth
    have hparseval := b.hasSum_norm_sq_inner (u : H)
    obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : s, ⟪b i₀, (u : H)⟫_ℂ ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : ‖(u : H)‖ ^ 2 = 0 :=
        hparseval.unique (by convert hasSum_zero with i; simp [h i])
      rw [hu1_H, one_pow] at h0
      norm_num at h0
    have hi₀_mem : i₀ ∈ Γ := by
      by_contra hi₀_nmem
      exact hi₀_ne (hnot_mem i₀ hi₀_nmem)
    have hle_PM : ∀ j ∈ Γ, β j ≤ ‖PM‖ := fun j hj ↦ by
      let w : M := ⟨b j, hb_in_M j hj⟩
      have hw1 : ‖w‖ = 1 := b.orthonormal.1 j
      calc β j = ‖P (b j)‖ := (hPbi_norm j).symm
        _ = ‖PM w‖ := rfl
        _ ≤ ‖PM‖ * ‖w‖ := PM.le_opNorm w
        _ = ‖PM‖ := by rw [hw1, mul_one]
    have hPM_le : ‖PM‖ ≤ β i₀ := by
      by_contra hlt
      push Not at hlt
      have hterm_le : ∀ i : s,
          ‖⟪b i, (u : H)⟫_ℂ‖ ^ 2 * β i ^ 2 ≤ ‖⟪b i, (u : H)⟫_ℂ‖ ^ 2 * ‖PM‖ ^ 2 := fun i ↦ by
        by_cases hi : i ∈ Γ
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hβ_nn i) (hle_PM i hi) 2) (sq_nonneg _)
        · simp [hnot_mem i hi]
      have hk_pos : 0 < ‖⟪b i₀, (u : H)⟫_ℂ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀_ne)
      have hterm_lt :
          ‖⟪b i₀, (u : H)⟫_ℂ‖ ^ 2 * β i₀ ^ 2 < ‖⟪b i₀, (u : H)⟫_ℂ‖ ^ 2 * ‖PM‖ ^ 2 :=
        mul_lt_mul_of_pos_left ((sq_lt_sq₀ (hβ_nn i₀) (norm_nonneg PM)).mpr hlt) hk_pos
      have htsum_lt :=
        hpyth.summable.tsum_lt_tsum hterm_le hterm_lt (hparseval.mul_right (‖PM‖ ^ 2)).summable
      rw [hpyth.tsum_eq, (hparseval.mul_right (‖PM‖ ^ 2)).tsum_eq,
        show P (u : H) = PM u from rfl, hPu, hu1_H, one_pow, one_mul] at htsum_lt
      exact lt_irrefl _ htsum_lt
    exact ⟨i₀, hi₀_mem, fun j hj ↦ (hle_PM j hj).trans hPM_le⟩
  · have hβ_le_norm : ∀ i : s, ‖(β i : ℂ)‖ ≤ ‖P‖ := fun i ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hβ_nn i)]
      calc β i = β i * 1 := (mul_one _).symm
        _ = β i * ‖b i‖ := by rw [b.orthonormal.1 i]
        _ = ‖(β i : ℂ) • b i‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hβ_nn i)]
        _ = ‖P (b i)‖ := by rw [hPb i]
        _ ≤ ‖P‖ * ‖b i‖ := P.le_opNorm (b i)
        _ = ‖P‖ * 1 := by rw [b.orthonormal.1 i]
        _ = ‖P‖ := mul_one _
    let d : ℓ^∞(s, ℂ) := ⟨fun i : s ↦ (β i : ℂ), memℓp_infty ⟨‖P‖, by
      rintro _ ⟨i, rfl⟩; exact hβ_le_norm i⟩⟩
    have hconj : b.repr.conjStarAlgEquiv P = lp.diagonalCLM (p := 2) d := by
      refine _root_.ContinuousLinearMap.ext fun y ↦ lp.ext (funext fun i ↦ ?_)
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, lp.diagonalCLM_apply]
      have hsym : ⟪P (b i), b.repr.symm y⟫_ℂ = ⟪b i, P (b.repr.symm y)⟫_ℂ :=
        hP.isSymmetric (b i) (b.repr.symm y)
      rw [b.repr_apply_apply, ← hsym, hPb i, inner_smul_left, Complex.conj_ofReal,
        ← b.repr_apply_apply, b.repr.apply_symm_apply]
    have hspec : spectrum ℂ P = spectrum ℂ (lp.diagonalCLM (p := 2) d) := by
      rw [← hconj]
      exact (AlgEquiv.spectrum_eq b.repr.conjStarAlgEquiv.toAlgEquiv P).symm
    rw [hspec, lp.spectrum_diagonalCLM d]
    have hrng : (Set.range fun i : s ↦ (d i : ℂ)) = Complex.ofReal '' Set.range β := by
      ext z; simp [d]
    exact congrArg closure hrng.symm
  · let f : ℝ → ℂ := fun t ↦ (t : ℂ) - (α : ℂ)
    have hf_inj : Function.Injective f := fun t₁ t₂ h ↦
      Complex.ofReal_injective (sub_left_injective h)
    have hsub :
        Set.range β ⊆ f ⁻¹' {μ : ℂ | Module.End.HasEigenvalue (A : Module.End ℂ H) μ} := by
      rintro _ ⟨i, rfl⟩
      have hnu : f (β i) = nu i := by
        dsimp only [f]
        rw [hβ_cast i, add_sub_cancel_right]
      change Module.End.HasEigenvalue (A : Module.End ℂ H) (f (β i))
      rw [hnu]
      exact Module.End.hasEigenvalue_of_hasEigenvector (hev i)
    exact (hA_comp.countable_eigenvalues.preimage hf_inj).mono hsub

end SpectralEigenbasis

section SpectralAccumulation

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma mem_essentialSpectrum_of_accPt_spectrum {P : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    {l : ℂ} (hl : AccPt l (𝓟 (spectrum ℂ P))) : l ∈ essentialSpectrum ℂ P := by
  have hcl : IsClosed (spectrum ℂ P) := spectrum.isClosed P
  have hmem : l ∈ spectrum ℂ P :=
    hcl.closure_eq ▸ mem_closure_iff_clusterPt.mpr
      ((accPt_iff_clusterPt.mp hl).mono inf_le_right)
  by_contra hnot_ess
  exact ((mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hP).mp
    ⟨hmem, hnot_ess⟩).2.1 hl

private lemma not_finiteDimensional_of_accPt_spectrum {P : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    {l : ℂ} (hl : AccPt l (𝓟 (spectrum ℂ P))) : ¬ FiniteDimensional ℂ H := fun _ ↦ by
  have hmem := mem_essentialSpectrum_of_accPt_spectrum hP hl
  rw [essentialSpectrum_eq_empty_of_finiteDimensional P] at hmem
  exact hmem

private lemma realSpectrum_nonneg_of_isPositive {P : H →L[ℂ] H} (hP : P.IsPositive)
    {t : ℝ} (ht : t ∈ realSpectrum P) : 0 ≤ t := by
  by_cases hH : Nontrivial H
  · exact (minimumModulus_nonneg P).trans ((isLeast_realSpectrum_minimumModulus hP).2 ht)
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    simp [mem_realSpectrum_iff, spectrum.of_subsingleton] at ht

/-- For a positive absolutely norm-attaining operator `P`, `spectrum ℂ P` has at most one
accumulation point. -/
theorem accPt_spectrum_unique_of_isAbsolutelyNormAttaining
    {P : H →L[ℂ] H} (hP : P.IsPositive) (hAN : IsAbsolutelyNormAttaining P) :
    ∀ x y : ℂ, AccPt x (𝓟 (spectrum ℂ P)) → AccPt y (𝓟 (spectrum ℂ P)) → x = y := by
  intro x y hx hy
  have hH : ¬ FiniteDimensional ℂ H :=
    not_finiteDimensional_of_accPt_spectrum hP.isSelfAdjoint hx
  obtain ⟨α, _, hα⟩ := essentialSpectrum_eq_singleton_of_isAbsolutelyNormAttaining hH hP hAN
  have hx_ess := mem_essentialSpectrum_of_accPt_spectrum hP.isSelfAdjoint hx
  have hy_ess := mem_essentialSpectrum_of_accPt_spectrum hP.isSelfAdjoint hy
  rw [hα, mem_singleton_iff] at hx_ess hy_ess
  exact hx_ess.trans hy_ess.symm

/-- If `l` is an accumulation point of `spectrum ℂ P` for a positive absolutely norm-attaining
operator `P`, then `l = (α : ℂ)` for a real `α ≥ 0` and there exists a strictly decreasing
sequence `a : ℕ → ℝ` in `realSpectrum P` converging to `α`. -/
theorem exists_strictAnti_tendsto_of_accPt_spectrum_of_isAbsolutelyNormAttaining
    {P : H →L[ℂ] H} (hP : P.IsPositive) (hAN : IsAbsolutelyNormAttaining P) :
    ∀ l : ℂ, AccPt l (𝓟 (spectrum ℂ P)) →
      ∃ α : ℝ, l = (α : ℂ) ∧ ∃ a : ℕ → ℝ, StrictAnti a ∧ (∀ n, a n ∈ realSpectrum P) ∧
        Tendsto a atTop (𝓝 α) := by
  intro l hl
  have hH : ¬ FiniteDimensional ℂ H :=
    not_finiteDimensional_of_accPt_spectrum hP.isSelfAdjoint hl
  obtain ⟨α, _, hα, hfin⟩ :=
    (isAbsolutelyNormAttaining_iff_essentialSpectrum_singleton hH hP).mp hAN
  have hl_ess := mem_essentialSpectrum_of_accPt_spectrum hP.isSelfAdjoint hl
  rw [hα, mem_singleton_iff] at hl_ess
  refine ⟨α, hl_ess, ?_⟩
  rw [hl_ess] at hl
  have hnot_mem : α ∉ realSpectrum P ∩ Set.Ico 0 α := fun h ↦ lt_irrefl α h.2.2
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.isOpen_iff.mp hfin.isClosed.isOpen_compl α hnot_mem
  have hex : ∀ r : ℝ, 0 < r → ∃ t ∈ realSpectrum P, α < t ∧ t < α + r := fun r hr ↦ by
    have hδ : 0 < min δ₀ r := lt_min hδ₀_pos hr
    obtain ⟨z, ⟨hz_ne, hz_spec⟩, hz_ball⟩ :=
      ((accPt_iff_frequently.mp hl).and_eventually (Metric.ball_mem_nhds (α : ℂ) hδ)).exists
    have hz_eq : ((z.re : ℝ) : ℂ) = z := (hP.isSelfAdjoint.mem_spectrum_eq_re hz_spec).symm
    let t : ℝ := z.re
    have ht_spec : t ∈ realSpectrum P := by rwa [mem_realSpectrum_iff, hz_eq]
    have ht_ne : t ≠ α := fun heq ↦ hz_ne (by dsimp only [t] at heq; rw [← hz_eq, heq])
    have ht_dist : |t - α| < min δ₀ r := by
      have hb := Metric.mem_ball.mp hz_ball
      rwa [← hz_eq, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at hb
    have ht_ball0 : t ∈ Metric.ball α δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact ht_dist.trans_le (min_le_left _ _)
    have ht_not_Ico : t ∉ realSpectrum P ∩ Set.Ico 0 α := hδ₀ ht_ball0
    have ht_nn : 0 ≤ t := realSpectrum_nonneg_of_isPositive hP ht_spec
    have ht_ge : α ≤ t := by
      by_contra hlt
      push Not at hlt
      exact ht_not_Ico ⟨ht_spec, ht_nn, hlt⟩
    have ht_lt : t < α + r := by
      have h1 : |t - α| < r := ht_dist.trans_le (min_le_right _ _)
      linarith [(abs_lt.mp h1).2]
    exact ⟨t, ht_spec, lt_of_le_of_ne ht_ge ht_ne.symm, ht_lt⟩
  let Q := {t : ℝ // t ∈ realSpectrum P ∧ α < t}
  have h0 : ∃ t : ℝ, t ∈ realSpectrum P ∧ α < t ∧ t < α + 1 := hex 1 one_pos
  let q₀ : Q :=
    ⟨Classical.choose h0, (Classical.choose_spec h0).1, (Classical.choose_spec h0).2.1⟩
  have hq₀_bd : q₀.1 < α + 1 := (Classical.choose_spec h0).2.2
  let step (n : ℕ) (q : Q) :
      {t : ℝ // (t ∈ realSpectrum P ∧ α < t) ∧ t < q.1 ∧ t < α + 1 / ((n : ℝ) + 2)} := by
    have hr : 0 < min (q.1 - α) (1 / ((n : ℝ) + 2)) :=
      lt_min (sub_pos.mpr q.2.2) (by positivity)
    have hspec := Classical.choose_spec (hex _ hr)
    refine ⟨_, ⟨hspec.1, hspec.2.1⟩, ?_, ?_⟩
    · have h1 := hspec.2.2
      linarith [min_le_left (q.1 - α) (1 / ((n : ℝ) + 2))]
    · have h1 := hspec.2.2
      linarith [min_le_right (q.1 - α) (1 / ((n : ℝ) + 2))]
  let seq : ℕ → Q := Nat.rec q₀ fun n q ↦ ⟨(step n q).1, (step n q).2.1⟩
  refine ⟨fun n ↦ (seq n).1, strictAnti_nat_of_succ_lt fun n ↦ (step n (seq n)).2.2.1,
    fun n ↦ (seq n).2.1, ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ α + 1 / ((n : ℝ) + 1)) atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ (seq n).2.2.le) (fun n ↦ ?_)
  cases n with
  | zero => simpa [seq] using hq₀_bd.le
  | succ k =>
    have hk := (step k (seq k)).2.2.2
    have hseq : (seq (k + 1)).1 = (step k (seq k)).1 := rfl
    have heq : 1 / (((k + 1 : ℕ) : ℝ) + 1) = 1 / ((k : ℝ) + 2) := by push_cast; ring
    linarith

/-- If `l` is an accumulation point of `spectrum ℂ P` for a positive absolutely norm-attaining
operator `P` and `γ` is an eigenvalue of `P` with infinite-dimensional eigenspace, then
`l = (γ : ℂ)`. -/
theorem accPt_eq_of_not_finiteDimensional_ker_of_isAbsolutelyNormAttaining
    {P : H →L[ℂ] H} (hP : P.IsPositive) (hAN : IsAbsolutelyNormAttaining P)
    {l : ℂ} {γ : ℝ} (hl : AccPt l (𝓟 (spectrum ℂ P)))
    (hker : ¬ FiniteDimensional ℂ (P - (γ : ℂ) • (1 : H →L[ℂ] H)).ker) :
    l = (γ : ℂ) := by
  have hH : ¬ FiniteDimensional ℂ H :=
    not_finiteDimensional_of_accPt_spectrum hP.isSelfAdjoint hl
  obtain ⟨α, _, hα⟩ := essentialSpectrum_eq_singleton_of_isAbsolutelyNormAttaining hH hP hAN
  have hl_ess : l ∈ essentialSpectrum ℂ P :=
    mem_essentialSpectrum_of_accPt_spectrum hP.isSelfAdjoint hl
  have hγ_ess : (γ : ℂ) ∈ essentialSpectrum ℂ P := by
    rw [mem_essentialSpectrum_iff]
    intro hF
    exact hker hF.finite_ker
  rw [hα, mem_singleton_iff] at hl_ess hγ_ess
  exact hl_ess.trans hγ_ess.symm

end SpectralAccumulation

end IsPositive

section HarmonicWitness

private lemma isPositive_harmonicDiagOp : harmonicDiagOp.IsPositive := by
  rw [harmonicDiagOp_def, lp.isPositive_diagonalCLM_iff]
  intro n
  rw [harmonicDiagSeq_apply, Complex.zero_le_real]
  positivity

private lemma isAbsolutelyNormAttaining_harmonicDiagOp_local :
    IsAbsolutelyNormAttaining harmonicDiagOp :=
  PaperLib.IsCompactOperator.isAbsolutelyNormAttaining isCompactOperator_harmonicDiagOp

/-- `0` is an accumulation point of `spectrum ℂ harmonicDiagOp`. -/
theorem accPt_zero_spectrum_harmonicDiagOp :
    AccPt (0 : ℂ) (𝓟 (spectrum ℂ harmonicDiagOp)) := by
  rw [accPt_iff_frequently, Filter.frequently_iff]
  intro U hU
  have hlim : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨n, hn⟩ := (hlim.eventually hU).exists
  refine ⟨((1 / ((n : ℝ) + 1) : ℝ) : ℂ), hn, Complex.ofReal_ne_zero.mpr (by positivity), ?_⟩
  rw [harmonicDiagOp_def, lp.mem_spectrum_diagonalCLM_iff]
  exact subset_closure ⟨n, harmonicDiagSeq_apply n⟩

/-- Concrete sharpness witness on `ℓ²(ℕ, ℂ)`: `harmonicDiagOp` is positive and absolutely
norm-attaining, `0` is an accumulation point of `spectrum ℂ harmonicDiagOp` approached from
above by the strictly decreasing sequence `n ↦ 1 / (n + 1)` in `realSpectrum harmonicDiagOp`,
whereas no strictly increasing sequence exists in `realSpectrum harmonicDiagOp`. -/
private theorem harmonicDiagOp_spectral_strictAnti_witness :
    harmonicDiagOp.IsPositive ∧ IsAbsolutelyNormAttaining harmonicDiagOp ∧
      AccPt (0 : ℂ) (𝓟 (spectrum ℂ harmonicDiagOp)) ∧
      StrictAnti (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, 1 / ((n : ℝ) + 1) ∈ realSpectrum harmonicDiagOp) ∧
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) ∧
      ¬ ∃ b : ℕ → ℝ, StrictMono b ∧ ∀ n, b n ∈ realSpectrum harmonicDiagOp := by
  refine ⟨isPositive_harmonicDiagOp, isAbsolutelyNormAttaining_harmonicDiagOp_local,
    accPt_zero_spectrum_harmonicDiagOp, ?_, ?_,
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  · intro m n hmn
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1)
  · intro n
    rw [mem_realSpectrum_iff, harmonicDiagOp_def, lp.mem_spectrum_diagonalCLM_iff]
    exact subset_closure ⟨n, harmonicDiagSeq_apply n⟩
  · exact not_exists_strictMono_realSpectrum_of_isAbsolutelyNormAttaining
      isPositive_harmonicDiagOp isAbsolutelyNormAttaining_harmonicDiagOp_local

end HarmonicWitness

end PaperLib.ContinuousLinearMap
