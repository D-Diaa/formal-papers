module

public import PaperLib.Analysis.OperatorTheory.NormAttaining.MinimumModulus

import PaperLib.Analysis.NormaloidOperator.Basic
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Spectral Singleton Obstructions and Harmonic Witnesses for `𝒜𝒩` and `𝒜ℳ`

This module proves the harmonic separation witnesses on `ℓ²(ℕ, ℂ)` showing `𝒜𝒩 ⊄ ℳ` and
`𝒜ℳ ⊄ 𝒩`, and establishes the essential-spectrum singleton theorem for positive absolutely
norm-attaining (`𝒜𝒩`) and absolutely minimum-attaining (`𝒜ℳ`) operators on complex Hilbert spaces.

## Main declarations

* Separation witnesses on `ℓ²(ℕ, ℂ)`:
  `PaperLib.ContinuousLinearMap.isAbsolutelyNormAttaining_harmonicDiagOp`,
  `PaperLib.ContinuousLinearMap.not_isMinimumAttaining_harmonicDiagOp`,
  `PaperLib.ContinuousLinearMap.not_isAbsolutelyMinimumAttaining_harmonicDiagOp`,
  `PaperLib.ContinuousLinearMap.not_isNormAttaining_one_sub_half_harmonicDiagOp`,
  `PaperLib.ContinuousLinearMap.not_isAbsolutelyNormAttaining_one_sub_half_harmonicDiagOp`,
  `PaperLib.ContinuousLinearMap.isAbsolutelyMinimumAttaining_one_sub_half_harmonicDiagOp`.
* Spectral sequence and infinite-multiplicity obstructions:
  `PaperLib.ContinuousLinearMap.not_exists_strictMono_realSpectrum_of_isAbsolutelyNormAttaining`,
  `PaperLib.ContinuousLinearMap.not_exists_strictAnti_realSpectrum_of_isAbsolutelyMinimumAttaining`,
  `PaperLib.ContinuousLinearMap.not_two_infiniteDimensional_ker_of_isAbsolutelyNormAttaining`,
  `PaperLib.ContinuousLinearMap.not_two_infiniteDimensional_ker_of_isAbsolutelyMinimumAttaining`.
* Essential-spectrum singleton theorems:
  `PaperLib.ContinuousLinearMap.essentialSpectrum_eq_singleton_of_isAbsolutelyNormAttaining`,
  `PaperLib.ContinuousLinearMap.essentialSpectrum_eq_singleton_of_isAbsolutelyMinimumAttaining`.
-/

public section

open Filter MeasureTheory Metric Set Submodule Topology _root_.ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ENNReal NNReal ComplexOrder

namespace PaperLib.ContinuousLinearMap

/-! ### Separation witnesses on `ℓ²(ℕ, ℂ)` -/

section HarmonicSeparationWitnesses

/-- The harmonic diagonal operator `harmonicDiagOp` is absolutely norm-attaining (being compact). -/
theorem isAbsolutelyNormAttaining_harmonicDiagOp : IsAbsolutelyNormAttaining harmonicDiagOp :=
  PaperLib.IsCompactOperator.isAbsolutelyNormAttaining isCompactOperator_harmonicDiagOp

private lemma isPositive_harmonicDiagOp : harmonicDiagOp.IsPositive := by
  rw [harmonicDiagOp_def, lp.isPositive_diagonalCLM_iff]
  intro n
  rw [harmonicDiagSeq_apply, Complex.zero_le_real]
  positivity

private lemma nontrivial_l2_nat_local : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := by
  refine ⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ ?_⟩
  have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h
  simp at h0

/-- `harmonicDiagOp` is not minimum-attaining on `ℓ²(ℕ, ℂ)`. -/
theorem not_isMinimumAttaining_harmonicDiagOp : ¬ IsMinimumAttaining harmonicDiagOp := by
  have := nontrivial_l2_nat_local
  rw [IsPositive.isMinimumAttaining_iff_ker_sub_minimumModulus_ne_bot isPositive_harmonicDiagOp,
    IsPositive.minimumModulus_eq_rayleighInf isPositive_harmonicDiagOp, rayleighInf_harmonicDiagOp]
  simp [ker_harmonicDiagOp]

/-- `harmonicDiagOp` is not absolutely minimum-attaining on `ℓ²(ℕ, ℂ)`. -/
theorem not_isAbsolutelyMinimumAttaining_harmonicDiagOp :
    ¬ IsAbsolutelyMinimumAttaining harmonicDiagOp :=
  have := nontrivial_l2_nat_local
  fun h ↦ not_isMinimumAttaining_harmonicDiagOp h.isMinimumAttaining

private lemma norm_harmonicDiagOp_le_one : ‖harmonicDiagOp‖ ≤ 1 := by
  rw [harmonicDiagOp_def, lp.norm_diagonalCLM]
  refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
  rw [harmonicDiagSeq_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by linarith) (by positivity)

private lemma isPositive_one_sub_half_harmonicDiagOp :
    (1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp).IsPositive := by
  have hsa : IsSelfAdjoint (1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp :
      lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
    refine (IsSelfAdjoint.one _).sub ?_
    rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal,
      isSelfAdjoint_harmonicDiagOp.star_eq]
  refine isPositive_def'.mpr ⟨hsa, fun x ↦ ?_⟩
  have hle : (⟪harmonicDiagOp x, x⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
    calc (⟪harmonicDiagOp x, x⟫_ℂ).re ≤ ‖harmonicDiagOp x‖ * ‖x‖ := by
          simpa [RCLike.re_eq_complex_re] using re_inner_le_norm (𝕜 := ℂ) (harmonicDiagOp x) x
      _ ≤ (‖harmonicDiagOp‖ * ‖x‖) * ‖x‖ := by gcongr; exact harmonicDiagOp.le_opNorm x
      _ ≤ (1 * ‖x‖) * ‖x‖ := by gcongr; exact norm_harmonicDiagOp_le_one
      _ = ‖x‖ ^ 2 := by ring
  change 0 ≤ RCLike.re ⟪x - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp x, x⟫_ℂ
  simp only [inner_sub_left, map_sub, inner_smul_left, Complex.conj_ofReal,
    RCLike.re_eq_complex_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖x‖]

private lemma norm_one_sub_half_harmonicDiagOp_le_one :
    ‖(1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp)‖ ≤ 1 := by
  set S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp
  refine S.opNorm_le_bound zero_le_one fun y ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsy := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (S y)
  have hy := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
  have hle_term : ∀ n : ℕ, ‖S y n‖ ^ 2 ≤ ‖y n‖ ^ 2 := fun n ↦ by
    have hSn : S y n = ((1 - 1 / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) * y n := by
      have h1 : S y = y - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp y := rfl
      rw [h1, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        harmonicDiagOp_apply]
      have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      push_cast; field_simp [hne]
    rw [hSn, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h01 : 0 ≤ 1 - 1 / (2 * ((n : ℝ) + 1)) := by
      linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1)) (by positivity)]
    have hle1 : (1 - 1 / (2 * ((n : ℝ) + 1))) ^ 2 ≤ 1 := by
      nlinarith [show (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) by positivity]
    nlinarith [sq_nonneg ‖y n‖]
  exact hasSum_le hle_term (by simpa using hsy) (by simpa using hy)

/-- `1 - (1/2) • harmonicDiagOp` is not norm-attaining on `ℓ²(ℕ, ℂ)`. -/
theorem not_isNormAttaining_one_sub_half_harmonicDiagOp :
    ¬ IsNormAttaining (1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp) := by
  have := nontrivial_l2_nat_local
  set S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp
  have hSnorm : ‖S‖ = 1 := by
    refine le_antisymm norm_one_sub_half_harmonicDiagOp_le_one
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    let eN : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 N (1 : ℂ)
    have heN1 : ‖eN‖ = 1 := by simp [eN]
    have hSeN : ‖S eN‖ = 1 - 1 / (2 * ((N : ℝ) + 1)) := by
      have heq : S eN = ((1 - 1 / (2 * ((N : ℝ) + 1)) : ℝ) : ℂ) • eN := by
        ext k
        have h1 : S eN = eN - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp eN := rfl
        rw [h1, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, harmonicDiagOp_apply, lp.single_apply]
        by_cases hk : k = N
        · subst hk; simp; have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          field_simp [hne]
        · simp [Pi.single_eq_of_ne hk]
      rw [heq, norm_smul, heN1, mul_one, Complex.norm_real, Real.norm_of_nonneg]
      linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ 2 * ((N : ℝ) + 1)) (by positivity)]
    have hle : 1 - 1 / (2 * ((N : ℝ) + 1)) ≤ ‖S‖ := by
      have := S.le_opNorm eN; rw [heN1, mul_one, hSeN] at this; exact this
    have hεN : 1 / (2 * ((N : ℝ) + 1)) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(div_lt_iff₀ hε).mp hN]
    linarith
  rw [IsPositive.isNormAttaining_iff_ker_sub_norm_ne_bot isPositive_one_sub_half_harmonicDiagOp,
    hSnorm]
  intro hne
  obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hDv : harmonicDiagOp v = 0 := by
    have h1 : S v - v = 0 := by
      have hker' : (S - (1 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) v = 0 :=
        hv_ker
      simpa only [sub_apply, one_smul, one_apply_eq_self] using hker'
    have h2 : -(((1 / 2 : ℝ) : ℂ) • harmonicDiagOp v) = 0 := by
      have hs : S v = v - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp v := rfl
      rw [hs, sub_sub_cancel_left] at h1; exact h1
    exact (smul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_left
      (Complex.ofReal_ne_zero.mpr (by norm_num))
  exact hv0 ((Submodule.mem_bot ℂ).mp (ker_harmonicDiagOp ▸ hDv))

/-- `1 - (1/2) • harmonicDiagOp` is not absolutely norm-attaining on `ℓ²(ℕ, ℂ)`. -/
theorem not_isAbsolutelyNormAttaining_one_sub_half_harmonicDiagOp :
    ¬ IsAbsolutelyNormAttaining (1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp) :=
  have := nontrivial_l2_nat_local
  fun h ↦ not_isNormAttaining_one_sub_half_harmonicDiagOp h.isNormAttaining

/-- `1 - (1/2) • harmonicDiagOp` is absolutely minimum-attaining on `ℓ²(ℕ, ℂ)`. -/
theorem isAbsolutelyMinimumAttaining_one_sub_half_harmonicDiagOp :
    IsAbsolutelyMinimumAttaining (1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp) := by
  set S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp
  set K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp
  have hK_comp : IsCompactOperator K := by
    change IsCompactOperator ((((1 / 2 : ℝ) : ℂ) • (harmonicDiagOp : _ → _)))
    exact isCompactOperator_harmonicDiagOp.smul ((1 / 2 : ℝ) : ℂ)
  have hS_sq : S† ∘L S = 1 - (2 : ℂ) • K + K ∘L K := by
    rw [isPositive_one_sub_half_harmonicDiagOp.isSelfAdjoint.adjoint_eq]
    ext x k
    have h1 : (S ∘L S) x = (x - K x) - K (x - K x) := rfl
    have h3 : (1 - (2 : ℂ) • K + K ∘L K) x = x - (2 : ℂ) • K x + K (K x) := rfl
    rw [h1, h3, map_sub]
    simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [isAbsolutelyMinimumAttaining_iff]
  intro M hM hMne
  rw [isMinimumAttaining_iff]
  have : CompleteSpace M := hM.completeSpace_coe
  have hntM : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
  let A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := 1 - S† ∘L S
  have hA_comp : IsCompactOperator A := by
    have hAeq : A = (2 : ℂ) • K - K ∘L K := by
      rw [show A = 1 - S† ∘L S from rfl, hS_sq]; abel
    rw [hAeq]
    have h2K : IsCompactOperator ((2 : ℂ) • K) := by
      change IsCompactOperator ((2 : ℂ) • (K : _ → _))
      exact hK_comp.smul (2 : ℂ)
    exact h2K.sub (hK_comp.clm_comp K)
  let R : M →L[ℂ] M := M.subtypeL† ∘L A ∘L M.subtypeL
  have hR_comp : IsCompactOperator R := (hA_comp.comp_clm M.subtypeL).clm_comp (M.subtypeL†)
  have hR_inner :
      ∀ x : M, (⟪R x, x⟫_ℂ).re = ‖x‖ ^ 2 - ‖(S ∘L M.subtypeL) x‖ ^ 2 := fun x ↦ by
    have h1 : ⟪R x, x⟫_ℂ = ⟪A (x : lp (fun _ : ℕ ↦ ℂ) 2), (x : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ := by
      simp [R, adjoint_inner_left]
    rw [h1]
    simp only [A, sub_apply, one_apply_eq_self, comp_apply, inner_sub_left,
      adjoint_inner_left, ← RCLike.re_eq_complex_re, map_sub, inner_self_eq_norm_sq,
      Submodule.norm_coe]
    rfl
  have hR_pos : R.IsPositive := by
    have hAsa : IsSelfAdjoint A :=
      (IsSelfAdjoint.one _).sub (isPositive_adjoint_comp_self S).isSelfAdjoint
    have hRsa : IsSelfAdjoint R := by
      rw [IsSelfAdjoint, star_eq_adjoint]
      simp [R, adjoint_comp, hAsa.adjoint_eq, comp_assoc]
    refine isPositive_def'.mpr ⟨hRsa, fun x ↦ ?_⟩
    change 0 ≤ (⟪R x, x⟫_ℂ).re
    rw [hR_inner]
    have hle : ‖(S ∘L M.subtypeL) x‖ ≤ ‖x‖ :=
      (S.le_opNorm (x : lp (fun _ : ℕ ↦ ℂ) 2)).trans (by
        rw [Submodule.norm_coe]
        exact mul_le_of_le_one_left (norm_nonneg x) norm_one_sub_half_harmonicDiagOp_le_one)
    nlinarith [norm_nonneg ((S ∘L M.subtypeL) x), norm_nonneg x]
  have hR_na : IsNormAttaining R := PaperLib.IsCompactOperator.isNormAttaining hR_comp
  rw [IsPositive.isNormAttaining_iff_ker_sub_norm_ne_bot hR_pos] at hR_na
  obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR_na
  have hv_eq : R v = (‖R‖ : ℂ) • v := sub_eq_zero.mp hv_ker
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : M := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hu1 : ‖u‖ = 1 := by
    rw [show u = ((‖v‖⁻¹ : ℝ) : ℂ) • v from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hv_pos.ne']
  have hRu : R u = (‖R‖ : ℂ) • u := by rw [map_smul, hv_eq, smul_comm]
  have hSu_sq : ‖(S ∘L M.subtypeL) u‖ ^ 2 = 1 - ‖R‖ := by
    have h1 := hR_inner u
    rw [hRu, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, hu1, one_pow, mul_one] at h1
    linarith
  refine ⟨u, hu1, le_antisymm ?_
    (minimumModulus_le_norm_apply_of_norm_eq_one (S ∘L M.subtypeL) hu1)⟩
  rw [le_minimumModulus_iff]
  intro x
  refine (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, hSu_sq]
  have hRx : (⟪R x, x⟫_ℂ).re ≤ ‖R‖ * ‖x‖ ^ 2 := by
    calc (⟪R x, x⟫_ℂ).re ≤ ‖R x‖ * ‖x‖ := by
          simpa [RCLike.re_eq_complex_re] using re_inner_le_norm (𝕜 := ℂ) (R x) x
      _ ≤ (‖R‖ * ‖x‖) * ‖x‖ := by gcongr; exact R.le_opNorm x
      _ = ‖R‖ * ‖x‖ ^ 2 := by ring
  linarith [hR_inner x]

end HarmonicSeparationWitnesses

/-! ### Essential-spectrum singleton theorems for positive `𝒜𝒩` and `𝒜ℳ` operators -/

section EssentialSpectrumSingleton

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_sq_eq_integral_realSpectralPVM {P : H →L[ℂ] H} (hP : P.IsPositive) (x : H) :
    have := hP.isSelfAdjoint.isStarNormal
    ‖P x‖ ^ 2 = ∫ z : spectrum ℂ P, ((z : ℂ).re) ^ 2 ∂(P.diagMeasure x) := by
  have hPsa := hP.isSelfAdjoint
  have := hPsa.isStarNormal; dsimp only
  let f : TauCeti.BoundedBorelFunction (spectrum ℂ P) :=
    TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ P))
  have hnsq := P.norm_sq_borelCalculus_apply f x
  rw [P.borelCalculus_restrict_id] at hnsq
  rw [hnsq]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hfz : f z = (z : ℂ) := by simp [f]
  change ‖f z‖ ^ 2 = ((z : ℂ).re) ^ 2
  rw [hfz, hPsa.mem_spectrum_eq_re z.2, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.ofReal_re]

private lemma diagMeasure_isFinite_local {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x : H) :
    have := hT.isStarNormal; IsFiniteMeasure (T.diagMeasure x) := by
  have := hT.isStarNormal; dsimp only; rw [← T.spectralPVM_diag x]; infer_instance

private lemma diagMeasure_real_univ_local {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x : H) :
    have := hT.isStarNormal; (T.diagMeasure x).real Set.univ = ‖x‖ ^ 2 := by
  have := hT.isStarNormal; dsimp only
  rw [← T.spectralPVM_diag x]; exact T.spectralPVM.diag_real_univ x

private lemma diagMeasure_ae_mem_local {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {B : Set ℝ} (hB : MeasurableSet B) {x : H}
    (hx : x ∈ ((T.realSpectralPVM hT).proj B hB).range) :
    have := hT.isStarNormal
    ∀ᵐ z : spectrum ℂ T ∂(T.diagMeasure x), (z : ℂ).re ∈ B := by
  have := hT.isStarNormal; dsimp only
  have hzero : (T.realSpectralPVM hT).diag x Bᶜ = 0 :=
    ((T.realSpectralPVM hT).proj_apply_eq_self_iff_diag_compl_eq_zero hB x).mp
      (((T.realSpectralPVM hT).mem_range_proj_iff hB x).mp hx)
  have hκ : Measurable (fun z : spectrum ℂ T ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [realSpectralPVM_diag T hT x, Measure.map_apply hκ hB.compl] at hzero
  rw [ae_iff]; exact hzero

private lemma norm_apply_bounds_of_mem_range_proj {P : H →L[ℂ] H} (hP : P.IsPositive)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {B : Set ℝ} (hB : MeasurableSet B)
    (hBsub : B ⊆ Set.Icc a b) {x : H}
    (hx : x ∈ ((P.realSpectralPVM hP.isSelfAdjoint).proj B hB).range) :
    a * ‖x‖ ≤ ‖P x‖ ∧ ‖P x‖ ≤ b * ‖x‖ := by
  have hPsa := hP.isSelfAdjoint
  have := hPsa.isStarNormal
  have : CompactSpace (spectrum ℂ P) := isCompact_iff_compactSpace.mp (spectrum.isCompact P)
  have : IsFiniteMeasure (P.diagMeasure x) := diagMeasure_isFinite_local hPsa x
  have hint : Integrable (fun z : spectrum ℂ P ↦ ((z : ℂ).re) ^ 2) (P.diagMeasure x) :=
    ((Complex.continuous_re.comp continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hae := diagMeasure_ae_mem_local hPsa hB hx
  have hlo : (a * ‖x‖) ^ 2 ≤ ‖P x‖ ^ 2 := by
    rw [norm_sq_eq_integral_realSpectralPVM hP x, mul_pow]
    calc a ^ 2 * ‖x‖ ^ 2 = ∫ _ : spectrum ℂ P, a ^ 2 ∂(P.diagMeasure x) := by
          rw [integral_const, smul_eq_mul, diagMeasure_real_univ_local hPsa x, mul_comm]
      _ ≤ ∫ z : spectrum ℂ P, ((z : ℂ).re) ^ 2 ∂(P.diagMeasure x) :=
          integral_mono_ae (integrable_const _) hint
            (hae.mono fun _ hz ↦ pow_le_pow_left₀ ha (hBsub hz).1 2)
  have hhi : ‖P x‖ ^ 2 ≤ (b * ‖x‖) ^ 2 := by
    rw [norm_sq_eq_integral_realSpectralPVM hP x, mul_pow]
    calc ∫ z : spectrum ℂ P, ((z : ℂ).re) ^ 2 ∂(P.diagMeasure x)
        ≤ ∫ _ : spectrum ℂ P, b ^ 2 ∂(P.diagMeasure x) :=
          integral_mono_ae hint (integrable_const _)
            (hae.mono fun _ hz ↦ pow_le_pow_left₀ (ha.trans (hBsub hz).1) (hBsub hz).2 2)
      _ = b ^ 2 * ‖x‖ ^ 2 := by
          rw [integral_const, smul_eq_mul, diagMeasure_real_univ_local hPsa x, mul_comm]
  exact ⟨(sq_le_sq₀ (mul_nonneg ha (norm_nonneg x)) (norm_nonneg _)).mp hlo,
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (ha.trans hab) (norm_nonneg x))).mp hhi⟩

private lemma realSpectrum_nonneg_of_isPositive {P : H →L[ℂ] H} (hP : P.IsPositive)
    {t : ℝ} (ht : t ∈ realSpectrum P) : 0 ≤ t := by
  by_cases hH : Nontrivial H
  · exact (minimumModulus_nonneg P).trans
      ((IsPositive.isLeast_realSpectrum_minimumModulus hP).2 ht)
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    simp [mem_realSpectrum_iff, spectrum.of_subsingleton] at ht

omit [CompleteSpace H] in
private lemma isClosed_map_subtype_complex {N : Submodule ℂ H} (hN : IsClosed (N : Set H))
    (W : Submodule ℂ N) (hW : IsClosed (W : Set N)) :
    IsClosed ((W.map N.subtype : Submodule ℂ H) : Set H) := by
  have heq : ((W.map N.subtype : Submodule ℂ H) : Set H) = ((↑) : N → H) '' (W : Set N) := by
    ext x; simp [SetLike.mem_coe]
  rw [heq]; exact hN.isClosedEmbedding_subtypeVal.isClosedMap _ hW

omit [CompleteSpace H] in
private lemma dense_span_subtype_of_closure {z : ℕ → H} :
    let M : Submodule ℂ H := (Submodule.span ℂ (Set.range z)).topologicalClosure
    ⊤ ≤ (Submodule.span ℂ (Set.range fun n : ℕ ↦ (⟨z n,
      Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨n, rfl⟩)⟩ : M))).topologicalClosure := by
  intro M
  set bvec : ℕ → M := fun n ↦ ⟨z n,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩
  set K : Submodule ℂ M := (Submodule.span ℂ (Set.range bvec)).topologicalClosure
  have hKcl : IsClosed ((K.map M.subtype : Submodule ℂ H) : Set H) :=
    isClosed_map_subtype_complex (Submodule.isClosed_topologicalClosure _) K
      (Submodule.isClosed_topologicalClosure _)
  have hle : Submodule.span ℂ (Set.range z) ≤ K.map M.subtype := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
    exact ⟨bvec n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩), rfl⟩
  have hM_le : M ≤ K.map M.subtype :=
    (Submodule.span ℂ (Set.range z)).topologicalClosure_minimal hle hKcl
  intro x _
  obtain ⟨y, hyK, hyx⟩ := hM_le x.2
  exact (Subtype.ext hyx : y = x) ▸ hyK

private lemma not_attaining_of_orthonormal_strict_norm {P : H →L[ℂ] H}
    {z : ℕ → H} (hz_orth : Orthonormal ℂ z)
    (hPz_orth : Pairwise fun i j ↦ ⟪P (z i), P (z j)⟫_ℂ = 0) :
    (StrictMono (fun n ↦ ‖P (z n)‖) → ¬ IsAbsolutelyNormAttaining P) ∧
    (StrictAnti (fun n ↦ ‖P (z n)‖) → ¬ IsAbsolutelyMinimumAttaining P) := by
  let M : Submodule ℂ H := (Submodule.span ℂ (Set.range z)).topologicalClosure
  have hMcl : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hMcl.completeSpace_coe
  have hzM : ∀ n, z n ∈ M := fun n ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  let bvec : ℕ → M := fun n ↦ ⟨z n, hzM n⟩
  have hb_orth : Orthonormal ℂ bvec := ⟨fun n ↦ by simpa [bvec] using hz_orth.1 n,
    fun {m n} hmn ↦ by simpa [bvec] using hz_orth.2 hmn⟩
  let b : HilbertBasis ℕ ℂ M := HilbertBasis.mk hb_orth (dense_span_subtype_of_closure (z := z))
  have hb_coe : ∀ n, (b n : M) = bvec n := fun n ↦ by simp [b]
  have hMne : M ≠ ⊥ := fun hbot ↦ by
    have h0 : z 0 = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hzM 0)
    have h1 := hz_orth.1 0; rw [h0, norm_zero] at h1; norm_num at h1
  have hntM : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
  set PM : M →L[ℂ] H := P ∘L M.subtypeL
  have hPM_orth : Pairwise fun i j ↦ ⟪PM (b i), PM (b j)⟫_ℂ = 0 := fun i j hij ↦ by
    simpa [PM, hb_coe, bvec] using hPz_orth hij
  have hex_k : ∀ u : M, ‖u‖ = 1 → ∃ k : ℕ, 0 < ‖⟪b k, u⟫_ℂ‖ ^ 2 := fun u hu1 ↦ by
    have hparseval := b.hasSum_norm_sq_inner u
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ⟪b k, u⟫_ℂ ≠ 0 := by
      by_contra h; push Not at h
      have h0 : ‖u‖ ^ 2 = 0 := hparseval.unique (by convert hasSum_zero with n; simp [h n])
      rw [hu1, one_pow] at h0; norm_num at h0
    exact ⟨k, sq_pos_of_pos (norm_pos_iff.mpr hk)⟩
  constructor
  · intro hmono hAN
    rw [isAbsolutelyNormAttaining_iff] at hAN
    obtain ⟨u, hu1, hPu⟩ := (isNormAttaining_iff_exists_norm_eq_one PM).mp (hAN M hMcl hMne)
    have hstrict : ∀ n, ‖PM (b n)‖ < ‖PM‖ := fun n ↦ by
      have h1 : ‖P (z n)‖ < ‖P (z (n + 1))‖ := hmono (Nat.lt_succ_self n)
      have h2 : ‖P (z (n + 1))‖ ≤ ‖PM‖ := by
        simpa [PM, bvec, hb_orth.1 (n + 1)] using PM.le_opNorm (bvec (n + 1))
      simpa [PM, hb_coe, bvec] using h1.trans_le h2
    have hparseval := b.hasSum_norm_sq_inner u
    have hpyth := b.hasSum_norm_sq_inner_mul_norm_sq_apply hPM_orth u
    obtain ⟨k, hkpos⟩ := hex_k u hu1
    have hsum1 := hpyth.summable
    have hsum2 := (hparseval.mul_right (‖PM‖ ^ 2)).summable
    have hle : ∀ n, ‖⟪b n, u⟫_ℂ‖ ^ 2 * ‖PM (b n)‖ ^ 2 ≤ ‖⟪b n, u⟫_ℂ‖ ^ 2 * ‖PM‖ ^ 2 := fun n ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hstrict n).le 2) (sq_nonneg _)
    have hlt_k : ‖⟪b k, u⟫_ℂ‖ ^ 2 * ‖PM (b k)‖ ^ 2 < ‖⟪b k, u⟫_ℂ‖ ^ 2 * ‖PM‖ ^ 2 :=
      mul_lt_mul_of_pos_left
        ((sq_lt_sq₀ (norm_nonneg (PM (b k))) (norm_nonneg PM)).mpr (hstrict k)) hkpos
    have hlt := hsum1.tsum_lt_tsum hle hlt_k hsum2
    rw [hpyth.tsum_eq, (hparseval.mul_right (‖PM‖ ^ 2)).tsum_eq, hPu, hu1, one_pow,
      one_mul] at hlt
    exact lt_irrefl _ hlt
  · intro hanti hAM
    rw [isAbsolutelyMinimumAttaining_iff] at hAM
    obtain ⟨u, hu1, hPu⟩ := (isMinimumAttaining_iff PM).mp (hAM M hMcl hMne)
    have hstrict : ∀ n, minimumModulus PM < ‖PM (b n)‖ := fun n ↦ by
      have h1 : ‖P (z (n + 1))‖ < ‖P (z n)‖ := hanti (Nat.lt_succ_self n)
      have h2 : minimumModulus PM ≤ ‖P (z (n + 1))‖ :=
        minimumModulus_le_norm_apply_of_norm_eq_one PM (x := bvec (n + 1)) (hb_orth.1 (n + 1))
      simpa [PM, hb_coe, bvec] using h2.trans_lt h1
    have hparseval := b.hasSum_norm_sq_inner u
    have hpyth := b.hasSum_norm_sq_inner_mul_norm_sq_apply hPM_orth u
    obtain ⟨k, hkpos⟩ := hex_k u hu1
    have hsum1 := (hparseval.mul_right (minimumModulus PM ^ 2)).summable
    have hsum2 := hpyth.summable
    have hle : ∀ n,
        ‖⟪b n, u⟫_ℂ‖ ^ 2 * minimumModulus PM ^ 2 ≤ ‖⟪b n, u⟫_ℂ‖ ^ 2 * ‖PM (b n)‖ ^ 2 :=
      fun n ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (minimumModulus_nonneg PM) (hstrict n).le 2) (sq_nonneg _)
    have hlt_k :
        ‖⟪b k, u⟫_ℂ‖ ^ 2 * minimumModulus PM ^ 2 < ‖⟪b k, u⟫_ℂ‖ ^ 2 * ‖PM (b k)‖ ^ 2 :=
      mul_lt_mul_of_pos_left
        ((sq_lt_sq₀ (minimumModulus_nonneg PM) (norm_nonneg (PM (b k)))).mpr (hstrict k)) hkpos
    have hlt := hsum1.tsum_lt_tsum hle hlt_k hsum2
    rw [hpyth.tsum_eq, (hparseval.mul_right (minimumModulus PM ^ 2)).tsum_eq, hPu, hu1, one_pow,
      one_mul] at hlt
    exact lt_irrefl _ hlt

private lemma exists_unit_mem_range_proj_open {P : H →L[ℂ] H} (hP : P.IsPositive)
    {a : ℝ} (ha : a ∈ realSpectrum P) {U : Set ℝ} (hU : IsOpen U) (haU : a ∈ U) :
    ∃ z : H, ‖z‖ = 1 ∧
      z ∈ ((P.realSpectralPVM hP.isSelfAdjoint).proj U hU.measurableSet).range := by
  have hPsa := hP.isSelfAdjoint
  have := hPsa.isStarNormal
  have hne : (P.realSpectralPVM hPsa).proj U hU.measurableSet ≠ 0 := by
    rw [realSpectralPVM_proj P hPsa U hU.measurableSet]
    exact P.spectralPVM_proj_ne_zero
      (hU.preimage (Complex.continuous_re.comp continuous_subtype_val))
      ⟨⟨(a : ℂ), mem_realSpectrum_iff.mp ha⟩, by simpa using haU⟩
  obtain ⟨v, hv⟩ : ∃ v : H, (P.realSpectralPVM hPsa).proj U hU.measurableSet v ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (_root_.ContinuousLinearMap.ext hall)
  let w : H := (P.realSpectralPVM hPsa).proj U hU.measurableSet v
  refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, ?_, Submodule.smul_mem _ _ ⟨v, rfl⟩⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma map_mem_range_proj_of_mem {P : H →L[ℂ] H} (hPsa : IsSelfAdjoint P)
    {B : Set ℝ} (hB : MeasurableSet B) {x : H}
    (hx : x ∈ ((P.realSpectralPVM hPsa).proj B hB).range) :
    P x ∈ ((P.realSpectralPVM hPsa).proj B hB).range := by
  have := hPsa.isStarNormal
  have hcomm : Commute P ((P.realSpectralPVM hPsa).proj B hB) := by
    rw [realSpectralPVM_proj P hPsa]
    exact (P.forall_commute_spectralPVM_proj_iff P).mpr (Commute.refl P) _ _
  rw [(P.realSpectralPVM hPsa).mem_range_proj_iff hB]
  have hfix := ((P.realSpectralPVM hPsa).mem_range_proj_iff hB x).mp hx
  exact (DFunLike.congr_fun hcomm.eq x).symm.trans (by
    change P ((P.realSpectralPVM hPsa).proj B hB x) = _; rw [hfix])

private lemma inner_eq_zero_of_disjoint_range_proj {P : H →L[ℂ] H} (hPsa : IsSelfAdjoint P)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hdisj : Disjoint A B)
    {x y : H} (hx : x ∈ ((P.realSpectralPVM hPsa).proj A hA).range)
    (hy : y ∈ ((P.realSpectralPVM hPsa).proj B hB).range) : ⟪x, y⟫_ℂ = 0 := by
  have hx' := ((P.realSpectralPVM hPsa).mem_range_proj_iff hA x).mp hx
  have hy' := ((P.realSpectralPVM hPsa).mem_range_proj_iff hB y).mp hy
  have hsym := ((P.realSpectralPVM hPsa).isSelfAdjoint_proj A hA).isSymmetric x
    ((P.realSpectralPVM hPsa).proj B hB y)
  simp only [coe_coe] at hsym
  rw [← hx', ← hy', hsym, ← mul_apply_eq_comp,
    (P.realSpectralPVM hPsa).proj_mul_eq_zero_of_disjoint hA hB hdisj, zero_apply,
    inner_zero_right]

private lemma mem_range_proj_inter_nonneg {P : H →L[ℂ] H} (hP : P.IsPositive)
    {B : Set ℝ} (hB : MeasurableSet B) {x : H}
    (hx : x ∈ ((P.realSpectralPVM hP.isSelfAdjoint).proj B hB).range) :
    x ∈ ((P.realSpectralPVM hP.isSelfAdjoint).proj (B ∩ Set.Ici 0)
      (hB.inter measurableSet_Ici)).range := by
  have hPsa := hP.isSelfAdjoint
  have := hPsa.isStarNormal
  rw [(P.realSpectralPVM hPsa).mem_range_proj_iff]
  have hfix := ((P.realSpectralPVM hPsa).mem_range_proj_iff hB x).mp hx
  have hproj_eq : (P.realSpectralPVM hPsa).proj (B ∩ Set.Ici 0) (hB.inter measurableSet_Ici) =
      (P.realSpectralPVM hPsa).proj B hB := by
    rw [realSpectralPVM_proj, realSpectralPVM_proj]
    refine P.spectralPVM.proj_congr ?_ _ _
    ext w; simp only [mem_preimage, mem_inter_iff, mem_Ici, and_iff_left_iff_imp]
    intro _
    exact realSpectrum_nonneg_of_isPositive hP
      (by rw [mem_realSpectrum_iff, ← hPsa.mem_spectrum_eq_re w.2]; exact w.2)
  rw [hproj_eq]; exact hfix

/-- A positive absolutely norm-attaining operator has no strictly increasing sequence in its
real spectrum. -/
theorem not_exists_strictMono_realSpectrum_of_isAbsolutelyNormAttaining {P : H →L[ℂ] H}
    (hP : P.IsPositive) (hAN : IsAbsolutelyNormAttaining P) :
    ¬ ∃ a : ℕ → ℝ, StrictMono a ∧ ∀ n, a n ∈ realSpectrum P := by
  rintro ⟨a, ha_mono, ha_spec⟩
  have hPsa := hP.isSelfAdjoint
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ realSpectrum_nonneg_of_isPositive hP (ha_spec n)
  let l' : ℕ → ℝ := fun n ↦ if n = 0 then a 0 - 1 else (a (n - 1) + 2 * a n) / 3
  let r' : ℕ → ℝ := fun n ↦ (2 * a n + a (n + 1)) / 3
  have hl'_lt : ∀ n, l' n < a n := fun n ↦ by
    cases n with
    | zero => simp [l']
    | succ k =>
      simp only [l', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      linarith [ha_mono (Nat.lt_succ_self k)]
  have hr'_gt : ∀ n, a n < r' n := fun n ↦ by dsimp [r']; linarith [ha_mono (Nat.lt_succ_self n)]
  have hr'_lt_l' : ∀ n, r' n < l' (n + 1) := fun n ↦ by
    simp only [r', l', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    linarith [ha_mono (Nat.lt_succ_self n)]
  have hdisj : Pairwise (fun m n ↦ Disjoint (Set.Ioo (l' m) (r' m)) (Set.Ioo (l' n) (r' n))) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    rw [Set.disjoint_left]; intro x hxm hxn
    have h1 : m + 1 ≤ n := hlt
    have h2 : l' (m + 1) ≤ l' n := by
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact le_rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hgt
        have hne : k + (m + 1).succ ≠ 0 := by omega
        dsimp only [l']
        simp only [hne, Nat.succ_ne_zero, ↓reduceIte]
        have hmono1 : a m ≤ a (k + (m + 1).succ - 1) := ha_mono.monotone (by omega)
        have hmono2 : a (m + 1) ≤ a (k + (m + 1).succ) := ha_mono.monotone (by omega)
        simp only [Nat.add_sub_cancel]
        linarith
    linarith [hxm.2, hxn.1, (hr'_lt_l' m).trans_le h2]
  choose z hz1 hz_mem using fun n ↦
    exists_unit_mem_range_proj_open hP (ha_spec n) isOpen_Ioo ⟨hl'_lt n, hr'_gt n⟩
  have hz_orth : Orthonormal ℂ z := ⟨hz1, fun {_ _} hmn ↦
    inner_eq_zero_of_disjoint_range_proj hPsa measurableSet_Ioo measurableSet_Ioo (hdisj hmn)
      (hz_mem _) (hz_mem _)⟩
  have hPz_orth : Pairwise fun m n ↦ ⟪P (z m), P (z n)⟫_ℂ = 0 := fun m n hmn ↦
    inner_eq_zero_of_disjoint_range_proj hPsa measurableSet_Ioo measurableSet_Ioo (hdisj hmn)
      (map_mem_range_proj_of_mem hPsa measurableSet_Ioo (hz_mem m))
      (map_mem_range_proj_of_mem hPsa measurableSet_Ioo (hz_mem n))
  have hnorm_mono : StrictMono fun n ↦ ‖P (z n)‖ := strictMono_nat_of_lt_succ fun n ↦ by
    have hbd1 := norm_apply_bounds_of_mem_range_proj hP (a := max 0 (l' n)) (b := r' n)
      (le_max_left _ _) (max_le ((ha_nn n).trans (hr'_gt n).le) ((hl'_lt n).trans (hr'_gt n)).le)
      (measurableSet_Ioo.inter measurableSet_Ici)
      (fun _ ht ↦ ⟨max_le ht.2 ht.1.1.le, ht.1.2.le⟩)
      (mem_range_proj_inter_nonneg hP measurableSet_Ioo (hz_mem n))
    have hl'_nn : 0 ≤ l' (n + 1) := by
      simp only [l', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      linarith [ha_nn n, ha_nn (n + 1)]
    have hbd2 := norm_apply_bounds_of_mem_range_proj hP (a := l' (n + 1)) (b := r' (n + 1))
      hl'_nn ((hl'_lt (n + 1)).trans (hr'_gt (n + 1))).le measurableSet_Ioo
      (fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩) (hz_mem (n + 1))
    simp only [hz1, mul_one] at hbd1 hbd2
    exact (hbd1.2.trans_lt (hr'_lt_l' n)).trans_le hbd2.1
  exact (not_attaining_of_orthonormal_strict_norm hz_orth hPz_orth).1 hnorm_mono hAN

/-- A positive absolutely minimum-attaining operator has no strictly decreasing sequence in its
real spectrum. -/
theorem not_exists_strictAnti_realSpectrum_of_isAbsolutelyMinimumAttaining {P : H →L[ℂ] H}
    (hP : P.IsPositive) (hAM : IsAbsolutelyMinimumAttaining P) :
    ¬ ∃ a : ℕ → ℝ, StrictAnti a ∧ ∀ n, a n ∈ realSpectrum P := by
  rintro ⟨a, ha_anti, ha_spec⟩
  have hPsa := hP.isSelfAdjoint
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ realSpectrum_nonneg_of_isPositive hP (ha_spec n)
  let l' : ℕ → ℝ := fun n ↦ (2 * a n + a (n + 1)) / 3
  let r' : ℕ → ℝ := fun n ↦ if n = 0 then a 0 + 1 else (a (n - 1) + 2 * a n) / 3
  have hl'_lt : ∀ n, l' n < a n := fun n ↦ by dsimp [l']; linarith [ha_anti (Nat.lt_succ_self n)]
  have hr'_gt : ∀ n, a n < r' n := fun n ↦ by
    cases n with
    | zero => simp [r']
    | succ k =>
      simp only [r', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      linarith [ha_anti (Nat.lt_succ_self k)]
  have hr'_lt_l' : ∀ n, r' (n + 1) < l' n := fun n ↦ by
    simp only [r', l', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    linarith [ha_anti (Nat.lt_succ_self n)]
  have hdisj : Pairwise (fun m n ↦ Disjoint (Set.Ioo (l' m) (r' m)) (Set.Ioo (l' n) (r' n))) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    rw [Set.disjoint_left]; intro x hxm hxn
    have h1 : m + 1 ≤ n := hlt
    have h2 : r' n ≤ r' (m + 1) := by
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact le_rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hgt
        have hne : k + (m + 1).succ ≠ 0 := by omega
        dsimp only [r']
        simp only [hne, Nat.succ_ne_zero, ↓reduceIte]
        have hanti1 : a (k + (m + 1).succ - 1) ≤ a m := ha_anti.antitone (by omega)
        have hanti2 : a (k + (m + 1).succ) ≤ a (m + 1) := ha_anti.antitone (by omega)
        simp only [Nat.add_sub_cancel]
        linarith
    linarith [hxm.1, hxn.2, h2.trans_lt (hr'_lt_l' m)]
  choose z hz1 hz_mem using fun n ↦
    exists_unit_mem_range_proj_open hP (ha_spec n) isOpen_Ioo ⟨hl'_lt n, hr'_gt n⟩
  have hz_orth : Orthonormal ℂ z := ⟨hz1, fun {_ _} hmn ↦
    inner_eq_zero_of_disjoint_range_proj hPsa measurableSet_Ioo measurableSet_Ioo (hdisj hmn)
      (hz_mem _) (hz_mem _)⟩
  have hPz_orth : Pairwise fun m n ↦ ⟪P (z m), P (z n)⟫_ℂ = 0 := fun m n hmn ↦
    inner_eq_zero_of_disjoint_range_proj hPsa measurableSet_Ioo measurableSet_Ioo (hdisj hmn)
      (map_mem_range_proj_of_mem hPsa measurableSet_Ioo (hz_mem m))
      (map_mem_range_proj_of_mem hPsa measurableSet_Ioo (hz_mem n))
  have hnorm_anti : StrictAnti fun n ↦ ‖P (z n)‖ := strictAnti_nat_of_succ_lt fun n ↦ by
    have hl'_nn : ∀ k, 0 ≤ l' k := fun k ↦ by dsimp [l']; linarith [ha_nn k, ha_nn (k + 1)]
    have hbd1 := norm_apply_bounds_of_mem_range_proj hP (a := l' n) (b := r' n)
      (hl'_nn n) ((hl'_lt n).trans (hr'_gt n)).le measurableSet_Ioo
      (fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩) (hz_mem n)
    have hbd2 := norm_apply_bounds_of_mem_range_proj hP (a := l' (n + 1)) (b := r' (n + 1))
      (hl'_nn (n + 1)) ((hl'_lt (n + 1)).trans (hr'_gt (n + 1))).le measurableSet_Ioo
      (fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩) (hz_mem (n + 1))
    simp only [hz1, mul_one] at hbd1 hbd2
    exact (hbd2.2.trans_lt (hr'_lt_l' n)).trans_le hbd1.1
  exact (not_attaining_of_orthonormal_strict_norm hz_orth hPz_orth).2 hnorm_anti hAM

private lemma exists_orthonormal_in_inf_dim_closed (V : Submodule ℂ H)
    (hV_cl : IsClosed (V : Set H)) (hV_inf : ¬ FiniteDimensional ℂ V) :
    ∃ u : ℕ → H, Orthonormal ℂ u ∧ ∀ n, u n ∈ V := by
  have : CompleteSpace V := hV_cl.completeSpace_coe
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ V
  have hw_inf : Infinite w := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin
    have hsp_fin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have hsp_top : Submodule.span ℂ (Set.range b) = ⊤ :=
      (Submodule.span ℂ (Set.range b)).isClosed_of_finiteDimensional
        |>.submodule_topologicalClosure_eq.symm.trans b.dense_span
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ V) := hsp_top ▸ hsp_fin
    exact hV_inf (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := V)))
  let e : ℕ ↪ w := Infinite.natEmbedding w
  exact ⟨fun n ↦ (b (e n) : H), ⟨fun n ↦ by simpa [Submodule.norm_coe] using b.orthonormal.1 (e n),
    fun {_ _} hmn ↦ b.orthonormal.2 (e.injective.ne hmn)⟩, fun n ↦ (b (e n)).2⟩

private lemma exists_seq_accPt_realSpectrum_local {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {lam r₀ : ℝ} (hr₀ : 0 < r₀) (hacc : AccPt (lam : ℂ) (𝓟 (spectrum ℂ T))) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ realSpectrum T ∧ s n ≠ lam) ∧
      (∀ n, |s n - lam| < r₀ / 2) ∧
      (∀ n, |s (n + 1) - lam| < min (|s n - lam| / 2) (1 / ((n : ℝ) + 2))) := by
  have hex : ∀ δ : ℝ, 0 < δ → ∃ s : ℝ, s ∈ realSpectrum T ∧ s ≠ lam ∧ |s - lam| < δ := by
    intro δ hδ
    obtain ⟨z, ⟨hz_ne, hz_spec⟩, hz_ball⟩ :=
      ((accPt_iff_frequently.mp hacc).and_eventually (Metric.ball_mem_nhds (lam : ℂ) hδ)).exists
    refine ⟨z.re, by rwa [mem_realSpectrum_iff, ← hT.mem_spectrum_eq_re hz_spec],
      fun heq ↦ hz_ne (by rw [hT.mem_spectrum_eq_re hz_spec, heq]), ?_⟩
    have hdist : dist z (lam : ℂ) < δ := Metric.mem_ball.mp hz_ball
    rwa [hT.mem_spectrum_eq_re hz_spec, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hdist
  let Q := {x : ℝ // x ∈ realSpectrum T ∧ x ≠ lam ∧ |x - lam| < r₀ / 2}
  let step (n : ℕ) (p : Q) :
      {x : ℝ // (x ∈ realSpectrum T ∧ x ≠ lam ∧ |x - lam| < r₀ / 2) ∧
        |x - lam| < min (|p.1 - lam| / 2) (1 / ((n : ℝ) + 2))} := by
    have hd : 0 < min (|p.1 - lam| / 2) (1 / ((n : ℝ) + 2)) :=
      lt_min (half_pos (abs_pos.mpr (sub_ne_zero.mpr p.2.2.1))) (by positivity)
    have hspec := Classical.choose_spec (hex _ hd)
    exact ⟨_, ⟨hspec.1, hspec.2.1, by
      linarith [hspec.2.2.trans_le (min_le_left _ _), p.2.2.2, abs_nonneg (p.1 - lam)]⟩, hspec.2.2⟩
  let seq : ℕ → Q :=
    Nat.rec ⟨_, Classical.choose_spec (hex (r₀ / 2) (half_pos hr₀))⟩
      fun n p ↦ ⟨(step n p).1, (step n p).2.1⟩
  exact ⟨fun n ↦ (seq n).1, fun n ↦ ⟨(seq n).2.1, (seq n).2.2.1⟩, fun n ↦ (seq n).2.2.2,
    fun n ↦ (step n (seq n)).2.2⟩

private lemma exists_orthonormal_orth_image_tendsto_norm {P : H →L[ℂ] H} (hP : P.IsPositive)
    {lam : ℝ} (hlam : lam ∈ realEssentialSpectrum P) {U : Set ℝ} (hU : IsOpen U) (hlamU : lam ∈ U) :
    ∃ w : ℕ → H, Orthonormal ℂ w ∧
      (∀ n, w n ∈ ((P.realSpectralPVM hP.isSelfAdjoint).proj U hU.measurableSet).range) ∧
      Pairwise (fun m n ↦ ⟪P (w m), P (w n)⟫_ℂ = 0) ∧
      Tendsto (fun n ↦ ‖P (w n)‖) atTop (𝓝 lam) := by
  have hPsa := hP.isSelfAdjoint
  have := hPsa.isStarNormal
  have hspec : (lam : ℂ) ∈ spectrum ℂ P :=
    essentialSpectrum_subset_spectrum P (mem_realEssentialSpectrum_iff.mp hlam)
  have hlam_nn : 0 ≤ lam := realSpectrum_nonneg_of_isPositive hP (mem_realSpectrum_iff.mpr hspec)
  by_cases hfin : FiniteDimensional ℂ (P - (lam : ℂ) • (1 : H →L[ℂ] H)).ker
  · have hacc : AccPt (lam : ℂ) (𝓟 (spectrum ℂ P)) := by
      by_contra hiso
      exact ((mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hPsa).mpr
        ⟨hspec, hiso, hfin⟩).2 (mem_realEssentialSpectrum_iff.mp hlam)
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU lam hlamU
    obtain ⟨s, hs, hs_r0, hs_succ⟩ := exists_seq_accPt_realSpectrum_local hPsa hr₀_pos hacc
    have hs_half : ∀ {m n}, m < n → |s n - lam| < |s m - lam| / 2 := by
      intro m n hmn; induction hmn with
      | refl => exact (hs_succ m).trans_le (min_le_left _ _)
      | @step k _ ih => linarith [(hs_succ k).trans_le (min_le_left _ _), abs_nonneg (s k - lam)]
    let B : ℕ → Set ℝ := fun n ↦ Metric.ball (s n) (|s n - lam| / 4)
    have hB_meas : ∀ n, MeasurableSet (B n) := fun _ ↦ Metric.isOpen_ball.measurableSet
    have hB_sub_U : ∀ n, B n ⊆ U := fun n x hx ↦ hr₀_sub <| by
      rw [Metric.mem_ball, Real.dist_eq] at hx ⊢; linarith [abs_sub_le x (s n) lam, hs_r0 n]
    have hB_disj : Pairwise (fun m n ↦ Disjoint (B m) (B n)) := by
      intro m n hmn
      wlog hlt : m < n generalizing m n
      · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
      rw [Set.disjoint_left]; intro x hxm hxn
      rw [Metric.mem_ball, Real.dist_eq] at hxm hxn
      have hlo := abs_sub_le (s m) x lam; rw [abs_sub_comm (s m) x] at hlo
      linarith [abs_sub_le x (s n) lam, hs_half hlt, abs_nonneg (s m - lam)]
    have hB_mem : ∀ n, s n ∈ B n := fun n ↦ by
      rw [Metric.mem_ball, dist_self]
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (hs n).2)) (by norm_num)
    choose w hw1 hw_mem using fun n ↦
      exists_unit_mem_range_proj_open hP (hs n).1 (U := B n) Metric.isOpen_ball (hB_mem n)
    have hw_orth : Orthonormal ℂ w := ⟨hw1, fun {_ _} hmn ↦
      inner_eq_zero_of_disjoint_range_proj hPsa (hB_meas _) (hB_meas _) (hB_disj hmn)
        (hw_mem _) (hw_mem _)⟩
    have hPw_orth : Pairwise fun m n ↦ ⟪P (w m), P (w n)⟫_ℂ = 0 := fun m n hmn ↦
      inner_eq_zero_of_disjoint_range_proj hPsa (hB_meas m) (hB_meas n) (hB_disj hmn)
        (map_mem_range_proj_of_mem hPsa (hB_meas m) (hw_mem m))
        (map_mem_range_proj_of_mem hPsa (hB_meas n) (hw_mem n))
    refine ⟨w, hw_orth, fun n ↦
      (P.realSpectralPVM hPsa).range_proj_mono (hB_sub_U n) (hB_meas n) hU.measurableSet
        (hw_mem n), hPw_orth, ?_⟩
    have hnorm_bound : ∀ n, |‖P (w n)‖ - lam| ≤ (5 / 4 : ℝ) * |s n - lam| := fun n ↦ by
      have hlam_w : ‖(lam : ℂ) • w n‖ = lam := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_nn, hw1 n, mul_one]
      refine (abs_norm_sub_norm_le (P (w n)) ((lam : ℂ) • w n)).trans_eq' (by rw [hlam_w]) |>.trans
        ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      let φ : TauCeti.BoundedBorelFunction (spectrum ℂ P) :=
        TauCeti.BoundedBorelFunction.ofContinuousMap
          ((ContinuousMap.id ℂ).restrict (spectrum ℂ P)) - algebraMap ℂ _ (lam : ℂ)
      have hφ_calc : P.borelCalculus φ = P - (lam : ℂ) • _root_.ContinuousLinearMap.id ℂ H := by
        rw [map_sub, P.borelCalculus_restrict_id, Algebra.algebraMap_eq_smul_one, map_smul,
          map_one, _root_.ContinuousLinearMap.one_def]
      have hnsq := P.norm_sq_borelCalculus_apply φ (w n); rw [hφ_calc] at hnsq
      rw [show P (w n) - (lam : ℂ) • w n =
        (P - (lam : ℂ) • _root_.ContinuousLinearMap.id ℂ H) (w n) by simp, hnsq]
      have : IsFiniteMeasure (P.diagMeasure (w n)) := diagMeasure_isFinite_local hPsa (w n)
      have hae_bd : ∀ᵐ z : spectrum ℂ P ∂(P.diagMeasure (w n)),
          ‖φ z‖ ^ 2 ≤ ((5 / 4 : ℝ) * |s n - lam|) ^ 2 :=
        (diagMeasure_ae_mem_local hPsa (hB_meas n) (hw_mem n)).mono fun z hz ↦ by
          have hφz : ‖φ z‖ = |(z : ℂ).re - lam| := by
            rw [show φ z = (z : ℂ) - (lam : ℂ) by simp [φ], hPsa.mem_spectrum_eq_re z.2,
              ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
          rw [hφz]; rw [Metric.mem_ball, Real.dist_eq] at hz
          exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_sub_le (z : ℂ).re (s n) lam]) 2
      have hint : Integrable (fun z : spectrum ℂ P ↦ ‖φ z‖ ^ 2) (P.diagMeasure (w n)) :=
        Integrable.of_bound (φ.measurable.norm.pow_const 2).aestronglyMeasurable (‖φ‖ ^ 2)
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (φ.norm_coe_le_norm z) 2)
      calc ∫ z : spectrum ℂ P, ‖φ z‖ ^ 2 ∂(P.diagMeasure (w n))
          ≤ ∫ _ : spectrum ℂ P, ((5 / 4 : ℝ) * |s n - lam|) ^ 2 ∂(P.diagMeasure (w n)) :=
            integral_mono_ae hint (integrable_const _) hae_bd
        _ = ((5 / 4 : ℝ) * |s n - lam|) ^ 2 := by
            rw [integral_const, smul_eq_mul, diagMeasure_real_univ_local hPsa (w n), hw1 n]; ring
    rw [Metric.tendsto_nhds]
    have hlim : Tendsto (fun n ↦ (5 / 4 : ℝ) * |s n - lam|) atTop (𝓝 0) := by
      have hpick : Tendsto (fun n ↦ |s n - lam|) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        filter_upwards [eventually_ge_atTop 1] with n hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        exact ((hs_succ k).trans_le (min_le_right _ _)).le.trans_eq (by push_cast; ring_nf)
      simpa using (tendsto_const_nhds (x := (5 / 4 : ℝ))).mul hpick
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with n hn
    rw [Real.dist_eq] at hn ⊢; rw [sub_zero, abs_of_nonneg (by positivity)] at hn
    exact (hnorm_bound n).trans_lt hn
  · let V : Submodule ℂ H := (P - (lam : ℂ) • (1 : H →L[ℂ] H)).ker
    obtain ⟨w, hw_orth, hw_V⟩ :=
      exists_orthonormal_in_inf_dim_closed V (P - (lam : ℂ) • 1).isClosed_ker hfin
    have hV_le : V ≤ ((P.realSpectralPVM hPsa).proj U hU.measurableSet).range := by
      rw [show V = ((P.realSpectralPVM hPsa).proj {lam} (measurableSet_singleton lam)).range by
        simpa only [V, _root_.ContinuousLinearMap.one_def] using
          ker_sub_smul_eq_range_realSpectralPVM_singleton P hPsa lam]
      exact (P.realSpectralPVM hPsa).range_proj_mono (Set.singleton_subset_iff.mpr hlamU)
        (measurableSet_singleton lam) hU.measurableSet
    have hPw : ∀ n, P (w n) = (lam : ℂ) • w n := fun n ↦ sub_eq_zero.mp (hw_V n)
    refine ⟨w, hw_orth, fun n ↦ hV_le (hw_V n), fun m n hmn ↦ ?_, ?_⟩
    · simp [hPw, hw_orth.2 hmn]
    · have hconst : (fun n ↦ ‖P (w n)‖) = fun _ ↦ lam := by
        funext n
        rw [hPw n, norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_nn, hw_orth.1 n, mul_one]
      rw [hconst]; exact tendsto_const_nhds

omit [CompleteSpace H] in
private lemma mixed_orthonormal_and_norm_sq {P : H →L[ℂ] H}
    {u v : ℕ → H} (hu_orth : Orthonormal ℂ u) (hv_orth : Orthonormal ℂ v)
    (huv : ∀ m n, ⟪u m, v n⟫_ℂ = 0)
    (hPu_orth : Pairwise fun m n ↦ ⟪P (u m), P (u n)⟫_ℂ = 0)
    (hPv_orth : Pairwise fun m n ↦ ⟪P (v m), P (v n)⟫_ℂ = 0)
    (hPuv : ∀ m n, ⟪P (u m), P (v n)⟫_ℂ = 0)
    {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k) (ht1 : ∀ k, t k ≤ 1) :
    let z : ℕ → H := fun k ↦ (Real.sqrt (1 - t k) : ℂ) • u k + (Real.sqrt (t k) : ℂ) • v k
    Orthonormal ℂ z ∧ Pairwise (fun m n ↦ ⟪P (z m), P (z n)⟫_ℂ = 0) ∧
      ∀ k, ‖P (z k)‖ ^ 2 = (1 - t k) * ‖P (u k)‖ ^ 2 + t k * ‖P (v k)‖ ^ 2 := by
  intro z
  have hvu : ∀ m n, ⟪v m, u n⟫_ℂ = 0 := fun m n ↦ by rw [← inner_conj_symm, huv n m, map_zero]
  have hPvu : ∀ m n, ⟪P (v m), P (u n)⟫_ℂ = 0 := fun m n ↦ by
    rw [← inner_conj_symm, hPuv n m, map_zero]
  refine ⟨⟨fun k ↦ ?_, fun {m n} hmn ↦ ?_⟩, fun m n hmn ↦ ?_, fun k ↦ ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have horth : ⟪(Real.sqrt (1 - t k) : ℂ) • u k, (Real.sqrt (t k) : ℂ) • v k⟫_ℂ = 0 := by
      simp [huv]
    rw [one_pow, show z k = _ + _ from rfl, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      hu_orth.1 k, hv_orth.1 k, mul_one, mul_one, ← sq, ← sq,
      Real.sq_sqrt (sub_nonneg.mpr (ht1 k)), Real.sq_sqrt (ht0 k), sub_add_cancel]
  · simp only [z, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hu_orth.2 hmn, hv_orth.2 hmn, huv, hvu, mul_zero, add_zero]
  · simp only [z, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hPu_orth hmn, hPv_orth hmn, hPuv, hPvu, mul_zero, add_zero]
  · have horth : ⟪P ((Real.sqrt (1 - t k) : ℂ) • u k), P ((Real.sqrt (t k) : ℂ) • v k)⟫_ℂ = 0 := by
      simp [hPuv]
    rw [show P (z k) = P ((Real.sqrt (1 - t k) : ℂ) • u k) + P ((Real.sqrt (t k) : ℂ) • v k) by
      simp [z], sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      map_smul, map_smul, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← sq, ← sq, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr (ht1 k)), Real.sq_sqrt (ht0 k)]

private lemma exists_strictMono_subseq_norm_sq {a b : ℕ → ℝ} {l₁ l₂ : ℝ} (hΔ : 0 < l₂ - l₁)
    (ha : Tendsto a atTop (𝓝 l₁)) (hb : Tendsto b atTop (𝓝 l₂)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ,
      |a (φ k) - l₁| < (l₂ - l₁) / (3 * ((k : ℝ) + 3) * ((k : ℝ) + 4)) ∧
      |b (φ k) - l₂| < (l₂ - l₁) / (3 * ((k : ℝ) + 3) * ((k : ℝ) + 4)) := by
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      |a n - l₁| < (l₂ - l₁) / (3 * ((k : ℝ) + 3) * ((k : ℝ) + 4)) ∧
      |b n - l₂| < (l₂ - l₁) / (3 * ((k : ℝ) + 3) * ((k : ℝ) + 4)) := fun k ↦ by
    have hη : 0 < (l₂ - l₁) / (3 * ((k : ℝ) + 3) * ((k : ℝ) + 4)) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (((Metric.tendsto_nhds.mp ha) _ hη).and ((Metric.tendsto_nhds.mp hb) _ hη))
    exact ⟨N, fun n hn ↦ by simpa only [Real.dist_eq] using hN n hn⟩
  choose N hN using hex
  let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (N (k + 1)) (prev + 1)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hφ_ge : ∀ k, N k ≤ φ k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ m => exact le_max_left _ _
  exact ⟨φ, hφ_mono, fun k ↦ hN k (φ k) (hφ_ge k)⟩

private lemma not_an_and_not_am_of_essentialInf_lt_essentialSup (hH : ¬ FiniteDimensional ℂ H)
    {P : H →L[ℂ] H} (hP : P.IsPositive) (hlt : P.essentialInf < P.essentialSup) :
    ¬ IsAbsolutelyNormAttaining P ∧ ¬ IsAbsolutelyMinimumAttaining P := by
  have hPsa := hP.isSelfAdjoint
  have hleast := isLeast_realEssentialSpectrum_essentialInf hH hPsa
  have hgreat := isGreatest_realEssentialSpectrum_essentialSup hH hPsa
  have hα_nn : 0 ≤ P.essentialInf := by
    rw [← IsPositive.essentialMinimumModulus_eq_essentialInf hP]
    exact essentialMinimumModulus_nonneg hH P
  set lam₁ := P.essentialInf
  set lam₂ := P.essentialSup
  let δ : ℝ := (lam₂ - lam₁) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdisj : Disjoint (Set.Ioo (lam₁ - δ) (lam₁ + δ)) (Set.Ioo (lam₂ - δ) (lam₂ + δ)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by dsimp [δ] at hx1 hx2; linarith [hx1.2, hx2.1]
  obtain ⟨u, hu_orth, hu_mem, hPu_orth, hu_lim⟩ := exists_orthonormal_orth_image_tendsto_norm hP
    hleast.1 isOpen_Ioo ⟨by linarith, by linarith⟩ (U := Set.Ioo (lam₁ - δ) (lam₁ + δ))
  obtain ⟨v, hv_orth, hv_mem, hPv_orth, hv_lim⟩ :=
    exists_orthonormal_orth_image_tendsto_norm hP hgreat.1 isOpen_Ioo ⟨by linarith, by linarith⟩
      (U := Set.Ioo (lam₂ - δ) (lam₂ + δ))
  set Δ := lam₂ ^ 2 - lam₁ ^ 2
  have hΔ : 0 < Δ := sub_pos.mpr ((sq_lt_sq₀ hα_nn (hα_nn.trans hlt.le)).mpr hlt)
  obtain ⟨φ, hφ_mono, hφ_bd⟩ := exists_strictMono_subseq_norm_sq hΔ (hu_lim.pow 2) (hv_lim.pow 2)
  let u' : ℕ → H := fun k ↦ u (φ k)
  let v' : ℕ → H := fun k ↦ v (φ k)
  have hu'_orth : Orthonormal ℂ u' := ⟨fun k ↦ hu_orth.1 (φ k),
    fun {_ _} hmn ↦ hu_orth.2 (hφ_mono.injective.ne hmn)⟩
  have hv'_orth : Orthonormal ℂ v' := ⟨fun k ↦ hv_orth.1 (φ k),
    fun {_ _} hmn ↦ hv_orth.2 (hφ_mono.injective.ne hmn)⟩
  have huv' : ∀ m n, ⟪u' m, v' n⟫_ℂ = 0 := fun m n ↦
    inner_eq_zero_of_disjoint_range_proj hPsa measurableSet_Ioo measurableSet_Ioo hdisj
      (hu_mem (φ m)) (hv_mem (φ n))
  have hPuv' : ∀ m n, ⟪P (u' m), P (v' n)⟫_ℂ = 0 := fun m n ↦
    inner_eq_zero_of_disjoint_range_proj hPsa measurableSet_Ioo measurableSet_Ioo hdisj
      (map_mem_range_proj_of_mem hPsa measurableSet_Ioo (hu_mem (φ m)))
      (map_mem_range_proj_of_mem hPsa measurableSet_Ioo (hv_mem (φ n)))
  let η : ℕ → ℝ := fun k ↦ Δ / (3 * ((k : ℝ) + 3) * ((k : ℝ) + 4))
  have hmix_hi : ∀ k t, 0 < t → t < 1 →
      (1 - t) * ‖P (u' k)‖ ^ 2 + t * ‖P (v' k)‖ ^ 2 < (1 - t) * lam₁ ^ 2 + t * lam₂ ^ 2 + η k :=
    fun k t ht0 ht1 ↦ by
      have h1 := mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp (hφ_bd k).1).2] :
        ‖P (u' k)‖ ^ 2 < lam₁ ^ 2 + η k) (sub_pos.mpr ht1)
      have h2 := mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp (hφ_bd k).2).2] :
        ‖P (v' k)‖ ^ 2 < lam₂ ^ 2 + η k) ht0
      linarith
  have hmix_lo : ∀ k t, 0 < t → t < 1 →
      (1 - t) * lam₁ ^ 2 + t * lam₂ ^ 2 - η k < (1 - t) * ‖P (u' k)‖ ^ 2 + t * ‖P (v' k)‖ ^ 2 :=
    fun k t ht0 ht1 ↦ by
      have h1 := mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp (hφ_bd k).1).1] :
        lam₁ ^ 2 - η k < ‖P (u' k)‖ ^ 2) (sub_pos.mpr ht1)
      have h2 := mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp (hφ_bd k).2).1] :
        lam₂ ^ 2 - η k < ‖P (v' k)‖ ^ 2) ht0
      linarith
  have hgap : ∀ k : ℕ, η k + η (k + 1) < (1 / (((k : ℝ) + 2) * ((k : ℝ) + 3))) * Δ := fun k ↦ by
    have hη_le : η (k + 1) ≤ η k := div_le_div_of_nonneg_left hΔ.le (by positivity)
      (by push_cast; nlinarith : 3 * ((k : ℝ) + 3) * ((k : ℝ) + 4) ≤
        3 * (((k + 1 : ℕ) : ℝ) + 3) * (((k + 1 : ℕ) : ℝ) + 4))
    have hlt_η : 2 * η k < Δ / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
      dsimp [η]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpoly : 2 * (((k : ℝ) + 2) * ((k : ℝ) + 3)) < 3 * ((k : ℝ) + 3) * ((k : ℝ) + 4) := by
        nlinarith
      linarith [mul_lt_mul_of_pos_left hpoly hΔ]
    linarith [show (1 / (((k : ℝ) + 2) * ((k : ℝ) + 3))) * Δ =
      Δ / (((k : ℝ) + 2) * ((k : ℝ) + 3)) by ring]
  have hstep : ∀ k : ℕ,
      1 / ((k : ℝ) + 2) - 1 / (((k + 1 : ℕ) : ℝ) + 2) = 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) :=
    fun k ↦ by
      push_cast
      have h1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h2 : (0 : ℝ) < (k : ℝ) + 2 + 1 := by positivity
      field_simp [h1.ne', h2.ne']; ring
  have hinv01 : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 2) ∧ 1 / ((k : ℝ) + 2) < 1 := fun k ↦
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  constructor
  · let t : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
    have ht01 : ∀ k, 0 < t k ∧ t k < 1 := fun k ↦
      ⟨by linarith [(hinv01 k).2], by linarith [(hinv01 k).1]⟩
    obtain ⟨hz_orth, hPz_orth, hPz_sq⟩ := mixed_orthonormal_and_norm_sq (P := P) hu'_orth hv'_orth
      huv' (fun m n hmn ↦ hPu_orth (hφ_mono.injective.ne hmn))
      (fun m n hmn ↦ hPv_orth (hφ_mono.injective.ne hmn)) hPuv'
      (fun k ↦ (ht01 k).1.le) (fun k ↦ (ht01 k).2.le)
    refine (not_attaining_of_orthonormal_strict_norm hz_orth hPz_orth).1
      (strictMono_nat_of_lt_succ fun k ↦ (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
    have hzk : ‖P ((Real.sqrt (1 - t k) : ℂ) • u' k + (Real.sqrt (t k) : ℂ) • v' k)‖ ^ 2 =
        (1 - t k) * ‖P (u' k)‖ ^ 2 + t k * ‖P (v' k)‖ ^ 2 := hPz_sq k
    have hzk1 : ‖P ((Real.sqrt (1 - t (k + 1)) : ℂ) • u' (k + 1) +
        (Real.sqrt (t (k + 1)) : ℂ) • v' (k + 1))‖ ^ 2 =
        (1 - t (k + 1)) * ‖P (u' (k + 1))‖ ^ 2 + t (k + 1) * ‖P (v' (k + 1))‖ ^ 2 := hPz_sq (k + 1)
    rw [hzk, hzk1]
    have hhi := hmix_hi k (t k) (ht01 k).1 (ht01 k).2
    have hlo := hmix_lo (k + 1) (t (k + 1)) (ht01 (k + 1)).1 (ht01 (k + 1)).2
    have hdiff : t (k + 1) - t k = 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
      dsimp [t]; linarith [hstep k]
    have hlin : (1 - t (k + 1)) * lam₁ ^ 2 + t (k + 1) * lam₂ ^ 2 -
        ((1 - t k) * lam₁ ^ 2 + t k * lam₂ ^ 2) = (1 / (((k : ℝ) + 2) * ((k : ℝ) + 3))) * Δ := by
      calc (1 - t (k + 1)) * lam₁ ^ 2 + t (k + 1) * lam₂ ^ 2 -
            ((1 - t k) * lam₁ ^ 2 + t k * lam₂ ^ 2)
          = (t (k + 1) - t k) * Δ := by dsimp [Δ]; ring
        _ = (1 / (((k : ℝ) + 2) * ((k : ℝ) + 3))) * Δ := by rw [hdiff]
    linarith [hgap k, hlin]
  · let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    obtain ⟨hz_orth, hPz_orth, hPz_sq⟩ := mixed_orthonormal_and_norm_sq (P := P) hu'_orth hv'_orth
      huv' (fun m n hmn ↦ hPu_orth (hφ_mono.injective.ne hmn))
      (fun m n hmn ↦ hPv_orth (hφ_mono.injective.ne hmn)) hPuv'
      (fun k ↦ (hinv01 k).1.le) (fun k ↦ (hinv01 k).2.le)
    refine (not_attaining_of_orthonormal_strict_norm hz_orth hPz_orth).2
      (strictAnti_nat_of_succ_lt fun k ↦ (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
    have hzk : ‖P ((Real.sqrt (1 - t k) : ℂ) • u' k + (Real.sqrt (t k) : ℂ) • v' k)‖ ^ 2 =
        (1 - t k) * ‖P (u' k)‖ ^ 2 + t k * ‖P (v' k)‖ ^ 2 := hPz_sq k
    have hzk1 : ‖P ((Real.sqrt (1 - t (k + 1)) : ℂ) • u' (k + 1) +
        (Real.sqrt (t (k + 1)) : ℂ) • v' (k + 1))‖ ^ 2 =
        (1 - t (k + 1)) * ‖P (u' (k + 1))‖ ^ 2 + t (k + 1) * ‖P (v' (k + 1))‖ ^ 2 := hPz_sq (k + 1)
    rw [hzk, hzk1]
    have hlo := hmix_lo k (t k) (hinv01 k).1 (hinv01 k).2
    have hhi := hmix_hi (k + 1) (t (k + 1)) (hinv01 (k + 1)).1 (hinv01 (k + 1)).2
    have hdiff : t k - t (k + 1) = 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := hstep k
    have hlin : (1 - t k) * lam₁ ^ 2 + t k * lam₂ ^ 2 -
        ((1 - t (k + 1)) * lam₁ ^ 2 + t (k + 1) * lam₂ ^ 2) =
        (1 / (((k : ℝ) + 2) * ((k : ℝ) + 3))) * Δ := by
      calc (1 - t k) * lam₁ ^ 2 + t k * lam₂ ^ 2 -
            ((1 - t (k + 1)) * lam₁ ^ 2 + t (k + 1) * lam₂ ^ 2)
          = (t k - t (k + 1)) * Δ := by dsimp [Δ]; ring
        _ = (1 / (((k : ℝ) + 2) * ((k : ℝ) + 3))) * Δ := by rw [hdiff]
    linarith [hgap k, hlin]

private lemma realEssentialSpectrum_eq_singleton_of_essentialInf_eq_essentialSup
    (hH : ¬ FiniteDimensional ℂ H) {P : H →L[ℂ] H} (hP : P.IsPositive)
    (heq : P.essentialInf = P.essentialSup) :
    essentialSpectrum ℂ P = {(P.essentialInf : ℂ)} := by
  have hPsa := hP.isSelfAdjoint
  have hleast := isLeast_realEssentialSpectrum_essentialInf hH hPsa
  have hgreat := isGreatest_realEssentialSpectrum_essentialSup hH hPsa
  have hreal : realEssentialSpectrum P = {P.essentialInf} := by
    ext x; refine ⟨fun hx ↦ le_antisymm ((hgreat.2 hx).trans_eq heq.symm) (hleast.2 hx),
      fun hx ↦ hx.symm ▸ hleast.1⟩
  rw [← ofReal_image_realEssentialSpectrum hPsa, hreal, Set.image_singleton]

/-- **Essential-spectrum singleton theorem for positive `𝒜𝒩` operators**: on an
infinite-dimensional complex Hilbert space, every positive absolutely norm-attaining operator has
singleton essential spectrum `{α}` with `0 ≤ α` (specifically `α = essentialMinimumModulus P`). -/
theorem essentialSpectrum_eq_singleton_of_isAbsolutelyNormAttaining
    (hH : ¬ FiniteDimensional ℂ H) {P : H →L[ℂ] H} (hP : P.IsPositive)
    (hAN : IsAbsolutelyNormAttaining P) :
    ∃ α : ℝ, 0 ≤ α ∧ essentialSpectrum ℂ P = {(α : ℂ)} := by
  have hleast := isLeast_realEssentialSpectrum_essentialInf hH hP.isSelfAdjoint
  have hgreat := isGreatest_realEssentialSpectrum_essentialSup hH hP.isSelfAdjoint
  have hα_nn : 0 ≤ P.essentialInf := by
    rw [← IsPositive.essentialMinimumModulus_eq_essentialInf hP]
    exact essentialMinimumModulus_nonneg hH P
  refine ⟨P.essentialInf, hα_nn,
    realEssentialSpectrum_eq_singleton_of_essentialInf_eq_essentialSup hH hP ?_⟩
  by_contra hne
  exact (not_an_and_not_am_of_essentialInf_lt_essentialSup hH hP
    (lt_of_le_of_ne (hleast.2 hgreat.1) hne)).1 hAN

/-- **Essential-spectrum singleton theorem for positive `𝒜ℳ` operators**: on an
infinite-dimensional complex Hilbert space, every positive absolutely minimum-attaining operator
has singleton essential spectrum `{α}` with `0 ≤ α` (specifically
`α = essentialMinimumModulus P`). -/
theorem essentialSpectrum_eq_singleton_of_isAbsolutelyMinimumAttaining
    (hH : ¬ FiniteDimensional ℂ H) {P : H →L[ℂ] H} (hP : P.IsPositive)
    (hAM : IsAbsolutelyMinimumAttaining P) :
    ∃ α : ℝ, 0 ≤ α ∧ essentialSpectrum ℂ P = {(α : ℂ)} := by
  have hleast := isLeast_realEssentialSpectrum_essentialInf hH hP.isSelfAdjoint
  have hgreat := isGreatest_realEssentialSpectrum_essentialSup hH hP.isSelfAdjoint
  have hα_nn : 0 ≤ P.essentialInf := by
    rw [← IsPositive.essentialMinimumModulus_eq_essentialInf hP]
    exact essentialMinimumModulus_nonneg hH P
  refine ⟨P.essentialInf, hα_nn,
    realEssentialSpectrum_eq_singleton_of_essentialInf_eq_essentialSup hH hP ?_⟩
  by_contra hne
  exact (not_an_and_not_am_of_essentialInf_lt_essentialSup hH hP
    (lt_of_le_of_ne (hleast.2 hgreat.1) hne)).2 hAM

omit [CompleteSpace H] in
private lemma mem_essentialSpectrum_of_not_finiteDimensional_ker {P : H →L[ℂ] H} {lam : ℝ}
    (hinf : ¬ FiniteDimensional ℂ (P - (lam : ℂ) • (1 : H →L[ℂ] H)).ker) :
    (lam : ℂ) ∈ essentialSpectrum ℂ P := by
  rw [mem_essentialSpectrum_iff]
  intro hF
  have hker_eq :
      ((lam : ℂ) • (1 : H →L[ℂ] H) - P).ker = (P - (lam : ℂ) • (1 : H →L[ℂ] H)).ker := by
    ext x; simp only [LinearMap.mem_ker, coe_coe, sub_apply, smul_apply]; rw [sub_eq_zero,
      sub_eq_zero, eq_comm]
  exact hinf (hker_eq ▸ hF.finite_ker)

/-- A positive absolutely norm-attaining operator cannot have two distinct eigenvalues with
infinite-dimensional eigenspaces. -/
theorem not_two_infiniteDimensional_ker_of_isAbsolutelyNormAttaining {P : H →L[ℂ] H}
    (hP : P.IsPositive) (hAN : IsAbsolutelyNormAttaining P) {γ β : ℝ} (hγβ : γ < β)
    (hγ_inf : ¬ FiniteDimensional ℂ (P - (γ : ℂ) • (1 : H →L[ℂ] H)).ker)
    (hβ_inf : ¬ FiniteDimensional ℂ (P - (β : ℂ) • (1 : H →L[ℂ] H)).ker) : False := by
  have hH : ¬ FiniteDimensional ℂ H := fun _ ↦ hγ_inf inferInstance
  obtain ⟨α, -, hα⟩ := essentialSpectrum_eq_singleton_of_isAbsolutelyNormAttaining hH hP hAN
  have hγ : (γ : ℂ) = (α : ℂ) := by
    have hm := mem_essentialSpectrum_of_not_finiteDimensional_ker hγ_inf
    rwa [hα, mem_singleton_iff] at hm
  have hβ : (β : ℂ) = (α : ℂ) := by
    have hm := mem_essentialSpectrum_of_not_finiteDimensional_ker hβ_inf
    rwa [hα, mem_singleton_iff] at hm
  exact hγβ.ne (Complex.ofReal_injective (hγ.trans hβ.symm))

/-- A positive absolutely minimum-attaining operator cannot have two distinct eigenvalues with
infinite-dimensional eigenspaces. -/
theorem not_two_infiniteDimensional_ker_of_isAbsolutelyMinimumAttaining {P : H →L[ℂ] H}
    (hP : P.IsPositive) (hAM : IsAbsolutelyMinimumAttaining P) {γ β : ℝ} (hγβ : γ < β)
    (hγ_inf : ¬ FiniteDimensional ℂ (P - (γ : ℂ) • (1 : H →L[ℂ] H)).ker)
    (hβ_inf : ¬ FiniteDimensional ℂ (P - (β : ℂ) • (1 : H →L[ℂ] H)).ker) : False := by
  have hH : ¬ FiniteDimensional ℂ H := fun _ ↦ hγ_inf inferInstance
  obtain ⟨α, -, hα⟩ := essentialSpectrum_eq_singleton_of_isAbsolutelyMinimumAttaining hH hP hAM
  have hγ : (γ : ℂ) = (α : ℂ) := by
    have hm := mem_essentialSpectrum_of_not_finiteDimensional_ker hγ_inf
    rwa [hα, mem_singleton_iff] at hm
  have hβ : (β : ℂ) = (α : ℂ) := by
    have hm := mem_essentialSpectrum_of_not_finiteDimensional_ker hβ_inf
    rwa [hα, mem_singleton_iff] at hm
  exact hγβ.ne (Complex.ofReal_injective (hγ.trans hβ.symm))

end EssentialSpectrumSingleton

end PaperLib.ContinuousLinearMap
