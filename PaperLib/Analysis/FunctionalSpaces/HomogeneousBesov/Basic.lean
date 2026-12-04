/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley

import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Homogeneous Littlewood–Paley Blocks and Homogeneous Besov Spaces

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure and let `F`
be a complex Banach space. Given a smooth radial bump function `φ : ContDiffBump (0 : E)` and its
two-sided dyadic partition `ψⱼ ξ = φ (2^{-j} ξ) - φ (2^{1-j} ξ)` (`j : ℤ`,
`ContDiffBump.littlewoodPaley`), this module develops the **homogeneous Littlewood–Paley blocks**
`\dot{Δ}ⱼ u = 𝓕⁻ (ψⱼ • 𝓕 u)` and low-frequency cutoffs `\dot{S}ⱼ u = 𝓕⁻ (φ (2^{-j} ·) • 𝓕 u)`
on `𝓢'(E, F)`, together with the **homogeneous Besov spaces** `\dot{B}^s_{p,q}(E; F)`
(`s : ℝ`, `1 ≤ p, q ≤ ∞`), their seminorms, Bernstein and Lebesgue embeddings, spatial dilation
scaling, and non-vacuity / sharpness witnesses.

## Main declarations

* `ContDiffBump.hasCompactSupport_littlewoodPaley_homogeneous_besov`,
  `ContDiffBump.hasTemperateGrowth_ofReal_littlewoodPaley`,
  `ContDiffBump.littlewoodPaley_apply_eq_zero_apply`,
  `ContDiffBump.integral_norm_fourierInv_littlewoodPaley`,
  `ContDiffBump.exists_littlewoodPaley_mul_eq_zero`: cutoff properties and finite overlap.
* `TemperedDistribution.homLittlewoodPaleyBlock`, `TemperedDistribution.homLowFreqCutoff`:
  homogeneous dyadic blocks and low-frequency cutoffs (`j : ℤ`), with commutation, telescoping,
  almost orthogonality, spectral localization, uniform `Lᵖ` bounds, Bernstein integrability and
  derivative inequalities, and vanishing on origin-supported spectra and constants.
* `TemperedDistribution.MemHomBesov`, `TemperedDistribution.homBesovSeminorm`: homogeneous Besov
  membership and seminorm with full seminorm API, bump-function equivalence, Bernstein embedding,
  and Lebesgue embeddings `Lᵖ ↪ \dot{B}^0_{p,∞} ↪ \dot{B}^{n (1/r - 1/p)}_{r,∞}`.
* `TemperedDistribution.dilateCLM`, `TemperedDistribution.exists_homBesovSeminorm_dilateCLM_le`,
  `TemperedDistribution.exists_homBesovSeminorm_smul_dilateCLM_le_critical`: spatial dilation on
  `𝓢'(E, F)`, homogeneous Besov scaling law, and critical Navier–Stokes invariance.
* `TemperedDistribution.exists_memHomBesov_and_homBesovSeminorm_pos`,
  `TemperedDistribution.exists_ne_zero_and_memHomBesov_and_homBesovSeminorm_eq_zero`,
  `TemperedDistribution.exists_not_memHomBesov_zero_top_top`: positive non-vacuity, constant-kernel,
  and Dirac-delta non-tautology witnesses.
-/

public section

noncomputable section

open Metric Set MeasureTheory Filter Topology FourierTransform
open scoped ENNReal SchwartzMap LineDeriv

/-! ### Homogeneous Littlewood–Paley cutoffs -/

namespace ContDiffBump

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  (φ : ContDiffBump (0 : E))

/-- **Dyadic scaling of homogeneous Littlewood–Paley cutoffs:** `ψⱼ ξ = ψ₀ (2^{-j} ξ)`. -/
theorem littlewoodPaley_apply_eq_zero_apply (j : ℤ) (ξ : E) :
    φ.littlewoodPaley j ξ = φ.littlewoodPaley 0 (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  simp only [littlewoodPaley_apply, zpow_zero, inv_one, one_mul, zero_sub, zpow_neg_one, inv_inv,
    smul_smul]
  congr 2
  rw [zpow_sub_one₀ two_ne_zero, mul_inv, inv_inv, mul_comm]

/-- **Finite overlap of homogeneous Littlewood–Paley cutoffs.** For two bump functions `φ` and `φ'`,
there is `L : ℕ` such that `ψⱼ ξ * ψ'ₖ ξ = 0` whenever `j + L ≤ k`. -/
theorem exists_littlewoodPaley_mul_eq_zero (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ j k : ℤ, j + L ≤ k → ∀ ξ : E,
      φ.littlewoodPaley j ξ * φ'.littlewoodPaley k ξ = 0 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (φ.rOut / φ'.rIn) (one_lt_two (α := ℝ))
  have hn' : φ.rOut ≤ 2 ^ n * φ'.rIn := ((div_lt_iff₀ φ'.rIn_pos).1 hn).le
  refine ⟨n + 1, fun j k hjk ξ ↦ ?_⟩
  rcases le_or_gt ‖ξ‖ (2 ^ (k - 1) * φ'.rIn) with hξ | hξ
  · rw [φ'.littlewoodPaley_eq_zero_of_norm_le hξ, mul_zero]
  · refine mul_eq_zero_of_left (φ.littlewoodPaley_eq_zero_of_le_norm (le_trans ?_ hξ.le)) _
    calc (2 : ℝ) ^ j * φ.rOut ≤ 2 ^ j * (2 ^ n * φ'.rIn) :=
          mul_le_mul_of_nonneg_left hn' (zpow_nonneg zero_le_two _)
      _ = 2 ^ (j + (n : ℤ)) * φ'.rIn := by rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_assoc]
      _ ≤ 2 ^ (k - 1) * φ'.rIn := mul_le_mul_of_nonneg_right
          (zpow_le_zpow_right₀ one_le_two (by push_cast at hjk; omega)) φ'.rIn_pos.le

/-- **Pointwise finite-window decomposition between two homogeneous partitions.** -/
theorem exists_littlewoodPaley_eq_sum_Icc (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ (j : ℤ) (ξ : E),
      φ'.littlewoodPaley j ξ =
        ∑ k ∈ Finset.Icc (j - L) (j + L), φ'.littlewoodPaley j ξ * φ.littlewoodPaley k ξ := by
  obtain ⟨L₁, hL₁⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ'
  obtain ⟨L₂, hL₂⟩ := φ'.exists_littlewoodPaley_mul_eq_zero φ
  refine ⟨max L₁ L₂, fun j ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hsum := (φ.hasSum_littlewoodPaley hξ).mul_left (φ'.littlewoodPaley j ξ)
    rw [mul_one] at hsum
    have hzero : ∀ k ∉ Finset.Icc (j - max L₁ L₂) (j + max L₁ L₂),
        φ'.littlewoodPaley j ξ * φ.littlewoodPaley k ξ = 0 := fun k hk ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      rcases hk with hk | hk
      · rw [mul_comm]; exact hL₁ k j (by omega) ξ
      · exact hL₂ j k (by omega) ξ
    exact ((hasSum_sum_of_ne_finset_zero hzero).unique hsum).symm

/-- **Pointwise finite-window decomposition of a dilated homogeneous cutoff.** -/
private theorem exists_littlewoodPaley_smul_eq_sum_Icc :
    ∃ M : ℕ, ∀ {lam : ℝ} {k : ℤ}, (2 : ℝ) ^ k < lam → lam ≤ (2 : ℝ) ^ (k + 1) →
      ∀ (j : ℤ) (ξ : E),
        φ.littlewoodPaley j (lam • ξ) =
          ∑ m ∈ Finset.Icc (j - k - M) (j - k + M),
            φ.littlewoodPaley j (lam • ξ) * φ.littlewoodPaley m ξ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) (one_lt_two (α := ℝ))
  have hn' : φ.rOut ≤ 2 ^ n * φ.rIn := ((div_lt_iff₀ φ.rIn_pos).1 hn).le
  refine ⟨n + 2, fun {lam} {k} hlo hhi j ξ ↦ ?_⟩
  have hlam : 0 < lam := (zpow_pos two_pos k).trans hlo
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hsum := (φ.hasSum_littlewoodPaley hξ).mul_left (φ.littlewoodPaley j (lam • ξ))
    rw [mul_one] at hsum
    have hzero : ∀ m ∉ Finset.Icc (j - k - (n + 2 : ℕ)) (j - k + (n + 2 : ℕ)),
        φ.littlewoodPaley j (lam • ξ) * φ.littlewoodPaley m ξ = 0 := fun m hm ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
      rcases hm with hm | hm
      · rcases le_or_gt (2 ^ m * φ.rOut) ‖ξ‖ with h | h
        · rw [φ.littlewoodPaley_eq_zero_of_le_norm h, mul_zero]
        · refine mul_eq_zero_of_left (φ.littlewoodPaley_eq_zero_of_norm_le ?_) _
          rw [norm_smul, Real.norm_of_nonneg hlam.le]
          calc lam * ‖ξ‖ ≤ 2 ^ (k + 1) * (2 ^ m * φ.rOut) :=
                mul_le_mul hhi h.le (norm_nonneg _) (zpow_nonneg zero_le_two _)
            _ ≤ 2 ^ (k + 1) * (2 ^ m * (2 ^ n * φ.rIn)) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hn' (zpow_nonneg zero_le_two _))
                (zpow_nonneg zero_le_two _)
            _ = 2 ^ (k + 1 + m + (n : ℤ)) * φ.rIn := by
                rw [← zpow_natCast (2 : ℝ) n, ← mul_assoc, ← mul_assoc,
                  ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
            _ ≤ 2 ^ (j - 1) * φ.rIn := mul_le_mul_of_nonneg_right
                (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le
      · rcases le_or_gt ‖ξ‖ (2 ^ (m - 1) * φ.rIn) with h | h
        · rw [φ.littlewoodPaley_eq_zero_of_norm_le h, mul_zero]
        · refine mul_eq_zero_of_left (φ.littlewoodPaley_eq_zero_of_le_norm ?_) _
          rw [norm_smul, Real.norm_of_nonneg hlam.le]
          calc (2 : ℝ) ^ j * φ.rOut ≤ 2 ^ j * (2 ^ n * φ.rIn) :=
                mul_le_mul_of_nonneg_left hn' (zpow_nonneg zero_le_two _)
            _ = 2 ^ k * (2 ^ (j - k + (n : ℤ)) * φ.rIn) := by
                rw [← zpow_natCast (2 : ℝ) n, ← mul_assoc, ← mul_assoc,
                  ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 2; omega
            _ ≤ 2 ^ k * (2 ^ (m - 1) * φ.rIn) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega))
                  φ.rIn_pos.le) (zpow_nonneg zero_le_two _)
            _ ≤ lam * ‖ξ‖ := mul_le_mul hlo.le h.le
                (mul_nonneg (zpow_nonneg zero_le_two _) φ.rIn_pos.le) hlam.le
    exact ((hasSum_sum_of_ne_finset_zero hzero).unique hsum).symm

end NormedSpace

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (φ : ContDiffBump (0 : E))

/-- Each homogeneous Littlewood–Paley cutoff `ψⱼ` is compactly supported. -/
theorem hasCompactSupport_littlewoodPaley_homogeneous_besov (j : ℤ)
    : HasCompactSupport (φ.littlewoodPaley j) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 ^ j * φ.rOut)) fun ξ hξ ↦
    φ.littlewoodPaley_eq_zero_of_le_norm
      (not_le.1 (by simpa [mem_closedBall_zero_iff] using hξ)).le

/-- Each homogeneous Littlewood–Paley cutoff `ψⱼ` has temperate growth. -/
@[fun_prop]
theorem hasTemperateGrowth_littlewoodPaley (j : ℤ) : (φ.littlewoodPaley j).HasTemperateGrowth :=
  (φ.hasCompactSupport_littlewoodPaley_homogeneous_besov j).hasTemperateGrowth
    (φ.contDiff_littlewoodPaley j)

/-- Each homogeneous Littlewood–Paley cutoff `ψⱼ` viewed as a complex symbol has temperate
growth. -/
theorem hasTemperateGrowth_ofReal_littlewoodPaley (j : ℤ) :
    (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)).HasTemperateGrowth := by fun_prop

private theorem hasTemperateGrowth_ofReal_comp_zpow (j : ℤ) :
    (fun ξ : E ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
  ((φ.hasCompactSupport.comp_smul (inv_ne_zero (zpow_ne_zero j two_ne_zero))).comp_left
    Complex.ofReal_zero).hasTemperateGrowth
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _)))

end FiniteDimensional

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (φ : ContDiffBump (0 : E))

/-- **Invariance of the kernel `L¹` norm:** every `𝓕⁻ ψⱼ` (`j : ℤ`) has the same `L¹` norm as
`𝓕⁻ ψ₀`. -/
theorem integral_norm_fourierInv_littlewoodPaley (j : ℤ) :
    ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) x‖ =
      ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) x‖ := by
  simp_rw [φ.littlewoodPaley_apply_eq_zero_apply j]
  exact TauCeti.integral_norm_fourierInv_comp_smul
    (fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) (inv_ne_zero (zpow_ne_zero j two_ne_zero))

end InnerProductSpace

end ContDiffBump

/-! ### Spatial dilation, homogeneous Littlewood–Paley blocks, and low-frequency cutoffs -/

namespace TemperedDistribution

section DilationBasic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (F) in
/-- **Spatial dilation on tempered distributions.** For `lam > 0`, `dilateCLM F hlam` extends
`f ↦ (x ↦ f (lam • x))` by `(dilateCLM F hlam u) ψ = lam^{-n} • u (y ↦ ψ (lam⁻¹ • y))`. -/
def dilateCLM {lam : ℝ} (hlam : 0 < lam) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  (((lam ^ Module.finrank ℝ E : ℝ)⁻¹ : ℂ) •
    PointwiseConvergenceCLM.precomp F
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 lam⁻¹ (inv_ne_zero hlam.ne')))))

/-- Unfolding `TemperedDistribution.dilateCLM`. -/
theorem dilateCLM_def {lam : ℝ} (hlam : 0 < lam) :
    dilateCLM (E := E) F hlam =
      (((lam ^ Module.finrank ℝ E : ℝ)⁻¹ : ℂ) •
        PointwiseConvergenceCLM.precomp F
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
            (ContinuousLinearEquiv.smulLeft (Units.mk0 lam⁻¹ (inv_ne_zero hlam.ne'))))) := (rfl)

/-- Evaluation of `TemperedDistribution.dilateCLM` on a tempered distribution and a test
function. -/
theorem dilateCLM_apply {lam : ℝ} (hlam : 0 < lam) (u : 𝓢'(E, F)) (ψ : 𝓢(E, ℂ)) :
    dilateCLM F hlam u ψ =
      (((lam ^ Module.finrank ℝ E : ℝ)⁻¹ : ℂ) •
        u (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 lam⁻¹ (inv_ne_zero hlam.ne'))) ψ)) := (rfl)

/-- Dilation by `1` is the identity on tempered distributions. -/
@[simp]
theorem dilateCLM_one : dilateCLM (E := E) F one_pos = ContinuousLinearMap.id ℂ 𝓢'(E, F) := by
  ext u ψ
  rw [dilateCLM_apply]
  have hψ : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 : ℝ)⁻¹ (inv_ne_zero one_ne_zero))) ψ = ψ := by
    ext x
    change ψ ((1 : ℝ)⁻¹ • x) = ψ x
    simp
  rw [hψ]; simp

/-- Composition of spatial dilations multiplies the dilation factors. -/
theorem dilateCLM_mul {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (u : 𝓢'(E, F)) :
    dilateCLM F h₁ (dilateCLM F h₂ u) = dilateCLM F (mul_pos h₁ h₂) u := by
  ext ψ
  rw [dilateCLM_apply, dilateCLM_apply, dilateCLM_apply, smul_smul]
  have hψ : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 lam₂⁻¹ (inv_ne_zero h₂.ne')))
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 lam₁⁻¹ (inv_ne_zero h₁.ne'))) ψ) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft
          (Units.mk0 (lam₁ * lam₂)⁻¹ (inv_ne_zero (mul_pos h₁ h₂).ne'))) ψ := by
    ext x
    simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0, smul_smul, mul_inv]
  rw [hψ]; congr 1; rw [mul_pow, Complex.ofReal_mul, mul_inv]

end DilationBasic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (F) in
/-- The **homogeneous Littlewood–Paley block** `\dot{Δ}ⱼ u = 𝓕⁻ (ψⱼ • 𝓕 u)` (`j : ℤ`). -/
def homLittlewoodPaleyBlock (φ : ContDiffBump (0 : E)) (j : ℤ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  fourierMultiplierCLM F fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)

variable (F) in
/-- The **homogeneous low-frequency cutoff** `\dot{S}ⱼ u = 𝓕⁻ (φ (2^{-j} ·) • 𝓕 u)` (`j : ℤ`). -/
def homLowFreqCutoff (φ : ContDiffBump (0 : E)) (j : ℤ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  fourierMultiplierCLM F fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)

section Blocks

variable (φ : ContDiffBump (0 : E))

theorem homLittlewoodPaleyBlock_eq_fourierMultiplierCLM (j : ℤ) :
    homLittlewoodPaleyBlock F φ j =
      fourierMultiplierCLM F fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) := (rfl)

theorem homLittlewoodPaleyBlock_apply (j : ℤ) (u : 𝓢'(E, F)) :
    homLittlewoodPaleyBlock F φ j u =
      fourierMultiplierCLM F (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) u := (rfl)

theorem homLowFreqCutoff_eq_fourierMultiplierCLM (j : ℤ) :
    homLowFreqCutoff F φ j =
      fourierMultiplierCLM F fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) := (rfl)

theorem homLowFreqCutoff_apply (j : ℤ) (u : 𝓢'(E, F)) :
    homLowFreqCutoff F φ j u =
      fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) u := (rfl)

/-- Homogeneous Littlewood–Paley blocks commute with every Fourier multiplier of temperate
growth. -/
theorem homLittlewoodPaleyBlock_fourierMultiplierCLM_comm {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (j : ℤ) (u : 𝓢'(E, F)) :
    homLittlewoodPaleyBlock F φ j (fourierMultiplierCLM F g u) =
      fourierMultiplierCLM F g (homLittlewoodPaleyBlock F φ j u) := by
  rw [homLittlewoodPaleyBlock_apply, homLittlewoodPaleyBlock_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hg
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) hg, mul_comm]

/-- Homogeneous Littlewood–Paley blocks commute with one another. -/
theorem homLittlewoodPaleyBlock_comm (j k : ℤ) (u : 𝓢'(E, F)) :
    homLittlewoodPaleyBlock F φ j (homLittlewoodPaleyBlock F φ k u) =
      homLittlewoodPaleyBlock F φ k (homLittlewoodPaleyBlock F φ j u) := by
  simp only [homLittlewoodPaleyBlock_apply φ k]
  exact homLittlewoodPaleyBlock_fourierMultiplierCLM_comm φ
    (φ.hasTemperateGrowth_ofReal_littlewoodPaley k) j u

/-- **Telescoping partial sums:** `∑_{a < j ≤ b} \dot{Δ}ⱼ = \dot{S}_b - \dot{S}_a` for `a ≤ b`. -/
theorem sum_homLittlewoodPaleyBlock_Ioc {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ioc a b, homLittlewoodPaleyBlock F φ j =
      homLowFreqCutoff F φ b - homLowFreqCutoff F φ a := by
  simp_rw [homLittlewoodPaleyBlock_eq_fourierMultiplierCLM]
  rw [← fourierMultiplierCLM_sum F fun j _ ↦ φ.hasTemperateGrowth_ofReal_littlewoodPaley j]
  have hga := φ.hasTemperateGrowth_ofReal_comp_zpow a
  have hneg : ((-1 : ℂ) • fun ξ : E ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)).HasTemperateGrowth := by
    change (fun ξ : E ↦ (-1 : ℂ) * (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)).HasTemperateGrowth
    fun_prop
  have hsub : (fun ξ : E ↦ ∑ j ∈ Finset.Ioc a b, (φ.littlewoodPaley j ξ : ℂ)) =
      (fun ξ : E ↦ (φ (((2 : ℝ) ^ b)⁻¹ • ξ) : ℂ)) +
        (-1 : ℂ) • (fun ξ : E ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) := by
    funext ξ; rw [← Complex.ofReal_sum, φ.sum_littlewoodPaley_Ioc hab]; simp [sub_eq_add_neg]
  rw [hsub, fourierMultiplierCLM_add (φ.hasTemperateGrowth_ofReal_comp_zpow b) hneg,
    fourierMultiplierCLM_smul hga (-1 : ℂ)]
  simp [homLowFreqCutoff_eq_fourierMultiplierCLM, sub_eq_add_neg]

/-- Composition of homogeneous Littlewood–Paley blocks of two bump functions. -/
theorem homLittlewoodPaleyBlock_compL_homLittlewoodPaleyBlock (φ' : ContDiffBump (0 : E))
    (j k : ℤ) :
    homLittlewoodPaleyBlock F φ j ∘L homLittlewoodPaleyBlock F φ' k =
      fourierMultiplierCLM F fun ξ ↦
        ((φ.littlewoodPaley j ξ * φ'.littlewoodPaley k ξ : ℝ) : ℂ) := by
  rw [homLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    homLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_compL_fourierMultiplierCLM
      (φ'.hasTemperateGrowth_ofReal_littlewoodPaley k)
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)]
  congr 1; funext ξ; simp [mul_comm]

/-- **Almost orthogonality:** `\dot{Δ}ⱼ \dot{Δ}'ₖ = \dot{Δ}'ₖ \dot{Δ}ⱼ = 0` for `j + L ≤ k`. -/
theorem exists_homLittlewoodPaleyBlock_compL_eq_zero (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ j k : ℤ, j + L ≤ k →
      homLittlewoodPaleyBlock F φ j ∘L homLittlewoodPaleyBlock F φ' k = 0 ∧
        homLittlewoodPaleyBlock F φ' k ∘L homLittlewoodPaleyBlock F φ j = 0 := by
  obtain ⟨L, hL⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ'
  refine ⟨L, fun j k hjk ↦ ⟨?_, ?_⟩⟩
  · simp_rw [homLittlewoodPaleyBlock_compL_homLittlewoodPaleyBlock, hL j k hjk,
      Complex.ofReal_zero, fourierMultiplierCLM_const, zero_smul]
  · simp_rw [homLittlewoodPaleyBlock_compL_homLittlewoodPaleyBlock,
      mul_comm _ (φ.littlewoodPaley j _), hL j k hjk, Complex.ofReal_zero,
      fourierMultiplierCLM_const, zero_smul]

/-- **Change of bump function for homogeneous blocks:**
`\dot{Δ}'ⱼ u = ∑_{k ∈ [j - L, j + L]} \dot{Δ}'ⱼ (\dot{Δ}ₖ u)`. -/
theorem exists_homLittlewoodPaleyBlock_eq_sum_Icc (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ (j : ℤ) (u : 𝓢'(E, F)),
      homLittlewoodPaleyBlock F φ' j u =
        ∑ k ∈ Finset.Icc (j - L) (j + L),
          homLittlewoodPaleyBlock F φ' j (homLittlewoodPaleyBlock F φ k u) := by
  obtain ⟨L, hL⟩ := φ.exists_littlewoodPaley_eq_sum_Icc φ'
  refine ⟨L, fun j u ↦ ?_⟩
  have hsym : (fun ξ : E ↦ (φ'.littlewoodPaley j ξ : ℂ)) =
      fun ξ : E ↦ ∑ k ∈ Finset.Icc (j - L) (j + L),
        ((φ'.littlewoodPaley j ξ * φ.littlewoodPaley k ξ : ℝ) : ℂ) := by
    funext ξ; rw [← Complex.ofReal_sum, ← hL j ξ]
  have htg (k : ℤ) :
      (fun ξ : E ↦
        ((φ'.littlewoodPaley j ξ * φ.littlewoodPaley k ξ : ℝ) : ℂ)).HasTemperateGrowth := by
    have := φ'.hasTemperateGrowth_ofReal_littlewoodPaley j
    have := φ.hasTemperateGrowth_ofReal_littlewoodPaley k
    simp only [Complex.ofReal_mul]; fun_prop
  rw [homLittlewoodPaleyBlock_apply, hsym, fourierMultiplierCLM_sum F fun k _ ↦ htg k, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← homLittlewoodPaleyBlock_compL_homLittlewoodPaleyBlock, ContinuousLinearMap.comp_apply]

open Distribution in
/-- **Outer spectral support:** `𝓕 (\dot{Δ}ⱼ u)` vanishes outside `closedBall 0 (2^j * φ.rOut)`. -/
theorem isVanishingOn_fourier_homLittlewoodPaleyBlock (j : ℤ) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (homLittlewoodPaleyBlock F φ j u) : 𝓢'(E, F))
      (closedBall 0 (2 ^ j * φ.rOut))ᶜ := by
  rw [homLittlewoodPaleyBlock_apply]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  rw [φ.littlewoodPaley_eq_zero_of_le_norm
    (not_le.1 (mt mem_closedBall_zero_iff.2 hξ)).le, Complex.ofReal_zero]

open Distribution in
/-- **Inner spectral support:** `𝓕 (\dot{Δ}ⱼ u)` vanishes on `ball 0 (2^(j-1) * φ.rIn)`. -/
theorem isVanishingOn_fourier_homLittlewoodPaleyBlock_ball (j : ℤ) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (homLittlewoodPaleyBlock F φ j u) : 𝓢'(E, F))
      (ball 0 (2 ^ (j - 1) * φ.rIn)) := by
  rw [homLittlewoodPaleyBlock_apply]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  rw [φ.littlewoodPaley_eq_zero_of_norm_le (mem_ball_zero_iff.1 hξ).le, Complex.ofReal_zero]

/-- **Vanishing on origin-supported spectra:** if `𝓕 u` vanishes on `{0}ᶜ`, then `\dot{Δ}ⱼ u = 0`
for all `j : ℤ`. -/
theorem homLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_zero {u : 𝓢'(E, F)}
    (hu : Distribution.IsVanishingOn (𝓕 u : 𝓢'(E, F)) ({0}ᶜ)) (j : ℤ) :
    homLittlewoodPaleyBlock F φ j u = 0 := by
  ext ψ
  rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_apply,
    TemperedDistribution.fourierInv_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    zero_apply]
  refine hu _ ?_
  have hfun : ⇑(SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (𝓕⁻ ψ)) =
      fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) • (𝓕⁻ ψ) ξ :=
    funext fun ξ ↦
      SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) (𝓕⁻ ψ) ξ
  rw [hfun]
  refine (tsupport_smul_subset_left _ _).trans <|
    (tsupport_comp_subset Complex.ofReal_zero (φ.littlewoodPaley j)).trans <|
    (φ.tsupport_littlewoodPaley_subset j).trans fun ξ hξ hzero ↦ ?_
  rw [Set.mem_singleton_iff] at hzero; subst hzero
  have hpos : (0 : ℝ) < 2 ^ (j - 1) * φ.rIn := mul_pos (zpow_pos two_pos _) φ.rIn_pos
  have := hξ.1; rw [norm_zero] at this; linarith

section Lp

variable [CompleteSpace F]

/-- **Vanishing on constants:** every homogeneous Littlewood–Paley block of a constant function in
`L^∞` is zero. -/
theorem homLittlewoodPaleyBlock_const_eq_zero (c : F) (j : ℤ) :
    homLittlewoodPaleyBlock F φ j
      (((memLp_top_const c : MemLp (fun _ : E ↦ c) ∞ (volume : Measure E)).toLp (fun _ : E ↦ c) :
        Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) = 0 := by
  refine homLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_zero φ ?_ j
  intro ψ hψ
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  have hae : (fun x : E ↦ (𝓕 ψ : 𝓢(E, ℂ)) x •
      ((memLp_top_const c : MemLp (fun _ : E ↦ c) ∞ (volume : Measure E)).toLp (fun _ : E ↦ c)
        x)) =ᵐ[volume] fun x : E ↦ (𝓕 ψ : 𝓢(E, ℂ)) x • c :=
    ((memLp_top_const c : MemLp (fun _ : E ↦ c) ∞ (volume : Measure E)).coeFn_toLp).mono
      fun x hx ↦ by dsimp only; rw [hx]
  rw [integral_congr_ae hae, integral_smul_const]
  have hint : ∫ x : E, (𝓕 ψ : 𝓢(E, ℂ)) x = ψ 0 := by
    have h0 : ψ 0 = (𝓕⁻ (𝓕 ψ)) 0 := by rw [FourierTransform.fourierInv_fourier_eq]
    rw [h0, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]; simp [SchwartzMap.fourier_coe]
  rw [hint, image_eq_zero_of_notMem_tsupport (fun h0 ↦ hψ h0 rfl), zero_smul]

/-- **Uniform `Lᵖ` boundedness of homogeneous blocks** across all `1 ≤ p ≤ ∞` and `j : ℤ`. -/
theorem exists_homLittlewoodPaleyBlock_eq_and_norm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        homLittlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  refine ⟨∫ x, ‖𝓕⁻ (fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) x‖,
    integral_nonneg fun _ ↦ norm_nonneg _, fun {p} _ j f ↦ ?_⟩
  have hσ := (φ.hasCompactSupport_littlewoodPaley_homogeneous_besov j).comp_left Complex.ofReal_zero
  set σ : 𝓢(E, ℂ) :=
    hσ.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (φ.contDiff_littlewoodPaley j))
  have hσ_coe : (σ : E → ℂ) = fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  obtain ⟨g, hg, hgf⟩ := exists_fourierMultiplierCLM_eq_and_norm_le σ f
  rw [hσ_coe] at hg hgf; rw [φ.integral_norm_fourierInv_littlewoodPaley j] at hgf
  exact ⟨g, hg, hgf⟩

/-- **Uniform `Lᵖ` boundedness of homogeneous low-frequency cutoffs** across all `1 ≤ p ≤ ∞` and
`j : ℤ`. -/
theorem exists_homLowFreqCutoff_eq_and_norm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        homLowFreqCutoff F φ j (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  refine ⟨∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖,
    integral_nonneg fun _ ↦ norm_nonneg _, fun {p} _ j f ↦ ?_⟩
  have hσ : HasCompactSupport (fun ξ : E ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)) :=
    (φ.hasCompactSupport.comp_smul (inv_ne_zero (zpow_ne_zero j two_ne_zero))).comp_left
      Complex.ofReal_zero
  set σ : 𝓢(E, ℂ) :=
    hσ.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _)))
  have hσ_coe : (σ : E → ℂ) = fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  obtain ⟨g, hg, hgf⟩ := exists_fourierMultiplierCLM_eq_and_norm_le σ f
  rw [hσ_coe] at hg hgf
  rw [TauCeti.integral_norm_fourierInv_comp_smul (fun ξ ↦ (φ ξ : ℂ))
    (inv_ne_zero (zpow_ne_zero j two_ne_zero))] at hgf
  exact ⟨g, hg, hgf⟩

/-- **Bernstein gain of integrability for homogeneous blocks:** for `1 ≤ p ≤ r ≤ ∞`,
`‖\dot{Δ}ⱼ u‖_r ≤ C * 2 ^ (n * (1/p - 1/r) * j) * ‖\dot{Δ}ⱼ u‖_p`. -/
theorem exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpr : p ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      homLittlewoodPaleyBlock F φ j u = f → ∃ g : Lp F r (volume : Measure E),
        homLittlewoodPaleyBlock F φ j u = g ∧
          ‖g‖ ≤ C * 2 ^ (Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹) * j) * ‖f‖ := by
  obtain ⟨C, hC, hB⟩ :=
    TauCeti.exists_eq_and_norm_le_of_isVanishingOn_fourier (E := E) (F := F) hpr
  set a : ℝ := Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)
  refine ⟨C * φ.rOut ^ a, mul_nonneg hC (Real.rpow_nonneg φ.rOut_pos.le a), fun j u f hf ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ := hB (mul_pos (zpow_pos two_pos j) φ.rOut_pos) f
    (hf ▸ isVanishingOn_fourier_homLittlewoodPaleyBlock φ j u)
  refine ⟨g, hf.trans hg, hgf.trans_eq ?_⟩
  rw [Real.mul_rpow (zpow_nonneg zero_le_two j) φ.rOut_pos.le, ← Real.rpow_intCast,
    ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ) a]; ring

/-- **Bernstein derivative inequality for homogeneous blocks:**
`‖∂_{m} (\dot{Δ}ⱼ u)‖_p ≤ C * 2 ^ j * ‖m‖ * ‖\dot{Δ}ⱼ u‖_p`. -/
theorem exists_lineDerivOp_homLittlewoodPaleyBlock_eq_and_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      homLittlewoodPaleyBlock F φ j u = f → ∀ m : E,
      ∃ g : Lp F p (volume : Measure E),
        ∂_{m} (homLittlewoodPaleyBlock F φ j u) = g ∧ ‖g‖ ≤ C * (2 : ℝ) ^ j * ‖m‖ * ‖f‖ := by
  obtain ⟨C, _, hB⟩ :=
    TauCeti.exists_iteratedLineDerivOp_eq_and_norm_le_of_isVanishingOn_fourier (E := E) (F := F)
      (p := p) (q := p) le_rfl
  refine ⟨C ^ 2 * φ.rOut, mul_nonneg (sq_nonneg C) φ.rOut_pos.le, fun j u f hf m ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ := hB 1 (fun _ : Fin 1 ↦ m) (mul_pos (zpow_pos two_pos j) φ.rOut_pos) f
    (hf ▸ isVanishingOn_fourier_homLittlewoodPaleyBlock φ j u)
  refine ⟨g, by rw [hf]; simpa [LineDeriv.iteratedLineDerivOp_succ_left,
    LineDeriv.iteratedLineDerivOp_zero] using hg, hgf.trans_eq ?_⟩
  simp only [Nat.cast_one, sub_self, mul_zero, add_zero, Real.rpow_one, Fin.prod_univ_one]; ring

end Lp

end Blocks

/-! ### Homogeneous Besov spaces and seminorms -/

section HomBesov

variable [CompleteSpace F]

private theorem sum_Icc_shift_eq (f : ℤ → ℝ) (j k : ℤ) (L : ℕ) :
    ∑ m ∈ Finset.Icc (j - k - L) (j - k + L), f m =
      ∑ d ∈ Finset.Icc (-(L : ℤ)) L, f (j - k + d) :=
  Finset.sum_bij (fun m _ ↦ m - (j - k))
    (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
    (fun m₁ _ m₂ _ h ↦ by omega)
    (fun d hd ↦ ⟨j - k + d, by rw [Finset.mem_Icc] at hd ⊢; omega, by omega⟩)
    (fun m _ ↦ congrArg f (by omega))

private theorem memℓp_shift {q : ℝ≥0∞} {f : ℤ → ℝ} (hf : Memℓp f q) (k d : ℤ) :
    Memℓp (fun j : ℤ ↦ f (j - k + d)) q := by
  simpa only [Set.indicator_univ, Function.comp_def] using
    hf.indicator_comp (g := fun j : ℤ ↦ j - k + d) (s := Set.univ) fun j₁ _ j₂ _ h ↦ by
      dsimp only at h; omega

private theorem memℓp_sum_Icc_shift {q : ℝ≥0∞} {f : ℤ → ℝ} (hf : Memℓp f q) (k : ℤ) (L : ℕ) :
    Memℓp (fun j : ℤ ↦ ∑ m ∈ Finset.Icc (j - k - L) (j - k + L), f m) q := by
  simp_rw [sum_Icc_shift_eq f _ k L]
  exact Memℓp.finsetSum _ fun d _ ↦ memℓp_shift hf k d

private theorem lp_norm_sum_Icc_shift_le {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f f' : lp (fun _ : ℤ ↦ ℝ) q} (k : ℤ) (L : ℕ)
    (h : ∀ j : ℤ, f' j = ∑ m ∈ Finset.Icc (j - k - L) (j - k + L), f m) :
    ‖f'‖ ≤ (2 * L + 1 : ℝ) * ‖f‖ := by
  set T : ℤ → lp (fun _ : ℤ ↦ ℝ) q := fun d ↦
    ⟨fun j : ℤ ↦ f (j - k + d), memℓp_shift (lp.memℓp f) k d⟩
  have hT (d : ℤ) : ‖T d‖ ≤ ‖f‖ :=
    lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
      (g := fun j : ℤ ↦ j - k + d)
      (fun j₁ _ j₂ _ h' ↦ by linarith [show j₁ - k + d = j₂ - k + d from h']) fun j ↦ by
        simp only [Set.indicator_univ, Function.comp_apply]; rfl
  have hf' : f' = ∑ d ∈ Finset.Icc (-(L : ℤ)) L, T d := by
    ext j
    rw [h j, lp.coeFn_sum, Finset.sum_apply, sum_Icc_shift_eq (fun m ↦ f m) j k L]
  have hcard : ((Finset.Icc (-(L : ℤ)) L).card : ℝ) = 2 * L + 1 := by
    rw [Int.card_Icc]
    have hcast : (((L : ℤ) + 1 - -(L : ℤ)).toNat : ℤ) = (L : ℤ) + 1 - -(L : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    have : (((L : ℤ) + 1 - -(L : ℤ)).toNat : ℝ) = ((L : ℤ) + 1 - -(L : ℤ) : ℤ) := by
      exact_mod_cast hcast
    rw [this]; push_cast; ring
  calc ‖f'‖ ≤ ∑ d ∈ Finset.Icc (-(L : ℤ)) L, ‖T d‖ := hf' ▸ norm_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.Icc (-(L : ℤ)) L, ‖f‖ := Finset.sum_le_sum fun d _ ↦ hT d
    _ = (2 * L + 1 : ℝ) * ‖f‖ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

variable (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A tempered distribution `u` lies in the **homogeneous Besov space** `\dot{B}^s_{p,q}` built
from `φ` if its weighted homogeneous blocks `2^{s j} \dot{Δ}ⱼ u` (`j : ℤ`) form an `ℓ^q(ℤ; Lᵖ)`
sequence. -/
def MemHomBesov (u : 𝓢'(E, F)) : Prop :=
  ∃ v : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q,
    ∀ j : ℤ, (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • homLittlewoodPaleyBlock F φ j u

/-- Unfolding `TemperedDistribution.MemHomBesov`. -/
theorem memHomBesov_def (u : 𝓢'(E, F)) :
    u.MemHomBesov φ s p q ↔
      ∃ v : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q,
        ∀ j : ℤ,
          (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • homLittlewoodPaleyBlock F φ j u :=
  Iff.rfl

/-- The **homogeneous Besov seminorm** `‖u‖_{\dot{B}^s_{p,q}}`, equal to the `ℓ^q(ℤ; Lᵖ)` norm of
`(2^{s j} \dot{Δ}ⱼ u)_{j ∈ ℤ}` when `u ∈ \dot{B}^s_{p,q}` and `0` otherwise. -/
def homBesovSeminorm (u : 𝓢'(E, F)) : ℝ :=
  @dite ℝ (u.MemHomBesov φ s p q) (Classical.propDecidable _)
    (fun h ↦ ‖(memHomBesov_def φ s p q u |>.1 h).choose‖) (fun _ ↦ 0)

/-- Unfolding `TemperedDistribution.homBesovSeminorm`. -/
theorem homBesovSeminorm_def (u : 𝓢'(E, F)) :
    homBesovSeminorm φ s p q u =
      @dite ℝ (u.MemHomBesov φ s p q) (Classical.propDecidable _)
        (fun h ↦ ‖(memHomBesov_def φ s p q u |>.1 h).choose‖) (fun _ ↦ 0) := (rfl)

variable {φ s p q}

/-- `u ∈ \dot{B}^s_{p,q}` iff each block `\dot{Δ}ⱼ u` is an `Lᵖ` function `f j` with
`j ↦ 2 ^ (s * j) * ‖f j‖` in `ℓ^q(ℤ)`. -/
@[simp]
theorem memHomBesov_iff {u : 𝓢'(E, F)} :
    u.MemHomBesov φ s p q ↔ ∃ f : ℤ → Lp F p (volume : Measure E),
      (∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j) ∧
        Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • v j, fun j ↦ ?_,
      (lp.memℓp v).norm.mono fun j ↦ le_of_eq ?_⟩
    · rw [Lp.toTemperedDistribution_smul, hv,
        inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]
    · rw [Real.norm_of_nonneg (by positivity), norm_smul, norm_inv,
        Complex.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ (by positivity)]
  · rintro ⟨f, hf, hmem⟩
    refine ⟨⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j, hmem.mono fun j ↦ le_of_eq ?_⟩,
      fun j ↦ (Lp.toTemperedDistribution_smul _ (f j)).trans (by rw [hf j])⟩
    rw [norm_smul, Complex.norm_of_nonneg (by positivity)]

theorem MemHomBesov.zero : (0 : 𝓢'(E, F)).MemHomBesov φ s p q := ⟨0, fun j ↦ by simp⟩

theorem MemHomBesov.add {u v : 𝓢'(E, F)} (hu : u.MemHomBesov φ s p q)
    (hv : v.MemHomBesov φ s p q) : (u + v).MemHomBesov φ s p q := by
  obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hv
  exact ⟨a + b, fun j ↦ by
    rw [lp.coeFn_add, Pi.add_apply, Lp.toTemperedDistribution_add, ha, hb, map_add, smul_add]⟩

theorem MemHomBesov.smul {u : 𝓢'(E, F)} (hu : u.MemHomBesov φ s p q) (c : ℂ) :
    (c • u).MemHomBesov φ s p q := by
  obtain ⟨a, ha⟩ := hu
  exact ⟨c • a, fun j ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, Lp.toTemperedDistribution_smul, ha, map_smul, smul_comm]⟩

theorem MemHomBesov.neg {u : 𝓢'(E, F)} (hu : u.MemHomBesov φ s p q) :
    (-u).MemHomBesov φ s p q := by simpa using hu.smul (-1)

theorem MemHomBesov.sub {u v : 𝓢'(E, F)} (hu : u.MemHomBesov φ s p q)
    (hv : v.MemHomBesov φ s p q) : (u - v).MemHomBesov φ s p q := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

private theorem weightedBlocks_unique {u : 𝓢'(E, F)}
    {v₁ v₂ : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q}
    (hv₁ : ∀ j : ℤ,
      (v₁ j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • homLittlewoodPaleyBlock F φ j u)
    (hv₂ : ∀ j : ℤ,
      (v₂ j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • homLittlewoodPaleyBlock F φ j u) :
    v₁ = v₂ :=
  lp.ext <| funext fun j ↦
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, hv₁, hv₂]

/-- The homogeneous Besov seminorm equals `‖v‖` for any `v ∈ ℓ^q(ℤ; Lᵖ)` representing the
weighted homogeneous blocks of `u`. -/
theorem homBesovSeminorm_eq_norm_of_forall {u : 𝓢'(E, F)}
    {v : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q}
    (hv : ∀ j : ℤ,
      (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • homLittlewoodPaleyBlock F φ j u) :
    homBesovSeminorm φ s p q u = ‖v‖ := by
  have hu : u.MemHomBesov φ s p q := ⟨v, hv⟩
  rw [homBesovSeminorm_def, dite_eq_left_of_eq_true (eq_true hu),
    weightedBlocks_unique hu.choose_spec hv]

private theorem homBesovSeminorm_eq_lp_norm [Fact (1 ≤ q)] {u : 𝓢'(E, F)}
    {f : ℤ → Lp F p (volume : Measure E)}
    (hf : ∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j)
    (hmem : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q) :
    homBesovSeminorm φ s p q u =
      ‖(⟨fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖, hmem⟩ : lp (fun _ : ℤ ↦ ℝ) q)‖ := by
  have hq : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  set v : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q :=
    ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j,
      hmem.mono fun j ↦ le_of_eq (by rw [norm_smul, Complex.norm_of_nonneg (by positivity)])⟩
  have hv : ∀ j : ℤ,
      (v j : 𝓢'(E, F)) = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • homLittlewoodPaleyBlock F φ j u :=
    fun j ↦ (Lp.toTemperedDistribution_smul _ (f j)).trans (by rw [hf j])
  rw [homBesovSeminorm_eq_norm_of_forall hv]
  refine le_antisymm (lp.norm_mono hq fun j ↦ ?_) (lp.norm_mono hq fun j ↦ ?_)
  · change ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j‖ ≤ ‖(2 : ℝ) ^ (s * j) * ‖f j‖‖
    rw [norm_smul, Complex.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  · change ‖(2 : ℝ) ^ (s * j) * ‖f j‖‖ ≤ ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j‖
    rw [norm_smul, Complex.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- Outside `\dot{B}^s_{p,q}`, the totalized seminorm takes the value `0`. -/
theorem homBesovSeminorm_of_not_mem {u : 𝓢'(E, F)}
    (hu : ¬ u.MemHomBesov φ s p q) : homBesovSeminorm φ s p q u = 0 := by
  rw [homBesovSeminorm_def, dite_eq_right_of_eq_false (eq_false hu)]

theorem homBesovSeminorm_nonneg [Fact (1 ≤ q)] (u : 𝓢'(E, F)) :
    0 ≤ homBesovSeminorm φ s p q u := by
  rw [homBesovSeminorm_def]; split_ifs
  · exact norm_nonneg _
  · exact le_rfl

@[simp]
theorem homBesovSeminorm_zero [Fact (1 ≤ q)] : homBesovSeminorm φ s p q (0 : 𝓢'(E, F)) = 0 := by
  rw [homBesovSeminorm_eq_norm_of_forall (v := 0) fun j ↦ by simp, norm_zero]

/-- Homogeneity of the homogeneous Besov seminorm under complex scalar multiplication. -/
theorem homBesovSeminorm_smul [Fact (1 ≤ q)] (c : ℂ) (u : 𝓢'(E, F)) :
    homBesovSeminorm φ s p q (c • u) = ‖c‖ * homBesovSeminorm φ s p q u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hu : u.MemHomBesov φ s p q
    · obtain ⟨v, hv⟩ := hu
      rw [homBesovSeminorm_eq_norm_of_forall hv,
        homBesovSeminorm_eq_norm_of_forall (v := c • v) fun j ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, Lp.toTemperedDistribution_smul, hv, map_smul,
            smul_comm],
        norm_smul]
    · have hcu : ¬ (c • u).MemHomBesov φ s p q := fun h ↦
        hu (by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹)
      rw [homBesovSeminorm_of_not_mem hcu, homBesovSeminorm_of_not_mem hu, mul_zero]

@[simp]
theorem homBesovSeminorm_neg [Fact (1 ≤ q)] (u : 𝓢'(E, F)) :
    homBesovSeminorm φ s p q (-u) = homBesovSeminorm φ s p q u := by
  simpa using homBesovSeminorm_smul (φ := φ) (s := s) (p := p) (q := q) (-1) u

/-- Subadditivity of the homogeneous Besov seminorm on `\dot{B}^s_{p,q}`. -/
theorem homBesovSeminorm_add_le [Fact (1 ≤ q)] {u v : 𝓢'(E, F)}
    (hu : u.MemHomBesov φ s p q) (hv : v.MemHomBesov φ s p q) :
    homBesovSeminorm φ s p q (u + v) ≤
      homBesovSeminorm φ s p q u + homBesovSeminorm φ s p q v := by
  obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hv
  rw [homBesovSeminorm_eq_norm_of_forall ha, homBesovSeminorm_eq_norm_of_forall hb,
    homBesovSeminorm_eq_norm_of_forall (v := a + b) fun j ↦ by
      rw [lp.coeFn_add, Pi.add_apply, Lp.toTemperedDistribution_add, ha, hb, map_add, smul_add]]
  exact norm_add_le a b

/-- Triangle inequality for differences on `\dot{B}^s_{p,q}`. -/
theorem homBesovSeminorm_sub_le [Fact (1 ≤ q)] {u v : 𝓢'(E, F)}
    (hu : u.MemHomBesov φ s p q) (hv : v.MemHomBesov φ s p q) :
    homBesovSeminorm φ s p q (u - v) ≤
      homBesovSeminorm φ s p q u + homBesovSeminorm φ s p q v := by
  simpa [sub_eq_add_neg] using homBesovSeminorm_add_le hu hv.neg

/-- **Single-block bound:** `2^{s j} ‖\dot{Δ}ⱼ u‖_p ≤ homBesovSeminorm φ s p q u`. -/
theorem rpow_mul_norm_block_le_homBesovSeminorm [Fact (1 ≤ q)] {u : 𝓢'(E, F)}
    (hu : u.MemHomBesov φ s p q) {j : ℤ} {f : Lp F p (volume : Measure E)}
    (hf : homLittlewoodPaleyBlock F φ j u = f) :
    (2 : ℝ) ^ (s * j) * ‖f‖ ≤ homBesovSeminorm φ s p q u := by
  obtain ⟨v, hv⟩ := hu
  have hvf : v j = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, hv j, hf,
        Lp.toTemperedDistribution_smul]
  rw [homBesovSeminorm_eq_norm_of_forall hv]
  calc (2 : ℝ) ^ (s * j) * ‖f‖ = ‖v j‖ := by
        rw [hvf, norm_smul, Complex.norm_of_nonneg (by positivity)]
    _ ≤ ‖v‖ := lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' v j

/-- For `q = ∞`, `homBesovSeminorm φ s p ∞ u = ⨆ j : ℤ, 2 ^ (s * j) * ‖f j‖`. -/
theorem homBesovSeminorm_eq_ciSup {u : 𝓢'(E, F)} {f : ℤ → Lp F p (volume : Measure E)}
    (hf : ∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j)
    (hmem : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) ∞) :
    homBesovSeminorm φ s p ∞ u = ⨆ j : ℤ, (2 : ℝ) ^ (s * j) * ‖f j‖ := by
  rw [homBesovSeminorm_eq_lp_norm hf hmem, lp.norm_eq_ciSup]
  congr 1; funext j; exact Real.norm_of_nonneg (by positivity)

/-- For `1 ≤ q < ∞`, `homBesovSeminorm` equals `(∑' j : ℤ, (2^{s j} ‖f j‖)^q)^{1/q}`. -/
theorem homBesovSeminorm_eq_tsum_rpow [Fact (1 ≤ q)] (hq : q ≠ ∞) {u : 𝓢'(E, F)}
    {f : ℤ → Lp F p (volume : Measure E)}
    (hf : ∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j)
    (hmem : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q) :
    homBesovSeminorm φ s p q u =
      (∑' j : ℤ, ((2 : ℝ) ^ (s * j) * ‖f j‖) ^ q.toReal) ^ (1 / q.toReal) := by
  rw [homBesovSeminorm_eq_lp_norm hf hmem,
    lp.norm_eq_tsum_rpow (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq)]
  congr 1; refine tsum_congr fun j ↦ ?_
  rw [show ‖(⟨fun i : ℤ ↦ (2 : ℝ) ^ (s * i) * ‖f i‖, hmem⟩ : lp (fun _ : ℤ ↦ ℝ) q) j‖ =
    (2 : ℝ) ^ (s * j) * ‖f j‖ from Real.norm_of_nonneg (by positivity)]

/-- Shared `ℓ^q` window-sum transfer lemma for bump-function changes (`k = 0`) and dilations. -/
private theorem memHomBesov_and_seminorm_le_of_window [Fact (1 ≤ q)]
    {φ₁ φ₂ : ContDiffBump (0 : E)} {u₁ u₂ : 𝓢'(E, F)} {k : ℤ} {L : ℕ} {K : ℝ} (hK : 0 ≤ K)
    {f₁ f₂ : ℤ → Lp F p (volume : Measure E)}
    (hf₁ : ∀ j : ℤ, homLittlewoodPaleyBlock F φ₁ j u₁ = f₁ j)
    (hf₂ : ∀ j : ℤ, homLittlewoodPaleyBlock F φ₂ j u₂ = f₂ j)
    (hmem₁ : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f₁ j‖) q)
    (hle : ∀ j : ℤ, (2 : ℝ) ^ (s * j) * ‖f₂ j‖ ≤
      K * ∑ m ∈ Finset.Icc (j - k - L) (j - k + L), (2 : ℝ) ^ (s * m) * ‖f₁ m‖) :
    u₂.MemHomBesov φ₂ s p q ∧
      homBesovSeminorm φ₂ s p q u₂ ≤ K * (2 * L + 1) * homBesovSeminorm φ₁ s p q u₁ := by
  have hq : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hmem₂ : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f₂ j‖) q :=
    ((memℓp_sum_Icc_shift hmem₁ k L).const_mul K).mono fun j ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle j
  refine ⟨memHomBesov_iff.2 ⟨f₂, hf₂, hmem₂⟩, ?_⟩
  set b : lp (fun _ : ℤ ↦ ℝ) q := ⟨fun m ↦ (2 : ℝ) ^ (s * m) * ‖f₁ m‖, hmem₁⟩
  set w : lp (fun _ : ℤ ↦ ℝ) q :=
    ⟨fun j ↦ ∑ m ∈ Finset.Icc (j - k - L) (j - k + L), b m, memℓp_sum_Icc_shift (lp.memℓp b) k L⟩
  rw [homBesovSeminorm_eq_lp_norm hf₁ hmem₁, homBesovSeminorm_eq_lp_norm hf₂ hmem₂]
  calc ‖(⟨fun j ↦ (2 : ℝ) ^ (s * j) * ‖f₂ j‖, hmem₂⟩ : lp (fun _ : ℤ ↦ ℝ) q)‖
      ≤ ‖K • w‖ := lp.norm_mono hq fun j ↦ by
        change ‖(2 : ℝ) ^ (s * j) * ‖f₂ j‖‖ ≤ ‖(K • w) j‖
        rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hK,
          Real.norm_of_nonneg (by positivity)]
        have hwj : ‖w j‖ =
            ∑ m ∈ Finset.Icc (j - k - L) (j - k + L), (2 : ℝ) ^ (s * m) * ‖f₁ m‖ := by
          change ‖∑ m ∈ Finset.Icc (j - k - L) (j - k + L), (2 : ℝ) ^ (s * m) * ‖f₁ m‖‖ = _
          exact Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
        rw [hwj]; exact hle j
    _ = K * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hK]
    _ ≤ K * ((2 * L + 1 : ℝ) * ‖b‖) := by gcongr; exact lp_norm_sum_Icc_shift_le k L fun _ ↦ rfl
    _ = K * (2 * L + 1) * ‖b‖ := by ring

private theorem exists_homLittlewoodPaleyBlock_eq_and_le (φ φ' : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
      (f : ℤ → Lp F p (volume : Measure E)), (∀ k : ℤ, homLittlewoodPaleyBlock F φ k u = f k) →
      ∃ f' : ℤ → Lp F p (volume : Measure E),
        (∀ j : ℤ, homLittlewoodPaleyBlock F φ' j u = f' j) ∧
        ∀ j : ℤ, (2 : ℝ) ^ (s * j) * ‖f' j‖ ≤
          K * ∑ k ∈ Finset.Icc (j - 0 - L) (j - 0 + L), (2 : ℝ) ^ (s * k) * ‖f k‖ := by
  obtain ⟨L, hL⟩ := exists_homLittlewoodPaleyBlock_eq_sum_Icc (F := F) φ φ'
  obtain ⟨C, hC, hC'⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ'
  refine ⟨C * 2 ^ (|s| * L), L, by positivity, fun {p} _ {u} f hf ↦ ?_⟩
  choose g hg hgC using fun j k ↦ hC' (p := p) j (f k)
  refine ⟨fun j ↦ ∑ k ∈ Finset.Icc (j - L) (j + L), g j k, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hL j u]; simp_rw [hf, hg]
    exact (map_sum (Lp.toTemperedDistributionCLM F volume p) _ _).symm
  · simp only [sub_zero]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    calc (2 : ℝ) ^ (s * j) * ‖g j k‖
        ≤ 2 ^ (|s| * L) * 2 ^ (s * k) * (C * ‖f k‖) := by
          gcongr
          · rw [Finset.mem_Icc] at hk
            refine Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two s
              (abs_sub_le_iff.2 ⟨?_, ?_⟩)
            all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)
          · exact hgC j k
      _ = _ := by ring

/-- **Independence of the bump function.** Homogeneous Besov membership does not depend on `φ`. -/
theorem MemHomBesov.of_bump {u : 𝓢'(E, F)} (hu : u.MemHomBesov φ s p q)
    (φ' : ContDiffBump (0 : E)) : u.MemHomBesov φ' s p q := by
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  obtain ⟨K, L, _, hKL⟩ := exists_homLittlewoodPaleyBlock_eq_and_le (F := F) φ φ' s
  obtain ⟨f', hf', hle⟩ := hKL f hf
  refine memHomBesov_iff.2 ⟨f', hf', ((memℓp_sum_Icc_shift hmem 0 L).const_mul K).mono fun j ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]; exact hle j

/-- **Quantitative equivalence under change of bump function.** -/
theorem exists_homBesovSeminorm_le_of_bump (φ φ' : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(E, F)},
      u.MemHomBesov φ s p q →
        u.MemHomBesov φ' s p q ∧ homBesovSeminorm φ' s p q u ≤ C * homBesovSeminorm φ s p q u := by
  obtain ⟨K, L, hK, hKL⟩ := exists_homLittlewoodPaleyBlock_eq_and_le (F := F) φ φ' s
  refine ⟨K * (2 * L + 1), by positivity, fun {p q} _ _ {u} hu ↦ ?_⟩
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  obtain ⟨f', hf', hle⟩ := hKL f hf
  exact memHomBesov_and_seminorm_le_of_window hK hf hf' hmem hle

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem bernstein_weight_le {s C a b : ℝ} {p₁ p₂ : ℝ≥0∞} {j : ℤ}
    (h : b ≤ C * 2 ^ (Module.finrank ℝ E * (p₁.toReal⁻¹ - p₂.toReal⁻¹) * j) * a) :
    (2 : ℝ) ^ ((s + Module.finrank ℝ E * (p₂.toReal⁻¹ - p₁.toReal⁻¹)) * j) * b ≤
      C * ((2 : ℝ) ^ (s * j) * a) := by
  have hexp : (2 : ℝ) ^ ((s + Module.finrank ℝ E * (p₂.toReal⁻¹ - p₁.toReal⁻¹)) * j) *
      2 ^ (Module.finrank ℝ E * (p₁.toReal⁻¹ - p₂.toReal⁻¹) * j) = 2 ^ (s * j) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  calc (2 : ℝ) ^ ((s + Module.finrank ℝ E * (p₂.toReal⁻¹ - p₁.toReal⁻¹)) * j) * b
      ≤ 2 ^ ((s + Module.finrank ℝ E * (p₂.toReal⁻¹ - p₁.toReal⁻¹)) * j) *
          (C * 2 ^ (Module.finrank ℝ E * (p₁.toReal⁻¹ - p₂.toReal⁻¹) * j) * a) := by gcongr
    _ = C * ((2 : ℝ) ^ ((s + Module.finrank ℝ E * (p₂.toReal⁻¹ - p₁.toReal⁻¹)) * j) *
          2 ^ (Module.finrank ℝ E * (p₁.toReal⁻¹ - p₂.toReal⁻¹) * j)) * a := by ring
    _ = C * ((2 : ℝ) ^ (s * j) * a) := by rw [hexp]; ring

/-- **Homogeneous Besov Bernstein embedding (membership):** for `1 ≤ p₁ ≤ p₂ ≤ ∞` and `q₁ ≤ q₂`,
`\dot{B}^s_{p₁,q₁} ⊆ \dot{B}^{s + n (1/p₂ - 1/p₁)}_{p₂,q₂}`. -/
theorem MemHomBesov.mono_exponent {u : 𝓢'(E, F)} {p₁ p₂ q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hu : u.MemHomBesov φ s p₁ q₁)
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    u.MemHomBesov φ (s + Module.finrank ℝ E * (p₂.toReal⁻¹ - p₁.toReal⁻¹)) p₂ q₂ := by
  obtain ⟨C, _, hB⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ hp
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  choose g hg hgf using fun j : ℤ ↦ hB j u (f j) (hf j)
  refine memHomBesov_iff.2 ⟨g, hg, ((hmem.of_exponent_ge hq).const_mul C).mono fun j ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact bernstein_weight_le (hgf j)

/-- **Homogeneous Besov Bernstein embedding (quantitative):** for `1 ≤ p₁ ≤ p₂ ≤ ∞`, there is
`C ≥ 0` independent of `s`, `q₁`, `q₂`, and `u`, bounding the embedding
`\dot{B}^s_{p₁,q₁} ↪ \dot{B}^{s + n (1/p₂ - 1/p₁)}_{p₂,q₂}`. -/
theorem exists_homBesovSeminorm_le_of_le (φ : ContDiffBump (0 : E)) {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ ≤ p₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)],
      q₁ ≤ q₂ → ∀ {u : 𝓢'(E, F)}, u.MemHomBesov φ s p₁ q₁ →
      u.MemHomBesov φ (s + Module.finrank ℝ E * (p₂.toReal⁻¹ - p₁.toReal⁻¹)) p₂ q₂ ∧
        homBesovSeminorm φ (s + Module.finrank ℝ E * (p₂.toReal⁻¹ - p₁.toReal⁻¹)) p₂ q₂ u ≤
          C * homBesovSeminorm φ s p₁ q₁ u := by
  obtain ⟨C, hC, hB⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ hp
  refine ⟨C, hC, fun {s q₁ q₂} _ _ hq {u} hu ↦ ⟨hu.mono_exponent hp hq, ?_⟩⟩
  have hq₁ : q₁ ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq₂ : q₂ ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  choose g hg hgf using fun j : ℤ ↦ hB j u (f j) (hf j)
  set s' : ℝ := s + Module.finrank ℝ E * (p₂.toReal⁻¹ - p₁.toReal⁻¹)
  have hmem₂ : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s' * j) * ‖g j‖) q₂ :=
    ((hmem.of_exponent_ge hq).const_mul C).mono fun j ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact bernstein_weight_le (hgf j)
  set b₁ : lp (fun _ : ℤ ↦ ℝ) q₁ := ⟨fun j ↦ (2 : ℝ) ^ (s * j) * ‖f j‖, hmem⟩
  set b₁' : lp (fun _ : ℤ ↦ ℝ) q₂ := ⟨b₁, (lp.memℓp b₁).of_exponent_ge hq⟩
  rw [homBesovSeminorm_eq_lp_norm hf hmem, homBesovSeminorm_eq_lp_norm hg hmem₂]
  calc ‖(⟨fun j ↦ (2 : ℝ) ^ (s' * j) * ‖g j‖, hmem₂⟩ : lp (fun _ : ℤ ↦ ℝ) q₂)‖
      ≤ ‖C • b₁'‖ := lp.norm_mono hq₂ fun j ↦ by
        change ‖(2 : ℝ) ^ (s' * j) * ‖g j‖‖ ≤ ‖(C • b₁') j‖
        rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC,
          Real.norm_of_nonneg (by positivity)]
        change (2 : ℝ) ^ (s' * j) * ‖g j‖ ≤ C * ‖(2 : ℝ) ^ (s * j) * ‖f j‖‖
        rw [Real.norm_of_nonneg (by positivity)]
        exact bernstein_weight_le (hgf j)
    _ = C * ‖b₁'‖ := by rw [norm_smul, Real.norm_of_nonneg hC]
    _ ≤ C * ‖b₁‖ := by gcongr; exact lp.norm_le_norm_of_exponent_le hq₁ hq fun _ ↦ rfl

end HomBesov

section HomBesovLp

variable [CompleteSpace F]

/-- **Lebesgue-to-homogeneous-Besov embedding `Lᵖ ↪ \dot{B}^0_{p,∞}`.** -/
theorem exists_memHomBesov_zero_top_of_lp (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp F p (volume : Measure E)),
      (f : 𝓢'(E, F)).MemHomBesov φ 0 p ∞ ∧
        homBesovSeminorm φ 0 p ∞ (f : 𝓢'(E, F)) ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  refine ⟨C, hC, fun {p} _ f ↦ ?_⟩
  choose g hg hgn using fun j : ℤ ↦ hLP j f
  have hmem : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ ((0 : ℝ) * j) * ‖g j‖) ∞ := by
    refine memℓp_infty ⟨C * ‖f‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    simp only [zero_mul, Real.rpow_zero, one_mul, Real.norm_of_nonneg (norm_nonneg _)]
    exact hgn j
  refine ⟨memHomBesov_iff.2 ⟨g, hg, hmem⟩, ?_⟩
  rw [homBesovSeminorm_eq_lp_norm hg hmem]
  refine lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg f)) fun j ↦ ?_
  change ‖(2 : ℝ) ^ ((0 : ℝ) * j) * ‖g j‖‖ ≤ C * ‖f‖
  simp only [zero_mul, Real.rpow_zero, one_mul, Real.norm_of_nonneg (norm_nonneg _)]
  exact hgn j

/-- **Quantitative Lebesgue-to-Besov embedding `Lᵖ ↪ \dot{B}^{n (1/r - 1/p)}_{r,∞}`.** -/
theorem exists_homBesovSeminorm_le_of_lp_le (φ : ContDiffBump (0 : E)) {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpr : p ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp F p (volume : Measure E),
      (f : 𝓢'(E, F)).MemHomBesov φ (Module.finrank ℝ E * (r.toReal⁻¹ - p.toReal⁻¹)) r ∞ ∧
        homBesovSeminorm φ (Module.finrank ℝ E * (r.toReal⁻¹ - p.toReal⁻¹)) r ∞
          (f : 𝓢'(E, F)) ≤ C * ‖f‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_memHomBesov_zero_top_of_lp (F := F) φ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_homBesovSeminorm_le_of_le (F := F) φ hpr
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, fun f ↦ ?_⟩
  obtain ⟨hmem₀, hle₀⟩ := h₁ f
  obtain ⟨hmem, hle⟩ := h₂ (s := 0) (q₁ := ∞) (q₂ := ∞) le_rfl hmem₀
  rw [zero_add] at hmem hle
  exact ⟨hmem, hle.trans ((mul_le_mul_of_nonneg_left hle₀ hC₂).trans_eq (mul_assoc C₂ C₁ ‖f‖).symm)⟩

/-- Any `MemLp f p volume` embeds into `\dot{B}^{n (1/r - 1/p)}_{r,∞}` for `1 ≤ p ≤ r ≤ ∞`. -/
theorem _root_.MeasureTheory.MemLp.memHomBesov_of_le (φ : ContDiffBump (0 : E)) {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] {f : E → F} (hf : MemLp f p (volume : Measure E))
    (hpr : p ≤ r) :
    ((hf.toLp f : Lp F p (volume : Measure E)) : 𝓢'(E, F)).MemHomBesov φ
      (Module.finrank ℝ E * (r.toReal⁻¹ - p.toReal⁻¹)) r ∞ :=
  ((exists_homBesovSeminorm_le_of_lp_le (F := F) φ hpr).choose_spec.2 (hf.toLp f)).1

end HomBesovLp

/-! ### Dilation compatibility with `Lᵖ`, Fourier multipliers, and homogeneous Besov scaling -/

section DilationScaling

/-- **Compatibility of `dilateCLM` with `Lᵖ` dilation:** for `f ∈ Lᵖ`, `dilateCLM F hlam f` is
the `Lᵖ` function `x ↦ f (lam • x)`, with norm `lam ^ (-(n / p)) * ‖f‖`. -/
theorem exists_dilateCLM_lp_eq [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {lam : ℝ}
    (hlam : 0 < lam) (f : Lp F p (volume : Measure E)) :
    ∃ g : Lp F p (volume : Measure E),
      dilateCLM F hlam (f : 𝓢'(E, F)) = g ∧
      (g : E → F) =ᵐ[volume] (fun x ↦ f (lam • x)) ∧
      ‖g‖ = lam ^ (-((Module.finrank ℝ E : ℝ) * p.toReal⁻¹)) * ‖f‖ := by
  set r : ℝ := lam⁻¹
  have hr : 0 < r := inv_pos.2 hlam
  set c : ℝ := lam ^ (-((Module.finrank ℝ E : ℝ) / p.toReal))
  set g : Lp F p (volume : Measure E) := c • Measure.dilateLp volume p r hr f
  have hgae : (g : E → F) =ᵐ[volume] fun x ↦ f (lam • x) := by
    filter_upwards [Lp.coeFn_smul c (Measure.dilateLp volume p r hr f),
      Measure.coeFn_dilateLp (μ := (volume : Measure E)) hr f] with x hx₁ hx₂
    rw [hx₁, Pi.smul_apply, hx₂, smul_smul, inv_inv]
    have hprod : c * lam⁻¹ ^ (-((Module.finrank ℝ E : ℝ) / p.toReal)) = 1 := by
      simp only [c]
      rw [Real.inv_rpow hlam.le, Real.rpow_neg hlam.le, inv_inv, inv_mul_cancel₀ (by positivity)]
    rw [hprod, one_smul]
  refine ⟨g, ?_, hgae, ?_⟩
  · ext ψ; symm
    have hcongr : ∫ x : E, ψ x • g x = ∫ x : E, ψ x • f (lam • x) :=
      integral_congr_ae (hgae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [dilateCLM_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, hcongr]
    have hsub : ∫ x : E, ψ x • f (lam • x) =
        ∫ x : E, ψ (lam⁻¹ • (lam • x)) • f (lam • x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [inv_smul_smul₀ hlam.ne'])
    rw [hsub, Measure.integral_comp_smul volume (fun y : E ↦ ψ (lam⁻¹ • y) • f y) lam,
      abs_inv, abs_of_pos (pow_pos hlam _), ← Complex.ofReal_inv, ← Complex.coe_smul]
    rfl
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
    simp only [c, div_eq_mul_inv]

/-- **Intertwining of `dilateCLM` and Fourier multipliers:**
`T_g (D_lam u) = D_lam (T_{g (lam • ·)} u)`. -/
theorem fourierMultiplierCLM_dilateCLM {g : E → ℂ} (hg : g.HasTemperateGrowth) {lam : ℝ}
    (hlam : 0 < lam) (u : 𝓢'(E, F)) :
    fourierMultiplierCLM F g (dilateCLM F hlam u) =
      dilateCLM F hlam (fourierMultiplierCLM F (fun ξ ↦ g (lam • ξ)) u) := by
  have hg_dil : (fun ξ : E ↦ g (lam • ξ)).HasTemperateGrowth :=
    hg.comp (ContinuousLinearMap.lsmul ℝ ℝ lam).hasTemperateGrowth
  set e_inv : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 lam⁻¹ (inv_ne_zero hlam.ne'))
  ext ψ
  rw [fourierMultiplierCLM_apply_apply, dilateCLM_apply, dilateCLM_apply,
    fourierMultiplierCLM_apply_apply]
  congr 2; ext x
  have hcoeff : (lam ^ Module.finrank ℝ E : ℝ) ≠ 0 := (pow_pos hlam _).ne'
  have hinv_eq (ξ : E) :
      (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e_inv ψ)) ξ =
        (lam ^ Module.finrank ℝ E : ℝ) • (𝓕⁻ ψ) (lam • ξ) := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
    change 𝓕⁻ (fun y ↦ ψ (lam⁻¹ • y)) ξ = _
    rw [TauCeti.fourierInv_comp_smul (ψ : E → ℂ) lam⁻¹ ξ, inv_pow, abs_inv,
      abs_of_pos (pow_pos hlam _), inv_inv, inv_inv]
  have hinner : (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ g (lam • ξ))
      (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e_inv ψ)) : E → ℂ) =
      fun ξ ↦ (lam ^ Module.finrank ℝ E : ℝ) •
        (SchwartzMap.smulLeftCLM ℂ g (𝓕⁻ ψ)) (lam • ξ) := by
    funext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hg_dil,
      SchwartzMap.smulLeftCLM_apply_apply hg, hinv_eq, smul_comm]
  change (𝓕 (SchwartzMap.smulLeftCLM ℂ g (𝓕⁻ ψ))) (lam⁻¹ • x) =
    (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ g (lam • ξ))
      (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e_inv ψ)))) x
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hinner]
  set G : E → ℂ := ⇑(SchwartzMap.smulLeftCLM ℂ g (𝓕⁻ ψ))
  have hpull : 𝓕 (fun ξ ↦ (lam ^ Module.finrank ℝ E : ℝ) • G (lam • ξ)) x =
      (lam ^ Module.finrank ℝ E : ℝ) • 𝓕 (fun ξ ↦ G (lam • ξ)) x := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ smul_comm _ _ _)
  rw [hpull, TauCeti.fourier_comp_smul, abs_of_pos (pow_pos hlam _), smul_smul,
    mul_inv_cancel₀ hcoeff, one_smul]

/-- **Dilation scaling of homogeneous Besov spaces:** there is `C > 0` (independent of `lam`, `u`)
with `‖D_lam u‖_{\dot{B}^s_{p,q}} ≤ C * lam ^ (s - n / p) * ‖u‖_{\dot{B}^s_{p,q}}`. -/
theorem exists_homBesovSeminorm_dilateCLM_le [CompleteSpace F] (φ : ContDiffBump (0 : E))
    (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ} (hlam : 0 < lam) {u : 𝓢'(E, F)},
      u.MemHomBesov φ s p q →
        (dilateCLM F hlam u).MemHomBesov φ s p q ∧
        homBesovSeminorm φ s p q (dilateCLM F hlam u) ≤
          C * lam ^ (s - (Module.finrank ℝ E : ℝ) * p.toReal⁻¹) *
            homBesovSeminorm φ s p q u := by
  obtain ⟨M, hM⟩ := φ.exists_littlewoodPaley_smul_eq_sum_Icc
  obtain ⟨C₀, hC₀, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  set K : ℝ := C₀ * 2 ^ (|s| * (M + 1))
  refine ⟨K * (2 * M + 1) + 1, by positivity, fun {lam} hlam {u} hu ↦ ?_⟩
  obtain ⟨k, hlo, hhi⟩ := exists_mem_Ioc_zpow hlam one_lt_two
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  choose fd hfd _ hfdn using fun m : ℤ ↦ exists_dilateCLM_lp_eq hlam (f m)
  choose g hg hgn using fun (j m : ℤ) ↦ hLP j (fd m)
  set f' : ℤ → Lp F p (volume : Measure E) :=
    fun j ↦ ∑ m ∈ Finset.Icc (j - k - M) (j - k + M), g j m
  have hf' : ∀ j : ℤ, homLittlewoodPaleyBlock F φ j (dilateCLM F hlam u) = f' j := fun j ↦ by
    have htg : (fun ξ : E ↦ (φ.littlewoodPaley j (lam • ξ) : ℂ)).HasTemperateGrowth :=
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j).comp
        (ContinuousLinearMap.lsmul ℝ ℝ lam).hasTemperateGrowth
    have hsym : (fun ξ : E ↦ (φ.littlewoodPaley j (lam • ξ) : ℂ)) =
        fun ξ : E ↦ ∑ m ∈ Finset.Icc (j - k - M) (j - k + M),
          ((φ.littlewoodPaley j (lam • ξ) * φ.littlewoodPaley m ξ : ℝ) : ℂ) := by
      funext ξ; rw [← Complex.ofReal_sum, ← hM hlo hhi j ξ]
    have htg_mul (m : ℤ) : Function.HasTemperateGrowth
        (fun ξ : E ↦ ((φ.littlewoodPaley j (lam • ξ) * φ.littlewoodPaley m ξ : ℝ) : ℂ)) := by
      have := φ.hasTemperateGrowth_ofReal_littlewoodPaley m
      simp only [Complex.ofReal_mul]; fun_prop
    rw [homLittlewoodPaleyBlock_apply,
      fourierMultiplierCLM_dilateCLM (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) hlam u,
      hsym, fourierMultiplierCLM_sum F fun m _ ↦ htg_mul m, sum_apply, map_sum,
      Lp.toTemperedDistribution_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul : fourierMultiplierCLM F
        (fun ξ : E ↦ ((φ.littlewoodPaley j (lam • ξ) * φ.littlewoodPaley m ξ : ℝ) : ℂ)) u =
        fourierMultiplierCLM F (fun ξ : E ↦ (φ.littlewoodPaley j (lam • ξ) : ℂ))
          (homLittlewoodPaleyBlock F φ m u) := by
      rw [homLittlewoodPaleyBlock_apply,
        fourierMultiplierCLM_fourierMultiplierCLM_apply
          (φ.hasTemperateGrowth_ofReal_littlewoodPaley m) htg]
      congr 2; funext ξ; simp [mul_comm]
    rw [hmul, ← fourierMultiplierCLM_dilateCLM (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
        hlam, ← homLittlewoodPaleyBlock_apply, hf m, hfd m, hg j m]
  have h2k : (2 : ℝ) ^ (s * k) ≤ 2 ^ |s| * lam ^ s := by
    rw [show (2 : ℝ) ^ (s * k) = ((2 : ℝ) ^ k) ^ s by
      rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, mul_comm]]
    rcases le_total 0 s with hs | hs
    · exact (Real.rpow_le_rpow (zpow_nonneg zero_le_two k) hlo.le hs).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow one_le_two (abs_nonneg s)))
    · have h2 : ((2 : ℝ) ^ k) ^ s = 2 ^ (-s) * ((2 : ℝ) ^ (k + 1)) ^ s := by
        rw [zpow_add_one₀ two_ne_zero, Real.mul_rpow (zpow_nonneg zero_le_two k) zero_le_two,
          mul_comm (((2 : ℝ) ^ k) ^ s), ← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel,
          Real.rpow_zero, one_mul]
      rw [h2, abs_of_nonpos hs]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlam hhi hs) (by positivity)
  set α : ℝ := lam ^ (s - (Module.finrank ℝ E : ℝ) * p.toReal⁻¹)
  have hle : ∀ j : ℤ, (2 : ℝ) ^ (s * j) * ‖f' j‖ ≤
      (K * α) * ∑ m ∈ Finset.Icc (j - k - M) (j - k + M), (2 : ℝ) ^ (s * m) * ‖f m‖ := fun j ↦ by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hjm : (2 : ℝ) ^ (s * ((j - k : ℤ) : ℝ)) ≤ 2 ^ (|s| * M) * 2 ^ (s * m) := by
      rw [Finset.mem_Icc] at hm
      refine Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two s (abs_sub_le_iff.2 ⟨?_, ?_⟩)
      all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)
    have hsplit : (2 : ℝ) ^ (s * j) = 2 ^ (s * k) * 2 ^ (s * ((j - k : ℤ) : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    have hlam_split : α = lam ^ s * lam ^ (-((Module.finrank ℝ E : ℝ) * p.toReal⁻¹)) := by
      simp only [α]; rw [← Real.rpow_add hlam, sub_eq_add_neg]
    have hK_split : K = C₀ * 2 ^ |s| * 2 ^ (|s| * M) := by
      simp only [K]; rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring
    calc (2 : ℝ) ^ (s * j) * ‖g j m‖
        ≤ (2 ^ (s * k) * 2 ^ (s * ((j - k : ℤ) : ℝ))) *
            (C₀ * (lam ^ (-((Module.finrank ℝ E : ℝ) * p.toReal⁻¹)) * ‖f m‖)) := by
          rw [hsplit]; gcongr; exact (hgn j m).trans_eq (by rw [hfdn m])
      _ ≤ (2 ^ |s| * lam ^ s * (2 ^ (|s| * M) * 2 ^ (s * m))) *
            (C₀ * (lam ^ (-((Module.finrank ℝ E : ℝ) * p.toReal⁻¹)) * ‖f m‖)) := by gcongr
      _ = K * α * (2 ^ (s * m) * ‖f m‖) := by rw [hlam_split, hK_split]; ring
  obtain ⟨hmem', hnorm'⟩ := memHomBesov_and_seminorm_le_of_window (by positivity) hf hf' hmem hle
  refine ⟨hmem', hnorm'.trans ?_⟩
  rw [show K * α * (2 * M + 1) * homBesovSeminorm φ s p q u =
      K * (2 * M + 1) * α * homBesovSeminorm φ s p q u by ring]
  gcongr
  · exact homBesovSeminorm_nonneg u
  · linarith

/-- **Critical Navier–Stokes scale invariance:** at `s = -1 + n / p`, `u ↦ lam • D_lam u` is
uniformly bounded in `\dot{B}^s_{p,q}` independently of `lam > 0`. -/
theorem exists_homBesovSeminorm_smul_dilateCLM_le_critical [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ} (hlam : 0 < lam) {u : 𝓢'(E, F)},
      u.MemHomBesov φ (-1 + (Module.finrank ℝ E : ℝ) * p.toReal⁻¹) p q →
        ((lam : ℂ) • dilateCLM F hlam u).MemHomBesov φ
          (-1 + (Module.finrank ℝ E : ℝ) * p.toReal⁻¹) p q ∧
        homBesovSeminorm φ (-1 + (Module.finrank ℝ E : ℝ) * p.toReal⁻¹) p q
            ((lam : ℂ) • dilateCLM F hlam u) ≤
          C * homBesovSeminorm φ (-1 + (Module.finrank ℝ E : ℝ) * p.toReal⁻¹) p q u := by
  obtain ⟨C, hC, hscale⟩ :=
    exists_homBesovSeminorm_dilateCLM_le (F := F) φ
      (-1 + (Module.finrank ℝ E : ℝ) * p.toReal⁻¹) p q
  refine ⟨C, hC, fun {lam} hlam {u} hu ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hscale hlam hu
  refine ⟨hmem.smul (lam : ℂ), ?_⟩
  rw [homBesovSeminorm_smul, Complex.norm_of_nonneg hlam.le]
  rw [show (-1 + (Module.finrank ℝ E : ℝ) * p.toReal⁻¹) -
      (Module.finrank ℝ E : ℝ) * p.toReal⁻¹ = -1 by ring, Real.rpow_neg_one] at hle
  calc lam * homBesovSeminorm φ (-1 + (Module.finrank ℝ E : ℝ) * p.toReal⁻¹) p q
        (dilateCLM F hlam u)
      ≤ lam * (C * lam⁻¹ *
          homBesovSeminorm φ (-1 + (Module.finrank ℝ E : ℝ) * p.toReal⁻¹) p q u) :=
        mul_le_mul_of_nonneg_left hle hlam.le
    _ = C * homBesovSeminorm φ (-1 + (Module.finrank ℝ E : ℝ) * p.toReal⁻¹) p q u := by
        field_simp [hlam.ne']

end DilationScaling

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable [CompleteSpace F]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_ne_zero_littlewoodPaley_zero [Nontrivial E] (φ : ContDiffBump (0 : E)) :
    ∃ ξ₀ : E, ξ₀ ≠ 0 ∧ φ.littlewoodPaley 0 ξ₀ ≠ 0 := by
  obtain ⟨η, hη⟩ := exists_ne (0 : E)
  have hsum := φ.hasSum_littlewoodPaley hη
  have hex : ∃ j : ℤ, φ.littlewoodPaley j η ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero (hsum.unique (by simpa only [h] using hasSum_zero))
  obtain ⟨j, hj⟩ := hex
  refine ⟨((2 : ℝ) ^ j)⁻¹ • η, smul_ne_zero (inv_ne_zero (zpow_ne_zero j two_ne_zero)) hη, ?_⟩
  rwa [← φ.littlewoodPaley_apply_eq_zero_apply j η]

omit [CompleteSpace F] in
private theorem norm_toLp_pos_of_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {h : 𝓢(E, F)} (hh : h ≠ 0) :
    0 < ‖h.toLp p volume‖ := by
  refine norm_pos_iff.2 fun h0 ↦ hh ?_
  have he : eLpNorm (h : E → F) p volume = 0 := by
    have hnorm : (eLpNorm (h : E → F) p volume).toReal = 0 := by
      rw [← eLpNorm_congr_ae (h.coeFn_toLp p volume), ← Lp.norm_def, h0, norm_zero]
    exact ((ENNReal.toReal_eq_zero_iff _).1 hnorm).resolve_right (h.eLpNorm_lt_top p volume).ne
  have hae : (h : E → F) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne').1 he
  ext x; exact congrFun ((h.continuous.ae_eq_iff_eq volume continuous_zero).1 hae) x

/-- **Positive non-vacuity witness:** when `E` and `F` are nontrivial, there exists
`u ∈ \dot{B}^s_{p,q}` with `0 < homBesovSeminorm φ s p q u`. -/
theorem exists_memHomBesov_and_homBesovSeminorm_pos [Nontrivial E] [Nontrivial F]
    (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ∃ u : 𝓢'(E, F), u.MemHomBesov φ s p q ∧ 0 < homBesovSeminorm φ s p q u := by
  obtain ⟨ξ₀, hξ₀, hψ₀⟩ := exists_ne_zero_littlewoodPaley_zero φ
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  have hξ₀_pos : 0 < ‖ξ₀‖ := norm_pos_iff.2 hξ₀
  let χ : ContDiffBump ξ₀ := ⟨‖ξ₀‖ / 4, ‖ξ₀‖ / 2, by positivity, by linarith⟩
  have hχ_supp : HasCompactSupport (fun ξ : E ↦ (χ ξ : ℂ) • v₀) :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).smul_right
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E ↦ (χ ξ : ℂ) • v₀) :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).smul contDiff_const
  set g : 𝓢(E, F) := hχ_supp.toSchwartzMap hχ_cd
  set f : 𝓢(E, F) := 𝓕⁻ g
  set M : ℤ → 𝓢(E, F) := fun j ↦
    SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) f
  have hblock (j : ℤ) :
      homLittlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = ((M j).toLp p volume : 𝓢'(E, F)) := by
    rw [homLittlewoodPaleyBlock_apply,
      fourierMultiplierCLM_toTemperedDistributionCLM_eq
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) f, Lp.toTemperedDistribution_toLp_eq]
  obtain ⟨a, ha, -⟩ := exists_mem_Ioc_zpow (div_pos (half_pos hξ₀_pos) φ.rOut_pos) one_lt_two
  obtain ⟨b, -, hb⟩ :=
    exists_mem_Ioc_zpow (div_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) hξ₀_pos) φ.rIn_pos)
      one_lt_two
  have ha' : (2 : ℝ) ^ a * φ.rOut ≤ ‖ξ₀‖ / 2 := ((lt_div_iff₀ φ.rOut_pos).1 ha).le
  have hb' : 3 / 2 * ‖ξ₀‖ ≤ (2 : ℝ) ^ (b + 1) * φ.rIn := (div_le_iff₀ φ.rIn_pos).1 hb
  have hM_zero : ∀ j ∉ Finset.Icc a (b + 2), M j = 0 := fun j hj ↦ by
    have hsm : SchwartzMap.smulLeftCLM F (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (𝓕 f) = 0 := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
        zero_apply, FourierTransform.fourier_fourierInv_eq]
      change (φ.littlewoodPaley j ξ : ℂ) • ((χ ξ : ℂ) • v₀) = 0
      by_cases hball : dist ξ ξ₀ < ‖ξ₀‖ / 2
      · have hlo : ‖ξ₀‖ / 2 ≤ ‖ξ‖ := by
          have := norm_sub_norm_le ξ₀ ξ; rw [← dist_eq_norm, dist_comm] at this; linarith
        have hhi : ‖ξ‖ ≤ 3 / 2 * ‖ξ₀‖ := by
          have := norm_sub_norm_le ξ ξ₀; rw [← dist_eq_norm] at this; linarith
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
        rcases hj with hja | hjb
        · have hle : (2 : ℝ) ^ j * φ.rOut ≤ ‖ξ‖ :=
            (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hja.le) φ.rOut_pos.le).trans
              (ha'.trans hlo)
          rw [φ.littlewoodPaley_eq_zero_of_le_norm hle, Complex.ofReal_zero, zero_smul]
        · have hle : ‖ξ‖ ≤ (2 : ℝ) ^ (j - 1) * φ.rIn :=
            hhi.trans (hb'.trans (mul_le_mul_of_nonneg_right
              (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le))
          rw [φ.littlewoodPaley_eq_zero_of_norm_le hle, Complex.ofReal_zero, zero_smul]
      · rw [χ.zero_of_le_dist (not_lt.1 hball), Complex.ofReal_zero, zero_smul, smul_zero]
    simp only [M, SchwartzMap.fourierMultiplierCLM_apply, hsm, FourierTransform.fourierInv_zero]
  have hmem : (f : 𝓢'(E, F)).MemHomBesov φ s p q := by
    refine memHomBesov_iff.2 ⟨fun j ↦ (M j).toLp p volume, hblock, ?_⟩
    have hfin : (Function.support (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖(M j).toLp p volume‖)).Finite :=
      (Finset.Icc a (b + 2)).finite_toSet.subset fun j hj ↦ by
        by_contra hnot; apply hj; dsimp only
        rw [hM_zero j hnot, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_zero, norm_zero, mul_zero]
    exact (memℓp_zero hfin).of_exponent_ge bot_le
  refine ⟨(f : 𝓢'(E, F)), hmem, ?_⟩
  have hM0_ne : M 0 ≠ 0 := by
    intro h0
    have hf0 : 𝓕 (M 0) = 0 := by rw [h0, FourierTransform.fourier_zero]
    have hval := congrArg (fun h : 𝓢(E, F) ↦ h ξ₀) hf0
    simp only [M, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley 0),
      zero_apply] at hval
    have hg0 : (𝓕 f) ξ₀ = v₀ := by
      rw [show 𝓕 f = g from FourierTransform.fourier_fourierInv_eq g]
      change (χ ξ₀ : ℂ) • v₀ = v₀
      rw [χ.one_of_mem_closedBall (mem_closedBall_self (by positivity)), Complex.ofReal_one,
        one_smul]
    rw [hg0] at hval
    exact (smul_ne_zero (Complex.ofReal_ne_zero.2 hψ₀) hv₀) hval
  have hle := rpow_mul_norm_block_le_homBesovSeminorm hmem (hblock 0)
  simp only [Int.cast_zero, mul_zero, Real.rpow_zero, one_mul] at hle
  exact (norm_toLp_pos_of_ne_zero hM0_ne).trans_le hle

/-- **Sharpness witness (nonzero constant has zero seminorm):** when `F` is nontrivial, there is a
nonzero constant distribution in `\dot{B}^s_{p,q}` with vanishing seminorm. -/
theorem exists_ne_zero_and_memHomBesov_and_homBesovSeminorm_eq_zero [Nontrivial F]
    (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ∃ u : 𝓢'(E, F), u ≠ 0 ∧ u.MemHomBesov φ s p q ∧ homBesovSeminorm φ s p q u = 0 := by
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  set f : Lp F ∞ (volume : Measure E) := (memLp_top_const c).toLp (fun _ : E ↦ c)
  refine ⟨(f : 𝓢'(E, F)), ?_, ?_, ?_⟩
  · intro h0
    have hf0 : f = 0 := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistribution_zero] using h0
    have hf_ae : (f : E → F) =ᵐ[volume] (0 : E → F) := by
      rw [hf0]; exact Lp.coeFn_zero F ∞ volume
    have hae : (fun _ : E ↦ c) =ᵐ[volume] (0 : E → F) :=
      ((memLp_top_const c).coeFn_toLp.symm).trans hf_ae
    exact hc (congrFun ((continuous_const.ae_eq_iff_eq volume continuous_zero).1 hae) 0)
  · exact ⟨0, fun j ↦ by simp [f, homLittlewoodPaleyBlock_const_eq_zero]⟩
  · rw [homBesovSeminorm_eq_norm_of_forall (v := 0) fun j ↦ by
        simp [f, homLittlewoodPaleyBlock_const_eq_zero], norm_zero]

/-- **Non-tautology witness (Dirac delta fails `\dot{B}^0_{∞,∞}`):** when `E` and `F` are
nontrivial, a vector-valued Dirac delta at `0` does not lie in `\dot{B}^0_{∞,∞}`. -/
theorem exists_not_memHomBesov_zero_top_top [Nontrivial E] [Nontrivial F]
    (φ : ContDiffBump (0 : E)) :
    ∃ u : 𝓢'(E, F), ¬ u.MemHomBesov φ 0 ∞ ∞ := by
  obtain ⟨ξ₀, -, hψ₀⟩ := exists_ne_zero_littlewoodPaley_zero φ
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  set δ : 𝓢'(E, F) :=
    ContinuousLinearMap.toSpanSingleton ℂ c ∘L TemperedDistribution.delta (0 : E)
  refine ⟨δ, fun hmem ↦ ?_⟩
  obtain ⟨f, hf, hℓ⟩ := memHomBesov_iff.1 hmem
  obtain ⟨B, hB⟩ := memℓp_infty_iff.1 hℓ
  have hσ (j : ℤ) : HasCompactSupport (fun ξ : E ↦ (φ.littlewoodPaley j ξ : ℂ)) :=
    (φ.hasCompactSupport_littlewoodPaley_homogeneous_besov j).comp_left Complex.ofReal_zero
  set σ : ℤ → 𝓢(E, ℂ) := fun j ↦
    (hσ j).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (φ.contDiff_littlewoodPaley j))
  have hσ_coe (j : ℤ) : (σ j : E → ℂ) = fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hblock (j : ℤ) :
      homLittlewoodPaleyBlock F φ j δ =
        (((𝓕⁻ (σ j)).postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ c)).toLp ∞ volume :
          𝓢'(E, F)) := by
    rw [Lp.toTemperedDistribution_toLp_eq]; ext ψ
    rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_apply_apply]
    change (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (𝓕⁻ ψ)) 0) • c =
      ∫ x : E, ψ x • (((𝓕⁻ (σ j)) x) • c)
    have hlhs : 𝓕 (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (𝓕⁻ ψ)) 0 =
        ∫ ξ : E, (σ j) ξ * (𝓕⁻ ψ) ξ := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
        SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
        hσ_coe j, smul_eq_mul]
    have hrhs : ∫ x : E, ψ x • ((𝓕⁻ (σ j)) x • c) = (∫ x : E, ψ x * (𝓕⁻ (σ j)) x) • c := by
      rw [← integral_smul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [smul_smul])
    have hflip : ∫ ξ : E, (σ j) ξ * (𝓕⁻ ψ) ξ = ∫ x : E, ψ x * (𝓕⁻ (σ j)) x := by
      simpa only [smul_eq_mul, mul_comm ((𝓕⁻ ψ) _)] using
        SchwartzMap.integral_fourierInv_smul_eq ψ (σ j)
    rw [hlhs, hrhs, hflip]
  set K₀ : 𝓢(E, F) := (𝓕⁻ (σ 0)).postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ c)
  have hK₀_ne : K₀ ≠ 0 := by
    intro h0
    have hσ0 : 𝓕⁻ (σ 0) = 0 := by
      ext x
      have hx : ((𝓕⁻ (σ 0)) x) • c = 0 := congrArg (fun h : 𝓢(E, F) ↦ h x) h0
      exact (smul_eq_zero.1 hx).resolve_right hc
    have hσ0' : σ 0 = 0 := by
      have h := congrArg (𝓕 : 𝓢(E, ℂ) → 𝓢(E, ℂ)) hσ0
      rwa [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_zero] at h
    have hval := congrArg (fun h : 𝓢(E, ℂ) ↦ h ξ₀) hσ0'
    rw [hσ_coe 0] at hval; exact hψ₀ (Complex.ofReal_eq_zero.1 hval)
  have hM_pos : 0 < ‖K₀.toLp ∞ volume‖ := norm_toLp_pos_of_ne_zero hK₀_ne
  have hfnorm (n : ℕ) :
      ‖f (n : ℤ)‖ = ((2 : ℝ) ^ Module.finrank ℝ E) ^ n * ‖K₀.toLp ∞ volume‖ := by
    set Kn : 𝓢(E, F) := (𝓕⁻ (σ (n : ℤ))).postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ c)
    have hfeq : f (n : ℤ) = Kn.toLp ∞ volume :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, ← hf (n : ℤ)]
          using hblock (n : ℤ)
    rw [hfeq, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (Kn.coeFn_toLp ∞ volume), eLpNorm_congr_ae (K₀.coeFn_toLp ∞ volume)]
    have hscale : (Kn : E → F) =
        (((2 : ℝ) ^ n) ^ Module.finrank ℝ E : ℝ) •
          fun x : E ↦ K₀ ((((2 : ℝ) ^ n)⁻¹)⁻¹ • x) := by
      funext x
      simp only [Kn, K₀, SchwartzMap.postcompCLM_apply, ContinuousLinearMap.toSpanSingleton_apply,
        Pi.smul_apply, inv_inv]
      rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, hσ_coe (n : ℤ), hσ_coe 0]
      simp_rw [φ.littlewoodPaley_apply_eq_zero_apply (n : ℤ)]
      rw [TauCeti.fourierInv_comp_smul (fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ))
        (((2 : ℝ) ^ (n : ℤ))⁻¹) x, zpow_natCast, inv_pow, abs_inv,
        abs_of_pos (pow_pos (pow_pos two_pos n) _), inv_inv, inv_inv, smul_assoc]
    rw [hscale, eLpNorm_const_smul,
      Measure.eLpNorm_comp_inv_smul volume (K₀ : E → F) (inv_ne_zero (pow_ne_zero n two_ne_zero)),
      ENNReal.toReal_top, div_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm n, pow_mul]
  have hgt : (1 : ℝ) < (2 : ℝ) ^ Module.finrank ℝ E :=
    one_lt_pow₀ one_lt_two (Module.finrank_pos (R := ℝ) (M := E)).ne'
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / ‖K₀.toLp ∞ volume‖) hgt
  have hBn : B < ((2 : ℝ) ^ Module.finrank ℝ E) ^ n * ‖K₀.toLp ∞ volume‖ :=
    (div_lt_iff₀ hM_pos).1 hn
  have hle : ‖(2 : ℝ) ^ ((0 : ℝ) * (n : ℤ)) * ‖f (n : ℤ)‖‖ ≤ B := hB ⟨(n : ℤ), rfl⟩
  simp only [zero_mul, Real.rpow_zero, one_mul, hfnorm n] at hle
  rw [Real.norm_of_nonneg (by positivity)] at hle
  linarith

end Witnesses

end TemperedDistribution
