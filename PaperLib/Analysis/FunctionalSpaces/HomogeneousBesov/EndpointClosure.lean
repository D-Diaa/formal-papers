/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Realization

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Endpoint Closures `\dot{\mathcal{B}}^{-1}_{∞,∞}` and `\dot{\mathbb{B}}^{-1}_{∞,∞}`

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure and let `F`
be a complex Banach space. Building on the realization-at-infinity theory of
`PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Realization`, this module develops the
endpoint closures of `C_c^∞(E; F)` and `L^∞(E; F) ∩ \dot{B}^{-1}_{∞,∞}(E; F)` inside the critical
Navier–Stokes endpoint space `\dot{B}^{-1}_{∞,∞}(E; F) ∩ \mathcal{S}'_h`:

1. **Schwartz block decay, pairing bound, and `∇ L^∞ ↪ \dot{B}^{-1}_{∞,∞}`**: using the reverse
   Bernstein inequality on dyadic annuli, we show that homogeneous Littlewood–Paley blocks of a
   Schwartz test function decay in `L¹` faster than any power of `2^{-j}`, deduce the continuous
   pairing bound `‖u ψ‖ ≤ C(ψ) ‖u‖_{\dot{B}^{-1}_{∞,∞}}` on `\dot{B}^{-1}_{∞,∞} ∩ \mathcal{S}'_h`,
   and prove `‖∂ₘ f‖_{\dot{B}^{-1}_{∞,∞}} ≤ C ‖m‖ ‖f‖_∞` for every `f ∈ L^∞`.
2. **Endpoint closures `\dot{\mathcal{B}}^{-1}_{∞,∞}` and `\dot{\mathbb{B}}^{-1}_{∞,∞}`**:
   `MemHomBesovSmoothClosure φ u` (`\dot{\mathcal{B}}^{-1}_{∞,∞}`) and
   `MemHomBesovLinftyClosure φ u` (`\dot{\mathbb{B}}^{-1}_{∞,∞}`), with inclusion
   `\dot{\mathcal{B}}^{-1}_{∞,∞} ⊆ \dot{\mathbb{B}}^{-1}_{∞,∞}` and the high-frequency decay
   characterization `u ∈ \dot{\mathbb{B}}^{-1}_{∞,∞} ↔ 2^{-j} ‖\dot{Δ}ⱼ u‖_∞ → 0` as `j → +∞`.
3. **Canonical critical embeddings**:
   * `\dot{B}^{-1}_{∞,q} ∩ \mathcal{S}'_h ⊆ \dot{\mathbb{B}}^{-1}_{∞,∞}` for `1 ≤ q < ∞`,
   * `\dot{B}^{-1 + n/p}_{p,q} ∩ \mathcal{S}'_h ⊆ \dot{\mathcal{B}}^{-1}_{∞,∞}` for
     `1 ≤ p < ∞`, `1 ≤ q < ∞` (in particular `n < p < ∞`),
   * `Lⁿ ⊆ \dot{\mathcal{B}}^{-1}_{∞,∞}` whenever `n = dim E ≥ 1`.
4. **Distributional scaling vanishing**: for every `u ∈ \dot{\mathbb{B}}^{-1}_{∞,∞}` and every
   `ψ : 𝓢(E, ℂ)`, `lam • dilateCLM F hlam u ψ → 0` as `lam → 0⁺`, yielding almost-everywhere
   vanishing of any locally integrable blow-up limit at `t = 0`.
5. **Non-vacuity and sharpness witnesses**: nonzero compactly supported smooth bumps lie in
   `\dot{\mathcal{B}}^{-1}_{∞,∞}`, while nonzero constants lie in `\dot{B}^{-1}_{∞,∞}` yet fail
   `\dot{\mathbb{B}}^{-1}_{∞,∞}`.

## Main declarations

* `TemperedDistribution.exists_homLittlewoodPaleyBlock_schwartz_norm_le`,
  `TemperedDistribution.exists_norm_apply_le_homBesovSeminorm_neg_one`,
  `TemperedDistribution.exists_homBesovSeminorm_lineDerivOp_le_of_lp_top`.
* `TemperedDistribution.MemHomBesovSmoothClosure`,
  `TemperedDistribution.memHomBesovSmoothClosure_def`,
  `TemperedDistribution.memHomBesovSmoothClosure_iff`,
  `TemperedDistribution.MemHomBesovLinftyClosure`,
  `TemperedDistribution.memHomBesovLinftyClosure_def`,
  `TemperedDistribution.MemHomBesovSmoothClosure.memHomBesovLinftyClosure`,
  `TemperedDistribution.memHomBesovLinftyClosure_iff_tendsto_atTop`.
* `TemperedDistribution.MemHomBesovLinftyClosure.of_memHomBesov_top_of_ne_top`,
  `TemperedDistribution.MemHomBesovSmoothClosure.of_memHomBesov_critical`,
  `TemperedDistribution.MemHomBesovSmoothClosure.of_memLp_finrank`.
* `TemperedDistribution.tendsto_smul_dilateCLM_of_memHomBesovLinftyClosure`,
  `TemperedDistribution.tendsto_smul_dilateCLM_of_memHomBesovSmoothClosure`,
  `TemperedDistribution.tendsto_smul_dilateCLM_comp_of_memHomBesovLinftyClosure`,
  `TemperedDistribution.ae_eq_zero_of_tendsto_integral_sub_dilate_of_memHomBesovLinftyClosure`.
* `TemperedDistribution.exists_ne_zero_memHomBesovSmoothClosure`,
  `TemperedDistribution.not_memHomBesovLinftyClosure_const`,
  `TemperedDistribution.exists_memHomBesov_and_not_memHomBesovLinftyClosure`.
-/

@[expose] public section

noncomputable section

open Metric Set MeasureTheory Filter Topology FourierTransform
open scoped ENNReal SchwartzMap LineDeriv Real

namespace TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### Private derivative, symbol, and `L^∞` helpers -/

private theorem lineDerivOp_homLittlewoodPaleyBlock (φ : ContDiffBump (0 : E)) (j : ℤ) (m : E)
    (u : 𝓢'(E, F)) :
    ∂_{m} (homLittlewoodPaleyBlock F φ j u) = homLittlewoodPaleyBlock F φ j (∂_{m} u) := by
  have hinner : (fun ξ : E ↦ (inner ℝ ξ m : ℂ)).HasTemperateGrowth := by fun_prop
  rw [lineDeriv_eq_fourierMultiplierCLM, lineDeriv_eq_fourierMultiplierCLM, map_smul,
    homLittlewoodPaleyBlock_fourierMultiplierCLM_comm φ hinner]

private theorem iteratedLineDerivOp_homLittlewoodPaleyBlock (φ : ContDiffBump (0 : E)) (j : ℤ)
    {k : ℕ} (v : Fin k → E) (u : 𝓢'(E, F)) :
    ∂^{v} (homLittlewoodPaleyBlock F φ j u) = homLittlewoodPaleyBlock F φ j (∂^{v} u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      ih, lineDerivOp_homLittlewoodPaleyBlock]

private theorem iteratedLineDerivOp_toTemperedDistributionCLM_eq
    (f : 𝓢(E, F)) {k : ℕ} (v : Fin k → E) :
    ∂^{v} (f : 𝓢'(E, F)) = ((∂^{v} f : 𝓢(E, F)) : 𝓢'(E, F)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      ih, lineDerivOp_toTemperedDistributionCLM_eq]

private theorem norm_toTemperedDistribution_top_apply_le' [CompleteSpace F]
    (g : Lp F ∞ (volume : Measure E)) (ψ : 𝓢(E, ℂ)) :
    ‖(g : 𝓢'(E, F)) ψ‖ ≤ (∫ x : E, ‖ψ x‖) * ‖g‖ := by
  rw [Lp.toTemperedDistribution_apply]
  have hnorm_ae : ∀ᵐ x : E ∂volume, ‖ψ x • g x‖ ≤ ‖ψ x‖ * ‖g‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := (g : E → F)) (μ := volume)] with x hx
    rw [norm_smul]
    have hgx : ‖g x‖ ≤ ‖g‖ := by
      have h1 : ‖g x‖ₑ ≤ eLpNorm (g : E → F) ∞ volume := hx.trans eLpNormEssSup_le_eLpNorm_top
      rw [Lp.norm_def, ← toReal_eNorm]
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top g).ne h1
    exact mul_le_mul_of_nonneg_left hgx (norm_nonneg _)
  calc ‖∫ x : E, ψ x • g x‖ ≤ ∫ x : E, ‖ψ x • g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : E, ‖ψ x‖ * ‖g‖ :=
        integral_mono_ae ((ψ.integrable.smul_of_top_left (Lp.memLp g)).norm)
          (ψ.integrable.norm.mul_const ‖g‖) hnorm_ae
    _ = (∫ x : E, ‖ψ x‖) * ‖g‖ := integral_mul_const _ _

private theorem norm_toLp_one_schwartz (ψ : 𝓢(E, ℂ)) :
    ‖ψ.toLp 1 (volume : Measure E)‖ = ∫ x : E, ‖ψ x‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (ψ.coeFn_toLp 1 volume),
    eLpNorm_one_eq_lintegral_eNorm ψ.continuous.aestronglyMeasurable,
    integral_norm_eq_lintegral_eNorm ψ.continuous.aestronglyMeasurable]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem littlewoodPaley_neg (φ : ContDiffBump (0 : E)) (j : ℤ) (ξ : E) :
    φ.littlewoodPaley j (-ξ) = φ.littlewoodPaley j ξ := by
  simp only [ContDiffBump.littlewoodPaley_apply, smul_neg, φ.neg]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_lowFreq' (φ : ContDiffBump (0 : E)) (j : ℤ) :
    (fun ξ : E ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
  (((φ.hasCompactSupport.comp_smul
    (inv_ne_zero (zpow_ne_zero j (two_ne_zero (α := ℝ))))).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _)))).hasTemperateGrowth

private theorem isVanishingOn_fourier_homLittlewoodPaleyBlock_annulus
    (φ : ContDiffBump (0 : E)) (j : ℤ) (u : 𝓢'(E, F)) :
    Distribution.IsVanishingOn (𝓕 (homLittlewoodPaleyBlock F φ j u) : 𝓢'(E, F))
      (ball 0 ((2 : ℝ) ^ (j - 1) * φ.rIn) ∪ (closedBall 0 ((2 : ℝ) ^ j * φ.rOut))ᶜ) := by
  rw [homLittlewoodPaleyBlock_apply]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  rcases hξ with h1 | h2
  · rw [φ.littlewoodPaley_eq_zero_of_norm_le (mem_ball_zero_iff.1 h1).le, Complex.ofReal_zero]
  · rw [φ.littlewoodPaley_eq_zero_of_le_norm
      (not_le.1 (mt mem_closedBall_zero_iff.2 h2)).le, Complex.ofReal_zero]

private theorem toTemperedDistribution_toLp_eq_of_ae_eq [CompleteSpace F]
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] {g₁ g₂ : E → F}
    (h₁ : MemLp g₁ p₁ (volume : Measure E)) (h₂ : MemLp g₂ p₂ (volume : Measure E))
    (heq : g₁ =ᵐ[volume] g₂) :
    ((h₁.toLp g₁ : Lp F p₁ (volume : Measure E)) : 𝓢'(E, F)) =
      ((h₂.toLp g₂ : Lp F p₂ (volume : Measure E)) : 𝓢'(E, F)) := by
  ext ψ
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp, heq] with x hx₁ hx₂ h12
  rw [hx₁, hx₂, h12]

private theorem homBesovSeminorm_sum_le [CompleteSpace F] {ι : Type*} (φ : ContDiffBump (0 : E))
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (S : Finset ι) (u : ι → 𝓢'(E, F))
    (hmem : ∀ i ∈ S, (u i).MemHomBesov φ s p q) :
    (∑ i ∈ S, u i).MemHomBesov φ s p q ∧
      homBesovSeminorm φ s p q (∑ i ∈ S, u i) ≤ ∑ i ∈ S, homBesovSeminorm φ s p q (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, homBesovSeminorm_zero, le_rfl, and_true]
    exact MemHomBesov.zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_mem := hmem a (Finset.mem_insert_self a S)
    have hS := ih fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi)
    exact ⟨ha_mem.add hS.1, (homBesovSeminorm_add_le ha_mem hS.1).trans (add_le_add le_rfl hS.2)⟩

/-! ### Schwartz block decay, pairing bound, and `∇ L^∞ ↪ \dot{B}^{-1}_{∞,∞}` -/

section PairingAndDeriv

variable [CompleteSpace F]

/-- **Rapid `L¹` decay of homogeneous Littlewood–Paley blocks of Schwartz functions:**
for every `k : ℕ`, there is `C ≥ 0` (independent of `ψ` and `j`) such that the `L¹` norm of
`SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) ψ` is bounded by
`C * 2 ^ (-k * j) * ∑ i, ∫ x, ‖∂^{b ∘ i} ψ x‖`. -/
theorem exists_homLittlewoodPaleyBlock_schwartz_norm_le (φ : ContDiffBump (0 : E)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : 𝓢(E, ℂ)) (j : ℤ),
      ∫ x : E, ‖SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) ψ x‖ ≤
        C * (2 : ℝ) ^ (-(k : ℝ) * j) *
          ∑ i : Fin k → Fin (Module.finrank ℝ E),
            ∫ x : E, ‖(∂^{⇑(stdOrthonormalBasis ℝ E) ∘ i} ψ : 𝓢(E, ℂ)) x‖ := by
  let b := stdOrthonormalBasis ℝ E
  set B : ℝ := 2 * φ.rOut / φ.rIn
  obtain ⟨C₁, hC₁, hRB⟩ :=
    b.exists_norm_le_div_pow_mul_sum_norm_of_iteratedLineDerivOp_eq (F := ℂ) B
  obtain ⟨C₀, hC₀, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := ℂ) φ
  have hC_nn : 0 ≤ (2 * C₁ / φ.rIn) ^ k * C₀ :=
    mul_nonneg (pow_nonneg (div_nonneg (mul_nonneg zero_le_two hC₁) φ.rIn_pos.le) k) hC₀
  refine ⟨(2 * C₁ / φ.rIn) ^ k * C₀, hC_nn, fun ψ j ↦ ?_⟩
  set ψj : 𝓢(E, ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) ψ
  set fj : Lp ℂ 1 (volume : Measure E) := ψj.toLp 1 volume
  have hfj_eq : (fj : 𝓢'(E, ℂ)) = homLittlewoodPaleyBlock ℂ φ j (ψ : 𝓢'(E, ℂ)) := by
    rw [Lp.toTemperedDistribution_toLp_eq, homLittlewoodPaleyBlock_apply,
      fourierMultiplierCLM_toTemperedDistributionCLM_eq
        (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)]
  set R : ℝ := (2 : ℝ) ^ (j - 1) * φ.rIn
  have hR : 0 < R := mul_pos (zpow_pos two_pos _) φ.rIn_pos
  have hBR : B * R = (2 : ℝ) ^ j * φ.rOut := by
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ j := by
      rw [← zpow_one_add₀ two_ne_zero]; congr 1; omega
    calc B * R = (2 * φ.rOut / φ.rIn) * ((2 : ℝ) ^ (j - 1) * φ.rIn) := rfl
      _ = (2 * (2 : ℝ) ^ (j - 1)) * φ.rOut := by field_simp [φ.rIn_pos.ne']
      _ = (2 : ℝ) ^ j * φ.rOut := by rw [h2]
  have hvan : Distribution.IsVanishingOn (𝓕 (fj : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
      (ball 0 R ∪ (closedBall 0 (B * R))ᶜ) := by
    rw [hfj_eq, hBR]
    exact isVanishingOn_fourier_homLittlewoodPaleyBlock_annulus (F := ℂ) φ j _
  choose g hg hgn using fun i : Fin k → Fin (Module.finrank ℝ E) ↦
    hLP (p := 1) j ((∂^{⇑b ∘ i} ψ : 𝓢(E, ℂ)).toLp 1 volume)
  have hderiv (i : Fin k → Fin (Module.finrank ℝ E)) :
      ∂^{⇑b ∘ i} (fj : 𝓢'(E, ℂ)) = g i := by
    rw [hfj_eq, iteratedLineDerivOp_homLittlewoodPaleyBlock,
      iteratedLineDerivOp_toTemperedDistributionCLM_eq,
      ← Lp.toTemperedDistribution_toLp_eq (p := (1 : ℝ≥0∞)), hg i]
  have hnorm_le := hRB (p := 1) k hR fj g hvan hderiv
  have hpow_eq : (C₁ / R) ^ k = (2 * C₁ / φ.rIn) ^ k * (2 : ℝ) ^ (-(k : ℝ) * j) := by
    have hRinv : C₁ / R = (2 * C₁ / φ.rIn) * ((2 : ℝ) ^ j)⁻¹ := by
      have h2 : (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ j / 2 := by rw [zpow_sub₀ two_ne_zero, zpow_one]
      simp only [R, h2]; field_simp [φ.rIn_pos.ne', (zpow_pos (two_pos (α := ℝ)) j).ne']
    have hpow2 : (((2 : ℝ) ^ j)⁻¹) ^ k = (2 : ℝ) ^ (-(k : ℝ) * j) := by
      rw [inv_pow, ← Real.rpow_intCast (2 : ℝ) j, ← Real.rpow_natCast ((2 : ℝ) ^ (j : ℝ)) k,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm (j : ℝ) (k : ℝ),
        neg_mul]
    rw [hRinv, mul_pow, hpow2]
  calc ∫ x : E, ‖ψj x‖ = ‖fj‖ := (norm_toLp_one_schwartz ψj).symm
    _ ≤ (C₁ / R) ^ k * ∑ i, ‖g i‖ := hnorm_le
    _ ≤ (C₁ / R) ^ k * ∑ i, C₀ * ‖(∂^{⇑b ∘ i} ψ : 𝓢(E, ℂ)).toLp 1 volume‖ := by
        gcongr with i; exact hgn i
    _ = ((2 * C₁ / φ.rIn) ^ k * C₀) * (2 : ℝ) ^ (-(k : ℝ) * j) *
          ∑ i, ∫ x : E, ‖(∂^{⇑b ∘ i} ψ : 𝓢(E, ℂ)) x‖ := by
        rw [hpow_eq, ← Finset.mul_sum]; simp_rw [norm_toLp_one_schwartz]; ring

/-- **Continuous pairing on `\dot{B}^{-1}_{∞,∞} ∩ \mathcal{S}'_h`:** for every Schwartz test
function `ψ : 𝓢(E, ℂ)`, there exists `C ≥ 0` such that `‖u ψ‖ ≤ C * homBesovSeminorm φ (-1) ∞ ∞ u`
for every `u ∈ \dot{B}^{-1}_{∞,∞} ∩ \mathcal{S}'_h`. -/
theorem exists_norm_apply_le_homBesovSeminorm_neg_one (φ : ContDiffBump (0 : E)) (ψ : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : 𝓢'(E, F)}, IsHomRealized φ u → u.MemHomBesov φ (-1) ∞ ∞ →
      ‖u ψ‖ ≤ C * homBesovSeminorm φ (-1) ∞ ∞ u := by
  obtain ⟨C_low, hC_low, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_top_le (F := F) φ
    (s := -1) (p := ∞) (q := ∞) (by simp)
  obtain ⟨L, hL⟩ := exists_homLittlewoodPaleyBlock_eq_sum_Icc (F := F) φ φ
  obtain ⟨C₂, hC₂, hdec⟩ := exists_homLittlewoodPaleyBlock_schwartz_norm_le φ 2
  set Sψ : ℝ := ∑ i : Fin 2 → Fin (Module.finrank ℝ E),
    ∫ x : E, ‖(∂^{⇑(stdOrthonormalBasis ℝ E) ∘ i} ψ : 𝓢(E, ℂ)) x‖
  have hSψ : 0 ≤ Sψ := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  set C_hi : ℝ := (2 * (L : ℝ) + 1) * (2 : ℝ) ^ (2 * (L : ℝ)) * (C₂ * Sψ)
  have hC_hi : 0 ≤ C_hi := by positivity
  set C_tot : ℝ := (∫ x : E, ‖ψ x‖) * C_low + 2 * C_hi
  refine ⟨C_tot, by positivity, fun {u} hreal hu ↦ ?_⟩
  obtain ⟨f, hf, _⟩ := memHomBesov_iff.1 hu
  have hfn (j : ℤ) : ‖f j‖ ≤ (2 : ℝ) ^ (j : ℝ) * homBesovSeminorm φ (-1) ∞ ∞ u := by
    have h1 := rpow_mul_norm_block_le_homBesovSeminorm hu (hf j)
    calc ‖f j‖ = (2 : ℝ) ^ (j : ℝ) * ((2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f j‖) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos, neg_one_mul, add_neg_cancel,
            Real.rpow_zero, one_mul]
      _ ≤ (2 : ℝ) ^ (j : ℝ) * homBesovSeminorm φ (-1) ∞ ∞ u := by gcongr
  have hlow_bound : ‖homLowFreqCutoff F φ 0 u ψ‖ ≤
      (∫ x : E, ‖ψ x‖) * C_low * homBesovSeminorm φ (-1) ∞ ∞ u := by
    obtain ⟨h₀, hh₀, hh₀n⟩ := hS hreal hu 0
    rw [hh₀]
    simp only [Int.cast_zero, mul_zero, Real.rpow_zero, mul_one] at hh₀n
    calc ‖(h₀ : 𝓢'(E, F)) ψ‖ ≤ (∫ x : E, ‖ψ x‖) * ‖h₀‖ :=
          norm_toTemperedDistribution_top_apply_le' h₀ ψ
      _ ≤ (∫ x : E, ‖ψ x‖) * (C_low * homBesovSeminorm φ (-1) ∞ ∞ u) :=
          mul_le_mul_of_nonneg_left hh₀n (integral_nonneg fun _ ↦ norm_nonneg _)
      _ = (∫ x : E, ‖ψ x‖) * C_low * homBesovSeminorm φ (-1) ∞ ∞ u := by ring
  have hblock_bound (j : ℤ) : ‖homLittlewoodPaleyBlock F φ j u ψ‖ ≤
      C_hi * (2 : ℝ) ^ (-(j : ℝ)) * homBesovSeminorm φ (-1) ∞ ∞ u := by
    have hrep : homLittlewoodPaleyBlock F φ j u =
        ∑ l ∈ Finset.Icc (j - L) (j + L),
          homLittlewoodPaleyBlock F φ l (homLittlewoodPaleyBlock F φ j u) := by
      conv_lhs => rw [hL j u]
      exact Finset.sum_congr rfl fun l _ ↦ homLittlewoodPaleyBlock_comm φ j l u
    rw [hrep, sum_apply]
    have hterm (l : ℤ) (hl : l ∈ Finset.Icc (j - L) (j + L)) :
        ‖homLittlewoodPaleyBlock F φ l (homLittlewoodPaleyBlock F φ j u) ψ‖ ≤
          (2 : ℝ) ^ (2 * (L : ℝ)) * (C₂ * Sψ) * (2 : ℝ) ^ (-(j : ℝ)) *
            homBesovSeminorm φ (-1) ∞ ∞ u := by
      rw [Finset.mem_Icc] at hl
      rw [hf j, homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_apply_apply,
        SchwartzMap.fourier_smulLeftCLM_fourierInv_eq
          (φ.hasTemperateGrowth_ofReal_littlewoodPaley l)]
      have heven : (fun ξ : E ↦ (φ.littlewoodPaley l (-ξ) : ℂ)) =
          fun ξ : E ↦ (φ.littlewoodPaley l ξ : ℂ) := by
        funext ξ; rw [littlewoodPaley_neg]
      rw [heven]
      have hpow : (2 : ℝ) ^ (-(2 : ℝ) * l) * (2 : ℝ) ^ (j : ℝ) ≤
          (2 : ℝ) ^ (2 * (L : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hl' : (j : ℝ) - L ≤ l := by exact_mod_cast hl.1
        linarith
      calc ‖(f j : 𝓢'(E, F))
              (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.littlewoodPaley l ξ : ℂ)) ψ)‖
          ≤ (∫ x : E, ‖SchwartzMap.fourierMultiplierCLM ℂ
                (fun ξ ↦ (φ.littlewoodPaley l ξ : ℂ)) ψ x‖) * ‖f j‖ :=
            norm_toTemperedDistribution_top_apply_le' (f j) _
        _ ≤ (C₂ * (2 : ℝ) ^ (-(2 : ℝ) * l) * Sψ) *
              ((2 : ℝ) ^ (j : ℝ) * homBesovSeminorm φ (-1) ∞ ∞ u) :=
            mul_le_mul (by simpa only [Nat.cast_ofNat] using hdec ψ l) (hfn j)
              (norm_nonneg _) (by positivity)
        _ = (C₂ * Sψ) * ((2 : ℝ) ^ (-(2 : ℝ) * l) * (2 : ℝ) ^ (j : ℝ)) *
              homBesovSeminorm φ (-1) ∞ ∞ u := by ring
        _ ≤ (C₂ * Sψ) * ((2 : ℝ) ^ (2 * (L : ℝ)) * (2 : ℝ) ^ (-(j : ℝ))) *
              homBesovSeminorm φ (-1) ∞ ∞ u := by
            have := homBesovSeminorm_nonneg (φ := φ) (s := -1) (p := ∞) (q := ∞) u; gcongr
        _ = (2 : ℝ) ^ (2 * (L : ℝ)) * (C₂ * Sψ) * (2 : ℝ) ^ (-(j : ℝ)) *
              homBesovSeminorm φ (-1) ∞ ∞ u := by ring
    have hcard_j : ((Finset.Icc (j - L) (j + L)).card : ℝ) = 2 * L + 1 := by
      rw [Int.card_Icc]
      have hcast : ((j + L + 1 - (j - L)).toNat : ℤ) = 2 * L + 1 := by omega
      exact_mod_cast hcast
    calc ‖∑ l ∈ Finset.Icc (j - L) (j + L),
            homLittlewoodPaleyBlock F φ l (homLittlewoodPaleyBlock F φ j u) ψ‖
        ≤ ∑ l ∈ Finset.Icc (j - L) (j + L),
            ‖homLittlewoodPaleyBlock F φ l (homLittlewoodPaleyBlock F φ j u) ψ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _l ∈ Finset.Icc (j - L) (j + L),
            (2 : ℝ) ^ (2 * (L : ℝ)) * (C₂ * Sψ) * (2 : ℝ) ^ (-(j : ℝ)) *
              homBesovSeminorm φ (-1) ∞ ∞ u :=
          Finset.sum_le_sum fun l hl ↦ hterm l hl
      _ = C_hi * (2 : ℝ) ^ (-(j : ℝ)) * homBesovSeminorm φ (-1) ∞ ∞ u := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_j]; simp only [C_hi]; ring
  have hSN_bound (N : ℕ) :
      ‖homLowFreqCutoff F φ (N : ℤ) u ψ‖ ≤ C_tot * homBesovSeminorm φ (-1) ∞ ∞ u := by
    have hdecomp : homLowFreqCutoff F φ (N : ℤ) u ψ =
        homLowFreqCutoff F φ 0 u ψ +
          ∑ j ∈ Finset.Ioc (0 : ℤ) N, homLittlewoodPaleyBlock F φ j u ψ := by
      have h := congrArg (fun T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ T u ψ)
        (sum_homLittlewoodPaleyBlock_Ioc (F := F) φ (a := 0) (b := (N : ℤ)) (by omega))
      simp only [sum_apply, sub_apply] at h; rw [h]; abel
    have hgeom_sum : ∑ j ∈ Finset.Ioc (0 : ℤ) N, (2 : ℝ) ^ (-(j : ℝ)) ≤ 2 := by
      have hbij : ∑ j ∈ Finset.Ioc (0 : ℤ) N, (2 : ℝ) ^ (-(j : ℝ)) =
          ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ (k + 1) := by
        refine Finset.sum_bij (fun j _ ↦ (j - 1).toNat)
          (fun j hj ↦ by rw [Finset.mem_Ioc] at hj; rw [Finset.mem_range]; omega)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ioc] at hj₁ hj₂; omega)
          (fun k hk ↦ ⟨(k : ℤ) + 1, by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega,
            by omega⟩)
          (fun j hj ↦ ?_)
        rw [Finset.mem_Ioc] at hj
        have hcast : (((j - 1).toNat + 1 : ℕ) : ℝ) = (j : ℝ) := by
          exact_mod_cast (show ((j - 1).toNat : ℤ) + 1 = j by omega)
        rw [← Real.rpow_natCast, hcast, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
      rw [hbij]
      have hsumm : Summable (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      calc ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ (k + 1)
          ≤ ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ k :=
            Finset.sum_le_sum fun k _ ↦ pow_le_pow_of_le_one (by positivity) (by norm_num)
              (Nat.le_succ k)
        _ ≤ ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ k :=
            hsumm.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
        _ = 2 := by rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
    rw [hdecomp]
    calc ‖homLowFreqCutoff F φ 0 u ψ +
            ∑ j ∈ Finset.Ioc (0 : ℤ) N, homLittlewoodPaleyBlock F φ j u ψ‖
        ≤ ‖homLowFreqCutoff F φ 0 u ψ‖ +
            ∑ j ∈ Finset.Ioc (0 : ℤ) N, ‖homLittlewoodPaleyBlock F φ j u ψ‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ (∫ x : E, ‖ψ x‖) * C_low * homBesovSeminorm φ (-1) ∞ ∞ u +
            ∑ j ∈ Finset.Ioc (0 : ℤ) N,
              C_hi * (2 : ℝ) ^ (-(j : ℝ)) * homBesovSeminorm φ (-1) ∞ ∞ u :=
          add_le_add hlow_bound (Finset.sum_le_sum fun j _ ↦ hblock_bound j)
      _ = (∫ x : E, ‖ψ x‖) * C_low * homBesovSeminorm φ (-1) ∞ ∞ u +
            C_hi * (∑ j ∈ Finset.Ioc (0 : ℤ) N, (2 : ℝ) ^ (-(j : ℝ))) *
              homBesovSeminorm φ (-1) ∞ ∞ u := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (∫ x : E, ‖ψ x‖) * C_low * homBesovSeminorm φ (-1) ∞ ∞ u +
            C_hi * 2 * homBesovSeminorm φ (-1) ∞ ∞ u := by
          have := homBesovSeminorm_nonneg (φ := φ) (s := -1) (p := ∞) (q := ∞) u; gcongr
      _ = C_tot * homBesovSeminorm φ (-1) ∞ ∞ u := by simp only [C_tot]; ring
  exact le_of_tendsto (tendsto_homLowFreqCutoff_atTop φ u ψ).norm (Eventually.of_forall hSN_bound)

/-- **First-order derivatives map `L^∞` into `\dot{B}^{-1}_{∞,∞}`:** there is `C ≥ 0` such that
for every direction `m : E` and every `f ∈ L^∞(E; F)`, `∂ₘ f ∈ \dot{B}^{-1}_{∞,∞}` with
`homBesovSeminorm φ (-1) ∞ ∞ (∂ₘ f) ≤ C * ‖m‖ * ‖f‖`. -/
theorem exists_homBesovSeminorm_lineDerivOp_le_of_lp_top (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : E) (f : Lp F ∞ (volume : Measure E)),
      (∂_{m} (f : 𝓢'(E, F))).MemHomBesov φ (-1) ∞ ∞ ∧
        homBesovSeminorm φ (-1) ∞ ∞ (∂_{m} (f : 𝓢'(E, F))) ≤ C * ‖m‖ * ‖f‖ := by
  obtain ⟨C₀, hC₀, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨Cd, hCd, hD⟩ :=
    exists_lineDerivOp_homLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ (p := ∞)
  refine ⟨Cd * C₀, mul_nonneg hCd hC₀, fun m f ↦ ?_⟩
  choose g hg hgn using fun j : ℤ ↦ hLP (p := ∞) j f
  choose gm hgm hgmn using fun j : ℤ ↦ hD j (f : 𝓢'(E, F)) (g j) (hg j) m
  have hblock (j : ℤ) : homLittlewoodPaleyBlock F φ j (∂_{m} (f : 𝓢'(E, F))) = gm j := by
    rw [← lineDerivOp_homLittlewoodPaleyBlock, hgm j]
  have hle (j : ℤ) : (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖gm j‖ ≤ Cd * C₀ * ‖m‖ * ‖f‖ := by
    calc (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖gm j‖
        ≤ (2 : ℝ) ^ ((-1 : ℝ) * j) * (Cd * (2 : ℝ) ^ j * ‖m‖ * ‖g j‖) := by gcongr; exact hgmn j
      _ ≤ (2 : ℝ) ^ ((-1 : ℝ) * j) * (Cd * (2 : ℝ) ^ j * ‖m‖ * (C₀ * ‖f‖)) := by
          gcongr; exact hgn j
      _ = ((2 : ℝ) ^ ((-1 : ℝ) * j) * (2 : ℝ) ^ (j : ℝ)) * (Cd * C₀ * ‖m‖ * ‖f‖) := by
          rw [Real.rpow_intCast]; ring
      _ = Cd * C₀ * ‖m‖ * ‖f‖ := by
          rw [← Real.rpow_add two_pos, neg_one_mul, neg_add_cancel, Real.rpow_zero, one_mul]
  have hmem : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖gm j‖) ∞ :=
    memℓp_infty ⟨Cd * C₀ * ‖m‖ * ‖f‖, by
      rintro _ ⟨j, rfl⟩
      change ‖(2 : ℝ) ^ ((-1 : ℝ) * j) * ‖gm j‖‖ ≤ Cd * C₀ * ‖m‖ * ‖f‖
      rw [Real.norm_of_nonneg (by positivity)]; exact hle j⟩
  refine ⟨memHomBesov_iff.2 ⟨gm, hblock, hmem⟩, ?_⟩
  rw [homBesovSeminorm_eq_ciSup hblock hmem]
  exact ciSup_le hle

end PairingAndDeriv

/-! ### Endpoint closures `\dot{\mathcal{B}}^{-1}_{∞,∞}` and `\dot{\mathbb{B}}^{-1}_{∞,∞}` -/

section EndpointClosureDefs

variable [CompleteSpace F]

/-- **Smooth endpoint closure `\dot{\mathcal{B}}^{-1}_{∞,∞}(E; F)`:** the closure of smooth
compactly supported functions `C_c^∞(E; F)` in `\dot{B}^{-1}_{∞,∞}(E; F) ∩ \mathcal{S}'_h`. -/
def MemHomBesovSmoothClosure (φ : ContDiffBump (0 : E)) (u : 𝓢'(E, F)) : Prop :=
  IsHomRealized φ u ∧ u.MemHomBesov φ (-1) ∞ ∞ ∧
    ∀ ε > 0, ∃ g : Lp F ∞ (volume : Measure E),
      (∃ h : E → F, (g : E → F) =ᵐ[volume] h ∧ ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h) ∧
      homBesovSeminorm φ (-1) ∞ ∞ (u - (g : 𝓢'(E, F))) < ε

/-- Unfolding `TemperedDistribution.MemHomBesovSmoothClosure`. -/
theorem memHomBesovSmoothClosure_def (φ : ContDiffBump (0 : E)) (u : 𝓢'(E, F)) :
    u.MemHomBesovSmoothClosure φ ↔
      IsHomRealized φ u ∧ u.MemHomBesov φ (-1) ∞ ∞ ∧
        ∀ ε > 0, ∃ g : Lp F ∞ (volume : Measure E),
          (∃ h : E → F, (g : E → F) =ᵐ[volume] h ∧ ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h) ∧
          homBesovSeminorm φ (-1) ∞ ∞ (u - (g : 𝓢'(E, F))) < ε :=
  Iff.rfl

/-- Direct smooth-function characterization of `TemperedDistribution.MemHomBesovSmoothClosure`. -/
theorem memHomBesovSmoothClosure_iff (φ : ContDiffBump (0 : E)) (u : 𝓢'(E, F)) :
    u.MemHomBesovSmoothClosure φ ↔
      IsHomRealized φ u ∧ u.MemHomBesov φ (-1) ∞ ∞ ∧
        ∀ ε > 0, ∃ (h : E → F) (hh : ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h),
          homBesovSeminorm φ (-1) ∞ ∞
            (u - (((hh.1.continuous.memLp_of_hasCompactSupport hh.2).toLp h :
              Lp F ∞ (volume : Measure E)) : 𝓢'(E, F))) < ε := by
  refine ⟨fun ⟨hreal, hmem, happrox⟩ ↦ ⟨hreal, hmem, fun ε hε ↦ ?_⟩,
    fun ⟨hreal, hmem, happrox⟩ ↦ ⟨hreal, hmem, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨g, ⟨h, hgh, hsm, hsupp⟩, hlt⟩ := happrox ε hε
    refine ⟨h, ⟨hsm, hsupp⟩, ?_⟩
    have hlp : g = (hsm.continuous.memLp_of_hasCompactSupport hsupp).toLp h :=
      Lp.ext (hgh.trans (hsm.continuous.memLp_of_hasCompactSupport hsupp).coeFn_toLp.symm)
    rwa [← hlp]
  · obtain ⟨h, ⟨hsm, hsupp⟩, hlt⟩ := happrox ε hε
    have hm : MemLp h ∞ (volume : Measure E) := hsm.continuous.memLp_of_hasCompactSupport hsupp
    exact ⟨hm.toLp h, ⟨h, hm.coeFn_toLp, hsm, hsupp⟩, hlt⟩

/-- **`L^∞` endpoint closure `\dot{\mathbb{B}}^{-1}_{∞,∞}(E; F)`:** the closure of
`L^∞(E; F) ∩ \dot{B}^{-1}_{∞,∞}(E; F)` in `\dot{B}^{-1}_{∞,∞}(E; F) ∩ \mathcal{S}'_h`. -/
def MemHomBesovLinftyClosure (φ : ContDiffBump (0 : E)) (u : 𝓢'(E, F)) : Prop :=
  IsHomRealized φ u ∧ u.MemHomBesov φ (-1) ∞ ∞ ∧
    ∀ ε > 0, ∃ g : Lp F ∞ (volume : Measure E),
      (g : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞ ∧
      homBesovSeminorm φ (-1) ∞ ∞ (u - (g : 𝓢'(E, F))) < ε

/-- Unfolding `TemperedDistribution.MemHomBesovLinftyClosure`. -/
theorem memHomBesovLinftyClosure_def (φ : ContDiffBump (0 : E)) (u : 𝓢'(E, F)) :
    u.MemHomBesovLinftyClosure φ ↔
      IsHomRealized φ u ∧ u.MemHomBesov φ (-1) ∞ ∞ ∧
        ∀ ε > 0, ∃ g : Lp F ∞ (volume : Measure E),
          (g : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞ ∧
          homBesovSeminorm φ (-1) ∞ ∞ (u - (g : 𝓢'(E, F))) < ε :=
  Iff.rfl

/-- Every smooth compactly supported function lies in `\dot{B}^{-1}_{∞,∞}(E; F)`. -/
private theorem memHomBesov_neg_one_top_top_of_hasCompactSupport_contDiff
    (φ : ContDiffBump (0 : E)) {h : E → F}
    (hsm : ContDiff ℝ (⊤ : ℕ∞) h) (hsupp : HasCompactSupport h) :
    (((hsm.continuous.memLp_of_hasCompactSupport hsupp).toLp h :
        Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞ := by
  by_cases hE : Nontrivial E
  · have hn_pos : 0 < Module.finrank ℝ E := Module.finrank_pos (R := ℝ) (M := E)
    set n : ℝ≥0∞ := (Module.finrank ℝ E : ℝ≥0∞)
    have : Fact (1 ≤ n) := ⟨by
      change (1 : ℝ≥0∞) ≤ (Module.finrank ℝ E : ℝ≥0∞)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hn_pos.ne'⟩
    have hm_n : MemLp h n (volume : Measure E) := hsm.continuous.memLp_of_hasCompactSupport hsupp
    have hm_top : MemLp h ∞ (volume : Measure E) := hsm.continuous.memLp_of_hasCompactSupport hsupp
    have heq := toTemperedDistribution_toLp_eq_of_ae_eq hm_n hm_top EventuallyEq.rfl
    have hmem := hm_n.memHomBesov_of_le (φ := φ) (r := ∞) le_top
    have hexp : (Module.finrank ℝ E : ℝ) * ((∞ : ℝ≥0∞).toReal⁻¹ - n.toReal⁻¹) = -1 := by
      have hn_real : n.toReal = (Module.finrank ℝ E : ℝ) := ENNReal.toReal_natCast _
      rw [ENNReal.toReal_top, inv_zero, zero_sub, hn_real, mul_neg,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn_pos.ne')]
    rwa [hexp, heq] at hmem
  · rw [not_nontrivial_iff_subsingleton] at hE
    refine memHomBesov_iff.2 ⟨fun _ ↦ 0, fun j ↦ ?_,
      memℓp_infty ⟨0, by rintro _ ⟨j, rfl⟩; simp⟩⟩
    rw [Lp.toTemperedDistribution_zero, homLittlewoodPaleyBlock_apply]
    have hzero : (fun ξ : E ↦ (φ.littlewoodPaley j ξ : ℂ)) = fun _ ↦ 0 := by
      funext ξ
      rw [Subsingleton.elim ξ 0, φ.littlewoodPaley_eq_zero_of_norm_le
        (by rw [norm_zero]; exact mul_nonneg (zpow_nonneg zero_le_two _) φ.rIn_pos.le),
        Complex.ofReal_zero]
    rw [hzero]
    ext ψ
    rw [fourierMultiplierCLM_apply_apply, zero_apply]
    have hsm0 : SchwartzMap.smulLeftCLM ℂ (fun _ : E ↦ (0 : ℂ)) (𝓕⁻ ψ) = 0 := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply (Function.HasTemperateGrowth.const 0)]; simp
    rw [hsm0, FourierTransform.fourier_zero, map_zero]

/-- `\dot{\mathcal{B}}^{-1}_{∞,∞}` embeds into `\dot{\mathbb{B}}^{-1}_{∞,∞}`. -/
theorem MemHomBesovSmoothClosure.memHomBesovLinftyClosure {φ : ContDiffBump (0 : E)}
    {u : 𝓢'(E, F)} (hu : u.MemHomBesovSmoothClosure φ) :
    u.MemHomBesovLinftyClosure φ := by
  refine ⟨hu.1, hu.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨g, ⟨h, hgh, hsm, hsupp⟩, hlt⟩ := hu.2.2 ε hε
  have hlp : g = (hsm.continuous.memLp_of_hasCompactSupport hsupp).toLp h :=
    Lp.ext (hgh.trans (hsm.continuous.memLp_of_hasCompactSupport hsupp).coeFn_toLp.symm)
  exact ⟨g, hlp ▸ memHomBesov_neg_one_top_top_of_hasCompactSupport_contDiff φ hsm hsupp, hlt⟩

/-- `0` lies in `\dot{\mathcal{B}}^{-1}_{∞,∞}`. -/
@[simp]
theorem MemHomBesovSmoothClosure.zero {φ : ContDiffBump (0 : E)} :
    (0 : 𝓢'(E, F)).MemHomBesovSmoothClosure φ :=
  ⟨.zero, .zero, fun _ hε ↦
    ⟨0, ⟨0, Lp.coeFn_zero F ∞ volume, contDiff_const, HasCompactSupport.zero⟩, by
      simpa [Lp.toTemperedDistribution_zero, homBesovSeminorm_zero] using hε⟩⟩

/-- `0` lies in `\dot{\mathbb{B}}^{-1}_{∞,∞}`. -/
@[simp]
theorem MemHomBesovLinftyClosure.zero {φ : ContDiffBump (0 : E)} :
    (0 : 𝓢'(E, F)).MemHomBesovLinftyClosure φ :=
  MemHomBesovSmoothClosure.zero.memHomBesovLinftyClosure

/-- `\dot{\mathcal{B}}^{-1}_{∞,∞}` is closed under addition. -/
theorem MemHomBesovSmoothClosure.add {φ : ContDiffBump (0 : E)} {u v : 𝓢'(E, F)}
    (hu : u.MemHomBesovSmoothClosure φ) (hv : v.MemHomBesovSmoothClosure φ) :
    (u + v).MemHomBesovSmoothClosure φ := by
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨gu, ⟨hu', hgu, hsmu, hsuppu⟩, hltu⟩ := hu.2.2 (ε / 2) (half_pos hε)
  obtain ⟨gv, ⟨hv', hgv, hsmv, hsuppv⟩, hltv⟩ := hv.2.2 (ε / 2) (half_pos hε)
  have hmem_gu : (gu : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞ :=
    (Lp.ext (hgu.trans (hsmu.continuous.memLp_of_hasCompactSupport hsuppu).coeFn_toLp.symm)) ▸
      memHomBesov_neg_one_top_top_of_hasCompactSupport_contDiff φ hsmu hsuppu
  have hmem_gv : (gv : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞ :=
    (Lp.ext (hgv.trans (hsmv.continuous.memLp_of_hasCompactSupport hsuppv).coeFn_toLp.symm)) ▸
      memHomBesov_neg_one_top_top_of_hasCompactSupport_contDiff φ hsmv hsuppv
  refine ⟨gu + gv, ⟨hu' + hv', (Lp.coeFn_add gu gv).trans (hgu.add hgv),
    hsmu.add hsmv, hsuppu.add hsuppv⟩, ?_⟩
  rw [Lp.toTemperedDistribution_add, show u + v - ((gu : 𝓢'(E, F)) + gv) =
    (u - (gu : 𝓢'(E, F))) + (v - (gv : 𝓢'(E, F))) by abel]
  exact (homBesovSeminorm_add_le (hu.2.1.sub hmem_gu) (hv.2.1.sub hmem_gv)).trans_lt (by linarith)

/-- `\dot{\mathbb{B}}^{-1}_{∞,∞}` is closed under addition. -/
theorem MemHomBesovLinftyClosure.add {φ : ContDiffBump (0 : E)} {u v : 𝓢'(E, F)}
    (hu : u.MemHomBesovLinftyClosure φ) (hv : v.MemHomBesovLinftyClosure φ) :
    (u + v).MemHomBesovLinftyClosure φ := by
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨gu, hgu, hltu⟩ := hu.2.2 (ε / 2) (half_pos hε)
  obtain ⟨gv, hgv, hltv⟩ := hv.2.2 (ε / 2) (half_pos hε)
  refine ⟨gu + gv, by rw [Lp.toTemperedDistribution_add]; exact hgu.add hgv, ?_⟩
  rw [Lp.toTemperedDistribution_add, show u + v - ((gu : 𝓢'(E, F)) + gv) =
    (u - (gu : 𝓢'(E, F))) + (v - (gv : 𝓢'(E, F))) by abel]
  exact (homBesovSeminorm_add_le (hu.2.1.sub hgu) (hv.2.1.sub hgv)).trans_lt (by linarith)

/-- `\dot{\mathcal{B}}^{-1}_{∞,∞}` is closed under scalar multiplication. -/
theorem MemHomBesovSmoothClosure.smul {φ : ContDiffBump (0 : E)} {u : 𝓢'(E, F)}
    (hu : u.MemHomBesovSmoothClosure φ) (c : ℂ) :
    (c • u).MemHomBesovSmoothClosure φ := by
  refine ⟨hu.1.smul c, hu.2.1.smul c, fun ε hε ↦ ?_⟩
  obtain ⟨g, ⟨h, hgh, hsm, hsupp⟩, hlt⟩ := hu.2.2 (ε / (‖c‖ + 1)) (by positivity)
  refine ⟨c • g, ⟨c • h, (Lp.coeFn_smul c g).trans (hgh.const_smul c),
    hsm.const_smul c, hsupp.smul_left⟩, ?_⟩
  rw [Lp.toTemperedDistribution_smul, ← smul_sub, homBesovSeminorm_smul]
  calc ‖c‖ * homBesovSeminorm φ (-1) ∞ ∞ (u - (g : 𝓢'(E, F)))
      ≤ ‖c‖ * (ε / (‖c‖ + 1)) := by gcongr
    _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := by gcongr; linarith
    _ = ε := by field_simp [show (‖c‖ + 1 : ℝ) ≠ 0 by positivity]

/-- `\dot{\mathbb{B}}^{-1}_{∞,∞}` is closed under scalar multiplication. -/
theorem MemHomBesovLinftyClosure.smul {φ : ContDiffBump (0 : E)} {u : 𝓢'(E, F)}
    (hu : u.MemHomBesovLinftyClosure φ) (c : ℂ) :
    (c • u).MemHomBesovLinftyClosure φ := by
  refine ⟨hu.1.smul c, hu.2.1.smul c, fun ε hε ↦ ?_⟩
  obtain ⟨g, hg, hlt⟩ := hu.2.2 (ε / (‖c‖ + 1)) (by positivity)
  refine ⟨c • g, by rw [Lp.toTemperedDistribution_smul]; exact hg.smul c, ?_⟩
  rw [Lp.toTemperedDistribution_smul, ← smul_sub, homBesovSeminorm_smul]
  calc ‖c‖ * homBesovSeminorm φ (-1) ∞ ∞ (u - (g : 𝓢'(E, F)))
      ≤ ‖c‖ * (ε / (‖c‖ + 1)) := by gcongr
    _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := by gcongr; linarith
    _ = ε := by field_simp [show (‖c‖ + 1 : ℝ) ≠ 0 by positivity]

/-- **Realized `L^∞` approximation via `\dot{S}_J u`:** if `u ∈ \dot{B}^{-1}_{∞,∞} ∩ \mathcal{S}'_h`
satisfies `2^{-j} ‖\dot{Δ}ⱼ u‖_∞ → 0` as `j → +∞`, then for every `ε > 0` there is
`g : Lp F ∞ volume` that is itself realized (`IsHomRealized φ g`) and lies in `\dot{B}^{-1}_{∞,∞}`,
with `homBesovSeminorm φ (-1) ∞ ∞ (u - g) < ε`. -/
private theorem exists_realized_lp_top_approx_of_tendsto_atTop {φ : ContDiffBump (0 : E)}
    {u : 𝓢'(E, F)} (hreal : IsHomRealized φ u) (hu : u.MemHomBesov φ (-1) ∞ ∞)
    {f : ℤ → Lp F ∞ (volume : Measure E)}
    (hf : ∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j)
    (hlim : Tendsto (fun j : ℤ ↦ (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f j‖) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Lp F ∞ (volume : Measure E),
      IsHomRealized φ (g : 𝓢'(E, F)) ∧
      (g : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞ ∧
      homBesovSeminorm φ (-1) ∞ ∞ (u - (g : 𝓢'(E, F))) < ε := by
  obtain ⟨_, _, hS_top⟩ := exists_homLowFreqCutoff_eq_and_norm_top_le (F := F) φ
    (s := -1) (p := ∞) (q := ∞) (by simp)
  obtain ⟨L, hL⟩ := exists_homLittlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  obtain ⟨C_low, hC_low, hS_lp⟩ := exists_homLowFreqCutoff_eq_and_norm_le (F := F) φ
  obtain ⟨J₀, hJ₀⟩ := (Metric.tendsto_atTop.1 hlim) (ε / (2 * (1 + C_low))) (by positivity)
  set J : ℤ := J₀ + L
  obtain ⟨gJ, hgJ, _⟩ := hS_top hreal hu J
  have hgJ_real : IsHomRealized φ (gJ : 𝓢'(E, F)) := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) (one_lt_two (α := ℝ))
    have hm' : φ.rOut ≤ 2 ^ m * φ.rIn := ((div_lt_iff₀ φ.rIn_pos).1 hm).le
    intro η
    refine (hreal η).congr' ?_
    refine eventually_atBot.2 ⟨J - m, fun k hk ↦ ?_⟩
    dsimp only
    rw [← hgJ, homLowFreqCutoff_apply, homLowFreqCutoff_apply, homLowFreqCutoff_apply,
      fourierMultiplierCLM_fourierMultiplierCLM_apply
        (hasTemperateGrowth_lowFreq' φ J) (hasTemperateGrowth_lowFreq' φ k)]
    refine congrArg (fun m ↦ fourierMultiplierCLM F m u η) (funext fun ξ ↦ ?_)
    simp only [Pi.mul_apply]
    by_cases hξ : ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ < φ.rOut
    · have h2 : ‖((2 : ℝ) ^ J)⁻¹ • ξ‖ ≤ φ.rIn := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)),
          inv_mul_le_iff₀ (zpow_pos two_pos _)]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)),
          inv_mul_lt_iff₀ (zpow_pos two_pos _)] at hξ
        calc ‖ξ‖ ≤ (2 : ℝ) ^ k * φ.rOut := hξ.le
          _ ≤ (2 : ℝ) ^ k * (2 ^ m * φ.rIn) :=
            mul_le_mul_of_nonneg_left hm' (zpow_nonneg zero_le_two _)
          _ = (2 : ℝ) ^ (k + (m : ℤ)) * φ.rIn := by
            rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_assoc]
          _ ≤ (2 : ℝ) ^ J * φ.rIn :=
            mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le
      rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h2), Complex.ofReal_one, one_mul]
    · rw [φ.zero_of_le_dist (by simpa [dist_zero_right] using not_lt.1 hξ),
        Complex.ofReal_zero, mul_zero]
  choose hJ_blk hhJ_blk hhJ_blkn using fun j : ℤ ↦ hS_lp (p := ∞) J (f j)
  have hblk_gJ (j : ℤ) : homLittlewoodPaleyBlock F φ j (gJ : 𝓢'(E, F)) = hJ_blk j := by
    rw [← hgJ, homLowFreqCutoff_apply, homLittlewoodPaleyBlock_fourierMultiplierCLM_comm φ
      (hasTemperateGrowth_lowFreq' φ J), ← homLowFreqCutoff_apply, hf j, hhJ_blk j]
  have hmem_gJ : (gJ : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞ := by
    refine memHomBesov_iff.2
      ⟨hJ_blk, hblk_gJ, memℓp_infty ⟨C_low * homBesovSeminorm φ (-1) ∞ ∞ u, ?_⟩⟩
    rintro _ ⟨j, rfl⟩
    change ‖(2 : ℝ) ^ ((-1 : ℝ) * j) * ‖hJ_blk j‖‖ ≤ C_low * homBesovSeminorm φ (-1) ∞ ∞ u
    rw [Real.norm_of_nonneg (by positivity)]
    calc (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖hJ_blk j‖
        ≤ (2 : ℝ) ^ ((-1 : ℝ) * j) * (C_low * ‖f j‖) := by gcongr; exact hhJ_blkn j
      _ = C_low * ((2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f j‖) := by ring
      _ ≤ C_low * homBesovSeminorm φ (-1) ∞ ∞ u := by
          gcongr; exact rpow_mul_norm_block_le_homBesovSeminorm hu (hf j)
  have hvan (j : ℤ) (hj : j ≤ J - L) :
      homLittlewoodPaleyBlock F φ j (u - (gJ : 𝓢'(E, F))) = 0 := by
    rw [← hgJ]
    have hconv := (((map_continuous (homLittlewoodPaleyBlock F φ j)).tendsto u).comp <|
      PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 (tendsto_homLowFreqCutoff_atTop φ u))
    have hev : ∀ᶠ N : ℕ in atTop,
        homLittlewoodPaleyBlock F φ j (homLowFreqCutoff F φ (N : ℤ) u) =
          homLittlewoodPaleyBlock F φ j (homLowFreqCutoff F φ J u) := by
      refine eventually_atTop.2 ⟨J.toNat, fun N hN ↦ ?_⟩
      have hdiff : homLowFreqCutoff F φ (N : ℤ) u - homLowFreqCutoff F φ J u =
          ∑ k ∈ Finset.Ioc J (N : ℤ), homLittlewoodPaleyBlock F φ k u := by
        have h := congrArg (fun T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ T u)
          (sum_homLittlewoodPaleyBlock_Ioc (F := F) φ (show J ≤ (N : ℤ) by omega))
        simpa only [sum_apply, sub_apply] using h.symm
      have h0 : homLittlewoodPaleyBlock F φ j
          (homLowFreqCutoff F φ (N : ℤ) u - homLowFreqCutoff F φ J u) = 0 := by
        rw [hdiff, map_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Ioc] at hk
        exact congrFun (congrArg DFunLike.coe (hL j k (by omega)).1) u
      exact sub_eq_zero.1 (by rwa [← map_sub])
    have heq := tendsto_nhds_unique hconv (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    rw [map_sub, heq, sub_self]
  set d : ℤ → Lp F ∞ (volume : Measure E) := fun j ↦ if j ≤ J - L then 0 else f j - hJ_blk j
  have hd (j : ℤ) : homLittlewoodPaleyBlock F φ j (u - (gJ : 𝓢'(E, F))) = d j := by
    simp only [d]; split_ifs with hj
    · rw [Lp.toTemperedDistribution_zero]; exact hvan j hj
    · rw [map_sub, hf j, hblk_gJ j, Lp.toTemperedDistribution_sub]
  have hd_le (j : ℤ) : (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖d j‖ ≤ ε / 2 := by
    simp only [d]; split_ifs with hj
    · rw [norm_zero, mul_zero]; exact (half_pos hε).le
    · have hlt := hJ₀ j (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      calc (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f j - hJ_blk j‖
          ≤ (2 : ℝ) ^ ((-1 : ℝ) * j) * (‖f j‖ + ‖hJ_blk j‖) := by gcongr; exact norm_sub_le _ _
        _ ≤ (2 : ℝ) ^ ((-1 : ℝ) * j) * (‖f j‖ + C_low * ‖f j‖) := by gcongr; exact hhJ_blkn j
        _ = (1 + C_low) * ((2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f j‖) := by ring
        _ ≤ (1 + C_low) * (ε / (2 * (1 + C_low))) := by gcongr
        _ = ε / 2 := by field_simp [show (1 + C_low : ℝ) ≠ 0 by positivity]
  have hd_mem : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖d j‖) ∞ :=
    memℓp_infty ⟨ε / 2, by
      rintro _ ⟨j, rfl⟩
      change ‖(2 : ℝ) ^ ((-1 : ℝ) * j) * ‖d j‖‖ ≤ ε / 2
      rw [Real.norm_of_nonneg (by positivity)]; exact hd_le j⟩
  refine ⟨gJ, hgJ_real, hmem_gJ, ?_⟩
  rw [homBesovSeminorm_eq_ciSup hd hd_mem]
  exact (ciSup_le hd_le).trans_lt (half_lt_self hε)

/-- **High-frequency decay characterization of `\dot{\mathbb{B}}^{-1}_{∞,∞}`:**
for `u ∈ \dot{B}^{-1}_{∞,∞} ∩ \mathcal{S}'_h` with Littlewood–Paley blocks `f j : Lp F ∞ volume`,
`u ∈ \dot{\mathbb{B}}^{-1}_{∞,∞}` if and only if `2^{-j} ‖f j‖_∞ → 0` as `j → +∞`. -/
theorem memHomBesovLinftyClosure_iff_tendsto_atTop {φ : ContDiffBump (0 : E)} {u : 𝓢'(E, F)}
    (hreal : IsHomRealized φ u) (hu : u.MemHomBesov φ (-1) ∞ ∞)
    {f : ℤ → Lp F ∞ (volume : Measure E)}
    (hf : ∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j) :
    u.MemHomBesovLinftyClosure φ ↔
      Tendsto (fun j : ℤ ↦ (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f j‖) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  constructor
  · intro hcl
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨g, hg_mem, hg_lt⟩ := hcl.2.2 (ε / 2) (half_pos hε)
    obtain ⟨f_diff, hf_diff, _⟩ := memHomBesov_iff.1 (hu.sub hg_mem)
    choose g_blk hg_blk hg_blkn using fun j : ℤ ↦ hLP (p := ∞) j g
    have h2_zero : Tendsto (fun j : ℤ ↦ (2 : ℝ) ^ ((-1 : ℝ) * j) * (C₀ * ‖g‖)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) atBot (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atBot (Real.log_pos one_lt_two) tendsto_id)).congr
          fun x ↦ by simp only [Function.comp_apply, id_eq]; rw [Real.rpow_def_of_pos two_pos]
      have h2 : Tendsto (fun j : ℤ ↦ (-1 : ℝ) * j) atTop atBot :=
        (Tendsto.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0) tendsto_id).comp
          ((tendsto_intCast_atTop_iff (R := ℝ)).2 tendsto_id)
      simpa only [Function.comp_apply, zero_mul] using (h1.comp h2).mul_const (C₀ * ‖g‖)
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.1 h2_zero) (ε / 2) (half_pos hε)
    refine ⟨J, fun j hj ↦ ?_⟩
    have hfeq : f j = f_diff j + g_blk j :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
          Lp.toTemperedDistribution_add, ← hf j, ← hf_diff j, ← hg_blk j, map_sub, sub_add_cancel]
    have h1 : (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f_diff j‖ ≤
        homBesovSeminorm φ (-1) ∞ ∞ (u - (g : 𝓢'(E, F))) :=
      rpow_mul_norm_block_le_homBesovSeminorm (hu.sub hg_mem) (hf_diff j)
    have h2 : (2 : ℝ) ^ ((-1 : ℝ) * j) * (C₀ * ‖g‖) < ε / 2 := by
      have := hJ j hj
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f j‖
        ≤ (2 : ℝ) ^ ((-1 : ℝ) * j) * (‖f_diff j‖ + ‖g_blk j‖) := by
          rw [hfeq]; gcongr; exact norm_add_le _ _
      _ = (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f_diff j‖ + (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖g_blk j‖ := by ring
      _ ≤ homBesovSeminorm φ (-1) ∞ ∞ (u - (g : 𝓢'(E, F))) +
            (2 : ℝ) ^ ((-1 : ℝ) * j) * (C₀ * ‖g‖) := by gcongr; exact hg_blkn j
      _ < ε / 2 + ε / 2 := add_lt_add hg_lt h2
      _ = ε := add_halves ε
  · intro hlim
    refine ⟨hreal, hu, fun ε hε ↦ ?_⟩
    obtain ⟨g, -, hg_mem, hg_lt⟩ :=
      exists_realized_lp_top_approx_of_tendsto_atTop hreal hu hf hlim hε
    exact ⟨g, hg_mem, hg_lt⟩

end EndpointClosureDefs

/-! ### Canonical embeddings into endpoint closures -/

section Embeddings

variable [CompleteSpace F]

/-- **Embedding `\dot{B}^{-1}_{∞,q} ∩ \mathcal{S}'_h ↪ \dot{\mathbb{B}}^{-1}_{∞,∞}`:**
for `1 ≤ q < ∞`, every realized distribution in `\dot{B}^{-1}_{∞,q}` lies in the `L^∞` endpoint
closure `\dot{\mathbb{B}}^{-1}_{∞,∞}`. -/
theorem MemHomBesovLinftyClosure.of_memHomBesov_top_of_ne_top {φ : ContDiffBump (0 : E)}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) {u : 𝓢'(E, F)}
    (hreal : IsHomRealized φ u) (hu : u.MemHomBesov φ (-1) ∞ q) :
    u.MemHomBesovLinftyClosure φ := by
  have hu_top : u.MemHomBesov φ (-1) ∞ ∞ := by
    simpa only [ENNReal.toReal_top, inv_zero, sub_self, mul_zero, add_zero] using
      hu.mono_exponent (p₂ := ∞) (q₂ := ∞) le_rfl le_top
  obtain ⟨f, hf, hmem⟩ := memHomBesov_iff.1 hu
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  have hsum : Summable (fun j : ℤ ↦ ((2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f j‖) ^ q.toReal) :=
    ((memℓp_gen_iff hq_pos).1 hmem).congr fun j ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
  have hcof : Tendsto (fun j : ℤ ↦ ((2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f j‖) ^ q.toReal)
      atTop (𝓝 0) :=
    hsum.tendsto_cofinite_zero.mono_left atTop_le_cofinite
  have hlim : Tendsto (fun j : ℤ ↦ (2 : ℝ) ^ ((-1 : ℝ) * j) * ‖f j‖) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 / q.toReal)) 0 :=
      (Real.continuous_rpow_const (by positivity)).continuousAt
    have hcomp := hcont.tendsto.comp hcof
    rw [Real.zero_rpow (one_div_pos.2 hq_pos).ne'] at hcomp
    exact hcomp.congr fun j ↦ by
      simp only [Function.comp_apply]
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  exact (memHomBesovLinftyClosure_iff_tendsto_atTop hreal hu_top hf).2 hlim

omit [CompleteSpace F] in
private lemma exists_annular_div_inversion
    (φ : ContDiffBump (0 : E)) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (j : ℤ) {u : 𝓢'(E, F)}
    (hvan : Distribution.IsVanishingOn (𝓕 u : 𝓢'(E, F))
      (ball 0 ((2 : ℝ) ^ (j - 1) * φ.rIn) ∪ (closedBall 0 ((2 : ℝ) ^ j * φ.rOut))ᶜ)) :
    ∃ σ : Fin (Module.finrank ℝ E) → 𝓢(E, ℂ),
      ∑ i : Fin (Module.finrank ℝ E), ∂_{b i} (fourierMultiplierCLM F (σ i) u) = u := by
  let n : ℕ := Module.finrank ℝ E
  set R₁ : ℝ := (2 : ℝ) ^ (j - 1) * φ.rIn
  set R₂ : ℝ := (2 : ℝ) ^ j * φ.rOut
  have hR₁ : 0 < R₁ := mul_pos (zpow_pos two_pos _) φ.rIn_pos
  have hR₂ : 0 < R₂ := mul_pos (zpow_pos two_pos _) φ.rOut_pos
  have hR₁₂ : R₁ ≤ R₂ :=
    mul_le_mul (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_lt_rOut.le φ.rIn_pos.le
      (zpow_nonneg zero_le_two _)
  let χ_out : ContDiffBump (0 : E) := ⟨2 * R₂, 3 * R₂, by positivity, by linarith⟩
  let χ_in : ContDiffBump (0 : E) := ⟨R₁ / 3, R₁ / 2, by positivity, by linarith⟩
  set η : E → ℝ := fun ξ ↦ χ_out ξ - χ_in ξ
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η := χ_out.contDiff.sub χ_in.contDiff
  have hη_supp : HasCompactSupport η := χ_out.hasCompactSupport.sub χ_in.hasCompactSupport
  have hη_zero_ball : ∀ ξ ∈ ball (0 : E) (R₁ / 3), η ξ = 0 := fun ξ hξ ↦ by
    have h1 : ‖ξ‖ ≤ R₁ / 3 := (mem_ball_zero_iff.1 hξ).le
    simp only [η]
    rw [χ_out.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by linarith)),
      χ_in.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h1), sub_self]
  have hη_one_ann : ∀ ξ : E, R₁ / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 * R₂ → η ξ = 1 := fun ξ hlo hhi ↦ by
    simp only [η]
    rw [χ_out.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hhi),
      χ_in.zero_of_le_dist (by simpa [dist_zero_right] using hlo), sub_zero]
  set c_fac : ℂ := 2 * Real.pi * Complex.I
  have hc_ne : c_fac ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  set mfun : Fin n → E → ℂ := fun i ξ ↦
    (η ξ : ℂ) * ((inner ℝ ξ (b i) : ℝ) : ℂ) * (c_fac * ((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹
  have hm_smooth (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (mfun i) := by
    refine contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
    by_cases hξ : ξ ∈ ball (0 : E) (R₁ / 3)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq <| by
        filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
        simp only [mfun, hη_zero_ball y hy, Complex.ofReal_zero, zero_mul]
    · have hξ0 : ξ ≠ 0 := fun h0 ↦ hξ (by rw [h0]; exact mem_ball_self (by positivity))
      have hdenom : c_fac * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero hc_ne (Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ0)))
      have hnorm2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) ξ := by
        rw [show (fun y : E ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) = fun y : E ↦ ((inner ℝ y y : ℝ) : ℂ) by
          funext y; rw [real_inner_self_eq_norm_sq]]
        exact (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_id)).contDiffAt
      exact ((Complex.ofRealCLM.contDiff.comp hη_smooth).contDiffAt.mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).contDiffAt).mul
        ((contDiffAt_const.mul hnorm2).inv hdenom)
  have hm_supp (i : Fin n) : HasCompactSupport (mfun i) :=
    ((hη_supp.comp_left Complex.ofReal_zero).mul_right
      (f' := fun ξ ↦ ((inner ℝ ξ (b i) : ℝ) : ℂ))).mul_right
  set σ : Fin n → 𝓢(E, ℂ) := fun i ↦ (hm_supp i).toSchwartzMap (hm_smooth i)
  have hσ_coe (i : Fin n) : (σ i : E → ℂ) = mfun i :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  refine ⟨σ, ?_⟩
  have htg_lin (i : Fin n) : (fun ξ : E ↦ ((inner ℝ ξ (b i) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have htg_term (i : Fin n) :
      (fun ξ : E ↦ c_fac * ((inner ℝ ξ (b i) : ℝ) : ℂ) * mfun i ξ).HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const c_fac).mul (htg_lin i)).mul
      (hσ_coe i ▸ (σ i).hasTemperateGrowth)
  have hterm (i : Fin n) :
      ∂_{b i} (fourierMultiplierCLM F (σ i) u) =
        fourierMultiplierCLM F (fun ξ : E ↦ c_fac * ((inner ℝ ξ (b i) : ℝ) : ℂ) * mfun i ξ) u := by
    rw [lineDeriv_eq_fourierMultiplierCLM]
    change (c_fac • fourierMultiplierCLM F (fun x : E ↦ ((inner ℝ x (b i) : ℝ) : ℂ)))
      (fourierMultiplierCLM F (σ i) u) = _
    rw [← fourierMultiplierCLM_smul (htg_lin i) c_fac]
    have hsmul_eq : (c_fac • fun x : E ↦ ((inner ℝ x (b i) : ℝ) : ℂ)) =
        (fun _ : E ↦ c_fac) * fun x : E ↦ ((inner ℝ x (b i) : ℝ) : ℂ) := rfl
    rw [hsmul_eq, fourierMultiplierCLM_fourierMultiplierCLM_apply (σ i).hasTemperateGrowth
        ((Function.HasTemperateGrowth.const c_fac).mul (htg_lin i))]
    refine congrArg (fun m ↦ fourierMultiplierCLM F m u) (funext fun ξ ↦ ?_)
    simp only [Pi.mul_apply, hσ_coe i]; ring
  simp_rw [hterm]
  rw [← sum_apply, ← fourierMultiplierCLM_sum F (fun i _ ↦ htg_term i)]
  have hsum_sym : (fun ξ : E ↦ ∑ i : Fin n, c_fac * ((inner ℝ ξ (b i) : ℝ) : ℂ) * mfun i ξ) =
      fun ξ : E ↦ (η ξ : ℂ) := by
    funext ξ
    by_cases hξ : ξ = 0
    · simp only [hξ, inner_zero_left, Complex.ofReal_zero, mul_zero, zero_mul,
        Finset.sum_const_zero]
      rw [hη_zero_ball 0 (mem_ball_self (by positivity)), Complex.ofReal_zero]
    · have hnorm_ne : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hξ))
      have hsq : ∑ i : Fin n, ((inner ℝ ξ (b i) : ℝ) : ℂ) ^ 2 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [← Complex.ofReal_pow]; rw [← Complex.ofReal_sum]
        exact congrArg Complex.ofReal (b.sum_sq_inner_left ξ)
      calc ∑ i : Fin n, c_fac * ((inner ℝ ξ (b i) : ℝ) : ℂ) * mfun i ξ
          = (η ξ : ℂ) * (c_fac * (c_fac * ((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) *
              ∑ i : Fin n, ((inner ℝ ξ (b i) : ℝ) : ℂ) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp only [mfun]; ring
        _ = (η ξ : ℂ) := by rw [hsq]; field_simp [hc_ne, hnorm_ne]
  rw [hsum_sym]
  have hts : tsupport ((fun ξ : E ↦ (η ξ : ℂ)) - 1) ⊆
      ball (0 : E) R₁ ∪ (closedBall (0 : E) R₂)ᶜ := by
    refine (closure_minimal (t := closedBall (0 : E) (R₁ / 2) ∪ (ball (0 : E) (2 * R₂))ᶜ) ?_
      (isClosed_closedBall.union isOpen_ball.isClosed_compl)).trans fun ξ hξ ↦ ?_
    · intro ξ hξ
      rw [Function.mem_support, Pi.sub_apply, Pi.one_apply, sub_ne_zero] at hξ
      by_contra hmem
      rw [Set.mem_union, not_or, mem_closedBall_zero_iff, Set.mem_compl_iff,
        mem_ball_zero_iff, not_le, not_not] at hmem
      exact hξ (by rw [hη_one_ann ξ hmem.1.le hmem.2.le, Complex.ofReal_one])
    · rcases hξ with h1 | h2
      · left; rw [mem_closedBall_zero_iff] at h1; rw [mem_ball_zero_iff]; linarith
      · right; rw [Set.mem_compl_iff, mem_ball_zero_iff, not_lt] at h2
        rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le]; linarith
  exact fourierMultiplierCLM_eq_self_of_isVanishingOn hvan
    ((hη_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hη_smooth)).hasTemperateGrowth hts

omit [CompleteSpace F] in
private lemma exists_compact_smooth_approx_schwartz_lp_top (s : 𝓢(E, F))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (h : E → F) (hh : ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h),
      ‖s.toLp ∞ (volume : Measure E) -
        (hh.1.continuous.memLp_of_hasCompactSupport hh.2).toLp h‖ ≤ δ := by
  set M : ℝ := SchwartzMap.seminorm ℝ 1 0 s
  have hM : 0 ≤ M := apply_nonneg _ _
  set Rcut : ℝ := (M + 1) / δ
  have hRcut : 0 < Rcut := by positivity
  let χ : ContDiffBump (0 : E) := ⟨Rcut, Rcut + 1, hRcut, lt_add_one Rcut⟩
  set h : E → F := fun x ↦ (χ x : ℂ) • s x
  have hh_sm : ContDiff ℝ (⊤ : ℕ∞) h :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).smul (s.smooth ⊤)
  have hh_supp : HasCompactSupport h :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).smul_right
  have hh_mem : MemLp h ∞ (volume : Measure E) :=
    hh_sm.continuous.memLp_of_hasCompactSupport hh_supp
  refine ⟨h, ⟨hh_sm, hh_supp⟩, ?_⟩
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hδ.le <|
    (eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
      ((s.coeFn_toLp ∞ volume).sub hh_mem.coeFn_toLp))).trans_le ?_
  rw [eLpNorm_exponent_top
    ((s.memLp ∞ volume).aestronglyMeasurable.sub hh_mem.aestronglyMeasurable)]
  refine eLpNormEssSup_le_of_ae_bound (C := δ) (Eventually.of_forall fun x ↦ ?_)
  change ‖s x - (χ x : ℂ) • s x‖ ≤ δ
  rw [show s x - (χ x : ℂ) • s x = ((1 - χ x : ℝ) : ℂ) • s x by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul],
    norm_smul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hx : ‖x‖ ≤ Rcut
  · rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx), sub_self, abs_zero, zero_mul]
    exact hδ.le
  · have hle1 : |1 - χ x| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [χ.nonneg (x := x), χ.le_one (x := x)]
    have hs_le : ‖s x‖ ≤ M / Rcut := by
      rw [le_div_iff₀ hRcut]
      have h1 := SchwartzMap.le_seminorm ℝ 1 0 s x
      rw [pow_one, norm_iteratedFDeriv_zero] at h1
      nlinarith [not_le.1 hx, norm_nonneg (s x)]
    calc |1 - χ x| * ‖s x‖ ≤ 1 * (M / Rcut) :=
          mul_le_mul hle1 hs_le (norm_nonneg _) zero_le_one
      _ ≤ (M + 1) / Rcut := by rw [one_mul]; gcongr; linarith
      _ = δ := by simp only [Rcut]; field_simp [hδ.ne']

private theorem exists_smooth_approx_homLittlewoodPaleyBlock [Nontrivial E]
    (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (j : ℤ) (v : Lp F p (volume : Measure E))
    (hvan : Distribution.IsVanishingOn (𝓕 (v : 𝓢'(E, F)) : 𝓢'(E, F))
      (ball 0 ((2 : ℝ) ^ (j - 1) * φ.rIn) ∪ (closedBall 0 ((2 : ℝ) ^ j * φ.rOut))ᶜ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : E → F) (hh : ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h),
      homBesovSeminorm φ (-1) ∞ ∞
        ((v : 𝓢'(E, F)) -
          (((hh.1.continuous.memLp_of_hasCompactSupport hh.2).toLp h :
            Lp F ∞ (volume : Measure E)) : 𝓢'(E, F))) < ε := by
  let b := stdOrthonormalBasis ℝ E
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos (R := ℝ) (M := E)
  obtain ⟨σ, hdiv_eq⟩ := exists_annular_div_inversion φ b j hvan
  obtain ⟨Cd, hCd, hD⟩ := exists_homBesovSeminorm_lineDerivOp_le_of_lp_top (F := F) φ
  set p' : ℝ≥0∞ := p.conjExponent
  have hp'_ge : 1 ≤ p' := (ENNReal.HolderConjugate.conjExponent hp.out).symm.one_le
  have hpp' : p⁻¹ + p'⁻¹ = 1 + (∞ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, add_zero]
    exact (ENNReal.HolderConjugate.conjExponent hp.out).inv_add_inv_eq_one
  set Kmax : ℝ := ∑ i : Fin n, (eLpNorm (𝓕⁻ (σ i : E → ℂ)) p' volume).toReal
  have hKmax : 0 ≤ Kmax := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  set δ_inf : ℝ := ε / (2 * (n : ℝ) * (Cd + 1))
  have hδ_inf : 0 < δ_inf := by positivity
  set δ_p : ℝ := δ_inf / (2 * (Kmax + 1))
  have hδ_p : 0 < δ_p := by positivity
  obtain ⟨v₀, hv₀_supp, hv₀_sm, hv₀_close⟩ :=
    (Lp.memLp v).exist_eLpNorm_sub_le hp_top hp.out hδ_p
  have hv₀_memp : MemLp v₀ p (volume : Measure E) :=
    hv₀_sm.continuous.memLp_of_hasCompactSupport hv₀_supp
  set v₀S : 𝓢(E, F) := hv₀_supp.toSchwartzMap hv₀_sm
  have hv₀_dist : ((hv₀_memp.toLp v₀ : Lp F p (volume : Measure E)) : 𝓢'(E, F)) =
      (v₀S : 𝓢'(E, F)) := by
    rw [← Lp.toTemperedDistribution_toLp_eq (p := p)]
    exact congrArg Lp.toTemperedDistribution
      (Lp.ext (hv₀_memp.coeFn_toLp.trans (v₀S.coeFn_toLp p volume).symm))
  have hv_sub_norm : ‖v - hv₀_memp.toLp v₀‖ ≤ δ_p := by
    rw [Lp.norm_def, eLpNorm_congr_ae
      ((Lp.coeFn_sub v _).trans (EventuallyEq.rfl.sub hv₀_memp.coeFn_toLp))]
    exact ENNReal.toReal_le_of_le_ofReal hδ_p.le hv₀_close
  have happrox_i (i : Fin n) :
      ∃ (hi : E → F) (hhi : ContDiff ℝ (⊤ : ℕ∞) hi ∧ HasCompactSupport hi),
        ∃ e : Lp F ∞ (volume : Measure E),
          fourierMultiplierCLM F (σ i) (v : 𝓢'(E, F)) -
            (((hhi.1.continuous.memLp_of_hasCompactSupport hhi.2).toLp hi :
              Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) = e ∧ ‖e‖ ≤ δ_inf := by
    obtain ⟨w_diff, hw_diff_eq, -, hw_diff_norm⟩ :=
      exists_fourierMultiplierCLM_toTemperedDistribution_eq (σ i) (v - hv₀_memp.toLp v₀)
        (q := ∞) (r := p') hp'_ge hpp'
    set si : 𝓢(E, F) := SchwartzMap.fourierMultiplierCLM F (σ i) v₀S
    obtain ⟨hi, hhi, hw_tail_norm⟩ :=
      exists_compact_smooth_approx_schwartz_lp_top si (half_pos hδ_inf)
    set w_tail : Lp F ∞ (volume : Measure E) :=
      si.toLp ∞ volume - (hhi.1.continuous.memLp_of_hasCompactSupport hhi.2).toLp hi
    have hw_diff_le : ‖w_diff‖ ≤ δ_inf / 2 := by
      have hKi : (eLpNorm (𝓕⁻ (σ i : E → ℂ)) p' volume).toReal ≤ Kmax :=
        Finset.single_le_sum (f := fun j : Fin n ↦ (eLpNorm (𝓕⁻ (σ j : E → ℂ)) p' volume).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i)
      calc ‖w_diff‖ ≤ Kmax * δ_p :=
            hw_diff_norm.trans (mul_le_mul hKi hv_sub_norm (norm_nonneg _) hKmax)
        _ ≤ (Kmax + 1) * δ_p := by gcongr; linarith
        _ = δ_inf / 2 := by simp only [δ_p]; field_simp [show (Kmax + 1 : ℝ) ≠ 0 by positivity]
    refine ⟨hi, hhi, w_diff + w_tail, ?_, (norm_add_le _ _).trans (by linarith)⟩
    have hT_v₀ : fourierMultiplierCLM F (σ i) ((hv₀_memp.toLp v₀ : Lp F p volume) : 𝓢'(E, F)) =
        (si.toLp ∞ volume : 𝓢'(E, F)) := by
      rw [hv₀_dist, fourierMultiplierCLM_toTemperedDistributionCLM_eq (σ i).hasTemperateGrowth,
        Lp.toTemperedDistribution_toLp_eq]
    rw [Lp.toTemperedDistribution_add, ← hw_diff_eq, Lp.toTemperedDistribution_sub,
      map_sub, Lp.toTemperedDistribution_sub, hT_v₀]; abel
  choose hi hhi ei hei hein using happrox_i
  set hiS : Fin n → 𝓢(E, F) := fun i ↦ (hhi i).2.toSchwartzMap (hhi i).1
  set h : E → F := fun x ↦ ∑ i : Fin n, (∂_{b i} (hiS i) : 𝓢(E, F)) x
  have hh_sm : ContDiff ℝ (⊤ : ℕ∞) h :=
    ContDiff.sum fun i _ ↦ ((∂_{b i} (hiS i) : 𝓢(E, F)).smooth ⊤)
  have hh_supp : HasCompactSupport h := by
    rw [show h = ∑ i : Fin n, fun x : E ↦ (∂_{b i} (hiS i) : 𝓢(E, F)) x by
      funext x; simp only [h, Finset.sum_apply]]
    refine HasCompactSupport.finset_sum fun i _ ↦ ?_
    rw [show (fun x : E ↦ (∂_{b i} (hiS i) : 𝓢(E, F)) x) = fun x : E ↦ fderiv ℝ (hi i) x (b i) from
      funext fun _ ↦ rfl]
    exact HasCompactSupport.comp_left (g := fun L : E →L[ℝ] F ↦ L (b i)) ((hhi i).2.fderiv ℝ) rfl
  have hh_mem : MemLp h ∞ (volume : Measure E) :=
    hh_sm.continuous.memLp_of_hasCompactSupport hh_supp
  have hh_eq : ((hh_mem.toLp h : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) =
      ∑ i : Fin n, ∂_{b i}
        ((((hhi i).1.continuous.memLp_of_hasCompactSupport (hhi i).2).toLp (hi i) :
          Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) := by
    have hsum_dist : ((hh_mem.toLp h : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) =
        ∑ i : Fin n, (((∂_{b i} (hiS i) : 𝓢(E, F)) : 𝓢'(E, F))) := by
      ext ψ
      have hcongr : ∫ x : E, ψ x • (hh_mem.toLp h) x =
          ∫ x : E, ∑ i : Fin n, ψ x • (∂_{b i} (hiS i) : 𝓢(E, F)) x :=
        integral_congr_ae (hh_mem.coeFn_toLp.mono fun x hx ↦ by
          dsimp only
          rw [hx, show h x = ∑ i : Fin n, (∂_{b i} (hiS i) : 𝓢(E, F)) x from rfl, Finset.smul_sum])
      rw [Lp.toTemperedDistribution_apply, sum_apply, hcongr,
        integral_finsetSum (f := fun i x ↦ ψ x • (∂_{b i} (hiS i) : 𝓢(E, F)) x) _ fun i _ ↦
          ψ.integrable.smul_of_top_left ((∂_{b i} (hiS i) : 𝓢(E, F)).memLp ∞ volume)]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum_dist]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← lineDerivOp_toTemperedDistributionCLM_eq]; congr 1
    rw [← Lp.toTemperedDistribution_toLp_eq (p := ∞)]
    exact congrArg Lp.toTemperedDistribution <| Lp.ext <| ((hiS i).coeFn_toLp ∞ volume).trans
      ((EventuallyEq.of_eq (funext (HasCompactSupport.toSchwartzMap_toFun _ _))).trans
        ((hhi i).1.continuous.memLp_of_hasCompactSupport (hhi i).2).coeFn_toLp.symm)
  have hsub_eq : (v : 𝓢'(E, F)) - ((hh_mem.toLp h : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) =
      ∑ i : Fin n, ∂_{b i} (ei i : 𝓢'(E, F)) := by
    rw [← hdiv_eq, hh_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← hei i]; exact (map_sub (LineDeriv.lineDerivOpCLM ℂ 𝓢'(E, F) (b i)) _ _).symm
  refine ⟨h, ⟨hh_sm, hh_supp⟩, ?_⟩
  rw [hsub_eq]
  have hsum_bound := homBesovSeminorm_sum_le φ Finset.univ
    (fun i : Fin n ↦ ∂_{b i} (ei i : 𝓢'(E, F))) fun i _ ↦ (hD (b i) (ei i)).1
  calc homBesovSeminorm φ (-1) ∞ ∞ (∑ i : Fin n, ∂_{b i} (ei i : 𝓢'(E, F)))
      ≤ ∑ i : Fin n, homBesovSeminorm φ (-1) ∞ ∞ (∂_{b i} (ei i : 𝓢'(E, F))) := hsum_bound.2
    _ ≤ ∑ i : Fin n, Cd * ‖b i‖ * ‖ei i‖ := Finset.sum_le_sum fun i _ ↦ (hD (b i) (ei i)).2
    _ ≤ ∑ _i : Fin n, Cd * 1 * δ_inf := Finset.sum_le_sum fun i _ ↦ by
        rw [b.orthonormal.1 i]; gcongr; exact hein i
    _ = (n : ℝ) * (Cd * δ_inf) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ < (n : ℝ) * ((Cd + 1) * δ_inf) := by have : 0 < (n : ℝ) := Nat.cast_pos.2 hn_pos; nlinarith
    _ = ε / 2 := by
        simp only [δ_inf]
        field_simp [show (n : ℝ) ≠ 0 by positivity, show (Cd + 1 : ℝ) ≠ 0 by positivity]
    _ < ε := half_lt_self hε

/-- **Critical Besov embedding into `\dot{\mathcal{B}}^{-1}_{∞,∞}`:** on any nontrivial space `E`
of dimension `n`, for `1 ≤ p < ∞` and `1 ≤ q < ∞` (in particular `n < p < ∞`), every realized
distribution in `\dot{B}^{-1 + n/p}_{p,q}` lies in `\dot{\mathcal{B}}^{-1}_{∞,∞}`. -/
theorem MemHomBesovSmoothClosure.of_memHomBesov_critical [Nontrivial E]
    {φ : ContDiffBump (0 : E)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ ∞) (hq : q ≠ ∞) {u : 𝓢'(E, F)}
    (hreal : IsHomRealized φ u)
    (hu : u.MemHomBesov φ (-1 + (Module.finrank ℝ E : ℝ) * p.toReal⁻¹) p q) :
    u.MemHomBesovSmoothClosure φ := by
  set s : ℝ := -1 + (Module.finrank ℝ E : ℝ) * p.toReal⁻¹
  obtain ⟨C_emb, hC_emb, hEmb⟩ := exists_homBesovSeminorm_le_of_le (F := F) φ (p₁ := p)
    (p₂ := ∞) le_top
  have hexp : s + (Module.finrank ℝ E : ℝ) * ((∞ : ℝ≥0∞).toReal⁻¹ - p.toReal⁻¹) = -1 := by
    simp only [s, ENNReal.toReal_top, inv_zero]; ring
  have hu_neg1 : u.MemHomBesov φ (-1) ∞ ∞ := by
    have := (hEmb (s := s) (q₁ := q) (q₂ := ∞) le_top hu).1; rwa [hexp] at this
  refine (memHomBesovSmoothClosure_iff φ u).2 ⟨hreal, hu_neg1, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1
    (tendsto_homBesovSeminorm_sub_homBesovPartialSum φ hq hreal hu))
    (ε / (2 * (C_emb + 1))) (by positivity)
  have hsub_s : homBesovSeminorm φ s p q (u - homBesovPartialSum F φ N u) <
      ε / (2 * (C_emb + 1)) := by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (homBesovSeminorm_nonneg _)] at this
  obtain ⟨_, _, hPS⟩ := exists_homBesovSeminorm_homBesovPartialSum_le (F := F) φ s
  have hsub_emb := hEmb (s := s) (q₁ := q) (q₂ := ∞) le_top (hu.sub (hPS N hu).1)
  rw [hexp] at hsub_emb
  have hsub_lt : homBesovSeminorm φ (-1) ∞ ∞ (u - homBesovPartialSum F φ N u) < ε / 2 := by
    calc homBesovSeminorm φ (-1) ∞ ∞ (u - homBesovPartialSum F φ N u)
        ≤ C_emb * homBesovSeminorm φ s p q (u - homBesovPartialSum F φ N u) := hsub_emb.2
      _ ≤ C_emb * (ε / (2 * (C_emb + 1))) := by gcongr
      _ < (C_emb + 1) * (ε / (2 * (C_emb + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp [show (C_emb + 1 : ℝ) ≠ 0 by positivity]
  obtain ⟨f, hf, _⟩ := memHomBesov_iff.1 hu
  set I : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hI_pos : (0 : ℝ) < I.card := by
    exact_mod_cast (Finset.card_pos.2 ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩)
  have happrox_j (j : ℤ) :
      ∃ (hj : E → F) (hhj : ContDiff ℝ (⊤ : ℕ∞) hj ∧ HasCompactSupport hj),
        homBesovSeminorm φ (-1) ∞ ∞
          ((f j : 𝓢'(E, F)) -
            (((hhj.1.continuous.memLp_of_hasCompactSupport hhj.2).toLp hj :
              Lp F ∞ (volume : Measure E)) : 𝓢'(E, F))) < ε / (2 * I.card) :=
    exists_smooth_approx_homLittlewoodPaleyBlock φ hp j (f j)
      (hf j ▸ isVanishingOn_fourier_homLittlewoodPaleyBlock_annulus (F := F) φ j u) (by positivity)
  choose hj hhj hj_lt using happrox_j
  set h : E → F := fun x ↦ ∑ j ∈ I, hj j x
  have hh_sm : ContDiff ℝ (⊤ : ℕ∞) h := ContDiff.sum fun j _ ↦ (hhj j).1
  have hh_supp : HasCompactSupport h := by
    rw [show h = ∑ j ∈ I, hj j by funext x; simp only [h, Finset.sum_apply]]
    exact HasCompactSupport.finset_sum fun j _ ↦ (hhj j).2
  have hh_mem : MemLp h ∞ (volume : Measure E) :=
    hh_sm.continuous.memLp_of_hasCompactSupport hh_supp
  have hh_dist : ((hh_mem.toLp h : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) =
      ∑ j ∈ I, ((((hhj j).1.continuous.memLp_of_hasCompactSupport (hhj j).2).toLp (hj j) :
        Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) := by
    ext ψ
    rw [Lp.toTemperedDistribution_apply, sum_apply]
    have hall : ∀ᵐ x : E ∂volume, ∀ j ∈ I,
        (((hhj j).1.continuous.memLp_of_hasCompactSupport (hhj j).2).toLp (hj j) :
          Lp F ∞ (volume : Measure E)) x = hj j x :=
      (ae_ball_iff I.countable_toSet).2 fun j _ ↦
        ((hhj j).1.continuous.memLp_of_hasCompactSupport (hhj j).2).coeFn_toLp
    have hcongr : ∫ x : E, ψ x • (hh_mem.toLp h) x =
        ∫ x : E, ∑ j ∈ I, ψ x • (((hhj j).1.continuous.memLp_of_hasCompactSupport (hhj j).2).toLp
          (hj j) : Lp F ∞ (volume : Measure E)) x := by
      refine integral_congr_ae ?_
      filter_upwards [hh_mem.coeFn_toLp, hall] with x hx hxj
      rw [hx, show h x = ∑ j ∈ I, hj j x from rfl, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j hjI ↦ by rw [hxj j hjI]
    rw [hcongr, integral_finsetSum (f := fun j x ↦ ψ x •
        (((hhj j).1.continuous.memLp_of_hasCompactSupport (hhj j).2).toLp (hj j) :
          Lp F ∞ (volume : Measure E)) x) _ fun j _ ↦ ψ.integrable.smul_of_top_left (Lp.memLp _)]
    exact Finset.sum_congr rfl fun j _ ↦ (Lp.toTemperedDistribution_apply _ ψ).symm
  have hPS_sub : homBesovPartialSum F φ N u -
      ((hh_mem.toLp h : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) =
      ∑ j ∈ I, ((f j : 𝓢'(E, F)) -
        ((((hhj j).1.continuous.memLp_of_hasCompactSupport (hhj j).2).toLp (hj j) :
          Lp F ∞ (volume : Measure E)) : 𝓢'(E, F))) := by
    rw [homBesovPartialSum_def, sum_apply, hh_dist, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hf j]
  have hmem_term (j : ℤ) :
      ((f j : 𝓢'(E, F)) -
        ((((hhj j).1.continuous.memLp_of_hasCompactSupport (hhj j).2).toLp (hj j) :
          Lp F ∞ (volume : Measure E)) : 𝓢'(E, F))).MemHomBesov φ (-1) ∞ ∞ := by
    have hfj_mem : (f j : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞ := by
      obtain ⟨_, _, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ
        (p := p) (r := ∞) le_top
      obtain ⟨g, hg, _⟩ := hLP j u (f j) (hf j)
      have hfeq : (f j : 𝓢'(E, F)) = (g : 𝓢'(E, F)) := by rw [← hf j, hg]
      obtain ⟨C₀, _, hblk⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
      obtain ⟨L, hL⟩ := exists_homLittlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
      choose k hk hkn using fun m : ℤ ↦ hblk (p := ∞) m g
      refine memHomBesov_iff.2 ⟨fun m ↦ if j - L ≤ m ∧ m ≤ j + L then k m else 0, fun m ↦ ?_, ?_⟩
      · dsimp only; split_ifs with hm
        · rw [hfeq, hk m]
        · rw [Lp.toTemperedDistribution_zero, ← hf j]
          rw [not_and_or, not_le, not_le] at hm
          rcases hm with h1 | h2
          · exact congrFun (congrArg DFunLike.coe (hL m j (by omega)).1) u
          · exact congrFun (congrArg DFunLike.coe (hL j m (by omega)).2) u
      · refine memℓp_infty ⟨(2 : ℝ) ^ (-(j : ℝ) + L) * (C₀ * ‖g‖), ?_⟩
        rintro _ ⟨m, rfl⟩
        change ‖(2 : ℝ) ^ ((-1 : ℝ) * m) * ‖if j - L ≤ m ∧ m ≤ j + L then k m else 0‖‖ ≤ _
        rw [Real.norm_of_nonneg (by positivity)]
        split_ifs with hm
        · have hpow : (2 : ℝ) ^ ((-1 : ℝ) * m) ≤ (2 : ℝ) ^ (-(j : ℝ) + L) := by
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            have : (j : ℝ) - L ≤ m := by exact_mod_cast hm.1
            linarith
          exact mul_le_mul hpow (hkn m) (norm_nonneg _) (by positivity)
        · rw [norm_zero, mul_zero]; positivity
    exact hfj_mem.sub
      (memHomBesov_neg_one_top_top_of_hasCompactSupport_contDiff φ (hhj j).1 (hhj j).2)
  have hsum_I := homBesovSeminorm_sum_le φ I (s := -1) (p := ∞) (q := ∞)
    (fun j ↦ (f j : 𝓢'(E, F)) -
      ((((hhj j).1.continuous.memLp_of_hasCompactSupport (hhj j).2).toLp (hj j) :
        Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)))
    fun j _ ↦ hmem_term j
  have hPS_lt : homBesovSeminorm φ (-1) ∞ ∞
      (homBesovPartialSum F φ N u -
        ((hh_mem.toLp h : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F))) < ε / 2 := by
    rw [hPS_sub]
    calc homBesovSeminorm φ (-1) ∞ ∞ _ ≤ ∑ j ∈ I, _ := hsum_I.2
      _ < ∑ _j ∈ I, ε / (2 * I.card) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩ fun j _ ↦ hj_lt j
      _ = ε / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hI_pos.ne']
  refine ⟨h, ⟨hh_sm, hh_supp⟩, ?_⟩
  rw [show u - ((hh_mem.toLp h : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) =
      (u - homBesovPartialSum F φ N u) +
        (homBesovPartialSum F φ N u -
          ((hh_mem.toLp h : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F))) by abel]
  exact (homBesovSeminorm_add_le hsub_emb.1 (hPS_sub ▸ hsum_I.1)).trans_lt (by linarith)

/-- **Critical Lebesgue embedding `Lⁿ ↪ \dot{\mathcal{B}}^{-1}_{∞,∞}`:** on any nontrivial space
`E` of dimension `n ≥ 1`, every `f ∈ Lⁿ(E; F)` lies in the smooth compactly supported endpoint
closure `\dot{\mathcal{B}}^{-1}_{∞,∞}`. -/
theorem MemHomBesovSmoothClosure.of_memLp_finrank [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_eq : p = (Module.finrank ℝ E : ℝ≥0∞))
    (f : Lp F p (volume : Measure E)) :
    (f : 𝓢'(E, F)).MemHomBesovSmoothClosure φ := by
  have hn_pos : 0 < Module.finrank ℝ E := Module.finrank_pos (R := ℝ) (M := E)
  have hp_top : p ≠ ∞ := hp_eq ▸ ENNReal.natCast_ne_top _
  have hreal : IsHomRealized φ (f : 𝓢'(E, F)) := IsHomRealized.of_lp hp_top f
  obtain ⟨C, hC, hEmb⟩ := exists_homBesovSeminorm_le_of_lp_le (F := F) φ (p := p) (r := ∞) le_top
  have hexp : (Module.finrank ℝ E : ℝ) * ((∞ : ℝ≥0∞).toReal⁻¹ - p.toReal⁻¹) = -1 := by
    have hp_real : p.toReal = (Module.finrank ℝ E : ℝ) := hp_eq ▸ ENNReal.toReal_natCast _
    rw [ENNReal.toReal_top, inv_zero, zero_sub, hp_real, mul_neg,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn_pos.ne')]
  have hf_mem : (f : 𝓢'(E, F)).MemHomBesov φ (-1) ∞ ∞ := by
    have := (hEmb f).1; rwa [hexp] at this
  refine (memHomBesovSmoothClosure_iff φ (f : 𝓢'(E, F))).2 ⟨hreal, hf_mem, fun ε hε ↦ ?_⟩
  set δ : ℝ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨g, hg_supp, hg_sm, hg_close⟩ :=
    (Lp.memLp f).exist_eLpNorm_sub_le hp_top hp.out hδ
  have hg_mem_p : MemLp g p (volume : Measure E) :=
    hg_sm.continuous.memLp_of_hasCompactSupport hg_supp
  have hg_mem_top : MemLp g ∞ (volume : Measure E) :=
    hg_sm.continuous.memLp_of_hasCompactSupport hg_supp
  have hdist_eq : ((hg_mem_top.toLp g : Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)) =
      ((hg_mem_p.toLp g : Lp F p (volume : Measure E)) : 𝓢'(E, F)) :=
    toTemperedDistribution_toLp_eq_of_ae_eq hg_mem_top hg_mem_p EventuallyEq.rfl
  refine ⟨g, ⟨hg_sm, hg_supp⟩, ?_⟩
  rw [hdist_eq, ← Lp.toTemperedDistribution_sub]
  have hle : homBesovSeminorm φ (-1) ∞ ∞ ((f - hg_mem_p.toLp g : Lp F p volume) : 𝓢'(E, F)) ≤
      C * ‖f - hg_mem_p.toLp g‖ := by
    have := (hEmb (f - hg_mem_p.toLp g)).2; rwa [hexp] at this
  have hnorm_le : ‖f - hg_mem_p.toLp g‖ ≤ δ := by
    rw [Lp.norm_def, eLpNorm_congr_ae
      ((Lp.coeFn_sub f _).trans (EventuallyEq.rfl.sub hg_mem_p.coeFn_toLp))]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hg_close
  calc homBesovSeminorm φ (-1) ∞ ∞ ((f - hg_mem_p.toLp g : Lp F p volume) : 𝓢'(E, F))
      ≤ C * ‖f - hg_mem_p.toLp g‖ := hle
    _ ≤ C * δ := mul_le_mul_of_nonneg_left hnorm_le hC
    _ < (C + 1) * δ := by gcongr; linarith
    _ = ε / 2 := by simp only [δ]; field_simp [show (C + 1 : ℝ) ≠ 0 by positivity]
    _ < ε := half_lt_self hε

end Embeddings

/-! ### Distributional scaling vanishing and blow-up limit vanishing -/

section ScalingVanishing

variable [CompleteSpace F]

/-- **Distributional scaling vanishing on `\dot{\mathbb{B}}^{-1}_{∞,∞}`:**
for every `u ∈ \dot{\mathbb{B}}^{-1}_{∞,∞}` and every Schwartz test function `ψ : 𝓢(E, ℂ)`,
`lam • dilateCLM F hlam u ψ → 0` as `lam → 0⁺`. -/
theorem tendsto_smul_dilateCLM_of_memHomBesovLinftyClosure (φ : ContDiffBump (0 : E))
    {u : 𝓢'(E, F)} (hu : u.MemHomBesovLinftyClosure φ) (ψ : 𝓢(E, ℂ)) :
    Tendsto (fun lam : ℝ ↦ if hlam : 0 < lam then (lam : ℂ) • dilateCLM F hlam u ψ else 0)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C_pair, hC_pair, hPair⟩ :=
    exists_norm_apply_le_homBesovSeminorm_neg_one (F := F) φ ψ
  obtain ⟨C_dil, hC_dil, hDil⟩ :=
    exists_homBesovSeminorm_smul_dilateCLM_le_critical (F := F) φ ∞ ∞
  have hDil' : ∀ {lam : ℝ} (hlam : 0 < lam) {w : 𝓢'(E, F)}, w.MemHomBesov φ (-1) ∞ ∞ →
      ((lam : ℂ) • dilateCLM F hlam w).MemHomBesov φ (-1) ∞ ∞ ∧
        homBesovSeminorm φ (-1) ∞ ∞ ((lam : ℂ) • dilateCLM F hlam w) ≤
          C_dil * homBesovSeminorm φ (-1) ∞ ∞ w := fun {lam} hlam {w} hw ↦ by
    simpa only [ENNReal.toReal_top, inv_zero, mul_zero, add_zero] using
      hDil hlam (by simpa only [ENNReal.toReal_top, inv_zero, mul_zero, add_zero] using hw)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨f, hf, _⟩ := memHomBesov_iff.1 hu.2.1
  have hlim := (memHomBesovLinftyClosure_iff_tendsto_atTop hu.1 hu.2.1 hf).1 hu
  set ε₀ : ℝ := ε / (2 * (C_pair * C_dil + 1))
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨gJ, hgJ_real, hgJ_mem, hsub_lt⟩ :=
    exists_realized_lp_top_approx_of_tendsto_atTop hu.1 hu.2.1 hf hlim hε₀
  have hsub_mem : (u - (gJ : 𝓢'(E, F))).MemHomBesov φ (-1) ∞ ∞ := hu.2.1.sub hgJ_mem
  have hsub_real : IsHomRealized φ (u - (gJ : 𝓢'(E, F))) := hu.1.sub hgJ_real
  set M_g : ℝ := (∫ x : E, ‖ψ x‖) * ‖gJ‖
  have hM_g : 0 ≤ M_g := mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)
  set δ : ℝ := ε / (2 * (M_g + 1))
  refine ⟨δ, by positivity, fun lam hlam_pos hlam_dist ↦ ?_⟩
  have hlam : 0 < lam := mem_Ioi.1 hlam_pos
  have hlam_lt : lam < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam] at hlam_dist; exact hlam_dist
  rw [dist_zero_right, dite_eq_left hlam]
  have hsplit : (lam : ℂ) • dilateCLM F hlam u ψ =
      ((lam : ℂ) • dilateCLM F hlam (u - (gJ : 𝓢'(E, F)))) ψ +
        ((lam : ℂ) • dilateCLM F hlam (gJ : 𝓢'(E, F))) ψ := by
    simp only [smul_apply, map_sub, sub_apply, smul_sub, sub_add_cancel]
  rw [hsplit]
  obtain ⟨hmem_dil, hnorm_dil⟩ := hDil' hlam hsub_mem
  have hreal_dil : IsHomRealized φ ((lam : ℂ) • dilateCLM F hlam (u - (gJ : 𝓢'(E, F)))) :=
    (hsub_real.dilateCLM_of_memHomBesov (p := ∞) (q := ∞) (by simp) hlam hsub_mem).smul (lam : ℂ)
  have hterm1 : ‖((lam : ℂ) • dilateCLM F hlam (u - (gJ : 𝓢'(E, F)))) ψ‖ < ε / 2 := by
    calc ‖((lam : ℂ) • dilateCLM F hlam (u - (gJ : 𝓢'(E, F)))) ψ‖
        ≤ C_pair * homBesovSeminorm φ (-1) ∞ ∞
            ((lam : ℂ) • dilateCLM F hlam (u - (gJ : 𝓢'(E, F)))) := hPair hreal_dil hmem_dil
      _ ≤ C_pair * (C_dil * homBesovSeminorm φ (-1) ∞ ∞ (u - (gJ : 𝓢'(E, F)))) :=
          mul_le_mul_of_nonneg_left hnorm_dil hC_pair
      _ = (C_pair * C_dil) * homBesovSeminorm φ (-1) ∞ ∞ (u - (gJ : 𝓢'(E, F))) := by ring
      _ ≤ (C_pair * C_dil) * ε₀ := by gcongr
      _ < (C_pair * C_dil + 1) * ε₀ := by gcongr; linarith
      _ = ε / 2 := by
          simp only [ε₀]; field_simp [show (C_pair * C_dil + 1 : ℝ) ≠ 0 by positivity]
  have hterm2 : ‖((lam : ℂ) • dilateCLM F hlam (gJ : 𝓢'(E, F))) ψ‖ < ε / 2 := by
    obtain ⟨gd, hgd, -, hgdn⟩ := exists_dilateCLM_lp_eq hlam gJ
    have hgdn' : ‖gd‖ = ‖gJ‖ := by
      simpa only [ENNReal.toReal_top, inv_zero, mul_zero, neg_zero, Real.rpow_zero, one_mul]
        using hgdn
    rw [smul_apply, hgd, norm_smul, Complex.norm_of_nonneg hlam.le]
    calc lam * ‖(gd : 𝓢'(E, F)) ψ‖
        ≤ lam * ((∫ x : E, ‖ψ x‖) * ‖gd‖) :=
          mul_le_mul_of_nonneg_left (norm_toTemperedDistribution_top_apply_le' gd ψ) hlam.le
      _ = lam * M_g := by rw [hgdn']
      _ ≤ lam * (M_g + 1) := by gcongr; linarith
      _ < δ * (M_g + 1) := by gcongr
      _ = ε / 2 := by simp only [δ]; field_simp [show (M_g + 1 : ℝ) ≠ 0 by positivity]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Distributional scaling vanishing on `\dot{\mathcal{B}}^{-1}_{∞,∞}`.** -/
theorem tendsto_smul_dilateCLM_of_memHomBesovSmoothClosure (φ : ContDiffBump (0 : E))
    {u : 𝓢'(E, F)} (hu : u.MemHomBesovSmoothClosure φ) (ψ : 𝓢(E, ℂ)) :
    Tendsto (fun lam : ℝ ↦ if hlam : 0 < lam then (lam : ℂ) • dilateCLM F hlam u ψ else 0)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_smul_dilateCLM_of_memHomBesovLinftyClosure φ hu.memHomBesovLinftyClosure ψ

/-- **Sequential distributional scaling vanishing on `\dot{\mathbb{B}}^{-1}_{∞,∞}`:**
for any sequence `R k > 0` with `R k → 0` and any `ψ : 𝓢(E, ℂ)`,
`(R k : ℂ) • dilateCLM F (hR k) u ψ → 0` as `k → ∞`. -/
theorem tendsto_smul_dilateCLM_comp_of_memHomBesovLinftyClosure (φ : ContDiffBump (0 : E))
    {u : 𝓢'(E, F)} (hu : u.MemHomBesovLinftyClosure φ) {R : ℕ → ℝ}
    (hR_pos : ∀ k, 0 < R k) (hR_lim : Tendsto R atTop (𝓝 0)) (ψ : 𝓢(E, ℂ)) :
    Tendsto (fun k : ℕ ↦ (R k : ℂ) • dilateCLM F (hR_pos k) u ψ) atTop (𝓝 0) := by
  have hwithin : Tendsto R atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within R hR_lim
      (Eventually.of_forall fun k ↦ mem_Ioi.2 (hR_pos k))
  exact ((tendsto_smul_dilateCLM_of_memHomBesovLinftyClosure φ hu ψ).comp hwithin).congr fun k ↦ by
    simp only [Function.comp_apply, dite_eq_left (hR_pos k)]

/-- **Almost-everywhere vanishing of a locally integrable blow-up limit:**
if `u ∈ \dot{\mathbb{B}}^{-1}_{∞,∞}`, `v₀ : E → F` is locally integrable, `R k → 0⁺`, and
`∫ x, ψ x • v₀ x - (R k : ℂ) • dilateCLM F (hR k) u ψ → 0` for every compactly supported smooth
test function `ψ : 𝓢(E, ℂ)`, then `v₀ =ᵐ[volume] 0`. -/
theorem ae_eq_zero_of_tendsto_integral_sub_dilate_of_memHomBesovLinftyClosure
    (φ : ContDiffBump (0 : E)) {u : 𝓢'(E, F)} (hu : u.MemHomBesovLinftyClosure φ)
    {v₀ : E → F} (hv₀ : LocallyIntegrable v₀ (volume : Measure E))
    {R : ℕ → ℝ} (hR_pos : ∀ k, 0 < R k) (hR_lim : Tendsto R atTop (𝓝 0))
    (hconv : ∀ ψ : 𝓢(E, ℂ), HasCompactSupport (ψ : E → ℂ) →
      Tendsto (fun k : ℕ ↦
        (∫ x : E, ψ x • v₀ x) - (R k : ℂ) • dilateCLM F (hR_pos k) u ψ) atTop (𝓝 0)) :
    v₀ =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hv₀ fun η hη_sm hη_supp ↦ ?_
  set ψ : 𝓢(E, ℂ) :=
    (hη_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hη_sm)
  have hψ_coe (x : E) : ψ x = (η x : ℂ) := rfl
  have h1 := hconv ψ (hη_supp.comp_left Complex.ofReal_zero)
  have h2 := tendsto_smul_dilateCLM_comp_of_memHomBesovLinftyClosure φ hu hR_pos hR_lim ψ
  have h3 : Tendsto (fun _ : ℕ ↦ ∫ x : E, ψ x • v₀ x) atTop (𝓝 0) := by
    simpa only [sub_add_cancel, add_zero] using h1.add h2
  have h0 : ∫ x : E, ψ x • v₀ x = 0 := tendsto_nhds_unique tendsto_const_nhds h3
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans h0
  rw [hψ_coe, Complex.coe_smul]

end ScalingVanishing

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable [CompleteSpace F]

/-- **Non-vacuity witness for `\dot{\mathcal{B}}^{-1}_{∞,∞}`:** when `E` and `F` are nontrivial,
there exists a nonzero tempered distribution in `\dot{\mathcal{B}}^{-1}_{∞,∞}`. -/
theorem exists_ne_zero_memHomBesovSmoothClosure [Nontrivial E] [Nontrivial F]
    (φ : ContDiffBump (0 : E)) :
    ∃ u : 𝓢'(E, F), u ≠ 0 ∧ u.MemHomBesovSmoothClosure φ := by
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  set h : E → F := fun x ↦ (φ x : ℂ) • c
  have hsm : ContDiff ℝ (⊤ : ℕ∞) h :=
    (Complex.ofRealCLM.contDiff.comp φ.contDiff).smul contDiff_const
  have hsupp : HasCompactSupport h :=
    (φ.hasCompactSupport.comp_left Complex.ofReal_zero).smul_right
  have hm_top : MemLp h ∞ (volume : Measure E) := hsm.continuous.memLp_of_hasCompactSupport hsupp
  have hm_one : MemLp h 1 (volume : Measure E) := hsm.continuous.memLp_of_hasCompactSupport hsupp
  set u : 𝓢'(E, F) := (hm_top.toLp h : 𝓢'(E, F))
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro hu0
    set ψ : 𝓢(E, ℂ) :=
      (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp φ.contDiff)
    have hψ_coe (x : E) : ψ x = (φ x : ℂ) := rfl
    have h0 : u ψ = 0 := by rw [hu0, zero_apply]
    have hval : u ψ = ((∫ x : E, φ x ^ 2 : ℝ) : ℂ) • c := by
      have hof : ((∫ x : E, φ x ^ 2 : ℝ) : ℂ) = ∫ x : E, ((φ x ^ 2 : ℝ) : ℂ) :=
        (integral_ofReal (𝕜 := ℂ)).symm
      rw [Lp.toTemperedDistribution_apply, hof, ← integral_smul_const]
      exact integral_congr_ae (hm_top.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx, hψ_coe]; simp only [h, smul_smul, sq, Complex.ofReal_mul])
    rw [hval, smul_eq_zero] at h0
    have hint_pos : 0 < ∫ x : E, φ x ^ 2 :=
      (φ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (φ.hasCompactSupport.comp_left (zero_pow two_ne_zero)) (fun _ ↦ sq_nonneg _) (x := 0) (by
          rw [φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le), one_pow]
          exact one_ne_zero)
    exact hint_pos.ne' (Complex.ofReal_eq_zero.1 (h0.resolve_right hc))
  · rw [show u = ((hm_one.toLp h : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)) from
      toTemperedDistribution_toLp_eq_of_ae_eq hm_top hm_one EventuallyEq.rfl]
    exact IsHomRealized.of_lp (by norm_num) (hm_one.toLp h)
  · exact memHomBesov_neg_one_top_top_of_hasCompactSupport_contDiff φ hsm hsupp
  · intro ε hε
    exact ⟨hm_top.toLp h, ⟨h, hm_top.coeFn_toLp, hsm, hsupp⟩, by
      simpa only [u, sub_self, homBesovSeminorm_zero] using hε⟩

/-- A nonzero constant function does not lie in `\dot{\mathbb{B}}^{-1}_{∞,∞}` (since it is not
realized at infinity). -/
theorem not_memHomBesovLinftyClosure_const (φ : ContDiffBump (0 : E)) {c : F} (hc : c ≠ 0) :
    ¬ (((memLp_top_const c).toLp (fun _ : E ↦ c) :
        Lp F ∞ (volume : Measure E)) : 𝓢'(E, F)).MemHomBesovLinftyClosure φ :=
  fun h ↦ not_isHomRealized_const φ hc h.1

/-- **Sharpness witness (`\dot{\mathbb{B}}^{-1}_{∞,∞} ⊊ \dot{B}^{-1}_{∞,∞}`):** when `F` is
nontrivial, there exists a distribution in `\dot{B}^{-1}_{∞,∞}` (namely a nonzero constant) that
does not lie in `\dot{\mathbb{B}}^{-1}_{∞,∞}`. -/
theorem exists_memHomBesov_and_not_memHomBesovLinftyClosure [Nontrivial F]
    (φ : ContDiffBump (0 : E)) :
    ∃ u : 𝓢'(E, F), u.MemHomBesov φ (-1) ∞ ∞ ∧ ¬ u.MemHomBesovLinftyClosure φ := by
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  refine ⟨((memLp_top_const c).toLp (fun _ : E ↦ c) :
      Lp F ∞ (volume : Measure E)), ?_, not_memHomBesovLinftyClosure_const φ hc⟩
  exact memHomBesov_iff.2 ⟨fun _ ↦ 0, fun j ↦ by simp [homLittlewoodPaleyBlock_const_eq_zero],
    memℓp_infty ⟨0, by rintro _ ⟨j, rfl⟩; simp⟩⟩

end Witnesses

end TemperedDistribution
