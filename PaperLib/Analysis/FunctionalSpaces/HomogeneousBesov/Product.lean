/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Realization

import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Strong `Lᵖ` Partial-Sum Convergence and Bony Paraproduct Estimates in Homogeneous Besov Spaces

Building on `PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Basic` and `Realization`,
this module establishes:

1. **Strong `Lᵖ` dyadic partial-sum convergence (`1 < p < ∞`)**: for `[Nontrivial E]`,
   `\dot{S}_N f → f` and `\dot{S}_{-N-1} f → 0` in `Lᵖ`, hence `homBesovPartialSum → f`.
2. **Bony paraproduct / product estimate**: for `0 < s₁`, `1 ≤ p₁ ≤ ∞`,
   `2 ≤ p₂ < ∞`, `1 / p₁ + 1 / p₂ ≤ 1`, and `1 ≤ q ≤ ∞`,
   `u, v ∈ L^{p₂} ∩ \dot{B}^{s₁}_{p₁,q}` satisfy
   `u * v ∈ L^{p₂/2} ∩ \dot{B}^{s₁ - dim E / p₂}_{p₁,q}` with a `q`-independent bound.
3. **Gaussian positive witness**: explicit `[Nontrivial E]` witness (`exists_memHomBesov_mul_pos`).

## Main declarations

* `TemperedDistribution.exists_homBesovPartialSum_eq_and_norm_le`
* `TemperedDistribution.tendsto_homLowFreqCutoff_lp`,
  `TemperedDistribution.tendsto_homLowFreqCutoff_neg_lp`,
  `TemperedDistribution.tendsto_homBesovPartialSum_lp`
* `TemperedDistribution.exists_memHomBesov_mul_le`,
  `TemperedDistribution.exists_memHomBesov_mul_pos`
-/

@[expose] public section

noncomputable section

open Metric Set MeasureTheory Filter Topology FourierTransform
open scoped ENNReal SchwartzMap LineDeriv Convolution

namespace TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### Strong `Lᵖ` convergence of low-frequency cutoffs and symmetric partial sums -/

section PartialSumLp

variable [CompleteSpace F]

omit [MeasurableSpace E] [BorelSpace E] in
private def lowFreqSymbol (φ : ContDiffBump (0 : E)) (j : ℤ) : 𝓢(E, ℂ) :=
  ((φ.hasCompactSupport.comp_smul
    (inv_ne_zero (zpow_ne_zero j (two_ne_zero (α := ℝ))))).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _)))

omit [MeasurableSpace E] [BorelSpace E] in
private def blockSymbol (φ : ContDiffBump (0 : E)) (j : ℤ) : 𝓢(E, ℂ) :=
  ((φ.hasCompactSupport_littlewoodPaley_homogeneous_besov j).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff_littlewoodPaley j))

/-- **Uniform `Lᵖ` boundedness of symmetric dyadic partial sums** across all `1 ≤ p ≤ ∞` and
`N : ℕ`. -/
theorem exists_homBesovPartialSum_eq_and_norm_le (φ : ContDiffBump (0 : E)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (N : ℕ) (f : Lp F p (volume : Measure E)),
        ∃ g : Lp F p (volume : Measure E),
          homBesovPartialSum F φ N (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_le (F := F) φ
  refine ⟨2 * C, mul_nonneg zero_le_two hC, fun {p} _ N f ↦ ?_⟩
  obtain ⟨g₁, hg₁, hgn₁⟩ := hS (N : ℤ) f
  obtain ⟨g₂, hg₂, hgn₂⟩ := hS (-(N : ℤ) - 1) f
  refine ⟨g₁ - g₂, by rw [homBesovPartialSum_eq_sub_homLowFreqCutoff, sub_apply, hg₁, hg₂,
    Lp.toTemperedDistribution_sub], (norm_sub_le g₁ g₂).trans <|
      (add_le_add hgn₁ hgn₂).trans_eq (by ring)⟩

/-- **Strong `Lᵖ` convergence of high-frequency cutoffs:** for `1 ≤ p < ∞`, the `Lᵖ`
realizations of `\dot{S}_N f` converge to `f` in `Lp F p volume` as `N → ∞`. -/
theorem tendsto_homLowFreqCutoff_lp (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (f : Lp F p (volume : Measure E)) {g : ℕ → Lp F p (volume : Measure E)}
    (hg : ∀ N : ℕ, homLowFreqCutoff F φ (N : ℤ) (f : 𝓢'(E, F)) = g N) :
    Tendsto g atTop (𝓝 f) := by
  obtain ⟨C, hC, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_le (F := F) φ
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨ψ, hψ⟩ := Metric.mem_closure_range_iff.1
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (μ := volume) hp f)
    (ε / (2 * (C + 1))) (by positivity)
  set Mψ : ℕ → 𝓢(E, F) := fun N ↦
    SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)) ψ
  have hMψ_lim : Tendsto Mψ atTop (𝓝 ψ) := by
    have hinv := ((fourierInvCLM ℂ 𝓢(E, F)).continuous.tendsto _).comp
      (SchwartzMap.tendsto_smulLeftCLM_contDiffBump_two_pow φ (𝓕 ψ : 𝓢(E, F)))
    rw [fourierInvCLM_apply, FourierTransform.fourierInv_fourier_eq] at hinv
    exact hinv.congr fun N ↦ by simp [Mψ, SchwartzMap.fourierMultiplierCLM_apply]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1
    (((SchwartzMap.toLpCLM ℂ F p volume).continuous.tendsto ψ).comp hMψ_lim)
    (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨dN, hdN, hdN_norm⟩ := hS (N : ℤ) (f - ψ.toLp p volume)
  have hsplit : g N - f =
      dN + ((Mψ N).toLp p volume - ψ.toLp p volume) + (ψ.toLp p volume - f) := by
    refine LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sub, ← hg N, ← hdN,
      Lp.toTemperedDistribution_toLp_eq, map_sub, homLowFreqCutoff_apply, zpow_natCast]
    have hcoe : (lowFreqSymbol φ (N : ℤ) : E → ℂ) =
        fun ξ : E ↦ (φ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ) :=
      funext fun ξ ↦ by simp [lowFreqSymbol, zpow_natCast]
    rw [← (fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (hcoe ▸ (lowFreqSymbol φ (N : ℤ)).hasTemperateGrowth) ψ).symm]; abel
  have h2 : ‖(Mψ N).toLp p volume - ψ.toLp p volume‖ < ε / 2 := by
    simpa only [dist_eq_norm, Function.comp_apply, SchwartzMap.toLpCLM_apply] using hN₀ N hN
  have h3 : (C + 1) * ‖f - ψ.toLp p volume‖ < ε / 2 :=
    (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hψ) (by positivity)).trans_eq
      (by field_simp [(by positivity : (0 : ℝ) < C + 1).ne'])
  rw [dist_eq_norm, hsplit]
  exact (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans <| by
    rw [norm_sub_rev (ψ.toLp p volume) f]; linarith).trans_lt
    ((add_lt_add h3 h2).trans_eq (add_halves ε))

/-- **Strong `Lᵖ` vanishing of low-frequency cutoffs at `-∞`:** for `[Nontrivial E]` and
`1 < p < ∞`, `\dot{S}_{-N-1} f → 0` in `Lp F p volume` as `N → ∞`. -/
theorem tendsto_homLowFreqCutoff_neg_lp [Nontrivial E] (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞}
    (hp₁ : 1 < p) (hp_top : p ≠ ∞) :
    let _ : Fact (1 ≤ p) := ⟨hp₁.le⟩
    ∀ (f : Lp F p (volume : Measure E)) {g : ℕ → Lp F p (volume : Measure E)},
      (∀ N : ℕ, homLowFreqCutoff F φ (-(N : ℤ) - 1) (f : 𝓢'(E, F)) = g N) →
      Tendsto g atTop (𝓝 0) := by
  intro _ f g hg
  obtain ⟨C, hC, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_le (F := F) φ
  have hp_real_gt : 1 < p.toReal :=
    lt_of_le_of_ne (by simpa using ENNReal.toReal_mono hp_top hp₁.le) fun h ↦
      hp₁.ne' (by rw [← ENNReal.ofReal_toReal hp_top, ← h, ENNReal.ofReal_one])
  set dim : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := dim * (1 - p.toReal⁻¹)
  have hα : 0 < α := mul_pos (Nat.cast_pos.2 (Module.finrank_pos (R := ℝ) (M := E)))
    (sub_pos.2 (inv_lt_one_of_one_lt₀ hp_real_gt))
  set φ₀ : 𝓢(E, ℂ) := lowFreqSymbol φ 0
  have hφ₀_coe : (φ₀ : E → ℂ) = fun ξ ↦ (φ ξ : ℂ) :=
    funext fun ξ ↦ by simp [φ₀, lowFreqSymbol]
  set K₀ : ℝ := (eLpNorm (𝓕⁻ (φ₀ : E → ℂ)) p volume).toReal
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨ψ, hψ⟩ := Metric.mem_closure_range_iff.1
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (μ := volume) hp_top f)
    (ε / (2 * (C + 1))) (by positivity)
  have hexp_lim :
      Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ (α * (-(N : ℤ) - 1 : ℤ))) atTop (𝓝 0) := by
    refine ((Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (Real.log_pos one_lt_two)
      tendsto_id)).congr fun x ↦ by simp [Real.rpow_def_of_pos two_pos]).comp
      (Tendsto.const_mul_atBot hα (tendsto_atBot.2 fun b ↦ ?_))
    obtain ⟨M, hM⟩ := exists_nat_gt (-b)
    exact eventually_atTop.2 ⟨M, fun N hN ↦ by
      have : (-b : ℝ) < N := hM.trans_le (Nat.cast_le.2 hN); push_cast; linarith⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (by
    simpa only [zero_mul] using (hexp_lim.mul_const K₀).mul_const ‖ψ.toLp 1 volume‖)
    (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨dN, hdN, hdN_norm⟩ := hS (-(N : ℤ) - 1) (f - ψ.toLp p volume)
  obtain ⟨sN, hsN, _, hsN_norm⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq (lowFreqSymbol φ (-(N : ℤ) - 1))
      (ψ.toLp 1 volume) (q := p) (r := p) Fact.out (by rw [inv_one])
  have hsplit : g N = dN + sN :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistribution_add, ← hg N, ← hdN, ← hsN, Lp.toTemperedDistribution_sub,
        Lp.toTemperedDistribution_toLp_eq, map_sub, homLowFreqCutoff_apply]
      exact (sub_add_cancel _ _).symm
  have hsN_scale :
      ‖sN‖ ≤ (2 : ℝ) ^ (α * (-(N : ℤ) - 1 : ℤ)) * K₀ * ‖ψ.toLp 1 volume‖ := by
    set R : ℝ := (2 : ℝ) ^ (-(N : ℤ) - 1)
    have hsym : (lowFreqSymbol φ (-(N : ℤ) - 1) : E → ℂ) =
        fun ξ ↦ (φ₀ : E → ℂ) (R⁻¹ • ξ) := funext fun ξ ↦ by rw [hφ₀_coe]; rfl
    rw [hsym, TauCeti.eLpNorm_fourierInv_comp_inv_smul _ (zpow_pos two_pos _) p,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hsN_norm
    rw [show (Module.finrank ℝ E : ℝ) - Module.finrank ℝ E / p.toReal = α by
        simp only [α, dim, div_eq_mul_inv]; ring,
      show R ^ α = (2 : ℝ) ^ (α * (-(N : ℤ) - 1 : ℤ)) by
        simp only [R, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, mul_comm]] at hsN_norm
    exact hsN_norm
  have h1 : ‖dN‖ < ε / 2 := (hdN_norm.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hψ) (by positivity)).trans_eq
      (by field_simp [(by positivity : (0 : ℝ) < C + 1).ne']))
  have h2 : ‖sN‖ < ε / 2 := hsN_scale.trans_lt (by
    have hlt := hN₀ N hN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
      ENNReal.toReal_nonneg) (norm_nonneg _))] at hlt)
  rw [dist_zero_right, hsplit]; exact (norm_add_le dN sN).trans_lt (by linarith)

/-- **Strong `Lᵖ` convergence of symmetric dyadic partial sums (`1 < p < ∞`):**
for `[Nontrivial E]`, `1 < p < ∞`, and `f : Lp F p volume`, the `Lᵖ` realizations of
`homBesovPartialSum F φ N (f : 𝓢'(E, F))` converge strongly in `Lp F p volume` to `f`. -/
theorem tendsto_homBesovPartialSum_lp [Nontrivial E] (φ : ContDiffBump (0 : E)) {p : ℝ≥0∞}
    (hp₁ : 1 < p) (hp_top : p ≠ ∞) :
    let _ : Fact (1 ≤ p) := ⟨hp₁.le⟩
    ∀ (f : Lp F p (volume : Measure E)) {g : ℕ → Lp F p (volume : Measure E)},
      (∀ N : ℕ, homBesovPartialSum F φ N (f : 𝓢'(E, F)) = g N) →
      Tendsto g atTop (𝓝 f) := by
  intro _ f g hg; obtain ⟨_, _, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_le (F := F) φ
  choose g₁ hg₁ _ using fun N : ℕ ↦ hS (p := p) (N : ℤ) f
  choose g₂ hg₂ _ using fun N : ℕ ↦ hS (p := p) (-(N : ℤ) - 1) f
  have hdiff (N : ℕ) : g N = g₁ N - g₂ N :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistribution_sub, ← hg N, ← hg₁ N, ← hg₂ N,
        homBesovPartialSum_eq_sub_homLowFreqCutoff, sub_apply]
  simpa only [sub_zero, ← hdiff] using ((tendsto_homLowFreqCutoff_lp φ hp_top f hg₁).sub
    (tendsto_homLowFreqCutoff_neg_lp φ hp₁ hp_top f hg₂)).congr fun N ↦ (hdiff N).symm

end PartialSumLp

/-! ### Bony paraproduct helpers -/

section BonyHelpers

/-- **`ℓ¹ * ℓ^q → ℓ^q` Young convolution inequality on `ℤ`.** -/
private theorem lp_norm_conv_nat_le {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (a : lp (fun _ : ℤ ↦ ℝ) q) (ha : ∀ j : ℤ, 0 ≤ a j) {c : ℕ → ℝ}
    (hc_nn : ∀ n : ℕ, 0 ≤ c n) (hc : Summable c) (k₀ : ℤ) {w : ℤ → ℝ}
    (hw_nn : ∀ j : ℤ, 0 ≤ w j)
    (hw : ∀ j : ℤ, ∃ S : Finset ℕ, w j ≤ ∑ n ∈ S, c n * a (j + k₀ + (n : ℤ))) :
    ∃ hw_mem : Memℓp w q,
      ‖(⟨w, hw_mem⟩ : lp (fun _ : ℤ ↦ ℝ) q)‖ ≤ (∑' n : ℕ, c n) * ‖a‖ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hshift (n : ℕ) : Memℓp (fun j : ℤ ↦ a (j + k₀ + (n : ℤ))) q := by
    simpa only [Set.indicator_univ, Function.comp_def] using
      (lp.memℓp a).indicator_comp (g := fun j : ℤ ↦ j + k₀ + (n : ℤ)) (s := Set.univ)
        fun _ _ _ _ h ↦ by dsimp only at h; omega
  set T : ℕ → lp (fun _ : ℤ ↦ ℝ) q :=
    fun n ↦ c n • ⟨fun j : ℤ ↦ a (j + k₀ + (n : ℤ)), hshift n⟩
  have hT_norm (n : ℕ) : ‖T n‖ ≤ c n * ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hc_nn n)]
    exact mul_le_mul_of_nonneg_left (lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
      (g := fun j : ℤ ↦ j + k₀ + (n : ℤ)) (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      fun _ ↦ by simp only [Set.indicator_univ, Function.comp_apply]) (hc_nn n)
  have hsum_norm : Summable fun n : ℕ ↦ ‖T n‖ :=
    (hc.mul_right ‖a‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hT_norm
  set S_lp : lp (fun _ : ℤ ↦ ℝ) q := ∑' n : ℕ, T n
  have hS_sum (j : ℤ) : Summable fun n : ℕ ↦ c n * a (j + k₀ + (n : ℤ)) :=
    (hc.mul_right ‖a‖).of_nonneg_of_le (fun n ↦ mul_nonneg (hc_nn n) (ha _)) fun n ↦
      mul_le_mul_of_nonneg_left (by
        simpa only [Real.norm_of_nonneg (ha _)] using lp.norm_apply_le_norm hq0 a _) (hc_nn n)
  have hw_le_S (j : ℤ) : w j ≤ S_lp j := by
    obtain ⟨F, hF⟩ := hw j
    have hSe : S_lp j = ∑' n : ℕ, c n * a (j + k₀ + (n : ℤ)) := by
      change (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) q j) S_lp = _
      rw [ContinuousLinearMap.map_tsum _ hsum_norm.of_norm]
      simp only [lp.evalCLM_apply, T, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact hSe ▸ hF.trans ((hS_sum j).sum_le_tsum F fun n _ ↦ mul_nonneg (hc_nn n) (ha _))
  refine ⟨(lp.memℓp S_lp).mono fun j ↦ by rw [Real.norm_of_nonneg (hw_nn j)]; exact hw_le_S j,
    (lp.norm_mono hq0 fun j ↦ by
      change ‖w j‖ ≤ ‖S_lp j‖
      rw [Real.norm_of_nonneg (hw_nn j), Real.norm_of_nonneg ((hw_nn j).trans (hw_le_S j))]
      exact hw_le_S j).trans <| (norm_tsum_le_tsum_norm hsum_norm).trans <|
      (hsum_norm.tsum_le_tsum hT_norm (hc.mul_right ‖a‖)).trans_eq tsum_mul_right⟩

private theorem holderTriple_half {p₂ : ℝ≥0∞} : ENNReal.HolderTriple p₂ p₂ (p₂ / 2) :=
  ⟨by rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    inv_inv, two_mul]⟩

private def mulLp {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (f : Lp ℂ p (volume : Measure E)) (g : Lp ℂ q (volume : Measure E)) :
    Lp ℂ r (volume : Measure E) :=
  ((Lp.memLp f).mul (r := r) (Lp.memLp g)).toLp (fun x ↦ f x * g x)

private theorem coeFn_mulLp {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (f : Lp ℂ p (volume : Measure E)) (g : Lp ℂ q (volume : Measure E)) :
    (mulLp (r := r) f g : E → ℂ) =ᵐ[volume] fun x ↦ f x * g x :=
  ((Lp.memLp f).mul (r := r) (Lp.memLp g)).coeFn_toLp

private theorem norm_mulLp_le {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (f : Lp ℂ p (volume : Measure E)) (g : Lp ℂ q (volume : Measure E)) :
    ‖mulLp (r := r) f g‖ ≤ ‖f‖ * ‖g‖ := by
  have he := eLpNorm_le_eLpNorm_mul_eLpNorm (μ := (volume : Measure E)) (p := p) (q := q) (r := r)
    (· * ·) 1 continuous_mul (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g)
    (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [ENNReal.coe_one, one_mul] at he
  rw [mulLp, Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top f).ne (Lp.eLpNorm_lt_top g).ne) he

private theorem toTemperedDistribution_eq_of_ae_eq {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)]
    [Fact (1 ≤ p₂)] (f : Lp ℂ p₁ (volume : Measure E))
    (g : Lp ℂ p₂ (volume : Measure E)) (h : (f : E → ℂ) =ᵐ[volume] (g : E → ℂ)) :
    (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ)) := by
  ext ψ; simp only [Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

private theorem toLp_mul_tendsto {p₂ : ℝ≥0∞} [Fact (1 ≤ p₂)] [Fact (1 ≤ p₂ / 2)]
    [ENNReal.HolderTriple p₂ p₂ (p₂ / 2)]
    {a : ℕ → Lp ℂ p₂ (volume : Measure E)} {a₀ : Lp ℂ p₂ (volume : Measure E)}
    {b : ℕ → Lp ℂ p₂ (volume : Measure E)} {b₀ : Lp ℂ p₂ (volume : Measure E)}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun N : ℕ ↦ mulLp (r := p₂ / 2) (a N) (b N)) atTop
      (𝓝 (mulLp (r := p₂ / 2) a₀ b₀)) := by
  have hbound (N : ℕ) :
      ‖mulLp (r := p₂ / 2) (a N) (b N) - mulLp (r := p₂ / 2) a₀ b₀‖ ≤
        ‖a N - a₀‖ * ‖b N‖ + ‖a₀‖ * ‖b N - b₀‖ := by
    have hsplit : mulLp (r := p₂ / 2) (a N) (b N) - mulLp (r := p₂ / 2) a₀ b₀ =
        mulLp (r := p₂ / 2) (a N - a₀) (b N) + mulLp (r := p₂ / 2) a₀ (b N - b₀) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_mulLp (r := p₂ / 2) (a N) (b N),
        coeFn_mulLp (r := p₂ / 2) a₀ b₀, coeFn_mulLp (r := p₂ / 2) (a N - a₀) (b N),
        coeFn_mulLp (r := p₂ / 2) a₀ (b N - b₀),
        Lp.coeFn_sub (mulLp (r := p₂ / 2) (a N) (b N)) (mulLp (r := p₂ / 2) a₀ b₀),
        Lp.coeFn_add (mulLp (r := p₂ / 2) (a N - a₀) (b N))
          (mulLp (r := p₂ / 2) a₀ (b N - b₀)),
        Lp.coeFn_sub (a N) a₀, Lp.coeFn_sub (b N) b₀] with x x1 x2 x3 x4 hs ha' sa sb
      rw [hs, ha', Pi.sub_apply, Pi.add_apply, x1, x2, x3, x4, sa, sb, Pi.sub_apply, Pi.sub_apply]
      ring
    exact hsplit ▸ (norm_add_le _ _).trans
      (add_le_add (norm_mulLp_le (a N - a₀) (b N)) (norm_mulLp_le a₀ (b N - b₀)))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_)
  simpa only [zero_mul, mul_zero, add_zero] using
    ((tendsto_iff_norm_sub_tendsto_zero.1 ha).mul hb.norm).add
      (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hb))

private theorem tendsto_toLp_fourierMultiplierCLM {p₂ : ℝ≥0∞} [Fact (1 ≤ p₂)]
    (hp₂_top : p₂ ≠ ∞) (σ : 𝓢(E, ℂ)) {a f : Lp ℂ p₂ (volume : Measure E)}
    (hf : fourierMultiplierCLM ℂ σ (a : 𝓢'(E, ℂ)) = f) :
    ∃ aₙ : ℕ → 𝓢(E, ℂ),
      Tendsto (fun n ↦ (SchwartzMap.fourierMultiplierCLM ℂ σ (aₙ n)).toLp p₂ volume)
        atTop (𝓝 f) := by
  obtain ⟨_, ha_mem, ha_lim0⟩ := mem_closure_iff_seq_limit.1
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) hp₂_top a)
  choose aₙ haₙ using ha_mem; refine ⟨aₙ, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  set C₁ : ℝ := ∫ x : E, ‖𝓕⁻ (σ : E → ℂ) x‖
  have hC₁ : 0 ≤ C₁ := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (ha_lim0.congr fun n ↦ by
    simpa only [SchwartzMap.toLpCLM_apply] using (haₙ n).symm)) (ε / (C₁ + 1)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨d, hd, hdn⟩ :=
    exists_fourierMultiplierCLM_eq_and_norm_le σ ((aₙ n).toLp p₂ volume - a)
  have hdeq : d = (SchwartzMap.fourierMultiplierCLM ℂ σ (aₙ n)).toLp p₂ volume - f :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, ← hd,
        Lp.toTemperedDistribution_sub, map_sub, hf, Lp.toTemperedDistribution_toLp_eq,
        fourierMultiplierCLM_toTemperedDistributionCLM_eq σ.hasTemperateGrowth (aₙ n)]
  rw [dist_eq_norm, ← hdeq]
  have hlt : ‖(aₙ n).toLp p₂ volume - a‖ < ε / (C₁ + 1) := by
    simpa only [dist_eq_norm] using hN n hn
  exact (hdn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _))).trans_lt ((mul_lt_mul_of_pos_left hlt (by positivity)).trans_eq
      (by dsimp only [C₁]; field_simp [(by positivity : (0 : ℝ) < C₁ + 1).ne']))

/-- **Fourier localization of a product of two band-limited `L^{p₂}` functions.** -/
private theorem isVanishingOn_fourier_mul_of_fourierMultiplier {p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₂)] [Fact (1 ≤ p₂ / 2)] [ENNReal.HolderTriple p₂ p₂ (p₂ / 2)]
    (hp₂_top : p₂ ≠ ∞) (σ₁ σ₂ : 𝓢(E, ℂ))
    {a b f₁ f₂ : Lp ℂ p₂ (volume : Measure E)}
    (hf₁ : fourierMultiplierCLM ℂ σ₁ (a : 𝓢'(E, ℂ)) = f₁)
    (hf₂ : fourierMultiplierCLM ℂ σ₂ (b : 𝓢'(E, ℂ)) = f₂)
    {S : Set E} (hS : ∀ ξ ∈ S, ∀ t : E, σ₁ t * σ₂ (ξ - t) = 0) :
    Distribution.IsVanishingOn
      (𝓕 (mulLp (r := p₂ / 2) f₁ f₂ : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ)) S := by
  obtain ⟨aₙ, hF₁_lim⟩ := tendsto_toLp_fourierMultiplierCLM hp₂_top σ₁ hf₁
  obtain ⟨bₙ, hF₂_lim⟩ := tendsto_toLp_fourierMultiplierCLM hp₂_top σ₂ hf₂
  set F₁ : ℕ → 𝓢(E, ℂ) := fun n ↦ SchwartzMap.fourierMultiplierCLM ℂ σ₁ (aₙ n)
  set F₂ : ℕ → 𝓢(E, ℂ) := fun n ↦ SchwartzMap.fourierMultiplierCLM ℂ σ₂ (bₙ n)
  have hdist_lim :=
    ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) (p₂ / 2)).continuous.tendsto _).comp
      (toLp_mul_tendsto hF₁_lim hF₂_lim)
  intro ψ hψ; rw [TemperedDistribution.fourier_apply]
  have hseq_zero (n : ℕ) :
      ((mulLp (r := p₂ / 2) ((F₁ n).toLp p₂ volume)
        ((F₂ n).toLp p₂ volume) : 𝓢'(E, ℂ)) (𝓕 ψ)) = 0 := by
    set L₁ := (F₁ n).toLp p₂ volume; set L₂ := (F₂ n).toLp p₂ volume
    set Pₙ : 𝓢(E, ℂ) :=
      SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) (F₁ n) (F₂ n)
    have hPₙ_eq : (mulLp (r := p₂ / 2) L₁ L₂ : 𝓢'(E, ℂ)) = (Pₙ : 𝓢'(E, ℂ)) := by
      rw [← Lp.toTemperedDistribution_toLp_eq (p := p₂ / 2) Pₙ]
      refine toTemperedDistribution_eq_of_ae_eq _ _ ?_
      filter_upwards [coeFn_mulLp (r := p₂ / 2) L₁ L₂, Pₙ.coeFn_toLp (p₂ / 2) volume,
        (F₁ n).coeFn_toLp p₂ volume, (F₂ n).coeFn_toLp p₂ volume] with x hx1 hx2 h1 h2
      rw [hx1, hx2, h1, h2]; simp [Pₙ]
    rw [hPₙ_eq, ← TemperedDistribution.fourier_apply, fourier_toTemperedDistributionCLM_eq Pₙ,
      SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    change ψ ξ • (𝓕 Pₙ) ξ = 0
    by_cases hξ : ξ ∈ S
    · rw [SchwartzMap.fourier_pairing_apply, integral_eq_zero_of_ae (Filter.Eventually.of_forall
        fun t ↦ by
          change (𝓕 (F₁ n)) t * (𝓕 (F₂ n)) (ξ - t) = 0
          simp only [F₁, F₂, SchwartzMap.fourierMultiplierCLM_apply,
            FourierTransform.fourier_fourierInv_eq,
            SchwartzMap.smulLeftCLM_apply_apply σ₁.hasTemperateGrowth,
            SchwartzMap.smulLeftCLM_apply_apply σ₂.hasTemperateGrowth, smul_eq_mul]
          rw [show (σ₁ t * 𝓕 (aₙ n) t) * (σ₂ (ξ - t) * 𝓕 (bₙ n) (ξ - t)) =
              (σ₁ t * σ₂ (ξ - t)) * (𝓕 (aₙ n) t * 𝓕 (bₙ n) (ξ - t)) by ring,
            hS ξ hξ t, zero_mul]), smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hξ (hψ hm), zero_smul]
  exact tendsto_nhds_unique
    ((PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1 hdist_lim) (𝓕 ψ))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hseq_zero n).symm))

private theorem homLittlewoodPaleyBlock_eq_zero_of_isVanishingOn (φ : ContDiffBump (0 : E))
    (j : ℤ) {w : 𝓢'(E, ℂ)} {S : Set E}
    (hw : Distribution.IsVanishingOn (𝓕 w : 𝓢'(E, ℂ)) S)
    (hS : tsupport (φ.littlewoodPaley j) ⊆ S) :
    homLittlewoodPaleyBlock ℂ φ j w = 0 := by
  ext ψ
  rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_apply,
    TemperedDistribution.fourierInv_apply, TemperedDistribution.smulLeftCLM_apply_apply, zero_apply]
  refine hw _ ?_
  rw [show ⇑(SchwartzMap.smulLeftCLM ℂ
        (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (𝓕⁻ ψ)) =
      fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) • (𝓕⁻ ψ) ξ from funext fun ξ ↦
    SchwartzMap.smulLeftCLM_apply_apply
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) (𝓕⁻ ψ) ξ]
  exact (tsupport_smul_subset_left _ _).trans
    ((tsupport_comp_subset Complex.ofReal_zero (φ.littlewoodPaley j)).trans hS)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_overlap_radii (φ : ContDiffBump (0 : E)) :
    ∃ n₀ : ℕ, φ.rOut ≤ 2 ^ n₀ * φ.rIn := by
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) (one_lt_two (α := ℝ))
  exact ⟨n₀, ((div_lt_iff₀ φ.rIn_pos).1 hn₀).le⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem zpow_mul_rOut_le (φ : ContDiffBump (0 : E)) {n₀ : ℕ}
    (hn₀ : φ.rOut ≤ 2 ^ n₀ * φ.rIn) (a : ℤ) :
    (2 : ℝ) ^ a * φ.rOut ≤ 2 ^ (a + n₀) * φ.rIn :=
  (mul_le_mul_of_nonneg_left hn₀ (zpow_nonneg zero_le_two _)).trans_eq <| by
    rw [← zpow_natCast (2 : ℝ) n₀, ← mul_assoc, ← zpow_add₀ two_ne_zero]

private theorem lp_norm_weighted_eq_homBesovSeminorm {φ : ContDiffBump (0 : E)} {s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(E, ℂ)}
    {f : ℤ → Lp ℂ p (volume : Measure E)}
    (hf : ∀ j : ℤ, homLittlewoodPaleyBlock ℂ φ j u = f j)
    (hmem : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q) :
    ‖(⟨fun j ↦ (2 : ℝ) ^ (s * j) * ‖f j‖, hmem⟩ : lp (fun _ : ℤ ↦ ℝ) q)‖ =
      homBesovSeminorm φ s p q u := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [homBesovSeminorm_eq_norm_of_forall
    (v := ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j,
      hmem.mono fun j ↦ le_of_eq (by rw [norm_smul, Complex.norm_of_nonneg (by positivity)])⟩)
    fun j ↦ (Lp.toTemperedDistribution_smul _ (f j)).trans (by rw [hf j])]
  have hnorm (j : ℤ) :
      ‖(2 : ℝ) ^ (s * j) * ‖f j‖‖ =
        ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j‖ := by
    rw [norm_smul, Complex.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact le_antisymm
    (lp.norm_mono hq0 fun j ↦ (hnorm j).le) (lp.norm_mono hq0 fun j ↦ (hnorm j).ge)

private theorem memHomBesov_and_seminorm_le_of_weighted_le {φ : ContDiffBump (0 : E)} {s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(E, ℂ)}
    {f : ℤ → Lp ℂ p (volume : Measure E)}
    (hf : ∀ j : ℤ, homLittlewoodPaleyBlock ℂ φ j u = f j)
    {w : lp (fun _ : ℤ ↦ ℝ) q} (hw_nn : ∀ j : ℤ, 0 ≤ w j)
    (hle : ∀ j : ℤ, (2 : ℝ) ^ (s * j) * ‖f j‖ ≤ w j) :
    u.MemHomBesov φ s p q ∧ homBesovSeminorm φ s p q u ≤ ‖w‖ := by
  have hmem : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q :=
    (lp.memℓp w).mono fun j ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hle j
  refine ⟨memHomBesov_iff.2 ⟨f, hf, hmem⟩, ?_⟩
  rw [← lp_norm_weighted_eq_homBesovSeminorm hf hmem]
  exact lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun j ↦ by
    change ‖(2 : ℝ) ^ (s * j) * ‖f j‖‖ ≤ ‖w j‖
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hw_nn j)]; exact hle j

private theorem filter_Icc_le_eq_Ioc (N : ℕ) (k : ℤ) (M : ℕ) :
    (Finset.Icc (-(N : ℤ)) N).filter (· ≤ k - (M : ℤ) - 1) =
      Finset.Ioc (-(N : ℤ) - 1) (min (N : ℤ) (k - (M : ℤ) - 1)) := by
  ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega

private theorem filter_Icc_le_eq_empty (N : ℕ) (k : ℤ) (M : ℕ)
    (hk : ¬ -(N : ℤ) ≤ k - (M : ℤ) - 1) :
    (Finset.Icc (-(N : ℤ)) N).filter (· ≤ k - (M : ℤ) - 1) = ∅ := by
  ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega

private theorem paraproduct_term_isVanishingOn (φ : ContDiffBump (0 : E)) {p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₂)] [Fact (1 ≤ p₂ / 2)] [ENNReal.HolderTriple p₂ p₂ (p₂ / 2)]
    (hp₂_top : p₂ ≠ ∞) {n₀ : ℕ} (hn₀ : φ.rOut ≤ 2 ^ n₀ * φ.rIn) (N : ℕ)
    (u v : Lp ℂ p₂ (volume : Measure E)) (uLP vLP : ℤ → Lp ℂ p₂ (volume : Measure E))
    (huLP : ∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ (u : 𝓢'(E, ℂ)) = uLP ℓ)
    (hvLP : ∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k (v : 𝓢'(E, ℂ)) = vLP k) (k : ℤ) :
    let M : ℕ := n₀ + 3
    let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
    let sumU := ∑ ℓ ∈ S.filter (· ≤ k - (M : ℤ) - 1), uLP ℓ
    Distribution.IsVanishingOn
      (𝓕 (mulLp (r := p₂ / 2) sumU (vLP k) : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
      (ball 0 (2 ^ (k - 2) * φ.rIn) ∪ (closedBall 0 (2 ^ (k + 1) * φ.rOut))ᶜ) := by
  intro M S sumU
  by_cases hk : -(N : ℤ) ≤ k - (M : ℤ) - 1
  · set m : ℤ := min (N : ℤ) (k - (M : ℤ) - 1)
    have hm_ge : -(N : ℤ) - 1 ≤ m := by omega
    have hm_le : m ≤ k - (M : ℤ) - 1 := min_le_right _ _
    set σ₁ : 𝓢(E, ℂ) := lowFreqSymbol φ m - lowFreqSymbol φ (-(N : ℤ) - 1)
    have hσ₁_eq : fourierMultiplierCLM ℂ σ₁ (u : 𝓢'(E, ℂ)) = sumU := by
      have h1 : fourierMultiplierCLM ℂ σ₁ (u : 𝓢'(E, ℂ)) =
          homLowFreqCutoff ℂ φ m (u : 𝓢'(E, ℂ)) -
            homLowFreqCutoff ℂ φ (-(N : ℤ) - 1) (u : 𝓢'(E, ℂ)) := by
        ext ψ
        have hsm : SchwartzMap.smulLeftCLM ℂ (σ₁ : E → ℂ) (𝓕⁻ ψ) =
            SchwartzMap.smulLeftCLM ℂ (lowFreqSymbol φ m : E → ℂ) (𝓕⁻ ψ) -
              SchwartzMap.smulLeftCLM ℂ (lowFreqSymbol φ (-(N : ℤ) - 1) : E → ℂ) (𝓕⁻ ψ) := by
          ext ξ
          simp only [SchwartzMap.smulLeftCLM_apply_apply σ₁.hasTemperateGrowth,
            SchwartzMap.smulLeftCLM_apply_apply (lowFreqSymbol φ _).hasTemperateGrowth,
            sub_apply, σ₁, smul_eq_mul, sub_mul]
        have hcoe (a : ℤ) :
            (lowFreqSymbol φ a : E → ℂ) = fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ) := rfl
        simp only [sub_apply, homLowFreqCutoff_eq_fourierMultiplierCLM, fourierMultiplierCLM_apply,
          TemperedDistribution.fourierInv_apply, TemperedDistribution.smulLeftCLM_apply_apply,
          hsm, map_sub, hcoe]
      simp only [sumU, S, filter_Icc_le_eq_Ioc N k M, Lp.toTemperedDistribution_sum, h1,
        ← sub_apply, ← sum_homLittlewoodPaleyBlock_Ioc (F := ℂ) φ hm_ge, sum_apply]
      exact Finset.sum_congr rfl fun ℓ _ ↦ huLP ℓ
    refine isVanishingOn_fourier_mul_of_fourierMultiplier hp₂_top σ₁ (blockSymbol φ k)
      hσ₁_eq (b := v) (by rw [← hvLP k, homLittlewoodPaleyBlock_apply]; rfl) fun ξ hξ t ↦ ?_
    by_cases ht : ‖t‖ < 2 ^ (k - (M : ℤ) - 1) * φ.rOut
    · by_cases hxt : 2 ^ (k - 1) * φ.rIn < ‖ξ - t‖ ∧ ‖ξ - t‖ < 2 ^ k * φ.rOut
      · exfalso
        have ht_le : ‖t‖ < 2 ^ (k - 3) * φ.rIn := ht.trans_le <|
          (zpow_mul_rOut_le φ hn₀ _).trans (mul_le_mul_of_nonneg_right
            (zpow_le_zpow_right₀ one_le_two (by dsimp only [M]; omega)) φ.rIn_pos.le)
        have hlo : 2 ^ (k - 2) * φ.rIn ≤ ‖ξ‖ := by
          have := norm_sub_le ξ t
          have : (2 : ℝ) ^ (k - 1) * φ.rIn = 4 * (2 ^ (k - 3) * φ.rIn) := by
            rw [show k - 1 = 2 + (k - 3) by omega, zpow_add₀ two_ne_zero]; norm_num; ring
          have : (2 : ℝ) ^ (k - 2) * φ.rIn = 2 * (2 ^ (k - 3) * φ.rIn) := by
            rw [show k - 2 = 1 + (k - 3) by omega, zpow_add₀ two_ne_zero]; norm_num; ring
          linarith [mul_pos (zpow_pos two_pos (k - 3)) φ.rIn_pos, hxt.1]
        have hhi : ‖ξ‖ < 2 ^ (k + 1) * φ.rOut := by
          have := norm_add_le t (ξ - t); rw [add_sub_cancel] at this
          have := mul_le_mul (zpow_le_zpow_right₀ one_le_two (show k - 3 ≤ k by omega))
            φ.rIn_lt_rOut.le φ.rIn_pos.le (zpow_nonneg zero_le_two k)
          rw [show (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k by rw [zpow_add_one₀ two_ne_zero, mul_comm]]
          linarith
        rcases hξ with hball | hcomp
        · rw [mem_ball_zero_iff] at hball; linarith
        · rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hcomp; linarith
      · rw [show blockSymbol φ k (ξ - t) = (φ.littlewoodPaley k (ξ - t) : ℂ) from rfl,
          (not_and_or.1 hxt).elim (fun h1 ↦ φ.littlewoodPaley_eq_zero_of_norm_le (not_lt.1 h1))
            (fun h2 ↦ φ.littlewoodPaley_eq_zero_of_le_norm (not_lt.1 h2)),
          Complex.ofReal_zero, mul_zero]
    · rw [not_lt] at ht
      have hsc (a : ℤ) (ha : a ≤ k - (M : ℤ) - 1) :
          φ.rOut ≤ ‖((2 : ℝ) ^ a)⁻¹ • t‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zpow_nonneg zero_le_two _)),
          inv_mul_eq_div, le_div_iff₀ (zpow_pos two_pos _), mul_comm]
        exact (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two ha)
          φ.rOut_pos.le).trans ht
      rw [show σ₁ t = (φ (((2 : ℝ) ^ m)⁻¹ • t) : ℂ) -
            (φ (((2 : ℝ) ^ (-(N : ℤ) - 1))⁻¹ • t) : ℂ) from rfl,
        φ.zero_of_le_dist (by simpa [dist_zero_right] using hsc m hm_le),
        φ.zero_of_le_dist (by simpa [dist_zero_right] using hsc (-(N : ℤ) - 1) (by omega)),
        sub_self, zero_mul]
  · have hterm0 : (mulLp (r := p₂ / 2) sumU (vLP k) : 𝓢'(E, ℂ)) = 0 := by
      have h0 : sumU = 0 := by
        dsimp only [sumU, S]; rw [filter_Icc_le_eq_empty N k M hk, Finset.sum_empty]
      rw [toTemperedDistribution_eq_of_ae_eq _ (0 : Lp ℂ (p₂ / 2) volume) ?_,
        Lp.toTemperedDistribution_zero]
      filter_upwards [coeFn_mulLp (r := p₂ / 2) sumU (vLP k), Lp.coeFn_zero ℂ (p₂ / 2) volume,
        show (sumU : E → ℂ) =ᵐ[volume] 0 from h0 ▸ Lp.coeFn_zero ℂ p₂ volume]
        with x x1 x2 x3; rw [x1, x2, x3]; simp
    intro ψ _; rw [TemperedDistribution.fourier_apply, hterm0, zero_apply]

private theorem paraproduct_block_eq_zero (φ : ContDiffBump (0 : E)) {p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₂)] [Fact (1 ≤ p₂ / 2)] [ENNReal.HolderTriple p₂ p₂ (p₂ / 2)]
    (hp₂_top : p₂ ≠ ∞) {n₀ : ℕ} (hn₀ : φ.rOut ≤ 2 ^ n₀ * φ.rIn) (N : ℕ)
    (u v : Lp ℂ p₂ (volume : Measure E)) (uLP vLP : ℤ → Lp ℂ p₂ (volume : Measure E))
    (huLP : ∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ (u : 𝓢'(E, ℂ)) = uLP ℓ)
    (hvLP : ∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k (v : 𝓢'(E, ℂ)) = vLP k) {j k : ℤ}
    (hjk : j + (n₀ + 3 : ℕ) ≤ k ∨ k + (n₀ + 3 : ℕ) ≤ j) :
    let M : ℕ := n₀ + 3; let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
    homLittlewoodPaleyBlock ℂ φ j
      (mulLp (r := p₂ / 2) (∑ ℓ ∈ S.filter (· ≤ k - (M : ℤ) - 1), uLP ℓ) (vLP k) :
        𝓢'(E, ℂ)) = 0 := by
  refine homLittlewoodPaleyBlock_eq_zero_of_isVanishingOn φ j
    (paraproduct_term_isVanishingOn φ hp₂_top hn₀ N u v uLP vLP huLP hvLP k)
    ((φ.tsupport_littlewoodPaley_subset j).trans fun ξ ⟨hlo, hhi⟩ ↦ ?_)
  rcases hjk with h1 | h2
  · left; rw [mem_ball_zero_iff]
    exact hhi.trans_lt <| (zpow_mul_rOut_le φ hn₀ j).trans_lt
      (mul_lt_mul_of_pos_right (zpow_lt_zpow_right₀ one_lt_two
        (by simp only [Nat.cast_add, Nat.cast_ofNat] at h1; omega)) φ.rIn_pos)
  · right; rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    exact (zpow_mul_rOut_le φ hn₀ (k + 1)).trans_lt ((mul_lt_mul_of_pos_right
      (zpow_lt_zpow_right₀ one_lt_two (by simp only [Nat.cast_add, Nat.cast_ofNat] at h2; omega))
      φ.rIn_pos).trans_le hlo)

private theorem paraproduct_sumU_top (φ : ContDiffBump (0 : E)) {p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₂)] (M N : ℕ) (u : Lp ℂ p₂ (volume : Measure E))
    (uLP : ℤ → Lp ℂ p₂ (volume : Measure E))
    (huLP : ∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ (u : 𝓢'(E, ℂ)) = uLP ℓ)
    {C_S : ℝ} (hC_S : 0 ≤ C_S) (hS_top : ∀ j : ℤ, ∀ f : Lp ℂ p₂ (volume : Measure E),
      ∃ g : Lp ℂ ∞ (volume : Measure E), homLowFreqCutoff ℂ φ j (f : 𝓢'(E, ℂ)) = g ∧
        ‖g‖ ≤ C_S *
          (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * p₂.toReal⁻¹ * j) * ‖f‖) (k : ℤ) :
    ∃ s_top : Lp ℂ ∞ (volume : Measure E),
      ((∑ ℓ ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≤ k - (M : ℤ) - 1), uLP ℓ :
          Lp ℂ p₂ (volume : Measure E)) : E → ℂ) =ᵐ[volume] (s_top : E → ℂ) ∧
        ‖s_top‖ ≤ 2 * C_S *
          (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) * p₂.toReal⁻¹ * k) * ‖u‖ := by
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  set sumU := ∑ ℓ ∈ S.filter (· ≤ k - (M : ℤ) - 1), uLP ℓ
  set β : ℝ := (Module.finrank ℝ E : ℝ) * p₂.toReal⁻¹
  have hβ_nn : 0 ≤ β := by positivity
  by_cases hk : -(N : ℤ) ≤ k - (M : ℤ) - 1
  · set m : ℤ := min (N : ℤ) (k - (M : ℤ) - 1); have hm_ge : -(N : ℤ) - 1 ≤ m := by omega
    obtain ⟨s₁_top, hs₁_top, hs₁_norm⟩ := hS_top m u
    obtain ⟨s₂_top, hs₂_top, hs₂_norm⟩ := hS_top (-(N : ℤ) - 1) u
    refine ⟨s₁_top - s₂_top, Lp.ae_eq_of_toTemperedDistribution_apply_eq sumU
      ((Lp.memLp (s₁_top - s₂_top)).locallyIntegrable Fact.out) fun ψ ↦ ?_, ?_⟩
    · have hIoc : S.filter (· ≤ k - (M : ℤ) - 1) = Finset.Ioc (-(N : ℤ) - 1) m :=
        filter_Icc_le_eq_Ioc N k M
      rw [show (sumU : 𝓢'(E, ℂ)) =
            ((s₁_top - s₂_top : Lp ℂ ∞ volume) : 𝓢'(E, ℂ)) by
          simp only [sumU, hIoc, Lp.toTemperedDistribution_sum, ← huLP,
            ← sum_apply, sum_homLittlewoodPaleyBlock_Ioc φ hm_ge, sub_apply, hs₁_top, hs₂_top,
            Lp.toTemperedDistribution_sub], Lp.toTemperedDistribution_apply]
    · have hpow {a : ℤ} (ha : a ≤ k) : (2 : ℝ) ^ (β * a) ≤ (2 : ℝ) ^ (β * k) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_left (by exact_mod_cast ha) hβ_nn)
      have h1 := hs₁_norm.trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpow (by omega)) hC_S) (norm_nonneg _)
      have h2 := hs₂_norm.trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpow (by omega)) hC_S) (norm_nonneg _)
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  · refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
    rw [show sumU = 0 from by
      dsimp only [sumU, S]; rw [filter_Icc_le_eq_empty N k M hk, Finset.sum_empty]]
    exact (Lp.coeFn_zero ℂ p₂ volume).trans (Lp.coeFn_zero ℂ ∞ volume).symm

/-- **Paraproduct piece estimate (`T_u v`).** -/
private theorem exists_paraproduct_partialSum_bound (φ : ContDiffBump (0 : E))
    (s₁ : ℝ) {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    [Fact (1 ≤ p₂ / 2)] [ENNReal.HolderTriple p₂ p₂ (p₂ / 2)] (hp₂_top : p₂ ≠ ∞) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (N : ℕ) (u v : Lp ℂ p₂ (volume : Measure E)),
        (v : 𝓢'(E, ℂ)).MemHomBesov φ s₁ p₁ q →
        let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
        ∀ (uLP vLP : ℤ → Lp ℂ p₂ (volume : Measure E)),
          (∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ (u : 𝓢'(E, ℂ)) = uLP ℓ) →
          (∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k (v : 𝓢'(E, ℂ)) = vLP k) →
          let T : Lp ℂ (p₂ / 2) (volume : Measure E) := ∑ k ∈ S,
            mulLp (r := p₂ / 2) (∑ ℓ ∈ S.filter (· ≤ k - (M : ℤ) - 1), uLP ℓ) (vLP k)
          (T : 𝓢'(E, ℂ)).MemHomBesov φ
              (s₁ - (Module.finrank ℝ E : ℝ) / p₂.toReal) p₁ q ∧
            homBesovSeminorm φ
                (s₁ - (Module.finrank ℝ E : ℝ) / p₂.toReal) p₁ q (T : 𝓢'(E, ℂ)) ≤
              C * ‖u‖ * homBesovSeminorm φ s₁ p₁ q (v : 𝓢'(E, ℂ)) := by
  obtain ⟨n₀, hn₀⟩ := exists_overlap_radii φ
  let M : ℕ := n₀ + 3; let L₀ : ℕ := n₀ + 3
  obtain ⟨C_S, hC_S, hS_top⟩ :=
    exists_homLowFreqCutoff_eq_and_norm_top_le_of_lp (F := ℂ) φ (p := p₂)
  obtain ⟨C_LP, hC_LP, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := ℂ) φ
  set dim : ℝ := (Module.finrank ℝ E : ℝ); set s := s₁ - dim / p₂.toReal
  set β := dim * p₂.toReal⁻¹; set K := C_LP * (2 * C_S) * (2 : ℝ) ^ (|s| * L₀)
  refine ⟨M, K * (2 * L₀ + 1), by positivity, fun {q} _ N u v hv uLP vLP huLP hvLP ↦ ?_⟩
  set S := Finset.Icc (-(N : ℤ)) N
  set sumU := fun k ↦ ∑ ℓ ∈ S.filter (· ≤ k - (M : ℤ) - 1), uLP ℓ
  set term := fun k ↦ mulLp (r := p₂ / 2) (sumU k) (vLP k); set T := ∑ k ∈ S, term k
  obtain ⟨g, hg, hmem_v⟩ := memHomBesov_iff.1 hv
  have hvg_ae (k : ℤ) : (vLP k : E → ℂ) =ᵐ[volume] (g k : E → ℂ) :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq (vLP k)
      ((Lp.memLp (g k)).locallyIntegrable Fact.out) fun ψ ↦ by
        rw [← hvLP k, hg k, Lp.toTemperedDistribution_apply]
  choose s_top hs_top_ae hs_top_norm using paraproduct_sumU_top φ M N u uLP huLP hC_S hS_top
  let _ : ENNReal.HolderTriple ∞ p₁ p₁ := ⟨by simp⟩
  have hterm_eq_p1 (k : ℤ) :
      (term k : 𝓢'(E, ℂ)) = (mulLp (r := p₁) (s_top k) (g k) : 𝓢'(E, ℂ)) :=
    toTemperedDistribution_eq_of_ae_eq (term k) (mulLp (r := p₁) (s_top k) (g k)) <| by
      filter_upwards [coeFn_mulLp (r := p₂ / 2) (sumU k) (vLP k),
        coeFn_mulLp (r := p₁) (s_top k) (g k), hs_top_ae k, hvg_ae k] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4]
  choose w hw hwn using fun (j k : ℤ) ↦ hLP (p := p₁) j (mulLp (r := p₁) (s_top k) (g k))
  set f' := fun j : ℤ ↦ ∑ k ∈ S.filter (fun k ↦ j - L₀ ≤ k ∧ k ≤ j + L₀), w j k
  have hf' (j : ℤ) : homLittlewoodPaleyBlock ℂ φ j (T : 𝓢'(E, ℂ)) = f' j := by
    simp only [T, Lp.toTemperedDistribution_sum, map_sum]
    have hzero : ∀ k ∈ S, k ∉ S.filter (fun k ↦ j - L₀ ≤ k ∧ k ≤ j + L₀) →
        homLittlewoodPaleyBlock ℂ φ j (term k : 𝓢'(E, ℂ)) = 0 := fun k hk hnot ↦ by
      simp only [Finset.mem_filter, hk, true_and, not_and_or, not_le] at hnot
      exact paraproduct_block_eq_zero φ hp₂_top hn₀ N u v uLP vLP huLP hvLP
        (hnot.elim (fun h ↦ Or.inr (by omega)) (fun h ↦ Or.inl (by omega)))
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
    simp only [f', Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hterm_eq_p1 k, hw j k]
  have hle (j : ℤ) : (2 : ℝ) ^ (s * j) * ‖f' j‖ ≤ (K * ‖u‖) *
      ∑ d ∈ Finset.Icc (-(L₀ : ℤ)) L₀,
        (2 : ℝ) ^ (s₁ * ((j + d : ℤ) : ℝ)) * ‖g (j + d)‖ := by
    have h1 : (2 : ℝ) ^ (s * j) * ‖f' j‖ ≤
        ∑ d ∈ Finset.Icc (-(L₀ : ℤ)) L₀, (2 : ℝ) ^ (s * j) * ‖w j (j + d)‖ := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_Icc.2
        (Finset.mem_filter.1 hk).2) fun _ _ _ ↦ by positivity).trans_eq (Finset.sum_bij
        (fun k _ ↦ k - j) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun d hd ↦ ⟨j + d, by rw [Finset.mem_Icc] at hd ⊢; omega, by omega⟩)
        fun k _ ↦ by rw [add_sub_cancel])
    refine h1.trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hpow : (2 : ℝ) ^ (s * j) ≤
        (2 : ℝ) ^ (|s| * L₀) * (2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ)) :=
      Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two s (abs_sub_le_iff.2
        ⟨by rw [sub_le_iff_le_add]; exact_mod_cast (show j ≤ (L₀ : ℤ) + (j + d) by omega),
         by rw [sub_le_iff_le_add]; exact_mod_cast (show j + d ≤ (L₀ : ℤ) + j by omega)⟩)
    have hwk := (hwn j (j + d)).trans (mul_le_mul_of_nonneg_left ((norm_mulLp_le (s_top (j + d))
      (g (j + d))).trans (mul_le_mul_of_nonneg_right (hs_top_norm (j + d))
        (norm_nonneg _))) hC_LP)
    have hs_split :
        (2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ)) * (2 : ℝ) ^ (β * ((j + d : ℤ) : ℝ)) =
          (2 : ℝ) ^ (s₁ * ((j + d : ℤ) : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; simp only [s, β, div_eq_mul_inv]; ring
    exact (mul_le_mul hpow hwk (norm_nonneg _) (by positivity)).trans_eq <| by
      rw [show (2 : ℝ) ^ (|s| * L₀) * (2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ)) *
          (C_LP * (2 * C_S * (2 : ℝ) ^ (β * (j + d : ℤ)) * ‖u‖ * ‖g (j + d)‖)) =
          K * ‖u‖ * ((2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ)) *
            (2 : ℝ) ^ (β * ((j + d : ℤ) : ℝ)) * ‖g (j + d)‖) by simp only [K]; ring, hs_split]
  set W : ℤ → lp (fun _ : ℤ ↦ ℝ) q := fun d ↦
    ⟨fun j ↦ (2 : ℝ) ^ (s₁ * ((j + d : ℤ) : ℝ)) * ‖g (j + d)‖, by
      change Memℓp _ q; simpa only [Set.indicator_univ, Function.comp_def] using
        hmem_v.indicator_comp (g := fun j : ℤ ↦ j + d) (s := Set.univ)
          fun _ _ _ _ h ↦ by dsimp only at h; omega⟩
  set w_sum := ∑ d ∈ Finset.Icc (-(L₀ : ℤ)) L₀, W d
  obtain ⟨hmem_T, hsem_T⟩ := memHomBesov_and_seminorm_le_of_weighted_le hf'
    (w := (K * ‖u‖) • w_sum)
    (fun j ↦ by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, w_sum, lp.coeFn_sum,
      Finset.sum_apply, W]; positivity)
    (fun j ↦ (hle j).trans_eq (by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      w_sum, lp.coeFn_sum, Finset.sum_apply, W]))
  refine ⟨hmem_T, hsem_T.trans ?_⟩
  have hW_norm (d : ℤ) : ‖W d‖ ≤ homBesovSeminorm φ s₁ p₁ q (v : 𝓢'(E, ℂ)) := by
    rw [← lp_norm_weighted_eq_homBesovSeminorm hg hmem_v]
    exact lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ) (g := fun j : ℤ ↦ j + d)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      fun _ ↦ by simp only [Set.indicator_univ, Function.comp_apply]; rfl
  have hcard : (Finset.Icc (-(L₀ : ℤ)) L₀).card = 2 * L₀ + 1 := by rw [Int.card_Icc]; omega
  exact (show ‖(K * ‖u‖) • w_sum‖ = K * ‖u‖ * ‖w_sum‖ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]).trans_le <|
    (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ hW_norm d))
      (by positivity)).trans_eq <| by rw [Finset.sum_const, nsmul_eq_mul, hcard]; push_cast; ring

private theorem remainder_term_isVanishingOn (φ : ContDiffBump (0 : E)) {p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₂)] [Fact (1 ≤ p₂ / 2)] [ENNReal.HolderTriple p₂ p₂ (p₂ / 2)]
    (hp₂_top : p₂ ≠ ∞) (M : ℕ) (u v : Lp ℂ p₂ (volume : Measure E))
    (uLP vLP : ℤ → Lp ℂ p₂ (volume : Measure E))
    (huLP : ∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k (u : 𝓢'(E, ℂ)) = uLP k)
    (hvLP : ∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ (v : 𝓢'(E, ℂ)) = vLP ℓ)
    {k ℓ : ℤ} (hℓ : ℓ ≤ k + (M : ℤ)) :
    Distribution.IsVanishingOn (𝓕 (mulLp (r := p₂ / 2) (uLP k) (vLP ℓ) : 𝓢'(E, ℂ)) :
        𝓢'(E, ℂ)) (closedBall 0 (2 ^ (k + (M : ℤ) + 1) * φ.rOut))ᶜ := by
  refine isVanishingOn_fourier_mul_of_fourierMultiplier hp₂_top
    (blockSymbol φ k) (blockSymbol φ ℓ)
    (a := u) (b := v) (by rw [← huLP k, homLittlewoodPaleyBlock_apply]; rfl)
    (by rw [← hvLP ℓ, homLittlewoodPaleyBlock_apply]; rfl) fun ξ hξ t ↦ ?_
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hξ
  by_cases ht : ‖t‖ < 2 ^ k * φ.rOut
  · by_cases hxt : ‖ξ - t‖ < 2 ^ ℓ * φ.rOut
    · exfalso
      have := norm_add_le t (ξ - t); rw [add_sub_cancel] at this
      have := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hℓ) φ.rOut_pos.le
      have := mul_le_mul_of_nonneg_right
        (zpow_le_zpow_right₀ one_le_two (show k ≤ k + (M : ℤ) by omega)) φ.rOut_pos.le
      rw [show (2 : ℝ) ^ (k + (M : ℤ) + 1) = 2 * 2 ^ (k + (M : ℤ)) by
        rw [zpow_add_one₀ two_ne_zero, mul_comm]] at hξ; linarith
    · rw [show blockSymbol φ ℓ (ξ - t) = (φ.littlewoodPaley ℓ (ξ - t) : ℂ) from rfl,
        φ.littlewoodPaley_eq_zero_of_le_norm (not_lt.1 hxt), Complex.ofReal_zero, mul_zero]
  · rw [show blockSymbol φ k t = (φ.littlewoodPaley k t : ℂ) from rfl,
      φ.littlewoodPaley_eq_zero_of_le_norm (not_lt.1 ht), Complex.ofReal_zero, zero_mul]

private theorem remainder_block_eq_zero (φ : ContDiffBump (0 : E)) {p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₂)] [Fact (1 ≤ p₂ / 2)] [ENNReal.HolderTriple p₂ p₂ (p₂ / 2)]
    (hp₂_top : p₂ ≠ ∞) {n₀ : ℕ} (hn₀ : φ.rOut ≤ 2 ^ n₀ * φ.rIn) (M : ℕ)
    (u v : Lp ℂ p₂ (volume : Measure E)) (uLP vLP : ℤ → Lp ℂ p₂ (volume : Measure E))
    (huLP : ∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k (u : 𝓢'(E, ℂ)) = uLP k)
    (hvLP : ∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ (v : 𝓢'(E, ℂ)) = vLP ℓ)
    {j k ℓ : ℤ} (hℓ : ℓ ≤ k + (M : ℤ)) (hjk : k + (M + n₀ + 3 : ℕ) ≤ j) :
    homLittlewoodPaleyBlock ℂ φ j
      (mulLp (r := p₂ / 2) (uLP k) (vLP ℓ) : 𝓢'(E, ℂ)) = 0 := by
  refine homLittlewoodPaleyBlock_eq_zero_of_isVanishingOn φ j
    (remainder_term_isVanishingOn φ hp₂_top M u v uLP vLP huLP hvLP hℓ)
    ((φ.tsupport_littlewoodPaley_subset j).trans fun ξ ⟨hlo, _⟩ ↦ ?_)
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
  exact (zpow_mul_rOut_le φ hn₀ (k + (M : ℤ) + 1)).trans_lt ((mul_lt_mul_of_pos_right
    (zpow_lt_zpow_right₀ one_lt_two (by simp only [Nat.cast_add, Nat.cast_ofNat] at hjk; omega))
    φ.rIn_pos).trans_le hlo)

/-- **Remainder estimate (`R(u_N, v_N)`).** -/
private theorem exists_remainder_partialSum_bound (φ : ContDiffBump (0 : E))
    {s₁ : ℝ} (hs₁ : 0 < s₁) {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    [Fact (1 ≤ p₂ / 2)] [ENNReal.HolderTriple p₂ p₂ (p₂ / 2)] (hp₂_ge : 2 ≤ p₂)
    (hp₂_top : p₂ ≠ ∞) (hp₁₂ : p₁.toReal⁻¹ + p₂.toReal⁻¹ ≤ 1) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (N : ℕ) (u v : Lp ℂ p₂ (volume : Measure E)),
        (u : 𝓢'(E, ℂ)).MemHomBesov φ s₁ p₁ q →
        let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
        ∀ (uLP vLP : ℤ → Lp ℂ p₂ (volume : Measure E)),
          (∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k (u : 𝓢'(E, ℂ)) = uLP k) →
          (∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ (v : 𝓢'(E, ℂ)) = vLP ℓ) →
          let R : Lp ℂ (p₂ / 2) (volume : Measure E) := ∑ k ∈ S,
            ∑ ℓ ∈ S.filter (fun ℓ ↦ k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ)),
              mulLp (r := p₂ / 2) (uLP k) (vLP ℓ)
          (R : 𝓢'(E, ℂ)).MemHomBesov φ
              (s₁ - (Module.finrank ℝ E : ℝ) / p₂.toReal) p₁ q ∧
            homBesovSeminorm φ
                (s₁ - (Module.finrank ℝ E : ℝ) / p₂.toReal) p₁ q (R : 𝓢'(E, ℂ)) ≤
              C * homBesovSeminorm φ s₁ p₁ q (u : 𝓢'(E, ℂ)) * ‖v‖ := by
  set r : ℝ≥0∞ := (p₁⁻¹ + p₂⁻¹)⁻¹
  have hp₁_t : p₁⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'
  have hp₂_t : p₂⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_two.trans_le hp₂_ge).ne'
  have hsum_inv : (p₁⁻¹ + p₂⁻¹).toReal = p₁.toReal⁻¹ + p₂.toReal⁻¹ := by
    rw [ENNReal.toReal_add hp₁_t hp₂_t, ENNReal.toReal_inv, ENNReal.toReal_inv]
  let _ : Fact (1 ≤ r) := ⟨ENNReal.one_le_inv.2 <| by
    rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hp₁_t, hp₂_t⟩),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hsum_inv ▸ hp₁₂)⟩
  let _ : ENNReal.HolderTriple p₁ p₂ r := ⟨by simp [r]⟩
  set dim : ℝ := (Module.finrank ℝ E : ℝ)
  have hr_exp : dim * (r.toReal⁻¹ - p₁.toReal⁻¹) = dim / p₂.toReal := by
    rw [← ENNReal.toReal_inv, inv_inv, hsum_inv, add_sub_cancel_left, div_eq_mul_inv]
  obtain ⟨n₀, hn₀⟩ := exists_overlap_radii φ; let L_R : ℕ := M + n₀ + 3
  obtain ⟨C_B, hC_B, hB⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := ℂ) φ
    (p := r) (r := p₁) (ENNReal.inv_le_inv.1 (by simp [r]))
  obtain ⟨C_L, hC_L, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := ℂ) φ
  set K : ℝ := C_B * C_L * C_L; set s : ℝ := s₁ - dim / p₂.toReal
  set c : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (s₁ * (L_R : ℝ)) * ((2 : ℝ) ^ (-s₁)) ^ n
  have hc_sum : Summable c := (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hs₁))).mul_left _
  set C_tot : ℝ := (2 * (M : ℝ) + 1) * K * (∑' n : ℕ, c n)
  refine ⟨C_tot, mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity),
    fun {q} _ N u v hu uLP vLP huLP hvLP ↦ ?_⟩
  set S := Finset.Icc (-(N : ℤ)) N
  set J := fun k : ℤ ↦ S.filter (fun ℓ ↦ k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ))
  set term := fun k ℓ : ℤ ↦ mulLp (r := p₂ / 2) (uLP k) (vLP ℓ)
  set R := ∑ k ∈ S, ∑ ℓ ∈ J k, term k ℓ
  obtain ⟨f, hf, hmem_u⟩ := memHomBesov_iff.1 hu
  have huf_ae (k : ℤ) : (uLP k : E → ℂ) =ᵐ[volume] (f k : E → ℂ) :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq (uLP k)
      ((Lp.memLp (f k)).locallyIntegrable Fact.out) fun ψ ↦ by
        rw [← huLP k, hf k, Lp.toTemperedDistribution_apply]
  have hv_norm (ℓ : ℤ) : ‖vLP ℓ‖ ≤ C_L * ‖v‖ := by
    obtain ⟨w, hw, hwn⟩ := hLP (p := p₂) ℓ v
    exact (LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot (by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, ← hvLP ℓ,
        hw]) : vLP ℓ = w) ▸ hwn
  have hterm_eq_r (k ℓ : ℤ) :
      (term k ℓ : 𝓢'(E, ℂ)) = (mulLp (r := r) (f k) (vLP ℓ) : 𝓢'(E, ℂ)) :=
    toTemperedDistribution_eq_of_ae_eq (term k ℓ) (mulLp (r := r) (f k) (vLP ℓ)) <| by
      filter_upwards [coeFn_mulLp (r := p₂ / 2) (uLP k) (vLP ℓ),
        coeFn_mulLp (r := r) (f k) (vLP ℓ), huf_ae k] with x h1 h2 h3; rw [h1, h2, h3]
  choose w_r hw_r hwn_r using
    fun (j k ℓ : ℤ) ↦ hLP (p := r) j (mulLp (r := r) (f k) (vLP ℓ))
  choose w_p1 hw_p1 hwn_p1 using fun (j k ℓ : ℤ) ↦
    hB j (term k ℓ : 𝓢'(E, ℂ)) (w_r j k ℓ) (by rw [hterm_eq_r k ℓ, hw_r j k ℓ])
  set f' : ℤ → Lp ℂ p₁ (volume : Measure E) :=
    fun j ↦ ∑ k ∈ S.filter (fun k ↦ j - (L_R : ℤ) < k), ∑ ℓ ∈ J k, w_p1 j k ℓ
  have hf' (j : ℤ) : homLittlewoodPaleyBlock ℂ φ j (R : 𝓢'(E, ℂ)) = f' j := by
    simp only [R, Lp.toTemperedDistribution_sum, map_sum]
    have hzero : ∀ k ∈ S, k ∉ S.filter (fun k ↦ j - (L_R : ℤ) < k) →
        ∑ ℓ ∈ J k, homLittlewoodPaleyBlock ℂ φ j (term k ℓ : 𝓢'(E, ℂ)) = 0 :=
      fun k hk hnot ↦ Finset.sum_eq_zero fun ℓ hℓ ↦
        remainder_block_eq_zero φ hp₂_top hn₀ M u v uLP vLP huLP hvLP
          (Finset.mem_filter.1 hℓ).2.2
          (by simp only [Finset.mem_filter, hk, true_and, not_lt] at hnot; omega)
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
    simp only [f', Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ hw_p1 j k ℓ
  have hw_p1_le (j k ℓ : ℤ) : (2 : ℝ) ^ (s * j) * ‖w_p1 j k ℓ‖ ≤
      K * ‖v‖ * ((2 : ℝ) ^ (s₁ * ((j - k : ℤ) : ℝ)) * ((2 : ℝ) ^ (s₁ * k) * ‖f k‖)) := by
    have hnorm := (hr_exp ▸ hwn_p1 j k ℓ).trans <| mul_le_mul_of_nonneg_left
      ((hwn_r j k ℓ).trans (mul_le_mul_of_nonneg_left ((norm_mulLp_le (f k) (vLP ℓ)).trans
        (mul_le_mul_of_nonneg_left (hv_norm ℓ) (norm_nonneg _))) hC_L)) (by positivity)
    have hs_split : (2 : ℝ) ^ (s * j) * (2 : ℝ) ^ (dim / p₂.toReal * j) =
        (2 : ℝ) ^ (s₁ * ((j - k : ℤ) : ℝ)) * (2 : ℝ) ^ (s₁ * k) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1
      simp only [s]; push_cast; ring
    exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq <| by
      rw [show (2 : ℝ) ^ (s * j) * (C_B * (2 : ℝ) ^ (dim / p₂.toReal * j) *
          (C_L * (‖f k‖ * (C_L * ‖v‖)))) = K * ‖v‖ * (((2 : ℝ) ^ (s * j) *
          (2 : ℝ) ^ (dim / p₂.toReal * j)) * ‖f k‖) by simp only [K]; ring, hs_split]; ring
  set a_u : lp (fun _ : ℤ ↦ ℝ) q := ⟨fun k ↦ (2 : ℝ) ^ (s₁ * k) * ‖f k‖, hmem_u⟩
  set w_seq : ℤ → ℝ := fun j ↦ (2 : ℝ) ^ (s * j) * ‖f' j‖
  have hM_card (k : ℤ) : ((J k).card : ℝ) ≤ 2 * (M : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card (fun ℓ hℓ ↦ Finset.mem_Icc.2
      (Finset.mem_filter.1 hℓ).2)).trans_eq (by rw [Int.card_Icc]; omega)
  set d : ℕ → ℝ := fun n ↦ ((2 * (M : ℝ) + 1) * K * ‖v‖) * c n
  have hw_conv (j : ℤ) : ∃ F_j : Finset ℕ,
      w_seq j ≤ ∑ n ∈ F_j, d n * a_u (j + -(L_R : ℤ) + (n : ℤ)) := by
    set K_j := S.filter (fun k ↦ j - (L_R : ℤ) < k)
    refine ⟨K_j.image (fun k ↦ (k - (j - (L_R : ℤ))).toNat), ?_⟩
    have h1 : w_seq j ≤ (2 * (M : ℝ) + 1) * (K * ‖v‖) *
        ∑ k ∈ K_j, (2 : ℝ) ^ (s₁ * ((j - k : ℤ) : ℝ)) * a_u k := by
      calc
        w_seq j ≤ (2 : ℝ) ^ (s * j) * ∑ k ∈ K_j, ∑ ℓ ∈ J k, ‖w_p1 j k ℓ‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _)) (by positivity)
        _ = ∑ k ∈ K_j, ∑ ℓ ∈ J k, (2 : ℝ) ^ (s * j) * ‖w_p1 j k ℓ‖ := by
          simp_rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ K_j, ∑ ℓ ∈ J k,
            K * ‖v‖ * ((2 : ℝ) ^ (s₁ * ((j - k : ℤ) : ℝ)) * a_u k) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun ℓ _ ↦ ?_
          simpa only [a_u] using hw_p1_le j k ℓ
        _ = ∑ k ∈ K_j,
            ((J k).card : ℝ) * (K * ‖v‖ * ((2 : ℝ) ^ (s₁ * ((j - k : ℤ) : ℝ)) * a_u k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ K_j,
            (2 * (M : ℝ) + 1) * (K * ‖v‖ * ((2 : ℝ) ^ (s₁ * ((j - k : ℤ) : ℝ)) * a_u k)) := by
          refine Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (hM_card k) (by dsimp only [a_u]; positivity)
        _ = (2 * (M : ℝ) + 1) * (K * ‖v‖) *
            ∑ k ∈ K_j, (2 : ℝ) ^ (s₁ * ((j - k : ℤ) : ℝ)) * a_u k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hbij : ∑ k ∈ K_j, (2 : ℝ) ^ (s₁ * ((j - k : ℤ) : ℝ)) * a_u k =
        ∑ n ∈ K_j.image (fun k ↦ (k - (j - (L_R : ℤ))).toNat),
          c n * a_u (j + -(L_R : ℤ) + (n : ℤ)) :=
      Finset.sum_bij (fun k _ ↦ (k - (j - (L_R : ℤ))).toNat)
        (fun k hk ↦ Finset.mem_image_of_mem _ hk) (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := (Finset.mem_filter.1 hk₁).2; have := (Finset.mem_filter.1 hk₂).2; omega)
        (fun n hn ↦ by obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn; exact ⟨k, hk, rfl⟩)
        fun k hk ↦ by
          have hk' : j - (L_R : ℤ) < k := (Finset.mem_filter.1 hk).2
          have hkeq : k = j + -(L_R : ℤ) + ((k - (j - (L_R : ℤ))).toNat : ℤ) := by omega
          have hexp : (2 : ℝ) ^ (s₁ * ((j - k : ℤ) : ℝ)) =
              c (k - (j - (L_R : ℤ))).toNat := by
            simp only [c, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_add two_pos]
            congr 1
            have hnat : ((k - (j - (L_R : ℤ))).toNat : ℝ) = ((k - j + (L_R : ℤ) : ℤ) : ℝ) := by
              exact_mod_cast (by omega : ((k - (j - (L_R : ℤ))).toNat : ℤ) = k - j + (L_R : ℤ))
            rw [hnat]; push_cast; ring
          rw [hexp]; exact congrArg (c (k - (j - (L_R : ℤ))).toNat * a_u ·) hkeq
    exact h1.trans_eq (by
      rw [hbij, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by simp only [d]; ring)
  obtain ⟨hw_mem, hw_norm⟩ := lp_norm_conv_nat_le a_u (fun _ ↦ by positivity)
    (fun _ ↦ by positivity) (hc_sum.mul_left _) (-(L_R : ℤ)) (fun _ ↦ by positivity) hw_conv
  obtain ⟨hmem_R, hsem_R⟩ := memHomBesov_and_seminorm_le_of_weighted_le hf'
    (w := ⟨w_seq, hw_mem⟩) (fun _ ↦ by positivity) (fun _ ↦ le_rfl)
  refine ⟨hmem_R, hsem_R.trans (hw_norm.trans_eq ?_)⟩
  rw [tsum_mul_left, lp_norm_weighted_eq_homBesovSeminorm hf hmem_u]
  simp only [C_tot]; ring

private theorem coeFn_finset_sum_lp {ι : Type*} {r : ℝ≥0∞} (t : Finset ι)
    (f : ι → Lp ℂ r (volume : Measure E)) :
    ((∑ i ∈ t, f i : Lp ℂ r (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun x ↦ ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ r volume
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih]

private theorem coeFn_paraproduct_lp (S : Finset ℤ) (P : ℤ → ℤ → Prop)
    [∀ k, DecidablePred (P k)] {p₂ : ℝ≥0∞}
    [ENNReal.HolderTriple p₂ p₂ (p₂ / 2)] (a b : ℤ → Lp ℂ p₂ (volume : Measure E)) :
    ((∑ k ∈ S, mulLp (r := p₂ / 2) (∑ ℓ ∈ S.filter (P k), a ℓ) (b k) :
        Lp ℂ (p₂ / 2) volume) : E → ℂ) =ᵐ[volume]
      fun x ↦ ∑ k ∈ S, (∑ ℓ ∈ S.filter (P k), a ℓ x) * b k x := by
  filter_upwards [coeFn_finset_sum_lp S
      (fun k ↦ mulLp (r := p₂ / 2) (∑ ℓ ∈ S.filter (P k), a ℓ) (b k)),
    (Finset.eventually_all S).2 fun k _ ↦
      coeFn_mulLp (r := p₂ / 2) (∑ ℓ ∈ S.filter (P k), a ℓ) (b k),
    (Finset.eventually_all S).2 fun k _ ↦ coeFn_finset_sum_lp (S.filter (P k)) a] with x h1 h2 h3
  rw [h1]; exact Finset.sum_congr rfl fun k hk ↦ by rw [h2 k hk, h3 k hk]

private theorem coeFn_remainder_lp (S : Finset ℤ) (P : ℤ → ℤ → Prop)
    [∀ k, DecidablePred (P k)] {p₂ : ℝ≥0∞}
    [ENNReal.HolderTriple p₂ p₂ (p₂ / 2)] (a b : ℤ → Lp ℂ p₂ (volume : Measure E)) :
    ((∑ k ∈ S, ∑ ℓ ∈ S.filter (P k), mulLp (r := p₂ / 2) (a k) (b ℓ) :
        Lp ℂ (p₂ / 2) volume) : E → ℂ) =ᵐ[volume]
      fun x ↦ ∑ k ∈ S, ∑ ℓ ∈ S.filter (P k), a k x * b ℓ x := by
  filter_upwards [coeFn_finset_sum_lp S
      (fun k ↦ ∑ ℓ ∈ S.filter (P k), mulLp (r := p₂ / 2) (a k) (b ℓ)),
    (Finset.eventually_all S).2 fun k _ ↦
      coeFn_finset_sum_lp (S.filter (P k)) (fun ℓ ↦ mulLp (r := p₂ / 2) (a k) (b ℓ)),
    (Finset.eventually_all S).2 fun k _ ↦ (Finset.eventually_all (S.filter (P k))).2 fun ℓ _ ↦
      coeFn_mulLp (r := p₂ / 2) (a k) (b ℓ)] with x h1 h2 h3
  rw [h1]; exact Finset.sum_congr rfl fun k hk ↦ by
    rw [h2 k hk]; exact Finset.sum_congr rfl fun ℓ hℓ ↦ h3 k hk ℓ hℓ

end BonyHelpers

/-! ### Bony paraproduct estimate and Gaussian positive witness -/

section ProductEstimate

/-- **Bony paraproduct / homogeneous Besov product estimate:** for `[Nontrivial E]`, `0 < s₁`,
`1 ≤ p₁ ≤ ∞`, `2 ≤ p₂ < ∞`, `1 / p₁ + 1 / p₂ ≤ 1`, and `s = s₁ - dim E / p₂`, there exists
`C > 0` depending only on `E`, `φ`, `s₁`, `p₁`, `p₂` (independent of `q`, `u`, `v`) such that
for all `1 ≤ q ≤ ∞` and `u, v ∈ L^{p₂}(E; ℂ) ∩ \dot{B}^{s₁}_{p₁,q}(E; ℂ)`, `u * v` lies in
`L^{p₂/2}(E; ℂ) ∩ \dot{B}^s_{p₁,q}(E; ℂ)` with
`‖u * v‖_{\dot{B}^s} ≤ C * (‖u‖_{\dot{B}} ‖v‖ + ‖u‖ ‖v‖_{\dot{B}})`. -/
theorem exists_memHomBesov_mul_le [Nontrivial E] (φ : ContDiffBump (0 : E)) {s₁ : ℝ}
    (hs₁ : 0 < s₁) {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] (hp₂_ge : 2 ≤ p₂)
    (hp₂_top : p₂ ≠ ∞) (hp₁₂ : p₁.toReal⁻¹ + p₂.toReal⁻¹ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      let _ : Fact (1 ≤ p₂) := ⟨one_le_two.trans hp₂_ge⟩
      let _ : Fact (1 ≤ p₂ / 2) := ⟨by
        rwa [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]⟩
      ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (u v : Lp ℂ p₂ (volume : Measure E)),
        (u : 𝓢'(E, ℂ)).MemHomBesov φ s₁ p₁ q →
        (v : 𝓢'(E, ℂ)).MemHomBesov φ s₁ p₁ q →
        ∃ prod : Lp ℂ (p₂ / 2) (volume : Measure E),
          (prod : E → ℂ) =ᵐ[volume] (fun x ↦ u x * v x) ∧
          (prod : 𝓢'(E, ℂ)).MemHomBesov φ
            (s₁ - (Module.finrank ℝ E : ℝ) / p₂.toReal) p₁ q ∧
          homBesovSeminorm φ
              (s₁ - (Module.finrank ℝ E : ℝ) / p₂.toReal) p₁ q (prod : 𝓢'(E, ℂ)) ≤
            C * (homBesovSeminorm φ s₁ p₁ q (u : 𝓢'(E, ℂ)) * ‖v‖ +
              ‖u‖ * homBesovSeminorm φ s₁ p₁ q (v : 𝓢'(E, ℂ))) := by
  let _ : Fact (1 ≤ p₂) := ⟨one_le_two.trans hp₂_ge⟩
  let _ : Fact (1 ≤ p₂ / 2) := ⟨by
    rwa [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]⟩
  let _ : ENNReal.HolderTriple p₂ p₂ (p₂ / 2) := holderTriple_half
  obtain ⟨M, C_T, hC_T, hT⟩ :=
    exists_paraproduct_partialSum_bound φ s₁ (p₁ := p₁) (p₂ := p₂) hp₂_top
  obtain ⟨C_R, hC_R, hR⟩ := exists_remainder_partialSum_bound φ hs₁
    (p₁ := p₁) (p₂ := p₂) hp₂_ge hp₂_top hp₁₂ M
  set C_tot : ℝ := C_T + C_R + 1
  refine ⟨C_tot, by positivity, fun {q} _ u v hu hv ↦ ?_⟩
  set s := s₁ - (Module.finrank ℝ E : ℝ) / p₂.toReal; set prod := mulLp (r := p₂ / 2) u v
  refine ⟨prod, coeFn_mulLp (r := p₂ / 2) u v, ?_⟩
  obtain ⟨_, _, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := ℂ) φ
  choose uLP huLP _ using fun k : ℤ ↦ hLP (p := p₂) k u
  choose vLP hvLP _ using fun k : ℤ ↦ hLP (p := p₂) k v
  set u_N := fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, uLP k
  set v_N := fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, vLP k
  have hps {f : Lp ℂ p₂ (volume : Measure E)} {fLP : ℤ → Lp ℂ p₂ (volume : Measure E)}
      (hf : ∀ k, homLittlewoodPaleyBlock ℂ φ k (f : 𝓢'(E, ℂ)) = fLP k) (N : ℕ) :
      homBesovPartialSum ℂ φ N (f : 𝓢'(E, ℂ)) =
        (∑ k ∈ Finset.Icc (-(N : ℤ)) N, fLP k : Lp ℂ p₂ (volume : Measure E)) := by
    rw [homBesovPartialSum_def, sum_apply, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hf k
  have hp₂_gt : 1 < p₂ := (by norm_num : (1 : ℝ≥0∞) < 2).trans_le hp₂_ge
  set w_N := fun N : ℕ ↦ mulLp (r := p₂ / 2) (u_N N) (v_N N)
  have hw_dist : ∀ ψ : 𝓢(E, ℂ),
      Tendsto (fun N ↦ (w_N N : 𝓢'(E, ℂ)) ψ) atTop (𝓝 ((prod : 𝓢'(E, ℂ)) ψ)) :=
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1 <|
      ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) (p₂ / 2)).continuous.tendsto _).comp
        (toLp_mul_tendsto (tendsto_homBesovPartialSum_lp φ hp₂_gt hp₂_top u (hps huLP))
          (tendsto_homBesovPartialSum_lp φ hp₂_gt hp₂_top v (hps hvLP)))
  set su := homBesovSeminorm φ s₁ p₁ q (u : 𝓢'(E, ℂ))
  set sv := homBesovSeminorm φ s₁ p₁ q (v : 𝓢'(E, ℂ))
  have : 0 ≤ su := homBesovSeminorm_nonneg _; have : 0 ≤ sv := homBesovSeminorm_nonneg _
  set bound := C_tot * (su * ‖v‖ + ‖u‖ * sv)
  have hw_besov (N : ℕ) : (w_N N : 𝓢'(E, ℂ)).MemHomBesov φ s p₁ q ∧
      homBesovSeminorm φ s p₁ q (w_N N : 𝓢'(E, ℂ)) ≤ bound := by
    set S := Finset.Icc (-(N : ℤ)) N
    set T₁ := ∑ k ∈ S, mulLp (r := p₂ / 2)
      (∑ ℓ ∈ S.filter (· ≤ k - (M : ℤ) - 1), uLP ℓ) (vLP k)
    set T₂ := ∑ k ∈ S, mulLp (r := p₂ / 2)
      (∑ ℓ ∈ S.filter (· ≤ k - (M : ℤ) - 1), vLP ℓ) (uLP k)
    set R := ∑ k ∈ S,
      ∑ ℓ ∈ S.filter (fun ℓ ↦ k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ)),
        mulLp (r := p₂ / 2) (uLP k) (vLP ℓ)
    have hw_split : w_N N = T₁ + T₂ + R := Lp.ext <| by
      filter_upwards [coeFn_mulLp (r := p₂ / 2) (u_N N) (v_N N), coeFn_finset_sum_lp S uLP,
        coeFn_finset_sum_lp S vLP, Lp.coeFn_add (T₁ + T₂) R, Lp.coeFn_add T₁ T₂,
        coeFn_paraproduct_lp S (fun k ℓ ↦ ℓ ≤ k - (M : ℤ) - 1) uLP vLP,
        coeFn_paraproduct_lp S (fun k ℓ ↦ ℓ ≤ k - (M : ℤ) - 1) vLP uLP,
        coeFn_remainder_lp S
          (fun k ℓ ↦ k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ)) uLP vLP]
        with x hw huN hvN hadd1 hadd2 hT1 hT2 hR
      rw [hw, huN, hvN, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hT1, hT2, hR]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm (s := S) (t := S)
        (f := fun k ℓ ↦ if ℓ ≤ k - (M : ℤ) - 1 then uLP ℓ x * vLP k x else 0)]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
      split_ifs <;> first | ring1 | (exfalso; omega)
    obtain ⟨hm1, hb1⟩ := hT N u v hv uLP vLP huLP hvLP
    obtain ⟨hm2, hb2⟩ := hT N v u hu vLP uLP hvLP huLP
    obtain ⟨hmR, hbR⟩ := hR N u v hu uLP vLP huLP hvLP
    rw [hw_split, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_add]
    refine ⟨(hm1.add hm2).add hmR, ((homBesovSeminorm_add_le (hm1.add hm2) hmR).trans
      (add_le_add (homBesovSeminorm_add_le hm1 hm2) le_rfl)).trans <|
      (add_le_add (add_le_add hb1 hb2) hbR).trans ?_⟩
    have hCT : C_T ≤ C_tot := by dsimp only [C_tot]; linarith
    have hCTR : C_T + C_R ≤ C_tot := by dsimp only [C_tot]; linarith
    change C_T * ‖u‖ * sv + C_T * ‖v‖ * su + C_R * su * ‖v‖ ≤ bound
    calc
      C_T * ‖u‖ * sv + C_T * ‖v‖ * su + C_R * su * ‖v‖
          = C_T * (‖u‖ * sv) + (C_T + C_R) * (su * ‖v‖) := by ring
      _ ≤ C_tot * (‖u‖ * sv) + C_tot * (su * ‖v‖) := by gcongr
      _ = bound := by simp only [bound]; ring
  exact memHomBesov_and_seminorm_le_of_tendsto φ hw_dist (fun N ↦ (hw_besov N).1)
    (by positivity) (fun N ↦ (hw_besov N).2)

private theorem iteratedLineDerivOp_toTemperedDistributionCLM_eq (f : 𝓢(E, ℂ)) :
    ∀ {k : ℕ} (v : Fin k → E),
      ∂^{v} (f : 𝓢'(E, ℂ)) = ((∂^{v} f : 𝓢(E, ℂ)) : 𝓢'(E, ℂ))
  | 0, _ => by simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | k + 1, v => by
    simp only [LineDeriv.iteratedLineDerivOp_succ_left]
    rw [iteratedLineDerivOp_toTemperedDistributionCLM_eq f (Fin.tail v),
      lineDerivOp_toTemperedDistributionCLM_eq]

private theorem iteratedLineDerivOp_fourierMultiplierCLM {g : E → ℂ}
    (hg : g.HasTemperateGrowth) :
    ∀ {k : ℕ} (v : Fin k → E) (u : 𝓢'(E, ℂ)),
      ∂^{v} (fourierMultiplierCLM ℂ g u) = fourierMultiplierCLM ℂ g (∂^{v} u)
  | 0, _, _ => by simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | k + 1, v, u => by
    simp only [LineDeriv.iteratedLineDerivOp_succ_left]
    rw [iteratedLineDerivOp_fourierMultiplierCLM hg (Fin.tail v) u,
      TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
      TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM, map_smul,
      fourierMultiplierCLM_fourierMultiplierCLM_apply hg (by fun_prop),
      fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) hg,
      show (g * fun x : E ↦ (inner ℝ x (v 0) : ℂ)) = (fun x ↦ (inner ℝ x (v 0) : ℂ)) * g
        from funext fun _ ↦ mul_comm _ _]

private theorem memHomBesov_of_schwartz_of_pos (φ : ContDiffBump (0 : E)) {s₁ : ℝ}
    (hs₁ : 0 < s₁) {p₁ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ q)]
    (χ : 𝓢(E, ℂ)) : (χ : 𝓢'(E, ℂ)).MemHomBesov φ s₁ p₁ q := by
  set B := fun j : ℤ ↦
    (SchwartzMap.fourierMultiplierCLM ℂ (blockSymbol φ j) χ).toLp p₁ volume
  have hB (j : ℤ) : homLittlewoodPaleyBlock ℂ φ j (χ : 𝓢'(E, ℂ)) = B j := by
    rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) χ, Lp.toTemperedDistribution_toLp_eq]; rfl
  obtain ⟨C₀, hC₀, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := ℂ) φ
  have hB_lo (j : ℤ) : ‖B j‖ ≤ C₀ * ‖χ.toLp p₁ volume‖ := by
    obtain ⟨w, hw, hwn⟩ := hLP (p := p₁) j (χ.toLp p₁ volume)
    exact (LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot (by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, ← hB j,
        ← Lp.toTemperedDistribution_toLp_eq (p := p₁) χ, hw]) : B j = w) ▸ hwn
  set k : ℕ := ⌈s₁⌉₊ + 1
  have hk_gt : s₁ < (k : ℝ) :=
    (Nat.le_ceil s₁).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  set b := stdOrthonormalBasis ℝ E; set B_rad := 2 * φ.rOut / φ.rIn
  obtain ⟨C_rev, hC_rev, hrev⟩ :=
    b.exists_norm_le_div_pow_mul_sum_norm_of_iteratedLineDerivOp_eq (F := ℂ) B_rad
  set D : (Fin k → Fin (Module.finrank ℝ E)) → 𝓢(E, ℂ) := fun i ↦ ∂^{⇑b ∘ i} χ
  set C_hi := (C_rev * 2 / φ.rIn) ^ k * ∑ i, C₀ * ‖(D i).toLp p₁ volume‖
  have hB_hi (j : ℤ) : ‖B j‖ ≤ C_hi * (2 : ℝ) ^ (-(k : ℝ) * j) := by
    set R : ℝ := 2 ^ (j - 1) * φ.rIn
    have hvan : Distribution.IsVanishingOn (𝓕 (B j : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
        (ball 0 R ∪ (closedBall 0 (B_rad * R))ᶜ) := by
      rw [← hB j, homLittlewoodPaleyBlock_apply]
      refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) (χ : 𝓢'(E, ℂ))
      rcases hξ with hball | hcomp
      · rw [φ.littlewoodPaley_eq_zero_of_norm_le (mem_ball_zero_iff.1 hball).le,
          Complex.ofReal_zero]
      · have hBR : B_rad * R = 2 ^ j * φ.rOut := by
          dsimp only [B_rad, R]; rw [zpow_sub_one₀ (two_ne_zero (α := ℝ))]
          field_simp [φ.rIn_pos.ne']
        rw [hBR, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hcomp
        rw [φ.littlewoodPaley_eq_zero_of_le_norm hcomp.le, Complex.ofReal_zero]
    choose g hg hgn using fun i ↦ @hLP p₁ inferInstance j ((D i).toLp p₁ volume)
    have hderiv (i : Fin k → Fin (Module.finrank ℝ E)) :
        ∂^{⇑b ∘ i} (B j : 𝓢'(E, ℂ)) = g i := by
      rw [← hB j, homLittlewoodPaleyBlock_apply,
        iteratedLineDerivOp_fourierMultiplierCLM (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
        iteratedLineDerivOp_toTemperedDistributionCLM_eq,
        ← Lp.toTemperedDistribution_toLp_eq (p := p₁), ← homLittlewoodPaleyBlock_apply, hg i]
    have hCR : C_rev / R = (C_rev * 2 / φ.rIn) * (2 : ℝ) ^ (-(j : ℝ)) := by
      dsimp only [R]; rw [zpow_sub_one₀ (two_ne_zero (α := ℝ)), Real.rpow_neg zero_le_two,
        Real.rpow_intCast]; field_simp [φ.rIn_pos.ne']
    exact (hrev k (mul_pos (zpow_pos two_pos _) φ.rIn_pos) (B j) g hvan hderiv).trans <|
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hgn i)
        (pow_nonneg (div_nonneg hC_rev (mul_pos (zpow_pos two_pos _) φ.rIn_pos).le) _)).trans_eq <|
        by rw [hCR, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
           simp only [C_hi]; ring_nf
  have hsum : Summable fun j : ℤ ↦ ‖(2 : ℝ) ^ (s₁ * j) * ‖B j‖‖ := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨((summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg
        one_lt_two (sub_neg.2 hk_gt))).mul_left C_hi).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun n ↦ ?_,
      ((summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (neg_lt_zero.2 hs₁))).mul_left (C₀ * ‖χ.toLp p₁ volume‖)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_⟩
    · rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hB_hi n) (by positivity)).trans_eq <| by
        rw [mul_left_comm, ← Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ _),
          ← Real.rpow_mul zero_le_two]; congr 2; push_cast; ring
    · rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hB_lo _) (by positivity)).trans_eq <| by
        rw [mul_comm (C₀ * _), ← Real.rpow_natCast ((2 : ℝ) ^ (-s₁)),
          ← Real.rpow_mul zero_le_two]; congr 2; push_cast; ring
  exact memHomBesov_iff.2 ⟨B, hB, ((memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2
    (by simpa using hsum)).of_exponent_ge (by exact_mod_cast (Fact.out : 1 ≤ q))⟩

private theorem norm_toLp_pos_of_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {h : 𝓢(E, ℂ)}
    (hh : h ≠ 0) : 0 < ‖h.toLp p volume‖ := norm_pos_iff.2 fun h0 ↦ hh <| by
  have he : eLpNorm (h : E → ℂ) p volume = 0 := ((ENNReal.toReal_eq_zero_iff _).1 <| by
    rw [← eLpNorm_congr_ae (h.coeFn_toLp p volume), ← Lp.norm_def, h0, norm_zero]).resolve_right
    (h.eLpNorm_lt_top p volume).ne
  ext x; exact congrFun ((h.continuous.ae_eq_iff_eq volume continuous_zero).1
    ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne').1 he)) x

private theorem homBesovSeminorm_gaussian_pos [Nontrivial E] (φ : ContDiffBump (0 : E))
    (s : ℝ) {p₁ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ q)] {b : ℂ} (hb : 0 < b.re)
    (hmem : ((SchwartzMap.gaussian hb : 𝓢(E, ℂ)) : 𝓢'(E, ℂ)).MemHomBesov φ s p₁ q) :
    0 < homBesovSeminorm φ s p₁ q
      ((SchwartzMap.gaussian hb : 𝓢(E, ℂ)) : 𝓢'(E, ℂ)) := by
  obtain ⟨η, hη⟩ := exists_ne (0 : E)
  obtain ⟨j₀, hj₀⟩ : ∃ j : ℤ, φ.littlewoodPaley j η ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero ((φ.hasSum_littlewoodPaley hη).unique (by simpa only [h] using hasSum_zero))
  set ξ₀ := ((2 : ℝ) ^ j₀)⁻¹ • η
  have hψ₀ : φ.littlewoodPaley 0 ξ₀ ≠ 0 := by
    rwa [← φ.littlewoodPaley_apply_eq_zero_apply j₀ η]
  set g : 𝓢(E, ℂ) := SchwartzMap.gaussian hb
  set M₀ := SchwartzMap.fourierMultiplierCLM ℂ (blockSymbol φ 0) g
  have hM₀_eq : homLittlewoodPaleyBlock ℂ φ 0 (g : 𝓢'(E, ℂ)) =
      (M₀.toLp p₁ volume : 𝓢'(E, ℂ)) := by
    rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley 0) g, Lp.toTemperedDistribution_toLp_eq]; rfl
  have hM₀_ne : M₀ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun h : 𝓢(E, ℂ) ↦ h ξ₀)
      (by rw [h0, FourierTransform.fourier_zero] : 𝓕 M₀ = 0)
    simp only [M₀, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply (blockSymbol φ 0).hasTemperateGrowth, zero_apply,
      smul_eq_mul] at hval
    have hfg : (𝓕 g) ξ₀ ≠ 0 := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace hb]
      exact mul_ne_zero (Complex.cpow_ne_zero_iff.2 <| Or.inl <|
        div_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) fun h ↦ hb.ne' (by simp [h]))
        (Complex.exp_ne_zero _)
    exact (mul_ne_zero (Complex.ofReal_ne_zero.2 hψ₀) hfg) hval
  have hle := rpow_mul_norm_block_le_homBesovSeminorm hmem hM₀_eq
  simp only [Int.cast_zero, mul_zero, Real.rpow_zero, one_mul] at hle
  exact (norm_toLp_pos_of_ne_zero hM₀_ne).trans_le hle

/-- **Gaussian positive non-vacuity witness for the Bony paraproduct estimate:**
for `[Nontrivial E]`, `0 < s₁`, `1 ≤ p₁ ≤ ∞`, `2 ≤ p₂ < ∞`,
`1 / p₁ + 1 / p₂ ≤ 1`, and `1 ≤ q ≤ ∞`, Gaussians `u = v = exp (-‖x‖²)` and
`prod = exp (-2 ‖x‖²)` exhibit positive `L^{p₂}` norms and `\dot{B}` seminorms. -/
theorem exists_memHomBesov_mul_pos [Nontrivial E] (φ : ContDiffBump (0 : E)) {s₁ : ℝ}
    (hs₁ : 0 < s₁) {p₁ p₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] (hp₂_ge : 2 ≤ p₂)
    (hp₂_top : p₂ ≠ ∞) (hp₁₂ : p₁.toReal⁻¹ + p₂.toReal⁻¹ ≤ 1)
    [Fact (1 ≤ q)] :
    let _ : Fact (1 ≤ p₂) := ⟨one_le_two.trans hp₂_ge⟩
    let _ : Fact (1 ≤ p₂ / 2) := ⟨by
      rwa [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]⟩
    ∃ u v : Lp ℂ p₂ (volume : Measure E), ∃ prod : Lp ℂ (p₂ / 2) (volume : Measure E),
      (prod : E → ℂ) =ᵐ[volume] (fun x ↦ u x * v x) ∧
      (u : 𝓢'(E, ℂ)).MemHomBesov φ s₁ p₁ q ∧
      (v : 𝓢'(E, ℂ)).MemHomBesov φ s₁ p₁ q ∧
      (prod : 𝓢'(E, ℂ)).MemHomBesov φ
        (s₁ - (Module.finrank ℝ E : ℝ) / p₂.toReal) p₁ q ∧
      0 < ‖u‖ ∧ 0 < ‖v‖ ∧
      0 < homBesovSeminorm φ s₁ p₁ q (u : 𝓢'(E, ℂ)) ∧
      0 < homBesovSeminorm φ s₁ p₁ q (v : 𝓢'(E, ℂ)) ∧
      0 < homBesovSeminorm φ
        (s₁ - (Module.finrank ℝ E : ℝ) / p₂.toReal) p₁ q (prod : 𝓢'(E, ℂ)) := by
  let _ : Fact (1 ≤ p₂) := ⟨one_le_two.trans hp₂_ge⟩
  let _ : Fact (1 ≤ p₂ / 2) := ⟨by
    rwa [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]⟩
  set g₁ : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (by norm_num : 0 < (1 : ℂ).re)
  set g₂ : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (by norm_num : 0 < (2 : ℂ).re)
  set u := g₁.toLp p₂ volume
  have hu_mem : (u : 𝓢'(E, ℂ)).MemHomBesov φ s₁ p₁ q := by
    rw [Lp.toTemperedDistribution_toLp_eq]; exact memHomBesov_of_schwartz_of_pos φ hs₁ g₁
  obtain ⟨_, _, hmul⟩ := exists_memHomBesov_mul_le (E := E) φ hs₁ hp₂_ge hp₂_top hp₁₂
  obtain ⟨prod, hprod_ae, hprod_mem, _⟩ := hmul u u hu_mem hu_mem
  have hu_pos : 0 < ‖u‖ := norm_toLp_pos_of_ne_zero fun h ↦ by
    simpa [g₁] using congrArg (fun f : 𝓢(E, ℂ) ↦ f 0) h
  have hu_sem : 0 < homBesovSeminorm φ s₁ p₁ q (u : 𝓢'(E, ℂ)) := by
    rw [Lp.toTemperedDistribution_toLp_eq] at hu_mem ⊢
    exact homBesovSeminorm_gaussian_pos φ s₁ (by norm_num : 0 < (1 : ℂ).re) hu_mem
  have hprod_eq : (prod : 𝓢'(E, ℂ)) = (g₂ : 𝓢'(E, ℂ)) := by
    rw [← Lp.toTemperedDistribution_toLp_eq (p := p₂ / 2)]
    refine toTemperedDistribution_eq_of_ae_eq prod (g₂.toLp (p₂ / 2) volume) ?_
    filter_upwards [hprod_ae, g₁.coeFn_toLp p₂ volume, g₂.coeFn_toLp (p₂ / 2) volume]
      with x hx hx1 hx2
    rw [hx, hx1, hx2, SchwartzMap.gaussian_apply, SchwartzMap.gaussian_apply, ← Complex.exp_add]
    congr 1; ring
  have hprod_sem : 0 < homBesovSeminorm φ
      (s₁ - (Module.finrank ℝ E : ℝ) / p₂.toReal) p₁ q (prod : 𝓢'(E, ℂ)) := by
    rw [hprod_eq] at hprod_mem ⊢
    exact homBesovSeminorm_gaussian_pos φ (s₁ - (Module.finrank ℝ E : ℝ) / p₂.toReal)
      (by norm_num : 0 < (2 : ℂ).re) hprod_mem
  exact ⟨u, u, prod, hprod_ae, hu_mem, hu_mem, hprod_mem,
    hu_pos, hu_pos, hu_sem, hu_sem, hprod_sem⟩

end ProductEstimate

end TemperedDistribution
