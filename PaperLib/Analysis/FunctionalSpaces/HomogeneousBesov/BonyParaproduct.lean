/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Completeness

import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.LpEmbedding
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Subcritical Bony Paraproduct and Remainder Estimates on Homogeneous Dyadic Partial Sums

Building on `PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Completeness`, this module
develops the spectral localization and dyadic partial-sum estimates needed for the subcritical
homogeneous Besov product theorem (`HomogeneousBesov.SubcriticalProduct`):

1. **Subcritical Bony paraproduct estimate** (`exists_subcritical_paraproduct_bound`): for
   `1 ≤ p < ∞` and `s < dim_{\mathbb{R}} E / p`, the low-high paraproduct of symmetric dyadic
   partial sums maps `\mathcal{S}'_h ∩ \dot{B}^s_{p,q}` boundedly into
   `\dot{B}^{2s - dim E / p}_{p,q}` uniformly in `N` and `q`, with finite-band spectral
   localization `j + L₀ ≤ k ∨ k + L₀ ≤ j`.
2. **Subcritical Bony remainder estimate** (`exists_subcritical_remainder_bound`): under the
   additional supercritical-product-index hypothesis `max 0 (dim E * (2 / p - 1)) < 2 * s`, the
   resonant Bony remainder satisfies uniform `N`- and `q`-independent bounds in
   `\dot{B}^{2s - dim E / p}_{p,q}`, along with geometric decay in `j - k` per resonant pair.

## Main declarations

* `TemperedDistribution.exists_subcritical_paraproduct_bound`
* `TemperedDistribution.exists_subcritical_remainder_bound`
-/

@[expose] public section

noncomputable section

open Metric Set MeasureTheory Filter Topology FourierTransform
open scoped ENNReal SchwartzMap

namespace TemperedDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Private `Lᵖ`, Young convolution, and spectral localization helpers -/

section BonyHelpers

private lemma lp_eq_of_td_eq {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {f g : Lp ℂ r (volume : Measure E)} (h : (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using h

private lemma ae_eq_of_td_eq {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    {f : Lp ℂ p₁ (volume : Measure E)} {g : Lp ℂ p₂ (volume : Measure E)}
    (h : (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))) : (f : E → ℂ) =ᵐ[volume] (g : E → ℂ) :=
  Lp.ae_eq_of_toTemperedDistribution_apply_eq f
    ((Lp.memLp g).locallyIntegrable Fact.out) fun ψ ↦ by
      rw [h, Lp.toTemperedDistribution_apply]

private lemma toTemperedDistribution_eq_of_ae_eq {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (f : Lp ℂ p₁ (volume : Measure E)) (g : Lp ℂ p₂ (volume : Measure E))
    (h : (f : E → ℂ) =ᵐ[volume] (g : E → ℂ)) : (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ)) := by
  ext ψ; simp only [Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma fact_two_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] : Fact (1 ≤ 2 * p) :=
  ⟨one_le_two.trans (by
    calc (2 : ℝ≥0∞) = 2 * 1 := (mul_one 2).symm
      _ ≤ 2 * p := mul_le_mul_of_nonneg_left Fact.out bot_le)⟩

private lemma holderTriple_two_mul (p : ℝ≥0∞) : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩

private def mulLp {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (f : Lp ℂ p (volume : Measure E)) (g : Lp ℂ q (volume : Measure E)) :
    Lp ℂ r (volume : Measure E) :=
  ((Lp.memLp f).mul (r := r) (Lp.memLp g)).toLp (fun x ↦ f x * g x)

private lemma coeFn_mulLp {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (f : Lp ℂ p (volume : Measure E)) (g : Lp ℂ q (volume : Measure E)) :
    (mulLp (r := r) f g : E → ℂ) =ᵐ[volume] fun x ↦ f x * g x :=
  ((Lp.memLp f).mul (r := r) (Lp.memLp g)).coeFn_toLp

private lemma norm_mulLp_le {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (f : Lp ℂ p (volume : Measure E)) (g : Lp ℂ q (volume : Measure E)) :
    ‖mulLp (r := r) f g‖ ≤ ‖f‖ * ‖g‖ := by
  have he := eLpNorm_le_eLpNorm_mul_eLpNorm (μ := (volume : Measure E)) (p := p) (q := q) (r := r)
    (· * ·) 1 continuous_mul (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g)
    (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [ENNReal.coe_one, one_mul] at he
  rw [mulLp, Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top f).ne (Lp.eLpNorm_lt_top g).ne) he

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

private theorem toLp_mul_tendsto {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p₁ p₂ r]
    {a : ℕ → Lp ℂ p₁ (volume : Measure E)} {a₀ : Lp ℂ p₁ (volume : Measure E)}
    {b : ℕ → Lp ℂ p₂ (volume : Measure E)} {b₀ : Lp ℂ p₂ (volume : Measure E)}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun N : ℕ ↦ mulLp (r := r) (a N) (b N)) atTop (𝓝 (mulLp (r := r) a₀ b₀)) := by
  have hbound (N : ℕ) :
      ‖mulLp (r := r) (a N) (b N) - mulLp (r := r) a₀ b₀‖ ≤
        ‖a N - a₀‖ * ‖b N‖ + ‖a₀‖ * ‖b N - b₀‖ := by
    have hsplit : mulLp (r := r) (a N) (b N) - mulLp (r := r) a₀ b₀ =
        mulLp (r := r) (a N - a₀) (b N) + mulLp (r := r) a₀ (b N - b₀) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_mulLp (r := r) (a N) (b N), coeFn_mulLp (r := r) a₀ b₀,
        coeFn_mulLp (r := r) (a N - a₀) (b N), coeFn_mulLp (r := r) a₀ (b N - b₀),
        Lp.coeFn_sub (mulLp (r := r) (a N) (b N)) (mulLp (r := r) a₀ b₀),
        Lp.coeFn_add (mulLp (r := r) (a N - a₀) (b N)) (mulLp (r := r) a₀ (b N - b₀)),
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
    lp_eq_of_td_eq <| by
      simp only [← hd, Lp.toTemperedDistribution_sub, map_sub, hf,
        Lp.toTemperedDistribution_toLp_eq,
        fourierMultiplierCLM_toTemperedDistributionCLM_eq σ.hasTemperateGrowth (aₙ n)]
  rw [dist_eq_norm, ← hdeq]
  have hlt : ‖(aₙ n).toLp p₂ volume - a‖ < ε / (C₁ + 1) := by
    simpa only [dist_eq_norm] using hN n hn
  exact (hdn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _))).trans_lt ((mul_lt_mul_of_pos_left hlt (by positivity)).trans_eq
      (by dsimp only [C₁]; field_simp [(by positivity : (0 : ℝ) < C₁ + 1).ne']))

private theorem isVanishingOn_fourier_mul_of_fourierMultiplier {q₁ q₂ r : ℝ≥0∞}
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ r)] [ENNReal.HolderTriple q₁ q₂ r]
    (hq₁_top : q₁ ≠ ∞) (hq₂_top : q₂ ≠ ∞) (σ₁ σ₂ : 𝓢(E, ℂ))
    {f₁ : Lp ℂ q₁ (volume : Measure E)} {f₂ : Lp ℂ q₂ (volume : Measure E)}
    (hf₁ : fourierMultiplierCLM ℂ σ₁ (f₁ : 𝓢'(E, ℂ)) = (f₁ : 𝓢'(E, ℂ)))
    (hf₂ : fourierMultiplierCLM ℂ σ₂ (f₂ : 𝓢'(E, ℂ)) = (f₂ : 𝓢'(E, ℂ)))
    {S : Set E} (hS : ∀ ξ ∈ S, ∀ t : E, σ₁ t * σ₂ (ξ - t) = 0) :
    Distribution.IsVanishingOn
      (𝓕 (mulLp (r := r) f₁ f₂ : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ)) S := by
  obtain ⟨aₙ, hF₁_lim⟩ := tendsto_toLp_fourierMultiplierCLM hq₁_top σ₁ hf₁
  obtain ⟨bₙ, hF₂_lim⟩ := tendsto_toLp_fourierMultiplierCLM hq₂_top σ₂ hf₂
  set F₁ : ℕ → 𝓢(E, ℂ) := fun n ↦ SchwartzMap.fourierMultiplierCLM ℂ σ₁ (aₙ n)
  set F₂ : ℕ → 𝓢(E, ℂ) := fun n ↦ SchwartzMap.fourierMultiplierCLM ℂ σ₂ (bₙ n)
  have hdist_lim :=
    ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) r).continuous.tendsto _).comp
      (toLp_mul_tendsto hF₁_lim hF₂_lim)
  intro ψ hψ; rw [TemperedDistribution.fourier_apply]
  have hseq_zero (n : ℕ) :
      ((mulLp (r := r) ((F₁ n).toLp q₁ volume) ((F₂ n).toLp q₂ volume) : 𝓢'(E, ℂ)) (𝓕 ψ)) =
        0 := by
    set L₁ := (F₁ n).toLp q₁ volume; set L₂ := (F₂ n).toLp q₂ volume
    set Pₙ : 𝓢(E, ℂ) := SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) (F₁ n) (F₂ n)
    have hPₙ_eq : (mulLp (r := r) L₁ L₂ : 𝓢'(E, ℂ)) = (Pₙ : 𝓢'(E, ℂ)) := by
      rw [← Lp.toTemperedDistribution_toLp_eq (p := r) Pₙ]
      refine toTemperedDistribution_eq_of_ae_eq _ _ ?_
      filter_upwards [coeFn_mulLp (r := r) L₁ L₂, Pₙ.coeFn_toLp r volume,
        (F₁ n).coeFn_toLp q₁ volume, (F₂ n).coeFn_toLp q₂ volume] with x hx1 hx2 h1 h2
      rw [hx1, hx2, h1, h2]; simp [Pₙ]
    rw [hPₙ_eq, ← TemperedDistribution.fourier_apply, fourier_toTemperedDistributionCLM_eq Pₙ,
      SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ ↦ ?_)
    change ψ ξ • (𝓕 Pₙ) ξ = 0
    by_cases hξ : ξ ∈ S
    · rw [SchwartzMap.fourier_pairing_apply, integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ by
        change (𝓕 (F₁ n)) t * (𝓕 (F₂ n)) (ξ - t) = 0
        simp only [F₁, F₂, SchwartzMap.fourierMultiplierCLM_apply,
          FourierTransform.fourier_fourierInv_eq,
          SchwartzMap.smulLeftCLM_apply_apply σ₁.hasTemperateGrowth,
          SchwartzMap.smulLeftCLM_apply_apply σ₂.hasTemperateGrowth, smul_eq_mul]
        rw [show (σ₁ t * 𝓕 (aₙ n) t) * (σ₂ (ξ - t) * 𝓕 (bₙ n) (ξ - t)) =
            (σ₁ t * σ₂ (ξ - t)) * (𝓕 (aₙ n) t * 𝓕 (bₙ n) (ξ - t)) by ring, hS ξ hξ t, zero_mul]),
        smul_zero]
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
  rw [show ⇑(SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (𝓕⁻ ψ)) =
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

omit [MeasurableSpace E] [BorelSpace E] in
private def ballBumpSchwartz {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) : 𝓢(E, ℂ) :=
  let b : ContDiffBump (0 : E) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma ballBumpSchwartz_eq_one {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {ξ : E}
    (hξ : ‖ξ‖ ≤ r₁) : ballBumpSchwartz hr₁ hr₁₂ ξ = 1 := by
  let b : ContDiffBump (0 : E) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  change (b ξ : ℂ) = 1
  rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hξ), Complex.ofReal_one]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma ballBumpSchwartz_eq_zero {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {ξ : E}
    (hξ : r₂ ≤ ‖ξ‖) : ballBumpSchwartz hr₁ hr₁₂ ξ = 0 := by
  let b : ContDiffBump (0 : E) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  change (b ξ : ℂ) = 0
  rw [b.zero_of_le_dist (by simpa only [dist_zero_right] using hξ), Complex.ofReal_zero]

omit [MeasurableSpace E] [BorelSpace E] in
private def ballBumpZpow (φ : ContDiffBump (0 : E)) (a : ℤ) : 𝓢(E, ℂ) :=
  ballBumpSchwartz (mul_pos (zpow_pos two_pos a) φ.rOut_pos)
    (mul_lt_mul_of_pos_left (lt_two_mul_self φ.rOut_pos) (zpow_pos two_pos a))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma ballBumpZpow_eq_one (φ : ContDiffBump (0 : E)) (a : ℤ) {ξ : E}
    (hξ : ‖ξ‖ ≤ 2 ^ a * φ.rOut) : ballBumpZpow φ a ξ = 1 :=
  ballBumpSchwartz_eq_one _ _ hξ

omit [MeasurableSpace E] [BorelSpace E] in
private lemma ballBumpZpow_eq_zero (φ : ContDiffBump (0 : E)) (a : ℤ) {ξ : E}
    (hξ : 2 ^ (a + 1) * φ.rOut ≤ ‖ξ‖) : ballBumpZpow φ a ξ = 0 :=
  ballBumpSchwartz_eq_zero _ _ <| by
    simpa only [zpow_add_one₀ (two_ne_zero (α := ℝ)), mul_assoc] using hξ

omit [MeasurableSpace E] [BorelSpace E] in
private def annulusBumpIn (φ : ContDiffBump (0 : E)) (k : ℤ) : 𝓢(E, ℂ) :=
  ballBumpSchwartz (mul_pos (zpow_pos two_pos (k - 2)) φ.rIn_pos)
    (mul_lt_mul_of_pos_right
      (zpow_lt_zpow_right₀ (one_lt_two (α := ℝ)) (by omega : k - 2 < k - 1)) φ.rIn_pos)

omit [MeasurableSpace E] [BorelSpace E] in
private def annulusBumpSchwartz (φ : ContDiffBump (0 : E)) (k : ℤ) : 𝓢(E, ℂ) :=
  ballBumpZpow φ k - annulusBumpIn φ k

omit [MeasurableSpace E] [BorelSpace E] in
private lemma annulusBumpSchwartz_eq_one (φ : ContDiffBump (0 : E)) (k : ℤ) {ξ : E}
    (hlo : 2 ^ (k - 1) * φ.rIn ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ 2 ^ k * φ.rOut) :
    annulusBumpSchwartz φ k ξ = 1 := by
  change ballBumpZpow φ k ξ - annulusBumpIn φ k ξ = 1
  dsimp only [annulusBumpIn]
  rw [ballBumpZpow_eq_one φ k hhi, ballBumpSchwartz_eq_zero _ _ hlo, sub_zero]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma annulusBumpSchwartz_eq_zero (φ : ContDiffBump (0 : E)) (k : ℤ) {ξ : E}
    (hξ : ‖ξ‖ ≤ 2 ^ (k - 2) * φ.rIn ∨ 2 ^ (k + 1) * φ.rOut ≤ ‖ξ‖) :
    annulusBumpSchwartz φ k ξ = 0 := by
  change ballBumpZpow φ k ξ - annulusBumpIn φ k ξ = 0
  dsimp only [annulusBumpIn]
  rcases hξ with hlo | hhi
  · have hle : ‖ξ‖ ≤ 2 ^ k * φ.rOut := hlo.trans <| mul_le_mul
      (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_lt_rOut.le φ.rIn_pos.le
      (zpow_nonneg zero_le_two _)
    rw [ballBumpZpow_eq_one φ k hle, ballBumpSchwartz_eq_one _ _ hlo, sub_self]
  · have hge : 2 ^ (k - 1) * φ.rIn ≤ ‖ξ‖ :=
      (mul_le_mul (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_lt_rOut.le
        φ.rIn_pos.le (zpow_nonneg zero_le_two _)).trans hhi
    rw [ballBumpZpow_eq_zero φ k hhi, ballBumpSchwartz_eq_zero _ _ hge, sub_self]

private lemma fourierMultiplier_annulusBump_lp_block (φ : ContDiffBump (0 : E)) (k : ℤ)
    (v : 𝓢'(E, ℂ)) :
    fourierMultiplierCLM ℂ (annulusBumpSchwartz φ k : E → ℂ) (homLittlewoodPaleyBlock ℂ φ k v) =
      homLittlewoodPaleyBlock ℂ φ k v := by
  rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_fourierMultiplierCLM_apply
    (φ.hasTemperateGrowth_ofReal_littlewoodPaley k) (annulusBumpSchwartz φ k).hasTemperateGrowth]
  congr 2; funext ξ; simp only [Pi.mul_apply]
  by_cases hξ : 2 ^ (k - 1) * φ.rIn < ‖ξ‖ ∧ ‖ξ‖ < 2 ^ k * φ.rOut
  · rw [annulusBumpSchwartz_eq_one φ k hξ.1.le hξ.2.le, mul_one]
  · rw [(not_and_or.1 hξ).elim (fun h1 ↦ φ.littlewoodPaley_eq_zero_of_norm_le (not_lt.1 h1))
      (fun h2 ↦ φ.littlewoodPaley_eq_zero_of_le_norm (not_lt.1 h2)),
      Complex.ofReal_zero, zero_mul]

private lemma lp_norm_weighted_eq_homBesovSeminorm {φ : ContDiffBump (0 : E)} {s : ℝ}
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
      ‖(2 : ℝ) ^ (s * j) * ‖f j‖‖ = ‖(((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j‖ := by
    rw [norm_smul, Complex.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact le_antisymm
    (lp.norm_mono hq0 fun j ↦ (hnorm j).le) (lp.norm_mono hq0 fun j ↦ (hnorm j).ge)

private lemma memHomBesov_and_seminorm_le_of_weighted_le {φ : ContDiffBump (0 : E)} {s : ℝ}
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

private lemma homBesovSeminorm_inf_le {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(E, ℂ)} (hu : u.MemHomBesov φ s p q) :
    u.MemHomBesov φ s p ∞ ∧ homBesovSeminorm φ s p ∞ u ≤ homBesovSeminorm φ s p q u := by
  have hu_inf : u.MemHomBesov φ s p ∞ := by
    simpa only [ENNReal.toReal_inv, sub_self, mul_zero, add_zero] using
      hu.mono_exponent (le_refl p) le_top
  obtain ⟨f, hf, hmem_inf⟩ := memHomBesov_iff.1 hu_inf
  refine ⟨hu_inf, ?_⟩
  rw [homBesovSeminorm_eq_ciSup hf hmem_inf]
  exact ciSup_le fun j ↦ rpow_mul_norm_block_le_homBesovSeminorm hu (hf j)

private theorem paraproduct_block_eq_zero (φ : ContDiffBump (0 : E)) {p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₂)] [Fact (1 ≤ p₂ / 2)] [ENNReal.HolderTriple p₂ p₂ (p₂ / 2)]
    (hp₂_top : p₂ ≠ ∞) {n₀ : ℕ} (hn₀ : φ.rOut ≤ 2 ^ n₀ * φ.rIn) {N : ℕ}
    {u v : 𝓢'(E, ℂ)} {uLP vLP : ℤ → Lp ℂ p₂ (volume : Measure E)}
    (huLP : ∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ u = uLP ℓ)
    (hvLP : ∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k v = vLP k) {j k : ℤ}
    (hjk : j + (n₀ + 4 : ℕ) ≤ k ∨ k + (n₀ + 4 : ℕ) ≤ j) :
    let M : ℕ := n₀ + 4; let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
    homLittlewoodPaleyBlock ℂ φ j
      (mulLp (r := p₂ / 2) (∑ ℓ ∈ S.filter (· ≤ k - (M : ℤ) - 1), uLP ℓ) (vLP k) :
        𝓢'(E, ℂ)) = 0 := by
  intro M S
  set sumU := ∑ ℓ ∈ S.filter (· ≤ k - (M : ℤ) - 1), uLP ℓ
  set σ₁ : 𝓢(E, ℂ) := ballBumpZpow φ (k - (M : ℤ) - 1)
  set σ₂ : 𝓢(E, ℂ) := annulusBumpSchwartz φ k
  have hσ₁ : fourierMultiplierCLM ℂ (σ₁ : E → ℂ) (sumU : 𝓢'(E, ℂ)) = sumU := by
    simp only [sumU, Lp.toTemperedDistribution_sum, map_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ k - (M : ℤ) - 1 := (Finset.mem_filter.1 hℓ).2
    rw [← huLP ℓ, homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley ℓ) σ₁.hasTemperateGrowth]
    congr 2; funext ξ; simp only [Pi.mul_apply]
    by_cases hξ : ‖ξ‖ ≤ 2 ^ ℓ * φ.rOut
    · have hle : ‖ξ‖ ≤ 2 ^ (k - (M : ℤ) - 1) * φ.rOut :=
        hξ.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hℓ_le) φ.rOut_pos.le)
      rw [ballBumpZpow_eq_one φ (k - (M : ℤ) - 1) hle, mul_one]
    · rw [φ.littlewoodPaley_eq_zero_of_le_norm (not_le.1 hξ).le, Complex.ofReal_zero, zero_mul]
  have hσ₂ : fourierMultiplierCLM ℂ (σ₂ : E → ℂ) (vLP k : 𝓢'(E, ℂ)) = vLP k := by
    rw [← hvLP k]; exact fourierMultiplier_annulusBump_lp_block φ k v
  have hvan : Distribution.IsVanishingOn
      (𝓕 (mulLp (r := p₂ / 2) sumU (vLP k) : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
      (ball 0 (2 ^ (k - 3) * φ.rIn) ∪ (closedBall 0 (2 ^ (k + 2) * φ.rOut))ᶜ) := by
    refine isVanishingOn_fourier_mul_of_fourierMultiplier hp₂_top hp₂_top σ₁ σ₂ hσ₁ hσ₂
      fun ξ hξ t ↦ ?_
    by_cases ht : ‖t‖ < 2 ^ (k - (M : ℤ)) * φ.rOut
    · by_cases hxt : 2 ^ (k - 2) * φ.rIn < ‖ξ - t‖ ∧ ‖ξ - t‖ < 2 ^ (k + 1) * φ.rOut
      · exfalso
        have ht_le : ‖t‖ < 2 ^ (k - 4) * φ.rIn := ht.trans_le <|
          (zpow_mul_rOut_le φ hn₀ _).trans (mul_le_mul_of_nonneg_right
            (zpow_le_zpow_right₀ one_le_two (by dsimp only [M]; omega)) φ.rIn_pos.le)
        have hlo : 2 ^ (k - 3) * φ.rIn ≤ ‖ξ‖ := by
          have := norm_sub_le ξ t
          have : (2 : ℝ) ^ (k - 2) * φ.rIn = 4 * (2 ^ (k - 4) * φ.rIn) := by
            rw [show k - 2 = 2 + (k - 4) by omega, zpow_add₀ two_ne_zero]; norm_num; ring
          have : (2 : ℝ) ^ (k - 3) * φ.rIn = 2 * (2 ^ (k - 4) * φ.rIn) := by
            rw [show k - 3 = 1 + (k - 4) by omega, zpow_add₀ two_ne_zero]; norm_num; ring
          linarith [mul_pos (zpow_pos two_pos (k - 4)) φ.rIn_pos, hxt.1]
        have hhi : ‖ξ‖ < 2 ^ (k + 2) * φ.rOut := by
          have h1 := norm_add_le t (ξ - t); rw [add_sub_cancel] at h1
          have h2 : (2 : ℝ) ^ (k - 4) * φ.rIn ≤ 2 ^ (k + 1) * φ.rOut := mul_le_mul
            (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_lt_rOut.le φ.rIn_pos.le
            (zpow_nonneg zero_le_two _)
          have hpow : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by
            rw [show k + 2 = 1 + (k + 1) by omega, zpow_add₀ two_ne_zero, zpow_one]
          calc ‖ξ‖ ≤ ‖t‖ + ‖ξ - t‖ := h1
            _ < (2 : ℝ) ^ (k + 1) * φ.rOut + (2 : ℝ) ^ (k + 1) * φ.rOut := by linarith
            _ = (2 : ℝ) ^ (k + 2) * φ.rOut := by rw [hpow]; ring
        rcases hξ with hball | hcomp
        · rw [mem_ball_zero_iff] at hball; linarith
        · rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hcomp; linarith
      · rw [annulusBumpSchwartz_eq_zero φ k
          ((not_and_or.1 hxt).imp not_lt.1 not_lt.1), mul_zero]
    · have ht' : 2 ^ (k - (M : ℤ) - 1 + 1) * φ.rOut ≤ ‖t‖ := by
        simpa only [sub_add_cancel] using not_lt.1 ht
      rw [ballBumpZpow_eq_zero φ (k - (M : ℤ) - 1) ht', zero_mul]
  refine homLittlewoodPaleyBlock_eq_zero_of_isVanishingOn φ j hvan
    ((φ.tsupport_littlewoodPaley_subset j).trans fun ξ ⟨hlo, hhi⟩ ↦ ?_)
  rcases hjk with h1 | h2
  · left; rw [mem_ball_zero_iff]
    exact hhi.trans_lt <| (zpow_mul_rOut_le φ hn₀ j).trans_lt
      (mul_lt_mul_of_pos_right (zpow_lt_zpow_right₀ one_lt_two
        (by simp only [Nat.cast_add, Nat.cast_ofNat] at h1; omega)) φ.rIn_pos)
  · right; rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    exact (zpow_mul_rOut_le φ hn₀ (k + 2)).trans_lt ((mul_lt_mul_of_pos_right
      (zpow_lt_zpow_right₀ one_lt_two (by simp only [Nat.cast_add, Nat.cast_ofNat] at h2; omega))
      φ.rIn_pos).trans_le hlo)

private theorem remainder_block_eq_zero (φ : ContDiffBump (0 : E)) {p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₂)] [Fact (1 ≤ p₂ / 2)] [ENNReal.HolderTriple p₂ p₂ (p₂ / 2)]
    (hp₂_top : p₂ ≠ ∞) {n₀ : ℕ} (hn₀ : φ.rOut ≤ 2 ^ n₀ * φ.rIn) (M : ℕ)
    {u v : 𝓢'(E, ℂ)} {uLP vLP : ℤ → Lp ℂ p₂ (volume : Measure E)}
    (huLP : ∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k u = uLP k)
    (hvLP : ∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ v = vLP ℓ)
    {j k ℓ : ℤ} (hℓ : ℓ ≤ k + (M : ℤ)) (hjk : k + (M + n₀ + 4 : ℕ) ≤ j) :
    homLittlewoodPaleyBlock ℂ φ j (mulLp (r := p₂ / 2) (uLP k) (vLP ℓ) : 𝓢'(E, ℂ)) = 0 := by
  set σ₁ : 𝓢(E, ℂ) := ballBumpZpow φ k
  set σ₂ : 𝓢(E, ℂ) := ballBumpZpow φ ℓ
  have hσ_rep {a : ℤ} {w : 𝓢'(E, ℂ)} {wLP : Lp ℂ p₂ (volume : Measure E)}
      (hw : homLittlewoodPaleyBlock ℂ φ a w = (wLP : 𝓢'(E, ℂ))) :
      fourierMultiplierCLM ℂ (ballBumpZpow φ a : E → ℂ) (wLP : 𝓢'(E, ℂ)) =
        Lp.toTemperedDistribution wLP := by
    rw [← hw, homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley a) (ballBumpZpow φ a).hasTemperateGrowth]
    congr 2; funext ξ; simp only [Pi.mul_apply]
    by_cases hξ : ‖ξ‖ ≤ 2 ^ a * φ.rOut
    · rw [ballBumpZpow_eq_one φ a hξ, mul_one]
    · rw [φ.littlewoodPaley_eq_zero_of_le_norm (not_le.1 hξ).le, Complex.ofReal_zero, zero_mul]
  have hvan : Distribution.IsVanishingOn
      (𝓕 (mulLp (r := p₂ / 2) (uLP k) (vLP ℓ) : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
      (closedBall 0 (2 ^ (k + (M : ℤ) + 2) * φ.rOut))ᶜ := by
    refine isVanishingOn_fourier_mul_of_fourierMultiplier hp₂_top hp₂_top σ₁ σ₂
      (hσ_rep (huLP k)) (hσ_rep (hvLP ℓ)) fun ξ hξ t ↦ ?_
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hξ
    by_cases ht : ‖t‖ < 2 ^ (k + 1) * φ.rOut
    · by_cases hxt : ‖ξ - t‖ < 2 ^ (ℓ + 1) * φ.rOut
      · exfalso
        have h1 := norm_add_le t (ξ - t); rw [add_sub_cancel] at h1
        have h2 : (2 : ℝ) ^ (ℓ + 1) * φ.rOut ≤ 2 ^ (k + (M : ℤ) + 1) * φ.rOut :=
          mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rOut_pos.le
        have h3 : (2 : ℝ) ^ (k + 1) * φ.rOut ≤ 2 ^ (k + (M : ℤ) + 1) * φ.rOut :=
          mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rOut_pos.le
        have hpow : (2 : ℝ) ^ (k + (M : ℤ) + 2) = 2 * (2 : ℝ) ^ (k + (M : ℤ) + 1) := by
          rw [show k + (M : ℤ) + 2 = 1 + (k + (M : ℤ) + 1) by omega, zpow_add₀ two_ne_zero,
            zpow_one]
        have hpow2 : ‖ξ‖ < (2 : ℝ) ^ (k + (M : ℤ) + 2) * φ.rOut :=
          calc ‖ξ‖ ≤ ‖t‖ + ‖ξ - t‖ := h1
            _ < (2 : ℝ) ^ (k + (M : ℤ) + 1) * φ.rOut +
                (2 : ℝ) ^ (k + (M : ℤ) + 1) * φ.rOut := by linarith
            _ = (2 : ℝ) ^ (k + (M : ℤ) + 2) * φ.rOut := by rw [hpow]; ring
        linarith
      · rw [ballBumpZpow_eq_zero φ ℓ (not_lt.1 hxt), mul_zero]
    · rw [ballBumpZpow_eq_zero φ k (not_lt.1 ht), zero_mul]
  refine homLittlewoodPaleyBlock_eq_zero_of_isVanishingOn φ j hvan
    ((φ.tsupport_littlewoodPaley_subset j).trans fun ξ ⟨hlo, _⟩ ↦ ?_)
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
  exact (zpow_mul_rOut_le φ hn₀ (k + (M : ℤ) + 2)).trans_lt ((mul_lt_mul_of_pos_right
    (zpow_lt_zpow_right₀ one_lt_two (by simp only [Nat.cast_add, Nat.cast_ofNat] at hjk; omega))
    φ.rIn_pos).trans_le hlo)

end BonyHelpers

/-! ### Subcritical paraproduct and remainder bounds on dyadic partial sums -/

section SubcriticalBonyBounds

/-- **Subcritical Bony paraproduct estimate on dyadic partial sums:** for `1 ≤ p < ∞` and
`s < dim_{\mathbb{R}} E / p`, there exist band offsets `M, L₀` and `C ≥ 0` independent of
`q, N, u, v` such that the low-high paraproduct sum `T^{(N)}` of the symmetric partial sums is
bounded in `\dot{B}^{2s - dim E / p}_{p,q}` by `C ‖u‖_{\dot{B}^s_{p,q}} ‖v‖_{\dot{B}^s_{p,q}}`,
with each summand annihilated by `\dot{\Delta}_j` outside `|k - j| < L₀`. -/
theorem exists_subcritical_paraproduct_bound (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hs_sub : s < (Module.finrank ℝ E : ℝ) / p.toReal) :
    let _ : Fact (1 ≤ 2 * p) := ⟨one_le_two.trans (by
      calc (2 : ℝ≥0∞) = 2 * 1 := (mul_one 2).symm
        _ ≤ 2 * p := mul_le_mul_of_nonneg_left Fact.out bot_le)⟩
    let _ : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
      rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
    ∃ (M L₀ : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (N : ℕ) {u v : 𝓢'(E, ℂ)},
        IsHomRealized φ u → u.MemHomBesov φ s p q → v.MemHomBesov φ s p q →
        ∀ (u2p v2p : ℤ → Lp ℂ (2 * p) (volume : Measure E))
          (vp : ℤ → Lp ℂ p (volume : Measure E)),
          (∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ u = u2p ℓ) →
          (∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k v = v2p k) →
          (∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k v = vp k) →
          let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
          let term : ℤ → Lp ℂ p (volume : Measure E) := fun k ↦
            ((Lp.memLp (∑ ℓ ∈ S.filter (· ≤ k - (M : ℤ) - 1), u2p ℓ)).mul (r := p)
              (Lp.memLp (v2p k))).toLp
              (fun x ↦ (∑ ℓ ∈ S.filter (· ≤ k - (M : ℤ) - 1), u2p ℓ) x * v2p k x)
          let T := ∑ k ∈ S, term k
          (∀ j k : ℤ, j + (L₀ : ℕ) ≤ k ∨ k + (L₀ : ℕ) ≤ j →
            homLittlewoodPaleyBlock ℂ φ j (term k : 𝓢'(E, ℂ)) = 0) ∧
          (T : 𝓢'(E, ℂ)).MemHomBesov φ (2 * s - (Module.finrank ℝ E : ℝ) / p.toReal) p q ∧
          homBesovSeminorm φ (2 * s - (Module.finrank ℝ E : ℝ) / p.toReal) p q (T : 𝓢'(E, ℂ)) ≤
            C * homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q v := by
  dsimp only
  let p₂ := 2 * p
  have hp₂_top : p₂ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp_top
  let _ : Fact (1 ≤ p₂) := fact_two_mul
  let _ : Fact (1 ≤ p₂ / 2) := ⟨by
    simpa only [p₂, ENNReal.mul_div_right_comm, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top,
      one_mul] using (Fact.out : 1 ≤ p)⟩
  let _ : ENNReal.HolderTriple p₂ p₂ p := holderTriple_two_mul p
  have hp₂_half : p₂ / 2 = p := by
    dsimp only [p₂]; rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  obtain ⟨n₀, hn₀⟩ := exists_overlap_radii φ
  let M : ℕ := n₀ + 4; let L₀ : ℕ := n₀ + 4
  have hs_lt : s < (Module.finrank ℝ E : ℝ) * p.toReal⁻¹ := by
    simpa only [div_eq_mul_inv] using hs_sub
  obtain ⟨C_S, hC_S, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_top_le (F := ℂ) φ hs_lt (q := ∞)
  obtain ⟨C_LP, hC_LP, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := ℂ) φ
  set dim : ℝ := (Module.finrank ℝ E : ℝ)
  set s_out : ℝ := 2 * s - dim / p.toReal
  set α : ℝ := dim * p.toReal⁻¹ - s
  set K : ℝ := C_LP * (2 * C_S) * (2 : ℝ) ^ (|s_out| * L₀)
  refine ⟨M, L₀, K * (2 * L₀ + 1), by positivity,
    fun {q} _ N {u v} hu_r hu_m hv_m u2p v2p vp hu2p hv2p hvp ↦ ?_⟩
  obtain ⟨hu_inf, hsem_inf⟩ := homBesovSeminorm_inf_le hu_m
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  set sumU := fun k ↦ ∑ ℓ ∈ S.filter (· ≤ k - (M : ℤ) - 1), u2p ℓ
  set term := fun k ↦ mulLp (r := p) (sumU k) (v2p k)
  set T := ∑ k ∈ S, term k
  have hzero : ∀ j k : ℤ, j + (L₀ : ℕ) ≤ k ∨ k + (L₀ : ℕ) ≤ j →
      homLittlewoodPaleyBlock ℂ φ j (term k : 𝓢'(E, ℂ)) = 0 := fun j k hjk ↦ by
    let _ : ENNReal.HolderTriple p₂ p₂ (p₂ / 2) := ⟨by
      rw [hp₂_half]; exact (inferInstance : ENNReal.HolderTriple p₂ p₂ p).inv_add_inv_eq_inv⟩
    refine (congrArg (homLittlewoodPaleyBlock ℂ φ j)
      (toTemperedDistribution_eq_of_ae_eq _ _ ?_)).trans
      (paraproduct_block_eq_zero φ hp₂_top hn₀ (N := N) hu2p hv2p hjk)
    exact (coeFn_mulLp (r := p) _ _).trans (coeFn_mulLp (r := p₂ / 2) _ _).symm
  obtain ⟨_, hvp_m⟩ := memHomBesov_iff.1 hv_m
  let _ : ENNReal.HolderTriple ∞ p p := ⟨by simp⟩
  have hsumU_top (k : ℤ) : ∃ s_top : Lp ℂ ∞ (volume : Measure E),
      (sumU k : E → ℂ) =ᵐ[volume] (s_top : E → ℂ) ∧
        ‖s_top‖ ≤ 2 * C_S * (2 : ℝ) ^ (α * (k : ℝ)) * homBesovSeminorm φ s p q u := by
    by_cases hk : -(N : ℤ) ≤ k - (M : ℤ) - 1
    · set m : ℤ := min (N : ℤ) (k - (M : ℤ) - 1)
      have hm_ge : -(N : ℤ) - 1 ≤ m := by omega
      have hm_le : m ≤ k := by omega
      obtain ⟨s₁, hs₁, hs₁_bd⟩ := hS hu_r hu_inf m
      obtain ⟨s₂, hs₂, hs₂_bd⟩ := hS hu_r hu_inf (-(N : ℤ) - 1)
      have hIoc : S.filter (· ≤ k - (M : ℤ) - 1) = Finset.Ioc (-(N : ℤ) - 1) m := by
        ext ℓ; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
      refine ⟨s₁ - s₂, ae_eq_of_td_eq <| ?_, ?_⟩
      · simp only [sumU, hIoc, Lp.toTemperedDistribution_sum, ← hu2p, ← sum_apply,
          sum_homLittlewoodPaleyBlock_Ioc (F := ℂ) φ hm_ge, sub_apply, hs₁, hs₂,
          Lp.toTemperedDistribution_sub]
      · have hα_pos : 0 < α := sub_pos.2 hs_lt
        have hpow {a : ℤ} (ha : a ≤ k) : (2 : ℝ) ^ (α * a) ≤ (2 : ℝ) ^ (α * k) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_left (by exact_mod_cast ha) hα_pos.le)
        have h1 := hs₁_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hpow hm_le) hC_S)
          hsem_inf (homBesovSeminorm_nonneg _) (by positivity))
        have h2 := hs₂_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hpow (by omega)) hC_S)
          hsem_inf (homBesovSeminorm_nonneg _) (by positivity))
        exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    · refine ⟨0, ?_, by
        rw [norm_zero]; exact mul_nonneg (by positivity) (homBesovSeminorm_nonneg _)⟩
      have hfilt : S.filter (· ≤ k - (M : ℤ) - 1) = ∅ := by
        ext ℓ; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [show sumU k = 0 from by dsimp only [sumU]; rw [hfilt, Finset.sum_empty]]
      exact (Lp.coeFn_zero ℂ p₂ volume).trans (Lp.coeFn_zero ℂ ∞ volume).symm
  choose s_top hs_ae hs_bd using hsumU_top
  have hterm_eq (k : ℤ) :
      (term k : 𝓢'(E, ℂ)) = (mulLp (r := p) (s_top k) (vp k) : 𝓢'(E, ℂ)) :=
    toTemperedDistribution_eq_of_ae_eq (term k) (mulLp (r := p) (s_top k) (vp k)) <| by
      filter_upwards [coeFn_mulLp (r := p) (sumU k) (v2p k),
        coeFn_mulLp (r := p) (s_top k) (vp k), hs_ae k,
        ae_eq_of_td_eq ((hv2p k).symm.trans (hvp k))] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4]
  choose w hw hwn using fun (j k : ℤ) ↦ hLP (p := p) j (mulLp (r := p) (s_top k) (vp k))
  set f' := fun j : ℤ ↦ ∑ k ∈ S.filter (fun k ↦ j - L₀ ≤ k ∧ k ≤ j + L₀), w j k
  have hf' (j : ℤ) : homLittlewoodPaleyBlock ℂ φ j (T : 𝓢'(E, ℂ)) = f' j := by
    simp only [T, Lp.toTemperedDistribution_sum, map_sum]
    have hnot : ∀ k ∈ S, k ∉ S.filter (fun k ↦ j - L₀ ≤ k ∧ k ≤ j + L₀) →
        homLittlewoodPaleyBlock ℂ φ j (term k : 𝓢'(E, ℂ)) = 0 := fun k hk hno ↦ by
      simp only [Finset.mem_filter, hk, true_and, not_and_or, not_le] at hno
      exact hzero j k (hno.elim (fun h ↦ Or.inr (by omega)) (fun h ↦ Or.inl (by omega)))
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hnot]
    simp only [f', Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hterm_eq k, hw j k]
  have hle (j : ℤ) : (2 : ℝ) ^ (s_out * j) * ‖f' j‖ ≤
      (K * homBesovSeminorm φ s p q u) *
        ∑ d ∈ Finset.Icc (-(L₀ : ℤ)) L₀, (2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ)) * ‖vp (j + d)‖ := by
    have h1 : (2 : ℝ) ^ (s_out * j) * ‖f' j‖ ≤
        ∑ d ∈ Finset.Icc (-(L₀ : ℤ)) L₀, (2 : ℝ) ^ (s_out * j) * ‖w j (j + d)‖ := by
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
    have hpow : (2 : ℝ) ^ (s_out * j) ≤
        (2 : ℝ) ^ (|s_out| * L₀) * (2 : ℝ) ^ (s_out * ((j + d : ℤ) : ℝ)) :=
      Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two s_out (abs_sub_le_iff.2
        ⟨by rw [sub_le_iff_le_add]; exact_mod_cast (show j ≤ (L₀ : ℤ) + (j + d) by omega),
         by rw [sub_le_iff_le_add]; exact_mod_cast (show j + d ≤ (L₀ : ℤ) + j by omega)⟩)
    have hwk := (hwn j (j + d)).trans (mul_le_mul_of_nonneg_left ((norm_mulLp_le (s_top (j + d))
      (vp (j + d))).trans (mul_le_mul_of_nonneg_right (hs_bd (j + d)) (norm_nonneg _))) hC_LP)
    have hs_split :
        (2 : ℝ) ^ (s_out * ((j + d : ℤ) : ℝ)) * (2 : ℝ) ^ (α * ((j + d : ℤ) : ℝ)) =
          (2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; simp only [s_out, α, div_eq_mul_inv]; ring
    exact (mul_le_mul hpow hwk (norm_nonneg _) (by positivity)).trans_eq <| by
      rw [show (2 : ℝ) ^ (|s_out| * L₀) * (2 : ℝ) ^ (s_out * ((j + d : ℤ) : ℝ)) *
          (C_LP * (2 * C_S * (2 : ℝ) ^ (α * (j + d : ℤ)) *
            homBesovSeminorm φ s p q u * ‖vp (j + d)‖)) =
          K * homBesovSeminorm φ s p q u * ((2 : ℝ) ^ (s_out * ((j + d : ℤ) : ℝ)) *
            (2 : ℝ) ^ (α * ((j + d : ℤ) : ℝ)) * ‖vp (j + d)‖) by simp only [K]; ring, hs_split]
  obtain ⟨f_b, hf_b, hmem_v⟩ := memHomBesov_iff.1 hv_m
  have hvp_eq (k : ℤ) : vp k = f_b k := lp_eq_of_td_eq ((hvp k).symm.trans (hf_b k))
  simp_rw [hvp_eq] at hle
  set W : ℤ → lp (fun _ : ℤ ↦ ℝ) q := fun d ↦
    ⟨fun j ↦ (2 : ℝ) ^ (s * ((j + d : ℤ) : ℝ)) * ‖f_b (j + d)‖, by
      change Memℓp _ q; simpa only [Set.indicator_univ, Function.comp_def] using
        hmem_v.indicator_comp (g := fun j : ℤ ↦ j + d) (s := Set.univ)
          fun _ _ _ _ h ↦ by dsimp only at h; omega⟩
  set w_sum := ∑ d ∈ Finset.Icc (-(L₀ : ℤ)) L₀, W d
  obtain ⟨hmem_T, hsem_T⟩ := memHomBesov_and_seminorm_le_of_weighted_le hf'
    (w := (K * homBesovSeminorm φ s p q u) • w_sum)
    (fun j ↦ by
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, w_sum, lp.coeFn_sum, Finset.sum_apply]
      refine mul_nonneg (mul_nonneg (by positivity) (homBesovSeminorm_nonneg _))
        (Finset.sum_nonneg fun d _ ↦ ?_)
      dsimp only [W]; positivity)
    (fun j ↦ (hle j).trans_eq (by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      w_sum, lp.coeFn_sum, Finset.sum_apply, W]))
  have hW_norm (d : ℤ) : ‖W d‖ ≤ homBesovSeminorm φ s p q v := by
    rw [← lp_norm_weighted_eq_homBesovSeminorm hf_b hmem_v]
    exact lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ) (g := fun j : ℤ ↦ j + d)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      fun _ ↦ by simp only [Set.indicator_univ, Function.comp_apply]; rfl
  have hcard : (Finset.Icc (-(L₀ : ℤ)) L₀).card = 2 * L₀ + 1 := by rw [Int.card_Icc]; omega
  refine ⟨hzero, hmem_T, hsem_T.trans ?_⟩
  rw [show ‖(K * homBesovSeminorm φ s p q u) • w_sum‖ =
      K * homBesovSeminorm φ s p q u * ‖w_sum‖ by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) (homBesovSeminorm_nonneg _))]]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ hW_norm d))
    (mul_nonneg (by positivity) (homBesovSeminorm_nonneg _))).trans_eq <| by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]; push_cast; ring

private lemma exists_subcritical_remainder_bound_of_triple (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p p' r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p p' r] (hp_top : p ≠ ∞) (hrp : r ≤ p) (hpp' : p ≤ p')
    (hgap : 0 < 2 * s + (Module.finrank ℝ E : ℝ) * (p'.toReal⁻¹ - p.toReal⁻¹)) (M : ℕ) :
    let _ : Fact (1 ≤ 2 * p) := fact_two_mul
    let _ : ENNReal.HolderTriple (2 * p) (2 * p) p := holderTriple_two_mul p
    let α : ℝ := 2 * s + (Module.finrank ℝ E : ℝ) * (p'.toReal⁻¹ - p.toReal⁻¹)
    let s_out : ℝ := 2 * s - (Module.finrank ℝ E : ℝ) / p.toReal
    ∃ (L_R : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
      ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (N : ℕ) {u v : 𝓢'(E, ℂ)},
        u.MemHomBesov φ s p q → v.MemHomBesov φ s p q →
        ∀ (u2p v2p : ℤ → Lp ℂ (2 * p) (volume : Measure E))
          (up vp : ℤ → Lp ℂ p (volume : Measure E)),
          (∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k u = u2p k) →
          (∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ v = v2p ℓ) →
          (∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k u = up k) →
          (∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ v = vp ℓ) →
          let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
          let term : ℤ → ℤ → Lp ℂ p (volume : Measure E) := fun k ℓ ↦
            ((Lp.memLp (u2p k)).mul (r := p) (Lp.memLp (v2p ℓ))).toLp
              (fun x ↦ u2p k x * v2p ℓ x)
          let R : Lp ℂ p (volume : Measure E) := ∑ k ∈ S,
            ∑ ℓ ∈ S.filter (fun ℓ ↦ k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ)), term k ℓ
          (∀ j k ℓ : ℤ, ℓ ≤ k + (M : ℤ) → k + (L_R : ℕ) ≤ j →
            homLittlewoodPaleyBlock ℂ φ j (term k ℓ : 𝓢'(E, ℂ)) = 0) ∧
          (∀ (j k ℓ : ℤ) (w : Lp ℂ p (volume : Measure E)),
            k - (M : ℤ) ≤ ℓ → ℓ ≤ k + (M : ℤ) →
            homLittlewoodPaleyBlock ℂ φ j (term k ℓ : 𝓢'(E, ℂ)) = w →
            (2 : ℝ) ^ (s_out * j) * ‖w‖ ≤
              K * (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) *
                ((2 : ℝ) ^ (s * k) * ‖up k‖) * homBesovSeminorm φ s p q v) ∧
          (R : 𝓢'(E, ℂ)).MemHomBesov φ s_out p q ∧
          homBesovSeminorm φ s_out p q (R : 𝓢'(E, ℂ)) ≤
            C * homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q v := by
  dsimp only
  let p₂ := 2 * p
  have hp₂_top : p₂ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp_top
  let _ : Fact (1 ≤ p₂) := fact_two_mul
  let _ : Fact (1 ≤ p₂ / 2) := ⟨by
    simpa only [p₂, ENNReal.mul_div_right_comm, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top,
      one_mul] using (Fact.out : 1 ≤ p)⟩
  let _ : ENNReal.HolderTriple p₂ p₂ p := holderTriple_two_mul p
  have hp₂_half : p₂ / 2 = p := by
    dsimp only [p₂]; rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  obtain ⟨n₀, hn₀⟩ := exists_overlap_radii φ
  let L_R : ℕ := M + n₀ + 4
  set dim : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := 2 * s + dim * (p'.toReal⁻¹ - p.toReal⁻¹)
  set s_out : ℝ := 2 * s - dim / p.toReal
  have hr_inv : r.toReal⁻¹ - p.toReal⁻¹ = p'.toReal⁻¹ := by
    have hp_t : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'
    have hp'_t : p'⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'
    calc r.toReal⁻¹ - p.toReal⁻¹ = (r⁻¹).toReal - (p⁻¹).toReal := by simp [ENNReal.toReal_inv]
      _ = (p⁻¹ + p'⁻¹).toReal - (p⁻¹).toReal := by
          rw [ENNReal.HolderTriple.inv_add_inv_eq_inv p p' r]
      _ = (p⁻¹).toReal + (p'⁻¹).toReal - (p⁻¹).toReal := by rw [ENNReal.toReal_add hp_t hp'_t]
      _ = p'.toReal⁻¹ := by rw [add_sub_cancel_left, ENNReal.toReal_inv]
  obtain ⟨C_B1, hC_B1, hB1⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := ℂ) φ hrp
  obtain ⟨C_B2, hC_B2, hB2⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := ℂ) φ hpp'
  obtain ⟨C_L, hC_L, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := ℂ) φ
  set K : ℝ := C_B1 * C_L * C_B2 * (2 : ℝ) ^ (|s - α| * (M : ℝ))
  set c : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (α * (L_R : ℝ)) * ((2 : ℝ) ^ (-α)) ^ n
  have hc_sum : Summable c := (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hgap))).mul_left _
  set C_tot : ℝ := (2 * (M : ℝ) + 1) * K * (∑' n : ℕ, c n)
  refine ⟨L_R, C_tot, K, mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity),
    by positivity, fun {q} _ N {u v} hu hv u2p v2p up vp hu2p hv2p hup hvp ↦ ?_⟩
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  set J := fun k : ℤ ↦ S.filter (fun ℓ ↦ k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ))
  set term := fun k ℓ : ℤ ↦ mulLp (r := p) (u2p k) (v2p ℓ)
  set R : Lp ℂ p (volume : Measure E) := ∑ k ∈ S, ∑ ℓ ∈ J k, term k ℓ
  have hzero : ∀ j k ℓ : ℤ, ℓ ≤ k + (M : ℤ) → k + (L_R : ℕ) ≤ j →
      homLittlewoodPaleyBlock ℂ φ j (term k ℓ : 𝓢'(E, ℂ)) = 0 := fun j k ℓ hℓ hjk ↦ by
    let _ : ENNReal.HolderTriple p₂ p₂ (p₂ / 2) := ⟨by
      rw [hp₂_half]; exact (inferInstance : ENNReal.HolderTriple p₂ p₂ p).inv_add_inv_eq_inv⟩
    refine (congrArg (homLittlewoodPaleyBlock ℂ φ j)
      (toTemperedDistribution_eq_of_ae_eq _ _ ?_)).trans
      (remainder_block_eq_zero φ hp₂_top hn₀ M hu2p hv2p hℓ hjk)
    exact (coeFn_mulLp (r := p) _ _).trans (coeFn_mulLp (r := p₂ / 2) _ _).symm
  choose vp' hvp' hvp'_bd using fun ℓ : ℤ ↦ hB2 ℓ v (vp ℓ) (hvp ℓ)
  have hterm_eq (k ℓ : ℤ) :
      (term k ℓ : 𝓢'(E, ℂ)) = (mulLp (r := r) (up k) (vp' ℓ) : 𝓢'(E, ℂ)) :=
    toTemperedDistribution_eq_of_ae_eq (term k ℓ) (mulLp (r := r) (up k) (vp' ℓ)) <| by
      filter_upwards [coeFn_mulLp (r := p) (u2p k) (v2p ℓ),
        coeFn_mulLp (r := r) (up k) (vp' ℓ),
        ae_eq_of_td_eq ((hu2p k).symm.trans (hup k)),
        ae_eq_of_td_eq ((hv2p ℓ).symm.trans (hvp' ℓ))] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4]
  have hw_le (j k ℓ : ℤ) (w : Lp ℂ p (volume : Measure E))
      (hlo : k - (M : ℤ) ≤ ℓ) (hhi : ℓ ≤ k + (M : ℤ))
      (hw : homLittlewoodPaleyBlock ℂ φ j (term k ℓ : 𝓢'(E, ℂ)) = w) :
      (2 : ℝ) ^ (s_out * j) * ‖w‖ ≤
        K * (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) *
          ((2 : ℝ) ^ (s * k) * ‖up k‖) * homBesovSeminorm φ s p q v := by
    obtain ⟨w_r, hw_r, hw_rn⟩ := hLP (p := r) j (mulLp (r := r) (up k) (vp' ℓ))
    obtain ⟨w_p, hw_p, hw_pn⟩ :=
      hB1 j (term k ℓ : 𝓢'(E, ℂ)) w_r (by rw [hterm_eq k ℓ, hw_r])
    have hweq : w = w_p := lp_eq_of_td_eq (hw.symm.trans hw_p)
    have hvp_bd : ‖vp ℓ‖ ≤ (2 : ℝ) ^ (-(s * (ℓ : ℝ))) * homBesovSeminorm φ s p q v := by
      have h1 := rpow_mul_norm_block_le_homBesovSeminorm hv (hvp ℓ)
      calc ‖vp ℓ‖ = (2 : ℝ) ^ (-(s * (ℓ : ℝ))) * ((2 : ℝ) ^ (s * (ℓ : ℝ)) * ‖vp ℓ‖) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ (-(s * (ℓ : ℝ))) * homBesovSeminorm φ s p q v := by gcongr
    have hnorm_w : ‖w‖ ≤ C_B1 * C_L * C_B2 *
        (2 : ℝ) ^ (dim * p'.toReal⁻¹ * j) *
        (2 : ℝ) ^ (dim * (p.toReal⁻¹ - p'.toReal⁻¹) * ℓ) *
        (2 : ℝ) ^ (-(s * (ℓ : ℝ))) * ‖up k‖ * homBesovSeminorm φ s p q v := by
      rw [← hweq, hr_inv] at hw_pn
      have h1 := hw_pn.trans (mul_le_mul_of_nonneg_left
        (hw_rn.trans (mul_le_mul_of_nonneg_left ((norm_mulLp_le (up k) (vp' ℓ)).trans
          (mul_le_mul_of_nonneg_left ((hvp'_bd ℓ).trans (mul_le_mul_of_nonneg_left hvp_bd
            (by positivity))) (norm_nonneg _))) hC_L)) (by positivity))
      exact h1.trans_eq (by ring)
    have hexp_diff :
        s_out * (j : ℝ) + dim * p'.toReal⁻¹ * (j : ℝ) +
          dim * (p.toReal⁻¹ - p'.toReal⁻¹) * (ℓ : ℝ) + -(s * (ℓ : ℝ)) - s * (k : ℝ) =
          α * ((j - k : ℤ) : ℝ) + (s - α) * ((ℓ - k : ℤ) : ℝ) := by
      simp only [s_out, α, div_eq_mul_inv, Int.cast_sub]; ring
    have hdiff_le : (s - α) * ((ℓ - k : ℤ) : ℝ) ≤ |s - α| * (M : ℝ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by exact_mod_cast (by omega : -(M : ℤ) ≤ ℓ - k),
        by exact_mod_cast (by omega : ℓ - k ≤ (M : ℤ))⟩) (abs_nonneg _)
    have hexp_bound : (2 : ℝ) ^ (s_out * j) * (2 : ℝ) ^ (dim * p'.toReal⁻¹ * j) *
        (2 : ℝ) ^ (dim * (p.toReal⁻¹ - p'.toReal⁻¹) * ℓ) * (2 : ℝ) ^ (-(s * (ℓ : ℝ))) ≤
        (2 : ℝ) ^ (|s - α| * (M : ℝ)) * (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) *
          (2 : ℝ) ^ (s * k) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      linarith [hexp_diff, hdiff_le]
    refine (mul_le_mul_of_nonneg_left hnorm_w (by positivity)).trans ?_
    calc (2 : ℝ) ^ (s_out * j) * (C_B1 * C_L * C_B2 * (2 : ℝ) ^ (dim * p'.toReal⁻¹ * j) *
          (2 : ℝ) ^ (dim * (p.toReal⁻¹ - p'.toReal⁻¹) * ℓ) * (2 : ℝ) ^ (-(s * (ℓ : ℝ))) *
          ‖up k‖ * homBesovSeminorm φ s p q v)
        = (C_B1 * C_L * C_B2) *
            ((2 : ℝ) ^ (s_out * j) * (2 : ℝ) ^ (dim * p'.toReal⁻¹ * j) *
              (2 : ℝ) ^ (dim * (p.toReal⁻¹ - p'.toReal⁻¹) * ℓ) * (2 : ℝ) ^ (-(s * (ℓ : ℝ)))) *
            ‖up k‖ * homBesovSeminorm φ s p q v := by ring
      _ ≤ (C_B1 * C_L * C_B2) *
            ((2 : ℝ) ^ (|s - α| * (M : ℝ)) * (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) *
              (2 : ℝ) ^ (s * k)) *
            ‖up k‖ * homBesovSeminorm φ s p q v := by
          gcongr; exact homBesovSeminorm_nonneg _
      _ = K * (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) *
            ((2 : ℝ) ^ (s * k) * ‖up k‖) * homBesovSeminorm φ s p q v := by
          simp only [K]; ring
  obtain ⟨f_u, hf_u, hmem_u⟩ := memHomBesov_iff.1 hu
  have hup_eq (k : ℤ) : up k = f_u k := lp_eq_of_td_eq ((hup k).symm.trans (hf_u k))
  let w_blk := fun (j k ℓ : ℤ) ↦ homLittlewoodPaleyBlockLp ℂ φ j p (term k ℓ)
  let f' : ℤ → Lp ℂ p (volume : Measure E) :=
    fun j ↦ ∑ k ∈ S.filter (fun k ↦ j - (L_R : ℤ) < k), ∑ ℓ ∈ J k, w_blk j k ℓ
  have hf' (j : ℤ) : homLittlewoodPaleyBlock ℂ φ j (R : 𝓢'(E, ℂ)) = f' j := by
    simp only [R, Lp.toTemperedDistribution_sum, map_sum]
    have hnot : ∀ k ∈ S, k ∉ S.filter (fun k ↦ j - (L_R : ℤ) < k) →
        ∑ ℓ ∈ J k, homLittlewoodPaleyBlock ℂ φ j (term k ℓ : 𝓢'(E, ℂ)) = 0 :=
      fun k hk hno ↦ Finset.sum_eq_zero fun ℓ hℓ ↦
        hzero j k ℓ (Finset.mem_filter.1 hℓ).2.2
          (by simp only [Finset.mem_filter, hk, true_and, not_lt] at hno; omega)
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hnot]
    simp only [f', Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦
      (toTemperedDistribution_homLittlewoodPaleyBlockLp φ j p _).symm
  let a_u : lp (fun _ : ℤ ↦ ℝ) q := ⟨fun k ↦ (2 : ℝ) ^ (s * k) * ‖f_u k‖, hmem_u⟩
  let w_seq : ℤ → ℝ := fun j ↦ (2 : ℝ) ^ (s_out * j) * ‖f' j‖
  have hM_card (k : ℤ) : ((J k).card : ℝ) ≤ 2 * (M : ℝ) + 1 :=
    mod_cast (Finset.card_le_card fun ℓ hℓ ↦ Finset.mem_Icc.2
      (Finset.mem_filter.1 hℓ).2).trans_eq (by rw [Int.card_Icc]; omega)
  have hsv : 0 ≤ homBesovSeminorm φ s p q v := homBesovSeminorm_nonneg _
  let d : ℕ → ℝ := fun n ↦ ((2 * (M : ℝ) + 1) * K * homBesovSeminorm φ s p q v) * c n
  have hd_nn (n : ℕ) : 0 ≤ d n :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hsv) (by positivity)
  have hw_conv (j : ℤ) : ∃ F_j : Finset ℕ,
      w_seq j ≤ ∑ n ∈ F_j, d n * a_u (j + -(L_R : ℤ) + (n : ℤ)) := by
    let K_j := S.filter (fun k ↦ j - (L_R : ℤ) < k)
    refine ⟨K_j.image (fun k ↦ (k - (j - (L_R : ℤ))).toNat), ?_⟩
    have ha_up (k : ℤ) : (a_u k : ℝ) = (2 : ℝ) ^ (s * k) * ‖up k‖ := by
      change (2 : ℝ) ^ (s * k) * ‖f_u k‖ = _
      rw [hup_eq k]
    have h1 : w_seq j ≤ (2 * (M : ℝ) + 1) * K * homBesovSeminorm φ s p q v *
        ∑ k ∈ K_j, (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) * a_u k := by
      calc w_seq j ≤ (2 : ℝ) ^ (s_out * j) * ∑ k ∈ K_j, ∑ ℓ ∈ J k, ‖w_blk j k ℓ‖ :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _)) (by positivity)
        _ = ∑ k ∈ K_j, ∑ ℓ ∈ J k, (2 : ℝ) ^ (s_out * j) * ‖w_blk j k ℓ‖ := by
            simp_rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ K_j, ∑ ℓ ∈ J k,
              K * (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) * a_u k * homBesovSeminorm φ s p q v := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun ℓ hℓ ↦ ?_
            have hmem := (Finset.mem_filter.1 hℓ).2
            rw [ha_up k]
            exact hw_le j k ℓ (w_blk j k ℓ) hmem.1 hmem.2
              (toTemperedDistribution_homLittlewoodPaleyBlockLp φ j p _).symm
        _ = ∑ k ∈ K_j, ((J k).card : ℝ) *
              (K * homBesovSeminorm φ s p q v * ((2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) * a_u k)) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ k ∈ K_j, (2 * (M : ℝ) + 1) *
              (K * homBesovSeminorm φ s p q v * ((2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) * a_u k)) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (hM_card k) (by dsimp only [a_u]; positivity)
        _ = (2 * (M : ℝ) + 1) * K * homBesovSeminorm φ s p q v *
              ∑ k ∈ K_j, (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) * a_u k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hbij : ∑ k ∈ K_j, (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) * a_u k =
        ∑ n ∈ K_j.image (fun k ↦ (k - (j - (L_R : ℤ))).toNat),
          c n * a_u (j + -(L_R : ℤ) + (n : ℤ)) :=
      Finset.sum_bij (fun k _ ↦ (k - (j - (L_R : ℤ))).toNat)
        (fun k hk ↦ Finset.mem_image_of_mem _ hk) (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := (Finset.mem_filter.1 hk₁).2; have := (Finset.mem_filter.1 hk₂).2; omega)
        (fun n hn ↦ by obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn; exact ⟨k, hk, rfl⟩)
        fun k hk ↦ by
          have hk' : j - (L_R : ℤ) < k := (Finset.mem_filter.1 hk).2
          have hkeq : k = j + -(L_R : ℤ) + ((k - (j - (L_R : ℤ))).toNat : ℤ) := by omega
          have hexp : (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) =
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
  obtain ⟨hw_mem, hw_norm⟩ := lp_norm_conv_nat_le a_u (fun _ ↦ by dsimp only [a_u]; positivity)
    hd_nn (hc_sum.mul_left _) (-(L_R : ℤ)) (fun _ ↦ by positivity) hw_conv
  obtain ⟨hmem_R, hsem_R⟩ := memHomBesov_and_seminorm_le_of_weighted_le hf'
    (w := ⟨w_seq, hw_mem⟩) (fun _ ↦ by positivity) (fun _ ↦ le_rfl)
  refine ⟨hzero, hw_le, hmem_R, hsem_R.trans (hw_norm.trans_eq ?_)⟩
  rw [tsum_mul_left, lp_norm_weighted_eq_homBesovSeminorm hf_u hmem_u]
  simp only [C_tot]; ring

/-- **Subcritical Bony remainder estimate on dyadic partial sums:** for `1 ≤ p < ∞` and
`max 0 (dim_{\mathbb{R}} E * (2 / p - 1)) < 2 * s`, there exist `L_R : ℕ`, `C, K ≥ 0`, and
`α > 0` independent of `q, N, u, v` such that the resonant remainder `R^{(N)}` of width `M`
belongs to `\dot{B}^{2s - dim E / p}_{p,q}` with uniform bound
`C ‖u‖_{\dot{B}^s_{p,q}} ‖v‖_{\dot{B}^s_{p,q}}`, vanishes under `\dot{\Delta}_j` for
`k + L_R ≤ j`, and obeys the geometric decay bound `2^{α (j - k)}` per resonant pair. -/
theorem exists_subcritical_remainder_bound (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hgap : max 0 ((Module.finrank ℝ E : ℝ) * (2 / p.toReal - 1)) < 2 * s) (M : ℕ) :
    let _ : Fact (1 ≤ 2 * p) := ⟨one_le_two.trans (by
      calc (2 : ℝ≥0∞) = 2 * 1 := (mul_one 2).symm
        _ ≤ 2 * p := mul_le_mul_of_nonneg_left Fact.out bot_le)⟩
    let _ : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
      rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
    ∃ (L_R : ℕ) (C K α : ℝ), 0 ≤ C ∧ 0 ≤ K ∧ 0 < α ∧
      ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (N : ℕ) {u v : 𝓢'(E, ℂ)},
        u.MemHomBesov φ s p q → v.MemHomBesov φ s p q →
        ∀ (u2p v2p : ℤ → Lp ℂ (2 * p) (volume : Measure E))
          (up vp : ℤ → Lp ℂ p (volume : Measure E)),
          (∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k u = u2p k) →
          (∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ v = v2p ℓ) →
          (∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k u = up k) →
          (∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ v = vp ℓ) →
          let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
          let term : ℤ → ℤ → Lp ℂ p (volume : Measure E) := fun k ℓ ↦
            ((Lp.memLp (u2p k)).mul (r := p) (Lp.memLp (v2p ℓ))).toLp
              (fun x ↦ u2p k x * v2p ℓ x)
          let R : Lp ℂ p (volume : Measure E) := ∑ k ∈ S,
            ∑ ℓ ∈ S.filter (fun ℓ ↦ k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ)), term k ℓ
          (∀ j k ℓ : ℤ, ℓ ≤ k + (M : ℤ) → k + (L_R : ℕ) ≤ j →
            homLittlewoodPaleyBlock ℂ φ j (term k ℓ : 𝓢'(E, ℂ)) = 0) ∧
          (∀ (j k ℓ : ℤ) (w : Lp ℂ p (volume : Measure E)),
            k - (M : ℤ) ≤ ℓ → ℓ ≤ k + (M : ℤ) →
            homLittlewoodPaleyBlock ℂ φ j (term k ℓ : 𝓢'(E, ℂ)) = w →
            (2 : ℝ) ^ ((2 * s - (Module.finrank ℝ E : ℝ) / p.toReal) * j) * ‖w‖ ≤
              K * (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) *
                ((2 : ℝ) ^ (s * k) * ‖up k‖) * homBesovSeminorm φ s p q v) ∧
          (R : 𝓢'(E, ℂ)).MemHomBesov φ (2 * s - (Module.finrank ℝ E : ℝ) / p.toReal) p q ∧
          homBesovSeminorm φ (2 * s - (Module.finrank ℝ E : ℝ) / p.toReal) p q (R : 𝓢'(E, ℂ)) ≤
            C * homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q v := by
  dsimp only
  have htwo_s : 0 < 2 * s := (le_max_left 0 _).trans_lt hgap
  have hdim_gap : (Module.finrank ℝ E : ℝ) * (2 / p.toReal - 1) < 2 * s :=
    (le_max_right _ _).trans_lt hgap
  by_cases hp2 : 2 ≤ p
  · let _ : Fact (1 ≤ p / 2) := ⟨by
      rwa [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]⟩
    let _ : ENNReal.HolderTriple p p (p / 2) := ⟨by
      rw [ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero),
        ENNReal.div_eq_inv_mul, ← two_mul, mul_comm (2 : ℝ≥0∞)]⟩
    have hrp : p / 2 ≤ p := ENNReal.div_le_of_le_mul (by
      calc p ≤ p + p := le_self_add
        _ = p * 2 := (mul_two p).symm)
    have hα : 0 < 2 * s + (Module.finrank ℝ E : ℝ) * (p.toReal⁻¹ - p.toReal⁻¹) := by
      simpa only [sub_self, mul_zero, add_zero] using htwo_s
    obtain ⟨L_R, C, K, hC, hK, hres⟩ :=
      exists_subcritical_remainder_bound_of_triple φ hp_top hrp le_rfl hα M
    exact ⟨L_R, C, K, 2 * s + (Module.finrank ℝ E : ℝ) * (p.toReal⁻¹ - p.toReal⁻¹),
      hC, hK, hα, hres⟩
  · have hp_lt : p < 2 := lt_of_not_ge hp2
    set p' : ℝ≥0∞ := p.conjExponent
    have hp_conj : p.HolderConjugate p' := ENNReal.HolderConjugate.conjExponent Fact.out
    let _ : ENNReal.HolderTriple p p' 1 := hp_conj
    let _ : Fact (1 ≤ p') := ⟨ENNReal.HolderConjugate.one_le p' p⟩
    have hrp : (1 : ℝ≥0∞) ≤ p := Fact.out
    have hp'_inv : p'.toReal⁻¹ = 1 - p.toReal⁻¹ := by
      have hp_t : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'
      have hp'_t : p'⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'
      have hsum : p.toReal⁻¹ + p'.toReal⁻¹ = 1 := by
        calc p.toReal⁻¹ + p'.toReal⁻¹ = (p⁻¹).toReal + (p'⁻¹).toReal := by simp [ENNReal.toReal_inv]
          _ = (p⁻¹ + p'⁻¹).toReal := (ENNReal.toReal_add hp_t hp'_t).symm
          _ = (1 : ℝ≥0∞).toReal := by rw [hp_conj.inv_add_inv_eq_one]
          _ = 1 := ENNReal.toReal_one
      linarith
    have hpp' : p ≤ p' := by
      rw [← ENNReal.inv_le_inv,
        ← ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne')
          (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne'),
        ENNReal.toReal_inv, ENNReal.toReal_inv, hp'_inv]
      have hp_inv_gt : (1 / 2 : ℝ) < p.toReal⁻¹ := by
        have hp_lt_real : p.toReal < 2 := by
          simpa using (ENNReal.toReal_strict_mono ENNReal.ofNat_ne_top hp_lt)
        have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
        exact (one_div_lt_one_div_of_lt hp_pos hp_lt_real).trans_eq (by ring)
      linarith
    have hα : 0 < 2 * s + (Module.finrank ℝ E : ℝ) * (p'.toReal⁻¹ - p.toReal⁻¹) := by
      rw [hp'_inv]
      have heq : 2 * s + (Module.finrank ℝ E : ℝ) * (1 - p.toReal⁻¹ - p.toReal⁻¹) =
          2 * s - (Module.finrank ℝ E : ℝ) * (2 / p.toReal - 1) := by
        rw [div_eq_mul_inv]; ring
      linarith [hdim_gap, heq]
    obtain ⟨L_R, C, K, hC, hK, hres⟩ :=
      exists_subcritical_remainder_bound_of_triple φ hp_top hrp hpp' hα M
    exact ⟨L_R, C, K, 2 * s + (Module.finrank ℝ E : ℝ) * (p'.toReal⁻¹ - p.toReal⁻¹),
      hC, hK, hα, hres⟩

end SubcriticalBonyBounds

end TemperedDistribution

end
