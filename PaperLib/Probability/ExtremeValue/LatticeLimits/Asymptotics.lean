module

public import PaperLib.Probability.ExtremeValue.LatticeLimits.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Analysis.SpecialFunctions.LambertW
import PaperLib.Probability.ExtremeValue.LatticeLimits.BorelCantelli
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Probability.Distributions.Geometric.Cdf
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Discrete Lattice Extreme-Value Envelopes, Almost-Sure Laws, and Geometric/Poisson Realizations

This module completes the discrete lattice extreme-value suite over
`PaperLib.Probability.ExtremeValue.LatticeLimits.Basic` and
`PaperLib.Probability.ExtremeValue.LatticeLimits.BorelCantelli`:

1. **Almost-sure geometric-ratio block-maximum law** (`\label{thm:evt-geometric-ratio-as}`):
   `ae_tendsto_blockMax_div_of_tendsto_survivalFun_ratio`, proving
   `blockMax Y k ω / (log (k + 1) / log r⁻¹) → 1` almost surely whenever
   `survivalFun μ (n + 1) / survivalFun μ n → r ∈ (0, 1)`.
2. **Almost-sure super-exponential power-factorial block-maximum law**
   (`\label{thm:evt-power-factorial-as}`):
   `tendsto_genInvDecreasing_powerFactorial_div` (Lambert-$W$ asymptotic
   `b k / (log (k + 1) / log (log (k + 1))) → 1`) and `ae_tendsto_blockMax_div_of_powerFactorial`,
   proving both `blockMax Y k ω / b k → 1` and
   `blockMax Y k ω / (log (k + 1) / log (log (k + 1))) → 1` almost surely whenever
   `survivalFun μ n / (α * γ ^ n * (1 / n) ^ (n + δ)) → 1` (`α > 0`, `γ > 0`, `δ ≥ 0`).
3. **Concrete geometric and Poisson realizations** (`\label{prop:evt-geometric-poisson-witnesses}`):
   - Real-cast geometric law `(geometricMeasure p).map ((↑) : ℕ → ℝ)` (`0 < p < 1`): exact survival
     formula `survivalFun = (1 - p) ^ (n + 1)`, exact Anderson Gumbel sandwich with `r = 1 - p`,
     convergence in probability, and almost-sure logarithmic block-maximum law.
   - Real-cast Poisson law `(poissonMeasure lam).map ((↑) : ℕ → ℝ)` (`0 < lam`): exact tail
     equivalence `survivalFun μ n / (exp (-lam) * lam ^ (n + 1) / (n + 1)!) → 1`, Stirling
     power-factorial profile equivalence with `δ = 3 / 2`, `r = 0` Anderson–Serfozo envelopes,
     and the almost-sure iterated-logarithmic law
     `blockMax Y k ω / (log (k + 1) / log (log (k + 1))) → 1`.

## Main declarations

* `ProbabilityTheory.ae_tendsto_blockMax_div_of_tendsto_survivalFun_ratio`: almost-sure logarithmic
  block-maximum law under geometric survival ratio `r ∈ (0, 1)`.
* `ProbabilityTheory.tendsto_powerFactorial_zero`,
  `ProbabilityTheory.tendsto_genInvDecreasing_powerFactorial_div`,
  `ProbabilityTheory.ae_tendsto_blockMax_div_of_powerFactorial`: Lambert-$W$ threshold asymptotics
  and almost-sure iterated-logarithmic block-maximum laws for power-factorial tails.
* `ProbabilityTheory.survivalFun_map_natCast_geometricMeasure`,
  `ProbabilityTheory.hasLatticeTailComparison_geometricMeasure`,
  `ProbabilityTheory.ae_tendsto_blockMax_div_geometricMeasure`: canonical geometric realizations.
* `ProbabilityTheory.tendsto_survivalFun_poissonMeasure_div_factorial`,
  `ProbabilityTheory.tendsto_survivalFun_poissonMeasure_div_powerFactorial`,
  `ProbabilityTheory.hasLatticeTailComparison_poissonMeasure`,
  `ProbabilityTheory.ae_tendsto_blockMax_div_poissonMeasure`: canonical Poisson realizations.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Almost-Sure Geometric-Ratio and Power-Factorial Block-Maxima Laws -/

section AlmostSureLatticeLaws

private lemma summable_exp_neg_rpow_succ {η : ℝ} (hη : 0 < η) :
    Summable (fun k : ℕ ↦ exp (-(((k : ℝ) + 1) ^ η))) := by
  have hm : ∃ m : ℕ, 2 < (m : ℝ) * η := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / η)
    exact ⟨m, (div_lt_iff₀ hη).mp hm⟩
  obtain ⟨m, hm⟩ := hm
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hbase : Summable (fun k : ℕ ↦ 1 / |(k : ℝ) + 1| ^ ((m : ℝ) * η)) :=
    (Real.summable_one_div_nat_add_rpow 1 ((m : ℝ) * η)).mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun _ ↦ (exp_pos _).le) (fun k ↦ ?_)
    (hbase.mul_left (m.factorial : ℝ))
  have hk_pos : 0 < (k : ℝ) + 1 := by positivity
  have hx_nn : 0 ≤ ((k : ℝ) + 1) ^ η := rpow_nonneg hk_pos.le η
  have hexp_ge : (((k : ℝ) + 1) ^ η) ^ m / m.factorial ≤ exp (((k : ℝ) + 1) ^ η) :=
    Real.pow_div_factorial_le_exp _ hx_nn m
  rw [← rpow_natCast, ← rpow_mul hk_pos.le, mul_comm η (m : ℝ)] at hexp_ge
  have hrpow_pos : 0 < ((k : ℝ) + 1) ^ ((m : ℝ) * η) := rpow_pos_of_pos hk_pos _
  rw [exp_neg, abs_of_pos hk_pos, mul_one_div]
  refine (inv_anti₀ (div_pos hrpow_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)))
    hexp_ge).trans_eq ?_
  field_simp [hrpow_pos.ne', hm_ne]

private lemma ae_tendsto_div_one_of_forall_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ → Ω → ℝ} {c : ℕ → ℝ} (hc_pos : ∀ᶠ k in atTop, 0 < c k)
    (hbounds : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop, (1 - ε) * c k < M k ω ∧ M k ω ≤ (1 + ε) * c k) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ M k ω / c k) atTop (𝓝 1) := by
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ k in atTop,
      (1 - 1 / ((m : ℝ) + 2)) * c k < M k ω ∧ M k ω ≤ (1 + 1 / ((m : ℝ) + 2)) * c k :=
    ae_all_iff.mpr fun m ↦ hbounds (1 / ((m : ℝ) + 2)) (by positivity)
      (div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  filter_upwards [hall] with ω hω
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm2 : 1 / ((m : ℝ) + 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hm' : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    linarith
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hc_pos.and (hω m))
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨hck, hlo, hhi⟩ := hK k hk
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(lt_div_iff₀ hck).mpr hlo], by linarith [(div_le_iff₀ hck).mpr hhi]⟩

private theorem tendsto_log_survivalFun_div_of_ratio {μ : Measure ℝ}
    (htop : rightEndpoint μ = ⊤) {r : ℝ} (hr0 : 0 < r)
    (hratio : Tendsto (fun n : ℕ ↦ survivalFun μ (n + 1 : ℝ) / survivalFun μ (n : ℝ))
      atTop (𝓝 r)) :
    Tendsto (fun t : ℝ ↦ log (survivalFun μ t) / t) atTop (𝓝 (log r)) := by
  have hS_pos (t : ℝ) : 0 < survivalFun μ t :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop t)
  have hdiff : Tendsto (fun n : ℕ ↦ log (survivalFun μ ((n + 1 : ℕ) : ℝ)) -
      log (survivalFun μ (n : ℝ))) atTop (𝓝 (log r)) := by
    have hlog := (continuousAt_log hr0.ne').tendsto.comp hratio
    refine hlog.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    exact log_div (hS_pos _).ne' (hS_pos _).ne'
  have hces := hdiff.cesaro
  have hnat : Tendsto (fun n : ℕ ↦ log (survivalFun μ (n : ℝ)) / (n : ℝ)) atTop (𝓝 (log r)) := by
    have htel (n : ℕ) : ∑ i ∈ Finset.range n,
        (log (survivalFun μ ((i + 1 : ℕ) : ℝ)) - log (survivalFun μ (i : ℝ))) =
        log (survivalFun μ (n : ℝ)) - log (survivalFun μ 0) := by
      simpa using Finset.sum_range_sub (fun i : ℕ ↦ log (survivalFun μ (i : ℝ))) n
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (survivalFun μ 0)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (log (survivalFun μ 0))
    have hadd := hces.add h0
    rw [add_zero] at hadd
    refine hadd.congr' ((eventually_gt_atTop 0).mono fun n _ ↦ ?_)
    dsimp only
    rw [htel n, div_eq_inv_mul]; ring
  have hfloor_div : Tendsto (fun t : ℝ ↦ (⌊t⌋₊ : ℝ) / t) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop
  have hceil_div : Tendsto (fun t : ℝ ↦ ((⌊t⌋₊ : ℝ) + 1) / t) atTop (𝓝 1) := by
    have h := hfloor_div.add (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [add_zero] at h
    exact h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ by
      dsimp only; rw [add_div, one_div])
  have hlo : Tendsto (fun t : ℝ ↦
      (log (survivalFun μ (((⌊t⌋₊ + 1 : ℕ) : ℝ))) / ((⌊t⌋₊ + 1 : ℕ) : ℝ)) *
        (((⌊t⌋₊ : ℝ) + 1) / t)) atTop (𝓝 (log r)) := by
    have hcomp := (hnat.comp ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)).mul
      hceil_div
    simpa using hcomp
  have hhi : Tendsto (fun t : ℝ ↦
      (log (survivalFun μ (⌊t⌋₊ : ℝ)) / (⌊t⌋₊ : ℝ)) * ((⌊t⌋₊ : ℝ) / t)) atTop (𝓝 (log r)) := by
    simpa using (hnat.comp tendsto_nat_floor_atTop).mul hfloor_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hn1_pos : (0 : ℝ) < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by positivity
    have hle_S : survivalFun μ (((⌊t⌋₊ + 1 : ℕ) : ℝ)) ≤ survivalFun μ t :=
      antitone_survivalFun μ (by push_cast; exact (Nat.lt_floor_add_one t).le)
    have hlog_le : log (survivalFun μ (((⌊t⌋₊ + 1 : ℕ) : ℝ))) ≤ log (survivalFun μ t) :=
      log_le_log (hS_pos _) hle_S
    have heq : (log (survivalFun μ (((⌊t⌋₊ + 1 : ℕ) : ℝ))) / ((⌊t⌋₊ + 1 : ℕ) : ℝ)) *
        (((⌊t⌋₊ : ℝ) + 1) / t) = log (survivalFun μ (((⌊t⌋₊ + 1 : ℕ) : ℝ))) / t := by
      push_cast; field_simp [hn1_pos.ne', ht_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hlog_le ht_pos.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hfl_ge : 1 ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht_pos.le).mpr (by norm_num; exact ht)
    have hfl_pos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := Nat.cast_pos.mpr hfl_ge
    have hle_S : survivalFun μ t ≤ survivalFun μ (⌊t⌋₊ : ℝ) :=
      antitone_survivalFun μ (Nat.floor_le ht_pos.le)
    have hlog_le : log (survivalFun μ t) ≤ log (survivalFun μ (⌊t⌋₊ : ℝ)) :=
      log_le_log (hS_pos t) hle_S
    have heq : (log (survivalFun μ (⌊t⌋₊ : ℝ)) / (⌊t⌋₊ : ℝ)) * ((⌊t⌋₊ : ℝ) / t) =
        log (survivalFun μ (⌊t⌋₊ : ℝ)) / t := by
      field_simp [hfl_pos.ne', ht_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hlog_le ht_pos.le

/-- **Geometric-ratio almost-sure block-maximum limit**: if `Y : ℕ → Ω → ℝ` is independent with
common probability law `μ`, `rightEndpoint μ = ⊤`, and
`survivalFun μ (n + 1) / survivalFun μ n → r` (`0 < r < 1`), then almost surely
`blockMax Y k ω / (log (k + 1) / log r⁻¹) → 1` as `k → ∞`. -/
theorem ae_tendsto_blockMax_div_of_tendsto_survivalFun_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) (htop : rightEndpoint μ = ⊤)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hratio : Tendsto (fun n : ℕ ↦ survivalFun μ (n + 1 : ℝ) / survivalFun μ (n : ℝ))
      atTop (𝓝 r)) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ blockMax Y k ω / (log ((k : ℝ) + 1) / log r⁻¹))
      atTop (𝓝 1) := by
  have hlogr_pos : 0 < log r⁻¹ := log_pos (one_lt_inv₀ hr0 |>.mpr hr1)
  have hlogr_ne : log r⁻¹ ≠ 0 := hlogr_pos.ne'
  have hlogr_neg : log r = -log r⁻¹ := by rw [log_inv, neg_neg]
  have hlog_lim := tendsto_log_survivalFun_div_of_ratio htop hr0 hratio
  have hS_pos (t : ℝ) : 0 < survivalFun μ t :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop t)
  let c : ℕ → ℝ := fun k ↦ log ((k : ℝ) + 1) / log r⁻¹
  have hc_pos : ∀ᶠ k : ℕ in atTop, 0 < c k :=
    (eventually_ge_atTop 1).mono fun k hk ↦
      div_pos (log_pos (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])) hlogr_pos
  have hc_mono : Monotone c := fun i j hij ↦
    div_le_div_of_nonneg_right (log_le_log (by positivity)
      (by linarith [(by exact_mod_cast hij : (i : ℝ) ≤ j)])) hlogr_pos.le
  have hc_top : Tendsto c atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      |>.atTop_div_const hlogr_pos
  refine ae_tendsto_div_one_of_forall_eps hc_pos fun ε hε0 hε1 ↦ ?_
  let u_hi : ℕ → ℝ := fun k ↦ (1 + ε) * c k
  have hhi_mono : Monotone u_hi := fun _ _ hij ↦
    mul_le_mul_of_nonneg_left (hc_mono hij) (by linarith)
  have hhi_top : Tendsto u_hi atTop atTop := hc_top.const_mul_atTop (by linarith)
  have hsum_hi : Summable (fun k ↦ survivalFun μ (u_hi k)) := by
    have hlim_hi : Tendsto (fun k ↦ log (survivalFun μ (u_hi k)) / log ((k : ℝ) + 1))
        atTop (𝓝 (-(1 + ε))) := by
      have h2 := (hlog_lim.comp hhi_top).const_mul ((1 + ε) / log r⁻¹)
      rw [show (1 + ε) / log r⁻¹ * log r = -(1 + ε) by
        rw [hlogr_neg, mul_neg, div_mul_cancel₀ _ hlogr_ne]] at h2
      refine h2.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      have hlogk : 0 < log ((k : ℝ) + 1) :=
        log_pos (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
      dsimp only [Function.comp_apply, u_hi, c]
      rw [← one_div] at hlogr_ne
      have hprod : (1 + ε) * (log ((k : ℝ) + 1) / log (1 / r)) ≠ 0 := by positivity
      field_simp [hlogk.ne', hlogr_ne, hprod]
    have hev_hi : ∀ᶠ k : ℕ in atTop,
        survivalFun μ (u_hi k) ≤ 1 / |(k : ℝ) + 1| ^ (1 + ε / 2) := by
      filter_upwards [eventually_ge_atTop 1,
        hlim_hi.eventually (Iio_mem_nhds (by linarith : -(1 + ε) < -(1 + ε / 2)))] with k hk hlt
      have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
      have hlogk : 0 < log ((k : ℝ) + 1) :=
        log_pos (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
      have hlog_le : log (survivalFun μ (u_hi k)) ≤ -(1 + ε / 2) * log ((k : ℝ) + 1) :=
        ((div_lt_iff₀ hlogk).mp hlt).le
      have hexp := exp_le_exp.mpr hlog_le
      rw [exp_log (hS_pos _)] at hexp
      rwa [abs_of_pos hk1_pos, one_div, ← rpow_neg hk1_pos.le, rpow_def_of_pos hk1_pos,
        mul_comm (log ((k : ℝ) + 1))]
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev_hi
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun _ ↦ survivalFun_nonneg μ _)
      (fun k ↦ hK (k + K) (Nat.le_add_left K k)) ?_
    exact (summable_nat_add_iff K).mpr
      ((Real.summable_one_div_nat_add_rpow 1 (1 + ε / 2)).mpr (by linarith))
  let u_lo : ℕ → ℝ := fun k ↦ (1 - ε) * c k
  have hlo_top : Tendsto u_lo atTop atTop := hc_top.const_mul_atTop (by linarith)
  have hsum_lo : Summable (fun k : ℕ ↦ exp (-(((k : ℝ) + 1) * survivalFun μ (u_lo k)))) := by
    have hlim_lo : Tendsto (fun k ↦ log (survivalFun μ (u_lo k)) / log ((k : ℝ) + 1))
        atTop (𝓝 (-(1 - ε))) := by
      have h1 := (hlog_lim.comp hlo_top).const_mul ((1 - ε) / log r⁻¹)
      rw [show (1 - ε) / log r⁻¹ * log r = -(1 - ε) by
        rw [hlogr_neg, mul_neg, div_mul_cancel₀ _ hlogr_ne]] at h1
      refine h1.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      have hlogk : 0 < log ((k : ℝ) + 1) :=
        log_pos (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
      dsimp only [Function.comp_apply, u_lo, c]
      rw [← one_div] at hlogr_ne
      have h1e : 0 < 1 - ε := sub_pos.mpr hε1
      have hprod : (1 - ε) * (log ((k : ℝ) + 1) / log (1 / r)) ≠ 0 := by positivity
      field_simp [hlogk.ne', hlogr_ne, hprod]
    have hev_lo : ∀ᶠ k : ℕ in atTop,
        ((k : ℝ) + 1) ^ (ε / 2) ≤ ((k : ℝ) + 1) * survivalFun μ (u_lo k) := by
      filter_upwards [eventually_ge_atTop 1,
        hlim_lo.eventually (Ioi_mem_nhds (by linarith : -(1 - ε / 2) < -(1 - ε)))] with k hk hgt
      have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
      have hlogk : 0 < log ((k : ℝ) + 1) :=
        log_pos (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
      have hlog_ge : -(1 - ε / 2) * log ((k : ℝ) + 1) ≤ log (survivalFun μ (u_lo k)) :=
        ((lt_div_iff₀ hlogk).mp hgt).le
      have hexp := exp_le_exp.mpr hlog_ge
      rw [exp_log (hS_pos _), ← mul_comm (log ((k : ℝ) + 1)), ← rpow_def_of_pos hk1_pos] at hexp
      calc ((k : ℝ) + 1) ^ (ε / 2)
          = ((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 1) ^ (-(1 - ε / 2)) := by
            rw [← rpow_add hk1_pos]; congr 1; ring
        _ = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (-(1 - ε / 2)) := by rw [rpow_one]
        _ ≤ ((k : ℝ) + 1) * survivalFun μ (u_lo k) :=
            mul_le_mul_of_nonneg_left hexp hk1_pos.le
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev_lo
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun _ ↦ (exp_pos _).le)
      (fun k ↦ exp_le_exp.mpr (neg_le_neg (hK (k + K) (Nat.le_add_left K k)))) ?_
    exact (summable_nat_add_iff K).mpr (summable_exp_neg_rpow_succ (half_pos hε0))
  filter_upwards [ae_eventually_lt_blockMax_of_summable_exp hindep hlaw hsum_lo,
    ae_eventually_blockMax_le_of_summable hindep hlaw hhi_mono hhi_top hsum_hi] with ω hlo hhi
  exact hlo.and hhi

private lemma tendsto_log_powerFactorial_div (α γ δ : ℝ) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun x : ℝ ↦ log (α * γ ^ x * (1 / x) ^ (x + δ)) / (x * log x)) atTop (𝓝 (-1)) := by
  let L : ℝ → ℝ := fun x ↦ log α / (x * log x) + log γ / log x - (1 + δ / x)
  have h1 : Tendsto (fun x : ℝ ↦ log α / (x * log x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop)
  have h2 : Tendsto (fun x : ℝ ↦ log γ / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h3 : Tendsto (fun x : ℝ ↦ 1 + δ / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_id)
  have hL : Tendsto L atTop (𝓝 (-1)) := by
    simpa [L] using (h1.add h2).sub h3
  refine hL.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : 0 < log x := log_pos hx
  have hinv_pos : 0 < (1 / x) ^ (x + δ) := rpow_pos_of_pos (one_div_pos.mpr hx0) _
  have hgam_pos : 0 < γ ^ x := rpow_pos_of_pos hγ x
  dsimp only [L]
  rw [log_mul (mul_pos hα hgam_pos).ne' hinv_pos.ne', log_mul hα.ne' hgam_pos.ne',
    log_rpow hγ, log_rpow (one_div_pos.mpr hx0), one_div, log_inv]
  field_simp [hx0.ne', hlogx.ne']
  ring

private lemma tendsto_log_powerFactorial_atBot (α γ δ : ℝ) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun x : ℝ ↦ log (α * γ ^ x * (1 / x) ^ (x + δ))) atTop atBot := by
  have hmul : Tendsto (fun x : ℝ ↦
      (log (α * γ ^ x * (1 / x) ^ (x + δ)) / (x * log x)) * (x * log x)) atTop atBot :=
    (tendsto_log_powerFactorial_div α γ δ hα hγ).neg_mul_atTop (by norm_num)
      (tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop)
  refine hmul.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
  have hne : x * log x ≠ 0 := (mul_pos (zero_lt_one.trans hx) (log_pos hx)).ne'
  rw [div_mul_cancel₀ _ hne]

/-- Asymptotic growth rate of the power-factorial profile
`f x = α * γ ^ x * (1 / x) ^ (x + δ)` as `x → +∞`: `f x → 0`. -/
theorem tendsto_powerFactorial_zero (α γ δ : ℝ) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun x : ℝ ↦ α * γ ^ x * (1 / x) ^ (x + δ)) atTop (𝓝 0) := by
  refine (tendsto_exp_atBot.comp (tendsto_log_powerFactorial_atBot α γ δ hα hγ)).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only [Function.comp_apply]
  exact exp_log (mul_pos (mul_pos hα (rpow_pos_of_pos hγ x))
    (rpow_pos_of_pos (one_div_pos.mpr hx) _))

private lemma exists_strictAntiOn_powerFactorial (α γ δ : ℝ) (hα : 0 < α) (hγ : 0 < γ) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧
      StrictAntiOn (fun x : ℝ ↦ α * γ ^ x * (1 / x) ^ (x + δ)) (Ici X₀) := by
  let φ : ℝ → ℝ := fun x ↦ -log α - x * log γ + (x + δ) * log x
  have hφ_top : Tendsto (fun x : ℝ ↦ log x + 1 + δ / x - log γ) atTop atTop :=
    (tendsto_log_atTop.atTop_add
      (((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := δ)).div_atTop tendsto_id)).sub_const (log γ))).congr
      (fun _ ↦ by dsimp only [id_eq]; ring)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (hφ_top.eventually_ge_atTop 1))
  refine ⟨X₀, (hX₀ X₀ le_rfl).1, fun x hx y hy hxy ↦ ?_⟩
  have hx1 : 1 ≤ x := (hX₀ X₀ le_rfl).1.trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hy0 : 0 < y := hx0.trans hxy
  have hmono_φ : StrictMonoOn φ (Ici X₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici X₀) ?_ fun t ht ↦ ?_
    · refine ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).add
        ((continuousOn_id.add continuousOn_const).mul
          (continuousOn_log.mono fun t ht ↦
            (zero_lt_one.trans_le ((hX₀ X₀ le_rfl).1.trans ht)).ne')))
    · rw [interior_Ici] at ht
      have ht1 : 1 < t := (hX₀ X₀ le_rfl).1.trans_lt ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hd : HasDerivAt φ (log t + 1 + δ / t - log γ) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -log α - s * log γ) (-(1 * log γ)) t :=
          ((hasDerivAt_id t).mul_const (log γ)).const_sub (-log α)
        have h2 : HasDerivAt (fun s : ℝ ↦ (s + δ) * log s)
            (1 * log t + (t + δ) * t⁻¹) t :=
          ((hasDerivAt_id t).add_const δ).mul (hasDerivAt_log ht0.ne')
        convert h1.add h2 using 1
        field_simp [ht0.ne']
        ring
      rw [hd.deriv]
      exact lt_of_lt_of_le zero_lt_one (hX₀ t ht.le).2
  have hφ_eq (z : ℝ) (hz : 0 < z) :
      α * γ ^ z * (1 / z) ^ (z + δ) = exp (-φ z) := by
    rw [← exp_log (mul_pos (mul_pos hα (rpow_pos_of_pos hγ z))
      (rpow_pos_of_pos (one_div_pos.mpr hz) _))]
    congr 1
    rw [log_mul (mul_pos hα (rpow_pos_of_pos hγ z)).ne'
      (rpow_pos_of_pos (one_div_pos.mpr hz) _).ne',
      log_mul hα.ne' (rpow_pos_of_pos hγ z).ne', log_rpow hγ,
      log_rpow (one_div_pos.mpr hz), one_div, log_inv]
    dsimp only [φ]
    ring
  dsimp only
  rw [hφ_eq x hx0, hφ_eq y hy0]
  exact exp_lt_exp.mpr (neg_lt_neg (hmono_φ hx hy hxy))

private lemma exists_pos_lb_powerFactorial (α γ δ : ℝ) (hα : 0 < α) (hγ : 0 < γ)
    (hδ : 0 ≤ δ) (X₀ : ℝ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x ∈ Ioc 0 X₀, m₀ ≤ α * γ ^ x * (1 / x) ^ (x + δ) := by
  let f : ℝ → ℝ := fun x ↦ α * γ ^ x * (1 / x) ^ (x + δ)
  rcases le_or_gt X₀ 0 with hX0 | hX0
  · exact ⟨1, zero_lt_one, fun x hx ↦ absurd (hx.1.trans_le hx.2) (not_lt.mpr hX0)⟩
  · let a : ℝ := min 1 X₀
    have ha0 : 0 < a := lt_min zero_lt_one hX0
    have ha1 : a ≤ 1 := min_le_left 1 X₀
    have hcont : ContinuousOn f (Icc a X₀) := by
      refine (continuousOn_const.mul (continuousOn_const.rpow continuousOn_id
        fun _ _ ↦ Or.inl hγ.ne')).mul ?_
      refine ContinuousOn.rpow (continuousOn_const.div continuousOn_id
        fun x hx ↦ (ha0.trans_le hx.1).ne') (continuousOn_id.add continuousOn_const) ?_
      intro x hx
      exact Or.inl (one_div_pos.mpr (ha0.trans_le hx.1)).ne'
    obtain ⟨x_min, hxmin_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (min_le_right 1 X₀)) hcont
    have hf_min : 0 < f x_min :=
      mul_pos (mul_pos hα (rpow_pos_of_pos hγ x_min))
        (rpow_pos_of_pos (one_div_pos.mpr (ha0.trans_le hxmin_mem.1)) _)
    let g_lo : ℝ := α * min 1 γ
    have hglo_pos : 0 < g_lo := mul_pos hα (lt_min zero_lt_one hγ)
    refine ⟨min (f x_min) g_lo, lt_min hf_min hglo_pos, fun x hx ↦ ?_⟩
    rcases le_or_gt a x with hax | hxa
    · exact (min_le_left _ _).trans (hx_min ⟨hax, hx.2⟩)
    · have hx1 : x ≤ 1 := hxa.le.trans ha1
      have hpow_ge : min 1 γ ≤ γ ^ x := by
        rcases le_or_gt 1 γ with h1g | hg1
        · exact (min_le_left 1 γ).trans (one_le_rpow h1g hx.1.le)
        · exact (min_le_right 1 γ).trans
            (by simpa using rpow_le_rpow_of_exponent_ge hγ hg1.le hx1)
      have hinv_ge : 1 ≤ (1 / x) ^ (x + δ) :=
        one_le_rpow ((one_le_div hx.1).mpr hx1) (add_nonneg hx.1.le hδ)
      refine (min_le_right _ _).trans ?_
      calc α * min 1 γ ≤ α * γ ^ x := mul_le_mul_of_nonneg_left hpow_ge hα.le
        _ = (α * γ ^ x) * 1 := (mul_one _).symm
        _ ≤ α * γ ^ x * (1 / x) ^ (x + δ) :=
            mul_le_mul_of_nonneg_left hinv_ge (mul_nonneg hα.le (rpow_pos_of_pos hγ x).le)

private lemma continuousOn_powerFactorial (α γ δ : ℝ) (hγ : 0 < γ) :
    ContinuousOn (fun x : ℝ ↦ α * γ ^ x * (1 / x) ^ (x + δ)) (Ioi 0) := by
  refine (continuousOn_const.mul (continuousOn_const.rpow continuousOn_id
    fun _ _ ↦ Or.inl hγ.ne')).mul ?_
  refine ContinuousOn.rpow (continuousOn_const.div continuousOn_id fun _ hx ↦ hx.ne')
    (continuousOn_id.add continuousOn_const) ?_
  intro x hx
  exact Or.inl (one_div_pos.mpr hx).ne'

/-- **Lambert-$W$ asymptotic of the power-factorial threshold sequence**: for `α > 0`, `γ > 0`, and
`δ ≥ 0`, letting `f x = α * γ ^ x * (1 / x) ^ (x + δ)` and `b k = genInvDecreasing f (1 / (k + 1))`,
one has `b k / (log (k + 1) / log (log (k + 1))) → 1` as `k → ∞`. -/
theorem tendsto_genInvDecreasing_powerFactorial_div (α γ δ : ℝ) (hα : 0 < α) (hγ : 0 < γ)
    (hδ : 0 ≤ δ) :
    Tendsto (fun k : ℕ ↦
      genInvDecreasing (fun x : ℝ ↦ α * γ ^ x * (1 / x) ^ (x + δ)) (1 / ((k : ℝ) + 1)) /
        (log ((k : ℝ) + 1) / log (log ((k : ℝ) + 1)))) atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun x ↦ α * γ ^ x * (1 / x) ^ (x + δ)
  let b : ℕ → ℝ := fun k ↦ genInvDecreasing f (1 / ((k : ℝ) + 1))
  let L : ℕ → ℝ := fun k ↦ log ((k : ℝ) + 1) / log (log ((k : ℝ) + 1))
  obtain ⟨X₀, hX₀_ge, hanti_X₀⟩ := exists_strictAntiOn_powerFactorial α γ δ hα hγ
  obtain ⟨m₀, hm₀_pos, hm₀_lb⟩ := exists_pos_lb_powerFactorial α γ δ hα hγ hδ X₀
  have hcont := continuousOn_powerFactorial α γ δ hγ
  have htend0 := tendsto_powerFactorial_zero α γ δ hα hγ
  have hf_pos (x : ℝ) (hx : 0 < x) : 0 < f x :=
    mul_pos (mul_pos hα (rpow_pos_of_pos hγ x)) (rpow_pos_of_pos (one_div_pos.mpr hx) _)
  have hb_atTop : Tendsto b atTop atTop := by
    refine tendsto_atTop.mpr fun M ↦ ?_
    let X : ℝ := max M X₀
    have hX_ge : X₀ ≤ X := le_max_right M X₀
    have hX_pos : 0 < X := (zero_lt_one.trans_le hX₀_ge).trans_le hX_ge
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min m₀ (f X))
    rw [eventually_atTop]
    refine ⟨N, fun k hk ↦ ?_⟩
    have hy_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hy_lt : 1 / ((k : ℝ) + 1) < min m₀ (f X) := by
      rw [div_lt_iff₀ (by positivity)]
      have hmin_pos : 0 < min m₀ (f X) := lt_min hm₀_pos (hf_pos X hX_pos)
      have hN' : 1 < (k : ℝ) * min m₀ (f X) := (div_lt_iff₀ hmin_pos).mp
        (hN.trans_le (by exact_mod_cast hk))
      linarith
    have hne : {t : ℝ | 0 < t ∧ f t ≤ 1 / ((k : ℝ) + 1)}.Nonempty :=
      nonempty_setOf_pos_and_le htend0 hy_pos
    have hlb : X ≤ b k := by
      dsimp only [b]
      rw [genInvDecreasing_apply]
      refine le_csInf hne fun t ht ↦ ?_
      by_contra! htX
      rcases le_or_gt t X₀ with htX0 | hX0t
      · exact (hy_lt.trans_le (min_le_left _ _)).not_ge (hm₀_lb t ⟨ht.1, htX0⟩ |>.trans ht.2)
      · exact ht.2.not_gt ((hy_lt.trans_le (min_le_right _ _)).trans_le
          (hanti_X₀ hX0t.le hX_ge htX).le)
    exact (le_max_left M X₀).trans hlb
  have hfb_eq : ∀ᶠ k : ℕ in atTop, f (b k) = 1 / ((k : ℝ) + 1) := by
    filter_upwards [hb_atTop.eventually_gt_atTop X₀] with k hk
    have hbk_pos : 0 < b k := (zero_lt_one.trans_le hX₀_ge).trans hk
    have hy_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hne : {t : ℝ | 0 < t ∧ f t ≤ 1 / ((k : ℝ) + 1)}.Nonempty :=
      nonempty_setOf_pos_and_le htend0 hy_pos
    have hbdd : BddBelow {t : ℝ | 0 < t ∧ f t ≤ 1 / ((k : ℝ) + 1)} := ⟨0, fun _ ht ↦ ht.1.le⟩
    have h_le : f (b k) ≤ 1 / ((k : ℝ) + 1) := by
      have hcl : b k ∈ closure {t : ℝ | 0 < t ∧ f t ≤ 1 / ((k : ℝ) + 1)} := by
        change genInvDecreasing f (1 / ((k : ℝ) + 1)) ∈ _
        rw [genInvDecreasing_apply]
        exact csInf_mem_closure hne hbdd
      have _ : (𝓝[{t : ℝ | 0 < t ∧ f t ≤ 1 / ((k : ℝ) + 1)}] (b k)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hcl
      have hc_at : ContinuousWithinAt f {t : ℝ | 0 < t ∧ f t ≤ 1 / ((k : ℝ) + 1)} (b k) :=
        (hcont (b k) hbk_pos).mono fun _ ht ↦ ht.1
      exact le_of_tendsto hc_at (eventually_mem_nhdsWithin.mono fun _ ht ↦ ht.2)
    refine le_antisymm h_le ?_
    by_contra! hlt
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousWithinAt_iff.mp (hcont (b k) hbk_pos)
      ((1 / ((k : ℝ) + 1) - f (b k)) / 2) (by linarith)
    let t₁ : ℝ := max X₀ (b k - δ' / 2)
    have ht₁_pos : 0 < t₁ := (zero_lt_one.trans_le hX₀_ge).trans_le (le_max_left _ _)
    have ht₁_lt : t₁ < b k := max_lt hk (by linarith)
    have hdist : dist t₁ (b k) < δ' := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
      linarith [le_max_right X₀ (b k - δ' / 2)]
    have hb := hδ' ht₁_pos hdist
    rw [Real.dist_eq] at hb
    have hft₁ : f t₁ ≤ 1 / ((k : ℝ) + 1) := by linarith [(abs_lt.mp hb).2]
    exact ht₁_lt.not_ge (genInvDecreasing_le_of_le ht₁_pos hft₁)
  have hlog_b_rel : Tendsto (fun k : ℕ ↦ (b k * log (b k)) / log ((k : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 := ((tendsto_log_powerFactorial_div α γ δ hα hγ).comp hb_atTop).inv₀ (by norm_num)
    rw [inv_neg, inv_one] at h1
    have h2 := h1.neg
    rw [neg_neg] at h2
    refine h2.congr' ((hfb_eq.and (hb_atTop.eventually_gt_atTop 1)).mono fun k ⟨hfk, _⟩ ↦ ?_)
    dsimp only [Function.comp_apply]
    change -(log (f (b k)) / (b k * log (b k)))⁻¹ = b k * log (b k) / log ((k : ℝ) + 1)
    rw [hfk, one_div, log_inv, inv_div, div_neg, neg_neg]
  have hW_ratio (c : ℝ) (hc : 0 < c) :
      Tendsto (fun k : ℕ ↦ (log ((k : ℝ) + 1) / lambertW (log ((k : ℝ) + 1) / c)) / L k)
        atTop (𝓝 1) := by
    have htop_succ : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_log_div_lambertW_div_log_div_log_log hc).comp htop_succ
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη_lt1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hc_hi : 0 < 1 - η := sub_pos.mpr hη_lt1
  have hc_lo : 0 < 1 + η := by linarith
  have hev_rel : ∀ᶠ k : ℕ in atTop,
      (1 - η) * log ((k : ℝ) + 1) ≤ b k * log (b k) ∧
        b k * log (b k) ≤ (1 + η) * log ((k : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 1,
      hlog_b_rel.eventually (Ioo_mem_nhds (by linarith : 1 - η < 1) (by linarith : 1 < 1 + η))]
      with k hk ⟨hlo, hhi⟩
    have hlogk : 0 < log ((k : ℝ) + 1) :=
      log_pos (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
    exact ⟨((lt_div_iff₀ hlogk).mp hlo).le, ((div_lt_iff₀ hlogk).mp hhi).le⟩
  let d := min (ε / 4) (1 / 4)
  have hd_pos : 0 < d := lt_min (by positivity) (by norm_num)
  have hd_lt1 : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let c₁ : ℝ := 1 + η
  let c₂ : ℝ := (1 + η)⁻¹
  have hc₂_pos : 0 < c₂ := inv_pos.mpr hc_lo
  have hL_pos : ∀ᶠ k : ℕ in atTop, 0 < L k := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
      linarith
    have hlogk : 1 < log ((k : ℝ) + 1) := by
      calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
        _ < log ((k : ℝ) + 1) := log_lt_log (exp_pos 1)
            ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le hk3)
    exact div_pos (zero_lt_one.trans hlogk) (log_pos hlogk)
  have hW_lo : ∀ᶠ k : ℕ in atTop, (1 - η) * (1 - d) * L k ≤ b k := by
    have h1 := (hW_ratio c₁ hc_lo).eventually (Ioi_mem_nhds (by linarith : 1 - d < 1))
    filter_upwards [eventually_ge_atTop 1, hb_atTop.eventually_gt_atTop 1, hev_rel, h1, hL_pos]
      with k hk hbk1 ⟨hlo, _⟩ hwlo hLk_pos
    have hlogk : 0 < log ((k : ℝ) + 1) :=
      log_pos (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
    have hmul_pos : 0 < (1 - η) * log ((k : ℝ) + 1) := mul_pos hc_hi hlogk
    have hinv_eq : invMulLog ((1 - η) * log ((k : ℝ) + 1)) ≤ b k := by
      have h1_lt : 1 < invMulLog ((1 - η) * log ((k : ℝ) + 1)) := by
        rw [invMulLog_apply]
        exact one_lt_div_lambertW hmul_pos
      by_contra! hlt
      have hsm := strictMonoOn_mulLog hbk1.le h1_lt.le hlt
      rw [mulLog_invMulLog hmul_pos, mulLog_apply] at hsm
      linarith
    have hW_mono_arg :
        (1 - η) * (log ((k : ℝ) + 1) / lambertW (log ((k : ℝ) + 1) / c₁)) ≤
          invMulLog ((1 - η) * log ((k : ℝ) + 1)) := by
      have hW_le : lambertW ((1 - η) * log ((k : ℝ) + 1)) ≤ lambertW (log ((k : ℝ) + 1) / c₁) := by
        have harg_le : (1 - η) * log ((k : ℝ) + 1) ≤ log ((k : ℝ) + 1) / c₁ := by
          rw [le_div_iff₀ hc_lo]
          calc (1 - η) * log ((k : ℝ) + 1) * c₁
              = ((1 - η) * c₁) * log ((k : ℝ) + 1) := by ring
            _ ≤ 1 * log ((k : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right (by dsimp only [c₁]; nlinarith [sq_nonneg η]) hlogk.le
            _ = log ((k : ℝ) + 1) := one_mul _
        refine lambertW_monoOn ?_ ?_ harg_le
        · exact (neg_lt_zero.mpr (exp_pos (-1))).le.trans hmul_pos.le
        · exact (neg_lt_zero.mpr (exp_pos (-1))).le.trans (div_pos hlogk hc_lo).le
      have hW1 : 0 < lambertW ((1 - η) * log ((k : ℝ) + 1)) := lambertW_pos hmul_pos
      rw [invMulLog_apply, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hlogk.le hW1 hW_le) hc_hi.le
    have hL_le : (1 - d) * L k ≤ log ((k : ℝ) + 1) / lambertW (log ((k : ℝ) + 1) / c₁) :=
      ((lt_div_iff₀ hLk_pos).mp hwlo).le
    calc (1 - η) * (1 - d) * L k
        = (1 - η) * ((1 - d) * L k) := by ring
      _ ≤ (1 - η) * (log ((k : ℝ) + 1) / lambertW (log ((k : ℝ) + 1) / c₁)) :=
          mul_le_mul_of_nonneg_left hL_le hc_hi.le
      _ ≤ invMulLog ((1 - η) * log ((k : ℝ) + 1)) := hW_mono_arg
      _ ≤ b k := hinv_eq
  have hW_hi : ∀ᶠ k : ℕ in atTop, b k ≤ (1 + η) * (1 + d) * L k := by
    have h1 := (hW_ratio c₂ hc₂_pos).eventually (Iio_mem_nhds (by linarith : 1 < 1 + d))
    filter_upwards [eventually_ge_atTop 1, hb_atTop.eventually_gt_atTop 1, hev_rel, h1, hL_pos]
      with k hk hbk1 ⟨_, hhi⟩ hwhi hLk_pos
    have hlogk : 0 < log ((k : ℝ) + 1) :=
      log_pos (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
    have hmul_pos : 0 < (1 + η) * log ((k : ℝ) + 1) := mul_pos hc_lo hlogk
    have hle_inv : b k ≤ invMulLog ((1 + η) * log ((k : ℝ) + 1)) := by
      have h1_lt : 1 < invMulLog ((1 + η) * log ((k : ℝ) + 1)) := by
        rw [invMulLog_apply]
        exact one_lt_div_lambertW hmul_pos
      by_contra! hlt
      have hsm := strictMonoOn_mulLog h1_lt.le hbk1.le hlt
      rw [mulLog_invMulLog hmul_pos, mulLog_apply] at hsm
      linarith
    have hW_mono_arg :
        invMulLog ((1 + η) * log ((k : ℝ) + 1)) ≤
          (1 + η) * (log ((k : ℝ) + 1) / lambertW (log ((k : ℝ) + 1) / c₂)) := by
      have harg_eq : log ((k : ℝ) + 1) / c₂ = (1 + η) * log ((k : ℝ) + 1) := by
        dsimp only [c₂]; rw [div_inv_eq_mul, mul_comm]
      rw [invMulLog_apply, harg_eq, mul_div_assoc]
    have hL_ge : log ((k : ℝ) + 1) / lambertW (log ((k : ℝ) + 1) / c₂) ≤ (1 + d) * L k :=
      ((div_lt_iff₀ hLk_pos).mp hwhi).le
    calc b k
        ≤ invMulLog ((1 + η) * log ((k : ℝ) + 1)) := hle_inv
      _ ≤ (1 + η) * (log ((k : ℝ) + 1) / lambertW (log ((k : ℝ) + 1) / c₂)) := hW_mono_arg
      _ ≤ (1 + η) * ((1 + d) * L k) := mul_le_mul_of_nonneg_left hL_ge hc_lo.le
      _ = (1 + η) * (1 + d) * L k := by ring
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hL_pos.and (hW_lo.and hW_hi))
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨hLk_pos, hlo, hhi⟩ := hK k hk
  rw [Real.dist_eq, abs_lt]
  have h1 : 1 - ε < (1 - η) * (1 - d) := by
    have hη_le : η ≤ ε / 2 := min_le_left _ _
    have hd_le : d ≤ ε / 4 := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_left hd_le hη_pos.le]
  have h2 : (1 + η) * (1 + d) < 1 + ε := by
    have hη_le : η ≤ ε / 2 := min_le_left _ _
    have hd_le : d ≤ ε / 4 := min_le_left _ _
    have hd_half : d ≤ 1 / 4 := min_le_right _ _
    nlinarith
  have hlo' : 1 - ε < b k / L k := lt_of_lt_of_le h1 ((le_div_iff₀ hLk_pos).mpr hlo)
  have hhi' : b k / L k < 1 + ε := lt_of_le_of_lt ((div_le_iff₀ hLk_pos).mpr hhi) h2
  dsimp only [b, L, f] at hlo' hhi'
  exact ⟨by linarith, by linarith⟩

/-- **Super-exponential power-factorial almost-sure block-maximum laws**: for `α > 0`, `γ > 0`,
and `δ ≥ 0`, let `f x = α * γ ^ x * (1 / x) ^ (x + δ)` and `b k = genInvDecreasing f (1 / (k + 1))`.
If `Y : ℕ → Ω → ℝ` is independent with common probability law `μ` satisfying
`survivalFun μ (n : ℝ) / f (n : ℝ) → 1` as `n → ∞`, then almost surely
`blockMax Y k ω / b k → 1` and `blockMax Y k ω / (log (k + 1) / log (log (k + 1))) → 1`. -/
theorem ae_tendsto_blockMax_div_of_powerFactorial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) {α γ δ : ℝ} (hα : 0 < α)
    (hγ : 0 < γ) (hδ : 0 ≤ δ)
    (hsim : Tendsto (fun n : ℕ ↦
      survivalFun μ (n : ℝ) / (α * γ ^ (n : ℝ) * (1 / (n : ℝ)) ^ ((n : ℝ) + δ))) atTop (𝓝 1)) :
    (∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦
      blockMax Y k ω /
        genInvDecreasing (fun x : ℝ ↦ α * γ ^ x * (1 / x) ^ (x + δ)) (1 / ((k : ℝ) + 1)))
      atTop (𝓝 1)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦
      blockMax Y k ω / (log ((k : ℝ) + 1) / log (log ((k : ℝ) + 1)))) atTop (𝓝 1)) := by
  let f : ℝ → ℝ := fun x ↦ α * γ ^ x * (1 / x) ^ (x + δ)
  let L : ℕ → ℝ := fun k ↦ log ((k : ℝ) + 1) / log (log ((k : ℝ) + 1))
  have hf_pos (x : ℝ) (hx : 0 < x) : 0 < f x :=
    mul_pos (mul_pos hα (rpow_pos_of_pos hγ x)) (rpow_pos_of_pos (one_div_pos.mpr hx) _)
  have hS_pos : ∀ᶠ n : ℕ in atTop, 0 < survivalFun μ (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0,
      hsim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hgt
    have := mul_pos (by linarith : (0 : ℝ) < 1 / 2) (hf_pos n (Nat.cast_pos.mpr hn))
    linarith [(lt_div_iff₀ (hf_pos n (Nat.cast_pos.mpr hn))).mp hgt]
  have hS_pos_real (t : ℝ) : 0 < survivalFun μ t := by
    obtain ⟨n, hn, hn_pos⟩ := (eventually_ge_atTop ⌈max t 0⌉₊).and hS_pos |>.exists
    exact hn_pos.trans_le (antitone_survivalFun μ
      ((le_max_left t 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast hn))))
  have hnat_log : Tendsto (fun n : ℕ ↦ log (survivalFun μ (n : ℝ)) / ((n : ℝ) * log (n : ℝ)))
      atTop (𝓝 (-1)) := by
    have hlog_ratio : Tendsto (fun n : ℕ ↦ log (survivalFun μ (n : ℝ)) - log (f (n : ℝ)))
        atTop (𝓝 0) := by
      have h1 := (continuousAt_log one_ne_zero).tendsto.comp hsim
      rw [log_one] at h1
      refine h1.congr' ((hS_pos.and (eventually_gt_atTop 0)).mono fun n ⟨hnS, hn0⟩ ↦ ?_)
      exact log_div hnS.ne' (hf_pos n (Nat.cast_pos.mpr hn0)).ne'
    have hdiv0 : Tendsto (fun n : ℕ ↦ (log (survivalFun μ (n : ℝ)) - log (f (n : ℝ))) /
        ((n : ℝ) * log (n : ℝ))) atTop (𝓝 0) :=
      hlog_ratio.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_atTop₀
          (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    have hf_lim := (tendsto_log_powerFactorial_div α γ δ hα hγ).comp tendsto_natCast_atTop_atTop
    have hsum := hdiv0.add hf_lim
    rw [zero_add] at hsum
    refine hsum.congr' ((eventually_gt_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
    dsimp only [Function.comp_apply, f]
    rw [← add_div, sub_add_cancel]
  have hreal_log : Tendsto (fun t : ℝ ↦ log (survivalFun μ t) / (t * log t)) atTop (𝓝 (-1)) := by
    have hmul_div_fl : Tendsto (fun t : ℝ ↦ ((⌊t⌋₊ : ℝ) * log (⌊t⌋₊ : ℝ)) / (t * log t))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ (⌊t⌋₊ : ℝ) / t) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
      have h2 : Tendsto (fun t : ℝ ↦ log (⌊t⌋₊ : ℝ) / log t) atTop (𝓝 1) := by
        have hsub0 : Tendsto (fun t : ℝ ↦ log ((⌊t⌋₊ : ℝ) / t)) atTop (𝓝 0) := by
          have h := (continuousAt_log one_ne_zero).tendsto.comp h1
          rwa [log_one] at h
        have hsub : Tendsto (fun t : ℝ ↦ log ((⌊t⌋₊ : ℝ) / t) / log t) atTop (𝓝 0) :=
          hsub0.div_atTop tendsto_log_atTop
        have hadd1 := (tendsto_const_nhds (x := (1 : ℝ))).add hsub
        rw [add_zero] at hadd1
        refine hadd1.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hfl_ge : 1 ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht0.le).mpr (by norm_num; exact ht.le)
        have hfl_pos : 0 < (⌊t⌋₊ : ℝ) := Nat.cast_pos.mpr hfl_ge
        dsimp only
        rw [log_div hfl_pos.ne' ht0.ne']
        field_simp [(log_pos ht).ne']
        ring
      have hmul12 := h1.mul h2
      rw [mul_one] at hmul12
      refine hmul12.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun _ _ ↦ ?_)
      dsimp only
      ring
    have hmul_div_fl1 : Tendsto (fun t : ℝ ↦
        (((⌊t⌋₊ + 1 : ℕ) : ℝ) * log ((⌊t⌋₊ + 1 : ℕ) : ℝ)) / (t * log t)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ ((⌊t⌋₊ + 1 : ℕ) : ℝ) / t) atTop (𝓝 1) := by
        have h := tendsto_nat_floor_div_atTop.add (tendsto_inv_atTop_zero (𝕜 := ℝ))
        rw [add_zero] at h
        exact h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ by
          push_cast; rw [add_div, one_div])
      have h2 : Tendsto (fun t : ℝ ↦ log ((⌊t⌋₊ + 1 : ℕ) : ℝ) / log t) atTop (𝓝 1) := by
        have hsub0 : Tendsto (fun t : ℝ ↦ log (((⌊t⌋₊ + 1 : ℕ) : ℝ) / t)) atTop (𝓝 0) := by
          have h := (continuousAt_log one_ne_zero).tendsto.comp h1
          rwa [log_one] at h
        have hsub : Tendsto (fun t : ℝ ↦ log (((⌊t⌋₊ + 1 : ℕ) : ℝ) / t) / log t)
            atTop (𝓝 0) := hsub0.div_atTop tendsto_log_atTop
        have hadd1 := (tendsto_const_nhds (x := (1 : ℝ))).add hsub
        rw [add_zero] at hadd1
        refine hadd1.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hfl_pos : 0 < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by positivity
        dsimp only
        rw [log_div hfl_pos.ne' ht0.ne']
        field_simp [(log_pos ht).ne']
        ring
      have hmul12 := h1.mul h2
      rw [mul_one] at hmul12
      refine hmul12.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun _ _ ↦ ?_)
      dsimp only
      ring
    have hlo : Tendsto (fun t : ℝ ↦
        (log (survivalFun μ ((⌊t⌋₊ + 1 : ℕ) : ℝ)) /
          (((⌊t⌋₊ + 1 : ℕ) : ℝ) * log ((⌊t⌋₊ + 1 : ℕ) : ℝ))) *
          ((((⌊t⌋₊ + 1 : ℕ) : ℝ) * log ((⌊t⌋₊ + 1 : ℕ) : ℝ)) / (t * log t))) atTop (𝓝 (-1)) := by
      simpa using (hnat_log.comp ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)).mul
        hmul_div_fl1
    have hhi : Tendsto (fun t : ℝ ↦
        (log (survivalFun μ (⌊t⌋₊ : ℝ)) / ((⌊t⌋₊ : ℝ) * log (⌊t⌋₊ : ℝ))) *
          (((⌊t⌋₊ : ℝ) * log (⌊t⌋₊ : ℝ)) / (t * log t))) atTop (𝓝 (-1)) := by
      simpa using (hnat_log.comp tendsto_nat_floor_atTop).mul hmul_div_fl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hlogt : 0 < log t := log_pos ht
      have hn1_gt1 : (1 : ℝ) < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.lt_floor_add_one t]
      have hden1 : 0 < ((⌊t⌋₊ + 1 : ℕ) : ℝ) * log ((⌊t⌋₊ + 1 : ℕ) : ℝ) :=
        mul_pos (zero_lt_one.trans hn1_gt1) (log_pos hn1_gt1)
      have hle_S := antitone_survivalFun μ
        (by push_cast; exact (Nat.lt_floor_add_one t).le : t ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ))
      have hlog_le := log_le_log (hS_pos_real _) hle_S
      change log (survivalFun μ ((⌊t⌋₊ + 1 : ℕ) : ℝ)) /
          (((⌊t⌋₊ + 1 : ℕ) : ℝ) * log ((⌊t⌋₊ + 1 : ℕ) : ℝ)) *
          ((((⌊t⌋₊ + 1 : ℕ) : ℝ) * log ((⌊t⌋₊ + 1 : ℕ) : ℝ)) / (t * log t)) ≤
        log (survivalFun μ t) / (t * log t)
      rw [div_mul_div_cancel₀ hden1.ne']
      exact div_le_div_of_nonneg_right hlog_le (mul_pos ht0 hlogt).le
    · filter_upwards [eventually_gt_atTop (2 : ℝ)] with t ht
      have ht0 : 0 < t := (by norm_num : (0 : ℝ) < 2).trans ht
      have hlogt : 0 < log t := log_pos ((by norm_num : (1 : ℝ) < 2).trans ht)
      have hfl_gt1 : (1 : ℝ) < (⌊t⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one t]
      have hden0 : 0 < (⌊t⌋₊ : ℝ) * log (⌊t⌋₊ : ℝ) :=
        mul_pos (zero_lt_one.trans hfl_gt1) (log_pos hfl_gt1)
      have hle_S := antitone_survivalFun μ (Nat.floor_le ht0.le)
      have hlog_le := log_le_log (hS_pos_real t) hle_S
      change log (survivalFun μ t) / (t * log t) ≤
        log (survivalFun μ (⌊t⌋₊ : ℝ)) / ((⌊t⌋₊ : ℝ) * log (⌊t⌋₊ : ℝ)) *
          (((⌊t⌋₊ : ℝ) * log (⌊t⌋₊ : ℝ)) / (t * log t))
      rw [div_mul_div_cancel₀ hden0.ne']
      exact div_le_div_of_nonneg_right hlog_le (mul_pos ht0 hlogt).le
  have hL_pos : ∀ᶠ k : ℕ in atTop, 0 < L k := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
      linarith
    have hlogk : 1 < log ((k : ℝ) + 1) := by
      calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
        _ < log ((k : ℝ) + 1) := log_lt_log (exp_pos 1)
            ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le hk3)
    exact div_pos (zero_lt_one.trans hlogk) (log_pos hlogk)
  have hL_top : Tendsto L atTop atTop := by
    have hlog_top : Tendsto (fun k : ℕ ↦ log ((k : ℝ) + 1)) atTop atTop :=
      tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h_ratio := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog_top
    refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h_ratio, ?_⟩)).congr' ?_
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hk3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
        linarith
      have hlogk : 1 < log ((k : ℝ) + 1) := by
        calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
          _ < log ((k : ℝ) + 1) := log_lt_log (exp_pos 1)
              ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le hk3)
      exact div_pos (log_pos hlogk) (zero_lt_one.trans hlogk)
    · filter_upwards [eventually_ge_atTop 2] with k _
      dsimp only [Function.comp_apply, L, id_eq]
      rw [inv_div]
  have hae_L : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ blockMax Y k ω / L k) atTop (𝓝 1) := by
    refine ae_tendsto_div_one_of_forall_eps hL_pos fun ε hε0 hε1 ↦ ?_
    have hL_mono_ev : ∃ K₀ : ℕ, ∀ ⦃i j : ℕ⦄, K₀ ≤ i → i ≤ j → L i ≤ L j := by
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (exp (exp 1))
      refine ⟨K₀, fun i j hi hij ↦ ?_⟩
      have hlog_ge (n : ℕ) (hn : K₀ ≤ n) : exp 1 < log ((n : ℝ) + 1) := by
        rw [← log_exp (exp 1)]
        have hnK : (K₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact log_lt_log (exp_pos _) (by linarith)
      have hmono_fn : MonotoneOn (fun x : ℝ ↦ x / log x) (Ici (exp 1)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici (exp 1)) ?_ ?_ fun x hx ↦ ?_
        · refine continuousOn_id.div (continuousOn_log.mono fun x hx ↦
            ((exp_pos 1).trans_le hx).ne') fun x hx ↦ ?_
          have hx1 : (1 : ℝ) ≤ log x := by simpa [log_exp] using log_le_log (exp_pos 1) hx
          exact (zero_lt_one.trans_le hx1).ne'
        · intro x hx
          rw [interior_Ici] at hx
          have hx0 : 0 < x := (exp_pos 1).trans hx
          have hlogx : 1 < log x := by simpa [log_exp] using log_lt_log (exp_pos 1) hx
          exact ((hasDerivAt_id x).div (hasDerivAt_log hx0.ne')
            (zero_lt_one.trans hlogx).ne').differentiableAt.differentiableWithinAt
        · rw [interior_Ici] at hx
          have hx0 : 0 < x := (exp_pos 1).trans hx
          have hlogx : 1 < log x := by simpa [log_exp] using log_lt_log (exp_pos 1) hx
          have hd := (hasDerivAt_id x).div (hasDerivAt_log hx0.ne')
            (zero_lt_one.trans hlogx).ne'
          change 0 ≤ deriv (id / log) x
          rw [hd.deriv]
          refine div_nonneg ?_ (sq_nonneg _)
          have hid : 1 * log x - id x * x⁻¹ = log x - 1 := by
            simp only [id_eq, one_mul, mul_inv_cancel₀ hx0.ne']
          linarith
      exact hmono_fn (hlog_ge i hi).le (hlog_ge j (hi.trans hij)).le
        (log_le_log (by positivity) (by linarith [(by exact_mod_cast hij : (i : ℝ) ≤ j)]))
    obtain ⟨K₀, hK₀_mono⟩ := hL_mono_ev
    have hlogL : ∀ {c : ℝ}, 0 < c →
        Tendsto (fun k : ℕ ↦ ((c * L k) * log (c * L k)) / log ((k : ℝ) + 1)) atTop (𝓝 c) := by
      intro c hc
      have h1 : Tendsto (fun k : ℕ ↦ log (c * L k) / log (log ((k : ℝ) + 1))) atTop (𝓝 1) := by
        have hsub : Tendsto (fun k : ℕ ↦
            log c / log (log ((k : ℝ) + 1)) + 1 -
              log (log (log ((k : ℝ) + 1))) / log (log ((k : ℝ) + 1))) atTop (𝓝 1) := by
          have ha : Tendsto (fun k : ℕ ↦ log c / log (log ((k : ℝ) + 1))) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_log_atTop.comp (tendsto_log_atTop.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
          have hb : Tendsto (fun k : ℕ ↦
              log (log (log ((k : ℝ) + 1))) / log (log ((k : ℝ) + 1))) atTop (𝓝 0) :=
            Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
              (tendsto_log_atTop.comp (tendsto_log_atTop.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
          simpa using (ha.add tendsto_const_nhds).sub hb
        refine hsub.congr' ((eventually_ge_atTop 3).mono fun k hk ↦ ?_)
        have hk4 : (4 : ℝ) ≤ (k : ℝ) + 1 := by
          have : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
          linarith
        have hlogk : 1 < log ((k : ℝ) + 1) := by
          calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
            _ < log ((k : ℝ) + 1) := log_lt_log (exp_pos 1)
                ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 4)).trans_le hk4)
        have hloglogk : 0 < log (log ((k : ℝ) + 1)) := log_pos hlogk
        dsimp only [L]
        rw [log_mul hc.ne' (div_pos (zero_lt_one.trans hlogk) hloglogk).ne',
          log_div (zero_lt_one.trans hlogk).ne' hloglogk.ne']
        field_simp [hloglogk.ne']
        ring
      have hc1 := h1.const_mul c
      rw [mul_one] at hc1
      refine hc1.congr' ((eventually_ge_atTop 3).mono fun k hk ↦ ?_)
      have hk4 : (4 : ℝ) ≤ (k : ℝ) + 1 := by
        have : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
        linarith
      have hlogk : 1 < log ((k : ℝ) + 1) := by
        calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
          _ < log ((k : ℝ) + 1) := log_lt_log (exp_pos 1)
              ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 4)).trans_le hk4)
      have hloglogk : 0 < log (log ((k : ℝ) + 1)) := log_pos hlogk
      dsimp only [L]
      field_simp [(zero_lt_one.trans hlogk).ne', hloglogk.ne']
    let u_hi : ℕ → ℝ := fun k ↦ if k < K₀ then (1 + ε) * L K₀ else (1 + ε) * L k
    have hhi_mono : Monotone u_hi := fun i j hij ↦ by
      dsimp only [u_hi]
      split_ifs with hi hj hj
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left (hK₀_mono le_rfl (not_lt.mp hj)) (by linarith)
      · exact absurd (hij.trans_lt hj) hi
      · exact mul_le_mul_of_nonneg_left (hK₀_mono (not_lt.mp hi) hij) (by linarith)
    have hhi_top : Tendsto u_hi atTop atTop := by
      refine (hL_top.const_mul_atTop (by linarith : 0 < 1 + ε)).congr' ?_
      filter_upwards [eventually_ge_atTop K₀] with k hk
      simp [u_hi, hk.not_gt]
    have hsum_hi : Summable (fun k ↦ survivalFun μ (u_hi k)) := by
      have hlim_hi : Tendsto (fun k ↦ log (survivalFun μ (u_hi k)) / log ((k : ℝ) + 1))
          atTop (𝓝 (-(1 + ε))) := by
        have hmul := (hreal_log.comp hhi_top).mul (hlogL (by linarith : 0 < 1 + ε))
        rw [neg_one_mul] at hmul
        refine hmul.congr' (((eventually_ge_atTop K₀).and (hhi_top.eventually_gt_atTop 1)).mono
          fun k ⟨hkK, hgt1⟩ ↦ ?_)
        have hu_eq : u_hi k = (1 + ε) * L k := by simp [u_hi, hkK.not_gt]
        have hgt1' : 1 < (1 + ε) * L k := hu_eq ▸ hgt1
        have hden : (1 + ε) * L k * log ((1 + ε) * L k) ≠ 0 :=
          (mul_pos (zero_lt_one.trans hgt1') (log_pos hgt1')).ne'
        dsimp only [Function.comp_apply]
        rw [hu_eq, div_mul_div_cancel₀ hden]
      have hev_hi : ∀ᶠ k : ℕ in atTop,
          survivalFun μ (u_hi k) ≤ 1 / |(k : ℝ) + 1| ^ (1 + ε / 2) := by
        filter_upwards [eventually_ge_atTop 1,
          hlim_hi.eventually (Iio_mem_nhds (by linarith : -(1 + ε) < -(1 + ε / 2)))]
          with k hk hlt
        have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
        have hlogk : 0 < log ((k : ℝ) + 1) :=
          log_pos (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
        have hlog_le : log (survivalFun μ (u_hi k)) ≤ -(1 + ε / 2) * log ((k : ℝ) + 1) :=
          ((div_lt_iff₀ hlogk).mp hlt).le
        have hexp := exp_le_exp.mpr hlog_le
        rw [exp_log (hS_pos_real _)] at hexp
        rwa [abs_of_pos hk1_pos, one_div, ← rpow_neg hk1_pos.le, rpow_def_of_pos hk1_pos,
          mul_comm (log ((k : ℝ) + 1))]
      obtain ⟨K, hK⟩ := eventually_atTop.mp hev_hi
      rw [← summable_nat_add_iff K]
      refine Summable.of_nonneg_of_le (fun _ ↦ survivalFun_nonneg μ _)
        (fun k ↦ hK (k + K) (Nat.le_add_left K k)) ?_
      exact (summable_nat_add_iff K).mpr
        ((Real.summable_one_div_nat_add_rpow 1 (1 + ε / 2)).mpr (by linarith))
    let u_lo : ℕ → ℝ := fun k ↦ (1 - ε) * L k
    have hlo_top : Tendsto u_lo atTop atTop := hL_top.const_mul_atTop (by linarith)
    have hsum_lo : Summable (fun k : ℕ ↦ exp (-(((k : ℝ) + 1) * survivalFun μ (u_lo k)))) := by
      have hlim_lo : Tendsto (fun k ↦ log (survivalFun μ (u_lo k)) / log ((k : ℝ) + 1))
          atTop (𝓝 (-(1 - ε))) := by
        have hmul := (hreal_log.comp hlo_top).mul (hlogL (by linarith : 0 < 1 - ε))
        rw [neg_one_mul] at hmul
        refine hmul.congr' ((hlo_top.eventually_gt_atTop 1).mono fun k hgt1 ↦ ?_)
        have hden : (1 - ε) * L k * log ((1 - ε) * L k) ≠ 0 :=
          (mul_pos (zero_lt_one.trans hgt1) (log_pos hgt1)).ne'
        dsimp only [Function.comp_apply, u_lo]
        rw [div_mul_div_cancel₀ hden]
      have hev_lo : ∀ᶠ k : ℕ in atTop,
          ((k : ℝ) + 1) ^ (ε / 2) ≤ ((k : ℝ) + 1) * survivalFun μ (u_lo k) := by
        filter_upwards [eventually_ge_atTop 1,
          hlim_lo.eventually (Ioi_mem_nhds (by linarith : -(1 - ε / 2) < -(1 - ε)))]
          with k hk hgt
        have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
        have hlogk : 0 < log ((k : ℝ) + 1) :=
          log_pos (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
        have hlog_ge : -(1 - ε / 2) * log ((k : ℝ) + 1) ≤ log (survivalFun μ (u_lo k)) :=
          ((lt_div_iff₀ hlogk).mp hgt).le
        have hexp := exp_le_exp.mpr hlog_ge
        rw [exp_log (hS_pos_real _), ← mul_comm (log ((k : ℝ) + 1)), ← rpow_def_of_pos hk1_pos]
          at hexp
        calc ((k : ℝ) + 1) ^ (ε / 2)
            = ((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 1) ^ (-(1 - ε / 2)) := by
              rw [← rpow_add hk1_pos]; congr 1; ring
          _ = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (-(1 - ε / 2)) := by rw [rpow_one]
          _ ≤ ((k : ℝ) + 1) * survivalFun μ (u_lo k) :=
              mul_le_mul_of_nonneg_left hexp hk1_pos.le
      obtain ⟨K, hK⟩ := eventually_atTop.mp hev_lo
      rw [← summable_nat_add_iff K]
      refine Summable.of_nonneg_of_le (fun _ ↦ (exp_pos _).le)
        (fun k ↦ exp_le_exp.mpr (neg_le_neg (hK (k + K) (Nat.le_add_left K k)))) ?_
      exact (summable_nat_add_iff K).mpr (summable_exp_neg_rpow_succ (half_pos hε0))
    have hhi_ev := ae_eventually_blockMax_le_of_summable hindep hlaw hhi_mono hhi_top hsum_hi
    have hlo_ev := ae_eventually_lt_blockMax_of_summable_exp hindep hlaw hsum_lo
    filter_upwards [hlo_ev, hhi_ev] with ω hlo hhi
    filter_upwards [hlo, hhi, eventually_ge_atTop K₀] with k hlo_k hhi_k hkK
    refine ⟨hlo_k, hhi_k.trans_eq ?_⟩
    simp [u_hi, hkK.not_gt]
  refine ⟨?_, hae_L⟩
  have hratio := tendsto_genInvDecreasing_powerFactorial_div α γ δ hα hγ hδ
  filter_upwards [hae_L] with ω hω
  have hdiv : Tendsto (fun k : ℕ ↦ (blockMax Y k ω / L k) /
      (genInvDecreasing f (1 / ((k : ℝ) + 1)) / L k))
      atTop (𝓝 1) := by
    have h := Tendsto.div hω hratio one_ne_zero
    rw [div_one] at h
    exact h.congr (fun _ ↦ rfl)
  exact hdiv.congr' (by
    filter_upwards [hL_pos] with k hkL
    exact div_div_div_cancel_right₀ hkL.ne' (blockMax Y k ω) _)

end AlmostSureLatticeLaws

/-! ### 2. Canonical Geometric and Poisson Lattice Extreme-Value Realizations -/

section GeometricAndPoissonRealizations

private lemma measure_compl_range_natCast_map (ν : Measure ℕ) :
    (ν.map ((↑) : ℕ → ℝ)) (range ((↑) : ℕ → ℝ))ᶜ = 0 := by
  have hmeas : MeasurableSet (range ((↑) : ℕ → ℝ))ᶜ :=
    (Set.countable_range _).measurableSet.compl
  rw [Measure.map_apply measurable_from_top hmeas]
  have hemp : ((↑) : ℕ → ℝ) ⁻¹' (range ((↑) : ℕ → ℝ))ᶜ = ∅ := by
    ext n; simp
  rw [hemp, measure_empty]

private lemma isProbabilityMeasure_map_natCast (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map ((↑) : ℕ → ℝ)) :=
  ⟨by rw [Measure.map_apply measurable_from_top MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma survivalFun_map_natCast_eq (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    survivalFun (ν.map ((↑) : ℕ → ℝ)) (n : ℝ) = ν.real (Ioi n) := by
  have _ : IsProbabilityMeasure (ν.map ((↑) : ℕ → ℝ)) :=
    isProbabilityMeasure_map_natCast ν
  rw [survivalFun_eq_measureReal_Ioi, map_measureReal_apply measurable_from_top measurableSet_Ioi]
  congr 1
  ext m
  simp

/-- Exact survival function of the real-cast geometric law `(geometricMeasure p).map ((↑) : ℕ → ℝ)`
at every `n : ℕ` for `p : unitInterval` with `p ≠ 0`: `survivalFun = (1 - p) ^ (n + 1)`. -/
theorem survivalFun_map_natCast_geometricMeasure {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    survivalFun ((geometricMeasure p).map ((↑) : ℕ → ℝ)) (n : ℝ) = (1 - (p : ℝ)) ^ (n + 1) := by
  rw [survivalFun_def, cdf_map_cast_geometricMeasure hp (Nat.cast_nonneg n), Nat.floor_natCast]
  ring

/-- The real-cast geometric law `(geometricMeasure p).map ((↑) : ℕ → ℝ)` (`0 < p < 1`) satisfies
`HasLatticeTailComparison` against `f t = (1 - p) ^ (t + 1)` with exact parameters
`q_lo = q_hi = 1` and `r_lo = r_hi = 1 - p`, realizing Anderson's sharp Gumbel sandwich. -/
theorem hasLatticeTailComparison_geometricMeasure {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    HasLatticeTailComparison ((geometricMeasure p).map ((↑) : ℕ → ℝ))
      (fun t : ℝ ↦ (1 - (p : ℝ)) ^ (t + 1)) 1 1 (1 - (p : ℝ)) (1 - (p : ℝ)) := by
  have hp_ne : p ≠ 0 := fun h0 ↦ hp0.ne' (by simp [h0])
  have _ : IsProbabilityMeasure ((geometricMeasure p).map ((↑) : ℕ → ℝ)) :=
    isProbabilityMeasure_map_natCast _
  have hr0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hr1 : 1 - (p : ℝ) < 1 := by linarith
  have htop : rightEndpoint ((geometricMeasure p).map ((↑) : ℕ → ℝ)) = ⊤ := by
    rw [rightEndpoint_eq_top_iff]
    intro x
    let n := ⌈max x 0⌉₊
    have hxn : x ≤ (n : ℝ) := (le_max_left x 0).trans (Nat.le_ceil _)
    have hcdf_le := monotone_cdf ((geometricMeasure p).map ((↑) : ℕ → ℝ)) hxn
    have hsurv : 0 < survivalFun ((geometricMeasure p).map ((↑) : ℕ → ℝ)) (n : ℝ) := by
      rw [survivalFun_map_natCast_geometricMeasure hp_ne]
      exact pow_pos hr0 (n + 1)
    rw [survivalFun_def] at hsurv
    linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - (p : ℝ)) ^ (t + 1)) (Ici 0) :=
    (continuous_const.rpow (continuous_id.add continuous_const) fun _ ↦ Or.inl hr0.ne').continuousOn
  have hanti : StrictAntiOn (fun t : ℝ ↦ (1 - (p : ℝ)) ^ (t + 1)) (Ici 0) := fun s _ t _ hst ↦
    rpow_lt_rpow_of_exponent_gt hr0 hr1 (by linarith)
  have htend0 : Tendsto (fun t : ℝ ↦ (1 - (p : ℝ)) ^ (t + 1)) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_atTop_of_base_lt_one (1 - (p : ℝ)) (by linarith) hr1
    exact h1.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hS : Tendsto (fun n : ℕ ↦
      survivalFun ((geometricMeasure p).map ((↑) : ℕ → ℝ)) (n : ℝ) /
        ((1 - (p : ℝ)) ^ ((n : ℝ) + 1))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [survivalFun_map_natCast_geometricMeasure hp_ne, ← Nat.cast_add_one, rpow_natCast,
      div_self (pow_pos hr0 (n + 1)).ne']
  have hf : Tendsto (fun n : ℕ ↦
      (1 - (p : ℝ)) ^ (((n + 1 : ℕ) : ℝ) + 1) / (1 - (p : ℝ)) ^ ((n : ℝ) + 1))
      atTop (𝓝 (1 - (p : ℝ))) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    push_cast
    rw [show (n : ℝ) + 1 + 1 = ((n : ℝ) + 1) + 1 by ring, rpow_add hr0, rpow_one,
      mul_div_cancel_left₀ _ (rpow_pos_of_pos hr0 _).ne']
  exact hasLatticeTailComparison_of_tendsto
    (measure_compl_range_natCast_map _) htop hcont hanti htend0 zero_lt_one hr0.le hr1 hS hf

/-- Almost-sure logarithmic block-maximum law for independent geometric random variables
(`0 < p < 1`): `blockMax Y k ω / (log (k + 1) / log (1 - p)⁻¹) → 1` almost surely. -/
theorem ae_tendsto_blockMax_div_geometricMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) ((geometricMeasure p).map ((↑) : ℕ → ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ blockMax Y k ω / (log ((k : ℝ) + 1) / log (1 - (p : ℝ))⁻¹))
      atTop (𝓝 1) := by
  have hp_ne : p ≠ 0 := fun h0 ↦ hp0.ne' (by simp [h0])
  have hcomp := hasLatticeTailComparison_geometricMeasure hp0 hp1
  let _ : IsProbabilityMeasure ((geometricMeasure p).map ((↑) : ℕ → ℝ)) :=
    hcomp.isProbabilityMeasure
  have hr0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hr1 : 1 - (p : ℝ) < 1 := by linarith
  have hratio : Tendsto (fun n : ℕ ↦
      survivalFun ((geometricMeasure p).map ((↑) : ℕ → ℝ)) ((n : ℝ) + 1) /
        survivalFun ((geometricMeasure p).map ((↑) : ℕ → ℝ)) (n : ℝ))
      atTop (𝓝 (1 - (p : ℝ))) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [← Nat.cast_add_one, survivalFun_map_natCast_geometricMeasure hp_ne,
      survivalFun_map_natCast_geometricMeasure hp_ne, pow_succ,
      mul_div_cancel_left₀ _ (pow_pos hr0 (n + 1)).ne']
  exact ae_tendsto_blockMax_div_of_tendsto_survivalFun_ratio hindep hlaw
    hcomp.rightEndpoint_eq_top hr0 hr1 hratio

/-- Exact factorial tail equivalence for the real-cast rate-`λ` Poisson law (`0 < λ`):
`survivalFun ((poissonMeasure lam).map (↑)) n / (exp (-lam) * lam ^ (n + 1) / (n + 1)!) → 1`. -/
theorem tendsto_survivalFun_poissonMeasure_div_factorial {lam : ℝ≥0} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
      survivalFun ((poissonMeasure lam).map ((↑) : ℕ → ℝ)) (n : ℝ) /
        (exp (-(lam : ℝ)) * (lam : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))) atTop (𝓝 1) := by
  have _ : IsProbabilityMeasure ((poissonMeasure lam).map ((↑) : ℕ → ℝ)) :=
    isProbabilityMeasure_map_natCast _
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  let a : ℕ → ℝ := fun m ↦ exp (-(lam : ℝ)) * (lam : ℝ) ^ m / (m.factorial : ℝ)
  have ha_pos (m : ℕ) : 0 < a m :=
    div_pos (mul_pos (exp_pos _) (pow_pos hlam_pos m)) (Nat.cast_pos.mpr (Nat.factorial_pos m))
  have htail_tsum (n : ℕ) :
      survivalFun ((poissonMeasure lam).map ((↑) : ℕ → ℝ)) (n : ℝ) =
        ∑' j : ℕ, a (n + 1 + j) := by
    rw [survivalFun_map_natCast_eq]
    have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ ↦ ({n + 1 + j} : Set ℕ)) := by
      intro i j hij
      simp only [Function.onFun, disjoint_singleton]
      omega
    have hunion : Ioi n = ⋃ j : ℕ, ({n + 1 + j} : Set ℕ) := by
      ext m
      simp only [mem_Ioi, mem_iUnion, mem_singleton_iff]
      exact ⟨fun hm ↦ ⟨m - (n + 1), by omega⟩, fun ⟨j, hj⟩ ↦ by omega⟩
    rw [hunion, measureReal_def, measure_iUnion hdisj fun _ ↦ .of_discrete,
      ENNReal.tsum_toReal_eq fun j ↦ measure_ne_top _ _]
    refine tsum_congr fun j ↦ ?_
    change (poissonMeasure lam).real {n + 1 + j} = a (n + 1 + j)
    exact poissonMeasure_real_singleton lam (n + 1 + j)
  have hsum_a : Summable a := by
    simpa only [a, mul_div_assoc] using
      (Real.summable_pow_div_factorial (lam : ℝ)).mul_left (exp (-(lam : ℝ)))
  have hfact_ge (n j : ℕ) : ((n + 1).factorial : ℝ) * ((n : ℝ) + 2) ^ j ≤
      ((n + 1 + j).factorial : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hsucc : ((n + 1 + (j + 1)).factorial : ℝ) =
          (((n + 1 + j) + 1 : ℕ) : ℝ) * ((n + 1 + j).factorial : ℝ) := by
        rw [show n + 1 + (j + 1) = (n + 1 + j) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      rw [hsucc, pow_succ]
      have hmul_le : ((n : ℝ) + 2) ≤ (((n + 1 + j) + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc ((n + 1).factorial : ℝ) * (((n : ℝ) + 2) ^ j * ((n : ℝ) + 2))
          = ((n : ℝ) + 2) * (((n + 1).factorial : ℝ) * ((n : ℝ) + 2) ^ j) := by ring
        _ ≤ (((n + 1 + j) + 1 : ℕ) : ℝ) * ((n + 1 + j).factorial : ℝ) :=
            mul_le_mul hmul_le ih (by positivity) (by positivity)
  have hupper_lim : Tendsto (fun n : ℕ ↦ (1 - (lam : ℝ) / ((n : ℝ) + 2))⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (lam : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at h1
    simpa only [inv_one] using h1.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    rw [htail_tsum n, one_le_div (ha_pos (n + 1))]
    have hsum_shift : Summable (fun j : ℕ ↦ a (n + 1 + j)) :=
      (summable_nat_add_iff (n + 1)).mpr hsum_a |>.congr fun j ↦ by simp [Nat.add_comm]
    exact hsum_shift.le_tsum 0 fun j _ ↦ (ha_pos _).le
  · obtain ⟨N, hN⟩ := exists_nat_gt (lam : ℝ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt_lam : (lam : ℝ) < (n : ℝ) + 2 := by
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hq_nn : 0 ≤ (lam : ℝ) / ((n : ℝ) + 2) := by positivity
    have hq_lt1 : (lam : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr hlt_lam
    have hsum_shift : Summable (fun j : ℕ ↦ a (n + 1 + j)) :=
      (summable_nat_add_iff (n + 1)).mpr hsum_a |>.congr fun j ↦ by simp [Nat.add_comm]
    have hsum_geom : Summable (fun j : ℕ ↦ a (n + 1) * ((lam : ℝ) / ((n : ℝ) + 2)) ^ j) :=
      (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left (a (n + 1))
    have hterm_le (j : ℕ) : a (n + 1 + j) ≤ a (n + 1) * ((lam : ℝ) / ((n : ℝ) + 2)) ^ j := by
      dsimp only [a]
      rw [pow_add, div_pow]
      have h1 := div_le_div_of_nonneg_left
        (by positivity : 0 ≤ exp (-(lam : ℝ)) * ((lam : ℝ) ^ (n + 1) * (lam : ℝ) ^ j))
        (by positivity : 0 < ((n + 1).factorial : ℝ) * ((n : ℝ) + 2) ^ j) (hfact_ge n j)
      refine h1.trans_eq ?_
      field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))).ne',
        (pow_pos (by positivity : 0 < (n : ℝ) + 2) j).ne']
    have htsum_le : ∑' j : ℕ, a (n + 1 + j) ≤
        a (n + 1) * (1 - (lam : ℝ) / ((n : ℝ) + 2))⁻¹ := by
      calc ∑' j : ℕ, a (n + 1 + j)
          ≤ ∑' j : ℕ, a (n + 1) * ((lam : ℝ) / ((n : ℝ) + 2)) ^ j :=
            hsum_shift.tsum_le_tsum hterm_le hsum_geom
        _ = a (n + 1) * ∑' j : ℕ, ((lam : ℝ) / ((n : ℝ) + 2)) ^ j := tsum_mul_left
        _ = a (n + 1) * (1 - (lam : ℝ) / ((n : ℝ) + 2))⁻¹ := by
            rw [tsum_geometric_of_lt_one hq_nn hq_lt1]
    rw [htail_tsum n, div_le_iff₀ (ha_pos (n + 1)), mul_comm]
    exact htsum_le

/-- Stirling power-factorial tail equivalence for the real-cast rate-`λ` Poisson law (`0 < λ`):
`survivalFun ((poissonMeasure lam).map (↑)) n / f_lam n → 1`, where
`f_lam x = (exp (-lam) * lam / √(2 * π)) * (lam * exp 1) ^ x * (1 / x) ^ (x + 3 / 2)`. -/
theorem tendsto_survivalFun_poissonMeasure_div_powerFactorial {lam : ℝ≥0} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
      survivalFun ((poissonMeasure lam).map ((↑) : ℕ → ℝ)) (n : ℝ) /
        ((exp (-(lam : ℝ)) * (lam : ℝ) / √(2 * π)) * ((lam : ℝ) * exp 1) ^ (n : ℝ) *
          (1 / (n : ℝ)) ^ ((n : ℝ) + 3 / 2))) atTop (𝓝 1) := by
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  let α : ℝ := exp (-(lam : ℝ)) * (lam : ℝ) / √(2 * π)
  let γ : ℝ := (lam : ℝ) * exp 1
  let f : ℝ → ℝ := fun x ↦ α * γ ^ x * (1 / x) ^ (x + 3 / 2)
  have hstirling : Tendsto (fun n : ℕ ↦
      (exp (-(lam : ℝ)) * (lam : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) / f (n : ℝ))
      atTop (𝓝 1) := by
    have hs1 : Tendsto (fun n : ℕ ↦ √π / Stirling.stirlingSeq (n + 1)) atTop (𝓝 1) := by
      have h := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
      have hd := tendsto_const_nhds (x := √π) |>.div h (sqrt_pos.mpr pi_pos).ne'
      rwa [div_self (sqrt_pos.mpr pi_pos).ne'] at hd
    have he1 : Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / (n : ℝ)) ^ n) atTop (𝓝 (exp 1)) := by
      have hlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * log (1 + (1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
        have hd := ((hasDerivAt_log one_ne_zero).tendsto_slope_zero_right).comp
          (tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
            (eventually_gt_atTop 0).mono fun n hn ↦ inv_pos.mpr (Nat.cast_pos.mpr hn)⟩)
        rw [inv_one] at hd
        refine hd.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
        simp [Function.comp_apply, one_div]
      refine (continuous_exp.tendsto 1 |>.comp hlog).congr'
        ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
      have hpos : 0 < 1 + (1 : ℝ) / (n : ℝ) := by positivity
      dsimp only [Function.comp_apply]
      rw [exp_nat_mul, exp_log hpos]
    have hr1 : Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / (n : ℝ)) ^ (3 / 2 : ℝ)) atTop (𝓝 1) := by
      have hbase : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        rwa [add_zero] at h
      have h := hbase.rpow_const (p := (3 / 2 : ℝ)) (Or.inl one_ne_zero)
      rwa [one_rpow] at h
    have hpow_lim : Tendsto (fun n : ℕ ↦
        exp 1 / ((1 + (1 : ℝ) / (n : ℝ)) ^ n * (1 + (1 : ℝ) / (n : ℝ)) ^ (3 / 2 : ℝ)))
        atTop (𝓝 1) := by
      have hden := he1.mul hr1
      rw [mul_one] at hden
      have hd := (tendsto_const_nhds (x := exp 1)).div hden (exp_pos 1).ne'
      rwa [div_self (exp_pos 1).ne'] at hd
    have hprod := hs1.mul hpow_lim
    rw [mul_one] at hprod
    refine hprod.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1n_eq : 1 + (1 : ℝ) / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    have hst_eq : Stirling.stirlingSeq (n + 1) =
        ((n + 1).factorial : ℝ) /
          (√(2 * ((n : ℝ) + 1)) * (((n : ℝ) + 1) / exp 1) ^ (n + 1)) := by
      simp [Stirling.stirlingSeq]
    dsimp only [Function.comp_apply, f, α, γ]
    rw [hst_eq, h1n_eq, div_div_eq_mul_div,
      show √(2 * π) = √2 * √π by rw [sqrt_mul zero_le_two],
      show √(2 * ((n : ℝ) + 1)) = √2 * √((n : ℝ) + 1) by rw [sqrt_mul zero_le_two],
      rpow_natCast, mul_pow, pow_succ (lam : ℝ),
      show (1 / (n : ℝ)) ^ ((n : ℝ) + 3 / 2) =
        (n : ℝ)⁻¹ ^ n * (n : ℝ)⁻¹ ^ (3 / 2 : ℝ) by
          rw [one_div, rpow_add (inv_pos.mpr hn_pos), rpow_natCast],
      div_rpow hn1_pos.le hn_pos.le,
      show ((n : ℝ) + 1) ^ (3 / 2 : ℝ) = ((n : ℝ) + 1) * √((n : ℝ) + 1) by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hn1_pos, rpow_one,
          sqrt_eq_rpow],
      show (n : ℝ)⁻¹ ^ (3 / 2 : ℝ) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ by
        rw [inv_rpow hn_pos.le],
      div_pow ((n : ℝ) + 1) (exp 1), pow_succ ((n : ℝ) + 1), pow_succ (exp 1),
      div_pow ((n : ℝ) + 1) (n : ℝ), inv_pow]
    have hsqrt_pos : 0 < √((n : ℝ) + 1) := sqrt_pos.mpr hn1_pos
    have hsqrt2_pos : 0 < √2 := sqrt_pos.mpr zero_lt_two
    have hsqrtpi_pos : 0 < √π := sqrt_pos.mpr pi_pos
    have hfact_pos : 0 < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hrpow_pos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := rpow_pos_of_pos hn_pos _
    field_simp [hlam_pos.ne', hn_pos.ne', hn1_pos.ne', hsqrt_pos.ne', hsqrt2_pos.ne',
      hsqrtpi_pos.ne', hfact_pos.ne', hrpow_pos.ne', (exp_pos 1).ne', (exp_pos (-(lam : ℝ))).ne']
  have hmul := (tendsto_survivalFun_poissonMeasure_div_factorial hlam).mul hstirling
  rw [mul_one] at hmul
  refine hmul.congr fun n ↦ ?_
  have hterm_ne : exp (-(lam : ℝ)) * (lam : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) ≠ 0 :=
    (div_pos (mul_pos (exp_pos _) (pow_pos hlam_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
  exact div_mul_div_cancel₀ hterm_ne

/-- The real-cast rate-`λ` Poisson law (`0 < λ`) satisfies the `r_lo = r_hi = 0` Anderson–Serfozo
lattice tail comparison predicate against `latticeLogLinearFun (survivalFun _)` with exact
parameters `q_lo = q_hi = 1` and `r_lo = r_hi = 0` (yielding the shifted lower and unshifted upper
Gumbel envelopes of Theorem `\ref{thm:evt-anderson-serfozo-envelopes}`). -/
theorem hasLatticeTailComparison_poissonMeasure {lam : ℝ≥0} (hlam : 0 < lam) :
    HasLatticeTailComparison ((poissonMeasure lam).map ((↑) : ℕ → ℝ))
      (latticeLogLinearFun (survivalFun ((poissonMeasure lam).map ((↑) : ℕ → ℝ)))) 1 1 0 0 := by
  have _ : IsProbabilityMeasure ((poissonMeasure lam).map ((↑) : ℕ → ℝ)) :=
    isProbabilityMeasure_map_natCast _
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  let μ := (poissonMeasure lam).map ((↑) : ℕ → ℝ)
  let f : ℝ → ℝ := latticeLogLinearFun (survivalFun μ)
  have hS_pos (n : ℕ) : 0 < survivalFun μ (n : ℝ) := by
    rw [survivalFun_map_natCast_eq]
    have hmem : ({n + 1} : Set ℕ) ⊆ Ioi n := by intro m hm; simp at hm ⊢; omega
    have hge : (poissonMeasure lam).real {n + 1} ≤ (poissonMeasure lam).real (Ioi n) :=
      measureReal_mono hmem
    rw [poissonMeasure_real_singleton] at hge
    exact lt_of_lt_of_le (div_pos (mul_pos (exp_pos _) (pow_pos hlam_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))) hge
  have hS_strict : StrictAnti (fun n : ℕ ↦ survivalFun μ (n : ℝ)) := by
    refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    rw [survivalFun_map_natCast_eq, survivalFun_map_natCast_eq]
    have hsub := poissonMeasure_real_tail_succ lam n
    change (poissonMeasure lam).real (Ioi (n + 1)) =
      (poissonMeasure lam).real (Ioi n) -
        exp (-(lam : ℝ)) * (lam : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) at hsub
    rw [hsub]
    have hpos : 0 < exp (-(lam : ℝ)) * (lam : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
      div_pos (mul_pos (exp_pos _) (pow_pos hlam_pos _))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
    linarith
  have hS_tend0 : Tendsto (fun n : ℕ ↦ survivalFun μ (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_survivalFun_atTop μ).comp tendsto_natCast_atTop_atTop
  obtain ⟨hf_cont, hf_anti, hf_tend0⟩ :=
    continuousOn_and_strictAntiOn_latticeLogLinearFun_of_nat hS_strict hS_tend0
  have hf_nat (n : ℕ) : f (n : ℝ) = survivalFun μ (n : ℝ) :=
    latticeLogLinearFun_natCast (hS_pos n)
  have htop : rightEndpoint μ = ⊤ := by
    rw [rightEndpoint_eq_top_iff]
    intro x
    let n := ⌈max x 0⌉₊
    have hxn : x ≤ (n : ℝ) := (le_max_left x 0).trans (Nat.le_ceil _)
    have hcdf_le := monotone_cdf μ hxn
    have hsurv := hS_pos n
    rw [survivalFun_def] at hsurv
    linarith
  have hS_ratio : Tendsto (fun n : ℕ ↦
      survivalFun μ ((n + 1 : ℕ) : ℝ) / survivalFun μ (n : ℝ)) atTop (𝓝 0) := by
    have hfac := tendsto_survivalFun_poissonMeasure_div_factorial hlam
    have hfac_succ := hfac.comp (tendsto_add_atTop_nat 1)
    have hquot : Tendsto (fun n : ℕ ↦
        (exp (-(lam : ℝ)) * (lam : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ)) /
          (exp (-(lam : ℝ)) * (lam : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (lam : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine h0.congr fun n ↦ ?_
      rw [pow_succ (lam : ℝ) (n + 1), show n + 2 = (n + 1) + 1 by ring, Nat.factorial_succ,
        Nat.cast_mul]
      push_cast
      field_simp [(exp_pos (-(lam : ℝ))).ne', (pow_pos hlam_pos (n + 1)).ne',
        (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))).ne', (by positivity : (n : ℝ) + 2 ≠ 0)]
      ring
    have hm := (hfac_succ.div hfac one_ne_zero).mul hquot
    rw [div_one, mul_zero] at hm
    refine hm.congr fun n ↦ ?_
    have h1 : exp (-(lam : ℝ)) * (lam : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) ≠ 0 :=
      (div_pos (mul_pos (exp_pos _) (pow_pos hlam_pos _))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
    have h2 : exp (-(lam : ℝ)) * (lam : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ) ≠ 0 :=
      (div_pos (mul_pos (exp_pos _) (pow_pos hlam_pos _))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
    change (survivalFun μ ((n + 1 : ℕ) : ℝ) /
        (exp (-(lam : ℝ)) * (lam : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ))) /
        (survivalFun μ (n : ℝ) /
          (exp (-(lam : ℝ)) * (lam : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))) *
        ((exp (-(lam : ℝ)) * (lam : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ)) /
          (exp (-(lam : ℝ)) * (lam : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))) =
      survivalFun μ ((n + 1 : ℕ) : ℝ) / survivalFun μ (n : ℝ)
    field_simp [h1, h2, (hS_pos n).ne']
  have hS_div_f : Tendsto (fun n : ℕ ↦ survivalFun μ (n : ℝ) / f (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [hf_nat n, div_self (hS_pos n).ne']
  have hf_div : Tendsto (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℝ) / f (n : ℝ)) atTop (𝓝 0) :=
    hS_ratio.congr fun n ↦ by rw [hf_nat (n + 1), hf_nat n]
  exact hasLatticeTailComparison_of_tendsto
    (measure_compl_range_natCast_map _) htop hf_cont hf_anti hf_tend0 zero_lt_one le_rfl
    zero_lt_one hS_div_f hf_div

/-- Almost-sure iterated-logarithmic block-maximum law for independent rate-`λ` Poisson random
variables (`0 < λ`): `blockMax Y k ω / (log (k + 1) / log (log (k + 1))) → 1` almost surely, and
likewise relative to the power-factorial threshold sequence `b k`. -/
theorem ae_tendsto_blockMax_div_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {lam : ℝ≥0} (hlam : 0 < lam)
    (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) ((poissonMeasure lam).map ((↑) : ℕ → ℝ)) P) :
    (∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦
      blockMax Y k ω /
        genInvDecreasing (fun x : ℝ ↦
          (exp (-(lam : ℝ)) * (lam : ℝ) / √(2 * π)) * ((lam : ℝ) * exp 1) ^ x *
            (1 / x) ^ (x + 3 / 2)) (1 / ((k : ℝ) + 1)))
      atTop (𝓝 1)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦
      blockMax Y k ω / (log ((k : ℝ) + 1) / log (log ((k : ℝ) + 1)))) atTop (𝓝 1)) := by
  have _ : IsProbabilityMeasure ((poissonMeasure lam).map ((↑) : ℕ → ℝ)) :=
    isProbabilityMeasure_map_natCast _
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  exact ae_tendsto_blockMax_div_of_powerFactorial hindep hlaw
    (div_pos (mul_pos (exp_pos _) hlam_pos) (sqrt_pos.mpr (by positivity)))
    (mul_pos hlam_pos (exp_pos 1)) (by norm_num)
    (tendsto_survivalFun_poissonMeasure_div_powerFactorial hlam)

end GeometricAndPoissonRealizations

end ProbabilityTheory
