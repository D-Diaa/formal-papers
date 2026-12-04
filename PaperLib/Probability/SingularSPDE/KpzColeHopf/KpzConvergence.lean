module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.SheConvergence
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.MollifiedNoise
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Strict Positivity and Cole–Hopf Convergence for the 1D KPZ Equation on $\mathbb{T}^1$

This module establishes the two remaining pillars needed for
`ProbabilityTheory.bhz_kpzOneDim_coleHopf_wellPosedness`:

1. **Mueller-type strict positivity** (`mildTorusSheSol_one_pos_ae`,
   `mildTorusSheSol_exp_pos_ae`): splitting $[0, T]$ into $N$ slabs of width $\Delta = T / N$,
   applying a uniform-in-noise $O(\Delta^2)$ Kolmogorov supremum deviation bound around $1$, and
   propagating lower bounds across slabs via the classical heat comparison principle along a common
   almost-sure convergent mollifier subsequence.
2. **Cole–Hopf KPZ convergence** (`kpz_coleHopf_limit_raw`): passing from uniform convergence in
   probability of the renormalized mollified SHE solutions $w_\varepsilon \to w$ and almost-sure
   strict positivity $\inf_{[0, T] \times \mathbb{T}^1} w > 0$ to uniform convergence in
   probability of every classical renormalized KPZ solution family $h_\varepsilon \to \log w$.
-/

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory.KpzColeHopf

section ElementaryBounds

private lemma summable_rpow_half_div_rpow_factorial {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ R ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ) :=
  (summable_pow_div_rpow_factorial (Real.sqrt R)).congr fun n ↦ by
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (R ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul hR]
    congr 1; ring

private lemma abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := by
  have hle : ∀ u v : ℝ, u ≤ v → Real.exp v - Real.exp u ≤ Real.exp v * (v - u) := by
    intro u v huv
    have h1 : 1 + (u - v) ≤ Real.exp (u - v) := by
      simpa only [add_comm] using Real.add_one_le_exp (u - v)
    have h2 : Real.exp v * Real.exp (u - v) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos v).le
    rw [h2] at h3
    linarith
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab),
      abs_sub_comm (Real.exp a) (Real.exp b),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab))]
    exact hle a b hab
  · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba))]
    exact hle b a hba

private lemma abs_log_sub_log_le {c u v : ℝ} (hc : 0 < c) (hu : c ≤ u) (hv : c ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / c := by
  have h1 : ∀ a b : ℝ, c ≤ a → c ≤ b → Real.log a - Real.log b ≤ |a - b| / c := by
    intro a b ha hb
    have hap : 0 < a := hc.trans_le ha
    have hbp : 0 < b := hc.trans_le hb
    calc Real.log a - Real.log b
        = Real.log (a / b) := (Real.log_div hap.ne' hbp.ne').symm
      _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos hap hbp)
      _ = (a - b) / b := by field_simp [hbp.ne']
      _ ≤ |a - b| / b := div_le_div_of_nonneg_right (le_abs_self _) hbp.le
      _ ≤ |a - b| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hb
  exact abs_le.mpr ⟨by have := h1 v u hv hu; rw [abs_sub_comm] at this; linarith, h1 u v hu hv⟩

/-- Uniform-in-noise $O(\Delta^2)$ Kolmogorov supremum deviation bound around $1$ for
`mildTorusSheSol` with constant initial datum $w_0 \equiv 1$ on any slab $[0, \Delta]$ with
$0 < \Delta \le \min(1, T)$. The constant $K$ depends only on $T$ and is independent of the
probability space and white noise `W`. -/
public theorem exists_mildTorusSheSol_one_deviation_uniform {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
      {Δ δ : ℝ} (hΔ : 0 < Δ), Δ ≤ 1 → Δ ≤ T → 0 < δ →
      μ {om : Ω | ∃ z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1),
          δ ≤ |mildTorusSheSol hW hΔ (continuous_const (y := (1 : ℝ))) om z - 1|} ≤
        ENNReal.ofReal (K / δ ^ (16 : ℕ) * Δ ^ (2 : ℕ)) := by
  let S_T : ℝ := ∑' n : ℕ, (15 * sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
    (n.factorial : ℝ) ^ (1 / 4 : ℝ)
  have hST_nn : 0 ≤ S_T := tsum_nonneg fun n ↦
    div_nonneg (Real.rpow_nonneg (by have := sheChaosBase_pos T; positivity) _) (by positivity)
  let C_T : ℝ := (Real.sqrt 15 * (Real.sqrt 32 + Real.sqrt (3 + Real.sqrt T)) * S_T) ^ (16 : ℕ)
  have hCT_nn : 0 ≤ C_T := by positivity
  refine ⟨kolmogorovConst 16 4 C_T, kolmogorovConst_nonneg (by norm_num) (by norm_num) hCT_nn, ?_⟩
  intro Ω _ μ W hW Δ δ hΔ hΔ1 hΔT hδ
  have h1c : Continuous (fun _ : UnitAddTorus (Fin 1) ↦ (1 : ℝ)) := continuous_const
  have heq : {om | ∃ z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1),
        δ ≤ |mildTorusSheSol hW hΔ h1c om z - 1|} =
      {om | ∃ z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1),
        δ ≤ |mildTorusSheSol hW hΔ h1c om z - torusHeatFlow1D (fun _ ↦ 1) z.1.1 z.2|} := by
    ext om; simp only [mem_ofPred_eq, torusHeatFlow1D_const]
  rw [heq]
  have hkol := measure_exists_mildTorusSheSol_sub_heatFlow_ge_le hW h1c zero_le_one
    (fun _ ↦ by norm_num) hΔ hΔT hδ
  refine hkol.trans (ENNReal.ofReal_le_ofReal ?_)
  have hΔ14_le : Δ ^ (1 / 4 : ℝ) ≤ Δ ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hΔ hΔ1 (by norm_num)
  have hsum_le : (∑' n : ℕ, (15 * sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) /
      (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ≤ S_T :=
    Summable.tsum_le_tsum (fun n ↦ div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by have := sheChaosBase_pos T; positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΔT)
            (by have := sheChaosBase_pos T; positivity)) (by positivity))
        (by positivity))
      (summable_rpow_half_div_rpow_factorial (by have := sheChaosBase_pos T; positivity))
      (summable_rpow_half_div_rpow_factorial (by have := sheChaosBase_pos T; positivity))
  have hbase_le : 1 * Real.sqrt 15 *
        (Real.sqrt 32 * Δ ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ)) *
        (∑' n : ℕ, (15 * sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) /
          (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ≤
      Δ ^ (1 / 8 : ℝ) * (Real.sqrt 15 * (Real.sqrt 32 + Real.sqrt (3 + Real.sqrt T)) * S_T) := by
    have hmid : Real.sqrt 32 * Δ ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ) ≤
        (Real.sqrt 32 + Real.sqrt (3 + Real.sqrt T)) * Δ ^ (1 / 8 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hΔ14_le (Real.sqrt_nonneg (3 + Real.sqrt T))
      linarith
    have hsum_nn : 0 ≤ ∑' n : ℕ, (15 * sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ) :=
      tsum_nonneg fun n ↦ div_nonneg (Real.rpow_nonneg
        (by have := sheChaosBase_pos T; positivity) _) (by positivity)
    calc 1 * Real.sqrt 15 *
            (Real.sqrt 32 * Δ ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ)) *
            (∑' n : ℕ, (15 * sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) /
              (n.factorial : ℝ) ^ (1 / 4 : ℝ))
        ≤ Real.sqrt 15 * ((Real.sqrt 32 + Real.sqrt (3 + Real.sqrt T)) * Δ ^ (1 / 8 : ℝ)) *
            S_T := by
          rw [one_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg 15)) hsum_le hsum_nn
            (by positivity)
      _ = Δ ^ (1 / 8 : ℝ) * (Real.sqrt 15 * (Real.sqrt 32 + Real.sqrt (3 + Real.sqrt T)) * S_T) :=
          by ring
  have hinc_le : sheIncConst 1 Δ T ≤ Δ ^ (2 : ℕ) * C_T := by
    rw [sheIncConst_def]
    have hpow := pow_le_pow_left₀ (by
      have hsum_nn : 0 ≤ ∑' n : ℕ, (15 * sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) /
          (n.factorial : ℝ) ^ (1 / 4 : ℝ) :=
        tsum_nonneg fun n ↦ div_nonneg (Real.rpow_nonneg
          (by have := sheChaosBase_pos T; positivity) _) (by positivity)
      positivity) hbase_le 16
    refine hpow.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (Δ ^ (1 / 8 : ℝ)) 16, ← Real.rpow_mul hΔ.le]
    have hexp : (1 / 8 : ℝ) * (16 : ℕ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  have hkol_le : kolmogorovConst 16 4 (sheIncConst 1 Δ T) ≤
      Δ ^ (2 : ℕ) * kolmogorovConst 16 4 C_T := by
    have hmono : kolmogorovConst 16 4 (sheIncConst 1 Δ T) ≤
        kolmogorovConst 16 4 (Δ ^ (2 : ℕ) * C_T) := by
      have h1 : kolmogorovConst 16 4 (sheIncConst 1 Δ T) =
          sheIncConst 1 Δ T * kolmogorovConst 16 4 1 := by
        rw [← kolmogorovConst_mul, mul_one]
      have h2 : kolmogorovConst 16 4 (Δ ^ (2 : ℕ) * C_T) =
          (Δ ^ (2 : ℕ) * C_T) * kolmogorovConst 16 4 1 := by
        rw [← kolmogorovConst_mul, mul_one]
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right hinc_le
        (kolmogorovConst_nonneg (by norm_num) (by norm_num) zero_le_one)
    exact hmono.trans_eq (kolmogorovConst_mul 16 4 (Δ ^ (2 : ℕ)) C_T)
  calc kolmogorovConst 16 4 (sheIncConst 1 Δ T) / δ ^ (16 : ℕ)
      ≤ (Δ ^ (2 : ℕ) * kolmogorovConst 16 4 C_T) / δ ^ (16 : ℕ) :=
        div_le_div_of_nonneg_right hkol_le (by positivity)
    _ = kolmogorovConst 16 4 C_T / δ ^ (16 : ℕ) * Δ ^ (2 : ℕ) := by ring

private lemma exists_subseq_ae_of_tendsto_nhds_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} (A : Fin m → ℕ → ℝ → Set Ω)
    (hA : ∀ k n, Tendsto (fun ε : ℝ ↦ μ (A k n ε)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ εSeq : ℕ → ℝ, (∀ j, εSeq j ∈ Ioc (0 : ℝ) 1) ∧
      ∀ᵐ om ∂μ, ∀ k : Fin m, ∀ᶠ j in atTop, om ∉ A k j (εSeq j) := by
  have hex : ∀ j : ℕ, ∃ ε ∈ Ioc (0 : ℝ) 1,
      ∀ k : Fin m, μ (A k j ε) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := fun j ↦ by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) ^ j) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ε ∈ Ioc (0 : ℝ) 1 ∧ ∀ k : Fin m, μ (A k j ε) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
        eventually_all.mpr fun k ↦ (ENNReal.tendsto_nhds_zero.mp (hA k j)) _ hpos] with ε hε hbd
      exact ⟨hε, hbd⟩
    exact hev.exists
  choose εSeq hε_mem hε_bd using hex
  refine ⟨εSeq, hε_mem, ?_⟩
  rw [ae_all_iff]
  intro k
  let S : Set Ω := {om : Ω | ¬ ∀ᶠ j in atTop, om ∉ A k j (εSeq j)}
  suffices hzero : μ S = 0 by
    rwa [ae_iff]
  have hle_N : ∀ N : ℕ, μ S ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) := fun N ↦ by
    have hsub : S ⊆ ⋃ j : ℕ, A k (j + N) (εSeq (j + N)) := by
      intro om hom
      have hnot : ¬ ∃ M, ∀ j ≥ M, om ∉ A k j (εSeq j) := by
        simpa only [S, mem_ofPred_eq, eventually_atTop] using hom
      push Not at hnot
      obtain ⟨j, hjN, hmem⟩ := hnot N
      exact mem_iUnion.mpr ⟨j - N, by rwa [Nat.sub_add_cancel hjN]⟩
    have hs_geom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + N)) := by
      have h1 : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      exact (h1.mul_right ((1 / 2 : ℝ) ^ N)).congr fun j ↦ (pow_add (1 / 2 : ℝ) j N).symm
    have hsum_eq : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N) = 2 * (1 / 2 : ℝ) ^ N := by
      have h1 : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N) =
          (∑' j : ℕ, (1 / 2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ N := by
        rw [← tsum_mul_right]
        congr 1; ext j; rw [pow_add]
      rw [h1, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    calc μ S ≤ μ (⋃ j : ℕ, A k (j + N) (εSeq (j + N))) := measure_mono hsub
      _ ≤ ∑' j : ℕ, μ (A k (j + N) (εSeq (j + N))) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + N)) :=
          tsum_le_tsum fun j ↦ hε_bd (j + N) k
      _ = ENNReal.ofReal (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_geom).symm
      _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) := by rw [hsum_eq]
  have htend_r : Tendsto (fun N : ℕ ↦ 2 * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa only [mul_zero] using h0.const_mul 2
  have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal htend_r
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_N) bot_le

end ElementaryBounds

section TimeShift

private def timeShiftEquiv (s : ℝ) :
    (ℝ × UnitAddTorus (Fin 1)) ≃ᵐ (ℝ × UnitAddTorus (Fin 1)) :=
  (MeasurableEquiv.subRight s).prodCongr (MeasurableEquiv.refl _)

private lemma measurePreserving_timeShiftEquiv (s : ℝ) :
    MeasurePreserving (timeShiftEquiv s) (torusSpaceTimeMeasure 1) (torusSpaceTimeMeasure 1) :=
  (measurePreserving_sub_right volume s).prod (MeasurePreserving.id volume)

private def timeShiftWhiteNoise {Ω : Type*}
    (W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ) (s : ℝ) :
    (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ :=
  fun φ ↦ W (fun p ↦ φ (p.1 - s, p.2))

private lemma isTorusSpaceTimeWhiteNoise_timeShift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) (s : ℝ) :
    IsTorusSpaceTimeWhiteNoise 1 μ (timeShiftWhiteNoise W s) := by
  have hmp := measurePreserving_timeShiftEquiv s
  refine ⟨hW.isGaussianProcess.comp_right
      (fun (φ : ℝ × UnitAddTorus (Fin 1) → ℝ) p ↦ φ (p.1 - s, p.2)), hW.map_zero,
    fun φ₁ φ₂ h₁ h₂ ↦ ?_, fun c φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩
  · exact hW.map_add _ _ (h₁.comp_measurePreserving hmp) (h₂.comp_measurePreserving hmp)
  · exact hW.map_smul c _ (hφ.comp_measurePreserving hmp)
  · exact hW.integral_eq_zero _ (hφ.comp_measurePreserving hmp)
  · change ∫ om, W (φ₁ ∘ timeShiftEquiv s) om * W (φ₂ ∘ timeShiftEquiv s) om ∂μ = _
    rw [hW.integral_mul_eq _ _ (h₁.comp_measurePreserving hmp) (h₂.comp_measurePreserving hmp)]
    exact hmp.integral_comp' (fun p ↦ φ₁ p * φ₂ p)

private lemma isSmoothMollifiedWhiteNoiseFor_timeShift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    {ρ : ℝ × (Fin 1 → ℝ) → ℝ} {ε : ℝ} {ξ : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε ξ) (s : ℝ) :
    IsSmoothMollifiedWhiteNoiseFor 1 μ (timeShiftWhiteNoise W s) ρ ε
      (fun om p ↦ ξ om (p.1 + s, p.2)) := by
  refine ⟨?_, fun z ↦ hξ.2.1 (z.1 + s, z.2), fun tx ↦ ?_⟩
  · filter_upwards [hξ.1] with om hom
    exact hom.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  · have hfun : (fun sy : ℝ × UnitAddTorus (Fin 1) ↦
          torusPeriodizedKernel 1 ρ ε (tx.1 - (sy.1 - s), tx.2 - sy.2)) =
        fun sy ↦ torusPeriodizedKernel 1 ρ ε ((tx.1 + s) - sy.1, tx.2 - sy.2) :=
      funext fun sy ↦ by congr 2; ring
    simpa only [timeShiftWhiteNoise, hfun] using hξ.2.2 (tx.1 + s, tx.2)

private lemma isClassicalLinearHeatSolution_timeShift {T Δ s c : ℝ}
    {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ} {w₀ : UnitAddTorus (Fin 1) → ℝ}
    {w : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hw : IsClassicalLinearHeatSolution T c ξ w₀ w)
    (hs : 0 ≤ s) (hΔT : s + Δ ≤ T) :
    IsClassicalLinearHeatSolution Δ c (fun p ↦ ξ (p.1 + s, p.2)) (fun x ↦ w (s, x))
      (fun p ↦ w (p.1 + s, p.2)) := by
  refine ⟨?_, ?_, fun x ↦ by dsimp only; rw [zero_add], fun t ht x ↦ ?_⟩
  · refine hw.1.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn ?_
    rintro ⟨u, y⟩ ⟨⟨hu0, huΔ⟩, _⟩
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  · refine hw.2.1.comp (((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn) ?_
    rintro ⟨u, y⟩ ⟨⟨hu0, huΔ⟩, _⟩
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  · have hts : t + s ∈ Ioc (0 : ℝ) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd := hw.2.2.2 (t + s) hts x
    have hshift_d : HasDerivWithinAt (fun u : ℝ ↦ u + s) 1 (Ioc (0 : ℝ) Δ) t :=
      (hasDerivWithinAt_id t (Ioc (0 : ℝ) Δ)).add_const s
    have hmaps : MapsTo (fun u : ℝ ↦ u + s) (Ioc (0 : ℝ) Δ) (Ioc (0 : ℝ) T) := fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simpa only [mul_one, Function.comp_def] using hd.comp t hshift_d hmaps

end TimeShift

section MuellerPositivity

private lemma measure_eq_zero_of_le_forall_ofReal_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Set Ω}
    (hle : ∀ η : ℝ, 0 < η → μ S ≤ ENNReal.ofReal η) : μ S = 0 := by
  have htend_r : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal htend_r
  exact le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ hle _ (by positivity))
    bot_le

/-- **Mueller-type almost-sure strict positivity for constant initial datum $w_0 \equiv 1$**:
splitting $[0, T]$ into $N$ slabs of width $\Delta = T / N$, the $O(\Delta^2)$ uniform deviation
bound controls the bad-slab probability by $O(N \Delta^2) = O(T^2 / N) \to 0$, and on the good
event the classical heat comparison principle propagates positivity across all $N$ slabs along a
common almost-sure convergent mollifier subsequence. -/
public theorem mildTorusSheSol_one_pos_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) :
    ∀ᵐ om ∂μ, ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      0 < mildTorusSheSol hW hT (continuous_const (y := (1 : ℝ))) om z := by
  classical
  have h1c : Continuous (fun _ : UnitAddTorus (Fin 1) ↦ (1 : ℝ)) := continuous_const
  have h1cd : ContDiff ℝ ∞ fun _ : Fin 1 → ℝ ↦ (1 : ℝ) := contDiff_const
  let S_zero : Set Ω := {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
    mildTorusSheSol hW hT h1c om z ≤ 0}
  suffices hzero : μ S_zero = 0 by
    rw [ae_iff]
    refine measure_mono_null (fun om hom ↦ ?_) hzero
    push Not at hom
    exact hom
  refine measure_eq_zero_of_le_forall_ofReal_pos fun η hη ↦ ?_
  obtain ⟨ρ₀, hρ₀⟩ := exists_isSpatiallyEvenMollifier 1
  let ξEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ := fun ε ↦
    if h : ε ∈ Ioc (0 : ℝ) 1 then
      (exists_isSmoothMollifiedWhiteNoiseFor hW hρ₀.1 h.1).choose
    else 0
  have hξ : ∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ₀ ε (ξEps ε) :=
    fun ε hε ↦ by
      dsimp only [ξEps]
      split_ifs
      exact (exists_isSmoothMollifiedWhiteNoiseFor hW hρ₀.1 hε.1).choose_spec
  obtain ⟨K, hK_nn, hK⟩ := exists_mildTorusSheSol_one_deviation_uniform hT
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (max T (K * (2 : ℝ) ^ (16 : ℕ) * T ^ (2 : ℕ) / η)))
  have hN_ge1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hN_gt
    exact_mod_cast this.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN_ge1)
  have hT_lt_N : T < (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN_gt
  let Δ : ℝ := T / (N : ℝ)
  have hΔ_pos : 0 < Δ := div_pos hT hN_pos
  have hΔ_le1 : Δ ≤ 1 := (div_le_one hN_pos).mpr hT_lt_N.le
  have hΔ_leT : Δ ≤ T := div_le_self hT.le (by exact_mod_cast hN_ge1)
  have hNΔ : (N : ℝ) * Δ = T := mul_div_cancel₀ T hN_pos.ne'
  let s : Fin N → ℝ := fun k ↦ (k.val : ℝ) * Δ
  let Wk : Fin N → (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ :=
    fun k ↦ timeShiftWhiteNoise W (s k)
  have hWk : ∀ k : Fin N, IsTorusSpaceTimeWhiteNoise 1 μ (Wk k) :=
    fun k ↦ isTorusSpaceTimeWhiteNoise_timeShift hW (s k)
  let ξk : Fin N → ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ :=
    fun k ε om p ↦ ξEps ε om (p.1 + s k, p.2)
  have hξk : ∀ k : Fin N, ∀ ε ∈ Ioc (0 : ℝ) 1,
      IsSmoothMollifiedWhiteNoiseFor 1 μ (Wk k) ρ₀ ε (ξk k ε) :=
    fun k ε hε ↦ isSmoothMollifiedWhiteNoiseFor_timeShift (hξ ε hε) (s k)
  let uk : Fin N → Ω → C(Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1), ℝ) :=
    fun k ↦ mildTorusSheSol (hWk k) hΔ_pos h1c
  let B_slab : Set Ω := ⋃ k : Fin N, {om : Ω | ∃ z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1),
    (1 / 2 : ℝ) ≤ |uk k om z - 1|}
  have hB_le : μ B_slab ≤ ENNReal.ofReal η := by
    have hcalc_r : (N : ℝ) * (K / (1 / 2 : ℝ) ^ (16 : ℕ) * Δ ^ (2 : ℕ)) ≤ η := by
      have hgt : K * (2 : ℝ) ^ (16 : ℕ) * T ^ (2 : ℕ) / η < (N : ℝ) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN_gt
      have hmul : K * (2 : ℝ) ^ (16 : ℕ) * T ^ (2 : ℕ) < (N : ℝ) * η :=
        (div_lt_iff₀ hη).mp hgt
      have heq : (N : ℝ) * (K / (1 / 2 : ℝ) ^ (16 : ℕ) * Δ ^ (2 : ℕ)) =
          K * (2 : ℝ) ^ (16 : ℕ) * T ^ (2 : ℕ) / (N : ℝ) := by
        dsimp only [Δ]
        field_simp [hN_pos.ne']
      rw [heq, div_le_iff₀ hN_pos]
      linarith
    have hsum : μ B_slab ≤ ∑ k : Fin N, ENNReal.ofReal (K / (1 / 2 : ℝ) ^ (16 : ℕ) * Δ ^ (2 : ℕ)) :=
      (measure_iUnion_fintype_le μ _).trans
        (Finset.sum_le_sum fun k _ ↦ hK (hWk k) hΔ_pos hΔ_le1 hΔ_leT (by norm_num))
    refine hsum.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    exact ENNReal.ofReal_le_ofReal hcalc_r
  let A : Fin (N + 1) → ℕ → ℝ → Set Ω := fun i j ε ↦
    if hi : i.val < N then
      {om : Ω | ∃ z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1),
        1 / ((j : ℝ) + 1) ≤ |classicalHeatSol (ξk ⟨i.val, hi⟩ ε om)
          (kpzCounterterm (kpzC0 ρ₀) (kpzC1 ρ₀) ε) (fun _ ↦ 1) (z.1.1, z.2) -
          uk ⟨i.val, hi⟩ om z|}
    else
      {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        1 / ((j : ℝ) + 1) ≤ |classicalHeatSol (ξEps ε om)
          (kpzCounterterm (kpzC0 ρ₀) (kpzC1 ρ₀) ε) (fun _ ↦ 1) (z.1.1, z.2) -
          mildTorusSheSol hW hT h1c om z|}
  have hA_tend : ∀ (i : Fin (N + 1)) (j : ℕ),
      Tendsto (fun ε : ℝ ↦ μ (A i j ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun i j ↦ by
    dsimp only [A]
    split_ifs with hi
    · exact tendsto_measure_exists_classicalHeatSol_sub_mildTorusSheSol_ge_of_contDiff
        (hWk ⟨i.val, hi⟩) hρ₀ hΔ_pos (w₀ := fun _ ↦ (1 : ℝ)) h1cd (ξk ⟨i.val, hi⟩)
        (hξk ⟨i.val, hi⟩) (by positivity)
    · exact tendsto_measure_exists_classicalHeatSol_sub_mildTorusSheSol_ge_of_contDiff
        hW hρ₀ hT (w₀ := fun _ ↦ (1 : ℝ)) h1cd ξEps hξ (by positivity)
  obtain ⟨εSeq, hε_mem, hconv⟩ := exists_subseq_ae_of_tendsto_nhds_zero A hA_tend
  have hsm_all : ∀ᵐ om ∂μ, ∀ j : ℕ,
      ContDiff ℝ ∞ fun w : ℝ × (Fin 1 → ℝ) ↦ ξEps (εSeq j) om (w.1, torusQuotient 1 w.2) :=
    ae_all_iff.mpr fun j ↦ (hξ (εSeq j) (hε_mem j)).1
  let E_null : Set Ω := {om : Ω |
    ¬ ((∀ i : Fin (N + 1), ∀ᶠ j in atTop, om ∉ A i j (εSeq j)) ∧
       (∀ j : ℕ, ContDiff ℝ ∞ fun w : ℝ × (Fin 1 → ℝ) ↦
         ξEps (εSeq j) om (w.1, torusQuotient 1 w.2)))}
  have hE_zero : μ E_null = 0 := ae_iff.mp (hconv.and hsm_all)
  have hsub : S_zero ⊆ B_slab ∪ E_null := by
    intro om hom
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨hnotB, hnotE⟩ := hnot
    have ⟨hconv_om, hsm_om⟩ : (∀ i : Fin (N + 1), ∀ᶠ j in atTop, om ∉ A i j (εSeq j)) ∧
        (∀ j : ℕ, ContDiff ℝ ∞ fun w : ℝ × (Fin 1 → ℝ) ↦
          ξEps (εSeq j) om (w.1, torusQuotient 1 w.2)) := by
      simpa only [E_null, mem_ofPred_eq, not_not] using hnotE
    have hu_gt : ∀ (k : Fin N) (z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1)),
        (1 / 2 : ℝ) < uk k om z := fun k z ↦ by
      have hlt : |uk k om z - 1| < 1 / 2 := lt_of_not_ge fun hge ↦
        hnotB (mem_iUnion.mpr ⟨k, ⟨z, hge⟩⟩)
      linarith [(abs_lt.mp hlt).1]
    have hev_all : ∀ᶠ j in atTop, ∀ i : Fin (N + 1), om ∉ A i j (εSeq j) :=
      eventually_all.mpr hconv_om
    obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp hev_all
    obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (max 4 (2 / ((1 / 4 : ℝ) ^ N)))
    let j : ℕ := max J₁ J₂
    have hj1 : J₁ ≤ j := le_max_left _ _
    have hj2 : (max 4 (2 / ((1 / 4 : ℝ) ^ N))) < (j : ℝ) :=
      hJ₂.trans_le (by exact_mod_cast le_max_right J₁ J₂)
    have hj_inv_lt4 : 1 / ((j : ℝ) + 1) < 1 / 4 := by
      have h4 : (4 : ℝ) < (j : ℝ) := (le_max_left _ _).trans_lt hj2
      rw [one_div_lt_one_div (by positivity) (by norm_num)]
      linarith
    have hj_inv_ltN : 1 / ((j : ℝ) + 1) < (1 / 4 : ℝ) ^ N / 2 := by
      have hq : 2 / ((1 / 4 : ℝ) ^ N) < (j : ℝ) := (le_max_right _ _).trans_lt hj2
      have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ N := by positivity
      have hmul : 2 < (j : ℝ) * (1 / 4 : ℝ) ^ N := (div_lt_iff₀ hpow_pos).mp hq
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    let c_j : ℝ := kpzCounterterm (kpzC0 ρ₀) (kpzC1 ρ₀) (εSeq j)
    let W_j : ℝ × UnitAddTorus (Fin 1) → ℝ := classicalHeatSol (ξEps (εSeq j) om) c_j (fun _ ↦ 1)
    have hW_j_sol : IsClassicalLinearHeatSolution T c_j (ξEps (εSeq j) om) (fun _ ↦ 1) W_j :=
      isClassicalLinearHeatSolution_classicalHeatSol (hsm_om j) c_j h1cd T
    have hξk_gt : ∀ (k : Fin N) (z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1)),
        (1 / 4 : ℝ) ≤ classicalHeatSol (ξk k (εSeq j) om) c_j (fun _ ↦ 1) (z.1.1, z.2) := by
      intro k z
      have hnotA := hJ₁ j hj1 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
      have hlt : |classicalHeatSol (ξk k (εSeq j) om) c_j (fun _ ↦ 1) (z.1.1, z.2) -
          uk k om z| < 1 / ((j : ℝ) + 1) := by
        refine lt_of_not_ge fun hge ↦ hnotA ?_
        dsimp only [A]
        simp only [k.isLt, ↓reduceDIte]
        exact ⟨z, hge⟩
      linarith [hu_gt k z, (abs_lt.mp hlt).1]
    have hslab_step : ∀ (k : Fin N), (∀ x, (1 / 4 : ℝ) ^ k.val ≤ W_j (s k, x)) →
        ∀ u ∈ Icc (0 : ℝ) Δ, ∀ x : UnitAddTorus (Fin 1),
          (1 / 4 : ℝ) ^ (k.val + 1) ≤ W_j (u + s k, x) := by
      intro k hbase u hu x
      have hsk_nn : 0 ≤ s k := mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le
      have hsk_leT : s k + Δ ≤ T := by
        have hk1 : ((k.val : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast k.isLt
        have : s k + Δ = ((k.val : ℝ) + 1) * Δ := by dsimp only [s]; ring
        rw [this, ← hNΔ]
        exact mul_le_mul_of_nonneg_right hk1 hΔ_pos.le
      have hξ_shift_cd : ContDiff ℝ ∞ fun w : ℝ × (Fin 1 → ℝ) ↦
          ξk k (εSeq j) om (w.1, torusQuotient 1 w.2) :=
        (hsm_om j).comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
      have hξ_shift_c : Continuous (ξk k (εSeq j) om) :=
        (IsOpenQuotientMap.id.prodMap
          (isOpenQuotientMap_torusQuotient 1)).isQuotientMap.continuous_iff.mpr
          hξ_shift_cd.continuous
      have hv1_sol := isClassicalLinearHeatSolution_classicalHeatSol hξ_shift_cd c_j
        (w₀ := fun _ ↦ (1 / 4 : ℝ) ^ k.val) contDiff_const Δ
      have hv2_sol := isClassicalLinearHeatSolution_timeShift hW_j_sol hsk_nn hsk_leT
      have hmono := isClassicalLinearHeatSolution_mono hΔ_pos.le hξ_shift_c.continuousOn
        hv1_sol hv2_sol hbase u hu x
      have hmul_eq : classicalHeatSol (ξk k (εSeq j) om) c_j
            (fun _ ↦ (1 / 4 : ℝ) ^ k.val) (u, x) =
          (1 / 4 : ℝ) ^ k.val *
            classicalHeatSol (ξk k (εSeq j) om) c_j (fun _ ↦ 1) (u, x) := by
        simpa only [mul_one] using
          classicalHeatSol_const_mul hξ_shift_cd c_j ((1 / 4 : ℝ) ^ k.val)
            (w₀ := fun _ ↦ (1 : ℝ)) h1cd hu.1 x
      rw [hmul_eq] at hmono
      have h14 := hξk_gt k (⟨u, hu⟩, x)
      calc (1 / 4 : ℝ) ^ (k.val + 1)
          = (1 / 4 : ℝ) ^ k.val * (1 / 4 : ℝ) := pow_succ _ _
        _ ≤ (1 / 4 : ℝ) ^ k.val *
              classicalHeatSol (ξk k (εSeq j) om) c_j (fun _ ↦ 1) (u, x) :=
            mul_le_mul_of_nonneg_left h14 (by positivity)
        _ ≤ W_j (u + s k, x) := hmono
    have hind : ∀ (k : ℕ), k ≤ N → ∀ x : UnitAddTorus (Fin 1),
        (1 / 4 : ℝ) ^ k ≤ W_j ((k : ℝ) * Δ, x) := by
      intro k
      induction k with
      | zero =>
        intro _ x
        simp only [Nat.cast_zero, zero_mul, pow_zero]
        exact (hW_j_sol.2.2.1 x).ge
      | succ m ih =>
        intro hm x
        have hm_lt : m < N := Nat.lt_of_succ_le hm
        have hstep := hslab_step ⟨m, hm_lt⟩ (ih (Nat.le_of_lt hm_lt)) Δ ⟨hΔ_pos.le, le_rfl⟩ x
        have htime : Δ + s ⟨m, hm_lt⟩ = ((m + 1 : ℕ) : ℝ) * Δ := by
          dsimp only [s]; push_cast; ring
        rwa [htime] at hstep
    obtain ⟨z, hz_le⟩ := hom
    have hW_j_ge : (1 / 4 : ℝ) ^ N ≤ W_j (z.1.1, z.2) := by
      rcases eq_or_lt_of_le z.1.2.2 with hT_eq | ht_lt
      · have heq : z.1.1 = (N : ℝ) * Δ := hT_eq.trans hNΔ.symm
        rw [heq]
        exact hind N le_rfl z.2
      · let m : ℕ := Nat.floor (z.1.1 / Δ)
        have hm_lt : m < N := by
          rw [Nat.floor_lt (div_nonneg z.1.2.1 hΔ_pos.le)]
          rw [div_lt_iff₀ hΔ_pos, hNΔ]
          exact ht_lt
        let k : Fin N := ⟨m, hm_lt⟩
        let u : ℝ := z.1.1 - s k
        have hu_mem : u ∈ Icc (0 : ℝ) Δ := by
          constructor
          · have hfl : (m : ℝ) ≤ z.1.1 / Δ := Nat.floor_le (div_nonneg z.1.2.1 hΔ_pos.le)
            have : (m : ℝ) * Δ ≤ z.1.1 := (le_div_iff₀ hΔ_pos).mp hfl
            dsimp only [u, s, k]; linarith
          · have hfl : z.1.1 / Δ < (m : ℝ) + 1 := Nat.lt_floor_add_one (z.1.1 / Δ)
            have : z.1.1 < ((m : ℝ) + 1) * Δ := (div_lt_iff₀ hΔ_pos).mp hfl
            dsimp only [u, s, k]; linarith
        have hstep := hslab_step k (hind m (Nat.le_of_lt hm_lt)) u hu_mem z.2
        have hpow_le : (1 / 4 : ℝ) ^ N ≤ (1 / 4 : ℝ) ^ (m + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hm_lt
        have heq_t : u + s k = z.1.1 := sub_add_cancel z.1.1 (s k)
        exact hpow_le.trans (heq_t ▸ hstep)
    have hnotA_N := hJ₁ j hj1 ⟨N, Nat.lt_succ_self N⟩
    have hlt_N : |W_j (z.1.1, z.2) - mildTorusSheSol hW hT h1c om z| < 1 / ((j : ℝ) + 1) := by
      refine lt_of_not_ge fun hge ↦ hnotA_N ?_
      dsimp only [A]
      simp only [lt_irrefl, ↓reduceDIte]
      exact ⟨z, hge⟩
    have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ N := by positivity
    linarith [(abs_lt.mp hlt_N).2]
  exact (measure_mono hsub).trans
    ((measure_union_le _ _).trans (by rw [hE_zero, add_zero]; exact hB_le))

/-- **Almost-sure strict positivity for `mildTorusSheSol` with positive exponential initial data**:
if $h_0 \in C(\mathbb{T}^1, \mathbb{R})$, then the unique mild SHE solution $w$ starting from
$w_0 = \exp(h_0)$ is strictly positive everywhere on $[0, T] \times \mathbb{T}^1$ almost surely. -/
public theorem mildTorusSheSol_exp_pos_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {h₀ : UnitAddTorus (Fin 1) → ℝ} (hh₀ : Continuous h₀) :
    ∀ᵐ om ∂μ, ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      0 < mildTorusSheSol hW hT (Real.continuous_exp.comp hh₀) om z := by
  classical
  let w₀ : UnitAddTorus (Fin 1) → ℝ := fun x ↦ Real.exp (h₀ x)
  have hw₀ : Continuous w₀ := Real.continuous_exp.comp hh₀
  have h1c : Continuous (fun _ : UnitAddTorus (Fin 1) ↦ (1 : ℝ)) := continuous_const
  have h1cd : ContDiff ℝ ∞ fun _ : Fin 1 → ℝ ↦ (1 : ℝ) := contDiff_const
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hh₀.continuousOn
  let M : ℝ := max 0 M₀
  let m : ℝ := Real.exp (-M)
  have hm_pos : 0 < m := Real.exp_pos (-M)
  have hge_m : ∀ x : UnitAddTorus (Fin 1), m ≤ w₀ x := fun x ↦ by
    apply Real.exp_le_exp.mpr
    have habs : |h₀ x| ≤ M := (Real.norm_eq_abs _ ▸ hM₀ x (mem_univ x)).trans (le_max_right 0 M₀)
    linarith [(abs_le.mp habs).1]
  obtain ⟨ρ₀, hρ₀⟩ := exists_isSpatiallyEvenMollifier 1
  let ξEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ := fun ε ↦
    if h : ε ∈ Ioc (0 : ℝ) 1 then
      (exists_isSmoothMollifiedWhiteNoiseFor hW hρ₀.1 h.1).choose
    else 0
  have hξ : ∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ₀ ε (ξEps ε) :=
    fun ε hε ↦ by
      dsimp only [ξEps]
      split_ifs
      exact (exists_isSmoothMollifiedWhiteNoiseFor hW hρ₀.1 hε.1).choose_spec
  let w₀Eps : ℝ → UnitAddTorus (Fin 1) → ℝ := fun ε ↦ torusHeatFlow1D w₀ ε
  have hw₀_int : Integrable w₀ volume :=
    hw₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw₀_cd : ∀ ε ∈ Ioc (0 : ℝ) 1,
      ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀Eps ε (torusQuotient 1 y) :=
    fun ε hε ↦ torusHeatFlow1D_contDiff_space hw₀_int hε.1
  have hw₀_unif : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ x : UnitAddTorus (Fin 1), |w₀Eps ε x - w₀ x| < δ :=
    fun _ hδ ↦ torusHeatFlow1D_tendsto_uniform hw₀ hδ
  have hw₀Eps_ge : ∀ ε x, m ≤ w₀Eps ε x := fun ε x ↦ by
    have hmono := torusHeatFlow1D_mono (integrable_const m) hw₀_int hge_m ε x
    rwa [torusHeatFlow1D_const] at hmono
  let A : Fin 2 → ℕ → ℝ → Set Ω := fun i j ε ↦
    if i = 0 then
      {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        1 / ((j : ℝ) + 1) ≤ |classicalHeatSol (ξEps ε om)
          (kpzCounterterm (kpzC0 ρ₀) (kpzC1 ρ₀) ε) (fun _ ↦ 1) (z.1.1, z.2) -
          mildTorusSheSol hW hT h1c om z|}
    else
      {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        1 / ((j : ℝ) + 1) ≤ |classicalHeatSol (ξEps ε om)
          (kpzCounterterm (kpzC0 ρ₀) (kpzC1 ρ₀) ε) (w₀Eps ε) (z.1.1, z.2) -
          mildTorusSheSol hW hT hw₀ om z|}
  have hA_tend : ∀ (i : Fin 2) (j : ℕ),
      Tendsto (fun ε : ℝ ↦ μ (A i j ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun i j ↦ by
    dsimp only [A]
    split_ifs
    · exact tendsto_measure_exists_classicalHeatSol_sub_mildTorusSheSol_ge_of_contDiff
        hW hρ₀ hT (w₀ := fun _ ↦ (1 : ℝ)) h1cd ξEps hξ (by positivity)
    · exact tendsto_measure_exists_classicalHeatSol_sub_mildTorusSheSol_ge
        hW hρ₀ hT hw₀ w₀Eps hw₀_cd hw₀_unif ξEps hξ (by positivity)
  obtain ⟨εSeq, hε_mem, hconv⟩ := exists_subseq_ae_of_tendsto_nhds_zero A hA_tend
  have hsm_all : ∀ᵐ om ∂μ, ∀ j : ℕ,
      ContDiff ℝ ∞ fun w : ℝ × (Fin 1 → ℝ) ↦ ξEps (εSeq j) om (w.1, torusQuotient 1 w.2) :=
    ae_all_iff.mpr fun j ↦ (hξ (εSeq j) (hε_mem j)).1
  filter_upwards [mildTorusSheSol_one_pos_ae hW hT, hconv, hsm_all] with om hpos1 hconv_om hsm_om z
  have h1_pos : 0 < mildTorusSheSol hW hT h1c om z := hpos1 z
  have hcomp_le : m * mildTorusSheSol hW hT h1c om z ≤ mildTorusSheSol hW hT hw₀ om z := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (eventually_all.mpr hconv_om)
    obtain ⟨J₂, hJ₂⟩ := exists_nat_gt ((m + 1) / δ)
    let j : ℕ := max J₁ J₂
    have hj_inv : 1 / ((j : ℝ) + 1) * (m + 1) < δ := by
      have hj_gt : (m + 1) / δ < (j : ℝ) := hJ₂.trans_le (by exact_mod_cast le_max_right J₁ J₂)
      have hmul : m + 1 < (j : ℝ) * δ := (div_lt_iff₀ hδ).mp hj_gt
      have h1 : (m + 1) / ((j : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      simpa only [one_div_mul_eq_div] using h1
    let c_j : ℝ := kpzCounterterm (kpzC0 ρ₀) (kpzC1 ρ₀) (εSeq j)
    have hlt0 : |classicalHeatSol (ξEps (εSeq j) om) c_j (fun _ ↦ 1) (z.1.1, z.2) -
        mildTorusSheSol hW hT h1c om z| < 1 / ((j : ℝ) + 1) := by
      refine lt_of_not_ge fun hge ↦ hJ₁ j (le_max_left _ _) 0 ?_
      dsimp only [A]; simp only [↓reduceIte]; exact ⟨z, hge⟩
    have hlt1 : |classicalHeatSol (ξEps (εSeq j) om) c_j (w₀Eps (εSeq j)) (z.1.1, z.2) -
        mildTorusSheSol hW hT hw₀ om z| < 1 / ((j : ℝ) + 1) := by
      refine lt_of_not_ge fun hge ↦ hJ₁ j (le_max_left _ _) 1 ?_
      dsimp only [A]; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]; exact ⟨z, hge⟩
    have hmono := classicalHeatSol_mono (hsm_om j) c_j (contDiff_const (c := m))
      (hw₀_cd (εSeq j) (hε_mem j)) (hw₀Eps_ge (εSeq j)) z.1.2.1 z.2
    have hmul_eq : classicalHeatSol (ξEps (εSeq j) om) c_j (fun _ ↦ m) (z.1.1, z.2) =
        m * classicalHeatSol (ξEps (εSeq j) om) c_j (fun _ ↦ 1) (z.1.1, z.2) := by
      simpa only [mul_one] using
        classicalHeatSol_const_mul (hsm_om j) c_j m (w₀ := fun _ ↦ (1 : ℝ)) h1cd z.1.2.1 z.2
    rw [hmul_eq] at hmono
    have h1 := (abs_lt.mp hlt0).1
    have h2 := (abs_lt.mp hlt1).2
    nlinarith
  exact (mul_pos hm_pos h1_pos).trans_le hcomp_le

end MuellerPositivity

section KpzLimit

private lemma measurableSet_exists_lt_of_continuous {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    (w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ))
    (hw_meas : ∀ z, Measurable fun om ↦ w om z) (c : ℝ) :
    MeasurableSet {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), w om z < c} := by
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T × UnitAddTorus (Fin 1))
  have heq : {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), w om z < c} =
      ⋃ z ∈ D, {om : Ω | w om z < c} := by
    ext om
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨z, hz⟩
      have hopen : IsOpen ((w om) ⁻¹' Iio c) := isOpen_Iio.preimage (w om).continuous
      obtain ⟨d, hd_pre, hd_D⟩ := hD_dense.inter_open_nonempty _ hopen ⟨z, hz⟩
      exact ⟨d, hd_D, hd_pre⟩
    · rintro ⟨d, _, hd⟩
      exact ⟨d, hd⟩
  rw [heq]
  exact MeasurableSet.biUnion hD_count fun z _ ↦ measurableSet_lt (hw_meas z) measurable_const

private lemma exists_pos_measure_lt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 < T)
    (w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ))
    (hw_meas : ∀ z, Measurable fun om ↦ w om z)
    (hpos : ∀ᵐ om ∂μ, ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), 0 < w om z)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ μ {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), w om z < c} ≤
      ENNReal.ofReal η := by
  let s : ℕ → Set Ω := fun n ↦
    {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), w om z < 1 / ((n : ℝ) + 1)}
  have hs_anti : Antitone s := by
    intro m n hmn om ⟨z, hz⟩
    refine ⟨z, hz.trans_le ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hs_meas : ∀ n, NullMeasurableSet (s n) μ := fun n ↦
    (measurableSet_exists_lt_of_continuous w hw_meas _).nullMeasurableSet
  have hs_fin : ∃ n, μ (s n) ≠ ⊤ := ⟨0, measure_ne_top μ _⟩
  have hinter_sub : (⋂ n : ℕ, s n) ⊆
      {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), w om z ≤ 0} := by
    intro om hom
    by_contra hnot
    simp only [mem_ofPred_eq, not_exists, not_le] at hnot
    have hne : (univ : Set (Icc (0 : ℝ) T × UnitAddTorus (Fin 1))).Nonempty :=
      ⟨(⟨0, left_mem_Icc.mpr hT.le⟩, 0), mem_univ _⟩
    obtain ⟨z₀, _, hz₀_min⟩ := isCompact_univ.exists_isMinOn hne (w om).continuous.continuousOn
    have hm_pos : 0 < w om z₀ := hnot z₀
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm_pos
    obtain ⟨z, hz⟩ := mem_iInter.mp hom n
    have hle : w om z₀ ≤ w om z := hz₀_min (mem_univ z)
    linarith
  have hinter_zero : μ (⋂ n : ℕ, s n) = 0 := by
    refine measure_mono_null hinter_sub ?_
    rw [ae_iff] at hpos
    refine measure_mono_null (fun om hom ↦ ?_) hpos
    simpa only [mem_ofPred_eq, not_forall, not_lt] using hom
  have hinf_eq : ⨅ n : ℕ, μ (s n) = 0 := by
    rw [← hs_anti.measure_iInter hs_meas hs_fin, hinter_zero]
  have hlt : ⨅ n : ℕ, μ (s n) < ENNReal.ofReal η := by
    rw [hinf_eq]; exact ENNReal.ofReal_pos.mpr hη
  obtain ⟨n, hn⟩ := iInf_lt_iff.mp hlt
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn.le⟩

/-- **Raw-predicate Cole–Hopf KPZ convergence theorem on $\mathbb{T}^1$**: establishes all
components of `IsKpzRenormalizedLimit` for `kpzC0 ρ` and `kpzC1 ρ` relative to the unique mild
multiplicative SHE solution `mildTorusSheSol` with initial datum $\exp(h_0)$. -/
public theorem kpz_coleHopf_limit_raw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {h₀ : UnitAddTorus (Fin 1) → ℝ} (hh₀ : Continuous h₀)
    {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ)
    (h_lim : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ)
    (h_lim_eq : ∀ om, ∀ t (ht : t ∈ Icc (0 : ℝ) T), ∀ x : UnitAddTorus (Fin 1),
      h_lim om (t, x) = Real.log (mildTorusSheSol hW hT (Real.continuous_exp.comp hh₀) om
        (⟨t, ht⟩, x))) :
    (∃ h₀Eps : ℝ → UnitAddTorus (Fin 1) → ℝ,
      (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ h₀Eps ε (torusQuotient 1 y)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : UnitAddTorus (Fin 1),
        |h₀Eps ε x - h₀ x| < δ) ∧
    (∀ ε ∈ Ioc (0 : ℝ) 1, ∃ ξEps : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ,
      IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε ξEps) ∧
    ∀ (h₀Eps : ℝ → UnitAddTorus (Fin 1) → ℝ) (ξEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ),
      ((∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ h₀Eps ε (torusQuotient 1 y)) ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : UnitAddTorus (Fin 1),
          |h₀Eps ε x - h₀ x| < δ) →
      (∀ ε ∈ Ioc (0 : ℝ) 1, IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε (ξEps ε)) →
      (∃ hEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ,
        Tendsto (fun ε : ℝ ↦ μ {om : Ω | ¬ IsClassicalKpzSolution T
          (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) (ξEps ε om) (h₀Eps ε) (hEps ε om)})
          (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
      ∀ hEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ,
        Tendsto (fun ε : ℝ ↦ μ {om : Ω | ¬ IsClassicalKpzSolution T
          (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) (ξEps ε om) (h₀Eps ε) (hEps ε om)})
          (𝓝[>] (0 : ℝ)) (𝓝 0) →
        ∀ δ : ℝ, 0 < δ →
          Tendsto (fun ε : ℝ ↦ μ {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
            δ ≤ |hEps ε om (t, x) - h_lim om (t, x)|}) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  let w₀ : UnitAddTorus (Fin 1) → ℝ := fun x ↦ Real.exp (h₀ x)
  have hw₀ : Continuous w₀ := Real.continuous_exp.comp hh₀
  let w := mildTorusSheSol hW hT hw₀
  refine ⟨⟨fun ε ↦ torusHeatFlow1D h₀ ε,
      fun ε hε ↦ torusHeatFlow1D_contDiff_space
        (hh₀.integrable_of_hasCompactSupport (.of_compactSpace _)) hε.1,
      fun _ hδ ↦ torusHeatFlow1D_tendsto_uniform hh₀ hδ⟩,
    fun ε hε ↦ exists_isSmoothMollifiedWhiteNoiseFor hW hρ.1 hε.1,
    fun h₀Eps ξEps ⟨hh₀_cd, hh₀_unif⟩ hξ ↦ ?_⟩
  constructor
  · let hEps : ℝ → Ω → ℝ × UnitAddTorus (Fin 1) → ℝ := fun ε om z ↦
      Real.log (classicalHeatSol (ξEps ε om) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε)
        (fun y ↦ Real.exp (h₀Eps ε y)) z)
    refine ⟨hEps, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    symm
    refine ae_iff.mp ?_
    filter_upwards [(hξ ε hε).1] with om hom
    exact exists_isClassicalKpzSolution_of_contDiff hom
      (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) (hh₀_cd ε hε) hT
  · intro hEps hsol δ hδ
    let w₀Eps : ℝ → UnitAddTorus (Fin 1) → ℝ := fun ε x ↦ Real.exp (h₀Eps ε x)
    have hw₀_cd : ∀ ε ∈ Ioc (0 : ℝ) 1,
        ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀Eps ε (torusQuotient 1 y) :=
      fun ε hε ↦ Real.contDiff_exp.comp (hh₀_cd ε hε)
    have hw₀_unif : ∀ δ' : ℝ, 0 < δ' → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ x : UnitAddTorus (Fin 1), |w₀Eps ε x - w₀ x| < δ' := by
      intro δ' hδ'
      obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hh₀.continuousOn
      let M : ℝ := max 0 M₀
      have hM : ∀ x, |h₀ x| ≤ M := fun x ↦
        (Real.norm_eq_abs _ ▸ hM₀ x (mem_univ x)).trans (le_max_right 0 M₀)
      let r : ℝ := min 1 (δ' / Real.exp (M + 1))
      have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hδ' (Real.exp_pos _))
      filter_upwards [hh₀_unif r hr_pos] with ε hclose x
      have hmax : max (h₀Eps ε x) (h₀ x) ≤ M + 1 := by
        have hx : |h₀ x| ≤ M := hM x
        have hd : |h₀Eps ε x - h₀ x| < 1 := (hclose x).trans_le (min_le_left _ _)
        exact max_le (by linarith [(abs_le.mp hx).2, (abs_lt.mp hd).2])
          (by linarith [(abs_le.mp hx).2])
      calc |w₀Eps ε x - w₀ x|
          ≤ Real.exp (max (h₀Eps ε x) (h₀ x)) * |h₀Eps ε x - h₀ x| :=
            abs_exp_sub_exp_le (h₀Eps ε x) (h₀ x)
        _ ≤ Real.exp (M + 1) * |h₀Eps ε x - h₀ x| :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmax) (abs_nonneg _)
        _ < Real.exp (M + 1) * r :=
            mul_lt_mul_of_pos_left (hclose x) (Real.exp_pos _)
        _ ≤ Real.exp (M + 1) * (δ' / Real.exp (M + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
        _ = δ' := mul_div_cancel₀ δ' (Real.exp_pos _).ne'
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    let η₀ : ℝ := if η = ⊤ then 1 else η.toReal / 4
    have hη₀_pos : 0 < η₀ := by
      dsimp only [η₀]
      split_ifs with htop
      · exact zero_lt_one
      · exact div_pos (ENNReal.toReal_pos hη.ne' htop) (by norm_num)
    have h3η₀_le : ENNReal.ofReal (3 * η₀) ≤ η := by
      dsimp only [η₀]
      split_ifs with htop
      · rw [htop]; exact le_top
      · have hle : 3 * (η.toReal / 4) ≤ η.toReal := by
          linarith [ENNReal.toReal_nonneg (a := η)]
        exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_toReal_le
    obtain ⟨c, hc_pos, hc_bd⟩ := exists_pos_measure_lt_le hT w
      (measurable_mildTorusSheSol hW hT hw₀) (mildTorusSheSol_exp_pos_ae hW hT hh₀) hη₀_pos
    let γ : ℝ := min (c / 2) (c * δ / 4)
    have hγ_pos : 0 < γ := lt_min (half_pos hc_pos) (by positivity)
    have hshe_tend := tendsto_measure_exists_classicalHeatSol_sub_mildTorusSheSol_ge
      hW hρ hT hw₀ w₀Eps hw₀_cd hw₀_unif ξEps hξ hγ_pos
    have hev_she := (ENNReal.tendsto_nhds_zero.mp hshe_tend)
      (ENNReal.ofReal η₀) (ENNReal.ofReal_pos.mpr hη₀_pos)
    have hev_sol := (ENNReal.tendsto_nhds_zero.mp hsol)
      (ENNReal.ofReal η₀) (ENNReal.ofReal_pos.mpr hη₀_pos)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hev_she, hev_sol] with ε hε hmshe hmsol
    let c_ε : ℝ := kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε
    let A_bad : Set Ω := {om : Ω | ∃ t ∈ Icc (0 : ℝ) T, ∃ x : UnitAddTorus (Fin 1),
      δ ≤ |hEps ε om (t, x) - h_lim om (t, x)|}
    let B₁ : Set Ω := {om : Ω | ¬ IsClassicalKpzSolution T c_ε (ξEps ε om) (h₀Eps ε) (hEps ε om)}
    let B₂ : Set Ω := {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      γ ≤ |classicalHeatSol (ξEps ε om) c_ε (w₀Eps ε) (z.1.1, z.2) - w om z|}
    let B₃ : Set Ω := {om : Ω | ∃ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), w om z < c}
    let N_null : Set Ω := {om : Ω | ¬ ContDiff ℝ ∞ fun p : ℝ × (Fin 1 → ℝ) ↦
      ξEps ε om (p.1, torusQuotient 1 p.2)}
    have hN_zero : μ N_null = 0 := ae_iff.mp (hξ ε hε).1
    have hsub : A_bad ⊆ B₁ ∪ B₂ ∪ B₃ ∪ N_null := by
      intro om hom
      by_cases hsm : ContDiff ℝ ∞ fun p : ℝ × (Fin 1 → ℝ) ↦
          ξEps ε om (p.1, torusQuotient 1 p.2)
      · by_contra hnot
        simp only [mem_union, not_or] at hnot
        obtain ⟨⟨⟨hnot1, hnot2⟩, hnot3⟩, _⟩ := hnot
        have hkpz : IsClassicalKpzSolution T c_ε (ξEps ε om) (h₀Eps ε) (hEps ε om) := by
          simpa only [B₁, mem_ofPred_eq, not_not] using hnot1
        have hξ_c : Continuous (ξEps ε om) :=
          (IsOpenQuotientMap.id.prodMap
            (isOpenQuotientMap_torusQuotient 1)).isQuotientMap.continuous_iff.mpr hsm.continuous
        have hkpz_can := exists_isClassicalKpzSolution_of_contDiff hsm c_ε (hh₀_cd ε hε) hT
        obtain ⟨t, ht, x, hge⟩ := hom
        let z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1) := (⟨t, ht⟩, x)
        have heq_h : hEps ε om (t, x) =
            Real.log (classicalHeatSol (ξEps ε om) c_ε (w₀Eps ε) (t, x)) :=
          isClassicalKpzSolution_unique hT.le hξ_c.continuousOn hkpz hkpz_can t ht x
        have hw_ge : c ≤ w om z := not_lt.mp fun hlt ↦ hnot3 ⟨z, hlt⟩
        have hdiff_lt : |classicalHeatSol (ξEps ε om) c_ε (w₀Eps ε) (t, x) - w om z| < γ :=
          lt_of_not_ge fun hge_γ ↦ hnot2 ⟨z, hge_γ⟩
        have hsol_ge : c / 2 ≤ classicalHeatSol (ξEps ε om) c_ε (w₀Eps ε) (t, x) := by
          have h1 : |classicalHeatSol (ξEps ε om) c_ε (w₀Eps ε) (t, x) - w om z| < c / 2 :=
            hdiff_lt.trans_le (min_le_left _ _)
          linarith [(abs_lt.mp h1).1]
        have hlog_lt : |hEps ε om (t, x) - h_lim om (t, x)| < δ := by
          rw [heq_h, h_lim_eq om t ht x]
          have hbd := abs_log_sub_log_le (half_pos hc_pos) hsol_ge (by linarith : c / 2 ≤ w om z)
          have hγ2 : |classicalHeatSol (ξEps ε om) c_ε (w₀Eps ε) (t, x) - w om z| < c * δ / 4 :=
            hdiff_lt.trans_le (min_le_right _ _)
          have hdiv : |classicalHeatSol (ξEps ε om) c_ε (w₀Eps ε) (t, x) - w om z| / (c / 2) <
              δ / 2 := by
            rw [div_lt_iff₀ (half_pos hc_pos)]; linarith
          linarith
        linarith
      · exact Or.inr hsm
    have hle_sum : μ A_bad ≤ μ B₁ + μ B₂ + μ B₃ + μ N_null := by
      calc μ A_bad ≤ μ (B₁ ∪ B₂ ∪ B₃ ∪ N_null) := measure_mono hsub
        _ ≤ μ (B₁ ∪ B₂ ∪ B₃) + μ N_null := measure_union_le _ _
        _ ≤ μ (B₁ ∪ B₂) + μ B₃ + μ N_null := add_le_add (measure_union_le _ _) le_rfl
        _ ≤ μ B₁ + μ B₂ + μ B₃ + μ N_null :=
            add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
    calc μ A_bad
        ≤ μ B₁ + μ B₂ + μ B₃ + μ N_null := hle_sum
      _ ≤ ENNReal.ofReal η₀ + ENNReal.ofReal η₀ + ENNReal.ofReal η₀ + 0 := by
          rw [hN_zero]
          exact add_le_add (add_le_add (add_le_add hmsol hmshe) hc_bd) le_rfl
      _ = ENNReal.ofReal (3 * η₀) := by
          rw [add_zero, ← ENNReal.ofReal_add hη₀_pos.le hη₀_pos.le,
            ← ENNReal.ofReal_add (by positivity) hη₀_pos.le]
          congr 1; ring
      _ ≤ η := h3η₀_le

end KpzLimit

end ProbabilityTheory.KpzColeHopf
