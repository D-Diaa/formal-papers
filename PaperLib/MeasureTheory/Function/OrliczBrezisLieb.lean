module

public import PaperLib.MeasureTheory.Function.NFunction

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Brezis–Lieb Missing-Term Theorem and Riesz–Scheffé Convergence in Orlicz Spaces

Pointwise almost-everywhere convergence `f i → g` of a modular-bounded family does not in general
imply convergence in the Orlicz modular `∫ Φ ‖f i - g‖ ∂μ → 0` or in the Luxemburg norm
`luxemburgNorm Φ (f i - g) μ → 0`, because mass may escape to infinity or concentrate. Under the
global doubling condition `SatisfiesDelta2 (toYoungFunction Φ)`, Brézis and Lieb (1983, Lemma 3)
proved that the missing modular energy is asymptotically captured by the difference `f i - g`:
`∫ Φ ‖f i‖ ∂μ - ∫ Φ ‖f i - g‖ ∂μ → ∫ Φ ‖g‖ ∂μ`.

This module develops:
1. **Uniform quantitative Orlicz remainder inequality** (`exists_orlicz_remainder_bound`): for any
   real $N$-function `Φ` satisfying `Δ₂` and every `ε > 0`, there exists `C ≥ 0` such that
   `|Φ ‖a + b‖ - Φ ‖a‖| ≤ ε * Φ ‖a‖ + C * Φ ‖b‖` uniformly in `a, b`.
2. **Orlicz Brezis–Lieb missing-term theorem** (`tendsto_integral_abs_orlicz_sub`,
   `tendsto_integral_orlicz_sub`): for a countably generated filter `l`, a.e. convergence `f i → g`,
   `∫ Φ ‖g‖ ∂μ < ∞`, and `∫ Φ ‖f i‖ ∂μ` eventually bounded, `Φ ‖f i - g‖` is eventually
   integrable and the missing-term remainder converges to `0` in `L¹(μ)`.
3. **Orlicz Riesz–Scheffé norm convergence** (`tendsto_integral_orlicz_sub_of_tendsto_integral`,
   `tendsto_luxemburgNorm_of_tendsto_integral`, `tendsto_luxemburgNorm_sub_of_tendsto_integral`):
   modular convergence `∫ Φ ‖f i‖ ∂μ → ∫ Φ ‖g‖ ∂μ` combined with `μ`-a.e. convergence upgrades to
   `∫ Φ ‖f i - g‖ ∂μ → 0` and `luxemburgNorm Φ (f i - g) μ → 0`.

## Main declarations
* `MeasureTheory.exists_orlicz_remainder_bound`
* `MeasureTheory.eventually_integrable_orlicz_sub`
* `MeasureTheory.tendsto_integral_abs_orlicz_sub`
* `MeasureTheory.tendsto_integral_orlicz_sub`
* `MeasureTheory.tendsto_integral_orlicz_sub_of_tendsto_integral`
* `MeasureTheory.tendsto_luxemburgNorm_of_tendsto_integral`
* `MeasureTheory.tendsto_luxemburgNorm_sub_of_tendsto_integral`
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section OrliczRemainder

private lemma nFunction_doubling_pow {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {K : ℝ}
    (hK : ∀ t : ℝ, Φ (2 * t) ≤ K * Φ t) (m : ℕ) (t : ℝ) :
    Φ (2 ^ m * t) ≤ K ^ m * Φ t := by
  have hK_nn : 0 ≤ K := by
    have h1 := hK 1
    have hpos : 0 < Φ 1 := hΦ.pos_of_ne_zero one_ne_zero
    have h2 : 0 ≤ Φ (2 * 1) := hΦ.nonneg _
    nlinarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (hK (2 ^ m * t)).trans (mul_le_mul_of_nonneg_left ih hK_nn)

private lemma nFunction_div_le_pow {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {K : ℝ}
    (hK : ∀ t : ℝ, Φ (2 * t) ≤ K * Φ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ t : ℝ, Φ (t / δ) ≤ K ^ m * Φ t := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / δ) one_lt_two
  refine ⟨m, fun t ↦ ?_⟩
  rw [← hΦ.abs (t / δ), abs_div, abs_of_pos hδ, ← hΦ.abs t]
  have hle : |t| / δ ≤ 2 ^ m * |t| := by
    rw [div_eq_mul_one_div, mul_comm |t| (1 / δ)]
    exact mul_le_mul_of_nonneg_right hm.le (abs_nonneg t)
  have hmono := hΦ.strictMonoOn_Ici.monotoneOn (div_nonneg (abs_nonneg t) hδ.le)
    (mul_nonneg (by positivity) (abs_nonneg t)) hle
  exact hmono.trans (nFunction_doubling_pow hΦ hK m |t|)

private lemma nFunction_add_sub_le_of_nonneg {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {K : ℝ}
    (hK_ge : 1 ≤ K) (hK : ∀ t : ℝ, Φ (2 * t) ≤ K * Φ t) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (u v : ℝ) :
    Φ (u + v) - Φ u ≤ 2 * δ * K * Φ u + δ * Φ (v / δ) := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hc1 := hΦ.convexOn.2 (mem_univ (u / (1 - δ))) (mem_univ (v / δ))
    h1δ_pos.le hδ0.le (by ring)
  simp only [smul_eq_mul] at hc1
  have huv : (1 - δ) * (u / (1 - δ)) + δ * (v / δ) = u + v := by
    field_simp [h1δ_pos.ne', hδ0.ne']
  rw [huv] at hc1
  have hΦ_div_le : Φ (u / (1 - δ)) ≤ (1 + 2 * δ * K) * Φ u := by
    set θ : ℝ := δ / (1 - δ)
    have hθ0 : 0 ≤ θ := div_nonneg hδ0.le h1δ_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one h1δ_pos).2 (by linarith)
    have hθ_le : θ ≤ 2 * δ := by
      dsimp [θ]
      rw [div_le_iff₀ h1δ_pos]
      nlinarith
    have hc2 := hΦ.convexOn.2 (mem_univ u) (mem_univ (2 * u)) (sub_nonneg.2 hθ1) hθ0 (by ring)
    simp only [smul_eq_mul] at hc2
    have hcomb : (1 - θ) * u + θ * (2 * u) = u / (1 - δ) := by
      dsimp [θ]
      field_simp [h1δ_pos.ne']
      ring
    rw [hcomb] at hc2
    have hΦ2 : Φ (2 * u) ≤ K * Φ u := hK u
    have hstep : (1 - θ) * Φ u + θ * Φ (2 * u) ≤ (1 + θ * (K - 1)) * Φ u := by
      have hm := mul_le_mul_of_nonneg_left hΦ2 hθ0
      linarith
    have hcoef : 1 + θ * (K - 1) ≤ 1 + 2 * δ * K := by
      have hK1 : 0 ≤ K - 1 := sub_nonneg.2 hK_ge
      nlinarith
    exact hc2.trans (hstep.trans (mul_le_mul_of_nonneg_right hcoef (hΦ.nonneg u)))
  have hle1 : (1 - δ) * Φ (u / (1 - δ)) ≤ Φ (u / (1 - δ)) :=
    mul_le_of_le_one_left (hΦ.nonneg _) (by linarith)
  linarith

/-- **Uniform quantitative Orlicz remainder inequality** (Brézis–Lieb, Lemma 3): for every real
$N$-function `Φ` satisfying global `Δ₂` and every `ε > 0`, there exists `C ≥ 0` such that
`|Φ ‖a + b‖ - Φ ‖a‖| ≤ ε * Φ ‖a‖ + C * Φ ‖b‖` uniformly for all `a, b` in any seminormed
abelian group `F`. -/
theorem exists_orlicz_remainder_bound {F : Type*} [SeminormedAddCommGroup F] {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ a b : F, |Φ ‖a + b‖ - Φ ‖a‖| ≤ ε * Φ ‖a‖ + C * Φ ‖b‖ := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := (satisfiesDelta2_toYoungFunction_iff hΦ).1 hΔ2
  set K : ℝ := max K₀ 1
  have hK_ge : 1 ≤ K := le_max_right K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge
  have hK : ∀ t : ℝ, Φ (2 * t) ≤ K * Φ t := fun t ↦
    (hK₀ t).trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (hΦ.nonneg t))
  set δ : ℝ := min (1 / 2) (ε / (2 * K * (2 + K)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eps : 2 * δ * K * (2 + K) ≤ ε := by
    have hle : δ ≤ ε / (2 * K * (2 + K)) := min_le_right _ _
    have hdenom : 0 < 2 * K * (2 + K) := by positivity
    calc 2 * δ * K * (2 + K) = δ * (2 * K * (2 + K)) := by ring
      _ ≤ (ε / (2 * K * (2 + K))) * (2 * K * (2 + K)) :=
          mul_le_mul_of_nonneg_right hle hdenom.le
      _ = ε := div_mul_cancel₀ ε hdenom.ne'
  obtain ⟨m, hm⟩ := nFunction_div_le_pow hΦ hK hδ0
  refine ⟨(2 * δ * K + 1) * δ * K ^ m, by positivity, fun a b ↦ ?_⟩
  have h_up : Φ ‖a + b‖ - Φ ‖a‖ ≤ ε * Φ ‖a‖ + (2 * δ * K + 1) * δ * K ^ m * Φ ‖b‖ := by
    have hmono : Φ ‖a + b‖ ≤ Φ (‖a‖ + ‖b‖) :=
      hΦ.strictMonoOn_Ici.monotoneOn (norm_nonneg _)
        (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_add_le a b)
    have hsub := nFunction_add_sub_le_of_nonneg hΦ hK_ge hK hδ0 hδ1 ‖a‖ ‖b‖
    have h2K : 2 * δ * K ≤ ε := by nlinarith
    have hm1 : 2 * δ * K * Φ ‖a‖ ≤ ε * Φ ‖a‖ := mul_le_mul_of_nonneg_right h2K (hΦ.nonneg _)
    have hm2 : δ * Φ (‖b‖ / δ) ≤ (2 * δ * K + 1) * δ * K ^ m * Φ ‖b‖ := by
      have h1 : δ * Φ (‖b‖ / δ) ≤ δ * (K ^ m * Φ ‖b‖) :=
        mul_le_mul_of_nonneg_left (hm ‖b‖) hδ0.le
      have h2 : δ * (K ^ m * Φ ‖b‖) ≤ (2 * δ * K + 1) * (δ * (K ^ m * Φ ‖b‖)) :=
        le_mul_of_one_le_left (mul_nonneg hδ0.le (mul_nonneg (pow_nonneg hK_pos.le m)
          (hΦ.nonneg _))) (by nlinarith)
      linarith
    linarith
  have h_dn : Φ ‖a‖ - Φ ‖a + b‖ ≤ ε * Φ ‖a‖ + (2 * δ * K + 1) * δ * K ^ m * Φ ‖b‖ := by
    have htri : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
      calc ‖a‖ = ‖(a + b) - b‖ := by simp
        _ ≤ ‖a + b‖ + ‖b‖ := norm_sub_le (a + b) b
    have hmono : Φ ‖a‖ ≤ Φ (‖a + b‖ + ‖b‖) :=
      hΦ.strictMonoOn_Ici.monotoneOn (norm_nonneg _)
        (add_nonneg (norm_nonneg (a + b)) (norm_nonneg b)) htri
    have hsub := nFunction_add_sub_le_of_nonneg hΦ hK_ge hK hδ0 hδ1 ‖a + b‖ ‖b‖
    have hΦab : Φ ‖a + b‖ ≤ (1 + 2 * δ * K) * Φ ‖a‖ + δ * Φ (‖b‖ / δ) := by
      have hmono2 : Φ ‖a + b‖ ≤ Φ (‖a‖ + ‖b‖) :=
        hΦ.strictMonoOn_Ici.monotoneOn (norm_nonneg _)
          (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_add_le a b)
      have hsub2 := nFunction_add_sub_le_of_nonneg hΦ hK_ge hK hδ0 hδ1 ‖a‖ ‖b‖
      linarith
    have hcoef_le : 2 * δ * K * (1 + 2 * δ * K) ≤ ε := by
      have h2 : 1 + 2 * δ * K ≤ 2 + K := by nlinarith
      calc 2 * δ * K * (1 + 2 * δ * K) ≤ 2 * δ * K * (2 + K) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ ε := hδ_eps
    have h1 : 2 * δ * K * Φ ‖a + b‖ ≤
        2 * δ * K * ((1 + 2 * δ * K) * Φ ‖a‖ + δ * Φ (‖b‖ / δ)) :=
      mul_le_mul_of_nonneg_left hΦab (by positivity)
    have h2 : (2 * δ * K * (1 + 2 * δ * K)) * Φ ‖a‖ ≤ ε * Φ ‖a‖ :=
      mul_le_mul_of_nonneg_right hcoef_le (hΦ.nonneg _)
    have h3 : (2 * δ * K + 1) * δ * Φ (‖b‖ / δ) ≤ (2 * δ * K + 1) * δ * K ^ m * Φ ‖b‖ := by
      have := mul_le_mul_of_nonneg_left (hm ‖b‖) (show 0 ≤ (2 * δ * K + 1) * δ by positivity)
      linarith
    linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

end OrliczRemainder

section OrliczBrezisLieb

variable {α F ι : Type*} [MeasurableSpace α] [SeminormedAddCommGroup F]
  {μ : Measure α} {Φ : ℝ → ℝ} {l : Filter ι} {f : ι → α → F} {g : α → F}

private lemma nFunction_norm_sub_le_of_delta2 {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {K : ℝ}
    (hK : ∀ t : ℝ, Φ (2 * t) ≤ K * Φ t) (a b : F) :
    Φ ‖a - b‖ ≤ (K / 2) * (Φ ‖a‖ + Φ ‖b‖) := by
  have hmono : Φ ‖a - b‖ ≤ Φ (‖a‖ + ‖b‖) :=
    hΦ.strictMonoOn_Ici.monotoneOn (norm_nonneg _)
      (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_sub_le a b)
  have hc := hΦ.convexOn.2 (mem_univ (2 * ‖a‖)) (mem_univ (2 * ‖b‖))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * (2 * ‖a‖) + 1 / 2 * (2 * ‖b‖) = ‖a‖ + ‖b‖ by ring] at hc
  have ha := hK ‖a‖
  have hb := hK ‖b‖
  linarith

/-- Under `IsNFunction Φ` and global `Δ₂`, eventual integrability of `Φ ‖f i‖` and integrability
of `Φ ‖g‖` imply eventual integrability of `Φ ‖f i - g‖`. -/
theorem eventually_integrable_orlicz_sub (hΦ : IsNFunction Φ)
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg_meas : AEStronglyMeasurable g μ) (hg_int : Integrable (fun x ↦ Φ ‖g x‖) μ)
    (hf_int : ∀ᶠ i in l, Integrable (fun x ↦ Φ ‖f i x‖) μ) :
    ∀ᶠ i in l, Integrable (fun x ↦ Φ ‖f i x - g x‖) μ := by
  obtain ⟨K, _, hK⟩ := (satisfiesDelta2_toYoungFunction_iff hΦ).1 hΔ2
  filter_upwards [hf_int] with i hfi
  refine ((hfi.add hg_int).const_mul (K / 2)).mono'
    (hΦ.continuous.comp_aestronglyMeasurable ((hf_meas i).sub hg_meas).norm) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (hΦ.nonneg _)]
  exact nFunction_norm_sub_le_of_delta2 hΦ hK (f i x) (g x)

/-- **The Orlicz Brezis–Lieb missing-term theorem** (`L¹` absolute remainder form): for a real
$N$-function `Φ` satisfying `Δ₂`, a countably generated filter `l`, `μ`-a.e. strongly measurable
`f i` and `g` with `∫ Φ ‖g‖ ∂μ < ∞`, `f i → g` `μ`-a.e. along `l`, and `∫ Φ ‖f i‖ ∂μ` eventually
bounded, the missing-term remainder `∫ |Φ ‖f i‖ - Φ ‖f i - g‖ - Φ ‖g‖| ∂μ` tends to `0`. -/
theorem tendsto_integral_abs_orlicz_sub [l.IsCountablyGenerated] (hΦ : IsNFunction Φ)
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ) (hg_meas : AEStronglyMeasurable g μ)
    (hg_int : Integrable (fun x ↦ Φ ‖g x‖) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hbdd : ∃ M : ℝ, ∀ᶠ i in l, Integrable (fun x ↦ Φ ‖f i x‖) μ ∧
      ∫ x, Φ ‖f i x‖ ∂μ ≤ M) :
    Tendsto (fun i ↦ ∫ x, |Φ ‖f i x‖ - Φ ‖f i x - g x‖ - Φ ‖g x‖| ∂μ) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨K, hK_pos, hK⟩ := (satisfiesDelta2_toYoungFunction_iff hΦ).1 hΔ2
  obtain ⟨M, hM⟩ := hbdd
  have hf_int : ∀ᶠ i in l, Integrable (fun x ↦ Φ ‖f i x‖) μ := hM.mono fun _ h ↦ h.1
  have hsub_int := eventually_integrable_orlicz_sub hΦ hΔ2 hf_meas hg_meas hg_int hf_int
  have hsub_le : ∀ᶠ i in l, ∫ x, Φ ‖f i x - g x‖ ∂μ ≤ (K / 2) * (M + ∫ x, Φ ‖g x‖ ∂μ) := by
    filter_upwards [hM, hsub_int] with i ⟨hfi, hiM⟩ hisub
    calc ∫ x, Φ ‖f i x - g x‖ ∂μ
        ≤ ∫ x, (K / 2) * (Φ ‖f i x‖ + Φ ‖g x‖) ∂μ :=
          integral_mono hisub ((hfi.add hg_int).const_mul _) fun x ↦
            nFunction_norm_sub_le_of_delta2 hΦ hK (f i x) (g x)
      _ = (K / 2) * (∫ x, Φ ‖f i x‖ ∂μ + ∫ x, Φ ‖g x‖ ∂μ) := by
          rw [integral_const_mul, integral_add hfi hg_int]
      _ ≤ (K / 2) * (M + ∫ x, Φ ‖g x‖ ∂μ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  let h : ι → α → ℝ := fun i x ↦ |Φ ‖f i x‖ - Φ ‖f i x - g x‖ - Φ ‖g x‖|
  have hh_int : ∀ᶠ i in l, Integrable (h i) μ := by
    filter_upwards [hf_int, hsub_int] with i h1 h2
    exact ((h1.sub h2).sub hg_int).abs
  have hh_meas : ∀ i, AEStronglyMeasurable (h i) μ := fun i ↦
    continuous_abs.comp_aestronglyMeasurable
      (((hΦ.continuous.comp_aestronglyMeasurable (hf_meas i).norm).sub
        (hΦ.continuous.comp_aestronglyMeasurable ((hf_meas i).sub hg_meas).norm)).sub
        (hΦ.continuous.comp_aestronglyMeasurable hg_meas.norm))
  have hh_ae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ h i x) l (𝓝 0) := by
    filter_upwards [hae] with x hx
    have h1 : Tendsto (fun i ↦ Φ ‖f i x‖) l (𝓝 (Φ ‖g x‖)) :=
      (hΦ.continuous.tendsto _).comp (continuous_norm.tendsto _ |>.comp hx)
    have hsub0 : Tendsto (fun i ↦ f i x - g x) l (𝓝 0) := by
      simpa using hx.sub (tendsto_const_nhds (x := g x))
    have h2 : Tendsto (fun i ↦ Φ ‖f i x - g x‖) l (𝓝 0) := by
      simpa [Function.comp_def, hΦ.map_zero] using
        ((hΦ.continuous.comp continuous_norm).tendsto (0 : F)).comp hsub0
    have h3 : Tendsto (fun i ↦ Φ ‖f i x‖ - Φ ‖f i x - g x‖ - Φ ‖g x‖) l (𝓝 0) := by
      simpa using (h1.sub h2).sub (tendsto_const_nhds (x := Φ ‖g x‖))
    simpa [h] using h3.abs
  have hM_nn : 0 ≤ (K / 2) * (M + ∫ x, Φ ‖g x‖ ∂μ) := by
    have : 0 ≤ ∫ x, Φ ‖g x‖ ∂μ := integral_nonneg fun _ ↦ hΦ.nonneg _
    obtain ⟨i, hfi, hiM⟩ := hM.exists
    have h0 : 0 ≤ ∫ x, Φ ‖f i x‖ ∂μ := integral_nonneg fun _ ↦ hΦ.nonneg _
    have : 0 ≤ M := h0.trans hiM
    positivity
  set B : ℝ := (K / 2) * (M + ∫ x, Φ ‖g x‖ ∂μ) + 1
  have hB_pos : 0 < B := by dsimp [B]; linarith
  rw [Metric.tendsto_nhds]
  intro η hη
  set ε : ℝ := η / (2 * B)
  have hε : 0 < ε := div_pos hη (mul_pos zero_lt_two hB_pos)
  obtain ⟨C, hC_nn, hrem⟩ := exists_orlicz_remainder_bound (F := F) hΦ hΔ2 hε
  let W : ι → α → ℝ := fun i x ↦ max (h i x - ε * Φ ‖f i x - g x‖) 0
  have hW_meas : ∀ i, AEStronglyMeasurable (W i) μ := fun i ↦
    ((hh_meas i).sub
      ((hΦ.continuous.comp_aestronglyMeasurable ((hf_meas i).sub hg_meas).norm).const_mul ε)).sup
      aestronglyMeasurable_const
  have hW_bound : ∀ i, ∀ᵐ x ∂μ, ‖W i x‖ ≤ (C + 1) * Φ ‖g x‖ := fun i ↦ by
    filter_upwards with x
    have hle : h i x ≤ ε * Φ ‖f i x - g x‖ + (C + 1) * Φ ‖g x‖ := by
      have hr := hrem (f i x - g x) (g x)
      rw [sub_add_cancel] at hr
      calc h i x = |(Φ ‖f i x‖ - Φ ‖f i x - g x‖) - Φ ‖g x‖| := rfl
        _ ≤ |Φ ‖f i x‖ - Φ ‖f i x - g x‖| + |Φ ‖g x‖| := abs_sub _ _
        _ = |Φ ‖f i x‖ - Φ ‖f i x - g x‖| + Φ ‖g x‖ := by rw [abs_of_nonneg (hΦ.nonneg _)]
        _ ≤ ε * Φ ‖f i x - g x‖ + (C + 1) * Φ ‖g x‖ := by linarith
    have hW_nn : 0 ≤ W i x := le_max_right _ _
    rw [Real.norm_of_nonneg hW_nn]
    exact max_le (by linarith) (mul_nonneg (by linarith) (hΦ.nonneg _))
  have hW_lim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ W i x) l (𝓝 0) := by
    filter_upwards [hh_ae, hae] with x hx1 hx2
    have hsub0 : Tendsto (fun i ↦ f i x - g x) l (𝓝 0) := by
      simpa using hx2.sub (tendsto_const_nhds (x := g x))
    have h2 : Tendsto (fun i ↦ Φ ‖f i x - g x‖) l (𝓝 0) := by
      simpa [Function.comp_def, hΦ.map_zero] using
        ((hΦ.continuous.comp continuous_norm).tendsto (0 : F)).comp hsub0
    have hsub : Tendsto (fun i ↦ h i x - ε * Φ ‖f i x - g x‖) l (𝓝 0) := by
      simpa using hx1.sub (h2.const_mul ε)
    simpa [W] using hsub.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hW_tend : Tendsto (fun i ↦ ∫ x, W i x ∂μ) l (𝓝 0) := by
    have h0 := tendsto_integral_filter_of_dominated_convergence (F := W)
      (bound := fun x ↦ (C + 1) * Φ ‖g x‖) (Eventually.of_forall hW_meas)
      (Eventually.of_forall hW_bound) (hg_int.const_mul (C + 1)) hW_lim
    simpa using h0
  filter_upwards [hh_int, hsub_int, hsub_le,
    hW_tend.eventually (gt_mem_nhds (half_pos hη))] with i hhi hisub hisub_le hWi
  have h_le_W : ∀ x, h i x ≤ W i x + ε * Φ ‖f i x - g x‖ := fun x ↦ by
    have : h i x - ε * Φ ‖f i x - g x‖ ≤ W i x := le_max_left _ _
    linarith
  have hW_int : Integrable (W i) μ :=
    (hg_int.const_mul (C + 1)).mono' (hW_meas i) (hW_bound i)
  have hint_le : ∫ x, h i x ∂μ ≤ ∫ x, W i x ∂μ + ε * ∫ x, Φ ‖f i x - g x‖ ∂μ := by
    calc ∫ x, h i x ∂μ
        ≤ ∫ x, (W i x + ε * Φ ‖f i x - g x‖) ∂μ :=
          integral_mono hhi (hW_int.add (hisub.const_mul ε)) h_le_W
      _ = ∫ x, W i x ∂μ + ε * ∫ x, Φ ‖f i x - g x‖ ∂μ := by
          rw [integral_add hW_int (hisub.const_mul ε), integral_const_mul]
  have hε_bound : ε * ∫ x, Φ ‖f i x - g x‖ ∂μ < η / 2 := by
    have hlt_B : (K / 2) * (M + ∫ x, Φ ‖g x‖ ∂μ) < B := by dsimp [B]; linarith
    calc ε * ∫ x, Φ ‖f i x - g x‖ ∂μ
        ≤ ε * ((K / 2) * (M + ∫ x, Φ ‖g x‖ ∂μ)) := mul_le_mul_of_nonneg_left hisub_le hε.le
      _ < ε * B := mul_lt_mul_of_pos_left hlt_B hε
      _ = η / 2 := by dsimp [ε]; field_simp [hB_pos.ne']
  have hint_nn : 0 ≤ ∫ x, h i x ∂μ := integral_nonneg fun x ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn]
  linarith

/-- **The Orlicz Brezis–Lieb missing-term theorem** (`∫ Φ ‖f i‖ ∂μ - ∫ Φ ‖f i - g‖ ∂μ` form). -/
theorem tendsto_integral_orlicz_sub [l.IsCountablyGenerated] (hΦ : IsNFunction Φ)
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ) (hg_meas : AEStronglyMeasurable g μ)
    (hg_int : Integrable (fun x ↦ Φ ‖g x‖) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hbdd : ∃ M : ℝ, ∀ᶠ i in l, Integrable (fun x ↦ Φ ‖f i x‖) μ ∧
      ∫ x, Φ ‖f i x‖ ∂μ ≤ M) :
    Tendsto (fun i ↦ (∫ x, Φ ‖f i x‖ ∂μ) - ∫ x, Φ ‖f i x - g x‖ ∂μ) l
      (𝓝 (∫ x, Φ ‖g x‖ ∂μ)) := by
  have habs := tendsto_integral_abs_orlicz_sub hΦ hΔ2 hf_meas hg_meas hg_int hae hbdd
  obtain ⟨M, hM⟩ := hbdd
  have hf_int : ∀ᶠ i in l, Integrable (fun x ↦ Φ ‖f i x‖) μ := hM.mono fun _ h ↦ h.1
  have hsub_int := eventually_integrable_orlicz_sub hΦ hΔ2 hf_meas hg_meas hg_int hf_int
  have hdiff : Tendsto (fun i ↦
      ((∫ x, Φ ‖f i x‖ ∂μ) - ∫ x, Φ ‖f i x - g x‖ ∂μ) - ∫ x, Φ ‖g x‖ ∂μ) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ habs
    filter_upwards [hf_int, hsub_int] with i h1 h2
    have hsub12 : Integrable (fun x ↦ Φ ‖f i x‖ - Φ ‖f i x - g x‖) μ := h1.sub h2
    rw [Real.norm_eq_abs, ← integral_sub h1 h2]
    change |∫ x, (Φ ‖f i x‖ - Φ ‖f i x - g x‖) ∂μ - ∫ x, Φ ‖g x‖ ∂μ| ≤ _
    rw [← integral_sub hsub12 hg_int]
    exact abs_integral_le_integral_abs
  simpa using hdiff.add_const (∫ x, Φ ‖g x‖ ∂μ)

/-- **Orlicz Riesz–Scheffé modular convergence**: if `f i → g` `μ`-a.e. along a countably
generated filter `l` and `∫ Φ ‖f i‖ ∂μ → ∫ Φ ‖g‖ ∂μ < ∞`, then `∫ Φ ‖f i - g‖ ∂μ → 0`. -/
theorem tendsto_integral_orlicz_sub_of_tendsto_integral [l.IsCountablyGenerated]
    (hΦ : IsNFunction Φ) (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ) (hg_meas : AEStronglyMeasurable g μ)
    (hg_int : Integrable (fun x ↦ Φ ‖g x‖) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hf_int : ∀ᶠ i in l, Integrable (fun x ↦ Φ ‖f i x‖) μ)
    (hmod : Tendsto (fun i ↦ ∫ x, Φ ‖f i x‖ ∂μ) l (𝓝 (∫ x, Φ ‖g x‖ ∂μ))) :
    Tendsto (fun i ↦ ∫ x, Φ ‖f i x - g x‖ ∂μ) l (𝓝 0) := by
  have hbdd : ∃ M : ℝ, ∀ᶠ i in l, Integrable (fun x ↦ Φ ‖f i x‖) μ ∧
      ∫ x, Φ ‖f i x‖ ∂μ ≤ M := by
    refine ⟨(∫ x, Φ ‖g x‖ ∂μ) + 1, ?_⟩
    filter_upwards [hf_int, hmod.eventually (gt_mem_nhds (lt_add_one _))] with i h1 h2
    exact ⟨h1, h2.le⟩
  have hbl := tendsto_integral_orlicz_sub hΦ hΔ2 hf_meas hg_meas hg_int hae hbdd
  simpa using hmod.sub hbl

/-- Under `IsNFunction Φ` and `Δ₂`, convergence of the modular `∫ Φ ‖h i‖ ∂μ → 0` implies
convergence of the Luxemburg norm `luxemburgNorm Φ (h i) μ → 0`. -/
theorem tendsto_luxemburgNorm_of_tendsto_integral (hΦ : IsNFunction Φ)
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) {h : ι → α → F}
    (hh_meas : ∀ i, AEStronglyMeasurable (h i) μ)
    (hh_int : ∀ᶠ i in l, Integrable (fun x ↦ Φ ‖h i x‖) μ)
    (htend : Tendsto (fun i ↦ ∫ x, Φ ‖h i x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ luxemburgNorm Φ (h i) μ) l (𝓝 0) := by
  obtain ⟨K, hK_pos, hK⟩ := (satisfiesDelta2_toYoungFunction_iff hΦ).1 hΔ2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / (ε / 2)) one_lt_two
  have hK_pow_pos : 0 < K ^ m := pow_pos hK_pos m
  have hc_pos : (0 : ℝ≥0) < ⟨ε / 2, (half_pos hε).le⟩ := half_pos hε
  let c : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  filter_upwards [hh_int, htend.eventually (gt_mem_nhds (one_div_pos.2 hK_pow_pos))] with i hi hi_lt
  have hint_c : ∫⁻ x, toYoungFunction Φ (‖h i x‖₊ / c) ∂μ ≤ 1 := by
    have hpt : ∀ x, Φ (‖h i x‖ / (ε / 2)) ≤ K ^ m * Φ ‖h i x‖ := fun x ↦ by
      have hle : ‖h i x‖ / (ε / 2) ≤ 2 ^ m * ‖h i x‖ := by
        rw [div_eq_mul_one_div, mul_comm ‖h i x‖]
        exact mul_le_mul_of_nonneg_right hm.le (norm_nonneg _)
      exact (hΦ.strictMonoOn_Ici.monotoneOn (div_nonneg (norm_nonneg _) (half_pos hε).le)
        (mul_nonneg (by positivity) (norm_nonneg _)) hle).trans
        (nFunction_doubling_pow hΦ hK m ‖h i x‖)
    have hi_c_int : Integrable (fun x ↦ Φ (‖h i x‖ / (ε / 2))) μ := by
      refine (hi.const_mul (K ^ m)).mono'
        (hΦ.continuous.comp_aestronglyMeasurable
          ((continuous_id.div_const (ε / 2)).comp_aestronglyMeasurable (hh_meas i).norm)) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (hΦ.nonneg _)]
      exact hpt x
    calc ∫⁻ x, toYoungFunction Φ (‖h i x‖₊ / c) ∂μ
        = ∫⁻ x, ENNReal.ofReal (Φ (‖h i x‖ / (ε / 2))) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]; rfl
      _ = ENNReal.ofReal (∫ x, Φ (‖h i x‖ / (ε / 2)) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hi_c_int
            (Eventually.of_forall fun _ ↦ hΦ.nonneg _)).symm
      _ ≤ ENNReal.ofReal (K ^ m * ∫ x, Φ ‖h i x‖ ∂μ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← integral_const_mul]
          exact integral_mono hi_c_int (hi.const_mul _) hpt
      _ ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          calc K ^ m * ∫ x, Φ ‖h i x‖ ∂μ ≤ K ^ m * (1 / K ^ m) :=
                mul_le_mul_of_nonneg_left hi_lt.le hK_pow_pos.le
            _ = 1 := mul_one_div_cancel hK_pow_pos.ne'
  have hnorm_le : luxemburgNorm Φ (h i) μ ≤ ε / 2 := by
    rw [luxemburgNorm_def]
    have hle := (eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction (hh_meas i) hc_pos).2 hint_c
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle).trans_eq rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (luxemburgNorm_nonneg Φ (h i) μ)]
  linarith

/-- **Orlicz Riesz–Scheffé Luxemburg-norm convergence**: if `f i → g` `μ`-a.e. along a countably
generated filter `l` and `∫ Φ ‖f i‖ ∂μ → ∫ Φ ‖g‖ ∂μ < ∞`, then
`luxemburgNorm Φ (f i - g) μ → 0`. -/
theorem tendsto_luxemburgNorm_sub_of_tendsto_integral [l.IsCountablyGenerated] (hΦ : IsNFunction Φ)
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) μ) (hg_meas : AEStronglyMeasurable g μ)
    (hg_int : Integrable (fun x ↦ Φ ‖g x‖) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hf_int : ∀ᶠ i in l, Integrable (fun x ↦ Φ ‖f i x‖) μ)
    (hmod : Tendsto (fun i ↦ ∫ x, Φ ‖f i x‖ ∂μ) l (𝓝 (∫ x, Φ ‖g x‖ ∂μ))) :
    Tendsto (fun i ↦ luxemburgNorm Φ (fun x ↦ f i x - g x) μ) l (𝓝 0) :=
  tendsto_luxemburgNorm_of_tendsto_integral hΦ hΔ2
    (fun i ↦ (hf_meas i).sub hg_meas)
    (eventually_integrable_orlicz_sub hΦ hΔ2 hf_meas hg_meas hg_int hf_int)
    (tendsto_integral_orlicz_sub_of_tendsto_integral hΦ hΔ2 hf_meas hg_meas hg_int hae hf_int hmod)

end OrliczBrezisLieb

end MeasureTheory
