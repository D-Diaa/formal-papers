module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Brezis–Lieb Missing-Mass Lemma and Cantor Diagonalization

This module provides weighted `L^q` Brezis–Lieb convergence and Cantor diagonalization for local
convergence in measure on Euclidean balls, under standard Lean axioms. Upstream
`PaperLib.MeasureTheory.Function.BrezisLieb` does not build under Lean `v4.36.0`, so these
self-contained formulations are kept here:

* `Variational.brezisLieb_tendsto_integral_mul_sub_rpow`: weighted `L^q` Brezis–Lieb
  missing-mass lemma.
* `Variational.exists_subseq_tendsto_ae_of_tendstoInMeasure_ball`: Cantor diagonalization from
  convergence in measure on balls to almost-everywhere convergence on the whole space.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

public section

noncomputable section

namespace Variational

private lemma rpow_add_le_two_rpow_mul {q a b : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ q ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) hmax hq
    _ = 2 ^ q * (max a b) ^ q := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
        gcongr
        rcases le_total a b with hab | hab
        · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha q]
        · rw [max_eq_left hab]; linarith [Real.rpow_nonneg hb q]

private lemma abs_rpow_sub_le_of_lt {q x y M : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ x)
    (hlt : x < y) (hyM : y ≤ M) : |y ^ q - x ^ q| ≤ q * M ^ (q - 1) * (y - x) := by
  have hderiv : ∀ t ∈ Set.Icc x y, HasDerivAt (fun s : ℝ ↦ s ^ q) (q * t ^ (q - 1)) t :=
    fun t _ ↦ Real.hasDerivAt_rpow_const (Or.inr hq)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ q)
    (fun s ↦ q * s ^ (q - 1)) hlt (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
  have hdiff : y ^ q - x ^ q = (q * c ^ (q - 1)) * (y - x) := by
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp [hne] at hslope ⊢
    linarith [hslope]
  have hc0 : 0 ≤ c := hx.trans hc.1.le
  have hcM : c ≤ M := hc.2.le.trans hyM
  have hpow : q * c ^ (q - 1) ≤ q * M ^ (q - 1) := by gcongr
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sub_nonneg.mpr hlt.le)]
  exact mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hlt.le)

private lemma abs_rpow_norm_add_sub_le {F : Type*} [NormedAddCommGroup F] {q : ℝ} (hq : 0 < q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : F, |‖a + b‖ ^ q - ‖a‖ ^ q| ≤ ε * ‖a‖ ^ q + C * ‖b‖ ^ q := by
  by_cases hq1 : q ≤ 1
  · refine ⟨1, zero_le_one, fun a b ↦ ?_⟩
    have h1 : ‖a + b‖ ^ q ≤ ‖a‖ ^ q + ‖b‖ ^ q :=
      (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le a b) hq.le).trans
        (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hq.le hq1)
    have h2 : ‖a‖ ^ q ≤ ‖a + b‖ ^ q + ‖b‖ ^ q := by
      have ha_le : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (a + b) b
      exact (Real.rpow_le_rpow (norm_nonneg _) ha_le hq.le).trans
        (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hq.le hq1)
    have habs : |‖a + b‖ ^ q - ‖a‖ ^ q| ≤ ‖b‖ ^ q := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hnonneg : 0 ≤ ε * ‖a‖ ^ q := mul_nonneg hε.le (Real.rpow_nonneg (norm_nonneg _) q)
    linarith
  · push Not at hq1
    let δ : ℝ := min (1 / 2) (ε / (q * 2 ^ (q - 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_eps : q * 2 ^ (q - 1) * δ ≤ ε := by
      calc q * 2 ^ (q - 1) * δ
          ≤ q * 2 ^ (q - 1) * (ε / (q * 2 ^ (q - 1))) := by gcongr; exact min_le_right _ _
        _ = ε := by field_simp
    let C : ℝ := (δ⁻¹ + 1) ^ q + (δ⁻¹) ^ q
    refine ⟨C, by positivity, fun a b ↦ ?_⟩
    set x := ‖a‖
    set y := ‖a + b‖
    set z := ‖b‖
    have hy_le : y ≤ x + z := norm_add_le a b
    have hx_le : x ≤ y + z := by simpa [add_sub_cancel_right] using norm_sub_le (a + b) b
    by_cases hz : z ≤ δ * x
    · by_cases hx0 : x = 0
      · have hz0 : z = 0 := le_antisymm (hz.trans (by simp [hx0])) (norm_nonneg _)
        have hy0 : y = 0 := le_antisymm (hy_le.trans (by simp [hx0, hz0])) (norm_nonneg _)
        simp [hx0, hy0, hz0, Real.zero_rpow hq.ne']
      have hx_pos : 0 < x := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      have hz_half : z ≤ x :=
        hz.trans (by linarith [mul_le_mul_of_nonneg_right hδ_half hx_pos.le])
      by_cases hxy : x = y
      · simp only [hxy, sub_self, abs_zero]
        exact add_nonneg (mul_nonneg hε.le (Real.rpow_nonneg (norm_nonneg _) q))
          (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) q))
      · have hmv : |y ^ q - x ^ q| ≤ q * (2 * x) ^ (q - 1) * |y - x| := by
          rcases lt_or_gt_of_ne hxy with hlt | hlt
          · rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)]
            exact abs_rpow_sub_le_of_lt hq1.le hx_pos.le hlt (by linarith)
          · rw [abs_sub_comm y x, abs_sub_comm (y ^ q) (x ^ q),
              abs_of_nonneg (sub_nonneg.mpr hlt.le)]
            exact abs_rpow_sub_le_of_lt hq1.le (norm_nonneg _) hlt (by linarith)
        have habs_yx : |y - x| ≤ z := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
        have hcalc : |y ^ q - x ^ q| ≤ ε * x ^ q := by
          calc |y ^ q - x ^ q|
              ≤ q * (2 * x) ^ (q - 1) * |y - x| := hmv
            _ ≤ q * (2 * x) ^ (q - 1) * z := by gcongr
            _ ≤ q * (2 * x) ^ (q - 1) * (δ * x) := by gcongr
            _ = (q * 2 ^ (q - 1) * δ) * (x ^ (q - 1) * x) := by
                rw [Real.mul_rpow zero_le_two hx_pos.le]; ring
            _ = (q * 2 ^ (q - 1) * δ) * x ^ q := by
                congr 1
                conv_lhs => rhs; rw [← Real.rpow_one x]
                rw [← Real.rpow_add hx_pos]; ring_nf
            _ ≤ ε * x ^ q := by gcongr
        have hCz : 0 ≤ C * z ^ q := mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) q)
        linarith
    · push Not at hz
      have hx_le' : x ≤ δ⁻¹ * z := by
        calc x = δ⁻¹ * (δ * x) := by field_simp [hδ_pos.ne']
          _ ≤ δ⁻¹ * z := by gcongr
      have hy_le' : y ≤ (δ⁻¹ + 1) * z := by linarith
      have hx_pow : x ^ q ≤ (δ⁻¹) ^ q * z ^ q := by
        calc x ^ q ≤ (δ⁻¹ * z) ^ q := Real.rpow_le_rpow (norm_nonneg _) hx_le' hq.le
          _ = (δ⁻¹) ^ q * z ^ q := Real.mul_rpow (inv_nonneg.mpr hδ_pos.le) (norm_nonneg _)
      have hy_pow : y ^ q ≤ (δ⁻¹ + 1) ^ q * z ^ q := by
        calc y ^ q ≤ ((δ⁻¹ + 1) * z) ^ q := Real.rpow_le_rpow (norm_nonneg _) hy_le' hq.le
          _ = (δ⁻¹ + 1) ^ q * z ^ q := Real.mul_rpow (by positivity) (norm_nonneg _)
      have habs : |y ^ q - x ^ q| ≤ y ^ q + x ^ q := by
        have h1 : 0 ≤ x ^ q := Real.rpow_nonneg (norm_nonneg _) q
        have h2 : 0 ≤ y ^ q := Real.rpow_nonneg (norm_nonneg _) q
        exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      have heps : 0 ≤ ε * x ^ q := mul_nonneg hε.le (Real.rpow_nonneg (norm_nonneg _) q)
      linarith

/-- **Weighted Brezis–Lieb missing-mass lemma**: if `u_n → u₀` almost everywhere, `‖u_n‖^q` is
uniformly `L¹`-bounded, `u₀ ∈ L^q`, and `w` is a bounded measurable weight, then
`∫ w (‖u_n‖^q - ‖u_n - u₀‖^q) → ∫ w ‖u₀‖^q`. -/
theorem brezisLieb_tendsto_integral_mul_sub_rpow {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {q : ℝ} (hq : 0 < q)
    {u : ℕ → α → F} {u₀ : α → F}
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) μ)
    (hu₀_meas : AEStronglyMeasurable u₀ μ)
    (hu_int : ∀ n, Integrable (fun x ↦ ‖u n x‖ ^ q) μ)
    (hu₀_int : Integrable (fun x ↦ ‖u₀ x‖ ^ q) μ)
    (hbound : ∃ C : ℝ, ∀ n, ∫ x, ‖u n x‖ ^ q ∂μ ≤ C)
    (h_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)))
    {w : α → ℝ} (hw_meas : AEStronglyMeasurable w μ) (hw_bdd : ∃ M : ℝ, ∀ x, |w x| ≤ M) :
    Tendsto (fun n ↦ ∫ x, w x * ‖u n x‖ ^ q ∂μ - ∫ x, w x * ‖u n x - u₀ x‖ ^ q ∂μ) atTop
      (𝓝 (∫ x, w x * ‖u₀ x‖ ^ q ∂μ)) := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨M', hM'⟩ := hw_bdd
  let M : ℝ := max M' 0
  have hM : ∀ x, |w x| ≤ M := fun x ↦ (hM' x).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  have hsub_meas : ∀ n, AEStronglyMeasurable (fun x ↦ ‖u n x - u₀ x‖ ^ q) μ := fun n ↦
    (Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable ((hu_meas n).sub hu₀_meas).norm
  have hsub_int : ∀ n, Integrable (fun x ↦ ‖u n x - u₀ x‖ ^ q) μ := fun n ↦ by
    refine Integrable.mono' (((hu_int n).add hu₀_int).const_mul (2 ^ q)) (hsub_meas n) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq.le).trans
      (rpow_add_le_two_rpow_mul hq.le (norm_nonneg _) (norm_nonneg _))
  have hsub_bound : ∀ n, ∫ x, ‖u n x - u₀ x‖ ^ q ∂μ ≤ 2 ^ q * (C + ∫ x, ‖u₀ x‖ ^ q ∂μ) := by
    intro n
    have hpt : ∀ x, ‖u n x - u₀ x‖ ^ q ≤ 2 ^ q * (‖u n x‖ ^ q + ‖u₀ x‖ ^ q) := fun x ↦
      (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq.le).trans
        (rpow_add_le_two_rpow_mul hq.le (norm_nonneg _) (norm_nonneg _))
    calc ∫ x, ‖u n x - u₀ x‖ ^ q ∂μ
        ≤ ∫ x, 2 ^ q * (‖u n x‖ ^ q + ‖u₀ x‖ ^ q) ∂μ :=
          integral_mono (hsub_int n) (((hu_int n).add hu₀_int).const_mul _) hpt
      _ = 2 ^ q * (∫ x, ‖u n x‖ ^ q ∂μ + ∫ x, ‖u₀ x‖ ^ q ∂μ) := by
          rw [integral_const_mul, integral_add (hu_int n) hu₀_int]
      _ ≤ 2 ^ q * (C + ∫ x, ‖u₀ x‖ ^ q ∂μ) := by gcongr; exact hC n
  let g : ℕ → α → ℝ := fun n x ↦ ‖u n x‖ ^ q - ‖u n x - u₀ x‖ ^ q - ‖u₀ x‖ ^ q
  have hg_int : ∀ n, Integrable (g n) μ := fun n ↦ ((hu_int n).sub (hsub_int n)).sub hu₀_int
  have hg_lim : Tendsto (fun n ↦ ∫ x, |g n x| ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let K := 2 ^ q * (C + ∫ x, ‖u₀ x‖ ^ q ∂μ)
    have hK0 : 0 ≤ K :=
      (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (u 0 x - u₀ x)) q).trans
        (hsub_bound 0)
    let ε := η / (2 * (K + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨Cε, hCε, hpt_ε⟩ := abs_rpow_norm_add_sub_le (F := F) hq hε
    let W : ℕ → α → ℝ := fun n x ↦ max (|g n x| - ε * ‖u n x - u₀ x‖ ^ q) 0
    have hW_meas : ∀ n, AEStronglyMeasurable (W n) μ := fun n ↦
      (continuous_id.max continuous_const).comp_aestronglyMeasurable
        (((hg_int n).aestronglyMeasurable.norm).sub ((hsub_meas n).const_mul ε))
    have hW_bound : ∀ n, ∀ᵐ x ∂μ, ‖W n x‖ ≤ (Cε + 1) * ‖u₀ x‖ ^ q := fun n ↦
      Eventually.of_forall fun x ↦ by
        have htri : |g n x| ≤ |‖u n x‖ ^ q - ‖u n x - u₀ x‖ ^ q| + ‖u₀ x‖ ^ q := by
          have h := abs_sub (‖u n x‖ ^ q - ‖u n x - u₀ x‖ ^ q) (‖u₀ x‖ ^ q)
          rwa [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)] at h
        have hstep := hpt_ε (u n x - u₀ x) (u₀ x)
        rw [sub_add_cancel] at hstep
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) q))
        linarith
    have hW_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ W n x) atTop (𝓝 0) := by
      filter_upwards [h_ae] with x hx
      have h1 : Tendsto (fun n ↦ ‖u n x‖ ^ q) atTop (𝓝 (‖u₀ x‖ ^ q)) :=
        (hx.norm).rpow_const (Or.inr hq.le)
      have h2 : Tendsto (fun n ↦ ‖u n x - u₀ x‖ ^ q) atTop (𝓝 0) := by
        have hsub0 : Tendsto (fun n ↦ ‖u n x - u₀ x‖) atTop (𝓝 0) := by
          simpa using (hx.sub (tendsto_const_nhds (x := u₀ x))).norm
        simpa [Real.zero_rpow hq.ne'] using hsub0.rpow_const (Or.inr hq.le)
      have hg0 : Tendsto (fun n ↦ |g n x| - ε * ‖u n x - u₀ x‖ ^ q) atTop (𝓝 0) := by
        have hlim_g : Tendsto (fun n ↦ g n x) atTop (𝓝 0) := by
          simpa [g] using (h1.sub h2).sub (tendsto_const_nhds (x := ‖u₀ x‖ ^ q))
        simpa using hlim_g.abs.sub (h2.const_mul ε)
      simpa using hg0.max (tendsto_const_nhds (x := (0 : ℝ)))
    have hW_int_lim : Tendsto (fun n ↦ ∫ x, W n x ∂μ) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence (fun x ↦ (Cε + 1) * ‖u₀ x‖ ^ q)
        hW_meas (hu₀_int.const_mul _) hW_bound hW_ae
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hW_int_lim (η / 2) (half_pos hη)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hW_small : ∫ x, W n x ∂μ < η / 2 := by
      have h1 := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ le_max_right _ _)] at h1
    have hW_int : Integrable (W n) μ :=
      Integrable.mono' (hu₀_int.const_mul (Cε + 1)) (hW_meas n) (hW_bound n)
    have h_abs_le : ∫ x, |g n x| ∂μ ≤ ∫ x, W n x ∂μ + ε * K := by
      have h_le1 : ∀ x, |g n x| ≤ W n x + ε * ‖u n x - u₀ x‖ ^ q := fun x ↦ by
        linarith [le_max_left (|g n x| - ε * ‖u n x - u₀ x‖ ^ q) 0]
      calc ∫ x, |g n x| ∂μ
          ≤ ∫ x, (W n x + ε * ‖u n x - u₀ x‖ ^ q) ∂μ :=
            integral_mono (hg_int n).abs (hW_int.add ((hsub_int n).const_mul ε)) h_le1
        _ = ∫ x, W n x ∂μ + ε * ∫ x, ‖u n x - u₀ x‖ ^ q ∂μ := by
            rw [integral_add hW_int ((hsub_int n).const_mul ε), integral_const_mul]
        _ ≤ ∫ x, W n x ∂μ + ε * K := by gcongr; exact hsub_bound n
    have hεK : ε * K < η / 2 := by
      calc ε * K = (η / 2) * (K / (K + 1)) := by
            dsimp only [ε]; field_simp [show (K + 1 : ℝ) ≠ 0 by linarith]
        _ < (η / 2) * 1 := by gcongr; rw [div_lt_one (by linarith)]; linarith
        _ = η / 2 := mul_one _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    linarith
  have hw_un : ∀ n, Integrable (fun x ↦ w x * ‖u n x‖ ^ q) μ := fun n ↦
    (hu_int n).bdd_mul hw_meas (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  have hw_sub : ∀ n, Integrable (fun x ↦ w x * ‖u n x - u₀ x‖ ^ q) μ := fun n ↦
    (hsub_int n).bdd_mul hw_meas
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  have hw_u0 : Integrable (fun x ↦ w x * ‖u₀ x‖ ^ q) μ :=
    hu₀_int.bdd_mul hw_meas (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg_lim (η / (M + 1)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff : ∫ x, w x * ‖u n x‖ ^ q ∂μ - ∫ x, w x * ‖u n x - u₀ x‖ ^ q ∂μ -
      ∫ x, w x * ‖u₀ x‖ ^ q ∂μ = ∫ x, w x * g n x ∂μ := by
    have hsub1 : ∫ x, w x * ‖u n x‖ ^ q ∂μ - ∫ x, w x * ‖u n x - u₀ x‖ ^ q ∂μ =
        ∫ x, (w x * ‖u n x‖ ^ q - w x * ‖u n x - u₀ x‖ ^ q) ∂μ :=
      (integral_sub (hw_un n) (hw_sub n)).symm
    have hsub2 : ∫ x, (w x * ‖u n x‖ ^ q - w x * ‖u n x - u₀ x‖ ^ q) ∂μ -
        ∫ x, w x * ‖u₀ x‖ ^ q ∂μ =
        ∫ x, ((w x * ‖u n x‖ ^ q - w x * ‖u n x - u₀ x‖ ^ q) - w x * ‖u₀ x‖ ^ q) ∂μ :=
      (integral_sub ((hw_un n).sub (hw_sub n)) hw_u0).symm
    rw [hsub1, hsub2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [g]; ring
  rw [Real.dist_eq, hdiff]
  have hnorm_le : ‖∫ x, w x * g n x ∂μ‖ ≤ M * ∫ x, |g n x| ∂μ := by
    calc ‖∫ x, w x * g n x ∂μ‖ ≤ ∫ x, ‖w x * g n x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, M * |g n x| ∂μ := by
          refine integral_mono ((hg_int n).bdd_mul hw_meas
            (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)).norm
            ((hg_int n).abs.const_mul M) fun x ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
      _ = M * ∫ x, |g n x| ∂μ := integral_const_mul _ _
  have hgn_small : ∫ x, |g n x| ∂μ < η / (M + 1) := by
    have h1 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h1
  calc |∫ x, w x * g n x ∂μ| = ‖∫ x, w x * g n x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ M * ∫ x, |g n x| ∂μ := hnorm_le
    _ ≤ M * (η / (M + 1)) := by gcongr
    _ < (M + 1) * (η / (M + 1)) := by gcongr; linarith
    _ = η := by field_simp

/-- Cantor diagonalization extracts an almost-everywhere convergent subsequence on the entire
space from local convergence in measure on Euclidean balls. -/
theorem exists_subseq_tendsto_ae_of_tendstoInMeasure_ball {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [MeasurableSpace E]
    {μ : Measure E} {f : ℕ → E → F} {g : E → F}
    (hball : ∀ m : ℕ,
      TendstoInMeasure (μ.restrict (Metric.ball (0 : E) (m + 1))) f atTop g) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
  have hstep : ∀ (m : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ θ : ℕ → ℕ, StrictMono θ ∧
        ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : E) ((m : ℝ) + 1))),
          Tendsto (fun k ↦ f (σ (θ k)) x) atTop (𝓝 (g x)) := fun m σ hσ ↦
    ((hball m).comp hσ.tendsto_atTop).exists_seq_tendsto_ae
  let base : Σ' (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : E) ((0 : ℕ) + 1))),
        Tendsto (fun k ↦ f (σ k) x) atTop (𝓝 (g x)) :=
    let res := (hball 0).exists_seq_tendsto_ae
    ⟨res.choose, res.choose_spec.1, by simpa using res.choose_spec.2⟩
  let succ : (m : ℕ) →
      (Σ' (σ : ℕ → ℕ), StrictMono σ ∧
        ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : E) ((m : ℝ) + 1))),
          Tendsto (fun k ↦ f (σ k) x) atTop (𝓝 (g x))) →
      (Σ' (σ : ℕ → ℕ), StrictMono σ ∧
        ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : E) (((m + 1 : ℕ) : ℝ) + 1))),
          Tendsto (fun k ↦ f (σ k) x) atTop (𝓝 (g x))) := fun m prev ↦
    let res := hstep (m + 1) prev.1 prev.2.1
    ⟨prev.1 ∘ res.choose, prev.2.1.comp res.choose_spec.1, res.choose_spec.2⟩
  let step : (m : ℕ) → Σ' (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : E) ((m : ℝ) + 1))),
        Tendsto (fun k ↦ f (σ k) x) atTop (𝓝 (g x)) :=
    Nat.rec base succ
  have hlink : ∀ m : ℕ, ∃ θ : ℕ → ℕ, StrictMono θ ∧ (step (m + 1)).1 = (step m).1 ∘ θ := by
    intro m
    let res := hstep (m + 1) (step m).1 (step m).2.1
    exact ⟨res.choose, res.choose_spec.1, rfl⟩
  have hsub : ∀ m n : ℕ, ∃ θ : ℕ → ℕ, StrictMono θ ∧ (step (m + n)).1 = (step m).1 ∘ θ := by
    intro m n
    induction n with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ n ih =>
      obtain ⟨θ, hθ, hθ_eq⟩ := ih
      obtain ⟨τ, hτ, hτ_eq⟩ := hlink (m + n)
      refine ⟨θ ∘ τ, hθ.comp hτ, ?_⟩
      rw [← Nat.add_assoc, hτ_eq, hθ_eq, Function.comp_assoc]
  let φ : ℕ → ℕ := fun k ↦ (step k).1 k
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨θ, hθ, hseq⟩ := hlink k
    have hlt : k < θ (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hθ.id_le (k + 1))
    calc φ k = (step k).1 k := rfl
      _ < (step k).1 (θ (k + 1)) := (step k).2.1 hlt
      _ = (step (k + 1)).1 (k + 1) := by rw [hseq]; rfl
  refine ⟨φ, hφ_strict, ?_⟩
  have hae_ball : ∀ m : ℕ, ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : E) ((m : ℝ) + 1))),
      Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) := by
    intro m
    choose θ hθ hθ_eq using hsub m
    let tail : ℕ → ℕ := fun k ↦ θ k (k + m)
    have htail_tend : Tendsto tail atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (Nat.le_add_right k m).trans ((hθ k).id_le (k + m))) tendsto_id
    have hφ_tail : ∀ k, φ (k + m) = (step m).1 (tail k) := fun k ↦ by
      have hcomm : k + m = m + k := Nat.add_comm k m
      change (step (k + m)).1 (k + m) = (step m).1 (θ k (k + m))
      rw [hcomm, hθ_eq k]; rfl
    filter_upwards [(step m).2.2] with x hx
    have hcomp := (hx.comp htail_tend).congr fun k ↦ congrArg (fun j ↦ f j x) (hφ_tail k).symm
    exact (tendsto_add_atTop_iff_nat m).mp hcomp
  have hUnion : (⋃ m : ℕ, Metric.ball (0 : E) ((m : ℝ) + 1)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right, Set.mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact ⟨m, by linarith⟩
  have h_ae : ∀ᵐ x ∂(μ.restrict (⋃ m : ℕ, Metric.ball (0 : E) ((m : ℝ) + 1))),
      Tendsto (fun k ↦ f (φ k) x) atTop (𝓝 (g x)) :=
    (ae_restrict_iUnion_iff _ _).mpr hae_ball
  rwa [hUnion, Measure.restrict_univ] at h_ae

end Variational
