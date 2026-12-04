/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Vitali `L¹` Convergence and Uniform Integrability Criteria

Uniform-integrability and Vitali `L¹` convergence criteria on finite measure spaces, together with
a concentrating-spike sharpness counterexample on `(-1, 1) ⊆ ℝ`. All results are proved under
standard Lean axioms.

## Main results

* `PaperLib.MeasureTheory.lintegral_enorm_rpow_eq_ofReal_integral`,
  `PaperLib.MeasureTheory.eLpNorm_toReal_rpow_eq_integral`: Bochner/$L^p$ integral
  characterizations of `eLpNorm`.
* `PaperLib.MeasureTheory.unifIntegrable_one_of_forall_setIntegral_le`: uniform absolute continuity
  of set integrals implies `UnifIntegrable f 1 μ`.
* `PaperLib.MeasureTheory.unifIntegrable_one_of_bdd_memLp`: a uniform `L^q` bound (`1 < q < ∞`)
  implies `UnifIntegrable f 1 μ`.
* `PaperLib.MeasureTheory.tendsto_integral_norm_sub_of_unifIntegrable`: Vitali `L¹` convergence
  theorem on a finite measure space.
* `PaperLib.MeasureTheory.tendsto_integral_mul_of_tendsto_l1`: testing `L¹` convergence against an
  essentially bounded weight `ψ ∈ L^∞(μ)`.
* `PaperLib.MeasureTheory.exists_not_unifIntegrable_not_tendsto_l1_spikeBall`: concentrating-spike
  sharpness counterexample showing failure of `L¹` convergence without uniform integrability.

## References

* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007, Theorem 4.5.4.
* D. L. Cohn, *Measure Theory*, 2nd ed., Springer, New York, 2013, Section 4.5.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Lemma 5.11.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Chapter 6.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-- Relation between `lintegral` of `‖g x‖ₑ ^ p` and `ENNReal.ofReal` of the Bochner integral
`∫ ‖g‖ ^ p` for `g ∈ L^p`. -/
theorem lintegral_enorm_rpow_eq_ofReal_integral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ} (hp : 0 < p) {g : α → E}
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    ∫⁻ x, ‖g x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, ‖g x‖ ^ p ∂μ) := by
  have hint : Integrable (fun x ↦ ‖g x‖ ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp.le] using hg.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ by positivity)
    hint.aestronglyMeasurable, ENNReal.ofReal_toReal]
  · refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  · have hlt := (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg (g x)) p)).mp hint.2
    exact hlt.ne

/-- Relation between `eLpNorm` and the Bochner integral `∫ ‖g‖ ^ p` for `g ∈ L^p`. -/
theorem eLpNorm_toReal_rpow_eq_integral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ} (hp : 0 < p) {g : α → E}
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    (eLpNorm g (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, ‖g x‖ ^ p ∂μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, lintegral_enorm_rpow_eq_ofReal_integral hp hg,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Uniform absolute continuity of `∫_s ‖f n‖ dμ` over measurable sets `s` implies
`UnifIntegrable f 1 μ`. -/
theorem unifIntegrable_one_of_forall_setIntegral_le {α β ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup β] {f : ι → α → β} (hf : ∀ n, Integrable (f n) μ)
    (habs : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s, MeasurableSet s → μ s ≤ ENNReal.ofReal δ → ∀ n, ∫ x in s, ‖f n x‖ ∂μ ≤ ε) :
    UnifIntegrable f 1 μ := by
  rw [unifIntegrable_iff']; intro ε hε
  let ε' : ℝ := if ε = ∞ then 1 else ε.toReal
  have hε' : 0 < ε' := by by_cases htop : ε = ∞ <;> simp [ε', htop, ENNReal.toReal_pos, hε.ne']
  have hε'_le : ENNReal.ofReal ε' ≤ ε := by
    by_cases htop : ε = ∞ <;> simp [ε', htop, ENNReal.ofReal_toReal]
  obtain ⟨δ, hδ, hbound⟩ := habs ε' hε'
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, fun n s hs hμs ↦ ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm (hf n).aestronglyMeasurable.restrict,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hf n).integrableOn]
  exact (ENNReal.ofReal_le_ofReal (hbound s hs hμs n)).trans hε'_le

/-- A uniform `L^q` bound (`1 < q < ∞`) implies `UnifIntegrable f 1 μ`. -/
theorem unifIntegrable_one_of_bdd_memLp {α β ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup β] {f : ι → α → β} {q : ℝ≥0∞}
    (hq : 1 < q) (hq_top : q ≠ ∞) (hf : ∀ n, MemLp (f n) q μ)
    (hC : ∃ C : ℝ, ∀ n, (eLpNorm (f n) q μ).toReal ≤ C) : UnifIntegrable f 1 μ := by
  obtain ⟨C, hC⟩ := hC
  let M : ℝ≥0∞ := ENNReal.ofReal (max C 1)
  have hM_pos : 0 < M := ENNReal.ofReal_pos.mpr (by positivity)
  have hM_top : M ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq).ne' hq_top
  have hq_gt : 1 < q.toReal := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hq_pos, ENNReal.ofReal_one, ENNReal.ofReal_toReal hq_top]
    exact hq
  have hα : 0 < 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal := by
    rw [ENNReal.toReal_one, div_one, sub_pos, div_lt_one hq_pos]; exact hq_gt
  have hbound (n : ι) : eLpNorm (f n) q μ ≤ M := (ENNReal.ofReal_toReal (hf n).eLpNorm_ne_top) ▸
    ENNReal.ofReal_le_ofReal ((hC n).trans (le_max_left C 1))
  rw [unifIntegrable_iff]; intro ε hε
  let ε' : ℝ≥0∞ := min ε 1; let αexp : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal
  let δ : ℝ≥0∞ := (ε' / M) ^ (1 / αexp)
  refine ⟨δ, ENNReal.rpow_pos (ENNReal.div_pos (lt_min hε zero_lt_one).ne' hM_top)
    (ENNReal.div_ne_top ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne hM_pos.ne'),
    fun n s hμs ↦ ?_⟩
  have hholder : eLpNorm (f n) 1 (μ.restrict s) ≤
      eLpNorm (f n) q (μ.restrict s) * μ.restrict s Set.univ ^ αexp :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq.le (hf n).aestronglyMeasurable.restrict
  have hmono : eLpNorm (f n) q (μ.restrict s) ≤ M :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hbound n)
  have hs_univ : μ.restrict s Set.univ ≤ δ := by rwa [Measure.restrict_apply_univ]
  calc eLpNorm (f n) 1 (μ.restrict s) ≤ M * δ ^ αexp := hholder.trans (by gcongr)
    _ = M * (ε' / M) := by
        dsimp only [δ]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hα.ne', ENNReal.rpow_one]
    _ = ε' := ENNReal.mul_div_cancel hM_pos.ne' hM_top
    _ ≤ ε := min_le_left ε 1

/-- **Vitali `L¹` convergence theorem**: on a finite measure space, a sequence of integrable
functions that is uniformly integrable (`UnifIntegrable f 1 μ`), bounded in `L¹`, and converges
`μ`-almost everywhere to `g` has integrable limit `g` and satisfies `∫ ‖f n - g‖ dμ → 0`. -/
theorem tendsto_integral_norm_sub_of_unifIntegrable {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [NormedAddCommGroup β] {f : ℕ → α → β} {g : α → β}
    (hf : ∀ n, Integrable (f n) μ) (hui : UnifIntegrable f 1 μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hbdd : ∃ B : ℝ, ∀ n, ∫ x, ‖f n x‖ ∂μ ≤ B) :
    Integrable g μ ∧ Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hbdd
  have hg_lint : ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ENNReal.ofReal B := calc
    ∫⁻ x, ‖g x‖ₑ ∂μ = ∫⁻ x, liminf (fun n ↦ ‖f n x‖ₑ) atTop ∂μ :=
        lintegral_congr_ae ((hlim.mono fun _ hx ↦ hx.eNorm).mono fun _ hx ↦ hx.liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ (hf n).aestronglyMeasurable.eNorm
    _ = liminf (fun n ↦ ENNReal.ofReal (∫ x, ‖f n x‖ ∂μ)) atTop := by
        simp_rw [ofReal_integral_norm_eq_lintegral_eNorm (hf _)]
    _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal B) atTop :=
        liminf_le_liminf (.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (hB n))
    _ = ENNReal.ofReal B := liminf_const (ENNReal.ofReal B)
  have hg_int : Integrable g μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hf n).aestronglyMeasurable) hlim,
      hasFiniteIntegral_iff_eNorm.mpr (hg_lint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hL1 : Tendsto (fun n ↦ (eLpNorm (f n - g) 1 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
          (fun n ↦ (hf n).aestronglyMeasurable) (memLp_one_iff_integrable.mpr hg_int) hui hlim)
  refine ⟨hg_int, hL1.congr fun n ↦ ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm ((hf n).sub hg_int).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm ((hf n).sub hg_int),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]; rfl

/-- Testing `L¹` convergence against an essentially bounded measurable weight `ψ ∈ L^∞(μ)`. -/
theorem tendsto_integral_mul_of_tendsto_l1 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g ψ : α → ℝ} (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hL1 : Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ∂μ) atTop (𝓝 0)) (hψ : MemLp ψ ∞ μ) :
    Tendsto (fun n ↦ ∫ x, f n x * ψ x ∂μ) atTop (𝓝 (∫ x, g x * ψ x ∂μ)) := by
  let M : ℝ := (eLpNorm ψ ∞ μ).toReal
  have hψ_bdd : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ M := by
    have htop : eLpNormEssSup ψ μ ≠ ∞ :=
      (eLpNorm_exponent_top hψ.aestronglyMeasurable) ▸ hψ.eLpNorm_ne_top
    refine (ae_le_eLpNormEssSup (f := ψ) (μ := μ)).mono fun x hx ↦ ?_
    dsimp only [M]; rw [← toReal_eNorm, eLpNorm_exponent_top hψ.aestronglyMeasurable]
    exact (ENNReal.toReal_le_toReal eNorm_ne_top htop).mpr hx
  have hmul_int (h : α → ℝ) (hh : Integrable h μ) : Integrable (fun x ↦ h x * ψ x) μ :=
    (hh.bdd_mul hψ.aestronglyMeasurable hψ_bdd).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hL1.const_mul M)
  calc ‖∫ x, f n x * ψ x ∂μ - ∫ x, g x * ψ x ∂μ‖ = ‖∫ x, (f n x - g x) * ψ x ∂μ‖ := by
        rw [← integral_sub (hmul_int (f n) (hf n)) (hmul_int g hg)]
        congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
    _ ≤ ∫ x, ‖(f n x - g x) * ψ x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * ‖f n x - g x‖ ∂μ := integral_mono_ae
        (((hmul_int (f n) (hf n)).sub (hmul_int g hg)).congr
          (ae_of_all _ fun x ↦ by rw [Pi.sub_apply]; ring)).norm (((hf n).sub hg).norm.const_mul M)
        (hψ_bdd.mono fun x hpx ↦ by
          dsimp only; rw [norm_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left hpx (norm_nonneg _))
    _ = M * ∫ x, ‖f n x - g x‖ ∂μ := integral_const_mul M _

/-- Sharpness witness for `tendsto_integral_norm_sub_of_unifIntegrable`: on `ball 0 1 ⊆ ℝ`,
the spike sequence `f n = n • 1_{ball 0 (n+1)⁻¹}` is integrable, uniformly `L¹`-bounded, and
converges a.e. to `0`, yet fails `UnifIntegrable f 1 μ` and fails `L¹` convergence to `0`. -/
theorem exists_not_unifIntegrable_not_tendsto_l1_spikeBall :
    IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℝ) 1)) ∧
    (∀ n : ℕ, Integrable
      ((n : ℝ) • (Metric.ball (0 : ℝ) (((n : ℝ) + 1)⁻¹)).indicator (fun _ ↦ (1 : ℝ)))
      (volume.restrict (Metric.ball (0 : ℝ) 1))) ∧
    (∀ᵐ x ∂volume.restrict (Metric.ball (0 : ℝ) 1), Tendsto (fun n : ℕ ↦
      ((n : ℝ) • (Metric.ball (0 : ℝ) (((n : ℝ) + 1)⁻¹)).indicator (fun _ ↦ (1 : ℝ))) x)
      atTop (𝓝 0)) ∧
    (∃ B : ℝ, ∀ n : ℕ,
      ∫ x, ‖((n : ℝ) • (Metric.ball (0 : ℝ) (((n : ℝ) + 1)⁻¹)).indicator (fun _ ↦ (1 : ℝ))) x‖
        ∂(volume.restrict (Metric.ball (0 : ℝ) 1)) ≤ B) ∧
    ¬ UnifIntegrable
      (fun n : ℕ ↦ (n : ℝ) • (Metric.ball (0 : ℝ) (((n : ℝ) + 1)⁻¹)).indicator (fun _ ↦ (1 : ℝ)))
      1 (volume.restrict (Metric.ball (0 : ℝ) 1)) ∧
    ¬ Tendsto (fun n : ℕ ↦
      ∫ x, ‖((n : ℝ) • (Metric.ball (0 : ℝ) (((n : ℝ) + 1)⁻¹)).indicator (fun _ ↦ (1 : ℝ))) x - 0‖
        ∂(volume.restrict (Metric.ball (0 : ℝ) 1))) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Metric.ball (0 : ℝ) 1)
  let s : ℕ → Set ℝ := fun n ↦ Metric.ball (0 : ℝ) (((n : ℝ) + 1)⁻¹)
  let f : ℕ → ℝ → ℝ := fun n ↦ (n : ℝ) • (s n).indicator (fun _ ↦ (1 : ℝ))
  have hμ_fin : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_ball]; exact ENNReal.ofReal_lt_top.ne)
  have hs_sub (n : ℕ) : s n ⊆ Metric.ball (0 : ℝ) 1 :=
    Metric.ball_subset_ball (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hs_meas (n : ℕ) : MeasurableSet (s n) := Metric.isOpen_ball.measurableSet
  have hf_int (n : ℕ) : Integrable (f n) μ :=
    ((integrable_const (n : ℝ)).indicator (hs_meas n)).congr
      (ae_of_all _ fun x ↦ by by_cases hx : x ∈ s n <;> simp [f, hx])
  have hf_ae_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
    have hne : ∀ᵐ x ∂μ, x ≠ 0 := ae_restrict_of_ae (by
      rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton]; exact Real.volume_singleton)
    refine hne.mono fun x hx ↦ ?_
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact tendsto_const_nhds.congr'
      ((hinv.eventually (gt_mem_nhds (abs_pos.mpr hx))).mono fun n hn ↦ by
        simp [f, s, Metric.mem_ball, dist_zero_right, not_lt.mpr hn.le])
  have hnorm_integral (n : ℕ) : ∫ x, ‖f n x‖ ∂μ = 2 * (n : ℝ) / ((n : ℝ) + 1) := by
    have heq : (fun x ↦ ‖f n x‖) = (s n).indicator (fun _ ↦ (n : ℝ)) := by
      ext x; by_cases hx : x ∈ s n <;> simp [f, hx]
    rw [heq, integral_indicator_const _ (hs_meas n), smul_eq_mul, measureReal_def,
      Measure.restrict_apply (hs_meas n), Set.inter_eq_left.mpr (hs_sub n), Real.volume_ball,
      ENNReal.toReal_ofReal (by positivity)]; ring
  have hbdd : ∃ B : ℝ, ∀ n : ℕ, ∫ x, ‖f n x‖ ∂μ ≤ B :=
    ⟨2, fun n ↦ by rw [hnorm_integral n, div_le_iff₀ (by positivity)]; nlinarith⟩
  have hnorm_eLp (n : ℕ) :
      eLpNorm (f n) 1 (μ.restrict (s n)) = ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) + 1)) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hf_int n).aestronglyMeasurable.restrict,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hf_int n).integrableOn,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [f, hx], hnorm_integral n]
  have hnot_ui : ¬ UnifIntegrable f 1 μ := by
    intro hui; rw [unifIntegrable_iff] at hui
    obtain ⟨δ, hδ, hδ_bound⟩ := hui (ENNReal.ofReal 1) (ENNReal.ofReal_pos.mpr zero_lt_one)
    rcases eq_or_ne δ ∞ with rfl | hδ_top
    · have h1 := hδ_bound 2 (s 2) (by simp)
      rw [hnorm_eLp 2, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1; norm_num at h1
    · have hinv : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      obtain ⟨N, hN⟩ := (hinv.eventually (gt_mem_nhds (ENNReal.toReal_pos hδ.ne' hδ_top)) |>.and
        (eventually_ge_atTop 2)).exists
      have hle := hδ_bound N (s N) (by
        rw [Measure.restrict_apply (hs_meas N), Set.inter_eq_left.mpr (hs_sub N),
          Real.volume_ball, ← ENNReal.ofReal_toReal hδ_top]
        exact ENNReal.ofReal_le_ofReal hN.1.le)
      rw [hnorm_eLp N, ENNReal.ofReal_le_ofReal_iff zero_le_one, div_le_one (by positivity)] at hle
      have hN2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN.2; linarith
  have hnot_l1 : ¬ Tendsto (fun n : ℕ ↦ ∫ x, ‖f n x - 0‖ ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 - 2 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 (2 - 2 * 0)) :=
      tendsto_const_nhds.sub (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr
        (fun n : ℕ ↦ one_div ((n : ℝ) + 1))).const_mul 2)
    rw [mul_zero, sub_zero] at h1
    have hlim2 : Tendsto (fun n : ℕ ↦ ∫ x, ‖f n x - 0‖ ∂μ) atTop (𝓝 2) := h1.congr fun n ↦ by
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [sub_zero, hnorm_integral n]; field_simp; ring
    exact fun h0 ↦ (by norm_num : (2 : ℝ) ≠ 0) (tendsto_nhds_unique hlim2 h0)
  exact ⟨hμ_fin, hf_int, hf_ae_tendsto, hbdd, hnot_ui, hnot_l1⟩

end PaperLib.MeasureTheory

end
