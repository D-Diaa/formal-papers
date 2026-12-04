module

public import PaperLib.Analysis.ODE.FixedTimeLyapunov
public import PaperLib.Analysis.ODE.BihariOsgood
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Dynamics.HybridSystem.Stability

import PaperLib.Analysis.Real.DiniDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Class-$\mathcal{K}$ / $\mathcal{K}_\infty$ Sandwich Bounds and $\mathcal{KL}$ Comparison

Paper-independent nonlinear comparison and Lyapunov sandwich infrastructure for autonomous ODEs
and comparison systems in `ODE`:

1. **Class-$\mathcal{K}$ and $\mathcal{K}_\infty$ sandwich bounds (Khalil Lemma 4.3)**:
   - Any continuous function `V : E → ℝ` with `V 0 = 0` on a proper real normed space is bounded
     above by `α₂ ‖x‖` for some `ODE.IsClassKInf α₂` (`ODE.exists_isClassKInf_ge_of_continuous`).
   - Any continuous positive-definite function `V` (`PaperLib.ODE.IsLyapunovPosDef V`) on a
     proper real normed space admits an `ODE.IsClassK` lower bound `α₁ ‖x‖ ≤ V x` on any closed
     ball (`ODE.exists_isClassK_le_of_isLyapunovPosDef`), and an `ODE.IsClassKInf` lower bound
     globally when additionally radially unbounded
     (`ODE.exists_isClassKInf_le_of_isRadiallyUnbounded`,
     `ODE.exists_isClassKInf_sandwich_of_isRadiallyUnbounded`).
2. **Closure and $\mathcal{KL}$ differential inequality comparison (Khalil Lemma 4.4)**:
   - Closure laws `ODE.isClassKInf_min_id` and `ODE.isClassKInf_comp_invClassKInf`.
   - For any `ODE.IsClassKInf ρ`, the comparison kernel `ODE.classKComparisonBeta ρ` belongs to
     `ODE.IsClassKL` and satisfies `v t ≤ max (classKComparisonBeta ρ (v 0) t) c` whenever
     `v : ℝ → ℝ` is continuous and nonnegative on `[0, ∞)` with right-derivative bounded above by
     `-ρ (v t)` on the superlevel region `{t ≥ 0 | c ≤ v t}`
     (`ODE.exists_isClassKL_of_hasDerivWithinAt_le_neg_isClassKInf`).
3. **Active and sharpness witnesses**:
   - Concrete Euclidean sandwich witness, failure of global `IsClassKInf` lower bounding without
     radial unboundedness, and a scalar exponential comparison witness.

## Main declarations

* `ODE.exists_isClassKInf_ge_of_continuous`
* `ODE.exists_isClassK_le_of_isLyapunovPosDef`
* `ODE.exists_isClassKInf_le_of_isRadiallyUnbounded`
* `ODE.exists_isClassKInf_sandwich_of_isRadiallyUnbounded`
* `ODE.isClassKInf_min_id`, `ODE.isClassKInf_comp_invClassKInf`
* `ODE.classKComparisonBeta`, `ODE.isClassKL_classKComparisonBeta`
* `ODE.exists_isClassKL_of_hasDerivWithinAt_le_neg_isClassKInf`
* `ODE.exists_isClassKInf_sandwich_witness`
* `ODE.not_exists_isClassKInf_le_without_radiallyUnbounded`
* `ODE.exists_classKL_comparison_witness`
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped Topology

namespace ODE

open PaperLib.ODE

/-! ### 1. Smoothing Helpers for Monotone Comparison Functions -/

section MonotoneSmoothing

private lemma isClassKInf_of_monotone_tendsto_zero {f : ℝ → ℝ}
    (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r) (hf_mono : MonotoneOn f (Ici 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ α : ℝ → ℝ, IsClassKInf α ∧ ∀ r, 0 ≤ r → f r ≤ α r := by
  let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, f u
  let α : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else (F (2 * r) - F r) / r + r
  have hα0 : α 0 = 0 := by simp [α]
  have hα_pos : ∀ {r : ℝ}, 0 < r → α r = (F (2 * r) - F r) / r + r := fun hr ↦ by
    simp [α, not_le.mpr hr]
  have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := fun {a b} ha hab ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((MonotoneOn.mono hf_mono fun _ (hx : _ ∈ Icc a b) ↦
        mem_Ici.mpr (ha.trans hx.1)).integrableOn_isCompact isCompact_Icc)
  have hF_sub : ∀ {r : ℝ}, 0 < r → F (2 * r) - F r = ∫ u in r..(2 * r), f u := fun {r} hr ↦
    sub_eq_iff_eq_add'.mpr ((integral_add_adjacent_intervals
      (hint (a := 0) (b := r) le_rfl hr.le)
      (hint (a := r) (b := 2 * r) hr.le (by linarith))).symm)
  have hα_eq_avg : ∀ {r : ℝ}, 0 < r →
      (F (2 * r) - F r) / r = ∫ s in (0 : ℝ)..1, f ((1 + s) * r) := fun {r} hr ↦ by
    rw [hF_sub hr, div_eq_inv_mul]
    have hcomp := integral_comp_mul_right f hr.ne' (a := (1 : ℝ)) (b := 2)
    have hadd := integral_comp_add_left (fun x ↦ f (x * r)) (1 : ℝ) (a := 0) (b := 1)
    simp only [one_mul, smul_eq_mul, add_zero] at hcomp hadd
    norm_num at hadd
    rw [← hcomp, ← hadd]
  have hF_cont : ContinuousOn F (Ici 0) := fun x₀ hx₀ ↦ by
    have h0x : (0 : ℝ) ≤ x₀ + 1 := by change (0 : ℝ) ≤ x₀ at hx₀; linarith
    have hint_uIcc : IntegrableOn f (uIcc 0 (x₀ + 1)) volume :=
      (hf_mono.mono fun _ hx ↦ le_rfl.trans (uIcc_of_le h0x ▸ hx).1).integrableOn_isCompact
        isCompact_uIcc
    have hcont : ContinuousOn F (Icc 0 (x₀ + 1)) := by
      simpa [uIcc_of_le h0x] using continuousOn_primitive_interval hint_uIcc
    have hmem : Icc 0 (x₀ + 1) ∈ 𝓝[Ici 0] x₀ :=
      mem_nhdsWithin.mpr ⟨Iio (x₀ + 1), isOpen_Iio, by change x₀ < x₀ + 1; linarith,
        fun _ hy ↦ ⟨hy.2, (mem_Iio.mp hy.1).le⟩⟩
    exact (hcont x₀ ⟨hx₀, by linarith⟩).mono_of_mem_nhdsWithin hmem
  have hα_pos_bounds : ∀ {r : ℝ}, 0 < r →
      f r ≤ (F (2 * r) - F r) / r ∧ (F (2 * r) - F r) / r ≤ f (2 * r) := fun {r} hr ↦ by
    rw [hF_sub hr, le_div_iff₀ hr, div_le_iff₀ hr]
    have hi : IntervalIntegrable f volume r (2 * r) := hint hr.le (by linarith)
    constructor
    · calc f r * r = ∫ _ in r..(2 * r), f r := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ u in r..(2 * r), f u := integral_mono_on (by linarith) intervalIntegrable_const hi
            fun _ hu ↦ hf_mono hr.le (hr.le.trans hu.1) hu.1
    · calc ∫ u in r..(2 * r), f u ≤ ∫ _ in r..(2 * r), f (2 * r) :=
            integral_mono_on (by linarith) hi intervalIntegrable_const
              fun _ hu ↦ hf_mono (hr.le.trans hu.1) (by change 0 ≤ 2 * r; linarith) hu.2
        _ = f (2 * r) * r := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hα_strict : StrictMonoOn α (Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · have hnonneg := (hf_nonneg r₂ hlt.le).trans (hα_pos_bounds hlt).1
      rw [hα0, hα_pos hlt]; linarith
    · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
      rw [hα_pos hr₁_pos, hα_pos hr₂_pos, hα_eq_avg hr₁_pos, hα_eq_avg hr₂_pos]
      have hmono : ∀ r ≥ (0 : ℝ), MonotoneOn (fun s ↦ f ((1 + s) * r)) (uIcc 0 1) :=
        fun r hr a ha b hb hab ↦ by
          rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ha hb
          exact hf_mono (by change 0 ≤ _; nlinarith [ha.1])
            (by change 0 ≤ _; nlinarith [hb.1]) (by nlinarith)
      have hle_int := integral_mono_on (μ := volume) zero_le_one
        (hmono r₁ hr₁_pos.le).intervalIntegrable (hmono r₂ hr₂_pos.le).intervalIntegrable
        fun _ hs ↦ hf_mono (by change 0 ≤ _; nlinarith [hs.1])
          (by change 0 ≤ _; nlinarith [hs.1]) (by nlinarith [hs.1])
      linarith
  have hα_cont : ContinuousOn α (Ici 0) := fun r₀ hr₀ ↦ by
    rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
    · rw [ContinuousWithinAt, hα0]
      have h20 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_const_mul (2 : ℝ)).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      have h2 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h20
          (eventually_nhdsWithin_of_forall fun _ hr ↦ by change 0 < 2 * _; linarith [mem_Ioi.mp hr])
      have hf2 : Tendsto (fun r ↦ f (2 * r) + r) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hf_zero.comp h2).add (tendsto_id.mono_left nhdsWithin_le_nhds)
      have hlim_pos : Tendsto α (𝓝[>] 0) (𝓝 0) := squeeze_zero'
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hr0 : 0 < r := mem_Ioi.mp hr
          rw [hα_pos hr0]; linarith [(hf_nonneg r hr0.le).trans (hα_pos_bounds hr0).1])
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hr0 : 0 < r := mem_Ioi.mp hr
          rw [hα_pos hr0]; linarith [(hα_pos_bounds hr0).2]) hf2
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim_pos ⊢
      intro ε hε; obtain ⟨δ, hδ, hball⟩ := hlim_pos ε hε
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simpa [hα0] using hε
      · exact hball hr_pos hdist
    · have hnbhd : Ioi 0 ∈ 𝓝[Ici 0] r₀ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀_pos)
      have hF2 : ContinuousWithinAt (fun r ↦ F (2 * r)) (Ioi 0) r₀ :=
        (hF_cont (2 * r₀) (by change 0 ≤ 2 * r₀; linarith)).comp
          (continuous_const_mul 2).continuousWithinAt
          fun _ hx ↦ by change 0 ≤ 2 * _; linarith [mem_Ioi.mp hx]
      have hcont_pos : ContinuousWithinAt (fun r ↦ (F (2 * r) - F r) / r + r) (Ioi 0) r₀ :=
        ((hF2.sub ((hF_cont r₀ hr₀).mono Ioi_subset_Ici_self)).div
          continuousWithinAt_id hr₀_pos.ne').add continuousWithinAt_id
      exact (hcont_pos.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun _ hr ↦ hα_pos hr)
        (hα_pos hr₀_pos)).mono_of_mem_nhdsWithin hnbhd
  have hα_tendsto : Tendsto α atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨max B 1, fun r hr ↦ by
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right B 1).trans hr)
      rw [hα_pos hr0]
      have := (hf_nonneg r hr0.le).trans (hα_pos_bounds hr0).1
      linarith [le_max_left B 1]⟩
  refine ⟨α, ⟨⟨hα_cont, hα0, hα_strict⟩, hα_tendsto⟩, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr0
  · rw [hα0]
    exact ge_of_tendsto hf_zero
      (eventually_nhdsWithin_of_forall fun r hr ↦
        hf_mono le_rfl (mem_Ioi.mp hr).le (mem_Ioi.mp hr).le)
  · rw [hα_pos hr0]; linarith [(hα_pos_bounds hr0).1]

private lemma isClassK_le_of_monotone_pos_tendsto_zero {f : ℝ → ℝ}
    (hf0 : 0 ≤ f 0) (hf_pos : ∀ r, 0 < r → 0 < f r) (hf_mono : MonotoneOn f (Ici 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ α : ℝ → ℝ, IsClassK α ∧ (∀ r, 0 ≤ r → α r ≤ f r) ∧
      (Tendsto f atTop atTop → Tendsto α atTop atTop) := by
  let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, f u
  let avg : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else (2 / r) * (F r - F (r / 2))
  let α : ℝ → ℝ := fun r ↦ (r / (1 + r)) * avg r
  have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := fun {a b} ha hab ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((MonotoneOn.mono hf_mono fun _ (hx : _ ∈ Icc a b) ↦
        mem_Ici.mpr (ha.trans hx.1)).integrableOn_isCompact isCompact_Icc)
  have hF_sub : ∀ {r : ℝ}, 0 < r → F r - F (r / 2) = ∫ u in (r / 2)..r, f u := fun {r} hr ↦
    sub_eq_iff_eq_add'.mpr ((integral_add_adjacent_intervals
      (hint (a := 0) (b := r / 2) le_rfl (by linarith))
      (hint (a := r / 2) (b := r) (half_pos hr).le (by linarith))).symm)
  have havg0 : avg 0 = 0 := by simp [avg]
  have havg_pos : ∀ {r : ℝ}, 0 < r → avg r = (2 / r) * (F r - F (r / 2)) := fun hr ↦ by
    simp [avg, not_le.mpr hr]
  have havg_bounds : ∀ {r : ℝ}, 0 < r → f (r / 2) ≤ avg r ∧ avg r ≤ f r := fun {r} hr ↦ by
    rw [havg_pos hr, hF_sub hr]
    have hi : IntervalIntegrable f volume (r / 2) r :=
      hint (a := r / 2) (b := r) (half_pos hr).le (by linarith)
    have hle1 : f (r / 2) * (r / 2) ≤ ∫ u in (r / 2)..r, f u := by
      have h1 : f (r / 2) * (r / 2) = ∫ _ in (r / 2)..r, f (r / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [h1]
      exact integral_mono_on (by linarith) intervalIntegrable_const hi fun _ hu ↦
        hf_mono (by change 0 ≤ r / 2; linarith) (by change 0 ≤ _; linarith [hu.1]) hu.1
    have hle2 : ∫ u in (r / 2)..r, f u ≤ f r * (r / 2) := by
      have h2 : f r * (r / 2) = ∫ _ in (r / 2)..r, f r := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [h2]
      exact integral_mono_on (by linarith) hi intervalIntegrable_const fun _ hu ↦
        hf_mono (by change 0 ≤ _; linarith [hu.1]) hr.le hu.2
    have h2r_nn : (0 : ℝ) ≤ 2 / r := div_nonneg (by norm_num) hr.le
    have hmul1 : (2 / r) * (f (r / 2) * (r / 2)) ≤ (2 / r) * ∫ u in (r / 2)..r, f u :=
      mul_le_mul_of_nonneg_left hle1 h2r_nn
    have hmul2 : (2 / r) * ∫ u in (r / 2)..r, f u ≤ (2 / r) * (f r * (r / 2)) :=
      mul_le_mul_of_nonneg_left hle2 h2r_nn
    have hid : (2 / r) * (r / 2) = 1 := by field_simp
    have hid1 : (2 / r) * (f (r / 2) * (r / 2)) = f (r / 2) := by
      calc (2 / r) * (f (r / 2) * (r / 2)) = f (r / 2) * ((2 / r) * (r / 2)) := by ring
        _ = f (r / 2) := by rw [hid, mul_one]
    have hid2 : (2 / r) * (f r * (r / 2)) = f r := by
      calc (2 / r) * (f r * (r / 2)) = f r * ((2 / r) * (r / 2)) := by ring
        _ = f r := by rw [hid, mul_one]
    rw [hid1] at hmul1
    rw [hid2] at hmul2
    exact ⟨hmul1, hmul2⟩
  have havg_eq : ∀ {r : ℝ}, 0 < r → avg r = ∫ s in (0 : ℝ)..1, f ((1 + s) * (r / 2)) :=
    fun {r} hr ↦ by
      rw [havg_pos hr, hF_sub hr]
      have hr2 : 0 < r / 2 := half_pos hr
      have hcomp := integral_comp_mul_right f hr2.ne' (a := (1 : ℝ)) (b := 2)
      have hadd := integral_comp_add_left (fun x ↦ f (x * (r / 2))) (1 : ℝ) (a := 0) (b := 1)
      simp only [one_mul, smul_eq_mul, add_zero] at hcomp hadd
      have hdiv2 : 2 * (r / 2) = r := by ring
      rw [hdiv2] at hcomp
      norm_num at hadd
      rw [show (2 : ℝ) / r = (r / 2)⁻¹ by field_simp, ← hcomp, ← hadd]
  have havg_mono : MonotoneOn avg (Ici 0) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · rw [havg0]
      rcases eq_or_lt_of_le hr₂ with rfl | hr₂_pos
      · rw [havg0]
      · exact (hf_pos _ (half_pos hr₂_pos)).le.trans (havg_bounds hr₂_pos).1
    · have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hle
      rw [havg_eq hr₁_pos, havg_eq hr₂_pos]
      have hm : ∀ r ≥ (0 : ℝ), MonotoneOn (fun s ↦ f ((1 + s) * (r / 2))) (uIcc 0 1) :=
        fun r hr a ha b hb hab ↦ by
          rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ha hb
          exact hf_mono (by change 0 ≤ _; nlinarith [ha.1])
            (by change 0 ≤ _; nlinarith [hb.1]) (by nlinarith)
      exact integral_mono_on zero_le_one (hm r₁ hr₁_pos.le).intervalIntegrable
        (hm r₂ hr₂_pos.le).intervalIntegrable fun _ hs ↦
          hf_mono (by change 0 ≤ _; nlinarith [hs.1])
            (by change 0 ≤ _; nlinarith [hs.1]) (by nlinarith [hs.1])
  have hF_cont : ContinuousOn F (Ici 0) := fun x₀ hx₀ ↦ by
    have h0x : (0 : ℝ) ≤ x₀ + 1 := by change (0 : ℝ) ≤ x₀ at hx₀; linarith
    have hint_uIcc : IntegrableOn f (uIcc 0 (x₀ + 1)) volume :=
      (hf_mono.mono fun _ hx ↦ le_rfl.trans (uIcc_of_le h0x ▸ hx).1).integrableOn_isCompact
        isCompact_uIcc
    have hcont : ContinuousOn F (Icc 0 (x₀ + 1)) := by
      simpa [uIcc_of_le h0x] using continuousOn_primitive_interval hint_uIcc
    have hmem : Icc 0 (x₀ + 1) ∈ 𝓝[Ici 0] x₀ :=
      mem_nhdsWithin.mpr ⟨Iio (x₀ + 1), isOpen_Iio, by change x₀ < x₀ + 1; linarith,
        fun _ hy ↦ ⟨hy.2, (mem_Iio.mp hy.1).le⟩⟩
    exact (hcont x₀ ⟨hx₀, by linarith⟩).mono_of_mem_nhdsWithin hmem
  have havg_cont : ContinuousOn avg (Ici 0) := fun r₀ hr₀ ↦ by
    rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
    · rw [ContinuousWithinAt, havg0]
      have hlim : Tendsto avg (𝓝[>] 0) (𝓝 0) := squeeze_zero'
        (eventually_nhdsWithin_of_forall fun r hr ↦
          (hf_pos _ (half_pos (mem_Ioi.mp hr))).le.trans (havg_bounds (mem_Ioi.mp hr)).1)
        (eventually_nhdsWithin_of_forall fun r hr ↦ (havg_bounds (mem_Ioi.mp hr)).2) hf_zero
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
      intro ε hε; obtain ⟨δ, hδ, hball⟩ := hlim ε hε
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simpa [havg0] using hε
      · exact hball hr_pos hdist
    · have hnbhd : Ioi 0 ∈ 𝓝[Ici 0] r₀ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀_pos)
      have hF2 : ContinuousWithinAt (fun r ↦ F (r / 2)) (Ioi 0) r₀ :=
        ContinuousWithinAt.comp (g := F) (f := fun r ↦ r / 2)
          (hF_cont (r₀ / 2) (half_pos hr₀_pos).le)
          ((continuous_id.div_const (2 : ℝ)).continuousWithinAt)
          fun x hx ↦ mem_Ici.mpr (half_pos (mem_Ioi.mp hx)).le
      have hcont_pos : ContinuousWithinAt (fun r ↦ (2 / r) * (F r - F (r / 2))) (Ioi 0) r₀ :=
        (continuousWithinAt_const.div continuousWithinAt_id hr₀_pos.ne').mul
          (((hF_cont r₀ hr₀).mono Ioi_subset_Ici_self).sub hF2)
      exact (hcont_pos.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun _ hr ↦ havg_pos hr)
        (havg_pos hr₀_pos)).mono_of_mem_nhdsWithin hnbhd
  have hα_cont : ContinuousOn α (Ici 0) :=
    (continuousOn_id.div ((continuousOn_const (c := (1 : ℝ))).add continuousOn_id)
      fun x hx ↦ by change (0 : ℝ) ≤ x at hx; change (1 : ℝ) + x ≠ 0; linarith).mul havg_cont
  have hα0 : α 0 = 0 := by simp [α]
  have hα_strict : StrictMonoOn α (Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    have hpos_avg : 0 < avg r₂ := (hf_pos _ (half_pos (hr₁.trans_lt hlt))).trans_le
      (havg_bounds (hr₁.trans_lt hlt)).1
    have hr₁' : 0 ≤ r₁ := hr₁
    have hr₂' : 0 ≤ r₂ := hr₂
    have hfrac : r₁ / (1 + r₁) < r₂ / (1 + r₂) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith
    have havg_nn : 0 ≤ avg r₁ := by
      rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
      · simp [havg0]
      · exact (hf_pos _ (half_pos hr₁_pos)).le.trans (havg_bounds hr₁_pos).1
    have hfrac_nn : 0 ≤ r₁ / (1 + r₁) := div_nonneg hr₁' (by linarith)
    calc α r₁ = (r₁ / (1 + r₁)) * avg r₁ := rfl
      _ ≤ (r₁ / (1 + r₁)) * avg r₂ := mul_le_mul_of_nonneg_left (havg_mono hr₁ hr₂ hlt.le) hfrac_nn
      _ < (r₂ / (1 + r₂)) * avg r₂ := mul_lt_mul_of_pos_right hfrac hpos_avg
      _ = α r₂ := rfl
  refine ⟨α, ⟨hα_cont, hα0, hα_strict⟩, fun r hr ↦ ?_, fun htop ↦ ?_⟩
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [hα0]; exact hf0
    · have hfrac_le : r / (1 + r) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have havg_nn : 0 ≤ avg r := (hf_pos _ (half_pos hr_pos)).le.trans (havg_bounds hr_pos).1
      calc α r = (r / (1 + r)) * avg r := rfl
        _ ≤ 1 * avg r := mul_le_mul_of_nonneg_right hfrac_le havg_nn
        _ = avg r := one_mul _
        _ ≤ f r := (havg_bounds hr_pos).2
  · refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp htop (2 * max B 1)
    refine ⟨max (2 * M) 1, fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
    have hrM : M ≤ r / 2 := by linarith [(le_max_left _ _).trans hr]
    have h12 : (1 / 2 : ℝ) ≤ r / (1 + r) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have havg_ge : 2 * max B 1 ≤ avg r := (hM (r / 2) hrM).trans (havg_bounds (by linarith)).1
    have hpos_avg : 0 ≤ avg r := by linarith [le_max_right B 1]
    calc B ≤ max B 1 := le_max_left B 1
      _ = (1 / 2 : ℝ) * (2 * max B 1) := by ring
      _ ≤ (r / (1 + r)) * avg r := by gcongr

end MonotoneSmoothing

/-! ### 2. Class-$\mathcal{K}$ and $\mathcal{K}_\infty$ Sandwich Bounds (Khalil Lemma 4.3) -/

section SandwichBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

omit [NormedSpace ℝ E] in
/-- Any continuous function `V : E → ℝ` vanishing at `0` on a proper real normed group is bounded
above by `α₂ ‖x‖` for some `ODE.IsClassKInf α₂`. -/
theorem exists_isClassKInf_ge_of_continuous {V : E → ℝ} (hV_cont : Continuous V)
    (hV0 : V 0 = 0) :
    ∃ α₂ : ℝ → ℝ, IsClassKInf α₂ ∧ ∀ x : E, V x ≤ α₂ ‖x‖ := by
  let f : ℝ → ℝ := fun r ↦ sSup ((fun x : E ↦ V x) '' closedBall (0 : E) r)
  have hcb_ne : ∀ {r : ℝ}, 0 ≤ r → (closedBall (0 : E) r).Nonempty := fun hr ↦
    ⟨0, mem_closedBall_self hr⟩
  have hbdd : ∀ {r : ℝ}, BddAbove ((fun x : E ↦ V x) '' closedBall (0 : E) r) := fun {r} ↦
    ((isCompact_closedBall (0 : E) r).image hV_cont).bddAbove
  have hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r := fun r hr ↦ by
    have h0mem : (0 : ℝ) ∈ (fun x : E ↦ V x) '' closedBall (0 : E) r :=
      ⟨0, mem_closedBall_self hr, hV0⟩
    exact le_csSup hbdd h0mem
  have hf_mono : MonotoneOn f (Ici 0) := fun r₁ hr₁ r₂ _ hle ↦
    csSup_le_csSup hbdd ((hcb_ne hr₁).image V) (image_mono (closedBall_subset_closedBall hle))
  have hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp (hV_cont.continuousAt (x := (0 : E))) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
    have hr_pos : 0 < r := mem_Ioi.mp hr
    have hr_lt : r < δ := by
      have : |r - 0| < δ := by simpa [Real.dist_eq] using hdist
      rwa [sub_zero, abs_of_pos hr_pos] at this
    have hle : f r ≤ ε / 2 := csSup_le ((hcb_ne hr_pos.le).image V) <| by
      rintro _ ⟨x, hx, rfl⟩
      have hVx : dist (V x) (V 0) < ε / 2 :=
        hball (by simpa [dist_zero_right] using (mem_closedBall_zero_iff.mp hx).trans_lt hr_lt)
      rw [hV0, Real.dist_eq, sub_zero] at hVx
      exact (le_abs_self (V x)).trans hVx.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg r hr_pos.le)]
    exact hle.trans_lt (half_lt_self hε)
  obtain ⟨α₂, hα₂, hle⟩ := isClassKInf_of_monotone_tendsto_zero hf_nonneg hf_mono hf_zero
  refine ⟨α₂, hα₂, fun x ↦ ?_⟩
  have hx_le : V x ≤ f ‖x‖ :=
    le_csSup hbdd ⟨x, mem_closedBall_zero_iff.mpr le_rfl, rfl⟩
  exact hx_le.trans (hle ‖x‖ (norm_nonneg x))

/-- Any continuous positive-definite function `V : E → ℝ` (`PaperLib.ODE.IsLyapunovPosDef V`)
on a proper real normed space admits an `ODE.IsClassK` lower bound `α₁ ‖x‖ ≤ V x` on any
closed ball `closedBall 0 R` (`0 ≤ R`). -/
theorem exists_isClassK_le_of_isLyapunovPosDef {V : E → ℝ} (hV_cont : Continuous V)
    (hV_pd : IsLyapunovPosDef V) {R : ℝ} (hR : 0 ≤ R) :
    ∃ α₁ : ℝ → ℝ, IsClassK α₁ ∧ ∀ x ∈ closedBall (0 : E) R, α₁ ‖x‖ ≤ V x := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · refine ⟨id, isClassK_id, fun x hx ↦ ?_⟩
    rw [closedBall_zero, mem_singleton_iff] at hx
    simp [hx, hV_pd.1]
  by_cases hnt : Nontrivial E
  · obtain ⟨e, he0⟩ := exists_ne (0 : E)
    have he_norm : 0 < ‖e‖ := norm_pos_iff.mpr he0
    let S : ℝ → Set E := fun r ↦ {x : E | min r R ≤ ‖x‖ ∧ ‖x‖ ≤ R}
    let f : ℝ → ℝ := fun r ↦ if r ≤ R then sInf (V '' S r) else sInf (V '' S R) + (r - R)
    have hS_ne : ∀ {r : ℝ}, 0 ≤ r → r ≤ R → (S r).Nonempty := fun {r} hr hrR ↦ by
      refine ⟨(r / ‖e‖) • e, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr he_norm.le),
          div_mul_cancel₀ r he_norm.ne']
        exact min_le_left r R
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr he_norm.le),
          div_mul_cancel₀ r he_norm.ne']
        exact hrR
    have hS_comp : ∀ r : ℝ, IsCompact (S r) := fun r ↦
      (isCompact_closedBall (0 : E) R).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        fun x hx ↦ mem_closedBall_zero_iff.mpr hx.2
    have hbdd_below : ∀ r : ℝ, BddBelow (V '' S r) := fun _ ↦
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hV_pd.nonneg y⟩
    have hf0 : 0 ≤ f 0 := by
      simp only [f, hR, ↓reduceIte]
      exact le_csInf ((hS_ne le_rfl hR).image V) fun _ ⟨y, _, hy⟩ ↦ hy ▸ hV_pd.nonneg y
    have hf_pos : ∀ r, 0 < r → 0 < f r := fun r hr ↦ by
      by_cases hrR : r ≤ R
      · simp only [f, hrR, ↓reduceIte]
        obtain ⟨x₀, hx₀, hmin⟩ := (hS_comp r).exists_isMinOn (hS_ne hr.le hrR) hV_cont.continuousOn
        have hx₀_ne : x₀ ≠ 0 := norm_pos_iff.mp ((lt_min hr (hr.trans_le hrR)).trans_le hx₀.1)
        have hle : V x₀ ≤ sInf (V '' S r) := le_csInf ((hS_ne hr.le hrR).image V)
          (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy)
        exact (hV_pd.2 x₀ hx₀_ne).trans_le hle
      · simp only [f, hrR, ↓reduceIte]
        have hnonneg : 0 ≤ sInf (V '' S R) :=
          le_csInf ((hS_ne hR le_rfl).image V) fun _ ⟨y, _, hy⟩ ↦ hy ▸ hV_pd.nonneg y
        linarith [not_le.mp hrR]
    have hf_mono : MonotoneOn f (Ici 0) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
      by_cases h1 : r₁ ≤ R <;> by_cases h2 : r₂ ≤ R
      · simp only [f, h1, h2, ↓reduceIte]
        exact csInf_le_csInf (hbdd_below r₁) ((hS_ne hr₂ h2).image V)
          (image_mono fun x hx ↦ ⟨(min_le_min hle le_rfl).trans hx.1, hx.2⟩)
      · simp only [f, h1, h2, ↓reduceIte]
        have hleR : sInf (V '' S r₁) ≤ sInf (V '' S R) :=
          csInf_le_csInf (hbdd_below r₁) ((hS_ne hR le_rfl).image V)
            (image_mono fun x hx ↦ ⟨(min_le_min h1 le_rfl).trans hx.1, hx.2⟩)
        linarith [not_le.mp h2]
      · exfalso; exact h1 (hle.trans h2)
      · simp only [f, h1, h2, ↓reduceIte]; linarith
    have hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.continuousAt_iff.mp (hV_cont.continuousAt (x := (0 : E))) (ε / 2) (half_pos hε)
      refine ⟨min δ R, lt_min hδ hR_pos, fun r hr hdist ↦ ?_⟩
      have hr_pos : 0 < r := mem_Ioi.mp hr
      have hr_lt : r < min δ R := by
        have : |r - 0| < min δ R := by simpa [Real.dist_eq] using hdist
        rwa [sub_zero, abs_of_pos hr_pos] at this
      have hrR : r ≤ R := (hr_lt.trans_le (min_le_right _ _)).le
      have hf_le_val : f r ≤ ε / 2 := by
        simp only [f, hrR, ↓reduceIte]
        let x := (r / ‖e‖) • e
        have hx_norm : ‖x‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le he_norm.le),
            div_mul_cancel₀ r he_norm.ne']
        have hx_mem : x ∈ S r := ⟨hx_norm ▸ min_le_left r R, hx_norm ▸ hrR⟩
        have hx_lt : dist x 0 < δ := by
          rw [dist_zero_right, hx_norm]; exact hr_lt.trans_le (min_le_left _ _)
        have hVx := hball hx_lt
        rw [hV_pd.1, Real.dist_eq, sub_zero] at hVx
        exact (csInf_le (hbdd_below r) ⟨x, hx_mem, rfl⟩).trans ((le_abs_self (V x)).trans hVx.le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_pos r hr_pos).le]
      exact hf_le_val.trans_lt (half_lt_self hε)
    obtain ⟨α₁, hα₁, hα₁_le, _⟩ :=
      isClassK_le_of_monotone_pos_tendsto_zero hf0 hf_pos hf_mono hf_zero
    refine ⟨α₁, hα₁, fun x hx ↦ ?_⟩
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    refine (hα₁_le ‖x‖ (norm_nonneg x)).trans ?_
    simp only [f, hxR, ↓reduceIte]
    exact csInf_le (hbdd_below ‖x‖) ⟨x, ⟨min_le_left _ _, hxR⟩, rfl⟩
  · refine ⟨id, isClassK_id, fun x _ ↦ ?_⟩
    have : x = 0 := not_nontrivial_iff_subsingleton.mp hnt |>.elim x 0
    simp [this, hV_pd.1]

/-- **Khalil Lemma 4.3 (Global $\mathcal{K}_\infty$ lower bound)**: any continuous,
positive-definite, radially unbounded function `V : E → ℝ` on a proper real normed space admits an
`ODE.IsClassKInf` lower bound `α₁ ‖x‖ ≤ V x` for all `x : E`. -/
theorem exists_isClassKInf_le_of_isRadiallyUnbounded {V : E → ℝ} (hV_cont : Continuous V)
    (hV_pd : IsLyapunovPosDef V) (hV_rad : IsRadiallyUnbounded V) :
    ∃ α₁ : ℝ → ℝ, IsClassKInf α₁ ∧ ∀ x : E, α₁ ‖x‖ ≤ V x := by
  by_cases hnt : Nontrivial E
  · obtain ⟨e, he0⟩ := exists_ne (0 : E)
    have he_norm : 0 < ‖e‖ := norm_pos_iff.mpr he0
    let S : ℝ → Set E := fun r ↦ {x : E | r ≤ ‖x‖}
    let f : ℝ → ℝ := fun r ↦ sInf (V '' S r)
    have hS_ne : ∀ {r : ℝ}, 0 ≤ r → (S r).Nonempty := fun {r} hr ↦
      ⟨(r / ‖e‖) • e, by
        change r ≤ ‖(r / ‖e‖) • e‖
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr he_norm.le),
          div_mul_cancel₀ r he_norm.ne']⟩
    have hbdd_below : ∀ r : ℝ, BddBelow (V '' S r) := fun _ ↦
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hV_pd.nonneg y⟩
    have hf0 : 0 ≤ f 0 :=
      le_csInf ((hS_ne le_rfl).image V) fun _ ⟨y, _, hy⟩ ↦ hy ▸ hV_pd.nonneg y
    have hf_pos : ∀ r, 0 < r → 0 < f r := fun r hr ↦ by
      obtain ⟨R₀, hR₀_pos, hR₀⟩ := hV_rad 1
      let R : ℝ := max (r + 1) R₀
      have hrR : r < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      let A : Set E := {x : E | r ≤ ‖x‖ ∧ ‖x‖ ≤ R}
      have hA_comp : IsCompact A :=
        (isCompact_closedBall (0 : E) R).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const))
          fun x hx ↦ mem_closedBall_zero_iff.mpr hx.2
      have hA_ne : A.Nonempty := ⟨(r / ‖e‖) • e, by
        have hnr : ‖(r / ‖e‖) • e‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le he_norm.le),
            div_mul_cancel₀ r he_norm.ne']
        exact ⟨hnr.ge, hnr.le.trans hrR.le⟩⟩
      obtain ⟨x₀, hx₀A, hmin⟩ := hA_comp.exists_isMinOn hA_ne hV_cont.continuousOn
      have hx₀_ne : x₀ ≠ 0 := norm_pos_iff.mp (hr.trans_le hx₀A.1)
      have hc_pos : 0 < min (V x₀) 1 := lt_min (hV_pd.2 x₀ hx₀_ne) zero_lt_one
      refine hc_pos.trans_le (le_csInf ((hS_ne hr.le).image V) fun y hy ↦ ?_)
      rcases hy with ⟨x, hxS, rfl⟩
      by_cases hxR : ‖x‖ ≤ R
      · exact (min_le_left _ _).trans (hmin ⟨hxS, hxR⟩)
      · exact (min_le_right _ _).trans (hR₀ x ((le_max_right _ _).trans (not_le.mp hxR).le))
    have hf_mono : MonotoneOn f (Ici 0) := fun r₁ _ r₂ hr₂ hle ↦
      csInf_le_csInf (hbdd_below r₁) ((hS_ne hr₂).image V)
        (image_mono fun _ hx ↦ hle.trans hx)
    have hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.continuousAt_iff.mp (hV_cont.continuousAt (x := (0 : E))) (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      have hr_pos : 0 < r := mem_Ioi.mp hr
      have hr_lt : r < δ := by
        have : |r - 0| < δ := by simpa [Real.dist_eq] using hdist
        rwa [sub_zero, abs_of_pos hr_pos] at this
      let x := (r / ‖e‖) • e
      have hx_norm : ‖x‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le he_norm.le),
          div_mul_cancel₀ r he_norm.ne']
      have hVx := hball (by rw [dist_zero_right, hx_norm]; exact hr_lt)
      rw [hV_pd.1, Real.dist_eq, sub_zero] at hVx
      have hf_le : f r ≤ ε / 2 :=
        (csInf_le (hbdd_below r) ⟨x, hx_norm.ge, rfl⟩).trans ((le_abs_self (V x)).trans hVx.le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_pos r hr_pos).le]
      exact hf_le.trans_lt (half_lt_self hε)
    have hf_top : Tendsto f atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨R₀, hR₀_pos, hR₀⟩ := hV_rad B
      exact ⟨R₀, fun r hr ↦ le_csInf ((hS_ne (hR₀_pos.le.trans hr)).image V)
        fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hR₀ x (hr.trans hx)⟩
    obtain ⟨α₁, hα₁, hα₁_le, hα₁_top⟩ :=
      isClassK_le_of_monotone_pos_tendsto_zero hf0 hf_pos hf_mono hf_zero
    exact ⟨α₁, ⟨hα₁, hα₁_top hf_top⟩, fun x ↦
      (hα₁_le ‖x‖ (norm_nonneg x)).trans
        (csInf_le (hbdd_below ‖x‖) ⟨x, (le_rfl : ‖x‖ ≤ ‖x‖), rfl⟩)⟩
  · refine ⟨id, isClassKInf_id, fun x ↦ ?_⟩
    have : x = 0 := not_nontrivial_iff_subsingleton.mp hnt |>.elim x 0
    simp [this, hV_pd.1]

/-- **Khalil Lemma 4.3 (Full $\mathcal{K}_\infty$ sandwich)**: every continuous, positive-definite,
radially unbounded function `V : E → ℝ` on a proper real normed space is sandwiched between two
`ODE.IsClassKInf` functions `α₁ ‖x‖ ≤ V x ≤ α₂ ‖x‖`. -/
theorem exists_isClassKInf_sandwich_of_isRadiallyUnbounded {V : E → ℝ} (hV_cont : Continuous V)
    (hV_pd : IsLyapunovPosDef V) (hV_rad : IsRadiallyUnbounded V) :
    ∃ α₁ α₂ : ℝ → ℝ, IsClassKInf α₁ ∧ IsClassKInf α₂ ∧ ∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖ := by
  obtain ⟨α₁, hα₁, h1⟩ := exists_isClassKInf_le_of_isRadiallyUnbounded hV_cont hV_pd hV_rad
  obtain ⟨α₂, hα₂, h2⟩ := exists_isClassKInf_ge_of_continuous hV_cont hV_pd.1
  exact ⟨α₁, α₂, hα₁, hα₂, fun x ↦ ⟨h1 x, h2 x⟩⟩

end SandwichBounds

/-! ### 3. $\mathcal{K}_\infty$ Closure and $\mathcal{KL}$ Comparison Lemma (Khalil Lemma 4.4) -/

section ClassKLComparison

/-- Pointwise minimum with the identity `r ↦ min (ρ r) r` preserves `ODE.IsClassKInf`. -/
theorem isClassKInf_min_id {ρ : ℝ → ℝ} (hρ : IsClassKInf ρ) :
    IsClassKInf (fun r ↦ min (ρ r) r) := by
  refine ⟨⟨hρ.isClassK.continuousOn.inf continuousOn_id,
    ?_, fun a ha b _ hab ↦ ?_⟩, ?_⟩
  · simp [hρ.isClassK.map_zero]
  · exact lt_min (min_lt_iff.mpr (Or.inl (hρ.isClassK.strictMonoOn ha (ha.trans hab.le) hab)))
      (min_lt_iff.mpr (Or.inr hab))
  · exact tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hρ.tendsto_atTop B
      exact ⟨max M B, fun r hr ↦ le_min (hM r ((le_max_left M B).trans hr))
        ((le_max_right M B).trans hr)⟩

/-- Scaling and composition with the inverse `Dynamics.invClassKInf` preserves `ODE.IsClassKInf`. -/
theorem isClassKInf_comp_invClassKInf {c : ℝ} (hc : 0 < c) {α₂ α₄ : ℝ → ℝ}
    (hα₂ : IsClassKInf α₂) (hα₄ : IsClassKInf α₄) :
    IsClassKInf (fun r ↦ c * α₄ (Dynamics.invClassKInf α₂ hα₂ r)) :=
  (hα₄.comp (Dynamics.isClassKInf_invClassKInf hα₂)).const_mul hc

private lemma bihariPrimitive_min_id_tendsto_atTop {ρ : ℝ → ℝ} (hρ : IsClassKInf ρ) :
    Tendsto (bihariPrimitive (fun r ↦ min (ρ r) r) 1) atTop atTop := by
  let ω : ℝ → ℝ := fun r ↦ min (ρ r) r
  have hω : IsClassKInf ω := isClassKInf_min_id hρ
  refine tendsto_atTop_atTop.mpr fun B ↦ ⟨max (Real.exp B) 1, fun u hu ↦ ?_⟩
  have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
  have huB : Real.exp B ≤ u := (le_max_left _ _).trans hu
  have hle_log : B ≤ Real.log u := by
    calc B = Real.log (Real.exp B) := (Real.log_exp B).symm
      _ ≤ Real.log u := Real.log_le_log (Real.exp_pos B) huB
  have hlog_eq : Real.log u = ∫ σ in (1 : ℝ)..u, σ⁻¹ := by
    rw [integral_inv_of_pos zero_lt_one (lt_of_lt_of_le zero_lt_one hu1), div_one]
  refine hle_log.trans (hlog_eq.trans_le ?_)
  rw [bihariPrimitive_def]
  have hi1 : IntervalIntegrable (fun σ : ℝ ↦ σ⁻¹) volume 1 u :=
    (continuousOn_id.inv₀ fun σ hσ ↦ by
      rw [uIcc_of_le hu1] at hσ
      change σ ≠ 0
      linarith [hσ.1]).intervalIntegrable
  have hi2 : IntervalIntegrable (fun σ : ℝ ↦ (ω σ)⁻¹) volume 1 u :=
    (hω.isClassK.continuousOn.mono (by
      rw [uIcc_of_le hu1]; exact fun _ hx ↦ zero_le_one.trans hx.1) |>.inv₀ fun σ hσ ↦ by
      rw [uIcc_of_le hu1] at hσ
      exact (hω.isClassK.pos (lt_of_lt_of_le zero_lt_one hσ.1)).ne').intervalIntegrable
  refine integral_mono_on hu1 hi1 hi2 fun σ hσ ↦ ?_
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ.1
  exact inv_anti₀ (hω.isClassK.pos hσ_pos) (min_le_right (ρ σ) σ)

private lemma bihariPrimitive_min_id_tendsto_nhdsGT_zero {ρ : ℝ → ℝ} (hρ : IsClassKInf ρ) :
    Tendsto (bihariPrimitive (fun r ↦ min (ρ r) r) 1) (𝓝[>] 0) atBot := by
  let ω : ℝ → ℝ := fun r ↦ min (ρ r) r
  have hω : IsClassKInf ω := isClassKInf_min_id hρ
  refine tendsto_atBot.mpr fun B ↦ ?_
  refine mem_nhdsWithin.mpr ⟨Iio (min (Real.exp B) 1), isOpen_Iio,
    lt_min (Real.exp_pos B) zero_lt_one, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := mem_Ioi.mp hu.2
  have hu1 : u ≤ 1 := (mem_Iio.mp hu.1).le.trans (min_le_right _ _)
  have huB : u ≤ Real.exp B := (mem_Iio.mp hu.1).le.trans (min_le_left _ _)
  have hlog_le : Real.log u ≤ B := by
    calc Real.log u ≤ Real.log (Real.exp B) := Real.log_le_log hu_pos huB
      _ = B := Real.log_exp B
  have hlog_eq : -Real.log u = ∫ σ in u..1, σ⁻¹ := by
    rw [integral_inv_of_pos hu_pos (hu_pos.trans_le hu1), one_div, Real.log_inv]
  have hswap : bihariPrimitive ω 1 u = -∫ σ in u..1, (ω σ)⁻¹ := by
    rw [bihariPrimitive_def, integral_symm]
  have hi1 : IntervalIntegrable (fun σ : ℝ ↦ σ⁻¹) volume u 1 :=
    (continuousOn_id.inv₀ fun σ hσ ↦ by
      rw [uIcc_of_le hu1] at hσ
      change σ ≠ 0
      linarith [hσ.1]).intervalIntegrable
  have hi2 : IntervalIntegrable (fun σ : ℝ ↦ (ω σ)⁻¹) volume u 1 :=
    (hω.isClassK.continuousOn.mono (by
      rw [uIcc_of_le hu1]; exact fun _ hx ↦ hu_pos.le.trans hx.1) |>.inv₀ fun σ hσ ↦ by
      rw [uIcc_of_le hu1] at hσ
      exact (hω.isClassK.pos (hu_pos.trans_le hσ.1)).ne').intervalIntegrable
  have hint_le : ∫ σ in u..1, σ⁻¹ ≤ ∫ σ in u..1, (ω σ)⁻¹ :=
    integral_mono_on hu1 hi1 hi2 fun σ hσ ↦
      inv_anti₀ (hω.isClassK.pos (hu_pos.trans_le hσ.1)) (min_le_right (ρ σ) σ)
  change bihariPrimitive ω 1 u ≤ B
  rw [hswap]
  linarith

private lemma bihariPrimitive_min_id_surjOn {ρ : ℝ → ℝ} (hρ : IsClassKInf ρ) (y : ℝ) :
    ∃ u ∈ Ioi (0 : ℝ), bihariPrimitive (fun r ↦ min (ρ r) r) 1 u = y := by
  let ω : ℝ → ℝ := fun r ↦ min (ρ r) r
  let G := bihariPrimitive ω 1
  have hω : IsClassKInf ω := isClassKInf_min_id hρ
  have hu₁' : ∃ x : ℝ, 0 < x ∧ G x ≤ y := by
    obtain ⟨U, hU_open, h0U, hU_sub⟩ := mem_nhdsWithin.mp
      (Filter.Tendsto.eventually_le_atBot (bihariPrimitive_min_id_tendsto_nhdsGT_zero hρ) y)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
    let x := min (δ / 2) 1
    have hx_pos : 0 < x := lt_min (half_pos hδ_pos) zero_lt_one
    have hx_dist : x ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    exact ⟨x, hx_pos, hU_sub ⟨hball hx_dist, hx_pos⟩⟩
  obtain ⟨u₁, hu₁_pos, hu₁_le⟩ := hu₁'
  obtain ⟨u₂, hu₂⟩ := eventually_atTop.mp
    ((bihariPrimitive_min_id_tendsto_atTop hρ).eventually_ge_atTop y)
  let a := min u₁ 1
  let b := max u₂ 1
  have ha_pos : 0 < a := lt_min hu₁_pos zero_lt_one
  have hab : a ≤ b := (min_le_right _ _).trans (le_max_right _ _)
  have hG_strict := strictMonoOn_bihariPrimitive (ω := ω) zero_lt_one
    (hω.isClassK.continuousOn.mono Ioi_subset_Ici_self) fun _ hs ↦ hω.isClassK.pos hs
  have hGa : G a ≤ y := (hG_strict.monotoneOn ha_pos hu₁_pos (min_le_left _ _)).trans hu₁_le
  have hGb : y ≤ G b := hu₂ b (le_max_left _ _)
  have hG_cont : ContinuousOn G (Icc a b) := fun z hz ↦
    (hasDerivAt_bihariPrimitive zero_lt_one (ha_pos.trans_le hz.1)
      (hω.isClassK.continuousOn.mono Ioi_subset_Ici_self)
      fun _ hs ↦ hω.isClassK.pos hs).continuousAt.continuousWithinAt
  obtain ⟨u, hu, hGu⟩ := intermediate_value_Icc hab hG_cont ⟨hGa, hGb⟩
  exact ⟨u, ha_pos.trans_le hu.1, hGu⟩

/-- Comparison kernel `classKComparisonBeta ρ r t` associated with a class-$\mathcal{K}_\infty$
rate `ρ`: equals `0` for `r ≤ 0`, and `G⁻¹ (G r - t)` for `r > 0`, where
`G(u) = ∫₁^u (min (ρ σ) σ)⁻¹ dσ` is a global bijection `(0, ∞) ≃ ℝ`. -/
noncomputable def classKComparisonBeta (ρ : ℝ → ℝ) (r t : ℝ) : ℝ :=
  if r ≤ 0 then 0 else Function.invFunOn (bihariPrimitive (fun s ↦ min (ρ s) s) 1) (Ioi 0)
    (bihariPrimitive (fun s ↦ min (ρ s) s) 1 r - t)

/-- Definitional unfolding of `ODE.classKComparisonBeta`. -/
theorem classKComparisonBeta_def (ρ : ℝ → ℝ) (r t : ℝ) :
    classKComparisonBeta ρ r t =
      if r ≤ 0 then 0 else Function.invFunOn (bihariPrimitive (fun s ↦ min (ρ s) s) 1) (Ioi 0)
        (bihariPrimitive (fun s ↦ min (ρ s) s) 1 r - t) :=
  classKComparisonBeta.eq_def ρ r t

@[simp, grind =]
lemma classKComparisonBeta_zero_left (ρ : ℝ → ℝ) (t : ℝ) :
    classKComparisonBeta ρ 0 t = 0 := by simp [classKComparisonBeta_def]

private noncomputable def classKComparisonGinv (ρ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Function.invFunOn (bihariPrimitive (fun s ↦ min (ρ s) s) 1) (Ioi 0) y

private lemma classKComparisonGinv_mem {ρ : ℝ → ℝ} (hρ : IsClassKInf ρ) (y : ℝ) :
    0 < classKComparisonGinv ρ y :=
  Function.invFunOn_mem (bihariPrimitive_min_id_surjOn hρ y)

private lemma bihariPrimitive_classKComparisonGinv {ρ : ℝ → ℝ} (hρ : IsClassKInf ρ) (y : ℝ) :
    bihariPrimitive (fun s ↦ min (ρ s) s) 1 (classKComparisonGinv ρ y) = y :=
  Function.invFunOn_eq (bihariPrimitive_min_id_surjOn hρ y)

private lemma classKComparisonGinv_bihariPrimitive {ρ : ℝ → ℝ} (hρ : IsClassKInf ρ) {u : ℝ}
    (hu : 0 < u) :
    classKComparisonGinv ρ (bihariPrimitive (fun s ↦ min (ρ s) s) 1 u) = u := by
  have hω : IsClassKInf (fun r ↦ min (ρ r) r) := isClassKInf_min_id hρ
  have hG_strict := strictMonoOn_bihariPrimitive (ω := fun r ↦ min (ρ r) r) zero_lt_one
    (hω.isClassK.continuousOn.mono Ioi_subset_Ici_self) fun _ hs ↦ hω.isClassK.pos hs
  exact hG_strict.injOn (classKComparisonGinv_mem hρ _) hu
    (bihariPrimitive_classKComparisonGinv hρ _)

private lemma classKComparisonGinv_strictMono {ρ : ℝ → ℝ} (hρ : IsClassKInf ρ) :
    StrictMono (classKComparisonGinv ρ) := fun y₁ y₂ hlt ↦ by
  have hω : IsClassKInf (fun r ↦ min (ρ r) r) := isClassKInf_min_id hρ
  have hG_strict := strictMonoOn_bihariPrimitive (ω := fun r ↦ min (ρ r) r) zero_lt_one
    (hω.isClassK.continuousOn.mono Ioi_subset_Ici_self) fun _ hs ↦ hω.isClassK.pos hs
  by_contra hnot
  have hmono := hG_strict.monotoneOn (classKComparisonGinv_mem hρ y₂)
    (classKComparisonGinv_mem hρ y₁) (not_lt.mp hnot)
  rw [bihariPrimitive_classKComparisonGinv hρ y₂,
    bihariPrimitive_classKComparisonGinv hρ y₁] at hmono
  linarith

private lemma classKComparisonGinv_tendsto_atBot {ρ : ℝ → ℝ} (hρ : IsClassKInf ρ) :
    Tendsto (classKComparisonGinv ρ) atBot (𝓝 0) :=
  tendsto_nhds.mpr fun s hs hs0 ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs 0 hs0
    refine eventually_atBot.mpr
      ⟨bihariPrimitive (fun r ↦ min (ρ r) r) 1 (ε / 2), fun y hy ↦ hball ?_⟩
    have hle : classKComparisonGinv ρ y ≤ ε / 2 :=
      ((classKComparisonGinv_strictMono hρ).monotone hy).trans
        (classKComparisonGinv_bihariPrimitive hρ (half_pos hε)).le
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (classKComparisonGinv_mem hρ y)]
    exact hle.trans_lt (half_lt_self hε)

private lemma classKComparisonGinv_continuous {ρ : ℝ → ℝ} (hρ : IsClassKInf ρ) :
    Continuous (classKComparisonGinv ρ) := by
  have hω : IsClassKInf (fun r ↦ min (ρ r) r) := isClassKInf_min_id hρ
  have hG_strict := strictMonoOn_bihariPrimitive (ω := fun r ↦ min (ρ r) r) zero_lt_one
    (hω.isClassK.continuousOn.mono Ioi_subset_Ici_self) fun _ hs ↦ hω.isClassK.pos hs
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let G := bihariPrimitive (fun r ↦ min (ρ r) r) 1
  let Ginv := classKComparisonGinv ρ
  let a := max (Ginv y₀ - ε / 2) (Ginv y₀ / 2)
  let b := Ginv y₀ + ε / 2
  have ha_pos : 0 < a := lt_max_of_lt_right (half_pos (classKComparisonGinv_mem hρ y₀))
  have ha_lt : a < Ginv y₀ := max_lt (by linarith) (half_lt_self (classKComparisonGinv_mem hρ y₀))
  have hb_gt : Ginv y₀ < b := by dsimp only [b]; linarith
  have hb_pos : 0 < b := ha_pos.trans (ha_lt.trans hb_gt)
  have hGa : G a < y₀ := by
    dsimp only [G, Ginv]
    rw [← bihariPrimitive_classKComparisonGinv hρ y₀]
    exact hG_strict ha_pos (classKComparisonGinv_mem hρ y₀) ha_lt
  have hGb : y₀ < G b := by
    dsimp only [G, Ginv]
    rw [← bihariPrimitive_classKComparisonGinv hρ y₀]
    exact hG_strict (classKComparisonGinv_mem hρ y₀) hb_pos hb_gt
  refine ⟨min (y₀ - G a) (G b - y₀), lt_min (sub_pos.mpr hGa) (sub_pos.mpr hGb), fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy
  have hy_lo : G a < y := by linarith [min_le_left (y₀ - G a) (G b - y₀)]
  have hy_hi : y < G b := by linarith [min_le_right (y₀ - G a) (G b - y₀)]
  have ha_lt_y : a < Ginv y := by
    dsimp only [Ginv]
    rw [← classKComparisonGinv_bihariPrimitive hρ ha_pos]
    exact classKComparisonGinv_strictMono hρ hy_lo
  have hy_lt_b : Ginv y < b := by
    dsimp only [Ginv]
    rw [← classKComparisonGinv_bihariPrimitive hρ hb_pos]
    exact classKComparisonGinv_strictMono hρ hy_hi
  rw [Real.dist_eq, abs_lt]
  have h1 : Ginv y₀ - ε / 2 ≤ a := le_max_left _ _
  dsimp only [b, Ginv] at hy_lt_b h1 ⊢
  exact ⟨by linarith, by linarith⟩

/-- For every `ODE.IsClassKInf ρ`, `ODE.classKComparisonBeta ρ` belongs to `ODE.IsClassKL`. -/
theorem isClassKL_classKComparisonBeta {ρ : ℝ → ℝ} (hρ : IsClassKInf ρ) :
    IsClassKL (classKComparisonBeta ρ) := by
  let ω : ℝ → ℝ := fun r ↦ min (ρ r) r
  let G : ℝ → ℝ := bihariPrimitive ω 1
  let Ginv : ℝ → ℝ := classKComparisonGinv ρ
  have hω : IsClassKInf ω := isClassKInf_min_id hρ
  have hG_strict : StrictMonoOn G (Ioi 0) := strictMonoOn_bihariPrimitive zero_lt_one
    (hω.isClassK.continuousOn.mono Ioi_subset_Ici_self) fun _ hs ↦ hω.isClassK.pos hs
  have hG_cont : ContinuousOn G (Ioi 0) := fun z hz ↦
    (hasDerivAt_bihariPrimitive zero_lt_one hz
      (hω.isClassK.continuousOn.mono Ioi_subset_Ici_self)
      fun _ hs ↦ hω.isClassK.pos hs).continuousAt.continuousWithinAt
  have hGinv_strict : StrictMono Ginv := classKComparisonGinv_strictMono hρ
  have hGinv_cont : Continuous Ginv := classKComparisonGinv_continuous hρ
  have hGinv_atBot : Tendsto Ginv atBot (𝓝 0) := classKComparisonGinv_tendsto_atBot hρ
  have hβ_pos : ∀ {r t : ℝ}, 0 < r → classKComparisonBeta ρ r t = Ginv (G r - t) := fun hr ↦ by
    dsimp only [G, Ginv, ω]
    rw [classKComparisonBeta_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hr h).elim,
      classKComparisonGinv]
  refine ⟨fun t _ ↦ ⟨?_, classKComparisonBeta_zero_left ρ t, fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_⟩,
    fun r hr ↦ ⟨fun t₁ _ t₂ _ hle ↦ ?_, ?_⟩⟩
  · intro r₀ hr₀
    rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
    · rw [ContinuousWithinAt, classKComparisonBeta_zero_left]
      have hG_at0 : Tendsto (fun r ↦ G r - t) (𝓝[>] 0) atBot :=
        ((bihariPrimitive_min_id_tendsto_nhdsGT_zero hρ).atBot_add tendsto_const_nhds).congr
          fun _ ↦ sub_eq_add_neg _ _
      have hlim : Tendsto (fun r ↦ classKComparisonBeta ρ r t) (𝓝[>] 0) (𝓝 0) :=
        (hGinv_atBot.comp hG_at0).congr'
          (eventually_nhdsWithin_of_forall fun r hr ↦ (hβ_pos (mem_Ioi.mp hr)).symm)
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
      intro ε hε; obtain ⟨δ, hδ, hball⟩ := hlim ε hε
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simpa [classKComparisonBeta_zero_left] using hε
      · exact hball hr_pos hdist
    · have hnbhd : Ioi 0 ∈ 𝓝[Ici 0] r₀ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀_pos)
      have hcont : ContinuousWithinAt (fun r ↦ Ginv (G r - t)) (Ioi 0) r₀ :=
        hGinv_cont.continuousAt.comp_continuousWithinAt
          ((hG_cont r₀ hr₀_pos).sub continuousWithinAt_const)
      exact (hcont.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun _ hr ↦ hβ_pos hr)
        (hβ_pos hr₀_pos)).mono_of_mem_nhdsWithin hnbhd
  · dsimp only
    rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · rw [classKComparisonBeta_zero_left, hβ_pos hlt]
      exact classKComparisonGinv_mem hρ _
    · rw [hβ_pos hr₁_pos, hβ_pos (hr₁_pos.trans hlt)]
      exact hGinv_strict (sub_lt_sub_right (hG_strict hr₁_pos (hr₁_pos.trans hlt) hlt) t)
  · dsimp only
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp [classKComparisonBeta_zero_left]
    · rw [hβ_pos hr_pos, hβ_pos hr_pos]
      exact hGinv_strict.monotone (sub_le_sub_left hle (G r))
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp only [classKComparisonBeta_zero_left]; exact tendsto_const_nhds
    · have hlim : Tendsto (fun t : ℝ ↦ G r - t) atTop atBot :=
        tendsto_atBot.mpr fun B ↦ eventually_atTop.mpr ⟨G r - B, fun t ht ↦ by linarith⟩
      exact (hGinv_atBot.comp hlim).congr fun t ↦ (hβ_pos hr_pos).symm

/-- **Khalil Lemma 4.4 / Sontag $\mathcal{KL}$ Comparison Theorem**: for any `ODE.IsClassKInf ρ`,
if `v : ℝ → ℝ` is continuous and nonnegative on `[0, ∞)` and satisfies `v'(t) ≤ -ρ (v t)` (in the
right-derivative sense) whenever `t ≥ 0` and `c ≤ v t` (`c ≥ 0`), then for all `t ≥ 0`,
`v t ≤ max (ODE.classKComparisonBeta ρ (v 0) t) c`. -/
theorem exists_isClassKL_of_hasDerivWithinAt_le_neg_isClassKInf {ρ : ℝ → ℝ} (hρ : IsClassKInf ρ) :
    ∃ β : ℝ → ℝ → ℝ, IsClassKL β ∧
      ∀ {c : ℝ} {v : ℝ → ℝ}, 0 ≤ c → ContinuousOn v (Ici 0) → (∀ t, 0 ≤ t → 0 ≤ v t) →
        (∀ t, 0 ≤ t → c ≤ v t → ∃ d : ℝ, HasDerivWithinAt v d (Ici t) t ∧ d ≤ -ρ (v t)) →
        ∀ t, 0 ≤ t → v t ≤ max (β (v 0) t) c := by
  refine ⟨classKComparisonBeta ρ, isClassKL_classKComparisonBeta hρ,
    fun {c} {v} hc hv_cont hv_nn hdec T hT ↦ ?_⟩
  let ω : ℝ → ℝ := fun r ↦ min (ρ r) r
  let G : ℝ → ℝ := bihariPrimitive ω 1
  let Ginv : ℝ → ℝ := classKComparisonGinv ρ
  have hω : IsClassKInf ω := isClassKInf_min_id hρ
  have hG_strict : StrictMonoOn G (Ioi 0) := strictMonoOn_bihariPrimitive zero_lt_one
    (hω.isClassK.continuousOn.mono Ioi_subset_Ici_self) fun _ hs ↦ hω.isClassK.pos hs
  have hGinv_cont : Continuous Ginv := classKComparisonGinv_continuous hρ
  have hβ_pos : ∀ {r t : ℝ}, 0 < r → classKComparisonBeta ρ r t = Ginv (G r - t) := fun hr ↦ by
    dsimp only [G, Ginv, ω]
    rw [classKComparisonBeta_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hr h).elim,
      classKComparisonGinv]
  have hβ_zero_right : ∀ {r : ℝ}, 0 ≤ r → classKComparisonBeta ρ r 0 = r := fun {r} hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp
    · rw [hβ_pos hr_pos, sub_zero]
      exact classKComparisonGinv_bihariPrimitive hρ hr_pos
  by_contra hnot
  have hlt_T : max (classKComparisonBeta ρ (v 0) T) c < v T := not_le.mp hnot
  let φ : ℝ → ℝ := fun s ↦ max (classKComparisonBeta ρ (v 0) s) c
  have hβ_cont : Continuous (fun s ↦ classKComparisonBeta ρ (v 0) s) := by
    rcases eq_or_lt_of_le (hv_nn 0 le_rfl) with h0 | h0_pos
    · rw [← h0]; simp only [classKComparisonBeta_zero_left]; exact continuous_const
    · have hcongr : (fun s ↦ classKComparisonBeta ρ (v 0) s) = fun s ↦ Ginv (G (v 0) - s) :=
        funext fun s ↦ hβ_pos h0_pos
      rw [hcongr]
      exact hGinv_cont.comp (continuous_const.sub continuous_id)
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (hβ_cont.max continuous_const).continuousOn
  have hv_cont_Icc : ContinuousOn v (Icc 0 T) := hv_cont.mono fun _ hx ↦ hx.1
  let S : Set ℝ := Icc 0 T ∩ (fun s ↦ v s - φ s) ⁻¹' Iic 0
  have h0S : 0 ∈ S := by
    refine ⟨⟨le_rfl, hT⟩, sub_nonpos.mpr ?_⟩
    change v 0 ≤ max (classKComparisonBeta ρ (v 0) 0) c
    rw [hβ_zero_right (hv_nn 0 le_rfl)]
    exact le_max_left _ _
  have hS_closed : IsClosed S :=
    (hv_cont_Icc.sub hφ_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨T, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀S : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have ht₀_lt_T : t₀ < T := lt_of_le_of_ne ht₀S.1.2 fun heq ↦ by
    have := sub_nonpos.mp ht₀S.2
    rw [heq] at this
    exact not_lt_of_ge this hlt_T
  have hgt : ∀ t ∈ Ioc t₀ T, φ t < v t := fun t ht ↦ by
    by_contra hle
    exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht₀S.1.1.trans ht.1.le, ht.2⟩,
      sub_nonpos.mpr (not_lt.mp hle)⟩) ht.1
  have hφ_le_v_t₀ : φ t₀ ≤ v t₀ := by
    have hle_tend : Tendsto (fun t ↦ v t - φ t) (𝓝[>] t₀) (𝓝 (v t₀ - φ t₀)) := by
      have hsub := (hv_cont_Icc.sub hφ_cont) t₀ ht₀S.1
      have hmem : Icc 0 T ∈ 𝓝[>] t₀ := Icc_mem_nhdsGT_of_mem ⟨ht₀S.1.1, ht₀_lt_T⟩
      exact hsub.mono_left (nhdsWithin_le_iff.mpr hmem)
    have hnonneg : 0 ≤ v t₀ - φ t₀ := ge_of_tendsto hle_tend <| by
      filter_upwards [Ioc_mem_nhdsGT ht₀_lt_T] with t ht
      exact sub_nonneg.mpr (hgt t ht).le
    linarith
  have hv_t₀ : v t₀ = φ t₀ := le_antisymm (sub_nonpos.mp ht₀S.2) hφ_le_v_t₀
  have hc_le_v : ∀ t ∈ Icc t₀ T, c ≤ v t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · rw [hv_t₀]; exact le_max_right _ _
    · exact (le_max_right _ _).trans (hgt t ⟨ht_gt, ht.2⟩).le
  by_cases hcase : classKComparisonBeta ρ (v 0) t₀ ≤ c
  · have hv_anti : AntitoneOn v (Icc t₀ T) := by
      refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc t₀ T)
        (hv_cont.mono fun _ (hx : _ ∈ Icc t₀ T) ↦ mem_Ici.mpr (ht₀S.1.1.trans hx.1))
        countable_empty fun t ht ↦ ?_
      obtain ⟨d, hd_deriv, hd_le⟩ :=
        hdec t (ht₀S.1.1.trans ht.1.1) (hc_le_v t ht.1)
      have hd_ioi : HasDerivWithinAt v d (Ioi t) t := hd_deriv.mono Ioi_subset_Ici_self
      rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hd_ioi).2]
      exact EReal.coe_nonpos.mpr (hd_le.trans (neg_nonpos.mpr
        (hρ.isClassK.nonneg (hv_nn t (ht₀S.1.1.trans ht.1.1)))))
    have hv_T_le : v T ≤ v t₀ := hv_anti (left_mem_Icc.mpr ht₀_lt_T.le)
      (right_mem_Icc.mpr ht₀_lt_T.le) ht₀_lt_T.le
    rw [hv_t₀] at hv_T_le
    have hφ_t₀_eq : φ t₀ = c := max_eq_right hcase
    rw [hφ_t₀_eq] at hv_T_le
    exact not_lt_of_ge (hv_T_le.trans (le_max_right _ _)) hlt_T
  · have hc_lt_β : c < classKComparisonBeta ρ (v 0) t₀ := not_le.mp hcase
    have hφ_t₀_eq : φ t₀ = classKComparisonBeta ρ (v 0) t₀ := max_eq_left hc_lt_β.le
    have hv_pos : ∀ t ∈ Icc t₀ T, 0 < v t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · rw [hv_t₀, hφ_t₀_eq]; exact lt_of_le_of_lt hc hc_lt_β
      · exact lt_of_le_of_lt (le_trans hc (le_max_right _ _)) (hgt t ⟨ht_gt, ht.2⟩)
    have hv0_pos : 0 < v 0 := by
      rcases eq_or_lt_of_le (hv_nn 0 le_rfl) with h0 | h0_pos
      · exfalso
        have hβ0 : classKComparisonBeta ρ (v 0) t₀ = 0 := by
          rw [← h0, classKComparisonBeta_zero_left]
        linarith
      · exact h0_pos
    let h : ℝ → ℝ := fun t ↦ G (v t) + t
    have hG_cont_pos : ContinuousOn G (Ioi 0) := fun z hz ↦
      (hasDerivAt_bihariPrimitive zero_lt_one hz
        (hω.isClassK.continuousOn.mono Ioi_subset_Ici_self)
        fun _ hs ↦ hω.isClassK.pos hs).continuousAt.continuousWithinAt
    have hh_cont : ContinuousOn h (Icc t₀ T) :=
      (ContinuousOn.comp hG_cont_pos
        (hv_cont.mono fun _ (hx : _ ∈ Icc t₀ T) ↦ mem_Ici.mpr (ht₀S.1.1.trans hx.1))
        fun t ht ↦ mem_Ioi.mpr (hv_pos t ht)).add continuousOn_id
    have hh_anti : AntitoneOn h (Icc t₀ T) := by
      refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc t₀ T) hh_cont
        countable_empty fun t ht ↦ ?_
      have hvt_pos : 0 < v t := hv_pos t ht.1
      obtain ⟨d, hd_deriv, hd_le⟩ :=
        hdec t (ht₀S.1.1.trans ht.1.1) (hc_le_v t ht.1)
      have hG_deriv : HasDerivAt G (ω (v t))⁻¹ (v t) :=
        hasDerivAt_bihariPrimitive zero_lt_one hvt_pos
          (hω.isClassK.continuousOn.mono Ioi_subset_Ici_self) fun _ hs ↦ hω.isClassK.pos hs
      have hh_deriv : HasDerivWithinAt h ((ω (v t))⁻¹ * d + 1) (Ici t) t :=
        (hG_deriv.comp_hasDerivWithinAt t hd_deriv).add (hasDerivWithinAt_id t (Ici t))
      have hh_ioi : HasDerivWithinAt h ((ω (v t))⁻¹ * d + 1) (Ioi t) t :=
        hh_deriv.mono Ioi_subset_Ici_self
      rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hh_ioi).2]
      have hω_pos : 0 < ω (v t) := hω.isClassK.pos hvt_pos
      have hd_le_ω : d ≤ -ω (v t) := hd_le.trans (neg_le_neg (min_le_left _ _))
      have hmul : (ω (v t))⁻¹ * d ≤ (ω (v t))⁻¹ * (-ω (v t)) :=
        mul_le_mul_of_nonneg_left hd_le_ω (inv_nonneg.mpr hω_pos.le)
      rw [mul_neg, inv_mul_cancel₀ hω_pos.ne'] at hmul
      exact EReal.coe_nonpos.mpr (by linarith)
    have hh_le : G (v T) + T ≤ G (v t₀) + t₀ :=
      hh_anti (left_mem_Icc.mpr ht₀_lt_T.le) (right_mem_Icc.mpr ht₀_lt_T.le) ht₀_lt_T.le
    have hGt₀ : G (v t₀) + t₀ = G (v 0) := by
      rw [hv_t₀, hφ_t₀_eq, hβ_pos hv0_pos]
      dsimp only [G, Ginv, ω]
      rw [bihariPrimitive_classKComparisonGinv hρ _]
      ring
    have hGT_le : G (v T) ≤ G (v 0) - T := by linarith
    have hG_T_eq : G (v 0) - T = G (classKComparisonBeta ρ (v 0) T) := by
      rw [hβ_pos hv0_pos]
      dsimp only [G, Ginv, ω]
      rw [bihariPrimitive_classKComparisonGinv hρ _]
    rw [hG_T_eq] at hGT_le
    have hβT_pos : 0 < classKComparisonBeta ρ (v 0) T := by
      rw [hβ_pos hv0_pos]
      exact classKComparisonGinv_mem hρ _
    have hvT_pos : 0 < v T := hv_pos T (right_mem_Icc.mpr ht₀_lt_T.le)
    have hvT_le : v T ≤ classKComparisonBeta ρ (v 0) T := by
      by_contra hlt
      exact not_lt_of_ge hGT_le (hG_strict hβT_pos hvT_pos (not_le.mp hlt))
    exact not_lt_of_ge (hvT_le.trans (le_max_left _ _)) hlt_T

end ClassKLComparison

/-! ### 4. Active and Sharpness Witnesses -/

section Witnesses

/-- Active anisotropic Euclidean sandwich witness for
`ODE.exists_isClassKInf_sandwich_of_isRadiallyUnbounded` on `ℝ × ℝ`:
`V (x₁, x₂) = x₁ ^ 2 + 2 * x₂ ^ 2` satisfies `‖x‖ ^ 2 ≤ V x ≤ 3 * ‖x‖ ^ 2`. -/
theorem exists_isClassKInf_sandwich_witness :
    let V : ℝ × ℝ → ℝ := fun x ↦ x.1 ^ 2 + 2 * x.2 ^ 2
    Continuous V ∧ IsLyapunovPosDef V ∧ IsRadiallyUnbounded V ∧
      ∃ α₁ α₂ : ℝ → ℝ, IsClassKInf α₁ ∧ IsClassKInf α₂ ∧
        ∀ x : ℝ × ℝ, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖ := by
  intro V
  have hV_cont : Continuous V :=
    (continuous_fst.pow 2).add (continuous_const.mul (continuous_snd.pow 2))
  have hV_pd : IsLyapunovPosDef V := ⟨by simp [V], fun x hx ↦ by
    by_contra hle
    have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have h2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    exact hx (Prod.ext h1 h2)⟩
  have hV_bounds : ∀ x : ℝ × ℝ, ‖x‖ ^ 2 ≤ V x ∧ V x ≤ 3 * ‖x‖ ^ 2 := fun x ↦ by
    have hnorm : ‖x‖ = max |x.1| |x.2| := by simp [Prod.norm_def]
    have h1 : |x.1| ≤ ‖x‖ := by rw [hnorm]; exact le_max_left _ _
    have h2 : |x.2| ≤ ‖x‖ := by rw [hnorm]; exact le_max_right _ _
    have hsq1 : x.1 ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg x.1]) h1
    have hsq2 : x.2 ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg x.2]) h2
    have hmax : ‖x‖ ^ 2 ≤ max (x.1 ^ 2) (x.2 ^ 2) := by
      rw [hnorm]
      rcases le_total |x.1| |x.2| with h | h
      · rw [max_eq_right h]; simp [sq_abs]
      · rw [max_eq_left h]; simp [sq_abs]
    refine ⟨hmax.trans (max_le ?_ ?_), ?_⟩
    · linarith [sq_nonneg x.2]
    · linarith [sq_nonneg x.1, sq_nonneg x.2]
    · change x.1 ^ 2 + 2 * x.2 ^ 2 ≤ 3 * ‖x‖ ^ 2
      linarith
  have hV_rad : IsRadiallyUnbounded V := fun c ↦ by
    refine ⟨Real.sqrt (max c 1) + 1, by positivity, fun x hx ↦ ?_⟩
    have hle : Real.sqrt (max c 1) ≤ ‖x‖ := by linarith
    have hsq : max c 1 ≤ ‖x‖ ^ 2 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ max c 1)
      nlinarith [hle, Real.sqrt_nonneg (max c 1)]
    exact ((le_max_left c 1).trans hsq).trans (hV_bounds x).1
  refine ⟨hV_cont, hV_pd, hV_rad, fun r ↦ r ^ 2, fun r ↦ 3 * r ^ 2,
    isClassKInf_pow (by norm_num), (isClassKInf_pow (by norm_num)).const_mul (by norm_num),
    hV_bounds⟩

/-- Sharpness witness for `ODE.exists_isClassKInf_le_of_isRadiallyUnbounded`: the bounded
positive-definite function `V x = x ^ 2 / (1 + x ^ 2)` on `ℝ` fails radial unboundedness and
admits no global `ODE.IsClassKInf` lower bound. -/
theorem not_exists_isClassKInf_le_without_radiallyUnbounded :
    let V : ℝ → ℝ := fun x ↦ x ^ 2 / (1 + x ^ 2)
    Continuous V ∧ IsLyapunovPosDef V ∧ ¬ IsRadiallyUnbounded V ∧
      ¬ ∃ α₁ : ℝ → ℝ, IsClassKInf α₁ ∧ ∀ x : ℝ, α₁ ‖x‖ ≤ V x := by
  intro V
  have hV_cont : Continuous V :=
    (continuous_pow 2).div (continuous_const.add (continuous_pow 2)) fun x ↦ by
      have : 0 ≤ x ^ 2 := sq_nonneg x; linarith
  have hV_pd : IsLyapunovPosDef V := ⟨by simp [V], fun x hx ↦ by
    exact div_pos (sq_pos_of_ne_zero hx) (by positivity)⟩
  have hV_lt : ∀ x : ℝ, V x < 1 := fun x ↦ by
    rw [div_lt_one (by positivity)]; linarith
  refine ⟨hV_cont, hV_pd, fun hrad ↦ ?_, fun ⟨α₁, hα₁, hle⟩ ↦ ?_⟩
  · obtain ⟨R, hR_pos, hR⟩ := hrad 1
    exact not_le_of_gt (hV_lt R) (hR R (by rw [Real.norm_of_nonneg hR_pos.le]))
  · obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hα₁.tendsto_atTop 1
    have h1 := hM (max M 0) (le_max_left M 0)
    have h2 := hle (max M 0)
    rw [Real.norm_of_nonneg (le_max_right M 0)] at h2
    linarith [hV_lt (max M 0)]

/-- Sharpness witness for `ODE.exists_isClassKL_of_hasDerivWithinAt_le_neg_isClassKInf`: for
`ρ = id`, `v t = Real.exp (-t)`, and `c = 0`, all differential-inequality hypotheses hold and
`ODE.classKComparisonBeta id (v 0) t = Real.exp (-t) = v t` for every `t : ℝ`. -/
theorem exists_classKL_comparison_witness :
    let ρ : ℝ → ℝ := id
    let v : ℝ → ℝ := fun t ↦ Real.exp (-t)
    IsClassKInf ρ ∧ ContinuousOn v (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ v t) ∧
      (∀ t, 0 ≤ t → 0 ≤ v t → ∃ d : ℝ, HasDerivWithinAt v d (Ici t) t ∧ d ≤ -ρ (v t)) ∧
      ∀ t, 0 ≤ t → v t = max (classKComparisonBeta ρ (v 0) t) 0 ∧
        classKComparisonBeta ρ (v 0) t = Real.exp (-t) := by
  intro ρ v
  have hv_deriv : ∀ t : ℝ, HasDerivWithinAt v (-v t) (Ici t) t := fun t ↦ by
    simpa [v] using ((hasDerivAt_id t).neg.exp).hasDerivWithinAt
  have hβ_eq : ∀ t : ℝ, classKComparisonBeta ρ (v 0) t = Real.exp (-t) := fun t ↦ by
    have hv0 : v 0 = 1 := by simp [v]
    have hmin_id : (fun s : ℝ ↦ min (ρ s) s) = fun s : ℝ ↦ s := funext fun s ↦ min_self s
    rw [hv0, classKComparisonBeta_def,
      ite_eq_right_iff.mpr fun h ↦ (not_le.mpr zero_lt_one h).elim, hmin_id]
    have hG1 : bihariPrimitive (fun s : ℝ ↦ s) 1 1 = 0 := bihariPrimitive_self _ _
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hG_exp : bihariPrimitive (fun s : ℝ ↦ s) 1 (Real.exp (-t)) = -t := by
      rw [bihariPrimitive_def, integral_inv_of_pos zero_lt_one hexp_pos, div_one, Real.log_exp]
    rw [hG1, zero_sub]
    nth_rw 1 [← hG_exp]
    simpa [classKComparisonGinv, hmin_id] using
      classKComparisonGinv_bihariPrimitive isClassKInf_id hexp_pos
  refine ⟨isClassKInf_id, (Real.continuous_exp.comp continuous_neg).continuousOn,
    fun t _ ↦ (Real.exp_pos (-t)).le,
    fun t _ _ ↦ ⟨-v t, hv_deriv t, le_rfl⟩,
    fun t _ ↦ ⟨?_, hβ_eq t⟩⟩
  rw [hβ_eq t, max_eq_left (Real.exp_pos (-t)).le]

end Witnesses

end ODE

