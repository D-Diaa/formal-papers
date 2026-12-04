module

public import PaperLib.Analysis.DirectionalMaximal.NormedOperators

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Monotonicity and Union Stability of Normed-Space Directional Maximal $L^p$ Norms

This module establishes $L^p(\\mathbb{R}^2; F)$ operator-norm monotonicity with respect to the
angle or slope set for `p < ∞` (`lineMaximalAngleLpNormOn_mono`, `lineMaximalLpNormOn_mono_slopes`)
as well as finite-union stability of $L^p(\\mathbb{R}^2; F)$ boundedness for line, centered, and
uncentered directional maximal operators across all exponents `p : ℝ≥0∞`.
-/

public section

namespace MeasureTheory

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Real

/-! ### Monotonicity of line maximal $L^p$ operator norms for $p < \infty$ -/

section LineMaximalMono

private lemma lineMaximalAngleOp_add_le {F : Type*} [NormedAddCommGroup F]
    (Θ : Set ℝ) {f g : EuclideanSpace ℝ (Fin 2) → F} (hf : StronglyMeasurable f)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalAngleOp Θ (f + g) x ≤
      lineMaximalAngleOp Θ f x + lineMaximalAngleOp Θ g x := by
  rw [lineMaximalAngleOp_le_iff]
  intro θ hθ h hh
  have hfm : Measurable fun s : ℝ ↦ ‖f (x + s • PlanarRect.dirVec θ)‖ₑ :=
    hf.eNorm.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable
  have hint : ∫⁻ s in Set.Icc (-h) h, ‖(f + g) (x + s • PlanarRect.dirVec θ)‖ₑ ≤
      (∫⁻ s in Set.Icc (-h) h, ‖f (x + s • PlanarRect.dirVec θ)‖ₑ) +
        (∫⁻ s in Set.Icc (-h) h, ‖g (x + s • PlanarRect.dirVec θ)‖ₑ) := by
    calc ∫⁻ s in Set.Icc (-h) h, ‖(f + g) (x + s • PlanarRect.dirVec θ)‖ₑ
        ≤ ∫⁻ s in Set.Icc (-h) h,
            ‖f (x + s • PlanarRect.dirVec θ)‖ₑ + ‖g (x + s • PlanarRect.dirVec θ)‖ₑ :=
          lintegral_mono fun s ↦ eNorm_add_le _ _
      _ = (∫⁻ s in Set.Icc (-h) h, ‖f (x + s • PlanarRect.dirVec θ)‖ₑ) +
            (∫⁻ s in Set.Icc (-h) h, ‖g (x + s • PlanarRect.dirVec θ)‖ₑ) :=
          lintegral_add_left hfm _
  calc (ENNReal.ofReal (2 * h))⁻¹ *
        ∫⁻ s in Set.Icc (-h) h, ‖(f + g) (x + s • PlanarRect.dirVec θ)‖ₑ
      ≤ (ENNReal.ofReal (2 * h))⁻¹ *
          ((∫⁻ s in Set.Icc (-h) h, ‖f (x + s • PlanarRect.dirVec θ)‖ₑ) +
            (∫⁻ s in Set.Icc (-h) h, ‖g (x + s • PlanarRect.dirVec θ)‖ₑ)) :=
        mul_le_mul_right hint _
    _ = ((ENNReal.ofReal (2 * h))⁻¹ *
          ∫⁻ s in Set.Icc (-h) h, ‖f (x + s • PlanarRect.dirVec θ)‖ₑ) +
        ((ENNReal.ofReal (2 * h))⁻¹ *
          ∫⁻ s in Set.Icc (-h) h, ‖g (x + s • PlanarRect.dirVec θ)‖ₑ) := mul_add _ _ _
    _ ≤ lineMaximalAngleOp Θ f x + lineMaximalAngleOp Θ g x :=
        add_le_add (avg_le_lineMaximalAngleOp hθ hh x) (avg_le_lineMaximalAngleOp hθ hh x)

private lemma eLpNorm_lineMaximalAngleOp_eq_zero_of_eLpNorm_eq_zero
    {F : Type*} [NormedAddCommGroup F] {Θ : Set ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p < ⊤) (hM : lineMaximalAngleLpNormOn F Θ p < ⊤)
    {u : EuclideanSpace ℝ (Fin 2) → F} (hu : eLpNorm u p volume = 0) :
    lineMaximalAngleOp Θ u =ᵐ[volume] 0 := by
  by_cases hzero : ∀ y, u y = 0
  · have hu0 : u = 0 := funext hzero
    rw [hu0]
    exact EventuallyEq.of_eq (funext (lineMaximalAngleOp_zero Θ))
  push Not at hzero
  obtain ⟨y₀, hy₀⟩ := hzero
  have huae : u =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hp0).mp hu
  have hnull : volume {y | u y ≠ 0} = 0 := ae_iff.mp huae
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_vol⟩ := exists_measurable_superset_of_null hnull
  let w : EuclideanSpace ℝ (Fin 2) → F := N₀.indicator (fun _ ↦ u y₀)
  have hwu : ∀ x, lineMaximalAngleOp Θ w x = 0 → lineMaximalAngleOp Θ u x = 0 := by
    intro x hwx
    rw [← le_zero_iff, lineMaximalAngleOp_le_iff]
    intro θ hθ h hh
    have h0' : (ENNReal.ofReal (2 * h))⁻¹ *
        ∫⁻ s in Set.Icc (-h) h, ‖w (x + s • PlanarRect.dirVec θ)‖ₑ ≤ 0 :=
      (avg_le_lineMaximalAngleOp hθ hh x).trans hwx.le
    have hinv_ne : (ENNReal.ofReal (2 * h))⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
    have hint0 : ∫⁻ s in Set.Icc (-h) h, ‖w (x + s • PlanarRect.dirVec θ)‖ₑ = 0 :=
      (mul_eq_zero.mp (le_zero_iff.mp h0')).resolve_left hinv_ne
    have hwm_eq : (fun y ↦ ‖w y‖ₑ) = N₀.indicator (fun _ ↦ ‖u y₀‖ₑ) := by
      ext y; by_cases hy : y ∈ N₀ <;> simp [w, hy]
    have hwm : Measurable fun s : ℝ ↦ ‖w (x + s • PlanarRect.dirVec θ)‖ₑ := by
      have hm0 : Measurable fun y ↦ ‖w y‖ₑ := by
        rw [hwm_eq]; exact measurable_const.indicator hN₀_meas
      exact hm0.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable
    have hae : ∀ᵐ s ∂(volume.restrict (Set.Icc (-h) h)),
        ‖w (x + s • PlanarRect.dirVec θ)‖ₑ = 0 := (lintegral_eq_zero_iff hwm).mp hint0
    have huae_line : ∀ᵐ s ∂(volume.restrict (Set.Icc (-h) h)),
        ‖u (x + s • PlanarRect.dirVec θ)‖ₑ = 0 := by
      filter_upwards [hae] with s hs
      have hnotin : x + s • PlanarRect.dirVec θ ∉ N₀ := by
        intro hin
        simp [w, hin, hy₀] at hs
      have huz : u (x + s • PlanarRect.dirVec θ) = 0 := by
        by_contra hne
        exact hnotin (hN₀_sub hne)
      simp [huz]
    rw [lintegral_congr_ae huae_line, lintegral_zero, mul_zero]
  let B : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ Metric.ball 0 (1 / ((k : ℝ) + 1))
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ Metric.isOpen_ball.measurableSet
  have hB_anti : Antitone B := fun i j hij x hx ↦
    lt_of_lt_of_le hx (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1)
      (add_le_add_left (Nat.cast_le.mpr hij) 1))
  have hB_iInter : ⋂ k : ℕ, B k = {0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_singleton_iff, B, Metric.mem_ball, dist_zero_right]
    constructor
    · intro hx
      rw [← norm_eq_zero]
      refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (norm_nonneg x)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      linarith [hx k]
    · rintro rfl k; rw [norm_zero]; positivity
  have hB_tend : Tendsto (fun k ↦ volume (B k)) atTop (nhds 0) := by
    have h0_ne : volume (B 0) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
    have hlim := tendsto_measure_iInter_atTop (fun k ↦ (hB_meas k).nullMeasurableSet)
      hB_anti ⟨0, h0_ne⟩
    rwa [hB_iInter, measure_singleton] at hlim
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top.ne
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) → F := fun k ↦ (B k).indicator (fun _ ↦ u y₀)
  let wk : ℕ → EuclideanSpace ℝ (Fin 2) → F := fun k ↦ (N₀ ∪ B k).indicator (fun _ ↦ u y₀)
  have hφ_el : ∀ k, eLpNorm (φ k) p volume = ‖u y₀‖ₑ * volume (B k) ^ (1 / p.toReal) := fun k ↦
    eLpNorm_indicator_const (hB_meas k).nullMeasurableSet hp0 hp_top.ne
  have hwk_ae : ∀ k, wk k =ᵐ[volume] φ k := fun k ↦ by
    filter_upwards [compl_mem_ae_iff.mpr hN₀_vol] with y hy
    have hy' : y ∉ N₀ := hy
    by_cases hyB : y ∈ B k
    · simp [wk, φ, hyB]
    · simp [wk, φ, hy', hyB]
  have hwk_el : ∀ k, eLpNorm (wk k) p volume = eLpNorm (φ k) p volume :=
    fun k ↦ eLpNorm_congr_ae (hwk_ae k)
  have hφ_tend : Tendsto (fun k ↦ eLpNorm (φ k) p volume) atTop (nhds 0) := by
    simp_rw [hφ_el]
    have hr : Tendsto (fun k ↦ volume (B k) ^ (1 / p.toReal)) atTop (nhds (0 ^ (1 / p.toReal))) :=
      (ENNReal.continuous_rpow_const.tendsto 0).comp hB_tend
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at hr
    simpa using ENNReal.Tendsto.const_mul hr (Or.inr eNorm_ne_top)
  have hmeas_w : ∀ m : ℕ, volume {x | ((m : ℝ≥0∞) + 1)⁻¹ ≤ lineMaximalAngleOp Θ w x} = 0 := by
    intro m
    let t : ℝ≥0∞ := ((m : ℝ≥0∞) + 1)⁻¹
    have ht_pos : 0 < t := ENNReal.inv_pos.mpr (by simp)
    have hbound : ∀ k, t ^ p.toReal * volume {x | t ≤ lineMaximalAngleOp Θ w x} ≤
        (lineMaximalAngleLpNormOn F Θ p * eLpNorm (φ k) p volume) ^ p.toReal := by
      intro k
      have hB_pos : 0 < volume (B k) := Metric.measure_ball_pos volume 0 (by positivity)
      have hB_ne : volume (B k) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
      have hφ_ne : eLpNorm (φ k) p volume ≠ 0 := by
        rw [hφ_el]
        exact mul_ne_zero (eNorm_ne_zero.mpr hy₀) (ENNReal.rpow_pos hB_pos hB_ne).ne'
      have hφ_lt : eLpNorm (φ k) p volume < ⊤ := by
        rw [hφ_el]
        exact ENNReal.mul_lt_top eNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB_ne)
      have hwk_mem : MemLp (wk k) p volume := by rwa [MemLp, hwk_el]
      have hwk_ne : eLpNorm (wk k) p volume ≠ 0 := by rwa [hwk_el]
      have hle_M : eLpNorm (lineMaximalAngleOp Θ (wk k)) p volume ≤
          lineMaximalAngleLpNormOn F Θ p * eLpNorm (φ k) p volume := by
        have hdiv : eLpNorm (lineMaximalAngleOp Θ (wk k)) p volume / eLpNorm (wk k) p volume ≤
            lineMaximalAngleLpNormOn F Θ p := by
          rw [lineMaximalAngleLpNormOn_def]
          exact le_iSup_of_le (wk k) (le_iSup_of_le hwk_mem (le_iSup_of_le hwk_ne le_rfl))
        rw [hwk_el] at hdiv
        exact (ENNReal.div_le_iff_le_mul (Or.inl hφ_ne) (Or.inl hφ_lt.ne)).mp hdiv
      have hmono : ∀ x, lineMaximalAngleOp Θ w x ≤ lineMaximalAngleOp Θ (wk k) x := fun x ↦
        lineMaximalAngleOp_mono_fun (fun y ↦ by
          by_cases hyN : y ∈ N₀
          · simp [w, wk, hyN]
          · simp [w, hyN]) x
      have hmono_set : {x | t ≤ lineMaximalAngleOp Θ w x} ⊆
          {x | t ≤ lineMaximalAngleOp Θ (wk k) x} :=
        fun x hx ↦ hx.trans (hmono x)
      have hcheb : t ^ p.toReal * volume {x | t ≤ lineMaximalAngleOp Θ (wk k) x} ≤
          (eLpNorm (lineMaximalAngleOp Θ (wk k)) p volume) ^ p.toReal := by
        simpa [eNorm_eq_self] using
          mul_meas_ge_le_pow_eLpNorm' volume hp0 hp_top.ne t (f := lineMaximalAngleOp Θ (wk k))
      calc t ^ p.toReal * volume {x | t ≤ lineMaximalAngleOp Θ w x}
          ≤ t ^ p.toReal * volume {x | t ≤ lineMaximalAngleOp Θ (wk k) x} :=
            mul_le_mul_right (measure_mono hmono_set) _
        _ ≤ (eLpNorm (lineMaximalAngleOp Θ (wk k)) p volume) ^ p.toReal := hcheb
        _ ≤ (lineMaximalAngleLpNormOn F Θ p * eLpNorm (φ k) p volume) ^ p.toReal :=
            ENNReal.rpow_le_rpow hle_M hp_pos.le
    have hrhs_tend : Tendsto
        (fun k ↦ (lineMaximalAngleLpNormOn F Θ p * eLpNorm (φ k) p volume) ^ p.toReal)
        atTop (nhds 0) := by
      have hm := ENNReal.Tendsto.const_mul hφ_tend (Or.inr hM.ne)
      rw [mul_zero] at hm
      have hr := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0 |>.comp hm
      rw [ENNReal.zero_rpow_of_pos hp_pos] at hr
      exact hr
    have hle0 : t ^ p.toReal * volume {x | t ≤ lineMaximalAngleOp Θ w x} ≤ 0 :=
      ge_of_tendsto hrhs_tend (Eventually.of_forall hbound)
    have hzero_prod : t ^ p.toReal * volume {x | t ≤ lineMaximalAngleOp Θ w x} = 0 :=
      le_zero_iff.mp hle0
    exact (mul_eq_zero.mp hzero_prod).resolve_left (ENNReal.rpow_pos ht_pos (by simp [t])).ne'
  have hw_null : volume {x | 0 < lineMaximalAngleOp Θ w x} = 0 := by
    have hsub : {x | 0 < lineMaximalAngleOp Θ w x} ⊆
        ⋃ m : ℕ, {x | ((m : ℝ≥0∞) + 1)⁻¹ ≤ lineMaximalAngleOp Θ w x} := by
      intro x hx
      obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hx.ne'
      refine mem_iUnion.mpr ⟨m, le_trans ?_ hm.le⟩
      exact ENNReal.inv_le_inv.mpr (by norm_cast; omega)
    exact measure_mono_null hsub (measure_iUnion_null hmeas_w)
  have hu_null : volume {x | lineMaximalAngleOp Θ u x ≠ 0} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hw_null
    by_contra hle
    exact hx (hwu x (not_lt.mp hle |> le_zero_iff.mp))
  exact ae_iff.mpr hu_null

private theorem isOpen_lt_lineMaximalAngleOp_sum_of_isOpen {F : Type*} [NormedAddCommGroup F]
    {N : ℕ} (V : Fin N → Set (EuclideanSpace ℝ (Fin 2))) (c : Fin N → F)
    (hV : ∀ i, IsOpen (V i)) (hdisj : Pairwise (Function.onFun Disjoint V))
    (Θ : Set ℝ) (t : ℝ≥0∞) :
    IsOpen {x | t < lineMaximalAngleOp Θ
      (fun y ↦ ∑ i : Fin N, (V i).indicator (fun _ ↦ c i) y) x} := by
  let h : EuclideanSpace ℝ (Fin 2) → F := fun y ↦ ∑ i : Fin N, (V i).indicator (fun _ ↦ c i) y
  rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
  intro u x hu hux
  simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hu ⊢
  rw [lineMaximalAngleOp_le_iff]
  intro θ hθ r hr
  let g : ℕ → ℝ → ℝ≥0∞ := fun n s ↦ ‖h (u n + s • PlanarRect.dirVec θ)‖ₑ
  let gLim : ℝ → ℝ≥0∞ := fun s ↦ ‖h (x + s • PlanarRect.dirVec θ)‖ₑ
  have hh_sm : StronglyMeasurable h := Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    stronglyMeasurable_const.indicator (hV i).measurableSet
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    hh_sm.eNorm.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable
  have hval_on : ∀ (i : Fin N) {y : EuclideanSpace ℝ (Fin 2)}, y ∈ V i → h y = c i := by
    intro i y hy
    simp only [h]
    rw [Finset.sum_eq_single i]
    · simp [hy]
    · intro j _ hji
      have hdis : Disjoint (V i) (V j) := hdisj hji.symm
      simp [Set.disjoint_left.mp hdis hy]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hliminf : ∀ s : ℝ, gLim s ≤ Filter.liminf (fun n ↦ g n s) Filter.atTop := by
    intro s
    by_cases hs : ∃ i : Fin N, x + s • PlanarRect.dirVec θ ∈ V i
    · obtain ⟨i, hi⟩ := hs
      have htend := hux.add (tendsto_const_nhds (x := s • PlanarRect.dirVec θ))
      have hev : ∀ᶠ n in Filter.atTop, g n s = gLim s := by
        filter_upwards [htend.eventually ((hV i).mem_nhds hi)] with n hn
        simp [g, gLim, hval_on i hi, hval_on i hn]
      exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).liminf_eq.ge
    · push Not at hs
      have h0 : gLim s = 0 := by simp [gLim, h, hs]
      rw [h0]
      exact bot_le
  have h2r_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * r) := ENNReal.ofReal_pos.mpr (by linarith)
  have hI_bound : ∀ n, ∫⁻ s in Set.Icc (-r) r, g n s ≤ ENNReal.ofReal (2 * r) * t := by
    intro n
    have hle := (lineMaximalAngleOp_le_iff.mp (hu n)) θ hθ r hr
    calc ∫⁻ s in Set.Icc (-r) r, g n s
        = ENNReal.ofReal (2 * r) *
            ((ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ s in Set.Icc (-r) r, g n s) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h2r_pos.ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ ENNReal.ofReal (2 * r) * t := mul_le_mul_right hle _
  have hfatou : ∫⁻ s in Set.Icc (-r) r, gLim s ≤ ENNReal.ofReal (2 * r) * t :=
    (lintegral_mono hliminf).trans ((lintegral_liminf_le hg_meas).trans
      (Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hI_bound).frequently))
  calc (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ s in Set.Icc (-r) r, gLim s
      ≤ (ENNReal.ofReal (2 * r))⁻¹ * (ENNReal.ofReal (2 * r) * t) := mul_le_mul_right hfatou _
    _ = t := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h2r_pos.ne' ENNReal.ofReal_ne_top, one_mul]

private lemma eLpNorm_disjoint_indicator_sum_rpow {F : Type*} [NormedAddCommGroup F]
    {N : ℕ} {E : Fin N → Set (EuclideanSpace ℝ (Fin 2))} (c : Fin N → F)
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_disj : Pairwise (Function.onFun Disjoint E))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) :
    (eLpNorm (fun y ↦ ∑ i : Fin N, (E i).indicator (fun _ ↦ c i) y) p volume) ^ p.toReal =
      ∑ i : Fin N, ‖c i‖ₑ ^ p.toReal * volume (E i) := by
  let h : EuclideanSpace ℝ (Fin 2) → F := fun y ↦ ∑ i : Fin N, (E i).indicator (fun _ ↦ c i) y
  have hh_sm : StronglyMeasurable h := Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    stronglyMeasurable_const.indicator (hE_meas i)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hh_sm.aestronglyMeasurable,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hpt : ∀ y, ‖h y‖ₑ ^ p.toReal =
      ∑ i : Fin N, (E i).indicator (fun _ ↦ ‖c i‖ₑ ^ p.toReal) y := by
    intro y
    by_cases hy : ∃ i, y ∈ E i
    · obtain ⟨i, hi⟩ := hy
      have hhi : h y = c i := by
        simp only [h]
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji
          simp [Set.disjoint_left.mp (hE_disj hji.symm) hi]
        · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
      rw [hhi, Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        simp [Set.disjoint_left.mp (hE_disj hji.symm) hi]
      · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
    · push Not at hy
      have h0 : h y = 0 := by simp [h, hy]
      rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
      simp [hy]
  simp_rw [hpt]
  rw [lintegral_finsetSum Finset.univ fun i _ ↦ measurable_const.indicator (hE_meas i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator (hE_meas i), setLIntegral_const]

private lemma exists_open_disjoint_sum_eLpNorm_sub_lt {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p < ⊤)
    {f₀ : EuclideanSpace ℝ (Fin 2) → F} (hf₀ : MemLp f₀ p volume)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (V : Fin N → Set (EuclideanSpace ℝ (Fin 2))) (c : Fin N → F),
      (∀ i, IsOpen (V i) ∧ Bornology.IsBounded (V i)) ∧ Pairwise (Function.onFun Disjoint V) ∧
      eLpNorm (f₀ - fun y ↦ ∑ i : Fin N, (V i).indicator (fun _ ↦ c i) y) p volume < ε := by
  classical
  let C : ℝ≥0∞ := max 1 p.LpAddConst
  have hC1 : 1 ≤ C := le_max_left 1 _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hC_top : C < ⊤ := max_lt ENNReal.one_lt_top (ENNReal.LpAddConst_lt_top p)
  let ε' : ℝ≥0∞ := min 1 ε
  have hε'_pos : 0 < ε' := lt_min zero_lt_one hε
  have hε'_top : ε' < ⊤ := lt_of_le_of_lt (min_le_left 1 ε) ENNReal.one_lt_top
  let η : ℝ≥0∞ := ε' / (4 * C * C)
  have hη_pos : 0 < η := by
    refine ENNReal.div_pos hε'_pos.ne' ?_
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hC_top.ne) hC_top.ne
  have hη_top : η < ⊤ := ENNReal.div_lt_top hε'_top.ne
    (mul_ne_zero (mul_ne_zero (by norm_num) hC_pos.ne') hC_pos.ne')
  obtain ⟨g, hg_sub, hg_mem⟩ := hf₀.exists_simpleFunc_eLpNorm_sub_lt hp_top.ne hη_pos.ne'
  let S : Finset F := g.range.erase 0
  by_cases hS : S = ∅
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    have hg0 : (g : EuclideanSpace ℝ (Fin 2) → F) = 0 := by
      ext y
      by_contra hne
      have hmem : g y ∈ S := Finset.mem_erase.mpr ⟨hne, SimpleFunc.mem_range.mpr ⟨y, rfl⟩⟩
      rw [hS] at hmem
      exact Finset.notMem_empty _ hmem
    have hsum0 : (fun y ↦ ∑ i : Fin 0, (Fin.elim0 i : Set _).indicator (fun _ ↦ Fin.elim0 i) y)
        = (0 : EuclideanSpace ℝ (Fin 2) → F) := by ext y; simp
    rw [hsum0, ← hg0]
    refine hg_sub.trans_le ?_
    calc η = ε' / (4 * C * C) := rfl
      _ ≤ ε' / 1 := ENNReal.div_le_div_left (by
          calc (1 : ℝ≥0∞) = 1 * 1 * 1 := by ring
            _ ≤ 4 * C * C := by gcongr; norm_num) _
      _ = ε' := div_one _
      _ ≤ ε := min_le_right 1 ε
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  let N : ℕ := S.card
  have hN_pos : 0 < N := Finset.card_pos.mpr hS_ne
  let e : Fin N ≃ S := S.equivFin.symm
  let c : Fin N → F := fun i ↦ (e i : F)
  have hc_ne : ∀ i, c i ≠ 0 := fun i ↦ (Finset.mem_erase.mp (e i).2).1
  have hc_inj : Function.Injective c := fun i j hij ↦
    e.injective (Subtype.ext hij)
  let A : Fin N → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ g ⁻¹' {c i}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ g.measurableSet_preimage {c i}
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    exact hij (hc_inj (hyi.symm.trans hyj))
  have hA_vol : ∀ i, volume (A i) ≠ ⊤ := by
    intro i
    have hc_en_pos : 0 < ‖c i‖ₑ := eNorm_pos.mpr (hc_ne i)
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top.ne
    have hcheb : ‖c i‖ₑ ^ p.toReal * volume (A i) ≤ (eLpNorm g p volume) ^ p.toReal := by
      calc ‖c i‖ₑ ^ p.toReal * volume (A i)
          ≤ ‖c i‖ₑ ^ p.toReal * volume {x | ‖c i‖ₑ ≤ ‖g x‖ₑ} :=
            mul_le_mul_right (measure_mono fun x hx ↦ by simp [A] at hx; simp [hx]) _
        _ ≤ (eLpNorm g p volume) ^ p.toReal := mul_meas_ge_le_pow_eLpNorm' volume hp0 hp_top.ne _
    have hpow_top : (eLpNorm g p volume) ^ p.toReal < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg hp_pos.le hg_mem.eLpNorm_lt_top.ne
    have hmul_top : ‖c i‖ₑ ^ p.toReal * volume (A i) < ⊤ := hcheb.trans_lt hpow_top
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.rpow_pos hc_en_pos eNorm_ne_top).ne'] at hmul_top
    exact lt_irrefl ⊤ hmul_top
  have hg_eq : (g : EuclideanSpace ℝ (Fin 2) → F) =
      fun y ↦ ∑ i : Fin N, (A i).indicator (fun _ ↦ c i) y := by
    ext y
    by_cases hy : g y = 0
    · rw [hy, Finset.sum_eq_zero]
      intro i _
      have hnot : y ∉ A i := fun h ↦ hc_ne i (h.symm.trans hy)
      simp [hnot]
    · have hmem : g y ∈ S := Finset.mem_erase.mpr ⟨hy, SimpleFunc.mem_range.mpr ⟨y, rfl⟩⟩
      let i₀ : Fin N := e.symm ⟨g y, hmem⟩
      have hci₀ : c i₀ = g y := congrArg Subtype.val (e.apply_symm_apply ⟨g y, hmem⟩)
      rw [Finset.sum_eq_single i₀]
      · simp [A, hci₀]
      · intro j _ hji
        have hnot : y ∉ A j := fun h ↦ hji (hc_inj (h.symm.trans hci₀.symm))
        simp [hnot]
      · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top.ne
  have hK_all : ∀ i : Fin N, ∃ K ⊆ A i, IsCompact K ∧
      ‖c i‖ₑ ^ p.toReal * volume (A i \ K) < η ^ p.toReal / N := by
    intro i
    have hc_en_pos : 0 < ‖c i‖ₑ ^ p.toReal :=
      ENNReal.rpow_pos (eNorm_pos.mpr (hc_ne i)) eNorm_ne_top
    have hc_en_ne : ‖c i‖ₑ ^ p.toReal ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg hp_pos.le eNorm_ne_top).ne
    let αi : ℝ≥0∞ := η ^ p.toReal / (N * ‖c i‖ₑ ^ p.toReal)
    have hαi_ne : αi ≠ 0 := ENNReal.div_ne_zero.mpr
      ⟨(ENNReal.rpow_pos hη_pos hη_top.ne).ne',
       ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hc_en_ne⟩
    obtain ⟨K, hKA, hKc, hKlt⟩ := (hA_meas i).exists_isCompact_sdiff_lt (hA_vol i) hαi_ne
    refine ⟨K, hKA, hKc, ?_⟩
    calc ‖c i‖ₑ ^ p.toReal * volume (A i \ K)
        < ‖c i‖ₑ ^ p.toReal * αi := ENNReal.mul_lt_mul_right hc_en_pos.ne' hc_en_ne hKlt
      _ = η ^ p.toReal / N := by
          simp only [αi, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hN_pos.ne'))
              (Or.inl (ENNReal.natCast_ne_top N))]
          rw [mul_comm (↑N)⁻¹ (‖c i‖ₑ ^ p.toReal)⁻¹, mul_assoc (‖c i‖ₑ ^ p.toReal)⁻¹,
            ← mul_assoc (‖c i‖ₑ ^ p.toReal), ENNReal.mul_inv_cancel hc_en_pos.ne' hc_en_ne,
            one_mul]
  choose K hKA hKc hKlt using hK_all
  have hK_disj : Pairwise (Function.onFun Disjoint K) :=
    fun i j hij ↦ (hA_disj hij).mono (hKA i) (hKA j)
  have hδ_all : ∀ i : Fin N, ∃ δ : ℝ, 0 < δ ∧
      Disjoint (Metric.thickening δ (K i))
        (Metric.thickening δ (⋃ j ∈ Finset.univ.erase i, K j)) := by
    intro i
    have hdisF : Disjoint (K i) (⋃ j ∈ Finset.univ.erase i, K j) := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hK_disj (Finset.ne_of_mem_erase hj).symm
    have hFcl : IsClosed (⋃ j ∈ Finset.univ.erase i, K j) :=
      isClosed_biUnion_finset fun j _ ↦ (hKc j).isClosed
    exact hdisF.exists_thickenings (hKc i) hFcl
  choose δ hδ_pos hδ_disj using hδ_all
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  let δ₀ : ℝ := Finset.univ.inf' huniv_ne δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ hδ_pos i
  let r : ℕ → ℝ := fun m ↦ δ₀ / ((m : ℝ) + 1)
  have hr_pos : ∀ m, 0 < r m := fun m ↦ div_pos hδ₀_pos (by positivity)
  have hV_tend : ∀ i : Fin N,
      Tendsto (fun m ↦ ‖c i‖ₑ ^ p.toReal * volume (Metric.thickening (r m) (K i) \ K i))
        atTop (nhds 0) := by
    intro i
    let s : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun m ↦ Metric.thickening (r m) (K i)
    have hs_meas : ∀ m, MeasurableSet (s m) := fun m ↦ Metric.isOpen_thickening.measurableSet
    have hs_anti : Antitone s := fun a b hab ↦
      Metric.thickening_mono (div_le_div_of_nonneg_left hδ₀_pos.le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hab) 1)) (K i)
    have hs0_ne : volume (s 0) ≠ ⊤ :=
      ((hKc i).isBounded.thickening).measure_lt_top.ne
    have hs_inter : ⋂ m : ℕ, s m = K i := by
      rw [← (hKc i).isClosed.closure_eq]
      have hsub : Set.range r ⊆ Set.Ioi 0 := by
        rintro _ ⟨m, rfl⟩; exact hr_pos m
      have hdense : ∀ ε : ℝ, 0 < ε → ((Set.range r) ∩ Set.Ioc 0 ε).Nonempty := by
        intro ε hε
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hε hδ₀_pos)
        refine ⟨r m, ⟨m, rfl⟩, hr_pos m, ?_⟩
        dsimp only [r]
        have hm' : δ₀ / ((m : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_div_iff₀ (by positivity) hδ₀_pos, one_mul] at hm
          linarith
        exact hm'.le
      rw [Metric.closure_eq_iInter_thickening' (K i) (Set.range r) hsub hdense]
      ext x; simp [s]
    have hlim_s : Tendsto (fun m ↦ volume (s m)) atTop (nhds (volume (K i))) := by
      have hlim := tendsto_measure_iInter_atTop
        (fun m ↦ (hs_meas m).nullMeasurableSet) hs_anti ⟨0, hs0_ne⟩
      rwa [hs_inter] at hlim
    have hKi_ne : volume (K i) ≠ ⊤ := (hKc i).measure_lt_top.ne
    have hlim_diff : Tendsto (fun m ↦ volume (s m \ K i)) atTop (nhds 0) := by
      have h_eq : ∀ m, volume (s m \ K i) = volume (s m) - volume (K i) := fun m ↦
        measure_sdiff (Metric.self_subset_thickening (hr_pos m) (K i))
          (hKc i).measurableSet.nullMeasurableSet hKi_ne
      simp_rw [h_eq]
      simpa [tsub_self] using ENNReal.Tendsto.sub hlim_s tendsto_const_nhds (Or.inr hKi_ne)
    have hc_en_ne : ‖c i‖ₑ ^ p.toReal ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg hp_pos.le eNorm_ne_top).ne
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hlim_diff (Or.inr hc_en_ne)
  have hV_ev : ∀ i : Fin N, ∀ᶠ m in atTop,
      ‖c i‖ₑ ^ p.toReal * volume (Metric.thickening (r m) (K i) \ K i) < η ^ p.toReal / N :=
    fun i ↦ (hV_tend i).eventually (gt_mem_nhds (ENNReal.div_pos
      (ENNReal.rpow_pos hη_pos hη_top.ne).ne' (ENNReal.natCast_ne_top N)))
  obtain ⟨m, hm⟩ := (Filter.eventually_all.mpr hV_ev).exists
  let V : Fin N → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ Metric.thickening (r m) (K i)
  have hV_open_bdd : ∀ i, IsOpen (V i) ∧ Bornology.IsBounded (V i) :=
    fun i ↦ ⟨Metric.isOpen_thickening, (hKc i).isBounded.thickening⟩
  have hV_disj : Pairwise (Function.onFun Disjoint V) := by
    intro i j hij
    have hr_le : r m ≤ δ i := by
      calc r m = δ₀ / ((m : ℝ) + 1) := rfl
        _ ≤ δ₀ := div_le_self hδ₀_pos.le (by linarith)
        _ ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
    have h1 : V i ⊆ Metric.thickening (δ i) (K i) := Metric.thickening_mono hr_le (K i)
    have h2 : V j ⊆ Metric.thickening (δ i) (⋃ l ∈ Finset.univ.erase i, K l) :=
      (Metric.thickening_mono hr_le (K j)).trans
        (Metric.thickening_subset_of_subset _ (Set.subset_biUnion_of_mem
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)))
    exact (hδ_disj i).mono h1 h2
  let g₀ : EuclideanSpace ℝ (Fin 2) → F := fun y ↦ ∑ i : Fin N, (K i).indicator (fun _ ↦ c i) y
  let h : EuclideanSpace ℝ (Fin 2) → F := fun y ↦ ∑ i : Fin N, (V i).indicator (fun _ ↦ c i) y
  have hgg₀_eq : (g : EuclideanSpace ℝ (Fin 2) → F) - g₀ =
      fun y ↦ ∑ i : Fin N, (A i \ K i).indicator (fun _ ↦ c i) y := by
    ext y
    simp only [Pi.sub_apply, hg_eq, g₀, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hyK : y ∈ K i
    · simp [hyK, hKA i hyK]
    · by_cases hyA : y ∈ A i <;> simp [hyK, hyA]
  have hhg₀_eq : h - g₀ = fun y ↦ ∑ i : Fin N, (V i \ K i).indicator (fun _ ↦ c i) y := by
    ext y
    simp only [Pi.sub_apply, h, g₀, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hyK : y ∈ K i
    · have hyV : y ∈ V i := Metric.self_subset_thickening (hr_pos m) (K i) hyK
      simp [hyK, hyV]
    · by_cases hyV : y ∈ V i <;> simp [hyK, hyV]
  have heLp_gg₀ : eLpNorm ((g : EuclideanSpace ℝ (Fin 2) → F) - g₀) p volume ≤ η := by
    rw [← ENNReal.rpow_le_rpow_iff hp_pos, hgg₀_eq,
      eLpNorm_disjoint_indicator_sum_rpow c
        (fun i ↦ (hA_meas i).diff (hKc i).measurableSet)
        (fun i j hij ↦ (hA_disj hij).mono Set.sdiff_subset Set.sdiff_subset) hp0 hp_top.ne]
    calc ∑ i : Fin N, ‖c i‖ₑ ^ p.toReal * volume (A i \ K i)
        ≤ ∑ _ : Fin N, (η ^ p.toReal / N) := Finset.sum_le_sum fun i _ ↦ (hKlt i).le
      _ = N * (η ^ p.toReal / N) := by simp [N]
      _ = η ^ p.toReal := by
          rw [mul_comm, ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hN_pos.ne')
            (ENNReal.natCast_ne_top N)]
  have heLp_hg₀ : eLpNorm (h - g₀) p volume ≤ η := by
    rw [← ENNReal.rpow_le_rpow_iff hp_pos, hhg₀_eq,
      eLpNorm_disjoint_indicator_sum_rpow c
        (fun i ↦ (hV_open_bdd i).1.measurableSet.diff (hKc i).measurableSet)
        (fun i j hij ↦ (hV_disj hij).mono Set.sdiff_subset Set.sdiff_subset) hp0 hp_top.ne]
    calc ∑ i : Fin N, ‖c i‖ₑ ^ p.toReal * volume (V i \ K i)
        ≤ ∑ _ : Fin N, (η ^ p.toReal / N) := Finset.sum_le_sum fun i _ ↦ (hm i).le
      _ = N * (η ^ p.toReal / N) := by simp [N]
      _ = η ^ p.toReal := by
          rw [mul_comm, ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hN_pos.ne')
            (ENNReal.natCast_ne_top N)]
  refine ⟨N, V, c, hV_open_bdd, hV_disj, ?_⟩
  have hsplit : (f₀ - h : EuclideanSpace ℝ (Fin 2) → F) =
      (f₀ - (g : EuclideanSpace ℝ (Fin 2) → F)) +
        (((g : EuclideanSpace ℝ (Fin 2) → F) - g₀) + (-(h - g₀))) := by
    ext y; simp
  have hLp1 : eLpNorm (((g : EuclideanSpace ℝ (Fin 2) → F) - g₀) + (-(h - g₀))) p volume ≤
      2 * C * η := by
    calc eLpNorm (((g : EuclideanSpace ℝ (Fin 2) → F) - g₀) + (-(h - g₀))) p volume
        ≤ p.LpAddConst *
            (eLpNorm ((g : EuclideanSpace ℝ (Fin 2) → F) - g₀) p volume +
              eLpNorm (-(h - g₀)) p volume) :=
          eLpNorm_add_le' p
      _ ≤ C * (η + η) := by
          rw [eLpNorm_neg]; exact mul_le_mul' (le_max_right _ _) (add_le_add heLp_gg₀ heLp_hg₀)
      _ = 2 * C * η := by ring
  have h4CC_ne : 4 * C * C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hC_pos.ne') hC_pos.ne'
  have h4CC_top : 4 * C * C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hC_top.ne) hC_top.ne
  have hLp2 : eLpNorm (f₀ - h) p volume < ε' := by
    calc eLpNorm (f₀ - h) p volume
        = eLpNorm ((f₀ - (g : EuclideanSpace ℝ (Fin 2) → F)) +
            (((g : EuclideanSpace ℝ (Fin 2) → F) - g₀) + (-(h - g₀)))) p volume := by
          rw [hsplit]
      _ ≤ p.LpAddConst *
            (eLpNorm (f₀ - (g : EuclideanSpace ℝ (Fin 2) → F)) p volume +
              eLpNorm (((g : EuclideanSpace ℝ (Fin 2) → F) - g₀) + (-(h - g₀))) p volume) :=
          eLpNorm_add_le' p
      _ ≤ C * (eLpNorm (f₀ - (g : EuclideanSpace ℝ (Fin 2) → F)) p volume + 2 * C * η) :=
          mul_le_mul' (le_max_right _ _) (add_le_add le_rfl hLp1)
      _ < C * (η + 2 * C * η) := by
          refine ENNReal.mul_lt_mul_right hC_pos.ne' hC_top.ne ?_
          exact ENNReal.add_lt_add_of_lt_of_le
            (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hC_top.ne) hη_top.ne)
            hg_sub le_rfl
      _ ≤ C * (C * η + 2 * C * η) := by
          gcongr; exact le_mul_of_one_le_left hη_pos.le hC1
      _ = 3 * C * C * η := by ring
      _ ≤ 4 * C * C * η := by gcongr; norm_num
      _ = ε' := by
          dsimp only [η]
          rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel h4CC_ne h4CC_top, one_mul]
  exact hLp2.trans_le (min_le_right 1 ε)

private lemma eLpNorm_lineMaximalAngleOp_le_mul {F : Type*} [NormedAddCommGroup F]
    {Θ : Set ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p < ⊤)
    (hM : lineMaximalAngleLpNormOn F Θ p < ⊤) {u : EuclideanSpace ℝ (Fin 2) → F}
    (hu : MemLp u p volume) :
    eLpNorm (lineMaximalAngleOp Θ u) p volume ≤
      lineMaximalAngleLpNormOn F Θ p * eLpNorm u p volume := by
  by_cases hu0 : eLpNorm u p volume = 0
  · have hae := eLpNorm_lineMaximalAngleOp_eq_zero_of_eLpNorm_eq_zero hp0 hp_top hM hu0
    have hel0 : eLpNorm (lineMaximalAngleOp Θ u) p volume = 0 := by
      rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    rw [hel0]
    exact bot_le
  · have hdiv : eLpNorm (lineMaximalAngleOp Θ u) p volume / eLpNorm u p volume ≤
        lineMaximalAngleLpNormOn F Θ p := by
      rw [lineMaximalAngleLpNormOn_def]
      exact le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le hu0 le_rfl))
    exact (ENNReal.div_le_iff_le_mul (Or.inl hu0) (Or.inl hu.eLpNorm_lt_top.ne)).mp hdiv

private lemma exists_approx_lineMaximalAngleOp {F : Type*} [NormedAddCommGroup F]
    {Θ₁ Θ₂ : Set ℝ} (h : Θ₁ ⊆ Θ₂) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p < ⊤)
    (hM : lineMaximalAngleLpNormOn F Θ₂ p < ⊤) {f : EuclideanSpace ℝ (Fin 2) → F}
    (hf : MemLp f p volume) :
    ∃ (f₀ : EuclideanSpace ℝ (Fin 2) → F) (hn : ℕ → EuclideanSpace ℝ (Fin 2) → F)
      (ε : ℕ → ℝ≥0∞),
      StronglyMeasurable f₀ ∧ MemLp f₀ p volume ∧ eLpNorm f₀ p volume = eLpNorm f p volume ∧
      lineMaximalAngleOp Θ₁ f =ᵐ[volume] lineMaximalAngleOp Θ₁ f₀ ∧
      (∀ n, StronglyMeasurable (hn n)) ∧ (∀ n, MemLp (hn n) p volume) ∧
      (∀ n, Measurable (lineMaximalAngleOp Θ₁ (hn n))) ∧
      (∀ n, eLpNorm (f₀ - hn n) p volume < ε n) ∧ Tendsto ε atTop (nhds 0) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n ↦ lineMaximalAngleOp Θ₁ (hn n) x) atTop
        (nhds (lineMaximalAngleOp Θ₁ f₀ x))) := by
  let M : ℝ≥0∞ := lineMaximalAngleLpNormOn F Θ₂ p
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top.ne
  let f₀ : EuclideanSpace ℝ (Fin 2) → F := hf.aestronglyMeasurable.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_mem : MemLp f₀ p volume := hf.ae_eq hae
  have hf₀_el : eLpNorm f₀ p volume = eLpNorm f p volume := (eLpNorm_congr_ae hae).symm
  have hT_ae : lineMaximalAngleOp Θ₁ f =ᵐ[volume] lineMaximalAngleOp Θ₁ f₀ := by
    by_cases heq : ∀ y, f y = f₀ y
    · rw [show f = f₀ from funext heq]
    push Not at heq
    obtain ⟨y₀, hy₀⟩ := heq
    let v₀ : F := f y₀ - f₀ y₀
    have hv₀ : v₀ ≠ 0 := sub_ne_zero.mpr hy₀
    have hnull : volume {y | f y ≠ f₀ y} = 0 := ae_iff.mp hae
    obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_vol⟩ := exists_measurable_superset_of_null hnull
    let w : EuclideanSpace ℝ (Fin 2) → F := N₀.indicator (fun _ ↦ v₀)
    have hw_el : eLpNorm w p volume = 0 := (eLpNorm_eq_zero_iff hp0).mpr (ae_iff.mpr
      (measure_mono_null (fun y hy ↦ by
        simp only [mem_ofPred_eq, w] at hy
        by_contra hnot
        simp [hnot] at hy) hN₀_vol))
    have hw0 := eLpNorm_lineMaximalAngleOp_eq_zero_of_eLpNorm_eq_zero hp0 hp_top hM hw_el
    filter_upwards [hw0] with x hx
    have hint_eq : ∀ (θ : ℝ) (r : ℝ), θ ∈ Θ₁ → 0 < r →
        ∫⁻ s in Set.Icc (-r) r, ‖f (x + s • PlanarRect.dirVec θ)‖ₑ =
          ∫⁻ s in Set.Icc (-r) r, ‖f₀ (x + s • PlanarRect.dirVec θ)‖ₑ := by
      intro θ r hθ hr
      have hle0 : (ENNReal.ofReal (2 * r))⁻¹ *
          ∫⁻ s in Set.Icc (-r) r, ‖w (x + s • PlanarRect.dirVec θ)‖ₑ ≤ 0 :=
        (avg_le_lineMaximalAngleOp (h hθ) hr x).trans hx.le
      have hint0 : ∫⁻ s in Set.Icc (-r) r, ‖w (x + s • PlanarRect.dirVec θ)‖ₑ = 0 :=
        (mul_eq_zero.mp (le_zero_iff.mp hle0)).resolve_left
          (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      have hwm_eq : (fun y ↦ ‖w y‖ₑ) = N₀.indicator (fun _ ↦ ‖v₀‖ₑ) := by
        ext y; by_cases hy : y ∈ N₀ <;> simp [w, hy]
      have hwm : Measurable fun s : ℝ ↦ ‖w (x + s • PlanarRect.dirVec θ)‖ₑ := by
        have hm0 : Measurable fun y ↦ ‖w y‖ₑ := by
          rw [hwm_eq]; exact measurable_const.indicator hN₀_meas
        exact hm0.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable
      have hae_line : ∀ᵐ s ∂(volume.restrict (Set.Icc (-r) r)),
          ‖w (x + s • PlanarRect.dirVec θ)‖ₑ = 0 := (lintegral_eq_zero_iff hwm).mp hint0
      refine lintegral_congr_ae ?_
      filter_upwards [hae_line] with s hs
      have hnotin : x + s • PlanarRect.dirVec θ ∉ N₀ := by
        intro hin; simp [w, hin, hv₀] at hs
      have heqs : f (x + s • PlanarRect.dirVec θ) = f₀ (x + s • PlanarRect.dirVec θ) := by
        by_contra hne; exact hnotin (hN₀_sub hne)
      rw [heqs]
    rw [lineMaximalAngleOp_def, lineMaximalAngleOp_def]
    refine iSup_congr fun θ ↦ iSup_congr fun hθ ↦ iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
    rw [hint_eq θ r hθ hr]
  let ε : ℕ → ℝ≥0∞ := fun n ↦
    min 1 (((2⁻¹ : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * (2⁻¹ : ℝ≥0∞) ^ n / (M + 1))
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by
    refine lt_min zero_lt_one (ENNReal.div_pos ?_ (ENNReal.add_ne_top.mpr ⟨hM.ne, by simp⟩))
    exact mul_ne_zero (ENNReal.rpow_pos (ENNReal.pow_pos (by norm_num) n)
      (ENNReal.pow_ne_top (by norm_num))).ne' (ENNReal.pow_pos (by norm_num) n).ne'
  have hε_le_pow : ∀ n, ε n ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦ by
    refine (min_le_right 1 _).trans ?_
    have hrpow_le : ((2⁻¹ : ℝ≥0∞) ^ n) ^ (1 / p.toReal) ≤ 1 := by
      have hpow1 : (2⁻¹ : ℝ≥0∞) ^ n ≤ 1 := pow_le_one₀ (by simp) (by norm_num)
      calc ((2⁻¹ : ℝ≥0∞) ^ n) ^ (1 / p.toReal)
          ≤ (1 : ℝ≥0∞) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow hpow1 (by positivity)
        _ = 1 := ENNReal.one_rpow _
    calc ((2⁻¹ : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * (2⁻¹ : ℝ≥0∞) ^ n / (M + 1)
        ≤ (1 * (2⁻¹ : ℝ≥0∞) ^ n) / 1 := by gcongr; exact le_add_self
      _ = (2⁻¹ : ℝ≥0∞) ^ n := by rw [one_mul, div_one]
  have happrox : ∀ n : ℕ, ∃ (N : ℕ) (V : Fin N → Set (EuclideanSpace ℝ (Fin 2))) (c : Fin N → F),
      (∀ i, IsOpen (V i) ∧ Bornology.IsBounded (V i)) ∧ Pairwise (Function.onFun Disjoint V) ∧
      eLpNorm (f₀ - fun y ↦ ∑ i : Fin N, (V i).indicator (fun _ ↦ c i) y) p volume < ε n :=
    fun n ↦ exists_open_disjoint_sum_eLpNorm_sub_lt hp0 hp_top hf₀_mem (hε_pos n)
  choose N V c hV_open_bdd hV_disj hsub using happrox
  let hn : ℕ → EuclideanSpace ℝ (Fin 2) → F :=
    fun n y ↦ ∑ i : Fin (N n), (V n i).indicator (fun _ ↦ c n i) y
  have hhn_sm : ∀ n, StronglyMeasurable (hn n) := fun n ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      stronglyMeasurable_const.indicator (hV_open_bdd n i).1.measurableSet
  have hhn_mem : ∀ n, MemLp (hn n) p volume := fun n ↦ by
    have hdiff_mem : MemLp (f₀ - hn n) p volume := by
      rw [MemLp]
      exact (hsub n).trans ((min_le_left 1 _).trans_lt ENNReal.one_lt_top)
    have h_eq : hn n = f₀ - (f₀ - hn n) := by ext y; simp
    rw [h_eq]
    exact hf₀_mem.sub hdiff_mem
  have hThn_meas : ∀ n, Measurable (lineMaximalAngleOp Θ₁ (hn n)) := fun n ↦
    measurable_of_Ioi fun t ↦ (isOpen_lt_lineMaximalAngleOp_sum_of_isOpen (V n) (c n)
      (fun i ↦ (hV_open_bdd n i).1) (hV_disj n) Θ₁ t).measurableSet
  let E : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun n ↦ {x | (2⁻¹ : ℝ≥0∞) ^ n ≤ lineMaximalAngleOp Θ₂ (f₀ - hn n) x}
  have hE_le : ∀ n, volume (E n) ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦ by
    have h2_pos : 0 < ((2⁻¹ : ℝ≥0∞) ^ n) ^ p.toReal :=
      ENNReal.rpow_pos (ENNReal.pow_pos (by norm_num) n) (ENNReal.pow_ne_top (by norm_num))
    have h2_ne_top : ((2⁻¹ : ℝ≥0∞) ^ n) ^ p.toReal ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg hp_pos.le (ENNReal.pow_ne_top (by norm_num))).ne
    have hcheb : ((2⁻¹ : ℝ≥0∞) ^ n) ^ p.toReal * volume (E n) ≤
        (eLpNorm (lineMaximalAngleOp Θ₂ (f₀ - hn n)) p volume) ^ p.toReal := by
      simpa [E, eNorm_eq_self] using
        mul_meas_ge_le_pow_eLpNorm' volume hp0 hp_top.ne ((2⁻¹ : ℝ≥0∞) ^ n)
          (f := lineMaximalAngleOp Θ₂ (f₀ - hn n))
    have hdiff_mem : MemLp (f₀ - hn n) p volume := hf₀_mem.sub (hhn_mem n)
    have hM_mul : eLpNorm (lineMaximalAngleOp Θ₂ (f₀ - hn n)) p volume ≤
        ((2⁻¹ : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * (2⁻¹ : ℝ≥0∞) ^ n := by
      calc eLpNorm (lineMaximalAngleOp Θ₂ (f₀ - hn n)) p volume
          ≤ M * eLpNorm (f₀ - hn n) p volume :=
            eLpNorm_lineMaximalAngleOp_le_mul hp0 hp_top hM hdiff_mem
        _ ≤ M * ε n := mul_le_mul_right (hsub n).le M
        _ ≤ M * ((((2⁻¹ : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * (2⁻¹ : ℝ≥0∞) ^ n) / (M + 1)) :=
            mul_le_mul_right (min_le_right 1 _) M
        _ = (M / (M + 1)) * (((2⁻¹ : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * (2⁻¹ : ℝ≥0∞) ^ n) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
            ac_rfl
        _ ≤ 1 * (((2⁻¹ : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * (2⁻¹ : ℝ≥0∞) ^ n) := by
            gcongr
            exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
        _ = ((2⁻¹ : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * (2⁻¹ : ℝ≥0∞) ^ n := one_mul _
    have hpow_le : ((2⁻¹ : ℝ≥0∞) ^ n) ^ p.toReal * volume (E n) ≤
        ((2⁻¹ : ℝ≥0∞) ^ n) ^ p.toReal * (2⁻¹ : ℝ≥0∞) ^ n := by
      calc ((2⁻¹ : ℝ≥0∞) ^ n) ^ p.toReal * volume (E n)
          ≤ (eLpNorm (lineMaximalAngleOp Θ₂ (f₀ - hn n)) p volume) ^ p.toReal := hcheb
        _ ≤ (((2⁻¹ : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * (2⁻¹ : ℝ≥0∞) ^ n) ^ p.toReal :=
            ENNReal.rpow_le_rpow hM_mul hp_pos.le
        _ = (((2⁻¹ : ℝ≥0∞) ^ n) ^ (1 / p.toReal)) ^ p.toReal * ((2⁻¹ : ℝ≥0∞) ^ n) ^ p.toReal :=
            ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
        _ = (2⁻¹ : ℝ≥0∞) ^ n * ((2⁻¹ : ℝ≥0∞) ^ n) ^ p.toReal := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
        _ = ((2⁻¹ : ℝ≥0∞) ^ n) ^ p.toReal * (2⁻¹ : ℝ≥0∞) ^ n := mul_comm _ _
    exact (ENNReal.mul_le_mul_iff_right h2_pos.ne' h2_ne_top).mp hpow_le
  have htsum_ne_top : ∑' n : ℕ, volume (E n) ≠ ⊤ := by
    have hle_sum : ∑' n : ℕ, volume (E n) ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n :=
      tsum_le_tsum hE_le
    have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n < ⊤ := by
      rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_lt_top.mpr (by norm_num)
    exact (hle_sum.trans_lt hgeom).ne
  have hae_ev : ∀ᵐ x ∂volume, ∀ᶠ n in atTop,
      lineMaximalAngleOp Θ₂ (f₀ - hn n) x < (2⁻¹ : ℝ≥0∞) ^ n := by
    have hlim0 := measure_limsup_atTop_eq_zero htsum_ne_top
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hlim0
    have hae_not : ∀ᵐ x ∂volume, x ∉ ⋂ n : ℕ, ⋃ i ≥ n, E i :=
      compl_mem_ae_iff.mpr (by simpa using hlim0)
    filter_upwards [hae_not] with x hx
    simp only [Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hx
    rcases hx with ⟨N, hN⟩
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ not_le.mp (hN n hn)⟩
  have hae_tend : ∀ᵐ x ∂volume,
      Tendsto (fun n ↦ lineMaximalAngleOp Θ₁ (hn n) x) atTop (nhds (lineMaximalAngleOp Θ₁ f₀ x))
        := by
    filter_upwards [hae_ev] with x hx
    have hc_tend : Tendsto (fun n ↦ lineMaximalAngleOp Θ₁ (f₀ - hn n) x) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
        (Eventually.of_forall fun _ ↦ bot_le) ?_
      exact hx.mono fun n hn_lt ↦ (lineMaximalAngleOp_mono_angles h (f₀ - hn n) x).trans hn_lt.le
    have hsub1 : ∀ n, lineMaximalAngleOp Θ₁ f₀ x - lineMaximalAngleOp Θ₁ (f₀ - hn n) x ≤
        lineMaximalAngleOp Θ₁ (hn n) x := fun n ↦ by
      refine tsub_le_iff_right.mpr ?_
      have hf_eq : f₀ = hn n + (f₀ - hn n) := by ext y; simp
      calc lineMaximalAngleOp Θ₁ f₀ x
          = lineMaximalAngleOp Θ₁ (hn n + (f₀ - hn n)) x := by rw [← hf_eq]
        _ ≤ lineMaximalAngleOp Θ₁ (hn n) x + lineMaximalAngleOp Θ₁ (f₀ - hn n) x :=
            lineMaximalAngleOp_add_le Θ₁ (hhn_sm n) x
    have hsub2 : ∀ n, lineMaximalAngleOp Θ₁ (hn n) x ≤
        lineMaximalAngleOp Θ₁ f₀ x + lineMaximalAngleOp Θ₁ (f₀ - hn n) x := fun n ↦ by
      have hhn_eq : hn n = f₀ + (-(f₀ - hn n)) := by ext y; simp
      have hneg_op : lineMaximalAngleOp Θ₁ (-(f₀ - hn n)) x =
          lineMaximalAngleOp Θ₁ (f₀ - hn n) x := by
        simp [lineMaximalAngleOp_def, eNorm_sub_rev]
      calc lineMaximalAngleOp Θ₁ (hn n) x
          = lineMaximalAngleOp Θ₁ (f₀ + (-(f₀ - hn n))) x := by rw [← hhn_eq]
        _ ≤ lineMaximalAngleOp Θ₁ f₀ x + lineMaximalAngleOp Θ₁ (-(f₀ - hn n)) x :=
            lineMaximalAngleOp_add_le Θ₁ hf₀_sm x
        _ = lineMaximalAngleOp Θ₁ f₀ x + lineMaximalAngleOp Θ₁ (f₀ - hn n) x := by rw [hneg_op]
    have hlow : Tendsto (fun n ↦ lineMaximalAngleOp Θ₁ f₀ x - lineMaximalAngleOp Θ₁ (f₀ - hn n) x)
        atTop (nhds (lineMaximalAngleOp Θ₁ f₀ x)) := by
      simpa [tsub_zero] using ENNReal.Tendsto.sub tendsto_const_nhds hc_tend (Or.inr (by simp))
    have hhi : Tendsto (fun n ↦ lineMaximalAngleOp Θ₁ f₀ x + lineMaximalAngleOp Θ₁ (f₀ - hn n) x)
        atTop (nhds (lineMaximalAngleOp Θ₁ f₀ x)) := by
      simpa [add_zero] using Filter.Tendsto.add tendsto_const_nhds hc_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhi
      (Eventually.of_forall hsub1) (Eventually.of_forall hsub2)
  have hε_tend : Tendsto ε atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall hε_le_pow)
  exact ⟨f₀, hn, ε, hf₀_sm, hf₀_mem, hf₀_el, hT_ae, hhn_sm, hhn_mem, hThn_meas, hsub,
    hε_tend, hae_tend⟩

private lemma aestronglyMeasurable_lineMaximalAngleOp_of_bounded
    {F : Type*} [NormedAddCommGroup F] {Θ : Set ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p < ⊤) (hM : lineMaximalAngleLpNormOn F Θ p < ⊤)
    {f : EuclideanSpace ℝ (Fin 2) → F} (hf : MemLp f p volume) :
    AEStronglyMeasurable (lineMaximalAngleOp Θ f) volume := by
  obtain ⟨_, _, _, _, _, _, hT_ae, _, _, hThn_meas, _, _, hae_tend⟩ :=
    exists_approx_lineMaximalAngleOp Subset.rfl hp0 hp_top hM hf
  exact (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hThn_meas n).aestronglyMeasurable) hae_tend).congr hT_ae.symm

private lemma eLpNorm_lineMaximalAngleOp_le_of_subset {F : Type*} [NormedAddCommGroup F]
    {Θ₁ Θ₂ : Set ℝ} (h : Θ₁ ⊆ Θ₂) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p < ⊤)
    (hM : lineMaximalAngleLpNormOn F Θ₂ p < ⊤) {f : EuclideanSpace ℝ (Fin 2) → F}
    (hf : MemLp f p volume) :
    eLpNorm (lineMaximalAngleOp Θ₁ f) p volume ≤
      lineMaximalAngleLpNormOn F Θ₂ p * eLpNorm f p volume := by
  let M : ℝ≥0∞ := lineMaximalAngleLpNormOn F Θ₂ p
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top.ne
  obtain ⟨f₀, hn, ε, hf₀_sm, hf₀_mem, hf₀_el, hT_ae, hhn_sm, hhn_mem, hThn_meas,
    hsub, hε_tend, hae_tend⟩ := exists_approx_lineMaximalAngleOp h hp0 hp_top hM hf
  have hThn_le : ∀ n, eLpNorm (lineMaximalAngleOp Θ₁ (hn n)) p volume ≤
      M * eLpNorm (hn n) p volume := fun n ↦ by
    calc eLpNorm (lineMaximalAngleOp Θ₁ (hn n)) p volume
        ≤ eLpNorm (lineMaximalAngleOp Θ₂ (hn n)) p volume :=
          eLpNorm_mono_eNorm (hThn_meas n).aestronglyMeasurable
            fun x ↦ lineMaximalAngleOp_mono_angles h (hn n) x
      _ ≤ M * eLpNorm (hn n) p volume :=
          eLpNorm_lineMaximalAngleOp_le_mul hp0 hp_top hM (hhn_mem n)
  have hTf₀_ae_meas : AEStronglyMeasurable (lineMaximalAngleOp Θ₁ f₀) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hThn_meas n).aestronglyMeasurable) hae_tend
  have hfatou : (eLpNorm (lineMaximalAngleOp Θ₁ f₀) p volume) ^ p.toReal ≤
      Filter.liminf (fun n ↦ (eLpNorm (lineMaximalAngleOp Θ₁ (hn n)) p volume) ^ p.toReal)
        atTop := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne hTf₀_ae_meas,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hae_liminf : (fun x ↦ ‖lineMaximalAngleOp Θ₁ f₀ x‖ₑ ^ p.toReal) =ᵐ[volume]
        fun x ↦ Filter.liminf (fun n ↦ ‖lineMaximalAngleOp Θ₁ (hn n) x‖ₑ ^ p.toReal) atTop := by
      filter_upwards [hae_tend] with x hx
      have hx' : Tendsto (fun n ↦ (lineMaximalAngleOp Θ₁ (hn n) x) ^ p.toReal)
          atTop (nhds ((lineMaximalAngleOp Θ₁ f₀ x) ^ p.toReal)) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp hx
      simpa [eNorm_eq_self] using hx'.liminf_eq.symm
    have hmeas_pow : ∀ n, Measurable fun x ↦ ‖lineMaximalAngleOp Θ₁ (hn n) x‖ₑ ^ p.toReal :=
      fun n ↦ ((hThn_meas n).eNorm).pow_const p.toReal
    calc ∫⁻ x, ‖lineMaximalAngleOp Θ₁ f₀ x‖ₑ ^ p.toReal
        = ∫⁻ x, Filter.liminf (fun n ↦ ‖lineMaximalAngleOp Θ₁ (hn n) x‖ₑ ^ p.toReal) atTop :=
          lintegral_congr_ae hae_liminf
      _ ≤ Filter.liminf (fun n ↦ ∫⁻ x, ‖lineMaximalAngleOp Θ₁ (hn n) x‖ₑ ^ p.toReal) atTop :=
          lintegral_liminf_le hmeas_pow
      _ = Filter.liminf
            (fun n ↦ (eLpNorm (lineMaximalAngleOp Θ₁ (hn n)) p volume) ^ p.toReal) atTop := by
          refine congrArg (fun u ↦ Filter.liminf u atTop) (funext fun n ↦ ?_)
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne
              (hThn_meas n).aestronglyMeasurable,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hhn_lim : Tendsto (fun n ↦ (M * eLpNorm (hn n) p volume) ^ p.toReal) atTop
      (nhds ((M * eLpNorm f₀ p volume) ^ p.toReal)) := by
    have heLp_hn_tend : Tendsto (fun n ↦ eLpNorm (hn n) p volume) atTop
        (nhds (eLpNorm f₀ p volume)) := by
      by_cases hp1 : 1 ≤ p
      · have hlow : ∀ n, eLpNorm f₀ p volume - ε n ≤ eLpNorm (hn n) p volume := fun n ↦ by
          have hf_eq : f₀ = hn n + (f₀ - hn n) := by ext y; simp
          have htri : eLpNorm f₀ p volume ≤
              eLpNorm (hn n) p volume + eLpNorm (f₀ - hn n) p volume := by
            conv_lhs => rw [hf_eq]
            exact eLpNorm_add_le hp1
          exact tsub_le_iff_right.mpr (htri.trans (add_le_add_right (hsub n).le _))
        have hhi : ∀ n, eLpNorm (hn n) p volume ≤ eLpNorm f₀ p volume + ε n := fun n ↦ by
          have h_eq : hn n = f₀ + (-(f₀ - hn n)) := by ext y; simp
          have htri : eLpNorm (hn n) p volume ≤
              eLpNorm f₀ p volume + eLpNorm (-(f₀ - hn n)) p volume := by
            conv_lhs => rw [h_eq]
            exact eLpNorm_add_le hp1
          rw [eLpNorm_neg] at htri
          exact htri.trans (add_le_add_right (hsub n).le _)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa [tsub_zero] using
            ENNReal.Tendsto.sub tendsto_const_nhds hε_tend (Or.inr (by simp)))
          (by simpa [add_zero] using Filter.Tendsto.add tendsto_const_nhds hε_tend)
          (Eventually.of_forall hlow) (Eventually.of_forall hhi)
      · have hp_le_one : p.toReal ≤ 1 := by
          have hlt1 : p < 1 := not_le.mp hp1
          simpa using ENNReal.toReal_mono (by norm_num) hlt1.le
        have hdiff_pow : ∀ n, ∫⁻ y, ‖(f₀ - hn n) y‖ₑ ^ p.toReal ≤ (ε n) ^ p.toReal := fun n ↦ by
          have heq_pow : ∫⁻ y, ‖(f₀ - hn n) y‖ₑ ^ p.toReal =
              (eLpNorm (f₀ - hn n) p volume) ^ p.toReal := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne
                (hf₀_sm.sub (hhn_sm n)).aestronglyMeasurable,
              ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
          rw [heq_pow]
          exact ENNReal.rpow_le_rpow (hsub n).le hp_pos.le
        have hpow_low : ∀ n, (eLpNorm f₀ p volume) ^ p.toReal - (ε n) ^ p.toReal ≤
            (eLpNorm (hn n) p volume) ^ p.toReal := fun n ↦ by
          refine tsub_le_iff_right.mpr ?_
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne hf₀_sm.aestronglyMeasurable,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne (hhn_sm n).aestronglyMeasurable,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
          have hpt : ∀ y, ‖f₀ y‖ₑ ^ p.toReal ≤
              ‖hn n y‖ₑ ^ p.toReal + ‖(f₀ - hn n) y‖ₑ ^ p.toReal := fun y ↦ by
            have htri : ‖f₀ y‖ₑ ≤ ‖hn n y‖ₑ + ‖(f₀ - hn n) y‖ₑ := by
              simpa [Pi.sub_apply, add_sub_cancel] using eNorm_add_le (hn n y) (f₀ y - hn n y)
            exact (ENNReal.rpow_le_rpow htri hp_pos.le).trans
              (ENNReal.rpow_add_le_add_rpow _ _ hp_pos.le hp_le_one)
          calc ∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal
              ≤ ∫⁻ y, ‖hn n y‖ₑ ^ p.toReal + ‖(f₀ - hn n) y‖ₑ ^ p.toReal := lintegral_mono hpt
            _ = (∫⁻ y, ‖hn n y‖ₑ ^ p.toReal) + ∫⁻ y, ‖(f₀ - hn n) y‖ₑ ^ p.toReal :=
                lintegral_add_left ((hhn_sm n).eNorm.pow_const p.toReal) _
            _ ≤ (∫⁻ y, ‖hn n y‖ₑ ^ p.toReal) + (ε n) ^ p.toReal :=
                add_le_add_right (hdiff_pow n) _
        have hpow_hi : ∀ n, (eLpNorm (hn n) p volume) ^ p.toReal ≤
            (eLpNorm f₀ p volume) ^ p.toReal + (ε n) ^ p.toReal := fun n ↦ by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne hf₀_sm.aestronglyMeasurable,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top.ne (hhn_sm n).aestronglyMeasurable,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
          have hpt : ∀ y, ‖hn n y‖ₑ ^ p.toReal ≤
              ‖f₀ y‖ₑ ^ p.toReal + ‖(f₀ - hn n) y‖ₑ ^ p.toReal := fun y ↦ by
            have htri : ‖hn n y‖ₑ ≤ ‖f₀ y‖ₑ + ‖(f₀ - hn n) y‖ₑ := by
              simpa [Pi.sub_apply] using
                (eNorm_sub_le (a := f₀ y) (b := f₀ y - hn n y))
            exact (ENNReal.rpow_le_rpow htri hp_pos.le).trans
              (ENNReal.rpow_add_le_add_rpow _ _ hp_pos.le hp_le_one)
          calc ∫⁻ y, ‖hn n y‖ₑ ^ p.toReal
              ≤ ∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal + ‖(f₀ - hn n) y‖ₑ ^ p.toReal := lintegral_mono hpt
            _ = (∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal) + ∫⁻ y, ‖(f₀ - hn n) y‖ₑ ^ p.toReal :=
                lintegral_add_left (hf₀_sm.eNorm.pow_const p.toReal) _
            _ ≤ (∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal) + (ε n) ^ p.toReal :=
                add_le_add_right (hdiff_pow n) _
        have hε_pow_tend : Tendsto (fun n ↦ (ε n) ^ p.toReal) atTop (nhds 0) := by
          have hc : Tendsto (fun x : ℝ≥0∞ ↦ x ^ p.toReal) (nhds 0) (nhds ((0 : ℝ≥0∞) ^ p.toReal)) :=
            ENNReal.continuous_rpow_const.tendsto 0
          rw [ENNReal.zero_rpow_of_pos hp_pos] at hc
          exact hc.comp hε_tend
        have hpow_tend : Tendsto (fun n ↦ (eLpNorm (hn n) p volume) ^ p.toReal) atTop
            (nhds ((eLpNorm f₀ p volume) ^ p.toReal)) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le'
            (by simpa [tsub_zero] using
              ENNReal.Tendsto.sub tendsto_const_nhds hε_pow_tend (Or.inr (by simp)))
            (by simpa [add_zero] using Filter.Tendsto.add tendsto_const_nhds hε_pow_tend)
            (Eventually.of_forall hpow_low) (Eventually.of_forall hpow_hi)
        have hinv : Tendsto (fun n ↦ ((eLpNorm (hn n) p volume) ^ p.toReal) ^ (1 / p.toReal))
            atTop (nhds (((eLpNorm f₀ p volume) ^ p.toReal) ^ (1 / p.toReal))) :=
          (ENNReal.continuous_rpow_const.tendsto _).comp hpow_tend
        have hsimp : (fun n ↦ ((eLpNorm (hn n) p volume) ^ p.toReal) ^ (1 / p.toReal)) =
            fun n ↦ eLpNorm (hn n) p volume := funext fun n ↦ by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        rw [hsimp, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hinv
        exact hinv
    have hM_tend : Tendsto (fun n ↦ M * eLpNorm (hn n) p volume) atTop
        (nhds (M * eLpNorm f₀ p volume)) :=
      ENNReal.Tendsto.const_mul heLp_hn_tend (Or.inr hM.ne)
    exact (ENNReal.continuous_rpow_const.tendsto _).comp hM_tend
  have hpow_final : (eLpNorm (lineMaximalAngleOp Θ₁ f₀) p volume) ^ p.toReal ≤
      (M * eLpNorm f₀ p volume) ^ p.toReal := by
    calc (eLpNorm (lineMaximalAngleOp Θ₁ f₀) p volume) ^ p.toReal
        ≤ Filter.liminf
            (fun n ↦ (eLpNorm (lineMaximalAngleOp Θ₁ (hn n)) p volume) ^ p.toReal) atTop := hfatou
      _ ≤ Filter.liminf (fun n ↦ (M * eLpNorm (hn n) p volume) ^ p.toReal) atTop := by
          refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦
            ENNReal.rpow_le_rpow (hThn_le n) hp_pos.le) (by isBoundedDefault) (by isBoundedDefault)
      _ = (M * eLpNorm f₀ p volume) ^ p.toReal := hhn_lim.liminf_eq
  rw [ENNReal.rpow_le_rpow_iff hp_pos] at hpow_final
  rw [eLpNorm_congr_ae hT_ae, ← hf₀_el]
  exact hpow_final

/-- Monotonicity of `lineMaximalAngleLpNormOn` with respect to the angle set for `p < ∞`. -/
theorem lineMaximalAngleLpNormOn_mono {F : Type*} [NormedAddCommGroup F]
    {Θ₁ Θ₂ : Set ℝ} (h : Θ₁ ⊆ Θ₂) {p : ℝ≥0∞} (hp_top : p < ⊤) :
    lineMaximalAngleLpNormOn F Θ₁ p ≤ lineMaximalAngleLpNormOn F Θ₂ p := by
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hM : lineMaximalAngleLpNormOn F Θ₂ p = ⊤
  · rw [hM]; exact le_top
  have hM_lt : lineMaximalAngleLpNormOn F Θ₂ p < ⊤ := lt_top_iff_ne_top.mpr hM
  rw [lineMaximalAngleLpNormOn_def]
  refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
  have hle := eLpNorm_lineMaximalAngleOp_le_of_subset h hp0 hp_top hM_lt hf
  exact (ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl hf.eLpNorm_lt_top.ne)).mpr hle

/-- Monotonicity of `lineMaximalLpNormOn` with respect to the slope set for `p < ∞`. -/
theorem lineMaximalLpNormOn_mono_slopes {F : Type*} [NormedAddCommGroup F]
    {Ω₁ Ω₂ : Set ℝ} (h : Ω₁ ⊆ Ω₂) {p : ℝ≥0∞} (hp_top : p < ⊤) :
    lineMaximalLpNormOn F Ω₁ p ≤ lineMaximalLpNormOn F Ω₂ p := by
  rw [lineMaximalLpNormOn_eq_angleLpNormOn, lineMaximalLpNormOn_eq_angleLpNormOn]
  exact lineMaximalAngleLpNormOn_mono (image_mono h) hp_top

private lemma eLpNorm_top_max_le {α : Type*} {m₀ : MeasurableSpace α} {μ : Measure α}
    {g₁ g₂ : α → ℝ≥0∞} (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ) :
    eLpNorm (fun x ↦ max (g₁ x) (g₂ x)) ⊤ μ ≤ max (eLpNorm g₁ ⊤ μ) (eLpNorm g₂ ⊤ μ) := by
  have hsup : (fun x ↦ max (g₁ x) (g₂ x)) = g₁ ⊔ g₂ := rfl
  rw [hsup, eLpNorm_exponent_top (hg₁.sup hg₂), eLpNorm_exponent_top hg₁,
    eLpNorm_exponent_top hg₂]
  simp only [eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_self]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_le_essSup (f := g₁) (μ := μ), ae_le_essSup (f := g₂) (μ := μ)]
    with x hx1 hx2
  exact max_le_max hx1 hx2

lemma lineMaximalAngleOp_union {F : Type*} [NormedAddCommGroup F] (Θ₁ Θ₂ : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    lineMaximalAngleOp (Θ₁ ∪ Θ₂) f x =
      max (lineMaximalAngleOp Θ₁ f x) (lineMaximalAngleOp Θ₂ f x) := by
  refine le_antisymm ?_
    (max_le (lineMaximalAngleOp_mono_angles subset_union_left f x)
      (lineMaximalAngleOp_mono_angles subset_union_right f x))
  rw [lineMaximalAngleOp_le_iff]
  rintro θ (h1 | h2) h hh
  · exact (avg_le_lineMaximalAngleOp h1 hh x).trans (le_max_left _ _)
  · exact (avg_le_lineMaximalAngleOp h2 hh x).trans (le_max_right _ _)

lemma directionalMaximalAngleOpOn_union {F : Type*} [NormedAddCommGroup F] (Θ₁ Θ₂ : Set ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    directionalMaximalAngleOpOn (Θ₁ ∪ Θ₂) f x =
      max (directionalMaximalAngleOpOn Θ₁ f x) (directionalMaximalAngleOpOn Θ₂ f x) := by
  refine le_antisymm ?_
    (max_le (directionalMaximalAngleOpOn_mono_angles subset_union_left f x)
      (directionalMaximalAngleOpOn_mono_angles subset_union_right f x))
  rw [directionalMaximalAngleOpOn_le_iff]
  rintro R (h1 | h2) hx
  · exact (avg_le_directionalMaximalAngleOpOn h1 hx).trans (le_max_left _ _)
  · exact (avg_le_directionalMaximalAngleOpOn h2 hx).trans (le_max_right _ _)

/-- Finite-union stability of `IsLineMaximalAngleBoundedOn` for `p < ∞`. -/
theorem isLineMaximalAngleBoundedOn_union {F : Type*} [NormedAddCommGroup F]
    {Θ₁ Θ₂ : Set ℝ} {p : ℝ≥0∞} (hp_top : p < ⊤) :
    IsLineMaximalAngleBoundedOn F (Θ₁ ∪ Θ₂) p ↔
      IsLineMaximalAngleBoundedOn F Θ₁ p ∧ IsLineMaximalAngleBoundedOn F Θ₂ p := by
  by_cases hp0 : p = 0
  · subst hp0; simp [isLineMaximalAngleBoundedOn_def]
  simp only [isLineMaximalAngleBoundedOn_def]
  constructor
  · intro hU
    exact ⟨(lineMaximalAngleLpNormOn_mono subset_union_left hp_top).trans_lt hU,
      (lineMaximalAngleLpNormOn_mono subset_union_right hp_top).trans_lt hU⟩
  · rintro ⟨h1, h2⟩
    let M₁ := lineMaximalAngleLpNormOn F Θ₁ p
    let M₂ := lineMaximalAngleLpNormOn F Θ₂ p
    have hnorm_le : lineMaximalAngleLpNormOn F (Θ₁ ∪ Θ₂) p ≤ p.LpAddConst * (M₁ + M₂) := by
      rw [lineMaximalAngleLpNormOn_def]
      refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
      have hm1 := aestronglyMeasurable_lineMaximalAngleOp_of_bounded hp0 hp_top h1 hf
      have hm2 := aestronglyMeasurable_lineMaximalAngleOp_of_bounded hp0 hp_top h2 hf
      have hle1 := eLpNorm_lineMaximalAngleOp_le_mul hp0 hp_top h1 hf
      have hle2 := eLpNorm_lineMaximalAngleOp_le_mul hp0 hp_top h2 hf
      have hpt : ∀ x, ‖lineMaximalAngleOp (Θ₁ ∪ Θ₂) f x‖ₑ ≤
          ‖(lineMaximalAngleOp Θ₁ f + lineMaximalAngleOp Θ₂ f) x‖ₑ := fun x ↦ by
        rw [lineMaximalAngleOp_union, eNorm_eq_self, eNorm_eq_self]
        exact max_le (le_add_right le_rfl) (le_add_left le_rfl)
      have hop_meas : AEStronglyMeasurable (lineMaximalAngleOp (Θ₁ ∪ Θ₂) f) volume := by
        have h_eq : lineMaximalAngleOp (Θ₁ ∪ Θ₂) f =
            fun x ↦ max (lineMaximalAngleOp Θ₁ f x) (lineMaximalAngleOp Θ₂ f x) :=
          funext (lineMaximalAngleOp_union Θ₁ Θ₂ f)
        rw [h_eq]
        exact hm1.sup hm2
      have heLp : eLpNorm (lineMaximalAngleOp (Θ₁ ∪ Θ₂) f) p volume ≤
          (p.LpAddConst * (M₁ + M₂)) * eLpNorm f p volume := by
        calc eLpNorm (lineMaximalAngleOp (Θ₁ ∪ Θ₂) f) p volume
            ≤ eLpNorm (lineMaximalAngleOp Θ₁ f + lineMaximalAngleOp Θ₂ f) p volume :=
              eLpNorm_mono_eNorm hop_meas hpt
          _ ≤ p.LpAddConst *
                (eLpNorm (lineMaximalAngleOp Θ₁ f) p volume +
                  eLpNorm (lineMaximalAngleOp Θ₂ f) p volume) := eLpNorm_add_le' p
          _ ≤ p.LpAddConst * (M₁ * eLpNorm f p volume + M₂ * eLpNorm f p volume) :=
              mul_le_mul_right (add_le_add hle1 hle2) _
          _ = (p.LpAddConst * (M₁ + M₂)) * eLpNorm f p volume := by ring
      exact (ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl hf.eLpNorm_lt_top.ne)).mpr heLp
    exact hnorm_le.trans_lt (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
      (ENNReal.add_lt_top.mpr ⟨h1, h2⟩))

/-- Finite-union stability of `IsLineMaximalBoundedOn` for `p < ∞`. -/
theorem isLineMaximalBoundedOn_union {F : Type*} [NormedAddCommGroup F]
    {Ω₁ Ω₂ : Set ℝ} {p : ℝ≥0∞} (hp_top : p < ⊤) :
    IsLineMaximalBoundedOn F (Ω₁ ∪ Ω₂) p ↔
      IsLineMaximalBoundedOn F Ω₁ p ∧ IsLineMaximalBoundedOn F Ω₂ p := by
  simp only [isLineMaximalBoundedOn_iff_angleBoundedOn, Set.image_union]
  exact isLineMaximalAngleBoundedOn_union hp_top

/-- Finite-union stability of `IsDirectionalMaximalAngleBoundedOn` for all `p : ℝ≥0∞`. -/
theorem isDirectionalMaximalAngleBoundedOn_union {F : Type*} [NormedAddCommGroup F]
    {Θ₁ Θ₂ : Set ℝ} {p : ℝ≥0∞} :
    IsDirectionalMaximalAngleBoundedOn F (Θ₁ ∪ Θ₂) p ↔
      IsDirectionalMaximalAngleBoundedOn F Θ₁ p ∧ IsDirectionalMaximalAngleBoundedOn F Θ₂ p := by
  by_cases hp0 : p = 0
  · subst hp0; simp [isDirectionalMaximalAngleBoundedOn_def]
  by_cases hp_top : p = ⊤
  · subst hp_top
    simp only [isDirectionalMaximalAngleBoundedOn_def]
    constructor
    · intro hU
      have hle : ∀ Θ : Set ℝ, Θ ⊆ Θ₁ ∪ Θ₂ →
          directionalMaximalAngleLpNormOn F Θ ⊤ ≤
            directionalMaximalAngleLpNormOn F (Θ₁ ∪ Θ₂) ⊤ := by
        intro Θ hsub
        rw [directionalMaximalAngleLpNormOn_def, directionalMaximalAngleLpNormOn_def]
        refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
        have htop_le : eLpNorm (directionalMaximalAngleOpOn Θ f) ⊤ volume ≤
            eLpNorm (directionalMaximalAngleOpOn (Θ₁ ∪ Θ₂) f) ⊤ volume := by
          rw [eLpNorm_exponent_top
              (measurable_directionalMaximalAngleOpOn Θ f).aestronglyMeasurable,
            eLpNorm_exponent_top
              (measurable_directionalMaximalAngleOpOn (Θ₁ ∪ Θ₂) f).aestronglyMeasurable]
          simp only [eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_self]
          exact essSup_mono_ae (Eventually.of_forall fun x ↦
            directionalMaximalAngleOpOn_mono_angles hsub f x)
        exact (ENNReal.div_le_div_right htop_le _).trans
          (le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne le_rfl)))
      exact ⟨(hle Θ₁ subset_union_left).trans_lt hU,
        (hle Θ₂ subset_union_right).trans_lt hU⟩
    · rintro ⟨h1, h2⟩
      set M := max (directionalMaximalAngleLpNormOn F Θ₁ ⊤)
        (directionalMaximalAngleLpNormOn F Θ₂ ⊤)
      have hM_lt : M < ⊤ := max_lt h1 h2
      have hnorm_le : directionalMaximalAngleLpNormOn F (Θ₁ ∪ Θ₂) ⊤ ≤ M := by
        rw [directionalMaximalAngleLpNormOn_def]
        refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
        have hle1 : eLpNorm (directionalMaximalAngleOpOn Θ₁ f) ⊤ volume ≤
            M * eLpNorm f ⊤ volume := by
          have hd : eLpNorm (directionalMaximalAngleOpOn Θ₁ f) ⊤ volume /
              eLpNorm f ⊤ volume ≤ directionalMaximalAngleLpNormOn F Θ₁ ⊤ := by
            rw [directionalMaximalAngleLpNormOn_def]
            exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne le_rfl))
          exact (ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl hf.eLpNorm_lt_top.ne)).mp
            (hd.trans (le_max_left _ _))
        have hle2 : eLpNorm (directionalMaximalAngleOpOn Θ₂ f) ⊤ volume ≤
            M * eLpNorm f ⊤ volume := by
          have hd : eLpNorm (directionalMaximalAngleOpOn Θ₂ f) ⊤ volume /
              eLpNorm f ⊤ volume ≤ directionalMaximalAngleLpNormOn F Θ₂ ⊤ := by
            rw [directionalMaximalAngleLpNormOn_def]
            exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne le_rfl))
          exact (ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl hf.eLpNorm_lt_top.ne)).mp
            (hd.trans (le_max_right _ _))
        have hu : directionalMaximalAngleOpOn (Θ₁ ∪ Θ₂) f =
            fun x ↦ max (directionalMaximalAngleOpOn Θ₁ f x)
              (directionalMaximalAngleOpOn Θ₂ f x) :=
          funext (directionalMaximalAngleOpOn_union Θ₁ Θ₂ f)
        have htop_le : eLpNorm (directionalMaximalAngleOpOn (Θ₁ ∪ Θ₂) f) ⊤ volume ≤
            M * eLpNorm f ⊤ volume := by
          rw [hu]
          exact (eLpNorm_top_max_le
            (measurable_directionalMaximalAngleOpOn Θ₁ f).aestronglyMeasurable
            (measurable_directionalMaximalAngleOpOn Θ₂ f).aestronglyMeasurable).trans
            (max_le hle1 hle2)
        exact (ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl hf.eLpNorm_lt_top.ne)).mpr htop_le
      exact hnorm_le.trans_lt hM_lt
  simp only [isDirectionalMaximalAngleBoundedOn_def]
  constructor
  · intro hU
    exact ⟨(directionalMaximalAngleLpNormOn_mono subset_union_left p).trans_lt hU,
      (directionalMaximalAngleLpNormOn_mono subset_union_right p).trans_lt hU⟩
  · rintro ⟨h1, h2⟩
    let M₁ := directionalMaximalAngleLpNormOn F Θ₁ p
    let M₂ := directionalMaximalAngleLpNormOn F Θ₂ p
    have hnorm_le : directionalMaximalAngleLpNormOn F (Θ₁ ∪ Θ₂) p ≤ p.LpAddConst * (M₁ + M₂) := by
      rw [directionalMaximalAngleLpNormOn_def]
      refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hne ↦ ?_
      have hle1 : eLpNorm (directionalMaximalAngleOpOn Θ₁ f) p volume ≤
          M₁ * eLpNorm f p volume := by
        have hd : eLpNorm (directionalMaximalAngleOpOn Θ₁ f) p volume / eLpNorm f p volume ≤
            directionalMaximalAngleLpNormOn F Θ₁ p := by
          rw [directionalMaximalAngleLpNormOn_def]
          exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne le_rfl))
        exact (ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl hf.eLpNorm_lt_top.ne)).mp hd
      have hle2 : eLpNorm (directionalMaximalAngleOpOn Θ₂ f) p volume ≤
          M₂ * eLpNorm f p volume := by
        have hd : eLpNorm (directionalMaximalAngleOpOn Θ₂ f) p volume / eLpNorm f p volume ≤
            directionalMaximalAngleLpNormOn F Θ₂ p := by
          rw [directionalMaximalAngleLpNormOn_def]
          exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hne le_rfl))
        exact (ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl hf.eLpNorm_lt_top.ne)).mp hd
      have hpt : ∀ x, ‖directionalMaximalAngleOpOn (Θ₁ ∪ Θ₂) f x‖ₑ ≤
          ‖(directionalMaximalAngleOpOn Θ₁ f + directionalMaximalAngleOpOn Θ₂ f) x‖ₑ := fun x ↦ by
        rw [directionalMaximalAngleOpOn_union, eNorm_eq_self, eNorm_eq_self]
        exact max_le (le_add_right le_rfl) (le_add_left le_rfl)
      have heLp : eLpNorm (directionalMaximalAngleOpOn (Θ₁ ∪ Θ₂) f) p volume ≤
          (p.LpAddConst * (M₁ + M₂)) * eLpNorm f p volume := by
        calc eLpNorm (directionalMaximalAngleOpOn (Θ₁ ∪ Θ₂) f) p volume
            ≤ eLpNorm (directionalMaximalAngleOpOn Θ₁ f +
                directionalMaximalAngleOpOn Θ₂ f) p volume :=
              eLpNorm_mono_eNorm
                (measurable_directionalMaximalAngleOpOn (Θ₁ ∪ Θ₂) f).aestronglyMeasurable hpt
          _ ≤ p.LpAddConst *
                (eLpNorm (directionalMaximalAngleOpOn Θ₁ f) p volume +
                  eLpNorm (directionalMaximalAngleOpOn Θ₂ f) p volume) := eLpNorm_add_le' p
          _ ≤ p.LpAddConst * (M₁ * eLpNorm f p volume + M₂ * eLpNorm f p volume) :=
              mul_le_mul_right (add_le_add hle1 hle2) _
          _ = (p.LpAddConst * (M₁ + M₂)) * eLpNorm f p volume := by ring
      exact (ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl hf.eLpNorm_lt_top.ne)).mpr heLp
    exact hnorm_le.trans_lt (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
      (ENNReal.add_lt_top.mpr ⟨h1, h2⟩))

/-- Finite-union stability of `IsDirectionalMaximalBoundedOn` for all `p : ℝ≥0∞`. -/
theorem isDirectionalMaximalBoundedOn_union {F : Type*} [NormedAddCommGroup F]
    {Ω₁ Ω₂ : Set ℝ} {p : ℝ≥0∞} :
    IsDirectionalMaximalBoundedOn F (Ω₁ ∪ Ω₂) p ↔
      IsDirectionalMaximalBoundedOn F Ω₁ p ∧ IsDirectionalMaximalBoundedOn F Ω₂ p := by
  simp only [isDirectionalMaximalBoundedOn_iff_angleBoundedOn, Set.image_union]
  exact isDirectionalMaximalAngleBoundedOn_union

/-- Finite-union stability of `IsCenteredDirectionalMaximalBoundedOn` for all `p : ℝ≥0∞`. -/
theorem isCenteredDirectionalMaximalBoundedOn_union {F : Type*} [NormedAddCommGroup F]
    {Ω₁ Ω₂ : Set ℝ} {p : ℝ≥0∞} :
    IsCenteredDirectionalMaximalBoundedOn F (Ω₁ ∪ Ω₂) p ↔
      IsCenteredDirectionalMaximalBoundedOn F Ω₁ p ∧
        IsCenteredDirectionalMaximalBoundedOn F Ω₂ p := by
  simp only [isCenteredDirectionalMaximalBoundedOn_iff]
  exact isDirectionalMaximalBoundedOn_union

end LineMaximalMono

end MeasureTheory
