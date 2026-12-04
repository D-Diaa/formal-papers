module

public import PaperLib.MeasureTheory.Covering.StrongDifferentiation.Defs

import PaperLib.MeasureTheory.Covering.StrongDifferentiation.IteratedMaximal
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Jessen–Marcinkiewicz–Zygmund Strong Differentiation and Planar Lebesgue Density

This module establishes the Jessen–Marcinkiewicz–Zygmund strong differentiation theorem on
`L(1 + log⁺ L)(ℝ²)` and the strong planar rectangle Lebesgue density theorem:

1. **Modular density of continuous compactly supported functions in `L(1 + log⁺ L)(ℝ²)`**:
   `PaperLib.MeasureTheory.exists_continuous_hasCompactSupport_integral_zygmundProfile_lt`
   approximates any `u` satisfying `MemPlanarLLogL u` arbitrarily closely in the `zygmundProfile`
   modular by a continuous compactly supported planar function `v` via bounded-ball clamping,
   dominated convergence, `L¹` compact-support continuous approximation, `1`-Lipschitz clamping,
   and the quasi-triangle inequality for `zygmundProfile`.
2. **Jessen–Marcinkiewicz–Zygmund theorem**:
   `PaperLib.MeasureTheory.ae_rectOscillation_allAxisRects_eq_zero_of_memPlanarLLogL` proves that
   every `f` in `MemPlanarLLogL` has zero upper rectangle oscillation
   `rectOscillation allAxisRects f` almost everywhere on `ℝ × ℝ`, yielding
   `MemPlanarLLogL.mem_rectDiffClass_allAxisRects`, `MemPlanarLLogL.mem_rectDiffClass`,
   almost-everywhere convergence of rectangle averages
   `PaperLib.MeasureTheory.ae_tendsto_rectAvg_of_memPlanarLLogL`, and the bounded-`L¹` corollary
   `PaperLib.MeasureTheory.ae_rectOscillation_allAxisRects_eq_zero_of_integrable_of_bdd`.
3. **Strong rectangle Lebesgue density theorem**:
   `PaperLib.MeasureTheory.ae_rectOscillation_indicator_eq_zero`,
   `PaperLib.MeasureTheory.ae_tendsto_volume_real_inter_div`, and
   `PaperLib.MeasureTheory.ae_restrict_tendsto_volume_real_inter_div_one` establish
   almost-everywhere strong density convergence `volume.real (E ∩ R) / volume.real R → E.indicator
   1 z` along `rectShrinkFilter M z` for every measurable set `E ⊆ ℝ × ℝ` and subfamily
   `M ⊆ allAxisRects`.

## Main declarations

* `PaperLib.MeasureTheory.exists_continuous_hasCompactSupport_integral_zygmundProfile_lt`.
* `PaperLib.MeasureTheory.ae_rectOscillation_allAxisRects_eq_zero_of_memPlanarLLogL`,
  `PaperLib.MeasureTheory.ae_rectOscillation_eq_zero_of_memPlanarLLogL`,
  `PaperLib.MeasureTheory.MemPlanarLLogL.mem_rectDiffClass_allAxisRects`,
  `PaperLib.MeasureTheory.MemPlanarLLogL.mem_rectDiffClass`,
  `PaperLib.MeasureTheory.ae_rectOscillation_allAxisRects_eq_zero_of_integrable_of_bdd`,
  `PaperLib.MeasureTheory.ae_tendsto_rectAvg_of_memPlanarLLogL`.
* `PaperLib.MeasureTheory.ae_rectOscillation_indicator_eq_zero`,
  `PaperLib.MeasureTheory.ae_tendsto_volume_real_inter_div`,
  `PaperLib.MeasureTheory.ae_restrict_tendsto_volume_real_inter_div_one`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Section 1: Continuous Compactly-Supported Modular Approximation in `L(1 + log⁺ L)(ℝ²)` -/

section ModularApproximation

/-- Symmetric clamping of `t : ℝ` to `[-K, K]`. -/
private def clampSym (K t : ℝ) : ℝ :=
  max (-K) (min K t)

private lemma clampSym_zero {K : ℝ} (hK : 0 ≤ K) : clampSym K 0 = 0 := by
  simp only [clampSym, min_eq_right hK, max_eq_right (neg_nonpos.2 hK)]

private lemma continuous_clampSym (K : ℝ) : Continuous (clampSym K) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampSym_eq_of_abs_le {K t : ℝ} (ht : |t| ≤ K) : clampSym K t = t := by
  rcases abs_le.1 ht with ⟨h1, h2⟩
  simp only [clampSym, min_eq_right h2, max_eq_right h1]

private lemma abs_clampSym_le {K : ℝ} (hK : 0 ≤ K) (t : ℝ) : |clampSym K t| ≤ K := by
  refine abs_le.2 ⟨le_max_left (-K) _, max_le (by linarith) (min_le_left K t)⟩

private lemma abs_clampSym_le_abs {K : ℝ} (hK : 0 ≤ K) (t : ℝ) : |clampSym K t| ≤ |t| := by
  rcases le_or_gt |t| K with ht | ht
  · rw [clampSym_eq_of_abs_le ht]
  · exact (abs_clampSym_le hK t).trans ht.le

private lemma abs_sub_clampSym_le_abs {K : ℝ} (hK : 0 ≤ K) (t : ℝ) :
    |t - clampSym K t| ≤ |t| := by
  dsimp only [clampSym]
  rcases lt_trichotomy t (-K) with hlt | rfl | hgt
  · have hmin : min K t = t := min_eq_right (by linarith)
    rw [hmin, max_eq_left hlt.le, abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  · have hmin : min K (-K) = -K := min_eq_right (by linarith)
    rw [hmin, max_self, sub_self, abs_zero]
    exact abs_nonneg _
  · rcases le_or_gt t K with hle | hgtK
    · rw [min_eq_right hle, max_eq_right hgt.le, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left hgtK.le, max_eq_right (by linarith), abs_of_pos (by linarith),
        abs_of_pos (by linarith)]
      linarith

private lemma abs_clampSym_sub_clampSym_le (K x y : ℝ) :
    |clampSym K x - clampSym K y| ≤ |x - y| := by
  have hmin : |min K x - min K y| ≤ |x - y| := by
    rcases le_total K x with hx | hx <;> rcases le_total K y with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right hx, min_eq_right hy]
  refine le_trans ?_ hmin
  dsimp only [clampSym]
  set a := min K x
  set b := min K y
  rcases le_total (-K) a with ha | ha <;> rcases le_total (-K) b with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · simp [max_eq_left ha, max_eq_left hb]

private lemma integrable_zygmundProfile_of_memPlanarLLogL {f : ℝ × ℝ → ℝ}
    (hf : MemPlanarLLogL f) : Integrable (fun z ↦ zygmundProfile (f z)) volume := by
  have hf_orlicz : MemPlanarOrlicz zygmundProfile f := memPlanarLLogL_iff.1 hf
  simpa [Real.norm_eq_abs, zygmundProfile_abs] using hf_orlicz.integrable_comp_norm

/-- Modular approximation in the planar Zygmund class `L(1 + log⁺ L)(ℝ²)`: for every
`u` satisfying `MemPlanarLLogL u` and every `δ > 0`, there exists a continuous compactly supported
function `v : ℝ × ℝ → ℝ` in `MemPlanarLLogL` with `∫ z, zygmundProfile (u z - v z) < δ`. -/
theorem exists_continuous_hasCompactSupport_integral_zygmundProfile_lt
    {u : ℝ × ℝ → ℝ} (hu : MemPlanarLLogL u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℝ × ℝ → ℝ,
      Continuous v ∧ HasCompactSupport v ∧ MemPlanarLLogL v ∧
        ∫ z, zygmundProfile (u z - v z) < δ := by
  have hu_orlicz : MemPlanarOrlicz zygmundProfile u := memPlanarLLogL_iff.1 hu
  have hu_meas : AEStronglyMeasurable u volume := hu_orlicz.aestronglyMeasurable
  have hu_int_L1 : Integrable u volume := hu.integrable
  have hu_int_zyg : Integrable (fun z ↦ zygmundProfile (u z)) volume :=
    integrable_zygmundProfile_of_memPlanarLLogL hu
  let trunc : ℕ → ℝ × ℝ → ℝ := fun n z ↦
    (Metric.ball (0 : ℝ × ℝ) ((n : ℝ) + 1)).indicator (fun w ↦ clampSym ((n : ℝ) + 1) (u w)) z
  have htrunc_meas : ∀ n : ℕ, AEStronglyMeasurable (trunc n) volume := fun n ↦
    (((continuous_clampSym ((n : ℝ) + 1)).comp_aestronglyMeasurable hu_meas)).indicator
      Metric.isOpen_ball.measurableSet
  have htrunc_sub_le : ∀ (n : ℕ) (z : ℝ × ℝ), |u z - trunc n z| ≤ |u z| := fun n z ↦ by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    by_cases hz : z ∈ Metric.ball (0 : ℝ × ℝ) ((n : ℝ) + 1)
    · simpa only [trunc, Set.indicator_of_mem hz] using abs_sub_clampSym_le_abs hn0 (u z)
    · simp only [trunc, Set.indicator_of_notMem hz, sub_zero, le_rfl]
  have hF_meas : ∀ n : ℕ,
      AEStronglyMeasurable (fun z ↦ zygmundProfile (u z - trunc n z)) volume := fun n ↦
    continuous_zygmundProfile.comp_aestronglyMeasurable (hu_meas.sub (htrunc_meas n))
  have hF_bound : ∀ n : ℕ, ∀ᵐ z ∂volume,
      ‖zygmundProfile (u z - trunc n z)‖ ≤ zygmundProfile (u z) := fun n ↦
    Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (zygmundProfile_nonneg _)]
      exact zygmundProfile_mono_abs (htrunc_sub_le n z)
  have hF_lim : ∀ᵐ z ∂volume,
      Filter.Tendsto (fun n : ℕ ↦ zygmundProfile (u z - trunc n z)) Filter.atTop (𝓝 0) :=
    Eventually.of_forall fun z ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (max ‖z‖ |u z|)
      have hev : ∀ᶠ n : ℕ in Filter.atTop, zygmundProfile (u z - trunc n z) = 0 := by
        filter_upwards [Filter.Ici_mem_atTop N] with n hn
        have hn_ge : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        have hz_lt : ‖z‖ < (n : ℝ) + 1 := by linarith [le_max_left ‖z‖ |u z|]
        have hu_lt : |u z| ≤ (n : ℝ) + 1 := by linarith [le_max_right ‖z‖ |u z|]
        have hz_ball : z ∈ Metric.ball (0 : ℝ × ℝ) ((n : ℝ) + 1) := by
          simpa [dist_zero_right] using hz_lt
        simp only [trunc, Set.indicator_of_mem hz_ball, clampSym_eq_of_abs_le hu_lt, sub_self,
          zygmundProfile_apply, abs_zero, zero_mul]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend_int : Filter.Tendsto (fun n : ℕ ↦ ∫ z, zygmundProfile (u z - trunc n z))
      Filter.atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun z ↦ zygmundProfile (u z))
        hF_meas hu_int_zyg hF_bound hF_lim
  have hev_lt : ∀ᶠ n : ℕ in Filter.atTop, ∫ z, zygmundProfile (u z - trunc n z) < δ / 4 :=
    htend_int.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨n, hn_lt⟩ := hev_lt.exists
  let K : ℝ := (n : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  let uK : ℝ × ℝ → ℝ := trunc n
  have huK_abs_le_u : ∀ z : ℝ × ℝ, |uK z| ≤ |u z| := fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℝ × ℝ) K
    · simpa only [uK, trunc, K, Set.indicator_of_mem hz] using abs_clampSym_le_abs hK_pos.le (u z)
    · simp only [uK, trunc, K, Set.indicator_of_notMem hz, abs_zero, abs_nonneg]
  have huK_abs_le_K : ∀ z : ℝ × ℝ, |uK z| ≤ K := fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℝ × ℝ) K
    · simpa only [uK, trunc, K, Set.indicator_of_mem hz] using abs_clampSym_le hK_pos.le (u z)
    · simp only [uK, trunc, K, Set.indicator_of_notMem hz, abs_zero, hK_pos.le]
  have huK_int : Integrable uK volume := by
    refine Integrable.mono' hu_int_L1.norm (htrunc_meas n) (Eventually.of_forall fun z ↦ ?_)
    simpa only [Real.norm_eq_abs] using huK_abs_le_u z
  have huK_zyg : MemPlanarLLogL uK :=
    memPlanarLLogL_of_integrable_of_bdd huK_int
      ⟨K, hK_pos.le, Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using huK_abs_le_K z⟩
  let MK : ℝ := 1 + Real.log (max 1 (2 * K))
  have hMK_pos : 0 < MK := by
    have : 0 ≤ Real.log (max 1 (2 * K)) := Real.log_nonneg (le_max_left 1 _)
    linarith
  obtain ⟨v₀, hv₀_supp, hv₀_L1, hv₀_cont, hv₀_int⟩ :=
    huK_int.exists_hasCompactSupport_integral_sub_le (ε := δ / (8 * MK)) (by positivity)
  let v : ℝ × ℝ → ℝ := clampSym K ∘ v₀
  have hv_cont : Continuous v := (continuous_clampSym K).comp hv₀_cont
  have hv_supp : HasCompactSupport v := hv₀_supp.comp_left (clampSym_zero hK_pos.le)
  have hv_abs_le_K : ∀ z : ℝ × ℝ, |v z| ≤ K := fun z ↦ abs_clampSym_le hK_pos.le (v₀ z)
  have hv_int : Integrable v volume := by
    refine Integrable.mono' hv₀_int.norm hv_cont.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    simpa only [v, Function.comp_apply, Real.norm_eq_abs] using abs_clampSym_le_abs hK_pos.le (v₀ z)
  have hv_zyg : MemPlanarLLogL v :=
    memPlanarLLogL_of_integrable_of_bdd hv_int
      ⟨K, hK_pos.le, Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hv_abs_le_K z⟩
  have hpt_uKv : ∀ z : ℝ × ℝ, zygmundProfile (uK z - v z) ≤ MK * ‖uK z - v₀ z‖ := fun z ↦ by
    have huK_clamp : clampSym K (uK z) = uK z := clampSym_eq_of_abs_le (huK_abs_le_K z)
    have hlip : |uK z - v z| ≤ ‖uK z - v₀ z‖ := by
      rw [Real.norm_eq_abs]
      conv_lhs => rw [← huK_clamp]
      exact abs_clampSym_sub_clampSym_le K (uK z) (v₀ z)
    have h2K : |uK z - v z| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith [huK_abs_le_K z, hv_abs_le_K z])
    have hlog : Real.log (max 1 |uK z - v z|) ≤ Real.log (max 1 (2 * K)) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (max_le_max_left 1 h2K)
    have hlog0 : 0 ≤ Real.log (max 1 |uK z - v z|) := Real.log_nonneg (le_max_left 1 _)
    calc
      zygmundProfile (uK z - v z)
          = |uK z - v z| * (1 + Real.log (max 1 |uK z - v z|)) := zygmundProfile_apply _
      _ ≤ |uK z - v z| * MK := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ ‖uK z - v₀ z‖ * MK := mul_le_mul_of_nonneg_right hlip hMK_pos.le
      _ = MK * ‖uK z - v₀ z‖ := mul_comm _ _
  have hint_uKv : Integrable (fun z ↦ zygmundProfile (uK z - v z)) volume :=
    integrable_zygmundProfile_of_memPlanarLLogL (huK_zyg.sub hv_zyg)
  have hint_uuK : Integrable (fun z ↦ zygmundProfile (u z - uK z)) volume :=
    integrable_zygmundProfile_of_memPlanarLLogL (hu.sub huK_zyg)
  have hint_uv : Integrable (fun z ↦ zygmundProfile (u z - v z)) volume :=
    integrable_zygmundProfile_of_memPlanarLLogL (hu.sub hv_zyg)
  have huKv_lt : ∫ z, zygmundProfile (uK z - v z) < δ / 4 := by
    calc
      ∫ z, zygmundProfile (uK z - v z)
          ≤ ∫ z, MK * ‖uK z - v₀ z‖ :=
        integral_mono hint_uKv ((huK_int.sub hv₀_int).norm.const_mul MK) hpt_uKv
      _ = MK * ∫ z, ‖uK z - v₀ z‖ := integral_const_mul MK _
      _ ≤ MK * (δ / (8 * MK)) := mul_le_mul_of_nonneg_left hv₀_L1 hMK_pos.le
      _ = δ / 8 := by field_simp [hMK_pos.ne']
      _ < δ / 4 := by linarith
  refine ⟨v, hv_cont, hv_supp, hv_zyg, ?_⟩
  have hpt_add : ∀ z : ℝ × ℝ,
      zygmundProfile (u z - v z) ≤
        2 * (zygmundProfile (u z - uK z) + zygmundProfile (uK z - v z)) := fun z ↦ by
    rw [show u z - v z = (u z - uK z) + (uK z - v z) by ring]
    exact zygmundProfile_add_le _ _
  calc
    ∫ z, zygmundProfile (u z - v z)
        ≤ ∫ z, 2 * (zygmundProfile (u z - uK z) + zygmundProfile (uK z - v z)) :=
      integral_mono hint_uv ((hint_uuK.add hint_uKv).const_mul 2) hpt_add
    _ = 2 * ((∫ z, zygmundProfile (u z - uK z)) + ∫ z, zygmundProfile (uK z - v z)) := by
      rw [integral_const_mul, integral_add hint_uuK hint_uKv]
    _ < 2 * (δ / 4 + δ / 4) := by linarith
    _ = δ := by ring

end ModularApproximation

/-! ### Section 2: Jessen–Marcinkiewicz–Zygmund Strong Differentiation Theorem -/

section JMZDifferentiation

private lemma volume_rectOscillation_allAxisRects_gt_le {f : ℝ × ℝ → ℝ}
    (hf : MemPlanarLLogL f) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    volume {z : ℝ × ℝ | ENNReal.ofReal ε < rectOscillation allAxisRects f z} ≤
      ENNReal.ofReal (41 * δ) := by
  let u : ℝ × ℝ → ℝ := fun z ↦ (2 / ε) * f z
  have hu : MemPlanarLLogL u := hf.const_mul (2 / ε)
  obtain ⟨v, hv_cont, -, hv_zyg, hv_int_lt⟩ :=
    exists_continuous_hasCompactSupport_integral_zygmundProfile_lt hu hδ
  let g : ℝ × ℝ → ℝ := (ε / 2) • v
  have hg_cont : Continuous g := continuous_const.smul hv_cont
  have hg_zyg : MemPlanarLLogL g := by
    simpa only [g, Pi.smul_def, smul_eq_mul] using hv_zyg.const_mul (ε / 2)
  have hfg_eq : f - g = (ε / 2) • (u - v) := by
    ext z
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, g, u]
    field_simp [hε.ne']
  have hdiff_zyg : MemPlanarLLogL (u - v) := hu.sub hv_zyg
  have hosc_bound : ∀ z : ℝ × ℝ, rectOscillation allAxisRects f z ≤
      ENNReal.ofReal (ε / 2) *
        (strongRectMaximal (u - v) z + ENNReal.ofReal |(u - v) z|) := fun z ↦ by
    have hf_decomp : f = (f - g) + g := (sub_add_cancel f g).symm
    calc
      rectOscillation allAxisRects f z
          = rectOscillation allAxisRects ((f - g) + g) z := by rw [← hf_decomp]
      _ ≤ rectOscillation allAxisRects (f - g) z + rectOscillation allAxisRects g z :=
        rectOscillation_add_le Subset.rfl (hf.sub hg_zyg).integrable.locallyIntegrable
          hg_zyg.integrable.locallyIntegrable z
      _ = rectOscillation allAxisRects ((ε / 2) • (u - v)) z := by
        rw [rectOscillation_eq_zero_of_continuous Subset.rfl hg_cont z, add_zero, hfg_eq]
      _ = ENNReal.ofReal (ε / 2) * rectOscillation allAxisRects (u - v) z := by
        rw [rectOscillation_smul, abs_of_pos (half_pos hε)]
      _ ≤ ENNReal.ofReal (ε / 2) *
            (strongRectMaximal (u - v) z + ENNReal.ofReal |(u - v) z|) :=
        mul_le_mul_right
          (rectOscillation_le_strongRectMaximal_add Subset.rfl
            hdiff_zyg.integrable.locallyIntegrable z) _
  have hsub : {z : ℝ × ℝ | ENNReal.ofReal ε < rectOscillation allAxisRects f z} ⊆
      {z : ℝ × ℝ | 1 < strongRectMaximal (u - v) z} ∪
        {z : ℝ × ℝ | 1 ≤ ENNReal.ofReal (zygmundProfile ((u - v) z))} := by
    intro z hz
    rw [Set.mem_ofPred_eq] at hz
    have hlt := hz.trans_le (hosc_bound z)
    have hε_eq : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) * (1 + 1) := by
      have h2 : ENNReal.ofReal (2 : ℝ) = 1 + 1 := by norm_num
      conv_lhs => rw [show ε = (ε / 2) * 2 by ring]
      rw [ENNReal.ofReal_mul (half_pos hε).le, h2]
    rw [hε_eq, ENNReal.mul_lt_mul_iff_right
      (ENNReal.ofReal_pos.2 (half_pos hε)).ne' ENNReal.ofReal_ne_top] at hlt
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra! hnot
    rcases hnot with ⟨hle1, hle2⟩
    have habs_le : ENNReal.ofReal |(u - v) z| ≤ 1 :=
      (ENNReal.ofReal_le_ofReal (abs_le_zygmundProfile ((u - v) z))).trans hle2.le
    exact not_le_of_gt hlt (add_le_add hle1 habs_le)
  have hterm1 : volume {z : ℝ × ℝ | 1 < strongRectMaximal (u - v) z} ≤
      ENNReal.ofReal (40 * δ) :=
    (volume_strongRectMaximal_gt_le_of_memPlanarLLogL hdiff_zyg).trans
      (ENNReal.ofReal_le_ofReal (by dsimp only [Pi.sub_apply]; linarith [hv_int_lt]))
  have hterm2 : volume {z : ℝ × ℝ | 1 ≤ ENNReal.ofReal (zygmundProfile ((u - v) z))} ≤
      ENNReal.ofReal δ := by
    have hint : Integrable (fun z ↦ zygmundProfile ((u - v) z)) volume :=
      integrable_zygmundProfile_of_memPlanarLLogL hdiff_zyg
    have haemeas : AEMeasurable
        (fun z ↦ ENNReal.ofReal (zygmundProfile ((u - v) z))) volume :=
      hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hmarkov := mul_meas_ge_le_lintegral₀ haemeas 1
    rw [one_mul, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun z ↦ zygmundProfile_nonneg _)] at hmarkov
    exact hmarkov.trans (ENNReal.ofReal_le_ofReal hv_int_lt.le)
  calc
    volume {z : ℝ × ℝ | ENNReal.ofReal ε < rectOscillation allAxisRects f z}
        ≤ volume {z : ℝ × ℝ | 1 < strongRectMaximal (u - v) z} +
            volume {z : ℝ × ℝ | 1 ≤ ENNReal.ofReal (zygmundProfile ((u - v) z))} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (40 * δ) + ENNReal.ofReal δ := add_le_add hterm1 hterm2
    _ = ENNReal.ofReal (41 * δ) := by
      rw [← ENNReal.ofReal_add (by positivity) hδ.le]
      congr 1; ring

/-- **Jessen–Marcinkiewicz–Zygmund Theorem** (oscillation form): for every function `f` in the
planar Zygmund class `MemPlanarLLogL`, the strong rectangle oscillation
`rectOscillation allAxisRects f` vanishes almost everywhere on `ℝ × ℝ`. -/
theorem ae_rectOscillation_allAxisRects_eq_zero_of_memPlanarLLogL
    {f : ℝ × ℝ → ℝ} (hf : MemPlanarLLogL f) :
    ∀ᵐ z ∂volume, rectOscillation allAxisRects f z = 0 := by
  have hnull_pos : ∀ ε > (0 : ℝ),
      volume {z : ℝ × ℝ | ENNReal.ofReal ε < rectOscillation allAxisRects f z} = 0 := by
    intro ε hε
    refine le_antisymm ?_ _root_.zero_le
    have hstep : ∀ m : ℕ,
        volume {z : ℝ × ℝ | ENNReal.ofReal ε < rectOscillation allAxisRects f z} ≤
          ENNReal.ofReal (1 / ((m : ℝ) + 1)) := fun m ↦ by
      have hm : (0 : ℝ) < 1 / (41 * ((m : ℝ) + 1)) := by positivity
      have hle := volume_rectOscillation_allAxisRects_gt_le hf hε hm
      have heq : 41 * (1 / (41 * ((m : ℝ) + 1))) = 1 / ((m : ℝ) + 1) := by field_simp
      rwa [heq] at hle
    have htend : Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1)))
        Filter.atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto' htend hstep
  have hunion_sub : {z : ℝ × ℝ | rectOscillation allAxisRects f z ≠ 0} ⊆
      ⋃ j : ℕ, {z : ℝ × ℝ |
        ENNReal.ofReal (1 / ((j : ℝ) + 1)) < rectOscillation allAxisRects f z} := by
    intro z hz
    rw [Set.mem_ofPred_eq] at hz
    rw [Set.mem_iUnion]
    by_cases htop : rectOscillation allAxisRects f z = ⊤
    · exact ⟨0, by rw [Set.mem_ofPred_eq, htop]; exact ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < (rectOscillation allAxisRects f z).toReal :=
        ENNReal.toReal_pos hz htop
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hpos
      refine ⟨j, ?_⟩
      rw [Set.mem_ofPred_eq]
      exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop).2 hj
  rw [ae_iff]
  exact le_antisymm ((measure_mono hunion_sub).trans
    (measure_iUnion_null fun j ↦ hnull_pos _ (by positivity)).le) _root_.zero_le

/-- Almost-everywhere vanishing of `rectOscillation M f` for any subfamily `M ⊆ allAxisRects` and
`f` in `MemPlanarLLogL`. -/
theorem ae_rectOscillation_eq_zero_of_memPlanarLLogL {M : Set (Set (ℝ × ℝ))}
    (hM : M ⊆ allAxisRects) {f : ℝ × ℝ → ℝ} (hf : MemPlanarLLogL f) :
    ∀ᵐ z ∂volume, rectOscillation M f z = 0 :=
  (ae_rectOscillation_allAxisRects_eq_zero_of_memPlanarLLogL hf).mono fun z hz ↦
    le_antisymm ((rectOscillation_mono hM f z).trans_eq hz) _root_.zero_le

/-- Every function in the planar Zygmund class `MemPlanarLLogL` belongs to the strong
differentiation class `rectDiffClass allAxisRects`. -/
theorem MemPlanarLLogL.mem_rectDiffClass_allAxisRects {f : ℝ × ℝ → ℝ}
    (hf : MemPlanarLLogL f) :
    f ∈ rectDiffClass allAxisRects :=
  mem_rectDiffClass_iff.2
    ⟨hf.integrable, ae_rectOscillation_allAxisRects_eq_zero_of_memPlanarLLogL hf⟩

/-- Every function in the planar Zygmund class `MemPlanarLLogL` belongs to `rectDiffClass M` for
every rectangle subfamily `M ⊆ allAxisRects`. -/
theorem MemPlanarLLogL.mem_rectDiffClass {M : Set (Set (ℝ × ℝ))}
    (hM : M ⊆ allAxisRects) {f : ℝ × ℝ → ℝ} (hf : MemPlanarLLogL f) :
    f ∈ rectDiffClass M :=
  rectDiffClass_antitone hM hf.mem_rectDiffClass_allAxisRects

/-- Every integrable and essentially bounded planar function has zero strong rectangle oscillation
almost everywhere on `ℝ × ℝ`. -/
theorem ae_rectOscillation_allAxisRects_eq_zero_of_integrable_of_bdd {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) (hbdd : ∃ C ≥ 0, ∀ᵐ z ∂volume, ‖f z‖ ≤ C) :
    ∀ᵐ z ∂volume, rectOscillation allAxisRects f z = 0 :=
  ae_rectOscillation_allAxisRects_eq_zero_of_memPlanarLLogL
    (memPlanarLLogL_of_integrable_of_bdd hf hbdd)

/-- **Jessen–Marcinkiewicz–Zygmund Theorem** (filter limit form): for every `M ⊆ allAxisRects` and
every `f` in `MemPlanarLLogL`, the integral averages `rectAvg f R` converge to `f z` along
`rectShrinkFilter M z` for almost every `z ∈ ℝ × ℝ`. -/
theorem ae_tendsto_rectAvg_of_memPlanarLLogL {M : Set (Set (ℝ × ℝ))}
    (hM : M ⊆ allAxisRects) {f : ℝ × ℝ → ℝ} (hf : MemPlanarLLogL f) :
    ∀ᵐ z ∂volume, Filter.Tendsto (fun R ↦ rectAvg f R) (rectShrinkFilter M z) (𝓝 (f z)) :=
  (ae_rectOscillation_eq_zero_of_memPlanarLLogL hM hf).mono fun _ hz ↦
    rectOscillation_eq_zero_iff_tendsto.1 hz

end JMZDifferentiation

/-! ### Section 3: Strong Rectangle Lebesgue Density Theorem -/

section StrongLebesgueDensity

/-- **Strong Rectangle Lebesgue Density Theorem** (oscillation form): for every rectangle subfamily
`M ⊆ allAxisRects` and every measurable set `E ⊆ ℝ × ℝ`, the indicator function
`E.indicator (fun _ ↦ (1 : ℝ))` has zero oscillation almost everywhere with respect to `M`. -/
theorem ae_rectOscillation_indicator_eq_zero {M : Set (Set (ℝ × ℝ))}
    (hM : M ⊆ allAxisRects) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    ∀ᵐ z ∂volume, rectOscillation M (E.indicator fun _ ↦ (1 : ℝ)) z = 0 := by
  let fk : ℕ → ℝ × ℝ → ℝ := fun k ↦
    (E ∩ Metric.ball (0 : ℝ × ℝ) ((k : ℝ) + 1)).indicator fun _ ↦ (1 : ℝ)
  have hfk_zyg : ∀ k : ℕ, MemPlanarLLogL (fk k) := fun k ↦ by
    have hmeas : MeasurableSet (E ∩ Metric.ball (0 : ℝ × ℝ) ((k : ℝ) + 1)) :=
      hE.inter Metric.isOpen_ball.measurableSet
    have hfin : volume (E ∩ Metric.ball (0 : ℝ × ℝ) ((k : ℝ) + 1)) < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top
    have hint : Integrable (fk k) volume :=
      (integrableOn_const hfin.ne).integrable_indicator hmeas
    refine memPlanarLLogL_of_integrable_of_bdd hint
      ⟨1, zero_le_one, Eventually.of_forall fun z ↦ ?_⟩
    by_cases hz : z ∈ E ∩ Metric.ball (0 : ℝ × ℝ) ((k : ℝ) + 1) <;> simp [fk, hz]
  have hae_all : ∀ᵐ z ∂volume, ∀ k : ℕ, rectOscillation M (fk k) z = 0 :=
    ae_all_iff.2 fun k ↦ ae_rectOscillation_eq_zero_of_memPlanarLLogL hM (hfk_zyg k)
  refine hae_all.mono fun z hzk ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
  have hz_lt : dist z 0 < (k : ℝ) + 1 := by
    rw [dist_zero_right]
    linarith
  have hr_pos : 0 < ((k : ℝ) + 1) - dist z 0 := sub_pos.2 hz_lt
  have hev_eq : (fun R ↦ ENNReal.ofReal |rectAvg (E.indicator fun _ ↦ (1 : ℝ)) R -
        E.indicator (fun _ ↦ (1 : ℝ)) z|) =ᶠ[rectShrinkFilter M z]
      fun R ↦ ENNReal.ofReal |rectAvg (fk k) R - fk k z| := by
    refine eventually_rectShrinkFilter_iff.2 ⟨((k : ℝ) + 1) - dist z 0, hr_pos, ?_⟩
    intro R hRM hzR hdiam
    have hR : R ∈ allAxisRects := hM hRM
    have hRB : R ⊆ Metric.ball (0 : ℝ × ℝ) ((k : ℝ) + 1) := fun w hwR ↦ by
      have hwz : dist w z ≤ Metric.diam R :=
        Metric.dist_le_diam_of_mem (isBounded_of_mem_allAxisRects hR) hwR hzR
      rw [Metric.mem_ball]
      linarith [dist_triangle w z 0, hwz, hdiam]
    have hpt_R : Set.EqOn (E.indicator fun _ ↦ (1 : ℝ)) (fk k) R := fun w hwR ↦ by
      have hwB : w ∈ Metric.ball (0 : ℝ × ℝ) ((k : ℝ) + 1) := hRB hwR
      by_cases hwE : w ∈ E
      · have hwEB : w ∈ E ∩ Metric.ball (0 : ℝ × ℝ) ((k : ℝ) + 1) := ⟨hwE, hwB⟩
        simp [fk, hwE, hwEB]
      · have hwEB : w ∉ E ∩ Metric.ball (0 : ℝ × ℝ) ((k : ℝ) + 1) := fun h ↦ hwE h.1
        simp [fk, hwE, hwEB]
    have havg : rectAvg (E.indicator fun _ ↦ (1 : ℝ)) R = rectAvg (fk k) R := by
      rw [rectAvg_apply, rectAvg_apply,
        setIntegral_congr_fun (measurableSet_of_mem_allAxisRects hR) hpt_R]
    have hfz : E.indicator (fun _ ↦ (1 : ℝ)) z = fk k z := hpt_R hzR
    simp only [havg, hfz]
  rw [rectOscillation_apply, Filter.limsup_congr hev_eq, ← rectOscillation_apply]
  exact hzk k

/-- **Strong Rectangle Lebesgue Density Theorem**: for every rectangle subfamily
`M ⊆ allAxisRects` and every measurable set `E ⊆ ℝ × ℝ`, the relative area ratios
`volume.real (E ∩ R) / volume.real R` converge to `E.indicator 1 z` along `rectShrinkFilter M z`
for almost every `z ∈ ℝ × ℝ`. -/
theorem ae_tendsto_volume_real_inter_div {M : Set (Set (ℝ × ℝ))}
    (hM : M ⊆ allAxisRects) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    ∀ᵐ z ∂volume,
      Filter.Tendsto (fun R ↦ volume.real (E ∩ R) / volume.real R)
        (rectShrinkFilter M z) (𝓝 (E.indicator (fun _ ↦ (1 : ℝ)) z)) := by
  refine (ae_rectOscillation_indicator_eq_zero hM hE).mono fun z hz ↦ ?_
  have htend := rectOscillation_eq_zero_iff_tendsto.1 hz
  have hev : (fun R ↦ rectAvg (E.indicator fun _ ↦ (1 : ℝ)) R) =ᶠ[rectShrinkFilter M z]
      fun R ↦ volume.real (E ∩ R) / volume.real R := by
    refine eventually_rectShrinkFilter_iff.2 ⟨1, zero_lt_one, fun R _ _ _ ↦ ?_⟩
    dsimp only
    rw [rectAvg_apply, setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
      Set.inter_comm, div_eq_inv_mul]
  exact htend.congr' hev

/-- **Strong Rectangle Lebesgue Density Theorem on `E`**: for every rectangle subfamily
`M ⊆ allAxisRects` and every measurable set `E ⊆ ℝ × ℝ`, almost every point `z ∈ E` has strong
rectangle density `1`, i.e., `volume.real (E ∩ R) / volume.real R → 1` along
`rectShrinkFilter M z`. -/
theorem ae_restrict_tendsto_volume_real_inter_div_one {M : Set (Set (ℝ × ℝ))}
    (hM : M ⊆ allAxisRects) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    ∀ᵐ z ∂(volume.restrict E),
      Filter.Tendsto (fun R ↦ volume.real (E ∩ R) / volume.real R)
        (rectShrinkFilter M z) (𝓝 1) := by
  filter_upwards [ae_restrict_of_ae (ae_tendsto_volume_real_inter_div hM hE),
    ae_restrict_mem hE] with z htend hzE
  simpa only [Set.indicator_of_mem hzE] using htend

end StrongLebesgueDensity

end PaperLib.MeasureTheory
