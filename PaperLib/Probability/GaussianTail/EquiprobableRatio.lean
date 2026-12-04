module

public import PaperLib.Probability.GaussianTail.MillsRatio

import PaperLib.Probability.GaussianTail.SzarekWerner
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Equiprobable Log-Tail Ratio and Log-Power Riemann Sum Bound

This module formalizes the threshold-dependent equiprobable log-tail ratio
`ProbabilityTheory.equiprobableLogTailRatio` interpolating
$(1 - t) / \bigl(\log Q(b) - \log Q(b / \sqrt{t})\bigr)$ on $(0, 1)$ by $0$ on $(-\infty, 0]$
and by $2 R(b) / b$ on $[1, \infty)$, proving denominator positivity on $(0, 1)$, continuity on
$[0, 1]$, strict monotonicity on $(0, 1)$, and monotonicity on $[0, 1]$. It also proves Lebesgue
integrability and the uniform left Riemann sum upper bound on $(0, 1)$ for the log-power kernel
$x \mapsto (-x \log x)^{-1/4}$.

## Main declarations

- `ProbabilityTheory.equiprobableLogTailRatio`, `ProbabilityTheory.equiprobableLogTailRatio_def`,
  `ProbabilityTheory.equiprobableLogTailRatio_apply_Ioo`,
  `ProbabilityTheory.equiprobableLogTailRatio_of_nonpos`,
  `ProbabilityTheory.equiprobableLogTailRatio_of_one_le`: piecewise definition and evaluation API.
- `ProbabilityTheory.sub_log_gaussianQ_div_sqrt_pos`,
  `ProbabilityTheory.continuousOn_equiprobableLogTailRatio`,
  `ProbabilityTheory.strictMonoOn_equiprobableLogTailRatio_Ioo`,
  `ProbabilityTheory.monotoneOn_equiprobableLogTailRatio`: denominator positivity, continuity on
  $[0, 1]$, strict increase on $(0, 1)$, and monotonicity on $[0, 1]$.
- `ProbabilityTheory.integrableOn_Ioo_neg_mul_log_rpow`,
  `ProbabilityTheory.sum_neg_mul_log_rpow_div_le`: Lebesgue integrability and uniform Riemann sum
  bound for $(-x \log x)^{-1/4}$ on $(0, 1)$.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Equiprobable log-tail ratio -/

/-- Equiprobable log-tail ratio interpolating $(1 - t) / (\log Q(b) - \log Q(b / \sqrt{t}))$ on
$(0, 1)$ by $0$ on $(-\infty, 0]$ and by $2 R(b) / b$ on $[1, \infty)$. -/
def equiprobableLogTailRatio (b t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if 1 ≤ t then 2 * millsRatio b / b
  else (1 - t) / (Real.log (gaussianQ b) - Real.log (gaussianQ (b / Real.sqrt t)))

/-- Defining piecewise formula for `ProbabilityTheory.equiprobableLogTailRatio`. -/
theorem equiprobableLogTailRatio_def (b t : ℝ) :
    equiprobableLogTailRatio b t =
      if t ≤ 0 then 0
      else if 1 ≤ t then 2 * millsRatio b / b
      else (1 - t) / (Real.log (gaussianQ b) - Real.log (gaussianQ (b / Real.sqrt t))) := by
  rfl

/-- `ProbabilityTheory.equiprobableLogTailRatio` vanishes for $t \le 0$. -/
@[simp, grind =]
theorem equiprobableLogTailRatio_of_nonpos {b t : ℝ} (ht : t ≤ 0) :
    equiprobableLogTailRatio b t = 0 := by
  rw [equiprobableLogTailRatio_def]; split_ifs; rfl

/-- `ProbabilityTheory.equiprobableLogTailRatio` equals $2 R(b) / b$ for $t \ge 1$. -/
@[simp, grind =]
theorem equiprobableLogTailRatio_of_one_le {b t : ℝ} (ht : 1 ≤ t) :
    equiprobableLogTailRatio b t = 2 * millsRatio b / b := by
  rw [equiprobableLogTailRatio_def]; split_ifs <;> first | rfl | linarith

/-- Evaluation formula for `ProbabilityTheory.equiprobableLogTailRatio` on $t \in (0, 1)$. -/
theorem equiprobableLogTailRatio_apply_Ioo {b t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    equiprobableLogTailRatio b t =
      (1 - t) / (Real.log (gaussianQ b) - Real.log (gaussianQ (b / Real.sqrt t))) := by
  rw [equiprobableLogTailRatio_def]; split_ifs <;> first | rfl | linarith [ht.1, ht.2]

/-- Strict positivity of the logarithmic tail difference $\log Q(b) - \log Q(b / \sqrt{t})$ for
$b > 0$ and $t \in (0, 1)$. -/
theorem sub_log_gaussianQ_div_sqrt_pos {b t : ℝ} (hb : 0 < b) (ht : t ∈ Set.Ioo 0 1) :
    0 < Real.log (gaussianQ b) - Real.log (gaussianQ (b / Real.sqrt t)) := by
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
  have hs_lt : Real.sqrt t < 1 := Real.sqrt_lt' one_pos |>.mpr (by simpa using ht.2)
  have hb_lt : b < b / Real.sqrt t := (lt_div_iff₀ hs_pos).mpr (mul_lt_of_lt_one_right hb hs_lt)
  exact sub_pos.mpr (Real.log_lt_log (gaussianQ_pos _) (strictAnti_gaussianQ hb_lt))

private lemma hasDerivAt_log_gaussianQ_div_sqrt {b t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ Real.log (gaussianQ (b / Real.sqrt u)))
      (b / (2 * t * Real.sqrt t * millsRatio (b / Real.sqrt t))) t := by
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
  have harg_d : HasDerivAt (fun u ↦ b / Real.sqrt u) (-b / (2 * t * Real.sqrt t)) t := by
    refine ((hasDerivAt_const t b).fun_div hs_d hs_pos.ne').congr_deriv ?_
    have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    field_simp [hs_pos.ne', ht.ne']; rw [hs2]; ring
  have hq_d := (hasDerivAt_gaussianQ (b / Real.sqrt t)).comp t harg_d
  have hlog_d := hq_d.log (gaussianQ_ne_zero _)
  refine hlog_d.congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  have hφ_ne : gaussianPDFReal 0 1 (b / Real.sqrt t) ≠ 0 :=
    (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  field_simp [ht.ne', hs_pos.ne', hφ_ne, millsRatio_ne_zero _]

private lemma continuousWithinAt_equiprobableLogTailRatio_zero {b : ℝ} (hb : 0 < b) :
    ContinuousWithinAt (equiprobableLogTailRatio b) (Set.Icc 0 1) 0 := by
  rw [ContinuousWithinAt, equiprobableLogTailRatio_of_nonpos le_rfl]
  have hnhds : 𝓝[Set.Icc (0 : ℝ) 1] 0 ≤ 𝓝[Set.Ioo 0 1] 0 ⊔ pure 0 := by
    intro s ⟨hs1, hs0⟩
    obtain ⟨u, huo, h0u, hus⟩ := mem_nhdsWithin.mp hs1
    refine mem_nhdsWithin.mpr ⟨u ∩ Set.Iio 1, huo.inter isOpen_Iio, ⟨h0u, by norm_num⟩,
      fun y ⟨⟨hyu, hy1⟩, hy_icc⟩ ↦ ?_⟩
    exact (eq_or_lt_of_le hy_icc.1).elim (fun h ↦ h ▸ hs0) (fun h ↦ hus ⟨hyu, ⟨h, hy1⟩⟩)
  have hlim_Ioo : Tendsto (fun u ↦ (1 - u) /
      (Real.log (gaussianQ b) - Real.log (gaussianQ (b / Real.sqrt u))))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 0) := by
    have hsqrt_cont : Tendsto Real.sqrt (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
    have hsqrt0 : Tendsto Real.sqrt (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsqrt_cont,
        eventually_nhdsWithin_of_forall fun u hu ↦ Real.sqrt_pos.mpr hu.1⟩
    have hdiv_top : Tendsto (fun u ↦ b / Real.sqrt u) (𝓝[Set.Ioo 0 1] 0) atTop :=
      ((tendsto_inv_nhdsGT_zero.comp hsqrt0).const_mul_atTop hb).congr fun u ↦ by
        simp [div_eq_mul_inv]
    have hq0 : Tendsto (fun u ↦ gaussianQ (b / Real.sqrt u)) (𝓝[Set.Ioo 0 1] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_gaussianQ_atTop.comp hdiv_top,
        Eventually.of_forall fun _ ↦ gaussianQ_pos _⟩
    have hden_top : Tendsto
        (fun u ↦ Real.log (gaussianQ b) - Real.log (gaussianQ (b / Real.sqrt u)))
        (𝓝[Set.Ioo 0 1] 0) atTop := by
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atTop
        (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hq0))
    have hnum : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[Set.Ioo 0 1] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))) :
        Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[Set.Ioo 0 1] 0) (𝓝 (1 - 0)))
    exact hnum.div_atTop hden_top
  refine (tendsto_sup.mpr ⟨hlim_Ioo.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
    (equiprobableLogTailRatio_apply_Ioo hu).symm), ?_⟩).mono_left hnhds
  intro s hs
  exact mem_pure.mpr (by
    dsimp only; rw [equiprobableLogTailRatio_of_nonpos le_rfl]; exact mem_of_mem_nhds hs)

private lemma continuousWithinAt_equiprobableLogTailRatio_one {b : ℝ} (hb : 0 < b) :
    ContinuousWithinAt (equiprobableLogTailRatio b) (Set.Icc 0 1) 1 := by
  rw [ContinuousWithinAt, equiprobableLogTailRatio_of_one_le le_rfl]
  have hnhds : 𝓝[Set.Icc (0 : ℝ) 1] 1 ≤ 𝓝[Set.Ioo 0 1] 1 ⊔ pure 1 := by
    intro s ⟨hs1, hs1'⟩
    obtain ⟨u, huo, h1u, hus⟩ := mem_nhdsWithin.mp hs1
    refine mem_nhdsWithin.mpr ⟨u ∩ Set.Ioi 0, huo.inter isOpen_Ioi, ⟨h1u, zero_lt_one⟩,
      fun y ⟨⟨hyu, hy0⟩, hy_icc⟩ ↦ ?_⟩
    exact (eq_or_lt_of_le hy_icc.2).elim (fun h ↦ h ▸ hs1') (fun h ↦ hus ⟨hyu, ⟨hy0, h⟩⟩)
  let h : ℝ → ℝ := fun u ↦ Real.log (gaussianQ (b / Real.sqrt u))
  have hd : HasDerivAt h (b / (2 * millsRatio b)) 1 := by
    simpa [h] using hasDerivAt_log_gaussianQ_div_sqrt (b := b) one_pos
  have hslope : Tendsto (fun u ↦ (1 - u) /
      (Real.log (gaussianQ b) - Real.log (gaussianQ (b / Real.sqrt u))))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 (2 * millsRatio b / b)) := by
    have hsub_ne : Set.Ioo (0 : ℝ) 1 ⊆ ({1} : Set ℝ)ᶜ := fun _ hy ↦ hy.2.ne
    have hinv := (hd.tendsto_slope.inv₀ (div_ne_zero hb.ne' (mul_ne_zero two_ne_zero
      (millsRatio_ne_zero b)))).mono_left (nhdsWithin_mono 1 hsub_ne)
    rw [inv_div] at hinv
    refine hinv.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
    dsimp only [h]
    rw [slope_def_field, Real.sqrt_one, div_one, inv_div]
    have hne := (sub_log_gaussianQ_div_sqrt_pos hb hu).ne'
    have hne2 : Real.log (gaussianQ (b / Real.sqrt u)) - Real.log (gaussianQ b) ≠ 0 :=
      fun h0 ↦ hne (by linarith)
    field_simp [hne, hne2]; ring
  refine (tendsto_sup.mpr ⟨hslope.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
    (equiprobableLogTailRatio_apply_Ioo hu).symm), ?_⟩).mono_left hnhds
  intro s hs
  exact mem_pure.mpr (by
    dsimp only; rw [equiprobableLogTailRatio_of_one_le le_rfl]; exact mem_of_mem_nhds hs)

/-- Continuity of `ProbabilityTheory.equiprobableLogTailRatio b` on $[0, 1]$ for every $b > 0$. -/
theorem continuousOn_equiprobableLogTailRatio {b : ℝ} (hb : 0 < b) :
    ContinuousOn (equiprobableLogTailRatio b) (Set.Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact continuousWithinAt_equiprobableLogTailRatio_zero hb
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact continuousWithinAt_equiprobableLogTailRatio_one hb
    · refine ContinuousAt.continuousWithinAt <|
        (ContinuousAt.congr ?_ (eventually_of_mem (Ioo_mem_nhds ht0 ht1) fun u hu ↦
          (equiprobableLogTailRatio_apply_Ioo hu).symm))
      have hcont_den : ContinuousAt
          (fun u ↦ Real.log (gaussianQ b) - Real.log (gaussianQ (b / Real.sqrt u))) t :=
        continuousAt_const.sub (ContinuousAt.log
          (continuous_gaussianQ.continuousAt.comp (continuousAt_const.div
            Real.continuous_sqrt.continuousAt (Real.sqrt_pos.mpr ht0).ne')) (gaussianQ_ne_zero _))
      exact (continuousAt_const.sub continuousAt_id).div hcont_den
        (sub_log_gaussianQ_div_sqrt_pos hb ⟨ht0, ht1⟩).ne'

/-- Strict monotonicity of `ProbabilityTheory.equiprobableLogTailRatio b` on $(0, 1)$
for $b > 0$. -/
theorem strictMonoOn_equiprobableLogTailRatio_Ioo {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (equiprobableLogTailRatio b) (Set.Ioo 0 1) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (gaussianQ (b / Real.sqrt t)) - Real.log (gaussianQ b) +
    (1 - t) * b / (2 * t * Real.sqrt t * millsRatio b)
  have hg_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt g
      ((b ^ 2 / (4 * t ^ 2)) * (2 / ((b / Real.sqrt t) * millsRatio (b / Real.sqrt t)) +
        ((t - 3) / Real.sqrt t) / (b * millsRatio b))) t := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have hd1 : HasDerivAt (fun u ↦ Real.log (gaussianQ (b / Real.sqrt u)) - Real.log (gaussianQ b))
        (b / (2 * t * Real.sqrt t * millsRatio (b / Real.sqrt t))) t :=
      (hasDerivAt_log_gaussianQ_div_sqrt ht0).sub_const _
    have hs_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht0.ne'
    have hts_d : HasDerivAt (fun u : ℝ ↦ u * Real.sqrt u) ((3 / 2 : ℝ) * Real.sqrt t) t := by
      refine ((hasDerivAt_id' t).mul hs_d).congr_deriv ?_
      field_simp [hs_pos.ne']; rw [hs2]; ring
    have hq_d : HasDerivAt (fun u : ℝ ↦ (1 - u) / (u * Real.sqrt u))
        ((t - 3) / (2 * t ^ 2 * Real.sqrt t)) t := by
      refine (((hasDerivAt_id' t).const_sub 1).div hts_d (mul_pos ht0 hs_pos).ne').congr_deriv ?_
      field_simp [ht0.ne', hs_pos.ne']; ring
    have hd2 : HasDerivAt (fun u ↦ (1 - u) * b / (2 * u * Real.sqrt u * millsRatio b))
        (b * (t - 3) / (4 * t ^ 2 * Real.sqrt t * millsRatio b)) t := by
      have hmul : HasDerivAt (fun u ↦ b / (2 * millsRatio b) * ((1 - u) / (u * Real.sqrt u)))
          (b * (t - 3) / (4 * t ^ 2 * Real.sqrt t * millsRatio b)) t := by
        refine (hq_d.const_mul (b / (2 * millsRatio b))).congr_deriv ?_
        field_simp [ht0.ne', hs_pos.ne', millsRatio_ne_zero b]; ring
      simpa only [show ∀ u, b / (2 * millsRatio b) * ((1 - u) / (u * Real.sqrt u)) =
        (1 - u) * b / (2 * u * Real.sqrt u * millsRatio b) by intro u; ring] using hmul
    refine (hd1.add hd2).congr_deriv ?_
    field_simp [ht0.ne', hs_pos.ne', hb.ne', millsRatio_ne_zero _, millsRatio_ne_zero b]
    rw [hs2]; ring
  have hg_cont : ContinuousOn g (Set.Ioc 0 1) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_anti : StrictAntiOn g (Set.Ioc 0 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 1) hg_cont
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Ioc, Set.mem_Ioo] at ht
    have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
    have hs_lt : Real.sqrt t < 1 := Real.sqrt_lt' one_pos |>.mpr (by simpa using ht.2)
    have hb_lt : b < b / Real.sqrt t := (lt_div_iff₀ hs_pos).mpr (mul_lt_of_lt_one_right hb hs_lt)
    have hprod_pos : 0 < b * millsRatio b := mul_pos hb (millsRatio_pos b)
    have hinv_lt : ((b / Real.sqrt t) * millsRatio (b / Real.sqrt t))⁻¹ < (b * millsRatio b)⁻¹ :=
      inv_strictAnti₀ hprod_pos (strictMono_mul_millsRatio hb_lt)
    have hts_lt : (t - 3) / Real.sqrt t < -2 := by
      rw [div_lt_iff₀ hs_pos]
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
      have hmul_neg := mul_neg_of_neg_of_pos (sub_neg.mpr hs_lt)
        (by positivity : 0 < Real.sqrt t + 3)
      nlinarith [hmul_neg, hsq]
    have h1 : 2 / ((b / Real.sqrt t) * millsRatio (b / Real.sqrt t)) < 2 / (b * millsRatio b) := by
      simpa only [div_eq_mul_inv] using mul_lt_mul_of_pos_left hinv_lt two_pos
    have h2 : ((t - 3) / Real.sqrt t) / (b * millsRatio b) < -2 / (b * millsRatio b) :=
      div_lt_div_of_pos_right hts_lt hprod_pos
    have hsum_neg : 2 / ((b / Real.sqrt t) * millsRatio (b / Real.sqrt t)) +
        ((t - 3) / Real.sqrt t) / (b * millsRatio b) < 0 := by
      have h0 : 2 / (b * millsRatio b) + -2 / (b * millsRatio b) = 0 := by ring
      linarith
    exact mul_neg_of_pos_of_neg
      (div_pos (sq_pos_of_pos hb) (mul_pos (by norm_num) (sq_pos_of_pos ht.1))) hsum_neg
  have hg1 : g 1 = 0 := by simp [g]
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt (equiprobableLogTailRatio b)
      ((Real.log (gaussianQ (b / Real.sqrt t)) - Real.log (gaussianQ b) +
        (1 - t) * b / (2 * t * Real.sqrt t * millsRatio (b / Real.sqrt t))) /
        (Real.log (gaussianQ b) - Real.log (gaussianQ (b / Real.sqrt t))) ^ 2)
      (Set.Ioo 0 1) t := fun t ht ↦ by
    have hden_ne := (sub_log_gaussianQ_div_sqrt_pos hb ht).ne'
    have hnum_d : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id' t).const_sub 1
    have hden_d : HasDerivAt
        (fun u ↦ Real.log (gaussianQ b) - Real.log (gaussianQ (b / Real.sqrt u)))
        (-(b / (2 * t * Real.sqrt t * millsRatio (b / Real.sqrt t)))) t :=
      (hasDerivAt_log_gaussianQ_div_sqrt ht.1).const_sub _
    have hq_d : HasDerivAt
        (fun u ↦ (1 - u) / (Real.log (gaussianQ b) - Real.log (gaussianQ (b / Real.sqrt u))))
        ((Real.log (gaussianQ (b / Real.sqrt t)) - Real.log (gaussianQ b) +
          (1 - t) * b / (2 * t * Real.sqrt t * millsRatio (b / Real.sqrt t))) /
          (Real.log (gaussianQ b) - Real.log (gaussianQ (b / Real.sqrt t))) ^ 2) t := by
      refine (hnum_d.div hden_d hden_ne).congr_deriv ?_
      field_simp [ht.1.ne', (Real.sqrt_pos.mpr ht.1).ne', millsRatio_ne_zero _, hden_ne]; ring
    exact hq_d.hasDerivWithinAt.congr (fun u hu ↦ equiprobableLogTailRatio_apply_Ioo hu)
      (equiprobableLogTailRatio_apply_Ioo ht)
  have hcont : ContinuousOn (equiprobableLogTailRatio b) (Set.Ioo 0 1) :=
    (continuousOn_equiprobableLogTailRatio hb).mono Set.Ioo_subset_Icc_self
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1) hcont
    (fun t ht ↦ (interior_Ioo (a := (0 : ℝ)) (b := 1) ▸ hf_deriv t) ht) fun t ht ↦ ?_
  rw [interior_Ioo] at ht
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
  have hs_lt : Real.sqrt t < 1 := Real.sqrt_lt' one_pos |>.mpr (by simpa using ht.2)
  have hb_lt : b < b / Real.sqrt t := (lt_div_iff₀ hs_pos).mpr (mul_lt_of_lt_one_right hb hs_lt)
  have hR_lt : millsRatio (b / Real.sqrt t) < millsRatio b := strictAnti_millsRatio hb_lt
  have hgt_pos : 0 < g t := by
    rw [← hg1]
    exact hg_anti ⟨ht.1, ht.2.le⟩ ⟨zero_lt_one, le_rfl⟩ ht.2
  have hterm_le : (1 - t) * b / (2 * t * Real.sqrt t * millsRatio b) ≤
      (1 - t) * b / (2 * t * Real.sqrt t * millsRatio (b / Real.sqrt t)) :=
    div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht.2.le) hb.le)
      (mul_pos (mul_pos (mul_pos two_pos ht.1) hs_pos) (millsRatio_pos _))
      (mul_le_mul_of_nonneg_left hR_lt.le (mul_nonneg (mul_nonneg two_pos.le ht.1.le) hs_pos.le))
  have hnum_pos : 0 < Real.log (gaussianQ (b / Real.sqrt t)) - Real.log (gaussianQ b) +
      (1 - t) * b / (2 * t * Real.sqrt t * millsRatio (b / Real.sqrt t)) := by
    dsimp only [g] at hgt_pos; linarith
  exact div_pos hnum_pos (sq_pos_of_pos (sub_log_gaussianQ_div_sqrt_pos hb ht))

/-- Monotonicity of `ProbabilityTheory.equiprobableLogTailRatio b` on $[0, 1]$ for $b > 0$. -/
theorem monotoneOn_equiprobableLogTailRatio {b : ℝ} (hb : 0 < b) :
    MonotoneOn (equiprobableLogTailRatio b) (Set.Icc 0 1) := by
  have hcont := continuousOn_equiprobableLogTailRatio hb
  have hIoo := strictMonoOn_equiprobableLogTailRatio_Ioo hb
  have hpos_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ equiprobableLogTailRatio b t := fun t ht ↦ by
    rw [equiprobableLogTailRatio_apply_Ioo ht]
    exact div_nonneg (sub_nonneg.mpr ht.2.le) (sub_log_gaussianQ_div_sqrt_pos hb ht).le
  have hle_one : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      equiprobableLogTailRatio b t ≤ equiprobableLogTailRatio b 1 := fun t ht ↦ by
    have hlim : Tendsto (equiprobableLogTailRatio b) (𝓝[Set.Icc 0 1] 1)
        (𝓝 (equiprobableLogTailRatio b 1)) := hcont 1 ⟨zero_le_one, le_rfl⟩
    have hne : (𝓝[Set.Ioo (0 : ℝ) 1] 1).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    have hle : equiprobableLogTailRatio b ((t + 1) / 2) ≤ equiprobableLogTailRatio b 1 := by
      refine ge_of_tendsto (hlim.mono_left (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)) ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith [ht.2] : (t + 1) / 2 < 1)),
        self_mem_nhdsWithin] with u hu hu_ioo
      exact (hIoo ⟨by linarith [ht.1], by linarith [ht.2]⟩ hu_ioo hu).le
    exact (hIoo ht ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.2])).le.trans hle
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · exact le_rfl
    · rcases eq_or_lt_of_le hy.2 with rfl | hy1
      · rw [equiprobableLogTailRatio_of_nonpos le_rfl, equiprobableLogTailRatio_of_one_le le_rfl]
        exact div_nonneg (mul_nonneg two_pos.le (millsRatio_nonneg b)) hb.le
      · rw [equiprobableLogTailRatio_of_nonpos le_rfl]
        exact hpos_Ioo y ⟨hy0, hy1⟩
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have : y = 1 := le_antisymm hy.2 hxy
      subst this; exact le_rfl
    · rcases eq_or_lt_of_le hy.2 with rfl | hy1
      · exact hle_one x ⟨hx0, hx1⟩
      · exact hIoo.monotoneOn ⟨hx0, hx1⟩ ⟨hx0.trans_le hxy, hy1⟩ hxy

/-! ### Log-power integral and uniform Riemann sum bound -/

/-- Integrability of $x \mapsto (-x \log x)^{-1/4}$ on $(0, 1)$. -/
theorem integrableOn_Ioo_neg_mul_log_rpow :
    IntegrableOn (fun x : ℝ ↦ (-x * Real.log x) ^ (-(1 / 4 : ℝ))) (Set.Ioo 0 1) := by
  let h : ℝ → ℝ := fun x ↦ (-x * Real.log x) ^ (-(1 / 4 : ℝ))
  have hcont : ContinuousOn h (Set.Ioo 0 1) := by
    refine ContinuousOn.rpow (continuousOn_id.neg.mul (Real.continuousOn_log.mono
      fun x hx ↦ hx.1.ne')) continuousOn_const fun x hx ↦ Or.inl ?_
    exact ne_of_gt (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hx.1) (Real.log_neg hx.1 hx.2))
  have hm : AEStronglyMeasurable h (volume.restrict (Set.Ioo 0 1)) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  let e1 : ℝ := Real.exp (-1)
  have he1_pos : 0 < e1 := Real.exp_pos (-1)
  have he1_lt : e1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1 : IntegrableOn h (Set.Ioo 0 e1) := by
    have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) (Set.Ioo 0 e1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff he1_pos).mpr (by norm_num)
    refine hpow.mono' (hm.mono_set (Set.Ioo_subset_Ioo_right he1_lt.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hlog : Real.log x < -1 := (Real.log_lt_iff_lt_exp hx.1).mpr hx.2
    have hx_le : x ≤ -x * Real.log x := by nlinarith [hx.1]
    have hnn : 0 ≤ h x := Real.rpow_nonneg (by linarith [hx.1]) _
    rw [Real.norm_of_nonneg hnn]
    exact Real.rpow_le_rpow_of_nonpos hx.1 hx_le (by norm_num)
  have h2 : IntegrableOn h (Set.Ioo e1 1) := by
    have hsub_pow : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-(1 / 4 : ℝ))) (Set.Ioo 0 1) := by
      have h01 : IntegrableOn (fun y : ℝ ↦ y ^ (-(1 / 4 : ℝ))) (Set.Ioo 0 1) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
      have himg : (fun x : ℝ ↦ 1 - x) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩
        · intro hy; exact ⟨1 - y, ⟨sub_pos.mpr hy.2, by linarith [hy.1]⟩, by ring⟩
      have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivWithinAt (fun u : ℝ ↦ 1 - u) (-1) (Set.Ioo 0 1) x :=
        fun x _ ↦ ((hasDerivAt_id' x).const_sub 1).hasDerivWithinAt
      have hinj : InjOn (fun u : ℝ ↦ 1 - u) (Set.Ioo 0 1) := fun _ _ _ _ h ↦ by linarith
      rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
        at h01
      simpa only [abs_neg, abs_one, one_smul] using h01
    have hdom : IntegrableOn (fun x : ℝ ↦ e1 ^ (-(1 / 4 : ℝ)) * (1 - x) ^ (-(1 / 4 : ℝ)))
        (Set.Ioo e1 1) :=
      (hsub_pow.mono_set (Set.Ioo_subset_Ioo_left he1_pos.le)).const_mul _
    refine hdom.mono' (hm.mono_set (Set.Ioo_subset_Ioo_left he1_pos.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_pos : 0 < x := he1_pos.trans hx.1
    have hlog : 1 - x ≤ -Real.log x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
    have hmul_le : e1 * (1 - x) ≤ -x * Real.log x := by
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      calc e1 * (1 - x) ≤ x * (1 - x) := mul_le_mul_of_nonneg_right hx.1.le h1x.le
        _ ≤ x * (-Real.log x) := mul_le_mul_of_nonneg_left hlog hx_pos.le
        _ = -x * Real.log x := by ring
    have hnn : 0 ≤ h x := Real.rpow_nonneg
      (le_trans (mul_nonneg he1_pos.le (sub_nonneg.mpr hx.2.le)) hmul_le) _
    rw [Real.norm_of_nonneg hnn]
    calc (-x * Real.log x) ^ (-(1 / 4 : ℝ))
        ≤ (e1 * (1 - x)) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos he1_pos (sub_pos.mpr hx.2)) hmul_le (by norm_num)
      _ = e1 ^ (-(1 / 4 : ℝ)) * (1 - x) ^ (-(1 / 4 : ℝ)) :=
          Real.mul_rpow he1_pos.le (sub_nonneg.mpr hx.2.le)
  have hu : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Ioo 0 e1 ∪ Set.Ioo e1 1 := by
    have heq : Set.Ioo (0 : ℝ) 1 \ (Set.Ioo 0 e1 ∪ Set.Ioo e1 1) ⊆ ({e1} : Set ℝ) := by
      intro x ⟨hx, hnot⟩
      by_contra hne
      exact (lt_or_gt_of_ne hne).elim (fun h ↦ hnot (Or.inl ⟨hx.1, h⟩))
        (fun h ↦ hnot (Or.inr ⟨h, hx.2⟩))
    refine ae_eq_set.mpr ⟨measure_mono_null heq ((Set.countable_singleton e1).measure_zero _), ?_⟩
    rw [Set.sdiff_eq_empty.mpr (Set.union_subset (Set.Ioo_subset_Ioo_right he1_lt.le)
      (Set.Ioo_subset_Ioo_left he1_pos.le)), measure_empty]
  exact (h1.union h2).congr_set_ae hu

/-- Uniform Riemann sum upper bound for $(-x \log x)^{-1/4}$ on $(0, 1)$: for every
$n \in \mathbb{N}$, $\sum_{j=1}^{n-1} \frac{1}{n} \bigl(-\frac{j}{n} \log \frac{j}{n}\bigr)^{-1/4}
\le \int_{(0, 1)} (-x \log x)^{-1/4}\,\mathrm{d}x$. -/
theorem sum_neg_mul_log_rpow_div_le (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, (1 / (n : ℝ)) * (-((j : ℝ) / n) * Real.log ((j : ℝ) / n)) ^
        (-(1 / 4 : ℝ)) ≤
      ∫ x in Set.Ioo 0 1, (-x * Real.log x) ^ (-(1 / 4 : ℝ)) := by
  let h : ℝ → ℝ := fun x ↦ (-x * Real.log x) ^ (-(1 / 4 : ℝ))
  have hint := integrableOn_Ioo_neg_mul_log_rpow
  have hnonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ h x := fun x hx ↦
    Real.rpow_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hx.1.le)
      (Real.log_nonpos hx.1.le hx.2.le)) _
  by_cases hn : n ≤ 1
  · rw [Finset.Ico_eq_empty_of_le hn, Finset.sum_empty]
    exact setIntegral_nonneg measurableSet_Ioo hnonneg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let e1 : ℝ := Real.exp (-1)
  have he1_pos : 0 < e1 := Real.exp_pos (-1)
  have he1_lt : e1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hnegMul_eq : ∀ x : ℝ, -x * Real.log x = Real.negMulLog x := fun x ↦ by
    rw [Real.negMulLog_def]
  have hanti_left : AntitoneOn h (Set.Ioc 0 e1) := by
    have hmono_nml : MonotoneOn Real.negMulLog (Set.Ioc 0 e1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 e1)
        Real.continuous_negMulLog.continuousOn
        (fun x hx ↦ (Real.hasDerivAt_negMulLog (interior_subset hx).1.ne').hasDerivWithinAt)
        fun x hx ↦ ?_
      rw [interior_Ioc] at hx
      have : Real.log x ≤ -1 := (Real.log_le_iff_le_exp hx.1).mpr hx.2.le
      linarith
    intro x hx y hy hxy
    have hle := hmono_nml hx hy hxy
    have hx_pos : 0 < Real.negMulLog x := by
      rw [← hnegMul_eq]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hx.1) (Real.log_neg hx.1 (hx.2.trans_lt he1_lt))
    dsimp only [h]; rw [hnegMul_eq x, hnegMul_eq y]
    exact Real.rpow_le_rpow_of_nonpos hx_pos hle (by norm_num)
  have hmono_right : MonotoneOn h (Set.Ico e1 1) := by
    have hanti_nml : AntitoneOn Real.negMulLog (Set.Ico e1 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ico e1 1)
        Real.continuous_negMulLog.continuousOn
        (fun x hx ↦ (Real.hasDerivAt_negMulLog
          ((he1_pos.trans_le (interior_subset hx).1).ne')).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Ico] at hx
      rw [(Real.hasDerivAt_negMulLog (he1_pos.trans hx.1).ne').deriv]
      have : -1 ≤ Real.log x := (Real.le_log_iff_exp_le (he1_pos.trans hx.1)).mpr hx.1.le
      linarith
    intro x hx y hy hxy
    have hle := hanti_nml hx hy hxy
    have hy_pos : 0 < Real.negMulLog y := by
      rw [← hnegMul_eq]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (he1_pos.trans_le hy.1))
        (Real.log_neg (he1_pos.trans_le hy.1) hy.2)
    dsimp only [h]; rw [hnegMul_eq x, hnegMul_eq y]
    exact Real.rpow_le_rpow_of_nonpos hy_pos hle (by norm_num)
  classical
  let J : ℕ → Set ℝ := fun k ↦ if (k : ℝ) / n ≤ e1
    then Set.Ioo (((k - 1 : ℕ) : ℝ) / n) ((k : ℝ) / n)
    else Set.Ioo ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)
  have hJ_meas : ∀ k ∈ Finset.Ico 1 n, MeasurableSet (J k) := fun k _ ↦ by
    dsimp only [J]; split_ifs <;> exact measurableSet_Ioo
  have hJ_sub : ∀ k ∈ Finset.Ico 1 n, J k ⊆ Set.Ioo 0 1 := fun k hk x hx ↦ by
    rw [Finset.mem_Ico] at hk; dsimp only [J] at hx
    split_ifs at hx with hle
    · exact ⟨(by positivity : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / n).trans_lt hx.1,
        hx.2.trans_le (hle.trans he1_lt.le)⟩
    · exact ⟨he1_pos.trans ((not_le.mp hle).trans hx.1),
        hx.2.trans_le ((div_le_one hn_pos).mpr (by exact_mod_cast hk.2))⟩
  have hJ_disj : Set.Pairwise (↑(Finset.Ico 1 n) : Set ℕ) fun k₁ k₂ ↦ Disjoint (J k₁) (J k₂) := by
    have hlt_disj : ∀ {a b : ℕ}, a < b → Disjoint (J a) (J b) := fun {a b} hlt ↦ by
      dsimp only [J]; split_ifs with h1 h2 h2
      · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt.mpr (hx₁.2.le.trans
          (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : a ≤ b - 1)) hn_pos.le)) hx₂.1
      · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt.mpr (hx₁.2.le.trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hn_pos.le)) hx₂.1
      · exact absurd (h2.trans' (div_le_div_of_nonneg_right (by exact_mod_cast hlt.le)
          hn_pos.le)) h1
      · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt.mpr (hx₁.2.le.trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hlt) hn_pos.le)) hx₂.1
    intro k₁ _ k₂ _ hne
    exact (lt_or_gt_of_ne hne).elim hlt_disj fun hgt ↦ (hlt_disj hgt).symm
  have hterm : ∀ k ∈ Finset.Ico 1 n,
      (1 / (n : ℝ)) * h ((k : ℝ) / n) ≤ ∫ x in J k, h x := fun k hk ↦ by
    have hk' := Finset.mem_Ico.mp hk
    have hlen : volume.real (J k) = 1 / (n : ℝ) := by
      dsimp only [J]; split_ifs
      · rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) hn_pos.le)),
          Nat.cast_sub hk'.1, Nat.cast_one]
        ring
      · rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn_pos.le))]
        push_cast; ring
    rw [← show ∫ _ in J k, h ((k : ℝ) / n) = (1 / (n : ℝ)) * h ((k : ℝ) / n) by
      rw [setIntegral_const, smul_eq_mul, hlen]]
    refine setIntegral_mono_on (integrableOn_const (by dsimp only [J]; split_ifs <;>
      simp [Real.volume_Ioo])) (hint.mono_set (hJ_sub k hk))
      (hJ_meas k hk) fun x hx ↦ ?_
    dsimp only [J] at hx
    split_ifs at hx with hle
    · have hk0 : (0 : ℝ) < (k : ℝ) / n := div_pos (Nat.cast_pos.mpr hk'.1) hn_pos
      have hx0 : 0 < x := (by positivity : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / n).trans_lt hx.1
      exact hanti_left ⟨hx0, hx.2.le.trans hle⟩ ⟨hk0, hle⟩ hx.2.le
    · have hlt : e1 < (k : ℝ) / n := not_le.mp hle
      have hk1 : (k : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hk'.2)
      exact hmono_right ⟨hlt.le, hk1⟩ ⟨(hlt.trans hx.1).le, (hJ_sub k hk (by
        dsimp only [J]; split_ifs; exact hx)).2⟩ hx.1.le
  calc ∑ k ∈ Finset.Ico 1 n, (1 / (n : ℝ)) * h ((k : ℝ) / n)
      ≤ ∑ k ∈ Finset.Ico 1 n, ∫ x in J k, h x := Finset.sum_le_sum hterm
    _ = ∫ x in ⋃ k ∈ Finset.Ico 1 n, J k, h x :=
        (integral_biUnion_finset (Finset.Ico 1 n) hJ_meas hJ_disj
          fun k hk ↦ hint.mono_set (hJ_sub k hk)).symm
    _ ≤ ∫ x in Set.Ioo 0 1, h x :=
        setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioo hnonneg)
          (Eventually.of_forall (Set.iUnion₂_subset hJ_sub))

end ProbabilityTheory

end
