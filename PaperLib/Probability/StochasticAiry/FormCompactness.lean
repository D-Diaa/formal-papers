module

public import PaperLib.Probability.StochasticAiry.FormDomain
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Pointwise Evaluation, Boundary Trace, Injectivity, and Rellich Compactness on `SAOFormDomain`

Establishes continuous `1/2`-Hölder pointwise evaluation `saoEval w`, continuous boundary trace
`saoTraceZero w` at the origin, injectivity `saoToL2_injective`, unit-interval trace bounds, and
Rellich compactness `isCompactOperator_saoToL2` of the inclusion `SAOFormDomain w →L[ℝ] L²((0, ∞))`.

## Main declarations

* `ProbabilityTheory.saoTraceZero`, `ProbabilityTheory.saoTraceZero_saoEmbedCore`,
  `ProbabilityTheory.saoTraceZero_top`: continuous boundary trace at `0` vanishing at `w = ⊤`.
* `ProbabilityTheory.saoEval`, `ProbabilityTheory.saoEvalCLM`,
  `ProbabilityTheory.continuous_saoEval`, `ProbabilityTheory.saoToL2_ae_eq_saoEval`: continuous
  pointwise representative on `[0, ∞)` agreeing almost everywhere with `saoToL2 w u`.
* `ProbabilityTheory.abs_saoEval_sub_le`, `ProbabilityTheory.sq_saoEval_le`,
  `ProbabilityTheory.sq_saoTraceZero_le_scaled`, `ProbabilityTheory.sq_saoEval_add_one_le`,
  `ProbabilityTheory.sqrt_mul_sq_saoEval_add_one_le`,
  `ProbabilityTheory.setIntegral_Ioi_saoToL2_sq_le`: Sobolev–Hölder, boundary, unit-interval, and
  confining tail estimates.
* `ProbabilityTheory.saoToL2_injective`, `ProbabilityTheory.isCompactOperator_saoToL2`:
  injectivity and Rellich compactness of `saoToL2 w`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### Continuous boundary trace `saoTraceZero` and pointwise evaluation `saoEval` -/

private lemma inner_indicatorConstLp_Ioc_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (g : SAOHalfLineL2) :
    ⟪indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
      (saoHalfLineMeasure_Ioc_ne_top a b) (1 : ℝ), g⟫_ℝ = ∫ t in a..b, (g : ℝ → ℝ) t := by
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ ht ↦ lt_of_le_of_lt ha ht.1
  rw [L2.inner_def, intervalIntegral.integral_of_le hab]
  calc ∫ t, ⟪indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
        (saoHalfLineMeasure_Ioc_ne_top a b) (1 : ℝ) t, g t⟫_ℝ ∂saoHalfLineMeasure
      = ∫ t, (Ioc a b).indicator (fun y ↦ g y) t ∂saoHalfLineMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (μ := saoHalfLineMeasure) (p := 2) (s := Ioc a b)
          (hs := measurableSet_Ioc) (hμs := saoHalfLineMeasure_Ioc_ne_top a b) (c := (1 : ℝ))]
          with t ht
        rw [RCLike.inner_apply, conj_trivial, ht]
        by_cases hm : t ∈ Ioc a b <;> simp [hm]
    _ = ∫ t in Ioc a b, g t := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr hsub]

private lemma integrableOn_Ioc_of_saoHalfLineL2 (g : SAOHalfLineL2) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (g : ℝ → ℝ) (Ioc a b) volume := by
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_le_of_lt ha hx.1
  have hmem : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Ioc a b)) :=
    (Lp.memLp g).mono_measure (Measure.restrict_mono hsub le_rfl)
  have _ : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
  exact hmem.integrable one_le_two

private lemma intervalIntegrable_of_saoHalfLineL2 (g : SAOHalfLineL2) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (g : ℝ → ℝ) volume a b :=
  ⟨integrableOn_Ioc_of_saoHalfLineL2 g ha, integrableOn_Ioc_of_saoHalfLineL2 g hb⟩

private lemma abs_integral_Ioc_saoHalfLineL2_le_restrict (g : SAOHalfLineL2) {a b x y : ℝ}
    (ha : 0 ≤ a) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    |∫ t in x..y, (g : ℝ → ℝ) t| ≤ Real.sqrt (y - x) *
      ‖saoRestrictMeasCLM (s := Ioc a b) (fun _ h ↦ lt_of_le_of_lt ha h.1) g‖ := by
  let μab := volume.restrict (Ioc a b); have hsub_xy : Ioc x y ⊆ Ioc a b := Ioc_subset_Ioc hax hyb
  have hfin : μab (Ioc x y) ≠ ∞ := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub_xy, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let ind : Lp ℝ 2 μab := indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℝ)
  let g_ab := saoRestrictMeasCLM (s := Ioc a b) (fun _ h ↦ lt_of_le_of_lt ha h.1) g
  have hinner : ⟪ind, g_ab⟫_ℝ = ∫ t in x..y, (g : ℝ → ℝ) t := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hxy]
    calc ∫ t, ⟪ind t, g_ab t⟫_ℝ ∂μab
        = ∫ t, (Ioc x y).indicator (fun s ↦ g s) t ∂μab := by
          refine integral_congr_ae ?_
          filter_upwards [indicatorConstLp_coeFn (μ := μab) (p := 2) (s := Ioc x y)
              (hs := measurableSet_Ioc) (hμs := hfin) (c := (1 : ℝ)),
            saoRestrictMeasCLM_coeFn (s := Ioc a b) (fun _ h ↦ lt_of_le_of_lt ha h.1) g]
            with t ht1 ht2
          rw [RCLike.inner_apply, conj_trivial, ht1, ht2]; by_cases ht : t ∈ Ioc x y <;> simp [ht]
      _ = ∫ t in Ioc x y, g t := by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr hsub_xy]
  have hnorm : ‖ind‖ = Real.sqrt (y - x) := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      ENNReal.toReal_ofNat, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hsub_xy, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy),
      Real.sqrt_eq_rpow]
  rw [← hinner, ← hnorm]; exact abs_real_inner_le_norm ind g_ab

private lemma abs_intervalIntegral_saoHalfLineL2_le_restrict (g : SAOHalfLineL2) {a b x y : ℝ}
    (ha : 0 ≤ a) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |∫ t in x..y, (g : ℝ → ℝ) t| ≤ Real.sqrt |y - x| *
      ‖saoRestrictMeasCLM (s := Ioc a b) (fun _ h ↦ lt_of_le_of_lt ha h.1) g‖ := by
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact abs_integral_Ioc_saoHalfLineL2_le_restrict g ha hx.1 hxy hy.2
  · rw [intervalIntegral.integral_symm, abs_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact abs_integral_Ioc_saoHalfLineL2_le_restrict g ha hy.1 hyx hx.2

private lemma abs_intervalIntegral_saoHalfLineL2_le (g : SAOHalfLineL2) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |∫ t in a..b, (g : ℝ → ℝ) t| ≤ Real.sqrt |b - a| * ‖g‖ :=
  (abs_intervalIntegral_saoHalfLineL2_le_restrict g (le_min ha hb)
    (a := min a b) (b := max a b) ⟨min_le_left a b, le_max_left a b⟩
    ⟨min_le_right a b, le_max_right a b⟩).trans
    (mul_le_mul_of_nonneg_left (norm_saoRestrictMeasCLM_le _ g) (Real.sqrt_nonneg _))

/-- `1/2`-Hölder estimate on `saoFormCore w`: for `0 ≤ x, y`,
`|φ y - φ x| ≤ √|y - x| * √(halfLineL2NormSq (deriv φ))`. -/
theorem abs_sub_le_sqrt_mul_saoFormCore {w : WithTop ℝ} {φ : ℝ → ℝ}
    (hφ : φ ∈ saoFormCore w) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |φ y - φ x| ≤ Real.sqrt |y - x| * Real.sqrt (halfLineL2NormSq (deriv φ)) := by
  have hφ' := mem_saoFormCore_iff.mp hφ
  have hd : Differentiable ℝ φ := (hφ'.1.of_le (by simp)).differentiable one_ne_zero
  have hc : Continuous (deriv φ) := ContDiff.continuous_deriv hφ'.1 (by simp)
  have hftc : φ y - φ x = ∫ t in x..y, deriv φ t := (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hd t).hasDerivAt) (hc.intervalIntegrable x y)).symm
  have hmem := memLp_deriv_of_mem_saoFormCore hφ
  have hae : ∫ t in x..y, deriv φ t = ∫ t in x..y, (hmem.toLp (deriv φ) : ℝ → ℝ) t := by
    rcases le_total x y with hxy | hyx
    · rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (s := Ioc x y) (t := Ioi 0)
        (fun _ ht ↦ lt_of_le_of_lt hx ht.1) hmem.coeFn_toLp.symm)
    · rw [intervalIntegral.integral_symm,
        intervalIntegral.integral_symm (f := (hmem.toLp (deriv φ) : ℝ → ℝ)),
        intervalIntegral.integral_of_le hyx, intervalIntegral.integral_of_le hyx]
      exact congrArg Neg.neg (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (s := Ioc y x) (t := Ioi 0) (fun _ ht ↦ lt_of_le_of_lt hy ht.1) hmem.coeFn_toLp.symm))
  rw [hftc, hae, ← halfLineL2Norm_def, ← norm_toLp_eq_halfLineL2Norm hmem]
  exact abs_intervalIntegral_saoHalfLineL2_le (hmem.toLp (deriv φ)) hx hy

private lemma memLp_Ioc_one_sub :
    MemLp ((Ioc (0 : ℝ) 1).indicator (fun t ↦ 1 - t)) 2 saoHalfLineMeasure := by
  refine (memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℝ)
    (Or.inr (saoHalfLineMeasure_Ioc_ne_top 0 1))).mono'
    ((continuous_const.sub continuous_id).aestronglyMeasurable.indicator measurableSet_Ioc) ?_
  filter_upwards with x; by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1]
  · simp [hx]

/-- Continuous boundary trace functional `SAOFormDomain w →L[ℝ] ℝ` extending `φ ↦ φ 0`. -/
def saoTraceZero (w : WithTop ℝ) : SAOFormDomain w →L[ℝ] ℝ :=
  (innerSL ℝ (indicatorConstLp 2 (s := Ioc 0 1) measurableSet_Ioc
      (saoHalfLineMeasure_Ioc_ne_top 0 1) (1 : ℝ))).comp (saoToL2 w) -
    (innerSL ℝ (memLp_Ioc_one_sub.toLp ((Ioc 0 1).indicator (fun t ↦ 1 - t)))).comp (saoDerivL2 w)

/-- Evaluation of `saoTraceZero w` on `saoEmbedCore w φ hφ` equals `φ 0`. -/
@[simp, grind =]
theorem saoTraceZero_saoEmbedCore (w : WithTop ℝ) (φ : ℝ → ℝ) (hφ : φ ∈ saoFormCore w) :
    saoTraceZero w (saoEmbedCore w φ hφ) = φ 0 := by
  have hφ' := mem_saoFormCore_iff.mp hφ
  simp only [saoTraceZero, sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    saoToL2_saoEmbedCore, saoDerivL2_saoEmbedCore, inner_indicatorConstLp_Ioc_eq le_rfl zero_le_one]
  have hi1 : ∫ t in (0 : ℝ)..1, (((memLp_of_mem_saoFormCore hφ).toLp φ : SAOHalfLineL2) : ℝ → ℝ) t =
      ∫ t in (0 : ℝ)..1, φ t := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (s := Ioc 0 1) (t := Ioi 0)
      (fun _ hx ↦ hx.1) (memLp_of_mem_saoFormCore hφ).coeFn_toLp)
  have hi2 : ⟪memLp_Ioc_one_sub.toLp ((Ioc 0 1).indicator (fun t ↦ 1 - t)),
      (memLp_deriv_of_mem_saoFormCore hφ).toLp (deriv φ)⟫_ℝ =
      ∫ t in (0 : ℝ)..1, (1 - t) * deriv φ t := by
    rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
      ← integral_indicator measurableSet_Ioc]
    have heq : ∫ x, (Ioc 0 1).indicator (fun t ↦ (1 - t) * deriv φ t) x ∂saoHalfLineMeasure =
        ∫ x, (Ioc 0 1).indicator (fun t ↦ (1 - t) * deriv φ t) x ∂volume := by
      rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr fun _ (hx : _ ∈ Ioc _ _) ↦ hx.1]
    rw [← heq]; refine integral_congr_ae ?_
    filter_upwards [memLp_Ioc_one_sub.coeFn_toLp,
      (memLp_deriv_of_mem_saoFormCore hφ).coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2]
    by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [hx, mul_comm]
  rw [hi1, hi2]
  have hd : Differentiable ℝ φ := (hφ'.1.of_le (by simp)).differentiable one_ne_zero
  have hint_a : IntervalIntegrable (fun t ↦ -φ t) volume 0 1 :=
    (hφ'.1.continuous.fun_neg).intervalIntegrable 0 1
  have hint_b : IntervalIntegrable (fun t ↦ (1 - t) * deriv φ t) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (ContDiff.continuous_deriv hφ'.1 (by simp))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ (1 - t) * φ t) (f' := fun t ↦ -φ t + (1 - t) * deriv φ t)
    (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_sub 1).fun_mul (hd t).hasDerivAt)
    (hint_a.add hint_b)
  rw [intervalIntegral.integral_add hint_a hint_b, intervalIntegral.integral_neg] at hftc; linarith

/-- At `w = ⊤` (Dirichlet boundary condition), `saoTraceZero ⊤` vanishes identically. -/
@[simp, grind =]
theorem saoTraceZero_top : saoTraceZero ⊤ = 0 := by
  ext u; obtain ⟨φ, hφ, htend⟩ := exists_seq_saoFormCore_tendsto u
  have hlim1 : Tendsto (fun n ↦ saoTraceZero ⊤ (saoEmbedCore ⊤ (φ n) (hφ n))) atTop
      (𝓝 (saoTraceZero ⊤ u)) := ((saoTraceZero ⊤).continuous.tendsto u).comp htend
  have h0 (n : ℕ) : saoTraceZero ⊤ (saoEmbedCore ⊤ (φ n) (hφ n)) = 0 := by
    rw [saoTraceZero_saoEmbedCore]; exact (mem_saoFormCore_iff.mp (hφ n)).2.2 rfl
  simp_rw [h0] at hlim1; exact tendsto_nhds_unique hlim1 tendsto_const_nhds

/-- Continuous pointwise evaluation of `u ∈ SAOFormDomain w` at `x : ℝ` (constant on `(-∞, 0]`):
`saoTraceZero w u + ∫ t in 0..(max x 0), saoDerivL2 w u t`. -/
def saoEval (w : WithTop ℝ) (u : SAOFormDomain w) (x : ℝ) : ℝ :=
  saoTraceZero w u + ∫ t in (0 : ℝ)..(max x 0), (saoDerivL2 w u : ℝ → ℝ) t

/-- Definitional expansion of `ProbabilityTheory.saoEval`. -/
theorem saoEval_def (w : WithTop ℝ) (u : SAOFormDomain w) (x : ℝ) :
    saoEval w u x = saoTraceZero w u + ∫ t in (0 : ℝ)..(max x 0), (saoDerivL2 w u : ℝ → ℝ) t := by
  rfl

/-- Bundled continuous linear point evaluation `u ↦ saoEval w u x` on `SAOFormDomain w`. -/
def saoEvalCLM (w : WithTop ℝ) (x : ℝ) : SAOFormDomain w →L[ℝ] ℝ :=
  saoTraceZero w + (innerSL ℝ (indicatorConstLp 2 (s := Ioc 0 (max x 0)) measurableSet_Ioc
    (saoHalfLineMeasure_Ioc_ne_top 0 (max x 0)) (1 : ℝ))).comp (saoDerivL2 w)

@[simp, grind =]
theorem saoEvalCLM_apply (w : WithTop ℝ) (x : ℝ) (u : SAOFormDomain w) :
    saoEvalCLM w x u = saoEval w u x := by
  simp only [saoEvalCLM, saoEval_def, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, inner_indicatorConstLp_Ioc_eq le_rfl (le_max_right x 0)]

@[simp, grind =]
theorem saoEval_zero (w : WithTop ℝ) (u : SAOFormDomain w) : saoEval w u 0 = saoTraceZero w u := by
  simp [saoEval_def]

@[grind =]
theorem saoEval_top_zero (u : SAOFormDomain ⊤) : saoEval ⊤ u 0 = 0 := by simp

theorem saoEval_add (w : WithTop ℝ) (u v : SAOFormDomain w) (x : ℝ) :
    saoEval w (u + v) x = saoEval w u x + saoEval w v x := by
  simpa only [saoEvalCLM_apply] using map_add (saoEvalCLM w x) u v

theorem saoEval_sub (w : WithTop ℝ) (u v : SAOFormDomain w) (x : ℝ) :
    saoEval w (u - v) x = saoEval w u x - saoEval w v x := by
  simpa only [saoEvalCLM_apply] using map_sub (saoEvalCLM w x) u v

theorem saoEval_smul (w : WithTop ℝ) (c : ℝ) (u : SAOFormDomain w) (x : ℝ) :
    saoEval w (c • u) x = c * saoEval w u x := by
  simpa only [saoEvalCLM_apply, smul_eq_mul] using map_smul (saoEvalCLM w x) c u

/-- On `saoEmbedCore w φ hφ` and `x ≥ 0`, `saoEval w` evaluates to `φ x`. -/
theorem saoEval_saoEmbedCore (w : WithTop ℝ) (φ : ℝ → ℝ) (hφ : φ ∈ saoFormCore w)
    {x : ℝ} (hx : 0 ≤ x) : saoEval w (saoEmbedCore w φ hφ) x = φ x := by
  have hφ' := mem_saoFormCore_iff.mp hφ
  rw [saoEval_def, saoTraceZero_saoEmbedCore, max_eq_left hx, saoDerivL2_saoEmbedCore,
    intervalIntegral.integral_of_le hx, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (s := Ioc 0 x) (t := Ioi 0) (fun _ ht ↦ ht.1) (memLp_deriv_of_mem_saoFormCore hφ).coeFn_toLp),
    ← intervalIntegral.integral_of_le hx]
  have hd : Differentiable ℝ φ := (hφ'.1.of_le (by simp)).differentiable one_ne_zero
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hd t).hasDerivAt)
    ((ContDiff.continuous_deriv hφ'.1 (by simp)).intervalIntegrable 0 x)]
  ring

/-- Fundamental theorem of calculus for `saoEval w u` on `[0, ∞)`. -/
theorem saoEval_sub_eq_intervalIntegral (w : WithTop ℝ) (u : SAOFormDomain w)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    saoEval w u y - saoEval w u x = ∫ t in x..y, (saoDerivL2 w u : ℝ → ℝ) t := by
  rw [saoEval_def, saoEval_def, max_eq_left hx, max_eq_left hy]
  linarith [intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_of_saoHalfLineL2 (saoDerivL2 w u) le_rfl hy)
    (intervalIntegrable_of_saoHalfLineL2 (saoDerivL2 w u) le_rfl hx)]

/-- `1/2`-Hölder estimate `|saoEval w u y - saoEval w u x| ≤ √|y - x| * ‖saoDerivL2 w u‖`. -/
theorem abs_saoEval_sub_le_norm_saoDerivL2 (w : WithTop ℝ) (u : SAOFormDomain w)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |saoEval w u y - saoEval w u x| ≤ Real.sqrt |y - x| * ‖saoDerivL2 w u‖ := by
  rw [saoEval_sub_eq_intervalIntegral w u hx hy]
  exact abs_intervalIntegral_saoHalfLineL2_le (saoDerivL2 w u) hx hy

/-- `1/2`-Hölder estimate `|saoEval w u y - saoEval w u x| ≤ √|y - x| * ‖u‖`. -/
theorem abs_saoEval_sub_le (w : WithTop ℝ) (u : SAOFormDomain w)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |saoEval w u y - saoEval w u x| ≤ Real.sqrt |y - x| * ‖u‖ :=
  (abs_saoEval_sub_le_norm_saoDerivL2 w u hx hy).trans
    (mul_le_mul_of_nonneg_left (norm_saoDerivL2_le w u) (Real.sqrt_nonneg _))

/-- Continuity of `x ↦ saoEval w u x` on `ℝ`. -/
theorem continuous_saoEval (w : WithTop ℝ) (u : SAOFormDomain w) : Continuous (saoEval w u) := by
  rw [Metric.continuous_iff]; intro x ε hε
  let C : ℝ := ‖u‖ + 1; have hC : 0 < C := by positivity
  refine ⟨(ε / C) ^ 2, by positivity, fun y hy ↦ ?_⟩
  have hm : |max y 0 - max x 0| ≤ |y - x| := by
    rcases le_total y 0 with hy0 | hy0 <;> rcases le_total x 0 with hx0 | hx0
    · simp [max_eq_right hy0, max_eq_right hx0]
    · rw [max_eq_right hy0, max_eq_left hx0, zero_sub, abs_neg, abs_of_nonneg hx0,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hy0, max_eq_right hx0, sub_zero, abs_of_nonneg hy0,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hy0, max_eq_left hx0]
  rw [Real.dist_eq, show saoEval w u y = saoEval w u (max y 0) by simp [saoEval_def],
    show saoEval w u x = saoEval w u (max x 0) by simp [saoEval_def]]
  have hlt : Real.sqrt |max y 0 - max x 0| < ε / C := by
    rw [← Real.sqrt_sq (div_nonneg hε.le hC.le)]
    exact Real.sqrt_lt_sqrt (abs_nonneg _) (hm.trans_lt (by simpa [Real.dist_eq] using hy))
  calc |saoEval w u (max y 0) - saoEval w u (max x 0)|
      ≤ Real.sqrt |max y 0 - max x 0| * ‖u‖ :=
        abs_saoEval_sub_le w u (le_max_right x 0) (le_max_right y 0)
    _ ≤ Real.sqrt |max y 0 - max x 0| * C :=
        mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) (Real.sqrt_nonneg _)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hlt hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-! ### Almost-everywhere identification with `saoToL2` and `saoSqrtWeightL2` -/

private lemma abs_saoEval_le_on_Ioc (w : WithTop ℝ) (v : SAOFormDomain w) {B x : ℝ}
    (hx : x ∈ Ioc 0 B) :
    |saoEval w v x| ≤ (‖saoTraceZero w‖ + Real.sqrt B) * ‖v‖ := by
  have h1 := abs_saoEval_sub_le w v le_rfl hx.1.le
  rw [sub_zero, abs_of_pos hx.1, saoEval_zero] at h1
  have h0 : |saoTraceZero w v| ≤ ‖saoTraceZero w‖ * ‖v‖ := (saoTraceZero w).le_opNorm v
  have htri : |saoEval w v x| ≤ |saoTraceZero w v| + |saoEval w v x - saoTraceZero w v| := by
    simpa using abs_add_le (saoTraceZero w v) (saoEval w v x - saoTraceZero w v)
  have hsq : Real.sqrt x * ‖v‖ ≤ Real.sqrt B * ‖v‖ :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx.2) (norm_nonneg v)
  linarith

private lemma ae_eq_mul_saoEval (w : WithTop ℝ) (u : SAOFormDomain w) {m : ℝ → ℝ}
    (hm_cont : Continuous m) (hm_nn : ∀ x, 0 ≤ x → 0 ≤ m x)
    (hm_mono : MonotoneOn m (Ici 0)) (F : SAOFormDomain w →L[ℝ] SAOHalfLineL2)
    (hcore : ∀ (φ : ℝ → ℝ) (hφ : φ ∈ saoFormCore w),
      (F (saoEmbedCore w φ hφ) : ℝ → ℝ) =ᵐ[saoHalfLineMeasure] fun x ↦ m x * φ x) :
    (F u : ℝ → ℝ) =ᵐ[saoHalfLineMeasure] fun x ↦ m x * saoEval w u x := by
  obtain ⟨φ, hφ, htend⟩ := exists_seq_saoFormCore_tendsto u
  have hIoc (N : ℕ) : (F u : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 (N + 1 : ℝ))]
      fun x ↦ m x * saoEval w u x := by
    let B : ℝ := N + 1
    have hB_pos : 0 < B := by dsimp only [B]; positivity
    let K : ℝ := m B * (‖saoTraceZero w‖ + Real.sqrt B)
    have hK_nn : 0 ≤ K := mul_nonneg (hm_nn B hB_pos.le) (by positivity)
    let μN := volume.restrict (Ioc 0 B)
    have hμN_univ : μN.real univ = B := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hB_pos.le]
    have _ : IsFiniteMeasure μN := ⟨by simp [μN, Real.volume_Ioc]⟩
    have hpt_bd (v : SAOFormDomain w) {x : ℝ} (hx : x ∈ Ioc 0 B) :
        |m x * saoEval w v x| ≤ K * ‖v‖ := by
      rw [abs_mul, abs_of_nonneg (hm_nn x hx.1.le)]
      have h1 : m x ≤ m B := hm_mono (mem_Ici.mpr hx.1.le) (mem_Ici.mpr hB_pos.le) hx.2
      exact (mul_le_mul h1 (abs_saoEval_le_on_Ioc w v hx)
        (abs_nonneg _) (hm_nn B hB_pos.le)).trans_eq (by dsimp only [K]; ring)
    have hm_v (v : SAOFormDomain w) : MemLp (fun x ↦ m x * saoEval w v x) 2 μN := by
      refine MemLp.of_bound ((hm_cont.mul (continuous_saoEval w v)).aestronglyMeasurable)
        (K * ‖v‖) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x (hx : x ∈ Ioc 0 B)
      simpa only [Real.norm_eq_abs] using hpt_bd v hx
    let R := saoRestrictMeasCLM (s := Ioc 0 B) (fun _ hx ↦ hx.1)
    have hlim1 : Tendsto (fun n ↦ R (F (saoEmbedCore w (φ n) (hφ n)))) atTop (𝓝 (R (F u))) :=
      ((R.continuous.comp F.continuous).tendsto u).comp htend
    have hlim2 : Tendsto (fun n ↦ (hm_v (saoEmbedCore w (φ n) (hφ n))).toLp
        (fun x ↦ m x * saoEval w (saoEmbedCore w (φ n) (hφ n)) x)) atTop
        (𝓝 ((hm_v u).toLp (fun x ↦ m x * saoEval w u x))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (((tendsto_iff_norm_sub_tendsto_zero.mp htend).const_mul (K * Real.sqrt B))
          |>.trans (by simp))
      have hsq : ‖(hm_v (saoEmbedCore w (φ n) (hφ n))).toLp _ - (hm_v u).toLp _‖ ^ 2 ≤
          (K * Real.sqrt B * ‖saoEmbedCore w (φ n) (hφ n) - u‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        calc ∫ x, ⟪((hm_v (saoEmbedCore w (φ n) (hφ n))).toLp _ - (hm_v u).toLp _) x,
              ((hm_v (saoEmbedCore w (φ n) (hφ n))).toLp _ - (hm_v u).toLp _) x⟫_ℝ ∂μN
            ≤ ∫ _, ((K * ‖saoEmbedCore w (φ n) (hφ n) - u‖) ^ 2) ∂μN := by
              refine integral_mono_ae (L2.integrable_inner _ _) (integrable_const _) ?_
              filter_upwards [
                Lp.coeFn_sub ((hm_v (saoEmbedCore w (φ n) (hφ n))).toLp _) ((hm_v u).toLp _),
                (hm_v (saoEmbedCore w (φ n) (hφ n))).coeFn_toLp, (hm_v u).coeFn_toLp,
                ae_restrict_mem measurableSet_Ioc] with x hsub hx1 hx2 (hm : x ∈ Ioc 0 B)
              rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hx1, hx2,
                ← mul_sub, ← saoEval_sub, ← sq, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hpt_bd _ hm) 2
          _ = (K * Real.sqrt B * ‖saoEmbedCore w (φ n) (hφ n) - u‖) ^ 2 := by
              rw [integral_const, smul_eq_mul, hμN_univ]
              have hBsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
              calc B * (K * ‖saoEmbedCore w (φ n) (hφ n) - u‖) ^ 2
                  = Real.sqrt B ^ 2 * K ^ 2 * ‖saoEmbedCore w (φ n) (hφ n) - u‖ ^ 2 := by
                    rw [hBsq]; ring
                _ = (K * Real.sqrt B * ‖saoEmbedCore w (φ n) (hφ n) - u‖) ^ 2 := by ring
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hs
    have hseq_eq (n : ℕ) : R (F (saoEmbedCore w (φ n) (hφ n))) =
        (hm_v (saoEmbedCore w (φ n) (hφ n))).toLp
          (fun x ↦ m x * saoEval w (saoEmbedCore w (φ n) (hφ n)) x) := by
      apply Lp.ext
      filter_upwards [saoRestrictMeasCLM_coeFn (s := Ioc 0 B) (fun _ hx ↦ hx.1)
          (F (saoEmbedCore w (φ n) (hφ n))),
        ae_restrict_of_ae_restrict_of_subset (s := Ioc 0 B) (t := Ioi 0) (fun _ hx ↦ hx.1)
          (hcore (φ n) (hφ n)),
        (hm_v (saoEmbedCore w (φ n) (hφ n))).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioc] with x hx1 hx2 hx3 (hm : x ∈ Ioc 0 B)
      dsimp only [R]; rw [hx1, hx2, hx3, saoEval_saoEmbedCore w (φ n) (hφ n) hm.1.le]
    simp_rw [hseq_eq] at hlim1
    have hLp_eq := tendsto_nhds_unique hlim1 hlim2
    filter_upwards [saoRestrictMeasCLM_coeFn (s := Ioc 0 B) (fun _ hx ↦ hx.1) (F u),
      (hm_v u).coeFn_toLp] with x hx1 hx2
    have hpt : (R (F u) : Lp ℝ 2 μN) x = ((hm_v u).toLp _ : Lp ℝ 2 μN) x := by rw [hLp_eq]
    exact hx1.symm.trans (hpt.trans hx2)
  have hall : ∀ᵐ x ∂volume, ∀ N : ℕ, x ∈ Ioc (0 : ℝ) (N + 1 : ℝ) → F u x = m x * saoEval w u x :=
    ae_all_iff.mpr fun N ↦ (ae_restrict_iff' measurableSet_Ioc).mp (hIoc N)
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hall] with x hx (hx0 : 0 < x)
  obtain ⟨N, hN⟩ := exists_nat_ge x; exact hx N ⟨hx0, hN.trans (by linarith)⟩

/-- `(saoToL2 w u : ℝ → ℝ)` agrees with `saoEval w u` a.e. under `saoHalfLineMeasure`. -/
theorem saoToL2_ae_eq_saoEval (w : WithTop ℝ) (u : SAOFormDomain w) :
    (saoToL2 w u : ℝ → ℝ) =ᵐ[saoHalfLineMeasure] saoEval w u := by
  simpa only [one_mul] using ae_eq_mul_saoEval w u (m := fun _ ↦ 1) continuous_const
    (fun _ _ ↦ zero_le_one) (fun _ _ _ _ _ ↦ le_rfl) (saoToL2 w) (fun φ hφ ↦ by
      filter_upwards [(memLp_of_mem_saoFormCore hφ).coeFn_toLp] with x hx
      simpa only [saoToL2_saoEmbedCore, one_mul] using hx)

/-- Almost-everywhere identification `saoSqrtWeightL2 w u x = √x * saoEval w u x`. -/
theorem saoSqrtWeightL2_ae_eq_sqrt_mul_saoEval (w : WithTop ℝ) (u : SAOFormDomain w) :
    (saoSqrtWeightL2 w u : ℝ → ℝ) =ᵐ[saoHalfLineMeasure] fun x ↦ Real.sqrt x * saoEval w u x :=
  ae_eq_mul_saoEval w u Real.continuous_sqrt (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun _ _ _ _ hxy ↦ Real.sqrt_le_sqrt hxy) (saoSqrtWeightL2 w)
    (fun _ hφ ↦ by
      simpa only [saoSqrtWeightL2_saoEmbedCore] using
        (memLp_sqrt_mul_of_mem_saoFormCore hφ).coeFn_toLp)

/-- Almost-everywhere identification `saoSqrtWeightL2 w u x = √x * saoToL2 w u x`. -/
theorem saoSqrtWeightL2_ae_eq_sqrt_mul_saoToL2 (w : WithTop ℝ) (u : SAOFormDomain w) :
    (saoSqrtWeightL2 w u : ℝ → ℝ) =ᵐ[saoHalfLineMeasure] fun x ↦ Real.sqrt x * saoToL2 w u x := by
  filter_upwards [saoSqrtWeightL2_ae_eq_sqrt_mul_saoEval w u, saoToL2_ae_eq_saoEval w u]
    with x h1 h2; rw [h1, h2]

/-! ### Local trace bounds, injectivity, and Rellich compactness -/

private lemma integrableOn_Ioc_sq (g : SAOHalfLineL2) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x ↦ (g x) ^ 2) (Ioc a b) volume :=
  (Lp.memLp g).integrable_sq.mono_measure
    (Measure.restrict_mono (fun _ (hx : _ ∈ Ioc a b) ↦ lt_of_le_of_lt ha hx.1) le_rfl)

private lemma setIntegral_Ioc_sq_le_norm_sq (g : SAOHalfLineL2) {a b : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioc a b, (g t) ^ 2 ≤ ‖g‖ ^ 2 := by
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ ht ↦ lt_of_le_of_lt ha ht.1
  rw [← norm_saoRestrictMeasCLM_sq hsub]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_saoRestrictMeasCLM_le hsub _) 2

/-- Local Sobolev trace bound on `[a, b]` (`0 ≤ a < b`) for `z ∈ [a, b]`. -/
theorem sq_saoEval_mem_Icc_le (w : WithTop ℝ) (u : SAOFormDomain w)
    {a b z : ℝ} (ha : 0 ≤ a) (hab : a < b) (hz : z ∈ Icc a b) :
    (saoEval w u z) ^ 2 ≤ (2 / (b - a)) * (∫ x in Set.Ioc a b, (saoToL2 w u x) ^ 2) +
      (2 * (b - a)) * ∫ x in Set.Ioc a b, (saoDerivL2 w u x) ^ 2 := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_le_of_lt ha hx.1
  let R := saoRestrictMeasCLM hsub
  have hae_eval : (fun x ↦ (saoEval w u x) ^ 2) =ᵐ[volume.restrict (Ioc a b)]
      fun x ↦ (saoToL2 w u x) ^ 2 :=
    (ae_restrict_of_ae_restrict_of_subset hsub (saoToL2_ae_eq_saoEval w u)).mono fun _ hx ↦ by
      dsimp only; rw [hx]
  have hint_ev := (integrableOn_Ioc_sq (saoToL2 w u) ha).congr_fun_ae hae_eval.symm
  have hpt : ∀ x ∈ Ioc a b, (saoEval w u z) ^ 2 ≤
      2 * (saoEval w u x) ^ 2 + 2 * (b - a) * ‖R (saoDerivL2 w u)‖ ^ 2 := by
    intro x hx
    have hcs := abs_intervalIntegral_saoHalfLineL2_le_restrict (saoDerivL2 w u) ha
      ⟨hx.1.le, hx.2⟩ hz
    rw [← saoEval_sub_eq_intervalIntegral w u (ha.trans hx.1.le) (ha.trans hz.1)] at hcs
    have hlen : |z - x| ≤ b - a := abs_le.mpr ⟨by linarith [hz.1, hx.2], by linarith [hz.2, hx.1]⟩
    have hsq_diff : (saoEval w u z - saoEval w u x) ^ 2 ≤ (b - a) * ‖R (saoDerivL2 w u)‖ ^ 2 := by
      calc (saoEval w u z - saoEval w u x) ^ 2
          ≤ (Real.sqrt |z - x| * ‖R (saoDerivL2 w u)‖) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = |z - x| * ‖R (saoDerivL2 w u)‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
        _ ≤ (b - a) * ‖R (saoDerivL2 w u)‖ ^ 2 := mul_le_mul_of_nonneg_right hlen (sq_nonneg _)
    nlinarith [sq_nonneg (saoEval w u x - (saoEval w u z - saoEval w u x))]
  have hint_c : IntegrableOn (fun _ : ℝ ↦ 2 * (b - a) * ‖R (saoDerivL2 w u)‖ ^ 2)
      (Ioc a b) volume := integrableOn_const (hs := by simp [Real.volume_Ioc])
  have hint_int := setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Ioc]))
    ((hint_ev.const_mul 2).fun_add hint_c) measurableSet_Ioc hpt
  rw [setIntegral_const, smul_eq_mul, integral_add (hint_ev.const_mul 2) hint_c,
    integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal hL.le, integral_congr_ae hae_eval, norm_saoRestrictMeasCLM_sq] at hint_int
  have hdiv := mul_le_mul_of_nonneg_left hint_int (inv_pos.mpr hL).le
  have hne : b - a ≠ 0 := hL.ne'
  rw [div_eq_mul_inv]
  calc (saoEval w u z) ^ 2 = (b - a)⁻¹ * ((b - a) * (saoEval w u z) ^ 2) := by field_simp [hne]
    _ ≤ (b - a)⁻¹ * (2 * (∫ x in Ioc a b, (saoToL2 w u x) ^ 2) +
          (b - a) * (2 * (b - a) * ∫ x in Ioc a b, (saoDerivL2 w u x) ^ 2)) := hdiv
    _ = 2 * (b - a)⁻¹ * (∫ x in Ioc a b, (saoToL2 w u x) ^ 2) +
          2 * (b - a) * ∫ x in Ioc a b, (saoDerivL2 w u x) ^ 2 := by field_simp [hne]

/-- The canonical inclusion `saoToL2 w : SAOFormDomain w →L[ℝ] SAOHalfLineL2` is injective. -/
theorem saoToL2_injective (w : WithTop ℝ) : Function.Injective (saoToL2 w) := by
  rw [injective_iff_map_eq_zero]; intro u hu1
  have hu3 : saoSqrtWeightL2 w u = 0 := by
    apply Lp.ext
    filter_upwards [saoSqrtWeightL2_ae_eq_sqrt_mul_saoToL2 w u,
      hu1 ▸ Lp.coeFn_zero ℝ 2 saoHalfLineMeasure, Lp.coeFn_zero ℝ 2 saoHalfLineMeasure]
      with x h1 h2 h3
    rw [h1, h2, Pi.zero_apply, mul_zero, h3, Pi.zero_apply]
  have hev {x : ℝ} (hx : 0 ≤ x) : saoEval w u x = 0 := by
    by_contra hne
    have hpos : 0 < (saoEval w u x) ^ 2 := sq_pos_of_ne_zero hne
    let L : ℝ := (saoEval w u x) ^ 2 / (4 * (‖saoDerivL2 w u‖ ^ 2 + 1))
    have hL : 0 < L := by dsimp only [L]; positivity
    have hloc := sq_saoEval_mem_Icc_le w u hx (lt_add_of_pos_right x hL)
      ⟨le_rfl, (lt_add_of_pos_right x hL).le⟩
    rw [add_sub_cancel_left, hu1] at hloc
    have h1 := setIntegral_Ioc_sq_le_norm_sq (0 : SAOHalfLineL2) (b := x + L) hx
    have h1_nn : 0 ≤ ∫ t in Ioc x (x + L), ((0 : SAOHalfLineL2) t) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    rw [norm_zero, sq, mul_zero] at h1
    have h1_eq : ∫ t in Ioc x (x + L), ((0 : SAOHalfLineL2) t) ^ 2 = 0 := le_antisymm h1 h1_nn
    have h2 := setIntegral_Ioc_sq_le_norm_sq (saoDerivL2 w u) (b := x + L) hx
    rw [h1_eq, mul_zero, zero_add] at hloc
    have hbd : (saoEval w u x) ^ 2 ≤ 2 * L * (‖saoDerivL2 w u‖ ^ 2 + 1) := by nlinarith
    have hlt : 2 * L * (‖saoDerivL2 w u‖ ^ 2 + 1) = (saoEval w u x) ^ 2 / 2 := by
      dsimp only [L]
      have hd : ‖saoDerivL2 w u‖ ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hd]; ring
    linarith
  have hu2 : saoDerivL2 w u = 0 := by
    let K : Submodule ℝ SAOHalfLineL2 :=
      LinearMap.ker (innerSL ℝ (saoDerivL2 w u) : SAOHalfLineL2 →ₗ[ℝ] ℝ)
    have hK_closed : IsClosed (K : Set SAOHalfLineL2) :=
      isClosed_eq (innerSL ℝ (saoDerivL2 w u)).continuous continuous_const
    have hK_top : K = ⊤ := by
      apply top_unique; rw [← dense_span_indicatorConstLp_Ioc_pos]
      refine Submodule.topologicalClosure_minimal _ ?_ hK_closed; rw [Submodule.span_le]
      rintro _ ⟨a, b, ha, hab, rfl⟩
      change ⟪saoDerivL2 w u, indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc _ (1 : ℝ)⟫_ℝ = 0
      rw [real_inner_comm, inner_indicatorConstLp_Ioc_eq ha.le hab.le,
        ← saoEval_sub_eq_intervalIntegral w u ha.le (ha.trans hab).le,
        hev (ha.trans hab).le, hev ha.le, sub_self]
    exact inner_self_eq_zero.mp (show saoDerivL2 w u ∈ K by rw [hK_top]; trivial)
  exact ext_saoFormDomain (hu1.trans (map_zero _).symm) (hu2.trans (map_zero _).symm)
    (hu3.trans (map_zero _).symm)

/-- Global pointwise bound `(saoEval w u x) ^ 2 ≤ 2 * ‖u‖ ^ 2` for `x ≥ 0`. -/
theorem sq_saoEval_le (w : WithTop ℝ) (u : SAOFormDomain w) {x : ℝ} (hx : 0 ≤ x) :
    (saoEval w u x) ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
  have hloc := sq_saoEval_mem_Icc_le w u hx (lt_add_one x) ⟨le_rfl, (lt_add_one x).le⟩
  rw [add_sub_cancel_left, div_one, mul_one] at hloc
  linarith [setIntegral_Ioc_sq_le_norm_sq (saoToL2 w u) (b := x + 1) hx,
    setIntegral_Ioc_sq_le_norm_sq (saoDerivL2 w u) (b := x + 1) hx,
    norm_saoFormDomain_sq w u, sq_nonneg ‖saoSqrtWeightL2 w u‖]

/-- Pointwise evaluation bound on `saoFormCore w`: for every `x₀ ≥ 0`,
`φ x₀ ^ 2 ≤ 2 * saoStarNormSq φ`. -/
theorem sq_apply_le_two_mul_saoStarNormSq {w : WithTop ℝ} {φ : ℝ → ℝ}
    (hφ : φ ∈ saoFormCore w) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    φ x₀ ^ 2 ≤ 2 * saoStarNormSq φ := by
  have h := sq_saoEval_le w (saoEmbedCore w φ hφ) hx₀
  rwa [saoEval_saoEmbedCore w φ hφ hx₀, norm_saoEmbedCore_sq] at h

/-- Scaled boundary trace bound at `0`: for any `0 < L`,
`(saoTraceZero w u) ^ 2 ≤ (2 / L) * ‖saoToL2 w u‖ ^ 2 + (2 * L) * ‖saoDerivL2 w u‖ ^ 2`. -/
theorem sq_saoTraceZero_le_scaled (w : WithTop ℝ) (u : SAOFormDomain w) {L : ℝ} (hL : 0 < L) :
    (saoTraceZero w u) ^ 2 ≤ (2 / L) * ‖saoToL2 w u‖ ^ 2 + (2 * L) * ‖saoDerivL2 w u‖ ^ 2 := by
  have hloc := sq_saoEval_mem_Icc_le w u le_rfl hL ⟨le_rfl, hL.le⟩
  rw [saoEval_zero, sub_zero] at hloc
  have h1 := setIntegral_Ioc_sq_le_norm_sq (saoToL2 w u) (b := L) le_rfl
  have h2 := setIntegral_Ioc_sq_le_norm_sq (saoDerivL2 w u) (b := L) le_rfl
  have h2L_nn : 0 ≤ 2 / L := by positivity
  nlinarith

/-- Scaled local trace bound on `(n, n + 1]`: for `n : ℕ` and `0 < L ≤ 1`,
`(saoEval w u (n + 1)) ^ 2 ≤ ∫ x in Ioc n (n + 1), ((2 / L) * u(x)^2 + (2 * L) * u'(x)^2)`. -/
theorem sq_saoEval_add_one_le_scaled (w : WithTop ℝ) (u : SAOFormDomain w) (n : ℕ)
    {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) :
    (saoEval w u ((n : ℝ) + 1)) ^ 2 ≤
      ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
        ((2 / L) * (saoToL2 w u x) ^ 2 + (2 * L) * (saoDerivL2 w u x) ^ 2) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hloc := sq_saoEval_mem_Icc_le w u (a := (n : ℝ) + 1 - L) (b := (n : ℝ) + 1)
    (by linarith) (by linarith) ⟨by linarith, le_rfl⟩
  rw [show (n : ℝ) + 1 - ((n : ℝ) + 1 - L) = L by ring] at hloc
  have hsub_L : Ioc ((n : ℝ) + 1 - L) (n + 1) ⊆ Ioc (n : ℝ) (n + 1) :=
    Ioc_subset_Ioc_left (by linarith)
  have hint1 := integrableOn_Ioc_sq (saoToL2 w u) (b := n + 1) hn0
  have hint2 := integrableOn_Ioc_sq (saoDerivL2 w u) (b := n + 1) hn0
  have hm1 := setIntegral_mono_set hint1 (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall hsub_L)
  have hm2 := setIntegral_mono_set hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall hsub_L)
  rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul]
  have h2L_nn : 0 ≤ 2 / L := by positivity
  nlinarith

/-- Unit-interval local trace bound at `n + 1`:
`(saoEval w u (n + 1)) ^ 2 ≤ 2 * ∫ x in Ioc n (n + 1), (u(x)^2 + u'(x)^2)`. -/
theorem sq_saoEval_add_one_le (w : WithTop ℝ) (u : SAOFormDomain w) (n : ℕ) :
    (saoEval w u ((n : ℝ) + 1)) ^ 2 ≤
      2 * ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
        ((saoToL2 w u x) ^ 2 + (saoDerivL2 w u x) ^ 2) := by
  have h1 := sq_saoEval_add_one_le_scaled w u n zero_lt_one le_rfl
  have hint1 := integrableOn_Ioc_sq (saoToL2 w u) (b := n + 1) (Nat.cast_nonneg n)
  have hint2 := integrableOn_Ioc_sq (saoDerivL2 w u) (b := n + 1) (Nat.cast_nonneg n)
  rw [← integral_const_mul]
  exact h1.trans (setIntegral_mono_on ((hint1.const_mul (2 / 1)).add (hint2.const_mul (2 * 1)))
    ((hint1.add hint2).const_mul 2) measurableSet_Ioc fun _ _ ↦ le_of_eq (by ring))

/-- `√(n + 1)`-weighted unit-interval trace bound:
`√(n + 1) * (saoEval w u (n + 1)) ^ 2 ≤ ∫ x in Ioc n (n + 1), (2 u² + 4 (√x u)² + 2 (u')²)`. -/
theorem sqrt_mul_sq_saoEval_add_one_le (w : WithTop ℝ) (u : SAOFormDomain w) (n : ℕ) :
    Real.sqrt ((n : ℝ) + 1) * (saoEval w u ((n : ℝ) + 1)) ^ 2 ≤
      ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
        (2 * (saoToL2 w u x) ^ 2 + 4 * (saoSqrtWeightL2 w u x) ^ 2 +
          2 * (saoDerivL2 w u x) ^ 2) := by
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsq_ge1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let L : ℝ := (Real.sqrt ((n : ℝ) + 1))⁻¹
  have hsc := mul_le_mul_of_nonneg_left
    (sq_saoEval_add_one_le_scaled w u n (inv_pos.mpr hsq_pos) (inv_le_one_of_one_le₀ hsq_ge1))
    hsq_pos.le
  rw [← integral_const_mul] at hsc
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hint1 := integrableOn_Ioc_sq (saoToL2 w u) (b := n + 1) hn0
  have hint2 := integrableOn_Ioc_sq (saoDerivL2 w u) (b := n + 1) hn0
  have hint3 := integrableOn_Ioc_sq (saoSqrtWeightL2 w u) (b := n + 1) hn0
  refine hsc.trans (setIntegral_mono_ae_restrict
    (((hint1.const_mul (2 / L)).add (hint2.const_mul (2 * L))).const_mul _)
    (((hint1.const_mul 2).add (hint3.const_mul 4)).add (hint2.const_mul 2)) ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (fun _ hx ↦ lt_of_le_of_lt hn0 hx.1) (saoSqrtWeightL2_ae_eq_sqrt_mul_saoToL2 w u),
    ae_restrict_mem measurableSet_Ioc] with x hwx (hx : x ∈ Ioc (n : ℝ) (n + 1))
  have hsimp : Real.sqrt ((n : ℝ) + 1) *
      ((2 / L) * (saoToL2 w u x) ^ 2 + (2 * L) * (saoDerivL2 w u x) ^ 2) =
      2 * ((n : ℝ) + 1) * (saoToL2 w u x) ^ 2 + 2 * (saoDerivL2 w u x) ^ 2 := by
    dsimp only [L]
    have hne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := hsq_pos.ne'
    have hsq2 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    field_simp [hne]; rw [hsq2]
  rw [hsimp, hwx, mul_pow, Real.sq_sqrt (lt_of_le_of_lt hn0 hx.1).le]
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp only [Nat.cast_zero, zero_add] at hx ⊢
    nlinarith [sq_nonneg (saoToL2 w u x), hx.1.le]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
    nlinarith [sq_nonneg (saoToL2 w u x), hx.1]

/-- Weighted `L²` tail bound: for `N ≥ 1`,
`∫ x in Ioi (N : ℝ), (saoToL2 w u x) ^ 2 ≤ (1 / N) * ‖u‖ ^ 2`. -/
theorem setIntegral_Ioi_saoToL2_sq_le (w : WithTop ℝ) (u : SAOFormDomain w)
    {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in Set.Ioi (N : ℝ), (saoToL2 w u x) ^ 2 ≤ (1 / (N : ℝ)) * ‖u‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : Ioi (N : ℝ) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hN_pos.le
  have hint1 : IntegrableOn (fun x ↦ (saoToL2 w u x) ^ 2) (Ioi (N : ℝ)) volume :=
    (Lp.memLp (saoToL2 w u)).integrable_sq.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hint3 : IntegrableOn (fun x ↦ (saoSqrtWeightL2 w u x) ^ 2) (Ioi (N : ℝ)) volume :=
    (Lp.memLp (saoSqrtWeightL2 w u)).integrable_sq.mono_measure (Measure.restrict_mono hsub le_rfl)
  calc ∫ x in Ioi (N : ℝ), (saoToL2 w u x) ^ 2
      ≤ ∫ x in Ioi (N : ℝ), (1 / (N : ℝ)) * (saoSqrtWeightL2 w u x) ^ 2 := by
        refine setIntegral_mono_ae_restrict hint1 (hint3.const_mul _) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
          (saoSqrtWeightL2_ae_eq_sqrt_mul_saoToL2 w u),
          ae_restrict_mem measurableSet_Ioi] with x hwx (hx : (N : ℝ) < x)
        rw [hwx, mul_pow, Real.sq_sqrt (hN_pos.trans hx).le]
        have h1 : 1 ≤ (1 / (N : ℝ)) * x := by rw [one_div, le_inv_mul_iff₀ hN_pos]; linarith
        nlinarith [sq_nonneg (saoToL2 w u x)]
    _ = (1 / (N : ℝ)) * ‖saoRestrictMeasCLM hsub (saoSqrtWeightL2 w u)‖ ^ 2 := by
        rw [integral_const_mul, norm_saoRestrictMeasCLM_sq]
    _ ≤ (1 / (N : ℝ)) * ‖saoSqrtWeightL2 w u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_saoRestrictMeasCLM_le hsub _) 2) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ‖u‖ ^ 2 := by gcongr; exact norm_saoSqrtWeightL2_le w u

private def saoStepApproxOp (w : WithTop ℝ) (M n : ℕ) : SAOFormDomain w →L[ℝ] SAOHalfLineL2 :=
  ∑ k ∈ Finset.range n, (saoEvalCLM w ((k : ℝ) * M / n)).smulRight
    (indicatorConstLp (μ := saoHalfLineMeasure) 2
      (s := Ioc ((k : ℝ) * M / n) (((k + 1 : ℕ) : ℝ) * M / n))
      measurableSet_Ioc (saoHalfLineMeasure_Ioc_ne_top _ _) (1 : ℝ))

private lemma isCompactOperator_saoStepApproxOp (w : WithTop ℝ) (M n : ℕ) :
    IsCompactOperator (saoStepApproxOp w M n) := by
  have hfin : ((saoStepApproxOp w M n : SAOFormDomain w →L[ℝ] SAOHalfLineL2) :
      SAOFormDomain w →ₗ[ℝ] SAOHalfLineL2).HasFiniteRange := by
    let vec : ℕ → SAOHalfLineL2 := fun k ↦ indicatorConstLp (μ := saoHalfLineMeasure) 2
      (s := Ioc ((k : ℝ) * M / n) (((k + 1 : ℕ) : ℝ) * M / n))
      measurableSet_Ioc (saoHalfLineMeasure_Ioc_ne_top _ _) (1 : ℝ)
    have hle : LinearMap.range ((saoStepApproxOp w M n : SAOFormDomain w →L[ℝ] SAOHalfLineL2) :
        SAOFormDomain w →ₗ[ℝ] SAOHalfLineL2) ≤
        Submodule.span ℝ (Set.range (fun k : Fin n ↦ vec k.val)) := by
      rintro _ ⟨u, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, saoStepApproxOp, FunLike.coe_sum,
        Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩)
    have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (fun k : Fin n ↦ vec k.val))
    exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hle)
  exact hfin.isCompactOperator

private lemma norm_sub_saoStepApproxOp_le (w : WithTop ℝ) {M n : ℕ} (hM : 1 ≤ M) (hn : 0 < n) :
    ‖saoToL2 w - saoStepApproxOp w M n‖ ≤ Real.sqrt ((1 / (M : ℝ)) + (M : ℝ) ^ 2 / n) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  have hsq : ‖(saoToL2 w - saoStepApproxOp w M n) u‖ ^ 2 ≤
      ((1 / (M : ℝ)) + (M : ℝ) ^ 2 / n) * ‖u‖ ^ 2 := by
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * M / n
    let stepFn : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range n,
      saoEval w u (t k) * (Ioc (t k) (t (k + 1))).indicator (fun _ ↦ 1) x
    have hae_step : (saoStepApproxOp w M n u : ℝ → ℝ) =ᵐ[saoHalfLineMeasure] stepFn := by
      have hcoe := Lp.coeFn_finsetSum (s := Finset.range n) fun k ↦ saoEval w u (t k) •
        indicatorConstLp (μ := saoHalfLineMeasure) 2 (s := Ioc (t k) (t (k + 1)))
          measurableSet_Ioc (saoHalfLineMeasure_Ioc_ne_top _ _) (1 : ℝ)
      have hterms : ∀ᶠ x in ae saoHalfLineMeasure, ∀ k ∈ Finset.range n,
          (saoEval w u (t k) • indicatorConstLp (μ := saoHalfLineMeasure) 2
            (s := Ioc (t k) (t (k + 1))) measurableSet_Ioc
            (saoHalfLineMeasure_Ioc_ne_top _ _) (1 : ℝ) : SAOHalfLineL2) x =
            saoEval w u (t k) * (Ioc (t k) (t (k + 1))).indicator (fun _ ↦ 1) x :=
        eventually_all_finset (Finset.range n) |>.mpr fun k _ ↦ by
          filter_upwards [Lp.coeFn_smul (saoEval w u (t k))
              (indicatorConstLp (μ := saoHalfLineMeasure) 2 (s := Ioc (t k) (t (k + 1)))
                measurableSet_Ioc (saoHalfLineMeasure_Ioc_ne_top _ _) (1 : ℝ)),
            indicatorConstLp_coeFn (μ := saoHalfLineMeasure) (p := 2) (s := Ioc (t k) (t (k + 1)))
              (hs := measurableSet_Ioc) (hμs := saoHalfLineMeasure_Ioc_ne_top _ _) (c := (1 : ℝ))]
            with x h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      rw [show saoStepApproxOp w M n u = ∑ k ∈ Finset.range n, saoEval w u (t k) •
          indicatorConstLp (μ := saoHalfLineMeasure) 2 (s := Ioc (t k) (t (k + 1)))
            measurableSet_Ioc (saoHalfLineMeasure_Ioc_ne_top _ _) (1 : ℝ) by
        simp [saoStepApproxOp, t]]
      filter_upwards [hcoe, hterms] with x hx1 hx2
      rw [hx1, Finset.sum_apply, Finset.sum_congr rfl hx2]
    have hae_diff : ((saoToL2 w - saoStepApproxOp w M n) u : ℝ → ℝ) =ᵐ[saoHalfLineMeasure]
        fun x ↦ saoEval w u x - stepFn x := by
      filter_upwards [Lp.coeFn_sub (saoToL2 w u) (saoStepApproxOp w M n u),
        saoToL2_ae_eq_saoEval w u, hae_step] with x h1 h2 h3
      simp only [sub_apply] at h1 ⊢; rw [h1, Pi.sub_apply, h2, h3]
    have hnorm_sq : ‖(saoToL2 w - saoStepApproxOp w M n) u‖ ^ 2 =
        ∫ x, (saoEval w u x - stepFn x) ^ 2 ∂saoHalfLineMeasure := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hae_diff.mono fun _ hy ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, hy, sq])
    rw [hnorm_sq]
    have hint_diff : Integrable (fun x ↦ (saoEval w u x - stepFn x) ^ 2) saoHalfLineMeasure :=
      ((Lp.memLp ((saoToL2 w - saoStepApproxOp w M n) u)).ae_eq hae_diff).integrable_sq
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) M ∪ Ioi (M : ℝ) := Set.ext fun x ↦ by
      simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun hx ↦ (le_or_gt x M).imp (fun h ↦ ⟨hx, h⟩) id,
        fun h ↦ h.elim And.left (lt_trans hM_pos)⟩
    have hdisj : Disjoint (Ioc (0 : ℝ) M) (Ioi (M : ℝ)) :=
      Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioc _ _) (h2 : _ ∈ Ioi _) ↦ not_lt.mpr h1.2 h2
    have hsplit : ∫ x, (saoEval w u x - stepFn x) ^ 2 ∂saoHalfLineMeasure =
        (∫ x in Ioc (0 : ℝ) M, (saoEval w u x - stepFn x) ^ 2) +
          ∫ x in Ioi (M : ℝ), (saoEval w u x - stepFn x) ^ 2 := by
      change ∫ x in Ioi (0 : ℝ), (saoEval w u x - stepFn x) ^ 2 = _
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi
        (hint_diff.mono_measure (Measure.restrict_mono (hunion ▸ subset_union_left) le_rfl))
        (hint_diff.mono_measure (Measure.restrict_mono (hunion ▸ subset_union_right) le_rfl))]
    rw [hsplit]
    have htail : ∫ x in Ioi (M : ℝ), (saoEval w u x - stepFn x) ^ 2 ≤ (1 / (M : ℝ)) * ‖u‖ ^ 2 := by
      have h0 : ∀ x ∈ Ioi (M : ℝ), stepFn x = 0 := fun x hx ↦ Finset.sum_eq_zero fun k hk ↦ by
        have hk' : (k + 1 : ℝ) ≤ n := by exact_mod_cast Finset.mem_range.mp hk
        have hle : t (k + 1) ≤ M := by
          dsimp only [t]; push_cast; exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        rw [Set.indicator_of_notMem (fun (hm : x ∈ Ioc (t k) (t (k + 1))) ↦
          not_lt.mpr (hm.2.trans hle) hx), mul_zero]
      have hae_tail : (fun x ↦ (saoEval w u x - stepFn x) ^ 2) =ᵐ[volume.restrict (Ioi (M : ℝ))]
          fun x ↦ (saoToL2 w u x) ^ 2 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hM_pos.le)
            (saoToL2_ae_eq_saoEval w u), ae_restrict_mem measurableSet_Ioi] with x hx1 hx2
        rw [h0 x hx2, sub_zero, hx1]
      rw [integral_congr_ae hae_tail]; exact setIntegral_Ioi_saoToL2_sq_le w u hM
    have hbody : ∫ x in Ioc (0 : ℝ) M, (saoEval w u x - stepFn x) ^ 2 ≤
        ((M : ℝ) ^ 2 / n) * ‖u‖ ^ 2 := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hpt : ∀ x ∈ Ioc (0 : ℝ) M, (saoEval w u x - stepFn x) ^ 2 ≤ ((M : ℝ) / n) * ‖u‖ ^ 2 := by
        intro x (hx : x ∈ Ioc (0 : ℝ) M)
        let y : ℝ := x * n / M
        have hy0 : 0 < y := div_pos (mul_pos hx.1 hn_pos) hM_pos
        have hyn : y ≤ n := by dsimp only [y]; rw [div_le_iff₀ hM_pos]; nlinarith [hx.2]
        let k : ℕ := ⌈y⌉₊ - 1
        have hceil_pos : 1 ≤ ⌈y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hy0).ne'
        have hk_lt : k < n := by have := Nat.ceil_le.mpr hyn; omega
        have hxk : x ∈ Ioc (t k) (t (k + 1)) := by
          have hk1 : k + 1 = ⌈y⌉₊ := Nat.sub_add_cancel hceil_pos
          refine ⟨?_, ?_⟩
          · dsimp only [t]; rw [div_lt_iff₀ hn_pos]
            have h1 := Nat.ceil_lt_add_one hy0.le
            have hk_cast : (k : ℝ) = (⌈y⌉₊ : ℝ) - 1 := by
              dsimp only [k]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
            linarith [(lt_div_iff₀ hM_pos).mp (by linarith : (k : ℝ) < y)]
          · dsimp only [t]; rw [hk1, le_div_iff₀ hn_pos]
            linarith [(div_le_iff₀ hM_pos).mp (Nat.le_ceil y)]
        have hstep_val : stepFn x = saoEval w u (t k) := by
          dsimp only [stepFn]; rw [Finset.sum_eq_single k]
          · rw [Set.indicator_of_mem hxk, mul_one]
          · intro j _ hjk; refine mul_eq_zero_of_right _ (Set.indicator_of_notMem (fun hj ↦ ?_) _)
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · have : t (j + 1) ≤ t k := by dsimp only [t]; gcongr; exact_mod_cast hlt
              linarith [hxk.1, hj.2]
            · have : t (k + 1) ≤ t j := by dsimp only [t]; gcongr; exact_mod_cast hgt
              linarith [hxk.2, hj.1]
          · intro hnot; exact (hnot (Finset.mem_range.mpr hk_lt)).elim
        rw [hstep_val, ← sq_abs]
        have hholder := abs_saoEval_sub_le w u (show 0 ≤ t k by dsimp only [t]; positivity) hx.1.le
        have hlen : |x - t k| ≤ (M : ℝ) / n := by
          rw [abs_of_pos (sub_pos.mpr hxk.1)]
          linarith [hxk.2, show t (k + 1) - t k = (M : ℝ) / n by dsimp only [t]; push_cast; ring]
        calc |saoEval w u x - saoEval w u (t k)| ^ 2
            ≤ (Real.sqrt |x - t k| * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hholder 2
          _ = |x - t k| * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
          _ ≤ ((M : ℝ) / n) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hlen (sq_nonneg _)
      calc ∫ x in Ioc (0 : ℝ) M, (saoEval w u x - stepFn x) ^ 2
          ≤ ∫ _ in Ioc (0 : ℝ) M, (((M : ℝ) / n) * ‖u‖ ^ 2) :=
            setIntegral_mono_on (hint_diff.mono_measure
              (Measure.restrict_mono (fun _ (hx : _ ∈ Ioc _ _) ↦ hx.1) le_rfl))
              (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc hpt
        _ = ((M : ℝ) ^ 2 / n) * ‖u‖ ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hM_pos.le]; ring
    linarith
  have hs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg u)] at hs

/-- **Rellich compactness**: for every boundary parameter `w : WithTop ℝ`, the canonical inclusion
`saoToL2 w : SAOFormDomain w →L[ℝ] SAOHalfLineL2` is a compact operator. -/
theorem isCompactOperator_saoToL2 (w : WithTop ℝ) : IsCompactOperator (saoToL2 w) := by
  let seq : ℕ → SAOFormDomain w →L[ℝ] SAOHalfLineL2 := fun m ↦
    saoStepApproxOp w (m + 1) ((m + 1) ^ 3)
  have htend : Tendsto seq atTop (𝓝 (saoToL2 w)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε ^ 2)
    refine ⟨N, fun m hm ↦ ?_⟩; rw [dist_comm, dist_eq_norm]
    have hbd := norm_sub_saoStepApproxOp_le w (Nat.succ_pos m) (by positivity : 0 < (m + 1) ^ 3)
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show (1 / ((m + 1 : ℕ) : ℝ)) + ((m + 1 : ℕ) : ℝ) ^ 2 / (((m + 1) ^ 3 : ℕ) : ℝ) =
      2 / ((m + 1 : ℕ) : ℝ) by push_cast; field_simp [hne]; ring] at hbd
    have hlt : 2 / ((m + 1 : ℕ) : ℝ) < ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN
      have h2 : (N : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le hm
      nlinarith [sq_pos_of_pos hε]
    exact (hbd.trans_lt (Real.sqrt_lt_sqrt (by positivity) hlt)).trans_eq (Real.sqrt_sq hε.le)
  exact isCompactOperator_of_tendsto htend
    (Eventually.of_forall fun m ↦ isCompactOperator_saoStepApproxOp w (m + 1) ((m + 1) ^ 3))

end ProbabilityTheory
