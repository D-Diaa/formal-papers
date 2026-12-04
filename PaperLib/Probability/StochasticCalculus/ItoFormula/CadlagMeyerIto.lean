module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.CadlagIto
public import PaperLib.Probability.StochasticCalculus.ItoFormula.CadlagOccupation

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Process.Progressive

/-!
# Discounted `C¹` Piecewise-`C²` Meyer–Itô Formula and Affine Left Extension

Discounted `C¹` piecewise-`C²` Meyer–Itô formula for càdlàg semimartingales `R = X - D` (`X`
continuous Brownian semimartingale, `D` monotone càdlàg adapted process, `r` strongly progressive
discount rate) over a raw filtration `ℱ`, affine left extension `affineExtendLeft` across a left
boundary `a₀`, and a canonical Wiener-space witness with a non-`C²` kink, building on
`PaperLib.Probability.StochasticCalculus.ItoFormula.CadlagIto` and
`PaperLib.Probability.StochasticCalculus.ItoFormula.CadlagOccupation`.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal`
  `.discounted_ito_formula_piecewise_contDiff_sub_monotoneCadlag`,
  `TauCeti.Probability.IsFilteredPreBrownianReal`
  `.discounted_ito_formula_piecewise_contDiff_sub_monotoneCadlag_Iic`
* `ProbabilityTheory.affineExtendLeft`, `ProbabilityTheory.affineExtendLeft_def`,
  `ProbabilityTheory.affineExtendLeft_apply`, `ProbabilityTheory.affineExtendLeft_of_ge`,
  `ProbabilityTheory.affineExtendLeft_of_lt`, `ProbabilityTheory.contDiff_one_affineExtendLeft`,
  `ProbabilityTheory.contDiffAt_two_affineExtendLeft_of_lt`,
  `ProbabilityTheory.contDiffAt_two_affineExtendLeft_of_gt`,
  `ProbabilityTheory.deriv_affineExtendLeft_of_ge`,
  `ProbabilityTheory.deriv_affineExtendLeft_of_gt`,
  `ProbabilityTheory.deriv_affineExtendLeft_of_lt`,
  `ProbabilityTheory.deriv_deriv_affineExtendLeft_of_lt`,
  `ProbabilityTheory.deriv_deriv_affineExtendLeft_of_gt`
* `ProbabilityTheory.exists_discounted_ito_piecewise_sub_monotoneCadlag_witness`

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

private abbrev ll (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := Function.leftLim f s
private abbrev stM (d : ℝ≥0 → ℝ) (hm : Monotone d) (hc : IsCadlag d) : Measure ℝ≥0 :=
  (stieltjesOfCadlagMono d hm hc).measure

private lemma nnvIic (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
private lemma intOnIic {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Set.Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvIic]
private lemma stM_Ioc_ne_top {d : ℝ≥0 → ℝ} (hm : Monotone d) (hc : IsCadlag d) (t : ℝ≥0) :
    stM d hm hc (Set.Ioc 0 t) ≠ ∞ := by
  rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top
private lemma msContLoc {d : ℝ≥0 → ℝ} (hd : IsCadlag d) :
    MeasurableSet {s : ℝ≥0 | d s = ll d s} :=
  measurableSet_eq_fun (measurable_of_isRightContinuous hd.isRightContinuous)
    (measurable_leftLim_of_isCadlag hd)
private lemma llLe {d : ℝ≥0 → ℝ} (hd : Monotone d) {s : ℝ≥0} (hs : 0 < s) : ll d s ≤ d s :=
  let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩; hd.leftLim_le le_rfl

/-! ### Section 2: Piecewise-`C²` Lipschitz Gradient & Polynomial Mollification -/

section PiecewiseSmoothMollifier

private lemma lipDeriv_on_Icc_of_finite_kinks {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) (K : Finset ℝ)
    (hf2 : ∀ x ∉ (K : Set ℝ), ContDiffAt ℝ 2 f x) {M B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Icc (-M) M, x ∉ (K : Set ℝ) → |deriv (deriv f) x| ≤ B) :
    ∀ x ∈ Icc (-M) M, ∀ y ∈ Icc (-M) M, |deriv f y - deriv f x| ≤ B * |y - x| := by
  have hdf := hf1.continuous_deriv le_rfl
  have haux : ∀ n : ℕ, ∀ x y : ℝ, x ∈ Icc (-M) M → y ∈ Icc (-M) M → x ≤ y →
      (K.filter (fun c ↦ x < c ∧ c < y)).card ≤ n → |deriv f y - deriv f x| ≤ B * (y - x) := by
    intro n; induction n with
    | zero =>
      intro x y hx hy hxy hcard
      rcases hxy.eq_or_lt with rfl | hlt; · simp
      have hnone : ∀ z ∈ Ioo x y, z ∉ (K : Set ℝ) := fun z hz hzK ↦ by
        have hmem : z ∈ K.filter (fun c ↦ x < c ∧ c < y) := Finset.mem_filter.mpr ⟨hzK, hz⟩
        have h0 := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
        simp [h0] at hmem
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hlt
        hdf.continuousOn fun z hz ↦
          ((hf2 z (hnone z hz)).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
            |>.hasDerivAt
      have hcM : c ∈ Icc (-M) M := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
      have hslope' : deriv f y - deriv f x = deriv (deriv f) c * (y - x) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [hslope', abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hB c hcM (hnone c hc)) (sub_nonneg.mpr hlt.le)
    | succ n ih =>
      intro x y hx hy hxy hcard
      let S := K.filter (fun c ↦ x < c ∧ c < y)
      rcases S.eq_empty_or_nonempty with hem | hne
      · exact ih x y hx hy hxy
          (by rw [show K.filter (fun c ↦ x < c ∧ c < y) = S from rfl, hem]; simp)
      · obtain ⟨c, hcS⟩ := hne
        have hc := (Finset.mem_filter.mp hcS).2
        have hcM : c ∈ Icc (-M) M := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
        have hsub1 : (K.filter (fun z ↦ x < z ∧ z < c)).card ≤ n := Nat.lt_succ_iff.mp
          ((Finset.card_lt_card ((Finset.ssubset_def (s := K.filter fun z ↦ x < z ∧ z < c)
            (t := S)).mpr ⟨fun z hz ↦ by
              have hz' := Finset.mem_filter.mp hz
              exact Finset.mem_filter.mpr ⟨hz'.1, hz'.2.1, hz'.2.2.trans hc.2⟩,
            fun hsub ↦ (Finset.mem_filter.mp (hsub hcS)).2.2.false⟩)).trans_le hcard)
        have hsub2 : (K.filter (fun z ↦ c < z ∧ z < y)).card ≤ n := Nat.lt_succ_iff.mp
          ((Finset.card_lt_card ((Finset.ssubset_def (s := K.filter fun z ↦ c < z ∧ z < y)
            (t := S)).mpr ⟨fun z hz ↦ by
              have hz' := Finset.mem_filter.mp hz
              exact Finset.mem_filter.mpr ⟨hz'.1, hc.1.trans hz'.2.1, hz'.2.2⟩,
            fun hsub ↦ (Finset.mem_filter.mp (hsub hcS)).2.1.false⟩)).trans_le hcard)
        have h1 := ih x c hx hcM hc.1.le hsub1; have h2 := ih c y hcM hy hc.2.le hsub2
        exact (by rw [sub_add_sub_cancel] : |deriv f y - deriv f x| =
          |(deriv f y - deriv f c) + (deriv f c - deriv f x)|) ▸
          (abs_add_le _ _).trans ((add_le_add h2 h1).trans_eq (by ring))
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; exact haux _ x y hx hy hxy le_rfl
  · rw [abs_sub_comm (deriv f y), abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact haux _ y x hy hx hyx le_rfl

private def polyMoll (u : ℝ) : ℝ := (15 / 16 : ℝ) * (max 0 (1 - u ^ 2)) ^ 2
private def polyMoll1 (u : ℝ) : ℝ := (15 / 16 : ℝ) * (2 * max 0 (1 - u ^ 2) * (-2 * u))

private lemma polyMoll_nonneg (u : ℝ) : 0 ≤ polyMoll u := by dsimp [polyMoll]; positivity
private lemma polyMoll_at_one : polyMoll 1 = 0 := by norm_num [polyMoll]
private lemma polyMoll_at_neg_one : polyMoll (-1) = 0 := by norm_num [polyMoll]
private lemma polyMoll1_at_one : polyMoll1 1 = 0 := by norm_num [polyMoll1]
private lemma polyMoll1_at_neg_one : polyMoll1 (-1) = 0 := by norm_num [polyMoll1]
private lemma polyMoll_symm (u : ℝ) : polyMoll (-u) = polyMoll u := by simp [polyMoll]
private lemma continuous_polyMoll : Continuous polyMoll := by unfold polyMoll; fun_prop
private lemma continuous_polyMoll1 : Continuous polyMoll1 := by unfold polyMoll1; fun_prop

private lemma polyMoll_hasDerivAt_base (u : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (15 / 16 : ℝ) * (1 - y ^ 2) ^ 2)
      ((15 / 16 : ℝ) * (2 * (1 - u ^ 2) * (-2 * u))) u := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * u) u :=
    ((hasDerivAt_pow 2 u).const_sub (1 : ℝ)).congr_deriv (by ring)
  simpa [mul_assoc] using ((h1.pow 2).const_mul (15 / 16 : ℝ))

private lemma hasDerivAt_polyMoll_at_one : HasDerivAt polyMoll (polyMoll1 1) 1 := by
  rw [polyMoll1_at_one, hasDerivAt_iff_tendsto]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ Filter.eventually_of_mem (Metric.ball_mem_nhds 1
    (lt_min zero_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 4)))) fun y hy ↦ ?_
  rw [Metric.mem_ball, Real.dist_eq] at hy
  rw [Real.dist_eq, polyMoll_at_one, sub_zero, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _))]
  rcases eq_or_ne y 1 with rfl | hne; · simpa using hε
  by_cases h1 : |y| ≤ 1
  · have hfac : polyMoll y = (15 / 16 : ℝ) * (1 - y) ^ 2 * (1 + y) ^ 2 := by
      dsimp only [polyMoll]
      rw [max_eq_right (by obtain ⟨hy1, hy2⟩ := abs_le.mp h1; nlinarith)]; ring
    have hy2 : |1 + y| ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le 1 y).trans
        (show |1| + |y| ≤ 2 by rw [abs_one]; linarith)) 2).trans_eq (by norm_num)
    have hp : |polyMoll y| = (15 / 16 : ℝ) * |y - 1| ^ 2 * |1 + y| ^ 2 := by
      rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_pow, abs_sub_comm 1 y]
    have hp2 : |y - 1| ^ 2 * (|y - 1|)⁻¹ = |y - 1| := by
      rw [sq, mul_assoc, mul_inv_cancel₀ (abs_pos.mpr (sub_ne_zero.mpr hne)).ne', mul_one]
    have hlt : |y - 1| < ε / 4 := hy.trans_le (min_le_right _ _)
    calc |y - 1|⁻¹ * |polyMoll y|
        = (15 / 16 : ℝ) * |1 + y| ^ 2 * (|y - 1| ^ 2 * |y - 1|⁻¹) := by rw [hp]; ring
      _ ≤ (15 / 16 : ℝ) * 4 * |y - 1| := by rw [hp2]; gcongr
      _ < ε := by nlinarith
  · have hp0 : polyMoll y = 0 := by
      dsimp only [polyMoll]; have hgt : 1 < |y| := lt_of_not_ge h1
      rcases lt_abs.mp hgt with h | h <;> rw [max_eq_left (by nlinarith), sq, mul_zero, mul_zero]
    rw [hp0, abs_zero, mul_zero]; exact hε

private lemma hasDerivAt_polyMoll (u : ℝ) : HasDerivAt polyMoll (polyMoll1 u) u := by
  have heq0 (y : ℝ) (hy : 1 < |y|) : polyMoll y = 0 ∧ polyMoll1 y = 0 := by
    have hneg : 1 - y ^ 2 ≤ 0 := by rcases lt_abs.mp hy with h | h <;> nlinarith
    simp [polyMoll, polyMoll1, max_eq_left hneg]
  rcases lt_trichotomy u (-1) with hlt1 | rfl | hgt1
  · rw [(heq0 u (by rw [abs_of_neg (by linarith)]; linarith)).2]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hlt1)
      fun y (hy : y < -1) ↦ (heq0 y (by rw [abs_of_neg (by linarith)]; linarith)).1)
  · have heq : (fun y ↦ polyMoll (-y)) = polyMoll := funext polyMoll_symm
    have h1 : HasDerivAt polyMoll (polyMoll1 1) (-(-1 : ℝ)) := by
      simpa using hasDerivAt_polyMoll_at_one
    have hc : HasDerivAt polyMoll (polyMoll1 1 * -1) (-1 : ℝ) := by
      simpa only [Function.comp_def, heq] using h1.comp (-1 : ℝ) (hasDerivAt_neg (-1 : ℝ))
    simpa [polyMoll1_at_one, polyMoll1_at_neg_one] using hc
  rcases lt_trichotomy u 1 with hlt2 | rfl | hgt2
  · have hev : polyMoll =ᶠ[𝓝 u] fun y ↦ (15 / 16 : ℝ) * (1 - y ^ 2) ^ 2 :=
      Eventually.mono (Ioo_mem_nhds hgt1 hlt2) fun y hy ↦ by
        dsimp only [polyMoll]; rw [max_eq_right (by nlinarith [hy.1, hy.2])]
    rw [show polyMoll1 u = (15 / 16 : ℝ) * (2 * (1 - u ^ 2) * (-2 * u)) by
      dsimp only [polyMoll1]; rw [max_eq_right (by nlinarith [hgt1, hlt2])]]
    exact (polyMoll_hasDerivAt_base u).congr_of_eventuallyEq hev
  · exact hasDerivAt_polyMoll_at_one
  · rw [(heq0 u (by rw [abs_of_pos (by linarith)]; linarith)).2]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hgt2)
      fun y (hy : 1 < y) ↦ (heq0 y (by rw [abs_of_pos (by linarith)]; linarith)).1)

private lemma integral_polyMoll : ∫ u in (-1 : ℝ)..1, polyMoll u = 1 := by
  let F (u : ℝ) : ℝ := (15 / 16 : ℝ) * (u - (2 / 3 : ℝ) * u ^ 3 + (1 / 5 : ℝ) * u ^ 5)
  have hF (u : ℝ) (hu : u ∈ uIcc (-1 : ℝ) 1) : HasDerivAt F (polyMoll u) u := by
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hnn : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have h1 := ((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ))).add
      ((hasDerivAt_pow 5 u).const_mul (1 / 5 : ℝ))
    refine (h1.const_mul (15 / 16 : ℝ)).congr_deriv ?_
    dsimp only [polyMoll]; rw [max_eq_right hnn]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (continuous_polyMoll.intervalIntegrable _ _)]
  norm_num [F]

private def mollify (f : ℝ → ℝ) (ε x : ℝ) : ℝ := ∫ u in (-1 : ℝ)..1, polyMoll u * f (x - ε * u)

private lemma mollify_bounded {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {M Cf : ℝ} (hf_bd : ∀ y ∈ Icc (-(M + 1)) (M + 1), |f y| ≤ Cf) {x : ℝ} (hx : x ∈ Icc (-M) M) :
    |mollify f ε x| ≤ max Cf 0 := by
  have hint : IntervalIntegrable (fun u ↦ polyMoll u * f (x - ε * u)) volume (-1) 1 :=
    (continuous_polyMoll.mul (hf.comp (continuous_const.sub (continuous_const.mul
      continuous_id)))).intervalIntegrable _ _
  rw [mollify]
  refine (intervalIntegral.abs_integral_le_integral_abs (a := -1) (b := 1) (by norm_num)).trans ?_
  have hmono := intervalIntegral.integral_mono_on (a := -1) (b := 1) (by norm_num)
    hint.abs ((continuous_polyMoll.intervalIntegrable (-1) 1).const_mul (max Cf 0))
    fun u hu ↦ by
      have hy : x - ε * u ∈ Icc (-(M + 1)) (M + 1) := by
        constructor <;> nlinarith [hx.1, hx.2, hu.1, hu.2]
      rw [abs_mul, abs_of_nonneg (polyMoll_nonneg u), mul_comm (max Cf 0)]
      exact mul_le_mul_of_nonneg_left ((hf_bd _ hy).trans (le_max_left _ _)) (polyMoll_nonneg u)
  rwa [intervalIntegral.integral_const_mul, integral_polyMoll, mul_one] at hmono

private lemma tendsto_mollify_zero {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ mollify f (1 / ((n : ℝ) + 1)) x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (η / 2)
    (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hεδ : ε < δ := (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1)
    (by exact_mod_cast Nat.add_le_add_right hn 1) : ε ≤ 1 / ((N : ℝ) + 1)).trans_lt hN
  have h_cont : Continuous fun u ↦ polyMoll u * f (x - ε * u) :=
    continuous_polyMoll.mul (hf.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  rw [Real.dist_eq, mollify, (by rw [intervalIntegral.integral_mul_const, integral_polyMoll,
      one_mul] : f x = ∫ u in (-1 : ℝ)..1, polyMoll u * f x),
    ← intervalIntegral.integral_sub (h_cont.intervalIntegrable _ _)
      ((continuous_polyMoll.intervalIntegrable _ _).mul_const (f x))]
  refine (intervalIntegral.abs_integral_le_integral_abs (a := -1) (b := 1)
    (by norm_num)).trans_lt ?_
  have hmono := intervalIntegral.integral_mono_on (a := -1) (b := 1) (by norm_num)
    ((show Continuous fun u ↦ |polyMoll u * f (x - ε * u) - polyMoll u * f x| from
      (h_cont.sub (continuous_polyMoll.mul_const (f x))).abs).intervalIntegrable
        (μ := volume) (-1) 1)
    ((continuous_polyMoll.intervalIntegrable (-1) 1).const_mul (η / 2)) fun u hu ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg (polyMoll_nonneg u), mul_comm (η / 2)]
      refine mul_le_mul_of_nonneg_left (le_of_lt (hcont ?_)) (polyMoll_nonneg u)
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < ε)]
      exact (mul_le_of_le_one_right (by positivity) (abs_le.mpr hu)).trans_lt hεδ
  rw [intervalIntegral.integral_const_mul, integral_polyMoll, mul_one] at hmono; linarith

private lemma exists_conv_bound {κ h : ℝ → ℝ} (hκ : Continuous κ) (hh : Continuous h) (ε x : ℝ) :
    ∃ C : ℝ, ∀ y ∈ Metric.ball x 1, ∀ u ∈ uIoc (-1 : ℝ) 1, ‖κ u * h (y - ε * u)‖ ≤ C := by
  let M₀ : ℝ := |x| + 1 + |ε|
  obtain ⟨Ch, hCh⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-M₀) M₀) hh.continuousOn
  obtain ⟨Cκ, hCκ⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1) hκ.continuousOn
  refine ⟨max Cκ 0 * max Ch 0, fun y hy u hu ↦ ?_⟩
  rw [Set.uIoc_of_le (by norm_num)] at hu
  have h1 : |y - x| < 1 := by simpa [Real.dist_eq] using hy
  have h2 : |ε * u| ≤ |ε| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨hu.1.le, hu.2⟩)
  have hyM : y - ε * u ∈ Icc (-M₀) M₀ :=
    abs_le.mp ((abs_sub _ _).trans (by linarith [abs_sub_abs_le_abs_sub y x]))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((show |κ u| ≤ Cκ by
      simpa [Real.norm_eq_abs] using hCκ u ⟨hu.1.le, hu.2⟩).trans (le_max_left _ _))
    ((show |h (y - ε * u)| ≤ Ch by
      simpa [Real.norm_eq_abs] using hCh _ hyM).trans (le_max_left _ _))
    (abs_nonneg _) (le_max_right _ _)

private lemma hasDerivAt_conv {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : ContDiff ℝ 1 g)
    (ε x : ℝ) :
    HasDerivAt (fun y ↦ ∫ u in (-1 : ℝ)..1, κ u * g (y - ε * u))
      (∫ u in (-1 : ℝ)..1, κ u * deriv g (x - ε * u)) x := by
  have hdg := hg.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := exists_conv_bound hκ hdg ε x
  have hcont (h : ℝ → ℝ) (hh : Continuous h) (y : ℝ) : Continuous fun u ↦ κ u * h (y - ε * u) :=
    hκ.mul (hh.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a := -1) (b := 1)
    (bound := fun _ ↦ C) (Metric.ball_mem_nhds x zero_lt_one)
    (.of_forall fun y ↦ (hcont g hg.continuous y).aestronglyMeasurable)
    ((hcont g hg.continuous x).intervalIntegrable _ _) (hcont (deriv g) hdg x).aestronglyMeasurable
    (.of_forall fun u hu y hy ↦ hC y hy u hu)
    (intervalIntegrable_const (μ := volume)) (.of_forall fun u _ y _ ↦ by
      have hd : HasDerivAt (fun z ↦ z - ε * u) 1 y := by
        simpa using (hasDerivAt_id' y).sub_const (ε * u)
      simpa using (((hg.differentiable one_ne_zero (y - ε * u)).hasDerivAt.comp y
        hd).const_mul (κ u)))).2

private lemma continuous_conv {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g) (ε : ℝ) :
    Continuous fun x ↦ ∫ u in (-1 : ℝ)..1, κ u * g (x - ε * u) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨C, hC⟩ := exists_conv_bound hκ hg ε x
  exact intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C)
    (.of_forall fun y ↦ (hκ.mul (hg.comp (continuous_const.sub
      (continuous_const.mul continuous_id)))).aestronglyMeasurable)
    (by filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy; exact .of_forall (hC y hy))
    (intervalIntegrable_const (μ := volume)) (.of_forall fun u _ ↦ continuousAt_const.mul
      (hg.continuousAt.comp (continuousAt_id.sub continuousAt_const)))

private lemma hasDerivAt_mollify {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) (ε x : ℝ) :
    HasDerivAt (mollify f ε) (mollify (deriv f) ε x) x :=
  hasDerivAt_conv continuous_polyMoll hf1 ε x

private lemma deriv_mollify {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) (ε x : ℝ) :
    deriv (mollify f ε) x = mollify (deriv f) ε x := (hasDerivAt_mollify hf1 ε x).deriv

private lemma mollify_deriv_eq_ibp {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) :
    mollify (deriv f) ε x = ε⁻¹ * ∫ u in (-1 : ℝ)..1, polyMoll1 u * f (x - ε * u) := by
  let v (u : ℝ) : ℝ := -(ε⁻¹ * f (x - ε * u))
  have hv (u : ℝ) (_ : u ∈ uIcc (-1 : ℝ) 1) : HasDerivAt v (deriv f (x - ε * u)) u := by
    have hd1 : HasDerivAt (fun z ↦ x - ε * z) (-ε) u :=
      (((hasDerivAt_id' u).const_mul ε).const_sub x).congr_deriv (by ring)
    refine ((((hf1.differentiable one_ne_zero _).hasDerivAt.comp u hd1).const_mul
      ε⁻¹).neg).congr_deriv ?_; field_simp [hε.ne']
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun u _ ↦ hasDerivAt_polyMoll u) hv (continuous_polyMoll1.intervalIntegrable _ _)
    (((hf1.continuous_deriv le_rfl).comp (continuous_const.sub (continuous_const.mul
      continuous_id))).intervalIntegrable _ _)
  rw [polyMoll_at_one, polyMoll_at_neg_one, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  rw [mollify, hibp]
  have heq : ∫ u in (-1 : ℝ)..1, polyMoll1 u * v u =
      -(ε⁻¹ * ∫ u in (-1 : ℝ)..1, polyMoll1 u * f (x - ε * u)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [v]; ring
  rw [heq, neg_neg]

private lemma hasDerivAt_deriv_mollify {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) :
    HasDerivAt (deriv (mollify f ε))
      (ε⁻¹ * ∫ u in (-1 : ℝ)..1, polyMoll1 u * deriv f (x - ε * u)) x := by
  rw [show deriv (mollify f ε) = fun y ↦ ε⁻¹ * ∫ u in (-1 : ℝ)..1, polyMoll1 u * f (y - ε * u)
    from funext fun y ↦ (deriv_mollify hf1 ε y).trans (mollify_deriv_eq_ibp hf1 hε y)]
  exact ((hasDerivAt_conv continuous_polyMoll1 hf1 ε x).const_mul ε⁻¹).congr_deriv rfl

private lemma contDiff_two_mollify {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (mollify f ε) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_mollify hf1 ε x).differentiableAt, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv, contDiff_zero]
  refine ⟨fun x ↦ (hasDerivAt_deriv_mollify hf1 hε x).differentiableAt, by simp, ?_⟩
  rw [show deriv (deriv (mollify f ε)) =
      fun x ↦ ε⁻¹ * ∫ u in (-1 : ℝ)..1, polyMoll1 u * deriv f (x - ε * u) from
    funext fun x ↦ (hasDerivAt_deriv_mollify hf1 hε x).deriv]
  exact continuous_const.mul (continuous_conv continuous_polyMoll1 (hf1.continuous_deriv le_rfl) ε)

private lemma abs_deriv_deriv_mollify_le {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) (K : Finset ℝ)
    (hf2 : ∀ x ∉ (K : Set ℝ), ContDiffAt ℝ 2 f x) {M B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Icc (-(M + 1)) (M + 1), x ∉ (K : Set ℝ) → |deriv (deriv f) x| ≤ B)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx : x ∈ Icc (-M) M) :
    |deriv (deriv (mollify f ε)) x| ≤ B * ∫ u in (-1 : ℝ)..1, |polyMoll1 u| := by
  have hdf := hf1.continuous_deriv le_rfl
  have hlip := lipDeriv_on_Icc_of_finite_kinks hf1 K hf2 hB0 hB
  have h0 : ∫ u in (-1 : ℝ)..1, polyMoll1 u * deriv f x = 0 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_polyMoll u)
        (continuous_polyMoll1.intervalIntegrable _ _), polyMoll_at_one, polyMoll_at_neg_one,
      sub_self, zero_mul]
  have hint1 : IntervalIntegrable (fun u ↦ polyMoll1 u * deriv f (x - ε * u)) volume (-1) 1 :=
    (continuous_polyMoll1.mul (hdf.comp (continuous_const.sub (continuous_const.mul
      continuous_id)))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u ↦ polyMoll1 u * deriv f x) volume (-1) 1 :=
    (continuous_polyMoll1.intervalIntegrable _ _).mul_const _
  rw [(hasDerivAt_deriv_mollify hf1 hε0 x).deriv, ← sub_zero (∫ u in (-1 : ℝ)..1, _), ← h0,
    ← intervalIntegral.integral_sub hint1 hint2, abs_mul, abs_of_pos (inv_pos.mpr hε0)]
  have hx1 : x ∈ Icc (-(M + 1)) (M + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle : |∫ u in (-1 : ℝ)..1, (polyMoll1 u * deriv f (x - ε * u) -
      polyMoll1 u * deriv f x)| ≤ B * ε * ∫ u in (-1 : ℝ)..1, |polyMoll1 u| := by
    refine (intervalIntegral.abs_integral_le_integral_abs (a := -1) (b := 1)
      (by norm_num)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num) (hint1.sub hint2).abs
      ((continuous_polyMoll1.abs.intervalIntegrable _ _).const_mul (B * ε)) fun u hu ↦ by
      have hy : x - ε * u ∈ Icc (-(M + 1)) (M + 1) := by
        constructor <;> nlinarith [hx.1, hx.2, hu.1, hu.2]
      rw [← mul_sub, abs_mul]
      have hdiff : |deriv f (x - ε * u) - deriv f x| ≤ B * ε :=
        (hlip _ hx1 _ hy).trans (by
          rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hε0]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε0.le (abs_le.mpr hu)) hB0)
      exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans_eq (by ring)
  calc ε⁻¹ * |∫ u in (-1 : ℝ)..1, (polyMoll1 u * deriv f (x - ε * u) - polyMoll1 u * deriv f x)|
      ≤ ε⁻¹ * (B * ε * ∫ u in (-1 : ℝ)..1, |polyMoll1 u|) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε0.le)
    _ = B * ∫ u in (-1 : ℝ)..1, |polyMoll1 u| := by field_simp [hε0.ne']

private lemma tendsto_deriv_deriv_mollify_of_not_mem {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (K : Finset ℝ) (hf2 : ∀ x ∉ (K : Set ℝ), ContDiffAt ℝ 2 f x) {x : ℝ} (hx : x ∉ (K : Set ℝ)) :
    Tendsto (fun n : ℕ ↦ deriv (deriv (mollify f (1 / ((n : ℝ) + 1)))) x) atTop
      (𝓝 (deriv (deriv f) x)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp K.finite_toSet.isClosed.isOpen_compl x hx
  have hcont_at : ContinuousAt (deriv (deriv f)) x :=
    (((hf2 x hx).derivWithin (m := 1) le_rfl).derivWithin (m := 0) le_rfl).continuousAt
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ', hδ', hcont⟩ := Metric.continuousAt_iff.mp hcont_at (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ hδ')
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  let ε : ℝ := 1 / ((n : ℝ) + 1); have hε0 : 0 < ε := by positivity
  have hε_lt : ε < min δ δ' := (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1)
    (by exact_mod_cast Nat.add_le_add_right hn 1) : ε ≤ 1 / ((N : ℝ) + 1)).trans_lt hN
  have h_in (u : ℝ) (hu : u ∈ uIcc (-1 : ℝ) 1) : x - ε * u ∉ (K : Set ℝ) := by
    rw [Set.uIcc_of_le (by norm_num)] at hu; refine hball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hε0]
    exact (mul_le_of_le_one_right hε0.le (abs_le.mpr hu)).trans_lt
      (hε_lt.trans_le (min_le_left _ _))
  have hv (u : ℝ) (hu : u ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun z ↦ -(ε⁻¹ * deriv f (x - ε * z))) (deriv (deriv f) (x - ε * u)) u := by
    have hd_f' : DifferentiableAt ℝ (deriv f) (x - ε * u) :=
      ((hf2 _ (h_in u hu)).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
    have hd1 : HasDerivAt (fun z ↦ x - ε * z) (-ε) u :=
      (((hasDerivAt_id' u).const_mul ε).const_sub x).congr_deriv (by ring)
    refine (((hd_f'.hasDerivAt.comp u hd1).const_mul ε⁻¹).neg).congr_deriv ?_
    field_simp [hε0.ne']
  have hcont_f2 : ContinuousOn (fun u ↦ deriv (deriv f) (x - ε * u)) (Icc (-1) 1) := by
    intro u hu
    have h1 : ContinuousAt (deriv (deriv f)) (x - ε * u) :=
      (((hf2 _ (h_in u (by rwa [Set.uIcc_of_le (by norm_num)]))).derivWithin
        (m := 1) le_rfl).derivWithin (m := 0) le_rfl).continuousAt
    exact (h1.comp (f := fun z ↦ x - ε * z)
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun u _ ↦ hasDerivAt_polyMoll u) hv (continuous_polyMoll1.intervalIntegrable _ _)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hcont_f2.integrableOn_Icc)
  rw [polyMoll_at_one, polyMoll_at_neg_one, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have heq_deriv : deriv (deriv (mollify f ε)) x =
      ∫ u in (-1 : ℝ)..1, polyMoll u * deriv (deriv f) (x - ε * u) := by
    rw [(hasDerivAt_deriv_mollify hf1 hε0 x).deriv, hibp]
    have heq2 : ∫ u in (-1 : ℝ)..1, polyMoll1 u * -(ε⁻¹ * deriv f (x - ε * u)) =
        -(ε⁻¹ * ∫ u in (-1 : ℝ)..1, polyMoll1 u * deriv f (x - ε * u)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [heq2, neg_neg]
  have h_id : deriv (deriv f) x = ∫ u in (-1 : ℝ)..1, polyMoll u * deriv (deriv f) x := by
    rw [intervalIntegral.integral_mul_const, integral_polyMoll, one_mul]
  rw [Real.dist_eq, heq_deriv, h_id, ← intervalIntegral.integral_sub
    (f := fun u ↦ polyMoll u * deriv (deriv f) (x - ε * u))
    (g := fun u ↦ polyMoll u * deriv (deriv f) x)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      ((continuous_polyMoll.continuousOn.mul hcont_f2).integrableOn_Icc))
    ((continuous_polyMoll.intervalIntegrable _ _).mul_const _)]
  refine (intervalIntegral.abs_integral_le_integral_abs (a := -1) (b := 1)
    (by norm_num)).trans_lt ?_
  have hint_sub : IntervalIntegrable (fun u ↦
      |polyMoll u * deriv (deriv f) (x - ε * u) - polyMoll u * deriv (deriv f) x|) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (((continuous_polyMoll.continuousOn.mul hcont_f2).sub
        (continuous_polyMoll.continuousOn.mul continuousOn_const)).abs.integrableOn_Icc)
  have hmono := intervalIntegral.integral_mono_on (a := -1) (b := 1) (by norm_num) hint_sub
    ((continuous_polyMoll.intervalIntegrable (-1) 1).const_mul (η / 2)) fun u hu ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg (polyMoll_nonneg u), mul_comm (η / 2)]
      refine mul_le_mul_of_nonneg_left (le_of_lt (hcont ?_)) (polyMoll_nonneg u)
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hε0]
      exact (mul_le_of_le_one_right hε0.le (abs_le.mpr hu)).trans_lt
        (hε_lt.trans_le (min_le_right _ _))
  rw [intervalIntegral.integral_const_mul, integral_polyMoll, mul_one] at hmono; linarith

end PiecewiseSmoothMollifier

/-! ### Section 3: Discounted `C¹` Piecewise-`C²` Meyer–Itô Formula -/

section DiscountedPiecewiseIto

private lemma measurable_deriv_deriv_of_contDiffAt_compl {f : ℝ → ℝ} (K : Finset ℝ)
    (hf2 : ∀ x ∉ (K : Set ℝ), ContDiffAt ℝ 2 f x) : Measurable (deriv (deriv f)) := by
  have hcont : ContinuousOn (deriv (deriv f)) (K : Set ℝ)ᶜ := fun x hx ↦
    (((hf2 x hx).derivWithin (m := 1) le_rfl).derivWithin (m := 0)
      le_rfl).continuousAt.continuousWithinAt
  exact hcont.measurable_of_countable_compl (by simpa using K.finite_toSet.countable)

private lemma jump_abs_diff_eq {X D R : ℝ≥0 → ℝ} (hcX : Continuous X) (hD_mono : Monotone D)
    (hD_cad : IsCadlag D) {t s : ℝ≥0} (hs : s ∈ Set.Ioc 0 t) (hR : ∀ u ≤ t, R u = X u - D u) :
    |R s - ll R s| = D s - ll D s := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩
  have hll_R : ll R s = X s - ll D s := by
    refine leftLim_eq_of_tendsto (((hcX.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
      (hD_cad.tendsto_nhdsLT_leftLim s)).congr' ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs.1), self_mem_nhdsWithin] with u _ hus
    exact (hR u (hus.le.trans hs.2)).symm
  rw [hR s hs.2, hll_R, show X s - D s - (X s - ll D s) = -(D s - ll D s) by ring, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr (llLe hD_mono hs.1))]

private lemma ae_occ_zero_of_integral {K : Finset ℝ} {r_path σ_path : ℝ≥0 → ℝ} {T t : ℝ≥0}
    (ht : t ≤ T) (hRm : Measurable r_path)
    (hσ_iic : IntegrableOn (fun s ↦ (σ_path s) ^ 2) (Iic T) nnvolume)
    (hocc : ∫ s in Iic T, (if r_path s ∈ (K : Set ℝ) then (σ_path s) ^ 2 else 0) ∂nnvolume = 0) :
    ∀ᵐ s ∂(nnvolume.restrict (Iic t)), r_path s ∈ (K : Set ℝ) → (σ_path s) ^ 2 = 0 := by
  have hK_int : IntegrableOn (fun s ↦ if r_path s ∈ (K : Set ℝ) then (σ_path s) ^ 2 else 0)
      (Iic T) nnvolume := by
    rw [show (fun s ↦ if r_path s ∈ (K : Set ℝ) then (σ_path s) ^ 2 else 0) =
        (r_path ⁻¹' (K : Set ℝ)).indicator (fun s ↦ (σ_path s) ^ 2) from
      funext fun _ ↦ by simp [Set.indicator]]
    exact hσ_iic.indicator (hRm K.measurableSet)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ by
      split_ifs <;> positivity) hK_int).mp hocc
  exact Filter.Eventually.mono (ae_mono (Measure.restrict_mono (Set.Iic_subset_Iic.mpr ht) le_rfl)
    hae) fun s hs hK ↦ by simpa [hK] using hs

private lemma ae_fixed_time_piecewise_ito
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X D R r σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (K : Finset ℝ) (hf2 : ∀ x ∉ (K : Set ℝ), ContDiffAt ℝ 2 f x)
    (hf2_bdd : ∀ M : ℝ, ∃ B : ℝ, ∀ x ∈ Icc (-M) M, x ∉ (K : Set ℝ) → |deriv (deriv f) x| ≤ B)
    {T : ℝ≥0} (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hD_mono : ∀ ω, Monotone (fun t ↦ D t ω)) (hD_cad : ∀ ω, IsCadlag (fun t ↦ D t ω))
    (hR_sa : StronglyAdapted ℱ R) (hR_cad : ∀ ω, IsCadlag (fun t ↦ R t ω))
    (hr_prog : IsStronglyProgressive ℱ r)
    (hr_int : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ r s ω) (Iic S) nnvolume)
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ T, R t ω = X t ω - D t ω)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume)
    {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω ↦ disc r t ω * f (R t ω) - f (R 0 ω)) =ᵐ[P] fun ω ↦
      hW.localItoIntegral (fun s ω' ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω') t ω +
      ∫ s in Iic t, disc r s ω * (deriv f (R s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
      ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
        disc r s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure +
      ∑' s : Set.Ioc (0 : ℝ≥0) t, disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P; let hW' := hW.ambientNullAugmentation
  have hle := ℱ.le_ambientNullAugmentation P
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1); let fn (n : ℕ) := mollify f (ε n)
  have hfn_c2 (n : ℕ) : ContDiff ℝ 2 (fn n) := contDiff_two_mollify hf1 (by positivity)
  have hito (n : ℕ) := hW.discounted_ito_formula_contDiff_sub_monotoneCadlag hc (hfn_c2 n)
    (T := T) hX_cont hD_mono hD_cad hR_sa hR_cad hr_prog hr_int hσ hb hR hX
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hr_int
  let r_clean s ω := Nᶜ.indicator (r s) ω
  have hr_clean_prog : IsStronglyProgressive 𝒢 r_clean := fun S ↦ by
    let : MeasurableSpace Ω := 𝒢 S
    rw [show (fun p : Iic S × Ω ↦ r_clean p.1 p.2) =
        (Set.univ ×ˢ Nᶜ : Set (Iic S × Ω)).indicator (fun p : Iic S × Ω ↦ r p.1 p.2) by
      ext p; by_cases h : p.2 ∈ Nᶜ <;> simp [r_clean, h]]
    exact ((hr_prog S).mono (MeasurableSpace.prod_mono le_rfl (hle S))).indicator
      (MeasurableSet.univ.prod
        (ℱ.measurableSet_ambientNullAugmentation_of_null P S hN_meas hN_null).compl)
  have hr_clean_int (ω : Ω) (S : ℝ≥0) : IntegrableOn (fun s ↦ r_clean s ω) (Iic S) nnvolume := by
    by_cases hω : ω ∈ Nᶜ
    · simpa only [r_clean, indicator_of_mem hω] using (not_not.mp fun hc' ↦ hω (hN_sub hc')) S
    · simp only [r_clean, indicator_of_notMem hω]; exact integrableOn_zero
  have hdisc_clean_cont (ω : Ω) : Continuous (fun s ↦ disc r_clean s ω) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (continuousOn_disc (hr_clean_int ω (s + 1))).continuousAt
        (Filter.mem_of_superset (isOpen_Iio.mem_nhds (lt_add_of_pos_right s zero_lt_one))
          fun _ hu ↦ ⟨zero_le, hu.out.le⟩)
  obtain ⟨τ, hτ_loc, hτ_mono, -, hτ_bi⟩ := hσ.exists_isLocalizingSequence_brownianIntegrable
  let Q_rat := {q : ℚ // (q : ℝ) ∈ Icc 0 (T : ℝ)}
  let E (M : ℕ) : Set Ω := {ω | (T : WithTop ℝ≥0) < τ M ω} ∩
    {ω | |R T ω| ≤ (M : ℝ) + 1 ∧ ∀ q : Q_rat, |R ⟨q.1, q.2.1⟩ ω| ≤ (M : ℝ) + 1} ∩
    {ω | |disc r_clean T ω| ≤ (M : ℝ) + 1 ∧
      ∀ q : Q_rat, |disc r_clean ⟨q.1, q.2.1⟩ ω| ≤ (M : ℝ) + 1}
  have hE_meas (M : ℕ) : MeasurableSet (E M) := by
    have hmR (u : ℝ≥0) : Measurable (R u) := ((hR_sa u).mono (ℱ.le u)).measurable
    have hmD (u : ℝ≥0) : Measurable (disc r_clean u) :=
      (((isStronglyPredictable_disc hr_clean_prog).stronglyAdapted u).mono (𝒢.le u)).measurable
    rw [show E M = {ω | (T : WithTop ℝ≥0) < τ M ω} ∩
        ({ω | |R T ω| ≤ (M : ℝ) + 1} ∩ ⋂ q : Q_rat, {ω | |R ⟨q.1, q.2.1⟩ ω| ≤ (M : ℝ) + 1}) ∩
        ({ω | |disc r_clean T ω| ≤ (M : ℝ) + 1} ∩
          ⋂ q : Q_rat, {ω | |disc r_clean ⟨q.1, q.2.1⟩ ω| ≤ (M : ℝ) + 1}) from
      Set.ext fun ω ↦ by simp only [E, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]]
    exact (ℱ.le T _ ((hτ_loc.isStoppingTime M).measurableSet_gt T)).inter
      ((measurableSet_le (continuous_abs.measurable.comp (hmR T)) measurable_const).inter
        (MeasurableSet.iInter fun q : Q_rat ↦
          measurableSet_le (continuous_abs.measurable.comp (hmR ⟨q.1, q.2.1⟩))
            measurable_const)) |>.inter
      ((measurableSet_le (continuous_abs.measurable.comp (hmD T)) measurable_const).inter
        (MeasurableSet.iInter fun q : Q_rat ↦
          measurableSet_le (continuous_abs.measurable.comp (hmD ⟨q.1, q.2.1⟩))
            measurable_const))
  have hE_mono : Monotone E := fun M₁ M₂ hM ω hω ↦ by
    have hm : (M₁ : ℝ) + 1 ≤ (M₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hM 1
    exact ⟨⟨hω.1.1.trans_le (hτ_mono hM ω), ⟨hω.1.2.1.trans hm, fun q ↦ (hω.1.2.2 q).trans hm⟩⟩,
      ⟨hω.2.1.trans hm, fun q ↦ (hω.2.2 q).trans hm⟩⟩
  have hE_prob : ∀ᵐ ω ∂P, ∃ M, ω ∈ E M := by
    filter_upwards [hτ_loc.tendsto_top] with ω htop
    obtain ⟨MR, _, hMR⟩ := exists_abs_le_on_Icc_of_isCadlag (hR_cad ω) T
    obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hdisc_clean_cont ω).continuousOn (s := Icc 0 T))
    obtain ⟨M₁, hM₁⟩ := exists_nat_ge (max MR Cd)
    obtain ⟨M₂, hM₂⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
    have hM_le : max MR Cd ≤ ((max M₁ M₂ : ℕ) : ℝ) + 1 :=
      hM₁.trans (le_add_of_le_of_nonneg (Nat.cast_le.mpr (le_max_left _ _)) zero_le_one)
    refine ⟨max M₁ M₂, ⟨lt_of_lt_of_le hM₂ (hτ_mono (le_max_right M₁ M₂) ω),
      ⟨(hMR T ⟨zero_le, le_rfl⟩).trans ((le_max_left MR Cd).trans hM_le), fun q ↦
        (hMR ⟨q.1, q.2.1⟩ ⟨zero_le, NNReal.coe_le_coe.mp q.2.2⟩).trans
          ((le_max_left MR Cd).trans hM_le)⟩⟩,
      ⟨(show |disc r_clean T ω| ≤ Cd by
          simpa [Real.norm_eq_abs] using hCd T ⟨zero_le, le_rfl⟩).trans
          ((le_max_right MR Cd).trans hM_le),
        fun q ↦ (show |disc r_clean ⟨q.1, q.2.1⟩ ω| ≤ Cd by
          simpa [Real.norm_eq_abs] using
            hCd ⟨q.1, q.2.1⟩ ⟨zero_le, NNReal.coe_le_coe.mp q.2.2⟩).trans
          ((le_max_right MR Cd).trans hM_le)⟩⟩
  have hE_ll {M : ℕ} {ω : Ω} (hω : ω ∈ E M) {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T) :
      |leftLimProcess R s ω| ≤ (M : ℝ) + 1 ∧ |disc r_clean s ω| ≤ (M : ℝ) + 1 := by
    have hq_seq (n : ℕ) : ∃ q : Q_rat, (s : ℝ) - 1 / ((n : ℝ) + 1) < (q.1 : ℝ) ∧
        (q.1 : ℝ) < (s : ℝ) := by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (NNReal.coe_pos.mpr hs.1)
        (sub_lt_self (s : ℝ) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))
      exact ⟨⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (NNReal.coe_le_coe.mpr hs.2)⟩,
        (le_max_right _ _).trans_lt hq1, hq2⟩
    choose q hq using hq_seq
    have hnhds : Tendsto (fun n ↦ (⟨(q n).1, (q n).2.1⟩ : ℝ≥0)) atTop (𝓝[<] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        tendsto_const_nhds (fun n ↦ (hq n).1.le) fun n ↦ (hq n).2.le),
        .of_forall fun n ↦ NNReal.coe_lt_coe.mp (hq n).2⟩
    rw [leftLimProcess_apply]
    exact ⟨le_of_tendsto (((hR_cad ω).tendsto_nhdsLT_leftLim s).comp hnhds).abs
        (.of_forall fun n ↦ hω.1.2.2 (q n)),
      le_of_tendsto ((hdisc_clean_cont ω).continuousAt.tendsto.comp
        (hnhds.mono_right nhdsWithin_le_nhds)).abs (.of_forall fun n ↦ hω.2.2 (q n))⟩
  have hdf := hf1.continuous_deriv le_rfl
  let H_n (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := disc r s ω * deriv (fn n) (leftLimProcess R s ω) * σ s ω
  let H_inf (s : ℝ≥0) (ω : Ω) : ℝ := disc r s ω * deriv f (leftLimProcess R s ω) * σ s ω
  have hHn_loc (n : ℕ) : LocallyBrownianIntegrable ℱ P (H_n n) :=
    locallyBrownianIntegrable_disc_mul_leftLim_comp ((hfn_c2 n).of_le (by norm_num))
      hr_prog hr_int hR_sa hR_cad hσ
  have hHinf_loc : LocallyBrownianIntegrable ℱ P H_inf :=
    locallyBrownianIntegrable_disc_mul_leftLim_comp hf1 hr_prog hr_int hR_sa hR_cad hσ
  let cond (M : ℕ) (s : ℝ≥0) (ω : Ω) : Prop :=
    |disc r_clean s ω| ≤ (M : ℝ) + 1 ∧ |predictableLeftSample R s ω| ≤ (M : ℝ) + 1
  let σ_M (M : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ M ω then σ s ω else 0
  let H_nM (M n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if cond M s ω then disc r_clean s ω * deriv (fn n) (predictableLeftSample R s ω) * σ_M M s ω
    else 0
  let H_infM (M : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if cond M s ω then disc r_clean s ω * deriv f (predictableLeftSample R s ω) * σ_M M s ω else 0
  have hcond_m (M : ℕ) : MeasurableSet[𝒢.predictable] {p : ℝ≥0 × Ω | cond M p.1 p.2} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
    exact (measurableSet_le (continuous_abs.measurable.comp
        (isStronglyPredictable_disc hr_clean_prog).measurable) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp
        ((isStronglyPredictable_predictableLeftSample hR_sa).mono
          (predictable_mono hle)).measurable) measurable_const)
  have hσ_M_bi (M : ℕ) : BrownianIntegrable 𝒢 P (σ_M M) := brownianIntegrable_mono hle (hτ_bi M)
  have hcut_bi (M : ℕ) {ψ : ℝ → ℝ} (hψ_c : Continuous ψ) {Cψ : ℝ} (hCψ0 : 0 ≤ Cψ)
      (hψ_bd : ∀ y, |y| ≤ (M : ℝ) + 1 → |ψ y| ≤ Cψ) :
      BrownianIntegrable 𝒢 P (fun s ω ↦ if cond M s ω then
        disc r_clean s ω * ψ (predictableLeftSample R s ω) * σ_M M s ω else 0) := by
    have hsm : IsStronglyPredictable 𝒢 (fun s ω ↦ if cond M s ω then
        disc r_clean s ω * ψ (predictableLeftSample R s ω) * σ_M M s ω else 0) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
      have hbase : StronglyMeasurable fun p : ℝ≥0 × Ω ↦ disc r_clean p.1 p.2 *
          ψ (predictableLeftSample R p.1 p.2) * σ_M M p.1 p.2 :=
        (StronglyMeasurable.mul (isStronglyPredictable_disc hr_clean_prog)
          (hψ_c.stronglyMeasurable.comp_measurable ((isStronglyPredictable_predictableLeftSample
            hR_sa).mono (predictable_mono hle)).measurable)).mul (hσ_M_bi M).isStronglyPredictable
      change StronglyMeasurable[𝒢.predictable] (Function.uncurry fun s ω ↦ if cond M s ω then
        disc r_clean s ω * ψ (predictableLeftSample R s ω) * σ_M M s ω else 0)
      rw [show Function.uncurry (fun s ω ↦ if cond M s ω then
          disc r_clean s ω * ψ (predictableLeftSample R s ω) * σ_M M s ω else 0) =
          {p : ℝ≥0 × Ω | cond M p.1 p.2}.indicator (fun p ↦ disc r_clean p.1 p.2 *
            ψ (predictableLeftSample R p.1 p.2) * σ_M M p.1 p.2) from
        funext fun ⟨s, ω⟩ ↦ by
          simp only [Function.uncurry_apply_pair, indicator_apply, Set.mem_ofPred_eq]]
      exact hbase.indicator (hcond_m M)
    refine ⟨hsm, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hm := (hσ_M_bi M).memLp S; rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hm
    refine (hm.const_mul (((M : ℝ) + 1) * Cψ)).mono
      ((hsm.mono 𝒢.predictable_le_prod).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (by positivity) hCψ0)]
    split_ifs with hcnd
    · rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hcnd.1 (hψ_bd _ hcnd.2)
        (abs_nonneg _) (by positivity)) (abs_nonneg _)
    · rw [abs_zero]; positivity
  have hCf_ex (M : ℕ) : ∃ Cf' ≥ 0, ∀ y ∈ Icc (-((M : ℝ) + 2)) ((M : ℝ) + 2), |deriv f y| ≤ Cf' := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-((M : ℝ) + 2)) ((M : ℝ) + 2)) hdf.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun y hy ↦ (show |deriv f y| ≤ C by
      simpa [Real.norm_eq_abs] using hC y hy).trans (le_max_left _ _)⟩
  have hd_fn_bd (M : ℕ) {Cf' : ℝ}
      (hCf : ∀ y ∈ Icc (-((M : ℝ) + 2)) ((M : ℝ) + 2), |deriv f y| ≤ Cf') (n : ℕ) {y : ℝ}
      (hy : |y| ≤ (M : ℝ) + 1) : |deriv (fn n) y| ≤ max Cf' 0 := by
    dsimp only [fn]; rw [deriv_mollify hf1 (ε n) y]
    exact mollify_bounded hdf (by positivity)
      (div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ n from by positivity]))
      (M := (M : ℝ) + 1) (fun z hz ↦ hCf z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (abs_le.mp hy)
  have hM_bi (M : ℕ) :
      (∀ n, BrownianIntegrable 𝒢 P (H_nM M n)) ∧ BrownianIntegrable 𝒢 P (H_infM M) := by
    obtain ⟨Cf', hCf0, hCf⟩ := hCf_ex M
    exact ⟨fun n ↦ hcut_bi M (((hfn_c2 n).of_le (by norm_num)).continuous_deriv le_rfl)
        (le_max_right _ _) fun y hy ↦ hd_fn_bd M hCf n hy,
      hcut_bi M hdf hCf0 fun y hy ↦
        hCf y ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩⟩
  have hTM (M : ℕ) : TendstoInMeasure P (fun n ω ↦ hW'.itoIntegral (H_nM M n) t ω) atTop
      (hW'.itoIntegral (H_infM M) t) := by
    obtain ⟨Cf', hCf0, hCf⟩ := hCf_ex M; let C_M : ℝ := ((M : ℝ) + 1) * Cf'
    obtain ⟨hHnM_bi, hHinfM_bi⟩ := hM_bi M
    have hdiff_mem (n : ℕ) : MemLp (fun ω ↦ hW'.itoIntegral (H_nM M n) t ω -
        hW'.itoIntegral (H_infM M) t ω) 2 P :=
      (hW'.memLp_itoIntegral hc (hHnM_bi n) t).sub (hW'.memLp_itoIntegral hc hHinfM_bi t)
    have hsq_lim : Tendsto (fun n ↦ ∫ ω, (hW'.itoIntegral (H_nM M n) t ω -
        hW'.itoIntegral (H_infM M) t ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have h_eq_int (n : ℕ) : ∫ ω, (hW'.itoIntegral (H_nM M n) t ω -
          hW'.itoIntegral (H_infM M) t ω) ^ 2 ∂P =
          ∫ p : ℝ≥0 × Ω, (H_nM M n p.1 p.2 - H_infM M p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
        rw [integral_congr_ae (((hW'.itoIntegral_sub_indist hc (hHnM_bi n) hHinfM_bi).ae_eq_eval
            t).mono fun ω hω ↦ by dsimp only [Pi.sub_apply] at hω; rw [← hω]),
          hW'.integral_sq_itoIntegral hc ((hHnM_bi n).sub hHinfM_bi) t]; rfl
      simp_rw [h_eq_int]; rw [← integral_zero (μ := (timeMeasure t).prod P) (ℝ≥0 × Ω) ℝ]
      refine tendsto_integral_of_dominated_convergence
        (fun p ↦ (2 * C_M) ^ 2 * (σ_M M p.1 p.2) ^ 2)
        (fun n ↦
          ((hHnM_bi n).sub hHinfM_bi).memLp_timeMeasure t |>.integrable_sq.aestronglyMeasurable)
        (((hσ_M_bi M).memLp_timeMeasure t).integrable_sq.const_mul _)
        (fun n ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (H_nM M n p.1 p.2 - H_infM M p.1 p.2)]
        have hbd1 : |H_nM M n p.1 p.2| ≤ C_M * |σ_M M p.1 p.2| := by
          dsimp only [H_nM, C_M]; split_ifs with hcnd
          · rw [abs_mul, abs_mul, ← max_eq_left hCf0]
            exact mul_le_mul_of_nonneg_right (mul_le_mul hcnd.1 (hd_fn_bd M hCf n hcnd.2)
              (abs_nonneg _) (by positivity)) (abs_nonneg _)
          · rw [abs_zero]; positivity
        have hbd2 : |H_infM M p.1 p.2| ≤ C_M * |σ_M M p.1 p.2| := by
          dsimp only [H_infM]; split_ifs with hcnd
          · rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right (mul_le_mul hcnd.1 (hCf _
              ⟨by linarith [(abs_le.mp hcnd.2).1], by linarith [(abs_le.mp hcnd.2).2]⟩)
              (abs_nonneg _) (by positivity)) (abs_nonneg _)
          · rw [abs_zero]; positivity
        have hsum : |H_nM M n p.1 p.2 - H_infM M p.1 p.2| ≤ 2 * C_M * |σ_M M p.1 p.2| :=
          (abs_sub _ _).trans ((add_le_add hbd1 hbd2).trans_eq (by ring))
        exact (pow_le_pow_left₀ (abs_nonneg _) hsum 2).trans_eq (by rw [mul_pow, sq_abs])
      · dsimp only [H_nM, H_infM]; by_cases hcnd : cond M p.1 p.2
        · simp only [ite_eq_left hcnd]
          have hlim_d : Tendsto (fun n ↦ deriv (fn n) (predictableLeftSample R p.1 p.2)) atTop
              (𝓝 (deriv f (predictableLeftSample R p.1 p.2))) := by
            simp_rw [fn, deriv_mollify hf1 (ε _) _]
            exact tendsto_mollify_zero hdf (predictableLeftSample R p.1 p.2)
          simpa [sub_self] using ((((tendsto_const_nhds (x := disc r_clean p.1 p.2)).mul
            hlim_d).mul_const (σ_M M p.1 p.2)).sub_const
            (disc r_clean p.1 p.2 * deriv f (predictableLeftSample R p.1 p.2) *
              σ_M M p.1 p.2)).pow 2
        · simp [hcnd]
    simpa [Pi.zero_apply] using tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
      (tendsto_eLpNorm_two_zero_of_tendsto_integral_sq hdiff_mem hsq_lim)
  have hae_cut (M : ℕ) (ψ : ℝ → ℝ) (hloc : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ disc r s ω * ψ (leftLimProcess R s ω) * σ s ω))
      (hbi : BrownianIntegrable 𝒢 P (fun s ω ↦ if cond M s ω then
        disc r_clean s ω * ψ (predictableLeftSample R s ω) * σ_M M s ω else 0)) :
      ∀ᵐ ω ∂P, ω ∈ E M →
        hW.localItoIntegral (fun s ω ↦ disc r s ω * ψ (leftLimProcess R s ω) * σ s ω) t ω =
          hW'.itoIntegral (fun s ω ↦ if cond M s ω then
            disc r_clean s ω * ψ (predictableLeftSample R s ω) * σ_M M s ω else 0) t ω := by
    filter_upwards [compl_mem_ae_iff.mpr hN_null,
      (hW.localItoIntegral_ambientNullAugmentation_indist hc hloc).ae_eq_eval t,
      hW'.localItoIntegral_eq_itoIntegral_on_event_ae hc
        (locallyBrownianIntegrable_mono hle hloc) hbi t] with ω hωN haug hev hωE
    rw [← haug]; refine hev fun s hs ↦ ?_
    have hll := hE_ll hωE ⟨hs.1, hs.2.trans ht⟩
    have hdisc_eq : disc r_clean s ω = disc r s ω := by simp [disc_apply, r_clean, hωN]
    have hcond : cond M s ω := ⟨hll.2, by
      rw [predictableLeftSample_eq_leftLimProcess_of_isCadlag (hR_cad ω) s]; exact hll.1⟩
    dsimp only [σ_M]
    rw [ite_eq_left hcond, hdisc_eq,
      predictableLeftSample_eq_leftLimProcess_of_isCadlag (hR_cad ω) s,
      ite_eq_left ((WithTop.coe_le_coe.mpr (hs.2.trans ht)).trans hωE.1.1.le)]
  have hTendstoM : TendstoInMeasure P (fun n ω ↦ hW.localItoIntegral (H_n n) t ω) atTop
      (hW.localItoIntegral H_inf t) := by
    rw [tendstoInMeasure_iff_norm]; intro δ hδ; rw [ENNReal.tendsto_atTop_zero]; intro η hη
    have hInter_null : P (⋂ M, (E M)ᶜ) = 0 := measure_mono_null (t := {ω | ¬ ∃ M, ω ∈ E M})
      (fun ω hω ⟨M, hM⟩ ↦ (mem_iInter.mp hω M) hM) (ae_iff.mp hE_prob)
    have hlim_Ec : Tendsto (fun M ↦ P (E M)ᶜ) atTop (𝓝 0) := hInter_null ▸
      tendsto_measure_iInter_atTop (fun M ↦ (hE_meas M).compl.nullMeasurableSet)
        (fun _ _ hle' ↦ compl_subset_compl.mpr (hE_mono hle')) ⟨0, measure_ne_top P _⟩
    obtain ⟨M, hM⟩ := (hlim_Ec.eventually (Iio_mem_nhds (ENNReal.half_pos hη.ne'))).exists
    obtain ⟨N₀, hN₀⟩ := ENNReal.tendsto_atTop_zero.mp
      ((tendstoInMeasure_iff_norm.mp (hTM M)) δ hδ) (η / 2) (ENNReal.half_pos hη.ne')
    obtain ⟨hHnM_bi, hHinfM_bi⟩ := hM_bi M
    obtain ⟨B₂, hB₂_sub, _, hB₂_null⟩ := exists_measurable_superset_of_null
      (hae_cut M (deriv f) hHinf_loc hHinfM_bi)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    obtain ⟨B₁, hB₁_sub, _, hB₁_null⟩ := exists_measurable_superset_of_null
      (hae_cut M (deriv (fn n)) (hHn_loc n) (hHnM_bi n))
    have hsub : {ω | δ ≤ ‖hW.localItoIntegral (H_n n) t ω - hW.localItoIntegral H_inf t ω‖} ⊆
        (E M)ᶜ ∪ B₁ ∪ B₂ ∪
          {ω | δ ≤ ‖hW'.itoIntegral (H_nM M n) t ω - hW'.itoIntegral (H_infM M) t ω‖} :=
      fun ω hω ↦ by
        by_cases h1 : ω ∈ E M; swap; · exact Or.inl (Or.inl (Or.inl h1))
        by_cases h2 : ω ∈ B₁; · exact Or.inl (Or.inl (Or.inr h2))
        by_cases h3 : ω ∈ B₂; · exact Or.inl (Or.inr h3)
        have h1' := (not_not.mp fun hc' ↦ h2 (hB₁_sub hc')) h1
        have h2' := (not_not.mp fun hc' ↦ h3 (hB₂_sub hc')) h1
        exact Or.inr (by change δ ≤ _; rwa [← h1', ← h2'])
    have hm_le := (measure_mono (μ := P) hsub).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
    rw [hB₁_null, hB₂_null, add_zero, add_zero] at hm_le
    exact hm_le.trans ((add_le_add hM.le (hN₀ n hn)).trans_eq (ENNReal.add_halves _))
  obtain ⟨φ, hφ, hM_sub⟩ := hTendstoM.exists_seq_tendsto_ae
  have hzero_occ := hW.ae_integral_mem_finset_mul_sq_eq_zero_of_sub_monotoneCadlag hc K hX_cont
    hD_mono hD_cad hR_sa hR_cad hσ hb hR hX
  filter_upwards [ae_all_iff.mpr hito, hM_sub, hr_int, hb, hσ.ae_integrableOn_sq, hX_cont, hR,
    hzero_occ] with ω hitoω hMω hrω hbω hσsq hcX hRω hocc
  have hL : Tendsto (fun m ↦ disc r t ω * fn (φ m) (R t ω) - fn (φ m) (R 0 ω)) atTop
      (𝓝 (disc r t ω * f (R t ω) - f (R 0 ω))) :=
    (tendsto_const_nhds.mul ((tendsto_mollify_zero hf1.continuous (R t ω)).comp
      hφ.tendsto_atTop)).sub ((tendsto_mollify_zero hf1.continuous (R 0 ω)).comp hφ.tendsto_atTop)
  obtain ⟨MR, _, hMR, hMRll⟩ := exists_abs_le_leftLim_on_Ioc_of_isCadlag (hR_cad ω) T
  obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_disc (hrω T))
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-(MR + 1)) (MR + 1)) hf1.continuous.continuousOn
  obtain ⟨Cf', hCf'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-(MR + 1)) (MR + 1)) hdf.continuousOn
  obtain ⟨B₀, hB₀⟩ := hf2_bdd (MR + 1)
  let Cf0 := max Cf 0; let Cf'0 := max Cf' 0; let Cd0 := max Cd 0; let B := max B₀ 0
  have hfn_bd (n : ℕ) {y : ℝ} (hy : |y| ≤ MR) : |fn n y| ≤ Cf0 :=
    mollify_bounded hf1.continuous (by positivity)
      (div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ n from by positivity])) (M := MR)
      (fun z hz ↦ by simpa [Real.norm_eq_abs] using hCf z hz) (abs_le.mp hy)
  have hfn'_bd (n : ℕ) {y : ℝ} (hy : |y| ≤ MR) : |deriv (fn n) y| ≤ Cf'0 := by
    dsimp only [fn]; rw [deriv_mollify hf1 (ε n) y]
    exact mollify_bounded hdf (by positivity)
      (div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ n from by positivity])) (M := MR)
      (fun z hz ↦ by simpa [Real.norm_eq_abs] using hCf' z hz) (abs_le.mp hy)
  have hfn''_bd (n : ℕ) {y : ℝ} (hy : |y| ≤ MR) :
      |deriv (deriv (fn n)) y| ≤ B * ∫ u in (-1 : ℝ)..1, |polyMoll1 u| :=
    abs_deriv_deriv_mollify_le hf1 K hf2 (le_max_right _ _)
      (fun z hz1 hzK ↦ (hB₀ z hz1 hzK).trans (le_max_left _ _)) (by positivity)
      (div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ n from by positivity])) (abs_le.mp hy)
  have hRm : Measurable (fun s ↦ R s ω) :=
    measurable_of_isRightContinuous (hR_cad ω).isRightContinuous
  have h_occ_ae := ae_occ_zero_of_integral ht hRm ((intOnIic T).mpr (hσsq T)) hocc
  let g_m (n : ℕ) (s : ℝ≥0) : ℝ := disc r s ω * (deriv (fn n) (R s ω) * b s ω +
    (1 / 2) * deriv (deriv (fn n)) (R s ω) * (σ s ω) ^ 2 - r s ω * fn n (R s ω))
  let g_inf (s : ℝ≥0) : ℝ := disc r s ω * (deriv f (R s ω) * b s ω +
    (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω))
  let bd_leb (s : ℝ≥0) : ℝ := Cd0 * (Cf'0 * |b s ω| +
    (1 / 2) * (B * ∫ u in (-1 : ℝ)..1, |polyMoll1 u|) * (σ s ω) ^ 2 + |r s ω| * Cf0)
  have hbd_int : IntegrableOn bd_leb (Iic t) nnvolume :=
    (((hbω.mono_set (Set.Iic_subset_Iic.mpr ht)).norm.const_mul Cf'0).add
      ((((intOnIic t).mpr ((hσsq T).mono_set (Set.Ioc_subset_Ioc_right ht))).const_mul _))).add
      (((hrω T).mono_set (Set.Iic_subset_Iic.mpr ht)).norm.mul_const Cf0) |>.const_mul Cd0
  have hfn'_cont (n : ℕ) : Continuous (deriv (fn n)) :=
    ((hfn_c2 n).of_le (by norm_num)).continuous_deriv le_rfl
  have hfn''_cont (n : ℕ) : Continuous (deriv (deriv (fn n))) :=
    (show ContDiff ℝ 1 (deriv (fn n)) from
      ((hfn_c2 n) : ContDiff ℝ ((1 : ℕ) + 1) (fn n)).deriv').continuous_deriv le_rfl
  have hLeb : Tendsto (fun m ↦ ∫ s in Iic t, g_m (φ m) s ∂nnvolume) atTop
      (𝓝 (∫ s in Iic t, g_inf s ∂nnvolume)) := by
    have hdisc_m : AEStronglyMeasurable (fun s ↦ disc r s ω) (nnvolume.restrict (Iic t)) :=
      ((continuousOn_disc (hrω T)).mono fun _ (hs : _ ∈ Iic t) ↦
        ⟨zero_le, hs.trans ht⟩).aestronglyMeasurable measurableSet_Iic
    have hb_m := (hbω.mono_set (Set.Iic_subset_Iic.mpr ht)).aestronglyMeasurable
    have hr_m := ((hrω T).mono_set (Set.Iic_subset_Iic.mpr ht)).aestronglyMeasurable
    have hσ_m :=
      ((intOnIic t).mpr ((hσsq T).mono_set (Set.Ioc_subset_Ioc_right ht))).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (μ := nnvolume.restrict (Iic t))
      (F := fun m s ↦ g_m (φ m) s) (f := g_inf) (bound := bd_leb)
      (fun m ↦ hdisc_m.mul ((((((hfn'_cont (φ m)).measurable.comp hRm).aestronglyMeasurable.mul
        hb_m).add ((((hfn''_cont (φ m)).measurable.comp hRm).aestronglyMeasurable.const_mul
        (1 / 2 : ℝ)).mul hσ_m)).sub (hr_m.mul
          ((hfn_c2 (φ m)).continuous.measurable.comp hRm).aestronglyMeasurable))))
      hbd_int (fun m ↦ (ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)
      (h_occ_ae.mono fun s hs_occ ↦ ?_)
    · have hsT : s ∈ Icc 0 T := ⟨zero_le, hs.trans ht⟩; have hR_bd : |R s ω| ≤ MR := hMR s hsT
      have hd_bd : |disc r s ω| ≤ Cd0 :=
        (show |disc r s ω| ≤ Cd by simpa [Real.norm_eq_abs] using hCd s hsT).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul hd_bd ?_ (abs_nonneg _) (le_max_right _ _)
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hfn'_bd (φ m) hR_bd) (abs_nonneg _)
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (a := (σ s ω) ^ 2) (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hfn''_bd (φ m) hR_bd) (by positivity)) (sq_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hfn_bd (φ m) hR_bd) (abs_nonneg _)
    · have h0 := (tendsto_mollify_zero hf1.continuous (R s ω)).comp hφ.tendsto_atTop
      have h1 : Tendsto (fun m ↦ deriv (fn (φ m)) (R s ω)) atTop (𝓝 (deriv f (R s ω))) := by
        simp_rw [fn, deriv_mollify hf1 (ε _) _]
        exact (tendsto_mollify_zero hdf (R s ω)).comp hφ.tendsto_atTop
      have h2 : Tendsto (fun m ↦ (1 / 2 : ℝ) * deriv (deriv (fn (φ m))) (R s ω) * (σ s ω) ^ 2)
          atTop (𝓝 ((1 / 2 : ℝ) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2)) := by
        by_cases hsK : R s ω ∈ (K : Set ℝ)
        · simp [hs_occ hsK]
        · exact (tendsto_const_nhds.mul ((tendsto_deriv_deriv_mollify_of_not_mem hf1 K hf2
            hsK).comp hφ.tendsto_atTop)).mul_const _
      exact tendsto_const_nhds.mul (((h1.mul_const _).add h2).sub (tendsto_const_nhds.mul h0))
  let μD := stM _ (hD_mono ω) (hD_cad ω)
  let Cset : Set ℝ≥0 := {s ∈ Set.Ioc 0 t | D s ω = ll (fun u ↦ D u ω) s}
  have hCset_m : MeasurableSet Cset := measurableSet_Ioc.inter (msContLoc (hD_cad ω))
  have hfin : μD Cset ≠ ∞ :=
    ((measure_mono (t := Set.Ioc 0 T) fun _ (h : _ ∈ Cset) ↦ ⟨h.1.1, h.1.2.trans ht⟩).trans_lt
      (stM_Ioc_ne_top (hD_mono ω) (hD_cad ω) T).lt_top).ne
  have hdisc_st : AEStronglyMeasurable (fun s ↦ disc r s ω) (μD.restrict Cset) :=
    ((continuousOn_disc (hrω T)).mono fun _ (hs : _ ∈ Cset) ↦
      ⟨zero_le, hs.1.2.trans ht⟩).aestronglyMeasurable hCset_m
  have hSt : Tendsto (fun m ↦ ∫ s in Cset, disc r s ω * deriv (fn (φ m)) (R s ω) ∂μD)
      atTop (𝓝 (∫ s in Cset, disc r s ω * deriv f (R s ω) ∂μD)) :=
    tendsto_integral_of_dominated_convergence (μ := μD.restrict Cset) (bound := fun _ ↦ Cd0 * Cf'0)
      (fun m ↦ hdisc_st.mul (((hfn'_cont (φ m)).measurable.comp hRm).aestronglyMeasurable))
      (integrableOn_const hfin)
      (fun m ↦ (ae_restrict_mem hCset_m).mono fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨zero_le, hs.1.2.trans ht⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((show |disc r s ω| ≤ Cd by
            simpa [Real.norm_eq_abs] using hCd s hsT).trans (le_max_left _ _))
          (hfn'_bd (φ m) (hMR s hsT)) (abs_nonneg _) (le_max_right _ _))
      (.of_forall fun s ↦ tendsto_const_nhds.mul (by
        simp_rw [fn, deriv_mollify hf1 (ε _) _]
        exact (tendsto_mollify_zero hdf (R s ω)).comp hφ.tendsto_atTop))
  have hJump : Tendsto (fun m ↦ ∑' s : Set.Ioc (0 : ℝ≥0) t,
        disc r s.1 ω * (fn (φ m) (R s.1 ω) - fn (φ m) (leftLimProcess R s.1 ω)))
      atTop (𝓝 (∑' s : Set.Ioc (0 : ℝ≥0) t,
        disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_jump_of_monotone (hD_mono ω) t).mul_left (Cd0 * Cf'0))
      (fun s ↦ tendsto_const_nhds.mul (((tendsto_mollify_zero hf1.continuous (R s.1 ω)).comp
        hφ.tendsto_atTop).sub ((tendsto_mollify_zero hf1.continuous
          (leftLimProcess R s.1 ω)).comp hφ.tendsto_atTop)))
      (.of_forall fun m s ↦ ?_)
    have hsT : s.1 ∈ Icc 0 T := ⟨zero_le, s.2.2.trans ht⟩
    have hmvt : |fn (φ m) (R s.1 ω) - fn (φ m) (leftLimProcess R s.1 ω)| ≤
        Cf'0 * |R s.1 ω - leftLimProcess R s.1 ω| :=
      (convex_Icc (-MR) MR).norm_image_sub_le_of_norm_deriv_le
        (fun y _ ↦ ((hfn_c2 (φ m)).differentiable (by norm_num) y))
        (fun y hy ↦ by simpa [Real.norm_eq_abs] using hfn'_bd (φ m) (abs_le.mpr hy))
        (by rw [leftLimProcess_apply]; exact abs_le.mp (hMRll s.1 ⟨s.2.1, s.2.2.trans ht⟩))
        (abs_le.mp (hMR s.1 hsT))
    have hΔ : |R s.1 ω - leftLimProcess R s.1 ω| = D s.1 ω - ll (fun u ↦ D u ω) s.1 := by
      rw [leftLimProcess_apply]
      exact jump_abs_diff_eq hcX (hD_mono ω) (hD_cad ω) s.2 (fun u hu ↦ hRω u (hu.trans ht))
    rw [Real.norm_eq_abs, abs_mul, mul_assoc]
    exact mul_le_mul ((show |disc r s.1 ω| ≤ Cd by
        simpa [Real.norm_eq_abs] using hCd s.1 hsT).trans (le_max_left _ _))
      (hΔ ▸ hmvt) (abs_nonneg _) (le_max_right _ _)
  exact tendsto_nhds_unique hL
    ((((hMω.add hLeb).sub hSt).add hJump).congr fun m ↦ (hitoω (φ m) t ht).symm)

namespace TauCeti.Probability.IsFilteredPreBrownianReal

/-- **Discounted `C¹` piecewise-`C²` Meyer–Itô formula for `R = X - D`**: if `f ∈ C¹(ℝ)` is
`C²` off a finite set `K` with `f''` locally bounded off `K`, then `disc r * f(R)` satisfies
the exact discounted Itô–Meyer decomposition simultaneously for all `t ≤ T`. -/
theorem discounted_ito_formula_piecewise_contDiff_sub_monotoneCadlag
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X D R r σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (K : Finset ℝ) (hf2 : ∀ x ∉ (K : Set ℝ), ContDiffAt ℝ 2 f x)
    (hf2_bdd : ∀ M : ℝ, ∃ B : ℝ, ∀ x ∈ Icc (-M) M, x ∉ (K : Set ℝ) → |deriv (deriv f) x| ≤ B)
    {T : ℝ≥0} (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hD_mono : ∀ ω, Monotone (fun t ↦ D t ω)) (hD_cad : ∀ ω, IsCadlag (fun t ↦ D t ω))
    (hR_sa : StronglyAdapted ℱ R) (hR_cad : ∀ ω, IsCadlag (fun t ↦ R t ω))
    (hr_prog : IsStronglyProgressive ℱ r)
    (hr_int : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ r s ω) (Iic S) nnvolume)
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ T, R t ω = X t ω - D t ω)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, disc r t ω * f (R t ω) - f (R 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω') t ω +
      ∫ s in Iic t, disc r s ω * (deriv f (R s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
      ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
        disc r s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure +
      ∑' s : Set.Ioc (0 : ℝ≥0) t, disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) := by
  have hdf := hf1.continuous_deriv le_rfl
  let M_proc t ω :=
    hW.localItoIntegral (fun s ω' ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω') t ω
  let g_leb s ω := disc r s ω * (deriv f (R s ω) * b s ω + (1 / 2) * deriv (deriv f) (R s ω) *
    (σ s ω) ^ 2 - r s ω * f (R s ω))
  let g_st s ω := {u | D u ω = Function.leftLim (fun v ↦ D v ω) u}.indicator
    (fun u ↦ disc r u ω * deriv f (R u ω)) s
  let j_proc s ω := disc r s ω * (f (R s ω) - f (leftLimProcess R s ω))
  let μ_D ω := (stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure
  have hg_st_eq (t : ℝ≥0) (ω : Ω) : ∫ s in Set.Ioc 0 t, g_st s ω ∂μ_D ω =
      ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
        disc r s ω * deriv f (R s ω) ∂μ_D ω := by
    rw [show {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s} =
        Set.Ioc 0 t ∩ {u | D u ω = Function.leftLim (fun v ↦ D v ω) u} from rfl,
      setIntegral_indicator (msContLoc (hD_cad ω))]
  have hL_rc : ∀ᵐ ω ∂P,
      ∀ t < T, ContinuousWithinAt (fun s ↦ disc r s ω * f (R s ω) - f (R 0 ω)) (Ici t) t := by
    filter_upwards [hr_int] with ω hrω t htT
    have hdt : ContinuousWithinAt (fun s ↦ disc r s ω) (Ici t) t :=
      ((continuousOn_disc (hrω T)).continuousWithinAt ⟨zero_le, htT.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, htT, fun _ hs ↦ ⟨zero_le.trans hs.2, hs.1.le⟩⟩)
    exact (hdt.mul (hf1.continuous.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_Ioi_iff_Ici.mp ((hR_cad ω).isRightContinuous t)))).sub
        continuousWithinAt_const
  have hzero_occ := hW.ae_integral_mem_finset_mul_sq_eq_zero_of_sub_monotoneCadlag hc K hX_cont
    hD_mono hD_cad hR_sa hR_cad hσ hb hR hX
  have hg_leb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g_leb s ω) (Iic T) nnvolume := by
    filter_upwards [hr_int, hb, hσ.ae_integrableOn_sq, hzero_occ] with ω hrω hbω hσsq hocc
    obtain ⟨MR, _, hMR⟩ := exists_abs_le_on_Icc_of_isCadlag (hR_cad ω) T
    obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_disc (hrω T))
    obtain ⟨Cf, hCf⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-MR) MR) hf1.continuous.continuousOn
    obtain ⟨Cf', hCf'⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-MR) MR) hdf.continuousOn
    obtain ⟨B₀, hB₀⟩ := hf2_bdd MR
    let Cd0 := max Cd 0; let Cf0 := max Cf 0; let Cf'0 := max Cf' 0; let B := max B₀ 0
    have hRm : Measurable (fun s ↦ R s ω) :=
      measurable_of_isRightContinuous (hR_cad ω).isRightContinuous
    have hσ_iic : IntegrableOn (fun s ↦ (σ s ω) ^ 2) (Iic T) nnvolume := (intOnIic T).mpr (hσsq T)
    have h_occ_ae := ae_occ_zero_of_integral le_rfl hRm hσ_iic hocc
    let bd (s : ℝ≥0) : ℝ := Cd0 * (Cf'0 * |b s ω| + (1 / 2) * B * (σ s ω) ^ 2 + |r s ω| * Cf0)
    have hbd : IntegrableOn bd (Iic T) nnvolume :=
      ((hbω.norm.const_mul Cf'0).add (hσ_iic.const_mul ((1 / 2) * B))).add
        ((hrω T).norm.mul_const Cf0) |>.const_mul Cd0
    have hdisc_m : AEStronglyMeasurable (fun s ↦ disc r s ω) (nnvolume.restrict (Iic T)) :=
      ((continuousOn_disc (hrω T)).mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable
        measurableSet_Iic
    have hf2_m : Measurable (fun s ↦ deriv (deriv f) (R s ω)) :=
      (measurable_deriv_deriv_of_contDiffAt_compl K hf2).comp hRm
    refine hbd.mono' (hdisc_m.mul (((((hdf.measurable.comp hRm).aestronglyMeasurable.mul
        hbω.aestronglyMeasurable).add ((hf2_m.aestronglyMeasurable.const_mul (1 / 2 : ℝ)).mul
          hσ_iic.aestronglyMeasurable)).sub
        ((hrω T).aestronglyMeasurable.mul
          (hf1.continuous.measurable.comp hRm).aestronglyMeasurable)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic, h_occ_ae] with s hs hs_occ
    have hsT : s ∈ Icc 0 T := ⟨zero_le, hs⟩; have hR_bd : |R s ω| ≤ MR := hMR s hsT
    have hd_bd : |disc r s ω| ≤ Cd0 :=
      (show |disc r s ω| ≤ Cd by simpa [Real.norm_eq_abs] using hCd s hsT).trans (le_max_left _ _)
    have hf_bd : |f (R s ω)| ≤ Cf0 :=
      (show |f (R s ω)| ≤ Cf by simpa [Real.norm_eq_abs] using hCf _ (abs_le.mp hR_bd)).trans
        (le_max_left _ _)
    have hf'_bd : |deriv f (R s ω)| ≤ Cf'0 :=
      (show |deriv f (R s ω)| ≤ Cf' by
        simpa [Real.norm_eq_abs] using hCf' _ (abs_le.mp hR_bd)).trans (le_max_left _ _)
    have hqv_bd : |(1 / 2 : ℝ) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2| ≤
        (1 / 2) * B * (σ s ω) ^ 2 := by
      by_cases hsK : R s ω ∈ (K : Set ℝ)
      · simp [hs_occ hsK]
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (a := (σ s ω) ^ 2) (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((hB₀ _ (abs_le.mp hR_bd) hsK).trans (le_max_left _ _)) (by positivity)) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul hd_bd ?_ (abs_nonneg _) (le_max_right _ _)
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hqv_bd)) ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hf'_bd (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hf_bd (abs_nonneg _)
  have hg_st : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g_st s ω) (Set.Ioc 0 T) (μ_D ω) := by
    filter_upwards [hr_int] with ω hrω
    obtain ⟨MR, _, hMR⟩ := exists_abs_le_on_Icc_of_isCadlag (hR_cad ω) T
    obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_disc (hrω T))
    obtain ⟨Cf', hCf'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-MR) MR)
      hdf.continuousOn
    let Cd0 := max Cd 0; let Cf'0 := max Cf' 0
    have hRm : Measurable (fun s ↦ R s ω) :=
      measurable_of_isRightContinuous (hR_cad ω).isRightContinuous
    have hdisc_m : AEStronglyMeasurable (fun s ↦ disc r s ω)
        ((μ_D ω).restrict (Set.Ioc 0 T)) :=
      ((continuousOn_disc (hrω T)).mono fun _ (hs : _ ∈ Set.Ioc 0 T) ↦
        ⟨hs.1.le, hs.2⟩).aestronglyMeasurable measurableSet_Ioc
    have hc_int : IntegrableOn (fun _ : ℝ≥0 ↦ Cd0 * Cf'0) (Set.Ioc 0 T) (μ_D ω) :=
      integrableOn_const (stM_Ioc_ne_top (hD_mono ω) (hD_cad ω) T)
    have hbase : IntegrableOn (fun u ↦ disc r u ω * deriv f (R u ω)) (Set.Ioc 0 T) (μ_D ω) :=
      hc_int.mono' (hdisc_m.mul (hdf.measurable.comp hRm).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          have hsT : s ∈ Icc 0 T := ⟨zero_le, hs.2⟩
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((show |disc r s ω| ≤ Cd by
              simpa [Real.norm_eq_abs] using hCd s hsT).trans (le_max_left _ _))
            ((show |deriv f (R s ω)| ≤ Cf' by
              simpa [Real.norm_eq_abs] using hCf' _ (abs_le.mp (hMR s hsT))).trans
              (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
    exact hbase.indicator (msContLoc (hD_cad ω))
  have hj_sum : ∀ᵐ ω ∂P, Summable (fun s : Set.Ioc (0 : ℝ≥0) T ↦ ‖j_proc s.1 ω‖) := by
    filter_upwards [hr_int, hX_cont, hR] with ω hrω hcX hRω
    obtain ⟨MR, _, hMR, hMRll⟩ := exists_abs_le_leftLim_on_Ioc_of_isCadlag (hR_cad ω) T
    obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_disc (hrω T))
    obtain ⟨Cf', hCf'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-MR) MR)
      hdf.continuousOn
    let Cd0 := max Cd 0; let Cf'0 := max Cf' 0
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
      ((summable_jump_of_monotone (hD_mono ω) T).mul_left (Cd0 * Cf'0))
    have hsT : s.1 ∈ Icc 0 T := ⟨zero_le, s.2.2⟩
    have hmvt : |f (R s.1 ω) - f (leftLimProcess R s.1 ω)| ≤
        Cf'0 * |R s.1 ω - leftLimProcess R s.1 ω| :=
      (convex_Icc (-MR) MR).norm_image_sub_le_of_norm_deriv_le
        (fun y _ ↦ hf1.differentiable one_ne_zero y)
        (fun y hy ↦ (show |deriv f y| ≤ Cf' by
          simpa [Real.norm_eq_abs] using hCf' y hy).trans (le_max_left _ _))
        (by rw [leftLimProcess_apply]; exact abs_le.mp (hMRll s.1 s.2)) (abs_le.mp (hMR s.1 hsT))
    have hΔ : |R s.1 ω - leftLimProcess R s.1 ω| = D s.1 ω - ll (fun u ↦ D u ω) s.1 := by
      rw [leftLimProcess_apply]; exact jump_abs_diff_eq hcX (hD_mono ω) (hD_cad ω) s.2 hRω
    rw [Real.norm_eq_abs, abs_mul, mul_assoc]
    exact mul_le_mul ((show |disc r s.1 ω| ≤ Cd by
        simpa [Real.norm_eq_abs] using hCd s.1 hsT).trans (le_max_left _ _))
      (hΔ ▸ hmvt) (abs_nonneg _) (le_max_right _ _)
  have hM_cont := hW.ae_continuous_localItoIntegral hc
    (locallyBrownianIntegrable_disc_mul_leftLim_comp hf1 hr_prog hr_int hR_sa hR_cad hσ)
  have hfix (t : ℝ≥0) (ht : t ≤ T) := (ae_fixed_time_piecewise_ito hW hc hf1 K hf2 hf2_bdd hX_cont
    hD_mono hD_cad hR_sa hR_cad hr_prog hr_int hσ hb hR hX ht).mono fun ω hω ↦ by
      dsimp only at hω; rwa [← hg_st_eq t ω] at hω
  filter_upwards [ae_forall_Iic_discounted_ito (L := fun t ω ↦ disc r t ω * f (R t ω) - f (R 0 ω))
    (M := M_proc) (g_leb := g_leb) (g_st := g_st) (j := j_proc) hL_rc hM_cont hg_leb hD_mono hD_cad
    hg_st hj_sum hfix] with ω hω t ht
  rw [← hg_st_eq t ω]; exact hω t ht

/-- Horizon-truncated discounted `C¹` piecewise-`C²` Meyer–Itô formula for `R = X - D`,
requiring pathwise integrability of `r` only on `Iic T` and truncating the Brownian Itô
integrand by `(Iic T).indicator`. -/
theorem discounted_ito_formula_piecewise_contDiff_sub_monotoneCadlag_Iic
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X D R r σ b : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (K : Finset ℝ) (hf2 : ∀ x ∉ (K : Set ℝ), ContDiffAt ℝ 2 f x)
    (hf2_bdd : ∀ M : ℝ, ∃ B : ℝ, ∀ x ∈ Icc (-M) M, x ∉ (K : Set ℝ) → |deriv (deriv f) x| ≤ B)
    {T : ℝ≥0} (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hD_mono : ∀ ω, Monotone (fun t ↦ D t ω)) (hD_cad : ∀ ω, IsCadlag (fun t ↦ D t ω))
    (hR_sa : StronglyAdapted ℱ R) (hR_cad : ∀ ω, IsCadlag (fun t ↦ R t ω))
    (hr_prog : IsStronglyProgressive ℱ r)
    (hr_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ r s ω) (Iic T) nnvolume)
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hR : ∀ᵐ ω ∂P, ∀ t ≤ T, R t ω = X t ω - D t ω)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, disc r t ω * f (R t ω) - f (R 0 ω) =
      hW.localItoIntegral (fun s ω' ↦ (Iic T).indicator
        (fun _ ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω') s) t ω +
      ∫ s in Iic t, disc r s ω * (deriv f (R s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
      ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
        disc r s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure +
      ∑' s : Set.Ioc (0 : ℝ≥0) t, disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) := by
  classical
  let r_T s ω := (Iic T).indicator (fun u ↦ r u ω) s
  have hr_T_prog : IsStronglyProgressive ℱ r_T := fun S ↦ by
    let : MeasurableSpace Ω := ℱ S
    rw [show (fun p : Iic S × Ω ↦ r_T p.1 p.2) =
        {p : Iic S × Ω | p.1.1 ≤ T}.indicator (fun p : Iic S × Ω ↦ r p.1 p.2) from
      funext fun p ↦ by by_cases h : p.1.1 ≤ T <;> simp [r_T, h]]
    exact (hr_prog S).indicator ((measurable_subtype_coe.comp measurable_fst) measurableSet_Iic)
  have hr_T_int : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ r_T s ω) (Iic S) nnvolume :=
    hr_int.mono fun ω hω S ↦ (integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet).mpr
      (hω.mono_set Set.inter_subset_left)
  have hdisc_T {s : ℝ≥0} (hs : s ≤ T) (ω : Ω) : disc r_T s ω = disc r s ω := by
    simp only [disc_apply]; congr 2; exact setIntegral_congr_fun measurableSet_Iic fun u hu ↦ by
      dsimp only [r_T]; rw [indicator_of_mem (show u ∈ Iic T from hu.trans hs)]
  have h1 := hW.discounted_ito_formula_piecewise_contDiff_sub_monotoneCadlag hc hf1 K hf2 hf2_bdd
    hX_cont hD_mono hD_cad hR_sa hR_cad hr_T_prog hr_T_int hσ hb hR hX
  let H₁ s ω' := disc r_T s ω' * deriv f (leftLimProcess R s ω') * σ s ω'
  let H₂ s ω' :=
    (Iic T).indicator (fun _ ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω') s
  have hH₁ := locallyBrownianIntegrable_disc_mul_leftLim_comp hf1 hr_T_prog hr_T_int hR_sa hR_cad hσ
  have hIic_pred : MeasurableSet[ℱ.predictable] (Iic T ×ˢ (Set.univ : Set Ω)) := by
    rw [show (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
        ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) from Set.ext fun ⟨s, _⟩ ↦ by
      simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_Ioc]
      exact ⟨fun h ↦ (zero_le.eq_or_lt).imp Eq.symm (fun h0 ↦ ⟨h0, h⟩),
        fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) And.right⟩]
    exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
      (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)
  have hH₂ : LocallyBrownianIntegrable ℱ P H₂ := by
    have hsm : IsStronglyPredictable ℱ H₂ := by
      change StronglyMeasurable[ℱ.predictable] (Function.uncurry H₂)
      rw [show Function.uncurry H₂ =
          (Iic T ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry H₁) from
        funext fun ⟨s, ω⟩ ↦ by
          dsimp only [H₂, H₁, Function.uncurry]; by_cases hs : s ≤ T <;> simp [hs, hdisc_T]]
      exact hH₁.isStronglyPredictable.indicator hIic_pred
    refine ⟨hsm, hH₁.ae_memLp.mono fun ω hmem S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hmem' : MemLp (fun s ↦ H₁ s ω) 2 (nnvolume.restrict (Set.Ioc 0 S)) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hmem S
    refine hmem'.mono ((hsm.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
    by_cases hs : s ≤ T
    · dsimp only [H₂, H₁]; rw [indicator_of_mem (show s ∈ Iic T from hs), hdisc_T hs]
    · dsimp only [H₂]; rw [indicator_of_notMem (show s ∉ Iic T from hs), norm_zero]; positivity
  have hloc_pt (t : ℝ≥0) (ht : t ≤ T) :
      hW.localItoIntegral H₁ t =ᵐ[P] hW.localItoIntegral H₂ t := by
    filter_upwards [(hW.localItoIntegral_sub_indist hc hH₁ hH₂).ae_eq_eval t,
      hW.localItoIntegral_eq_zero_on_event_ae hc (hH₁.sub hH₂) t] with ω hsub hz
    have h0 := hz fun s hs ↦ by
      dsimp only [H₁, H₂, Pi.sub_apply]
      rw [indicator_of_mem (show s ∈ Iic T from hs.2.trans ht), hdisc_T (hs.2.trans ht), sub_self]
    dsimp only [Pi.sub_apply] at hsub; linarith
  have hloc_all := ae_forall_Iic_of_rat_and_T
    ((hW.ae_continuous_localItoIntegral hc hH₁).mono fun _ h ↦ h.continuousOn)
    ((hW.ae_continuous_localItoIntegral hc hH₂).mono fun _ h ↦ h.continuousOn)
    (hloc_pt T le_rfl) (hloc_pt 0 zero_le) fun q hq ↦ hloc_pt ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)
  filter_upwards [h1, hloc_all] with ω hω hlocω t ht
  have heq := hω t ht; rw [hdisc_T ht ω, hlocω t ht] at heq; refine heq.trans ?_
  have hleb_eq : ∫ s in Iic t, disc r_T s ω * (deriv f (R s ω) * b s ω +
      (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r_T s ω * f (R s ω)) ∂nnvolume =
      ∫ s in Iic t, disc r s ω * (deriv f (R s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
      dsimp only [r_T]
      rw [hdisc_T (hs.trans ht), indicator_of_mem (show s ∈ Iic T from hs.trans ht)]
  have hst_eq : ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
        disc r_T s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure =
      ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
        disc r s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure :=
    setIntegral_congr_fun (measurableSet_Ioc.inter (msContLoc (hD_cad ω))) fun s hs ↦ by
      rw [hdisc_T (hs.1.2.trans ht)]
  have hj_eq : ∑' s : Set.Ioc (0 : ℝ≥0) t,
        disc r_T s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) =
      ∑' s : Set.Ioc (0 : ℝ≥0) t, disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω)) :=
    tsum_congr fun s ↦ by rw [hdisc_T (s.2.2.trans ht)]
  rw [hleb_eq, hst_eq, hj_eq]

end TauCeti.Probability.IsFilteredPreBrownianReal

end DiscountedPiecewiseIto

/-! ### Section 4: `C¹` Affine Left Extension Across a Boundary `a₀` -/

section AffineExtendLeft

/-- **Affine left extension** across a boundary `a₀`: agrees with `f` on `[a₀, ∞)` and extends
`f` linearly on `(-∞, a₀)` matching value `f a₀` and right-hand derivative
`derivWithin f (Ici a₀) a₀`. -/
@[expose] def ProbabilityTheory.affineExtendLeft (f : ℝ → ℝ) (a₀ x : ℝ) : ℝ :=
  if a₀ ≤ x then f x else f a₀ + derivWithin f (Ici a₀) a₀ * (x - a₀)

theorem ProbabilityTheory.affineExtendLeft_def (f : ℝ → ℝ) (a₀ : ℝ) :
    affineExtendLeft f a₀ = fun x ↦
      if a₀ ≤ x then f x else f a₀ + derivWithin f (Ici a₀) a₀ * (x - a₀) := rfl

theorem ProbabilityTheory.affineExtendLeft_apply (f : ℝ → ℝ) (a₀ x : ℝ) :
    affineExtendLeft f a₀ x =
      if a₀ ≤ x then f x else f a₀ + derivWithin f (Ici a₀) a₀ * (x - a₀) := rfl

theorem ProbabilityTheory.affineExtendLeft_of_ge {f : ℝ → ℝ} {a₀ x : ℝ} (hx : a₀ ≤ x) :
    affineExtendLeft f a₀ x = f x := ite_eq_left hx

theorem ProbabilityTheory.affineExtendLeft_of_lt {f : ℝ → ℝ} {a₀ x : ℝ} (hx : x < a₀) :
    affineExtendLeft f a₀ x = f a₀ + derivWithin f (Ici a₀) a₀ * (x - a₀) := ite_eq_right hx.not_ge

private lemma hasDerivAt_affineExtendLeft {f : ℝ → ℝ} {a₀ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici a₀)) (x : ℝ) :
    HasDerivAt (affineExtendLeft f a₀)
      (if a₀ ≤ x then derivWithin f (Ici a₀) x else derivWithin f (Ici a₀) a₀) x := by
  let c := derivWithin f (Ici a₀) a₀; let lin : ℝ → ℝ := fun y ↦ f a₀ + c * (y - a₀)
  have hlin (y : ℝ) : HasDerivAt lin c y :=
    ((((hasDerivAt_id' y).sub_const a₀).const_mul c).const_add (f a₀)).congr_deriv (by ring)
  rcases lt_trichotomy x a₀ with hlt | heq | hgt
  · rw [ite_eq_right hlt.not_ge]
    exact (hlin x).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun _ hy ↦ affineExtendLeft_of_lt hy)
  · rw [heq, ite_eq_left le_rfl]
    have hR : HasDerivWithinAt (affineExtendLeft f a₀) c (Ici a₀) a₀ :=
      ((hf.differentiableOn one_ne_zero a₀ self_mem_Ici).hasDerivWithinAt).congr
        (fun _ hy ↦ affineExtendLeft_of_ge hy) (affineExtendLeft_of_ge le_rfl)
    have hL : HasDerivWithinAt (affineExtendLeft f a₀) c (Iic a₀) a₀ :=
      (hlin a₀).hasDerivWithinAt.congr (fun y hy ↦ by
        rcases eq_or_lt_of_le hy with rfl | hlt
        · dsimp only [lin]; rw [affineExtendLeft_of_ge le_rfl, sub_self, mul_zero, add_zero]
        · exact affineExtendLeft_of_lt hlt) (by
          dsimp only [lin]; rw [affineExtendLeft_of_ge le_rfl, sub_self, mul_zero, add_zero])
    have hu : HasDerivWithinAt (affineExtendLeft f a₀) c Set.univ a₀ := by
      rw [← Iic_union_Ici]; exact hL.union hR
    exact hu.hasDerivAt Filter.univ_mem
  · rw [ite_eq_left hgt.le]
    exact (((hf.differentiableOn one_ne_zero x hgt.le).hasDerivWithinAt).hasDerivAt
      (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun _ hy ↦ hy.le)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hgt) fun _ hy ↦ affineExtendLeft_of_ge hy.le)

/-- `C¹` regularity on all of `ℝ` of `affineExtendLeft f a₀` for any `f ∈ C¹([a₀, ∞))`. -/
theorem ProbabilityTheory.contDiff_one_affineExtendLeft {f : ℝ → ℝ} {a₀ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici a₀)) : ContDiff ℝ 1 (affineExtendLeft f a₀) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_affineExtendLeft hf x).differentiableAt,
    ?_⟩
  rw [show deriv (affineExtendLeft f a₀) = fun x ↦
      if a₀ ≤ x then derivWithin f (Ici a₀) x else derivWithin f (Ici a₀) a₀ from
    funext fun x ↦ (hasDerivAt_affineExtendLeft hf x).deriv]
  have hL : ContinuousOn (fun x ↦
      if a₀ ≤ x then derivWithin f (Ici a₀) x else derivWithin f (Ici a₀) a₀) (Iic a₀) :=
    (continuousOn_const (c := derivWithin f (Ici a₀) a₀)).congr fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp
      · simp [hlt.not_ge]
  have hR : ContinuousOn (fun x ↦
      if a₀ ≤ x then derivWithin f (Ici a₀) x else derivWithin f (Ici a₀) a₀) (Ici a₀) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Ici a₀) le_rfl).congr fun _ hx ↦ ite_eq_left hx
  refine continuousOn_univ.mp ?_
  simpa only [Iic_union_Ici] using hL.union_of_isClosed hR isClosed_Iic isClosed_Ici

theorem ProbabilityTheory.contDiffAt_two_affineExtendLeft_of_lt {f : ℝ → ℝ} {a₀ x : ℝ}
    (hx : x < a₀) : ContDiffAt ℝ 2 (affineExtendLeft f a₀) x :=
  (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt
    |>.congr_of_eventuallyEq
    (Eventually.mono (Iio_mem_nhds hx) fun _ (hy : _ < a₀) ↦ affineExtendLeft_of_lt hy)

theorem ProbabilityTheory.contDiffAt_two_affineExtendLeft_of_gt {f : ℝ → ℝ} {a₀ x : ℝ}
    (hx : a₀ < x) (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (affineExtendLeft f a₀) x :=
  hf.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx)
    fun _ (hy : a₀ < _) ↦ affineExtendLeft_of_ge (f := f) hy.le)

theorem ProbabilityTheory.deriv_affineExtendLeft_of_ge {f : ℝ → ℝ} {a₀ x : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici a₀)) (hx : a₀ ≤ x) :
    deriv (affineExtendLeft f a₀) x = derivWithin f (Ici a₀) x := by
  rw [(hasDerivAt_affineExtendLeft hf x).deriv, ite_eq_left hx]

theorem ProbabilityTheory.deriv_affineExtendLeft_of_gt (f : ℝ → ℝ) {a₀ x : ℝ} (hx : a₀ < x) :
    deriv (affineExtendLeft f a₀) x = deriv f x :=
  Filter.EventuallyEq.deriv_eq (Eventually.mono (Ioi_mem_nhds hx)
    fun _ (hy : a₀ < _) ↦ affineExtendLeft_of_ge (f := f) hy.le)

theorem ProbabilityTheory.deriv_affineExtendLeft_of_lt (f : ℝ → ℝ) {a₀ x : ℝ} (hx : x < a₀) :
    deriv (affineExtendLeft f a₀) x = derivWithin f (Ici a₀) a₀ := by
  let lin : ℝ → ℝ := fun y ↦ f a₀ + derivWithin f (Ici a₀) a₀ * (y - a₀)
  have hlin : HasDerivAt lin (derivWithin f (Ici a₀) a₀) x :=
    ((((hasDerivAt_id' x).sub_const a₀).const_mul
      (derivWithin f (Ici a₀) a₀)).const_add (f a₀)).congr_deriv (by ring)
  exact (hlin.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hx) fun _ hy ↦
    affineExtendLeft_of_lt hy)).deriv

theorem ProbabilityTheory.deriv_deriv_affineExtendLeft_of_lt (f : ℝ → ℝ) {a₀ x : ℝ}
    (hx : x < a₀) : deriv (deriv (affineExtendLeft f a₀)) x = 0 := by
  have hev : deriv (affineExtendLeft f a₀) =ᶠ[𝓝 x] fun _ ↦ derivWithin f (Ici a₀) a₀ :=
    Eventually.mono (Iio_mem_nhds hx) fun _ hy ↦ deriv_affineExtendLeft_of_lt f hy
  rw [hev.deriv_eq, deriv_const]

theorem ProbabilityTheory.deriv_deriv_affineExtendLeft_of_gt (f : ℝ → ℝ) {a₀ x : ℝ}
    (hx : a₀ < x) : deriv (deriv (affineExtendLeft f a₀)) x = deriv (deriv f) x :=
  (Filter.EventuallyEq.deriv (Eventually.mono (Ioi_mem_nhds hx)
    fun _ (hy : a₀ < _) ↦ affineExtendLeft_of_ge (f := f) hy.le)).deriv_eq

end AffineExtendLeft

/-! ### Section 5: Domain-Authentic Wiener-Space Witness -/

section Witness

private def stepHalf (t : ℝ≥0) : ℝ := (t : ℝ) + if (1 / 2 : ℝ≥0) ≤ t then (1 : ℝ) else 0
private lemma monotone_stepHalf : Monotone stepHalf := fun a _ hab ↦ add_le_add
  (NNReal.coe_le_coe.mpr hab) (by
    by_cases ha : (1 / 2 : ℝ≥0) ≤ a
    · rw [ite_eq_left ha, ite_eq_left (ha.trans hab)]
    · rw [ite_eq_right ha]; split_ifs <;> norm_num)
private lemma isCadlag_stepHalf : IsCadlag stepHalf := by
  refine ⟨fun t ↦ NNReal.continuous_coe.continuousAt.continuousWithinAt.add ?_, fun t ↦
    ⟨(t : ℝ) + (if (1 / 2 : ℝ≥0) < t then (1 : ℝ) else 0),
      (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add ?_⟩⟩
  · by_cases ht : (1 / 2 : ℝ≥0) ≤ t
    · exact continuousWithinAt_const.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun _ (hs : t < _) ↦ ite_eq_left (ht.trans hs.le))
        (ite_eq_left ht)
    · exact continuousWithinAt_const.congr_of_eventuallyEq (Filter.Eventually.mono
        (nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge ht)))
        fun _ (hs : _ < 1 / 2) ↦ ite_eq_right hs.not_ge) (ite_eq_right ht)
  · by_cases hs : (1 / 2 : ℝ≥0) < t
    · rw [ite_eq_left hs]
      exact (tendsto_const_nhds (x := (1 : ℝ))).congr' (Filter.Eventually.mono
        (nhdsWithin_le_nhds (Ioi_mem_nhds hs)) fun _ (ht : (1 / 2 : ℝ≥0) < _) ↦
          (ite_eq_left ht.le).symm)
    · rw [ite_eq_right hs]
      exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (Filter.Eventually.mono
        self_mem_nhdsWithin fun _ (ht : _ < t) ↦
          (ite_eq_right fun h : (1 / 2 : ℝ≥0) ≤ _ ↦ hs (h.trans_lt ht)).symm)

private def pwTestQuad (x : ℝ) : ℝ := x ^ 2 + x
private lemma contDiff_pwTestQuad : ContDiff ℝ 2 pwTestQuad := (contDiff_id.pow 2).add contDiff_id
private lemma deriv_deriv_pwTestQuad (x : ℝ) : deriv (deriv pwTestQuad) x = 2 := by
  have hd : deriv pwTestQuad = fun y ↦ 2 * y + 1 := funext fun y ↦
    (((hasDerivAt_pow 2 y).add (hasDerivAt_id' y)).congr_deriv (by ring)).deriv
  rw [hd]; exact ((((hasDerivAt_id' x).const_mul (2 : ℝ)).add_const 1).congr_deriv (by simp)).deriv

/-- **Domain-authentic Wiener-space witness for
`discounted_ito_formula_piecewise_contDiff_sub_monotoneCadlag`**:
on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`, the affine left extension
`f = affineExtendLeft (fun x ↦ x² + x) 0` is globally `C¹` and `C²` off `K = {0}`, fails to be
`C²` at `0`, and satisfies the discounted Meyer–Itô formula for `R_t = (W_t + t) - stepHalf t`
with `r = 1`, `σ = 1`, `b = 1`, and horizon `T = 1`. -/
theorem ProbabilityTheory.exists_discounted_ito_piecewise_sub_monotoneCadlag_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W X D R r σ b : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (K : Finset ℝ) (T : ℝ≥0)
      (hW : IsFilteredPreBrownianReal ℱ W P)
      (hD_mono : ∀ ω, Monotone (fun t ↦ D t ω)) (hD_cad : ∀ ω, IsCadlag (fun t ↦ D t ω)),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧ (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      StronglyAdapted ℱ R ∧ (∀ ω, IsCadlag (fun t ↦ R t ω)) ∧
      IsStronglyProgressive ℱ r ∧
      (∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ r s ω) (Iic S) nnvolume) ∧
      LocallyBrownianIntegrable ℱ P σ ∧ (∀ ω, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume) ∧
      (∀ ω t, R t ω = X t ω - D t ω) ∧ (∀ᵐ ω ∂P, ∀ t ≤ T,
        X t ω = X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) ∧
      ContDiff ℝ 1 f ∧ (∀ x ∉ (K : Set ℝ), ContDiffAt ℝ 2 f x) ∧
      (∀ M : ℝ, ∃ B : ℝ, ∀ x ∈ Icc (-M) M, x ∉ (K : Set ℝ) → |deriv (deriv f) x| ≤ B) ∧
      ¬ ContDiffAt ℝ 2 f 0 ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, disc r t ω * f (R t ω) - f (R 0 ω) =
        hW.localItoIntegral (fun s ω' ↦ disc r s ω' * deriv f (leftLimProcess R s ω') * σ s ω')
          t ω +
        ∫ s in Iic t, disc r s ω * (deriv f (R s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (R s ω) * (σ s ω) ^ 2 - r s ω * f (R s ω)) ∂nnvolume -
        ∫ s in {s ∈ Set.Ioc 0 t | D s ω = Function.leftLim (fun u ↦ D u ω) s},
          disc r s ω * deriv f (R s ω) ∂(stieltjesOfCadlagMono _ (hD_mono ω)
            (hD_cad ω)).measure +
        ∑' s : Set.Ioc (0 : ℝ≥0) t,
          disc r s.1 ω * (f (R s.1 ω) - f (leftLimProcess R s.1 ω))) := by
  let wΩ := ℕ → C(unitInterval, ℝ); let wf := affineExtendLeft pwTestQuad 0
  let wHm (t : ℝ≥0) := (measurable_gluedWienerProcess t).stronglyMeasurable
  let wℱ := Filtration.natural gluedWienerProcess wHm
  let wH := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural wHm
  let wX (t : ℝ≥0) (ω : wΩ) := gluedWienerProcess t ω + t; let wD (t : ℝ≥0) (_ : wΩ) := stepHalf t
  let wR (t : ℝ≥0) (ω : wΩ) : ℝ := wX t ω - wD t ω
  have hwX_cont (ω : wΩ) := (continuous_gluedWienerProcess ω).add NNReal.continuous_coe
  have hwR_sa : StronglyAdapted wℱ wR := fun t ↦
    ((Filtration.stronglyAdapted_natural wHm t).add stronglyMeasurable_const).sub
      stronglyMeasurable_const
  have hwR_cad (ω : wΩ) : IsCadlag (fun t ↦ wR t ω) := (hwX_cont ω).isCadlag.sub isCadlag_stepHalf
  have hwr_int : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ (1 : ℝ≥0 → wΩ → ℝ) s ω) (Iic S) nnvolume :=
    .of_forall fun _ S ↦ (intOnIic S).mpr (integrableOn_const (by simp))
  have hw_σ : LocallyBrownianIntegrable wℱ stdWienerInfinitePi 1 :=
    ((brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
      ⟨stronglyMeasurable_const, memLp_const 1⟩).locallyBrownianIntegrable
  have hw_b (ω : wΩ) : IntegrableOn (fun _ ↦ (1 : ℝ)) (Iic (1 : ℝ≥0)) nnvolume :=
    (intOnIic 1).mpr (integrableOn_const (by simp))
  have hw_ito : ∀ᵐ ω ∂stdWienerInfinitePi, ∀ t ≤ (1 : ℝ≥0),
      wX t ω = wX 0 ω + wH.localItoIntegral 1 t ω + ∫ _ in Iic t, (1 : ℝ) ∂nnvolume := by
    filter_upwards [wH.localItoIntegral_one_indist (.of_forall continuous_gluedWienerProcess)]
      with ω h1 t _
    have hI : ∫ _ in Iic t, (1 : ℝ) ∂nnvolume = (t : ℝ) := by
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, setIntegral_const]
      simp [measureReal_def, nnvolume_Ioc]
    dsimp only [wX]; rw [gluedWienerProcess_zero, NNReal.coe_zero, add_zero, zero_add, h1 t, hI]
  have hwf1 : ContDiff ℝ 1 wf :=
    contDiff_one_affineExtendLeft (contDiff_pwTestQuad.of_le (by norm_num)).contDiffOn
  have hwf2 : ∀ x ∉ (({0} : Finset ℝ) : Set ℝ), ContDiffAt ℝ 2 wf x := fun x hx ↦
    (lt_or_gt_of_ne fun h ↦ hx (by simp [h])).elim contDiffAt_two_affineExtendLeft_of_lt
      fun h ↦ contDiffAt_two_affineExtendLeft_of_gt h contDiff_pwTestQuad.contDiffAt
  have hwf2_not : ¬ ContDiffAt ℝ 2 wf 0 := fun h2 ↦ by
    have hcont := (((h2.derivWithin (m := 1) le_rfl).derivWithin (m := 0) le_rfl).continuousAt)
    have ht_gt : Tendsto (deriv (deriv wf)) (𝓝[>] 0) (𝓝 2) :=
      tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦ by
        rw [deriv_deriv_affineExtendLeft_of_gt pwTestQuad hx, deriv_deriv_pwTestQuad])
    have ht_lt : Tendsto (deriv (deriv wf)) (𝓝[<] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun x (hx : x < 0) ↦
        (deriv_deriv_affineExtendLeft_of_lt pwTestQuad hx).symm)
    have h02 := (tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) ht_gt).symm.trans
      (tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) ht_lt)
    norm_num at h02
  have hwf2_bdd : ∀ M : ℝ, ∃ B : ℝ, ∀ x ∈ Icc (-M) M, x ∉ (({0} : Finset ℝ) : Set ℝ) →
      |deriv (deriv wf) x| ≤ B := fun _ ↦ ⟨2, fun x _ hx ↦ by
    rcases lt_or_gt_of_ne fun h : x = 0 ↦ hx (by simp [h]) with hlt | hgt
    · rw [deriv_deriv_affineExtendLeft_of_lt pwTestQuad hlt, abs_zero]; norm_num
    · rw [deriv_deriv_affineExtendLeft_of_gt pwTestQuad hgt, deriv_deriv_pwTestQuad]; norm_num⟩
  exact ⟨wΩ, inferInstance, stdWienerInfinitePi, inferInstance, wℱ, gluedWienerProcess, wX, wD,
    wR, 1, 1, 1, wf, {0}, 1, wH, fun _ ↦ monotone_stepHalf, fun _ ↦ isCadlag_stepHalf,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun g : wΩ ↦ g 0 0) h)⟩,
    continuous_gluedWienerProcess, hwX_cont, hwR_sa, hwR_cad, fun _ ↦ stronglyMeasurable_const,
    hwr_int, hw_σ, hw_b, fun _ _ ↦ rfl, hw_ito, hwf1, hwf2, hwf2_bdd, hwf2_not,
    wH.discounted_ito_formula_piecewise_contDiff_sub_monotoneCadlag
      (.of_forall continuous_gluedWienerProcess) hwf1 {0} hwf2 hwf2_bdd (.of_forall hwX_cont)
      (fun _ ↦ monotone_stepHalf) (fun _ ↦ isCadlag_stepHalf) hwR_sa hwR_cad
      (fun _ ↦ stronglyMeasurable_const) hwr_int hw_σ (.of_forall hw_b)
      (.of_forall fun _ _ _ ↦ rfl) hw_ito⟩

end Witness
end
end
