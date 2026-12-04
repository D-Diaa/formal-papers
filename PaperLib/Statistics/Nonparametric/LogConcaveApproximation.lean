module

public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import PaperLib.Statistics.Nonparametric.PiecewiseAffineDensity

import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Piecewise-Affine Total-Variation Approximation of Log-Concave Probability Densities

Universal `O((1 + log t)² / t²)` total-variation approximation of arbitrary univariate log-concave
probability densities on `ℝ` by `t`-piecewise-affine probability densities for every `t ≥ 3`
(Chan–Diakonikolas–Servedio–Sun 2014, Lemma 27), proved constructively under standard Lean axioms,
together with boundedness of univariate log-concave densities on the interior of their support and
the standard exponential density witness demonstrating strict separation between log-concave and
piecewise-affine density classes.

## Main declarations

- `PaperLib.MeasureTheory.IsLogConcaveDensity.bddAbove_image_interior_support`: every univariate
  log-concave probability density `f : ℝ → ℝ` has nonempty interior support and is bounded above on
  `interior (Function.support f)`.
- `PaperLib.MeasureTheory.exists_isPiecewiseAffineDensity_probTvDist_le`: there exists an absolute
  constant `C > 0` such that for every log-concave probability density `f : ℝ → ℝ` and every
  `t ≥ 3`, there exists a `t`-piecewise-affine probability density `g : ℝ → ℝ` with
  `probTvDist P_f P_g ≤ C * (1 + Real.log t) ^ 2 / t ^ 2`.
- `PaperLib.MeasureTheory.isLogConcaveDensity_exp_Ioi`,
  `PaperLib.MeasureTheory.not_isPiecewiseAffineFunction_exp_Ioi`,
  `PaperLib.MeasureTheory.not_isPiecewiseAffineDensity_exp_Ioi`: the standard exponential density
  `(Ioi 0).indicator (fun x ↦ Real.exp (-x))` is a univariate log-concave probability density that
  is not `t`-piecewise-affine for any `t : ℕ`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right h (mul_nonneg zero_le_two hpos.le)
  rw [show (-(1 / 2 : ℝ) + 1) * (2 * Real.exp (1 / 2)) = Real.exp (1 / 2) by ring,
    show Real.exp (-(1 / 2 : ℝ)) * (2 * Real.exp (1 / 2)) =
      2 * (Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2)) by ring,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  calc Real.exp 1
    _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; norm_num
    _ ≤ 2 * 2 := mul_le_mul exp_half_le_two exp_half_le_two (Real.exp_pos _).le zero_le_two
    _ = 4 := by norm_num

private lemma setIntegral_Ioo_split_two {F : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hint : IntegrableOn F (Icc a c) volume) :
    ∫ x in Ioo a c, F x = (∫ x in Ioo a b, F x) + ∫ x in Ioo b c, F x := by
  have hi1 : IntervalIntegrable F volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hbc))
  have hi2 : IntervalIntegrable F volume b c := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbc]
    exact hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hab le_rfl))
  have hsum := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  rwa [intervalIntegral.integral_of_le (hab.trans hbc), integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hbc, integral_Ioc_eq_integral_Ioo] at hsum

/-! ### Boundedness, tail truncation, normalization, and main TV bound -/

private lemma bddAbove_image_open_support {f₁ : ℝ → ℝ} (hlc : IsLogConcaveDensity f₁)
    (hI_open : IsOpen (Function.support f₁)) :
    (Function.support f₁).Nonempty ∧ BddAbove (f₁ '' Function.support f₁) := by
  set I := Function.support f₁
  have hprob := hlc.isProbabilityDensity
  have hf₁_pos : ∀ x ∈ I, 0 < f₁ x := fun x hx ↦
    lt_of_le_of_ne (hprob.nonneg x) (Ne.symm (Function.mem_support.mp hx))
  have hI_ne : I.Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    have h0 : f₁ = 0 := funext fun x ↦
      Function.notMem_support.mp fun hx ↦ Set.notMem_empty x (hempty ▸ hx)
    linarith [hprob.integral_eq_one, show ∫ x, f₁ x = 0 by rw [h0]; simp]
  obtain ⟨x₀, hx₀⟩ := hI_ne
  obtain ⟨a, b, hx₀ab, habI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI_open.mem_nhds hx₀)
  let u₀ := x₀
  let v₀ := (x₀ + b) / 2
  have huv₀ : u₀ < v₀ := by dsimp [u₀, v₀]; linarith [hx₀ab.2]
  have hv₀I : v₀ ∈ I := habI ⟨by dsimp [v₀]; linarith [hx₀ab.1, hx₀ab.2],
    by dsimp [v₀]; linarith [hx₀ab.2]⟩
  let c₀ := min (f₁ u₀) (f₁ v₀)
  have hc₀_pos : 0 < c₀ := lt_min (hf₁_pos u₀ hx₀) (hf₁_pos v₀ hv₀I)
  obtain ⟨_, hconc⟩ := (isLogConcaveDensity_iff_concaveOn_log.mp hlc).2
  refine ⟨⟨x₀, hx₀⟩, ⟨max c₀ ((16 / (v₀ - u₀) ^ 2) / c₀), ?_⟩⟩
  rintro _ ⟨y, hyI, rfl⟩
  by_cases hyc : f₁ y ≤ c₀
  · exact hyc.trans (le_max_left _ _)
  · push Not at hyc
    refine le_trans ?_ (le_max_right _ _)
    let w := if y ≤ (u₀ + v₀) / 2 then v₀ else u₀
    have hwI : w ∈ I := by dsimp [w]; split_ifs <;> assumption
    have hcw : c₀ ≤ f₁ w := by
      dsimp [w, c₀]; split_ifs <;> [exact min_le_right _ _; exact min_le_left _ _]
    have hw_dist : (v₀ - u₀) / 2 ≤ |w - y| := by
      dsimp [w]; split_ifs with h
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    have hw_pos : 0 < |w - y| := (div_pos (sub_pos.mpr huv₀) zero_lt_two).trans_le hw_dist
    let p := min y ((y + w) / 2)
    let q := max y ((y + w) / 2)
    have hpq_len : (v₀ - u₀) / 4 ≤ q - p := by
      have heq : q - p = |w - y| / 2 := by
        dsimp [p, q]; rcases le_or_gt y w with hyw | hwy
        · rw [min_eq_left (by linarith), max_eq_right (by linarith),
            abs_of_nonneg (by linarith)]
          ring
        · rw [min_eq_right (by linarith), max_eq_left (by linarith),
            abs_of_neg (by linarith)]
          ring
      linarith
    let r := Real.exp ((1 / 2 : ℝ) * Real.log (f₁ y) + (1 / 2 : ℝ) * Real.log c₀)
    have hr_pos : 0 < r := Real.exp_pos _
    have hpt_ge : ∀ z ∈ Icc p q, r ≤ f₁ z := fun z hz ↦ by
      let θ := |z - y| / |w - y|
      have hθ_nn : 0 ≤ θ := div_nonneg (abs_nonneg _) hw_pos.le
      have hwy_ne : w ≠ y := fun h ↦ by
        rw [h, sub_self, abs_zero] at hw_pos; exact lt_irrefl 0 hw_pos
      have hθ_half : θ ≤ 1 / 2 ∧ (1 - θ) * y + θ * w = z := by
        dsimp [θ, p, q] at hz ⊢
        rcases lt_or_gt_of_ne hwy_ne with hwy | hyw
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hz
          have hwy_sub : w - y < 0 := sub_neg.mpr hwy
          rw [abs_of_nonpos (by linarith [hz.2]), abs_of_neg hwy_sub]
          refine ⟨(div_le_iff₀ (neg_pos.mpr hwy_sub)).mpr (by linarith [hz.1]), ?_⟩
          field_simp [(neg_pos.mpr hwy_sub).ne']; ring
        · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hz
          have hyw_sub : 0 < w - y := sub_pos.mpr hyw
          rw [abs_of_nonneg (by linarith [hz.1]), abs_of_pos hyw_sub]
          refine ⟨(div_le_iff₀ hyw_sub).mpr (by linarith [hz.2]), ?_⟩
          field_simp [hyw_sub.ne']; ring
      have hz_eq : (1 - θ) • y + θ • w = z := by simpa [smul_eq_mul] using hθ_half.2
      have hzI : z ∈ I :=
        hz_eq ▸ hconc.1 hyI hwI (by linarith [hθ_half.1]) hθ_nn (sub_add_cancel 1 θ)
      have hc := hconc.2 hyI hwI (by linarith [hθ_half.1]) hθ_nn (sub_add_cancel 1 θ)
      rw [hz_eq] at hc; simp only [Function.comp_apply, smul_eq_mul] at hc
      have hlog_cw : Real.log c₀ ≤ Real.log (f₁ w) := Real.log_le_log hc₀_pos hcw
      have hlog_cy : Real.log c₀ ≤ Real.log (f₁ y) := Real.log_le_log hc₀_pos hyc.le
      have h1 : (1 / 2 : ℝ) * Real.log (f₁ y) + (1 / 2 : ℝ) * Real.log c₀ ≤ Real.log (f₁ z) := by
        have hmul1 := mul_le_mul_of_nonneg_left hlog_cw hθ_nn
        have hmul2 := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hlog_cy)
          (show 0 ≤ 1 / 2 - θ by linarith [hθ_half.1])
        linarith [show (1 / 2 - θ) * (Real.log (f₁ y) - Real.log c₀) =
          (1 - θ) * Real.log (f₁ y) + θ * Real.log c₀ -
            ((1 / 2 : ℝ) * Real.log (f₁ y) + (1 / 2 : ℝ) * Real.log c₀) by ring]
      simpa [r, Real.exp_log (hf₁_pos z hzI)] using Real.exp_le_exp.mpr h1
    have hint_le : ((v₀ - u₀) / 4) * r ≤ 1 := by
      have h1 : ∫ _z in Icc p q, r ≤ ∫ z in Icc p q, f₁ z :=
        setIntegral_mono_on (integrableOn_const (by simp)) hprob.integrable.integrableOn
          measurableSet_Icc hpt_ge
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [sub_pos.mpr huv₀]),
        smul_eq_mul] at h1
      exact (mul_le_mul_of_nonneg_right hpq_len hr_pos.le).trans
        (h1.trans ((setIntegral_le_integral hprob.integrable
          (Filter.Eventually.of_forall hprob.nonneg)).trans_eq hprob.integral_eq_one))
    have hr_le : r ≤ 4 / (v₀ - u₀) := by
      rw [le_div_iff₀ (sub_pos.mpr huv₀)]; linarith
    have hr_sq : r ^ 2 = f₁ y * c₀ := by
      dsimp [r]; rw [sq, ← Real.exp_add,
        show (1 / 2 : ℝ) * Real.log (f₁ y) + (1 / 2 : ℝ) * Real.log c₀ +
          ((1 / 2 : ℝ) * Real.log (f₁ y) + (1 / 2 : ℝ) * Real.log c₀) =
          Real.log (f₁ y) + Real.log c₀ by ring,
        Real.exp_add, Real.exp_log (hc₀_pos.trans hyc), Real.exp_log hc₀_pos]
    have hsq_le : f₁ y * c₀ ≤ 16 / (v₀ - u₀) ^ 2 := by
      rw [← hr_sq]
      calc r ^ 2 ≤ (4 / (v₀ - u₀)) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le 2
        _ = 16 / (v₀ - u₀) ^ 2 := by rw [div_pow]; norm_num
    exact (le_div_iff₀ hc₀_pos).mpr hsq_le

/-- Every univariate log-concave probability density `f : ℝ → ℝ` has nonempty interior support
and is bounded above on `interior (Function.support f)`. -/
theorem IsLogConcaveDensity.bddAbove_image_interior_support {f : ℝ → ℝ}
    (hlc : IsLogConcaveDensity f) :
    (interior (Function.support f)).Nonempty ∧
      BddAbove (f '' interior (Function.support f)) := by
  set I := interior (Function.support f)
  let f₁ : ℝ → ℝ := I.indicator f
  have hlc₁ : IsLogConcaveDensity f₁ := hlc.indicator_interior_support
  have hsupp₁ : Function.support f₁ = I := by
    ext x
    by_cases hx : x ∈ I
    · simp [f₁, hx, Function.mem_support.mp (interior_subset hx)]
    · simp [f₁, hx]
  obtain ⟨hne, M, hM⟩ := bddAbove_image_open_support hlc₁ (hsupp₁ ▸ isOpen_interior)
  refine ⟨by rwa [← hsupp₁], M, ?_⟩
  rintro _ ⟨x, hxI, rfl⟩
  have hle := hM ⟨x, hsupp₁.symm ▸ hxI, rfl⟩
  rwa [show f₁ x = f x from indicator_of_mem hxI f] at hle

private lemma exists_right_core_of_isLogConcaveDensity {f₁ : ℝ → ℝ}
    (hlc : IsLogConcaveDensity f₁) (hI_open : IsOpen (Function.support f₁))
    {M x₀ : ℝ} (hM_pos : 0 < M) (hM_le : ∀ x ∈ Function.support f₁, f₁ x ≤ M)
    (hx₀I : x₀ ∈ Function.support f₁) (hx₀_ge : M / 2 ≤ f₁ x₀) {t : ℕ} (ht : 128 ≤ t) :
    let H := 2 * Real.log (t : ℝ) + Real.log 2
    ∃ B ∈ Function.support f₁, x₀ < B ∧
      M * (B - x₀) ≤ 2 * Real.exp 1 * (H + 1) ∧
      -Real.log (f₁ B) ≤ -Real.log M + H ∧
      ∫ x in Ioi B, f₁ x ≤ (2 * Real.exp 1 * (H + 1) + 10) / (t : ℝ) ^ 2 := by
  intro H
  set I := Function.support f₁
  have hprob := hlc.isProbabilityDensity
  have hf₁_pos : ∀ x ∈ I, 0 < f₁ x := fun x hx ↦
    lt_of_le_of_ne (hprob.nonneg x) (Ne.symm (Function.mem_support.mp hx))
  have hf₁_all_le : ∀ x, f₁ x ≤ M := fun x ↦ by
    by_cases hx : x ∈ I
    · exact hM_le x hx
    · rw [Function.notMem_support.mp hx]; exact hM_pos.le
  obtain ⟨hI_conv, hconc⟩ := (isLogConcaveDensity_iff_concaveOn_log.mp hlc).2
  let φ : ℝ → ℝ := fun x ↦ -Real.log (f₁ x)
  have hφ_conv : ConvexOn ℝ I φ := hconc.neg
  have hf₁_cont : ContinuousOn f₁ I := by
    simpa [I, hI_open.interior_eq] using hlc.continuousOn_interior_support
  have hφ_cont : ContinuousOn φ I := (hf₁_cont.log fun x hx ↦ (hf₁_pos x hx).ne').neg
  have hφ_lb : ∀ x ∈ I, -Real.log M ≤ φ x := fun x hx ↦
    neg_le_neg (Real.log_le_log (hf₁_pos x hx) (hM_le x hx))
  have hφ_x₀ : φ x₀ ≤ -Real.log M + Real.log 2 := by
    have h1 := Real.log_le_log (half_pos hM_pos) hx₀_ge
    rw [Real.log_div hM_pos.ne' two_ne_zero] at h1
    dsimp [φ]; linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hlogt_ge : 2 ≤ Real.log (t : ℝ) := by
    rw [Real.le_log_iff_exp_le ht_pos]
    have he2 : Real.exp 2 ≤ 16 := by
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 4 * 4 := mul_le_mul exp_one_le_four exp_one_le_four (Real.exp_pos 1).le (by norm_num)
        _ = 16 := by norm_num
    have ht128 : (128 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
    linarith
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hH_pos : 0 < H := by dsimp [H]; linarith
  let S : Set ℝ := {x ∈ I | x₀ ≤ x ∧ φ x ≤ -Real.log M + H}
  have hx₀S : x₀ ∈ S := ⟨hx₀I, le_rfl, by dsimp [H]; linarith⟩
  have hS_width : ∀ y ∈ S, M * (y - x₀) ≤ 2 * Real.exp 1 * (H + 1) := by
    intro y ⟨hyI, hx₀y, hφy⟩
    rcases hx₀y.eq_or_lt with rfl | hxy
    · rw [sub_self, mul_zero]; positivity
    · let len := (y - x₀) / (H + 1)
      have hlen_pos : 0 < len := div_pos (sub_pos.mpr hxy) (by linarith)
      have hpt : ∀ x ∈ Icc x₀ (x₀ + len), M / (2 * Real.exp 1) ≤ f₁ x := fun x hx ↦ by
        let θ := (x - x₀) / (y - x₀)
        have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hxy).le
        have hθ_le : θ ≤ 1 / (H + 1) := by
          have hx2 : x ≤ x₀ + (y - x₀) / (H + 1) := hx.2
          dsimp [θ]
          rw [div_le_iff₀ (sub_pos.mpr hxy), one_div_mul_eq_div]
          linarith
        have hθ1 : θ ≤ 1 := hθ_le.trans (div_le_one_of_le₀ (by linarith) (by linarith))
        have hx_eq : (1 - θ) • x₀ + θ • y = x := by
          simp only [smul_eq_mul, θ]; field_simp [(sub_pos.mpr hxy).ne']; ring
        have hxI : x ∈ I :=
          hx_eq ▸ hI_conv hx₀I hyI (sub_nonneg.mpr hθ1) hθ_nn (sub_add_cancel 1 θ)
        have hc := hφ_conv.2 hx₀I hyI (sub_nonneg.mpr hθ1) hθ_nn (sub_add_cancel 1 θ)
        rw [hx_eq] at hc; simp only [smul_eq_mul] at hc
        have hdiff_le : φ y - φ x₀ ≤ H + 1 := by linarith [hφ_lb x₀ hx₀I]
        have hθ_prod : θ * (φ y - φ x₀) ≤ 1 := by
          rcases le_or_gt (φ y - φ x₀) 0 with hnp | hp
          · exact (mul_nonpos_of_nonneg_of_nonpos hθ_nn hnp).trans zero_le_one
          · calc θ * (φ y - φ x₀)
              _ ≤ (1 / (H + 1)) * (H + 1) := mul_le_mul hθ_le hdiff_le hp.le (by positivity)
              _ = 1 := one_div_mul_cancel (by linarith)
        have hφx_le : φ x ≤ -Real.log M + Real.log 2 + 1 := by
          linarith [show (1 - θ) * φ x₀ + θ * φ y = φ x₀ + θ * (φ y - φ x₀) by ring]
        have hexp := Real.exp_le_exp.mpr (neg_le_neg hφx_le)
        rw [show -(-Real.log M + Real.log 2 + 1) = Real.log M - Real.log 2 - 1 by ring,
          sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hM_pos,
          Real.exp_neg, Real.exp_log zero_lt_two, Real.exp_neg,
          show -φ x = Real.log (f₁ x) by dsimp [φ]; ring, Real.exp_log (hf₁_pos x hxI)] at hexp
        have hdiv : M / (2 * Real.exp 1) = M * 2⁻¹ * (Real.exp 1)⁻¹ := by
          field_simp [(Real.exp_pos 1).ne']
        exact hdiv.trans_le hexp
      have h1 : ∫ _x in Icc x₀ (x₀ + len), M / (2 * Real.exp 1) ≤
          ∫ x in Icc x₀ (x₀ + len), f₁ x :=
        setIntegral_mono_on (integrableOn_const (by simp)) hprob.integrable.integrableOn
          measurableSet_Icc hpt
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left,
        smul_eq_mul] at h1
      have h2 : len * (M / (2 * Real.exp 1)) ≤ 1 :=
        h1.trans ((setIntegral_le_integral hprob.integrable
          (Filter.Eventually.of_forall hprob.nonneg)).trans_eq hprob.integral_eq_one)
      dsimp [len] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Real.exp 1 * (H + 1) by positivity)
      have hid : 2 * Real.exp 1 * (H + 1) * ((y - x₀) / (H + 1) * (M / (2 * Real.exp 1))) =
          M * (y - x₀) := by
        field_simp [(by positivity : H + 1 ≠ 0), (Real.exp_pos 1).ne']
      linarith
  have hS_bdd : BddAbove S := ⟨x₀ + 2 * Real.exp 1 * (H + 1) / M, fun y hy ↦ by
    have hw : y - x₀ ≤ 2 * Real.exp 1 * (H + 1) / M :=
      (le_div_iff₀ hM_pos).mpr (by rw [mul_comm]; exact hS_width y hy)
    linarith⟩
  let R := sSup S
  have hx₀R : x₀ < R := by
    have hlt : φ x₀ < -Real.log M + H := by dsimp [H]; linarith
    have hc : ContinuousAt φ x₀ := (hφ_cont x₀ hx₀I).continuousAt (hI_open.mem_nhds hx₀I)
    obtain ⟨a, b, hxab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (Filter.inter_mem (hI_open.mem_nhds hx₀I)
        (hc.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)))
    let y₁ := (x₀ + b) / 2
    have hy₁ : y₁ ∈ Ioo a b := ⟨by dsimp [y₁]; linarith [hxab.1, hxab.2],
      by dsimp [y₁]; linarith [hxab.2]⟩
    have hy₁S : y₁ ∈ S := ⟨(hab hy₁).1, by dsimp [y₁]; linarith [hxab.2], (hab hy₁).2.le⟩
    exact (by dsimp [y₁]; linarith [hxab.2] : x₀ < y₁).trans_le (le_csSup hS_bdd hy₁S)
  have hR_width : M * (R - x₀) ≤ 2 * Real.exp 1 * (H + 1) := by
    have hle : R ≤ x₀ + 2 * Real.exp 1 * (H + 1) / M :=
      csSup_le ⟨x₀, hx₀S⟩ fun y hy ↦ by
        have hw : y - x₀ ≤ 2 * Real.exp 1 * (H + 1) / M :=
          (le_div_iff₀ hM_pos).mpr (by rw [mul_comm]; exact hS_width y hy)
        linarith
    have hsub : R - x₀ ≤ 2 * Real.exp 1 * (H + 1) / M := by linarith
    calc M * (R - x₀) ≤ M * (2 * Real.exp 1 * (H + 1) / M) :=
        mul_le_mul_of_nonneg_left hsub hM_pos.le
      _ = 2 * Real.exp 1 * (H + 1) := mul_div_cancel₀ _ hM_pos.ne'
  have htail_R : ∫ x in Ioi R, f₁ x ≤ 10 / (t : ℝ) ^ 2 := by
    by_cases hex : ∃ z ∈ I, R < z
    · obtain ⟨z, hzI, hRz⟩ := hex
      have hRI : R ∈ I := by
        let θ := (R - x₀) / (z - x₀)
        have hzx₀ : 0 < z - x₀ := by linarith
        have hθ0 : 0 ≤ θ := div_nonneg (sub_pos.mpr hx₀R).le hzx₀.le
        have hθ1 : θ ≤ 1 := (div_le_one hzx₀).mpr (by linarith)
        have heq : (1 - θ) • x₀ + θ • z = R := by
          simp only [smul_eq_mul, θ]; field_simp [hzx₀.ne']; ring
        exact heq ▸ hI_conv hx₀I hzI (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
      have hφR_ge : -Real.log M + H ≤ φ R := by
        by_contra hlt; push Not at hlt
        have hc : ContinuousAt φ R := (hφ_cont R hRI).continuousAt (hI_open.mem_nhds hRI)
        obtain ⟨a, b, hRab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
          (Filter.inter_mem (hI_open.mem_nhds hRI)
            (hc.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)))
        let r := (R + b) / 2
        have hr_ab : r ∈ Ioo a b := ⟨by dsimp [r]; linarith [hRab.1, hRab.2],
          by dsimp [r]; linarith [hRab.2]⟩
        have hrS : r ∈ S := ⟨(hab hr_ab).1, by dsimp [r]; linarith [hx₀R, hRab.2],
          (hab hr_ab).2.le⟩
        linarith [le_csSup hS_bdd hrS, show R < r by dsimp [r]; linarith [hRab.2]]
      let c := 2 * Real.log (t : ℝ) / (R - x₀)
      have hc_pos : 0 < c := div_pos (by linarith) (sub_pos.mpr hx₀R)
      have hpt_tail : ∀ x ∈ Ioi R,
          f₁ x ≤ (M / (2 * (t : ℝ) ^ 2)) * Real.exp (-c * (x - R)) := fun x hxR ↦ by
        by_cases hxI : x ∈ I
        · have hsl := hφ_conv.slope_mono_adjacent hx₀I hxI hx₀R hxR
          have hnum : 2 * Real.log (t : ℝ) ≤ φ R - φ x₀ := by dsimp [H] at hφR_ge; linarith
          have hc_le : c ≤ (φ x - φ R) / (x - R) :=
            (div_le_div_of_nonneg_right hnum (sub_pos.mpr hx₀R).le).trans hsl
          have hmul := (le_div_iff₀ (sub_pos.mpr hxR)).mp hc_le
          have hφx_ge : -Real.log M + H + c * (x - R) ≤ φ x := by linarith
          have hexp := Real.exp_le_exp.mpr (neg_le_neg hφx_ge)
          rw [show -φ x = Real.log (f₁ x) by dsimp [φ]; ring, Real.exp_log (hf₁_pos x hxI),
            show -(-Real.log M + H + c * (x - R)) =
              (Real.log M - 2 * Real.log (t : ℝ) - Real.log 2) + (-c * (x - R)) by
                dsimp [H]; ring,
            Real.exp_add, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add,
            Real.exp_log hM_pos, Real.exp_neg,
            show 2 * Real.log (t : ℝ) = Real.log ((t : ℝ) ^ 2) by
              rw [Real.log_pow]; push_cast; rfl,
            Real.exp_log (pow_pos ht_pos 2), Real.exp_neg, Real.exp_log zero_lt_two] at hexp
          have hdiv : M * ((t : ℝ) ^ 2)⁻¹ * 2⁻¹ = M / (2 * (t : ℝ) ^ 2) := by
            field_simp [ht_pos.ne']
          rw [hdiv] at hexp
          exact hexp
        · rw [Function.notMem_support.mp hxI]; positivity
      have hint_exp : IntegrableOn (fun x ↦ (M / (2 * (t : ℝ) ^ 2)) * Real.exp (-c * (x - R)))
          (Ioi R) volume := by
        have heq : (fun x ↦ (M / (2 * (t : ℝ) ^ 2)) * Real.exp (-c * (x - R))) =
            fun x ↦ ((M / (2 * (t : ℝ) ^ 2)) * Real.exp (c * R)) * Real.exp (-c * x) := by
          ext x; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [heq]
        exact (integrableOn_exp_mul_Ioi (by linarith : -c < 0) R).const_mul _
      have hint_val : ∫ x in Ioi R, (M / (2 * (t : ℝ) ^ 2)) * Real.exp (-c * (x - R)) =
          M * (R - x₀) / (4 * Real.log (t : ℝ) * (t : ℝ) ^ 2) := by
        have heq : (fun x ↦ (M / (2 * (t : ℝ) ^ 2)) * Real.exp (-c * (x - R))) =
            fun x ↦ ((M / (2 * (t : ℝ) ^ 2)) * Real.exp (c * R)) * Real.exp (-c * x) := by
          ext x; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [heq, integral_const_mul, integral_exp_mul_Ioi (by linarith : -c < 0) R]
        have hexp0 : Real.exp (c * R) * Real.exp (-c * R) = 1 := by
          rw [← Real.exp_add]; simp
        calc (M / (2 * (t : ℝ) ^ 2) * Real.exp (c * R)) * (-Real.exp (-c * R) / -c)
          _ = (M / (2 * (t : ℝ) ^ 2)) * (Real.exp (c * R) * Real.exp (-c * R)) / c := by
            field_simp [hc_pos.ne']
          _ = (M / (2 * (t : ℝ) ^ 2)) / c := by rw [hexp0, mul_one]
          _ = M * (R - x₀) / (4 * Real.log (t : ℝ) * (t : ℝ) ^ 2) := by
            dsimp [c]
            field_simp [ht_pos.ne', (sub_pos.mpr hx₀R).ne', (by linarith : Real.log (t : ℝ) ≠ 0)]
            ring
      calc ∫ x in Ioi R, f₁ x
        _ ≤ ∫ x in Ioi R, (M / (2 * (t : ℝ) ^ 2)) * Real.exp (-c * (x - R)) :=
          setIntegral_mono_on hprob.integrable.integrableOn hint_exp measurableSet_Ioi hpt_tail
        _ = M * (R - x₀) / (4 * Real.log (t : ℝ) * (t : ℝ) ^ 2) := hint_val
        _ ≤ 10 / (t : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hMR : M * (R - x₀) ≤ 40 * Real.log (t : ℝ) := by
            have hH1 : H + 1 ≤ 3 * Real.log (t : ℝ) := by dsimp [H]; linarith
            have he4 := exp_one_le_four
            calc M * (R - x₀) ≤ 2 * Real.exp 1 * (H + 1) := hR_width
              _ ≤ 8 * (3 * Real.log (t : ℝ)) :=
                mul_le_mul (by linarith) hH1 (by positivity) (by norm_num)
              _ ≤ 40 * Real.log (t : ℝ) := by linarith
          calc M * (R - x₀) * (t : ℝ) ^ 2
            _ ≤ (40 * Real.log (t : ℝ)) * (t : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hMR (sq_nonneg _)
            _ = 10 * (4 * Real.log (t : ℝ) * (t : ℝ) ^ 2) := by ring
    · push Not at hex
      have h0 : ∫ x in Ioi R, f₁ x = 0 := by
        refine (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
          Function.notMem_support.mp fun hxI ↦ (hex x hxI).not_gt hx).trans ?_
        simp
      rw [h0]; positivity
  let B := R - (R - x₀) / (t : ℝ) ^ 2
  have ht2_gt1 : (1 : ℝ) < (t : ℝ) ^ 2 := by
    have ht128 : (128 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
    calc (1 : ℝ) < 128 ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) ht128 2
  have hx₀B : x₀ < B := by
    dsimp [B]; linarith [div_lt_self (sub_pos.mpr hx₀R) ht2_gt1]
  have hBR : B < R := by
    dsimp [B]; linarith [div_pos (sub_pos.mpr hx₀R) (zero_lt_one.trans ht2_gt1)]
  have hSne : S.Nonempty := ⟨x₀, hx₀S⟩
  obtain ⟨y, hyS, hBy⟩ := exists_lt_of_lt_csSup hSne hBR
  let θB := (B - x₀) / (y - x₀)
  have hyx₀ : 0 < y - x₀ := sub_pos.mpr (hx₀B.trans hBy)
  have hθB0 : 0 ≤ θB := div_nonneg (sub_pos.mpr hx₀B).le hyx₀.le
  have hθB1 : θB ≤ 1 := (div_le_one hyx₀).mpr (by linarith)
  have hB_eq : (1 - θB) • x₀ + θB • y = B := by
    simp only [smul_eq_mul, θB]; field_simp [hyx₀.ne']; ring
  have hBI : B ∈ I :=
    hB_eq ▸ hI_conv hx₀I hyS.1 (sub_nonneg.mpr hθB1) hθB0 (sub_add_cancel 1 θB)
  have hφB : φ B ≤ -Real.log M + H := by
    have hc := hφ_conv.2 hx₀I hyS.1 (sub_nonneg.mpr hθB1) hθB0 (sub_add_cancel 1 θB)
    rw [hB_eq] at hc; simp only [smul_eq_mul] at hc
    have h1 := mul_le_mul_of_nonneg_left hx₀S.2.2 (sub_nonneg.mpr hθB1)
    have h2 := mul_le_mul_of_nonneg_left hyS.2.2 hθB0
    linarith [show (1 - θB) * (-Real.log M + H) + θB * (-Real.log M + H) =
      -Real.log M + H by ring]
  have hB_width : M * (B - x₀) ≤ 2 * Real.exp 1 * (H + 1) :=
    (mul_le_mul_of_nonneg_left (by linarith) hM_pos.le).trans hR_width
  have hB_tail : ∫ x in Ioi B, f₁ x ≤ (2 * Real.exp 1 * (H + 1) + 10) / (t : ℝ) ^ 2 := by
    rw [← Ioc_union_Ioi_eq_Ioi hBR.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hprob.integrable.integrableOn hprob.integrable.integrableOn]
    have hsliver : ∫ x in Ioc B R, f₁ x ≤ 2 * Real.exp 1 * (H + 1) / (t : ℝ) ^ 2 := by
      calc ∫ x in Ioc B R, f₁ x
        _ ≤ ∫ _x in Ioc B R, M := setIntegral_mono_on hprob.integrable.integrableOn
            (integrableOn_const (by simp)) measurableSet_Ioc fun x _ ↦ hf₁_all_le x
        _ = M * (R - B) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hBR.le, smul_eq_mul, mul_comm]
        _ = M * (R - x₀) / (t : ℝ) ^ 2 := by dsimp [B]; ring
        _ ≤ 2 * Real.exp 1 * (H + 1) / (t : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hR_width (sq_nonneg _)
    linarith [show 2 * Real.exp 1 * (H + 1) / (t : ℝ) ^ 2 + 10 / (t : ℝ) ^ 2 =
      (2 * Real.exp 1 * (H + 1) + 10) / (t : ℝ) ^ 2 by ring]
  exact ⟨B, hBI, hx₀B, hB_width, hφB, hB_tail⟩

private lemma three_mul_le_four_pow : ∀ n : ℕ, 3 * (n : ℝ) ≤ (4 : ℝ) ^ n
  | 0 => by norm_num
  | k + 1 => by
    have hk1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have ih := three_mul_le_four_pow k
    push_cast; rw [pow_succ]; linarith

private lemma exists_one_sided_pwl_approx {f₁ : ℝ → ℝ} (hlc : IsLogConcaveDensity f₁)
    (hI_open : IsOpen (Function.support f₁)) {M x_star B H : ℝ} {t n m : ℕ}
    (hM_pos : 0 < M) (hM_le : ∀ x ∈ Function.support f₁, f₁ x ≤ M)
    (hxB : x_star ≤ B) (hsub_xB : Icc x_star B ⊆ Function.support f₁)
    (hM₀_ge : M / 2 ≤ f₁ x_star) (hφB : -Real.log (f₁ B) ≤ -Real.log M + H)
    (hmin_xB : ∀ x ∈ Icc x_star B, -Real.log (f₁ x_star) ≤ -Real.log (f₁ x))
    (hMB : M * (B - x_star) ≤ 4 * Real.exp 1 * (H + 1)) (hH_pos : 0 < H)
    (ht1 : 1 ≤ t) (hn4 : 4 ≤ n) (ht_le : (t : ℝ) ≤ (4 : ℝ) ^ n)
    (hH_le : H + 1 ≤ 3 * (n : ℝ)) (hm : 3 ≤ m) :
    ∃ g_R : ℝ → ℝ,
      IsPiecewiseAffineFunction (26 * n * m + 1) g_R ∧
      (∀ x, 0 ≤ g_R x) ∧
      (∀ x, x ∉ Ioo x_star B → g_R x = 0) ∧
      Integrable g_R volume ∧
      ∫ x in Ioo x_star B, |f₁ x - g_R x| ≤
        6 * Real.exp 1 / (m : ℝ) ^ 2 + 2 / (t : ℝ) ^ 2 := by
  have hprob := hlc.isProbabilityDensity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  let δ := 1 / (M * (t : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  by_cases hshort : B - x_star ≤ 2 * δ
  · refine ⟨fun _ ↦ 0, IsPiecewiseAffineFunction.zero.mono (by omega), fun _ ↦ le_rfl,
      fun _ _ ↦ rfl, integrable_zero _ _ _, ?_⟩
    have h1 : ∫ x in Ioo x_star B, |f₁ x - 0| ≤ ∫ _x in Ioo x_star B, M := by
      refine setIntegral_mono_on (hprob.integrable.sub (integrable_zero _ _ _)).norm.integrableOn
        (integrableOn_const (by simp)) measurableSet_Ioo fun x hx ↦ ?_
      rw [sub_zero, abs_of_nonneg (hprob.nonneg x)]
      exact hM_le x (hsub_xB ⟨hx.1.le, hx.2.le⟩)
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hxB, smul_eq_mul] at h1
    have h2 : (B - x_star) * M ≤ 2 / (t : ℝ) ^ 2 := by
      calc (B - x_star) * M ≤ (2 * δ) * M := mul_le_mul_of_nonneg_right hshort hM_pos.le
        _ = 2 / (t : ℝ) ^ 2 := by dsimp [δ]; field_simp [hM_pos.ne', ht_pos.ne']
    have hnn : 0 ≤ 6 * Real.exp 1 / (m : ℝ) ^ 2 := by positivity
    linarith [show ∫ x in Ioo x_star B, |f₁ x - (fun _ ↦ (0 : ℝ)) x| =
      ∫ x in Ioo x_star B, |f₁ x - 0| from rfl]
  · push Not at hshort
    let L := B - x_star - δ
    have hL_pos : 0 < L := by dsimp [L]; linarith
    set I := Function.support f₁
    have hf₁_pos : ∀ x ∈ I, 0 < f₁ x := fun x hx ↦
      lt_of_le_of_ne (hprob.nonneg x) (Ne.symm (Function.mem_support.mp hx))
    let M₀ := f₁ x_star
    have hM₀_pos : 0 < M₀ := (half_pos hM_pos).trans_le hM₀_ge
    let J : Set ℝ := (fun y ↦ x_star + y) ⁻¹' I
    have hJ_open : IsOpen J := hI_open.preimage (continuous_const.add continuous_id)
    obtain ⟨hI_conv, hconc⟩ := (isLogConcaveDensity_iff_concaveOn_log.mp hlc).2
    let ψ : ℝ → ℝ := fun y ↦ -Real.log (f₁ (x_star + y)) - (-Real.log (f₁ x_star))
    have hψ_conv : ConvexOn ℝ J ψ := by
      have hJ_conv : Convex ℝ J := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
        change x_star + (a • y₁ + b • y₂) ∈ I
        have heq : x_star + (a • y₁ + b • y₂) = a • (x_star + y₁) + b • (x_star + y₂) := by
          simp only [smul_eq_mul]
          calc x_star + (a * y₁ + b * y₂) = (a + b) * x_star + (a * y₁ + b * y₂) := by
                rw [hab, one_mul]
            _ = a * (x_star + y₁) + b * (x_star + y₂) := by ring
        rw [heq]
        exact hI_conv hy₁ hy₂ ha hb hab
      refine ⟨hJ_conv, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
      have hc := hconc.neg.2 hy₁ hy₂ ha hb hab
      have hlin : x_star + (a * y₁ + b * y₂) = a * (x_star + y₁) + b * (x_star + y₂) := by
        calc x_star + (a * y₁ + b * y₂) = (a + b) * x_star + (a * y₁ + b * y₂) := by
              rw [hab, one_mul]
          _ = a * (x_star + y₁) + b * (x_star + y₂) := by ring
      simp only [Pi.neg_apply, Function.comp_apply, smul_eq_mul] at hc
      rw [← hlin] at hc
      simp only [ψ, smul_eq_mul]
      have h1c : (a + b) * (-Real.log (f₁ x_star)) = -Real.log (f₁ x_star) := by
        rw [hab, one_mul]
      linarith [show a * (-Real.log (f₁ (x_star + y₁)) - -Real.log (f₁ x_star)) +
          b * (-Real.log (f₁ (x_star + y₂)) - -Real.log (f₁ x_star)) =
          a * -Real.log (f₁ (x_star + y₁)) + b * -Real.log (f₁ (x_star + y₂)) -
            (a + b) * (-Real.log (f₁ x_star)) by ring]
    have hsub_J : Icc 0 (L + δ) ⊆ J := fun y hy ↦
      hsub_xB ⟨by linarith [hy.1], by dsimp [L] at hy; linarith [hy.2]⟩
    have hsub_0L : Icc 0 L ⊆ J := (Icc_subset_Icc_right (by linarith)).trans hsub_J
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ_nn : ∀ y ∈ Icc 0 (L + δ), 0 ≤ ψ y := fun y hy ↦
      sub_nonneg.mpr (hmin_xB (x_star + y)
        ⟨by linarith [hy.1], by dsimp [L] at hy; linarith [hy.2]⟩)
    have hψ_top : ψ (L + δ) ≤ H := by
      have hLB : x_star + (L + δ) = B := by dsimp [L]; ring
      have hM₀_le_M : f₁ x_star ≤ M := hM_le x_star (hsub_xB ⟨le_rfl, hxB⟩)
      have hlog_le : Real.log (f₁ x_star) ≤ Real.log M := Real.log_le_log hM₀_pos hM₀_le_M
      dsimp [ψ]; rw [hLB]; linarith
    have hf₁_eq_exp : ∀ y ∈ Icc 0 L, M₀ * Real.exp (-ψ y) = f₁ (x_star + y) := fun y hy ↦ by
      have hyI : x_star + y ∈ I := hsub_J ⟨hy.1, by linarith [hy.2]⟩
      dsimp [M₀, ψ]
      rw [show -(-Real.log (f₁ (x_star + y)) - -Real.log (f₁ x_star)) =
        Real.log (f₁ (x_star + y)) - Real.log (f₁ x_star) by ring,
        sub_eq_add_neg, Real.exp_add, Real.exp_log (hf₁_pos _ hyI),
        Real.exp_neg, Real.exp_log hM₀_pos]
      field_simp [hM₀_pos.ne']
      ring
    have hint_le : ∫ y in Ioo 0 L, M₀ * Real.exp (-ψ y) ≤ 1 := by
      have hc1 : ∫ y in Ioo 0 L, M₀ * Real.exp (-ψ y) = ∫ y in Ioo 0 L, f₁ (x_star + y) :=
        setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ hf₁_eq_exp y ⟨hy.1.le, hy.2.le⟩
      have hc2 : ∫ y in Ioo 0 L, f₁ (x_star + y) = ∫ x in Ioo x_star (x_star + L), f₁ x := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
          ← integral_add_left_eq_self (fun x ↦ (Ioo x_star (x_star + L)).indicator f₁ x) x_star]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Ioo 0 L
        · have hx : x_star + y ∈ Ioo x_star (x_star + L) :=
            ⟨by linarith [hy.1], by linarith [hy.2]⟩
          simp [hy, hx]
        · have hx : x_star + y ∉ Ioo x_star (x_star + L) := fun hx ↦
            hy ⟨by linarith [hx.1], by linarith [hx.2]⟩
          simp [hy, hx]
      rw [hc1, hc2]
      exact (setIntegral_le_integral hprob.integrable
        (Filter.Eventually.of_forall hprob.nonneg)).trans_eq hprob.integral_eq_one
    have hML : M * L ≤ 4 * Real.exp 1 * (H + 1) :=
      (mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) hM_pos.le).trans hMB
    let K : ℕ := 8 * n + 4
    let R : ℕ := 3 * n
    have hψ_L_le : ψ L - ψ 0 ≤ (R : ℝ) := by
      let θ := L / (L + δ)
      have hLδ_pos : 0 < L + δ := by linarith
      have hθ0 : 0 ≤ θ := div_nonneg hL_pos.le hLδ_pos.le
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hLδ_pos).mpr (by linarith))
      have hcomb : θ * (L + δ) = L := by
        dsimp [θ]; field_simp [hLδ_pos.ne']
      have hconv_L := hψ_conv.2 (hsub_J ⟨le_rfl, hLδ_pos.le⟩) (hsub_J ⟨hLδ_pos.le, le_rfl⟩)
        hθ1 hθ0 (sub_add_cancel 1 θ)
      simp only [smul_eq_mul, mul_zero, zero_add, hcomb, hψ0] at hconv_L
      have hψL_le_top : ψ L ≤ ψ (L + δ) :=
        hconv_L.trans (mul_le_of_le_one_left (hψ_nn (L + δ) ⟨hLδ_pos.le, le_rfl⟩)
          ((div_le_one hLδ_pos).mpr (by linarith)))
      have hR_cast : (R : ℝ) = 3 * (n : ℝ) := by dsimp [R]; push_cast; ring
      linarith
    have hslope : L * derivWithin ψ (Ioi L) L ≤ (2 : ℝ) ^ K := by
      have hLi : L ∈ interior J := by
        rw [hJ_open.interior_eq]; exact hsub_0L ⟨hL_pos.le, le_rfl⟩
      have hLdJ : L + δ ∈ J := hsub_J ⟨by linarith, le_rfl⟩
      have hsl : derivWithin ψ (Ioi L) L ≤ (ψ (L + δ) - ψ L) / δ := by
        simpa [slope_def_field] using
          hψ_conv.rightDeriv_le_slope_of_mem_interior hLi hLdJ (by linarith)
      have hnum : ψ (L + δ) - ψ L ≤ H := by
        linarith [hψ_nn L ⟨hL_pos.le, by linarith⟩]
      have hdL1 : derivWithin ψ (Ioi L) L ≤ H * (M * (t : ℝ) ^ 2) := by
        calc derivWithin ψ (Ioi L) L
          _ ≤ H / δ := hsl.trans (div_le_div_of_nonneg_right hnum hδ_pos.le)
          _ = H * (M * (t : ℝ) ^ 2) := by dsimp [δ]; rw [one_div, div_inv_eq_mul]
      have h4n : 3 * (n : ℝ) ≤ (4 : ℝ) ^ n := three_mul_le_four_pow n
      have hH1_4 : H + 1 ≤ (4 : ℝ) ^ n := hH_le.trans h4n
      have hH_4 : H ≤ (4 : ℝ) ^ n := (by linarith : H ≤ H + 1).trans hH1_4
      have ht2_4 : (t : ℝ) ^ 2 ≤ ((4 : ℝ) ^ n) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 2
      have h4e : 4 * Real.exp 1 ≤ 16 := by linarith [exp_one_le_four]
      have hprod1 : (4 * Real.exp 1 * (H + 1)) * H * (t : ℝ) ^ 2 ≤
          16 * (4 : ℝ) ^ n * (4 : ℝ) ^ n * ((4 : ℝ) ^ n) ^ 2 := by
        have hpA : 4 * Real.exp 1 * (H + 1) ≤ 16 * (4 : ℝ) ^ n :=
          mul_le_mul h4e hH1_4 (by linarith) (by norm_num)
        have hpB : 4 * Real.exp 1 * (H + 1) * H ≤ 16 * (4 : ℝ) ^ n * (4 : ℝ) ^ n :=
          mul_le_mul hpA hH_4 hH_pos.le (by positivity)
        exact mul_le_mul hpB ht2_4 (sq_nonneg _) (by positivity)
      have hpow_eq : (16 : ℝ) * (4 : ℝ) ^ n * (4 : ℝ) ^ n * ((4 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ K := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
          ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        congr 1; dsimp [K]; omega
      calc L * derivWithin ψ (Ioi L) L
        _ ≤ L * (H * (M * (t : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hdL1 hL_pos.le
        _ = (M * L) * H * (t : ℝ) ^ 2 := by ring
        _ ≤ (4 * Real.exp 1 * (H + 1)) * H * (t : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hML hH_pos.le) (sq_nonneg _)
        _ ≤ (2 : ℝ) ^ K := hprod1.trans_eq hpow_eq
    obtain ⟨g_core, hpwl_c, hnn_c, hsupp_c, hint_c, herr_c⟩ :=
      exists_isPiecewiseAffineFunction_exp_neg_convex_l1_le hJ_open hψ_conv hM₀_pos.le hL_pos
        hsub_0L (fun y hy ↦ by rw [hψ0]; exact hψ_nn y ⟨hy.1, by linarith [hy.2]⟩)
        hψ_L_le hslope hm
    have hpwl_c' : IsPiecewiseAffineFunction (26 * n * m + 1) g_core := by
      refine hpwl_c.mono ?_
      dsimp [K, R]
      nlinarith
    have herr_c' : ∫ y in Ioo 0 L, |M₀ * Real.exp (-ψ y) - g_core y| ≤
        6 * Real.exp 1 / (m : ℝ) ^ 2 := by
      calc ∫ y in Ioo 0 L, |M₀ * Real.exp (-ψ y) - g_core y|
        _ ≤ (6 * Real.exp 1 / (m : ℝ) ^ 2) * ∫ y in Ioo 0 L, M₀ * Real.exp (-ψ y) := herr_c
        _ ≤ (6 * Real.exp 1 / (m : ℝ) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 6 * Real.exp 1 / (m : ℝ) ^ 2 := mul_one _
    let g_R : ℝ → ℝ := fun x ↦ g_core (x - x_star)
    have hg_R_int : Integrable g_R volume := hint_c.comp_sub_right x_star
    have hg_R_supp : ∀ x, x ∉ Ioo x_star B → g_R x = 0 := fun x hx ↦
      hsupp_c (x - x_star) fun hy ↦
        hx ⟨by linarith [hy.1], by dsimp [L] at hy; linarith [hy.2]⟩
    refine ⟨g_R, hpwl_c'.comp_sub x_star, fun x ↦ hnn_c (x - x_star),
      hg_R_supp, hg_R_int, ?_⟩
    have hsp := setIntegral_Ioo_split_two (F := fun x ↦ |f₁ x - g_R x|)
      (by linarith : x_star ≤ x_star + L) (by dsimp [L]; linarith : x_star + L ≤ B)
      (hprob.integrable.sub hg_R_int).norm.integrableOn
    have hpart1 : ∫ x in Ioo x_star (x_star + L), |f₁ x - g_R x| =
        ∫ y in Ioo 0 L, |M₀ * Real.exp (-ψ y) - g_core y| := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
        ← integral_add_left_eq_self
          (fun x ↦ (Ioo x_star (x_star + L)).indicator (fun z ↦ |f₁ z - g_R z|) x) x_star]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Ioo 0 L
      · have hx : x_star + y ∈ Ioo x_star (x_star + L) :=
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
        simp only [indicator_of_mem hx, indicator_of_mem hy, g_R, add_sub_cancel_left]
        rw [hf₁_eq_exp y ⟨hy.1.le, hy.2.le⟩]
      · have hx : x_star + y ∉ Ioo x_star (x_star + L) := fun hx ↦
          hy ⟨by linarith [hx.1], by linarith [hx.2]⟩
        simp [hy, hx]
    have hpart2 : ∫ x in Ioo (x_star + L) B, |f₁ x - g_R x| ≤ 2 / (t : ℝ) ^ 2 := by
      have h1 : ∫ x in Ioo (x_star + L) B, |f₁ x - g_R x| ≤ ∫ _x in Ioo (x_star + L) B, M := by
        refine setIntegral_mono_on (hprob.integrable.sub hg_R_int).norm.integrableOn
          (integrableOn_const (by simp)) measurableSet_Ioo fun x hx ↦ ?_
        have hg0 : g_R x = 0 := hsupp_c (x - x_star) fun hy ↦ by linarith [hx.1, hy.2]
        rw [hg0, sub_zero, abs_of_nonneg (hprob.nonneg x)]
        exact hM_le x (hsub_xB ⟨by linarith [hx.1], hx.2.le⟩)
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by dsimp [L]; linarith),
        show B - (x_star + L) = δ by dsimp [L]; ring, smul_eq_mul] at h1
      have hδM : δ * M = 1 / (t : ℝ) ^ 2 := by dsimp [δ]; field_simp [hM_pos.ne', ht_pos.ne']
      have h12 : 1 / (t : ℝ) ^ 2 ≤ 2 / (t : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right one_le_two (sq_nonneg _)
      linarith
    rw [hsp, hpart1]
    linarith

private lemma exists_normalized_pwl_density_of_l1 {f₁ g₀ : ℝ → ℝ} {t : ℕ} {ε : ℝ}
    (hprob₁ : InformationTheory.IsProbabilityDensity f₁) (hmeas₁ : Measurable f₁)
    (hg₀_pwl : IsPiecewiseAffineFunction t g₀) (hg₀_nn : ∀ x, 0 ≤ g₀ x)
    (hg₀_int : Integrable g₀ volume) (herr : ∫ x, |f₁ x - g₀ x| ≤ ε) (hε_half : ε ≤ 1 / 2) :
    ∃ g : ℝ → ℝ, IsPiecewiseAffineDensity t g ∧
      probTvDist (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) ≤ ε := by
  let Z := ∫ x, g₀ x
  have h1Z : |1 - Z| ≤ ε := by
    have heq : 1 - Z = ∫ x, (f₁ x - g₀ x) := by
      rw [integral_sub hprob₁.integrable hg₀_int, hprob₁.integral_eq_one]
    rw [heq]
    have hnorm : |∫ x, (f₁ x - g₀ x)| ≤ ∫ x, |f₁ x - g₀ x| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ f₁ x - g₀ x)
    exact hnorm.trans herr
  have hZ_pos : 0 < Z := by linarith [(abs_le.mp h1Z).2]
  let g : ℝ → ℝ := fun x ↦ Z⁻¹ * g₀ x
  have hg_pwl : IsPiecewiseAffineFunction t g := hg₀_pwl.const_mul Z⁻¹
  have hg_prob : InformationTheory.IsProbabilityDensity g :=
    InformationTheory.isProbabilityDensity_iff.mpr
      ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hg₀_nn x),
       hg₀_int.const_mul Z⁻¹,
       by dsimp [g]; rw [integral_const_mul, inv_mul_cancel₀ hZ_pos.ne']⟩
  refine ⟨g, isPiecewiseAffineDensity_iff.mpr ⟨hg_prob, hg_pwl⟩, ?_⟩
  rw [probTvDist_withDensity_eq_half_integral_abs_sub volume hmeas₁ hg_pwl.measurable
    hprob₁.nonneg hg_prob.nonneg hprob₁.integrable hg_prob.integrable
    hprob₁.integral_eq_one hg_prob.integral_eq_one]
  have hpt : ∀ x, |f₁ x - g x| ≤ |f₁ x - g₀ x| + |1 - Z⁻¹| * g₀ x := fun x ↦ by
    calc |f₁ x - Z⁻¹ * g₀ x|
      _ = |(f₁ x - g₀ x) + (1 - Z⁻¹) * g₀ x| := by ring_nf
      _ ≤ |f₁ x - g₀ x| + |(1 - Z⁻¹) * g₀ x| := abs_add_le _ _
      _ = |f₁ x - g₀ x| + |1 - Z⁻¹| * g₀ x := by rw [abs_mul, abs_of_nonneg (hg₀_nn x)]
  have hint_le : ∫ x, |f₁ x - g x| ≤ (∫ x, |f₁ x - g₀ x|) + |1 - Z⁻¹| * Z := by
    calc ∫ x, |f₁ x - g x|
      _ ≤ ∫ x, (|f₁ x - g₀ x| + |1 - Z⁻¹| * g₀ x) :=
        integral_mono (hprob₁.integrable.sub hg_prob.integrable).norm
          ((hprob₁.integrable.sub hg₀_int).norm.add (hg₀_int.const_mul _)) hpt
      _ = (∫ x, |f₁ x - g₀ x|) + |1 - Z⁻¹| * Z := by
        have h1 : Integrable (fun x ↦ |f₁ x - g₀ x|) volume :=
          (hprob₁.integrable.sub hg₀_int).norm
        have h2 : Integrable (fun x ↦ |1 - Z⁻¹| * g₀ x) volume := hg₀_int.const_mul _
        rw [integral_add h1 h2, integral_const_mul]
  have hZ_term : |1 - Z⁻¹| * Z = |1 - Z| :=
    calc |1 - Z⁻¹| * Z = |1 - Z⁻¹| * |Z| := by rw [abs_of_pos hZ_pos]
      _ = |(1 - Z⁻¹) * Z| := (abs_mul _ _).symm
      _ = |Z - 1| := by congr 1; field_simp [hZ_pos.ne']
      _ = |1 - Z| := abs_sub_comm _ _
  linarith

/-- **Piecewise-affine total-variation approximation of univariate log-concave densities**
(Chan–Diakonikolas–Servedio–Sun 2014, Lemma 27): there exists an absolute constant `C > 0` such
that every log-concave probability density `f : ℝ → ℝ` can be approximated within normalized
total-variation distance `C * (1 + Real.log t) ^ 2 / t ^ 2` by a `t`-piecewise-affine probability
density for every `t ≥ 3`. -/
theorem exists_isPiecewiseAffineDensity_probTvDist_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℝ}, IsLogConcaveDensity f →
      ∀ {t : ℕ}, 3 ≤ t → ∃ g : ℝ → ℝ, IsPiecewiseAffineDensity t g ∧
        ProbabilityTheory.probTvDist
          (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) ≤
          C * (1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2 := by
  let T₀ : ℕ := 100000000
  let C : ℝ := (T₀ : ℝ) ^ 2
  refine ⟨C, by positivity, fun {f} hlc {t} ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hlogt_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  by_cases ht_big : t < T₀
  · obtain ⟨g, hg⟩ := exists_isPiecewiseAffineDensity_three
    have hμf : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
      hlc.isProbabilityDensity.isProbabilityMeasure_withDensity
    have hμg : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) :=
      hg.isProbabilityDensity.isProbabilityMeasure_withDensity
    refine ⟨g, hg.mono ht, (@probTvDist_le_one _ _ _ _ hμf hμg).trans ?_⟩
    rw [one_le_div (sq_pos_of_pos ht_pos)]
    have ht_le_T : (t : ℝ) ≤ (T₀ : ℝ) := Nat.cast_le.mpr ht_big.le
    have h1_le : (1 : ℝ) ≤ (1 + Real.log (t : ℝ)) ^ 2 := by
      calc (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ (1 + Real.log (t : ℝ)) ^ 2 := pow_le_pow_left₀ zero_le_one (by linarith) 2
    calc (t : ℝ) ^ 2 ≤ (T₀ : ℝ) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le_T 2
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (1 + Real.log (t : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left h1_le (by positivity)
  · push Not at ht_big
    let I := interior (Function.support f)
    let f₁ : ℝ → ℝ := I.indicator f
    have hlc₁ : IsLogConcaveDensity f₁ := hlc.indicator_interior_support
    have hprob₁ := hlc₁.isProbabilityDensity
    have hmeas₁ : Measurable f₁ := hlc.measurable_indicator_interior_support
    have hwd_eq : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
        volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x) :=
      withDensity_congr_ae (hlc.indicator_interior_support_ae_eq.symm.mono fun x hx ↦ by
        dsimp only; rw [hx])
    have hsupp₁ : Function.support f₁ = I := by
      ext x; by_cases hx : x ∈ I
      · simp [f₁, hx, Function.mem_support.mp (interior_subset hx)]
      · simp [f₁, hx]
    have hI_open : IsOpen (Function.support f₁) := hsupp₁ ▸ isOpen_interior
    obtain ⟨hI_ne, hI_bdd⟩ := bddAbove_image_open_support hlc₁ hI_open
    let M := sSup (f₁ '' Function.support f₁)
    have hM_pos : 0 < M := by
      obtain ⟨z₀, hz₀⟩ := hI_ne
      have hz₀_pos : 0 < f₁ z₀ :=
        lt_of_le_of_ne (hprob₁.nonneg z₀) (Ne.symm (Function.mem_support.mp hz₀))
      exact hz₀_pos.trans_le (le_csSup hI_bdd ⟨z₀, hz₀, rfl⟩)
    have hM_le : ∀ x ∈ Function.support f₁, f₁ x ≤ M := fun x hx ↦ le_csSup hI_bdd ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨x₀, hx₀I, rfl⟩, hx₀_gt⟩ :=
      exists_lt_of_lt_csSup (hI_ne.image f₁) (half_lt_self hM_pos)
    let s := Real.sqrt (t : ℝ)
    have hs_ge : 10000 ≤ s := by
      have h1 : (10000 : ℝ) ^ 2 ≤ (t : ℝ) := by
        have ht_cast : (T₀ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht_big
        dsimp [T₀] at ht_cast; linarith
      simpa using Real.sqrt_le_sqrt h1
    have hs_pos : 0 < s := by linarith
    have hs_sq : s * s = (t : ℝ) := Real.mul_self_sqrt ht_pos.le
    have hlogt_le_s : Real.log (t : ℝ) ≤ 2 * s - 2 := by
      have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
      have hlt_eq : Real.log (t : ℝ) = 2 * Real.log s := by
        rw [← hs_sq, Real.log_mul hs_pos.ne' hs_pos.ne']; ring
      linarith
    have hlogt_ge3 : 3 ≤ Real.log (t : ℝ) := by
      rw [Real.le_log_iff_exp_le ht_pos]
      have he3 : Real.exp 3 ≤ 64 := by
        calc Real.exp 3 = (Real.exp 1) ^ 3 := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          _ ≤ (4 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_four 3
          _ = 64 := by norm_num
      have ht_cast : (T₀ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht_big
      dsimp [T₀] at ht_cast; linarith
    let n := Nat.ceil (1 + Real.log (t : ℝ))
    have hn4 : 4 ≤ n := by
      have h4 : ((4 : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast; linarith [Nat.le_ceil (1 + Real.log (t : ℝ))]
      exact Nat.cast_le.mp h4
    have hn_le_2s : (n : ℝ) ≤ 2 * s := by
      have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ 1 + Real.log (t : ℝ))
      linarith
    have hn_le_log : (n : ℝ) ≤ 2 * (1 + Real.log (t : ℝ)) := by
      have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ 1 + Real.log (t : ℝ))
      linarith
    have ht_le_4n : (t : ℝ) ≤ (4 : ℝ) ^ n := by
      have hln : Real.log (t : ℝ) ≤ (n : ℝ) := by linarith [Nat.le_ceil (1 + Real.log (t : ℝ))]
      calc (t : ℝ) = Real.exp (Real.log (t : ℝ)) := (Real.exp_log ht_pos).symm
        _ ≤ Real.exp (n : ℝ) := Real.exp_le_exp.mpr hln
        _ = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_four n
    let H := 2 * Real.log (t : ℝ) + Real.log 2
    have hH_pos : 0 < H := by linarith [Real.log_nonneg one_le_two]
    have hH_le_3n : H + 1 ≤ 3 * (n : ℝ) := by
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      have hnc := Nat.le_ceil (1 + Real.log (t : ℝ))
      dsimp [H]; linarith
    let m := t / (60 * n)
    have hm80 : 80 ≤ m := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hmul_real : ((80 * (60 * n) : ℕ) : ℝ) ≤ (t : ℝ) := by
        push_cast
        calc (80 : ℝ) * (60 * (n : ℝ)) = 4800 * (n : ℝ) := by ring
          _ ≤ 4800 * (2 * s) := mul_le_mul_of_nonneg_left hn_le_2s (by norm_num)
          _ = 9600 * s := by ring
          _ ≤ 10000 * s := mul_le_mul_of_nonneg_right (by norm_num) hs_pos.le
          _ ≤ s * s := mul_le_mul_of_nonneg_right hs_ge hs_pos.le
          _ = (t : ℝ) := hs_sq
      exact Nat.cast_le.mp hmul_real
    have hm3 : 3 ≤ m := by omega
    have hpieces_fit : 52 * n * m + 1 ≤ t := by
      have h1 : 60 * n * m ≤ t := by
        simpa [Nat.mul_assoc] using Nat.mul_div_le t (60 * n)
      have hnm : 80 ≤ n * m := le_trans hm80 (Nat.le_mul_of_pos_left m (by omega))
      linarith [show 60 * n * m = 52 * n * m + 8 * (n * m) by ring]
    have ht128 : 128 ≤ t := by dsimp [T₀] at ht_big; omega
    obtain ⟨B, hBI, hx₀B, hB_width, hφB, hB_tail⟩ :=
      exists_right_core_of_isLogConcaveDensity hlc₁ hI_open hM_pos hM_le hx₀I hx₀_gt.le ht128
    let f₁_rev : ℝ → ℝ := fun x ↦ f₁ (-x)
    have hlc₁_rev : IsLogConcaveDensity f₁_rev :=
      hlc₁.comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ (E := ℝ))
    have hsupp_rev : Function.support f₁_rev = Neg.neg ⁻¹' Function.support f₁ := rfl
    have hI_rev_open : IsOpen (Function.support f₁_rev) := hI_open.preimage continuous_neg
    have hM_le_rev : ∀ x ∈ Function.support f₁_rev, f₁_rev x ≤ M := fun x hx ↦ hM_le (-x) hx
    have hx₀_revI : -x₀ ∈ Function.support f₁_rev := by simpa [hsupp_rev] using hx₀I
    have hx₀_rev_ge : M / 2 ≤ f₁_rev (-x₀) := by simpa [f₁_rev] using hx₀_gt.le
    obtain ⟨B_rev, hB_revI, hx₀B_rev, hB_rev_width, hφB_rev, hB_rev_tail⟩ :=
      exists_right_core_of_isLogConcaveDensity hlc₁_rev hI_rev_open hM_pos hM_le_rev hx₀_revI
        hx₀_rev_ge ht128
    let A := -B_rev
    have hAI : A ∈ Function.support f₁ := by simpa [A, hsupp_rev] using hB_revI
    have hAx₀ : A < x₀ := by dsimp [A]; linarith
    have hA_width : M * (x₀ - A) ≤ 2 * Real.exp 1 * (H + 1) := by
      have hsub_eq : B_rev - -x₀ = x₀ - A := by dsimp [A]; ring
      rwa [hsub_eq] at hB_rev_width
    have hφA : -Real.log (f₁ A) ≤ -Real.log M + H := by simpa [A, f₁_rev] using hφB_rev
    have hA_tail : ∫ x in Iio A, f₁ x ≤ (2 * Real.exp 1 * (H + 1) + 10) / (t : ℝ) ^ 2 := by
      have heq : ∫ x in Iio A, f₁ x = ∫ y in Ioi B_rev, f₁_rev y := by
        rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
          ← integral_neg_eq_self (fun x ↦ (Iio A).indicator f₁ x) volume]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Ioi B_rev
        · have hx : -y ∈ Iio A := by dsimp [A]; exact neg_lt_neg hy
          simp [hy, hx, f₁_rev]
        · have hx : -y ∉ Iio A := fun hx ↦
            hy (by have hx' : -y < -B_rev := hx; exact neg_lt_neg_iff.mp hx')
          simp [hy, hx]
      exact heq.trans_le hB_rev_tail
    have hAB_sub : Icc A B ⊆ Function.support f₁ := by
      intro x hx
      rcases eq_or_lt_of_le (show A ≤ B by linarith) with hAB_eq | hAB_lt
      · linarith
      · let θ := (x - A) / (B - A)
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hAB_lt).le
        have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hAB_lt)).mpr (by linarith [hx.2])
        have hx_eq : (1 - θ) • A + θ • B = x := by
          simp only [smul_eq_mul, θ]; field_simp [(sub_pos.mpr hAB_lt).ne']; ring
        exact hx_eq ▸ hlc₁.convex_support hAI hBI (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
    have hf₁_pos : ∀ x ∈ Function.support f₁, 0 < f₁ x := fun x hx ↦
      lt_of_le_of_ne (hprob₁.nonneg x) (Ne.symm (Function.mem_support.mp hx))
    have hf₁_cont : ContinuousOn f₁ (Function.support f₁) := by
      simpa [hI_open.interior_eq] using hlc₁.continuousOn_interior_support
    let φ : ℝ → ℝ := fun x ↦ -Real.log (f₁ x)
    have hφ_cont_AB : ContinuousOn φ (Icc A B) :=
      ((hf₁_cont.mono hAB_sub).log fun x hx ↦ (hf₁_pos x (hAB_sub hx)).ne').neg
    obtain ⟨x_star, hx_star_AB, hx_star_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨x₀, hAx₀.le, hx₀B.le⟩ hφ_cont_AB
    have hx₀_AB : x₀ ∈ Icc A B := ⟨hAx₀.le, hx₀B.le⟩
    have hM₀_ge : M / 2 ≤ f₁ x_star := by
      have hle : φ x_star ≤ φ x₀ := hx_star_min hx₀_AB
      have hlog : Real.log (f₁ x₀) ≤ Real.log (f₁ x_star) := neg_le_neg_iff.mp hle
      exact hx₀_gt.le.trans ((Real.log_le_log_iff (hf₁_pos x₀ hx₀I)
        (hf₁_pos x_star (hAB_sub hx_star_AB))).mp hlog)
    have hBA_width : M * (B - A) ≤ 4 * Real.exp 1 * (H + 1) := by
      have hid : M * (B - A) = M * (B - x₀) + M * (x₀ - A) := by ring
      linarith
    obtain ⟨g_R, hpwl_R, hnn_R, hsupp_R, hint_R, herr_R⟩ :=
      exists_one_sided_pwl_approx hlc₁ hI_open hM_pos hM_le hx_star_AB.2
        ((Icc_subset_Icc_left hx_star_AB.1).trans hAB_sub) hM₀_ge hφB
        (fun x hx ↦ hx_star_min ⟨hx_star_AB.1.trans hx.1, hx.2⟩)
        ((mul_le_mul_of_nonneg_left (by linarith [hx_star_AB.1]) hM_pos.le).trans hBA_width)
        hH_pos (by omega) hn4 ht_le_4n hH_le_3n hm3
    have hsub_rev : Icc (-x_star) (-A) ⊆ Function.support f₁_rev := fun y hy ↦
      hAB_sub ⟨by linarith [hy.2], by linarith [hy.1, hx_star_AB.2]⟩
    obtain ⟨g_L_rev, hpwl_Lrev, hnn_Lrev, hsupp_Lrev, hint_Lrev, herr_Lrev⟩ :=
      exists_one_sided_pwl_approx hlc₁_rev hI_rev_open hM_pos hM_le_rev
        (neg_le_neg hx_star_AB.1) hsub_rev (by simpa [f₁_rev] using hM₀_ge)
        (by simpa [f₁_rev] using hφA)
        (fun y hy ↦ by
          have hmem : -y ∈ Icc A B :=
            ⟨by linarith [hy.2], (by linarith [hy.1] : -y ≤ x_star).trans hx_star_AB.2⟩
          simpa [φ, f₁_rev] using hx_star_min hmem)
        ((mul_le_mul_of_nonneg_left (by linarith [hx_star_AB.2]) hM_pos.le).trans hBA_width)
        hH_pos (by omega) hn4 ht_le_4n hH_le_3n hm3
    let g_L : ℝ → ℝ := fun x ↦ g_L_rev (-x)
    have hpwl_L : IsPiecewiseAffineFunction (26 * n * m + 1) g_L := hpwl_Lrev.comp_neg
    have hg_L_int : Integrable g_L volume := hint_Lrev.comp_neg
    have hg_L_supp : ∀ x, x ∉ Ioo A x_star → g_L x = 0 := fun x hx ↦
      hsupp_Lrev (-x) fun hy ↦ hx ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have herr_L : ∫ x in Ioo A x_star, |f₁ x - g_L x| ≤
        6 * Real.exp 1 / (m : ℝ) ^ 2 + 2 / (t : ℝ) ^ 2 := by
      have heq : ∫ x in Ioo A x_star, |f₁ x - g_L x| =
          ∫ y in Ioo (-x_star) (-A), |f₁_rev y - g_L_rev y| := by
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
          ← integral_neg_eq_self
            (fun x ↦ (Ioo A x_star).indicator (fun z ↦ |f₁ z - g_L z|) x) volume]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Ioo (-x_star) (-A)
        · have hx : -y ∈ Ioo A x_star := ⟨by linarith [hy.2], by linarith [hy.1]⟩
          simp [hy, hx, g_L, f₁_rev]
        · have hx : -y ∉ Ioo A x_star := fun hx ↦
            hy ⟨by linarith [hx.2], by linarith [hx.1]⟩
          simp [hy, hx]
      exact heq.trans_le herr_Lrev
    let g₀ : ℝ → ℝ := fun x ↦ g_L x + g_R x
    have hg₀_pwl : IsPiecewiseAffineFunction t g₀ :=
      (hpwl_L.add hpwl_R).mono (by
        have h26 : 26 * n * m + 26 * n * m = 52 * n * m := by ring
        omega)
    have hg₀_nn : ∀ x, 0 ≤ g₀ x := fun x ↦ add_nonneg (hnn_Lrev (-x)) (hnn_R x)
    have hg₀_int : Integrable g₀ volume := hg_L_int.add hint_R
    have htot_split : ∫ x, |f₁ x - g₀ x| =
        (∫ x in Iio A, f₁ x) + (∫ x in Ioo A x_star, |f₁ x - g_L x|) +
          (∫ x in Ioo x_star B, |f₁ x - g_R x|) + (∫ x in Ioi B, f₁ x) := by
      classical
      let E_piv : Finset ℝ := {A, x_star, B}
      have hnull : ∀ᵐ x : ℝ ∂volume, x ∉ (E_piv : Set ℝ) := by
        have hset : {a : ℝ | ¬a ∉ (E_piv : Set ℝ)} = (E_piv : Set ℝ) := by ext a; simp
        rw [ae_iff, hset]
        exact E_piv.finite_toSet.measure_zero volume
      let F1 : ℝ → ℝ := (Iio A).indicator f₁
      let F2 : ℝ → ℝ := (Ioo A x_star).indicator fun z ↦ |f₁ z - g_L z|
      let F3 : ℝ → ℝ := (Ioo x_star B).indicator fun z ↦ |f₁ z - g_R z|
      let F4 : ℝ → ℝ := (Ioi B).indicator f₁
      have hae : (fun x ↦ |f₁ x - g₀ x|) =ᵐ[volume] fun x ↦ F1 x + F2 x + F3 x + F4 x := by
        filter_upwards [hnull] with x hx
        dsimp only [F1, F2, F3, F4]
        simp only [E_piv, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff, not_or] at hx
        obtain ⟨hxA, hxxs, hxB'⟩ := hx
        rcases lt_or_gt_of_ne hxA with hltA | hgtA
        · have h1 : x ∉ Ioo A x_star := fun h ↦ hltA.not_gt h.1
          have h2 : x ∉ Ioo x_star B := fun h ↦ (hltA.trans_le hx_star_AB.1).not_gt h.1
          have h3 : x ∉ Ioi B := fun h ↦ (hltA.trans (hAx₀.trans hx₀B)).not_gt h
          simp [mem_Iio.mpr hltA, h1, h2, h3, g₀, hg_L_supp x h1, hsupp_R x h2,
            abs_of_nonneg (hprob₁.nonneg x)]
        · rcases lt_or_gt_of_ne hxxs with hltxs | hgtxs
          · have h0 : x ∉ Iio A := fun h ↦ hgtA.not_gt h
            have h1 : x ∈ Ioo A x_star := ⟨hgtA, hltxs⟩
            have h2 : x ∉ Ioo x_star B := fun h ↦ hltxs.not_gt h.1
            have h3 : x ∉ Ioi B := fun h ↦ (hltxs.trans_le hx_star_AB.2).not_gt h
            simp [h0, h1, h2, h3, g₀, hsupp_R x h2]
          · rcases lt_or_gt_of_ne hxB' with hltB | hgtB
            · have h0 : x ∉ Iio A := fun h ↦ (hx_star_AB.1.trans_lt hgtxs).not_gt h
              have h1 : x ∉ Ioo A x_star := fun h ↦ hgtxs.not_gt h.2
              have h2 : x ∈ Ioo x_star B := ⟨hgtxs, hltB⟩
              have h3 : x ∉ Ioi B := fun h ↦ hltB.not_gt h
              simp [h0, h1, h2, h3, g₀, hg_L_supp x h1]
            · have h0 : x ∉ Iio A := fun h ↦ (hAx₀.trans (hx₀B.trans hgtB)).not_gt h
              have h1 : x ∉ Ioo A x_star := fun h ↦ (hx_star_AB.2.trans_lt hgtB).not_gt h.2
              have h2 : x ∉ Ioo x_star B := fun h ↦ hgtB.not_gt h.2
              simp [h0, h1, h2, mem_Ioi.mpr hgtB, g₀, hg_L_supp x h1, hsupp_R x h2,
                abs_of_nonneg (hprob₁.nonneg x)]
      have hi1 : Integrable F1 volume :=
        (integrable_indicator_iff measurableSet_Iio).mpr hprob₁.integrable.integrableOn
      have hi2 : Integrable F2 volume :=
        (integrable_indicator_iff measurableSet_Ioo).mpr
          (hprob₁.integrable.sub hg_L_int).norm.integrableOn
      have hi3 : Integrable F3 volume :=
        (integrable_indicator_iff measurableSet_Ioo).mpr
          (hprob₁.integrable.sub hint_R).norm.integrableOn
      have hi4 : Integrable F4 volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hprob₁.integrable.integrableOn
      have hi12 : Integrable (fun x ↦ F1 x + F2 x) volume := hi1.add hi2
      have hi123 : Integrable (fun x ↦ F1 x + F2 x + F3 x) volume := hi12.add hi3
      rw [integral_congr_ae hae, integral_add hi123 hi4, integral_add hi12 hi3,
        integral_add hi1 hi2]
      dsimp [F1, F2, F3, F4]
      rw [integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioo,
        integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioi]
    let ε := 2 * ((2 * Real.exp 1 * (H + 1) + 10) / (t : ℝ) ^ 2) +
      2 * (6 * Real.exp 1 / (m : ℝ) ^ 2 + 2 / (t : ℝ) ^ 2)
    have herr_tot : ∫ x, |f₁ x - g₀ x| ≤ ε := by
      rw [htot_split]; dsimp [ε]; linarith
    have hε_half : ε ≤ 1 / 2 := by
      have hm_ge80 : (80 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm80
      have hm_term : 12 * Real.exp 1 / (m : ℝ) ^ 2 ≤ 1 / 10 := by
        have h1 : 12 * Real.exp 1 ≤ 48 := by linarith [exp_one_le_four]
        have h2 : (6400 : ℝ) ≤ (m : ℝ) ^ 2 := by
          calc (6400 : ℝ) = 80 ^ 2 := by norm_num
            _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hm_ge80 2
        calc 12 * Real.exp 1 / (m : ℝ) ^ 2
          _ ≤ 48 / (m : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg _)
          _ ≤ 48 / 6400 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
          _ ≤ 1 / 10 := by norm_num
      have ht_term : (4 * Real.exp 1 * (H + 1) + 24) / (t : ℝ) ^ 2 ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos ht_pos) (by norm_num)]
        have hH1_s : H + 1 ≤ 6 * s := hH_le_3n.trans (by linarith)
        have hnum_s : 4 * Real.exp 1 * (H + 1) + 24 ≤ 100 * s := by
          have hp : 4 * Real.exp 1 * (H + 1) ≤ 16 * (6 * s) :=
            mul_le_mul (by linarith [exp_one_le_four]) hH1_s (by linarith) (by norm_num)
          linarith
        have hs_le_t : 10000 * s ≤ (t : ℝ) := by
          rw [← hs_sq]; exact mul_le_mul_of_nonneg_right hs_ge hs_pos.le
        have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by linarith [hs_ge, hs_le_t]
        calc (4 * Real.exp 1 * (H + 1) + 24) * 10
          _ ≤ (100 * s) * 10 := mul_le_mul_of_nonneg_right hnum_s (by norm_num)
          _ = 1000 * s := by ring
          _ ≤ 10000 * s := mul_le_mul_of_nonneg_right (by norm_num) hs_pos.le
          _ ≤ (t : ℝ) * 1 := by rw [mul_one]; exact hs_le_t
          _ ≤ (t : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge1 ht_pos.le
          _ = 1 * (t : ℝ) ^ 2 := by ring
      have hε_eq : ε = 12 * Real.exp 1 / (m : ℝ) ^ 2 +
          (4 * Real.exp 1 * (H + 1) + 24) / (t : ℝ) ^ 2 := by dsimp [ε]; ring
      linarith
    have hε_rate : ε ≤ C * (1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2 := by
      have hm_lb : (t : ℝ) ≤ 240 * (1 + Real.log (t : ℝ)) * (m : ℝ) := by
        have hdiv : t < 60 * n * (m + 1) := by
          have hd := Nat.div_add_mod t (60 * n)
          have hmod := Nat.mod_lt t (by omega : 0 < 60 * n)
          dsimp [m]; linarith
        have hm1 : m + 1 ≤ 2 * m := by omega
        have hnat : t ≤ 120 * n * m := by
          have hmul : 60 * n * (m + 1) ≤ 60 * n * (2 * m) :=
            Nat.mul_le_mul_left (60 * n) hm1
          linarith [show 60 * n * (2 * m) = 120 * n * m by ring]
        have hreal : (t : ℝ) ≤ 120 * (n : ℝ) * (m : ℝ) := by exact_mod_cast hnat
        calc (t : ℝ) ≤ 120 * (n : ℝ) * (m : ℝ) := hreal
          _ ≤ 120 * (2 * (1 + Real.log (t : ℝ))) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hn_le_log (by norm_num)) (Nat.cast_nonneg m)
          _ = 240 * (1 + Real.log (t : ℝ)) * (m : ℝ) := by ring
      have hm_inv_sq : 1 / (m : ℝ) ^ 2 ≤
          (240 ^ 2 : ℝ) * (1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2 := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) (sq_pos_of_pos ht_pos), one_mul]
        calc (t : ℝ) ^ 2 ≤ (240 * (1 + Real.log (t : ℝ)) * (m : ℝ)) ^ 2 :=
            pow_le_pow_left₀ ht_pos.le hm_lb 2
          _ = 240 ^ 2 * (1 + Real.log (t : ℝ)) ^ 2 * (m : ℝ) ^ 2 := by ring
      have hpart_m : 12 * Real.exp 1 / (m : ℝ) ^ 2 ≤
          3000000 * (1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2 := by
        have h12e : 12 * Real.exp 1 ≤ 48 := by linarith [exp_one_le_four]
        calc 12 * Real.exp 1 / (m : ℝ) ^ 2
          _ ≤ 48 * (1 / (m : ℝ) ^ 2) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right h12e (sq_nonneg _)
          _ ≤ 48 * ((240 ^ 2 : ℝ) * (1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hm_inv_sq (by norm_num)
          _ ≤ 3000000 * (1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2 := by
            rw [show 48 * ((240 ^ 2 : ℝ) * (1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2) =
              (48 * 240 ^ 2) * ((1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2) by ring,
              mul_div_assoc]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hpart_t : (4 * Real.exp 1 * (H + 1) + 24) / (t : ℝ) ^ 2 ≤
          100 * (1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have hH1_l : H + 1 ≤ 2 * (1 + Real.log (t : ℝ)) := by
          have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
          dsimp [H]; linarith
        have h1_le : 1 + Real.log (t : ℝ) ≤ (1 + Real.log (t : ℝ)) ^ 2 := by
          have hge1 : 1 ≤ 1 + Real.log (t : ℝ) := by linarith
          calc 1 + Real.log (t : ℝ) = (1 + Real.log (t : ℝ)) * 1 := (mul_one _).symm
            _ ≤ (1 + Real.log (t : ℝ)) * (1 + Real.log (t : ℝ)) :=
              mul_le_mul_of_nonneg_left hge1 (by linarith)
            _ = (1 + Real.log (t : ℝ)) ^ 2 := (sq _).symm
        have hp : 4 * Real.exp 1 * (H + 1) ≤ 32 * (1 + Real.log (t : ℝ)) := by
          calc 4 * Real.exp 1 * (H + 1)
            _ ≤ 16 * (2 * (1 + Real.log (t : ℝ))) :=
              mul_le_mul (by linarith [exp_one_le_four]) hH1_l (by linarith) (by norm_num)
            _ = 32 * (1 + Real.log (t : ℝ)) := by ring
        linarith
      have hC_ge : (3000100 : ℝ) ≤ C := by dsimp [C, T₀]; norm_num
      calc ε = 12 * Real.exp 1 / (m : ℝ) ^ 2 +
            (4 * Real.exp 1 * (H + 1) + 24) / (t : ℝ) ^ 2 := by dsimp [ε]; ring
        _ ≤ 3000000 * (1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2 +
            100 * (1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2 := add_le_add hpart_m hpart_t
        _ = 3000100 * ((1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2) := by ring
        _ ≤ C * ((1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
        _ = C * (1 + Real.log (t : ℝ)) ^ 2 / (t : ℝ) ^ 2 := (mul_div_assoc _ _ _).symm
    obtain ⟨g, hg_dens, hg_tv⟩ := exists_normalized_pwl_density_of_l1 hprob₁ hmeas₁
      hg₀_pwl hg₀_nn hg₀_int herr_tot hε_half
    exact ⟨g, hg_dens, hwd_eq ▸ hg_tv.trans hε_rate⟩

/-! ### Standard exponential density witness -/

/-- The standard one-sided exponential density `(Ioi 0).indicator (fun x ↦ Real.exp (-x))` on `ℝ`
is a log-concave probability density. -/
theorem isLogConcaveDensity_exp_Ioi :
    IsLogConcaveDensity ((Ioi (0 : ℝ)).indicator fun x ↦ Real.exp (-x)) := by
  set f : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun x ↦ Real.exp (-x)
  have hsupp : Function.support f = Ioi (0 : ℝ) := by
    ext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp [f, hx, (Real.exp_pos (-x)).ne']
    · simp [f, hx]
  have hprob : InformationTheory.IsProbabilityDensity f := by
    refine InformationTheory.isProbabilityDensity_iff.mpr ⟨?_, ?_, ?_⟩
    · intro x
      exact indicator_nonneg (fun y _ ↦ (Real.exp_pos (-y)).le) x
    · rw [integrable_indicator_iff measurableSet_Ioi]
      simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    · rw [integral_indicator measurableSet_Ioi]
      have hint := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      simpa [neg_one_mul] using hint
  rw [isLogConcaveDensity_iff_concaveOn_log]
  refine ⟨hprob, by rw [hsupp]; exact convex_Ioi (0 : ℝ), ?_⟩
  rw [hsupp]
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a * x + b * y ∈ Ioi (0 : ℝ) := by
    simpa [smul_eq_mul] using convex_Ioi (0 : ℝ) hx hy ha hb hab
  simp only [Function.comp_apply, smul_eq_mul, f, indicator_of_mem hx, indicator_of_mem hy,
    indicator_of_mem hxy, Real.log_exp]
  linarith

/-- The standard exponential density `(Ioi 0).indicator (fun x ↦ Real.exp (-x))` is not
`t`-piecewise-affine for any finite piece budget `t : ℕ`. -/
theorem not_isPiecewiseAffineFunction_exp_Ioi (t : ℕ) :
    ¬ IsPiecewiseAffineFunction t ((Ioi (0 : ℝ)).indicator fun x ↦ Real.exp (-x)) := by
  intro hpwl
  obtain ⟨-, s, -, hcell⟩ := isPiecewiseAffineFunction_iff.mp hpwl
  let p : ℝ := if hs : s.Nonempty then max 0 (s.max' hs) else 0
  have hp0 : 0 ≤ p := by
    dsimp [p]; split_ifs with hs
    · exact le_max_left _ _
    · exact le_rfl
  have hps : ∀ z ∈ s, z ≤ p := fun z hz ↦ by
    dsimp [p]; split_ifs with hs
    · exact (s.le_max' z hz).trans (le_max_right _ _)
    · exact absurd ⟨z, hz⟩ hs
  have hp1_not : p + 1 ∉ (s : Set ℝ) := fun h ↦ by
    linarith [hps (p + 1) (Finset.mem_coe.mp h)]
  obtain ⟨a, b, hab⟩ := hcell (p + 1) hp1_not
  have hray : ∀ y > p, Real.exp (-y) = a * y + b := fun y hy ↦ by
    have hy_not : y ∉ (s : Set ℝ) := fun h ↦ by linarith [hps y (Finset.mem_coe.mp h)]
    have hord : ∀ z ∈ s, z < p + 1 ↔ z < y := fun z hz ↦
      ⟨fun _ ↦ (hps z hz).trans_lt hy, fun _ ↦ (hps z hz).trans_lt (lt_add_one p)⟩
    have hval := hab y hy_not hord
    have hy0 : y ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (hp0.trans_lt hy)
    rwa [indicator_of_mem hy0] at hval
  have h1 := hray (p + 1) (by linarith)
  have h2 := hray (p + 2) (by linarith)
  have h3 := hray (p + 3) (by linarith)
  have hlin : Real.exp (-(p + 1)) - 2 * Real.exp (-(p + 2)) + Real.exp (-(p + 3)) = 0 := by
    rw [h1, h2, h3]; ring
  have hpos : 0 < Real.exp (-(p + 1)) - 2 * Real.exp (-(p + 2)) + Real.exp (-(p + 3)) := by
    have he1 : Real.exp (-(p + 1)) = Real.exp (-(p + 3)) * (Real.exp 1) ^ 2 := by
      rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(p + 2)) = Real.exp (-(p + 3)) * Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; ring
    have hfac : Real.exp (-(p + 1)) - 2 * Real.exp (-(p + 2)) + Real.exp (-(p + 3)) =
        Real.exp (-(p + 3)) * (Real.exp 1 - 1) ^ 2 := by
      rw [he1, he2]; ring
    have hexp1_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    rw [hfac]
    exact mul_pos (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr hexp1_gt))
  linarith

/-- Consequently, the standard exponential density is not a `t`-piecewise-affine probability
density for any `t : ℕ`. -/
theorem not_isPiecewiseAffineDensity_exp_Ioi (t : ℕ) :
    ¬ IsPiecewiseAffineDensity t ((Ioi (0 : ℝ)).indicator fun x ↦ Real.exp (-x)) :=
  fun h ↦ not_isPiecewiseAffineFunction_exp_Ioi t h.isPiecewiseAffineFunction

end PaperLib.MeasureTheory
