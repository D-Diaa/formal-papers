module

public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Chernoff Tail Bounds for Symmetric Negative Binomial Distributions

This module establishes exponential upper-tail, lower-tail, and two-sided deviation bounds for the
symmetric negative binomial distribution `TauCeti.Probability.negativeBinomialMeasure r (1 / 2)`
with real shape parameter `r ≥ 0` and success probability `p = 1 / 2`.

For `0 ≤ r` and `0 ≤ a`, a negative binomial random variable `K` with parameters `(r, 1 / 2)` has
mean `r` and variance `2 r`, and satisfies the sub-gamma Chernoff inequalities
`ℙ(K ≥ r + a) ≤ exp(-a² / (4(a + r)))`, `ℙ(K ≤ r - a) ≤ exp(-a² / (4(a + r)))`, and
`ℙ(|K - r| ≥ a) ≤ 2 exp(-a² / (4(a + r)))`.

## Main declarations

- `ProbabilityTheory.negativeBinomialMeasure_half_real_ge_le`: upper-tail Chernoff bound
  `ℙ(K ≥ r + a) ≤ exp(-a² / (4(a + r)))` for `0 ≤ r` and `0 ≤ a`.
- `ProbabilityTheory.negativeBinomialMeasure_half_real_le_le`: lower-tail Chernoff bound
  `ℙ(K ≤ r - a) ≤ exp(-a² / (4(a + r)))` for `0 ≤ r` and `0 ≤ a`.
- `ProbabilityTheory.negativeBinomialMeasure_half_real_abs_sub_ge_le`: two-sided Chernoff bound
  `ℙ(|K - r| ≥ a) ≤ 2 exp(-a² / (4(a + r)))` for `0 ≤ r` and `0 ≤ a`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

private noncomputable def nbUpperRate (y : ℝ) : ℝ :=
  y * Real.log (1 + y / (2 + y)) + Real.log (1 - y ^ 2 / (2 + y) ^ 2)

private theorem hasDerivAt_nbUpperRate {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt nbUpperRate (Real.log ((2 + 2 * y) / (2 + y))) y := by
  have hy1 : 0 < 1 + y := by linarith
  have hy2 : 0 < 2 + y := by linarith
  have h2y2 : 0 < 2 + 2 * y := by linarith
  have heq : nbUpperRate =ᶠ[nhds y]
      fun x ↦ x * Real.log (2 + 2 * x) - (x + 2) * Real.log (2 + x) +
        Real.log (1 + x) + Real.log 4 := by
    have hc1 : Continuous fun x : ℝ ↦ 1 + x := continuous_const.add continuous_id
    have hc2 : Continuous fun x : ℝ ↦ 2 + x := continuous_const.add continuous_id
    have hev : ∀ᶠ x in nhds y, 0 < 1 + x ∧ 0 < 2 + x :=
      Filter.Eventually.and (hc1.tendsto y (Ioi_mem_nhds hy1)) (hc2.tendsto y (Ioi_mem_nhds hy2))
    refine hev.mono fun x ⟨hx1, hx2⟩ ↦ ?_
    have h2x2 : 0 < 2 + 2 * x := by linarith
    have hx1' : 1 + x / (2 + x) = (2 + 2 * x) / (2 + x) := by
      field_simp [hx2.ne']
      ring
    have hx2' : 1 - x ^ 2 / (2 + x) ^ 2 = (4 * (1 + x)) / (2 + x) ^ 2 := by
      field_simp [hx2.ne']
      ring
    simp only [nbUpperRate, hx1', hx2']
    rw [Real.log_div h2x2.ne' hx2.ne',
      Real.log_div (by positivity) (sq_pos_of_pos hx2).ne',
      Real.log_mul (by norm_num) hx1.ne', Real.log_pow]
    push_cast
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd1 : HasDerivAt (fun x ↦ x * Real.log (2 + 2 * x))
      (1 * Real.log (2 + 2 * y) + y * (2 / (2 + 2 * y))) y := by
    refine (hasDerivAt_id y).mul ?_
    simpa using ((hasDerivAt_id y).const_mul 2 |>.const_add 2).log h2y2.ne'
  have hd2 : HasDerivAt (fun x ↦ (x + 2) * Real.log (2 + x))
      (1 * Real.log (2 + y) + (y + 2) * (1 / (2 + y))) y := by
    refine ((hasDerivAt_id y).add_const 2).mul ?_
    simpa using ((hasDerivAt_id y).const_add 2).log hy2.ne'
  have hd3 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + y)) y := by
    simpa using ((hasDerivAt_id y).const_add 1).log hy1.ne'
  have hd4 : HasDerivAt (fun _ : ℝ ↦ Real.log 4) 0 y := hasDerivAt_const y _
  convert ((hd1.sub hd2).add hd3).add hd4 using 1
  rw [Real.log_div h2y2.ne' hy2.ne']
  field_simp [hy1.ne', hy2.ne', h2y2.ne']
  ring

private theorem hasDerivAt_quadDiv {x : ℝ} (hx1 : 0 < x + 1) :
    HasDerivAt (fun z ↦ z ^ 2 / (4 * (z + 1)))
      ((2 * x * (4 * (x + 1)) - x ^ 2 * 4) / (4 * (x + 1)) ^ 2) x := by
  have hd_den : HasDerivAt (fun z ↦ 4 * (z + 1)) 4 x := by
    simpa using ((hasDerivAt_id x).add_const 1).const_mul 4
  convert (hasDerivAt_pow 2 x).div hd_den (by positivity) using 1
  simp

private theorem nbUpperRate_ge {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 / (4 * (y + 1)) ≤ nbUpperRate y := by
  let g : ℝ → ℝ := fun x ↦ nbUpperRate x - x ^ 2 / (4 * (x + 1))
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro x hx
      have hx1 : 0 < x + 1 := by linarith [mem_Ici.mp hx]
      exact ((hasDerivAt_nbUpperRate (mem_Ici.mp hx)).sub
        (hasDerivAt_quadDiv hx1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_of_lt (mem_Ioi.mp hx)
      have hx1 : 0 < x + 1 := by linarith
      exact ((hasDerivAt_nbUpperRate hx0).sub
        (hasDerivAt_quadDiv hx1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_of_lt (mem_Ioi.mp hx)
      have hx1 : 0 < x + 1 := by linarith
      change 0 ≤ deriv ((fun z ↦ nbUpperRate z) - (fun z ↦ z ^ 2 / (4 * (z + 1)))) x
      rw [((hasDerivAt_nbUpperRate hx0).sub (hasDerivAt_quadDiv hx1)).deriv, sub_nonneg]
      have hlog := Real.one_sub_inv_le_log_of_pos (x := (2 + 2 * x) / (2 + x)) (by positivity)
      have hsub : 1 - ((2 + 2 * x) / (2 + x))⁻¹ = x / (2 * (x + 1)) := by
        field_simp [hx1.ne']
        ring
      rw [hsub] at hlog
      have hrat : (2 * x * (4 * (x + 1)) - x ^ 2 * 4) / (4 * (x + 1)) ^ 2 ≤
          x / (2 * (x + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg x]
      exact hrat.trans hlog
  have h0 : g 0 = 0 := by simp [g, nbUpperRate]
  have hle := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  simp only [g, h0, sub_nonneg] at hle
  exact hle

private noncomputable def nbLowerRate (y : ℝ) : ℝ :=
  (1 - y) * Real.log (1 - y) + (2 - y) * (Real.log 2 - Real.log (2 - y))

private theorem hasDerivAt_nbLowerRate {y : ℝ} (hy : y < 1) :
    HasDerivAt nbLowerRate (Real.log ((2 - y) / (2 - 2 * y))) y := by
  have hy1 : 0 < 1 - y := sub_pos.mpr hy
  have hy2 : 0 < 2 - y := by linarith
  have h2y2 : 0 < 2 - 2 * y := by linarith
  have hd1 : HasDerivAt (fun x ↦ (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - y) + (1 - y) * (-1 / (1 - y))) y := by
    have hsub : HasDerivAt (fun x ↦ 1 - x) (-1) y := by
      convert (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y) using 1
      · rfl
      · norm_num
    refine hsub.mul ?_
    simpa using hsub.log hy1.ne'
  have hd2 : HasDerivAt (fun x ↦ (2 - x) * (Real.log 2 - Real.log (2 - x)))
      ((-1) * (Real.log 2 - Real.log (2 - y)) + (2 - y) * (1 / (2 - y))) y := by
    have hsub : HasDerivAt (fun x ↦ 2 - x) (-1) y := by
      convert (hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_id y) using 1
      · rfl
      · norm_num
    refine hsub.mul ?_
    have hlog : HasDerivAt (fun x ↦ Real.log (2 - x)) (-1 / (2 - y)) y := by
      simpa using hsub.log hy2.ne'
    convert (hasDerivAt_const y (Real.log 2)).sub hlog using 1
    ring
  convert hd1.add hd2 using 1
  · rfl
  · have h2y2_eq : 2 - 2 * y = 2 * (1 - y) := by ring
    rw [Real.log_div hy2.ne' h2y2.ne', h2y2_eq, Real.log_mul (by norm_num) hy1.ne']
    field_simp [hy1.ne', hy2.ne']
    ring

private theorem nbLowerRate_ge {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    y ^ 2 / (4 * (y + 1)) ≤ nbLowerRate y := by
  let g : ℝ → ℝ := fun x ↦ nbLowerRate x - x ^ 2 / 4
  have hg_mono : MonotoneOn g (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro x hx
      have hd_sub : HasDerivAt (fun z ↦ z ^ 2 / 4) (2 * x / 4) x := by
        convert (hasDerivAt_pow 2 x).div_const 4 using 1
        norm_num
      exact ((hasDerivAt_nbLowerRate hx.2).sub hd_sub).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hd_sub : HasDerivAt (fun z ↦ z ^ 2 / 4) (2 * x / 4) x := by
        convert (hasDerivAt_pow 2 x).div_const 4 using 1
        norm_num
      exact ((hasDerivAt_nbLowerRate hx.2).sub hd_sub).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hx2 : 0 < 2 - x := by linarith [hx.2]
      have h2x2 : 0 < 2 - 2 * x := by linarith [hx.2]
      have hd_sub : HasDerivAt (fun z ↦ z ^ 2 / 4) (2 * x / 4) x := by
        convert (hasDerivAt_pow 2 x).div_const 4 using 1
        norm_num
      change 0 ≤ deriv ((fun z ↦ nbLowerRate z) - (fun z ↦ z ^ 2 / 4)) x
      rw [((hasDerivAt_nbLowerRate hx.2).sub hd_sub).deriv, sub_nonneg]
      have hlog := Real.one_sub_inv_le_log_of_pos (x := (2 - x) / (2 - 2 * x)) (by positivity)
      have hsub : 1 - ((2 - x) / (2 - 2 * x))⁻¹ = x / (2 - x) := by
        field_simp [hx2.ne']
        ring
      rw [hsub] at hlog
      have hrat : 2 * x / 4 ≤ x / (2 - x) := by
        rw [div_le_div_iff₀ (by norm_num) hx2]
        nlinarith [sq_nonneg x]
      exact hrat.trans hlog
  have h0 : g 0 = 0 := by simp [g, nbLowerRate]
  have hle := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨hy0, hy1⟩ hy0
  simp only [g, h0, sub_nonneg] at hle
  have hden : y ^ 2 / (4 * (y + 1)) ≤ y ^ 2 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [sq_nonneg y]
  exact hden.trans hle

/-- **Upper-tail Chernoff bound for the symmetric negative binomial distribution**:
for real shape `r ≥ 0` and deviation `a ≥ 0`, the probability that a negative binomial variable
with parameters `(r, 1 / 2)` is at least `r + a` is at most `exp(-a² / (4(a + r)))`. -/
theorem negativeBinomialMeasure_half_real_ge_le {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    (TauCeti.Probability.negativeBinomialMeasure r (1 / 2)).real {k : ℕ | r + a ≤ (k : ℝ)} ≤
      Real.exp (-a ^ 2 / (4 * (a + r))) := by
  set μ := TauCeti.Probability.negativeBinomialMeasure r (1 / 2)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr (by norm_num) (by norm_num)
  rcases ha.eq_or_lt with rfl | ha
  · simp only [neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])
  rcases hr.eq_or_lt with rfl | hr
  · have hμ : μ = Measure.dirac 0 :=
      TauCeti.Probability.negativeBinomialMeasure_zero (by norm_num) (by norm_num)
    have hmem : (0 : ℕ) ∉ {k : ℕ | 0 + a ≤ (k : ℝ)} := by
      simp only [mem_ofPred_eq, Nat.cast_zero, zero_add, not_le]
      exact ha
    rw [hμ, Measure.dirac_real_apply, Set.indicator_of_notMem hmem]
    exact Real.exp_nonneg _
  let y := a / r
  have hy : 0 < y := div_pos ha hr
  let t := Real.log ((2 * (r + a)) / (2 * r + a))
  have hnum_pos : 0 < 2 * (r + a) := by linarith
  have hden_pos : 0 < 2 * r + a := by linarith
  have hgt_one : 1 < (2 * (r + a)) / (2 * r + a) := by
    rw [one_lt_div hden_pos]
    linarith
  have ht : 0 ≤ t := (Real.log_pos hgt_one).le
  have hexp_t : Real.exp t = (2 * (r + a)) / (2 * r + a) :=
    Real.exp_log (div_pos hnum_pos hden_pos)
  have hdom : (1 - (1 / 2 : ℝ)) * Real.exp t < 1 := by
    rw [hexp_t]
    have hval : (1 - (1 / 2 : ℝ)) * ((2 * (r + a)) / (2 * r + a)) = (r + a) / (2 * r + a) := by
      field_simp [hden_pos.ne']
      ring
    rw [hval, div_lt_one hden_pos]
    linarith
  have hint : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) μ := by
    have hiff := TauCeti.Probability.integrable_exp_mul_id_map_cast_negativeBinomialMeasure_iff
      hr (by norm_num : (0 : ℝ) < 1 / 2) t
    have hcomp : ((fun x : ℝ ↦ Real.exp (t * x)) ∘ (Nat.cast : ℕ → ℝ)) =
        fun k : ℕ ↦ Real.exp (t * (k : ℝ)) := rfl
    rw [← hcomp, ← (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff]
    exact hiff.mpr hdom
  have hchernoff := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ)
    (X := (Nat.cast : ℕ → ℝ)) (r + a) ht hint
  have hmgf : mgf (Nat.cast : ℕ → ℝ) μ t = Real.rpow ((2 + y) / 2) r := by
    have hmap : mgf (Nat.cast : ℕ → ℝ) μ t = mgf id (μ.map (Nat.cast : ℕ → ℝ)) t :=
      congrFun (ProbabilityTheory.mgf_id_map
        (by fun_prop : AEMeasurable (Nat.cast : ℕ → ℝ) μ)).symm t
    rw [hmap, TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure
      hr.le (by norm_num) (by norm_num) hdom]
    congr 1
    rw [hexp_t]
    dsimp [y]
    have hsub_ne : 2 * r + a - (2 - 1) * (r + a) ≠ 0 := by linarith
    field_simp [hr.ne', hden_pos.ne', hsub_ne]
    ring
  rw [hmgf] at hchernoff
  refine hchernoff.trans ?_
  have hexp_tilt : Real.exp (-t * (r + a)) =
      Real.exp (-(r + a) * Real.log ((2 + 2 * y) / (2 + y))) := by
    congr 1
    dsimp [t, y]
    have hratio : (2 * (r + a)) / (2 * r + a) = (2 + 2 * (a / r)) / (2 + a / r) := by
      field_simp [hr.ne', hden_pos.ne']
    rw [hratio]
    ring
  have hrpow_eq : Real.rpow ((2 + y) / 2) r = Real.exp (r * Real.log ((2 + y) / 2)) := by
    change ((2 + y) / 2) ^ r = _
    rw [Real.rpow_def_of_pos (by linarith)]
    congr 1
    ring
  rw [hexp_tilt, hrpow_eq, ← Real.exp_add, Real.exp_le_exp]
  have hrate_id : -(r + a) * Real.log ((2 + 2 * y) / (2 + y)) + r * Real.log ((2 + y) / 2) =
      -r * nbUpperRate y := by
    have hy1 : 0 < 1 + y := by linarith
    have hy2 : 0 < 2 + y := by linarith
    have h2y2 : 0 < 2 + 2 * y := by linarith
    have h1 : 1 + y / (2 + y) = (2 + 2 * y) / (2 + y) := by
      field_simp [hy2.ne']
      ring
    have h2 : 1 - y ^ 2 / (2 + y) ^ 2 = (4 * (1 + y)) / (2 + y) ^ 2 := by
      field_simp [hy2.ne']
      ring
    simp only [nbUpperRate, h1, h2]
    rw [Real.log_div h2y2.ne' hy2.ne', Real.log_div hy2.ne' two_ne_zero,
      Real.log_div (by positivity) (sq_pos_of_pos hy2).ne',
      Real.log_mul (by norm_num) hy1.ne', Real.log_pow]
    have h2y2_log : Real.log (2 + 2 * y) = Real.log 2 + Real.log (1 + y) := by
      rw [show 2 + 2 * y = 2 * (1 + y) by ring, Real.log_mul two_ne_zero hy1.ne']
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      push_cast
      ring
    have ha_eq : a = r * y := (mul_div_cancel₀ a hr.ne').symm
    rw [h2y2_log, h4, ha_eq]
    push_cast
    ring
  rw [hrate_id]
  have hbound := mul_le_mul_of_nonpos_left (nbUpperRate_ge hy.le) (neg_nonpos.mpr hr.le)
  have hquad : -r * (y ^ 2 / (4 * (y + 1))) = -a ^ 2 / (4 * (a + r)) := by
    dsimp [y]
    field_simp [hr.ne']
  linarith

/-- **Lower-tail Chernoff bound for the symmetric negative binomial distribution**:
for real shape `r ≥ 0` and deviation `a ≥ 0`, the probability that a negative binomial variable
with parameters `(r, 1 / 2)` is at most `r - a` is at most `exp(-a² / (4(a + r)))`. -/
theorem negativeBinomialMeasure_half_real_le_le {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    (TauCeti.Probability.negativeBinomialMeasure r (1 / 2)).real {k : ℕ | (k : ℝ) ≤ r - a} ≤
      Real.exp (-a ^ 2 / (4 * (a + r))) := by
  set μ := TauCeti.Probability.negativeBinomialMeasure r (1 / 2)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr (by norm_num) (by norm_num)
  rcases ha.eq_or_lt with rfl | ha
  · simp only [neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])
  rcases lt_trichotomy r a with hlt | rfl | hgt
  · have hemp : {k : ℕ | (k : ℝ) ≤ r - a} = ∅ := by
      ext k
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hemp, measureReal_empty]
    exact Real.exp_nonneg _
  · have hzero : {k : ℕ | (k : ℝ) ≤ r - r} = {0} := by
      ext k
      simp
    rw [hzero, TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero
      hr (by norm_num) (by norm_num)]
    have hpow : ((1 / 2 : ℝ) ^ r) = Real.exp (-r * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
      congr 1
      ring
    rw [hpow, Real.exp_le_exp]
    have hlog2 : (1 / 8 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos zero_lt_two]
    have hquad : -r ^ 2 / (4 * (r + r)) = -r * (1 / 8) := by
      field_simp [ha.ne']
      norm_num
    rw [hquad]
    exact mul_le_mul_of_nonpos_left hlog2 (neg_nonpos.mpr hr)
  have hr0 : 0 < r := ha.trans hgt
  let y := a / r
  have hy0 : 0 < y := div_pos ha hr0
  have hy1 : y < 1 := (div_lt_one hr0).mpr hgt
  let t := Real.log ((2 * r - a) / (2 * (r - a)))
  have hnum_pos : 0 < 2 * r - a := by linarith
  have hden_pos : 0 < 2 * (r - a) := by linarith
  have hgt_one : 1 < (2 * r - a) / (2 * (r - a)) := by
    rw [one_lt_div hden_pos]
    linarith
  have ht : 0 ≤ t := (Real.log_pos hgt_one).le
  have hexp_t : Real.exp t = (2 * r - a) / (2 * (r - a)) :=
    Real.exp_log (div_pos hnum_pos hden_pos)
  have hexp_neg_t : Real.exp (-t) = (2 * (r - a)) / (2 * r - a) := by
    rw [Real.exp_neg, hexp_t, inv_div]
  have hdom : (1 - (1 / 2 : ℝ)) * Real.exp (-t) < 1 := by
    rw [hexp_neg_t]
    have hval : (1 - (1 / 2 : ℝ)) * ((2 * (r - a)) / (2 * r - a)) = (r - a) / (2 * r - a) := by
      field_simp [hnum_pos.ne']
      ring
    rw [hval, div_lt_one hnum_pos]
    linarith
  have hint : Integrable (fun k : ℕ ↦ Real.exp (t * -(k : ℝ))) μ := by
    have hiff := TauCeti.Probability.integrable_exp_mul_id_map_cast_negativeBinomialMeasure_iff
      hr0 (by norm_num : (0 : ℝ) < 1 / 2) (-t)
    have hcomp : ((fun x : ℝ ↦ Real.exp ((-t) * x)) ∘ (Nat.cast : ℕ → ℝ)) =
        fun k : ℕ ↦ Real.exp (t * -(k : ℝ)) := by
      funext k
      simp only [Function.comp_apply]
      ring_nf
    rw [← hcomp, ← (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff]
    exact hiff.mpr hdom
  have hset : {k : ℕ | (k : ℝ) ≤ r - a} = {k : ℕ | -(r - a) ≤ -(k : ℝ)} := by
    ext k
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  have hchernoff := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ)
    (X := fun k : ℕ ↦ -(k : ℝ)) (-(r - a)) ht hint
  have hmgf : mgf (fun k : ℕ ↦ -(k : ℝ)) μ t = Real.rpow ((2 - y) / 2) r := by
    have hneg : mgf (fun k : ℕ ↦ -(k : ℝ)) μ t = mgf (Nat.cast : ℕ → ℝ) μ (-t) :=
      ProbabilityTheory.mgf_neg (X := (Nat.cast : ℕ → ℝ))
    have hmap : mgf (Nat.cast : ℕ → ℝ) μ (-t) = mgf id (μ.map (Nat.cast : ℕ → ℝ)) (-t) :=
      congrFun (ProbabilityTheory.mgf_id_map
        (by fun_prop : AEMeasurable (Nat.cast : ℕ → ℝ) μ)).symm (-t)
    rw [hneg, hmap, TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure
      hr0.le (by norm_num) (by norm_num) hdom]
    congr 1
    rw [hexp_neg_t]
    dsimp [y]
    have hsub_ne : 2 * r - a - (2 - 1) * (r - a) ≠ 0 := by linarith
    field_simp [hr0.ne', hnum_pos.ne', hsub_ne]
    ring
  rw [hmgf] at hchernoff
  refine hchernoff.trans ?_
  have hexp_tilt : Real.exp (-t * -(r - a)) =
      Real.exp ((r - a) * Real.log ((2 - y) / (2 * (1 - y)))) := by
    congr 1
    dsimp [t, y]
    have hratio : (2 * r - a) / (2 * (r - a)) = (2 - a / r) / (2 * (1 - a / r)) := by
      field_simp [hr0.ne', hden_pos.ne']
    rw [hratio]
    ring
  have hrpow_eq : Real.rpow ((2 - y) / 2) r = Real.exp (r * Real.log ((2 - y) / 2)) := by
    change ((2 - y) / 2) ^ r = _
    rw [Real.rpow_def_of_pos (by linarith)]
    congr 1
    ring
  rw [hexp_tilt, hrpow_eq, ← Real.exp_add, Real.exp_le_exp]
  have hrate_id : (r - a) * Real.log ((2 - y) / (2 * (1 - y))) + r * Real.log ((2 - y) / 2) =
      -r * nbLowerRate y := by
    have hy1' : 0 < 1 - y := sub_pos.mpr hy1
    have hy2' : 0 < 2 - y := by linarith
    have ha_eq : a = r * y := (mul_div_cancel₀ a hr0.ne').symm
    simp only [nbLowerRate]
    rw [Real.log_div hy2'.ne' (by positivity), Real.log_mul (by norm_num) hy1'.ne',
      Real.log_div hy2'.ne' two_ne_zero, ha_eq]
    ring
  rw [hrate_id]
  have hbound := mul_le_mul_of_nonpos_left (nbLowerRate_ge hy0.le hy1) (neg_nonpos.mpr hr0.le)
  have hquad : -r * (y ^ 2 / (4 * (y + 1))) = -a ^ 2 / (4 * (a + r)) := by
    dsimp [y]
    field_simp [hr0.ne']
  linarith

/-- **Two-sided Chernoff bound for the symmetric negative binomial distribution**:
for real shape `r ≥ 0` and deviation `a ≥ 0`, the probability that a negative binomial variable
with parameters `(r, 1 / 2)` deviates from `r` by at least `a` is at most
`2 exp(-a² / (4(a + r)))`. -/
theorem negativeBinomialMeasure_half_real_abs_sub_ge_le {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    (TauCeti.Probability.negativeBinomialMeasure r (1 / 2)).real {k : ℕ | a ≤ |(k : ℝ) - r|} ≤
      2 * Real.exp (-a ^ 2 / (4 * (a + r))) := by
  let μ := TauCeti.Probability.negativeBinomialMeasure r (1 / 2)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr (by norm_num) (by norm_num)
  have hsub : {k : ℕ | a ≤ |(k : ℝ) - r|} ⊆
      {k : ℕ | r + a ≤ (k : ℝ)} ∪ {k : ℕ | (k : ℝ) ≤ r - a} := by
    intro k hk
    simp only [mem_ofPred_eq, mem_union] at hk ⊢
    rcases le_abs.mp hk with hge | hle
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  calc
    μ.real {k : ℕ | a ≤ |(k : ℝ) - r|}
      ≤ μ.real ({k : ℕ | r + a ≤ (k : ℝ)} ∪ {k : ℕ | (k : ℝ) ≤ r - a}) :=
        measureReal_mono hsub
    _ ≤ μ.real {k : ℕ | r + a ≤ (k : ℝ)} + μ.real {k : ℕ | (k : ℝ) ≤ r - a} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-a ^ 2 / (4 * (a + r))) + Real.exp (-a ^ 2 / (4 * (a + r))) :=
        add_le_add (negativeBinomialMeasure_half_real_ge_le hr ha)
          (negativeBinomialMeasure_half_real_le_le hr ha)
    _ = 2 * Real.exp (-a ^ 2 / (4 * (a + r))) := by ring

end ProbabilityTheory
