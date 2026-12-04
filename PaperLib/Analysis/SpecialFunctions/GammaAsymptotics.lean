module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Real Gamma Ratio Asymptotics, Real Beta Integrals, and 3D Radial Power-Law Integrals

This module develops three closely related analytic tools built on Stirling's sectorial
approximation (`TauCeti.abs_log_norm_Gamma_sub_stirling_le`), Euler's Beta–Gamma identity
(`Complex.betaIntegral_eq_Gamma_mul_div`), and polar integration on finite-dimensional normed
spaces (`TauCeti.integral_eq_integral_toSphere_integral_Ioi`):

1. **Real Stirling ratio asymptotics**: for every shift `a : ℝ`,
   `Real.log (Real.Gamma (x + a)) - Real.log (Real.Gamma x) - a * Real.log x → 0` and
   `Real.Gamma (x + a) / (Real.Gamma x * x ^ a) → 1` as `x → +∞`.
2. **Real Euler Beta integral**: for `0 < a` and `0 < b`,
   `∫ t in 0..1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
     Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)`.
3. **Three-dimensional radial and coordinate-weighted power-law integrals**: on
   `EuclideanSpace ℝ (Fin 3)`, `(1 + ‖v‖ ^ 2) ^ (-α)` is integrable if and only if `3 / 2 < α`,
   with exact Beta–Gamma evaluation `π ^ (3 / 2) * Γ(α - 3 / 2) / Γ(α)`, and for `5 / 2 < α`
   both `‖v‖ ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)` and each coordinate-squared weight
   `v i ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)` admit closed-form Gamma evaluations via the
   functional equation `Γ(z + 1) = z Γ(z)` and orthogonal coordinate-permutation symmetry.

## Main declarations

* `Real.tendsto_log_Gamma_add_sub_log_Gamma_sub_mul_log`: logarithmic Stirling asymptotic for
  `Real.Gamma (x + a) / Real.Gamma x` as `x → +∞`.
* `Real.tendsto_Gamma_add_one_div_Gamma_mul_self`: unit-shift benchmark limit
  `Real.Gamma (x + 1) / (Real.Gamma x * x) → 1`.
* `Real.betaIntegral_eq_Gamma_div`: Euler's Beta–Gamma identity on `(0, 1)` for positive real
  parameters.
* `Real.betaIntegral_one_one`, `Real.integral_beta_half_half`: elementary Beta integral evaluations
  at `(1, 1)` and `(1 / 2, 1 / 2)`.
* `MeasureTheory.integrable_one_add_norm_sq_rpow_three`,
  `MeasureTheory.integrable_norm_mul_one_add_norm_sq_rpow_three`,
  `MeasureTheory.integrable_norm_sq_mul_one_add_norm_sq_rpow_three_iff`: sharp integrability
  criteria `3 / 2 < α`, `2 < α`, and `5 / 2 < α` for radial power-law weights on
  `EuclideanSpace ℝ (Fin 3)`.
* `MeasureTheory.integral_one_add_norm_sq_rpow_three`: exact radial integral of
  `(1 + ‖v‖ ^ 2) ^ (-α)` on `EuclideanSpace ℝ (Fin 3)` for `3 / 2 < α`.
* `MeasureTheory.integral_norm_sq_mul_one_add_norm_sq_rpow_three`: exact integral of
  `‖v‖ ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)` on `EuclideanSpace ℝ (Fin 3)` for `5 / 2 < α`.
* `MeasureTheory.integrable_coord_mul_one_add_norm_sq_rpow_three`,
  `MeasureTheory.integral_coord_mul_one_add_norm_sq_rpow_three`,
  `MeasureTheory.integral_coord_sq_mul_one_add_norm_sq_rpow_three`: exact integrals of
  `v i * (1 + ‖v‖ ^ 2) ^ (-α)` (`= 0`, integrable for `2 < α`) and
  `v i ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)` for each coordinate `i : Fin 3`.
* `MeasureTheory.integral_one_add_norm_sq_rpow_neg_two_three`: benchmark evaluation
  `∫ v : EuclideanSpace ℝ (Fin 3), (1 + ‖v‖ ^ 2) ^ (-2) = π ^ 2`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Real

/-! ### Real Stirling ratio asymptotics -/

/-- Leading Stirling approximation to `Real.log (Real.Gamma y)` for `y > 0`. -/
private def realStirlingApprox (y : ℝ) : ℝ :=
  (y - 1 / 2) * Real.log y - y + Real.log (2 * π) / 2

/-- Specialization of `TauCeti.abs_log_norm_Gamma_sub_stirling_le` to the positive real axis
(sector angle `δ = π / 2`). -/
private theorem abs_log_Gamma_sub_realStirlingApprox_le {y : ℝ} (hy : 0 < y) :
    |Real.log (Real.Gamma y) - realStirlingApprox y| ≤ 2 / y := by
  have hδ0 : 0 < π / 2 := half_pos pi_pos
  have hδπ : π / 2 < π := half_lt_self pi_pos
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have harg : |(y : ℂ).arg| ≤ π - π / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hy.le, abs_zero]
    linarith [pi_pos]
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le hδ0 hδπ harg hyc
  have hnorm : ‖(y : ℂ)‖ = y := by
    rw [Complex.norm_real, Real.norm_of_nonneg hy.le]
  have hgamma : ‖Complex.Gamma (y : ℂ)‖ = Real.Gamma y := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hy).le]
  rw [hnorm, hgamma, Complex.ofReal_re, Complex.ofReal_im, Real.cos_pi_div_two] at hst
  simpa [realStirlingApprox] using hst

/-- The difference of leading Stirling approximations at `x + a` and `x` approaches `a * log x`
as `x → +∞`. -/
private theorem tendsto_realStirlingApprox_add_sub_sub_mul_log (a : ℝ) :
    Tendsto (fun x : ℝ ↦ realStirlingApprox (x + a) - realStirlingApprox x - a * Real.log x)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x * Real.log (1 + a / x)) atTop (𝓝 a) :=
    tendsto_mul_log_one_add_div_atTop a
  have h2 : Tendsto (fun x : ℝ ↦ (a - 1 / 2) * Real.log (1 + a / x)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + a / x)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ 1 + a / x) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_add (1 : ℝ)
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h0
    simpa using hlog.const_mul (a - 1 / 2)
  have hlim : Tendsto
      (fun x : ℝ ↦ x * Real.log (1 + a / x) - a + (a - 1 / 2) * Real.log (1 + a / x))
      atTop (𝓝 0) := by
    simpa using (h1.sub_const a).add h2
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (1 - a))] with x hx
  have hx1 : 1 < x := (le_max_left 1 (1 - a)).trans_lt hx
  have hxa1 : 1 < x + a := by linarith [(le_max_right 1 (1 - a)).trans_lt hx]
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hxa0 : 0 < x + a := zero_lt_one.trans hxa1
  have hdiv : 1 + a / x = (x + a) / x := by
    field_simp [hx0.ne']
  rw [hdiv, Real.log_div hxa0.ne' hx0.ne', realStirlingApprox, realStirlingApprox]
  ring

/-- **Logarithmic Stirling ratio asymptotic for `Real.Gamma`**: for every `a : ℝ`,
`log Γ(x + a) - log Γ(x) - a log x → 0` as `x → +∞`. -/
theorem tendsto_log_Gamma_add_sub_log_Gamma_sub_mul_log (a : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.log (Real.Gamma (x + a)) - Real.log (Real.Gamma x) - a * Real.log x)
      atTop (𝓝 0) := by
  have he1 : Tendsto (fun x : ℝ ↦ 2 / (x + a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have he2 : Tendsto (fun x : ℝ ↦ 2 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hst := tendsto_realStirlingApprox_add_sub_sub_mul_log a
  have hbound : Tendsto (fun x : ℝ ↦
      2 / (x + a) + 2 / x + |realStirlingApprox (x + a) - realStirlingApprox x - a * Real.log x|)
      atTop (𝓝 0) := by
    simpa using (he1.add he2).add hst.abs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hbound)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [eventually_gt_atTop (max 1 (1 - a))] with x hx
    have hx0 : 0 < x := by linarith [(le_max_left 1 (1 - a)).trans_lt hx]
    have hxa0 : 0 < x + a := by linarith [(le_max_right 1 (1 - a)).trans_lt hx]
    rw [Real.norm_eq_abs]
    have b1 := abs_log_Gamma_sub_realStirlingApprox_le hxa0
    have b2 := abs_log_Gamma_sub_realStirlingApprox_le hx0
    have hid : Real.log (Real.Gamma (x + a)) - Real.log (Real.Gamma x) - a * Real.log x =
        (Real.log (Real.Gamma (x + a)) - realStirlingApprox (x + a)) -
          (Real.log (Real.Gamma x) - realStirlingApprox x) +
          (realStirlingApprox (x + a) - realStirlingApprox x - a * Real.log x) := by ring
    rw [hid]
    calc
      |(Real.log (Real.Gamma (x + a)) - realStirlingApprox (x + a)) -
          (Real.log (Real.Gamma x) - realStirlingApprox x) +
          (realStirlingApprox (x + a) - realStirlingApprox x - a * Real.log x)|
        ≤ |(Real.log (Real.Gamma (x + a)) - realStirlingApprox (x + a)) -
            (Real.log (Real.Gamma x) - realStirlingApprox x)| +
            |realStirlingApprox (x + a) - realStirlingApprox x - a * Real.log x| :=
          abs_add_le _ _
      _ ≤ |Real.log (Real.Gamma (x + a)) - realStirlingApprox (x + a)| +
            |Real.log (Real.Gamma x) - realStirlingApprox x| +
            |realStirlingApprox (x + a) - realStirlingApprox x - a * Real.log x| := by
          gcongr
          exact abs_sub _ _
      _ ≤ 2 / (x + a) + 2 / x +
            |realStirlingApprox (x + a) - realStirlingApprox x - a * Real.log x| := by
          gcongr

/-- Unit-shift Stirling ratio limit for `Real.Gamma`:
`Γ(x + 1) / (Γ(x) * x) → 1` as `x → +∞`. -/
theorem tendsto_Gamma_add_one_div_Gamma_mul_self :
    Tendsto (fun x : ℝ ↦ Real.Gamma (x + 1) / (Real.Gamma x * x)) atTop (𝓝 1) := by
  have hexp : Tendsto (fun x : ℝ ↦
      Real.exp (Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma x) - 1 * Real.log x))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp
      (tendsto_log_Gamma_add_sub_log_Gamma_sub_mul_log 1)
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx1 : 0 < x + 1 := by linarith
  rw [one_mul, Real.exp_sub, Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos hx1),
    Real.exp_log (Real.Gamma_pos_of_pos hx), Real.exp_log hx, div_div]

/-! ### Real Euler Beta integral -/

/-- **Real Euler Beta integral**: for positive real parameters `a, b > 0`,
`∫ t in 0..1, t ^ (a - 1) * (1 - t) ^ (b - 1) = Γ(a) * Γ(b) / Γ(a + b)`. -/
theorem betaIntegral_eq_Gamma_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1)) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have hc := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) ha' hb'
  have hlhs : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    push_cast
    rw [Complex.ofReal_cpow ht0, Complex.ofReal_cpow ht1]
    push_cast
    rfl
  have hrhs : Complex.Gamma (a : ℂ) * Complex.Gamma (b : ℂ) / Complex.Gamma ((a : ℂ) + (b : ℂ)) =
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [hlhs, hrhs, Complex.ofReal_inj] at hc
  exact hc

/-- Benchmark evaluation of the real Beta integral at `(1, 1)`: `∫ t in 0..1, 1 = 1`. -/
theorem betaIntegral_one_one :
    (∫ t in (0 : ℝ)..1, t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) - 1)) = 1 := by
  rw [betaIntegral_eq_Gamma_div zero_lt_one zero_lt_one, Real.Gamma_one, one_mul,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one]

/-- Benchmark evaluation of the real Beta integral at `(1 / 2, 1 / 2)`:
`∫ t in 0..1, t ^ (-1 / 2) * (1 - t) ^ (-1 / 2) = π`. -/
theorem integral_beta_half_half :
    (∫ t in (0 : ℝ)..1, t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1)) = π := by
  rw [betaIntegral_eq_Gamma_div (by positivity) (by positivity),
    show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one,
    Real.Gamma_one_half_eq, Real.mul_self_sqrt pi_pos.le]

end Real

/-! ### Three-dimensional radial and coordinate-weighted power-law integrals -/

namespace MeasureTheory

/-- Local integrability of `r ↦ r ^ k * (1 + r ^ 2) ^ (-α)` on `(0, 1]` for every `k : ℕ`,
`α : ℝ`. -/
private theorem integrableOn_pow_mul_one_add_sq_rpow_Ioc (k : ℕ) (α : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * (1 + r ^ 2) ^ (-α)) (Ioc 0 1) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ k * (1 + r ^ 2) ^ (-α)) (Icc 0 1) := by
    refine (continuous_pow k).continuousOn.mul ?_
    refine ContinuousOn.rpow_const ?_ fun r _ ↦ Or.inl (by positivity)
    fun_prop
  exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Tail integrability criterion `(k + 1) / 2 < α` for `r ↦ r ^ k * (1 + r ^ 2) ^ (-α)` on
`(1, ∞)`. -/
private theorem integrableOn_pow_mul_one_add_sq_rpow_Ioi_one_iff {k : ℕ} {α : ℝ} :
    IntegrableOn (fun r : ℝ ↦ r ^ k * (1 + r ^ 2) ^ (-α)) (Ioi 1) ↔
      ((k : ℝ) + 1) / 2 < α := by
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ r ^ k * (1 + r ^ 2) ^ (-α))
      (volume.restrict (Ioi 1)) := by
    refine ((continuous_pow k).aestronglyMeasurable).mul ?_
    exact (((continuous_const.add (continuous_pow 2)).measurable).pow_const
      (-α)).aestronglyMeasurable
  constructor
  · intro hint
    have hpow : IntegrableOn (fun r : ℝ ↦ r ^ ((k : ℝ) - 2 * α)) (Ioi 1) := by
      refine (hint.const_mul (2 ^ max α 0)).mono' ?_ ?_
      · exact (measurable_id.pow_const _).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr1 : 1 < r := hr
        have hr0 : 0 < r := zero_lt_one.trans hr1
        have hpos : 0 < 1 + r ^ 2 := by positivity
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
        have hbase : 1 + r ^ 2 ≤ 2 * r ^ 2 := by nlinarith
        have h1 : 2 ^ (-max α 0) * (r ^ 2) ^ (-α) ≤ (1 + r ^ 2) ^ (-α) := by
          rcases le_total 0 α with hα | hα
          · rw [max_eq_left hα]
            calc
              2 ^ (-α) * (r ^ 2) ^ (-α) = (2 * r ^ 2) ^ (-α) :=
                (Real.mul_rpow zero_le_two (sq_nonneg r)).symm
              _ ≤ (1 + r ^ 2) ^ (-α) :=
                Real.rpow_le_rpow_of_nonpos hpos hbase (neg_nonpos.mpr hα)
          · rw [max_eq_right hα, neg_zero, Real.rpow_zero, one_mul]
            exact Real.rpow_le_rpow (sq_nonneg r) (by linarith) (neg_nonneg.mpr hα)
        have h2 : (r ^ 2) ^ (-α) = r ^ (-2 * α) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
          ring_nf
        have h3 : r ^ ((k : ℝ) - 2 * α) = r ^ k * r ^ (-2 * α) := by
          rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_natCast, neg_mul]
        have h2pos : (2 : ℝ) ^ max α 0 ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
        calc
          r ^ ((k : ℝ) - 2 * α) = r ^ k * r ^ (-2 * α) := h3
          _ = 2 ^ max α 0 * (r ^ k * (2 ^ (-max α 0) * (r ^ 2) ^ (-α))) := by
              rw [← h2, Real.rpow_neg zero_le_two]
              field_simp [h2pos]
          _ ≤ 2 ^ max α 0 * (r ^ k * (1 + r ^ 2) ^ (-α)) := by gcongr
    have hexp := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hpow
    linarith
  · intro hα
    have hdom : IntegrableOn (fun r : ℝ ↦ r ^ ((k : ℝ) - 2 * α)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr1 : 1 < r := hr
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0.le k) (Real.rpow_nonneg (by positivity) _))]
    have h1 : (1 + r ^ 2) ^ (-α) ≤ (r ^ 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr0) (by linarith) (by linarith)
    have h2 : (r ^ 2) ^ (-α) = r ^ (-2 * α) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
      ring_nf
    calc
      r ^ k * (1 + r ^ 2) ^ (-α) ≤ r ^ k * r ^ (-2 * α) := by
        rw [← h2]
        gcongr
      _ = r ^ ((k : ℝ) - 2 * α) := by
        rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_natCast, neg_mul]

/-- Radial integrability criterion `(k + 1) / 2 < α` on `(0, ∞)` for
`r ↦ r ^ k * (1 + r ^ 2) ^ (-α)`. -/
private theorem integrableOn_pow_mul_one_add_sq_rpow_Ioi_iff {k : ℕ} {α : ℝ} :
    IntegrableOn (fun r : ℝ ↦ r ^ k * (1 + r ^ 2) ^ (-α)) (Ioi 0) ↔
      ((k : ℝ) + 1) / 2 < α := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion, integrableOn_union]
  exact ⟨fun h ↦ integrableOn_pow_mul_one_add_sq_rpow_Ioi_one_iff.mp h.2,
    fun hα ↦ ⟨integrableOn_pow_mul_one_add_sq_rpow_Ioc k α,
      integrableOn_pow_mul_one_add_sq_rpow_Ioi_one_iff.mpr hα⟩⟩

/-- **Three-dimensional radial power-law integrability criterion**: on
`EuclideanSpace ℝ (Fin 3)`, the function `v ↦ (1 + ‖v‖ ^ 2) ^ (-α)` is integrable with
respect to Lebesgue volume if and only if `3 / 2 < α`. -/
theorem integrable_one_add_norm_sq_rpow_three {α : ℝ} :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖v‖ ^ 2) ^ (-α)) ↔ 3 / 2 < α := by
  have hrad := MeasureTheory.integrable_fun_norm_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) (f := fun r : ℝ ↦ (1 + r ^ 2) ^ (-α))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
  simp only [hdim, smul_eq_mul] at hrad
  rw [hrad, integrableOn_pow_mul_one_add_sq_rpow_Ioi_iff]
  norm_num

/-- **Norm-weighted 3D radial power-law integrability criterion**: on
`EuclideanSpace ℝ (Fin 3)`, `v ↦ ‖v‖ * (1 + ‖v‖ ^ 2) ^ (-α)` is integrable if and only if
`2 < α`. -/
theorem integrable_norm_mul_one_add_norm_sq_rpow_three {α : ℝ} :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * (1 + ‖v‖ ^ 2) ^ (-α)) ↔ 2 < α := by
  have hrad := MeasureTheory.integrable_fun_norm_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) (f := fun r : ℝ ↦ r * (1 + r ^ 2) ^ (-α))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
  simp only [hdim, smul_eq_mul] at hrad
  have hcongr : IntegrableOn (fun r : ℝ ↦ r ^ 2 * (r * (1 + r ^ 2) ^ (-α))) (Ioi 0) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ 3 * (1 + r ^ 2) ^ (-α)) (Ioi 0) :=
    integrableOn_congr_fun (fun r _ ↦ by ring) measurableSet_Ioi
  refine (hrad.trans hcongr).trans
    ((integrableOn_pow_mul_one_add_sq_rpow_Ioi_iff (k := 3)).trans ?_)
  norm_num

/-- **Norm-squared weighted 3D radial power-law integrability criterion**: on
`EuclideanSpace ℝ (Fin 3)`, `v ↦ ‖v‖ ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)` is integrable if and only if
`5 / 2 < α`. -/
theorem integrable_norm_sq_mul_one_add_norm_sq_rpow_three_iff {α : ℝ} :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)) ↔
      5 / 2 < α := by
  have hrad := MeasureTheory.integrable_fun_norm_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) (f := fun r : ℝ ↦ r ^ 2 * (1 + r ^ 2) ^ (-α))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
  simp only [hdim, smul_eq_mul] at hrad
  have hcongr : IntegrableOn (fun r : ℝ ↦ r ^ 2 * (r ^ 2 * (1 + r ^ 2) ^ (-α))) (Ioi 0) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ 4 * (1 + r ^ 2) ^ (-α)) (Ioi 0) :=
    integrableOn_congr_fun (fun r _ ↦ by ring) measurableSet_Ioi
  refine (hrad.trans hcongr).trans
    ((integrableOn_pow_mul_one_add_sq_rpow_Ioi_iff (k := 4)).trans ?_)
  norm_num

/-- Radial integral evaluation on `(0, ∞)` via the rational substitution `t = r ^ 2 / (1 + r ^ 2)`
and the real Euler Beta integral. -/
private theorem integral_Ioi_sq_mul_one_add_sq_rpow {α : ℝ} (hα : 3 / 2 < α) :
    (∫ r in Ioi (0 : ℝ), r ^ 2 * (1 + r ^ 2) ^ (-α)) =
      1 / 4 * Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (α - 3 / 2) / Real.Gamma α := by
  let φ : ℝ → ℝ := fun r ↦ r ^ 2 / (1 + r ^ 2)
  let φ' : ℝ → ℝ := fun r ↦ 2 * r / (1 + r ^ 2) ^ 2
  have hφ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' r) (Ioi 0) r := by
    intro r _
    have hd : HasDerivAt φ (φ' r) r := by
      refine ((hasDerivAt_pow 2 r).div
        ((hasDerivAt_pow 2 r).const_add 1) (by positivity)).congr_deriv ?_
      simp only [φ', Nat.cast_ofNat]
      ring
    exact hd.hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ h
    have h1 : 1 - φ r₁ = 1 / (1 + r₁ ^ 2) := by
      simp only [φ]
      field_simp [show (1 : ℝ) + r₁ ^ 2 ≠ 0 by positivity]
      ring
    have h2 : 1 - φ r₂ = 1 / (1 + r₂ ^ 2) := by
      simp only [φ]
      field_simp [show (1 : ℝ) + r₂ ^ 2 ≠ 0 by positivity]
      ring
    have h3 : 1 / (1 + r₁ ^ 2) = 1 / (1 + r₂ ^ 2) := by rw [← h1, ← h2, h]
    have h12 : 1 + r₁ ^ 2 = 1 + r₂ ^ 2 := by
      have := congrArg Inv.inv h3
      simpa only [one_div, inv_inv] using this
    have h4 : r₁ ^ 2 = r₂ ^ 2 := by linarith
    exact (sq_eq_sq₀ (mem_Ioi.mp hr₁).le (mem_Ioi.mp hr₂).le).mp h4
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨div_pos (sq_pos_of_pos hr) (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith)⟩
    · rintro ⟨ht0, ht1⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      refine ⟨Real.sqrt (t / (1 - t)), Real.sqrt_pos.mpr (div_pos ht0 h1t), ?_⟩
      simp only [φ, Real.sq_sqrt (div_nonneg ht0.le h1t.le)]
      field_simp [h1t.ne']
      ring
  let g : ℝ → ℝ := fun t ↦ t ^ ((3 : ℝ) / 2 - 1) * (1 - t) ^ ((α - 3 / 2) - 1)
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hφ_deriv hφ_inj g
  rw [hφ_img] at hcov
  have hcongr : (∫ r in Ioi (0 : ℝ), |φ' r| • g (φ r)) =
      2 * ∫ r in Ioi (0 : ℝ), r ^ 2 * (1 + r ^ 2) ^ (-α) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    set u := 1 + r ^ 2
    have hden : 0 < u := by positivity
    have habs : |φ' r| = 2 * r * u ^ (-2 : ℝ) := by
      rw [abs_of_pos (div_pos (by positivity) (by positivity))]
      simp only [φ', div_eq_mul_inv]
      congr 1
      rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hden.le]
      norm_num
    have h1 : (φ r) ^ ((3 : ℝ) / 2 - 1) = r * u ^ (-(1 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num]
      simp only [φ]
      rw [Real.div_rpow (sq_nonneg r) hden.le, ← Real.sqrt_eq_rpow (r ^ 2),
        Real.sqrt_sq hr0.le, div_eq_mul_inv, ← Real.rpow_neg hden.le]
      norm_num
    have h2 : (1 - φ r) ^ ((α - 3 / 2) - 1) = u ^ (-(α - 5 / 2)) := by
      have hsub : 1 - φ r = u⁻¹ := by
        simp only [φ, u]
        field_simp [hden.ne']
        ring
      rw [hsub, show α - 3 / 2 - 1 = α - 5 / 2 by ring, Real.inv_rpow hden.le,
        ← Real.rpow_neg hden.le]
    rw [smul_eq_mul, habs]
    dsimp only [g]
    rw [h1, h2]
    calc
      2 * r * u ^ (-2 : ℝ) * (r * u ^ (-(1 : ℝ) / 2) * u ^ (-(α - 5 / 2)))
        = 2 * (r * r) * (u ^ (-2 : ℝ) * (u ^ (-(1 : ℝ) / 2) * u ^ (-(α - 5 / 2)))) := by ring
      _ = 2 * r ^ 2 * u ^ (-2 + (-(1 : ℝ) / 2 + -(α - 5 / 2))) := by
          rw [sq, ← Real.rpow_add hden, ← Real.rpow_add hden]
      _ = 2 * (r ^ 2 * u ^ (-α)) := by
          rw [mul_assoc]
          congr 2
          ring_nf
  have hbeta : (∫ t in Ioo (0 : ℝ) 1, g t) =
      Real.Gamma (3 / 2) * Real.Gamma (α - 3 / 2) / Real.Gamma α := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [g]
    rw [Real.betaIntegral_eq_Gamma_div (by positivity) (by linarith)]
    ring_nf
  have hgamma32 : Real.Gamma (3 / 2) = 1 / 2 * Real.pi ^ ((1 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  rw [hcongr, hbeta, hgamma32] at hcov
  linarith [show 2 * (1 / 4 * Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (α - 3 / 2) / Real.Gamma α) =
      1 / 2 * Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (α - 3 / 2) / Real.Gamma α by ring]

/-- **Three-dimensional radial power-law integral**: for every `α > 3 / 2`,
`∫ v : EuclideanSpace ℝ (Fin 3), (1 + ‖v‖ ^ 2) ^ (-α) = π ^ (3 / 2) * Γ(α - 3 / 2) / Γ(α)`. -/
theorem integral_one_add_norm_sq_rpow_three {α : ℝ} (hα : 3 / 2 < α) :
    (∫ v : EuclideanSpace ℝ (Fin 3), (1 + ‖v‖ ^ 2) ^ (-α)) =
      Real.pi ^ ((3 : ℝ) / 2) * Real.Gamma (α - 3 / 2) / Real.Gamma α := by
  have hint := integrable_one_add_norm_sq_rpow_three.mpr hα
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
  have hray : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) •
        (1 + ‖r • (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2) ^ (-α)) =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * (1 + r ^ 2) ^ (-α) := by
    intro u
    rw [hdim]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere u
    rw [smul_eq_mul, norm_smul, hu, mul_one, Real.norm_of_nonneg (mem_Ioi.mp hr).le]
  simp_rw [hray]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
      (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [integral_const, smul_eq_mul, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, hvol, integral_Ioi_sq_mul_one_add_sq_rpow hα]
  have hpi : Real.pi * Real.pi ^ ((1 : ℝ) / 2) = Real.pi ^ ((3 : ℝ) / 2) := by
    calc
      Real.pi * Real.pi ^ ((1 : ℝ) / 2) = Real.pi ^ (1 : ℝ) * Real.pi ^ ((1 : ℝ) / 2) := by
        rw [Real.rpow_one]
      _ = Real.pi ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add Real.pi_pos 1 (1 / 2)).symm
      _ = Real.pi ^ ((3 : ℝ) / 2) := by norm_num
  calc
    3 * (Real.pi * 4 / 3) *
        (1 / 4 * Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (α - 3 / 2) / Real.Gamma α)
      = (Real.pi * Real.pi ^ ((1 : ℝ) / 2)) * Real.Gamma (α - 3 / 2) / Real.Gamma α := by ring
    _ = Real.pi ^ ((3 : ℝ) / 2) * Real.Gamma (α - 3 / 2) / Real.Gamma α := by rw [hpi]

/-- Pointwise decomposition `‖v‖ ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α) = (1 + ‖v‖ ^ 2) ^ (-(α - 1)) -
(1 + ‖v‖ ^ 2) ^ (-α)` on `EuclideanSpace ℝ (Fin 3)`. -/
private theorem norm_sq_mul_one_add_norm_sq_rpow_eq_sub
    (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α) =
      (1 + ‖v‖ ^ 2) ^ (-(α - 1)) - (1 + ‖v‖ ^ 2) ^ (-α) := by
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  rw [show -(α - 1) = -α + 1 by ring, Real.rpow_add_one hpos.ne']
  ring

/-- Integrability of `v ↦ ‖v‖ ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)` on `EuclideanSpace ℝ (Fin 3)` for
`5 / 2 < α`. -/
private theorem integrable_norm_sq_mul_one_add_norm_sq_rpow_three {α : ℝ} (hα : 5 / 2 < α) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)) := by
  have h1 := integrable_one_add_norm_sq_rpow_three.mpr (by linarith : 3 / 2 < α - 1)
  have h2 := integrable_one_add_norm_sq_rpow_three.mpr (by linarith : 3 / 2 < α)
  exact (h1.sub h2).congr (ae_of_all _ fun v ↦ (norm_sq_mul_one_add_norm_sq_rpow_eq_sub α v).symm)

/-- **Norm-squared weighted 3D radial power-law integral**: for every `α > 5 / 2`,
`∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α) =
  (3 / 2) * π ^ (3 / 2) * Γ(α - 5 / 2) / Γ(α)`. -/
theorem integral_norm_sq_mul_one_add_norm_sq_rpow_three {α : ℝ} (hα : 5 / 2 < α) :
    (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)) =
      3 / 2 * Real.pi ^ ((3 : ℝ) / 2) * Real.Gamma (α - 5 / 2) / Real.Gamma α := by
  have h1 := integrable_one_add_norm_sq_rpow_three.mpr (by linarith : 3 / 2 < α - 1)
  have h2 := integrable_one_add_norm_sq_rpow_three.mpr (by linarith : 3 / 2 < α)
  simp_rw [norm_sq_mul_one_add_norm_sq_rpow_eq_sub α]
  rw [MeasureTheory.integral_sub h1 h2,
    integral_one_add_norm_sq_rpow_three (by linarith : 3 / 2 < α - 1),
    integral_one_add_norm_sq_rpow_three (by linarith : 3 / 2 < α)]
  have hsub : α - 1 - 3 / 2 = α - 5 / 2 := by ring
  have hg1 : Real.Gamma (α - 3 / 2) = (α - 5 / 2) * Real.Gamma (α - 5 / 2) := by
    conv_lhs => rw [show α - 3 / 2 = (α - 5 / 2) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  have hg2 : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  have hga1 : Real.Gamma (α - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hga : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have ha1 : α - 1 ≠ 0 := by linarith
  rw [hsub, hg1, hg2]
  field_simp [hga1, hga, ha1]
  ring

/-- Integrability of `v ↦ v i ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)` on `EuclideanSpace ℝ (Fin 3)` for
`5 / 2 < α`. -/
private theorem integrable_coord_sq_mul_one_add_norm_sq_rpow_three
    {α : ℝ} (hα : 5 / 2 < α) (i : Fin 3) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)) := by
  refine (integrable_norm_sq_mul_one_add_norm_sq_rpow_three hα).mono' ?_ ?_
  · fun_prop
  · refine ae_of_all _ fun v ↦ ?_
    have hvi : v i ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : |v i| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v i)
      nlinarith [abs_nonneg (v i), sq_abs (v i)]
    have hfac : 0 ≤ (1 + ‖v‖ ^ 2) ^ (-α) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hfac)]
    gcongr

/-- **Coordinate-squared weighted 3D radial power-law integral**: for every `α > 5 / 2` and
every coordinate index `i : Fin 3`,
`∫ v : EuclideanSpace ℝ (Fin 3), v i ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α) =
  (1 / 2) * π ^ (3 / 2) * Γ(α - 5 / 2) / Γ(α)`. -/
theorem integral_coord_sq_mul_one_add_norm_sq_rpow_three {α : ℝ} (hα : 5 / 2 < α) (i : Fin 3) :
    (∫ v : EuclideanSpace ℝ (Fin 3), v i ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)) =
      1 / 2 * Real.pi ^ ((3 : ℝ) / 2) * Real.Gamma (α - 5 / 2) / Real.Gamma α := by
  have hsymm : ∀ j : Fin 3,
      (∫ v : EuclideanSpace ℝ (Fin 3), v j ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)) =
      (∫ v : EuclideanSpace ℝ (Fin 3), v i ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)) := by
    intro j
    let e := LinearIsometryEquiv.piLpCongrLeft (2 : ENNReal) ℝ ℝ (Equiv.swap i j)
    have hmp : MeasurePreserving e volume volume := e.measurePreserving
    have hcomp := hmp.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α))
    refine hcomp.symm.trans (integral_congr_ae (ae_of_all _ fun v ↦ ?_))
    have hej : (e v) j = v i := by
      simp [e, LinearIsometryEquiv.piLpCongrLeft]
    dsimp only
    rw [hej, e.norm_map]
  have hint0 := integrable_coord_sq_mul_one_add_norm_sq_rpow_three hα 0
  have hint1 := integrable_coord_sq_mul_one_add_norm_sq_rpow_three hα 1
  have hint2 := integrable_coord_sq_mul_one_add_norm_sq_rpow_three hα 2
  have hsum : ∑ j : Fin 3, (∫ v : EuclideanSpace ℝ (Fin 3), v j ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α) := by
    rw [Fin.sum_univ_three, ← MeasureTheory.integral_add hint0 hint1]
    have hadd12 :
        (∫ v : EuclideanSpace ℝ (Fin 3),
          v 0 ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α) + v 1 ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)) +
        (∫ v : EuclideanSpace ℝ (Fin 3), v 2 ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)) =
        ∫ v : EuclideanSpace ℝ (Fin 3),
          (v 0 ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α) + v 1 ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)) +
            v 2 ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α) :=
      (MeasureTheory.integral_add (hint0.add hint1) hint2).symm
    rw [hadd12]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hnorm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = ‖v‖ ^ 2 := by
      have hsq := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 3 ↦ ℝ) v
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsq
      linarith
    calc
      v 0 ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α) + v 1 ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α) +
          v 2 ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)
        = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (1 + ‖v‖ ^ 2) ^ (-α) := by ring
      _ = ‖v‖ ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α) := by rw [hnorm]
  simp_rw [hsymm] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  rw [integral_norm_sq_mul_one_add_norm_sq_rpow_three hα] at hsum
  calc
    (∫ v : EuclideanSpace ℝ (Fin 3), v i ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α))
      = (3 * ∫ v : EuclideanSpace ℝ (Fin 3), v i ^ 2 * (1 + ‖v‖ ^ 2) ^ (-α)) / 3 := by ring
    _ = (3 / 2 * Real.pi ^ ((3 : ℝ) / 2) * Real.Gamma (α - 5 / 2) / Real.Gamma α) / 3 := by
        rw [hsum]
    _ = 1 / 2 * Real.pi ^ ((3 : ℝ) / 2) * Real.Gamma (α - 5 / 2) / Real.Gamma α := by ring

/-- **Coordinate-linear integrability** on `EuclideanSpace ℝ (Fin 3)`:
`v ↦ v i * (1 + ‖v‖ ^ 2) ^ (-α)` is integrable whenever `2 < α`. -/
theorem integrable_coord_mul_one_add_norm_sq_rpow_three {α : ℝ} (hα : 2 < α) (i : Fin 3) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i * (1 + ‖v‖ ^ 2) ^ (-α)) := by
  refine (integrable_norm_mul_one_add_norm_sq_rpow_three.mpr hα).mono' ?_ ?_
  · fun_prop
  · refine ae_of_all _ fun v ↦ ?_
    have hvi : |v i| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v i)
    have hfac : 0 ≤ (1 + ‖v‖ ^ 2) ^ (-α) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfac]
    gcongr

/-- **Coordinate-linear weighted 3D radial power-law integral**: for every `α : ℝ` and every
coordinate index `i : Fin 3`, `∫ v : EuclideanSpace ℝ (Fin 3), v i * (1 + ‖v‖ ^ 2) ^ (-α) = 0`.
(For `2 < α`, the integrand is genuinely integrable by
`integrable_coord_mul_one_add_norm_sq_rpow_three`.) -/
theorem integral_coord_mul_one_add_norm_sq_rpow_three (α : ℝ) (i : Fin 3) :
    (∫ v : EuclideanSpace ℝ (Fin 3), v i * (1 + ‖v‖ ^ 2) ^ (-α)) = 0 := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ v i * (1 + ‖v‖ ^ 2) ^ (-α)
  have hodd : ∫ v : EuclideanSpace ℝ (Fin 3), f (-v) = ∫ v : EuclideanSpace ℝ (Fin 3), f v :=
    (Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))).integral_comp
      (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 3))).measurableEmbedding f
  have hneg : (fun v : EuclideanSpace ℝ (Fin 3) ↦ f (-v)) = fun v ↦ -f v := by
    ext v
    simp only [f, PiLp.neg_apply, norm_neg]
    ring
  rw [hneg, integral_neg] at hodd
  linarith

/-- Benchmark evaluation of the 3D Lorentzian kernel at `α = 2`:
`∫ v : EuclideanSpace ℝ (Fin 3), (1 + ‖v‖ ^ 2) ^ (-2) = π ^ 2`. -/
theorem integral_one_add_norm_sq_rpow_neg_two_three :
    (∫ v : EuclideanSpace ℝ (Fin 3), (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) = Real.pi ^ 2 := by
  rw [integral_one_add_norm_sq_rpow_three (by norm_num),
    show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, Real.Gamma_two, div_one,
    Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos (3 / 2) (1 / 2)]
  norm_num

end MeasureTheory

end
