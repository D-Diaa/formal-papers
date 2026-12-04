module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBesselHolographic

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Near-Origin Recurrence, Integrals, and Dipole Asymptotics of `Real.besselK`

This module establishes the order-two recurrence, reciprocal derivative, second-order radial
relation, near-origin weighted integrability, and exact `z^2 log(z / 2)` dipole expansion for
Macdonald's modified Bessel functions `Real.besselK`.

## Main declarations

* `Real.besselK_two_eq`: recurrence `K_2(x) = K_0(x) + (2 / x) K_1(x)` for `0 < x`.
* `Real.hasDerivAt_besselK_one_div`: derivative `(K_1(u) / u)' = -K_2(x) / x` at `0 < x`.
* `Real.besselK_zero_second_deriv_sub`: second-order Bessel identity
  `K_0''(x) - K_0'(x) / x = K_2(x)` for `0 < x`.
* `Real.integrableOn_mul_besselK_zero`: near-origin integrability of `u ↦ u K_0(u)` on `(0, z]`.
* `Real.one_sub_mul_besselK_one_eq_integral`: exact integral representation
  `1 - z K_1(z) = ∫ u in Ioc 0 z, u K_0(u)` for `0 < z`.
* `Real.tendsto_one_sub_mul_besselK_one_div_sq_add_log_nhdsGT_zero`: near-origin logarithmic
  dipole expansion `(1 - z K_1(z)) / z^2 + (1 / 2) * (log (z / 2) + γ - 1 / 2) → 0` as `z → 0⁺`.
* `Real.besselK_two_pos`, `Real.not_integrableOn_besselK_zero_div_Ioc`: positivity of `K_2` and
  sharpness witness showing `u ↦ K_0(u) / u` fails to be integrable on `(0, 1]`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Real

/-! ### Recurrence and derivative identities -/

/-- Order-two contiguous recurrence `K_2(x) = K_0(x) + (2 / x) K_1(x)` for `0 < x`. -/
theorem besselK_two_eq {x : ℝ} (hx : 0 < x) :
    besselK 2 x = besselK 0 x + 2 / x * besselK 1 x := by
  have h := besselK_add_one_sub_besselK_sub_one 1 hx
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num, mul_one] at h
  linarith

/-- Derivative of `u ↦ K_1(u) / u` on `(0, ∞)`: `(K_1(u) / u)' = -K_2(x) / x` at `x > 0`. -/
theorem hasDerivAt_besselK_one_div {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ ↦ besselK 1 u / u) (-besselK 2 x / x) x := by
  have h1 := hasDerivAt_besselK 1 hx
  rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at h1
  refine (h1.div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
  have h0 : besselK 0 x = besselK 2 x - 2 / x * besselK 1 x := by linarith [besselK_two_eq hx]
  rw [h0]
  field_simp [hx.ne']
  ring

/-- Second-order radial Bessel identity `K_0''(x) - K_0'(x) / x = K_2(x)` for `0 < x`. -/
theorem besselK_zero_second_deriv_sub {x : ℝ} (hx : 0 < x) :
    deriv (deriv (besselK 0)) x - deriv (besselK 0) x / x = besselK 2 x := by
  have hev : deriv (besselK 0) =ᶠ[𝓝 x] fun y ↦ -besselK 1 y := by
    filter_upwards [eventually_gt_nhds hx] with y hy using (hasDerivAt_besselK_zero hy).deriv
  have hd1 := (hasDerivAt_besselK 1 hx).neg.congr_of_eventuallyEq hev
  rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at hd1
  rw [hd1.deriv, (hasDerivAt_besselK_zero hx).deriv, besselK_two_eq hx]
  ring

/-! ### Near-origin weighted integrability and integral representation -/

private lemma integrableOn_Ioc_of_continuousOn_Ioi_of_tendsto_zero {g : ℝ → ℝ} {z : ℝ}
    (hz : 0 < z) (hg_cont : ContinuousOn g (Ioi 0)) (hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    IntegrableOn g (Ioc 0 z) := by
  have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖g u‖ < 1 := by
    simpa [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hg_lim 1 zero_lt_one
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨δ, hδ, hδ_bound⟩ := h1
  let a : ℝ := min (δ / 2) z
  have ha0 : 0 < a := lt_min (half_pos hδ) hz
  have haz : a ≤ z := min_le_right _ _
  have haδ : a < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hint1 : IntegrableOn g (Ioc 0 a) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 a) :=
      integrableOn_const (measure_Ioc_lt_top.ne)
    refine hconst.mono' ((hg_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Ioc 0 a)
    have hu_ball : u ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
      exact hu.2.trans_lt haδ
    exact (hδ_bound hu_ball hu.1).le
  have hint2 : IntegrableOn g (Ioc a z) := by
    have hsub : Icc a z ⊆ Ioi 0 := fun u hu ↦ ha0.trans_le hu.1
    exact ((hg_cont.mono hsub).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← Ioc_union_Ioc_eq_Ioc ha0.le haz]
  exact hint1.union hint2

private lemma tendsto_mul_log_div_two_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ u * log (u / 2)) (𝓝[>] 0) (𝓝 0) := by
  have hhalf : Tendsto (fun u : ℝ ↦ u / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hu ↦ half_pos hu⟩
  have hlog : Tendsto (fun w : ℝ ↦ log w * w ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero one_pos
  have h2 := (hlog.comp hhalf).const_mul 2
  rw [mul_zero] at h2
  refine h2.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
  dsimp only [Function.comp_def]
  rw [rpow_one]
  ring

private lemma tendsto_mul_besselK_zero_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ u * besselK 0 u) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousWithinAt
  have hsum : Tendsto (fun u : ℝ ↦ u * (besselK 0 u + log (u / 2)) - u * log (u / 2))
      (𝓝[>] 0) (𝓝 (0 * (-eulerMascheroniConstant) - 0)) :=
    (hid.mul PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero).sub
      tendsto_mul_log_div_two_nhdsGT_zero
  rw [zero_mul, sub_zero] at hsum
  refine hsum.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
  ring

/-- Integrability of `u ↦ u * K_0(u)` on `(0, z]` for `0 < z`. -/
theorem integrableOn_mul_besselK_zero {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ ↦ u * besselK 0 u) (Ioc 0 z) :=
  integrableOn_Ioc_of_continuousOn_Ioi_of_tendsto_zero hz
    (continuousOn_id.mul (contDiffOn_besselK_Ioi 0).continuousOn)
    tendsto_mul_besselK_zero_nhdsGT_zero

private lemma tendsto_intervalIntegral_nhdsGT_zero {f : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hf : IntegrableOn f (Ioc 0 z)) :
    Tendsto (fun ε : ℝ ↦ ∫ u in ε..z, f u) (𝓝[>] 0) (𝓝 (∫ u in Ioc 0 z, f u)) := by
  let F : ℝ → ℝ → ℝ := fun ε u ↦ Set.indicator (Ioc ε z) f u
  have hdom : Tendsto (fun ε : ℝ ↦ ∫ u in Ioc 0 z, F ε u) (𝓝[>] 0)
      (𝓝 (∫ u in Ioc 0 z, f u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖f u‖)
      (Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun u ↦
        norm_indicator_le_norm_self f u) hf.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Ioc 0 z)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε u = f u := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu.1)] with ε (hε : ε < u)
      dsimp only [F]
      exact Set.indicator_of_mem (s := Ioc ε z) ⟨hε, hu.2⟩ f
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz)] with ε (hε0 : 0 < ε) (hεz : ε < z)
  have hinter : Ioc (0 : ℝ) z ∩ Ioc ε z = Ioc ε z := by
    ext u
    simp only [mem_inter_iff, mem_Ioc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hε0.trans h.1, h.2⟩, h⟩⟩
  rw [intervalIntegral.integral_of_le hεz.le, setIntegral_indicator measurableSet_Ioc, hinter]

/-- Exact integral representation `1 - z K_1(z) = ∫ u in Ioc 0 z, u K_0(u)` for `0 < z`. -/
theorem one_sub_mul_besselK_one_eq_integral {z : ℝ} (hz : 0 < z) :
    1 - z * besselK 1 z = ∫ u in Ioc 0 z, u * besselK 0 u := by
  have hint := integrableOn_mul_besselK_zero hz
  have hlhs := tendsto_intervalIntegral_nhdsGT_zero hz hint
  have h1 : Tendsto (fun ε : ℝ ↦ ε * besselK 1 ε) (𝓝[>] 0) (𝓝 1) := by
    have hlim := tendsto_rpow_mul_besselK_nhdsGT_zero (ν := 1) one_pos
    rw [sub_self, rpow_zero, Gamma_one, mul_one] at hlim
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
    rw [rpow_one]
  have hrhs : Tendsto (fun ε : ℝ ↦ ε * besselK 1 ε - z * besselK 1 z) (𝓝[>] 0)
      (𝓝 (1 - z * besselK 1 z)) := h1.sub_const (z * besselK 1 z)
  have heq : (fun ε : ℝ ↦ ∫ u in ε..z, u * besselK 0 u) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ε * besselK 1 ε - z * besselK 1 z := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz)] with ε (hε0 : 0 < ε) (hεz : ε < z)
    have hderiv : ∀ u ∈ uIcc ε z, HasDerivAt (fun t : ℝ ↦ -(t * besselK 1 t))
        (u * besselK 0 u) u := by
      intro u hu
      rw [uIcc_of_le hεz.le] at hu
      exact (hasDerivAt_mul_besselK_one (hε0.trans_le hu.1)).fun_neg.congr_deriv (by ring)
    have hint_iv : IntervalIntegrable (fun u : ℝ ↦ u * besselK 0 u) volume ε z := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hεz.le]
      exact (continuousOn_id.mul (contDiffOn_besselK_Ioi 0).continuousOn).mono
        fun u hu ↦ hε0.trans_le hu.1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
    ring
  exact (tendsto_nhds_unique (hlhs.congr' heq) hrhs).symm

/-! ### Near-origin dipole logarithmic asymptotic -/

private lemma integrableOn_mul_neg_log_sub_gamma {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ ↦ u * (-log (u / 2) - eulerMascheroniConstant)) (Ioc 0 z) := by
  refine integrableOn_Ioc_of_continuousOn_Ioi_of_tendsto_zero hz ?_ ?_
  · refine continuousOn_id.mul ?_
    refine (ContinuousOn.neg ?_).sub continuousOn_const
    exact continuousOn_log.comp (continuousOn_id.div_const 2) fun u hu ↦ (half_pos hu).ne'
  · have hlim : Tendsto (fun u : ℝ ↦ -(u * log (u / 2)) - u * eulerMascheroniConstant)
        (𝓝[>] 0) (𝓝 (-0 - 0 * eulerMascheroniConstant)) :=
      tendsto_mul_log_div_two_nhdsGT_zero.neg.sub
        (continuous_id.continuousWithinAt.mul_const _)
    rw [neg_zero, zero_mul, sub_zero] at hlim
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
    ring

private lemma integral_Ioc_mul_neg_log_sub_gamma {z : ℝ} (hz : 0 < z) :
    ∫ u in Ioc 0 z, u * (-log (u / 2) - eulerMascheroniConstant) =
      -(z ^ 2 / 2) * (log (z / 2) + eulerMascheroniConstant - 1 / 2) := by
  let F : ℝ → ℝ := fun u ↦ -(u ^ 2 / 2) * (log (u / 2) + eulerMascheroniConstant - 1 / 2)
  have hlhs := tendsto_intervalIntegral_nhdsGT_zero hz (integrableOn_mul_neg_log_sub_gamma hz)
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := continuous_id.continuousWithinAt
    have hmul : Tendsto (fun ε : ℝ ↦ -(ε / 2) * (ε * log (ε / 2)) -
        ((eulerMascheroniConstant - 1 / 2) / 2) * (ε * ε)) (𝓝[>] 0)
        (𝓝 (-(0 / 2) * 0 - ((eulerMascheroniConstant - 1 / 2) / 2) * (0 * 0))) :=
      (((hid.div_const 2).neg).mul tendsto_mul_log_div_two_nhdsGT_zero).sub
        ((hid.mul hid).const_mul _)
    rw [zero_div, neg_zero, zero_mul, mul_zero, sub_zero] at hmul
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
    dsimp [F]; ring
  have hrhs : Tendsto (fun ε : ℝ ↦ F z - F ε) (𝓝[>] 0) (𝓝 (F z)) := by
    simpa using hF0.const_sub (F z)
  have heq : (fun ε : ℝ ↦ ∫ u in ε..z, u * (-log (u / 2) - eulerMascheroniConstant)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ F z - F ε := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz)] with ε (hε0 : 0 < ε) (hεz : ε < z)
    have hderiv : ∀ u ∈ uIcc ε z, HasDerivAt F
        (u * (-log (u / 2) - eulerMascheroniConstant)) u := by
      intro u hu
      rw [uIcc_of_le hεz.le] at hu
      have hu0 : 0 < u := hε0.trans_le hu.1
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-u) u :=
        (((hasDerivAt_pow 2 u).div_const 2).fun_neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ log (t / 2) + eulerMascheroniConstant - 1 / 2)
          u⁻¹ u := by
        have hl : HasDerivAt (fun t : ℝ ↦ log (t / 2)) ((u / 2)⁻¹ * (1 / 2)) u :=
          HasDerivAt.comp u (hasDerivAt_log (half_pos hu0).ne') ((hasDerivAt_id' u).div_const 2)
        refine ((hl.add_const _).sub_const _).congr_deriv ?_
        field_simp [hu0.ne']
      refine (h1.mul h2).congr_deriv ?_
      field_simp [hu0.ne']
      ring
    have hint_iv : IntervalIntegrable
        (fun u : ℝ ↦ u * (-log (u / 2) - eulerMascheroniConstant)) volume ε z := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hεz.le]
      refine continuousOn_id.mul ((ContinuousOn.neg ?_).sub continuousOn_const)
      exact continuousOn_log.comp (continuousOn_id.div_const 2)
        fun u hu ↦ (half_pos (hε0.trans_le hu.1)).ne'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
  exact tendsto_nhds_unique (hlhs.congr' heq) hrhs

private lemma integral_Ioc_id_eq {z : ℝ} (hz : 0 < z) :
    ∫ u in Ioc 0 z, u = z ^ 2 / 2 := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) z, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
    intro u _
    exact ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
  rw [← intervalIntegral.integral_of_le hz.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable 0 z)]
  ring

/-- Near-origin logarithmic dipole expansion:
`(1 - z K_1(z)) / z^2 + (1 / 2) * (log (z / 2) + γ - 1 / 2) → 0` as `z → 0⁺`. -/
theorem tendsto_one_sub_mul_besselK_one_div_sq_add_log_nhdsGT_zero :
    Tendsto (fun z : ℝ ↦ (1 - z * besselK 1 z) / z ^ 2 +
      (1 / 2) * (log (z / 2) + eulerMascheroniConstant - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
  let err : ℝ → ℝ := fun u ↦ besselK 0 u + log (u / 2) + eulerMascheroniConstant
  have herr_lim : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    simpa [err, add_assoc] using PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero.add_const
      eulerMascheroniConstant
  have hrem : Tendsto (fun z : ℝ ↦ (∫ u in Ioc 0 z, u * err u) / z ^ 2) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have herr_ev : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖err u‖ < ε := by
      have h := Metric.tendsto_nhds.mp herr_lim ε hε
      simpa [Real.dist_eq, sub_zero] using h
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at herr_ev
    obtain ⟨δ, hδ, hδ_bound⟩ := herr_ev
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with z (hz0 : 0 < z) (hzδ : z < δ)
    have hint_err : IntegrableOn (fun u : ℝ ↦ u * err u) (Ioc 0 z) := by
      have h1 := integrableOn_mul_besselK_zero hz0
      have h2 := integrableOn_mul_neg_log_sub_gamma hz0
      refine (h1.sub h2).congr_fun (fun u _ ↦ ?_) measurableSet_Ioc
      dsimp [err]; ring
    have h_id : IntegrableOn (fun u : ℝ ↦ u) (Ioc 0 z) := continuous_id.integrableOn_Ioc
    have hmaj : IntegrableOn (fun u : ℝ ↦ ε * u) (Ioc 0 z) := h_id.const_mul ε
    have hnorm_le : ‖∫ u in Ioc 0 z, u * err u‖ ≤ ∫ u in Ioc 0 z, ε * u := by
      refine norm_integral_le_of_norm_le hmaj ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Ioc 0 z)
      have hu_ball : u ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
        exact hu.2.trans_lt hzδ
      have herr_le : ‖err u‖ ≤ ε := (hδ_bound hu_ball hu.1).le
      rw [norm_mul, Real.norm_of_nonneg hu.1.le, mul_comm]
      exact mul_le_mul_of_nonneg_right herr_le hu.1.le
    have hval : ∫ u in Ioc 0 z, ε * u = ε * (z ^ 2 / 2) := by
      rw [integral_const_mul, integral_Ioc_id_eq hz0]
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs, norm_div, Real.norm_of_nonneg (sq_nonneg z)]
    calc ‖∫ u in Ioc 0 z, u * err u‖ / z ^ 2
        ≤ (ε * (z ^ 2 / 2)) / z ^ 2 := div_le_div_of_nonneg_right (hnorm_le.trans_eq hval)
          (sq_nonneg z)
      _ = ε / 2 := by field_simp [hz0.ne']
      _ < ε := half_lt_self hε
  refine hrem.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  have h1 := integrableOn_mul_neg_log_sub_gamma hz
  have h2 : IntegrableOn (fun u : ℝ ↦ u * err u) (Ioc 0 z) := by
    refine ((integrableOn_mul_besselK_zero hz).sub h1).congr_fun (fun u _ ↦ ?_) measurableSet_Ioc
    dsimp [err]; ring
  have hdecomp : ∫ u in Ioc 0 z, u * besselK 0 u =
      (∫ u in Ioc 0 z, u * (-log (u / 2) - eulerMascheroniConstant)) +
        ∫ u in Ioc 0 z, u * err u := by
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    dsimp [err]; ring
  rw [one_sub_mul_besselK_one_eq_integral hz, hdecomp, integral_Ioc_mul_neg_log_sub_gamma hz]
  field_simp [hz.ne']
  ring

/-! ### Positivity and non-integrability sharpness witnesses -/

/-- Positivity witness: `K_2(x) > 0` for all `0 < x`. -/
theorem besselK_two_pos {x : ℝ} (hx : 0 < x) : 0 < besselK 2 x :=
  besselK_pos 2 hx

/-- Sharpness witness: `u ↦ K_0(u) / u` is not integrable on `(0, 1]`. -/
theorem not_integrableOn_besselK_zero_div_Ioc :
    ¬ IntegrableOn (fun u : ℝ ↦ besselK 0 u / u) (Ioc 0 1) := by
  intro hint
  have hk1 : 0 < besselK 0 1 := besselK_pos 0 zero_lt_one
  have hinv_int : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioc 0 1) := by
    refine (hint.const_mul (besselK 0 1)⁻¹).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Ioc 0 1)
    have hmono : besselK 0 1 ≤ besselK 0 u := besselK_anti_right 0 hu.1 hu.2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hu.1.le), div_eq_mul_inv, ← mul_assoc]
    calc u⁻¹ = 1 * u⁻¹ := (one_mul _).symm
      _ = ((besselK 0 1)⁻¹ * besselK 0 1) * u⁻¹ := by rw [inv_mul_cancel₀ hk1.ne']
      _ ≤ ((besselK 0 1)⁻¹ * besselK 0 u) * u⁻¹ := by
        gcongr
        exact inv_nonneg.mpr hu.1.le
  have hiv := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_int
  rcases intervalIntegrable_inv_iff.mp hiv with h01 | h0_nmem
  · norm_num at h01
  · exact h0_nmem (left_mem_uIcc)

end Real
