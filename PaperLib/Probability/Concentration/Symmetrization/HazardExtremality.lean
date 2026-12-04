module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Continuous and Discrete Hazard-Rate Extremality

Extremal characterizations of the exponential distribution on $[0, \infty)$ and the geometric
distribution on $\mathbb{N}$ under one-sided hazard-rate bounds:

1. **Continuous half-line hazard-rate extremality**: for a continuous nonnegative density
   $\varphi$ on $[0, \infty)$ with $\int_0^\infty \varphi(z)\,\mathrm{d}z = 1$ and hazard rate
   $\varphi(z) / \int_z^\infty \varphi(t)\,\mathrm{d}t \le 1$, the survival function dominates
   $e^{-z}$, the second moment is at least $2$, $\int_0^\infty \varphi(z)^\alpha\,\mathrm{d}z$
   is at least $\alpha^{-1}$ for $\alpha \in (0, 1)$ and at most $\alpha^{-1}$ for $\alpha > 1$,
   and the differential Shannon entropy is at least $1$, with equality iff $\varphi(z) = e^{-z}$.
2. **Discrete geometric hazard-rate extremality**: for a probability mass function $\psi$ on
   $\mathbb{N}$ with $q \sum_{j \ge k} \psi(j) \le \sum_{j \ge k+1} \psi(j)$ ($p + q = 1$), the
   tail sum dominates $q^k$, the second factorial moment is at least $2q / p^2$,
   $\sum_k \psi(k)^\alpha$ is at least $p^\alpha / (1 - q^\alpha)$ for $\alpha \in (0, 1)$ and
   at most $p^\alpha / (1 - q^\alpha)$ for $\alpha > 1$, and the discrete Shannon entropy is at
   least $-(p \log p + q \log q) / p$, with equality (for everywhere-positive $\psi$ in the
   entropic cases) iff $\psi(k) = p q^k$.

## Main results

- `PaperLib.ProbabilityTheory.exp_stochDom_of_hazard_le_one`,
  `PaperLib.ProbabilityTheory.exp_stochDom_eq_iff_of_hazard_le_one`,
  `PaperLib.ProbabilityTheory.exp_secondMoment_ge_of_hazard_le_one`,
  `PaperLib.ProbabilityTheory.exp_secondMoment_eq_iff_of_hazard_le_one`,
  `PaperLib.ProbabilityTheory.exp_lintegral_rpow_ge_of_hazard_le_one_of_lt_one`,
  `PaperLib.ProbabilityTheory.exp_lintegral_rpow_eq_iff_of_hazard_le_one_of_lt_one`,
  `PaperLib.ProbabilityTheory.exp_lintegral_rpow_le_of_hazard_le_one_of_one_lt`,
  `PaperLib.ProbabilityTheory.exp_lintegral_rpow_eq_iff_of_hazard_le_one_of_one_lt`,
  `PaperLib.ProbabilityTheory.exp_shannon_ge_of_hazard_le_one`,
  `PaperLib.ProbabilityTheory.exp_shannon_eq_iff_of_hazard_le_one`,
  `PaperLib.ProbabilityTheory.geom_stochDom_of_hazard_ge`,
  `PaperLib.ProbabilityTheory.geom_stochDom_eq_iff_of_hazard_ge`,
  `PaperLib.ProbabilityTheory.geom_secondFactorial_ge_of_hazard_ge`,
  `PaperLib.ProbabilityTheory.geom_secondFactorial_eq_iff_of_hazard_ge`,
  `PaperLib.ProbabilityTheory.geom_tsum_rpow_ge_of_hazard_ge_of_lt_one`,
  `PaperLib.ProbabilityTheory.geom_tsum_rpow_eq_iff_of_hazard_ge_of_lt_one`,
  `PaperLib.ProbabilityTheory.geom_tsum_rpow_le_of_hazard_ge_of_one_lt`,
  `PaperLib.ProbabilityTheory.geom_tsum_rpow_eq_iff_of_hazard_ge_of_one_lt`,
  `PaperLib.ProbabilityTheory.geom_shannon_ge_of_hazard_ge`,
  `PaperLib.ProbabilityTheory.geom_shannon_eq_iff_of_hazard_ge`.

## References

- M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007,
  DOI: 10.1007/978-0-387-34675-5.
- S. Asmussen, *Applied Probability and Queues*, Springer, 2003,
  DOI: 10.1007/b97236.
- R. E. Barlow, A. W. Marshall, and F. Proschan, *Properties of Probability Distributions with
  Monotone Hazard Rate*, Ann. Math. Statist. 34 (1963), 375–389,
  DOI: 10.1214/aoms/1177704147.
- A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and
  Shannon*, Information and Control 2 (1959), 101–112, DOI: 10.1016/s0019-9958(59)90348-1.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Part A: Continuous half-line hazard-rate extremality -/

section ContinuousHazard

private def tailInt (φ : ℝ → ℝ) (z : ℝ) : ℝ := ∫ t in Set.Ioi z, φ t

private lemma tailInt_eq_sub_intervalIntegral {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Set.Ici 0) volume) {z : ℝ} (hz : 0 ≤ z) :
    tailInt φ z = (∫ t in Set.Ioi 0, φ t) - ∫ t in 0..z, φ t := by
  have hint : ∫ t in Set.Ioi 0, φ t = (∫ t in Set.Ioc 0 z, φ t) + ∫ t in Set.Ioi z, φ t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hz]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hφ_int.mono_set fun _ ht ↦ ht.1.le) (hφ_int.mono_set fun _ ht ↦ hz.trans ht.le)
  rw [tailInt, hint, intervalIntegral.integral_of_le hz]; ring

private lemma continuousOn_tailInt {φ : ℝ → ℝ} (hφ_int : IntegrableOn φ (Set.Ici 0) volume) :
    ContinuousOn (tailInt φ) (Set.Ici 0) := fun z₀ hz₀ ↦ by
  have hb : IntervalIntegrable φ volume 0 (z₀ + 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hz₀.out])).mpr
      (hφ_int.mono_set fun _ ht ↦ ht.1)
  have hprim := intervalIntegral.continuousOn_primitive_interval' hb left_mem_uIcc
  rw [Set.uIcc_of_le (by linarith [hz₀.out] : (0 : ℝ) ≤ z₀ + 1)] at hprim
  have hmem : Set.Icc 0 (z₀ + 1) ∈ 𝓝[Set.Ici 0] z₀ :=
    mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds (lt_add_one z₀)))
      fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  exact (continuousWithinAt_const.sub
    ((hprim z₀ ⟨hz₀, (lt_add_one z₀).le⟩).mono_of_mem_nhdsWithin hmem)).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun z hz ↦ tailInt_eq_sub_intervalIntegral hφ_int hz)
    (tailInt_eq_sub_intervalIntegral hφ_int hz₀)

private lemma hasDerivAt_tailInt {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_int : IntegrableOn φ (Set.Ici 0) volume) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (tailInt φ) (-φ z) z := by
  have hint : IntervalIntegrable φ volume 0 z :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hz.le).mpr (hφ_int.mono_set fun _ ht ↦ ht.1)
  have hsm : StronglyMeasurableAtFilter φ (𝓝 z) volume :=
    (hφ_cont.mono fun _ ht ↦ ht.out.le).stronglyMeasurableAtFilter isOpen_Ioi z hz
  exact ((intervalIntegral.integral_hasDerivAt_right hint hsm
    ((hφ_cont z hz.le).continuousAt (Ici_mem_nhds hz))).const_sub
    (∫ t in Set.Ioi 0, φ t)).congr_of_eventuallyEq
    (eventually_of_mem (Ici_mem_nhds hz) fun x hx ↦ tailInt_eq_sub_intervalIntegral hφ_int hx)

private lemma lintegral_Ioi_ofReal_of_hasDerivAt_of_tendsto {g g' : ℝ → ℝ} {l : ℝ}
    (hcont : ContinuousWithinAt g (Set.Ici 0) 0) (hderiv : ∀ x ∈ Set.Ioi 0, HasDerivAt g (g' x) x)
    (hg'_nn : ∀ x ∈ Set.Ioi 0, 0 ≤ g' x) (htend : Tendsto g atTop (𝓝 l)) :
    ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (g' x) = ENNReal.ofReal (l - g 0) := by
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hg'_nn htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi hg'_nn),
    integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend]

private lemma eqOn_Ioi_of_le_of_lintegral_eq {u v : ℝ → ℝ≥0∞}
    (huv : ∀ x ∈ Set.Ioi (0 : ℝ), u x ≤ v x) (hu_cont : ContinuousOn u (Set.Ioi 0))
    (hv_cont : ContinuousOn v (Set.Ioi 0))
    (hint : ∫⁻ x in Set.Ioi (0 : ℝ), u x = ∫⁻ x in Set.Ioi (0 : ℝ), v x)
    (hne : ∫⁻ x in Set.Ioi (0 : ℝ), u x ≠ ∞) : Set.EqOn u v (Set.Ioi 0) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hu_meas : AEMeasurable u μ := hu_cont.aemeasurable measurableSet_Ioi
  have hv_meas : AEMeasurable v μ := hv_cont.aemeasurable measurableSet_Ioi
  have hle_ae : u ≤ᵐ[μ] v := ae_restrict_of_forall_mem measurableSet_Ioi huv
  have hadd : ∫⁻ x, v x ∂μ = (∫⁻ x, u x ∂μ) + ∫⁻ x, (v x - u x) ∂μ := by
    rw [← lintegral_add_left' hu_meas]
    exact lintegral_congr_ae (hle_ae.mono fun _ hx ↦ (add_tsub_cancel_of_le hx).symm)
  have hsub_ae : ∀ᵐ x ∂μ, (v - u) x = 0 := (lintegral_eq_zero_iff' (hv_meas.sub hu_meas)).mp
    ((ENNReal.add_right_inj hne).mp
      (by simpa only [Pi.sub_apply, add_zero] using hadd.symm.trans hint.symm))
  exact Measure.eqOn_open_of_ae_eq (hle_ae.mp (hsub_ae.mono fun _ hx1 hx2 ↦
    le_antisymm hx2 (tsub_eq_zero_iff_le.mp hx1))) isOpen_Ioi hu_cont hv_cont

/-- Continuous half-line hazard-rate stochastic dominance: if $\varphi$ is continuous and
integrable on $[0, \infty)$ with $\int_0^\infty \varphi(z)\,\mathrm{d}z = 1$ and
$\varphi(z) \le \int_z^\infty \varphi(t)\,\mathrm{d}t$ for all $z \ge 0$, then
$e^{-z} \le \int_z^\infty \varphi(t)\,\mathrm{d}t$ for all $z \ge 0$. -/
theorem exp_stochDom_of_hazard_le_one {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_int : IntegrableOn φ (Set.Ici 0) volume) (hφ_one : ∫ z in Set.Ioi 0, φ z = 1)
    (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    ∀ z ≥ 0, Real.exp (-z) ≤ ∫ t in Set.Ioi z, φ t := by
  let g : ℝ → ℝ := fun z ↦ Real.exp z * tailInt φ z
  have hg_deriv : ∀ z ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt g (Real.exp z * (tailInt φ z - φ z)) z := by
    rw [interior_Ici]
    exact fun z hz ↦ ((Real.hasDerivAt_exp z).mul
      (hasDerivAt_tailInt hφ_cont hφ_int hz)).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (Real.continuous_exp.continuousOn.mul (continuousOn_tailInt hφ_int))
    (fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt) fun z hz ↦ by
      rw [(hg_deriv z hz).deriv]; rw [interior_Ici] at hz
      exact mul_nonneg (Real.exp_pos z).le (sub_nonneg.mpr (hφ_haz z hz.le))
  intro z hz
  have hle : g 0 ≤ g z := hg_mono (le_rfl : (0 : ℝ) ≤ 0) hz hz
  rw [show g 0 = 1 by simp [g, tailInt, hφ_one]] at hle
  calc Real.exp (-z) = Real.exp (-z) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-z) * (Real.exp z * tailInt φ z) :=
      mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = tailInt φ z := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Characterization of equality in continuous half-line hazard-rate stochastic dominance:
$\int_z^\infty \varphi(t)\,\mathrm{d}t = e^{-z}$ for all $z \ge 0$ iff $\varphi(z) = e^{-z}$ for all
$z \ge 0$. -/
theorem exp_stochDom_eq_iff_of_hazard_le_one {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ_int : IntegrableOn φ (Set.Ici 0) volume) :
    (∀ z ≥ 0, ∫ t in Set.Ioi z, φ t = Real.exp (-z)) ↔ (∀ z ≥ 0, φ z = Real.exp (-z)) := by
  refine ⟨fun hS ↦ ?_, fun hφ z hz ↦ ?_⟩
  · have hIoi : ∀ z > 0, φ z = Real.exp (-z) := fun z hz ↦ by
      have hd1 := hasDerivAt_tailInt hφ_cont hφ_int hz
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-z)) z := by
        simpa using (hasDerivAt_neg z).exp
      have hev : (fun t : ℝ ↦ Real.exp (-t)) =ᶠ[𝓝 z] tailInt φ :=
        eventually_of_mem (Ici_mem_nhds hz) fun t ht ↦ (hS t ht).symm
      linarith [(hd1.congr_of_eventuallyEq hev).unique hd2]
    intro z hz; rcases hz.eq_or_lt with rfl | hz
    · have hc2 : ContinuousWithinAt (fun t : ℝ ↦ Real.exp (-t)) (Set.Ici 0) 0 :=
        (Real.continuous_exp.comp continuous_neg).continuousWithinAt
      have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≥] (0 : ℝ) := nhdsWithin_mono 0 fun _ ht ↦ ht.out.le
      exact tendsto_nhds_unique (((hφ_cont 0 (le_rfl : (0 : ℝ) ≤ 0)).tendsto.mono_left hsub).congr'
        (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ hIoi t ht))
        (hc2.tendsto.mono_left hsub)
    · exact hIoi z hz
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ hφ t (hz.trans ht.le)),
      integral_exp_neg_Ioi]

private lemma lintegral_sq_mul_eq {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0)) :
    ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (z ^ 2 * φ z) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * t) * ∫⁻ z in Set.Ioi t, ENNReal.ofReal (φ z) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (2 * p.2) * ENNReal.ofReal (φ p.1)
  let s : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hφm : AEMeasurable φ μ := (hφ_cont.mono fun _ ht ↦ ht.out.le).aemeasurable measurableSet_Ioi
  have hF_meas : AEMeasurable (fun p : ℝ × ℝ ↦ s.indicator G p) (μ.prod μ) :=
    ((ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.mul measurable_snd)).aemeasurable.mul
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hφm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))).indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hlhs : ∀ z ∈ Set.Ioi (0 : ℝ),
      ∫⁻ t in Set.Ioi (0 : ℝ), s.indicator G (z, t) = ENNReal.ofReal (z ^ 2 * φ z) := fun z hz ↦ by
    have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ), s.indicator G (z, t) =
        ∫⁻ t in Set.Ioo 0 z, ENNReal.ofReal (2 * t) * ENNReal.ofReal (φ z) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr fun t ↦ by
        by_cases ht0 : 0 < t <;> by_cases htz : t < z <;> simp [s, G, Set.indicator, ht0, htz]
    have hIoo : ∫⁻ t in Set.Ioo 0 z, ENNReal.ofReal (2 * t) =
        ∫⁻ t in Set.Ioc 0 z, ENNReal.ofReal (2 * t) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton z)] with t (ht : t ≠ z)
      by_cases h2 : t < z
      · simp [Set.indicator, h2, h2.le]
      · have h3 : ¬(t ≤ z) := fun h ↦ h2 (lt_of_le_of_ne h ht)
        simp [Set.indicator, h2, h3]
    have hint : ∫⁻ t in Set.Ioo 0 z, ENNReal.ofReal (2 * t) = ENNReal.ofReal (z ^ 2) := by
      rw [hIoo, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ mul_nonneg (by norm_num) ht.1.le),
        ← intervalIntegral.integral_of_le hz.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
          (Continuous.intervalIntegrable (by fun_prop) 0 z)]
      simp
    rw [hcongr, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hint,
      ← ENNReal.ofReal_mul (sq_nonneg z)]
  have hrhs : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫⁻ z in Set.Ioi (0 : ℝ), s.indicator G (z, t) =
        ENNReal.ofReal (2 * t) * ∫⁻ z in Set.Ioi t, ENNReal.ofReal (φ z) := fun t ht ↦ by
    have hcongr : ∫⁻ z in Set.Ioi (0 : ℝ), s.indicator G (z, t) =
        ∫⁻ z in Set.Ioi t, ENNReal.ofReal (2 * t) * ENNReal.ofReal (φ z) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun z ↦ ?_
      by_cases htz : t < z
      · have hz0 : 0 < z := ht.trans htz; simp [s, G, Set.indicator, hz0, htz]
      · simp [s, G, Set.indicator, htz]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (z ^ 2 * φ z)
      = ∫⁻ z, ∫⁻ t, s.indicator G (z, t) ∂μ ∂μ :=
        (setLIntegral_congr_fun measurableSet_Ioi hlhs).symm
    _ = ∫⁻ t, ∫⁻ z, s.indicator G (z, t) ∂μ ∂μ := lintegral_lintegral_swap hF_meas
    _ = ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * t) * ∫⁻ z in Set.Ioi t, ENNReal.ofReal (φ z) :=
      setLIntegral_congr_fun measurableSet_Ioi hrhs

private lemma lintegral_two_mul_exp_neg :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * t * Real.exp (-t)) = ENNReal.ofReal 2 := by
  let g : ℝ → ℝ := fun t ↦ (-2 * t - 2) * Real.exp (-t)
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (2 * t * Real.exp (-t)) t := fun t _ ↦
    (((hasDerivAt_id t).const_mul (-2)).sub_const 2 |>.mul
      (by simpa using (hasDerivAt_neg t).exp)).congr_deriv (by simp only [id_eq]; ring)
  have htend : Tendsto g atTop (𝓝 0) := by
    have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (-2)).sub
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2)
    simp only [mul_zero, sub_zero] at h3; exact h3.congr fun t ↦ by simp [g]; ring
  have hres := lintegral_Ioi_ofReal_of_hasDerivAt_of_tendsto (by fun_prop) hg_deriv
    (fun t ht ↦ mul_nonneg (by linarith [ht.out]) (Real.exp_pos _).le) htend
  rwa [show g 0 = -2 by simp [g], sub_neg_eq_add, zero_add] at hres

private lemma exp_secondMoment_core {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z) (hφ_int : IntegrableOn φ (Set.Ici 0) volume)
    (hφ_one : ∫ z in Set.Ioi 0, φ z = 1) (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    ENNReal.ofReal 2 ≤ (∫⁻ z in Set.Ioi 0, ENNReal.ofReal (z ^ 2 * φ z)) ∧
      ((∫⁻ z in Set.Ioi 0, ENNReal.ofReal (z ^ 2 * φ z) = ENNReal.ofReal 2) ↔
        (∀ z ≥ 0, φ z = Real.exp (-z))) := by
  have hdom := exp_stochDom_of_hazard_le_one hφ_cont hφ_int hφ_one hφ_haz
  have hrewrite : ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (z ^ 2 * φ z) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * t * tailInt φ t) := by
    rw [lintegral_sq_mul_eq hφ_cont]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hφ_int.mono_set fun _ hz ↦ (ht.out.trans hz).le)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ hφ_nn z (ht.out.trans hz).le),
        ← ENNReal.ofReal_mul (by linarith [ht.out])]; rfl
  let u : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (2 * t * Real.exp (-t))
  let v : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (2 * t * tailInt φ t)
  have hu_cont : ContinuousOn u (Set.Ioi 0) := ENNReal.continuous_ofReal.comp_continuousOn
    ((continuousOn_const.mul continuousOn_id).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn)
  have hv_cont : ContinuousOn v (Set.Ioi 0) := ENNReal.continuous_ofReal.comp_continuousOn
    ((continuousOn_const.mul continuousOn_id).mul
      ((continuousOn_tailInt hφ_int).mono fun _ ht ↦ ht.out.le))
  have huv : ∀ t ∈ Set.Ioi (0 : ℝ), u t ≤ v t := fun t ht ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdom t ht.out.le) (by linarith [ht.out]))
  have hge : ENNReal.ofReal 2 ≤ ∫⁻ z in Set.Ioi 0, ENNReal.ofReal (z ^ 2 * φ z) := by
    rw [hrewrite, ← lintegral_two_mul_exp_neg]
    exact setLIntegral_mono_ae (hv_cont.aemeasurable measurableSet_Ioi) (ae_of_all volume huv)
  refine ⟨hge, ⟨fun heq ↦ ?_, fun hφ ↦ ?_⟩⟩
  · rw [hrewrite] at heq
    have hon := eqOn_Ioi_of_le_of_lintegral_eq huv hu_cont hv_cont
      (lintegral_two_mul_exp_neg.trans heq.symm)
      (by rw [show ∫⁻ t in Set.Ioi (0 : ℝ), u t = ENNReal.ofReal 2 from lintegral_two_mul_exp_neg]
          exact ENNReal.ofReal_ne_top)
    refine (exp_stochDom_eq_iff_of_hazard_le_one hφ_cont hφ_int).mp fun t ht ↦ ?_
    rcases ht.eq_or_lt with rfl | ht
    · simp [hφ_one]
    · have h2t : 0 < 2 * t := by linarith
      exact (mul_left_cancel₀ h2t.ne' ((ENNReal.ofReal_eq_ofReal_iff
        (mul_nonneg h2t.le (Real.exp_pos _).le)
        (mul_nonneg h2t.le ((Real.exp_pos _).le.trans (hdom t ht.le)))).mp (hon ht))).symm
  · rw [hrewrite]; dsimp only [tailInt]
    rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      congrArg (fun r ↦ ENNReal.ofReal (2 * t * r))
        ((exp_stochDom_eq_iff_of_hazard_le_one hφ_cont hφ_int).mpr hφ t ht.out.le)]
    exact lintegral_two_mul_exp_neg

/-- Continuous half-line hazard-rate second-moment extremality: if $\varphi$ is continuous,
nonnegative, and integrable on $[0, \infty)$ with $\int_0^\infty \varphi(z)\,\mathrm{d}z = 1$ and
$\varphi(z) \le \int_z^\infty \varphi(t)\,\mathrm{d}t$ for all $z \ge 0$, then
$2 \le \int_0^\infty z^2 \varphi(z)\,\mathrm{d}z$. -/
theorem exp_secondMoment_ge_of_hazard_le_one {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z) (hφ_int : IntegrableOn φ (Set.Ici 0) volume)
    (hφ_one : ∫ z in Set.Ioi 0, φ z = 1) (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    ENNReal.ofReal 2 ≤ ∫⁻ z in Set.Ioi 0, ENNReal.ofReal (z ^ 2 * φ z) :=
  (exp_secondMoment_core hφ_cont hφ_nn hφ_int hφ_one hφ_haz).1

/-- Equality characterization for continuous half-line hazard-rate second-moment extremality:
$\int_0^\infty z^2 \varphi(z)\,\mathrm{d}z = 2$ iff $\varphi(z) = e^{-z}$ for all $z \ge 0$. -/
theorem exp_secondMoment_eq_iff_of_hazard_le_one {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z) (hφ_int : IntegrableOn φ (Set.Ici 0) volume)
    (hφ_one : ∫ z in Set.Ioi 0, φ z = 1) (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    (∫⁻ z in Set.Ioi 0, ENNReal.ofReal (z ^ 2 * φ z) = ENNReal.ofReal 2) ↔
      (∀ z ≥ 0, φ z = Real.exp (-z)) :=
  (exp_secondMoment_core hφ_cont hφ_nn hφ_int hφ_one hφ_haz).2

private lemma lintegral_rpow_aux {φ : ℝ → ℝ} {α : ℝ} (hα0 : 0 < α)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z)
    (hφ_int : IntegrableOn φ (Set.Ici 0) volume) (hφ_one : ∫ z in Set.Ioi 0, φ z = 1)
    (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (φ z * (tailInt φ z) ^ (α - 1)) =
      ENNReal.ofReal α⁻¹ := by
  have hS_pos : ∀ z ≥ 0, 0 < tailInt φ z := fun z hz ↦
    (Real.exp_pos _).trans_le (exp_stochDom_of_hazard_le_one hφ_cont hφ_int hφ_one hφ_haz z hz)
  let g : ℝ → ℝ := fun z ↦ -(α⁻¹ * (tailInt φ z) ^ α)
  have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 :=
    ((Real.continuous_rpow_const hα0.le).continuousWithinAt.comp
      (continuousOn_tailInt hφ_int 0 (le_rfl : (0 : ℝ) ≤ 0))
      (Set.mapsTo_univ _ _)).const_mul α⁻¹ |>.neg
  have hg_deriv : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivAt g (φ z * (tailInt φ z) ^ (α - 1)) z :=
    fun z hz ↦ by
      have hdpow := (hasDerivAt_tailInt hφ_cont hφ_int hz).rpow_const
        (p := α) (Or.inl (hS_pos z hz.out.le).ne')
      refine (hdpow.const_mul (-α⁻¹)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp [g]; ring) |>.congr_deriv ?_
      field_simp [hα0.ne']
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ (tailInt φ z) ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) :=
      (Real.continuous_rpow_const hα0.le).tendsto 0 |>.comp (tendsto_integral_Ioi_zero tendsto_id)
    rw [Real.zero_rpow hα0.ne'] at h1; simpa [g] using (h1.const_mul α⁻¹).neg
  have hres := lintegral_Ioi_ofReal_of_hasDerivAt_of_tendsto hg_cont hg_deriv
    (fun z hz ↦ mul_nonneg (hφ_nn z hz.out.le) (Real.rpow_nonneg (hS_pos z hz.out.le).le _)) htend
  rwa [show g 0 = -α⁻¹ by simp [g, tailInt, hφ_one], sub_neg_eq_add, zero_add] at hres

private lemma tailInt_eq_of_zero_or_eq {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_int : IntegrableOn φ (Set.Ici 0) volume) (hφ_one : ∫ z in Set.Ioi 0, φ z = 1)
    (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t)
    (h_dich : ∀ z > 0, φ z = 0 ∨ φ z = tailInt φ z) : ∀ z ≥ 0, φ z = Real.exp (-z) := by
  have hS_pos : ∀ z ≥ 0, 0 < tailInt φ z := fun z hz ↦
    (Real.exp_pos _).trans_le (exp_stochDom_of_hazard_le_one hφ_cont hφ_int hφ_one hφ_haz z hz)
  let U : Set ℝ := {z : ℝ | 0 < z ∧ 0 < φ z}; let V : Set ℝ := {z : ℝ | 0 < z ∧ φ z < tailInt φ z}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun z ⟨hz0, hzφ⟩ ↦
    inter_mem (Ioi_mem_nhds hz0)
      (((hφ_cont z hz0.le).continuousAt (Ici_mem_nhds hz0)).eventually (Ioi_mem_nhds hzφ))
  have hV_open : IsOpen V := isOpen_iff_mem_nhds.mpr fun z ⟨hz0, hzlt⟩ ↦
    mem_of_superset (inter_mem (Ioi_mem_nhds hz0)
      ((((continuousOn_tailInt hφ_int z hz0.le).continuousAt (Ici_mem_nhds hz0)).sub
        ((hφ_cont z hz0.le).continuousAt (Ici_mem_nhds hz0))).eventually
          (Ioi_mem_nhds (sub_pos.mpr hzlt)))) fun _ hx ↦ ⟨hx.1, sub_pos.mp hx.2⟩
  have hUV_disj : Disjoint U V := Set.disjoint_left.mpr fun z ⟨hz0, _⟩ ⟨_, _⟩ ↦ by
    rcases h_dich z hz0 with _ | _ <;> linarith
  have hsub : Set.Ioi (0 : ℝ) ⊆ U ∪ V := fun z hz ↦ by
    rcases h_dich z hz with h0 | heq
    · exact Or.inr ⟨hz, h0.symm ▸ hS_pos z hz.le⟩
    · exact Or.inl ⟨hz, heq.symm ▸ hS_pos z hz.le⟩
  have hU_ne : (Set.Ioi (0 : ℝ) ∩ U).Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    have hφ_zero : ∀ z ∈ Set.Ioi (0 : ℝ), φ z = 0 := fun z hz ↦ by
      have hzU : z ∉ U := fun h ↦ (Set.eq_empty_iff_forall_notMem.mp hne) z ⟨hz, h⟩
      exact (h_dich z hz).resolve_right fun heq ↦ hzU ⟨hz, heq.symm ▸ hS_pos z hz.le⟩
    linarith [setIntegral_eq_zero_of_forall_eq_zero (μ := volume) hφ_zero]
  have hIoi_U := isPreconnected_Ioi.subset_left_of_subset_union hU_open hV_open hUV_disj hsub hU_ne
  have hφ_eq_S : ∀ z > 0, φ z = tailInt φ z := fun z hz ↦
    (h_dich z hz).resolve_left fun h0 ↦ (hIoi_U hz).2.ne' h0
  let g : ℝ → ℝ := fun z ↦ Real.exp z * tailInt φ z
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    Real.continuous_exp.continuousOn.mul (continuousOn_tailInt hφ_int)
  have hg_deriv : ∀ z ∈ interior (Set.Ici (0 : ℝ)), HasDerivAt g 0 z := by
    rw [interior_Ici]
    exact fun z hz ↦ ((Real.hasDerivAt_exp z).mul
      (hasDerivAt_tailInt hφ_cont hφ_int hz)).congr_deriv (by rw [hφ_eq_S z hz]; ring)
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Ici 0)) :=
    fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt
  have hg_mono1 : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    hg_cont hg_diff fun z hz ↦ by rw [(hg_deriv z hz).deriv]
  have hg_mono2 : MonotoneOn (-g) (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    hg_cont.neg hg_diff.neg fun z hz ↦ by rw [(hg_deriv z hz).neg.deriv, neg_zero]
  refine (exp_stochDom_eq_iff_of_hazard_le_one hφ_cont hφ_int).mp fun z hz ↦ ?_
  have hgz : g z = 1 := by
    have h1 := hg_mono1 (le_rfl : (0 : ℝ) ≤ 0) hz hz
    have h2 : -g 0 ≤ -g z := hg_mono2 (le_rfl : (0 : ℝ) ≤ 0) hz hz
    rw [show g 0 = 1 by simp [g, tailInt, hφ_one]] at h1 h2; linarith
  calc ∫ t in Set.Ioi z, φ t = Real.exp (-z) * g z := by
        dsimp [g]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; rfl
    _ = Real.exp (-z) := by rw [hgz, mul_one]

private lemma eq_exp_neg_of_rpow_ae_eq {φ : ℝ → ℝ} {α : ℝ} (hα0 : 0 < α) (hα_ne : α ≠ 1)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z)
    (hφ_int : IntegrableOn φ (Set.Ici 0) volume) (hφ_one : ∫ z in Set.Ioi 0, φ z = 1)
    (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t)
    (hon : Set.EqOn (fun z ↦ ENNReal.ofReal (φ z * (tailInt φ z) ^ (α - 1)))
      (fun z ↦ ENNReal.ofReal (φ z) ^ α) (Set.Ioi 0)) : ∀ z ≥ 0, φ z = Real.exp (-z) := by
  have hS_pos : ∀ z ≥ 0, 0 < tailInt φ z := fun z hz ↦
    (Real.exp_pos _).trans_le (exp_stochDom_of_hazard_le_one hφ_cont hφ_int hφ_one hφ_haz z hz)
  refine tailInt_eq_of_zero_or_eq hφ_cont hφ_int hφ_one hφ_haz fun z hz ↦ ?_
  rcases (hφ_nn z hz.le).eq_or_lt with h0 | hpos
  · exact Or.inl h0.symm
  · refine Or.inr ?_
    have hzu := hon hz; dsimp only at hzu
    rw [ENNReal.ofReal_rpow_of_nonneg hpos.le hα0.le] at hzu
    have hr : φ z * (tailInt φ z) ^ (α - 1) = φ z ^ α :=
      (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hpos.le (Real.rpow_nonneg (hS_pos z hz.le).le _))
        (Real.rpow_nonneg hpos.le _)).mp hzu
    have hr1 : (tailInt φ z) ^ (α - 1) = φ z ^ (α - 1) := mul_left_cancel₀ hpos.ne' (by
      rw [hr]; conv_lhs => rw [show α = 1 + (α - 1) by ring]
      rw [Real.rpow_add hpos, Real.rpow_one])
    exact ((Real.rpow_left_inj (hS_pos z hz.le).le hpos.le (sub_ne_zero.mpr hα_ne)).mp hr1).symm

private lemma lintegral_exp_neg_mul {α : ℝ} (hα0 : 0 < α) :
    ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-z)) ^ α = ENNReal.ofReal α⁻¹ := by
  rw [setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      show (-z) * α = -α * z by ring]]
  let g : ℝ → ℝ := fun z ↦ -α⁻¹ * Real.exp (-α * z)
  have hg_deriv : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivAt g (Real.exp (-α * z)) z := fun z _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x)) (-α * Real.exp (-α * z)) z :=
      by simpa [mul_comm] using ((hasDerivAt_id z).const_mul (-α)).exp
    refine (h1.const_mul (-α⁻¹)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv ?_; field_simp [hα0.ne']
  have htend : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα0) tendsto_id)).const_mul (-α⁻¹)
  have hres := lintegral_Ioi_ofReal_of_hasDerivAt_of_tendsto (by fun_prop) hg_deriv
    (fun _ _ ↦ (Real.exp_pos _).le) htend
  rwa [show g 0 = -α⁻¹ by simp [g], sub_neg_eq_add, zero_add] at hres

private lemma exp_rpow_core {φ : ℝ → ℝ} {α : ℝ} (hα0 : 0 < α) (hα_ne : α ≠ 1)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z)
    (hφ_int : IntegrableOn φ (Set.Ici 0) volume) (hφ_one : ∫ z in Set.Ioi 0, φ z = 1)
    (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    (α < 1 → ENNReal.ofReal α⁻¹ ≤ ∫⁻ z in Set.Ioi 0, ENNReal.ofReal (φ z) ^ α) ∧
    (1 < α → ∫⁻ z in Set.Ioi 0, ENNReal.ofReal (φ z) ^ α ≤ ENNReal.ofReal α⁻¹) ∧
    ((∫⁻ z in Set.Ioi 0, ENNReal.ofReal (φ z) ^ α = ENNReal.ofReal α⁻¹) ↔
      (∀ z ≥ 0, φ z = Real.exp (-z))) := by
  have hdom := exp_stochDom_of_hazard_le_one hφ_cont hφ_int hφ_one hφ_haz
  let u : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (φ z * (tailInt φ z) ^ (α - 1))
  let v : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (φ z) ^ α
  have hu_cont : ContinuousOn u (Set.Ioi 0) := ENNReal.continuous_ofReal.comp_continuousOn
    ((hφ_cont.mono fun _ ht ↦ ht.out.le).mul fun z hz ↦
      ((continuousOn_tailInt hφ_int z hz.out.le).continuousAt (Ici_mem_nhds hz)).rpow_const
        (Or.inl ((Real.exp_pos _).trans_le (hdom z hz.out.le)).ne') |>.continuousWithinAt)
  have hv_cont : ContinuousOn v (Set.Ioi 0) := ENNReal.continuous_rpow_const.comp_continuousOn
    (ENNReal.continuous_ofReal.comp_continuousOn (hφ_cont.mono fun _ ht ↦ ht.out.le))
  have hint_u := lintegral_rpow_aux hα0 hφ_cont hφ_nn hφ_int hφ_one hφ_haz
  have hlt_pw : α < 1 → ∀ z ∈ Set.Ioi (0 : ℝ), u z ≤ v z := fun hα1 z hz ↦ by
    dsimp only [u, v]; rw [ENNReal.ofReal_rpow_of_nonneg (hφ_nn z hz.out.le) hα0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases (hφ_nn z hz.out.le).eq_or_lt with h0 | hpos
    · simp [← h0, Real.zero_rpow hα0.ne']
    · calc φ z * (tailInt φ z) ^ (α - 1) ≤ φ z * φ z ^ (α - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos (hφ_haz z hz.out.le)
              (sub_nonpos.mpr hα1.le)) hpos.le
        _ = φ z ^ α := by
            conv_rhs => rw [show α = 1 + (α - 1) by ring]; rw [Real.rpow_add hpos, Real.rpow_one]
  have hgt_pw : 1 < α → ∀ z ∈ Set.Ioi (0 : ℝ), v z ≤ u z := fun hα1 z hz ↦ by
    dsimp only [u, v]; rw [ENNReal.ofReal_rpow_of_nonneg (hφ_nn z hz.out.le) hα0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases (hφ_nn z hz.out.le).eq_or_lt with h0 | hpos
    · simp [← h0, Real.zero_rpow hα0.ne']
    · calc φ z ^ α = φ z * φ z ^ (α - 1) := by
            conv_lhs => rw [show α = 1 + (α - 1) by ring]; rw [Real.rpow_add hpos, Real.rpow_one]
        _ ≤ φ z * (tailInt φ z) ^ (α - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hpos.le (hφ_haz z hz.out.le) (sub_nonneg.mpr hα1.le)) hpos.le
  refine ⟨fun hα1 ↦ ?_, fun hα1 ↦ ?_, ⟨fun heq ↦ ?_, fun hφ ↦ ?_⟩⟩
  · rw [← hint_u]
    exact setLIntegral_mono_ae (hv_cont.aemeasurable measurableSet_Ioi)
      (ae_of_all volume (hlt_pw hα1))
  · rw [← hint_u]
    exact setLIntegral_mono_ae (hu_cont.aemeasurable measurableSet_Ioi)
      (ae_of_all volume (hgt_pw hα1))
  · refine eq_exp_neg_of_rpow_ae_eq hα0 hα_ne hφ_cont hφ_nn hφ_int hφ_one hφ_haz ?_
    rcases lt_or_gt_of_ne hα_ne with hα1 | hα1
    · exact eqOn_Ioi_of_le_of_lintegral_eq (hlt_pw hα1) hu_cont hv_cont
        (hint_u.trans heq.symm) (hint_u ▸ ENNReal.ofReal_ne_top)
    · exact (eqOn_Ioi_of_le_of_lintegral_eq (hgt_pw hα1) hv_cont hu_cont
        (heq.trans hint_u.symm) (heq ▸ ENNReal.ofReal_ne_top)).symm
  · rw [setLIntegral_congr_fun measurableSet_Ioi (fun z hz ↦ by rw [hφ z hz.out.le])]
    exact lintegral_exp_neg_mul hα0

/-- Continuous half-line hazard-rate Rényi power lower bound for $\alpha \in (0, 1)$:
$\alpha^{-1} \le \int_0^\infty \varphi(z)^\alpha\,\mathrm{d}z$. -/
theorem exp_lintegral_rpow_ge_of_hazard_le_one_of_lt_one {φ : ℝ → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z)
    (hφ_int : IntegrableOn φ (Set.Ici 0) volume) (hφ_one : ∫ z in Set.Ioi 0, φ z = 1)
    (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    ENNReal.ofReal α⁻¹ ≤ ∫⁻ z in Set.Ioi 0, ENNReal.ofReal (φ z) ^ α :=
  (exp_rpow_core hα0 hα1.ne hφ_cont hφ_nn hφ_int hφ_one hφ_haz).1 hα1

/-- Equality characterization for continuous half-line hazard-rate Rényi power extremality with
$\alpha \in (0, 1)$: $\int_0^\infty \varphi(z)^\alpha\,\mathrm{d}z = \alpha^{-1}$ iff
$\varphi(z) = e^{-z}$ for all $z \ge 0$. -/
theorem exp_lintegral_rpow_eq_iff_of_hazard_le_one_of_lt_one {φ : ℝ → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z)
    (hφ_int : IntegrableOn φ (Set.Ici 0) volume) (hφ_one : ∫ z in Set.Ioi 0, φ z = 1)
    (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    (∫⁻ z in Set.Ioi 0, ENNReal.ofReal (φ z) ^ α = ENNReal.ofReal α⁻¹) ↔
      (∀ z ≥ 0, φ z = Real.exp (-z)) :=
  (exp_rpow_core hα0 hα1.ne hφ_cont hφ_nn hφ_int hφ_one hφ_haz).2.2

/-- Continuous half-line hazard-rate Rényi power upper bound for $\alpha > 1$:
$\int_0^\infty \varphi(z)^\alpha\,\mathrm{d}z \le \alpha^{-1}$. -/
theorem exp_lintegral_rpow_le_of_hazard_le_one_of_one_lt {φ : ℝ → ℝ} {α : ℝ} (hα1 : 1 < α)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z)
    (hφ_int : IntegrableOn φ (Set.Ici 0) volume) (hφ_one : ∫ z in Set.Ioi 0, φ z = 1)
    (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    ∫⁻ z in Set.Ioi 0, ENNReal.ofReal (φ z) ^ α ≤ ENNReal.ofReal α⁻¹ :=
  (exp_rpow_core (zero_lt_one.trans hα1) hα1.ne' hφ_cont hφ_nn hφ_int hφ_one hφ_haz).2.1 hα1

/-- Equality characterization for continuous half-line hazard-rate Rényi power extremality with
$\alpha > 1$: $\int_0^\infty \varphi(z)^\alpha\,\mathrm{d}z = \alpha^{-1}$ iff
$\varphi(z) = e^{-z}$ for all $z \ge 0$. -/
theorem exp_lintegral_rpow_eq_iff_of_hazard_le_one_of_one_lt {φ : ℝ → ℝ} {α : ℝ} (hα1 : 1 < α)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z)
    (hφ_int : IntegrableOn φ (Set.Ici 0) volume) (hφ_one : ∫ z in Set.Ioi 0, φ z = 1)
    (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    (∫⁻ z in Set.Ioi 0, ENNReal.ofReal (φ z) ^ α = ENNReal.ofReal α⁻¹) ↔
      (∀ z ≥ 0, φ z = Real.exp (-z)) :=
  (exp_rpow_core (zero_lt_one.trans hα1) hα1.ne' hφ_cont hφ_nn hφ_int hφ_one hφ_haz).2.2

private lemma tailInt_le_one {φ : ℝ → ℝ} (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z)
    (hφ_int : IntegrableOn φ (Set.Ici 0) volume) (hφ_one : ∫ z in Set.Ioi 0, φ z = 1)
    {z : ℝ} (hz : 0 ≤ z) : tailInt φ z ≤ 1 := by
  rw [tailInt, ← hφ_one]
  exact setIntegral_mono_set (hφ_int.mono_set fun _ ht ↦ ht.out.le)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hφ_nn t ht.out.le)
    (Eventually.of_forall (Set.Ioi_subset_Ioi hz))

private lemma lintegral_shannon_aux {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z) (hφ_int : IntegrableOn φ (Set.Ici 0) volume)
    (hφ_one : ∫ z in Set.Ioi 0, φ z = 1) (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (-(φ z * Real.log (tailInt φ z))) =
      ENNReal.ofReal 1 := by
  have hS_pos : ∀ z ≥ 0, 0 < tailInt φ z := fun z hz ↦
    (Real.exp_pos _).trans_le (exp_stochDom_of_hazard_le_one hφ_cont hφ_int hφ_one hφ_haz z hz)
  let g : ℝ → ℝ := fun z ↦ tailInt φ z * Real.log (tailInt φ z) - tailInt φ z
  have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 :=
    (Real.continuous_mul_log.continuousWithinAt.comp
      (continuousOn_tailInt hφ_int 0 (le_rfl : (0 : ℝ) ≤ 0)) (Set.mapsTo_univ _ _)).sub
      (continuousOn_tailInt hφ_int 0 (le_rfl : (0 : ℝ) ≤ 0))
  have hg_deriv : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivAt g (-(φ z * Real.log (tailInt φ z))) z :=
    fun z hz ↦ by
      have hdS := hasDerivAt_tailInt hφ_cont hφ_int hz; have hSpos := hS_pos z hz.out.le
      refine ((hdS.mul (hdS.log hSpos.ne')).sub hdS).congr_deriv ?_; field_simp [hSpos.ne']; ring
  have hg_nn : ∀ z ∈ Set.Ioi (0 : ℝ), 0 ≤ -(φ z * Real.log (tailInt φ z)) := fun z hz ↦
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hφ_nn z hz.out.le)
      (Real.log_nonpos (hS_pos z hz.out.le).le (tailInt_le_one hφ_nn hφ_int hφ_one hz.out.le)))
  have htend : Tendsto g atTop (𝓝 0) := by
    have htail : Tendsto (tailInt φ) atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
    have h1 : Tendsto (fun z : ℝ ↦ tailInt φ z * Real.log (tailInt φ z)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using (Real.continuous_mul_log.tendsto 0).comp htail
    simpa only [g, sub_zero] using h1.sub htail
  have hres := lintegral_Ioi_ofReal_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg_nn htend
  rwa [show g 0 = -1 by simp [g, tailInt, hφ_one], sub_neg_eq_add, zero_add] at hres

private lemma lintegral_mul_exp_neg :
    ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (-(Real.exp (-z) * Real.log (Real.exp (-z)))) =
      ENNReal.ofReal 1 := by
  rw [setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
    rw [Real.log_exp, mul_neg, neg_neg, mul_comm]]
  let g : ℝ → ℝ := fun z ↦ (-1 * z - 1) * Real.exp (-z)
  have hg_deriv : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivAt g (z * Real.exp (-z)) z := fun z _ ↦
    (((hasDerivAt_id z).const_mul (-1)).sub_const 1 |>.mul
      (by simpa using (hasDerivAt_neg z).exp)).congr_deriv (by simp only [id_eq]; ring)
  have htend : Tendsto g atTop (𝓝 0) := by
    have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg.sub
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    simp only [neg_zero, sub_zero] at h3; exact h3.congr fun z ↦ by simp [g]; ring
  have hres := lintegral_Ioi_ofReal_of_hasDerivAt_of_tendsto (by fun_prop) hg_deriv
    (fun z hz ↦ mul_nonneg hz.out.le (Real.exp_pos _).le) htend
  rwa [show g 0 = -1 by simp [g], sub_neg_eq_add, zero_add] at hres

private lemma exp_shannon_core {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z) (hφ_int : IntegrableOn φ (Set.Ici 0) volume)
    (hφ_one : ∫ z in Set.Ioi 0, φ z = 1) (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    ENNReal.ofReal 1 ≤ (∫⁻ z in Set.Ioi 0, ENNReal.ofReal (-(φ z * Real.log (φ z)))) ∧
      ((∫⁻ z in Set.Ioi 0, ENNReal.ofReal (-(φ z * Real.log (φ z))) = ENNReal.ofReal 1) ↔
        (∀ z ≥ 0, φ z = Real.exp (-z))) := by
  have hS_pos : ∀ z ≥ 0, 0 < tailInt φ z := fun z hz ↦
    (Real.exp_pos _).trans_le (exp_stochDom_of_hazard_le_one hφ_cont hφ_int hφ_one hφ_haz z hz)
  let u : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (-(φ z * Real.log (tailInt φ z)))
  let v : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (-(φ z * Real.log (φ z)))
  have huv : ∀ z ∈ Set.Ioi (0 : ℝ), u z ≤ v z := fun z hz ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    rcases (hφ_nn z hz.out.le).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.log_le_log hpos (hφ_haz z hz.out.le)) hpos.le)
  have hu_cont : ContinuousOn u (Set.Ioi 0) := ENNReal.continuous_ofReal.comp_continuousOn
    (ContinuousOn.neg ((hφ_cont.mono fun _ ht ↦ ht.out.le).mul
      (ContinuousOn.log ((continuousOn_tailInt hφ_int).mono fun _ ht ↦ ht.out.le)
        fun z hz ↦ (hS_pos z hz.out.le).ne')))
  have hv_cont : ContinuousOn v (Set.Ioi 0) := ENNReal.continuous_ofReal.comp_continuousOn
    (ContinuousOn.neg (Real.continuous_mul_log.continuousOn.comp
      (hφ_cont.mono fun _ ht ↦ ht.out.le) (Set.mapsTo_univ _ _)))
  have hint_u := lintegral_shannon_aux hφ_cont hφ_nn hφ_int hφ_one hφ_haz
  have hge : ENNReal.ofReal 1 ≤ ∫⁻ z in Set.Ioi 0, ENNReal.ofReal (-(φ z * Real.log (φ z))) := by
    rw [← hint_u]
    exact setLIntegral_mono_ae (hv_cont.aemeasurable measurableSet_Ioi) (ae_of_all volume huv)
  refine ⟨hge, ⟨fun heq ↦ ?_, fun hφ ↦ ?_⟩⟩
  · have hon := eqOn_Ioi_of_le_of_lintegral_eq huv hu_cont hv_cont
      (hint_u.trans heq.symm) (hint_u ▸ ENNReal.ofReal_ne_top)
    refine tailInt_eq_of_zero_or_eq hφ_cont hφ_int hφ_one hφ_haz fun z hz ↦ ?_
    rcases (hφ_nn z hz.le).eq_or_lt with h0 | hpos
    · exact Or.inl h0.symm
    · refine Or.inr ?_
      have hlog_S : Real.log (tailInt φ z) ≤ 0 :=
        Real.log_nonpos (hS_pos z hz.le).le (tailInt_le_one hφ_nn hφ_int hφ_one hz.le)
      have hlog_φ : Real.log (φ z) ≤ 0 :=
        Real.log_nonpos hpos.le ((hφ_haz z hz.le).trans (tailInt_le_one hφ_nn hφ_int hφ_one hz.le))
      have hr : -(φ z * Real.log (tailInt φ z)) = -(φ z * Real.log (φ z)) :=
        (ENNReal.ofReal_eq_ofReal_iff
          (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hpos.le hlog_S))
          (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hpos.le hlog_φ))).mp (hon hz)
      exact Real.log_injOn_pos hpos (hS_pos z hz.le) (mul_left_cancel₀ hpos.ne' (by linarith))
  · rw [setLIntegral_congr_fun measurableSet_Ioi (fun z hz ↦ by rw [hφ z hz.out.le])]
    exact lintegral_mul_exp_neg

/-- Continuous half-line hazard-rate differential Shannon entropy lower bound:
$1 \le \int_0^\infty -\varphi(z) \log \varphi(z)\,\mathrm{d}z$. -/
theorem exp_shannon_ge_of_hazard_le_one {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z) (hφ_int : IntegrableOn φ (Set.Ici 0) volume)
    (hφ_one : ∫ z in Set.Ioi 0, φ z = 1) (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    ENNReal.ofReal 1 ≤ ∫⁻ z in Set.Ioi 0, ENNReal.ofReal (-(φ z * Real.log (φ z))) :=
  (exp_shannon_core hφ_cont hφ_nn hφ_int hφ_one hφ_haz).1

/-- Equality characterization for continuous half-line hazard-rate differential Shannon entropy
extremality: $\int_0^\infty -\varphi(z) \log \varphi(z)\,\mathrm{d}z = 1$ iff
$\varphi(z) = e^{-z}$ for all $z \ge 0$. -/
theorem exp_shannon_eq_iff_of_hazard_le_one {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_nn : ∀ z ≥ 0, 0 ≤ φ z) (hφ_int : IntegrableOn φ (Set.Ici 0) volume)
    (hφ_one : ∫ z in Set.Ioi 0, φ z = 1) (hφ_haz : ∀ z ≥ 0, φ z ≤ ∫ t in Set.Ioi z, φ t) :
    (∫⁻ z in Set.Ioi 0, ENNReal.ofReal (-(φ z * Real.log (φ z))) = ENNReal.ofReal 1) ↔
      (∀ z ≥ 0, φ z = Real.exp (-z)) :=
  (exp_shannon_core hφ_cont hφ_nn hφ_int hφ_one hφ_haz).2

end ContinuousHazard

/-! ### Part B: Discrete geometric hazard-rate extremality -/

section DiscreteHazard

private def tailSum (ψ : ℕ → ℝ) (k : ℕ) : ℝ := ∑' j, ψ (k + j)

private lemma tailSum_zero {ψ : ℕ → ℝ} (hψ_sum : HasSum ψ 1) : tailSum ψ 0 = 1 := by
  simpa [tailSum] using hψ_sum.tsum_eq

private lemma tailSum_eq_add {ψ : ℕ → ℝ} (hψ_sum : HasSum ψ 1) (k : ℕ) :
    tailSum ψ k = ψ k + tailSum ψ (k + 1) := by
  have hs : Summable (fun j ↦ ψ (k + j)) := by
    simpa only [add_comm k] using (summable_nat_add_iff k).mpr hψ_sum.summable
  rw [tailSum, hs.tsum_eq_zero_add]; simp [tailSum, add_assoc, add_comm 1]

private lemma tendsto_tailSum_atTop {ψ : ℕ → ℝ} (hψ_sum : HasSum ψ 1) :
    Tendsto (tailSum ψ) atTop (𝓝 0) := by
  have hfun : tailSum ψ = fun k ↦ 1 - ∑ i ∈ Finset.range k, ψ i := funext fun k ↦ by
    have hsplit := hψ_sum.summable.sum_add_tsum_nat_add k
    rw [hψ_sum.tsum_eq] at hsplit
    have hcomm : (∑' i, ψ (i + k)) = tailSum ψ k := tsum_congr fun i ↦ by rw [add_comm]
    linarith
  rw [hfun]
  simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hψ_sum.tendsto_sum_nat

private lemma eq_of_le_of_tsum_eq {u v : ℕ → ℝ≥0∞} (huv : ∀ k, u k ≤ v k)
    (htsum : ∑' k, u k = ∑' k, v k) (hne : ∑' k, u k ≠ ∞) : ∀ k, u k = v k := by
  have hadd : ∑' k, v k = (∑' k, u k) + ∑' k, (v k - u k) := by
    rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable]
    exact tsum_congr fun k ↦ (add_tsub_cancel_of_le (huv k)).symm
  have hsub_zero : ∑' k, (v k - u k) = 0 :=
    (ENNReal.add_right_inj hne).mp (by simpa only [add_zero] using hadd.symm.trans htsum.symm)
  exact fun k ↦ le_antisymm (huv k) (tsub_eq_zero_iff_le.mp ((tsum_eq_zero_iff.mp hsub_zero) k))

private lemma geom_tailSum_eq {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hpq : p + q = 1) (k : ℕ) :
    tailSum (fun j ↦ p * q ^ j) k = q ^ k := by
  have hq1 : q < 1 := by linarith
  rw [tailSum, show (fun j ↦ p * q ^ (k + j)) = fun j ↦ (p * q ^ k) * q ^ j by
    ext j; rw [pow_add]; ring, tsum_mul_left, tsum_geometric_of_lt_one hq hq1,
    show 1 - q = p by linarith]
  field_simp [hp.ne']

/-- Discrete geometric hazard-rate stochastic dominance: if $\sum_{j=0}^\infty \psi(j) = 1$ and
$q \sum_{j=0}^\infty \psi(k + j) \le \sum_{j=0}^\infty \psi(k + 1 + j)$ for all $k \in \mathbb{N}$
with $q > 0$, then $q^k \le \sum_{j=0}^\infty \psi(k + j)$ for all $k \in \mathbb{N}$. -/
theorem geom_stochDom_of_hazard_ge {q : ℝ} (hq : 0 < q) {ψ : ℕ → ℝ} (hψ_sum : HasSum ψ 1)
    (hψ_haz : ∀ k, q * (∑' j, ψ (k + j)) ≤ ∑' j, ψ (k + 1 + j)) :
    ∀ k : ℕ, q ^ k ≤ ∑' j, ψ (k + j) := fun k ↦ by
  induction k with
  | zero => simp [hψ_sum.tsum_eq]
  | succ k ih => rw [pow_succ']; exact (mul_le_mul_of_nonneg_left ih hq.le).trans (hψ_haz k)

/-- Characterization of equality in discrete geometric hazard-rate stochastic dominance:
$\sum_{j=0}^\infty \psi(k + j) = q^k$ for all $k \in \mathbb{N}$ iff $\psi(k) = p q^k$ for all
$k \in \mathbb{N}$. -/
theorem geom_stochDom_eq_iff_of_hazard_ge {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hpq : p + q = 1)
    {ψ : ℕ → ℝ} (hψ_sum : HasSum ψ 1) :
    (∀ k : ℕ, ∑' j, ψ (k + j) = q ^ k) ↔ (∀ k : ℕ, ψ k = p * q ^ k) := by
  refine ⟨fun hR k ↦ ?_, fun hψ k ↦ ?_⟩
  · have hrec := tailSum_eq_add hψ_sum k
    rw [tailSum, hR k, tailSum, hR (k + 1)] at hrec
    calc ψ k = q ^ k - q ^ (k + 1) := by linarith
      _ = (1 - q) * q ^ k := by rw [pow_succ']; ring
      _ = p * q ^ k := by rw [show 1 - q = p by linarith]
  · simp_rw [hψ]; exact geom_tailSum_eq hp hq hpq k

private lemma nat_mul_succ_eq_sum_range (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * (j : ℝ) = ∑ k ∈ Finset.range j, 2 * ((k + 1 : ℕ) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ← ih]; push_cast; ring

private lemma tsum_ite_gt (k : ℕ) (g : ℕ → ℝ≥0∞) :
    (∑' j : ℕ, if k < j then g j else 0) = ∑' m : ℕ, g (k + 1 + m) := by
  refine le_antisymm ?_ ?_
  · rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
    calc (∑ j ∈ Finset.range N, if k < j then g j else 0)
        = ∑ j ∈ (Finset.range N).filter (fun j ↦ k < j), g j := by simp [Finset.sum_filter]
      _ ≤ ∑ j ∈ (Finset.range N).image (fun m ↦ k + 1 + m), g j :=
          Finset.sum_le_sum_of_subset fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hj
            exact Finset.mem_image.mpr ⟨j - (k + 1), Finset.mem_range.mpr (by omega), by omega⟩
      _ = ∑ m ∈ Finset.range N, g (k + 1 + m) := Finset.sum_image fun _ _ _ _ h ↦ by omega
      _ ≤ ∑' m : ℕ, g (k + 1 + m) := sum_le_tsum (Finset.range N)
  · rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
    calc (∑ m ∈ Finset.range N, g (k + 1 + m))
        = ∑ j ∈ (Finset.range N).image (fun m ↦ k + 1 + m), g j :=
          (Finset.sum_image fun _ _ _ _ h ↦ by omega).symm
      _ = ∑ j ∈ (Finset.range N).image (fun m ↦ k + 1 + m), (if k < j then g j else 0) :=
          Finset.sum_congr rfl fun j hj ↦ by
            obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hj
            split_ifs <;> [rfl; omega]
      _ ≤ ∑ j ∈ Finset.range (k + 1 + N), (if k < j then g j else 0) :=
          Finset.sum_le_sum_of_subset fun j hj ↦ by
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega)
      _ ≤ ∑' j : ℕ, if k < j then g j else 0 := sum_le_tsum (Finset.range (k + 1 + N))

private lemma tsum_secondFactorial_eq {ψ : ℕ → ℝ} (hψ_nn : ∀ k, 0 ≤ ψ k) (hψ_sum : HasSum ψ 1) :
    ∑' j : ℕ, ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * (j : ℝ) * ψ j) =
      ∑' k : ℕ, ENNReal.ofReal (2 * ((k + 1 : ℕ) : ℝ)) * ENNReal.ofReal (tailSum ψ (k + 1)) := by
  have hterm : ∀ j : ℕ, ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * (j : ℝ) * ψ j) =
      ∑' k : ℕ, if k < j then
        ENNReal.ofReal (2 * ((k + 1 : ℕ) : ℝ)) * ENNReal.ofReal (ψ j) else 0 := fun j ↦ by
    rw [nat_mul_succ_eq_sum_range, Finset.sum_mul,
      ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (by positivity) (hψ_nn j))]
    have hsum_ite : (∑ k ∈ Finset.range j, ENNReal.ofReal (2 * ((k + 1 : ℕ) : ℝ) * ψ j)) =
        ∑ k ∈ Finset.range j,
          (if k < j then ENNReal.ofReal (2 * ((k + 1 : ℕ) : ℝ)) * ENNReal.ofReal (ψ j) else 0) :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp only [Finset.mem_range.mp hk, ↓reduceIte,
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ))]
    rw [hsum_ite]
    exact (tsum_eq_sum fun k hk ↦ by simp [Finset.mem_range.not.mp hk]).symm
  simp_rw [hterm]; rw [tsum_comm]; refine tsum_congr fun k ↦ ?_
  rw [tsum_ite_gt k (fun j ↦ ENNReal.ofReal (2 * ((k + 1 : ℕ) : ℝ)) * ENNReal.ofReal (ψ j)),
    ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hψ_nn (k + 1 + m))
      (by simpa only [add_comm (k + 1)] using (summable_nat_add_iff (k + 1)).mpr hψ_sum.summable)]
  rfl

private lemma tsum_two_mul_succ_pow {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    ∑' k : ℕ, ENNReal.ofReal (2 * ((k + 1 : ℕ) : ℝ)) * ENNReal.ofReal (q ^ (k + 1)) =
      ENNReal.ofReal (2 * q / p ^ 2) := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq.le]; linarith
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  simp_rw [fun k : ℕ ↦ show ENNReal.ofReal (2 * ((k + 1 : ℕ) : ℝ)) * ENNReal.ofReal (q ^ (k + 1)) =
    ENNReal.ofReal (2 * (((k + 1 : ℕ) : ℝ) * q ^ (k + 1))) by
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]]
  have hs_shift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * q ^ (k + 1)) := by
    simpa only [add_comm 1] using (summable_nat_add_iff 1).mpr hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hs_shift.mul_left 2), tsum_mul_left]
  have hshift : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) = ∑' n : ℕ, (n : ℝ) * q ^ n := by
    have hsp := hs.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, CharP.cast_eq_zero, pow_zero, mul_one, zero_add] at hsp
    exact (tsum_congr fun k ↦ by rw [add_comm k 1]).trans hsp
  rw [hshift, tsum_coe_mul_geometric_of_norm_lt_one hnorm,
    show 1 - q = p by linarith, mul_div_assoc']

private lemma geom_secondFactorial_core {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    {ψ : ℕ → ℝ} (hψ_nn : ∀ k, 0 ≤ ψ k) (hψ_sum : HasSum ψ 1)
    (hψ_haz : ∀ k, q * (∑' j, ψ (k + j)) ≤ ∑' j, ψ (k + 1 + j)) :
    ENNReal.ofReal (2 * q / p ^ 2) ≤
        (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (k : ℝ) * ψ k)) ∧
      ((∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (k : ℝ) * ψ k) =
          ENNReal.ofReal (2 * q / p ^ 2)) ↔ (∀ k : ℕ, ψ k = p * q ^ k)) := by
  have hdom := geom_stochDom_of_hazard_ge hq hψ_sum hψ_haz
  have hge : ENNReal.ofReal (2 * q / p ^ 2) ≤
      ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (k : ℝ) * ψ k) := by
    rw [tsum_secondFactorial_eq hψ_nn hψ_sum, ← tsum_two_mul_succ_pow hp hq hpq]
    exact tsum_le_tsum fun k ↦
      mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hdom (k + 1))) zero_le
  refine ⟨hge, ⟨fun heq ↦ ?_, fun hψ ↦ ?_⟩⟩
  · rw [tsum_secondFactorial_eq hψ_nn hψ_sum] at heq
    have huv : ∀ k : ℕ, ENNReal.ofReal (2 * ((k + 1 : ℕ) : ℝ)) * ENNReal.ofReal (q ^ (k + 1)) ≤
        ENNReal.ofReal (2 * ((k + 1 : ℕ) : ℝ)) * ENNReal.ofReal (tailSum ψ (k + 1)) := fun k ↦
      mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hdom (k + 1))) zero_le
    have hon := eq_of_le_of_tsum_eq huv ((tsum_two_mul_succ_pow hp hq hpq).trans heq.symm)
      (by rw [tsum_two_mul_succ_pow hp hq hpq]; exact ENNReal.ofReal_ne_top)
    refine (geom_stochDom_eq_iff_of_hazard_ge hp hq.le hpq hψ_sum).mp fun m ↦ ?_
    rcases m with _ | k
    · simp [hψ_sum.tsum_eq]
    · have hof := (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          ENNReal.ofReal_ne_top).mp (hon k)
      exact ((ENNReal.ofReal_eq_ofReal_iff (pow_nonneg hq.le _)
        ((pow_nonneg hq.le _).trans (hdom (k + 1)))).mp hof).symm
  · simp_rw [hψ]; have hq1 : q < 1 := by linarith
    have hgeom : HasSum (fun k : ℕ ↦ p * q ^ k) 1 := by
      have h1 := (hasSum_geometric_of_lt_one hq.le hq1).mul_left p
      rwa [show p * (1 - q)⁻¹ = 1 by rw [show 1 - q = p by linarith, mul_inv_cancel₀ hp.ne']] at h1
    rw [tsum_secondFactorial_eq (fun k ↦ mul_nonneg hp.le (pow_nonneg hq.le k)) hgeom]
    simp_rw [geom_tailSum_eq hp hq.le hpq]; exact tsum_two_mul_succ_pow hp hq hpq

/-- Discrete geometric hazard-rate second-factorial-moment lower bound:
$2q / p^2 \le \sum_{k=0}^\infty (k + 1) k \psi(k)$. -/
theorem geom_secondFactorial_ge_of_hazard_ge {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    {ψ : ℕ → ℝ} (hψ_nn : ∀ k, 0 ≤ ψ k) (hψ_sum : HasSum ψ 1)
    (hψ_haz : ∀ k, q * (∑' j, ψ (k + j)) ≤ ∑' j, ψ (k + 1 + j)) :
    ENNReal.ofReal (2 * q / p ^ 2) ≤
      ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (k : ℝ) * ψ k) :=
  (geom_secondFactorial_core hp hq hpq hψ_nn hψ_sum hψ_haz).1

/-- Equality characterization for discrete geometric hazard-rate second-factorial-moment
extremality: $\sum_{k=0}^\infty (k + 1) k \psi(k) = 2q / p^2$ iff $\psi(k) = p q^k$ for all
$k \in \mathbb{N}$. -/
theorem geom_secondFactorial_eq_iff_of_hazard_ge {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) {ψ : ℕ → ℝ} (hψ_nn : ∀ k, 0 ≤ ψ k) (hψ_sum : HasSum ψ 1)
    (hψ_haz : ∀ k, q * (∑' j, ψ (k + j)) ≤ ∑' j, ψ (k + 1 + j)) :
    (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (k : ℝ) * ψ k) =
        ENNReal.ofReal (2 * q / p ^ 2)) ↔ (∀ k : ℕ, ψ k = p * q ^ k) :=
  (geom_secondFactorial_core hp hq hpq hψ_nn hψ_sum hψ_haz).2

private lemma pos_on_Ioo_of_zero_endpoints {f f' : ℝ → ℝ} {a b : ℝ} (_hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hcross : ∀ c₁ ∈ Set.Ioo a b, ∀ c₂ ∈ Set.Ioo a b, f' c₁ ≤ 0 → 0 ≤ f' c₂ → c₂ ≤ c₁)
    (ha : f a = 0) (hb : f b = 0) : ∀ t ∈ Set.Ioo a b, 0 < f t := by
  by_contra! h; obtain ⟨t₀, ht₀, hft₀⟩ := h
  obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope f f' ht₀.1
    (hcont.mono (Set.Icc_subset_Icc_right ht₀.2.le)) (fun x hx ↦ hderiv x ⟨hx.1, hx.2.trans ht₀.2⟩)
  obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope f f' ht₀.2
    (hcont.mono (Set.Icc_subset_Icc_left ht₀.1.le)) (fun x hx ↦ hderiv x ⟨ht₀.1.trans hx.1, hx.2⟩)
  have hf'c₁ : f' c₁ ≤ 0 := by
    rw [hc₁_eq, ha, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg hft₀ (sub_pos.mpr ht₀.1).le
  have hf'c₂ : 0 ≤ f' c₂ := by
    rw [hc₂_eq, hb, zero_sub]; exact div_nonneg (neg_nonneg.mpr hft₀) (sub_pos.mpr ht₀.2).le
  linarith [hc₁.2, hc₂.1,
    hcross c₁ ⟨hc₁.1, hc₁.2.trans ht₀.2⟩ c₂ ⟨ht₀.1.trans hc₂.1, hc₂.2⟩ hf'c₁ hf'c₂]

private lemma strictAntiOn_one_sub_div_Ioo :
    StrictAntiOn (fun t : ℝ ↦ (1 - t) / t) (Set.Ioo 0 1) := fun _ hx _ hy hxy ↦ by
  dsimp only; rw [div_lt_div_iff₀ hy.1 hx.1]; nlinarith

private lemma discrete_rpow_ineq_aux {q α s : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα0 : 0 < α)
    (hs : (s = 1 ∧ α < 1) ∨ (s = -1 ∧ 1 < α)) :
    (∀ t ∈ Set.Icc q 1, 0 ≤ s * ((1 - q ^ α) * (1 - t) ^ α - (1 - q) ^ α * (1 - t ^ α))) ∧
      (∀ t ∈ Set.Ico q 1,
        (1 - q) ^ α * (1 - t ^ α) = (1 - q ^ α) * (1 - t) ^ α → t = q) := by
  let f : ℝ → ℝ := fun t ↦ s * ((1 - q ^ α) * (1 - t) ^ α - (1 - q) ^ α * (1 - t ^ α))
  let f' : ℝ → ℝ := fun t ↦
    s * (α * t ^ (α - 1) * ((1 - q) ^ α - (1 - q ^ α) * ((1 - t) / t) ^ (α - 1)))
  have h1c : Continuous (fun t : ℝ ↦ 1 - t) := continuous_const.sub continuous_id
  have hcont : ContinuousOn f (Set.Icc q 1) := continuousOn_const.mul
    ((continuousOn_const.mul (h1c.continuousOn.rpow_const fun _ _ ↦ Or.inr hα0.le)).sub
      (continuousOn_const.mul (continuousOn_const.sub
        (continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr hα0.le))))
  have hderiv : ∀ t ∈ Set.Ioo q 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    have ht0 : 0 < t := hq0.trans ht.1; have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ α) (-α * (1 - t) ^ (α - 1)) t :=
      by simpa using ((hasDerivAt_id t).const_sub 1).rpow_const (p := α) (Or.inl h1t.ne')
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ α) (-α * t ^ (α - 1)) t :=
      by simpa using ((hasDerivAt_id t).rpow_const (p := α) (Or.inl ht0.ne')).const_sub 1
    refine ((hd1.const_mul (1 - q ^ α)).sub (hd2.const_mul ((1 - q) ^ α))).const_mul s
      |>.congr_deriv ?_
    dsimp [f']; rw [Real.div_rpow h1t.le ht0.le (α - 1)]
    field_simp [(Real.rpow_pos_of_pos ht0 (α - 1)).ne']; ring
  have hqα1 : 0 < 1 - q ^ α := sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hα0)
  have hcross : ∀ c₁ ∈ Set.Ioo q 1, ∀ c₂ ∈ Set.Ioo q 1, f' c₁ ≤ 0 → 0 ≤ f' c₂ → c₂ ≤ c₁ := by
    intro c₁ hc₁ c₂ hc₂ h1 h2; by_contra! hlt
    have hc1_pos : 0 < α * c₁ ^ (α - 1) := mul_pos hα0 (Real.rpow_pos_of_pos (hq0.trans hc₁.1) _)
    have hc2_pos : 0 < α * c₂ ^ (α - 1) := mul_pos hα0 (Real.rpow_pos_of_pos (hq0.trans hc₂.1) _)
    have hdiv_lt := strictAntiOn_one_sub_div_Ioo
      ⟨hq0.trans hc₁.1, hc₁.2⟩ ⟨hq0.trans hc₂.1, hc₂.2⟩ hlt
    have hdiv2_pos : 0 < (1 - c₂) / c₂ := div_pos (sub_pos.mpr hc₂.2) (hq0.trans hc₂.1)
    rcases hs with ⟨rfl, hlt1⟩ | ⟨rfl, hgt1⟩
    · have h1' : α * c₁ ^ (α - 1) * ((1 - q) ^ α - (1 - q ^ α) * ((1 - c₁) / c₁) ^ (α - 1)) ≤ 0 :=
        by dsimp [f'] at h1; linarith
      have h2' : 0 ≤ α * c₂ ^ (α - 1) * ((1 - q) ^ α - (1 - q ^ α) * ((1 - c₂) / c₂) ^ (α - 1)) :=
        by dsimp [f'] at h2; linarith
      have hle1 : (1 - q) ^ α ≤ (1 - q ^ α) * ((1 - c₁) / c₁) ^ (α - 1) := by
        linarith [nonpos_of_mul_nonpos_right h1' hc1_pos]
      have hle2 : (1 - q ^ α) * ((1 - c₂) / c₂) ^ (α - 1) ≤ (1 - q) ^ α := by
        linarith [nonneg_of_mul_nonneg_right h2' hc2_pos]
      have hpow := le_of_mul_le_mul_left (hle2.trans hle1) hqα1
      linarith [Real.rpow_lt_rpow_of_neg hdiv2_pos hdiv_lt (sub_neg.mpr hlt1)]
    · have h1' : α * c₁ ^ (α - 1) * ((1 - q ^ α) * ((1 - c₁) / c₁) ^ (α - 1) - (1 - q) ^ α) ≤ 0 :=
        by dsimp [f'] at h1; linarith
      have h2' : 0 ≤ α * c₂ ^ (α - 1) * ((1 - q ^ α) * ((1 - c₂) / c₂) ^ (α - 1) - (1 - q) ^ α) :=
        by dsimp [f'] at h2; linarith
      have hle1 : (1 - q ^ α) * ((1 - c₁) / c₁) ^ (α - 1) ≤ (1 - q) ^ α := by
        linarith [nonpos_of_mul_nonpos_right h1' hc1_pos]
      have hle2 : (1 - q) ^ α ≤ (1 - q ^ α) * ((1 - c₂) / c₂) ^ (α - 1) := by
        linarith [nonneg_of_mul_nonneg_right h2' hc2_pos]
      have hpow := le_of_mul_le_mul_left (hle1.trans hle2) hqα1
      linarith [Real.rpow_lt_rpow hdiv2_pos.le hdiv_lt (sub_pos.mpr hgt1)]
  have ha : f q = 0 := by dsimp [f]; ring
  have hb : f 1 = 0 := by simp only [f, sub_self, Real.zero_rpow hα0.ne', mul_zero, Real.one_rpow]
  have hpos := pos_on_Ioo_of_zero_endpoints hq1 hcont hderiv hcross ha hb
  refine ⟨fun t ht ↦ ?_, fun t ht heq ↦ ?_⟩
  · rcases ht.1.eq_or_lt with rfl | hqt
    · exact ha.ge
    · rcases ht.2.eq_or_lt with rfl | ht1
      · exact hb.ge
      · exact (hpos t ⟨hqt, ht1⟩).le
  · rcases ht.1.eq_or_lt with rfl | hqt
    · rfl
    · exact False.elim ((hpos t ⟨hqt, ht.2⟩).ne' (by simp [f, heq]))

private lemma discrete_shannon_ineq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    let c := -(p * Real.log p + q * Real.log q) / p;
    (∀ t ∈ Set.Icc q 1, 0 ≤ -(1 - t) * Real.log (1 - t) - t * Real.log t - c * (1 - t)) ∧
      (∀ t ∈ Set.Ico q 1,
        -(1 - t) * Real.log (1 - t) - t * Real.log t - c * (1 - t) = 0 → t = q) := by
  intro c; have hq1 : q < 1 := by linarith
  let g : ℝ → ℝ := fun t ↦ -(1 - t) * Real.log (1 - t) - t * Real.log t - c * (1 - t)
  let g' : ℝ → ℝ := fun t ↦ Real.log ((1 - t) / t) + c
  have hcont : ContinuousOn g (Set.Icc q 1) := by
    have h1c : Continuous (fun t : ℝ ↦ 1 - t) := continuous_const.sub continuous_id
    have hneg : Continuous (fun t : ℝ ↦ -(1 - t) * Real.log (1 - t)) :=
      (Real.continuous_mul_log.comp h1c).neg.congr fun t ↦
        (neg_mul (1 - t) (Real.log (1 - t))).symm
    exact ((hneg.sub Real.continuous_mul_log).sub (continuous_const.mul h1c)).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo q 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht0 : 0 < t := hq.trans ht.1; have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(1 - x) * Real.log (1 - x)) (Real.log (1 - t) + 1) t := by
      have h2 : HasDerivAt (fun x : ℝ ↦ -(1 - x)) 1 t :=
        ((hasDerivAt_id t).sub_const 1).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by simp only [id_eq]; ring)
      refine (h2.mul ((hasDerivAt_id t).const_sub 1 |>.log h1t.ne')).congr_deriv ?_
      simp only [id_eq]; field_simp [h1t.ne']
    have hd2 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log t + 1) t := by
      refine ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
      simp only [id_eq]; field_simp [ht0.ne']
    have hd3 : HasDerivAt (fun x : ℝ ↦ c * (1 - x)) (-c) t :=
      ((hasDerivAt_id t).const_sub 1).const_mul c |>.congr_deriv (by ring)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    dsimp [g']; rw [Real.log_div h1t.ne' ht0.ne']; ring
  have hcross : ∀ c₁ ∈ Set.Ioo q 1, ∀ c₂ ∈ Set.Ioo q 1, g' c₁ ≤ 0 → 0 ≤ g' c₂ → c₂ ≤ c₁ := by
    intro c₁ hc₁ c₂ hc₂ h1 h2; by_contra! hlt
    have hdiv_lt := strictAntiOn_one_sub_div_Ioo
      ⟨hq.trans hc₁.1, hc₁.2⟩ ⟨hq.trans hc₂.1, hc₂.2⟩ hlt
    have hlog_lt := Real.log_lt_log (div_pos (sub_pos.mpr hc₂.2) (hq.trans hc₂.1)) hdiv_lt
    dsimp [g'] at h1 h2; linarith
  have ha : g q = 0 := by
    dsimp [g, c]; rw [show 1 - q = p by linarith]; field_simp [hp.ne']; ring
  have hb : g 1 = 0 := by simp [g]
  have hpos := pos_on_Ioo_of_zero_endpoints hq1 hcont hderiv hcross ha hb
  refine ⟨fun t ht ↦ ?_, fun t ht heq ↦ ?_⟩
  · rcases ht.1.eq_or_lt with rfl | hqt
    · exact ha.ge
    · rcases ht.2.eq_or_lt with rfl | ht1
      · exact hb.ge
      · exact (hpos t ⟨hqt, ht1⟩).le
  · rcases ht.1.eq_or_lt with rfl | hqt
    · rfl
    · exact False.elim ((hpos t ⟨hqt, ht.2⟩).ne' heq)

private lemma summable_of_tsum_ofReal_eq (a : ℕ → ℝ) {r : ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (heq : (∑' k, ENNReal.ofReal (a k)) = ENNReal.ofReal r) : Summable a := by
  have hne : (∑' k, ENNReal.ofReal (a k)) ≠ ∞ := heq ▸ ENNReal.ofReal_ne_top
  let b : ℕ → ℝ≥0 := fun k ↦ ⟨a k, ha_nn k⟩
  have ha_eq : (fun k ↦ ENNReal.ofReal (a k)) = fun k ↦ ((b k : ℝ≥0) : ℝ≥0∞) :=
    funext fun k ↦ ENNReal.ofReal_eq_coe_nnreal (ha_nn k)
  exact NNReal.summable_coe.mpr
    (ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [ha_eq] using hne))

private lemma telescoping_ge_and_eq_iff {a : ℕ → ℝ} {Φ : ℝ → ℝ} {R : ℕ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (hR0 : R 0 = 1) (hΦ1 : 0 ≤ Φ 1)
    (hR_tend : Tendsto (fun M ↦ Φ (R M)) atTop (𝓝 0))
    (hstep : ∀ k, Φ (R k) - Φ (R (k + 1)) ≤ a k) :
    ENNReal.ofReal (Φ 1) ≤ (∑' k, ENNReal.ofReal (a k)) ∧
      ((∑' k, ENNReal.ofReal (a k) = ENNReal.ofReal (Φ 1)) →
        ∀ k, Φ (R k) - Φ (R (k + 1)) = a k) := by
  have hsum_le : ∀ M : ℕ, Φ 1 - Φ (R M) ≤ ∑ k ∈ Finset.range M, a k := fun M ↦ by
    rw [← hR0, ← Finset.sum_range_sub' (fun k ↦ Φ (R k)) M]
    exact Finset.sum_le_sum fun k _ ↦ hstep k
  have h0 : Tendsto (fun _ : ℕ ↦ Φ 1) atTop (𝓝 (Φ 1)) := tendsto_const_nhds
  have hge : ENNReal.ofReal (Φ 1) ≤ ∑' k, ENNReal.ofReal (a k) := by
    have htend_lhs : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (Φ 1 - Φ (R M))) atTop
        (𝓝 (ENNReal.ofReal (Φ 1))) := by
      conv_rhs => rw [← sub_zero (Φ 1)]
      exact (ENNReal.continuous_ofReal.tendsto (Φ 1 - 0)).comp (h0.sub hR_tend)
    refine le_of_tendsto htend_lhs (Eventually.of_forall fun M ↦ ?_)
    calc ENNReal.ofReal (Φ 1 - Φ (R M))
        ≤ ENNReal.ofReal (∑ k ∈ Finset.range M, a k) := ENNReal.ofReal_le_ofReal (hsum_le M)
      _ = ∑ k ∈ Finset.range M, ENNReal.ofReal (a k) :=
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ha_nn k
      _ ≤ ∑' k, ENNReal.ofReal (a k) := sum_le_tsum (Finset.range M)
  refine ⟨hge, fun heq k₀ ↦ ?_⟩
  have hsumm := summable_of_tsum_ofReal_eq a ha_nn heq
  have htsum_eq : ∑' k, a k = Φ 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg ha_nn hsumm] at heq
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg ha_nn) hΦ1).mp heq
  have hd_nn : ∀ k, 0 ≤ a k - (Φ (R k) - Φ (R (k + 1))) := fun k ↦ sub_nonneg.mpr (hstep k)
  have htend_diff : Tendsto (fun M : ℕ ↦ (∑ k ∈ Finset.range M, a k) - (Φ 1 - Φ (R M)))
      atTop (𝓝 0) := by
    have h1 := hsumm.hasSum.tendsto_sum_nat; rw [htsum_eq] at h1
    simpa only [sub_zero, sub_self] using h1.sub (h0.sub hR_tend)
  have hd_le0 : a k₀ - (Φ (R k₀) - Φ (R (k₀ + 1))) ≤ 0 := by
    simpa only [sub_zero] using le_of_tendsto (tendsto_const_nhds.sub htend_diff)
      (eventually_atTop.mpr ⟨k₀ + 1, fun M hM ↦ by
        have h1 := Finset.single_le_sum (fun k _ ↦ hd_nn k) (Finset.mem_range.mpr hM)
        rw [Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k ↦ Φ (R k)) M, hR0] at h1
        linarith⟩)
  linarith [hd_nn k₀]

private lemma telescoping_le_and_eq_iff {a : ℕ → ℝ} {Φ : ℝ → ℝ} {R : ℕ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (hR0 : R 0 = 1) (hΦ_nn : ∀ M, 0 ≤ Φ (R M))
    (hR_tend : Tendsto (fun M ↦ Φ (R M)) atTop (𝓝 0))
    (hstep : ∀ k, a k ≤ Φ (R k) - Φ (R (k + 1))) :
    (∑' k, ENNReal.ofReal (a k)) ≤ ENNReal.ofReal (Φ 1) ∧
      ((∑' k, ENNReal.ofReal (a k) = ENNReal.ofReal (Φ 1)) →
        ∀ k, a k = Φ (R k) - Φ (R (k + 1))) := by
  have hsum_le : ∀ M : ℕ, ∑ k ∈ Finset.range M, a k ≤ Φ 1 - Φ (R M) := fun M ↦ by
    rw [← hR0, ← Finset.sum_range_sub' (fun k ↦ Φ (R k)) M]
    exact Finset.sum_le_sum fun k _ ↦ hstep k
  have hle : (∑' k, ENNReal.ofReal (a k)) ≤ ENNReal.ofReal (Φ 1) := by
    rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun M ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ha_nn k]
    exact ENNReal.ofReal_le_ofReal (by linarith [hsum_le M, hΦ_nn M])
  refine ⟨hle, fun heq k₀ ↦ ?_⟩
  have hsumm := summable_of_tsum_ofReal_eq a ha_nn heq
  have h0 : Tendsto (fun _ : ℕ ↦ Φ 1) atTop (𝓝 (Φ 1)) := tendsto_const_nhds
  have htsum_eq : ∑' k, a k = Φ 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg ha_nn hsumm] at heq
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg ha_nn) (by simpa [hR0] using hΦ_nn 0)).mp heq
  have hd_nn : ∀ k, 0 ≤ (Φ (R k) - Φ (R (k + 1))) - a k := fun k ↦ sub_nonneg.mpr (hstep k)
  have htend_diff : Tendsto (fun M : ℕ ↦ (Φ 1 - Φ (R M)) - ∑ k ∈ Finset.range M, a k)
      atTop (𝓝 0) := by
    have h1 := hsumm.hasSum.tendsto_sum_nat; rw [htsum_eq] at h1
    simpa only [sub_zero, sub_self] using (h0.sub hR_tend).sub h1
  have hd_le0 : (Φ (R k₀) - Φ (R (k₀ + 1))) - a k₀ ≤ 0 := by
    simpa only [sub_zero] using le_of_tendsto (tendsto_const_nhds.sub htend_diff)
      (eventually_atTop.mpr ⟨k₀ + 1, fun M hM ↦ by
        have h1 := Finset.single_le_sum (fun k _ ↦ hd_nn k) (Finset.mem_range.mpr hM)
        rw [Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k ↦ Φ (R k)) M, hR0] at h1
        linarith⟩)
  linarith [hd_nn k₀]

private lemma psi_eq_geom_of_ratio_eq {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hpq : p + q = 1)
    {ψ : ℕ → ℝ} (hψ_sum : HasSum ψ 1) (hratio : ∀ k, tailSum ψ (k + 1) = q * tailSum ψ k) :
    ∀ k : ℕ, ψ k = p * q ^ k := by
  refine (geom_stochDom_eq_iff_of_hazard_ge hp hq hpq hψ_sum).mp fun k ↦ ?_
  induction k with
  | zero => simp [hψ_sum.tsum_eq]
  | succ k ih => rw [← tailSum, hratio k, tailSum, ih, pow_succ']

private lemma tsum_geom_rpow_eq {p q α : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hα0 : 0 < α) :
    ∑' k : ℕ, ENNReal.ofReal (p * q ^ k) ^ α = ENNReal.ofReal (p ^ α / (1 - q ^ α)) := by
  have hq1 : q < 1 := by linarith
  have hqα1 : q ^ α < 1 := Real.rpow_lt_one hq.le hq1 hα0
  have hqα0 : 0 ≤ q ^ α := Real.rpow_nonneg hq.le α
  have hs := (hasSum_geometric_of_lt_one hqα0 hqα1).summable.mul_left (p ^ α)
  have hcongr : ∀ k : ℕ, ENNReal.ofReal (p * q ^ k) ^ α = ENNReal.ofReal (p ^ α * (q ^ α) ^ k) :=
    fun k ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hp.le (pow_nonneg hq.le k)) hα0.le,
        Real.mul_rpow hp.le (pow_nonneg hq.le k), ← Real.rpow_natCast q k,
        ← Real.rpow_mul hq.le, mul_comm (k : ℝ) α, Real.rpow_mul hq.le, Real.rpow_natCast]
  simp_rw [hcongr]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Real.rpow_nonneg hp.le α)
    (pow_nonneg hqα0 k)) hs, tsum_mul_left, tsum_geometric_of_lt_one hqα0 hqα1, div_eq_mul_inv]

private lemma rpow_step_diff {p q α R₀ R₁ ψ₀ : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hα0 : 0 < α) (hα_ne : α ≠ 1) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hψ₀ : 0 < ψ₀)
    (hrec : R₀ = ψ₀ + R₁) (hhaz : q * R₀ ≤ R₁) :
    let c := p ^ α / (1 - q ^ α);
    (α < 1 → c * R₀ ^ α - c * R₁ ^ α ≤ ψ₀ ^ α) ∧
    (1 < α → ψ₀ ^ α ≤ c * R₀ ^ α - c * R₁ ^ α) ∧
    (c * R₀ ^ α - c * R₁ ^ α = ψ₀ ^ α → R₁ = q * R₀) := by
  intro c; have hq1 : q < 1 := by linarith
  have hqα1 : 0 < 1 - q ^ α := sub_pos.mpr (Real.rpow_lt_one hq.le hq1 hα0)
  have hR₀α : R₀ ^ α ≠ 0 := (Real.rpow_pos_of_pos hR₀ α).ne'
  have h1 : (1 - (R₁ / R₀) ^ α) * R₀ ^ α = R₀ ^ α - R₁ ^ α := by
    rw [Real.div_rpow hR₁.le hR₀.le]; field_simp [hR₀α]
  have h2 : (1 - R₁ / R₀) ^ α * R₀ ^ α = ψ₀ ^ α := by
    rw [← Real.mul_rpow (sub_nonneg.mpr ((div_le_one hR₀).mpr (by linarith))) hR₀.le,
      show (1 - R₁ / R₀) * R₀ = ψ₀ by field_simp [hR₀.ne']; linarith]
  have ht_mem : R₁ / R₀ ∈ Set.Ico q 1 :=
    ⟨(le_div_iff₀ hR₀).mpr hhaz, (div_lt_one hR₀).mpr (by linarith)⟩
  have hp_eq : 1 - q = p := by linarith
  refine ⟨fun hlt1 ↦ ?_, fun hgt1 ↦ ?_, fun heq ↦ ?_⟩
  · have hineq := (discrete_rpow_ineq_aux hq hq1 hα0 (Or.inl ⟨rfl, hlt1⟩)).1
      _ (Set.Ico_subset_Icc_self ht_mem)
    rw [one_mul, sub_nonneg, hp_eq] at hineq
    have h4 : p ^ α * (R₀ ^ α - R₁ ^ α) ≤ (1 - q ^ α) * ψ₀ ^ α := by
      calc p ^ α * (R₀ ^ α - R₁ ^ α) = p ^ α * (1 - (R₁ / R₀) ^ α) * R₀ ^ α := by rw [← h1]; ring
        _ ≤ (1 - q ^ α) * (1 - R₁ / R₀) ^ α * R₀ ^ α :=
            mul_le_mul_of_nonneg_right hineq (Real.rpow_pos_of_pos hR₀ α).le
        _ = (1 - q ^ α) * ψ₀ ^ α := by rw [← h2]; ring
    dsimp [c]; rw [← mul_sub, div_mul_eq_mul_div, div_le_iff₀ hqα1, mul_comm (ψ₀ ^ α)]; exact h4
  · have hineq := (discrete_rpow_ineq_aux hq hq1 hα0 (Or.inr ⟨rfl, hgt1⟩)).1
      _ (Set.Ico_subset_Icc_self ht_mem)
    rw [neg_one_mul, neg_sub, sub_nonneg, hp_eq] at hineq
    have h4 : (1 - q ^ α) * ψ₀ ^ α ≤ p ^ α * (R₀ ^ α - R₁ ^ α) := by
      calc (1 - q ^ α) * ψ₀ ^ α = (1 - q ^ α) * (1 - R₁ / R₀) ^ α * R₀ ^ α := by rw [← h2]; ring
        _ ≤ p ^ α * (1 - (R₁ / R₀) ^ α) * R₀ ^ α :=
            mul_le_mul_of_nonneg_right hineq (Real.rpow_pos_of_pos hR₀ α).le
        _ = p ^ α * (R₀ ^ α - R₁ ^ α) := by rw [← h1]; ring
    dsimp [c]; rw [← mul_sub, div_mul_eq_mul_div, le_div_iff₀ hqα1, mul_comm (ψ₀ ^ α)]; exact h4
  · have hk' : p ^ α * (R₀ ^ α - R₁ ^ α) = (1 - q ^ α) * ψ₀ ^ α := by
      dsimp [c] at heq; rw [← mul_sub, div_mul_eq_mul_div, div_eq_iff hqα1.ne'] at heq; linarith
    have hpt_eq : (1 - q) ^ α * (1 - (R₁ / R₀) ^ α) = (1 - q ^ α) * (1 - R₁ / R₀) ^ α := by
      rw [hp_eq]; apply mul_right_cancel₀ hR₀α
      calc p ^ α * (1 - (R₁ / R₀) ^ α) * R₀ ^ α = p ^ α * (R₀ ^ α - R₁ ^ α) := by rw [← h1]; ring
        _ = (1 - q ^ α) * ψ₀ ^ α := hk'
        _ = (1 - q ^ α) * (1 - R₁ / R₀) ^ α * R₀ ^ α := by rw [← h2]; ring
    rcases lt_or_gt_of_ne hα_ne with hlt1 | hgt1
    · exact (div_eq_iff hR₀.ne').mp
        ((discrete_rpow_ineq_aux hq hq1 hα0 (Or.inl ⟨rfl, hlt1⟩)).2 _ ht_mem hpt_eq)
    · exact (div_eq_iff hR₀.ne').mp
        ((discrete_rpow_ineq_aux hq hq1 hα0 (Or.inr ⟨rfl, hgt1⟩)).2 _ ht_mem hpt_eq)

private lemma geom_rpow_core {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ k, 0 < ψ k) (hψ_sum : HasSum ψ 1)
    (hψ_haz : ∀ k, q * (∑' j, ψ (k + j)) ≤ ∑' j, ψ (k + 1 + j))
    {α : ℝ} (hα0 : 0 < α) (hα_ne : α ≠ 1) :
    (α < 1 → ENNReal.ofReal (p ^ α / (1 - q ^ α)) ≤ ∑' k : ℕ, ENNReal.ofReal (ψ k) ^ α) ∧
    (1 < α → ∑' k : ℕ, ENNReal.ofReal (ψ k) ^ α ≤ ENNReal.ofReal (p ^ α / (1 - q ^ α))) ∧
    ((∑' k : ℕ, ENNReal.ofReal (ψ k) ^ α = ENNReal.ofReal (p ^ α / (1 - q ^ α))) ↔
      (∀ k : ℕ, ψ k = p * q ^ k)) := by
  have hq1 : q < 1 := by linarith
  have hqα1 : 0 < 1 - q ^ α := sub_pos.mpr (Real.rpow_lt_one hq.le hq1 hα0)
  have hdom := geom_stochDom_of_hazard_ge hq hψ_sum hψ_haz
  have hR_pos : ∀ k, 0 < tailSum ψ k := fun k ↦ (pow_pos hq k).trans_le (hdom k)
  let c : ℝ := p ^ α / (1 - q ^ α); let Φ : ℝ → ℝ := fun r ↦ c * r ^ α
  have hΦ1 : 0 ≤ Φ 1 := by simpa [Φ, c] using div_nonneg (Real.rpow_nonneg hp.le α) hqα1.le
  have hR_tend : Tendsto (fun M ↦ Φ (tailSum ψ M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M ↦ (tailSum ψ M) ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) :=
      (Real.continuous_rpow_const hα0.le).tendsto 0 |>.comp (tendsto_tailSum_atTop hψ_sum)
    rw [Real.zero_rpow hα0.ne'] at h1; simpa [Φ] using h1.const_mul c
  have hcongr : ∀ k : ℕ, ENNReal.ofReal (ψ k) ^ α = ENNReal.ofReal (ψ k ^ α) :=
    fun k ↦ ENNReal.ofReal_rpow_of_nonneg (hψ_pos k).le hα0.le
  simp_rw [hcongr]
  have hstep_le : α < 1 → ∀ k, Φ (tailSum ψ k) - Φ (tailSum ψ (k + 1)) ≤ ψ k ^ α :=
    fun hα1 k ↦ (rpow_step_diff hp hq hpq hα0 hα_ne (hR_pos k) (hR_pos (k + 1)) (hψ_pos k)
      (tailSum_eq_add hψ_sum k) (hψ_haz k)).1 hα1
  have hstep_ge : 1 < α → ∀ k, ψ k ^ α ≤ Φ (tailSum ψ k) - Φ (tailSum ψ (k + 1)) :=
    fun hα1 k ↦ (rpow_step_diff hp hq hpq hα0 hα_ne (hR_pos k) (hR_pos (k + 1)) (hψ_pos k)
      (tailSum_eq_add hψ_sum k) (hψ_haz k)).2.1 hα1
  have hΦ_nn : ∀ M, 0 ≤ Φ (tailSum ψ M) := fun M ↦
    mul_nonneg (div_nonneg (Real.rpow_nonneg hp.le α) hqα1.le) (Real.rpow_nonneg (hR_pos M).le α)
  refine ⟨fun hα1 ↦ ?_, fun hα1 ↦ ?_, ⟨fun heq ↦ ?_, fun hψ ↦ ?_⟩⟩
  · simpa [Φ, c] using (telescoping_ge_and_eq_iff (fun k ↦ Real.rpow_nonneg (hψ_pos k).le α)
      (tailSum_zero hψ_sum) hΦ1 hR_tend (hstep_le hα1)).1
  · simpa [Φ, c] using (telescoping_le_and_eq_iff (fun k ↦ Real.rpow_nonneg (hψ_pos k).le α)
      (tailSum_zero hψ_sum) hΦ_nn hR_tend (hstep_ge hα1)).1
  · refine psi_eq_geom_of_ratio_eq hp hq.le hpq hψ_sum fun k ↦
      (rpow_step_diff hp hq hpq hα0 hα_ne (hR_pos k) (hR_pos (k + 1)) (hψ_pos k)
        (tailSum_eq_add hψ_sum k) (hψ_haz k)).2.2 ?_
    rcases lt_or_gt_of_ne hα_ne with hα1 | hα1
    · exact (telescoping_ge_and_eq_iff (fun k ↦ Real.rpow_nonneg (hψ_pos k).le α)
        (tailSum_zero hψ_sum) hΦ1 hR_tend (hstep_le hα1)).2 (by simpa [Φ, c] using heq) k
    · exact ((telescoping_le_and_eq_iff (fun k ↦ Real.rpow_nonneg (hψ_pos k).le α)
        (tailSum_zero hψ_sum) hΦ_nn hR_tend (hstep_ge hα1)).2 (by simpa [Φ, c] using heq) k).symm
  · simp_rw [← hcongr, hψ]; exact tsum_geom_rpow_eq hp hq hpq hα0

/-- Discrete geometric hazard-rate Rényi power lower bound for $\alpha \in (0, 1)$:
$p^\alpha / (1 - q^\alpha) \le \sum_{k=0}^\infty \psi(k)^\alpha$. -/
theorem geom_tsum_rpow_ge_of_hazard_ge_of_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) {ψ : ℕ → ℝ} (hψ_pos : ∀ k, 0 < ψ k) (hψ_sum : HasSum ψ 1)
    (hψ_haz : ∀ k, q * (∑' j, ψ (k + j)) ≤ ∑' j, ψ (k + 1 + j))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ENNReal.ofReal (p ^ α / (1 - q ^ α)) ≤ ∑' k : ℕ, ENNReal.ofReal (ψ k) ^ α :=
  (geom_rpow_core hp hq hpq hψ_pos hψ_sum hψ_haz hα0 hα1.ne).1 hα1

/-- Equality characterization for discrete geometric hazard-rate Rényi power extremality with
$\alpha \in (0, 1)$: $\sum_{k=0}^\infty \psi(k)^\alpha = p^\alpha / (1 - q^\alpha)$ iff
$\psi(k) = p q^k$ for all $k \in \mathbb{N}$. -/
theorem geom_tsum_rpow_eq_iff_of_hazard_ge_of_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) {ψ : ℕ → ℝ} (hψ_pos : ∀ k, 0 < ψ k) (hψ_sum : HasSum ψ 1)
    (hψ_haz : ∀ k, q * (∑' j, ψ (k + j)) ≤ ∑' j, ψ (k + 1 + j))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' k : ℕ, ENNReal.ofReal (ψ k) ^ α = ENNReal.ofReal (p ^ α / (1 - q ^ α))) ↔
      (∀ k : ℕ, ψ k = p * q ^ k) :=
  (geom_rpow_core hp hq hpq hψ_pos hψ_sum hψ_haz hα0 hα1.ne).2.2

/-- Discrete geometric hazard-rate Rényi power upper bound for $\alpha > 1$:
$\sum_{k=0}^\infty \psi(k)^\alpha \le p^\alpha / (1 - q^\alpha)$. -/
theorem geom_tsum_rpow_le_of_hazard_ge_of_one_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) {ψ : ℕ → ℝ} (hψ_pos : ∀ k, 0 < ψ k) (hψ_sum : HasSum ψ 1)
    (hψ_haz : ∀ k, q * (∑' j, ψ (k + j)) ≤ ∑' j, ψ (k + 1 + j)) {α : ℝ} (hα1 : 1 < α) :
    ∑' k : ℕ, ENNReal.ofReal (ψ k) ^ α ≤ ENNReal.ofReal (p ^ α / (1 - q ^ α)) :=
  (geom_rpow_core hp hq hpq hψ_pos hψ_sum hψ_haz (zero_lt_one.trans hα1) hα1.ne').2.1 hα1

/-- Equality characterization for discrete geometric hazard-rate Rényi power extremality with
$\alpha > 1$: $\sum_{k=0}^\infty \psi(k)^\alpha = p^\alpha / (1 - q^\alpha)$ iff
$\psi(k) = p q^k$ for all $k \in \mathbb{N}$. -/
theorem geom_tsum_rpow_eq_iff_of_hazard_ge_of_one_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) {ψ : ℕ → ℝ} (hψ_pos : ∀ k, 0 < ψ k) (hψ_sum : HasSum ψ 1)
    (hψ_haz : ∀ k, q * (∑' j, ψ (k + j)) ≤ ∑' j, ψ (k + 1 + j)) {α : ℝ} (hα1 : 1 < α) :
    (∑' k : ℕ, ENNReal.ofReal (ψ k) ^ α = ENNReal.ofReal (p ^ α / (1 - q ^ α))) ↔
      (∀ k : ℕ, ψ k = p * q ^ k) :=
  (geom_rpow_core hp hq hpq hψ_pos hψ_sum hψ_haz (zero_lt_one.trans hα1) hα1.ne').2.2

private lemma shannon_step_identity {R₀ R₁ ψ₀ c : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hψ₀ : 0 < ψ₀) (hrec : R₀ = ψ₀ + R₁) :
    let t := R₁ / R₀;
    -(ψ₀ * Real.log ψ₀) - (c * (R₀ - R₁) + (-R₀ * Real.log R₀ - -R₁ * Real.log R₁)) =
      R₀ * (-(1 - t) * Real.log (1 - t) - t * Real.log t - c * (1 - t)) := by
  intro t
  have h1t : 1 - t = ψ₀ / R₀ := by
    rw [eq_div_iff hR₀.ne', sub_mul, div_mul_cancel₀ _ hR₀.ne']; linarith
  have hψ_eq : ψ₀ = R₀ * (1 - t) := by rw [h1t]; field_simp [hR₀.ne']
  have hR₁_eq : R₁ = R₀ * t := by dsimp [t]; field_simp [hR₀.ne']
  have h1t_pos : 0 < 1 - t := h1t ▸ div_pos hψ₀ hR₀
  have ht_pos : 0 < t := div_pos hR₁ hR₀
  have hsub_eq : R₀ - R₁ = R₀ * (1 - t) := by linarith [hrec, hψ_eq]
  rw [hψ_eq, Real.log_mul hR₀.ne' h1t_pos.ne', hsub_eq]
  conv_lhs => rw [hR₁_eq, Real.log_mul hR₀.ne' ht_pos.ne']
  ring

private lemma psi_le_one {ψ : ℕ → ℝ} (hψ_nn : ∀ k, 0 ≤ ψ k) (hψ_sum : HasSum ψ 1) (k : ℕ) :
    ψ k ≤ 1 := by
  have h1 : ψ k ≤ ∑' j, ψ j := hψ_sum.summable.le_tsum k (fun j _ ↦ hψ_nn j)
  rwa [hψ_sum.tsum_eq] at h1

private lemma tsum_geom_shannon_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    ∑' k : ℕ, ENNReal.ofReal (-((p * q ^ k) * Real.log (p * q ^ k))) =
      ENNReal.ofReal (-(p * Real.log p + q * Real.log q) / p) := by
  have hq1 : q < 1 := by linarith
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq.le]
  have hs1 := (hasSum_geometric_of_norm_lt_one hnorm).summable.mul_left (-p * Real.log p)
  have hs2 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (-p * Real.log q)
  have hcongr : ∀ k : ℕ, -((p * q ^ k) * Real.log (p * q ^ k)) =
      (-p * Real.log p) * q ^ k + (-p * Real.log q) * ((k : ℝ) * q ^ k) := fun k ↦ by
    rw [Real.log_mul hp.ne' (pow_pos hq k).ne', Real.log_pow]; ring
  simp_rw [hcongr]
  have hnn : ∀ k : ℕ, 0 ≤ (-p * Real.log p) * q ^ k + (-p * Real.log q) * ((k : ℝ) * q ^ k) :=
    fun k ↦ by
      rw [← hcongr k]
      have hlt1 : p * q ^ k ≤ 1 := by
        have hqk1 : q ^ k ≤ 1 := pow_le_one₀ hq.le hq1.le
        nlinarith
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hp.le (pow_nonneg hq.le k))
        (Real.log_nonpos (mul_nonneg hp.le (pow_nonneg hq.le k)) hlt1))
  have hsum_eq : ∑' k : ℕ, ((-p * Real.log p) * q ^ k + (-p * Real.log q) * ((k : ℝ) * q ^ k)) =
      -(p * Real.log p + q * Real.log q) / p := by
    rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq.le hq1,
      tsum_coe_mul_geometric_of_norm_lt_one hnorm, show 1 - q = p by linarith]
    field_simp [hp.ne']; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hs1.add hs2), hsum_eq]

private lemma geom_shannon_core {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ k, 0 < ψ k) (hψ_sum : HasSum ψ 1)
    (hψ_haz : ∀ k, q * (∑' j, ψ (k + j)) ≤ ∑' j, ψ (k + 1 + j)) :
    ENNReal.ofReal (-(p * Real.log p + q * Real.log q) / p) ≤
        (∑' k : ℕ, ENNReal.ofReal (-(ψ k * Real.log (ψ k)))) ∧
      ((∑' k : ℕ, ENNReal.ofReal (-(ψ k * Real.log (ψ k))) =
          ENNReal.ofReal (-(p * Real.log p + q * Real.log q) / p)) ↔
        (∀ k : ℕ, ψ k = p * q ^ k)) := by
  have hdom := geom_stochDom_of_hazard_ge hq hψ_sum hψ_haz
  have hR_pos : ∀ k, 0 < tailSum ψ k := fun k ↦ (pow_pos hq k).trans_le (hdom k)
  let c : ℝ := -(p * Real.log p + q * Real.log q) / p
  let Φ : ℝ → ℝ := fun r ↦ c * r - r * Real.log r
  have hq1 : q < 1 := by linarith
  have hΦ1 : 0 ≤ Φ 1 := by
    have hp1 : p ≤ 1 := by linarith
    have hnum : p * Real.log p + q * Real.log q ≤ 0 := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le hp1))
      (mul_nonpos_of_nonneg_of_nonpos hq.le (Real.log_nonpos hq.le hq1.le))
    simpa [Φ, c] using div_nonneg (neg_nonneg.mpr hnum) hp.le
  have hineq := discrete_shannon_ineq hp hq hpq
  have hΦ_diff : ∀ k, Φ (tailSum ψ k) - Φ (tailSum ψ (k + 1)) =
      c * (tailSum ψ k - tailSum ψ (k + 1)) +
        (-tailSum ψ k * Real.log (tailSum ψ k) -
          -tailSum ψ (k + 1) * Real.log (tailSum ψ (k + 1))) := fun k ↦ by dsimp [Φ]; ring
  have hstep : ∀ k, Φ (tailSum ψ k) - Φ (tailSum ψ (k + 1)) ≤ -(ψ k * Real.log (ψ k)) :=
    fun k ↦ by
      have hRk := hR_pos k; have hrec := tailSum_eq_add hψ_sum k
      have ht_mem : tailSum ψ (k + 1) / tailSum ψ k ∈ Set.Icc q 1 :=
        ⟨(le_div_iff₀ hRk).mpr (hψ_haz k), (div_le_one hRk).mpr (by linarith [hψ_pos k])⟩
      have hpt := mul_nonneg hRk.le (hineq.1 _ ht_mem)
      rw [← shannon_step_identity hRk (hR_pos (k + 1)) (hψ_pos k) hrec] at hpt
      linarith [hΦ_diff k]
  have ha_nn : ∀ k, 0 ≤ -(ψ k * Real.log (ψ k)) := fun k ↦
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hψ_pos k).le
      (Real.log_nonpos (hψ_pos k).le (psi_le_one (fun j ↦ (hψ_pos j).le) hψ_sum k)))
  have hR_tend : Tendsto (fun M ↦ Φ (tailSum ψ M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M ↦ tailSum ψ M * Real.log (tailSum ψ M)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (Real.continuous_mul_log.tendsto 0).comp (tendsto_tailSum_atTop hψ_sum)
    simpa [Φ] using ((tendsto_tailSum_atTop hψ_sum).const_mul c).sub h1
  have htel := telescoping_ge_and_eq_iff ha_nn (tailSum_zero hψ_sum) hΦ1 hR_tend hstep
  refine ⟨by simpa [Φ, c] using htel.1, ⟨fun heq ↦ ?_, fun hψ ↦ ?_⟩⟩
  · have heq' : (∑' k, ENNReal.ofReal (-(ψ k * Real.log (ψ k)))) = ENNReal.ofReal (Φ 1) := by
      simpa [Φ, c] using heq
    have htel_eq := htel.2 heq'
    refine psi_eq_geom_of_ratio_eq hp hq.le hpq hψ_sum fun k ↦ ?_
    have hRk := hR_pos k; have hrec := tailSum_eq_add hψ_sum k
    have ht_mem : tailSum ψ (k + 1) / tailSum ψ k ∈ Set.Ico q 1 :=
      ⟨(le_div_iff₀ hRk).mpr (hψ_haz k), (div_lt_one hRk).mpr (by linarith [hψ_pos k])⟩
    have hk := htel_eq k
    have hmul0 : tailSum ψ k * (-(1 - tailSum ψ (k + 1) / tailSum ψ k) *
        Real.log (1 - tailSum ψ (k + 1) / tailSum ψ k) -
        (tailSum ψ (k + 1) / tailSum ψ k) * Real.log (tailSum ψ (k + 1) / tailSum ψ k) -
        c * (1 - tailSum ψ (k + 1) / tailSum ψ k)) = 0 := by
      rw [← shannon_step_identity hRk (hR_pos (k + 1)) (hψ_pos k) hrec, ← hΦ_diff k]; linarith
    exact (div_eq_iff hRk.ne').mp (hineq.2 _ ht_mem ((mul_eq_zero.mp hmul0).resolve_left hRk.ne'))
  · simp_rw [hψ]; exact tsum_geom_shannon_eq hp hq hpq

/-- Discrete geometric hazard-rate Shannon entropy lower bound:
$-(p \log p + q \log q) / p \le \sum_{k=0}^\infty -\psi(k) \log \psi(k)$. -/
theorem geom_shannon_ge_of_hazard_ge {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ k, 0 < ψ k) (hψ_sum : HasSum ψ 1)
    (hψ_haz : ∀ k, q * (∑' j, ψ (k + j)) ≤ ∑' j, ψ (k + 1 + j)) :
    ENNReal.ofReal (-(p * Real.log p + q * Real.log q) / p) ≤
      ∑' k : ℕ, ENNReal.ofReal (-(ψ k * Real.log (ψ k))) :=
  (geom_shannon_core hp hq hpq hψ_pos hψ_sum hψ_haz).1

/-- Equality characterization for discrete geometric hazard-rate Shannon entropy extremality:
$\sum_{k=0}^\infty -\psi(k) \log \psi(k) = -(p \log p + q \log q) / p$ iff $\psi(k) = p q^k$ for
all $k \in \mathbb{N}$. -/
theorem geom_shannon_eq_iff_of_hazard_ge {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ k, 0 < ψ k) (hψ_sum : HasSum ψ 1)
    (hψ_haz : ∀ k, q * (∑' j, ψ (k + j)) ≤ ∑' j, ψ (k + 1 + j)) :
    (∑' k : ℕ, ENNReal.ofReal (-(ψ k * Real.log (ψ k))) =
        ENNReal.ofReal (-(p * Real.log p + q * Real.log q) / p)) ↔ (∀ k : ℕ, ψ k = p * q ^ k) :=
  (geom_shannon_core hp hq hpq hψ_pos hψ_sum hψ_haz).2

end DiscreteHazard

end PaperLib.ProbabilityTheory
