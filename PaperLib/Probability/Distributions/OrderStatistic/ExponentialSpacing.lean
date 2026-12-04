module

public import PaperLib.NumberTheory.Harmonic.Defs
public import PaperLib.Statistics.Nonparametric.SequenceOrderStatistic
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Exponential Order-Statistic Spacings, Pareto Log-Ratios, and Gauss's Unimodal Inequality

Exact finite-sample laws, Lebesgue densities, and harmonic moments for exponential order statistics
and Pareto order-statistic log-ratios, together with Gauss's unimodal Chebyshev inequality on
`(0, ∞)` and its folded-density deviation bound.

## Main declarations

* `PaperLib.ProbabilityTheory.expOrderStatPDFReal`, `PaperLib.ProbabilityTheory.expOrderStatPDF`:
  real and `ℝ≥0∞`-valued Lebesgue density of exponential order statistics.
* `PaperLib.ProbabilityTheory.map_const_mul_map_orderStatistic_pi_expMeasure`,
  `PaperLib.ProbabilityTheory.map_orderStatistic_zero_pi_expMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_seqOrderStatistic_expMeasure_eq_map_std`,
  `PaperLib.ProbabilityTheory.map_orderStatistic_pi_expMeasure_eq_map_betaMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_seqOrderStatistic_expMeasure_eq_map_betaMeasure`,
  `PaperLib.ProbabilityTheory.map_orderStatistic_pi_expMeasure_eq_withDensity`,
  `PaperLib.ProbabilityTheory.hasLaw_seqOrderStatistic_expMeasure_withDensity`,
  `PaperLib.ProbabilityTheory.hasPDF_seqOrderStatistic_expMeasure`,
  `PaperLib.ProbabilityTheory.pdf_seqOrderStatistic_expMeasure_ae_eq`,
  `PaperLib.ProbabilityTheory.hasLaw_sub_seqOrderStatistic_expMeasure`,
  `PaperLib.ProbabilityTheory.indepFun_seqOrderStatistic_sub_expMeasure`: rate scaling,
  Beta-logarithm law, exact Lebesgue PDF, and memoryless exponential spacing laws.
* `PaperLib.ProbabilityTheory.memLp_id_map_orderStatistic_pi_expMeasure`,
  `PaperLib.ProbabilityTheory.integral_id_map_orderStatistic_pi_expMeasure`,
  `PaperLib.ProbabilityTheory.integral_id_map_orderStatistic_pi_expMeasure_eq_genHarmonic`,
  `PaperLib.ProbabilityTheory.variance_id_map_orderStatistic_pi_expMeasure`,
  `PaperLib.ProbabilityTheory.memLp_seqOrderStatistic_expMeasure`,
  `PaperLib.ProbabilityTheory.integral_seqOrderStatistic_expMeasure`,
  `PaperLib.ProbabilityTheory.integral_seqOrderStatistic_expMeasure_eq_genHarmonic`,
  `PaperLib.ProbabilityTheory.variance_seqOrderStatistic_expMeasure`: harmonic moments of
  exponential order statistics.
* `PaperLib.ProbabilityTheory.ae_lt_seqOrderStatistic_paretoMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_log_div_seqOrderStatistic_paretoMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_log_div_seqOrderStatistic_paretoMeasure_eq_map_std`,
  `PaperLib.ProbabilityTheory.hasLaw_log_div_seqOrderStatistic_paretoMeasure_eq_map_betaMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_log_div_seqOrderStatistic_paretoMeasure_withDensity`,
  `PaperLib.ProbabilityTheory.hasPDF_log_div_seqOrderStatistic_paretoMeasure`,
  `PaperLib.ProbabilityTheory.pdf_log_div_seqOrderStatistic_paretoMeasure_ae_eq`,
  `PaperLib.ProbabilityTheory.memLp_log_div_seqOrderStatistic_paretoMeasure`,
  `PaperLib.ProbabilityTheory.integral_log_div_seqOrderStatistic_paretoMeasure`,
  `PaperLib.ProbabilityTheory.integral_log_div_seqOrderStatistic_paretoMeasure_eq_genHarmonic`,
  `PaperLib.ProbabilityTheory.variance_log_div_seqOrderStatistic_paretoMeasure`: scale-free
  exponential order-statistic law, Beta representation, PDF, mean, and variance of Pareto
  log-ratios.
* `PaperLib.ProbabilityTheory.setIntegral_Ioi_le_four_ninths_of_antitoneOn`,
  `PaperLib.ProbabilityTheory.setIntegral_Ioi_indicator_three_halves_eq_four_ninths`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sub_ge_eq_gt_of_hasLaw_withDensity`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sub_gt_le_four_ninths_of_antitoneOn_folded`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sub_gt_le_variance_div_sq_of_antitoneOn_folded`,
  `PaperLib.ProbabilityTheory.exists_iid_paretoMeasure_one_two_log_ratio_gauss_bound`: Gauss's
  unimodal inequality on `(0, ∞)`, `(4 / 9)` sharpness on `Set.Ioo 0 (3 * t / 2)`, folded-density
  tail bounds, and `paretoMeasure 1 2` witness.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Exponential Order-Statistic Laws, Spacings, and Exact PDF -/

section ExpOrderStatPDF

/-- Real-valued Lebesgue density of the `r`-th order statistic (`1 ≤ r ≤ m`) of `m` independent
rate-`lam` exponential random variables, supported on `(0, ∞)`. -/
noncomputable def expOrderStatPDFReal (lam : ℝ) (m r : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    lam * (m.factorial : ℝ) / (((r - 1).factorial : ℝ) * ((m - r).factorial : ℝ)) *
      (1 - Real.exp (-lam * x)) ^ (r - 1) * Real.exp (-lam * ((m - r + 1 : ℕ) : ℝ) * x)
  else 0

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.expOrderStatPDFReal`. -/
theorem expOrderStatPDFReal_def (lam : ℝ) (m r : ℕ) :
    expOrderStatPDFReal lam m r = fun x ↦ if 0 < x then
      lam * (m.factorial : ℝ) / (((r - 1).factorial : ℝ) * ((m - r).factorial : ℝ)) *
        (1 - Real.exp (-lam * x)) ^ (r - 1) * Real.exp (-lam * ((m - r + 1 : ℕ) : ℝ) * x)
    else 0 := (rfl)

/-- Pointwise unfolding of `PaperLib.ProbabilityTheory.expOrderStatPDFReal`. -/
@[grind =]
theorem expOrderStatPDFReal_apply (lam : ℝ) (m r : ℕ) (x : ℝ) :
    expOrderStatPDFReal lam m r x = if 0 < x then
      lam * (m.factorial : ℝ) / (((r - 1).factorial : ℝ) * ((m - r).factorial : ℝ)) *
        (1 - Real.exp (-lam * x)) ^ (r - 1) * Real.exp (-lam * ((m - r + 1 : ℕ) : ℝ) * x)
    else 0 := (rfl)

/-- Value of `expOrderStatPDFReal lam m r x` on `0 < x`. -/
theorem expOrderStatPDFReal_of_pos (lam : ℝ) (m r : ℕ) {x : ℝ} (hx : 0 < x) :
    expOrderStatPDFReal lam m r x =
      lam * (m.factorial : ℝ) / (((r - 1).factorial : ℝ) * ((m - r).factorial : ℝ)) *
        (1 - Real.exp (-lam * x)) ^ (r - 1) * Real.exp (-lam * ((m - r + 1 : ℕ) : ℝ) * x) := by
  rw [expOrderStatPDFReal_apply, ite_eq_left hx]

/-- `expOrderStatPDFReal lam m r x` vanishes for `x ≤ 0`. -/
theorem expOrderStatPDFReal_of_nonpos (lam : ℝ) (m r : ℕ) {x : ℝ} (hx : x ≤ 0) :
    expOrderStatPDFReal lam m r x = 0 := by
  rw [expOrderStatPDFReal_apply, ite_eq_right (not_lt.mpr hx)]

/-- For `0 ≤ lam`, `expOrderStatPDFReal lam m r` is everywhere nonnegative. -/
theorem expOrderStatPDFReal_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (m r : ℕ) (x : ℝ) :
    0 ≤ expOrderStatPDFReal lam m r x := by
  rw [expOrderStatPDFReal_apply]; split_ifs with hx
  · have : 0 ≤ 1 - Real.exp (-lam * x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    positivity
  · exact le_rfl

/-- `expOrderStatPDFReal lam m r` is Borel measurable. -/
@[fun_prop]
theorem measurable_expOrderStatPDFReal (lam : ℝ) (m r : ℕ) :
    Measurable (expOrderStatPDFReal lam m r) := by
  rw [expOrderStatPDFReal_def]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- `ℝ≥0∞`-valued Lebesgue density of the `r`-th order statistic (`1 ≤ r ≤ m`) of `m` independent
rate-`lam` exponential random variables. -/
noncomputable def expOrderStatPDF (lam : ℝ) (m r : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (expOrderStatPDFReal lam m r x)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.expOrderStatPDF`. -/
theorem expOrderStatPDF_def (lam : ℝ) (m r : ℕ) :
    expOrderStatPDF lam m r = fun x ↦ ENNReal.ofReal (expOrderStatPDFReal lam m r x) := (rfl)

/-- Pointwise unfolding of `PaperLib.ProbabilityTheory.expOrderStatPDF`. -/
@[grind =]
theorem expOrderStatPDF_apply (lam : ℝ) (m r : ℕ) (x : ℝ) :
    expOrderStatPDF lam m r x = ENNReal.ofReal (expOrderStatPDFReal lam m r x) := (rfl)

/-- Value of `expOrderStatPDF lam m r x` on `0 < x`. -/
theorem expOrderStatPDF_of_pos (lam : ℝ) (m r : ℕ) {x : ℝ} (hx : 0 < x) :
    expOrderStatPDF lam m r x = ENNReal.ofReal
      (lam * (m.factorial : ℝ) / (((r - 1).factorial : ℝ) * ((m - r).factorial : ℝ)) *
        (1 - Real.exp (-lam * x)) ^ (r - 1) * Real.exp (-lam * ((m - r + 1 : ℕ) : ℝ) * x)) := by
  rw [expOrderStatPDF_apply, expOrderStatPDFReal_of_pos lam m r hx]

/-- `expOrderStatPDF lam m r x` vanishes for `x ≤ 0`. -/
theorem expOrderStatPDF_of_nonpos (lam : ℝ) (m r : ℕ) {x : ℝ} (hx : x ≤ 0) :
    expOrderStatPDF lam m r x = 0 := by
  rw [expOrderStatPDF_apply, expOrderStatPDFReal_of_nonpos lam m r hx, ENNReal.ofReal_zero]

/-- `expOrderStatPDF lam m r` is Borel measurable. -/
@[fun_prop]
theorem measurable_expOrderStatPDF (lam : ℝ) (m r : ℕ) :
    Measurable (expOrderStatPDF lam m r) := by
  rw [expOrderStatPDF_def]; exact (measurable_expOrderStatPDFReal lam m r).ennreal_ofReal

end ExpOrderStatPDF

section ExpOrderStatLaws

/-- For an independent sequence `X : ℕ → Ω → ℝ` with common law `μ` and
`1 ≤ r ≤ m`, `seqOrderStatistic (X · ω) m r` has law
`(Measure.pi fun _ : Fin m ↦ μ).map (TauCeti.orderStatistic ⟨r - 1, _⟩)`. -/
theorem hasLaw_seqOrderStatistic_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) μ P) {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    HasLaw (fun ω ↦ seqOrderStatistic (fun k ↦ X k ω) m r)
      ((Measure.pi fun _ : Fin m ↦ μ).map (TauCeti.orderStatistic ⟨r - 1, by omega⟩)) P :=
  ((hasLaw_map (TauCeti.measurable_orderStatistic ⟨r - 1, by omega⟩).aemeasurable).fun_comp
    ((hindep.precomp Fin.val_injective).hasLaw_pi fun i : Fin m ↦ hlaw i)).congr
      (ae_of_all _ fun ω ↦ seqOrderStatistic_of_mem (fun k ↦ X k ω) ⟨by omega, hrm⟩)

/-- Scaling an exponential order-statistic law of rate `lam > 0` by `c > 0` divides the rate by
`c`. -/
theorem map_const_mul_map_orderStatistic_pi_expMeasure {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {m : ℕ} (k : Fin m) :
    ((Measure.pi fun _ : Fin m ↦ expMeasure lam).map (TauCeti.orderStatistic k)).map
        (fun x ↦ c * x) =
      (Measure.pi fun _ : Fin m ↦ expMeasure (lam / c)).map (TauCeti.orderStatistic k) := by
  let _ := isProbabilityMeasure_expMeasure hlam
  let _ := isProbabilityMeasure_expMeasure (div_pos hlam hc)
  rw [Measure.map_map (by fun_prop) (TauCeti.measurable_orderStatistic k),
    show (fun x ↦ c * x) ∘ TauCeti.orderStatistic k =
      TauCeti.orderStatistic k ∘ (fun (z : Fin m → ℝ) i ↦ c * z i) from
      funext fun z ↦ (TauCeti.orderStatistic_comp_of_monotone (fun x ↦ c * x)
        (monotone_id.const_mul hc.le) k z).symm,
    ← Measure.map_map (TauCeti.measurable_orderStatistic k) (by fun_prop),
    Measure.pi_map_pi fun _ ↦ (by fun_prop)]
  simp_rw [TauCeti.Probability.expMeasure_map_const_mul hc]

/-- The minimum (`0`-th order statistic) of `m` (`0 < m`) independent rate-`lam` (`0 < lam`)
exponential variables has law `expMeasure (m * lam)`. -/
theorem map_orderStatistic_zero_pi_expMeasure {lam : ℝ} (hlam : 0 < lam) {m : ℕ} (hm : 0 < m) :
    (Measure.pi fun _ : Fin m ↦ expMeasure lam).map (TauCeti.orderStatistic ⟨0, hm⟩) =
      expMeasure ((m : ℝ) * lam) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let _ := isProbabilityMeasure_expMeasure hlam
  have hcoord : ∀ i : Fin m, HasLaw (fun z : Fin m → ℝ ↦ z i) (expMeasure lam)
      (Measure.pi fun _ : Fin m ↦ expMeasure lam) :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin m ↦ expMeasure lam) i).hasLaw
  have hmin := TauCeti.Probability.hasLaw_min_iid_expMeasure hlam
    ((iIndepFun_iff_hasLaw_pi_pi hcoord).mpr HasLaw.id) hcoord
  rw [Fintype.card_fin] at hmin
  rw [← hmin.map_eq, show TauCeti.orderStatistic (⟨0, hm⟩ : Fin m) =
    fun z : Fin m → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty z from
    funext fun z ↦ TauCeti.orderStatistic_zero (n := m) z]

private lemma ae_mem_Ioo_uniformMeasure : ∀ᵐ u ∂uniformMeasure (0 : ℝ) 1, u ∈ Ioo (0 : ℝ) 1 := by
  rw [show uniformMeasure (0 : ℝ) 1 = volume.restrict (Ioo (0 : ℝ) 1) by
    rw [uniformMeasure_eq_smul]; norm_num; exact MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm]
  exact ae_restrict_mem measurableSet_Ioo

private lemma uniformMeasure_map_neg_inv_mul_log_one_sub {lam : ℝ} (hlam : 0 < lam) :
    (uniformMeasure 0 1).map (fun u ↦ -(lam⁻¹ * Real.log (1 - u))) = expMeasure lam := by
  let _ := isProbabilityMeasure_uniformMeasure (a := 0) (b := 1) zero_lt_one
  let _ : NullSingletonClass (uniformMeasure 0 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]; infer_instance
  have hae : (fun u : ℝ ↦ -Real.log (1 - u)) =ᵐ[uniformMeasure 0 1]
      fun u ↦ -Real.log (1 - cdf (uniformMeasure 0 1) u) := by
    filter_upwards [ae_mem_Ioo_uniformMeasure] with u hu
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_right (not_le.mpr hu.1),
      ite_eq_right (not_le.mpr hu.2)]; ring_nf
  rw [show (fun u : ℝ ↦ -(lam⁻¹ * Real.log (1 - u))) =
      (fun x ↦ lam⁻¹ * x) ∘ (fun u ↦ -Real.log (1 - u)) from funext fun _ ↦ by simp [mul_neg],
    ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_congr hae,
    map_neg_log_one_sub_cdf_eq_expMeasure (Measure.continuous_cdf_of_noAtoms _),
    TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hlam), div_inv_eq_mul, one_mul]

/-- **Beta-logarithm representation of exponential order statistics**: for `0 < lam` and
`1 ≤ r ≤ m`, the `r`-th order statistic of `m` i.i.d. `expMeasure lam` draws equals the pushforward
of `betaMeasure (m - r + 1) r` along `ρ ↦ -(lam⁻¹ * Real.log ρ)`. -/
theorem map_orderStatistic_pi_expMeasure_eq_map_betaMeasure {lam : ℝ} (hlam : 0 < lam)
    {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    (Measure.pi fun _ : Fin m ↦ expMeasure lam).map (TauCeti.orderStatistic ⟨r - 1, by omega⟩) =
      (betaMeasure ((m - r + 1 : ℕ) : ℝ) (r : ℝ)).map (fun ρ ↦ -(lam⁻¹ * Real.log ρ)) := by
  let _ := isProbabilityMeasure_uniformMeasure (a := 0) (b := 1) zero_lt_one
  let _ := isProbabilityMeasure_expMeasure hlam
  let k : Fin m := ⟨r - 1, by omega⟩
  let φ : ℝ → ℝ := fun u ↦ -(lam⁻¹ * Real.log (1 - u))
  have hφ_meas : Measurable φ := by fun_prop
  have hmem : ∀ᵐ u ∂Measure.pi (fun _ : Fin m ↦ uniformMeasure 0 1), ∀ i, u i ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦ Measure.tendsto_eval_ae_ae.eventually ae_mem_Ioo_uniformMeasure
  have hmono : MonotoneOn φ (Ioo (0 : ℝ) 1) := fun u _ v hv huv ↦ by
    dsimp [φ]; rw [neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (sub_pos.mpr hv.2) (sub_le_sub_left huv 1))
      (inv_nonneg.mpr hlam.le)
  have hk1 : ((k : ℝ) + 1) = (r : ℝ) := by
    change ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ); exact_mod_cast Nat.sub_add_cancel hr1
  have hkm : ((m : ℝ) - k) = ((m - r + 1 : ℕ) : ℝ) := by
    change (m : ℝ) - ((r - 1 : ℕ) : ℝ) = ((m - r + 1 : ℕ) : ℝ)
    linarith [show (((m - r + 1 : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ)) = (m : ℝ) by
      exact_mod_cast (show (m - r + 1) + (r - 1) = m by omega)]
  calc
    (Measure.pi fun _ : Fin m ↦ expMeasure lam).map (TauCeti.orderStatistic k) =
        ((Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1).map (fun u i ↦ φ (u i))).map
          (TauCeti.orderStatistic k) := by
      rw [Measure.pi_map_pi fun _ ↦ hφ_meas.aemeasurable]
      simp_rw [show φ = fun u ↦ -(lam⁻¹ * Real.log (1 - u)) from rfl,
        uniformMeasure_map_neg_inv_mul_log_one_sub hlam]
    _ = (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1).map
          (fun u ↦ TauCeti.orderStatistic k (fun i ↦ φ (u i))) :=
      Measure.map_map (TauCeti.measurable_orderStatistic k) (by fun_prop)
    _ = (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1).map
          (fun u ↦ φ (TauCeti.orderStatistic k u)) := by
      refine Measure.map_congr ?_; filter_upwards [hmem] with u hu
      exact TauCeti.orderStatistic_comp_of_monotoneOn φ hmono hu k
    _ = ((Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1).map (TauCeti.orderStatistic k)).map φ :=
      (Measure.map_map hφ_meas (TauCeti.measurable_orderStatistic k)).symm
    _ = (betaMeasure (r : ℝ) ((m - r + 1 : ℕ) : ℝ)).map φ := by
      rw [TauCeti.Probability.map_orderStatistic_pi_uniformMeasure, hk1, hkm]
    _ = (betaMeasure ((m - r + 1 : ℕ) : ℝ) (r : ℝ)).map (fun ρ ↦ -(lam⁻¹ * Real.log ρ)) := by
      rw [show φ = (fun ρ ↦ -(lam⁻¹ * Real.log ρ)) ∘ (fun u ↦ 1 - u) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), TauCeti.Probability.betaMeasure_map_one_sub]

private lemma beta_nat_order_stat {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    1 / ProbabilityTheory.beta ((m - r + 1 : ℕ) : ℝ) (r : ℝ) =
      (m.factorial : ℝ) / (((r - 1).factorial : ℝ) * ((m - r).factorial : ℝ)) := by
  have ha : (((m - r + 1 : ℕ) : ℝ)) = ((m - r : ℕ) : ℝ) + 1 := by push_cast; ring
  have hb : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hr1).symm
  have hab : (((m - r + 1 : ℕ) : ℝ)) + (r : ℝ) = (m : ℝ) + 1 := by
    exact_mod_cast (show (m - r + 1) + r = m + 1 by omega)
  rw [ProbabilityTheory.beta, hab, ha, hb, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, one_div_div, mul_comm]

/-- **Exact Lebesgue density of exponential order statistics**: for `0 < lam` and `1 ≤ r ≤ m`, the
law of the `r`-th order statistic of `m` i.i.d. `expMeasure lam` variables is
`volume.withDensity (expOrderStatPDF lam m r)`. -/
theorem map_orderStatistic_pi_expMeasure_eq_withDensity {lam : ℝ} (hlam : 0 < lam)
    {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    (Measure.pi fun _ : Fin m ↦ expMeasure lam).map (TauCeti.orderStatistic ⟨r - 1, by omega⟩) =
      volume.withDensity (expOrderStatPDF lam m r) := by
  rw [map_orderStatistic_pi_expMeasure_eq_map_betaMeasure hlam hr1 hrm]
  let a : ℝ := ((m - r + 1 : ℕ) : ℝ)
  let b : ℝ := (r : ℝ)
  let g : ℝ → ℝ := fun ρ ↦ -(lam⁻¹ * Real.log ρ)
  let h : ℝ → ℝ := fun x ↦ Real.exp (-lam * x)
  let h' : ℝ → ℝ := fun x ↦ -lam * Real.exp (-lam * x)
  have hg_meas : Measurable g := by fun_prop
  have hh_inj : Function.Injective h := fun x y hxy ↦
    mul_left_cancel₀ (neg_ne_zero.mpr hlam.ne') (Real.exp_injective hxy)
  have hh_deriv (x : ℝ) : HasDerivAt h (h' x) x := by
    simpa [h, h', mul_comm] using ((hasDerivAt_id x).const_mul (-lam)).exp
  have himg (s : Set ℝ) : h '' (s ∩ Ioi 0) = g ⁻¹' s ∩ Ioo 0 1 := by
    ext ρ; constructor
    · rintro ⟨x, ⟨hxs, hx0⟩, rfl⟩
      have hx_pos : 0 < x := Set.mem_Ioi.mp hx0
      have hgh : g (h x) = x := by dsimp [g, h]; rw [Real.log_exp]; field_simp [hlam.ne']
      exact ⟨by simpa [hgh] using hxs, Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
    · rintro ⟨hρs, hρ0, hρ1⟩
      refine ⟨g ρ, ⟨hρs, ?_⟩, ?_⟩
      · rw [Set.mem_Ioi]; dsimp [g]
        linarith [mul_neg_of_pos_of_neg (inv_pos.mpr hlam) (Real.log_neg hρ0 hρ1)]
      · dsimp [g, h]
        rw [show -lam * -(lam⁻¹ * Real.log ρ) = Real.log ρ by field_simp [hlam.ne'],
          Real.exp_log hρ0]
  have hjac {x : ℝ} (hx : 0 < x) :
      ENNReal.ofReal |h' x| * betaPDF a b (h x) = expOrderStatPDF lam m r x := by
    have hh0 : 0 < h x := Real.exp_pos _
    have hh1 : h x < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have habs : |h' x| = lam * Real.exp (-lam * x) := by
      dsimp [h']; rw [abs_mul, abs_neg, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
    have ha1 : a - 1 = ((m - r : ℕ) : ℝ) := by dsimp [a]; push_cast; ring
    have hb1 : b - 1 = ((r - 1 : ℕ) : ℝ) := by
      dsimp [b]
      linarith [show (((r - 1 : ℕ) : ℝ) + 1) = (r : ℝ) by exact_mod_cast Nat.sub_add_cancel hr1]
    have hrpow_a : (h x) ^ (a - 1) = Real.exp (-lam * x * ((m - r : ℕ) : ℝ)) := by
      rw [ha1, Real.rpow_def_of_pos hh0]; dsimp [h]; rw [Real.log_exp]
    have hrpow_b : (1 - h x) ^ (b - 1) = (1 - Real.exp (-lam * x)) ^ (r - 1) := by
      rw [hb1, Real.rpow_natCast]
    have hexp_sum : Real.exp (-lam * x) * Real.exp (-lam * x * ((m - r : ℕ) : ℝ)) =
        Real.exp (-lam * ((m - r + 1 : ℕ) : ℝ) * x) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [betaPDF_of_pos_lt_one hh0 hh1, ← ENNReal.ofReal_mul (abs_nonneg _),
      expOrderStatPDF_of_pos lam m r hx]; congr 1
    rw [habs, beta_nat_order_stat hr1 hrm, hrpow_a, hrpow_b, ← hexp_sum]; ring
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo]; ext s hs
  rw [Measure.map_apply hg_meas hs, withDensity_apply _ (hg_meas hs), withDensity_apply _ hs,
    Measure.restrict_restrict (hg_meas hs), ← himg s,
    lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ioi)
      (fun x _ ↦ (hh_deriv x).hasDerivWithinAt) hh_inj.injOn]
  conv_rhs => rw [← Set.inter_union_sdiff s (Ioi (0 : ℝ))]
  rw [lintegral_union (hs.diff measurableSet_Ioi)
      (disjoint_sdiff_self_right.mono_left inter_subset_right),
    setLIntegral_eq_zero (hs.diff measurableSet_Ioi)
      (fun x hx ↦ expOrderStatPDF_of_nonpos lam m r (not_lt.mp hx.2)), add_zero]
  exact setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun x hx ↦ hjac hx.2

private lemma measureReal_seqOrderStatistic_and_sub_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ} (hlam : 0 < lam) {E : ℕ → Ω → ℝ} (hindep : iIndepFun E P)
    (hlaw : ∀ k, HasLaw (E k) (expMeasure lam) P) (hmeas : ∀ k, Measurable (E k))
    {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real {ω | seqOrderStatistic (fun k ↦ E k ω) n i ∈ A ∧
        seqOrderStatistic (fun k ↦ E k ω) n j - seqOrderStatistic (fun k ↦ E k ω) n i ∈ B} =
      (P.map (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) n i)).real A *
        ((Measure.pi fun _ : Fin (n - i) ↦ expMeasure lam).map
          (TauCeti.orderStatistic ⟨j - i - 1, by omega⟩)).real B := by
  let _ := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  let _ : NullSingletonClass (P.map (E 0)) := by rw [(hlaw 0).map_eq]; infer_instance
  have hident : ∀ k, IdentDistrib (E k) (E 0) P P := fun k ↦
    ⟨(hmeas k).aemeasurable, (hmeas 0).aemeasurable, by rw [(hlaw k).map_eq, (hlaw 0).map_eq]⟩
  have hkn : n - i < n := by omega
  let idx : Fin (n - i) := ⟨j - i - 1, by omega⟩
  have hthr_eq (ω : Ω) : thresholdOrderStat E n (n - i) ω =
      seqOrderStatistic (fun k ↦ E k ω) n i := by rw [thresholdOrderStat_apply]; congr 1; omega
  have hupp_eq (ω : Ω) : upperOrderStats E n (n - i) ω idx =
      seqOrderStatistic (fun k ↦ E k ω) n j := by
    rw [upperOrderStats_apply]; congr 1; change n - (n - i) + 1 + (j - i - 1) = j; omega
  have hae_pos : ∀ᵐ ω ∂P, 0 < thresholdOrderStat E n (n - i) ω := by
    filter_upwards [ae_all_iff.mpr fun r : Fin n ↦
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw r)] with ω hω
    rw [thresholdOrderStat_eq_orderStatistic E hkn ω, TauCeti.orderStatistic_def]; exact hω _
  let Apos : Set ℝ := A ∩ Set.Ioi 0
  have hApos : MeasurableSet Apos := hA.inter measurableSet_Ioi
  have hApos_lt : Apos ⊆ {q | cdf (P.map (E 0)) q < 1} := fun q _ ↦ by
    rw [Set.mem_ofPred_eq, (hlaw 0).map_eq]; exact TauCeti.Probability.cdf_expMeasure_lt_one hlam q
  let T : Set (ℝ × (Fin (n - i) → ℝ)) := {p | p.2 idx - p.1 ∈ B}
  have hT : MeasurableSet T :=
    hB.preimage (((measurable_pi_apply idx).comp measurable_snd).sub measurable_fst)
  have hset_ae :
      {ω | seqOrderStatistic (fun k ↦ E k ω) n i ∈ A ∧
          seqOrderStatistic (fun k ↦ E k ω) n j - seqOrderStatistic (fun k ↦ E k ω) n i ∈ B} =ᵐ[P]
        {ω | thresholdOrderStat E n (n - i) ω ∈ Apos ∧
          (thresholdOrderStat E n (n - i) ω, upperOrderStats E n (n - i) ω) ∈ T} := by
    filter_upwards [hae_pos] with ω hω; rw [hthr_eq ω] at hω
    simp only [Set.mem_ofPred_eq, Apos, Set.mem_inter_iff, Set.mem_Ioi, T, hthr_eq, hupp_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hω⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hA_map : (P.map (thresholdOrderStat E n (n - i))).real Apos =
      (P.map (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) n i)).real A := by
    have hmeas_thr := measurable_thresholdOrderStat hmeas n (n - i)
    rw [map_measureReal_apply hmeas_thr hApos,
      show (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) n i) = thresholdOrderStat E n (n - i) from
        funext fun ω ↦ (hthr_eq ω).symm, map_measureReal_apply hmeas_thr hA]
    refine measureReal_congr ?_; filter_upwards [hae_pos] with ω hω
    simp only [Set.mem_preimage, Apos, Set.mem_inter_iff, Set.mem_Ioi]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
  have hslice (q : ℝ) (hq : q ∈ Apos) :
      ((Measure.pi fun _ : Fin (n - i) ↦ cond (P.map (E 0)) (Set.Ioi q)).map
          (sortTuple (n - i))).real {v | (q, v) ∈ T} =
        ((Measure.pi fun _ : Fin (n - i) ↦ expMeasure lam).map
          (TauCeti.orderStatistic idx)).real B := by
    rw [(hlaw 0).map_eq]
    let μq := cond (expMeasure lam) (Set.Ioi q)
    let _ := isProbabilityMeasure_cond_Ioi (TauCeti.Probability.cdf_expMeasure_lt_one hlam q)
    have hshift_pi :
        (Measure.pi fun _ : Fin (n - i) ↦ μq).map (fun (z : Fin (n - i) → ℝ) r ↦ z r - q) =
          Measure.pi fun _ : Fin (n - i) ↦ expMeasure lam := by
      rw [Measure.pi_map_pi (f := fun _ x ↦ x - q) fun _ ↦ (by fun_prop)]
      dsimp [μq]; simp_rw [TauCeti.Probability.map_sub_cond_expMeasure hlam hq.2.le]
    have hTq : MeasurableSet {v : Fin (n - i) → ℝ | (q, v) ∈ T} :=
      hT.preimage measurable_prodMk_left
    rw [map_measureReal_apply (measurable_sortTuple (n - i)) hTq,
      map_measureReal_apply (TauCeti.measurable_orderStatistic idx) hB, ← hshift_pi,
      map_measureReal_apply (by fun_prop) ((TauCeti.measurable_orderStatistic idx) hB)]
    congr 1; ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, sortTuple_apply]
    rw [show (fun r ↦ z r - q) = (fun x ↦ x - q) ∘ z from rfl,
      TauCeti.orderStatistic_comp_of_monotone (fun x ↦ x - q)
        (fun _ _ hab ↦ sub_le_sub_right hab q) idx z]
  rw [measureReal_congr hset_ae,
    measureReal_threshold_and_upperOrderStats_mem_eq_integral hindep hident hmeas hkn hApos
      hApos_lt hT,
    setIntegral_congr_fun hApos hslice, setIntegral_const, smul_eq_mul, hA_map]

private lemma expSpacing_hasLaw_and_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℝ} (hlam : 0 < lam) {E : ℕ → Ω → ℝ} (hindep : iIndepFun E P)
    (hlaw : ∀ k, HasLaw (E k) (expMeasure lam) P) {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjn : j ≤ n) :
    HasLaw (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) n j - seqOrderStatistic (fun k ↦ E k ω) n i)
        ((Measure.pi fun _ : Fin (n - i) ↦ expMeasure lam).map
          (TauCeti.orderStatistic ⟨j - i - 1, by omega⟩)) P ∧
      IndepFun (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) n i)
        (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) n j -
          seqOrderStatistic (fun k ↦ E k ω) n i) P := by
  let _ := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  let E' : ℕ → Ω → ℝ := fun k ↦ (hlaw k).aemeasurable.mk (E k)
  have hmeas' : ∀ k, Measurable (E' k) := fun k ↦ (hlaw k).aemeasurable.measurable_mk
  have hae' : ∀ k, E k =ᵐ[P] E' k := fun k ↦ (hlaw k).aemeasurable.ae_eq_mk
  have hindep' : iIndepFun E' P := hindep.congr hae'
  have hlaw' : ∀ k, HasLaw (E' k) (expMeasure lam) P := fun k ↦ (hlaw k).congr (hae' k).symm
  let U' : Ω → ℝ := fun ω ↦ seqOrderStatistic (fun k ↦ E' k ω) n i
  let V' : Ω → ℝ :=
    fun ω ↦ seqOrderStatistic (fun k ↦ E' k ω) n j - seqOrderStatistic (fun k ↦ E' k ω) n i
  have hU'_meas : Measurable U' :=
    (measurable_seqOrderStatistic n i).comp (measurable_pi_iff.mpr hmeas')
  have hV'_meas : Measurable V' :=
    ((measurable_seqOrderStatistic n j).comp (measurable_pi_iff.mpr hmeas')).sub hU'_meas
  let ν := (Measure.pi fun _ : Fin (n - i) ↦ expMeasure lam).map
    (TauCeti.orderStatistic ⟨j - i - 1, by omega⟩)
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (TauCeti.measurable_orderStatistic _).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (P.map U') :=
    (Measure.isProbabilityMeasure_map_iff hU'_meas.aemeasurable).mpr inferInstance
  have hV'_law : HasLaw V' ν P := by
    refine ⟨hV'_meas.aemeasurable, ?_⟩; ext B hB
    have hjoint := measureReal_seqOrderStatistic_and_sub_expMeasure hlam hindep' hlaw' hmeas'
      hi hij hjn MeasurableSet.univ hB
    have hprob1 : (P.map (fun ω ↦ seqOrderStatistic (fun k ↦ E' k ω) n i)).real Set.univ = 1 :=
      probReal_univ
    rw [hprob1, one_mul] at hjoint
    have hreal : (P.map V').real B = ν.real B := by
      rw [map_measureReal_apply hV'_meas hB,
        show V' ⁻¹' B = {ω | seqOrderStatistic (fun k ↦ E' k ω) n i ∈ Set.univ ∧
          seqOrderStatistic (fun k ↦ E' k ω) n j -
            seqOrderStatistic (fun k ↦ E' k ω) n i ∈ B} by ext ω; simp [V']]
      exact hjoint
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  have hindUV' : IndepFun U' V' P := by
    rw [indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hU'_meas.aemeasurable) hV'_law]
    refine ⟨(hU'_meas.prodMk hV'_meas).aemeasurable, ?_⟩
    symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
    have hreal : (P.map (fun ω ↦ (U' ω, V' ω))).real (A ×ˢ B) =
        ((P.map U').prod ν).real (A ×ˢ B) := by
      rw [map_measureReal_apply (hU'_meas.prodMk hV'_meas) (hA.prod hB), measureReal_prod_prod A B]
      exact measureReal_seqOrderStatistic_and_sub_expMeasure hlam hindep' hlaw' hmeas'
        hi hij hjn hA hB
    rw [(ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal,
      Measure.prod_prod]
  have haeU : (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) n i) =ᵐ[P] U' := by
    filter_upwards [ae_all_iff.mpr hae'] with ω hω; simp only [U', funext hω]
  have haeV : (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) n j -
      seqOrderStatistic (fun k ↦ E k ω) n i) =ᵐ[P] V' := by
    filter_upwards [ae_all_iff.mpr hae'] with ω hω; simp only [V', funext hω]
  exact ⟨hV'_law.congr haeV, hindUV'.congr haeU.symm haeV.symm⟩

/-- **Exponential order-statistic spacing law**: for an i.i.d. `expMeasure lam` (`0 < lam`) sequence
`E` and `1 ≤ i < j ≤ n`, `E_{(j, n)} - E_{(i, n)}` has the law of the `(j - i)`-th order statistic
of `n - i` i.i.d. `expMeasure lam` variables. -/
theorem hasLaw_sub_seqOrderStatistic_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℝ} (hlam : 0 < lam) {E : ℕ → Ω → ℝ} (hindep : iIndepFun E P)
    (hlaw : ∀ k, HasLaw (E k) (expMeasure lam) P) {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjn : j ≤ n) :
    HasLaw (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) n j - seqOrderStatistic (fun k ↦ E k ω) n i)
      ((Measure.pi fun _ : Fin (n - i) ↦ expMeasure lam).map
        (TauCeti.orderStatistic ⟨j - i - 1, by omega⟩)) P :=
  (expSpacing_hasLaw_and_indepFun hlam hindep hlaw hi hij hjn).1

/-- **Memoryless spacing independence**: for an i.i.d. `expMeasure lam` (`0 < lam`) sequence `E`
and `1 ≤ i < j ≤ n`, `E_{(i, n)}` and `E_{(j, n)} - E_{(i, n)}` are independent. -/
theorem indepFun_seqOrderStatistic_sub_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℝ} (hlam : 0 < lam) {E : ℕ → Ω → ℝ} (hindep : iIndepFun E P)
    (hlaw : ∀ k, HasLaw (E k) (expMeasure lam) P) {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjn : j ≤ n) :
    IndepFun (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) n i)
      (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) n j - seqOrderStatistic (fun k ↦ E k ω) n i) P :=
  (expSpacing_hasLaw_and_indepFun hlam hindep hlaw hi hij hjn).2

end ExpOrderStatLaws

/-! ### 2. Moments of Exponential Order Statistics and Pareto Order-Statistic Log-Ratios -/

section ExpOrderStatMoments

private lemma expOrderStat_moments_aux {lam : ℝ} (hlam : 0 < lam) :
    ∀ (d m : ℕ) (hdm : d + 1 ≤ m),
      MemLp id 2 ((Measure.pi fun _ : Fin m ↦ expMeasure lam).map
          (TauCeti.orderStatistic ⟨d, by omega⟩)) ∧
        (∫ x, x ∂((Measure.pi fun _ : Fin m ↦ expMeasure lam).map
          (TauCeti.orderStatistic ⟨d, by omega⟩)) =
          lam⁻¹ * ((harmonic m : ℝ) - (harmonic (m - (d + 1)) : ℝ))) ∧
        (Var[id; (Measure.pi fun _ : Fin m ↦ expMeasure lam).map
          (TauCeti.orderStatistic ⟨d, by omega⟩)] =
          (lam ^ 2)⁻¹ * (Harmonic.genHarmonic m 2 - Harmonic.genHarmonic (m - (d + 1)) 2))
  | 0, m, hm => by
    have hrate : 0 < (m : ℝ) * lam := mul_pos (by exact_mod_cast hm) hlam
    have hhm : (harmonic m : ℝ) - (harmonic (m - 1) : ℝ) = (m : ℝ)⁻¹ := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, harmonic_succ]; push_cast; ring
    have hgh : Harmonic.genHarmonic m 2 - Harmonic.genHarmonic (m - 1) 2 = ((m : ℝ) ^ 2)⁻¹ := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, Harmonic.genHarmonic_succ, Real.rpow_neg (Nat.cast_nonneg _),
        Real.rpow_two]; ring
    rw [map_orderStatistic_zero_pi_expMeasure hlam (by omega)]
    exact ⟨TauCeti.Probability.memLp_id_expMeasure hrate,
      by rw [TauCeti.Probability.integral_id_expMeasure hrate, hhm, mul_inv, mul_comm],
      by rw [TauCeti.Probability.variance_id_expMeasure hrate, hgh, mul_pow, mul_inv, mul_comm]⟩
  | d + 1, m, hm => by
    let _ := isProbabilityMeasure_expMeasure hlam
    let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure lam
    let E : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
    have hindep : iIndepFun E P₀ :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure lam) (X := fun _ (x : ℝ) ↦ x)
        fun _ ↦ measurable_id
    have hlaw : ∀ k, HasLaw (E k) (expMeasure lam) P₀ :=
      fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure lam) k).hasLaw
    let U : (ℕ → ℝ) → ℝ := fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) m 1
    let V : (ℕ → ℝ) → ℝ := fun ω ↦
      seqOrderStatistic (fun k ↦ E k ω) m (d + 2) - seqOrderStatistic (fun k ↦ E k ω) m 1
    let W : (ℕ → ℝ) → ℝ := fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) m (d + 2)
    have hU_law : HasLaw U ((Measure.pi fun _ : Fin m ↦ expMeasure lam).map
        (TauCeti.orderStatistic ⟨0, by omega⟩)) P₀ :=
      hasLaw_seqOrderStatistic_of_iid hindep hlaw (le_refl 1) (by omega : 1 ≤ m)
    have hV_law : HasLaw V ((Measure.pi fun _ : Fin (m - 1) ↦ expMeasure lam).map
        (TauCeti.orderStatistic ⟨d, by omega⟩)) P₀ := by
      have h := hasLaw_sub_seqOrderStatistic_expMeasure hlam hindep hlaw
        (le_refl 1) (by omega : 1 < d + 2) hm
      rwa [show (⟨d + 2 - 1 - 1, by omega⟩ : Fin (m - 1)) = ⟨d, by omega⟩ from Fin.ext (by simp)]
        at h
    have hW_law : HasLaw W ((Measure.pi fun _ : Fin m ↦ expMeasure lam).map
        (TauCeti.orderStatistic ⟨d + 1, by omega⟩)) P₀ := by
      have h := hasLaw_seqOrderStatistic_of_iid hindep hlaw (by omega : 1 ≤ d + 2) hm
      rwa [show (⟨d + 2 - 1, by omega⟩ : Fin m) = ⟨d + 1, by omega⟩ from Fin.ext (by simp)] at h
    have hUV_indep := indepFun_seqOrderStatistic_sub_expMeasure hlam hindep hlaw
      (le_refl 1) (by omega : 1 < d + 2) hm
    have h0 := expOrderStat_moments_aux hlam 0 m (by omega)
    have hd := expOrderStat_moments_aux hlam d (m - 1) (by omega)
    have hU_lp : MemLp U 2 P₀ := hU_law.memLp h0.1
    have hV_lp : MemLp V 2 P₀ := hV_law.memLp hd.1
    have hW_pt (ω : ℕ → ℝ) : W ω = U ω + V ω := by dsimp [W, U, V]; ring
    have hW_eq : W = U + V := funext hW_pt
    have hW_lp : MemLp W 2 P₀ := hW_eq ▸ hU_lp.add hV_lp
    have hμW_lp : MemLp id 2 ((Measure.pi fun _ : Fin m ↦ expMeasure lam).map
        (TauCeti.orderStatistic ⟨d + 1, by omega⟩)) := by
      rwa [← hW_law.map_eq, memLp_map_measure_iff aestronglyMeasurable_id hW_law.aemeasurable]
    have hsub_eq : m - 1 - (d + 1) = m - (d + 2) := by omega
    refine ⟨hμW_lp, ?_, ?_⟩
    · rw [← hW_law.integral_eq]; simp_rw [hW_pt]
      rw [integral_add (hU_lp.integrable one_le_two) (hV_lp.integrable one_le_two),
        hU_law.integral_eq, hV_law.integral_eq, h0.2.1, hd.2.1, hsub_eq]; ring
    · rw [← hW_law.variance_eq, hW_eq, hUV_indep.variance_add hU_lp hV_lp,
        hU_law.variance_eq, hV_law.variance_eq, h0.2.2, hd.2.2, hsub_eq]; ring

/-- For `0 < lam` and `1 ≤ r ≤ m`, the `r`-th exponential order-statistic law belongs to `L²`. -/
theorem memLp_id_map_orderStatistic_pi_expMeasure {lam : ℝ} (hlam : 0 < lam)
    {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    MemLp id 2 ((Measure.pi fun _ : Fin m ↦ expMeasure lam).map
      (TauCeti.orderStatistic ⟨r - 1, by omega⟩)) :=
  (expOrderStat_moments_aux hlam (r - 1) m (by omega)).1

/-- **Mean of an exponential order statistic (`harmonic` form)** (`0 < lam`, `1 ≤ r ≤ m`). -/
theorem integral_id_map_orderStatistic_pi_expMeasure {lam : ℝ} (hlam : 0 < lam)
    {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    ∫ x, x ∂((Measure.pi fun _ : Fin m ↦ expMeasure lam).map
        (TauCeti.orderStatistic ⟨r - 1, by omega⟩)) =
      lam⁻¹ * ((harmonic m : ℝ) - (harmonic (m - r) : ℝ)) := by
  rw [(expOrderStat_moments_aux hlam (r - 1) m (by omega)).2.1, Nat.sub_add_cancel hr1]

/-- **Mean of an exponential order statistic (`genHarmonic` form)** (`0 < lam`, `1 ≤ r ≤ m`). -/
theorem integral_id_map_orderStatistic_pi_expMeasure_eq_genHarmonic {lam : ℝ} (hlam : 0 < lam)
    {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    ∫ x, x ∂((Measure.pi fun _ : Fin m ↦ expMeasure lam).map
        (TauCeti.orderStatistic ⟨r - 1, by omega⟩)) =
      lam⁻¹ * (Harmonic.genHarmonic m 1 - Harmonic.genHarmonic (m - r) 1) := by
  simp [integral_id_map_orderStatistic_pi_expMeasure hlam hr1 hrm]

/-- **Variance of an exponential order statistic** (`0 < lam`, `1 ≤ r ≤ m`). -/
theorem variance_id_map_orderStatistic_pi_expMeasure {lam : ℝ} (hlam : 0 < lam)
    {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    Var[id; (Measure.pi fun _ : Fin m ↦ expMeasure lam).map
        (TauCeti.orderStatistic ⟨r - 1, by omega⟩)] =
      (lam ^ 2)⁻¹ * (Harmonic.genHarmonic m 2 - Harmonic.genHarmonic (m - r) 2) := by
  rw [(expOrderStat_moments_aux hlam (r - 1) m (by omega)).2.2, Nat.sub_add_cancel hr1]

section ExpSeqRV

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ} (hlam : 0 < lam)
  {E : ℕ → Ω → ℝ} (hindep : iIndepFun E P) (hlaw : ∀ k, HasLaw (E k) (expMeasure lam) P)
  {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
include hlam hindep hlaw hr1 hrm

/-- **Rate-scaling law for exponential order statistics** (`0 < lam`, `1 ≤ r ≤ m`). -/
theorem hasLaw_seqOrderStatistic_expMeasure_eq_map_std :
    HasLaw (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) m r)
      (((Measure.pi fun _ : Fin m ↦ expMeasure 1).map
        (TauCeti.orderStatistic ⟨r - 1, by omega⟩)).map (fun x ↦ lam⁻¹ * x)) P := by
  let _ := isProbabilityMeasure_expMeasure hlam
  rw [map_const_mul_map_orderStatistic_pi_expMeasure one_pos (inv_pos.mpr hlam), div_inv_eq_mul,
    one_mul]
  exact hasLaw_seqOrderStatistic_of_iid hindep hlaw hr1 hrm

/-- **Random-variable Beta-logarithm representation** (`0 < lam`, `1 ≤ r ≤ m`). -/
theorem hasLaw_seqOrderStatistic_expMeasure_eq_map_betaMeasure :
    HasLaw (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) m r)
      ((betaMeasure ((m - r + 1 : ℕ) : ℝ) (r : ℝ)).map (fun ρ ↦ -(lam⁻¹ * Real.log ρ))) P := by
  let _ := isProbabilityMeasure_expMeasure hlam
  rw [← map_orderStatistic_pi_expMeasure_eq_map_betaMeasure hlam hr1 hrm]
  exact hasLaw_seqOrderStatistic_of_iid hindep hlaw hr1 hrm

/-- **Random-variable `withDensity` law for exponential order statistics**. -/
theorem hasLaw_seqOrderStatistic_expMeasure_withDensity :
    HasLaw (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) m r)
      (volume.withDensity (expOrderStatPDF lam m r)) P := by
  let _ := isProbabilityMeasure_expMeasure hlam
  rw [← map_orderStatistic_pi_expMeasure_eq_withDensity hlam hr1 hrm]
  exact hasLaw_seqOrderStatistic_of_iid hindep hlaw hr1 hrm

/-- `seqOrderStatistic (E · ω) m r` admits a Lebesgue PDF (`0 < lam`, `1 ≤ r ≤ m`). -/
theorem hasPDF_seqOrderStatistic_expMeasure :
    HasPDF (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) m r) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_expOrderStatPDF lam m r).aemeasurable
    (hasLaw_seqOrderStatistic_expMeasure_withDensity hlam hindep hlaw hr1 hrm)

/-- Almost-everywhere Lebesgue PDF of `seqOrderStatistic (E · ω) m r` (`0 < lam`, `1 ≤ r ≤ m`). -/
theorem pdf_seqOrderStatistic_expMeasure_ae_eq :
    pdf (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) m r) P =ᵐ[volume] expOrderStatPDF lam m r :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_expOrderStatPDF lam m r).aemeasurable
    (hasLaw_seqOrderStatistic_expMeasure_withDensity hlam hindep hlaw hr1 hrm)

/-- `L²` integrability of `seqOrderStatistic (E · ω) m r` (`0 < lam`, `1 ≤ r ≤ m`). -/
theorem memLp_seqOrderStatistic_expMeasure :
    MemLp (fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) m r) 2 P := by
  let _ := isProbabilityMeasure_expMeasure hlam
  exact (hasLaw_seqOrderStatistic_of_iid hindep hlaw hr1 hrm).memLp
    (memLp_id_map_orderStatistic_pi_expMeasure hlam hr1 hrm)

/-- Expectation of `seqOrderStatistic (E · ω) m r` (`harmonic` form, `0 < lam`, `1 ≤ r ≤ m`). -/
theorem integral_seqOrderStatistic_expMeasure :
    ∫ ω, seqOrderStatistic (fun k ↦ E k ω) m r ∂P =
      lam⁻¹ * ((harmonic m : ℝ) - (harmonic (m - r) : ℝ)) := by
  let _ := isProbabilityMeasure_expMeasure hlam
  rw [(hasLaw_seqOrderStatistic_of_iid hindep hlaw hr1 hrm).integral_eq,
    integral_id_map_orderStatistic_pi_expMeasure hlam hr1 hrm]

/-- Expectation of `seqOrderStatistic (E · ω) m r` (`genHarmonic` form, `0 < lam`, `1 ≤ r ≤ m`). -/
theorem integral_seqOrderStatistic_expMeasure_eq_genHarmonic :
    ∫ ω, seqOrderStatistic (fun k ↦ E k ω) m r ∂P =
      lam⁻¹ * (Harmonic.genHarmonic m 1 - Harmonic.genHarmonic (m - r) 1) := by
  simp [integral_seqOrderStatistic_expMeasure hlam hindep hlaw hr1 hrm]

/-- Variance of `seqOrderStatistic (E · ω) m r` (`0 < lam`, `1 ≤ r ≤ m`). -/
theorem variance_seqOrderStatistic_expMeasure :
    Var[fun ω ↦ seqOrderStatistic (fun k ↦ E k ω) m r; P] =
      (lam ^ 2)⁻¹ * (Harmonic.genHarmonic m 2 - Harmonic.genHarmonic (m - r) 2) := by
  let _ := isProbabilityMeasure_expMeasure hlam
  rw [(hasLaw_seqOrderStatistic_of_iid hindep hlaw hr1 hrm).variance_eq,
    variance_id_map_orderStatistic_pi_expMeasure hlam hr1 hrm]

end ExpSeqRV

end ExpOrderStatMoments

section ParetoOrderStatLogRatios

private lemma nullSingletonClass_paretoMeasure (δ α : ℝ) :
    NullSingletonClass (paretoMeasure δ α) := by
  rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]; infer_instance

private lemma ae_gt_paretoMeasure (δ α : ℝ) : ∀ᵐ x ∂paretoMeasure δ α, δ < x := by
  let _ := nullSingletonClass_paretoMeasure δ α
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici δ α,
    (paretoMeasure δ α).ae_ne δ] with x hx hne
  exact lt_of_le_of_ne hx (Ne.symm hne)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
  {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (paretoMeasure δ α) P)
  {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n)
include hδ hα hindep hlaw hi hij hjn

/-- Almost surely `δ < X_{(i, n)}` and `X_{(i, n)} < X_{(j, n)}` under `paretoMeasure δ α`. -/
theorem ae_lt_seqOrderStatistic_paretoMeasure :
    ∀ᵐ ω ∂P, δ < seqOrderStatistic (fun k ↦ X k ω) n i ∧
      seqOrderStatistic (fun k ↦ X k ω) n i < seqOrderStatistic (fun k ↦ X k ω) n j := by
  let μ := paretoMeasure δ α
  let _ := isProbabilityMeasure_paretoMeasure hδ hα
  let _ := nullSingletonClass_paretoMeasure δ α
  have hall_gt : ∀ᵐ ω ∂P, ∀ r : Fin n, δ < X r ω :=
    ae_all_iff.mpr fun r ↦ ((hlaw r).ae_iff measurableSet_Ioi.mem).mpr (ae_gt_paretoMeasure δ α)
  have hpi := (hindep.precomp Fin.val_injective).hasLaw_pi fun r : Fin n ↦ hlaw r
  let S : (Fin n → ℝ) → (Fin n → ℝ) := fun z r ↦ TauCeti.orderStatistic r z
  have hS_meas : Measurable S := measurable_pi_iff.mpr fun r ↦ TauCeti.measurable_orderStatistic r
  have hstrict_pi : ∀ᵐ z ∂Measure.pi (fun _ : Fin n ↦ μ), StrictMono (S z) := by
    have hm : MeasurableSet {y : Fin n → ℝ | StrictMono y} :=
      TauCeti.measurableSet_setOf_strictMono
    rw [ae_iff]
    have hcompl : ((Measure.pi fun _ : Fin n ↦ μ).map S) {y | StrictMono y}ᶜ = 0 := by
      rw [TauCeti.Probability.map_orderStatistics_pi, smul_apply,
        Measure.restrict_apply hm.compl, Set.compl_inter_self, measure_empty, smul_zero]
    rwa [Measure.map_apply hS_meas hm.compl] at hcompl
  let i' : Fin n := ⟨i - 1, by omega⟩
  let j' : Fin n := ⟨j - 1, by omega⟩
  have hlt_meas : Measurable (fun z : Fin n → ℝ ↦ TauCeti.orderStatistic i' z <
      TauCeti.orderStatistic j' z) :=
    (measurableSet_lt (TauCeti.measurable_orderStatistic i')
      (TauCeti.measurable_orderStatistic j')).mem
  have hae_lt : ∀ᵐ ω ∂P, TauCeti.orderStatistic i' (fun r : Fin n ↦ X r ω) <
      TauCeti.orderStatistic j' (fun r : Fin n ↦ X r ω) := by
    rw [hpi.ae_iff hlt_meas]; filter_upwards [hstrict_pi] with z hz
    exact hz (show i' < j' by simp only [Fin.lt_def, i', j']; omega)
  filter_upwards [hall_gt, hae_lt] with ω hω_gt hω_lt
  rw [seqOrderStatistic_of_mem _ ⟨by omega, by omega⟩, seqOrderStatistic_of_mem _ ⟨by omega, hjn⟩]
  exact ⟨by rw [TauCeti.orderStatistic_def]; exact hω_gt _, hω_lt⟩

/-- **Scale-free exponential order-statistic law of Pareto log-ratios**:
`log (X_{(j, n)} / X_{(i, n)})` has the law of the `(j - i)`-th order statistic of `n - i` i.i.d.
`expMeasure α` variables. -/
theorem hasLaw_log_div_seqOrderStatistic_paretoMeasure :
    HasLaw (fun ω ↦ Real.log (seqOrderStatistic (fun k ↦ X k ω) n j /
        seqOrderStatistic (fun k ↦ X k ω) n i))
      ((Measure.pi fun _ : Fin (n - i) ↦ expMeasure α).map
        (TauCeti.orderStatistic ⟨j - i - 1, by omega⟩)) P := by
  let μ := paretoMeasure δ α
  let _ := isProbabilityMeasure_paretoMeasure hδ hα
  let _ := nullSingletonClass_paretoMeasure δ α
  let _ := isProbabilityMeasure_expMeasure hα
  let _ : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  let X' : ℕ → Ω → ℝ := fun k ↦ (hlaw k).aemeasurable.mk (X k)
  have hmeas' : ∀ k, Measurable (X' k) := fun k ↦ (hlaw k).aemeasurable.measurable_mk
  have hae' : ∀ k, X k =ᵐ[P] X' k := fun k ↦ (hlaw k).aemeasurable.ae_eq_mk
  have hindep' : iIndepFun X' P := hindep.congr hae'
  have hlaw' : ∀ k, HasLaw (X' k) μ P := fun k ↦ (hlaw k).congr (hae' k).symm
  have hident' : ∀ k, IdentDistrib (X' k) (X' 0) P P := fun k ↦
    ⟨(hmeas' k).aemeasurable, (hmeas' 0).aemeasurable, by rw [(hlaw' k).map_eq, (hlaw' 0).map_eq]⟩
  have hcont : Continuous (cdf (P.map (X' 0))) := by
    rw [(hlaw' 0).map_eq]; exact Measure.continuous_cdf_of_noAtoms μ
  have hsp := hasLaw_upperLogSurvivalSpacings hindep' hident' hmeas' hcont (k := n - i)
    (by omega : n - i < n)
  let idx : Fin (n - i) := ⟨j - i - 1, by omega⟩
  let proj : (Fin (n - i) → ℝ) → ℝ := fun v ↦ α⁻¹ * v idx
  have hproj_meas : Measurable proj := by fun_prop
  have hproj_law := (hasLaw_map hproj_meas.aemeasurable).fun_comp hsp
  have htarget :
      (((Measure.pi fun _ : Fin (n - i) ↦ expMeasure 1).map (sortTuple (n - i))).map proj) =
        (Measure.pi fun _ : Fin (n - i) ↦ expMeasure α).map (TauCeti.orderStatistic idx) := by
    let _ := isProbabilityMeasure_expMeasure one_pos
    rw [Measure.map_map hproj_meas (measurable_sortTuple (n - i)),
      show proj ∘ sortTuple (n - i) = (fun x ↦ α⁻¹ * x) ∘ TauCeti.orderStatistic idx from
        funext fun z ↦ by simp [proj, sortTuple_apply],
      ← Measure.map_map (by fun_prop) (TauCeti.measurable_orderStatistic idx),
      map_const_mul_map_orderStatistic_pi_expMeasure one_pos (inv_pos.mpr hα),
      div_inv_eq_mul, one_mul]
  rw [htarget] at hproj_law
  refine hproj_law.congr ?_
  filter_upwards [ae_all_iff.mpr hae',
    ae_lt_seqOrderStatistic_paretoMeasure hδ hα hindep' hlaw' hi hij hjn] with ω hω ⟨hδi, hij_ord⟩
  have hthr : thresholdOrderStat X' n (n - i) ω = seqOrderStatistic (fun k ↦ X' k ω) n i := by
    rw [thresholdOrderStat_apply]; congr 1; omega
  have hupp : upperOrderStats X' n (n - i) ω idx = seqOrderStatistic (fun k ↦ X' k ω) n j := by
    rw [upperOrderStats_apply]; congr 1; change n - (n - i) + 1 + (j - i - 1) = j; omega
  have hδj : δ < seqOrderStatistic (fun k ↦ X' k ω) n j := hδi.trans hij_ord
  have hlog_surv {x : ℝ} (hx : δ < x) :
      Real.log (1 - cdf μ x) = α * (Real.log δ - Real.log x) := by
    have hx0 : 0 < x := hδ.trans hx
    rw [show μ = paretoMeasure δ α from rfl, TauCeti.Probability.cdf_paretoMeasure_eq hδ hα x,
      ite_eq_right (not_lt.mpr hx.le), sub_sub_cancel, Real.log_rpow (div_pos hδ hx0),
      Real.log_div hδ.ne' hx0.ne']
  dsimp [proj]
  rw [(hlaw' 0).map_eq, hthr, hupp, hlog_surv hδj, hlog_surv hδi,
    show α⁻¹ * (-(α * (Real.log δ - Real.log (seqOrderStatistic (fun k ↦ X' k ω) n j))) +
      α * (Real.log δ - Real.log (seqOrderStatistic (fun k ↦ X' k ω) n i))) =
      Real.log (seqOrderStatistic (fun k ↦ X' k ω) n j) -
        Real.log (seqOrderStatistic (fun k ↦ X' k ω) n i) by field_simp [hα.ne']; ring,
    ← Real.log_div (hδ.trans hδj).ne' (hδ.trans hδi).ne']
  simp only [funext hω]

/-- **Standard-exponential scaling representation of Pareto order-statistic log-ratios**. -/
theorem hasLaw_log_div_seqOrderStatistic_paretoMeasure_eq_map_std :
    HasLaw (fun ω ↦ Real.log (seqOrderStatistic (fun k ↦ X k ω) n j /
        seqOrderStatistic (fun k ↦ X k ω) n i))
      (((Measure.pi fun _ : Fin (n - i) ↦ expMeasure 1).map
        (TauCeti.orderStatistic ⟨j - i - 1, by omega⟩)).map (fun x ↦ α⁻¹ * x)) P := by
  rw [map_const_mul_map_orderStatistic_pi_expMeasure one_pos (inv_pos.mpr hα), div_inv_eq_mul,
    one_mul]
  exact hasLaw_log_div_seqOrderStatistic_paretoMeasure hδ hα hindep hlaw hi hij hjn

/-- **Beta-logarithm representation of Pareto order-statistic log-ratios**. -/
theorem hasLaw_log_div_seqOrderStatistic_paretoMeasure_eq_map_betaMeasure :
    HasLaw (fun ω ↦ Real.log (seqOrderStatistic (fun k ↦ X k ω) n j /
        seqOrderStatistic (fun k ↦ X k ω) n i))
      ((betaMeasure ((n - j + 1 : ℕ) : ℝ) ((j - i : ℕ) : ℝ)).map
        (fun ρ ↦ -(α⁻¹ * Real.log ρ))) P := by
  rw [← show (n - i) - (j - i) + 1 = n - j + 1 by omega,
    ← map_orderStatistic_pi_expMeasure_eq_map_betaMeasure hα (by omega) (by omega)]
  exact hasLaw_log_div_seqOrderStatistic_paretoMeasure hδ hα hindep hlaw hi hij hjn

/-- **`withDensity` law of Pareto order-statistic log-ratios**. -/
theorem hasLaw_log_div_seqOrderStatistic_paretoMeasure_withDensity :
    HasLaw (fun ω ↦ Real.log (seqOrderStatistic (fun k ↦ X k ω) n j /
        seqOrderStatistic (fun k ↦ X k ω) n i))
      (volume.withDensity (expOrderStatPDF α (n - i) (j - i))) P := by
  rw [← map_orderStatistic_pi_expMeasure_eq_withDensity hα (by omega) (by omega)]
  exact hasLaw_log_div_seqOrderStatistic_paretoMeasure hδ hα hindep hlaw hi hij hjn

/-- `Real.log (X_{(j, n)} / X_{(i, n)})` admits a Lebesgue PDF. -/
theorem hasPDF_log_div_seqOrderStatistic_paretoMeasure :
    HasPDF (fun ω ↦ Real.log (seqOrderStatistic (fun k ↦ X k ω) n j /
      seqOrderStatistic (fun k ↦ X k ω) n i)) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_expOrderStatPDF α (n - i) (j - i)).aemeasurable
    (hasLaw_log_div_seqOrderStatistic_paretoMeasure_withDensity hδ hα hindep hlaw hi hij hjn)

/-- Almost-everywhere Lebesgue PDF of `Real.log (X_{(j, n)} / X_{(i, n)})`. -/
theorem pdf_log_div_seqOrderStatistic_paretoMeasure_ae_eq :
    pdf (fun ω ↦ Real.log (seqOrderStatistic (fun k ↦ X k ω) n j /
        seqOrderStatistic (fun k ↦ X k ω) n i)) P =ᵐ[volume] expOrderStatPDF α (n - i) (j - i) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_expOrderStatPDF α (n - i) (j - i)).aemeasurable
    (hasLaw_log_div_seqOrderStatistic_paretoMeasure_withDensity hδ hα hindep hlaw hi hij hjn)

/-- `L²` integrability of `Real.log (X_{(j, n)} / X_{(i, n)})`. -/
theorem memLp_log_div_seqOrderStatistic_paretoMeasure :
    MemLp (fun ω ↦ Real.log (seqOrderStatistic (fun k ↦ X k ω) n j /
      seqOrderStatistic (fun k ↦ X k ω) n i)) 2 P :=
  (hasLaw_log_div_seqOrderStatistic_paretoMeasure hδ hα hindep hlaw hi hij hjn).memLp
    (memLp_id_map_orderStatistic_pi_expMeasure hα (by omega) (by omega))

/-- **Exact expectation of Pareto order-statistic log-ratios (`harmonic` form)**. -/
theorem integral_log_div_seqOrderStatistic_paretoMeasure :
    ∫ ω, Real.log (seqOrderStatistic (fun k ↦ X k ω) n j /
        seqOrderStatistic (fun k ↦ X k ω) n i) ∂P =
      α⁻¹ * ((harmonic (n - i) : ℝ) - (harmonic (n - j) : ℝ)) := by
  rw [(hasLaw_log_div_seqOrderStatistic_paretoMeasure hδ hα hindep hlaw hi hij hjn).integral_eq,
    integral_id_map_orderStatistic_pi_expMeasure hα (by omega) (by omega),
    show (n - i) - (j - i) = n - j by omega]

/-- **Exact expectation of Pareto order-statistic log-ratios (`genHarmonic` form)**. -/
theorem integral_log_div_seqOrderStatistic_paretoMeasure_eq_genHarmonic :
    ∫ ω, Real.log (seqOrderStatistic (fun k ↦ X k ω) n j /
        seqOrderStatistic (fun k ↦ X k ω) n i) ∂P =
      α⁻¹ * (Harmonic.genHarmonic (n - i) 1 - Harmonic.genHarmonic (n - j) 1) := by
  simp [integral_log_div_seqOrderStatistic_paretoMeasure hδ hα hindep hlaw hi hij hjn]

/-- **Exact variance of Pareto order-statistic log-ratios**. -/
theorem variance_log_div_seqOrderStatistic_paretoMeasure :
    Var[fun ω ↦ Real.log (seqOrderStatistic (fun k ↦ X k ω) n j /
        seqOrderStatistic (fun k ↦ X k ω) n i); P] =
      (α ^ 2)⁻¹ * (Harmonic.genHarmonic (n - i) 2 - Harmonic.genHarmonic (n - j) 2) := by
  rw [(hasLaw_log_div_seqOrderStatistic_paretoMeasure hδ hα hindep hlaw hi hij hjn).variance_eq,
    variance_id_map_orderStatistic_pi_expMeasure hα (by omega) (by omega),
    show (n - i) - (j - i) = n - j by omega]

end ParetoOrderStatLogRatios

/-! ### 3. Gauss's Unimodal Inequality on `(0, ∞)` and Folded-Density Tail Bound -/

section GaussUnimodal

/-- **Gauss's unimodal inequality on `(0, ∞)`**: if `h : ℝ → ℝ` is nonnegative and antitone on
`(0, ∞)` with `h` and `u ↦ u ^ 2 * h u` Lebesgue integrable on `(0, ∞)`, then for every `0 < t`,
`∫ u in Set.Ioi t, h u ≤ (4 / 9) / t ^ 2 * ∫ u in Set.Ioi 0, u ^ 2 * h u`. -/
theorem setIntegral_Ioi_le_four_ninths_of_antitoneOn {h : ℝ → ℝ}
    (h_nonneg : ∀ x ∈ Set.Ioi 0, 0 ≤ h x) (h_anti : AntitoneOn h (Set.Ioi 0))
    (h_int : IntegrableOn h (Set.Ioi 0))
    (h_sq_int : IntegrableOn (fun u ↦ u ^ 2 * h u) (Set.Ioi 0)) {t : ℝ} (ht : 0 < t) :
    ∫ u in Set.Ioi t, h u ≤ (4 / 9) / t ^ 2 * ∫ u in Set.Ioi 0, u ^ 2 * h u := by
  let p : ℝ := ∫ u in Set.Ioi t, h u
  let m : ℝ := h t
  have hp_nn : 0 ≤ p := setIntegral_nonneg measurableSet_Ioi fun u hu ↦ h_nonneg u (ht.trans hu)
  have hm_nn : 0 ≤ m := h_nonneg t ht
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · have hp0 : p = 0 := by
      dsimp [p]
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ)) fun u hu ↦
        le_antisymm (hm0 ▸ h_anti ht (ht.trans hu) hu.le) (h_nonneg u (ht.trans hu)),
        integral_zero]
    have : 0 ≤ ∫ u in Set.Ioi 0, u ^ 2 * h u :=
      setIntegral_nonneg measurableSet_Ioi fun u hu ↦ mul_nonneg (sq_nonneg u) (h_nonneg u hu)
    change p ≤ _; rw [hp0]; positivity
  · let B : ℝ := t + p / m
    have htB : t ≤ B := le_add_of_nonneg_right (div_nonneg hp_nn hm_pos.le)
    have hB_pos : 0 < B := ht.trans_le htB
    have hmBt : m * (B - t) = p := by dsimp [B]; field_simp [hm_pos.ne']; ring
    have hsplit : ∫ u in Set.Ioi 0, u ^ 2 * h u =
        (∫ u in Set.Ioc 0 t, u ^ 2 * h u) + ∫ u in Set.Ioi t, u ^ 2 * h u := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi ht.le,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (h_sq_int.mono_set Set.Ioc_subset_Ioi_self)
          (h_sq_int.mono_set (Set.Ioi_subset_Ioi ht.le))]
    have h_left : m * t ^ 3 / 3 ≤ ∫ u in Set.Ioc 0 t, u ^ 2 * h u := by
      have heval : ∫ u in Set.Ioc 0 t, u ^ 2 * m = m * t ^ 3 / 3 := by
        rw [← intervalIntegral.integral_of_le ht.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ m * u ^ 3 / 3)
            (fun u _ ↦ by convert (((hasDerivAt_pow 3 u).const_mul m).div_const 3) using 1; ring)
            (Continuous.intervalIntegrable (by fun_prop) 0 t)]; ring
      rw [← heval]
      exact setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop))
        (h_sq_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
        fun u hu ↦ mul_le_mul_of_nonneg_left (h_anti hu.1 ht hu.2) (sq_nonneg u)
    let F : ℝ → ℝ := fun u ↦ u ^ 2 * h u - B ^ 2 * h u
    let G : ℝ → ℝ := (Set.Ioc t B).indicator (fun u ↦ (u ^ 2 - B ^ 2) * m)
    have hF_int : IntegrableOn F (Set.Ioi t) :=
      (h_sq_int.mono_set (Set.Ioi_subset_Ioi ht.le)).sub
        ((h_int.mono_set (Set.Ioi_subset_Ioi ht.le)).const_mul (B ^ 2))
    have hG_int : IntegrableOn G (Set.Ioi t) :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr
        (Continuous.integrableOn_Ioc (by fun_prop))).integrableOn
    have hGF : ∀ u ∈ Set.Ioi t, G u ≤ F u := fun u hu ↦ by
      dsimp [G, F]; by_cases huB : u ≤ B
      · rw [Set.indicator_of_mem (show u ∈ Set.Ioc t B from ⟨hu, huB⟩)]
        linarith [mul_le_mul_of_nonpos_left (h_anti ht (ht.trans hu) hu.le)
          (show u ^ 2 - B ^ 2 ≤ 0 by nlinarith [Set.mem_Ioi.mp hu, ht])]
      · rw [Set.indicator_of_notMem (show u ∉ Set.Ioc t B from fun hmem ↦ huB hmem.2)]
        calc
          (0 : ℝ) ≤ (u ^ 2 - B ^ 2) * h u :=
            mul_nonneg (by nlinarith [hB_pos, not_le.mp huB]) (h_nonneg u (ht.trans hu))
          _ = u ^ 2 * h u - B ^ 2 * h u := by ring
    have hG_eval : ∫ u in Set.Ioi t, G u = m * (B ^ 3 - t ^ 3) / 3 - B ^ 2 * p := by
      rw [show ∫ u in Set.Ioi t, G u = ∫ u in Set.Ioc t B, (u ^ 2 - B ^ 2) * m by
          dsimp [G]; rw [setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self],
        ← intervalIntegral.integral_of_le htB,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u ↦ m * u ^ 3 / 3 - m * B ^ 2 * u)
          (fun u _ ↦ by
            have hd1 : HasDerivAt (fun u : ℝ ↦ m * u ^ 3 / 3) (m * (3 * u ^ 2) / 3) u :=
              ((hasDerivAt_pow 3 u).const_mul m).div_const 3
            have hd2 : HasDerivAt (fun u : ℝ ↦ m * B ^ 2 * u) (m * B ^ 2 * 1) u :=
              (hasDerivAt_id u).const_mul (m * B ^ 2)
            convert hd1.sub hd2 using 1; ring)
          (Continuous.intervalIntegrable (by fun_prop) t B)]
      calc
        m * B ^ 3 / 3 - m * B ^ 2 * B - (m * t ^ 3 / 3 - m * B ^ 2 * t) =
            m * (B ^ 3 - t ^ 3) / 3 - B ^ 2 * (m * (B - t)) := by ring
        _ = m * (B ^ 3 - t ^ 3) / 3 - B ^ 2 * p := by rw [hmBt]
    have hF_eval : ∫ u in Set.Ioi t, F u = (∫ u in Set.Ioi t, u ^ 2 * h u) - B ^ 2 * p := by
      dsimp [F, p]
      rw [integral_sub (h_sq_int.mono_set (Set.Ioi_subset_Ioi ht.le))
        ((h_int.mono_set (Set.Ioi_subset_Ioi ht.le)).const_mul (B ^ 2)), integral_const_mul]
    have h_total : m * B ^ 3 / 3 ≤ ∫ u in Set.Ioi 0, u ^ 2 * h u := by
      have hmono := setIntegral_mono_on hG_int hF_int measurableSet_Ioi hGF
      rw [hG_eval, hF_eval] at hmono; rw [hsplit]; linarith [h_left]
    have hcubic : 27 * m ^ 2 * t ^ 2 * p ≤ 4 * (m * B) ^ 3 := by
      rw [show m * B = m * t + p by linarith [hmBt]]
      have : 4 * (m * t + p) ^ 3 - 27 * m ^ 2 * t ^ 2 * p =
          (2 * p - m * t) ^ 2 * (p + 4 * m * t) := by ring
      linarith [mul_nonneg (sq_nonneg (2 * p - m * t)) (show 0 ≤ p + 4 * m * t by positivity)]
    have hnine : (9 / 4) * t ^ 2 * p ≤ m * B ^ 3 / 3 := by
      rw [show (m * B) ^ 3 = m ^ 2 * (m * B ^ 3) by ring] at hcubic
      linarith [le_of_mul_le_mul_left (show m ^ 2 * (27 * t ^ 2 * p) ≤ m ^ 2 * (4 * (m * B ^ 3))
        by linarith) (sq_pos_of_pos hm_pos)]
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht
    calc
      p = (4 / 9) / t ^ 2 * ((9 / 4) * t ^ 2 * p) := by field_simp [ht2_pos.ne']
      _ ≤ (4 / 9) / t ^ 2 * ∫ u in Set.Ioi 0, u ^ 2 * h u :=
        mul_le_mul_of_nonneg_left (hnine.trans h_total) (by positivity)

/-- **Sharpness of the `4 / 9` constant in Gauss's unimodal inequality**: for every `0 < t`, the
nonnegative antitone indicator `h = (Set.Ioo 0 (3 * t / 2)).indicator 1` attains exact equality
`∫ u in Set.Ioi t, h u = (4 / 9) / t ^ 2 * ∫ u in Set.Ioi 0, u ^ 2 * h u = t / 2`. -/
theorem setIntegral_Ioi_indicator_three_halves_eq_four_ninths {t : ℝ} (ht : 0 < t) :
    let h : ℝ → ℝ := (Set.Ioo 0 (3 * t / 2)).indicator fun _ ↦ 1
    (∫ u in Set.Ioi t, h u = t / 2) ∧
      (4 / 9) / t ^ 2 * (∫ u in Set.Ioi 0, u ^ 2 * h u) = t / 2 := by
  dsimp only
  have ht32 : t ≤ 3 * t / 2 := by linarith
  have h032 : (0 : ℝ) ≤ 3 * t / 2 := by linarith
  have hlhs : ∫ u in Set.Ioi t, (Set.Ioo (0 : ℝ) (3 * t / 2)).indicator (fun _ ↦ (1 : ℝ)) u =
      t / 2 := by
    have hinter : Set.Ioi t ∩ Set.Ioo (0 : ℝ) (3 * t / 2) = Set.Ioo t (3 * t / 2) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ht.trans h1, h2⟩⟩
    rw [setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hrhs : (4 / 9) / t ^ 2 *
      (∫ u in Set.Ioi 0, u ^ 2 * (Set.Ioo (0 : ℝ) (3 * t / 2)).indicator (fun _ ↦ (1 : ℝ)) u) =
      t / 2 := by
    have hfun : (fun u : ℝ ↦ u ^ 2 * (Set.Ioo (0 : ℝ) (3 * t / 2)).indicator (fun _ ↦ (1 : ℝ)) u) =
        (Set.Ioo (0 : ℝ) (3 * t / 2)).indicator (fun u ↦ u ^ 2) :=
      funext fun u ↦ by by_cases hu : u ∈ Set.Ioo (0 : ℝ) (3 * t / 2) <;> simp [hu]
    rw [hfun, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le h032,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ u ^ 3 / 3)
        (fun u _ ↦ by convert (hasDerivAt_pow 3 u).div_const 3 using 1; ring)
        (Continuous.intervalIntegrable (by fun_prop) 0 (3 * t / 2))]
    field_simp [(sq_pos_of_pos ht).ne']; ring
  exact ⟨hlhs, hrhs⟩

private lemma setIntegral_comp_add_left_Ioi (c a : ℝ) (φ : ℝ → ℝ) :
    ∫ u in Set.Ioi a, φ (c + u) = ∫ y in Set.Ioi (c + a), φ y := by
  have hemb : MeasurableEmbedding (fun u : ℝ ↦ c + u) :=
    (Homeomorph.addLeft c).measurableEmbedding
  have h := hemb.setIntegral_map (μ := volume) φ (Set.Ioi (c + a))
  rw [map_add_left_eq_self (volume : Measure ℝ) c,
    show (fun u : ℝ ↦ c + u) ⁻¹' Set.Ioi (c + a) = Set.Ioi a by ext u; simp] at h
  exact h.symm

private lemma setIntegral_comp_sub_left_Ioi (c a : ℝ) (φ : ℝ → ℝ) :
    ∫ u in Set.Ioi a, φ (c - u) = ∫ y in Set.Iio (c - a), φ y := by
  have hemb : MeasurableEmbedding (fun u : ℝ ↦ c - u) :=
    (Homeomorph.subLeft c).measurableEmbedding
  have h := hemb.setIntegral_map (μ := volume) φ (Set.Iio (c - a))
  have hpre : (fun u : ℝ ↦ c - u) ⁻¹' Set.Iio (c - a) = Set.Ioi a := by
    ext u; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]
    exact ⟨fun hu ↦ by linarith, fun hu ↦ by linarith⟩
  rw [Measure.map_sub_left_eq_self (volume : Measure ℝ) c, hpre] at h
  exact h.symm

/-- **Folded-density Gauss unimodal tail bound**: if `Y : Ω → ℝ` on a probability space has law
`volume.withDensity (fun y ↦ ENNReal.ofReal (f y))` with `Measurable f`, `0 ≤ f`, `MemLp Y 2 P`,
and `u ↦ f (c + u) + f (c - u)` antitone on `(0, ∞)`, then for every `0 < t`,
`P.real {ω | t < |Y ω - c|} ≤ (4 / 9) / t ^ 2 * ∫ ω, (Y ω - c) ^ 2 ∂P`. -/
theorem measureReal_abs_sub_gt_le_four_ninths_of_antitoneOn_folded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {f : ℝ → ℝ}
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) P)
    (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y) (hY_lp : MemLp Y 2 P) (c : ℝ)
    (h_anti : AntitoneOn (fun u ↦ f (c + u) + f (c - u)) (Set.Ioi 0)) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t < |Y ω - c|} ≤ (4 / 9) / t ^ 2 * ∫ ω, (Y ω - c) ^ 2 ∂P := by
  let ν : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (f y)
  let _ : IsProbabilityMeasure ν := hY.isProbabilityMeasure_iff.mp inferInstance
  have hf_int : Integrable f volume :=
    TauCeti.Probability.integrable_of_eq_withDensity rfl hf_meas.aemeasurable
      (ae_of_all _ hf_nonneg)
  have hν_lp : MemLp id 2 ν := by
    dsimp [ν]; rwa [← hY.map_eq, memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable]
  have hg_int : Integrable (fun y : ℝ ↦ (y - c) ^ 2 * f y) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      (TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas.aemeasurable
        (ae_of_all _ hf_nonneg) (g := fun y ↦ (y - c) ^ 2)).mp
          ((hν_lp.sub (memLp_const c)).integrable_sq)
  let h : ℝ → ℝ := fun u ↦ f (c + u) + f (c - u)
  have hh_int : Integrable h volume := (hf_int.comp_add_left c).add (hf_int.comp_sub_left c)
  have hh_sq_eq : (fun u : ℝ ↦ u ^ 2 * h u) =
      fun u ↦ ((c + u) - c) ^ 2 * f (c + u) + ((c - u) - c) ^ 2 * f (c - u) :=
    funext fun u ↦ by dsimp [h]; ring
  have hh_sq_int : Integrable (fun u : ℝ ↦ u ^ 2 * h u) volume := by
    rw [hh_sq_eq]; exact (hg_int.comp_add_left c).add (hg_int.comp_sub_left c)
  have hgauss := setIntegral_Ioi_le_four_ninths_of_antitoneOn
    (fun u _ ↦ add_nonneg (hf_nonneg _) (hf_nonneg _)) h_anti hh_int.integrableOn
    hh_sq_int.integrableOn ht
  have hlhs : P.real {ω | t < |Y ω - c|} = ∫ u in Set.Ioi t, h u := by
    have hset_eq : {y : ℝ | t < |y - c|} = Set.Iio (c - t) ∪ Set.Ioi (c + t) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith)),
        fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith))⟩
    have hmeas_abs : MeasurableSet {y : ℝ | t < |y - c|} :=
      hset_eq ▸ measurableSet_Iio.union measurableSet_Ioi
    have hdisj : Disjoint (Set.Iio (c - t)) (Set.Ioi (c + t)) :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
        simp only [Set.mem_Iio, Set.mem_Ioi] at hy1 hy2; linarith
    rw [hY.measureReal_eq hmeas_abs,
      TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hf_nonneg) hmeas_abs
        hf_meas.aemeasurable.restrict,
      hset_eq, setIntegral_union hdisj measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn]
    dsimp [h]
    rw [integral_add (hf_int.comp_add_left c).integrableOn (hf_int.comp_sub_left c).integrableOn,
      setIntegral_comp_add_left_Ioi, setIntegral_comp_sub_left_Ioi, add_comm]
  have hrhs : ∫ ω, (Y ω - c) ^ 2 ∂P = ∫ u in Set.Ioi 0, u ^ 2 * h u := by
    have hcomp := hY.integral_comp (f := fun y : ℝ ↦ (y - c) ^ 2) (by fun_prop)
    simp only [Function.comp_apply] at hcomp
    rw [hcomp,
      TauCeti.Probability.integral_withDensity_ofReal hf_meas.aemeasurable (ae_of_all _ hf_nonneg)]
    simp only [smul_eq_mul]
    rw [show (∫ y, f y * (y - c) ^ 2) = ∫ y, (y - c) ^ 2 * f y by congr 1; funext y; ring,
      hh_sq_eq,
      integral_add (hg_int.comp_add_left c).integrableOn (hg_int.comp_sub_left c).integrableOn,
      setIntegral_comp_add_left_Ioi c 0 (fun y ↦ (y - c) ^ 2 * f y),
      setIntegral_comp_sub_left_Ioi c 0 (fun y ↦ (y - c) ^ 2 * f y),
      add_zero, sub_zero, ← integral_Iic_eq_integral_Iio, add_comm,
      ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hg_int.integrableOn
        hg_int.integrableOn,
      Set.Iic_union_Ioi, Measure.restrict_univ]
  rwa [← hlhs, ← hrhs] at hgauss

/-- Under a Lebesgue `withDensity` law, strict and weak two-sided deviation probabilities coincide:
`P.real {ω | t ≤ |Y ω - c|} = P.real {ω | t < |Y ω - c|}`. -/
theorem measureReal_abs_sub_ge_eq_gt_of_hasLaw_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {f : ℝ → ℝ≥0∞}
    (hY : HasLaw Y (volume.withDensity f) P) (c t : ℝ) :
    P.real {ω | t ≤ |Y ω - c|} = P.real {ω | t < |Y ω - c|} := by
  let ν : Measure ℝ := volume.withDensity f
  let _ : IsProbabilityMeasure ν := hY.isProbabilityMeasure_iff.mp inferInstance
  let _ : NullSingletonClass ν := inferInstance
  have hm_ge : MeasurableSet {y : ℝ | t ≤ |y - c|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hm_gt : MeasurableSet {y : ℝ | t < |y - c|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [hY.measureReal_eq hm_ge, hY.measureReal_eq hm_gt]
  refine measureReal_congr ?_
  have hne1 : ∀ᵐ y ∂ν, y ≠ c + t := ν.ae_ne (c + t)
  have hne2 : ∀ᵐ y ∂ν, y ≠ c - t := ν.ae_ne (c - t)
  filter_upwards [hne1, hne2] with y hy1 hy2
  refine ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_, le_of_lt⟩
  rcases abs_cases (y - c) with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hy1 (by linarith)
  · exact hy2 (by linarith)

/-- **Variance specialization of Gauss's folded-density tail bound**: under the hypotheses of
`measureReal_abs_sub_gt_le_four_ninths_of_antitoneOn_folded`, if
`(∫ ω, Y ω ∂P - c) ^ 2 ≤ (5 / 4) * Var[Y; P]`, then
`P.real {ω | t < |Y ω - c|} ≤ Var[Y; P] / t ^ 2` for every `0 < t`. -/
theorem measureReal_abs_sub_gt_le_variance_div_sq_of_antitoneOn_folded {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {f : ℝ → ℝ}
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) P)
    (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y) (hY_lp : MemLp Y 2 P) (c : ℝ)
    (h_anti : AntitoneOn (fun u ↦ f (c + u) + f (c - u)) (Set.Ioi 0))
    (hbias : (∫ ω, Y ω ∂P - c) ^ 2 ≤ (5 / 4) * Var[Y; P]) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t < |Y ω - c|} ≤ Var[Y; P] / t ^ 2 := by
  have hgauss := measureReal_abs_sub_gt_le_four_ninths_of_antitoneOn_folded
    hY hf_meas hf_nonneg hY_lp c h_anti ht
  have hvar : Var[fun ω ↦ Y ω - c; P] = Var[Y; P] :=
    variance_sub_const hY_lp.aestronglyMeasurable c
  have hsub := variance_eq_sub (X := fun ω ↦ Y ω - c) (hY_lp.sub (memLp_const c))
  simp only [Pi.pow_apply] at hsub
  have hmean : ∫ ω, (Y ω - c) ∂P = (∫ ω, Y ω ∂P) - c := by
    rw [integral_sub (hY_lp.integrable one_le_two) (integrable_const c), integral_const,
      probReal_univ, one_smul]
  rw [hvar, hmean] at hsub
  have hsec : ∫ ω, (Y ω - c) ^ 2 ∂P ≤ (9 / 4) * Var[Y; P] := by linarith
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht
  calc
    P.real {ω | t < |Y ω - c|} ≤ (4 / 9) / t ^ 2 * ((9 / 4) * Var[Y; P]) :=
      hgauss.trans (mul_le_mul_of_nonneg_left hsec (by positivity))
    _ = Var[Y; P] / t ^ 2 := by field_simp [ht2_pos.ne']

/-- **Active non-vacuity witness on `paretoMeasure 1 2`**: there exists a probability measure `P`
on `ℕ → ℝ` under which the coordinate projections are i.i.d. `paretoMeasure 1 2` and the two-sample
order-statistic log-ratio `Real.log (X_{(2, 2)} / X_{(1, 2)})` has exact law `expMeasure 2`, mean
`1 / 2`, variance `1 / 4`, and Gauss tail bound `P.real {ω | t < |...| } ≤ 2 / (9 * t ^ 2)`. -/
theorem exists_iid_paretoMeasure_one_two_log_ratio_gauss_bound :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
      iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) P ∧
      (∀ k, HasLaw (fun ω : ℕ → ℝ ↦ ω k) (paretoMeasure 1 2) P) ∧
      HasLaw (fun ω : ℕ → ℝ ↦ Real.log (seqOrderStatistic ω 2 2 / seqOrderStatistic ω 2 1))
        (expMeasure 2) P ∧
      (∫ ω, Real.log (seqOrderStatistic ω 2 2 / seqOrderStatistic ω 2 1) ∂P = 1 / 2) ∧
      (Var[fun ω ↦ Real.log (seqOrderStatistic ω 2 2 / seqOrderStatistic ω 2 1); P] = 1 / 4) ∧
      ∀ {t : ℝ}, 0 < t →
        P.real {ω | t < |Real.log (seqOrderStatistic ω 2 2 / seqOrderStatistic ω 2 1)|} ≤
          2 / (9 * t ^ 2) := by
  let _ := isProbabilityMeasure_paretoMeasure (t := 1) (r := 2) one_pos two_pos
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ paretoMeasure 1 2
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  let Y : (ℕ → ℝ) → ℝ := fun ω ↦ Real.log (seqOrderStatistic ω 2 2 / seqOrderStatistic ω 2 1)
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ paretoMeasure 1 2) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ measurable_id
  have hlaw : ∀ k, HasLaw (X k) (paretoMeasure 1 2) P :=
    fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ paretoMeasure 1 2) k).hasLaw
  have hY_ord : HasLaw Y ((Measure.pi fun _ : Fin (2 - 1) ↦ expMeasure 2).map
      (TauCeti.orderStatistic ⟨2 - 1 - 1, by omega⟩)) P :=
    hasLaw_log_div_seqOrderStatistic_paretoMeasure one_pos two_pos hindep hlaw
      (le_refl 1) (by omega : 1 < 2) (le_refl 2)
  have hY_exp : HasLaw Y (expMeasure 2) P := by
    have hm : (Measure.pi fun _ : Fin (2 - 1) ↦ expMeasure 2).map
        (TauCeti.orderStatistic ⟨2 - 1 - 1, by omega⟩) = expMeasure 2 := by
      simpa using map_orderStatistic_zero_pi_expMeasure two_pos (by omega : 0 < 2 - 1)
    rwa [hm] at hY_ord
  have hmean : ∫ ω, Y ω ∂P = 1 / 2 := by
    rw [hY_exp.integral_eq, TauCeti.Probability.integral_id_expMeasure two_pos]; norm_num
  have hvar : Var[Y; P] = 1 / 4 := by
    rw [hY_exp.variance_eq, TauCeti.Probability.variance_id_expMeasure two_pos]; norm_num
  refine ⟨P, inferInstance, hindep, hlaw, hY_exp, hmean, hvar, fun {t} ht ↦ ?_⟩
  have hY_wd : HasLaw Y (volume.withDensity (expOrderStatPDF 2 1 1)) P :=
    hasLaw_log_div_seqOrderStatistic_paretoMeasure_withDensity one_pos two_pos hindep hlaw
      (le_refl 1) (by omega : 1 < 2) (le_refl 2)
  have hY_lp : MemLp Y 2 P :=
    memLp_log_div_seqOrderStatistic_paretoMeasure one_pos two_pos hindep hlaw
      (le_refl 1) (by omega : 1 < 2) (le_refl 2)
  have hanti : AntitoneOn
      (fun u ↦ expOrderStatPDFReal 2 1 1 (0 + u) + expOrderStatPDFReal 2 1 1 (0 - u))
      (Set.Ioi 0) := by
    intro u hu v hv huv; dsimp only
    have hu_neg : 0 - u ≤ 0 := by linarith [Set.mem_Ioi.mp hu]
    have hv_neg : 0 - v ≤ 0 := by linarith [Set.mem_Ioi.mp hv]
    rw [zero_add, zero_add, expOrderStatPDFReal_of_nonpos _ _ _ hu_neg,
      expOrderStatPDFReal_of_nonpos _ _ _ hv_neg, add_zero, add_zero,
      expOrderStatPDFReal_of_pos _ _ _ hu, expOrderStatPDFReal_of_pos _ _ _ hv]
    simp only [Nat.sub_self, zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      pow_zero, mul_one, div_one]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hgauss := measureReal_abs_sub_gt_le_four_ninths_of_antitoneOn_folded
    (f := expOrderStatPDFReal 2 1 1) hY_wd (measurable_expOrderStatPDFReal 2 1 1)
    (expOrderStatPDFReal_nonneg (by norm_num) 1 1) hY_lp 0 hanti ht
  have hsq : ∫ ω, Y ω ^ 2 ∂P = 1 / 2 := by
    have hsub := variance_eq_sub hY_lp
    simp only [Pi.pow_apply] at hsub; rw [hvar, hmean] at hsub; norm_num at hsub; linarith
  simpa only [sub_zero, hsq, show (4 / 9 : ℝ) / t ^ 2 * (1 / 2) = 2 / (9 * t ^ 2) by ring] using
    hgauss

end GaussUnimodal

end PaperLib.ProbabilityTheory
