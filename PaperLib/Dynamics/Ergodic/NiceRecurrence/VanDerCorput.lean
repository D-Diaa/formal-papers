module

public import PaperLib.Dynamics.Ergodic.NiceRecurrence.Basic
public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import PaperLib.NumberTheory.Equidistribution.Polynomial
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Bochner.Herglotz

/-!
# Herglotz Spectral Measures, Van der Corput Sets, and Kamae–Mendès France Criteria

This module develops the spectral-measure machinery connecting positive-definite sequences on
`ℤ`, Koopman correlation measures of measure-preserving systems, sets of measurable recurrence
(`PaperLib.MeasureTheory.IsRecurrenceSet`), van der Corput differencing sets
(`PaperLib.Dynamics.IsVanDerCorputSet`), and the Kamae–Mendès France criteria:

1. **Herglotz measures on `[0, 1)`**: pushing `TauCeti.exists_isFiniteMeasure_integral_zpow_eq`
   forward from `Circle` to `[0, 1)` along `z ↦ Int.fract (Complex.arg (z : ℂ) / (2 * Real.pi))`.
2. **Koopman–Herglotz spectral correlation theorem**: associating to every `f ∈ L²(μ)` on a
   probability-preserving system `(X, μ, T)` a finite Borel measure `ρ` supported on `[0, 1)` whose
   Fourier moments equal `∫ f(x) f(T^[n] x) dμ` and satisfying `(∫ f dμ)^2 ≤ ρ({0})`.
3. **Furstenberg's 4-part rational/irrational measure-splitting lemma**: showing `ρ({0}) = 0` when
   `∫ e(hθ) dρ = 0` for positive `h ∈ H` and `H` supports averages along multiples of every
   `m ≥ 1` tending to `0` at every irrational angle.
4. **Ergodic Koopman recurrence & `IsRecurrenceSet`**: deducing positive correlations for
   nonnegative non-a.e.-zero `L²` observables and `PaperLib.MeasureTheory.IsRecurrenceSet` from the
   exponential-average criterion.
5. **Van der Corput sets & Kamae–Mendès France criterion**: defining
   `PaperLib.Dynamics.IsVanDerCorputSet`, proving both the general exponential-average criterion and
   the factorial-subsequence equidistribution criterion of Kamae–Mendès France, together with
   positive (`Set.Ioi 0`, `{n | m ∣ n}`) and negative (`{n | Odd n}`) benchmark witnesses.

## Main definitions

- `PaperLib.Dynamics.IsVanDerCorputSet`: sets of differences forcing equidistribution modulo `1`.

## Main results

- `PaperLib.MeasureTheory.exists_isFiniteMeasure_Ico_integral_stdExp_eq`: Herglotz representation
  on `[0, 1)` for positive-definite sequences on `ℤ`.
- `PaperLib.MeasureTheory.MeasurePreserving.sq_integral_le_measureReal_singleton_zero`,
  `PaperLib.MeasureTheory.MeasurePreserving.exists_herglotz_correlation`,
  `PaperLib.MeasureTheory.MeasurePreserving.pos_herglotz_zero_of_nonneg`: Koopman–Herglotz
  spectral correlation theorem and positivity of the atomic mass at `0` for nonnegative
  observables.
- `PaperLib.MeasureTheory.herglotz_zero_eq_zero_of_mod_avg_tendsto_zero`: Furstenberg 4-part
  measure splitting forcing `ρ.real {0} = 0`.
- `PaperLib.MeasureTheory.MeasurePreserving.exists_mem_integral_mul_comp_pos`,
  `PaperLib.MeasureTheory.MeasurePreserving.exists_mem_integral_mul_comp_pos_of_memLp_top`,
  `PaperLib.MeasureTheory.isRecurrenceSet_of_forall_mod_avg_tendsto_zero`: Koopman correlation and
  recurrence-set criteria.
- `PaperLib.Dynamics.isVanDerCorputSet_def`, `PaperLib.Dynamics.isVanDerCorputSet_iff`,
  `PaperLib.Dynamics.IsVanDerCorputSet.mono`, `PaperLib.Dynamics.isVanDerCorputSet_diff_zero_iff`,
  `PaperLib.Dynamics.not_isVanDerCorputSet_empty`, `PaperLib.Dynamics.IsVanDerCorputSet.nonempty`,
  `PaperLib.Dynamics.isVanDerCorputSet_of_forall_mod_avg_tendsto_zero`,
  `PaperLib.Dynamics.isVanDerCorputSet_of_frequently_factorial_equidistributed`,
  `PaperLib.Dynamics.isVanDerCorputSet_Ioi_zero`, `PaperLib.Dynamics.isVanDerCorputSet_setOf_dvd`,
  `PaperLib.Dynamics.not_isVanDerCorputSet_setOf_odd`: van der Corput sets, Kamae–Mendès France
  criteria, and benchmark witnesses.

## References

- T. Kamae and M. Mendès France, *Van der Corput's difference theorem*, Israel J. Math. **31**
  (1978), no. 3–4, 335–342, doi:10.1007/bf02761498.
- V. Bergelson and E. Lesigne, *Van der Corput sets in $\mathbb{Z}^d$*, Colloq. Math. **110**
  (2008), no. 1, 1–49, doi:10.4064/cm110-1-1.
- W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, ISBN 0-07-100276-6.
- Y. Katznelson, *An Introduction to Harmonic Analysis*, Cambridge University Press, 2004,
  doi:10.1017/cbo9781139165372.
- S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, Cambridge University
  Press, 1991, doi:10.1017/cbo9780511661976.
-/

public section

open Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder ENNReal Topology

/-! ### 1. Herglotz measures on `[0, 1)` for positive-definite sequences on `ℤ` -/

namespace PaperLib.MeasureTheory

private noncomputable def circleToIco (z : Circle) : ℝ :=
  Int.fract (Complex.arg (z : ℂ) / (2 * Real.pi))

private lemma measurable_complex_arg : Measurable Complex.arg := by
  have heq : Complex.arg = fun x : ℂ ↦
      if 0 ≤ x.re then Real.arcsin (x.im / ‖x‖)
      else if 0 ≤ x.im then Real.arcsin ((-x).im / ‖x‖) + Real.pi
      else Real.arcsin ((-x).im / ‖x‖) - Real.pi := by
    ext x; exact Complex.arg.eq_def x
  rw [heq]
  have h1 : Measurable fun x : ℂ ↦ Real.arcsin (x.im / ‖x‖) :=
    Real.continuous_arcsin.measurable.comp
      (Complex.continuous_im.measurable.div continuous_norm.measurable)
  have h2 : Measurable fun x : ℂ ↦ Real.arcsin ((-x).im / ‖x‖) + Real.pi :=
    (Real.continuous_arcsin.measurable.comp
      ((Complex.continuous_im.comp continuous_neg).measurable.div
        continuous_norm.measurable)).add_const Real.pi
  have h3 : Measurable fun x : ℂ ↦ Real.arcsin ((-x).im / ‖x‖) - Real.pi :=
    (Real.continuous_arcsin.measurable.comp
      ((Complex.continuous_im.comp continuous_neg).measurable.div
        continuous_norm.measurable)).sub_const Real.pi
  exact Measurable.ite (measurableSet_le measurable_const Complex.continuous_re.measurable) h1
    (Measurable.ite (measurableSet_le measurable_const Complex.continuous_im.measurable) h2 h3)

private lemma measurable_circleToIco : Measurable circleToIco :=
  measurable_fract.comp
    ((measurable_complex_arg.comp continuous_subtype_val.measurable).div_const (2 * Real.pi))

private lemma stdExp_int_mul_circleToIco (n : ℤ) (z : Circle) :
    CircleMethod.stdExp ((n : ℝ) * circleToIco z) = (z : ℂ) ^ n := by
  have h1 : CircleMethod.stdExp (circleToIco z) = (z : ℂ) := by
    dsimp only [circleToIco]
    rw [CircleMethod.stdExp_fract, CircleMethod.stdExp_def]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have harg : 2 * Real.pi * Complex.I * ((Complex.arg (z : ℂ) / (2 * Real.pi) : ℝ) : ℂ) =
        (Complex.arg (z : ℂ) : ℂ) * Complex.I := by push_cast; field_simp
    rw [harg]
    have hnorm : ‖(z : ℂ)‖ = 1 := by simp
    have hz := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rwa [hnorm, Complex.ofReal_one, one_mul] at hz
  rw [CircleMethod.stdExp_int_mul, h1]

/-- **Herglotz's theorem on `[0, 1)`**: every subtraction-positive-definite sequence `φ : ℤ → ℂ`
is the Fourier moment sequence `φ n = ∫ θ, CircleMethod.stdExp ((n : ℝ) * θ) ∂ρ` of a finite
Borel measure `ρ` on `ℝ` supported on `Set.Ico (0 : ℝ) 1`. -/
theorem exists_isFiniteMeasure_Ico_integral_stdExp_eq
    {φ : ℤ → ℂ} (hφ : TauCeti.IsPositiveDefiniteSub φ) :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ (Set.Ico (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ n : ℤ, φ n = ∫ θ, CircleMethod.stdExp ((n : ℝ) * θ) ∂ρ := by
  obtain ⟨σ, hσ_fin, hσ_mom⟩ := TauCeti.exists_isFiniteMeasure_integral_zpow_eq φ hφ
  let ρ : Measure ℝ := Measure.map circleToIco σ
  have hρ_supp : ρ (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply measurable_circleToIco measurableSet_Ico.compl]
    have hempty : circleToIco ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ = ∅ := by
      ext z; simp [circleToIco, Int.fract_nonneg, Int.fract_lt_one]
    rw [hempty, measure_empty]
  refine ⟨ρ, Measure.isFiniteMeasure_map σ circleToIco, hρ_supp, fun n ↦ ?_⟩
  have hint_cont : Continuous fun θ : ℝ ↦ CircleMethod.stdExp ((n : ℝ) * θ) :=
    CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)
  rw [hσ_mom n, integral_map measurable_circleToIco.aemeasurable hint_cont.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ (stdExp_int_mul_circleToIco n z).symm)

end PaperLib.MeasureTheory

/-! ### 2. Koopman–Herglotz spectral correlation theorem -/

namespace PaperLib.MeasureTheory

private lemma integrable_stdExp_mul {ρ : Measure ℝ} (hρ_fin : IsFiniteMeasure ρ) (r : ℝ) :
    Integrable (fun θ : ℝ ↦ CircleMethod.stdExp (r * θ)) ρ :=
  (integrable_const (1 : ℝ)).mono'
    (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ (CircleMethod.norm_stdExp _).le)

private lemma norm_sq_complex_eq_re (w : ℂ) : ‖w‖ ^ 2 = (w * star w).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma integral_norm_avg_range_stdExp_sq_eq {ρ : Measure ℝ}
    (hρ_fin : IsFiniteMeasure ρ) (R : ℕ) :
    ∫ θ, ‖(R : ℂ)⁻¹ * ∑ r ∈ Finset.range R, CircleMethod.stdExp ((r : ℝ) * θ)‖ ^ 2 ∂ρ =
      (R : ℝ)⁻¹ ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
        (∫ θ, CircleMethod.stdExp (((r : ℤ) - s : ℤ) * θ) ∂ρ).re := by
  have hint : ∀ r s : ℕ, Integrable (fun θ : ℝ ↦
      CircleMethod.stdExp (((r : ℤ) - s : ℤ) * θ)) ρ := fun r s ↦ by
    simpa using integrable_stdExp_mul hρ_fin (((r : ℤ) - s : ℤ) : ℝ)
  have hint_prod_re : ∀ r s : ℕ, Integrable (fun θ : ℝ ↦
      (CircleMethod.stdExp ((r : ℝ) * θ) * star (CircleMethod.stdExp ((s : ℝ) * θ))).re) ρ := by
    intro r s
    have heq : (fun θ : ℝ ↦ (CircleMethod.stdExp ((r : ℝ) * θ) *
        star (CircleMethod.stdExp ((s : ℝ) * θ))).re) =
        fun θ : ℝ ↦ (CircleMethod.stdExp (((r : ℤ) - s : ℤ) * θ)).re := by
      ext θ; rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]; congr 2; push_cast; ring
    rw [heq]; exact Complex.reCLM.integrable_comp (hint r s)
  have hre_eq : ∀ r s : ℕ, (∫ θ, CircleMethod.stdExp (((r : ℤ) - s : ℤ) * θ) ∂ρ).re =
      ∫ θ, (CircleMethod.stdExp ((r : ℝ) * θ) *
        star (CircleMethod.stdExp ((s : ℝ) * θ))).re ∂ρ := fun r s ↦ by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint r s)]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [Complex.reCLM_apply, CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
    congr 2; push_cast; ring
  have hinner_prod_int : ∀ r ∈ Finset.range R, Integrable (fun θ : ℝ ↦
      ∑ s ∈ Finset.range R, (CircleMethod.stdExp ((r : ℝ) * θ) *
        star (CircleMethod.stdExp ((s : ℝ) * θ))).re) ρ :=
    fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint_prod_re r s
  simp_rw [hre_eq, ← integral_finsetSum _ fun s _ ↦ hint_prod_re _ s]
  rw [← integral_finsetSum _ hinner_prod_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, norm_sq_complex_eq_re,
    Finset.sum_mul, star_sum, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.mul_sum, Complex.re_sum]

private lemma tendsto_integral_norm_avg_range_stdExp_sq {ρ : Measure ℝ}
    (hρ_fin : IsFiniteMeasure ρ) (hρ_supp : ρ (Set.Ico (0 : ℝ) 1)ᶜ = 0) :
    Filter.Tendsto
      (fun R : ℕ ↦
        ∫ θ, ‖(R : ℂ)⁻¹ * ∑ r ∈ Finset.range R, CircleMethod.stdExp ((r : ℝ) * θ)‖ ^ 2 ∂ρ)
      Filter.atTop (nhds (ρ.real {0})) := by
  let F : ℕ → ℝ → ℝ := fun R θ ↦
    ‖(R : ℂ)⁻¹ * ∑ r ∈ Finset.range R, CircleMethod.stdExp ((r : ℝ) * θ)‖ ^ 2
  have hF_meas : ∀ R, AEStronglyMeasurable (F R) ρ := fun R ↦
    (by dsimp only [F]; fun_prop : Continuous (F R)).aestronglyMeasurable
  have hF_bound : ∀ R, ∀ᵐ θ ∂ρ, ‖F R θ‖ ≤ (1 : ℝ) := fun R ↦ Eventually.of_forall fun θ ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnorm1 : ‖(R : ℂ)⁻¹ * ∑ r ∈ Finset.range R, CircleMethod.stdExp ((r : ℝ) * θ)‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos R with rfl | hR
      · simp
      · rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (Nat.cast_pos.mpr hR),
          mul_one]
        exact (norm_sum_le _ _).trans_eq (by simp)
    nlinarith [norm_nonneg ((R : ℂ)⁻¹ * ∑ r ∈ Finset.range R, CircleMethod.stdExp ((r : ℝ) * θ))]
  have hlim_ae : ∀ᵐ θ ∂ρ, Filter.Tendsto (fun R ↦ F R θ) Filter.atTop
      (nhds (({0} : Set ℝ).indicator (1 : ℝ → ℝ) θ)) := by
    filter_upwards [ae_iff.mpr hρ_supp] with θ hθ
    rcases eq_or_ne θ 0 with rfl | hθ0
    · simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with R hR
      have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [F, mul_zero, CircleMethod.stdExp_zero, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_cancel₀ hR0,
        one_pow]
    · rw [Set.indicator_of_notMem hθ0]
      have hdist_pos : 0 < Real.distInt θ := by
        refine lt_of_le_of_ne (Real.distInt_nonneg θ) fun h0 ↦ ?_
        obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0.symm
        subst hm
        have : (0 : ℤ) ≤ m := by exact_mod_cast hθ.1
        have : m < 1 := by exact_mod_cast hθ.2
        have : m = 0 := by omega
        exact hθ0 (by simp [this])
      have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one θ
      have hne1 : CircleMethod.stdExp θ ≠ 1 := fun h1 ↦ by
        rw [h1, sub_self, norm_zero] at h4; linarith
      have hupper : Filter.Tendsto
          (fun R : ℕ ↦ (2 / ‖CircleMethod.stdExp θ - 1‖) ^ 2 * (1 / (R : ℝ)) ^ 2)
          Filter.atTop (nhds 0) := by
        have h1 := (tendsto_one_div_atTop_nhds_zero_nat.pow 2).const_mul
          ((2 / ‖CircleMethod.stdExp θ - 1‖) ^ 2)
        rw [zero_pow two_ne_zero, mul_zero] at h1; exact h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with R _
      have hgeom : ∑ r ∈ Finset.range R, CircleMethod.stdExp ((r : ℝ) * θ) =
          (CircleMethod.stdExp θ ^ R - 1) / (CircleMethod.stdExp θ - 1) := by
        simp_rw [CircleMethod.stdExp_nat_mul]; exact geom_sum_eq hne1 R
      have hnorm_geom : ‖∑ r ∈ Finset.range R, CircleMethod.stdExp ((r : ℝ) * θ)‖ ≤
          2 / ‖CircleMethod.stdExp θ - 1‖ := by
        rw [hgeom, norm_div]
        exact div_le_div_of_nonneg_right
          ((norm_sub_le _ _).trans (by norm_num [norm_pow])) (norm_nonneg _)
      have hnorm_F : ‖(R : ℂ)⁻¹ * ∑ r ∈ Finset.range R, CircleMethod.stdExp ((r : ℝ) * θ)‖ ≤
          (2 / ‖CircleMethod.stdExp θ - 1‖) * (1 / (R : ℝ)) := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc (R : ℝ)⁻¹ * ‖∑ r ∈ Finset.range R, CircleMethod.stdExp ((r : ℝ) * θ)‖
            ≤ (R : ℝ)⁻¹ * (2 / ‖CircleMethod.stdExp θ - 1‖) := by gcongr
          _ = (2 / ‖CircleMethod.stdExp θ - 1‖) * (1 / (R : ℝ)) := by ring
      calc F R θ ≤ ((2 / ‖CircleMethod.stdExp θ - 1‖) * (1 / (R : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_F 2
        _ = (2 / ‖CircleMethod.stdExp θ - 1‖) ^ 2 * (1 / (R : ℝ)) ^ 2 := by ring
  simpa only [integral_indicator_one (measurableSet_singleton (0 : ℝ))] using
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hF_meas (integrable_const 1) hF_bound hlim_ae

private lemma integral_mul_comp_iterate_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ}
    (hf : MemLp f 2 μ) (j k : ℕ) :
    ∫ x, f (T^[j] x) * f (T^[k] x) ∂μ = ∫ x, f x * f (T^[((j : ℤ) - k).natAbs] x) ∂μ := by
  have hf_meas : ∀ m : ℕ, AEStronglyMeasurable (fun x ↦ f (T^[m] x)) μ := fun m ↦
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (hT.iterate m).quasiMeasurePreserving
  rcases le_or_gt j k with hjk | hkj
  · have hnat : ((j : ℤ) - k).natAbs = k - j := by omega
    have heq : (fun x ↦ f (T^[j] x) * f (T^[k] x)) =
        fun x ↦ (fun y ↦ f y * f (T^[k - j] y)) (T^[j] x) := by
      ext x; conv_lhs => rw [show k = k - j + j from (Nat.sub_add_cancel hjk).symm,
        Function.iterate_add_apply]
    rw [hnat, heq]
    have hprod_meas : AEStronglyMeasurable (fun y ↦ f y * f (T^[k - j] y)) μ :=
      (hf_meas 0).mul (hf_meas (k - j))
    have hmap := integral_map (hT.iterate j).aemeasurable (by rwa [(hT.iterate j).map_eq])
    rw [(hT.iterate j).map_eq] at hmap; exact hmap.symm
  · have hnat : ((j : ℤ) - k).natAbs = j - k := by omega
    have heq : (fun x ↦ f (T^[j] x) * f (T^[k] x)) =
        fun x ↦ (fun y ↦ f y * f (T^[j - k] y)) (T^[k] x) := by
      ext x; conv_lhs => rw [show j = j - k + k from (Nat.sub_add_cancel hkj.le).symm,
        Function.iterate_add_apply, mul_comm]
    rw [hnat, heq]
    have hprod_meas : AEStronglyMeasurable (fun y ↦ f y * f (T^[j - k] y)) μ :=
      (hf_meas 0).mul (hf_meas (j - k))
    have hmap := integral_map (hT.iterate k).aemeasurable (by rwa [(hT.iterate k).map_eq])
    rw [(hT.iterate k).map_eq] at hmap; exact hmap.symm

/-- For any probability-preserving system `(X, μ, T)`, real observable `f ∈ L²(μ)`, and finite
Borel measure `ρ` supported on `[0, 1)` whose Fourier moments match the autocorrelation
`∫ f(x) f(T^[n] x) dμ`, the squared mean `(∫ f dμ)^2` is bounded above by the point mass
`ρ.real {0}`. -/
theorem MeasurePreserving.sq_integral_le_measureReal_singleton_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : MemLp f 2 μ)
    {ρ : Measure ℝ} (hρ_fin : IsFiniteMeasure ρ) (hρ_supp : ρ (Set.Ico (0 : ℝ) 1)ᶜ = 0)
    (hρ_mom : ∀ n : ℕ,
      ((∫ x, f x * f (T^[n] x) ∂μ : ℝ) : ℂ) = ∫ θ, CircleMethod.stdExp ((n : ℝ) * θ) ∂ρ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ρ.real {0} := by
  have hf_k : ∀ k : ℕ, MemLp (fun x ↦ f (T^[k] x)) 2 μ := fun k ↦
    hf.comp_measurePreserving (hT.iterate k)
  have hf_k_int : ∀ k : ℕ, Integrable (fun x ↦ f (T^[k] x)) μ := fun k ↦
    (hf_k k).integrable one_le_two
  have hf_jk_int : ∀ j k : ℕ, Integrable (fun x ↦ f (T^[j] x) * f (T^[k] x)) μ := fun j k ↦
    MemLp.integrable_mul (hf_k j) (hf_k k)
  have hstep : ∀ R : ℕ, 1 ≤ R → (∫ x, f x ∂μ) ^ 2 ≤
      ∫ θ, ‖(R : ℂ)⁻¹ * ∑ r ∈ Finset.range R, CircleMethod.stdExp ((r : ℝ) * θ)‖ ^ 2 ∂ρ := by
    intro R hR
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
    let g : X → ℝ := fun x ↦ (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, f (T^[r] x)
    have hsum_Lp : MemLp (fun x ↦ ∑ r ∈ Finset.range R, f (T^[r] x)) 2 μ := by
      induction (Finset.range R) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have heq : (fun x ↦ ∑ r ∈ insert a s, f (T^[r] x)) =
            (fun x ↦ f (T^[a] x)) + fun x ↦ ∑ r ∈ s, f (T^[r] x) := by
          ext x; simp [Finset.sum_insert ha]
        rw [heq]; exact (hf_k a).add ih
    have hg_Lp : MemLp g 2 μ := hsum_Lp.const_smul (R : ℝ)⁻¹
    have hg_int : Integrable g μ := hg_Lp.integrable one_le_two
    have hg_sq_int : Integrable (fun x ↦ g x ^ 2) μ := by
      have heq : (fun x ↦ g x ^ 2) = g * g := by ext x; simp [sq]
      rw [heq]; exact MemLp.integrable_mul hg_Lp hg_Lp
    have hg_mean : ∫ x, g x ∂μ = ∫ x, f x ∂μ := by
      dsimp only [g]
      rw [integral_const_mul, integral_finsetSum _ fun r _ ↦ hf_k_int r]
      have hterm : ∀ r ∈ Finset.range R, ∫ x, f (T^[r] x) ∂μ = ∫ x, f x ∂μ := fun r _ ↦ by
        have hmap := integral_map (hT.iterate r).aemeasurable
          (by rw [(hT.iterate r).map_eq]; exact hf.aestronglyMeasurable)
        rw [(hT.iterate r).map_eq] at hmap; exact hmap.symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hRpos.ne']
    have hcs : (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
      set c := ∫ x, g x ∂μ
      have h0 : 0 ≤ ∫ x, (g x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have heq : (fun x ↦ (g x - c) ^ 2) = fun x ↦ g x ^ 2 - (2 * c * g x - c ^ 2) := by
        ext x; ring
      have hint1 : Integrable (fun x ↦ 2 * c * g x - c ^ 2) μ :=
        (hg_int.const_mul (2 * c)).sub (integrable_const _)
      rw [heq, integral_sub hg_sq_int hint1,
        integral_sub (hg_int.const_mul (2 * c)) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul] at h0
      nlinarith
    have hexpand_g : ∫ x, g x ^ 2 ∂μ = (R : ℝ)⁻¹ ^ 2 *
        ∑ j ∈ Finset.range R, ∑ k ∈ Finset.range R, ∫ x, f (T^[j] x) * f (T^[k] x) ∂μ := by
      have hfun : (fun x ↦ g x ^ 2) = fun x ↦ (R : ℝ)⁻¹ ^ 2 *
          ∑ j ∈ Finset.range R, ∑ k ∈ Finset.range R, f (T^[j] x) * f (T^[k] x) := by
        ext x; dsimp only [g]; rw [sq, mul_mul_mul_comm, ← sq, Finset.sum_mul_sum]
      rw [hfun, integral_const_mul, integral_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k _ ↦ hf_jk_int j k]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hf_jk_int j k
    have hterm_re : ∀ j k : ℕ, ∫ x, f (T^[j] x) * f (T^[k] x) ∂μ =
        (∫ θ, CircleMethod.stdExp (((j : ℤ) - k : ℤ) * θ) ∂ρ).re := fun j k ↦ by
      rw [integral_mul_comp_iterate_eq hT hf j k]
      have hmom := congrArg Complex.re (hρ_mom ((j : ℤ) - k).natAbs)
      rw [Complex.ofReal_re] at hmom
      rw [hmom, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (integrable_stdExp_mul hρ_fin _),
        ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (integrable_stdExp_mul hρ_fin _)]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only; rw [Complex.reCLM_apply, Complex.reCLM_apply]
      rcases le_or_gt k j with hkj | hjk
      · have hcast : (((j : ℤ) - k).natAbs : ℝ) = ((j : ℤ) - k : ℤ) := by
          have : ((j : ℤ) - k).natAbs = j - k := by omega
          rw [this, Nat.cast_sub hkj]; push_cast; rfl
        rw [hcast]
      · have hcast : (((j : ℤ) - k).natAbs : ℝ) = -(((j : ℤ) - k : ℤ) : ℝ) := by
          have : ((j : ℤ) - k).natAbs = k - j := by omega
          rw [this, Nat.cast_sub hjk.le]; push_cast; ring
        rw [hcast, neg_mul, ← CircleMethod.star_stdExp, Complex.star_def, Complex.conj_re]
    rw [← hg_mean]
    calc (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := hcs
      _ = (R : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range R, ∑ k ∈ Finset.range R,
            (∫ θ, CircleMethod.stdExp (((j : ℤ) - k : ℤ) * θ) ∂ρ).re := by
          rw [hexpand_g]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hterm_re j k
      _ = ∫ θ, ‖(R : ℂ)⁻¹ * ∑ r ∈ Finset.range R, CircleMethod.stdExp ((r : ℝ) * θ)‖ ^ 2 ∂ρ :=
          (integral_norm_avg_range_stdExp_sq_eq hρ_fin R).symm
  exact ge_of_tendsto (tendsto_integral_norm_avg_range_stdExp_sq hρ_fin hρ_supp)
    (Filter.eventually_atTop.mpr ⟨1, hstep⟩)

/-- **Koopman–Herglotz spectral correlation theorem**: for every probability-preserving system
`(X, μ, T)` and real observable `f ∈ L²(μ)`, there exists a finite Borel measure `ρ` on `ℝ`
supported on `[0, 1)` such that `∫ f(x) f(T^[n] x) dμ = ∫ e(nθ) dρ(θ)` for all `n : ℕ` and
`(∫ f dμ)^2 ≤ ρ.real {0}`. -/
theorem MeasurePreserving.exists_herglotz_correlation
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : MemLp f 2 μ) :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ (Set.Ico (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ n : ℕ,
        ((∫ x, f x * f (T^[n] x) ∂μ : ℝ) : ℂ) = ∫ θ, CircleMethod.stdExp ((n : ℝ) * θ) ∂ρ) ∧
      (∫ x, f x ∂μ) ^ 2 ≤ ρ.real {0} := by
  let φ : ℤ → ℂ := fun n ↦ ((∫ x, f x * f (T^[n.natAbs] x) ∂μ : ℝ) : ℂ)
  have hφ : TauCeti.IsPositiveDefiniteSub φ := by
    rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
    intro m c v
    let K : ℕ := ∑ i : Fin m, (v i).natAbs
    let w : Fin m → ℕ := fun i ↦ (v i + (K : ℤ)).toNat
    have hw_cast : ∀ i : Fin m, (w i : ℤ) = v i + (K : ℤ) := fun i ↦ by
      dsimp only [w]; refine Int.toNat_of_nonneg ?_
      have hi : (v i).natAbs ≤ K :=
        Finset.single_le_sum (f := fun j ↦ (v j).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    have hφ_eq : ∀ i j : Fin m,
        φ (v i - v j) = ((∫ x, f (T^[w i] x) * f (T^[w j] x) ∂μ : ℝ) : ℂ) := fun i j ↦ by
      rw [integral_mul_comp_iterate_eq hT hf (w i) (w j),
        show (w i : ℤ) - (w j : ℤ) = v i - v j by rw [hw_cast i, hw_cast j]; ring]
    have hf_k : ∀ k : ℕ, MemLp (fun x ↦ f (T^[k] x)) 2 μ := fun k ↦
      hf.comp_measurePreserving (hT.iterate k)
    have hf_jk_int : ∀ i j : Fin m, Integrable (fun x ↦ c i * star (c j) *
        ((f (T^[w i] x) : ℂ) * (f (T^[w j] x) : ℂ))) μ := fun i j ↦ by
      have hintR : Integrable (fun x ↦ f (T^[w i] x) * f (T^[w j] x)) μ :=
        MemLp.integrable_mul (hf_k (w i)) (hf_k (w j))
      convert hintR.ofReal.const_mul (c i * star (c j)) using 2 with x; push_cast; rfl
    let S : X → ℂ := fun x ↦ ∑ i : Fin m, c i * (f (T^[w i] x) : ℂ)
    have hS_normSq : (fun x ↦ (Complex.normSq (S x) : ℂ)) = fun x ↦
        ∑ i : Fin m, ∑ j : Fin m, c i * star (c j) *
          ((f (T^[w i] x) : ℂ) * (f (T^[w j] x) : ℂ)) := by
      ext x
      rw [Complex.normSq_eq_conj_mul_self, mul_comm, ← Complex.star_def]
      dsimp only [S]; rw [Finset.sum_mul, star_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    have hsum_eq : ∑ i : Fin m, ∑ j : Fin m, c i * star (c j) * φ (v i - v j) =
        ((∫ x, Complex.normSq (S x) ∂μ : ℝ) : ℂ) := by
      have hterm : ∀ i j : Fin m, c i * star (c j) * φ (v i - v j) =
          ∫ x, c i * star (c j) * ((f (T^[w i] x) : ℂ) * (f (T^[w j] x) : ℂ)) ∂μ := by
        intro i j; rw [hφ_eq i j, integral_const_mul]; congr 1
        simp_rw [← Complex.ofReal_mul]; exact integral_ofReal.symm
      simp_rw [hterm]
      calc ∑ i : Fin m, ∑ j : Fin m,
              ∫ x, c i * star (c j) * ((f (T^[w i] x) : ℂ) * (f (T^[w j] x) : ℂ)) ∂μ
          = ∑ i : Fin m, ∫ x, ∑ j : Fin m,
              c i * star (c j) * ((f (T^[w i] x) : ℂ) * (f (T^[w j] x) : ℂ)) ∂μ :=
            Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hf_jk_int i j).symm
        _ = ∫ x, ∑ i : Fin m, ∑ j : Fin m,
              c i * star (c j) * ((f (T^[w i] x) : ℂ) * (f (T^[w j] x) : ℂ)) ∂μ :=
            (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf_jk_int i j).symm
        _ = ((∫ x, Complex.normSq (S x) ∂μ : ℝ) : ℂ) := by
            rw [← hS_normSq]; exact integral_ofReal
    simp only [← RCLike.star_def]
    rw [hsum_eq, Complex.zero_le_real]
    exact integral_nonneg fun x ↦ Complex.normSq_nonneg (S x)
  obtain ⟨ρ, hρ_fin, hρ_supp, hρ_momZ⟩ := exists_isFiniteMeasure_Ico_integral_stdExp_eq hφ
  have hρ_momN : ∀ n : ℕ,
      ((∫ x, f x * f (T^[n] x) ∂μ : ℝ) : ℂ) = ∫ θ, CircleMethod.stdExp ((n : ℝ) * θ) ∂ρ := by
    intro n; simpa only [φ, Int.natAbs_natCast, Int.cast_natCast] using hρ_momZ (n : ℤ)
  exact ⟨ρ, hρ_fin, hρ_supp, hρ_momN,
    MeasurePreserving.sq_integral_le_measureReal_singleton_zero hT hf hρ_fin hρ_supp hρ_momN⟩

/-- Corollary of Koopman–Herglotz correlation: if `f ∈ L²(μ)` is `μ`-a.e. nonnegative and not
`μ`-a.e. zero, then `0 < ∫ x, f x ∂μ` and hence the correlation measure `ρ` satisfies
`0 < ρ.real {0}`. -/
theorem MeasurePreserving.pos_herglotz_zero_of_nonneg
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : MemLp f 2 μ)
    (hf_nonneg : 0 ≤ᵐ[μ] f) (hf_ne : ¬ f =ᵐ[μ] 0) :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ (Set.Ico (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ n : ℕ,
        ((∫ x, f x * f (T^[n] x) ∂μ : ℝ) : ℂ) = ∫ θ, CircleMethod.stdExp ((n : ℝ) * θ) ∂ρ) ∧
      0 < ρ.real {0} := by
  obtain ⟨ρ, hρ_fin, hρ_supp, hρ_mom, hmean_le⟩ :=
    MeasurePreserving.exists_herglotz_correlation hT hf
  have hint_pos : 0 < ∫ x, f x ∂μ := lt_of_le_of_ne (integral_nonneg_of_ae hf_nonneg) fun h0 ↦
    hf_ne ((integral_eq_zero_iff_of_nonneg_ae hf_nonneg (hf.integrable one_le_two)).mp h0.symm)
  exact ⟨ρ, hρ_fin, hρ_supp, hρ_mom, lt_of_lt_of_le (sq_pos_of_pos hint_pos) hmean_le⟩

/-! ### 3. Furstenberg's 4-part rational/irrational measure-splitting lemma -/

private lemma exists_finset_rat_Ioo_measureReal_sdiff_lt {ρ : Measure ℝ}
    (hρ_fin : IsFiniteMeasure ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℚ, (∀ q ∈ S, 0 < q ∧ q < 1) ∧
      ρ.real ((Set.Ioo (0 : ℝ) 1 ∩ Set.range (Rat.cast : ℚ → ℝ)) \
        ((S.image (Rat.cast : ℚ → ℝ) : Finset ℝ) : Set ℝ)) < ε := by
  let Q01 : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ Set.range (Rat.cast : ℚ → ℝ)
  obtain ⟨u, hu⟩ := exists_surjective_nat ℚ
  let P : ℕ → Finset ℚ := fun n ↦ ((Finset.range n).image u).filter fun q ↦ 0 < q ∧ q < 1
  let U : ℕ → Set ℝ := fun n ↦ ((P n).image (Rat.cast : ℚ → ℝ) : Finset ℝ)
  have hP_mem : ∀ n q, q ∈ P n ↔ (∃ k < n, u k = q) ∧ 0 < q ∧ q < 1 := fun n q ↦ by simp [P]
  have hU_mem : ∀ n x, x ∈ U n ↔ ∃ q ∈ P n, (q : ℝ) = x := fun n x ↦ by simp [U]
  have hU_mono : Monotone U := fun a b hab x hx ↦ by
    rw [hU_mem] at hx ⊢; rcases hx with ⟨q, hq, rfl⟩; rw [hP_mem] at hq
    exact ⟨q, (hP_mem b q).mpr ⟨⟨hq.1.choose, hq.1.choose_spec.1.trans_le hab,
      hq.1.choose_spec.2⟩, hq.2⟩, rfl⟩
  have hU_union : (⋃ n : ℕ, U n) = Q01 := by
    ext x; rw [Set.mem_iUnion]; simp only [Q01, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_range]
    constructor
    · rintro ⟨n, hx⟩; rcases (hU_mem n x).mp hx with ⟨q, hq, rfl⟩
      have hq' := (hP_mem n q).mp hq
      exact ⟨⟨by exact_mod_cast hq'.2.1, by exact_mod_cast hq'.2.2⟩, q, rfl⟩
    · rintro ⟨⟨hx0, hx1⟩, q, rfl⟩; obtain ⟨k, rfl⟩ := hu q
      exact ⟨k + 1, (hU_mem (k + 1) (u k : ℝ)).mpr ⟨u k, (hP_mem (k + 1) (u k)).mpr
        ⟨⟨k, Nat.lt_succ_self k, rfl⟩, by exact_mod_cast hx0, by exact_mod_cast hx1⟩, rfl⟩⟩
  have hU_sub : ∀ n : ℕ, U n ⊆ Q01 := fun n ↦ hU_union ▸ Set.subset_iUnion U n
  have hlim_U : Filter.Tendsto (fun n ↦ ρ (U n)) Filter.atTop (nhds (ρ Q01)) := by
    rw [← hU_union]; exact tendsto_measure_iUnion_atTop hU_mono
  have hlim_U_real : Filter.Tendsto (fun n ↦ ρ.real (U n)) Filter.atTop (nhds (ρ.real Q01)) :=
    (ENNReal.tendsto_toReal (measure_ne_top ρ Q01)).comp hlim_U
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hlim_U_real ε hε
  refine ⟨P n₀, fun q hq ↦ ((hP_mem n₀ q).mp hq).2, ?_⟩
  have hsub : ρ.real (Q01 \ U n₀) = ρ.real Q01 - ρ.real (U n₀) :=
    measureReal_sdiff (hU_sub n₀) (Finset.measurableSet _) (measure_ne_top ρ Q01)
  have hdist := hn₀ n₀ le_rfl; rw [Real.dist_eq, abs_sub_comm] at hdist
  linarith [(abs_lt.mp hdist).2]

/-- **4-part rational/irrational measure-splitting lemma**: if `ρ` is a finite Borel measure
supported on `[0, 1)`, `∫ e(hθ) dρ = 0` for all positive `h ∈ H`, and for every `m ≥ 1` there
exist nonempty `Finset ℕ` subsets `F N ⊆ {h ∈ H | 0 < h ∧ m ∣ h}` whose exponential averages tend
to `0` at every irrational angle, then `ρ.real {0} = 0`. -/
theorem herglotz_zero_eq_zero_of_mod_avg_tendsto_zero
    {ρ : Measure ℝ} (hρ_fin : IsFiniteMeasure ρ) (hρ_supp : ρ (Set.Ico (0 : ℝ) 1)ᶜ = 0)
    {H : Set ℕ}
    (hH_zero : ∀ h ∈ H, 0 < h → ∫ θ, CircleMethod.stdExp ((h : ℝ) * θ) ∂ρ = 0)
    (hH_avg : ∀ m : ℕ, 1 ≤ m →
      ∃ F : ℕ → Finset ℕ,
        (∀ N, (F N).Nonempty) ∧
        (∀ N, ∀ h ∈ F N, h ∈ H ∧ 0 < h ∧ m ∣ h) ∧
        (∀ θ : ℝ, Irrational θ →
          Filter.Tendsto
            (fun N ↦ ((F N).card : ℂ)⁻¹ * ∑ h ∈ F N, CircleMethod.stdExp ((h : ℝ) * θ))
            Filter.atTop (nhds 0))) :
    ρ.real {0} = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
  rw [zero_add]
  let Q01 : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ Set.range (Rat.cast : ℚ → ℝ)
  have hQ01_meas : MeasurableSet Q01 :=
    measurableSet_Ioo.inter (Set.countable_range (Rat.cast : ℚ → ℝ)).measurableSet
  obtain ⟨S_rat, hS_mem, hQ_tail⟩ :=
    exists_finset_rat_Ioo_measureReal_sdiff_lt hρ_fin (half_pos hε)
  let m : ℕ := S_rat.lcm Rat.den
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by
    rw [Finset.lcm_eq_zero_iff] at hm0; rcases hm0 with ⟨q, _, hq0⟩; exact q.pos.ne' hq0
  obtain ⟨F, hF_ne, hF_mem, hF_lim⟩ := hH_avg m hm_pos
  let K : ℕ → ℝ → ℂ := fun N θ ↦
    ((F N).card : ℂ)⁻¹ * ∑ h ∈ F N, CircleMethod.stdExp ((h : ℝ) * θ)
  have hK_int : ∀ N, Integrable (K N) ρ := fun N ↦ by
    dsimp only [K]
    exact (integrable_finsetSum (F N) fun h _ ↦ integrable_stdExp_mul hρ_fin (h : ℝ)).const_mul _
  have hK_norm : ∀ N θ, ‖K N θ‖ ≤ 1 := fun N θ ↦ by
    dsimp only [K]
    rw [norm_mul, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ (Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hF_ne N))), mul_one]
    exact (norm_sum_le _ _).trans_eq (by simp)
  have hK_avg_zero : ∀ N, ∫ θ, K N θ ∂ρ = 0 := fun N ↦ by
    dsimp only [K]
    rw [integral_const_mul, integral_finsetSum (F N)
      (f := fun h θ ↦ CircleMethod.stdExp ((h : ℝ) * θ))
      fun h _ ↦ integrable_stdExp_mul hρ_fin (h : ℝ)]
    rw [Finset.sum_eq_zero fun h hh ↦ hH_zero h (hF_mem N h hh).1 (hF_mem N h hh).2.1, mul_zero]
  let A₀ : Set ℝ := {0}
  let A₁ : Set ℝ := (S_rat.image (Rat.cast : ℚ → ℝ) : Finset ℝ)
  let A₂ : Set ℝ := Q01 \ A₁
  let A₃ : Set ℝ := Set.Ioo (0 : ℝ) 1 \ Q01
  have hA₁_sub : A₁ ⊆ Q01 := fun θ hθ ↦ by
    simp only [A₁, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hθ
    rcases hθ with ⟨q, hq, rfl⟩
    exact ⟨⟨by exact_mod_cast (hS_mem q hq).1, by exact_mod_cast (hS_mem q hq).2⟩, q, rfl⟩
  have hA₀_meas : MeasurableSet A₀ := measurableSet_singleton 0
  have hA₁_meas : MeasurableSet A₁ := Finset.measurableSet _
  have hA₂_meas : MeasurableSet A₂ := hQ01_meas.diff hA₁_meas
  have hA₃_meas : MeasurableSet A₃ := measurableSet_Ioo.diff hQ01_meas
  have hdisj_23 : Disjoint A₂ A₃ := Set.disjoint_left.mpr fun _ h2 h3 ↦ h3.2 h2.1
  have hdisj_123 : Disjoint A₁ (A₂ ∪ A₃) := Set.disjoint_left.mpr fun _ hx h23 ↦
    h23.elim (fun h2 ↦ h2.2 hx) (fun h3 ↦ h3.2 (hA₁_sub hx))
  have hdisj_0123 : Disjoint A₀ (A₁ ∪ (A₂ ∪ A₃)) := Set.disjoint_left.mpr fun _ h0 h123 ↦ by
    rw [Set.mem_singleton_iff] at h0; subst h0
    rcases h123 with h1 | h2 | h3
    · exact (hA₁_sub h1).1.1.ne rfl
    · exact h2.1.1.1.ne rfl
    · exact h3.1.1.ne rfl
  have hunion : A₀ ∪ (A₁ ∪ (A₂ ∪ A₃)) = Set.Ico (0 : ℝ) 1 := by
    ext x
    simp only [A₀, A₂, A₃, Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ioo,
      Set.mem_Ico]
    refine ⟨?_, ?_⟩
    · rintro (rfl | hx1 | ⟨hx2, _⟩ | ⟨⟨hx30, hx31⟩, _⟩)
      · exact ⟨le_rfl, zero_lt_one⟩
      · exact ⟨(hA₁_sub hx1).1.1.le, (hA₁_sub hx1).1.2⟩
      · exact ⟨hx2.1.1.le, hx2.1.2⟩
      · exact ⟨hx30.le, hx31⟩
    · rintro ⟨hx0, hx1⟩
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · exact Or.inl rfl
      · by_cases hq : x ∈ Q01
        · by_cases ha1 : x ∈ A₁
          · exact Or.inr (Or.inl ha1)
          · exact Or.inr (Or.inr (Or.inl ⟨hq, ha1⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨hx_pos, hx1⟩, hq⟩))
  have hK_zero : ∀ N, K N 0 = 1 := fun N ↦ by
    have hcard : ((F N).card : ℂ) ≠ 0 :=
      (Nat.cast_ne_zero (R := ℂ)).mpr (Finset.Nonempty.card_pos (hF_ne N)).ne'
    simp [K, inv_mul_cancel₀ hcard]
  have hK_A₁ : ∀ N, ∀ θ ∈ A₁, K N θ = 1 := fun N θ hθ ↦ by
    simp only [A₁, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hθ
    rcases hθ with ⟨q, hq_mem, rfl⟩
    have hsum : ∑ h ∈ F N, CircleMethod.stdExp ((h : ℝ) * (q : ℝ)) = ((F N).card : ℂ) := by
      have hterm : ∀ h ∈ F N, CircleMethod.stdExp ((h : ℝ) * (q : ℝ)) = 1 := fun h hh ↦ by
        rcases (Finset.dvd_lcm hq_mem).trans (hF_mem N h hh).2.2 with ⟨t, rfl⟩
        have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
        have hmul : ((q.den * t : ℕ) : ℝ) * (q : ℝ) = ((t : ℤ) * q.num : ℤ) := by
          rw [Rat.cast_def]; push_cast; field_simp
        rw [hmul, CircleMethod.stdExp_intCast]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    dsimp only [K]
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos (hF_ne N)).ne')]
  have hsplit_eq : ∀ N, (0 : ℝ) = ρ.real A₀ + ρ.real A₁ +
      (∫ θ in A₂, K N θ ∂ρ).re + (∫ θ in A₃, K N θ ∂ρ).re := fun N ↦ by
    have hint := hK_int N
    have h0 : ∫ θ, K N θ ∂ρ = 0 := hK_avg_zero N
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hρ_supp)] at h0
    change ∫ θ in Set.Ico (0 : ℝ) 1, K N θ ∂ρ = 0 at h0
    rw [← hunion,
      setIntegral_union hdisj_0123 (hA₁_meas.union (hA₂_meas.union hA₃_meas))
        hint.integrableOn hint.integrableOn,
      setIntegral_union hdisj_123 (hA₂_meas.union hA₃_meas)
        hint.integrableOn hint.integrableOn,
      setIntegral_union hdisj_23 hA₃_meas hint.integrableOn hint.integrableOn] at h0
    have hA₀_int : ∫ θ in A₀, K N θ ∂ρ = (ρ.real A₀ : ℂ) := by
      have hcon : ∫ θ in A₀, K N θ ∂ρ = ∫ _ in A₀, (1 : ℂ) ∂ρ :=
        setIntegral_congr_fun hA₀_meas fun θ hθ ↦ by rw [Set.mem_singleton_iff.mp hθ, hK_zero N]
      rw [hcon, setIntegral_const, Complex.real_smul, mul_one]
    have hA₁_int : ∫ θ in A₁, K N θ ∂ρ = (ρ.real A₁ : ℂ) := by
      have hcon : ∫ θ in A₁, K N θ ∂ρ = ∫ _ in A₁, (1 : ℂ) ∂ρ :=
        setIntegral_congr_fun hA₁_meas fun θ hθ ↦ hK_A₁ N θ hθ
      rw [hcon, setIntegral_const, Complex.real_smul, mul_one]
    rw [hA₀_int, hA₁_int] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre; linarith
  have hA₂_bound : ∀ N, ‖∫ θ in A₂, K N θ ∂ρ‖ ≤ ρ.real A₂ := fun N ↦
    (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
      (Eventually.of_forall fun θ ↦ hK_norm N θ)).trans_eq (by simp [Measure.real])
  have hA₃_lim : Filter.Tendsto (fun N ↦ ‖∫ θ in A₃, K N θ ∂ρ‖) Filter.atTop (nhds 0) := by
    have hmeas : ∀ N, AEStronglyMeasurable (K N) (ρ.restrict A₃) := fun N ↦
      (hK_int N).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hlim_ae : ∀ᵐ θ ∂(ρ.restrict A₃),
        Filter.Tendsto (fun N ↦ K N θ) Filter.atTop (nhds (0 : ℂ)) :=
      ae_restrict_of_forall_mem hA₃_meas fun θ hθ ↦ hF_lim θ fun ⟨q, hq⟩ ↦ hθ.2 ⟨hθ.1, q, hq⟩
    have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hmeas (integrable_const 1) (fun N ↦ Eventually.of_forall fun θ ↦ hK_norm N θ) hlim_ae
    simp only [integral_zero] at hint_lim
    exact tendsto_zero_iff_norm_tendsto_zero.mp hint_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hA₃_lim (ε / 2) (half_pos hε)
  have hA₃_bound : ‖∫ θ in A₃, K N θ ∂ρ‖ < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
  have hre2 : -(∫ θ in A₂, K N θ ∂ρ).re ≤ ‖∫ θ in A₂, K N θ ∂ρ‖ :=
    neg_le.mp (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  have hre3 : -(∫ θ in A₃, K N θ ∂ρ).re ≤ ‖∫ θ in A₃, K N θ ∂ρ‖ :=
    neg_le.mp (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  have hsplit := hsplit_eq N
  have hA₁_nn : 0 ≤ ρ.real A₁ := measureReal_nonneg
  linarith [hA₂_bound N]

/-! ### 4. Ergodic Koopman recurrence and `IsRecurrenceSet` corollaries -/

/-- Under the finite-subset exponential-average hypothesis on `H : Set ℕ`, every
probability-preserving system `(X, μ, T)` and nonnegative non-a.e.-zero `f ∈ L²(μ)` admits a
positive `h ∈ H` with strictly positive correlation `0 < ∫ x, f x * f (T^[h] x) ∂μ`. -/
theorem MeasurePreserving.exists_mem_integral_mul_comp_pos
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : MemLp f 2 μ)
    (hf_nonneg : 0 ≤ᵐ[μ] f) (hf_ne : ¬ f =ᵐ[μ] 0) {H : Set ℕ}
    (hH_avg : ∀ m : ℕ, 1 ≤ m →
      ∃ F : ℕ → Finset ℕ,
        (∀ N, (F N).Nonempty) ∧
        (∀ N, ∀ h ∈ F N, h ∈ H ∧ 0 < h ∧ m ∣ h) ∧
        (∀ θ : ℝ, Irrational θ →
          Filter.Tendsto
            (fun N ↦ ((F N).card : ℂ)⁻¹ * ∑ h ∈ F N, CircleMethod.stdExp ((h : ℝ) * θ))
            Filter.atTop (nhds 0))) :
    ∃ h ∈ H, 0 < h ∧ 0 < ∫ x, f x * f (T^[h] x) ∂μ := by
  obtain ⟨ρ, hρ_fin, hρ_supp, hρ_mom, hρ_pos⟩ :=
    MeasurePreserving.pos_herglotz_zero_of_nonneg hT hf hf_nonneg hf_ne
  by_contra! hnonpos
  have hH_zero : ∀ h ∈ H, 0 < h → ∫ θ, CircleMethod.stdExp ((h : ℝ) * θ) ∂ρ = 0 := by
    intro h hh hpos
    have hcomp_nonneg : 0 ≤ᵐ[μ] fun x ↦ f (T^[h] x) :=
      (hT.iterate h).quasiMeasurePreserving.ae hf_nonneg
    have hprod_nonneg : 0 ≤ᵐ[μ] fun x ↦ f x * f (T^[h] x) :=
      hf_nonneg.mp (hcomp_nonneg.mono fun x hx1 hx2 ↦ mul_nonneg hx2 hx1)
    have hprod_eq0 : ∫ x, f x * f (T^[h] x) ∂μ = 0 :=
      le_antisymm (hnonpos h hh hpos) (integral_nonneg_of_ae hprod_nonneg)
    rw [← hρ_mom h, hprod_eq0, Complex.ofReal_zero]
  have hρ0 : ρ.real {0} = 0 :=
    herglotz_zero_eq_zero_of_mod_avg_tendsto_zero hρ_fin hρ_supp hH_zero hH_avg
  linarith

/-- Convenience specialization of
`PaperLib.MeasureTheory.MeasurePreserving.exists_mem_integral_mul_comp_pos` for bounded
(`MemLp f ⊤ μ`) nonnegative observables. -/
theorem MeasurePreserving.exists_mem_integral_mul_comp_pos_of_memLp_top
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : MemLp f ⊤ μ)
    (hf_nonneg : 0 ≤ᵐ[μ] f) (hf_ne : ¬ f =ᵐ[μ] 0) {H : Set ℕ}
    (hH_avg : ∀ m : ℕ, 1 ≤ m →
      ∃ F : ℕ → Finset ℕ,
        (∀ N, (F N).Nonempty) ∧
        (∀ N, ∀ h ∈ F N, h ∈ H ∧ 0 < h ∧ m ∣ h) ∧
        (∀ θ : ℝ, Irrational θ →
          Filter.Tendsto
            (fun N ↦ ((F N).card : ℂ)⁻¹ * ∑ h ∈ F N, CircleMethod.stdExp ((h : ℝ) * θ))
            Filter.atTop (nhds 0))) :
    ∃ h ∈ H, 0 < h ∧ 0 < ∫ x, f x * f (T^[h] x) ∂μ :=
  MeasurePreserving.exists_mem_integral_mul_comp_pos hT
    (hf.mono_exponent le_top) hf_nonneg hf_ne hH_avg

/-- Every set `H : Set ℕ` satisfying the finite-subset exponential-average hypothesis is a set of
measurable recurrence (`PaperLib.MeasureTheory.IsRecurrenceSet.{u}`). -/
theorem isRecurrenceSet_of_forall_mod_avg_tendsto_zero.{u} {H : Set ℕ}
    (hH_avg : ∀ m : ℕ, 1 ≤ m →
      ∃ F : ℕ → Finset ℕ,
        (∀ N, (F N).Nonempty) ∧
        (∀ N, ∀ h ∈ F N, h ∈ H ∧ 0 < h ∧ m ∣ h) ∧
        (∀ θ : ℝ, Irrational θ →
          Filter.Tendsto
            (fun N ↦ ((F N).card : ℂ)⁻¹ * ∑ h ∈ F N, CircleMethod.stdExp ((h : ℝ) * θ))
            Filter.atTop (nhds 0))) :
    IsRecurrenceSet.{u} H := by
  intro X _ μ _ T hT A hA hμA
  let f : X → ℝ := A.indicator 1
  have hf : MemLp f 2 μ := (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  have hf_nonneg : 0 ≤ᵐ[μ] f := Eventually.of_forall fun x ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_ne : ¬ f =ᵐ[μ] 0 := by
    intro hae
    have hint0 : ∫ x, f x ∂μ = 0 := by rw [integral_congr_ae hae]; simp
    rw [integral_indicator_one hA] at hint0
    exact hμA ((measureReal_eq_zero_iff (μ := μ) (s := A)).mp hint0)
  obtain ⟨h, hh, hpos, hcorr⟩ :=
    MeasurePreserving.exists_mem_integral_mul_comp_pos hT hf hf_nonneg hf_ne hH_avg
  have hprod : (fun x ↦ f x * f (T^[h] x)) = (A ∩ T^[h] ⁻¹' A).indicator 1 := by
    ext x; by_cases hx1 : x ∈ A <;> by_cases hx2 : T^[h] x ∈ A <;> simp [f, hx1, hx2]
  rw [hprod, integral_indicator_one (hA.inter ((hT.iterate h).measurable hA))] at hcorr
  refine ⟨h, hh, hpos, fun h0 ↦ ?_⟩
  rw [(measureReal_eq_zero_iff (μ := μ) (s := A ∩ T^[h] ⁻¹' A)).mpr h0] at hcorr
  exact lt_irrefl 0 hcorr

end PaperLib.MeasureTheory

/-! ### 5. Van der Corput sets and Kamae–Mendès France criteria -/

namespace PaperLib.Dynamics

open PaperLib.MeasureTheory

/-- A subset $H \subseteq \mathbb{N}$ is a *van der Corput set* (or *difference set for
equidistribution modulo one*) if for every sequence $u : \mathbb{N} \to \mathbb{R}$,
equidistribution modulo $1$ of all differences $n \mapsto u(n + h) - u(n)$ for positive
$h \in H$ implies equidistribution modulo $1$ of $u$. -/
@[expose] def IsVanDerCorputSet (H : Set ℕ) : Prop :=
  ∀ u : ℕ → ℝ,
    (∀ h ∈ H, 0 < h → Real.IsEquidistributedModOne (fun n ↦ u (n + h) - u n)) →
    Real.IsEquidistributedModOne u

/-- Definitional equality for `PaperLib.Dynamics.IsVanDerCorputSet`. -/
theorem isVanDerCorputSet_def (H : Set ℕ) :
    IsVanDerCorputSet H =
      (∀ u : ℕ → ℝ,
        (∀ h ∈ H, 0 < h → Real.IsEquidistributedModOne (fun n ↦ u (n + h) - u n)) →
        Real.IsEquidistributedModOne u) :=
  rfl

/-- Logical characterization of `PaperLib.Dynamics.IsVanDerCorputSet`. -/
theorem isVanDerCorputSet_iff {H : Set ℕ} :
    IsVanDerCorputSet H ↔
      ∀ u : ℕ → ℝ,
        (∀ h ∈ H, 0 < h → Real.IsEquidistributedModOne (fun n ↦ u (n + h) - u n)) →
        Real.IsEquidistributedModOne u :=
  Iff.rfl

/-- Monotonicity of `PaperLib.Dynamics.IsVanDerCorputSet` under set inclusion. -/
theorem IsVanDerCorputSet.mono {H₁ H₂ : Set ℕ} (hH : IsVanDerCorputSet H₁) (h : H₁ ⊆ H₂) :
    IsVanDerCorputSet H₂ :=
  fun u hu ↦ hH u fun k hk hpos ↦ hu k (h hk) hpos

/-- Removing `0` from `H` does not affect whether `H` is a van der Corput set. -/
@[simp]
theorem isVanDerCorputSet_diff_zero_iff {H : Set ℕ} :
    IsVanDerCorputSet (H \ {0}) ↔ IsVanDerCorputSet H := by
  refine ⟨fun h ↦ h.mono Set.sdiff_subset, fun h u hu ↦ h u fun k hk hpos ↦ ?_⟩
  exact hu k ⟨hk, Nat.ne_of_gt hpos⟩ hpos

/-- The empty set is not a van der Corput set. -/
@[simp]
theorem not_isVanDerCorputSet_empty : ¬ IsVanDerCorputSet ∅ := by
  intro h
  exact Real.not_isEquidistributedModOne_const 0 (h (fun _ ↦ 0) fun _ hk ↦ False.elim hk)

/-- Every van der Corput set contains at least one positive integer. -/
theorem IsVanDerCorputSet.nonempty {H : Set ℕ} (hH : IsVanDerCorputSet H) :
    (H ∩ Set.Ioi 0).Nonempty := by
  by_contra hnot
  have hsub : H \ {0} = ∅ := by
    ext n; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hn hne; exact hnot ⟨n, hn, Nat.pos_of_ne_zero hne⟩
  have hdiff := isVanDerCorputSet_diff_zero_iff.mpr hH
  rw [hsub] at hdiff; exact not_isVanDerCorputSet_empty hdiff

private lemma tendsto_const_div_comp {M : ℕ → ℕ}
    (hM_atTop : Filter.Tendsto M Filter.atTop Filter.atTop) (c : ℝ) :
    Filter.Tendsto (fun j : ℕ ↦ c / (M j : ℝ)) Filter.atTop (nhds 0) := by
  have h1 := (tendsto_one_div_atTop_nhds_zero_nat.comp hM_atTop).const_mul c
  rw [mul_zero] at h1
  exact h1.congr fun j ↦ by dsimp only [Function.comp_apply]; rw [mul_one_div]

private lemma sum_Icc_one_eq_sum_range_succ {E : Type*} [AddCommMonoid E] (M : ℕ) (f : ℕ → E) :
    ∑ n ∈ Finset.Icc 1 M, f n = ∑ j ∈ Finset.range M, f (j + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), ih, Finset.sum_range_succ]

private lemma norm_sum_Icc_shift_sub_le (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) (M r : ℕ) :
    ‖(∑ n ∈ Finset.Icc 1 M, z (n + r)) - ∑ n ∈ Finset.Icc 1 M, z n‖ ≤ 2 * (r : ℝ) := by
  simp_rw [sum_Icc_one_eq_sum_range_succ]
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := Finset.sum_range_succ' (fun j ↦ z (j + 1 + r)) M
    have h2 := Finset.sum_range_succ (fun j ↦ z (j + 1 + r)) M
    simp only [Nat.zero_add, show ∀ j, j + 1 + 1 + r = j + 1 + (r + 1) by omega] at h1
    rw [h1] at h2
    have hstep : (∑ j ∈ Finset.range M, z (j + 1 + (r + 1))) -
        ∑ j ∈ Finset.range M, z (j + 1 + r) = z (M + 1 + r) - z (1 + r) :=
      sub_eq_of_eq_add' (by rw [eq_sub_of_add_eq h2]; abel)
    calc ‖(∑ j ∈ Finset.range M, z (j + 1 + (r + 1))) - ∑ j ∈ Finset.range M, z (j + 1)‖
        = ‖(z (M + 1 + r) - z (1 + r)) +
            ((∑ j ∈ Finset.range M, z (j + 1 + r)) - ∑ j ∈ Finset.range M, z (j + 1))‖ := by
          rw [← hstep]; congr 1; abel
      _ ≤ (1 + 1) + 2 * (r : ℝ) := (norm_add_le _ _).trans
          (add_le_add ((norm_sub_le _ _).trans (add_le_add (hz _) (hz _))) ih)
      _ = 2 * ((r + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma norm_sum_Icc_shift_mul_sub_le (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1)
    (M r s : ℕ) (hsr : s ≤ r) :
    ‖(∑ n ∈ Finset.Icc 1 M, z (n + r) * star (z (n + s))) -
        ∑ n ∈ Finset.Icc 1 M, z (n + (r - s)) * star (z n)‖ ≤ 2 * (s : ℝ) := by
  let w : ℕ → ℂ := fun n ↦ z (n + (r - s)) * star (z n)
  have hw : ∀ n, ‖w n‖ ≤ 1 := fun n ↦ by
    dsimp only [w]; rw [norm_mul, norm_star]
    nlinarith [hz (n + (r - s)), hz n, norm_nonneg (z (n + (r - s))), norm_nonneg (z n)]
  have hshift : ∑ n ∈ Finset.Icc 1 M, z (n + r) * star (z (n + s)) =
      ∑ n ∈ Finset.Icc 1 M, w (n + s) :=
    Finset.sum_congr rfl fun n _ ↦ by dsimp only [w]; rw [show n + s + (r - s) = n + r by omega]
  rw [hshift]; exact norm_sum_Icc_shift_sub_le w hw M s

private lemma sq_sum_Icc_le_card_mul_sum_sq (M : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 M, g n) ^ 2 ≤ (M : ℝ) * ∑ n ∈ Finset.Icc 1 M, g n ^ 2 := by
  have h0 : 0 ≤ ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, (g a - g b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : (∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, (g a - g b) ^ 2) =
      ∑ a ∈ Finset.Icc 1 M, ((M : ℝ) * g a ^ 2 -
        2 * g a * (∑ b ∈ Finset.Icc 1 M, g b) + ∑ b ∈ Finset.Icc 1 M, g b ^ 2) :=
    Finset.sum_congr rfl fun a _ ↦ by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h0
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul] at h0
  linarith

private lemma isPositiveDefiniteSub_window_corr (z : ℕ → ℂ) (M : ℕ) :
    TauCeti.IsPositiveDefiniteSub (fun r : ℤ ↦
      if M = 0 then (0 : ℂ) else
        (M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) M,
          (if 1 ≤ n + r ∧ n + r ≤ (M : ℤ) then z (n + r).toNat else 0) *
            star (if 1 ≤ n ∧ n ≤ (M : ℤ) then z n.toNat else 0)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [TauCeti.isPositiveDefiniteSub_zero]
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro m c v
  let z_cut : ℤ → ℂ := fun k ↦ if 1 ≤ k ∧ k ≤ (M : ℤ) then z k.toNat else 0
  let B : ℤ := (M : ℤ) + ∑ i : Fin m, (v i).natAbs
  let I : Finset ℤ := Finset.Icc (-B) B
  have hsub : ∀ i j : Fin m,
      (∑ n ∈ Finset.Icc (1 : ℤ) M, z_cut (n + (v i - v j)) * star (z_cut n)) =
        ∑ k ∈ I, z_cut (k + v i) * star (z_cut (k + v j)) := fun i j ↦ by
    have hbij : ∑ n ∈ Finset.Icc (1 : ℤ) M, z_cut (n + (v i - v j)) * star (z_cut n) =
        ∑ k ∈ (Finset.Icc (1 : ℤ) M).map (Equiv.subRight (v j)).toEmbedding,
          z_cut (k + v i) * star (z_cut (k + v j)) := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Equiv.toEmbedding_apply, Equiv.subRight_apply, sub_add_cancel]; congr 2; ring
    rw [hbij]; refine Finset.sum_subset ?_ ?_
    · intro k hk; rcases Finset.mem_map.mp hk with ⟨n, hn, rfl⟩
      rw [Finset.mem_Icc] at hn
      have hj_le : ((v j).natAbs : ℤ) ≤ ((∑ p : Fin m, (v p).natAbs : ℕ) : ℤ) := by
        exact_mod_cast Finset.single_le_sum (f := fun p ↦ (v p).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have hv_hi : v j ≤ ((v j).natAbs : ℤ) := Int.le_natAbs
      have hv_lo : -((v j).natAbs : ℤ) ≤ v j := by
        have hneg : -v j ≤ ((-v j).natAbs : ℤ) := Int.le_natAbs
        rw [Int.natAbs_neg] at hneg; omega
      simp only [Equiv.toEmbedding_apply, Equiv.subRight_apply, I, Finset.mem_Icc, B]
      omega
    · intro k _ hk_not
      have hk_out : ¬ (1 ≤ k + v j ∧ k + v j ≤ (M : ℤ)) := fun hmem ↦
        hk_not (Finset.mem_map.mpr ⟨k + v j, Finset.mem_Icc.mpr hmem, by simp⟩)
      simp [z_cut, hk_out]
  have hM0 : M ≠ 0 := hM.ne'
  have hsum_eq : ∑ i : Fin m, ∑ j : Fin m, c i * star (c j) *
      (if M = 0 then (0 : ℂ) else (M : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc (1 : ℤ) M, z_cut (n + (v i - v j)) * star (z_cut n)) =
      (M : ℂ)⁻¹ * ∑ k ∈ I, ((Complex.normSq (∑ i : Fin m, c i * z_cut (k + v i)) : ℝ) : ℂ) := by
    simp only [hM0, ↓reduceIte, hsub]
    have hterm : ∀ i j : Fin m, c i * star (c j) *
          ((M : ℂ)⁻¹ * ∑ k ∈ I, z_cut (k + v i) * star (z_cut (k + v j))) =
        (M : ℂ)⁻¹ * ∑ k ∈ I, (c i * z_cut (k + v i)) * star (c j * z_cut (k + v j)) :=
      fun i j ↦ by
        rw [← mul_assoc, mul_comm _ (M : ℂ)⁻¹, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [star_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum]; congr 1
    calc ∑ i : Fin m, ∑ j : Fin m, ∑ k ∈ I,
            (c i * z_cut (k + v i)) * star (c j * z_cut (k + v j))
        = ∑ i : Fin m, ∑ k ∈ I, ∑ j : Fin m,
            (c i * z_cut (k + v i)) * star (c j * z_cut (k + v j)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k ∈ I, ∑ i : Fin m, ∑ j : Fin m,
            (c i * z_cut (k + v i)) * star (c j * z_cut (k + v j)) := Finset.sum_comm
      _ = ∑ k ∈ I, ((Complex.normSq (∑ i : Fin m, c i * z_cut (k + v i)) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Complex.normSq_eq_conj_mul_self, mul_comm, ← Complex.star_def,
            Finset.sum_mul, star_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  dsimp only [z_cut] at hsum_eq
  simp only [← RCLike.star_def]
  rw [hsum_eq, show ((M : ℂ)⁻¹ * ∑ k ∈ I,
      ((Complex.normSq (∑ i : Fin m, c i * z_cut (k + v i)) : ℝ) : ℂ)) =
      (((M : ℝ)⁻¹ * ∑ k ∈ I,
        Complex.normSq (∑ i : Fin m, c i * z_cut (k + v i)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.zero_le_real]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _)

private lemma window_corr_sub_corr_norm_le (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1)
    {M r : ℕ} (hM : 1 ≤ M) :
    ‖((M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, z (n + r) * star (z n)) -
        ((M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) M,
          (if 1 ≤ n + (r : ℤ) ∧ n + (r : ℤ) ≤ (M : ℤ) then z (n + (r : ℤ)).toNat else 0) *
            star (if 1 ≤ n ∧ n ≤ (M : ℤ) then z n.toNat else 0))‖ ≤
      (r : ℝ) / (M : ℝ) := by
  have hint_nat : (∑ n ∈ Finset.Icc (1 : ℤ) M,
      (if 1 ≤ n + (r : ℤ) ∧ n + (r : ℤ) ≤ (M : ℤ) then z (n + (r : ℤ)).toNat else 0) *
        star (if 1 ≤ n ∧ n ≤ (M : ℤ) then z n.toNat else 0)) =
      ∑ n ∈ Finset.Icc 1 M, (if n + r ≤ M then z (n + r) else 0) * star (z n) := by
    refine Finset.sum_nbij (Int.toNat) (fun n hn ↦ ?_) (fun a ha b hb h ↦ ?_)
      (fun n hn ↦ ?_) (fun n hn ↦ ?_)
    · rw [Finset.mem_Icc] at hn ⊢; omega
    · rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega
    · rw [Finset.mem_coe, Finset.mem_Icc] at hn
      exact ⟨(n : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
    · rw [Finset.mem_Icc] at hn
      have hnr : (n + (r : ℤ)).toNat = n.toNat + r := by omega
      have h1 : (1 : ℤ) ≤ n + (r : ℤ) ∧ n + (r : ℤ) ≤ (M : ℤ) ↔ n.toNat + r ≤ M := by omega
      simp [hn.1, hn.2, hnr, h1]
  rw [hint_nat, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
  have hdiff_sum : (∑ n ∈ Finset.Icc 1 M, z (n + r) * star (z n)) -
      ∑ n ∈ Finset.Icc 1 M, (if n + r ≤ M then z (n + r) else 0) * star (z n) =
      ∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ M < n + r), z (n + r) * star (z n) := by
    rw [← Finset.sum_sub_distrib]
    have hite : ∑ n ∈ Finset.Icc 1 M, (z (n + r) * star (z n) -
          (if n + r ≤ M then z (n + r) else 0) * star (z n)) =
        ∑ n ∈ Finset.Icc 1 M, if M < n + r then z (n + r) * star (z n) else 0 :=
      Finset.sum_congr rfl fun n _ ↦ by
        by_cases hle : n + r ≤ M
        · simp [hle, show ¬ M < n + r by omega]
        · simp [hle, show M < n + r by omega]
    rw [hite, Finset.sum_filter]
  have hcard_le : ((Finset.Icc 1 M).filter (fun n ↦ M < n + r)).card ≤ r := by
    refine (Finset.card_le_card (t := Finset.Icc (M + 1 - r) M) fun n hn ↦ ?_).trans ?_
    · rw [Finset.mem_filter, Finset.mem_Icc] at hn; rw [Finset.mem_Icc]; omega
    · rw [Nat.card_Icc]; omega
  rw [hdiff_sum]
  have hnorm_diff : ‖∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ M < n + r),
      z (n + r) * star (z n)‖ ≤ (r : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ M < n + r), ‖z (n + r) * star (z n)‖
        ≤ ∑ _ ∈ (Finset.Icc 1 M).filter (fun n ↦ M < n + r), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, norm_star]
            nlinarith [hz (n + r), hz n, norm_nonneg (z (n + r)), norm_nonneg (z n)]
      _ ≤ (r : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard_le
  calc (M : ℝ)⁻¹ * ‖∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ M < n + r),
          z (n + r) * star (z n)‖
      ≤ (M : ℝ)⁻¹ * (r : ℝ) := by gcongr
    _ = (r : ℝ) / (M : ℝ) := by ring

private lemma tendsto_shift_mul_star_of_le {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1)
    {M : ℕ → ℕ} (hM_atTop : Filter.Tendsto M Filter.atTop Filter.atTop) {γ_nat : ℕ → ℂ}
    (hc_lim : ∀ r : ℕ, Filter.Tendsto (fun j ↦ (M j : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M j), z (n + r) * star (z n)) Filter.atTop (nhds (γ_nat r)))
    {r s : ℕ} (hsr : s ≤ r) :
    Filter.Tendsto (fun j ↦ (M j : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (M j), z (n + r) * star (z (n + s)))
      Filter.atTop (nhds (γ_nat (r - s))) := by
  have hdiff_lim : Filter.Tendsto
      (fun j ↦ ((M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), z (n + r) * star (z (n + s))) -
        ((M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), z (n + (r - s)) * star (z n)))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_div_comp hM_atTop (2 * (s : ℝ))) (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
    calc (M j : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 (M j), z (n + r) * star (z (n + s))) -
            ∑ n ∈ Finset.Icc 1 (M j), z (n + (r - s)) * star (z n)‖
        ≤ (M j : ℝ)⁻¹ * (2 * (s : ℝ)) := by
          gcongr; exact norm_sum_Icc_shift_mul_sub_le z hz (M j) r s hsr
      _ = 2 * (s : ℝ) / (M j : ℝ) := by ring
  simpa only [sub_add_cancel, zero_add] using hdiff_lim.add (hc_lim (r - s))

private lemma exists_window_herglotz_of_not_tendsto_stdExp {u : ℕ → ℝ} {k : ℕ}
    (hnot : ¬ Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((k : ℝ) * u n)) Filter.atTop (nhds 0)) :
    ∃ (δ : ℝ) (M : ℕ → ℕ) (γ_nat : ℕ → ℂ) (γ : ℤ → ℂ) (ρ : Measure ℝ),
      0 < δ ∧ Filter.Tendsto M Filter.atTop Filter.atTop ∧ (∀ j, 1 ≤ M j) ∧
      (∀ j, δ ≤ ‖(M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j),
        CircleMethod.stdExp ((k : ℝ) * u n)‖) ∧
      (∀ r : ℕ, Filter.Tendsto (fun j ↦ (M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j),
        CircleMethod.stdExp ((k : ℝ) * u (n + r)) *
          star (CircleMethod.stdExp ((k : ℝ) * u n))) Filter.atTop (nhds (γ_nat r))) ∧
      (∀ r : ℤ, γ r = if 0 ≤ r then γ_nat r.toNat else star (γ_nat (-r).toNat)) ∧
      IsFiniteMeasure ρ ∧ ρ (Set.Ico (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ r : ℤ, γ r = ∫ θ, CircleMethod.stdExp ((r : ℝ) * θ) ∂ρ) := by
  let z : ℕ → ℂ := fun n ↦ CircleMethod.stdExp ((k : ℝ) * u n)
  have hz : ∀ n, ‖z n‖ ≤ 1 := fun n ↦ (CircleMethod.norm_stdExp _).le
  let S : ℕ → ℂ := fun M ↦ (M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, z n
  obtain ⟨δ, hδ, hfreq⟩ : ∃ δ > 0, ∃ᶠ M : ℕ in Filter.atTop, δ ≤ ‖S M‖ := by
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    rcases hnot with ⟨δ, hδ, hbad⟩
    refine ⟨δ, hδ, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
    obtain ⟨M, hMN, hSM⟩ := hbad N
    exact ⟨M, hMN, by simpa only [S, z, dist_zero_right] using hSM⟩
  have hfreq_pos : ∃ᶠ M : ℕ in Filter.atTop, 1 ≤ M ∧ δ ≤ ‖S M‖ :=
    (hfreq.and_eventually (Filter.eventually_ge_atTop 1)).mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  obtain ⟨M₀, hM₀_mono, hM₀_prop⟩ := Filter.extraction_of_frequently_atTop hfreq_pos
  let c : ℕ → ℕ → ℂ := fun M r ↦
    if M = 0 then 0 else (M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, z (n + r) * star (z n)
  have hc_ball : ∀ M r, c M r ∈ Metric.closedBall (0 : ℂ) 1 := fun M r ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [c]
    split_ifs with hM0
    · simp
    · rw [norm_mul, norm_inv, Complex.norm_natCast,
        inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)), mul_one]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Finset.Icc 1 M, ‖z (n + r) * star (z n)‖
          ≤ ∑ _ ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, norm_star]
            nlinarith [hz (n + r), hz n, norm_nonneg (z (n + r)), norm_nonneg (z n)]
        _ = (M : ℝ) := by simp
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨γ_ball, ψ, hψ_mono, hψ_lim⟩ := CompactSpace.tendsto_subseq
    (fun j r ↦ (⟨c (M₀ j) r, hc_ball (M₀ j) r⟩ : Metric.closedBall (0 : ℂ) 1))
  let M : ℕ → ℕ := fun j ↦ M₀ (ψ j)
  have hM_atTop : Filter.Tendsto M Filter.atTop Filter.atTop :=
    (hM₀_mono.comp hψ_mono).tendsto_atTop
  have hM_prop : ∀ j, 1 ≤ M j ∧ δ ≤ ‖S (M j)‖ := fun j ↦ hM₀_prop (ψ j)
  let γ_nat : ℕ → ℂ := fun r ↦ (γ_ball r : ℂ)
  have hc_lim : ∀ r : ℕ, Filter.Tendsto (fun j ↦ c (M j) r) Filter.atTop (nhds (γ_nat r)) := by
    intro r
    have hcont : Continuous fun g : ℕ → Metric.closedBall (0 : ℂ) 1 ↦ (g r : ℂ) :=
      continuous_subtype_val.comp (continuous_apply r)
    exact (hcont.continuousAt.tendsto.comp hψ_lim).congr fun _ ↦ rfl
  let γ : ℤ → ℂ := fun r ↦ if 0 ≤ r then γ_nat r.toNat else star (γ_nat (-r).toNat)
  let φ_win : ℕ → ℤ → ℂ := fun M r ↦
    if M = 0 then (0 : ℂ) else
      (M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) M,
        (if 1 ≤ n + r ∧ n + r ≤ (M : ℤ) then z (n + r).toNat else 0) *
          star (if 1 ≤ n ∧ n ≤ (M : ℤ) then z n.toNat else 0)
  have hφ_pd : ∀ N, TauCeti.IsPositiveDefiniteSub (φ_win N) :=
    fun N ↦ isPositiveDefiniteSub_window_corr z N
  have hφ_lim_nat : ∀ r : ℕ,
      Filter.Tendsto (fun j ↦ φ_win (M j) (r : ℤ)) Filter.atTop (nhds (γ_nat r)) := by
    intro r
    have hdiff_lim : Filter.Tendsto (fun j ↦ c (M j) r - φ_win (M j) (r : ℤ))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_const_div_comp hM_atTop (r : ℝ)) (fun _ ↦ norm_nonneg _) fun j ↦ ?_
      have hMj := (hM_prop j).1
      dsimp only [c, φ_win]; simp only [Nat.ne_of_gt hMj, ↓reduceIte]
      exact window_corr_sub_corr_norm_le z hz hMj
    simpa only [sub_sub_cancel, sub_zero] using (hc_lim r).sub hdiff_lim
  have hφ_lim_int : ∀ r : ℤ,
      Filter.Tendsto (fun j ↦ φ_win (M j) r) Filter.atTop (nhds (γ r)) := by
    intro r
    rcases le_or_gt 0 r with hr | hr
    · have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr
      simpa only [γ, hr, ↓reduceIte, hcast] using hφ_lim_nat r.toNat
    · have hnot : ¬ (0 ≤ r) := not_le.mpr hr
      have hcast : -(((-r).toNat : ℕ) : ℤ) = r := by rw [Int.toNat_of_nonneg (by omega)]; ring
      have heq : (fun j ↦ φ_win (M j) r) = fun j ↦ star (φ_win (M j) ((-r).toNat : ℤ)) := by
        ext j; have hneg := (hφ_pd (M j)).map_neg ((-r).toNat : ℤ)
        rw [← RCLike.star_def, hcast] at hneg; exact hneg
      rw [heq]; simp only [γ, hnot, ↓reduceIte]
      exact (continuous_star.tendsto _).comp (hφ_lim_nat (-r).toNat)
  have hγ_pd : TauCeti.IsPositiveDefiniteSub γ :=
    TauCeti.IsPositiveDefiniteSub.of_tendsto (Eventually.of_forall fun j ↦ hφ_pd (M j)) hφ_lim_int
  obtain ⟨ρ, hρ_fin, hρ_supp, hρ_mom⟩ := exists_isFiniteMeasure_Ico_integral_stdExp_eq hγ_pd
  refine ⟨δ, M, γ_nat, γ, ρ, hδ, hM_atTop, fun j ↦ (hM_prop j).1, fun j ↦ (hM_prop j).2,
    fun r ↦ ?_, fun _ ↦ rfl, hρ_fin, hρ_supp, hρ_mom⟩
  refine (hc_lim r).congr fun j ↦ ?_
  dsimp only [c, z]; simp only [Nat.ne_of_gt (hM_prop j).1, ↓reduceIte]

private lemma sq_le_avg_re_of_window_herglotz {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {M : ℕ → ℕ}
    (hM_atTop : Filter.Tendsto M Filter.atTop Filter.atTop) (hM_pos : ∀ j, 1 ≤ M j)
    (hS_ge : ∀ j, δ ≤ ‖(M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), z n‖)
    {γ_nat : ℕ → ℂ} {γ : ℤ → ℂ}
    (hc_lim : ∀ r : ℕ, Filter.Tendsto (fun j ↦ (M j : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M j), z (n + r) * star (z n)) Filter.atTop (nhds (γ_nat r)))
    (hγ_def : ∀ r : ℤ, γ r = if 0 ≤ r then γ_nat r.toNat else star (γ_nat (-r).toNat))
    {R : ℕ} (hR : 1 ≤ R) :
    δ ^ 2 ≤ ((R : ℂ)⁻¹ ^ 2 *
      ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, γ ((r : ℤ) - s)).re := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hR0 : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hR)
  let S : ℕ → ℂ := fun M ↦ (M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, z n
  let w : ℕ → ℂ := fun n ↦ (R : ℂ)⁻¹ * ∑ r ∈ Finset.range R, z (n + r)
  let A : ℕ → ℂ := fun j ↦ (M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), w n
  have hAS_le : ∀ j, ‖A j - S (M j)‖ ≤ 2 * (R : ℝ) / (M j : ℝ) := fun j ↦ by
    have hrew : A j - S (M j) = (R : ℂ)⁻¹ * ∑ r ∈ Finset.range R,
        ((M j : ℂ)⁻¹ * ((∑ n ∈ Finset.Icc 1 (M j), z (n + r)) -
          ∑ n ∈ Finset.Icc 1 (M j), z n)) := by
      have hw_sub : ∀ n, w n - z n = (R : ℂ)⁻¹ * ∑ r ∈ Finset.range R, (z (n + r) - z n) := by
        intro n; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_sub, ← mul_assoc, inv_mul_cancel₀ hR0, one_mul]
      calc A j - S (M j)
          = (M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), (w n - z n) := by
            dsimp only [A, S]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        _ = (M j : ℂ)⁻¹ * ((R : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j),
              ∑ r ∈ Finset.range R, (z (n + r) - z n)) := by
            simp_rw [hw_sub]; rw [← Finset.mul_sum]
        _ = (R : ℂ)⁻¹ * ∑ r ∈ Finset.range R, ((M j : ℂ)⁻¹ *
              ((∑ n ∈ Finset.Icc 1 (M j), z (n + r)) - ∑ n ∈ Finset.Icc 1 (M j), z n)) := by
            rw [Finset.sum_comm, mul_left_comm, Finset.mul_sum]
            exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_sub_distrib])
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    calc (R : ℝ)⁻¹ * ‖∑ r ∈ Finset.range R, ((M j : ℂ)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 (M j), z (n + r)) - ∑ n ∈ Finset.Icc 1 (M j), z n))‖
        ≤ (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, ‖(M j : ℂ)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 (M j), z (n + r)) - ∑ n ∈ Finset.Icc 1 (M j), z n)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (R : ℝ)⁻¹ * ∑ _ ∈ Finset.range R, (2 * (R : ℝ) / (M j : ℝ)) := by
          gcongr with r hr
          rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
          gcongr
          exact (norm_sum_Icc_shift_sub_le z hz (M j) r).trans
            (by gcongr; exact_mod_cast (Finset.mem_range.mp hr).le)
      _ = 2 * (R : ℝ) / (M j : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hRpos.ne', one_mul]
  have hA_sq_le : ∀ j, ‖A j‖ ^ 2 ≤ (M j : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), ‖w n‖ ^ 2 := fun j ↦ by
    have hMj_pos : (0 : ℝ) < (M j : ℝ) := Nat.cast_pos.mpr (hM_pos j)
    have h1 : ‖A j‖ ≤ (M j : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), ‖w n‖ := by
      dsimp only [A]; rw [norm_mul, norm_inv, Complex.norm_natCast]; gcongr; exact norm_sum_le _ _
    calc ‖A j‖ ^ 2 ≤ ((M j : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), ‖w n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (M j : ℝ)⁻¹ ^ 2 * (∑ n ∈ Finset.Icc 1 (M j), ‖w n‖) ^ 2 := by ring
      _ ≤ (M j : ℝ)⁻¹ ^ 2 * ((M j : ℝ) * ∑ n ∈ Finset.Icc 1 (M j), ‖w n‖ ^ 2) := by
          gcongr; exact sq_sum_Icc_le_card_mul_sum_sq (M j) (fun n ↦ ‖w n‖)
      _ = (M j : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), ‖w n‖ ^ 2 := by field_simp
  have hnorm_w_expand : ∀ j,
      (((M j : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), ‖w n‖ ^ 2 : ℝ) : ℂ) =
        (R : ℂ)⁻¹ ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
          ((M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), z (n + r) * star (z (n + s))) := by
    intro j
    have hw_sq : ∀ n, ((‖w n‖ ^ 2 : ℝ) : ℂ) = (R : ℂ)⁻¹ ^ 2 * ∑ r ∈ Finset.range R,
        ∑ s ∈ Finset.range R, z (n + r) * star (z (n + s)) := fun n ↦ by
      have hnr : ‖w n‖ ^ 2 = (R : ℝ)⁻¹ ^ 2 * ‖∑ r ∈ Finset.range R, z (n + r)‖ ^ 2 := by
        dsimp only [w]; rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
      have hsq : ((‖∑ r ∈ Finset.range R, z (n + r)‖ ^ 2 : ℝ) : ℂ) =
          (∑ r ∈ Finset.range R, z (n + r)) * star (∑ s ∈ Finset.range R, z (n + s)) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm, RCLike.star_def]
      rw [hnr, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
        Complex.ofReal_natCast, hsq, Finset.sum_mul, star_sum]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
    have hsum_eq : (((M j : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), ‖w n‖ ^ 2 : ℝ) : ℂ) =
        (M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), ((‖w n‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    calc (((M j : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), ‖w n‖ ^ 2 : ℝ) : ℂ)
        = (M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), ((‖w n‖ ^ 2 : ℝ) : ℂ) := hsum_eq
      _ = (M j : ℂ)⁻¹ * ((R : ℂ)⁻¹ ^ 2 * ∑ n ∈ Finset.Icc 1 (M j),
            ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, z (n + r) * star (z (n + s))) := by
          simp_rw [hw_sq, ← Finset.mul_sum]
      _ = (R : ℂ)⁻¹ ^ 2 * ((M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j),
            ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, z (n + r) * star (z (n + s))) := by
          rw [mul_left_comm]
      _ = (R : ℂ)⁻¹ ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
            ((M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), z (n + r) * star (z (n + s))) := by
          congr 1
          rw [Finset.sum_comm]
          calc (M j : ℂ)⁻¹ * ∑ r ∈ Finset.range R, ∑ x ∈ Finset.Icc 1 (M j),
                  ∑ s ∈ Finset.range R, z (x + r) * star (z (x + s))
              = ∑ r ∈ Finset.range R, (M j : ℂ)⁻¹ * ∑ x ∈ Finset.Icc 1 (M j),
                  ∑ s ∈ Finset.range R, z (x + r) * star (z (x + s)) := Finset.mul_sum _ _ _
            _ = ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
                  ((M j : ℂ)⁻¹ * ∑ x ∈ Finset.Icc 1 (M j), z (x + r) * star (z (x + s))) := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Finset.sum_comm, Finset.mul_sum]
  have hpair_lim : ∀ r s : ℕ, Filter.Tendsto (fun j ↦ (M j : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 (M j), z (n + r) * star (z (n + s)))
      Filter.atTop (nhds (γ ((r : ℤ) - s))) := fun r s ↦ by
    rcases le_or_gt s r with hsr | hrs
    · have hto : ((r : ℤ) - s).toNat = r - s := by omega
      simp only [hγ_def, sub_nonneg, Int.ofNat_le, hsr, ↓reduceIte, hto]
      exact tendsto_shift_mul_star_of_le hz hM_atTop hc_lim hsr
    · have hconj_eq : (fun j ↦ (M j : ℂ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 (M j), z (n + r) * star (z (n + s))) =
          fun j ↦ star ((M j : ℂ)⁻¹ *
            ∑ n ∈ Finset.Icc 1 (M j), z (n + s) * star (z (n + r))) := by
        ext j; simp only [star_mul, star_inv₀, star_natCast, star_sum, star_star, mul_comm]
      have hnot : ¬ s ≤ r := not_le.mpr hrs
      have hto : (-((r : ℤ) - s)).toNat = s - r := by omega
      rw [hconj_eq]; simp only [hγ_def, sub_nonneg, Int.ofNat_le, hnot, ↓reduceIte, hto]
      exact (continuous_star.tendsto _).comp
        (tendsto_shift_mul_star_of_le hz hM_atTop hc_lim hrs.le)
  have hRHS_lim : Filter.Tendsto
      (fun j ↦ (M j : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), ‖w n‖ ^ 2) Filter.atTop (nhds
        ((R : ℂ)⁻¹ ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, γ ((r : ℤ) - s)).re) := by
    have hlimC : Filter.Tendsto (fun j ↦
        (((M j : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), ‖w n‖ ^ 2 : ℝ) : ℂ)) Filter.atTop (nhds
          ((R : ℂ)⁻¹ ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, γ ((r : ℤ) - s))) := by
      simp_rw [hnorm_w_expand]
      exact (tendsto_finsetSum _ fun r _ ↦
        tendsto_finsetSum _ fun s _ ↦ hpair_lim r s).const_mul _
    exact ((Complex.continuous_re.tendsto _).comp hlimC).congr fun _ ↦ rfl
  have hLHS_lim : Filter.Tendsto
      (fun j ↦ (max 0 (δ - 2 * (R : ℝ) / (M j : ℝ))) ^ 2) Filter.atTop (nhds (δ ^ 2)) := by
    have hsub : Filter.Tendsto (fun j ↦ δ - 2 * (R : ℝ) / (M j : ℝ)) Filter.atTop (nhds δ) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_div_comp hM_atTop (2 * (R : ℝ)))
    have hmax : Filter.Tendsto (fun j ↦ max (0 : ℝ) (δ - 2 * (R : ℝ) / (M j : ℝ)))
        Filter.atTop (nhds (max (0 : ℝ) δ)) := tendsto_const_nhds.max hsub
    rw [max_eq_right hδ.le] at hmax
    exact hmax.pow 2
  have hle_j : ∀ j, (max 0 (δ - 2 * (R : ℝ) / (M j : ℝ))) ^ 2 ≤
      (M j : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), ‖w n‖ ^ 2 := fun j ↦ by
    have hlow : max 0 (δ - 2 * (R : ℝ) / (M j : ℝ)) ≤ ‖A j‖ := by
      refine max_le (norm_nonneg _) ?_
      have h1 := norm_sub_norm_le (S (M j)) (A j)
      rw [norm_sub_rev] at h1; linarith [hS_ge j, hAS_le j]
    exact (pow_le_pow_left₀ (le_max_left _ _) hlow 2).trans (hA_sq_le j)
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hle_j)

/-- **Kamae–Mendès France exponential-average criterion**: if for every `m ≥ 1` there exist
nonempty `Finset ℕ` subsets `F N ⊆ {h ∈ H | 0 < h ∧ m ∣ h}` whose exponential averages tend to
`0` at every irrational angle, then `H` is a van der Corput set. -/
theorem isVanDerCorputSet_of_forall_mod_avg_tendsto_zero {H : Set ℕ}
    (hH_avg : ∀ m : ℕ, 1 ≤ m →
      ∃ F : ℕ → Finset ℕ,
        (∀ N, (F N).Nonempty) ∧
        (∀ N, ∀ h ∈ F N, h ∈ H ∧ 0 < h ∧ m ∣ h) ∧
        (∀ θ : ℝ, Irrational θ →
          Filter.Tendsto
            (fun N ↦ ((F N).card : ℂ)⁻¹ * ∑ h ∈ F N, CircleMethod.stdExp ((h : ℝ) * θ))
            Filter.atTop (nhds 0))) :
    IsVanDerCorputSet H := by
  intro u hu_diff
  rw [Real.isEquidistributedModOne_iff_tendsto_stdExp]
  intro k hk
  by_contra hnot
  obtain ⟨δ, M, γ_nat, γ, ρ, hδ, hM_atTop, hM_pos, hS_ge, hc_lim, hγ_def,
    hρ_fin, hρ_supp, hρ_mom⟩ := exists_window_herglotz_of_not_tendsto_stdExp hnot
  have hH_zero : ∀ h ∈ H, 0 < h → ∫ θ, CircleMethod.stdExp ((h : ℝ) * θ) ∂ρ = 0 := by
    intro h hh hpos
    have hweyl := ((hu_diff h hh hpos).tendsto_stdExp hk).comp hM_atTop
    have hc_eq : (fun j ↦ (M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j),
        CircleMethod.stdExp ((k : ℝ) * u (n + h)) *
          star (CircleMethod.stdExp ((k : ℝ) * u n))) =
        ((fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          CircleMethod.stdExp ((k : ℝ) * (u (n + h) - u n))) ∘ M) := by
      ext j; dsimp only [Function.comp_apply]; congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]; congr 1; ring
    have hγ_nat_0 : γ_nat h = 0 := tendsto_nhds_unique (hc_lim h) (hc_eq ▸ hweyl)
    have hγh : γ (h : ℤ) = 0 := by simp [hγ_def, hγ_nat_0]
    rw [← Int.cast_natCast h, ← hρ_mom (h : ℤ), hγh]
  have hρ0 : ρ.real {0} = 0 :=
    herglotz_zero_eq_zero_of_mod_avg_tendsto_zero hρ_fin hρ_supp hH_zero hH_avg
  have hδ_le_int : ∀ R : ℕ, 1 ≤ R → δ ^ 2 ≤
      ∫ θ, ‖(R : ℂ)⁻¹ * ∑ r ∈ Finset.range R, CircleMethod.stdExp ((r : ℝ) * θ)‖ ^ 2 ∂ρ := by
    intro R hR
    have havg := integral_norm_avg_range_stdExp_sq_eq hρ_fin R
    simp_rw [← hρ_mom] at havg
    have hre : ((R : ℂ)⁻¹ ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, γ ((r : ℤ) - s)).re =
        (R : ℝ)⁻¹ ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, (γ ((r : ℤ) - s)).re := by
      have hcast : ((R : ℂ)⁻¹ ^ 2 : ℂ) = (((R : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ Complex.re_sum _ _
    rw [havg, ← hre]
    exact sq_le_avg_re_of_window_herglotz (fun n ↦ (CircleMethod.norm_stdExp _).le)
      hδ hM_atTop hM_pos hS_ge hc_lim hγ_def hR
  have hδ_sq_le : δ ^ 2 ≤ ρ.real {0} :=
    ge_of_tendsto (tendsto_integral_norm_avg_range_stdExp_sq hρ_fin hρ_supp)
      (Filter.eventually_atTop.mpr ⟨1, hδ_le_int⟩)
  nlinarith

/-- **Kamae–Mendès France criterion**: if for infinitely many `q : ℕ`, the set
`{h ∈ H | 0 < h ∧ q! ∣ h}` is infinite and its increasing enumeration `i ↦ Nat.nth _ i` satisfies
`Real.IsEquidistributedModOne (fun i ↦ x * Nat.nth _ i)` for every irrational `x : ℝ`, then `H` is
a van der Corput set. -/
theorem isVanDerCorputSet_of_frequently_factorial_equidistributed {H : Set ℕ}
    (hH : ∃ᶠ q : ℕ in Filter.atTop,
      ({h ∈ H | 0 < h ∧ q.factorial ∣ h}).Infinite ∧
      ∀ x : ℝ, Irrational x →
        Real.IsEquidistributedModOne
          (fun i ↦ x * (Nat.nth (fun h ↦ h ∈ H ∧ 0 < h ∧ q.factorial ∣ h) i : ℝ))) :
    IsVanDerCorputSet H := by
  refine isVanDerCorputSet_of_forall_mod_avg_tendsto_zero fun m hm ↦ ?_
  obtain ⟨q, hmq, hInf, hEq⟩ := Filter.frequently_atTop.mp hH m
  let p : ℕ → Prop := fun h ↦ h ∈ H ∧ 0 < h ∧ q.factorial ∣ h
  have hp_inf : (Set.ofPred p).Infinite := hInf
  have hnth_mono : StrictMono (Nat.nth p) := Nat.nth_strictMono hp_inf
  have hnth_mem : ∀ i : ℕ, p (Nat.nth p i) := Nat.nth_mem_of_infinite hp_inf
  have hm_dvd : m ∣ q.factorial := Nat.dvd_factorial hm hmq
  let F : ℕ → Finset ℕ := fun N ↦ (Finset.Icc 1 (N + 1)).image (Nat.nth p)
  refine ⟨F, fun N ↦ ?_, fun N h hh ↦ ?_, fun θ hθ ↦ ?_⟩
  · exact ⟨Nat.nth p 1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩
  · rcases Finset.mem_image.mp hh with ⟨i, _, rfl⟩
    have hi := hnth_mem i; exact ⟨hi.1, hi.2.1, hm_dvd.trans hi.2.2⟩
  · have hweyl := ((hEq θ hθ).tendsto_stdExp le_rfl).comp (tendsto_add_atTop_nat 1)
    refine hweyl.congr fun N ↦ ?_
    have hcard : (F N).card = N + 1 := by
      rw [Finset.card_image_of_injective _ hnth_mono.injective, Nat.card_Icc]; omega
    have hsum : ∑ h ∈ F N, CircleMethod.stdExp ((h : ℝ) * θ) =
        ∑ i ∈ Finset.Icc 1 (N + 1),
          CircleMethod.stdExp (((1 : ℕ) : ℝ) * (θ * (Nat.nth p i : ℝ))) := by
      dsimp only [F]
      rw [Finset.sum_image fun _ _ _ _ h ↦ hnth_mono.injective h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; simp only [Nat.cast_one, one_mul, mul_comm]
    dsimp only [Function.comp_apply]; rw [hsum, hcard]

/-- Positive benchmark witness: the set of all positive integers is a van der Corput set. -/
theorem isVanDerCorputSet_Ioi_zero : IsVanDerCorputSet (Set.Ioi 0) :=
  fun _ hu ↦ Real.isEquidistributedModOne_of_sub_shift fun d hd ↦ hu d hd hd

/-- Positive witness from the Kamae–Mendès France criterion: for every positive integer `m ≥ 1`,
the set `{n : ℕ | m ∣ n}` of multiples of `m` is a van der Corput set. -/
theorem isVanDerCorputSet_setOf_dvd {m : ℕ} (hm : 1 ≤ m) :
    IsVanDerCorputSet {n : ℕ | m ∣ n} := by
  refine isVanDerCorputSet_of_frequently_factorial_equidistributed ?_
  rw [Filter.frequently_atTop]; intro B
  let q : ℕ := max B m
  have hmq : m ∣ q.factorial := Nat.dvd_factorial hm (le_max_right B m)
  have hq_pos : 0 < q.factorial := Nat.factorial_pos q
  let p : ℕ → Prop := fun h ↦ h ∈ {n : ℕ | m ∣ n} ∧ 0 < h ∧ q.factorial ∣ h
  let f : ℕ → ℕ := fun k ↦ q.factorial * (k + 1)
  have hf_mono : StrictMono f := fun a b hab ↦
    Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hab) hq_pos
  have hset_eq : Set.ofPred p = Set.range f := by
    ext h; simp only [p, Set.mem_ofPred_eq, Set.mem_range, f]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hpos, k, rfl⟩
      have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 ↦ by subst hk0; simp at hpos
      exact ⟨k - 1, by congr 1; omega⟩
    · rintro ⟨k, rfl⟩
      exact ⟨hmq.trans (dvd_mul_right _ _), mul_pos hq_pos (Nat.succ_pos k), dvd_mul_right _ _⟩
  have hinf : ({h ∈ {n : ℕ | m ∣ n} | 0 < h ∧ q.factorial ∣ h}).Infinite := by
    change (Set.ofPred p).Infinite
    rw [hset_eq]
    exact Set.infinite_range_of_injective hf_mono.injective
  have hnth : ∀ i : ℕ, Nat.nth p i = f i := fun i ↦ by
    have hsurj : Set.SurjOn f {n : ℕ | ∀ hf : (Set.ofPred p).Finite, n < hf.toFinset.card}
        (Set.ofPred p) := fun y hy ↦ by
      rw [hset_eq] at hy; rcases hy with ⟨k, rfl⟩
      exact ⟨k, fun hfin ↦ False.elim (hinf hfin), rfl⟩
    have hmaps : Set.MapsTo f {n : ℕ | ∀ hf : (Set.ofPred p).Finite, n < hf.toFinset.card}
        (Set.ofPred p) := fun k _ ↦ by rw [hset_eq]; exact ⟨k, rfl⟩
    exact (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f hsurj hmaps
      (hf_mono.strictMonoOn _)).symm (fun hfin ↦ False.elim (hinf hfin))
  refine ⟨q, le_max_left B m, hinf, fun x hx ↦ ?_⟩
  have hseq : (fun i : ℕ ↦ x * (Nat.nth p i : ℝ)) =
      fun i : ℕ ↦ (i : ℝ) * ((q.factorial : ℝ) * x) + (q.factorial : ℝ) * x := by
    ext i; rw [hnth i]; dsimp only [f]; push_cast; ring
  rw [hseq, Real.isEquidistributedModOne_nat_mul_add_iff]
  exact hx.natCast_mul (Nat.factorial_ne_zero q)

/-- Negative benchmark witness: the set `{n : ℕ | Odd n}` of odd natural numbers is not a van
der Corput set, witnessed by `u n := if Even n then (n : ℝ) * Real.sqrt 2 else 0`. -/
theorem not_isVanDerCorputSet_setOf_odd : ¬ IsVanDerCorputSet {n : ℕ | Odd n} := by
  intro hodd
  let u : ℕ → ℝ := fun n ↦ if Even n then (n : ℝ) * Real.sqrt 2 else 0
  have hdiff : ∀ h ∈ {n : ℕ | Odd n}, 0 < h →
      Real.IsEquidistributedModOne (fun n ↦ u (n + h) - u n) := by
    intro h hh _
    refine Real.isEquidistributedModOne_of_arithProg (M := 2) (by decide) fun r hr ↦ ?_
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · have hseq : (fun k : ℕ ↦ u (2 * k + 0 + h) - u (2 * k + 0)) =
          fun k : ℕ ↦ (k : ℝ) * (((-2 : ℤ) : ℝ) * Real.sqrt 2) + 0 := by
        ext k
        have hev : Even (2 * k + 0) := by simp
        have hnot : ¬ Even (2 * k + 0 + h) := Nat.not_even_iff_odd.mpr (hev.add_odd hh)
        dsimp only [u]
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hnot,
          ite_eq_left_iff.mpr fun h0 ↦ absurd hev h0]
        push_cast; ring
      rw [hseq, Real.isEquidistributedModOne_nat_mul_add_iff]
      exact irrational_sqrt_two.intCast_mul (by decide)
    · have hseq : (fun k : ℕ ↦ u (2 * k + 1 + h) - u (2 * k + 1)) =
          fun k : ℕ ↦ (k : ℝ) * (((2 : ℕ) : ℝ) * Real.sqrt 2) +
            ((1 + h : ℕ) : ℝ) * Real.sqrt 2 := by
        ext k
        have hodd1 : Odd (2 * k + 1) := ⟨k, rfl⟩
        have hnot : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr hodd1
        have hev : Even (2 * k + 1 + h) := hodd1.add_odd hh
        dsimp only [u]
        rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hev h0,
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hnot]
        push_cast; ring
      rw [hseq, Real.isEquidistributedModOne_nat_mul_add_iff]
      exact irrational_sqrt_two.natCast_mul (by decide)
  have hlim := (hodd u hdiff) 0 (1 / 4) le_rfl (by norm_num) (by norm_num)
  have hge_half : ∀ N : ℕ, 1 ≤ N → (1 / 2 : ℝ) ≤
      (((Finset.Icc 1 N).filter fun n ↦
        0 ≤ Int.fract (u n) ∧ Int.fract (u n) ≤ (1 / 4 : ℝ)).card : ℝ) / (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hinj : (Finset.range ((N + 1) / 2)).card ≤
        ((Finset.Icc 1 N).filter fun n ↦
          0 ≤ Int.fract (u n) ∧ Int.fract (u n) ≤ (1 / 4 : ℝ)).card := by
      refine Finset.card_le_card_of_injOn (fun k ↦ 2 * k + 1) (fun k hk ↦ ?_)
        (fun a _ b _ h ↦ by dsimp only at h; omega)
      rw [Finset.mem_coe, Finset.mem_range] at hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hodd_k : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      have hu0 : Int.fract (u (2 * k + 1)) = 0 := by simp [u, hodd_k]
      dsimp only; refine ⟨⟨by omega, by omega⟩, ?_⟩; rw [hu0]; norm_num
    rw [Finset.card_range] at hinj
    rw [le_div_iff₀ hNpos]
    have hnat : N ≤ 2 * ((N + 1) / 2) := by omega
    have hreal : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hinjR : (((N + 1) / 2 : ℕ) : ℝ) ≤
        (((Finset.Icc 1 N).filter fun n ↦
          0 ≤ Int.fract (u n) ∧ Int.fract (u n) ≤ (1 / 4 : ℝ)).card : ℝ) := by
      exact_mod_cast hinj
    linarith
  have hlim_le := ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, hge_half⟩)
  norm_num at hlim_le

end PaperLib.Dynamics
