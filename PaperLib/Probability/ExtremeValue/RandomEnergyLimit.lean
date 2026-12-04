module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Gaussian Tail Bounds and Random-Energy Model Free-Energy Limit

Sharp one-sided Gaussian tail estimates, finite-$N$ Jensen and fractional-moment free-energy bounds
for i.i.d. Gaussian energies, and Derrida's thermodynamic limit for the free-energy density of the
Random-Energy Model (REM).

## Main declarations

* `ProbabilityTheory.gaussianReal_Ici_le_exp`: standard Gaussian upper tail bound
  `gaussianReal 0 1 (Set.Ici a) ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / 2))` for `0 ≤ a`.
* `ProbabilityTheory.gaussianPDFReal_mul_le_gaussianReal_Ici`: standard Gaussian lower tail bound
  `ENNReal.ofReal ((a / (a ^ 2 + 1)) * gaussianPDFReal 0 1 a) ≤ gaussianReal 0 1 (Set.Ici a)` for
  `0 < a`.
* `ProbabilityTheory.remFreeEnergyLimit`, `ProbabilityTheory.remFreeEnergyLimit_def`,
  `ProbabilityTheory.remFreeEnergyLimit_of_le`, `ProbabilityTheory.remFreeEnergyLimit_of_gt`,
  `ProbabilityTheory.remFreeEnergyLimit_zero`, `ProbabilityTheory.continuous_remFreeEnergyLimit`:
  Derrida's REM free-energy limit function and its basic API.
* `ProbabilityTheory.integral_log_sum_exp_gaussian_le`: finite-$N$ Jensen free-energy upper bound.
* `ProbabilityTheory.integral_log_sum_exp_gaussian_le_of_rpow`: finite-$N$ fractional-moment
  free-energy upper bound for `0 < θ ≤ 1`.
* `ProbabilityTheory.tendsto_remFreeEnergyDensity`: Derrida's thermodynamic limit for the REM
  free-energy density.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Standard Gaussian Upper and Lower Tail Bounds -/

/-- Standard Gaussian upper tail bound: for `0 ≤ a`,
`gaussianReal 0 1 (Set.Ici a) ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / 2))`. -/
theorem gaussianReal_Ici_le_exp {a : ℝ} (ha : 0 ≤ a) :
    gaussianReal 0 1 (Set.Ici a) ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) := by
  have hreal : (gaussianReal 0 1).real (Set.Ici a) ≤ Real.exp (-a ^ 2 / 2) := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        Real.exp_zero]
      exact measureReal_le_one
    · have hsub : Set.Ici a ⊆ {x : ℝ | Real.exp (a * a) ≤ Real.exp (a * x)} := fun x hx ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ha)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
        (f := fun x : ℝ ↦ Real.exp (a * x)) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (integrable_exp_mul_gaussianReal a) (Real.exp (a * a))
      have hint_eq : ∫ x, Real.exp (a * x) ∂gaussianReal 0 1 = Real.exp (a ^ 2 / 2) := by
        simpa [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] using
          congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) a
      rw [hint_eq] at hmarkov
      have hdiv : (gaussianReal 0 1).real {x : ℝ | Real.exp (a * a) ≤ Real.exp (a * x)} ≤
          Real.exp (a ^ 2 / 2) / Real.exp (a * a) :=
        (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
      refine (measureReal_mono hsub).trans (hdiv.trans_eq ?_)
      rw [← Real.exp_sub]
      congr 1
      ring
  rw [← ofReal_measureReal (μ := gaussianReal 0 1) (s := Set.Ici a)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma hasDerivAt_gaussianTailLowerAux (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(t / (t ^ 2 + 1)) * gaussianPDFReal 0 1 t)
      (((x ^ 4 + 2 * x ^ 2 - 1) / (x ^ 2 + 1) ^ 2) * gaussianPDFReal 0 1 x) x := by
  have hden : x ^ 2 + 1 ≠ 0 := by positivity
  have hd_rat : HasDerivAt (fun t : ℝ ↦ -(t / (t ^ 2 + 1)))
      (-(((1 : ℝ) * (x ^ 2 + 1) - x * (2 * x)) / (x ^ 2 + 1) ^ 2)) x := by
    have hd_num : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const (1 : ℝ))
    exact (hd_num.div hd_den hden).neg
  have hd_pdf : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    simpa [sub_zero, NNReal.coe_one, div_one] using
      TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
  refine (hd_rat.mul hd_pdf).congr_deriv ?_
  field_simp [hden]
  ring

private lemma tendsto_gaussianTailLowerAux_atTop :
    Tendsto (fun t : ℝ ↦ -(t / (t ^ 2 + 1)) * gaussianPDFReal 0 1 t) atTop (𝓝 0) := by
  have hrat : Tendsto (fun t : ℝ ↦ -(t / (t ^ 2 + 1))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ ↦ (t + t⁻¹)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_inv_atTop_zero)
    have hneg : Tendsto (fun t : ℝ ↦ -((t + t⁻¹)⁻¹)) atTop (𝓝 0) := by
      simpa using hinv.neg
    refine hneg.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [ht.ne']
  have hpdf : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ * (t * gaussianPDFReal 0 1 t)) atTop (𝓝 (0 * 0)) :=
      tendsto_inv_atTop_zero.mul
        (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
          atTop_le_cocompact)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [inv_mul_cancel_left₀ ht.ne']
  simpa using hrat.mul hpdf

/-- Standard Gaussian lower tail bound: for `0 < a`,
`ENNReal.ofReal ((a / (a ^ 2 + 1)) * gaussianPDFReal 0 1 a) ≤ gaussianReal 0 1 (Set.Ici a)`. -/
theorem gaussianPDFReal_mul_le_gaussianReal_Ici {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal ((a / (a ^ 2 + 1)) * gaussianPDFReal 0 1 a) ≤ gaussianReal 0 1 (Set.Ici a) := by
  let g : ℝ → ℝ := fun t ↦ -(t / (t ^ 2 + 1)) * gaussianPDFReal 0 1 t
  let g' : ℝ → ℝ := fun t ↦ ((t ^ 4 + 2 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2) * gaussianPDFReal 0 1 t
  have hg'_le : ∀ t ∈ Ioi a, g' t ≤ gaussianPDFReal 0 1 t := fun t ht ↦ by
    have ht_pos : 0 < t := ha.trans ht
    have hcoeff : (t ^ 4 + 2 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    exact mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 t) hcoeff
  have hg'_abs : ∀ t : ℝ, |g' t| ≤ gaussianPDFReal 0 1 t := fun t ↦ by
    have hcoeff : |(t ^ 4 + 2 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (t ^ 2 + 1) ^ 2),
        div_le_one (by positivity), abs_le]
      constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
    exact mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 t) hcoeff
  have hg'_int : IntegrableOn g' (Ioi a) := by
    refine ((integrable_gaussianPDFReal 0 1).integrableOn (s := Ioi a)).mono' ?_ ?_
    · exact ((by fun_prop : Measurable g').aestronglyMeasurable)
    · exact ae_of_all _ fun t ↦ by simpa [Real.norm_eq_abs] using hg'_abs t
  have hftc : ∫ t in Ioi a, g' t = 0 - g a :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hasDerivAt_gaussianTailLowerAux t) hg'_int tendsto_gaussianTailLowerAux_atTop
  have hle_Ioi : (a / (a ^ 2 + 1)) * gaussianPDFReal 0 1 a ≤
      ∫ t in Ioi a, gaussianPDFReal 0 1 t := by
    calc
      (a / (a ^ 2 + 1)) * gaussianPDFReal 0 1 a = 0 - g a := by simp [g]
      _ = ∫ t in Ioi a, g' t := hftc.symm
      _ ≤ ∫ t in Ioi a, gaussianPDFReal 0 1 t :=
        setIntegral_mono_on hg'_int (integrable_gaussianPDFReal 0 1).integrableOn
          measurableSet_Ioi hg'_le
  have hle_Ici : (a / (a ^ 2 + 1)) * gaussianPDFReal 0 1 a ≤
      ∫ t in Ici a, gaussianPDFReal 0 1 t := by
    rwa [integral_Ici_eq_integral_Ioi]
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ici a)]
  exact ENNReal.ofReal_le_ofReal hle_Ici

/-! ### 2. Derrida's REM Free-Energy Limit Function -/

/-- Limiting free-energy density of Derrida's Random-Energy Model as a function of the normalized
inverse temperature `u ≥ 0` (`u_c = √(2 log 2)`). -/
noncomputable def remFreeEnergyLimit (u : ℝ) : ℝ :=
  if u ≤ Real.sqrt (2 * Real.log 2) then 1 + u ^ 2 / (2 * Real.log 2)
  else 2 * u / Real.sqrt (2 * Real.log 2)

/-- Definitional unfolding of `remFreeEnergyLimit`. -/
theorem remFreeEnergyLimit_def (u : ℝ) :
    remFreeEnergyLimit u =
      if u ≤ Real.sqrt (2 * Real.log 2) then 1 + u ^ 2 / (2 * Real.log 2)
      else 2 * u / Real.sqrt (2 * Real.log 2) := by rfl

/-- In the high-temperature regime `u ≤ √(2 log 2)`,
`remFreeEnergyLimit u = 1 + u ^ 2 / (2 log 2)`. -/
@[grind =]
theorem remFreeEnergyLimit_of_le {u : ℝ} (hu : u ≤ Real.sqrt (2 * Real.log 2)) :
    remFreeEnergyLimit u = 1 + u ^ 2 / (2 * Real.log 2) := by
  rw [remFreeEnergyLimit_def, ite_eq_left hu]

/-- In the low-temperature frozen regime `√(2 log 2) < u`,
`remFreeEnergyLimit u = 2 * u / √(2 log 2)`. -/
@[grind =]
theorem remFreeEnergyLimit_of_gt {u : ℝ} (hu : Real.sqrt (2 * Real.log 2) < u) :
    remFreeEnergyLimit u = 2 * u / Real.sqrt (2 * Real.log 2) := by
  rw [remFreeEnergyLimit_def, ite_eq_right hu.not_ge]

/-- At zero inverse temperature, `remFreeEnergyLimit 0 = 1`. -/
@[simp, grind =]
theorem remFreeEnergyLimit_zero : remFreeEnergyLimit 0 = 1 := by
  rw [remFreeEnergyLimit_of_le (Real.sqrt_nonneg _)]
  simp

/-- Continuity of `remFreeEnergyLimit` across the phase transition `u_c = √(2 log 2)`. -/
theorem continuous_remFreeEnergyLimit : Continuous remFreeEnergyLimit := by
  have hlog2 : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos (by norm_num))
  have hsq : (Real.sqrt (2 * Real.log 2)) ^ 2 = 2 * Real.log 2 := Real.sq_sqrt hlog2.le
  rw [show remFreeEnergyLimit = fun u : ℝ ↦
      if u ≤ Real.sqrt (2 * Real.log 2) then 1 + u ^ 2 / (2 * Real.log 2)
      else 2 * u / Real.sqrt (2 * Real.log 2) from funext remFreeEnergyLimit_def]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro u hu
  rw [hu, hsq, div_self hlog2.ne']
  have hsqrt_ne : Real.sqrt (2 * Real.log 2) ≠ 0 := (Real.sqrt_pos.mpr hlog2).ne'
  field_simp [hsqrt_ne]
  ring

/-! ### 3. Finite-Size Jensen and Fractional-Moment Free-Energy Bounds -/

private lemma rpow_finset_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∑ i ∈ s, a i) ^ θ ≤ ∑ i ∈ s, a i ^ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hθ0.ne']
  | @insert j s hj ih =>
    have hj0 : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (Real.rpow_add_le_add_rpow hj0 (Finset.sum_nonneg hs0) hθ0.le hθ1).trans
      (add_le_add le_rfl (ih hs0))

private lemma sum_exp_pos_of_one_le {K : ℕ} (hK : 1 ≤ K) (f : Fin K → ℝ) :
    0 < ∑ i : Fin K, Real.exp (f i) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

private lemma mul_le_log_sum_exp {K : ℕ} (f : Fin K → ℝ) (i₀ : Fin K) :
    f i₀ ≤ Real.log (∑ i : Fin K, Real.exp (f i)) := by
  have hle : Real.exp (f i₀) ≤ ∑ i : Fin K, Real.exp (f i) :=
    Finset.single_le_sum (f := fun i ↦ Real.exp (f i))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle

private lemma abs_log_sum_exp_le {K : ℕ} (hK : 1 ≤ K) (c : ℝ) (x : Fin K → ℝ) :
    |Real.log (∑ i : Fin K, Real.exp (c * x i))| ≤
      Real.log (K : ℝ) + |c| * ∑ i : Fin K, |x i| := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogK_nonneg : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK1
  have hsum_pos : 0 < ∑ i : Fin K, Real.exp (c * x i) := sum_exp_pos_of_one_le hK _
  have hsum_abs_nonneg : 0 ≤ |c| * ∑ i : Fin K, |x i| :=
    mul_nonneg (abs_nonneg c) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hi₀ : Fin K := ⟨0, by omega⟩
    have hlow : c * x hi₀ ≤ Real.log (∑ i : Fin K, Real.exp (c * x i)) :=
      mul_le_log_sum_exp (fun i ↦ c * x i) hi₀
    have habs_i₀ : -(c * x hi₀) ≤ |c| * ∑ i : Fin K, |x i| := by
      calc
        -(c * x hi₀) ≤ |c * x hi₀| := neg_le_abs _
        _ = |c| * |x hi₀| := abs_mul c (x hi₀)
        _ ≤ |c| * ∑ i : Fin K, |x i| :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j ↦ |x j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ hi₀)) (abs_nonneg c)
    linarith
  · have hterm : ∀ i : Fin K, Real.exp (c * x i) ≤ Real.exp (|c| * ∑ j : Fin K, |x j|) := fun i ↦ by
      refine Real.exp_le_exp.mpr ?_
      calc
        c * x i ≤ |c * x i| := le_abs_self _
        _ = |c| * |x i| := abs_mul c (x i)
        _ ≤ |c| * ∑ j : Fin K, |x j| :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j ↦ |x j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg c)
    have hsum_le : ∑ i : Fin K, Real.exp (c * x i) ≤
        (K : ℝ) * Real.exp (|c| * ∑ j : Fin K, |x j|) := by
      calc
        ∑ i : Fin K, Real.exp (c * x i) ≤ ∑ _ : Fin K, Real.exp (|c| * ∑ j : Fin K, |x j|) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (K : ℝ) * Real.exp (|c| * ∑ j : Fin K, |x j|) := by simp
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    calc
      Real.log (∑ i : Fin K, Real.exp (c * x i))
          ≤ Real.log ((K : ℝ) * Real.exp (|c| * ∑ j : Fin K, |x j|)) :=
            Real.log_le_log hsum_pos hsum_le
      _ = Real.log (K : ℝ) + |c| * ∑ j : Fin K, |x j| := by
            rw [Real.log_mul hK_pos.ne' (Real.exp_pos _).ne', Real.log_exp]

private lemma memLp_log_sum_exp_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K)
    {X : Fin K → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (c : ℝ) :
    MemLp (fun ω ↦ Real.log (∑ i : Fin K, Real.exp (c * X i ω))) 2 P := by
  have haes : AEStronglyMeasurable
      (fun ω ↦ Real.log (∑ i : Fin K, Real.exp (c * X i ω))) P := by
    refine Real.measurable_log.comp_aemeasurable ?_ |>.aestronglyMeasurable
    refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact Real.measurable_exp.comp_aemeasurable ((hX i).aemeasurable.const_mul c)
  have hdom : MemLp (fun ω ↦ Real.log (K : ℝ) + |c| * ∑ i : Fin K, |X i ω|) 2 P := by
    refine (memLp_const (Real.log (K : ℝ))).add ?_
    refine MemLp.const_mul ?_ |c|
    refine memLp_finsetSum (Finset.univ : Finset (Fin K)) fun i _ ↦ ?_
    exact ((hX i).memLp (memLp_id_gaussianReal 2)).norm
  refine hdom.mono' haes (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_log_sum_exp_le hK c (fun i ↦ X i ω)

private lemma integrable_exp_mul_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * Y ω)) P := by
  have h : Integrable (fun x : ℝ ↦ Real.exp (c * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal c
  simpa [Function.comp_def] using hY.integrable_comp h

private lemma integral_exp_mul_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) (c : ℝ) :
    ∫ ω, Real.exp (c * Y ω) ∂P = Real.exp (c ^ 2 / 2) := by
  have hcomp : ∫ ω, ((fun x : ℝ ↦ Real.exp (c * x)) ∘ Y) ω ∂P =
      ∫ x, Real.exp (c * x) ∂gaussianReal 0 1 :=
    hY.integral_comp (by fun_prop)
  simpa [Function.comp_def, mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] using
    hcomp.trans (congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) c)

/-- Finite-size Jensen upper bound for the expected log-partition function of `K ≥ 1` standard
Gaussian random variables: `𝔼[log ∑_{i=1}^K exp(u X_i)] ≤ log K + u² / 2`. -/
theorem integral_log_sum_exp_gaussian_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K)
    {X : Fin K → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (u : ℝ) :
    ∫ ω, Real.log (∑ i : Fin K, Real.exp (u * X i ω)) ∂P ≤ Real.log (K : ℝ) + u ^ 2 / 2 := by
  let Z : Ω → ℝ := fun ω ↦ ∑ i : Fin K, Real.exp (u * X i ω)
  let L : Ω → ℝ := fun ω ↦ Real.log (Z ω)
  have hZ_pos : ∀ ω, 0 < Z ω := fun ω ↦ sum_exp_pos_of_one_le hK _
  have hZ_int : Integrable Z P :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_exp_mul_of_hasLaw_gaussian (hX i) u
  have hL_int : Integrable L P := (memLp_log_sum_exp_gaussian hK hX u).integrable one_le_two
  have hexp_L : Real.exp ∘ L = Z := funext fun ω ↦ Real.exp_log (hZ_pos ω)
  have hjensen : Real.exp (∫ ω, L ω ∂P) ≤ ∫ ω, Z ω ∂P := by
    have h := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) hL_int (by rw [hexp_L]; exact hZ_int)
    convert h using 2
    exact funext fun ω ↦ (Real.exp_log (hZ_pos ω)).symm
  have hEZ : ∫ ω, Z ω ∂P = (K : ℝ) * Real.exp (u ^ 2 / 2) := by
    simp only [Z]
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_exp_mul_of_hasLaw_gaussian (hX i) u]
    simp_rw [integral_exp_mul_of_hasLaw_gaussian (hX _) u]
    simp
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hEZ_pos : 0 < ∫ ω, Z ω ∂P := by
    rw [hEZ]
    positivity
  calc
    ∫ ω, L ω ∂P = Real.log (Real.exp (∫ ω, L ω ∂P)) := (Real.log_exp _).symm
    _ ≤ Real.log (∫ ω, Z ω ∂P) := Real.log_le_log (Real.exp_pos _) hjensen
    _ = Real.log ((K : ℝ) * Real.exp (u ^ 2 / 2)) := by rw [hEZ]
    _ = Real.log (K : ℝ) + u ^ 2 / 2 := by
          rw [Real.log_mul hK_pos.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- Finite-size fractional-moment upper bound (`0 < θ ≤ 1`) for the expected log-partition
function of `K ≥ 1` standard Gaussian random variables:
`𝔼[log ∑_{i=1}^K exp(u X_i)] ≤ (log K + (θ u)² / 2) / θ`. -/
theorem integral_log_sum_exp_gaussian_le_of_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K)
    {X : Fin K → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (u : ℝ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫ ω, Real.log (∑ i : Fin K, Real.exp (u * X i ω)) ∂P ≤
      (Real.log (K : ℝ) + (θ * u) ^ 2 / 2) / θ := by
  let L : Ω → ℝ := fun ω ↦ Real.log (∑ i : Fin K, Real.exp (u * X i ω))
  let R : Ω → ℝ := fun ω ↦ Real.log (∑ i : Fin K, Real.exp ((θ * u) * X i ω)) / θ
  have hL_int : Integrable L P := (memLp_log_sum_exp_gaussian hK hX u).integrable one_le_two
  have hR_int : Integrable R P :=
    ((memLp_log_sum_exp_gaussian hK hX (θ * u)).integrable one_le_two).div_const θ
  have hpt : ∀ ω, L ω ≤ R ω := fun ω ↦ by
    have hZ_pos : 0 < ∑ i : Fin K, Real.exp (u * X i ω) := sum_exp_pos_of_one_le hK _
    have hrpow : (∑ i : Fin K, Real.exp (u * X i ω)) ^ θ ≤
        ∑ i : Fin K, Real.exp ((θ * u) * X i ω) := by
      refine (rpow_finset_sum_le_sum_rpow Finset.univ
        (fun _ _ ↦ (Real.exp_pos _).le) hθ0 hθ1).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.exp_mul]
      congr 1
      ring
    have hlog_le : θ * L ω ≤ Real.log (∑ i : Fin K, Real.exp ((θ * u) * X i ω)) := by
      calc
        θ * L ω = Real.log ((∑ i : Fin K, Real.exp (u * X i ω)) ^ θ) :=
          (Real.log_rpow hZ_pos θ).symm
        _ ≤ Real.log (∑ i : Fin K, Real.exp ((θ * u) * X i ω)) :=
          Real.log_le_log (Real.rpow_pos_of_pos hZ_pos θ) hrpow
    exact (le_div_iff₀' hθ0).mpr hlog_le
  calc
    ∫ ω, L ω ∂P ≤ ∫ ω, R ω ∂P := integral_mono hL_int hR_int hpt
    _ = (∫ ω, Real.log (∑ i : Fin K, Real.exp ((θ * u) * X i ω)) ∂P) / θ := integral_div θ _
    _ ≤ (Real.log (K : ℝ) + (θ * u) ^ 2 / 2) / θ :=
          div_le_div_of_nonneg_right (integral_log_sum_exp_gaussian_le hK hX (θ * u)) hθ0.le

/-! ### 4. Derrida's Thermodynamic Limit for the REM Free-Energy Density -/

private lemma remFreeEnergyDensity_le_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {X : Fin (2 ^ N) → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (u : ℝ) :
    (∫ ω, Real.log (∑ i : Fin (2 ^ N), Real.exp (Real.sqrt (N : ℝ) * u * X i ω)) ∂P) /
        ((N : ℝ) * Real.log 2) ≤
      remFreeEnergyLimit u := by
  have hK : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < (N : ℝ) * Real.log 2 := mul_pos hN_pos hlog2_pos
  have hlogK : Real.log ((2 ^ N : ℕ) : ℝ) = (N : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hsqN : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  by_cases hu_le : u ≤ Real.sqrt (2 * Real.log 2)
  · rw [remFreeEnergyLimit_of_le hu_le, div_le_iff₀ hden_pos]
    calc
      ∫ ω, Real.log (∑ i : Fin (2 ^ N), Real.exp (Real.sqrt (N : ℝ) * u * X i ω)) ∂P
          ≤ Real.log ((2 ^ N : ℕ) : ℝ) + (Real.sqrt (N : ℝ) * u) ^ 2 / 2 :=
            integral_log_sum_exp_gaussian_le hK hX (Real.sqrt (N : ℝ) * u)
      _ = (N : ℝ) * Real.log 2 + (N : ℝ) * u ^ 2 / 2 := by
            rw [hlogK, mul_pow, hsqN]
      _ = (1 + u ^ 2 / (2 * Real.log 2)) * ((N : ℝ) * Real.log 2) := by
            field_simp [hlog2_pos.ne']
  · push Not at hu_le
    rw [remFreeEnergyLimit_of_gt hu_le, div_le_iff₀ hden_pos]
    set uc : ℝ := Real.sqrt (2 * Real.log 2)
    have huc_pos : 0 < uc := Real.sqrt_pos.mpr (by positivity)
    have hu_pos : 0 < u := huc_pos.trans hu_le
    set θ : ℝ := uc / u
    have hθ0 : 0 < θ := div_pos huc_pos hu_pos
    have hθ1 : θ ≤ 1 := (div_le_one hu_pos).mpr hu_le.le
    have hθu : θ * (Real.sqrt (N : ℝ) * u) = Real.sqrt (N : ℝ) * uc := by
      simp only [θ]
      field_simp [hu_pos.ne']
    have huc_sq : uc ^ 2 = 2 * Real.log 2 := Real.sq_sqrt (by positivity)
    calc
      ∫ ω, Real.log (∑ i : Fin (2 ^ N), Real.exp (Real.sqrt (N : ℝ) * u * X i ω)) ∂P
          ≤ (Real.log ((2 ^ N : ℕ) : ℝ) + (θ * (Real.sqrt (N : ℝ) * u)) ^ 2 / 2) / θ :=
            integral_log_sum_exp_gaussian_le_of_rpow hK hX (Real.sqrt (N : ℝ) * u) hθ0 hθ1
      _ = ((N : ℝ) * Real.log 2 + (Real.sqrt (N : ℝ) * uc) ^ 2 / 2) / (uc / u) := by
            rw [hlogK, hθu]
      _ = ((N : ℝ) * Real.log 2 + (N : ℝ) * (2 * Real.log 2) / 2) / (uc / u) := by
            rw [mul_pow, hsqN, huc_sq]
      _ = (2 * u / uc) * ((N : ℝ) * Real.log 2) := by
            field_simp [huc_pos.ne', hu_pos.ne']
            ring

private lemma integral_indicator_mul_abs_le_sqrt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω * |Y ω| ∂P ≤ Real.sqrt (P.real A) := by
  let f : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  let g : Ω → ℝ := fun ω ↦ |Y ω|
  have hf_mem : MemLp f (ENNReal.ofReal 2) P := by
    have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    rw [h2]
    exact memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top P A))
  have hg_mem : MemLp g (ENNReal.ofReal 2) P := by
    have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    rw [h2]
    exact (hY.memLp (memLp_id_gaussianReal 2)).norm
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    (ae_of_all _ fun ω ↦ abs_nonneg (Y ω)) hf_mem hg_mem
  have hf_sq : ∫ ω, f ω ^ (2 : ℝ) ∂P = P.real A := by
    have hpt : (fun ω ↦ f ω ^ (2 : ℝ)) = A.indicator 1 := funext fun ω ↦ by
      by_cases hω : ω ∈ A <;> simp [f, hω]
    rw [hpt, MeasureTheory.integral_indicator_one hA]
  have hg_sq : ∫ ω, g ω ^ (2 : ℝ) ∂P = 1 := by
    have hpt : (fun ω ↦ g ω ^ (2 : ℝ)) = (fun x : ℝ ↦ x ^ (2 : ℕ)) ∘ Y := funext fun ω ↦ by
      simp [g]
    rw [hpt, hY.integral_comp (by fun_prop)]
    have hvar := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    rw [variance_id_gaussianReal] at hvar
    simp [integral_id_gaussianReal] at hvar
    linarith
  rw [hf_sq, hg_sq, Real.one_rpow, mul_one, ← Real.sqrt_eq_rpow] at hcs
  exact hcs

private lemma le_integral_log_sum_exp_of_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} (hK : 1 ≤ K) {X : Fin K → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (c : ℝ)
    {A : Set Ω} (hA : MeasurableSet A) {m : ℝ}
    (hm : ∀ ω ∈ Aᶜ, m ≤ Real.log (∑ i : Fin K, Real.exp (c * X i ω))) :
    m * (1 - P.real A) - |c| * Real.sqrt (P.real A) ≤
      ∫ ω, Real.log (∑ i : Fin K, Real.exp (c * X i ω)) ∂P := by
  let i₀ : Fin K := ⟨0, by omega⟩
  let L : Ω → ℝ := fun ω ↦ Real.log (∑ i : Fin K, Real.exp (c * X i ω))
  let R : Ω → ℝ := fun ω ↦
    m * Aᶜ.indicator (fun _ ↦ (1 : ℝ)) ω - |c| * (A.indicator (fun _ ↦ (1 : ℝ)) ω * |X i₀ ω|)
  have hpt : ∀ ω, R ω ≤ L ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · have hnot : ω ∉ Aᶜ := not_not.mpr hω
      simp only [R, Set.indicator_of_mem hω, Set.indicator_of_notMem hnot, mul_zero, zero_sub,
        one_mul]
      have hlow : c * X i₀ ω ≤ L ω := mul_le_log_sum_exp (fun i ↦ c * X i ω) i₀
      have habs : -(c * X i₀ ω) ≤ |c| * |X i₀ ω| := by
        calc
          -(c * X i₀ ω) ≤ |c * X i₀ ω| := neg_le_abs _
          _ = |c| * |X i₀ ω| := abs_mul c (X i₀ ω)
      linarith
    · have hmem : ω ∈ Aᶜ := hω
      simp only [R, Set.indicator_of_notMem hω, Set.indicator_of_mem hmem, mul_one, zero_mul]
      linarith [hm ω hmem]
  have hL_int : Integrable L P := (memLp_log_sum_exp_gaussian hK hX c).integrable one_le_two
  have h1_int : Integrable (Aᶜ.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hA.compl
  have h2_int : Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * |X i₀ ω|) P := by
    have hdom : Integrable (fun ω ↦ |X i₀ ω|) P :=
      ((hX i₀).memLp (memLp_id_gaussianReal 1)).norm.integrable le_rfl
    refine hdom.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact ((integrable_const (1 : ℝ)).indicator hA).aestronglyMeasurable.mul
        hdom.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) (abs_nonneg _))]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (by by_cases h : ω ∈ A <;> simp [h])
  have hR_int : Integrable R P := (h1_int.const_mul m).sub (h2_int.const_mul |c|)
  have hint_R : ∫ ω, R ω ∂P =
      m * (1 - P.real A) - |c| * ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω * |X i₀ ω| ∂P := by
    simp only [R]
    rw [integral_sub (h1_int.const_mul m) (h2_int.const_mul |c|), integral_const_mul,
      integral_const_mul]
    congr 2
    change ∫ ω, Aᶜ.indicator 1 ω ∂P = 1 - P.real A
    rw [MeasureTheory.integral_indicator_one hA.compl, MeasureTheory.probReal_compl_eq_one_sub hA]
  calc
    m * (1 - P.real A) - |c| * Real.sqrt (P.real A)
        ≤ m * (1 - P.real A) - |c| * ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω * |X i₀ ω| ∂P := by
          gcongr
          exact integral_indicator_mul_abs_le_sqrt (hX i₀) hA
    _ = ∫ ω, R ω ∂P := hint_R.symm
    _ ≤ ∫ ω, L ω ∂P := integral_mono hR_int hL_int hpt

private noncomputable def truncExp (c x : ℝ) : ℝ :=
  (Set.Iic c).indicator (fun t ↦ Real.exp (c * t)) x

private lemma measurable_truncExp (c : ℝ) : Measurable (truncExp c) :=
  (by fun_prop : Measurable (fun t : ℝ ↦ Real.exp (c * t))).indicator measurableSet_Iic

private lemma integral_gaussianPDFReal_Iic_zero :
    ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 x = 1 / 2 := by
  have hneg_even : ∀ x : ℝ, gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := fun x ↦ by
    simp [gaussianPDFReal_def]
  have h_eq_Ioi : ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 x =
      ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 x := by
    calc
      ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 x
          = ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 (-x) := by simp_rw [hneg_even]
      _ = ∫ x in Set.Ioi (-0 : ℝ), gaussianPDFReal 0 1 x :=
            integral_comp_neg_Iic 0 (gaussianPDFReal 0 1)
      _ = ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 x := by simp
  have hsum : (∫ x in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 x) +
      (∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 x) = 1 := by
    rw [← Set.compl_Iic,
      MeasureTheory.integral_add_compl measurableSet_Iic (integrable_gaussianPDFReal 0 1),
      integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  linarith

private lemma gaussianPDFReal_mul_exp_eq (c x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (c * x) =
      Real.exp (c ^ 2 / 2) * gaussianPDFReal 0 1 (x - c) := by
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  calc
    (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (c * x)
        = (√(2 * π))⁻¹ * (Real.exp (-x ^ 2 / 2) * Real.exp (c * x)) := by ring
    _ = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2 + c * x) := by rw [← Real.exp_add]
    _ = (√(2 * π))⁻¹ * Real.exp (c ^ 2 / 2 + -(x - c) ^ 2 / 2) := by
          congr 2
          ring
    _ = (√(2 * π))⁻¹ * (Real.exp (c ^ 2 / 2) * Real.exp (-(x - c) ^ 2 / 2)) := by
          rw [Real.exp_add]
    _ = Real.exp (c ^ 2 / 2) * ((√(2 * π))⁻¹ * Real.exp (-(x - c) ^ 2 / 2)) := by ring

private lemma integral_truncExp_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) (c : ℝ) :
    ∫ ω, truncExp c (Y ω) ∂P = Real.exp (c ^ 2 / 2) / 2 := by
  have hcomp : ∫ ω, truncExp c (Y ω) ∂P = ∫ x, truncExp c x ∂gaussianReal 0 1 :=
    hY.integral_comp (measurable_truncExp c).aestronglyMeasurable
  rw [hcomp, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • truncExp c x) =
      fun x : ℝ ↦ Real.exp (c ^ 2 / 2) *
        ((Set.Iic (0 : ℝ)).indicator (gaussianPDFReal 0 1)) (x - c) := funext fun x ↦ by
    simp only [smul_eq_mul, truncExp, Set.indicator_apply, Set.mem_Iic, sub_nonpos]
    split_ifs with hx
    · rw [gaussianPDFReal_mul_exp_eq]
    · ring
  rw [hpt, integral_const_mul, MeasureTheory.integral_sub_right_eq_self
    ((Set.Iic (0 : ℝ)).indicator (gaussianPDFReal 0 1)) c,
    MeasureTheory.integral_indicator measurableSet_Iic, integral_gaussianPDFReal_Iic_zero]
  ring

private lemma integral_truncExp_sq_le_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) {c : ℝ} (hc : 0 ≤ c) :
    ∫ ω, (truncExp c (Y ω)) ^ 2 ∂P ≤ Real.exp (3 * c ^ 2 / 2) := by
  have hcomp : ∫ ω, (truncExp c (Y ω)) ^ 2 ∂P = ∫ x, (truncExp c x) ^ 2 ∂gaussianReal 0 1 :=
    hY.integral_comp ((measurable_truncExp c).pow_const 2).aestronglyMeasurable
  rw [hcomp, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • (truncExp c x) ^ 2) =
      fun x : ℝ ↦ Real.exp (2 * c ^ 2) *
        ((Set.Iic (-c)).indicator (gaussianPDFReal 0 1)) (x - 2 * c) := funext fun x ↦ by
    have hmem : x ≤ c ↔ x - 2 * c ≤ -c := by constructor <;> intro h <;> linarith
    simp only [smul_eq_mul, truncExp, Set.indicator_apply, Set.mem_Iic, hmem]
    split_ifs with hx
    · have hsq : (Real.exp (c * x)) ^ 2 = Real.exp ((2 * c) * x) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hsq, gaussianPDFReal_mul_exp_eq]
      congr 2
      ring
    · ring
  have hneg_even : ∀ x : ℝ, gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := fun x ↦ by
    simp [gaussianPDFReal_def]
  have hshift : ∫ x, ((Set.Iic (-c)).indicator (gaussianPDFReal 0 1)) (x - 2 * c) =
      (gaussianReal 0 1).real (Set.Ici c) := by
    rw [MeasureTheory.integral_sub_right_eq_self
      ((Set.Iic (-c)).indicator (gaussianPDFReal 0 1)) (2 * c),
      MeasureTheory.integral_indicator measurableSet_Iic]
    have hsym : ∫ x in Set.Iic (-c), gaussianPDFReal 0 1 x =
        ∫ x in Set.Ici c, gaussianPDFReal 0 1 x := by
      calc
        ∫ x in Set.Iic (-c), gaussianPDFReal 0 1 x
            = ∫ x in Set.Iic (-c), gaussianPDFReal 0 1 (-x) := by simp_rw [hneg_even]
        _ = ∫ x in Set.Ioi (-(-c)), gaussianPDFReal 0 1 x :=
              integral_comp_neg_Iic (-c) (gaussianPDFReal 0 1)
        _ = ∫ x in Set.Ici c, gaussianPDFReal 0 1 x := by
              rw [neg_neg, ← MeasureTheory.integral_Ici_eq_integral_Ioi]
    rw [hsym, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ici c),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ ↦
        gaussianPDFReal_nonneg 0 1 x)]
  have htail : (gaussianReal 0 1).real (Set.Ici c) ≤ Real.exp (-c ^ 2 / 2) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (gaussianReal_Ici_le_exp hc)
    simpa [measureReal_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h1
  rw [hpt, integral_const_mul, hshift]
  calc
    Real.exp (2 * c ^ 2) * (gaussianReal 0 1).real (Set.Ici c)
        ≤ Real.exp (2 * c ^ 2) * Real.exp (-c ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
    _ = Real.exp (3 * c ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring

private lemma highTemp_prob_bad_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} (hK : 1 ≤ K) {X : Fin K → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hX_meas : ∀ i, Measurable (X i)) {c : ℝ} (hc : 0 ≤ c) :
    let Z_tilde : Ω → ℝ := fun ω ↦ ∑ i : Fin K, truncExp c (X i ω)
    let μ : ℝ := (K : ℝ) * Real.exp (c ^ 2 / 2) / 2
    P.real {ω | Z_tilde ω ≤ μ / 2} ≤ 16 * Real.exp (c ^ 2 / 2) / (K : ℝ) := by
  intro Z_tilde μ
  let T : Fin K → Ω → ℝ := fun i ω ↦ truncExp c (X i ω)
  have hT_meas : ∀ i, Measurable (T i) := fun i ↦ (measurable_truncExp c).comp (hX_meas i)
  have hT_bound : ∀ i ω, ‖T i ω‖ ≤ Real.exp (c ^ 2) := fun i ω ↦ by
    have hnonneg : 0 ≤ T i ω :=
      Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) (X i ω)
    rw [Real.norm_of_nonneg hnonneg]
    simp only [T, truncExp, Set.indicator_apply, Set.mem_Iic]
    split_ifs with hx
    · exact Real.exp_le_exp.mpr (by nlinarith)
    · exact (Real.exp_pos _).le
  have hT_mem : ∀ i, MemLp (T i) 2 P := fun i ↦
    MemLp.of_bound (hT_meas i).aestronglyMeasurable (Real.exp (c ^ 2))
      (ae_of_all _ (hT_bound i))
  have hT_indep : iIndepFun T P :=
    h_indep.comp (fun _ ↦ truncExp c) (fun _ ↦ measurable_truncExp c)
  have hZ_eq : Z_tilde = ∑ i : Fin K, T i := funext fun ω ↦ by simp [Z_tilde, T]
  have hvar_sum : variance Z_tilde P = ∑ i : Fin K, variance (T i) P := by
    rw [hZ_eq]
    exact IndepFun.variance_sum (fun i _ ↦ hT_mem i)
      (fun i _ j _ hij ↦ hT_indep.indepFun hij)
  have hvar_le : variance Z_tilde P ≤ (K : ℝ) * Real.exp (3 * c ^ 2 / 2) := by
    rw [hvar_sum]
    calc
      ∑ i : Fin K, variance (T i) P ≤ ∑ _ : Fin K, Real.exp (3 * c ^ 2 / 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (variance_le_expectation_sq (hT_mem i).aestronglyMeasurable).trans
          (integral_truncExp_sq_le_of_hasLaw (hX i) hc)
      _ = (K : ℝ) * Real.exp (3 * c ^ 2 / 2) := by simp
  have hEZ : ∫ ω, Z_tilde ω ∂P = μ := by
    simp only [Z_tilde, μ]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hT_mem i).integrable one_le_two]
    simp only [T]
    simp_rw [integral_truncExp_of_hasLaw (hX _) c]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hμ_pos : 0 < μ := by
    simp only [μ]
    positivity
  have hsub : {ω | Z_tilde ω ≤ μ / 2} ⊆ {ω | μ / 2 ≤ |Z_tilde ω - ∫ ω', Z_tilde ω' ∂P|} := by
    intro ω hω
    rw [hEZ]
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hle : μ / 2 ≤ -(Z_tilde ω - μ) := by linarith
    exact hle.trans (neg_le_abs _)
  have hcheb := meas_ge_le_variance_div_sq
    (memLp_finsetSum (Finset.univ : Finset (Fin K)) fun i _ ↦ hT_mem i)
    (half_pos hμ_pos)
  have hZ_fun : (fun a ↦ ∑ i, T i a) = Z_tilde := rfl
  rw [hZ_fun] at hcheb
  have hreal_cheb : P.real {ω | Z_tilde ω ≤ μ / 2} ≤ variance Z_tilde P / (μ / 2) ^ 2 := by
    refine (measureReal_mono hsub).trans ?_
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    simpa [measureReal_def, ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
      using h1
  refine hreal_cheb.trans ?_
  calc
    variance Z_tilde P / (μ / 2) ^ 2
        ≤ ((K : ℝ) * Real.exp (3 * c ^ 2 / 2)) / (μ / 2) ^ 2 :=
          div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
    _ = 16 * Real.exp (c ^ 2 / 2) / (K : ℝ) := by
          have hexp_sq : (Real.exp (c ^ 2 / 2)) ^ 2 = Real.exp (c ^ 2) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
          have hexp_split : Real.exp (3 * c ^ 2 / 2) =
              Real.exp (c ^ 2) * Real.exp (c ^ 2 / 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
          simp only [μ]
          have hden_ne : (((K : ℝ) * Real.exp (c ^ 2 / 2) / 2) / 2) ^ 2 ≠ 0 := by positivity
          calc
            ((K : ℝ) * Real.exp (3 * c ^ 2 / 2)) /
                (((K : ℝ) * Real.exp (c ^ 2 / 2) / 2) / 2) ^ 2
                = ((K : ℝ) * (Real.exp (c ^ 2) * Real.exp (c ^ 2 / 2))) /
                    ((K : ℝ) ^ 2 * Real.exp (c ^ 2) / 16) := by
                      rw [hexp_split]
                      congr 1
                      calc
                        (((K : ℝ) * Real.exp (c ^ 2 / 2) / 2) / 2) ^ 2
                            = (K : ℝ) ^ 2 * (Real.exp (c ^ 2 / 2)) ^ 2 / 16 := by ring
                        _ = (K : ℝ) ^ 2 * Real.exp (c ^ 2) / 16 := by rw [hexp_sq]
            _ = 16 * Real.exp (c ^ 2 / 2) / (K : ℝ) := by
                  field_simp [hK_pos.ne', (Real.exp_pos (c ^ 2)).ne']

private lemma highTemp_remFreeEnergyDensity_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} (hN : 2 ≤ N) {X : Fin (2 ^ N) → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hX_meas : ∀ i, Measurable (X i)) {u : ℝ} (hu : 0 ≤ u) :
    let p_bad : ℝ := 16 * Real.exp (-(N : ℝ) * (Real.log 2 - u ^ 2 / 2))
    (1 + u ^ 2 / (2 * Real.log 2) - Real.log 4 / ((N : ℝ) * Real.log 2)) * (1 - p_bad) -
        (u / (Real.sqrt (N : ℝ) * Real.log 2)) * Real.sqrt p_bad ≤
      (∫ ω, Real.log (∑ i : Fin (2 ^ N), Real.exp (Real.sqrt (N : ℝ) * u * X i ω)) ∂P) /
        ((N : ℝ) * Real.log 2) := by
  intro p_bad
  have hK : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  set c : ℝ := Real.sqrt (N : ℝ) * u
  have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) hu
  let Z_tilde : Ω → ℝ := fun ω ↦ ∑ i : Fin (2 ^ N), truncExp c (X i ω)
  let μ : ℝ := ((2 ^ N : ℕ) : ℝ) * Real.exp (c ^ 2 / 2) / 2
  let A : Set Ω := {ω | Z_tilde ω ≤ μ / 2}
  have hZ_tilde_meas : Measurable Z_tilde :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_truncExp c).comp (hX_meas i)
  have hA_meas : MeasurableSet A := measurableSet_le hZ_tilde_meas measurable_const
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < (N : ℝ) * Real.log 2 := mul_pos hN_pos hlog2_pos
  have hsqN : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hc_sq : c ^ 2 = (N : ℝ) * u ^ 2 := by
    simp only [c, mul_pow, hsqN]
  have h2N_eq : ((2 ^ N : ℕ) : ℝ) = Real.exp ((N : ℝ) * Real.log 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
    ring_nf
  have hp_bad_eq : 16 * Real.exp (c ^ 2 / 2) / ((2 ^ N : ℕ) : ℝ) = p_bad := by
    simp only [p_bad, hc_sq, h2N_eq]
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hPA_le : P.real A ≤ p_bad := by
    rw [← hp_bad_eq]
    exact highTemp_prob_bad_le hK h_indep hX hX_meas hc
  have hμ_half_pos : 0 < μ / 2 := by
    simp only [μ]
    positivity
  have hm_on_compl : ∀ ω ∈ Aᶜ,
      Real.log (μ / 2) ≤ Real.log (∑ i : Fin (2 ^ N), Real.exp (c * X i ω)) := by
    intro ω hω
    have hgt : μ / 2 < Z_tilde ω := not_le.mp hω
    have hle_sum : Z_tilde ω ≤ ∑ i : Fin (2 ^ N), Real.exp (c * X i ω) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hx : X i ω ≤ c <;> simp [truncExp, hx, (Real.exp_pos _).le]
    exact Real.log_le_log hμ_half_pos (hgt.le.trans hle_sum)
  have hlow := le_integral_log_sum_exp_of_event hK hX c hA_meas hm_on_compl
  have hlog_μ_half : Real.log (μ / 2) =
      (N : ℝ) * Real.log 2 + (N : ℝ) * u ^ 2 / 2 - Real.log 4 := by
    have hμ_eq : μ / 2 = (((2 ^ N : ℕ) : ℝ) * Real.exp (c ^ 2 / 2)) / 4 := by
      simp only [μ]
      ring
    have h2N_pos : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
    rw [hμ_eq, Real.log_div (by positivity) (by norm_num),
      Real.log_mul h2N_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
      Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, hc_sq]
  have hm_nonneg : 0 ≤ Real.log (μ / 2) := by
    rw [hlog_μ_half]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : 2 * Real.log 2 ≤ (N : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hN2 hlog2_pos.le
    have h2 : 0 ≤ (N : ℝ) * u ^ 2 / 2 := by positivity
    linarith
  have hstep1 : Real.log (μ / 2) * (1 - p_bad) - |c| * Real.sqrt p_bad ≤
      Real.log (μ / 2) * (1 - P.real A) - |c| * Real.sqrt (P.real A) := by
    have h1 : Real.log (μ / 2) * (1 - p_bad) ≤ Real.log (μ / 2) * (1 - P.real A) :=
      mul_le_mul_of_nonneg_left (by linarith) hm_nonneg
    have h2 : |c| * Real.sqrt (P.real A) ≤ |c| * Real.sqrt p_bad :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPA_le) (abs_nonneg c)
    linarith
  rw [le_div_iff₀ hden_pos]
  calc
    ((1 + u ^ 2 / (2 * Real.log 2) - Real.log 4 / ((N : ℝ) * Real.log 2)) * (1 - p_bad) -
        (u / (Real.sqrt (N : ℝ) * Real.log 2)) * Real.sqrt p_bad) * ((N : ℝ) * Real.log 2)
        = Real.log (μ / 2) * (1 - p_bad) - |c| * Real.sqrt p_bad := by
          rw [hlog_μ_half, abs_of_nonneg hc]
          simp only [c]
          have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
          calc
            ((1 + u ^ 2 / (2 * Real.log 2) - Real.log 4 / ((N : ℝ) * Real.log 2)) * (1 - p_bad) -
                (u / (Real.sqrt (N : ℝ) * Real.log 2)) * Real.sqrt p_bad) * ((N : ℝ) * Real.log 2)
                = ((1 + u ^ 2 / (2 * Real.log 2) - Real.log 4 / ((N : ℝ) * Real.log 2)) *
                    ((N : ℝ) * Real.log 2)) * (1 - p_bad) -
                    (u * ((N : ℝ) / Real.sqrt (N : ℝ))) * Real.sqrt p_bad := by
                      field_simp [hlog2_pos.ne', hN_pos.ne', hsqrtN_ne]
            _ = ((N : ℝ) * Real.log 2 + (N : ℝ) * u ^ 2 / 2 - Real.log 4) * (1 - p_bad) -
                  (Real.sqrt (N : ℝ) * u) * Real.sqrt p_bad := by
                    have hdiv_sqrt : (N : ℝ) / Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) := by
                      rw [div_eq_iff hsqrtN_ne, ← sq, hsqN]
                    rw [hdiv_sqrt]
                    field_simp [hlog2_pos.ne', hN_pos.ne']
    _ ≤ Real.log (μ / 2) * (1 - P.real A) - |c| * Real.sqrt (P.real A) := hstep1
    _ ≤ ∫ ω, Real.log (∑ i : Fin (2 ^ N), Real.exp (Real.sqrt (N : ℝ) * u * X i ω)) ∂P := hlow

private lemma lowTemp_prob_bad_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {X : Fin (2 ^ N) → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hX_meas : ∀ i, Measurable (X i)) {ε : ℝ} (hε1 : ε < 1) :
    let a : ℝ := Real.sqrt (2 * (1 - ε) * (N : ℝ) * Real.log 2)
    let p : ℝ := (a / (a ^ 2 + 1)) * gaussianPDFReal 0 1 a
    P.real (⋂ i : Fin (2 ^ N), {ω | X i ω < a}) ≤ Real.exp (-(((2 ^ N : ℕ) : ℝ) * p)) := by
  intro a p
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hp_nonneg : 0 ≤ p :=
    mul_nonneg (div_nonneg ha_pos.le (by positivity)) (gaussianPDFReal_nonneg 0 1 a)
  have hterm : ∀ i : Fin (2 ^ N), P.real {ω | X i ω < a} ≤ Real.exp (-p) := fun i ↦ by
    have hge_law : P {ω | a ≤ X i ω} = gaussianReal 0 1 (Set.Ici a) := by
      have hmap : Measure.map (X i) P (Set.Ici a) = gaussianReal 0 1 (Set.Ici a) := by
        rw [(hX i).map_eq]
      rw [← hmap, Measure.map_apply (hX_meas i) measurableSet_Ici]
      rfl
    have hp_le : p ≤ P.real {ω | a ≤ X i ω} := by
      rw [measureReal_def, hge_law]
      have h1 := ENNReal.toReal_mono (measure_ne_top (gaussianReal 0 1) (Set.Ici a))
        (gaussianPDFReal_mul_le_gaussianReal_Ici ha_pos)
      rw [ENNReal.toReal_ofReal hp_nonneg] at h1
      exact h1
    have hcompl : ({ω | X i ω < a} : Set Ω) = {ω | a ≤ X i ω}ᶜ := by
      ext ω
      simp [not_le]
    rw [hcompl, MeasureTheory.probReal_compl_eq_one_sub
      (measurableSet_le measurable_const (hX_meas i))]
    calc
      1 - P.real {ω | a ≤ X i ω} ≤ -p + 1 := by linarith
      _ ≤ Real.exp (-p) := Real.add_one_le_exp (-p)
  have hinter : P (⋂ i : Fin (2 ^ N), {ω | X i ω < a}) =
      ∏ i : Fin (2 ^ N), P {ω | X i ω < a} :=
    h_indep.meas_iInter fun i ↦ ⟨Set.Iio a, measurableSet_Iio, rfl⟩
  rw [measureReal_def, hinter, ENNReal.toReal_prod]
  calc
    ∏ i : Fin (2 ^ N), P.real {ω | X i ω < a}
        ≤ ∏ _ : Fin (2 ^ N), Real.exp (-p) := by
          gcongr with i _
          exact hterm i
    _ = (Real.exp (-p)) ^ (2 ^ N) := by simp
    _ = Real.exp (-(((2 ^ N : ℕ) : ℝ) * p)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring

private lemma lowTemp_exponent_tendsto_atTop {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto
      (fun N : ℕ ↦
        let a : ℝ := Real.sqrt (2 * (1 - ε) * (N : ℝ) * Real.log 2)
        ((2 ^ N : ℕ) : ℝ) * ((a / (a ^ 2 + 1)) * gaussianPDFReal 0 1 a))
      atTop atTop := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a1 : ℝ := Real.sqrt (2 * (1 - ε) * (1 : ℝ) * Real.log 2)
  have ha1_pos : 0 < a1 := Real.sqrt_pos.mpr (by positivity)
  set C0 : ℝ := a1 * (√(2 * π))⁻¹ / (2 * (1 - ε) * Real.log 2 + 1)
  have hC0_pos : 0 < C0 := by positivity
  set δ : ℝ := ε * Real.log 2
  have hδ_pos : 0 < δ := mul_pos hε0 hlog2_pos
  have hlin : Tendsto (fun N : ℕ ↦ C0 * (δ ^ 2 / 2) * (N : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set a : ℝ := Real.sqrt (2 * (1 - ε) * (N : ℝ) * Real.log 2)
  have ha_sq : a ^ 2 = 2 * (1 - ε) * (N : ℝ) * Real.log 2 := Real.sq_sqrt (by positivity)
  have ha1_le : a1 ≤ a := Real.sqrt_le_sqrt (by nlinarith)
  have hden_le : a ^ 2 + 1 ≤ (2 * (1 - ε) * Real.log 2 + 1) * (N : ℝ) := by
    rw [ha_sq]
    nlinarith
  have h2N_eq : ((2 ^ N : ℕ) : ℝ) = Real.exp ((N : ℝ) * Real.log 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
    ring_nf
  have hexp_prod : ((2 ^ N : ℕ) : ℝ) * Real.exp (-a ^ 2 / 2) = Real.exp (δ * (N : ℝ)) := by
    rw [h2N_eq, ← Real.exp_add, ha_sq]
    congr 1
    simp only [δ]
    ring
  have hquad : (δ * (N : ℝ)) ^ 2 / 2 ≤ Real.exp (δ * (N : ℝ)) := by
    have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hδ_pos.le hN_pos.le)
    nlinarith [mul_nonneg hδ_pos.le hN_pos.le]
  calc
    C0 * (δ ^ 2 / 2) * (N : ℝ)
        = (a1 * (√(2 * π))⁻¹ / ((2 * (1 - ε) * Real.log 2 + 1) * (N : ℝ))) *
            ((δ * (N : ℝ)) ^ 2 / 2) := by
          simp only [C0]
          field_simp [hN_pos.ne', (show 2 * (1 - ε) * Real.log 2 + 1 ≠ 0 by positivity)]
    _ ≤ (a * (√(2 * π))⁻¹ / (a ^ 2 + 1)) * Real.exp (δ * (N : ℝ)) := by
          have h1 : a1 * (√(2 * π))⁻¹ / ((2 * (1 - ε) * Real.log 2 + 1) * (N : ℝ)) ≤
              a * (√(2 * π))⁻¹ / (a ^ 2 + 1) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_le
          exact mul_le_mul h1 hquad (by positivity) (by positivity)
    _ = ((2 ^ N : ℕ) : ℝ) * ((a / (a ^ 2 + 1)) * gaussianPDFReal 0 1 a) := by
          rw [← hexp_prod]
          simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
          ring

private lemma lowTemp_remFreeEnergyDensity_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {X : Fin (2 ^ N) → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (hX_meas : ∀ i, Measurable (X i)) {u : ℝ} (hu : 0 ≤ u)
    {ε : ℝ} (hε1 : ε < 1) :
    let a : ℝ := Real.sqrt (2 * (1 - ε) * (N : ℝ) * Real.log 2)
    let p : ℝ := (a / (a ^ 2 + 1)) * gaussianPDFReal 0 1 a
    let q_bad : ℝ := Real.exp (-(((2 ^ N : ℕ) : ℝ) * p))
    (2 * u * Real.sqrt (1 - ε) / Real.sqrt (2 * Real.log 2)) * (1 - q_bad) -
        (u / (Real.sqrt (N : ℝ) * Real.log 2)) * Real.sqrt q_bad ≤
      (∫ ω, Real.log (∑ i : Fin (2 ^ N), Real.exp (Real.sqrt (N : ℝ) * u * X i ω)) ∂P) /
        ((N : ℝ) * Real.log 2) := by
  intro a p q_bad
  have hK : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < (N : ℝ) * Real.log 2 := mul_pos hN_pos hlog2_pos
  set c : ℝ := Real.sqrt (N : ℝ) * u
  have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) hu
  let A : Set Ω := ⋂ i : Fin (2 ^ N), {ω | X i ω < a}
  have hA_meas : MeasurableSet A :=
    MeasurableSet.iInter fun i ↦ measurableSet_lt (hX_meas i) measurable_const
  have hPA_le : P.real A ≤ q_bad := lowTemp_prob_bad_le hN h_indep hX hX_meas hε1
  have hm_on_compl : ∀ ω ∈ Aᶜ,
      c * a ≤ Real.log (∑ i : Fin (2 ^ N), Real.exp (c * X i ω)) := by
    intro ω hω
    simp only [A, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨i₀, hi₀⟩ := hω
    exact (mul_le_mul_of_nonneg_left hi₀ hc).trans (mul_le_log_sum_exp (fun i ↦ c * X i ω) i₀)
  have hlow := le_integral_log_sum_exp_of_event hK hX c hA_meas hm_on_compl
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have hm_nonneg : 0 ≤ c * a := mul_nonneg hc ha_nonneg
  have hstep1 : (c * a) * (1 - q_bad) - |c| * Real.sqrt q_bad ≤
      (c * a) * (1 - P.real A) - |c| * Real.sqrt (P.real A) := by
    have h1 : (c * a) * (1 - q_bad) ≤ (c * a) * (1 - P.real A) :=
      mul_le_mul_of_nonneg_left (by linarith) hm_nonneg
    have h2 : |c| * Real.sqrt (P.real A) ≤ |c| * Real.sqrt q_bad :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPA_le) (abs_nonneg c)
    linarith
  have hca_eq : c * a =
      (2 * u * Real.sqrt (1 - ε) / Real.sqrt (2 * Real.log 2)) * ((N : ℝ) * Real.log 2) := by
    have ha_split : a = Real.sqrt (2 * Real.log 2) * Real.sqrt (1 - ε) * Real.sqrt (N : ℝ) := by
      simp only [a]
      rw [show 2 * (1 - ε) * (N : ℝ) * Real.log 2 =
          (2 * Real.log 2) * (1 - ε) * (N : ℝ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hsqN : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hsq2 : (Real.sqrt (2 * Real.log 2)) ^ 2 = 2 * Real.log 2 := Real.sq_sqrt (by positivity)
    have huc_ne : Real.sqrt (2 * Real.log 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [c]
    rw [ha_split]
    calc
      Real.sqrt (N : ℝ) * u *
          (Real.sqrt (2 * Real.log 2) * Real.sqrt (1 - ε) * Real.sqrt (N : ℝ))
          = u * Real.sqrt (1 - ε) * Real.sqrt (2 * Real.log 2) * (Real.sqrt (N : ℝ)) ^ 2 := by ring
      _ = u * Real.sqrt (1 - ε) * Real.sqrt (2 * Real.log 2) * (N : ℝ) := by rw [hsqN]
      _ = (2 * u * Real.sqrt (1 - ε) / Real.sqrt (2 * Real.log 2)) * ((N : ℝ) * Real.log 2) := by
            field_simp [huc_ne]
            rw [hsq2]
            ring
  rw [le_div_iff₀ hden_pos]
  calc
    ((2 * u * Real.sqrt (1 - ε) / Real.sqrt (2 * Real.log 2)) * (1 - q_bad) -
        (u / (Real.sqrt (N : ℝ) * Real.log 2)) * Real.sqrt q_bad) * ((N : ℝ) * Real.log 2)
        = (c * a) * (1 - q_bad) - |c| * Real.sqrt q_bad := by
          rw [hca_eq, abs_of_nonneg hc]
          simp only [c]
          have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
          have hsqN : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
          field_simp [hlog2_pos.ne', hN_pos.ne', hsqrtN_ne]
          ring_nf
          rw [hsqN]
          ring
    _ ≤ (c * a) * (1 - P.real A) - |c| * Real.sqrt (P.real A) := hstep1
    _ ≤ ∫ ω, Real.log (∑ i : Fin (2 ^ N), Real.exp (Real.sqrt (N : ℝ) * u * X i ω)) ∂P := hlow

private lemma tendsto_inv_sqrt_mul_log2 :
    Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ) * Real.log 2)⁻¹) atTop (𝓝 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨Nat.ceil (max b 0 ^ 2), fun N hN ↦ by
        have hb : max b 0 ^ 2 ≤ (N : ℝ) := Nat.ceil_le.mp hN
        exact (le_max_left b 0).trans ((Real.sqrt_sq (le_max_right b 0)).symm.trans_le
          (Real.sqrt_le_sqrt hb))⟩
  exact tendsto_inv_atTop_zero.comp (hsqrt.atTop_mul_const hlog2_pos)

/-- Derrida's thermodynamic limit for the free-energy density of the Random-Energy Model:
for `u ≥ 0`,
`(1 / (N log 2)) 𝔼[log ∑_{i=1}^{2^N} exp(√N u X_i)] → remFreeEnergyLimit u` as `N → ∞`. -/
theorem tendsto_remFreeEnergyDensity
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {X : ∀ N, Fin (2 ^ N) → Ω N → ℝ}
    (h_indep : ∀ N, iIndepFun (X N) (P N))
    (hX : ∀ N i, HasLaw (X N i) (gaussianReal 0 1) (P N))
    {u : ℝ} (hu : 0 ≤ u) :
    Tendsto
      (fun N : ℕ ↦
        (∫ ω, Real.log (∑ i : Fin (2 ^ N), Real.exp (Real.sqrt (N : ℝ) * u * X N i ω)) ∂P N) /
          ((N : ℝ) * Real.log 2))
      atTop (𝓝 (remFreeEnergyLimit u)) := by
  let f : ℕ → ℝ := fun N ↦
    (∫ ω, Real.log (∑ i : Fin (2 ^ N), Real.exp (Real.sqrt (N : ℝ) * u * X N i ω)) ∂P N) /
      ((N : ℝ) * Real.log 2)
  have hf_le : ∀ᶠ N in atTop, f N ≤ remFreeEnergyLimit u := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact remFreeEnergyDensity_le_limit hN (hX N) u
  let X' : ∀ N, Fin (2 ^ N) → Ω N → ℝ := fun N i ↦ (hX N i).aemeasurable.mk (X N i)
  have hX'_meas : ∀ N i, Measurable (X' N i) := fun N i ↦ (hX N i).aemeasurable.measurable_mk
  have hX'_ae : ∀ N i, X N i =ᵐ[P N] X' N i := fun N i ↦ (hX N i).aemeasurable.ae_eq_mk
  have hX'_law : ∀ N i, HasLaw (X' N i) (gaussianReal 0 1) (P N) := fun N i ↦
    (hX N i).congr (hX'_ae N i).symm
  have hX'_indep : ∀ N, iIndepFun (X' N) (P N) := fun N ↦ (h_indep N).congr (hX'_ae N)
  have hf_eq : ∀ N, f N =
      (∫ ω, Real.log (∑ i : Fin (2 ^ N), Real.exp (Real.sqrt (N : ℝ) * u * X' N i ω)) ∂P N) /
        ((N : ℝ) * Real.log 2) := fun N ↦ by
    simp only [f]
    congr 1
    refine integral_congr_ae ?_
    have hall : ∀ᵐ ω ∂P N, ∀ i : Fin (2 ^ N), X N i ω = X' N i ω :=
      ae_all_iff.mpr (hX'_ae N)
    filter_upwards [hall] with ω hω
    simp [hω]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hu_lt : u < Real.sqrt (2 * Real.log 2)
  · rw [remFreeEnergyLimit_of_le hu_lt.le]
    let p_bad : ℕ → ℝ := fun N ↦ 16 * Real.exp (-(N : ℝ) * (Real.log 2 - u ^ 2 / 2))
    let g : ℕ → ℝ := fun N ↦
      (1 + u ^ 2 / (2 * Real.log 2) - Real.log 4 / ((N : ℝ) * Real.log 2)) * (1 - p_bad N) -
        (u / (Real.sqrt (N : ℝ) * Real.log 2)) * Real.sqrt (p_bad N)
    have hp_lim : Tendsto p_bad atTop (𝓝 0) := by
      have hgap : 0 < Real.log 2 - u ^ 2 / 2 := by
        have hsq : u ^ 2 < 2 * Real.log 2 := by
          calc
            u ^ 2 < (Real.sqrt (2 * Real.log 2)) ^ 2 := by nlinarith
            _ = 2 * Real.log 2 := Real.sq_sqrt (by positivity)
        linarith
      have hneg_atBot : Tendsto (fun N : ℕ ↦ -(N : ℝ) * (Real.log 2 - u ^ 2 / 2)) atTop atBot := by
        have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) * (Real.log 2 - u ^ 2 / 2)) atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hgap
        have h2 := tendsto_neg_atTop_atBot.comp h1
        simpa [Function.comp_def, neg_mul] using h2
      simpa [p_bad] using (tendsto_exp_atBot.comp hneg_atBot).const_mul (16 : ℝ)
    have hlog4_lim : Tendsto (fun N : ℕ ↦ Real.log 4 / ((N : ℝ) * Real.log 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) * Real.log 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hlog2_pos)
      simpa [div_eq_mul_inv] using h1.const_mul (Real.log 4)
    have hsqrt_lim :
        Tendsto (fun N : ℕ ↦ (u / (Real.sqrt (N : ℝ) * Real.log 2)) * Real.sqrt (p_bad N))
          atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ u / (Real.sqrt (N : ℝ) * Real.log 2)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_sqrt_mul_log2.const_mul u
      simpa using h1.mul hp_lim.sqrt
    have hg_lim : Tendsto g atTop (𝓝 (1 + u ^ 2 / (2 * Real.log 2))) := by
      have h1 : Tendsto (fun N : ℕ ↦
          1 + u ^ 2 / (2 * Real.log 2) - Real.log 4 / ((N : ℝ) * Real.log 2)) atTop
          (𝓝 (1 + u ^ 2 / (2 * Real.log 2))) := by
        simpa using tendsto_const_nhds.sub hlog4_lim
      have h2 : Tendsto (fun N : ℕ ↦ 1 - p_bad N) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim
      simpa [g] using (h1.mul h2).sub hsqrt_lim
    have hg_le : ∀ᶠ N in atTop, g N ≤ f N := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      rw [hf_eq N]
      exact highTemp_remFreeEnergyDensity_ge hN (hX'_indep N) (hX'_law N) (hX'_meas N) hu
    have hf_le' : ∀ᶠ N in atTop, f N ≤ 1 + u ^ 2 / (2 * Real.log 2) := by
      filter_upwards [hf_le] with N hN
      simpa [remFreeEnergyLimit_of_le hu_lt.le] using hN
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_lim tendsto_const_nhds hg_le hf_le'
  · push Not at hu_lt
    set uc : ℝ := Real.sqrt (2 * Real.log 2)
    have huc_pos : 0 < uc := Real.sqrt_pos.mpr (by positivity)
    have hu_pos : 0 < u := huc_pos.trans_le hu_lt
    rw [tendsto_order]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hr_lt : r < 2 * u / uc := by
        by_cases h_eq : uc = u
        · subst h_eq
          have hsq : uc ^ 2 = 2 * Real.log 2 := Real.sq_sqrt (by positivity)
          have hval : remFreeEnergyLimit uc = 2 * uc / uc := by
            rw [remFreeEnergyLimit_of_le le_rfl]
            field_simp [huc_pos.ne']
            linarith
          rwa [hval] at hr
        · have hgt : uc < u := lt_of_le_of_ne hu_lt h_eq
          rwa [remFreeEnergyLimit_of_gt hgt] at hr
      obtain ⟨ε, hε0, hε1, hr_eps⟩ :
          ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ r < 2 * u * Real.sqrt (1 - ε) / uc := by
        by_cases hr0 : r ≤ 0
        · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
          have hpos : 0 < 2 * u * Real.sqrt (1 - 1 / 2) / uc := by positivity
          linarith
        · push Not at hr0
          set α : ℝ := r * uc / (2 * u)
          have hα0 : 0 < α := by positivity
          have hα1 : α < 1 := by
            rw [div_lt_one (by positivity)]
            exact (lt_div_iff₀ huc_pos).mp hr_lt
          set ε : ℝ := (1 - α ^ 2) / 2
          have hαsq : α ^ 2 < 1 := by nlinarith
          refine ⟨ε, by simp only [ε]; linarith, by simp only [ε]; nlinarith, ?_⟩
          have h1m : α < Real.sqrt (1 - ε) := by
            have hsq_lt : α ^ 2 < 1 - ε := by simp only [ε]; linarith
            calc
              α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα0.le).symm
              _ < Real.sqrt (1 - ε) := Real.sqrt_lt_sqrt (sq_nonneg α) hsq_lt
          calc
            r = 2 * u * α / uc := by
              simp only [α]
              field_simp [hu_pos.ne', huc_pos.ne']
            _ < 2 * u * Real.sqrt (1 - ε) / uc := by gcongr
      let a : ℕ → ℝ := fun N ↦ Real.sqrt (2 * (1 - ε) * (N : ℝ) * Real.log 2)
      let p : ℕ → ℝ := fun N ↦ (a N / ((a N) ^ 2 + 1)) * gaussianPDFReal 0 1 (a N)
      let q_bad : ℕ → ℝ := fun N ↦ Real.exp (-(((2 ^ N : ℕ) : ℝ) * p N))
      let g : ℕ → ℝ := fun N ↦
        (2 * u * Real.sqrt (1 - ε) / uc) * (1 - q_bad N) -
          (u / (Real.sqrt (N : ℝ) * Real.log 2)) * Real.sqrt (q_bad N)
      have hq_lim : Tendsto q_bad atTop (𝓝 0) := by
        have hexp_lim := lowTemp_exponent_tendsto_atTop hε0 hε1
        have hneg : Tendsto (fun N : ℕ ↦ -(((2 ^ N : ℕ) : ℝ) * p N)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp hexp_lim
        exact tendsto_exp_atBot.comp hneg
      have hsqrt_lim :
          Tendsto (fun N : ℕ ↦ (u / (Real.sqrt (N : ℝ) * Real.log 2)) * Real.sqrt (q_bad N))
            atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ u / (Real.sqrt (N : ℝ) * Real.log 2)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using tendsto_inv_sqrt_mul_log2.const_mul u
        simpa using h1.mul hq_lim.sqrt
      have hg_lim : Tendsto g atTop (𝓝 (2 * u * Real.sqrt (1 - ε) / uc)) := by
        have h1 : Tendsto (fun N : ℕ ↦ 1 - q_bad N) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hq_lim
        simpa [g] using (h1.const_mul (2 * u * Real.sqrt (1 - ε) / uc)).sub hsqrt_lim
      have hg_gt : ∀ᶠ N in atTop, r < g N := hg_lim.eventually (eventually_gt_nhds hr_eps)
      filter_upwards [eventually_ge_atTop 1, hg_gt] with N hN hrg
      refine hrg.trans_le ?_
      change g N ≤ f N
      rw [hf_eq N]
      exact lowTemp_remFreeEnergyDensity_ge hN (hX'_indep N) (hX'_law N) (hX'_meas N) hu hε1
    · filter_upwards [hf_le] with N hN
      exact hN.trans_lt hr

end ProbabilityTheory
