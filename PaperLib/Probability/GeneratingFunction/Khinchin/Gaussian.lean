module

public import PaperLib.Probability.GeneratingFunction.Khinchin.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Gaussian Khinchin Families and Maciá's Cumulant-Ratio Criterion

A Khinchin family associated with a power series `f = ∑ aₙ Xⁿ` on `[0, R)` (`R > 0`) is
**Gaussian** (`PowerSeries.IsGaussianKhinchin`) when its standardized laws
`f.khinchinNormProbMeasure R t` converge weakly to the standard normal distribution
`ProbabilityTheory.gaussianReal 0 1` as `t → R` from below (`𝓝[<] R`).

By Lévy's continuity theorem, Gaussianity is equivalent to pointwise convergence of characteristic
functions to `θ ↦ exp (-θ² / 2)`, and in logarithmic fulcrum coordinates `t = exp s` (`s < log R`),
to convergence along `𝓝[<] (log R)`. Expressing the moment-generating function of the standardized
law via the shifted fulcrum `PowerSeries.shiftedFulcrum` and differentiating `exp ∘ Λ` by Leibniz's
rule yields the log-MGF cumulant-to-moment recurrence, from which convergence of all raw moments and
Maciá's cumulant-ratio Gaussianity criterion follow via the Fréchet–Shohat method of moments.

## Main declarations

* `PowerSeries.IsGaussianKhinchin`, `PowerSeries.isGaussianKhinchin_def`: predicate for Gaussian
  Khinchin families and its unfolding equivalence.
* `PowerSeries.isGaussianKhinchin_iff_tendsto_charFun`,
  `PowerSeries.isGaussianKhinchin_iff_tendsto_charFun_fulcrum`: Lévy continuity characterizations
  in radial (`𝓝[<] R`) and logarithmic fulcrum (`𝓝[<] Real.log R`) coordinates.
* `PowerSeries.shiftedFulcrum`, `PowerSeries.shiftedFulcrum_def`, `PowerSeries.shiftedFulcrum_zero`,
  `PowerSeries.contDiffAt_shiftedFulcrum`, `PowerSeries.iteratedDeriv_one_shiftedFulcrum_zero`,
  `PowerSeries.iteratedDeriv_two_shiftedFulcrum_zero`,
  `PowerSeries.iteratedDeriv_shiftedFulcrum_zero_of_two_le`: shifted fulcrum cumulant-generating
  function and exact formulas for all its derivatives at `0`.
* `PowerSeries.mgf_khinchinNormMeasure_exp`,
  `PowerSeries.zero_mem_interior_integrableExpSet_khinchinNormMeasure`: local exponential
  integrability and MGF representation `mgf id (f.khinchinNormMeasure R (Real.exp s)) u =
  Real.exp (f.shiftedFulcrum s u)` on
  `Metric.ball 0 (f.khinchinStd (Real.exp s) * (Real.log R - s))`.
* `PowerSeries.iteratedDeriv_succ_exp_zero`, `PowerSeries.cumulant_moment_recurrence`,
  `PowerSeries.integral_pow_gaussianReal_zero_one`,
  `PowerSeries.tendsto_integral_pow_khinchinNormMeasure_fulcrum`,
  `PowerSeries.tendsto_integral_pow_khinchinNormMeasure`,
  `PowerSeries.isGaussianKhinchin_of_tendsto_iteratedDeriv_fulcrum`: log-MGF cumulant recurrence,
  convergence of all raw moments, and Maciá's cumulant-ratio Gaussianity criterion.
* `PowerSeries.not_isGaussianKhinchin_one_add_X`,
  `PowerSeries.exists_isKhinchin_not_isGaussianKhinchin`,
  `PowerSeries.exists_isGaussianKhinchin`: non-tautology and non-vacuity witnesses.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal NNReal Topology

namespace PowerSeries

/-! ### Gaussian Khinchin Families and Lévy Continuity -/

/-- A real formal power series `f` defines a **Gaussian Khinchin family** on `[0, R)` when its
standardized probability measures `f.khinchinNormProbMeasure R t` converge weakly to the standard
normal distribution `gaussianReal 0 1` as `t → R` from below (`𝓝[<] R`). -/
def IsGaussianKhinchin (f : ℝ⟦X⟧) (R : ℝ) : Prop :=
  Tendsto (fun t ↦ f.khinchinNormProbMeasure R t) (𝓝[<] R)
    (𝓝 ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩)

/-- Unfolding characterization of `PowerSeries.IsGaussianKhinchin`. -/
theorem isGaussianKhinchin_def (f : ℝ⟦X⟧) (R : ℝ) :
    IsGaussianKhinchin f R ↔
      Tendsto (fun t ↦ f.khinchinNormProbMeasure R t) (𝓝[<] R)
        (𝓝 ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩) :=
  Iff.rfl

private lemma charFun_gaussianReal_zero_one (θ : ℝ) :
    charFun (ProbabilityTheory.gaussianReal 0 1) θ = Complex.exp (-(θ : ℂ) ^ 2 / 2) := by
  rw [ProbabilityTheory.charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul,
    zero_sub]
  ring_nf

/-- **Lévy continuity characterization**: `IsGaussianKhinchin f R` holds if and only if the
characteristic functions `charFun (f.khinchinNormMeasure R t) θ` converge pointwise to
`Complex.exp (-(θ : ℂ) ^ 2 / 2)` as `t → R` from below (`𝓝[<] R`). -/
theorem isGaussianKhinchin_iff_tendsto_charFun (f : ℝ⟦X⟧) (R : ℝ) :
    IsGaussianKhinchin f R ↔
      ∀ θ : ℝ, Tendsto (fun t ↦ charFun (f.khinchinNormMeasure R t) θ) (𝓝[<] R)
        (𝓝 (Complex.exp (-(θ : ℂ) ^ 2 / 2))) := by
  rw [isGaussianKhinchin_def, Filter.tendsto_iff_seq_tendsto]
  refine ⟨fun h θ ↦ Filter.tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · have hseq := (MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun).mp (h u hu) θ
    simpa only [Function.comp_def, coe_khinchinNormProbMeasure, ProbabilityMeasure.coe_mk,
      charFun_gaussianReal_zero_one] using hseq
  · refine (MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun).mpr fun θ ↦ ?_
    simpa only [Function.comp_def, coe_khinchinNormProbMeasure, ProbabilityMeasure.coe_mk,
      charFun_gaussianReal_zero_one] using Filter.tendsto_iff_seq_tendsto.mp (h θ) u hu

private lemma tendsto_exp_nhdsWithin_Iio_log {R : ℝ} (hR : 0 < R) :
    Tendsto Real.exp (𝓝[<] (Real.log R)) (𝓝[<] R) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hexp : Tendsto Real.exp (𝓝 (Real.log R)) (𝓝 R) := by
      convert Real.continuous_exp.continuousAt.tendsto
      exact (Real.exp_log hR).symm
    exact hexp.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun s hs ↦
      (Real.exp_lt_exp.mpr hs).trans_eq (Real.exp_log hR)

private lemma tendsto_log_nhdsWithin_Iio {R : ℝ} (hR : 0 < R) :
    Tendsto Real.log (𝓝[<] R) (𝓝[<] (Real.log R)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Real.continuousAt_log hR.ne').tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [inter_mem_nhdsWithin (Set.Iio R) (Ioi_mem_nhds hR)] with t ⟨htR, ht0⟩
  exact Real.log_lt_log ht0 htR

private lemma tendsto_nhdsWithin_Iio_iff_exp {α : Type*} {R : ℝ} (hR : 0 < R)
    (φ : ℝ → α) (L : Filter α) :
    Tendsto φ (𝓝[<] R) L ↔ Tendsto (fun s ↦ φ (Real.exp s)) (𝓝[<] (Real.log R)) L := by
  refine ⟨fun h ↦ h.comp (tendsto_exp_nhdsWithin_Iio_log hR), fun h ↦ ?_⟩
  have heq : (fun t ↦ φ (Real.exp (Real.log t))) =ᶠ[𝓝[<] R] φ := by
    filter_upwards [inter_mem_nhdsWithin (Set.Iio R) (Ioi_mem_nhds hR)] with t ⟨_, ht0⟩
    rw [Real.exp_log ht0]
  exact (h.comp (tendsto_log_nhdsWithin_Iio hR)).congr' heq

/-- **Fulcrum-coordinate Lévy continuity characterization**: for a Khinchin series `f` on `[0, R)`,
`IsGaussianKhinchin f R` holds if and only if `charFun (f.khinchinNormMeasure R (Real.exp s)) θ`
converges to `Complex.exp (-(θ : ℂ) ^ 2 / 2)` along `𝓝[<] (Real.log R)` for every `θ : ℝ`. -/
theorem isGaussianKhinchin_iff_tendsto_charFun_fulcrum {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R) :
    IsGaussianKhinchin f R ↔
      ∀ θ : ℝ, Tendsto (fun s ↦ charFun (f.khinchinNormMeasure R (Real.exp s)) θ)
        (𝓝[<] (Real.log R)) (𝓝 (Complex.exp (-(θ : ℂ) ^ 2 / 2))) := by
  rw [isGaussianKhinchin_iff_tendsto_charFun]
  exact forall_congr' fun θ ↦ tendsto_nhdsWithin_Iio_iff_exp hf.radius_pos
    (fun t ↦ charFun (f.khinchinNormMeasure R t) θ) (𝓝 (Complex.exp (-(θ : ℂ) ^ 2 / 2)))

/-! ### Shifted Fulcrum Cumulant-Generating Function and Moment-Generating Function -/

/-- The shifted and standardized fulcrum cumulant-generating function
`u ↦ f.fulcrum (s + u / σ) - f.fulcrum s - (deriv f.fulcrum s / σ) * u`,
where `σ = f.khinchinStd (Real.exp s)`. -/
noncomputable def shiftedFulcrum (f : ℝ⟦X⟧) (s u : ℝ) : ℝ :=
  f.fulcrum (s + u / f.khinchinStd (Real.exp s)) - f.fulcrum s -
    (deriv f.fulcrum s / f.khinchinStd (Real.exp s)) * u

/-- Unfolding formula for `PowerSeries.shiftedFulcrum`. -/
theorem shiftedFulcrum_def (f : ℝ⟦X⟧) (s u : ℝ) :
    f.shiftedFulcrum s u =
      f.fulcrum (s + u / f.khinchinStd (Real.exp s)) - f.fulcrum s -
        (deriv f.fulcrum s / f.khinchinStd (Real.exp s)) * u :=
  (rfl)

/-- At `u = 0`, `f.shiftedFulcrum s 0` vanishes identically. -/
@[simp, grind =]
theorem shiftedFulcrum_zero (f : ℝ⟦X⟧) (s : ℝ) : f.shiftedFulcrum s 0 = 0 := by
  simp [shiftedFulcrum_def]

private lemma exp_mem_Ioo_of_lt_log {R s : ℝ} (hR : 0 < R) (hs : s < Real.log R) :
    Real.exp s ∈ Set.Ioo 0 R :=
  ⟨Real.exp_pos s, (Real.exp_lt_exp.mpr hs).trans_eq (Real.exp_log hR)⟩

private lemma add_div_khinchinStd_lt_log {f : ℝ⟦X⟧} {R s u : ℝ} (hf : IsKhinchin f R)
    (hs : s < Real.log R) (hu : u ∈ Metric.ball 0 (f.khinchinStd (Real.exp s) * (Real.log R - s))) :
    s + u / f.khinchinStd (Real.exp s) < Real.log R := by
  have hσ : 0 < f.khinchinStd (Real.exp s) :=
    khinchinStd_pos hf (exp_mem_Ioo_of_lt_log hf.radius_pos hs)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
  have habs : u / f.khinchinStd (Real.exp s) < Real.log R - s :=
    calc u / f.khinchinStd (Real.exp s)
        ≤ |u| / f.khinchinStd (Real.exp s) := div_le_div_of_nonneg_right (le_abs_self u) hσ.le
      _ < (f.khinchinStd (Real.exp s) * (Real.log R - s)) / f.khinchinStd (Real.exp s) :=
          div_lt_div_of_pos_right hu hσ
      _ = Real.log R - s := mul_div_cancel_left₀ _ hσ.ne'
  linarith

/-- For a Khinchin series `f` on `[0, R)` and `s < Real.log R`, `f.shiftedFulcrum s` is smooth
(`C^∞`) on `Metric.ball 0 (f.khinchinStd (Real.exp s) * (Real.log R - s))`. -/
theorem contDiffAt_shiftedFulcrum {f : ℝ⟦X⟧} {R s u : ℝ} (hf : IsKhinchin f R)
    (hs : s < Real.log R)
    (hu : u ∈ Metric.ball 0 (f.khinchinStd (Real.exp s) * (Real.log R - s))) :
    ContDiffAt ℝ ⊤ (f.shiftedFulcrum s) u := by
  have hcomp : ContDiffAt ℝ ⊤ (fun v ↦ f.fulcrum (s + v / f.khinchinStd (Real.exp s))) u :=
    (contDiffAt_fulcrum hf (add_div_khinchinStd_lt_log hf hs hu)).comp u (by fun_prop)
  rw [show f.shiftedFulcrum s = fun v ↦ f.fulcrum (s + v / f.khinchinStd (Real.exp s)) -
      f.fulcrum s - (deriv f.fulcrum s / f.khinchinStd (Real.exp s)) * v from
    funext (shiftedFulcrum_def f s)]
  exact (hcomp.sub contDiffAt_const).sub (contDiffAt_const.mul contDiffAt_id)

private lemma iteratedDeriv_comp_const_mul_of_open {n : ℕ} {h : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hh : ∀ y ∈ U, ContDiffAt ℝ n h y) (c : ℝ) :
    ∀ x : ℝ, c * x ∈ U →
      iteratedDeriv n (fun u ↦ h (c * u)) x = c ^ n * iteratedDeriv n h (c * x) := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have hh_n : ∀ y ∈ U, ContDiffAt ℝ n h y := fun y hy ↦ (hh y hy).of_le (by simp)
    have hev : iteratedDeriv n (fun u ↦ h (c * u)) =ᶠ[𝓝 x]
        fun u ↦ c ^ n * iteratedDeriv n h (c * u) := by
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (hU.mem_nhds hx)] with u hu
      exact ih hh_n u hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n h) (c * x) := by
      have huniv : UniqueDiffOn ℝ (insert (c * x) Set.univ) := by
        rw [Set.insert_eq_of_mem (Set.mem_univ _)]; exact uniqueDiffOn_univ
      rw [← differentiableWithinAt_univ, ← iteratedDerivWithin_univ]
      exact (hh (c * x) hx).contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
        (Nat.cast_lt.mpr n.lt_succ_self) huniv
    have hd : HasDerivAt (fun u ↦ c ^ n * iteratedDeriv n h (c * u))
        (c ^ n * (deriv (iteratedDeriv n h) (c * x) * c)) x :=
      ((hdiff.hasDerivAt.comp x ((hasDerivAt_id x).const_mul c)).const_mul (c ^ n)).congr_deriv
        (by ring)
    rw [hd.deriv, iteratedDeriv_succ]; ring

private lemma iteratedDeriv_fulcrum_shift_scale {f : ℝ⟦X⟧} {R s : ℝ} (hf : IsKhinchin f R)
    (hs : s < Real.log R) (n : ℕ) :
    iteratedDeriv n (fun u ↦ f.fulcrum (s + u / f.khinchinStd (Real.exp s))) 0 =
      (f.khinchinStd (Real.exp s))⁻¹ ^ n * iteratedDeriv n f.fulcrum s := by
  let σ : ℝ := f.khinchinStd (Real.exp s)
  rw [show (fun u ↦ f.fulcrum (s + u / σ)) = fun u ↦ (fun y ↦ f.fulcrum (s + y)) (σ⁻¹ * u) by
    ext u; rw [div_eq_mul_inv, mul_comm]]
  have hh : ∀ y ∈ Set.Iio (Real.log R - s), ContDiffAt ℝ n (fun z ↦ f.fulcrum (s + z)) y :=
    fun y hy ↦ ((contDiffAt_fulcrum hf (by linarith [Set.mem_Iio.mp hy])).of_le (by simp)).comp y
      (by fun_prop)
  rw [iteratedDeriv_comp_const_mul_of_open isOpen_Iio hh σ⁻¹ 0 (by rw [mul_zero]; simpa),
    iteratedDeriv_comp_const_add]
  simp [σ]

private lemma iteratedDeriv_shiftedFulcrum_zero_of_pos {f : ℝ⟦X⟧} {R s : ℝ}
    (hf : IsKhinchin f R) (hs : s < Real.log R) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (f.shiftedFulcrum s) 0 =
      (f.khinchinStd (Real.exp s))⁻¹ ^ n * iteratedDeriv n f.fulcrum s -
        if n = 1 then deriv f.fulcrum s / f.khinchinStd (Real.exp s) else 0 := by
  let σ : ℝ := f.khinchinStd (Real.exp s)
  have heq : f.shiftedFulcrum s =
      (fun u ↦ f.fulcrum (s + u / σ)) -
        (fun u ↦ f.fulcrum s + (deriv f.fulcrum s / σ) * u) := by
    ext u; rw [Pi.sub_apply, shiftedFulcrum_def]; ring
  have h1 : ContDiffAt ℝ n (fun u ↦ f.fulcrum (s + u / σ)) 0 :=
    ((contDiffAt_fulcrum hf (by simpa using hs)).of_le (by simp)).comp 0 (by fun_prop)
  have h2 : ContDiffAt ℝ n (fun u ↦ f.fulcrum s + (deriv f.fulcrum s / σ) * u) 0 := by fun_prop
  rw [heq, iteratedDeriv_sub h1 h2, iteratedDeriv_fulcrum_shift_scale hf hs n]
  congr 1
  rcases eq_or_ne n 1 with rfl | hn1
  · have hda : HasDerivAt (fun u : ℝ ↦ f.fulcrum s + (deriv f.fulcrum s / σ) * u)
        (deriv f.fulcrum s / σ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (deriv f.fulcrum s / σ)).const_add
        (f.fulcrum s)
    rw [iteratedDeriv_one, hda.deriv]; simp [σ]
  · rw [ite_eq_right hn1]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd1 : deriv (fun u : ℝ ↦ f.fulcrum s + (deriv f.fulcrum s / σ) * u) =
        fun _ ↦ deriv f.fulcrum s / σ := by ext u; simp
    have hd2 : deriv (fun _ : ℝ ↦ deriv f.fulcrum s / σ) = fun _ ↦ (0 : ℝ) := by ext u; simp
    rw [hd1, hd2, iteratedDeriv_fun_const_zero]

/-- For a Khinchin series `f` on `[0, R)` and `s < Real.log R`, the `j`-th derivative of
`f.shiftedFulcrum s` at `0` equals `iteratedDeriv j f.fulcrum s / (iteratedDeriv 2 f.fulcrum s) ^
((j : ℝ) / 2)` for every `j ≥ 2`. -/
theorem iteratedDeriv_shiftedFulcrum_zero_of_two_le {f : ℝ⟦X⟧} {R s : ℝ} (hf : IsKhinchin f R)
    (hs : s < Real.log R) {j : ℕ} (hj : 2 ≤ j) :
    iteratedDeriv j (f.shiftedFulcrum s) 0 =
      iteratedDeriv j f.fulcrum s / (iteratedDeriv 2 f.fulcrum s) ^ ((j : ℝ) / 2) := by
  rw [iteratedDeriv_shiftedFulcrum_zero_of_pos hf hs (by omega), ite_eq_right (by omega),
    sub_zero, inv_pow, ← div_eq_inv_mul]
  congr 1
  have hv_eq : f.khinchinStd (Real.exp s) = (iteratedDeriv 2 f.fulcrum s) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, iteratedDeriv_two_fulcrum_eq_tiltedVar hf hs, khinchinStd_def]
  have hv_nonneg : 0 ≤ iteratedDeriv 2 f.fulcrum s := by
    rw [iteratedDeriv_two_fulcrum_eq_tiltedVar hf hs]
    exact (hf.tiltedVar_pos (Real.exp_pos s)
      ((Real.exp_lt_exp.mpr hs).trans_eq (Real.exp_log hf.radius_pos))).le
  rw [hv_eq, ← Real.rpow_natCast, ← Real.rpow_mul hv_nonneg]
  congr 1; ring

/-- For a Khinchin series `f` on `[0, R)` and `s < Real.log R`, the second derivative of
`f.shiftedFulcrum s` at `0` equals `1`. -/
theorem iteratedDeriv_two_shiftedFulcrum_zero {f : ℝ⟦X⟧} {R s : ℝ} (hf : IsKhinchin f R)
    (hs : s < Real.log R) :
    iteratedDeriv 2 (f.shiftedFulcrum s) 0 = 1 := by
  rw [iteratedDeriv_shiftedFulcrum_zero_of_two_le hf hs le_rfl]
  have hpos : 0 < iteratedDeriv 2 f.fulcrum s := by
    rw [iteratedDeriv_two_fulcrum_eq_tiltedVar hf hs]
    exact hf.tiltedVar_pos (Real.exp_pos s)
      ((Real.exp_lt_exp.mpr hs).trans_eq (Real.exp_log hf.radius_pos))
  norm_num [hpos.ne']

/-- For a Khinchin series `f` on `[0, R)` and `s < Real.log R`, the first derivative of
`f.shiftedFulcrum s` at `0` vanishes. -/
theorem iteratedDeriv_one_shiftedFulcrum_zero {f : ℝ⟦X⟧} {R s : ℝ} (hf : IsKhinchin f R)
    (hs : s < Real.log R) :
    iteratedDeriv 1 (f.shiftedFulcrum s) 0 = 0 := by
  rw [iteratedDeriv_shiftedFulcrum_zero_of_pos hf hs le_rfl, ite_eq_left rfl, pow_one,
    iteratedDeriv_one, div_eq_inv_mul, mul_comm, sub_self]

private lemma toReal_khinchinPMF_apply_of_mem {f : ℝ⟦X⟧} {R t : ℝ} (hf : IsKhinchin f R)
    (ht : t ∈ Set.Ico 0 R) (n : ℕ) :
    (f.khinchinPMF R t n).toReal = coeff n f * t ^ n / f.evalAt t := by
  rw [khinchinPMF_apply hf ht n, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (hf.coeff_nonneg n) (pow_nonneg ht.1 n))
    (hf.evalAt_pos ht.1 ht.2).le

private lemma integrable_of_summable_toReal_mul_norm' {E : Type*} [NormedAddCommGroup E]
    (p : PMF ℕ) {g : ℕ → E} (hg : Summable fun n : ℕ ↦ (p n).toReal * ‖g n‖) :
    Integrable g p.toMeasure := by
  refine ⟨continuous_of_discreteTopology.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have hcongr : (fun n : ℕ ↦ ‖g n‖ₑ * p.toMeasure {n}) =
      fun n : ℕ ↦ ENNReal.ofReal ((p n).toReal * ‖g n‖) := by
    ext n
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ofReal_norm,
      ENNReal.ofReal_toReal (p.apply_ne_top n),
      p.toMeasure_apply_singleton n (measurableSet_singleton n), mul_comm]
  rw [hcongr]
  exact hg.tsum_ofReal_lt_top

/-- **Moment-generating function identity for standardized Khinchin laws**: for a Khinchin series
`f` on `[0, R)` and `s < Real.log R`, on the open interval
`Metric.ball 0 (f.khinchinStd (Real.exp s) * (Real.log R - s))`, the moment-generating function of
`f.khinchinNormMeasure R (Real.exp s)` equals `Real.exp (f.shiftedFulcrum s u)`. -/
theorem mgf_khinchinNormMeasure_exp {f : ℝ⟦X⟧} {R s u : ℝ} (hf : IsKhinchin f R)
    (hs : s < Real.log R)
    (hu : u ∈ Metric.ball 0 (f.khinchinStd (Real.exp s) * (Real.log R - s))) :
    ProbabilityTheory.mgf id (f.khinchinNormMeasure R (Real.exp s)) u =
      Real.exp (f.shiftedFulcrum s u) := by
  let t : ℝ := Real.exp s
  let σ : ℝ := f.khinchinStd t
  have ht_ioo : t ∈ Set.Ioo 0 R := exp_mem_Ioo_of_lt_log hf.radius_pos hs
  have ht_ico : t ∈ Set.Ico 0 R := Set.Ioo_subset_Ico_self ht_ioo
  have hnorm_meas : Measurable (f.khinchinNormalize t) := by
    rw [show f.khinchinNormalize t = fun x ↦ (x - f.tiltedMean t) / σ from
      funext (khinchinNormalize_def f t)]; fun_prop
  have hmap : f.khinchinNormMeasure R t =
      (f.khinchinPMF R t).toMeasure.map (fun n : ℕ ↦ f.khinchinNormalize t n) := by
    rw [khinchinNormMeasure_def, khinchinMeasure_def,
      Measure.map_map hnorm_meas measurable_from_top]; rfl
  rw [ProbabilityTheory.mgf]; simp only [id_eq]
  rw [hmap, integral_map measurable_from_top.aemeasurable (by fun_prop)]
  have hexp_su_ioo : Real.exp (s + u / σ) ∈ Set.Ioo 0 R :=
    exp_mem_Ioo_of_lt_log hf.radius_pos (add_div_khinchinStd_lt_log hf hs hu)
  have hprod : t * Real.exp (u / σ) = Real.exp (s + u / σ) := by rw [← Real.exp_add]
  have hz_norm : ‖t * Real.exp (u / σ)‖ < R := by
    rw [hprod, Real.norm_of_nonneg hexp_su_ioo.1.le]; exact hexp_su_ioo.2
  have hterm : ∀ n : ℕ, (f.khinchinPMF R t n).toReal * Real.exp (u * f.khinchinNormalize t n) =
      (Real.exp (-(u * f.tiltedMean t / σ)) / f.evalAt t) *
        (coeff n f * (t * Real.exp (u / σ)) ^ n) := fun n ↦ by
    rw [toReal_khinchinPMF_apply_of_mem hf ht_ico n,
      show Real.exp (u * f.khinchinNormalize t n) = Real.exp (-(u * f.tiltedMean t / σ)) *
        (Real.exp (u / σ)) ^ n by
        rw [← Real.exp_nat_mul, ← Real.exp_add, khinchinNormalize_def]; congr 1; ring,
      mul_pow]; ring
  have hsum_pmf : HasSum
      (fun n : ℕ ↦ (f.khinchinPMF R t n).toReal * Real.exp (u * f.khinchinNormalize t n))
      ((Real.exp (-(u * f.tiltedMean t / σ)) / f.evalAt t) *
        f.evalAt (t * Real.exp (u / σ))) :=
    ((hf.onOpenDisc.hasSum_evalAt hz_norm).mul_left _).congr_fun fun n ↦ by
      rw [smul_eq_mul, ← hterm n]
  have hsummable_norm : Summable
      (fun n : ℕ ↦ (f.khinchinPMF R t n).toReal * ‖Real.exp (u * f.khinchinNormalize t n)‖) :=
    hsum_pmf.summable.congr fun n ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [PMF.integral_eq_tsum (f.khinchinPMF R t)
    (fun n : ℕ ↦ Real.exp (u * f.khinchinNormalize t n))
    (integrable_of_summable_toReal_mul_norm' (f.khinchinPMF R t) hsummable_norm)]
  have htsum : (∑' n : ℕ, (f.khinchinPMF R t n).toReal • Real.exp (u * f.khinchinNormalize t n)) =
      (Real.exp (-(u * f.tiltedMean t / σ)) / f.evalAt t) *
        f.evalAt (t * Real.exp (u / σ)) := by simpa only [smul_eq_mul] using hsum_pmf.tsum_eq
  rw [htsum, hprod, ← Real.exp_log (hf.evalAt_pos ht_ico.1 ht_ico.2),
    ← Real.exp_log (hf.evalAt_pos hexp_su_ioo.1.le hexp_su_ioo.2),
    ← fulcrum_def, ← fulcrum_def, ← deriv_fulcrum_eq_tiltedMean hf hs, div_eq_mul_inv,
    ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, shiftedFulcrum_def]
  congr 1; ring

/-- For a Khinchin series `f` on `[0, R)` and `s < Real.log R`, `0` belongs to the interior of the
exponential integrability set `ProbabilityTheory.integrableExpSet id
(f.khinchinNormMeasure R (Real.exp s))`. -/
theorem zero_mem_interior_integrableExpSet_khinchinNormMeasure {f : ℝ⟦X⟧} {R s : ℝ}
    (hf : IsKhinchin f R) (hs : s < Real.log R) :
    (0 : ℝ) ∈ interior
      (ProbabilityTheory.integrableExpSet id (f.khinchinNormMeasure R (Real.exp s))) := by
  have hr_pos : 0 < f.khinchinStd (Real.exp s) * (Real.log R - s) :=
    mul_pos (khinchinStd_pos hf (exp_mem_Ioo_of_lt_log hf.radius_pos hs)) (sub_pos.mpr hs)
  refine interior_maximal (fun u hu ↦ ?_) Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
  rw [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq, ← ProbabilityTheory.mgf_pos_iff,
    mgf_khinchinNormMeasure_exp hf hs hu]
  exact Real.exp_pos _

/-! ### Log-MGF Cumulant Recurrence and Maciá's Cumulant-Ratio Criterion -/

/-- **Leibniz log-MGF derivative recurrence**: if `φ : ℝ → ℝ` is smooth (`C^∞`) at `0`, then
`iteratedDeriv (m + 1) (fun u ↦ Real.exp (φ u)) 0` is expressed in terms of lower derivatives
`iteratedDeriv i (fun u ↦ Real.exp (φ u)) 0` (`i ≤ m`) and the cumulants
`iteratedDeriv (m - i + 1) φ 0`. -/
theorem iteratedDeriv_succ_exp_zero {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ ⊤ φ 0) (m : ℕ) :
    iteratedDeriv (m + 1) (fun u ↦ Real.exp (φ u)) 0 =
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * iteratedDeriv i (fun u ↦ Real.exp (φ u)) 0 *
          iteratedDeriv (m - i + 1) φ 0 := by
  let M : ℝ → ℝ := fun u ↦ Real.exp (φ u)
  have hev : deriv M =ᶠ[𝓝 0] M * deriv φ := by
    filter_upwards [(hφ.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).eventually (by simp)] with y hy
    exact ((Real.hasDerivAt_exp (φ y)).comp y (hy.differentiableAt one_ne_zero).hasDerivAt).deriv
  have hM_cd : ContDiffAt ℝ (m : ℕ) M 0 :=
    Real.contDiff_exp.contDiffAt.comp 0 (hφ.of_le (by simp))
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m,
    iteratedDeriv_mul hM_cd (hφ.derivWithin (by simp))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← iteratedDeriv_succ']

/-- **Cumulant-to-moment recurrence**: if `φ : ℝ → ℝ` is smooth at `0` with
`iteratedDeriv 1 φ 0 = 0` and `iteratedDeriv 2 φ 0 = 1`, then for every integer `m ≥ 1`,
`iteratedDeriv (m + 1) (fun u ↦ Real.exp (φ u)) 0` equals
`m * iteratedDeriv (m - 1) (fun u ↦ Real.exp (φ u)) 0 +
  ∑ j ∈ Finset.Icc 3 (m + 1), (m.choose (j - 1) : ℝ) * iteratedDeriv j φ 0 *
    iteratedDeriv (m + 1 - j) (fun u ↦ Real.exp (φ u)) 0`. -/
theorem cumulant_moment_recurrence {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ ⊤ φ 0)
    (hφ1 : iteratedDeriv 1 φ 0 = 0) (hφ2 : iteratedDeriv 2 φ 0 = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv (m + 1) (fun u ↦ Real.exp (φ u)) 0 =
      (m : ℝ) * iteratedDeriv (m - 1) (fun u ↦ Real.exp (φ u)) 0 +
        ∑ j ∈ Finset.Icc 3 (m + 1),
          (m.choose (j - 1) : ℝ) * iteratedDeriv j φ 0 *
            iteratedDeriv (m + 1 - j) (fun u ↦ Real.exp (φ u)) 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_eq_add_one, iteratedDeriv_succ_exp_zero hφ (n + 1), Finset.sum_range_succ,
    show n + 1 - (n + 1) + 1 = 1 by omega, hφ1, mul_zero, add_zero, Finset.sum_range_succ,
    show n + 1 - n + 1 = 2 by omega, hφ2, Nat.choose_succ_self_right n, mul_one, add_comm,
    Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ n + 2 - i)
    (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact ⟨n + 2 - j, Finset.mem_range.mpr (by omega),
      by omega⟩)
    (fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  rw [show n + 1 - i + 1 = n + 2 - i by omega, show n + 2 - i - 1 = n + 1 - i by omega,
    show n + 2 - (n + 2 - i) = i by omega, Nat.choose_symm (by omega : i ≤ n + 1)]; ring

private lemma integral_pow_khinchinNormMeasure_exp {f : ℝ⟦X⟧} {R s : ℝ} (hf : IsKhinchin f R)
    (hs : s < Real.log R) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂f.khinchinNormMeasure R (Real.exp s) =
      iteratedDeriv k (fun u ↦ Real.exp (f.shiftedFulcrum s u)) 0 := by
  have hmgf := ProbabilityTheory.iteratedDeriv_mgf_zero
    (zero_mem_interior_integrableExpSet_khinchinNormMeasure hf hs) k
  simp only [Pi.pow_apply, id_eq] at hmgf; rw [← hmgf]
  have hr_pos : 0 < f.khinchinStd (Real.exp s) * (Real.log R - s) :=
    mul_pos (khinchinStd_pos hf (exp_mem_Ioo_of_lt_log hf.radius_pos hs)) (sub_pos.mpr hs)
  exact (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hr_pos)
    (fun _ hu ↦ mgf_khinchinNormMeasure_exp hf hs hu)).iteratedDeriv_eq k

/-- Raw `k`-th moment of the standard normal distribution `gaussianReal 0 1` expressed as the
`k`-th derivative of `u ↦ Real.exp (u ^ 2 / 2)` at `0`. -/
theorem integral_pow_gaussianReal_zero_one (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂ProbabilityTheory.gaussianReal 0 1 =
      iteratedDeriv k (fun u : ℝ ↦ Real.exp (u ^ 2 / 2)) 0 := by
  have hint : (0 : ℝ) ∈
      interior (ProbabilityTheory.integrableExpSet id (ProbabilityTheory.gaussianReal 0 1)) := by
    rw [ProbabilityTheory.integrableExpSet_id_gaussianReal, interior_univ]; exact Set.mem_univ 0
  have hmgf := ProbabilityTheory.iteratedDeriv_mgf_zero hint k
  simp only [Pi.pow_apply, id_eq] at hmgf
  rw [← hmgf, ProbabilityTheory.mgf_id_gaussianReal]; congr 1; ext u; simp

private lemma iteratedDeriv_sq_div_two_zero (j : ℕ) :
    iteratedDeriv j (fun u : ℝ ↦ u ^ 2 / 2) 0 = if j = 2 then 1 else 0 := by
  rw [iteratedDeriv_div_const, iteratedDeriv_pow 2 j]
  rcases j with _ | _ | _ | j <;> simp [Nat.descFactorial]

/-- **Convergence of moments along the fulcrum**: for a Khinchin series `f` on `[0, R)`, if
`iteratedDeriv j f.fulcrum s / (iteratedDeriv 2 f.fulcrum s) ^ ((j : ℝ) / 2) → 0` along
`𝓝[<] (Real.log R)` for every `j ≥ 3`, then every `k`-th raw moment of
`f.khinchinNormMeasure R (Real.exp s)` converges to the `k`-th moment of `gaussianReal 0 1` along
`𝓝[<] (Real.log R)`. -/
theorem tendsto_integral_pow_khinchinNormMeasure_fulcrum {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R)
    (hcum : ∀ j : ℕ, 3 ≤ j →
      Tendsto (fun s ↦ iteratedDeriv j f.fulcrum s / (iteratedDeriv 2 f.fulcrum s) ^ ((j : ℝ) / 2))
        (𝓝[<] (Real.log R)) (𝓝 0))
    (k : ℕ) :
    Tendsto (fun s ↦ ∫ x : ℝ, x ^ k ∂f.khinchinNormMeasure R (Real.exp s))
      (𝓝[<] (Real.log R)) (𝓝 (∫ x : ℝ, x ^ k ∂ProbabilityTheory.gaussianReal 0 1)) := by
  let M : ℝ → ℕ → ℝ := fun s n ↦ iteratedDeriv n (fun u ↦ Real.exp (f.shiftedFulcrum s u)) 0
  let MZ : ℕ → ℝ := fun n ↦ iteratedDeriv n (fun u : ℝ ↦ Real.exp (u ^ 2 / 2)) 0
  suffices hM : ∀ n : ℕ, Tendsto (fun s ↦ M s n) (𝓝[<] (Real.log R)) (𝓝 (MZ n)) by
    rw [integral_pow_gaussianReal_zero_one k]
    exact (hM k).congr' (eventually_nhdsWithin_of_forall fun s hs ↦
      (integral_pow_khinchinNormMeasure_exp hf hs k).symm)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [show (fun s ↦ M s 0) = fun _ ↦ (1 : ℝ) by ext s; simp [M],
        show MZ 0 = 1 by simp [MZ]]; exact tendsto_const_nhds
    · have hZ_rec : MZ (m + 1) = ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * MZ i * iteratedDeriv (m - i + 1) (fun u : ℝ ↦ u ^ 2 / 2) 0 :=
        iteratedDeriv_succ_exp_zero (by fun_prop) m
      have hM_eq : (fun s ↦ M s (m + 1)) =ᶠ[𝓝[<] (Real.log R)] fun s ↦
          ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * M s i * iteratedDeriv (m - i + 1) (f.shiftedFulcrum s) 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hr_pos : 0 < f.khinchinStd (Real.exp s) * (Real.log R - s) :=
          mul_pos (khinchinStd_pos hf (exp_mem_Ioo_of_lt_log hf.radius_pos hs)) (sub_pos.mpr hs)
        exact iteratedDeriv_succ_exp_zero
          (contDiffAt_shiftedFulcrum hf hs (Metric.mem_ball_self hr_pos)) m
      rw [hZ_rec]
      refine Tendsto.congr' hM_eq.symm (tendsto_finsetSum (Finset.range (m + 1)) fun i hi ↦ ?_)
      have hMi : Tendsto (fun s ↦ M s i) (𝓝[<] (Real.log R)) (𝓝 (MZ i)) :=
        ih i (Finset.mem_range.mp hi)
      have hκ : Tendsto (fun s ↦ iteratedDeriv (m - i + 1) (f.shiftedFulcrum s) 0)
          (𝓝[<] (Real.log R))
          (𝓝 (iteratedDeriv (m - i + 1) (fun u : ℝ ↦ u ^ 2 / 2) 0)) := by
        rw [iteratedDeriv_sq_div_two_zero]
        rcases lt_trichotomy (m - i + 1) 2 with hj1 | hj2 | hj3
        · rw [show m - i + 1 = 1 by omega]; simp only [OfNat.one_ne_ofNat, ↓reduceIte]
          exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
            (iteratedDeriv_one_shiftedFulcrum_zero hf hs).symm)
        · rw [hj2]; simp only [↓reduceIte]
          exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
            (iteratedDeriv_two_shiftedFulcrum_zero hf hs).symm)
        · rw [ite_eq_right (by omega)]
          exact (hcum (m - i + 1) hj3).congr' (eventually_nhdsWithin_of_forall fun s hs ↦
            (iteratedDeriv_shiftedFulcrum_zero_of_two_le hf hs (by omega)).symm)
      exact (hMi.const_mul (m.choose i : ℝ)).mul hκ

/-- **Convergence of moments in radial coordinates**: under the cumulant-ratio hypothesis of
`PowerSeries.tendsto_integral_pow_khinchinNormMeasure_fulcrum`, every `k`-th raw moment of
`f.khinchinNormMeasure R t` converges to that of `gaussianReal 0 1` along `𝓝[<] R`. -/
theorem tendsto_integral_pow_khinchinNormMeasure {f : ℝ⟦X⟧} {R : ℝ} (hf : IsKhinchin f R)
    (hcum : ∀ j : ℕ, 3 ≤ j →
      Tendsto (fun s ↦ iteratedDeriv j f.fulcrum s / (iteratedDeriv 2 f.fulcrum s) ^ ((j : ℝ) / 2))
        (𝓝[<] (Real.log R)) (𝓝 0))
    (k : ℕ) :
    Tendsto (fun t ↦ ∫ x : ℝ, x ^ k ∂f.khinchinNormMeasure R t)
      (𝓝[<] R) (𝓝 (∫ x : ℝ, x ^ k ∂ProbabilityTheory.gaussianReal 0 1)) :=
  (tendsto_nhdsWithin_Iio_iff_exp hf.radius_pos
    (fun t ↦ ∫ x : ℝ, x ^ k ∂f.khinchinNormMeasure R t)
    (𝓝 (∫ x : ℝ, x ^ k ∂ProbabilityTheory.gaussianReal 0 1))).mpr
    (tendsto_integral_pow_khinchinNormMeasure_fulcrum hf hcum k)

/-- **Maciá's cumulant-ratio criterion for Gaussianity**: if `f` is a Khinchin power series on
`[0, R)` whose fulcrum derivatives satisfy
`iteratedDeriv j f.fulcrum s / (iteratedDeriv 2 f.fulcrum s) ^ ((j : ℝ) / 2) → 0` along
`𝓝[<] (Real.log R)` for every `j ≥ 3`, then `f` is a Gaussian Khinchin family on `[0, R)`. -/
theorem isGaussianKhinchin_of_tendsto_iteratedDeriv_fulcrum {f : ℝ⟦X⟧} {R : ℝ}
    (hf : IsKhinchin f R)
    (hcum : ∀ j : ℕ, 3 ≤ j →
      Tendsto (fun s ↦ iteratedDeriv j f.fulcrum s / (iteratedDeriv 2 f.fulcrum s) ^ ((j : ℝ) / 2))
        (𝓝[<] (Real.log R)) (𝓝 0)) :
    IsGaussianKhinchin f R := by
  have hint : ∀ k : ℕ, ∀ᶠ s in 𝓝[<] (Real.log R),
      Integrable (fun x : ℝ ↦ x ^ k)
        ((f.khinchinNormProbMeasure R (Real.exp s) : ProbabilityMeasure ℝ) : Measure ℝ) := by
    intro k; filter_upwards [self_mem_nhdsWithin] with s hs
    rw [coe_khinchinNormProbMeasure]
    exact ProbabilityTheory.integrable_pow_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_khinchinNormMeasure hf hs) k
  have hmom : ∀ k : ℕ,
      Tendsto (fun s ↦ ∫ x : ℝ, x ^ k ∂
        ((f.khinchinNormProbMeasure R (Real.exp s) : ProbabilityMeasure ℝ) : Measure ℝ))
        (𝓝[<] (Real.log R)) (𝓝 (∫ x : ℝ, x ^ k ∂ProbabilityTheory.gaussianReal 0 1)) := by
    intro k; simp_rw [coe_khinchinNormProbMeasure]
    exact tendsto_integral_pow_khinchinNormMeasure_fulcrum hf hcum k
  exact (tendsto_nhdsWithin_Iio_iff_exp hf.radius_pos
    (fun t ↦ f.khinchinNormProbMeasure R t)
    (𝓝 ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩)).mpr
    (ProbabilityTheory.tendsto_probabilityMeasure_gaussianReal_of_moments 0 1 hint hmom)

/-! ### Non-Tautology and Non-Vacuity Witnesses -/

/-- Non-tautology witness: the binomial polynomial `1 + X : ℝ⟦X⟧` on `[0, 1)` is a Khinchin series
that is not Gaussian, as its characteristic function at `π / 2` tends to `0` as `t → 1⁻`. -/
theorem not_isGaussianKhinchin_one_add_X : ¬ IsGaussianKhinchin (1 + X : ℝ⟦X⟧) 1 := by
  intro hG
  have hcf := (isGaussianKhinchin_iff_tendsto_charFun (1 + X : ℝ⟦X⟧) 1).mp hG (Real.pi / 2)
  have heval_c : ∀ z : ℂ, ((1 + X : ℝ⟦X⟧).map (algebraMap ℝ ℂ)).evalAt z = 1 + z := fun z ↦ by
    rw [show (1 + X : ℝ⟦X⟧).map (algebraMap ℝ ℂ) = 1 + X by simp,
      (onOpenDisc_one (R := ℂ)).evalAt_add (onOpenDisc_X (R := ℂ)) (lt_add_one ‖z‖),
      evalAt_one, evalAt_X]
  have heval_r : ∀ t : ℝ, (1 + X : ℝ⟦X⟧).evalAt t = 1 + t := fun t ↦ by
    rw [(onOpenDisc_one (R := ℝ)).evalAt_add (onOpenDisc_X (R := ℝ)) (lt_add_one ‖t‖),
      evalAt_one, evalAt_X]
  have hstd_lim : Tendsto (fun t : ℝ ↦ (1 + X : ℝ⟦X⟧).khinchinStd t) (𝓝[<] 1) (𝓝 (1 / 2)) := by
    have hfn : (fun t : ℝ ↦ (1 + X : ℝ⟦X⟧).khinchinStd t) =
        fun t : ℝ ↦ √((t ^ 2 * 0 + t * 1) / (1 + t) - (t * 1 / (1 + t)) ^ 2) := by
      ext t
      rw [khinchinStd_def, tiltedVar_def, tiltedMean_def, heval_r,
        show d⁄dX (d⁄dX (1 + X : ℝ⟦X⟧)) = 0 by simp, show d⁄dX (1 + X : ℝ⟦X⟧) = 1 by simp,
        evalAt_one, evalAt_zero]
    rw [hfn]
    have hcont : ContinuousAt
        (fun t : ℝ ↦ √((t ^ 2 * 0 + t * 1) / (1 + t) - (t * 1 / (1 + t)) ^ 2)) 1 :=
      ((ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)).sub
        ((ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)).pow 2)).sqrt
    have hval : √(((1 : ℝ) ^ 2 * 0 + 1 * 1) / (1 + 1) - (1 * 1 / (1 + 1)) ^ 2) = 1 / 2 := by
      rw [show ((1 : ℝ) ^ 2 * 0 + 1 * 1) / (1 + 1) - (1 * 1 / (1 + 1)) ^ 2 = (1 / 2) ^ 2 by
        norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖charFun ((1 + X : ℝ⟦X⟧).khinchinNormMeasure 1 t)
      (Real.pi / 2)‖) (𝓝[<] 1) (𝓝 0) := by
    have hev : (fun t : ℝ ↦ ‖charFun ((1 + X : ℝ⟦X⟧).khinchinNormMeasure 1 t) (Real.pi / 2)‖) =ᶠ[
        𝓝[<] 1] fun t : ℝ ↦ ‖(1 : ℂ) + (t : ℂ) * Complex.exp
          (((Real.pi / 2 : ℝ) : ℂ) / (((1 + X : ℝ⟦X⟧).khinchinStd t : ℝ) : ℂ) * Complex.I)‖ /
          (1 + t) := by
      filter_upwards [inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds zero_lt_one)] with t ⟨ht1, ht0⟩
      rw [norm_charFun_khinchinNormMeasure isKhinchin_one_add_X ⟨ht0.le, ht1⟩ (Real.pi / 2),
        heval_c, heval_r]
    refine Tendsto.congr' hev.symm ?_
    have hr : Tendsto (fun t : ℝ ↦ (Real.pi / 2) / (1 + X : ℝ⟦X⟧).khinchinStd t)
        (𝓝[<] 1) (𝓝 Real.pi) := by
      convert tendsto_const_nhds.div hstd_lim (by norm_num : (1 / 2 : ℝ) ≠ 0) using 1; ring_nf
    have harg : Tendsto (fun t : ℝ ↦ (((Real.pi / 2 : ℝ) : ℂ) /
        (((1 + X : ℝ⟦X⟧).khinchinStd t : ℝ) : ℂ)) * Complex.I)
        (𝓝[<] 1) (𝓝 ((Real.pi : ℂ) * Complex.I)) := by
      simpa only [Function.comp_def, Complex.ofReal_div] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul_const Complex.I
    have ht_c : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
      convert Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hexp : Tendsto (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * Complex.exp
        (((Real.pi / 2 : ℝ) : ℂ) / (((1 + X : ℝ⟦X⟧).khinchinStd t : ℝ) : ℂ) * Complex.I))
        (𝓝[<] 1) (𝓝 ((1 : ℂ) + 1 * Complex.exp (Real.pi * Complex.I))) :=
      tendsto_const_nhds.add (ht_c.mul (Complex.continuous_exp.continuousAt.tendsto.comp harg))
    have hnum : Tendsto (fun t : ℝ ↦ ‖(1 : ℂ) + (t : ℂ) * Complex.exp
        (((Real.pi / 2 : ℝ) : ℂ) / (((1 + X : ℝ⟦X⟧).khinchinStd t : ℝ) : ℂ) * Complex.I)‖)
        (𝓝[<] 1) (𝓝 0) := by
      simpa only [show ‖(1 : ℂ) + 1 * Complex.exp (Real.pi * Complex.I)‖ = 0 by
        simp [Complex.exp_pi_mul_I]] using hexp.norm
    have hden : Tendsto (fun t : ℝ ↦ (1 : ℝ) + t) (𝓝[<] 1) (𝓝 2) := by
      convert (by fun_prop : ContinuousAt (fun t : ℝ ↦ (1 : ℝ) + t) 1).tendsto.mono_left
        nhdsWithin_le_nhds using 1; norm_num
    convert hnum.div hden (by norm_num) using 1; norm_num
  exact Complex.exp_ne_zero _
    (tendsto_nhds_unique hcf (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim))

/-- Non-tautology existential witness: there exist a Khinchin power series `f` and radius `R > 0`
that fail `PowerSeries.IsGaussianKhinchin`. -/
theorem exists_isKhinchin_not_isGaussianKhinchin :
    ∃ (f : ℝ⟦X⟧) (R : ℝ), IsKhinchin f R ∧ ¬ IsGaussianKhinchin f R :=
  ⟨1 + X, 1, isKhinchin_one_add_X, not_isGaussianKhinchin_one_add_X⟩

private noncomputable def geomShift : ℝ⟦X⟧ :=
  PowerSeries.mk fun n : ℕ ↦ if n = 0 then (0 : ℝ) else 1

private noncomputable def laguerreEGF : ℝ⟦X⟧ :=
  PowerSeries.mk fun n : ℕ ↦
    ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * coeff n (geomShift ^ k)

private lemma coeff_geomShift_pow_eq_zero {k n : ℕ} (hnk : n < k) :
    coeff n (geomShift ^ k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases eq_or_ne p.2 0 with h0 | h0
    · simp [geomShift, h0]
    · rw [ih (by omega), zero_mul]

private lemma geomShift_hasNonnegCoeffs : HasNonnegCoeffs geomShift :=
  hasNonnegCoeffs_mk_iff.mpr fun n ↦ by
    by_cases hn : n = 0 <;> [simp [hn]; simp [ite_eq_right hn]]

private lemma geomShift_onOpenDisc : geomShift.OnOpenDisc 1 :=
  onOpenDisc_of_bddAbove_norm_coeff ⟨1, by
    rintro _ ⟨n, rfl⟩; rcases n with _ | n <;> simp [geomShift]⟩

private lemma evalAt_geomShift {x : ℝ} (hx : |x| < 1) : geomShift.evalAt x = x / (1 - x) := by
  have hs := (hasSum_geometric_of_abs_lt_one hx).mul_left x
  rw [← div_eq_mul_inv] at hs
  have hs' : HasSum (fun n : ℕ ↦ coeff n geomShift * x ^ n) (x / (1 - x)) := by
    rw [← hasSum_nat_add_iff' 1]
    have hc0 : coeff 0 geomShift = 0 := by simp [geomShift]
    rw [Finset.sum_range_one, pow_zero, mul_one, hc0, sub_zero]
    exact hs.congr_fun fun n ↦ by simp [geomShift, pow_succ']
  rw [evalAt_def]; simp_rw [smul_eq_mul]; exact hs'.tsum_eq

private lemma evalAt_geomShift_pow (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    (geomShift ^ k).evalAt x = (geomShift.evalAt x) ^ k := by
  have hx_norm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, (geomShift_onOpenDisc.pow k).evalAt_mul geomShift_onOpenDisc hx_norm, ih,
      pow_succ]

private lemma laguerreEGF_onOpenDisc_and_evalAt :
    laguerreEGF.OnOpenDisc 1 ∧
      ∀ x : ℝ, |x| < 1 → laguerreEGF.evalAt x = Real.exp (x / (1 - x)) := by
  have hgnn : HasNonnegCoeffs geomShift := geomShift_hasNonnegCoeffs
  have hcoeff_nn : ∀ k n : ℕ, 0 ≤ coeff n (geomShift ^ k) := fun k n ↦
    (inferInstance : HasNonnegCoeffs (geomShift ^ k)).coeff_nonneg n
  have hdouble : ∀ x : ℝ, |x| < 1 →
      HasSum (fun n : ℕ ↦ coeff n laguerreEGF * x ^ n) (Real.exp (x / (1 - x))) := by
    intro x hx
    let F : ℕ → ℕ → ℝ := fun k n ↦ (k.factorial : ℝ)⁻¹ * (coeff n (geomShift ^ k) * x ^ n)
    have hx_norm : ‖|x|‖ < 1 := by simpa [Real.norm_eq_abs] using hx
    have hnorm_eq : ∀ k n : ℕ,
        ‖F k n‖ = (k.factorial : ℝ)⁻¹ * (coeff n (geomShift ^ k) * |x| ^ n) := fun k n ↦ by
      simp only [F, norm_mul, norm_inv, Real.norm_eq_abs, Nat.abs_cast, abs_pow,
        abs_of_nonneg (hcoeff_nn k n)]
    have hnorm_sum : Summable (fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖) := by
      rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]; dsimp only
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hsum_k : Summable (fun n ↦ coeff n (geomShift ^ k) * |x| ^ n) := by
          simpa [smul_eq_mul, Real.norm_eq_abs, abs_pow, abs_of_nonneg (hcoeff_nn k _)] using
            (geomShift_onOpenDisc.pow k).summable_norm_smul_pow hx_norm
        exact (hsum_k.mul_left (k.factorial : ℝ)⁻¹).congr fun n ↦ (hnorm_eq k n).symm
      · have heval_k : (fun k : ℕ ↦ ∑' n : ℕ, ‖F k n‖) =
            fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (geomShift.evalAt |x|) ^ k := by
          ext k; simp_rw [hnorm_eq k]; rw [tsum_mul_left]; simp_rw [← smul_eq_mul, ← evalAt_def]
          rw [evalAt_geomShift_pow k (by simpa using hx)]
        rw [heval_k]
        exact (Real.summable_pow_div_factorial (geomShift.evalAt |x|)).congr fun k ↦ by ring
    have hF_sum : Summable (Function.uncurry F) := hnorm_sum.of_norm
    have hcol : ∀ n : ℕ, (∑' k : ℕ, F k n) = coeff n laguerreEGF * x ^ n := fun n ↦ by
      rw [tsum_eq_sum (s := Finset.range (n + 1))]
      · simp only [laguerreEGF, coeff_mk, Finset.sum_mul, F]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · intro k hk; rw [Finset.mem_range, not_lt] at hk
        simp [F, coeff_geomShift_pow_eq_zero (Nat.lt_of_succ_le hk)]
    have hrow : ∀ k : ℕ, (∑' n : ℕ, F k n) = (k.factorial : ℝ)⁻¹ * (x / (1 - x)) ^ k := fun k ↦ by
      rw [tsum_mul_left]; simp_rw [← smul_eq_mul, ← evalAt_def]
      rw [evalAt_geomShift_pow k hx, evalAt_geomShift hx]
    have hsummable_n : Summable (fun n : ℕ ↦ coeff n laguerreEGF * x ^ n) := by
      convert hF_sum.prod_symm.prod using 1; ext n; exact (hcol n).symm
    refine hsummable_n.hasSum_iff.mpr ?_
    simp_rw [← hcol]; rw [hF_sum.tsum_comm]; simp_rw [hrow]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    exact tsum_congr fun k ↦ by simp [div_eq_mul_inv]
  refine ⟨onOpenDisc_iff.mpr fun r hr0 hr1 ↦ ?_, fun x hx ↦ ?_⟩
  · rw [isRestricted_iff']
    have hnn : ∀ n : ℕ, 0 ≤ coeff n laguerreEGF := fun n ↦ by
      dsimp only [laguerreEGF]; rw [coeff_mk]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hcoeff_nn k n)
    exact (hdouble r (by rwa [abs_of_pos hr0])).summable.tendsto_atTop_zero.congr fun n ↦ by
      rw [Real.norm_of_nonneg (hnn n)]
  · rw [evalAt_def]; simp_rw [smul_eq_mul]; exact (hdouble x hx).tsum_eq

private lemma isKhinchin_laguerreEGF : IsKhinchin laguerreEGF 1 := by
  have hgnn : HasNonnegCoeffs geomShift := geomShift_hasNonnegCoeffs
  rw [isKhinchin_iff]
  refine ⟨zero_lt_one, laguerreEGF_onOpenDisc_and_evalAt.1, ?_, ?_, 1, zero_lt_one, ?_⟩
  · exact hasNonnegCoeffs_mk_iff.mpr fun n ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (by positivity) ((inferInstance : HasNonnegCoeffs (geomShift ^ k)).coeff_nonneg n)
  · simp [laguerreEGF]
  · simp [laguerreEGF, Finset.sum_range_succ, geomShift]

private lemma hasDerivAt_inv_one_sub_exp {y : ℝ} (hy : y < 0) :
    HasDerivAt (fun z : ℝ ↦ (1 - Real.exp z)⁻¹)
      ((1 - Real.exp y)⁻¹ ^ 2 - (1 - Real.exp y)⁻¹) y := by
  have hne : 1 - Real.exp y ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr hy).ne'
  refine (((Real.hasDerivAt_exp y).const_sub 1).inv hne).congr_deriv ?_; field_simp; ring

private lemma iteratedDeriv_inv_one_sub_exp_sum (j : ℕ) :
    ∃ c : ℕ → ℝ, ∀ s : ℝ, s < 0 →
      iteratedDeriv j (fun y : ℝ ↦ (1 - Real.exp y)⁻¹) s =
        ∑ i ∈ Finset.range (j + 2), c i * (1 - Real.exp s)⁻¹ ^ i := by
  let u : ℝ → ℝ := fun y ↦ (1 - Real.exp y)⁻¹
  induction j with
  | zero =>
    refine ⟨fun i ↦ if i = 1 then 1 else 0, fun s _ ↦ ?_⟩
    rw [iteratedDeriv_zero, Finset.sum_range_succ, Finset.sum_range_one]; norm_num [u]
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun k ↦ (if k = 0 then 0 else ((k - 1 : ℕ) : ℝ) * c (k - 1)) -
        (if k ≤ j + 1 then (k : ℝ) * c k else 0), fun s hs ↦ ?_⟩
    have hev : iteratedDeriv j u =ᶠ[𝓝 s] fun y ↦ ∑ i ∈ Finset.range (j + 2), c i * u y ^ i :=
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs) hc
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd : HasDerivAt (fun y : ℝ ↦ ∑ i ∈ Finset.range (j + 2), c i * u y ^ i)
        (∑ i ∈ Finset.range (j + 2), c i * ((i : ℝ) * u s ^ (i - 1) * (u s ^ 2 - u s))) s :=
      HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_inv_one_sub_exp hs).pow i).const_mul (c i)
    rw [hd.deriv]
    have hterm : ∀ i : ℕ, c i * ((i : ℝ) * u s ^ (i - 1) * (u s ^ 2 - u s)) =
        (i : ℝ) * c i * u s ^ (i + 1) - (i : ℝ) * c i * u s ^ i := fun i ↦ by
      rcases i with _ | i <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]
    simp_rw [hterm, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_range_succ'
        (fun k : ℕ ↦ (if k = 0 then 0 else ((k - 1 : ℕ) : ℝ) * c (k - 1)) * u s ^ k) (j + 2)]
      simp only [↓reduceIte, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
    · rw [Finset.sum_range_succ _ (j + 2), ite_eq_right (by omega), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

private lemma iteratedDeriv_two_inv_one_sub_exp {s : ℝ} (hs : s < 0) :
    iteratedDeriv 2 (fun y : ℝ ↦ (1 - Real.exp y)⁻¹) s =
      2 * (1 - Real.exp s)⁻¹ ^ 3 - 3 * (1 - Real.exp s)⁻¹ ^ 2 + (1 - Real.exp s)⁻¹ := by
  let u : ℝ → ℝ := fun y ↦ (1 - Real.exp y)⁻¹
  have hev1 : iteratedDeriv 1 u =ᶠ[𝓝 s] fun y ↦ u y ^ 2 - u y :=
    Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs) fun y hy ↦ by
      rw [iteratedDeriv_one]; exact (hasDerivAt_inv_one_sub_exp hy).deriv
  rw [iteratedDeriv_succ, hev1.deriv_eq]
  have hd2 : HasDerivAt (fun y ↦ u y ^ 2 - u y)
      ((2 * u s ^ (2 - 1) * (u s ^ 2 - u s)) - (u s ^ 2 - u s)) s :=
    ((hasDerivAt_inv_one_sub_exp hs).pow 2).sub (hasDerivAt_inv_one_sub_exp hs)
  rw [hd2.deriv]; ring

private lemma tendsto_sum_div_cubic_rpow_atTop (c : ℕ → ℝ) {j : ℕ} (hj : 3 ≤ j) :
    Tendsto (fun x : ℝ ↦ (∑ i ∈ Finset.range (j + 2), c i * x ^ i) /
      (2 * x ^ 3 - 3 * x ^ 2 + x) ^ ((j : ℝ) / 2)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hbound : ∀ᶠ x : ℝ in atTop,
      ‖(∑ i ∈ Finset.range (j + 2), c i * x ^ i) /
        (2 * x ^ 3 - 3 * x ^ 2 + x) ^ ((j : ℝ) / 2)‖ ≤
        ∑ i ∈ Finset.range (j + 2), |c i| * x ^ ((i : ℝ) - 3 * (j : ℝ) / 2) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hcub : x ^ 3 ≤ 2 * x ^ 3 - 3 * x ^ 2 + x := by nlinarith [sq_nonneg x]
    have hrpow_le : x ^ (3 * (j : ℝ) / 2) ≤ (2 * x ^ 3 - 3 * x ^ 2 + x) ^ ((j : ℝ) / 2) := by
      rw [show x ^ (3 * (j : ℝ) / 2) = (x ^ 3) ^ ((j : ℝ) / 2) by
        rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx_pos.le]; congr 1; ring]
      exact Real.rpow_le_rpow (pow_pos hx_pos 3).le hcub (by positivity)
    have hrpow_pos : 0 < x ^ (3 * (j : ℝ) / 2) := Real.rpow_pos_of_pos hx_pos _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hrpow_pos.trans_le hrpow_le)]
    calc |∑ i ∈ Finset.range (j + 2), c i * x ^ i| /
          (2 * x ^ 3 - 3 * x ^ 2 + x) ^ ((j : ℝ) / 2)
        ≤ (∑ i ∈ Finset.range (j + 2), |c i * x ^ i|) / x ^ (3 * (j : ℝ) / 2) :=
          (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
            (hrpow_pos.trans_le hrpow_le).le).trans
            (div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              hrpow_pos hrpow_le)
      _ = ∑ i ∈ Finset.range (j + 2), |c i| * x ^ ((i : ℝ) - 3 * (j : ℝ) / 2) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_pow, abs_of_pos hx_pos, ← Real.rpow_natCast x i,
            Real.rpow_sub hx_pos, mul_div_assoc]
  have hlim : Tendsto (fun x : ℝ ↦ ∑ i ∈ Finset.range (j + 2),
      |c i| * x ^ ((i : ℝ) - 3 * (j : ℝ) / 2)) atTop (𝓝 0) := by
    rw [← (Finset.sum_const_zero : (∑ _i ∈ Finset.range (j + 2), (0 : ℝ)) = 0)]
    refine tendsto_finsetSum (Finset.range (j + 2)) fun i hi ↦ ?_
    have hexp_neg : (i : ℝ) - 3 * (j : ℝ) / 2 < 0 := by
      have hi_r : (i : ℝ) ≤ j + 1 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj_r : (3 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < -((i : ℝ) -
      3 * (j : ℝ) / 2))).congr (fun x ↦ by ring_nf) |>.const_mul |c i|
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

/-- Non-vacuity existential witness: `laguerreEGF` on `[0, 1)` (with `evalAt x = exp (x / (1 - x))`)
is a Khinchin power series satisfying Maciá's cumulant-ratio criterion, hence is Gaussian. -/
theorem exists_isGaussianKhinchin :
    ∃ (f : ℝ⟦X⟧) (R : ℝ), IsKhinchin f R ∧ IsGaussianKhinchin f R := by
  refine ⟨laguerreEGF, 1, isKhinchin_laguerreEGF,
    isGaussianKhinchin_of_tendsto_iteratedDeriv_fulcrum isKhinchin_laguerreEGF fun j hj ↦ ?_⟩
  rw [Real.log_one]
  have hfulc : ∀ s : ℝ, s < 0 → laguerreEGF.fulcrum s = (1 - Real.exp s)⁻¹ - 1 := fun s hs ↦ by
    have hexp_lt : Real.exp s < 1 := Real.exp_lt_one_iff.mpr hs
    rw [fulcrum_def, laguerreEGF_onOpenDisc_and_evalAt.2 (Real.exp s)
      (by rw [abs_of_pos (Real.exp_pos s)]; exact hexp_lt), Real.log_exp]
    have hne : 1 - Real.exp s ≠ 0 := sub_ne_zero.mpr hexp_lt.ne'
    field_simp; ring
  have hderiv_eq : ∀ s : ℝ, s < 0 → ∀ n : ℕ, 1 ≤ n →
      iteratedDeriv n laguerreEGF.fulcrum s =
        iteratedDeriv n (fun y : ℝ ↦ (1 - Real.exp y)⁻¹) s := fun s hs n hn ↦ by
    rw [(Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs) hfulc).iteratedDeriv_eq n]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hd : deriv (fun y : ℝ ↦ (1 - Real.exp y)⁻¹ - 1) =
        deriv (fun y : ℝ ↦ (1 - Real.exp y)⁻¹) := by ext y; exact deriv_sub_const 1
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hd]
  obtain ⟨c, hc⟩ := iteratedDeriv_inv_one_sub_exp_sum j
  have h1e : Tendsto (fun s : ℝ ↦ 1 - Real.exp s) (𝓝[<] 0) (𝓝 0) := by
    simpa using (by fun_prop : ContinuousAt (fun s : ℝ ↦ 1 - Real.exp s) 0).tendsto.mono_left
      nhdsWithin_le_nhds
  have hu_atTop : Tendsto (fun s : ℝ ↦ (1 - Real.exp s)⁻¹) (𝓝[<] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1e
      (eventually_nhdsWithin_of_forall fun s hs ↦ sub_pos.mpr (Real.exp_lt_one_iff.mpr hs)))
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    ((tendsto_sum_div_cubic_rpow_atTop c hj).comp hu_atTop)
  dsimp only
  rw [hderiv_eq s hs j (by omega), hderiv_eq s hs 2 (by omega), hc s hs,
    iteratedDeriv_two_inv_one_sub_exp hs]
  rfl

end PowerSeries
