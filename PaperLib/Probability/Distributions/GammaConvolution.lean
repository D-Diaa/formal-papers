module

public import PaperLib.Probability.Independence.InfiniteConvolution.Basic
public import TauCeti.MeasureTheory.Measure.Weighted
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.CharFun

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Moments.Basic

/-!
# Finite and Countable Independent Gamma Convolutions

Foundational theory for shape--scale Gamma laws, finite and countable independent Gamma
convolutions, their Laplace, moment-generating, cumulant-generating, and characteristic
functions, exact cumulants of all positive orders, the general Mellin--Tonelli negative-moment
identity, and size-biasing factorizations into exponential mixtures.

## Main declarations

* `ProbabilityTheory.gammaScaleMeasure`: shape--scale Gamma law `gammaMeasure b c⁻¹` (`0 < b`,
  `0 < c`), with probability, atomlessness, positive support, scaling, characteristic function,
  real and complex Laplace transforms, MGF, mean, and exponential specialization.
* `ProbabilityTheory.finiteGammaConv`: `N`-fold independent Gamma convolution via
  `MeasureTheory.seqConv`, with base/recursion, probability, atomlessness, positive support,
  scaling, characteristic function, Laplace transform, MGF, CGF, exact cumulants
  `((m - 1).factorial : ℝ) * ∑ i ∈ Finset.range N, b i * c i ^ m`, and mean.
* `ProbabilityTheory.countableGammaConv`: countable independent Gamma convolution via
  `MeasureTheory.infiniteConv`, with existence under `Summable (fun k ↦ b k * c k)`,
  probability, atomlessness, positive support, scaling, characteristic function, Laplace
  transform, MGF, CGF, exact cumulants, and mean under bounded scales.
* `ProbabilityTheory.gamma_mul_lintegral_rpow_neg_eq_lintegral_laplace`: general Mellin--Tonelli
  identity `Γ(q) * ∫⁻ x, x ^ (-q) dμ = ∫⁻ λ > 0, λ ^ (q - 1) * ∫⁻ x, exp (-λ x) dμ` for any
  probability measure `μ` on `(0, ∞)` and `0 < q`.
* `ProbabilityTheory.gammaScaleMeasure_weighted_toNNReal`,
  `ProbabilityTheory.finiteGammaConv_weighted_toNNReal`,
  `ProbabilityTheory.countableGammaConv_weighted_toNNReal`: size-biasing identities showing that
  reweighting a Gamma law or a finite/countable independent Gamma convolution by `Real.toNNReal`
  convolves the law with the normalized exponential mixture of its component scales.
* `ProbabilityTheory.infiniteConvExists_gammaScaleMeasure_geometric`,
  `ProbabilityTheory.not_infiniteConvExists_gammaScaleMeasure_const`: nontrivial positive and
  sharpness negative witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter BoundedContinuousFunction
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### Private Measure-Theoretic and Analytic Helpers -/

private lemma nullSingletonClass_conv_left {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    [NullSingletonClass μ] : NullSingletonClass (μ ∗ ν) := by
  refine ⟨fun a ↦ ?_⟩
  rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton a),
    Measure.prod_apply_symm (measurable_add (measurableSet_singleton a))]
  refine (lintegral_eq_zero_iff
    (measurable_measure_prodMk_right (measurable_add (measurableSet_singleton a)))).mpr
    (ae_of_all _ fun y ↦ ?_)
  change μ ((fun x : ℝ ↦ (x, y)) ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 + q.2) ⁻¹' {a})) = 0
  have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 + q.2) ⁻¹' {a}) = {a - y} := by
    ext x; simp [eq_sub_iff_add_eq]
  rw [hpre, measure_singleton]

private lemma nullSingletonClass_conv_right {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    [NullSingletonClass ν] : NullSingletonClass (μ ∗ ν) := by
  rw [Measure.conv_comm]; exact nullSingletonClass_conv_left

private lemma conv_Iic_zero_eq_zero_of_left {μ ν : Measure ℝ} [SFinite ν]
    (hμ : μ (Iic 0) = 0) (hν : ν (Iio 0) = 0) : (μ ∗ ν) (Iic 0) = 0 := by
  have haeμ : ∀ᵐ x ∂μ, 0 < x :=
    ae_iff.mpr (measure_mono_null (fun x hx ↦ not_lt.mp hx) hμ)
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iic,
    Measure.prod_apply (measurable_add measurableSet_Iic)]
  refine (lintegral_eq_zero_iff
    (measurable_measure_prodMk_left (measurable_add measurableSet_Iic))).mpr ?_
  filter_upwards [haeμ] with x hx
  exact measure_mono_null (fun y hy ↦ show y < 0 by change x + y ≤ 0 at hy; linarith) hν

private lemma conv_Iio_zero_eq_zero {μ ν : Measure ℝ} [SFinite ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) : (μ ∗ ν) (Iio 0) = 0 := by
  have haeμ : ∀ᵐ x ∂μ, 0 ≤ x :=
    ae_iff.mpr (measure_mono_null (fun x hx ↦ not_le.mp hx) hμ)
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iio,
    Measure.prod_apply (measurable_add measurableSet_Iio)]
  refine (lintegral_eq_zero_iff
    (measurable_measure_prodMk_left (measurable_add measurableSet_Iio))).mpr ?_
  filter_upwards [haeμ] with x hx
  exact measure_mono_null (fun y hy ↦ show y < 0 by change x + y < 0 at hy; linarith) hν

private lemma seqConv_Iio_zero_eq_zero {η : ℕ → Measure ℝ} [∀ k, SFinite (η k)]
    (hη : ∀ k, η k (Iio 0) = 0) : ∀ n, seqConv η n (Iio 0) = 0
  | 0 => by simp [seqConv_zero]
  | n + 1 => by
      rw [seqConv_succ]
      exact conv_Iio_zero_eq_zero (seqConv_Iio_zero_eq_zero hη n) (hη n)

private lemma seqConv_Iic_zero_eq_zero {η : ℕ → Measure ℝ} [∀ k, SFinite (η k)]
    (hη : ∀ k, η k (Iic 0) = 0) : ∀ {n}, 0 < n → seqConv η n (Iic 0) = 0
  | 0, hn => (lt_irrefl 0 hn).elim
  | 1, _ => by rw [seqConv_one]; exact hη 0
  | n + 2, _ => by
      rw [seqConv_succ]
      exact conv_Iic_zero_eq_zero_of_left (seqConv_Iic_zero_eq_zero hη (Nat.succ_pos n))
        (measure_mono_null Iio_subset_Iic_self (hη (n + 1)))

private lemma hasDerivAt_one_sub_mul (c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - c * u) (-c) t := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
  have h2 : HasDerivAt (fun u : ℝ ↦ c * u) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  simpa only [zero_sub] using h1.fun_sub h2

private lemma hasDerivAt_inv_pow_one_sub {c : ℝ} {n : ℕ} {t : ℝ} (ht : 1 - c * t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (1 - c * u)⁻¹ ^ (n + 1))
      ((n + 1 : ℝ) * c * (1 - c * t)⁻¹ ^ (n + 2)) t := by
  have hinv : HasDerivAt (fun u : ℝ ↦ (1 - c * u)⁻¹) (c * (1 - c * t)⁻¹ ^ 2) t := by
    refine ((hasDerivAt_one_sub_mul c t).inv ht).congr_deriv ?_
    rw [neg_neg, div_eq_mul_inv, inv_pow]
  refine (hinv.fun_pow (n + 1)).congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

private lemma iteratedDeriv_neg_log_one_sub {c : ℝ} :
    ∀ (m : ℕ) {t : ℝ}, 0 < 1 - c * t →
      iteratedDeriv (m + 1) (fun u : ℝ ↦ -Real.log (1 - c * u)) t =
        (m.factorial : ℝ) * c ^ (m + 1) * (1 - c * t)⁻¹ ^ (m + 1)
  | 0, t, ht => by
      rw [iteratedDeriv_one]
      have hlog : HasDerivAt (fun u : ℝ ↦ -Real.log (1 - c * u)) (c * (1 - c * t)⁻¹) t := by
        refine ((hasDerivAt_one_sub_mul c t).log ht.ne').neg.congr_deriv ?_
        rw [neg_div, neg_neg, div_eq_mul_inv]
      rw [hlog.deriv]; simp
  | m + 1, t, ht => by
      rw [iteratedDeriv_succ]
      have hopen : IsOpen {u : ℝ | 0 < 1 - c * u} :=
        isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
      have hev : iteratedDeriv (m + 1) (fun u : ℝ ↦ -Real.log (1 - c * u)) =ᶠ[𝓝 t]
          fun u : ℝ ↦ (m.factorial : ℝ) * c ^ (m + 1) * (1 - c * u)⁻¹ ^ (m + 1) := by
        filter_upwards [hopen.mem_nhds ht] with u hu
        exact iteratedDeriv_neg_log_one_sub m hu
      rw [hev.deriv_eq]
      have hd := (hasDerivAt_inv_pow_one_sub (c := c) (n := m) ht.ne').const_mul
        ((m.factorial : ℝ) * c ^ (m + 1))
      rw [hd.deriv, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

private lemma contDiffAt_neg_mul_log_one_sub {b c t : ℝ} (ht : 0 < 1 - c * t) (n : ℕ) :
    ContDiffAt ℝ n (fun u : ℝ ↦ -b * Real.log (1 - c * u)) t :=
  contDiffAt_const.mul ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).log ht.ne')

private lemma iteratedDeriv_neg_mul_log_one_sub {b c : ℝ} {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 < 1 - c * t) :
    iteratedDeriv m (fun u : ℝ ↦ -b * Real.log (1 - c * u)) t =
      ((m - 1).factorial : ℝ) * b * c ^ m * (1 - c * t)⁻¹ ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  have hfun : (fun u : ℝ ↦ -b * Real.log (1 - c * u)) =
      fun u : ℝ ↦ b * (-Real.log (1 - c * u)) := funext fun u ↦ by ring
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_neg_log_one_sub k ht,
    Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

private lemma ae_pos_infinitePi_eval {η : ℕ → Measure ℝ} [∀ k, IsProbabilityMeasure (η k)]
    (hpos : ∀ k, ∀ᵐ x ∂η k, 0 < x) :
    ∀ᵐ ω ∂Measure.infinitePi η, ∀ k, 0 < ω k := by
  rw [ae_all_iff]
  intro k
  have hk : ∀ᵐ x ∂(Measure.infinitePi η).map (fun ω : ℕ → ℝ ↦ ω k), x ∈ Ioi (0 : ℝ) := by
    rw [Measure.infinitePi_map_eval η k]; exact hpos k
  exact (ae_map_iff (measurable_pi_apply k).aemeasurable measurableSet_Ioi).mp hk

/-! ### Section 1: Shape--Scale Gamma Law -/

section GammaScale

/-- The shape--scale Gamma probability law on `ℝ` with shape `b` and scale `c`, defined directly
as Mathlib's `gammaMeasure b c⁻¹`. -/
def gammaScaleMeasure (b c : ℝ) : Measure ℝ := gammaMeasure b c⁻¹

/-- Definitional unfolding of `gammaScaleMeasure` in terms of `gammaMeasure`. -/
theorem gammaScaleMeasure_def (b c : ℝ) :
    gammaScaleMeasure b c = gammaMeasure b c⁻¹ := by unfold gammaScaleMeasure; rfl

/-- For positive shape and scale, `gammaScaleMeasure b c` is a probability measure. -/
theorem isProbabilityMeasure_gammaScaleMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (gammaScaleMeasure b c) := by
  rw [gammaScaleMeasure_def]; exact isProbabilityMeasure_gammaMeasure hb (inv_pos.mpr hc)

/-- Every `gammaScaleMeasure b c` has null singletons (is atomless). -/
instance nullSingletonClass_gammaScaleMeasure (b c : ℝ) :
    NullSingletonClass (gammaScaleMeasure b c) := by rw [gammaScaleMeasure_def]; infer_instance

/-- Every `gammaScaleMeasure b c` is sigma-finite. -/
instance sigmaFinite_gammaScaleMeasure (b c : ℝ) :
    SigmaFinite (gammaScaleMeasure b c) := by rw [gammaScaleMeasure_def]; infer_instance

/-- Every `gammaScaleMeasure b c` assigns zero mass to `(-∞, 0]`. -/
@[simp, grind =]
theorem gammaScaleMeasure_Iic_zero (b c : ℝ) :
    gammaScaleMeasure b c (Iic 0) = 0 := by
  rw [gammaScaleMeasure_def]
  exact measure_mono_null (fun x hx ↦ not_lt.mpr hx)
    (ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure b c⁻¹))

/-- Positive scaling of `gammaScaleMeasure b c` multiplies its scale parameter by `a`. -/
@[simp]
theorem gammaScaleMeasure_map_const_mul {b c a : ℝ} (ha : 0 < a) :
    (gammaScaleMeasure b c).map (a * ·) = gammaScaleMeasure b (a * c) := by
  rw [gammaScaleMeasure_def, gammaScaleMeasure_def,
    TauCeti.Probability.gammaMeasure_map_const_mul ha, div_eq_mul_inv, ← mul_inv, mul_comm c a]

/-- At unit shape `b = 1`, `gammaScaleMeasure 1 c` equals `expMeasure c⁻¹`. -/
@[simp, grind =]
theorem gammaScaleMeasure_one_eq_expMeasure (c : ℝ) :
    gammaScaleMeasure 1 c = expMeasure c⁻¹ := by rw [gammaScaleMeasure_def]; rfl

/-- The characteristic function of `gammaScaleMeasure b c` (`0 < b`, `0 < c`). -/
@[simp]
theorem charFun_gammaScaleMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    charFun (gammaScaleMeasure b c) t = (1 - Complex.I * (t : ℂ) * (c : ℂ)) ^ (-(b : ℂ)) := by
  rw [gammaScaleMeasure_def, TauCeti.Probability.charFun_gammaMeasure hb (inv_pos.mpr hc)]
  congr 1; simp [div_eq_mul_inv]

/-- The moment-generating function of `gammaScaleMeasure b c` for `t < c⁻¹`. -/
@[simp]
theorem mgf_id_gammaScaleMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {t : ℝ} (ht : t < c⁻¹) :
    mgf id (gammaScaleMeasure b c) t = (1 - c * t) ^ (-b) := by
  rw [gammaScaleMeasure_def, TauCeti.Probability.mgf_id_gammaMeasure hb (inv_pos.mpr hc) ht]
  congr 1; rw [div_inv_eq_mul, mul_comm]

/-- The real Laplace transform of `gammaScaleMeasure b c` for `-c⁻¹ < lam`. -/
@[simp]
theorem laplace_gammaScaleMeasure {b c lam : ℝ} (hb : 0 < b) (hc : 0 < c) (hlam : -c⁻¹ < lam) :
    ∫ x, Real.exp (-(lam * x)) ∂gammaScaleMeasure b c = (1 + lam * c) ^ (-b) := by
  have hmgf := mgf_id_gammaScaleMeasure hb hc (t := -lam) (by linarith)
  rw [mgf] at hmgf; simp only [id_eq, neg_mul] at hmgf; rw [hmgf]; congr 1; ring

/-- The complex Laplace transform of `gammaScaleMeasure b c` for `-c⁻¹ < z.re`. -/
theorem complexLaplace_gammaScaleMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {z : ℂ} (hz : -c⁻¹ < z.re) :
    ∫ x, Complex.exp (-(z * (x : ℂ))) ∂gammaScaleMeasure b c =
      (1 + z * (c : ℂ)) ^ (-(b : ℂ)) := by
  have hcmgf := TauCeti.Probability.complexMGF_id_gammaMeasure hb (inv_pos.mpr hc)
    (z := -z) (by rw [Complex.neg_re]; linarith)
  rw [complexMGF] at hcmgf; simp only [id_eq, neg_mul] at hcmgf
  rw [gammaScaleMeasure_def, hcmgf]
  congr 1; simp only [Complex.ofReal_inv, div_inv_eq_mul, neg_mul, sub_neg_eq_add]

/-- The mean of `gammaScaleMeasure b c` is `b * c`. -/
@[simp]
theorem integral_id_gammaScaleMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∫ x, x ∂gammaScaleMeasure b c = b * c := by
  rw [gammaScaleMeasure_def, TauCeti.Probability.integral_id_gammaMeasure hb (inv_pos.mpr hc),
    div_inv_eq_mul]

/-- The extended first moment of `gammaScaleMeasure b c` is `ENNReal.ofReal (b * c)`. -/
theorem lintegral_toNNReal_gammaScaleMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂gammaScaleMeasure b c = ENNReal.ofReal (b * c) := by
  rw [gammaScaleMeasure_def]
  have hint : Integrable (fun x : ℝ ↦ x) (gammaMeasure b c⁻¹) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hb (inv_pos.mpr hc) 1
  have hmean : ∫ x, x ∂gammaMeasure b c⁻¹ = b * c := by
    rw [TauCeti.Probability.integral_id_gammaMeasure hb (inv_pos.mpr hc), div_inv_eq_mul]
  rw [← hmean, ofReal_integral_eq_lintegral_ofReal hint
    ((TauCeti.Probability.ae_pos_gammaMeasure b c⁻¹).mono fun _ hx ↦ hx.le)]
  exact lintegral_congr fun _ ↦ rfl

end GammaScale

/-! ### Section 2: Finite Independent Gamma Convolutions -/

section FiniteGammaConv

/-- The `N`-fold independent Gamma convolution of `gammaScaleMeasure (b i) (c i)` for
`i = 0, …, N - 1`, constructed via `MeasureTheory.seqConv`. -/
def finiteGammaConv (N : ℕ) (b c : ℕ → ℝ) : Measure ℝ :=
  seqConv (fun k ↦ gammaScaleMeasure (b k) (c k)) N

/-- Definitional unfolding of `finiteGammaConv` in terms of `MeasureTheory.seqConv`. -/
theorem finiteGammaConv_def (N : ℕ) (b c : ℕ → ℝ) :
    finiteGammaConv N b c = seqConv (fun k ↦ gammaScaleMeasure (b k) (c k)) N := by
  unfold finiteGammaConv; rfl

/-- The empty Gamma convolution is the Dirac mass at `0`. -/
@[simp, grind =]
theorem finiteGammaConv_zero (b c : ℕ → ℝ) : finiteGammaConv 0 b c = Measure.dirac 0 := by
  rw [finiteGammaConv_def, seqConv_zero]

/-- The one-term Gamma convolution equals the `0`-th Gamma factor. -/
theorem finiteGammaConv_one (b c : ℕ → ℝ) :
    finiteGammaConv 1 b c = gammaScaleMeasure (b 0) (c 0) := by
  rw [finiteGammaConv_def, seqConv_one]

/-- Recursion step for `finiteGammaConv`. -/
@[simp, grind =]
theorem finiteGammaConv_succ (N : ℕ) (b c : ℕ → ℝ) :
    finiteGammaConv (N + 1) b c = finiteGammaConv N b c ∗ gammaScaleMeasure (b N) (c N) := by
  rw [finiteGammaConv_def, finiteGammaConv_def, seqConv_succ]

/-- Every `finiteGammaConv N b c` is s-finite. -/
instance sFinite_finiteGammaConv (N : ℕ) (b c : ℕ → ℝ) :
    SFinite (finiteGammaConv N b c) := by rw [finiteGammaConv_def]; infer_instance

/-- For positive shape and scale parameters, `finiteGammaConv N b c` is a probability measure. -/
theorem isProbabilityMeasure_finiteGammaConv (N : ℕ) {b c : ℕ → ℝ}
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) : IsProbabilityMeasure (finiteGammaConv N b c) := by
  rw [finiteGammaConv_def]
  exact isProbabilityMeasure_seqConv
    (fun k ↦ isProbabilityMeasure_gammaScaleMeasure (hb k) (hc k)) N

/-- Any nonempty finite Gamma convolution (`0 < N`) has null singletons. -/
theorem nullSingletonClass_finiteGammaConv {N : ℕ} (hN : 0 < N) (b c : ℕ → ℝ) :
    NullSingletonClass (finiteGammaConv N b c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [finiteGammaConv_succ]; exact nullSingletonClass_conv_right

/-- Any nonempty finite Gamma convolution (`0 < N`) assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem finiteGammaConv_Iic_zero {N : ℕ} (hN : 0 < N) (b c : ℕ → ℝ) :
    finiteGammaConv N b c (Iic 0) = 0 := by
  rw [finiteGammaConv_def]
  exact seqConv_Iic_zero_eq_zero (fun k ↦ gammaScaleMeasure_Iic_zero (b k) (c k)) hN

/-- Positive scaling of `finiteGammaConv N b c` scales all component scale parameters by `a`. -/
@[simp]
theorem finiteGammaConv_map_const_mul (N : ℕ) (b c : ℕ → ℝ) {a : ℝ} (ha : 0 < a) :
    (finiteGammaConv N b c).map (a * ·) = finiteGammaConv N b (fun k ↦ a * c k) := by
  rw [finiteGammaConv_def, finiteGammaConv_def]
  have h := seqConv_map_continuousLinearMap (η := fun k ↦ gammaScaleMeasure (b k) (c k))
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a) N
  have hfun : (⇑(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a)) = fun x : ℝ ↦ a * x :=
    funext fun x ↦ by simp [mul_comm]
  rw [hfun] at h; rw [h]
  congr 1; funext k; exact gammaScaleMeasure_map_const_mul ha

/-- The characteristic function of `finiteGammaConv N b c` is the product of component
characteristic functions. -/
@[simp]
theorem charFun_finiteGammaConv (N : ℕ) {b c : ℕ → ℝ}
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (t : ℝ) :
    charFun (finiteGammaConv N b c) t =
      ∏ i ∈ Finset.range N, (1 - Complex.I * (t : ℂ) * (c i : ℂ)) ^ (-(b i : ℂ)) := by
  have _ : ∀ k, IsProbabilityMeasure (gammaScaleMeasure (b k) (c k)) :=
    fun k ↦ isProbabilityMeasure_gammaScaleMeasure (hb k) (hc k)
  rw [finiteGammaConv_def, charFun_seqConv]
  exact Finset.prod_congr rfl fun i _ ↦ charFun_gammaScaleMeasure (hb i) (hc i) t

/-- The moment-generating function of `finiteGammaConv N b c` for `t < (c i)⁻¹` (`i < N`). -/
@[simp]
theorem mgf_id_finiteGammaConv (N : ℕ) {b c : ℕ → ℝ}
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) {t : ℝ}
    (ht : ∀ i ∈ Finset.range N, t < (c i)⁻¹) :
    mgf id (finiteGammaConv N b c) t = ∏ i ∈ Finset.range N, (1 - c i * t) ^ (-b i) := by
  induction N with
  | zero =>
      rw [finiteGammaConv_zero, Finset.range_zero, Finset.prod_empty, mgf, integral_dirac]; simp
  | succ N ih =>
      rw [finiteGammaConv_succ, TauCeti.mgf_id_conv, Pi.mul_apply,
        ih (fun i hi ↦ ht i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))),
        mgf_id_gammaScaleMeasure (hb N) (hc N) (ht N (Finset.self_mem_range_succ N)),
        Finset.prod_range_succ]

/-- The real Laplace transform of `finiteGammaConv N b c` for `-(c i)⁻¹ < lam` (`i < N`). -/
@[simp]
theorem laplace_finiteGammaConv (N : ℕ) {b c : ℕ → ℝ}
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) {lam : ℝ}
    (hlam : ∀ i ∈ Finset.range N, -(c i)⁻¹ < lam) :
    ∫ x, Real.exp (-(lam * x)) ∂finiteGammaConv N b c =
      ∏ i ∈ Finset.range N, (1 + lam * c i) ^ (-b i) := by
  have hmgf := mgf_id_finiteGammaConv N hb hc (t := -lam) (fun i hi ↦ by linarith [hlam i hi])
  rw [mgf] at hmgf; simp only [id_eq, neg_mul] at hmgf; rw [hmgf]
  exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring

/-- The cumulant-generating function of `finiteGammaConv N b c` for `t < (c i)⁻¹` (`i < N`). -/
@[simp]
theorem cgf_id_finiteGammaConv (N : ℕ) {b c : ℕ → ℝ}
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) {t : ℝ}
    (ht : ∀ i ∈ Finset.range N, t < (c i)⁻¹) :
    cgf id (finiteGammaConv N b c) t =
      ∑ i ∈ Finset.range N, (-b i * Real.log (1 - c i * t)) := by
  have hpos (i : ℕ) (hi : i ∈ Finset.range N) : 0 < 1 - c i * t := by
    have := mul_lt_mul_of_pos_left (ht i hi) (hc i)
    rw [mul_inv_cancel₀ (hc i).ne'] at this; linarith
  rw [cgf, mgf_id_finiteGammaConv N hb hc ht,
    Real.log_prod (fun i hi ↦ (Real.rpow_pos_of_pos (hpos i hi) _).ne')]
  exact Finset.sum_congr rfl fun i hi ↦ Real.log_rpow (hpos i hi) (-b i)

/-- **Exact cumulants of `finiteGammaConv N b c`**: for every integer `m ≥ 1`, the `m`-th cumulant
is `(m - 1)! * ∑_{i < N} b_i c_i^m`. -/
theorem iteratedDeriv_cgf_finiteGammaConv_zero (N : ℕ) {b c : ℕ → ℝ}
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m (cgf id (finiteGammaConv N b c)) 0 =
      ((m - 1).factorial : ℝ) * ∑ i ∈ Finset.range N, b i * (c i) ^ m := by
  have hopen : IsOpen (⋂ i ∈ Finset.range N, Iio (c i)⁻¹) :=
    (Finset.finite_toSet _).isOpen_biInter fun _ _ ↦ isOpen_Iio
  have hmem0 : (0 : ℝ) ∈ ⋂ i ∈ Finset.range N, Iio (c i)⁻¹ := by
    simp only [mem_iInter, mem_Iio]; exact fun i _ ↦ inv_pos.mpr (hc i)
  have hev : cgf id (finiteGammaConv N b c) =ᶠ[𝓝 0]
      fun t : ℝ ↦ ∑ i ∈ Finset.range N, (-b i * Real.log (1 - c i * t)) := by
    filter_upwards [hopen.mem_nhds hmem0] with t ht
    simp only [mem_iInter, mem_Iio] at ht; exact cgf_id_finiteGammaConv N hb hc ht
  rw [hev.iteratedDeriv_eq m, iteratedDeriv_fun_sum (fun i _ ↦
    contDiffAt_neg_mul_log_one_sub (by simp) m), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_neg_mul_log_one_sub hm (by simp)]
  simp only [mul_zero, sub_zero, inv_one, one_pow, mul_one]; ring

/-- The mean of `finiteGammaConv N b c` is `∑_{i < N} b_i c_i`. -/
@[simp]
theorem integral_id_finiteGammaConv (N : ℕ) {b c : ℕ → ℝ}
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    ∫ x, x ∂finiteGammaConv N b c = ∑ i ∈ Finset.range N, b i * c i := by
  have _ : IsProbabilityMeasure (finiteGammaConv N b c) :=
    isProbabilityMeasure_finiteGammaConv N hb hc
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (finiteGammaConv N b c)) := by
    have hsub : (⋂ i ∈ Finset.range N, Iio (c i)⁻¹) ⊆
        integrableExpSet id (finiteGammaConv N b c) := fun t ht ↦ by
      simp only [mem_iInter, mem_Iio] at ht
      have hpos : 0 < mgf id (finiteGammaConv N b c) t := by
        rw [mgf_id_finiteGammaConv N hb hc ht]
        refine Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos ?_ _
        have := mul_lt_mul_of_pos_left (ht i hi) (hc i)
        rw [mul_inv_cancel₀ (hc i).ne'] at this; linarith
      by_contra hnot; rw [mgf_undef hnot] at hpos; exact lt_irrefl 0 hpos
    refine interior_maximal hsub ((Finset.finite_toSet _).isOpen_biInter fun _ _ ↦ isOpen_Iio) ?_
    simp only [mem_iInter, mem_Iio]; exact fun i _ ↦ inv_pos.mpr (hc i)
  have h1 := iteratedDeriv_cgf_finiteGammaConv_zero N hb hc (m := 1) le_rfl
  rw [iteratedDeriv_one, deriv_cgf_zero h0, probReal_univ, div_one] at h1
  simpa using h1

end FiniteGammaConv

/-! ### Section 3: Countable Independent Gamma Convolutions -/

section CountableGammaConv

/-- The countable independent Gamma convolution of `gammaScaleMeasure (b k) (c k)` (`k ∈ ℕ`),
defined via `MeasureTheory.infiniteConv`. -/
def countableGammaConv (b c : ℕ → ℝ) : Measure ℝ :=
  infiniteConv (fun k ↦ gammaScaleMeasure (b k) (c k))

/-- Definitional unfolding of `countableGammaConv` in terms of `MeasureTheory.infiniteConv`. -/
theorem countableGammaConv_def (b c : ℕ → ℝ) :
    countableGammaConv b c = infiniteConv (fun k ↦ gammaScaleMeasure (b k) (c k)) := by
  unfold countableGammaConv; rfl

private lemma lintegral_tsum_ofReal_infinitePi_gamma {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k)) :
    ∫⁻ ω, ∑' k, ENNReal.ofReal (ω k) ∂Measure.infinitePi (fun k ↦ gammaScaleMeasure (b k) (c k)) =
      ENNReal.ofReal (∑' k, b k * c k) := by
  let η : ℕ → Measure ℝ := fun k ↦ gammaScaleMeasure (b k) (c k)
  have _ : ∀ k, IsProbabilityMeasure (η k) :=
    fun k ↦ isProbabilityMeasure_gammaScaleMeasure (hb k) (hc k)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi η
  have htsum : ∫⁻ ω, ∑' k, ENNReal.ofReal (ω k) ∂P = ∑' k, ∫⁻ ω, ENNReal.ofReal (ω k) ∂P :=
    lintegral_tsum (f := fun k (ω : ℕ → ℝ) ↦ ENNReal.ofReal (ω k))
      fun k ↦ (ENNReal.measurable_ofReal.comp (measurable_pi_apply k)).aemeasurable
  rw [htsum]
  have hterm (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (ω k) ∂P = ENNReal.ofReal (b k * c k) := by
    have h1 := lintegral_map (μ := P) (g := fun ω : ℕ → ℝ ↦ ω k) ENNReal.measurable_ofReal
      (measurable_pi_apply k)
    rw [Measure.infinitePi_map_eval η k] at h1
    rw [← h1]
    exact lintegral_toNNReal_gammaScaleMeasure (hb k) (hc k)
  simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (mul_pos (hb k) (hc k)).le) hsum]

/-- **Existence of countable independent Gamma convolutions**: whenever `0 < b k`, `0 < c k`, and
`∑' k, b k * c k < ∞`, the infinite product sequence of independent Gamma coordinates sums
almost surely to a finite limit, so `InfiniteConvExists` holds. -/
theorem infiniteConvExists_gammaScaleMeasure {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k)) :
    InfiniteConvExists (fun k ↦ gammaScaleMeasure (b k) (c k)) := by
  let η : ℕ → Measure ℝ := fun k ↦ gammaScaleMeasure (b k) (c k)
  have _ : ∀ k, IsProbabilityMeasure (η k) :=
    fun k ↦ isProbabilityMeasure_gammaScaleMeasure (hb k) (hc k)
  rw [infiniteConvExists_iff_ae_exists_tendsto_infinitePi η]
  have hae_pos : ∀ᵐ ω ∂Measure.infinitePi η, ∀ k, 0 < ω k :=
    ae_pos_infinitePi_eval fun k ↦ by
      change ∀ᵐ x ∂gammaScaleMeasure (b k) (c k), 0 < x
      rw [gammaScaleMeasure_def]; exact TauCeti.Probability.ae_pos_gammaMeasure (b k) (c k)⁻¹
  have hlint : ∫⁻ ω, ∑' k, ENNReal.ofReal (ω k) ∂Measure.infinitePi η ≠ ⊤ := by
    rw [lintegral_tsum_ofReal_infinitePi_gamma hb hc hsum]; exact ENNReal.ofReal_ne_top
  have hae_fin : ∀ᵐ ω ∂Measure.infinitePi η, (∑' k, ENNReal.ofReal (ω k)) < ⊤ :=
    ae_lt_top (Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp (measurable_pi_apply k)) hlint
  filter_upwards [hae_pos, hae_fin] with ω hω_pos hω_fin
  have hsumm : Summable ω :=
    (ENNReal.summable_toReal hω_fin.ne).congr fun k ↦ ENNReal.toReal_ofReal (hω_pos k).le
  exact ⟨∑' k, ω k, hsumm.hasSum.tendsto_sum_nat⟩

/-- Under `hb`, `hc`, and `hsum`, `countableGammaConv b c` is the weak limit of the finite
Gamma convolutions. -/
theorem hasInfiniteConv_countableGammaConv {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k)) :
    HasInfiniteConv (fun k ↦ gammaScaleMeasure (b k) (c k)) (countableGammaConv b c) := by
  rw [countableGammaConv_def]
  exact hasInfiniteConv_infiniteConv (infiniteConvExists_gammaScaleMeasure hb hc hsum)

/-- Under `hb`, `hc`, and `hsum`, `countableGammaConv b c` is a probability measure. -/
theorem isProbabilityMeasure_countableGammaConv {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k)) :
    IsProbabilityMeasure (countableGammaConv b c) := by
  rw [countableGammaConv_def]
  exact isProbabilityMeasure_infiniteConv (infiniteConvExists_gammaScaleMeasure hb hc hsum)

/-- Under `hb`, `hc`, and `hsum`, `countableGammaConv b c` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_countableGammaConv {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k)) :
    NullSingletonClass (countableGammaConv b c) := by
  obtain ⟨μ_tail, htail, hfac⟩ := (hasInfiniteConv_countableGammaConv hb hc hsum).exists_tail 1
  have _ : IsProbabilityMeasure μ_tail := htail.isProbabilityMeasure_limit
  rw [hfac, seqConv_one]; exact nullSingletonClass_conv_left

/-- Under `hb`, `hc`, and `hsum`, `countableGammaConv b c` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem countableGammaConv_Iic_zero {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k)) :
    countableGammaConv b c (Iic 0) = 0 := by
  obtain ⟨μ_tail, htail, hfac⟩ := (hasInfiniteConv_countableGammaConv hb hc hsum).exists_tail 1
  have _ : IsProbabilityMeasure μ_tail := htail.isProbabilityMeasure_limit
  have htail_Iio : μ_tail (Iio 0) = 0 := by
    let η' : ℕ → Measure ℝ := fun j ↦ gammaScaleMeasure (b (1 + j)) (c (1 + j))
    have _ : ∀ j, IsProbabilityMeasure (η' j) :=
      fun j ↦ isProbabilityMeasure_gammaScaleMeasure (hb (1 + j)) (hc (1 + j))
    have hlaw := hasLaw_limUnder_of_hasInfiniteConv (X := fun j (ω : ℕ → ℝ) ↦ ω j)
      (fun j ↦ (measurable_pi_apply j).aemeasurable)
      (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id))
      (fun j ↦ Measure.infinitePi_map_eval η' j) htail
    have hae_pos : ∀ᵐ ω ∂Measure.infinitePi η', ∀ j, 0 < ω j :=
      ae_pos_infinitePi_eval fun j ↦ by
        change ∀ᵐ x ∂gammaScaleMeasure (b (1 + j)) (c (1 + j)), 0 < x
        rw [gammaScaleMeasure_def]
        exact TauCeti.Probability.ae_pos_gammaMeasure (b (1 + j)) (c (1 + j))⁻¹
    have hae_conv := ae_exists_tendsto_of_hasInfiniteConv (X := fun j (ω : ℕ → ℝ) ↦ ω j)
      (fun j ↦ (measurable_pi_apply j).aemeasurable)
      (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id))
      (fun j ↦ Measure.infinitePi_map_eval η' j) htail
    have hae_nn : ∀ᵐ ω ∂Measure.infinitePi η',
        0 ≤ limUnder atTop (fun n ↦ ∑ j ∈ Finset.range n, ω j) := by
      filter_upwards [hae_pos, hae_conv] with ω hω ⟨s, hs⟩
      rw [hs.limUnder_eq]
      exact ge_of_tendsto hs (Eventually.of_forall fun n ↦
        Finset.sum_nonneg fun j _ ↦ (hω j).le)
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio]
    exact measure_mono_null (fun ω hω ↦ not_le.mpr hω) (ae_iff.mp hae_nn)
  rw [hfac, seqConv_one]
  exact conv_Iic_zero_eq_zero_of_left (gammaScaleMeasure_Iic_zero (b 0) (c 0)) htail_Iio

/-- Positive scaling of `countableGammaConv b c` multiplies all component scale parameters by `a`.
-/
@[simp]
theorem countableGammaConv_map_const_mul {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k))
    {a : ℝ} (ha : 0 < a) :
    (countableGammaConv b c).map (a * ·) = countableGammaConv b (fun k ↦ a * c k) := by
  let T : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a
  have hT : (⇑T) = fun x : ℝ ↦ a * x := funext fun x ↦ by simp [T, mul_comm]
  have hmap := (hasInfiniteConv_countableGammaConv hb hc hsum).map_continuousLinearMap T
  rw [hT] at hmap
  have hfac : (fun k ↦ (gammaScaleMeasure (b k) (c k)).map (a * ·)) =
      fun k ↦ gammaScaleMeasure (b k) (a * c k) :=
    funext fun k ↦ gammaScaleMeasure_map_const_mul ha
  rw [hfac] at hmap; rw [countableGammaConv_def]; exact hmap.eq_infiniteConv

/-- The characteristic function of `countableGammaConv b c` is the limit of the finite
characteristic-function products. -/
theorem charFun_countableGammaConv {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k)) (t : ℝ) :
    Tendsto (fun N ↦ ∏ k ∈ Finset.range N,
        (1 - Complex.I * (t : ℂ) * (c k : ℂ)) ^ (-(b k : ℂ)))
      atTop (𝓝 (charFun (countableGammaConv b c) t)) := by
  simpa only [charFun_gammaScaleMeasure (hb _) (hc _) t] using
    (hasInfiniteConv_countableGammaConv hb hc hsum).tendsto_prod_charFun t

private lemma summable_neg_mul_log_one_add_of_nonneg {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Summable (fun k ↦ -b k * Real.log (1 + lam * c k)) := by
  refine (hsum.mul_left lam).of_norm_bounded fun k ↦ ?_
  have hpos : 0 < 1 + lam * c k := by linarith [mul_nonneg hlam (hc k).le]
  have hlog_nn : 0 ≤ Real.log (1 + lam * c k) :=
    Real.log_nonneg (by linarith [mul_nonneg hlam (hc k).le])
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (hb k), abs_of_nonneg hlog_nn]
  calc b k * Real.log (1 + lam * c k)
      ≤ b k * (lam * c k) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hpos]) (hb k).le
    _ = lam * (b k * c k) := by ring

/-- **Laplace transform of `countableGammaConv b c`** for every `lam ≥ 0`:
`∫ exp (-lam * x) = exp (∑' k, -b k * log (1 + lam * c k))`. -/
theorem laplace_countableGammaConv {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ x, Real.exp (-(lam * x)) ∂countableGammaConv b c =
      Real.exp (∑' k, -b k * Real.log (1 + lam * c k)) := by
  have hconv := hasInfiniteConv_countableGammaConv hb hc hsum
  have _ : IsProbabilityMeasure (countableGammaConv b c) :=
    isProbabilityMeasure_countableGammaConv hb hc hsum
  have h_fin : ∀ N, ∫ x, Real.exp (-(lam * x)) ∂finiteGammaConv N b c =
      Real.exp (∑ k ∈ Finset.range N, -b k * Real.log (1 + lam * c k)) := fun N ↦ by
    rw [laplace_finiteGammaConv N hb hc (fun i _ ↦ by linarith [inv_pos.mpr (hc i)]),
      Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_def_of_pos (by linarith [mul_nonneg hlam (hc i).le]), mul_comm]
  have hrhs : Tendsto (fun N ↦ ∫ x, Real.exp (-(lam * x)) ∂finiteGammaConv N b c) atTop
      (𝓝 (Real.exp (∑' k, -b k * Real.log (1 + lam * c k)))) := by
    simp_rw [h_fin]
    exact (Real.continuous_exp.tendsto _).comp
      (summable_neg_mul_log_one_add_of_nonneg hb hc hsum hlam).hasSum.tendsto_sum_nat
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ Real.exp (-(lam * max x 0)), by fun_prop⟩ 1 fun x y ↦ by
      change |Real.exp (-(lam * max x 0)) - Real.exp (-(lam * max y 0))| ≤ 1
      have hx1 : Real.exp (-(lam * max x 0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam (le_max_right x 0)))
      have hy1 : Real.exp (-(lam * max y 0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam (le_max_right y 0)))
      exact abs_le.mpr ⟨by linarith [Real.exp_pos (-(lam * max x 0))],
        by linarith [Real.exp_pos (-(lam * max y 0))]⟩
  have hweak := (hasInfiniteConv_iff_tendsto_integral.mp hconv).2.2 f
  have hcongr_pos : ∀ {μ : Measure ℝ}, μ (Iic 0) = 0 →
      ∫ x, f x ∂μ = ∫ x, Real.exp (-(lam * x)) ∂μ := fun hμ ↦ by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (measure_mono_null (fun x hx ↦ not_lt.mp hx) hμ)] with x hx
    change Real.exp (-(lam * max x 0)) = Real.exp (-(lam * x))
    rw [max_eq_left hx.le]
  have hweak' : Tendsto (fun N ↦ ∫ x, Real.exp (-(lam * x)) ∂finiteGammaConv N b c) atTop
      (𝓝 (∫ x, Real.exp (-(lam * x)) ∂countableGammaConv b c)) := by
    rw [← hcongr_pos (countableGammaConv_Iic_zero hb hc hsum)]
    refine hweak.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact hcongr_pos (finiteGammaConv_Iic_zero hN b c)
  exact tendsto_nhds_unique hweak' hrhs

private lemma summable_neg_mul_log_one_sub {b c : ℕ → ℝ} {c_max : ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k))
    (hmax : ∀ k, c k ≤ c_max) {t : ℝ} (ht : t < c_max⁻¹) (hcmax : 0 < c_max) :
    Summable (fun k ↦ -b k * Real.log (1 - c k * t)) := by
  by_cases ht0 : t ≤ 0
  · exact (summable_neg_mul_log_one_add_of_nonneg hb hc hsum (lam := -t) (neg_nonneg.mpr ht0)).congr
      fun k ↦ by ring_nf
  · push Not at ht0
    have hdelta : 0 < 1 - c_max * t := by
      have := mul_lt_mul_of_pos_left ht hcmax; rw [mul_inv_cancel₀ hcmax.ne'] at this; linarith
    refine (hsum.mul_left (t / (1 - c_max * t))).of_norm_bounded fun k ↦ ?_
    have hpos : 0 < 1 - c k * t := by linarith [mul_le_mul_of_nonneg_right (hmax k) ht0.le]
    have hlog_neg : Real.log (1 - c k * t) ≤ 0 :=
      Real.log_nonpos hpos.le (by linarith [mul_pos (hc k) ht0])
    have hbound : -Real.log (1 - c k * t) ≤ c k * t / (1 - c_max * t) := by
      have h1 : (1 - c k * t)⁻¹ = 1 + c k * t / (1 - c k * t) := by
        field_simp [hpos.ne']; ring
      have hpos_div : 0 < 1 + c k * t / (1 - c k * t) :=
        add_pos zero_lt_one (div_pos (mul_pos (hc k) ht0) hpos)
      calc -Real.log (1 - c k * t)
          = Real.log (1 + c k * t / (1 - c k * t)) := by rw [← Real.log_inv, h1]
        _ ≤ c k * t / (1 - c k * t) := by linarith [Real.log_le_sub_one_of_pos hpos_div]
        _ ≤ c k * t / (1 - c_max * t) :=
            div_le_div_of_nonneg_left (mul_pos (hc k) ht0).le hdelta
              (by linarith [mul_le_mul_of_nonneg_right (hmax k) ht0.le])
    rw [Real.norm_eq_abs, show -b k * Real.log (1 - c k * t) =
      b k * (-Real.log (1 - c k * t)) by ring, abs_of_nonneg (mul_nonneg (hb k).le
      (neg_nonneg.mpr hlog_neg))]
    calc b k * (-Real.log (1 - c k * t))
        ≤ b k * (c k * t / (1 - c_max * t)) := mul_le_mul_of_nonneg_left hbound (hb k).le
      _ = t / (1 - c_max * t) * (b k * c k) := by ring

/-- **Moment-generating function of `countableGammaConv b c`** under bounded scales `c k ≤ c_max`:
for every `t < c_max⁻¹`,
`mgf id (countableGammaConv b c) t = exp (∑' k, -b k * log (1 - c k * t))`. -/
theorem mgf_id_countableGammaConv {b c : ℕ → ℝ} {c_max : ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k))
    (hcmax : 0 < c_max) (hmax : ∀ k, c k ≤ c_max) {t : ℝ} (ht : t < c_max⁻¹) :
    mgf id (countableGammaConv b c) t =
      Real.exp (∑' k, -b k * Real.log (1 - c k * t)) := by
  by_cases ht0 : t ≤ 0
  · have hlap := laplace_countableGammaConv hb hc hsum (lam := -t) (neg_nonneg.mpr ht0)
    rw [mgf]; simp only [id_eq]
    convert hlap using 1
    · exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring_nf)
    · congr 1; exact tsum_congr fun _ ↦ by ring_nf
  · push Not at ht0
    let η : ℕ → Measure ℝ := fun k ↦ gammaScaleMeasure (b k) (c k)
    have _ : ∀ k, IsProbabilityMeasure (η k) :=
      fun k ↦ isProbabilityMeasure_gammaScaleMeasure (hb k) (hc k)
    have hconv := hasInfiniteConv_countableGammaConv hb hc hsum
    let P : Measure (ℕ → ℝ) := Measure.infinitePi η
    let S : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, ω k
    let L : (ℕ → ℝ) → ℝ := fun ω ↦ limUnder atTop (fun N ↦ S N ω)
    have hlaw : HasLaw L (countableGammaConv b c) P :=
      hasLaw_limUnder_of_hasInfiniteConv (X := fun k (ω : ℕ → ℝ) ↦ ω k)
        (fun k ↦ (measurable_pi_apply k).aemeasurable)
        (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id))
        (fun k ↦ Measure.infinitePi_map_eval η k) hconv
    have hae_pos : ∀ᵐ ω ∂P, ∀ k, 0 < ω k :=
      ae_pos_infinitePi_eval fun k ↦ by
        change ∀ᵐ x ∂gammaScaleMeasure (b k) (c k), 0 < x
        rw [gammaScaleMeasure_def]; exact TauCeti.Probability.ae_pos_gammaMeasure (b k) (c k)⁻¹
    have hae_conv : ∀ᵐ ω ∂P, Tendsto (fun N ↦ S N ω) atTop (𝓝 (L ω)) := by
      filter_upwards [ae_exists_tendsto_of_hasInfiniteConv (X := fun k (ω : ℕ → ℝ) ↦ ω k)
        (fun k ↦ (measurable_pi_apply k).aemeasurable)
        (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id))
        (fun k ↦ Measure.infinitePi_map_eval η k) hconv] with ω ⟨s, hs⟩
      simpa only [L, S, hs.limUnder_eq] using hs
    have hmeas_exp : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (t * x))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    have hmono : ∀ᵐ ω ∂P, Monotone (fun N ↦ ENNReal.ofReal (Real.exp (t * S N ω))) := by
      filter_upwards [hae_pos] with ω hω
      refine monotone_nat_of_le_succ fun N ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left (by simp only [S, Finset.sum_range_succ]; linarith [hω N])
        ht0.le
    have hlint_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * L ω)) ∂P =
        ⨆ N, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * S N ω)) ∂P := by
      have hsup := lintegral_iSup' (μ := P)
        (f := fun N ω ↦ ENNReal.ofReal (Real.exp (t * S N ω)))
        (fun N ↦ (hmeas_exp.comp
          (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)).aemeasurable) hmono
      rw [← hsup]
      refine lintegral_congr_ae ?_
      filter_upwards [hmono, hae_conv] with ω hωm hωt
      exact tendsto_nhds_unique
        (((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp (hωt.const_mul t))
        (tendsto_atTop_iSup hωm)
    have hpos_k (k : ℕ) : 0 < 1 - c k * t := by
      have := mul_lt_mul_of_pos_left (ht.trans_le ((inv_le_inv₀ hcmax (hc k)).mpr (hmax k))) (hc k)
      rw [mul_inv_cancel₀ (hc k).ne'] at this; linarith
    have hSN_lint (N : ℕ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * S N ω)) ∂P =
        ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range N, -b k * Real.log (1 - c k * t))) := by
      have hmap : P.map (S N) = finiteGammaConv N b c := by
        rw [finiteGammaConv_def]
        exact (seqConv_eq_map_sum_range (X := fun k (ω : ℕ → ℝ) ↦ ω k)
          (fun k ↦ (measurable_pi_apply k).aemeasurable)
          (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id))
          (fun k ↦ Measure.infinitePi_map_eval η k) N).symm
      have hpull := lintegral_map (μ := P) hmeas_exp
        (Finset.measurable_sum (Finset.range N) fun k _ ↦ measurable_pi_apply k)
      rw [hmap] at hpull; rw [← hpull]
      have ht_fin : ∀ i ∈ Finset.range N, t < (c i)⁻¹ := fun i _ ↦
        ht.trans_le ((inv_le_inv₀ hcmax (hc i)).mpr (hmax i))
      have hint_N : Integrable (fun x ↦ Real.exp (t * x)) (finiteGammaConv N b c) := by
        have hpos : 0 < mgf id (finiteGammaConv N b c) t := by
          rw [mgf_id_finiteGammaConv N hb hc ht_fin]
          exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hpos_k i) _
        by_contra hnot
        have hnot' : t ∉ integrableExpSet id (finiteGammaConv N b c) := hnot
        rw [mgf_undef hnot'] at hpos; exact lt_irrefl 0 hpos
      rw [← ofReal_integral_eq_lintegral_ofReal hint_N (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      congr 1; change mgf id (finiteGammaConv N b c) t = _
      rw [mgf_id_finiteGammaConv N hb hc ht_fin, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.rpow_def_of_pos (hpos_k i), mul_comm]
    have hsup_eq : (⨆ N, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * S N ω)) ∂P) =
        ENNReal.ofReal (Real.exp (∑' k, -b k * Real.log (1 - c k * t))) := by
      simp_rw [hSN_lint]
      have hmono_R : Monotone (fun N ↦ ENNReal.ofReal
          (Real.exp (∑ k ∈ Finset.range N, -b k * Real.log (1 - c k * t)))) := by
        refine monotone_nat_of_le_succ fun N ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        rw [Finset.sum_range_succ]
        have hterm_nn : 0 ≤ -b N * Real.log (1 - c N * t) :=
          mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hb N).le)
            (Real.log_nonpos (hpos_k N).le (by linarith [mul_pos (hc N) ht0]))
        linarith
      exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_R)
        (((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp
          (summable_neg_mul_log_one_sub hb hc hsum hmax ht hcmax).hasSum.tendsto_sum_nat)
    have hL_lint : ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂countableGammaConv b c =
        ENNReal.ofReal (Real.exp (∑' k, -b k * Real.log (1 - c k * t))) := by
      have hpull := lintegral_map' (μ := P) hmeas_exp.aemeasurable hlaw.aemeasurable
      rw [hlaw.map_eq] at hpull; rw [hpull, hlint_eq, hsup_eq]
    have hL_int : Integrable (fun x ↦ Real.exp (t * x)) (countableGammaConv b c) :=
      ⟨by fun_prop, by
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), hL_lint]
        exact ENNReal.ofReal_lt_top⟩
    rw [mgf]; simp only [id_eq]
    have hof := ofReal_integral_eq_lintegral_ofReal hL_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    rw [hL_lint] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (Real.exp_pos _).le).mp hof

/-- **Cumulant-generating function of `countableGammaConv b c`** under bounded scales `c k ≤ c_max`:
for every `t < c_max⁻¹`,
`cgf id (countableGammaConv b c) t = ∑' k, -b k * log (1 - c k * t)`. -/
theorem cgf_id_countableGammaConv {b c : ℕ → ℝ} {c_max : ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k))
    (hcmax : 0 < c_max) (hmax : ∀ k, c k ≤ c_max) {t : ℝ} (ht : t < c_max⁻¹) :
    cgf id (countableGammaConv b c) t = ∑' k, -b k * Real.log (1 - c k * t) := by
  rw [cgf, mgf_id_countableGammaConv hb hc hsum hcmax hmax ht, Real.log_exp]

private lemma summable_mul_pow_of_le {b c : ℕ → ℝ} {c_max : ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k))
    (hmax : ∀ k, c k ≤ c_max) {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun k ↦ b k * (c k) ^ m) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  refine (hsum.mul_right (c_max ^ r)).of_nonneg_of_le
    (fun k ↦ mul_nonneg (hb k).le (pow_nonneg (hc k).le _)) fun k ↦ ?_
  rw [pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc k).le (hmax k) r)
    (mul_pos (hb k) (hc k)).le

private lemma iteratedDeriv_tsum_neg_mul_log {b c : ℕ → ℝ} {c_max : ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k))
    (hcmax : 0 < c_max) (hmax : ∀ k, c k ≤ c_max) :
    ∀ (m : ℕ) {t : ℝ}, |t| < (2 * c_max)⁻¹ →
      iteratedDeriv (m + 1) (fun u : ℝ ↦ ∑' k, -b k * Real.log (1 - c k * u)) t =
        ∑' k, (m.factorial : ℝ) * b k * (c k) ^ (m + 1) * (1 - c k * t)⁻¹ ^ (m + 1) := by
  let U : Set ℝ := Ioo (-(2 * c_max)⁻¹) (2 * c_max)⁻¹
  have h0U : (0 : ℝ) ∈ U := ⟨neg_lt_zero.mpr (by positivity), by positivity⟩
  have hhalf (k : ℕ) {y : ℝ} (hy : y ∈ U) : (1 / 2 : ℝ) < 1 - c k * y := by
    have habs : |y| < (2 * c_max)⁻¹ := abs_lt.mpr hy
    have hle : c k * y < 1 / 2 :=
      calc c k * y ≤ c k * |y| := mul_le_mul_of_nonneg_left (le_abs_self y) (hc k).le
        _ < c k * (2 * c_max)⁻¹ := mul_lt_mul_of_pos_left habs (hc k)
        _ ≤ c_max * (2 * c_max)⁻¹ := mul_le_mul_of_nonneg_right (hmax k) (by positivity)
        _ = 1 / 2 := by field_simp [hcmax.ne']
    linarith
  have hbound_inv (k : ℕ) {y : ℝ} (hy : y ∈ U) : (1 - c k * y)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith [hhalf k hy]) two_pos]; linarith [hhalf k hy]
  intro m
  induction m with
  | zero =>
      intro t ht
      rw [iteratedDeriv_one]
      have hderiv : ∀ k y, y ∈ U → HasDerivAt (fun u : ℝ ↦ -b k * Real.log (1 - c k * u))
          (b k * c k * (1 - c k * y)⁻¹) y := fun k y hy ↦ by
        have hpos : 0 < 1 - c k * y := lt_trans (by norm_num) (hhalf k hy)
        refine (((hasDerivAt_one_sub_mul (c k) y).log hpos.ne').const_mul (-b k)).congr_deriv ?_
        rw [div_eq_mul_inv]; ring
      have hnorm : ∀ k y, y ∈ U → ‖b k * c k * (1 - c k * y)⁻¹‖ ≤ 2 * (b k * c k) := fun k y hy ↦ by
        have hpos : 0 < 1 - c k * y := lt_trans (by norm_num) (hhalf k hy)
        have hbc : 0 < b k * c k := mul_pos (hb k) (hc k)
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos hbc (inv_pos.mpr hpos))]
        linarith [mul_le_mul_of_nonneg_left (hbound_inv k hy) hbc.le]
      rw [(hasDerivAt_tsum_of_isPreconnected (hsum.mul_left 2) isOpen_Ioo isPreconnected_Ioo
        hderiv hnorm h0U (by simp) (abs_lt.mp ht)).deriv]
      exact tsum_congr fun k ↦ by simp [mul_assoc]
  | succ m ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv (m + 1) (fun u : ℝ ↦ ∑' k, -b k * Real.log (1 - c k * u)) =ᶠ[𝓝 t]
          fun u : ℝ ↦ ∑' k, (m.factorial : ℝ) * b k * (c k) ^ (m + 1) *
            (1 - c k * u)⁻¹ ^ (m + 1) := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp ht)] with u hu
        exact ih (abs_lt.mpr hu)
      rw [hev.deriv_eq]
      have hderiv : ∀ k y, y ∈ U →
          HasDerivAt (fun u : ℝ ↦ (m.factorial : ℝ) * b k * (c k) ^ (m + 1) *
              (1 - c k * u)⁻¹ ^ (m + 1))
            (((m + 1).factorial : ℝ) * b k * (c k) ^ (m + 2) * (1 - c k * y)⁻¹ ^ (m + 2)) y :=
        fun k y hy ↦ by
          have hpos : 0 < 1 - c k * y := lt_trans (by norm_num) (hhalf k hy)
          refine ((hasDerivAt_inv_pow_one_sub (c := c k) (n := m) hpos.ne').const_mul
            ((m.factorial : ℝ) * b k * (c k) ^ (m + 1))).congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
      have hsumm_u : Summable (fun k ↦ ((m + 1).factorial : ℝ) * 2 ^ (m + 2) *
          (b k * (c k) ^ (m + 2))) :=
        (summable_mul_pow_of_le hb hc hsum hmax (Nat.succ_le_succ (Nat.zero_le _))).mul_left _
      have hnorm : ∀ k y, y ∈ U →
          ‖((m + 1).factorial : ℝ) * b k * (c k) ^ (m + 2) * (1 - c k * y)⁻¹ ^ (m + 2)‖ ≤
            ((m + 1).factorial : ℝ) * 2 ^ (m + 2) * (b k * (c k) ^ (m + 2)) := fun k y hy ↦ by
        have hpos : 0 < 1 - c k * y := lt_trans (by norm_num) (hhalf k hy)
        have hcoeff : 0 < ((m + 1).factorial : ℝ) * b k * (c k) ^ (m + 2) :=
          mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (hb k)) (pow_pos (hc k) _)
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos hcoeff (pow_pos (inv_pos.mpr hpos) _))]
        calc ((m + 1).factorial : ℝ) * b k * (c k) ^ (m + 2) * (1 - c k * y)⁻¹ ^ (m + 2)
            ≤ ((m + 1).factorial : ℝ) * b k * (c k) ^ (m + 2) * 2 ^ (m + 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le)
                (hbound_inv k hy) _) hcoeff.le
          _ = ((m + 1).factorial : ℝ) * 2 ^ (m + 2) * (b k * (c k) ^ (m + 2)) := by ring
      have h0_summ : Summable (fun k ↦ (m.factorial : ℝ) * b k * (c k) ^ (m + 1) *
          (1 - c k * 0)⁻¹ ^ (m + 1)) :=
        ((summable_mul_pow_of_le hb hc hsum hmax
          (Nat.succ_le_succ (Nat.zero_le m))).mul_left (m.factorial : ℝ)).congr fun _ ↦ by
            simp [mul_assoc]
      exact (hasDerivAt_tsum_of_isPreconnected hsumm_u isOpen_Ioo isPreconnected_Ioo
        hderiv hnorm h0U h0_summ (abs_lt.mp ht)).deriv

/-- **Exact cumulants of `countableGammaConv b c`** under bounded scales `c k ≤ c_max`: for every
integer `m ≥ 1`, the `m`-th cumulant is `(m - 1)! * ∑' k, b k * c k ^ m`. -/
theorem iteratedDeriv_cgf_countableGammaConv_zero {b c : ℕ → ℝ} {c_max : ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k))
    (hcmax : 0 < c_max) (hmax : ∀ k, c k ≤ c_max) {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m (cgf id (countableGammaConv b c)) 0 =
      ((m - 1).factorial : ℝ) * ∑' k, b k * (c k) ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  have hev : cgf id (countableGammaConv b c) =ᶠ[𝓝 0]
      fun t : ℝ ↦ ∑' k, -b k * Real.log (1 - c k * t) := by
    filter_upwards [Iio_mem_nhds (inv_pos.mpr hcmax)] with t ht
    exact cgf_id_countableGammaConv hb hc hsum hcmax hmax ht
  have h0lt : |(0 : ℝ)| < (2 * c_max)⁻¹ := by
    rw [abs_zero]; exact inv_pos.mpr (mul_pos two_pos hcmax)
  rw [hev.iteratedDeriv_eq (r + 1),
    iteratedDeriv_tsum_neg_mul_log hb hc hsum hcmax hmax r h0lt,
    Nat.succ_sub_one, Nat.succ_eq_add_one, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  simp only [mul_zero, sub_zero, inv_one, one_pow, mul_one]; ring

/-- The mean of `countableGammaConv b c` under bounded scales is `∑' k, b k * c k`. -/
theorem integral_id_countableGammaConv {b c : ℕ → ℝ} {c_max : ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k))
    (hcmax : 0 < c_max) (hmax : ∀ k, c k ≤ c_max) :
    ∫ x, x ∂countableGammaConv b c = ∑' k, b k * c k := by
  have _ : IsProbabilityMeasure (countableGammaConv b c) :=
    isProbabilityMeasure_countableGammaConv hb hc hsum
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (countableGammaConv b c)) := by
    refine interior_maximal (fun t ht ↦ ?_) isOpen_Iio (inv_pos.mpr hcmax)
    have hpos : 0 < mgf id (countableGammaConv b c) t := by
      rw [mgf_id_countableGammaConv hb hc hsum hcmax hmax ht]; exact Real.exp_pos _
    by_contra hnot; rw [mgf_undef hnot] at hpos; exact lt_irrefl 0 hpos
  have h1 := iteratedDeriv_cgf_countableGammaConv_zero hb hc hsum hcmax hmax (m := 1) le_rfl
  rw [iteratedDeriv_one, deriv_cgf_zero h0, probReal_univ, div_one] at h1
  simpa using h1

end CountableGammaConv

/-! ### Section 4: Mellin--Tonelli Negative-Moment Identity -/

section MellinNegativeMoment

/-- **General Mellin--Tonelli negative-moment identity**: for any probability measure `μ` on `ℝ`
concentrated on `(0, ∞)` (`μ (Set.Iic 0) = 0`) and any `q > 0`,
`Γ(q) * ∫⁻ x, x^(-q) dμ = ∫⁻ lam in Ioi 0, lam^(q - 1) * ∫⁻ x, exp (-lam * x) dμ` in `ℝ≥0∞`.
Because the identity is stated in `ℝ≥0∞`, it holds unconditionally (including when both sides are
`∞`). -/
theorem gamma_mul_lintegral_rpow_neg_eq_lintegral_laplace {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Iic 0) = 0) {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (Real.Gamma q) * ∫⁻ x, ENNReal.ofReal (x ^ (-q)) ∂μ =
      ∫⁻ lam in Ioi (0 : ℝ),
        ENNReal.ofReal (lam ^ (q - 1)) * ∫⁻ x, ENNReal.ofReal (Real.exp (-(lam * x))) ∂μ := by
  have hmeas_ker : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.1 ^ (q - 1) * Real.exp (-(p.1 * p.2)))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have h1 : ∫⁻ lam in Ioi (0 : ℝ),
      ENNReal.ofReal (lam ^ (q - 1)) * ∫⁻ x, ENNReal.ofReal (Real.exp (-(lam * x))) ∂μ =
      ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (lam ^ (q - 1) * Real.exp (-(lam * x))) ∂μ :=
    setLIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ by
      rw [← lintegral_const_mul _ (f := fun x ↦ ENNReal.ofReal (Real.exp (-(lam * x))))
        (ENNReal.measurable_ofReal.comp (by fun_prop))]
      exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)).symm
  rw [h1, lintegral_lintegral_swap hmeas_ker.aemeasurable,
    ← lintegral_const_mul _ (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ (-q)))
      (ENNReal.measurable_ofReal.comp (by fun_prop))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_iff.mpr (measure_mono_null (fun x hx ↦ not_lt.mp hx) hμ)] with x hx
  have hval : ∫ lam in Ioi (0 : ℝ), lam ^ (q - 1) * Real.exp (-(x * lam)) =
      Real.Gamma q * x ^ (-q) := by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hq hx, one_div, Real.inv_rpow hx.le,
      ← Real.rpow_neg hx.le, mul_comm]
  have heq_f : (fun lam : ℝ ↦ ENNReal.ofReal (lam ^ (q - 1) * Real.exp (-(lam * x)))) =
      fun lam : ℝ ↦ ENNReal.ofReal (lam ^ (q - 1) * Real.exp (-(x * lam))) :=
    funext fun lam ↦ by rw [mul_comm lam x]
  rw [heq_f, ← ofReal_integral_eq_lintegral_ofReal
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hq hx)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam ↦
        mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.exp_pos _).le),
    hval, ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hq).le]

end MellinNegativeMoment

/-! ### Section 5: Size-Biasing of Gamma Convolutions -/

section SizeBias

/-- **Size-biasing a single shape--scale Gamma law**: reweighting `gammaScaleMeasure b c` by
`Real.toNNReal` yields `gammaScaleMeasure b c ∗ gammaScaleMeasure 1 c` (equivalently
`gammaScaleMeasure (b + 1) c`). -/
theorem gammaScaleMeasure_weighted_toNNReal {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (gammaScaleMeasure b c).weighted Real.toNNReal =
      gammaScaleMeasure b c ∗ gammaScaleMeasure 1 c := by
  have hconv : gammaScaleMeasure b c ∗ gammaScaleMeasure 1 c = gammaScaleMeasure (b + 1) c := by
    rw [gammaScaleMeasure_def, gammaScaleMeasure_def, gammaScaleMeasure_def,
      TauCeti.Probability.gammaMeasure_conv_gammaMeasure hb one_pos (inv_pos.mpr hc)]
  rw [hconv]
  have _ : IsProbabilityMeasure (gammaScaleMeasure (b + 1) c) :=
    isProbabilityMeasure_gammaScaleMeasure (by linarith) hc
  refine Measure.weighted_eq_of_withDensity_eq_smul
    (c := ENNReal.ofReal (b * c))
    (ENNReal.ofReal_pos.mpr (mul_pos hb hc)).ne' ENNReal.ofReal_ne_top ?_
  have hw : Measurable (fun x : ℝ ↦ (x.toNNReal : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal
  rw [gammaScaleMeasure_def, gammaScaleMeasure_def, gammaMeasure, gammaMeasure,
    ← withDensity_mul volume (TauCeti.Probability.measurable_gammaPDF b c⁻¹) hw,
    ← withDensity_smul (ENNReal.ofReal (b * c))
      (TauCeti.Probability.measurable_gammaPDF (b + 1) c⁻¹)]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · simp [gammaPDF_of_neg hx_neg]
  · simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gammaPDF_of_nonneg hx_pos.le]
    change ENNReal.ofReal ((c⁻¹) ^ b / Real.Gamma b * x ^ (b - 1) * Real.exp (-(c⁻¹ * x))) *
        ENNReal.ofReal x =
      ENNReal.ofReal (b * c) *
        ENNReal.ofReal ((c⁻¹) ^ (b + 1) / Real.Gamma (b + 1) * x ^ (b + 1 - 1) *
          Real.exp (-(c⁻¹ * x)))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_pos hb hc).le]
    congr 1
    have hpow : x ^ (b - 1) * x = x ^ (b + 1 - 1) := by
      rw [add_sub_cancel_right, ← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
    have hcinv : (c⁻¹) ^ (b + 1) = (c⁻¹) ^ b * c⁻¹ := Real.rpow_add_one (inv_pos.mpr hc).ne' b
    rw [Real.Gamma_add_one hb.ne', hcinv]
    have hGb := (Real.Gamma_pos_of_pos hb).ne'
    have hcp := (Real.rpow_pos_of_pos (inv_pos.mpr hc) b).ne'
    have hce := hc.ne'
    calc (c⁻¹) ^ b / Real.Gamma b * x ^ (b - 1) * Real.exp (-(c⁻¹ * x)) * x
        = (c⁻¹) ^ b / Real.Gamma b * (x ^ (b - 1) * x) * Real.exp (-(c⁻¹ * x)) := by ring
      _ = (c⁻¹) ^ b / Real.Gamma b * x ^ (b + 1 - 1) * Real.exp (-(c⁻¹ * x)) := by rw [hpow]
      _ = b * c * ((c⁻¹) ^ b * c⁻¹ / (b * Real.Gamma b) * x ^ (b + 1 - 1) *
            Real.exp (-(c⁻¹ * x))) := by field_simp

private lemma withDensity_toNNReal_conv {μ ν : Measure ℝ} [SFinite ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) :
    (μ ∗ ν).withDensity (fun x : ℝ ↦ (x.toNNReal : ℝ≥0∞)) =
      μ.withDensity (fun x : ℝ ↦ (x.toNNReal : ℝ≥0∞)) ∗ ν +
        μ ∗ ν.withDensity (fun y : ℝ ↦ (y.toNNReal : ℝ≥0∞)) := by
  have hw : Measurable (fun x : ℝ ↦ (x.toNNReal : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hf, lintegral_add_measure,
    Measure.lintegral_conv hf, Measure.lintegral_conv hf, Measure.lintegral_conv (hw.mul hf)]
  simp only [Pi.mul_apply]
  have hleft : ∫⁻ x, ∫⁻ y, f (x + y) ∂ν ∂μ.withDensity (fun x : ℝ ↦ (x.toNNReal : ℝ≥0∞)) =
      ∫⁻ x, ∫⁻ y, (x.toNNReal : ℝ≥0∞) * f (x + y) ∂ν ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop)]
    exact lintegral_congr fun x ↦ (lintegral_const_mul _ (f := fun y ↦ f (x + y))
      (hf.comp (measurable_const.add measurable_id))).symm
  have hright : ∫⁻ x, ∫⁻ y, f (x + y) ∂ν.withDensity (fun y : ℝ ↦ (y.toNNReal : ℝ≥0∞)) ∂μ =
      ∫⁻ x, ∫⁻ y, (y.toNNReal : ℝ≥0∞) * f (x + y) ∂ν ∂μ :=
    lintegral_congr fun x ↦ by
      simpa only [Pi.mul_apply] using lintegral_withDensity_eq_lintegral_mul ν hw
        (g := fun y ↦ f (x + y)) (hf.comp (measurable_const.add measurable_id))
  rw [hleft, hright, ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_iff.mpr (measure_mono_null (fun x hx ↦ not_le.mp hx) hμ)] with x hx
  rw [← lintegral_add_left (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_iff.mpr (measure_mono_null (fun y hy ↦ not_le.mp hy) hν)] with y hy
  rw [Real.toNNReal_add hx hy, ENNReal.coe_add, add_mul]

private lemma withDensity_toNNReal_gammaScaleMeasure {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (gammaScaleMeasure b c).withDensity (fun x : ℝ ↦ (x.toNNReal : ℝ≥0∞)) =
      ENNReal.ofReal (b * c) • (gammaScaleMeasure b c ∗ expMeasure c⁻¹) := by
  have hw := gammaScaleMeasure_weighted_toNNReal hb hc
  rw [Measure.weighted_def, lintegral_toNNReal_gammaScaleMeasure hb hc,
    gammaScaleMeasure_one_eq_expMeasure] at hw
  have h := congrArg (ENNReal.ofReal (b * c) • ·) hw
  simpa only [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (mul_pos hb hc)).ne'
    ENNReal.ofReal_ne_top, one_smul] using h

/-- The normalized exponential mixture with component weights proportional to `b i * c i` for
`i < N`, appearing as the additive size-biasing increment of `finiteGammaConv N b c`. -/
def finiteGammaExpMixture (N : ℕ) (b c : ℕ → ℝ) : Measure ℝ :=
  (ENNReal.ofReal (∑ i ∈ Finset.range N, b i * c i))⁻¹ •
    ∑ i ∈ Finset.range N, ENNReal.ofReal (b i * c i) • expMeasure (c i)⁻¹

/-- Definitional unfolding of `finiteGammaExpMixture`. -/
theorem finiteGammaExpMixture_def (N : ℕ) (b c : ℕ → ℝ) :
    finiteGammaExpMixture N b c =
      (ENNReal.ofReal (∑ i ∈ Finset.range N, b i * c i))⁻¹ •
        ∑ i ∈ Finset.range N, ENNReal.ofReal (b i * c i) • expMeasure (c i)⁻¹ := by
  unfold finiteGammaExpMixture; rfl

/-- For `0 < N` and positive parameters, `finiteGammaExpMixture N b c` is a probability measure. -/
theorem isProbabilityMeasure_finiteGammaExpMixture {N : ℕ} (hN : 0 < N) {b c : ℕ → ℝ}
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    IsProbabilityMeasure (finiteGammaExpMixture N b c) := by
  have hsum_pos : 0 < ∑ i ∈ Finset.range N, b i * c i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hb i) (hc i)) (Finset.nonempty_range_iff.mpr hN.ne')
  constructor
  rw [finiteGammaExpMixture_def, _root_.smul_apply, smul_eq_mul, _root_.sum_apply]
  have hterm (i : ℕ) : (ENNReal.ofReal (b i * c i) • expMeasure (c i)⁻¹) univ =
      ENNReal.ofReal (b i * c i) := by
    have _ : IsProbabilityMeasure (expMeasure (c i)⁻¹) :=
      isProbabilityMeasure_expMeasure (inv_pos.mpr (hc i))
    simp
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (mul_pos (hb i) (hc i)).le)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hsum_pos).ne' ENNReal.ofReal_ne_top

private lemma isFiniteMeasure_finset_sum_exp (N : ℕ) {b c : ℕ → ℝ} (hc : ∀ i, 0 < c i) :
    IsFiniteMeasure (∑ i ∈ Finset.range N, ENNReal.ofReal (b i * c i) • expMeasure (c i)⁻¹) := by
  constructor
  rw [_root_.sum_apply]
  refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
  have _ : IsProbabilityMeasure (expMeasure (c i)⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr (hc i))
  simp

private lemma withDensity_toNNReal_finiteGammaConv (N : ℕ) {b c : ℕ → ℝ}
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    (finiteGammaConv N b c).withDensity (fun x : ℝ ↦ (x.toNNReal : ℝ≥0∞)) =
      finiteGammaConv N b c ∗
        (∑ i ∈ Finset.range N, ENNReal.ofReal (b i * c i) • expMeasure (c i)⁻¹) := by
  induction N with
  | zero =>
      rw [finiteGammaConv_zero, Finset.range_zero, Finset.sum_empty, Measure.conv_zero]
      have hw : Measurable (fun x : ℝ ↦ (x.toNNReal : ℝ≥0∞)) :=
        measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal
      refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
      rw [lintegral_withDensity_eq_lintegral_mul _ hw hf]; simp
  | succ N ih =>
      have _ : ∀ k, IsProbabilityMeasure (expMeasure (c k)⁻¹) :=
        fun k ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr (hc k))
      have _ := isFiniteMeasure_finset_sum_exp (b := b) N hc
      have hIio_N : finiteGammaConv N b c (Iio 0) = 0 := by
        rw [finiteGammaConv_def]
        exact seqConv_Iio_zero_eq_zero (fun k ↦
          measure_mono_null Iio_subset_Iic_self (gammaScaleMeasure_Iic_zero (b k) (c k))) N
      have hIio_g : gammaScaleMeasure (b N) (c N) (Iio 0) = 0 :=
        measure_mono_null Iio_subset_Iic_self (gammaScaleMeasure_Iic_zero (b N) (c N))
      rw [finiteGammaConv_succ, withDensity_toNNReal_conv hIio_N hIio_g, ih,
        withDensity_toNNReal_gammaScaleMeasure (hb N) (hc N), Finset.sum_range_succ,
        Measure.conv_add, Measure.conv_smul_right, Measure.conv_smul_right]
      congr 1
      · rw [Measure.conv_assoc, Measure.conv_comm (∑ i ∈ Finset.range N, _), ← Measure.conv_assoc]
      · rw [Measure.conv_assoc]

/-- **Size-biasing of a finite independent Gamma convolution**: for `0 < N`, reweighting
`finiteGammaConv N b c` by `Real.toNNReal` convolves it with the normalized exponential mixture
`finiteGammaExpMixture N b c`. -/
theorem finiteGammaConv_weighted_toNNReal {N : ℕ} (hN : 0 < N) {b c : ℕ → ℝ}
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    (finiteGammaConv N b c).weighted Real.toNNReal =
      finiteGammaConv N b c ∗ finiteGammaExpMixture N b c := by
  have _ : IsProbabilityMeasure (finiteGammaConv N b c) :=
    isProbabilityMeasure_finiteGammaConv N hb hc
  have _ : IsProbabilityMeasure (finiteGammaExpMixture N b c) :=
    isProbabilityMeasure_finiteGammaExpMixture hN hb hc
  have _ := isFiniteMeasure_finset_sum_exp (b := b) N hc
  have hsum_pos : 0 < ∑ i ∈ Finset.range N, b i * c i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hb i) (hc i)) (Finset.nonempty_range_iff.mpr hN.ne')
  refine Measure.weighted_eq_of_withDensity_eq_smul
    (c := ENNReal.ofReal (∑ i ∈ Finset.range N, b i * c i))
    (ENNReal.ofReal_pos.mpr hsum_pos).ne' ENNReal.ofReal_ne_top ?_
  rw [withDensity_toNNReal_finiteGammaConv N hb hc, finiteGammaExpMixture_def,
    Measure.conv_smul_right, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hsum_pos).ne' ENNReal.ofReal_ne_top, one_smul]

/-- The normalized countable exponential mixture with component weights proportional to `b k * c k`,
appearing as the additive size-biasing increment of `countableGammaConv b c`. -/
def countableGammaExpMixture (b c : ℕ → ℝ) : Measure ℝ :=
  (ENNReal.ofReal (∑' k, b k * c k))⁻¹ •
    Measure.sum (fun k ↦ ENNReal.ofReal (b k * c k) • expMeasure (c k)⁻¹)

/-- Definitional unfolding of `countableGammaExpMixture`. -/
theorem countableGammaExpMixture_def (b c : ℕ → ℝ) :
    countableGammaExpMixture b c =
      (ENNReal.ofReal (∑' k, b k * c k))⁻¹ •
        Measure.sum (fun k ↦ ENNReal.ofReal (b k * c k) • expMeasure (c k)⁻¹) := by
  unfold countableGammaExpMixture; rfl

/-- Under `hb`, `hc`, and `hsum`, `countableGammaExpMixture b c` is a probability measure. -/
theorem isProbabilityMeasure_countableGammaExpMixture {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k)) :
    IsProbabilityMeasure (countableGammaExpMixture b c) := by
  have hsum_pos : 0 < ∑' k, b k * c k :=
    hsum.tsum_pos (fun k ↦ (mul_pos (hb k) (hc k)).le) 0 (mul_pos (hb 0) (hc 0))
  constructor
  rw [countableGammaExpMixture_def, _root_.smul_apply, smul_eq_mul,
    Measure.sum_apply _ MeasurableSet.univ]
  have hterm (k : ℕ) : (ENNReal.ofReal (b k * c k) • expMeasure (c k)⁻¹) univ =
      ENNReal.ofReal (b k * c k) := by
    have _ : IsProbabilityMeasure (expMeasure (c k)⁻¹) :=
      isProbabilityMeasure_expMeasure (inv_pos.mpr (hc k))
    simp
  simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (mul_pos (hb k) (hc k)).le) hsum]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hsum_pos).ne' ENNReal.ofReal_ne_top

/-- **Size-biasing of a countable independent Gamma convolution**: reweighting
`countableGammaConv b c` by `Real.toNNReal` convolves it with the normalized countable
exponential mixture `countableGammaExpMixture b c`. -/
theorem countableGammaConv_weighted_toNNReal {b c : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) (hsum : Summable (fun k ↦ b k * c k)) :
    (countableGammaConv b c).weighted Real.toNNReal =
      countableGammaConv b c ∗ countableGammaExpMixture b c := by
  have _ : IsProbabilityMeasure (countableGammaConv b c) :=
    isProbabilityMeasure_countableGammaConv hb hc hsum
  have _ : IsProbabilityMeasure (countableGammaExpMixture b c) :=
    isProbabilityMeasure_countableGammaExpMixture hb hc hsum
  have _ : ∀ k, IsProbabilityMeasure (expMeasure (c k)⁻¹) :=
    fun k ↦ isProbabilityMeasure_expMeasure (inv_pos.mpr (hc k))
  have _ : ∀ k, IsFiniteMeasure (ENNReal.ofReal (b k * c k) • expMeasure (c k)⁻¹) :=
    fun _ ↦ ⟨by simp⟩
  set M := Measure.sum (fun k ↦ ENNReal.ofReal (b k * c k) • expMeasure (c k)⁻¹)
  have _ : IsFiniteMeasure M := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (mul_pos (hb k) (hc k)).le) hsum]
    exact ENNReal.ofReal_lt_top⟩
  have hsum_pos : 0 < ∑' k, b k * c k :=
    hsum.tsum_pos (fun k ↦ (mul_pos (hb k) (hc k)).le) 0 (mul_pos (hb 0) (hc 0))
  refine Measure.weighted_eq_of_withDensity_eq_smul
    (c := ENNReal.ofReal (∑' k, b k * c k))
    (ENNReal.ofReal_pos.mpr hsum_pos).ne' ENNReal.ofReal_ne_top ?_
  rw [countableGammaExpMixture_def, Measure.conv_smul_right, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hsum_pos).ne' ENNReal.ofReal_ne_top, one_smul]
  have hw : Measurable (fun x : ℝ ↦ (x.toNNReal : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal
  have hconv := hasInfiniteConv_countableGammaConv hb hc hsum
  set μ := countableGammaConv b c
  set w : ℝ → ℝ≥0∞ := fun x ↦ (x.toNNReal : ℝ≥0∞)
  have hle_partial (N : ℕ) :
      μ ∗ (∑ i ∈ Finset.range N, ENNReal.ofReal (b i * c i) • expMeasure (c i)⁻¹) ≤
        μ.withDensity w := by
    obtain ⟨μ_tail, htail, hfac⟩ := hconv.exists_tail N
    have _ : IsProbabilityMeasure μ_tail := htail.isProbabilityMeasure_limit
    have _ := isFiniteMeasure_finset_sum_exp (b := b) N hc
    have hIio_N : finiteGammaConv N b c (Iio 0) = 0 := by
      rw [finiteGammaConv_def]
      exact seqConv_Iio_zero_eq_zero (fun k ↦
        measure_mono_null Iio_subset_Iic_self (gammaScaleMeasure_Iic_zero (b k) (c k))) N
    have hIio_tail : μ_tail (Iio 0) = 0 := by
      have htail_conv := hasInfiniteConv_countableGammaConv
        (fun j ↦ hb (N + j)) (fun j ↦ hc (N + j)) (hsum.comp_injective (add_right_injective N))
      rw [htail.unique htail_conv]
      exact measure_mono_null Iio_subset_Iic_self (countableGammaConv_Iic_zero
        (fun j ↦ hb (N + j)) (fun j ↦ hc (N + j)) (hsum.comp_injective (add_right_injective N)))
    have hfac' : μ = finiteGammaConv N b c ∗ μ_tail := by rw [finiteGammaConv_def]; exact hfac
    have heq_part : μ ∗ (∑ i ∈ Finset.range N, ENNReal.ofReal (b i * c i) • expMeasure (c i)⁻¹) =
        (finiteGammaConv N b c).withDensity w ∗ μ_tail := by
      rw [hfac', Measure.conv_assoc, Measure.conv_comm μ_tail, ← Measure.conv_assoc,
        withDensity_toNNReal_finiteGammaConv N hb hc]
    have hdecomp : μ.withDensity w = (finiteGammaConv N b c).withDensity w ∗ μ_tail +
        finiteGammaConv N b c ∗ μ_tail.withDensity w := by
      rw [hfac', withDensity_toNNReal_conv hIio_N hIio_tail]
    rw [heq_part, hdecomp]
    exact Measure.le_add_right le_rfl
  have hle : μ ∗ M ≤ μ.withDensity w := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    have hM_eq : (μ ∗ M) s = ∑' k, (μ ∗ (ENNReal.ofReal (b k * c k) • expMeasure (c k)⁻¹)) s := by
      rw [Measure.conv, Measure.map_apply measurable_add hs,
        Measure.prod_apply (measurable_add hs)]
      have hslice (x : ℝ) : M (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) =
          ∑' k, (ENNReal.ofReal (b k * c k) • expMeasure (c k)⁻¹)
            (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) :=
        Measure.sum_apply _ (measurable_prodMk_left (measurable_add hs))
      simp_rw [hslice]
      rw [lintegral_tsum fun k ↦
        (measurable_measure_prodMk_left (measurable_add hs)).aemeasurable]
      exact tsum_congr fun k ↦ by
        rw [Measure.conv, Measure.map_apply measurable_add hs,
          Measure.prod_apply (measurable_add hs)]
    rw [hM_eq, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    have hfin_eq : ∑ i ∈ Finset.range N,
        (μ ∗ (ENNReal.ofReal (b i * c i) • expMeasure (c i)⁻¹)) s =
        (μ ∗ (∑ i ∈ Finset.range N, ENNReal.ofReal (b i * c i) • expMeasure (c i)⁻¹)) s := by
      induction N with
      | zero => simp
      | succ N ih =>
          have _ := isFiniteMeasure_finset_sum_exp (b := b) N hc
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Measure.conv_add, _root_.add_apply, ih]
    rw [hfin_eq]
    exact Measure.le_iff.mp (hle_partial N) s hs
  have hmass_lhs : (μ.withDensity w) univ = ENNReal.ofReal (∑' k, b k * c k) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    let η : ℕ → Measure ℝ := fun k ↦ gammaScaleMeasure (b k) (c k)
    have _ : ∀ k, IsProbabilityMeasure (η k) :=
      fun k ↦ isProbabilityMeasure_gammaScaleMeasure (hb k) (hc k)
    let P : Measure (ℕ → ℝ) := Measure.infinitePi η
    let L : (ℕ → ℝ) → ℝ := fun ω ↦ limUnder atTop (fun N ↦ ∑ k ∈ Finset.range N, ω k)
    have hlaw : HasLaw L μ P :=
      hasLaw_limUnder_of_hasInfiniteConv (X := fun k (ω : ℕ → ℝ) ↦ ω k)
        (fun k ↦ (measurable_pi_apply k).aemeasurable)
        (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id))
        (fun k ↦ Measure.infinitePi_map_eval η k) hconv
    have hae_pos : ∀ᵐ ω ∂P, ∀ k, 0 < ω k :=
      ae_pos_infinitePi_eval fun k ↦ by
        change ∀ᵐ x ∂gammaScaleMeasure (b k) (c k), 0 < x
        rw [gammaScaleMeasure_def]; exact TauCeti.Probability.ae_pos_gammaMeasure (b k) (c k)⁻¹
    have hae_conv := ae_exists_tendsto_of_hasInfiniteConv (X := fun k (ω : ℕ → ℝ) ↦ ω k)
      (fun k ↦ (measurable_pi_apply k).aemeasurable)
      (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id))
      (fun k ↦ Measure.infinitePi_map_eval η k) hconv
    have hpull := lintegral_map' (μ := P) hw.aemeasurable hlaw.aemeasurable
    rw [hlaw.map_eq] at hpull; rw [hpull]
    have hae_L : ∀ᵐ ω ∂P, w (L ω) = ∑' k, ENNReal.ofReal (ω k) := by
      filter_upwards [hae_pos, hae_conv] with ω hω ⟨s, hs⟩
      have hsumm : Summable ω :=
        summable_of_sum_range_le (fun k ↦ (hω k).le) (c := s) fun N ↦
          (monotone_nat_of_le_succ fun n ↦ by rw [Finset.sum_range_succ]; linarith [hω n]
            ).ge_of_tendsto hs N
      have hs_eq : s = ∑' k, ω k := tendsto_nhds_unique hs hsumm.hasSum.tendsto_sum_nat
      rw [show L ω = ∑' k, ω k from hs.limUnder_eq.trans hs_eq]
      change ((∑' k, ω k).toNNReal : ℝ≥0∞) = ∑' k, ENNReal.ofReal (ω k)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hω k).le) hsumm]; rfl
    rw [lintegral_congr_ae hae_L]
    exact lintegral_tsum_ofReal_infinitePi_gamma hb hc hsum
  have hmass_rhs : (μ ∗ M) univ = ENNReal.ofReal (∑' k, b k * c k) := by
    rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (mul_pos (hb k) (hc k)).le) hsum]
  symm
  refine Measure.ext fun s hs ↦ le_antisymm (Measure.le_iff.mp hle s hs) ?_
  by_contra hlt; push Not at hlt
  have hsc_ne_top : (μ ∗ M) sᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmass_rhs ▸ measure_mono (subset_univ sᶜ))
  have hstrict : (μ ∗ M) s + (μ ∗ M) sᶜ < (μ.withDensity w) s + (μ.withDensity w) sᶜ :=
    ENNReal.add_lt_add_of_lt_of_le hsc_ne_top hlt (Measure.le_iff.mp hle sᶜ hs.compl)
  rw [measure_add_measure_compl hs, measure_add_measure_compl hs, hmass_rhs, hmass_lhs] at hstrict
  exact lt_irrefl _ hstrict

end SizeBias

/-! ### Section 6: Nontrivial Positive and Sharpness Negative Witnesses -/

section Witnesses

/-- **Positive witness**: unit-shape Gamma laws with geometric scales `c k = (2 : ℝ)⁻¹ ^ k`
satisfy `InfiniteConvExists`. -/
theorem infiniteConvExists_gammaScaleMeasure_geometric :
    InfiniteConvExists (fun k : ℕ ↦ gammaScaleMeasure 1 ((2 : ℝ)⁻¹ ^ k)) := by
  refine infiniteConvExists_gammaScaleMeasure (fun _ ↦ one_pos) (fun _ ↦ by positivity) ?_
  simpa only [one_mul, one_div] using summable_geometric_two

/-- **Negative sharpness witness**: unit-shape Gamma laws with constant unit scales `c k = 1`
do not satisfy `InfiniteConvExists` (the partial sums diverge almost surely to `+∞`). -/
theorem not_infiniteConvExists_gammaScaleMeasure_const :
    ¬ InfiniteConvExists (fun _ : ℕ ↦ gammaScaleMeasure 1 1) := by
  intro hex
  obtain ⟨μ, hμ⟩ := infiniteConvExists_iff.mp hex
  have hchar_ne (t : ℝ) (ht : t ≠ 0) : charFun μ t = 0 := by
    have hcf_t := hμ.tendsto_prod_charFun t
    simp_rw [charFun_gammaScaleMeasure one_pos one_pos t] at hcf_t
    have hbase_t : ‖(1 - Complex.I * (t : ℂ) * (1 : ℂ)) ^ (-(1 : ℂ))‖ =
        (Real.sqrt (1 + t ^ 2))⁻¹ := by
      rw [Complex.cpow_neg_one, norm_inv, mul_one, Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    have hlt : (Real.sqrt (1 + t ^ 2))⁻¹ < 1 := by
      refine inv_lt_one_of_one_lt₀ ?_
      rw [Real.lt_sqrt zero_le_one]; nlinarith [sq_pos_of_ne_zero ht]
    have hlim_t : Tendsto (fun n ↦ ((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
    have h0 : ‖charFun μ t‖ = 0 := by
      refine tendsto_nhds_unique hcf_t.norm ?_
      refine hlim_t.congr fun n ↦ ?_
      rw [norm_prod, Finset.prod_const, Finset.card_range, Complex.ofReal_one, hbase_t]
    exact norm_eq_zero.mp h0
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure_limit
  have hcont : Tendsto (fun n : ℕ ↦ charFun μ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 (charFun μ 0)) :=
    ((continuous_charFun (μ := μ)).tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hzero : Tendsto (fun n : ℕ ↦ charFun μ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ (hchar_ne _ (by positivity)).symm
  have h10 := tendsto_nhds_unique hcont hzero
  simp [charFun_zero, probReal_univ] at h10

end Witnesses

end ProbabilityTheory
