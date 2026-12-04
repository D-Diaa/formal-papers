module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness

/-!
# The Elzaki Integral Transform, Volterra Operators, and Uniqueness

This module develops the forward Elzaki integral transform on Banach spaces over $\mathbb{R}$, its
exponential-order domain classes, its duality bridge to the classical Laplace transform, closed-form
transform evaluations on polynomial and exponential kernels, integration-by-parts formulas for
first and higher-order time derivatives, causal Volterra and iterated Volterra integral operators
via Fubini--Tonelli exchange on the positive quadrant, Lerch-type uniqueness on $(0, \infty)$, and
sharpness witnesses under standard Lean axioms.

## Main declarations

- `ElzakiTransform.IsExponentialOrder`, `ElzakiTransform.IsTwoSidedElzakiClass`: one-sided
  exponential-order class on $[0, \infty)$ and two-sided scalar Elzaki class on $\mathbb{R}$.
- `ElzakiTransform.elzakiTransform`, `ElzakiTransform.elzakiTransform_eq_laplace`,
  `ElzakiTransform.integrableOn_elzakiIntegrand_of_exp_bound`: forward Elzaki transform, Laplace
  duality at $s = 1/v$, and absolute integrability for $0 < v < k$.
- `ElzakiTransform.elzakiTransform_const`, `ElzakiTransform.elzakiTransform_one`,
  `ElzakiTransform.elzakiTransform_pow`, `ElzakiTransform.elzakiTransform_exp`: closed-form table.
- `ElzakiTransform.elzakiTransform_deriv`, `ElzakiTransform.elzakiTransform_deriv_of_exp_bound`,
  `ElzakiTransform.elzakiTransform_iteratedDeriv`: first and $n$-th time-derivative formulas.
- `ElzakiTransform.volterraIntegral`, `ElzakiTransform.iteratedVolterra`,
  `ElzakiTransform.elzakiTransform_volterraIntegral`,
  `ElzakiTransform.elzakiTransform_iteratedVolterra`: Volterra and iterated Volterra operators.
- `ElzakiTransform.eqOn_of_elzakiTransform_eq`,
  `ElzakiTransform.eqOn_volterraIntegral_of_elzakiTransform_eq`: Lerch uniqueness and inverse
  characterization of the Volterra integral on $(0, \infty)$.
- `ElzakiTransform.isTwoSidedElzakiClass_exp`, `ElzakiTransform.not_isExponentialOrder_exp_sq`,
  `ElzakiTransform.not_integrableOn_elzakiIntegrand_exp_at_threshold`: membership and sharpness.
-/

@[expose] public section

namespace ElzakiTransform

open Filter MeasureTheory Set Topology

section ExponentialOrder

/-- Exponential-order growth on $[0, \infty)$: $\exists M, k > 0$, $\|f(t)\| \le M\mathrm{e}^{t/k}$
for all $t \ge 0$. -/
def IsExponentialOrder {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) : Prop :=
  ∃ M > 0, ∃ k > 0, ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (t / k)

/-- Propositional equality unfolding `IsExponentialOrder`. -/
lemma isExponentialOrder_def {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) :
    IsExponentialOrder f = ∃ M > 0, ∃ k > 0, ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (t / k) := rfl

/-- Equivalence characterization of `IsExponentialOrder`. -/
@[simp, grind =]
lemma isExponentialOrder_iff {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E} :
    IsExponentialOrder f ↔ ∃ M > 0, ∃ k > 0, ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (t / k) := Iff.rfl

/-- Constant functions belong to `IsExponentialOrder`. -/
theorem isExponentialOrder_const {E : Type*} [SeminormedAddCommGroup E] (c : E) :
    IsExponentialOrder (fun _ : ℝ ↦ c) := by
  refine ⟨‖c‖ + 1, by positivity, 1, one_pos, fun t ht ↦ ?_⟩
  have hexp : 1 ≤ Real.exp (t / 1) := Real.one_le_exp (by positivity)
  nlinarith [norm_nonneg c]

/-- The zero function belongs to `IsExponentialOrder`. -/
theorem isExponentialOrder_zero {E : Type*} [SeminormedAddCommGroup E] :
    IsExponentialOrder (0 : ℝ → E) := isExponentialOrder_const 0

/-- Closure of `IsExponentialOrder` under pointwise addition. -/
theorem IsExponentialOrder.add {E : Type*} [SeminormedAddCommGroup E] {f g : ℝ → E}
    (hf : IsExponentialOrder f) (hg : IsExponentialOrder g) : IsExponentialOrder (f + g) := by
  rcases hf with ⟨M₁, hM₁, k₁, hk₁, hf_bd⟩
  rcases hg with ⟨M₂, hM₂, k₂, hk₂, hg_bd⟩
  have hk : 0 < min k₁ k₂ := lt_min hk₁ hk₂
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, min k₁ k₂, hk, fun t ht ↦ ?_⟩
  have hexp₁ := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left ht hk (min_le_left k₁ k₂))
  have hexp₂ := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left ht hk (min_le_right k₁ k₂))
  calc ‖(f + g) t‖
    _ ≤ ‖f t‖ + ‖g t‖ := norm_add_le (f t) (g t)
    _ ≤ M₁ * Real.exp (t / k₁) + M₂ * Real.exp (t / k₂) := add_le_add (hf_bd t ht) (hg_bd t ht)
    _ ≤ (M₁ + M₂) * Real.exp (t / min k₁ k₂) := by nlinarith

/-- Closure of `IsExponentialOrder` under negation. -/
theorem IsExponentialOrder.neg {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E}
    (hf : IsExponentialOrder f) : IsExponentialOrder (-f) := by
  rcases hf with ⟨M, hM, k, hk, hbd⟩
  exact ⟨M, hM, k, hk, fun t ht ↦ by simpa using hbd t ht⟩

/-- Closure of `IsExponentialOrder` under subtraction. -/
theorem IsExponentialOrder.sub {E : Type*} [SeminormedAddCommGroup E] {f g : ℝ → E}
    (hf : IsExponentialOrder f) (hg : IsExponentialOrder g) : IsExponentialOrder (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Closure of `IsExponentialOrder` under real scalar multiplication. -/
theorem IsExponentialOrder.smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (c : ℝ) (hf : IsExponentialOrder f) : IsExponentialOrder (c • f) := by
  rcases hf with ⟨M, hM, k, hk, hbd⟩
  refine ⟨(|c| + 1) * M, by positivity, k, hk, fun t ht ↦ ?_⟩
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_left (hbd t ht) (abs_nonneg c)
  nlinarith [Real.exp_pos (t / k)]

/-- Closure of `IsExponentialOrder` under left multiplication by a real constant. -/
theorem IsExponentialOrder.const_mul {f : ℝ → ℝ} (c : ℝ) (hf : IsExponentialOrder f) :
    IsExponentialOrder (fun t ↦ c * f t) := hf.smul c

/-- Closure of `IsExponentialOrder` under finite sums. -/
theorem isExponentialOrder_finset_sum {E ι : Type*} [SeminormedAddCommGroup E] (s : Finset ι)
    {f : ι → ℝ → E} (hf : ∀ i ∈ s, IsExponentialOrder (f i)) :
    IsExponentialOrder (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isExponentialOrder_zero
  | @insert a s ha ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert a s, f i t) = f a + fun t ↦ ∑ i ∈ s, f i t :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every monomial $t \mapsto t^n$ belongs to `IsExponentialOrder`. -/
theorem isExponentialOrder_pow (n : ℕ) : IsExponentialOrder (fun t : ℝ ↦ t ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using isExponentialOrder_const (1 : ℝ)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨(n : ℝ) ^ n, pow_pos hn_pos n, 1, one_pos, fun t ht ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht n), div_one]
    have hstep : t / (n : ℝ) ≤ Real.exp (t / (n : ℝ)) :=
      (by linarith : t / (n : ℝ) ≤ t / (n : ℝ) + 1).trans (Real.add_one_le_exp (t / (n : ℝ)))
    have hpow : (t / (n : ℝ)) ^ n ≤ Real.exp t := by
      calc (t / (n : ℝ)) ^ n
        _ ≤ Real.exp (t / (n : ℝ)) ^ n := pow_le_pow_left₀ (div_nonneg ht hn_pos.le) hstep n
        _ = Real.exp ((n : ℝ) * (t / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp t := by rw [mul_div_cancel₀ t hn_pos.ne']
    rw [div_pow, div_le_iff₀ (pow_pos hn_pos n)] at hpow
    rwa [mul_comm]

/-- Every real polynomial $t \mapsto P(t)$ belongs to `IsExponentialOrder`. -/
theorem isExponentialOrder_polynomial (P : Polynomial ℝ) :
    IsExponentialOrder (fun t : ℝ ↦ P.eval t) := by
  have heval : (fun t : ℝ ↦ P.eval t) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i :=
    funext Polynomial.eval_eq_sum_range
  rw [heval]
  exact isExponentialOrder_finset_sum _ fun i _ ↦ (isExponentialOrder_pow i).const_mul (P.coeff i)

/-- Every real exponential $t \mapsto \mathrm{e}^{a t}$ belongs to `IsExponentialOrder`. -/
theorem isExponentialOrder_exp (a : ℝ) : IsExponentialOrder (fun t : ℝ ↦ Real.exp (a * t)) := by
  refine ⟨1, one_pos, 1 / (|a| + 1), by positivity, fun t ht ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, one_div, div_inv_eq_mul]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self a) ht).trans (by nlinarith))

/-- Two-sided scalar Elzaki class: $\exists M, k_1, k_2 > 0$ with $|f(t)| < M\mathrm{e}^{|t|/k_1}$
for $t \le 0$ and $|f(t)| < M\mathrm{e}^{|t|/k_2}$ for $t \ge 0$. -/
def IsTwoSidedElzakiClass (f : ℝ → ℝ) : Prop :=
  ∃ M > 0, ∃ k₁ > 0, ∃ k₂ > 0,
    (∀ t ≤ 0, |f t| < M * Real.exp (|t| / k₁)) ∧ (∀ t ≥ 0, |f t| < M * Real.exp (|t| / k₂))

/-- Propositional equality unfolding `IsTwoSidedElzakiClass`. -/
lemma isTwoSidedElzakiClass_def (f : ℝ → ℝ) :
    IsTwoSidedElzakiClass f = ∃ M > 0, ∃ k₁ > 0, ∃ k₂ > 0,
      (∀ t ≤ 0, |f t| < M * Real.exp (|t| / k₁)) ∧
        (∀ t ≥ 0, |f t| < M * Real.exp (|t| / k₂)) := rfl

/-- Equivalence characterization of `IsTwoSidedElzakiClass`. -/
@[simp, grind =]
lemma isTwoSidedElzakiClass_iff {f : ℝ → ℝ} :
    IsTwoSidedElzakiClass f ↔ ∃ M > 0, ∃ k₁ > 0, ∃ k₂ > 0,
      (∀ t ≤ 0, |f t| < M * Real.exp (|t| / k₁)) ∧
        (∀ t ≥ 0, |f t| < M * Real.exp (|t| / k₂)) := Iff.rfl

/-- Every function in `IsTwoSidedElzakiClass` is of exponential order on $[0, \infty)$. -/
theorem IsTwoSidedElzakiClass.isExponentialOrder {f : ℝ → ℝ} (hf : IsTwoSidedElzakiClass f) :
    IsExponentialOrder f := by
  rcases hf with ⟨M, hM, _, _, k₂, hk₂, _, hpos⟩
  refine ⟨M, hM, k₂, hk₂, fun t ht ↦ ?_⟩
  have hle := (hpos t ht).le
  rw [abs_of_nonneg ht] at hle
  rwa [Real.norm_eq_abs]

end ExponentialOrder

section ForwardTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward Elzaki integral transform $\mathcal{E}[f](v) = v \int_0^\infty \mathrm{e}^{-t/v} f(t)\,
\mathrm{d}t$. -/
noncomputable def elzakiTransform (f : ℝ → E) (v : ℝ) : E :=
  v • ∫ t in Ioi (0 : ℝ), Real.exp (-t / v) • f t

/-- Function-level unfolding of `elzakiTransform`. -/
lemma elzakiTransform_def (f : ℝ → E) :
    elzakiTransform f = fun v ↦ v • ∫ t in Ioi (0 : ℝ), Real.exp (-t / v) • f t := rfl

/-- Pointwise evaluation of `elzakiTransform`. -/
@[simp, grind =]
lemma elzakiTransform_apply (f : ℝ → E) (v : ℝ) :
    elzakiTransform f v = v • ∫ t in Ioi (0 : ℝ), Real.exp (-t / v) • f t := rfl

/-- Scalar evaluation formula for `elzakiTransform` on $f : \mathbb{R} \to \mathbb{R}$. -/
lemma elzakiTransform_real_apply (f : ℝ → ℝ) (v : ℝ) :
    elzakiTransform f v = v * ∫ t in Ioi (0 : ℝ), f t * Real.exp (-t / v) := by
  simp [elzakiTransform_apply, mul_comm]

/-- Duality identity expressing the Elzaki transform at scale $v$ in terms of the Laplace
integrand at frequency $s = 1 / v$. -/
theorem elzakiTransform_eq_laplace (f : ℝ → E) (v : ℝ) :
    elzakiTransform f v = v • ∫ t in Ioi (0 : ℝ), Real.exp (-((1 / v) * t)) • f t := by
  rw [elzakiTransform_apply]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by congr 2; ring

/-- Inverse Laplace-to-Elzaki bridge: for $s \ne 0$, the Laplace integral at frequency $s$ equals
$s \cdot \mathcal{E}[f](1 / s)$. -/
theorem integral_exp_neg_mul_eq_smul_elzakiTransform (f : ℝ → E) {s : ℝ} (hs : s ≠ 0) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) • f t) = s • elzakiTransform f (1 / s) := by
  rw [elzakiTransform_apply, smul_smul, mul_one_div_cancel hs, one_smul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by congr 2; field_simp

/-- Monotonicity of Elzaki integrand integrability for $0 < v \le v_0$. -/
theorem integrableOn_elzakiIntegrand_of_le {f : ℝ → E} {v v₀ : ℝ}
    (hv : 0 < v) (hvv₀ : v ≤ v₀)
    (hint : IntegrableOn (fun t ↦ Real.exp (-t / v₀) • f t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-t / v) • f t) (Ioi 0) := by
  have h_meas : AEStronglyMeasurable (fun t ↦ Real.exp (-t / v) • f t)
      (volume.restrict (Ioi 0)) := by
    have heq : (fun t ↦ Real.exp (-t / v) • f t) =
        fun t ↦ Real.exp (t / v₀ - t / v) • (Real.exp (-t / v₀) • f t) := by
      ext t; rw [smul_smul, ← Real.exp_add]; congr 2; ring
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hint.aestronglyMeasurable
  refine hint.norm.mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg (f t))
  have hdiv : t / v₀ ≤ t / v := div_le_div_of_nonneg_left (mem_Ioi.mp ht).le hv hvv₀
  rw [neg_div, neg_div]
  linarith

/-- Absolute integrability of the Elzaki integrand on $(0, \infty)$ when
$\|f(t)\| \le M \mathrm{e}^{t / k}$ on $(0, \infty)$ and $0 < v < k$. -/
theorem integrableOn_elzakiIntegrand_of_exp_bound {f : ℝ → E} {M v k : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hv : 0 < v) (hvk : v < k) (hf_bound : ∀ t > 0, ‖f t‖ ≤ M * Real.exp (t / k)) :
    IntegrableOn (fun t ↦ Real.exp (-t / v) • f t) (Ioi 0) := by
  have hrate : 1 / k - 1 / v < 0 := sub_neg.mpr (one_div_lt_one_div_of_lt hv hvk)
  have hexp_int : IntegrableOn (fun t : ℝ ↦ M * Real.exp ((1 / k - 1 / v) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi hrate 0).const_mul M
  refine hexp_int.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).smul hf_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-t / v) * ‖f t‖
    _ ≤ Real.exp (-t / v) * (M * Real.exp (t / k)) :=
      mul_le_mul_of_nonneg_left (hf_bound t ht) (Real.exp_nonneg _)
    _ = M * Real.exp ((1 / k - 1 / v) * t) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Decay at $+\infty$ of $\mathrm{e}^{-t / v} f(t)$ when $\|f(t)\| \le M \mathrm{e}^{t / k}$ on
$[0, \infty)$ and $0 < v < k$. -/
theorem tendsto_elzakiIntegrand_atTop_zero_of_exp_bound {f : ℝ → E} {M v k : ℝ}
    (hv : 0 < v) (hvk : v < k) (hf_bound : ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (t / k)) :
    Tendsto (fun t ↦ Real.exp (-t / v) • f t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrate : 0 < 1 / v - 1 / k := sub_pos.mpr (one_div_lt_one_div_of_lt hv hvk)
  have hlim : Tendsto (fun t : ℝ ↦ M * Real.exp (-((1 / v - 1 / k) * t))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hrate))).const_mul M
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-t / v) * ‖f t‖
    _ ≤ Real.exp (-t / v) * (M * Real.exp (t / k)) :=
      mul_le_mul_of_nonneg_left (hf_bound t ht) (Real.exp_nonneg _)
    _ = M * Real.exp (-((1 / v - 1 / k) * t)) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

end ForwardTransform

section LinearityAndClosedForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Elzaki transform of the zero function vanishes identically. -/
theorem elzakiTransform_zero (v : ℝ) : elzakiTransform (0 : ℝ → E) v = 0 := by
  simp [elzakiTransform_apply]

/-- The Elzaki transform commutes with negation. -/
theorem elzakiTransform_neg (f : ℝ → E) (v : ℝ) :
    elzakiTransform (-f) v = -elzakiTransform f v := by
  simp [elzakiTransform_apply, integral_neg]

/-- Additivity of the Elzaki transform for integrable integrands. -/
theorem elzakiTransform_add {f g : ℝ → E} {v : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-t / v) • f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-t / v) • g t) (Ioi 0)) :
    elzakiTransform (f + g) v = elzakiTransform f v + elzakiTransform g v := by
  simp only [elzakiTransform_apply, Pi.add_apply, smul_add]
  rw [integral_add hf hg, smul_add]

/-- Subtraction linearity of the Elzaki transform for integrable integrands. -/
theorem elzakiTransform_sub {f g : ℝ → E} {v : ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-t / v) • f t) (Ioi 0))
    (hg : IntegrableOn (fun t ↦ Real.exp (-t / v) • g t) (Ioi 0)) :
    elzakiTransform (f - g) v = elzakiTransform f v - elzakiTransform g v := by
  simp only [elzakiTransform_apply, Pi.sub_apply, smul_sub]
  rw [integral_sub hf hg, smul_sub]

/-- Homogeneity of the Elzaki transform under real scalar multiplication. -/
theorem elzakiTransform_smul (c : ℝ) (f : ℝ → E) (v : ℝ) :
    elzakiTransform (c • f) v = c • elzakiTransform f v := by
  simp only [elzakiTransform_apply, Pi.smul_apply]
  have hcomm : (fun t : ℝ ↦ Real.exp (-t / v) • (c • f t)) =
      fun t : ℝ ↦ c • (Real.exp (-t / v) • f t) := funext fun t ↦ smul_comm _ c (f t)
  rw [hcomm, integral_smul, smul_comm v c]

/-- Scalar constant-multiple linearity of `elzakiTransform` on $\mathbb{R}$. -/
theorem elzakiTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    elzakiTransform (fun t ↦ c * f t) v = c * elzakiTransform f v :=
  elzakiTransform_smul c f v

/-- Finite-sum linearity of `elzakiTransform`. -/
theorem elzakiTransform_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {v : ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (fun t ↦ Real.exp (-t / v) • f i t) (Ioi 0)) :
    elzakiTransform (fun t ↦ ∑ i ∈ s, f i t) v = ∑ i ∈ s, elzakiTransform (f i) v := by
  simp only [elzakiTransform_apply, Finset.smul_sum]
  rw [integral_finsetSum s hf, Finset.smul_sum]

/-- Closed-form Elzaki transform of a constant vector $c \in E$ in a Banach space:
for $v > 0$, $\mathcal{E}[c](v) = v^2 c$. -/
theorem elzakiTransform_const [CompleteSpace E] (c : E) {v : ℝ} (hv : 0 < v) :
    elzakiTransform (fun _ : ℝ ↦ c) v = (v ^ 2) • c := by
  rw [elzakiTransform_apply, integral_smul_const]
  have hcongr : (fun t : ℝ ↦ Real.exp (-t / v)) = fun t : ℝ ↦ Real.exp (-(1 / v) * t) :=
    funext fun _ ↦ by congr 1; ring
  have hexp : (∫ t : ℝ in Ioi 0, Real.exp (-t / v)) = v := by
    rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hv)) 0,
      mul_zero, Real.exp_zero]
    field_simp
  rw [hexp, smul_smul, ← sq]

/-- Closed-form Elzaki transform of $1$: for $v > 0$, $\mathcal{E}[1](v) = v^2$. -/
theorem elzakiTransform_one {v : ℝ} (hv : 0 < v) :
    elzakiTransform (fun _ : ℝ ↦ (1 : ℝ)) v = v ^ 2 := by
  simpa using elzakiTransform_const (1 : ℝ) hv

/-- Closed-form Elzaki transform of $t \mapsto t^n$: for $v > 0$,
$\mathcal{E}[t^n](v) = n! \, v^{n + 2}$. -/
theorem elzakiTransform_pow (n : ℕ) {v : ℝ} (hv : 0 < v) :
    elzakiTransform (fun t : ℝ ↦ t ^ n) v = (Nat.factorial n : ℝ) * v ^ (n + 2) := by
  rw [elzakiTransform_real_apply]
  have hcongr : (fun t : ℝ ↦ t ^ n * Real.exp (-t / v)) =
      fun t : ℝ ↦ t ^ n * Real.exp (-((1 / v) * t)) :=
    funext fun _ ↦ by congr 2; ring
  rw [hcongr, TauCeti.integral_pow_mul_exp_neg_mul_Ioi n (one_div_pos.mpr hv),
    one_div, inv_pow, div_inv_eq_mul]
  ring

/-- Closed-form Elzaki transform of $t \mapsto \mathrm{e}^{a t}$: for $v > 0$ and $a v < 1$,
$\mathcal{E}[\mathrm{e}^{a t}](v) = v^2 / (1 - a v)$. -/
theorem elzakiTransform_exp {a v : ℝ} (hv : 0 < v) (hav : a * v < 1) :
    elzakiTransform (fun t : ℝ ↦ Real.exp (a * t)) v = v ^ 2 / (1 - a * v) := by
  rw [elzakiTransform_real_apply]
  have hcongr : (fun t : ℝ ↦ Real.exp (a * t) * Real.exp (-t / v)) =
      fun t : ℝ ↦ Real.exp ((a - 1 / v) * t) :=
    funext fun _ ↦ by rw [← Real.exp_add]; congr 1; ring
  have heq : a - 1 / v = (a * v - 1) / v := by field_simp
  have hneg : a - 1 / v < 0 := heq ▸ div_neg_of_neg_of_pos (sub_neg.mpr hav) hv
  have hne : 1 - a * v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hav)
  have hsub_ne : a * v - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hav)
  rw [hcongr, integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero, heq]
  field_simp [hv.ne', hne, hsub_ne]
  have hden : v * a - 1 = -(1 - v * a) := by ring
  rw [hden, div_neg, neg_neg]

end LinearityAndClosedForms

section TimeDerivatives

/-- Bochner integration-by-parts formula for the Elzaki transform of a first derivative on
$[0, \infty)$: $\mathcal{E}[f'](v) = \frac{1}{v} \mathcal{E}[f](v) - v f(0)$. -/
theorem elzakiTransform_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f f' : ℝ → E} {v : ℝ}
    (hf_cont : ContinuousWithinAt f (Ici 0) 0)
    (hf_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-t / v) • f t) (Ioi 0))
    (hf'_int : IntegrableOn (fun t ↦ Real.exp (-t / v) • f' t) (Ioi 0))
    (hf_lim : Tendsto (fun t ↦ Real.exp (-t / v) • f t) atTop (𝓝 0)) :
    elzakiTransform f' v = (1 / v) • elzakiTransform f v - v • f 0 := by
  let g : ℝ → E := fun t ↦ Real.exp (-t / v) • f t
  let g' : ℝ → E := fun t ↦ Real.exp (-t / v) • f' t - (1 / v) • (Real.exp (-t / v) • f t)
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 :=
    ((continuous_id.neg.div_const v).rexp.continuousWithinAt).smul hf_cont
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / v) (-(1 / v)) t := by
      simpa [neg_div, one_div] using ((hasDerivAt_id t).neg.div_const v)
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / v)) (-(1 / v) * Real.exp (-t / v)) t := by
      simpa [mul_comm] using hlin.exp
    convert hexp_d.smul (hf_deriv t ht) using 1
    dsimp only [g']
    rw [neg_mul, neg_smul, mul_smul, ← sub_eq_add_neg]
  have hsmul_int : IntegrableOn (fun t ↦ (1 / v) • (Real.exp (-t / v) • f t)) (Ioi 0) :=
    hf_int.smul (1 / v)
  have hg'_int : IntegrableOn g' (Ioi 0) := hf'_int.sub hsmul_int
  have hftc : ∫ t in Ioi (0 : ℝ), g' t = 0 - g 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int hf_lim
  have hg0 : g 0 = f 0 := by simp [g]
  have hsplit : ∫ t in Ioi (0 : ℝ), g' t =
      (∫ t in Ioi (0 : ℝ), Real.exp (-t / v) • f' t) -
        (1 / v) • ∫ t in Ioi (0 : ℝ), Real.exp (-t / v) • f t := by
    rw [integral_sub hf'_int hsmul_int, integral_smul]
  rw [hsplit, hg0, zero_sub] at hftc
  have hf'_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-t / v) • f' t) =
      (1 / v) • (∫ t in Ioi (0 : ℝ), Real.exp (-t / v) • f t) - f 0 := by
    rw [sub_eq_iff_eq_add.mp hftc, add_comm, ← sub_eq_add_neg]
  rw [elzakiTransform_apply, elzakiTransform_apply, hf'_eq, smul_sub, smul_comm v (1 / v)]

/-- First-derivative Elzaki transform identity under exponential growth bounds for $0 < v < k$. -/
theorem elzakiTransform_deriv_of_exp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f f' : ℝ → E} {M M' v k : ℝ}
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf'_meas : AEStronglyMeasurable f' (volume.restrict (Ioi 0)))
    (hv : 0 < v) (hvk : v < k)
    (hf_bound : ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (t / k))
    (hf'_bound : ∀ t > 0, ‖f' t‖ ≤ M' * Real.exp (t / k)) :
    elzakiTransform f' v = (1 / v) • elzakiTransform f v - v • f 0 := by
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  exact elzakiTransform_deriv (hf_cont 0 self_mem_Ici) hf_deriv
    (integrableOn_elzakiIntegrand_of_exp_bound hf_meas hv hvk fun t ht ↦ hf_bound t ht.le)
    (integrableOn_elzakiIntegrand_of_exp_bound hf'_meas hv hvk hf'_bound)
    (tendsto_elzakiIntegrand_atTop_zero_of_exp_bound hv hvk hf_bound)

/-- Higher-order time-derivative formula for the scalar Elzaki transform: for $n \in \mathbb{N}$,
$f \in C^n(\mathbb{R}, \mathbb{R})$ with $|f^{(j)}(t)| \le M_j \mathrm{e}^{t / k}$ on $[0, \infty)$
($0 \le j \le n$), and $0 < v < k$,
$\mathcal{E}[f^{(n)}](v) = \mathcal{E}[f](v) / v^n - \sum_{j = 0}^{n - 1} v^{2 - n + j}
f^{(j)}(0)$. -/
theorem elzakiTransform_iteratedDeriv (n : ℕ) {f : ℝ → ℝ} {M : ℕ → ℝ} {v k : ℝ}
    (hf : ContDiff ℝ n f) (hv : 0 < v) (hvk : v < k)
    (hbound : ∀ j ≤ n, ∀ t ≥ 0, |iteratedDeriv j f t| ≤ M j * Real.exp (t / k)) :
    elzakiTransform (iteratedDeriv n f) v =
      elzakiTransform f v / v ^ n -
        ∑ j ∈ Finset.range n, v ^ ((2 : ℤ) - n + j) * iteratedDeriv j f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_cd : ContDiff ℝ m f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ m))
    have ih_eq := ih hm_cd fun j hj ↦ hbound j (hj.trans (Nat.le_succ m))
    have hdiff_m : Differentiable ℝ (iteratedDeriv m f) := hf.differentiable_iteratedDeriv' m
    have hcont_succ : Continuous (iteratedDeriv (m + 1) f) := hf.continuous_iteratedDeriv' (m + 1)
    have hderiv_step : elzakiTransform (iteratedDeriv (m + 1) f) v =
        (1 / v) * elzakiTransform (iteratedDeriv m f) v - v * iteratedDeriv m f 0 :=
      elzakiTransform_deriv_of_exp_bound hdiff_m.continuous.continuousOn
        (fun t _ ↦ by rw [iteratedDeriv_succ]; exact (hdiff_m t).hasDerivAt)
        hcont_succ.aestronglyMeasurable hv hvk
        (fun t ht ↦ by simpa [Real.norm_eq_abs] using hbound m (Nat.le_succ m) t ht)
        (fun t ht ↦ by simpa [Real.norm_eq_abs] using hbound (m + 1) le_rfl t ht.le)
    rw [hderiv_step, ih_eq, Finset.sum_range_succ]
    have hsum_scale : (1 / v) *
        (∑ j ∈ Finset.range m, v ^ ((2 : ℤ) - m + j) * iteratedDeriv j f 0) =
        ∑ j ∈ Finset.range m, v ^ ((2 : ℤ) - (m + 1 : ℕ) + j) * iteratedDeriv j f 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc]
      congr 1
      rw [one_div, ← zpow_neg_one, ← zpow_add₀ hv.ne']
      congr 1; push_cast; ring
    have hlast : v ^ ((2 : ℤ) - (m + 1 : ℕ) + (m : ℕ)) * iteratedDeriv m f 0 =
        v * iteratedDeriv m f 0 := by
      have hexp : (2 : ℤ) - (m + 1 : ℕ) + (m : ℕ) = 1 := by push_cast; ring
      rw [hexp, zpow_one]
    have hdiv : (1 / v) * (elzakiTransform f v / v ^ m) = elzakiTransform f v / v ^ (m + 1) := by
      rw [pow_succ]; field_simp
    rw [mul_sub, hdiv, hsum_scale, hlast]
    ring

end TimeDerivatives

section VolterraOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Causal Volterra integral operator $(V f)(t) = \int_{(0, t]} f(s)\,\mathrm{d}s$. -/
noncomputable def volterraIntegral (f : ℝ → E) (t : ℝ) : E := ∫ s in Ioc (0 : ℝ) t, f s

/-- Function-level unfolding of `volterraIntegral`. -/
lemma volterraIntegral_def (f : ℝ → E) :
    volterraIntegral f = fun t ↦ ∫ s in Ioc (0 : ℝ) t, f s := rfl

/-- Pointwise evaluation of `volterraIntegral`. -/
@[simp, grind =]
lemma volterraIntegral_apply (f : ℝ → E) (t : ℝ) :
    volterraIntegral f t = ∫ s in Ioc (0 : ℝ) t, f s := rfl

/-- The Volterra integral of the zero function vanishes identically. -/
theorem volterraIntegral_zero (t : ℝ) : volterraIntegral (0 : ℝ → E) t = 0 := by
  simp [volterraIntegral_apply]

/-- For $t \le 0$, $(V f)(t) = 0$ because $(0, t] = \emptyset$. -/
theorem volterraIntegral_eq_zero_of_nonpos (f : ℝ → E) {t : ℝ} (ht : t ≤ 0) :
    volterraIntegral f t = 0 := by
  rw [volterraIntegral_apply, Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty]

/-- At $t = 0$, $(V f)(0) = 0$. -/
theorem volterraIntegral_eval_zero (f : ℝ → E) : volterraIntegral f 0 = 0 :=
  volterraIntegral_eq_zero_of_nonpos f le_rfl

/-- For $t \ge 0$, `volterraIntegral f t` equals $\int_0^t f(s)\,\mathrm{d}s$. -/
theorem volterraIntegral_eq_intervalIntegral (f : ℝ → E) {t : ℝ} (ht : 0 ≤ t) :
    volterraIntegral f t = ∫ s in (0 : ℝ)..t, f s :=
  (intervalIntegral.integral_of_le ht).symm

/-- Negation linearity of `volterraIntegral`. -/
theorem volterraIntegral_neg (f : ℝ → E) (t : ℝ) :
    volterraIntegral (-f) t = -volterraIntegral f t := by
  simp [volterraIntegral_apply, integral_neg]

/-- Additivity of `volterraIntegral` on $(0, t]$. -/
theorem volterraIntegral_add {f g : ℝ → E} {t : ℝ}
    (hf : IntegrableOn f (Ioc 0 t)) (hg : IntegrableOn g (Ioc 0 t)) :
    volterraIntegral (f + g) t = volterraIntegral f t + volterraIntegral g t :=
  integral_add hf hg

/-- Subtraction linearity of `volterraIntegral` on $(0, t]$. -/
theorem volterraIntegral_sub {f g : ℝ → E} {t : ℝ}
    (hf : IntegrableOn f (Ioc 0 t)) (hg : IntegrableOn g (Ioc 0 t)) :
    volterraIntegral (f - g) t = volterraIntegral f t - volterraIntegral g t :=
  integral_sub hf hg

/-- Real scalar homogeneity of `volterraIntegral`. -/
theorem volterraIntegral_smul (c : ℝ) (f : ℝ → E) (t : ℝ) :
    volterraIntegral (c • f) t = c • volterraIntegral f t :=
  integral_smul c f

/-- Finite-sum linearity of `volterraIntegral`. -/
theorem volterraIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {t : ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioc 0 t)) :
    volterraIntegral (fun u ↦ ∑ i ∈ s, f i u) t = ∑ i ∈ s, volterraIntegral (f i) t :=
  integral_finsetSum s hf

/-- Norm bound $\|V f(t)\| \le M t$ for $t \ge 0$ when $\|f(s)\| \le M$ on $(0, t]$. -/
theorem norm_volterraIntegral_le {f : ℝ → E} {M t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Ioc 0 t, ‖f s‖ ≤ M) : ‖volterraIntegral f t‖ ≤ M * t := by
  have hlt : volume (Ioc (0 : ℝ) t) < ⊤ := by simp
  calc ‖volterraIntegral f t‖
    _ ≤ M * volume.real (Ioc (0 : ℝ) t) := norm_setIntegral_le_of_norm_le_const hlt hf
    _ = M * t := by rw [Real.volume_real_Ioc_of_le ht, sub_zero]

/-- The Volterra integral operator preserves `IsExponentialOrder`. -/
theorem isExponentialOrder_volterraIntegral {f : ℝ → E} (hf : IsExponentialOrder f) :
    IsExponentialOrder (volterraIntegral f) := by
  rcases hf with ⟨M, hM, k, hk, hbd⟩
  refine ⟨M * k, mul_pos hM hk, k / 2, half_pos hk, fun t ht ↦ ?_⟩
  have hstep : ‖volterraIntegral f t‖ ≤ (M * Real.exp (t / k)) * t :=
    norm_volterraIntegral_le ht fun s hs ↦ (hbd s hs.1.le).trans <|
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hs.2 hk.le)) hM.le
  have ht_le : t ≤ k * Real.exp (t / k) := by
    have h1 : t / k ≤ Real.exp (t / k) :=
      (by linarith : t / k ≤ t / k + 1).trans (Real.add_one_le_exp (t / k))
    rwa [div_le_iff₀ hk, mul_comm] at h1
  calc ‖volterraIntegral f t‖
    _ ≤ (M * Real.exp (t / k)) * (k * Real.exp (t / k)) :=
      hstep.trans (mul_le_mul_of_nonneg_left ht_le (by positivity))
    _ = M * k * (Real.exp (t / k) * Real.exp (t / k)) := by ring
    _ = M * k * Real.exp (t / (k / 2)) := by rw [← Real.exp_add]; congr 2; ring

private lemma integrableOn_Ioc_of_elzakiIntegrableOn {f : ℝ → E} {v₀ : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-t / v₀) • f t) (Ioi 0)) {b : ℝ} :
    IntegrableOn f (Ioc 0 b) := by
  rcases le_or_gt b 0 with hb | hb
  · rw [Ioc_eq_empty (not_lt.mpr hb)]; exact integrableOn_empty
  · have hsub : IntegrableOn (fun t ↦ Real.exp (-t / v₀) • f t) (Ioc 0 b) :=
      hint.mono_set Ioc_subset_Ioi_self
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) b)
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x / v₀)).continuousOn)
    have hinv : ∀ t : ℝ, Real.exp (t / v₀) • (Real.exp (-t / v₀) • f t) = f t := fun t ↦ by
      rw [smul_smul, ← Real.exp_add]
      have h0 : t / v₀ + -t / v₀ = 0 := by ring
      rw [h0, Real.exp_zero, one_smul]
    have h_meas : AEStronglyMeasurable f (volume.restrict (Ioc 0 b)) := by
      rw [← funext hinv]
      exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hsub.aestronglyMeasurable
    refine (hsub.norm.const_mul (max C 0)).mono' h_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    calc ‖f t‖
      _ = ‖Real.exp (t / v₀) • (Real.exp (-t / v₀) • f t)‖ := by rw [hinv t]
      _ = ‖Real.exp (t / v₀)‖ * ‖Real.exp (-t / v₀) • f t‖ := norm_smul _ _
      _ ≤ max C 0 * ‖Real.exp (-t / v₀) • f t‖ :=
        mul_le_mul_of_nonneg_right
          ((hC t ⟨ht.1.le, ht.2⟩).trans (le_max_left C (0 : ℝ))) (norm_nonneg _)

/-- Continuity of `volterraIntegral f` on $(0, \infty)$ when $f$ is Elzaki-integrable at some
scale $v_0 \in \mathbb{R}$. -/
theorem continuousOn_volterraIntegral_of_elzakiIntegrableOn {f : ℝ → E} {v₀ : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-t / v₀) • f t) (Ioi 0)) :
    ContinuousOn (volterraIntegral f) (Ioi 0) := fun t₀ ht₀ ↦ by
  have hb_int : IntegrableOn f (Icc 0 (t₀ + 1)) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact integrableOn_Ioc_of_elzakiIntegrableOn hint
  exact ((intervalIntegral.continuousOn_primitive hb_int).continuousAt
    (Icc_mem_nhds (mem_Ioi.mp ht₀) (by linarith))).continuousWithinAt

private lemma integrable_volterraFubiniKernel {f : ℝ → E} {v : ℝ} (hv : 0 < v)
    (hf : IntegrableOn (fun t ↦ Real.exp (-t / v) • f t) (Ioi 0)) :
    Integrable
      (Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} fun p ↦ Real.exp (-p.1 / v) • f p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let K : ℝ × ℝ → E := S.indicator fun p ↦ Real.exp (-p.1 / v) • f p.2
  have hS_meas : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have h_meas_f_μ : AEStronglyMeasurable f μ := by
    have heq : f = fun s ↦ Real.exp (s / v) • (Real.exp (-s / v) • f s) := funext fun s ↦ by
      rw [smul_smul, ← Real.exp_add]
      have h0 : s / v + -s / v = 0 := by ring
      rw [h0, Real.exp_zero, one_smul]
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hf.aestronglyMeasurable
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
    ((Continuous.aestronglyMeasurable (by fun_prop)).smul h_meas_f_μ.comp_snd).indicator hS_meas
  rw [integrable_prod_iff' hK_meas]
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (-t / v)) := by fun_prop
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-t / v)) μ := by
    have hcongr : (fun t : ℝ ↦ Real.exp (-t / v)) = fun t : ℝ ↦ Real.exp (-(1 / v) * t) :=
      funext fun _ ↦ by congr 1; ring
    rw [hcongr]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hv)) 0
  refine ⟨Eventually.of_forall fun s ↦ ?_, ?_⟩
  · have hKs : (fun t ↦ K (t, s)) =
        (Ici s).indicator (fun t ↦ Real.exp (-t / v) • f s) :=
      funext fun t ↦ by by_cases hst : s ≤ t <;> simp [K, S, hst]
    have hslice_meas : AEStronglyMeasurable (fun t ↦ K (t, s)) μ := by
      rw [hKs]
      exact (hexp_cont.aestronglyMeasurable.smul aestronglyMeasurable_const).indicator
        measurableSet_Ici
    refine (hexp_int.mul_const ‖f s‖).mono' hslice_meas (Eventually.of_forall fun t ↦ ?_)
    by_cases hst : s ≤ t
    · simp [K, S, hst, norm_smul, abs_of_pos (Real.exp_pos _)]
    · simp [K, S, hst, mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)]
  · refine (hf.norm.const_mul v).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hslice_eq : (fun t : ℝ ↦ ‖K (t, s)‖) =
        (Ici s).indicator (fun t : ℝ ↦ Real.exp (-(1 / v) * t) * ‖f s‖) := funext fun t ↦ by
      by_cases hst : s ≤ t
      · have harg : -t / v = -(1 / v) * t := by ring
        simp [K, S, hst, norm_smul, abs_of_pos (Real.exp_pos _), harg]
      · simp [K, S, hst]
    have h_inter : Ici s ∩ Ioi (0 : ℝ) = Ici s := inter_eq_left.mpr (Ici_subset_Ioi.mpr hs)
    rw [hslice_eq, integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, h_inter, integral_Ici_eq_integral_Ioi,
      integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hv)) s]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    field_simp

/-- If $v > 0$ and $f$ is Elzaki-integrable at scale $v$, then `volterraIntegral f` is also
Elzaki-integrable at scale $v$. -/
theorem integrableOn_elzakiIntegrand_volterraIntegral {f : ℝ → E} {v : ℝ} (hv : 0 < v)
    (hf : IntegrableOn (fun t ↦ Real.exp (-t / v) • f t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-t / v) • volterraIntegral f t) (Ioi 0) := by
  refine (integrable_volterraFubiniKernel hv hf).integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have hslice : (fun s : ℝ ↦
      Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ Real.exp (-p.1 / v) • f p.2) (t, s)) =
      (Iic t).indicator (fun s : ℝ ↦ Real.exp (-t / v) • f s) :=
    funext fun s ↦ by by_cases hst : s ≤ t <;> simp [hst]
  rw [hslice, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, integral_smul, volterraIntegral_apply]

/-- Fubini--Tonelli identity for the Elzaki transform of `volterraIntegral` under direct Elzaki
integrability: for $v > 0$, $\mathcal{E}[V f](v) = v \cdot \mathcal{E}[f](v)$. -/
theorem elzakiTransform_volterraIntegral_of_integrableOn [CompleteSpace E] {f : ℝ → E} {v : ℝ}
    (hv : 0 < v) (hf : IntegrableOn (fun t ↦ Real.exp (-t / v) • f t) (Ioi 0)) :
    elzakiTransform (volterraIntegral f) v = v • elzakiTransform f v := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → E := fun t s ↦
    Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ Real.exp (-p.1 / v) • f p.2) (t, s)
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) :=
    integrable_volterraFubiniKernel hv hf
  have hleft : (∫ t, (∫ s, F t s ∂μ) ∂μ) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t / v) • volterraIntegral f t := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hslice : (fun s : ℝ ↦ F t s) =
        (Iic t).indicator (fun s : ℝ ↦ Real.exp (-t / v) • f s) :=
      funext fun s ↦ by by_cases hst : s ≤ t <;> simp [F, hst]
    rw [hslice, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi, integral_smul, volterraIntegral_apply]
  have hright : (∫ s, (∫ t, F t s ∂μ) ∂μ) =
      v • ∫ s in Ioi (0 : ℝ), Real.exp (-s / v) • f s := by
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hslice : (fun t : ℝ ↦ F t s) =
        (Ici s).indicator (fun t : ℝ ↦ Real.exp (-(1 / v) * t) • f s) := funext fun t ↦ by
      by_cases hst : s ≤ t
      · have harg : -t / v = -(1 / v) * t := by ring
        simp [F, hst, harg]
      · simp [F, hst]
    have h_inter : Ici s ∩ Ioi (0 : ℝ) = Ici s := inter_eq_left.mpr (Ici_subset_Ioi.mpr hs)
    have hexp_eval : (∫ t : ℝ in Ioi s, Real.exp (-(1 / v) * t)) = v * Real.exp (-s / v) := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hv)) s]
      field_simp
    rw [hslice, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      h_inter, integral_Ici_eq_integral_Ioi, integral_smul_const, hexp_eval, mul_smul]
  rw [elzakiTransform_apply, elzakiTransform_apply, ← hleft, integral_integral_swap hF_int, hright]

/-- Elzaki transform of `volterraIntegral` under $\|f(t)\| \le M \mathrm{e}^{t / k}$ for
$0 < v < k$: $\mathcal{E}[V f](v) = v \cdot \mathcal{E}[f](v)$. -/
theorem elzakiTransform_volterraIntegral [CompleteSpace E] {f : ℝ → E} {M v k : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hv : 0 < v) (hvk : v < k) (hf_bound : ∀ t > 0, ‖f t‖ ≤ M * Real.exp (t / k)) :
    elzakiTransform (volterraIntegral f) v = v • elzakiTransform f v :=
  elzakiTransform_volterraIntegral_of_integrableOn hv
    (integrableOn_elzakiIntegrand_of_exp_bound hf_meas hv hvk hf_bound)

/-- Iterated causal Volterra integral operator $V^n$ on $(0, \infty)$. -/
noncomputable def iteratedVolterra : ℕ → (ℝ → E) → ℝ → E
  | 0, f => f
  | n + 1, f => volterraIntegral (iteratedVolterra n f)

/-- Zero-th iterate of `iteratedVolterra` is the identity. -/
@[simp, grind =]
lemma iteratedVolterra_zero (f : ℝ → E) : iteratedVolterra 0 f = f := rfl

/-- Successor step of `iteratedVolterra`: $V^{n+1} f = V(V^n f)$. -/
@[simp, grind =]
lemma iteratedVolterra_succ (n : ℕ) (f : ℝ → E) :
    iteratedVolterra (n + 1) f = volterraIntegral (iteratedVolterra n f) := rfl

/-- `iteratedVolterra` sends the zero function to zero for every order $n$. -/
theorem iteratedVolterra_zero_fun (n : ℕ) : iteratedVolterra n (0 : ℝ → E) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => rw [iteratedVolterra_succ, ih]; exact funext volterraIntegral_zero

/-- `iteratedVolterra` commutes with negation for every order $n$. -/
theorem iteratedVolterra_neg (n : ℕ) (f : ℝ → E) :
    iteratedVolterra n (-f) = -iteratedVolterra n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [iteratedVolterra_succ, iteratedVolterra_succ, ih]
    exact funext (volterraIntegral_neg _)

/-- `iteratedVolterra` commutes with real scalar multiplication for every order $n$. -/
theorem iteratedVolterra_smul (n : ℕ) (c : ℝ) (f : ℝ → E) :
    iteratedVolterra n (c • f) = c • iteratedVolterra n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [iteratedVolterra_succ, iteratedVolterra_succ, ih]
    exact funext (volterraIntegral_smul c _)

private lemma integrableOn_iteratedVolterra_Ioc (n : ℕ) {f : ℝ → E}
    (hf : ∀ b > 0, IntegrableOn f (Ioc 0 b)) (t : ℝ) :
    IntegrableOn (iteratedVolterra n f) (Ioc 0 t) := by
  induction n generalizing t with
  | zero =>
    rcases le_or_gt t 0 with ht | ht
    · rw [Ioc_eq_empty (not_lt.mpr ht)]; exact integrableOn_empty
    · exact hf t ht
  | succ m ih =>
    rcases le_or_gt t 0 with ht | ht
    · rw [Ioc_eq_empty (not_lt.mpr ht)]; exact integrableOn_empty
    · have hm_icc : IntegrableOn (iteratedVolterra m f) (Icc 0 t) := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact ih t
      have hcont := intervalIntegral.continuousOn_primitive hm_icc
      rw [← integrableOn_Icc_iff_integrableOn_Ioc]
      exact hcont.integrableOn_Icc

/-- Additivity of `iteratedVolterra` for locally integrable inputs on $(0, \infty)$. -/
theorem iteratedVolterra_add (n : ℕ) {f g : ℝ → E}
    (hf : ∀ b > 0, IntegrableOn f (Ioc 0 b)) (hg : ∀ b > 0, IntegrableOn g (Ioc 0 b)) :
    iteratedVolterra n (f + g) = iteratedVolterra n f + iteratedVolterra n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [iteratedVolterra_succ, iteratedVolterra_succ, iteratedVolterra_succ, ih]
    exact funext fun t ↦ volterraIntegral_add
      (integrableOn_iteratedVolterra_Ioc m hf t) (integrableOn_iteratedVolterra_Ioc m hg t)

/-- Subtraction linearity of `iteratedVolterra` for locally integrable inputs on $(0, \infty)$. -/
theorem iteratedVolterra_sub (n : ℕ) {f g : ℝ → E}
    (hf : ∀ b > 0, IntegrableOn f (Ioc 0 b)) (hg : ∀ b > 0, IntegrableOn g (Ioc 0 b)) :
    iteratedVolterra n (f - g) = iteratedVolterra n f - iteratedVolterra n g := by
  rw [sub_eq_add_neg, iteratedVolterra_add n hf fun b hb ↦ (hg b hb).neg,
    iteratedVolterra_neg, sub_eq_add_neg]

/-- Finite-sum linearity of `iteratedVolterra` for locally integrable families on $(0, \infty)$. -/
theorem iteratedVolterra_finset_sum (n : ℕ) {ι : Type*} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, ∀ b > 0, IntegrableOn (f i) (Ioc 0 b)) :
    iteratedVolterra n (fun t ↦ ∑ i ∈ s, f i t) =
      fun t ↦ ∑ i ∈ s, iteratedVolterra n (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact iteratedVolterra_zero_fun n
  | @insert a s ha ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert a s, f i t) = f a + fun t ↦ ∑ i ∈ s, f i t :=
      funext fun _ ↦ Finset.sum_insert ha
    have hs_int : ∀ b > 0, IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Ioc 0 b) :=
      fun b hb ↦ integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) b hb
    rw [hsum, iteratedVolterra_add n (hf a (Finset.mem_insert_self a s)) hs_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    ext t
    simp [Pi.add_apply, Finset.sum_insert ha]

/-- `iteratedVolterra` preserves `IsExponentialOrder` for all $n \in \mathbb{N}$. -/
theorem isExponentialOrder_iteratedVolterra (n : ℕ) {f : ℝ → E} (hf : IsExponentialOrder f) :
    IsExponentialOrder (iteratedVolterra n f) := by
  induction n with
  | zero => exact hf
  | succ _ ih => exact isExponentialOrder_volterraIntegral ih

/-- Preservation of Elzaki integrability at scale $v > 0$ under `iteratedVolterra`. -/
theorem integrableOn_elzakiIntegrand_iteratedVolterra (n : ℕ) {f : ℝ → E} {v : ℝ} (hv : 0 < v)
    (hf : IntegrableOn (fun t ↦ Real.exp (-t / v) • f t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-t / v) • iteratedVolterra n f t) (Ioi 0) := by
  induction n with
  | zero => exact hf
  | succ _ ih => exact integrableOn_elzakiIntegrand_volterraIntegral hv ih

/-- Elzaki transform of `iteratedVolterra` under direct Elzaki integrability:
$\mathcal{E}[V^n f](v) = v^n \cdot \mathcal{E}[f](v)$. -/
theorem elzakiTransform_iteratedVolterra_of_integrableOn [CompleteSpace E] (n : ℕ) {f : ℝ → E}
    {v : ℝ} (hv : 0 < v) (hf : IntegrableOn (fun t ↦ Real.exp (-t / v) • f t) (Ioi 0)) :
    elzakiTransform (iteratedVolterra n f) v = (v ^ n) • elzakiTransform f v := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [iteratedVolterra_succ, elzakiTransform_volterraIntegral_of_integrableOn hv
      (integrableOn_elzakiIntegrand_iteratedVolterra m hv hf), ih, smul_smul, ← pow_succ']

/-- Elzaki transform of `iteratedVolterra` under $\|f(t)\| \le M \mathrm{e}^{t / k}$ for
$0 < v < k$: $\mathcal{E}[V^n f](v) = v^n \cdot \mathcal{E}[f](v)$. -/
theorem elzakiTransform_iteratedVolterra [CompleteSpace E] (n : ℕ) {f : ℝ → E} {M v k : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hv : 0 < v) (hvk : v < k) (hf_bound : ∀ t > 0, ‖f t‖ ≤ M * Real.exp (t / k)) :
    elzakiTransform (iteratedVolterra n f) v = (v ^ n) • elzakiTransform f v :=
  elzakiTransform_iteratedVolterra_of_integrableOn n hv
    (integrableOn_elzakiIntegrand_of_exp_bound hf_meas hv hvk hf_bound)

end VolterraOperators

section Uniqueness

/-- Lerch uniqueness theorem for the Elzaki transform: continuous $f, g : \mathbb{R} \to \mathbb{R}$
on $(0, \infty)$ that are Elzaki-integrable at $v_0 > 0$ and agree on $(0, v_0]$ agree on
$(0, \infty)$. -/
theorem eqOn_of_elzakiTransform_eq {f g : ℝ → ℝ} {v₀ : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0)) (hv₀ : 0 < v₀)
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-t / v₀) * f t) (Ioi 0))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-t / v₀) * g t) (Ioi 0))
    (heq : ∀ v ∈ Ioc 0 v₀, elzakiTransform f v = elzakiTransform g v) :
    EqOn f g (Ioi 0) := by
  have hs₀ : 0 < 1 / v₀ := one_div_pos.mpr hv₀
  have hker : ∀ h : ℝ → ℝ, (fun t ↦ Real.exp (-((1 / v₀) * t)) * h t) =
      fun t ↦ Real.exp (-t / v₀) * h t := fun h ↦ funext fun t ↦ by
    have harg : -((1 / v₀) * t) = -t / v₀ := by ring
    rw [harg]
  have hf_lap : IntegrableOn (fun t ↦ Real.exp (-((1 / v₀) * t)) * f t) (Ioi 0) :=
    (hker f).symm ▸ hf_int
  have hg_lap : IntegrableOn (fun t ↦ Real.exp (-((1 / v₀) * t)) * g t) (Ioi 0) :=
    (hker g).symm ▸ hg_int
  refine eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_lap hg_lap fun s hs ↦ ?_
  have hs_pos : 0 < s := hs₀.trans_le hs
  have hv_mem : 1 / s ∈ Ioc 0 v₀ := ⟨one_div_pos.mpr hs_pos, (one_div_le hv₀ hs_pos).mp hs⟩
  rw [show (∫ t in Ioi 0, Real.exp (-(s * t)) * f t) = s * elzakiTransform f (1 / s) from
      integral_exp_neg_mul_eq_smul_elzakiTransform f hs_pos.ne',
    show (∫ t in Ioi 0, Real.exp (-(s * t)) * g t) = s * elzakiTransform g (1 / s) from
      integral_exp_neg_mul_eq_smul_elzakiTransform g hs_pos.ne',
    heq (1 / s) hv_mem]

/-- Unique inverse characterization of `volterraIntegral` on $(0, \infty)$ among continuous
functions of exponential order satisfying $\mathcal{E}[h](v) = v\,\mathcal{E}[f](v)$ on
$(0, v_0]$. -/
theorem eqOn_volterraIntegral_of_elzakiTransform_eq {f h : ℝ → ℝ} {v₀ : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (hf_exp : IsExponentialOrder f)
    (hh_cont : ContinuousOn h (Ioi 0)) (hh_exp : IsExponentialOrder h) (hv₀ : 0 < v₀)
    (heq : ∀ v ∈ Ioc 0 v₀, elzakiTransform h v = v * elzakiTransform f v) :
    EqOn h (volterraIntegral f) (Ioi 0) := by
  rcases hf_exp with ⟨Mf, _, kf, hkf, hf_bd⟩
  rcases hh_exp with ⟨Mh, _, kh, hkh, hh_bd⟩
  let v₁ : ℝ := min v₀ (min (kf / 2) (kh / 2))
  have hv₁_pos : 0 < v₁ := lt_min hv₀ (lt_min (half_pos hkf) (half_pos hkh))
  have hv₁_kf : v₁ < kf :=
    (min_le_right v₀ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hkf))
  have hv₁_kh : v₁ < kh :=
    (min_le_right v₀ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hkh))
  have hf_int : IntegrableOn (fun t ↦ Real.exp (-t / v₁) * f t) (Ioi 0) :=
    integrableOn_elzakiIntegrand_of_exp_bound hf_meas hv₁_pos hv₁_kf fun t ht ↦ hf_bd t ht.le
  have hh_int : IntegrableOn (fun t ↦ Real.exp (-t / v₁) * h t) (Ioi 0) :=
    integrableOn_elzakiIntegrand_of_exp_bound (hh_cont.aestronglyMeasurable measurableSet_Ioi)
      hv₁_pos hv₁_kh fun t ht ↦ hh_bd t ht.le
  refine eqOn_of_elzakiTransform_eq hh_cont
    (continuousOn_volterraIntegral_of_elzakiIntegrableOn hf_int) hv₁_pos hh_int
    (integrableOn_elzakiIntegrand_volterraIntegral hv₁_pos hf_int) fun v hv ↦ ?_
  rw [heq v ⟨hv.1, hv.2.trans (min_le_left v₀ _)⟩,
    elzakiTransform_volterraIntegral_of_integrableOn hv.1
      (integrableOn_elzakiIntegrand_of_le hv.1 hv.2 hf_int), smul_eq_mul]

end Uniqueness

section Sharpness

/-- Every real exponential $t \mapsto \mathrm{e}^{a t}$ belongs to `IsTwoSidedElzakiClass`. -/
theorem isTwoSidedElzakiClass_exp (a : ℝ) :
    IsTwoSidedElzakiClass (fun t ↦ Real.exp (a * t)) := by
  have hk : 0 < 1 / (|a| + 1) := by positivity
  have hbound : ∀ t : ℝ, |Real.exp (a * t)| < 2 * Real.exp (|t| / (1 / (|a| + 1))) := fun t ↦ by
    rw [abs_of_pos (Real.exp_pos _), one_div, div_inv_eq_mul]
    have hle : Real.exp (a * t) ≤ Real.exp (|t| * (|a| + 1)) := Real.exp_le_exp.mpr <|
      (le_abs_self (a * t)).trans ((abs_mul a t).le.trans (by nlinarith [abs_nonneg t]))
    linarith [Real.exp_pos (|t| * (|a| + 1))]
  exact ⟨2, two_pos, 1 / (|a| + 1), hk, 1 / (|a| + 1), hk, ⟨fun t _ ↦ hbound t, fun t _ ↦ hbound t⟩⟩

/-- Superexponential separation: $t \mapsto \mathrm{e}^{t^2}$ is not of exponential order. -/
theorem not_isExponentialOrder_exp_sq :
    ¬ IsExponentialOrder (fun t : ℝ ↦ Real.exp (t ^ 2)) := by
  rintro ⟨M, hM, k, _, hbd⟩
  let t : ℝ := max 1 (1 / k + M + 1)
  have ht_one : 1 ≤ t := le_max_left 1 _
  have ht_lin : 1 / k + M + 1 ≤ t := le_max_right 1 _
  have ht_nn : 0 ≤ t := zero_le_one.trans ht_one
  have hM_exp : M ≤ Real.exp M := (by linarith : M ≤ M + 1).trans (Real.add_one_le_exp M)
  have hprod : M * Real.exp (t / k) ≤ Real.exp (M + t / k) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hM_exp (Real.exp_nonneg _)
  have hsq : M + t / k < t ^ 2 := by
    have hmul : (1 / k + M + 1) * t ≤ t * t := mul_le_mul_of_nonneg_right ht_lin ht_nn
    have hdiv : (1 / k) * t = t / k := one_div_mul_eq_div k t
    nlinarith
  have hlt : M * Real.exp (t / k) < ‖Real.exp (t ^ 2)‖ := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hprod.trans_lt (Real.exp_lt_exp.mpr hsq)
  exact not_le_of_gt hlt (hbd t ht_nn)

/-- Boundary divergence of $t \mapsto \mathrm{e}^{a t} \mathrm{e}^{-t / v}$ on $(0, \infty)$ when
$a v = 1$. -/
theorem not_integrableOn_elzakiIntegrand_exp_of_mul_eq_one {a v : ℝ} (hav : a * v = 1) :
    ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (a * t) * Real.exp (-t / v)) (Ioi 0) := by
  have hv_ne : v ≠ 0 := right_ne_zero_of_mul (hav.trans_ne one_ne_zero)
  have hcongr : (fun t : ℝ ↦ Real.exp (a * t) * Real.exp (-t / v)) = fun _ : ℝ ↦ (1 : ℝ) :=
    funext fun t ↦ by
      rw [← Real.exp_add]
      have h0 : a * t + -t / v = 0 := by
        have hmul : a * t * v = t := by calc a * t * v = (a * v) * t := by ring
          _ = t := by rw [hav, one_mul]
        field_simp [hv_ne]
        linarith
      rw [h0, Real.exp_zero]
  rw [hcongr, integrableOn_const_iff]
  simp

/-- Sharpness of the convergence threshold $a v < 1$ in `elzakiTransform_exp`: for $a > 0$ and
$v = 1 / a$, $t \mapsto \mathrm{e}^{a t} \mathrm{e}^{-t / v}$ is not integrable on $(0, \infty)$. -/
theorem not_integrableOn_elzakiIntegrand_exp_at_threshold {a v : ℝ} (ha : 0 < a) (hv : v = 1 / a) :
    ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (a * t) * Real.exp (-t / v)) (Ioi 0) :=
  not_integrableOn_elzakiIntegrand_exp_of_mul_eq_one (by rw [hv]; exact mul_one_div_cancel ha.ne')

end Sharpness

end ElzakiTransform
