module

public import PaperLib.Probability.Malliavin.HermiteIBP
public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiMeasure

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Parisi Flow Operator, Dyadic Convergence, and Weak-$*$ Continuity

Develops the regularity and contraction properties of `parisiStepOp`, proves uniform
exponential dyadic convergence of `parisiDyadicInit β ζ n` to `parisiInit β ζ`, establishes
weak-$*$ continuity of `parisiFunctional β h` on `ParisiMeasure`, step-measure equivalence,
and weight-Lipschitz stability of `parisiVariationalInf`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

section GaussianMomentsAndTilt

lemma abs_parisiTerminal_sub_le (x y : ℝ) :
    |parisiTerminal x - parisiTerminal y| ≤ |x - y| := by
  have hd : ∀ z : ℝ, HasDerivAt parisiTerminal (Real.tanh z) z :=
    hasDerivAt_parisiTerminal
  have hbnd : ∀ z ∈ Set.univ, ‖Real.tanh z‖ ≤ (1 : ℝ) := fun z _ ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have hch := Real.cosh_pos z
    have h1 : |Real.sinh z| < Real.cosh z := by
      simpa [abs_of_pos hch] using
        sq_lt_sq.mp (by linarith [Real.cosh_sq_sub_sinh_sq z] : Real.sinh z ^ 2 < Real.cosh z ^ 2)
    rw [Real.tanh_eq_sinh_div_cosh]
    constructor
    · rw [le_div_iff₀ hch]; linarith [abs_lt.mp h1]
    · rw [div_le_one hch]; linarith [abs_lt.mp h1]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hd z).hasDerivWithinAt) hbnd convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using hmvt

lemma integrable_exp_mul_abs_mul_pow_gaussianReal (c : ℝ) (k : ℕ) :
    Integrable (fun z : ℝ ↦ Real.exp (c * |z|) * |z| ^ k) (gaussianReal 0 1) := by
  have hk : ∀ z : ℝ, |z| ^ k ≤ (Nat.factorial k : ℝ) * Real.exp |z| := fun z ↦ by
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg z) (k + 1)
    have hterm : |z| ^ k / (Nat.factorial k : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), |z| ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ |z| ^ i / (Nat.factorial i : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hkpos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact (div_le_iff₀ hkpos).mp (hterm.trans hsum) |>.trans_eq (mul_comm _ _)
  refine ((integrable_exp_mul_abs_gaussianReal (c + 1)).const_mul
    (Nat.factorial k : ℝ)).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (continuous_abs.pow k)).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Real.exp (c * |z|) * |z| ^ k
      ≤ Real.exp (c * |z|) * ((Nat.factorial k : ℝ) * Real.exp |z|) :=
        mul_le_mul_of_nonneg_left (hk z) (Real.exp_pos _).le
    _ = (Nat.factorial k : ℝ) * Real.exp ((c + 1) * |z|) := by
        rw [← mul_assoc, mul_comm (Real.exp (c * |z|)), mul_assoc, ← Real.exp_add]; ring_nf

/-- Tilted partition function `Z = ∫ exp(α f(x + z √v)) dγ(z)`. -/
noncomputable def parisiTiltZ (α v : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) ∂(gaussianReal 0 1)

lemma parisiTiltZ_def (α v : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    parisiTiltZ α v f x =
      ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) ∂(gaussianReal 0 1) := rfl

/-- Tilted Gaussian expectation `E_~[φ] = Z⁻¹ ∫ exp(α f(x + z √v)) φ(z) dγ(z)`. -/
noncomputable def parisiTiltExpect (α v : ℝ) (f : ℝ → ℝ) (x : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (parisiTiltZ α v f x)⁻¹ *
    ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) * φ z ∂(gaussianReal 0 1)

lemma parisiTiltExpect_def (α v : ℝ) (f : ℝ → ℝ) (x : ℝ) (φ : ℝ → ℝ) :
    parisiTiltExpect α v f x φ = (parisiTiltZ α v f x)⁻¹ *
      ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) * φ z ∂(gaussianReal 0 1) := rfl

/-- Tilted covariance `Cov_~(φ, ψ) = E_~[φ ψ] - E_~[φ] E_~[ψ]`. -/
noncomputable def parisiTiltCov (α v : ℝ) (f : ℝ → ℝ) (x : ℝ) (φ ψ : ℝ → ℝ) : ℝ :=
  parisiTiltExpect α v f x (fun z ↦ φ z * ψ z) -
    parisiTiltExpect α v f x φ * parisiTiltExpect α v f x ψ

lemma parisiTiltCov_def (α v : ℝ) (f : ℝ → ℝ) (x : ℝ) (φ ψ : ℝ → ℝ) :
    parisiTiltCov α v f x φ ψ = parisiTiltExpect α v f x (fun z ↦ φ z * ψ z) -
      parisiTiltExpect α v f x φ * parisiTiltExpect α v f x ψ := rfl

lemma integrable_exp_alpha_step {α v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (α * f (x + z * Real.sqrt v))) (gaussianReal 0 1) := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  refine ((integrable_exp_mul_abs_gaussianReal |α * Real.sqrt v|).const_mul
    (Real.exp (α * f x))).mono'
    ((Real.continuous_exp.comp (continuous_const.mul (hcont.comp
      (continuous_const.add (continuous_id.mul continuous_const))))).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hdiff : |f (x + z * Real.sqrt v) - f x| ≤ |z * Real.sqrt v| := by
    simpa [add_sub_cancel_left] using hf (x + z * Real.sqrt v) x
  have hmul : α * (f (x + z * Real.sqrt v) - f x) ≤ |α * Real.sqrt v| * |z| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc |α| * |f (x + z * Real.sqrt v) - f x|
        ≤ |α| * |z * Real.sqrt v| := mul_le_mul_of_nonneg_left hdiff (abs_nonneg α)
      _ = |α * Real.sqrt v| * |z| := by rw [abs_mul, abs_mul]; ring
  calc Real.exp (α * f (x + z * Real.sqrt v))
      = Real.exp (α * f x + α * (f (x + z * Real.sqrt v) - f x)) := by ring_nf
    _ = Real.exp (α * f x) * Real.exp (α * (f (x + z * Real.sqrt v) - f x)) := Real.exp_add _ _
    _ ≤ Real.exp (α * f x) * Real.exp (|α * Real.sqrt v| * |z|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (Real.exp_pos _).le

lemma integrable_exp_alpha_step_mul_pow {α v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) {φ : ℝ → ℝ}
    (hφm : AEStronglyMeasurable φ (gaussianReal 0 1))
    {C : ℝ} {k : ℕ} (hφb : ∀ z, |φ z| ≤ C * (1 + |z| ^ k)) :
    Integrable (fun z : ℝ ↦ Real.exp (α * f (x + z * Real.sqrt v)) * φ z) (gaussianReal 0 1) := by
  have hdom : Integrable (fun z : ℝ ↦ Real.exp (α * f x) * |C| *
      (Real.exp (|α * Real.sqrt v| * |z|) + Real.exp (|α * Real.sqrt v| * |z|) * |z| ^ k))
      (gaussianReal 0 1) :=
    ((integrable_exp_mul_abs_gaussianReal _).add
      (integrable_exp_mul_abs_mul_pow_gaussianReal _ k)).const_mul _
  refine hdom.mono' ((integrable_exp_alpha_step hf x).aestronglyMeasurable.mul hφm)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hdiff : |f (x + z * Real.sqrt v) - f x| ≤ |z * Real.sqrt v| := by
    simpa [add_sub_cancel_left] using hf (x + z * Real.sqrt v) x
  have hexp : Real.exp (α * f (x + z * Real.sqrt v)) ≤
      Real.exp (α * f x) * Real.exp (|α * Real.sqrt v| * |z|) := by
    have hmul : α * (f (x + z * Real.sqrt v) - f x) ≤ |α * Real.sqrt v| * |z| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc |α| * |f (x + z * Real.sqrt v) - f x|
          ≤ |α| * |z * Real.sqrt v| := mul_le_mul_of_nonneg_left hdiff (abs_nonneg α)
        _ = |α * Real.sqrt v| * |z| := by rw [abs_mul, abs_mul]; ring
    calc Real.exp (α * f (x + z * Real.sqrt v))
        = Real.exp (α * f x) * Real.exp (α * (f (x + z * Real.sqrt v) - f x)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (α * f x) * Real.exp (|α * Real.sqrt v| * |z|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (Real.exp_pos _).le
  have hC : |φ z| ≤ |C| * (1 + |z| ^ k) := (hφb z).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  calc Real.exp (α * f (x + z * Real.sqrt v)) * |φ z|
      ≤ (Real.exp (α * f x) * Real.exp (|α * Real.sqrt v| * |z|)) * (|C| * (1 + |z| ^ k)) :=
        mul_le_mul hexp hC (abs_nonneg _) (by positivity)
    _ = Real.exp (α * f x) * |C| *
        (Real.exp (|α * Real.sqrt v| * |z|) + Real.exp (|α * Real.sqrt v| * |z|) * |z| ^ k) := by
        ring

lemma parisiTiltZ_pos {α v : ℝ} {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) :
    0 < parisiTiltZ α v f x := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  have hint_f : Integrable (fun z : ℝ ↦ α * f (x + z * Real.sqrt v)) (gaussianReal 0 1) := by
    have hdom : Integrable (fun z : ℝ ↦ |α * f x| + |α * Real.sqrt v| * |z|) (gaussianReal 0 1) :=
      (integrable_const _).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _)
    refine hdom.mono' ((continuous_const.mul (hcont.comp (continuous_const.add
      (continuous_id.mul continuous_const)))).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    have hd := hf (x + z * Real.sqrt v) x
    rw [add_sub_cancel_left] at hd
    have h1 : |α * f (x + z * Real.sqrt v) - α * f x| ≤ |α * Real.sqrt v| * |z| := by
      rw [← mul_sub, abs_mul]
      calc |α| * |f (x + z * Real.sqrt v) - f x| ≤ |α| * |z * Real.sqrt v| :=
            mul_le_mul_of_nonneg_left hd (abs_nonneg α)
        _ = |α * Real.sqrt v| * |z| := by rw [abs_mul, abs_mul]; ring
    linarith [abs_sub_abs_le_abs_sub (α * f (x + z * Real.sqrt v)) (α * f x)]
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) hint_f (integrable_exp_alpha_step hf x)
  exact (Real.exp_pos _).trans_le hj

@[simp] lemma parisiTiltExpect_const {α v : ℝ} {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    (x c : ℝ) : parisiTiltExpect α v f x (fun _ ↦ c) = c := by
  rw [parisiTiltExpect_def, integral_mul_const, ← parisiTiltZ_def,
    inv_mul_cancel_left₀ (parisiTiltZ_pos hf x).ne']

@[simp] lemma parisiTiltExpect_zero_alpha (v : ℝ) (f : ℝ → ℝ) (x : ℝ) (φ : ℝ → ℝ) :
    parisiTiltExpect 0 v f x φ = ∫ z, φ z ∂(gaussianReal 0 1) := by
  simp [parisiTiltExpect_def, parisiTiltZ_def, probReal_univ]

lemma parisiStepOp_eq_log_tiltZ {α : ℝ} (hα : 0 < α) (v : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    parisiStepOp α v f x = α⁻¹ * Real.log (parisiTiltZ α v f x) := by
  simp [parisiStepOp_def, hα, parisiLogMoment_def, parisiTiltZ_def]

private lemma integral_abs_gaussianReal_le_one :
    ∫ z : ℝ, |z| ∂(gaussianReal 0 1) ≤ 1 := by
  have hsq : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hvar : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [integral_id_gaussianReal] using hvar
  have hsq_int : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  have hint_sq : Integrable (fun z : ℝ ↦ (1 + z ^ 2) / 2) (gaussianReal 0 1) :=
    ((integrable_const (1 : ℝ)).add hsq_int).div_const 2
  have hle : ∫ z : ℝ, |z| ∂(gaussianReal 0 1) ≤
      ∫ z : ℝ, (1 + z ^ 2) / 2 ∂(gaussianReal 0 1) :=
    integral_mono (TauCeti.Probability.integrable_abs_gaussianReal 0 1) hint_sq fun z ↦ by
      nlinarith [sq_nonneg (|z| - 1), sq_abs z]
  have hrhs : ∫ z : ℝ, (1 + z ^ 2) / 2 ∂(gaussianReal 0 1) = 1 := by
    rw [integral_div, integral_add (integrable_const 1) hsq_int,
      integral_const, probReal_univ, one_smul, hsq]; norm_num
  exact hle.trans_eq hrhs

lemma parisiTiltZ_ge_exp_sub {α v V : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (_hv : 0 ≤ v) (hvV : v ≤ V)
    {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) :
    Real.exp (α * f x - Real.sqrt V) ≤ parisiTiltZ α v f x := by
  have hpt (z : ℝ) : Real.exp (α * f x - Real.sqrt V * |z|) ≤
      Real.exp (α * f (x + z * Real.sqrt v)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiff : |f (x + z * Real.sqrt v) - f x| ≤ |z * Real.sqrt v| := by
      simpa [add_sub_cancel_left] using hf (x + z * Real.sqrt v) x
    have h1 : - (α * (f (x + z * Real.sqrt v) - f x)) ≤ Real.sqrt V * |z| := by
      calc -(α * (f (x + z * Real.sqrt v) - f x))
          ≤ |α * (f (x + z * Real.sqrt v) - f x)| := neg_le_abs _
        _ = α * |f (x + z * Real.sqrt v) - f x| := by rw [abs_mul, abs_of_nonneg hα]
        _ ≤ 1 * (|z| * Real.sqrt v) := by
            gcongr; simpa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] using hdiff
        _ ≤ Real.sqrt V * |z| := by
            rw [one_mul, mul_comm]; gcongr
    linarith
  have hj : Real.exp (α * f x - Real.sqrt V * ∫ z : ℝ, |z| ∂(gaussianReal 0 1)) ≤
      ∫ z : ℝ, Real.exp (α * f x - Real.sqrt V * |z|) ∂(gaussianReal 0 1) := by
    have hint1 : Integrable (fun z : ℝ ↦ α * f x - Real.sqrt V * |z|) (gaussianReal 0 1) :=
      (integrable_const _).sub ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _)
    have hint2 : Integrable (fun z : ℝ ↦ Real.exp (α * f x - Real.sqrt V * |z|))
        (gaussianReal 0 1) := by
      simpa [sub_eq_add_neg, Real.exp_add, ← neg_mul] using
        (integrable_exp_mul_abs_gaussianReal (-Real.sqrt V)).const_mul (Real.exp (α * f x))
    have hres := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) hint1 hint2
    rw [integral_sub (integrable_const _)
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hres
    exact hres
  have hint_exp : Integrable (fun z : ℝ ↦ Real.exp (α * f x - Real.sqrt V * |z|))
      (gaussianReal 0 1) := by
    simpa [sub_eq_add_neg, Real.exp_add, ← neg_mul] using
      (integrable_exp_mul_abs_gaussianReal (-Real.sqrt V)).const_mul (Real.exp (α * f x))
  have hmono := integral_mono hint_exp (integrable_exp_alpha_step hf x) hpt
  have hle : α * f x - Real.sqrt V ≤ α * f x - Real.sqrt V * ∫ z : ℝ, |z| ∂(gaussianReal 0 1) := by
    nlinarith [Real.sqrt_nonneg V, integral_abs_gaussianReal_le_one]
  exact (Real.exp_le_exp.mpr hle).trans (hj.trans hmono)

lemma abs_parisiTiltExpect_le {α v V : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hv : 0 ≤ v) (hvV : v ≤ V)
    {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ)
    {φ : ℝ → ℝ} {C : ℝ} {k : ℕ} (hφm : AEStronglyMeasurable φ (gaussianReal 0 1))
    (hφb : ∀ z, |φ z| ≤ C * (1 + |z| ^ k)) :
    |parisiTiltExpect α v f x φ| ≤
      Real.exp (Real.sqrt V) *
        ∫ z : ℝ, Real.exp (Real.sqrt V * |z|) * (|C| * (1 + |z| ^ k)) ∂(gaussianReal 0 1) := by
  have hzpos := parisiTiltZ_pos (α := α) (v := v) hf x
  have hnum : |∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) * φ z ∂(gaussianReal 0 1)| ≤
      Real.exp (α * f x) *
        ∫ z : ℝ, Real.exp (Real.sqrt V * |z|) * (|C| * (1 + |z| ^ k)) ∂(gaussianReal 0 1) := by
    refine abs_integral_le_integral_abs.trans ?_
    have hint1 := (integrable_exp_alpha_step_mul_pow (α := α) (v := v) hf x hφm hφb).abs
    have hint2 : Integrable (fun z : ℝ ↦
        Real.exp (α * f x) * (Real.exp (Real.sqrt V * |z|) * (|C| * (1 + |z| ^ k))))
        (gaussianReal 0 1) :=
      ((((integrable_exp_mul_abs_gaussianReal (Real.sqrt V)).add
        (integrable_exp_mul_abs_mul_pow_gaussianReal (Real.sqrt V) k)).const_mul |C|).congr
          (ae_of_all _ fun z ↦ by simp only [Pi.add_apply]; ring)).const_mul (Real.exp (α * f x))
    rw [← integral_const_mul]
    refine integral_mono hint1 hint2 fun z ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdiff : |f (x + z * Real.sqrt v) - f x| ≤ |z * Real.sqrt v| := by
      simpa [add_sub_cancel_left] using hf (x + z * Real.sqrt v) x
    have hexp : Real.exp (α * f (x + z * Real.sqrt v)) ≤
        Real.exp (α * f x) * Real.exp (Real.sqrt V * |z|) := by
      have hmul : α * (f (x + z * Real.sqrt v) - f x) ≤ Real.sqrt V * |z| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_nonneg hα]
        calc α * |f (x + z * Real.sqrt v) - f x|
            ≤ 1 * (|z| * Real.sqrt v) := by
              gcongr; simpa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] using hdiff
          _ ≤ Real.sqrt V * |z| := by rw [one_mul, mul_comm]; gcongr
      calc Real.exp (α * f (x + z * Real.sqrt v))
          = Real.exp (α * f x) * Real.exp (α * (f (x + z * Real.sqrt v) - f x)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (α * f x) * Real.exp (Real.sqrt V * |z|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (Real.exp_pos _).le
    have hC : |φ z| ≤ |C| * (1 + |z| ^ k) :=
      (hφb z).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    calc Real.exp (α * f (x + z * Real.sqrt v)) * |φ z|
        ≤ (Real.exp (α * f x) * Real.exp (Real.sqrt V * |z|)) * (|C| * (1 + |z| ^ k)) :=
          mul_le_mul hexp hC (abs_nonneg _) (by positivity)
      _ = Real.exp (α * f x) * (Real.exp (Real.sqrt V * |z|) * (|C| * (1 + |z| ^ k))) := by ring
  have hden : (parisiTiltZ α v f x)⁻¹ ≤ Real.exp (Real.sqrt V - α * f x) := by
    rw [inv_le_iff_one_le_mul₀ hzpos]
    have hlow := parisiTiltZ_ge_exp_sub hα hα1 hv hvV hf x
    calc (1 : ℝ) = Real.exp (Real.sqrt V - α * f x) * Real.exp (α * f x - Real.sqrt V) := by
          rw [← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp (Real.sqrt V - α * f x) * parisiTiltZ α v f x :=
          mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  rw [parisiTiltExpect, abs_mul, abs_of_pos (inv_pos.mpr hzpos)]
  calc (parisiTiltZ α v f x)⁻¹ *
        |∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) * φ z ∂(gaussianReal 0 1)|
      ≤ Real.exp (Real.sqrt V - α * f x) * (Real.exp (α * f x) *
          ∫ z : ℝ, Real.exp (Real.sqrt V * |z|) * (|C| * (1 + |z| ^ k)) ∂(gaussianReal 0 1)) :=
        mul_le_mul hden hnum (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (Real.sqrt V) *
          ∫ z : ℝ, Real.exp (Real.sqrt V * |z|) * (|C| * (1 + |z| ^ k)) ∂(gaussianReal 0 1) := by
        rw [← mul_assoc, ← Real.exp_add, show Real.sqrt V - α * f x + α * f x = Real.sqrt V by ring]

lemma parisiTiltCov_symm_integral {α v : ℝ} {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    (x : ℝ) {φ ψ : ℝ → ℝ} (hφm : AEStronglyMeasurable φ (gaussianReal 0 1))
    (hψm : AEStronglyMeasurable ψ (gaussianReal 0 1))
    {C₁ C₂ : ℝ} {k₁ k₂ : ℕ} (hφb : ∀ z, |φ z| ≤ C₁ * (1 + |z| ^ k₁))
    (hψb : ∀ z, |ψ z| ≤ C₂ * (1 + |z| ^ k₂)) :
    parisiTiltCov α v f x φ ψ =
      (1 / 2 : ℝ) * (parisiTiltZ α v f x)⁻¹ ^ 2 *
        ∫ p : ℝ × ℝ, Real.exp (α * f (x + p.1 * Real.sqrt v)) *
          Real.exp (α * f (x + p.2 * Real.sqrt v)) * (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let Z := parisiTiltZ α v f x
  let w : ℝ → ℝ := fun z ↦ Real.exp (α * f (x + z * Real.sqrt v))
  have hint_w : Integrable w γ := integrable_exp_alpha_step hf x
  have hint_φ : Integrable (fun z ↦ w z * φ z) γ :=
    integrable_exp_alpha_step_mul_pow hf x hφm hφb
  have hint_ψ : Integrable (fun z ↦ w z * ψ z) γ :=
    integrable_exp_alpha_step_mul_pow hf x hψm hψb
  have hint_φψ : Integrable (fun z ↦ w z * (φ z * ψ z)) γ := by
    have hbm : AEStronglyMeasurable (fun z ↦ φ z * ψ z) γ := hφm.mul hψm
    have hbb : ∀ z, |φ z * ψ z| ≤ (|C₁| * |C₂| * 4) * (1 + |z| ^ (k₁ + k₂)) := fun z ↦ by
      rw [abs_mul]
      have h1 : |φ z| ≤ |C₁| * (1 + |z| ^ k₁) :=
        (hφb z).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
      have h2 : |ψ z| ≤ |C₂| * (1 + |z| ^ k₂) :=
        (hψb z).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
      have hpow : (1 + |z| ^ k₁) * (1 + |z| ^ k₂) ≤ 4 * (1 + |z| ^ (k₁ + k₂)) := by
        rcases le_or_gt (|z|) 1 with hz | hz
        · have hk1 : |z| ^ k₁ ≤ 1 := pow_le_one₀ (abs_nonneg z) hz
          have hk2 : |z| ^ k₂ ≤ 1 := pow_le_one₀ (abs_nonneg z) hz
          calc (1 + |z| ^ k₁) * (1 + |z| ^ k₂) ≤ 2 * 2 := by gcongr <;> linarith
            _ = 4 := by ring
            _ ≤ 4 * (1 + |z| ^ (k₁ + k₂)) := by linarith [pow_nonneg (abs_nonneg z) (k₁ + k₂)]
        · have hk1 : |z| ^ k₁ ≤ |z| ^ (k₁ + k₂) :=
            pow_le_pow_right₀ hz.le (Nat.le_add_right k₁ k₂)
          have hk2 : |z| ^ k₂ ≤ |z| ^ (k₁ + k₂) :=
            pow_le_pow_right₀ hz.le (Nat.le_add_left k₂ k₁)
          have h1p : (1 : ℝ) ≤ |z| ^ (k₁ + k₂) := one_le_pow₀ hz.le
          have h12 : (1 + |z| ^ k₁) * (1 + |z| ^ k₂) =
              1 + |z| ^ k₁ + |z| ^ k₂ + |z| ^ k₁ * |z| ^ k₂ := by ring
          rw [← pow_add] at h12
          nlinarith [pow_nonneg (abs_nonneg z) (k₁ + k₂)]
      calc |φ z| * |ψ z| ≤ (|C₁| * (1 + |z| ^ k₁)) * (|C₂| * (1 + |z| ^ k₂)) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = |C₁| * |C₂| * ((1 + |z| ^ k₁) * (1 + |z| ^ k₂)) := by ring
        _ ≤ |C₁| * |C₂| * (4 * (1 + |z| ^ (k₁ + k₂))) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = |C₁| * |C₂| * 4 * (1 + |z| ^ (k₁ + k₂)) := by ring
    exact integrable_exp_alpha_step_mul_pow hf x hbm hbb
  have h1 : (∫ p : ℝ × ℝ, w p.1 * w p.2 * (φ p.1 * ψ p.1) ∂(γ.prod γ)) =
      (∫ z, w z * (φ z * ψ z) ∂γ) * Z := by
    have heq : (fun p : ℝ × ℝ ↦ w p.1 * w p.2 * (φ p.1 * ψ p.1)) =
        fun p ↦ (w p.1 * (φ p.1 * ψ p.1)) * w p.2 := by ext p; ring
    rw [heq, integral_prod_mul (μ := γ) (ν := γ) (fun z ↦ w z * (φ z * ψ z)) w]
    rfl
  have h2 : (∫ p : ℝ × ℝ, w p.1 * w p.2 * (φ p.2 * ψ p.2) ∂(γ.prod γ)) =
      Z * (∫ z, w z * (φ z * ψ z) ∂γ) := by
    have heq : (fun p : ℝ × ℝ ↦ w p.1 * w p.2 * (φ p.2 * ψ p.2)) =
        fun p ↦ w p.1 * (w p.2 * (φ p.2 * ψ p.2)) := by ext p; ring
    rw [heq, integral_prod_mul (μ := γ) (ν := γ) w (fun z ↦ w z * (φ z * ψ z))]
    rfl
  have h3 : (∫ p : ℝ × ℝ, w p.1 * w p.2 * (φ p.1 * ψ p.2) ∂(γ.prod γ)) =
      (∫ z, w z * φ z ∂γ) * (∫ z, w z * ψ z ∂γ) := by
    have heq : (fun p : ℝ × ℝ ↦ w p.1 * w p.2 * (φ p.1 * ψ p.2)) =
        fun p ↦ (w p.1 * φ p.1) * (w p.2 * ψ p.2) := by ext p; ring
    rw [heq, integral_prod_mul (μ := γ) (ν := γ) (fun z ↦ w z * φ z) (fun z ↦ w z * ψ z)]
  have h4 : (∫ p : ℝ × ℝ, w p.1 * w p.2 * (φ p.2 * ψ p.1) ∂(γ.prod γ)) =
      (∫ z, w z * ψ z ∂γ) * (∫ z, w z * φ z ∂γ) := by
    have heq : (fun p : ℝ × ℝ ↦ w p.1 * w p.2 * (φ p.2 * ψ p.1)) =
        fun p ↦ (w p.1 * ψ p.1) * (w p.2 * φ p.2) := by ext p; ring
    rw [heq, integral_prod_mul (μ := γ) (ν := γ) (fun z ↦ w z * ψ z) (fun z ↦ w z * φ z)]
  let f1 : ℝ × ℝ → ℝ := fun p ↦ w p.1 * w p.2 * (φ p.1 * ψ p.1)
  let f2 : ℝ × ℝ → ℝ := fun p ↦ w p.1 * w p.2 * (φ p.2 * ψ p.2)
  let g1 : ℝ × ℝ → ℝ := fun p ↦ w p.1 * w p.2 * (φ p.1 * ψ p.2)
  let g2 : ℝ × ℝ → ℝ := fun p ↦ w p.1 * w p.2 * (φ p.2 * ψ p.1)
  have hi1 : Integrable f1 (γ.prod γ) :=
    (hint_φψ.mul_prod hint_w).congr (ae_of_all _ fun p ↦ by dsimp only [f1]; ring)
  have hi2 : Integrable f2 (γ.prod γ) :=
    (hint_w.mul_prod hint_φψ).congr (ae_of_all _ fun p ↦ by dsimp only [f2]; ring)
  have hi3 : Integrable g1 (γ.prod γ) :=
    (hint_φ.mul_prod hint_ψ).congr (ae_of_all _ fun p ↦ by dsimp only [g1]; ring)
  have hi4 : Integrable g2 (γ.prod γ) :=
    (hint_ψ.mul_prod hint_φ).congr (ae_of_all _ fun p ↦ by dsimp only [g2]; ring)
  have hexp : (fun p : ℝ × ℝ ↦ w p.1 * w p.2 * (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2)) =
      fun p ↦ (f1 p + f2 p) - (g1 p + g2 p) := by
    ext p; dsimp only [f1, f2, g1, g2]; ring
  have hint_prod : (∫ p : ℝ × ℝ, w p.1 * w p.2 * (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2) ∂(γ.prod γ)) =
      2 * (Z * ∫ z, w z * (φ z * ψ z) ∂γ) -
        2 * ((∫ z, w z * φ z ∂γ) * (∫ z, w z * ψ z ∂γ)) := by
    rw [hexp, integral_sub (f := fun p ↦ f1 p + f2 p) (g := fun p ↦ g1 p + g2 p)
        (hi1.add hi2) (hi3.add hi4),
      integral_add (f := f1) (g := f2) hi1 hi2, integral_add (f := g1) (g := g2) hi3 hi4,
      h1, h2, h3, h4]; ring
  rw [parisiTiltCov, parisiTiltExpect, parisiTiltExpect, parisiTiltExpect]
  dsimp only [Z, w, γ] at hint_prod ⊢
  rw [hint_prod]
  have halg (a b c d : ℝ) (ha : a ≠ 0) :
      a⁻¹ * b - (a⁻¹ * c) * (a⁻¹ * d) = (1 / 2 : ℝ) * a⁻¹ ^ 2 * (2 * (a * b) - 2 * (c * d)) := by
    field_simp
  exact halg _ _ _ _ (parisiTiltZ_pos hf x).ne'

/-- Exponential Gaussian moment bound constant for tilted expectations. -/
noncomputable def parisiMomConst (V : ℝ) (k : ℕ) : ℝ :=
  Real.exp (Real.sqrt V) *
    ∫ z : ℝ, Real.exp (Real.sqrt V * |z|) * (1 + |z| ^ k) ∂(gaussianReal 0 1)

lemma parisiMomConst_def (V : ℝ) (k : ℕ) :
    parisiMomConst V k = Real.exp (Real.sqrt V) *
      ∫ z : ℝ, Real.exp (Real.sqrt V * |z|) * (1 + |z| ^ k) ∂(gaussianReal 0 1) := rfl

lemma parisiMomConst_nonneg (V : ℝ) (k : ℕ) : 0 ≤ parisiMomConst V k := by
  refine mul_nonneg (Real.exp_pos _).le (integral_nonneg fun z ↦ by positivity)

lemma abs_parisiTiltCov_le_of_lip {α v V : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hv : 0 ≤ v) (hvV : v ≤ V)
    {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ)
    {φ ψ : ℝ → ℝ} (hφm : AEStronglyMeasurable φ (gaussianReal 0 1))
    (hψm : AEStronglyMeasurable ψ (gaussianReal 0 1))
    {C₁ C₂ : ℝ} {k₁ k₂ : ℕ} (hφb : ∀ z, |φ z| ≤ C₁ * (1 + |z| ^ k₁))
    (hψb : ∀ z, |ψ z| ≤ C₂ * (1 + |z| ^ k₂))
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hφlip : ∀ z₁ z₂, |φ z₁ - φ z₂| ≤ L₁ * Real.sqrt v * |z₁ - z₂|)
    (hψlip : ∀ z₁ z₂, |ψ z₁ - ψ z₂| ≤ L₂ * Real.sqrt v * |z₁ - z₂|) :
    |parisiTiltCov α v f x φ ψ| ≤
      2 * (parisiMomConst V 2 + parisiMomConst V 0 * parisiMomConst V 2) * L₁ * L₂ * v := by
  let γ : Measure ℝ := gaussianReal 0 1
  rw [parisiTiltCov_symm_integral hf x hφm hψm hφb hψb]
  have hzpos := parisiTiltZ_pos (α := α) (v := v) hf x
  have hden : (parisiTiltZ α v f x)⁻¹ ≤ Real.exp (Real.sqrt V - α * f x) := by
    rw [inv_le_iff_one_le_mul₀ hzpos]
    have hlow := parisiTiltZ_ge_exp_sub hα hα1 hv hvV hf x
    calc (1 : ℝ) = Real.exp (Real.sqrt V - α * f x) * Real.exp (α * f x - Real.sqrt V) := by
          rw [← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp (Real.sqrt V - α * f x) * parisiTiltZ α v f x :=
          mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  let w₀ : ℝ → ℝ := fun z ↦ Real.exp (Real.sqrt V * |z|)
  have hwi : Integrable w₀ γ := integrable_exp_mul_abs_gaussianReal (Real.sqrt V)
  have hw2i : Integrable (fun z ↦ w₀ z * |z| ^ 2) γ :=
    integrable_exp_mul_abs_mul_pow_gaussianReal (Real.sqrt V) 2
  have hlip_prod (p : ℝ × ℝ) :
      |φ p.1 - φ p.2| * |ψ p.1 - ψ p.2| ≤
        (L₁ * L₂ * v) * (2 * (|p.1| ^ 2 + |p.2| ^ 2)) := by
    have h1 := hφlip p.1 p.2
    have h2 := hψlip p.1 p.2
    have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hsq : |p.1 - p.2| ^ 2 ≤ 2 * (|p.1| ^ 2 + |p.2| ^ 2) := by
      have ha : |p.1 - p.2| ≤ |p.1| + |p.2| := abs_sub _ _
      have hs : |p.1 - p.2| ^ 2 ≤ (|p.1| + |p.2|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) ha 2
      nlinarith [sq_nonneg (|p.1| - |p.2|)]
    calc |φ p.1 - φ p.2| * |ψ p.1 - ψ p.2|
        ≤ (L₁ * Real.sqrt v * |p.1 - p.2|) * (L₂ * Real.sqrt v * |p.1 - p.2|) := hmul
      _ = L₁ * L₂ * (Real.sqrt v * Real.sqrt v) * |p.1 - p.2| ^ 2 := by ring
      _ = L₁ * L₂ * v * |p.1 - p.2| ^ 2 := by rw [Real.mul_self_sqrt hv]
      _ ≤ (L₁ * L₂ * v) * (2 * (|p.1| ^ 2 + |p.2| ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  let dom : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (2 * (α * f x)) * (2 * L₁ * L₂ * v) *
      ((w₀ p.1 * |p.1| ^ 2) * w₀ p.2 + w₀ p.1 * (w₀ p.2 * |p.2| ^ 2))
  have hdom_int : Integrable dom (γ.prod γ) :=
    ((hw2i.mul_prod hwi).add (hwi.mul_prod hw2i)).const_mul _
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (α * f (x + p.1 * Real.sqrt v)) *
        Real.exp (α * f (x + p.2 * Real.sqrt v)) * (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2))
      (γ.prod γ) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        Real.exp (α * f (x + p.1 * Real.sqrt v)) *
          Real.exp (α * f (x + p.2 * Real.sqrt v)) * (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2))
        (γ.prod γ) :=
      ((((integrable_exp_alpha_step hf x).aestronglyMeasurable.comp_fst).mul
        ((integrable_exp_alpha_step hf x).aestronglyMeasurable.comp_snd)).mul
        (hφm.comp_fst.sub hφm.comp_snd)).mul (hψm.comp_fst.sub hψm.comp_snd)
    refine hdom_int.mono' hm (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hexp (z : ℝ) : Real.exp (α * f (x + z * Real.sqrt v)) ≤
        Real.exp (α * f x) * w₀ z := by
      have hdiff : |f (x + z * Real.sqrt v) - f x| ≤ |z * Real.sqrt v| := by
        simpa [add_sub_cancel_left] using hf (x + z * Real.sqrt v) x
      have hmul : α * (f (x + z * Real.sqrt v) - f x) ≤ Real.sqrt V * |z| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_nonneg hα]
        calc α * |f (x + z * Real.sqrt v) - f x|
            ≤ 1 * (|z| * Real.sqrt v) := by
              gcongr; simpa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] using hdiff
          _ ≤ Real.sqrt V * |z| := by rw [one_mul, mul_comm]; gcongr
      calc Real.exp (α * f (x + z * Real.sqrt v))
          = Real.exp (α * f x) * Real.exp (α * (f (x + z * Real.sqrt v) - f x)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (α * f x) * w₀ z :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (Real.exp_pos _).le
    have hp12 : Real.exp (α * f (x + p.1 * Real.sqrt v)) *
        Real.exp (α * f (x + p.2 * Real.sqrt v)) ≤
        Real.exp (2 * (α * f x)) * (w₀ p.1 * w₀ p.2) := by
      calc _ ≤ (Real.exp (α * f x) * w₀ p.1) * (Real.exp (α * f x) * w₀ p.2) :=
            mul_le_mul (hexp p.1) (hexp p.2) (Real.exp_pos _).le (by positivity)
        _ = Real.exp (2 * (α * f x)) * (w₀ p.1 * w₀ p.2) := by
            rw [show 2 * (α * f x) = α * f x + α * f x by ring, Real.exp_add]; ring
    calc Real.exp (α * f (x + p.1 * Real.sqrt v)) *
          Real.exp (α * f (x + p.2 * Real.sqrt v)) * |φ p.1 - φ p.2| * |ψ p.1 - ψ p.2|
        = (Real.exp (α * f (x + p.1 * Real.sqrt v)) *
            Real.exp (α * f (x + p.2 * Real.sqrt v))) *
          (|φ p.1 - φ p.2| * |ψ p.1 - ψ p.2|) := by ring
      _ ≤ (Real.exp (2 * (α * f x)) * (w₀ p.1 * w₀ p.2)) *
          ((L₁ * L₂ * v) * (2 * (|p.1| ^ 2 + |p.2| ^ 2))) :=
          mul_le_mul hp12 (hlip_prod p) (by positivity) (by positivity)
      _ = dom p := by dsimp only [dom]; ring
  have habs_int := abs_integral_le_integral_abs.trans
    (integral_mono hint_prod.abs hdom_int fun p ↦ ?_)
  swap
  · rw [abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hexp (z : ℝ) : Real.exp (α * f (x + z * Real.sqrt v)) ≤
        Real.exp (α * f x) * w₀ z := by
      have hdiff : |f (x + z * Real.sqrt v) - f x| ≤ |z * Real.sqrt v| := by
        simpa [add_sub_cancel_left] using hf (x + z * Real.sqrt v) x
      have hmul : α * (f (x + z * Real.sqrt v) - f x) ≤ Real.sqrt V * |z| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_nonneg hα]
        calc α * |f (x + z * Real.sqrt v) - f x|
            ≤ 1 * (|z| * Real.sqrt v) := by
              gcongr; simpa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] using hdiff
          _ ≤ Real.sqrt V * |z| := by rw [one_mul, mul_comm]; gcongr
      calc Real.exp (α * f (x + z * Real.sqrt v))
          = Real.exp (α * f x) * Real.exp (α * (f (x + z * Real.sqrt v) - f x)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (α * f x) * w₀ z :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (Real.exp_pos _).le
    have hp12 : Real.exp (α * f (x + p.1 * Real.sqrt v)) *
        Real.exp (α * f (x + p.2 * Real.sqrt v)) ≤
        Real.exp (2 * (α * f x)) * (w₀ p.1 * w₀ p.2) := by
      calc _ ≤ (Real.exp (α * f x) * w₀ p.1) * (Real.exp (α * f x) * w₀ p.2) :=
            mul_le_mul (hexp p.1) (hexp p.2) (Real.exp_pos _).le (by positivity)
        _ = Real.exp (2 * (α * f x)) * (w₀ p.1 * w₀ p.2) := by
            rw [show 2 * (α * f x) = α * f x + α * f x by ring, Real.exp_add]; ring
    calc Real.exp (α * f (x + p.1 * Real.sqrt v)) *
          Real.exp (α * f (x + p.2 * Real.sqrt v)) * |φ p.1 - φ p.2| * |ψ p.1 - ψ p.2|
        = (Real.exp (α * f (x + p.1 * Real.sqrt v)) *
            Real.exp (α * f (x + p.2 * Real.sqrt v))) *
          (|φ p.1 - φ p.2| * |ψ p.1 - ψ p.2|) := by ring
      _ ≤ (Real.exp (2 * (α * f x)) * (w₀ p.1 * w₀ p.2)) *
          ((L₁ * L₂ * v) * (2 * (|p.1| ^ 2 + |p.2| ^ 2))) :=
          mul_le_mul hp12 (hlip_prod p) (by positivity) (by positivity)
      _ = dom p := by dsimp only [dom]; ring
  have hdom_eval : ∫ p : ℝ × ℝ, dom p ∂(γ.prod γ) =
      Real.exp (2 * (α * f x)) * (4 * L₁ * L₂ * v) *
        ((∫ z, w₀ z * |z| ^ 2 ∂γ) * ∫ z, w₀ z ∂γ) := by
    simp only [dom, integral_const_mul]
    rw [integral_add (hw2i.mul_prod hwi) (hwi.mul_prod hw2i),
      integral_prod_mul (μ := γ) (ν := γ) (fun z ↦ w₀ z * |z| ^ 2) w₀,
      integral_prod_mul (μ := γ) (ν := γ) w₀ (fun z ↦ w₀ z * |z| ^ 2)]
    ring
  rw [hdom_eval] at habs_int
  have hden2 : (parisiTiltZ α v f x)⁻¹ ^ 2 ≤ Real.exp (2 * Real.sqrt V - 2 * (α * f x)) := by
    calc (parisiTiltZ α v f x)⁻¹ ^ 2 ≤ (Real.exp (Real.sqrt V - α * f x)) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hzpos.le) hden 2
      _ = Real.exp (2 * Real.sqrt V - 2 * (α * f x)) := by
          rw [sq, ← Real.exp_add]; ring_nf
  have hI2 : ∫ z, w₀ z * |z| ^ 2 ∂γ ≤
      ∫ z, Real.exp (Real.sqrt V * |z|) * (1 + |z| ^ 2) ∂γ :=
    integral_mono hw2i
      (((integrable_exp_mul_abs_gaussianReal _).add
        (integrable_exp_mul_abs_mul_pow_gaussianReal _ 2)).congr
        (ae_of_all _ fun z ↦ by simp only [Pi.add_apply]; ring))
      fun z ↦ mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hI0 : ∫ z, w₀ z ∂γ ≤
      ∫ z, Real.exp (Real.sqrt V * |z|) * (1 + |z| ^ 0) ∂γ :=
    integral_mono hwi
      (((integrable_exp_mul_abs_gaussianReal _).const_mul 2).congr
        (ae_of_all _ fun z ↦ by dsimp only; simp; ring))
      fun z ↦ by dsimp only; linarith [Real.exp_pos (Real.sqrt V * |z|)]
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (sq_nonneg _)]
  calc (1 / 2 : ℝ) * (parisiTiltZ α v f x)⁻¹ ^ 2 *
        |∫ p : ℝ × ℝ, Real.exp (α * f (x + p.1 * Real.sqrt v)) *
          Real.exp (α * f (x + p.2 * Real.sqrt v)) * (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2)
          ∂(γ.prod γ)|
      ≤ (1 / 2 : ℝ) * Real.exp (2 * Real.sqrt V - 2 * (α * f x)) *
          (Real.exp (2 * (α * f x)) * (4 * L₁ * L₂ * v) *
            ((∫ z, w₀ z * |z| ^ 2 ∂γ) * ∫ z, w₀ z ∂γ)) := by gcongr
    _ = 2 * L₁ * L₂ * v *
          ((Real.exp (Real.sqrt V) * ∫ z, w₀ z * |z| ^ 2 ∂γ) *
            (Real.exp (Real.sqrt V) * ∫ z, w₀ z ∂γ)) := by
          have hexp_eq : Real.exp (2 * Real.sqrt V - 2 * (α * f x)) * Real.exp (2 * (α * f x)) =
              Real.exp (Real.sqrt V) * Real.exp (Real.sqrt V) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          calc (1 / 2 : ℝ) * Real.exp (2 * Real.sqrt V - 2 * (α * f x)) *
                (Real.exp (2 * (α * f x)) * (4 * L₁ * L₂ * v) *
                  ((∫ z, w₀ z * |z| ^ 2 ∂γ) * ∫ z, w₀ z ∂γ))
              = 2 * L₁ * L₂ * v *
                  ((Real.exp (2 * Real.sqrt V - 2 * (α * f x)) * Real.exp (2 * (α * f x))) *
                    ((∫ z, w₀ z * |z| ^ 2 ∂γ) * ∫ z, w₀ z ∂γ)) := by ring
            _ = _ := by rw [hexp_eq]; ring
    _ ≤ 2 * L₁ * L₂ * v * (parisiMomConst V 2 * parisiMomConst V 0) := by
          unfold parisiMomConst; gcongr
    _ ≤ 2 * (parisiMomConst V 2 + parisiMomConst V 0 * parisiMomConst V 2) * L₁ * L₂ * v := by
          have hnn : 0 ≤ 2 * L₁ * L₂ * v * parisiMomConst V 2 :=
            mul_nonneg (by positivity) (parisiMomConst_nonneg V 2)
          linarith

end GaussianMomentsAndTilt

section ParisiStepRegularity

/-- Regularity invariant preserved by `parisiStepOp`: `C³`, `|f'| ≤ 1`,
`0 ≤ f'' ≤ 1 - (f')^2`, and `|f'''| ≤ M`. -/
structure HasParisiBounds (M : ℝ) (f : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 3 f
  abs_deriv_le_one : ∀ x, |deriv f x| ≤ 1
  deriv2_nonneg : ∀ x, 0 ≤ deriv (deriv f) x
  deriv2_le_one_sub_sq : ∀ x, deriv (deriv f) x ≤ 1 - (deriv f x) ^ 2
  abs_deriv3_le : ∀ x, |deriv (deriv (deriv f)) x| ≤ M

lemma HasParisiBounds.lipschitz_one {M : ℝ} {f : ℝ → ℝ} (hf : HasParisiBounds M f) (x y : ℝ) :
    |f x - f y| ≤ |x - y| := by
  have hd : ∀ z ∈ Set.univ, HasDerivWithinAt f (deriv f z) Set.univ z := fun z _ ↦
    (hf.contDiff.differentiable (by decide) z).hasDerivAt.hasDerivWithinAt
  have hb : ∀ z ∈ Set.univ, ‖deriv f z‖ ≤ (1 : ℝ) := fun z _ ↦ by
    rw [Real.norm_eq_abs]; exact hf.abs_deriv_le_one z
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ (mem_univ y) (mem_univ x)

lemma HasParisiBounds.deriv_lipschitz_one {M : ℝ} {f : ℝ → ℝ} (hf : HasParisiBounds M f) (x y : ℝ) :
    |deriv f x - deriv f y| ≤ |x - y| := by
  have hc2 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff |>.2.2
  have hd : ∀ z ∈ Set.univ, HasDerivWithinAt (deriv f) (deriv (deriv f) z) Set.univ z :=
    fun z _ ↦ (hc2.differentiable (by decide) z).hasDerivAt.hasDerivWithinAt
  have hb : ∀ z ∈ Set.univ, ‖deriv (deriv f) z‖ ≤ (1 : ℝ) := fun z _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.deriv2_nonneg z)]
    linarith [hf.deriv2_le_one_sub_sq z, sq_nonneg (deriv f z)]
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ (mem_univ y) (mem_univ x)

lemma HasParisiBounds.deriv2_lipschitz {M : ℝ} {f : ℝ → ℝ} (hf : HasParisiBounds M f) (_hM : 0 ≤ M)
    (x y : ℝ) : |deriv (deriv f) x - deriv (deriv f) y| ≤ M * |x - y| := by
  have hc2 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff |>.2.2
  have hc1 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv (n := 1)).mp hc2 |>.2.2
  have hd : ∀ z ∈ Set.univ, HasDerivWithinAt (deriv (deriv f)) (deriv (deriv (deriv f)) z)
      Set.univ z := fun z _ ↦ (hc1.differentiable (by decide) z).hasDerivAt.hasDerivWithinAt
  have hb : ∀ z ∈ Set.univ, ‖deriv (deriv (deriv f)) z‖ ≤ M := fun z _ ↦ by
    rw [Real.norm_eq_abs]; exact hf.abs_deriv3_le z
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ (mem_univ y) (mem_univ x)

lemma hasParisiBounds_parisiTerminal : HasParisiBounds 2 parisiTerminal := by
  have hcd : ContDiff ℝ 3 parisiTerminal := by
    have h1 : ContDiff ℝ 3 (fun x : ℝ ↦ 2 * Real.cosh x) :=
      contDiff_const.mul Real.contDiff_cosh
    exact h1.log fun x ↦ (by positivity : 2 * Real.cosh x ≠ 0)
  have hd1 : deriv parisiTerminal = Real.tanh := funext fun x ↦ (hasDerivAt_parisiTerminal x).deriv
  have hd2_at (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
    have hdiv : HasDerivAt (fun y ↦ Real.sinh y / Real.cosh y) (1 - Real.tanh x ^ 2) x := by
      convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      field_simp [(Real.cosh_pos x).ne']
    exact hdiv.congr_of_eventuallyEq (Eventually.of_forall Real.tanh_eq_sinh_div_cosh)
  have hd2 : deriv (deriv parisiTerminal) = fun x ↦ 1 - Real.tanh x ^ 2 := by
    rw [hd1]; exact funext fun x ↦ (hd2_at x).deriv
  have hd3_at (x : ℝ) : HasDerivAt (fun y ↦ 1 - Real.tanh y ^ 2)
      (-2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub ((hd2_at x).pow 2)
    exact h.congr_deriv (by ring)
  have hd3 : deriv (deriv (deriv parisiTerminal)) =
      fun x ↦ -2 * Real.tanh x * (1 - Real.tanh x ^ 2) := by
    rw [hd2]; exact funext fun x ↦ (hd3_at x).deriv
  have htanh (x : ℝ) : |Real.tanh x| ≤ 1 := by
    rw [abs_le]
    have hch := Real.cosh_pos x
    have h1 : |Real.sinh x| < Real.cosh x := by
      simpa [abs_of_pos hch] using
        sq_lt_sq.mp (by linarith [Real.cosh_sq_sub_sinh_sq x] : Real.sinh x ^ 2 < Real.cosh x ^ 2)
    rw [Real.tanh_eq_sinh_div_cosh]
    exact ⟨(le_div_iff₀ hch).mpr (by linarith [abs_lt.mp h1]),
      (div_le_one hch).mpr (by linarith [abs_lt.mp h1])⟩
  refine ⟨hcd, ?_, ?_, ?_, ?_⟩
  · intro x; rw [hd1]; exact htanh x
  · intro x; rw [hd2]; dsimp only
    have hsq : Real.tanh x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (htanh x)
    linarith
  · intro x; rw [hd2, hd1]
  · intro x; rw [hd3]; dsimp only
    have h1 : |Real.tanh x| ≤ 1 := htanh x
    have hsq : Real.tanh x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr h1
    have h2 : 0 ≤ 1 - Real.tanh x ^ 2 := by linarith
    have h3 : 1 - Real.tanh x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.tanh x)]
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg h2]
    calc 2 * |Real.tanh x| * (1 - Real.tanh x ^ 2) ≤ 2 * 1 * 1 := by gcongr
      _ = 2 := by ring

lemma parisiStepOp_mono {α v : ℝ} (hα : 0 ≤ α) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ∀ a b, |f₁ a - f₁ b| ≤ |a - b|) (hf₂ : ∀ a b, |f₂ a - f₂ b| ≤ |a - b|)
    (hle : ∀ y, f₁ y ≤ f₂ y) (x : ℝ) :
    parisiStepOp α v f₁ x ≤ parisiStepOp α v f₂ x := by
  have hint (f : ℝ → ℝ) (hf : ∀ a b, |f a - f b| ≤ |a - b|) (y : ℝ) :
      Integrable (fun z ↦ f (y + z * Real.sqrt v)) (gaussianReal 0 1) := by
    have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
      Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
    refine ((integrable_const (|f y|)).add
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt v))).mono'
      (hcont.comp (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    have hd := hf (y + z * Real.sqrt v) y
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
    simp only [Pi.add_apply]
    linarith [abs_sub_abs_le_abs_sub (f (y + z * Real.sqrt v)) (f y)]
  rcases hα.eq_or_lt with rfl | hαpos
  · simp only [parisiStepOp_zero_left]
    exact integral_mono (hint f₁ hf₁ x) (hint f₂ hf₂ x) fun z ↦ hle _
  · simp only [parisiStepOp_def, hαpos, ↓reduceIte]
    exact parisiLogMoment_mono_ae hαpos (ae_of_all _ fun z ↦ hle _)
      (integrable_exp_alpha_step hf₁ x) (integrable_exp_alpha_step hf₂ x)

lemma abs_parisiStepOp_sub_leGen {α v : ℝ} (hα : 0 ≤ α) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ∀ a b, |f₁ a - f₁ b| ≤ |a - b|) (hf₂ : ∀ a b, |f₂ a - f₂ b| ≤ |a - b|)
    {C : ℝ} (hC : ∀ y, |f₁ y - f₂ y| ≤ C) (x : ℝ) :
    |parisiStepOp α v f₁ x - parisiStepOp α v f₂ x| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  have h12 : ∀ a b, |(f₂ a + C) - (f₂ b + C)| ≤ |a - b| := fun a b ↦ by
    simpa [add_sub_add_right_eq_sub] using hf₂ a b
  have h21 : ∀ a b, |(f₁ a + C) - (f₁ b + C)| ≤ |a - b| := fun a b ↦ by
    simpa [add_sub_add_right_eq_sub] using hf₁ a b
  have hadd (f : ℝ → ℝ) (hf : ∀ a b, |f a - f b| ≤ |a - b|) :
      parisiStepOp α v (fun y ↦ f y + C) x = parisiStepOp α v f x + C := by
    rcases hα.eq_or_lt with rfl | hαpos
    · have hint : Integrable (fun z ↦ f (x + z * Real.sqrt v)) (gaussianReal 0 1) := by
        have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
          Metric.continuousAt_iff.mpr fun ε hε ↦
            ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
        refine ((integrable_const (|f x|)).add
          ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt v))).mono'
          ((hcont.comp (continuous_const.add
            (continuous_id.mul continuous_const))).aestronglyMeasurable)
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs]
        have hd := hf (x + z * Real.sqrt v) x
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
        simp only [Pi.add_apply]
        linarith [abs_sub_abs_le_abs_sub (f (x + z * Real.sqrt v)) (f x)]
      simp only [parisiStepOp_zero_left]
      rw [integral_add hint (integrable_const C), integral_const, probReal_univ, one_smul]
    · simp only [parisiStepOp_def, hαpos, ↓reduceIte]
      exact parisiLogMoment_add_const hαpos.ne' (integrable_exp_alpha_step hf x) C
  have hu : parisiStepOp α v f₁ x ≤ parisiStepOp α v f₂ x + C := by
    rw [← hadd f₂ hf₂]
    exact parisiStepOp_mono hα hf₁ h12 (fun y ↦ by linarith [(abs_le.mp (hC y)).2]) x
  have hl : parisiStepOp α v f₂ x ≤ parisiStepOp α v f₁ x + C := by
    rw [← hadd f₁ hf₁]
    exact parisiStepOp_mono hα hf₂ h21 (fun y ↦ by linarith [(abs_le.mp (hC y)).1]) x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma parisiStepOp_lipschitz_one {α v : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x y : ℝ) :
    |parisiStepOp α v f x - parisiStepOp α v f y| ≤ |x - y| := by
  have hf_shift : ∀ a b, |f (a + (x - y)) - f (b + (x - y))| ≤ |a - b| := fun a b ↦ by
    simpa [add_sub_add_right_eq_sub] using hf (a + (x - y)) (b + (x - y))
  have hshift : parisiStepOp α v f x = parisiStepOp α v (fun u ↦ f (u + (x - y))) y := by
    by_cases hαpos : 0 < α <;>
      simp only [parisiStepOp_def, hαpos, ↓reduceIte] <;>
      congr 1 <;> ext z <;> ring_nf
  rw [hshift]
  exact abs_parisiStepOp_sub_leGen hα hf_shift hf (fun u ↦ by
    simpa [add_sub_cancel_left] using hf (u + (x - y)) u) y

lemma parisiStepOp_semigroupGen {α v₁ v₂ : ℝ} (hα : 0 ≤ α) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) :
    parisiStepOp α v₁ (parisiStepOp α v₂ f) x = parisiStepOp α (v₁ + v₂) f x := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hm12 : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)
      (γ.prod γ) :=
    ((measurable_fst.mul_const _).add (measurable_snd.mul_const _)).aemeasurable
  have hm_single : AEMeasurable (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂)) γ :=
    (measurable_id.mul_const _).aemeasurable
  have hmap_law : (γ.prod γ).map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂) =
      γ.map (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂)) := by
    refine Measure.ext_of_charFun <| funext fun t ↦ ?_
    have hL : charFun ((γ.prod γ).map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) t =
        ∫ p : ℝ × ℝ, Complex.exp (((t * Real.sqrt v₁ * p.1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((t * Real.sqrt v₂ * p.2 : ℝ) : ℂ) * Complex.I) ∂(γ.prod γ) := by
      rw [charFun_apply_real, integral_map hm12 (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hmul : (∫ p : ℝ × ℝ, Complex.exp (((t * Real.sqrt v₁ * p.1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((t * Real.sqrt v₂ * p.2 : ℝ) : ℂ) * Complex.I) ∂(γ.prod γ)) =
        (∫ z : ℝ, Complex.exp (((t * Real.sqrt v₁ * z : ℝ) : ℂ) * Complex.I) ∂γ) *
          ∫ z : ℝ, Complex.exp (((t * Real.sqrt v₂ * z : ℝ) : ℂ) * Complex.I) ∂γ :=
      integral_prod_mul (f := fun z : ℝ ↦ Complex.exp (((t * Real.sqrt v₁ * z : ℝ) : ℂ) *
            Complex.I))
        (g := fun z : ℝ ↦ Complex.exp (((t * Real.sqrt v₂ * z : ℝ) : ℂ) * Complex.I))
    have hcf (c : ℝ) : (∫ z : ℝ, Complex.exp (((t * c * z : ℝ) : ℂ) * Complex.I) ∂γ) =
        Complex.exp (-((t * c : ℝ) : ℂ) ^ 2 / 2) := by
      have h1 : charFun γ (t * c) =
          ∫ z : ℝ, Complex.exp (((t * c * z : ℝ) : ℂ) * Complex.I) ∂γ := by
        rw [charFun_apply_real]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        push_cast; ring_nf
      rw [← h1, charFun_gaussianReal]
      simp [sq]; ring_nf
    have hR : charFun (γ.map (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂))) t =
        Complex.exp (-((t * Real.sqrt (v₁ + v₂) : ℝ) : ℂ) ^ 2 / 2) := by
      rw [charFun_apply_real, integral_map hm_single (by fun_prop), ← hcf (Real.sqrt (v₁ + v₂))]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only; push_cast; ring_nf
    rw [hL, hmul, hcf (Real.sqrt v₁), hcf (Real.sqrt v₂), hR, ← Complex.exp_add]
    congr 1
    simp only [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hv₁, Real.sq_sqrt hv₂,
      Real.sq_sqrt (add_nonneg hv₁ hv₂)]
    push_cast; ring
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  rcases hα.eq_or_lt with rfl | hαpos
  · simp only [parisiStepOp_zero_left]
    have hint12 : Integrable (fun p : ℝ × ℝ ↦ f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂))
        (γ.prod γ) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ |f x| + Real.sqrt v₁ * |p.1| + Real.sqrt v₂ * |p.2|)
          (γ.prod γ) :=
        ((integrable_const _).add
          (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _).comp_fst γ)).add
          ((((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _).comp_snd γ))
      refine hdom.mono' (hcont.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      have hd := hf (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂) x
      rw [show x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂ - x =
          p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂ by ring] at hd
      have htri : |p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂| ≤
          Real.sqrt v₁ * |p.1| + Real.sqrt v₂ * |p.2| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (Real.sqrt_nonneg _)]; ring
      linarith [abs_sub_abs_le_abs_sub (f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) (f x)]
    have hprod_eq : (∫ z₁, (∫ z₂, f ((x + z₁ * Real.sqrt v₁) + z₂ * Real.sqrt v₂) ∂γ) ∂γ) =
        ∫ p : ℝ × ℝ, f (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) ∂(γ.prod γ) := by
      rw [← integral_prod _ hint12]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [add_assoc])
    have hmap_eq : (∫ p : ℝ × ℝ, f (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) ∂(γ.prod γ)) =
        ∫ z, f (x + z * Real.sqrt (v₁ + v₂)) ∂γ := by
      have haesm : AEStronglyMeasurable (fun u : ℝ ↦ f (x + u))
          ((γ.prod γ).map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) :=
        (hcont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      have hL1 := integral_map hm12 haesm
      have hL2 := integral_map hm_single (hmap_law ▸ haesm)
      rw [← hL1, hmap_law, hL2]
    exact hprod_eq.trans hmap_eq
  · rw [parisiStepOp_eq_log_tiltZ hαpos, parisiStepOp_eq_log_tiltZ hαpos]
    congr 1; apply congrArg Real.log
    have hinner (y : ℝ) : Real.exp (α * parisiStepOp α v₂ f y) = parisiTiltZ α v₂ f y := by
      rw [parisiStepOp_eq_log_tiltZ hαpos, mul_inv_cancel_left₀ hαpos.ne',
        Real.exp_log (parisiTiltZ_pos hf y)]
    simp only [parisiTiltZ, hinner]
    have hint12 : Integrable (fun p : ℝ × ℝ ↦
        Real.exp (α * f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂))) (γ.prod γ) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ Real.exp (α * f x) *
          Real.exp (|α * Real.sqrt v₁| * |p.1|) * Real.exp (|α * Real.sqrt v₂| * |p.2|))
          (γ.prod γ) :=
        ((integrable_exp_mul_abs_gaussianReal _).const_mul _).mul_prod
          (integrable_exp_mul_abs_gaussianReal _)
      refine hdom.mono' ((Real.continuous_exp.comp (continuous_const.mul
        (hcont.comp (by fun_prop)))).aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hd := hf (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂) x
      rw [show x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂ - x =
          p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂ by ring] at hd
      have hmul : α * (f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂) - f x) ≤
          |α * Real.sqrt v₁| * |p.1| + |α * Real.sqrt v₂| * |p.2| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        calc |α| * |f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂) - f x|
            ≤ |α| * (|p.1 * Real.sqrt v₁| + |p.2 * Real.sqrt v₂|) :=
              mul_le_mul_of_nonneg_left (hd.trans (abs_add_le _ _)) (abs_nonneg α)
          _ = |α * Real.sqrt v₁| * |p.1| + |α * Real.sqrt v₂| * |p.2| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul]; ring
      calc Real.exp (α * f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂))
          = Real.exp (α * f x) *
              Real.exp (α * (f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂) - f x)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (α * f x) *
              Real.exp (|α * Real.sqrt v₁| * |p.1| + |α * Real.sqrt v₂| * |p.2|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (Real.exp_pos _).le
        _ = Real.exp (α * f x) * Real.exp (|α * Real.sqrt v₁| * |p.1|) *
              Real.exp (|α * Real.sqrt v₂| * |p.2|) := by rw [Real.exp_add, mul_assoc]
    have hprod_eq : (∫ z₁, (∫ z₂, Real.exp (α * f ((x + z₁ * Real.sqrt v₁) + z₂ * Real.sqrt v₂))
        ∂γ) ∂γ) =
        ∫ p : ℝ × ℝ, Real.exp (α * f (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)))
          ∂(γ.prod γ) := by
      rw [← integral_prod _ hint12]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [add_assoc])
    have hmap_eq : (∫ p : ℝ × ℝ, Real.exp (α * f (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)))
        ∂(γ.prod γ)) =
        ∫ z, Real.exp (α * f (x + z * Real.sqrt (v₁ + v₂))) ∂γ := by
      have haesm : AEStronglyMeasurable (fun u : ℝ ↦ Real.exp (α * f (x + u)))
          ((γ.prod γ).map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) :=
        (Real.continuous_exp.comp (continuous_const.mul
          (hcont.comp (continuous_const.add continuous_id)))).aestronglyMeasurable
      have hL1 := integral_map hm12 haesm
      have hL2 := integral_map hm_single (hmap_law ▸ haesm)
      rw [← hL1, hmap_law, hL2]
    exact hprod_eq.trans hmap_eq

end ParisiStepRegularity

end ProbabilityTheory
