module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.MellinTransform

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Schwartz Functions on `(0, ∞)` with Exponential Decay and Mellin Vertical Decay

This module develops the theory of smooth functions `φ : ℝ → ℂ` on `(0, ∞)` whose logarithmic
pullback `x ↦ φ (Real.exp x)` is `C^∞` on `ℝ` and has all derivatives decaying faster than
`Real.exp (-A * |x|)` for every `A : ℝ`.

## Main declarations

- `MeasureTheory.HasLogExpDecay`: predicate asserting that `x ↦ φ (Real.exp x)` is `C^∞` on `ℝ`
  and every iterated derivative decays faster than `Real.exp (-A * |x|)` for all `A : ℝ`.
- `MeasureTheory.HasLogExpDecay.toSchwartzMap`: embeds any function satisfying `HasLogExpDecay`
  into Mathlib's Schwartz space `𝓢(ℝ, ℂ)` via its logarithmic pullback.
- `MeasureTheory.HasLogExpDecay.integrable_norm_iteratedDeriv_mul_exp`,
  `MeasureTheory.HasLogExpDecay.integrable_iteratedDeriv_mul_cexp`: Lebesgue integrability of
  exponentially weighted iterated derivatives of `x ↦ φ (Real.exp x)`.
- `MeasureTheory.hasLogExpDecay_zero`, `MeasureTheory.HasLogExpDecay.add`,
  `MeasureTheory.HasLogExpDecay.sub`, `MeasureTheory.HasLogExpDecay.neg`,
  `MeasureTheory.HasLogExpDecay.const_mul`, `MeasureTheory.HasLogExpDecay.comp_inv`,
  `MeasureTheory.HasLogExpDecay.cpow_mul`, `MeasureTheory.HasLogExpDecay.zpow_mul`,
  `MeasureTheory.hasLogExpDecay_of_contDiff_hasCompactSupport`: algebraic, inversion, complex
  power, and compact-support closure properties.
- `MeasureTheory.mellin_eq_integral_comp_exp`, `MeasureTheory.HasLogExpDecay.mellinConvergent`,
  `MeasureTheory.integral_norm_comp_exp_mul_exp_eq_Ioi`,
  `MeasureTheory.HasLogExpDecay.norm_mellin_le_integral_exp`: exponential change of variables,
  global Mellin convergence, and uniform strip bounds.
- `MeasureTheory.HasLogExpDecay.differentiable_mellin`,
  `MeasureTheory.HasLogExpDecay.analyticOnNhd_mellin`: entireness of `mellin φ`.
- `MeasureTheory.HasLogExpDecay.mellin_eq_neg_one_pow_div_pow_mul_integral_iteratedDeriv`:
  iterated integration by parts in the logarithmic variable.
- `MeasureTheory.expDecayConst`,
  `MeasureTheory.HasLogExpDecay.norm_mellin_le_expDecayConst_div_norm_pow`,
  `MeasureTheory.HasLogExpDecay.norm_mellin_le_expDecayConst_div_sq_add_sq_rpow`,
  `MeasureTheory.HasLogExpDecay.norm_mellin_le_expDecayConst_div_abs_pow`,
  `MeasureTheory.HasLogExpDecay.norm_mellin_le_expDecayConst_mul_abs_zpow`: rapid vertical decay
  of `mellin φ` on closed vertical strips `a ≤ Re s ≤ b`.
- `MeasureTheory.expDecayConstRight`,
  `MeasureTheory.iteratedDeriv_comp_exp_eq_zero_of_nonpos`,
  `MeasureTheory.HasLogExpDecay.norm_mellin_le_integral_exp_right`,
  `MeasureTheory.HasLogExpDecay.norm_mellin_le_expDecayConstRight_div_norm_pow`,
  `MeasureTheory.HasLogExpDecay.norm_mellin_le_expDecayConstRight_div_abs_pow`: half-plane
  sharpening for functions supported on `(1, ∞)`.
- `MeasureTheory.hasLogExpDecay_gaussian_log`, `MeasureTheory.mellin_gaussian_log_zero`,
  `MeasureTheory.mellin_gaussian_log_zero_ne_zero`,
  `MeasureTheory.exists_hasLogExpDecay_support_Ioi_one`: concrete non-vacuity witnesses.
-/

public section

open Filter Asymptotics Set Real Complex SchwartzMap
open scoped Topology ContDiff

namespace MeasureTheory

/-! ### Definition and core API for `HasLogExpDecay` -/

section Defs

/-- A function `φ : ℝ → ℂ` is a Schwartz function on `(0, ∞)` with exponential decay
if its logarithmic pullback `x ↦ φ (Real.exp x)` is `C^∞` on `ℝ` and every derivative
`∂_x^k (φ (exp x))` decays faster than `exp (-A * |x|)` for every `A : ℝ`. -/
def HasLogExpDecay (φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ φ (Real.exp x)) ∧
    ∀ (k : ℕ) (A : ℝ), ∃ C : ℝ, ∀ x : ℝ,
      ‖iteratedDeriv k (fun u : ℝ ↦ φ (Real.exp u)) x‖ * Real.exp (A * |x|) ≤ C

/-- Definitional unfolding of `MeasureTheory.HasLogExpDecay`. -/
theorem hasLogExpDecay_def (φ : ℝ → ℂ) :
    HasLogExpDecay φ =
      (ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ φ (Real.exp x)) ∧
        ∀ (k : ℕ) (A : ℝ), ∃ C : ℝ, ∀ x : ℝ,
          ‖iteratedDeriv k (fun u : ℝ ↦ φ (Real.exp u)) x‖ * Real.exp (A * |x|) ≤ C) := by
  rfl

/-- Logical characterization of `MeasureTheory.HasLogExpDecay`. -/
@[simp, grind =]
theorem hasLogExpDecay_iff (φ : ℝ → ℂ) :
    HasLogExpDecay φ ↔
      ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ φ (Real.exp x)) ∧
        ∀ (k : ℕ) (A : ℝ), ∃ C : ℝ, ∀ x : ℝ,
          ‖iteratedDeriv k (fun u : ℝ ↦ φ (Real.exp u)) x‖ * Real.exp (A * |x|) ≤ C := by
  rfl

/-- The logarithmic pullback `x ↦ φ (Real.exp x)` of a function with `HasLogExpDecay` is `C^∞`. -/
theorem HasLogExpDecay.contDiff_comp_exp {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ φ (Real.exp x)) :=
  hφ.1

/-- Uniform exponential decay bound on the `k`-th iterated derivative of the logarithmic
pullback. -/
theorem HasLogExpDecay.exists_bound_iteratedDeriv_mul_exp {φ : ℝ → ℂ}
    (hφ : HasLogExpDecay φ) (k : ℕ) (A : ℝ) :
    ∃ C : ℝ, ∀ x : ℝ,
      ‖iteratedDeriv k (fun u : ℝ ↦ φ (Real.exp u)) x‖ * Real.exp (A * |x|) ≤ C :=
  hφ.2 k A

/-- Embed the logarithmic pullback `x ↦ φ (Real.exp x)` of a function satisfying `HasLogExpDecay`
into the Schwartz space `𝓢(ℝ, ℂ)`. -/
noncomputable def HasLogExpDecay.toSchwartzMap {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ) :
    𝓢(ℝ, ℂ) where
  toFun := fun x : ℝ ↦ φ (Real.exp x)
  smooth' := hφ.contDiff_comp_exp
  decay' k n := by
    obtain ⟨C, hC⟩ := hφ.exists_bound_iteratedDeriv_mul_exp n 1
    refine ⟨(k.factorial : ℝ) * max C 0, fun x ↦ ?_⟩
    rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hpow : |x| ^ k ≤ (k.factorial : ℝ) * Real.exp |x| := by
      have h := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) k
      have hk : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      rwa [div_le_iff₀ hk, mul_comm] at h
    calc
      |x| ^ k * ‖iteratedDeriv n (fun u : ℝ ↦ φ (Real.exp u)) x‖
        ≤ (k.factorial : ℝ) * Real.exp |x| *
            ‖iteratedDeriv n (fun u : ℝ ↦ φ (Real.exp u)) x‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (k.factorial : ℝ) * (‖iteratedDeriv n (fun u : ℝ ↦ φ (Real.exp u)) x‖ *
            Real.exp (1 * |x|)) := by ring_nf
      _ ≤ (k.factorial : ℝ) * max C 0 :=
          mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left C 0)) (by positivity)

/-- Pointwise evaluation of `HasLogExpDecay.toSchwartzMap`. -/
@[simp]
theorem HasLogExpDecay.toSchwartzMap_apply {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ) (x : ℝ) :
    hφ.toSchwartzMap x = φ (Real.exp x) := by
  rfl

end Defs

/-! ### Exponentially weighted integrability -/

section Integrability

private lemma integrable_exp_neg_abs :
    Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume := by
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm,
    integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_neg_Ioi 0
    have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp x) (Iio (0 : ℝ)) := by
      have h := hpos.comp_neg
      simpa only [Function.comp_def, neg_neg, Set.neg_Ioi, neg_zero] using h
    have hIic : IntegrableOn (fun x : ℝ ↦ Real.exp x) (Iic (0 : ℝ)) :=
      (integrableOn_Iic_iff_integrableOn_Iio).mpr hneg
    refine hIic.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos hx, neg_neg]
  · refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hx]

/-- Every exponentially weighted iterated derivative norm `‖∂_x^N (φ (exp x))‖ * exp (B * |x|)` is
Lebesgue integrable on `ℝ`. -/
theorem HasLogExpDecay.integrable_norm_iteratedDeriv_mul_exp {φ : ℝ → ℂ}
    (hφ : HasLogExpDecay φ) (N : ℕ) (B : ℝ) :
    Integrable (fun x : ℝ ↦
      ‖iteratedDeriv N (fun u : ℝ ↦ φ (Real.exp u)) x‖ * Real.exp (B * |x|)) := by
  obtain ⟨C, hC⟩ := hφ.exists_bound_iteratedDeriv_mul_exp N (B + 1)
  have hcont : Continuous (iteratedDeriv N (fun u : ℝ ↦ φ (Real.exp u))) :=
    hφ.contDiff_comp_exp.continuous_iteratedDeriv N (mod_cast le_top)
  refine (integrable_exp_neg_abs.const_mul C).mono' ?_ (.of_forall fun x ↦ ?_)
  · exact (hcont.norm.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    have hexp : Real.exp (B * |x|) = Real.exp ((B + 1) * |x|) * Real.exp (-|x|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.exp_pos _).le

/-- For every `N : ℕ` and `s : ℂ`, `x ↦ ∂_x^N (φ (exp x)) * exp (s * x)` is Lebesgue integrable
on `ℝ`. -/
theorem HasLogExpDecay.integrable_iteratedDeriv_mul_cexp {φ : ℝ → ℂ}
    (hφ : HasLogExpDecay φ) (N : ℕ) (s : ℂ) :
    Integrable (fun x : ℝ ↦
      iteratedDeriv N (fun u : ℝ ↦ φ (Real.exp u)) x * Complex.exp (s * (x : ℂ))) := by
  have hcont : Continuous (iteratedDeriv N (fun u : ℝ ↦ φ (Real.exp u))) :=
    hφ.contDiff_comp_exp.continuous_iteratedDeriv N (mod_cast le_top)
  refine (hφ.integrable_norm_iteratedDeriv_mul_exp N |s.re|).mono' ?_ (.of_forall fun x ↦ ?_)
  · exact (hcont.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    calc
      s.re * x ≤ |s.re * x| := le_abs_self _
      _ = |s.re| * |x| := abs_mul _ _

end Integrability

/-! ### Algebraic, symmetry, power-weight, and compact-support closure -/

section Closure

/-- The zero function satisfies `HasLogExpDecay`. -/
theorem hasLogExpDecay_zero : HasLogExpDecay (0 : ℝ → ℂ) := by
  refine ⟨contDiff_const, fun k A ↦ ⟨0, fun x ↦ ?_⟩⟩
  have hz : (fun u : ℝ ↦ (0 : ℝ → ℂ) (Real.exp u)) = (0 : ℝ → ℂ) := rfl
  rw [hz, iteratedDeriv_const_zero, norm_zero, zero_mul]

/-- `HasLogExpDecay` is closed under pointwise addition. -/
theorem HasLogExpDecay.add {φ ψ : ℝ → ℂ} (hφ : HasLogExpDecay φ) (hψ : HasLogExpDecay ψ) :
    HasLogExpDecay (φ + ψ) := by
  refine ⟨hφ.contDiff_comp_exp.add hψ.contDiff_comp_exp, fun k A ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := hφ.exists_bound_iteratedDeriv_mul_exp k A
  obtain ⟨C₂, hC₂⟩ := hψ.exists_bound_iteratedDeriv_mul_exp k A
  refine ⟨C₁ + C₂, fun x ↦ ?_⟩
  have hdiff₁ : ContDiffAt ℝ k (fun u : ℝ ↦ φ (Real.exp u)) x :=
    (hφ.contDiff_comp_exp.of_le (mod_cast le_top)).contDiffAt
  have hdiff₂ : ContDiffAt ℝ k (fun u : ℝ ↦ ψ (Real.exp u)) x :=
    (hψ.contDiff_comp_exp.of_le (mod_cast le_top)).contDiffAt
  have hadd : iteratedDeriv k (fun u : ℝ ↦ (φ + ψ) (Real.exp u)) x =
      iteratedDeriv k (fun u : ℝ ↦ φ (Real.exp u)) x +
        iteratedDeriv k (fun u : ℝ ↦ ψ (Real.exp u)) x := by
    simpa [Pi.add_apply] using iteratedDeriv_fun_add hdiff₁ hdiff₂
  rw [hadd]
  calc
    ‖iteratedDeriv k (fun u : ℝ ↦ φ (Real.exp u)) x +
        iteratedDeriv k (fun u : ℝ ↦ ψ (Real.exp u)) x‖ * Real.exp (A * |x|)
      ≤ (‖iteratedDeriv k (fun u : ℝ ↦ φ (Real.exp u)) x‖ +
          ‖iteratedDeriv k (fun u : ℝ ↦ ψ (Real.exp u)) x‖) * Real.exp (A * |x|) :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
    _ = ‖iteratedDeriv k (fun u : ℝ ↦ φ (Real.exp u)) x‖ * Real.exp (A * |x|) +
          ‖iteratedDeriv k (fun u : ℝ ↦ ψ (Real.exp u)) x‖ * Real.exp (A * |x|) := add_mul _ _ _
    _ ≤ C₁ + C₂ := add_le_add (hC₁ x) (hC₂ x)

/-- `HasLogExpDecay` is closed under pointwise negation. -/
theorem HasLogExpDecay.neg {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ) :
    HasLogExpDecay (-φ) := by
  refine ⟨hφ.contDiff_comp_exp.neg, fun k A ↦ ?_⟩
  obtain ⟨C, hC⟩ := hφ.exists_bound_iteratedDeriv_mul_exp k A
  refine ⟨C, fun x ↦ ?_⟩
  have hneg : iteratedDeriv k (fun u : ℝ ↦ (-φ) (Real.exp u)) x =
      -iteratedDeriv k (fun u : ℝ ↦ φ (Real.exp u)) x := by
    simp [Pi.neg_apply]
  rw [hneg, norm_neg]
  exact hC x

/-- `HasLogExpDecay` is closed under pointwise subtraction. -/
theorem HasLogExpDecay.sub {φ ψ : ℝ → ℂ} (hφ : HasLogExpDecay φ) (hψ : HasLogExpDecay ψ) :
    HasLogExpDecay (φ - ψ) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- `HasLogExpDecay` is closed under multiplication by a complex constant. -/
theorem HasLogExpDecay.const_mul {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ) (c : ℂ) :
    HasLogExpDecay (fun t ↦ c * φ t) := by
  refine ⟨contDiff_const.mul hφ.contDiff_comp_exp, fun k A ↦ ?_⟩
  obtain ⟨C, hC⟩ := hφ.exists_bound_iteratedDeriv_mul_exp k A
  refine ⟨‖c‖ * max C 0, fun x ↦ ?_⟩
  rw [iteratedDeriv_const_mul_field, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left C 0)) (norm_nonneg c)

/-- `HasLogExpDecay` is invariant under multiplicative inversion `t ↦ t⁻¹`. -/
theorem HasLogExpDecay.comp_inv {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ) :
    HasLogExpDecay (fun t ↦ φ t⁻¹) := by
  have heq : (fun x : ℝ ↦ φ (Real.exp x)⁻¹) = fun x : ℝ ↦ φ (Real.exp (-x)) := by
    ext x
    rw [Real.exp_neg]
  rw [hasLogExpDecay_iff, heq]
  refine ⟨hφ.contDiff_comp_exp.comp contDiff_neg, fun k A ↦ ?_⟩
  obtain ⟨C, hC⟩ := hφ.exists_bound_iteratedDeriv_mul_exp k A
  refine ⟨C, fun x ↦ ?_⟩
  rw [iteratedDeriv_comp_neg k (fun u : ℝ ↦ φ (Real.exp u)) x, norm_smul, Real.norm_eq_abs,
    abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simpa only [abs_neg] using hC (-x)

private lemma ofReal_exp_cpow (a : ℂ) (x : ℝ) :
    ((Real.exp x : ℝ) : ℂ) ^ a = Complex.exp (a * (x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, mul_comm]

private lemma hasDerivAt_cexp_mul_ofReal (a : ℂ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (a * (u : ℂ))) (a * Complex.exp (a * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ a * (u : ℂ)) a x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a
  simpa only [mul_comm (Complex.exp _)] using h1.cexp

private lemma iteratedDeriv_cexp_mul_ofReal (a : ℂ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ Complex.exp (a * (u : ℂ))) x =
      a ^ n * Complex.exp (a * (x : ℂ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun u : ℝ ↦ Complex.exp (a * (u : ℂ))) =
        fun u : ℝ ↦ a ^ n * Complex.exp (a * (u : ℂ)) := funext ih
    rw [hfun, ((hasDerivAt_cexp_mul_ofReal a x).const_mul (a ^ n)).deriv]
    ring

private lemma contDiff_cexp_mul_ofReal (a : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ Complex.exp (a * (u : ℂ))) :=
  ((Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞))).restrict_scalars ℝ).comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- Multiplying a function with `HasLogExpDecay` by a complex power `(t : ℂ) ^ a` preserves
`HasLogExpDecay`. -/
theorem HasLogExpDecay.cpow_mul {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ) (a : ℂ) :
    HasLogExpDecay (fun t ↦ (t : ℂ) ^ a * φ t) := by
  have heq : (fun x : ℝ ↦ ((Real.exp x : ℝ) : ℂ) ^ a * φ (Real.exp x)) =
      fun x : ℝ ↦ Complex.exp (a * (x : ℂ)) * φ (Real.exp x) := by
    ext x
    rw [ofReal_exp_cpow]
  rw [hasLogExpDecay_iff, heq]
  refine ⟨(contDiff_cexp_mul_ofReal a).mul hφ.contDiff_comp_exp, fun k A ↦ ?_⟩
  have hbound : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      ‖iteratedDeriv (k - i) (fun u : ℝ ↦ φ (Real.exp u)) x‖ *
        Real.exp ((A + |a.re|) * |x|) ≤ C := fun i ↦ by
    obtain ⟨C, hC⟩ := hφ.exists_bound_iteratedDeriv_mul_exp (k - i) (A + |a.re|)
    exact ⟨max C 0, le_max_right C 0, fun x ↦ (hC x).trans (le_max_left C 0)⟩
  choose C hC_nonneg hC using hbound
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖a‖ ^ i * C i, fun x ↦ ?_⟩
  have hf : ContDiffAt ℝ k (fun u : ℝ ↦ Complex.exp (a * (u : ℂ))) x :=
    ((contDiff_cexp_mul_ofReal a).of_le (mod_cast le_top)).contDiffAt
  have hg : ContDiffAt ℝ k (fun u : ℝ ↦ φ (Real.exp u)) x :=
    (hφ.contDiff_comp_exp.of_le (mod_cast le_top)).contDiffAt
  rw [iteratedDeriv_fun_mul hf hg]
  calc
    ‖∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℂ) * iteratedDeriv i (fun u : ℝ ↦ Complex.exp (a * (u : ℂ))) x *
          iteratedDeriv (k - i) (fun u : ℝ ↦ φ (Real.exp u)) x‖ * Real.exp (A * |x|)
      ≤ (∑ i ∈ Finset.range (k + 1),
          ‖(k.choose i : ℂ) * iteratedDeriv i (fun u : ℝ ↦ Complex.exp (a * (u : ℂ))) x *
            iteratedDeriv (k - i) (fun u : ℝ ↦ φ (Real.exp u)) x‖) * Real.exp (A * |x|) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le
    _ = ∑ i ∈ Finset.range (k + 1),
          ‖(k.choose i : ℂ) * iteratedDeriv i (fun u : ℝ ↦ Complex.exp (a * (u : ℂ))) x *
            iteratedDeriv (k - i) (fun u : ℝ ↦ φ (Real.exp u)) x‖ * Real.exp (A * |x|) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖a‖ ^ i * C i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [iteratedDeriv_cexp_mul_ofReal, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
          norm_pow, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        have hexp : Real.exp (a.re * x) * Real.exp (A * |x|) ≤
            Real.exp ((A + |a.re|) * |x|) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hax : a.re * x ≤ |a.re| * |x| := (le_abs_self _).trans_eq (abs_mul _ _)
          linarith
        calc
          (k.choose i : ℝ) * (‖a‖ ^ i * Real.exp (a.re * x)) *
              ‖iteratedDeriv (k - i) (fun u : ℝ ↦ φ (Real.exp u)) x‖ * Real.exp (A * |x|)
            = (k.choose i : ℝ) * ‖a‖ ^ i *
                (‖iteratedDeriv (k - i) (fun u : ℝ ↦ φ (Real.exp u)) x‖ *
                  (Real.exp (a.re * x) * Real.exp (A * |x|))) := by ring
          _ ≤ (k.choose i : ℝ) * ‖a‖ ^ i *
                (‖iteratedDeriv (k - i) (fun u : ℝ ↦ φ (Real.exp u)) x‖ *
                  Real.exp ((A + |a.re|) * |x|)) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) (by positivity)
          _ ≤ (k.choose i : ℝ) * ‖a‖ ^ i * C i :=
              mul_le_mul_of_nonneg_left (hC i x) (by positivity)

/-- Multiplying a function with `HasLogExpDecay` by an integer power `(t : ℂ) ^ n` preserves
`HasLogExpDecay`. -/
theorem HasLogExpDecay.zpow_mul {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ) (n : ℤ) :
    HasLogExpDecay (fun t ↦ (t : ℂ) ^ n * φ t) := by
  simpa only [Complex.cpow_intCast] using hφ.cpow_mul (n : ℂ)

/-- Any function whose logarithmic pullback `x ↦ φ (Real.exp x)` is smooth and compactly supported
on `ℝ` satisfies `HasLogExpDecay`. -/
theorem hasLogExpDecay_of_contDiff_hasCompactSupport {φ : ℝ → ℂ}
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ φ (Real.exp x)))
    (hsupp : HasCompactSupport (fun x : ℝ ↦ φ (Real.exp x))) :
    HasLogExpDecay φ := by
  refine ⟨hsmooth, fun k A ↦ ?_⟩
  let g : ℝ → ℂ := fun u ↦ φ (Real.exp u)
  let h : ℝ → ℝ := fun x ↦ ‖iteratedDeriv k g x‖ * Real.exp (A * |x|)
  have hcont : Continuous h :=
    ((hsmooth.continuous_iteratedDeriv k (mod_cast le_top)).norm).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  have hzero_out : ∀ x : ℝ, x ∉ tsupport g → h x = 0 := fun x hx ↦ by
    have hev : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hd : iteratedDeriv k g x = 0 := by
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero]
    simp [h, hd]
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, fun x ↦ ?_⟩
  change h x ≤ max C 0
  by_cases hx : x ∈ tsupport g
  · exact (le_abs_self (h x)).trans ((hC x hx).trans (le_max_left C 0))
  · rw [hzero_out x hx]
    exact le_max_right C 0

end Closure

/-! ### Exponential change of variables and Mellin convergence -/

section ChangeOfVariables

private lemma exp_smul_cpow_sub_one (φ : ℝ → ℂ) (s : ℂ) (x : ℝ) :
    Real.exp x • ((Real.exp x : ℂ) ^ (s - 1) • φ (Real.exp x)) =
      φ (Real.exp x) * Complex.exp (s * (x : ℂ)) := by
  rw [← Complex.coe_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ofReal_exp_cpow,
    Complex.ofReal_exp, ← Complex.exp_add]
  have hexp : (x : ℂ) + (s - 1) * (x : ℂ) = s * (x : ℂ) := by ring
  rw [hexp, mul_comm]

/-- Exponential change of variables `t = Real.exp x` expresses `mellin φ s` as a bilateral
Laplace integral over `ℝ`. -/
theorem mellin_eq_integral_comp_exp (φ : ℝ → ℂ) (s : ℂ) :
    mellin φ s = ∫ x : ℝ, φ (Real.exp x) * Complex.exp (s * (x : ℂ)) := by
  rw [mellin, ← integral_comp_exp (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • φ t)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact exp_smul_cpow_sub_one φ s x

/-- Every function satisfying `HasLogExpDecay` is Mellin convergent at every `s : ℂ`. -/
theorem HasLogExpDecay.mellinConvergent {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ) (s : ℂ) :
    MellinConvergent φ s := by
  rw [MellinConvergent, ← integrable_comp_exp]
  refine (hφ.integrable_iteratedDeriv_mul_cexp 0 s).congr (.of_forall fun x ↦ ?_)
  simpa only [iteratedDeriv_zero] using (exp_smul_cpow_sub_one φ s x).symm

/-- Exponential change of variables relates the weighted `L¹(ℝ)` integral of `‖φ (exp x)‖` to
the Haar-measure integral over `(0, ∞)`. -/
theorem integral_norm_comp_exp_mul_exp_eq_Ioi (φ : ℝ → ℂ) (B : ℝ) :
    (∫ x : ℝ, ‖φ (Real.exp x)‖ * Real.exp (B * |x|)) =
      ∫ t in Set.Ioi (0 : ℝ), ‖φ t‖ * Real.exp (B * |Real.log t|) / t := by
  rw [← integral_comp_exp (fun t : ℝ ↦ ‖φ t‖ * Real.exp (B * |Real.log t|) / t)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.log_exp, smul_eq_mul, mul_div_cancel₀ _ (Real.exp_pos x).ne']

private lemma abs_le_max_abs_of_mem_Icc {a b σ : ℝ} (hσ : σ ∈ Set.Icc a b) :
    |σ| ≤ max |a| |b| := by
  rcases le_or_gt 0 σ with h0 | h0
  · rw [abs_of_nonneg h0]
    exact (hσ.2.trans (le_abs_self b)).trans (le_max_right |a| |b|)
  · rw [abs_of_neg h0]
    exact ((neg_le_neg hσ.1).trans (neg_le_abs a)).trans (le_max_left |a| |b|)

/-- Uniform strip bound on `‖mellin φ (σ + i y)‖` for `σ ∈ [a, b]` and all `y : ℝ`. -/
theorem HasLogExpDecay.norm_mellin_le_integral_exp {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    {a b σ : ℝ} (hσ : σ ∈ Set.Icc a b) (y : ℝ) :
    ‖mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ∫ x : ℝ, ‖φ (Real.exp x)‖ * Real.exp (max |a| |b| * |x|) := by
  rw [mellin_eq_integral_comp_exp]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint₁ : Integrable (fun x : ℝ ↦
      ‖φ (Real.exp x) * Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ))‖) := by
    simpa only [iteratedDeriv_zero] using
      (hφ.integrable_iteratedDeriv_mul_cexp 0 ((σ : ℂ) + (y : ℂ) * Complex.I)).norm
  have hint₂ : Integrable (fun x : ℝ ↦ ‖φ (Real.exp x)‖ * Real.exp (max |a| |b| * |x|)) := by
    simpa only [iteratedDeriv_zero] using
      hφ.integrable_norm_iteratedDeriv_mul_exp 0 (max |a| |b|)
  refine integral_mono hint₁ hint₂ fun x ↦ ?_
  rw [norm_mul, Complex.norm_exp]
  have hre : (((σ : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ)).re = σ * x := by simp
  rw [hre]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  calc
    σ * x ≤ |σ * x| := le_abs_self _
    _ = |σ| * |x| := abs_mul σ x
    _ ≤ max |a| |b| * |x| :=
      mul_le_mul_of_nonneg_right (abs_le_max_abs_of_mem_Icc hσ) (abs_nonneg x)

end ChangeOfVariables

/-! ### Entireness of the Mellin transform -/

section Entireness

/-- The Mellin transform of a function satisfying `HasLogExpDecay` is entire (`ℂ`-differentiable
on all of `ℂ`). -/
theorem HasLogExpDecay.differentiable_mellin {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ) :
    Differentiable ℂ (mellin φ) := by
  have hcont_Ioi : ContinuousOn φ (Ioi (0 : ℝ)) := by
    have hcomp : ContinuousOn (fun t : ℝ ↦ φ (Real.exp (Real.log t))) (Ioi (0 : ℝ)) :=
      hφ.contDiff_comp_exp.continuous.comp_continuousOn
        (continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi))
    refine hcomp.congr fun t ht ↦ ?_
    dsimp only
    rw [Real.exp_log ht]
  have hfc : LocallyIntegrableOn φ (Ioi (0 : ℝ)) :=
    hcont_Ioi.locallyIntegrableOn measurableSet_Ioi
  intro s
  let a : ℝ := |s.re| + 1
  let b : ℝ := -(|s.re| + 1)
  have hs_top : s.re < a := by
    dsimp only [a]
    linarith [le_abs_self s.re]
  have hs_bot : b < s.re := by
    dsimp only [b]
    linarith [neg_abs_le s.re]
  obtain ⟨C, hC⟩ := hφ.exists_bound_iteratedDeriv_mul_exp 0 a
  have hf_top : φ =O[atTop] (· ^ (-a)) := by
    refine IsBigO.of_bound (max C 0) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
    have hbd : ‖φ t‖ * t ^ a ≤ max C 0 := by
      have h1 := (hC (Real.log t)).trans (le_max_left C 0)
      simpa only [iteratedDeriv_zero, Real.exp_log ht_pos, abs_of_nonneg hlog_nn,
        Real.rpow_def_of_pos ht_pos, mul_comm a] using h1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), Real.rpow_neg ht_pos.le]
    exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos ht_pos a)).mpr hbd
  have hf_bot : φ =O[𝓝[>] 0] (· ^ (-b)) := by
    refine IsBigO.of_bound (max C 0) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht_pos : 0 < t := ht.1
    have hlog_neg : Real.log t < 0 := Real.log_neg ht.1 ht.2
    have hbd : ‖φ t‖ * t ^ b ≤ max C 0 := by
      have h1 := (hC (Real.log t)).trans (le_max_left C 0)
      have hexp : Real.exp (a * |Real.log t|) = t ^ b := by
        rw [abs_of_neg hlog_neg, Real.rpow_def_of_pos ht_pos]
        congr 1
        dsimp only [a, b]
        ring
      simpa only [iteratedDeriv_zero, Real.exp_log ht_pos, hexp] using h1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), Real.rpow_neg ht_pos.le]
    exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos ht_pos b)).mpr hbd
  exact mellin_differentiableAt_of_isBigO_rpow hfc hf_top hs_top hf_bot hs_bot

/-- The Mellin transform of a function satisfying `HasLogExpDecay` is complex analytic on all
of `ℂ`. -/
theorem HasLogExpDecay.analyticOnNhd_mellin {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ) :
    AnalyticOnNhd ℂ (mellin φ) Set.univ :=
  hφ.differentiable_mellin.differentiableOn.analyticOnNhd isOpen_univ

end Entireness

/-! ### Iterated integration by parts -/

section IntegrationByParts

private lemma integral_iteratedDeriv_mul_cexp_step {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    (k : ℕ) {s : ℂ} (hs : s ≠ 0) :
    (∫ x : ℝ, iteratedDeriv k (fun u : ℝ ↦ φ (Real.exp u)) x * Complex.exp (s * (x : ℂ))) =
      (-1 / s) *
        ∫ x : ℝ, iteratedDeriv (k + 1) (fun u : ℝ ↦ φ (Real.exp u)) x *
          Complex.exp (s * (x : ℂ)) := by
  let g : ℝ → ℂ := fun u ↦ φ (Real.exp u)
  let u : ℝ → ℂ := iteratedDeriv k g
  let u' : ℝ → ℂ := iteratedDeriv (k + 1) g
  let v : ℝ → ℂ := fun x ↦ s⁻¹ * Complex.exp (s * (x : ℂ))
  let v' : ℝ → ℂ := fun x ↦ Complex.exp (s * (x : ℂ))
  have hu : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
    have hdiff : DifferentiableAt ℝ u x :=
      (hφ.contDiff_comp_exp.differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) x
    simpa only [u, u', iteratedDeriv_succ] using hdiff.hasDerivAt
  have hv : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦ by
    have h := (hasDerivAt_cexp_mul_ofReal s x).const_mul s⁻¹
    simpa only [v, v', ← mul_assoc, inv_mul_cancel₀ hs, one_mul] using h
  have huv' : Integrable (u * v') := hφ.integrable_iteratedDeriv_mul_cexp k s
  have hu'v : Integrable (u' * v) := by
    have h := (hφ.integrable_iteratedDeriv_mul_cexp (k + 1) s).const_mul s⁻¹
    refine h.congr (.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply, u', v]
    ring
  have huv : Integrable (u * v) := by
    have h := (hφ.integrable_iteratedDeriv_mul_cexp k s).const_mul s⁻¹
    refine h.congr (.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply, u, v]
    ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hu x) (fun x _ ↦ hv x) huv' hu'v huv
  have hpull : (∫ x : ℝ, u' x * v x) =
      s⁻¹ * ∫ x : ℝ, u' x * Complex.exp (s * (x : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [v]
    ring
  calc
    (∫ x : ℝ, u x * Complex.exp (s * (x : ℂ))) = -∫ x : ℝ, u' x * v x := hibp
    _ = -(s⁻¹ * ∫ x : ℝ, u' x * Complex.exp (s * (x : ℂ))) := by rw [hpull]
    _ = (-1 / s) * ∫ x : ℝ, u' x * Complex.exp (s * (x : ℂ)) := by
      rw [div_eq_mul_inv, neg_one_mul, neg_mul]

/-- Iterated integration by parts in the logarithmic variable `x = Real.log t`: for every `N : ℕ`
and `s ≠ 0`, `mellin φ s = ((-1)^N / s^N) * ∫ ∂_x^N (φ (exp x)) * exp (s * x) dx`. -/
theorem HasLogExpDecay.mellin_eq_neg_one_pow_div_pow_mul_integral_iteratedDeriv
    {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ) (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    mellin φ s = ((-1 : ℂ) ^ N / s ^ N) *
      ∫ x : ℝ, iteratedDeriv N (fun u : ℝ ↦ φ (Real.exp u)) x * Complex.exp (s * (x : ℂ)) := by
  induction N with
  | zero =>
    simp [mellin_eq_integral_comp_exp]
  | succ N ih =>
    rw [ih, integral_iteratedDeriv_mul_cexp_step hφ N hs, ← mul_assoc]
    congr 1
    rw [pow_succ, pow_succ]
    ring

end IntegrationByParts

/-! ### Rapid vertical decay on closed vertical strips -/

section StripDecay

/-- The explicit constant `C_{N,a,b} = ∫ |∂_x^N (φ (e^x))| e^{max(|a|,|b|) |x|} dx`
governing order-`N` vertical decay of `mellin φ` on the strip `a ≤ Re s ≤ b`. -/
noncomputable def expDecayConst (φ : ℝ → ℂ) (N : ℕ) (a b : ℝ) : ℝ :=
  ∫ x : ℝ, ‖iteratedDeriv N (fun u : ℝ ↦ φ (Real.exp u)) x‖ *
    Real.exp (max |a| |b| * |x|)

/-- Definitional unfolding of `MeasureTheory.expDecayConst`. -/
theorem expDecayConst_def (φ : ℝ → ℂ) (N : ℕ) (a b : ℝ) :
    expDecayConst φ N a b =
      ∫ x : ℝ, ‖iteratedDeriv N (fun u : ℝ ↦ φ (Real.exp u)) x‖ *
        Real.exp (max |a| |b| * |x|) := by
  rfl

/-- `expDecayConst φ N a b` is always nonnegative. -/
theorem expDecayConst_nonneg (φ : ℝ → ℂ) (N : ℕ) (a b : ℝ) :
    0 ≤ expDecayConst φ N a b :=
  integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

private lemma add_mul_I_ne_zero_of_im_ne_zero (σ : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (σ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at him
  exact hy him

/-- Order-`N` vertical decay bound in terms of `‖σ + i y‖ ^ N` on the closed strip `a ≤ σ ≤ b`. -/
theorem HasLogExpDecay.norm_mellin_le_expDecayConst_div_norm_pow {φ : ℝ → ℂ}
    (hφ : HasLogExpDecay φ) (N : ℕ) {a b σ y : ℝ} (hσ : σ ∈ Set.Icc a b) (hy : y ≠ 0) :
    ‖mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      expDecayConst φ N a b / ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ N := by
  let s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hs : s ≠ 0 := add_mul_I_ne_zero_of_im_ne_zero σ hy
  rw [hφ.mellin_eq_neg_one_pow_div_pow_mul_integral_iteratedDeriv N hs, norm_mul, norm_div,
    norm_pow, norm_neg, norm_one, one_pow, norm_pow, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (norm_nonneg s) N)
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [expDecayConst_def]
  refine integral_mono (hφ.integrable_iteratedDeriv_mul_cexp N s).norm
    (hφ.integrable_norm_iteratedDeriv_mul_exp N (max |a| |b|)) fun x ↦ ?_
  rw [norm_mul, Complex.norm_exp]
  have hre : (s * (x : ℂ)).re = σ * x := by simp [s]
  rw [hre]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  calc
    σ * x ≤ |σ * x| := le_abs_self _
    _ = |σ| * |x| := abs_mul σ x
    _ ≤ max |a| |b| * |x| :=
      mul_le_mul_of_nonneg_right (abs_le_max_abs_of_mem_Icc hσ) (abs_nonneg x)

/-- Order-`N` vertical decay bound in terms of `(σ ^ 2 + y ^ 2) ^ (N / 2)` on `a ≤ σ ≤ b`. -/
theorem HasLogExpDecay.norm_mellin_le_expDecayConst_div_sq_add_sq_rpow {φ : ℝ → ℂ}
    (hφ : HasLogExpDecay φ) (N : ℕ) {a b σ y : ℝ} (hσ : σ ∈ Set.Icc a b) (hy : y ≠ 0) :
    ‖mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      expDecayConst φ N a b / (σ ^ 2 + y ^ 2) ^ ((N : ℝ) / 2) := by
  have hnorm : ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ N = (σ ^ 2 + y ^ 2) ^ ((N : ℝ) / 2) := by
    have hnn : 0 ≤ σ ^ 2 + y ^ 2 := by positivity
    have h1 : ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (σ ^ 2 + y ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
    congr 1
    ring
  rw [← hnorm]
  exact hφ.norm_mellin_le_expDecayConst_div_norm_pow N hσ hy

/-- Order-`N` vertical decay bound in terms of `|y| ^ N` on the closed strip `a ≤ σ ≤ b`. -/
theorem HasLogExpDecay.norm_mellin_le_expDecayConst_div_abs_pow {φ : ℝ → ℂ}
    (hφ : HasLogExpDecay φ) (N : ℕ) {a b σ y : ℝ} (hσ : σ ∈ Set.Icc a b) (hy : y ≠ 0) :
    ‖mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ expDecayConst φ N a b / |y| ^ N := by
  refine (hφ.norm_mellin_le_expDecayConst_div_norm_pow N hσ hy).trans ?_
  have hy_pos : 0 < |y| ^ N := pow_pos (abs_pos.mpr hy) N
  have hy_le : |y| ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ := by
    simpa using Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I)
  exact div_le_div_of_nonneg_left (expDecayConst_nonneg φ N a b) hy_pos
    (pow_le_pow_left₀ (abs_nonneg y) hy_le N)

/-- Order-`N` vertical decay bound written with integer exponent `|y| ^ (-(N : ℤ))` on
`a ≤ σ ≤ b`. -/
theorem HasLogExpDecay.norm_mellin_le_expDecayConst_mul_abs_zpow {φ : ℝ → ℂ}
    (hφ : HasLogExpDecay φ) (N : ℕ) {a b σ y : ℝ} (hσ : σ ∈ Set.Icc a b) (hy : y ≠ 0) :
    ‖mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ expDecayConst φ N a b * |y| ^ (-(N : ℤ)) := by
  simpa only [zpow_neg, zpow_natCast, div_eq_mul_inv] using
    hφ.norm_mellin_le_expDecayConst_div_abs_pow N hσ hy

end StripDecay

/-! ### Left half-plane sharpening for functions supported on `(1, ∞)` -/

section SupportIoiOne

/-- The `a`-independent constant `C_{N,b} = ∫ |∂_x^N (φ (e^x))| e^{|b| |x|} dx` governing
order-`N` vertical decay on the entire left half-plane `Re s ≤ b` when `φ` is supported
on `(1, ∞)`. -/
noncomputable def expDecayConstRight (φ : ℝ → ℂ) (N : ℕ) (b : ℝ) : ℝ :=
  ∫ x : ℝ, ‖iteratedDeriv N (fun u : ℝ ↦ φ (Real.exp u)) x‖ * Real.exp (|b| * |x|)

/-- Definitional unfolding of `MeasureTheory.expDecayConstRight`. -/
theorem expDecayConstRight_def (φ : ℝ → ℂ) (N : ℕ) (b : ℝ) :
    expDecayConstRight φ N b =
      ∫ x : ℝ, ‖iteratedDeriv N (fun u : ℝ ↦ φ (Real.exp u)) x‖ * Real.exp (|b| * |x|) := by
  rfl

/-- `expDecayConstRight φ N b` is always nonnegative. -/
theorem expDecayConstRight_nonneg (φ : ℝ → ℂ) (N : ℕ) (b : ℝ) :
    0 ≤ expDecayConstRight φ N b :=
  integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

/-- If `φ` satisfies `HasLogExpDecay` and is supported in `(1, ∞)`, then every iterated
derivative of `u ↦ φ (Real.exp u)` vanishes on `(-∞, 0]`. -/
theorem iteratedDeriv_comp_exp_eq_zero_of_nonpos {φ : ℝ → ℂ}
    (hφ : HasLogExpDecay φ) (hsupp : Function.support φ ⊆ Set.Ioi 1)
    (N : ℕ) {x : ℝ} (hx : x ≤ 0) :
    iteratedDeriv N (fun u : ℝ ↦ φ (Real.exp u)) x = 0 := by
  have heq_neg : Set.EqOn (fun u : ℝ ↦ φ (Real.exp u)) (0 : ℝ → ℂ) (Iio (0 : ℝ)) := by
    intro u hu
    by_contra hne
    have hgt : (1 : ℝ) < Real.exp u := hsupp hne
    have hlt : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu
    linarith
  have hderiv_neg : Set.EqOn (iteratedDeriv N (fun u : ℝ ↦ φ (Real.exp u)))
      (0 : ℝ → ℂ) (Iio (0 : ℝ)) := fun u hu ↦ by
    simpa only [iteratedDeriv_const_zero, Pi.zero_apply] using
      heq_neg.iteratedDeriv_of_isOpen isOpen_Iio N hu
  have hcont : Continuous (iteratedDeriv N (fun u : ℝ ↦ φ (Real.exp u))) :=
    hφ.contDiff_comp_exp.continuous_iteratedDeriv N (mod_cast le_top)
  have hclosed : IsClosed {u : ℝ | iteratedDeriv N (fun v : ℝ ↦ φ (Real.exp v)) u = 0} :=
    isClosed_eq hcont continuous_const
  have hsub : Iic (0 : ℝ) ⊆ {u : ℝ | iteratedDeriv N (fun v : ℝ ↦ φ (Real.exp v)) u = 0} := by
    rw [← closure_Iio]
    exact closure_minimal hderiv_neg hclosed
  exact hsub hx

/-- Half-plane uniform bound on `‖mellin φ (σ + i y)‖` for all `σ ≤ b` and `y : ℝ` when `φ` is
supported in `(1, ∞)`. -/
theorem HasLogExpDecay.norm_mellin_le_integral_exp_right {φ : ℝ → ℂ}
    (hφ : HasLogExpDecay φ) (hsupp : Function.support φ ⊆ Set.Ioi 1)
    {b σ : ℝ} (hσ : σ ≤ b) (y : ℝ) :
    ‖mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ∫ x : ℝ, ‖φ (Real.exp x)‖ * Real.exp (|b| * |x|) := by
  rw [mellin_eq_integral_comp_exp]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint₁ : Integrable (fun x : ℝ ↦
      ‖φ (Real.exp x) * Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ))‖) := by
    simpa only [iteratedDeriv_zero] using
      (hφ.integrable_iteratedDeriv_mul_cexp 0 ((σ : ℂ) + (y : ℂ) * Complex.I)).norm
  have hint₂ : Integrable (fun x : ℝ ↦ ‖φ (Real.exp x)‖ * Real.exp (|b| * |x|)) := by
    simpa only [iteratedDeriv_zero] using hφ.integrable_norm_iteratedDeriv_mul_exp 0 |b|
  refine integral_mono hint₁ hint₂ fun x ↦ ?_
  rcases le_or_gt x 0 with hx | hx
  · have hzero : φ (Real.exp x) = 0 := by
      simpa only [iteratedDeriv_zero] using
        iteratedDeriv_comp_exp_eq_zero_of_nonpos hφ hsupp 0 hx
    simp [hzero]
  · rw [norm_mul, Complex.norm_exp]
    have hre : (((σ : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ)).re = σ * x := by simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    rw [abs_of_pos hx]
    exact mul_le_mul_of_nonneg_right (hσ.trans (le_abs_self b)) hx.le

/-- Half-plane order-`N` vertical decay bound in terms of `‖σ + i y‖ ^ N` for all `σ ≤ b` and
`y ≠ 0` when `φ` is supported in `(1, ∞)`. -/
theorem HasLogExpDecay.norm_mellin_le_expDecayConstRight_div_norm_pow {φ : ℝ → ℂ}
    (hφ : HasLogExpDecay φ) (hsupp : Function.support φ ⊆ Set.Ioi 1)
    (N : ℕ) {b σ y : ℝ} (hσ : σ ≤ b) (hy : y ≠ 0) :
    ‖mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      expDecayConstRight φ N b / ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ N := by
  let s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hs : s ≠ 0 := add_mul_I_ne_zero_of_im_ne_zero σ hy
  rw [hφ.mellin_eq_neg_one_pow_div_pow_mul_integral_iteratedDeriv N hs, norm_mul, norm_div,
    norm_pow, norm_neg, norm_one, one_pow, norm_pow, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (norm_nonneg s) N)
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [expDecayConstRight_def]
  refine integral_mono (hφ.integrable_iteratedDeriv_mul_cexp N s).norm
    (hφ.integrable_norm_iteratedDeriv_mul_exp N |b|) fun x ↦ ?_
  rcases le_or_gt x 0 with hx | hx
  · rw [iteratedDeriv_comp_exp_eq_zero_of_nonpos hφ hsupp N hx]
    simp
  · rw [norm_mul, Complex.norm_exp]
    have hre : (s * (x : ℂ)).re = σ * x := by simp [s]
    rw [hre]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    rw [abs_of_pos hx]
    exact mul_le_mul_of_nonneg_right (hσ.trans (le_abs_self b)) hx.le

/-- Half-plane order-`N` vertical decay bound in terms of `|y| ^ N` for all `σ ≤ b` and `y ≠ 0`
when `φ` is supported in `(1, ∞)`. -/
theorem HasLogExpDecay.norm_mellin_le_expDecayConstRight_div_abs_pow {φ : ℝ → ℂ}
    (hφ : HasLogExpDecay φ) (hsupp : Function.support φ ⊆ Set.Ioi 1)
    (N : ℕ) {b σ y : ℝ} (hσ : σ ≤ b) (hy : y ≠ 0) :
    ‖mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ expDecayConstRight φ N b / |y| ^ N := by
  refine (hφ.norm_mellin_le_expDecayConstRight_div_norm_pow hsupp N hσ hy).trans ?_
  have hy_pos : 0 < |y| ^ N := pow_pos (abs_pos.mpr hy) N
  have hy_le : |y| ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ := by
    simpa using Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I)
  exact div_le_div_of_nonneg_left (expDecayConstRight_nonneg φ N b) hy_pos
    (pow_le_pow_left₀ (abs_nonneg y) hy_le N)

end SupportIoiOne

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

private lemma exists_poly_iteratedDeriv_gaussian (k : ℕ) :
    ∃ p : Polynomial ℝ, ∀ x : ℝ,
      iteratedDeriv k (fun u : ℝ ↦ (Real.exp (-u ^ 2) : ℂ)) x =
        ((p.eval x * Real.exp (-x ^ 2) : ℝ) : ℂ) := by
  induction k with
  | zero =>
    refine ⟨1, fun x ↦ ?_⟩
    simp
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Polynomial.derivative p - Polynomial.C 2 * Polynomial.X * p, fun x ↦ ?_⟩
    rw [iteratedDeriv_succ, funext hp]
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2) (-(2 * x)) x := by
        simpa [pow_one] using (hasDerivAt_pow 2 x).fun_neg
      simpa [mul_comm, neg_mul] using h1.exp
    have hd_prod : HasDerivAt (fun u : ℝ ↦ p.eval u * Real.exp (-u ^ 2))
        ((Polynomial.derivative p).eval x * Real.exp (-x ^ 2) +
          p.eval x * (-2 * x * Real.exp (-x ^ 2))) x :=
      (p.hasDerivAt x).mul hd_exp
    have hd_c : HasDerivAt (fun u : ℝ ↦ ((p.eval u * Real.exp (-u ^ 2) : ℝ) : ℂ))
        ((((Polynomial.derivative p).eval x * Real.exp (-x ^ 2) +
          p.eval x * (-2 * x * Real.exp (-x ^ 2))) : ℝ) : ℂ) x :=
      hd_prod.ofReal_comp
    rw [hd_c.deriv]
    congr 1
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

private lemma abs_pow_mul_exp_neg_half_sq_le (n : ℕ) (x : ℝ) :
    |x| ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ 1 + (2 : ℝ) ^ n * (n.factorial : ℝ) := by
  have hfac : (x ^ 2 / 2) ^ n / (n.factorial : ℝ) ≤ Real.exp (x ^ 2 / 2) :=
    Real.pow_div_factorial_le_exp (x := x ^ 2 / 2) (by positivity) n
  have hsq : (x ^ 2) ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤
      (2 : ℝ) ^ n * (n.factorial : ℝ) := by
    have hk : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have h1 : (x ^ 2) ^ n / (2 : ℝ) ^ n ≤ (n.factorial : ℝ) * Real.exp (x ^ 2 / 2) := by
      rw [← div_pow]
      exact (div_le_iff₀ hk).mp hfac |>.trans_eq (mul_comm _ _)
    have h2 : (x ^ 2) ^ n ≤ (2 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (x ^ 2 / 2) := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      calc
        (x ^ 2) ^ n ≤ (n.factorial : ℝ) * Real.exp (x ^ 2 / 2) * (2 : ℝ) ^ n :=
          (div_le_iff₀ h2p).mp h1
        _ = (2 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (x ^ 2 / 2) := by ring
    have hexp_eq : -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2 / 2) := by ring
    rw [hexp_eq, Real.exp_neg]
    calc
      (x ^ 2) ^ n * (Real.exp (x ^ 2 / 2))⁻¹
        ≤ (2 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (x ^ 2 / 2) * (Real.exp (x ^ 2 / 2))⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = (2 : ℝ) ^ n * (n.factorial : ℝ) := by
          rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  have habs : |x| ^ n ≤ 1 + (x ^ 2) ^ n := by
    rcases le_or_gt |x| 1 with hle | hgt
    · exact (pow_le_one₀ (abs_nonneg x) hle).trans (le_add_of_nonneg_right (by positivity))
    · have hle2 : |x| ≤ x ^ 2 := by
        rw [← sq_abs]
        nlinarith
      exact (pow_le_pow_left₀ (abs_nonneg x) hle2 n).trans (le_add_of_nonneg_left zero_le_one)
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  calc
    |x| ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
      ≤ (1 + (x ^ 2) ^ n) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
    _ = Real.exp (-(1 / 2 : ℝ) * x ^ 2) + (x ^ 2) ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        ring
    _ ≤ 1 + (2 : ℝ) ^ n * (n.factorial : ℝ) := add_le_add hexp_le hsq

private lemma exists_bound_poly_mul_exp_neg_half_sq (p : Polynomial ℝ) :
    ∃ C : ℝ, ∀ x : ℝ, |p.eval x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ C := by
  refine ⟨∑ i ∈ p.support, |p.coeff i| * (1 + (2 : ℝ) ^ i * (i.factorial : ℝ)), fun x ↦ ?_⟩
  rw [Polynomial.eval_eq_sum]
  calc
    |∑ i ∈ p.support, p.coeff i * x ^ i| * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
      ≤ (∑ i ∈ p.support, |p.coeff i * x ^ i|) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ = ∑ i ∈ p.support, |p.coeff i| * (|x| ^ i * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_pow, mul_assoc]
    _ ≤ ∑ i ∈ p.support, |p.coeff i| * (1 + (2 : ℝ) ^ i * (i.factorial : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_half_sq_le i x) (abs_nonneg _)

/-- Non-vacuity witness: the log-Gaussian `t ↦ exp (-(log t)^2)` satisfies `HasLogExpDecay`. -/
theorem hasLogExpDecay_gaussian_log :
    HasLogExpDecay (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)) := by
  have heq : (fun x : ℝ ↦ (Real.exp (-(Real.log (Real.exp x)) ^ 2) : ℂ)) =
      fun x : ℝ ↦ (Real.exp (-x ^ 2) : ℂ) := by
    ext x
    rw [Real.log_exp]
  rw [hasLogExpDecay_iff, heq]
  refine ⟨?_, fun k A ↦ ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)
  · obtain ⟨p, hp⟩ := exists_poly_iteratedDeriv_gaussian k
    obtain ⟨C, hC⟩ := exists_bound_poly_mul_exp_neg_half_sq p
    let M : ℝ := max 0 A
    refine ⟨max C 0 * Real.exp (M ^ 2 / 2), fun x ↦ ?_⟩
    rw [hp x, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add]
    have hquad : -x ^ 2 + A * |x| ≤ -(1 / 2 : ℝ) * x ^ 2 + M ^ 2 / 2 := by
      have hAM : A * |x| ≤ M * |x| :=
        mul_le_mul_of_nonneg_right (le_max_right 0 A) (abs_nonneg x)
      have hsq_nonneg : 0 ≤ (|x| - M) ^ 2 := sq_nonneg _
      have habs_sq : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith
    calc
      |p.eval x| * Real.exp (-x ^ 2 + A * |x|)
        ≤ |p.eval x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2 + M ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (abs_nonneg _)
      _ = (|p.eval x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) * Real.exp (M ^ 2 / 2) := by
          rw [Real.exp_add, mul_assoc]
      _ ≤ max C 0 * Real.exp (M ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left C 0)) (Real.exp_pos _).le

/-- The Mellin transform of the log-Gaussian `t ↦ exp (-(log t)^2)` at `s = 0` equals `√π`. -/
theorem mellin_gaussian_log_zero :
    mellin (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)) 0 = (Real.sqrt Real.pi : ℂ) := by
  rw [mellin_eq_integral_comp_exp]
  have heq : (fun x : ℝ ↦ (Real.exp (-(Real.log (Real.exp x)) ^ 2) : ℂ) *
        Complex.exp (0 * (x : ℂ))) =
      fun x : ℝ ↦ Complex.ofRealCLM (Real.exp (-(1 : ℝ) * x ^ 2)) := by
    ext x
    simp [Real.log_exp]
  rw [heq, Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq zero_lt_one),
    Complex.ofRealCLM_apply, integral_gaussian 1, div_one]

/-- The Mellin transform of the log-Gaussian `t ↦ exp (-(log t)^2)` does not vanish at `s = 0`. -/
theorem mellin_gaussian_log_zero_ne_zero :
    mellin (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)) 0 ≠ 0 := by
  rw [mellin_gaussian_log_zero, Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr Real.pi_pos).ne'

/-- Non-vacuity witness for the `(1, ∞)`-supported subclass: there exists a function `φ : ℝ → ℂ`
satisfying `HasLogExpDecay φ` with `Function.support φ ⊆ Set.Ioi 1` and `mellin φ 0 ≠ 0`. -/
theorem exists_hasLogExpDecay_support_Ioi_one :
    ∃ φ : ℝ → ℂ, HasLogExpDecay φ ∧ Function.support φ ⊆ Set.Ioi 1 ∧ mellin φ 0 ≠ 0 := by
  let b : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : ℝ → ℂ := fun t ↦ if 0 < t then (b (Real.log t) : ℂ) else 0
  have hcomp : (fun x : ℝ ↦ φ (Real.exp x)) = fun x : ℝ ↦ (b x : ℂ) := by
    ext x
    simp [φ, Real.exp_pos x]
  have hdecay : HasLogExpDecay φ := by
    refine hasLogExpDecay_of_contDiff_hasCompactSupport ?_ ?_
    · rw [hcomp]
      exact Complex.ofRealCLM.contDiff.comp b.contDiff
    · rw [hcomp]
      exact b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hsupp : Function.support φ ⊆ Set.Ioi 1 := by
    intro t ht
    have hne : φ t ≠ 0 := ht
    have ht_pos : 0 < t := by
      by_contra hle
      exact hne (by simp [φ, hle])
    have hb_ne : b (Real.log t) ≠ 0 := by
      intro h0
      exact hne (by simp [φ, ht_pos, h0])
    have hmem : Real.log t ∈ Metric.ball (2 : ℝ) 1 := by
      rw [← b.support_eq]
      exact hb_ne
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    have hlog_pos : 0 < Real.log t := by linarith
    have hexp_gt : (1 : ℝ) < Real.exp (Real.log t) := Real.one_lt_exp_iff.mpr hlog_pos
    exact Set.mem_Ioi.mpr (by simpa only [Real.exp_log ht_pos] using hexp_gt)
  have hmellin_ne : mellin φ 0 ≠ 0 := by
    rw [mellin_eq_integral_comp_exp]
    have hint_eq : (fun x : ℝ ↦ φ (Real.exp x) * Complex.exp (0 * (x : ℂ))) =
        fun x : ℝ ↦ Complex.ofRealCLM (b x) := by
      ext x
      simp [φ, Real.exp_pos x]
    have hb_int : Integrable (fun x : ℝ ↦ b x) volume :=
      b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    rw [hint_eq, Complex.ofRealCLM.integral_comp_comm hb_int, Complex.ofRealCLM_apply,
      Complex.ofReal_ne_zero]
    have hset_le : ∫ x in Set.Icc (3 / 2 : ℝ) (5 / 2 : ℝ), b x ≤ ∫ x : ℝ, b x :=
      setIntegral_le_integral hb_int (.of_forall b.nonneg')
    have hset_eq : ∫ x in Set.Icc (3 / 2 : ℝ) (5 / 2 : ℝ), b x = 1 := by
      have hon :
          Set.EqOn (fun x : ℝ ↦ b x) (fun _ ↦ (1 : ℝ)) (Set.Icc (3 / 2 : ℝ) (5 / 2 : ℝ)) := by
        intro x hx
        refine b.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        dsimp only [b]
        constructor <;> linarith [hx.1, hx.2]
      rw [setIntegral_congr_fun measurableSet_Icc hon, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    linarith
  exact ⟨φ, hdecay, hsupp, hmellin_ne⟩

end Witnesses

end MeasureTheory
