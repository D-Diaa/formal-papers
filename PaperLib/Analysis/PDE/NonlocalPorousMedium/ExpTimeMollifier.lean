module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Exponential Time Mollifiers and Convex-Primitive ODE Bounds

For `(a, b) ⊆ ℝ` (`a < b`) and scale `h > 0`, this module develops the Liao–Naumann forward and
backward exponential time mollifiers (`expTimeMollifier` and `expTimeMollifierBack`), their exact
first-order ODE and FTC identities, adjoint duality and zero-boundary integration by parts, `L¹` and
`L²` contractions and `h → 0⁺` convergence, and the convex-primitive Jensen and Lipschitz-cutoff
time-derivative bounds underlying parabolic and nonlocal porous-medium Caccioppoli inequalities.

## Main declarations

* `PaperLib.PDE.expTimeMollifier`, `PaperLib.PDE.expTimeMollifierBack`: forward and backward
  exponential time mollifiers on `(a, b)`.
* `PaperLib.PDE.hasDerivAt_expTimeMollifier`, `PaperLib.PDE.expTimeMollifier_sub_eq_integral`:
  pointwise, a.e., and FTC first-order ODE identities (and `expTimeMollifierBack` twins).
* `PaperLib.PDE.integral_mul_expTimeMollifierBack_eq`: adjoint duality and zero-boundary IBP.
* `PaperLib.PDE.tendsto_expTimeMollifier_nhds`: `L¹`/`L²` contractions and `h → 0⁺` convergence.
* `PaperLib.PDE.apply_expTimeMollifier_le`,
  `PaperLib.PDE.neg_integral_deriv_mul_le_of_lipschitzOnWith`: convex-primitive Jensen and
  compactly supported Lipschitz time-cutoff bounds.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace PaperLib.PDE

/-! ### 1. Forward and backward exponential time mollifiers -/

/-- Forward exponential time mollifier `h⁻¹ * ∫ s in a..t, exp ((s - t) / h) * v s`. -/
def expTimeMollifier (h a : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  h⁻¹ * ∫ s in a..t, Real.exp ((s - t) / h) * v s

/-- Backward exponential time mollifier `h⁻¹ * ∫ s in t..b, exp ((t - s) / h) * v s`. -/
def expTimeMollifierBack (h b : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  h⁻¹ * ∫ s in t..b, Real.exp ((t - s) / h) * v s

theorem expTimeMollifier_def (h a : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    expTimeMollifier h a v t = h⁻¹ * ∫ s in a..t, Real.exp ((s - t) / h) * v s := by rfl

theorem expTimeMollifierBack_def (h b : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    expTimeMollifierBack h b v t = h⁻¹ * ∫ s in t..b, Real.exp ((t - s) / h) * v s := by rfl

@[simp, grind =]
theorem expTimeMollifier_self (h a : ℝ) (v : ℝ → ℝ) :
    expTimeMollifier h a v a = 0 := by
  simp [expTimeMollifier]

@[simp, grind =]
theorem expTimeMollifierBack_self (h b : ℝ) (v : ℝ → ℝ) :
    expTimeMollifierBack h b v b = 0 := by
  simp [expTimeMollifierBack]

@[simp, grind =]
theorem expTimeMollifier_zero (h a t : ℝ) :
    expTimeMollifier h a 0 t = 0 := by
  simp [expTimeMollifier]

@[simp, grind =]
theorem expTimeMollifierBack_zero (h b t : ℝ) :
    expTimeMollifierBack h b 0 t = 0 := by
  simp [expTimeMollifierBack]

@[simp, grind =]
theorem expTimeMollifier_zero_fun (h a t : ℝ) :
    expTimeMollifier h a (fun _ ↦ 0) t = 0 := by
  simp [expTimeMollifier]

@[simp, grind =]
theorem expTimeMollifierBack_zero_fun (h b t : ℝ) :
    expTimeMollifierBack h b (fun _ ↦ 0) t = 0 := by
  simp [expTimeMollifierBack]

@[simp, grind =]
theorem expTimeMollifier_zero_left (a : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    expTimeMollifier 0 a v t = 0 := by
  simp [expTimeMollifier]

@[simp, grind =]
theorem expTimeMollifierBack_zero_left (b : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    expTimeMollifierBack 0 b v t = 0 := by
  simp [expTimeMollifierBack]

/-- Time-reversal symmetry identifying `expTimeMollifierBack` with `expTimeMollifier` of
`s ↦ v (-s)` anchored at `-b`. -/
theorem expTimeMollifierBack_eq_expTimeMollifier_neg (h b : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    expTimeMollifierBack h b v t = expTimeMollifier h (-b) (fun s ↦ v (-s)) (-t) := by
  rw [expTimeMollifierBack_def, expTimeMollifier_def]
  have hcomp := intervalIntegral.integral_comp_neg (fun s ↦ Real.exp ((t - s) / h) * v s)
    (a := -b) (b := -t)
  simp only [neg_neg] at hcomp
  refine congrArg (h⁻¹ * ·) (hcomp.symm.trans (intervalIntegral.integral_congr fun s _ ↦ ?_))
  rw [sub_neg_eq_add, sub_neg_eq_add, add_comm]

/-- Exponential factorization separating the outer `t`-dependence from the primitive integral. -/
theorem expTimeMollifier_eq_mul_integral (h a : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    expTimeMollifier h a v t = h⁻¹ * Real.exp (-t / h) * ∫ s in a..t, Real.exp (s / h) * v s := by
  rw [expTimeMollifier_def, mul_assoc, ← intervalIntegral.integral_const_mul (Real.exp (-t / h))
    (fun s : ℝ ↦ Real.exp (s / h) * v s)]
  refine congrArg (h⁻¹ * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
  rw [← mul_assoc, ← Real.exp_add]
  exact congrArg (· * v s) (congrArg Real.exp (by ring))

/-- Exponential factorization of `expTimeMollifierBack` separating the outer `t`-dependence. -/
theorem expTimeMollifierBack_eq_mul_integral (h b : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    expTimeMollifierBack h b v t =
      h⁻¹ * Real.exp (t / h) * ∫ s in t..b, Real.exp (-s / h) * v s := by
  rw [expTimeMollifierBack_def, mul_assoc, ← intervalIntegral.integral_const_mul (Real.exp (t / h))
    (fun s : ℝ ↦ Real.exp (-s / h) * v s)]
  refine congrArg (h⁻¹ * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
  rw [← mul_assoc, ← Real.exp_add]
  exact congrArg (· * v s) (congrArg Real.exp (by ring))

private lemma intervalIntegrable_comp_neg {a b : ℝ} {v : ℝ → ℝ}
    (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun s ↦ v (-s)) volume (-b) (-a) := by
  simpa [zero_sub] using (hv.comp_sub_left 0).symm

private lemma intervalIntegrable_of_integrableOn_Ioo {a b t₁ t₂ : ℝ} {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    IntervalIntegrable v volume t₁ t₂ := by
  rw [intervalIntegrable_iff]
  have hIcc : IntegrableOn v (Icc a b) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  exact hIcc.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₁ ht₂))

private lemma intervalIntegrable_left_of_mem_Ioo {a b t : ℝ} {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) (ht : t ∈ Ioo a b) :
    IntervalIntegrable v volume a t :=
  intervalIntegrable_of_integrableOn_Ioo hv (left_mem_Icc.mpr (ht.1.trans ht.2).le)
    (Ioo_subset_Icc_self ht)

private lemma integrableOn_const_Ioo (a b c : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ c) (Ioo a b) :=
  integrableOn_const (by simp)

private lemma integrableOn_Ioo_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntegrableOn g (Ioo a b) :=
  (hg.continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self

private lemma integrableOn_continuousOn_mul_Ioo {a b : ℝ} {w v : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hv : IntegrableOn v (Ioo a b)) :
    IntegrableOn (fun t ↦ w t * v t) (Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr hba)]
    exact integrableOn_empty
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
    exact hv.bdd_mul ((hw.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hC t (Ioo_subset_Icc_self ht))

private lemma setIntegral_add3 {s : Set ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : IntegrableOn f₁ s) (h₂ : IntegrableOn f₂ s) (h₃ : IntegrableOn f₃ s) :
    ∫ t in s, (f₁ t + f₂ t + f₃ t) = (∫ t in s, f₁ t) + (∫ t in s, f₂ t) + ∫ t in s, f₃ t := by
  have h12 : IntegrableOn (fun t ↦ f₁ t + f₂ t) s := h₁.add h₂
  rw [integral_add h12 h₃, integral_add h₁ h₂]

private lemma setIntegral_comp_neg_Ioo (a b : ℝ) (f : ℝ → ℝ) :
    ∫ s in Ioo (-b) (-a), f (-s) = ∫ t in Ioo a b, f t := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr (neg_le_neg hba)), Ioo_eq_empty (not_lt.mpr hba),
      setIntegral_empty, setIntegral_empty]
  · rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (neg_le_neg hab.le),
      ← intervalIntegral.integral_of_le hab.le]
    simp [intervalIntegral.integral_comp_neg]

private lemma integrableOn_comp_neg_Ioo {a b : ℝ} {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo a b)) :
    IntegrableOn (fun s ↦ v (-s)) (Ioo (-b) (-a)) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr (neg_le_neg hba))]
    exact integrableOn_empty
  · have hint : IntervalIntegrable v volume a b := by
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (neg_le_neg hab.le)).mp
      (intervalIntegrable_comp_neg hint)

/-- Constant profile evaluation of `expTimeMollifier` for `h ≠ 0`. -/
theorem expTimeMollifier_const {h : ℝ} (hh : h ≠ 0) (a c t : ℝ) :
    expTimeMollifier h a (fun _ ↦ c) t = c * (1 - Real.exp ((a - t) / h)) := by
  rw [expTimeMollifier_def]
  have hd : ∀ s ∈ uIcc a t, HasDerivAt (fun u ↦ c * (h * Real.exp ((u - t) / h)))
      (Real.exp ((s - t) / h) * c) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u ↦ (u - t) / h) h⁻¹ s := by
      simpa using ((hasDerivAt_id' s).sub_const t).div_const h
    convert (h1.exp.const_mul h).const_mul c using 1
    field_simp [hh]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a t)]
  simp only [sub_self, zero_div, Real.exp_zero, mul_one]
  field_simp [hh]

/-- Constant profile evaluation of `expTimeMollifierBack` for `h ≠ 0`. -/
theorem expTimeMollifierBack_const {h : ℝ} (hh : h ≠ 0) (b c t : ℝ) :
    expTimeMollifierBack h b (fun _ ↦ c) t = c * (1 - Real.exp ((t - b) / h)) := by
  rw [expTimeMollifierBack_eq_expTimeMollifier_neg, expTimeMollifier_const hh]
  congr 3
  ring

@[simp, grind =]
theorem expTimeMollifier_smul (h a c : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    expTimeMollifier h a (c • v) t = c * expTimeMollifier h a v t := by
  simp only [expTimeMollifier_def, Pi.smul_apply, smul_eq_mul]
  rw [← mul_left_comm,
    ← intervalIntegral.integral_const_mul c (fun s : ℝ ↦ Real.exp ((s - t) / h) * v s)]
  exact congrArg (h⁻¹ * ·) (intervalIntegral.integral_congr fun _ _ ↦ by ring)

@[simp, grind =]
theorem expTimeMollifierBack_smul (h b c : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    expTimeMollifierBack h b (c • v) t = c * expTimeMollifierBack h b v t := by
  rw [expTimeMollifierBack_eq_expTimeMollifier_neg, expTimeMollifierBack_eq_expTimeMollifier_neg]
  exact expTimeMollifier_smul h (-b) c (fun s ↦ v (-s)) (-t)

@[simp, grind =]
theorem expTimeMollifier_neg (h a : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    expTimeMollifier h a (-v) t = -expTimeMollifier h a v t := by
  simpa using expTimeMollifier_smul h a (-1) v t

@[simp, grind =]
theorem expTimeMollifierBack_neg (h b : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    expTimeMollifierBack h b (-v) t = -expTimeMollifierBack h b v t := by
  simpa using expTimeMollifierBack_smul h b (-1) v t

/-- Additivity of `expTimeMollifier` for interval-integrable profiles. -/
theorem expTimeMollifier_add (h a t : ℝ) {v₁ v₂ : ℝ → ℝ} (hv₁ : IntervalIntegrable v₁ volume a t)
    (hv₂ : IntervalIntegrable v₂ volume a t) :
    expTimeMollifier h a (v₁ + v₂) t = expTimeMollifier h a v₁ t + expTimeMollifier h a v₂ t := by
  simp only [expTimeMollifier_def, Pi.add_apply, mul_add]
  rw [intervalIntegral.integral_add (hv₁.continuousOn_mul (by fun_prop))
    (hv₂.continuousOn_mul (by fun_prop)), mul_add]

/-- Additivity of `expTimeMollifierBack` for interval-integrable profiles. -/
theorem expTimeMollifierBack_add (h b t : ℝ) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IntervalIntegrable v₁ volume t b)
    (hv₂ : IntervalIntegrable v₂ volume t b) :
    expTimeMollifierBack h b (v₁ + v₂) t =
      expTimeMollifierBack h b v₁ t + expTimeMollifierBack h b v₂ t := by
  rw [expTimeMollifierBack_eq_expTimeMollifier_neg, expTimeMollifierBack_eq_expTimeMollifier_neg,
    expTimeMollifierBack_eq_expTimeMollifier_neg]
  exact expTimeMollifier_add h (-b) (-t) (intervalIntegrable_comp_neg hv₁)
    (intervalIntegrable_comp_neg hv₂)

/-- Subtraction linearity of `expTimeMollifier`. -/
theorem expTimeMollifier_sub (h a t : ℝ) {v₁ v₂ : ℝ → ℝ} (hv₁ : IntervalIntegrable v₁ volume a t)
    (hv₂ : IntervalIntegrable v₂ volume a t) :
    expTimeMollifier h a (v₁ - v₂) t = expTimeMollifier h a v₁ t - expTimeMollifier h a v₂ t := by
  rw [sub_eq_add_neg, expTimeMollifier_add h a t hv₁ hv₂.neg, expTimeMollifier_neg,
    ← sub_eq_add_neg]

/-- Subtraction linearity of `expTimeMollifierBack`. -/
theorem expTimeMollifierBack_sub (h b t : ℝ) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IntervalIntegrable v₁ volume t b)
    (hv₂ : IntervalIntegrable v₂ volume t b) :
    expTimeMollifierBack h b (v₁ - v₂) t =
      expTimeMollifierBack h b v₁ t - expTimeMollifierBack h b v₂ t := by
  rw [sub_eq_add_neg, expTimeMollifierBack_add h b t hv₁ hv₂.neg, expTimeMollifierBack_neg,
    ← sub_eq_add_neg]

/-- Almost-everywhere congruence of `expTimeMollifier`. -/
theorem expTimeMollifier_congr_ae {h a t : ℝ} {v₁ v₂ : ℝ → ℝ}
    (hEq : v₁ =ᵐ[volume.restrict (Ioo (min a t) (max a t))] v₂) :
    expTimeMollifier h a v₁ t = expTimeMollifier h a v₂ t := by
  rw [expTimeMollifier_def, expTimeMollifier_def]
  have hEq' : v₁ =ᵐ[volume.restrict (uIoc a t)] v₂ := by
    rwa [uIoc, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine congrArg (h⁻¹ * ·) (intervalIntegral.integral_congr_ae ?_)
  rw [← ae_restrict_iff' measurableSet_uIoc]
  exact hEq'.mono fun _ hs ↦ by rw [hs]

/-- Almost-everywhere congruence of `expTimeMollifierBack`. -/
theorem expTimeMollifierBack_congr_ae {h b t : ℝ} {v₁ v₂ : ℝ → ℝ}
    (hEq : v₁ =ᵐ[volume.restrict (Ioo (min t b) (max t b))] v₂) :
    expTimeMollifierBack h b v₁ t = expTimeMollifierBack h b v₂ t := by
  rw [expTimeMollifierBack_def, expTimeMollifierBack_def]
  have hEq' : v₁ =ᵐ[volume.restrict (uIoc t b)] v₂ := by
    rwa [uIoc, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine congrArg (h⁻¹ * ·) (intervalIntegral.integral_congr_ae ?_)
  rw [← ae_restrict_iff' measurableSet_uIoc]
  exact hEq'.mono fun _ hs ↦ by rw [hs]

/-- Nonnegativity of `expTimeMollifier` for `0 ≤ h` and `a ≤ t`. -/
theorem expTimeMollifier_nonneg {h a t : ℝ} (hh : 0 ≤ h) (hat : a ≤ t) {v : ℝ → ℝ}
    (hv : ∀ᵐ s ∂volume.restrict (Ioo a t), 0 ≤ v s) : 0 ≤ expTimeMollifier h a v t := by
  rw [expTimeMollifier_def, intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo]
  rw [ae_restrict_iff' measurableSet_Ioo] at hv
  exact mul_nonneg (inv_nonneg.mpr hh) (setIntegral_nonneg_ae measurableSet_Ioo (hv.mono fun _ hs
    hs_mem ↦ mul_nonneg (Real.exp_pos _).le (hs hs_mem)))

/-- Nonnegativity of `expTimeMollifierBack` for `0 ≤ h` and `t ≤ b`. -/
theorem expTimeMollifierBack_nonneg {h b t : ℝ} (hh : 0 ≤ h) (htb : t ≤ b) {v : ℝ → ℝ}
    (hv : ∀ᵐ s ∂volume.restrict (Ioo t b), 0 ≤ v s) : 0 ≤ expTimeMollifierBack h b v t := by
  rw [expTimeMollifierBack_def, intervalIntegral.integral_of_le htb, integral_Ioc_eq_integral_Ioo]
  rw [ae_restrict_iff' measurableSet_Ioo] at hv
  exact mul_nonneg (inv_nonneg.mpr hh) (setIntegral_nonneg_ae measurableSet_Ioo (hv.mono fun _ hs
    hs_mem ↦ mul_nonneg (Real.exp_pos _).le (hs hs_mem)))

/-- Monotonicity of `expTimeMollifier` for `0 ≤ h` and `a ≤ t`. -/
theorem expTimeMollifier_mono {h a t : ℝ} (hh : 0 ≤ h) (hat : a ≤ t) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IntervalIntegrable v₁ volume a t) (hv₂ : IntervalIntegrable v₂ volume a t)
    (hle : v₁ ≤ᵐ[volume.restrict (Ioo a t)] v₂) :
    expTimeMollifier h a v₁ t ≤ expTimeMollifier h a v₂ t := by
  rw [← sub_nonneg, ← expTimeMollifier_sub h a t hv₂ hv₁]
  exact expTimeMollifier_nonneg hh hat (hle.mono fun _ hs ↦ sub_nonneg.mpr hs)

/-- Monotonicity of `expTimeMollifierBack` for `0 ≤ h` and `t ≤ b`. -/
theorem expTimeMollifierBack_mono {h b t : ℝ} (hh : 0 ≤ h) (htb : t ≤ b) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IntervalIntegrable v₁ volume t b) (hv₂ : IntervalIntegrable v₂ volume t b)
    (hle : v₁ ≤ᵐ[volume.restrict (Ioo t b)] v₂) :
    expTimeMollifierBack h b v₁ t ≤ expTimeMollifierBack h b v₂ t := by
  rw [← sub_nonneg, ← expTimeMollifierBack_sub h b t hv₂ hv₁]
  exact expTimeMollifierBack_nonneg hh htb (hle.mono fun _ hs ↦ sub_nonneg.mpr hs)

/-- Absolute continuity of `expTimeMollifier h a v` on `[a, b]` for `v ∈ L¹(a, b)`. -/
theorem absolutelyContinuousOnInterval_expTimeMollifier (h : ℝ) {a b : ℝ} (hab : a ≤ b)
    {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo a b)) :
    AbsolutelyContinuousOnInterval (expTimeMollifier h a v) a b := by
  rw [funext (expTimeMollifier_eq_mul_integral h a v)]
  have hw : ContDiffOn ℝ 1 (fun t ↦ h⁻¹ * Real.exp (-t / h)) (uIcc a b) := by fun_prop
  have hint : IntervalIntegrable (fun s ↦ Real.exp (s / h) * v s) volume a b :=
    (intervalIntegrable_of_integrableOn_Ioo hv (left_mem_Icc.mpr hab) (right_mem_Icc.mpr
      hab)).continuousOn_mul (by fun_prop)
  exact hw.absolutelyContinuousOnInterval.mul (hint.absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc)

/-- Absolute continuity of `expTimeMollifierBack h b v` on `[a, b]` for `v ∈ L¹(a, b)`. -/
theorem absolutelyContinuousOnInterval_expTimeMollifierBack (h : ℝ) {a b : ℝ} (hab : a ≤ b)
    {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo a b)) :
    AbsolutelyContinuousOnInterval (expTimeMollifierBack h b v) a b := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-s / h) * v s
  have hint : IntervalIntegrable f volume a b := (intervalIntegrable_of_integrableOn_Ioo hv
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)).continuousOn_mul (by fun_prop)
  have hw : ContDiffOn ℝ 1 (fun t ↦ h⁻¹ * Real.exp (t / h)) (uIcc a b) := by fun_prop
  have hprim := (contDiffOn_const (c := ∫ s in a..b, f s)).absolutelyContinuousOnInterval.sub
    (hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine (hw.absolutelyContinuousOnInterval.mul hprim).congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  dsimp only [Pi.mul_apply]
  rw [expTimeMollifierBack_eq_mul_integral]
  exact congrArg _ (sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab) ht))
    (hint.mono_set
      (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc ht (right_mem_Icc.mpr hab)))).symm)

/-- Continuity of `expTimeMollifier h a v` on `[a, b]` for `v ∈ L¹(a, b)`. -/
theorem continuousOn_expTimeMollifier (h : ℝ) {a b : ℝ} (hab : a ≤ b) {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) : ContinuousOn (expTimeMollifier h a v) (Icc a b) := by
  simpa [uIcc_of_le hab] using
    (absolutelyContinuousOnInterval_expTimeMollifier h hab hv).continuousOn

/-- Continuity of `expTimeMollifierBack h b v` on `[a, b]` for `v ∈ L¹(a, b)`. -/
theorem continuousOn_expTimeMollifierBack (h : ℝ) {a b : ℝ} (hab : a ≤ b) {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) : ContinuousOn (expTimeMollifierBack h b v) (Icc a b) := by
  simpa [uIcc_of_le hab] using
    (absolutelyContinuousOnInterval_expTimeMollifierBack h hab hv).continuousOn

/-! ### 2. Exact ODE derivative and fundamental-theorem-of-calculus identities -/

private lemma hasDerivAt_expTimeMollifier_of_hasDerivAt_integral (h a : ℝ) (v : ℝ → ℝ) (t : ℝ)
    (hF : HasDerivAt (fun u ↦ ∫ s in a..u, Real.exp (s / h) * v s) (Real.exp (t / h) * v t) t) :
    HasDerivAt (expTimeMollifier h a v) (h⁻¹ * (v t - expTimeMollifier h a v t)) t := by
  rcases eq_or_ne h 0 with rfl | hh
  · simpa [funext (expTimeMollifier_zero_left a v)] using hasDerivAt_const t (0 : ℝ)
  · have hlin : HasDerivAt (fun u ↦ -u / h) (-h⁻¹) t :=
      ((hasDerivAt_id' t).neg.div_const h).congr_deriv (by ring)
    have hexp : Real.exp (-t / h) * Real.exp (t / h) = 1 := by
      rw [← Real.exp_add, show -t / h + t / h = 0 by ring, Real.exp_zero]
    refine (((hlin.exp.const_mul h⁻¹).mul hF).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ expTimeMollifier_eq_mul_integral h a v u)
    rw [expTimeMollifier_eq_mul_integral]
    calc _ = h⁻¹ * ((Real.exp (-t / h) * Real.exp (t / h)) * v t -
          h⁻¹ * Real.exp (-t / h) * ∫ s in a..t, Real.exp (s / h) * v s) := by ring
      _ = _ := by rw [hexp, one_mul]

private lemma hasDerivAt_expTimeMollifierBack_of_hasDerivAt_integral (h b : ℝ) (v : ℝ → ℝ) (t : ℝ)
    (hG : HasDerivAt (fun u ↦ ∫ s in u..b, Real.exp (-s / h) * v s)
      (-(Real.exp (-t / h) * v t)) t) :
    HasDerivAt (expTimeMollifierBack h b v) (h⁻¹ * (expTimeMollifierBack h b v t - v t)) t := by
  rcases eq_or_ne h 0 with rfl | hh
  · simpa [funext (expTimeMollifierBack_zero_left b v)] using hasDerivAt_const t (0 : ℝ)
  · have hlin : HasDerivAt (fun u ↦ u / h) h⁻¹ t := by simpa using (hasDerivAt_id' t).div_const h
    have hexp : Real.exp (t / h) * Real.exp (-t / h) = 1 := by
      rw [← Real.exp_add, show t / h + -t / h = 0 by ring, Real.exp_zero]
    refine (((hlin.exp.const_mul h⁻¹).mul hG).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ expTimeMollifierBack_eq_mul_integral h b v u)
    rw [expTimeMollifierBack_eq_mul_integral]
    calc _ = h⁻¹ * (h⁻¹ * Real.exp (t / h) * (∫ s in t..b, Real.exp (-s / h) * v s) -
          (Real.exp (t / h) * Real.exp (-t / h)) * v t) := by ring
      _ = _ := by rw [hexp, one_mul]

/-- Pointwise ODE derivative of `expTimeMollifier` at any continuity point `t` of `v`. -/
theorem hasDerivAt_expTimeMollifier (h a : ℝ) {v : ℝ → ℝ} {t : ℝ}
    (hv : IntervalIntegrable v volume a t) (hmeas : StronglyMeasurableAtFilter v (𝓝 t))
    (hcont : ContinuousAt v t) :
    HasDerivAt (expTimeMollifier h a v) (h⁻¹ * (v t - expTimeMollifier h a v t)) t := by
  rcases hmeas with ⟨s, hs, hsm⟩
  exact hasDerivAt_expTimeMollifier_of_hasDerivAt_integral h a v t
    (intervalIntegral.integral_hasDerivAt_right (hv.continuousOn_mul (by fun_prop)) ⟨s, hs,
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hsm⟩
      ((Continuous.continuousAt (by fun_prop)).mul hcont))

/-- Pointwise ODE derivative of `expTimeMollifier` at an interior continuity point `t ∈ (a, b)`. -/
theorem hasDerivAt_expTimeMollifier_of_mem_Ioo (h : ℝ) {a b t : ℝ} {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) (ht : t ∈ Ioo a b) (hcont : ContinuousAt v t) :
    HasDerivAt (expTimeMollifier h a v) (h⁻¹ * (v t - expTimeMollifier h a v t)) t :=
  have hab : a ≤ b := (ht.1.trans ht.2).le
  hasDerivAt_expTimeMollifier h a
    (intervalIntegrable_of_integrableOn_Ioo hv (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self ht))
    ⟨Ioo a b, Ioo_mem_nhds ht.1 ht.2, hv.aestronglyMeasurable⟩ hcont

/-- Pointwise ODE derivative of `expTimeMollifierBack` at any continuity point `t` of `v`. -/
theorem hasDerivAt_expTimeMollifierBack (h b : ℝ) {v : ℝ → ℝ} {t : ℝ}
    (hv : IntervalIntegrable v volume t b) (hmeas : StronglyMeasurableAtFilter v (𝓝 t))
    (hcont : ContinuousAt v t) :
    HasDerivAt (expTimeMollifierBack h b v) (h⁻¹ * (expTimeMollifierBack h b v t - v t)) t := by
  rcases hmeas with ⟨s, hs, hsm⟩
  exact hasDerivAt_expTimeMollifierBack_of_hasDerivAt_integral h b v t
    (intervalIntegral.integral_hasDerivAt_left (hv.continuousOn_mul (by fun_prop)) ⟨s, hs,
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hsm⟩
      ((Continuous.continuousAt (by fun_prop)).mul hcont))

/-- Pointwise ODE derivative of `expTimeMollifierBack` at an interior continuity point
`t ∈ (a, b)`. -/
theorem hasDerivAt_expTimeMollifierBack_of_mem_Ioo (h : ℝ) {a b t : ℝ} {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) (ht : t ∈ Ioo a b) (hcont : ContinuousAt v t) :
    HasDerivAt (expTimeMollifierBack h b v) (h⁻¹ * (expTimeMollifierBack h b v t - v t)) t :=
  have hab : a ≤ b := (ht.1.trans ht.2).le
  hasDerivAt_expTimeMollifierBack h b
    (intervalIntegrable_of_integrableOn_Ioo hv (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hab))
    ⟨Ioo a b, Ioo_mem_nhds ht.1 ht.2, hv.aestronglyMeasurable⟩ hcont

/-- Almost-everywhere ODE derivative of `expTimeMollifier` on `(a, b)` for `v ∈ L¹(a, b)`. -/
theorem ae_hasDerivAt_expTimeMollifier (h : ℝ) {a b : ℝ} {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt (expTimeMollifier h a v) (h⁻¹ * (v t - expTimeMollifier h a v t)) t := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr hba), Measure.restrict_empty]
    simp
  · have hint : IntervalIntegrable (fun s ↦ Real.exp (s / h) * v s) volume a b :=
      (intervalIntegrable_of_integrableOn_Ioo hv (left_mem_Icc.mpr hab.le)
        (right_mem_Icc.mpr hab.le)).continuousOn_mul (by fun_prop)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hint.ae_hasDerivAt_integral] with t ht ht_mem
    exact hasDerivAt_expTimeMollifier_of_hasDerivAt_integral h a v t (ht
      (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht_mem) a left_mem_uIcc)

/-- Almost-everywhere ODE derivative of `expTimeMollifierBack` on `(a, b)` for `v ∈ L¹(a, b)`. -/
theorem ae_hasDerivAt_expTimeMollifierBack (h : ℝ) {a b : ℝ} {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt (expTimeMollifierBack h b v) (h⁻¹ * (expTimeMollifierBack h b v t - v t)) t := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr hba), Measure.restrict_empty]
    simp
  · let f : ℝ → ℝ := fun s ↦ Real.exp (-s / h) * v s
    have ha_mem := left_mem_Icc.mpr hab.le
    have hb_mem := right_mem_Icc.mpr hab.le
    have hint : IntervalIntegrable f volume a b :=
      (intervalIntegrable_of_integrableOn_Ioo hv ha_mem hb_mem).continuousOn_mul (by fun_prop)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hint.ae_hasDerivAt_integral] with t ht ht_mem
    have ht_uIcc : t ∈ uIcc a b := by
      rw [uIcc_of_le hab.le]
      exact Ioo_subset_Icc_self ht_mem
    have hd_sub : HasDerivAt (fun u ↦ (∫ s in a..b, f s) - ∫ s in a..u, f s) (-f t) t := by
      simpa using (ht ht_uIcc a left_mem_uIcc).const_sub (∫ s in a..b, f s)
    refine hasDerivAt_expTimeMollifierBack_of_hasDerivAt_integral h b v t
      (hd_sub.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with u hu
    have hu_Icc : u ∈ Icc a b := Ioo_subset_Icc_self hu
    exact (sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals (hint.mono_set
      (by rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc ha_mem hu_Icc)) (hint.mono_set
      (by rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc hu_Icc hb_mem))).symm).symm

private lemma sub_eq_intervalIntegral_of_ae_hasDerivAt {a b t₁ t₂ : ℝ} (hab : a ≤ b) {F F' : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval F a b)
    (hderiv : ∀ᵐ s ∂volume.restrict (Ioo a b), HasDerivAt F (F' s) s)
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) : F t₂ - F t₁ = ∫ s in t₁..t₂, F' s := by
  have hac' : AbsolutelyContinuousOnInterval F t₁ t₂ := hac.mono
    (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc ht₁ ht₂)
  rw [← hac'.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hderiv,
    (ae_iff.mpr (by simp) : ∀ᵐ s : ℝ, s ≠ a),
    (ae_iff.mpr (by simp) : ∀ᵐ s : ℝ, s ≠ b)] with s hs hsa hsb hs_mem
  have hs_Icc := (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₁ ht₂)) hs_mem
  exact (hs ⟨lt_of_le_of_ne hs_Icc.1 hsa.symm, lt_of_le_of_ne hs_Icc.2 hsb⟩).deriv

/-- Exact fundamental-theorem-of-calculus identity for `expTimeMollifier` on `[a, b]`. -/
theorem expTimeMollifier_sub_eq_integral (h : ℝ) {a b t₁ t₂ : ℝ} (hab : a ≤ b) {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    expTimeMollifier h a v t₂ - expTimeMollifier h a v t₁ =
      ∫ s in t₁..t₂, h⁻¹ * (v s - expTimeMollifier h a v s) :=
  sub_eq_intervalIntegral_of_ae_hasDerivAt hab
    (absolutelyContinuousOnInterval_expTimeMollifier h hab hv)
    (ae_hasDerivAt_expTimeMollifier h hv) ht₁ ht₂

/-- Exact fundamental-theorem-of-calculus identity for `expTimeMollifierBack` on `[a, b]`. -/
theorem expTimeMollifierBack_sub_eq_integral (h : ℝ) {a b t₁ t₂ : ℝ} (hab : a ≤ b) {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    expTimeMollifierBack h b v t₂ - expTimeMollifierBack h b v t₁ =
      ∫ s in t₁..t₂, h⁻¹ * (expTimeMollifierBack h b v s - v s) :=
  sub_eq_intervalIntegral_of_ae_hasDerivAt hab
    (absolutelyContinuousOnInterval_expTimeMollifierBack h hab hv)
    (ae_hasDerivAt_expTimeMollifierBack h hv) ht₁ ht₂

/-! ### 3. Adjoint duality and zero-boundary integration by parts -/

private lemma integrableOn_expTimeMollifier_mul {h a b : ℝ} {v φ : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) (hφ : IntegrableOn φ (Ioo a b)) :
    IntegrableOn (fun t ↦ expTimeMollifier h a v t * φ t) (Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr hba)]
    exact integrableOn_empty
  · exact integrableOn_continuousOn_mul_Ioo (continuousOn_expTimeMollifier h hab.le hv) hφ

private lemma integrableOn_mul_expTimeMollifierBack {h a b : ℝ} {v φ : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) (hφ : IntegrableOn φ (Ioo a b)) :
    IntegrableOn (fun t ↦ v t * expTimeMollifierBack h b φ t) (Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr hba)]
    exact integrableOn_empty
  · exact IntegrableOn.congr_fun (integrableOn_continuousOn_mul_Ioo
      (continuousOn_expTimeMollifierBack h hab.le hφ) hv) (fun _ _ ↦ mul_comm _ _)
      measurableSet_Ioo

private lemma integrableOn_expTimeMollifier {h a b : ℝ} {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) : IntegrableOn (expTimeMollifier h a v) (Ioo a b) :=
  IntegrableOn.congr_fun
    (integrableOn_expTimeMollifier_mul (h := h) hv (integrableOn_const_Ioo a b 1))
    (fun _ _ ↦ mul_one _) measurableSet_Ioo

/-- Adjoint duality between the forward and backward exponential time mollifiers on `(a, b)`. -/
theorem integral_mul_expTimeMollifierBack_eq (h : ℝ) {a b : ℝ} {v φ : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) (hφ : IntegrableOn φ (Ioo a b)) :
    ∫ t in Ioo a b, v t * expTimeMollifierBack h b φ t =
      ∫ t in Ioo a b, expTimeMollifier h a v t * φ t := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [expTimeMollifier_zero_left, expTimeMollifierBack_zero_left]
  · rcases le_or_gt b a with hba | hab
    · rw [Ioo_eq_empty (not_lt.mpr hba), setIntegral_empty, setIntegral_empty]
    · let U := expTimeMollifier h a v
      let W := expTimeMollifierBack h b φ
      have hibp := (absolutelyContinuousOnInterval_expTimeMollifier h hab.le hv
        |>.integral_mul_deriv_eq_deriv_mul (absolutelyContinuousOnInterval_expTimeMollifierBack h
        hab.le hφ))
      rw [expTimeMollifier_self, expTimeMollifierBack_self, mul_zero, zero_mul, sub_zero, zero_sub,
        intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
      have hL : ∫ t in Ioo a b, U t * deriv W t =
          h⁻¹ * ∫ t in Ioo a b, (U t * W t - U t * φ t) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (ae_hasDerivAt_expTimeMollifierBack
          h hφ)] with t ht ht_mem
        rw [(ht ht_mem).deriv]
        dsimp only [U, W]
        ring
      have hR : ∫ t in Ioo a b, deriv U t * W t =
          h⁻¹ * ∫ t in Ioo a b, (v t * W t - U t * W t) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (ae_hasDerivAt_expTimeMollifier h
          hv)] with t ht ht_mem
        rw [(ht ht_mem).deriv]
        dsimp only [U, W]
        ring
      change ∫ t in Ioo a b, U t * deriv W t = -∫ t in Ioo a b, deriv U t * W t at hibp
      have hiUW : IntegrableOn (fun t ↦ U t * W t) (Ioo a b) := (((continuousOn_expTimeMollifier h
        hab.le hv).mul (continuousOn_expTimeMollifierBack h hab.le hφ)).integrableOn_Icc (μ :=
        volume)).mono_set Ioo_subset_Icc_self
      rw [hL, hR, integral_sub hiUW (integrableOn_expTimeMollifier_mul hv hφ), integral_sub
        (integrableOn_mul_expTimeMollifierBack hv hφ) hiUW] at hibp
      linarith [mul_left_cancel₀ (inv_ne_zero hh) (hibp.trans (mul_neg _ _).symm)]

/-- Zero-boundary integration by parts between `expTimeMollifier` and `expTimeMollifierBack`
whenever `v`, `φ`, and `v * φ` are integrable on `(a, b)`. -/
theorem integral_mul_deriv_expTimeMollifierBack_eq (h : ℝ) {a b : ℝ} {v φ : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) (hφ : IntegrableOn φ (Ioo a b))
    (hvφ : IntegrableOn (fun t ↦ v t * φ t) (Ioo a b)) :
    ∫ t in Ioo a b, v t * (h⁻¹ * (expTimeMollifierBack h b φ t - φ t)) =
      -(∫ t in Ioo a b, (h⁻¹ * (v t - expTimeMollifier h a v t)) * φ t) := by
  have h1 : (fun t ↦ v t * (h⁻¹ * (expTimeMollifierBack h b φ t - φ t))) =
      fun t ↦ h⁻¹ * (v t * expTimeMollifierBack h b φ t - v t * φ t) := funext fun _ ↦ by ring
  have h2 : (fun t ↦ (h⁻¹ * (v t - expTimeMollifier h a v t)) * φ t) =
      fun t ↦ h⁻¹ * (v t * φ t - expTimeMollifier h a v t * φ t) := funext fun _ ↦ by ring
  rw [h1, h2, integral_const_mul, integral_const_mul, integral_sub
    (integrableOn_mul_expTimeMollifierBack hv hφ) hvφ, integral_sub hvφ
    (integrableOn_expTimeMollifier_mul hv hφ), integral_mul_expTimeMollifierBack_eq h hv hφ]
  ring

/-- Zero-boundary integration by parts for `v ∈ L¹(a, b)` and bounded measurable `φ` on `(a, b)`. -/
theorem integral_mul_deriv_expTimeMollifierBack_eq_of_bdd (h : ℝ) {a b M : ℝ} {v φ : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b))
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo a b)))
    (hφ_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), |φ t| ≤ M) :
    ∫ t in Ioo a b, v t * (h⁻¹ * (expTimeMollifierBack h b φ t - φ t)) =
      -(∫ t in Ioo a b, (h⁻¹ * (v t - expTimeMollifier h a v t)) * φ t) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr hba), setIntegral_empty, setIntegral_empty, neg_zero]
  · have hbdd_norm : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖φ t‖ ≤ M :=
      hφ_bdd.mono fun _ ht ↦ (Real.norm_eq_abs _).trans_le ht
    have hφ_int : IntegrableOn φ (Ioo a b) := IntegrableOn.congr_fun ((integrableOn_const_Ioo a b
      1).bdd_mul hφ_meas hbdd_norm) (fun t _ ↦ mul_one (φ t)) measurableSet_Ioo
    have hvφ_int : IntegrableOn (fun t ↦ v t * φ t) (Ioo a b) := IntegrableOn.congr_fun (hv.bdd_mul
      hφ_meas hbdd_norm) (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo
    exact integral_mul_deriv_expTimeMollifierBack_eq h hv hφ_int hvφ_int

/-- Zero-boundary integration by parts for `v, φ ∈ L²(a, b)`. -/
theorem integral_mul_deriv_expTimeMollifierBack_eq_of_memLp (h : ℝ) {a b : ℝ} {v φ : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) (hφ : MemLp φ 2 (volume.restrict (Ioo a b))) :
    ∫ t in Ioo a b, v t * (h⁻¹ * (expTimeMollifierBack h b φ t - φ t)) =
      -(∫ t in Ioo a b, (h⁻¹ * (v t - expTimeMollifier h a v t)) * φ t) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr hba), setIntegral_empty, setIntegral_empty, neg_zero]
  · exact integral_mul_deriv_expTimeMollifierBack_eq h (hv.integrable one_le_two) (hφ.integrable
      one_le_two) (hv.integrable_mul hφ)

/-- Evaluation of `expTimeMollifierBack` at the left endpoint `a` as an `(a, b)` integral. -/
theorem expTimeMollifierBack_eval_left (h : ℝ) {a b : ℝ} (hab : a ≤ b) (φ : ℝ → ℝ) :
    expTimeMollifierBack h b φ a = h⁻¹ * ∫ s in Ioo a b, Real.exp ((a - s) / h) * φ s := by
  rw [expTimeMollifierBack_def, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma tendsto_inv_mul_exp_neg_div {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * Real.exp (-δ / h)) (𝓝[>] 0) (𝓝 0) := by
  have hdiv := Filter.Tendsto.const_mul_atTop hδ tendsto_inv_nhdsGT_zero
  have hexp : Tendsto (fun y : ℝ ↦ δ⁻¹ * (y ^ 1 * Real.exp (-y))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul δ⁻¹
  refine (hexp.comp hdiv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := (mem_Ioi.mp hh).ne'
  simp only [Function.comp_apply, pow_one]
  field_simp [hh0, hδ.ne']

/-- Exponential decay `expTimeMollifierBack h b φ a → 0` as `h → 0⁺` whenever `φ = 0` a.e. on
`(a, a + δ)` (`δ > 0`). -/
theorem tendsto_expTimeMollifierBack_eval_left_zero {a b δ : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioo a b)) (hδ : 0 < δ)
    (hzero : ∀ᵐ s ∂volume.restrict (Ioo a (a + δ)), φ s = 0) :
    Tendsto (fun h ↦ expTimeMollifierBack h b φ a) (𝓝[>] 0) (𝓝 0) := by
  rw [ae_restrict_iff' measurableSet_Ioo] at hzero
  have hlim : Tendsto (fun h : ℝ ↦ (h⁻¹ * Real.exp (-δ / h)) * ∫ s in Ioo a b, |φ s|)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_inv_mul_exp_neg_div hδ).mul_const (∫ s in Ioo a b, |φ s|)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ hlim)
  filter_upwards [self_mem_nhdsWithin] with h hh
  replace hh : 0 < h := mem_Ioi.mp hh
  rw [Real.norm_eq_abs, expTimeMollifierBack_eval_left h hab, abs_mul, abs_of_pos (inv_pos.mpr hh)]
  have hint_ker : IntegrableOn (fun s ↦ Real.exp ((a - s) / h) * φ s) (Ioo a b) :=
    integrableOn_continuousOn_mul_Ioo (by fun_prop) hφ
  have hstep : ∫ s in Ioo a b, |Real.exp ((a - s) / h) * φ s| ≤
      ∫ s in Ioo a b, Real.exp (-δ / h) * |φ s| := by
    refine setIntegral_mono_ae_restrict hint_ker.abs (hφ.abs.const_mul _) ?_
    change ∀ᵐ s ∂volume.restrict (Ioo a b),
      |Real.exp ((a - s) / h) * φ s| ≤ Real.exp (-δ / h) * |φ s|
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hzero] with s hs hs_mem
    rcases lt_or_ge s (a + δ) with hlt | hge
    · rw [hs ⟨hs_mem.1, hlt⟩, mul_zero, abs_zero, mul_zero]
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by linarith) hh.le)) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hstep) (inv_nonneg.mpr
    hh.le)).trans ?_
  rw [integral_const_mul, mul_assoc]

/-! ### 4. Contraction and `L¹`, `L²`, and pointwise convergence as `h → 0⁺` -/

/-- Pointwise modulus bound `|expTimeMollifier h a v t| ≤ expTimeMollifier h a |v| t`. -/
theorem abs_expTimeMollifier_le {h a t : ℝ} (hh : 0 < h) (hat : a ≤ t) (v : ℝ → ℝ) :
    |expTimeMollifier h a v t| ≤ expTimeMollifier h a (fun s ↦ |v s|) t := by
  by_cases hv : IntervalIntegrable v volume a t
  · rw [expTimeMollifier_def, expTimeMollifier_def, abs_mul, abs_of_pos (inv_pos.mpr hh),
      intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
    refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (le_of_eq ?_))
      (inv_nonneg.mpr hh.le)
    refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  · have hzero : ∫ s in a..t, Real.exp ((s - t) / h) * v s = 0 := by
      refine intervalIntegral.integral_undef fun hker ↦ hv ?_
      have heq : v = fun s ↦ Real.exp (-(s - t) / h) * (Real.exp ((s - t) / h) * v s) := by
        ext s
        rw [← mul_assoc, ← Real.exp_add, show -(s - t) / h + (s - t) / h = 0 by ring,
          Real.exp_zero, one_mul]
      exact heq ▸ hker.continuousOn_mul (by fun_prop)
    rw [expTimeMollifier_def, hzero, mul_zero, abs_zero]
    exact expTimeMollifier_nonneg hh.le hat (Eventually.of_forall fun _ ↦ abs_nonneg _)

/-- Pointwise modulus bound `|expTimeMollifierBack h b v t| ≤ expTimeMollifierBack h b |v| t`. -/
theorem abs_expTimeMollifierBack_le {h b t : ℝ} (hh : 0 < h) (htb : t ≤ b) (v : ℝ → ℝ) :
    |expTimeMollifierBack h b v t| ≤ expTimeMollifierBack h b (fun s ↦ |v s|) t := by
  rw [expTimeMollifierBack_eq_expTimeMollifier_neg, expTimeMollifierBack_eq_expTimeMollifier_neg]
  exact abs_expTimeMollifier_le hh (neg_le_neg htb) (fun s ↦ v (-s))

private lemma sub_expTimeMollifier_comp_le {h a t : ℝ} (hh : 0 < h) (hat : a ≤ t) {G g v : ℝ → ℝ}
    (c : ℝ) (hsub : ∀ r s, G r - G s ≤ g r * (r - s)) (hv : IntervalIntegrable v volume a t)
    (hGv : IntervalIntegrable (G ∘ v) volume a t) :
    G c * (1 - Real.exp ((a - t) / h)) - expTimeMollifier h a (G ∘ v) t ≤
      g c * (c * (1 - Real.exp ((a - t) / h)) - expTimeMollifier h a v t) := by
  have hmono : expTimeMollifier h a ((fun _ ↦ G c) - G ∘ v) t ≤
      expTimeMollifier h a (g c • ((fun _ ↦ c) - v)) t :=
    expTimeMollifier_mono hh.le hat ((intervalIntegrable_const (c := G c)).sub hGv)
      (((intervalIntegrable_const (c := c)).sub hv).smul (g c))
      (Eventually.of_forall fun s ↦ hsub c (v s))
  rw [expTimeMollifier_sub h a t intervalIntegrable_const hGv,
    expTimeMollifier_const hh.ne' a (G c) t, expTimeMollifier_smul h a (g c) ((fun _ ↦ c) - v) t,
    expTimeMollifier_sub h a t intervalIntegrable_const hv,
    expTimeMollifier_const hh.ne' a c t] at hmono
  exact hmono

/-- Quadratic Jensen bound `(expTimeMollifier h a v t)² ≤ expTimeMollifier h a (v²) t`. -/
theorem sq_expTimeMollifier_le {h a t : ℝ} (hh : 0 < h) (hat : a ≤ t) {v : ℝ → ℝ}
    (hv : IntervalIntegrable v volume a t)
    (hv2 : IntervalIntegrable (fun s ↦ (v s) ^ 2) volume a t) :
    (expTimeMollifier h a v t) ^ 2 ≤ expTimeMollifier h a (fun s ↦ (v s) ^ 2) t := by
  have h1 := sub_expTimeMollifier_comp_le hh hat (G := fun r ↦ r ^ 2) (g := fun r ↦ 2 * r)
    (expTimeMollifier h a v t) (fun r s ↦ by nlinarith [sq_nonneg (r - s)]) hv hv2
  change (expTimeMollifier h a v t) ^ 2 * (1 - Real.exp ((a - t) / h)) -
      expTimeMollifier h a (fun s ↦ (v s) ^ 2) t ≤
    2 * expTimeMollifier h a v t *
      (expTimeMollifier h a v t * (1 - Real.exp ((a - t) / h)) - expTimeMollifier h a v t) at h1
  linarith [mul_nonneg (sq_nonneg (expTimeMollifier h a v t)) (Real.exp_pos ((a - t) / h)).le]

/-- Quadratic Jensen bound `(expTimeMollifierBack h b v t)² ≤ expTimeMollifierBack h b (v²) t`. -/
theorem sq_expTimeMollifierBack_le {h b t : ℝ} (hh : 0 < h) (htb : t ≤ b) {v : ℝ → ℝ}
    (hv : IntervalIntegrable v volume t b)
    (hv2 : IntervalIntegrable (fun s ↦ (v s) ^ 2) volume t b) :
    (expTimeMollifierBack h b v t) ^ 2 ≤ expTimeMollifierBack h b (fun s ↦ (v s) ^ 2) t := by
  rw [expTimeMollifierBack_eq_expTimeMollifier_neg, expTimeMollifierBack_eq_expTimeMollifier_neg]
  exact sq_expTimeMollifier_le hh (neg_le_neg htb) (intervalIntegrable_comp_neg hv)
    (intervalIntegrable_comp_neg hv2)

private lemma integral_expTimeMollifier_nonneg_le {h a b : ℝ} (hh : 0 < h) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo a b)) (hw_pos : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ w t) :
    ∫ t in Ioo a b, expTimeMollifier h a w t ≤ ∫ t in Ioo a b, w t := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr hba), setIntegral_empty, setIntegral_empty]
  · have h1 := integrableOn_const_Ioo a b 1
    have hdual := integral_mul_expTimeMollifierBack_eq h hw h1
    simp only [mul_one] at hdual
    rw [← hdual]
    refine setIntegral_mono_ae_restrict (integrableOn_mul_expTimeMollifierBack hw h1) hw ?_
    filter_upwards [hw_pos] with t ht_pos
    rw [expTimeMollifierBack_const hh.ne', one_mul]
    exact mul_le_of_le_one_right ht_pos (sub_le_self 1 (Real.exp_pos _).le)

private lemma memLp_two_comp_neg_Ioo {a b : ℝ} {v : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
    MemLp (fun s ↦ v (-s)) 2 (volume.restrict (Ioo (-b) (-a))) :=
  (memLp_two_iff_integrable_sq (integrableOn_comp_neg_Ioo (hv.integrable one_le_two)
    |>.aestronglyMeasurable)).mpr (integrableOn_comp_neg_Ioo hv.integrable_sq)

private lemma memLp_two_expTimeMollifier {h a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo a b)) :
    MemLp (expTimeMollifier h a w) 2 (volume.restrict (Ioo a b)) :=
  have hc := continuousOn_expTimeMollifier h hab hw
  (memLp_two_iff_integrable_sq ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo)).mpr (((hc.pow 2).integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self)

/-- `L¹` contraction of `expTimeMollifier` on `(a, b)` for `0 < h`. -/
theorem integral_abs_expTimeMollifier_le {h a b : ℝ} (hh : 0 < h) {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) :
    ∫ t in Ioo a b, |expTimeMollifier h a v t| ≤ ∫ t in Ioo a b, |v t| := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr hba), setIntegral_empty, setIntegral_empty]
  · refine (setIntegral_mono_on (integrableOn_expTimeMollifier hv).abs
      (integrableOn_expTimeMollifier hv.abs) measurableSet_Ioo fun t ht ↦ abs_expTimeMollifier_le hh
      ht.1.le v).trans ?_
    exact integral_expTimeMollifier_nonneg_le hh hv.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)

/-- `L¹` contraction of `expTimeMollifierBack` on `(a, b)` for `0 < h`. -/
theorem integral_abs_expTimeMollifierBack_le {h a b : ℝ} (hh : 0 < h) {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) :
    ∫ t in Ioo a b, |expTimeMollifierBack h b v t| ≤ ∫ t in Ioo a b, |v t| := by
  rw [← setIntegral_comp_neg_Ioo a b (fun t ↦ |expTimeMollifierBack h b v t|),
    ← setIntegral_comp_neg_Ioo a b (fun t ↦ |v t|)]
  refine (le_of_eq (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_)).trans
    (integral_abs_expTimeMollifier_le hh (integrableOn_comp_neg_Ioo hv))
  rw [expTimeMollifierBack_eq_expTimeMollifier_neg, neg_neg]

/-- `L²` contraction of `expTimeMollifier` on `(a, b)` for `0 < h`. -/
theorem integral_sq_expTimeMollifier_le {h a b : ℝ} (hh : 0 < h) {v : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
    ∫ t in Ioo a b, (expTimeMollifier h a v t) ^ 2 ≤ ∫ t in Ioo a b, (v t) ^ 2 := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioo_eq_empty (not_lt.mpr hba), setIntegral_empty, setIntegral_empty]
  · have hv1 := hv.integrable one_le_two
    have hv2 := hv.integrable_sq
    refine (setIntegral_mono_on (memLp_two_expTimeMollifier (h := h) hab.le hv1).integrable_sq
      (integrableOn_expTimeMollifier hv2) measurableSet_Ioo fun t ht ↦ sq_expTimeMollifier_le hh
      ht.1.le (intervalIntegrable_left_of_mem_Ioo hv1 ht) (intervalIntegrable_left_of_mem_Ioo hv2
      ht)).trans (integral_expTimeMollifier_nonneg_le hh hv2 (Eventually.of_forall fun _ ↦ sq_nonneg
      _))

/-- `L²` contraction of `expTimeMollifierBack` on `(a, b)` for `0 < h`. -/
theorem integral_sq_expTimeMollifierBack_le {h a b : ℝ} (hh : 0 < h) {v : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
    ∫ t in Ioo a b, (expTimeMollifierBack h b v t) ^ 2 ≤ ∫ t in Ioo a b, (v t) ^ 2 := by
  rw [← setIntegral_comp_neg_Ioo a b (fun t ↦ (expTimeMollifierBack h b v t) ^ 2),
    ← setIntegral_comp_neg_Ioo a b (fun t ↦ (v t) ^ 2)]
  refine (le_of_eq (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_)).trans
    (integral_sq_expTimeMollifier_le hh (memLp_two_comp_neg_Ioo hv))
  rw [expTimeMollifierBack_eq_expTimeMollifier_neg, neg_neg]

/-- Pointwise convergence `expTimeMollifier h a v t → v t` as `h → 0⁺` at any interior continuity
point `t ∈ (a, b)`. -/
theorem tendsto_expTimeMollifier_nhds {a b t : ℝ} {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo a b))
    (ht : t ∈ Ioo a b) (hcont : ContinuousAt v t) :
    Tendsto (fun h ↦ expTimeMollifier h a v t) (𝓝[>] 0) (𝓝 (v t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let δ := min (δ₁ / 2) ((t - a) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos (sub_pos.mpr ht.1))
  have hat : a ≤ t := ht.1.le
  have hv_at : IntegrableOn v (Ioo a t) := hv.mono_set (Ioo_subset_Ioo_right ht.2.le)
  let w : ℝ → ℝ := fun s ↦ v s - v t
  let w_near := (Ioo (t - δ) t).indicator w
  let w_far := (Ioo (t - δ) t)ᶜ.indicator w
  have hw_int : IntegrableOn w (Ioo a t) := hv_at.sub (integrableOn_const_Ioo a t (v t))
  have hw_near_int : IntegrableOn w_near (Ioo a t) := hw_int.indicator measurableSet_Ioo
  have hw_far_int : IntegrableOn w_far (Ioo a t) := hw_int.indicator measurableSet_Ioo.compl
  have hfar_lim : Tendsto (fun h ↦ expTimeMollifier h a w_far t) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_expTimeMollifierBack_eval_left_zero (neg_le_neg hat) (integrableOn_comp_neg_Ioo
      hw_far_int) hδ_pos ?_).congr fun h ↦ ?_
    · rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun s hs ↦ indicator_of_notMem (not_not.mpr ⟨by linarith [hs.2],
        by linarith [hs.1]⟩) w
    · have heq_fn : (fun s ↦ w_far (- -s)) = w_far := funext fun s ↦ by rw [neg_neg]
      rw [expTimeMollifierBack_eq_expTimeMollifier_neg, neg_neg, neg_neg, heq_fn]
  have hfar_lim' : Tendsto (fun h ↦ |expTimeMollifier h a w_far t| + |v t| * Real.exp ((a - t) / h))
      (𝓝[>] 0) (𝓝 0) := by
    have hdiv := Filter.Tendsto.const_mul_atTop (sub_pos.mpr ht.1) tendsto_inv_nhdsGT_zero
    have hexp : Tendsto (fun h : ℝ ↦ |v t| * Real.exp ((a - t) / h)) (𝓝[>] 0) (𝓝 0) :=
      ((by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul |v t| :
        Tendsto (fun y ↦ |v t| * Real.exp (-y)) atTop (𝓝 0)).comp hdiv).congr fun h ↦ by
          simp only [Function.comp_apply]
          congr 2
          ring
    simpa using hfar_lim.abs.add hexp
  filter_upwards [(Metric.tendsto_nhds.mp hfar_lim' (ε / 2) (half_pos hε)).and self_mem_nhdsWithin]
    with h ⟨hh_far, hh_pos⟩
  replace hh_pos : 0 < h := mem_Ioi.mp hh_pos
  have ha_mem := left_mem_Icc.mpr hat
  have ht_mem := right_mem_Icc.mpr hat
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hh_far
  rw [Real.dist_eq]
  have hw_sum : v - (fun _ ↦ v t) = w_near + w_far := by
    ext s
    by_cases hs : s ∈ Ioo (t - δ) t <;> simp [w_near, w_far, w, hs]
  have hdecomp : expTimeMollifier h a v t - v t = expTimeMollifier h a w_near t +
      expTimeMollifier h a w_far t - v t * Real.exp ((a - t) / h) := by
    have hc := expTimeMollifier_const hh_pos.ne' a (v t) t
    have hs := expTimeMollifier_sub h a t (v₁ := v) (v₂ := fun _ ↦ v t)
      (intervalIntegrable_of_integrableOn_Ioo hv_at ha_mem ht_mem) intervalIntegrable_const
    have ha := expTimeMollifier_add h a t (intervalIntegrable_of_integrableOn_Ioo hw_near_int ha_mem
      ht_mem) (intervalIntegrable_of_integrableOn_Ioo hw_far_int ha_mem ht_mem)
    rw [← hw_sum] at ha
    linarith
  have hnear_le : |expTimeMollifier h a w_near t| ≤ ε / 2 := by
    refine (abs_expTimeMollifier_le hh_pos hat w_near).trans ?_
    have hle : (fun s ↦ |w_near s|) ≤ᵐ[volume.restrict (Ioo a t)] fun _ ↦ ε / 2 :=
      Eventually.of_forall fun s ↦ by
        by_cases hs : s ∈ Ioo (t - δ) t
        · simp only [w_near, indicator_of_mem hs, w]
          refine (Real.dist_eq (v s) (v t) ▸ hδ₁ ?_).le
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
          linarith [hs.1, min_le_left (δ₁ / 2) ((t - a) / 2)]
        · simp [w_near, indicator_of_notMem hs, (half_pos hε).le]
    refine (expTimeMollifier_mono hh_pos.le hat (intervalIntegrable_of_integrableOn_Ioo
      hw_near_int.abs ha_mem ht_mem) intervalIntegrable_const hle).trans ?_
    rw [expTimeMollifier_const hh_pos.ne']
    exact mul_le_of_le_one_right (half_pos hε).le (sub_le_self 1 (Real.exp_pos _).le)
  have htri : |expTimeMollifier h a v t - v t| ≤ |expTimeMollifier h a w_near t| +
      |expTimeMollifier h a w_far t| + |v t| * Real.exp ((a - t) / h) := by
    rw [hdecomp]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact add_le_add_left (abs_add_le _ _) _
  linarith

/-- Pointwise convergence `expTimeMollifierBack h b v t → v t` as `h → 0⁺` at any interior
continuity point `t ∈ (a, b)`. -/
theorem tendsto_expTimeMollifierBack_nhds {a b t : ℝ} {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo a b))
    (ht : t ∈ Ioo a b) (hcont : ContinuousAt v t) :
    Tendsto (fun h ↦ expTimeMollifierBack h b v t) (𝓝[>] 0) (𝓝 (v t)) := by
  have hneg : -t ∈ Ioo (-b) (-a) := ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩
  have hc : ContinuousAt v (- -t) := by rwa [neg_neg]
  simpa [← expTimeMollifierBack_eq_expTimeMollifier_neg, neg_neg] using
    tendsto_expTimeMollifier_nhds (integrableOn_comp_neg_Ioo hv) hneg (hc.comp
    continuous_neg.continuousAt)

private lemma tendsto_integral_rpow_expTimeMollifier_sub_of_continuous {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : Continuous g) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun h ↦ ∫ t in Ioo a b, |expTimeMollifier h a g t - g t| ^ p) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (g a)).trans (hM a (left_mem_Icc.mpr hab.le))
  have hg_int : IntegrableOn g (Ioo a b) := integrableOn_Ioo_of_continuous hg a b
  have hzero : ∫ _ in Ioo a b, (0 : ℝ) = 0 := by simp
  refine (tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (fun _ ↦ (2 * M) ^ p) ?_ ?_ (integrableOn_const_Ioo a b ((2 * M) ^ p)) ?_).trans
    (by rw [hzero])
  · filter_upwards [self_mem_nhdsWithin] with h _
    refine (ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (zero_le_one.trans
      hp))).aestronglyMeasurable measurableSet_Ioo
    exact (((continuousOn_expTimeMollifier h hab.le hg_int).mono Ioo_subset_Icc_self).sub
      (hg.continuousOn.mono Ioo_subset_Icc_self)).abs
  · filter_upwards [self_mem_nhdsWithin] with h hh
    replace hh : 0 < h := mem_Ioi.mp hh
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hle_M : (fun s ↦ |g s|) ≤ᵐ[volume.restrict (Ioo a t)] fun _ ↦ M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact Real.norm_eq_abs (g s) ▸ hM s ⟨hs.1.le, (hs.2.trans ht.2).le⟩
    have hmoll_le : |expTimeMollifier h a g t| ≤ M :=
      (abs_expTimeMollifier_le hh ht.1.le g).trans ((expTimeMollifier_mono hh.le ht.1.le
        (hg.norm.intervalIntegrable a t) intervalIntegrable_const hle_M).trans
        (by
          rw [expTimeMollifier_const hh.ne']
          exact mul_le_of_le_one_right hM0 (sub_le_self 1 (Real.exp_pos _).le)))
    have hgt_le : |g t| ≤ M := Real.norm_eq_abs (g t) ▸ hM t (Ioo_subset_Icc_self ht)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) (zero_le_one.trans
      hp)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hpt := (tendsto_expTimeMollifier_nhds hg_int ht hg.continuousAt).sub_const (g t)
    simpa [sub_self, Real.zero_rpow (zero_lt_one.trans_le hp).ne'] using hpt.abs.rpow_const (Or.inr
      (zero_le_one.trans hp))

/-- `L¹` convergence `∫_(a,b) |expTimeMollifier h a v t - v t| dt → 0` as `h → 0⁺`. -/
theorem tendsto_integral_abs_expTimeMollifier_sub {a b : ℝ} {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) :
    Tendsto (fun h ↦ ∫ t in Ioo a b, |expTimeMollifier h a v t - v t|) (𝓝[>] 0) (𝓝 0) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty (not_lt.mpr hba)]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let v₀ := (Ioo a b).indicator v
    have hv₀ : Integrable v₀ volume := (integrable_indicator_iff measurableSet_Ioo).mpr hv
    obtain ⟨g, _, hg_err, hg_cont, hg_vol⟩ :=
      hv₀.exists_hasCompactSupport_integral_sub_le (ε := ε / 4) (by positivity)
    have hg_Ioo : ∫ t in Ioo a b, |v t - g t| ≤ ε / 4 := by
      have heq : ∫ t in Ioo a b, |v t - g t| = ∫ t in Ioo a b, ‖v₀ t - g t‖ :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          simp [v₀, indicator_of_mem ht, Real.norm_eq_abs]
      exact heq ▸ (setIntegral_le_integral (hv₀.sub hg_vol).norm (Eventually.of_forall fun _ ↦
        norm_nonneg _)).trans hg_err
    have hg_lim := tendsto_integral_rpow_expTimeMollifier_sub_of_continuous hab hg_cont le_rfl
    simp only [Real.rpow_one] at hg_lim
    filter_upwards [(Metric.tendsto_nhds.mp hg_lim (ε / 2) (half_pos hε)).and self_mem_nhdsWithin]
      with h ⟨hh_g, hh_pos⟩
    replace hh_pos : 0 < h := mem_Ioi.mp hh_pos
    have hg_int : IntegrableOn g (Ioo a b) := integrableOn_Ioo_of_continuous hg_cont a b
    have hi_lhs : IntegrableOn (fun t ↦ |expTimeMollifier h a v t - v t|) (Ioo a b) :=
      ((integrableOn_expTimeMollifier (h := h) hv).sub hv).norm
    have hi1 : IntegrableOn (fun t ↦ |expTimeMollifier h a (v - g) t|) (Ioo a b) :=
      (integrableOn_expTimeMollifier (h := h) (hv.sub hg_int)).norm
    have hi2 : IntegrableOn (fun t ↦ |expTimeMollifier h a g t - g t|) (Ioo a b) :=
      ((integrableOn_expTimeMollifier (h := h) hg_int).sub hg_int).norm
    have hi3 : IntegrableOn (fun t ↦ |g t - v t|) (Ioo a b) := (hg_int.sub hv).norm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      abs_nonneg _)] at hh_g ⊢
    calc ∫ t in Ioo a b, |expTimeMollifier h a v t - v t|
      _ ≤ ∫ t in Ioo a b, (|expTimeMollifier h a (v - g) t| +
            |expTimeMollifier h a g t - g t| + |g t - v t|) := by
          refine setIntegral_mono_on hi_lhs ((hi1.add hi2).add hi3) measurableSet_Ioo fun t ht ↦ ?_
          rw [expTimeMollifier_sub h a t (intervalIntegrable_left_of_mem_Ioo hv ht)
            (intervalIntegrable_left_of_mem_Ioo hg_int ht), show expTimeMollifier h a v t - v t =
            (expTimeMollifier h a v t - expTimeMollifier h a g t) +
                (expTimeMollifier h a g t - g t) + (g t - v t) by ring]
          exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ = (∫ t in Ioo a b, |expTimeMollifier h a (v - g) t|) +
          (∫ t in Ioo a b, |expTimeMollifier h a g t - g t|) + ∫ t in Ioo a b, |v t - g t| := by
          rw [setIntegral_add3 hi1 hi2 hi3, setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
            abs_sub_comm (g t) (v t)]
      _ < ε := by
          linarith [show ∫ t in Ioo a b, |expTimeMollifier h a (v - g) t| ≤
            ∫ t in Ioo a b, |v t - g t| from
              integral_abs_expTimeMollifier_le hh_pos (hv.sub hg_int)]

/-- `L¹` convergence `∫_(a,b) |expTimeMollifierBack h b v t - v t| dt → 0` as `h → 0⁺`. -/
theorem tendsto_integral_abs_expTimeMollifierBack_sub {a b : ℝ} {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) :
    Tendsto (fun h ↦ ∫ t in Ioo a b, |expTimeMollifierBack h b v t - v t|) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_integral_abs_expTimeMollifier_sub (integrableOn_comp_neg_Ioo hv)).congr fun h ↦ ?_
  rw [← setIntegral_comp_neg_Ioo a b (fun t ↦ |expTimeMollifierBack h b v t - v t|)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [expTimeMollifierBack_eq_expTimeMollifier_neg, neg_neg]

/-- `L²` convergence `∫_(a,b) (expTimeMollifier h a v t - v t)² dt → 0` as `h → 0⁺`. -/
theorem tendsto_integral_sq_expTimeMollifier_sub {a b : ℝ} {v : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
    Tendsto (fun h ↦ ∫ t in Ioo a b, (expTimeMollifier h a v t - v t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty (not_lt.mpr hba)]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let v₀ := (Ioo a b).indicator v
    have hv₀_int : Integrable v₀ volume := (integrable_indicator_iff measurableSet_Ioo).mpr
      (hv.integrable one_le_two)
    have hv₀_sq : Integrable (fun x ↦ (v₀ x) ^ 2) volume :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr hv.integrable_sq).congr
        (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ Ioo a b <;> simp [v₀, hx])
    have hv₀ : MemLp v₀ (ENNReal.ofReal 2) volume := by
      rw [ENNReal.ofReal_ofNat]
      exact (memLp_two_iff_integrable_sq hv₀_int.aestronglyMeasurable).mpr hv₀_sq
    obtain ⟨g, _, hg_err, hg_cont, hg_mem⟩ := hv₀.exists_hasCompactSupport_integral_rpow_sub_le
      two_pos (ε := ε / 12) (by positivity)
    have hg_Ioo : ∫ t in Ioo a b, (v t - g t) ^ 2 ≤ ε / 12 := by
      have heq : ∫ t in Ioo a b, (v t - g t) ^ 2 = ∫ t in Ioo a b, ‖v₀ t - g t‖ ^ (2 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp [v₀, indicator_of_mem ht]
      have hmem_sub : MemLp (v₀ - g) 2 volume := by
        simpa [ENNReal.ofReal_ofNat] using hv₀.sub hg_mem
      have hint_rpow : Integrable (fun x ↦ ‖v₀ x - g x‖ ^ (2 : ℝ)) volume :=
        hmem_sub.integrable_sq.congr (Eventually.of_forall fun x ↦ by simp)
      exact heq ▸ (setIntegral_le_integral hint_rpow (Eventually.of_forall fun _ ↦ Real.rpow_nonneg
        (norm_nonneg _) 2)).trans hg_err
    have hg_lim' : Tendsto (fun h ↦ ∫ t in Ioo a b, (expTimeMollifier h a g t - g t) ^ 2) (𝓝[>] 0)
        (𝓝 0) :=
      (tendsto_integral_rpow_expTimeMollifier_sub_of_continuous hab hg_cont
        (by norm_num : (1 : ℝ) ≤ 2)).congr fun h ↦
          setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [Real.rpow_two, sq_abs]
    filter_upwards [(Metric.tendsto_nhds.mp hg_lim' (ε / 6) (by positivity)).and
      self_mem_nhdsWithin] with h ⟨hh_g, hh_pos⟩
    replace hh_pos : 0 < h := mem_Ioi.mp hh_pos
    have hg_mem_Ioo : MemLp g 2 (volume.restrict (Ioo a b)) :=
      (by simpa [ENNReal.ofReal_ofNat] using hg_mem : MemLp g 2 volume).restrict (Ioo a b)
    have hv1 := hv.integrable one_le_two
    have hg1 := hg_mem_Ioo.integrable one_le_two
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      sq_nonneg _)] at hh_g ⊢
    have hi_lhs : IntegrableOn (fun t ↦ (expTimeMollifier h a v t - v t) ^ 2) (Ioo a b) :=
      ((memLp_two_expTimeMollifier (h := h) hab.le hv1).sub hv).integrable_sq
    have hi1 : IntegrableOn (fun t ↦ 3 * (expTimeMollifier h a (v - g) t) ^ 2) (Ioo a b) :=
      (memLp_two_expTimeMollifier (h := h) hab.le (hv1.sub hg1)).integrable_sq.const_mul 3
    have hi2 : IntegrableOn (fun t ↦ 3 * (expTimeMollifier h a g t - g t) ^ 2) (Ioo a b) :=
      ((memLp_two_expTimeMollifier (h := h) hab.le hg1).sub hg_mem_Ioo).integrable_sq.const_mul 3
    have hi3 : IntegrableOn (fun t ↦ 3 * (g t - v t) ^ 2) (Ioo a b) := (hg_mem_Ioo.sub
      hv).integrable_sq.const_mul 3
    have hsymm : ∫ t in Ioo a b, (g t - v t) ^ 2 = ∫ t in Ioo a b, (v t - g t) ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    calc ∫ t in Ioo a b, (expTimeMollifier h a v t - v t) ^ 2
      _ ≤ ∫ t in Ioo a b, (3 * (expTimeMollifier h a (v - g) t) ^ 2 +
            3 * (expTimeMollifier h a g t - g t) ^ 2 + 3 * (g t - v t) ^ 2) := by
          refine setIntegral_mono_on hi_lhs ((hi1.add hi2).add hi3) measurableSet_Ioo fun t ht ↦ ?_
          rw [expTimeMollifier_sub h a t (intervalIntegrable_left_of_mem_Ioo hv1 ht)
            (intervalIntegrable_left_of_mem_Ioo hg1 ht)]
          set x := expTimeMollifier h a v t - expTimeMollifier h a g t
          set y := expTimeMollifier h a g t - g t
          set z := g t - v t
          rw [show expTimeMollifier h a v t - v t = x + y + z by ring]
          nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
      _ = 3 * (∫ t in Ioo a b, (expTimeMollifier h a (v - g) t) ^ 2) +
          3 * (∫ t in Ioo a b, (expTimeMollifier h a g t - g t) ^ 2) +
          3 * ∫ t in Ioo a b, (v t - g t) ^ 2 := by
          rw [setIntegral_add3 hi1 hi2 hi3, integral_const_mul, integral_const_mul,
            integral_const_mul, hsymm]
      _ < ε := by
          linarith [show ∫ t in Ioo a b, (expTimeMollifier h a (v - g) t) ^ 2 ≤ ∫ t in Ioo a b, (v t
            - g t) ^ 2 from integral_sq_expTimeMollifier_le hh_pos (hv.sub hg_mem_Ioo)]

/-- `L²` convergence `∫_(a,b) (expTimeMollifierBack h b v t - v t)² dt → 0` as `h → 0⁺`. -/
theorem tendsto_integral_sq_expTimeMollifierBack_sub {a b : ℝ} {v : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
    Tendsto (fun h ↦ ∫ t in Ioo a b, (expTimeMollifierBack h b v t - v t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_integral_sq_expTimeMollifier_sub (memLp_two_comp_neg_Ioo hv)).congr fun h ↦ ?_
  rw [← setIntegral_comp_neg_Ioo a b (fun t ↦ (expTimeMollifierBack h b v t - v t) ^ 2)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [expTimeMollifierBack_eq_expTimeMollifier_neg, neg_neg]

/-! ### 5. Convex-primitive monotonicity and Lipschitz time-cutoff bounds -/

private lemma monotone_of_subgradient {G g : ℝ → ℝ} (hsub : ∀ r s, G r - G s ≤ g r * (r - s)) :
    Monotone g := by
  intro r s hrs
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · exact le_rfl
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      (by linarith [hsub s r, hsub r s] : 0 ≤ (g s - g r) * (s - r)) (sub_pos.mpr hlt))

private lemma abs_apply_le_of_monotone {g : ℝ → ℝ} (hg : Monotone g) {x a b : ℝ} (hax : a ≤ x)
    (hxb : x ≤ b) : |g x| ≤ max |g a| |g b| :=
  abs_le.mpr ⟨by linarith [hg hax, neg_abs_le (g a), le_max_left |g a| |g b|],
    by linarith [hg hxb, le_abs_self (g b), le_max_right |g a| |g b|]⟩

private lemma continuous_of_subgradient {G g : ℝ → ℝ} (hsub : ∀ r s, G r - G s ≤ g r * (r - s)) :
    Continuous G := by
  have hmono := monotone_of_subgradient hsub
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L := max |g (x₀ - 1)| |g (x₀ + 1)| + 1
  have hL : 0 < L := by positivity
  refine ⟨min 1 (ε / L), lt_min one_pos (div_pos hε hL), fun {x} hx ↦ ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hx_le := abs_le.mp (hx.le.trans (min_le_left _ _))
  have hgx := abs_apply_le_of_monotone hmono (by linarith [hx_le.1] : x₀ - 1 ≤ x)
    (by linarith [hx_le.2] : x ≤ x₀ + 1)
  have hgx₀ := abs_apply_le_of_monotone hmono (sub_le_self x₀ zero_le_one) (le_add_of_nonneg_right
    zero_le_one)
  have hub₁ : G x - G x₀ ≤ L * |x - x₀| :=
    (hsub x x₀).trans ((le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (x - x₀)]))
  have hub₂ : G x₀ - G x ≤ L * |x - x₀| := (hsub x₀ x).trans ((le_abs_self _).trans
    (by rw [abs_mul, abs_sub_comm]; nlinarith [abs_nonneg (x - x₀)]))
  exact (abs_sub_le_iff.mpr ⟨hub₁, hub₂⟩).trans_lt ((lt_div_iff₀' hL).mp (hx.trans_le (min_le_right
    _ _)))

/-- Pointwise convex Jensen inequality for `expTimeMollifier` (`0 < h`, `a ≤ t`):
`G (expTimeMollifier h a v t) ≤ expTimeMollifier h a (G ∘ v) t + exp ((a - t) / h) * G 0`. -/
theorem apply_expTimeMollifier_le {h a t : ℝ} (hh : 0 < h) (hat : a ≤ t) {G g v : ℝ → ℝ}
    (hsub : ∀ r s, G r - G s ≤ g r * (r - s)) (hv : IntervalIntegrable v volume a t)
    (hGv : IntervalIntegrable (G ∘ v) volume a t) :
    G (expTimeMollifier h a v t) ≤
      expTimeMollifier h a (G ∘ v) t + Real.exp ((a - t) / h) * G 0 := by
  set c := expTimeMollifier h a v t
  set q := Real.exp ((a - t) / h)
  have h1 := sub_expTimeMollifier_comp_le hh hat c hsub hv hGv
  have h0 := mul_le_mul_of_nonneg_left (hsub c 0) (Real.exp_pos ((a - t) / h)).le
  linarith [show G c * (1 - q) + q * (G c - G 0) = G c - q * G 0 by ring,
    show g c * (c * (1 - q) - c) + q * (g c * (c - 0)) = 0 by ring]

/-- Pointwise convex-primitive lower bound for the shifted exponential time mollifier
`w_h(t) = expTimeMollifier h a v t + k * exp ((a - t) / h)` (`0 < h`, `a ≤ t`, `G k = 0`). -/
theorem le_mul_sub_expTimeMollifier_add_exp {h a t k : ℝ} (hh : 0 < h) (hat : a ≤ t)
    {G g v : ℝ → ℝ} (hGk : G k = 0) (hsub : ∀ r s, G r - G s ≤ g r * (r - s))
    (hv : IntervalIntegrable v volume a t) (hGv : IntervalIntegrable (G ∘ v) volume a t) :
    h⁻¹ * (G (v t) - expTimeMollifier h a (G ∘ v) t) ≤
      h⁻¹ * (v t - (expTimeMollifier h a v t + k * Real.exp ((a - t) / h))) * g (v t) := by
  set q := Real.exp ((a - t) / h)
  have hmono := sub_expTimeMollifier_comp_le hh hat (v t) hsub hv hGv
  have hk : q * G (v t) ≤ q * (g (v t) * (v t - k)) := by
    simpa [hGk] using mul_le_mul_of_nonneg_left (hsub (v t) k) (Real.exp_pos ((a - t) / h)).le
  have hcore : G (v t) - expTimeMollifier h a (G ∘ v) t ≤
      (v t - (expTimeMollifier h a v t + k * q)) * g (v t) := by
    linarith [show G (v t) * (1 - q) = G (v t) - q * G (v t) by ring,
      show g (v t) * (v t * (1 - q) - expTimeMollifier h a v t) + q * (g (v t) * (v t - k)) =
        (v t - (expTimeMollifier h a v t + k * q)) * g (v t) by ring]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hcore (inv_nonneg.mpr hh.le)

private lemma integrableOn_comp_of_bdd {a b M : ℝ} {v F : ℝ → ℝ} (hF : Continuous F)
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo a b)))
    (hv_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), |v t| ≤ M) :
    IntegrableOn (F ∘ v) (Ioo a b) := by
  let M₀ := max M 0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF.continuousOn (s := Icc (-M₀) M₀))
  refine IntegrableOn.congr_fun ((integrableOn_const_Ioo a b 1).bdd_mul (c := C)
    (hF.comp_aestronglyMeasurable hv_meas) ?_) (fun t _ ↦ mul_one (F (v t))) measurableSet_Ioo
  filter_upwards [hv_bdd] with t ht
  exact hC (v t) (abs_le.mp (ht.trans (le_max_left M 0)))

/-- Integrated `h → 0⁺` convex-primitive lower bound for any nonnegative Lipschitz cutoff `η`
compactly supported in `[a + δ, b - δ]` (`0 < δ`). -/
theorem neg_integral_deriv_mul_le_of_lipschitzOnWith {a b δ k M L : ℝ} {K : ℝ≥0} (hab : a < b)
    (hδ : 0 < δ) {G g v η : ℝ → ℝ} (hGk : G k = 0)
    (hsub : ∀ r s, G r - G s ≤ g r * (r - s))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo a b)))
    (hv_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), |v t| ≤ M)
    (hη_lip : LipschitzOnWith K η (Icc a b)) (hη_nonneg : ∀ t ∈ Ioo a b, 0 ≤ η t)
    (hη_supp : Function.support η ⊆ Icc (a + δ) (b - δ))
    (hL : ∀ᶠ h in 𝓝[>] 0,
      ∫ t in Ioo a b, η t * (h⁻¹ * (v t - expTimeMollifier h a v t)) * g (v t) ≤ L) :
    -(∫ t in Ioo a b, deriv η t * G (v t)) ≤ L := by
  have hG_cont := continuous_of_subgradient hsub
  have hg_mono := monotone_of_subgradient hsub
  let M₀ := max M 0
  have hv_int : IntegrableOn v (Ioo a b) :=
    integrableOn_comp_of_bdd (v := v) (F := id) continuous_id hv_meas hv_bdd
  have hGv_int := integrableOn_comp_of_bdd hG_cont hv_meas hv_bdd
  have hg_meas : AEStronglyMeasurable (g ∘ v) (volume.restrict (Ioo a b)) :=
    (hg_mono.measurable.comp_aemeasurable hv_meas.aemeasurable).aestronglyMeasurable
  let Cg := max |g (-M₀)| |g M₀|
  have hgv_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖(g ∘ v) t‖ ≤ Cg := by
    filter_upwards [hv_bdd] with t ht
    have ht' := abs_le.mp (ht.trans (le_max_left M 0))
    exact (Real.norm_eq_abs _).trans_le (abs_apply_le_of_monotone hg_mono ht'.1 ht'.2)
  have hgv_int : IntegrableOn (g ∘ v) (Ioo a b) := IntegrableOn.congr_fun ((integrableOn_const_Ioo a
    b 1).bdd_mul hg_meas hgv_bdd) (fun t _ ↦ mul_one (g (v t))) measurableSet_Ioo
  have hη_ac := (uIcc_of_le hab.le ▸ hη_lip).absolutelyContinuousOnInterval
  obtain ⟨Cη, hCη⟩ := isCompact_Icc.exists_bound_of_continuousOn hη_lip.continuousOn
  have hηgv_int := integrableOn_continuousOn_mul_Ioo hη_lip.continuousOn hgv_int
  have hηa : η a = 0 := Function.notMem_support.mp fun ha ↦ by linarith [(hη_supp ha).1]
  have hηb : η b = 0 := Function.notMem_support.mp fun hb ↦ by linarith [(hη_supp hb).2]
  have hzero_ae : ∀ᵐ s ∂volume.restrict (Ioo a (a + δ)), η s * g (v s) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs0 : η s = 0 := Function.notMem_support.mp fun hmem ↦ by linarith [(hη_supp hmem).1, hs.2]
    rw [hs0, zero_mul]
  have herr_lim : Tendsto (fun h ↦ k * expTimeMollifierBack h b (fun t ↦ η t * g (v t)) a)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_expTimeMollifierBack_eval_left_zero hab.le hηgv_int hδ hzero_ae).const_mul
      k
  have hdη_meas : AEStronglyMeasurable (deriv η) (volume.restrict (Ioo a b)) :=
    (measurable_deriv η).aestronglyMeasurable
  have hdη_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖deriv η t‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hη_lip
  have hlhs_lim : Tendsto (fun h ↦ -(∫ t in Ioo a b, deriv η t * expTimeMollifier h a (G ∘ v) t))
      (𝓝[>] 0) (𝓝 (-(∫ t in Ioo a b, deriv η t * G (v t)))) := by
    refine Tendsto.neg (tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr ?_))
    have hbound : Tendsto (fun h ↦ (K : ℝ) *
        ∫ t in Ioo a b, |expTimeMollifier h a (G ∘ v) t - G (v t)|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_integral_abs_expTimeMollifier_sub hGv_int).const_mul (K : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [self_mem_nhdsWithin] with h _
    have hmoll_int := integrableOn_expTimeMollifier (h := h) hGv_int
    have hi1 : IntegrableOn (fun t ↦ deriv η t * expTimeMollifier h a (G ∘ v) t) (Ioo a b) :=
      hmoll_int.bdd_mul hdη_meas hdη_bdd
    have hi2 : IntegrableOn (fun t ↦ deriv η t * G (v t)) (Ioo a b) :=
      hGv_int.bdd_mul hdη_meas hdη_bdd
    rw [← integral_sub hi1 hi2, Real.norm_eq_abs]
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict (hi1.sub hi2).abs
      ((hmoll_int.sub hGv_int).abs.const_mul (K : ℝ)) ?_
    filter_upwards [hdη_bdd] with t ht
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (Real.norm_eq_abs (deriv η t) ▸ ht) (abs_nonneg _)
  have hrhs_lim : Tendsto (fun h ↦ L - k * expTimeMollifierBack h b (fun t ↦ η t * g (v t)) a)
      (𝓝[>] 0) (𝓝 L) := by
    simpa using tendsto_const_nhds.sub herr_lim
  refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
  filter_upwards [hL, self_mem_nhdsWithin] with h hhL hh_pos
  replace hh_pos : 0 < h := mem_Ioi.mp hh_pos
  have hibp := hη_ac.integral_mul_deriv_eq_deriv_mul
    (absolutelyContinuousOnInterval_expTimeMollifier h hab.le hGv_int)
  rw [hηa, hηb, zero_mul, zero_mul, sub_zero, zero_sub, intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at hibp
  have hibp' : -(∫ t in Ioo a b, deriv η t * expTimeMollifier h a (G ∘ v) t) =
      ∫ t in Ioo a b, η t * (h⁻¹ * (G (v t) - expTimeMollifier h a (G ∘ v) t)) := by
    rw [← hibp]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (ae_hasDerivAt_expTimeMollifier h
      hGv_int)] with t ht ht_mem
    rw [(ht ht_mem).deriv]
    rfl
  rw [hibp']
  have hi_G : IntegrableOn (fun t ↦ η t * (h⁻¹ * (G (v t) - expTimeMollifier h a (G ∘ v) t)))
      (Ioo a b) :=
    integrableOn_continuousOn_mul_Ioo hη_lip.continuousOn
      ((hGv_int.sub (integrableOn_expTimeMollifier (h := h) hGv_int)).const_mul h⁻¹)
  have hi_v : IntegrableOn (fun t ↦ η t * (h⁻¹ * (v t - expTimeMollifier h a v t)) * g (v t))
      (Ioo a b) :=
    IntegrableOn.congr_fun ((((hv_int.sub (integrableOn_expTimeMollifier (h := h)
      hv_int)).const_mul h⁻¹).bdd_mul hηgv_int.aestronglyMeasurable (by
        filter_upwards [hgv_bdd, ae_restrict_mem measurableSet_Ioo] with t hgt ht
        rw [norm_mul]
        exact mul_le_mul (hCη t (Ioo_subset_Icc_self ht)) hgt (norm_nonneg _)
          ((norm_nonneg _).trans (hCη t (Ioo_subset_Icc_self ht))))))
      (fun _ _ ↦ by dsimp; ring) measurableSet_Ioo
  have hi_err : IntegrableOn (fun t ↦ k * h⁻¹ * (Real.exp ((a - t) / h) * (η t * g (v t))))
      (Ioo a b) :=
    (integrableOn_continuousOn_mul_Ioo (by fun_prop) hηgv_int).const_mul (k * h⁻¹)
  calc ∫ t in Ioo a b, η t * (h⁻¹ * (G (v t) - expTimeMollifier h a (G ∘ v) t))
    _ ≤ ∫ t in Ioo a b, (η t * (h⁻¹ * (v t - expTimeMollifier h a v t)) * g (v t) -
          k * h⁻¹ * (Real.exp ((a - t) / h) * (η t * g (v t)))) := by
        refine setIntegral_mono_on hi_G (hi_v.sub hi_err) measurableSet_Ioo fun t ht ↦ ?_
        have hpt := le_mul_sub_expTimeMollifier_add_exp hh_pos ht.1.le hGk hsub
          (intervalIntegrable_left_of_mem_Ioo hv_int ht)
          (intervalIntegrable_left_of_mem_Ioo hGv_int ht)
        linarith [mul_le_mul_of_nonneg_left hpt (hη_nonneg t ht)]
    _ = (∫ t in Ioo a b, η t * (h⁻¹ * (v t - expTimeMollifier h a v t)) * g (v t)) -
          k * expTimeMollifierBack h b (fun t ↦ η t * g (v t)) a := by
        rw [integral_sub hi_v hi_err, integral_const_mul, expTimeMollifierBack_eval_left h hab.le]
        ring
    _ ≤ L - k * expTimeMollifierBack h b (fun t ↦ η t * g (v t)) a := by linarith

/-- Integrated `h → 0⁺` convex-primitive lower bound for any `C¹` nonnegative cutoff `η`
compactly supported in `[a + δ, b - δ]` (`0 < δ`). -/
theorem neg_integral_deriv_mul_le_of_eventually_le {a b δ k M L : ℝ} (hab : a < b) (hδ : 0 < δ)
    {G g v η : ℝ → ℝ} (hGk : G k = 0) (hsub : ∀ r s, G r - G s ≤ g r * (r - s))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo a b)))
    (hv_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), |v t| ≤ M)
    (hη_c1 : ContDiffOn ℝ 1 η (Icc a b)) (hη_nonneg : ∀ t ∈ Ioo a b, 0 ≤ η t)
    (hη_supp : Function.support η ⊆ Icc (a + δ) (b - δ))
    (hL : ∀ᶠ h in 𝓝[>] 0,
      ∫ t in Ioo a b, η t * (h⁻¹ * (v t - expTimeMollifier h a v t)) * g (v t) ≤ L) :
    -(∫ t in Ioo a b, deriv η t * G (v t)) ≤ L := by
  obtain ⟨K, hK⟩ := hη_c1.exists_lipschitzOnWith (by decide) (convex_Icc a b) isCompact_Icc
  exact neg_integral_deriv_mul_le_of_lipschitzOnWith hab hδ hGk hsub hv_meas hv_bdd hK hη_nonneg
    hη_supp hL

/-! ### 6. Non-vacuity witness on `(0, 1)` -/

/-- Active positivity witness on `(0, 1)` showing both `expTimeMollifier` and
`expTimeMollifierBack` are strictly positive at `t = 1 / 2` for `v = 1` and `h = 1`. -/
theorem exists_expTimeMollifier_pos_on_unit_interval :
    0 < expTimeMollifier 1 0 (fun _ ↦ 1) (1 / 2) ∧
      0 < expTimeMollifierBack 1 1 (fun _ ↦ 1) (1 / 2) := by
  rw [expTimeMollifier_const one_ne_zero, expTimeMollifierBack_const one_ne_zero]
  norm_num

end PaperLib.PDE
