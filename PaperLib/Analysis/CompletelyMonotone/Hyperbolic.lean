module

public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.CompletelyMonotone.OpenClosure
import TauCeti.Analysis.CompletelyMonotone.Power
import TauCeti.Analysis.CompletelyMonotone.Reparametrization
import TauCeti.Probability.Distributions.InverseGaussian.Transforms

/-!
# Hyperbolically Completely Monotone Functions and Hyperbolic Bessel Kernels

This module develops the real-variable theory of hyperbolically completely monotone (HCM) functions
on `(0, ∞)`, establishes elementary HCM families and positive/negative witnesses, and constructs the
hyperbolic Bessel–Laplace integral kernel, measure, moments, and real Laplace representation. For
the complex right-half-plane extension and the sector-analytic Strong-HCM to Thorin–Bernstein
theorem, see `PaperLib.Analysis.CompletelyMonotone.HyperbolicLaplace`.

## Main declarations

* `TauCeti.hyperbolicFactor`, `TauCeti.hyperbolicProd`,
  `TauCeti.IsHyperbolicallyCompletelyMonotone`: hyperbolic factor $v(w) = (w + \sqrt{w^2 - 4})/2$,
  hyperbolic product $H_f(u, w) = f(u v(w)) f(u / v(w))$, and HCM predicate with closure lemmas.
* `TauCeti.isHyperbolicallyCompletelyMonotone_const`, `_rpow`, `_exp_neg_mul`, `_exp_neg_div`,
  `_add_rpow_neg`, `_exp_neg_id`, `TauCeti.not_isHyperbolicallyCompletelyMonotone_one_add_log_sq`:
  elementary HCM families and positive/negative witnesses.
* `TauCeti.integral_exp_neg_hyperbolic_div`, `TauCeti.exp_neg_mul_sqrt_eq_integral_rpow_exp`,
  `TauCeti.hyperbolicBesselKernel`, `TauCeti.hyperbolicBesselMeasure`,
  `TauCeti.integrableOn_pow_mul_exp_neg_add_inv_div`,
  `TauCeti.integrableOn_pow_mul_hyperbolicBesselKernel`,
  `TauCeti.integrable_pow_hyperbolicBesselMeasure`,
  `TauCeti.integral_exp_neg_sqrt_hyperbolic_eq_laplace`,
  `TauCeti.isCompletelyMonotone_integral_exp_neg_sqrt_hyperbolic`,
  `TauCeti.representsLaplace_hyperbolicBesselMeasure`,
  `TauCeti.exists_representsLaplace_hyperbolicKernel`:
  hyperbolic Bessel–Laplace kernel, measure, polynomial moments, and real Laplace representations.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Hyperbolic factor, hyperbolic product, and HCM predicate -/

/-- The upper hyperbolic factor $v(w) = (w + \sqrt{w^2 - 4}) / 2$. -/
def hyperbolicFactor (w : ℝ) : ℝ := (w + Real.sqrt (w ^ 2 - 4)) / 2

/-- Definitional unfolding of `hyperbolicFactor`. -/
theorem hyperbolicFactor_def (w : ℝ) :
    hyperbolicFactor w = (w + Real.sqrt (w ^ 2 - 4)) / 2 := by rfl

/-- At `w = 2`, the hyperbolic factor evaluates to `1`. -/
@[simp, grind =] theorem hyperbolicFactor_two : hyperbolicFactor 2 = 1 := by
  rw [hyperbolicFactor_def]; norm_num

/-- For `2 ≤ w`, `1 ≤ hyperbolicFactor w`. -/
theorem one_le_hyperbolicFactor {w : ℝ} (hw : 2 ≤ w) : 1 ≤ hyperbolicFactor w := by
  rw [hyperbolicFactor_def]; linarith [Real.sqrt_nonneg (w ^ 2 - 4)]

/-- For `2 ≤ w`, `0 < hyperbolicFactor w`. -/
theorem hyperbolicFactor_pos {w : ℝ} (hw : 2 ≤ w) : 0 < hyperbolicFactor w :=
  lt_of_lt_of_le zero_lt_one (one_le_hyperbolicFactor hw)

/-- For `2 ≤ w`, `hyperbolicFactor w` satisfies `v + v⁻¹ = w`. -/
theorem hyperbolicFactor_add_inv {w : ℝ} (hw : 2 ≤ w) :
    hyperbolicFactor w + (hyperbolicFactor w)⁻¹ = w := by
  have hvpos := hyperbolicFactor_pos hw
  have hprod : hyperbolicFactor w * ((w - Real.sqrt (w ^ 2 - 4)) / 2) = 1 := by
    rw [hyperbolicFactor_def]; nlinarith [Real.sq_sqrt (show 0 ≤ w ^ 2 - 4 by nlinarith)]
  have hinv : (hyperbolicFactor w)⁻¹ = (w - Real.sqrt (w ^ 2 - 4)) / 2 := by
    field_simp [hvpos.ne']; linarith
  rw [hinv, hyperbolicFactor_def]; ring

/-- For `1 ≤ v`, `hyperbolicFactor (v + v⁻¹) = v`. -/
theorem hyperbolicFactor_add_inv_eq {v : ℝ} (hv : 1 ≤ v) :
    hyperbolicFactor (v + v⁻¹) = v := by
  have hvpos : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hsub : 0 ≤ v - v⁻¹ :=
    sub_nonneg.mpr ((inv_le_iff_one_le_mul₀ hvpos).mpr (by nlinarith))
  have hsq : (v + v⁻¹) ^ 2 - 4 = (v - v⁻¹) ^ 2 := by field_simp [hvpos.ne']; ring
  rw [hyperbolicFactor_def, hsq, Real.sqrt_sq hsub]; ring

/-- The hyperbolic product $H_f(u, w) = f(u \, v(w)) \, f(u / v(w))$ associated to `f`. -/
def hyperbolicProd (f : ℝ → ℝ) (u w : ℝ) : ℝ :=
  f (u * hyperbolicFactor w) * f (u / hyperbolicFactor w)

/-- Definitional unfolding of `hyperbolicProd`. -/
theorem hyperbolicProd_def (f : ℝ → ℝ) :
    hyperbolicProd f = fun u w ↦ f (u * hyperbolicFactor w) * f (u / hyperbolicFactor w) := by rfl

/-- Pointwise evaluation formula for `hyperbolicProd`. -/
@[simp, grind =] theorem hyperbolicProd_apply (f : ℝ → ℝ) (u w : ℝ) :
    hyperbolicProd f u w = f (u * hyperbolicFactor w) * f (u / hyperbolicFactor w) := by rfl

/-- At `w = 2`, the hyperbolic product equals `f u * f u`. -/
theorem hyperbolicProd_two (f : ℝ → ℝ) (u : ℝ) :
    hyperbolicProd f u 2 = f u * f u := by simp

/-- For every `v > 0`, `hyperbolicProd f u (v + v⁻¹) = f (u * v) * f (u / v)`. -/
theorem hyperbolicProd_eq_of_pos (f : ℝ → ℝ) {u v : ℝ} (hv : 0 < v) :
    hyperbolicProd f u (v + v⁻¹) = f (u * v) * f (u / v) := by
  rcases le_total 1 v with hv1 | hv1
  · rw [hyperbolicProd_apply, hyperbolicFactor_add_inv_eq hv1]
  · rw [hyperbolicProd_apply, show v + v⁻¹ = v⁻¹ + (v⁻¹)⁻¹ by rw [inv_inv, add_comm],
      hyperbolicFactor_add_inv_eq ((one_le_inv₀ hv).mpr hv1), div_inv_eq_mul, ← div_eq_mul_inv,
      mul_comm]

/-- A function `f : ℝ → ℝ` is **hyperbolically completely monotone (HCM)** if `0 ≤ f` on `(0, ∞)`
and `t ↦ hyperbolicProd f u (t + 2)` is continuous on `[0, ∞)` and completely monotone on `(0, ∞)`
for every `u > 0`. -/
def IsHyperbolicallyCompletelyMonotone (f : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → 0 ≤ f t) ∧
    ∀ u : ℝ, 0 < u →
      IsContinuousCompletelyMonotoneOnIoi (fun t : ℝ ↦ hyperbolicProd f u (t + 2))

/-- Definitional unfolding of `IsHyperbolicallyCompletelyMonotone`. -/
theorem isHyperbolicallyCompletelyMonotone_def (f : ℝ → ℝ) :
    IsHyperbolicallyCompletelyMonotone f =
      ((∀ t : ℝ, 0 < t → 0 ≤ f t) ∧ ∀ u : ℝ, 0 < u →
        IsContinuousCompletelyMonotoneOnIoi (fun t : ℝ ↦ hyperbolicProd f u (t + 2))) := by rfl

/-- Characterization of `IsHyperbolicallyCompletelyMonotone f`. -/
@[simp, grind =] theorem isHyperbolicallyCompletelyMonotone_iff {f : ℝ → ℝ} :
    IsHyperbolicallyCompletelyMonotone f ↔
      (∀ t : ℝ, 0 < t → 0 ≤ f t) ∧ ∀ u : ℝ, 0 < u →
        IsContinuousCompletelyMonotoneOnIoi (fun t : ℝ ↦ hyperbolicProd f u (t + 2)) := Iff.rfl

namespace IsHyperbolicallyCompletelyMonotone

variable {f g : ℝ → ℝ}

/-- An HCM function is nonnegative on `(0, ∞)`. -/
lemma nonneg (hf : IsHyperbolicallyCompletelyMonotone f) {t : ℝ} (ht : 0 < t) : 0 ≤ f t :=
  hf.1 t ht

/-- For every `u > 0`, `t ↦ hyperbolicProd f u (t + 2)` is continuous on `[0, ∞)` and completely
monotone on `(0, ∞)`. -/
lemma isContinuousCompletelyMonotoneOnIoi (hf : IsHyperbolicallyCompletelyMonotone f)
    {u : ℝ} (hu : 0 < u) :
    IsContinuousCompletelyMonotoneOnIoi (fun t : ℝ ↦ hyperbolicProd f u (t + 2)) := hf.2 u hu

/-- Hyperbolic complete monotonicity depends only on values on `(0, ∞)`. -/
lemma congr (hf : IsHyperbolicallyCompletelyMonotone f) (h : EqOn g f (Ioi 0)) :
    IsHyperbolicallyCompletelyMonotone g :=
  ⟨fun t ht ↦ (h ht).symm ▸ hf.nonneg ht, fun u hu ↦
    (hf.isContinuousCompletelyMonotoneOnIoi hu).congr fun t ht ↦ by
      have hvpos := hyperbolicFactor_pos (by linarith [mem_Ici.mp ht] : 2 ≤ t + 2)
      simp only [hyperbolicProd_apply, h (mul_pos hu hvpos), h (div_pos hu hvpos)]⟩

/-- The class of HCM functions is closed under pointwise multiplication. -/
protected lemma mul (hf : IsHyperbolicallyCompletelyMonotone f)
    (hg : IsHyperbolicallyCompletelyMonotone g) : IsHyperbolicallyCompletelyMonotone (f * g) :=
  ⟨fun t ht ↦ mul_nonneg (hf.nonneg ht) (hg.nonneg ht), fun u hu ↦
    ((hf.isContinuousCompletelyMonotoneOnIoi hu).mul
      (hg.isContinuousCompletelyMonotoneOnIoi hu)).congr fun _ _ ↦ by
        simp only [hyperbolicProd_apply, Pi.mul_apply]; ring⟩

/-- The class of HCM functions is closed under multiplication by a nonnegative scalar. -/
lemma smul (hf : IsHyperbolicallyCompletelyMonotone f) {c : ℝ} (hc : 0 ≤ c) :
    IsHyperbolicallyCompletelyMonotone (c • f) :=
  ⟨fun t ht ↦ mul_nonneg hc (hf.nonneg ht), fun u hu ↦
    ((hf.isContinuousCompletelyMonotoneOnIoi hu).smul (sq_nonneg c)).congr fun _ _ ↦ by
      simp only [hyperbolicProd_apply, Pi.smul_apply, smul_eq_mul]; ring⟩

end IsHyperbolicallyCompletelyMonotone

/-! ### Elementary HCM functions and witnesses -/

/-- Every nonnegative constant function is hyperbolically completely monotone. -/
theorem isHyperbolicallyCompletelyMonotone_const {c : ℝ} (hc : 0 ≤ c) :
    IsHyperbolicallyCompletelyMonotone (fun _ : ℝ ↦ c) :=
  ⟨fun _ _ ↦ hc, fun _ _ ↦ (IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
    (isCompletelyMonotone_const (mul_nonneg hc hc))).congr fun _ _ ↦ rfl⟩

/-- Every real power `t ↦ t ^ γ` is hyperbolically completely monotone. -/
theorem isHyperbolicallyCompletelyMonotone_rpow (γ : ℝ) :
    IsHyperbolicallyCompletelyMonotone (fun t : ℝ ↦ t ^ γ) :=
  ⟨fun _ ht ↦ (Real.rpow_pos_of_pos ht γ).le, fun u hu ↦
    (IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
      (isCompletelyMonotone_const (Real.rpow_pos_of_pos (mul_pos hu hu) γ).le)).congr
      fun t ht ↦ by
        have hv := hyperbolicFactor_pos (by linarith [mem_Ici.mp ht] : 2 ≤ t + 2)
        rw [hyperbolicProd_apply, ← Real.mul_rpow (mul_pos hu hv).le (div_pos hu hv).le]
        congr 1; field_simp [hv.ne']⟩

/-- For `c ≥ 0`, `t ↦ exp (-(c * t))` is hyperbolically completely monotone. -/
theorem isHyperbolicallyCompletelyMonotone_exp_neg_mul {c : ℝ} (hc : 0 ≤ c) :
    IsHyperbolicallyCompletelyMonotone (fun t : ℝ ↦ Real.exp (-(c * t))) :=
  ⟨fun _ _ ↦ (Real.exp_pos _).le, fun u hu ↦
    ((IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
      (isCompletelyMonotone_exp_neg_mul (mul_nonneg hc hu.le))).smul (Real.exp_pos
        (-(2 * c * u))).le).congr fun t ht ↦ by
      have hadd := hyperbolicFactor_add_inv (by linarith [mem_Ici.mp ht] : 2 ≤ t + 2)
      simp only [hyperbolicProd_apply, Pi.smul_apply, smul_eq_mul, ← Real.exp_add]
      congr 1; rw [div_eq_mul_inv]; linear_combination -(c * u) * hadd⟩

/-- For `c ≥ 0`, `t ↦ exp (-(c / t))` is hyperbolically completely monotone. -/
theorem isHyperbolicallyCompletelyMonotone_exp_neg_div {c : ℝ} (hc : 0 ≤ c) :
    IsHyperbolicallyCompletelyMonotone (fun t : ℝ ↦ Real.exp (-(c / t))) :=
  ⟨fun _ _ ↦ (Real.exp_pos _).le, fun u hu ↦
    ((IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
      (isCompletelyMonotone_exp_neg_mul (div_nonneg hc hu.le))).smul (Real.exp_pos
        (-(2 * c / u))).le).congr fun t ht ↦ by
      have h2 : 2 ≤ t + 2 := by linarith [mem_Ici.mp ht]
      have hadd := hyperbolicFactor_add_inv h2; have hvpos := hyperbolicFactor_pos h2
      simp only [hyperbolicProd_apply, Pi.smul_apply, smul_eq_mul, ← Real.exp_add]; congr 1
      have h1 : -(c / (u * hyperbolicFactor (t + 2))) + -(c / (u / hyperbolicFactor (t + 2))) =
          -(c / u) * (hyperbolicFactor (t + 2) + (hyperbolicFactor (t + 2))⁻¹) := by
        field_simp [hu.ne', hvpos.ne']; ring
      rw [h1, hadd]; ring⟩

/-- For `a > 0`, `b > 0`, and `γ ≥ 0`, `t ↦ (a + b * t) ^ (-γ)` is HCM. -/
theorem isHyperbolicallyCompletelyMonotone_add_rpow_neg {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : 0 ≤ γ) : IsHyperbolicallyCompletelyMonotone (fun t : ℝ ↦ (a + b * t) ^ (-γ)) :=
  ⟨fun _ ht ↦ (Real.rpow_pos_of_pos (by positivity) (-γ)).le, fun u hu ↦
    (IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
      (((isCompletelyMonotoneOnIoi_rpow_neg hγ).isCompletelyMonotone_comp_add_const
        (by positivity : 0 < (a + b * u) ^ 2)).comp_const_mul
          (by positivity : 0 ≤ a * b * u))).congr fun t ht ↦ by
      have h2 : 2 ≤ t + 2 := by linarith [mem_Ici.mp ht]
      have hvpos := hyperbolicFactor_pos h2; have hadd := hyperbolicFactor_add_inv h2
      dsimp only; rw [hyperbolicProd_apply, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      have h1 : (a + b * (u * hyperbolicFactor (t + 2))) *
          (a + b * (u / hyperbolicFactor (t + 2))) = a ^ 2 + b ^ 2 * u ^ 2 +
            a * b * u * (hyperbolicFactor (t + 2) + (hyperbolicFactor (t + 2))⁻¹) := by
        field_simp [hvpos.ne']; ring
      rw [h1, hadd]; ring⟩

/-- Positive witness: `t ↦ exp (-t)` is hyperbolically completely monotone. -/
theorem isHyperbolicallyCompletelyMonotone_exp_neg_id :
    IsHyperbolicallyCompletelyMonotone (fun t : ℝ ↦ Real.exp (-t)) := by
  simpa only [one_mul] using isHyperbolicallyCompletelyMonotone_exp_neg_mul zero_le_one

/-- Negative witness: `t ↦ 1 + (Real.log t) ^ 2` is positive and smooth on `(0, ∞)`, yet not
hyperbolically completely monotone. -/
theorem not_isHyperbolicallyCompletelyMonotone_one_add_log_sq :
    ¬ IsHyperbolicallyCompletelyMonotone (fun t : ℝ ↦ 1 + (Real.log t) ^ 2) := fun hf ↦ by
  have hle := (hf.isContinuousCompletelyMonotoneOnIoi zero_lt_one).le_apply_zero zero_le_one
  set v : ℝ := hyperbolicFactor (1 + 2)
  have hlog : 0 < Real.log v := Real.log_pos (by
    simp only [v, hyperbolicFactor_def]; norm_num; linarith [Real.sqrt_nonneg 5])
  have h0 : hyperbolicProd (fun t : ℝ ↦ 1 + (Real.log t) ^ 2) 1 (0 + 2) = 1 := by
    simp [Real.log_one]
  have h1 : hyperbolicProd (fun t : ℝ ↦ 1 + (Real.log t) ^ 2) 1 (1 + 2) =
      (1 + (Real.log v) ^ 2) ^ 2 := by
    simp only [hyperbolicProd_apply, one_mul, one_div, Real.log_inv, neg_sq, v]; ring
  rw [h0, h1] at hle; nlinarith [sq_pos_of_pos hlog]

/-- Non-vacuity witness for `IsHyperbolicallyCompletelyMonotone`. -/
theorem exists_isHyperbolicallyCompletelyMonotone :
    ∃ f : ℝ → ℝ, IsHyperbolicallyCompletelyMonotone f :=
  ⟨_, isHyperbolicallyCompletelyMonotone_exp_neg_id⟩

/-- Non-tautology witness for `IsHyperbolicallyCompletelyMonotone`. -/
theorem exists_not_isHyperbolicallyCompletelyMonotone :
    ∃ f : ℝ → ℝ, ¬ IsHyperbolicallyCompletelyMonotone f :=
  ⟨_, not_isHyperbolicallyCompletelyMonotone_one_add_log_sq⟩

/-! ### Hyperbolic-Laplace integral identities and Bessel kernel -/

/-- Elementary `r`-change-of-variables identity for hyperbolic exponential integrals. -/
theorem integral_exp_neg_hyperbolic_div {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(a * (v / r + r / v) + b * (r + r⁻¹))) / r =
      ∫ τ in Ioi (0 : ℝ),
        Real.exp (-Real.sqrt (a ^ 2 + b ^ 2 + a * b * (v + v⁻¹)) * (τ + τ⁻¹)) / τ := by
  set p : ℝ := a / v + b; set q : ℝ := a * v + b
  have hp : 0 < p := by positivity
  have hq : 0 < q := by positivity
  set c : ℝ := Real.sqrt (q / p); have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hq hp)
  have hpq : p * q = a ^ 2 + b ^ 2 + a * b * (v + v⁻¹) := by
    dsimp [p, q]; field_simp [hv.ne']; ring
  have hpc : p * c = Real.sqrt (a ^ 2 + b ^ 2 + a * b * (v + v⁻¹)) := by
    rw [← hpq, ← Real.sqrt_sq hp.le, ← Real.sqrt_mul (sq_nonneg p)]
    congr 1; field_simp [hp.ne']; rw [Real.sqrt_sq hp.le]
  have hqc : q / c = Real.sqrt (a ^ 2 + b ^ 2 + a * b * (v + v⁻¹)) := by
    rw [← hpq, ← Real.sqrt_sq hq.le, ← Real.sqrt_div (sq_nonneg q)]
    congr 1; field_simp [hp.ne', hq.ne']; rw [Real.sqrt_sq hq.le]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun r : ℝ ↦ Real.exp (-(a * (v / r + r / v) + b * (r + r⁻¹))) / r) 0 hc
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hsub; rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
  have hlin : a * (v / (c * τ) + c * τ / v) + b * (c * τ + (c * τ)⁻¹) =
      (p * c) * τ + (q / c) * τ⁻¹ := by
    dsimp [p, q]; field_simp [hv.ne', hc.ne', hτ.ne']; ring
  rw [hlin, hpc, hqc, show -(Real.sqrt (a ^ 2 + b ^ 2 + a * b * (v + v⁻¹)) * τ +
      Real.sqrt (a ^ 2 + b ^ 2 + a * b * (v + v⁻¹)) * τ⁻¹) =
    -Real.sqrt (a ^ 2 + b ^ 2 + a * b * (v + v⁻¹)) * (τ + τ⁻¹) by ring]
  field_simp [hc.ne', hτ.ne']

/-- Square-root Laplace identity: for `c > 0` and `s > 0`,
$\exp(-c \sqrt{s}) = \frac{c}{2 \sqrt{\pi}} \int_0^\infty \lambda^{-3/2}
\exp(-c^2 / (4 \lambda) - s \lambda) \, \mathrm{d}\lambda$. -/
theorem exp_neg_mul_sqrt_eq_integral_rpow_exp {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Real.exp (-(c * Real.sqrt s)) =
      c / (2 * Real.sqrt Real.pi) *
        ∫ lam in Ioi (0 : ℝ),
          lam ^ (-(3 / 2 : ℝ)) * Real.exp (-(c ^ 2 / (4 * lam)) - s * lam) := by
  have hmgf := Probability.mgf_id_inverseGaussianMeasure zero_lt_one (by positivity : 0 < c ^ 2 / 2)
    (by linarith : c ^ 2 / 4 - s ≤ (c ^ 2 / 2) / (2 * (1 : ℝ) ^ 2))
  rw [ProbabilityTheory.mgf, Probability.integral_inverseGaussianMeasure_eq] at hmgf
  simp only [id_eq, smul_eq_mul,
    Probability.inverseGaussianPDFReal_mul_exp_eq_levyPDFReal_mul_exp zero_lt_one,
    integral_const_mul] at hmgf
  have hrhs : (c ^ 2 / 2) / 1 * (1 - Real.sqrt (1 - 2 * 1 ^ 2 * (c ^ 2 / 4 - s) / (c ^ 2 / 2))) =
      c ^ 2 / 2 + -(c * Real.sqrt s) := by
    rw [show 1 - 2 * (1 : ℝ) ^ 2 * (c ^ 2 / 4 - s) / (c ^ 2 / 2) = 4 * s / c ^ 2 by
          field_simp [hc.ne']; ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_sq hc.le]
    field_simp [hc.ne']; ring
  rw [hrhs, Real.exp_add, div_one] at hmgf
  rw [← mul_left_cancel₀ (Real.exp_ne_zero _) hmgf,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
      rw [mem_Ioi, not_lt] at hx; simp [Probability.levyPDFReal_of_le hx],
    ← integral_const_mul]
  have hcoeff : Real.sqrt (c ^ 2 / 2 / (2 * Real.pi)) = c / (2 * Real.sqrt Real.pi) := by
    rw [show c ^ 2 / 2 / (2 * Real.pi) = (c / 2) ^ 2 / Real.pi by ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), div_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Probability.levyPDFReal_of_lt hx, sub_zero, hcoeff, mul_assoc, mul_assoc, ← Real.exp_add,
    show -(c ^ 2 / 2) / (2 * x) + (c ^ 2 / 4 - s - c ^ 2 / 2 / (2 * 1 ^ 2)) * x =
      -(c ^ 2 / (4 * x)) - s * x by field_simp [hx.ne']; ring]

/-- Explicit Laplace density of the hyperbolic Bessel kernel, equal to
$t^{-1} \exp(-((a^2 + b^2)/(a b) \cdot t + a b / t))$ for $t > 0$ and $0$ for $t \le 0$. -/
def hyperbolicBesselKernel (a b t : ℝ) : ℝ :=
  if 0 < t then Real.exp (-((a ^ 2 + b ^ 2) / (a * b) * t + a * b / t)) / t else 0

/-- Definitional unfolding of `hyperbolicBesselKernel`. -/
theorem hyperbolicBesselKernel_def (a b t : ℝ) :
    hyperbolicBesselKernel a b t =
      if 0 < t then Real.exp (-((a ^ 2 + b ^ 2) / (a * b) * t + a * b / t)) / t else 0 := by rfl

/-- Evaluation of `hyperbolicBesselKernel` on `(0, ∞)`. -/
@[simp, grind =] theorem hyperbolicBesselKernel_of_pos {a b t : ℝ} (ht : 0 < t) :
    hyperbolicBesselKernel a b t =
      Real.exp (-((a ^ 2 + b ^ 2) / (a * b) * t + a * b / t)) / t := by
  simp [hyperbolicBesselKernel_def, ht]

/-- `hyperbolicBesselKernel` vanishes on `(-∞, 0]`. -/
@[simp, grind =] theorem hyperbolicBesselKernel_of_nonpos {a b t : ℝ} (ht : t ≤ 0) :
    hyperbolicBesselKernel a b t = 0 := by simp [hyperbolicBesselKernel_def, not_lt.mpr ht]

/-- `hyperbolicBesselKernel` is everywhere nonnegative. -/
theorem hyperbolicBesselKernel_nonneg (a b t : ℝ) : 0 ≤ hyperbolicBesselKernel a b t := by
  rw [hyperbolicBesselKernel_def]; split_ifs with ht
  · exact div_nonneg (Real.exp_pos _).le ht.le
  · exact le_rfl

/-- `hyperbolicBesselKernel` is strictly positive on `(0, ∞)`. -/
theorem hyperbolicBesselKernel_pos (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < hyperbolicBesselKernel a b t := by
  rw [hyperbolicBesselKernel_of_pos ht]; exact div_pos (Real.exp_pos _) ht

/-- `hyperbolicBesselKernel a b` is Borel measurable. -/
@[fun_prop] theorem measurable_hyperbolicBesselKernel (a b : ℝ) :
    Measurable (hyperbolicBesselKernel a b) := by
  rw [funext (hyperbolicBesselKernel_def a b)]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- For `α > 0`, `β > 0`, and `n : ℕ`, `t ^ n * exp (-(α * t + β / t)) / t` is integrable on
`(0, ∞)`. -/
theorem integrableOn_pow_mul_exp_neg_add_inv_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * (Real.exp (-(α * t + β / t)) / t)) (Ioi 0) := by
  set C : ℝ := (n.factorial : ℝ) * (2 / α) ^ n * (1 / β)
  refine ((exp_neg_integrableOn_Ioi 0 (half_pos hα)).const_mul C).mono' (by fun_prop)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : t ^ n * Real.exp (-(α / 2 * t)) ≤ (n.factorial : ℝ) * (2 / α) ^ n := by
    have hpow := Real.pow_div_factorial_le_exp (α / 2 * t) (by positivity) n
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h2 : (α / 2) ^ n * t ^ n ≤ (n.factorial : ℝ) * Real.exp (α / 2 * t) := by
      rw [← mul_pow]
      exact ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp hpow).trans_eq
        (mul_comm _ _)
    have hcancel : (2 / α) ^ n * (α / 2) ^ n = 1 := by
      rw [← mul_pow, show 2 / α * (α / 2) = 1 by field_simp [hα.ne'], one_pow]
    calc t ^ n = (2 / α) ^ n * ((α / 2) ^ n * t ^ n) := by rw [← mul_assoc, hcancel, one_mul]
      _ ≤ (2 / α) ^ n * ((n.factorial : ℝ) * Real.exp (α / 2 * t)) := by gcongr
      _ = (n.factorial : ℝ) * (2 / α) ^ n * Real.exp (α / 2 * t) := by ring
  have h2 : Real.exp (-(β / t)) / t ≤ 1 / β := by
    rw [Real.exp_neg, div_le_div_iff₀ ht hβ, one_mul, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact (div_le_iff₀ ht).mp (by linarith [Real.add_one_le_exp (β / t)])
  have hsplit : Real.exp (-(α * t + β / t)) =
      Real.exp (-(α / 2 * t)) * Real.exp (-(β / t)) * Real.exp (-(α / 2) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hsplit]
  calc t ^ n * (Real.exp (-(α / 2 * t)) * Real.exp (-(β / t)) * Real.exp (-(α / 2) * t) / t)
      = (t ^ n * Real.exp (-(α / 2 * t))) * (Real.exp (-(β / t)) / t) *
          Real.exp (-(α / 2) * t) := by ring
    _ ≤ C * Real.exp (-(α / 2) * t) := by dsimp [C]; gcongr

/-- All polynomial moments of `hyperbolicBesselKernel a b` are integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_hyperbolicBesselKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) : IntegrableOn (fun t : ℝ ↦ t ^ n * hyperbolicBesselKernel a b t) (Ioi 0) :=
  (integrableOn_pow_mul_exp_neg_add_inv_div (α := (a ^ 2 + b ^ 2) / (a * b)) (β := a * b)
    (by positivity) (by positivity) n).congr_fun
    (fun t (ht : 0 < t) ↦ by simp [hyperbolicBesselKernel_of_pos ht]) measurableSet_Ioi

/-- `hyperbolicBesselKernel a b` is integrable on `(0, ∞)`. -/
theorem integrableOn_hyperbolicBesselKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (hyperbolicBesselKernel a b) (Ioi 0) := by
  simpa only [pow_zero, one_mul] using integrableOn_pow_mul_hyperbolicBesselKernel ha hb 0

/-- Explicit Laplace representation of the hyperbolic Bessel integral for `w` satisfying
`0 < a ^ 2 + b ^ 2 + a * b * w` (in particular, all `w ≥ 0`). -/
theorem integral_exp_neg_sqrt_hyperbolic_eq_laplace {a b w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : 0 < a ^ 2 + b ^ 2 + a * b * w) :
    ∫ τ in Ioi (0 : ℝ),
        Real.exp (-Real.sqrt (a ^ 2 + b ^ 2 + a * b * w) * (τ + τ⁻¹)) / τ =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(t * w)) * hyperbolicBesselKernel a b t := by
  set R : ℝ := Real.sqrt (a ^ 2 + b ^ 2 + a * b * w); have hR : 0 < R := Real.sqrt_pos.mpr hw
  set c : ℝ := a * b / R; have hc : 0 < c := div_pos (mul_pos ha hb) hR
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ Real.exp (-(t * w)) * hyperbolicBesselKernel a b t) 0 hc
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hsub; rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
  rw [hyperbolicBesselKernel_of_pos (mul_pos hc hτ), ← mul_div_assoc, ← mul_div_assoc,
    ← Real.exp_add]
  have hRsq : R ^ 2 = a ^ 2 + b ^ 2 + a * b * w := Real.sq_sqrt hw.le
  have hcoeff : c * (w + (a ^ 2 + b ^ 2) / (a * b)) = R := by
    dsimp [c]; field_simp [ha.ne', hb.ne', hR.ne']; linarith
  have hinv : a * b / c = R := by dsimp [c]; field_simp [ha.ne', hb.ne', hR.ne']
  have h1 : -(c * τ * w) + -((a ^ 2 + b ^ 2) / (a * b) * (c * τ) + a * b / (c * τ)) =
      -(c * (w + (a ^ 2 + b ^ 2) / (a * b))) * τ - (a * b / c) * τ⁻¹ := by
    field_simp [ha.ne', hb.ne', hc.ne', hτ.ne']; ring
  rw [h1, hcoeff, hinv, show -R * τ - R * τ⁻¹ = -R * (τ + τ⁻¹) by ring]
  field_simp [hc.ne', hτ.ne']

/-- Finite Borel measure on `ℝ≥0` with density `hyperbolicBesselKernel a b` on `(0, ∞)`. -/
def hyperbolicBesselMeasure (a b : ℝ) : Measure ℝ≥0 :=
  (volume.withDensity fun t : ℝ ↦
    ENNReal.ofReal (hyperbolicBesselKernel a b t)).map Real.toNNReal

/-- Definitional unfolding of `hyperbolicBesselMeasure`. -/
theorem hyperbolicBesselMeasure_def (a b : ℝ) :
    hyperbolicBesselMeasure a b =
      (volume.withDensity fun t : ℝ ↦
        ENNReal.ofReal (hyperbolicBesselKernel a b t)).map Real.toNNReal := by rfl

/-- `hyperbolicBesselMeasure a b` is a finite Borel measure on `ℝ≥0` for `a > 0`, `b > 0`. -/
theorem isFiniteMeasure_hyperbolicBesselMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsFiniteMeasure (hyperbolicBesselMeasure a b) := by
  have hint : Integrable (hyperbolicBesselKernel a b) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨(integrableOn_zero (s := Iic (0 : ℝ))).congr_fun
      (fun _ ht ↦ (hyperbolicBesselKernel_of_nonpos ht).symm) measurableSet_Iic,
      integrableOn_hyperbolicBesselKernel ha hb⟩
  refine ⟨by
    rw [hyperbolicBesselMeasure_def,
      Measure.map_apply continuous_real_toNNReal.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hint.hasFiniteIntegral.trans_eq'
      (lintegral_congr fun t ↦ Real.eNorm_eq_ofReal (hyperbolicBesselKernel_nonneg a b t))⟩

/-- `hyperbolicBesselMeasure a b` puts strictly positive mass on `(0, ∞)`. -/
theorem hyperbolicBesselMeasure_Ioi_ne_zero {a b : ℝ} :
    hyperbolicBesselMeasure a b (Ioi 0) ≠ 0 := by
  have hpre : Real.toNNReal ⁻¹' Ioi (0 : ℝ≥0) = Ioi (0 : ℝ) := by
    ext t; simp [Real.toNNReal_pos]
  rw [hyperbolicBesselMeasure_def,
    Measure.map_apply continuous_real_toNNReal.measurable measurableSet_Ioi,
    withDensity_apply _ (continuous_real_toNNReal.measurable measurableSet_Ioi), hpre]
  intro hzero
  have hae :=
    (lintegral_eq_zero_iff (measurable_hyperbolicBesselKernel a b).ennreal_ofReal).mp hzero
  have hpos : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 < ENNReal.ofReal (hyperbolicBesselKernel a b t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      ENNReal.ofReal_pos.mpr (hyperbolicBesselKernel_pos a b ht)
  have hbot : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), False := by
    filter_upwards [hae, hpos] with _ ht1 ht2; exact (ht2.ne' ht1).elim
  simpa using ae_iff.mp hbot

/-- Integration against `hyperbolicBesselMeasure a b` reduces to Lebesgue integration over
`(0, ∞)` weighted by `hyperbolicBesselKernel a b`. -/
theorem integral_hyperbolicBesselMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {g : ℝ≥0 → E} (hg : AEStronglyMeasurable g (hyperbolicBesselMeasure a b)) :
    ∫ t : ℝ≥0, g t ∂hyperbolicBesselMeasure a b =
      ∫ t in Ioi (0 : ℝ), hyperbolicBesselKernel a b t • g t.toNNReal := by
  rw [hyperbolicBesselMeasure_def,
    integral_map continuous_real_toNNReal.measurable.aemeasurable hg,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_hyperbolicBesselKernel a b).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hyperbolicBesselKernel_nonneg a b _)]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
    rw [mem_Ioi, not_lt] at ht; rw [hyperbolicBesselKernel_of_nonpos ht, zero_smul]).symm

/-- `hyperbolicBesselMeasure a b` represents the hyperbolic Bessel integral as a Laplace
transform on `[0, ∞)`. -/
theorem representsLaplace_hyperbolicBesselMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RepresentsLaplace (hyperbolicBesselMeasure a b) (fun w : ℝ ↦
      ∫ τ in Ioi (0 : ℝ),
        Real.exp (-Real.sqrt (a ^ 2 + b ^ 2 + a * b * w) * (τ + τ⁻¹)) / τ) := by
  refine representsLaplace_iff.mpr
    ⟨isFiniteMeasure_hyperbolicBesselMeasure ha hb, fun w hw ↦ ?_⟩
  rw [integral_exp_neg_sqrt_hyperbolic_eq_laplace ha hb (by positivity),
    laplaceTransform_apply, integral_hyperbolicBesselMeasure (by fun_prop)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
    simp only [smul_eq_mul, Real.coe_toNNReal t ht.le, mul_comm w t, mul_comm (Real.exp _)]

/-- All polynomial moments of `hyperbolicBesselMeasure a b` are integrable. -/
theorem integrable_pow_hyperbolicBesselMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) (hyperbolicBesselMeasure a b) := by
  rw [hyperbolicBesselMeasure_def,
    integrable_map_measure (by fun_prop) continuous_real_toNNReal.measurable.aemeasurable,
    integrable_withDensity_iff (measurable_hyperbolicBesselKernel a b).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Function.comp_def, ENNReal.toReal_ofReal (hyperbolicBesselKernel_nonneg a b _)]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨(integrableOn_zero (s := Iic (0 : ℝ))).congr_fun
      (fun _ ht ↦ by simp [hyperbolicBesselKernel_of_nonpos ht]) measurableSet_Iic,
    (integrableOn_pow_mul_hyperbolicBesselKernel ha hb n).congr_fun
      (fun t (ht : 0 < t) ↦ by simp [Real.coe_toNNReal t ht.le]) measurableSet_Ioi⟩

/-- For `a > 0`, `b > 0`, the hyperbolic Bessel integral is smooth and completely monotone on
`[0, ∞)`. -/
theorem isCompletelyMonotone_integral_exp_neg_sqrt_hyperbolic {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    IsCompletelyMonotone (fun w : ℝ ↦ ∫ τ in Ioi (0 : ℝ),
      Real.exp (-Real.sqrt (a ^ 2 + b ^ 2 + a * b * w) * (τ + τ⁻¹)) / τ) :=
  (isCompletelyMonotone_laplaceTransform_of_moments (hyperbolicBesselMeasure a b)
    (integrable_pow_hyperbolicBesselMeasure ha hb)).congr fun _ hw ↦
      (representsLaplace_hyperbolicBesselMeasure ha hb).eq_laplaceTransform hw

/-- Existence of a finite Borel measure on `ℝ≥0` with nonzero mass on `(0, ∞)` representing
the hyperbolic Bessel kernel as a Laplace transform on `[0, ∞)`. -/
theorem exists_representsLaplace_hyperbolicKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ μ : Measure ℝ≥0,
      RepresentsLaplace μ (fun w : ℝ ↦ ∫ τ in Ioi (0 : ℝ),
        Real.exp (-Real.sqrt (a ^ 2 + b ^ 2 + a * b * w) * (τ + τ⁻¹)) / τ) ∧
      μ (Ioi 0) ≠ 0 :=
  ⟨hyperbolicBesselMeasure a b, representsLaplace_hyperbolicBesselMeasure ha hb,
    hyperbolicBesselMeasure_Ioi_ne_zero⟩

end TauCeti

end
