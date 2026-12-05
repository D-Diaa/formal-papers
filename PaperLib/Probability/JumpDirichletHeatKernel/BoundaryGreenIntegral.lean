module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpProfile
public import PaperLib.Probability.JumpDirichletHeatKernel.SpectralEigenvalue

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

/-!
# Boundary-Weighted Dirichlet Green-Function Integral Estimates

Under standard Lean axioms, time-integration estimates converting global boundary-weighted Aronson
heat-kernel sandwiches into sharp two-sided Green-function bounds on domains in $\mathbb{R}^d$ for
all tempering exponents $\beta \in [0, \infty]$ when
$d > \alpha\,\mathbf{1}_{\beta = 0} + 2\,\mathbf{1}_{\beta \ne 0}$.

## Main declarations

* `integrableOn_smallTime_boundaryWeighted_pureStable`,
  `integrableOn_Ioi_boundaryWeighted_pureStable`,
  `exists_smallTime_boundaryWeighted_pureStable_integral_bounds`,
  `exists_Ioi_boundaryWeighted_pureStable_integral_bounds`: pure-stable boundary-weighted integrals.
* `setIntegral_Ioi_rpow_mul_exp_neg_div`, `integrableOn_Ioi_rpow_mul_exp_neg_div`,
  `integrableOn_Ioi_stableLikeLargeTimeProfile`, `exists_largeTime_profile_integral_bounds`:
  incomplete-gamma substitution and large-time profile bounds ($\beta \ne 0$).
* `integrableOn_smallTime_boundaryWeighted_profile`,
  `exists_smallTime_boundaryWeighted_tail_integral_upper`,
  `exists_smallTime_boundaryWeighted_farField_integral_upper`: far-field small-time upper bounds.
* `exists_greenFunction_bounds_of_globalProfile_sandwich`: unified Green-function bounds.
* `not_integrableOn_Ioc_diag_rpow`, `not_integrableOn_Ioi_diag_rpow`,
  `not_integrableOn_Ioi_largeTime_recurrent`: sharpness witnesses for $x \ne y$ and $d > 2$.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Shared Analytic and Measure-Theoretic Helpers -/

section Helpers

private noncomputable abbrev bw (α A t : ℝ) : ℝ := (min 1 (A / min 1 (t ^ α⁻¹))) ^ (α / 2)

private noncomputable abbrev sbw (α A t : ℝ) : ℝ := (min 1 (A / t ^ α⁻¹)) ^ (α / 2)

private noncomputable abbrev psk (d : ℕ) (α r t : ℝ) : ℝ :=
  min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α))

private lemma exp_neg_mul_le_one {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    Real.exp (-c * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)

private lemma exp_neg_le_factorial_div_pow {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Real.exp (-u) ≤ (n.factorial : ℝ) / u ^ n := by
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu n), one_mul]
  exact ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp
    (Real.pow_div_factorial_le_exp u hu.le n)).trans_eq (mul_comm _ _)

private lemma exp_neg_mul_le_rpow_neg_dim {d : ℕ} {a θ r : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hr : 1 ≤ r) :
    let k := Nat.ceil ((d : ℝ) / θ)
    Real.exp (-a * r ^ θ) ≤ ((k.factorial : ℝ) / a ^ k) * r ^ (-(d : ℝ)) := by
  intro k; have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1 : Real.exp (-a * r ^ θ) ≤ ((k.factorial : ℝ) / a ^ k) * (r ^ θ) ^ (-(k : ℝ)) := by
    rw [neg_mul]; refine (exp_neg_le_factorial_div_pow (by positivity) k).trans_eq ?_
    rw [mul_pow, Real.rpow_neg (Real.rpow_nonneg hr0.le _), Real.rpow_natCast]; field_simp
  have hk : (d : ℝ) ≤ (k : ℝ) * θ := (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Real.rpow_mul hr0.le]; exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)

private lemma setIntegral_mono_on {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) (h : ∀ x ∈ s, f x ≤ g x) :
    ∫ x in s, f x ≤ ∫ x in s, g x :=
  integral_mono_ae hf hg (by filter_upwards [ae_restrict_mem hs] with x hx; exact h x hx)

private lemma setIntegral_mono_on_subset {f g : ℝ → ℝ} {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : s ⊆ t) (hf : IntegrableOn f s volume)
    (hg : IntegrableOn g t volume) (h0 : ∀ x ∈ t, 0 ≤ g x) (hle : ∀ x ∈ s, f x ≤ g x) :
    ∫ x in s, f x ≤ ∫ x in t, g x :=
  (setIntegral_mono_on hs hf (hg.mono_set hst) hle).trans (setIntegral_mono_set hg
    (by filter_upwards [ae_restrict_mem ht] with x hx; exact h0 x hx)
    (Filter.EventuallySubset.of_subset hst))

private lemma setIntegral_Ioi_split {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioi a) volume) :
    ∫ x in Ioi a, f x = (∫ x in Ioc a b, f x) + ∫ x in Ioi b, f x := by
  have hu := (Ioc_union_Ioi_eq_Ioi hab).symm
  rw [hu, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hf.mono_set (hu ▸ subset_union_left)) (hf.mono_set (hu ▸ subset_union_right))]

private lemma integrableOn_mono_nonneg {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hg : IntegrableOn g s volume) (hf : AEStronglyMeasurable f volume)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hle : ∀ x ∈ s, f x ≤ g x) : IntegrableOn f s volume :=
  hg.mono' hf.restrict (by filter_upwards [ae_restrict_mem hs] with x hx
                           rw [Real.norm_of_nonneg (h0 x hx)]; exact hle x hx)

private lemma setIntegral_Ioi_rpow_neg_div {c s : ℝ} (hc : 1 < c) (hs : 0 < s) :
    ∫ t in Ioi s, t ^ (-c) = s ^ (1 - c) / (c - 1) := by
  rw [integral_Ioi_rpow_of_lt (by linarith) hs, show -c + 1 = 1 - c by ring, neg_div]
  have := sub_ne_zero.mpr hc.ne'; have := sub_ne_zero.mpr hc.ne; field_simp; linarith

private lemma setIntegral_Ioi_rpow_neg_half {d : ℕ} (hd : 2 < (d : ℝ)) {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi s, t ^ (-(d : ℝ) / 2) = (2 / ((d : ℝ) - 2)) * s ^ (1 - (d : ℝ) / 2) := by
  rw [show (fun t : ℝ ↦ t ^ (-(d : ℝ) / 2)) = fun t ↦ t ^ (-((d : ℝ) / 2)) from
    funext fun t ↦ by rw [neg_div], setIntegral_Ioi_rpow_neg_div (by linarith) hs]
  have := sub_ne_zero.mpr hd.ne'; field_simp

private lemma setIntegral_Ioi_rpow_neg_div_alpha {d : ℕ} {α r : ℝ} (hα : 0 < α) (hd : α < (d : ℝ))
    (hr : 0 < r) :
    ∫ t in Ioi (r ^ α), t ^ (-((d : ℝ) / α)) = (α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) := by
  rw [setIntegral_Ioi_rpow_neg_div ((one_lt_div hα).mpr hd) (Real.rpow_pos_of_pos hr α),
    ← Real.rpow_mul hr.le, show α * (1 - (d : ℝ) / α) = α - (d : ℝ) by field_simp]
  have := sub_ne_zero.mpr hd.ne'; have := sub_ne_zero.mpr ((one_lt_div hα).mpr hd).ne'; field_simp

private lemma mul_rpow_le_rpow_neg_div_iff {d : ℕ} {α t r : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hr : 0 < r) : t * r ^ (-(d : ℝ) - α) ≤ t ^ (-(d : ℝ) / α) ↔ t ≤ r ^ α := by
  rw [show -(d : ℝ) - α = -((d : ℝ) + α) by ring, neg_div, Real.rpow_neg hr.le,
    Real.rpow_neg ht.le, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos ht _), one_mul,
    ← Real.rpow_one_add' ht.le (by positivity),
    show r ^ ((d : ℝ) + α) = (r ^ α) ^ (1 + (d : ℝ) / α) by
      rw [← Real.rpow_mul hr.le]; congr 1; field_simp; ring]
  exact Real.rpow_le_rpow_iff ht.le (Real.rpow_nonneg hr.le _) (by positivity)

private lemma psk_nonneg {d : ℕ} {α r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : 0 ≤ psk d α r t :=
  le_min (Real.rpow_nonneg ht _) (mul_nonneg ht (Real.rpow_nonneg hr _))

private lemma measurable_psk (d : ℕ) (α r : ℝ) : Measurable (psk d α r) :=
  (measurable_id.pow_const _).min (measurable_id.mul measurable_const)

private lemma integrableOn_pureStableKernel {d : ℕ} {α r : ℝ} (hα : 0 < α) (hd : α < (d : ℝ))
    (hr : 0 < r) : IntegrableOn (psk d α r) (Ioi 0) volume := by
  have hs := Real.rpow_pos_of_pos hr α; rw [(Ioc_union_Ioi_eq_Ioi hs.le).symm]
  exact IntegrableOn.union
    (integrableOn_mono_nonneg measurableSet_Ioc
      (integrableOn_const (C := r ^ α * r ^ (-(d : ℝ) - α)) (by simp))
      (measurable_psk d α r).aestronglyMeasurable (fun _ ht ↦ psk_nonneg hr.le ht.1.le)
      fun _ ht ↦ (min_le_right _ _).trans (mul_le_mul_of_nonneg_right ht.2 (by positivity)))
    (integrableOn_mono_nonneg measurableSet_Ioi
      (integrableOn_Ioi_rpow_of_lt (a := -(d : ℝ) / α) ((div_lt_iff₀ hα).mpr (by linarith)) hs)
      (measurable_psk d α r).aestronglyMeasurable
      (fun _ ht ↦ psk_nonneg hr.le (hs.trans ht).le) fun _ _ ↦ min_le_left _ _)

private lemma setIntegral_Ioc_const_mul {a b c : ℝ} (hab : a ≤ b) :
    ∫ _t in Ioc a b, c = (b - a) * c := by
  simp [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma mul_mul_le_mul_mul {a b x y : ℝ} (hab : a ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * x * y ≤ b * x * y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hx) hy

private lemma rpow_min_one_nonneg {α x : ℝ} (hx : 0 ≤ x) : 0 ≤ (min 1 x) ^ (α / 2) :=
  Real.rpow_nonneg (le_min zero_le_one hx) _

private lemma rpow_min_one_le_one {α x : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) : (min 1 x) ^ (α / 2) ≤ 1 :=
  Real.rpow_le_one (le_min zero_le_one hx) (min_le_left _ _) (by linarith)

private lemma measurable_globalBW (α A : ℝ) : Measurable (bw α A) :=
  (measurable_const.min (measurable_const.div
    (measurable_const.min (measurable_id.pow_const _)))).pow_const _

private lemma measurable_smallBW (α A : ℝ) : Measurable (sbw α A) :=
  (measurable_const.min (measurable_const.div (measurable_id.pow_const _))).pow_const _

private lemma globalBW_nonneg {α A t : ℝ} (ht : 0 ≤ t) (hA : 0 ≤ A) : 0 ≤ bw α A t :=
  rpow_min_one_nonneg (div_nonneg hA (le_min zero_le_one (Real.rpow_nonneg ht α⁻¹)))

private lemma globalBW_prod_le_one {α A B t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hB : 0 ≤ B) : bw α A t * bw α B t ≤ 1 :=
  (mul_le_of_le_one_left (globalBW_nonneg ht hB)
    (rpow_min_one_le_one hα (div_nonneg hA (le_min zero_le_one (Real.rpow_nonneg ht _))))).trans
    (rpow_min_one_le_one hα (div_nonneg hB (le_min zero_le_one (Real.rpow_nonneg ht _))))

private lemma smallBW_nonneg {α A t : ℝ} (ht : 0 ≤ t) (hA : 0 ≤ A) : 0 ≤ sbw α A t :=
  rpow_min_one_nonneg (div_nonneg hA (Real.rpow_nonneg ht α⁻¹))

private lemma smallBW_prod_le_one {α A B t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hB : 0 ≤ B) : sbw α A t * sbw α B t ≤ 1 :=
  (mul_le_of_le_one_left (smallBW_nonneg ht hB)
    (rpow_min_one_le_one hα (div_nonneg hA (Real.rpow_nonneg ht _)))).trans
    (rpow_min_one_le_one hα (div_nonneg hB (Real.rpow_nonneg ht _)))

private lemma rpow_min_le_div {α A r : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (min 1 A) ^ (α / 2) ≤ (min 1 (A / r)) ^ (α / 2) :=
  Real.rpow_le_rpow (le_min zero_le_one hA) (min_le_min le_rfl (le_div_self hA hr0 hr1))
    (by positivity)

private lemma rpow_inv_le_of_le_rpow {α t r : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (h : t ≤ r ^ α) : t ^ α⁻¹ ≤ r := by
  simpa [← Real.rpow_mul hr, mul_inv_cancel₀ hα.ne'] using
    Real.rpow_le_rpow ht h (inv_nonneg.mpr hα.le)

private lemma le_rpow_inv_of_rpow_le {α t r : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    (h : r ^ α ≤ t) : r ≤ t ^ α⁻¹ := by
  simpa [← Real.rpow_mul hr, mul_inv_cancel₀ hα.ne'] using
    Real.rpow_le_rpow (Real.rpow_nonneg hr α) h (inv_nonneg.mpr hα.le)

private lemma mul_smallBW_prod_le {α t r A B : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hr : 0 < r) (htr : t ≤ r ^ α) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    t * (sbw α A t * sbw α B t) ≤
      r ^ α * ((min 1 (A / r)) ^ (α / 2) * (min 1 (B / r)) ^ (α / 2)) := by
  have hstep : ∀ U ≥ 0, t ^ (1 / 2 : ℝ) * sbw α U t ≤ r ^ (α / 2) * (min 1 (U / r)) ^ (α / 2) :=
    fun U hU ↦ by
      have hp : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht _
      have hhalf : t ^ (1 / 2 : ℝ) = (t ^ α⁻¹) ^ (α / 2) := by
        rw [← Real.rpow_mul ht.le]; congr 1; field_simp [hα.ne']
      rw [hhalf, sbw, ← Real.mul_rpow hp.le (le_min zero_le_one (div_nonneg hU hp.le)),
        mul_min_of_nonneg _ _ hp.le, mul_one, mul_div_cancel₀ _ hp.ne',
        ← Real.mul_rpow hr.le (le_min zero_le_one (div_nonneg hU hr.le)),
        mul_min_of_nonneg _ _ hr.le, mul_one, mul_div_cancel₀ _ hr.ne']
      exact Real.rpow_le_rpow (le_min hp.le hU)
        (min_le_min (rpow_inv_le_of_le_rpow hα ht.le hr.le htr) le_rfl) (by positivity)
  have ht_sq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by rw [← Real.rpow_add ht]; norm_num
  have hr_sq : r ^ (α / 2) * r ^ (α / 2) = r ^ α := by rw [← Real.rpow_add hr]; congr 1; ring
  have h1 := mul_le_mul (hstep A hA) (hstep B hB)
    (mul_nonneg (Real.rpow_nonneg ht.le _) (smallBW_nonneg ht.le hB))
    (mul_nonneg (Real.rpow_nonneg hr.le _) (rpow_min_one_nonneg (div_nonneg hA hr.le)))
  exact ((by linear_combination -ht_sq * (sbw α A t * sbw α B t) : _ = _).trans_le h1).trans_eq
    (by linear_combination hr_sq * ((min 1 (A / r)) ^ (α / 2) * (min 1 (B / r)) ^ (α / 2)))

private lemma globalBW_le_max_rpow_neg_half_mul {α t A : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hA : 0 ≤ A) : bw α A t ≤ max 1 (t ^ (-(1 / 2 : ℝ))) * (min 1 A) ^ (α / 2) := by
  by_cases ht1 : 1 ≤ t
  · rw [bw, min_eq_left (Real.one_le_rpow ht1 (inv_nonneg.mpr hα.le)), div_one]
    exact le_mul_of_one_le_left (rpow_min_one_nonneg hA) (le_max_left _ _)
  · push Not at ht1; have hp : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht _
    have hle1 : t ^ α⁻¹ ≤ 1 := Real.rpow_le_one ht.le ht1.le (inv_nonneg.mpr hα.le)
    rw [bw, min_eq_right hle1]
    have hinv : ((t ^ α⁻¹)⁻¹) ^ (α / 2) = t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.inv_rpow hp.le, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
      congr 1; field_simp [hα.ne']
    have hinner : min 1 (A / t ^ α⁻¹) ≤ (t ^ α⁻¹)⁻¹ * min 1 A := by
      rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr hp.le), mul_one, inv_mul_eq_div]
      exact min_le_min ((one_le_inv₀ hp).mpr hle1) le_rfl
    exact ((Real.rpow_le_rpow (le_min zero_le_one (div_nonneg hA hp.le)) hinner (by positivity)
      ).trans_eq (by rw [Real.mul_rpow (inv_nonneg.mpr hp.le) (le_min zero_le_one hA), hinv])
      ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_min_one_nonneg hA))

private lemma exists_largeTimeProfile_eq_mul_exp {β : ℝ≥0∞} (hβ0 : β ≠ 0) (d : ℕ) (α T t r : ℝ)
    (ht : 0 < t) (hT : 0 < T) (hr : 0 < r) :
    ∃ X ≥ 0, (1 ≤ r → r ^ (if β ≤ 1 then β.toReal else 1) ≤ X) ∧
      ∀ a, stableLikeLargeTimeProfile β d α a T t r =
        t ^ (-(d : ℝ) / 2) * Real.exp (-a * min X (r ^ (2 : ℕ) / t)) := by
  by_cases hβ1 : β ≤ 1
  · exact ⟨r ^ β.toReal, Real.rpow_nonneg hr.le _, fun _ ↦ by simp [hβ1],
      fun a ↦ stableLikeLargeTimeProfile_of_Ioc_zero_one hβ0 hβ1 ht hT hr⟩
  · have hlog := le_add_of_nonneg_right (a := (1 : ℝ)) (truncatedPosLog_nonneg (T * r / t))
    by_cases htop : β ≠ ⊤
    · have hβr : 1 < β.toReal :=
        ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono htop (not_le.mp hβ1)
      refine ⟨r * (1 + truncatedPosLog (T * r / t)) ^ ((β.toReal - 1) / β.toReal),
        mul_nonneg hr.le (Real.rpow_nonneg (zero_le_one.trans hlog) _), fun _ ↦ by
          simpa [hβ1] using le_mul_of_one_le_right hr.le
            (Real.one_le_rpow hlog (div_nonneg (by linarith) (by linarith))),
        fun a ↦ stableLikeLargeTimeProfile_of_Ioo_one_top (not_le.mp hβ1) htop ht hT hr⟩
    · push Not at htop; subst htop
      exact ⟨r * (1 + truncatedPosLog (T * r / t)), mul_nonneg hr.le (zero_le_one.trans hlog),
        fun _ ↦ by simpa using le_mul_of_one_le_right hr.le hlog,
        fun a ↦ stableLikeLargeTimeProfile_of_top ht hT hr⟩

private lemma largeTimeProfile_le_rpow {β : ℝ≥0∞} (hβ : β ≠ 0) {d : ℕ} {α a T t r : ℝ}
    (ha : 0 < a) (hT : 0 < T) (ht : 0 < t) (hr : 0 < r) :
    stableLikeLargeTimeProfile β d α a T t r ≤ t ^ (-(d : ℝ) / 2) := by
  obtain ⟨X, hX, _, heq⟩ := exists_largeTimeProfile_eq_mul_exp hβ d α T t r ht hT hr
  rw [heq]; exact mul_le_of_le_one_right (Real.rpow_nonneg ht.le _)
    (exp_neg_mul_le_one ha.le (le_min hX (div_nonneg (sq_nonneg r) ht.le)))

private lemma exp_mul_rpow_le_largeTimeProfile {β : ℝ≥0∞} (hβ : β ≠ 0) {d : ℕ} {α a T t r : ℝ}
    (ha : 0 < a) (hT : 0 < T) (ht : 0 < t) (hr : 0 < r) (hratio : r ^ (2 : ℕ) / t ≤ 1 / T) :
    Real.exp (-a / T) * t ^ (-(d : ℝ) / 2) ≤ stableLikeLargeTimeProfile β d α a T t r := by
  obtain ⟨X, _, _, heq⟩ := exists_largeTimeProfile_eq_mul_exp hβ d α T t r ht hT hr
  rw [heq, mul_comm (Real.exp (-a / T))]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    rw [show -a / T = -a * (1 / T) by ring]
    exact mul_le_mul_of_nonpos_left ((min_le_right X _).trans hratio)
      (neg_nonpos.mpr ha.le))) (Real.rpow_nonneg ht.le _)

end Helpers

/-! ### 2. Small-Time and Global Boundary-Weighted Pure-Stable Integrals (`I_1`) -/

section PureStableIntegral

/-- Small-time integrability of the boundary-weighted pure-stable kernel on $(0, T]$. -/
theorem integrableOn_smallTime_boundaryWeighted_pureStable (d : ℕ) {α T r A B : ℝ}
    (hα : 0 ≤ α) (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    IntegrableOn (fun t : ℝ ↦
      (min 1 (A / min 1 (t ^ α⁻¹))) ^ (α / 2) *
      (min 1 (B / min 1 (t ^ α⁻¹))) ^ (α / 2) *
      min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α))) (Ioc 0 T) volume :=
  integrableOn_mono_nonneg measurableSet_Ioc
    (integrableOn_const (C := max 0 T * r ^ (-(d : ℝ) - α)) (by simp))
    (((measurable_globalBW α A).mul (measurable_globalBW α B)).mul
      (measurable_psk d α r)).aestronglyMeasurable
    (fun _ ht ↦ mul_nonneg (mul_nonneg (globalBW_nonneg ht.1.le hA) (globalBW_nonneg ht.1.le hB))
      (psk_nonneg hr ht.1.le))
    fun _ ht ↦ (mul_le_of_le_one_left (psk_nonneg hr ht.1.le)
      (globalBW_prod_le_one hα ht.1.le hA hB)).trans ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_right (ht.2.trans (le_max_right 0 T)) (Real.rpow_nonneg hr _)))

/-- Global $(0, \infty)$ integrability of the boundary-weighted pure-stable kernel when
$0 < \alpha < d$ and $r > 0$. -/
theorem integrableOn_Ioi_boundaryWeighted_pureStable {d : ℕ} {α r A B : ℝ}
    (hα : 0 < α) (hd : α < (d : ℝ)) (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    IntegrableOn (fun t : ℝ ↦
      (min 1 (A / min 1 (t ^ α⁻¹))) ^ (α / 2) *
      (min 1 (B / min 1 (t ^ α⁻¹))) ^ (α / 2) *
      min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α))) (Ioi 0) volume :=
  integrableOn_mono_nonneg measurableSet_Ioi (integrableOn_pureStableKernel hα hd hr)
    (((measurable_globalBW α A).mul (measurable_globalBW α B)).mul
      (measurable_psk d α r)).aestronglyMeasurable
    (fun _ ht ↦ mul_nonneg (mul_nonneg (globalBW_nonneg ht.le hA) (globalBW_nonneg ht.le hB))
      (psk_nonneg hr.le ht.le))
    fun _ ht ↦ mul_le_of_le_one_left (psk_nonneg hr.le ht.le)
      (globalBW_prod_le_one hα.le ht.le hA hB)

private lemma integrableOn_Ioi_smallBW_pureStable {d : ℕ} {α r A B : ℝ}
    (hα : 0 < α) (hd : α < (d : ℝ)) (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    IntegrableOn (fun t ↦ sbw α A t * sbw α B t * psk d α r t) (Ioi 0) volume :=
  integrableOn_mono_nonneg measurableSet_Ioi (integrableOn_pureStableKernel hα hd hr)
    (((measurable_smallBW α A).mul (measurable_smallBW α B)).mul
      (measurable_psk d α r)).aestronglyMeasurable
    (fun _ ht ↦ mul_nonneg (mul_nonneg (smallBW_nonneg ht.le hA) (smallBW_nonneg ht.le hB))
      (psk_nonneg hr.le ht.le))
    fun _ ht ↦ mul_le_of_le_one_left (psk_nonneg hr.le ht.le)
      (smallBW_prod_le_one hα.le ht.le hA hB)

private lemma setIntegral_Ioi_smallBW_pureStable_le {d : ℕ} {α r A B : ℝ}
    (hα : 0 < α) (hd : α < (d : ℝ)) (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∫ t in Ioi 0, sbw α A t * sbw α B t * psk d α r t ≤
      (1 + α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) *
        ((min 1 (A / r)) ^ (α / 2) * (min 1 (B / r)) ^ (α / 2)) := by
  have hs := Real.rpow_pos_of_pos hr α
  set f : ℝ → ℝ := fun t ↦ sbw α A t * sbw α B t * psk d α r t
  have hint := integrableOn_Ioi_smallBW_pureStable (d := d) hα hd hr hA hB
  rw [setIntegral_Ioi_split hs.le hint]
  set W := (min 1 (A / r)) ^ (α / 2) * (min 1 (B / r)) ^ (α / 2)
  have h1 : ∫ t in Ioc 0 (r ^ α), f t ≤ r ^ (α - (d : ℝ)) * W := by
    refine (setIntegral_mono_on measurableSet_Ioc (hint.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (C := r ^ (-(d : ℝ)) * W) (by simp)) fun t ht ↦ ?_).trans_eq
      (by rw [setIntegral_Ioc_const_mul hs.le, sub_zero, ← mul_assoc, ← Real.rpow_add hr,
        sub_eq_add_neg])
    have hprod := mul_smallBW_prod_le hα ht.1 hr ht.2 hA hB
    calc f t ≤ (sbw α A t * sbw α B t) * (t * r ^ (-(d : ℝ) - α)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _)
            (mul_nonneg (smallBW_nonneg ht.1.le hA) (smallBW_nonneg ht.1.le hB))
      _ = t * (sbw α A t * sbw α B t) * r ^ (-(d : ℝ) - α) := by ring
      _ ≤ r ^ α * W * r ^ (-(d : ℝ) - α) :=
          mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hr.le _)
      _ = r ^ (-(d : ℝ)) * W := by
          rw [show r ^ α * W * r ^ (-(d : ℝ) - α) = r ^ α * r ^ (-(d : ℝ) - α) * W by ring,
            ← Real.rpow_add hr]; congr 2; ring
  have h2 : ∫ t in Ioi (r ^ α), f t ≤ (α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) * W := by
    refine (setIntegral_mono_on measurableSet_Ioi (hint.mono_set (Ioi_subset_Ioi hs.le))
      ((integrableOn_Ioi_rpow_of_lt (by rw [neg_lt_neg_iff]; exact (one_lt_div hα).mpr hd)
        hs).const_mul W) fun t ht ↦ ?_).trans_eq
      (by rw [integral_const_mul, setIntegral_Ioi_rpow_neg_div_alpha hα hd hr]; ring)
    have ht0 : 0 < t := hs.trans ht
    have hU : ∀ U ≥ 0, sbw α U t ≤ (min 1 (U / r)) ^ (α / 2) := fun U hU ↦
      Real.rpow_le_rpow (le_min zero_le_one (div_nonneg hU (Real.rpow_nonneg ht0.le _)))
        (min_le_min le_rfl (div_le_div_of_nonneg_left hU hr
          (le_rpow_inv_of_rpow_le hα hr.le ht.le))) (by positivity)
    rw [← neg_div]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (mul_nonneg (smallBW_nonneg ht0.le hA) (smallBW_nonneg ht0.le hB))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (hU A hA) (hU B hB) (smallBW_nonneg ht0.le hB)
        (rpow_min_one_nonneg (div_nonneg hA hr.le))) (Real.rpow_nonneg ht0.le _))
  linarith

/-- Two-sided comparability of the small-time boundary-weighted pure-stable integral `I_1` on
$(0, T]$ for $r \in (0, 1)$ and $A, B \ge 0$. -/
theorem exists_smallTime_boundaryWeighted_pureStable_integral_bounds {d : ℕ} {α T : ℝ}
    (hα : 0 < α) (hd : α < (d : ℝ)) (hT : 0 < T) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, ∀ A ≥ 0, ∀ B ≥ 0,
        c₁ * r ^ (α - (d : ℝ)) * (min 1 (A / r)) ^ (α / 2) * (min 1 (B / r)) ^ (α / 2) ≤
          (∫ t in Ioc 0 T,
            (min 1 (A / min 1 (t ^ α⁻¹))) ^ (α / 2) *
            (min 1 (B / min 1 (t ^ α⁻¹))) ^ (α / 2) *
            min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α))) ∧
        (∫ t in Ioc 0 T,
            (min 1 (A / min 1 (t ^ α⁻¹))) ^ (α / 2) *
            (min 1 (B / min 1 (t ^ α⁻¹))) ^ (α / 2) *
            min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α))) ≤
          c₂ * r ^ (α - (d : ℝ)) * (min 1 (A / r)) ^ (α / 2) * (min 1 (B / r)) ^ (α / 2) := by
  let T₀ : ℝ := min 1 T; have hT₀_pos : 0 < T₀ := lt_min zero_lt_one hT
  have hT₀_le1 : T₀ ≤ 1 := min_le_left 1 T; have hT₀_leT : T₀ ≤ T := min_le_right 1 T
  refine ⟨T₀ ^ (2 : ℕ) / 4, 1 + α / ((d : ℝ) - α) + max 0 (T - 1), by positivity, by
    linarith [div_pos hα (by linarith : (0 : ℝ) < d - α), le_max_left (0 : ℝ) (T - 1)],
    fun r hr A hA B hB ↦ ?_⟩
  have hr0 := hr.1; have hr1 := hr.2; have hs := Real.rpow_pos_of_pos hr0 α
  set W := (min 1 (A / r)) ^ (α / 2) * (min 1 (B / r)) ^ (α / 2)
  have hW : 0 ≤ W := mul_nonneg (rpow_min_one_nonneg (div_nonneg hA hr0.le))
    (rpow_min_one_nonneg (div_nonneg hB hr0.le))
  set f : ℝ → ℝ := fun t ↦ bw α A t * bw α B t * psk d α r t
  have hint : IntegrableOn f (Ioc 0 T) volume :=
    integrableOn_smallTime_boundaryWeighted_pureStable d hα.le hr0.le hA hB
  have hf_nn : ∀ t > 0, 0 ≤ f t := fun t ht ↦ mul_nonneg
    (mul_nonneg (globalBW_nonneg ht.le hA) (globalBW_nonneg ht.le hB)) (psk_nonneg hr0.le ht.le)
  constructor
  · let a₀ : ℝ := (T₀ / 2) * r ^ α; let b₀ : ℝ := T₀ * r ^ α
    have ha₀_pos : 0 < a₀ := by dsimp [a₀]; positivity
    have hsub : Ioc a₀ b₀ ⊆ Ioc 0 T := fun t ht ↦ ⟨ha₀_pos.trans ht.1, ht.2.trans
      ((mul_le_of_le_one_right hT₀_pos.le (Real.rpow_le_one hr0.le hr1.le hα.le)).trans hT₀_leT)⟩
    rw [show (T₀ ^ (2 : ℕ) / 4) * r ^ (α - (d : ℝ)) *
        (min 1 (A / r)) ^ (α / 2) * (min 1 (B / r)) ^ (α / 2) =
        ∫ _t in Ioc a₀ b₀, (T₀ / 2) * r ^ (-(d : ℝ)) * W by
      rw [setIntegral_Ioc_const_mul (by dsimp [a₀, b₀]; nlinarith),
        show b₀ - a₀ = (T₀ / 2) * r ^ α by dsimp [a₀, b₀]; ring,
        show (T₀ / 2) * r ^ α * ((T₀ / 2) * r ^ (-(d : ℝ)) * W) =
          (T₀ ^ (2 : ℕ) / 4) * (r ^ α * r ^ (-(d : ℝ))) * W by ring,
        ← Real.rpow_add hr0, ← sub_eq_add_neg]; dsimp [W]; ring]
    refine setIntegral_mono_on_subset measurableSet_Ioc measurableSet_Ioc hsub
      (integrableOn_const (by simp)) hint (fun t ht ↦ hf_nn t ht.1) fun t ht ↦ ?_
    have ht0 : 0 < t := ha₀_pos.trans ht.1
    have ht_le_s : t ≤ r ^ α := ht.2.trans (mul_le_of_le_one_left hs.le hT₀_le1)
    have htp : t ^ α⁻¹ ≤ r := rpow_inv_le_of_le_rpow hα ht0.le hr0.le ht_le_s
    have hU : ∀ U ≥ 0, (min 1 (U / r)) ^ (α / 2) ≤ bw α U t := fun U hU ↦ by
      rw [bw, min_eq_right (htp.trans hr1.le)]
      exact Real.rpow_le_rpow (le_min zero_le_one (div_nonneg hU hr0.le))
        (min_le_min le_rfl (div_le_div_of_nonneg_left hU (Real.rpow_pos_of_pos ht0 _) htp))
        (by positivity)
    rw [psk, min_eq_right ((mul_rpow_le_rpow_neg_div_iff hα ht0 hr0).mpr ht_le_s),
      show (T₀ / 2) * r ^ (-(d : ℝ)) * W = W * ((T₀ / 2) * r ^ (-(d : ℝ))) by ring]
    refine mul_le_mul (mul_le_mul (hU A hA) (hU B hB) (rpow_min_one_nonneg (div_nonneg hB hr0.le))
      (globalBW_nonneg ht0.le hA)) ((show (T₀ / 2) * r ^ (-(d : ℝ)) = a₀ * r ^ (-(d : ℝ) - α) by
        dsimp [a₀]; rw [mul_assoc, ← Real.rpow_add hr0]; congr 2; ring).trans_le
        (mul_le_mul_of_nonneg_right ht.1.le (Real.rpow_nonneg hr0.le _)))
      (by positivity) (mul_nonneg (globalBW_nonneg ht0.le hA) (globalBW_nonneg ht0.le hB))
  · have hu : Ioc 0 T = Ioc 0 T₀ ∪ Ioc T₀ T := (Ioc_union_Ioc_eq_Ioc hT₀_pos.le hT₀_leT).symm
    change ∫ t in Ioc 0 T, f t ≤ _
    rw [hu, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set (hu ▸ subset_union_left)) (hint.mono_set (hu ▸ subset_union_right))]
    have hpart1 : ∫ t in Ioc 0 T₀, f t ≤ (1 + α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) * W :=
      (setIntegral_mono_on_subset measurableSet_Ioc measurableSet_Ioi Ioc_subset_Ioi_self
        (hint.mono_set (Ioc_subset_Ioc_right hT₀_leT))
        (integrableOn_Ioi_smallBW_pureStable hα hd hr0 hA hB)
        (fun _ ht ↦ mul_nonneg (mul_nonneg (smallBW_nonneg ht.le hA) (smallBW_nonneg ht.le hB))
          (psk_nonneg hr0.le ht.le))
        fun _ ht ↦ by dsimp only [f, bw, sbw]; rw [min_eq_right (Real.rpow_le_one ht.1.le
          (ht.2.trans hT₀_le1) (inv_nonneg.mpr hα.le))]).trans
        (setIntegral_Ioi_smallBW_pureStable_le hα hd hr0 hA hB)
    have hpart2 : ∫ t in Ioc T₀ T, f t ≤ max 0 (T - 1) * r ^ (α - (d : ℝ)) * W := by
      by_cases hT1 : T ≤ 1
      · rw [show T₀ = T from min_eq_right hT1, Ioc_self, setIntegral_empty]
        exact mul_nonneg (mul_nonneg (le_max_left 0 _) (Real.rpow_nonneg hr0.le _)) hW
      · push Not at hT1
        rw [show T₀ = 1 from min_eq_left hT1.le, max_eq_right (by linarith : (0 : ℝ) ≤ T - 1)]
        refine (setIntegral_mono_on measurableSet_Ioc
          (hint.mono_set (Ioc_subset_Ioc_left zero_le_one))
          (integrableOn_const (C := r ^ (α - (d : ℝ)) * W) (by simp)) fun t ht ↦ ?_).trans_eq
          (by rw [setIntegral_Ioc_const_mul hT1.le, mul_assoc])
        dsimp only [f, bw]
        rw [min_eq_left (Real.one_le_rpow ht.1.le (inv_nonneg.mpr hα.le)), div_one, div_one]
        have hk : psk d α r t ≤ r ^ (α - (d : ℝ)) :=
          ((min_le_left _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos ht.1.le
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hα.le))).trans
            (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le (by linarith))
        exact (mul_le_mul (mul_le_mul (rpow_min_le_div hα hA hr0 hr1.le)
          (rpow_min_le_div hα hB hr0 hr1.le) (rpow_min_one_nonneg hB)
          (rpow_min_one_nonneg (div_nonneg hA hr0.le))) hk
          (psk_nonneg hr0.le (zero_le_one.trans ht.1.le)) hW).trans_eq (mul_comm _ _)
    have htot := add_le_add hpart1 hpart2; dsimp [W] at htot; linarith

/-- Global $(0, \infty)$ two-sided comparability of the boundary-weighted pure-stable integral for
all $r > 0$ and $A, B \ge 0$ when $0 < \alpha < d$. -/
theorem exists_Ioi_boundaryWeighted_pureStable_integral_bounds {d : ℕ} {α : ℝ}
    (hα : 0 < α) (hd : α < (d : ℝ)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ r > 0, ∀ A ≥ 0, ∀ B ≥ 0,
        c₁ * r ^ (α - (d : ℝ)) *
          (min 1 (A / min 1 r)) ^ (α / 2) * (min 1 (B / min 1 r)) ^ (α / 2) ≤
          (∫ t in Ioi 0,
            (min 1 (A / min 1 (t ^ α⁻¹))) ^ (α / 2) *
            (min 1 (B / min 1 (t ^ α⁻¹))) ^ (α / 2) *
            min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α))) ∧
        (∫ t in Ioi 0,
            (min 1 (A / min 1 (t ^ α⁻¹))) ^ (α / 2) *
            (min 1 (B / min 1 (t ^ α⁻¹))) ^ (α / 2) *
            min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α))) ≤
          c₂ * r ^ (α - (d : ℝ)) *
            (min 1 (A / min 1 r)) ^ (α / 2) * (min 1 (B / min 1 r)) ^ (α / 2) := by
  obtain ⟨c₁₀, c₂₀, hc₁₀, _, hsm⟩ :=
    exists_smallTime_boundaryWeighted_pureStable_integral_bounds (d := d) (T := 1) hα hd zero_lt_one
  refine ⟨min c₁₀ (α / ((d : ℝ) - α)), max (c₂₀ + α / ((d : ℝ) - α)) (1 + α / ((d : ℝ) - α)),
    lt_min hc₁₀ (div_pos hα (by linarith)), lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun r hr A hA B hB ↦ ?_⟩
  set f : ℝ → ℝ := fun t ↦ bw α A t * bw α B t * psk d α r t
  have hint : IntegrableOn f (Ioi 0) volume :=
    integrableOn_Ioi_boundaryWeighted_pureStable hα hd hr hA hB
  have hf_nn : ∀ t > 0, 0 ≤ f t := fun t ht ↦ mul_nonneg
    (mul_nonneg (globalBW_nonneg ht.le hA) (globalBW_nonneg ht.le hB)) (psk_nonneg hr.le ht.le)
  by_cases hr1 : r < 1
  · rw [min_eq_right hr1.le]; obtain ⟨hlo, hhi⟩ := hsm r ⟨hr, hr1⟩ A hA B hB
    set W := (min 1 (A / r)) ^ (α / 2) * (min 1 (B / r)) ^ (α / 2)
    have hW : 0 ≤ W := mul_nonneg (rpow_min_one_nonneg (div_nonneg hA hr.le))
      (rpow_min_one_nonneg (div_nonneg hB hr.le))
    change _ ≤ ∫ t in Ioi 0, f t ∧ (∫ t in Ioi 0, f t) ≤ _
    rw [setIntegral_Ioi_split zero_le_one hint]
    have htail_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), f t :=
      setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hf_nn t (zero_lt_one.trans ht)
    have htail_le : ∫ t in Ioi (1 : ℝ), f t ≤ (α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) * W := by
      have hmono : ∫ t in Ioi (1 : ℝ), f t ≤ (α / ((d : ℝ) - α)) * W := by
        refine (setIntegral_mono_on measurableSet_Ioi (hint.mono_set (Ioi_subset_Ioi zero_le_one))
          ((integrableOn_Ioi_rpow_of_lt (by rw [neg_lt_neg_iff]; exact (one_lt_div hα).mpr hd)
            zero_lt_one).const_mul W) fun t ht ↦ ?_).trans_eq ?_
        · dsimp only [f, bw]
          rw [min_eq_left (Real.one_le_rpow ht.le (inv_nonneg.mpr hα.le)), div_one, div_one,
            ← neg_div]
          exact (mul_le_mul_of_nonneg_left (min_le_left _ _)
            (mul_nonneg (rpow_min_one_nonneg hA) (rpow_min_one_nonneg hB))).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul (rpow_min_le_div hα hA hr hr1.le)
              (rpow_min_le_div hα hB hr hr1.le) (rpow_min_one_nonneg hB)
              (rpow_min_one_nonneg (div_nonneg hA hr.le)))
              (Real.rpow_nonneg (zero_le_one.trans ht.le) _))
        · rw [integral_const_mul, setIntegral_Ioi_rpow_neg_div ((one_lt_div hα).mpr hd) zero_lt_one,
            Real.one_rpow]
          have := sub_ne_zero.mpr hd.ne'; have := sub_ne_zero.mpr ((one_lt_div hα).mpr hd).ne'
          field_simp
      exact hmono.trans ((show α / ((d : ℝ) - α) * W = (α / ((d : ℝ) - α)) * 1 * W by ring) ▸
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1.le (by linarith))
          (div_nonneg hα.le (by linarith))) hW)
    refine ⟨(((by dsimp [W]; ring : _ = min c₁₀ (α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) * W
      ).trans_le (mul_mul_le_mul_mul (min_le_left _ _) (Real.rpow_nonneg hr.le _) hW)).trans_eq
      (by dsimp [W]; ring)).trans (hlo.trans (le_add_of_nonneg_right htail_nn)), ?_⟩
    have hsum : (∫ t in Ioc (0 : ℝ) 1, f t) + (∫ t in Ioi (1 : ℝ), f t) ≤
        (c₂₀ + α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) * W := by dsimp [W] at htail_le ⊢; linarith
    exact (hsum.trans (mul_mul_le_mul_mul (le_max_left _ _) (Real.rpow_nonneg hr.le _) hW)).trans_eq
      (by dsimp [W]; ring)
  · push Not at hr1; rw [min_eq_left hr1, div_one, div_one]
    set W := (min 1 A) ^ (α / 2) * (min 1 B) ^ (α / 2)
    have hW : 0 ≤ W := mul_nonneg (rpow_min_one_nonneg hA) (rpow_min_one_nonneg hB)
    have hs1 : 1 ≤ r ^ α := Real.one_le_rpow hr1 hα.le
    have hs0 : 0 < r ^ α := zero_lt_one.trans_le hs1
    change _ ≤ ∫ t in Ioi 0, f t ∧ (∫ t in Ioi 0, f t) ≤ _
    constructor
    · refine (((by dsimp [W]; ring : _ = min c₁₀ (α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) * W
        ).trans_le (mul_mul_le_mul_mul (min_le_right _ _) (Real.rpow_nonneg hr.le _) hW)).trans_eq
        (by rw [show (α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) * W =
            ∫ t in Ioi (r ^ α), W * t ^ (-((d : ℝ) / α)) by
          rw [integral_const_mul, setIntegral_Ioi_rpow_neg_div_alpha hα hd hr]; ring])).trans ?_
      refine setIntegral_mono_on_subset measurableSet_Ioi measurableSet_Ioi (Ioi_subset_Ioi hs0.le)
        ((integrableOn_Ioi_rpow_of_lt (by rw [neg_lt_neg_iff]; exact (one_lt_div hα).mpr hd)
          hs0).const_mul W) hint (fun t ht ↦ hf_nn t ht) fun t ht ↦ ?_
      have hmin : psk d α r t = t ^ (-(d : ℝ) / α) := min_eq_left (by
        by_contra hlt; push Not at hlt
        exact not_le.mpr ht ((mul_rpow_le_rpow_neg_div_iff hα (hs0.trans ht) hr).mp hlt.le))
      dsimp only [f, bw]; rw [hmin, min_eq_left (Real.one_le_rpow (hs1.trans ht.le)
        (inv_nonneg.mpr hα.le)), div_one, div_one, ← neg_div]
    · rw [setIntegral_Ioi_split hs0.le hint]
      have hpart1 : ∫ t in Ioc 0 (r ^ α), f t ≤ r ^ (α - (d : ℝ)) * W := by
        refine (setIntegral_mono_on measurableSet_Ioc (hint.mono_set Ioc_subset_Ioi_self)
          (integrableOn_const (C := r ^ (-(d : ℝ)) * W) (by simp)) fun t ht ↦ ?_).trans_eq
          (by rw [setIntegral_Ioc_const_mul hs0.le, sub_zero, ← mul_assoc, ← Real.rpow_add hr,
            sub_eq_add_neg])
        have hprod : t * (bw α A t * bw α B t) ≤ r ^ α * W := by
          by_cases ht1 : t ≤ 1
          · dsimp only [bw]
            rw [min_eq_right (Real.rpow_le_one ht.1.le ht1 (inv_nonneg.mpr hα.le))]
            have h1 := mul_smallBW_prod_le (r := 1) hα ht.1 zero_lt_one (by simpa using ht1) hA hB
            simp only [Real.one_rpow, one_mul, div_one] at h1
            exact h1.trans (le_mul_of_one_le_left hW hs1)
          · push Not at ht1; dsimp only [bw]
            rw [min_eq_left (Real.one_le_rpow ht1.le (inv_nonneg.mpr hα.le)), div_one, div_one]
            exact mul_le_mul_of_nonneg_right ht.2 hW
        exact (((mul_le_mul_of_nonneg_left (min_le_right _ _)
          (mul_nonneg (globalBW_nonneg ht.1.le hA) (globalBW_nonneg ht.1.le hB))).trans_eq
          (by ring)).trans (mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hr.le _))).trans_eq
          (by rw [show r ^ α * W * r ^ (-(d : ℝ) - α) = (r ^ α * r ^ (-(d : ℝ) - α)) * W by ring,
            ← Real.rpow_add hr]; congr 2; ring)
      have htail : ∫ t in Ioi (r ^ α), f t ≤ (α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) * W :=
        (setIntegral_mono_on measurableSet_Ioi (hint.mono_set (Ioi_subset_Ioi hs0.le))
          ((integrableOn_Ioi_rpow_of_lt (by rw [neg_lt_neg_iff]; exact (one_lt_div hα).mpr hd)
            hs0).const_mul W) fun t ht ↦ by
            dsimp only [f, bw]
            rw [min_eq_left (Real.one_le_rpow (hs1.trans ht.le) (inv_nonneg.mpr hα.le)),
              div_one, div_one, ← neg_div]
            exact mul_le_mul_of_nonneg_left (min_le_left _ _) hW).trans_eq
          (by rw [integral_const_mul, setIntegral_Ioi_rpow_neg_div_alpha hα hd hr]; ring)
      exact ((by linarith : _ ≤ (1 + α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) * W).trans
        (mul_mul_le_mul_mul (le_max_right _ _) (Real.rpow_nonneg hr.le _) hW)).trans_eq
        (by dsimp [W]; ring)

end PureStableIntegral

/-! ### 3. Incomplete-Gamma Substitution Identity and Large-Time Profile Integral (`II`) -/

section LargeTimeIntegral

/-- Incomplete-gamma Gaussian substitution identity:
$\int_s^\infty t^{-d/2} e^{-a r^2 / t}\,dt = (a r^2)^{1 - d/2} \int_0^{a r^2 / s} u^{d/2 - 2}
e^{-u}\,du$ for $a, r, s > 0$. -/
theorem setIntegral_Ioi_rpow_mul_exp_neg_div (d : ℕ) {a r s : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) :
    ∫ t in Ioi s, t ^ (-(d : ℝ) / 2) * Real.exp (-a * r ^ (2 : ℕ) / t) =
      (a * r ^ (2 : ℕ)) ^ (1 - (d : ℝ) / 2) *
        ∫ u in Ioo 0 (a * r ^ (2 : ℕ) / s), u ^ ((d : ℝ) / 2 - 2) * Real.exp (-u) := by
  set C : ℝ := a * r ^ (2 : ℕ); have hC : 0 < C := by dsimp [C]; positivity
  have himg : (fun t : ℝ ↦ C / t) '' Ioi s = Ioo 0 (C / s) := by
    ext u; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨div_pos hC (hs.trans ht), div_lt_div_of_pos_left hC hs ht⟩
    · rintro ⟨hu0, hus⟩; refine ⟨C / u, ?_, div_div_cancel₀ hC.ne'⟩
      rw [mem_Ioi, lt_div_iff₀ hu0, mul_comm]; exact (lt_div_iff₀ hs).mp hus
  have hinj : InjOn (fun t : ℝ ↦ C / t) (Ioi s) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    have := (hs.trans ht₁).ne'; have := (hs.trans ht₂).ne'
    have hmul := congr_arg (fun z ↦ z * (t₁ * t₂)) h; field_simp at hmul; exact hmul.symm
  have hderiv : ∀ t ∈ Ioi s,
      HasDerivWithinAt (fun t : ℝ ↦ C / t) (-C / t ^ (2 : ℕ)) (Ioi s) t := fun t ht ↦ by
    simpa [div_eq_mul_inv, neg_mul] using
      ((hasDerivAt_inv (hs.trans ht).ne').const_mul C).hasDerivWithinAt
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ ↦ u ^ ((d : ℝ) / 2 - 2) * Real.exp (-u))
  rw [himg] at hsub; rw [hsub, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := hs.trans ht
  have habs : |-C / t ^ (2 : ℕ)| = C * t ^ (-2 : ℝ) := by
    rw [abs_div, abs_neg, abs_of_pos hC, abs_of_pos (pow_pos ht0 2),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast,
      div_eq_mul_inv]
  have hpow : (C / t) ^ ((d : ℝ) / 2 - 2) = C ^ ((d : ℝ) / 2 - 2) * t ^ (2 - (d : ℝ) / 2) := by
    rw [Real.div_rpow hC.le ht0.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le]; congr 2; ring
  have hC_cancel : C ^ (1 - (d : ℝ) / 2) * (C * C ^ ((d : ℝ) / 2 - 2)) = 1 := by
    have h1 : C * C ^ ((d : ℝ) / 2 - 2) = C ^ ((d : ℝ) / 2 - 1) := by
      simpa [Real.rpow_one, show 1 + ((d : ℝ) / 2 - 2) = (d : ℝ) / 2 - 1 by ring] using
        (Real.rpow_add hC 1 ((d : ℝ) / 2 - 2)).symm
    rw [h1, ← Real.rpow_add hC, show 1 - (d : ℝ) / 2 + ((d : ℝ) / 2 - 1) = 0 by ring,
      Real.rpow_zero]
  have ht_comb : t ^ (-2 : ℝ) * t ^ (2 - (d : ℝ) / 2) = t ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  simp only [smul_eq_mul, habs, hpow, show -a * r ^ (2 : ℕ) / t = -(C / t) by dsimp [C]; ring]
  have h1 : t ^ (-(d : ℝ) / 2) = C ^ (1 - (d : ℝ) / 2) * (C * C ^ ((d : ℝ) / 2 - 2)) *
      (t ^ (-2 : ℝ) * t ^ (2 - (d : ℝ) / 2)) := by rw [hC_cancel, one_mul, ht_comb]
  rw [h1]; ring

/-- Tail integrability of the Gaussian integrand $t^{-d/2} e^{-a r^2 / t}$ on $(s, \infty)$ when
$d > 2$, $a \ge 0$, and $s > 0$. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_div {d : ℕ} {a r s : ℝ}
    (hd : 2 < (d : ℝ)) (ha : 0 ≤ a) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(d : ℝ) / 2) * Real.exp (-a * r ^ (2 : ℕ) / t))
      (Ioi s) volume :=
  integrableOn_mono_nonneg measurableSet_Ioi
    (integrableOn_Ioi_rpow_of_lt (a := -(d : ℝ) / 2) (by linarith) hs)
    ((measurable_id.pow_const _).mul (measurable_const.div measurable_id).exp).aestronglyMeasurable
    (fun _ ht ↦ mul_nonneg (Real.rpow_nonneg (hs.trans ht).le _) (Real.exp_pos _).le) fun _ ht ↦
    mul_le_of_le_one_right (Real.rpow_nonneg (hs.trans ht).le _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg r])
        (hs.trans ht).le))

/-- Large-time integrability of $t \mapsto \Psi^2_{a, T}(t, r)$ on $(T, \infty)$ when
$\beta \ne 0$, $d > 2$, $a > 0$, $T > 0$, and $r > 0$. -/
theorem integrableOn_Ioi_stableLikeLargeTimeProfile {β : ℝ≥0∞} (hβ : β ≠ 0) {d : ℕ}
    (α : ℝ) {a T r : ℝ} (hd : 2 < (d : ℝ)) (ha : 0 < a) (hT : 0 < T) (hr : 0 < r) :
    IntegrableOn (fun t ↦ stableLikeLargeTimeProfile β d α a T t r) (Ioi T) volume :=
  integrableOn_mono_nonneg measurableSet_Ioi
    (integrableOn_Ioi_rpow_of_lt (a := -(d : ℝ) / 2) (by linarith) hT)
    (measurable_stableLikeLargeTimeProfile_left β d α a T r).aestronglyMeasurable
    (fun _ _ ↦ stableLikeLargeTimeProfile_nonneg ..) fun _ ht ↦
      largeTimeProfile_le_rpow hβ ha hT (hT.trans ht) hr

/-- Two-sided large-time profile integral bounds (`II`) on $(T, \infty)$ for $\beta \ne 0$,
$d > 2$, $a > 0$, $T > 0$: comparable to $1$ on $r \in (0, 1)$ and to $r^{2 - d}$ on $r \ge 1$. -/
theorem exists_largeTime_profile_integral_bounds {β : ℝ≥0∞} (hβ : β ≠ 0) {d : ℕ}
    (α : ℝ) {a T : ℝ} (hd : 2 < (d : ℝ)) (ha : 0 < a) (hT : 0 < T) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        c₁ ≤ (∫ t in Ioi T, stableLikeLargeTimeProfile β d α a T t r) ∧
        (∫ t in Ioi T, stableLikeLargeTimeProfile β d α a T t r) ≤ c₂) ∧
      (∀ r ≥ 1,
        c₁ * r ^ (2 - (d : ℝ)) ≤ (∫ t in Ioi T, stableLikeLargeTimeProfile β d α a T t r) ∧
        (∫ t in Ioi T, stableLikeLargeTimeProfile β d α a T t r) ≤ c₂ * r ^ (2 - (d : ℝ))) := by
  let θ : ℝ := if β ≤ 1 then β.toReal else 1
  have hθ : 0 < θ := by
    dsimp [θ]; split_ifs with hβ1
    · exact ENNReal.toReal_pos hβ (lt_of_le_of_lt hβ1 ENNReal.one_lt_top).ne
    · exact zero_lt_one
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  let k : ℕ := Nat.ceil ((d : ℝ) / θ)
  let c₁ : ℝ := Real.exp (-a / T) * (2 / ((d : ℝ) - 2)) * T ^ (1 - (d : ℝ) / 2)
  let c₂ : ℝ := (2 / ((d : ℝ) - 2)) * T ^ (1 - (d : ℝ) / 2) +
    T ^ (1 - (d : ℝ) / 2) * ((k.factorial : ℝ) / a ^ k) +
    T ^ (1 + (d : ℝ) / 2) * ((d.factorial : ℝ) / a ^ d)
  refine ⟨c₁, c₂, by dsimp [c₁]; positivity, by dsimp [c₂]; positivity, fun r hr ↦ ?_,
    fun r hr ↦ ?_⟩
  · have hr0 := hr.1; have hr1 := hr.2
    have hint := integrableOn_Ioi_stableLikeLargeTimeProfile hβ α hd ha hT hr0
    constructor
    · rw [show c₁ = ∫ t in Ioi T, Real.exp (-a / T) * t ^ (-(d : ℝ) / 2) by
        rw [integral_const_mul, setIntegral_Ioi_rpow_neg_half hd hT]; dsimp [c₁]; ring]
      exact setIntegral_mono_on measurableSet_Ioi
        ((integrableOn_Ioi_rpow_of_lt (a := -(d : ℝ) / 2) (by linarith) hT).const_mul _) hint
        fun _ ht ↦ exp_mul_rpow_le_largeTimeProfile hβ ha hT (hT.trans ht) hr0
          ((div_le_div_of_nonneg_right (by nlinarith : r ^ (2 : ℕ) ≤ 1) (hT.trans ht).le).trans
            (one_div_le_one_div_of_le hT ht.le))
    · refine (setIntegral_mono_on measurableSet_Ioi hint
        (integrableOn_Ioi_rpow_of_lt (a := -(d : ℝ) / 2) (by linarith) hT)
        fun _ ht ↦ largeTimeProfile_le_rpow hβ ha hT (hT.trans ht) hr0).trans ?_
      rw [setIntegral_Ioi_rpow_neg_half hd hT]; dsimp [c₂]
      linarith [show 0 ≤ T ^ (1 - (d : ℝ) / 2) * ((k.factorial : ℝ) / a ^ k) by positivity,
        show 0 ≤ T ^ (1 + (d : ℝ) / 2) * ((d.factorial : ℝ) / a ^ d) by positivity]
  · have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hTr2_ge : T ≤ T * r ^ (2 : ℕ) := le_mul_of_one_le_right hT.le (one_le_pow₀ hr)
    have hTr2_pos : 0 < T * r ^ (2 : ℕ) := mul_pos hT (pow_pos hr0 2)
    have hint := integrableOn_Ioi_stableLikeLargeTimeProfile hβ α hd ha hT hr0
    have hpow_Tr2 : (T * r ^ (2 : ℕ)) ^ (1 - (d : ℝ) / 2) =
        T ^ (1 - (d : ℝ) / 2) * r ^ (2 - (d : ℝ)) := by
      rw [Real.mul_rpow hT.le (sq_nonneg r), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
      congr 2; norm_num; ring
    constructor
    · rw [show c₁ * r ^ (2 - (d : ℝ)) =
          ∫ t in Ioi (T * r ^ (2 : ℕ)), Real.exp (-a / T) * t ^ (-(d : ℝ) / 2) by
        rw [integral_const_mul, setIntegral_Ioi_rpow_neg_half hd hTr2_pos, hpow_Tr2]
        dsimp [c₁]; ring]
      exact setIntegral_mono_on_subset measurableSet_Ioi measurableSet_Ioi (Ioi_subset_Ioi hTr2_ge)
        ((integrableOn_Ioi_rpow_of_lt (a := -(d : ℝ) / 2) (by linarith) hTr2_pos).const_mul _)
        hint (fun _ _ ↦ stableLikeLargeTimeProfile_nonneg ..) fun _ ht ↦
        exp_mul_rpow_le_largeTimeProfile hβ ha hT (hTr2_pos.trans ht) hr0
          (by rw [div_le_div_iff₀ (hTr2_pos.trans ht) hT, one_mul, mul_comm]; exact ht.le)
    · rw [setIntegral_Ioi_split hTr2_ge hint]
      have htail : ∫ t in Ioi (T * r ^ (2 : ℕ)), stableLikeLargeTimeProfile β d α a T t r ≤
          (2 / ((d : ℝ) - 2)) * T ^ (1 - (d : ℝ) / 2) * r ^ (2 - (d : ℝ)) :=
        (setIntegral_mono_on measurableSet_Ioi (hint.mono_set (Ioi_subset_Ioi hTr2_ge))
          (integrableOn_Ioi_rpow_of_lt (a := -(d : ℝ) / 2) (by linarith) hTr2_pos) fun _ ht ↦
            largeTimeProfile_le_rpow hβ ha hT (hTr2_pos.trans ht) hr0).trans_eq
          (by rw [setIntegral_Ioi_rpow_neg_half hd hTr2_pos, hpow_Tr2, mul_assoc])
      set M : ℝ := T ^ (-(d : ℝ) / 2) * ((k.factorial : ℝ) / a ^ k) +
        T ^ ((d : ℝ) / 2) * ((d.factorial : ℝ) / a ^ d)
      have hmid : ∫ t in Ioc T (T * r ^ (2 : ℕ)), stableLikeLargeTimeProfile β d α a T t r ≤
          (T ^ (1 - (d : ℝ) / 2) * ((k.factorial : ℝ) / a ^ k) +
            T ^ (1 + (d : ℝ) / 2) * ((d.factorial : ℝ) / a ^ d)) * r ^ (2 - (d : ℝ)) := by
        refine ((setIntegral_mono_on measurableSet_Ioc (hint.mono_set Ioc_subset_Ioi_self)
          (integrableOn_const (C := M * r ^ (-(d : ℝ))) (by simp)) fun t ht ↦ ?_).trans_eq
          (setIntegral_Ioc_const_mul hTr2_ge)).trans ?_
        · have ht0 : 0 < t := hT.trans ht.1
          obtain ⟨X, _, hX_ge, heq⟩ := exists_largeTimeProfile_eq_mul_exp hβ d α T t r ht0 hT hr0
          rw [heq]
          have hmin : Real.exp (-a * min X (r ^ (2 : ℕ) / t)) ≤
              Real.exp (-a * r ^ θ) + Real.exp (-a * (r ^ (2 : ℕ) / t)) := by
            refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
              (min_le_min (hX_ge hr) le_rfl) (neg_nonpos.mpr ha.le))).trans ?_
            rcases min_cases (r ^ θ) (r ^ (2 : ℕ) / t) with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
            · rw [h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
          have h1 : t ^ (-(d : ℝ) / 2) * Real.exp (-a * r ^ θ) ≤
              T ^ (-(d : ℝ) / 2) * ((k.factorial : ℝ) / a ^ k) * r ^ (-(d : ℝ)) :=
            (mul_le_mul (Real.rpow_le_rpow_of_nonpos hT ht.1.le (by linarith))
              (exp_neg_mul_le_rpow_neg_dim (d := d) ha hθ hr) (Real.exp_pos _).le
              (Real.rpow_nonneg hT.le _)).trans_eq (by ring)
          have h2 : t ^ (-(d : ℝ) / 2) * Real.exp (-a * (r ^ (2 : ℕ) / t)) ≤
              T ^ ((d : ℝ) / 2) * ((d.factorial : ℝ) / a ^ d) * r ^ (-(d : ℝ)) := by
            have htd : t ^ ((d : ℝ) / 2) ≤ T ^ ((d : ℝ) / 2) * r ^ d := by
              have hle := Real.rpow_le_rpow ht0.le ht.2 (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
              rwa [Real.mul_rpow hT.le (sq_nonneg r), ← Real.rpow_natCast r 2,
                ← Real.rpow_mul hr0.le, show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by
                  norm_num; ring, Real.rpow_natCast] at hle
            have ht1 : t ^ (-(d : ℝ) / 2) * t ^ d = t ^ ((d : ℝ) / 2) := by
              rw [← Real.rpow_natCast t d, ← Real.rpow_add ht0]; congr 1; ring
            rw [neg_mul]
            refine (mul_le_mul_of_nonneg_left (exp_neg_le_factorial_div_pow
              (u := a * (r ^ (2 : ℕ) / t)) (by positivity) d) (Real.rpow_nonneg ht0.le _)).trans ?_
            rw [mul_pow, div_pow, pow_right_comm, sq, Real.rpow_neg hr0.le, Real.rpow_natCast]
            have := pow_ne_zero d ha.ne'; have := pow_ne_zero d hr0.ne'
            have := pow_ne_zero d ht0.ne'
            rw [show t ^ (-(d : ℝ) / 2) * ((d.factorial : ℝ) / (a ^ d * (r ^ d * r ^ d / t ^ d))) =
                ((d.factorial : ℝ) / a ^ d) * (r ^ d)⁻¹ * (t ^ ((d : ℝ) / 2) / r ^ d) by
              rw [← ht1]; field_simp]
            exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hr0 d)).mpr htd)
              (by positivity)).trans_eq (by ring)
          have htot := (mul_le_mul_of_nonneg_left hmin
            (Real.rpow_nonneg ht0.le (-(d : ℝ) / 2))).trans_eq (mul_add _ _ _)
          dsimp [M]; linarith
        · refine (mul_le_mul_of_nonneg_right (sub_le_self _ hT.le)
            (mul_nonneg (by dsimp [M]; positivity) (Real.rpow_nonneg hr0.le _))).trans_eq ?_
          have hT1 : T * T ^ (-(d : ℝ) / 2) = T ^ (1 - (d : ℝ) / 2) := by
            simpa [Real.rpow_one, sub_eq_add_neg, neg_div] using
              (Real.rpow_add hT 1 (-(d : ℝ) / 2)).symm
          have hT2 : T * T ^ ((d : ℝ) / 2) = T ^ (1 + (d : ℝ) / 2) := by
            simpa [Real.rpow_one] using (Real.rpow_add hT 1 ((d : ℝ) / 2)).symm
          have hr_comb : r ^ (2 : ℕ) * r ^ (-(d : ℝ)) = r ^ (2 - (d : ℝ)) := by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]; norm_num; rfl
          dsimp [M]; linear_combination
            ((k.factorial : ℝ) / a ^ k) * r ^ (2 - (d : ℝ)) * hT1 +
            ((d.factorial : ℝ) / a ^ d) * r ^ (2 - (d : ℝ)) * hT2 +
            (T * T ^ (-(d : ℝ) / 2) * ((k.factorial : ℝ) / a ^ k) +
              T * T ^ ((d : ℝ) / 2) * ((d.factorial : ℝ) / a ^ d)) * hr_comb
      dsimp [c₂]; linarith

end LargeTimeIntegral

/-! ### 4. Far-Field Small-Time Boundary-Weighted Integral Upper Bound (`I_2`) -/

section FarFieldSmallTime

private lemma smallTimeProfile_le_bound_on_Ioc (β : ℝ≥0∞) (d : ℕ) {α a b T t r : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (ht : t ∈ Ioc 0 T) (hr : 0 < r) :
    stableLikeSmallTimeProfile β d α a b T t r ≤ max 1 (max T (T * r ^ (-(d : ℝ) - α))) := by
  have hT : 0 < T := ht.1.trans_le ht.2
  by_cases hβ1 : β ≤ 1
  · rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht.1 hT hr]
    exact (((min_le_right _ _).trans (mul_le_of_le_one_right
      (mul_nonneg ht.1.le (Real.rpow_nonneg hr.le _))
      (exp_neg_mul_le_one hb (Real.rpow_nonneg hr.le _)))).trans
      (mul_le_mul_of_nonneg_right ht.2 (Real.rpow_nonneg hr.le _))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · push Not at hβ1; by_cases hr1 : r < 1
    · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht.1 hT hr hr1]
      exact ((min_le_right _ _).trans
        (mul_le_mul_of_nonneg_right ht.2 (Real.rpow_nonneg hr.le _))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · push Not at hr1; by_cases htop : β ≠ ⊤
      · rw [stableLikeSmallTimeProfile_of_Ioo_one_top hβ1 htop ht.1 hT hr1]
        exact ((mul_le_of_le_one_right ht.1.le (exp_neg_mul_le_one ha.le
          (le_min (mul_nonneg hr.le (Real.rpow_nonneg (truncatedPosLog_nonneg _) _))
            (by positivity)))).trans ht.2).trans ((le_max_left _ _).trans (le_max_right _ _))
      · push Not at htop; subst htop; rw [stableLikeSmallTimeProfile_of_top ht.1 hT hr1]
        exact (Real.rpow_le_one (div_nonneg ht.1.le (by positivity))
          ((div_le_one (mul_pos hT hr)).mpr (ht.2.trans (le_mul_of_one_le_right hT.le hr1)))
          (by positivity)).trans (le_max_left _ _)

/-- Small-time integrability of the boundary-weighted profile
$(1 \wedge A/(1 \wedge t^{1/\alpha}))^{\alpha/2} (1 \wedge B/(1 \wedge t^{1/\alpha}))^{\alpha/2}
\Psi^1_{a, b, T}(t, r)$ on $(0, T]$. -/
theorem integrableOn_smallTime_boundaryWeighted_profile (β : ℝ≥0∞) (d : ℕ) {α a b T r A B : ℝ}
    (hα : 0 ≤ α) (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    IntegrableOn (fun t : ℝ ↦
      (min 1 (A / min 1 (t ^ α⁻¹))) ^ (α / 2) *
      (min 1 (B / min 1 (t ^ α⁻¹))) ^ (α / 2) *
      stableLikeSmallTimeProfile β d α a b T t r) (Ioc 0 T) volume :=
  integrableOn_mono_nonneg measurableSet_Ioc
    (integrableOn_const (C := max 1 (max T (T * r ^ (-(d : ℝ) - α)))) (by simp))
    (((measurable_globalBW α A).mul (measurable_globalBW α B)).mul
      (measurable_stableLikeSmallTimeProfile_left β d α a b T r)).aestronglyMeasurable
    (fun _ ht ↦ mul_nonneg (mul_nonneg (globalBW_nonneg ht.1.le hA) (globalBW_nonneg ht.1.le hB))
      (stableLikeSmallTimeProfile_nonneg ..))
    fun _ ht ↦ (mul_le_of_le_one_left (stableLikeSmallTimeProfile_nonneg ..)
      (globalBW_prod_le_one hα ht.1.le hA hB)).trans
      (smallTimeProfile_le_bound_on_Ioc β d ha hb ht hr)

private lemma smallTimeProfile_le_rpow_mul_rpow_farField (β : ℝ≥0∞) {d : ℕ}
    {α a b T r_min : ℝ} (hα : 0 < α) (hd : 2 < (d : ℝ)) (ha : 0 < a) (hb : 0 ≤ b)
    (hT : 0 < T) (hr_min : 0 < r_min) :
    let ε : ℝ := min 1 (a * r_min)
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 T, ∀ r ≥ r_min,
      stableLikeSmallTimeProfile β d α a b T t r ≤ C * t ^ ε * r ^ (2 - (d : ℝ)) := by
  intro ε; have hε_pos : 0 < ε := lt_min zero_lt_one (mul_pos ha hr_min)
  have hε_le1 : ε ≤ 1 := min_le_left 1 _; have hε_le_ar : ε ≤ a * r_min := min_le_right _ _
  let R₀ : ℝ := max 1 (((d : ℝ) - 2) / a)
  let M : ℝ := max (Real.exp 1 ^ ((d : ℝ) - 2)) ((d.factorial : ℝ) / a ^ d)
  let C₁ : ℝ := T ^ (1 - ε) * r_min ^ (-2 - α); let C₂ : ℝ := T ^ (1 - ε) * M
  let C₃ : ℝ := T ^ (-ε) * R₀ ^ ((d : ℝ) - 2); let C : ℝ := max C₁ (max C₂ C₃)
  refine ⟨C, lt_of_lt_of_le (by dsimp [C₁]; positivity) (le_max_left _ _), fun t ht r hr ↦ ?_⟩
  have ht0 := ht.1; have hr0 := hr_min.trans_le hr
  have ht_rpow : t ≤ T ^ (1 - ε) * t ^ ε :=
    (by rw [← Real.rpow_add ht0, sub_add_cancel, Real.rpow_one] : t = t ^ (1 - ε) * t ^ ε).trans_le
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht0.le ht.2 (by linarith)) (by positivity))
  have hpow_r : r ^ (-(d : ℝ) - α) ≤ r_min ^ (-2 - α) * r ^ (2 - (d : ℝ)) :=
    (show r ^ (-(d : ℝ) - α) = r ^ (-2 - α) * r ^ (2 - (d : ℝ)) by
      rw [← Real.rpow_add hr0]; congr 1; ring).trans_le
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr_min hr (by linarith))
        (by positivity))
  have hC₁_bound : t * r ^ (-(d : ℝ) - α) ≤ C * t ^ ε * r ^ (2 - (d : ℝ)) :=
    ((mul_le_mul ht_rpow hpow_r (by positivity) (by positivity)).trans_eq
      (show _ = C₁ * t ^ ε * r ^ (2 - (d : ℝ)) by dsimp [C₁]; ring)).trans
      (mul_mul_le_mul_mul (le_max_left _ _) (by positivity) (by positivity))
  have h_one_r : (1 : ℝ) = r ^ ((d : ℝ) - 2) * r ^ (2 - (d : ℝ)) := by
    rw [← Real.rpow_add hr0, show (d : ℝ) - 2 + (2 - (d : ℝ)) = 0 by ring, Real.rpow_zero]
  by_cases hβ1 : β ≤ 1
  · rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht0 hT hr0]
    exact ((min_le_right _ _).trans (mul_le_of_le_one_right (by positivity)
      (exp_neg_mul_le_one hb (Real.rpow_nonneg hr0.le _)))).trans hC₁_bound
  · push Not at hβ1; by_cases hr1 : r < 1
    · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht0 hT hr0 hr1]
      exact (min_le_right _ _).trans hC₁_bound
    · push Not at hr1; by_cases htop : β ≠ ⊤
      · rw [stableLikeSmallTimeProfile_of_Ioo_one_top hβ1 htop ht0 hT hr1]
        have hexp_le : Real.exp (-a * min
            (r * (truncatedPosLog (T * r / t)) ^ ((β.toReal - 1) / β.toReal)) (r ^ β.toReal)) ≤
            M * r ^ (2 - (d : ℝ)) := by
          by_cases hre : r < Real.exp 1
          · exact (exp_neg_mul_le_one ha.le (le_min (mul_nonneg hr0.le
              (Real.rpow_nonneg (truncatedPosLog_nonneg _) _)) (by positivity))).trans
              (h_one_r ▸ mul_le_mul_of_nonneg_right
                ((Real.rpow_le_rpow hr0.le hre.le (by linarith)).trans (le_max_left _ _))
                (by positivity))
          · push Not at hre
            have hβr : 1 < β.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono htop hβ1
            have hrt : Real.exp 1 ≤ T * r / t := hre.trans
              ((le_mul_of_one_le_left hr0.le ((one_le_div ht0).mpr ht.2)).trans_eq (by ring))
            have hlog : 1 ≤ truncatedPosLog (T * r / t) := by
              rw [truncatedPosLog_of_one_le ((Real.one_le_exp zero_le_one).trans hrt)]
              exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hrt)
            have h1 := exp_neg_mul_le_rpow_neg_dim (d := d) ha zero_lt_one hr1
            simp only [Real.rpow_one, div_one, Nat.ceil_natCast] at h1
            exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
              (le_min (le_mul_of_one_le_right hr0.le (Real.one_le_rpow hlog (div_nonneg
                (by linarith) (by linarith)))) ((Real.rpow_one r).symm.trans_le
                (Real.rpow_le_rpow_of_exponent_le hr1 hβr.le)))
              (neg_nonpos.mpr ha.le))).trans (h1.trans (mul_le_mul (le_max_right _ _)
                (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) (by positivity)
                (by dsimp [M]; positivity)))
        exact ((mul_le_mul ht_rpow hexp_le (Real.exp_pos _).le (by positivity)).trans_eq
          (show _ = C₂ * t ^ ε * r ^ (2 - (d : ℝ)) by dsimp [C₂]; ring)).trans
          (mul_mul_le_mul_mul ((le_max_left _ _).trans (le_max_right _ _))
            (by positivity) (by positivity))
      · push Not at htop; subst htop; rw [stableLikeSmallTimeProfile_of_top ht0 hT hr1]
        have ht_fac : (t / T) ^ (a * r) ≤ T ^ (-ε) * t ^ ε :=
          (Real.rpow_le_rpow_of_exponent_ge (div_pos ht0 hT) ((div_le_one hT).mpr ht.2)
            (hε_le_ar.trans (mul_le_mul_of_nonneg_left hr ha.le))).trans_eq
            (by rw [Real.div_rpow ht0.le hT.le, div_eq_mul_inv, ← Real.rpow_neg hT.le, mul_comm])
        have hr_fac : r ^ (-(a * r)) ≤ R₀ ^ ((d : ℝ) - 2) * r ^ (2 - (d : ℝ)) := by
          by_cases hR : r < R₀
          · exact (Real.rpow_le_one_of_one_le_of_nonpos hr1
              (neg_nonpos.mpr (mul_nonneg ha.le hr0.le))).trans (h_one_r ▸
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr0.le hR.le (by linarith))
                (by positivity))
          · push Not at hR
            have := (div_le_iff₀ ha).mp ((le_max_right 1 (((d : ℝ) - 2) / a)).trans hR)
            exact (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)).trans
              (le_mul_of_one_le_left (by positivity)
                (Real.one_le_rpow (le_max_left 1 _) (by linarith)))
        rw [show (t / (T * r)) ^ (a * r) = (t / T) ^ (a * r) * r ^ (-(a * r)) by
          rw [show t / (T * r) = (t / T) * r⁻¹ by field_simp,
            Real.mul_rpow (div_nonneg ht0.le hT.le) (inv_nonneg.mpr hr0.le),
            Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le]]
        exact ((mul_le_mul ht_fac hr_fac (by positivity) (by positivity)).trans_eq
          (show _ = C₃ * t ^ ε * r ^ (2 - (d : ℝ)) by dsimp [C₃]; ring)).trans
          (mul_mul_le_mul_mul ((le_max_right _ _).trans (le_max_right _ _))
            (by positivity) (by positivity))

/-- Far-field small-time boundary-weighted integral upper bound for $r \ge r_{\min} > 0$,
$d > 2$, and all $\beta \in [0, \infty]$. -/
theorem exists_smallTime_boundaryWeighted_tail_integral_upper (β : ℝ≥0∞) {d : ℕ}
    {α a b T r_min : ℝ} (hα : 0 < α) (hd : 2 < (d : ℝ)) (ha : 0 < a) (hb : 0 ≤ b)
    (hT : 0 < T) (hr_min : 0 < r_min) :
    ∃ c : ℝ, 0 < c ∧ ∀ r ≥ r_min, ∀ A ≥ 0, ∀ B ≥ 0,
      ∫ t in Ioc 0 T,
        (min 1 (A / min 1 (t ^ α⁻¹))) ^ (α / 2) *
        (min 1 (B / min 1 (t ^ α⁻¹))) ^ (α / 2) *
        stableLikeSmallTimeProfile β d α a b T t r ≤
          c * r ^ (2 - (d : ℝ)) * (min 1 A) ^ (α / 2) * (min 1 B) ^ (α / 2) := by
  let ε : ℝ := min 1 (a * r_min); have hε_pos : 0 < ε := lt_min zero_lt_one (mul_pos ha hr_min)
  obtain ⟨C, hC, hprof⟩ := smallTimeProfile_le_rpow_mul_rpow_farField β hα hd ha hb hT hr_min
  let I : ℝ := T ^ (ε + 1) / (ε + 1) + T ^ ε / ε
  refine ⟨C * I, mul_pos hC (by dsimp [I]; positivity), fun r hr A hA B hB ↦ ?_⟩
  have hr0 := hr_min.trans_le hr; set W := (min 1 A) ^ (α / 2) * (min 1 B) ^ (α / 2)
  have hW : 0 ≤ W := mul_nonneg (rpow_min_one_nonneg hA) (rpow_min_one_nonneg hB)
  have hint_e : IntegrableOn (fun t : ℝ ↦ t ^ ε) (Ioc 0 T) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (by linarith)).1
  have hint_e1 : IntegrableOn (fun t : ℝ ↦ t ^ (ε - 1)) (Ioc 0 T) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (by linarith)).1
  refine (setIntegral_mono_on measurableSet_Ioc
    (integrableOn_smallTime_boundaryWeighted_profile β d (T := T) hα.le ha hb hr0 hA hB)
    ((hint_e.add hint_e1).const_mul (C * r ^ (2 - (d : ℝ)) * W)) fun t ht ↦ ?_).trans_eq ?_
  · have ht0 := ht.1
    have hmax_sq : max 1 (t ^ (-(1 / 2 : ℝ))) * max 1 (t ^ (-(1 / 2 : ℝ))) ≤ 1 + t ^ (-1 : ℝ) := by
      rcases le_total 1 (t ^ (-(1 / 2 : ℝ))) with h | h
      · rw [max_eq_right h, ← Real.rpow_add ht0, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num]
        linarith
      · rw [max_eq_left h, mul_one]; linarith [Real.rpow_nonneg ht0.le (-1 : ℝ)]
    have hw_prod : bw α A t * bw α B t ≤ (1 + t ^ (-1 : ℝ)) * W :=
      ((mul_le_mul (globalBW_le_max_rpow_neg_half_mul hα ht0 hA)
        (globalBW_le_max_rpow_neg_half_mul hα ht0 hB) (globalBW_nonneg ht0.le hB)
        (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (rpow_min_one_nonneg hA))).trans_eq
        (by dsimp [W]; ring)).trans (mul_le_mul_of_nonneg_right hmax_sq hW)
    calc _ ≤ ((1 + t ^ (-1 : ℝ)) * W) * (C * t ^ ε * r ^ (2 - (d : ℝ))) :=
          mul_le_mul hw_prod (hprof t ht r hr) (stableLikeSmallTimeProfile_nonneg ..)
            (mul_nonneg (by positivity) hW)
      _ = (C * r ^ (2 - (d : ℝ)) * W) * ((1 + t ^ (-1 : ℝ)) * t ^ ε) := by ring
      _ = (C * r ^ (2 - (d : ℝ)) * W) * (t ^ ε + t ^ (ε - 1)) := by
          rw [add_mul, one_mul, ← Real.rpow_add ht0, show -1 + ε = ε - 1 by ring]
  · rw [integral_const_mul]; simp only [Pi.add_apply]
    rw [integral_add hint_e hint_e1, ← intervalIntegral.integral_of_le hT.le,
      ← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl (by linarith)),
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith),
      Real.zero_rpow (by linarith), sub_zero, sub_zero, show ε - 1 + 1 = ε by ring]
    dsimp [I, W]; ring

/-- Far-field small-time boundary-weighted integral upper bound (`I_2`) evaluated at spatial scale
$r / 6$ for $r \ge r_{\min} > 0$, $d > 2$, and all $\beta \in [0, \infty]$. -/
theorem exists_smallTime_boundaryWeighted_farField_integral_upper (β : ℝ≥0∞) {d : ℕ}
    {α a b T r_min : ℝ} (hα : 0 < α) (hd : 2 < (d : ℝ)) (ha : 0 < a) (hb : 0 ≤ b)
    (hT : 0 < T) (hr_min : 0 < r_min) :
    ∃ c : ℝ, 0 < c ∧ ∀ r ≥ r_min, ∀ A ≥ 0, ∀ B ≥ 0,
      ∫ t in Ioc 0 T,
        (min 1 (A / min 1 (t ^ α⁻¹))) ^ (α / 2) *
        (min 1 (B / min 1 (t ^ α⁻¹))) ^ (α / 2) *
        stableLikeSmallTimeProfile β d α a b T t (r / 6) ≤
          c * r ^ (2 - (d : ℝ)) * (min 1 A) ^ (α / 2) * (min 1 B) ^ (α / 2) := by
  obtain ⟨c₀, hc₀, hbound⟩ := exists_smallTime_boundaryWeighted_tail_integral_upper β hα hd ha hb hT
    (div_pos hr_min (by norm_num : (0 : ℝ) < 6))
  refine ⟨c₀ * (6 : ℝ) ^ ((d : ℝ) - 2), by positivity, fun r hr A hA B hB ↦ ?_⟩
  refine (hbound (r / 6) (by linarith) A hA B hB).trans_eq ?_
  rw [Real.div_rpow (hr_min.trans_le hr).le (by norm_num : (0 : ℝ) ≤ 6), div_eq_mul_inv,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6), show -(2 - (d : ℝ)) = (d : ℝ) - 2 by ring]
  ring

end FarFieldSmallTime

/-! ### 5. Main Green-Function Integration Theorem from Global Profile Sandwiches -/

section GreenFunctionIntegration

private lemma smallTimeProfile_pureStable_sandwich (β : ℝ≥0∞) (d : ℕ) {α a b T t r : ℝ}
    (hb : 0 ≤ b) (ht : 0 < t) (hT : 0 < T) (hr0 : 0 < r) (hr1 : r < 1) :
    Real.exp (-b) * psk d α r t ≤ stableLikeSmallTimeProfile β d α a b T t r ∧
    stableLikeSmallTimeProfile β d α a b T t r ≤ psk d α r t := by
  have hexp1 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)
  by_cases hβ1 : β ≤ 1
  · rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht hT hr0, psk,
      mul_min_of_nonneg _ _ (Real.exp_pos _).le]
    have hrb : r ^ β.toReal ≤ 1 := Real.rpow_le_one hr0.le hr1.le ENNReal.toReal_nonneg
    refine ⟨min_le_min (mul_le_of_le_one_left (Real.rpow_nonneg ht.le _) hexp1)
      (by rw [mul_comm (Real.exp (-b))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)),
      min_le_min le_rfl (mul_le_of_le_one_right (by positivity)
        (exp_neg_mul_le_one hb (Real.rpow_nonneg hr0.le _)))⟩
  · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one (not_le.mp hβ1) ht hT hr0 hr1]
    exact ⟨mul_le_of_le_one_left (psk_nonneg hr0.le ht.le) hexp1, le_rfl⟩

private lemma pureStable_scale_lower {d : ℕ} {α t r κ : ℝ} (hα : 0 < α) (ht : 0 < t) (hr : 0 < r)
    (hκ : 1 ≤ κ) : κ ^ (-(d : ℝ) - α) * psk d α r t ≤ psk d α (κ * r) t := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  rw [psk, psk, mul_min_of_nonneg _ _ (Real.rpow_nonneg hκ0.le _), Real.mul_rpow hκ0.le hr.le]
  exact min_le_min (mul_le_of_le_one_left (Real.rpow_nonneg ht.le _)
    (Real.rpow_le_one_of_one_le_of_nonpos hκ (by linarith [Nat.cast_nonneg (α := ℝ) d])))
    (by rw [show κ ^ (-(d : ℝ) - α) * (t * r ^ (-(d : ℝ) - α)) =
      t * (κ ^ (-(d : ℝ) - α) * r ^ (-(d : ℝ) - α)) by ring])

private lemma pureStable_scale_upper {d : ℕ} {α t r κ : ℝ} (hα : 0 < α) (ht : 0 < t) (hr : 0 < r)
    (hκ : 1 ≤ κ) : psk d α (r / κ) t ≤ κ ^ ((d : ℝ) + α) * psk d α r t := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hdiv : (r / κ) ^ (-(d : ℝ) - α) = κ ^ ((d : ℝ) + α) * r ^ (-(d : ℝ) - α) := by
    rw [Real.div_rpow hr.le hκ0.le, div_eq_mul_inv, ← Real.rpow_neg hκ0.le,
      show -(-(d : ℝ) - α) = (d : ℝ) + α by ring, mul_comm]
  rw [psk, psk, mul_min_of_nonneg _ _ (Real.rpow_nonneg hκ0.le _), hdiv]
  exact min_le_min (le_mul_of_one_le_left (Real.rpow_nonneg ht.le _)
    (Real.one_le_rpow hκ (by linarith [Nat.cast_nonneg (α := ℝ) d])))
    (by rw [show t * (κ ^ ((d : ℝ) + α) * r ^ (-(d : ℝ) - α)) =
      κ ^ ((d : ℝ) + α) * (t * r ^ (-(d : ℝ) - α)) by ring])

private lemma boundaryFactor_ge_four_fifths {α A r : ℝ} (hα : 0 < α) (hA : 0 ≤ A)
    (hr : (4 / 5 : ℝ) ≤ r) :
    (min 1 A) ^ (α / 2) ≤ (min 1 (A / min 1 r)) ^ (α / 2) ∧
    (min 1 (A / min 1 r)) ^ (α / 2) ≤ (5 / 4 : ℝ) ^ (α / 2) * (min 1 A) ^ (α / 2) := by
  have hm_pos : 0 < min 1 r := lt_min zero_lt_one (by linarith)
  refine ⟨Real.rpow_le_rpow (le_min zero_le_one hA)
    (min_le_min le_rfl (le_div_self hA hm_pos (min_le_left 1 r))) (by positivity), ?_⟩
  have hm_ge : (4 / 5 : ℝ) ≤ min 1 r := le_min (by norm_num) hr
  have hmin : min 1 (A / min 1 r) ≤ (5 / 4 : ℝ) * min 1 A := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5 / 4), mul_one]
    exact min_le_min (by norm_num) ((div_le_iff₀ hm_pos).mpr (by nlinarith))
  exact (Real.rpow_le_rpow (le_min zero_le_one (div_nonneg hA hm_pos.le)) hmin (by positivity)
    ).trans_eq (Real.mul_rpow (by norm_num) (le_min zero_le_one hA))

private lemma inv_max_le {U L : ℝ} (hL : 0 < L) : (max 2 (max U L⁻¹))⁻¹ ≤ L := by
  have hc : (1 : ℝ) < max 2 (max U L⁻¹) := lt_of_lt_of_le one_lt_two (le_max_left 2 _)
  simpa [inv_inv] using (inv_le_inv₀ (zero_lt_one.trans hc) (inv_pos.mpr hL)).mpr
    ((le_max_right U L⁻¹).trans (le_max_right 2 _))

private lemma green_1d_zero {d : ℕ} {α γ T c₁ c₂ k₁ k₂ c r A B : ℝ} {f : ℝ → ℝ}
    (hα₀ : 0 < α) (hd : α < (d : ℝ)) (hT : 0 < T) (hγ : 0 < γ) (hc₁ : 0 < c₁)
    (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc_lo : c⁻¹ ≤ c₁⁻¹ * Real.exp (-γ) * (5 / 4 : ℝ) ^ (-(d : ℝ) - α) * k₁)
    (hc_hi : c₁ * (6 : ℝ) ^ ((d : ℝ) + α) * k₂ ≤ c)
    (hIoi : k₁ * r ^ (α - (d : ℝ)) * (min 1 (A / min 1 r)) ^ (α / 2) *
        (min 1 (B / min 1 r)) ^ (α / 2) ≤ (∫ t in Ioi 0, bw α A t * bw α B t * psk d α r t) ∧
      (∫ t in Ioi 0, bw α A t * bw α B t * psk d α r t) ≤
        k₂ * r ^ (α - (d : ℝ)) * (min 1 (A / min 1 r)) ^ (α / 2) * (min 1 (B / min 1 r)) ^ (α / 2))
    (hmeas : Measurable f) (hnn : ∀ t > 0, 0 ≤ f t)
    (hsm : ∀ t ∈ Ioc 0 T,
      c₁⁻¹ * bw α A t * bw α B t * stableLikeSmallTimeProfile 0 d α c₂ γ T t ((5 / 4 : ℝ) * r) ≤
        f t ∧
      f t ≤ c₁ * bw α A t * bw α B t * stableLikeSmallTimeProfile 0 d α c₂⁻¹ γ⁻¹ T t (r / 6))
    (hlg : ∀ t ≥ T,
      c₁⁻¹ * bw α A t * bw α B t * stableLikeLargeTimeProfile 0 d α c₂ T t r ≤ f t ∧
      f t ≤ c₁ * bw α A t * bw α B t * stableLikeLargeTimeProfile 0 d α c₂⁻¹ T t r) :
    IntegrableOn f (Ioi 0) volume ∧
    c⁻¹ * r ^ (α - (d : ℝ)) * (min 1 (A / min 1 r)) ^ (α / 2) * (min 1 (B / min 1 r)) ^ (α / 2) ≤
      ∫ t in Ioi 0, f t ∧
    (∫ t in Ioi 0, f t) ≤
      c * r ^ (α - (d : ℝ)) * (min 1 (A / min 1 r)) ^ (α / 2) *
        (min 1 (B / min 1 r)) ^ (α / 2) := by
  let K : ℝ → ℝ := fun t ↦ bw α A t * bw α B t * psk d α r t
  have hK_int : IntegrableOn K (Ioi 0) volume :=
    integrableOn_Ioi_boundaryWeighted_pureStable hα₀ hd hr hA hB
  have hpw : ∀ t ∈ Ioi (0 : ℝ),
      (c₁⁻¹ * Real.exp (-γ) * (5 / 4 : ℝ) ^ (-(d : ℝ) - α)) * K t ≤ f t ∧
      f t ≤ (c₁ * (6 : ℝ) ^ ((d : ℝ) + α)) * K t := fun t ht0 ↦ by
    have hw_nn : 0 ≤ bw α A t * bw α B t :=
      mul_nonneg (globalBW_nonneg ht0.le hA) (globalBW_nonneg ht0.le hB)
    have hexp1 : Real.exp (-γ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hγ.le)
    have h54 : (5 / 4 : ℝ) ^ (-(d : ℝ) - α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have h6 : 1 ≤ (6 : ℝ) ^ ((d : ℝ) + α) :=
      Real.one_le_rpow (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
    by_cases htT : t ≤ T
    · obtain ⟨hlo, hhi⟩ := hsm t ⟨ht0, htT⟩
      rw [stableLikeSmallTimeProfile_of_le_one zero_le_one ht0 hT (by positivity),
        ENNReal.toReal_zero, Real.rpow_zero, mul_one] at hlo
      rw [stableLikeSmallTimeProfile_of_le_one zero_le_one ht0 hT (by positivity),
        ENNReal.toReal_zero, Real.rpow_zero, mul_one] at hhi
      refine ⟨?_, ?_⟩
      · have hk_lo : Real.exp (-γ) * (5 / 4 : ℝ) ^ (-(d : ℝ) - α) * psk d α r t ≤
            min (t ^ (-(d : ℝ) / α)) (t * ((5 / 4 : ℝ) * r) ^ (-(d : ℝ) - α) * Real.exp (-γ)) := by
          rw [mul_assoc]
          refine (mul_le_mul_of_nonneg_left (pureStable_scale_lower (d := d) (κ := 5 / 4) hα₀ ht0 hr
            (by norm_num)) (Real.exp_pos _).le).trans ?_
          rw [psk, mul_min_of_nonneg _ _ (Real.exp_pos _).le]
          exact min_le_min (mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) hexp1)
            (by rw [mul_comm])
        exact ((by dsimp [K]; ring : _ = c₁⁻¹ * (bw α A t * bw α B t) * _).trans_le
          (mul_le_mul_of_nonneg_left hk_lo (mul_nonneg (inv_nonneg.mpr hc₁.le) hw_nn))).trans
            (by simpa only [mul_assoc] using hlo)
      · have hk_hi : min (t ^ (-(d : ℝ) / α)) (t * (r / 6) ^ (-(d : ℝ) - α) * Real.exp (-γ⁻¹)) ≤
            (6 : ℝ) ^ ((d : ℝ) + α) * psk d α r t :=
          (min_le_min le_rfl (mul_le_of_le_one_right (mul_nonneg ht0.le
            (Real.rpow_nonneg (div_nonneg hr.le (by norm_num)) _))
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hγ.le))))).trans
            (pureStable_scale_upper (d := d) (κ := 6) hα₀ ht0 hr (by norm_num))
        exact hhi.trans (((by ring : _ = c₁ * (bw α A t * bw α B t) * _).trans_le
          (mul_le_mul_of_nonneg_left hk_hi (mul_nonneg hc₁.le hw_nn))).trans_eq
            (by dsimp [K]; ring))
    · obtain ⟨hlo, hhi⟩ := hlg t (le_of_not_ge htT)
      rw [stableLikeLargeTimeProfile_zero_of_pos ht0 hT hr] at hlo hhi
      have hk_nn : 0 ≤ K t := mul_nonneg hw_nn (psk_nonneg hr.le ht0.le)
      have hfac : c₁⁻¹ * Real.exp (-γ) * (5 / 4 : ℝ) ^ (-(d : ℝ) - α) ≤ c₁⁻¹ := by
        rw [mul_assoc]; exact mul_le_of_le_one_right (inv_nonneg.mpr hc₁.le)
          ((mul_le_of_le_one_right (Real.exp_pos _).le h54).trans hexp1)
      exact ⟨(mul_le_mul_of_nonneg_right hfac hk_nn).trans (by dsimp only [K, psk]; linarith),
        hhi.trans ((by dsimp only [K, psk]; linarith : _ ≤ c₁ * K t).trans
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc₁.le h6) hk_nn))⟩
  have hf_int : IntegrableOn f (Ioi 0) volume :=
    integrableOn_mono_nonneg measurableSet_Ioi (hK_int.const_mul _) hmeas.aestronglyMeasurable
      hnn fun t ht ↦ (hpw t ht).2
  set S : ℝ := r ^ (α - (d : ℝ)) *
    (min 1 (A / min 1 r)) ^ (α / 2) * (min 1 (B / min 1 r)) ^ (α / 2)
  have hS_nn : 0 ≤ S := mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _)
    (rpow_min_one_nonneg (div_nonneg hA (lt_min zero_lt_one hr).le)))
    (rpow_min_one_nonneg (div_nonneg hB (lt_min zero_lt_one hr).le))
  refine ⟨hf_int, ?_, ?_⟩
  · have h1 := (integral_const_mul _ K).symm.trans_le
      (setIntegral_mono_on measurableSet_Ioi (hK_int.const_mul _) hf_int fun t ht ↦ (hpw t ht).1)
    exact ((by dsimp [S]; ring : _ = c⁻¹ * S).trans_le
      ((mul_le_mul_of_nonneg_right hc_lo hS_nn).trans_eq (by ring))).trans
      ((mul_le_mul_of_nonneg_left ((by dsimp [S]; ring : k₁ * S = _).trans_le hIoi.1)
        (by positivity)).trans h1)
  · have h2 := (setIntegral_mono_on measurableSet_Ioi hf_int (hK_int.const_mul _)
      fun t ht ↦ (hpw t ht).2).trans_eq (integral_const_mul _ K)
    have hK_hi : ∫ t in Ioi 0, K t ≤ k₂ * S := hIoi.2.trans_eq (by dsimp [S]; ring)
    exact (h2.trans (mul_le_mul_of_nonneg_left hK_hi (by positivity))).trans
      (((by ring : _ = _ * S).trans_le (mul_le_mul_of_nonneg_right hc_hi hS_nn)).trans_eq
        (by dsimp [S]; ring))

/-- Unified Green-function integration theorem for all tempering exponents $\beta \in [0, \infty]$
in the transient regime $d > \alpha\,\mathbf{1}_{\beta = 0} + 2\,\mathbf{1}_{\beta \ne 0}$:
any measurable nonnegative kernel sandwiched by boundary-weighted small-time and large-time
Aronson profiles is off-diagonally time-integrable on $(0, \infty)$ and satisfies two-sided
Dirichlet Green-function comparability with a constant depending only on
$(d, \beta, \alpha, \gamma, T, c_1, c_2)$. -/
theorem exists_greenFunction_bounds_of_globalProfile_sandwich (d : ℕ) (β : ℝ≥0∞)
    {α γ T c₁ c₂ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hd : (if β = 0 then α else 2) < (d : ℝ)) (hT : 0 < T)
    (hγ : 1 ≤ γ) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) :
    ∃ c : ℝ, 1 < c ∧
      ∀ (D : Set (EuclideanSpace ℝ (Fin d)))
        (pD : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ x y, Measurable fun t ↦ pD t x y) →
        (∀ t > 0, ∀ x ∈ D, ∀ y ∈ D, 0 ≤ pD t x y) →
        (∀ t ∈ Ioc 0 T, ∀ x ∈ D, ∀ y ∈ D,
          c₁⁻¹ * globalDirichletBoundaryFactor α D t x *
            globalDirichletBoundaryFactor α D t y *
            stableLikeSmallTimeProfile β d α c₂ γ T t ((5 / 4 : ℝ) * ‖x - y‖) ≤ pD t x y ∧
          pD t x y ≤ c₁ * globalDirichletBoundaryFactor α D t x *
            globalDirichletBoundaryFactor α D t y *
            stableLikeSmallTimeProfile β d α c₂⁻¹ γ⁻¹ T t (‖x - y‖ / 6)) →
        (∀ t ≥ T, ∀ x ∈ D, ∀ y ∈ D,
          c₁⁻¹ * globalDirichletBoundaryFactor α D t x *
            globalDirichletBoundaryFactor α D t y *
            stableLikeLargeTimeProfile β d α c₂ T t ‖x - y‖ ≤ pD t x y ∧
          pD t x y ≤ c₁ * globalDirichletBoundaryFactor α D t x *
            globalDirichletBoundaryFactor α D t y *
            stableLikeLargeTimeProfile β d α c₂⁻¹ T t ‖x - y‖) →
        ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
          IntegrableOn (fun t ↦ pD t x y) (Ioi 0) volume ∧
          c⁻¹ * (‖x - y‖ ^ (α - (d : ℝ)) + if β = 0 then 0 else ‖x - y‖ ^ (2 - (d : ℝ))) *
            (min 1 (boundaryDist D x / min 1 ‖x - y‖)) ^ (α / 2) *
            (min 1 (boundaryDist D y / min 1 ‖x - y‖)) ^ (α / 2) ≤
            greenFunction pD x y ∧
          greenFunction pD x y ≤
            c * (‖x - y‖ ^ (α - (d : ℝ)) + if β = 0 then 0 else ‖x - y‖ ^ (2 - (d : ℝ))) *
            (min 1 (boundaryDist D x / min 1 ‖x - y‖)) ^ (α / 2) *
            (min 1 (boundaryDist D y / min 1 ‖x - y‖)) ^ (α / 2) := by
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans_le hc₁
  have hc₂_pos : 0 < c₂ := zero_lt_one.trans_le hc₂
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  by_cases hβ0 : β = 0
  · subst hβ0; simp only [↓reduceIte, add_zero] at hd ⊢
    obtain ⟨k₁, k₂, hk₁, _, hIoi⟩ :=
      exists_Ioi_boundaryWeighted_pureStable_integral_bounds (d := d) hα₀ hd
    let L : ℝ := c₁⁻¹ * Real.exp (-γ) * (5 / 4 : ℝ) ^ (-(d : ℝ) - α) * k₁
    let U : ℝ := c₁ * (6 : ℝ) ^ ((d : ℝ) + α) * k₂
    have hL : 0 < L := by dsimp [L]; positivity
    refine ⟨max 2 (max U L⁻¹), lt_of_lt_of_le one_lt_two (le_max_left 2 _),
      fun D pD hmeas hnn hsm hlg x hx y hy hxy ↦
        green_1d_zero hα₀ hd hT hγ_pos hc₁_pos (norm_sub_pos_iff.mpr hxy)
          (boundaryDist_nonneg D x) (boundaryDist_nonneg D y) (inv_max_le hL)
          ((le_max_left U L⁻¹).trans (le_max_right 2 _))
          (hIoi ‖x - y‖ (norm_sub_pos_iff.mpr hxy) _ (boundaryDist_nonneg D x) _
            (boundaryDist_nonneg D y)) (hmeas x y) (fun t ht ↦ hnn t ht x hx y hy)
          (fun t ht ↦ by
            simpa [bw, globalDirichletBoundaryFactor_of_pos α D ht.1] using hsm t ht x hx y hy)
          (fun t ht ↦ by
            simpa [bw, globalDirichletBoundaryFactor_of_pos α D (hT.trans_le ht)] using
              hlg t ht x hx y hy)⟩
  simp only [hβ0, ↓reduceIte] at hd ⊢
  obtain ⟨k_sm1, k_sm2, hk_sm1, _, hI1⟩ :=
    exists_smallTime_boundaryWeighted_pureStable_integral_bounds (d := d) (T := T) hα₀
      (hα₂.trans hd) hT
  obtain ⟨k_lg1, _, hk_lg1, _, hII_lo_s, hII_lo_l⟩ :=
    exists_largeTime_profile_integral_bounds hβ0 (d := d) α hd hc₂_pos hT
  obtain ⟨_, k_lg2, _, hk_lg2, hII_hi_s, hII_hi_l⟩ :=
    exists_largeTime_profile_integral_bounds hβ0 (d := d) α hd (inv_pos.mpr hc₂_pos) hT
  obtain ⟨k_far, _, hI2⟩ :=
    exists_smallTime_boundaryWeighted_farField_integral_upper β hα₀ hd (inv_pos.mpr hc₂_pos)
      (inv_nonneg.mpr hγ_pos.le) hT (by norm_num : (0 : ℝ) < 4 / 5)
  let M_T : ℝ := max 1 (T ^ (-(1 / 2 : ℝ)))
  have h45_pos : (0 : ℝ) < 1 + (4 / 5 : ℝ) ^ (α - 2) := by positivity
  let L_near : ℝ := (1 / 2) * c₁⁻¹ * Real.exp (-γ) * (5 / 4 : ℝ) ^ (-(d : ℝ) - α) * k_sm1
  let L_far : ℝ := c₁⁻¹ * k_lg1 * (4 / 5 : ℝ) ^ ((d : ℝ) - 2) *
    (1 + (4 / 5 : ℝ) ^ (α - 2))⁻¹ * ((5 / 4 : ℝ) ^ α)⁻¹
  let U_near : ℝ := c₁ * (6 : ℝ) ^ ((d : ℝ) + α) * k_sm2 + c₁ * M_T ^ (2 : ℕ) * k_lg2
  let U_far : ℝ := c₁ * k_far + c₁ * M_T ^ (2 : ℕ) * k_lg2
  let L : ℝ := min L_near L_far; let U : ℝ := max U_near U_far; let c : ℝ := max 2 (max U L⁻¹)
  have hL_near_pos : 0 < L_near := by dsimp [L_near]; positivity
  have hL_far_pos : 0 < L_far := by dsimp [L_far]; positivity
  have hc_lo : c⁻¹ ≤ L := inv_max_le (lt_min hL_near_pos hL_far_pos)
  have hc_hi : U ≤ c := (le_max_left U L⁻¹).trans (le_max_right 2 _)
  refine ⟨c, lt_of_lt_of_le one_lt_two (le_max_left 2 _),
    fun D pD hmeas hnn hsm hlg x hx y hy hxy ↦ ?_⟩
  set r : ℝ := ‖x - y‖; have hr : 0 < r := norm_sub_pos_iff.mpr hxy
  set A : ℝ := boundaryDist D x; set B : ℝ := boundaryDist D y
  have hA : 0 ≤ A := boundaryDist_nonneg D x; have hB : 0 ≤ B := boundaryDist_nonneg D y
  have hsm_pw : ∀ t ∈ Ioc 0 T,
      c₁⁻¹ * (bw α A t * bw α B t) *
        stableLikeSmallTimeProfile β d α c₂ γ T t ((5 / 4 : ℝ) * r) ≤ pD t x y ∧
      pD t x y ≤ c₁ * (bw α A t * bw α B t) *
        stableLikeSmallTimeProfile β d α c₂⁻¹ γ⁻¹ T t (r / 6) := fun t ht ↦ by
    simpa only [bw, globalDirichletBoundaryFactor_of_pos α D ht.1, mul_assoc] using
      hsm t ht x hx y hy
  have hint_sm : IntegrableOn (fun t ↦ pD t x y) (Ioc 0 T) volume :=
    integrableOn_mono_nonneg measurableSet_Ioc
      ((integrableOn_smallTime_boundaryWeighted_profile β d (T := T) hα₀.le (inv_pos.mpr hc₂_pos)
        (inv_nonneg.mpr hγ_pos.le) (div_pos hr (by norm_num : (0 : ℝ) < 6)) hA hB).const_mul c₁)
      (hmeas x y).aestronglyMeasurable (fun t ht ↦ hnn t ht.1 x hx y hy) fun t ht ↦
        (hsm_pw t ht).2.trans_eq (by ring)
  have hint_lg : IntegrableOn (fun t ↦ pD t x y) (Ioi T) volume :=
    integrableOn_mono_nonneg measurableSet_Ioi
      ((integrableOn_Ioi_stableLikeLargeTimeProfile hβ0 α hd (inv_pos.mpr hc₂_pos) hT hr
        ).const_mul c₁) (hmeas x y).aestronglyMeasurable
      (fun t ht ↦ hnn t (hT.trans ht) x hx y hy) fun t ht ↦
        (hlg t ht.le x hx y hy).2.trans (mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right (mul_nonneg hc₁_pos.le
            (globalDirichletBoundaryFactor_nonneg α D t x))
            (globalDirichletBoundaryFactor_le_one hα₀.le D t y)).trans
            (mul_le_of_le_one_right hc₁_pos.le (globalDirichletBoundaryFactor_le_one hα₀.le D t x)))
          (stableLikeLargeTimeProfile_nonneg ..))
  have hpD_int : IntegrableOn (fun t ↦ pD t x y) (Ioi 0) volume := by
    rw [(Ioc_union_Ioi_eq_Ioi hT.le).symm]; exact hint_sm.union hint_lg
  have hsm_nn : 0 ≤ ∫ t in Ioc 0 T, pD t x y :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hnn t ht.1 x hx y hy
  have hlg_nn : 0 ≤ ∫ t in Ioi T, pD t x y :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hnn t (hT.trans ht) x hx y hy
  set W_stat : ℝ := (min 1 A) ^ (α / 2) * (min 1 B) ^ (α / 2)
  have hW_stat : 0 ≤ W_stat := mul_nonneg (rpow_min_one_nonneg hA) (rpow_min_one_nonneg hB)
  have hlg_upper_gen : ∫ t in Ioi T, pD t x y ≤
      c₁ * M_T ^ (2 : ℕ) * W_stat *
        ∫ t in Ioi T, stableLikeLargeTimeProfile β d α c₂⁻¹ T t r := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on measurableSet_Ioi hint_lg
      ((integrableOn_Ioi_stableLikeLargeTimeProfile hβ0 α hd (inv_pos.mpr hc₂_pos) hT hr
        ).const_mul _) fun t ht ↦ (hlg t ht.le x hx y hy).2.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul (mul_le_mul_of_nonneg_left
        (globalDirichletBoundaryFactor_le_mul_of_ge hα₀ hT D ht.le x) hc₁_pos.le)
        (globalDirichletBoundaryFactor_le_mul_of_ge hα₀ hT D ht.le y)
        (globalDirichletBoundaryFactor_nonneg α D t y)
        (mul_nonneg hc₁_pos.le (mul_nonneg (zero_le_one.trans (le_max_left _ _))
          (rpow_min_one_nonneg hA)))).trans_eq (by dsimp [W_stat]; ring))
      (stableLikeLargeTimeProfile_nonneg ..))
  set G₀ : ℝ := (r ^ (α - (d : ℝ)) + r ^ (2 - (d : ℝ))) *
    (min 1 (A / min 1 r)) ^ (α / 2) * (min 1 (B / min 1 r)) ^ (α / 2)
  have hG₀_nn : 0 ≤ G₀ := mul_nonneg (mul_nonneg (by positivity)
    (rpow_min_one_nonneg (div_nonneg hA (lt_min zero_lt_one hr).le)))
    (rpow_min_one_nonneg (div_nonneg hB (lt_min zero_lt_one hr).le))
  refine ⟨hpD_int, ?_⟩
  rw [greenFunction_apply, setIntegral_Ioi_split hT.le hpD_int]
  by_cases hr45 : r < 4 / 5
  · have hr1 : r < 1 := by linarith
    set W_r : ℝ := (min 1 (A / r)) ^ (α / 2) * (min 1 (B / r)) ^ (α / 2)
    have hW_r : 0 ≤ W_r := mul_nonneg (rpow_min_one_nonneg (div_nonneg hA hr.le))
      (rpow_min_one_nonneg (div_nonneg hB hr.le))
    let K : ℝ → ℝ := fun t ↦ bw α A t * bw α B t * psk d α r t
    have hK_int := integrableOn_smallTime_boundaryWeighted_pureStable d (T := T) hα₀.le hr.le hA hB
    obtain ⟨hI1_lo, hI1_hi⟩ := hI1 r ⟨hr, hr1⟩ A hA B hB
    constructor
    · have hsm_lo : c₁⁻¹ * Real.exp (-γ) * (5 / 4 : ℝ) ^ (-(d : ℝ) - α) *
          (k_sm1 * r ^ (α - (d : ℝ)) * W_r) ≤ ∫ t in Ioc 0 T, pD t x y := by
        refine (mul_le_mul_of_nonneg_left
          ((by dsimp [W_r]; ring : k_sm1 * r ^ (α - (d : ℝ)) * W_r = _).trans_le hI1_lo)
          (by positivity)).trans ?_
        rw [← integral_const_mul]
        refine setIntegral_mono_on measurableSet_Ioc (hK_int.const_mul _) hint_sm fun t ht ↦ ?_
        have h3 : Real.exp (-γ) * (5 / 4 : ℝ) ^ (-(d : ℝ) - α) * psk d α r t ≤
            stableLikeSmallTimeProfile β d α c₂ γ T t ((5 / 4 : ℝ) * r) := by
          rw [mul_assoc]
          exact (mul_le_mul_of_nonneg_left
            (pureStable_scale_lower (d := d) (κ := 5 / 4) hα₀ ht.1 hr (by norm_num))
            (Real.exp_pos _).le).trans (smallTimeProfile_pureStable_sandwich β d (a := c₂)
              hγ_pos.le ht.1 hT (by positivity) (by linarith)).1
        exact ((by ring : _ = c₁⁻¹ * (bw α A t * bw α B t) * _).trans_le
          (mul_le_mul_of_nonneg_left h3 (mul_nonneg (inv_nonneg.mpr hc₁_pos.le)
            (mul_nonneg (globalBW_nonneg ht.1.le hA) (globalBW_nonneg ht.1.le hB))))).trans
            (hsm_pw t ht).1
      have hsum_le : r ^ (α - (d : ℝ)) + r ^ (2 - (d : ℝ)) ≤ 2 * r ^ (α - (d : ℝ)) := by
        linarith [Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith : α - (d : ℝ) ≤ 2 - d)]
      calc _ = c⁻¹ * G₀ := by dsimp [G₀]; ring
        _ ≤ L_near * G₀ := mul_le_mul_of_nonneg_right (hc_lo.trans (min_le_left _ _)) hG₀_nn
        _ ≤ L_near * (2 * r ^ (α - (d : ℝ)) * W_r) := by
            rw [show G₀ = (r ^ (α - (d : ℝ)) + r ^ (2 - (d : ℝ))) * W_r by
              dsimp [G₀, W_r]; rw [min_eq_right hr1.le]; ring]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_le hW_r) hL_near_pos.le
        _ ≤ _ := ((by dsimp [L_near]; ring : _ = _).trans_le hsm_lo).trans
            (le_add_of_nonneg_right hlg_nn)
    · have hsm_hi : ∫ t in Ioc 0 T, pD t x y ≤
          c₁ * (6 : ℝ) ^ ((d : ℝ) + α) * k_sm2 * r ^ (α - (d : ℝ)) * W_r := by
        have hK_hi : ∫ t in Ioc 0 T, K t ≤ k_sm2 * r ^ (α - (d : ℝ)) * W_r :=
          hI1_hi.trans_eq (by dsimp [W_r]; ring)
        refine (((setIntegral_mono_on measurableSet_Ioc hint_sm (hK_int.const_mul
          (c₁ * (6 : ℝ) ^ ((d : ℝ) + α))) fun t ht ↦ ?_).trans_eq
          (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hK_hi (by positivity))
          ).trans_eq (by ring)
        have hprof_hi := (smallTimeProfile_pureStable_sandwich β d (a := c₂⁻¹)
          (inv_nonneg.mpr hγ_pos.le) ht.1 hT (by positivity) (by linarith)).2.trans
          (pureStable_scale_upper (d := d) (κ := 6) hα₀ ht.1 hr (by norm_num))
        exact (hsm_pw t ht).2.trans ((mul_le_mul_of_nonneg_left hprof_hi (mul_nonneg hc₁_pos.le
          (mul_nonneg (globalBW_nonneg ht.1.le hA) (globalBW_nonneg ht.1.le hB)))).trans_eq
          (by ring))
      have hlg_hi : ∫ t in Ioi T, pD t x y ≤
          c₁ * M_T ^ (2 : ℕ) * k_lg2 * r ^ (α - (d : ℝ)) * W_r := by
        have hW : W_stat ≤ W_r := mul_le_mul (rpow_min_le_div hα₀ hA hr hr1.le)
          (rpow_min_le_div hα₀ hB hr hr1.le) (rpow_min_one_nonneg hB)
          (rpow_min_one_nonneg (div_nonneg hA hr.le))
        have hI := (hII_hi_s r ⟨hr, hr1⟩).2.trans (le_mul_of_one_le_right hk_lg2.le
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1.le (by linarith : α - (d : ℝ) ≤ 0)))
        exact (hlg_upper_gen.trans (mul_le_mul (mul_le_mul_of_nonneg_left hW (by positivity)) hI
          (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ stableLikeLargeTimeProfile_nonneg ..)
          (by positivity))).trans_eq (by ring)
      have hG₀_ge : r ^ (α - (d : ℝ)) * W_r ≤ G₀ := by
        dsimp [G₀, W_r]; rw [min_eq_right hr1.le]
        exact (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (Real.rpow_nonneg hr.le (2 - (d : ℝ)))) hW_r).trans_eq (by ring)
      calc _ ≤ U_near * (r ^ (α - (d : ℝ)) * W_r) := by dsimp [U_near]; linarith
        _ ≤ U_near * G₀ := mul_le_mul_of_nonneg_left hG₀_ge (by dsimp [U_near]; positivity)
        _ ≤ c * G₀ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hc_hi) hG₀_nn
        _ = _ := by dsimp [G₀]; ring
  · push Not at hr45; constructor
    · have hII_r : k_lg1 * (4 / 5 : ℝ) ^ ((d : ℝ) - 2) * r ^ (2 - (d : ℝ)) ≤
          ∫ t in Ioi T, stableLikeLargeTimeProfile β d α c₂ T t r := by
        by_cases hr1 : r < 1
        · have hle : (4 / 5 : ℝ) ^ ((d : ℝ) - 2) * r ^ (2 - (d : ℝ)) ≤ 1 :=
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 4 / 5)
              hr45 (by linarith)) (by positivity)).trans_eq (by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4 / 5),
                  show (d : ℝ) - 2 + (2 - (d : ℝ)) = 0 by ring, Real.rpow_zero])
          exact ((mul_assoc ..).trans_le ((mul_le_mul_of_nonneg_left hle hk_lg1.le).trans_eq
            (mul_one _))).trans (hII_lo_s r ⟨hr, hr1⟩).1
        · exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)) hk_lg1.le)
            (by positivity)).trans_eq (by rw [mul_one])).trans (hII_lo_l r (not_lt.mp hr1)).1
      have hlg_lo : c₁⁻¹ * W_stat * (k_lg1 * (4 / 5 : ℝ) ^ ((d : ℝ) - 2) * r ^ (2 - (d : ℝ))) ≤
          ∫ t in Ioi T, pD t x y := by
        refine (mul_le_mul_of_nonneg_left hII_r (by positivity)).trans ?_
        rw [← integral_const_mul]
        refine setIntegral_mono_on measurableSet_Ioi
          ((integrableOn_Ioi_stableLikeLargeTimeProfile hβ0 α hd hc₂_pos hT hr).const_mul _)
          hint_lg fun t ht ↦ (mul_le_mul_of_nonneg_right ?_
          (stableLikeLargeTimeProfile_nonneg ..)).trans (hlg t ht.le x hx y hy).1
        exact (by dsimp [W_stat]; ring :
          c₁⁻¹ * W_stat = c₁⁻¹ * (min 1 A) ^ (α / 2) * (min 1 B) ^ (α / 2)).trans_le
          (mul_le_mul (mul_le_mul_of_nonneg_left
            (rpow_min_one_boundaryDist_le_globalDirichletBoundaryFactor hα₀.le D (hT.trans ht) x)
            (inv_nonneg.mpr hc₁_pos.le))
            (rpow_min_one_boundaryDist_le_globalDirichletBoundaryFactor hα₀.le D (hT.trans ht) y)
            (rpow_min_one_nonneg hB)
            (mul_nonneg (inv_nonneg.mpr hc₁_pos.le) (globalDirichletBoundaryFactor_nonneg α D t x)))
      have hsum_le : r ^ (α - (d : ℝ)) + r ^ (2 - (d : ℝ)) ≤
          (1 + (4 / 5 : ℝ) ^ (α - 2)) * r ^ (2 - (d : ℝ)) := by
        linarith [(show r ^ (α - (d : ℝ)) = r ^ (α - 2) * r ^ (2 - (d : ℝ)) by
          rw [← Real.rpow_add hr]; congr 1; ring).trans_le (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 4 / 5) hr45 (by linarith))
          (by positivity))]
      have hW_le : (min 1 (A / min 1 r)) ^ (α / 2) * (min 1 (B / min 1 r)) ^ (α / 2) ≤
          (5 / 4 : ℝ) ^ α * W_stat := by
        have h54_sq : (5 / 4 : ℝ) ^ (α / 2) * (5 / 4 : ℝ) ^ (α / 2) = (5 / 4 : ℝ) ^ α := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5 / 4)]; congr 1; ring
        exact (mul_le_mul (boundaryFactor_ge_four_fifths hα₀ hA hr45).2
          (boundaryFactor_ge_four_fifths hα₀ hB hr45).2
          (rpow_min_one_nonneg (div_nonneg hB (lt_min zero_lt_one hr).le))
          (by positivity)).trans_eq (by
            dsimp [W_stat]; linear_combination h54_sq * ((min 1 A) ^ (α / 2) * (min 1 B) ^ (α / 2)))
      have hG₀_le : G₀ ≤ (1 + (4 / 5 : ℝ) ^ (α - 2)) * (5 / 4 : ℝ) ^ α *
          (r ^ (2 - (d : ℝ)) * W_stat) :=
        (by dsimp [G₀]; ring : G₀ = _).trans_le ((mul_le_mul hsum_le hW_le
          (mul_nonneg (rpow_min_one_nonneg (div_nonneg hA (lt_min zero_lt_one hr).le))
            (rpow_min_one_nonneg (div_nonneg hB (lt_min zero_lt_one hr).le)))
          (by positivity)).trans_eq (by ring))
      calc _ = c⁻¹ * G₀ := by dsimp [G₀]; ring
        _ ≤ L_far * G₀ := mul_le_mul_of_nonneg_right (hc_lo.trans (min_le_right _ _)) hG₀_nn
        _ ≤ c₁⁻¹ * W_stat * (k_lg1 * (4 / 5 : ℝ) ^ ((d : ℝ) - 2) * r ^ (2 - (d : ℝ))) :=
            (mul_le_mul_of_nonneg_left hG₀_le hL_far_pos.le).trans_eq (by
              dsimp [L_far]; have := h45_pos.ne'
              have : (5 / 4 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'; field_simp)
        _ ≤ _ := hlg_lo.trans (le_add_of_nonneg_left hsm_nn)
    · have hsm_hi : ∫ t in Ioc 0 T, pD t x y ≤ c₁ * k_far * r ^ (2 - (d : ℝ)) * W_stat :=
        ((setIntegral_mono_on measurableSet_Ioc hint_sm
          ((integrableOn_smallTime_boundaryWeighted_profile β d (T := T) hα₀.le
            (inv_pos.mpr hc₂_pos) (inv_nonneg.mpr hγ_pos.le)
            (div_pos hr (by norm_num : (0 : ℝ) < 6)) hA hB).const_mul c₁) fun t ht ↦
          (hsm_pw t ht).2.trans_eq (by ring)).trans_eq (integral_const_mul _ _)).trans
          ((mul_le_mul_of_nonneg_left (hI2 r hr45 A hA B hB) hc₁_pos.le).trans_eq
            (by dsimp [W_stat]; ring))
      have hlg_hi : ∫ t in Ioi T, pD t x y ≤
          c₁ * M_T ^ (2 : ℕ) * k_lg2 * r ^ (2 - (d : ℝ)) * W_stat := by
        have hII_le : ∫ t in Ioi T, stableLikeLargeTimeProfile β d α c₂⁻¹ T t r ≤
            k_lg2 * r ^ (2 - (d : ℝ)) := by
          by_cases hr1 : r < 1
          · exact (hII_hi_s r ⟨hr, hr1⟩).2.trans (le_mul_of_one_le_right hk_lg2.le
              (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1.le (by linarith)))
          · exact (hII_hi_l r (not_lt.mp hr1)).2
        exact hlg_upper_gen.trans ((mul_le_mul_of_nonneg_left hII_le (by positivity)).trans_eq
          (by ring))
      have hG₀_ge : r ^ (2 - (d : ℝ)) * W_stat ≤ G₀ :=
        (mul_le_mul (le_add_of_nonneg_left (Real.rpow_nonneg hr.le (α - (d : ℝ))))
          (mul_le_mul (boundaryFactor_ge_four_fifths hα₀ hA hr45).1
            (boundaryFactor_ge_four_fifths hα₀ hB hr45).1 (rpow_min_one_nonneg hB)
            (rpow_min_one_nonneg (div_nonneg hA (lt_min zero_lt_one hr).le)))
          hW_stat (by positivity)).trans_eq (by dsimp [G₀]; ring)
      calc _ ≤ U_far * (r ^ (2 - (d : ℝ)) * W_stat) := by dsimp [U_far]; linarith
        _ ≤ U_far * G₀ := mul_le_mul_of_nonneg_left hG₀_ge (by dsimp [U_far]; positivity)
        _ ≤ c * G₀ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hc_hi) hG₀_nn
        _ = _ := by dsimp [G₀]; ring

end GreenFunctionIntegration

/-! ### 6. Sharpness and Non-Integrability Witnesses -/

/-- Sharpness witness for $x \ne y$: $t \mapsto t^{-d/\alpha}$ is not integrable on $(0, T]$
whenever $0 < \alpha \le d$ and $T > 0$. -/
theorem not_integrableOn_Ioc_diag_rpow {d : ℕ} {α T : ℝ} (hα : 0 < α) (hd : α ≤ (d : ℝ))
    (hT : 0 < T) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-(d : ℝ) / α)) (Ioc 0 T) volume := fun h ↦ by
  have hIoo := h.mono_set Ioo_subset_Ioc_self
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hT] at hIoo
  linarith [(div_le_iff₀ hα).mpr (by linarith : -(d : ℝ) ≤ -1 * α)]

/-- $t \mapsto t^{-d/\alpha}$ is never integrable on $(0, \infty)$. -/
theorem not_integrableOn_Ioi_diag_rpow (d : ℕ) (α : ℝ) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-(d : ℝ) / α)) (Ioi 0) volume :=
  not_integrableOn_Ioi_rpow (-(d : ℝ) / α)

/-- Sharpness witness for $d > 2$ ($\beta \ne 0$): for $d \le 2$, $t \mapsto t^{-d/2}$ is not
integrable on $(T, \infty)$. -/
theorem not_integrableOn_Ioi_largeTime_recurrent {d : ℕ} (hd : (d : ℝ) ≤ 2) (T : ℝ) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-(d : ℝ) / 2)) (Ioi T) volume :=
  not_integrableOn_Ioi_rpow_of_neg_one_le (by linarith)

end ProbabilityTheory

end
