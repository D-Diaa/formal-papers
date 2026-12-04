module

public import PaperLib.MeasureTheory.Integral.HolderEquality
public import PaperLib.NumericalAnalysis.Quadrature.Simpson

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Chord-Dominated Simpson Quadrature Error Bounds

Reusable Layer 3 error bounds for Simpson's rule under linear chord domination of $|f'|$ or
$|f'|^q$ on $[a, a + h]$ ($h > 0$) and $[a, b]$ ($a < b$):

- Automatic a.e. strong measurability and interval integrability of $f'$ on $[a, a + h]$ and of
  $t \mapsto |f'(a + t h)|^q$ on $[0, 1]$ derived directly from interior differentiability and
  chord domination, eliminating redundant `IntervalIntegrable f'` hypotheses.
- Four families of Simpson error bounds for both directed steps $[a, a + h]$ ($h > 0$) and
  standard intervals $[a, b]$ ($a < b$):
  1. First-order $L^1$ chord bound with constant $5/72$.
  2. Split-Hölder chord bound for conjugate exponents $p, q$.
  3. Global-Hölder chord bound for conjugate exponents $p, q$, with exact algebraic equivalence
     between the split-summed and reduced kernel moment constants.
  4. Weighted $L^1$–$L^q$ power-mean chord bound for all $q \ge 1$ with rational moment weights
     $61/1296$ and $29/1296$.
- Non-vacuity and sharpness witnesses on affine functions $x \mapsto c x + d$ and the quartic
  function $x \mapsto x^4$ on $[0, 1]$.

## Main declarations

- Automatic regularity: `aestronglyMeasurable_of_hasDerivAt_Ioo`,
  `aestronglyMeasurable_comp_line_of_hasDerivAt_Ioo`, `abs_le_rpow_max_of_rpow_chord`,
  `intervalIntegrable_of_rpow_chord`, `intervalIntegrable_rpow_comp_line_of_rpow_chord`,
  `intervalIntegrable_of_abs_deriv_chord`.
- Constant equivalence: `two_mul_add_two_rpow_div_six_rpow`.
- Directed-step bounds ($h > 0$): `abs_simpsonError_add_le_of_abs_deriv_chord`,
  `abs_simpsonError_add_le_split_holder_of_rpow_chord`,
  `abs_simpsonError_add_le_holder_of_rpow_chord`,
  `abs_simpsonError_add_le_power_mean_of_rpow_chord`.
- Standard-interval bounds ($a < b$): `abs_simpsonError_le_of_abs_deriv_chord`,
  `abs_simpsonError_le_split_holder_of_rpow_chord`,
  `abs_simpsonError_le_holder_of_rpow_chord`,
  `abs_simpsonError_le_power_mean_of_rpow_chord`.
- Witnesses: `simpsonError_affine_nonvacuity_first_order`,
  `simpsonError_affine_nonvacuity_holder`, `simpsonError_affine_nonvacuity_power_mean`,
  `simpsonError_pow_four_first_order_witness`, `simpsonError_pow_four_power_mean_witness`.
-/

@[expose] public section
noncomputable section

namespace Quadrature

open MeasureTheory Set

/-! ### Automatic Measurability and Integrability from Chord Domination -/

/-- If `f` has derivative `f'` on `(a, a + h)`, then `f'` is a.e. strongly measurable on
`(a, a + h]` since it agrees with the measurable function `deriv f` on `(a, a + h)`. -/
theorem aestronglyMeasurable_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a h : ℝ}
    (hf : ∀ x ∈ Ioo a (a + h), HasDerivAt f (f' x) x) :
    AEStronglyMeasurable f' (volume.restrict (Ioc a (a + h))) := by
  have hae : deriv f =ᵐ[volume.restrict (Ioc a (a + h))] f' := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ (hf x hx).deriv
  exact (stronglyMeasurable_deriv f).aestronglyMeasurable.congr hae

/-- If `f` has derivative `f'` on `(a, a + h)` with `0 < h`, then the reparametrized derivative
`t ↦ f' (a + t * h)` is a.e. strongly measurable on `(0, 1]`. -/
theorem aestronglyMeasurable_comp_line_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a h : ℝ} (hh : 0 < h)
    (hf : ∀ x ∈ Ioo a (a + h), HasDerivAt f (f' x) x) :
    AEStronglyMeasurable (fun t ↦ f' (a + t * h)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hmeas : Measurable (fun t : ℝ ↦ deriv f (a + t * h)) :=
    (measurable_deriv f).comp (by fun_prop)
  have hae : (fun t ↦ deriv f (a + t * h)) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun t ↦ f' (a + t * h)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    exact (hf (a + t * h) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).deriv
  exact hmeas.aestronglyMeasurable.congr hae

/-- Pointwise uniform bound `|f' (a + t * h)| ≤ (max A B) ^ (1 / q)` on `(0, 1)` from chord
domination `|f' (a + t * h)| ^ q ≤ (1 - t) * A + t * B` for `1 ≤ q`. -/
theorem abs_le_rpow_max_of_rpow_chord {f' : ℝ → ℝ} {a h q A B : ℝ} (hq : 1 ≤ q)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |f' (a + t * h)| ^ q ≤ (1 - t) * A + t * B)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |f' (a + t * h)| ≤ (max A B) ^ (1 / q) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have h1 : |f' (a + t * h)| ^ q ≤ max A B := by
    have hle : (1 - t) * A + t * B ≤ (1 - t) * max A B + t * max A B :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left A B) (by linarith [ht.2]))
        (mul_le_mul_of_nonneg_left (le_max_right A B) ht.1.le)
    linarith [hbound t ht]
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / q)
  rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h2

/-- Automatic interval integrability of `f'` on `[a, a + h]` (`0 < h`) from interior
differentiability and $q$-th power chord domination (`1 ≤ q`). -/
theorem intervalIntegrable_of_rpow_chord {f f' : ℝ → ℝ} {a h q A B : ℝ}
    (hh : 0 < h) (hq : 1 ≤ q) (hf : ∀ x ∈ Ioo a (a + h), HasDerivAt f (f' x) x)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |f' (a + t * h)| ^ q ≤ (1 - t) * A + t * B) :
    IntervalIntegrable f' volume a (a + h) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  refine (intervalIntegrable_const (c := (max A B) ^ (1 / q)) (a := a) (b := a + h)).1.mono'
    (aestronglyMeasurable_of_hasDerivAt_Ioo hf) ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
  set t := (x - a) / h
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hx.1]) hh, (div_lt_one hh).2 (by linarith [hx.2])⟩
  have hxt : a + t * h = x := by simp only [t]; field_simp [hh.ne']; ring
  simpa [Real.norm_eq_abs, hxt] using abs_le_rpow_max_of_rpow_chord hq hbound ht

/-- Automatic interval integrability of `t ↦ |f' (a + t * h)| ^ q` on `[0, 1]` from interior
differentiability on `(a, a + h)` (`0 < h`) and $q$-th power chord domination. -/
theorem intervalIntegrable_rpow_comp_line_of_rpow_chord {f f' : ℝ → ℝ} {a h q A B : ℝ}
    (hh : 0 < h) (hf : ∀ x ∈ Ioo a (a + h), HasDerivAt f (f' x) x)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |f' (a + t * h)| ^ q ≤ (1 - t) * A + t * B) :
    IntervalIntegrable (fun t ↦ |f' (a + t * h)| ^ q) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hmeas : AEStronglyMeasurable (fun t ↦ |f' (a + t * h)| ^ q)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((continuous_abs.comp_aestronglyMeasurable
      (aestronglyMeasurable_comp_line_of_hasDerivAt_Ioo hh hf)).aemeasurable.pow_const
        q).aestronglyMeasurable
  refine (intervalIntegrable_const (c := max A B) (a := (0 : ℝ)) (b := 1)).1.mono' hmeas ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : (1 - t) * A + t * B ≤ (1 - t) * max A B + t * max A B :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_left A B) (by linarith [ht.2]))
      (mul_le_mul_of_nonneg_left (le_max_right A B) ht.1.le)
  linarith [hbound t ht]

/-- Automatic interval integrability of `f'` on `[a, a + h]` (`0 < h`) from interior
differentiability and first-order chord domination `|f' (a + t * h)| ≤ (1 - t) * A + t * B`. -/
theorem intervalIntegrable_of_abs_deriv_chord {f f' : ℝ → ℝ} {a h A B : ℝ}
    (hh : 0 < h) (hf : ∀ x ∈ Ioo a (a + h), HasDerivAt f (f' x) x)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |f' (a + t * h)| ≤ (1 - t) * A + t * B) :
    IntervalIntegrable f' volume a (a + h) :=
  intervalIntegrable_of_rpow_chord hh le_rfl hf (by simpa only [Real.rpow_one] using hbound)

/-! ### Private Integral Comparison Helpers -/

private lemma uIcc_zero_half_sub : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
  rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
  exact Icc_subset_Icc_right (by norm_num)

private lemma uIcc_half_one_sub : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1 := by
  rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
  exact Icc_subset_Icc_left (by norm_num)

private lemma integral_mono_on_Ioo {u v : ℝ} {F G : ℝ → ℝ} (huv : u ≤ v)
    (hF : IntervalIntegrable F volume u v) (hG : IntervalIntegrable G volume u v)
    (hle : ∀ t ∈ Ioo u v, F t ≤ G t) :
    (∫ t in u..v, F t) ≤ ∫ t in u..v, G t := by
  refine intervalIntegral.integral_mono_ae_restrict huv hF hG ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact ae_restrict_of_forall_mem measurableSet_Ioo hle

private lemma integral_chord_eq (u v A B : ℝ) :
    ∫ t in u..v, ((1 - t) * A + t * B) =
      ((v - u) - (v ^ 2 - u ^ 2) / 2) * A + ((v ^ 2 - u ^ 2) / 2) * B := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * A) volume u v :=
    (by fun_prop : Continuous _).intervalIntegrable u v
  have h2 : IntervalIntegrable (fun t : ℝ ↦ t * B) volume u v :=
    (by fun_prop : Continuous _).intervalIntegrable u v
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable u v),
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul, mul_one]

private lemma integral_abs_sub_one_sixth_mul_chord (A B : ℝ) :
    ∫ t in (0 : ℝ)..(1 / 2), |t - 1 / 6| * ((1 - t) * A + t * B) = (61 * A + 29 * B) / 1296 := by
  have hrew : (fun t : ℝ ↦ |t - 1 / 6| * ((1 - t) * A + t * B)) =
      fun t ↦ A * ((1 - t) * |t - 1 / 6|) + B * (t * |t - 1 / 6|) := by
    ext t; ring
  rw [hrew, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_sub_mul_abs_sub_one_sixth_zero_half, integral_mul_abs_sub_one_sixth_zero_half]
  ring

private lemma integral_abs_sub_five_sixths_mul_chord (A B : ℝ) :
    ∫ t in (1 / 2 : ℝ)..1, |t - 5 / 6| * ((1 - t) * A + t * B) = (29 * A + 61 * B) / 1296 := by
  have hrew : (fun t : ℝ ↦ |t - 5 / 6| * ((1 - t) * A + t * B)) =
      fun t ↦ A * ((1 - t) * |t - 5 / 6|) + B * (t * |t - 5 / 6|) := by
    ext t; ring
  rw [hrew, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_sub_mul_abs_sub_five_sixths_half_one, integral_mul_abs_sub_five_sixths_half_one]
  ring

/-! ### Algebraic Equivalence of Global Kernel Moment Constants -/

/-- Exact algebraic equivalence between the doubled half-interval kernel moment constant
`2 * (1 + 2 ^ (p + 1)) / (6 ^ (p + 1) * (p + 1))` and the reduced form
`(1 + 2 ^ (p + 1)) / (3 * 6 ^ p * (p + 1))` for every `p : ℝ`. -/
theorem two_mul_add_two_rpow_div_six_rpow (p : ℝ) :
    (2 * (1 + 2 ^ (p + 1))) / (6 ^ (p + 1) * (p + 1)) =
      (1 + 2 ^ (p + 1)) / (3 * 6 ^ p * (p + 1)) := by
  by_cases hp : p + 1 = 0
  · simp [hp]
  · rw [Real.rpow_add (by norm_num : (0 : ℝ) < 6), Real.rpow_one]
    have h6 : (6 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [h6, hp]
    ring

/-! ### Directed-Step (`a` to `a + h`, `0 < h`) Chord-Dominated Bounds -/

/-- **Weighted $L^1$–$L^q$ power-mean Simpson error bound** on $[a, a + h]$ ($h > 0$) for any
$q \ge 1$ under $q$-th power derivative chord domination
$|f'(a + t h)|^q \le (1 - t) A + t B$ on $(0, 1)$. -/
theorem abs_simpsonError_add_le_power_mean_of_rpow_chord {f f' : ℝ → ℝ} {a h q A B : ℝ}
    (hh : 0 < h) (hq : 1 ≤ q) (hcont : ContinuousOn f (Icc a (a + h)))
    (hf : ∀ x ∈ Ioo a (a + h), HasDerivAt f (f' x) x)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |f' (a + t * h)| ^ q ≤ (1 - t) * A + t * B) :
    |simpsonError f a (a + h)| ≤
      h * (5 / 72 : ℝ) ^ (1 - 1 / q) *
        (((61 * A + 29 * B) / 1296) ^ (1 / q) + ((29 * A + 61 * B) / 1296) ^ (1 / q)) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hint_f' := intervalIntegrable_of_rpow_chord hh hq hf hbound
  have hint_q := intervalIntegrable_rpow_comp_line_of_rpow_chord hh hf hbound
  have hmeas := aestronglyMeasurable_comp_line_of_hasDerivAt_Ioo hh hf
  have hmeasL : AEStronglyMeasurable (fun t ↦ f' (a + t * h))
      (volume.restrict (Ioc (0 : ℝ) (1 / 2))) :=
    hmeas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right (by norm_num)) le_rfl)
  have hmeasR : AEStronglyMeasurable (fun t ↦ f' (a + t * h))
      (volume.restrict (Ioc (1 / 2 : ℝ) 1)) :=
    hmeas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left (by norm_num)) le_rfl)
  have hintL : IntervalIntegrable (fun t ↦ |t - 1 / 6| * |f' (a + t * h)| ^ q) volume 0 (1 / 2) :=
    (hint_q.mono_set uIcc_zero_half_sub).continuousOn_mul (by fun_prop)
  have hintR : IntervalIntegrable (fun t ↦ |t - 5 / 6| * |f' (a + t * h)| ^ q) volume (1 / 2) 1 :=
    (hint_q.mono_set uIcc_half_one_sub).continuousOn_mul (by fun_prop)
  have hpmL := intervalIntegral.abs_integral_mul_le_weighted_power_mean
    (w := fun t : ℝ ↦ t - 1 / 6) (h := fun t ↦ f' (a + t * h))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hq ((by fun_prop : Continuous _).intervalIntegrable _ _)
    hmeasL hintL
  have hpmR := intervalIntegral.abs_integral_mul_le_weighted_power_mean
    (w := fun t : ℝ ↦ t - 5 / 6) (h := fun t ↦ f' (a + t * h))
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hq ((by fun_prop : Continuous _).intervalIntegrable _ _)
    hmeasR hintR
  rw [integral_abs_sub_one_sixth_zero_half] at hpmL
  rw [integral_abs_sub_five_sixths_half_one] at hpmR
  have hleL : ∫ t in (0 : ℝ)..(1 / 2), |t - 1 / 6| * |f' (a + t * h)| ^ q ≤
      (61 * A + 29 * B) / 1296 := by
    rw [← integral_abs_sub_one_sixth_mul_chord A B]
    refine integral_mono_on_Ioo (by norm_num) hintL
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (hbound t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩) (abs_nonneg _)
  have hleR : ∫ t in (1 / 2 : ℝ)..1, |t - 5 / 6| * |f' (a + t * h)| ^ q ≤
      (29 * A + 61 * B) / 1296 := by
    rw [← integral_abs_sub_five_sixths_mul_chord A B]
    refine integral_mono_on_Ioo (by norm_num) hintR
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (hbound t ⟨lt_trans (by norm_num) ht.1, ht.2⟩) (abs_nonneg _)
  have hnnL : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), |t - 1 / 6| * |f' (a + t * h)| ^ q :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
  have hnnR : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, |t - 5 / 6| * |f' (a + t * h)| ^ q :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
  have hrL := Real.rpow_le_rpow hnnL hleL (by positivity : (0 : ℝ) ≤ 1 / q)
  have hrR := Real.rpow_le_rpow hnnR hleR (by positivity : (0 : ℝ) ≤ 1 / q)
  have hB1 : |∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * f' (a + t * h)| ≤
      (5 / 72 : ℝ) ^ (1 - 1 / q) * ((61 * A + 29 * B) / 1296) ^ (1 / q) :=
    hpmL.trans (mul_le_mul_of_nonneg_left hrL (by positivity))
  have hB2 : |∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * f' (a + t * h)| ≤
      (5 / 72 : ℝ) ^ (1 - 1 / q) * ((29 * A + 61 * B) / 1296) ^ (1 / q) :=
    hpmR.trans (mul_le_mul_of_nonneg_left hrR (by positivity))
  rw [simpsonError_add_eq_split_integral_of_hasDerivAt_Ioo hh hcont hf hint_f', abs_mul,
    abs_of_pos hh, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  calc
    |(∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * f' (a + t * h)) +
        ∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * f' (a + t * h)|
        ≤ |∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * f' (a + t * h)| +
          |∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * f' (a + t * h)| := abs_add_le _ _
    _ ≤ (5 / 72 : ℝ) ^ (1 - 1 / q) * ((61 * A + 29 * B) / 1296) ^ (1 / q) +
        (5 / 72 : ℝ) ^ (1 - 1 / q) * ((29 * A + 61 * B) / 1296) ^ (1 / q) := add_le_add hB1 hB2
    _ = (5 / 72 : ℝ) ^ (1 - 1 / q) *
        (((61 * A + 29 * B) / 1296) ^ (1 / q) + ((29 * A + 61 * B) / 1296) ^ (1 / q)) := by ring

/-- **First-order chord-dominated Simpson error bound** on $[a, a + h]$ ($h > 0$): if
$|f'(a + t h)| \le (1 - t) A + t B$ on $(0, 1)$, then
$|\mathrm{simpsonError}(f, a, a + h)| \le \frac{5}{72} h (A + B)$. -/
theorem abs_simpsonError_add_le_of_abs_deriv_chord {f f' : ℝ → ℝ} {a h A B : ℝ}
    (hh : 0 < h) (hcont : ContinuousOn f (Icc a (a + h)))
    (hf : ∀ x ∈ Ioo a (a + h), HasDerivAt f (f' x) x)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |f' (a + t * h)| ≤ (1 - t) * A + t * B) :
    |simpsonError f a (a + h)| ≤ (5 / 72 : ℝ) * h * (A + B) := by
  have h1 := abs_simpsonError_add_le_power_mean_of_rpow_chord hh le_rfl hcont hf
    (by simpa only [Real.rpow_one] using hbound)
  norm_num at h1
  linarith

/-- **Split-Hölder chord-dominated Simpson error bound** on $[a, a + h]$ ($h > 0$) for conjugate
exponents $p, q$: if $|f'(a + t h)|^q \le (1 - t) A + t B$ on $(0, 1)$, then
$|\mathrm{simpsonError}(f, a, a + h)| \le h
\left(\frac{1 + 2^{p + 1}}{6^{p + 1}(p + 1)}\right)^{1/p}
\left[\left(\frac{3}{8} A + \frac{1}{8} B\right)^{1/q} +
\left(\frac{1}{8} A + \frac{3}{8} B\right)^{1/q}\right]$. -/
theorem abs_simpsonError_add_le_split_holder_of_rpow_chord {f f' : ℝ → ℝ} {a h p q A B : ℝ}
    (hh : 0 < h) (hpq : p.HolderConjugate q) (hcont : ContinuousOn f (Icc a (a + h)))
    (hf : ∀ x ∈ Ioo a (a + h), HasDerivAt f (f' x) x)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |f' (a + t * h)| ^ q ≤ (1 - t) * A + t * B) :
    |simpsonError f a (a + h)| ≤
      h * ((1 + 2 ^ (p + 1)) / (6 ^ (p + 1) * (p + 1))) ^ (1 / p) *
        (((3 / 8 : ℝ) * A + (1 / 8 : ℝ) * B) ^ (1 / q) +
         ((1 / 8 : ℝ) * A + (3 / 8 : ℝ) * B) ^ (1 / q)) := by
  have hp1_lt : 1 < p := (Real.holderConjugate_iff.mp hpq).1
  have hq1_lt : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
  have hp_gt : -1 < p := by linarith
  have hp1_pos : 0 < p + 1 := by linarith
  have hq_ge : 1 ≤ q := hq1_lt.le
  have hq_pos : 0 < q := by linarith
  have hint_f' := intervalIntegrable_of_rpow_chord hh hq_ge hf hbound
  have hint_q := intervalIntegrable_rpow_comp_line_of_rpow_chord hh hf hbound
  have hmeas := aestronglyMeasurable_comp_line_of_hasDerivAt_Ioo hh hf
  have hmeasL : AEStronglyMeasurable (fun t ↦ f' (a + t * h))
      (volume.restrict (Ioc (0 : ℝ) (1 / 2))) :=
    hmeas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right (by norm_num)) le_rfl)
  have hmeasR : AEStronglyMeasurable (fun t ↦ f' (a + t * h))
      (volume.restrict (Ioc (1 / 2 : ℝ) 1)) :=
    hmeas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left (by norm_num)) le_rfl)
  have hpL : IntervalIntegrable (fun t : ℝ ↦ |t - 1 / 6| ^ p) volume 0 (1 / 2) :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hpq.nonneg).intervalIntegrable _ _
  have hpR : IntervalIntegrable (fun t : ℝ ↦ |t - 5 / 6| ^ p) volume (1 / 2) 1 :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hpq.nonneg).intervalIntegrable _ _
  have hHL := intervalIntegral.abs_integral_mul_le_rpow_mul_rpow
    (f := fun t : ℝ ↦ t - 1 / 6) (g := fun t ↦ f' (a + t * h))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hpq (by fun_prop) hmeasL hpL
    (hint_q.mono_set uIcc_zero_half_sub)
  have hHR := intervalIntegral.abs_integral_mul_le_rpow_mul_rpow
    (f := fun t : ℝ ↦ t - 5 / 6) (g := fun t ↦ f' (a + t * h))
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hpq (by fun_prop) hmeasR hpR
    (hint_q.mono_set uIcc_half_one_sub)
  rw [integral_rpow_abs_sub_one_sixth_zero_half hp_gt] at hHL
  rw [integral_rpow_abs_sub_five_sixths_half_one hp_gt] at hHR
  have hleL :
      ∫ t in (0 : ℝ)..(1 / 2), |f' (a + t * h)| ^ q ≤ (3 / 8 : ℝ) * A + (1 / 8 : ℝ) * B := by
    have hch : ∫ t in (0 : ℝ)..(1 / 2), ((1 - t) * A + t * B) =
        (3 / 8 : ℝ) * A + (1 / 8 : ℝ) * B := by rw [integral_chord_eq]; ring
    rw [← hch]
    exact integral_mono_on_Ioo (by norm_num) (hint_q.mono_set uIcc_zero_half_sub)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      fun t ht ↦ hbound t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩
  have hleR :
      ∫ t in (1 / 2 : ℝ)..1, |f' (a + t * h)| ^ q ≤ (1 / 8 : ℝ) * A + (3 / 8 : ℝ) * B := by
    have hch : ∫ t in (1 / 2 : ℝ)..1, ((1 - t) * A + t * B) =
        (1 / 8 : ℝ) * A + (3 / 8 : ℝ) * B := by rw [integral_chord_eq]; ring
    rw [← hch]
    exact integral_mono_on_Ioo (by norm_num) (hint_q.mono_set uIcc_half_one_sub)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      fun t ht ↦ hbound t ⟨lt_trans (by norm_num) ht.1, ht.2⟩
  have hnnL : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), |f' (a + t * h)| ^ q :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
  have hnnR : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, |f' (a + t * h)| ^ q :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
  set C := ((1 + 2 ^ (p + 1)) / (6 ^ (p + 1) * (p + 1))) ^ (1 / p)
  have hC_nn : 0 ≤ C := by positivity
  have hB1 : |∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * f' (a + t * h)| ≤
      C * ((3 / 8 : ℝ) * A + (1 / 8 : ℝ) * B) ^ (1 / q) :=
    hHL.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hnnL hleL (by positivity)) hC_nn)
  have hB2 : |∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * f' (a + t * h)| ≤
      C * ((1 / 8 : ℝ) * A + (3 / 8 : ℝ) * B) ^ (1 / q) :=
    hHR.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hnnR hleR (by positivity)) hC_nn)
  rw [simpsonError_add_eq_split_integral_of_hasDerivAt_Ioo hh hcont hf hint_f', abs_mul,
    abs_of_pos hh, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  calc
    |(∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * f' (a + t * h)) +
        ∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * f' (a + t * h)|
        ≤ |∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 6) * f' (a + t * h)| +
          |∫ t in (1 / 2 : ℝ)..1, (t - 5 / 6) * f' (a + t * h)| := abs_add_le _ _
    _ ≤ C * ((3 / 8 : ℝ) * A + (1 / 8 : ℝ) * B) ^ (1 / q) +
        C * ((1 / 8 : ℝ) * A + (3 / 8 : ℝ) * B) ^ (1 / q) := add_le_add hB1 hB2
    _ = C * (((3 / 8 : ℝ) * A + (1 / 8 : ℝ) * B) ^ (1 / q) +
        ((1 / 8 : ℝ) * A + (3 / 8 : ℝ) * B) ^ (1 / q)) := by ring

/-- **Global-Hölder chord-dominated Simpson error bound** on $[a, a + h]$ ($h > 0$) for conjugate
exponents $p, q$: if $|f'(a + t h)|^q \le (1 - t) A + t B$ on $(0, 1)$, then
$|\mathrm{simpsonError}(f, a, a + h)| \le h
\left(\frac{2(1 + 2^{p + 1})}{6^{p + 1}(p + 1)}\right)^{1/p}
\left(\frac{A + B}{2}\right)^{1/q}$. -/
theorem abs_simpsonError_add_le_holder_of_rpow_chord {f f' : ℝ → ℝ} {a h p q A B : ℝ}
    (hh : 0 < h) (hpq : p.HolderConjugate q) (hcont : ContinuousOn f (Icc a (a + h)))
    (hf : ∀ x ∈ Ioo a (a + h), HasDerivAt f (f' x) x)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |f' (a + t * h)| ^ q ≤ (1 - t) * A + t * B) :
    |simpsonError f a (a + h)| ≤
      h * ((2 * (1 + 2 ^ (p + 1))) / (6 ^ (p + 1) * (p + 1))) ^ (1 / p) *
        ((A + B) / 2) ^ (1 / q) := by
  have hp1_lt : 1 < p := (Real.holderConjugate_iff.mp hpq).1
  have hq1_lt : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
  have hp_gt : -1 < p := by linarith
  have hp1_pos : 0 < p + 1 := by linarith
  have hq_ge : 1 ≤ q := hq1_lt.le
  have hq_pos : 0 < q := by linarith
  have hint_f' := intervalIntegrable_of_rpow_chord hh hq_ge hf hbound
  have hint_q := intervalIntegrable_rpow_comp_line_of_rpow_chord hh hf hbound
  have hmeas_g := aestronglyMeasurable_comp_line_of_hasDerivAt_Ioo hh hf
  have hmeas_k : AEStronglyMeasurable simpsonDerivKernel (volume.restrict (Ioc (0 : ℝ) 1)) :=
    intervalIntegrable_simpsonDerivKernel.1.aestronglyMeasurable
  have hH := intervalIntegral.abs_integral_mul_le_rpow_mul_rpow
    (f := simpsonDerivKernel) (g := fun t ↦ f' (a + t * h))
    zero_le_one hpq hmeas_k hmeas_g (intervalIntegrable_rpow_abs_simpsonDerivKernel hp_gt) hint_q
  rw [integral_rpow_abs_simpsonDerivKernel hp_gt, ← two_mul_add_two_rpow_div_six_rpow p] at hH
  have hle : ∫ t in (0 : ℝ)..1, |f' (a + t * h)| ^ q ≤ (A + B) / 2 := by
    have hch : ∫ t in (0 : ℝ)..1, ((1 - t) * A + t * B) = (A + B) / 2 := by
      rw [integral_chord_eq]; ring
    rw [← hch]
    exact integral_mono_on_Ioo zero_le_one hint_q
      ((by fun_prop : Continuous _).intervalIntegrable _ _) hbound
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, |f' (a + t * h)| ^ q :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  rw [simpsonError_add_eq_integral_simpsonDerivKernel_of_hasDerivAt_Ioo hh hcont hf hint_f',
    abs_mul, abs_of_pos hh, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  exact hH.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hnn hle (by positivity)) (by positivity))

/-! ### Standard Interval `[a, b]` (`a < b`) Specializations -/

/-- **First-order chord-dominated Simpson error bound** on $[a, b]$ ($a < b$): if
$|f'((1 - t) a + t b)| \le (1 - t) A + t B$ on $(0, 1)$, then
$|\mathrm{simpsonError}(f, a, b)| \le \frac{5}{72} (b - a) (A + B)$. -/
theorem abs_simpsonError_le_of_abs_deriv_chord {f f' : ℝ → ℝ} {a b A B : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |f' ((1 - t) * a + t * b)| ≤ (1 - t) * A + t * B) :
    |simpsonError f a b| ≤ (5 / 72 : ℝ) * (b - a) * (A + B) := by
  have hres := abs_simpsonError_add_le_of_abs_deriv_chord (sub_pos.mpr hab)
    (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])
    (fun t ht ↦ by
      simpa only [show a + t * (b - a) = (1 - t) * a + t * b by ring] using hbound t ht)
  rwa [add_sub_cancel] at hres

/-- **Split-Hölder chord-dominated Simpson error bound** on $[a, b]$ ($a < b$) for conjugate
exponents $p, q$. -/
theorem abs_simpsonError_le_split_holder_of_rpow_chord {f f' : ℝ → ℝ} {a b p q A B : ℝ}
    (hab : a < b) (hpq : p.HolderConjugate q) (hcont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |f' ((1 - t) * a + t * b)| ^ q ≤ (1 - t) * A + t * B) :
    |simpsonError f a b| ≤
      (b - a) * ((1 + 2 ^ (p + 1)) / (6 ^ (p + 1) * (p + 1))) ^ (1 / p) *
        (((3 / 8 : ℝ) * A + (1 / 8 : ℝ) * B) ^ (1 / q) +
         ((1 / 8 : ℝ) * A + (3 / 8 : ℝ) * B) ^ (1 / q)) := by
  have hres := abs_simpsonError_add_le_split_holder_of_rpow_chord (sub_pos.mpr hab) hpq
    (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])
    (fun t ht ↦ by
      simpa only [show a + t * (b - a) = (1 - t) * a + t * b by ring] using hbound t ht)
  rwa [add_sub_cancel] at hres

/-- **Global-Hölder chord-dominated Simpson error bound** on $[a, b]$ ($a < b$) for conjugate
exponents $p, q$. -/
theorem abs_simpsonError_le_holder_of_rpow_chord {f f' : ℝ → ℝ} {a b p q A B : ℝ}
    (hab : a < b) (hpq : p.HolderConjugate q) (hcont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |f' ((1 - t) * a + t * b)| ^ q ≤ (1 - t) * A + t * B) :
    |simpsonError f a b| ≤
      (b - a) * ((2 * (1 + 2 ^ (p + 1))) / (6 ^ (p + 1) * (p + 1))) ^ (1 / p) *
        ((A + B) / 2) ^ (1 / q) := by
  have hres := abs_simpsonError_add_le_holder_of_rpow_chord (sub_pos.mpr hab) hpq
    (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])
    (fun t ht ↦ by
      simpa only [show a + t * (b - a) = (1 - t) * a + t * b by ring] using hbound t ht)
  rwa [add_sub_cancel] at hres

/-- **Weighted $L^1$–$L^q$ power-mean Simpson error bound** on $[a, b]$ ($a < b$) for any
$q \ge 1$. -/
theorem abs_simpsonError_le_power_mean_of_rpow_chord {f f' : ℝ → ℝ} {a b q A B : ℝ}
    (hab : a < b) (hq : 1 ≤ q) (hcont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, |f' ((1 - t) * a + t * b)| ^ q ≤ (1 - t) * A + t * B) :
    |simpsonError f a b| ≤
      (b - a) * (5 / 72 : ℝ) ^ (1 - 1 / q) *
        (((61 * A + 29 * B) / 1296) ^ (1 / q) + ((29 * A + 61 * B) / 1296) ^ (1 / q)) := by
  have hres := abs_simpsonError_add_le_power_mean_of_rpow_chord (sub_pos.mpr hab) hq
    (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])
    (fun t ht ↦ by
      simpa only [show a + t * (b - a) = (1 - t) * a + t * b by ring] using hbound t ht)
  rwa [add_sub_cancel] at hres

/-! ### Non-Vacuity and Sharpness Witnesses -/

private lemma simpsonError_affine_eq_zero {a b : ℝ} (hab : a < b) (c d : ℝ) :
    simpsonError (fun x : ℝ ↦ c * x + d) a b = 0 := by
  have h := simpsonError_cubic_poly hab.ne d c 0 0
  simpa only [zero_mul, add_zero, add_comm d] using h

private lemma hasDerivAt_affine (c d x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * y + d) c x := by
  convert ((hasDerivAt_id' x).const_mul c).add_const d using 1
  ring

/-- Non-vacuity witness for the first-order chord bound on affine functions `x ↦ c * x + d`:
exact Simpson error is `0`, satisfying `0 ≤ (5 / 72) * (b - a) * (|c| + |c|)`. -/
theorem simpsonError_affine_nonvacuity_first_order {a b : ℝ} (hab : a < b) (c d : ℝ) :
    simpsonError (fun x : ℝ ↦ c * x + d) a b = 0 ∧
      |simpsonError (fun x : ℝ ↦ c * x + d) a b| ≤ (5 / 72 : ℝ) * (b - a) * (|c| + |c|) := by
  refine ⟨simpsonError_affine_eq_zero hab c d, ?_⟩
  exact abs_simpsonError_le_of_abs_deriv_chord hab (by fun_prop)
    (fun x _ ↦ hasDerivAt_affine c d x) (fun t _ ↦ by linarith)

/-- Non-vacuity witness for the split-Hölder and global-Hölder chord bounds on affine functions
`x ↦ c * x + d` for arbitrary conjugate exponents `p, q`: exact Simpson error is `0`, satisfying
both Hölder upper bounds with `0 ≤ RHS`. -/
theorem simpsonError_affine_nonvacuity_holder {a b p q : ℝ} (hab : a < b)
    (hpq : p.HolderConjugate q) (c d : ℝ) :
    simpsonError (fun x : ℝ ↦ c * x + d) a b = 0 ∧
    |simpsonError (fun x : ℝ ↦ c * x + d) a b| ≤
      (b - a) * ((1 + 2 ^ (p + 1)) / (6 ^ (p + 1) * (p + 1))) ^ (1 / p) *
        (((3 / 8 : ℝ) * |c| ^ q + (1 / 8 : ℝ) * |c| ^ q) ^ (1 / q) +
         ((1 / 8 : ℝ) * |c| ^ q + (3 / 8 : ℝ) * |c| ^ q) ^ (1 / q)) ∧
    |simpsonError (fun x : ℝ ↦ c * x + d) a b| ≤
      (b - a) * ((2 * (1 + 2 ^ (p + 1))) / (6 ^ (p + 1) * (p + 1))) ^ (1 / p) *
        ((|c| ^ q + |c| ^ q) / 2) ^ (1 / q) := by
  refine ⟨simpsonError_affine_eq_zero hab c d,
    abs_simpsonError_le_split_holder_of_rpow_chord hab hpq (by fun_prop)
      (fun x _ ↦ hasDerivAt_affine c d x) (fun t _ ↦ by linarith),
    abs_simpsonError_le_holder_of_rpow_chord hab hpq (by fun_prop)
      (fun x _ ↦ hasDerivAt_affine c d x) (fun t _ ↦ by linarith)⟩

/-- Non-vacuity witness for the weighted power-mean chord bound on affine functions
`x ↦ c * x + d` for every `q ≥ 1`. -/
theorem simpsonError_affine_nonvacuity_power_mean {a b q : ℝ} (hab : a < b) (hq : 1 ≤ q)
    (c d : ℝ) :
    simpsonError (fun x : ℝ ↦ c * x + d) a b = 0 ∧
      |simpsonError (fun x : ℝ ↦ c * x + d) a b| ≤
        (b - a) * (5 / 72 : ℝ) ^ (1 - 1 / q) *
          (((61 * |c| ^ q + 29 * |c| ^ q) / 1296) ^ (1 / q) +
           ((29 * |c| ^ q + 61 * |c| ^ q) / 1296) ^ (1 / q)) := by
  refine ⟨simpsonError_affine_eq_zero hab c d, ?_⟩
  exact abs_simpsonError_le_power_mean_of_rpow_chord hab hq (by fun_prop)
    (fun x _ ↦ hasDerivAt_affine c d x) (fun t _ ↦ by linarith)

/-- Quartic witness on `[0, 1]`: for `f x = x ^ 4`, `|f'(t)| = 4 t ^ 3 ≤ 4 t`, so the
first-order chord bound yields `|simpsonError (fun x ↦ x ^ 4) 0 1| = 1 / 120 ≤ 5 / 18`. -/
theorem simpsonError_pow_four_first_order_witness :
    |simpsonError (fun x : ℝ ↦ x ^ 4) 0 1| = 1 / 120 ∧ (1 / 120 : ℝ) ≤ 5 / 18 := by
  have herr : |simpsonError (fun x : ℝ ↦ x ^ 4) 0 1| = 1 / 120 := by
    rw [simpsonError_pow_four (by norm_num)]; norm_num
  have hbd := abs_simpsonError_le_of_abs_deriv_chord (f := fun x : ℝ ↦ x ^ 4)
    (f' := fun x : ℝ ↦ 4 * x ^ 3) (a := 0) (b := 1) (A := 0) (B := 4)
    zero_lt_one (by fun_prop) (fun x _ ↦ by simpa using hasDerivAt_pow 4 x)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := ht.1.le
      simp only [mul_zero, zero_add, mul_one]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [ht.1, ht.2, sq_nonneg t])
  rw [herr] at hbd
  exact ⟨herr, by linarith⟩

/-- Quartic witness for the weighted power-mean chord bound on `[0, 1]`: for every `q ≥ 1`,
`|f'(t)| ^ q = (4 t ^ 3) ^ q ≤ t * 4 ^ q`, instantiating
`abs_simpsonError_le_power_mean_of_rpow_chord` with `A = 0` and `B = 4 ^ q`. -/
theorem simpsonError_pow_four_power_mean_witness {q : ℝ} (hq : 1 ≤ q) :
    |simpsonError (fun x : ℝ ↦ x ^ 4) 0 1| = 1 / 120 ∧
      (1 / 120 : ℝ) ≤ (5 / 72 : ℝ) ^ (1 - 1 / q) *
        (((29 * (4 : ℝ) ^ q) / 1296) ^ (1 / q) + ((61 * (4 : ℝ) ^ q) / 1296) ^ (1 / q)) := by
  have herr : |simpsonError (fun x : ℝ ↦ x ^ 4) 0 1| = 1 / 120 := by
    rw [simpsonError_pow_four (by norm_num)]; norm_num
  have hbd := abs_simpsonError_le_power_mean_of_rpow_chord (f := fun x : ℝ ↦ x ^ 4)
    (f' := fun x : ℝ ↦ 4 * x ^ 3) (a := 0) (b := 1) (A := 0) (B := (4 : ℝ) ^ q)
    zero_lt_one hq (by fun_prop) (fun x _ ↦ by simpa using hasDerivAt_pow 4 x)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := ht.1.le
      simp only [mul_zero, zero_add, mul_one]
      rw [abs_of_nonneg (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
      have ht3 : (t ^ 3) ^ q ≤ t := by
        have h1 : t ^ 3 ≤ t := by nlinarith [ht.1, ht.2, sq_nonneg t]
        calc
          (t ^ 3) ^ q ≤ t ^ q := Real.rpow_le_rpow (by positivity) h1 (by linarith)
          _ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hq
          _ = t := Real.rpow_one t
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) q])
  rw [herr] at hbd
  refine ⟨herr, ?_⟩
  simpa only [sub_zero, one_mul, mul_zero, zero_add] using hbd

end Quadrature
