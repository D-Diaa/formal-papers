module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dihedral-Angle Pairwise Sine Integrals

Elementary exact integral evaluations for dihedral-angle pair kernels `sin (θ₂ - θ₁) ^ 2` and
`|sin (θ₂ - θ₁)|` over squares `Ioo a (a + D)²`, `Icc a (a + D)²`, and antipodal `[0, π)` unions
`S ∪ (· + π) '' S` arising in 3D spherical integral geometry and the Crofton–Herglotz formula.

## Main declarations

- `Geometry.Sphere.intervalIntegral_sin_sub_sq`: double interval integral of `sin (θ₂ - θ₁) ^ 2`
  equal to `(1 / 2) * (D ^ 2 - sin D ^ 2)`.
- `Geometry.Sphere.integral_Ioo_sin_sub_sq`, `Geometry.Sphere.integral_Icc_sin_sub_sq`: set-integral
  forms for `0 ≤ D`.
- `Geometry.Sphere.integral_Ioo_abs_sin_sub`: double set integral of `|sin (θ₂ - θ₁)|` over
  `Ioo a (a + D)²` equal to `2 * (D - sin D)` for `0 ≤ D ≤ π`.
- `Geometry.Sphere.integral_union_add_pi_sin_sub_sq`,
  `Geometry.Sphere.integral_Ioo_union_add_pi_sin_sub_sq`,
  `Geometry.Sphere.integral_Ioo_union_add_pi_abs_sin_sub`: symmetric antipodal-union `[0, π)`
  evaluations for unoriented great-circle parameters.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Geometry.Sphere

/-- Exact double interval integral of `sin (θ₂ - θ₁) ^ 2` over `[a, a + D]²`. -/
theorem intervalIntegral_sin_sub_sq (a D : ℝ) :
    ∫ θ₁ in a..(a + D), ∫ θ₂ in a..(a + D), Real.sin (θ₂ - θ₁) ^ 2 =
      (1 / 2 : ℝ) * (D ^ 2 - Real.sin D ^ 2) := by
  have hinner (θ₁ : ℝ) :
      ∫ θ₂ in a..(a + D), Real.sin (θ₂ - θ₁) ^ 2 =
        (1 / 2 : ℝ) * D - (1 / 4 : ℝ) *
          (Real.sin (2 * (a + D - θ₁)) - Real.sin (2 * (a - θ₁))) := by
    have hderiv (θ₂ : ℝ) : HasDerivAt
        (fun x : ℝ ↦ (1 / 2 : ℝ) * x - (1 / 4 : ℝ) * Real.sin (2 * (x - θ₁)))
        (Real.sin (θ₂ - θ₁) ^ 2) θ₂ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (1 / 2 : ℝ) θ₂ := by
        simpa using (hasDerivAt_id θ₂).const_mul (1 / 2 : ℝ)
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (x - θ₁)) 2 θ₂ := by
        simpa using ((hasDerivAt_id θ₂).sub_const θ₁).const_mul 2
      have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.sin (2 * (x - θ₁)))
          ((1 / 4 : ℝ) * (Real.cos (2 * (θ₂ - θ₁)) * 2)) θ₂ :=
        ((Real.hasDerivAt_sin (2 * (θ₂ - θ₁))).comp θ₂ hlin).const_mul (1 / 4 : ℝ)
      convert h1.sub h2 using 1
      nlinarith [Real.sin_sq_add_cos_sq (θ₂ - θ₁), Real.cos_two_mul (θ₂ - θ₁)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ₂ _ ↦ hderiv θ₂)
      ((by fun_prop : Continuous fun θ₂ : ℝ ↦ Real.sin (θ₂ - θ₁) ^ 2).intervalIntegrable _ _)]
    ring
  simp_rw [hinner]
  have hderivG (θ₁ : ℝ) : HasDerivAt
      (fun x : ℝ ↦ (1 / 2 : ℝ) * D * x -
        (1 / 8 : ℝ) * (Real.cos (2 * (a + D - x)) - Real.cos (2 * (a - x))))
      ((1 / 2 : ℝ) * D - (1 / 4 : ℝ) *
        (Real.sin (2 * (a + D - θ₁)) - Real.sin (2 * (a - θ₁)))) θ₁ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * D * x) ((1 / 2 : ℝ) * D) θ₁ := by
      simpa using (hasDerivAt_id θ₁).const_mul ((1 / 2 : ℝ) * D)
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * (a + D - x)) (-2) θ₁ := by
      simpa using ((hasDerivAt_id θ₁).const_sub (a + D)).const_mul 2
    have h3 : HasDerivAt (fun x : ℝ ↦ 2 * (a - x)) (-2) θ₁ := by
      simpa using ((hasDerivAt_id θ₁).const_sub a).const_mul 2
    have hsub := (((Real.hasDerivAt_cos (2 * (a + D - θ₁))).comp θ₁ h2).sub
      ((Real.hasDerivAt_cos (2 * (a - θ₁))).comp θ₁ h3)).const_mul (1 / 8 : ℝ)
    convert h1.sub hsub using 1
    · ext x; simp
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ₁ _ ↦ hderivG θ₁)
    ((by fun_prop : Continuous fun θ₁ : ℝ ↦ (1 / 2 : ℝ) * D - (1 / 4 : ℝ) *
      (Real.sin (2 * (a + D - θ₁)) - Real.sin (2 * (a - θ₁)))).intervalIntegrable _ _)]
  have hcos_neg : Real.cos (2 * (a - (a + D))) = Real.cos (2 * D) := by
    rw [show 2 * (a - (a + D)) = -(2 * D) by ring, Real.cos_neg]
  rw [show 2 * (a + D - (a + D)) = 0 by ring, show 2 * (a - a) = 0 by ring,
    show 2 * (a + D - a) = 2 * D by ring, hcos_neg, Real.cos_zero, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq D]

/-- Exact double set integral of `sin (θ₂ - θ₁) ^ 2` over `Ioo a (a + D)` for `0 ≤ D`. -/
theorem integral_Ioo_sin_sub_sq (a : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∫ θ₁ in Set.Ioo a (a + D), ∫ θ₂ in Set.Ioo a (a + D), Real.sin (θ₂ - θ₁) ^ 2 =
      (1 / 2 : ℝ) * (D ^ 2 - Real.sin D ^ 2) := by
  have hinner (θ₁ : ℝ) :
      ∫ θ₂ in Set.Ioo a (a + D), Real.sin (θ₂ - θ₁) ^ 2 =
        ∫ θ₂ in a..(a + D), Real.sin (θ₂ - θ₁) ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  simp_rw [hinner]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  exact intervalIntegral_sin_sub_sq a D

/-- Exact double set integral of `sin (θ₂ - θ₁) ^ 2` over `Icc a (a + D)` for `0 ≤ D`. -/
theorem integral_Icc_sin_sub_sq (a : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∫ θ₁ in Set.Icc a (a + D), ∫ θ₂ in Set.Icc a (a + D), Real.sin (θ₂ - θ₁) ^ 2 =
      (1 / 2 : ℝ) * (D ^ 2 - Real.sin D ^ 2) := by
  simp_rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm]
  exact integral_Ioo_sin_sub_sq a hD

/-- Exact double set integral of `|sin (θ₂ - θ₁)|` over `Ioo a (a + D)` for `0 ≤ D ≤ π`. -/
theorem integral_Ioo_abs_sin_sub (a : ℝ) {D : ℝ} (hD0 : 0 ≤ D) (hDpi : D ≤ Real.pi) :
    ∫ θ₁ in Set.Ioo a (a + D), ∫ θ₂ in Set.Ioo a (a + D), |Real.sin (θ₂ - θ₁)| =
      2 * (D - Real.sin D) := by
  have hinner (θ₁ : ℝ) (hθ₁ : θ₁ ∈ Set.Ioo a (a + D)) :
      ∫ θ₂ in Set.Ioo a (a + D), |Real.sin (θ₂ - θ₁)| =
        2 - Real.cos (θ₁ - a) - Real.cos (a + D - θ₁) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have hsplit : ∫ θ₂ in a..(a + D), |Real.sin (θ₂ - θ₁)| =
        (∫ θ₂ in a..θ₁, |Real.sin (θ₂ - θ₁)|) + ∫ θ₂ in θ₁..(a + D), |Real.sin (θ₂ - θ₁)| :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun θ₂ ↦ |Real.sin (θ₂ - θ₁)|).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ₂ ↦ |Real.sin (θ₂ - θ₁)|).intervalIntegrable _ _)).symm
    have hl : ∫ θ₂ in a..θ₁, |Real.sin (θ₂ - θ₁)| = 1 - Real.cos (θ₁ - a) := by
      have hcongr : ∫ θ₂ in a..θ₁, |Real.sin (θ₂ - θ₁)| = ∫ θ₂ in a..θ₁, Real.sin (θ₁ - θ₂) := by
        refine intervalIntegral.integral_congr fun θ₂ hθ₂ ↦ ?_
        rw [uIcc_of_le hθ₁.1.le] at hθ₂
        rw [← neg_sub θ₁ θ₂, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ₂.2])
            (by linarith [hθ₂.1, hθ₁.2, hDpi]))]
      have hder (θ₂ : ℝ) : HasDerivAt (fun x ↦ Real.cos (θ₁ - x)) (Real.sin (θ₁ - θ₂)) θ₂ := by
        convert (Real.hasDerivAt_cos (θ₁ - θ₂)).comp θ₂ ((hasDerivAt_id θ₂).const_sub θ₁) using 1
        · ext x; simp
        · ring
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ₂ _ ↦ hder θ₂)
        ((by fun_prop : Continuous fun θ₂ ↦ Real.sin (θ₁ - θ₂)).intervalIntegrable _ _),
        sub_self, Real.cos_zero]
    have hr : ∫ θ₂ in θ₁..(a + D), |Real.sin (θ₂ - θ₁)| = 1 - Real.cos (a + D - θ₁) := by
      have hcongr : ∫ θ₂ in θ₁..(a + D), |Real.sin (θ₂ - θ₁)| =
          ∫ θ₂ in θ₁..(a + D), Real.sin (θ₂ - θ₁) := by
        refine intervalIntegral.integral_congr fun θ₂ hθ₂ ↦ ?_
        rw [uIcc_of_le hθ₁.2.le] at hθ₂
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ₂.1])
          (by linarith [hθ₁.1, hθ₂.2, hDpi]))
      have hder (θ₂ : ℝ) : HasDerivAt (fun x ↦ -Real.cos (x - θ₁)) (Real.sin (θ₂ - θ₁)) θ₂ := by
        convert ((Real.hasDerivAt_cos (θ₂ - θ₁)).comp θ₂ ((hasDerivAt_id θ₂).sub_const θ₁)).neg
          using 1
        · ext x; simp
        · ring
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ₂ _ ↦ hder θ₂)
        ((by fun_prop : Continuous fun θ₂ ↦ Real.sin (θ₂ - θ₁)).intervalIntegrable _ _),
        sub_self, Real.cos_zero]
      ring
    rw [hsplit, hl, hr]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hder (θ₁ : ℝ) : HasDerivAt
      (fun x ↦ 2 * x - Real.sin (x - a) + Real.sin (a + D - x))
      (2 - Real.cos (θ₁ - a) - Real.cos (a + D - θ₁)) θ₁ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ₁ := by
      simpa using (hasDerivAt_id θ₁).const_mul 2
    have h2 := (Real.hasDerivAt_sin (θ₁ - a)).comp θ₁ ((hasDerivAt_id θ₁).sub_const a)
    have h3 := (Real.hasDerivAt_sin (a + D - θ₁)).comp θ₁ ((hasDerivAt_id θ₁).const_sub (a + D))
    convert (h1.sub h2).add h3 using 1
    · ext x; simp
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ₁ _ ↦ hder θ₁)
    ((by fun_prop : Continuous fun θ₁ ↦
      2 - Real.cos (θ₁ - a) - Real.cos (a + D - θ₁)).intervalIntegrable _ _)]
  simp only [add_sub_cancel_left, sub_self, Real.sin_zero]; ring

private lemma integral_union_add_pi_pi_periodic (g : ℝ → ℝ)
    (hg_per : ∀ t, g (t + Real.pi) = g t) (hg_cont : Continuous g) (hg_bdd : ∃ C, ∀ t, |g t| ≤ C)
    {S : Set ℝ} (hS_sub : S ⊆ Set.Ico 0 Real.pi) (hS_meas : MeasurableSet S)
    (hS_fin : volume S < ⊤) :
    ∫ θ₁ in S ∪ (· + Real.pi) '' S, ∫ θ₂ in S ∪ (· + Real.pi) '' S, g (θ₂ - θ₁) =
      4 * ∫ θ₁ in S, ∫ θ₂ in S, g (θ₂ - θ₁) := by
  obtain ⟨C, hC⟩ := hg_bdd
  set S' := (· + Real.pi) '' S
  have hS'_meas : MeasurableSet S' :=
    (measurableEmbedding_addRight Real.pi).measurableSet_image.2 hS_meas
  have hdisj : Disjoint S S' := by
    rw [Set.disjoint_left]; rintro x hx ⟨y, hy, rfl⟩
    linarith [(hS_sub hx).2, (hS_sub hy).1]
  have hS'_fin : volume S' < ⊤ := by
    have hvol : volume S' = volume S := by
      simp [S']
    exact hvol ▸ hS_fin
  have hg_sub_pi (t : ℝ) : g (t - Real.pi) = g t :=
    (hg_per (t - Real.pi)).symm.trans (by rw [sub_add_cancel])
  have hshift_set (f : ℝ → ℝ) : ∫ θ in S', f θ = ∫ θ in S, f (θ + Real.pi) :=
    (measurePreserving_add_right volume Real.pi).setIntegral_image_emb
      (measurableEmbedding_addRight Real.pi) f S
  have hint_inner (T : Set ℝ) (hT_fin : volume T < ⊤) (θ₁ : ℝ) :
      IntegrableOn (fun θ₂ ↦ g (θ₂ - θ₁)) T :=
    IntegrableOn.of_bound hT_fin
      (hg_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable C
      (ae_of_all _ fun θ₂ ↦ by simpa [Real.norm_eq_abs] using hC (θ₂ - θ₁))
  have hinner_eval (θ₁ : ℝ) : ∫ θ₂ in S ∪ S', g (θ₂ - θ₁) = 2 * ∫ θ₂ in S, g (θ₂ - θ₁) := by
    have hcongr1 : ∫ θ₂ in S, g (θ₂ + Real.pi - θ₁) = ∫ θ₂ in S, g (θ₂ - θ₁) :=
      setIntegral_congr_fun hS_meas fun θ₂ _ ↦ by
        rw [show θ₂ + Real.pi - θ₁ = (θ₂ - θ₁) + Real.pi by ring, hg_per]
    rw [setIntegral_union hdisj hS'_meas (hint_inner S hS_fin θ₁) (hint_inner S' hS'_fin θ₁),
      hshift_set (fun θ₂ ↦ g (θ₂ - θ₁)), hcongr1, two_mul]
  simp_rw [hinner_eval]
  have hint_outer (T : Set ℝ) (hT_fin : volume T < ⊤) :
      IntegrableOn (fun θ₁ ↦ 2 * ∫ θ₂ in S, g (θ₂ - θ₁)) T := by
    have hcont_int : Continuous fun θ₁ ↦ ∫ θ₂ in S, g (θ₂ - θ₁) := by
      refine continuous_iff_continuousAt.2 fun θ₀ ↦ MeasureTheory.continuousAt_of_dominated
        (bound := fun _ ↦ C)
        (Filter.Eventually.of_forall fun _ ↦
          (hg_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun θ₁ ↦ ae_of_all _ fun θ₂ ↦ by
          simpa [Real.norm_eq_abs] using hC (θ₂ - θ₁))
        (integrableOn_const hS_fin.ne)
        (ae_of_all _ fun _ ↦ (hg_cont.comp (continuous_const.sub continuous_id)).continuousAt)
    exact IntegrableOn.of_bound hT_fin (continuous_const.mul hcont_int).aestronglyMeasurable
      (2 * (C * (volume S).toReal)) (ae_of_all _ fun θ₁ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc |∫ θ₂ in S, g (θ₂ - θ₁)|
            ≤ ∫ θ₂ in S, |g (θ₂ - θ₁)| := abs_integral_le_integral_abs
          _ ≤ ∫ _θ₂ in S, C := setIntegral_mono_on (hint_inner S hS_fin θ₁).abs
              (integrableOn_const hS_fin.ne) hS_meas fun θ₂ _ ↦ hC (θ₂ - θ₁)
          _ = C * (volume S).toReal := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm])
  rw [setIntegral_union hdisj hS'_meas (hint_outer S hS_fin) (hint_outer S' hS'_fin),
    hshift_set (fun θ₁ ↦ 2 * ∫ θ₂ in S, g (θ₂ - θ₁))]
  have hcongr2 : ∫ θ₁ in S, 2 * ∫ θ₂ in S, g (θ₂ - (θ₁ + Real.pi)) =
      ∫ θ₁ in S, 2 * ∫ θ₂ in S, g (θ₂ - θ₁) :=
    setIntegral_congr_fun hS_meas fun θ₁ _ ↦ by
      congr 1; exact setIntegral_congr_fun hS_meas fun θ₂ _ ↦ by
        rw [show θ₂ - (θ₁ + Real.pi) = (θ₂ - θ₁) - Real.pi by ring, hg_sub_pi]
  rw [hcongr2, ← two_mul, integral_const_mul]
  ring

/-- Symmetric `[0, π)` antipodal-union identity for `sin (θ₂ - θ₁) ^ 2`. -/
theorem integral_union_add_pi_sin_sub_sq {S : Set ℝ}
    (hS_sub : S ⊆ Set.Ico 0 Real.pi) (hS_meas : MeasurableSet S) (hS_fin : volume S < ⊤) :
    ∫ θ₁ in S ∪ (· + Real.pi) '' S, ∫ θ₂ in S ∪ (· + Real.pi) '' S, Real.sin (θ₂ - θ₁) ^ 2 =
      4 * ∫ θ₁ in S, ∫ θ₂ in S, Real.sin (θ₂ - θ₁) ^ 2 :=
  integral_union_add_pi_pi_periodic (fun t ↦ Real.sin t ^ 2)
    (fun t ↦ by rw [Real.sin_add_pi, neg_sq]) (by fun_prop)
    ⟨1, fun t ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one t⟩
    hS_sub hS_meas hS_fin

/-- Symmetric `[0, π)` antipodal-union evaluation for `sin (θ₂ - θ₁) ^ 2` on an interval
`Ioo a (a + D) ⊆ [0, π)`. -/
theorem integral_Ioo_union_add_pi_sin_sub_sq {a D : ℝ}
    (ha : 0 ≤ a) (hD : 0 ≤ D) (haD : a + D ≤ Real.pi) :
    ∫ θ₁ in Set.Ioo a (a + D) ∪ (· + Real.pi) '' Set.Ioo a (a + D),
        ∫ θ₂ in Set.Ioo a (a + D) ∪ (· + Real.pi) '' Set.Ioo a (a + D),
          Real.sin (θ₂ - θ₁) ^ 2 =
      2 * (D ^ 2 - Real.sin D ^ 2) := by
  rw [integral_union_add_pi_sin_sub_sq
      (fun x (hx : x ∈ Set.Ioo a (a + D)) ↦ ⟨ha.trans hx.1.le, hx.2.trans_le haD⟩)
      measurableSet_Ioo measure_Ioo_lt_top, integral_Ioo_sin_sub_sq a hD]
  ring

/-- Symmetric `[0, π)` antipodal-union evaluation for `|sin (θ₂ - θ₁)|` on an interval
`Ioo a (a + D) ⊆ [0, π)`. -/
theorem integral_Ioo_union_add_pi_abs_sin_sub {a D : ℝ}
    (ha : 0 ≤ a) (hD : 0 ≤ D) (haD : a + D ≤ Real.pi) :
    ∫ θ₁ in Set.Ioo a (a + D) ∪ (· + Real.pi) '' Set.Ioo a (a + D),
        ∫ θ₂ in Set.Ioo a (a + D) ∪ (· + Real.pi) '' Set.Ioo a (a + D),
          |Real.sin (θ₂ - θ₁)| =
      8 * (D - Real.sin D) := by
  rw [integral_union_add_pi_pi_periodic (fun t ↦ |Real.sin t|)
      (fun t ↦ by rw [Real.sin_add_pi, abs_neg]) (by fun_prop)
      ⟨1, fun t ↦ by rw [abs_abs]; exact Real.abs_sin_le_one t⟩
      (fun x (hx : x ∈ Set.Ioo a (a + D)) ↦ ⟨ha.trans hx.1.le, hx.2.trans_le haD⟩)
      measurableSet_Ioo measure_Ioo_lt_top, integral_Ioo_abs_sin_sub a hD (by linarith)]
  ring

end Geometry.Sphere

end
