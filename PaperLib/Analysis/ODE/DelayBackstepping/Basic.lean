module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volterra Backstepping Transform and $L^2$ Norm Equivalence on Finite Horizons

This module develops the foundational Volterra backstepping transformation, continuity and mutual
left/right inversion on continuous histories over $[0, D]$, and two-sided $L^2$-augmented
predictor state norm equivalence:

1. **Volterra backstepping transform and inverse**:
   `ODE.backsteppingTransform`, `ODE.backsteppingInverse`, continuity on $[0, D]$, and mutual
   left/right inversion on continuous histories via the fundamental theorem of calculus
   (`ODE.backsteppingInverse_backsteppingTransform`,
   `ODE.backsteppingTransform_backsteppingInverse`).
2. **$L^2$-norm equivalence on $[0, D]$**:
   the augmented predictor state norm squared `ODE.predictorStateNormSq` and explicit positive
   constants `ODE.backsteppingNormLower`, `ODE.backsteppingNormUpper` yielding two-sided
   equivalence between $u$ and $w = \mathcal{B}_{k,\vartheta}(u)$ on $[0, D]$.

## Main declarations

* Transform & inversion: `ODE.backsteppingTransform`, `ODE.backsteppingInverse` (`_def`, `_apply`,
  `_zero`), `ODE.continuousOn_backsteppingTransform`, `ODE.continuousOn_backsteppingInverse`,
  `ODE.backsteppingInverse_backsteppingTransform`, `ODE.backsteppingTransform_backsteppingInverse`.
* Norm equivalence: `ODE.predictorStateNormSq` (`_def`, `_nonneg`), `ODE.backsteppingNormLower`,
  `ODE.backsteppingNormUpper` (`_def`, `_pos`),
  `ODE.backsteppingNormLower_le_backsteppingNormUpper`,
  `ODE.predictorStateNormSq_backsteppingTransform_le`,
  `ODE.predictorStateNormSq_backsteppingInverse_le`,
  `ODE.backsteppingNormLower_mul_le_predictorStateNormSq_backsteppingTransform`.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped Topology

namespace ODE

section Helpers

private lemma integrable_Icc_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  (hf.mono (uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable

private lemma continuousOn_primitive_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : ContinuousOn (fun x ↦ ∫ σ in a..x, f σ) (Icc a b) := by
  have hp := intervalIntegral.continuousOn_primitive_interval
    (uIcc_of_le hab ▸ hf.integrableOn_Icc (μ := volume))
  rwa [uIcc_of_le hab] at hp

private lemma exp_sq_eq_exp_two_mul (a : ℝ) : Real.exp a ^ 2 = Real.exp (2 * a) := by
  rw [sq, ← Real.exp_add, two_mul]

private lemma integral_exp_sub_mul_eq (k x : ℝ) (f : ℝ → ℝ) :
    ∫ σ in (0 : ℝ)..x, Real.exp (-k * (x - σ)) * f σ =
      Real.exp (-k * x) * ∫ σ in (0 : ℝ)..x, Real.exp (k * σ) * f σ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma hasDerivWithinAt_integral_of_continuousOn_Icc {g : ℝ → ℝ}
    {a b : ℝ} (hg : ContinuousOn g (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, g s) (g t) (Icc a b) t := by
  have hint := integrable_Icc_of_continuousOn ht.1 (hg.mono (Icc_subset_Icc_right ht.2))
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

private lemma sq_integral_le_sub_mul_integral_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hi1 := integrable_Icc_of_continuousOn hab hf
    have hi2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
      integrable_Icc_of_continuousOn hab (hf.pow 2)
    let I1 : ℝ := ∫ x in a..b, f x
    let I2 : ℝ := ∫ x in a..b, f x ^ 2
    let c : ℝ := I1 / (b - a)
    have hnn : 0 ≤ ∫ x in a..b, (f x - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (f x - c) ^ 2) = fun x ↦ f x ^ 2 - 2 * c * f x + c ^ 2 := by ext x; ring
    rw [hexp, intervalIntegral.integral_add (hi2.sub (hi1.const_mul (2 * c)))
      intervalIntegrable_const, intervalIntegral.integral_sub hi2 (hi1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hcalc : I2 - 2 * c * I1 + (b - a) * c ^ 2 = I2 - I1 ^ 2 / (b - a) := by
      dsimp only [c]; field_simp; ring
    change 0 ≤ I2 - 2 * c * I1 + (b - a) * c ^ 2 at hnn
    rw [hcalc] at hnn; rw [← div_le_iff₀' hba]; linarith

end Helpers

section BacksteppingTransform

/-- **Volterra backstepping transform**
$(\mathcal{B}_{k,\vartheta} u)(x) = u(x) + k \bigl(\vartheta +
\int_0^x u(\sigma)\,\mathrm{d}\sigma\bigr)$. -/
noncomputable def backsteppingTransform (k ϑ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x + k * (ϑ + ∫ σ in (0 : ℝ)..x, u σ)

/-- Definitional unfolding of `ODE.backsteppingTransform`. -/
lemma backsteppingTransform_def (k ϑ : ℝ) (u : ℝ → ℝ) :
    backsteppingTransform k ϑ u = fun x ↦ u x + k * (ϑ + ∫ σ in (0 : ℝ)..x, u σ) := rfl

/-- Pointwise evaluation of `ODE.backsteppingTransform`. -/
@[simp, grind =] lemma backsteppingTransform_apply (k ϑ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    backsteppingTransform k ϑ u x = u x + k * (ϑ + ∫ σ in (0 : ℝ)..x, u σ) := rfl

/-- Evaluation of `ODE.backsteppingTransform` at $x = 0$. -/
lemma backsteppingTransform_zero (k ϑ : ℝ) (u : ℝ → ℝ) :
    backsteppingTransform k ϑ u 0 = u 0 + k * ϑ := by simp

/-- **Inverse Volterra backstepping transform**
$(\mathcal{B}_{k,\vartheta}^{-1} w)(x) = w(x) - k \bigl(e^{-k x}\vartheta +
\int_0^x e^{-k(x - \sigma)} w(\sigma)\,\mathrm{d}\sigma\bigr)$. -/
noncomputable def backsteppingInverse (k ϑ : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  w x - k * (Real.exp (-k * x) * ϑ + ∫ σ in (0 : ℝ)..x, Real.exp (-k * (x - σ)) * w σ)

/-- Definitional unfolding of `ODE.backsteppingInverse`. -/
lemma backsteppingInverse_def (k ϑ : ℝ) (w : ℝ → ℝ) :
    backsteppingInverse k ϑ w =
      fun x ↦ w x - k * (Real.exp (-k * x) * ϑ +
        ∫ σ in (0 : ℝ)..x, Real.exp (-k * (x - σ)) * w σ) := rfl

/-- Pointwise evaluation of `ODE.backsteppingInverse`. -/
@[simp, grind =] lemma backsteppingInverse_apply (k ϑ : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    backsteppingInverse k ϑ w x =
      w x - k * (Real.exp (-k * x) * ϑ + ∫ σ in (0 : ℝ)..x, Real.exp (-k * (x - σ)) * w σ) := rfl

/-- Evaluation of `ODE.backsteppingInverse` at $x = 0$. -/
lemma backsteppingInverse_zero (k ϑ : ℝ) (w : ℝ → ℝ) :
    backsteppingInverse k ϑ w 0 = w 0 - k * ϑ := by simp

/-- Continuity of `ODE.backsteppingTransform` on $[0, D]$ when $D \ge 0$ and $u$ is continuous
on $[0, D]$. -/
theorem continuousOn_backsteppingTransform {D : ℝ} (k ϑ : ℝ) {u : ℝ → ℝ} (hD : 0 ≤ D)
    (hu : ContinuousOn u (Icc 0 D)) : ContinuousOn (backsteppingTransform k ϑ u) (Icc 0 D) :=
  hu.add (continuousOn_const.mul (continuousOn_const.add (continuousOn_primitive_Icc hD hu)))

/-- Continuity of `ODE.backsteppingInverse` on $[0, D]$ when $D \ge 0$ and $w$ is continuous on
$[0, D]$. -/
theorem continuousOn_backsteppingInverse {D : ℝ} (k ϑ : ℝ) {w : ℝ → ℝ} (hD : 0 ≤ D)
    (hw : ContinuousOn w (Icc 0 D)) : ContinuousOn (backsteppingInverse k ϑ w) (Icc 0 D) := by
  have hfw : ContinuousOn (fun σ ↦ Real.exp (k * σ) * w σ) (Icc 0 D) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw
  have hcont : ContinuousOn
      (fun x ↦ w x - k * (Real.exp (-k * x) * (ϑ + ∫ σ in (0 : ℝ)..x, Real.exp (k * σ) * w σ)))
      (Icc 0 D) :=
    hw.sub ((continuousOn_const (c := k)).mul
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((continuousOn_const (c := ϑ)).add (continuousOn_primitive_Icc hD hfw))))
  refine hcont.congr fun x _ ↦ ?_
  rw [backsteppingInverse_apply, integral_exp_sub_mul_eq]; ring

/-- **Left inversion of Volterra backstepping**: for $D \ge 0$, $u$ continuous on $[0, D]$, and
$x \in [0, D]$, $\mathcal{B}_{k,\vartheta}^{-1}(\mathcal{B}_{k,\vartheta}(u))(x) = u(x)$. -/
theorem backsteppingInverse_backsteppingTransform {D : ℝ} (k ϑ : ℝ) {u : ℝ → ℝ} (hD : 0 ≤ D)
    (hu : ContinuousOn u (Icc 0 D)) {x : ℝ} (hx : x ∈ Icc 0 D) :
    backsteppingInverse k ϑ (backsteppingTransform k ϑ u) x = u x := by
  let w : ℝ → ℝ := backsteppingTransform k ϑ u
  let J : ℝ → ℝ := fun y ↦ ϑ + ∫ σ in (0 : ℝ)..y, u σ
  let F : ℝ → ℝ := fun y ↦ Real.exp (k * y) * J y
  have hw_cont := continuousOn_backsteppingTransform k ϑ hD hu
  have hF_cont : ContinuousOn F (Icc 0 x) :=
    (by fun_prop : Continuous fun y ↦ Real.exp (k * y)).continuousOn.mul (continuousOn_const.add
      (continuousOn_primitive_Icc hx.1 (hu.mono (Icc_subset_Icc_right hx.2))))
  have hF_deriv : ∀ y ∈ Ioo 0 x, HasDerivAt F (Real.exp (k * y) * w y) y := fun y hy ↦ by
    have hdI := (hasDerivWithinAt_integral_of_continuousOn_Icc hu
      ⟨hy.1.le, hy.2.le.trans hx.2⟩).hasDerivAt (Icc_mem_nhds hy.1 (hy.2.trans_le hx.2))
    have hdE : HasDerivAt (fun s ↦ Real.exp (k * s)) (Real.exp (k * y) * k) y := by
      simpa only [Function.comp_def, id_eq, mul_one] using ((hasDerivAt_id y).const_mul k).exp
    refine (hdE.mul (hdI.const_add ϑ)).congr_deriv ?_
    dsimp only [w, J, backsteppingTransform]; ring
  have hint : IntervalIntegrable (fun y ↦ Real.exp (k * y) * w y) volume 0 x :=
    integrable_Icc_of_continuousOn hx.1 (((by fun_prop : Continuous fun y ↦ Real.exp
      (k * y)).continuousOn.mul hw_cont).mono (Icc_subset_Icc_right hx.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hF_cont hF_deriv hint
  have hF0 : F 0 = ϑ := by simp [F, J]
  rw [backsteppingInverse_apply, integral_exp_sub_mul_eq, hftc, hF0]
  have hcancel : Real.exp (-k * x) * ϑ + Real.exp (-k * x) * (F x - ϑ) = J x := by
    have he : Real.exp (-k * x) * Real.exp (k * x) = 1 := by
      rw [← Real.exp_add, show -k * x + k * x = 0 by ring, Real.exp_zero]
    dsimp only [F]; linear_combination J x * he
  rw [hcancel]; dsimp only [w, J, backsteppingTransform]; ring

/-- **Right inversion of Volterra backstepping**: for $D \ge 0$, $w$ continuous on $[0, D]$, and
$x \in [0, D]$, $\mathcal{B}_{k,\vartheta}(\mathcal{B}_{k,\vartheta}^{-1}(w))(x) = w(x)$. -/
theorem backsteppingTransform_backsteppingInverse {D : ℝ} (k ϑ : ℝ) {w : ℝ → ℝ} (hD : 0 ≤ D)
    (hw : ContinuousOn w (Icc 0 D)) {x : ℝ} (hx : x ∈ Icc 0 D) :
    backsteppingTransform k ϑ (backsteppingInverse k ϑ w) x = w x := by
  let u : ℝ → ℝ := backsteppingInverse k ϑ w
  let K : ℝ → ℝ := fun y ↦ ϑ + ∫ σ in (0 : ℝ)..y, Real.exp (k * σ) * w σ
  let G : ℝ → ℝ := fun y ↦ Real.exp (-k * y) * K y
  have hu_eq : ∀ y, u y = w y - k * G y := fun y ↦ by
    dsimp only [u, G, K, backsteppingInverse]; rw [integral_exp_sub_mul_eq]; ring
  have hu_cont := continuousOn_backsteppingInverse k ϑ hD hw
  have hfw_cont : ContinuousOn (fun σ ↦ Real.exp (k * σ) * w σ) (Icc 0 D) :=
    (by fun_prop : Continuous fun σ ↦ Real.exp (k * σ)).continuousOn.mul hw
  have hG_cont : ContinuousOn G (Icc 0 x) :=
    (by fun_prop : Continuous fun y ↦ Real.exp (-k * y)).continuousOn.mul (continuousOn_const.add
      (continuousOn_primitive_Icc hx.1 (hfw_cont.mono (Icc_subset_Icc_right hx.2))))
  have hG_deriv : ∀ y ∈ Ioo 0 x, HasDerivAt G (u y) y := fun y hy ↦ by
    have hdI := (hasDerivWithinAt_integral_of_continuousOn_Icc hfw_cont
      ⟨hy.1.le, hy.2.le.trans hx.2⟩).hasDerivAt (Icc_mem_nhds hy.1 (hy.2.trans_le hx.2))
    have hdE : HasDerivAt (fun s ↦ Real.exp (-k * s)) (Real.exp (-k * y) * (-k)) y := by
      simpa only [Function.comp_def, id_eq, mul_one] using ((hasDerivAt_id y).const_mul (-k)).exp
    refine (hdE.mul (hdI.const_add ϑ)).congr_deriv ?_
    rw [hu_eq y]
    have hexp_mul : Real.exp (-k * y) * Real.exp (k * y) = 1 := by
      rw [← Real.exp_add, show -k * y + k * y = 0 by ring, Real.exp_zero]
    dsimp only [G]; linear_combination w y * hexp_mul
  have hint := integrable_Icc_of_continuousOn hx.1 (hu_cont.mono (Icc_subset_Icc_right hx.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hG_cont hG_deriv hint
  have hG0 : G 0 = ϑ := by simp [G, K]
  rw [backsteppingTransform_apply, hftc, hG0]
  change u x + k * (ϑ + (G x - ϑ)) = w x; rw [hu_eq x]; ring

end BacksteppingTransform

section NormEquivalence

/-- Squared $L^2$-augmented predictor state norm:
$\|(\vartheta, u, u_D)\|_{\mathrm{pred}}^2 = \vartheta^2 + u_D^2 + \int_0^D u(x)^2\,\mathrm{d}x$. -/
noncomputable def predictorStateNormSq (D ϑ : ℝ) (u : ℝ → ℝ) (uD : ℝ) : ℝ :=
  ϑ ^ 2 + uD ^ 2 + ∫ x in (0 : ℝ)..D, u x ^ 2

/-- Definitional unfolding of `ODE.predictorStateNormSq`. -/
lemma predictorStateNormSq_def (D ϑ : ℝ) (u : ℝ → ℝ) (uD : ℝ) :
    predictorStateNormSq D ϑ u uD = ϑ ^ 2 + uD ^ 2 + ∫ x in (0 : ℝ)..D, u x ^ 2 := rfl

/-- Nonnegativity of `ODE.predictorStateNormSq` when $D \ge 0$. -/
lemma predictorStateNormSq_nonneg {D : ℝ} (hD : 0 ≤ D) (ϑ : ℝ) (u : ℝ → ℝ) (uD : ℝ) :
    0 ≤ predictorStateNormSq D ϑ u uD := by
  have hint : 0 ≤ ∫ x in (0 : ℝ)..D, u x ^ 2 :=
    intervalIntegral.integral_nonneg hD fun _ _ ↦ sq_nonneg _
  dsimp only [predictorStateNormSq]; positivity

/-- Explicit upper norm-equivalence constant for `ODE.backsteppingTransform`:
$C_{\mathrm{upper}}(k, D) = 3 + 3 k^2 (1 + D)^2$. -/
noncomputable def backsteppingNormUpper (k D : ℝ) : ℝ := 3 + 3 * k ^ 2 * (1 + D) ^ 2

/-- Definitional unfolding of `ODE.backsteppingNormUpper`. -/
lemma backsteppingNormUpper_def (k D : ℝ) :
    backsteppingNormUpper k D = 3 + 3 * k ^ 2 * (1 + D) ^ 2 := rfl

/-- Explicit lower norm-equivalence constant for `ODE.backsteppingTransform`:
$C_{\mathrm{lower}}(k, D) = \bigl(3 + 3 k^2 (1 + D)^2 e^{2 |k| D}\bigr)^{-1}$. -/
noncomputable def backsteppingNormLower (k D : ℝ) : ℝ :=
  (3 + 3 * k ^ 2 * (1 + D) ^ 2 * Real.exp (2 * |k| * D))⁻¹

/-- Definitional unfolding of `ODE.backsteppingNormLower`. -/
lemma backsteppingNormLower_def (k D : ℝ) :
    backsteppingNormLower k D = (3 + 3 * k ^ 2 * (1 + D) ^ 2 * Real.exp (2 * |k| * D))⁻¹ := rfl

/-- Strict positivity of `ODE.backsteppingNormUpper`. -/
lemma backsteppingNormUpper_pos (k D : ℝ) : 0 < backsteppingNormUpper k D := by
  dsimp only [backsteppingNormUpper]; positivity

/-- Strict positivity of `ODE.backsteppingNormLower`. -/
lemma backsteppingNormLower_pos (k D : ℝ) : 0 < backsteppingNormLower k D := by
  dsimp only [backsteppingNormLower]; positivity

/-- Ordering `ODE.backsteppingNormLower k D ≤ ODE.backsteppingNormUpper k D`. -/
lemma backsteppingNormLower_le_backsteppingNormUpper (k D : ℝ) :
    backsteppingNormLower k D ≤ backsteppingNormUpper k D := by
  have h1 : backsteppingNormLower k D ≤ 1 := by
    rw [backsteppingNormLower_def, inv_le_one_iff₀]; right
    linarith [show 0 ≤ 3 * k ^ 2 * (1 + D) ^ 2 * Real.exp (2 * |k| * D) by positivity]
  have h2 : (1 : ℝ) ≤ backsteppingNormUpper k D := by
    rw [backsteppingNormUpper_def]; linarith [show 0 ≤ 3 * k ^ 2 * (1 + D) ^ 2 by positivity]
  exact h1.trans h2

private lemma sq_three_add_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma normSq_le_of_pointwise_bound {D ϑ A B : ℝ} {f g : ℝ → ℝ} (hD : 0 ≤ D)
    (hf : ContinuousOn f (Icc 0 D)) (hg : ContinuousOn g (Icc 0 D))
    (hpt : ∀ x ∈ Icc 0 D,
      f x ^ 2 ≤ 3 * g x ^ 2 + A * ϑ ^ 2 + B * ∫ σ in (0 : ℝ)..D, g σ ^ 2) :
    predictorStateNormSq D ϑ f (f D) ≤
      (1 + (1 + D) * A) * ϑ ^ 2 + 3 * g D ^ 2 +
        (3 + (1 + D) * B) * ∫ σ in (0 : ℝ)..D, g σ ^ 2 := by
  let Ig : ℝ := ∫ σ in (0 : ℝ)..D, g σ ^ 2
  have hfD := hpt D ⟨hD, le_rfl⟩
  have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume 0 D :=
    integrable_Icc_of_continuousOn hD (hg.pow 2)
  have hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 D :=
    integrable_Icc_of_continuousOn hD (hf.pow 2)
  have hm := intervalIntegral.integral_mono_on hD hf2
    ((hg2.const_mul 3).add (intervalIntegrable_const (c := A * ϑ ^ 2 + B * Ig)))
    fun x hx ↦ by simpa only [add_assoc] using hpt x hx
  rw [intervalIntegral.integral_add (hg2.const_mul 3) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hm
  rw [predictorStateNormSq_def]
  change ϑ ^ 2 + f D ^ 2 + ∫ x in (0 : ℝ)..D, f x ^ 2 ≤
    (1 + (1 + D) * A) * ϑ ^ 2 + 3 * g D ^ 2 + (3 + (1 + D) * B) * Ig
  linarith

/-- **Forward $L^2$ norm bound for Volterra backstepping** on $[0, D]$:
for $D \ge 0$ and $u$ continuous on $[0, D]$, writing $w = \mathcal{B}_{k,\vartheta}(u)$,
$\|(\vartheta, w, w(D))\|_{\mathrm{pred}}^2 \le C_{\mathrm{upper}}(k, D)\,
\|(\vartheta, u, u(D))\|_{\mathrm{pred}}^2$. -/
theorem predictorStateNormSq_backsteppingTransform_le {D : ℝ} (k ϑ : ℝ) {u : ℝ → ℝ}
    (hD : 0 ≤ D) (hu : ContinuousOn u (Icc 0 D)) :
    predictorStateNormSq D ϑ (backsteppingTransform k ϑ u) (backsteppingTransform k ϑ u D) ≤
      backsteppingNormUpper k D * predictorStateNormSq D ϑ u (u D) := by
  let w := backsteppingTransform k ϑ u
  let Iu : ℝ := ∫ σ in (0 : ℝ)..D, u σ ^ 2
  have hIu_nn : 0 ≤ Iu := intervalIntegral.integral_nonneg hD fun _ _ ↦ sq_nonneg _
  have hu2_int := integrable_Icc_of_continuousOn hD (hu.pow 2)
  have hw_pt : ∀ x ∈ Icc 0 D, w x ^ 2 ≤ 3 * u x ^ 2 + (3 * k ^ 2) * ϑ ^ 2 +
      (3 * k ^ 2 * D) * Iu := fun x hx ↦ by
    have hcs : (∫ σ in (0 : ℝ)..x, u σ) ^ 2 ≤ x * ∫ σ in (0 : ℝ)..x, u σ ^ 2 := by
      simpa only [sub_zero] using
        sq_integral_le_sub_mul_integral_sq hx.1 (hu.mono (Icc_subset_Icc_right hx.2))
    have hmono := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hu2_int
    have hprod := mul_le_mul hx.2 hmono
      (intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _) hD
    have hsq : w x ^ 2 ≤ 3 * (u x ^ 2 + (k * ϑ) ^ 2 + (k * ∫ σ in (0 : ℝ)..x, u σ) ^ 2) := by
      have hrew : w x = u x + k * ϑ + k * ∫ σ in (0 : ℝ)..x, u σ := by
        dsimp only [w, backsteppingTransform]; ring
      rw [hrew]; exact sq_three_add_le _ _ _
    have hk_int : (k * ∫ σ in (0 : ℝ)..x, u σ) ^ 2 ≤ k ^ 2 * (D * Iu) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hcs.trans hprod) (sq_nonneg k)
    nlinarith
  have hcomb := normSq_le_of_pointwise_bound hD
    (continuousOn_backsteppingTransform k ϑ hD hu) hu hw_pt
  rw [predictorStateNormSq_def] at hcomb
  change ϑ ^ 2 + w D ^ 2 + ∫ x in (0 : ℝ)..D, w x ^ 2 ≤
    (1 + (1 + D) * (3 * k ^ 2)) * ϑ ^ 2 + 3 * u D ^ 2 +
      (3 + (1 + D) * (3 * k ^ 2 * D)) * Iu at hcomb
  rw [predictorStateNormSq_def, backsteppingNormUpper_def]
  change ϑ ^ 2 + w D ^ 2 + ∫ x in (0 : ℝ)..D, w x ^ 2 ≤
    (3 + 3 * k ^ 2 * (1 + D) ^ 2) * (ϑ ^ 2 + u D ^ 2 + Iu)
  have hϑ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg k, mul_nonneg (sq_nonneg k) hD] :
    1 + (1 + D) * (3 * k ^ 2) ≤ 3 + 3 * k ^ 2 * (1 + D) ^ 2) (sq_nonneg ϑ)
  have huD := mul_le_mul_of_nonneg_right
    (by linarith [show 0 ≤ 3 * k ^ 2 * (1 + D) ^ 2 by positivity] :
      3 ≤ 3 + 3 * k ^ 2 * (1 + D) ^ 2) (sq_nonneg (u D))
  have hI := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg k] :
    3 + (1 + D) * (3 * k ^ 2 * D) ≤ 3 + 3 * k ^ 2 * (1 + D) ^ 2) hIu_nn
  linarith

/-- **Inverse $L^2$ norm bound for Volterra backstepping** on $[0, D]$:
for $D \ge 0$ and $w$ continuous on $[0, D]$, writing $u = \mathcal{B}_{k,\vartheta}^{-1}(w)$,
$\|(\vartheta, u, u(D))\|_{\mathrm{pred}}^2 \le C_{\mathrm{lower}}(k, D)^{-1}\,
\|(\vartheta, w, w(D))\|_{\mathrm{pred}}^2$. -/
theorem predictorStateNormSq_backsteppingInverse_le {D : ℝ} (k ϑ : ℝ) {w : ℝ → ℝ}
    (hD : 0 ≤ D) (hw : ContinuousOn w (Icc 0 D)) :
    predictorStateNormSq D ϑ (backsteppingInverse k ϑ w) (backsteppingInverse k ϑ w D) ≤
      (3 + 3 * k ^ 2 * (1 + D) ^ 2 * Real.exp (2 * |k| * D)) *
        predictorStateNormSq D ϑ w (w D) := by
  let u := backsteppingInverse k ϑ w
  let Iw : ℝ := ∫ σ in (0 : ℝ)..D, w σ ^ 2
  let E : ℝ := Real.exp (2 * |k| * D)
  have hIw_nn : 0 ≤ Iw := intervalIntegral.integral_nonneg hD fun _ _ ↦ sq_nonneg _
  have hw2_int := integrable_Icc_of_continuousOn hD (hw.pow 2)
  have hexp_bound : ∀ y ∈ Icc 0 D, Real.exp (-2 * k * y) ≤ E := fun y hy ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hk_le := neg_le_abs k
    have h1 : -2 * k * y ≤ 2 * |k| * y := by nlinarith [hy.1]
    have h2 : 2 * |k| * y ≤ 2 * |k| * D := by nlinarith [abs_nonneg k, hy.2]
    linarith
  have hu_pt : ∀ x ∈ Icc 0 D, u x ^ 2 ≤ 3 * w x ^ 2 + (3 * k ^ 2 * E) * ϑ ^ 2 +
      (3 * k ^ 2 * D * E) * Iw := fun x hx ↦ by
    have hwx := hw.mono (Icc_subset_Icc_right hx.2)
    have hker_cont : ContinuousOn (fun σ ↦ Real.exp (-k * (x - σ)) * w σ) (Icc 0 x) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul hwx
    have hcs : (∫ σ in (0 : ℝ)..x, Real.exp (-k * (x - σ)) * w σ) ^ 2 ≤
        x * ∫ σ in (0 : ℝ)..x, (Real.exp (-k * (x - σ)) * w σ) ^ 2 := by
      simpa only [sub_zero] using sq_integral_le_sub_mul_integral_sq hx.1 hker_cont
    have hker_le : ∫ σ in (0 : ℝ)..x, (Real.exp (-k * (x - σ)) * w σ) ^ 2 ≤
        E * ∫ σ in (0 : ℝ)..x, w σ ^ 2 := by
      have hm := intervalIntegral.integral_mono_on hx.1
        (integrable_Icc_of_continuousOn hx.1 (hker_cont.pow 2))
        ((integrable_Icc_of_continuousOn hx.1 (hwx.pow 2)).const_mul E) fun σ hσ ↦ by
          rw [Pi.pow_apply, Pi.pow_apply, mul_pow, exp_sq_eq_exp_two_mul,
            show 2 * (-k * (x - σ)) = -2 * k * (x - σ) by ring]
          exact mul_le_mul_of_nonneg_right
            (hexp_bound (x - σ) ⟨by linarith [hσ.2], by linarith [hσ.1, hx.2]⟩) (sq_nonneg _)
      rwa [intervalIntegral.integral_const_mul] at hm
    have hmono := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hw2_int
    have hprod : x * ∫ σ in (0 : ℝ)..x, (Real.exp (-k * (x - σ)) * w σ) ^ 2 ≤ D * E * Iw :=
      (mul_le_mul hx.2 (hker_le.trans (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le))
        (intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _) hD).trans_eq (by ring)
    have hsq : u x ^ 2 ≤ 3 * (w x ^ 2 + (-k * Real.exp (-k * x) * ϑ) ^ 2 +
        (-k * ∫ σ in (0 : ℝ)..x, Real.exp (-k * (x - σ)) * w σ) ^ 2) := by
      have hrew : u x = w x + (-k * Real.exp (-k * x) * ϑ) +
          (-k * ∫ σ in (0 : ℝ)..x, Real.exp (-k * (x - σ)) * w σ) := by
        dsimp only [u, backsteppingInverse]; ring
      rw [hrew]; exact sq_three_add_le _ _ _
    have hϑ_term : (-k * Real.exp (-k * x) * ϑ) ^ 2 ≤ k ^ 2 * E * ϑ ^ 2 := by
      have hpow : (-k * Real.exp (-k * x) * ϑ) ^ 2 = k ^ 2 * Real.exp (-2 * k * x) * ϑ ^ 2 := by
        rw [show (-k * Real.exp (-k * x) * ϑ) ^ 2 = k ^ 2 * Real.exp (-k * x) ^ 2 * ϑ ^ 2 by ring,
          exp_sq_eq_exp_two_mul, show 2 * (-k * x) = -2 * k * x by ring]
      rw [hpow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hexp_bound x hx) (sq_nonneg k)) (sq_nonneg ϑ)
    have hint_term : (-k * ∫ σ in (0 : ℝ)..x, Real.exp (-k * (x - σ)) * w σ) ^ 2 ≤
        k ^ 2 * D * E * Iw := by
      rw [mul_pow, neg_sq]
      exact (mul_le_mul_of_nonneg_left (hcs.trans hprod) (sq_nonneg k)).trans_eq (by ring)
    nlinarith
  have hcomb := normSq_le_of_pointwise_bound hD
    (continuousOn_backsteppingInverse k ϑ hD hw) hw hu_pt
  rw [predictorStateNormSq_def] at hcomb
  change ϑ ^ 2 + u D ^ 2 + ∫ x in (0 : ℝ)..D, u x ^ 2 ≤
    (1 + (1 + D) * (3 * k ^ 2 * E)) * ϑ ^ 2 + 3 * w D ^ 2 +
      (3 + (1 + D) * (3 * k ^ 2 * D * E)) * Iw at hcomb
  have h1DE : (1 + D) * E ≤ (1 + D) ^ 2 * E :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  have hDDE : D * (1 + D) * E ≤ (1 + D) ^ 2 * E :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  rw [predictorStateNormSq_def]
  change ϑ ^ 2 + u D ^ 2 + ∫ x in (0 : ℝ)..D, u x ^ 2 ≤
    (3 + 3 * k ^ 2 * (1 + D) ^ 2 * E) * (ϑ ^ 2 + w D ^ 2 + Iw)
  have hϑ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg k, h1DE] :
    1 + (1 + D) * (3 * k ^ 2 * E) ≤ 3 + 3 * k ^ 2 * (1 + D) ^ 2 * E) (sq_nonneg ϑ)
  have hwD := mul_le_mul_of_nonneg_right
    (by linarith [show 0 ≤ 3 * k ^ 2 * (1 + D) ^ 2 * E by positivity] :
      3 ≤ 3 + 3 * k ^ 2 * (1 + D) ^ 2 * E) (sq_nonneg (w D))
  have hI := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg k, hDDE] :
    3 + (1 + D) * (3 * k ^ 2 * D * E) ≤ 3 + 3 * k ^ 2 * (1 + D) ^ 2 * E) hIw_nn
  linarith

/-- **Lower $L^2$ norm bound for Volterra backstepping** on $[0, D]$:
for $D \ge 0$ and $u$ continuous on $[0, D]$, writing $w = \mathcal{B}_{k,\vartheta}(u)$,
$C_{\mathrm{lower}}(k, D)\, \|(\vartheta, u, u(D))\|_{\mathrm{pred}}^2 \le
\|(\vartheta, w, w(D))\|_{\mathrm{pred}}^2$. -/
theorem backsteppingNormLower_mul_le_predictorStateNormSq_backsteppingTransform {D : ℝ} (k ϑ : ℝ)
    {u : ℝ → ℝ} (hD : 0 ≤ D) (hu : ContinuousOn u (Icc 0 D)) :
    backsteppingNormLower k D * predictorStateNormSq D ϑ u (u D) ≤
      predictorStateNormSq D ϑ (backsteppingTransform k ϑ u)
        (backsteppingTransform k ϑ u D) := by
  let w := backsteppingTransform k ϑ u
  have hw_cont := continuousOn_backsteppingTransform k ϑ hD hu
  have hint_eq : ∫ x in (0 : ℝ)..D, u x ^ 2 =
      ∫ x in (0 : ℝ)..D, backsteppingInverse k ϑ w x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hD] at hx; rw [backsteppingInverse_backsteppingTransform k ϑ hD hu hx]
  have hinv_eq : predictorStateNormSq D ϑ u (u D) =
      predictorStateNormSq D ϑ (backsteppingInverse k ϑ w) (backsteppingInverse k ϑ w D) := by
    rw [predictorStateNormSq_def, predictorStateNormSq_def,
      backsteppingInverse_backsteppingTransform k ϑ hD hu ⟨hD, le_rfl⟩, hint_eq]
  have hle := predictorStateNormSq_backsteppingInverse_le k ϑ hD hw_cont
  rw [← hinv_eq] at hle
  let M : ℝ := 3 + 3 * k ^ 2 * (1 + D) ^ 2 * Real.exp (2 * |k| * D)
  have hM : 0 < M := by positivity
  exact ((mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]))

end NormEquivalence

end ODE
