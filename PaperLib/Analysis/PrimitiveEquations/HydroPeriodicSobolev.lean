module

public import PaperLib.Analysis.PrimitiveEquations.HydroPeriodicAlgebra

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic Classical Differentiation, Periodic IBP, and Sobolev / Anisotropic Product Bounds

This module provides the spatial calculus and Sobolev inequalities on the fundamental periodic box
`periodicBox L₁ L₂ h = (0, L₁) × (0, L₂) × (-h, h)` required for the Cao–Titi global a priori
estimates and the Li–Titi hydrostatic limit:

* Elementary measure-theoretic Cauchy–Schwarz and Hölder-free polynomial integral inequalities.
* Iterated Fubini decompositions on `periodicRect L₁ L₂` and `periodicBox L₁ L₂ h` in all
  coordinate orders, plus continuity of parametric interval integrals.
* Classical `C¹` axis differentiation of `fourierEval`, matching `weakPartialDeriv` almost
  everywhere, together with classical `C¹` and `H¹` periodic integration by parts.
* 1D FTC sup-norm inequality, 2D anisotropic product lemma, differentiation under vertical
  integrals, and vertical-slice `L² × L²`, `L² × L⁶`, and 2D × `L⁶` anisotropic product bounds.
* 3D Loomis–Whitney `H¹ ↪ L⁶`, `H¹ ↪ L⁴`, and Hölder-free trilinear inequalities on `C¹` functions.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### 1. Elementary integral Cauchy–Schwarz and polynomial inequalities -/

section IntegralCauchySchwarz

/-- Cauchy–Schwarz inequality for real integrals via the quadratic discriminant. -/
theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, g x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hrew : (fun x ↦ (t * f x + g x) ^ 2) =
        fun x ↦ (t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x)) + g x ^ 2 := by
      ext x; ring
    have h12 : Integrable (fun x ↦ t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x)) μ :=
      (hf.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hrew, integral_add h12 hg, integral_add (hf.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hB
      have hval := hquad (-(C + 1) / (2 * B))
      rw [← hA0, mul_zero, zero_add] at hval
      have hsimp : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hB]
      linarith
    rw [hB0, ← hA0]; norm_num
  · have hval := hquad (-B / A)
    have hsimp : (-B / A) ^ 2 * A + 2 * (-B / A) * B = -(B ^ 2 / A) := by
      field_simp [hApos.ne']; ring
    rw [hsimp] at hval
    have hdiv : B ^ 2 / A ≤ C := by linarith
    have hmul := (div_le_iff₀ hApos).mp hdiv
    linarith

/-- Square-root form of integral Cauchy–Schwarz. -/
theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hA : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq := sq_integral_mul_le hf hg hfg
  rw [← Real.sqrt_mul hA]
  exact le_trans (le_abs_self _) (by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)

/-- Hölder-free `L² × L⁶` interpolation for `∫ f⁴`: `(∫ f⁴)² ≤ (∫ f²) (∫ f⁶)`. -/
theorem sq_integral_pow_four_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h2 : Integrable (fun x ↦ f x ^ 2) μ) (h4 : Integrable (fun x ↦ f x ^ 4) μ)
    (h6 : Integrable (fun x ↦ f x ^ 6) μ) :
    (∫ x, f x ^ 4 ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, f x ^ 6 ∂μ) := by
  have h1 : (fun x ↦ f x ^ 4) = fun x ↦ f x * f x ^ 3 := by ext x; ring
  have h2' : (fun x ↦ (f x ^ 3) ^ 2) = fun x ↦ f x ^ 6 := by ext x; ring
  rw [h1, ← h2']
  exact sq_integral_mul_le h2 (h2'.symm ▸ h6) (h1 ▸ h4)

/-- Hölder-free `L² × L⁶` interpolation for `∫ |f|³`: `(∫ |f|³)⁴ ≤ (∫ f²)³ (∫ f⁶)`. -/
theorem pow_four_integral_cube_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h2 : Integrable (fun x ↦ f x ^ 2) μ) (h3 : Integrable (fun x ↦ |f x| ^ 3) μ)
    (h4 : Integrable (fun x ↦ f x ^ 4) μ) (h6 : Integrable (fun x ↦ f x ^ 6) μ) :
    (∫ x, |f x| ^ 3 ∂μ) ^ 4 ≤ (∫ x, f x ^ 2 ∂μ) ^ 3 * (∫ x, f x ^ 6 ∂μ) := by
  have hA : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ ∫ x, f x ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hC : 0 ≤ ∫ x, |f x| ^ 3 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hcs1 : (∫ x, |f x| ^ 3 ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, f x ^ 4 ∂μ) := by
    have hr1 : (fun x ↦ |f x| ^ 3) = fun x ↦ |f x| * f x ^ 2 := by
      ext x; rw [pow_succ, sq_abs]; ring
    have hr2 : (fun x ↦ |f x| ^ 2) = fun x ↦ f x ^ 2 := by ext x; exact sq_abs _
    have hr3 : (fun x ↦ (f x ^ 2) ^ 2) = fun x ↦ f x ^ 4 := by ext x; ring
    rw [hr1, ← hr2, ← hr3]
    exact sq_integral_mul_le (hr2.symm ▸ h2) (hr3.symm ▸ h4) (hr1 ▸ h3)
  have hcs2 := sq_integral_pow_four_le h2 h4 h6
  calc (∫ x, |f x| ^ 3 ∂μ) ^ 4
      = ((∫ x, |f x| ^ 3 ∂μ) ^ 2) ^ 2 := by ring
    _ ≤ ((∫ x, f x ^ 2 ∂μ) * (∫ x, f x ^ 4 ∂μ)) ^ 2 := by gcongr
    _ = (∫ x, f x ^ 2 ∂μ) ^ 2 * (∫ x, f x ^ 4 ∂μ) ^ 2 := by ring
    _ ≤ (∫ x, f x ^ 2 ∂μ) ^ 2 * ((∫ x, f x ^ 2 ∂μ) * (∫ x, f x ^ 6 ∂μ)) := by gcongr
    _ = (∫ x, f x ^ 2 ∂μ) ^ 3 * (∫ x, f x ^ 6 ∂μ) := by ring

/-- Hölder-free `L³ × L^{3/2}` bound via two Cauchy–Schwarz steps:
`(∫ f² g²)³ ≤ (∫ f⁶) (∫ |g|³)²`. -/
theorem cube_integral_sq_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf6 : Integrable (fun x ↦ f x ^ 6) μ) (hg3 : Integrable (fun x ↦ |g x| ^ 3) μ)
    (hfg2 : Integrable (fun x ↦ f x ^ 2 * g x ^ 2) μ)
    (hf4g : Integrable (fun x ↦ f x ^ 4 * |g x|) μ) :
    (∫ x, f x ^ 2 * g x ^ 2 ∂μ) ^ 3 ≤
      (∫ x, f x ^ 6 ∂μ) * (∫ x, |g x| ^ 3 ∂μ) ^ 2 := by
  set A := ∫ x, f x ^ 2 * g x ^ 2 ∂μ
  set B := ∫ x, f x ^ 4 * |g x| ∂μ
  set C := ∫ x, f x ^ 6 ∂μ
  set D := ∫ x, |g x| ^ 3 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ by positivity
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ by positivity
  have hD : 0 ≤ D := integral_nonneg fun _ ↦ by positivity
  have hcs1 : A ^ 2 ≤ B * D := by
    have hr1 : (fun x ↦ f x ^ 2 * g x ^ 2) =
        fun x ↦ (f x ^ 2 * Real.sqrt |g x|) * (|g x| * Real.sqrt |g x|) := by
      ext x
      have hsq : Real.sqrt |g x| * Real.sqrt |g x| = |g x| :=
        Real.mul_self_sqrt (abs_nonneg _)
      calc f x ^ 2 * g x ^ 2 = f x ^ 2 * (|g x| * |g x|) := by rw [← sq, sq_abs]
        _ = f x ^ 2 * (|g x| * (Real.sqrt |g x| * Real.sqrt |g x|)) := by rw [hsq]
        _ = (f x ^ 2 * Real.sqrt |g x|) * (|g x| * Real.sqrt |g x|) := by ring
    have hr2 : (fun x ↦ (f x ^ 2 * Real.sqrt |g x|) ^ 2) = fun x ↦ f x ^ 4 * |g x| := by
      ext x; rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    have hr3 : (fun x ↦ (|g x| * Real.sqrt |g x|) ^ 2) = fun x ↦ |g x| ^ 3 := by
      ext x; rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    dsimp only [A, B, D]
    rw [hr1, ← hr2, ← hr3]
    exact sq_integral_mul_le (hr2.symm ▸ hf4g) (hr3.symm ▸ hg3) (hr1 ▸ hfg2)
  have hcs2 : B ^ 2 ≤ C * A := by
    have hr1 : (fun x ↦ f x ^ 4 * |g x|) = fun x ↦ f x ^ 3 * (f x * |g x|) := by
      ext x; ring
    have hr2 : (fun x ↦ (f x ^ 3) ^ 2) = fun x ↦ f x ^ 6 := by ext x; ring
    have hr3 : (fun x ↦ (f x * |g x|) ^ 2) = fun x ↦ f x ^ 2 * g x ^ 2 := by
      ext x; rw [mul_pow, sq_abs]
    dsimp only [A, B, C]
    rw [hr1, ← hr2, ← hr3]
    exact sq_integral_mul_le (hr2.symm ▸ hf6) (hr3.symm ▸ hfg2) (hr1 ▸ hf4g)
  have h4 : A ^ 4 ≤ C * A * D ^ 2 := by
    calc A ^ 4 = (A ^ 2) ^ 2 := by ring
      _ ≤ (B * D) ^ 2 := by gcongr
      _ = B ^ 2 * D ^ 2 := by ring
      _ ≤ (C * A) * D ^ 2 := by gcongr
      _ = C * A * D ^ 2 := by ring
  rcases hA.eq_or_lt with hA0 | hApos
  · have hC : 0 ≤ C := integral_nonneg fun _ ↦ Even.pow_nonneg (by decide) _
    rw [← hA0, zero_pow (by norm_num : 3 ≠ 0)]
    exact mul_nonneg hC (sq_nonneg D)
  · nlinarith [show A * A ^ 3 ≤ A * (C * D ^ 2) by linarith]

/-- Elementary polynomial Young inequality: `x¹² ≤ a³ b⁹ → x ≤ (a + 3 b) / 4` for nonnegative
reals, avoiding fractional powers. -/
theorem young_three_nine {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ^ 12 ≤ a ^ 3 * b ^ 9) : x ≤ (a + 3 * b) / 4 := by
  have h4 : a * b ^ 3 ≤ ((a + 3 * b) / 4) ^ 4 := by
    have hdiff : ((a + 3 * b) / 4) ^ 4 - a * b ^ 3 =
        (a - b) ^ 2 * ((a + 7 * b) ^ 2 + 32 * b ^ 2) / 256 := by ring
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + 7 * b), sq_nonneg b]
  have h12 : x ^ 12 ≤ ((a + 3 * b) / 4) ^ 12 := by
    calc x ^ 12 ≤ a ^ 3 * b ^ 9 := h
      _ = (a * b ^ 3) ^ 3 := by ring
      _ ≤ (((a + 3 * b) / 4) ^ 4) ^ 3 := by gcongr
      _ = ((a + 3 * b) / 4) ^ 12 := by ring
  by_contra hlt
  push Not at hlt
  have hgt : ((a + 3 * b) / 4) ^ 12 < x ^ 12 :=
    pow_lt_pow_left₀ hlt (by linarith) (by norm_num)
  linarith

/-- Chebyshev integral inequality on an interval `(a, b)`:
`(∫ f²) (∫ f⁴) ≤ (b - a) (∫ f⁶)`. -/
theorem integral_Ioo_sq_mul_pow_four_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    (∫ z in Ioo a b, f z ^ 2) * (∫ z in Ioo a b, f z ^ 4) ≤
      (b - a) * ∫ z in Ioo a b, f z ^ 6 := by
  let μz : Measure ℝ := volume.restrict (Ioo a b)
  have hlen : (μz Set.univ).toReal = b - a := by
    simp [μz, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hpow : ∀ n : ℕ, Integrable (fun z ↦ f z ^ n) μz := fun n ↦
    (hf.pow n).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μz :=
    continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  let K : ℝ × ℝ → ℝ := fun p ↦ (f p.1 ^ 2 - f p.2 ^ 2) ^ 2 * (f p.1 ^ 2 + f p.2 ^ 2)
  have hK_exp : K = fun p ↦
      (f p.1 ^ 6 * 1 - f p.1 ^ 4 * f p.2 ^ 2) + (1 * f p.2 ^ 6 - f p.1 ^ 2 * f p.2 ^ 4) := by
    ext p; dsimp only [K]; ring
  have hnn : 0 ≤ ∫ p, K p ∂(μz.prod μz) :=
    integral_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hiA : Integrable (fun p : ℝ × ℝ ↦ f p.1 ^ 6 * 1) (μz.prod μz) := (hpow 6).mul_prod h1
  have hiB : Integrable (fun p : ℝ × ℝ ↦ f p.1 ^ 4 * f p.2 ^ 2) (μz.prod μz) :=
    (hpow 4).mul_prod (hpow 2)
  have hiC : Integrable (fun p : ℝ × ℝ ↦ 1 * f p.2 ^ 6) (μz.prod μz) := h1.mul_prod (hpow 6)
  have hiD : Integrable (fun p : ℝ × ℝ ↦ f p.1 ^ 2 * f p.2 ^ 4) (μz.prod μz) :=
    (hpow 2).mul_prod (hpow 4)
  have heq : ∫ p, K p ∂(μz.prod μz) =
      (∫ p, f p.1 ^ 6 * 1 ∂(μz.prod μz)) - (∫ p, f p.1 ^ 4 * f p.2 ^ 2 ∂(μz.prod μz)) +
      ((∫ p, 1 * f p.2 ^ 6 ∂(μz.prod μz)) - (∫ p, f p.1 ^ 2 * f p.2 ^ 4 ∂(μz.prod μz))) := by
    have hiAB : Integrable (fun p : ℝ × ℝ ↦ f p.1 ^ 6 * 1 - f p.1 ^ 4 * f p.2 ^ 2)
        (μz.prod μz) := hiA.sub hiB
    have hiCD : Integrable (fun p : ℝ × ℝ ↦ 1 * f p.2 ^ 6 - f p.1 ^ 2 * f p.2 ^ 4)
        (μz.prod μz) := hiC.sub hiD
    rw [hK_exp]
    dsimp only
    rw [integral_add hiAB hiCD, integral_sub hiA hiB, integral_sub hiC hiD]
  rw [heq,
    integral_prod_mul (f := fun z ↦ f z ^ 6) (g := fun _ ↦ (1 : ℝ)),
    integral_prod_mul (f := fun z ↦ f z ^ 4) (g := fun z ↦ f z ^ 2),
    integral_prod_mul (f := fun _ ↦ (1 : ℝ)) (g := fun z ↦ f z ^ 6),
    integral_prod_mul (f := fun z ↦ f z ^ 2) (g := fun z ↦ f z ^ 4),
    integral_const, Measure.real, hlen, smul_eq_mul, mul_one] at hnn
  linarith

end IntegralCauchySchwarz

/-! ### 2. Coordinate Fubini and parametric integral continuity -/

section CoordinateFubini

private def rectHomeomorph : (ℝ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.1, p.2]
  invFun y := (y 0, y 1)
  left_inv _ := rfl
  right_inv y := by ext i; fin_cases i <;> rfl
  continuous_toFun := (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).comp <| continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  continuous_invFun := Continuous.prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)

private def rectMeasurableEquiv : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  rectHomeomorph.toMeasurableEquiv

private lemma rectMeasurableEquiv_apply (p : ℝ × ℝ) :
    rectMeasurableEquiv p = WithLp.toLp 2 ![p.1, p.2] := rfl

private def rectLpLIE : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    { toFun := fun p ↦ WithLp.toLp 2 ![p.ofLp.1, p.ofLp.2]
      invFun := fun y ↦ WithLp.toLp 2 (y 0, y 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun p ↦ (WithLp.equiv 2 _).injective rfl
      right_inv := fun y ↦ by ext i; fin_cases i <;> rfl }
  norm_map' := fun p ↦ by
    have hsq : ‖(WithLp.toLp 2 ![p.ofLp.1, p.ofLp.2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two, WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma measurePreserving_rectMeasurableEquiv :
    MeasurePreserving rectMeasurableEquiv (volume.prod volume) volume := by
  rw [← Measure.volume_eq_prod]
  have heq : (rectMeasurableEquiv : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) =
      rectLpLIE ∘ WithLp.toLp 2 := rfl
  rw [heq]
  exact rectLpLIE.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ ℝ)

private lemma preimage_rectMeasurableEquiv_periodicRect (L₁ L₂ : ℝ) :
    rectMeasurableEquiv ⁻¹' periodicRect L₁ L₂ = Ioo 0 L₁ ×ˢ Ioo 0 L₂ := by
  ext ⟨x₀, x₁⟩
  simp [rectMeasurableEquiv_apply, mem_periodicRect, mem_prod, mem_Ioo]

private def box012Homeomorph : (ℝ × (ℝ × ℝ)) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, (x 1, x 2))
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp <| continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  continuous_invFun := Continuous.prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)
    (Continuous.prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))

private def box012Equiv : (ℝ × (ℝ × ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  box012Homeomorph.toMeasurableEquiv

private lemma box012Equiv_apply (p : ℝ × (ℝ × ℝ)) :
    box012Equiv p = WithLp.toLp 2 ![p.1, p.2.1, p.2.2] := rfl

private def box012LpLIE :
    WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := fun p ↦ WithLp.toLp 2 ![p.ofLp.1, p.ofLp.2.ofLp.1, p.ofLp.2.ofLp.2]
      invFun := fun x ↦ WithLp.toLp 2 (x 0, WithLp.toLp 2 (x 1, x 2))
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun p ↦ (WithLp.equiv 2 _).injective
        (Prod.ext rfl ((WithLp.equiv 2 _).injective rfl))
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
  norm_map' := fun p ↦ by
    have hsq : ‖(WithLp.toLp 2 ![p.ofLp.1, p.ofLp.2.ofLp.1, p.ofLp.2.ofLp.2] :
        EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_three, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs, add_assoc]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma measurePreserving_box012Equiv :
    MeasurePreserving box012Equiv (volume.prod (volume.prod volume)) volume := by
  have hid : MeasurePreserving (id : ℝ → ℝ) volume volume := MeasurePreserving.id _
  have hlp : MeasurePreserving (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ))
      (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact WithLp.volume_preserving_toLp ℝ ℝ
  have h1 : MeasurePreserving (Prod.map id (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)))
      (volume.prod (volume.prod volume)) (volume.prod volume) := hid.prod hlp
  have h2 : MeasurePreserving
      (WithLp.toLp 2 : ℝ × WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)))
      (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact WithLp.volume_preserving_toLp ℝ (WithLp 2 (ℝ × ℝ))
  have heq : (box012Equiv : ℝ × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)) =
      box012LpLIE ∘ WithLp.toLp 2 ∘ Prod.map id (WithLp.toLp 2) := rfl
  rw [heq]
  exact box012LpLIE.measurePreserving.comp (h2.comp h1)

private def coordCycleLIE : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 2, x 0, x 1]
      invFun := fun x ↦ WithLp.toLp 2 ![x 1, x 2, x 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
  norm_map' := fun x ↦ by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    congr 1; simp; ring

private def coordSwap12LIE : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 2, x 1]
      invFun := fun x ↦ WithLp.toLp 2 ![x 0, x 2, x 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
  norm_map' := fun x ↦ by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    congr 1; simp; ring

private lemma setIntegral_piBox_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I₀ I₁ I₂ : Set ℝ} {f : EuclideanSpace ℝ (Fin 3) → E}
    (hf : IntegrableOn f {x | x 0 ∈ I₀ ∧ x 1 ∈ I₁ ∧ x 2 ∈ I₂} volume) :
    ∫ x in {x | x 0 ∈ I₀ ∧ x 1 ∈ I₁ ∧ x 2 ∈ I₂}, f x =
      ∫ x₀ in I₀, ∫ x₁ in I₁, ∫ x₂ in I₂, f (WithLp.toLp 2 ![x₀, x₁, x₂]) := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 0 ∈ I₀ ∧ x 1 ∈ I₁ ∧ x 2 ∈ I₂}
  have hpre : box012Equiv ⁻¹' S = I₀ ×ˢ (I₁ ×ˢ I₂) := by
    ext ⟨x₀, x₁, x₂⟩
    simp [S, box012Equiv_apply, mem_prod]
  let μ₀ := volume.restrict I₀
  let μ₁ := volume.restrict I₁
  let μ₂ := volume.restrict I₂
  have hmp : MeasurePreserving box012Equiv (μ₀.prod (μ₁.prod μ₂)) (volume.restrict S) := by
    rw [Measure.prod_restrict, Measure.prod_restrict, ← hpre]
    exact measurePreserving_box012Equiv.restrict_preimage_emb box012Equiv.measurableEmbedding S
  have hcomp : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ f (box012Equiv p)) (μ₀.prod (μ₁.prod μ₂)) :=
    (hmp.integrable_comp_emb box012Equiv.measurableEmbedding).mpr hf
  rw [← hmp.integral_comp box012Equiv.measurableEmbedding f, integral_prod _ hcomp]
  refine integral_congr_ae ?_
  filter_upwards [hcomp.prod_right_ae] with x₀ hx₀
  exact integral_prod (fun q : ℝ × ℝ ↦ f (box012Equiv (x₀, q))) hx₀

/-- Every continuous function on `ℝ²` is integrable on `periodicRect L₁ L₂`. -/
theorem integrableOn_periodicRect_of_continuous {E : Type*} [NormedAddCommGroup E]
    {L₁ L₂ : ℝ} {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Continuous f) :
    IntegrableOn f (periodicRect L₁ L₂) volume :=
  (hf.continuousOn.integrableOn_compact
    (isBounded_periodicRect L₁ L₂).isCompact_closure).mono_set subset_closure

/-- Every continuous function on `ℝ³` is integrable on `periodicBox L₁ L₂ h`. -/
theorem integrableOn_periodicBox_of_continuous {E : Type*} [NormedAddCommGroup E]
    {L₁ L₂ h : ℝ} {f : EuclideanSpace ℝ (Fin 3) → E} (hf : Continuous f) :
    IntegrableOn f (periodicBox L₁ L₂ h) volume :=
  (hf.continuousOn.integrableOn_compact
    (isBounded_periodicBox L₁ L₂ h).isCompact_closure).mono_set subset_closure

/-- Continuity of a parametric interval integral `x ↦ ∫ t in Ioo a b, F (x, t)` for any continuous
function `F` on a proper metric space times `ℝ`. -/
theorem continuous_setIntegral_Ioo_param {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {a b : ℝ} {F : X × ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun x ↦ ∫ t in Ioo a b, F (x, t)) := by
  by_cases hab : a < b
  · have hrew : (fun x ↦ ∫ t in Ioo a b, F (x, t)) = fun x ↦ ∫ t in a..b, F (x, t) := by
      ext x
      rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hrew, continuous_iff_continuousAt]
    intro x₀
    have hK : IsCompact (closedBall x₀ 1 ×ˢ Icc a b) :=
      (isCompact_closedBall x₀ 1).prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ B)
      ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun x ↦
        (hF.comp (Continuous.prodMk_right x)).aestronglyMeasurable
    · refine Filter.mem_of_superset (ball_mem_nhds x₀ zero_lt_one) fun x hx ↦
        ae_of_all _ fun t ht ↦ ?_
      rw [uIoc_of_le hab.le] at ht
      exact hB (x, t) ⟨mem_closedBall.mpr (mem_ball.mp hx).le, ⟨ht.1.le, ht.2⟩⟩
    · exact ae_of_all _ fun t _ ↦
        (hF.comp (Continuous.prodMk_left t)).continuousAt
  · have hemp : Ioo a b = ∅ := Ioo_eq_empty hab
    simp [hemp, continuous_const]

/-- Iterated Fubini decomposition of a set integral on `periodicRect L₁ L₂` (`x₀` outer, `x₁`
inner). -/
theorem setIntegral_periodicRect_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ : ℝ} {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : IntegrableOn f (periodicRect L₁ L₂) volume) :
    ∫ y in periodicRect L₁ L₂, f y =
      ∫ x₀ in Ioo 0 L₁, ∫ x₁ in Ioo 0 L₂, f (WithLp.toLp 2 ![x₀, x₁]) := by
  have hmp : MeasurePreserving rectMeasurableEquiv
      ((volume.restrict (Ioo 0 L₁)).prod (volume.restrict (Ioo 0 L₂)))
      (volume.restrict (periodicRect L₁ L₂)) := by
    rw [Measure.prod_restrict, ← preimage_rectMeasurableEquiv_periodicRect]
    exact measurePreserving_rectMeasurableEquiv.restrict_preimage_emb
      rectMeasurableEquiv.measurableEmbedding _
  have hcomp : Integrable (fun p : ℝ × ℝ ↦ f (rectMeasurableEquiv p))
      ((volume.restrict (Ioo 0 L₁)).prod (volume.restrict (Ioo 0 L₂))) :=
    (hmp.integrable_comp_emb rectMeasurableEquiv.measurableEmbedding).mpr hf
  rw [← hmp.integral_comp rectMeasurableEquiv.measurableEmbedding f, integral_prod _ hcomp]
  rfl

/-- Swapped iterated Fubini decomposition of a set integral on `periodicRect L₁ L₂` (`x₁` outer,
`x₀` inner). -/
theorem setIntegral_periodicRect_eq_iterated_swap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L₁ L₂ : ℝ} {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : IntegrableOn f (periodicRect L₁ L₂) volume) :
    ∫ y in periodicRect L₁ L₂, f y =
      ∫ x₁ in Ioo 0 L₂, ∫ x₀ in Ioo 0 L₁, f (WithLp.toLp 2 ![x₀, x₁]) := by
  have hmp : MeasurePreserving rectMeasurableEquiv
      ((volume.restrict (Ioo 0 L₁)).prod (volume.restrict (Ioo 0 L₂)))
      (volume.restrict (periodicRect L₁ L₂)) := by
    rw [Measure.prod_restrict, ← preimage_rectMeasurableEquiv_periodicRect]
    exact measurePreserving_rectMeasurableEquiv.restrict_preimage_emb
      rectMeasurableEquiv.measurableEmbedding _
  have hcomp : Integrable (fun p : ℝ × ℝ ↦ f (rectMeasurableEquiv p))
      ((volume.restrict (Ioo 0 L₁)).prod (volume.restrict (Ioo 0 L₂))) :=
    (hmp.integrable_comp_emb rectMeasurableEquiv.measurableEmbedding).mpr hf
  rw [← hmp.integral_comp rectMeasurableEquiv.measurableEmbedding f, integral_prod_symm _ hcomp]
  rfl

/-- Iterated 3D Fubini decomposition on `periodicBox L₁ L₂ h` with order `(x₀, x₁, z)`. -/
theorem setIntegral_periodicBox_eq_iterated_012 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L₁ L₂ h : ℝ} {f : EuclideanSpace ℝ (Fin 3) → E}
    (hf : IntegrableOn f (periodicBox L₁ L₂ h) volume) :
    ∫ x in periodicBox L₁ L₂ h, f x =
      ∫ x₀ in Ioo 0 L₁, ∫ x₁ in Ioo 0 L₂, ∫ z in Ioo (-h) h, f (WithLp.toLp 2 ![x₀, x₁, z]) := by
  have hset : periodicBox L₁ L₂ h =
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ∈ Ioo 0 L₁ ∧ x 1 ∈ Ioo 0 L₂ ∧ x 2 ∈ Ioo (-h) h} := by
    ext x; simp [mem_periodicBox, mem_Ioo, and_assoc]
  rw [hset] at hf ⊢
  exact setIntegral_piBox_eq_iterated hf

/-- Iterated 3D Fubini decomposition on `periodicBox L₁ L₂ h` with order `(x₁, z, x₀)` (inner
integral along `x₀`). -/
theorem setIntegral_periodicBox_eq_iterated_120 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L₁ L₂ h : ℝ} {f : EuclideanSpace ℝ (Fin 3) → E}
    (hf : IntegrableOn f (periodicBox L₁ L₂ h) volume) :
    ∫ x in periodicBox L₁ L₂ h, f x =
      ∫ x₁ in Ioo 0 L₂, ∫ z in Ioo (-h) h, ∫ x₀ in Ioo 0 L₁, f (WithLp.toLp 2 ![x₀, x₁, z]) := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | x 0 ∈ Ioo 0 L₂ ∧ x 1 ∈ Ioo (-h) h ∧ x 2 ∈ Ioo 0 L₁}
  have hpre : coordCycleLIE ⁻¹' periodicBox L₁ L₂ h = S := by
    ext x
    simp [S, coordCycleLIE, mem_periodicBox, mem_Ioo]
    tauto
  have hmp : MeasurePreserving coordCycleLIE (volume.restrict S)
      (volume.restrict (periodicBox L₁ L₂ h)) := by
    rw [← hpre]
    exact coordCycleLIE.measurePreserving.restrict_preimage_emb
      coordCycleLIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding _
  have hcomp : IntegrableOn (fun x ↦ f (coordCycleLIE x)) S volume :=
    (hmp.integrable_comp_emb
      coordCycleLIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hf
  rw [← hmp.integral_comp coordCycleLIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding f,
    setIntegral_piBox_eq_iterated hcomp]
  rfl

/-- Iterated 3D Fubini decomposition on `periodicBox L₁ L₂ h` with order `(x₀, z, x₁)` (inner
integral along `x₁`). -/
theorem setIntegral_periodicBox_eq_iterated_021 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L₁ L₂ h : ℝ} {f : EuclideanSpace ℝ (Fin 3) → E}
    (hf : IntegrableOn f (periodicBox L₁ L₂ h) volume) :
    ∫ x in periodicBox L₁ L₂ h, f x =
      ∫ x₀ in Ioo 0 L₁, ∫ z in Ioo (-h) h, ∫ x₁ in Ioo 0 L₂, f (WithLp.toLp 2 ![x₀, x₁, z]) := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | x 0 ∈ Ioo 0 L₁ ∧ x 1 ∈ Ioo (-h) h ∧ x 2 ∈ Ioo 0 L₂}
  have hpre : coordSwap12LIE ⁻¹' periodicBox L₁ L₂ h = S := by
    ext x
    simp [S, coordSwap12LIE, mem_periodicBox, mem_Ioo]
    tauto
  have hmp : MeasurePreserving coordSwap12LIE (volume.restrict S)
      (volume.restrict (periodicBox L₁ L₂ h)) := by
    rw [← hpre]
    exact coordSwap12LIE.measurePreserving.restrict_preimage_emb
      coordSwap12LIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding _
  have hcomp : IntegrableOn (fun x ↦ f (coordSwap12LIE x)) S volume :=
    (hmp.integrable_comp_emb
      coordSwap12LIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hf
  rw [← hmp.integral_comp coordSwap12LIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding f,
    setIntegral_piBox_eq_iterated hcomp]
  rfl

end CoordinateFubini

/-! ### 3. Classical axis differentiation of `fourierEval` and periodic IBP -/

section ClassicalPeriodicIBP

/-- Replace the `j`-th coordinate of `x : EuclideanSpace ℝ (Fin 3)` by `t : ℝ`. -/
def replaceCoord (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  x + (t - x j) • EuclideanSpace.single j (1 : ℝ)

theorem replaceCoord_def (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (t : ℝ) :
    replaceCoord x j t = x + (t - x j) • EuclideanSpace.single j (1 : ℝ) := rfl

theorem replaceCoord_self (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    replaceCoord x j (x j) = x := by
  simp [replaceCoord]

theorem replaceCoord_zero_vec (x₁ z t : ℝ) :
    replaceCoord (WithLp.toLp 2 ![0, x₁, z]) 0 t = WithLp.toLp 2 ![t, x₁, z] := by
  ext i; fin_cases i <;> simp [replaceCoord]

theorem replaceCoord_one_vec (x₀ z t : ℝ) :
    replaceCoord (WithLp.toLp 2 ![x₀, 0, z]) 1 t = WithLp.toLp 2 ![x₀, t, z] := by
  ext i; fin_cases i <;> simp [replaceCoord]

theorem replaceCoord_two_vec (x₀ x₁ t : ℝ) :
    replaceCoord (WithLp.toLp 2 ![x₀, x₁, 0]) 2 t = WithLp.toLp 2 ![x₀, x₁, t] := by
  ext i; fin_cases i <;> simp [replaceCoord]

theorem hasDerivAt_replaceCoord (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (t : ℝ) :
    HasDerivAt (replaceCoord x j) (EuclideanSpace.single j (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - x j) 1 t := (hasDerivAt_id t).sub_const (x j)
  have h2 := h1.smul_const (EuclideanSpace.single j (1 : ℝ))
  rw [one_smul] at h2
  exact h2.const_add x

/-- Fourier derivative coefficient `(∂_j a)_k = i ξ_j(k) a_k`. -/
def fourierDerivCoeff (L₁ L₂ h : ℝ) (j : Fin 3) (a : Mode3 → ℂ) (k : Mode3) : ℂ :=
  Complex.I * (modeFreq L₁ L₂ h k j : ℂ) * a k

theorem fourierDerivCoeff_def (L₁ L₂ h : ℝ) (j : Fin 3) (a : Mode3 → ℂ) (k : Mode3) :
    fourierDerivCoeff L₁ L₂ h j a k = Complex.I * (modeFreq L₁ L₂ h k j : ℂ) * a k := rfl

theorem fourierDerivCoeff_herm {L₁ L₂ h : ℝ} (j : Fin 3) {a : Mode3 → ℂ}
    (ha : ∀ k, a (-k) = starRingEnd ℂ (a k)) (k : Mode3) :
    fourierDerivCoeff L₁ L₂ h j a (-k) = starRingEnd ℂ (fourierDerivCoeff L₁ L₂ h j a k) := by
  simp only [fourierDerivCoeff, modeFreq_neg, ha, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg]
  ring

theorem norm_fourierDerivCoeff {L₁ L₂ h : ℝ} (j : Fin 3) (a : Mode3 → ℂ) (k : Mode3) :
    ‖fourierDerivCoeff L₁ L₂ h j a k‖ = |modeFreq L₁ L₂ h k j| * ‖a k‖ := by
  simp [fourierDerivCoeff, Complex.norm_real]

theorem summable_modeWeight_fourierDerivCoeff {L₁ L₂ h : ℝ} {s : ℕ} (j : Fin 3) {a : Mode3 → ℂ}
    (ha : Summable (fun k ↦ modeWeight L₁ L₂ h (s + 1) k * ‖a k‖ ^ 2)) :
    Summable (fun k ↦ modeWeight L₁ L₂ h s k * ‖fourierDerivCoeff L₁ L₂ h j a k‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos s k).le (sq_nonneg _))
    (fun k ↦ ?_) ha
  rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
  have hfreq : modeFreq L₁ L₂ h k j ^ 2 ≤ 1 + modeFreqSq L₁ L₂ h k := by
    have hle : modeFreq L₁ L₂ h k j ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
      rw [modeFreqSq_def]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (modeFreq L₁ L₂ h k i)) (Finset.mem_univ j)
    linarith
  have hw : modeWeight L₁ L₂ h (s + 1) k =
      modeWeight L₁ L₂ h s k * (1 + modeFreqSq L₁ L₂ h k) := by
    rw [modeWeight_def, modeWeight_def, pow_succ]
  rw [hw]
  have hpos : 0 ≤ modeWeight L₁ L₂ h s k := (modeWeight_pos s k).le
  have ha2 : 0 ≤ ‖a k‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hfreq hpos]

theorem summable_norm_fourierDerivCoeff_of_h3 {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (j : Fin 3) {a : Mode3 → ℂ}
    (ha : Summable (fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a k‖ ^ 2)) :
    Summable (fun k ↦ ‖fourierDerivCoeff L₁ L₂ h j a k‖) :=
  summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
    (summable_modeWeight_fourierDerivCoeff (s := 2) j ha)

/-- Axis derivative of a single periodic mode `perMode L₁ L₂ h k`. -/
theorem hasDerivAt_perMode_axis {L₁ L₂ h : ℝ} (k : Mode3) (x : EuclideanSpace ℝ (Fin 3))
    (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s ↦ perMode L₁ L₂ h k (replaceCoord x j s))
      ((Complex.I * (modeFreq L₁ L₂ h k j : ℂ)) * perMode L₁ L₂ h k (replaceCoord x j t)) t := by
  have hf := (hasFDerivAt_perMode (L₁ := L₁) (L₂ := L₂) (h := h) k
    (replaceCoord x j t)).comp_hasDerivAt t (hasDerivAt_replaceCoord x j t)
  have hclm := lineDeriv_perMode (L₁ := L₁) (L₂ := L₂) (h := h) k (replaceCoord x j t) j
  rw [(hasFDerivAt_perMode (L₁ := L₁) (L₂ := L₂) (h := h) k (replaceCoord x j t)).fderiv] at hclm
  rw [hclm] at hf
  exact hf

/-- Term-by-term classical axis differentiation of `fourierEval L₁ L₂ h a`. -/
theorem hasDerivAt_fourierEval_axis {L₁ L₂ h : ℝ} (j : Fin 3) {a : Mode3 → ℂ}
    (ha : Summable (fun k ↦ ‖a k‖))
    (hda : Summable (fun k ↦ ‖fourierDerivCoeff L₁ L₂ h j a k‖))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ fourierEval L₁ L₂ h a (replaceCoord x j s))
      (fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h j a) (replaceCoord x j t)) t := by
  let g : Mode3 → ℝ → ℂ := fun k s ↦ a k * perMode L₁ L₂ h k (replaceCoord x j s)
  let g' : Mode3 → ℝ → ℂ :=
    fun k s ↦ fourierDerivCoeff L₁ L₂ h j a k * perMode L₁ L₂ h k (replaceCoord x j s)
  have hterm : ∀ k s, HasDerivAt (g k) (g' k s) s := fun k s ↦ by
    have h1 := (hasDerivAt_perMode_axis (L₁ := L₁) (L₂ := L₂) (h := h) k x j s).const_mul (a k)
    have heq : a k * ((Complex.I * (modeFreq L₁ L₂ h k j : ℂ)) *
        perMode L₁ L₂ h k (replaceCoord x j s)) = g' k s := by
      dsimp only [g', fourierDerivCoeff]; ring
    rwa [heq] at h1
  have hbound : ∀ k s, ‖g' k s‖ ≤ ‖fourierDerivCoeff L₁ L₂ h j a k‖ := fun k s ↦ by
    dsimp only [g']
    rw [norm_mul, norm_perMode, mul_one]
  have hg0 : Summable (fun k ↦ g k 0) := by
    refine Summable.of_norm ?_
    simpa only [g, norm_mul, norm_perMode, mul_one] using ha
  have htsum := hasDerivAt_tsum hda hterm hbound hg0 t
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t htsum
  simpa only [Function.comp_def, Complex.reCLM_apply, fourierEval_def, g, g'] using hre

/-- For any Hermitian `H³` Fourier series `a`, its term-by-term classical derivative
`fourierEval (fourierDerivCoeff j a)` agrees almost everywhere on `periodicBox L₁ L₂ h` with
`weakPartialDeriv (periodicBox L₁ L₂ h) j (fourierEval a)`. -/
theorem fourierEval_fourierDerivCoeff_ae_eq_weakPartialDeriv {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (j : Fin 3) {a : Mode3 → ℂ}
    (ha_herm : ∀ k, a (-k) = starRingEnd ℂ (a k))
    (ha_h3 : Summable (fun k ↦ modeWeight L₁ L₂ h 3 k * ‖a k‖ ^ 2)) :
    fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h j a)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
    weakPartialDeriv (periodicBox L₁ L₂ h) j (fourierEval L₁ L₂ h a) := by
  obtain ⟨hu_mem, _, hu_per, hu_fc⟩ :=
    fourierEval_props hL₁ hL₂ hh (s := 3) (by decide) ha_herm ha_h3
  have hb_herm := fourierDerivCoeff_herm (L₁ := L₁) (L₂ := L₂) (h := h) j ha_herm
  have hb_h2 := summable_modeWeight_fourierDerivCoeff (s := 2) j ha_h3
  obtain ⟨_, hv_cont, _, hv_fc⟩ :=
    fourierEval_props hL₁ hL₂ hh (s := 2) le_rfl hb_herm hb_h2
  have hv_lp : MemLp (fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h j a)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memLp_two_iff_integrable_sq hv_cont.aestronglyMeasurable).mpr
      (integrableOn_periodicBox_of_continuous (hv_cont.pow 2))
  have hw_mem : MemDomainHk (periodicBox L₁ L₂ h) 0
      (weakPartialDeriv (periodicBox L₁ L₂ h) j (fourierEval L₁ L₂ h a)) :=
    (hu_mem.1.mono (by decide : 1 ≤ 3)).weakPartialDeriv_mem j
  have hw_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) j (fourierEval L₁ L₂ h a)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp hw_mem
  refine ae_eq_of_perFourierCoeff_eq hL₁ hL₂ hh hv_lp hw_lp fun k ↦ ?_
  rw [hv_fc k, perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh
    (hu_mem.2.mono (by decide : 1 ≤ 3)) hu_per.isBoxPeriodicAE j k, hu_fc k]
  rfl

/-- Integral of a derivative over `(a, b)` vanishes when endpoint values agree. -/
theorem integral_Ioo_deriv_eq_zero_of_eq {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf' : ContinuousOn f' (Icc a b)) (hderiv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (heq : f a = f b) : ∫ t in Ioo a b, f' t = 0 := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t :=
    fun t ht ↦ hderiv t (by rwa [uIcc_of_le hab] at ht)
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf'.intervalIntegrable_of_Icc hab),
    heq, sub_self]

/-- Fundamental theorem of calculus on `periodicBox L₁ L₂ h`: the integral of a continuous
classical axis derivative of a periodic function vanishes. -/
theorem setIntegral_periodicBox_axisDeriv_eq_zero {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (j : Fin 3)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Continuous g)
    (hper : IsBoxPeriodic L₁ L₂ h f)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x j s)) (g (replaceCoord x j t)) t) :
    ∫ x in periodicBox L₁ L₂ h, g x = 0 := by
  have hg_int := integrableOn_periodicBox_of_continuous (L₁ := L₁) (L₂ := L₂) (h := h) hg
  have hrc : ∀ x j', Continuous (fun s : ℝ ↦ replaceCoord x j' s) := fun x j' ↦
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  fin_cases j
  · rw [setIntegral_periodicBox_eq_iterated_120 hg_int]
    have h0 : ∀ x₁ z, ∫ x₀ in Ioo 0 L₁, g (WithLp.toLp 2 ![x₀, x₁, z]) = 0 := fun x₁ z ↦ by
      have hrew : (fun x₀ ↦ g (WithLp.toLp 2 ![x₀, x₁, z])) =
          fun x₀ ↦ g (replaceCoord (WithLp.toLp 2 ![0, x₁, z]) 0 x₀) := by
        ext x₀; rw [replaceCoord_zero_vec]
      rw [hrew]
      refine integral_Ioo_deriv_eq_zero_of_eq hL₁.le (hg.comp (hrc _ 0)).continuousOn
        (fun t _ ↦ hderiv (WithLp.toLp 2 ![0, x₁, z]) t) ?_
      change f (replaceCoord (WithLp.toLp 2 ![0, x₁, z]) 0 0) =
        f (replaceCoord (WithLp.toLp 2 ![0, x₁, z]) 0 L₁)
      rw [replaceCoord_zero_vec, replaceCoord_zero_vec]
      have hshift : (WithLp.toLp 2 ![L₁, x₁, z] : EuclideanSpace ℝ (Fin 3)) =
          WithLp.toLp 2 ![0, x₁, z] + EuclideanSpace.single 0 L₁ := by
        ext i; fin_cases i <;> simp
      rw [hshift, hper.1]
    simp [h0]
  · rw [setIntegral_periodicBox_eq_iterated_021 hg_int]
    have h1 : ∀ x₀ z, ∫ x₁ in Ioo 0 L₂, g (WithLp.toLp 2 ![x₀, x₁, z]) = 0 := fun x₀ z ↦ by
      have hrew : (fun x₁ ↦ g (WithLp.toLp 2 ![x₀, x₁, z])) =
          fun x₁ ↦ g (replaceCoord (WithLp.toLp 2 ![x₀, 0, z]) 1 x₁) := by
        ext x₁; rw [replaceCoord_one_vec]
      rw [hrew]
      refine integral_Ioo_deriv_eq_zero_of_eq hL₂.le (hg.comp (hrc _ 1)).continuousOn
        (fun t _ ↦ hderiv (WithLp.toLp 2 ![x₀, 0, z]) t) ?_
      change f (replaceCoord (WithLp.toLp 2 ![x₀, 0, z]) 1 0) =
        f (replaceCoord (WithLp.toLp 2 ![x₀, 0, z]) 1 L₂)
      rw [replaceCoord_one_vec, replaceCoord_one_vec]
      have hshift : (WithLp.toLp 2 ![x₀, L₂, z] : EuclideanSpace ℝ (Fin 3)) =
          WithLp.toLp 2 ![x₀, 0, z] + EuclideanSpace.single 1 L₂ := by
        ext i; fin_cases i <;> simp
      rw [hshift, hper.2.1]
    simp [h1]
  · rw [setIntegral_periodicBox_eq_iterated_012 hg_int]
    have h2 : ∀ x₀ x₁, ∫ z in Ioo (-h) h, g (WithLp.toLp 2 ![x₀, x₁, z]) = 0 := fun x₀ x₁ ↦ by
      have hrew : (fun z ↦ g (WithLp.toLp 2 ![x₀, x₁, z])) =
          fun z ↦ g (replaceCoord (WithLp.toLp 2 ![x₀, x₁, 0]) 2 z) := by
        ext z; rw [replaceCoord_two_vec]
      rw [hrew]
      refine integral_Ioo_deriv_eq_zero_of_eq (by linarith) (hg.comp (hrc _ 2)).continuousOn
        (fun t _ ↦ hderiv (WithLp.toLp 2 ![x₀, x₁, 0]) t) ?_
      change f (replaceCoord (WithLp.toLp 2 ![x₀, x₁, 0]) 2 (-h)) =
        f (replaceCoord (WithLp.toLp 2 ![x₀, x₁, 0]) 2 h)
      rw [replaceCoord_two_vec, replaceCoord_two_vec]
      have hshift : (WithLp.toLp 2 ![x₀, x₁, h] : EuclideanSpace ℝ (Fin 3)) =
          WithLp.toLp 2 ![x₀, x₁, -h] + EuclideanSpace.single 2 (2 * h) := by
        ext i; fin_cases i <;> simp; ring
      rw [hshift, hper.2.2]
    simp [h2]

/-- Classical `C¹` periodic integration by parts on `periodicBox L₁ L₂ h`. -/
theorem setIntegral_periodicBox_axisDeriv_mul_eq_neg {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (j : Fin 3)
    {f f' g g' : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) (hf' : Continuous f') (hg : Continuous g) (hg' : Continuous g')
    (hf_per : IsBoxPeriodic L₁ L₂ h f) (hg_per : IsBoxPeriodic L₁ L₂ h g)
    (hfd : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x j s)) (f' (replaceCoord x j t)) t)
    (hgd : ∀ x t, HasDerivAt (fun s ↦ g (replaceCoord x j s)) (g' (replaceCoord x j t)) t) :
    ∫ x in periodicBox L₁ L₂ h, f' x * g x =
      -∫ x in periodicBox L₁ L₂ h, f x * g' x := by
  have hper_mul : IsBoxPeriodic L₁ L₂ h (fun x ↦ f x * g x) :=
    ⟨fun x ↦ by dsimp only; rw [hf_per.1, hg_per.1],
      fun x ↦ by dsimp only; rw [hf_per.2.1, hg_per.2.1],
      fun x ↦ by dsimp only; rw [hf_per.2.2, hg_per.2.2]⟩
  have hzero := setIntegral_periodicBox_axisDeriv_eq_zero hL₁ hL₂ hh j
    (f := fun x ↦ f x * g x) (g := fun x ↦ f' x * g x + f x * g' x)
    ((hf'.mul hg).add (hf.mul hg')) hper_mul fun x t ↦ (hfd x t).mul (hgd x t)
  have hint1 : IntegrableOn (fun x ↦ f' x * g x) (periodicBox L₁ L₂ h) volume :=
    integrableOn_periodicBox_of_continuous (hf'.mul hg)
  have hint2 : IntegrableOn (fun x ↦ f x * g' x) (periodicBox L₁ L₂ h) volume :=
    integrableOn_periodicBox_of_continuous (hf.mul hg')
  rw [integral_add hint1 hint2] at hzero
  linarith

/-- Weak `H¹` periodic integration by parts on `periodicBox L₁ L₂ h` via Parseval. -/
theorem setIntegral_periodicBox_weakPartialDeriv_mul_eq_neg {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (j : Fin 3)
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h 1 u) (hu_per : IsBoxPeriodicAE L₁ L₂ h u)
    (hv : MemPeriodicDomainHk L₁ L₂ h 1 v) (hv_per : IsBoxPeriodicAE L₁ L₂ h v) :
    ∫ x in periodicBox L₁ L₂ h, weakPartialDeriv (periodicBox L₁ L₂ h) j u x * v x =
      -∫ x in periodicBox L₁ L₂ h, u x * weakPartialDeriv (periodicBox L₁ L₂ h) j v x := by
  have hdu_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) j u) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hu.1.weakPartialDeriv_mem j)
  have hdv_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) j v) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hv.1.weakPartialDeriv_mem j)
  have hu_lp : MemLp u 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hu.1.mono (Nat.zero_le _))
  have hv_lp : MemLp v 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hv.1.mono (Nat.zero_le _))
  rw [setIntegral_mul_eq_tsum_perFourierCoeff hL₁ hL₂ hh hdu_lp hv_lp,
    setIntegral_mul_eq_tsum_perFourierCoeff hL₁ hL₂ hh hu_lp hdv_lp, ← mul_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hu.2 hu_per j k,
    perFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hv.2 hv_per j k]
  have hconj : starRingEnd ℂ
      (Complex.I * (modeFreq L₁ L₂ h k j : ℂ) * perFourierCoeff L₁ L₂ h u k) =
      -(Complex.I * (modeFreq L₁ L₂ h k j : ℂ) * starRingEnd ℂ (perFourierCoeff L₁ L₂ h u k)) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hconj, neg_mul, Complex.neg_re]
  congr 2; ring

end ClassicalPeriodicIBP

/-! ### 4. 1D FTC sup-norm bound, 2D anisotropic product lemma, and vertical-slice bounds -/

section AnisotropicProductBounds

/-- 1D FTC sup-norm bound on `[a, b]`:
`|f x| ≤ (b - a)⁻¹ ∫_{a}^{b} |f| + ∫_{a}^{b} |f'|`. -/
theorem abs_le_inv_length_mul_integral_add_integral_deriv {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) {x : ℝ} (hx : x ∈ Icc a b) :
    |f x| ≤ (b - a)⁻¹ * (∫ t in Ioo a b, |f t|) + ∫ t in Ioo a b, |f' t| := by
  have hpt : ∀ t ∈ Icc a b, |f x| ≤ |f t| + ∫ s in Ioo a b, |f' s| := fun t ht ↦ by
    have hftc : ∫ s in t..x, f' s = f x - f t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hderiv s (Set.uIcc_subset_Icc ht hx hs))
        ((hf'.mono (Set.uIcc_subset_Icc ht hx)).intervalIntegrable)
    have habs_int : |∫ s in t..x, f' s| ≤ ∫ s in Ioo a b, |f' s| := by
      have hf'_int : IntegrableOn (fun s ↦ |f' s|) (Ioc a b) volume :=
        hf'.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      by_cases htx : t ≤ x
      · calc |∫ s in t..x, f' s|
            ≤ ∫ s in t..x, |f' s| := intervalIntegral.abs_integral_le_integral_abs htx
          _ = ∫ s in Ioc t x, |f' s| := intervalIntegral.integral_of_le htx
          _ ≤ ∫ s in Ioc a b, |f' s| :=
              setIntegral_mono_set hf'_int (ae_of_all _ fun _ ↦ abs_nonneg _)
                (Ioc_subset_Ioc ht.1 hx.2).eventuallySubset
          _ = ∫ s in Ioo a b, |f' s| := MeasureTheory.integral_Ioc_eq_integral_Ioo
      · push Not at htx
        rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ s in x..t, f' s|
            ≤ ∫ s in x..t, |f' s| := intervalIntegral.abs_integral_le_integral_abs htx.le
          _ = ∫ s in Ioc x t, |f' s| := intervalIntegral.integral_of_le htx.le
          _ ≤ ∫ s in Ioc a b, |f' s| :=
              setIntegral_mono_set hf'_int (ae_of_all _ fun _ ↦ abs_nonneg _)
                (Ioc_subset_Ioc hx.1 ht.2).eventuallySubset
          _ = ∫ s in Ioo a b, |f' s| := MeasureTheory.integral_Ioc_eq_integral_Ioo
    have htri : |f x| ≤ |f t| + |f x - f t| := by
      have := abs_add_le (f t) (f x - f t)
      simpa using this
    linarith [hftc ▸ habs_int]
  set C := ∫ s in Ioo a b, |f' s|
  have hint_c : IntegrableOn (fun _ : ℝ ↦ |f x|) (Ioo a b) volume :=
    continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_f : IntegrableOn (fun t ↦ |f t|) (Ioo a b) volume :=
    hf.abs.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_C : IntegrableOn (fun _ : ℝ ↦ C) (Ioo a b) volume :=
    continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmono : ∫ _ in Ioo a b, |f x| ≤ ∫ t in Ioo a b, (|f t| + C) :=
    setIntegral_mono_on hint_c (hint_f.add hint_C) measurableSet_Ioo
      fun t ht ↦ hpt t (Ioo_subset_Icc_self ht)
  have hvol : (volume (Ioo a b)).toReal = b - a := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  rw [setIntegral_const, Measure.real, hvol, smul_eq_mul,
    integral_add hint_f hint_C, setIntegral_const, Measure.real, hvol, smul_eq_mul] at hmono
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hdiv := (le_div_iff₀' hpos).mpr hmono
  rw [div_eq_inv_mul, mul_add, inv_mul_cancel_left₀ hpos.ne'] at hdiv
  exact hdiv

/-- Nonnegative 1D FTC sup-norm bound on `[a, b]`. -/
theorem le_inv_length_mul_integral_add_integral_deriv {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hf_nn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) {x : ℝ} (hx : x ∈ Icc a b) :
    f x ≤ (b - a)⁻¹ * (∫ t in Ioo a b, f t) + ∫ t in Ioo a b, |f' t| := by
  have h := abs_le_inv_length_mul_integral_add_integral_deriv hab hf hf' hderiv hx
  rw [abs_of_nonneg (hf_nn x hx)] at h
  have hcongr : ∫ t in Ioo a b, |f t| = ∫ t in Ioo a b, f t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      abs_of_nonneg (hf_nn t (Ioo_subset_Icc_self ht))
  rwa [hcongr] at h

private lemma continuous_toLp2_pair :
    Continuous (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd)

private lemma continuous_toLp2_swap :
    Continuous (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.2, p.1] : EuclideanSpace ℝ (Fin 2))) :=
  continuous_toLp2_pair.comp continuous_swap

/-- **2D Anisotropic Product Lemma** on `periodicRect L₁ L₂`:
`∫_Γ G H ≤ (L₁⁻¹ ∫_Γ G + ∫_Γ |∂₀ G|) (L₂⁻¹ ∫_Γ H + ∫_Γ |∂₁ H|)`. -/
theorem integral_periodicRect_mul_le {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {G G₀ H H₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hG : Continuous G) (hG₀ : Continuous G₀) (hH : Continuous H) (hH₁ : Continuous H₁)
    (hG_nn : ∀ y, 0 ≤ G y) (hH_nn : ∀ y, 0 ≤ H y)
    (hdG : ∀ x₁ x₀, HasDerivAt (fun s ↦ G (WithLp.toLp 2 ![s, x₁]))
      (G₀ (WithLp.toLp 2 ![x₀, x₁])) x₀)
    (hdH : ∀ x₀ x₁, HasDerivAt (fun s ↦ H (WithLp.toLp 2 ![x₀, s]))
      (H₁ (WithLp.toLp 2 ![x₀, x₁])) x₁) :
    ∫ y in periodicRect L₁ L₂, G y * H y ≤
      (L₁⁻¹ * (∫ y in periodicRect L₁ L₂, G y) + ∫ y in periodicRect L₁ L₂, |G₀ y|) *
      (L₂⁻¹ * (∫ y in periodicRect L₁ L₂, H y) + ∫ y in periodicRect L₁ L₂, |H₁ y|) := by
  let MG : ℝ → ℝ := fun x₁ ↦
    L₁⁻¹ * (∫ x₀ in Ioo 0 L₁, G (WithLp.toLp 2 ![x₀, x₁])) +
      ∫ x₀ in Ioo 0 L₁, |G₀ (WithLp.toLp 2 ![x₀, x₁])|
  let MH : ℝ → ℝ := fun x₀ ↦
    L₂⁻¹ * (∫ x₁ in Ioo 0 L₂, H (WithLp.toLp 2 ![x₀, x₁])) +
      ∫ x₁ in Ioo 0 L₂, |H₁ (WithLp.toLp 2 ![x₀, x₁])|
  have hG_le : ∀ x₀ ∈ Ioo 0 L₁, ∀ x₁, G (WithLp.toLp 2 ![x₀, x₁]) ≤ MG x₁ := fun x₀ hx₀ x₁ ↦ by
    have hslice : Continuous (fun s : ℝ ↦ (WithLp.toLp 2 ![s, x₁] : EuclideanSpace ℝ (Fin 2))) :=
      continuous_toLp2_swap.comp (Continuous.prodMk_right x₁)
    simpa [MG, sub_zero] using le_inv_length_mul_integral_add_integral_deriv hL₁
      (hG.comp hslice).continuousOn (hG₀.comp hslice).continuousOn (fun s _ ↦ hG_nn _)
      (fun s _ ↦ hdG x₁ s) (Ioo_subset_Icc_self hx₀)
  have hH_le : ∀ x₀, ∀ x₁ ∈ Ioo 0 L₂, H (WithLp.toLp 2 ![x₀, x₁]) ≤ MH x₀ := fun x₀ x₁ hx₁ ↦ by
    have hslice : Continuous (fun s : ℝ ↦ (WithLp.toLp 2 ![x₀, s] : EuclideanSpace ℝ (Fin 2))) :=
      continuous_toLp2_pair.comp (Continuous.prodMk_right x₀)
    simpa [MH, sub_zero] using le_inv_length_mul_integral_add_integral_deriv hL₂
      (hH.comp hslice).continuousOn (hH₁.comp hslice).continuousOn (fun s _ ↦ hH_nn _)
      (fun s _ ↦ hdH x₀ s) (Ioo_subset_Icc_self hx₁)
  have hG_sw : Continuous (fun p : ℝ × ℝ ↦ G (WithLp.toLp 2 ![p.2, p.1])) :=
    hG.comp continuous_toLp2_swap
  have hG₀_sw : Continuous (fun p : ℝ × ℝ ↦ |G₀ (WithLp.toLp 2 ![p.2, p.1])|) :=
    (hG₀.comp continuous_toLp2_swap).abs
  have hH_pr : Continuous (fun p : ℝ × ℝ ↦ H (WithLp.toLp 2 ![p.1, p.2])) :=
    hH.comp continuous_toLp2_pair
  have hH₁_pr : Continuous (fun p : ℝ × ℝ ↦ |H₁ (WithLp.toLp 2 ![p.1, p.2])|) :=
    (hH₁.comp continuous_toLp2_pair).abs
  have hMG_cont : Continuous MG :=
    (continuous_const.mul (continuous_setIntegral_Ioo_param hG_sw)).add
      (continuous_setIntegral_Ioo_param hG₀_sw)
  have hMH_cont : Continuous MH :=
    (continuous_const.mul (continuous_setIntegral_Ioo_param hH_pr)).add
      (continuous_setIntegral_Ioo_param hH₁_pr)
  have hMG_int : IntegrableOn MG (Ioo 0 L₂) volume :=
    hMG_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hMH_int : IntegrableOn MH (Ioo 0 L₁) volume :=
    hMH_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hGH_cont : Continuous (fun p : ℝ × ℝ ↦ G (WithLp.toLp 2 ![p.1, p.2]) *
      H (WithLp.toLp 2 ![p.1, p.2])) :=
    (hG.mul hH).comp continuous_toLp2_pair
  have hinner : ∀ x₀ ∈ Ioo 0 L₁,
      ∫ x₁ in Ioo 0 L₂, G (WithLp.toLp 2 ![x₀, x₁]) * H (WithLp.toLp 2 ![x₀, x₁]) ≤
        MH x₀ * ∫ x₁ in Ioo 0 L₂, MG x₁ := fun x₀ hx₀ ↦ by
    have h1 : IntegrableOn
        (fun x₁ ↦ G (WithLp.toLp 2 ![x₀, x₁]) * H (WithLp.toLp 2 ![x₀, x₁])) (Ioo 0 L₂) volume :=
      (hGH_cont.comp (Continuous.prodMk_right x₀)).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have h2 : IntegrableOn (fun x₁ ↦ MH x₀ * MG x₁) (Ioo 0 L₂) volume := hMG_int.const_mul (MH x₀)
    calc ∫ x₁ in Ioo 0 L₂, G (WithLp.toLp 2 ![x₀, x₁]) * H (WithLp.toLp 2 ![x₀, x₁])
        ≤ ∫ x₁ in Ioo 0 L₂, MH x₀ * MG x₁ :=
          setIntegral_mono_on h1 h2 measurableSet_Ioo fun x₁ hx₁ ↦ by
            rw [mul_comm (MH x₀)]
            exact mul_le_mul (hG_le x₀ hx₀ x₁) (hH_le x₀ x₁ hx₁) (hH_nn _)
              (le_trans (hG_nn _) (hG_le x₀ hx₀ x₁))
      _ = MH x₀ * ∫ x₁ in Ioo 0 L₂, MG x₁ := integral_const_mul _ _
  have hint_lhs : IntegrableOn
      (fun x₀ ↦ ∫ x₁ in Ioo 0 L₂, G (WithLp.toLp 2 ![x₀, x₁]) * H (WithLp.toLp 2 ![x₀, x₁]))
      (Ioo 0 L₁) volume :=
    (continuous_setIntegral_Ioo_param hGH_cont).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hint_MG_eq : ∫ x₁ in Ioo 0 L₂, MG x₁ =
      L₁⁻¹ * (∫ y in periodicRect L₁ L₂, G y) + ∫ y in periodicRect L₁ L₂, |G₀ y| := by
    have hi1 : IntegrableOn (fun x₁ ↦ L₁⁻¹ * ∫ x₀ in Ioo 0 L₁, G (WithLp.toLp 2 ![x₀, x₁]))
        (Ioo 0 L₂) volume :=
      (continuous_const.mul
        (continuous_setIntegral_Ioo_param hG_sw)).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun x₁ ↦ ∫ x₀ in Ioo 0 L₁, |G₀ (WithLp.toLp 2 ![x₀, x₁])|)
        (Ioo 0 L₂) volume :=
      (continuous_setIntegral_Ioo_param hG₀_sw).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    dsimp only [MG]
    rw [integral_add hi1 hi2, integral_const_mul,
      ← setIntegral_periodicRect_eq_iterated_swap (integrableOn_periodicRect_of_continuous hG),
      ← setIntegral_periodicRect_eq_iterated_swap (integrableOn_periodicRect_of_continuous hG₀.abs)]
  have hint_MH_eq : ∫ x₀ in Ioo 0 L₁, MH x₀ =
      L₂⁻¹ * (∫ y in periodicRect L₁ L₂, H y) + ∫ y in periodicRect L₁ L₂, |H₁ y| := by
    have hi1 : IntegrableOn (fun x₀ ↦ L₂⁻¹ * ∫ x₁ in Ioo 0 L₂, H (WithLp.toLp 2 ![x₀, x₁]))
        (Ioo 0 L₁) volume :=
      (continuous_const.mul
        (continuous_setIntegral_Ioo_param hH_pr)).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun x₀ ↦ ∫ x₁ in Ioo 0 L₂, |H₁ (WithLp.toLp 2 ![x₀, x₁])|)
        (Ioo 0 L₁) volume :=
      (continuous_setIntegral_Ioo_param hH₁_pr).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    dsimp only [MH]
    rw [integral_add hi1 hi2, integral_const_mul,
      ← setIntegral_periodicRect_eq_iterated (integrableOn_periodicRect_of_continuous hH),
      ← setIntegral_periodicRect_eq_iterated (integrableOn_periodicRect_of_continuous hH₁.abs)]
  calc ∫ y in periodicRect L₁ L₂, G y * H y
      = ∫ x₀ in Ioo 0 L₁, ∫ x₁ in Ioo 0 L₂,
          G (WithLp.toLp 2 ![x₀, x₁]) * H (WithLp.toLp 2 ![x₀, x₁]) :=
        setIntegral_periodicRect_eq_iterated (integrableOn_periodicRect_of_continuous (hG.mul hH))
    _ ≤ ∫ x₀ in Ioo 0 L₁, MH x₀ * ∫ x₁ in Ioo 0 L₂, MG x₁ :=
        setIntegral_mono_on hint_lhs (hMH_int.mul_const _) measurableSet_Ioo hinner
    _ = (∫ x₀ in Ioo 0 L₁, MH x₀) * (∫ x₁ in Ioo 0 L₂, MG x₁) := integral_mul_const _ _
    _ = (∫ x₁ in Ioo 0 L₂, MG x₁) * (∫ x₀ in Ioo 0 L₁, MH x₀) := mul_comm _ _
    _ = _ := by rw [hint_MG_eq, hint_MH_eq]

/-- Continuity of vertical integration `y ↦ ∫ z in Ioo (-h) h, F (slabJoin y z)`. -/
theorem continuous_integral_Ioo_slabJoin {h : ℝ} {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : Continuous F) :
    Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ z in Ioo (-h) h, F (slabJoin y z)) :=
  continuous_setIntegral_Ioo_param (hF.comp slabHomeomorph.continuous)

/-- Differentiation under a vertical integral along `x₀`. -/
theorem hasDerivAt_integral_Ioo_slabJoin_axis0 {h : ℝ}
    {F F₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : Continuous F) (hF₀ : Continuous F₀)
    (hd : ∀ x t, HasDerivAt (fun s ↦ F (replaceCoord x 0 s)) (F₀ (replaceCoord x 0 t)) t)
    (x₁ x₀ : ℝ) :
    HasDerivAt
      (fun s ↦ ∫ z in Ioo (-h) h, F (slabJoin (WithLp.toLp 2 ![s, x₁]) z))
      (∫ z in Ioo (-h) h, F₀ (slabJoin (WithLp.toLp 2 ![x₀, x₁]) z)) x₀ := by
  have hK : IsCompact (Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc (-h) h) := isCompact_Icc.prod isCompact_Icc
  have hF₀_pair : Continuous (fun p : ℝ × ℝ ↦ F₀ (slabJoin (WithLp.toLp 2 ![p.1, x₁]) p.2)) :=
    hF₀.comp (slabHomeomorph.continuous.comp (Continuous.prodMk
      (continuous_toLp2_pair.comp (Continuous.prodMk continuous_fst continuous_const))
      continuous_snd))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF₀_pair.continuousOn
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (-h) h)) (s := Ioo (x₀ - 1) (x₀ + 1)) (x₀ := x₀)
    (F := fun s z ↦ F (slabJoin (WithLp.toLp 2 ![s, x₁]) z))
    (F' := fun s z ↦ F₀ (slabJoin (WithLp.toLp 2 ![s, x₁]) z))
    (bound := fun _ ↦ B)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s ↦
      (hF.comp (slabHomeomorph.continuous.comp (Continuous.prodMk_right _))).aestronglyMeasurable)
    ((hF.comp (slabHomeomorph.continuous.comp
      (Continuous.prodMk_right _))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hF₀.comp (slabHomeomorph.continuous.comp (Continuous.prodMk_right _))).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz s hs
      exact hB (s, z) ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self hz⟩)
    (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (ae_of_all _ fun z s _ ↦ by
      have hrew : (fun t ↦ F (slabJoin (WithLp.toLp 2 ![t, x₁]) z)) =
          fun t ↦ F (replaceCoord (WithLp.toLp 2 ![0, x₁, z]) 0 t) := by
        ext t; congr 1; rw [replaceCoord_zero_vec]; ext i; fin_cases i <;> rfl
      have hpt : slabJoin (WithLp.toLp 2 ![s, x₁]) z =
          replaceCoord (WithLp.toLp 2 ![0, x₁, z]) 0 s := by
        rw [replaceCoord_zero_vec]; ext i; fin_cases i <;> rfl
      rw [hrew, hpt]
      exact hd (WithLp.toLp 2 ![0, x₁, z]) s)
  exact hres.2

/-- Differentiation under a vertical integral along `x₁`. -/
theorem hasDerivAt_integral_Ioo_slabJoin_axis1 {h : ℝ}
    {F F₁ : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : Continuous F) (hF₁ : Continuous F₁)
    (hd : ∀ x t, HasDerivAt (fun s ↦ F (replaceCoord x 1 s)) (F₁ (replaceCoord x 1 t)) t)
    (x₀ x₁ : ℝ) :
    HasDerivAt
      (fun s ↦ ∫ z in Ioo (-h) h, F (slabJoin (WithLp.toLp 2 ![x₀, s]) z))
      (∫ z in Ioo (-h) h, F₁ (slabJoin (WithLp.toLp 2 ![x₀, x₁]) z)) x₁ := by
  have hK : IsCompact (Icc (x₁ - 1) (x₁ + 1) ×ˢ Icc (-h) h) := isCompact_Icc.prod isCompact_Icc
  have hF₁_pair : Continuous (fun p : ℝ × ℝ ↦ F₁ (slabJoin (WithLp.toLp 2 ![x₀, p.1]) p.2)) :=
    hF₁.comp (slabHomeomorph.continuous.comp (Continuous.prodMk
      (continuous_toLp2_pair.comp (Continuous.prodMk continuous_const continuous_fst))
      continuous_snd))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF₁_pair.continuousOn
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (-h) h)) (s := Ioo (x₁ - 1) (x₁ + 1)) (x₀ := x₁)
    (F := fun s z ↦ F (slabJoin (WithLp.toLp 2 ![x₀, s]) z))
    (F' := fun s z ↦ F₁ (slabJoin (WithLp.toLp 2 ![x₀, s]) z))
    (bound := fun _ ↦ B)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s ↦
      (hF.comp (slabHomeomorph.continuous.comp (Continuous.prodMk_right _))).aestronglyMeasurable)
    ((hF.comp (slabHomeomorph.continuous.comp
      (Continuous.prodMk_right _))).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hF₁.comp (slabHomeomorph.continuous.comp (Continuous.prodMk_right _))).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz s hs
      exact hB (s, z) ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self hz⟩)
    (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (ae_of_all _ fun z s _ ↦ by
      have hrew : (fun t ↦ F (slabJoin (WithLp.toLp 2 ![x₀, t]) z)) =
          fun t ↦ F (replaceCoord (WithLp.toLp 2 ![x₀, 0, z]) 1 t) := by
        ext t; congr 1; rw [replaceCoord_one_vec]; ext i; fin_cases i <;> rfl
      have hpt : slabJoin (WithLp.toLp 2 ![x₀, s]) z =
          replaceCoord (WithLp.toLp 2 ![x₀, 0, z]) 1 s := by
        rw [replaceCoord_one_vec]; ext i; fin_cases i <;> rfl
      rw [hrew, hpt]
      exact hd (WithLp.toLp 2 ![x₀, 0, z]) s)
  exact hres.2

private lemma integral_periodicRect_abs_vertTwoMul_le {L₁ L₂ h : ℝ}
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ y in periodicRect L₁ L₂, |∫ z in Ioo (-h) h, 2 * f (slabJoin y z) * g (slabJoin y z)| ≤
      2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f x ^ 2) *
        Real.sqrt (∫ x in periodicBox L₁ L₂ h, g x ^ 2) := by
  have hcont_in : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∫ z in Ioo (-h) h, 2 * f (slabJoin y z) * g (slabJoin y z)) :=
    continuous_integral_Ioo_slabJoin ((continuous_const.mul hf).mul hg)
  have hcont_r : Continuous (fun x ↦ 2 * |f x| * |g x|) :=
    (continuous_const.mul hf.abs).mul hg.abs
  calc ∫ y in periodicRect L₁ L₂, |∫ z in Ioo (-h) h, 2 * f (slabJoin y z) * g (slabJoin y z)|
      ≤ ∫ y in periodicRect L₁ L₂,
          ∫ z in Ioo (-h) h, 2 * |f (slabJoin y z)| * |g (slabJoin y z)| :=
        integral_mono (integrableOn_periodicRect_of_continuous hcont_in.abs)
          (integrableOn_periodicRect_of_continuous (continuous_integral_Ioo_slabJoin hcont_r))
          fun y ↦ by
            calc |∫ z in Ioo (-h) h, 2 * f (slabJoin y z) * g (slabJoin y z)|
                ≤ ∫ z in Ioo (-h) h, |2 * f (slabJoin y z) * g (slabJoin y z)| :=
                  abs_integral_le_integral_abs
              _ = ∫ z in Ioo (-h) h, 2 * |f (slabJoin y z)| * |g (slabJoin y z)| := by
                  congr 1; ext z
                  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ = ∫ x in periodicBox L₁ L₂ h, 2 * |f x| * |g x| :=
        (setIntegral_periodicBox (integrableOn_periodicBox_of_continuous hcont_r)).symm
    _ = 2 * ∫ x in periodicBox L₁ L₂ h, |f x| * |g x| := by
        simp_rw [mul_assoc]; exact integral_const_mul 2 _
    _ ≤ 2 * (Real.sqrt (∫ x in periodicBox L₁ L₂ h, |f x| ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, |g x| ^ 2)) := by
        gcongr
        exact integral_mul_le_sqrt_mul_sqrt
          (integrableOn_periodicBox_of_continuous (hf.abs.pow 2))
          (integrableOn_periodicBox_of_continuous (hg.abs.pow 2))
          (integrableOn_periodicBox_of_continuous (hf.abs.mul hg.abs))
    _ = 2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f x ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, g x ^ 2) := by
        simp_rw [sq_abs]; ring

/-- Vertical-slice `L² × L²` anisotropic product inequality on `periodicRect L₁ L₂`. -/
theorem integral_periodicRect_vertSq_mul_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {f f₀ g g₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) (hf₀ : Continuous f₀) (hg : Continuous g) (hg₁ : Continuous g₁)
    (hdf : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x 0 s)) (f₀ (replaceCoord x 0 t)) t)
    (hdg : ∀ x t, HasDerivAt (fun s ↦ g (replaceCoord x 1 s)) (g₁ (replaceCoord x 1 t)) t) :
    ∫ y in periodicRect L₁ L₂,
        (∫ z in Ioo (-h) h, f (slabJoin y z) ^ 2) *
        (∫ z in Ioo (-h) h, g (slabJoin y z) ^ 2) ≤
      (L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, f x ^ 2) +
        2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f x ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, f₀ x ^ 2)) *
      (L₂⁻¹ * (∫ x in periodicBox L₁ L₂ h, g x ^ 2) +
        2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, g x ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, g₁ x ^ 2)) := by
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∫ z in Ioo (-h) h, f (slabJoin y z) ^ 2
  let G₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ ∫ z in Ioo (-h) h, 2 * f (slabJoin y z) * f₀ (slabJoin y z)
  let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∫ z in Ioo (-h) h, g (slabJoin y z) ^ 2
  let H₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ ∫ z in Ioo (-h) h, 2 * g (slabJoin y z) * g₁ (slabJoin y z)
  have hbase := integral_periodicRect_mul_le (G := G) (G₀ := G₀) (H := H) (H₁ := H₁) hL₁ hL₂
    (continuous_integral_Ioo_slabJoin (h := h) (hf.pow 2))
    (continuous_integral_Ioo_slabJoin (h := h) ((continuous_const.mul hf).mul hf₀))
    (continuous_integral_Ioo_slabJoin (h := h) (hg.pow 2))
    (continuous_integral_Ioo_slabJoin (h := h) ((continuous_const.mul hg).mul hg₁))
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun x₁ x₀ ↦ hasDerivAt_integral_Ioo_slabJoin_axis0 (h := h)
      (F := fun x ↦ f x ^ 2) (F₀ := fun x ↦ 2 * f x * f₀ x) (hf.pow 2)
      ((continuous_const.mul hf).mul hf₀)
      (fun x t ↦ (HasDerivAt.fun_pow (hdf x t) 2).congr_deriv (by norm_num)) x₁ x₀)
    (fun x₀ x₁ ↦ hasDerivAt_integral_Ioo_slabJoin_axis1 (h := h)
      (F := fun x ↦ g x ^ 2) (F₁ := fun x ↦ 2 * g x * g₁ x) (hg.pow 2)
      ((continuous_const.mul hg).mul hg₁)
      (fun x t ↦ (HasDerivAt.fun_pow (hdg x t) 2).congr_deriv (by norm_num)) x₀ x₁)
  have hG_int : ∫ y in periodicRect L₁ L₂, G y = ∫ x in periodicBox L₁ L₂ h, f x ^ 2 :=
    (setIntegral_periodicBox (integrableOn_periodicBox_of_continuous (hf.pow 2))).symm
  have hH_int : ∫ y in periodicRect L₁ L₂, H y = ∫ x in periodicBox L₁ L₂ h, g x ^ 2 :=
    (setIntegral_periodicBox (integrableOn_periodicBox_of_continuous (hg.pow 2))).symm
  have hG₀_le := integral_periodicRect_abs_vertTwoMul_le (L₁ := L₁) (L₂ := L₂) (h := h) hf hf₀
  have hH₁_le := integral_periodicRect_abs_vertTwoMul_le (L₁ := L₁) (L₂ := L₂) (h := h) hg hg₁
  rw [hG_int, hH_int] at hbase
  have hnn1 : 0 ≤ L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, f x ^ 2) +
      ∫ y in periodicRect L₁ L₂, |G₀ y| :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hL₁.le) (integral_nonneg fun _ ↦ sq_nonneg _))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hnn2 : 0 ≤ L₂⁻¹ * (∫ x in periodicBox L₁ L₂ h, g x ^ 2) +
      ∫ y in periodicRect L₁ L₂, |H₁ y| :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hL₂.le) (integral_nonneg fun _ ↦ sq_nonneg _))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  exact hbase.trans (mul_le_mul (by linarith) (by linarith) hnn2 (by linarith))

/-- Vertical-slice `L² × L⁶` anisotropic product inequality on `periodicRect L₁ L₂` (used for the
baroclinic `L⁶` estimate in Cao–Titi Stage 2). -/
theorem integral_periodicRect_vertSq_mul_vertSix_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {f f₀ g g₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) (hf₀ : Continuous f₀) (hg : Continuous g) (hg₁ : Continuous g₁)
    (hdf : ∀ x t, HasDerivAt (fun s ↦ f (replaceCoord x 0 s)) (f₀ (replaceCoord x 0 t)) t)
    (hdg : ∀ x t, HasDerivAt (fun s ↦ g (replaceCoord x 1 s)) (g₁ (replaceCoord x 1 t)) t) :
    ∫ y in periodicRect L₁ L₂,
        (∫ z in Ioo (-h) h, f (slabJoin y z) ^ 2) *
        (∫ z in Ioo (-h) h, g (slabJoin y z) ^ 6) ≤
      (L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, f x ^ 2) +
        2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, f x ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, f₀ x ^ 2)) *
      (L₂⁻¹ * (∫ x in periodicBox L₁ L₂ h, g x ^ 6) +
        6 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, g x ^ 6) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, g x ^ 4 * g₁ x ^ 2)) := by
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∫ z in Ioo (-h) h, f (slabJoin y z) ^ 2
  let G₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ ∫ z in Ioo (-h) h, 2 * f (slabJoin y z) * f₀ (slabJoin y z)
  let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∫ z in Ioo (-h) h, g (slabJoin y z) ^ 6
  let H₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ ∫ z in Ioo (-h) h, 6 * g (slabJoin y z) ^ 5 * g₁ (slabJoin y z)
  have hH₁_cont : Continuous H₁ :=
    continuous_integral_Ioo_slabJoin (h := h) ((continuous_const.mul (hg.pow 5)).mul hg₁)
  have hbase := integral_periodicRect_mul_le (G := G) (G₀ := G₀) (H := H) (H₁ := H₁) hL₁ hL₂
    (continuous_integral_Ioo_slabJoin (h := h) (hf.pow 2))
    (continuous_integral_Ioo_slabJoin (h := h) ((continuous_const.mul hf).mul hf₀))
    (continuous_integral_Ioo_slabJoin (h := h) (hg.pow 6)) hH₁_cont
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun _ ↦ integral_nonneg fun _ ↦ Even.pow_nonneg (by decide) _)
    (fun x₁ x₀ ↦ hasDerivAt_integral_Ioo_slabJoin_axis0 (h := h)
      (F := fun x ↦ f x ^ 2) (F₀ := fun x ↦ 2 * f x * f₀ x) (hf.pow 2)
      ((continuous_const.mul hf).mul hf₀)
      (fun x t ↦ (HasDerivAt.fun_pow (hdf x t) 2).congr_deriv (by norm_num)) x₁ x₀)
    (fun x₀ x₁ ↦ hasDerivAt_integral_Ioo_slabJoin_axis1 (h := h)
      (F := fun x ↦ g x ^ 6) (F₁ := fun x ↦ 6 * g x ^ 5 * g₁ x) (hg.pow 6)
      ((continuous_const.mul (hg.pow 5)).mul hg₁)
      (fun x t ↦ (HasDerivAt.fun_pow (hdg x t) 6).congr_deriv (by norm_num)) x₀ x₁)
  have hG_int : ∫ y in periodicRect L₁ L₂, G y = ∫ x in periodicBox L₁ L₂ h, f x ^ 2 :=
    (setIntegral_periodicBox (integrableOn_periodicBox_of_continuous (hf.pow 2))).symm
  have hH_int : ∫ y in periodicRect L₁ L₂, H y = ∫ x in periodicBox L₁ L₂ h, g x ^ 6 :=
    (setIntegral_periodicBox (integrableOn_periodicBox_of_continuous (hg.pow 6))).symm
  have hG₀_le := integral_periodicRect_abs_vertTwoMul_le (L₁ := L₁) (L₂ := L₂) (h := h) hf hf₀
  have hH₁_le : ∫ y in periodicRect L₁ L₂, |H₁ y| ≤
      6 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, g x ^ 6) *
        Real.sqrt (∫ x in periodicBox L₁ L₂ h, g x ^ 4 * g₁ x ^ 2) := by
    have hcont_r : Continuous (fun x ↦ 6 * (|g x| ^ 3 * (g x ^ 2 * |g₁ x|))) :=
      continuous_const.mul ((hg.abs.pow 3).mul ((hg.pow 2).mul hg₁.abs))
    have hpt_abs : ∀ z, |6 * g z ^ 5 * g₁ z| = 6 * (|g z| ^ 3 * (g z ^ 2 * |g₁ z|)) := fun z ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
      have hsq : |g z| ^ 2 = g z ^ 2 := sq_abs _
      calc 6 * |g z| ^ 5 * |g₁ z| = 6 * (|g z| ^ 3 * (|g z| ^ 2 * |g₁ z|)) := by ring
        _ = 6 * (|g z| ^ 3 * (g z ^ 2 * |g₁ z|)) := by rw [hsq]
    calc ∫ y in periodicRect L₁ L₂, |H₁ y|
        ≤ ∫ y in periodicRect L₁ L₂,
            ∫ z in Ioo (-h) h, 6 * (|g (slabJoin y z)| ^ 3 *
              (g (slabJoin y z) ^ 2 * |g₁ (slabJoin y z)|)) :=
          integral_mono (integrableOn_periodicRect_of_continuous hH₁_cont.abs)
            (integrableOn_periodicRect_of_continuous (continuous_integral_Ioo_slabJoin hcont_r))
            fun y ↦ by
              calc |H₁ y| ≤ ∫ z in Ioo (-h) h, |6 * g (slabJoin y z) ^ 5 * g₁ (slabJoin y z)| :=
                    abs_integral_le_integral_abs
                _ = _ := by congr 1; ext z; exact hpt_abs _
      _ = ∫ x in periodicBox L₁ L₂ h, 6 * (|g x| ^ 3 * (g x ^ 2 * |g₁ x|)) :=
          (setIntegral_periodicBox (integrableOn_periodicBox_of_continuous hcont_r)).symm
      _ = 6 * ∫ x in periodicBox L₁ L₂ h, |g x| ^ 3 * (g x ^ 2 * |g₁ x|) :=
          integral_const_mul 6 _
      _ ≤ 6 * (Real.sqrt (∫ x in periodicBox L₁ L₂ h, (|g x| ^ 3) ^ 2) *
            Real.sqrt (∫ x in periodicBox L₁ L₂ h, (g x ^ 2 * |g₁ x|) ^ 2)) := by
          gcongr
          exact integral_mul_le_sqrt_mul_sqrt
            (integrableOn_periodicBox_of_continuous ((hg.abs.pow 3).pow 2))
            (integrableOn_periodicBox_of_continuous (((hg.pow 2).mul hg₁.abs).pow 2))
            (integrableOn_periodicBox_of_continuous ((hg.abs.pow 3).mul ((hg.pow 2).mul hg₁.abs)))
      _ = 6 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, g x ^ 6) *
            Real.sqrt (∫ x in periodicBox L₁ L₂ h, g x ^ 4 * g₁ x ^ 2) := by
          have hr1 : (fun x ↦ (|g x| ^ 3) ^ 2) = fun x ↦ g x ^ 6 := by
            ext x; calc (|g x| ^ 3) ^ 2 = (|g x| ^ 2) ^ 3 := by ring
              _ = (g x ^ 2) ^ 3 := by rw [sq_abs]
              _ = g x ^ 6 := by ring
          have hr2 : (fun x ↦ (g x ^ 2 * |g₁ x|) ^ 2) = fun x ↦ g x ^ 4 * g₁ x ^ 2 := by
            ext x; rw [mul_pow, sq_abs]; ring
          rw [hr1, hr2]; ring
  rw [hG_int, hH_int] at hbase
  have hnnG : 0 ≤ L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, f x ^ 2) +
      ∫ y in periodicRect L₁ L₂, |G₀ y| :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hL₁.le) (integral_nonneg fun _ ↦ sq_nonneg _))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hnnH : 0 ≤ L₂⁻¹ * (∫ x in periodicBox L₁ L₂ h, g x ^ 6) +
      ∫ y in periodicRect L₁ L₂, |H₁ y| :=
    add_nonneg
      (mul_nonneg (inv_nonneg.mpr hL₂.le) (integral_nonneg fun _ ↦ Even.pow_nonneg (by decide) _))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  exact hbase.trans (mul_le_mul (by linarith) (by linarith) hnnH (by linarith))

/-- Horizontal-2D × vertical-`L²` bound on `periodicBox L₁ L₂ h`:
`(∫_Ω |a(y)| w(y, z)²)² ≤ (∫_Γ a(y)² dy) * (L₁⁻¹ ‖w‖₂² + 2 ‖w‖₂ ‖w₀‖₂) *
(L₂⁻¹ ‖w‖₂² + 2 ‖w‖₂ ‖w₁‖₂)`. -/
theorem sq_integral_periodicBox_horiz_mul_sq_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {a : EuclideanSpace ℝ (Fin 2) → ℝ} {w w₀ w₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : Continuous a) (hw : Continuous w) (hw₀ : Continuous w₀) (hw₁ : Continuous w₁)
    (hd0 : ∀ x t, HasDerivAt (fun s ↦ w (replaceCoord x 0 s)) (w₀ (replaceCoord x 0 t)) t)
    (hd1 : ∀ x t, HasDerivAt (fun s ↦ w (replaceCoord x 1 s)) (w₁ (replaceCoord x 1 t)) t) :
    (∫ x in periodicBox L₁ L₂ h, |a (slabHoriz x)| * w x ^ 2) ^ 2 ≤
      (∫ y in periodicRect L₁ L₂, a y ^ 2) *
      ((L₁⁻¹ * (∫ x in periodicBox L₁ L₂ h, w x ^ 2) +
        2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, w x ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, w₀ x ^ 2)) *
       (L₂⁻¹ * (∫ x in periodicBox L₁ L₂ h, w x ^ 2) +
        2 * Real.sqrt (∫ x in periodicBox L₁ L₂ h, w x ^ 2) *
          Real.sqrt (∫ x in periodicBox L₁ L₂ h, w₁ x ^ 2))) := by
  have hcont_prod : Continuous (fun x ↦ |a (slabHoriz x)| * w x ^ 2) :=
    (ha.comp (continuous_fst.comp slabHomeomorph.symm.continuous)).abs.mul (hw.pow 2)
  have hW_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∫ z in Ioo (-h) h, w (slabJoin y z) ^ 2) :=
    continuous_integral_Ioo_slabJoin (hw.pow 2)
  have hbox : ∫ x in periodicBox L₁ L₂ h, |a (slabHoriz x)| * w x ^ 2 =
      ∫ y in periodicRect L₁ L₂, |a y| * (∫ z in Ioo (-h) h, w (slabJoin y z) ^ 2) := by
    rw [setIntegral_periodicBox (integrableOn_periodicBox_of_continuous hcont_prod)]
    refine setIntegral_congr_fun (isOpen_periodicRect L₁ L₂).measurableSet fun y _ ↦ ?_
    simp_rw [slabHoriz_slabJoin]
    exact integral_const_mul _ _
  rw [hbox]
  have hcs := sq_integral_mul_le (μ := volume.restrict (periodicRect L₁ L₂))
    (f := fun y ↦ |a y|) (g := fun y ↦ ∫ z in Ioo (-h) h, w (slabJoin y z) ^ 2)
    (integrableOn_periodicRect_of_continuous (ha.abs.pow 2))
    (integrableOn_periodicRect_of_continuous (hW_cont.pow 2))
    (integrableOn_periodicRect_of_continuous (ha.abs.mul hW_cont))
  simp_rw [sq_abs, sq (∫ z in Ioo (-h) h, w (slabJoin _ z) ^ 2)] at hcs
  have hvv := integral_periodicRect_vertSq_mul_le (h := h) hL₁ hL₂ hw hw₀ hw hw₁ hd0 hd1
  have ha_nn : 0 ≤ ∫ y in periodicRect L₁ L₂, a y ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  exact hcs.trans (mul_le_mul_of_nonneg_left hvv ha_nn)

end AnisotropicProductBounds

end TauCeti.PDE
