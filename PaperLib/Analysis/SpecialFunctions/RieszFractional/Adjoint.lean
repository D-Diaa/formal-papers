module

public import PaperLib.Analysis.SpecialFunctions.RieszFractional.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Riesz–Riemann–Liouville Derivatives and $C^1$ Conversion Bridges

Develops the moving-horizon and fixed-endpoint Riesz–Riemann–Liouville fractional derivatives,
their adjoint kernels, and their $C^1$ conversion identities to `MeasureTheory.rieszCaputoDeriv`:

- moving-horizon Riesz–Riemann–Liouville derivative `MeasureTheory.rieszRiemannLiouvilleDeriv`
  and fixed-endpoint variant `MeasureTheory.rieszRiemannLiouvilleDerivFixed` with algebraic API;
- symmetric-horizon adjoint kernel `MeasureTheory.rieszSymmetricAdjointKernel` and
  variable-horizon truncated adjoint kernel `MeasureTheory.rieszTruncatedAdjointIntegral`;
- differentiation of moving-horizon Riesz integrals (`hasDerivAt_leftRieszIntegral`,
  `hasDerivAt_rightRieszIntegral`) and continuity `continuous_rieszCaputoDeriv`;
- $C^1$ bridge theorems `rieszRiemannLiouvilleDeriv_eq_rieszCaputoDeriv` (exact horizon swap
  $(l_A, l_B) \mapsto (l_B, l_A)$) and `rieszRiemannLiouvilleDerivFixed_eq_rieszCaputoDeriv_add`
  (with endpoint boundary defects $\frac{1 - \alpha}{2}(l_B^{-1} g(x - l_B) - l_A^{-1}
  g(x + l_A))$), plus differentiation of `rieszCaputoDeriv` (`hasDerivAt_rieszCaputoDeriv`,
  `deriv_rieszCaputoDeriv`, `contDiff_one_rieszCaputoDeriv`).

## Main declarations

- `MeasureTheory.rieszRiemannLiouvilleDeriv`, `MeasureTheory.rieszRiemannLiouvilleDeriv_def`,
  `MeasureTheory.rieszRiemannLiouvilleDerivFixed`,
  `MeasureTheory.rieszRiemannLiouvilleDerivFixed_def`
- `MeasureTheory.rieszSymmetricAdjointKernel`, `MeasureTheory.rieszSymmetricAdjointKernel_def`,
  `MeasureTheory.rieszTruncatedAdjointIntegral`, `MeasureTheory.rieszTruncatedAdjointIntegral_def`
- `MeasureTheory.hasDerivAt_leftRieszIntegral`, `MeasureTheory.hasDerivAt_rightRieszIntegral`,
  `MeasureTheory.continuous_rieszCaputoDeriv`,
  `MeasureTheory.rieszRiemannLiouvilleDeriv_eq_rieszCaputoDeriv`,
  `MeasureTheory.rieszRiemannLiouvilleDerivFixed_eq_rieszCaputoDeriv_add`,
  `MeasureTheory.hasDerivAt_rieszCaputoDeriv`, `MeasureTheory.deriv_rieszCaputoDeriv`,
  `MeasureTheory.contDiff_one_rieszCaputoDeriv`
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### Definitions and Basic Algebraic API -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Moving-horizon Riesz–Riemann–Liouville fractional derivative of order $\alpha$ and horizons
$(l_A, l_B)$, formalizing the adjoint operator of `rieszCaputoDeriv α lA lB`:
$(D_{\mathrm{RRL}, l_A, l_B}^\alpha g)(x) = \frac{1 - \alpha}{2}\bigl(l_B^{\alpha - 1}
\frac{\mathrm{d}}{\mathrm{d}x}\int_{(x - l_B, x)} (x - s)^{-\alpha} g(s)\,\mathrm{d}s +
l_A^{\alpha - 1}\frac{\mathrm{d}}{\mathrm{d}x}\int_{(x, x + l_A)} (s - x)^{-\alpha} g(s)\,
\mathrm{d}s\bigr)$. -/
noncomputable def rieszRiemannLiouvilleDeriv (α lA lB : ℝ) (g : ℝ → E) (x : ℝ) : E :=
  ((1 - α) / 2) •
    (lB ^ (α - 1) • deriv (fun y ↦ ∫ s in Ioo (y - lB) y, (y - s) ^ (-α) • g s) x +
      lA ^ (α - 1) • deriv (fun y ↦ ∫ s in Ioo y (y + lA), (s - y) ^ (-α) • g s) x)

/-- Definitional unfolding of `MeasureTheory.rieszRiemannLiouvilleDeriv`. -/
lemma rieszRiemannLiouvilleDeriv_def (α lA lB : ℝ) (g : ℝ → E) (x : ℝ) :
    rieszRiemannLiouvilleDeriv α lA lB g x =
      ((1 - α) / 2) •
        (lB ^ (α - 1) • deriv (fun y ↦ ∫ s in Ioo (y - lB) y, (y - s) ^ (-α) • g s) x +
          lA ^ (α - 1) • deriv (fun y ↦ ∫ s in Ioo y (y + lA), (s - y) ^ (-α) • g s) x) := by
  rw [rieszRiemannLiouvilleDeriv]

/-- Fixed-endpoint Riesz–Riemann–Liouville fractional derivative formed from fixed-basepoint
left and right Riemann–Liouville fractional derivatives at $x - l_B$ and $x + l_A$. -/
noncomputable def rieszRiemannLiouvilleDerivFixed (α lA lB : ℝ) (g : ℝ → E) (x : ℝ) : E :=
  (1 / 2 * Real.Gamma (2 - α)) •
    (lB ^ (α - 1) • riemannLiouvilleDeriv α (x - lB) g x -
      lA ^ (α - 1) • riemannLiouvilleDerivRightOrder 1 α (x + lA) g x)

/-- Definitional unfolding of `MeasureTheory.rieszRiemannLiouvilleDerivFixed`. -/
lemma rieszRiemannLiouvilleDerivFixed_def (α lA lB : ℝ) (g : ℝ → E) (x : ℝ) :
    rieszRiemannLiouvilleDerivFixed α lA lB g x =
      (1 / 2 * Real.Gamma (2 - α)) •
        (lB ^ (α - 1) • riemannLiouvilleDeriv α (x - lB) g x -
          lA ^ (α - 1) • riemannLiouvilleDerivRightOrder 1 α (x + lA) g x) := by
  rw [rieszRiemannLiouvilleDerivFixed]

/-- Symmetric-horizon adjoint kernel pairing $g$ against the Riesz–Caputo test derivative:
$\frac{1 - \alpha}{2} l_f^{\alpha - 1}\bigl(\int_{(s, s + l_f)} (x - s)^{-\alpha} g(x)\,
\mathrm{d}x + \int_{(s - l_f, s)} (s - x)^{-\alpha} g(x)\,\mathrm{d}x\bigr)$. -/
noncomputable def rieszSymmetricAdjointKernel (α lf : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((1 - α) / 2 * lf ^ (α - 1)) *
    ((∫ x in Ioo s (s + lf), (x - s) ^ (-α) * g x) +
      (∫ x in Ioo (s - lf) s, (s - x) ^ (-α) * g x))

/-- Definitional unfolding of `MeasureTheory.rieszSymmetricAdjointKernel`. -/
lemma rieszSymmetricAdjointKernel_def (α lf : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    rieszSymmetricAdjointKernel α lf g s =
      ((1 - α) / 2 * lf ^ (α - 1)) *
        ((∫ x in Ioo s (s + lf), (x - s) ^ (-α) * g x) +
          (∫ x in Ioo (s - lf) s, (s - x) ^ (-α) * g x)) := by
  rw [rieszSymmetricAdjointKernel]

/-- Variable-horizon truncated Fubini adjoint integral on $[0, L]$:
$\frac{1 - \alpha}{2}\bigl(\int_{(s, L)} \mathbf{1}_{x - l_A(x) < s}\,l_A(x)^{\alpha - 1}
(x - s)^{-\alpha} g(x)\,\mathrm{d}x + \int_{(0, s)} \mathbf{1}_{s < x + l_B(x)}\,
l_B(x)^{\alpha - 1}(s - x)^{-\alpha} g(x)\,\mathrm{d}x\bigr)$. -/
noncomputable def rieszTruncatedAdjointIntegral (α L : ℝ) (lA lB g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((1 - α) / 2) *
    ((∫ x in Ioo s L,
        if x - lA x < s then (lA x) ^ (α - 1) * (x - s) ^ (-α) * g x else 0) +
      (∫ x in Ioo 0 s,
        if s < x + lB x then (lB x) ^ (α - 1) * (s - x) ^ (-α) * g x else 0))

/-- Definitional unfolding of `MeasureTheory.rieszTruncatedAdjointIntegral`. -/
lemma rieszTruncatedAdjointIntegral_def (α L : ℝ) (lA lB g : ℝ → ℝ) (s : ℝ) :
    rieszTruncatedAdjointIntegral α L lA lB g s =
      ((1 - α) / 2) *
        ((∫ x in Ioo s L,
            if x - lA x < s then (lA x) ^ (α - 1) * (x - s) ^ (-α) * g x else 0) +
          (∫ x in Ioo 0 s,
            if s < x + lB x then (lB x) ^ (α - 1) * (s - x) ^ (-α) * g x else 0)) := by
  rw [rieszTruncatedAdjointIntegral]

private lemma deriv_const_smul_uncond (c : ℝ) (F : ℝ → E) (x : ℝ) :
    deriv (fun y ↦ c • F y) x = c • deriv F x := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hd : DifferentiableAt ℝ F x
    · exact (hd.hasDerivAt.const_smul c).deriv
    · have hnd : ¬DifferentiableAt ℝ (fun y ↦ c • F y) x := by
        intro h
        have h1 : c⁻¹ • (fun y ↦ c • F y) = F := funext fun y ↦ by simp [hc]
        have hd' := h.const_smul c⁻¹
        rw [h1] at hd'
        exact hd hd'
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, smul_zero]

@[simp, grind =] theorem rieszRiemannLiouvilleDeriv_zero (α lA lB x : ℝ) :
    rieszRiemannLiouvilleDeriv α lA lB (0 : ℝ → E) x = 0 := by
  simp [rieszRiemannLiouvilleDeriv_def]

@[simp, grind =] theorem rieszRiemannLiouvilleDeriv_neg (α lA lB : ℝ) (g : ℝ → E) (x : ℝ) :
    rieszRiemannLiouvilleDeriv α lA lB (-g) x = -rieszRiemannLiouvilleDeriv α lA lB g x := by
  rw [rieszRiemannLiouvilleDeriv_def, rieszRiemannLiouvilleDeriv_def]
  have h1 : (fun y ↦ ∫ s in Ioo (y - lB) y, (y - s) ^ (-α) • (-g) s) =
      fun y ↦ (-1 : ℝ) • ∫ s in Ioo (y - lB) y, (y - s) ^ (-α) • g s := by
    ext y; simp [smul_neg, integral_neg]
  have h2 : (fun y ↦ ∫ s in Ioo y (y + lA), (s - y) ^ (-α) • (-g) s) =
      fun y ↦ (-1 : ℝ) • ∫ s in Ioo y (y + lA), (s - y) ^ (-α) • g s := by
    ext y; simp [smul_neg, integral_neg]
  rw [h1, h2, deriv_const_smul_uncond, deriv_const_smul_uncond]
  module

@[simp, grind =] theorem rieszRiemannLiouvilleDeriv_const_smul (α lA lB c : ℝ) (g : ℝ → E)
    (x : ℝ) :
    rieszRiemannLiouvilleDeriv α lA lB (c • g) x = c • rieszRiemannLiouvilleDeriv α lA lB g x := by
  rw [rieszRiemannLiouvilleDeriv_def, rieszRiemannLiouvilleDeriv_def]
  have h1 : (fun y ↦ ∫ s in Ioo (y - lB) y, (y - s) ^ (-α) • (c • g) s) =
      fun y ↦ c • ∫ s in Ioo (y - lB) y, (y - s) ^ (-α) • g s := by
    ext y; rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp only [Pi.smul_apply]
    rw [smul_comm]
  have h2 : (fun y ↦ ∫ s in Ioo y (y + lA), (s - y) ^ (-α) • (c • g) s) =
      fun y ↦ c • ∫ s in Ioo y (y + lA), (s - y) ^ (-α) • g s := by
    ext y; rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp only [Pi.smul_apply]
    rw [smul_comm]
  rw [h1, h2, deriv_const_smul_uncond, deriv_const_smul_uncond]
  module

@[simp, grind =] theorem rieszRiemannLiouvilleDeriv_one (lA lB : ℝ) (g : ℝ → E) (x : ℝ) :
    rieszRiemannLiouvilleDeriv 1 lA lB g x = 0 := by
  simp [rieszRiemannLiouvilleDeriv_def]

/-- Whenever $l_A \le 0$ and $l_B \le 0$, `rieszRiemannLiouvilleDeriv α lA lB g x = 0`. -/
theorem rieszRiemannLiouvilleDeriv_of_nonpos {α lA lB : ℝ} (hlA : lA ≤ 0) (hlB : lB ≤ 0)
    (g : ℝ → E) (x : ℝ) : rieszRiemannLiouvilleDeriv α lA lB g x = 0 := by
  have h1 : (fun y ↦ ∫ s in Ioo (y - lB) y, (y - s) ^ (-α) • g s) = 0 := by
    ext y; rw [Ioo_eq_empty_of_le (by linarith), setIntegral_empty, Pi.zero_apply]
  have h2 : (fun y ↦ ∫ s in Ioo y (y + lA), (s - y) ^ (-α) • g s) = 0 := by
    ext y; rw [Ioo_eq_empty_of_le (by linarith), setIntegral_empty, Pi.zero_apply]
  simp [rieszRiemannLiouvilleDeriv_def, h1, h2]

@[simp, grind =] theorem rieszRiemannLiouvilleDerivFixed_zero (α lA lB x : ℝ) :
    rieszRiemannLiouvilleDerivFixed α lA lB (0 : ℝ → E) x = 0 := by
  rw [rieszRiemannLiouvilleDerivFixed_def, ← riemannLiouvilleDerivOrder_one]
  simp

@[simp, grind =] theorem rieszRiemannLiouvilleDerivFixed_one (lA lB : ℝ) (g : ℝ → E) (x : ℝ) :
    rieszRiemannLiouvilleDerivFixed 1 lA lB g x = 0 := by
  have h1 : riemannLiouvilleDeriv 1 (x - lB) g = 0 := by
    have h0 : riemannLiouvilleIntegral (1 - 1 : ℝ) (x - lB) g = 0 :=
      funext fun y ↦ by simp [riemannLiouvilleIntegral_def]
    ext y
    rw [riemannLiouvilleDeriv_def, h0]
    simp
  have h2 : riemannLiouvilleDerivRightOrder 1 1 (x + lA) g = 0 := by
    have h0 : riemannLiouvilleIntegralRight ((1 : ℕ) - (1 : ℝ)) (x + lA) g = 0 :=
      funext fun y ↦ by simp [riemannLiouvilleIntegralRight_def]
    ext y
    rw [riemannLiouvilleDerivRightOrder_def, h0]
    simp
  simp [rieszRiemannLiouvilleDerivFixed_def, h1, h2]

@[simp, grind =] theorem rieszSymmetricAdjointKernel_zero (α lf s : ℝ) :
    rieszSymmetricAdjointKernel α lf 0 s = 0 := by
  simp [rieszSymmetricAdjointKernel_def]

@[simp, grind =] theorem rieszSymmetricAdjointKernel_neg (α lf : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    rieszSymmetricAdjointKernel α lf (-g) s = -rieszSymmetricAdjointKernel α lf g s := by
  simp [rieszSymmetricAdjointKernel_def, integral_neg]
  ring

@[simp, grind =] theorem rieszSymmetricAdjointKernel_const_smul (α lf c : ℝ) (g : ℝ → ℝ)
    (s : ℝ) :
    rieszSymmetricAdjointKernel α lf (c • g) s = c * rieszSymmetricAdjointKernel α lf g s := by
  have h1 : (fun x ↦ (x - s) ^ (-α) * (c • g) x) = fun x ↦ c * ((x - s) ^ (-α) * g x) := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : (fun x ↦ (s - x) ^ (-α) * (c • g) x) = fun x ↦ c * ((s - x) ^ (-α) * g x) := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [rieszSymmetricAdjointKernel_def, h1, h2, integral_const_mul]
  ring

@[simp, grind =] theorem rieszTruncatedAdjointIntegral_zero (α L : ℝ) (lA lB : ℝ → ℝ) (s : ℝ) :
    rieszTruncatedAdjointIntegral α L lA lB 0 s = 0 := by
  simp [rieszTruncatedAdjointIntegral_def]

@[simp, grind =] theorem rieszTruncatedAdjointIntegral_neg (α L : ℝ) (lA lB g : ℝ → ℝ)
    (s : ℝ) :
    rieszTruncatedAdjointIntegral α L lA lB (-g) s =
      -rieszTruncatedAdjointIntegral α L lA lB g s := by
  have h1 : (fun x ↦ if x - lA x < s then (lA x) ^ (α - 1) * (x - s) ^ (-α) * (-g) x else 0) =
      fun x ↦ -(if x - lA x < s then (lA x) ^ (α - 1) * (x - s) ^ (-α) * g x else 0) := by
    ext x; split_ifs <;> simp
  have h2 : (fun x ↦ if s < x + lB x then (lB x) ^ (α - 1) * (s - x) ^ (-α) * (-g) x else 0) =
      fun x ↦ -(if s < x + lB x then (lB x) ^ (α - 1) * (s - x) ^ (-α) * g x else 0) := by
    ext x; split_ifs <;> simp
  simp only [rieszTruncatedAdjointIntegral_def, h1, h2, integral_neg]
  ring

@[simp, grind =] theorem rieszTruncatedAdjointIntegral_const_smul (α L c : ℝ)
    (lA lB g : ℝ → ℝ) (s : ℝ) :
    rieszTruncatedAdjointIntegral α L lA lB (c • g) s =
      c * rieszTruncatedAdjointIntegral α L lA lB g s := by
  have h1 : (fun x ↦ if x - lA x < s then (lA x) ^ (α - 1) * (x - s) ^ (-α) * (c • g) x else 0) =
      fun x ↦ c * (if x - lA x < s then (lA x) ^ (α - 1) * (x - s) ^ (-α) * g x else 0) := by
    ext x; by_cases h : x - lA x < s <;> simp [h]; ring
  have h2 : (fun x ↦ if s < x + lB x then (lB x) ^ (α - 1) * (s - x) ^ (-α) * (c • g) x else 0) =
      fun x ↦ c * (if s < x + lB x then (lB x) ^ (α - 1) * (s - x) ^ (-α) * g x else 0) := by
    ext x; by_cases h : s < x + lB x <;> simp [h]; ring
  simp only [rieszTruncatedAdjointIntegral_def, h1, h2, integral_const_mul]
  ring

end Defs

/-! ### $C^1$ Bridge Identities and Differentiation of Riesz–Caputo Integrals -/

section C1Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrableOn_rpow_Ioo {α l : ℝ} (hα : α < 1) (hl : 0 ≤ l) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-α)) (Ioo 0 l) := by
  rcases eq_or_lt_of_le hl with rfl | hlt
  · simp
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))

private lemma rewrite_leftRiesz_Ioo {l : ℝ} (hl : 0 < l) (y : ℝ) (f : ℝ → E) :
    (∫ s in Ioo (y - l) y, f s) = ∫ t in Ioo 0 l, f (y - t) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : y - l ≤ y),
    ← intervalIntegral.integral_of_le hl.le,
    intervalIntegral.integral_comp_sub_left f y]
  simp

private lemma rewrite_rightRiesz_Ioo {l : ℝ} (hl : 0 < l) (y : ℝ) (f : ℝ → E) :
    (∫ s in Ioo y (y + l), f s) = ∫ t in Ioo 0 l, f (y + t) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : y ≤ y + l),
    ← intervalIntegral.integral_of_le hl.le]
  symm
  rw [intervalIntegral.integral_comp_add_left f y (a := 0) (b := l)]
  simp

private lemma continuous_shiftRieszIntegral {α l sgn : ℝ} (hα : α < 1) (hl : 0 ≤ l)
    {g : ℝ → E} (hg : Continuous g) :
    Continuous (fun y ↦ ∫ t in Ioo 0 l, t ^ (-α) • g (y + sgn * t)) := by
  rcases eq_or_lt_of_le hl with rfl | _
  · simpa using continuous_const
  · rw [continuous_iff_continuousAt]
    intro x₀
    let μ : Measure ℝ := volume.restrict (Ioo 0 l)
    let F : ℝ → ℝ → E := fun y t ↦ t ^ (-α) • g (y + sgn * t)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuousOn (s := Icc (x₀ - 1 - |sgn| * l) (x₀ + 1 + |sgn| * l)))
    have hF_meas : ∀ᶠ y in 𝓝 x₀, AEStronglyMeasurable (F y) μ :=
      Eventually.of_forall fun y ↦ ContinuousOn.aestronglyMeasurable
        (ContinuousOn.smul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.1.ne')
          (hg.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn)
        measurableSet_Ioo
    have h_bound : ∀ᶠ y in 𝓝 x₀, ∀ᵐ t ∂μ, ‖F y t‖ ≤ M * t ^ (-α) := by
      filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hy
      have hab : |sgn * t| ≤ |sgn| * l := by
        rw [abs_mul, abs_of_pos ht.1]
        exact mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg sgn)
      have hbd := abs_le.mp hab
      have hyt : y + sgn * t ∈ Icc (x₀ - 1 - |sgn| * l) (x₀ + 1 + |sgn| * l) :=
        ⟨by linarith [hy.2, hbd.1], by linarith [hy.1, hbd.2]⟩
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht.1 _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM (y + sgn * t) hyt) (Real.rpow_pos_of_pos ht.1 _).le
    have h_cont : ∀ᵐ t ∂μ, ContinuousAt (fun y ↦ F y t) x₀ := by
      filter_upwards with t
      exact (hg.continuousAt.comp (continuousAt_id.add continuousAt_const)).const_smul (t ^ (-α))
    exact continuousAt_of_dominated hF_meas h_bound
      ((integrableOn_rpow_Ioo hα hl).const_mul M) h_cont

private lemma hasDerivAt_shiftRieszIntegral {α l sgn x : ℝ} (hα : α < 1) (hl : 0 ≤ l)
    {g : ℝ → E} (hg : ContDiff ℝ 1 g) :
    HasDerivAt (fun y ↦ ∫ t in Ioo 0 l, t ^ (-α) • g (y + sgn * t))
      (∫ t in Ioo 0 l, t ^ (-α) • deriv g (x + sgn * t)) x := by
  rcases eq_or_lt_of_le hl with rfl | _
  · simp [hasDerivAt_const]
  · let μ : Measure ℝ := volume.restrict (Ioo 0 l)
    let F : ℝ → ℝ → E := fun y t ↦ t ^ (-α) • g (y + sgn * t)
    let F' : ℝ → ℝ → E := fun y t ↦ t ^ (-α) • deriv g (y + sgn * t)
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.continuous.continuousOn (s := Icc (x - |sgn| * l) (x + |sgn| * l)))
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hg.continuous_deriv le_rfl).continuousOn
        (s := Icc (x - 1 - |sgn| * l) (x + 1 + |sgn| * l)))
    have hF_meas : ∀ y : ℝ, AEStronglyMeasurable (F y) μ := fun y ↦
      ContinuousOn.aestronglyMeasurable
        (ContinuousOn.smul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.1.ne')
          (hg.continuous.comp (continuous_const.add
            (continuous_const.mul continuous_id))).continuousOn) measurableSet_Ioo
    have hF_int : Integrable (F x) μ := by
      refine ((integrableOn_rpow_Ioo hα hl).const_mul M₀).mono' (hF_meas x) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hab := abs_le.mp (show |sgn * t| ≤ |sgn| * l by
        rw [abs_mul, abs_of_pos ht.1]
        exact mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg sgn))
      have hxt : x + sgn * t ∈ Icc (x - |sgn| * l) (x + |sgn| * l) :=
        ⟨by linarith [hab.1], by linarith [hab.2]⟩
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht.1 _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM₀ (x + sgn * t) hxt) (Real.rpow_pos_of_pos ht.1 _).le
    have hF'_meas : AEStronglyMeasurable (F' x) μ :=
      ContinuousOn.aestronglyMeasurable
        (ContinuousOn.smul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.1.ne')
          ((hg.continuous_deriv le_rfl).comp (continuous_const.add
            (continuous_const.mul continuous_id))).continuousOn) measurableSet_Ioo
    have h_bound : ∀ᵐ t ∂μ, ∀ y ∈ Metric.ball x 1, ‖F' y t‖ ≤ M₁ * t ^ (-α) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hy
      have hab := abs_le.mp (show |sgn * t| ≤ |sgn| * l by
        rw [abs_mul, abs_of_pos ht.1]
        exact mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg sgn))
      have hyt : y + sgn * t ∈ Icc (x - 1 - |sgn| * l) (x + 1 + |sgn| * l) :=
        ⟨by linarith [hy.2, hab.1], by linarith [hy.1, hab.2]⟩
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht.1 _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM₁ (y + sgn * t) hyt) (Real.rpow_pos_of_pos ht.1 _).le
    have h_diff : ∀ᵐ t ∂μ, ∀ y ∈ Metric.ball x 1, HasDerivAt (fun y ↦ F y t) (F' y t) y := by
      filter_upwards with t y _
      have hd : HasDerivAt (fun y ↦ g (y + sgn * t)) (deriv g (y + sgn * t)) y := by
        simpa [Function.comp_def] using
          (hg.differentiable one_ne_zero (y + sgn * t)).hasDerivAt.scomp y
            ((hasDerivAt_id' y).add_const (sgn * t))
      exact hd.const_smul (t ^ (-α))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound
      ((integrableOn_rpow_Ioo hα hl).const_mul M₁) h_diff).2

/-- Differentiation under the integral sign for the moving-horizon left Riesz–Riemann–Liouville
integral $y \mapsto \int_{(y - l, y)} (y - s)^{-\alpha} g(s)\,\mathrm{d}s$ on $C^1(\mathbb{R}; E)$.
-/
theorem hasDerivAt_leftRieszIntegral {α l x : ℝ} (hα : α < 1) (hl : 0 ≤ l) {g : ℝ → E}
    (hg : ContDiff ℝ 1 g) :
    HasDerivAt (fun y ↦ ∫ s in Ioo (y - l) y, (y - s) ^ (-α) • g s)
      (∫ s in Ioo (x - l) x, (x - s) ^ (-α) • deriv g s) x := by
  rcases eq_or_lt_of_le hl with rfl | hlt
  · simp [hasDerivAt_const]
  · have h := hasDerivAt_shiftRieszIntegral (sgn := -1) hα hl hg (x := x)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · rw [rewrite_leftRiesz_Ioo hlt y (fun s ↦ (y - s) ^ (-α) • g s)]
      simp [sub_eq_add_neg]
    · rw [rewrite_leftRiesz_Ioo hlt x (fun s ↦ (x - s) ^ (-α) • deriv g s)]
      simp [sub_eq_add_neg]

/-- Differentiation under the integral sign for the moving-horizon right Riesz–Riemann–Liouville
integral $y \mapsto \int_{(y, y + l)} (s - y)^{-\alpha} g(s)\,\mathrm{d}s$ on $C^1(\mathbb{R}; E)$.
-/
theorem hasDerivAt_rightRieszIntegral {α l x : ℝ} (hα : α < 1) (hl : 0 ≤ l) {g : ℝ → E}
    (hg : ContDiff ℝ 1 g) :
    HasDerivAt (fun y ↦ ∫ s in Ioo y (y + l), (s - y) ^ (-α) • g s)
      (∫ s in Ioo x (x + l), (s - x) ^ (-α) • deriv g s) x := by
  rcases eq_or_lt_of_le hl with rfl | hlt
  · simp [hasDerivAt_const]
  · have h := hasDerivAt_shiftRieszIntegral (sgn := 1) hα hl hg (x := x)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · rw [rewrite_rightRiesz_Ioo hlt y (fun s ↦ (s - y) ^ (-α) • g s)]
      simp [one_mul, add_sub_cancel_left]
    · rw [rewrite_rightRiesz_Ioo hlt x (fun s ↦ (s - x) ^ (-α) • deriv g s)]
      simp [one_mul, add_sub_cancel_left]

/-- Continuity of `rieszCaputoDeriv α lA lB u` on $\mathbb{R}$ for $\alpha < 1$,
$l_A, l_B \ge 0$, and $u \in C^1(\mathbb{R}; E)$. -/
theorem continuous_rieszCaputoDeriv {α lA lB : ℝ} (hα : α < 1) (hlA : 0 ≤ lA) (hlB : 0 ≤ lB)
    {u : ℝ → E} (hu : ContDiff ℝ 1 u) :
    Continuous (fun x ↦ rieszCaputoDeriv α lA lB u x) := by
  have hL : Continuous (fun y ↦ ∫ s in Ioo (y - lA) y, (y - s) ^ (-α) • deriv u s) := by
    rcases eq_or_lt_of_le hlA with rfl | hlt
    · simpa using continuous_const
    · have h0 := continuous_shiftRieszIntegral (sgn := -1) hα hlA (hu.continuous_deriv le_rfl)
      refine h0.congr fun y ↦ ?_
      rw [rewrite_leftRiesz_Ioo hlt y (fun s ↦ (y - s) ^ (-α) • deriv u s)]
      simp [sub_eq_add_neg]
  have hR : Continuous (fun y ↦ ∫ s in Ioo y (y + lB), (s - y) ^ (-α) • deriv u s) := by
    rcases eq_or_lt_of_le hlB with rfl | hlt
    · simpa using continuous_const
    · have h0 := continuous_shiftRieszIntegral (sgn := 1) hα hlB (hu.continuous_deriv le_rfl)
      refine h0.congr fun y ↦ ?_
      rw [rewrite_rightRiesz_Ioo hlt y (fun s ↦ (s - y) ^ (-α) • deriv u s)]
      simp [one_mul, add_sub_cancel_left]
  have heq : (fun x ↦ rieszCaputoDeriv α lA lB u x) = fun x ↦
      ((1 - α) / 2) • (lA ^ (α - 1) • (∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • deriv u s) +
        lB ^ (α - 1) • (∫ s in Ioo x (x + lB), (s - x) ^ (-α) • deriv u s)) :=
    funext fun x ↦ rieszCaputoDeriv_eq_integral hα lA lB u x
  rw [heq]
  exact ((hL.const_smul (lA ^ (α - 1))).add (hR.const_smul (lB ^ (α - 1)))).const_smul _

/-- **$C^1$ bridge for the moving-horizon Riesz–Riemann–Liouville derivative**: for $\alpha < 1$,
$l_A, l_B \ge 0$, and $g \in C^1(\mathbb{R}; E)$,
$(D_{\mathrm{RRL}, l_A, l_B}^\alpha g)(x) = (D_{l_B, l_A}^\alpha g)(x)$ (exact horizon swap with no
boundary defect). -/
theorem rieszRiemannLiouvilleDeriv_eq_rieszCaputoDeriv {α lA lB : ℝ} (hα : α < 1)
    (hlA : 0 ≤ lA) (hlB : 0 ≤ lB) {g : ℝ → E} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    rieszRiemannLiouvilleDeriv α lA lB g x = rieszCaputoDeriv α lB lA g x := by
  rw [rieszRiemannLiouvilleDeriv_def, rieszCaputoDeriv_eq_integral hα,
    (hasDerivAt_leftRieszIntegral hα hlB hg).deriv,
    (hasDerivAt_rightRieszIntegral hα hlA hg).deriv]

/-- **$C^1$ bridge for the fixed-endpoint Riesz–Riemann–Liouville derivative**: for $\alpha < 1$,
$l_A > 0$, $l_B > 0$, and $g \in C^1(\mathbb{R}; E)$ in a Banach space $E$,
$(D_{\mathrm{RRL}, l_A, l_B}^{\mathrm{fix}, \alpha} g)(x) = (D_{l_B, l_A}^\alpha g)(x) +
\frac{1 - \alpha}{2}\bigl(l_B^{-1} g(x - l_B) - l_A^{-1} g(x + l_A)\bigr)$. -/
theorem rieszRiemannLiouvilleDerivFixed_eq_rieszCaputoDeriv_add [CompleteSpace E]
    {α lA lB : ℝ} (hα : α < 1) (hlA : 0 < lA) (hlB : 0 < lB) {g : ℝ → E}
    (hg : ContDiff ℝ 1 g) (x : ℝ) :
    rieszRiemannLiouvilleDerivFixed α lA lB g x =
      rieszCaputoDeriv α lB lA g x +
        ((1 - α) / 2) • (lB⁻¹ • g (x - lB) - lA⁻¹ • g (x + lA)) := by
  have hL : riemannLiouvilleDeriv α (x - lB) g x =
      caputoDeriv α (x - lB) g x + (lB ^ (-α) / Real.Gamma (1 - α)) • g (x - lB) := by
    have hcd : ContDiffOn ℝ 1 g (Icc (x - lB) (x + 1)) := hg.contDiffOn
    have hbd := riemannLiouvilleDeriv_eq_caputoDeriv_add (a := x - lB) (b := x + 1) (x := x) hα
      hcd ⟨by linarith, by linarith⟩
    simpa [show x - (x - lB) = lB by ring] using hbd
  have hR : riemannLiouvilleDerivRightOrder 1 α (x + lA) g x =
      caputoDerivRightOrder 1 α (x + lA) g x +
        (lA ^ (-α) / Real.Gamma (1 - α)) • g (x + lA) := by
    have hcomp : ContDiff ℝ 1 (fun s ↦ g (0 + (x + lA) - s)) :=
      hg.comp (contDiff_const.sub contDiff_id)
    have hbd := riemannLiouvilleDeriv_eq_caputoDeriv_add hα
      (hcomp.contDiffOn : ContDiffOn ℝ 1 (fun s ↦ g (0 + (x + lA) - s)) (Icc 0 (lA + 1)))
      ⟨hlA, by linarith⟩
    have hbd' : riemannLiouvilleDerivOrder 1 α 0 (fun s ↦ g (0 + (x + lA) - s))
        (0 + (x + lA) - x) =
        caputoDerivOrder 1 α 0 (fun s ↦ g (0 + (x + lA) - s)) (0 + (x + lA) - x) +
          (lA ^ (-α) / Real.Gamma (1 - α)) • g (x + lA) := by
      simpa [riemannLiouvilleDerivOrder_one, caputoDerivOrder_one,
        show 0 + (x + lA) - x = lA by ring, sub_zero,
        show 0 + (x + lA) - 0 = x + lA by ring] using hbd
    rwa [← riemannLiouvilleDerivRightOrder_eq_left_comp_sub 1 α 0 (x + lA) g x,
      ← caputoDerivRightOrder_eq_left_comp_sub 1 α 0 (x + lA) g x] at hbd'
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
  have hGamma : (1 / 2 * Real.Gamma (2 - α)) / Real.Gamma (1 - α) = (1 - α) / 2 := by
    have h1α : (1 : ℝ) - α ≠ 0 := (sub_pos.mpr hα).ne'
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α]
    field_simp [hG]
  have hpowB : lB ^ (α - 1) * lB ^ (-α) = lB⁻¹ := by
    rw [← Real.rpow_add hlB, show α - 1 + (-α) = -1 by ring, Real.rpow_neg_one]
  have hpowA : lA ^ (α - 1) * lA ^ (-α) = lA⁻¹ := by
    rw [← Real.rpow_add hlA, show α - 1 + (-α) = -1 by ring, Real.rpow_neg_one]
  have hcB : (1 / 2 * Real.Gamma (2 - α)) * (lB ^ (α - 1) * (lB ^ (-α) / Real.Gamma (1 - α))) =
      (1 - α) / 2 * lB⁻¹ := by
    calc (1 / 2 * Real.Gamma (2 - α)) * (lB ^ (α - 1) * (lB ^ (-α) / Real.Gamma (1 - α)))
        = (1 / 2 * Real.Gamma (2 - α) / Real.Gamma (1 - α)) * (lB ^ (α - 1) * lB ^ (-α)) := by
          ring
      _ = (1 - α) / 2 * lB⁻¹ := by rw [hGamma, hpowB]
  have hcA : (1 / 2 * Real.Gamma (2 - α)) * (lA ^ (α - 1) * (lA ^ (-α) / Real.Gamma (1 - α))) =
      (1 - α) / 2 * lA⁻¹ := by
    calc (1 / 2 * Real.Gamma (2 - α)) * (lA ^ (α - 1) * (lA ^ (-α) / Real.Gamma (1 - α)))
        = (1 / 2 * Real.Gamma (2 - α) / Real.Gamma (1 - α)) * (lA ^ (α - 1) * lA ^ (-α)) := by
          ring
      _ = (1 - α) / 2 * lA⁻¹ := by rw [hGamma, hpowA]
  rw [rieszRiemannLiouvilleDerivFixed_def, hL, hR, rieszCaputoDeriv_def]
  simp only [smul_add, smul_sub, smul_smul, hcB, hcA]
  module

/-- Differentiation of `rieszCaputoDeriv` with constant horizons on $C^2(\mathbb{R}; E)$:
$\frac{\mathrm{d}}{\mathrm{d}x}(D_{l_A, l_B}^\alpha u)(x) = (D_{l_A, l_B}^\alpha u')(x)$. -/
theorem hasDerivAt_rieszCaputoDeriv {α lA lB : ℝ} (hα : α < 1) (hlA : 0 ≤ lA) (hlB : 0 ≤ lB)
    {u : ℝ → E} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    HasDerivAt (fun y ↦ rieszCaputoDeriv α lA lB u y) (rieszCaputoDeriv α lA lB (deriv u) x) x := by
  have hdu : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have h1 := hasDerivAt_leftRieszIntegral hα hlA hdu (x := x)
  have h2 := hasDerivAt_rightRieszIntegral hα hlB hdu (x := x)
  have htot := ((h1.const_smul (lA ^ (α - 1))).add (h2.const_smul (lB ^ (α - 1)))).const_smul
    ((1 - α) / 2)
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.smul_apply, Pi.add_apply]
    rw [rieszCaputoDeriv_eq_integral hα]
  · rw [rieszCaputoDeriv_eq_integral hα]

/-- Pointwise derivative formula for `rieszCaputoDeriv` on $C^2(\mathbb{R}; E)$. -/
theorem deriv_rieszCaputoDeriv {α lA lB : ℝ} (hα : α < 1) (hlA : 0 ≤ lA) (hlB : 0 ≤ lB)
    {u : ℝ → E} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    deriv (fun y ↦ rieszCaputoDeriv α lA lB u y) x = rieszCaputoDeriv α lA lB (deriv u) x :=
  (hasDerivAt_rieszCaputoDeriv hα hlA hlB hu x).deriv

/-- For $\alpha < 1$, $l_A, l_B \ge 0$, and $u \in C^2(\mathbb{R}; E)$, the Riesz–Caputo
derivative $D_{l_A, l_B}^\alpha u$ belongs to $C^1(\mathbb{R}; E)$. -/
theorem contDiff_one_rieszCaputoDeriv {α lA lB : ℝ} (hα : α < 1) (hlA : 0 ≤ lA) (hlB : 0 ≤ lB)
    {u : ℝ → E} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (fun x ↦ rieszCaputoDeriv α lA lB u x) := by
  rw [contDiff_one_iff_deriv]
  have hdiff : Differentiable ℝ (fun x ↦ rieszCaputoDeriv α lA lB u x) := fun x ↦
    (hasDerivAt_rieszCaputoDeriv hα hlA hlB hu x).differentiableAt
  have hderiv_eq : deriv (fun x ↦ rieszCaputoDeriv α lA lB u x) =
      fun x ↦ rieszCaputoDeriv α lA lB (deriv u) x :=
    funext (deriv_rieszCaputoDeriv hα hlA hlB hu)
  rw [hderiv_eq]
  exact ⟨hdiff, continuous_rieszCaputoDeriv hα hlA hlB hu.deriv'⟩

end C1Bridge

end MeasureTheory
