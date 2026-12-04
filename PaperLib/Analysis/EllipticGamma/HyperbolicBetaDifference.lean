module

public import PaperLib.Analysis.EllipticGamma.HyperbolicGammaAnalytic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Difference Equations for the Hyperbolic Beta Integral

This module establishes the division-free kernel, integrability, affine-line holomorphicity, and
period difference equations for the univariate hyperbolic beta integral associated with
Ruijsenaars' continued hyperbolic gamma function `EllipticGamma.hyperbolicGammaMer` in the modular
region $\mathrm{Im}(\omega_1 / \omega_2) > 0$ with
$\mathrm{Re}(\omega_1), \mathrm{Re}(\omega_2) > 0$.

Using the uniform vertical-strip asymptotics of `hyperbolicGammaMer`, we prove exponential decay,
integrability, and holomorphicity along affine complex lines for the division-free hyperbolic beta
kernel and its right-hand side. Combining a four-variable trigonometric sine identity with
rectangular contour shifts to the symmetry lines $\mathrm{Re}(z) = -\mathrm{Re}(\omega_k)/2$, we
derive the $\omega_1$- and $\omega_2$-shift difference equations for both the integral and the
right-hand side. All proofs use standard Lean axioms only.

## Main declarations

* `EllipticGamma.hyperbolicBetaKernel`, `EllipticGamma.hyperbolicBetaIntegralVal`,
  `EllipticGamma.hyperbolicBetaRHS`: division-free integrand, contour integral, and gamma-product
  right-hand side, together with defining lemmas and `Equiv.Perm (Fin 4)` symmetry.
* `EllipticGamma.integrable_hyperbolicBetaKernel`,
  `EllipticGamma.differentiableOn_hyperbolicBetaIntegralVal_line`,
  `EllipticGamma.differentiableOn_hyperbolicBetaRHS_line`: integrability and holomorphicity along
  affine complex lines.
* `EllipticGamma.sin_four_prod_identity`: four-variable trigonometric sine identity.
* `EllipticGamma.hyperbolicBetaIntegralVal_add_omega₁`,
  `EllipticGamma.hyperbolicBetaIntegralVal_add_omega₂`,
  `EllipticGamma.hyperbolicBetaRHS_add_omega₁`,
  `EllipticGamma.hyperbolicBetaRHS_add_omega₂`: period-shift difference equations.
-/

public section

namespace EllipticGamma

open PaperLib.EllipticGamma
open Complex MeasureTheory Filter Set
open scoped Topology Real Interval

/-! ### Section 1: Division-Free Kernel, Integral, RHS, and Symmetry -/

/-- Division-free integrand of the univariate hyperbolic beta integral, built from the meromorphic
continuation `hyperbolicGammaMer` of Ruijsenaars' hyperbolic gamma function. -/
noncomputable def hyperbolicBetaKernel (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) (z : ℂ) : ℂ :=
  ((∏ j : Fin 4,
      hyperbolicGammaMer (a j + z) ω₁ ω₂ * hyperbolicGammaMer (a j - z) ω₁ ω₂) *
    hyperbolicGammaMer (ω₁ + ω₂ - 2 * z) ω₁ ω₂ *
    hyperbolicGammaMer (ω₁ + ω₂ + 2 * z) ω₁ ω₂) /
  (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ))

/-- Unapplied defining equation for `hyperbolicBetaKernel`. -/
theorem hyperbolicBetaKernel_def (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) :
    hyperbolicBetaKernel ω₁ ω₂ a = fun z ↦
      ((∏ j : Fin 4,
          hyperbolicGammaMer (a j + z) ω₁ ω₂ * hyperbolicGammaMer (a j - z) ω₁ ω₂) *
        hyperbolicGammaMer (ω₁ + ω₂ - 2 * z) ω₁ ω₂ *
        hyperbolicGammaMer (ω₁ + ω₂ + 2 * z) ω₁ ω₂) /
      (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)) := by rfl

/-- Pointwise defining equation for `hyperbolicBetaKernel`. -/
@[simp]
theorem hyperbolicBetaKernel_apply (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) (z : ℂ) :
    hyperbolicBetaKernel ω₁ ω₂ a z =
      ((∏ j : Fin 4,
          hyperbolicGammaMer (a j + z) ω₁ ω₂ * hyperbolicGammaMer (a j - z) ω₁ ω₂) *
        hyperbolicGammaMer (ω₁ + ω₂ - 2 * z) ω₁ ω₂ *
        hyperbolicGammaMer (ω₁ + ω₂ + 2 * z) ω₁ ω₂) /
      (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)) := by rfl

/-- The hyperbolic beta kernel is an even function of `z`. -/
theorem hyperbolicBetaKernel_neg (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) (z : ℂ) :
    hyperbolicBetaKernel ω₁ ω₂ a (-z) = hyperbolicBetaKernel ω₁ ω₂ a z := by
  simp only [hyperbolicBetaKernel_apply, sub_neg_eq_add, mul_neg]
  congr 1
  have hprod :
      (∏ j : Fin 4,
        hyperbolicGammaMer (a j + -z) ω₁ ω₂ * hyperbolicGammaMer (a j + z) ω₁ ω₂) =
      ∏ j : Fin 4,
        hyperbolicGammaMer (a j + z) ω₁ ω₂ * hyperbolicGammaMer (a j - z) ω₁ ω₂ :=
    Finset.prod_congr rfl fun j _ ↦ by rw [← sub_eq_add_neg, mul_comm]
  rw [hprod, show ω₁ + ω₂ + -(2 * z) = ω₁ + ω₂ - 2 * z by ring]; ring

/-- Value of the univariate hyperbolic beta integral along the imaginary axis `z = i t`. -/
noncomputable def hyperbolicBetaIntegralVal (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) : ℂ :=
  ∫ t : ℝ, hyperbolicBetaKernel ω₁ ω₂ a (Complex.I * (t : ℂ))

/-- Defining equation for `hyperbolicBetaIntegralVal`. -/
theorem hyperbolicBetaIntegralVal_def (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) :
    hyperbolicBetaIntegralVal ω₁ ω₂ a =
      ∫ t : ℝ, hyperbolicBetaKernel ω₁ ω₂ a (Complex.I * (t : ℂ)) := by rfl

/-- Gamma-product right-hand side of the univariate hyperbolic beta integral evaluation. -/
noncomputable def hyperbolicBetaRHS (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) : ℂ :=
  (∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, hyperbolicGammaMer (a j + a k) ω₁ ω₂) *
    hyperbolicGammaMer (ω₁ + ω₂ - ∑ j : Fin 4, a j) ω₁ ω₂

/-- Defining equation for `hyperbolicBetaRHS`. -/
theorem hyperbolicBetaRHS_def (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) :
    hyperbolicBetaRHS ω₁ ω₂ a =
      (∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, hyperbolicGammaMer (a j + a k) ω₁ ω₂) *
        hyperbolicGammaMer (ω₁ + ω₂ - ∑ j : Fin 4, a j) ω₁ ω₂ := by rfl

private theorem prod_Ioi_fin4 (g : Fin 4 → Fin 4 → ℂ) :
    (∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, g j k) =
      g 0 1 * g 0 2 * g 0 3 * g 1 2 * g 1 3 * g 2 3 := by
  have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [Fin.prod_univ_four, h0, h1, h2, h3]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Finset.prod_empty, mul_one, Fin.reduceEq, or_self, not_false_eq_true]
  ring

/-- Permutation invariance of `hyperbolicBetaKernel` in its four parameters. -/
theorem hyperbolicBetaKernel_comp_equiv (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ)
    (σ : Equiv.Perm (Fin 4)) (z : ℂ) :
    hyperbolicBetaKernel ω₁ ω₂ (a ∘ σ) z = hyperbolicBetaKernel ω₁ ω₂ a z := by
  simp only [hyperbolicBetaKernel_apply, Function.comp_apply]
  congr 3
  exact Equiv.prod_comp σ fun j ↦
    hyperbolicGammaMer (a j + z) ω₁ ω₂ * hyperbolicGammaMer (a j - z) ω₁ ω₂

/-- Permutation invariance of `hyperbolicBetaIntegralVal` in its four parameters. -/
theorem hyperbolicBetaIntegralVal_comp_equiv (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ)
    (σ : Equiv.Perm (Fin 4)) :
    hyperbolicBetaIntegralVal ω₁ ω₂ (a ∘ σ) = hyperbolicBetaIntegralVal ω₁ ω₂ a := by
  simp only [hyperbolicBetaIntegralVal_def, hyperbolicBetaKernel_comp_equiv]

private theorem prod_pairs_comp_swap (f : ℂ → ℂ) (a : Fin 4 → ℂ) (i j : Fin 4) :
    (∏ r : Fin 4, ∏ k ∈ Finset.Ioi r, f (a (Equiv.swap i j r) + a (Equiv.swap i j k))) =
      ∏ r : Fin 4, ∏ k ∈ Finset.Ioi r, f (a r + a k) := by
  simp only [prod_Ioi_fin4]
  have hsym : ∀ u v : ℂ, f (u + v) = f (v + u) := fun u v ↦ by rw [add_comm]
  fin_cases i <;> fin_cases j <;>
    (conv_lhs => simp only [Equiv.swap_apply_def]; norm_num) <;>
    simp only [hsym (a 1) (a 0), hsym (a 2) (a 0), hsym (a 3) (a 0),
      hsym (a 2) (a 1), hsym (a 3) (a 1), hsym (a 3) (a 2)] <;>
    ring

/-- Permutation invariance of `hyperbolicBetaRHS` in its four parameters. -/
theorem hyperbolicBetaRHS_comp_equiv (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ)
    (σ : Equiv.Perm (Fin 4)) :
    hyperbolicBetaRHS ω₁ ω₂ (a ∘ σ) = hyperbolicBetaRHS ω₁ ω₂ a := by
  simp only [hyperbolicBetaRHS_def, Function.comp_apply]
  congr 1
  · revert a
    refine Equiv.Perm.swap_induction_on σ (fun a ↦ by simp) fun τ i j _ hτ a ↦ ?_
    change (∏ r : Fin 4, ∏ k ∈ Finset.Ioi r,
      hyperbolicGammaMer ((a ∘ Equiv.swap i j) (τ r) + (a ∘ Equiv.swap i j) (τ k)) ω₁ ω₂) = _
    rw [hτ (a ∘ Equiv.swap i j)]
    exact prod_pairs_comp_swap (fun w ↦ hyperbolicGammaMer w ω₁ ω₂) a i j
  · rw [Equiv.sum_comp σ a]

/-! ### Section 2: Uniform Exponential Bounds, Integrability, and Line Holomorphicity -/

/-- Unified ten-factor shifted product specializing to the beta kernel numerator (`w = 0`) and
the two auxiliary contour-shift integrands (`w = ω₁` and `w = ω₂`). -/
private noncomputable def shiftProd (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) (w z : ℂ) : ℂ :=
  (∏ j : Fin 4,
      hyperbolicGammaMer (a j + w + z) ω₁ ω₂ * hyperbolicGammaMer (a j - z) ω₁ ω₂) *
    hyperbolicGammaMer (ω₁ + ω₂ - w - 2 * z) ω₁ ω₂ *
    hyperbolicGammaMer (ω₁ + ω₂ + 2 * z) ω₁ ω₂

private theorem bernoulliTwoTwo_shiftProd_cancel {ω₁ ω₂ : ℂ} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0)
    (a : Fin 4 → ℂ) (w z : ℂ) :
    (∑ j : Fin 4,
        (bernoulliTwoTwo (a j - z) ω₁ ω₂ - bernoulliTwoTwo (a j + w + z) ω₁ ω₂)) +
      bernoulliTwoTwo (ω₁ + ω₂ - w - 2 * z) ω₁ ω₂ -
      bernoulliTwoTwo (ω₁ + ω₂ + 2 * z) ω₁ ω₂ =
      -4 * z * ((∑ j : Fin 4, a j - (ω₁ + ω₂ - w)) / (ω₁ * ω₂)) -
        w * (2 * ∑ j : Fin 4, a j + 3 * w - 3 * (ω₁ + ω₂)) / (ω₁ * ω₂) := by
  simp only [Fin.sum_univ_four, bernoulliTwoTwo_def]
  field_simp [hω₁, hω₂]
  ring

private theorem norm_shiftProd_of_factor_bounds {ω₁ ω₂ : ℂ} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0)
    (a : Fin 4 → ℂ) (w z : ℂ) (s : ℝ)
    (h_add : ∀ j, ‖hyperbolicGammaMer (a j + w + z) ω₁ ω₂‖ ≤
      4 * ‖Complex.exp (-((s : ℂ) * (Real.pi * Complex.I / 2 *
        bernoulliTwoTwo (a j + w + z) ω₁ ω₂)))‖)
    (h_sub : ∀ j, ‖hyperbolicGammaMer (a j - z) ω₁ ω₂‖ ≤
      4 * ‖Complex.exp ((s : ℂ) * (Real.pi * Complex.I / 2 *
        bernoulliTwoTwo (a j - z) ω₁ ω₂))‖)
    (h_v4 : ‖hyperbolicGammaMer (ω₁ + ω₂ - w - 2 * z) ω₁ ω₂‖ ≤
      4 * ‖Complex.exp ((s : ℂ) * (Real.pi * Complex.I / 2 *
        bernoulliTwoTwo (ω₁ + ω₂ - w - 2 * z) ω₁ ω₂))‖)
    (h_u4 : ‖hyperbolicGammaMer (ω₁ + ω₂ + 2 * z) ω₁ ω₂‖ ≤
      4 * ‖Complex.exp (-((s : ℂ) * (Real.pi * Complex.I / 2 *
        bernoulliTwoTwo (ω₁ + ω₂ + 2 * z) ω₁ ω₂)))‖) :
    ‖shiftProd ω₁ ω₂ a w z‖ ≤
      (4 : ℝ) ^ 10 * Real.exp (s * (Real.pi * Complex.I / 2 *
        (-4 * z * ((∑ j : Fin 4, a j - (ω₁ + ω₂ - w)) / (ω₁ * ω₂)) -
          w * (2 * ∑ j : Fin 4, a j + 3 * w - 3 * (ω₁ + ω₂)) / (ω₁ * ω₂))).re) := by
  let E : ℂ → ℝ := fun u ↦ ‖Complex.exp ((s : ℂ) * (Real.pi * Complex.I / 2 * u))‖
  have hEm : ∀ u : ℂ, ‖Complex.exp (-((s : ℂ) * (Real.pi * Complex.I / 2 * u)))‖ = E (-u) :=
    fun u ↦ by simp only [E, mul_neg]
  have hE_mul : ∀ u v : ℂ, E u * E v = E (u + v) := fun u v ↦ by
    simp only [E, ← norm_mul, ← Complex.exp_add]; congr 2; ring
  have hfac : ∀ j : Fin 4,
      ‖hyperbolicGammaMer (a j + w + z) ω₁ ω₂ * hyperbolicGammaMer (a j - z) ω₁ ω₂‖ ≤
        4 ^ 2 * E (bernoulliTwoTwo (a j - z) ω₁ ω₂ - bernoulliTwoTwo (a j + w + z) ω₁ ω₂) := by
    intro j
    rw [norm_mul]
    have h1 := mul_le_mul (h_add j) (h_sub j) (norm_nonneg _) (by positivity)
    rw [hEm] at h1
    calc _ ≤ _ := h1
      _ = 4 ^ 2 * (E (-bernoulliTwoTwo (a j + w + z) ω₁ ω₂) *
            E (bernoulliTwoTwo (a j - z) ω₁ ω₂)) := by ring
      _ = _ := by rw [hE_mul, neg_add_eq_sub]
  have hprod : ‖shiftProd ω₁ ω₂ a w z‖ ≤
      (4 : ℝ) ^ 10 * ((∏ j : Fin 4, E (bernoulliTwoTwo (a j - z) ω₁ ω₂ -
          bernoulliTwoTwo (a j + w + z) ω₁ ω₂)) *
        E (bernoulliTwoTwo (ω₁ + ω₂ - w - 2 * z) ω₁ ω₂) *
        E (-bernoulliTwoTwo (ω₁ + ω₂ + 2 * z) ω₁ ω₂)) := by
    rw [shiftProd, norm_mul, norm_mul, norm_prod, Fin.prod_univ_four, Fin.prod_univ_four]
    rw [hEm] at h_u4
    calc _ ≤ ((4 ^ 2 * E _) * (4 ^ 2 * E _) * (4 ^ 2 * E _) * (4 ^ 2 * E _)) *
            (4 * E _) * (4 * E _) := by
          gcongr; exacts [hfac 0, hfac 1, hfac 2, hfac 3]
      _ = _ := by ring
  refine hprod.trans_eq ?_
  congr 1
  simp only [E, Complex.norm_exp, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [← bernoulliTwoTwo_shiftProd_cancel hω₁ hω₂ a w z]
  simp only [Fin.sum_univ_four, Complex.re_ofReal_mul, mul_sub, mul_add,
    Complex.add_re, Complex.sub_re, Complex.neg_re, mul_neg]
  ring

private theorem norm_shiftProd_le_exp {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) (R : ℝ) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (a : Fin 4 → ℂ) (w : ℂ) (x t : ℝ),
        (∀ j, ‖a j‖ ≤ R) → ‖w‖ ≤ R → |x| ≤ R → T₀ ≤ |t| →
          ‖shiftProd ω₁ ω₂ a w ((x : ℂ) + Complex.I * (t : ℂ))‖ ≤
            C * Real.exp (2 * Real.pi * |t| *
              ((∑ j : Fin 4, a j - (ω₁ + ω₂ - w)) / (ω₁ * ω₂)).re) := by
  have ⟨hω₁_ne, hω₂_ne⟩ := ne_zero_of_div_im_pos hω
  set R' : ℝ := max R 0
  set R₁ : ℝ := ‖ω₁ + ω₂‖ + 3 * R'
  rcases hyperbolicGammaMer_asymptotic_neg hω hω₁ hω₂ R₁ with ⟨T₁, hT₁, hneg⟩
  rcases hyperbolicGammaMer_asymptotic_pos hω hω₁ hω₂ R₁ with ⟨T₂, hT₂, hpos⟩
  set T₀ : ℝ := max T₁ T₂
  set M : ℝ := 2 * Real.pi * R' * ((4 * R' + ‖ω₁ + ω₂‖ + R') / ‖ω₁ * ω₂‖) +
    (Real.pi / 2) * (R' * (8 * R' + 3 * R' + 3 * ‖ω₁ + ω₂‖) / ‖ω₁ * ω₂‖)
  refine ⟨T₀, hT₁.trans (le_max_left _ _), (4 : ℝ) ^ 10 * Real.exp M, by positivity,
    fun a w x t ha hw hx ht ↦ ?_⟩
  have ha' : ∀ j, ‖a j‖ ≤ R' := fun j ↦ (ha j).trans (le_max_left R 0)
  have hw' : ‖w‖ ≤ R' := hw.trans (le_max_left R 0)
  have hx' : |x| ≤ R' := hx.trans (le_max_left R 0)
  have hx_norm : ‖(x : ℂ)‖ ≤ R' := by simpa using hx'
  have hR'0 : 0 ≤ R' := le_max_right R 0
  set z : ℂ := (x : ℂ) + Complex.I * (t : ℂ)
  have hu_add : ∀ j, ‖a j + w + (x : ℂ)‖ ≤ R₁ := fun j ↦ by
    linarith [norm_add_le (a j + w) (x : ℂ), norm_add_le (a j) w, ha' j, norm_nonneg (ω₁ + ω₂)]
  have hu_sub : ∀ j, ‖a j - (x : ℂ)‖ ≤ R₁ := fun j ↦ by
    linarith [norm_sub_le (a j) (x : ℂ), ha' j, norm_nonneg (ω₁ + ω₂)]
  have h2x : ‖(2 : ℂ) * (x : ℂ)‖ = 2 * ‖(x : ℂ)‖ := by simp
  have hu_v4 : ‖ω₁ + ω₂ - w - 2 * (x : ℂ)‖ ≤ R₁ := by
    linarith [norm_sub_le (ω₁ + ω₂ - w) (2 * (x : ℂ)), norm_sub_le (ω₁ + ω₂) w]
  have hu_u4 : ‖ω₁ + ω₂ + 2 * (x : ℂ)‖ ≤ R₁ := by
    linarith [norm_add_le (ω₁ + ω₂) (2 * (x : ℂ))]
  set α : ℂ := (∑ j : Fin 4, a j - (ω₁ + ω₂ - w)) / (ω₁ * ω₂)
  set β : ℂ := w * (2 * ∑ j : Fin 4, a j + 3 * w - 3 * (ω₁ + ω₂)) / (ω₁ * ω₂)
  have hsum_norm : ‖∑ j : Fin 4, a j‖ ≤ 4 * R' :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ha' j).trans (by simp))
  have hα_norm : ‖α‖ ≤ (4 * R' + ‖ω₁ + ω₂‖ + R') / ‖ω₁ * ω₂‖ := by
    rw [norm_div]; gcongr
    linarith [norm_sub_le (∑ j : Fin 4, a j) (ω₁ + ω₂ - w), norm_sub_le (ω₁ + ω₂) w]
  have hβ_norm : ‖β‖ ≤ R' * (8 * R' + 3 * R' + 3 * ‖ω₁ + ω₂‖) / ‖ω₁ * ω₂‖ := by
    rw [norm_div, norm_mul]; gcongr
    have h3 : ‖(2 : ℂ) * ∑ j : Fin 4, a j‖ = 2 * ‖∑ j : Fin 4, a j‖ := by simp
    have h4 : ‖(3 : ℂ) * w‖ = 3 * ‖w‖ := by simp
    have h5 : ‖(3 : ℂ) * (ω₁ + ω₂)‖ = 3 * ‖ω₁ + ω₂‖ := by simp
    linarith [norm_sub_le (2 * ∑ j : Fin 4, a j + 3 * w) (3 * (ω₁ + ω₂)),
      norm_add_le (2 * ∑ j : Fin 4, a j) (3 * w)]
  have hrem_abs : |2 * Real.pi * x * α.im + (Real.pi / 2) * β.im| ≤ M := by
    calc _ ≤ |2 * Real.pi * x * α.im| + |(Real.pi / 2) * β.im| := abs_add_le _ _
      _ = 2 * Real.pi * |x| * |α.im| + (Real.pi / 2) * |β.im| := by
            simp [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (half_pos Real.pi_pos)]
      _ ≤ 2 * Real.pi * R' * ‖α‖ + (Real.pi / 2) * ‖β‖ := by
            gcongr; exacts [Complex.abs_im_le_norm α, Complex.abs_im_le_norm β]
      _ ≤ M := by dsimp only [M]; gcongr
  have hre_expr : ((Real.pi * Complex.I / 2) * (-4 * z * α - β)).re =
      2 * Real.pi * t * α.re + (2 * Real.pi * x * α.im + (Real.pi / 2) * β.im) := by
    change ((Real.pi * Complex.I / 2) * (-4 * ((x : ℂ) + Complex.I * (t : ℂ)) * α - β)).re = _
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
  have hz_add : ∀ j, a j + w + (x : ℂ) + Complex.I * (t : ℂ) = a j + w + z := fun j ↦ by
    simp only [z]; ring
  have hz_sub : ∀ j, a j - (x : ℂ) + Complex.I * ((-t : ℝ) : ℂ) = a j - z := fun j ↦ by
    simp only [z]; push_cast; ring
  have hz_v4 : ω₁ + ω₂ - w - 2 * (x : ℂ) + Complex.I * ((-2 * t : ℝ) : ℂ) =
      ω₁ + ω₂ - w - 2 * z := by simp only [z]; push_cast; ring
  have hz_u4 : ω₁ + ω₂ + 2 * (x : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) =
      ω₁ + ω₂ + 2 * z := by simp only [z]; push_cast; ring
  have hfin : ∀ s : ℝ, |s| = 1 →
      ‖shiftProd ω₁ ω₂ a w z‖ ≤ (4 : ℝ) ^ 10 * Real.exp (s * ((Real.pi * Complex.I / 2) *
        (-4 * z * α - β)).re) →
      s * t = |t| →
      ‖shiftProd ω₁ ω₂ a w z‖ ≤ (4 : ℝ) ^ 10 * Real.exp M * Real.exp (2 * Real.pi * |t| * α.re) :=
    fun s hs hmain hst ↦ hmain.trans (by
      rw [mul_assoc ((4 : ℝ) ^ 10), ← Real.exp_add, hre_expr]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      have h1 : |s * (2 * Real.pi * x * α.im + (Real.pi / 2) * β.im)| ≤ M := by
        rwa [abs_mul, hs, one_mul]
      have h2 := le_abs_self (s * (2 * Real.pi * x * α.im + (Real.pi / 2) * β.im))
      have h3 : s * (2 * Real.pi * t * α.re) = 2 * Real.pi * |t| * α.re := by
        rw [← hst]; ring
      linarith)
  rcases le_or_gt 0 t with ht0 | ht0
  · have htT : T₀ ≤ t := by rwa [abs_of_nonneg ht0] at ht
    refine hfin 1 (by norm_num) (norm_shiftProd_of_factor_bounds hω₁_ne hω₂_ne a w z 1
      (fun j ↦ by
        have h := (hpos (a j + w + (x : ℂ)) (hu_add j) t ((le_max_right T₁ T₂).trans htT)).2.2
        rw [hz_add j] at h; simpa using h)
      (fun j ↦ by
        have h := (hneg (a j - (x : ℂ)) (hu_sub j) (-t) (by linarith [le_max_left T₁ T₂])).2.2
        rw [hz_sub j] at h; simpa using h)
      (by
        have h := (hneg (ω₁ + ω₂ - w - 2 * (x : ℂ)) hu_v4 (-2 * t)
          (by linarith [le_max_left T₁ T₂])).2.2
        rw [hz_v4] at h; simpa using h)
      (by
        have h := (hpos (ω₁ + ω₂ + 2 * (x : ℂ)) hu_u4 (2 * t)
          (by linarith [le_max_right T₁ T₂])).2.2
        rw [hz_u4] at h; simpa using h))
      (by rw [one_mul, abs_of_nonneg ht0])
  · have htT : t ≤ -T₀ := by rw [abs_of_neg ht0] at ht; linarith
    refine hfin (-1) (by norm_num) (norm_shiftProd_of_factor_bounds hω₁_ne hω₂_ne a w z (-1)
      (fun j ↦ by
        have h := (hneg (a j + w + (x : ℂ)) (hu_add j) t (by linarith [le_max_left T₁ T₂])).2.2
        rw [hz_add j] at h; simpa using h)
      (fun j ↦ by
        have h := (hpos (a j - (x : ℂ)) (hu_sub j) (-t) (by linarith [le_max_right T₁ T₂])).2.2
        rw [hz_sub j] at h; simpa using h)
      (by
        have h := (hpos (ω₁ + ω₂ - w - 2 * (x : ℂ)) hu_v4 (-2 * t)
          (by linarith [le_max_right T₁ T₂])).2.2
        rw [hz_v4] at h; simpa using h)
      (by
        have h := (hneg (ω₁ + ω₂ + 2 * (x : ℂ)) hu_u4 (2 * t)
          (by linarith [le_max_left T₁ T₂])).2.2
        rw [hz_u4] at h; simpa using h))
      (by rw [abs_of_neg ht0]; ring)

private theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ Real.exp (-(c * |t|))) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_mul_Iic hc 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun t ht ↦ by rw [abs_of_pos ht]; ring_nf) measurableSet_Ioi)

private theorem norm_le_exp_of_compact_and_tail {f : ℝ → ℂ} {T₀ C M c : ℝ}
    (hc : 0 < c) (htail : ∀ t : ℝ, T₀ ≤ |t| → ‖f t‖ ≤ C * Real.exp (-(c * |t|)))
    (hcomp : ∀ t ∈ Icc (-T₀) T₀, ‖f t‖ ≤ M) (t : ℝ) :
    ‖f t‖ ≤ max C (max M 0 * Real.exp (c * T₀)) * Real.exp (-(c * |t|)) := by
  by_cases ht : T₀ ≤ |t|
  · exact (htail t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · push Not at ht
    have h2 : ‖f t‖ ≤ max M 0 := (hcomp t (abs_le.mp ht.le)).trans (le_max_left _ _)
    have h3 : 1 ≤ Real.exp (c * T₀) * Real.exp (-(c * |t|)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    calc ‖f t‖ ≤ max M 0 * (Real.exp (c * T₀) * Real.exp (-(c * |t|))) :=
          (by linarith : ‖f t‖ ≤ max M 0 * 1).trans
            (mul_le_mul_of_nonneg_left h3 (le_max_right _ _))
      _ ≤ max C (max M 0 * Real.exp (c * T₀)) * Real.exp (-(c * |t|)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

private theorem continuous_shiftProd_vertical {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) {a : Fin 4 → ℂ} {w : ℂ} {x : ℝ}
    (h1 : ∀ j, 0 < (a j + w).re + x) (h2 : ∀ j, 0 < (a j).re - x)
    (h3 : 0 < (ω₁ + ω₂ - w).re - 2 * x) (h4 : 0 < (ω₁ + ω₂).re + 2 * x) :
    Continuous (fun t : ℝ ↦ shiftProd ω₁ ω₂ a w ((x : ℂ) + Complex.I * (t : ℂ))) := by
  have hcont : ∀ (u c : ℂ), 0 < u.re → c.re = 0 →
      Continuous (fun t : ℝ ↦ hyperbolicGammaMer (u + c * (t : ℂ)) ω₁ ω₂) := fun u c hu hc ↦
    continuous_iff_continuousAt.mpr fun t ↦
      (differentiableAt_hyperbolicGammaMer hω (not_mem_hyperbolicGammaPoles_of_re_pos hω₁ hω₂
        (by simpa [Complex.add_re, Complex.mul_re, hc] using hu))).continuousAt.comp_of_eq
        (by fun_prop) rfl
  have hterm : ∀ j : Fin 4, Continuous (fun t : ℝ ↦
      hyperbolicGammaMer (a j + w + ((x : ℂ) + Complex.I * (t : ℂ))) ω₁ ω₂ *
      hyperbolicGammaMer (a j - ((x : ℂ) + Complex.I * (t : ℂ))) ω₁ ω₂) := fun j ↦
    Continuous.mul
      ((hcont (a j + w + (x : ℂ)) Complex.I
          (by simpa [Complex.add_re] using h1 j) Complex.I_re).congr fun t ↦ by congr 1; ring)
      ((hcont (a j - (x : ℂ)) (-Complex.I)
          (by simpa [Complex.sub_re] using h2 j) (by simp)).congr fun t ↦ by congr 1; ring)
  simp only [shiftProd, Fin.prod_univ_four]
  refine ((((((hterm 0).mul (hterm 1)).mul (hterm 2)).mul (hterm 3)).mul ?_).mul ?_)
  · exact (hcont (ω₁ + ω₂ - w - 2 * (x : ℂ)) (-2 * Complex.I)
      (by simpa [Complex.sub_re] using h3) (by simp)).congr fun t ↦ by congr 1; ring
  · exact (hcont (ω₁ + ω₂ + 2 * (x : ℂ)) (2 * Complex.I)
      (by simpa [Complex.add_re] using h4) (by simp)).congr fun t ↦ by congr 1; ring

private theorem integrable_shiftProd_vertical {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) {a : Fin 4 → ℂ} {w : ℂ} {x : ℝ}
    (h1 : ∀ j, 0 < (a j + w).re + x) (h2 : ∀ j, 0 < (a j).re - x)
    (h3 : 0 < (ω₁ + ω₂ - w).re - 2 * x) (h4 : 0 < (ω₁ + ω₂).re + 2 * x)
    (hsum : ((∑ j : Fin 4, a j - (ω₁ + ω₂ - w)) / (ω₁ * ω₂)).re < 0) :
    Integrable (fun t : ℝ ↦ shiftProd ω₁ ω₂ a w ((x : ℂ) + Complex.I * (t : ℂ))) := by
  have hcont := continuous_shiftProd_vertical hω hω₁ hω₂ h1 h2 h3 h4
  set R : ℝ := (∑ j : Fin 4, ‖a j‖) + ‖w‖ + |x|
  rcases norm_shiftProd_le_exp hω hω₁ hω₂ R with ⟨T₀, _, C, _, hbd⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T₀) (b := T₀)).exists_bound_of_continuousOn
    hcont.continuousOn
  set ε : ℝ := -((∑ j : Fin 4, a j - (ω₁ + ω₂ - w)) / (ω₁ * ω₂)).re
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hπε : 0 < 2 * Real.pi * ε := by positivity
  refine ((integrable_exp_neg_mul_abs hπε).const_mul
    (max C (max M 0 * Real.exp (2 * Real.pi * ε * T₀)))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦
      norm_le_exp_of_compact_and_tail hπε (fun t ht ↦ ?_) hM t)
  have hle := hbd a w x t
    (fun j ↦ by
      have hj := Finset.single_le_sum (fun k _ ↦ norm_nonneg (a k)) (Finset.mem_univ j)
      linarith [norm_nonneg w, abs_nonneg x])
    (by linarith [Finset.sum_nonneg (s := Finset.univ) (fun k _ ↦ norm_nonneg (a k)),
      abs_nonneg x])
    (by linarith [Finset.sum_nonneg (s := Finset.univ) (fun k _ ↦ norm_nonneg (a k)),
      norm_nonneg w]) ht
  rwa [show 2 * Real.pi * |t| * ((∑ j : Fin 4, a j - (ω₁ + ω₂ - w)) / (ω₁ * ω₂)).re =
    -(2 * Real.pi * ε * |t|) by dsimp only [ε]; ring] at hle

/-- Integrability of the hyperbolic beta kernel along the imaginary axis `z = i t`. -/
theorem integrable_hyperbolicBetaKernel {ω₁ ω₂ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im)
    (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re) {a : Fin 4 → ℂ}
    (ha_re : ∀ j : Fin 4, 0 < (a j).re)
    (ha_sum : ((∑ j : Fin 4, a j - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0) :
    Integrable (fun t : ℝ ↦ hyperbolicBetaKernel ω₁ ω₂ a (Complex.I * (t : ℂ))) := by
  have hker_eq : (fun t : ℝ ↦ hyperbolicBetaKernel ω₁ ω₂ a (Complex.I * (t : ℂ))) =
      fun t : ℝ ↦ shiftProd ω₁ ω₂ a 0 ((0 : ℝ) + Complex.I * (t : ℂ)) /
        (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)) := by
    ext t; simp [hyperbolicBetaKernel_apply, shiftProd]
  rw [hker_eq]
  exact (integrable_shiftProd_vertical hω_im hω₁_re hω₂_re
    (fun j ↦ by simpa using ha_re j) (fun j ↦ by simpa using ha_re j)
    (by simp; linarith) (by simp; linarith) (by simpa using ha_sum)).div_const _

/-- Holomorphicity of `hyperbolicBetaRHS` along any affine complex line in the convergence
domain. -/
theorem differentiableOn_hyperbolicBetaRHS_line {ω₁ ω₂ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im)
    (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re) (b d : Fin 4 → ℂ) :
    DifferentiableOn ℂ (fun ζ : ℂ ↦ hyperbolicBetaRHS ω₁ ω₂ (fun j ↦ b j + ζ * d j))
      { ζ : ℂ | (∀ j : Fin 4, 0 < (b j + ζ * d j).re) ∧
        ((∑ j : Fin 4, (b j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 } := by
  intro ζ ⟨hre, hsum⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  have hpair : ∀ j k : Fin 4, DifferentiableAt ℂ (fun w : ℂ ↦
      hyperbolicGammaMer ((b j + w * d j) + (b k + w * d k)) ω₁ ω₂) ζ := fun j k ↦
    (differentiableAt_hyperbolicGammaMer hω_im (not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re
      (by rw [Complex.add_re]; linarith [hre j, hre k]))).comp ζ (by fun_prop)
  have hsum_diff : DifferentiableAt ℂ (fun w : ℂ ↦
      hyperbolicGammaMer (ω₁ + ω₂ - ∑ j : Fin 4, (b j + w * d j)) ω₁ ω₂) ζ :=
    (differentiableAt_hyperbolicGammaMer hω_im (not_mem_hyperbolicGammaPoles_of_re_div_mul_pos
      hω₁_re hω₂_re (by
        rw [show (ω₁ + ω₂ - ∑ j : Fin 4, (b j + ζ * d j)) / (ω₁ * ω₂) =
          -((∑ j : Fin 4, (b j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)) by ring, Complex.neg_re]
        linarith))).comp ζ (by simp only [Fin.sum_univ_four]; fun_prop)
  simp only [hyperbolicBetaRHS_def, prod_Ioi_fin4]
  exact ((((((hpair 0 1).mul (hpair 0 2)).mul (hpair 0 3)).mul (hpair 1 2)).mul
    (hpair 1 3)).mul (hpair 2 3)).mul hsum_diff

private theorem isOpen_lineDom (ω₁ ω₂ : ℂ) (b d : Fin 4 → ℂ) :
    IsOpen { ζ : ℂ | (∀ j : Fin 4, 0 < (b j + ζ * d j).re) ∧
      ((∑ j : Fin 4, (b j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 } := by
  have h1 : IsOpen { ζ : ℂ | ∀ j : Fin 4, 0 < (b j + ζ * d j).re } := by
    rw [show { ζ : ℂ | ∀ j : Fin 4, 0 < (b j + ζ * d j).re } =
      ⋂ j : Fin 4, { ζ : ℂ | 0 < (b j + ζ * d j).re } by ext; simp]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (by fun_prop)
  have hφ : Continuous (fun ζ : ℂ ↦
      ((∑ j : Fin 4, (b j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re) := by
    simp only [Fin.sum_univ_four]; fun_prop
  exact h1.inter (isOpen_lt hφ continuous_const)

private theorem differentiableAt_hyperbolicBetaKernel_line {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) (b d : Fin 4 → ℂ) (t : ℝ) {ζ : ℂ}
    (hre : ∀ j : Fin 4, 0 < (b j + ζ * d j).re) :
    DifferentiableAt ℂ (fun w : ℂ ↦
      hyperbolicBetaKernel ω₁ ω₂ (fun j ↦ b j + w * d j) (Complex.I * t)) ζ := by
  have hpair : ∀ j : Fin 4, DifferentiableAt ℂ (fun w : ℂ ↦
      hyperbolicGammaMer (b j + w * d j + Complex.I * t) ω₁ ω₂ *
      hyperbolicGammaMer (b j + w * d j - Complex.I * t) ω₁ ω₂) ζ := fun j ↦
    DifferentiableAt.mul
      ((differentiableAt_hyperbolicGammaMer hω (not_mem_hyperbolicGammaPoles_of_re_pos
        hω₁ hω₂ (by simpa [Complex.add_re, Complex.mul_re] using hre j))).comp ζ (by fun_prop))
      ((differentiableAt_hyperbolicGammaMer hω (not_mem_hyperbolicGammaPoles_of_re_pos
        hω₁ hω₂ (by simpa [Complex.sub_re, Complex.mul_re] using hre j))).comp ζ (by fun_prop))
  simp only [hyperbolicBetaKernel_apply, Fin.prod_univ_four]
  exact ((((((hpair 0).mul (hpair 1)).mul (hpair 2)).mul (hpair 3)).mul
    (differentiableAt_const _)).mul (differentiableAt_const _)).div_const _

private theorem continuousOn_hyperbolicBetaKernel_line {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) (b d : Fin 4 → ℂ) {K : Set ℂ}
    (hK : ∀ ζ ∈ K, ∀ j : Fin 4, 0 < (b j + ζ * d j).re) :
    ContinuousOn (fun p : ℂ × ℝ ↦
      hyperbolicBetaKernel ω₁ ω₂ (fun j ↦ b j + p.1 * d j) (Complex.I * p.2)) (K ×ˢ univ) := by
  intro p ⟨hpK, _⟩
  have hre := hK p.1 hpK
  refine ContinuousAt.continuousWithinAt ?_
  have hpair : ∀ j : Fin 4, ContinuousAt (fun q : ℂ × ℝ ↦
      hyperbolicGammaMer (b j + q.1 * d j + Complex.I * q.2) ω₁ ω₂ *
      hyperbolicGammaMer (b j + q.1 * d j - Complex.I * q.2) ω₁ ω₂) p := fun j ↦
    ContinuousAt.mul
      ((differentiableAt_hyperbolicGammaMer hω (not_mem_hyperbolicGammaPoles_of_re_pos
        hω₁ hω₂ (by simpa [Complex.add_re, Complex.mul_re] using hre j))).continuousAt.comp
        (by fun_prop))
      ((differentiableAt_hyperbolicGammaMer hω (not_mem_hyperbolicGammaPoles_of_re_pos
        hω₁ hω₂ (by simpa [Complex.sub_re, Complex.mul_re] using hre j))).continuousAt.comp
        (by fun_prop))
  have hc1 : ContinuousAt (fun q : ℂ × ℝ ↦
      hyperbolicGammaMer (ω₁ + ω₂ - 2 * (Complex.I * q.2)) ω₁ ω₂) p :=
    (differentiableAt_hyperbolicGammaMer hω (not_mem_hyperbolicGammaPoles_of_re_pos hω₁ hω₂
      (by simp [Complex.sub_re, Complex.add_re, Complex.mul_re]; linarith))).continuousAt.comp
      (by fun_prop)
  have hc2 : ContinuousAt (fun q : ℂ × ℝ ↦
      hyperbolicGammaMer (ω₁ + ω₂ + 2 * (Complex.I * q.2)) ω₁ ω₂) p :=
    (differentiableAt_hyperbolicGammaMer hω (not_mem_hyperbolicGammaPoles_of_re_pos hω₁ hω₂
      (by simp [Complex.add_re, Complex.mul_re]; linarith))).continuousAt.comp (by fun_prop)
  simp only [hyperbolicBetaKernel_apply, Fin.prod_univ_four]
  exact ((((((hpair 0).mul (hpair 1)).mul (hpair 2)).mul (hpair 3)).mul hc1).mul hc2).div_const _

private theorem differentiableAt_integral_of_exp_bound {F : ℂ → ℝ → ℂ} {ζ₀ : ℂ} {r B c : ℝ}
    (hr : 0 < r) (hc : 0 < c)
    (hdiff : ∀ t : ℝ, ∀ ζ ∈ Metric.closedBall ζ₀ (2 * r), DifferentiableAt ℂ (fun w ↦ F w t) ζ)
    (hcont : ∀ ζ ∈ Metric.closedBall ζ₀ (2 * r), Continuous (F ζ))
    (hbd : ∀ ζ ∈ Metric.closedBall ζ₀ (2 * r), ∀ t : ℝ, ‖F ζ t‖ ≤ B * Real.exp (-(c * |t|)))
    (hint0 : Integrable (F ζ₀)) :
    DifferentiableAt ℂ (fun ζ ↦ ∫ t : ℝ, F ζ t) ζ₀ := by
  have hmemK : ∀ {ζ : ℂ}, ζ ∈ Metric.ball ζ₀ r → ζ ∈ Metric.closedBall ζ₀ (2 * r) := fun hζ ↦
    Metric.mem_closedBall.mpr (by linarith [Metric.mem_ball.mp hζ])
  have hζ₀K : ζ₀ ∈ Metric.closedBall ζ₀ (2 * r) := Metric.mem_closedBall_self (by positivity)
  have hF'_bd : ∀ t : ℝ, ∀ ζ ∈ Metric.ball ζ₀ r,
      ‖deriv (fun w ↦ F w t) ζ‖ ≤ (B / r) * Real.exp (-(c * |t|)) := fun t ζ hζ ↦ by
    have hcb : Metric.closedBall ζ r ⊆ Metric.closedBall ζ₀ (2 * r) := fun w hw ↦
      Metric.mem_closedBall.mpr
        (by linarith [dist_triangle w ζ ζ₀, Metric.mem_closedBall.mp hw, Metric.mem_ball.mp hζ])
    have hd : DifferentiableOn ℂ (fun w ↦ F w t) (Metric.closedBall ζ r) :=
      fun w hw ↦ (hdiff t w (hcb hw)).differentiableWithinAt
    simpa only [mul_div_assoc, div_mul_eq_mul_div] using
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
        ⟨hd.mono Metric.ball_subset_closedBall,
          hd.continuousOn.mono (by rw [closure_ball ζ hr.ne'])⟩
        (fun w hw ↦ hbd w (hcb (Metric.sphere_subset_closedBall hw)) t)
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ deriv (fun w ↦ F w t) ζ₀) volume := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    have hlim : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ ((n + N + 1 : ℂ)) *
        (F (ζ₀ + ((n + N + 1 : ℂ))⁻¹) t - F ζ₀ t)) atTop (𝓝 (deriv (fun w ↦ F w t) ζ₀)) := by
      intro t
      have hd := hasDerivAt_iff_tendsto_slope_zero.mp (hdiff t ζ₀ hζ₀K).hasDerivAt
      have hreal : Tendsto (fun n : ℕ ↦ (((n + N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
          ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat N)))
      have htend : Tendsto (fun n : ℕ ↦ ((n + N + 1 : ℂ))⁻¹) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ inv_ne_zero (by
          exact_mod_cast Nat.succ_ne_zero (n + N))⟩
        have hcomp := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
        rw [Complex.ofReal_zero] at hcomp
        exact hcomp.congr fun n ↦ by simp [Function.comp_apply]
      exact (hd.comp htend).congr fun n ↦ by simp [smul_eq_mul, inv_inv]
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) (Eventually.of_forall hlim)
    have hmem : ζ₀ + ((n + N + 1 : ℂ))⁻¹ ∈ Metric.closedBall ζ₀ (2 * r) :=
      Metric.mem_closedBall.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_inv,
          show ‖((n + N + 1 : ℂ))‖ = (n + N + 1 : ℝ) by
            have h1 : (n + N + 1 : ℂ) = (((n + N + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
            rw [h1, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]; push_cast; rfl]
        have hle : ((n + N + 1 : ℝ))⁻¹ ≤ ((N + 1 : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith [one_div ((N : ℝ) + 1) ▸ hN])
    exact (continuous_const.mul ((hcont _ hmem).sub (hcont ζ₀ hζ₀K))).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ζ₀ hr)
    (eventually_of_mem (Metric.ball_mem_nhds ζ₀ hr) fun ζ hζ ↦
      (hcont ζ (hmemK hζ)).aestronglyMeasurable)
    hint0 hF'_meas (Eventually.of_forall fun t ζ hζ ↦ hF'_bd t ζ hζ)
    ((integrable_exp_neg_mul_abs hc).const_mul (B / r))
    (Eventually.of_forall fun t ζ hζ ↦ (hdiff t ζ (hmemK hζ)).hasDerivAt)).2.differentiableAt

private theorem exists_exp_bound_hyperbolicBetaKernel_line {ω₁ ω₂ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im)
    (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re) (b d : Fin 4 → ℂ) {ζ₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hK_sub : ∀ ζ ∈ Metric.closedBall ζ₀ (2 * r), (∀ j : Fin 4, 0 < (b j + ζ * d j).re) ∧
      ((∑ j : Fin 4, (b j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0) :
    ∃ B c : ℝ, 0 < c ∧
      (∀ ζ ∈ Metric.closedBall ζ₀ (2 * r), Continuous (fun t : ℝ ↦
        hyperbolicBetaKernel ω₁ ω₂ (fun j ↦ b j + ζ * d j) (Complex.I * t))) ∧
      (∀ ζ ∈ Metric.closedBall ζ₀ (2 * r), ∀ t : ℝ,
        ‖hyperbolicBetaKernel ω₁ ω₂ (fun j ↦ b j + ζ * d j) (Complex.I * t)‖ ≤
          B * Real.exp (-(c * |t|))) := by
  let φ : ℂ → ℝ := fun ζ ↦ ((∑ j : Fin 4, (b j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re
  have hφ_cont : Continuous φ := by dsimp only [φ]; simp only [Fin.sum_univ_four]; fun_prop
  have hK_compact : IsCompact (Metric.closedBall ζ₀ (2 * r)) := isCompact_closedBall ζ₀ (2 * r)
  obtain ⟨ζ_max, hζ_max_mem, hζ_max⟩ := hK_compact.exists_isMaxOn
    ⟨ζ₀, Metric.mem_closedBall_self (by positivity)⟩ hφ_cont.continuousOn
  let ε : ℝ := -φ ζ_max
  have hε : 0 < ε := neg_pos.mpr (hK_sub ζ_max hζ_max_mem).2
  have hπε : 0 < 2 * Real.pi * ε := by positivity
  let R : ℝ := ∑ j : Fin 4, (‖b j‖ + (‖ζ₀‖ + 2 * r) * ‖d j‖)
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun k _ ↦ by positivity
  have hR_bd : ∀ ζ ∈ Metric.closedBall ζ₀ (2 * r), ∀ j : Fin 4, ‖b j + ζ * d j‖ ≤ R := by
    intro ζ hζ j
    have hζ_norm : ‖ζ‖ ≤ ‖ζ₀‖ + 2 * r := by
      linarith [norm_sub_norm_le ζ ζ₀, mem_closedBall_iff_norm.mp hζ]
    have hterm : ‖b j + ζ * d j‖ ≤ ‖b j‖ + (‖ζ₀‖ + 2 * r) * ‖d j‖ :=
      (norm_add_le _ _).trans (by
        rw [norm_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hζ_norm (norm_nonneg (d j))))
    exact hterm.trans
      (Finset.single_le_sum (f := fun k : Fin 4 ↦ ‖b k‖ + (‖ζ₀‖ + 2 * r) * ‖d k‖)
        (fun k _ ↦ by positivity) (Finset.mem_univ j))
  have hF_cont_joint := continuousOn_hyperbolicBetaKernel_line hω_im hω₁_re hω₂_re b d
    (K := Metric.closedBall ζ₀ (2 * r)) fun ζ hζ ↦ (hK_sub ζ hζ).1
  rcases norm_shiftProd_le_exp hω_im hω₁_re hω₂_re R with ⟨T₀, _, C, hC, hbd⟩
  obtain ⟨M, hM⟩ := (hK_compact.prod (isCompact_Icc (a := -T₀) (b := T₀))
    ).exists_bound_of_continuousOn (hF_cont_joint.mono (Set.prod_mono_right (Set.subset_univ _)))
  let D : ℝ := ‖2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)‖
  refine ⟨max (C / D) (max M 0 * Real.exp (2 * Real.pi * ε * T₀)), 2 * Real.pi * ε, hπε,
    fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have hc := hF_cont_joint.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ ↦ ⟨hζ, trivial⟩)
    exact hc
  · refine norm_le_exp_of_compact_and_tail hπε (fun t ht ↦ ?_) (fun t ht ↦ hM (ζ, t) ⟨hζ, ht⟩)
    have hsp := hbd (fun j ↦ b j + ζ * d j) 0 0 t (hR_bd ζ hζ)
      (by simpa only [norm_zero] using hR_nonneg)
      (by simpa only [abs_zero] using hR_nonneg) ht
    simp only [sub_zero] at hsp
    have hφ_le : φ ζ ≤ -ε := by
      have hle : φ ζ ≤ φ ζ_max := hζ_max hζ; dsimp only [ε]; linarith
    have hexp_le : Real.exp (2 * Real.pi * |t| * φ ζ) ≤
        Real.exp (-(2 * Real.pi * ε * |t|)) := by
      refine Real.exp_le_exp.mpr ?_
      calc 2 * Real.pi * |t| * φ ζ ≤ 2 * Real.pi * |t| * (-ε) :=
            mul_le_mul_of_nonneg_left hφ_le (by positivity)
        _ = -(2 * Real.pi * ε * |t|) := by ring
    have hFeq : ‖hyperbolicBetaKernel ω₁ ω₂ (fun j ↦ b j + ζ * d j) (Complex.I * t)‖ =
        ‖shiftProd ω₁ ω₂ (fun j ↦ b j + ζ * d j) 0 ((0 : ℝ) + Complex.I * t)‖ / D := by
      simp only [hyperbolicBetaKernel_apply, shiftProd, D, norm_div, Complex.ofReal_zero,
        zero_add, add_zero, sub_zero]
    rw [hFeq]
    by_cases hD : D = 0
    · simp [hD]
    · have hDpos : 0 < D := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hD)
      rw [div_le_iff₀ hDpos, div_mul_eq_mul_div, div_mul_cancel₀ _ hD]
      exact hsp.trans (mul_le_mul_of_nonneg_left hexp_le hC.le)

/-- Holomorphicity of `hyperbolicBetaIntegralVal` along any affine complex line in the convergence
domain, proved via Cauchy's derivative bound and dominated differentiation under the integral. -/
theorem differentiableOn_hyperbolicBetaIntegralVal_line {ω₁ ω₂ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im)
    (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re) (b d : Fin 4 → ℂ) :
    DifferentiableOn ℂ (fun ζ : ℂ ↦ hyperbolicBetaIntegralVal ω₁ ω₂ (fun j ↦ b j + ζ * d j))
      { ζ : ℂ | (∀ j : Fin 4, 0 < (b j + ζ * d j).re) ∧
        ((∑ j : Fin 4, (b j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 } := by
  intro ζ₀ hζ₀
  refine DifferentiableAt.differentiableWithinAt ?_
  simp_rw [hyperbolicBetaIntegralVal_def]
  obtain ⟨r₂, hr₂_pos, hball₂⟩ := Metric.isOpen_iff.mp (isOpen_lineDom ω₁ ω₂ b d) ζ₀ hζ₀
  have hr : 0 < r₂ / 3 := by positivity
  have hK_sub : ∀ ζ ∈ Metric.closedBall ζ₀ (2 * (r₂ / 3)),
      (∀ j : Fin 4, 0 < (b j + ζ * d j).re) ∧
        ((∑ j : Fin 4, (b j + ζ * d j) - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 := fun ζ hζ ↦
    hball₂ (Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hζ]))
  obtain ⟨B, c, hc, hcont, hbd⟩ := exists_exp_bound_hyperbolicBetaKernel_line
    hω_im hω₁_re hω₂_re b d hr hK_sub
  exact differentiableAt_integral_of_exp_bound hr hc
    (fun t ζ hζ ↦ differentiableAt_hyperbolicBetaKernel_line hω_im hω₁_re hω₂_re b d t
      (hK_sub ζ hζ).1)
    hcont hbd (integrable_hyperbolicBetaKernel hω_im hω₁_re hω₂_re hζ₀.1 hζ₀.2)

/-! ### Section 3: Sine Identity, Contour Shift, and Period Difference Equations -/

/-- Four-variable trigonometric sine identity driving the period difference equations of the
hyperbolic beta integral. -/
theorem sin_four_prod_identity (ω : ℂ) (a : Fin 4 → ℂ) (z : ℂ) :
    (∏ j : Fin 4, 2 * Complex.sin (Real.pi * (a j + z) / ω)) -
      (∏ j : Fin 4, 2 * Complex.sin (Real.pi * (a j - z) / ω)) +
      (2 * Complex.sin (Real.pi * (2 * z) / ω)) *
        (2 * Complex.sin (Real.pi * (∑ j : Fin 4, a j) / ω)) *
        (2 * Complex.sin (Real.pi * (a 0 + z) / ω)) *
        (2 * Complex.sin (Real.pi * (a 0 - z) / ω)) =
    (2 * Complex.sin (Real.pi * (2 * z) / ω)) *
      (2 * Complex.sin (Real.pi * (a 0 + a 1) / ω)) *
      (2 * Complex.sin (Real.pi * (a 0 + a 2) / ω)) *
      (2 * Complex.sin (Real.pi * (a 0 + a 3) / ω)) := by
  have hsin : ∀ w : ℂ, 2 * Complex.sin (Real.pi * w / ω) =
      -Complex.I * (Complex.exp (Complex.I * Real.pi * w / ω) -
        (Complex.exp (Complex.I * Real.pi * w / ω))⁻¹) := fun w ↦ by
    rw [Complex.sin, ← Complex.exp_neg,
      show Real.pi * w / ω * Complex.I = Complex.I * Real.pi * w / ω by ring,
      show -(Real.pi * w / ω) * Complex.I = -(Complex.I * Real.pi * w / ω) by ring]; ring
  set u : Fin 4 → ℂ := fun j ↦ Complex.exp (Complex.I * Real.pi * a j / ω)
  set x : ℂ := Complex.exp (Complex.I * Real.pi * z / ω)
  have hu : ∀ j, u j ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  have hx : x ≠ 0 := Complex.exp_ne_zero _
  have hexp_add : ∀ j, Complex.exp (Complex.I * Real.pi * (a j + z) / ω) = u j * x := fun j ↦ by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_sub : ∀ j, Complex.exp (Complex.I * Real.pi * (a j - z) / ω) = u j * x⁻¹ := fun j ↦ by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have hexp_2z : Complex.exp (Complex.I * Real.pi * (2 * z) / ω) = x ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hexp_sum : Complex.exp (Complex.I * Real.pi * (∑ j : Fin 4, a j) / ω) =
      u 0 * u 1 * u 2 * u 3 := by simp only [Fin.sum_univ_four, u, ← Complex.exp_add]; congr 1; ring
  have hexp_pair : ∀ k : Fin 4, Complex.exp (Complex.I * Real.pi * (a 0 + a k) / ω) =
      u 0 * u k := fun k ↦ by rw [← Complex.exp_add]; congr 1; ring
  simp only [Fin.prod_univ_four, hsin, hexp_add, hexp_sub, hexp_2z, hexp_sum, hexp_pair]
  field_simp [hu 0, hu 1, hu 2, hu 3, hx]; ring

private theorem integral_vertical_zero_of_contour_shift {f : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hdiff : DifferentiableOn ℂ f { z : ℂ | -c ≤ z.re ∧ z.re ≤ 0 })
    (hdecay : ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ Icc (-c) 0, ∀ t : ℝ, T₀ ≤ |t| →
        ‖f ((x : ℂ) + Complex.I * (t : ℂ))‖ ≤ C * Real.exp (-(ε * |t|)))
    (hint0 : Integrable (fun t : ℝ ↦ f (Complex.I * (t : ℂ))))
    (hintc : Integrable (fun t : ℝ ↦ f ((-c : ℂ) + Complex.I * (t : ℂ))))
    (hzero : (∫ t : ℝ, f ((-c : ℂ) + Complex.I * (t : ℂ))) = 0) :
    (∫ t : ℝ, f (Complex.I * (t : ℂ))) = 0 := by
  rcases hdecay with ⟨T₀, _, C, _, ε, hε, hbd⟩
  have hrect : ∀ T : ℝ, 0 < T →
      Complex.I • (∫ y : ℝ in (-T)..T, f (Complex.I * (y : ℂ))) =
        Complex.I • (∫ y : ℝ in (-T)..T, f ((-c : ℂ) + Complex.I * (y : ℂ))) +
          (∫ x : ℝ in (-c)..0, f ((x : ℂ) + Complex.I * (T : ℂ))) -
          (∫ x : ℝ in (-c)..0, f ((x : ℂ) + Complex.I * ((-T : ℝ) : ℂ))) := fun T _ ↦ by
    have hsub : (uIcc (-c) 0 ×ℂ uIcc (-T) T) ⊆ { z : ℂ | -c ≤ z.re ∧ z.re ≤ 0 } := fun z hz ↦ by
      have hre := hz.1; rwa [uIcc_of_le (by linarith : -c ≤ 0)] at hre
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((-c : ℂ) + (-T : ℂ) * Complex.I) ((0 : ℂ) + (T : ℂ) * Complex.I)
      (hdiff.mono (by
        simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hsub))
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, neg_zero] at hcauchy
    have h1 : (∫ x : ℝ in (-c)..0, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) =
        ∫ x : ℝ in (-c)..0, f ((x : ℂ) + Complex.I * ((-T : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun x _ ↦ by congr 1; ring
    have h2 : (∫ x : ℝ in (-c)..0, f ((x : ℂ) + (T : ℂ) * Complex.I)) =
        ∫ x : ℝ in (-c)..0, f ((x : ℂ) + Complex.I * (T : ℂ)) :=
      intervalIntegral.integral_congr fun x _ ↦ by congr 1; ring
    have h3 : (∫ y : ℝ in (-T)..T, f (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in (-T)..T, f (Complex.I * (y : ℂ)) :=
      intervalIntegral.integral_congr fun y _ ↦ by congr 1; push_cast; ring
    have h4 : (∫ y : ℝ in (-T)..T, f (((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in (-T)..T, f ((-c : ℂ) + Complex.I * (y : ℂ)) :=
      intervalIntegral.integral_congr fun y _ ↦ by congr 1; push_cast; ring
    rw [h1, h2, h3, h4] at hcauchy; linear_combination hcauchy
  have htend0 :=
    (intervalIntegral_tendsto_integral hint0 tendsto_neg_atTop_atBot tendsto_id).const_smul
      Complex.I
  have htendc : Tendsto
      (fun T : ℝ ↦ Complex.I • ∫ y : ℝ in (-T)..T, f ((-c : ℂ) + Complex.I * (y : ℂ)))
      atTop (𝓝 0) := by
    simpa [hzero] using
      (intervalIntegral_tendsto_integral hintc tendsto_neg_atTop_atBot tendsto_id).const_smul
        Complex.I
  have htend_horiz : ∀ σ : ℝ, |σ| = 1 → Tendsto
      (fun T : ℝ ↦ ∫ x : ℝ in (-c)..0, f ((x : ℂ) + Complex.I * ((σ * T : ℝ) : ℂ)))
      atTop (𝓝 0) := by
    intro σ hσ
    have hexp_zero : Tendsto (fun T : ℝ ↦ C * Real.exp (-(ε * T)) * |0 - (-c)|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ -(ε * T)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hε)
      simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul C).mul_const |0 - (-c)|
    refine squeeze_zero_norm' ?_ hexp_zero
    filter_upwards [eventually_ge_atTop (max T₀ 1)] with T hT
    have hTpos : 0 ≤ T := by linarith [le_max_right T₀ 1]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [uIoc_of_le (by linarith : -c ≤ 0)] at hx
    have habs : |σ * T| = T := by rw [abs_mul, hσ, one_mul, abs_of_nonneg hTpos]
    simpa [habs] using hbd x ⟨hx.1.le, hx.2⟩ (σ * T) (by rw [habs]; linarith [le_max_left T₀ 1])
  have htend_rhs : Tendsto (fun T : ℝ ↦ Complex.I • ∫ y : ℝ in (-T)..T, f (Complex.I * (y : ℂ)))
      atTop (𝓝 0) := by
    have htop := htend_horiz 1 (by norm_num); simp only [one_mul] at htop
    have hbot := htend_horiz (-1) (by norm_num); simp only [neg_one_mul] at hbot
    have hsum : Tendsto (fun T : ℝ ↦
        Complex.I • (∫ y : ℝ in (-T)..T, f ((-c : ℂ) + Complex.I * (y : ℂ))) +
          (∫ x : ℝ in (-c)..0, f ((x : ℂ) + Complex.I * (T : ℂ))) -
          (∫ x : ℝ in (-c)..0, f ((x : ℂ) + Complex.I * ((-T : ℝ) : ℂ)))) atTop (𝓝 0) := by
      simpa using (htendc.add htop).sub hbot
    exact hsum.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; exact (hrect T hT).symm)
  simpa [Complex.I_ne_zero] using tendsto_nhds_unique htend0 htend_rhs

private theorem shiftProd_differentiableOn_strip {ω₁ ω₂ : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) {a : Fin 4 → ℂ} {w : ℂ} {c : ℝ}
    (ha : ∀ j, 0 < (a j).re) (h1 : ∀ j, 0 < (a j + w).re - c)
    (h3 : 0 < (ω₁ + ω₂ - w).re) (h4 : 0 < (ω₁ + ω₂).re - 2 * c) :
    DifferentiableOn ℂ (fun z : ℂ ↦ shiftProd ω₁ ω₂ a w z)
      { z : ℂ | -c ≤ z.re ∧ z.re ≤ 0 } := by
  simp only [Complex.sub_re, Complex.add_re] at h3 h4
  intro z ⟨hz_lo, hz_hi⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  have hpair : ∀ j : Fin 4, DifferentiableAt ℂ (fun u : ℂ ↦
      hyperbolicGammaMer (a j + w + u) ω₁ ω₂ * hyperbolicGammaMer (a j - u) ω₁ ω₂) z := fun j ↦
    DifferentiableAt.mul
      ((differentiableAt_hyperbolicGammaMer hω (not_mem_hyperbolicGammaPoles_of_re_pos hω₁ hω₂
        (by rw [Complex.add_re]; linarith [h1 j]))).comp z (by fun_prop))
      ((differentiableAt_hyperbolicGammaMer hω (not_mem_hyperbolicGammaPoles_of_re_pos hω₁ hω₂
        (by rw [Complex.sub_re]; linarith [ha j]))).comp z (by fun_prop))
  have hd3 : DifferentiableAt ℂ (fun u ↦ hyperbolicGammaMer (ω₁ + ω₂ - w - 2 * u) ω₁ ω₂) z :=
    (differentiableAt_hyperbolicGammaMer hω (not_mem_hyperbolicGammaPoles_of_re_pos hω₁ hω₂
      (by simp [Complex.sub_re, Complex.add_re, Complex.mul_re]; linarith))).comp z (by fun_prop)
  have hd4 : DifferentiableAt ℂ (fun u ↦ hyperbolicGammaMer (ω₁ + ω₂ + 2 * u) ω₁ ω₂) z :=
    (differentiableAt_hyperbolicGammaMer hω (not_mem_hyperbolicGammaPoles_of_re_pos hω₁ hω₂
      (by simp [Complex.add_re, Complex.mul_re]; linarith))).comp z (by fun_prop)
  simp only [shiftProd, Fin.prod_univ_four]
  exact (((((hpair 0).mul (hpair 1)).mul (hpair 2)).mul (hpair 3)).mul hd3).mul hd4

private theorem sin_pi_sub_div {w ω : ℂ} (hω : ω ≠ 0) :
    Complex.sin (Real.pi * (ω - w) / ω) = Complex.sin (Real.pi * w / ω) := by
  have heq : Real.pi * (ω - w) / ω = Real.pi - Real.pi * w / ω := by field_simp [hω]
  rw [heq]; exact Complex.sin_pi_sub _

private theorem sin_pi_add_div {w ω : ℂ} (hω : ω ≠ 0) :
    Complex.sin (Real.pi * (ω + w) / ω) = -Complex.sin (Real.pi * w / ω) := by
  have heq : Real.pi * (ω + w) / ω = Real.pi * w / ω + Real.pi := by field_simp [hω]; ring
  rw [heq]; exact Complex.sin_add_pi _

private theorem integral_odd_eq_zero {g : ℝ → ℂ} (hodd : ∀ t : ℝ, g (-t) = -g t) :
    (∫ t : ℝ, g t) = 0 := by
  have h1 : (∫ t : ℝ, g t) = -(∫ t : ℝ, g t) :=
    (integral_neg_eq_self g volume).symm.trans (by simp_rw [hodd]; exact integral_neg g)
  exact (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * (∫ t : ℝ, g t) = 0)).resolve_left
    two_ne_zero

private theorem gamma_pair_neg_shift {ω₁ ω₂ w w' : ℂ} (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re)
    (hsum_w : w + w' = ω₁ + ω₂) (hw'_re : 0 < w'.re) (hw'_ne : w' ≠ 0)
    (hshift : ∀ z, z ∉ hyperbolicGammaPoles ω₁ ω₂ →
      hyperbolicGammaMer (z + w) ω₁ ω₂ =
        2 * Complex.sin (Real.pi * z / w') * hyperbolicGammaMer z ω₁ ω₂) (t : ℝ) :
    hyperbolicGammaMer (w' + 2 * (Complex.I * (t : ℂ))) ω₁ ω₂ *
      hyperbolicGammaMer (ω₁ + ω₂ - 2 * (Complex.I * (t : ℂ))) ω₁ ω₂ =
    -(hyperbolicGammaMer (w' - 2 * (Complex.I * (t : ℂ))) ω₁ ω₂ *
      hyperbolicGammaMer (ω₁ + ω₂ + 2 * (Complex.I * (t : ℂ))) ω₁ ω₂) := by
  have h1 := hshift (w' - 2 * (Complex.I * (t : ℂ))) (not_mem_hyperbolicGammaPoles_of_re_pos
    hω₁ hω₂ (by simp [Complex.sub_re, Complex.mul_re]; linarith))
  have h2 := hshift (w' + 2 * (Complex.I * (t : ℂ))) (not_mem_hyperbolicGammaPoles_of_re_pos
    hω₁ hω₂ (by simp [Complex.add_re, Complex.mul_re]; linarith))
  rw [show w' - 2 * (Complex.I * (t : ℂ)) + w = ω₁ + ω₂ - 2 * (Complex.I * (t : ℂ)) by
    linear_combination hsum_w, sin_pi_sub_div hw'_ne] at h1
  rw [show w' + 2 * (Complex.I * (t : ℂ)) + w = ω₁ + ω₂ + 2 * (Complex.I * (t : ℂ)) by
    linear_combination hsum_w, sin_pi_add_div hw'_ne] at h2
  rw [h1, h2]; ring

private theorem integral_shiftProd_eq_zero {ω₁ ω₂ w w' : ℂ} (hω : 0 < (ω₁ / ω₂).im)
    (hω₁ : 0 < ω₁.re) (hω₂ : 0 < ω₂.re) (hsum_w : w + w' = ω₁ + ω₂)
    (hw_re : 0 < w.re) (hw'_re : 0 < w'.re) (hw'_ne : w' ≠ 0)
    (hshift : ∀ z, z ∉ hyperbolicGammaPoles ω₁ ω₂ →
      hyperbolicGammaMer (z + w) ω₁ ω₂ =
        2 * Complex.sin (Real.pi * z / w') * hyperbolicGammaMer z ω₁ ω₂)
    {a : Fin 4 → ℂ} (ha : ∀ j, 0 < (a j).re)
    (hsum : ((∑ j : Fin 4, a j - w') / (ω₁ * ω₂)).re < 0) :
    (∫ t : ℝ, shiftProd ω₁ ω₂ a w (Complex.I * (t : ℂ))) = 0 := by
  have hsub_w : ω₁ + ω₂ - w = w' := by linear_combination -hsum_w
  have hsum' : ((∑ j : Fin 4, a j - (ω₁ + ω₂ - w)) / (ω₁ * ω₂)).re < 0 := by rwa [hsub_w]
  set c : ℝ := w.re / 2
  have hc : 0 < c := by positivity
  have hre_sum : (w + w').re = (ω₁ + ω₂).re := congr_arg Complex.re hsum_w
  have hhint0 : Integrable (fun t : ℝ ↦ shiftProd ω₁ ω₂ a w (Complex.I * (t : ℂ))) := by
    simpa using integrable_shiftProd_vertical hω hω₁ hω₂ (a := a) (w := w) (x := 0)
      (fun j ↦ by simp [Complex.add_re]; linarith [ha j]) (fun j ↦ by simpa using ha j)
      (by rw [hsub_w]; linarith) (by simp [Complex.add_re]; linarith) hsum'
  have hhintc : Integrable (fun t : ℝ ↦ shiftProd ω₁ ω₂ a w ((-c : ℂ) + Complex.I * (t : ℂ))) := by
    simpa [Complex.ofReal_neg] using integrable_shiftProd_vertical hω hω₁ hω₂ (a := a) (w := w)
      (x := -c) (fun j ↦ by simp only [Complex.add_re, c]; linarith [ha j])
      (fun j ↦ by simp only [c]; linarith [ha j]) (by rw [hsub_w]; linarith)
      (by simp only [Complex.add_re, c] at hre_sum ⊢; linarith) hsum'
  refine integral_vertical_zero_of_contour_shift hc
    (shiftProd_differentiableOn_strip hω hω₁ hω₂ ha
      (fun j ↦ by simp only [Complex.add_re, c]; linarith [ha j]) (by rwa [hsub_w])
      (by simp only [Complex.add_re, c] at hre_sum ⊢; linarith))
    ?_ hhint0 hhintc ?_
  · set R : ℝ := (∑ j : Fin 4, ‖a j‖) + ‖w‖ + c
    rcases norm_shiftProd_le_exp hω hω₁ hω₂ R with ⟨T₀, hT₀, C, hC, hbd⟩
    refine ⟨T₀, hT₀, C, hC, -(2 * Real.pi * ((∑ j : Fin 4, a j - w') / (ω₁ * ω₂)).re),
      by nlinarith [Real.pi_pos], fun x hx t ht ↦ ?_⟩
    have hle := hbd a w x t
      (fun j ↦ by
        have hj := Finset.single_le_sum (fun k _ ↦ norm_nonneg (a k)) (Finset.mem_univ j)
        linarith [norm_nonneg w])
      (by linarith [Finset.sum_nonneg (s := Finset.univ) (fun k _ ↦ norm_nonneg (a k))])
      (by have := abs_le.mpr ⟨hx.1, hx.2.trans hc.le⟩
          linarith [Finset.sum_nonneg (s := Finset.univ) (fun k _ ↦ norm_nonneg (a k)),
            norm_nonneg w]) ht
    rw [hsub_w] at hle
    simpa [show -(2 * Real.pi * ((∑ j : Fin 4, a j - w') / (ω₁ * ω₂)).re) * |t| =
      -(2 * Real.pi * |t| * ((∑ j : Fin 4, a j - w') / (ω₁ * ω₂)).re) by ring] using hle
  · have htr : (∫ t : ℝ, shiftProd ω₁ ω₂ a w ((-c : ℂ) + Complex.I * (t : ℂ))) =
        ∫ t : ℝ, shiftProd ω₁ ω₂ a w (-w / 2 + Complex.I * (t : ℂ)) := by
      rw [← integral_sub_right_eq_self
        (fun t : ℝ ↦ shiftProd ω₁ ω₂ a w ((-c : ℂ) + Complex.I * (t : ℂ))) (w.im / 2)]
      congr 1; ext t; congr 1; apply Complex.ext <;> simp [c] <;> ring
    rw [htr]
    refine integral_odd_eq_zero fun t ↦ ?_
    simp only [shiftProd, Complex.ofReal_neg, mul_neg]
    have hprod : (∏ j : Fin 4, hyperbolicGammaMer (a j + w + (-w / 2 + -(Complex.I * (t : ℂ))))
            ω₁ ω₂ * hyperbolicGammaMer (a j - (-w / 2 + -(Complex.I * (t : ℂ)))) ω₁ ω₂) =
        ∏ j : Fin 4, hyperbolicGammaMer (a j + w + (-w / 2 + Complex.I * (t : ℂ))) ω₁ ω₂ *
          hyperbolicGammaMer (a j - (-w / 2 + Complex.I * (t : ℂ))) ω₁ ω₂ :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [show a j + w + (-w / 2 + -(Complex.I * (t : ℂ))) =
              a j - (-w / 2 + Complex.I * (t : ℂ)) by ring,
            show a j - (-w / 2 + -(Complex.I * (t : ℂ))) =
              a j + w + (-w / 2 + Complex.I * (t : ℂ)) by ring, mul_comm]
    rw [hprod,
      show ω₁ + ω₂ - w - 2 * (-w / 2 + -(Complex.I * (t : ℂ))) =
        ω₁ + ω₂ + 2 * (Complex.I * (t : ℂ)) by ring,
      show ω₁ + ω₂ + 2 * (-w / 2 + -(Complex.I * (t : ℂ))) =
        w' - 2 * (Complex.I * (t : ℂ)) by linear_combination -hsum_w,
      show ω₁ + ω₂ - w - 2 * (-w / 2 + Complex.I * (t : ℂ)) =
        ω₁ + ω₂ - 2 * (Complex.I * (t : ℂ)) by ring,
      show ω₁ + ω₂ + 2 * (-w / 2 + Complex.I * (t : ℂ)) =
        w' + 2 * (Complex.I * (t : ℂ)) by linear_combination -hsum_w]
    linear_combination (∏ j : Fin 4, hyperbolicGammaMer (a j + w + (-w / 2 + Complex.I * (t : ℂ)))
      ω₁ ω₂ * hyperbolicGammaMer (a j - (-w / 2 + Complex.I * (t : ℂ))) ω₁ ω₂) *
      gamma_pair_neg_shift hω₁ hω₂ hsum_w hw'_re hw'_ne hshift t

private theorem re_div_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < (1 / w).re := by
  rw [one_div, Complex.inv_re]
  exact div_pos hw (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hw)

private theorem hyperbolicBetaIntegralVal_add_shift {ω₁ ω₂ w w' : ℂ} (hω_im : 0 < (ω₁ / ω₂).im)
    (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re) (hsum_w : w + w' = ω₁ + ω₂)
    (hw_re : 0 < w.re) (hw'_re : 0 < w'.re) (hw'_ne : w' ≠ 0)
    (hshift : ∀ z, z ∉ hyperbolicGammaPoles ω₁ ω₂ →
      hyperbolicGammaMer (z + w) ω₁ ω₂ =
        2 * Complex.sin (Real.pi * z / w') * hyperbolicGammaMer z ω₁ ω₂)
    {a : Fin 4 → ℂ} (ha_re : ∀ j : Fin 4, 0 < (a j).re)
    (ha_sum : ((∑ j : Fin 4, a j - w') / (ω₁ * ω₂)).re < 0) :
    2 * Complex.sin (Real.pi * (∑ j : Fin 4, a j) / w') *
        hyperbolicBetaIntegralVal ω₁ ω₂ (Function.update a 0 (a 0 + w)) =
      (2 * Complex.sin (Real.pi * (a 0 + a 1) / w')) *
        (2 * Complex.sin (Real.pi * (a 0 + a 2) / w')) *
        (2 * Complex.sin (Real.pi * (a 0 + a 3) / w')) *
        hyperbolicBetaIntegralVal ω₁ ω₂ a := by
  have hsub_w : ω₁ + ω₂ - w = w' := by linear_combination -hsum_w
  set a' : Fin 4 → ℂ := Function.update a 0 (a 0 + w)
  set D : ℂ := 2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)
  have ha'_re : ∀ j : Fin 4, 0 < (a' j).re := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp only [a', Function.update_self, Complex.add_re]; linarith [ha_re 0]
    · simp only [a', Function.update_of_ne hj]; exact ha_re j
  have ha'_sum : ((∑ j : Fin 4, a' j - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 := by
    rwa [show ∑ j : Fin 4, a' j - (ω₁ + ω₂) = ∑ j : Fin 4, a j - w' by
      simp only [Fin.sum_univ_four, a', Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]; linear_combination hsum_w]
  have hpt : ∀ t : ℝ,
      shiftProd ω₁ ω₂ a w (Complex.I * (t : ℂ)) / D +
        shiftProd ω₁ ω₂ a w (-(Complex.I * (t : ℂ))) / D +
        2 * Complex.sin (Real.pi * (∑ j : Fin 4, a j) / w') *
          hyperbolicBetaKernel ω₁ ω₂ a' (Complex.I * (t : ℂ)) =
      (2 * Complex.sin (Real.pi * (a 0 + a 1) / w')) *
        (2 * Complex.sin (Real.pi * (a 0 + a 2) / w')) *
        (2 * Complex.sin (Real.pi * (a 0 + a 3) / w')) *
        hyperbolicBetaKernel ω₁ ω₂ a (Complex.I * (t : ℂ)) := fun t ↦ by
    set z : ℂ := Complex.I * (t : ℂ)
    set M : ℂ := ((∏ j : Fin 4, hyperbolicGammaMer (a j + z) ω₁ ω₂ *
        hyperbolicGammaMer (a j - z) ω₁ ω₂) *
      hyperbolicGammaMer (w' - 2 * z) ω₁ ω₂ * hyperbolicGammaMer (ω₁ + ω₂ + 2 * z) ω₁ ω₂) / D
    have hp_add : ∀ j : Fin 4, a j + z ∉ hyperbolicGammaPoles ω₁ ω₂ := fun j ↦
      not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re
        (by simpa [z, Complex.add_re, Complex.mul_re] using ha_re j)
    have hp_sub : ∀ j : Fin 4, a j - z ∉ hyperbolicGammaPoles ω₁ ω₂ := fun j ↦
      not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re
        (by simpa [z, Complex.sub_re, Complex.mul_re] using ha_re j)
    have hp_w : w' - 2 * z ∉ hyperbolicGammaPoles ω₁ ω₂ :=
      not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re
        (by simpa [z, Complex.sub_re, Complex.mul_re] using hw'_re)
    have hH : shiftProd ω₁ ω₂ a w z / D =
        (∏ j : Fin 4, 2 * Complex.sin (Real.pi * (a j + z) / w')) * M := by
      have hprod : (∏ j : Fin 4, hyperbolicGammaMer (a j + w + z) ω₁ ω₂ *
            hyperbolicGammaMer (a j - z) ω₁ ω₂) =
          (∏ j : Fin 4, 2 * Complex.sin (Real.pi * (a j + z) / w')) *
            (∏ j : Fin 4, hyperbolicGammaMer (a j + z) ω₁ ω₂ *
              hyperbolicGammaMer (a j - z) ω₁ ω₂) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by
          rw [show a j + w + z = (a j + z) + w by ring, hshift _ (hp_add j)]; ring
      simp only [shiftProd, hsub_w, M]; rw [hprod]; ring
    have hH_neg : shiftProd ω₁ ω₂ a w (-z) / D =
        -(∏ j : Fin 4, 2 * Complex.sin (Real.pi * (a j - z) / w')) * M := by
      have hprod : (∏ j : Fin 4, hyperbolicGammaMer (a j + w + -z) ω₁ ω₂ *
            hyperbolicGammaMer (a j + z) ω₁ ω₂) =
          (∏ j : Fin 4, 2 * Complex.sin (Real.pi * (a j - z) / w')) *
            (∏ j : Fin 4, hyperbolicGammaMer (a j + z) ω₁ ω₂ *
              hyperbolicGammaMer (a j - z) ω₁ ω₂) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by
          rw [show a j + w + -z = (a j - z) + w by ring, hshift _ (hp_sub j)]; ring
      simp only [shiftProd, hsub_w, M, mul_neg, sub_neg_eq_add]
      rw [hprod, show ω₁ + ω₂ + -(2 * z) = ω₁ + ω₂ - 2 * z by ring]
      have hneg' := gamma_pair_neg_shift hω₁_re hω₂_re hsum_w hw'_re hw'_ne hshift t
      rw [mul_assoc _ (hyperbolicGammaMer (w' + 2 * z) ω₁ ω₂), hneg']; ring
    have hK : hyperbolicBetaKernel ω₁ ω₂ a z = (2 * Complex.sin (Real.pi * (2 * z) / w')) * M := by
      have hsh := hshift _ hp_w
      rw [show w' - 2 * z + w = ω₁ + ω₂ - 2 * z by linear_combination hsum_w,
        sin_pi_sub_div hw'_ne] at hsh
      simp only [hyperbolicBetaKernel_apply, D, M]; rw [hsh]; ring
    have hK' : hyperbolicBetaKernel ω₁ ω₂ a' z =
        (2 * Complex.sin (Real.pi * (a 0 + z) / w')) *
          (2 * Complex.sin (Real.pi * (a 0 - z) / w')) * hyperbolicBetaKernel ω₁ ω₂ a z := by
      simp only [hyperbolicBetaKernel_apply, Fin.prod_univ_four, a', Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
      rw [show a 0 + w + z = (a 0 + z) + w by ring, show a 0 + w - z = (a 0 - z) + w by ring,
        hshift _ (hp_add 0), hshift _ (hp_sub 0)]; ring
    rw [hH, hH_neg, hK', hK]; linear_combination M * sin_four_prod_identity w' a z
  have hH_int : Integrable (fun t : ℝ ↦ shiftProd ω₁ ω₂ a w (Complex.I * (t : ℂ)) / D) := by
    have h := integrable_shiftProd_vertical hω_im hω₁_re hω₂_re (a := a) (w := w) (x := 0)
      (fun j ↦ by simp [Complex.add_re]; linarith [ha_re j]) (fun j ↦ by simpa using ha_re j)
      (by rw [hsub_w]; linarith) (by simp [Complex.add_re]; linarith) (by rwa [hsub_w])
    have h' : Integrable (fun t : ℝ ↦ shiftProd ω₁ ω₂ a w (Complex.I * (t : ℂ))) := by simpa using h
    exact h'.div_const D
  have hH_neg_int : Integrable (fun t : ℝ ↦ shiftProd ω₁ ω₂ a w (-(Complex.I * (t : ℂ))) / D) := by
    simpa [mul_neg] using hH_int.comp_neg
  have hH12_int : Integrable (fun t : ℝ ↦
      shiftProd ω₁ ω₂ a w (Complex.I * (t : ℂ)) / D +
        shiftProd ω₁ ω₂ a w (-(Complex.I * (t : ℂ))) / D) := hH_int.add hH_neg_int
  have hint_eq := integral_congr_ae (μ := volume) (Eventually.of_forall hpt)
  rw [integral_add hH12_int
      ((integrable_hyperbolicBetaKernel hω_im hω₁_re hω₂_re ha'_re ha'_sum).const_mul _),
    integral_add hH_int hH_neg_int, integral_const_mul, integral_const_mul] at hint_eq
  have hH_zero : (∫ t : ℝ, shiftProd ω₁ ω₂ a w (Complex.I * (t : ℂ)) / D) = 0 := by
    rw [integral_div,
      integral_shiftProd_eq_zero hω_im hω₁_re hω₂_re hsum_w hw_re hw'_re hw'_ne hshift ha_re ha_sum,
      zero_div]
  have hH_neg_zero : (∫ t : ℝ, shiftProd ω₁ ω₂ a w (-(Complex.I * (t : ℂ))) / D) = 0 := by
    rw [show (∫ t : ℝ, shiftProd ω₁ ω₂ a w (-(Complex.I * (t : ℂ))) / D) =
          ∫ t : ℝ, shiftProd ω₁ ω₂ a w (Complex.I * ((-t : ℝ) : ℂ)) / D by
        congr 1; ext t; simp [mul_neg],
      integral_neg_eq_self (fun t : ℝ ↦ shiftProd ω₁ ω₂ a w (Complex.I * (t : ℂ)) / D) volume,
      hH_zero]
  rw [hH_zero, hH_neg_zero, zero_add, zero_add] at hint_eq
  simpa only [hyperbolicBetaIntegralVal_def, a'] using hint_eq

/-- Period difference equation in `ω₁` for `hyperbolicBetaIntegralVal`. -/
theorem hyperbolicBetaIntegralVal_add_omega₁ {ω₁ ω₂ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im)
    (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re) {a : Fin 4 → ℂ} (ha_re : ∀ j : Fin 4, 0 < (a j).re)
    (ha_sum : ((∑ j : Fin 4, a j - ω₂) / (ω₁ * ω₂)).re < 0) :
    2 * Complex.sin (Real.pi * (∑ j : Fin 4, a j) / ω₂) *
        hyperbolicBetaIntegralVal ω₁ ω₂ (Function.update a 0 (a 0 + ω₁)) =
      (2 * Complex.sin (Real.pi * (a 0 + a 1) / ω₂)) *
        (2 * Complex.sin (Real.pi * (a 0 + a 2) / ω₂)) *
        (2 * Complex.sin (Real.pi * (a 0 + a 3) / ω₂)) *
        hyperbolicBetaIntegralVal ω₁ ω₂ a :=
  hyperbolicBetaIntegralVal_add_shift hω_im hω₁_re hω₂_re rfl hω₁_re hω₂_re
    (ne_zero_of_div_im_pos hω_im).2 (fun _ hp ↦ hyperbolicGammaMer_add_omega₁ hω_im hp)
    ha_re ha_sum

/-- Period difference equation in `ω₂` for `hyperbolicBetaIntegralVal`. -/
theorem hyperbolicBetaIntegralVal_add_omega₂ {ω₁ ω₂ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im)
    (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re) {a : Fin 4 → ℂ} (ha_re : ∀ j : Fin 4, 0 < (a j).re)
    (ha_sum : ((∑ j : Fin 4, a j - ω₁) / (ω₁ * ω₂)).re < 0) :
    2 * Complex.sin (Real.pi * (∑ j : Fin 4, a j) / ω₁) *
        hyperbolicBetaIntegralVal ω₁ ω₂ (Function.update a 0 (a 0 + ω₂)) =
      (2 * Complex.sin (Real.pi * (a 0 + a 1) / ω₁)) *
        (2 * Complex.sin (Real.pi * (a 0 + a 2) / ω₁)) *
        (2 * Complex.sin (Real.pi * (a 0 + a 3) / ω₁)) *
        hyperbolicBetaIntegralVal ω₁ ω₂ a :=
  hyperbolicBetaIntegralVal_add_shift hω_im hω₁_re hω₂_re (add_comm ω₂ ω₁) hω₂_re hω₁_re
    (ne_zero_of_div_im_pos hω_im).1
    (fun _ hp ↦ hyperbolicGammaMer_add_omega₂ hω_im hp) ha_re ha_sum

private theorem hyperbolicBetaRHS_add_shift {ω₁ ω₂ w w' : ℂ}
    (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re) (hsum_w : w + w' = ω₁ + ω₂) (hw'_ne : w' ≠ 0)
    (hshift : ∀ z, z ∉ hyperbolicGammaPoles ω₁ ω₂ →
      hyperbolicGammaMer (z + w) ω₁ ω₂ =
        2 * Complex.sin (Real.pi * z / w') * hyperbolicGammaMer z ω₁ ω₂)
    {a : Fin 4 → ℂ} (ha_re : ∀ j : Fin 4, 0 < (a j).re)
    (ha_sum : ((∑ j : Fin 4, a j - w') / (ω₁ * ω₂)).re < 0) :
    2 * Complex.sin (Real.pi * (∑ j : Fin 4, a j) / w') *
        hyperbolicBetaRHS ω₁ ω₂ (Function.update a 0 (a 0 + w)) =
      (2 * Complex.sin (Real.pi * (a 0 + a 1) / w')) *
        (2 * Complex.sin (Real.pi * (a 0 + a 2) / w')) *
        (2 * Complex.sin (Real.pi * (a 0 + a 3) / w')) *
        hyperbolicBetaRHS ω₁ ω₂ a := by
  simp only [hyperbolicBetaRHS_def, prod_Ioi_fin4, Fin.sum_univ_four, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
  have hp : ∀ k : Fin 4, a 0 + a k ∉ hyperbolicGammaPoles ω₁ ω₂ := fun k ↦
    not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re
      (by rw [Complex.add_re]; linarith [ha_re 0, ha_re k])
  have hlast := hshift (w' - (a 0 + a 1 + a 2 + a 3))
    (not_mem_hyperbolicGammaPoles_of_re_div_mul_pos hω₁_re hω₂_re (by
      rw [show (w' - (a 0 + a 1 + a 2 + a 3)) / (ω₁ * ω₂) =
        -((∑ j : Fin 4, a j - w') / (ω₁ * ω₂)) by simp [Fin.sum_univ_four]; ring, Complex.neg_re]
      linarith))
  rw [show w' - (a 0 + a 1 + a 2 + a 3) + w = ω₁ + ω₂ - (a 0 + a 1 + a 2 + a 3) by
    linear_combination hsum_w, sin_pi_sub_div hw'_ne] at hlast
  rw [show ω₁ + ω₂ - (a 0 + w + a 1 + a 2 + a 3) = w' - (a 0 + a 1 + a 2 + a 3) by
      linear_combination -hsum_w,
    show a 0 + w + a 1 = (a 0 + a 1) + w by ring, show a 0 + w + a 2 = (a 0 + a 2) + w by ring,
    show a 0 + w + a 3 = (a 0 + a 3) + w by ring,
    hshift _ (hp 1), hshift _ (hp 2), hshift _ (hp 3), hlast]; ring

/-- Period difference equation in `ω₁` for `hyperbolicBetaRHS`. -/
theorem hyperbolicBetaRHS_add_omega₁ {ω₁ ω₂ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im)
    (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re) {a : Fin 4 → ℂ} (ha_re : ∀ j : Fin 4, 0 < (a j).re)
    (ha_sum : ((∑ j : Fin 4, a j - ω₂) / (ω₁ * ω₂)).re < 0) :
    2 * Complex.sin (Real.pi * (∑ j : Fin 4, a j) / ω₂) *
        hyperbolicBetaRHS ω₁ ω₂ (Function.update a 0 (a 0 + ω₁)) =
      (2 * Complex.sin (Real.pi * (a 0 + a 1) / ω₂)) *
        (2 * Complex.sin (Real.pi * (a 0 + a 2) / ω₂)) *
        (2 * Complex.sin (Real.pi * (a 0 + a 3) / ω₂)) *
        hyperbolicBetaRHS ω₁ ω₂ a :=
  hyperbolicBetaRHS_add_shift hω₁_re hω₂_re rfl (ne_zero_of_div_im_pos hω_im).2
    (fun _ hp ↦ hyperbolicGammaMer_add_omega₁ hω_im hp) ha_re ha_sum

/-- Period difference equation in `ω₂` for `hyperbolicBetaRHS`. -/
theorem hyperbolicBetaRHS_add_omega₂ {ω₁ ω₂ : ℂ} (hω_im : 0 < (ω₁ / ω₂).im)
    (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re) {a : Fin 4 → ℂ} (ha_re : ∀ j : Fin 4, 0 < (a j).re)
    (ha_sum : ((∑ j : Fin 4, a j - ω₁) / (ω₁ * ω₂)).re < 0) :
    2 * Complex.sin (Real.pi * (∑ j : Fin 4, a j) / ω₁) *
        hyperbolicBetaRHS ω₁ ω₂ (Function.update a 0 (a 0 + ω₂)) =
      (2 * Complex.sin (Real.pi * (a 0 + a 1) / ω₁)) *
        (2 * Complex.sin (Real.pi * (a 0 + a 2) / ω₁)) *
        (2 * Complex.sin (Real.pi * (a 0 + a 3) / ω₁)) *
        hyperbolicBetaRHS ω₁ ω₂ a :=
  hyperbolicBetaRHS_add_shift hω₁_re hω₂_re (add_comm ω₂ ω₁) (ne_zero_of_div_im_pos hω_im).1
    (fun _ hp ↦ hyperbolicGammaMer_add_omega₂ hω_im hp) ha_re ha_sum


end EllipticGamma
