/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.TwoModeBargmann

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Two-Mode Squeezing Unitary Group, Vacuum Expansion, and Bogoliubov Conjugation

Constructs the one-parameter two-mode squeezing unitary group
$$\hat U(r) = \exp\!\bigl[r\bigl(\hat a_0^\dagger \hat a_1^\dagger - \hat a_0 \hat a_1\bigr)\bigr]$$
(`SymmetricFock.twoModeSqueezeOp r`) via its explicit Gaussian integral kernel on
`Complex.MultiBargmannFockSpace 1 2`, proves unitarity, the one-parameter group law, the explicit
two-mode squeezed-vacuum expansion, invariance of the Schwartz core
`SymmetricFock.SchwartzFock SymmetricFock.TwoModeOneParticle`, and the Bogoliubov conjugation
identities for two-mode creation and annihilation operators.

## Main declarations

* `SymmetricFock.bargmannSqueezeVec`, `SymmetricFock.bargmannSqueezeVec_apply`,
  `SymmetricFock.inner_bargmannSqueezeVec`
* `SymmetricFock.bargmannSqueezeKernel`, `SymmetricFock.inner_bargmannSqueezeKernel_bargmannExpVec`
* `SymmetricFock.bargmannSqueeze`, `SymmetricFock.bargmannSqueeze_bargmannExpVec`,
  `SymmetricFock.bargmannSqueeze_apply`, `SymmetricFock.bargmannSqueeze_comp`,
  `SymmetricFock.bargmannSqueeze_zero`, `SymmetricFock.bargmannSqueezeEquiv`,
  `SymmetricFock.bargmannSqueezeEquiv_apply`, `SymmetricFock.bargmannSqueezeEquiv_symm`
* `SymmetricFock.twoModeSqueezeOp`, `SymmetricFock.twoModeSqueezeOp_expVec`,
  `SymmetricFock.twoModeSqueezeOp_comp`, `SymmetricFock.twoModeSqueezeOp_zero`,
  `SymmetricFock.twoModeSqueezeOp_symm`, `SymmetricFock.twoModeSqueezeOp_vacuum`
* `SymmetricFock.twoModeSqueezeOp_mem_schwartzFock`, `SymmetricFock.twoModeSqueezeSchwartz`,
  `SymmetricFock.coe_twoModeSqueezeSchwartz`, `SymmetricFock.twoModeSqueezeSchwartz_symm`,
  `SymmetricFock.twoModeSqueezeSchwartz_comp`, `SymmetricFock.twoModeSqueezeSchwartz_zero`,
  `SymmetricFock.inner_twoModeSqueezeSchwartz_left`,
  `SymmetricFock.twoModeSqueezeSchwartz_conj_create_zero`,
  `SymmetricFock.twoModeSqueezeSchwartz_conj_create_one`,
  `SymmetricFock.twoModeSqueezeSchwartz_conj_annihil_zero`,
  `SymmetricFock.twoModeSqueezeSchwartz_conj_annihil_one`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

section TwoModeSqueezing

/-- Strict hyperbolic tangent bound `|Real.tanh r| < 1` for all `r : ℝ`. -/
theorem abs_tanh_lt_one (r : ℝ) : |Real.tanh r| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos r),
    div_lt_one (Real.cosh_pos r)]
  refine abs_lt.mpr (abs_lt_of_sq_lt_sq' ?_ (Real.cosh_pos r).le)
  rw [Real.cosh_sq r]; linarith

private lemma bargmannSqueezeVec_memLp (r : ℝ) (f : TwoModeOneParticle) :
    MemLp (fun z : Fin 2 → ℂ ↦
      ((Real.cosh r : ℂ)⁻¹) * Complex.exp
        ((Real.cosh r : ℂ)⁻¹ * (f 0 * z 0 + f 1 * z 1) +
          (Real.tanh r : ℂ) * z 0 * z 1 - (Real.tanh r : ℂ) * f 0 * f 1))
      2 (Complex.gaussianPiMeasure 1 2) := by
  have ht : ‖(-(Real.tanh r : ℂ))‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact abs_tanh_lt_one r
  have hmem := (memLp_monomial_mul_exp_quad_gaussianPiMeasure ht
    (fun j ↦ (Real.cosh r : ℂ)⁻¹ * f j) 0 0).const_mul
    (((Real.cosh r : ℂ)⁻¹) * Complex.exp (-((Real.tanh r : ℂ) * f 0 * f 1)))
  refine MemLp.ae_eq (ae_of_all _ fun w ↦ ?_) hmem
  dsimp only
  rw [pow_zero, pow_zero, one_mul, one_mul, mul_assoc, ← Complex.exp_add]
  congr 1; ring_nf

/-- Image of the Bargmann coherent vector `bargmannExpVec f` under the two-mode squeezing
unitary operator $\hat U(r) = \exp[r(\hat a_0^\dagger \hat a_1^\dagger - \hat a_0 \hat a_1)]$:
$$
  \bigl(\hat U_B(r)\varepsilon_B(f)\bigr)(z)
  = \frac{1}{\cosh r} \exp\!\left(
      \frac{f_0 z_0 + f_1 z_1}{\cosh r} + \tanh r \cdot z_0 z_1 - \tanh r \cdot f_0 f_1
    \right).
$$ -/
def bargmannSqueezeVec (r : ℝ) (f : TwoModeOneParticle) :
    Complex.MultiBargmannFockSpace 1 2 :=
  Complex.MultiBargmannFockSpace.ofEntire
    (f := fun z : Fin 2 → ℂ ↦
      ((Real.cosh r : ℂ)⁻¹) * Complex.exp
        ((Real.cosh r : ℂ)⁻¹ * (f 0 * z 0 + f 1 * z 1) +
          (Real.tanh r : ℂ) * z 0 * z 1 - (Real.tanh r : ℂ) * f 0 * f 1))
    (by fun_prop) (bargmannSqueezeVec_memLp r f)

/-- Pointwise evaluation of `bargmannSqueezeVec`. -/
@[simp, grind =] theorem bargmannSqueezeVec_apply (r : ℝ) (f : TwoModeOneParticle)
    (z : Fin 2 → ℂ) :
    bargmannSqueezeVec r f z =
      ((Real.cosh r : ℂ)⁻¹) * Complex.exp
        ((Real.cosh r : ℂ)⁻¹ * (f 0 * z 0 + f 1 * z 1) +
          (Real.tanh r : ℂ) * z 0 * z 1 - (Real.tanh r : ℂ) * f 0 * f 1) :=
  Complex.MultiBargmannFockSpace.ofEntire_apply _ _ z

private theorem integral_exp_quad_gaussianPlanarMeasure {t : ℝ} (ht : t < 1) (u v : ℂ) :
    (∫ w : ℂ, Complex.exp ((t : ℂ) * (w * conj w) + u * conj w + v * w)
      ∂Complex.gaussianPlanarMeasure 1) =
      ((1 - t : ℝ) : ℂ)⁻¹ * Complex.exp (u * v / ((1 - t : ℝ) : ℂ)) := by
  have hα : 0 < 1 - t := sub_pos.mpr ht
  rw [Complex.integral_gaussianPlanarMeasure zero_le_one,
    ← integral_exp_conj_mul_exp_gaussianPlanarMeasure hα u v,
    Complex.integral_gaussianPlanarMeasure hα.le, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have hmul : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  dsimp only
  rw [hmul, show (t : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) + u * conj w + v * w =
      ((t * ‖w‖ ^ 2 : ℝ) : ℂ) + (u * conj w + v * w) by push_cast; ring,
    Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp]
  simp only [Complex.real_smul]
  have hreal : (1 : ℝ) / π * Real.exp (-1 * ‖w‖ ^ 2) * Real.exp (t * ‖w‖ ^ 2) =
      (1 - t)⁻¹ * ((1 - t) / π * Real.exp (-(1 - t) * ‖w‖ ^ 2)) := by
    rw [mul_assoc, ← Real.exp_add, show -1 * ‖w‖ ^ 2 + t * ‖w‖ ^ 2 = -(1 - t) * ‖w‖ ^ 2 by ring]
    field_simp [Real.pi_ne_zero, hα.ne']
  calc ((1 / π * Real.exp (-1 * ‖w‖ ^ 2) : ℝ) : ℂ) *
        ((Real.exp (t * ‖w‖ ^ 2) : ℂ) * (Complex.exp (u * conj w) * Complex.exp (v * w)))
      = (((1 / π * Real.exp (-1 * ‖w‖ ^ 2) * Real.exp (t * ‖w‖ ^ 2) : ℝ) : ℂ)) *
          (Complex.exp (u * conj w) * Complex.exp (v * w)) := by
        rw [← mul_assoc, ← Complex.ofReal_mul]
    _ = (((1 - t)⁻¹ * ((1 - t) / π * Real.exp (-(1 - t) * ‖w‖ ^ 2)) : ℝ) : ℂ) *
          (Complex.exp (u * conj w) * Complex.exp (v * w)) := by rw [hreal]
    _ = ((1 - t : ℝ) : ℂ)⁻¹ *
          ((((1 - t) / π * Real.exp (-(1 - t) * ‖w‖ ^ 2) : ℝ) : ℂ) *
            (Complex.exp (u * conj w) * Complex.exp (v * w))) := by
        rw [Complex.ofReal_mul, Complex.ofReal_inv]; ring

/-- Exact Bargmann inner product of squeezed coherent vectors for arbitrary real squeezing
parameters `a b : ℝ`:
`⟪bargmannSqueezeVec a g, bargmannSqueezeVec b f⟫_ℂ = bargmannSqueezeVec (b - a) f (conj g)`. -/
@[simp] theorem inner_bargmannSqueezeVec (a b : ℝ) (g f : TwoModeOneParticle) :
    ⟪bargmannSqueezeVec a g, bargmannSqueezeVec b f⟫_ℂ =
      ((Real.cosh (a - b) : ℂ)⁻¹) * Complex.exp
        ((Real.cosh (a - b) : ℂ)⁻¹ * (conj (g 0) * f 0 + conj (g 1) * f 1) +
          (Real.tanh (a - b) : ℂ) * f 0 * f 1 -
          (Real.tanh (a - b) : ℂ) * conj (g 0) * conj (g 1)) := by
  rw [Complex.MultiBargmannFockSpace.inner_eq_integral]
  let e₁ : ℂ × (Fin 1 → ℂ) ≃ᵐ (Fin 2 → ℂ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℂ) 0).symm
  let e₂ : ℂ × ℂ ≃ᵐ ℂ × (Fin 1 → ℂ) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℂ)
      (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℂ)).symm
  let e : ℂ × ℂ ≃ᵐ (Fin 2 → ℂ) := e₂.trans e₁
  have hem₁ : MeasurePreserving e₁
      ((Complex.gaussianPlanarMeasure 1).prod (Complex.gaussianPiMeasure 1 1))
      (Complex.gaussianPiMeasure 1 2) := by
    rw [Complex.gaussianPiMeasure_def, Complex.gaussianPiMeasure_def]
    exact (measurePreserving_piFinSuccAbove
      (fun _ : Fin 2 ↦ Complex.gaussianPlanarMeasure 1) 0).symm
  have hem₂ : MeasurePreserving e₂
      ((Complex.gaussianPlanarMeasure 1).prod (Complex.gaussianPlanarMeasure 1))
      ((Complex.gaussianPlanarMeasure 1).prod (Complex.gaussianPiMeasure 1 1)) := by
    rw [Complex.gaussianPiMeasure_def]
    exact (MeasurePreserving.id _).prod
      (measurePreserving_piUnique (fun _ : Fin 1 ↦ Complex.gaussianPlanarMeasure 1)).symm
  have hem : MeasurePreserving e
      ((Complex.gaussianPlanarMeasure 1).prod (Complex.gaussianPlanarMeasure 1))
      (Complex.gaussianPiMeasure 1 2) := hem₁.comp hem₂
  have hint : Integrable (fun p : ℂ × ℂ ↦
      conj (bargmannSqueezeVec a g (e p)) * bargmannSqueezeVec b f (e p))
      ((Complex.gaussianPlanarMeasure 1).prod (Complex.gaussianPlanarMeasure 1)) :=
    (hem.integrable_comp_emb e.measurableEmbedding).mpr
      ((bargmannSqueezeVec a g).integrable_conj_mul (bargmannSqueezeVec b f))
  rw [← hem.integral_comp', integral_prod _ hint]
  have he_apply : ∀ p : ℂ × ℂ, e p = ![p.1, p.2] := fun p ↦ by
    ext j; fin_cases j <;> rfl
  simp_rw [he_apply]
  let c₀ : ℂ := (Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ *
    Complex.exp (-((Real.tanh a : ℂ) * conj (g 0) * conj (g 1)) -
      (Real.tanh b : ℂ) * f 0 * f 1)
  have hinner_w₁ : ∀ w₀ : ℂ,
      (∫ w₁ : ℂ, conj (bargmannSqueezeVec a g ![w₀, w₁]) * bargmannSqueezeVec b f ![w₀, w₁]
        ∂Complex.gaussianPlanarMeasure 1) =
        c₀ * Complex.exp ((Real.cosh a : ℂ)⁻¹ * conj (g 0) * conj w₀ +
          (Real.cosh b : ℂ)⁻¹ * f 0 * w₀ +
          ((Real.cosh a : ℂ)⁻¹ * conj (g 1) + (Real.tanh a : ℂ) * conj w₀) *
            ((Real.cosh b : ℂ)⁻¹ * f 1 + (Real.tanh b : ℂ) * w₀)) := fun w₀ ↦ by
    have hrewrite : (fun w₁ : ℂ ↦
        conj (bargmannSqueezeVec a g ![w₀, w₁]) * bargmannSqueezeVec b f ![w₀, w₁]) =
        fun w₁ : ℂ ↦ (c₀ * Complex.exp ((Real.cosh a : ℂ)⁻¹ * conj (g 0) * conj w₀ +
          (Real.cosh b : ℂ)⁻¹ * f 0 * w₀)) *
          (Complex.exp (((Real.cosh a : ℂ)⁻¹ * conj (g 1) + (Real.tanh a : ℂ) * conj w₀) *
              conj w₁) *
            Complex.exp (((Real.cosh b : ℂ)⁻¹ * f 1 + (Real.tanh b : ℂ) * w₀) * w₁)) := by
      ext w₁
      simp only [bargmannSqueezeVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul,
        map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, map_sub, map_add, c₀]
      rw [mul_mul_mul_comm]
      simp only [mul_assoc, ← Complex.exp_add]
      congr 2
      ring_nf
    rw [hrewrite, integral_const_mul,
      integral_exp_conj_mul_exp_gaussianPlanarMeasure zero_lt_one, Complex.ofReal_one, div_one,
      mul_assoc, ← Complex.exp_add]
  simp_rw [hinner_w₁, integral_const_mul]
  have ht : Real.tanh a * Real.tanh b < 1 :=
    (le_abs_self _).trans_lt (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_tanh_lt_one b).le (abs_nonneg _)).trans_lt
        (by simpa using abs_tanh_lt_one a))
  let u₀ : ℂ := (Real.cosh a : ℂ)⁻¹ * conj (g 0) +
    (Real.tanh a : ℂ) * (Real.cosh b : ℂ)⁻¹ * f 1
  let v₀ : ℂ := (Real.cosh b : ℂ)⁻¹ * f 0 +
    (Real.tanh b : ℂ) * (Real.cosh a : ℂ)⁻¹ * conj (g 1)
  have houter_w₀ : (fun w₀ : ℂ ↦
      Complex.exp ((Real.cosh a : ℂ)⁻¹ * conj (g 0) * conj w₀ +
        (Real.cosh b : ℂ)⁻¹ * f 0 * w₀ +
        ((Real.cosh a : ℂ)⁻¹ * conj (g 1) + (Real.tanh a : ℂ) * conj w₀) *
          ((Real.cosh b : ℂ)⁻¹ * f 1 + (Real.tanh b : ℂ) * w₀))) =
      fun w₀ : ℂ ↦ Complex.exp ((Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ * conj (g 1) * f 1) *
        Complex.exp (((Real.tanh a * Real.tanh b : ℝ) : ℂ) * (w₀ * conj w₀) +
          u₀ * conj w₀ + v₀ * w₀) := by
    ext w₀
    rw [← Complex.exp_add]
    congr 1
    simp only [u₀, v₀, Complex.ofReal_mul]
    ring
  rw [houter_w₀, integral_const_mul, integral_exp_quad_gaussianPlanarMeasure ht u₀ v₀]
  have hca : Real.cosh a ≠ 0 := (Real.cosh_pos a).ne'
  have hcb : Real.cosh b ≠ 0 := (Real.cosh_pos b).ne'
  have hcab : Real.cosh (a - b) ≠ 0 := (Real.cosh_pos (a - b)).ne'
  have h1t_real : 1 - Real.tanh a * Real.tanh b =
      Real.cosh (a - b) / (Real.cosh a * Real.cosh b) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.cosh_sub]
    field_simp [hca, hcb]
  have hcaC : (Real.cosh a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hca
  have hcbC : (Real.cosh b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcb
  have hcabC : (Real.cosh (a - b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcab
  have hpref : c₀ * (Complex.exp ((Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ * conj (g 1) * f 1) *
      (((1 - Real.tanh a * Real.tanh b : ℝ) : ℂ)⁻¹ *
        Complex.exp (u₀ * v₀ / ((1 - Real.tanh a * Real.tanh b : ℝ) : ℂ)))) =
      ((Real.cosh (a - b) : ℂ)⁻¹) * Complex.exp
        (-((Real.tanh a : ℂ) * conj (g 0) * conj (g 1)) - (Real.tanh b : ℂ) * f 0 * f 1 +
          (Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ * conj (g 1) * f 1 +
          u₀ * v₀ / ((Real.cosh (a - b) / (Real.cosh a * Real.cosh b) : ℝ) : ℂ)) := by
    dsimp [c₀]
    rw [h1t_real]
    have hinv : (Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ *
        ((Real.cosh (a - b) / (Real.cosh a * Real.cosh b) : ℝ) : ℂ)⁻¹ =
        ((Real.cosh (a - b) : ℂ)⁻¹) := by
      rw [Complex.ofReal_div, Complex.ofReal_mul]
      field_simp [hcaC, hcbC, hcabC]
    calc ((Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ *
          Complex.exp (-((Real.tanh a : ℂ) * conj (g 0) * conj (g 1)) -
            (Real.tanh b : ℂ) * f 0 * f 1)) *
          (Complex.exp ((Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ * conj (g 1) * f 1) *
            (((Real.cosh (a - b) / (Real.cosh a * Real.cosh b) : ℝ) : ℂ)⁻¹ *
              Complex.exp (u₀ * v₀ / ((Real.cosh (a - b) / (Real.cosh a * Real.cosh b) : ℝ) : ℂ))))
        = ((Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ *
            ((Real.cosh (a - b) / (Real.cosh a * Real.cosh b) : ℝ) : ℂ)⁻¹) *
            (Complex.exp (-((Real.tanh a : ℂ) * conj (g 0) * conj (g 1)) -
              (Real.tanh b : ℂ) * f 0 * f 1) *
              Complex.exp ((Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ * conj (g 1) * f 1) *
              Complex.exp (u₀ * v₀ /
                ((Real.cosh (a - b) / (Real.cosh a * Real.cosh b) : ℝ) : ℂ))) := by
            ring
      _ = ((Real.cosh (a - b) : ℂ)⁻¹) * Complex.exp
            (-((Real.tanh a : ℂ) * conj (g 0) * conj (g 1)) - (Real.tanh b : ℂ) * f 0 * f 1 +
              (Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ * conj (g 1) * f 1 +
              u₀ * v₀ / ((Real.cosh (a - b) / (Real.cosh a * Real.cosh b) : ℝ) : ℂ)) := by
            rw [hinv, ← Complex.exp_add, ← Complex.exp_add]
  rw [hpref]
  congr 2
  dsimp [u₀, v₀]
  let D : ℝ := Real.cosh (a - b) / (Real.cosh a * Real.cosh b)
  have hD : D ≠ 0 := div_ne_zero hcab (mul_ne_zero hca hcb)
  have hc_g0f0 : (Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ / (D : ℂ) =
      (Real.cosh (a - b) : ℂ)⁻¹ := by
    exact_mod_cast (by dsimp [D]; field_simp [hca, hcb, hcab] :
      (Real.cosh a)⁻¹ * (Real.cosh b)⁻¹ / D = (Real.cosh (a - b))⁻¹)
  have hc_g1f1 : (Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ +
      (Real.tanh a : ℂ) * (Real.cosh b : ℂ)⁻¹ *
        ((Real.tanh b : ℂ) * (Real.cosh a : ℂ)⁻¹) / (D : ℂ) =
      (Real.cosh (a - b) : ℂ)⁻¹ := by
    exact_mod_cast (by
      dsimp [D]
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.cosh_sub]
      field_simp [hca, hcb, Real.cosh_sub a b ▸ hcab]
      ring :
      (Real.cosh a)⁻¹ * (Real.cosh b)⁻¹ +
        Real.tanh a * (Real.cosh b)⁻¹ * (Real.tanh b * (Real.cosh a)⁻¹) / D =
        (Real.cosh (a - b))⁻¹)
  have hc_f0f1 : -(Real.tanh b : ℂ) +
      (Real.tanh a : ℂ) * (Real.cosh b : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ / (D : ℂ) =
      (Real.tanh (a - b) : ℂ) := by
    exact_mod_cast (by
      dsimp [D]
      have hsin_a : Real.sinh a =
          Real.sinh (a - b) * Real.cosh b + Real.cosh (a - b) * Real.sinh b := by
        simpa [sub_add_cancel] using Real.sinh_add (a - b) b
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
      field_simp [hca, hcb, hcab]
      rw [hsin_a]
      ring :
      -Real.tanh b + Real.tanh a * (Real.cosh b)⁻¹ * (Real.cosh b)⁻¹ / D = Real.tanh (a - b))
  have hc_g0g1 : -(Real.tanh a : ℂ) +
      (Real.cosh a : ℂ)⁻¹ * ((Real.tanh b : ℂ) * (Real.cosh a : ℂ)⁻¹) / (D : ℂ) =
      -(Real.tanh (a - b) : ℂ) := by
    exact_mod_cast (by
      dsimp [D]
      have hsin_b : Real.sinh b =
          Real.sinh a * Real.cosh (a - b) - Real.cosh a * Real.sinh (a - b) := by
        simpa [sub_sub_cancel] using Real.sinh_sub a (a - b)
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
      field_simp [hca, hcb, hcab]
      rw [hsin_b]
      ring :
      -Real.tanh a + (Real.cosh a)⁻¹ * (Real.tanh b * (Real.cosh a)⁻¹) / D = -Real.tanh (a - b))
  have hsplit : -((Real.tanh a : ℂ) * conj (g 0) * conj (g 1)) - (Real.tanh b : ℂ) * f 0 * f 1 +
      (Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ * conj (g 1) * f 1 +
      ((Real.cosh a : ℂ)⁻¹ * conj (g 0) + (Real.tanh a : ℂ) * (Real.cosh b : ℂ)⁻¹ * f 1) *
        ((Real.cosh b : ℂ)⁻¹ * f 0 + (Real.tanh b : ℂ) * (Real.cosh a : ℂ)⁻¹ * conj (g 1)) /
        (D : ℂ) =
      ((Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ / (D : ℂ)) * (conj (g 0) * f 0) +
      ((Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ +
        (Real.tanh a : ℂ) * (Real.cosh b : ℂ)⁻¹ *
          ((Real.tanh b : ℂ) * (Real.cosh a : ℂ)⁻¹) / (D : ℂ)) * (conj (g 1) * f 1) +
      (-(Real.tanh b : ℂ) +
        (Real.tanh a : ℂ) * (Real.cosh b : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ / (D : ℂ)) * (f 0 * f 1) +
      (-(Real.tanh a : ℂ) +
        (Real.cosh a : ℂ)⁻¹ * ((Real.tanh b : ℂ) * (Real.cosh a : ℂ)⁻¹) / (D : ℂ)) *
        (conj (g 0) * conj (g 1)) := by
    ring
  change -((Real.tanh a : ℂ) * conj (g 0) * conj (g 1)) - (Real.tanh b : ℂ) * f 0 * f 1 +
      (Real.cosh a : ℂ)⁻¹ * (Real.cosh b : ℂ)⁻¹ * conj (g 1) * f 1 +
      ((Real.cosh a : ℂ)⁻¹ * conj (g 0) + (Real.tanh a : ℂ) * (Real.cosh b : ℂ)⁻¹ * f 1) *
        ((Real.cosh b : ℂ)⁻¹ * f 0 + (Real.tanh b : ℂ) * (Real.cosh a : ℂ)⁻¹ * conj (g 1)) /
        (D : ℂ) = _
  rw [hsplit, hc_g0f0, hc_g1f1, hc_f0f1, hc_g0g1]
  ring

/-- Reproducing kernel for the Bargmann-space two-mode squeezing operator `bargmannSqueeze r`:
`bargmannSqueezeKernel r z = bargmannSqueezeVec (-r) (conj z)`. -/
def bargmannSqueezeKernel (r : ℝ) (z : Fin 2 → ℂ) :
    Complex.MultiBargmannFockSpace 1 2 :=
  bargmannSqueezeVec (-r) (WithLp.toLp 2 (fun j : Fin 2 ↦ conj (z j)))

/-- Reproducing-kernel action on Bargmann coherent vectors. -/
@[simp] theorem inner_bargmannSqueezeKernel_bargmannExpVec (r : ℝ) (z : Fin 2 → ℂ)
    (f : TwoModeOneParticle) :
    ⟪bargmannSqueezeKernel r z, bargmannExpVec f⟫_ℂ = bargmannSqueezeVec r f z := by
  have h0 : bargmannExpVec f = bargmannSqueezeVec 0 f := by
    ext w
    simp [bargmannExpVec_apply, bargmannSqueezeVec_apply]
  change ⟪bargmannSqueezeVec (-r) (WithLp.toLp 2 (fun j : Fin 2 ↦ conj (z j))),
    bargmannExpVec f⟫_ℂ = _
  rw [h0, inner_bargmannSqueezeVec]
  simp only [sub_zero, Real.cosh_neg, Real.tanh_neg, Complex.ofReal_neg,
    Complex.conj_conj, bargmannSqueezeVec_apply]
  congr 2; ring

private noncomputable def bargmannSqueezeOnSpan (r : ℝ) :
    Submodule.span ℂ (Set.range bargmannExpVec) →ₗ[ℂ]
      Complex.MultiBargmannFockSpace 1 2 :=
  let E := Submodule.span ℂ (Set.range bargmannExpVec)
  have hprop : ∀ F ∈ E, Differentiable ℂ (fun z : Fin 2 → ℂ ↦ ⟪bargmannSqueezeKernel r z, F⟫_ℂ) ∧
      MemLp (fun z : Fin 2 → ℂ ↦ ⟪bargmannSqueezeKernel r z, F⟫_ℂ) 2
        (Complex.gaussianPiMeasure 1 2) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      simp_rw [inner_bargmannSqueezeKernel_bargmannExpVec]
      exact ⟨(bargmannSqueezeVec r f).differentiable, (bargmannSqueezeVec r f).memLp⟩
    | zero =>
      simp_rw [inner_zero_right]
      exact ⟨differentiable_const 0, MemLp.zero⟩
    | add x y _ _ ihx ihy =>
      simp_rw [inner_add_right]
      exact ⟨ihx.1.add ihy.1, ihx.2.add ihy.2⟩
    | smul c x _ ihx =>
      simp_rw [inner_smul_right]
      exact ⟨ihx.1.const_mul c, ihx.2.const_mul c⟩
  { toFun := fun F ↦ Complex.MultiBargmannFockSpace.ofEntire (hprop F.1 F.2).1 (hprop F.1 F.2).2
    map_add' := fun F G ↦ by
      ext z
      simp only [Complex.MultiBargmannFockSpace.add_apply,
        Complex.MultiBargmannFockSpace.ofEntire_apply, Submodule.coe_add, inner_add_right]
    map_smul' := fun c F ↦ by
      ext z
      simp only [Complex.MultiBargmannFockSpace.smul_apply,
        Complex.MultiBargmannFockSpace.ofEntire_apply, SetLike.val_smul, inner_smul_right,
        RingHom.id_apply] }

private theorem bargmannSqueezeOnSpan_apply (r : ℝ)
    (F : Submodule.span ℂ (Set.range bargmannExpVec)) (z : Fin 2 → ℂ) :
    bargmannSqueezeOnSpan r F z =
      ⟪bargmannSqueezeKernel r z, (F : Complex.MultiBargmannFockSpace 1 2)⟫_ℂ := by
  dsimp [bargmannSqueezeOnSpan]
  rw [Complex.MultiBargmannFockSpace.ofEntire_apply]

private theorem bargmannSqueezeOnSpan_bargmannExpVec (r : ℝ) (f : TwoModeOneParticle) :
    bargmannSqueezeOnSpan r ⟨bargmannExpVec f, Submodule.subset_span ⟨f, rfl⟩⟩ =
      bargmannSqueezeVec r f := by
  ext z
  rw [bargmannSqueezeOnSpan_apply, inner_bargmannSqueezeKernel_bargmannExpVec]

private theorem inner_bargmannSqueezeOnSpan (r : ℝ)
    (F G : Submodule.span ℂ (Set.range bargmannExpVec)) :
    ⟪bargmannSqueezeOnSpan r F, bargmannSqueezeOnSpan r G⟫_ℂ =
      ⟪(F : Complex.MultiBargmannFockSpace 1 2), (G : Complex.MultiBargmannFockSpace 1 2)⟫_ℂ := by
  rcases F with ⟨F, hF⟩
  rcases G with ⟨G, hG⟩
  induction hF using Submodule.span_induction generalizing G with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    induction hG using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      change ⟪bargmannSqueezeOnSpan r ⟨bargmannExpVec f, Submodule.subset_span ⟨f, rfl⟩⟩,
          bargmannSqueezeOnSpan r ⟨bargmannExpVec g, Submodule.subset_span ⟨g, rfl⟩⟩⟫_ℂ =
        ⟪bargmannExpVec f, bargmannExpVec g⟫_ℂ
      rw [bargmannSqueezeOnSpan_bargmannExpVec, bargmannSqueezeOnSpan_bargmannExpVec,
        inner_bargmannSqueezeVec]
      simp only [sub_self, Real.cosh_zero, Real.tanh_zero, Complex.ofReal_one,
        Complex.ofReal_zero, inv_one, one_mul, zero_mul, sub_zero, add_zero, inner_bargmannExpVec]
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct]; dsimp [dotProduct]; rw [Fin.sum_univ_two]
      simp [mul_comm]
    | zero =>
      change ⟪bargmannSqueezeOnSpan r ⟨bargmannExpVec f, _⟩, bargmannSqueezeOnSpan r 0⟫_ℂ =
        ⟪bargmannExpVec f, 0⟫_ℂ
      simp
    | add y₁ y₂ hy₁ hy₂ ihy₁ ihy₂ =>
      change ⟪bargmannSqueezeOnSpan r ⟨bargmannExpVec f, Submodule.subset_span ⟨f, rfl⟩⟩,
          bargmannSqueezeOnSpan r (⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩)⟫_ℂ =
        ⟪bargmannExpVec f, (⟨y₁, hy₁⟩ : Submodule.span ℂ (Set.range bargmannExpVec)).1 +
          (⟨y₂, hy₂⟩ : Submodule.span ℂ (Set.range bargmannExpVec)).1⟫_ℂ
      rw [map_add, inner_add_right, inner_add_right, ihy₁, ihy₂]
    | smul c y hy ihy =>
      change ⟪bargmannSqueezeOnSpan r ⟨bargmannExpVec f, Submodule.subset_span ⟨f, rfl⟩⟩,
          bargmannSqueezeOnSpan r (c • ⟨y, hy⟩)⟫_ℂ =
        ⟪bargmannExpVec f, c • (⟨y, hy⟩ : Submodule.span ℂ (Set.range bargmannExpVec)).1⟫_ℂ
      rw [map_smul, inner_smul_right, inner_smul_right, ihy]
  | zero =>
    change ⟪bargmannSqueezeOnSpan r 0, bargmannSqueezeOnSpan r ⟨G, hG⟩⟫_ℂ = ⟪0, G⟫_ℂ
    simp
  | add x₁ x₂ hx₁ hx₂ ihx₁ ihx₂ =>
    change ⟪bargmannSqueezeOnSpan r (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩),
        bargmannSqueezeOnSpan r ⟨G, hG⟩⟫_ℂ =
      ⟪(⟨x₁, hx₁⟩ : Submodule.span ℂ (Set.range bargmannExpVec)).1 +
        (⟨x₂, hx₂⟩ : Submodule.span ℂ (Set.range bargmannExpVec)).1, G⟫_ℂ
    rw [map_add, inner_add_left, inner_add_left, ihx₁ G hG, ihx₂ G hG]
  | smul c x hx ihx =>
    change ⟪bargmannSqueezeOnSpan r (c • ⟨x, hx⟩), bargmannSqueezeOnSpan r ⟨G, hG⟩⟫_ℂ =
      ⟪c • (⟨x, hx⟩ : Submodule.span ℂ (Set.range bargmannExpVec)).1, G⟫_ℂ
    rw [map_smul, inner_smul_left, inner_smul_left, ihx G hG]

private theorem bargmannSqueezeOnSpan_norm (r : ℝ)
    (F : Submodule.span ℂ (Set.range bargmannExpVec)) :
    ‖bargmannSqueezeOnSpan r F‖ =
      ‖(Submodule.span ℂ (Set.range bargmannExpVec)).subtype F‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective ?_)
  have h1 : (‖bargmannSqueezeOnSpan r F‖ : ℂ) ^ 2 =
      ⟪bargmannSqueezeOnSpan r F, bargmannSqueezeOnSpan r F⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K _).symm
  have h2 : (‖(Submodule.span ℂ (Set.range bargmannExpVec)).subtype F‖ : ℂ) ^ 2 =
      ⟪(Submodule.span ℂ (Set.range bargmannExpVec)).subtype F,
        (Submodule.span ℂ (Set.range bargmannExpVec)).subtype F⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K _).symm
  push_cast
  rw [h1, h2]
  exact inner_bargmannSqueezeOnSpan r F F

/-- Isometric two-mode squeezing operator on `Complex.MultiBargmannFockSpace 1 2`. -/
def bargmannSqueeze (r : ℝ) :
    Complex.MultiBargmannFockSpace 1 2 →ₗᵢ[ℂ] Complex.MultiBargmannFockSpace 1 2 :=
  (bargmannSqueezeOnSpan r).extendOfIsometry
    (e := (Submodule.span ℂ (Set.range bargmannExpVec)).subtype)
    dense_span_range_bargmannExpVec.denseRange_val (bargmannSqueezeOnSpan_norm r)

/-- Action of `bargmannSqueeze r` on `bargmannExpVec f`. -/
@[simp] theorem bargmannSqueeze_bargmannExpVec (r : ℝ) (f : TwoModeOneParticle) :
    bargmannSqueeze r (bargmannExpVec f) = bargmannSqueezeVec r f := by
  have h := (bargmannSqueezeOnSpan r).extendOfIsometry_eq
    (e := (Submodule.span ℂ (Set.range bargmannExpVec)).subtype)
    dense_span_range_bargmannExpVec.denseRange_val (bargmannSqueezeOnSpan_norm r)
    ⟨bargmannExpVec f, Submodule.subset_span ⟨f, rfl⟩⟩
  exact h.trans (bargmannSqueezeOnSpan_bargmannExpVec r f)

/-- Reproducing-kernel integral representation
`(bargmannSqueeze r F) z = ⟪bargmannSqueezeKernel r z, F⟫_ℂ`
for every `F : Complex.MultiBargmannFockSpace 1 2` and `z : Fin 2 → ℂ`. -/
theorem bargmannSqueeze_apply (r : ℝ) (F : Complex.MultiBargmannFockSpace 1 2)
    (z : Fin 2 → ℂ) :
    bargmannSqueeze r F z = ⟪bargmannSqueezeKernel r z, F⟫_ℂ := by
  have hcontL : Continuous fun G : Complex.MultiBargmannFockSpace 1 2 ↦ bargmannSqueeze r G z :=
    (continuous_multiBargmannFockSpace_eval z).comp (bargmannSqueeze r).continuous
  have hcontR : Continuous fun G : Complex.MultiBargmannFockSpace 1 2 ↦
      ⟪bargmannSqueezeKernel r z, G⟫_ℂ :=
    (innerSL ℂ (bargmannSqueezeKernel r z)).continuous
  refine congr_fun (Continuous.ext_on dense_span_range_bargmannExpVec hcontL hcontR ?_) F
  intro G hG
  have h := (bargmannSqueezeOnSpan r).extendOfIsometry_eq
    (e := (Submodule.span ℂ (Set.range bargmannExpVec)).subtype)
    dense_span_range_bargmannExpVec.denseRange_val (bargmannSqueezeOnSpan_norm r) ⟨G, hG⟩
  change bargmannSqueeze r G z = ⟪bargmannSqueezeKernel r z, G⟫_ℂ
  rw [← bargmannSqueezeOnSpan_apply r ⟨G, hG⟩ z]
  exact congrArg (fun H : Complex.MultiBargmannFockSpace 1 2 ↦ H z) h

/-- Group law `bargmannSqueeze r (bargmannSqueeze s F) = bargmannSqueeze (r + s) F`. -/
theorem bargmannSqueeze_comp (r s : ℝ) (F : Complex.MultiBargmannFockSpace 1 2) :
    bargmannSqueeze r (bargmannSqueeze s F) = bargmannSqueeze (r + s) F := by
  have hcontL : Continuous fun G : Complex.MultiBargmannFockSpace 1 2 ↦
      bargmannSqueeze r (bargmannSqueeze s G) :=
    (bargmannSqueeze r).continuous.comp (bargmannSqueeze s).continuous
  have hcontR : Continuous fun G : Complex.MultiBargmannFockSpace 1 2 ↦
      bargmannSqueeze (r + s) G :=
    (bargmannSqueeze (r + s)).continuous
  refine congr_fun (Continuous.ext_on dense_span_range_bargmannExpVec hcontL hcontR ?_) F
  intro G hG
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    change bargmannSqueeze r (bargmannSqueeze s (bargmannExpVec f)) =
      bargmannSqueeze (r + s) (bargmannExpVec f)
    rw [bargmannSqueeze_bargmannExpVec, bargmannSqueeze_bargmannExpVec]
    ext z
    rw [bargmannSqueeze_apply]
    change ⟪bargmannSqueezeVec (-r) (WithLp.toLp 2 (fun j : Fin 2 ↦ conj (z j))),
      bargmannSqueezeVec s f⟫_ℂ = bargmannSqueezeVec (r + s) f z
    rw [inner_bargmannSqueezeVec, bargmannSqueezeVec_apply]
    simp only [show -r - s = -(r + s) by ring, Real.cosh_neg, Real.tanh_neg, Complex.ofReal_neg,
      Complex.conj_conj]
    congr 2; ring
  | zero => simp
  | add x y _ _ ihx ihy =>
    dsimp only at ihx ihy ⊢
    rw [map_add, map_add, map_add, ihx, ihy]
  | smul c x _ ihx =>
    dsimp only at ihx ⊢
    rw [map_smul, map_smul, map_smul, ihx]

/-- Identity at `r = 0`: `bargmannSqueeze 0 F = F`. -/
@[simp] theorem bargmannSqueeze_zero (F : Complex.MultiBargmannFockSpace 1 2) :
    bargmannSqueeze 0 F = F := by
  refine congr_fun (Continuous.ext_on dense_span_range_bargmannExpVec
    (bargmannSqueeze 0).continuous continuous_id ?_) F
  intro G hG
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    change bargmannSqueeze 0 (bargmannExpVec f) = bargmannExpVec f
    rw [bargmannSqueeze_bargmannExpVec]
    ext z
    simp [bargmannSqueezeVec_apply, bargmannExpVec_apply]
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [map_add, ihx, ihy]; rfl
  | smul c x _ ihx =>
    rw [map_smul, ihx]; rfl

/-- Unitary two-mode squeezing equivalence on `Complex.MultiBargmannFockSpace 1 2`. -/
def bargmannSqueezeEquiv (r : ℝ) :
    Complex.MultiBargmannFockSpace 1 2 ≃ₗᵢ[ℂ] Complex.MultiBargmannFockSpace 1 2 where
  toLinearEquiv :=
    { toLinearMap := (bargmannSqueeze r).toLinearMap
      invFun := bargmannSqueeze (-r)
      left_inv := fun F ↦ by
        change bargmannSqueeze (-r) (bargmannSqueeze r F) = F
        rw [bargmannSqueeze_comp, neg_add_cancel, bargmannSqueeze_zero]
      right_inv := fun F ↦ by
        change bargmannSqueeze r (bargmannSqueeze (-r) F) = F
        rw [bargmannSqueeze_comp, add_neg_cancel, bargmannSqueeze_zero] }
  norm_map' := (bargmannSqueeze r).norm_map

@[simp] theorem bargmannSqueezeEquiv_apply (r : ℝ) (F : Complex.MultiBargmannFockSpace 1 2) :
    bargmannSqueezeEquiv r F = bargmannSqueeze r F := by rfl

@[simp] theorem bargmannSqueezeEquiv_symm (r : ℝ) :
    (bargmannSqueezeEquiv r).symm = bargmannSqueezeEquiv (-r) := by
  ext F
  rfl

/-- Unitary two-mode squeezing operator on `SymFock TwoModeOneParticle`:
$$\hat U(r) = \exp\!\bigl[r\bigl(\hat a_0^\dagger \hat a_1^\dagger
  - \hat a_0 \hat a_1\bigr)\bigr].$$ -/
def twoModeSqueezeOp (r : ℝ) :
    SymFock TwoModeOneParticle ≃ₗᵢ[ℂ] SymFock TwoModeOneParticle :=
  twoModeBargmannEquiv.trans ((bargmannSqueezeEquiv r).trans twoModeBargmannEquiv.symm)

/-- Unfolding lemma for `twoModeSqueezeOp`. -/
theorem twoModeSqueezeOp_apply (r : ℝ) (Ψ : SymFock TwoModeOneParticle) :
    twoModeSqueezeOp r Ψ =
      twoModeBargmannEquiv.symm (bargmannSqueeze r (twoModeBargmannEquiv Ψ)) := by rfl

/-- Action of `twoModeSqueezeOp r` on `expVec f`. -/
@[simp] theorem twoModeSqueezeOp_expVec (r : ℝ) (f : TwoModeOneParticle) :
    twoModeSqueezeOp r (expVec f) = twoModeBargmannEquiv.symm (bargmannSqueezeVec r f) := by
  rw [twoModeSqueezeOp_apply, twoModeBargmannEquiv_expVec, bargmannSqueeze_bargmannExpVec]

/-- Group law `twoModeSqueezeOp r (twoModeSqueezeOp s Ψ) = twoModeSqueezeOp (r + s) Ψ`. -/
theorem twoModeSqueezeOp_comp (r s : ℝ) (Ψ : SymFock TwoModeOneParticle) :
    twoModeSqueezeOp r (twoModeSqueezeOp s Ψ) = twoModeSqueezeOp (r + s) Ψ := by
  simp only [twoModeSqueezeOp_apply, twoModeBargmannEquiv.apply_symm_apply, bargmannSqueeze_comp]

/-- Identity at `r = 0`: `twoModeSqueezeOp 0 Ψ = Ψ`. -/
@[simp] theorem twoModeSqueezeOp_zero (Ψ : SymFock TwoModeOneParticle) :
    twoModeSqueezeOp 0 Ψ = Ψ := by
  simp only [twoModeSqueezeOp_apply, bargmannSqueeze_zero, twoModeBargmannEquiv.symm_apply_apply]

/-- Adjoint / inverse of `twoModeSqueezeOp r`:
`(twoModeSqueezeOp r).symm = twoModeSqueezeOp (-r)`. -/
@[simp] theorem twoModeSqueezeOp_symm (r : ℝ) :
    (twoModeSqueezeOp r).symm = twoModeSqueezeOp (-r) := by
  ext Ψ : 1
  rw [LinearIsometryEquiv.symm_apply_eq, twoModeSqueezeOp_comp, add_neg_cancel,
    twoModeSqueezeOp_zero]

/-- Explicit two-mode squeezed-vacuum Fock expansion:
$$\hat U(r)|0, 0\rangle = \frac{1}{\cosh r} \sum_{k=0}^{\infty} (\tanh r)^k |k, k\rangle.$$ -/
theorem twoModeSqueezeOp_vacuum (r : ℝ) :
    HasSum (fun k : ℕ ↦
      (((Real.cosh r : ℂ)⁻¹ * (Real.tanh r : ℂ) ^ k)) • twoModeKet k k)
      (twoModeSqueezeOp r vacuum) := by
  have hsumB : HasSum (fun k : ℕ ↦
      (((Real.cosh r : ℂ)⁻¹ * (Real.tanh r : ℂ) ^ k)) •
        Complex.multiFockMonomial 1 2 ![k, k])
      (bargmannSqueezeVec r 0) := by
    have hnorm : Summable fun k : ℕ ↦
        ‖(((Real.cosh r : ℂ)⁻¹ * (Real.tanh r : ℂ) ^ k)) •
          Complex.multiFockMonomial 1 2 ![k, k]‖ := by
      have hgeom : Summable fun k : ℕ ↦ (Real.cosh r)⁻¹ * |Real.tanh r| ^ k :=
        (summable_geometric_of_lt_one (abs_nonneg _) (abs_tanh_lt_one r)).mul_left _
      refine hgeom.congr fun k ↦ ?_
      have hmon : ‖Complex.multiFockMonomial 1 2 ![k, k]‖ = 1 := by
        rw [← Complex.coe_multiFockMonomialBasis]
        exact (Complex.multiFockMonomialBasis 1 2).orthonormal.1 ![k, k]
      rw [norm_smul, hmon, mul_one, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.cosh_pos r).le, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    let S : Complex.MultiBargmannFockSpace 1 2 := ∑' k : ℕ,
      (((Real.cosh r : ℂ)⁻¹ * (Real.tanh r : ℂ) ^ k)) •
        Complex.multiFockMonomial 1 2 ![k, k]
    have hS : HasSum (fun k : ℕ ↦
        (((Real.cosh r : ℂ)⁻¹ * (Real.tanh r : ℂ) ^ k)) •
          Complex.multiFockMonomial 1 2 ![k, k]) S := hnorm.of_norm.hasSum
    suffices hSeq : S = bargmannSqueezeVec r 0 from hSeq ▸ hS
    ext z
    have heval : HasSum (fun k : ℕ ↦
        (((Real.cosh r : ℂ)⁻¹ * (Real.tanh r : ℂ) ^ k)) *
          Complex.multiFockMonomial 1 2 ![k, k] z) (S z) := by
      have hcont := (innerSL ℂ (bargmannExpVec
        (WithLp.toLp 2 (fun j : Fin 2 ↦ conj (z j))))).hasSum hS
      simp only [innerSL_apply_apply, ← multiBargmannFockSpace_apply_eq_inner,
        inner_smul_right] at hcont
      exact hcont
    have hexp : HasSum (fun k : ℕ ↦
        (((Real.cosh r : ℂ)⁻¹ * (Real.tanh r : ℂ) ^ k)) *
          Complex.multiFockMonomial 1 2 ![k, k] z) (bargmannSqueezeVec r 0 z) := by
      have hval : bargmannSqueezeVec r 0 z =
          (Real.cosh r : ℂ)⁻¹ * Complex.exp ((Real.tanh r : ℂ) * z 0 * z 1) := by
        simp [bargmannSqueezeVec_apply]
      rw [hval]
      have hser := (NormedSpace.expSeries_div_hasSum_exp
        ((Real.tanh r : ℂ) * z 0 * z 1)).mul_left ((Real.cosh r : ℂ)⁻¹)
      rw [← Complex.exp_eq_exp_ℂ] at hser
      refine hser.congr_fun fun k ↦ ?_
      rw [Complex.multiFockMonomial_apply, Fin.sum_univ_two, Fin.prod_univ_two,
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow,
        one_div, mul_pow]
      have hsqk_real : Real.sqrt ((k.factorial : ℝ) * (k.factorial : ℝ)) = k.factorial := by
        rw [← sq, Real.sqrt_sq (Nat.cast_nonneg _)]
      rw [Real.sqrt_inv, hsqk_real]
      push_cast
      ring
    exact heval.unique hexp
  have himg := hsumB.map
    (twoModeBargmannEquiv.symm :
      Complex.MultiBargmannFockSpace 1 2 →ₗ[ℂ] SymFock TwoModeOneParticle)
    twoModeBargmannEquiv.symm.continuous
  have hv : expVec (0 : TwoModeOneParticle) = vacuum := expVec_zero_vec
  have hlim : (twoModeBargmannEquiv.symm :
      Complex.MultiBargmannFockSpace 1 2 →ₗ[ℂ] SymFock TwoModeOneParticle)
      (bargmannSqueezeVec r 0) = twoModeSqueezeOp r vacuum := by
    change twoModeBargmannEquiv.symm (bargmannSqueezeVec r 0) = twoModeSqueezeOp r vacuum
    rw [← hv, twoModeSqueezeOp_expVec]
  rw [hlim] at himg
  refine himg.congr_fun fun k ↦ ?_
  change ((Real.cosh r : ℂ)⁻¹ * (Real.tanh r : ℂ) ^ k) • twoModeKet k k =
    twoModeBargmannEquiv.symm
      (((Real.cosh r : ℂ)⁻¹ * (Real.tanh r : ℂ) ^ k) •
        Complex.multiFockMonomial 1 2 ![k, k])
  rw [LinearIsometryEquiv.map_smul, twoModeBargmannEquiv_symm_multiFockMonomial]
  rfl

private noncomputable def squeezeKernelSchwartz (r : ℝ) (z : Fin 2 → ℂ) :
    SchwartzFock TwoModeOneParticle :=
  ⟨twoModeBargmannEquiv.symm (bargmannSqueezeKernel r z), by
    refine schwartzFock_of_mul_monomial_memLp (bargmannSqueezeKernel r z) fun m₁ m₂ ↦ ?_
    have ht : ‖(-(Real.tanh (-r) : ℂ))‖ < 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact abs_tanh_lt_one (-r)
    have hmem := (memLp_monomial_mul_exp_quad_gaussianPiMeasure ht
      (fun j ↦ (Real.cosh (-r) : ℂ)⁻¹ * conj (z j)) m₁ m₂).const_mul
      (((Real.cosh (-r) : ℂ)⁻¹) *
        Complex.exp (-((Real.tanh (-r) : ℂ) * conj (z 0) * conj (z 1))))
    refine MemLp.ae_eq (ae_of_all _ fun w ↦ ?_) hmem
    dsimp only
    rw [bargmannSqueezeKernel, bargmannSqueezeVec_apply]
    have hexp : Complex.exp (-((Real.tanh (-r) : ℂ) * conj (z 0) * conj (z 1))) *
        Complex.exp ((Real.cosh (-r) : ℂ)⁻¹ * conj (z 0) * w 0 +
          (Real.cosh (-r) : ℂ)⁻¹ * conj (z 1) * w 1 -
          -(Real.tanh (-r) : ℂ) * w 0 * w 1) =
        Complex.exp ((Real.cosh (-r) : ℂ)⁻¹ * (conj (z 0) * w 0 + conj (z 1) * w 1) +
          (Real.tanh (-r) : ℂ) * w 0 * w 1 -
          (Real.tanh (-r) : ℂ) * conj (z 0) * conj (z 1)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc ((Real.cosh (-r) : ℂ)⁻¹ *
          Complex.exp (-((Real.tanh (-r) : ℂ) * conj (z 0) * conj (z 1)))) *
          (w 0 ^ m₁ * w 1 ^ m₂ * Complex.exp
            ((Real.cosh (-r) : ℂ)⁻¹ * conj (z 0) * w 0 +
              (Real.cosh (-r) : ℂ)⁻¹ * conj (z 1) * w 1 -
              -(Real.tanh (-r) : ℂ) * w 0 * w 1))
        = (Real.cosh (-r) : ℂ)⁻¹ * (w 0 ^ m₁ * w 1 ^ m₂) *
            (Complex.exp (-((Real.tanh (-r) : ℂ) * conj (z 0) * conj (z 1))) *
              Complex.exp ((Real.cosh (-r) : ℂ)⁻¹ * conj (z 0) * w 0 +
                (Real.cosh (-r) : ℂ)⁻¹ * conj (z 1) * w 1 -
                -(Real.tanh (-r) : ℂ) * w 0 * w 1)) := by ring
      _ = _ := by rw [hexp]; ring⟩

private theorem coe_squeezeKernelSchwartz (r : ℝ) (z : Fin 2 → ℂ) :
    (squeezeKernelSchwartz r z : SymFock TwoModeOneParticle) =
      twoModeBargmannEquiv.symm (bargmannSqueezeKernel r z) := rfl

private theorem coe_twoModeAnnihil_expVecSchwartz (j : Fin 2) (f : TwoModeOneParticle) :
    (twoModeAnnihil j (expVecSchwartz f) : SymFock TwoModeOneParticle) = f j • expVec f := by
  change (annihilSchwartz (twoModeBasisVec j) (expVecSchwartz f) :
      SymFock TwoModeOneParticle) = f j • expVec f
  have hsub : (⟨(expVecSchwartz f : SymFock TwoModeOneParticle),
      schwartzFock_le_numberOpSqrt_domain (expVecSchwartz f).2⟩ :
      (annihilOp (twoModeBasisVec j)).domain) =
      ⟨expVec f, expVec_mem_numberOpSqrt_domain f⟩ :=
    Subtype.ext (coe_expVecSchwartz f)
  rw [coe_annihilSchwartz, hsub, annihilOp_expVec, inner_twoModeBasisVec_left]

private theorem twoModeCreate_bargmann (j : Fin 2) (Ψ : SchwartzFock TwoModeOneParticle)
    (w : Fin 2 → ℂ) :
    twoModeBargmannEquiv (twoModeCreate j Ψ : SymFock TwoModeOneParticle) w =
      w j * twoModeBargmannEquiv (Ψ : SymFock TwoModeOneParticle) w := by
  let ew : TwoModeOneParticle := WithLp.toLp 2 (fun k : Fin 2 ↦ conj (w k))
  rw [multiBargmannFockSpace_apply_eq_inner, multiBargmannFockSpace_apply_eq_inner]
  change ⟪bargmannExpVec ew,
      twoModeBargmannEquiv (twoModeCreate j Ψ : SymFock TwoModeOneParticle)⟫_ℂ =
    w j * ⟪bargmannExpVec ew, twoModeBargmannEquiv (Ψ : SymFock TwoModeOneParticle)⟫_ℂ
  rw [← twoModeBargmannEquiv_expVec ew,
    twoModeBargmannEquiv.inner_map_map, twoModeBargmannEquiv.inner_map_map,
    ← coe_expVecSchwartz ew, ← inner_twoModeAnnihil_eq_inner_twoModeCreate j,
    coe_twoModeAnnihil_expVecSchwartz, inner_smul_left]
  simp [ew]

private lemma complex_binomial_tail_bound (a t : ℂ) (ht : ‖t‖ ≤ 1) (n : ℕ) :
    ‖(a + t) ^ n - a ^ n - (n : ℂ) * a ^ (n - 1) * t‖ ≤
      ‖t‖ ^ 2 * (‖a‖ + 1) ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, pow_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul,
        add_sub_cancel_left, sub_self, norm_zero]
      positivity
    | succ k =>
      have hk2 : k + 1 + 1 = k + 2 := by ring
      rw [hk2]
      have hsum : (t + a) ^ (k + 2) =
          ∑ i ∈ Finset.range (k + 3), t ^ i * a ^ (k + 2 - i) * ((k + 2).choose i : ℂ) :=
        add_pow t a (k + 2)
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
      simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        one_mul] at hsum
      have hdiff : (a + t) ^ (k + 2) - a ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * a ^ (k + 1) * t =
          ∑ i ∈ Finset.range (k + 1),
            t ^ (i + 2) * a ^ (k - i) * ((k + 2).choose (i + 2) : ℂ) := by
        rw [add_comm a t, hsum]
        have hsub : ∀ i ∈ Finset.range (k + 1), k + 2 - (i + 2) = k - i := fun i _ ↦ by omega
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [hsub i hi]]
        have h1c : ((k + 2).choose (0 + 1) : ℂ) = (k + 2 : ℂ) := by
          exact_mod_cast Nat.choose_one_right (k + 2)
        have hsub1 : k + 2 - (0 + 1) = k + 1 := by omega
        rw [hsub1, h1c, show (0 : ℕ) + 1 = 1 by rfl, pow_one]
        push_cast
        ring
      rw [show k + 2 - 1 = k + 1 by omega, hdiff]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i ∈ Finset.range (k + 1),
          ‖t ^ (i + 2) * a ^ (k - i) * ((k + 2).choose (i + 2) : ℂ)‖ ≤
            ‖t‖ ^ 2 * (1 ^ (i + 2) * ‖a‖ ^ (k + 2 - (i + 2)) *
              ((k + 2).choose (i + 2) : ℝ)) := fun i _ ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, one_pow, one_mul,
          show k + 2 - (i + 2) = k - i by omega, pow_add ‖t‖ i 2]
        have hti : ‖t‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg t) ht
        calc ‖t‖ ^ i * ‖t‖ ^ 2 * ‖a‖ ^ (k - i) * ((k + 2).choose (i + 2) : ℝ)
            ≤ 1 * ‖t‖ ^ 2 * ‖a‖ ^ (k - i) * ((k + 2).choose (i + 2) : ℝ) := by gcongr
          _ = ‖t‖ ^ 2 * (‖a‖ ^ (k - i) * ((k + 2).choose (i + 2) : ℝ)) := by ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hfull : (1 + ‖a‖) ^ (k + 2) =
          ∑ i ∈ Finset.range (k + 3), 1 ^ i * ‖a‖ ^ (k + 2 - i) * ((k + 2).choose i : ℝ) :=
        add_pow 1 ‖a‖ (k + 2)
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hfull
      have hle : ∑ i ∈ Finset.range (k + 1),
          1 ^ (i + 2) * ‖a‖ ^ (k + 2 - (i + 2)) * ((k + 2).choose (i + 2) : ℝ) ≤
          (1 + ‖a‖) ^ (k + 2) := by
        have hp0 : (0 : ℝ) ≤
            1 ^ (0 + 1) * ‖a‖ ^ (k + 2 - (0 + 1)) * ((k + 2).choose (0 + 1) : ℝ) := by positivity
        have hp1 : (0 : ℝ) ≤ 1 ^ 0 * ‖a‖ ^ (k + 2 - 0) * ((k + 2).choose 0 : ℝ) := by positivity
        simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 by rfl] at hfull
        linarith
      simpa only [add_comm 1 ‖a‖] using hle

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

private theorem hasDerivAt_expVec (g : TwoModeOneParticle) (j : Fin 2) :
    HasDerivAt (fun t : ℂ ↦ expVec (g + t • twoModeBasisVec j))
      (twoModeCreate j (expVecSchwartz g) : SymFock TwoModeOneParticle) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  let v : SymFock TwoModeOneParticle :=
    (twoModeCreate j (expVecSchwartz g) : SymFock TwoModeOneParticle)
  let g' : TwoModeOneParticle := WithLp.toLp 2 (fun k : Fin 2 ↦ ((‖g k‖ + 1 : ℝ) : ℂ))
  have hpos : 0 < ‖expVec g'‖ := by
    rw [norm_expVec]; exact Real.exp_pos _
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Metric.ball (0 : ℂ) (min 1 (ε / ‖expVec g'‖)) \ {0},
      sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 (lt_min one_pos (div_pos hε hpos))) {0},
      fun t ht ↦ ?_⟩
  rcases ht with ⟨htb, ht0⟩
  rw [mem_ball_zero_iff] at htb
  have ht1 : ‖t‖ ≤ 1 := (htb.le).trans (min_le_left _ _)
  have hteps : ‖t‖ * ‖expVec g'‖ < ε :=
    (lt_div_iff₀ hpos).mp (htb.trans_le (min_le_right _ _))
  let u : SymFock TwoModeOneParticle := expVec (g + t • twoModeBasisVec j) - expVec g - t • v
  have hslope : slope (fun s : ℂ ↦ expVec (g + s • twoModeBasisVec j)) 0 t - v =
      t⁻¹ • u := by
    dsimp [u]
    rw [slope_def_module, sub_zero, zero_smul, add_zero]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  rw [dist_eq_norm, hslope, norm_smul, norm_inv]
  have hunorm : ‖u‖ ≤ ‖t‖ ^ 2 * ‖expVec g'‖ := by
    have hsq : ‖u‖ ^ 2 ≤ (‖t‖ ^ 2 * ‖expVec g'‖) ^ 2 := by
      have hu_hasSum : HasSum (fun p : ℕ × ℕ ↦ ‖⟪twoModeKet p.1 p.2, u⟫_ℂ‖ ^ 2) (‖u‖ ^ 2) := by
        simpa only [coe_twoModeHilbertBasis] using twoModeHilbertBasis.hasSum_norm_sq_inner u
      have hg_hasSum : HasSum (fun p : ℕ × ℕ ↦
          ‖t‖ ^ 4 * ‖⟪twoModeKet p.1 p.2, expVec g'⟫_ℂ‖ ^ 2)
          ((‖t‖ ^ 2 * ‖expVec g'‖) ^ 2) := by
        have hsum' : HasSum (fun p : ℕ × ℕ ↦ ‖⟪twoModeKet p.1 p.2, expVec g'⟫_ℂ‖ ^ 2)
            (‖expVec g'‖ ^ 2) := by
          simpa only [coe_twoModeHilbertBasis] using
            twoModeHilbertBasis.hasSum_norm_sq_inner (expVec g')
        simpa only [mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num] using
          hsum'.mul_left (‖t‖ ^ 4)
      refine hasSum_le (fun p ↦ ?_) hu_hasSum hg_hasSum
      have hcoord_le : ‖⟪twoModeKet p.1 p.2, u⟫_ℂ‖ ≤
          ‖t‖ ^ 2 * ‖⟪twoModeKet p.1 p.2, expVec g'⟫_ℂ‖ := by
        have hu_inner : ⟪twoModeKet p.1 p.2, u⟫_ℂ =
            ⟪twoModeKet p.1 p.2, expVec (g + t • twoModeBasisVec j)⟫_ℂ -
              ⟪twoModeKet p.1 p.2, expVec g⟫_ℂ -
              t * ⟪twoModeKet p.1 p.2, v⟫_ℂ := by
          dsimp [u]
          rw [inner_sub_right, inner_sub_right, inner_smul_right]
        rw [hu_inner, inner_twoModeKet_expVec, inner_twoModeKet_expVec, inner_twoModeKet_expVec]
        rcases fin2_cases j with rfl | rfl <;> dsimp only [v]
        · rw [inner_twoModeKet_twoModeCreate_zero, coe_expVecSchwartz, inner_twoModeKet_expVec]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, twoModeBasisVec_apply,
            ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero]
          dsimp [g']
          have hbin := complex_binomial_tail_bound (g 0) t ht1 p.1
          have hfac_pos : (0 : ℝ) < Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) :=
            Real.sqrt_pos.mpr (by positivity)
          cases hp1 : p.1 with
          | zero =>
            simp only [pow_zero, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul,
              mul_zero, sub_self, norm_zero]
            exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
          | succ k₁ =>
            rw [← hp1]
            have hnum : (g 0 + t) ^ p.1 * g 1 ^ p.2 /
                ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) -
                g 0 ^ p.1 * g 1 ^ p.2 /
                  ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) -
                t * (((Real.sqrt (p.1 : ℝ) : ℝ) : ℂ) * (g 0 ^ (p.1 - 1) * g 1 ^ p.2 /
                  ((Real.sqrt (((p.1 - 1).factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ))) =
                (((g 0 + t) ^ p.1 - g 0 ^ p.1 - (p.1 : ℂ) * g 0 ^ (p.1 - 1) * t) * g 1 ^ p.2) /
                  ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
              have hfac_eq : ((Real.sqrt (p.1 : ℝ) : ℝ) : ℂ) /
                  ((Real.sqrt (((p.1 - 1).factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) =
                  (p.1 : ℂ) /
                    ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
                rw [hp1]
                have hsq1 : Real.sqrt (k₁ + 1 : ℝ) /
                    Real.sqrt (((k₁ + 1 - 1).factorial * p.2.factorial : ℕ) : ℝ) =
                    (k₁ + 1 : ℝ) /
                      Real.sqrt (((k₁ + 1).factorial * p.2.factorial : ℕ) : ℝ) := by
                  have hk1 : (0 : ℝ) < k₁ + 1 := by positivity
                  have hmul_cast : (((k₁ + 1).factorial * p.2.factorial : ℕ) : ℝ) =
                      ((k₁ + 1 : ℝ)) * ((k₁.factorial * p.2.factorial : ℕ) : ℝ) := by
                    rw [Nat.factorial_succ]; push_cast; ring
                  rw [Nat.add_sub_cancel, hmul_cast, Real.sqrt_mul hk1.le]
                  field_simp [Real.sqrt_pos.mpr hk1]
                  rw [Real.sq_sqrt hk1.le]
                exact_mod_cast hsq1
              calc (g 0 + t) ^ p.1 * g 1 ^ p.2 /
                    ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) -
                    g 0 ^ p.1 * g 1 ^ p.2 /
                      ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) -
                    t * (((Real.sqrt (p.1 : ℝ) : ℝ) : ℂ) * (g 0 ^ (p.1 - 1) * g 1 ^ p.2 /
                      ((Real.sqrt (((p.1 - 1).factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ)))
                  = ((g 0 + t) ^ p.1 * g 1 ^ p.2 - g 0 ^ p.1 * g 1 ^ p.2) /
                      ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) -
                      t * g 0 ^ (p.1 - 1) * g 1 ^ p.2 *
                        (((Real.sqrt (p.1 : ℝ) : ℝ) : ℂ) /
                          ((Real.sqrt (((p.1 - 1).factorial * p.2.factorial : ℕ) : ℝ) : ℝ) :
                            ℂ)) := by
                      ring
                _ = (((g 0 + t) ^ p.1 - g 0 ^ p.1 - (p.1 : ℂ) * g 0 ^ (p.1 - 1) * t) *
                      g 1 ^ p.2) /
                      ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
                      rw [hfac_eq]; ring
            rw [hnum, norm_div, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_div, norm_mul, norm_pow, norm_pow,
              Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            have hg1 : ‖g 1‖ ^ p.2 ≤ (‖g 1‖ + 1) ^ p.2 :=
              pow_le_pow_left₀ (norm_nonneg _) (by linarith) p.2
            calc ‖(g 0 + t) ^ p.1 - g 0 ^ p.1 - (p.1 : ℂ) * g 0 ^ (p.1 - 1) * t‖ *
                  ‖g 1‖ ^ p.2 / Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ)
                ≤ (‖t‖ ^ 2 * (‖g 0‖ + 1) ^ p.1) * (‖g 1‖ + 1) ^ p.2 /
                    Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) := by gcongr
              _ = ‖t‖ ^ 2 * ((‖g 0‖ + 1) ^ p.1 * (‖g 1‖ + 1) ^ p.2 /
                    Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ)) := by ring
        · rw [inner_twoModeKet_twoModeCreate_one, coe_expVecSchwartz, inner_twoModeKet_expVec]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, twoModeBasisVec_apply,
            ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero]
          dsimp [g']
          have hbin := complex_binomial_tail_bound (g 1) t ht1 p.2
          have hfac_pos : (0 : ℝ) < Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) :=
            Real.sqrt_pos.mpr (by positivity)
          cases hp2 : p.2 with
          | zero =>
            simp only [pow_zero, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul,
              mul_zero, sub_self, norm_zero]
            exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
          | succ k₂ =>
            rw [← hp2]
            have hnum : g 0 ^ p.1 * (g 1 + t) ^ p.2 /
                ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) -
                g 0 ^ p.1 * g 1 ^ p.2 /
                  ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) -
                t * (((Real.sqrt (p.2 : ℝ) : ℝ) : ℂ) * (g 0 ^ p.1 * g 1 ^ (p.2 - 1) /
                  ((Real.sqrt ((p.1.factorial * (p.2 - 1).factorial : ℕ) : ℝ) : ℝ) : ℂ))) =
                (g 0 ^ p.1 * ((g 1 + t) ^ p.2 - g 1 ^ p.2 - (p.2 : ℂ) * g 1 ^ (p.2 - 1) * t)) /
                  ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
              have hfac_eq : ((Real.sqrt (p.2 : ℝ) : ℝ) : ℂ) /
                  ((Real.sqrt ((p.1.factorial * (p.2 - 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) =
                  (p.2 : ℂ) /
                    ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
                rw [hp2]
                have hsq2 : Real.sqrt (k₂ + 1 : ℝ) /
                    Real.sqrt ((p.1.factorial * (k₂ + 1 - 1).factorial : ℕ) : ℝ) =
                    (k₂ + 1 : ℝ) /
                      Real.sqrt ((p.1.factorial * (k₂ + 1).factorial : ℕ) : ℝ) := by
                  have hk2 : (0 : ℝ) < k₂ + 1 := by positivity
                  have hmul_cast : ((p.1.factorial * (k₂ + 1).factorial : ℕ) : ℝ) =
                      ((k₂ + 1 : ℝ)) * ((p.1.factorial * k₂.factorial : ℕ) : ℝ) := by
                    rw [Nat.factorial_succ]; push_cast; ring
                  rw [Nat.add_sub_cancel, hmul_cast, Real.sqrt_mul hk2.le]
                  field_simp [Real.sqrt_pos.mpr hk2]
                  rw [Real.sq_sqrt hk2.le]
                exact_mod_cast hsq2
              calc g 0 ^ p.1 * (g 1 + t) ^ p.2 /
                    ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) -
                    g 0 ^ p.1 * g 1 ^ p.2 /
                      ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) -
                    t * (((Real.sqrt (p.2 : ℝ) : ℝ) : ℂ) * (g 0 ^ p.1 * g 1 ^ (p.2 - 1) /
                      ((Real.sqrt ((p.1.factorial * (p.2 - 1).factorial : ℕ) : ℝ) : ℝ) : ℂ)))
                  = (g 0 ^ p.1 * (g 1 + t) ^ p.2 - g 0 ^ p.1 * g 1 ^ p.2) /
                      ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) -
                      t * g 0 ^ p.1 * g 1 ^ (p.2 - 1) *
                        (((Real.sqrt (p.2 : ℝ) : ℝ) : ℂ) /
                          ((Real.sqrt ((p.1.factorial * (p.2 - 1).factorial : ℕ) : ℝ) : ℝ) :
                            ℂ)) := by
                      ring
                _ = (g 0 ^ p.1 * ((g 1 + t) ^ p.2 - g 1 ^ p.2 -
                      (p.2 : ℂ) * g 1 ^ (p.2 - 1) * t)) /
                      ((Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
                      rw [hfac_eq]; ring
            rw [hnum, norm_div, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_div, norm_mul, norm_pow, norm_pow,
              Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            have hg0 : ‖g 0‖ ^ p.1 ≤ (‖g 0‖ + 1) ^ p.1 :=
              pow_le_pow_left₀ (norm_nonneg _) (by linarith) p.1
            calc ‖g 0‖ ^ p.1 *
                  ‖(g 1 + t) ^ p.2 - g 1 ^ p.2 - (p.2 : ℂ) * g 1 ^ (p.2 - 1) * t‖ /
                  Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ)
                ≤ (‖g 0‖ + 1) ^ p.1 * (‖t‖ ^ 2 * (‖g 1‖ + 1) ^ p.2) /
                    Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ) := by gcongr
              _ = ‖t‖ ^ 2 * ((‖g 0‖ + 1) ^ p.1 * (‖g 1‖ + 1) ^ p.2 /
                    Real.sqrt ((p.1.factorial * p.2.factorial : ℕ) : ℝ)) := by ring
      have hsq_p := pow_le_pow_left₀ (norm_nonneg _) hcoord_le 2
      rwa [mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num] at hsq_p
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  calc ‖t‖⁻¹ * ‖u‖
      ≤ ‖t‖⁻¹ * (‖t‖ ^ 2 * ‖expVec g'‖) := by gcongr
    _ = ‖t‖ * ‖expVec g'‖ := by
        have htn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht0
        field_simp [htn]
    _ < ε := hteps

private theorem inner_twoModeCreate_eq_inner_twoModeAnnihil (j : Fin 2)
    (Ψ Φ : SchwartzFock TwoModeOneParticle) :
    ⟪(twoModeCreate j Ψ : SymFock TwoModeOneParticle), (Φ : SymFock TwoModeOneParticle)⟫_ℂ =
      ⟪(Ψ : SymFock TwoModeOneParticle), (twoModeAnnihil j Φ : SymFock TwoModeOneParticle)⟫_ℂ := by
  have h := (inner_twoModeAnnihil_eq_inner_twoModeCreate j Φ Ψ).symm
  rw [← inner_conj_symm (twoModeCreate j Ψ : SymFock TwoModeOneParticle),
    ← inner_conj_symm (Ψ : SymFock TwoModeOneParticle), h]

private theorem squeezeKernelSchwartz_ladder (r : ℝ) (z : Fin 2 → ℂ) :
    (Real.cosh r : ℂ) • twoModeAnnihil 0 (squeezeKernelSchwartz r z) +
        (Real.sinh r : ℂ) • twoModeCreate 1 (squeezeKernelSchwartz r z) =
      conj (z 0) • squeezeKernelSchwartz r z ∧
    (Real.cosh r : ℂ) • twoModeAnnihil 1 (squeezeKernelSchwartz r z) +
        (Real.sinh r : ℂ) • twoModeCreate 0 (squeezeKernelSchwartz r z) =
      conj (z 1) • squeezeKernelSchwartz r z := by
  have hinner : ∀ f : TwoModeOneParticle,
      ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec f⟫_ℂ =
        ((Real.cosh r : ℂ)⁻¹) * Complex.exp
          ((Real.cosh r : ℂ)⁻¹ * (z 0 * f 0 + z 1 * f 1) +
            (Real.tanh r : ℂ) * z 0 * z 1 - (Real.tanh r : ℂ) * f 0 * f 1) := by
    intro f
    rw [coe_squeezeKernelSchwartz, ← twoModeBargmannEquiv_symm_bargmannExpVec f,
      twoModeBargmannEquiv.symm.inner_map_map, inner_bargmannSqueezeKernel_bargmannExpVec,
      bargmannSqueezeVec_apply]
    congr 2; ring
  have hderiv : ∀ (g : TwoModeOneParticle) (j : Fin 2),
      ⟪(twoModeAnnihil j (squeezeKernelSchwartz r z) : SymFock TwoModeOneParticle), expVec g⟫_ℂ =
        (if j = 0 then (Real.cosh r : ℂ)⁻¹ * z 0 - (Real.tanh r : ℂ) * g 1
         else (Real.cosh r : ℂ)⁻¹ * z 1 - (Real.tanh r : ℂ) * g 0) *
          ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ := by
    intro g j
    have hd1 : HasDerivAt (fun t : ℂ ↦
        ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle),
          expVec (g + t • twoModeBasisVec j)⟫_ℂ)
        ⟪(twoModeAnnihil j (squeezeKernelSchwartz r z) : SymFock TwoModeOneParticle),
          expVec g⟫_ℂ 0 := by
      let L : SymFock TwoModeOneParticle →L[ℂ] ℂ :=
        innerSL ℂ (squeezeKernelSchwartz r z : SymFock TwoModeOneParticle)
      have hcomp := L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expVec g j)
      simpa only [L, innerSL_apply_apply, Function.comp_def, zero_smul, add_zero,
        ← coe_expVecSchwartz g, ← inner_twoModeAnnihil_eq_inner_twoModeCreate j] using hcomp
    have hfun : ∀ t : ℂ,
        ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle),
          expVec (g + t • twoModeBasisVec j)⟫_ℂ =
        ((Real.cosh r : ℂ)⁻¹) * Complex.exp
          ((Real.cosh r : ℂ)⁻¹ * (z 0 * (g + t • twoModeBasisVec j) 0 +
            z 1 * (g + t • twoModeBasisVec j) 1) +
            (Real.tanh r : ℂ) * z 0 * z 1 -
            (Real.tanh r : ℂ) * (g + t • twoModeBasisVec j) 0 *
              (g + t • twoModeBasisVec j) 1) := fun t ↦ hinner (g + t • twoModeBasisVec j)
    rcases fin2_cases j with rfl | rfl <;> dsimp only
    · have hexp_deriv : HasDerivAt (fun t : ℂ ↦
          ((Real.cosh r : ℂ)⁻¹) * Complex.exp
            ((Real.cosh r : ℂ)⁻¹ * (z 0 * (g 0 + t) + z 1 * g 1) +
              (Real.tanh r : ℂ) * z 0 * z 1 - (Real.tanh r : ℂ) * (g 0 + t) * g 1))
          (((Real.cosh r : ℂ)⁻¹ * z 0 - (Real.tanh r : ℂ) * g 1) *
            ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ) 0 := by
        have hlin : HasDerivAt (fun t : ℂ ↦
            (Real.cosh r : ℂ)⁻¹ * (z 0 * (g 0 + t) + z 1 * g 1) +
              (Real.tanh r : ℂ) * z 0 * z 1 - (Real.tanh r : ℂ) * (g 0 + t) * g 1)
            ((Real.cosh r : ℂ)⁻¹ * z 0 - (Real.tanh r : ℂ) * g 1) 0 := by
          have ha : HasDerivAt (fun t : ℂ ↦ g 0 + t) 1 0 :=
            (hasDerivAt_id (0 : ℂ)).const_add (g 0)
          have hb := ((ha.const_mul (z 0)).add_const (z 1 * g 1)).const_mul (Real.cosh r : ℂ)⁻¹
          have hc := (hb.add_const ((Real.tanh r : ℂ) * z 0 * z 1)).fun_sub
            ((ha.const_mul (Real.tanh r : ℂ)).mul_const (g 1))
          simpa only [mul_one, add_zero, sub_zero] using hc
        have hex := ((Complex.hasDerivAt_exp _).comp 0 hlin).const_mul (Real.cosh r : ℂ)⁻¹
        refine hex.congr_deriv ?_
        rw [hinner g]; ring_nf
      have hd1' : HasDerivAt (fun t : ℂ ↦
          ((Real.cosh r : ℂ)⁻¹) * Complex.exp
            ((Real.cosh r : ℂ)⁻¹ * (z 0 * (g 0 + t) + z 1 * g 1) +
              (Real.tanh r : ℂ) * z 0 * z 1 - (Real.tanh r : ℂ) * (g 0 + t) * g 1))
          ⟪(twoModeAnnihil 0 (squeezeKernelSchwartz r z) : SymFock TwoModeOneParticle),
            expVec g⟫_ℂ 0 := by
        refine hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [hfun t]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, twoModeBasisVec_apply,
          ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero]
      simpa only [↓reduceIte] using hd1'.unique hexp_deriv
    · have hexp_deriv : HasDerivAt (fun t : ℂ ↦
          ((Real.cosh r : ℂ)⁻¹) * Complex.exp
            ((Real.cosh r : ℂ)⁻¹ * (z 0 * g 0 + z 1 * (g 1 + t)) +
              (Real.tanh r : ℂ) * z 0 * z 1 - (Real.tanh r : ℂ) * g 0 * (g 1 + t)))
          (((Real.cosh r : ℂ)⁻¹ * z 1 - (Real.tanh r : ℂ) * g 0) *
            ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ) 0 := by
        have hlin : HasDerivAt (fun t : ℂ ↦
            (Real.cosh r : ℂ)⁻¹ * (z 0 * g 0 + z 1 * (g 1 + t)) +
              (Real.tanh r : ℂ) * z 0 * z 1 - (Real.tanh r : ℂ) * g 0 * (g 1 + t))
            ((Real.cosh r : ℂ)⁻¹ * z 1 - (Real.tanh r : ℂ) * g 0) 0 := by
          have ha : HasDerivAt (fun t : ℂ ↦ g 1 + t) 1 0 :=
            (hasDerivAt_id (0 : ℂ)).const_add (g 1)
          have hb := ((ha.const_mul (z 1)).const_add (z 0 * g 0)).const_mul (Real.cosh r : ℂ)⁻¹
          have hc := (hb.add_const ((Real.tanh r : ℂ) * z 0 * z 1)).fun_sub
            (ha.const_mul ((Real.tanh r : ℂ) * g 0))
          simpa only [mul_one, add_zero, sub_zero] using hc
        have hex := ((Complex.hasDerivAt_exp _).comp 0 hlin).const_mul (Real.cosh r : ℂ)⁻¹
        refine hex.congr_deriv ?_
        rw [hinner g]; ring_nf
      have hd1' : HasDerivAt (fun t : ℂ ↦
          ((Real.cosh r : ℂ)⁻¹) * Complex.exp
            ((Real.cosh r : ℂ)⁻¹ * (z 0 * g 0 + z 1 * (g 1 + t)) +
              (Real.tanh r : ℂ) * z 0 * z 1 - (Real.tanh r : ℂ) * g 0 * (g 1 + t)))
          ⟪(twoModeAnnihil 1 (squeezeKernelSchwartz r z) : SymFock TwoModeOneParticle),
            expVec g⟫_ℂ 0 := by
        refine hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [hfun t]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, twoModeBasisVec_apply,
          ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero]
      simpa only [Fin.reduceEq, ↓reduceIte] using hd1'.unique hexp_deriv
  have hc_pos : (Real.cosh r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos r).ne'
  have hsinh : (Real.cosh r : ℂ) * (Real.tanh r : ℂ) = (Real.sinh r : ℂ) := by
    exact_mod_cast (by rw [Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (Real.cosh_pos r).ne'] :
      Real.cosh r * Real.tanh r = Real.sinh r)
  have hcreate_expVec : ∀ (j : Fin 2) (g : TwoModeOneParticle),
      ⟪(twoModeCreate j (squeezeKernelSchwartz r z) : SymFock TwoModeOneParticle), expVec g⟫_ℂ =
        g j * ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ :=
    fun j g ↦ by
      rw [← coe_expVecSchwartz g, inner_twoModeCreate_eq_inner_twoModeAnnihil j,
        coe_twoModeAnnihil_expVecSchwartz, inner_smul_right, coe_expVecSchwartz]
  constructor
  · apply Subtype.ext; refine eq_of_forall_inner_expVec_right fun g ↦ ?_
    change ⟪(Real.cosh r : ℂ) • (twoModeAnnihil 0 (squeezeKernelSchwartz r z) :
        SymFock TwoModeOneParticle) +
        (Real.sinh r : ℂ) • (twoModeCreate 1 (squeezeKernelSchwartz r z) :
        SymFock TwoModeOneParticle), expVec g⟫_ℂ =
      ⟪conj (z 0) • (squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_conj, hderiv g 0, hcreate_expVec 1 g]
    simp only [↓reduceIte]
    calc (Real.cosh r : ℂ) * (((Real.cosh r : ℂ)⁻¹ * z 0 - (Real.tanh r : ℂ) * g 1) *
          ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ) +
        (Real.sinh r : ℂ) * (g 1 *
          ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ)
        = (z 0 - ((Real.cosh r : ℂ) * (Real.tanh r : ℂ) - (Real.sinh r : ℂ)) * g 1) *
            ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ := by
          field_simp [hc_pos]; ring
      _ = z 0 * ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ := by
          rw [hsinh, sub_self, zero_mul, sub_zero]
  · apply Subtype.ext; refine eq_of_forall_inner_expVec_right fun g ↦ ?_
    change ⟪(Real.cosh r : ℂ) • (twoModeAnnihil 1 (squeezeKernelSchwartz r z) :
        SymFock TwoModeOneParticle) +
        (Real.sinh r : ℂ) • (twoModeCreate 0 (squeezeKernelSchwartz r z) :
        SymFock TwoModeOneParticle), expVec g⟫_ℂ =
      ⟪conj (z 1) • (squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_conj, hderiv g 1, hcreate_expVec 0 g]
    simp only [Fin.reduceEq, ↓reduceIte]
    calc (Real.cosh r : ℂ) * (((Real.cosh r : ℂ)⁻¹ * z 1 - (Real.tanh r : ℂ) * g 0) *
          ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ) +
        (Real.sinh r : ℂ) * (g 0 *
          ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ)
        = (z 1 - ((Real.cosh r : ℂ) * (Real.tanh r : ℂ) - (Real.sinh r : ℂ)) * g 0) *
            ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ := by
          field_simp [hc_pos]; ring
      _ = z 1 * ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle), expVec g⟫_ℂ := by
          rw [hsinh, sub_self, zero_mul, sub_zero]

private theorem mul_coord_bargmannSqueeze_aux (r : ℝ) (Ψ : SchwartzFock TwoModeOneParticle)
    (i j : Fin 2) (z : Fin 2 → ℂ)
    (hlad : (Real.cosh r : ℂ) • twoModeAnnihil i (squeezeKernelSchwartz r z) +
        (Real.sinh r : ℂ) • twoModeCreate j (squeezeKernelSchwartz r z) =
      conj (z i) • squeezeKernelSchwartz r z) :
    z i * bargmannSqueeze r (twoModeBargmannEquiv (Ψ : SymFock TwoModeOneParticle)) z =
      bargmannSqueeze r (twoModeBargmannEquiv
        (((Real.cosh r : ℂ) • twoModeCreate i Ψ + (Real.sinh r : ℂ) • twoModeAnnihil j Ψ :
          SchwartzFock TwoModeOneParticle) : SymFock TwoModeOneParticle)) z := by
  have h1 : z i * bargmannSqueeze r (twoModeBargmannEquiv (Ψ : SymFock TwoModeOneParticle)) z =
      ⟪((conj (z i) • squeezeKernelSchwartz r z : SchwartzFock TwoModeOneParticle) :
        SymFock TwoModeOneParticle), (Ψ : SymFock TwoModeOneParticle)⟫_ℂ := by
    rw [bargmannSqueeze_apply, ← twoModeBargmannEquiv.symm.inner_map_map,
      twoModeBargmannEquiv.symm_apply_apply, ← coe_squeezeKernelSchwartz]
    calc z i * ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle),
          (Ψ : SymFock TwoModeOneParticle)⟫_ℂ
        = ⟪conj (z i) • (squeezeKernelSchwartz r z : SymFock TwoModeOneParticle),
            (Ψ : SymFock TwoModeOneParticle)⟫_ℂ := by
          rw [inner_smul_left, Complex.conj_conj]
      _ = ⟪((conj (z i) • squeezeKernelSchwartz r z : SchwartzFock TwoModeOneParticle) :
            SymFock TwoModeOneParticle), (Ψ : SymFock TwoModeOneParticle)⟫_ℂ := rfl
  have hL : ⟪((conj (z i) • squeezeKernelSchwartz r z : SchwartzFock TwoModeOneParticle) :
        SymFock TwoModeOneParticle), (Ψ : SymFock TwoModeOneParticle)⟫_ℂ =
      (Real.cosh r : ℂ) * ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle),
        (twoModeCreate i Ψ : SymFock TwoModeOneParticle)⟫_ℂ +
      (Real.sinh r : ℂ) * ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle),
        (twoModeAnnihil j Ψ : SymFock TwoModeOneParticle)⟫_ℂ := by
    rw [← hlad, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
      inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
    exact congrArg₂ (· + ·)
      (congrArg _ (inner_twoModeAnnihil_eq_inner_twoModeCreate i _ _))
      (congrArg _ (inner_twoModeCreate_eq_inner_twoModeAnnihil j _ _))
  have hR : bargmannSqueeze r (twoModeBargmannEquiv
        (((Real.cosh r : ℂ) • twoModeCreate i Ψ + (Real.sinh r : ℂ) • twoModeAnnihil j Ψ :
          SchwartzFock TwoModeOneParticle) : SymFock TwoModeOneParticle)) z =
      (Real.cosh r : ℂ) * ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle),
        (twoModeCreate i Ψ : SymFock TwoModeOneParticle)⟫_ℂ +
      (Real.sinh r : ℂ) * ⟪(squeezeKernelSchwartz r z : SymFock TwoModeOneParticle),
        (twoModeAnnihil j Ψ : SymFock TwoModeOneParticle)⟫_ℂ := by
    rw [bargmannSqueeze_apply, ← twoModeBargmannEquiv.symm.inner_map_map,
      twoModeBargmannEquiv.symm_apply_apply, ← coe_squeezeKernelSchwartz]
    exact (inner_add_right (squeezeKernelSchwartz r z : SymFock TwoModeOneParticle)
      ((Real.cosh r : ℂ) • (twoModeCreate i Ψ : SymFock TwoModeOneParticle))
      ((Real.sinh r : ℂ) • (twoModeAnnihil j Ψ : SymFock TwoModeOneParticle))).trans
      (congrArg₂ (· + ·) (inner_smul_right _ _ _) (inner_smul_right _ _ _))
  exact h1.trans (hL.trans hR.symm)

private theorem mul_coord_bargmannSqueeze (r : ℝ) (Ψ : SchwartzFock TwoModeOneParticle) :
    (∀ z : Fin 2 → ℂ,
      z 0 * bargmannSqueeze r (twoModeBargmannEquiv (Ψ : SymFock TwoModeOneParticle)) z =
      bargmannSqueeze r (twoModeBargmannEquiv
        (((Real.cosh r : ℂ) • twoModeCreate 0 Ψ + (Real.sinh r : ℂ) • twoModeAnnihil 1 Ψ :
          SchwartzFock TwoModeOneParticle) : SymFock TwoModeOneParticle)) z) ∧
    (∀ z : Fin 2 → ℂ,
      z 1 * bargmannSqueeze r (twoModeBargmannEquiv (Ψ : SymFock TwoModeOneParticle)) z =
      bargmannSqueeze r (twoModeBargmannEquiv
        (((Real.cosh r : ℂ) • twoModeCreate 1 Ψ + (Real.sinh r : ℂ) • twoModeAnnihil 0 Ψ :
          SchwartzFock TwoModeOneParticle) : SymFock TwoModeOneParticle)) z) :=
  let hlad := squeezeKernelSchwartz_ladder r
  ⟨fun z ↦ mul_coord_bargmannSqueeze_aux r Ψ 0 1 z (hlad z).1,
   fun z ↦ mul_coord_bargmannSqueeze_aux r Ψ 1 0 z (hlad z).2⟩

/-- Invariance of `SchwartzFock TwoModeOneParticle` under `twoModeSqueezeOp r`. -/
theorem twoModeSqueezeOp_mem_schwartzFock (r : ℝ) {Ψ : SymFock TwoModeOneParticle}
    (hΨ : Ψ ∈ SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeOp r Ψ ∈ SchwartzFock TwoModeOneParticle := by
  let Ψs : SchwartzFock TwoModeOneParticle := ⟨Ψ, hΨ⟩
  rw [twoModeSqueezeOp_apply]
  refine schwartzFock_of_mul_monomial_memLp
    (bargmannSqueeze r (twoModeBargmannEquiv Ψ)) fun m₁ m₂ ↦ ?_
  have hex : ∀ k₁ k₂ : ℕ, ∃ Φ : SchwartzFock TwoModeOneParticle,
      ∀ w : Fin 2 → ℂ, w 0 ^ k₁ * w 1 ^ k₂ * bargmannSqueeze r (twoModeBargmannEquiv Ψ) w =
        bargmannSqueeze r (twoModeBargmannEquiv (Φ : SymFock TwoModeOneParticle)) w := by
    intro k₁ k₂
    induction k₁ generalizing k₂ with
    | zero =>
      induction k₂ with
      | zero => exact ⟨Ψs, fun w ↦ by dsimp [Ψs]; simp⟩
      | succ k₂ ih₂ =>
        obtain ⟨Φ, hΦ⟩ := ih₂
        refine ⟨(Real.cosh r : ℂ) • twoModeCreate 1 Φ + (Real.sinh r : ℂ) • twoModeAnnihil 0 Φ,
          fun w ↦ ?_⟩
        rw [← (mul_coord_bargmannSqueeze r Φ).2 w, ← hΦ w]
        ring
    | succ k₁ ih₁ =>
      obtain ⟨Φ, hΦ⟩ := ih₁ k₂
      refine ⟨(Real.cosh r : ℂ) • twoModeCreate 0 Φ + (Real.sinh r : ℂ) • twoModeAnnihil 1 Φ,
        fun w ↦ ?_⟩
      rw [← (mul_coord_bargmannSqueeze r Φ).1 w, ← hΦ w]
      ring
  obtain ⟨Φ, hΦ⟩ := hex m₁ m₂
  refine MemLp.ae_eq (ae_of_all _ fun w ↦ (hΦ w).symm)
    (bargmannSqueeze r (twoModeBargmannEquiv (Φ : SymFock TwoModeOneParticle))).memLp

/-- Restriction of `twoModeSqueezeOp r` to a linear equivalence on
`SchwartzFock TwoModeOneParticle`. -/
def twoModeSqueezeSchwartz (r : ℝ) :
    SchwartzFock TwoModeOneParticle ≃ₗ[ℂ] SchwartzFock TwoModeOneParticle where
  toFun Ψ := ⟨twoModeSqueezeOp r Ψ.1, twoModeSqueezeOp_mem_schwartzFock r Ψ.2⟩
  invFun Ψ := ⟨twoModeSqueezeOp (-r) Ψ.1, twoModeSqueezeOp_mem_schwartzFock (-r) Ψ.2⟩
  left_inv Ψ := Subtype.ext (by
    change twoModeSqueezeOp (-r) (twoModeSqueezeOp r Ψ.1) = Ψ.1
    rw [twoModeSqueezeOp_comp, neg_add_cancel, twoModeSqueezeOp_zero])
  right_inv Ψ := Subtype.ext (by
    change twoModeSqueezeOp r (twoModeSqueezeOp (-r) Ψ.1) = Ψ.1
    rw [twoModeSqueezeOp_comp, add_neg_cancel, twoModeSqueezeOp_zero])
  map_add' Ψ Φ := Subtype.ext ((twoModeSqueezeOp r).map_add Ψ.1 Φ.1)
  map_smul' c Ψ := Subtype.ext ((twoModeSqueezeOp r).map_smul c Ψ.1)

@[simp] theorem coe_twoModeSqueezeSchwartz (r : ℝ) (Ψ : SchwartzFock TwoModeOneParticle) :
    (twoModeSqueezeSchwartz r Ψ : SymFock TwoModeOneParticle) = twoModeSqueezeOp r Ψ.1 := by rfl

@[simp] theorem twoModeSqueezeSchwartz_symm (r : ℝ) :
    (twoModeSqueezeSchwartz r).symm = twoModeSqueezeSchwartz (-r) := by
  ext Ψ : 1
  rfl

theorem twoModeSqueezeSchwartz_comp (r s : ℝ) (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz r (twoModeSqueezeSchwartz s Ψ) = twoModeSqueezeSchwartz (r + s) Ψ :=
  Subtype.ext (twoModeSqueezeOp_comp r s Ψ.1)

@[simp] theorem twoModeSqueezeSchwartz_zero (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz 0 Ψ = Ψ :=
  Subtype.ext (twoModeSqueezeOp_zero Ψ.1)

theorem inner_twoModeSqueezeSchwartz_left (r : ℝ) (Ψ Φ : SchwartzFock TwoModeOneParticle) :
    ⟪(twoModeSqueezeSchwartz r Ψ : SymFock TwoModeOneParticle),
      (Φ : SymFock TwoModeOneParticle)⟫_ℂ =
      ⟪(Ψ : SymFock TwoModeOneParticle),
        (twoModeSqueezeSchwartz (-r) Φ : SymFock TwoModeOneParticle)⟫_ℂ := by
  rw [coe_twoModeSqueezeSchwartz, coe_twoModeSqueezeSchwartz, ← twoModeSqueezeOp_symm r]
  exact LinearIsometryEquiv.inner_map_eq_flip (twoModeSqueezeOp r) Ψ.1 Φ.1

private theorem inner_twoModeSqueezeSchwartz_right (r : ℝ) (Ψ Φ : SchwartzFock TwoModeOneParticle) :
    ⟪(Ψ : SymFock TwoModeOneParticle),
      (twoModeSqueezeSchwartz r Φ : SymFock TwoModeOneParticle)⟫_ℂ =
      ⟪(twoModeSqueezeSchwartz (-r) Ψ : SymFock TwoModeOneParticle),
        (Φ : SymFock TwoModeOneParticle)⟫_ℂ := by
  have h := inner_twoModeSqueezeSchwartz_left (-r) Ψ Φ
  simpa only [neg_neg] using h.symm

/-- Bogoliubov conjugation law for mode-$0$ creation on `SchwartzFock TwoModeOneParticle`:
$$\hat U(r)\,\hat a_0^\dagger\,\hat U(r)^{-1}
  = \cosh r\,\hat a_0^\dagger - \sinh r\,\hat a_1.$$ -/
theorem twoModeSqueezeSchwartz_conj_create_zero (r : ℝ) (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz r (twoModeCreate 0 (twoModeSqueezeSchwartz (-r) Ψ)) =
      (Real.cosh r : ℂ) • twoModeCreate 0 Ψ - (Real.sinh r : ℂ) • twoModeAnnihil 1 Ψ := by
  suffices h : twoModeCreate 0 (twoModeSqueezeSchwartz (-r) Ψ) =
      twoModeSqueezeSchwartz (-r)
        ((Real.cosh r : ℂ) • twoModeCreate 0 Ψ - (Real.sinh r : ℂ) • twoModeAnnihil 1 Ψ) by
    rw [h, twoModeSqueezeSchwartz_comp, add_neg_cancel, twoModeSqueezeSchwartz_zero]
  apply Subtype.ext
  refine twoModeBargmannEquiv.injective ?_
  ext z
  have hL : twoModeBargmannEquiv
      (twoModeCreate 0 (twoModeSqueezeSchwartz (-r) Ψ) : SymFock TwoModeOneParticle) z =
      z 0 * bargmannSqueeze (-r) (twoModeBargmannEquiv (Ψ : SymFock TwoModeOneParticle)) z := by
    rw [twoModeCreate_bargmann 0 (twoModeSqueezeSchwartz (-r) Ψ) z,
      coe_twoModeSqueezeSchwartz, twoModeSqueezeOp_apply, twoModeBargmannEquiv.apply_symm_apply]
  have hR1 := (mul_coord_bargmannSqueeze (-r) Ψ).1 z
  have hR2 : twoModeBargmannEquiv (twoModeSqueezeSchwartz (-r)
      ((Real.cosh r : ℂ) • twoModeCreate 0 Ψ - (Real.sinh r : ℂ) • twoModeAnnihil 1 Ψ) :
      SymFock TwoModeOneParticle) z =
      bargmannSqueeze (-r) (twoModeBargmannEquiv
        (((Real.cosh (-r) : ℂ) • twoModeCreate 0 Ψ +
          (Real.sinh (-r) : ℂ) • twoModeAnnihil 1 Ψ :
          SchwartzFock TwoModeOneParticle) : SymFock TwoModeOneParticle)) z := by
    rw [coe_twoModeSqueezeSchwartz, twoModeSqueezeOp_apply, twoModeBargmannEquiv.apply_symm_apply]
    simp only [Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]
  exact hL.trans (hR1.trans hR2.symm)

/-- Bogoliubov conjugation law for mode-$1$ creation on `SchwartzFock TwoModeOneParticle`:
$$\hat U(r)\,\hat a_1^\dagger\,\hat U(r)^{-1}
  = \cosh r\,\hat a_1^\dagger - \sinh r\,\hat a_0.$$ -/
theorem twoModeSqueezeSchwartz_conj_create_one (r : ℝ) (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz r (twoModeCreate 1 (twoModeSqueezeSchwartz (-r) Ψ)) =
      (Real.cosh r : ℂ) • twoModeCreate 1 Ψ - (Real.sinh r : ℂ) • twoModeAnnihil 0 Ψ := by
  suffices h : twoModeCreate 1 (twoModeSqueezeSchwartz (-r) Ψ) =
      twoModeSqueezeSchwartz (-r)
        ((Real.cosh r : ℂ) • twoModeCreate 1 Ψ - (Real.sinh r : ℂ) • twoModeAnnihil 0 Ψ) by
    rw [h, twoModeSqueezeSchwartz_comp, add_neg_cancel, twoModeSqueezeSchwartz_zero]
  apply Subtype.ext
  refine twoModeBargmannEquiv.injective ?_
  ext z
  have hL : twoModeBargmannEquiv
      (twoModeCreate 1 (twoModeSqueezeSchwartz (-r) Ψ) : SymFock TwoModeOneParticle) z =
      z 1 * bargmannSqueeze (-r) (twoModeBargmannEquiv (Ψ : SymFock TwoModeOneParticle)) z := by
    rw [twoModeCreate_bargmann 1 (twoModeSqueezeSchwartz (-r) Ψ) z,
      coe_twoModeSqueezeSchwartz, twoModeSqueezeOp_apply, twoModeBargmannEquiv.apply_symm_apply]
  have hR1 := (mul_coord_bargmannSqueeze (-r) Ψ).2 z
  have hR2 : twoModeBargmannEquiv (twoModeSqueezeSchwartz (-r)
      ((Real.cosh r : ℂ) • twoModeCreate 1 Ψ - (Real.sinh r : ℂ) • twoModeAnnihil 0 Ψ) :
      SymFock TwoModeOneParticle) z =
      bargmannSqueeze (-r) (twoModeBargmannEquiv
        (((Real.cosh (-r) : ℂ) • twoModeCreate 1 Ψ +
          (Real.sinh (-r) : ℂ) • twoModeAnnihil 0 Ψ :
          SchwartzFock TwoModeOneParticle) : SymFock TwoModeOneParticle)) z := by
    rw [coe_twoModeSqueezeSchwartz, twoModeSqueezeOp_apply, twoModeBargmannEquiv.apply_symm_apply]
    simp only [Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]
  exact hL.trans (hR1.trans hR2.symm)

/-- Bogoliubov conjugation law for mode-$0$ annihilation on `SchwartzFock TwoModeOneParticle`:
$$\hat U(r)\,\hat a_0\,\hat U(r)^{-1}
  = \cosh r\,\hat a_0 - \sinh r\,\hat a_1^\dagger.$$ -/
theorem twoModeSqueezeSchwartz_conj_annihil_zero (r : ℝ) (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz r (twoModeAnnihil 0 (twoModeSqueezeSchwartz (-r) Ψ)) =
      (Real.cosh r : ℂ) • twoModeAnnihil 0 Ψ - (Real.sinh r : ℂ) • twoModeCreate 1 Ψ := by
  apply Subtype.ext; refine eq_of_forall_inner_expVec_right fun g ↦ ?_
  rw [← coe_expVecSchwartz g, inner_twoModeSqueezeSchwartz_left r,
    inner_twoModeAnnihil_eq_inner_twoModeCreate 0, inner_twoModeSqueezeSchwartz_left (-r),
    neg_neg, twoModeSqueezeSchwartz_conj_create_zero]
  simp only [Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right,
    ← inner_twoModeAnnihil_eq_inner_twoModeCreate 0,
    ← inner_twoModeCreate_eq_inner_twoModeAnnihil 1, inner_sub_left, inner_smul_left,
    Complex.conj_ofReal]

/-- Bogoliubov conjugation law for mode-$1$ annihilation on `SchwartzFock TwoModeOneParticle`:
$$\hat U(r)\,\hat a_1\,\hat U(r)^{-1}
  = \cosh r\,\hat a_1 - \sinh r\,\hat a_0^\dagger.$$ -/
theorem twoModeSqueezeSchwartz_conj_annihil_one (r : ℝ) (Ψ : SchwartzFock TwoModeOneParticle) :
    twoModeSqueezeSchwartz r (twoModeAnnihil 1 (twoModeSqueezeSchwartz (-r) Ψ)) =
      (Real.cosh r : ℂ) • twoModeAnnihil 1 Ψ - (Real.sinh r : ℂ) • twoModeCreate 0 Ψ := by
  apply Subtype.ext; refine eq_of_forall_inner_expVec_right fun g ↦ ?_
  rw [← coe_expVecSchwartz g, inner_twoModeSqueezeSchwartz_left r,
    inner_twoModeAnnihil_eq_inner_twoModeCreate 1, inner_twoModeSqueezeSchwartz_left (-r),
    neg_neg, twoModeSqueezeSchwartz_conj_create_one]
  simp only [Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right,
    ← inner_twoModeAnnihil_eq_inner_twoModeCreate 1,
    ← inner_twoModeCreate_eq_inner_twoModeAnnihil 0, inner_sub_left, inner_smul_left,
    Complex.conj_ofReal]

end TwoModeSqueezing

end SymmetricFock

end
