/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.BoundedVariation.TotalVariation

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Nonlocal Perimeter Functionals: Kernels, Stability, Contraction, and Radial Symmetry

Foundational definitions and analytic estimates for nonlocal perimeter approximations
`MeasureTheory.kernelInteraction` and `MeasureTheory.nonlocalPerimeter` associated with a rescaled
kernel $G_\varepsilon(x) = \varepsilon^{-d} G(x / \varepsilon)$ on a finite-dimensional real inner
product space $E$ equipped with an additive Haar measure $\mu$ under standard Lean axioms.

## Main declarations

* `MeasureTheory.nonlocalKernel`: rescaled kernel
  $G_\varepsilon(x) = \varepsilon^{-d} G(\varepsilon^{-1} x)$ (guarded to $0$ for
  $\varepsilon \le 0$).
* `MeasureTheory.kernelInteraction`: nonlocal interaction functional
  $P_{G_\varepsilon,\Omega}(u) = \frac{1}{2} \int_\Omega \int_\Omega G_\varepsilon(x - y)
  |u(x) - u(y)| \, d\mu(y)\,d\mu(x)$.
* `MeasureTheory.nonlocalPerimeter`: scaled nonlocal perimeter functional
  $\varepsilon^{-1} P_{G_\varepsilon,\Omega}(u)$ (guarded to $0$ for $\varepsilon \le 0$).
* `MeasureTheory.IsRadialKernel`, `MeasureTheory.nonlocalDirectionalIntegral`,
  `MeasureTheory.nonlocalConstant`: radial symmetry predicate, directional first-moment integral
  $K_G(e_0) = \int_E G(z) |\langle z, e_0\rangle| \, d\mu(z)$, and normalizing constant
  $C_G = 2 / K_G(e_0)$.
* `MeasureTheory.nonlocalDirectionalIntegral_eq_of_unit`,
  `MeasureTheory.nonlocalDirectionalIntegral_pos`: Householder reflection invariance over unit
  vectors and strict positivity for nontrivial nonnegative integrable kernels.
* `MeasureTheory.abs_kernelInteraction_sub_le`: $L^1(\Omega)$-stability of `kernelInteraction`.
* `MeasureTheory.nonlocalPerimeter_eq_integral_shift`: change-of-variables shift representation.
* `ContDiffBump.nonlocalPerimeter_normed_convolution_le`: mollifier contraction on interior sets.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TauCeti TopologicalSpace
open scoped Convolution ENNReal NNReal RealInnerProductSpace Topology

section Definitions

variable {E : Type*} [NormedAddCommGroup E]

/-- Radial symmetry predicate: $G(x) = G(y)$ whenever $\|x\| = \|y\|$. -/
@[expose]
def IsRadialKernel (G : E → ℝ) : Prop :=
  ∀ x y : E, ‖x‖ = ‖y‖ → G x = G y

/-- Definitional unfolding of `MeasureTheory.IsRadialKernel`. -/
@[simp, grind =]
theorem isRadialKernel_iff {G : E → ℝ} :
    IsRadialKernel G ↔ ∀ x y : E, ‖x‖ = ‖y‖ → G x = G y := Iff.rfl

/-- Definitional unfolding alias for `MeasureTheory.IsRadialKernel`. -/
theorem isRadialKernel_def {G : E → ℝ} :
    IsRadialKernel G ↔ ∀ x y : E, ‖x‖ = ‖y‖ → G x = G y := Iff.rfl

/-- A radial kernel is even: $G(-x) = G(x)$. -/
theorem IsRadialKernel.neg {G : E → ℝ} (hG : IsRadialKernel G) (x : E) :
    G (-x) = G x :=
  hG (-x) x (norm_neg x)

variable [NormedSpace ℝ E]

/-- Rescaled nonlocal interaction kernel
$G_\varepsilon(x) = \varepsilon^{-d} G(\varepsilon^{-1} x)$ for $\varepsilon > 0$ (where
$d = \mathrm{finrank}_\mathbb{R} E$), and $0$ for $\varepsilon \le 0$. -/
@[expose]
def nonlocalKernel (G : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  if 0 < ε then (ε ^ Module.finrank ℝ E)⁻¹ * G (ε⁻¹ • x) else 0

/-- Definitional unfolding of `MeasureTheory.nonlocalKernel`. -/
theorem nonlocalKernel_def (G : E → ℝ) (ε : ℝ) (x : E) :
    nonlocalKernel G ε x = if 0 < ε then (ε ^ Module.finrank ℝ E)⁻¹ * G (ε⁻¹ • x) else 0 := rfl

/-- Evaluation of `MeasureTheory.nonlocalKernel` for $\varepsilon > 0$. -/
@[simp, grind =]
theorem nonlocalKernel_pos {G : E → ℝ} {ε : ℝ} (hε : 0 < ε) (x : E) :
    nonlocalKernel G ε x = (ε ^ Module.finrank ℝ E)⁻¹ * G (ε⁻¹ • x) :=
  ite_eq_left_iff.mpr fun h ↦ (h hε).elim

/-- Evaluation of `MeasureTheory.nonlocalKernel` for $\varepsilon \le 0$. -/
@[simp]
theorem nonlocalKernel_of_nonpos {G : E → ℝ} {ε : ℝ} (hε : ε ≤ 0) (x : E) :
    nonlocalKernel G ε x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hε h).elim

/-- Nonnegativity of `MeasureTheory.nonlocalKernel` for a nonnegative kernel $G$. -/
theorem nonlocalKernel_nonneg {G : E → ℝ} (hG : ∀ x, 0 ≤ G x) (ε : ℝ) (x : E) :
    0 ≤ nonlocalKernel G ε x := by
  rw [nonlocalKernel_def]
  split_ifs with hε
  · exact mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le _)) (hG _)
  · exact le_rfl

/-- Symmetry of `MeasureTheory.nonlocalKernel` for an even kernel $G$. -/
theorem nonlocalKernel_neg {G : E → ℝ} (hG : ∀ x, G (-x) = G x) (ε : ℝ) (x : E) :
    nonlocalKernel G ε (-x) = nonlocalKernel G ε x := by
  rw [nonlocalKernel_def, nonlocalKernel_def]
  split_ifs
  · rw [smul_neg, hG]
  · rfl

/-- Nonlocal kernel interaction functional
$P_{G_\varepsilon,\Omega}(u) = \frac{1}{2}\int_\Omega\int_\Omega G_\varepsilon(x - y)|u(x) - u(y)|
\,d\mu(y)\,d\mu(x)$. -/
@[expose]
def kernelInteraction [MeasurableSpace E] (μ : Measure E) (G : E → ℝ) (ε : ℝ)
    (Ω : Set E) (u : E → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, ∫ y in Ω, nonlocalKernel G ε (x - y) * |u x - u y| ∂μ ∂μ

/-- Definitional unfolding of `MeasureTheory.kernelInteraction`. -/
theorem kernelInteraction_def [MeasurableSpace E] (μ : Measure E) (G : E → ℝ) (ε : ℝ)
    (Ω : Set E) (u : E → ℝ) :
    kernelInteraction μ G ε Ω u =
      (1 / 2 : ℝ) * ∫ x in Ω, ∫ y in Ω, nonlocalKernel G ε (x - y) * |u x - u y| ∂μ ∂μ := rfl

/-- Nonnegativity of `MeasureTheory.kernelInteraction` for a nonnegative kernel $G$. -/
theorem kernelInteraction_nonneg [MeasurableSpace E] {μ : Measure E} {G : E → ℝ}
    (hG : ∀ x, 0 ≤ G x) (ε : ℝ) (Ω : Set E) (u : E → ℝ) :
    0 ≤ kernelInteraction μ G ε Ω u := by
  rw [kernelInteraction_def]
  refine mul_nonneg (by norm_num) ?_
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (nonlocalKernel_nonneg hG ε _) (abs_nonneg _)

/-- Scaled nonlocal perimeter functional $\varepsilon^{-1} P_{G_\varepsilon,\Omega}(u)$ for
$\varepsilon > 0$ (and $0$ for $\varepsilon \le 0$). -/
@[expose]
def nonlocalPerimeter [MeasurableSpace E] (μ : Measure E) (G : E → ℝ) (ε : ℝ)
    (Ω : Set E) (u : E → ℝ) : ℝ :=
  if 0 < ε then ε⁻¹ * kernelInteraction μ G ε Ω u else 0

/-- Definitional unfolding of `MeasureTheory.nonlocalPerimeter`. -/
theorem nonlocalPerimeter_def [MeasurableSpace E] (μ : Measure E) (G : E → ℝ) (ε : ℝ)
    (Ω : Set E) (u : E → ℝ) :
    nonlocalPerimeter μ G ε Ω u =
      if 0 < ε then ε⁻¹ * kernelInteraction μ G ε Ω u else 0 := rfl

/-- Evaluation of `MeasureTheory.nonlocalPerimeter` for $\varepsilon > 0$. -/
@[simp, grind =]
theorem nonlocalPerimeter_pos [MeasurableSpace E] (μ : Measure E) (G : E → ℝ) {ε : ℝ}
    (hε : 0 < ε) (Ω : Set E) (u : E → ℝ) :
    nonlocalPerimeter μ G ε Ω u = ε⁻¹ * kernelInteraction μ G ε Ω u :=
  ite_eq_left_iff.mpr fun h ↦ (h hε).elim

/-- Evaluation of `MeasureTheory.nonlocalPerimeter` for $\varepsilon \le 0$. -/
@[simp]
theorem nonlocalPerimeter_of_nonpos [MeasurableSpace E] (μ : Measure E) (G : E → ℝ) {ε : ℝ}
    (hε : ε ≤ 0) (Ω : Set E) (u : E → ℝ) :
    nonlocalPerimeter μ G ε Ω u = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hε h).elim

/-- Nonnegativity of `MeasureTheory.nonlocalPerimeter` for a nonnegative kernel $G$. -/
theorem nonlocalPerimeter_nonneg [MeasurableSpace E] {μ : Measure E} {G : E → ℝ}
    (hG : ∀ x, 0 ≤ G x) (ε : ℝ) (Ω : Set E) (u : E → ℝ) :
    0 ≤ nonlocalPerimeter μ G ε Ω u := by
  rw [nonlocalPerimeter_def]
  split_ifs with hε
  · exact mul_nonneg (inv_nonneg.2 hε.le) (kernelInteraction_nonneg hG ε Ω u)
  · exact le_rfl

end Definitions

section DirectionalConstant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional first-moment integral
$K_G(e_0) = \int_E G(z) |\langle z, e_0 \rangle| \, d\mu(z)$. -/
@[expose]
def nonlocalDirectionalIntegral [MeasurableSpace E] (μ : Measure E) (G : E → ℝ) (e₀ : E) : ℝ :=
  ∫ z, G z * |⟪z, e₀⟫| ∂μ

/-- Definitional unfolding of `MeasureTheory.nonlocalDirectionalIntegral`. -/
theorem nonlocalDirectionalIntegral_def [MeasurableSpace E] (μ : Measure E) (G : E → ℝ) (e₀ : E) :
    nonlocalDirectionalIntegral μ G e₀ = ∫ z, G z * |⟪z, e₀⟫| ∂μ := rfl

/-- Normalizing constant $C_G = 2 / K_G(e_0)$ for nonlocal perimeter convergence. -/
@[expose]
def nonlocalConstant [MeasurableSpace E] (μ : Measure E) (G : E → ℝ) (e₀ : E) : ℝ :=
  2 / nonlocalDirectionalIntegral μ G e₀

/-- Definitional unfolding of `MeasureTheory.nonlocalConstant`. -/
theorem nonlocalConstant_def [MeasurableSpace E] (μ : Measure E) (G : E → ℝ) (e₀ : E) :
    nonlocalConstant μ G e₀ = 2 / nonlocalDirectionalIntegral μ G e₀ := rfl

/-- Householder reflection sending unit vector `e₀` to unit vector `e₁`. -/
private def unitReflection (e₀ e₁ : E) (hne : e₀ ≠ e₁) : E ≃ₗᵢ[ℝ] E :=
  let w : E := ‖e₀ - e₁‖⁻¹ • (e₀ - e₁)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))]
  have hw_sq : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
  have hidem (x : E) :
      (x - (2 * ⟪x, w⟫) • w) - (2 * ⟪x - (2 * ⟪x, w⟫) • w, w⟫) • w = x := by
    rw [inner_sub_left, real_inner_smul_left, hw_sq, mul_one]
    rw [show 2 * (⟪x, w⟫ - 2 * ⟪x, w⟫) = -(2 * ⟪x, w⟫) by ring, neg_smul, sub_neg_eq_add,
      sub_add_cancel]
  { toFun := fun x ↦ x - (2 * ⟪x, w⟫) • w
    invFun := fun x ↦ x - (2 * ⟪x, w⟫) • w
    left_inv := hidem
    right_inv := hidem
    map_add' := fun x y ↦ by
      rw [inner_add_left, mul_add, add_smul]
      abel
    map_smul' := fun c x ↦ by
      rw [real_inner_smul_left, smul_sub, RingHom.id_apply, ← mul_smul c (2 * ⟪x, w⟫) w]
      congr 1; congr 1; ring
    norm_map' := fun x ↦ by
      change ‖x - (2 * ⟪x, w⟫) • w‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul,
        real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs, hw_norm, one_pow, mul_one]
      ring }

private lemma unitReflection_involutive {e₀ e₁ : E} (hne : e₀ ≠ e₁) (x : E) :
    unitReflection e₀ e₁ hne (unitReflection e₀ e₁ hne x) = x :=
  (unitReflection e₀ e₁ hne).left_inv x

private lemma unitReflection_apply_left {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    (hne : e₀ ≠ e₁) :
    unitReflection e₀ e₁ hne e₀ = e₁ := by
  change e₀ - (2 * ⟪e₀, ‖e₀ - e₁‖⁻¹ • (e₀ - e₁)⟫) • (‖e₀ - e₁‖⁻¹ • (e₀ - e₁)) = e₁
  have hnorm_sq : ‖e₀ - e₁‖ ^ 2 = 2 * (1 - ⟪e₀, e₁⟫) := by
    rw [norm_sub_sq_real, he₀, he₁]
    ring
  have hinner : ⟪e₀, e₀ - e₁⟫ = 1 - ⟪e₀, e₁⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, he₀, one_pow]
  have hne0 : ‖e₀ - e₁‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
  rw [real_inner_smul_right, hinner, smul_smul, show 2 * (‖e₀ - e₁‖⁻¹ * (1 - ⟪e₀, e₁⟫)) *
      ‖e₀ - e₁‖⁻¹ = (2 * (1 - ⟪e₀, e₁⟫)) / ‖e₀ - e₁‖ ^ 2 by ring, ← hnorm_sq,
    div_self (pow_ne_zero 2 hne0), one_smul, sub_sub_cancel]

variable [MeasurableSpace E] [BorelSpace E]

/-- Integrability of `z ↦ G z * |⟪z, e₀⟫|` when `G` is nonnegative, `∫ G * ‖·‖ < ∞`, and
`G` is integrable. -/
theorem integrable_mul_abs_inner {μ : Measure E} {G : E → ℝ} (hG_nn : ∀ x, 0 ≤ G x)
    (hG_int : Integrable G μ) (hG_mom : Integrable (fun z ↦ G z * ‖z‖) μ) (e₀ : E) :
    Integrable (fun z ↦ G z * |⟪z, e₀⟫|) μ := by
  have hmeas : AEStronglyMeasurable (fun z ↦ G z * |⟪z, e₀⟫|) μ :=
    hG_int.aestronglyMeasurable.mul
      ((continuous_id.inner continuous_const).abs.aestronglyMeasurable)
  refine (hG_mom.const_mul ‖e₀‖).mono' hmeas (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hG_nn z),
    show ‖e₀‖ * (G z * ‖z‖) = G z * (‖z‖ * ‖e₀‖) by ring]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z e₀) (hG_nn z)

variable [FiniteDimensional ℝ E]

private lemma unitReflection_measurePreserving {μ : Measure E} [μ.IsAddHaarMeasure]
    {e₀ e₁ : E} (hne : e₀ ≠ e₁) :
    MeasurePreserving (unitReflection e₀ e₁ hne) μ μ := by
  set U := unitReflection e₀ e₁ hne
  let L : E →ₗ[ℝ] E := U.toLinearEquiv.toLinearMap
  have hLL : L.comp L = LinearMap.id := LinearMap.ext fun x ↦ unitReflection_involutive hne x
  have hdet_sq : L.det ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hLL, LinearMap.det_id]
  have hdet_abs : |L.det| = 1 := by
    rcases sq_eq_one_iff.1 hdet_sq with h | h <;> simp [h]
  have hdet_ne : L.det ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at hdet_abs; exact zero_ne_one hdet_abs
  refine ⟨U.continuous.measurable, ?_⟩
  rw [show (U : E → E) = (L : E → E) from rfl,
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet_ne, abs_inv, hdet_abs, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- **Rotational invariance of the directional moment** for radial kernels: for any two unit
vectors `e₀, e₁ : E`, `nonlocalDirectionalIntegral μ G e₁ = nonlocalDirectionalIntegral μ G e₀`. -/
theorem nonlocalDirectionalIntegral_eq_of_unit {μ : Measure E} [μ.IsAddHaarMeasure]
    {G : E → ℝ} (hG : IsRadialKernel G) {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) :
    nonlocalDirectionalIntegral μ G e₁ = nonlocalDirectionalIntegral μ G e₀ := by
  by_cases heq : e₀ = e₁
  · rw [heq]
  · set U := unitReflection e₀ e₁ heq
    have hmp := unitReflection_measurePreserving (μ := μ) heq
    have hcomp : ∀ z : E, G (U z) * |⟪U z, e₀⟫| = G z * |⟪z, e₁⟫| := fun z ↦ by
      rw [hG (U z) z (U.norm_map z)]
      have hsym : ⟪U z, e₀⟫ = ⟪z, U e₀⟫ := by
        calc ⟪U z, e₀⟫ = ⟪U z, U (U e₀)⟫ := by rw [unitReflection_involutive heq e₀]
          _ = ⟪z, U e₀⟫ := U.inner_map_map z (U e₀)
      rw [hsym, unitReflection_apply_left he₀ he₁ heq]
    calc nonlocalDirectionalIntegral μ G e₁
        = ∫ z, G (U z) * |⟪U z, e₀⟫| ∂μ := by simp_rw [hcomp]; rfl
      _ = nonlocalDirectionalIntegral μ G e₀ :=
          hmp.integral_comp U.toHomeomorph.measurableEmbedding (fun z ↦ G z * |⟪z, e₀⟫|)

/-- Strict positivity of `nonlocalDirectionalIntegral` and `nonlocalConstant` when `G ≥ 0`,
`∫ G = 1`, `∫ G(z) ‖z‖ < ∞`, and `‖e₀‖ = 1`. -/
theorem nonlocalDirectionalIntegral_pos {μ : Measure E} [μ.IsAddHaarMeasure]
    {G : E → ℝ} (hG_nn : ∀ x, 0 ≤ G x) (hG_int : Integrable G μ)
    (hG_one : ∫ z, G z ∂μ = 1) (hG_mom : Integrable (fun z ↦ G z * ‖z‖) μ)
    {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    0 < nonlocalDirectionalIntegral μ G e₀ := by
  have hint : Integrable (fun z ↦ G z * |⟪z, e₀⟫|) μ :=
    integrable_mul_abs_inner hG_nn hG_int hG_mom e₀
  have hnn : 0 ≤ nonlocalDirectionalIntegral μ G e₀ :=
    integral_nonneg fun z ↦ mul_nonneg (hG_nn z) (abs_nonneg _)
  refine hnn.lt_of_ne' fun h0 ↦ ?_
  have hae : (fun z ↦ G z * |⟪z, e₀⟫|) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z ↦ mul_nonneg (hG_nn z) (abs_nonneg _)) hint).1 h0
  let H : Submodule ℝ E := LinearMap.ker (innerSL ℝ e₀).toLinearMap
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have he₀_mem : e₀ ∈ H := htop ▸ Submodule.mem_top
    have h1 : ⟪e₀, e₀⟫ = 0 := by simpa [H, real_inner_comm] using he₀_mem
    rw [real_inner_self_eq_norm_sq, he₀, one_pow] at h1
    exact one_ne_zero h1
  have hH_null : μ (H : Set E) = 0 := Measure.addHaar_submodule μ H hH_ne_top
  have hnotH : ∀ᵐ z ∂μ, z ∉ (H : Set E) := ae_iff.2 (by simpa [not_not] using hH_null)
  have hG0 : G =ᵐ[μ] 0 := by
    filter_upwards [hae, hnotH] with z hz1 hz2
    have hnz : ⟪z, e₀⟫ ≠ 0 := by
      intro h
      apply hz2
      change (innerSL ℝ e₀) z = 0
      rw [innerSL_apply_apply, real_inner_comm, h]
    exact (mul_eq_zero.1 hz1).resolve_right (abs_ne_zero.2 hnz)
  have hzero : ∫ z, G z ∂μ = 0 := by
    rw [integral_congr_ae hG0]
    simp
  linarith

/-- Positivity of `nonlocalConstant` under unit normalization. -/
theorem nonlocalConstant_pos {μ : Measure E} [μ.IsAddHaarMeasure]
    {G : E → ℝ} (hG_nn : ∀ x, 0 ≤ G x) (hG_int : Integrable G μ)
    (hG_one : ∫ z, G z ∂μ = 1) (hG_mom : Integrable (fun z ↦ G z * ‖z‖) μ)
    {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    0 < nonlocalConstant μ G e₀ :=
  div_pos zero_lt_two (nonlocalDirectionalIntegral_pos hG_nn hG_int hG_one hG_mom he₀)

end DirectionalConstant

section StabilityAndContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Integrability and integral formula for the rescaled kernel `nonlocalKernel G ε`. -/
theorem integrable_nonlocalKernel {G : E → ℝ} (hG_int : Integrable G μ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (nonlocalKernel G ε) μ ∧ ∫ z, nonlocalKernel G ε z ∂μ = ∫ z, G z ∂μ := by
  have hfun : nonlocalKernel G ε = fun z ↦ (ε ^ Module.finrank ℝ E)⁻¹ * G (ε⁻¹ • z) := by
    ext z; exact nonlocalKernel_pos hε z
  have hcomp : Integrable (fun z ↦ G (ε⁻¹ • z)) μ :=
    hG_int.comp_smul (inv_ne_zero hε.ne')
  refine ⟨by rw [hfun]; exact hcomp.const_mul _, ?_⟩
  rw [hfun, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg μ G ε⁻¹ (hR := (inv_pos.2 hε).le),
    inv_pow, inv_inv, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ hε.ne')]

private lemma measurePreserving_sub_snd :
    MeasurePreserving (fun p : E × E ↦ (p.1 - p.2, p.2)) (μ.prod μ) (μ.prod μ) := by
  convert Measure.measurePreserving_swap.comp (measurePreserving_prod_neg_add_swap μ μ) using 1
  ext ⟨x, y⟩ <;> simp [sub_eq_neg_add]

private lemma quasiMeasurePreserving_sub_self :
    QuasiMeasurePreserving (fun p : E × E ↦ p.1 - p.2) (μ.prod μ) μ :=
  Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_sub_snd (μ := μ)).quasiMeasurePreserving

private lemma integrable_nonlocalKernel_mul_left {G : E → ℝ} (hG_nn : ∀ x, 0 ≤ G x)
    (hG_int : Integrable G μ) {ε : ℝ} (hε : 0 < ε) {Ω : Set E}
    {u : E → ℝ} (hu : IntegrableOn u Ω μ) :
    Integrable (Function.uncurry fun x y : E ↦ nonlocalKernel G ε (x - y) * |u x|)
      ((μ.restrict Ω).prod (μ.restrict Ω)) := by
  have hK_int : Integrable (nonlocalKernel G ε) μ := (integrable_nonlocalKernel hG_int hε).1
  have hK_nn : ∀ z, 0 ≤ nonlocalKernel G ε z := nonlocalKernel_nonneg hG_nn ε
  have hmeas_sub : AEStronglyMeasurable (fun p : E × E ↦ nonlocalKernel G ε (p.1 - p.2))
      ((μ.restrict Ω).prod (μ.restrict Ω)) := by
    refine (hK_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_self (μ := μ))).mono_measure ?_
    exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hmeas_u : AEStronglyMeasurable (fun p : E × E ↦ |u p.1|)
      ((μ.restrict Ω).prod (μ.restrict Ω)) :=
    (continuous_abs.comp_aestronglyMeasurable hu.aestronglyMeasurable).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun x y : E ↦ nonlocalKernel G ε (x - y) * |u x|)
      ((μ.restrict Ω).prod (μ.restrict Ω)) := hmeas_sub.mul hmeas_u
  refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · refine .of_forall fun x ↦ ?_
    have hKx : Integrable (fun y ↦ nonlocalKernel G ε (x - y)) (μ.restrict Ω) :=
      ((hK_int.comp_neg).comp_add_right (-x)).mono_measure Measure.restrict_le_self |>.congr
        (.of_forall fun y ↦ by dsimp; congr 1; abel)
    simpa [Function.uncurry, mul_comm] using hKx.mul_const |u x|
  · have hint_const : Integrable (fun x ↦ |u x| * ∫ y, nonlocalKernel G ε y ∂μ) (μ.restrict Ω) :=
      hu.norm.mul_const _
    refine hint_const.mono' hmeas.norm.integral_prod_right' (.of_forall fun x ↦ ?_)
    have hnonneg : ∀ y, 0 ≤ nonlocalKernel G ε (x - y) * |u x| := fun y ↦
      mul_nonneg (hK_nn _) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _)]
    calc ∫ y in Ω,
          ‖Function.uncurry (fun x y : E ↦ nonlocalKernel G ε (x - y) * |u x|) (x, y)‖ ∂μ
        = ∫ y in Ω, |u x| * nonlocalKernel G ε (x - y) ∂μ := by
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only [Function.uncurry]
            rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg y), mul_comm]
      _ = |u x| * ∫ y in Ω, nonlocalKernel G ε (x - y) ∂μ := integral_const_mul _ _
      _ ≤ |u x| * ∫ y, nonlocalKernel G ε y ∂μ := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hK_neg : Integrable (fun y ↦ nonlocalKernel G ε (x - y)) μ :=
            ((hK_int.comp_neg).comp_add_right (-x)).congr
              (.of_forall fun y ↦ by dsimp; congr 1; abel)
          have hle := setIntegral_le_integral (s := Ω) hK_neg (.of_forall fun y ↦ hK_nn (x - y))
          have hinv : ∫ y, nonlocalKernel G ε (x - y) ∂μ = ∫ z, nonlocalKernel G ε z ∂μ := by
            calc ∫ y, nonlocalKernel G ε (x - y) ∂μ
                = ∫ y, nonlocalKernel G ε (-(y - x)) ∂μ := by congr 1 with y; rw [neg_sub]
              _ = ∫ y, nonlocalKernel G ε (-y) ∂μ :=
                    integral_sub_right_eq_self (fun y ↦ nonlocalKernel G ε (-y)) x
              _ = ∫ z, nonlocalKernel G ε z ∂μ := integral_neg_eq_self (nonlocalKernel G ε) μ
          exact hle.trans_eq hinv

private lemma integrable_nonlocalKernel_mul_sub {G : E → ℝ} (hG_nn : ∀ x, 0 ≤ G x)
    (hG_int : Integrable G μ) {ε : ℝ} (hε : 0 < ε) {Ω : Set E}
    {u : E → ℝ} (hu : IntegrableOn u Ω μ) :
    Integrable (Function.uncurry fun x y : E ↦ nonlocalKernel G ε (x - y) * |u x - u y|)
      ((μ.restrict Ω).prod (μ.restrict Ω)) := by
  have hK_int : Integrable (nonlocalKernel G ε) μ := (integrable_nonlocalKernel hG_int hε).1
  have hK_nn : ∀ z, 0 ≤ nonlocalKernel G ε z := nonlocalKernel_nonneg hG_nn ε
  have hleft := integrable_nonlocalKernel_mul_left hG_nn hG_int hε hu
  have hright : Integrable (Function.uncurry fun x y : E ↦ nonlocalKernel G ε (x - y) * |u y|)
      ((μ.restrict Ω).prod (μ.restrict Ω)) := by
    have hK_neg_int : Integrable (fun z ↦ G (-z)) μ := hG_int.comp_neg
    have hK_neg_nn : ∀ z, 0 ≤ G (-z) := fun z ↦ hG_nn (-z)
    have hleft_neg := integrable_nonlocalKernel_mul_left hK_neg_nn hK_neg_int hε hu
    have hmp := Measure.measurePreserving_swap (μ := μ.restrict Ω) (ν := μ.restrict Ω)
    refine (hmp.integrable_comp_of_integrable hleft_neg).congr (.of_forall fun ⟨x, y⟩ ↦ ?_)
    simp only [Function.comp_apply, Function.uncurry, Prod.swap_prod_mk, nonlocalKernel_pos hε,
      smul_neg, ← neg_sub x y, neg_neg]
  have hsum : Integrable (Function.uncurry fun x y : E ↦
      nonlocalKernel G ε (x - y) * |u x| + nonlocalKernel G ε (x - y) * |u y|)
      ((μ.restrict Ω).prod (μ.restrict Ω)) := hleft.add hright
  have hmeas_sub : AEStronglyMeasurable (fun p : E × E ↦ nonlocalKernel G ε (p.1 - p.2))
      ((μ.restrict Ω).prod (μ.restrict Ω)) :=
    ((hK_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_self (μ := μ))).mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))
  have hmeas_u1 : AEStronglyMeasurable (fun p : E × E ↦ u p.1)
      ((μ.restrict Ω).prod (μ.restrict Ω)) :=
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hmeas_u2 : AEStronglyMeasurable (fun p : E × E ↦ u p.2)
      ((μ.restrict Ω).prod (μ.restrict Ω)) :=
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  refine hsum.mono' (hmeas_sub.mul (hmeas_u1.sub hmeas_u2).norm) (.of_forall fun ⟨x, y⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  have hnn : 0 ≤ nonlocalKernel G ε (x - y) * |u x - u y| :=
    mul_nonneg (hK_nn _) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc nonlocalKernel G ε (x - y) * |u x - u y|
      ≤ nonlocalKernel G ε (x - y) * (|u x| + |u y|) :=
          mul_le_mul_of_nonneg_left (abs_sub (u x) (u y)) (hK_nn _)
    _ = nonlocalKernel G ε (x - y) * |u x| + nonlocalKernel G ε (x - y) * |u y| := mul_add _ _ _

/-- **$L^1(\Omega)$-stability of `MeasureTheory.kernelInteraction`**: for a nonnegative kernel $G$
with $G(-z) = G(z)$ and $\int_E G = 1$,
$|P_{G_\varepsilon,\Omega}(u) - P_{G_\varepsilon,\Omega}(v)| \le \int_\Omega |u - v| \, d\mu$. -/
theorem abs_kernelInteraction_sub_le {G : E → ℝ} (hG_nn : ∀ x, 0 ≤ G x)
    (hG_sym : ∀ x, G (-x) = G x) (hG_int : Integrable G μ) (hG_one : ∫ z, G z ∂μ = 1)
    {ε : ℝ} (hε : 0 < ε) {Ω : Set E} {u v : E → ℝ}
    (hu : IntegrableOn u Ω μ) (hv : IntegrableOn v Ω μ) :
    |kernelInteraction μ G ε Ω u - kernelInteraction μ G ε Ω v| ≤
      ∫ x in Ω, |u x - v x| ∂μ := by
  have hK_int : Integrable (nonlocalKernel G ε) μ := (integrable_nonlocalKernel hG_int hε).1
  have hK_one : ∫ z, nonlocalKernel G ε z ∂μ = 1 :=
    (integrable_nonlocalKernel hG_int hε).2.trans hG_one
  have hK_nn : ∀ z, 0 ≤ nonlocalKernel G ε z := nonlocalKernel_nonneg hG_nn ε
  have hK_sym : ∀ z, nonlocalKernel G ε (-z) = nonlocalKernel G ε z := nonlocalKernel_neg hG_sym ε
  have hFu := integrable_nonlocalKernel_mul_sub hG_nn hG_int hε hu
  have hFv := integrable_nonlocalKernel_mul_sub hG_nn hG_int hε hv
  have huv : IntegrableOn (fun x ↦ u x - v x) Ω μ := Integrable.sub hu hv
  have h1 := integrable_nonlocalKernel_mul_left hG_nn hG_int hε huv
  have h2 : Integrable (Function.uncurry fun x y : E ↦ nonlocalKernel G ε (x - y) * |u y - v y|)
      ((μ.restrict Ω).prod (μ.restrict Ω)) := by
    have hmp := Measure.measurePreserving_swap (μ := μ.restrict Ω) (ν := μ.restrict Ω)
    refine (hmp.integrable_comp_of_integrable h1).congr (.of_forall fun ⟨x, y⟩ ↦ ?_)
    simp only [Function.comp_apply, Function.uncurry, Prod.swap_prod_mk, ← neg_sub x y, hK_sym]
  have hFuv : Integrable (Function.uncurry fun x y : E ↦
      nonlocalKernel G ε (x - y) * (|u x - v x| + |u y - v y|))
      ((μ.restrict Ω).prod (μ.restrict Ω)) := by
    refine (h1.add h2).congr (.of_forall fun ⟨x, y⟩ ↦ ?_)
    simp [Function.uncurry, mul_add]
  have hdiff_int : |∫ x in Ω, ∫ y in Ω, nonlocalKernel G ε (x - y) * |u x - u y| ∂μ ∂μ -
      ∫ x in Ω, ∫ y in Ω, nonlocalKernel G ε (x - y) * |v x - v y| ∂μ ∂μ| ≤
      2 * ∫ x in Ω, |u x - v x| ∂μ := by
    change |∫ x in Ω, ∫ y in Ω,
        Function.uncurry (fun x y ↦ nonlocalKernel G ε (x - y) * |u x - u y|) (x, y) ∂μ ∂μ -
      ∫ x in Ω, ∫ y in Ω,
        Function.uncurry (fun x y ↦ nonlocalKernel G ε (x - y) * |v x - v y|) (x, y) ∂μ ∂μ| ≤
      2 * ∫ x in Ω, |u x - v x| ∂μ
    rw [← MeasureTheory.integral_prod _ hFu, ← MeasureTheory.integral_prod _ hFv,
      ← integral_sub hFu hFv]
    refine abs_integral_le_integral_abs.trans ?_
    have hpt : ∀ p : E × E,
        |Function.uncurry (fun x y ↦ nonlocalKernel G ε (x - y) * |u x - u y|) p -
          Function.uncurry (fun x y ↦ nonlocalKernel G ε (x - y) * |v x - v y|) p| ≤
          Function.uncurry (fun x y ↦
            nonlocalKernel G ε (x - y) * (|u x - v x| + |u y - v y|)) p := fun ⟨x, y⟩ ↦ by
      dsimp only [Function.uncurry]
      rw [← mul_sub, abs_mul, abs_of_nonneg (hK_nn _)]
      refine mul_le_mul_of_nonneg_left ?_ (hK_nn _)
      calc |(|u x - u y| - |v x - v y|)|
          ≤ |(u x - u y) - (v x - v y)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |(u x - v x) - (u y - v y)| := by ring_nf
        _ ≤ |u x - v x| + |u y - v y| := abs_sub _ _
    refine (integral_mono (hFu.sub hFv).abs hFuv hpt).trans ?_
    rw [MeasureTheory.integral_prod _ hFuv]
    have hsplit : (∫ x in Ω, ∫ y in Ω, nonlocalKernel G ε (x - y) * (|u x - v x| + |u y - v y|)
        ∂μ ∂μ) =
        (∫ x in Ω, ∫ y in Ω, nonlocalKernel G ε (x - y) * |u x - v x| ∂μ ∂μ) +
          ∫ x in Ω, ∫ y in Ω, nonlocalKernel G ε (x - y) * |u y - v y| ∂μ ∂μ := by
      change (∫ x in Ω, ∫ y in Ω,
          Function.uncurry (fun x y ↦ nonlocalKernel G ε (x - y) * (|u x - v x| + |u y - v y|))
            (x, y) ∂μ ∂μ) =
        (∫ x in Ω, ∫ y in Ω,
          Function.uncurry (fun x y ↦ nonlocalKernel G ε (x - y) * |u x - v x|) (x, y) ∂μ ∂μ) +
        ∫ x in Ω, ∫ y in Ω,
          Function.uncurry (fun x y ↦ nonlocalKernel G ε (x - y) * |u y - v y|) (x, y) ∂μ ∂μ
      rw [← MeasureTheory.integral_prod _ hFuv, ← MeasureTheory.integral_prod _ h1,
        ← MeasureTheory.integral_prod _ h2, ← integral_add h1 h2]
      refine integral_congr_ae (.of_forall fun ⟨x, y⟩ ↦ by simp [Function.uncurry, mul_add])
    dsimp only [Function.uncurry]
    rw [hsplit]
    have hbd1 : ∫ x in Ω, ∫ y in Ω, nonlocalKernel G ε (x - y) * |u x - v x| ∂μ ∂μ ≤
        ∫ x in Ω, |u x - v x| ∂μ := by
      refine integral_mono h1.integral_prod_left huv.norm fun x ↦ ?_
      rw [show (fun y ↦ nonlocalKernel G ε (x - y) * |u x - v x|) =
        fun y ↦ |u x - v x| * nonlocalKernel G ε (x - y) by ext y; ring, integral_const_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      have hK_neg : Integrable (fun y ↦ nonlocalKernel G ε (x - y)) μ :=
        ((hK_int.comp_neg).comp_add_right (-x)).congr
          (.of_forall fun y ↦ by dsimp; congr 1; abel)
      have hinv : ∫ y, nonlocalKernel G ε (x - y) ∂μ = 1 := by
        calc ∫ y, nonlocalKernel G ε (x - y) ∂μ
            = ∫ y, nonlocalKernel G ε (-(y - x)) ∂μ := by congr 1 with y; rw [neg_sub]
          _ = ∫ y, nonlocalKernel G ε (-y) ∂μ :=
                integral_sub_right_eq_self (fun y ↦ nonlocalKernel G ε (-y)) x
          _ = ∫ z, nonlocalKernel G ε z ∂μ := integral_neg_eq_self (nonlocalKernel G ε) μ
          _ = 1 := hK_one
      exact (setIntegral_le_integral (s := Ω) hK_neg
        (.of_forall fun y ↦ hK_nn (x - y))).trans_eq hinv
    have hbd2 : ∫ x in Ω, ∫ y in Ω, nonlocalKernel G ε (x - y) * |u y - v y| ∂μ ∂μ =
        ∫ x in Ω, ∫ y in Ω, nonlocalKernel G ε (x - y) * |u x - v x| ∂μ ∂μ := by
      rw [integral_integral_swap h2]
      refine integral_congr_ae (.of_forall fun y ↦ integral_congr_ae (.of_forall fun x ↦ ?_))
      dsimp only
      rw [← neg_sub y x, hK_sym]
    linarith
  rw [kernelInteraction_def, kernelInteraction_def, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- **$L^1(\Omega)$-stability of `MeasureTheory.nonlocalPerimeter`**: for a nonnegative symmetric
integrable kernel with $\int_E G = 1$ and $\varepsilon > 0$,
$|P_{G,\varepsilon,\Omega}(u) - P_{G,\varepsilon,\Omega}(v)| \le
\varepsilon^{-1} \|u - v\|_{L^1(\Omega)}$. -/
theorem abs_nonlocalPerimeter_sub_le {G : E → ℝ} (hG_nn : ∀ x, 0 ≤ G x)
    (hG_sym : ∀ x, G (-x) = G x) (hG_int : Integrable G μ) (hG_one : ∫ z, G z ∂μ = 1)
    {ε : ℝ} (hε : 0 < ε) {Ω : Set E} {u v : E → ℝ}
    (hu : IntegrableOn u Ω μ) (hv : IntegrableOn v Ω μ) :
    |nonlocalPerimeter μ G ε Ω u - nonlocalPerimeter μ G ε Ω v| ≤
      ε⁻¹ * ∫ x in Ω, |u x - v x| ∂μ := by
  rw [nonlocalPerimeter_pos _ _ hε, nonlocalPerimeter_pos _ _ hε, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.2 hε.le)]
  exact mul_le_mul_of_nonneg_left
    (abs_kernelInteraction_sub_le hG_nn hG_sym hG_int hG_one hε hu hv) (inv_nonneg.2 hε.le)

/-- Integrability of the outer shift integrand
$z \mapsto G(-z) \int_{W \cap (W - \varepsilon z)} \varepsilon^{-1} |f(x + \varepsilon z) - f(x)|
\,d\mu(x)$ for $f \in L^1(W)$ and $\varepsilon > 0$. -/
theorem integrable_nonlocalPerimeter_shift {G : E → ℝ} (hG_nn : ∀ x, 0 ≤ G x)
    (hG_int : Integrable G μ) {ε : ℝ} (hε : 0 < ε) {W : Set E} (hW : MeasurableSet W)
    {f : E → ℝ} (hf : IntegrableOn f W μ) :
    Integrable (fun z : E ↦ G (-z) *
      ∫ x in W ∩ (fun x ↦ x + ε • z) ⁻¹' W, ε⁻¹ * |f (x + ε • z) - f x| ∂μ) μ := by
  classical
  have hFf := integrable_nonlocalKernel_mul_sub hG_nn hG_int hε hf
  have hFf_ind : Integrable (Function.uncurry fun x y : E ↦
      if x ∈ W ∧ y ∈ W then nonlocalKernel G ε (x - y) * |f x - f y| else 0) (μ.prod μ) := by
    have heq : (Function.uncurry fun x y : E ↦
        if x ∈ W ∧ y ∈ W then nonlocalKernel G ε (x - y) * |f x - f y| else 0) =
        (W ×ˢ W).indicator
          (Function.uncurry fun x y ↦ nonlocalKernel G ε (x - y) * |f x - f y|) := by
      ext ⟨x, y⟩; simp [indicator, mem_prod]
    rw [heq, integrable_indicator_iff (hW.prod hW)]
    simpa only [IntegrableOn, ← Measure.prod_restrict] using hFf
  have hshear : MeasurePreserving (MeasurableEquiv.shearAddRight E) (μ.prod μ) (μ.prod μ) :=
    measurePreserving_prod_add μ μ
  have hF_shift : Integrable (Function.uncurry fun x w : E ↦
      nonlocalKernel G ε (-w) *
        (if x ∈ W ∧ x + w ∈ W then |f (x + w) - f x| else 0)) (μ.prod μ) := by
    refine (hshear.integrable_comp_of_integrable hFf_ind).congr (.of_forall fun ⟨x, w⟩ ↦ ?_)
    change (if x ∈ W ∧ x + w ∈ W then
        nonlocalKernel G ε (x - (x + w)) * |f x - f (x + w)| else 0) = _
    rw [sub_add_cancel_left]
    by_cases hxw : x ∈ W ∧ x + w ∈ W <;> simp [hxw, abs_sub_comm]
  have hF_w : Integrable (fun w : E ↦ nonlocalKernel G ε (-w) *
      ∫ x in W ∩ (fun x ↦ x + w) ⁻¹' W, |f (x + w) - f x| ∂μ) μ := by
    refine hF_shift.integral_prod_right.congr (.of_forall fun w ↦ ?_)
    dsimp only [Function.uncurry]
    rw [integral_const_mul,
      ← integral_indicator (hW.inter (hW.preimage (measurable_add_const w)))]
    congr 2 with x
    simp [indicator, mem_inter_iff, mem_preimage]
  have hF_z : Integrable (fun z : E ↦
      ε⁻¹ * ((ε ^ Module.finrank ℝ E) * (nonlocalKernel G ε (-(ε • z)) *
        ∫ x in W ∩ (fun x ↦ x + ε • z) ⁻¹' W, |f (x + ε • z) - f x| ∂μ))) μ :=
    ((hF_w.comp_smul hε.ne').const_mul _).const_mul _
  refine hF_z.congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [nonlocalKernel_pos hε, smul_neg, inv_smul_smul₀ hε.ne',
    mul_assoc ((ε ^ Module.finrank ℝ E)⁻¹), mul_inv_cancel_left₀ (pow_ne_zero _ hε.ne'),
    ← mul_assoc, mul_comm ε⁻¹ (G (-z)), mul_assoc, ← integral_const_mul]

/-- **Change-of-variables shift representation of `MeasureTheory.nonlocalPerimeter`**: for
$\varepsilon > 0$, a nonnegative kernel $G \in L^1(\mu)$, a measurable set $\Omega$, and
$u \in L^1(\Omega)$,
$$\varepsilon^{-1} P_{G_\varepsilon,\Omega}(u)
  = \frac{1}{2} \int_E G(-z) \int_{\Omega \cap (\Omega - \varepsilon z)}
    \frac{|u(x + \varepsilon z) - u(x)|}{\varepsilon} \, d\mu(x)\,d\mu(z).$$ -/
theorem nonlocalPerimeter_eq_integral_shift {G : E → ℝ} (hG_nn : ∀ x, 0 ≤ G x)
    (hG_int : Integrable G μ) {ε : ℝ} (hε : 0 < ε) {Ω : Set E} (hΩ : MeasurableSet Ω)
    {u : E → ℝ} (hu : IntegrableOn u Ω μ) :
    nonlocalPerimeter μ G ε Ω u =
      (1 / 2 : ℝ) * ∫ z : E, G (-z) *
        ∫ x in Ω ∩ (fun x ↦ x + ε • z) ⁻¹' Ω,
          ε⁻¹ * |u (x + ε • z) - u x| ∂μ ∂μ := by
  classical
  have hFu := integrable_nonlocalKernel_mul_sub hG_nn hG_int hε hu
  have hFu_ind : Integrable (Function.uncurry fun x y : E ↦
      if x ∈ Ω ∧ y ∈ Ω then nonlocalKernel G ε (x - y) * |u x - u y| else 0)
      (μ.prod μ) := by
    have heq : (Function.uncurry fun x y : E ↦ if x ∈ Ω ∧ y ∈ Ω then
        nonlocalKernel G ε (x - y) * |u x - u y| else 0) =
        (Ω ×ˢ Ω).indicator
          (Function.uncurry fun x y ↦ nonlocalKernel G ε (x - y) * |u x - u y|) := by
      ext ⟨x, y⟩; simp [indicator, mem_prod]
    rw [heq, integrable_indicator_iff (hΩ.prod hΩ)]
    simpa only [IntegrableOn, ← Measure.prod_restrict] using hFu
  have hshear : MeasurePreserving (MeasurableEquiv.shearAddRight E) (μ.prod μ) (μ.prod μ) :=
    measurePreserving_prod_add μ μ
  have hF_shift : Integrable (Function.uncurry fun x w : E ↦
      nonlocalKernel G ε (-w) *
        (if x ∈ Ω ∧ x + w ∈ Ω then |u (x + w) - u x| else 0)) (μ.prod μ) := by
    refine (hshear.integrable_comp_of_integrable hFu_ind).congr (.of_forall fun ⟨x, w⟩ ↦ ?_)
    change (if x ∈ Ω ∧ x + w ∈ Ω then
        nonlocalKernel G ε (x - (x + w)) * |u x - u (x + w)| else 0) = _
    rw [sub_add_cancel_left]
    by_cases hxw : x ∈ Ω ∧ x + w ∈ Ω <;> simp [hxw, abs_sub_comm]
  have hshear_int : ∫ x in Ω, ∫ y in Ω, nonlocalKernel G ε (x - y) * |u x - u y| ∂μ ∂μ =
      ∫ w : E, nonlocalKernel G ε (-w) *
        ∫ x in Ω ∩ (fun x ↦ x + w) ⁻¹' Ω, |u (x + w) - u x| ∂μ ∂μ := by
    calc ∫ x in Ω, ∫ y in Ω, nonlocalKernel G ε (x - y) * |u x - u y| ∂μ ∂μ
        = ∫ x in Ω, ∫ y in Ω,
            Function.uncurry (fun x y ↦
              nonlocalKernel G ε (x - y) * |u x - u y|) (x, y) ∂μ ∂μ := rfl
      _ = ∫ p : E × E, Function.uncurry (fun x y ↦ if x ∈ Ω ∧ y ∈ Ω then
            nonlocalKernel G ε (x - y) * |u x - u y| else 0) p ∂(μ.prod μ) := by
          rw [← MeasureTheory.integral_prod _ hFu, Measure.prod_restrict,
            ← integral_indicator (hΩ.prod hΩ)]
          refine integral_congr_ae (.of_forall fun ⟨x, y⟩ ↦ ?_)
          simp [indicator, mem_prod]
      _ = ∫ p : E × E, Function.uncurry (fun x w ↦
            nonlocalKernel G ε (-w) *
              (if x ∈ Ω ∧ x + w ∈ Ω then |u (x + w) - u x| else 0)) p ∂(μ.prod μ) := by
          rw [← hshear.integral_comp' (g := Function.uncurry fun x y ↦ if x ∈ Ω ∧ y ∈ Ω then
              nonlocalKernel G ε (x - y) * |u x - u y| else 0)]
          refine integral_congr_ae (.of_forall fun ⟨x, w⟩ ↦ ?_)
          change (if x ∈ Ω ∧ x + w ∈ Ω then
              nonlocalKernel G ε (x - (x + w)) * |u x - u (x + w)| else 0) = _
          rw [sub_add_cancel_left]
          by_cases hxw : x ∈ Ω ∧ x + w ∈ Ω <;> simp [hxw, abs_sub_comm]
      _ = ∫ w : E, ∫ x : E, nonlocalKernel G ε (-w) *
            (if x ∈ Ω ∧ x + w ∈ Ω then |u (x + w) - u x| else 0) ∂μ ∂μ := by
          rw [integral_prod_symm _ hF_shift]
          rfl
      _ = ∫ w : E, nonlocalKernel G ε (-w) *
            ∫ x in Ω ∩ (fun x ↦ x + w) ⁻¹' Ω, |u (x + w) - u x| ∂μ ∂μ := by
          refine integral_congr_ae (.of_forall fun w ↦ ?_)
          dsimp only
          rw [integral_const_mul,
            ← integral_indicator (hΩ.inter (hΩ.preimage (measurable_add_const w)))]
          congr 2 with x
          simp [indicator, mem_inter_iff, mem_preimage]
  have hcomp_smul : ∫ w : E, nonlocalKernel G ε (-w) *
        ∫ x in Ω ∩ (fun x ↦ x + w) ⁻¹' Ω, |u (x + w) - u x| ∂μ ∂μ =
      ∫ z : E, G (-z) *
        ∫ x in Ω ∩ (fun x ↦ x + ε • z) ⁻¹' Ω, |u (x + ε • z) - u x| ∂μ ∂μ := by
    have hinv := Measure.integral_comp_smul_of_nonneg μ
      (fun w ↦ nonlocalKernel G ε (-w) *
        ∫ x in Ω ∩ (fun x ↦ x + w) ⁻¹' Ω, |u (x + w) - u x| ∂μ) ε (hR := hε.le)
    calc (∫ w : E, nonlocalKernel G ε (-w) *
          ∫ x in Ω ∩ (fun x ↦ x + w) ⁻¹' Ω, |u (x + w) - u x| ∂μ ∂μ)
        = (ε ^ Module.finrank ℝ E) • ((ε ^ Module.finrank ℝ E)⁻¹ •
            ∫ w : E, nonlocalKernel G ε (-w) *
              ∫ x in Ω ∩ (fun x ↦ x + w) ⁻¹' Ω, |u (x + w) - u x| ∂μ ∂μ) := by
          rw [smul_inv_smul₀ (pow_ne_zero _ hε.ne')]
      _ = (ε ^ Module.finrank ℝ E) • ∫ z : E, nonlocalKernel G ε (-(ε • z)) *
            ∫ x in Ω ∩ (fun x ↦ x + ε • z) ⁻¹' Ω, |u (x + ε • z) - u x| ∂μ ∂μ := by
          rw [hinv]
      _ = ∫ z : E, (ε ^ Module.finrank ℝ E) • (nonlocalKernel G ε (-(ε • z)) *
            ∫ x in Ω ∩ (fun x ↦ x + ε • z) ⁻¹' Ω, |u (x + ε • z) - u x| ∂μ) ∂μ := by
          rw [integral_smul]
      _ = ∫ z : E, G (-z) *
            ∫ x in Ω ∩ (fun x ↦ x + ε • z) ⁻¹' Ω, |u (x + ε • z) - u x| ∂μ ∂μ := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only
          rw [smul_eq_mul, nonlocalKernel_pos hε, smul_neg, inv_smul_smul₀ hε.ne',
            ← mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero _ hε.ne')]
  rw [nonlocalPerimeter_pos _ _ hε, kernelInteraction_def, hshear_int, hcomp_smul,
    ← mul_assoc, mul_comm (ε⁻¹) (1 / 2 : ℝ), mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [← mul_assoc, mul_comm ε⁻¹ (G (-z)), mul_assoc, ← integral_const_mul]

/-- Vanishing of `MeasureTheory.nonlocalPerimeter` on constant functions, together with strict
positivity of `MeasureTheory.nonlocalConstant` on $\mathbb{R}$ for the normalized indicator kernel
$\frac{1}{2}\mathbf{1}_{(-1, 1)}$. -/
theorem nonlocalPerimeter_const_and_real_witness :
    (∀ (G : ℝ → ℝ) (ε : ℝ) (Ω : Set ℝ) (c : ℝ),
      nonlocalPerimeter volume G ε Ω (fun _ ↦ c) = 0) ∧
    (let G : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
     IsRadialKernel G ∧ 0 < nonlocalConstant volume G (1 : ℝ)) := by
  refine ⟨fun G ε Ω c ↦ ?_, ?_⟩
  · rw [nonlocalPerimeter_def]
    split_ifs <;> simp [kernelInteraction_def]
  · intro G
    have hrad : IsRadialKernel G := by
      intro x y hxy
      have hmem : x ∈ Ioo (-1 : ℝ) 1 ↔ y ∈ Ioo (-1 : ℝ) 1 := by
        simp only [mem_Ioo, ← abs_lt, ← Real.norm_eq_abs, hxy]
      by_cases hx : x ∈ Ioo (-1 : ℝ) 1
      · simp [G, hx, hmem.1 hx]
      · simp [G, hx, mt hmem.2 hx]
    have hG_nn : ∀ x, 0 ≤ G x := fun x ↦ by
      by_cases hx : x ∈ Ioo (-1 : ℝ) 1 <;> simp [G, hx]
    have hG_int : Integrable G volume :=
      (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Ioo
    have hG_one : ∫ z, G z ∂volume = 1 := by
      rw [integral_indicator measurableSet_Ioo]
      simp
      norm_num
    have hG_mom : Integrable (fun z : ℝ ↦ G z * ‖z‖) volume := by
      have heq : (fun z : ℝ ↦ G z * ‖z‖) =
          (Ioo (-1 : ℝ) 1).indicator (fun z ↦ (1 / 2 : ℝ) * ‖z‖) := by
        ext z; by_cases hz : z ∈ Ioo (-1 : ℝ) 1 <;> simp [G, hz]
      rw [heq, integrable_indicator_iff measurableSet_Ioo]
      exact (continuous_const.mul continuous_norm).continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Ioo_subset_Icc_self
    exact ⟨hrad, nonlocalConstant_pos hG_nn hG_int hG_one hG_mom norm_one⟩

end StabilityAndContraction

end MeasureTheory

namespace ContDiffBump

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Convolution ENNReal NNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Mollifier contraction for `MeasureTheory.nonlocalPerimeter`**: for any normalized smooth bump
$\varphi$ of outer radius $r$, if the closed $r$-ball around every point of $V$ lies in $\Omega$,
then `nonlocalPerimeter μ G ε V (φ ⋆ u) ≤ nonlocalPerimeter μ G ε Ω u`. -/
theorem nonlocalPerimeter_normed_convolution_le
    (φ : ContDiffBump (0 : E)) {G : E → ℝ} (hG_nn : ∀ x, 0 ≤ G x) (hG_int : Integrable G μ)
    {ε : ℝ} (hε : 0 < ε) {V Ω : Set E} (hV : MeasurableSet V) (hΩ : MeasurableSet Ω)
    (hVΩ : ∀ x ∈ V, closedBall x φ.rOut ⊆ Ω)
    {u : E → ℝ} (hu : IntegrableOn u Ω μ) :
    nonlocalPerimeter μ G ε V (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) ≤
      nonlocalPerimeter μ G ε Ω u := by
  classical
  have hρ_int : Integrable (φ.normed μ) μ := φ.integrable_normed
  have hρ_nn : ∀ t, 0 ≤ φ.normed μ t := φ.nonneg_normed
  have hρ_one : ∫ t, φ.normed μ t ∂μ = 1 := φ.integral_normed
  have hρ_supp : ∀ t ∉ closedBall (0 : E) φ.rOut, φ.normed μ t = 0 := fun t ht ↦ by
    rw [← φ.tsupport_normed_eq (μ := μ)] at ht
    exact image_eq_zero_of_notMem_tsupport ht
  have hsub : ∀ t ∈ closedBall (0 : E) φ.rOut, MapsTo (· - t) V Ω := fun t ht x hx ↦ by
    refine hVΩ x hx ?_
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    simpa [mem_closedBall_zero_iff] using ht
  let u₀ := Ω.indicator u
  have hu₀ : Integrable u₀ μ := (integrable_indicator_iff hΩ).2 hu
  have hconv_eq : ∀ x ∈ V,
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x =
        (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u₀) x := fun x hx ↦ by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ closedBall (0 : E) φ.rOut
    · simp [u₀, indicator_of_mem (hsub t ht hx)]
    · simp [hρ_supp t ht]
  have hconv_int : Integrable (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u₀) μ :=
    hρ_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hu₀
  have hconv_on_V : IntegrableOn (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) V μ :=
    hconv_int.integrableOn.congr_fun (fun x hx ↦ (hconv_eq x hx).symm) hV
  have hFu₀ := integrable_nonlocalPerimeter_shift hG_nn hG_int hε hΩ hu
  have hFconv := integrable_nonlocalPerimeter_shift hG_nn hG_int hε hV hconv_on_V
  rw [nonlocalPerimeter_eq_integral_shift hG_nn hG_int hε hV hconv_on_V,
    nonlocalPerimeter_eq_integral_shift hG_nn hG_int hε hΩ hu]
  refine mul_le_mul_of_nonneg_left (integral_mono hFconv hFu₀ fun z ↦
    mul_le_mul_of_nonneg_left ?_ (hG_nn (-z))) (by norm_num)
  let Vz := V ∩ (fun x ↦ x + ε • z) ⁻¹' V
  let Ωz := Ω ∩ (fun x ↦ x + ε • z) ⁻¹' Ω
  have hVz : MeasurableSet Vz := hV.inter (hV.preimage (measurable_add_const _))
  have hΩz : MeasurableSet Ωz := hΩ.inter (hΩ.preimage (measurable_add_const _))
  have hconv_sub : ∀ x ∈ Vz,
      |(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) (x + ε • z) -
        (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x| ≤
      ∫ t in closedBall (0 : E) φ.rOut, φ.normed μ t * |u (x - t + ε • z) - u (x - t)| ∂μ := by
    intro x hx
    rw [hconv_eq (x + ε • z) hx.2, hconv_eq x hx.1]
    have hdiff : (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u₀) (x + ε • z) -
        (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u₀) x =
        ∫ t, φ.normed μ t * (u₀ (x + ε • z - t) - u₀ (x - t)) ∂μ := by
      have hint1 : Integrable (fun t ↦ φ.normed μ t * u₀ (x + ε • z - t)) μ :=
        (φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left
          (L := ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hu₀.locallyIntegrable
          (x + ε • z)
      have hint2 : Integrable (fun t ↦ φ.normed μ t * u₀ (x - t)) μ :=
        (φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left
          (L := ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hu₀.locallyIntegrable x
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      ring
    rw [hdiff]
    refine abs_integral_le_integral_abs.trans ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : E) φ.rOut)
      (fun t ht ↦ by simp [hρ_supp t ht])]
    refine le_of_eq (setIntegral_congr_fun measurableSet_closedBall fun t ht ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hρ_nn t), add_sub_right_comm]
    have h1 : x - t ∈ Ω := hsub t ht hx.1
    have h2 : x - t + ε • z ∈ Ω := by
      have hxt := hsub t ht hx.2
      simpa only [add_sub_right_comm] using hxt
    dsimp only [u₀]
    rw [indicator_of_mem h2, indicator_of_mem h1]
  let v₀ := V.indicator (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u)
  have hv₀ : Integrable v₀ μ := (integrable_indicator_iff hV).2 hconv_on_V
  have hconv_on_Vz : Integrable (fun x ↦
      ε⁻¹ * |(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) (x + ε • z) -
        (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x|) (μ.restrict Vz) := by
    refine (((hv₀.comp_add_right (ε • z)).sub hv₀).norm.const_mul ε⁻¹).integrableOn.congr_fun
      (fun x hx ↦ ?_) hVz
    have hx1 : x ∈ V := hx.1
    have hx2 : x + ε • z ∈ V := hx.2
    dsimp only [v₀, Pi.sub_apply]
    rw [Real.norm_eq_abs, indicator_of_mem hx2, indicator_of_mem hx1]
  have hu_on_Ωz : Integrable (fun y ↦ ε⁻¹ * |u (y + ε • z) - u y|) (μ.restrict Ωz) := by
    refine (((hu₀.comp_add_right (ε • z)).sub hu₀).norm.const_mul ε⁻¹).integrableOn.congr_fun
      (fun y hy ↦ ?_) hΩz
    have hy1 : y ∈ Ω := hy.1
    have hy2 : y + ε • z ∈ Ω := hy.2
    dsimp only [u₀, Pi.sub_apply]
    rw [Real.norm_eq_abs, indicator_of_mem hy2, indicator_of_mem hy1]
  have hprod_u₀ : Integrable (Function.uncurry fun x t : E ↦
      φ.normed μ t * |u₀ (x - t + ε • z) - u₀ (x - t)|)
      ((μ.restrict Vz).prod (μ.restrict (closedBall (0 : E) φ.rOut))) := by
    let g : E → ℝ := fun y ↦ |u₀ (y + ε • z) - u₀ y|
    have hg : Integrable g μ :=
      (((hu₀.comp_add_right (ε • z)).sub hu₀).norm).congr
        (.of_forall fun y ↦ by simp [g, Real.norm_eq_abs])
    have hprod_full : Integrable (Function.uncurry fun x t : E ↦
        φ.normed μ t * g (x - t)) (μ.prod μ) := by
      have hsub_mp :
          MeasurePreserving (fun p : E × E ↦ (p.1 - p.2, p.2)) (μ.prod μ) (μ.prod μ) := by
        convert Measure.measurePreserving_swap.comp (measurePreserving_prod_neg_add_swap μ μ)
          using 1
        ext ⟨x, y⟩ <;> simp [sub_eq_neg_add]
      have hprod_sep : Integrable (fun p : E × E ↦ φ.normed μ p.2 * g p.1) (μ.prod μ) :=
        (hg.mul_prod hρ_int).congr (.of_forall fun ⟨y, t⟩ ↦ by dsimp; rw [mul_comm])
      exact (hsub_mp.integrable_comp_of_integrable hprod_sep).congr
        (.of_forall fun ⟨x, t⟩ ↦ rfl)
    exact hprod_full.mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hprod_swap : Integrable (Function.uncurry fun t x : E ↦
      φ.normed μ t * |u₀ (x - t + ε • z) - u₀ (x - t)|)
      ((μ.restrict (closedBall (0 : E) φ.rOut)).prod (μ.restrict Vz)) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hprod_u₀
  have houter : ∫ x in Vz,
      ε⁻¹ * |(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) (x + ε • z) -
        (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u) x| ∂μ ≤
      ∫ x in Vz, ε⁻¹ * ∫ t in closedBall (0 : E) φ.rOut,
        φ.normed μ t * |u₀ (x - t + ε • z) - u₀ (x - t)| ∂μ ∂μ := by
    refine setIntegral_mono_on hconv_on_Vz (hprod_u₀.integral_prod_left.const_mul _) hVz
      fun x hx ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hε.le)
    refine (hconv_sub x hx).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_closedBall fun t ht ↦ ?_
    have h1 : x - t ∈ Ω := hsub t ht hx.1
    have h2 : x - t + ε • z ∈ Ω := by
      have hxt := hsub t ht hx.2
      simpa only [add_sub_right_comm] using hxt
    dsimp only [u₀]
    rw [indicator_of_mem h2, indicator_of_mem h1]
  refine houter.trans ?_
  rw [integral_const_mul, integral_integral_swap hprod_u₀]
  have hinner_bd : ∀ t ∈ closedBall (0 : E) φ.rOut,
      ∫ x in Vz, φ.normed μ t * |u₀ (x - t + ε • z) - u₀ (x - t)| ∂μ ≤
        φ.normed μ t * ∫ y in Ωz, |u (y + ε • z) - u y| ∂μ := fun t ht ↦ by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hρ_nn t)
    have hmap : MapsTo (fun x ↦ x - t) Vz Ωz := fun x hx ↦
      ⟨hsub t ht hx.1, by simpa only [mem_preimage, add_sub_right_comm] using hsub t ht hx.2⟩
    have hu₀_eq : EqOn (fun x ↦ |u₀ (x - t + ε • z) - u₀ (x - t)|)
        (fun x ↦ |u (x - t + ε • z) - u (x - t)|) Vz := fun x hx ↦ by
      have h1 : x - t ∈ Ω := hsub t ht hx.1
      have h2 : x - t + ε • z ∈ Ω := by
        simpa only [add_sub_right_comm] using hsub t ht hx.2
      dsimp only [u₀]
      rw [indicator_of_mem h2, indicator_of_mem h1]
    rw [setIntegral_congr_fun hVz hu₀_eq]
    have htr : ∫ x in Vz, |u (x - t + ε • z) - u (x - t)| ∂μ =
        ∫ y in (fun x ↦ x - t) '' Vz, |u (y + ε • z) - u y| ∂μ := by
      rw [← (measurePreserving_sub_right μ t).setIntegral_image_emb
        (Homeomorph.subRight t).measurableEmbedding (fun y ↦ |u (y + ε • z) - u y|) Vz]
    rw [htr]
    exact setIntegral_mono_set
      ((hu_on_Ωz.const_mul ε |>.congr (.of_forall fun y ↦ by
        dsimp only
        rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul])))
      (.of_forall fun _ ↦ abs_nonneg _) hmap.image_subset.eventuallySubset
  have hleft_int : Integrable (fun t ↦
      ∫ x in Vz, φ.normed μ t * |u₀ (x - t + ε • z) - u₀ (x - t)| ∂μ)
      (μ.restrict (closedBall (0 : E) φ.rOut)) := hprod_swap.integral_prod_left
  have hright_int : Integrable (fun t ↦ φ.normed μ t * ∫ y in Ωz, |u (y + ε • z) - u y| ∂μ)
      (μ.restrict (closedBall (0 : E) φ.rOut)) := hρ_int.integrableOn.mul_const _
  calc ε⁻¹ * ∫ t in closedBall (0 : E) φ.rOut,
        ∫ x in Vz, φ.normed μ t * |u₀ (x - t + ε • z) - u₀ (x - t)| ∂μ ∂μ
      ≤ ε⁻¹ * ∫ t in closedBall (0 : E) φ.rOut,
          φ.normed μ t * ∫ y in Ωz, |u (y + ε • z) - u y| ∂μ ∂μ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hleft_int hright_int measurableSet_closedBall hinner_bd)
          (inv_nonneg.2 hε.le)
    _ = ε⁻¹ * ((∫ t in closedBall (0 : E) φ.rOut, φ.normed μ t ∂μ) *
          ∫ y in Ωz, |u (y + ε • z) - u y| ∂μ) := by
        rw [integral_mul_const]
    _ = ε⁻¹ * (1 * ∫ y in Ωz, |u (y + ε • z) - u y| ∂μ) := by
        congr 2
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ hρ_supp t ht), hρ_one]
    _ = ∫ x in Ωz, ε⁻¹ * |u (x + ε • z) - u x| ∂μ := by
        rw [one_mul, ← integral_const_mul]

end ContDiffBump
