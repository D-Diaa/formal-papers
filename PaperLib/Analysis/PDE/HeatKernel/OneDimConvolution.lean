/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# One-Dimensional Scalar Heat-Kernel Convolution Calculus

This module develops one-dimensional Gaussian heat-kernel convolution calculus for
`TauCeti.heatKernel` on $\mathbb{R}$, parametric differentiation under spatial kernel integrals,
joint $C^2$ regularity, pointwise satisfaction of the 1D heat and advection--diffusion equations,
global $L^1(\mathbb{R})$ integrability, distributional total-variation contraction, quantitative
$O(\sqrt{s})$ convergence for $\mathrm{BV}$ data, and strong $L^1(\mathbb{R})$ approximation of
the identity under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.spaceKernelIntegral`: parametric spatial kernel integral
  $\int_{\mathbb{R}} g(y) \cdot \varphi(p - (0, y))\,\mathrm{d}y$ with Banach codomain.

## Main results

* `PaperLib.Analysis.PDE.spaceKernelIntegral_apply`,
  `PaperLib.Analysis.PDE.integrable_spaceKernel_of_bound`,
  `PaperLib.Analysis.PDE.continuousOn_spaceKernelIntegral`,
  `PaperLib.Analysis.PDE.hasFDerivAt_spaceKernelIntegral`:
  integrability, continuity, and Fréchet differentiation under the parametric kernel integral.
* `PaperLib.Analysis.PDE.heatKernel_real_eq`,
  `PaperLib.Analysis.PDE.hasDerivAt_heatKernel_real_space`,
  `PaperLib.Analysis.PDE.hasDerivAt_heatKernel_real_time`,
  `PaperLib.Analysis.PDE.heatKernel_convolution_eq_integral`,
  `PaperLib.Analysis.PDE.heatKernel_convolution_eq_integral_one`,
  `PaperLib.Analysis.PDE.contDiffOn_heatKernel_uncurry`,
  `PaperLib.Analysis.PDE.contDiffOn_two_spaceKernelIntegral_heatKernel`,
  `PaperLib.Analysis.PDE.contDiffOn_heatKernel_convolution_shift`,
  `PaperLib.Analysis.PDE.contDiffOn_heatKernel_convolution`,
  `PaperLib.Analysis.PDE.hasDerivAt_heatKernel_convolution_space`,
  `PaperLib.Analysis.PDE.hasDerivAt_deriv_heatKernel_convolution_space`,
  `PaperLib.Analysis.PDE.hasDerivAt_heatKernel_convolution_time_shift`,
  `PaperLib.Analysis.PDE.pde_heatKernel_convolution_shift`,
  `PaperLib.Analysis.PDE.pde_heatKernel_convolution`:
  1D Gaussian heat-kernel calculus, joint $C^2$ regularity, and parabolic PDE satisfaction.
* `PaperLib.Analysis.PDE.integrable_prod_heatKernel_shear`,
  `PaperLib.Analysis.PDE.integrable_heatKernel_convolution`,
  `PaperLib.Analysis.PDE.distributionalTV_heatKernel_convolution_coord_le`,
  `PaperLib.Analysis.PDE.distributionalTV_heatKernel_convolution_le`,
  `PaperLib.Analysis.PDE.integral_abs_id_mul_heatKernel_one_pos`,
  `PaperLib.Analysis.PDE.eLpNorm_heatKernel_convolution_coord_sub_le`,
  `PaperLib.Analysis.PDE.eLpNorm_heatKernel_convolution_sub_le`,
  `PaperLib.Analysis.PDE.tendsto_eLpNorm_heatKernel_convolution_shift_sub`,
  `PaperLib.Analysis.PDE.tendsto_eLpNorm_heatKernel_convolution_sub`:
  $L^1(\mathbb{R})$ integrability, $\mathrm{TV}$ contraction, quantitative $O(\sqrt{s})$
  convergence, and strong $L^1(\mathbb{R})$ limit as $t \to 0^+$.

## References

* E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge University Press, 1989.
* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47, American Mathematical Society, 2012.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14,
  American Mathematical Society, 2001.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*,
  Princeton University Press, 1971.
-/

public section

namespace PaperLib.Analysis.PDE

open Filter MeasureTheory
open TauCeti (heatKernel)
open scoped RealInnerProductSpace ENNReal ContDiff Convolution Topology

/-! ### Section 1: Parametric Spatial Kernel Convolution -/

section ParametricKernelIntegral

/-- Parametric spatial kernel integral $\int_{\mathbb{R}} g(y)\,\varphi(p - (0, y))\,\mathrm{d}y$
evaluating a two-variable kernel $\varphi : \mathbb{R} \times \mathbb{R} \to F$ against a
scalar profile $g : \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def spaceKernelIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → ℝ) (φ : ℝ × ℝ → F) (p : ℝ × ℝ) : F :=
  ∫ y : ℝ, g y • φ (p - (0, y))

/-- Pointwise evaluation formula for `spaceKernelIntegral`. -/
lemma spaceKernelIntegral_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → ℝ) (φ : ℝ × ℝ → F) (p : ℝ × ℝ) :
    spaceKernelIntegral g φ p = ∫ y : ℝ, g y • φ (p - (0, y)) := rfl

private lemma prod_sub_zero_left (p : ℝ × ℝ) (y : ℝ) : p - (0, y) = (p.fst, p.snd - y) := by
  ext <;> simp

/-- Pointwise slice integrability of $y \mapsto g(y)\,\varphi(p - (0, y))$ for
$g \in L^1(\mathbb{R})$ when $\varphi$ is continuous on $(0, \infty) \times \mathbb{R}$ and
bounded on the horizontal line $s = p_1 > 0$. -/
theorem integrable_spaceKernel_of_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → ℝ} (hg : Integrable g volume) {φ : ℝ × ℝ → F}
    (hφ : ContinuousOn φ (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    {p : ℝ × ℝ} (hp : 0 < p.fst) {M : ℝ} (hM : ∀ z : ℝ, ‖φ (p.fst, z)‖ ≤ M) :
    Integrable (fun y : ℝ ↦ g y • φ (p - (0, y))) volume := by
  have hc : Continuous (fun y : ℝ ↦ φ (p - (0, y))) :=
    hφ.comp_continuous (continuous_const.sub (continuous_const.prodMk continuous_id))
      fun y ↦ ⟨by simpa using hp, trivial⟩
  refine Integrable.mono' (hg.norm.const_mul (max M 0))
    (hg.aestronglyMeasurable.smul hc.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul, prod_sub_zero_left, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM (p.snd - y)).trans (le_max_left M 0)) (norm_nonneg (g y))

/-- Joint continuity of `spaceKernelIntegral g φ` on $(0, \infty) \times \mathbb{R}$ under local
uniform bounds on closed strips $[a, b] \times \mathbb{R}$. -/
theorem continuousOn_spaceKernelIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → ℝ} (hg : Integrable g volume) {φ : ℝ × ℝ → F}
    (hφ : ContinuousOn φ (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    (hbnd : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ∃ M : ℝ, ∀ s ∈ Set.Icc a b, ∀ z : ℝ, ‖φ (s, z)‖ ≤ M) :
    ContinuousOn (spaceKernelIntegral g φ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro p₀ hp₀
  have hs₀ : 0 < p₀.fst := hp₀.1
  obtain ⟨M, hM⟩ := hbnd (half_pos hs₀) (by linarith : p₀.fst / 2 ≤ 2 * p₀.fst)
  have hmem : Set.Ioo (p₀.fst / 2) (2 * p₀.fst) ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 p₀ :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, trivial⟩
  refine ContinuousAt.continuousWithinAt (MeasureTheory.continuousAt_of_dominated
    (bound := fun y ↦ max M 0 * ‖g y‖) ?_ ?_ (hg.norm.const_mul _) ?_)
  · filter_upwards [hmem] with p hp
    exact (integrable_spaceKernel_of_bound hg hφ (lt_trans (half_pos hs₀) hp.1.1)
      fun z ↦ hM p.fst ⟨hp.1.1.le, hp.1.2.le⟩ z).aestronglyMeasurable
  · filter_upwards [hmem] with p hp
    exact Eventually.of_forall fun y ↦ by
      rw [norm_smul, prod_sub_zero_left, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hM p.fst ⟨hp.1.1.le, hp.1.2.le⟩ (p.snd - y)).trans (le_max_left M 0))
        (norm_nonneg (g y))
  · exact Eventually.of_forall fun y ↦ continuousAt_const.smul
      ((hφ.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        ⟨by simpa using hs₀, trivial⟩)).comp
          (continuous_id.sub continuous_const).continuousAt)

/-- Fréchet differentiability under the integral sign for `spaceKernelIntegral g φ` on
$(0, \infty) \times \mathbb{R}$. -/
theorem hasFDerivAt_spaceKernelIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → ℝ} (hg : Integrable g volume) {φ : ℝ × ℝ → F}
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    (hφ'_cont : ContinuousOn (fderiv ℝ φ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    (hbnd₀ : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ∃ M : ℝ, ∀ s ∈ Set.Icc a b, ∀ z : ℝ, ‖φ (s, z)‖ ≤ M)
    (hbnd₁ : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ∃ M : ℝ, ∀ s ∈ Set.Icc a b, ∀ z : ℝ, ‖fderiv ℝ φ (s, z)‖ ≤ M)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :
    HasFDerivAt (spaceKernelIntegral g φ) (spaceKernelIntegral g (fderiv ℝ φ) p₀) p₀ := by
  have hs₀ : 0 < p₀.fst := hp₀.1
  have hφ_cont : ContinuousOn φ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := hφ_diff.continuousOn
  obtain ⟨M₀, hM₀⟩ := hbnd₀ (half_pos hs₀) (by linarith : p₀.fst / 2 ≤ 2 * p₀.fst)
  obtain ⟨M₁, hM₁⟩ := hbnd₁ (half_pos hs₀) (by linarith : p₀.fst / 2 ≤ 2 * p₀.fst)
  let S := Set.Ioo (p₀.fst / 2) (2 * p₀.fst) ×ˢ (Set.univ : Set ℝ)
  have hS : S ∈ 𝓝 p₀ :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, trivial⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := S)
    (F := fun p y ↦ g y • φ (p - (0, y)))
    (F' := fun p y ↦ g y • fderiv ℝ φ (p - (0, y)))
    (bound := fun y ↦ max M₁ 0 * ‖g y‖) hS ?_ ?_ ?_ ?_ (hg.norm.const_mul _) ?_
  · filter_upwards [hS] with p hp
    exact (integrable_spaceKernel_of_bound hg hφ_cont (lt_trans (half_pos hs₀) hp.1.1)
      fun z ↦ hM₀ p.fst ⟨hp.1.1.le, hp.1.2.le⟩ z).aestronglyMeasurable
  · exact integrable_spaceKernel_of_bound hg hφ_cont hs₀
      fun z ↦ hM₀ p₀.fst ⟨by linarith, by linarith⟩ z
  · exact (integrable_spaceKernel_of_bound hg hφ'_cont hs₀
      fun z ↦ hM₁ p₀.fst ⟨by linarith, by linarith⟩ z).aestronglyMeasurable
  · exact Eventually.of_forall fun y p hp ↦ by
      rw [norm_smul, prod_sub_zero_left, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hM₁ p.fst ⟨hp.1.1.le, hp.1.2.le⟩ (p.snd - y)).trans (le_max_left M₁ 0))
        (norm_nonneg (g y))
  · exact Eventually.of_forall fun y p hp ↦ by
      have hq : p - (0, y) ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) :=
        ⟨by simpa using lt_trans (half_pos hs₀) hp.1.1, trivial⟩
      have hd := (hφ_diff.differentiableAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hq)).hasFDerivAt
      simpa [Function.comp_def, Pi.smul_def] using
        (hd.comp p ((hasFDerivAt_id p).sub_const (0, y))).const_smul (g y)

end ParametricKernelIntegral

/-! ### Section 2: One-Dimensional Heat-Kernel Calculus, $C^2$ Regularity, and Parabolic PDE -/

section HeatKernelCalculus

private noncomputable abbrev hkUncurry : ℝ × ℝ → ℝ :=
  Function.uncurry (heatKernel : ℝ → ℝ → ℝ)

/-- Explicit formula for the one-dimensional Gaussian heat kernel `TauCeti.heatKernel s z` for
$s > 0$. -/
theorem heatKernel_real_eq {s : ℝ} (hs : 0 < s) (z : ℝ) :
    TauCeti.heatKernel s z =
      (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-z ^ 2 / (4 * s)) := by
  rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs,
    neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]

private noncomputable def hkDeriv1 (s z : ℝ) : ℝ := -(z / (2 * s)) * heatKernel s z

private noncomputable def hkDeriv2 (s z : ℝ) : ℝ :=
  (z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹) * heatKernel s z

/-- Exact spatial derivative of `TauCeti.heatKernel s` on $\mathbb{R}$ for $s > 0$. -/
theorem hasDerivAt_heatKernel_real_space {s : ℝ} (hs : 0 < s) (z : ℝ) :
    HasDerivAt (TauCeti.heatKernel s) (-(z / (2 * s)) * TauCeti.heatKernel s z) z := by
  have heq : TauCeti.heatKernel s =
      fun w : ℝ ↦ (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-w ^ 2 / (4 * s)) :=
    funext (heatKernel_real_eq hs)
  rw [heq]
  have h1 : HasDerivAt (fun w : ℝ ↦ -w ^ 2 / (4 * s)) (-(z / (2 * s))) z := by
    refine (((hasDerivAt_pow 2 z).neg).div_const (4 * s)).congr_deriv ?_
    have hs_ne : s ≠ 0 := hs.ne'
    field_simp
    ring
  refine ((h1.exp).const_mul (Real.sqrt (4 * Real.pi * s))⁻¹).congr_deriv ?_
  dsimp only
  ring

private lemma hasDerivAt_hkDeriv1_space {s : ℝ} (hs : 0 < s) (z : ℝ) :
    HasDerivAt (hkDeriv1 s) (hkDeriv2 s z) z := by
  have hc : HasDerivAt (fun w : ℝ ↦ -(w / (2 * s))) (-(2 * s)⁻¹) z := by
    refine (((hasDerivAt_id z).div_const (2 * s)).neg).congr_deriv ?_
    rw [one_div]
  refine (hc.mul (hasDerivAt_heatKernel_real_space hs z)).congr_deriv ?_
  dsimp only [hkDeriv2]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp
  ring

/-- Exact time derivative of $r \mapsto \mathrm{heatKernel}\;r\;z$ on $\mathbb{R}$ for $s > 0$. -/
theorem hasDerivAt_heatKernel_real_time {s : ℝ} (hs : 0 < s) (z : ℝ) :
    HasDerivAt (fun r : ℝ ↦ TauCeti.heatKernel r z)
      ((z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹) * TauCeti.heatKernel s z) s := by
  refine (TauCeti.hasDerivAt_heatKernel hs z).congr_deriv ?_
  rw [TauCeti.laplacian_heatKernel, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs,
    one_div]

/-- Integral representation $(K_s \star g)(w) = \int_{\mathbb{R}} K_s(w - y)\,g(y)\,\mathrm{d}y$
of one-dimensional heat-kernel convolution. -/
theorem heatKernel_convolution_eq_integral (s : ℝ) (g : ℝ → ℝ) (w : ℝ) :
    (TauCeti.heatKernel s ⋆ g) w = ∫ y : ℝ, TauCeti.heatKernel s (w - y) * g y := by
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simpa [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y : ℝ ↦ TauCeti.heatKernel s (w - y) * g y) volume w)

/-- Parabolic rescaled integral representation
$(K_s \star g)(x) = \int_{\mathbb{R}} K_1(z)\,g(x - \sqrt{s}\,z)\,\mathrm{d}z$ for $s > 0$. -/
theorem heatKernel_convolution_eq_integral_one {s : ℝ} (hs : 0 < s) (g : ℝ → ℝ) (x : ℝ) :
    (TauCeti.heatKernel s ⋆ g) x =
      ∫ z : ℝ, TauCeti.heatKernel 1 z * g (x - Real.sqrt s * z) := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hcomp := Measure.integral_comp_mul_left
    (fun z : ℝ ↦ heatKernel 1 z * g (x - Real.sqrt s * z)) (Real.sqrt s)⁻¹
  simp only [inv_inv, abs_of_pos hr, smul_eq_mul] at hcomp
  have hmul := congrArg ((Real.sqrt s)⁻¹ * ·) hcomp
  rw [← integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at hmul
  rw [← hmul, MeasureTheory.convolution_def]
  refine congrArg (integral volume) (funext fun y ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [TauCeti.heatKernel_eq_mul_heatKernel_one_smul hs.le y, Module.finrank_self, pow_one,
    smul_eq_mul, mul_inv_cancel_left₀ hr.ne', mul_assoc]

private lemma gaussian_poly_bound {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) {s : ℝ}
    (hsa : a ≤ s) (hsb : s ≤ b) (z : ℝ) :
    (1 + z ^ 4) * TauCeti.heatKernel s z ≤
      (Real.sqrt (4 * Real.pi * a))⁻¹ * (1 + 64 * b ^ 2) := by
  have hs : 0 < s := lt_of_lt_of_le ha hsa
  have hb0 : 0 < b := lt_of_lt_of_le ha hb
  rw [heatKernel_real_eq hs]
  have hpre : (Real.sqrt (4 * Real.pi * s))⁻¹ ≤ (Real.sqrt (4 * Real.pi * a))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
  have hexp_s : Real.exp (-z ^ 2 / (4 * s)) ≤ Real.exp (-z ^ 2 / (4 * b)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) (by linarith)
  have hsq : (z ^ 2 / (8 * b)) ^ 2 ≤ Real.exp (z ^ 2 / (4 * b)) := by
    have h1 : 0 ≤ z ^ 2 / (8 * b) := by positivity
    calc (z ^ 2 / (8 * b)) ^ 2 ≤ (z ^ 2 / (8 * b) + 1) ^ 2 := by nlinarith
      _ ≤ Real.exp (z ^ 2 / (8 * b)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (z ^ 2 / (8 * b))) 2
      _ = Real.exp (z ^ 2 / (4 * b)) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hz4 : z ^ 4 * Real.exp (-z ^ 2 / (4 * b)) ≤ 64 * b ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg (-z ^ 2 / (4 * b)))
    rw [← Real.exp_add, show z ^ 2 / (4 * b) + -z ^ 2 / (4 * b) = 0 by ring, Real.exp_zero,
      show (z ^ 2 / (8 * b)) ^ 2 = z ^ 4 / (64 * b ^ 2) by ring, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)] at hmul
    linarith
  have hcomb : (1 + z ^ 4) * Real.exp (-z ^ 2 / (4 * s)) ≤ 1 + 64 * b ^ 2 := by
    calc (1 + z ^ 4) * Real.exp (-z ^ 2 / (4 * s))
        ≤ (1 + z ^ 4) * Real.exp (-z ^ 2 / (4 * b)) :=
          mul_le_mul_of_nonneg_left hexp_s (by positivity)
      _ = Real.exp (-z ^ 2 / (4 * b)) + z ^ 4 * Real.exp (-z ^ 2 / (4 * b)) := by ring
      _ ≤ 1 + 64 * b ^ 2 := add_le_add (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (by positivity))) hz4
  calc (1 + z ^ 4) * ((Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-z ^ 2 / (4 * s)))
      = (Real.sqrt (4 * Real.pi * s))⁻¹ * ((1 + z ^ 4) * Real.exp (-z ^ 2 / (4 * s))) := by ring
    _ ≤ (Real.sqrt (4 * Real.pi * a))⁻¹ * (1 + 64 * b ^ 2) :=
        mul_le_mul hpre hcomb (by positivity) (by positivity)

private lemma abs_pow_le_one_add_pow_four {k : ℕ} (hk : k ≤ 4) (z : ℝ) :
    |z| ^ k ≤ 1 + z ^ 4 := by
  have hz4 : |z| ^ 4 = z ^ 4 := Even.pow_abs (by decide) z
  rcases le_total |z| 1 with hle | hge
  · linarith [pow_le_one₀ (n := k) (abs_nonneg z) hle, Even.pow_nonneg (by decide : Even 4) z]
  · exact (pow_le_pow_right₀ hge hk).trans (by linarith [hz4])

private lemma fderiv_prod_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ × ℝ → F} {q : ℝ × ℝ} (hd : DifferentiableAt ℝ φ q) :
    fderiv ℝ φ q =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (fun r ↦ φ (r, q.snd)) q.fst) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (fun r ↦ φ (q.fst, r)) q.snd) := by
  have h1 : deriv (fun r ↦ φ (r, q.snd)) q.fst = fderiv ℝ φ q (1, 0) :=
    (hd.hasFDerivAt.comp_hasDerivAt q.fst
      ((hasDerivAt_id q.fst).prodMk (hasDerivAt_const q.fst q.snd))).deriv
  have h2 : deriv (fun r ↦ φ (q.fst, r)) q.snd = fderiv ℝ φ q (0, 1) :=
    (hd.hasFDerivAt.comp_hasDerivAt q.snd
      ((hasDerivAt_const q.snd q.fst).prodMk (hasDerivAt_id q.snd))).deriv
  ext <;> simp [h1, h2]

/-- Joint $C^n$ regularity on $(0, \infty) \times \mathbb{R}$ of the uncurried one-dimensional
heat kernel $(s, z) \mapsto \mathrm{heatKernel}\;s\;z$ for every order $n$. -/
theorem contDiffOn_heatKernel_uncurry {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (Function.uncurry (TauCeti.heatKernel : ℝ → ℝ → ℝ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let U := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)
  have h4pi : ∀ q ∈ U, 4 * Real.pi * q.fst ≠ 0 := fun q hq ↦
    ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) hq.1)
  have hsqrt : ∀ q ∈ U, Real.sqrt (4 * Real.pi * q.fst) ≠ 0 := fun q hq ↦
    ne_of_gt (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hq.1))
  have h4q : ∀ q ∈ U, 4 * q.fst ≠ 0 := fun q hq ↦ ne_of_gt (mul_pos (by norm_num) hq.1)
  exact ((((contDiffOn_const.mul contDiffOn_fst).sqrt h4pi).inv hsqrt).mul
    (((contDiffOn_snd.pow 2).neg.div (contDiffOn_const.mul contDiffOn_fst) h4q).exp)).congr
    fun q hq ↦ heatKernel_real_eq hq.1 q.snd

private lemma abs_heatKernel_le_poly {s : ℝ} (hs : 0 < s) (z : ℝ) :
    |heatKernel s z| ≤ (1 + z ^ 4) * heatKernel s z := by
  have hg0 : 0 ≤ heatKernel s z := (TauCeti.heatKernel_pos hs z).le
  rw [abs_of_nonneg hg0]
  exact le_mul_of_one_le_left hg0 (le_add_of_nonneg_right (Even.pow_nonneg (by decide) z))

private lemma abs_hkDeriv1_le_poly {a : ℝ} (ha : 0 < a) {s : ℝ} (hsa : a ≤ s) (z : ℝ) :
    |hkDeriv1 s z| ≤ (2 * a)⁻¹ * ((1 + z ^ 4) * heatKernel s z) := by
  have hs : 0 < s := lt_of_lt_of_le ha hsa
  have hg0 : 0 ≤ heatKernel s z := (TauCeti.heatKernel_pos hs z).le
  have hz1 : |z| ≤ 1 + z ^ 4 := by simpa using abs_pow_le_one_add_pow_four (k := 1) (by decide) z
  rw [hkDeriv1, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * s),
    abs_of_nonneg hg0, div_eq_mul_inv, mul_comm |z|]
  have hinv : (2 * s)⁻¹ ≤ (2 * a)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hinv hz1 (abs_nonneg z) (by positivity))
    hg0).trans_eq (by ring)

private lemma abs_hkDeriv2_le_poly {a : ℝ} (ha : 0 < a) {s : ℝ} (hsa : a ≤ s) (z : ℝ) :
    |hkDeriv2 s z| ≤ ((4 * a ^ 2)⁻¹ + (2 * a)⁻¹) * ((1 + z ^ 4) * heatKernel s z) := by
  have hs : 0 < s := lt_of_lt_of_le ha hsa
  have hg0 : 0 ≤ heatKernel s z := (TauCeti.heatKernel_pos hs z).le
  have hz0 : 1 ≤ 1 + z ^ 4 := le_add_of_nonneg_right (Even.pow_nonneg (by decide) z)
  have hz2 : z ^ 2 ≤ 1 + z ^ 4 := by
    simpa [sq_abs] using abs_pow_le_one_add_pow_four (k := 2) (by decide) z
  rw [hkDeriv2, abs_mul, abs_of_nonneg hg0]
  have hinv1 : (2 * s)⁻¹ ≤ (2 * a)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have hinv2 : (4 * s ^ 2)⁻¹ ≤ (4 * a ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have hcoef : |z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹| ≤
      ((4 * a ^ 2)⁻¹ + (2 * a)⁻¹) * (1 + z ^ 4) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), div_eq_mul_inv,
      mul_comm (z ^ 2)]
    exact (add_le_add (mul_le_mul hinv2 hz2 (sq_nonneg z) (by positivity))
      (by simpa using mul_le_mul hinv1 hz0 zero_le_one (by positivity))).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right hcoef hg0).trans_eq (by ring)

private lemma fderiv_heatKernel_uncurry {q : ℝ × ℝ} (hq : 0 < q.fst) :
    fderiv ℝ hkUncurry q =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (hkDeriv2 q.fst q.snd) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (hkDeriv1 q.fst q.snd) := by
  have hd : DifferentiableAt ℝ hkUncurry q :=
    (contDiffOn_heatKernel_uncurry (n := 1)).differentiableOn one_ne_zero
      |>.differentiableAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩)
  rw [fderiv_prod_eq hd]
  simp [hkUncurry, Function.uncurry, hkDeriv1, hkDeriv2,
    (hasDerivAt_heatKernel_real_time hq q.snd).deriv,
    (hasDerivAt_heatKernel_real_space hq q.snd).deriv]

private lemma exists_bound_heatKernel_real {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    ∃ M : ℝ, ∀ s ∈ Set.Icc a b, ∀ z : ℝ, ‖hkUncurry (s, z)‖ ≤ M :=
  ⟨(Real.sqrt (4 * Real.pi * a))⁻¹ * (1 + 64 * b ^ 2), fun s hs z ↦ by
    rw [hkUncurry, Function.uncurry_apply_pair, Real.norm_eq_abs]
    exact (abs_heatKernel_le_poly (lt_of_lt_of_le ha hs.1) z).trans
      (gaussian_poly_bound ha hb hs.1 hs.2 z)⟩

private lemma exists_bound_fderiv_heatKernel_real {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    ∃ M : ℝ, ∀ s ∈ Set.Icc a b, ∀ z : ℝ, ‖fderiv ℝ hkUncurry (s, z)‖ ≤ M := by
  let P := (Real.sqrt (4 * Real.pi * a))⁻¹ * (1 + 64 * b ^ 2)
  refine ⟨‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ * (((4 * a ^ 2)⁻¹ + (2 * a)⁻¹) * P) +
    ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ * ((2 * a)⁻¹ * P), fun s hs z ↦ ?_⟩
  rw [fderiv_heatKernel_uncurry (lt_of_lt_of_le ha hs.1)]
  have hp := gaussian_poly_bound ha hb hs.1 hs.2 z
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_hkDeriv2_le_poly ha hs.1 z).trans
      (mul_le_mul_of_nonneg_left hp (by positivity))) (norm_nonneg _)
  · rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_hkDeriv1_le_poly ha hs.1 z).trans
      (mul_le_mul_of_nonneg_left hp (by positivity))) (norm_nonneg _)

private lemma exists_bound_fderiv2_heatKernel_real {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    ∃ M : ℝ, ∀ s ∈ Set.Icc a b, ∀ z : ℝ,
      ‖fderiv ℝ (fderiv ℝ hkUncurry) (s, z)‖ ≤ M := by
  let U := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let φ₁ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun q ↦
    L₁.smulRight (hkDeriv2 q.fst q.snd) + L₂.smulRight (hkDeriv1 q.fst q.snd)
  have heq : Set.EqOn (fderiv ℝ hkUncurry) φ₁ U := fun q hq ↦ fderiv_heatKernel_uncurry hq.1
  let P := (Real.sqrt (4 * Real.pi * a))⁻¹ * (1 + 64 * b ^ 2)
  let C1s := (2 * a ^ 2)⁻¹ + (2 * a)⁻¹ * ((4 * a ^ 2)⁻¹ + (2 * a)⁻¹) * 2
  let C2s := ((2 * a ^ 3)⁻¹ + (2 * a ^ 2)⁻¹) + ((4 * a ^ 2)⁻¹ + (2 * a)⁻¹) ^ 2 * 4
  let C2z := (2 * a ^ 2)⁻¹ + ((4 * a ^ 2)⁻¹ + (2 * a)⁻¹) * (2 * a)⁻¹ * 2
  let C1z := (4 * a ^ 2)⁻¹ + (2 * a)⁻¹
  refine ⟨‖L₁‖ * ((‖L₁‖ * C2s + ‖L₂‖ * C1s) * P) +
    ‖L₂‖ * ((‖L₁‖ * C2z + ‖L₂‖ * C1z) * P), fun s hs z ↦ ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
  have hopen : U ∈ 𝓝 (s, z) := (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs0, trivial⟩
  rw [(Filter.EventuallyEq.fderiv_eq (heq.eventuallyEq_of_mem hopen))]
  have hd_g1_s : HasDerivAt (fun r ↦ hkDeriv1 r z)
      ((z / (2 * s ^ 2)) * heatKernel s z + (-(z / (2 * s))) * hkDeriv2 s z) s := by
    have hd_c : HasDerivAt (fun r : ℝ ↦ -(z / (2 * r))) (z / (2 * s ^ 2)) s := by
      refine (((hasDerivAt_const s z).div ((hasDerivAt_id s).const_mul 2)
        (mul_ne_zero two_ne_zero hs0.ne')).neg).congr_deriv ?_
      dsimp only [id_eq]; have hs_ne : s ≠ 0 := hs0.ne'; field_simp; ring
    exact hd_c.mul (hasDerivAt_heatKernel_real_time hs0 z)
  have hd_g2_s : HasDerivAt (fun r ↦ hkDeriv2 r z)
      ((-z ^ 2 / (2 * s ^ 3) + (2 * s ^ 2)⁻¹) * heatKernel s z +
        (z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹) * hkDeriv2 s z) s := by
    have hd_c : HasDerivAt (fun r : ℝ ↦ z ^ 2 / (4 * r ^ 2) - (2 * r)⁻¹)
        (-z ^ 2 / (2 * s ^ 3) + (2 * s ^ 2)⁻¹) s := by
      have hd1 := (hasDerivAt_const s (z ^ 2)).div ((hasDerivAt_pow 2 s).const_mul 4)
        (by positivity : (4 : ℝ) * s ^ 2 ≠ 0)
      have hd2 := ((hasDerivAt_id s).const_mul 2).inv (mul_ne_zero two_ne_zero hs0.ne')
      refine (hd1.sub hd2).congr_deriv ?_
      dsimp only [id_eq]; have hs_ne : s ≠ 0 := hs0.ne'; field_simp; ring
    exact hd_c.mul (hasDerivAt_heatKernel_real_time hs0 z)
  have hd_g2_z : HasDerivAt (hkDeriv2 s) ((z / (2 * s ^ 2)) * heatKernel s z +
      (z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹) * hkDeriv1 s z) z :=
    ((((hasDerivAt_pow 2 z).div_const (4 * s ^ 2)).sub_const _).congr_deriv (by
      have hs_ne : s ≠ 0 := hs0.ne'; field_simp; ring)).mul
      (hasDerivAt_heatKernel_real_space hs0 z)
  have hdφ₁ : DifferentiableAt ℝ φ₁ (s, z) := by
    rcases (contDiffOn_succ_iff_fderiv_of_isOpen (n := 2) (isOpen_Ioi.prod isOpen_univ)).mp
        (contDiffOn_heatKernel_uncurry (n := 3)) with ⟨_, _, hcd⟩
    exact (hcd.congr heq.symm).differentiableOn two_ne_zero |>.differentiableAt hopen
  rw [fderiv_prod_eq hdφ₁]
  let S₁ := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ L₁
  let S₂ := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ L₂
  have hd1 : deriv (fun r ↦ φ₁ (r, z)) s =
      L₁.smulRight ((-z ^ 2 / (2 * s ^ 3) + (2 * s ^ 2)⁻¹) * heatKernel s z +
        (z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹) * hkDeriv2 s z) +
      L₂.smulRight ((z / (2 * s ^ 2)) * heatKernel s z + (-(z / (2 * s))) * hkDeriv2 s z) :=
    ((S₁.hasFDerivAt.comp_hasDerivAt s hd_g2_s).add
      (S₂.hasFDerivAt.comp_hasDerivAt s hd_g1_s)).deriv
  have hd2 : deriv (fun r ↦ φ₁ (s, r)) z =
      L₁.smulRight ((z / (2 * s ^ 2)) * heatKernel s z +
        (z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹) * hkDeriv1 s z) + L₂.smulRight (hkDeriv2 s z) :=
    ((S₁.hasFDerivAt.comp_hasDerivAt z hd_g2_z).add
      (S₂.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_hkDeriv1_space hs0 z))).deriv
  rw [hd1, hd2]
  have hp := gaussian_poly_bound ha hb hs.1 hs.2 z
  have hg0 : 0 ≤ heatKernel s z := (TauCeti.heatKernel_pos hs0 z).le
  have hz0 : 1 ≤ 1 + z ^ 4 := le_add_of_nonneg_right (Even.pow_nonneg (by decide) z)
  have hz1 : |z| ≤ 1 + z ^ 4 := by simpa using abs_pow_le_one_add_pow_four (k := 1) (by decide) z
  have hz2 : z ^ 2 ≤ 1 + z ^ 4 := by
    simpa [sq_abs] using abs_pow_le_one_add_pow_four (k := 2) (by decide) z
  have hz3 : |z| * z ^ 2 ≤ 1 + z ^ 4 := by
    have h3 : |z| * z ^ 2 = |z| ^ 3 := by rw [← sq_abs]; ring
    exact h3.trans_le (abs_pow_le_one_add_pow_four (k := 3) (by decide) z)
  have hsa := hs.1
  have his1 : (2 * s)⁻¹ ≤ (2 * a)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have his2 : (2 * s ^ 2)⁻¹ ≤ (2 * a ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have his4 : (4 * s ^ 2)⁻¹ ≤ (4 * a ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have his3 : (2 * s ^ 3)⁻¹ ≤ (2 * a ^ 3)⁻¹ := inv_anti₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hsa 3) zero_le_two)
  have hb_c2 : |z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹| ≤
      ((4 * a ^ 2)⁻¹ + (2 * a)⁻¹) * (1 + z ^ 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), div_eq_mul_inv,
      mul_comm (z ^ 2)]
    have h1z : (2 * s)⁻¹ ≤ (2 * a)⁻¹ * (1 + z ^ 2) := by
      simpa using mul_le_mul his1 (le_add_of_nonneg_right (sq_nonneg z)) zero_le_one (by positivity)
    exact (add_le_add
      (mul_le_mul his4 (le_add_of_nonneg_left zero_le_one) (sq_nonneg z) (by positivity))
      h1z).trans_eq (by ring)
  have hb_d2s : |(-z ^ 2 / (2 * s ^ 3) + (2 * s ^ 2)⁻¹) * heatKernel s z +
      (z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹) * hkDeriv2 s z| ≤ C2s * P := by
    rw [hkDeriv2]
    have h1 : |-z ^ 2 / (2 * s ^ 3) + (2 * s ^ 2)⁻¹| ≤
        ((2 * a ^ 3)⁻¹ + (2 * a ^ 2)⁻¹) * (1 + z ^ 4) := by
      refine (abs_add_le _ _).trans ?_
      rw [neg_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        div_eq_mul_inv, mul_comm (z ^ 2)]
      exact (add_le_add (mul_le_mul his3 hz2 (sq_nonneg z) (by positivity))
        (by simpa using mul_le_mul his2 hz0 zero_le_one (by positivity))).trans_eq (by ring)
    have h2 : |(z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹) * (z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹)| ≤
        ((4 * a ^ 2)⁻¹ + (2 * a)⁻¹) ^ 2 * 4 * (1 + z ^ 4) := by
      rw [abs_mul]
      have hsq : (1 + z ^ 2) * (1 + z ^ 2) ≤ 4 * (1 + z ^ 4) := by nlinarith [hz2]
      exact (mul_le_mul hb_c2 hb_c2 (abs_nonneg _) (by positivity)).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg ((4 * a ^ 2)⁻¹ + (2 * a)⁻¹))])
    refine ((abs_add_le _ _).trans ?_).trans
      (mul_le_mul_of_nonneg_left hp (by dsimp [C2s]; positivity))
    rw [← mul_assoc, abs_mul, abs_mul, abs_of_nonneg hg0]
    exact (add_le_add (mul_le_mul_of_nonneg_right h1 hg0)
      (mul_le_mul_of_nonneg_right h2 hg0)).trans_eq (by dsimp [C2s]; ring)
  have hb_z2s : |z / (2 * s ^ 2)| ≤ (2 * a ^ 2)⁻¹ * (1 + z ^ 4) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s ^ 2), div_eq_mul_inv, mul_comm]
    exact mul_le_mul his2 hz1 (abs_nonneg z) (by positivity)
  have hb_prod : |z / (2 * s)| * |z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹| ≤
      (2 * a)⁻¹ * ((4 * a ^ 2)⁻¹ + (2 * a)⁻¹) * 2 * (1 + z ^ 4) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s), div_eq_mul_inv, mul_comm |z|]
    have hm : |z| * (1 + z ^ 2) ≤ 2 * (1 + z ^ 4) := by linarith [hz1, hz3]
    calc (2 * s)⁻¹ * |z| * |z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹|
        ≤ (2 * a)⁻¹ * |z| * (((4 * a ^ 2)⁻¹ + (2 * a)⁻¹) * (1 + z ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right his1 (abs_nonneg z)) hb_c2
            (abs_nonneg _) (by positivity)
      _ = (2 * a)⁻¹ * ((4 * a ^ 2)⁻¹ + (2 * a)⁻¹) * (|z| * (1 + z ^ 2)) := by ring
      _ ≤ (2 * a)⁻¹ * ((4 * a ^ 2)⁻¹ + (2 * a)⁻¹) * (2 * (1 + z ^ 4)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (2 * a)⁻¹ * ((4 * a ^ 2)⁻¹ + (2 * a)⁻¹) * 2 * (1 + z ^ 4) := by ring
  have hb_d1s : |(z / (2 * s ^ 2)) * heatKernel s z + (-(z / (2 * s))) * hkDeriv2 s z| ≤
      C1s * P := by
    rw [hkDeriv2]
    refine ((abs_add_le _ _).trans ?_).trans
      (mul_le_mul_of_nonneg_left hp (by dsimp [C1s]; positivity))
    rw [← mul_assoc, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hg0]
    exact (add_le_add (mul_le_mul_of_nonneg_right hb_z2s hg0)
      (mul_le_mul_of_nonneg_right hb_prod hg0)).trans_eq (by dsimp [C1s]; ring)
  have hb_d2z : |(z / (2 * s ^ 2)) * heatKernel s z +
      (z ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹) * hkDeriv1 s z| ≤ C2z * P := by
    rw [hkDeriv1]
    refine ((abs_add_le _ _).trans ?_).trans
      (mul_le_mul_of_nonneg_left hp (by dsimp [C2z]; positivity))
    rw [← mul_assoc, abs_mul, abs_mul, abs_mul, abs_neg, mul_comm |z ^ 2 / _ - _|,
      abs_of_nonneg hg0]
    exact (add_le_add (mul_le_mul_of_nonneg_right hb_z2s hg0)
      (mul_le_mul_of_nonneg_right hb_prod hg0)).trans_eq (by dsimp [C2z]; ring)
  have hb_d1z : |hkDeriv2 s z| ≤ C1z * P :=
    (abs_hkDeriv2_le_poly ha hsa z).trans (mul_le_mul_of_nonneg_left hp (by positivity))
  have hcomb : ∀ (L : (ℝ × ℝ) →L[ℝ] ℝ) (x y bx by' : ℝ),
      |x| ≤ bx → |y| ≤ by' →
      ‖L.smulRight (L₁.smulRight x + L₂.smulRight y)‖ ≤
        ‖L‖ * (‖L₁‖ * bx + ‖L₂‖ * by') := fun L x y bx by' hx hy ↦ by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg L)
    rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left hx (norm_nonneg L₁),
      mul_le_mul_of_nonneg_left hy (norm_nonneg L₂)]
  calc ‖L₁.smulRight _ + L₂.smulRight _‖
      ≤ ‖L₁.smulRight _‖ + ‖L₂.smulRight _‖ := norm_add_le _ _
    _ ≤ ‖L₁‖ * (‖L₁‖ * (C2s * P) + ‖L₂‖ * (C1s * P)) +
        ‖L₂‖ * (‖L₁‖ * (C2z * P) + ‖L₂‖ * (C1z * P)) :=
          add_le_add (hcomb L₁ _ _ (C2s * P) (C1s * P) hb_d2s hb_d1s)
            (hcomb L₂ _ _ (C2z * P) (C1z * P) hb_d2z hb_d1z)
    _ = ‖L₁‖ * ((‖L₁‖ * C2s + ‖L₂‖ * C1s) * P) +
        ‖L₂‖ * ((‖L₁‖ * C2z + ‖L₂‖ * C1z) * P) := by ring

/-- Joint $C^2$ regularity on $(0, \infty) \times \mathbb{R}$ of the parametric heat-kernel
convolution `spaceKernelIntegral g (Function.uncurry TauCeti.heatKernel)` for
$g \in L^1(\mathbb{R})$. -/
theorem contDiffOn_two_spaceKernelIntegral_heatKernel {g : ℝ → ℝ}
    (hg : Integrable g volume) :
    ContDiffOn ℝ 2
      (spaceKernelIntegral g (Function.uncurry (TauCeti.heatKernel : ℝ → ℝ → ℝ)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let U := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)
  have hopen : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hcd := contDiffOn_heatKernel_uncurry (n := 3)
  rcases (contDiffOn_succ_iff_fderiv_of_isOpen (n := 2) hopen).mp hcd with ⟨h1_diff, _, h1_cd⟩
  rcases (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hopen).mp h1_cd with ⟨h2_diff, _, h2_cd⟩
  have h3 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hopen).mp h2_cd
  have hf1 : ∀ p ∈ U, HasFDerivAt (spaceKernelIntegral g hkUncurry)
      (spaceKernelIntegral g (fderiv ℝ hkUncurry) p) p :=
    fun p hp ↦ hasFDerivAt_spaceKernelIntegral hg h1_diff h2_diff.continuousOn
      exists_bound_heatKernel_real exists_bound_fderiv_heatKernel_real hp
  have hf2 : ∀ p ∈ U, HasFDerivAt (spaceKernelIntegral g (fderiv ℝ hkUncurry))
      (spaceKernelIntegral g (fderiv ℝ (fderiv ℝ hkUncurry)) p) p :=
    fun p hp ↦ hasFDerivAt_spaceKernelIntegral hg h2_diff h3.1.continuousOn
      exists_bound_fderiv_heatKernel_real exists_bound_fderiv2_heatKernel_real hp
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hopen).mpr ⟨fun p hp ↦
    (hf1 p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hopen).mpr ⟨fun p hp ↦
    (hf2 p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩).congr
    fun p hp ↦ (hf1 p hp).fderiv
  exact (contDiffOn_zero.mpr (continuousOn_spaceKernelIntegral hg h3.1.continuousOn
    exists_bound_fderiv2_heatKernel_real)).congr fun p hp ↦ (hf2 p hp).fderiv

/-- Joint $C^2$ regularity on $(0, \infty) \times \mathbb{R}$ of the shifted heat convolution
$p \mapsto (\mathrm{heatKernel}\;(\varepsilon p_1) \star g)(p_2 + c p_1)$ for $\varepsilon > 0$,
$c \in \mathbb{R}$, and $g \in L^1(\mathbb{R})$. -/
theorem contDiffOn_heatKernel_convolution_shift {ε : ℝ} (hε : 0 < ε) (c : ℝ)
    {g : ℝ → ℝ} (hg : Integrable g volume) :
    ContDiffOn ℝ 2
      (fun p : ℝ × ℝ ↦ (TauCeti.heatKernel (ε * p.fst) ⋆ g) (p.snd + c * p.fst))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let U := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)
  have hsh : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (ε * p.fst, p.snd + c * p.fst)) :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.add (contDiff_const.mul contDiff_fst))
  refine ((contDiffOn_two_spaceKernelIntegral_heatKernel hg).comp
    (hsh.contDiffOn (s := U)) fun p hp ↦ ⟨mul_pos hε hp.1, trivial⟩).congr fun p _ ↦ ?_
  rw [heatKernel_convolution_eq_integral]
  simp only [Function.comp_apply, spaceKernelIntegral, prod_sub_zero_left,
    Function.uncurry_apply_pair, smul_eq_mul, mul_comm]

/-- Joint $C^2$ regularity on $(0, \infty) \times \mathbb{R}$ of the unshifted heat convolution
$p \mapsto (\mathrm{heatKernel}\;(\varepsilon p_1) \star g)(p_2)$ for $\varepsilon > 0$ and
$g \in L^1(\mathbb{R})$. -/
theorem contDiffOn_heatKernel_convolution {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → ℝ} (hg : Integrable g volume) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (TauCeti.heatKernel (ε * p.fst) ⋆ g) p.snd)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  simpa [zero_mul, add_zero] using contDiffOn_heatKernel_convolution_shift hε 0 hg

private lemma continuous_hkDeriv1 (s : ℝ) : Continuous (hkDeriv1 s) :=
  (continuous_id.div_const _).neg.mul (TauCeti.contDiff_heatKernel (k := 0) s).continuous

private lemma continuous_hkDeriv2 (s : ℝ) : Continuous (hkDeriv2 s) :=
  (((continuous_id.pow 2).div_const _).sub continuous_const).mul
    (TauCeti.contDiff_heatKernel (k := 0) s).continuous

private lemma hasDerivAt_space_conv {g k k' : ℝ → ℝ} (hg : Integrable g volume)
    (hk : Continuous k) (hk' : Continuous k')
    {B₀ B₁ : ℝ} (hb₀ : ∀ z, |k z| ≤ B₀) (hb₁ : ∀ z, |k' z| ≤ B₁)
    (hd : ∀ z, HasDerivAt k (k' z) z) (w : ℝ) :
    HasDerivAt (fun z ↦ ∫ y, k (z - y) * g y) (∫ y, k' (w - y) * g y) w := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (s := Set.univ)
    (F := fun z y ↦ k (z - y) * g y) (F' := fun z y ↦ k' (z - y) * g y) Filter.univ_mem
    (Eventually.of_forall fun _ ↦
      (hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable)
    (Integrable.mono' (hg.norm.const_mul (max B₀ 0))
      ((hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hb₀ _).trans (le_max_left _ 0)) (abs_nonneg _)))
    ((hk'.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (Eventually.of_forall fun y z _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hb₁ _).trans (le_max_left _ 0)) (abs_nonneg _))
    (hg.norm.const_mul (max B₁ 0)) (Eventually.of_forall fun y z _ ↦ by
      simpa [mul_one] using ((hd (z - y)).comp z ((hasDerivAt_id' z).sub_const y)).mul_const
        (g y))).2

/-- Exact first spatial derivative of `TauCeti.heatKernel s ⋆ g` for $s > 0$ and
$g \in L^1(\mathbb{R})$. -/
theorem hasDerivAt_heatKernel_convolution_space {g : ℝ → ℝ} (hg : Integrable g volume)
    {s : ℝ} (hs : 0 < s) (w : ℝ) :
    HasDerivAt (TauCeti.heatKernel s ⋆ g)
      (∫ y : ℝ, (-((w - y) / (2 * s)) * TauCeti.heatKernel s (w - y)) * g y) w := by
  rw [funext (heatKernel_convolution_eq_integral s g)]
  exact hasDerivAt_space_conv hg (TauCeti.contDiff_heatKernel (k := 0) s).continuous
    (continuous_hkDeriv1 s)
    (fun z ↦ (abs_heatKernel_le_poly hs z).trans (gaussian_poly_bound hs le_rfl le_rfl le_rfl z))
    (fun z ↦ (abs_hkDeriv1_le_poly hs le_rfl z).trans
      (mul_le_mul_of_nonneg_left (gaussian_poly_bound hs le_rfl le_rfl le_rfl z) (by positivity)))
    (hasDerivAt_heatKernel_real_space hs) w

/-- Exact second spatial derivative of `TauCeti.heatKernel s ⋆ g` for $s > 0$ and
$g \in L^1(\mathbb{R})$. -/
theorem hasDerivAt_deriv_heatKernel_convolution_space {g : ℝ → ℝ} (hg : Integrable g volume)
    {s : ℝ} (hs : 0 < s) (w : ℝ) :
    HasDerivAt (deriv (TauCeti.heatKernel s ⋆ g))
      (∫ y : ℝ, (((w - y) ^ 2 / (4 * s ^ 2) - (2 * s)⁻¹) *
        TauCeti.heatKernel s (w - y)) * g y) w := by
  rw [funext fun z ↦ (hasDerivAt_heatKernel_convolution_space hg hs z).deriv]
  exact hasDerivAt_space_conv hg (continuous_hkDeriv1 s) (continuous_hkDeriv2 s)
    (fun z ↦ (abs_hkDeriv1_le_poly hs le_rfl z).trans
      (mul_le_mul_of_nonneg_left (gaussian_poly_bound hs le_rfl le_rfl le_rfl z) (by positivity)))
    (fun z ↦ (abs_hkDeriv2_le_poly hs le_rfl z).trans
      (mul_le_mul_of_nonneg_left (gaussian_poly_bound hs le_rfl le_rfl le_rfl z) (by positivity)))
    (hasDerivAt_hkDeriv1_space hs) w

/-- Exact time derivative of $s \mapsto (\mathrm{heatKernel}\;(\varepsilon s) \star g)(x + c s)$ at
$t > 0$ for $\varepsilon > 0$, $c \in \mathbb{R}$, and $g \in L^1(\mathbb{R})$. -/
theorem hasDerivAt_heatKernel_convolution_time_shift {ε : ℝ} (hε : 0 < ε) (c : ℝ)
    {g : ℝ → ℝ} (hg : Integrable g volume) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ (TauCeti.heatKernel (ε * s) ⋆ g) (x + c * s))
      (ε * (∫ y : ℝ, (((x + c * t - y) ^ 2 / (4 * (ε * t) ^ 2) - (2 * (ε * t))⁻¹) *
          TauCeti.heatKernel (ε * t) (x + c * t - y)) * g y) +
        c * (∫ y : ℝ, (-((x + c * t - y) / (2 * (ε * t))) *
          TauCeti.heatKernel (ε * t) (x + c * t - y)) * g y)) t := by
  let G := spaceKernelIntegral g hkUncurry
  rcases (contDiffOn_succ_iff_fderiv_of_isOpen (n := 2) (isOpen_Ioi.prod isOpen_univ)).mp
      (contDiffOn_heatKernel_uncurry (n := 3)) with ⟨h1_diff, _, h1_cd⟩
  have h2 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) (isOpen_Ioi.prod isOpen_univ)).mp
    h1_cd
  have hst : 0 < ε * t := mul_pos hε ht
  have hfG := hasFDerivAt_spaceKernelIntegral hg h1_diff h2.1.continuousOn
    exists_bound_heatKernel_real exists_bound_fderiv_heatKernel_real
    (p₀ := (ε * t, x + c * t)) ⟨hst, trivial⟩
  obtain ⟨M, hM⟩ := exists_bound_fderiv_heatKernel_real hst le_rfl
  have hint1 : Integrable
      (fun y ↦ g y • fderiv ℝ hkUncurry ((ε * t, x + c * t) - (0, y))) volume :=
    integrable_spaceKernel_of_bound hg h2.1.continuousOn hst
      fun z ↦ hM (ε * t) ⟨le_rfl, le_rfl⟩ z
  have hp1 : spaceKernelIntegral g (fderiv ℝ hkUncurry) (ε * t, x + c * t) (1, 0) =
      ∫ y, hkDeriv2 (ε * t) (x + c * t - y) * g y :=
    ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).integral_comp_comm hint1).symm.trans
      (congrArg (integral volume) (funext fun y ↦ by
        rw [prod_sub_zero_left, fderiv_heatKernel_uncurry (q := (ε * t, x + c * t - y)) hst]
        simp [mul_comm]))
  have hp2 : spaceKernelIntegral g (fderiv ℝ hkUncurry) (ε * t, x + c * t) (0, 1) =
      ∫ y, hkDeriv1 (ε * t) (x + c * t - y) * g y :=
    ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).integral_comp_comm hint1).symm.trans
      (congrArg (integral volume) (funext fun y ↦ by
        rw [prod_sub_zero_left, fderiv_heatKernel_uncurry (q := (ε * t, x + c * t - y)) hst]
        simp [mul_comm]))
  have hd_s : HasDerivAt (fun s ↦ (ε * s, x + c * s)) (ε, c) t :=
    (((hasDerivAt_id' t).const_mul ε).congr_deriv (mul_one ε)).prodMk
      (((hasDerivAt_id' t).const_mul c).const_add x |>.congr_deriv (mul_one c))
  have hsplit : (ε, c) = ε • ((1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hfun : (fun s ↦ (heatKernel (ε * s) ⋆ g) (x + c * s)) =
      G ∘ fun s ↦ (ε * s, x + c * s) := funext fun s ↦ by
    rw [Function.comp_apply, heatKernel_convolution_eq_integral]
    simp [G, spaceKernelIntegral, hkUncurry, mul_comm]
  rw [hfun]
  refine (hfG.comp_hasDerivAt t hd_s).congr_deriv ?_
  rw [hsplit, map_add, map_smul, map_smul, hp1, hp2, smul_eq_mul, smul_eq_mul]
  rfl

/-- Pointwise satisfaction of the 1D advection--diffusion PDE
$\partial_t u + c\,\partial_x u = \varepsilon\,\partial_{xx} u$ by
$u(s, y) = (\mathrm{heatKernel}\;(\varepsilon s) \star g)(y - c s)$ for $\varepsilon > 0$,
$t > 0$, $c, x \in \mathbb{R}$, and $g \in L^1(\mathbb{R})$. -/
theorem pde_heatKernel_convolution_shift {ε : ℝ} (hε : 0 < ε) (c : ℝ)
    {g : ℝ → ℝ} (hg : Integrable g volume) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ (TauCeti.heatKernel (ε * s) ⋆ g) (x - c * s)) t +
      c * deriv (fun y ↦ (TauCeti.heatKernel (ε * t) ⋆ g) (y - c * t)) x =
      ε * deriv (deriv (fun y ↦ (TauCeti.heatKernel (ε * t) ⋆ g) (y - c * t))) x := by
  have hst : 0 < ε * t := mul_pos hε ht
  have hdt : HasDerivAt (fun s ↦ (heatKernel (ε * s) ⋆ g) (x - c * s))
      (ε * (∫ y : ℝ, hkDeriv2 (ε * t) (x - c * t - y) * g y) -
        c * (∫ y : ℝ, hkDeriv1 (ε * t) (x - c * t - y) * g y)) t := by
    simpa [hkDeriv1, hkDeriv2, sub_eq_add_neg, neg_mul] using
      hasDerivAt_heatKernel_convolution_time_shift hε (-c) hg ht x
  have hdx1 : ∀ z : ℝ,
      HasDerivAt (fun y ↦ (heatKernel (ε * t) ⋆ g) (y - c * t))
        (∫ y : ℝ, hkDeriv1 (ε * t) (z - c * t - y) * g y) z := fun z ↦ by
    simpa [hkDeriv1, sub_eq_add_neg] using
      (hasDerivAt_heatKernel_convolution_space hg hst (z - c * t)).comp_add_const z (-(c * t))
  have hdx2 :
      HasDerivAt (deriv (fun y ↦ (heatKernel (ε * t) ⋆ g) (y - c * t)))
        (∫ y : ℝ, hkDeriv2 (ε * t) (x - c * t - y) * g y) x := by
    have hfun : deriv (fun y ↦ (heatKernel (ε * t) ⋆ g) (y - c * t)) =
        fun z ↦ deriv (heatKernel (ε * t) ⋆ g) (z - c * t) := funext fun z ↦ by
      rw [(hdx1 z).deriv, (hasDerivAt_heatKernel_convolution_space hg hst (z - c * t)).deriv]
      rfl
    rw [hfun]
    simpa [hkDeriv2, sub_eq_add_neg] using
      (hasDerivAt_deriv_heatKernel_convolution_space hg hst (x - c * t)).comp_add_const
        x (-(c * t))
  rw [hdt.deriv, (hdx1 x).deriv, hdx2.deriv]
  ring

/-- Pointwise satisfaction of the 1D heat equation
$\partial_t u = \varepsilon\,\partial_{xx} u$ by
$u(s, x) = (\mathrm{heatKernel}\;(\varepsilon s) \star g)(x)$ for $\varepsilon > 0$, $t > 0$,
$x \in \mathbb{R}$, and $g \in L^1(\mathbb{R})$. -/
theorem pde_heatKernel_convolution {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → ℝ} (hg : Integrable g volume) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ (TauCeti.heatKernel (ε * s) ⋆ g) x) t =
      ε * deriv (deriv (TauCeti.heatKernel (ε * t) ⋆ g)) x := by
  simpa [zero_mul, sub_zero, add_zero] using pde_heatKernel_convolution_shift hε 0 hg ht x

end HeatKernelCalculus

/-! ### Section 3: $L^1$ Integrability, Total-Variation Contraction, and $L^1$ Approximation -/

section IntegrabilityAndBV

/-- Product integrability on $\mathbb{R} \times \mathbb{R}$ of the sheared heat-kernel product
$(z, x) \mapsto K_s(z)\,g(x - c z)$ for $s > 0$, $c \in \mathbb{R}$, and $g \in L^1(\mathbb{R})$.
-/
theorem integrable_prod_heatKernel_shear {s : ℝ} (hs : 0 < s) (c : ℝ) {g : ℝ → ℝ}
    (hg : Integrable g volume) :
    Integrable (fun q : ℝ × ℝ ↦ TauCeti.heatKernel s q.fst * g (q.snd - c * q.fst))
      (volume.prod volume) := by
  have hasm_g : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ g (q.snd - c * q.fst))
      (volume.prod volume) :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_characteristicShear c)
  have hasm_k : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ TauCeti.heatKernel s q.fst)
      (volume.prod volume) := (TauCeti.integrable_heatKernel hs).aestronglyMeasurable.comp_fst
  refine (integrable_prod_iff
    (f := fun q : ℝ × ℝ ↦ TauCeti.heatKernel s q.fst * g (q.snd - c * q.fst))
    (hasm_k.mul hasm_g)).mpr ⟨Eventually.of_forall fun z ↦ ?_, ?_⟩
  · have hsh : Integrable (fun x ↦ g (x - c * z)) volume := by
      rw [← funext (spatialShift_apply (c * z) g), integrable_spatialShift_iff]
      exact hg
    exact hsh.const_mul (TauCeti.heatKernel s z)
  · have heq : (fun z : ℝ ↦ ∫ x : ℝ, ‖TauCeti.heatKernel s z * g (x - c * z)‖) =
        fun z ↦ (∫ x : ℝ, ‖g x‖) * TauCeti.heatKernel s z := by
      ext z
      simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (TauCeti.heatKernel_pos hs z).le,
        integral_const_mul, ← Real.norm_eq_abs]
      rw [integral_sub_right_eq_self (fun x ↦ ‖g x‖) (c * z), mul_comm]
    rw [heq]
    exact (TauCeti.integrable_heatKernel hs).const_mul _

/-- Global $L^1(\mathbb{R})$ integrability of the 1D Gaussian heat convolution `K_s ⋆ g` for
$s > 0$ and $g \in L^1(\mathbb{R})$. -/
theorem integrable_heatKernel_convolution {s : ℝ} (hs : 0 < s) {g : ℝ → ℝ}
    (hg : Integrable g volume) :
    Integrable (TauCeti.heatKernel s ⋆ g) volume := by
  have heq : (TauCeti.heatKernel s ⋆ g) =
      fun x ↦ ∫ z : ℝ, TauCeti.heatKernel s z * g (x - z) := by
    ext x
    simp [MeasureTheory.convolution_def]
  rw [heq]
  simpa [one_mul] using (integrable_prod_heatKernel_shear hs 1 hg).integral_prod_right

/-- Distributional total-variation contraction along an arbitrary coordinate axis
$i : \mathrm{Fin}\;n$ under 1D Gaussian heat-kernel convolution for $s > 0$ and
$g \in L^1(\mathbb{R})$. -/
theorem distributionalTV_heatKernel_convolution_coord_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    (i : Fin n) {g : ℝ → ℝ} (hg : Integrable g volume) :
    MeasureTheory.distributionalTV
        (fun x ↦ (TauCeti.heatKernel s ⋆ g) x • EuclideanSpace.single i (1 : ℝ)) ≤
      MeasureTheory.distributionalTV (fun x ↦ g x • EuclideanSpace.single i (1 : ℝ)) := by
  refine sSup_le ?_
  rintro _ ⟨φ, hφ, rfl⟩
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun x ↦ g x • EuclideanSpace.single i (1 : ℝ)
  by_cases htop : MeasureTheory.distributionalTV v = ⊤
  · exact htop ▸ le_top
  have hdφ_cont : Continuous (deriv φ) := (contDiff_one_iff_deriv.mp hφ.1).2
  obtain ⟨B, hB⟩ := hφ.2.1.deriv.exists_bound_of_continuous hdφ_cont
  have hprod_g := integrable_prod_heatKernel_shear hs 1 hg
  have hasm_g : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ TauCeti.heatKernel s q.fst * g (q.snd - q.fst))
      (volume.prod volume) := by
    simpa [one_mul] using hprod_g.aestronglyMeasurable
  have hasm_φ : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ deriv φ q.snd i)
      (volume.prod volume) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hdφ_cont).aestronglyMeasurable.comp_snd
  have hprod : Integrable (fun q : ℝ × ℝ ↦
      TauCeti.heatKernel s q.fst * (g (q.snd - q.fst) * deriv φ q.snd i))
      (volume.prod volume) := by
    refine Integrable.mono' (hprod_g.norm.const_mul (max B 0))
      ((hasm_g.mul hasm_φ).congr (Eventually.of_forall fun q ↦ by dsimp; ring))
      (Eventually.of_forall fun q ↦ ?_)
    have hφ_le : |deriv φ q.snd i| ≤ max B 0 :=
      ((Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le (deriv φ q.snd) i).trans
        (hB q.snd))).trans (le_max_left B 0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul, abs_mul, abs_mul,
      ← mul_assoc, mul_comm (max B 0)]
    exact mul_le_mul_of_nonneg_left hφ_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hinner : ∀ (a : ℝ) (w : EuclideanSpace ℝ (Fin n)),
      inner ℝ (a • EuclideanSpace.single i (1 : ℝ)) w = a * w i := fun a w ↦ by
    rw [inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have hint_eq : (∫ x, inner ℝ ((TauCeti.heatKernel s ⋆ g) x •
      EuclideanSpace.single i (1 : ℝ)) (deriv φ x)) =
      ∫ z, TauCeti.heatKernel s z * ∫ x, inner ℝ (v (x - z)) (deriv φ x) := by
    have h1 : ∀ x, inner ℝ ((TauCeti.heatKernel s ⋆ g) x •
        EuclideanSpace.single i (1 : ℝ)) (deriv φ x) =
        ∫ z, TauCeti.heatKernel s z * (g (x - z) * deriv φ x i) := fun x ↦ by
      rw [hinner, MeasureTheory.convolution_def, ← integral_mul_const]
      congr 1
      ext z
      simp [mul_assoc]
    simp_rw [h1]
    rw [(integral_integral_swap (f := fun z x ↦
      TauCeti.heatKernel s z * (g (x - z) * deriv φ x i)) hprod).symm]
    refine congrArg (integral volume) (funext fun z ↦ ?_)
    rw [integral_const_mul]
    exact congrArg (TauCeti.heatKernel s z * ·) (congrArg (integral volume)
      (funext fun x ↦ by simp [v, hinner]))
  dsimp only
  rw [hint_eq]
  have hshift_le : ∀ z, ∫ x, inner ℝ (v (x - z)) (deriv φ x) ≤
      (MeasureTheory.distributionalTV v).toReal := fun z ↦
    (ENNReal.ofReal_le_iff_le_toReal htop).mp <| by
      rw [← distributionalTV_spatialShift z v, distributionalTV_apply]
      exact le_sSup ⟨φ, hφ, rfl⟩
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have hi_z : Integrable (fun z ↦ TauCeti.heatKernel s z *
      ∫ x, inner ℝ (v (x - z)) (deriv φ x)) volume := by
    simpa [v, hinner, ← integral_const_mul] using hprod.integral_prod_left
  refine (integral_mono hi_z ((TauCeti.integrable_heatKernel hs).mul_const _) fun z ↦
    mul_le_mul_of_nonneg_left (hshift_le z) (TauCeti.heatKernel_pos hs z).le).trans_eq ?_
  rw [integral_mul_const, TauCeti.integral_heatKernel hs, one_mul]

/-- Scalar ($n = 1, i = 0$) distributional total-variation contraction under 1D Gaussian
heat-kernel convolution for $s > 0$ and $g \in L^1(\mathbb{R})$. -/
theorem distributionalTV_heatKernel_convolution_le {s : ℝ} (hs : 0 < s)
    {g : ℝ → ℝ} (hg : Integrable g volume) :
    MeasureTheory.distributionalTV
        (fun x ↦ (TauCeti.heatKernel s ⋆ g) x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≤
      MeasureTheory.distributionalTV
        (fun x ↦ g x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
  distributionalTV_heatKernel_convolution_coord_le hs (0 : Fin 1) hg

private lemma integrable_abs_id_mul_heatKernel_one :
    Integrable (fun z : ℝ ↦ |z| * TauCeti.heatKernel 1 z) volume := by
  simpa [Real.norm_eq_abs, Real.rpow_one] using
    TauCeti.integrable_norm_rpow_mul_heatKernel (E := ℝ) zero_lt_one (α := 1) zero_le_one

/-- Strict positivity of the first absolute moment $\int_{\mathbb{R}} |z|\,K_1(z)\,\mathrm{d}z$
of the unit-time one-dimensional Gaussian heat kernel. -/
theorem integral_abs_id_mul_heatKernel_one_pos :
    0 < ∫ z : ℝ, |z| * TauCeti.heatKernel 1 z := by
  let c : ℝ := TauCeti.heatKernel 1 (2 : ℝ)
  have hlow_int : Integrable (Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ ↦ c)) volume :=
    (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Icc
  have hle : ∀ z : ℝ, Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ ↦ c) z ≤
      |z| * heatKernel 1 z := fun z ↦ by
    by_cases hz : z ∈ Set.Icc (1 : ℝ) 2
    · rw [Set.indicator_of_mem hz]
      have hz1 : 1 ≤ |z| := by rw [abs_of_nonneg (by linarith [hz.1])]; exact hz.1
      have hk_le : c ≤ heatKernel 1 z := by
        dsimp only [c]
        rw [heatKernel_real_eq zero_lt_one, heatKernel_real_eq zero_lt_one]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (by nlinarith [hz.1, hz.2]) (by norm_num)
      exact (le_mul_of_one_le_left (TauCeti.heatKernel_pos zero_lt_one z).le hz1).trans' hk_le
    · rw [Set.indicator_of_notMem hz]
      exact mul_nonneg (abs_nonneg z) (TauCeti.heatKernel_pos zero_lt_one z).le
  have hpos : 0 < ∫ z : ℝ, Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ ↦ c) z := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Icc]
    have hvol : (ENNReal.ofReal (2 - 1 : ℝ)).toReal = 1 := by norm_num
    rw [hvol, one_mul]
    exact TauCeti.heatKernel_pos zero_lt_one (2 : ℝ)
  exact hpos.trans_le (integral_mono hlow_int integrable_abs_id_mul_heatKernel_one hle)

/-- Quantitative $O(\sqrt{s})$ $L^1(\mathbb{R})$ convergence rate of 1D Gaussian heat-kernel
convolution along a coordinate axis $i : \mathrm{Fin}\;n$ for $\mathrm{BV}$ data. -/
theorem eLpNorm_heatKernel_convolution_coord_sub_le {n : ℕ} {s δ : ℝ} (hs : 0 < s)
    (hδ : 0 ≤ δ) (i : Fin n) {g : ℝ → ℝ} (hg : Integrable g volume)
    (htv : MeasureTheory.distributionalTV
        (fun x ↦ g x • EuclideanSpace.single i (1 : ℝ)) ≤ ENNReal.ofReal δ) :
    eLpNorm (fun x ↦ (TauCeti.heatKernel s ⋆ g) x • EuclideanSpace.single i (1 : ℝ) -
        g x • EuclideanSpace.single i (1 : ℝ)) 1 volume ≤
      ENNReal.ofReal (δ * (∫ z : ℝ, |z| * TauCeti.heatKernel 1 z) * Real.sqrt s) := by
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun x ↦ g x • EuclideanSpace.single i (1 : ℝ)
  have hv_int : Integrable v volume := hg.smul_const _
  have hprod := (integrable_prod_heatKernel_shear zero_lt_one (Real.sqrt s) hg).sub
    ((TauCeti.integrable_heatKernel (E := ℝ) zero_lt_one).mul_prod hg)
  have hdiff_eq : ∀ x, (heatKernel s ⋆ g) x - g x =
      ∫ z, heatKernel 1 z * (g (x - Real.sqrt s * z) - g x) := fun x ↦ by
    have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hi1 : Integrable (fun z ↦ heatKernel 1 z * g (x - Real.sqrt s * z)) volume := by
      have hg_sh : Integrable (fun z ↦ g (x - Real.sqrt s * z)) volume :=
        (hg.comp_sub_left x).comp_mul_left' hr.ne'
      refine Integrable.mono' (hg_sh.norm.const_mul ((4 * Real.pi * 1) ^ (-(1 : ℝ) / 2)))
        ((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.aestronglyMeasurable.mul
          hg_sh.aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (TauCeti.heatKernel_pos zero_lt_one z).le]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Module.finrank_self] using TauCeti.heatKernel_le (E := ℝ) zero_lt_one z)
        (abs_nonneg _)
    have hi2 := (TauCeti.integrable_heatKernel (E := ℝ) zero_lt_one).mul_const (g x)
    calc (heatKernel s ⋆ g) x - g x
        = (∫ z, heatKernel 1 z * g (x - Real.sqrt s * z)) -
            ∫ z, heatKernel 1 z * g x := by
              rw [heatKernel_convolution_eq_integral_one hs, integral_mul_const,
                TauCeti.integral_heatKernel (E := ℝ) zero_lt_one, one_mul]
      _ = ∫ z, heatKernel 1 z * (g (x - Real.sqrt s * z) - g x) := by
            rw [← integral_sub hi1 hi2]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ (mul_sub _ _ _).symm)
  have hint_diff : Integrable (fun x ↦ (heatKernel s ⋆ g) x •
      EuclideanSpace.single i (1 : ℝ) - v x) volume :=
    ((integrable_heatKernel_convolution hs hg).smul_const _).sub hv_int
  rw [eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint_diff]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn_eq : (fun x ↦ ‖(heatKernel s ⋆ g) x •
      EuclideanSpace.single i (1 : ℝ) - v x‖) =
      fun x ↦ |(heatKernel s ⋆ g) x - g x| := by
    ext x
    simp [v, ← sub_smul, norm_smul, PiLp.norm_single]
  rw [hn_eq]
  have hle_pt : ∀ x, |(heatKernel s ⋆ g) x - g x| ≤
      ∫ z, heatKernel 1 z * |g (x - Real.sqrt s * z) - g x| := fun x ↦ by
    rw [hdiff_eq x, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
      (Eventually.of_forall fun z ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos zero_lt_one z).le]))
  have hi_abs : Integrable (fun q : ℝ × ℝ ↦
      heatKernel 1 q.fst * |g (q.snd - Real.sqrt s * q.fst) - g q.snd|) (volume.prod volume) :=
    hprod.norm.congr (Eventually.of_forall fun q ↦ by
      dsimp only [Pi.sub_apply]
      rw [← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (TauCeti.heatKernel_pos zero_lt_one q.fst).le])
  refine (integral_mono (hn_eq ▸ hint_diff.norm) hi_abs.integral_prod_right hle_pt).trans ?_
  rw [(integral_integral_swap (f := fun z x ↦
    heatKernel 1 z * |g (x - Real.sqrt s * z) - g x|) hi_abs).symm]
  have hinner_le : ∀ z, (∫ x, heatKernel 1 z * |g (x - Real.sqrt s * z) - g x|) ≤
      heatKernel 1 z * (δ * |Real.sqrt s * z|) := fun z ↦ by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos zero_lt_one z).le
    have hsh : Integrable (fun x ↦ v (x - Real.sqrt s * z)) volume := by
      rw [← funext (spatialShift_apply (Real.sqrt s * z) v), integrable_spatialShift_iff]
      exact hv_int
    have hsh_int : Integrable (fun x ↦ v (x - Real.sqrt s * z) - v x) volume := hsh.sub hv_int
    have hel := eLpNorm_spatialShift_sub_le_of_distributionalTV_le hδ (Real.sqrt s * z)
      hv_int.locallyIntegrable htv
    simp only [spatialShift_apply] at hel
    rw [eLpNorm_one_eq_lintegral_eNorm hsh_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hsh_int] at hel
    simpa [v, ← sub_smul, norm_smul, PiLp.norm_single] using
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hel
  have hrw : (fun z ↦ heatKernel 1 z * (δ * |Real.sqrt s * z|)) =
      fun z ↦ (δ * Real.sqrt s) * (|z| * heatKernel 1 z) := by
    ext z
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
    ring
  refine (integral_mono hi_abs.integral_prod_left
    (hrw ▸ integrable_abs_id_mul_heatKernel_one.const_mul _) hinner_le).trans_eq ?_
  rw [hrw, integral_const_mul]
  ring

/-- Scalar quantitative $O(\sqrt{s})$ $L^1(\mathbb{R})$ convergence rate for 1D Gaussian
heat-kernel convolution on scalar $\mathrm{BV}$ data measured via `Fin 1` `distributionalTV`. -/
theorem eLpNorm_heatKernel_convolution_sub_le {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ)
    {g : ℝ → ℝ} (hg : Integrable g volume)
    (htv : MeasureTheory.distributionalTV
        (fun x ↦ g x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≤ ENNReal.ofReal δ) :
    eLpNorm (fun x ↦ (TauCeti.heatKernel s ⋆ g) x - g x) 1 volume ≤
      ENNReal.ofReal (δ * (∫ z : ℝ, |z| * TauCeti.heatKernel 1 z) * Real.sqrt s) := by
  have hasm1 : AEStronglyMeasurable (fun x ↦ (TauCeti.heatKernel s ⋆ g) x - g x) volume :=
    ((integrable_heatKernel_convolution hs hg).sub hg).aestronglyMeasurable
  have hasm2 : AEStronglyMeasurable (fun x ↦
      (TauCeti.heatKernel s ⋆ g) x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) -
        g x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) volume :=
    (((integrable_heatKernel_convolution hs hg).smul_const _).sub
      (hg.smul_const _)).aestronglyMeasurable
  have heq : eLpNorm (fun x ↦ (TauCeti.heatKernel s ⋆ g) x - g x) 1 volume =
      eLpNorm (fun x ↦
        (TauCeti.heatKernel s ⋆ g) x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) -
          g x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1 volume :=
    eLpNorm_congr_norm_ae hasm1 hasm2 (Eventually.of_forall fun x ↦ by
      rw [← sub_smul, norm_smul, PiLp.norm_single, norm_one, mul_one])
  rw [heq]
  exact eLpNorm_heatKernel_convolution_coord_sub_le hs hδ (0 : Fin 1) hg htv

private lemma tendsto_mul_nhdsWithin_Ioi {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ a * s) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    have hc : Continuous fun s : ℝ ↦ a * s := by fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
    Filter.mem_of_superset self_mem_nhdsWithin fun _ hs ↦ mul_pos ha hs⟩

private lemma ae_eq_convolutionLp_heatKernel {g : ℝ → ℝ} (hg : Integrable g volume)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    let hg1 : MemLp g 1 volume := (memLp_one_iff_integrable (μ := volume)).mpr hg
    ((TauCeti.convolutionLp ENNReal.one_ne_top (heatKernel (ε * t)) volume
      (hg1.toLp g) : Lp ℝ 1 volume) : ℝ → ℝ) =ᵐ[volume] heatKernel (ε * t) ⋆ g := by
  intro hg1
  exact TauCeti.convolutionLp_ae_eq_convolution ENNReal.one_ne_top
    (TauCeti.integrable_heatKernel (mul_pos hε ht)) hg1

private lemma ae_eq_translateLp_apply {A : Lp ℝ 1 volume} {h : ℝ} {f : ℝ → ℝ}
    (hf : (A : ℝ → ℝ) =ᵐ[volume] f) :
    (volume.translateLp 1 h A : ℝ → ℝ) =ᵐ[volume] fun x ↦ f (x + h) :=
  (Measure.coeFn_translateLp h A).trans
    ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hf)

private lemma eLpNorm_lp_sub_eq {X G : Lp ℝ 1 volume} {f g : ℝ → ℝ}
    (hf : (X : ℝ → ℝ) =ᵐ[volume] f) (hg : (G : ℝ → ℝ) =ᵐ[volume] g) :
    ENNReal.ofReal ‖X - G‖ = eLpNorm (fun x ↦ f x - g x) 1 volume := by
  have hsub : (⇑(X - G) : ℝ → ℝ) =ᵐ[volume] fun x ↦ f x - g x :=
    (Lp.coeFn_sub X G).trans (hf.sub hg)
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (X - G)), eLpNorm_congr_ae hsub]

/-- Strong $L^1(\mathbb{R})$ approximate-identity convergence of shifted 1D Gaussian heat
convolution $(K_{\varepsilon t} \star g)(x + c t) \to g(x)$ as $t \to 0^+$ for every
$g \in L^1(\mathbb{R})$, $\varepsilon > 0$, and $c \in \mathbb{R}$. -/
theorem tendsto_eLpNorm_heatKernel_convolution_shift_sub {g : ℝ → ℝ}
    (hg : Integrable g volume) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ (TauCeti.heatKernel (ε * t) ⋆ g) (x + c * t) - g x)
        1 volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hg1 : MemLp g 1 volume := (memLp_one_iff_integrable (μ := volume)).mpr hg
  let G : Lp ℝ 1 volume := hg1.toLp g
  let A : ℝ → Lp ℝ 1 volume := fun t ↦
    TauCeti.convolutionLp ENNReal.one_ne_top (heatKernel (ε * t)) volume G
  have hshift : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ c * t := by fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have htr : Tendsto (fun t ↦ volume.translateLp 1 (c * t) (A t)) (𝓝[>] 0) (𝓝 G) :=
    Measure.tendsto_translateLp_of_tendsto ENNReal.one_ne_top hshift
      ((TauCeti.tendsto_convolutionLp_heatKernel ENNReal.one_ne_top G).comp
        (tendsto_mul_nhdsWithin_Ioi hε))
  have h0 : Tendsto (fun t ↦ ‖volume.translateLp 1 (c * t) (A t) - G‖)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [sub_self] using (htr.sub (tendsto_const_nhds (x := G))).norm
  have hnorm : Tendsto (fun t ↦ ENNReal.ofReal ‖volume.translateLp 1 (c * t) (A t) - G‖)
      (𝓝[>] 0) (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp h0
    rwa [ENNReal.ofReal_zero] at hcomp
  refine hnorm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact eLpNorm_lp_sub_eq
    (ae_eq_translateLp_apply (ae_eq_convolutionLp_heatKernel hg hε ht)) hg1.coeFn_toLp

/-- Strong $L^1(\mathbb{R})$ approximate-identity convergence $K_s \star g \to g$ as $s \to 0^+$
for every $g \in L^1(\mathbb{R})$. -/
theorem tendsto_eLpNorm_heatKernel_convolution_sub {g : ℝ → ℝ} (hg : Integrable g volume) :
    Tendsto (fun s ↦ eLpNorm (fun x ↦ (TauCeti.heatKernel s ⋆ g) x - g x) 1 volume)
      (𝓝[>] 0) (𝓝 0) := by
  simpa [one_mul, zero_mul, add_zero] using
    tendsto_eLpNorm_heatKernel_convolution_shift_sub hg zero_lt_one 0

end IntegrabilityAndBV

/-! ### Section 4: Non-Vacuity Examples -/

section Examples

example : 0 < spaceKernelIntegral (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
    (Function.uncurry (TauCeti.heatKernel : ℝ → ℝ → ℝ)) (1, 0) := by
  let g := Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  have hg : Integrable g volume :=
    (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Ioc
  have hint : Integrable (fun y : ℝ ↦
      g y • Function.uncurry (TauCeti.heatKernel : ℝ → ℝ → ℝ) ((1, 0) - (0, y))) volume := by
    refine integrable_spaceKernel_of_bound (M := (4 * Real.pi * 1) ^ (-(1 : ℝ) / 2)) hg
      (contDiffOn_heatKernel_uncurry (n := 0)).continuousOn (p := (1, 0)) one_pos ?_
    intro z
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs,
      abs_of_nonneg (TauCeti.heatKernel_pos one_pos z).le]
    simpa [Module.finrank_self] using TauCeti.heatKernel_le (E := ℝ) one_pos z
  let c : ℝ := TauCeti.heatKernel 1 (-1 : ℝ)
  have hc_pos : 0 < c := TauCeti.heatKernel_pos one_pos (-1)
  have hlow_int : Integrable (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ c)) volume :=
    (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Ioc
  have hle : ∀ y : ℝ, Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ c) y ≤
      g y • Function.uncurry (TauCeti.heatKernel : ℝ → ℝ → ℝ) ((1, 0) - (0, y)) := fun y ↦ by
    rw [prod_sub_zero_left, Function.uncurry_apply_pair, smul_eq_mul, zero_sub]
    by_cases hy : y ∈ Set.Ioc (0 : ℝ) 1
    · dsimp only [g]
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul]
      dsimp only [c]
      rw [heatKernel_real_eq one_pos, heatKernel_real_eq one_pos]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [neg_div, neg_div, neg_le_neg_iff]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [hy.1, hy.2]
    · dsimp only [g]
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  have hlow_pos : 0 < ∫ y : ℝ, Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ c) y := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ioc]
    have hvol : (ENNReal.ofReal (1 - 0 : ℝ)).toReal = 1 := by norm_num
    rw [hvol, one_mul]
    exact hc_pos
  exact hlow_pos.trans_le (integral_mono hlow_int hint hle)

example {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (c x : ℝ) :
    deriv (fun s ↦ (TauCeti.heatKernel (ε * s) ⋆
        (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ)) (x - c * s)) t +
      c * deriv (fun y ↦ (TauCeti.heatKernel (ε * t) ⋆
        (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ)) (y - c * t)) x =
      ε * deriv (deriv (fun y ↦ (TauCeti.heatKernel (ε * t) ⋆
        (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ)) (y - c * t))) x :=
  pde_heatKernel_convolution_shift hε c (TauCeti.integrable_heatKernel (E := ℝ) one_pos) ht x

example : ((TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ) ⋆
      (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ)) (0 : ℝ) = TauCeti.heatKernel (E := ℝ) 2 (0 : ℝ) ∧
    0 < ((TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ) ⋆
      (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ)) (0 : ℝ) := by
  rw [TauCeti.heatKernel_convolution_heatKernel (E := ℝ) zero_lt_one zero_lt_one,
    show (1 : ℝ) + 1 = 2 by norm_num]
  exact ⟨rfl, TauCeti.heatKernel_pos (E := ℝ) two_pos (0 : ℝ)⟩

example :
    let k : ℝ → ℝ := TauCeti.heatKernel 1
    Tendsto (fun s ↦ eLpNorm (fun x : ℝ ↦ (TauCeti.heatKernel s ⋆ k) x - k x) 1 volume)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_heatKernel_convolution_sub (TauCeti.integrable_heatKernel (E := ℝ) one_pos)

end Examples

end PaperLib.Analysis.PDE
