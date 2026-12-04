/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IntegralOperator.RegularKernel
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Iterated Multiplication-Commutator Integral Kernels on `L²`

Theory of iterated multiplication-commutator kernels
`K_k(x, y) = (f(y) - f(x))^k K(x, y)` associated to a real multiplication operator `M_f` and a
scalar integral operator `T_K` on `Lp ℂ 2 μ`, together with metric/Lipschitz Schur commutator
bounds and radial convolution kernels on Euclidean space `ℝ^d`.

## Main declarations

- `MeasureTheory.mulCommKernel`, `MeasureTheory.mulCommKernel_def`,
  `MeasureTheory.mulCommKernel_zero`, `MeasureTheory.mulCommKernel_zero_eq`,
  `MeasureTheory.mulCommKernel_one`, `MeasureTheory.mulCommKernel_succ`,
  `MeasureTheory.mulCommKernel_zero_kernel`, `MeasureTheory.mulCommKernel_add_order`,
  `MeasureTheory.mulCommKernel_add`, `MeasureTheory.mulCommKernel_smul`,
  `MeasureTheory.mulCommKernel_neg_fn`, `MeasureTheory.enorm_mulCommKernel`,
  `MeasureTheory.aestronglyMeasurable_mulCommKernel`:
  iterated commutator kernels `((f y - f x : ℝ) : ℂ) ^ k * K x y`, algebraic identities, and
  product-measure strong measurability.
- `MeasureTheory.norm_scalarKernelCLM_two_le`,
  `MeasureTheory.inner_scalarKernelCLM_mulRealLp_sub`,
  `MeasureTheory.inner_scalarKernelCLM_mulRealLp_sub_zero`,
  `MeasureTheory.scalarKernelCLM_comp_mulRealLp_sub`,
  `MeasureTheory.scalarKernelCLM_comp_mulRealLp_sub_zero`:
  sharp `L²` Schur bound `√(A B)` and quadratic-form and operator commutator identities
  `[T_{K_k}, M_f] = T_{K_{k+1}}`.
- `MeasureTheory.ae_lintegral_enorm_mulCommKernel_row_le`,
  `MeasureTheory.ae_lintegral_enorm_mulCommKernel_col_le`,
  `MeasureTheory.norm_scalarKernelCLM_mulCommKernel_le`,
  `MeasureTheory.norm_scalarKernelCLM_mulCommKernel_le_of_lipschitzWith`:
  metric/Lipschitz Schur bounds `‖T_{K_k}‖ ≤ L^k √(A_k B_k)` under moment Schur bounds on `K`.
- `MeasureTheory.aestronglyMeasurable_sub_kernel`,
  `MeasureTheory.lintegral_enorm_sub_kernel_moment_row`,
  `MeasureTheory.lintegral_enorm_sub_kernel_moment_col`,
  `MeasureTheory.radialConvolution_moment_schur`,
  `MeasureTheory.norm_scalarKernelCLM_radialConvolution_mulComm_le`,
  `MeasureTheory.integrable_japaneseBracket_rpow_moment`,
  `MeasureTheory.norm_scalarKernelCLM_japaneseBracket_mulComm_le`:
  product measurability, translation-invariant moment Schur bounds for radial convolution kernels
  `K(x, y) = J(x - y)` on `EuclideanSpace ℝ (Fin d)`, and concrete Japanese-bracket witnesses
  `J(z) = (1 + ‖z‖^2)^{-a/2}`.
-/

public section

noncomputable section

open Function Set
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Iterated multiplication-commutator kernels -/

section MulCommKernel

variable {α : Type*}

/-- The `k`-th iterated multiplication-commutator kernel
`((f y - f x : ℝ) : ℂ) ^ k * K x y` associated to a real profile `f : α → ℝ` and a
complex-valued integral kernel `K : α → α → ℂ`. -/
@[expose]
def mulCommKernel (f : α → ℝ) (K : α → α → ℂ) (k : ℕ) (x y : α) : ℂ :=
  ((f y - f x : ℝ) : ℂ) ^ k * K x y

/-- Definitional expansion of `mulCommKernel`. -/
theorem mulCommKernel_def (f : α → ℝ) (K : α → α → ℂ) (k : ℕ) (x y : α) :
    mulCommKernel f K k x y = ((f y - f x : ℝ) : ℂ) ^ k * K x y := rfl

@[simp, grind =]
theorem mulCommKernel_zero (f : α → ℝ) (K : α → α → ℂ) (x y : α) :
    mulCommKernel f K 0 x y = K x y := by
  simp [mulCommKernel]

/-- Function-level zero-order commutator kernel equals `K`. -/
theorem mulCommKernel_zero_eq (f : α → ℝ) (K : α → α → ℂ) :
    mulCommKernel f K 0 = K :=
  funext₂ fun x y ↦ mulCommKernel_zero f K x y

@[grind =]
theorem mulCommKernel_one (f : α → ℝ) (K : α → α → ℂ) (x y : α) :
    mulCommKernel f K 1 x y = ((f y - f x : ℝ) : ℂ) * K x y := by
  simp [mulCommKernel]

@[simp, grind =]
theorem mulCommKernel_succ (f : α → ℝ) (K : α → α → ℂ) (k : ℕ) (x y : α) :
    mulCommKernel f K (k + 1) x y = ((f y - f x : ℝ) : ℂ) * mulCommKernel f K k x y := by
  simp [mulCommKernel, pow_succ', mul_assoc]

@[simp, grind =]
theorem mulCommKernel_zero_kernel (f : α → ℝ) (k : ℕ) (x y : α) :
    mulCommKernel f (fun _ _ ↦ (0 : ℂ)) k x y = 0 := by
  simp [mulCommKernel]

/-- Splitting the commutator order `m + n` factors out `((f y - f x : ℝ) : ℂ) ^ m`. -/
theorem mulCommKernel_add_order (f : α → ℝ) (K : α → α → ℂ) (m n : ℕ) (x y : α) :
    mulCommKernel f K (m + n) x y = ((f y - f x : ℝ) : ℂ) ^ m * mulCommKernel f K n x y := by
  simp [mulCommKernel, pow_add, mul_assoc]

/-- `mulCommKernel` is additive in the kernel `K`. -/
theorem mulCommKernel_add (f : α → ℝ) (K₁ K₂ : α → α → ℂ) (k : ℕ) (x y : α) :
    mulCommKernel f (fun a b ↦ K₁ a b + K₂ a b) k x y =
      mulCommKernel f K₁ k x y + mulCommKernel f K₂ k x y := by
  simp [mulCommKernel, mul_add]

/-- `mulCommKernel` commutes with left scalar multiplication of the kernel `K`. -/
theorem mulCommKernel_smul (f : α → ℝ) (c : ℂ) (K : α → α → ℂ) (k : ℕ) (x y : α) :
    mulCommKernel f (fun a b ↦ c * K a b) k x y = c * mulCommKernel f K k x y := by
  simp only [mulCommKernel]; ring

/-- Negating the profile `f` multiplies `mulCommKernel f K k` by `(-1 : ℂ) ^ k`. -/
theorem mulCommKernel_neg_fn (f : α → ℝ) (K : α → α → ℂ) (k : ℕ) (x y : α) :
    mulCommKernel (-f) K k x y = (-1 : ℂ) ^ k * mulCommKernel f K k x y := by
  simp only [mulCommKernel, Pi.neg_apply]
  have hsub : ((-f y - -f x : ℝ) : ℂ) = (-1 : ℂ) * ((f y - f x : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub, mul_pow, mul_assoc]

/-- Pointwise extended norm of `mulCommKernel f K k x y`. -/
theorem enorm_mulCommKernel (f : α → ℝ) (K : α → α → ℂ) (k : ℕ) (x y : α) :
    ‖mulCommKernel f K k x y‖ₑ = ENNReal.ofReal |f y - f x| ^ k * ‖K x y‖ₑ := by
  rw [mulCommKernel, eNorm_mul, eNorm_pow, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

/-- Product-measure strong measurability of `mulCommKernel f K k` for measurable `f`. -/
theorem aestronglyMeasurable_mulCommKernel [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) {K : α → α → ℂ}
    (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ)) (k : ℕ) :
    AEStronglyMeasurable (uncurry (mulCommKernel f K k)) (μ.prod μ) := by
  have hdiff : Measurable fun p : α × α ↦ ((f p.2 - f p.1 : ℝ) : ℂ) ^ k :=
    (Complex.continuous_ofReal.measurable.comp
      ((hf.comp measurable_snd).sub (hf.comp measurable_fst))).pow_const k
  exact hdiff.aestronglyMeasurable.mul hK

end MulCommKernel

/-! ### Section 2: Sharp `L²` Schur bound and commutator identities -/

section CommutatorIdentities

private theorem fact_one_le_two_ennreal : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Sharp `L²` Schur operator-norm bound `‖scalarKernelCLM K 2 ...‖ ≤ √(A B)`. -/
theorem norm_scalarKernelCLM_two_le {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] [RCLike 𝕜]
    {K : α → β → 𝕜} (hK : AEStronglyMeasurable (uncurry K) (μ.prod ν)) {A B : ℝ≥0}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A) (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    ‖scalarKernelCLM K 2 hK hA hB‖ ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := fact_one_le_two_ennreal
  refine norm_scalarKernelCLM_le.trans_eq ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := ENNReal.toReal_ofNat 2
  rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow, h2,
    show (1 - (2 : ℝ)⁻¹ : ℝ) = (2 : ℝ)⁻¹ by norm_num, ← one_div,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (NNReal.coe_nonneg A)]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- Quadratic-form commutator step on `Lp ℂ 2 μ`: for `u, v ∈ dom(M_f)`,
`⟪u, T_{K_k}(M_f v)⟫ - ⟪M_f u, T_{K_k} v⟫ = ⟪u, T_{K_{k+1}} v⟫`. -/
theorem inner_scalarKernelCLM_mulRealLp_sub {f : α → ℝ} {K : α → α → ℂ} {k : ℕ}
    {A_k B_k A_succ B_succ : ℝ≥0}
    (hK_k : AEStronglyMeasurable (uncurry (mulCommKernel f K k)) (μ.prod μ))
    (hA_k : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤ A_k)
    (hB_k : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤ B_k)
    (hK_succ : AEStronglyMeasurable (uncurry (mulCommKernel f K (k + 1))) (μ.prod μ))
    (hA_succ : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K (k + 1) x y‖ₑ ∂μ ≤ A_succ)
    (hB_succ : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K (k + 1) x y‖ₑ ∂μ ≤ B_succ)
    (u v : (mulRealLp μ f).domain) :
    ⟪(u : Lp ℂ 2 μ), scalarKernelCLM (mulCommKernel f K k) 2 hK_k hA_k hB_k
        (mulRealLp μ f v)⟫_ℂ -
      ⟪mulRealLp μ f u, scalarKernelCLM (mulCommKernel f K k) 2 hK_k hA_k hB_k
        (v : Lp ℂ 2 μ)⟫_ℂ =
      ⟪(u : Lp ℂ 2 μ), scalarKernelCLM (mulCommKernel f K (k + 1)) 2 hK_succ hA_succ hB_succ
        (v : Lp ℂ 2 μ)⟫_ℂ := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := fact_one_le_two_ennreal
  set Tk := scalarKernelCLM (mulCommKernel f K k) 2 hK_k hA_k hB_k
  set Tk1 := scalarKernelCLM (mulCommKernel f K (k + 1)) 2 hK_succ hA_succ hB_succ
  rw [L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scalarKernelCLM (mulRealLp μ f v), coeFn_scalarKernelCLM (v : Lp ℂ 2 μ),
    coeFn_scalarKernelCLM (hK := hK_succ) (hA := hA_succ) (hB := hB_succ) (v : Lp ℂ 2 μ),
    coeFn_mulRealLp_apply μ f u,
    ae_integrable_scalarKernel_mul hK_k hA_k hB_k (mulRealLp μ f v),
    ae_integrable_scalarKernel_mul hK_k hA_k hB_k (v : Lp ℂ 2 μ)]
    with x hTk_fv hTk_v hTk1_v hfu hint_fv hint_v
  have hint_fv' : Integrable (fun y ↦ mulCommKernel f K k x y * ((f y : ℂ) * (v : α → ℂ) y)) μ :=
    hint_fv.congr ((coeFn_mulRealLp_apply μ f v).mono fun y hy ↦ by dsimp only; rw [hy])
  have h1 : (Tk (mulRealLp μ f v) : α → ℂ) x =
      ∫ y, mulCommKernel f K k x y * ((f y : ℂ) * (v : α → ℂ) y) ∂μ :=
    hTk_fv.trans (integral_congr_ae ((coeFn_mulRealLp_apply μ f v).mono fun y hy ↦ by
      dsimp only; rw [hy]))
  have h2 : ⟪(mulRealLp μ f u : α → ℂ) x, (Tk (v : Lp ℂ 2 μ) : α → ℂ) x⟫_ℂ =
      ⟪(u : α → ℂ) x, ∫ y, (f x : ℂ) * (mulCommKernel f K k x y * (v : α → ℂ) y) ∂μ⟫_ℂ := by
    rw [hfu, hTk_v, integral_const_mul, RCLike.inner_apply, RCLike.inner_apply,
      map_mul, Complex.conj_ofReal]
    ring
  rw [h1, h2, hTk1_v, ← inner_sub_right, ← integral_sub hint_fv' (hint_v.const_mul (f x : ℂ))]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [mulCommKernel_succ, Complex.ofReal_sub]
  ring

/-- Base-order (`k = 0`) quadratic-form commutator identity `⟪u, T_K(M_f v)⟫ - ⟪M_f u, T_K v⟫ =
⟪u, T_{K_1} v⟫`. -/
theorem inner_scalarKernelCLM_mulRealLp_sub_zero {f : α → ℝ} {K : α → α → ℂ}
    {A₀ B₀ A₁ B₁ : ℝ≥0}
    (hK₀ : AEStronglyMeasurable (uncurry K) (μ.prod μ))
    (hA₀ : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A₀)
    (hB₀ : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B₀)
    (hK₁ : AEStronglyMeasurable (uncurry (mulCommKernel f K 1)) (μ.prod μ))
    (hA₁ : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K 1 x y‖ₑ ∂μ ≤ A₁)
    (hB₁ : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K 1 x y‖ₑ ∂μ ≤ B₁)
    (u v : (mulRealLp μ f).domain) :
    ⟪(u : Lp ℂ 2 μ), scalarKernelCLM K 2 hK₀ hA₀ hB₀ (mulRealLp μ f v)⟫_ℂ -
      ⟪mulRealLp μ f u, scalarKernelCLM K 2 hK₀ hA₀ hB₀ (v : Lp ℂ 2 μ)⟫_ℂ =
      ⟪(u : Lp ℂ 2 μ), scalarKernelCLM (mulCommKernel f K 1) 2 hK₁ hA₁ hB₁ (v : Lp ℂ 2 μ)⟫_ℂ := by
  have hK₀' : AEStronglyMeasurable (uncurry (mulCommKernel f K 0)) (μ.prod μ) := by
    simpa only [mulCommKernel_zero_eq] using hK₀
  have hA₀' : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K 0 x y‖ₑ ∂μ ≤ A₀ := by
    simpa only [mulCommKernel_zero] using hA₀
  have hB₀' : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K 0 x y‖ₑ ∂μ ≤ B₀ := by
    simpa only [mulCommKernel_zero] using hB₀
  simpa only [mulCommKernel_zero_eq, zero_add] using
    inner_scalarKernelCLM_mulRealLp_sub hK₀' hA₀' hB₀' hK₁ hA₁ hB₁ u v

/-- Operator commutator identity on `Lp ℂ 2 μ`: when `v ∈ dom(M_f)` and `T_{K_k} v ∈ dom(M_f)`,
`T_{K_k}(M_f v) - M_f(T_{K_k} v) = T_{K_{k+1}} v`. -/
theorem scalarKernelCLM_comp_mulRealLp_sub {f : α → ℝ} {K : α → α → ℂ} {k : ℕ}
    {A_k B_k A_succ B_succ : ℝ≥0}
    (hK_k : AEStronglyMeasurable (uncurry (mulCommKernel f K k)) (μ.prod μ))
    (hA_k : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤ A_k)
    (hB_k : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤ B_k)
    (hK_succ : AEStronglyMeasurable (uncurry (mulCommKernel f K (k + 1))) (μ.prod μ))
    (hA_succ : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K (k + 1) x y‖ₑ ∂μ ≤ A_succ)
    (hB_succ : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K (k + 1) x y‖ₑ ∂μ ≤ B_succ)
    (v : (mulRealLp μ f).domain)
    (hw : scalarKernelCLM (mulCommKernel f K k) 2 hK_k hA_k hB_k (v : Lp ℂ 2 μ) ∈
      (mulRealLp μ f).domain) :
    scalarKernelCLM (mulCommKernel f K k) 2 hK_k hA_k hB_k (mulRealLp μ f v) -
      mulRealLp μ f
        ⟨scalarKernelCLM (mulCommKernel f K k) 2 hK_k hA_k hB_k (v : Lp ℂ 2 μ), hw⟩ =
      scalarKernelCLM (mulCommKernel f K (k + 1)) 2 hK_succ hA_succ hB_succ
        (v : Lp ℂ 2 μ) := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := fact_one_le_two_ennreal
  set Tk := scalarKernelCLM (mulCommKernel f K k) 2 hK_k hA_k hB_k
  set Tk1 := scalarKernelCLM (mulCommKernel f K (k + 1)) 2 hK_succ hA_succ hB_succ
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (Tk (mulRealLp μ f v)) (mulRealLp μ f ⟨Tk (v : Lp ℂ 2 μ), hw⟩),
    coeFn_scalarKernelCLM (mulRealLp μ f v),
    coeFn_mulRealLp_apply μ f ⟨Tk (v : Lp ℂ 2 μ), hw⟩,
    coeFn_scalarKernelCLM (v : Lp ℂ 2 μ),
    coeFn_scalarKernelCLM (hK := hK_succ) (hA := hA_succ) (hB := hB_succ) (v : Lp ℂ 2 μ),
    ae_integrable_scalarKernel_mul hK_k hA_k hB_k (mulRealLp μ f v),
    ae_integrable_scalarKernel_mul hK_k hA_k hB_k (v : Lp ℂ 2 μ)]
    with x hsub hTk_fv hfw hTk_v hTk1_v hint_fv hint_v
  have hint_fv' : Integrable (fun y ↦ mulCommKernel f K k x y * ((f y : ℂ) * (v : α → ℂ) y)) μ :=
    hint_fv.congr ((coeFn_mulRealLp_apply μ f v).mono fun y hy ↦ by dsimp only; rw [hy])
  have h1 : (Tk (mulRealLp μ f v) : α → ℂ) x =
      ∫ y, mulCommKernel f K k x y * ((f y : ℂ) * (v : α → ℂ) y) ∂μ :=
    hTk_fv.trans (integral_congr_ae ((coeFn_mulRealLp_apply μ f v).mono fun y hy ↦ by
      dsimp only; rw [hy]))
  have h2 : (mulRealLp μ f ⟨Tk (v : Lp ℂ 2 μ), hw⟩ : α → ℂ) x =
      ∫ y, (f x : ℂ) * (mulCommKernel f K k x y * (v : α → ℂ) y) ∂μ := by
    rw [hfw, hTk_v, integral_const_mul]
  rw [hsub, Pi.sub_apply, h1, h2, hTk1_v, ← integral_sub hint_fv' (hint_v.const_mul (f x : ℂ))]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [mulCommKernel_succ, Complex.ofReal_sub]
  ring

/-- Base-order (`k = 0`) operator commutator identity `T_K(M_f v) - M_f(T_K v) = T_{K_1} v`. -/
theorem scalarKernelCLM_comp_mulRealLp_sub_zero {f : α → ℝ} {K : α → α → ℂ}
    {A₀ B₀ A₁ B₁ : ℝ≥0}
    (hK₀ : AEStronglyMeasurable (uncurry K) (μ.prod μ))
    (hA₀ : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A₀)
    (hB₀ : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B₀)
    (hK₁ : AEStronglyMeasurable (uncurry (mulCommKernel f K 1)) (μ.prod μ))
    (hA₁ : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K 1 x y‖ₑ ∂μ ≤ A₁)
    (hB₁ : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K 1 x y‖ₑ ∂μ ≤ B₁)
    (v : (mulRealLp μ f).domain)
    (hw : scalarKernelCLM K 2 hK₀ hA₀ hB₀ (v : Lp ℂ 2 μ) ∈ (mulRealLp μ f).domain) :
    scalarKernelCLM K 2 hK₀ hA₀ hB₀ (mulRealLp μ f v) -
      mulRealLp μ f ⟨scalarKernelCLM K 2 hK₀ hA₀ hB₀ (v : Lp ℂ 2 μ), hw⟩ =
      scalarKernelCLM (mulCommKernel f K 1) 2 hK₁ hA₁ hB₁ (v : Lp ℂ 2 μ) := by
  have hK₀' : AEStronglyMeasurable (uncurry (mulCommKernel f K 0)) (μ.prod μ) := by
    simpa only [mulCommKernel_zero_eq] using hK₀
  have hA₀' : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K 0 x y‖ₑ ∂μ ≤ A₀ := by
    simpa only [mulCommKernel_zero] using hA₀
  have hB₀' : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K 0 x y‖ₑ ∂μ ≤ B₀ := by
    simpa only [mulCommKernel_zero] using hB₀
  have hw' : scalarKernelCLM (mulCommKernel f K 0) 2 hK₀' hA₀' hB₀' (v : Lp ℂ 2 μ) ∈
      (mulRealLp μ f).domain := by
    simpa only [mulCommKernel_zero_eq] using hw
  simpa only [mulCommKernel_zero_eq, zero_add] using
    scalarKernelCLM_comp_mulRealLp_sub hK₀' hA₀' hB₀' hK₁ hA₁ hB₁ v hw'

end CommutatorIdentities

/-! ### Section 3: Metric / Lipschitz Schur commutator bounds -/

section LipschitzSchur

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α}

omit [MeasurableSpace α] in
private theorem enorm_mulCommKernel_le_of_lip {f : α → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ x y, |f y - f x| ≤ L * dist x y) (K : α → α → ℂ) (k : ℕ) (x y : α) :
    ‖mulCommKernel f K k x y‖ₑ ≤
      ((NNReal.mk L hL ^ k : ℝ≥0) : ℝ≥0∞) * (‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ k)) := by
  rw [enorm_mulCommKernel]
  have hpow : |f y - f x| ^ k ≤ L ^ k * dist x y ^ k := by
    calc |f y - f x| ^ k ≤ (L * dist x y) ^ k :=
          pow_le_pow_left₀ (abs_nonneg _) (hf_lip x y) k
      _ = L ^ k * dist x y ^ k := mul_pow L (dist x y) k
  calc ENNReal.ofReal |f y - f x| ^ k * ‖K x y‖ₑ
      = ENNReal.ofReal (|f y - f x| ^ k) * ‖K x y‖ₑ := by
          rw [ENNReal.ofReal_pow (abs_nonneg _)]
    _ ≤ ENNReal.ofReal (L ^ k * dist x y ^ k) * ‖K x y‖ₑ := by
          gcongr
    _ = ((NNReal.mk L hL ^ k : ℝ≥0) : ℝ≥0∞) * (‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ k)) := by
          rw [ENNReal.ofReal_mul (pow_nonneg hL k), ENNReal.coe_pow,
            ← ENNReal.ofReal_eq_coe_nnreal hL, ENNReal.ofReal_pow hL]
          ring

/-- Row Schur bound `NNReal.mk L hL ^ k * A_k` for the `k`-th commutator kernel under a `k`-th
distance-moment row bound on `K` and a Lipschitz bound `|f y - f x| ≤ L * dist x y`. -/
theorem ae_lintegral_enorm_mulCommKernel_row_le {f : α → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ x y, |f y - f x| ≤ L * dist x y) {K : α → α → ℂ} {k : ℕ} {A_k : ℝ≥0}
    (hA_k : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ k) ∂μ ≤ A_k) :
    ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤ ((NNReal.mk L hL ^ k * A_k : ℝ≥0) : ℝ≥0∞) := by
  filter_upwards [hA_k] with x hx
  calc ∫⁻ y, ‖mulCommKernel f K k x y‖ₑ ∂μ
      ≤ ∫⁻ y, ((NNReal.mk L hL ^ k : ℝ≥0) : ℝ≥0∞) *
          (‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ k)) ∂μ :=
        lintegral_mono fun y ↦ enorm_mulCommKernel_le_of_lip hL hf_lip K k x y
    _ = ((NNReal.mk L hL ^ k : ℝ≥0) : ℝ≥0∞) *
          ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ k) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ ((NNReal.mk L hL ^ k : ℝ≥0) : ℝ≥0∞) * A_k := by gcongr
    _ = ((NNReal.mk L hL ^ k * A_k : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul _ _).symm

/-- Column Schur bound `NNReal.mk L hL ^ k * B_k` for the `k`-th commutator kernel under a `k`-th
distance-moment column bound on `K` and a Lipschitz bound `|f y - f x| ≤ L * dist x y`. -/
theorem ae_lintegral_enorm_mulCommKernel_col_le {f : α → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ x y, |f y - f x| ≤ L * dist x y) {K : α → α → ℂ} {k : ℕ} {B_k : ℝ≥0}
    (hB_k : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ k) ∂μ ≤ B_k) :
    ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤ ((NNReal.mk L hL ^ k * B_k : ℝ≥0) : ℝ≥0∞) := by
  filter_upwards [hB_k] with y hy
  calc ∫⁻ x, ‖mulCommKernel f K k x y‖ₑ ∂μ
      ≤ ∫⁻ x, ((NNReal.mk L hL ^ k : ℝ≥0) : ℝ≥0∞) *
          (‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ k)) ∂μ :=
        lintegral_mono fun x ↦ enorm_mulCommKernel_le_of_lip hL hf_lip K k x y
    _ = ((NNReal.mk L hL ^ k : ℝ≥0) : ℝ≥0∞) *
          ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ k) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ ((NNReal.mk L hL ^ k : ℝ≥0) : ℝ≥0∞) * B_k := by gcongr
    _ = ((NNReal.mk L hL ^ k * B_k : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul _ _).symm

/-- Sharp `L²` operator-norm bound `‖T_{K_k}‖ ≤ L^k √(A_k B_k)` for the `k`-th iterated
commutator kernel under `k`-th distance-moment Schur bounds `(A_k, B_k)` on `K`. -/
theorem norm_scalarKernelCLM_mulCommKernel_le [SFinite μ] {f : α → ℝ} (hf : Measurable f)
    {L : ℝ} (hL : 0 ≤ L) (hf_lip : ∀ x y, |f y - f x| ≤ L * dist x y)
    {K : α → α → ℂ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ))
    {n k : ℕ} (hk : k ≤ n + 1)
    {A B : ℕ → ℝ≥0}
    (hA : ∀ m ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ m) ∂μ ≤ A m)
    (hB : ∀ m ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ m) ∂μ ≤ B m)
    (hA₀ : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A 0)
    (hB₀ : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B 0) :
    have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := fact_one_le_two_ennreal
    let hA_k : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤
        ((NNReal.mk L hL ^ k * A k : ℝ≥0) : ℝ≥0∞) :=
      ae_lintegral_enorm_mulCommKernel_row_le hL hf_lip <| by
        rcases eq_or_ne k 0 with rfl | hk0
        · simpa only [pow_zero, ENNReal.ofReal_one, mul_one] using hA₀
        · exact hA k (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hk0, hk⟩)
    let hB_k : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤
        ((NNReal.mk L hL ^ k * B k : ℝ≥0) : ℝ≥0∞) :=
      ae_lintegral_enorm_mulCommKernel_col_le hL hf_lip <| by
        rcases eq_or_ne k 0 with rfl | hk0
        · simpa only [pow_zero, ENNReal.ofReal_one, mul_one] using hB₀
        · exact hB k (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hk0, hk⟩)
    ‖scalarKernelCLM (mulCommKernel f K k) 2
        (aestronglyMeasurable_mulCommKernel hf hK k) hA_k hB_k‖ ≤
      L ^ k * Real.sqrt ((A k : ℝ) * (B k : ℝ)) := by
  intro _ hA_k hB_k
  refine (norm_scalarKernelCLM_two_le
    (aestronglyMeasurable_mulCommKernel hf hK k) hA_k hB_k).trans_eq ?_
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_mk,
    show (L ^ k * (A k : ℝ)) * (L ^ k * (B k : ℝ)) =
      (L ^ k) ^ 2 * ((A k : ℝ) * (B k : ℝ)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hL k)]

/-- Convenience specialization of `norm_scalarKernelCLM_mulCommKernel_le` for a `LipschitzWith L f`
function `f`. -/
theorem norm_scalarKernelCLM_mulCommKernel_le_of_lipschitzWith [OpensMeasurableSpace α]
    [SFinite μ] {L : ℝ≥0} {f : α → ℝ} (hf : LipschitzWith L f)
    {K : α → α → ℂ} (hK : AEStronglyMeasurable (uncurry K) (μ.prod μ))
    {n k : ℕ} (hk : k ≤ n + 1)
    {A B : ℕ → ℝ≥0}
    (hA : ∀ m ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ m) ∂μ ≤ A m)
    (hB : ∀ m ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ m) ∂μ ≤ B m)
    (hA₀ : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A 0)
    (hB₀ : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B 0) :
    have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := fact_one_le_two_ennreal
    let hf_lip : ∀ x y, |f y - f x| ≤ (L : ℝ) * dist x y := fun x y ↦ by
      rw [← Real.dist_eq, dist_comm x y]
      exact hf.dist_le_mul y x
    let hA_k : ∀ᵐ x ∂μ, ∫⁻ y, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤
        ((NNReal.mk (L : ℝ) L.coe_nonneg ^ k * A k : ℝ≥0) : ℝ≥0∞) :=
      ae_lintegral_enorm_mulCommKernel_row_le L.coe_nonneg hf_lip <| by
        rcases eq_or_ne k 0 with rfl | hk0
        · simpa only [pow_zero, ENNReal.ofReal_one, mul_one] using hA₀
        · exact hA k (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hk0, hk⟩)
    let hB_k : ∀ᵐ y ∂μ, ∫⁻ x, ‖mulCommKernel f K k x y‖ₑ ∂μ ≤
        ((NNReal.mk (L : ℝ) L.coe_nonneg ^ k * B k : ℝ≥0) : ℝ≥0∞) :=
      ae_lintegral_enorm_mulCommKernel_col_le L.coe_nonneg hf_lip <| by
        rcases eq_or_ne k 0 with rfl | hk0
        · simpa only [pow_zero, ENNReal.ofReal_one, mul_one] using hB₀
        · exact hB k (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hk0, hk⟩)
    ‖scalarKernelCLM (mulCommKernel f K k) 2
        (aestronglyMeasurable_mulCommKernel hf.continuous.measurable hK k) hA_k hB_k‖ ≤
      (L : ℝ) ^ k * Real.sqrt ((A k : ℝ) * (B k : ℝ)) := by
  intro _ hf_lip hA_k hB_k
  exact norm_scalarKernelCLM_mulCommKernel_le hf.continuous.measurable
    L.coe_nonneg hf_lip hK hk hA hB hA₀ hB₀

end LipschitzSchur

/-! ### Section 4: Radial convolution kernels on `ℝ^d` and Japanese-bracket witnesses -/

section RadialConvolution

private theorem measurePreserving_sub_snd {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] [MeasurableSub₂ G] (μ ν : Measure G) [Measure.IsAddRightInvariant μ]
    [SigmaFinite μ] [SigmaFinite ν] :
    MeasurePreserving (fun p : G × G ↦ (p.1 - p.2, p.2)) (μ.prod ν) (μ.prod ν) := by
  have hmeas : Measurable fun p : G × G ↦ (p.1 - p.2, p.2) :=
    (measurable_fst.sub measurable_snd).prodMk measurable_snd
  refine ⟨hmeas, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.prod hs ht),
    Measure.prod_apply_symm (hmeas (MeasurableSet.prod hs ht))]
  have hslice : ∀ y : G,
      μ ((fun x : G ↦ (x, y)) ⁻¹' ((fun p : G × G ↦ (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t))) =
        t.indicator (fun _ ↦ μ s) y := fun y ↦ by
    by_cases hy : y ∈ t
    · have hset : (fun x : G ↦ (x, y)) ⁻¹' ((fun p : G × G ↦ (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t)) =
          (· - y) ⁻¹' s := by
        ext x; simp [hy]
      rw [hset, Set.indicator_of_mem hy]
      simpa only [sub_eq_add_neg] using measure_preimage_add_right μ (-y) s
    · have hset : (fun x : G ↦ (x, y)) ⁻¹' ((fun p : G × G ↦ (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t)) =
          ∅ := by
        ext x; simp [hy]
      rw [hset, Set.indicator_of_notMem hy, measure_empty]
  simp_rw [hslice]
  exact lintegral_indicator_const ht (μ s)

/-- Product-measure strong measurability of a difference/convolution kernel `(x, y) ↦ J (x - y)`
on `EuclideanSpace ℝ (Fin d)`. -/
theorem aestronglyMeasurable_sub_kernel {d : ℕ} {J : EuclideanSpace ℝ (Fin d) → ℂ}
    (hJ : AEStronglyMeasurable J volume) :
    AEStronglyMeasurable (uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦ J (x - y))
      (volume.prod volume) :=
  hJ.comp_fst.comp_quasiMeasurePreserving
    (measurePreserving_sub_snd volume volume).quasiMeasurePreserving

/-- Exact row moment integral of a translation-invariant kernel `(x, y) ↦ J (x - y)` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem lintegral_enorm_sub_kernel_moment_row {d : ℕ} {J : EuclideanSpace ℝ (Fin d) → ℂ}
    {k : ℕ} (hk : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ k * ‖J z‖) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ‖J (x - y)‖ₑ * ENNReal.ofReal (dist x y ^ k) ∂volume =
      ((Real.toNNReal (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ k * ‖J z‖ ∂volume) : ℝ≥0) :
        ℝ≥0∞) := by
  simp_rw [dist_eq_norm]
  rw [lintegral_sub_left_eq_self (fun z ↦ ‖J z‖ₑ * ENNReal.ofReal (‖z‖ ^ k)) x,
    show (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖J z‖ₑ * ENNReal.ofReal (‖z‖ ^ k)) =
      fun z ↦ ENNReal.ofReal (‖z‖ ^ k * ‖J z‖) from funext fun z ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm],
    ← ofReal_integral_eq_lintegral_ofReal hk (.of_forall fun _ ↦ by positivity),
    ENNReal.ofReal_eq_coe_nnreal (integral_nonneg fun _ ↦ by positivity)]
  congr 1
  exact Subtype.ext (Real.coe_toNNReal _ (integral_nonneg fun _ ↦ by positivity)).symm

/-- Exact column moment integral of a translation-invariant kernel `(x, y) ↦ J (x - y)` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem lintegral_enorm_sub_kernel_moment_col {d : ℕ} {J : EuclideanSpace ℝ (Fin d) → ℂ}
    {k : ℕ} (hk : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ k * ‖J z‖) volume)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x, ‖J (x - y)‖ₑ * ENNReal.ofReal (dist x y ^ k) ∂volume =
      ((Real.toNNReal (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ k * ‖J z‖ ∂volume) : ℝ≥0) :
        ℝ≥0∞) := by
  simp_rw [dist_eq_norm]
  rw [lintegral_sub_right_eq_self (fun z ↦ ‖J z‖ₑ * ENNReal.ofReal (‖z‖ ^ k)) y,
    show (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖J z‖ₑ * ENNReal.ofReal (‖z‖ ^ k)) =
      fun z ↦ ENNReal.ofReal (‖z‖ ^ k * ‖J z‖) from funext fun z ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm],
    ← ofReal_integral_eq_lintegral_ofReal hk (.of_forall fun _ ↦ by positivity),
    ENNReal.ofReal_eq_coe_nnreal (integral_nonneg fun _ ↦ by positivity)]
  congr 1
  exact Subtype.ext (Real.coe_toNNReal _ (integral_nonneg fun _ ↦ by positivity)).symm

/-- Moment Schur bounds for a radial/translation-invariant convolution kernel `(x, y) ↦ J (x - y)`
on `EuclideanSpace ℝ (Fin d)`: if `‖z‖ ^ k * ‖J z‖` is integrable for all `0 ≤ k ≤ n + 1`, then
`(x, y) ↦ J (x - y)` satisfies both unweighted (`k = 0`) Schur bounds and all moment Schur bounds
for `1 ≤ k ≤ n + 1` with constant `M_k = Real.toNNReal (∫ z, ‖z‖ ^ k * ‖J z‖ ∂volume)`. -/
theorem radialConvolution_moment_schur {d n : ℕ} {J : EuclideanSpace ℝ (Fin d) → ℂ}
    (hJ : ∀ k ∈ Finset.Icc 0 (n + 1),
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ k * ‖J z‖) volume) :
    let M : ℕ → ℝ≥0 := fun k ↦
      Real.toNNReal (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ k * ‖J z‖ ∂volume)
    (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∫⁻ y, ‖J (x - y)‖ₑ ∂volume ≤ M 0) ∧
    (∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∫⁻ x, ‖J (x - y)‖ₑ ∂volume ≤ M 0) ∧
    (∀ k ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∫⁻ y, ‖J (x - y)‖ₑ * ENNReal.ofReal (dist x y ^ k) ∂volume ≤ M k) ∧
    (∀ k ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∫⁻ x, ‖J (x - y)‖ₑ * ENNReal.ofReal (dist x y ^ k) ∂volume ≤ M k) := by
  intro M
  have h0 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 0 * ‖J z‖) volume :=
    hJ 0 (Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le _⟩)
  refine ⟨.of_forall fun x ↦ ?_, .of_forall fun y ↦ ?_,
    fun k hk ↦ .of_forall fun x ↦ ?_, fun k hk ↦ .of_forall fun y ↦ ?_⟩
  · have hrow := lintegral_enorm_sub_kernel_moment_row h0 x
    simp only [pow_zero, ENNReal.ofReal_one, mul_one, one_mul] at hrow
    dsimp only [M]; simp only [pow_zero, one_mul]; exact hrow.le
  · have hcol := lintegral_enorm_sub_kernel_moment_col h0 y
    simp only [pow_zero, ENNReal.ofReal_one, mul_one, one_mul] at hcol
    dsimp only [M]; simp only [pow_zero, one_mul]; exact hcol.le
  · have hk' : k ∈ Finset.Icc 0 (n + 1) :=
      Finset.mem_Icc.2 ⟨Nat.zero_le _, (Finset.mem_Icc.1 hk).2⟩
    exact (lintegral_enorm_sub_kernel_moment_row (hJ k hk') x).le
  · have hk' : k ∈ Finset.Icc 0 (n + 1) :=
      Finset.mem_Icc.2 ⟨Nat.zero_le _, (Finset.mem_Icc.1 hk).2⟩
    exact (lintegral_enorm_sub_kernel_moment_col (hJ k hk') y).le

/-- Sharp `L²(ℝ^d)` operator-norm bound `‖T_{K_k}‖ ≤ L^k ∫ ‖z‖^k ‖J(z)‖ dz` for the `k`-th
commutator of a convolution kernel `K(x, y) = J(x - y)` with a Lipschitz profile `f`. -/
theorem norm_scalarKernelCLM_radialConvolution_mulComm_le {d n k : ℕ} (hk : k ≤ n + 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {L : ℝ} (hL : 0 ≤ L) (hf_lip : ∀ x y, |f y - f x| ≤ L * dist x y)
    {J : EuclideanSpace ℝ (Fin d) → ℂ}
    (hJ_meas : AEStronglyMeasurable J volume)
    (hJ : ∀ m ∈ Finset.Icc 0 (n + 1),
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ m * ‖J z‖) volume) :
    have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := fact_one_le_two_ennreal
    let M : ℕ → ℝ≥0 := fun m ↦
      Real.toNNReal (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ m * ‖J z‖ ∂volume)
    let K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x y ↦ J (x - y)
    let hschur := radialConvolution_moment_schur hJ
    let hA_k : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∫⁻ y, ‖mulCommKernel f K k x y‖ₑ ∂volume ≤
          ((NNReal.mk L hL ^ k * M k : ℝ≥0) : ℝ≥0∞) :=
      ae_lintegral_enorm_mulCommKernel_row_le hL hf_lip <| by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [pow_zero, ENNReal.ofReal_one, mul_one, one_mul, M, K]
          simpa only [pow_zero, one_mul] using hschur.1
        · exact hschur.2.2.1 k (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hk0, hk⟩)
    let hB_k : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∫⁻ x, ‖mulCommKernel f K k x y‖ₑ ∂volume ≤
          ((NNReal.mk L hL ^ k * M k : ℝ≥0) : ℝ≥0∞) :=
      ae_lintegral_enorm_mulCommKernel_col_le hL hf_lip <| by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [pow_zero, ENNReal.ofReal_one, mul_one, one_mul, M, K]
          simpa only [pow_zero, one_mul] using hschur.2.1
        · exact hschur.2.2.2 k (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hk0, hk⟩)
    ‖scalarKernelCLM (mulCommKernel f K k) 2
        (aestronglyMeasurable_mulCommKernel hf (aestronglyMeasurable_sub_kernel hJ_meas) k)
        hA_k hB_k‖ ≤
      L ^ k * ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ k * ‖J z‖ ∂volume := by
  intro _ M K hschur hA_k hB_k
  refine (norm_scalarKernelCLM_mulCommKernel_le hf hL hf_lip
    (aestronglyMeasurable_sub_kernel hJ_meas) hk hschur.2.2.1 hschur.2.2.2
    hschur.1 hschur.2.1).trans_eq ?_
  rw [Real.sqrt_mul_self (NNReal.coe_nonneg (M k)),
    Real.coe_toNNReal _ (integral_nonneg fun _ ↦ by positivity)]

/-- Concrete Japanese-bracket moment integrability witness on `EuclideanSpace ℝ (Fin d)`:
for `J(z) = (((1 + ‖z‖ ^ 2) ^ (-a / 2) : ℝ) : ℂ)` with `(d : ℝ) + (n + 1 : ℝ) < a`, every moment
`‖z‖ ^ k * ‖J z‖` (`0 ≤ k ≤ n + 1`) is integrable with respect to `volume`. -/
theorem integrable_japaneseBracket_rpow_moment {d n k : ℕ} {a : ℝ}
    (ha : (d : ℝ) + (n + 1 : ℝ) < a) (hk : k ≤ n + 1) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ ^ k * ‖(((1 + ‖z‖ ^ 2) ^ (-a / 2) : ℝ) : ℂ)‖) volume := by
  have hk_real : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
  have hnr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < a - (k : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    linarith
  refine (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin d))
    (μ := volume) hnr).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  have hz_pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hpow : ‖z‖ ^ k ≤ (1 + ‖z‖ ^ 2) ^ ((k : ℝ) / 2) := by
    calc ‖z‖ ^ k = Real.sqrt (‖z‖ ^ 2) ^ k := by rw [Real.sqrt_sq (norm_nonneg z)]
      _ = ((‖z‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (k : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_natCast]
      _ = (‖z‖ ^ 2) ^ ((k : ℝ) / 2) := by
          rw [← Real.rpow_mul (sq_nonneg _), one_div_mul_eq_div]
      _ ≤ (1 + ‖z‖ ^ 2) ^ ((k : ℝ) / 2) :=
          Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
  rw [Real.norm_of_nonneg (by positivity), Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
  calc ‖z‖ ^ k * (1 + ‖z‖ ^ 2) ^ (-a / 2)
      ≤ (1 + ‖z‖ ^ 2) ^ ((k : ℝ) / 2) * (1 + ‖z‖ ^ 2) ^ (-a / 2) := by gcongr
    _ = (1 + ‖z‖ ^ 2) ^ (-(a - (k : ℝ)) / 2) := by
        rw [← Real.rpow_add hz_pos]
        congr 1
        ring

/-- Non-vacuity instantiation on `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`: for the
Japanese-bracket kernel `J(z) = (((1 + ‖z‖ ^ 2) ^ (-a / 2) : ℝ) : ℂ)` with
`(d : ℝ) + (n + 1 : ℝ) < a` and any `L`-Lipschitz real profile `f`, the `k`-th commutator
operator (`k ≤ n + 1`) is bounded on `L²(ℝ^d)` with operator norm
`≤ L^k ∫ ‖z‖^k (1 + ‖z‖^2)^{-a/2} dz`. -/
theorem norm_scalarKernelCLM_japaneseBracket_mulComm_le {d n k : ℕ} {a : ℝ}
    (ha : (d : ℝ) + (n + 1 : ℝ) < a) (hk : k ≤ n + 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {L : ℝ} (hL : 0 ≤ L) (hf_lip : ∀ x y, |f y - f x| ≤ L * dist x y) :
    have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := fact_one_le_two_ennreal
    let J : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ (((1 + ‖z‖ ^ 2) ^ (-a / 2) : ℝ) : ℂ)
    let hJ : ∀ m ∈ Finset.Icc 0 (n + 1),
        Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ m * ‖J z‖) volume :=
      fun _ hm ↦ integrable_japaneseBracket_rpow_moment ha (Finset.mem_Icc.1 hm).2
    let M : ℕ → ℝ≥0 := fun m ↦
      Real.toNNReal (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ m * ‖J z‖ ∂volume)
    let K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x y ↦ J (x - y)
    let hschur := radialConvolution_moment_schur hJ
    let hA_k : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∫⁻ y, ‖mulCommKernel f K k x y‖ₑ ∂volume ≤
          ((NNReal.mk L hL ^ k * M k : ℝ≥0) : ℝ≥0∞) :=
      ae_lintegral_enorm_mulCommKernel_row_le hL hf_lip <| by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [pow_zero, ENNReal.ofReal_one, mul_one, one_mul, M, K]
          simpa only [pow_zero, one_mul] using hschur.1
        · exact hschur.2.2.1 k (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hk0, hk⟩)
    let hB_k : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∫⁻ x, ‖mulCommKernel f K k x y‖ₑ ∂volume ≤
          ((NNReal.mk L hL ^ k * M k : ℝ≥0) : ℝ≥0∞) :=
      ae_lintegral_enorm_mulCommKernel_col_le hL hf_lip <| by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [pow_zero, ENNReal.ofReal_one, mul_one, one_mul, M, K]
          simpa only [pow_zero, one_mul] using hschur.2.1
        · exact hschur.2.2.2 k (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hk0, hk⟩)
    ‖scalarKernelCLM (mulCommKernel f K k) 2
        (aestronglyMeasurable_mulCommKernel hf (aestronglyMeasurable_sub_kernel (by fun_prop)) k)
        hA_k hB_k‖ ≤
      L ^ k * ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ k * ‖J z‖ ∂volume := by
  intro _ J hJ M K hschur hA_k hB_k
  exact norm_scalarKernelCLM_radialConvolution_mulComm_le hk hf hL hf_lip (by fun_prop) hJ

end RadialConvolution

end MeasureTheory
