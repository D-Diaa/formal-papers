/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.SoftplusNetwork.Basic
public import PaperLib.Analysis.Fourier.SpectralBarron.Regularity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative $H^1((0, 1)^d)$ Softplus Two-Layer Approximation of Spectral Barron Functions

Establishes dimension-free $H^1((0, 1)^d)$ approximation rates for `u : SpectralBarron d 2`
($\mathcal{B}^2([0, 1]^d)$) by admissible width-$m$ rescaled Softplus two-layer networks
($\mathrm{sp}_\tau(z) = \tau^{-1}\ln(1 + e^{\tau z})$): canonical Sobolev realization
`SoftplusNetwork.toW1p`, multidimensional cosine product-to-sum expansion
`SpectralBarron.cosineMode_eq_avg_cos_sign_sum`, sharp $10\|u\|/\sqrt{m}$ and logarithmic
$\|u\|(6\ln m + 30)/\sqrt{m}$ $H^1$ bounds (in both `TauCeti.W1p` and explicit integral forms),
and a concrete `[Nontrivial]` witness.

## Main declarations

* `SoftplusNetwork.toW1p`, `SoftplusNetwork.value_toW1p_ae`, `SoftplusNetwork.gradient_toW1p_ae`,
  `SoftplusNetwork.toW1p_zeroFunctionParams`.
* `SpectralBarron.cosineMode_eq_avg_cos_sign_sum`,
  `SpectralBarron.norm_toW1p_sub_softplus_sq_eq_integral`,
  `SpectralBarron.norm_toW1p_sub_softplus_eq_sqrt_integral`.
* `SpectralBarron.exists_softplusTwoLayer_w1p_dist_le_of_one_le`,
  `SpectralBarron.exists_softplusTwoLayer_w1p_dist_le`,
  `SpectralBarron.exists_softplusTwoLayer_w1p_dist_le_log`,
  `SpectralBarron.exists_softplusTwoLayer_integral_dist_le`,
  `SpectralBarron.exists_softplusTwoLayer_integral_dist_le_log`,
  `SpectralBarron.softplusTwoLayer_approx_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Real

/-! ### 1. Private $C^1$-to-$H^1((0, 1)^d)$ Sobolev Embedding Helpers -/

section C1SobolevHelpers

private abbrev H1 (d : ℕ) := TauCeti.W1p volume (SpectralBarron.unitOpenCubeOpens d) 2

private abbrev μCube (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (SpectralBarron.unitOpenCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))

private instance instIsProbμCube (d : ℕ) : IsProbabilityMeasure (μCube d) :=
  SpectralBarron.instIsProbabilityMeasureUnitOpenCube d

private def constH1 (d : ℕ) (c : ℝ) : H1 d :=
  TauCeti.W1p.const (mu := volume) (Omega := SpectralBarron.unitOpenCubeOpens d) (p := 2) c

private lemma memLp_of_continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Continuous f) : MemLp f 2 (μCube d) := by
  obtain ⟨C, hC⟩ :=
    (SpectralBarron.isCompact_unitClosedCube d).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (SpectralBarron.isOpen_unitOpenCube d).measurableSet] with x hx
  exact hC x (SpectralBarron.unitOpenCube_subset_unitClosedCube d hx)

private lemma continuous_grad {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (∇ f) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)

private def c1ToW1p {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) : H1 d :=
  TauCeti.W1p.mk (Omega := SpectralBarron.unitOpenCubeOpens d)
    ((memLp_of_continuous hf.continuous).toLp f)
    ((memLp_of_continuous (continuous_grad hf)).toLp (∇ f)) (by
      have h1 := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
        (Ω := SpectralBarron.unitOpenCubeOpens d) hf.contDiffOn
      refine (h1.congr_ae (memLp_of_continuous hf.continuous).coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [(memLp_of_continuous (continuous_grad hf)).coeFn_toLp] with x hx
      change innerSL ℝ (∇ f x) = innerSL ℝ _; rw [hx])

private lemma value_c1ToW1p_ae {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) :
    ⇑(TauCeti.W1p.value (c1ToW1p hf)) =ᵐ[μCube d] f := by
  rw [c1ToW1p, TauCeti.W1p.value_mk]; exact (memLp_of_continuous hf.continuous).coeFn_toLp

private lemma gradient_c1ToW1p_ae {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) : ⇑(TauCeti.W1p.gradient (c1ToW1p hf)) =ᵐ[μCube d] ∇ f := by
  rw [c1ToW1p, TauCeti.W1p.gradient_mk]; exact (memLp_of_continuous (continuous_grad hf)).coeFn_toLp

private lemma c1ToW1p_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    c1ToW1p (hf.sub hg) = c1ToW1p hf - c1ToW1p hg := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  filter_upwards [value_c1ToW1p_ae (hf.sub hg), TauCeti.W1p.value_sub_ae (c1ToW1p hf) (c1ToW1p hg),
    value_c1ToW1p_ae hf, value_c1ToW1p_ae hg] with x hfg hsub h1 h2
  rw [hfg, hsub, Pi.sub_apply, h1, h2]

private lemma norm_c1ToW1p_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h0 : ∀ x ∈ SpectralBarron.unitOpenCube d, |f x| ≤ M₀)
    (h1 : ∀ x ∈ SpectralBarron.unitOpenCube d, ‖∇ f x‖ ≤ M₁) :
    ‖c1ToW1p hf‖ ≤ Real.sqrt (M₀ ^ 2 + M₁ ^ 2) := by
  have hv : ‖TauCeti.W1p.value (c1ToW1p hf)‖ ≤ M₀ := by
    have h := Lp.norm_le_of_ae_bound (f := TauCeti.W1p.value (c1ToW1p hf)) hM₀ (by
      filter_upwards [value_c1ToW1p_ae hf,
        ae_restrict_mem (SpectralBarron.isOpen_unitOpenCube d).measurableSet] with x hval hx
      rw [hval, Real.norm_eq_abs]; exact h0 x hx)
    simpa [measureUnivNNReal] using h
  have hg : ‖TauCeti.W1p.gradient (c1ToW1p hf)‖ ≤ M₁ := by
    have h := Lp.norm_le_of_ae_bound (f := TauCeti.W1p.gradient (c1ToW1p hf)) hM₁ (by
      filter_upwards [gradient_c1ToW1p_ae hf,
        ae_restrict_mem (SpectralBarron.isOpen_unitOpenCube d).measurableSet] with x hgrad hx
      rw [hgrad]; exact h1 x hx)
    simpa [measureUnivNNReal] using h
  refine Real.le_sqrt_of_sq_le ?_; rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  exact add_le_add (sq_le_sq' (by linarith [norm_nonneg (TauCeti.W1p.value (c1ToW1p hf))]) hv)
    (sq_le_sq' (by linarith [norm_nonneg (TauCeti.W1p.gradient (c1ToW1p hf))]) hg)

private lemma abs_inner_le_one_of_mem_openCube {d : ℕ} {w x : EuclideanSpace ℝ (Fin d)}
    (hw : ∑ j : Fin d, |w.ofLp j| = 1) (hx : x ∈ SpectralBarron.unitOpenCube d) : |⟪w, x⟫_ℝ| ≤ 1 :=
  (PaperLib.SoftplusNetwork.abs_inner_le_sum_abs_of_mem_unitClosedCube
    (fun j ↦ Ioo_subset_Icc_self (hx j))).trans_eq hw

private lemma inv_two_pow_mul_two_pow (d : ℕ) : (2 : ℝ)⁻¹ ^ d * ((2 ^ d : ℕ) : ℝ) = 1 := by
  push_cast; rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]

private lemma norm_avg_bool_sum_le {d : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    {f : (Fin d → Bool) → V} {M : ℝ} (hf : ∀ σ, ‖f σ‖ ≤ M) :
    (2 : ℝ)⁻¹ ^ d * ‖∑ σ : Fin d → Bool, f σ‖ ≤ M := by
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ hf σ))
    (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_two_pow_mul_two_pow, one_mul]

private lemma value_barronToW1p_ae {d : ℕ} (u : SpectralBarron d 2) :
    ⇑(TauCeti.W1p.value (SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) u)) =ᵐ[μCube d]
      u.eval :=
  (SpectralBarron.value_toW1p (by norm_num : (1 : ℝ) ≤ 2) u) ▸ SpectralBarron.coeFn_toL2 u

private lemma norm_sub_le_four_add {V : Type*} [SeminormedAddCommGroup V]
    (a b c g₁ g₂ d e : V) (he : e = c + d) :
    ‖a - e‖ ≤ ‖a - b‖ + ‖b - (c + g₁)‖ + ‖g₁ - g₂‖ + ‖g₂ - d‖ := by
  subst he
  have t1 := norm_sub_le_norm_sub_add_norm_sub a b (c + d)
  have t2 := norm_sub_le_norm_sub_add_norm_sub b (c + g₁) (c + d)
  have t3 := norm_sub_le_norm_sub_add_norm_sub (c + g₁) (c + g₂) (c + d)
  rw [add_sub_add_left_eq_sub g₁ g₂ c, add_sub_add_left_eq_sub g₂ d c] at t3; linarith

end C1SobolevHelpers

/-! ### 2. Canonical $H^1((0, 1)^d)$ Realization of Rescaled Softplus Networks -/

namespace SoftplusNetwork

section ToW1p

open PaperLib.SoftplusNetwork

variable {d m : ℕ}

/-- Canonical $H^1((0, 1)^d)$ realization of a rescaled Softplus two-layer neural network
`PaperLib.SoftplusNetwork.eval (Real.rescaledSoftplus τ) p`. -/
def toW1p (τ : ℝ) (p : TwoLayerNetParams d m) :
    TauCeti.W1p volume (SpectralBarron.unitOpenCubeOpens d) 2 :=
  c1ToW1p (contDiff_eval (Real.contDiff_rescaledSoftplus τ) p)

/-- The value component of `SoftplusNetwork.toW1p τ p` agrees almost everywhere on $(0, 1)^d$ with
`PaperLib.SoftplusNetwork.eval (Real.rescaledSoftplus τ) p`. -/
theorem value_toW1p_ae (τ : ℝ) (p : TwoLayerNetParams d m) :
    ⇑(TauCeti.W1p.value (toW1p τ p)) =ᵐ[volume.restrict (SpectralBarron.unitOpenCube d)]
      eval (Real.rescaledSoftplus τ) p :=
  value_c1ToW1p_ae (contDiff_eval (Real.contDiff_rescaledSoftplus τ) p)

/-- The weak gradient of `SoftplusNetwork.toW1p τ p` agrees almost everywhere on $(0, 1)^d$ with
the classical gradient `∇ (PaperLib.SoftplusNetwork.eval (Real.rescaledSoftplus τ) p)`. -/
theorem gradient_toW1p_ae (τ : ℝ) (p : TwoLayerNetParams d m) :
    ⇑(TauCeti.W1p.gradient (toW1p τ p)) =ᵐ[volume.restrict (SpectralBarron.unitOpenCube d)]
      ∇ (eval (Real.rescaledSoftplus τ) p) :=
  gradient_c1ToW1p_ae (contDiff_eval (Real.contDiff_rescaledSoftplus τ) p)

/-- The zero-function parameter tuple `zeroFunctionParams hd m` maps to `0` in $H^1((0, 1)^d)$. -/
@[simp]
theorem toW1p_zeroFunctionParams (τ : ℝ) (hd : 1 ≤ d) (m : ℕ) :
    toW1p τ (zeroFunctionParams hd m) = 0 := by
  apply TauCeti.W1p.ext_value; apply Lp.ext; rw [← TauCeti.W1p.valueL_apply (u := 0), map_zero]
  filter_upwards [value_toW1p_ae τ (zeroFunctionParams hd m),
    Lp.coeFn_zero ℝ 2 (μCube d)] with x h1 h2
  rw [h1, eval_zeroFunctionParams, h2]; rfl

end ToW1p

end SoftplusNetwork

/-! ### 3. Integral Norm Identity and Multidimensional Cosine Product-to-Sum Expansion -/

namespace SpectralBarron

section IntegralIdentity

variable {d m : ℕ}

/-- Exact integral formula for the squared $H^1((0, 1)^d)$ distance between
`u : SpectralBarron d 2` and a rescaled Softplus two-layer network `SoftplusNetwork.toW1p τ p`. -/
theorem norm_toW1p_sub_softplus_sq_eq_integral (τ : ℝ)
    (u : SpectralBarron d 2) (p : PaperLib.SoftplusNetwork.TwoLayerNetParams d m) :
    ‖SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) u - SoftplusNetwork.toW1p τ p‖ ^ 2 =
      ∫ x in SpectralBarron.unitOpenCube d,
        ((u.eval x - PaperLib.SoftplusNetwork.eval (Real.rescaledSoftplus τ) p x) ^ 2 +
          ‖∇ u.eval x -
            ∇ (PaperLib.SoftplusNetwork.eval (Real.rescaledSoftplus τ) p) x‖ ^ 2) := by
  set U := SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) u
  set V := SoftplusNetwork.toW1p τ p
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  have hval_ae : (fun x ↦ (TauCeti.W1p.value (U - V) x) ^ 2) =ᵐ[μCube d]
      fun x ↦ (u.eval x - PaperLib.SoftplusNetwork.eval (Real.rescaledSoftplus τ) p x) ^ 2 := by
    filter_upwards [TauCeti.W1p.value_sub_ae U V, value_barronToW1p_ae u,
      SoftplusNetwork.value_toW1p_ae τ p] with x hsub hu hv
    rw [hsub, Pi.sub_apply, hu, hv]
  have hgrad_ae : (fun x ↦ ‖TauCeti.W1p.gradient (U - V) x‖ ^ 2) =ᵐ[μCube d]
      fun x ↦ ‖∇ u.eval x -
        ∇ (PaperLib.SoftplusNetwork.eval (Real.rescaledSoftplus τ) p) x‖ ^ 2 := by
    have hgsub : ⇑(TauCeti.W1p.gradient (U - V)) =ᵐ[μCube d]
        ⇑(TauCeti.W1p.gradient U) - ⇑(TauCeti.W1p.gradient V) := by
      rw [TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [hgsub, SpectralBarron.gradient_toW1p_ae (by norm_num : (1 : ℝ) ≤ 2) u,
      SoftplusNetwork.gradient_toW1p_ae τ p] with x hsub hu hv
    rw [hsub, Pi.sub_apply, hu, hv]
  have hint1 : Integrable (fun x ↦ (TauCeti.W1p.value (U - V) x) ^ 2) (μCube d) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (TauCeti.W1p.value (U - V))).aestronglyMeasurable)
      |>.mp (Lp.memLp (TauCeti.W1p.value (U - V)))).congr
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [← integral_add hint1 (Lp.memLp (TauCeti.W1p.gradient (U - V))).norm.integrable_sq]
  exact integral_congr_ae (hval_ae.add hgrad_ae)

/-- Exact square-root integral formula for the $H^1((0, 1)^d)$ distance between
`u : SpectralBarron d 2` and a rescaled Softplus two-layer network `SoftplusNetwork.toW1p τ p`. -/
theorem norm_toW1p_sub_softplus_eq_sqrt_integral (τ : ℝ)
    (u : SpectralBarron d 2) (p : PaperLib.SoftplusNetwork.TwoLayerNetParams d m) :
    ‖SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) u - SoftplusNetwork.toW1p τ p‖ =
      Real.sqrt (∫ x in SpectralBarron.unitOpenCube d,
        ((u.eval x - PaperLib.SoftplusNetwork.eval (Real.rescaledSoftplus τ) p x) ^ 2 +
          ‖∇ u.eval x -
            ∇ (PaperLib.SoftplusNetwork.eval (Real.rescaledSoftplus τ) p) x‖ ^ 2)) := by
  rw [← norm_toW1p_sub_softplus_sq_eq_integral τ u p, Real.sqrt_sq (norm_nonneg _)]

end IntegralIdentity

section CosineProductToSum

private lemma prod_cos_eq_avg_cos_sign_sum :
    ∀ {d : ℕ} (θ : Fin d → ℝ), ∏ i : Fin d, Real.cos (θ i) =
      (2 : ℝ)⁻¹ ^ d * ∑ σ : Fin d → Bool, Real.cos (∑ i : Fin d, if σ i then θ i else -θ i)
  | 0, _ => by simp
  | d + 1, θ => by
    rw [Fin.prod_univ_castSucc, prod_cos_eq_avg_cos_sign_sum (fun i : Fin d ↦ θ i.castSucc),
      mul_assoc, Finset.sum_mul]
    have hcos : ∀ a b : ℝ, Real.cos a * Real.cos b =
        (2 : ℝ)⁻¹ * (Real.cos (a + b) + Real.cos (a - b)) := fun a b ↦ by
      linarith [Real.cos_add a b, Real.cos_sub a b]
    simp_rw [hcos, ← Finset.mul_sum, ← mul_assoc, ← pow_succ]; congr 1
    let e : (Fin d → Bool) × Bool ≃ (Fin (d + 1) → Bool) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun τ ↦ (fun i ↦ τ i.castSucc, τ (Fin.last d))
        left_inv := fun ⟨_, _⟩ ↦ by ext i <;> simp
        right_inv := fun _ ↦ by ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Fintype.sum_bool]
    congr 1 <;> (congr 1; rw [Fin.sum_univ_castSucc]; simp [e, sub_eq_add_neg])

/-- Product-to-sum expansion of every multidimensional Fourier-cosine mode into $2^d$ signed
plane-wave cosine modes:
$\Phi_k(x) = 2^{-d} \sum_{\sigma \in \{\mathrm{false}, \mathrm{true}\}^d}
\cos\bigl(\pi \sum_{i=1}^d \mathrm{sgn}(\sigma_i) k_i x_i\bigr)$. -/
theorem cosineMode_eq_avg_cos_sign_sum {d : ℕ} (k : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    cosineMode k x = (2 : ℝ)⁻¹ ^ d * ∑ σ : Fin d → Bool,
      Real.cos (π * ∑ i : Fin d, (if σ i then (k i : ℝ) else -(k i : ℝ)) * x i) := by
  rw [cosineMode_apply, prod_cos_eq_avg_cos_sign_sum]; congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

end CosineProductToSum

/-! ### 4. Softplus Ridge Atoms, Cosine Smoothing, and Riemann-Sum Approximation in $H^1$ -/

section SmoothBarronApproximation

private lemma hasGradientAt_comp_inner {d : ℕ} {φ : ℝ → ℝ} {φ' : ℝ}
    (w x : EuclideanSpace ℝ (Fin d)) (hφ : HasDerivAt φ φ' ⟪w, x⟫_ℝ) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ φ ⟪w, y⟫_ℝ) (φ' • w) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w :=
    funext fun y ↦ (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (x := w) (y := y)).symm
  exact hφ.comp_hasFDerivAt x (by
    simpa only [heq] using (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w).hasFDerivAt)

private lemma contDiff_one_comp_inner {d : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (w : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ φ ⟪w, y⟫_ℝ) :=
  hφ.comp (ContDiff.inner (𝕜 := ℝ) contDiff_const contDiff_id)

private lemma contDiff_one_cosSoftplusApprox (ξ τ : ℝ) :
    ContDiff ℝ 1 (Real.cosSoftplusApprox ξ τ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (Real.hasDerivAt_cosSoftplusApprox ξ τ z).differentiableAt, ?_⟩
  rw [show deriv (Real.cosSoftplusApprox ξ τ) = fun z ↦
      -ξ ^ 2 * ∫ t in (0 : ℝ)..1, Real.cos (ξ * t) *
        (deriv (Real.rescaledSoftplus τ) (z - t) - deriv (Real.rescaledSoftplus τ) (-z - t)) from
    funext (Real.deriv_cosSoftplusApprox ξ τ)]
  have hc := Real.continuous_deriv_rescaledSoftplus τ
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((Real.continuous_cos.comp (continuous_const.mul continuous_snd)).mul
      ((hc.comp (continuous_fst.sub continuous_snd)).sub
        (hc.comp (continuous_fst.neg.sub continuous_snd)))) 0 1)

private def cosSoftplusIntegral (ξ τ z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    Real.cos (ξ * t) * (Real.rescaledSoftplus τ (z - t) + Real.rescaledSoftplus τ (-z - t))

private lemma cosSoftplusIntegral_eq {ξ : ℝ} (hξ : ξ ≠ 0) (τ z : ℝ) :
    cosSoftplusIntegral ξ τ z = (ξ ^ 2)⁻¹ * (1 - Real.cosSoftplusApprox ξ τ z) := by
  rw [cosSoftplusIntegral, Real.cosSoftplusApprox_def]; field_simp [hξ]; ring

private lemma contDiff_one_cosSoftplusIntegral {ξ : ℝ} (hξ : ξ ≠ 0) (τ : ℝ) :
    ContDiff ℝ 1 (cosSoftplusIntegral ξ τ) := by
  rw [show cosSoftplusIntegral ξ τ = fun z ↦ (ξ ^ 2)⁻¹ * (1 - Real.cosSoftplusApprox ξ τ z) from
    funext (cosSoftplusIntegral_eq hξ τ)]
  exact contDiff_const.mul (contDiff_const.sub (contDiff_one_cosSoftplusApprox ξ τ))

private lemma hasDerivAt_cosSoftplusIntegral {ξ : ℝ} (hξ : ξ ≠ 0) (τ z : ℝ) :
    HasDerivAt (cosSoftplusIntegral ξ τ) (∫ t in (0 : ℝ)..1, Real.cos (ξ * t) *
      (deriv (Real.rescaledSoftplus τ) (z - t) - deriv (Real.rescaledSoftplus τ) (-z - t))) z := by
  rw [show cosSoftplusIntegral ξ τ = fun y ↦ (ξ ^ 2)⁻¹ * (1 - Real.cosSoftplusApprox ξ τ y) from
    funext (cosSoftplusIntegral_eq hξ τ)]
  convert ((Real.hasDerivAt_cosSoftplusApprox ξ τ z).const_sub 1).const_mul (ξ ^ 2)⁻¹ using 1
  field_simp [hξ]

private lemma contDiff_one_ridgeAtom {d : ℕ} (τ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.rescaledSoftplus τ (⟪w, y⟫_ℝ - t)) :=
  contDiff_one_comp_inner (φ := fun z ↦ Real.rescaledSoftplus τ (z - t))
    ((Real.contDiff_rescaledSoftplus τ).comp (contDiff_id.sub contDiff_const)) w

private def ridgeAtomW1p {d : ℕ} (τ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (t : ℝ) : H1 d :=
  c1ToW1p (contDiff_one_ridgeAtom τ w t)

private lemma value_ridgeAtomW1p_ae {d : ℕ} (τ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ⇑(TauCeti.W1p.value (ridgeAtomW1p τ w t)) =ᵐ[μCube d]
      fun x ↦ Real.rescaledSoftplus τ (⟪w, x⟫_ℝ - t) :=
  value_c1ToW1p_ae (contDiff_one_ridgeAtom τ w t)

private lemma norm_ridgeAtomW1p_le {d : ℕ} {τ : ℝ} (hτ : 1 ≤ τ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ∑ j : Fin d, |w.ofLp j| = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖ridgeAtomW1p τ w t‖ ≤ Real.sqrt 10 := by
  have hnorm_w : ‖w‖ ≤ 1 := (PaperLib.SoftplusNetwork.norm_le_sum_abs_ofLp w).trans_eq hw
  have h := norm_c1ToW1p_le (contDiff_one_ridgeAtom τ w t) (M₀ := 3) (M₁ := 1)
    (by norm_num) (by norm_num)
    (fun x hx ↦ Real.abs_rescaledSoftplus_le_three hτ (by
      have hin := abs_inner_le_one_of_mem_openCube hw hx
      have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
      linarith [abs_sub (⟪w, x⟫_ℝ) t]))
    (fun x _ ↦ by
      have hd : HasDerivAt (fun z ↦ Real.rescaledSoftplus τ (z - t))
          (deriv (Real.rescaledSoftplus τ) (⟪w, x⟫_ℝ - t)) ⟪w, x⟫_ℝ := by
        simpa only [Function.comp_def, mul_one] using
          ((Real.differentiable_rescaledSoftplus τ (⟪w, x⟫_ℝ - t)).hasDerivAt).comp ⟪w, x⟫_ℝ
            ((hasDerivAt_id' ⟪w, x⟫_ℝ).sub_const t)
      rw [(hasGradientAt_comp_inner w x hd).gradient, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (Real.abs_deriv_rescaledSoftplus_le_one τ _) hnorm_w
        (norm_nonneg w) zero_le_one).trans_eq (one_mul 1))
  simpa only [ridgeAtomW1p, show (3 : ℝ) ^ 2 + 1 ^ 2 = 10 by norm_num] using h

private def cosWaveW1p {d : ℕ} (ξ : ℝ) (w : EuclideanSpace ℝ (Fin d)) : H1 d :=
  c1ToW1p (contDiff_one_comp_inner (φ := fun z ↦ Real.cos (ξ * z))
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) w)

private def cosSoftplusWaveW1p {d : ℕ} (ξ τ : ℝ) (w : EuclideanSpace ℝ (Fin d)) : H1 d :=
  c1ToW1p (contDiff_one_comp_inner (contDiff_one_cosSoftplusApprox ξ τ) w)

private def cosSoftplusIntegralW1p {d : ℕ} {ξ : ℝ} (hξ : ξ ≠ 0) (τ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : H1 d :=
  c1ToW1p (contDiff_one_comp_inner (contDiff_one_cosSoftplusIntegral hξ τ) w)

private lemma cosSoftplusWaveW1p_eq_const_sub {d : ℕ} {ξ : ℝ} (hξ : ξ ≠ 0) (τ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    cosSoftplusWaveW1p ξ τ w = constH1 d 1 - ξ ^ 2 • cosSoftplusIntegralW1p hξ τ w := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  filter_upwards [value_c1ToW1p_ae (contDiff_one_comp_inner (contDiff_one_cosSoftplusApprox ξ τ) w),
    TauCeti.W1p.value_sub_ae (constH1 d 1) (ξ ^ 2 • cosSoftplusIntegralW1p hξ τ w),
    Lp.coeFn_const 2 (μCube d) (1 : ℝ),
    TauCeti.W1p.value_smul_ae (ξ ^ 2) (cosSoftplusIntegralW1p hξ τ w),
    value_c1ToW1p_ae (contDiff_one_comp_inner (contDiff_one_cosSoftplusIntegral hξ τ) w)]
    with x h1 hsub hc hsmul h2
  rw [cosSoftplusWaveW1p, h1, hsub, Pi.sub_apply, constH1, TauCeti.W1p.value_const, hc,
    Function.const_apply, hsmul, Pi.smul_apply, smul_eq_mul, cosSoftplusIntegralW1p, h2,
    cosSoftplusIntegral, Real.cosSoftplusApprox_def]

private lemma norm_cosSoftplusWaveW1p_sub_cosWaveW1p_le {d : ℕ} (ξ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ∑ j : Fin d, |w.ofLp j| = 1) :
    ‖cosSoftplusWaveW1p ξ τ w - cosWaveW1p ξ w‖ ≤ Real.sqrt 13 * ξ ^ 2 * (Real.log 2 / τ) := by
  have hnorm_w : ‖w‖ ≤ 1 := (PaperLib.SoftplusNetwork.norm_le_sum_abs_ofLp w).trans_eq hw
  have hf1 := contDiff_one_comp_inner (contDiff_one_cosSoftplusApprox ξ τ) w
  have hf2 := contDiff_one_comp_inner (φ := fun z ↦ Real.cos (ξ * z))
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) w
  rw [cosSoftplusWaveW1p, cosWaveW1p, ← c1ToW1p_sub hf1 hf2]
  have hlog : 0 ≤ Real.log 2 / τ := div_nonneg (Real.log_nonneg one_le_two) hτ.le
  have hbd := norm_c1ToW1p_le (hf1.sub hf2)
    (M₀ := 2 * ξ ^ 2 * (Real.log 2 / τ)) (M₁ := 3 * ξ ^ 2 * (Real.log 2 / τ))
    (by positivity) (by positivity)
    (fun x hx ↦ Real.abs_cosSoftplusApprox_sub_cos_le ξ hτ
      (abs_le.mp (abs_inner_le_one_of_mem_openCube hw hx)))
    (fun x hx ↦ by
      have hz : ⟪w, x⟫_ℝ ∈ Icc (-1 : ℝ) 1 := abs_le.mp (abs_inner_le_one_of_mem_openCube hw hx)
      have hcos_d : HasDerivAt (fun z : ℝ ↦ Real.cos (ξ * z)) (-ξ * Real.sin (ξ * ⟪w, x⟫_ℝ))
          ⟪w, x⟫_ℝ := by
        have hc := (Real.hasDerivAt_cos (ξ * ⟪w, x⟫_ℝ)).comp ⟪w, x⟫_ℝ
          (by simpa only [mul_one] using (hasDerivAt_id' ⟪w, x⟫_ℝ).const_mul ξ)
        have hmul : -Real.sin (ξ * ⟪w, x⟫_ℝ) * ξ = -ξ * Real.sin (ξ * ⟪w, x⟫_ℝ) := by ring
        simpa only [Function.comp_def, hmul] using hc
      have hsub_d := ((Real.hasDerivAt_cosSoftplusApprox ξ τ ⟪w, x⟫_ℝ).differentiableAt.hasDerivAt)
        |>.fun_sub hcos_d
      rw [(hasGradientAt_comp_inner w x hsub_d).gradient, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (Real.abs_deriv_cosSoftplusApprox_sub_le ξ hτ hz) hnorm_w
        (norm_nonneg w) (by positivity)).trans_eq (mul_one _))
  refine hbd.trans_eq ?_
  rw [show (2 * ξ ^ 2 * (Real.log 2 / τ)) ^ 2 + (3 * ξ ^ 2 * (Real.log 2 / τ)) ^ 2 =
      13 * (ξ ^ 2 * (Real.log 2 / τ)) ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity), mul_assoc]

private lemma abs_cos_mul_pair_sub_le {ξ c Mf Lf z s t : ℝ} (f : ℝ → ℝ) (hc : |c| = 1)
    (h1 : |f (z - t)| ≤ Mf) (h2 : |f (-z - t)| ≤ Mf)
    (hlip : ∀ a b, |f a - f b| ≤ Lf * |a - b|) :
    |Real.cos (ξ * s) * (f (z - s) + c * f (-z - s)) -
      Real.cos (ξ * t) * (f (z - t) + c * f (-z - t))| ≤ (2 * Mf * |ξ| + 2 * Lf) * |s - t| := by
  let g : ℝ → ℝ := fun r ↦ f (z - r) + c * f (-z - r)
  have hgM : |g t| ≤ 2 * Mf := by
    have ht := abs_add_le (f (z - t)) (c * f (-z - t)); rw [abs_mul, hc, one_mul] at ht; linarith
  have hgL : |g s - g t| ≤ 2 * Lf * |s - t| := by
    have hl1 := hlip (z - s) (z - t); have hl2 := hlip (-z - s) (-z - t)
    rw [show (z - s) - (z - t) = -(s - t) by ring, abs_neg] at hl1
    rw [show (-z - s) - (-z - t) = -(s - t) by ring, abs_neg] at hl2
    have ht := abs_add_le (f (z - s) - f (z - t)) (c * (f (-z - s) - f (-z - t)))
    rw [abs_mul, hc, one_mul] at ht
    rw [show g s - g t = (f (z - s) - f (z - t)) + c * (f (-z - s) - f (-z - t)) by
      dsimp only [g]; ring]; linarith
  have hcos : |Real.cos (ξ * s) - Real.cos (ξ * t)| ≤ |ξ| * |s - t| :=
    (by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (ξ * s) (ξ * t) :
      |Real.cos (ξ * s) - Real.cos (ξ * t)| ≤ |ξ * s - ξ * t|).trans_eq (by rw [← mul_sub, abs_mul])
  change |Real.cos (ξ * s) * g s - Real.cos (ξ * t) * g t| ≤ _
  rw [show Real.cos (ξ * s) * g s - Real.cos (ξ * t) * g t =
      Real.cos (ξ * s) * (g s - g t) + (Real.cos (ξ * s) - Real.cos (ξ * t)) * g t by ring]
  have ha := mul_le_mul (Real.abs_cos_le_one (ξ * s)) hgL (abs_nonneg _) zero_le_one
  have hb := mul_le_mul hcos hgM (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have ht := abs_add_le (Real.cos (ξ * s) * (g s - g t))
    ((Real.cos (ξ * s) - Real.cos (ξ * t)) * g t)
  simp only [abs_mul] at ht; linarith

private lemma abs_intervalIntegral_sub_riemannSum_le {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hcont : ContinuousOn φ (Icc (0 : ℝ) 1))
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |φ s - φ t| ≤ L * |s - t|)
    {N : ℕ} (hN : 0 < N) :
    |(∫ t in (0 : ℝ)..1, φ t) - (N : ℝ)⁻¹ * ∑ j : Fin N, φ ((j : ℝ) / N)| ≤ L / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / N
  have ha_mem : ∀ k ≤ N, a k ∈ Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨div_nonneg (Nat.cast_nonneg k) hNpos.le, (div_le_one hNpos).mpr (by exact_mod_cast hk)⟩
  have ha_le : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by dsimp only [a]; gcongr; exact Nat.le_succ k
  have ha_diff : ∀ k : ℕ, a (k + 1) - a k = (N : ℝ)⁻¹ := fun k ↦ by
    dsimp only [a]; push_cast; field_simp [hNpos.ne']; ring
  have hint : ∀ k < N, IntervalIntegrable φ volume (a k) (a (k + 1)) := fun k hk ↦
    (hcont.mono (by rw [Set.uIcc_of_le (ha_le k)]
                    exact Set.Icc_subset_Icc (ha_mem k hk.le).1 (ha_mem (k + 1) hk).2))
      |>.intervalIntegrable
  have hsplit : ∫ t in (0 : ℝ)..1, φ t = ∑ k ∈ Finset.range N, ∫ t in a k..a (k + 1), φ t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals hint
    rw [show a 0 = 0 by simp [a], show a N = 1 by exact div_self hNpos.ne'] at h; exact h.symm
  have hriem : (N : ℝ)⁻¹ * ∑ j : Fin N, φ ((j : ℝ) / N) =
      ∑ k ∈ Finset.range N, ∫ _t in a k..a (k + 1), φ (a k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ φ ((k : ℝ) / N)) N, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul, ha_diff]
  rw [hsplit, hriem, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range N, ((∫ t in a k..a (k + 1), φ t) - ∫ _t in a k..a (k + 1), φ (a k))|
      ≤ ∑ k ∈ Finset.range N, |(∫ t in a k..a (k + 1), φ t) - ∫ _t in a k..a (k + 1), φ (a k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (L / N) * (N : ℝ)⁻¹ := Finset.sum_le_sum fun k hk ↦ by
        have hklt : k < N := Finset.mem_range.mp hk
        rw [← intervalIntegral.integral_sub (hint k hklt) intervalIntegrable_const]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
          (C := L / N) fun t ht ↦ by
            rw [Set.uIoc_of_le (ha_le k)] at ht; rw [Real.norm_eq_abs]
            exact (hlip t ⟨(ha_mem k hklt.le).1.trans ht.1.le, ht.2.trans (ha_mem (k + 1) hklt).2⟩
              (a k) (ha_mem k hklt.le)).trans ((mul_le_mul_of_nonneg_left
              (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]; linarith [ht.2, ha_diff k]) hL)
              |>.trans_eq (div_eq_mul_inv L N).symm)
        rwa [Real.norm_eq_abs, ha_diff k, abs_of_pos (inv_pos.mpr hNpos)] at hnorm
    _ = L / N := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hNpos.ne']

private lemma hasGradientAt_riemannSum_ridge {d N : ℕ} (ξ τ : ℝ) (w x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (N : ℝ)⁻¹ * ∑ j : Fin N,
        Real.cos (ξ * ((j : ℝ) / N)) * (Real.rescaledSoftplus τ (⟪w, y⟫_ℝ - (j : ℝ) / N) +
          Real.rescaledSoftplus τ (⟪-w, y⟫_ℝ - (j : ℝ) / N)))
      (((N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (ξ * ((j : ℝ) / N)) *
        (deriv (Real.rescaledSoftplus τ) (⟪w, x⟫_ℝ - (j : ℝ) / N) -
          deriv (Real.rescaledSoftplus τ) (-⟪w, x⟫_ℝ - (j : ℝ) / N))) • w) x := by
  rw [hasGradientAt_iff_hasFDerivAt, ← smul_smul, Finset.sum_smul, map_smul, map_sum]
  refine (HasFDerivAt.fun_sum (𝕜 := ℝ) fun j _ ↦ ?_).const_mul (N : ℝ)⁻¹
  have h1 : HasDerivAt (fun z : ℝ ↦ Real.rescaledSoftplus τ (z - (j : ℝ) / N) +
      Real.rescaledSoftplus τ (-z - (j : ℝ) / N))
      (deriv (Real.rescaledSoftplus τ) (⟪w, x⟫_ℝ - (j : ℝ) / N) -
        deriv (Real.rescaledSoftplus τ) (-⟪w, x⟫_ℝ - (j : ℝ) / N)) ⟪w, x⟫_ℝ := by
    simpa only [Function.comp_def, mul_one, mul_neg_one, sub_eq_add_neg] using
      ((Real.differentiable_rescaledSoftplus τ _).hasDerivAt.comp ⟪w, x⟫_ℝ
        ((hasDerivAt_id' ⟪w, x⟫_ℝ).sub_const ((j : ℝ) / N))).fun_add
      ((Real.differentiable_rescaledSoftplus τ _).hasDerivAt.comp ⟪w, x⟫_ℝ
        ((hasDerivAt_neg ⟪w, x⟫_ℝ).sub_const ((j : ℝ) / N)))
  simpa only [inner_neg_left] using
    (hasGradientAt_comp_inner w x (h1.const_mul (Real.cos (ξ * ((j : ℝ) / N))))).hasFDerivAt

private lemma riemannSum_cosSoftplusIntegralW1p_bound {d : ℕ} {ξ τ : ℝ} (hξ : ξ ≠ 0) (hτ : 1 ≤ τ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ∑ j : Fin d, |w.ofLp j| = 1) {N : ℕ} (hN : 0 < N) :
    ‖cosSoftplusIntegralW1p hξ τ w -
      (N : ℝ)⁻¹ • ∑ j : Fin N, Real.cos (ξ * ((j : ℝ) / N)) •
        (ridgeAtomW1p τ w ((j : ℝ) / N) + ridgeAtomW1p τ (-w) ((j : ℝ) / N))‖ ≤
      Real.sqrt ((6 * |ξ| + 2) ^ 2 + (2 * |ξ| + τ / 2) ^ 2) / N := by
  have hτpos : 0 < τ := by linarith
  have hnorm_w : ‖w‖ ≤ 1 := (PaperLib.SoftplusNetwork.norm_le_sum_abs_ofLp w).trans_eq hw
  let aJ : Fin N → H1 d := fun j ↦ Real.cos (ξ * ((j : ℝ) / N)) •
    (ridgeAtomW1p τ w ((j : ℝ) / N) + ridgeAtomW1p τ (-w) ((j : ℝ) / N))
  let gN : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (N : ℝ)⁻¹ * ∑ j : Fin N,
    Real.cos (ξ * ((j : ℝ) / N)) * (Real.rescaledSoftplus τ (⟪w, x⟫_ℝ - (j : ℝ) / N) +
      Real.rescaledSoftplus τ (⟪-w, x⟫_ℝ - (j : ℝ) / N))
  have hgN_cd : ContDiff ℝ 1 gN := contDiff_const.mul (ContDiff.sum fun j _ ↦
    contDiff_const.mul ((contDiff_one_ridgeAtom τ w _).add (contDiff_one_ridgeAtom τ (-w) _)))
  have hgN_eq : c1ToW1p hgN_cd = (N : ℝ)⁻¹ • ∑ j : Fin N, aJ j := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    have hterm : ∀ᵐ x ∂μCube d, ∀ j : Fin N, TauCeti.W1p.value (aJ j) x =
        Real.cos (ξ * ((j : ℝ) / N)) * (Real.rescaledSoftplus τ (⟪w, x⟫_ℝ - (j : ℝ) / N) +
          Real.rescaledSoftplus τ (⟪-w, x⟫_ℝ - (j : ℝ) / N)) := by
      rw [ae_all_iff]; intro j
      filter_upwards [TauCeti.W1p.value_smul_ae (Real.cos (ξ * ((j : ℝ) / N)))
          (ridgeAtomW1p τ w ((j : ℝ) / N) + ridgeAtomW1p τ (-w) ((j : ℝ) / N)),
        TauCeti.W1p.value_add_ae (ridgeAtomW1p τ w _) (ridgeAtomW1p τ (-w) _),
        value_ridgeAtomW1p_ae τ w _, value_ridgeAtomW1p_ae τ (-w) _] with x hs ha h1 h2
      rw [hs, Pi.smul_apply, smul_eq_mul, ha, Pi.add_apply, h1, h2]
    filter_upwards [value_c1ToW1p_ae hgN_cd, TauCeti.W1p.value_smul_ae (N : ℝ)⁻¹ (∑ j, aJ j),
      TauCeti.W1p.value_finsetSum_ae (Finset.univ : Finset (Fin N)) aJ, hterm] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ (h4 j).symm)
  change ‖cosSoftplusIntegralW1p hξ τ w - (N : ℝ)⁻¹ • ∑ j : Fin N, aJ j‖ ≤ _
  rw [← hgN_eq, cosSoftplusIntegralW1p, ← c1ToW1p_sub]
  have hbd := norm_c1ToW1p_le
    ((contDiff_one_comp_inner (contDiff_one_cosSoftplusIntegral hξ τ) w).sub hgN_cd)
    (M₀ := (6 * |ξ| + 2) / N) (M₁ := (2 * |ξ| + τ / 2) / N) (by positivity) (by positivity)
    (fun x hx ↦ by
      have hin := abs_inner_le_one_of_mem_openCube hw hx
      have hsp := (Real.differentiable_rescaledSoftplus τ).continuous
      have hcont : Continuous (fun t ↦ Real.cos (ξ * t) *
          (Real.rescaledSoftplus τ (⟪w, x⟫_ℝ - t) + Real.rescaledSoftplus τ (-⟪w, x⟫_ℝ - t))) :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          ((hsp.comp (continuous_const.sub continuous_id)).add
            (hsp.comp (continuous_const.sub continuous_id)))
      simpa only [cosSoftplusIntegral, gN, inner_neg_left] using
        abs_intervalIntegral_sub_riemannSum_le (L := 6 * |ξ| + 2) (by positivity) hcont.continuousOn
          (fun _ _ t ht ↦ by
            have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
            simpa only [one_mul, show (2 : ℝ) * 3 * |ξ| + 2 * 1 = 6 * |ξ| + 2 by ring] using
              abs_cos_mul_pair_sub_le (Real.rescaledSoftplus τ) (ξ := ξ) (c := 1) (Mf := 3)
                (Lf := 1) (by norm_num)
                (Real.abs_rescaledSoftplus_le_three hτ (by linarith [abs_sub (⟪w, x⟫_ℝ) t]))
                (Real.abs_rescaledSoftplus_le_three hτ
                  (by linarith [abs_sub (-⟪w, x⟫_ℝ) t, abs_neg (⟪w, x⟫_ℝ)]))
                (fun a b ↦ by
                  simpa only [one_mul] using Real.abs_rescaledSoftplus_sub_le τ a b)) hN)
    (fun x _ ↦ by
      let g' : ℝ → ℝ := fun t ↦ deriv (Real.rescaledSoftplus τ) (⟪w, x⟫_ℝ - t) -
        deriv (Real.rescaledSoftplus τ) (-⟪w, x⟫_ℝ - t)
      have hsub : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦
            cosSoftplusIntegral ξ τ ⟪w, y⟫_ℝ - gN y)
          (((∫ t in (0 : ℝ)..1, Real.cos (ξ * t) * g' t) - (N : ℝ)⁻¹ * ∑ j : Fin N,
            Real.cos (ξ * ((j : ℝ) / N)) * g' ((j : ℝ) / N)) • w) x := by
        rw [hasGradientAt_iff_hasFDerivAt, sub_smul, map_sub]
        exact (hasGradientAt_comp_inner w x (hasDerivAt_cosSoftplusIntegral hξ τ ⟪w, x⟫_ℝ))
          |>.hasFDerivAt.fun_sub (hasGradientAt_riemannSum_ridge (N := N) ξ τ w x).hasFDerivAt
      rw [hsub.gradient, norm_smul, Real.norm_eq_abs]
      have hcd := Real.continuous_deriv_rescaledSoftplus τ
      have hcont : Continuous (fun t ↦ Real.cos (ξ * t) * g' t) :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          ((hcd.comp (continuous_const.sub continuous_id)).sub
            (hcd.comp (continuous_const.sub continuous_id)))
      have hres := abs_intervalIntegral_sub_riemannSum_le (L := 2 * |ξ| + τ / 2) (by positivity)
        hcont.continuousOn (fun _ _ _ _ ↦ by
          simpa only [g', neg_one_mul, ← sub_eq_add_neg,
            show (2 : ℝ) * 1 * |ξ| + 2 * (τ / 4) = 2 * |ξ| + τ / 2 by ring] using
            abs_cos_mul_pair_sub_le (deriv (Real.rescaledSoftplus τ)) (ξ := ξ) (c := -1) (Mf := 1)
              (Lf := τ / 4) (by norm_num)
              (Real.abs_deriv_rescaledSoftplus_le_one τ _)
              (Real.abs_deriv_rescaledSoftplus_le_one τ _)
              (Real.abs_deriv_rescaledSoftplus_sub_le hτpos)) hN
      exact (mul_le_mul hres hnorm_w (norm_nonneg w) (by positivity)).trans_eq (mul_one _))
  refine hbd.trans_eq ?_
  rw [div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq (Nat.cast_nonneg N)]

/-! ### 5. Frequency Directions, Finite Smoothing, and Symmetric Atom Hull -/

private def freqSum {d : ℕ} (k : Fin d → ℕ) : ℝ := ∑ i : Fin d, (k i : ℝ)

private lemma freqSum_pos_of_ne_zero {d : ℕ} {k : Fin d → ℕ} (hk : k ≠ 0) : 0 < freqSum k := by
  have hne : ∃ i : Fin d, k i ≠ 0 := by by_contra hall; push Not at hall; exact hk (funext hall)
  obtain ⟨i, hi⟩ := hne
  exact lt_of_lt_of_le zero_lt_one ((by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi :
    (1 : ℝ) ≤ (k i : ℝ)).trans (Finset.single_le_sum (f := fun j : Fin d ↦ (k j : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)))

private def dirOfFreq {d : ℕ} (k : Fin d → ℕ) (σ : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (if σ i then (k i : ℝ) else -(k i : ℝ)) / freqSum k)

private lemma sum_abs_dirOfFreq {d : ℕ} {k : Fin d → ℕ} (hk : k ≠ 0) (σ : Fin d → Bool) :
    ∑ i : Fin d, |(dirOfFreq k σ).ofLp i| = 1 := by
  have hpos := freqSum_pos_of_ne_zero hk
  have hterm : ∀ i : Fin d, |(dirOfFreq k σ).ofLp i| = (k i : ℝ) / freqSum k := fun i ↦ by
    change |(if σ i then (k i : ℝ) else -(k i : ℝ)) / freqSum k| = _
    rw [abs_div, abs_of_pos hpos]
    split_ifs <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k i))]
  simp_rw [hterm, ← Finset.sum_div]; exact div_self hpos.ne'

private lemma pi_mul_freqSum_mul_inner_dirOfFreq {d : ℕ} {k : Fin d → ℕ} (hk : k ≠ 0)
    (σ : Fin d → Bool) (x : EuclideanSpace ℝ (Fin d)) :
    (π * freqSum k) * ⟪dirOfFreq k σ, x⟫_ℝ =
      π * ∑ i : Fin d, (if σ i then (k i : ℝ) else -(k i : ℝ)) * x i := by
  have hpos := freqSum_pos_of_ne_zero hk
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, mul_assoc]; rw [Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change freqSum k * (x.ofLp i * ((if σ i then (k i : ℝ) else -(k i : ℝ)) / freqSum k)) = _
  field_simp [hpos.ne']

private lemma toW1p_single_one_eq_avg_cosWaveW1p {d : ℕ} {k : Fin d → ℕ} (hk : k ≠ 0) :
    SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) (SpectralBarron.single k 1) =
      (2 : ℝ)⁻¹ ^ d • ∑ σ : Fin d → Bool, cosWaveW1p (π * freqSum k) (dirOfFreq k σ) := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have hterm_ae : ∀ᵐ x ∂μCube d, ∀ σ : Fin d → Bool,
      TauCeti.W1p.value (cosWaveW1p (π * freqSum k) (dirOfFreq k σ)) x =
        Real.cos ((π * freqSum k) * ⟪dirOfFreq k σ, x⟫_ℝ) := by
    rw [ae_all_iff]; intro σ; exact value_c1ToW1p_ae _
  filter_upwards [value_barronToW1p_ae (SpectralBarron.single k 1),
    TauCeti.W1p.value_smul_ae ((2 : ℝ)⁻¹ ^ d)
      (∑ σ : Fin d → Bool, cosWaveW1p (π * freqSum k) (dirOfFreq k σ)),
    TauCeti.W1p.value_finsetSum_ae (Finset.univ : Finset (Fin d → Bool))
      (fun σ ↦ cosWaveW1p (π * freqSum k) (dirOfFreq k σ)), hterm_ae] with x h1 hsmul hsum hterm
  rw [h1, eval_single, one_mul, hsmul, Pi.smul_apply, smul_eq_mul, hsum,
    cosineMode_eq_avg_cos_sign_sum]; congr 1
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [hterm σ, pi_mul_freqSum_mul_inner_dirOfFreq hk σ x]

private def modeSmoothResidW1p {d : ℕ} (τ : ℝ) (k : Fin d → ℕ) : H1 d :=
  if hk : k = 0 then 0
  else -((2 : ℝ)⁻¹ ^ d * (π * freqSum k) ^ 2) • ∑ σ : Fin d → Bool,
    cosSoftplusIntegralW1p (mul_pos Real.pi_pos (freqSum_pos_of_ne_zero hk)).ne' τ (dirOfFreq k σ)

private def modeSmoothW1p {d : ℕ} (τ : ℝ) (k : Fin d → ℕ) : H1 d :=
  constH1 d 1 + modeSmoothResidW1p τ k

private lemma modeSmoothW1p_eq_avg_cosSoftplusWaveW1p {d : ℕ} (τ : ℝ) {k : Fin d → ℕ}
    (hk : k ≠ 0) : modeSmoothW1p τ k =
      (2 : ℝ)⁻¹ ^ d • ∑ σ : Fin d → Bool, cosSoftplusWaveW1p (π * freqSum k) τ (dirOfFreq k σ) := by
  have hξ : π * freqSum k ≠ 0 := (mul_pos Real.pi_pos (freqSum_pos_of_ne_zero hk)).ne'
  simp only [modeSmoothW1p, modeSmoothResidW1p, hk, ↓reduceDIte]
  simp_rw [cosSoftplusWaveW1p_eq_const_sub hξ, Finset.sum_sub_distrib, smul_sub,
    ← Finset.smul_sum, smul_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_two_pow_mul_two_pow, one_smul, neg_smul, sub_eq_add_neg]

private lemma norm_toW1p_single_sub_modeSmoothW1p_le {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (k : Fin d → ℕ) :
    ‖SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) (SpectralBarron.single k 1) -
      modeSmoothW1p τ k‖ ≤ Real.sqrt 13 * (Real.log 2 / τ) * barronWeight 2 k := by
  have hlog : 0 ≤ Real.log 2 / τ := div_nonneg (Real.log_nonneg one_le_two) hτ.le
  by_cases hk : k = 0
  · subst hk
    have hzero : SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2)
        (SpectralBarron.single (0 : Fin d → ℕ) 1) = constH1 d 1 := by
      apply TauCeti.W1p.ext_value; apply Lp.ext
      filter_upwards [value_barronToW1p_ae (SpectralBarron.single (0 : Fin d → ℕ) 1),
        Lp.coeFn_const 2 (μCube d) (1 : ℝ)] with x h1 h2
      rw [h1, eval_single, cosineMode_zero, mul_one, constH1, TauCeti.W1p.value_const, h2]; rfl
    simp only [modeSmoothW1p, modeSmoothResidW1p, ↓reduceDIte, add_zero, hzero, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlog) (barronWeight_pos 2 _).le
  · rw [toW1p_single_one_eq_avg_cosWaveW1p hk, modeSmoothW1p_eq_avg_cosSoftplusWaveW1p τ hk,
      ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    refine (norm_avg_bool_sum_le fun σ ↦ by
      rw [norm_sub_rev]
      exact norm_cosSoftplusWaveW1p_sub_cosWaveW1p_le (π * freqSum k) hτ
        (sum_abs_dirOfFreq hk σ)).trans ?_
    rw [show Real.sqrt 13 * (π * freqSum k) ^ 2 * (Real.log 2 / τ) =
        Real.sqrt 13 * (Real.log 2 / τ) * (π * freqSum k) ^ 2 by ring]
    gcongr; exact pi_sq_mul_sum_sq_le_barronWeight le_rfl k

private lemma hasSum_single_spectralBarron {d : ℕ} {s : ℝ} (u : SpectralBarron d s) :
    HasSum (fun k : Fin d → ℕ ↦ u.coeff k • SpectralBarron.single (s := s) k 1) u := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]; intro ε hε
  have hsum := (summable_barronWeight_mul_abs_coeff u).hasSum
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hsum
  obtain ⟨F₀, hF₀⟩ := hsum ε hε; refine ⟨F₀, fun F hF ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev, norm_eq_tsum]
  have hcf : ∀ j, (u - ∑ k ∈ F, u.coeff k • SpectralBarron.single (s := s) k 1).coeff j =
      if j ∈ F then 0 else u.coeff j := fun j ↦ by
    have hs : ∀ S : Finset (Fin d → ℕ),
        (∑ k ∈ S, u.coeff k • SpectralBarron.single (s := s) k 1).coeff j =
          if j ∈ S then u.coeff j else 0 := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, coeff_add, coeff_smul, coeff_single, ih]
        by_cases hja : j = a <;> simp [hja, ha]
    rw [coeff_sub, hs F]; split_ifs <;> ring
  have hrew : (fun j ↦ barronWeight s j *
        |(u - ∑ k ∈ F, u.coeff k • SpectralBarron.single (s := s) k 1).coeff j|) =
      fun j ↦ barronWeight s j * |u.coeff j| -
        if j ∈ F then barronWeight s j * |u.coeff j| else 0 := by
    ext j; rw [hcf j]; split_ifs <;> simp
  have hfin : ∑' j, (if j ∈ F then barronWeight s j * |u.coeff j| else 0) =
      ∑ k ∈ F, barronWeight s k * |u.coeff k| :=
    (tsum_eq_sum fun j hj ↦ by simp [hj]).trans (Finset.sum_congr rfl fun j hj ↦ by simp [hj])
  rw [hrew, (summable_barronWeight_mul_abs_coeff u).tsum_sub
    (summable_of_ne_finset_zero (s := F) fun j hj ↦ by simp [hj]), hfin]
  have hle := (summable_barronWeight_mul_abs_coeff u).sum_le_tsum F
    fun j _ ↦ mul_nonneg (barronWeight_pos s j).le (abs_nonneg _)
  have hdist := hF₀ F hF
  rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist

private lemma norm_finset_barron_sub_smooth_le {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (u : SpectralBarron d 2) (F : Finset (Fin d → ℕ)) :
    ‖(∑ k ∈ F, u.coeff k •
        SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) (SpectralBarron.single k 1)) -
      (constH1 d (∑ k ∈ F, u.coeff k) +
        ∑ k ∈ F.filter (· ≠ 0), u.coeff k • modeSmoothResidW1p τ k)‖ ≤
      (Real.sqrt 13 * Real.log 2 / τ) * ‖u‖ := by
  classical
  have hconst_smul : (∑ k ∈ F, u.coeff k) • constH1 d 1 = constH1 d (∑ k ∈ F, u.coeff k) := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    filter_upwards [TauCeti.W1p.value_smul_ae (∑ k ∈ F, u.coeff k) (constH1 d 1),
      Lp.coeFn_const 2 (μCube d) (1 : ℝ),
      Lp.coeFn_const 2 (μCube d) (∑ k ∈ F, u.coeff k)] with x hs h1 hc'
    rw [hs, Pi.smul_apply, smul_eq_mul]; simp only [constH1, TauCeti.W1p.value_const]
    rw [h1, hc']; simp
  have hF_sum : ∑ k ∈ F.filter (· ≠ 0), u.coeff k • modeSmoothResidW1p τ k =
      ∑ k ∈ F, u.coeff k • modeSmoothResidW1p τ k :=
    Finset.sum_subset (Finset.filter_subset _ F) fun k hk hnot ↦ by
      rw [show k = 0 by simpa [hk] using hnot]
      simp only [modeSmoothResidW1p, ↓reduceDIte, smul_zero]
  have hrhs : constH1 d (∑ k ∈ F, u.coeff k) +
        ∑ k ∈ F.filter (· ≠ 0), u.coeff k • modeSmoothResidW1p τ k =
      ∑ k ∈ F, u.coeff k • modeSmoothW1p τ k := by
    rw [hF_sum, ← hconst_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [modeSmoothW1p, smul_add]
  rw [hrhs, ← Finset.sum_sub_distrib]
  have hstep : ∑ k ∈ F, ‖u.coeff k • SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2)
        (SpectralBarron.single k 1) - u.coeff k • modeSmoothW1p τ k‖ ≤
      ∑ k ∈ F, (Real.sqrt 13 * Real.log 2 / τ) * (barronWeight 2 k * |u.coeff k|) :=
    Finset.sum_le_sum fun k _ ↦ by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_toW1p_single_sub_modeSmoothW1p_le hτ k)
        (abs_nonneg _)).trans_eq (by ring)
  refine ((norm_sum_le _ _).trans hstep).trans ?_
  rw [← Finset.mul_sum, norm_eq_tsum]
  exact mul_le_mul_of_nonneg_left ((summable_barronWeight_mul_abs_coeff u).sum_le_tsum F
    fun j _ ↦ mul_nonneg (barronWeight_pos 2 j).le (abs_nonneg _))
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg one_le_two)) hτ.le)

private def signedRidgeAtomSet (d : ℕ) (τ B : ℝ) : Set (H1 d) :=
  {a | ∃ (s : ℝ) (w : EuclideanSpace ℝ (Fin d)) (t : ℝ),
    (s = 1 ∨ s = -1) ∧ (∑ j : Fin d, |w.ofLp j| = 1) ∧ t ∈ Icc (0 : ℝ) 1 ∧
      a = (s * (2 * B)) • ridgeAtomW1p τ w t}

private lemma norm_le_of_mem_signedRidgeAtomSet {d : ℕ} {τ B : ℝ} (hτ : 1 ≤ τ) (hB : 0 ≤ B)
    {a : H1 d} (ha : a ∈ signedRidgeAtomSet d τ B) : ‖a‖ ≤ 2 * Real.sqrt 10 * B := by
  rcases ha with ⟨s, w, t, hs, hw, ht, rfl⟩
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [norm_smul, Real.norm_eq_abs, abs_mul, hs1, one_mul, abs_of_nonneg (by linarith)]
  exact (mul_le_mul_of_nonneg_left (norm_ridgeAtomW1p_le hτ hw ht) (by linarith)).trans_eq (by ring)

private lemma mem_convexHull_signedRidgeAtomSet_of_sum_abs_le {d : ℕ} (hd : 1 ≤ d)
    {τ B : ℝ} (hB : 0 < B) {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (w : ι → EuclideanSpace ℝ (Fin d)) (t : ι → ℝ)
    (hw : ∀ r, ∑ j : Fin d, |(w r).ofLp j| = 1) (ht : ∀ r, t r ∈ Icc (0 : ℝ) 1)
    (hsum : ∑ r : ι, |α r| ≤ 2 * B) :
    ∑ r : ι, α r • ridgeAtomW1p τ (w r) (t r) ∈ convexHull ℝ (signedRidgeAtomSet d τ B) := by
  have hzero_mem : (0 : H1 d) ∈ convexHull ℝ (signedRidgeAtomSet d τ B) := by
    let w₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ))
    have hw₀ : ∑ j : Fin d, |w₀.ofLp j| = 1 := by
      change ∑ j : Fin d, |Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ) j| = 1
      rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmid := (convex_convexHull ℝ (signedRidgeAtomSet d τ B))
      (subset_convexHull ℝ _ ⟨1, w₀, 0, Or.inl rfl, hw₀, ⟨le_rfl, zero_le_one⟩, rfl⟩)
      (subset_convexHull ℝ _ ⟨-1, w₀, 0, Or.inr rfl, hw₀, ⟨le_rfl, zero_le_one⟩, rfl⟩)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    rwa [smul_smul, smul_smul, ← add_smul,
      show (2 : ℝ)⁻¹ * (1 * (2 * B)) + (2 : ℝ)⁻¹ * (-1 * (2 * B)) = 0 by ring, zero_smul] at hmid
  let sgn : ι → ℝ := fun r ↦ if 0 ≤ α r then 1 else -1
  let wt : Option ι → ℝ := Option.elim' (1 - (∑ r : ι, |α r|) / (2 * B)) (fun r ↦ |α r| / (2 * B))
  let atom : Option ι → H1 d :=
    Option.elim' 0 (fun r ↦ (sgn r * (2 * B)) • ridgeAtomW1p τ (w r) (t r))
  have hcomb := (convex_convexHull ℝ (signedRidgeAtomSet d τ B)).sum_mem (t := Finset.univ)
    (w := wt) (z := atom)
    (fun o _ ↦ by
      cases o with
      | none =>
        simp only [wt, Option.elim'_none, sub_nonneg]; exact (div_le_one (by linarith)).mpr hsum
      | some r => exact div_nonneg (abs_nonneg _) (by linarith))
    (by rw [Fintype.sum_option]; simp only [wt, Option.elim', ← Finset.sum_div]; ring)
    (fun o _ ↦ by
      cases o with
      | none => exact hzero_mem
      | some r =>
        refine subset_convexHull ℝ _ ⟨sgn r, w r, t r, ?_, hw r, ht r, rfl⟩
        simp only [sgn]; split_ifs <;> simp)
  have heq : ∑ o ∈ (Finset.univ : Finset (Option ι)), wt o • atom o =
      ∑ r : ι, α r • ridgeAtomW1p τ (w r) (t r) := by
    rw [Fintype.sum_option]; simp only [wt, atom, Option.elim', smul_zero, zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul]; congr 1; have h2B : (2 * B) ≠ 0 := by linarith
    simp only [sgn]; split_ifs with hα
    · rw [abs_of_nonneg hα]; field_simp [h2B]
    · rw [abs_of_neg (lt_of_not_ge hα)]; field_simp [h2B]
  rwa [heq] at hcomb

private lemma sum_prod_bool_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂] [Fintype ι₃] (F : Finset ι₁)
    (a b : ι₁ → ℝ) (d₀ : ℝ) (c : ι₁ → ι₃ → ℝ) (v₁ v₂ : ι₁ → ι₂ → ι₃ → V) :
    (∑ r : {k // k ∈ F} × ι₂ × ι₃ × Bool,
      (-(a r.1.1 * b r.1.1 * (d₀ * c r.1.1 r.2.2.1))) •
        (if r.2.2.2 then v₁ r.1.1 r.2.1 r.2.2.1 else v₂ r.1.1 r.2.1 r.2.2.1)) =
      ∑ i₁ ∈ F, a i₁ • (-b i₁ • ∑ i₂ : ι₂, d₀ • ∑ i₃ : ι₃,
        c i₁ i₃ • (v₁ i₁ i₂ i₃ + v₂ i₁ i₂ i₃)) := by
  rw [← Finset.sum_coe_sort F]; simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_; rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
  rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true, smul_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

private lemma norm_sum_smul_neg_smul_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι₁ ι₂ : Type*} [Fintype ι₂] (F : Finset ι₁) (a b : ι₁ → ℝ) (hb : ∀ i ∈ F, 0 ≤ b i)
    (f g : ι₁ → ι₂ → V) :
    ‖(∑ i ∈ F, a i • (-b i • ∑ j : ι₂, f i j)) -
      (∑ i ∈ F, a i • (-b i • ∑ j : ι₂, g i j))‖ ≤
      ∑ i ∈ F, |a i| * (b i * ‖∑ j : ι₂, (f i j - g i j)‖) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hb i hi)]

private def finsetRiemannSumW1p {d : ℕ} (τ : ℝ) (u : SpectralBarron d 2)
    (F : Finset (Fin d → ℕ)) (N : ℕ) : H1 d :=
  ∑ k ∈ F, u.coeff k •
    (-((2 : ℝ)⁻¹ ^ d * (π * freqSum k) ^ 2) • ∑ σ : Fin d → Bool,
      (N : ℝ)⁻¹ • ∑ j : Fin N, Real.cos ((π * freqSum k) * ((j : ℝ) / N)) •
        (ridgeAtomW1p τ (dirOfFreq k σ) ((j : ℝ) / N) +
          ridgeAtomW1p τ (-dirOfFreq k σ) ((j : ℝ) / N)))

private lemma finsetRiemannSumW1p_mem_convexHull {d : ℕ} (hd : 1 ≤ d) {τ : ℝ}
    {u : SpectralBarron d 2} (hu : 0 < ‖u‖) {F : Finset (Fin d → ℕ)}
    (hF : ∀ k ∈ F, k ≠ 0) {N : ℕ} (hN : 0 < N) :
    finsetRiemannSumW1p τ u F N ∈ convexHull ℝ (signedRidgeAtomSet d τ ‖u‖) := by
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let α : {k // k ∈ F} × (Fin d → Bool) × Fin N × Bool → ℝ := fun ⟨⟨k, _⟩, _, j, _⟩ ↦
    -(u.coeff k * ((2 : ℝ)⁻¹ ^ d * (π * freqSum k) ^ 2) *
      ((N : ℝ)⁻¹ * Real.cos ((π * freqSum k) * ((j : ℝ) / N))))
  let wIdx : {k // k ∈ F} × (Fin d → Bool) × Fin N × Bool → EuclideanSpace ℝ (Fin d) :=
    fun ⟨⟨k, _⟩, σ, _, b⟩ ↦ if b then dirOfFreq k σ else -dirOfFreq k σ
  let tIdx : {k // k ∈ F} × (Fin d → Bool) × Fin N × Bool → ℝ := fun ⟨_, _, j, _⟩ ↦ (j : ℝ) / N
  have heq : ∑ r, α r • ridgeAtomW1p τ (wIdx r) (tIdx r) = finsetRiemannSumW1p τ u F N :=
    (Finset.sum_congr rfl fun ⟨⟨_, _⟩, _, _, b⟩ _ ↦ by cases b <;> rfl).trans
      (sum_prod_bool_smul_eq F (fun k ↦ u.coeff k) (fun k ↦ (2 : ℝ)⁻¹ ^ d * (π * freqSum k) ^ 2)
        (N : ℝ)⁻¹ (fun k (j : Fin N) ↦ Real.cos ((π * freqSum k) * ((j : ℝ) / N)))
        (fun k σ j ↦ ridgeAtomW1p τ (dirOfFreq k σ) ((j : ℝ) / N))
        (fun k σ j ↦ ridgeAtomW1p τ (-dirOfFreq k σ) ((j : ℝ) / N)))
  rw [← heq]
  refine mem_convexHull_signedRidgeAtomSet_of_sum_abs_le hd hu α wIdx tIdx
    (fun ⟨⟨k, hkF⟩, σ, _, b⟩ ↦ by
      simp only [wIdx]; split_ifs
      · exact sum_abs_dirOfFreq (hF k hkF) σ
      · simpa [abs_neg] using sum_abs_dirOfFreq (hF k hkF) σ)
    (fun ⟨_, _, j, _⟩ ↦ ⟨div_nonneg (Nat.cast_nonneg _) hNreal.le,
      (div_le_one hNreal).mpr (by exact_mod_cast j.isLt.le)⟩) ?_
  calc ∑ r : {k // k ∈ F} × (Fin d → Bool) × Fin N × Bool, |α r|
      = ∑ k : {k // k ∈ F}, ∑ σ : Fin d → Bool, ∑ j : Fin N, ∑ b : Bool,
          |α ⟨k, σ, j, b⟩| := by simp only [Fintype.sum_prod_type]
    _ ≤ ∑ k : {k // k ∈ F}, ∑ _σ : Fin d → Bool, ∑ _j : Fin N, ∑ _b : Bool,
          |u.coeff k.1| * ((2 : ℝ)⁻¹ ^ d * (π * freqSum k.1) ^ 2) * (N : ℝ)⁻¹ :=
        Finset.sum_le_sum fun ⟨k, _⟩ _ ↦ Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
            simp only [α, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ d),
              abs_of_nonneg (sq_nonneg (π * freqSum k)), abs_of_nonneg (inv_nonneg.mpr hNreal.le)]
            rw [← mul_assoc]; exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    _ = ∑ k : {k // k ∈ F}, 2 * ((π * freqSum k.1) ^ 2 * |u.coeff k.1|) :=
        Finset.sum_congr rfl fun ⟨k, _⟩ _ ↦ by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
            Fintype.card_fun, nsmul_eq_mul, Nat.cast_ofNat]
          rw [show ((2 ^ d : ℕ) : ℝ) * ((N : ℝ) * (2 * (|u.coeff k| *
                ((2 : ℝ)⁻¹ ^ d * (π * freqSum k) ^ 2) * (N : ℝ)⁻¹))) =
              ((2 : ℝ)⁻¹ ^ d * ((2 ^ d : ℕ) : ℝ)) * ((N : ℝ) * (N : ℝ)⁻¹) *
                (2 * ((π * freqSum k) ^ 2 * |u.coeff k|)) by ring,
            inv_two_pow_mul_two_pow, mul_inv_cancel₀ hNreal.ne']; ring
    _ ≤ 2 * ∑ k ∈ F, barronWeight 2 k * |u.coeff k| := by
        rw [Finset.sum_coe_sort F (fun k ↦ 2 * ((π * freqSum k) ^ 2 * |u.coeff k|)), Finset.mul_sum]
        gcongr with k _; exact pi_sq_mul_sum_sq_le_barronWeight le_rfl k
    _ ≤ 2 * ‖u‖ := by
        rw [norm_eq_tsum]; gcongr
        exact (summable_barronWeight_mul_abs_coeff u).sum_le_tsum F
          fun j _ ↦ mul_nonneg (barronWeight_pos 2 j).le (abs_nonneg _)

private lemma norm_finset_modeSmoothResidW1p_sub_riemannSum_le {d : ℕ} {τ : ℝ} (hτ : 1 ≤ τ)
    (u : SpectralBarron d 2) {F : Finset (Fin d → ℕ)} (hF : ∀ k ∈ F, k ≠ 0) {N : ℕ} (hN : 0 < N) :
    ‖(∑ k ∈ F, u.coeff k • modeSmoothResidW1p τ k) - finsetRiemannSumW1p τ u F N‖ ≤
      (∑ k ∈ F, |u.coeff k| * (π * freqSum k) ^ 2 *
        Real.sqrt ((6 * |π * freqSum k| + 2) ^ 2 + (2 * |π * freqSum k| + τ / 2) ^ 2)) / N := by
  let f : (Fin d → ℕ) → (Fin d → Bool) → H1 d := fun k σ ↦
    if hk : k = 0 then 0
    else cosSoftplusIntegralW1p (mul_pos Real.pi_pos (freqSum_pos_of_ne_zero hk)).ne' τ
      (dirOfFreq k σ)
  let g : (Fin d → ℕ) → (Fin d → Bool) → H1 d := fun k σ ↦
    (N : ℝ)⁻¹ • ∑ j : Fin N, Real.cos ((π * freqSum k) * ((j : ℝ) / N)) •
      (ridgeAtomW1p τ (dirOfFreq k σ) ((j : ℝ) / N) +
        ridgeAtomW1p τ (-dirOfFreq k σ) ((j : ℝ) / N))
  have hlhs : ∑ k ∈ F, u.coeff k • modeSmoothResidW1p τ k =
      ∑ k ∈ F, u.coeff k • (-((2 : ℝ)⁻¹ ^ d * (π * freqSum k) ^ 2) • ∑ σ : Fin d → Bool, f k σ) :=
    Finset.sum_congr rfl fun k hkF ↦ by simp only [modeSmoothResidW1p, f, hF k hkF, ↓reduceDIte]
  rw [hlhs, finsetRiemannSumW1p]
  refine (norm_sum_smul_neg_smul_sub_le F (fun k ↦ u.coeff k)
    (fun k ↦ (2 : ℝ)⁻¹ ^ d * (π * freqSum k) ^ 2) (fun _ _ ↦ by positivity) f g).trans ?_
  rw [Finset.sum_div]; refine Finset.sum_le_sum fun k hkF ↦ ?_
  have hk := hF k hkF
  have hξ : π * freqSum k ≠ 0 := (mul_pos Real.pi_pos (freqSum_pos_of_ne_zero hk)).ne'
  have havg := norm_avg_bool_sum_le (d := d) (f := fun σ ↦ f k σ - g k σ) fun σ ↦ by
    simpa only [f, g, hk, ↓reduceDIte] using
      riemannSum_cosSoftplusIntegralW1p_bound hξ hτ (sum_abs_dirOfFreq hk σ) hN
  rw [show |u.coeff k| * ((2 : ℝ)⁻¹ ^ d * (π * freqSum k) ^ 2 *
        ‖∑ σ : Fin d → Bool, (f k σ - g k σ)‖) =
      |u.coeff k| * (π * freqSum k) ^ 2 *
        ((2 : ℝ)⁻¹ ^ d * ‖∑ σ : Fin d → Bool, (f k σ - g k σ)‖) by ring]
  exact (mul_le_mul_of_nonneg_left havg (by positivity)).trans_eq (by ring)

private lemma exists_admissible_toW1p_eq_const_add_avg {d m : ℕ} (hm : 0 < m)
    {τ B c : ℝ} (hB : 0 < B) (hc : |c| ≤ B) {a : Fin m → H1 d}
    (ha : ∀ i : Fin m, a i ∈ signedRidgeAtomSet d τ B) :
    ∃ p ∈ PaperLib.SoftplusNetwork.admissibleParams d m (2 * B) (4 * B) 1,
      SoftplusNetwork.toW1p τ p = constH1 d c + (m : ℝ)⁻¹ • ∑ i : Fin m, a i := by
  choose s w t hs hw ht ha_eq using fun i : Fin m ↦ ha i
  let p : PaperLib.SoftplusNetwork.TwoLayerNetParams d m :=
    { bias := c, weights := fun i ↦ (m : ℝ)⁻¹ * (s i * (2 * B)), dirs := w, thresholds := t }
  have hp_adm : p ∈ PaperLib.SoftplusNetwork.admissibleParams d m (2 * B) (4 * B) 1 := by
    refine ⟨by linarith, hw, fun i ↦ by rw [abs_of_nonneg (ht i).1]; exact (ht i).2, ?_⟩
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    have hm_inv_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hm)
    have hterm : ∀ i : Fin m, |p.weights i| = (m : ℝ)⁻¹ * (2 * B) := fun i ↦ by
      have hsi : |s i| = 1 := by rcases hs i with h | h <;> simp [h]
      simp only [p, abs_mul, abs_of_pos hm_inv_pos, hsi, one_mul,
        abs_of_pos (by linarith : 0 < 2 * B)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]; linarith
  refine ⟨p, hp_adm, ?_⟩
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have hterm_ae : ∀ᵐ x ∂μCube d, ∀ i : Fin m,
      TauCeti.W1p.value (a i) x =
        (s i * (2 * B)) * Real.rescaledSoftplus τ (⟪w i, x⟫_ℝ - t i) := by
    rw [ae_all_iff]; intro i; rw [ha_eq i]
    filter_upwards [TauCeti.W1p.value_smul_ae (s i * (2 * B)) (ridgeAtomW1p τ (w i) (t i)),
      value_ridgeAtomW1p_ae τ (w i) (t i)] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  filter_upwards [SoftplusNetwork.value_toW1p_ae τ p,
    TauCeti.W1p.value_add_ae (constH1 d c) ((m : ℝ)⁻¹ • ∑ i : Fin m, a i),
    Lp.coeFn_const 2 (μCube d) c,
    TauCeti.W1p.value_smul_ae (m : ℝ)⁻¹ (∑ i : Fin m, a i),
    TauCeti.W1p.value_finsetSum_ae (Finset.univ : Finset (Fin m)) a, hterm_ae]
    with x hpv hadd hc' hsm hsum hterm
  rw [hpv, PaperLib.SoftplusNetwork.eval_def, hadd, Pi.add_apply, constH1,
    TauCeti.W1p.value_const, hc', Function.const_apply, hsm, Pi.smul_apply, smul_eq_mul, hsum,
    Finset.mul_sum]
  simp only [p]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hterm i, mul_assoc]

/-! ### 6. Main Quantitative $H^1((0, 1)^d)$ Approximation Theorems -/

/-- **Decoupled $H^1((0, 1)^d)$ Softplus two-layer approximation of spectral Barron functions**:
for $d \ge 1$, $m \ge 1$, $\tau \ge 1$, and $u \in \mathcal{B}^2([0, 1]^d)$, there exists an
admissible parameter tuple
`p ∈ PaperLib.SoftplusNetwork.admissibleParams d m (2 * ‖u‖) (4 * ‖u‖) 1` such that
$\|u - u_m\|_{H^1((0, 1)^d)} \le (\sqrt{13} (\ln 2) / \tau + (2\sqrt{10} + 1) / \sqrt{m})
\|u\|_{\mathcal{B}^2}$. -/
theorem exists_softplusTwoLayer_w1p_dist_le_of_one_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {τ : ℝ} (hτ : 1 ≤ τ) (u : SpectralBarron d 2) :
    ∃ p ∈ PaperLib.SoftplusNetwork.admissibleParams d m (2 * ‖u‖) (4 * ‖u‖) 1,
      ‖SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) u - SoftplusNetwork.toW1p τ p‖ ≤
        (Real.sqrt 13 * Real.log 2 / τ + (2 * Real.sqrt 10 + 1) / Real.sqrt m) * ‖u‖ := by
  classical
  by_cases hu0 : ‖u‖ = 0
  · have hu_eq : u = 0 := norm_eq_zero.mp hu0
    subst hu_eq
    refine ⟨PaperLib.SoftplusNetwork.zeroFunctionParams hd m,
      PaperLib.SoftplusNetwork.zeroFunctionParams_mem_admissibleParams hd m
        (by positivity) (by positivity) zero_le_one, ?_⟩
    rw [SoftplusNetwork.toW1p_zeroFunctionParams, map_zero, sub_zero, norm_zero, norm_zero,
      mul_zero]
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
    have hδ_pos : 0 < ‖u‖ / (2 * Real.sqrt m) :=
      div_pos hu_pos (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)))
    have hhas : HasSum (fun k : Fin d → ℕ ↦
        u.coeff k • SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) (SpectralBarron.single k 1))
        (SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) u) := by
      simpa only [map_smul] using
        (SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2)).hasSum (hasSum_single_spectralBarron u)
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
    obtain ⟨F, hF_trunc⟩ := hhas (‖u‖ / (2 * Real.sqrt m)) hδ_pos
    have htrunc : ‖SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) u -
        ∑ k ∈ F, u.coeff k • SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2)
          (SpectralBarron.single k 1)‖ < ‖u‖ / (2 * Real.sqrt m) := by
      rw [norm_sub_rev]; simpa only [dist_eq_norm] using hF_trunc F le_rfl
    let F' : Finset (Fin d → ℕ) := F.filter (· ≠ 0)
    have hF' : ∀ k ∈ F', k ≠ 0 := fun k hk ↦ (Finset.mem_filter.mp hk).2
    let c : ℝ := ∑ k ∈ F, u.coeff k
    have hc_le : |c| ≤ ‖u‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
        le_mul_of_one_le_left (abs_nonneg _) (one_le_barronWeight 2 k)).trans (by
          rw [norm_eq_tsum]
          exact (summable_barronWeight_mul_abs_coeff u).sum_le_tsum F
            fun j _ ↦ mul_nonneg (barronWeight_pos 2 j).le (abs_nonneg _)))
    let M : ℝ := ∑ k ∈ F', |u.coeff k| * (π * freqSum k) ^ 2 *
      Real.sqrt ((6 * |π * freqSum k| + 2) ^ 2 + (2 * |π * freqSum k| + τ / 2) ^ 2)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (M / (‖u‖ / (2 * Real.sqrt m)))
    let N' : ℕ := max N 1
    have hN'pos : 0 < N' := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
    have hriem_lt : ‖(∑ k ∈ F', u.coeff k • modeSmoothResidW1p τ k) -
        finsetRiemannSumW1p τ u F' N'‖ < ‖u‖ / (2 * Real.sqrt m) := by
      refine (norm_finset_modeSmoothResidW1p_sub_riemannSum_le hτ u hF' hN'pos).trans_lt ?_
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN'pos)]
      have hlt' := (div_lt_iff₀ hδ_pos).mp (hN_gt.trans_le (Nat.cast_le.mpr (le_max_left N 1)))
      linarith
    obtain ⟨a, ha_mem, hmjb⟩ := InnerProductSpace.exists_avg_dist_le_div_sqrt_of_mem_convexHull
      (G := signedRidgeAtomSet d τ ‖u‖) (b := 2 * Real.sqrt 10 * ‖u‖)
      (f := finsetRiemannSumW1p τ u F' N') (N := m)
      (fun g hg ↦ norm_le_of_mem_signedRidgeAtomSet hτ (norm_nonneg u) hg)
      (finsetRiemannSumW1p_mem_convexHull hd hu_pos hF' hN'pos) hm_pos
    obtain ⟨p, hp_adm, hp_w1p⟩ :=
      exists_admissible_toW1p_eq_const_add_avg hm_pos hu_pos hc_le ha_mem
    refine ⟨p, hp_adm, ?_⟩
    have htri := norm_sub_le_four_add (SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) u)
      (∑ k ∈ F, u.coeff k •
        SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) (SpectralBarron.single k 1))
      (constH1 d c) (∑ k ∈ F', u.coeff k • modeSmoothResidW1p τ k)
      (finsetRiemannSumW1p τ u F' N') ((m : ℝ)⁻¹ • ∑ i : Fin m, a i)
      (SoftplusNetwork.toW1p τ p) hp_w1p
    have hsm := norm_finset_barron_sub_smooth_le (by linarith : 0 < τ) u F
    linarith [show ‖u‖ / (2 * Real.sqrt m) + (Real.sqrt 13 * Real.log 2 / τ) * ‖u‖ +
        ‖u‖ / (2 * Real.sqrt m) + 2 * Real.sqrt 10 * ‖u‖ / Real.sqrt m =
        (Real.sqrt 13 * Real.log 2 / τ + (2 * Real.sqrt 10 + 1) / Real.sqrt m) * ‖u‖ by ring]

private lemma barron_softplus_const_le_ten :
    Real.sqrt 13 * Real.log 2 + (2 * Real.sqrt 10 + 1) ≤ 10 := by
  have h13 : Real.sqrt 13 ≤ 3.61 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlog : Real.log 2 ≤ 0.7 := Real.log_two_lt_d9.le.trans (by norm_num)
  have h10 : Real.sqrt 10 ≤ 3.17 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hprod := mul_le_mul h13 hlog (Real.log_nonneg one_le_two) (by norm_num)
  linarith

/-- **Sharp $O(m^{-1/2})$ $H^1((0, 1)^d)$ Softplus two-layer approximation of spectral Barron
functions**: for $d \ge 1$, $m \ge 1$, and $u \in \mathcal{B}^2([0, 1]^d)$, taking
$\tau = \sqrt{m}$ yields an admissible width-$m$ rescaled Softplus network
`p ∈ PaperLib.SoftplusNetwork.admissibleParams d m (2 * ‖u‖) (4 * ‖u‖) 1` with
$\|u - u_m\|_{H^1((0, 1)^d)} \le 10 \|u\|_{\mathcal{B}^2} / \sqrt{m}$. -/
theorem exists_softplusTwoLayer_w1p_dist_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (u : SpectralBarron d 2) :
    ∃ p ∈ PaperLib.SoftplusNetwork.admissibleParams d m (2 * ‖u‖) (4 * ‖u‖) 1,
      ‖SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) u -
        SoftplusNetwork.toW1p (Real.sqrt m) p‖ ≤ 10 * ‖u‖ / Real.sqrt m := by
  have hτ : 1 ≤ Real.sqrt m := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  obtain ⟨p, hp, hbd⟩ := exists_softplusTwoLayer_w1p_dist_le_of_one_le hd hm hτ u
  refine ⟨p, hp, hbd.trans ?_⟩
  rw [← add_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right barron_softplus_const_le_ten (norm_nonneg u)) (Real.sqrt_nonneg _)

/-- **Logarithmic $H^1((0, 1)^d)$ Softplus two-layer approximation corollary**: for $d \ge 1$,
$m \ge 1$, and $u \in \mathcal{B}^2([0, 1]^d)$, there exists
`p ∈ PaperLib.SoftplusNetwork.admissibleParams d m (2 * ‖u‖) (4 * ‖u‖) 1` satisfying
$\|u - u_m\|_{H^1((0, 1)^d)} \le \|u\|_{\mathcal{B}^2} (6 \ln m + 30) / \sqrt{m}$. -/
theorem exists_softplusTwoLayer_w1p_dist_le_log {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (u : SpectralBarron d 2) :
    ∃ p ∈ PaperLib.SoftplusNetwork.admissibleParams d m (2 * ‖u‖) (4 * ‖u‖) 1,
      ‖SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2) u -
        SoftplusNetwork.toW1p (Real.sqrt m) p‖ ≤
        ‖u‖ * (6 * Real.log m + 30) / Real.sqrt m := by
  obtain ⟨p, hp, hbd⟩ := exists_softplusTwoLayer_w1p_dist_le hd hm u
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  exact ⟨p, hp, hbd.trans (div_le_div_of_nonneg_right (by nlinarith [norm_nonneg u])
    (Real.sqrt_nonneg _))⟩

/-- **Explicit integral form of the sharp $O(m^{-1/2})$ $H^1((0, 1)^d)$ Softplus approximation
theorem**: there exists $u_m \in \mathcal{F}_{\mathrm{sp}_{\sqrt{m}}, m}(\|u\|_{\mathcal{B}^2})$
such that
$\bigl(\int_{(0, 1)^d} (|u - u_m|^2 + \|\nabla u - \nabla u_m\|_2^2)\bigr)^{1/2} \le
10 \|u\|_{\mathcal{B}^2} / \sqrt{m}$. -/
theorem exists_softplusTwoLayer_integral_dist_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (u : SpectralBarron d 2) :
    ∃ u_m ∈ PaperLib.SoftplusNetwork.twoLayerClass (Real.rescaledSoftplus (Real.sqrt m))
        d m (2 * ‖u‖) (4 * ‖u‖) 1,
      Real.sqrt (∫ x in SpectralBarron.unitOpenCube d,
        ((u.eval x - u_m x) ^ 2 + ‖∇ u.eval x - ∇ u_m x‖ ^ 2)) ≤
        10 * ‖u‖ / Real.sqrt m := by
  obtain ⟨p, hp, hbd⟩ := exists_softplusTwoLayer_w1p_dist_le hd hm u
  refine ⟨PaperLib.SoftplusNetwork.eval (Real.rescaledSoftplus (Real.sqrt m)) p,
    ⟨p, hp, rfl⟩, ?_⟩
  rwa [← norm_toW1p_sub_softplus_eq_sqrt_integral (Real.sqrt m) u p]

/-- **Explicit integral form of the logarithmic $H^1((0, 1)^d)$ Softplus approximation
corollary**: there exists $u_m \in \mathcal{F}_{\mathrm{sp}_{\sqrt{m}}, m}(\|u\|_{\mathcal{B}^2})$
such that
$\bigl(\int_{(0, 1)^d} (|u - u_m|^2 + \|\nabla u - \nabla u_m\|_2^2)\bigr)^{1/2} \le
\|u\|_{\mathcal{B}^2} (6 \ln m + 30) / \sqrt{m}$. -/
theorem exists_softplusTwoLayer_integral_dist_le_log {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (u : SpectralBarron d 2) :
    ∃ u_m ∈ PaperLib.SoftplusNetwork.twoLayerClass (Real.rescaledSoftplus (Real.sqrt m))
        d m (2 * ‖u‖) (4 * ‖u‖) 1,
      Real.sqrt (∫ x in SpectralBarron.unitOpenCube d,
        ((u.eval x - u_m x) ^ 2 + ‖∇ u.eval x - ∇ u_m x‖ ^ 2)) ≤
        ‖u‖ * (6 * Real.log m + 30) / Real.sqrt m := by
  obtain ⟨p, hp, hbd⟩ := exists_softplusTwoLayer_w1p_dist_le_log hd hm u
  refine ⟨PaperLib.SoftplusNetwork.eval (Real.rescaledSoftplus (Real.sqrt m)) p,
    ⟨p, hp, rfl⟩, ?_⟩
  rwa [← norm_toW1p_sub_softplus_eq_sqrt_integral (Real.sqrt m) u p]

/-! ### 7. Concrete Non-Vacuity Witness -/

/-- Concrete `[Nontrivial]` witness in dimension $d = 2$ and width $m = 4$: the non-constant
spectral Barron function $u(x_1, x_2) = \cos(\pi x_1)\cos(\pi x_2)$ has strictly positive norm
$\|u\|_{\mathcal{B}^2} = 1 + 4\pi^2 > 0$ and admits an admissible width-$4$ rescaled Softplus
two-layer network satisfying both the sharp $10\|u\|/\sqrt{4}$ and logarithmic
$\|u\|(6\ln 4 + 30)/\sqrt{4}$ $H^1((0, 1)^2)$ approximation bounds. -/
theorem softplusTwoLayer_approx_witness :
    let u : SpectralBarron 2 2 := SpectralBarron.single (fun _ : Fin 2 ↦ 1) 1
    0 < ‖u‖ ∧
      u.eval 0 ≠ u.eval (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)) ∧
      ∃ p ∈ PaperLib.SoftplusNetwork.admissibleParams 2 4 (2 * ‖u‖) (4 * ‖u‖) 1,
        ‖SpectralBarron.toW1p 2 (by norm_num : (1 : ℝ) ≤ 2) u -
          SoftplusNetwork.toW1p (Real.sqrt 4) p‖ ≤ 10 * ‖u‖ / Real.sqrt 4 ∧
        ‖SpectralBarron.toW1p 2 (by norm_num : (1 : ℝ) ≤ 2) u -
          SoftplusNetwork.toW1p (Real.sqrt 4) p‖ ≤
          ‖u‖ * (6 * Real.log (4 : ℕ) + 30) / Real.sqrt 4 := by
  intro u
  have hnorm : 0 < ‖u‖ := by
    simp only [u, norm_single, abs_one, mul_one]; exact barronWeight_pos 2 _
  have hnc : u.eval 0 ≠ u.eval (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)) := by
    simp only [u, eval_single, mul_one, cosineMode_apply, Fin.prod_univ_two,
      Nat.cast_one, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Real.cos_pi]; norm_num
  obtain ⟨p, hp, hbd⟩ := exists_softplusTwoLayer_w1p_dist_le (d := 2) (m := 4)
    (by norm_num) (by norm_num) u
  have hlog : 0 ≤ Real.log ((4 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  exact ⟨hnorm, hnc, p, hp, hbd,
    hbd.trans (div_le_div_of_nonneg_right (by nlinarith [hnorm.le]) (Real.sqrt_nonneg _))⟩

end SmoothBarronApproximation

end SpectralBarron
