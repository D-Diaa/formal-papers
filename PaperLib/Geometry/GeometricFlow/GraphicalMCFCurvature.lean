/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.GeometricFlow.GraphicalSimonsGeneral

import PaperLib.Geometry.MeanCurvatureBernstein.GraphJacobiOperator

/-!
# Ecker–Huisken Interior Curvature Estimate for Graphical Mean Curvature Flow

This module proves the Ecker–Huisken (1991, Theorem 3.1 / Corollary 3.2(ii)) interior curvature
estimate for graphical mean curvature flow in arbitrary dimension `n`, completely under standard
Lean axioms, using the general-point Simons parabolic inequality from
`PaperLib.Geometry.GeometricFlow.GraphicalSimonsGeneral`.

## Main results

* `PaperLib.GeometricFlow.eckerHuisken_curvature_estimate`: explicit interior curvature
  estimate `|A_{w(t₀ + T)}(z)|² ≤ (8 n + 98) (R⁻² + T⁻¹) V⁴` on `closedBall y (R / 2)` under
  the uniform area-element bound `v_w ≤ V` (`1 ≤ V`) on `[t₀, t₀ + T] × closedBall y R`.

## References

* K. Ecker and G. Huisken, *Interior estimates for hypersurfaces moving by mean curvature*,
  Invent. Math. **105** (1991), no. 3, 547–569, Theorem 3.1 and Corollary 3.2(ii).
* G. Huisken, *Flow by mean curvature of convex surfaces into spheres*,
  J. Differential Geom. **20** (1984), no. 1, 237–266.
* K. Ecker, *Regularity Theory for Mean Curvature Flow*, Progress in Nonlinear Differential
  Equations and Their Applications, vol. 57, Birkhäuser, 2004, Chapter 4.
-/

public section

namespace PaperLib.GeometricFlow

open Filter Function InnerProductSpace Matrix Metric Set TauCeti Topology TranslatingSoliton
open scoped ContDiff Gradient Matrix RealInnerProductSpace

/-! ### 1. Bilinear metric form and parabolic operator helpers -/

private noncomputable def invMetricBilin {n : ℕ}
    (p u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix p i j * (u i * v j)

private lemma invMetricBilin_self {n : ℕ} (p u : EuclideanSpace ℝ (Fin n)) :
    invMetricBilin p u u = invMetricGradNormSq p u := by
  rw [invMetricBilin, invMetricGradNormSq_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma invMetricBilin_comm {n : ℕ} (p u v : EuclideanSpace ℝ (Fin n)) :
    invMetricBilin p u v = invMetricBilin p v u := by
  unfold invMetricBilin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(invGraphMetricMatrix_isSymm p).apply i j]; ring

private lemma invMetricBilin_add_right {n : ℕ} (p u v w : EuclideanSpace ℝ (Fin n)) :
    invMetricBilin p u (v + w) = invMetricBilin p u v + invMetricBilin p u w := by
  unfold invMetricBilin
  simp_rw [PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma invMetricBilin_add_left {n : ℕ} (p u v w : EuclideanSpace ℝ (Fin n)) :
    invMetricBilin p (u + v) w = invMetricBilin p u w + invMetricBilin p v w := by
  rw [invMetricBilin_comm, invMetricBilin_add_right, invMetricBilin_comm, invMetricBilin_comm p w]

private lemma invMetricBilin_smul_left {n : ℕ} (p u v : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    invMetricBilin p (c • u) v = c * invMetricBilin p u v := by
  unfold invMetricBilin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

private lemma invMetricBilin_smul_right {n : ℕ} (p u v : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    invMetricBilin p u (c • v) = c * invMetricBilin p u v := by
  rw [invMetricBilin_comm, invMetricBilin_smul_left, invMetricBilin_comm]

private lemma invMetricBilin_young {n : ℕ} (p u v : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : 0 < α) :
    2 * invMetricBilin p u v ≤
      α * invMetricGradNormSq p u + α⁻¹ * invMetricGradNormSq p v := by
  have hnn : 0 ≤ invMetricGradNormSq p (Real.sqrt α • u - Real.sqrt α⁻¹ • v) :=
    invMetricGradNormSq_nonneg p _
  have hexp : invMetricGradNormSq p (Real.sqrt α • u - Real.sqrt α⁻¹ • v) =
      α * invMetricGradNormSq p u - 2 * invMetricBilin p u v +
        α⁻¹ * invMetricGradNormSq p v := by
    rw [← invMetricBilin_self, sub_eq_add_neg, ← neg_one_smul ℝ (Real.sqrt α⁻¹ • v)]
    simp only [invMetricBilin_add_left, invMetricBilin_add_right,
      invMetricBilin_smul_left, invMetricBilin_smul_right, invMetricBilin_comm p v u]
    simp only [invMetricBilin_self]
    have h1 : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
    have h2 : Real.sqrt α⁻¹ * Real.sqrt α⁻¹ = α⁻¹ :=
      Real.mul_self_sqrt (inv_nonneg.mpr hα.le)
    have h3 : Real.sqrt α * Real.sqrt α⁻¹ = 1 := by
      rw [← Real.sqrt_mul hα.le, mul_inv_cancel₀ hα.ne', Real.sqrt_one]
    linear_combination
      invMetricGradNormSq p u * h1 - 2 * invMetricBilin p u v * h3 +
        invMetricGradNormSq p v * h2
  linarith

private lemma invMetricBilin_neg_young {n : ℕ} (p u v : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hα : 0 < α) :
    -2 * invMetricBilin p u v ≤
      α * invMetricGradNormSq p u + α⁻¹ * invMetricGradNormSq p v := by
  have h := invMetricBilin_young p (-u) v hα
  rw [show -u = (-1 : ℝ) • u by simp, invMetricBilin_smul_left] at h
  have hsq : invMetricGradNormSq p ((-1 : ℝ) • u) = invMetricGradNormSq p u := by
    rw [← invMetricBilin_self, invMetricBilin_smul_left, invMetricBilin_smul_right,
      invMetricBilin_self]; ring
  rw [hsq] at h
  linarith

private lemma invMetricGradNormSq_le_norm_sq {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) :
    invMetricGradNormSq p q ≤ ‖q‖ ^ 2 := by
  rw [invMetricGradNormSq_eq_norm_sq_sub]
  have hnn : 0 ≤ ⟪p, q⟫_ℝ ^ 2 / (1 + ‖p‖ ^ 2) := by positivity
  linarith

private lemma contDiffAt_time_slice'' {n : ℕ} {m : WithTop ℕ∞}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ m (Function.uncurry w) (t, x)) :
    ContDiffAt ℝ m (w t) x :=
  hw.comp x (contDiffAt_const.prodMk contDiffAt_id)

private lemma contDiffAt_space_slice'' {n : ℕ} {m : WithTop ℕ∞}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ m (Function.uncurry w) (t, x)) :
    ContDiffAt ℝ m (fun s ↦ w s x) t :=
  hw.comp t (contDiffAt_id.prodMk contDiffAt_const)

private lemma contDiffAt_graphAreaElement_sq_joint {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ 4 (Function.uncurry w) (t, x)) :
    ContDiffAt ℝ 3 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      graphAreaElement (w p.1) p.2 ^ 2) (t, x) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ graphAreaElement (w p.1) p.2 ^ 2) =
      fun p ↦ 1 + ∑ i : Fin n, ((∇ (w p.1) p.2) i) ^ 2 := by
    ext ⟨s, y⟩; simp only [sq_graphAreaElement, EuclideanSpace.real_norm_sq_eq]
  rw [heq]
  refine contDiffAt_const.add (ContDiffAt.sum fun i _ ↦ ContDiffAt.pow ?_ 2)
  have hF1 : ContDiffAt ℝ 3 (fderiv ℝ (Function.uncurry w)) (t, x) :=
    hw.fderiv_right (m := 3) (by norm_num)
  have hev : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (∇ (w p.1) p.2) i) =ᶠ[𝓝 (t, x)]
      fun p ↦ fderiv ℝ (Function.uncurry w) p (0, EuclideanSpace.single i 1) := by
    filter_upwards [hw.eventually (by simp)] with ⟨s₀, y₀⟩ hp
    have h' : HasFDerivAt (w s₀) _ y₀ :=
      (hp.differentiableAt (by norm_num)).hasFDerivAt.comp y₀
        ((hasFDerivAt_const (𝕜 := ℝ) s₀ y₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) y₀))
    rw [gradient_euclidean_apply, h'.fderiv]; rfl
  exact ((ContinuousLinearMap.apply ℝ ℝ
    (0, EuclideanSpace.single i (1 : ℝ)) :
      ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp (t, x)
    hF1).congr_of_eventuallyEq hev

/-! ### 3. Ecker–Huisken test function `h = φ(v_w²)` and `g = h |A_w|²` -/

private lemma graphicalParabolicOp_scalar_comp {n : ℕ}
    (w f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (φ : ℝ → ℝ)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hft : DifferentiableAt ℝ (fun s ↦ f s x) t)
    (hfx : ContDiffAt ℝ 2 (f t) x)
    (hφ : ContDiffAt ℝ 2 φ (f t x)) :
    graphicalParabolicOp w (fun s y ↦ φ (f s y)) t x =
      deriv φ (f t x) * graphicalParabolicOp w f t x -
        deriv (deriv φ) (f t x) * invMetricGradNormSq (∇ (w t) x) (∇ (f t) x) := by
  have hdt : deriv (fun s ↦ φ (f s x)) t = deriv φ (f t x) * deriv (fun s ↦ f s x) t := by
    have h := (hφ.differentiableAt (by norm_num)).hasDerivAt.comp t hft.hasDerivAt
    exact h.deriv
  have hhess (i j : Fin n) :
      graphHessianMatrix (fun y ↦ φ (f t y)) x i j =
        deriv φ (f t x) * graphHessianMatrix (f t) x i j +
        deriv (deriv φ) (f t x) *
          (fderiv ℝ (f t) x (EuclideanSpace.single i 1) *
            fderiv ℝ (f t) x (EuclideanSpace.single j 1)) := by
    have hev :
        (fun y ↦ fderiv ℝ (fun z ↦ φ (f t z)) y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
        fun y ↦ deriv φ (f t y) * fderiv ℝ (f t) y (EuclideanSpace.single i 1) := by
      filter_upwards [hfx.eventually (by simp),
        hfx.continuousAt.tendsto.eventually (hφ.eventually (by simp))] with y hfy hφy
      have hfd := (hφy.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.comp y
        (hfy.differentiableAt (by norm_num)).hasFDerivAt
      rw [show (fun z ↦ φ (f t z)) = φ ∘ f t from rfl, hfd.fderiv]
      simp [smul_eq_mul, mul_comm]
    have hstep : graphHessianMatrix (fun y ↦ φ (f t y)) x i j =
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ φ (f t z)) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) := by
      change graphHessianMatrix (φ ∘ f t) x i j = _
      rw [graphHessianMatrix_symm_apply (hφ.comp x hfx) i j, graphHessianMatrix_apply]
      have h1 :=
        (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
          (((hφ.comp x hfx).fderiv_right (m := 1) (by norm_num)).differentiableAt
            one_ne_zero).hasFDerivAt
      simpa [Function.comp_def] using
        (congrArg (fun L ↦ L (EuclideanSpace.single j 1)) h1.fderiv).symm
    have hφ1_cd : ContDiffAt ℝ 1 (deriv φ) (f t x) := by
      have h := hφ.fderiv_right (m := 1) (by norm_num)
      have heq : deriv φ =ᶠ[𝓝 (f t x)] fun s ↦ fderiv ℝ φ s 1 := by
        filter_upwards [hφ.eventually (by simp)] with s hs
        exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt).deriv
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp _
        h).congr_of_eventuallyEq heq
    have hd1 : HasFDerivAt (fun y ↦ deriv φ (f t y))
        ((deriv (deriv φ) (f t x)) • fderiv ℝ (f t) x) x := by
      have h := (hφ1_cd.differentiableAt one_ne_zero).hasDerivAt.hasFDerivAt.comp x
        (hfx.differentiableAt (by norm_num)).hasFDerivAt
      have heq : (deriv (deriv φ) (f t x)) • fderiv ℝ (f t) x =
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv φ) (f t x))).comp
            (fderiv ℝ (f t) x) := by
        ext v; simp [smul_eq_mul, mul_comm]
      rw [heq]; exact h
    have hd2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (f t) y (EuclideanSpace.single i 1)) x :=
      (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ))).differentiableAt.comp x
        ((hfx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have hfd := hd1.fun_mul hd2.hasFDerivAt
    rw [hstep, hev.fderiv_eq, hfd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hf_step : fderiv ℝ (fun y ↦ fderiv ℝ (f t) y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) = graphHessianMatrix (f t) x i j := by
      rw [graphHessianMatrix_symm_apply hfx i j, graphHessianMatrix_apply]
      have h1 :=
        (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
          ((hfx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      simpa [Function.comp_def] using congrArg (fun L ↦ L (EuclideanSpace.single j 1)) h1.fderiv
    rw [hf_step]; ring
  rw [graphicalParabolicOp_eq, graphicalParabolicOp_eq, hdt]
  simp_rw [hhess, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ (w t) x) i j *
        (deriv φ (f t x) * graphHessianMatrix (f t) x i j)) =
      deriv φ (f t x) * ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ (w t) x) i j * graphHessianMatrix (f t) x i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ (w t) x) i j *
        (deriv (deriv φ) (f t x) *
          (fderiv ℝ (f t) x (EuclideanSpace.single i 1) *
            fderiv ℝ (f t) x (EuclideanSpace.single j 1)))) =
      deriv (deriv φ) (f t x) * invMetricGradNormSq (∇ (w t) x) (∇ (f t) x) := by
    rw [invMetricGradNormSq_eq_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gradient_euclidean_apply, gradient_euclidean_apply]; ring
  rw [h1, h2]; ring

private lemma eckerHuisken_g_parabolic_le {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {V : ℝ}
    (hV : 1 ≤ V) (hv_le : graphAreaElement (w t) x ≤ V)
    (hw : ContDiffAt ℝ 4 (Function.uncurry w) (t, x))
    (hpde : ∀ᶠ y in 𝓝 x,
      deriv (fun s ↦ w s y) t = graphAreaElement (w t) y * graphMeanCurvature (w t) y)
    (hA_pos : 0 < graphSecondFFNormSq (w t) x) :
    let k : ℝ := (2 * V ^ 2)⁻¹
    let h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun s y ↦ graphAreaElement (w s) y ^ 2 / (1 - k * graphAreaElement (w s) y ^ 2)
    let g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun s y ↦ h s y * graphSecondFFNormSq (w s) y
    graphicalParabolicOp w g t x ≤
      -2 * k * g t x ^ 2 -
        (h t x)⁻¹ * invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (g t) x) -
        (k / 2) * g t x * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) / (h t x) ^ 2 := by
  intro k h g
  have hV_pos : 0 < V := by linarith
  have hk_pos : 0 < k := by positivity
  set v : ℝ := graphAreaElement (w t) x
  set f_val : ℝ := v ^ 2
  have hv_ge : 1 ≤ v := one_le_graphAreaElement (w t) x
  have hf_ge : 1 ≤ f_val := by nlinarith
  have hf_le : f_val ≤ V ^ 2 := by nlinarith [graphAreaElement_pos (w t) x]
  set D : ℝ := 1 - k * f_val
  have hkf_le : k * f_val ≤ 1 / 2 := by
    have : k * V ^ 2 = 1 / 2 := by dsimp [k]; field_simp
    nlinarith
  have hD_ge : 1 / 2 ≤ D := by linarith
  have hD_pos : 0 < D := by linarith
  have hh_val : h t x = f_val / D := rfl
  have hh_pos : 0 < h t x := div_pos (by linarith) hD_pos
  set a : ℝ := graphSecondFFNormSq (w t) x
  let φ : ℝ → ℝ := fun s ↦ s / (1 - k * s)
  have hφ_cd : ContDiffAt ℝ 2 φ f_val :=
    contDiffAt_id.div (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) hD_pos.ne'
  have hφ_d1 : (deriv φ) =ᶠ[𝓝 f_val] fun s ↦ (1 - k * s)⁻¹ ^ 2 := by
    have hopen : ∀ᶠ s in 𝓝 f_val, 1 - k * s ≠ 0 :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).eventually_ne hD_pos.ne'
    filter_upwards [hopen] with s hs
    have hd : HasDerivAt φ ((1 * (1 - k * s) - s * (0 - k * 1)) / (1 - k * s) ^ 2) s :=
      (hasDerivAt_id s).fun_div ((hasDerivAt_const s (1 : ℝ)).fun_sub
        ((hasDerivAt_id s).const_mul k)) hs
    rw [hd.deriv]; field_simp [hs]; ring
  have hφ_d1_at : deriv φ f_val = D⁻¹ ^ 2 := hφ_d1.self_of_nhds
  have hφ_d2_at : deriv (deriv φ) f_val = 2 * k * D⁻¹ ^ 3 := by
    rw [hφ_d1.deriv_eq]
    have hd1 : HasDerivAt (fun s ↦ 1 - k * s) (0 - k * 1) f_val :=
      (hasDerivAt_const f_val (1 : ℝ)).fun_sub ((hasDerivAt_id f_val).const_mul k)
    have hd2 : HasDerivAt (fun s ↦ (1 - k * s)⁻¹ ^ 2)
        ((2 : ℕ) * (1 - k * f_val)⁻¹ ^ (2 - 1) * (-(0 - k * 1) / (1 - k * f_val) ^ 2)) f_val :=
      (hd1.fun_inv hD_pos.ne').fun_pow 2
    rw [hd2.deriv]; dsimp [D]; field_simp [hD_pos.ne']; ring
  -- Regularity of `f(s, y) = v_w(s, y)²`, `h`, and `|A|²`.
  let f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ graphAreaElement (w s) y ^ 2
  have hf_joint : ContDiffAt ℝ 3 (Function.uncurry f) (t, x) :=
    contDiffAt_graphAreaElement_sq_joint hw
  have hft : DifferentiableAt ℝ (fun s ↦ f s x) t :=
    (contDiffAt_space_slice'' hf_joint).differentiableAt (by norm_num)
  have hfx : ContDiffAt ℝ 2 (f t) x := (contDiffAt_time_slice'' hf_joint).of_le (by norm_num)
  have hh_t : DifferentiableAt ℝ (fun s ↦ h s x) t :=
    show DifferentiableAt ℝ (φ ∘ fun s ↦ f s x) t from
      (hφ_cd.differentiableAt (by norm_num)).comp t hft
  have hh_x : ContDiffAt ℝ 2 (h t) x :=
    show ContDiffAt ℝ 2 (φ ∘ f t) x from hφ_cd.comp x hfx
  have hA2_joint : ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      graphSecondFFNormSq (w p.1) p.2) (t, x) := contDiffAt_graphSecondFFNormSq_joint hw
  have hAt : DifferentiableAt ℝ (fun s ↦ graphSecondFFNormSq (w s) x) t :=
    (hA2_joint.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hAx : ContDiffAt ℝ 2 (graphSecondFFNormSq (w t)) x :=
    hA2_joint.comp x (contDiffAt_const.prodMk contDiffAt_id)
  -- Gradient relations: `∇ f = 2 v ∇ v`, `∇ h = D⁻² ∇ f`, `∇ g = h ∇ a + a ∇ h`.
  have hgrad_f : ∇ (f t) x = (2 * v) • ∇ (graphAreaElement (w t)) x := by
    have hv_cd : ContDiffAt ℝ 2 (graphAreaElement (w t)) x := by
      have heq : graphAreaElement (w t) = fun y ↦ Real.sqrt (f t y) :=
        funext fun y ↦ by rw [graphAreaElement_apply, ← sq_graphAreaElement]
      rw [heq]; exact hfx.sqrt (by positivity)
    ext i
    rw [gradient_euclidean_apply, PiLp.smul_apply, smul_eq_mul, gradient_euclidean_apply]
    have hfd := (hv_cd.differentiableAt (by norm_num)).hasFDerivAt.pow 2
    have hfd' : fderiv ℝ (f t) x = (2 * v) • fderiv ℝ (graphAreaElement (w t)) x := by
      convert hfd.fderiv using 1; ext z; simp [v, smul_eq_mul]
    rw [hfd', smul_apply, smul_eq_mul]
  have hgrad_h : ∇ (h t) x = D⁻¹ ^ 2 • ∇ (f t) x := by
    ext i
    rw [gradient_euclidean_apply, PiLp.smul_apply, smul_eq_mul, gradient_euclidean_apply]
    have hfd := (hφ_cd.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.comp x
      (hfx.differentiableAt (by norm_num)).hasFDerivAt
    have hfd' : fderiv ℝ (h t) x = deriv φ f_val • fderiv ℝ (f t) x := by
      rw [show h t = φ ∘ f t from rfl, hfd.fderiv]; ext z; simp [smul_eq_mul, mul_comm]
    rw [hfd', hφ_d1_at, smul_apply, smul_eq_mul]
  have hgrad_g : ∇ (g t) x =
      h t x • ∇ (graphSecondFFNormSq (w t)) x + a • ∇ (h t) x := by
    ext i
    rw [gradient_euclidean_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, gradient_euclidean_apply, gradient_euclidean_apply]
    have hfd := (hh_x.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      (hAx.differentiableAt (by norm_num)).hasFDerivAt
    rw [show g t = fun y ↦ h t y * graphSecondFFNormSq (w t) y from rfl, hfd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, a]
  -- Evolution of `h`: `L_w h = -2 h (1 + k h) a - ((3 + k f_val) / (2 h)) |∇ h|²_{g⁻¹}`.
  have hgrad_v_sq : invMetricGradNormSq (∇ (w t) x) (∇ (graphAreaElement (w t)) x) =
      (4 * f_val)⁻¹ * D ^ 4 * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) := by
    have h1 : invMetricGradNormSq (∇ (w t) x) (∇ (f t) x) =
        4 * f_val * invMetricGradNormSq (∇ (w t) x) (∇ (graphAreaElement (w t)) x) := by
      rw [hgrad_f, ← invMetricBilin_self, invMetricBilin_smul_left, invMetricBilin_smul_right,
        invMetricBilin_self]; ring
    have h2 : invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) =
        D⁻¹ ^ 4 * invMetricGradNormSq (∇ (w t) x) (∇ (f t) x) := by
      rw [hgrad_h, ← invMetricBilin_self, invMetricBilin_smul_left, invMetricBilin_smul_right,
        invMetricBilin_self]; ring
    rw [h2, h1]; field_simp [hD_pos.ne', (show f_val ≠ 0 by linarith)]
  have hgrad_f_sq : invMetricGradNormSq (∇ (w t) x) (∇ (f t) x) =
      D ^ 4 * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) := by
    have h2 : invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) =
        D⁻¹ ^ 4 * invMetricGradNormSq (∇ (w t) x) (∇ (f t) x) := by
      rw [hgrad_h, ← invMetricBilin_self, invMetricBilin_smul_left, invMetricBilin_smul_right,
        invMetricBilin_self]; ring
    rw [h2]; field_simp [hD_pos.ne']
  have hLh : graphicalParabolicOp w h t x =
      -2 * h t x * (1 + k * h t x) * a -
        ((3 + k * f_val) / (2 * h t x)) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) := by
    have hLh' : graphicalParabolicOp w h t x =
        deriv φ (f t x) * graphicalParabolicOp w f t x -
        deriv (deriv φ) (f t x) * invMetricGradNormSq (∇ (w t) x) (∇ (f t) x) :=
      graphicalParabolicOp_scalar_comp w f φ hft hfx hφ_cd
    rw [hLh', graphicalParabolicOp_graphAreaElement_sq (hw.of_le (by norm_num)) hpde,
      hφ_d1_at, hφ_d2_at, hgrad_v_sq, hgrad_f_sq, hh_val]
    have hD_eq : 1 - k * f_val = D := rfl
    change D⁻¹ ^ 2 * (-2 * f_val * a - 6 * ((4 * f_val)⁻¹ * D ^ 4 * _)) -
        2 * k * D⁻¹ ^ 3 * (D ^ 4 * _) = _
    field_simp [hD_pos.ne', (show f_val ≠ 0 by linarith)]
    nlinarith [hD_eq]
  -- Evolution of `g = h * a`.
  have hLg_mul : graphicalParabolicOp w g t x =
      a * graphicalParabolicOp w h t x +
        h t x * graphicalParabolicOp w (fun s y ↦ graphSecondFFNormSq (w s) y) t x -
        2 * invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (graphSecondFFNormSq (w t)) x) := by
    have hm := graphicalParabolicOp_mul w h (fun s y ↦ graphSecondFFNormSq (w s) y)
      hh_t hAt hh_x hAx
    simpa [g, a, invMetricBilin] using hm
  have hsimons := two_mul_graphSecondFFNormSq_mul_parabolicOp_le hw hpde
  have hLa_bound : h t x * graphicalParabolicOp w (fun s y ↦ graphSecondFFNormSq (w s) y) t x ≤
      2 * h t x * a ^ 2 -
        (h t x / (2 * a)) *
          invMetricGradNormSq (∇ (w t) x) (∇ (graphSecondFFNormSq (w t)) x) := by
    have h1 : 2 * a * graphicalParabolicOp w (fun s y ↦ graphSecondFFNormSq (w s) y) t x ≤
        4 * a ^ 3 - invMetricGradNormSq (∇ (w t) x) (∇ (graphSecondFFNormSq (w t)) x) := by
      linarith
    have h2 : graphicalParabolicOp w (fun s y ↦ graphSecondFFNormSq (w s) y) t x ≤
        2 * a ^ 2 - (2 * a)⁻¹ * invMetricGradNormSq (∇ (w t) x)
          (∇ (graphSecondFFNormSq (w t)) x) := by
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (show 0 ≤ 2 * a by linarith))
      field_simp [hA_pos.ne'] at this ⊢; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hh_pos.le
    calc h t x * graphicalParabolicOp w (fun s y ↦ graphSecondFFNormSq (w s) y) t x
        ≤ h t x * (2 * a ^ 2 - (2 * a)⁻¹ *
            invMetricGradNormSq (∇ (w t) x) (∇ (graphSecondFFNormSq (w t)) x)) := h3
      _ = 2 * h t x * a ^ 2 -
            (h t x / (2 * a)) *
              invMetricGradNormSq (∇ (w t) x) (∇ (graphSecondFFNormSq (w t)) x) := by
          field_simp [hA_pos.ne']
  -- Split `-2 B(∇ h, ∇ a)`: first half via `∇ g`, second half via Young's inequality.
  have hcross1 : -invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (graphSecondFFNormSq (w t)) x) =
      -(h t x)⁻¹ * invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (g t) x) +
        (a / h t x) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) := by
    have hg_bilin : invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (g t) x) =
        h t x * invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (graphSecondFFNormSq (w t)) x) +
        a * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) := by
      rw [hgrad_g, invMetricBilin_add_right, invMetricBilin_smul_right,
        invMetricBilin_smul_right, invMetricBilin_self]
    rw [hg_bilin]; field_simp [hh_pos.ne']; ring
  have hcross2 : -invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (graphSecondFFNormSq (w t)) x) ≤
      (a / (2 * h t x)) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) +
        (h t x / (2 * a)) *
          invMetricGradNormSq (∇ (w t) x) (∇ (graphSecondFFNormSq (w t)) x) := by
    have hy := invMetricBilin_neg_young (∇ (w t) x) (∇ (h t) x)
      (∇ (graphSecondFFNormSq (w t)) x) (div_pos hA_pos hh_pos)
    rw [inv_div] at hy
    have hdiv1 : a / h t x = 2 * (a / (2 * h t x)) := by field_simp [hh_pos.ne']
    have hdiv2 : h t x / a = 2 * (h t x / (2 * a)) := by field_simp [hA_pos.ne']
    rw [hdiv1, hdiv2] at hy
    linarith
  have hgradh_nn : 0 ≤ invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) :=
    invMetricGradNormSq_nonneg _ _
  have hkf_ge : k ≤ k * f_val := by nlinarith
  have hg_def : g t x = h t x * a := rfl
  have hcomb : graphicalParabolicOp w g t x ≤
      -2 * k * g t x ^ 2 -
        (h t x)⁻¹ * invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (g t) x) -
        (k * f_val / 2) * (a / h t x) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) := by
    have hsplit :
        -2 * invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (graphSecondFFNormSq (w t)) x) =
        -invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (graphSecondFFNormSq (w t)) x) +
        -invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (graphSecondFFNormSq (w t)) x) := by ring
    have hstep1 : graphicalParabolicOp w g t x ≤
        a * (-2 * h t x * (1 + k * h t x) * a -
          ((3 + k * f_val) / (2 * h t x)) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x)) +
        (2 * h t x * a ^ 2 -
          (h t x / (2 * a)) *
            invMetricGradNormSq (∇ (w t) x) (∇ (graphSecondFFNormSq (w t)) x)) +
        (-(h t x)⁻¹ * invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (g t) x) +
          (a / h t x) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x)) +
        ((a / (2 * h t x)) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) +
          (h t x / (2 * a)) *
            invMetricGradNormSq (∇ (w t) x) (∇ (graphSecondFFNormSq (w t)) x)) := by
      rw [hLg_mul, hLh]
      linarith [hLa_bound, hcross1, hcross2, hsplit]
    have halg : a * (-2 * h t x * (1 + k * h t x) * a -
          ((3 + k * f_val) / (2 * h t x)) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x)) +
        (2 * h t x * a ^ 2 -
          (h t x / (2 * a)) *
            invMetricGradNormSq (∇ (w t) x) (∇ (graphSecondFFNormSq (w t)) x)) +
        (-(h t x)⁻¹ * invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (g t) x) +
          (a / h t x) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x)) +
        ((a / (2 * h t x)) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) +
          (h t x / (2 * a)) *
            invMetricGradNormSq (∇ (w t) x) (∇ (graphSecondFFNormSq (w t)) x)) =
        -2 * k * g t x ^ 2 -
          (h t x)⁻¹ * invMetricBilin (∇ (w t) x) (∇ (h t) x) (∇ (g t) x) -
          (k * f_val / 2) * (a / h t x) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) := by
      rw [hg_def]; field_simp [hh_pos.ne', hA_pos.ne']; ring
    linarith
  have htail : (k / 2) * g t x * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) / (h t x) ^ 2 ≤
      (k * f_val / 2) * (a / h t x) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) := by
    have heq1 : (k / 2) * g t x * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) / (h t x) ^ 2 =
        (k / 2) * (a / h t x) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) := by
      rw [hg_def]; field_simp [hh_pos.ne']
    rw [heq1]
    have hcoeff : k / 2 ≤ k * f_val / 2 := by
      have : k ≤ k * f_val := le_mul_of_one_le_right hk_pos.le hf_ge
      linarith
    have hfac : 0 ≤ (a / h t x) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) :=
      mul_nonneg (div_nonneg hA_pos.le hh_pos.le) (invMetricGradNormSq_nonneg _ _)
    calc (k / 2) * (a / h t x) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x)
        = (k / 2) * ((a / h t x) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x)) := by ring
      _ ≤ (k * f_val / 2) * ((a / h t x) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x)) :=
          mul_le_mul_of_nonneg_right hcoeff hfac
      _ = (k * f_val / 2) * (a / h t x) * invMetricGradNormSq (∇ (w t) x) (∇ (h t) x) := by ring
  linarith

/-! ### 4. Cutoff maximum principle and Ecker–Huisken curvature estimate -/

private lemma eckerHuisken_cutoff_bounds {n : ℕ}
    (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (y x₁ : EuclideanSpace ℝ (Fin n)) (t₀ t₁ R T : ℝ)
    (hR : 0 < R) (hT : 0 < T)
    (ht₁_mem : t₁ ∈ Set.Icc t₀ (t₀ + T))
    (hx₁_mem : x₁ ∈ Metric.closedBall y R)
    (hη_pos : 0 < (1 - ‖x₁ - y‖ ^ 2 / R ^ 2) ^ 2 * ((t₁ - t₀) / T))
    (hηx : ContDiffAt ℝ 2
      (fun x ↦ (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ 2 * ((t₁ - t₀) / T)) x₁) :
    let η : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun s x ↦ (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ 2 * ((s - t₀) / T)
    invMetricGradNormSq (∇ (w t₁) x₁) (∇ (η t₁) x₁) / η t₁ x₁ ≤ 16 * R⁻¹ ^ 2 ∧
      graphicalParabolicOp w η t₁ x₁ ≤ T⁻¹ + 4 * (n : ℝ) * R⁻¹ ^ 2 := by
  intro η
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 - ‖x - y‖ ^ 2 / R ^ 2
  let τ : ℝ := (t₁ - t₀) / T
  have hnorm_le : ‖x₁ - y‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx₁_mem
  have hnorm2_le : ‖x₁ - y‖ ^ 2 / R ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [norm_nonneg (x₁ - y)]
  have hψ_ge0 : 0 ≤ ψ x₁ := by dsimp [ψ]; linarith
  have hψ_le1 : ψ x₁ ≤ 1 := by
    dsimp [ψ]
    have : 0 ≤ ‖x₁ - y‖ ^ 2 / R ^ 2 := by positivity
    linarith
  have hτ_ge0 : 0 ≤ τ := div_nonneg (by linarith [ht₁_mem.1]) hT.le
  have hτ_le1 : τ ≤ 1 := by rw [div_le_one hT]; linarith [ht₁_mem.2]
  have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x - y‖ ^ 2 = ∑ i : Fin n, (x i - y i) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hproj (i j : Fin n) :
      EuclideanSpace.proj (𝕜 := ℝ) i (EuclideanSpace.single j (1 : ℝ)) =
        if i = j then 1 else 0 := by
    change (EuclideanSpace.single j (1 : ℝ)) i = if i = j then 1 else 0
    simp only [PiLp.ofLp_single, Pi.single_apply]
  have hψ_fd (x : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt ψ
        (∑ i : Fin n, (-(2 * (x i - y i) / R ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    have hsum_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin n, (z i - y i) ^ 2)
        (∑ i : Fin n, (2 * (x i - y i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i - y i)
          (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (y i)
      convert h1.pow 2 using 1
      ext v; simp
    have hψ_eq : ψ = fun z ↦ 1 - (∑ i : Fin n, (z i - y i) ^ 2) * (R ^ 2)⁻¹ := by
      ext z; simp [ψ, hnorm_eq, div_eq_mul_inv]
    rw [hψ_eq]
    convert (hsum_fd.mul_const (R ^ 2)⁻¹).const_sub (1 : ℝ) using 1
    ext v
    simp only [neg_apply, smul_apply, sum_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hη_fd (x : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt (η t₁)
        ((2 * ψ x * τ) •
          ∑ i : Fin n, (-(2 * (x i - y i) / R ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    have hη_eq : η t₁ = fun z ↦ ψ z ^ 2 * τ := rfl
    rw [hη_eq]
    convert ((hψ_fd x).pow 2).mul_const τ using 1
    ext v; simp only [smul_apply, smul_eq_mul]; ring
  have hgrad_η (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
      fderiv ℝ (η t₁) x (EuclideanSpace.single i 1) =
        (-4 * τ / R ^ 2) * (ψ x * (x i - y i)) := by
    rw [(hη_fd x).fderiv]
    simp only [smul_apply, sum_apply, smul_eq_mul,
      hproj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  -- Part 1: gradient bound `invMetricGradNormSq (∇ (w t₁) x₁) (∇ (η t₁) x₁) / η t₁ x₁ ≤ 16 R⁻²`.
  have hgrad_bound :
      invMetricGradNormSq (∇ (w t₁) x₁) (∇ (η t₁) x₁) / η t₁ x₁ ≤ 16 * R⁻¹ ^ 2 := by
    have hnorm_grad : ‖∇ (η t₁) x₁‖ ^ 2 =
        16 * τ ^ 2 * ψ x₁ ^ 2 * ‖x₁ - y‖ ^ 2 / R ^ 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, hnorm_eq, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [gradient_euclidean_apply, hgrad_η x₁ i]
      ring
    have hdiv_eq : ‖∇ (η t₁) x₁‖ ^ 2 / η t₁ x₁ =
        16 * τ * (‖x₁ - y‖ ^ 2 / R ^ 2) * R⁻¹ ^ 2 := by
      have hη_val : η t₁ x₁ = ψ x₁ ^ 2 * τ := rfl
      have hη_pos' : 0 < ψ x₁ ^ 2 * τ := hη_pos
      have hψ_ne : ψ x₁ ≠ 0 := by
        intro h0; rw [h0] at hη_pos'; norm_num at hη_pos'
      have hτ_ne : τ ≠ 0 := by
        intro h0; rw [h0] at hη_pos'; norm_num at hη_pos'
      rw [hnorm_grad, hη_val]
      field_simp [hR.ne', hψ_ne, hτ_ne]
    have hstep1 : invMetricGradNormSq (∇ (w t₁) x₁) (∇ (η t₁) x₁) / η t₁ x₁ ≤
        ‖∇ (η t₁) x₁‖ ^ 2 / η t₁ x₁ :=
      div_le_div_of_nonneg_right (invMetricGradNormSq_le_norm_sq _ _) hη_pos.le
    rw [hdiv_eq] at hstep1
    have hprod_le : τ * (‖x₁ - y‖ ^ 2 / R ^ 2) ≤ 1 := by
      nlinarith [div_nonneg (sq_nonneg ‖x₁ - y‖) (sq_nonneg R)]
    have hcoeff : 0 ≤ 16 * R⁻¹ ^ 2 := by positivity
    nlinarith
  -- Part 2: parabolic operator bound `L_w η(t₁, x₁) ≤ T⁻¹ + 4 n R⁻²`.
  have hL_bound : graphicalParabolicOp w η t₁ x₁ ≤ T⁻¹ + 4 * (n : ℝ) * R⁻¹ ^ 2 := by
    have hdt_η : deriv (fun s ↦ η s x₁) t₁ = ψ x₁ ^ 2 / T := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - t₀) / T) (1 / T) t₁ :=
        ((hasDerivAt_id t₁).sub_const t₀).div_const T
      have h2 : HasDerivAt (fun s : ℝ ↦ ψ x₁ ^ 2 * ((s - t₀) / T)) (ψ x₁ ^ 2 * (1 / T)) t₁ :=
        h1.const_mul (ψ x₁ ^ 2)
      rw [show (fun s ↦ η s x₁) = fun s ↦ ψ x₁ ^ 2 * ((s - t₀) / T) from rfl, h2.deriv]
      ring
    have hhess_η (i j : Fin n) :
        graphHessianMatrix (η t₁) x₁ i j =
          (8 * τ / R ^ 4) * ((x₁ i - y i) * (x₁ j - y j)) -
            (4 * τ * ψ x₁ / R ^ 2) * (if i = j then 1 else 0) := by
      have hstep : graphHessianMatrix (η t₁) x₁ i j =
          fderiv ℝ (fun x ↦ fderiv ℝ (η t₁) x (EuclideanSpace.single i 1)) x₁
            (EuclideanSpace.single j 1) := by
        rw [graphHessianMatrix_symm_apply hηx i j, graphHessianMatrix_apply]
        have h1 :=
          (ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single i (1 : ℝ)) :
              (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x₁
            ((hηx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        simpa [Function.comp_def] using
          (congrArg (fun L ↦ L (EuclideanSpace.single j 1)) h1.fderiv).symm
      rw [hstep]
      have hfun_eq : (fun x ↦ fderiv ℝ (η t₁) x (EuclideanSpace.single i 1)) =
          fun x ↦ (-4 * τ / R ^ 2) * (ψ x * (x i - y i)) := funext fun x ↦ hgrad_η x i
      rw [hfun_eq]
      have hlin_fd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x i - y i)
          (EuclideanSpace.proj (𝕜 := ℝ) i) x₁ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (y i)
      have hmul_fd := ((hψ_fd x₁).fun_mul hlin_fd).const_mul (-4 * τ / R ^ 2)
      rw [hmul_fd.fderiv]
      simp only [smul_apply, add_apply, sum_apply, smul_eq_mul, hproj, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp only [hij, ↓reduceIte]; ring
    have hsum_split :
        (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t₁) x₁) i j * graphHessianMatrix (η t₁) x₁ i j) =
        (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t₁) x₁) i j *
            ((8 * τ / R ^ 4) * ((x₁ i - y i) * (x₁ j - y j)))) -
        (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t₁) x₁) i j *
            ((4 * τ * ψ x₁ / R ^ 2) * (if i = j then 1 else 0))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hhess_η i j, mul_sub]
    rw [graphicalParabolicOp_eq, hdt_η, hsum_split]
    have hpart1 :
        0 ≤ ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t₁) x₁) i j *
            ((8 * τ / R ^ 4) * ((x₁ i - y i) * (x₁ j - y j))) := by
      have heq : (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t₁) x₁) i j *
            ((8 * τ / R ^ 4) * ((x₁ i - y i) * (x₁ j - y j)))) =
          (8 * τ / R ^ 4) * invMetricGradNormSq (∇ (w t₁) x₁) (x₁ - y) := by
        rw [invMetricGradNormSq_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [PiLp.sub_apply]; ring
      rw [heq]
      exact mul_nonneg (by positivity) (invMetricGradNormSq_nonneg _ _)
    have hpart2 :
        (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t₁) x₁) i j *
            ((4 * τ * ψ x₁ / R ^ 2) * (if i = j then 1 else 0))) ≤
          4 * (n : ℝ) * R⁻¹ ^ 2 := by
      have hsimp : (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ (w t₁) x₁) i j *
            ((4 * τ * ψ x₁ / R ^ 2) * (if i = j then 1 else 0))) =
          (4 * τ * ψ x₁ / R ^ 2) * ∑ i : Fin n, invGraphMetricMatrix (∇ (w t₁) x₁) i i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsimp]
      have htr : (∑ i : Fin n, invGraphMetricMatrix (∇ (w t₁) x₁) i i) ≤ (n : ℝ) := by
        calc (∑ i : Fin n, invGraphMetricMatrix (∇ (w t₁) x₁) i i)
            ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              rw [invGraphMetricMatrix_apply]; simp only [ite_true]
              have : 0 ≤ (∇ (w t₁) x₁) i * (∇ (w t₁) x₁) i / (1 + ‖∇ (w t₁) x₁‖ ^ 2) := by
                rw [← sq]; positivity
              linarith
          _ = (n : ℝ) := by simp
      have htr_nn : 0 ≤ ∑ i : Fin n, invGraphMetricMatrix (∇ (w t₁) x₁) i i :=
        Finset.sum_nonneg fun i _ ↦ by
          rw [invGraphMetricMatrix_apply]; simp only [ite_true]
          have hle : (∇ (w t₁) x₁) i * (∇ (w t₁) x₁) i ≤ 1 + ‖∇ (w t₁) x₁‖ ^ 2 := by
            rw [← sq, EuclideanSpace.real_norm_sq_eq]
            have h1 : ((∇ (w t₁) x₁) i) ^ 2 ≤ ∑ k : Fin n, ((∇ (w t₁) x₁) k) ^ 2 :=
              Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
            linarith
          have hdiv : (∇ (w t₁) x₁) i * (∇ (w t₁) x₁) i / (1 + ‖∇ (w t₁) x₁‖ ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact hle
          linarith
      have hcoef_le : 4 * τ * ψ x₁ / R ^ 2 ≤ 4 * R⁻¹ ^ 2 := by
        have h1 : τ * ψ x₁ ≤ 1 := by nlinarith
        have h2 : 4 * τ * ψ x₁ / R ^ 2 = 4 * (τ * ψ x₁) * R⁻¹ ^ 2 := by
          rw [inv_pow, div_eq_mul_inv]; ring
        rw [h2]; nlinarith [sq_nonneg R⁻¹]
      have hcoef_nn : 0 ≤ 4 * τ * ψ x₁ / R ^ 2 := by positivity
      calc (4 * τ * ψ x₁ / R ^ 2) * ∑ i : Fin n, invGraphMetricMatrix (∇ (w t₁) x₁) i i
          ≤ (4 * R⁻¹ ^ 2) * (n : ℝ) := mul_le_mul hcoef_le htr htr_nn (by positivity)
        _ = 4 * (n : ℝ) * R⁻¹ ^ 2 := by ring
    have hdt_le : ψ x₁ ^ 2 / T ≤ T⁻¹ := by
      have h1 : ψ x₁ ^ 2 ≤ 1 := by nlinarith
      rw [div_eq_mul_inv]
      nlinarith [inv_nonneg.mpr hT.le]
    linarith
  exact ⟨hgrad_bound, hL_bound⟩

private lemma contDiffAt_eckerHuisken_cutoff {n : ℕ}
    (y x₁ : EuclideanSpace ℝ (Fin n)) (t₀ t₁ R T : ℝ) :
    ContDiffAt ℝ 2
      (Function.uncurry fun s (x : EuclideanSpace ℝ (Fin n)) ↦
        (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ 2 * ((s - t₀) / T)) (t₁, x₁) := by
  have heq : (Function.uncurry fun s (x : EuclideanSpace ℝ (Fin n)) ↦
        (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ 2 * ((s - t₀) / T)) =
      fun p ↦ (1 - (∑ i : Fin n, (p.2 i - y i) ^ 2) / R ^ 2) ^ 2 * ((p.1 - t₀) / T) := by
    ext ⟨s, x⟩
    have hnorm : ‖x - y‖ ^ 2 = ∑ i : Fin n, (x i - y i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    simp only [Function.uncurry_apply_pair, hnorm]
  rw [heq]
  refine (ContDiffAt.pow (contDiffAt_const.sub ?_) 2).mul
    ((contDiffAt_fst.sub contDiffAt_const).div_const T)
  exact (ContDiffAt.sum fun i _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (t₁, x₁) contDiffAt_snd).sub
      contDiffAt_const).pow 2).div_const (R ^ 2)

private lemma eckerHuisken_combine_bounds (n : ℕ) {R T V ηg Lη gη : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hV : 1 ≤ V)
    (hmaster : 2 * (2 * V ^ 2)⁻¹ * ηg ≤ Lη + (2 + (2 * (2 * V ^ 2)⁻¹)⁻¹) * gη)
    (hgrad : gη ≤ 16 * R⁻¹ ^ 2) (hL : Lη ≤ T⁻¹ + 4 * (n : ℝ) * R⁻¹ ^ 2) :
    ηg ≤ (4 * (n : ℝ) + 48) * (R⁻¹ ^ 2 + T⁻¹) * V ^ 4 := by
  have hV_pos : 0 < V := by linarith
  have hV2_ge1 : 1 ≤ V ^ 2 := by nlinarith
  have h2k_eq : 2 * (2 * V ^ 2)⁻¹ = (V ^ 2)⁻¹ := by field_simp
  rw [h2k_eq, inv_inv] at hmaster
  have hL_le : Lη ≤ (T⁻¹ + 4 * (n : ℝ) * R⁻¹ ^ 2) * V ^ 2 :=
    hL.trans (le_mul_of_one_le_right (by positivity) hV2_ge1)
  have hgrad_le : (2 + V ^ 2) * gη ≤ 48 * R⁻¹ ^ 2 * V ^ 2 := by
    have h1 : 2 + V ^ 2 ≤ 3 * V ^ 2 := by linarith
    calc (2 + V ^ 2) * gη ≤ (2 + V ^ 2) * (16 * R⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left hgrad (by positivity)
      _ ≤ (3 * V ^ 2) * (16 * R⁻¹ ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 48 * R⁻¹ ^ 2 * V ^ 2 := by ring
  have hsum : (T⁻¹ + 4 * (n : ℝ) * R⁻¹ ^ 2) * V ^ 2 + 48 * R⁻¹ ^ 2 * V ^ 2 ≤
      (4 * (n : ℝ) + 48) * (R⁻¹ ^ 2 + T⁻¹) * V ^ 2 := by
    have : 0 ≤ (4 * (n : ℝ) + 47) * T⁻¹ * V ^ 2 := by positivity
    linarith
  have h1 : (V ^ 2)⁻¹ * ηg ≤ (4 * (n : ℝ) + 48) * (R⁻¹ ^ 2 + T⁻¹) * V ^ 2 := by
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ V ^ 2 by positivity)
  have hlhs : (V ^ 2)⁻¹ * ηg * V ^ 2 = ηg := by field_simp [hV_pos.ne']
  rw [hlhs] at h2
  calc ηg ≤ (4 * (n : ℝ) + 48) * (R⁻¹ ^ 2 + T⁻¹) * V ^ 2 * V ^ 2 := h2
    _ = (4 * (n : ℝ) + 48) * (R⁻¹ ^ 2 + T⁻¹) * V ^ 4 := by ring

private noncomputable def eckerHuiskenPhi {n : ℕ}
    (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t₀ R T V : ℝ)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ 2 * ((s - t₀) / T) *
    (graphAreaElement (w s) x ^ 2 /
      (1 - (2 * V ^ 2)⁻¹ * graphAreaElement (w s) x ^ 2) *
      graphSecondFFNormSq (w s) x)

private lemma continuousOn_eckerHuiskenPhi {n : ℕ}
    (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t₀ R T V : ℝ) (hV : 1 ≤ V)
    (hw_cd4 : ∀ p ∈ Set.Icc t₀ (t₀ + T) ×ˢ Metric.closedBall y R,
      ContDiffAt ℝ 4 (Function.uncurry w) p)
    (harea : ∀ t ∈ Set.Icc t₀ (t₀ + T), ∀ x ∈ Metric.closedBall y R,
      graphAreaElement (w t) x ≤ V) :
    ContinuousOn (Function.uncurry (eckerHuiskenPhi w y t₀ R T V))
      (Set.Icc t₀ (t₀ + T) ×ˢ Metric.closedBall y R) := by
  have hV_pos : 0 < V := by linarith
  let k : ℝ := (2 * V ^ 2)⁻¹
  refine ContinuousOn.mul ?_ ?_
  · have hη_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (1 - ‖p.2 - y‖ ^ 2 / R ^ 2) ^ 2 * ((p.1 - t₀) / T)) := by
      refine Continuous.mul (Continuous.pow (continuous_const.sub ?_) 2) ?_
      · exact ((continuous_snd.sub continuous_const).norm.pow 2).div_const (R ^ 2)
      · exact (continuous_fst.sub continuous_const).div_const T
    exact hη_c.continuousOn
  · intro p hp
    have hw4 := hw_cd4 p hp
    have hA_c : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        graphSecondFFNormSq (w q.1) q.2) p :=
      (contDiffAt_graphSecondFFNormSq_joint hw4).continuousAt
    have hv2_c : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        graphAreaElement (w q.1) q.2 ^ 2) p :=
      (contDiffAt_graphAreaElement_sq_joint hw4).continuousAt
    have hD_pos : 0 < 1 - k * graphAreaElement (w p.1) p.2 ^ 2 := by
      have hv := harea p.1 hp.1 p.2 hp.2
      have h1 : graphAreaElement (w p.1) p.2 ^ 2 ≤ V ^ 2 :=
        pow_le_pow_left₀ (graphAreaElement_pos (w p.1) p.2).le hv 2
      have h2 : k * V ^ 2 = 1 / 2 := by dsimp [k]; field_simp
      have hk_nn : 0 ≤ k := by dsimp [k]; positivity
      have h3 : k * graphAreaElement (w p.1) p.2 ^ 2 ≤ k * V ^ 2 :=
        mul_le_mul_of_nonneg_left h1 hk_nn
      linarith
    have hh_c : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        graphAreaElement (w q.1) q.2 ^ 2 / (1 - k * graphAreaElement (w q.1) q.2 ^ 2)) p :=
      hv2_c.div (continuousAt_const.sub (continuousAt_const.mul hv2_c)) hD_pos.ne'
    exact (hh_c.mul hA_c).continuousWithinAt

private lemma eckerHuisken_max_pt_bound {n : ℕ}
    (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (y x₁ : EuclideanSpace ℝ (Fin n)) (t₀ t₁ R T V : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hV : 1 ≤ V)
    (ht₁_mem : t₁ ∈ Set.Icc t₀ (t₀ + T))
    (hx₁_mem : x₁ ∈ Metric.closedBall y R)
    (hw4 : ContDiffAt ℝ 4 (Function.uncurry w) (t₁, x₁))
    (harea_at : graphAreaElement (w t₁) x₁ ≤ V)
    (hpde_on : ∀ t ∈ Set.Icc t₀ (t₀ + T), ∀ x ∈ Metric.closedBall y R,
      deriv (fun s ↦ w s x) t = graphAreaElement (w t) x * graphMeanCurvature (w t) x)
    (hmax : IsMaxOn (Function.uncurry (eckerHuiskenPhi w y t₀ R T V))
      (Set.Icc t₀ (t₀ + T) ×ˢ Metric.closedBall y R) (t₁, x₁)) :
    eckerHuiskenPhi w y t₀ R T V t₁ x₁ ≤ (4 * (n : ℝ) + 48) * (R⁻¹ ^ 2 + T⁻¹) * V ^ 4 := by
  let k : ℝ := (2 * V ^ 2)⁻¹
  let h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s x ↦ graphAreaElement (w s) x ^ 2 / (1 - k * graphAreaElement (w s) x ^ 2)
  let g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ h s x * graphSecondFFNormSq (w s) x
  let η : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s x ↦ (1 - ‖x - y‖ ^ 2 / R ^ 2) ^ 2 * ((s - t₀) / T)
  let Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ η s x * g s x
  have hΦ_eq : eckerHuiskenPhi w y t₀ R T V = Φ := rfl
  rw [hΦ_eq] at hmax ⊢
  have hV_pos : 0 < V := by linarith
  have hk_pos : 0 < k := by positivity
  by_cases hpos : Φ t₁ x₁ ≤ 0
  · exact hpos.trans (by positivity)
  push Not at hpos
  have hA_nn : 0 ≤ graphSecondFFNormSq (w t₁) x₁ :=
    graphSecondFFNormSq_nonneg ((contDiffAt_time_slice'' hw4).of_le (by norm_num))
  have hη_ge0 : 0 ≤ η t₁ x₁ := by
    have : 0 ≤ (t₁ - t₀) / T := div_nonneg (by linarith [ht₁_mem.1]) hT.le
    exact mul_nonneg (sq_nonneg _) this
  have hD_pos : 0 < 1 - k * graphAreaElement (w t₁) x₁ ^ 2 := by
    have hv2_le : graphAreaElement (w t₁) x₁ ^ 2 ≤ V ^ 2 := by
      nlinarith [graphAreaElement_pos (w t₁) x₁]
    have : k * V ^ 2 = 1 / 2 := by dsimp [k]; field_simp
    nlinarith
  have hh_ge1 : 1 ≤ h t₁ x₁ := by
    have hv_ge := one_le_graphAreaElement (w t₁) x₁
    have hD_le1 : 1 - k * graphAreaElement (w t₁) x₁ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (graphAreaElement (w t₁) x₁)]
    rw [show h t₁ x₁ = graphAreaElement (w t₁) x₁ ^ 2 /
      (1 - k * graphAreaElement (w t₁) x₁ ^ 2) from rfl, one_le_div hD_pos]
    nlinarith
  have hg_ge0 : 0 ≤ g t₁ x₁ := mul_nonneg (by linarith) hA_nn
  have hη_pos : 0 < η t₁ x₁ := by
    by_contra hle; push Not at hle
    have h0 : η t₁ x₁ = 0 := le_antisymm hle hη_ge0
    have : Φ t₁ x₁ = 0 := by simp [Φ, h0]
    linarith
  have hg_pos : 0 < g t₁ x₁ := by
    by_contra hle; push Not at hle
    have h0 : g t₁ x₁ = 0 := le_antisymm hle hg_ge0
    have : Φ t₁ x₁ = 0 := by simp [Φ, h0]
    linarith
  have hA_pos : 0 < graphSecondFFNormSq (w t₁) x₁ := by
    by_contra hle; push Not at hle
    have h0 : graphSecondFFNormSq (w t₁) x₁ = 0 := le_antisymm hle hA_nn
    have : g t₁ x₁ = 0 := by simp [g, h0]
    linarith
  have ht₁_gt : t₀ < t₁ := by
    by_contra hle; push Not at hle
    have heq : t₁ = t₀ := le_antisymm hle ht₁_mem.1
    have : η t₁ x₁ = 0 := by simp [η, heq]
    linarith
  have hx₁_ball : x₁ ∈ Metric.ball y R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hle : ‖x₁ - y‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx₁_mem
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have : η t₁ x₁ = 0 := by simp [η, heq, hR.ne']
    linarith
  -- Regularity at `(t₁, x₁)`.
  have hη_joint : ContDiffAt ℝ 2 (Function.uncurry η) (t₁, x₁) :=
    contDiffAt_eckerHuisken_cutoff y x₁ t₀ t₁ R T
  have hh_joint : ContDiffAt ℝ 2 (Function.uncurry h) (t₁, x₁) := by
    have hf_joint : ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        graphAreaElement (w p.1) p.2 ^ 2) (t₁, x₁) :=
      (contDiffAt_graphAreaElement_sq_joint hw4).of_le (by norm_num)
    exact hf_joint.div (contDiffAt_const.sub (contDiffAt_const.mul hf_joint)) hD_pos.ne'
  have hg_joint : ContDiffAt ℝ 2 (Function.uncurry g) (t₁, x₁) :=
    hh_joint.mul (contDiffAt_graphSecondFFNormSq_joint hw4)
  have hηt : DifferentiableAt ℝ (fun s ↦ η s x₁) t₁ :=
    (contDiffAt_space_slice'' hη_joint).differentiableAt (by norm_num)
  have hηx : ContDiffAt ℝ 2 (η t₁) x₁ := contDiffAt_time_slice'' hη_joint
  have hgt : DifferentiableAt ℝ (fun s ↦ g s x₁) t₁ :=
    (contDiffAt_space_slice'' hg_joint).differentiableAt (by norm_num)
  have hgx : ContDiffAt ℝ 2 (g t₁) x₁ := contDiffAt_time_slice'' hg_joint
  have hΦt : DifferentiableAt ℝ (fun s ↦ Φ s x₁) t₁ := hηt.mul hgt
  have hΦx : ContDiffAt ℝ 2 (Φ t₁) x₁ := hηx.mul hgx
  -- Maximum principle at `(t₁, x₁)`.
  obtain ⟨hgradΦ0, hLΦ_nn⟩ :=
    graphicalParabolicOp_nonneg_of_isMaxOn w Φ ht₁_gt ht₁_mem.2 hx₁_ball hΦt hΦx hmax
  have hgrad_g_eq : ∇ (g t₁) x₁ = (-(g t₁ x₁ / η t₁ x₁)) • ∇ (η t₁) x₁ := by
    have hprod : ∇ (Φ t₁) x₁ = η t₁ x₁ • ∇ (g t₁) x₁ + g t₁ x₁ • ∇ (η t₁) x₁ := by
      ext i
      rw [gradient_euclidean_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, gradient_euclidean_apply, gradient_euclidean_apply]
      have hfd := (hηx.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
        (hgx.differentiableAt (by norm_num)).hasFDerivAt
      rw [show Φ t₁ = fun x ↦ η t₁ x * g t₁ x from rfl, hfd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hgradΦ0] at hprod
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hprod
    simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [hη_pos.ne']
    linarith
  have hpde_nhds : ∀ᶠ x in 𝓝 x₁,
      deriv (fun s ↦ w s x) t₁ =
        graphAreaElement (w t₁) x * graphMeanCurvature (w t₁) x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx₁_ball] with x hx
    exact hpde_on t₁ ht₁_mem x (Metric.ball_subset_closedBall hx)
  have hLg_le := eckerHuisken_g_parabolic_le hV harea_at hw4 hpde_nhds hA_pos
  have hLΦ_mul : graphicalParabolicOp w Φ t₁ x₁ =
      g t₁ x₁ * graphicalParabolicOp w η t₁ x₁ +
        η t₁ x₁ * graphicalParabolicOp w g t₁ x₁ -
        2 * invMetricBilin (∇ (w t₁) x₁) (∇ (η t₁) x₁) (∇ (g t₁) x₁) := by
    simpa [Φ, invMetricBilin] using graphicalParabolicOp_mul w η g hηt hgt hηx hgx
  have hcross_ηg :
      -2 * invMetricBilin (∇ (w t₁) x₁) (∇ (η t₁) x₁) (∇ (g t₁) x₁) =
        2 * (g t₁ x₁ / η t₁ x₁) *
          invMetricGradNormSq (∇ (w t₁) x₁) (∇ (η t₁) x₁) := by
    rw [hgrad_g_eq, invMetricBilin_smul_right, invMetricBilin_self]; ring
  have hcross_hg :
      -(η t₁ x₁ * ((h t₁ x₁)⁻¹ *
          invMetricBilin (∇ (w t₁) x₁) (∇ (h t₁) x₁) (∇ (g t₁) x₁))) =
        (g t₁ x₁ / h t₁ x₁) *
          invMetricBilin (∇ (w t₁) x₁) (∇ (h t₁) x₁) (∇ (η t₁) x₁) := by
    rw [hgrad_g_eq, invMetricBilin_smul_right]
    field_simp [hη_pos.ne', (show h t₁ x₁ ≠ 0 by linarith)]
  have hyoung_hη :
      (g t₁ x₁ / h t₁ x₁) *
          invMetricBilin (∇ (w t₁) x₁) (∇ (h t₁) x₁) (∇ (η t₁) x₁) ≤
        η t₁ x₁ * ((k / 2) * g t₁ x₁ *
          invMetricGradNormSq (∇ (w t₁) x₁) (∇ (h t₁) x₁) / (h t₁ x₁) ^ 2) +
        (g t₁ x₁ / (2 * k * η t₁ x₁)) *
          invMetricGradNormSq (∇ (w t₁) x₁) (∇ (η t₁) x₁) := by
    have hα_pos : 0 < k * η t₁ x₁ / h t₁ x₁ := by positivity
    have hy := invMetricBilin_young (∇ (w t₁) x₁) (∇ (h t₁) x₁) (∇ (η t₁) x₁) hα_pos
    have hm := mul_le_mul_of_nonneg_left hy (show 0 ≤ g t₁ x₁ / (2 * h t₁ x₁) by positivity)
    calc (g t₁ x₁ / h t₁ x₁) *
            invMetricBilin (∇ (w t₁) x₁) (∇ (h t₁) x₁) (∇ (η t₁) x₁)
        = (g t₁ x₁ / (2 * h t₁ x₁)) *
            (2 * invMetricBilin (∇ (w t₁) x₁) (∇ (h t₁) x₁) (∇ (η t₁) x₁)) := by ring
      _ ≤ (g t₁ x₁ / (2 * h t₁ x₁)) *
            ((k * η t₁ x₁ / h t₁ x₁) *
              invMetricGradNormSq (∇ (w t₁) x₁) (∇ (h t₁) x₁) +
              (k * η t₁ x₁ / h t₁ x₁)⁻¹ *
              invMetricGradNormSq (∇ (w t₁) x₁) (∇ (η t₁) x₁)) := hm
      _ = η t₁ x₁ * ((k / 2) * g t₁ x₁ *
            invMetricGradNormSq (∇ (w t₁) x₁) (∇ (h t₁) x₁) / (h t₁ x₁) ^ 2) +
          (g t₁ x₁ / (2 * k * η t₁ x₁)) *
            invMetricGradNormSq (∇ (w t₁) x₁) (∇ (η t₁) x₁) := by
          field_simp [hη_pos.ne', hk_pos.ne', (show h t₁ x₁ ≠ 0 by linarith)]
  have hmaster : 2 * k * (η t₁ x₁ * g t₁ x₁) ≤
      graphicalParabolicOp w η t₁ x₁ +
        (2 + (2 * k)⁻¹) *
          (invMetricGradNormSq (∇ (w t₁) x₁) (∇ (η t₁) x₁) / η t₁ x₁) := by
    have h1 : 0 ≤ g t₁ x₁ * graphicalParabolicOp w η t₁ x₁ +
        η t₁ x₁ * (-2 * k * g t₁ x₁ ^ 2 -
          (h t₁ x₁)⁻¹ * invMetricBilin (∇ (w t₁) x₁) (∇ (h t₁) x₁) (∇ (g t₁) x₁) -
          (k / 2) * g t₁ x₁ *
            invMetricGradNormSq (∇ (w t₁) x₁) (∇ (h t₁) x₁) / (h t₁ x₁) ^ 2) +
        2 * (g t₁ x₁ / η t₁ x₁) *
          invMetricGradNormSq (∇ (w t₁) x₁) (∇ (η t₁) x₁) := by
      have := mul_le_mul_of_nonneg_left hLg_le hη_pos.le
      linarith
    have h2 : 2 * k * η t₁ x₁ * g t₁ x₁ ^ 2 ≤
        g t₁ x₁ * graphicalParabolicOp w η t₁ x₁ +
          (2 * (g t₁ x₁ / η t₁ x₁) + g t₁ x₁ / (2 * k * η t₁ x₁)) *
            invMetricGradNormSq (∇ (w t₁) x₁) (∇ (η t₁) x₁) := by
      linarith [hcross_hg, hyoung_hη]
    have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hg_pos.le)
    have hlhs : (g t₁ x₁)⁻¹ * (2 * k * η t₁ x₁ * g t₁ x₁ ^ 2) =
        2 * k * (η t₁ x₁ * g t₁ x₁) := by
      field_simp [hg_pos.ne']
    have hrhs : (g t₁ x₁)⁻¹ *
        (g t₁ x₁ * graphicalParabolicOp w η t₁ x₁ +
          (2 * (g t₁ x₁ / η t₁ x₁) + g t₁ x₁ / (2 * k * η t₁ x₁)) *
            invMetricGradNormSq (∇ (w t₁) x₁) (∇ (η t₁) x₁)) =
        graphicalParabolicOp w η t₁ x₁ +
          (2 + (2 * k)⁻¹) *
            (invMetricGradNormSq (∇ (w t₁) x₁) (∇ (η t₁) x₁) / η t₁ x₁) := by
      field_simp [hη_pos.ne', hg_pos.ne', hk_pos.ne']
    linarith
  obtain ⟨hgradη_bound, hLη_bound⟩ :=
    eckerHuisken_cutoff_bounds w y x₁ t₀ t₁ R T hR hT ht₁_mem hx₁_mem hη_pos hηx
  exact eckerHuisken_combine_bounds n hR hT hV hmaster hgradη_bound hLη_bound

/-- **Ecker–Huisken Interior Curvature Estimate for Graphical Mean Curvature Flow**
(Ecker & Huisken 1991, *Invent. Math.* 105(3), 547–569, Theorem 3.1 / Corollary 3.2(ii)):
for every dimension `n`, any smooth solution `w` of graphical mean curvature flow on
`[t₀, t₀ + T] × closedBall y R` (`R > 0`, `T > 0`) whose area element satisfies `v_w ≤ V`
(`1 ≤ V`) obeys `|A_{w(t₀ + T)}(z)|² ≤ (8 n + 98) (R⁻² + T⁻¹) V⁴` for every
`z ∈ closedBall y (R / 2)`. -/
theorem eckerHuisken_curvature_estimate (n : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) (t₀ R T V : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hV : 1 ≤ V)
    (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : IsGraphicalMCFOn (Set.Icc t₀ (t₀ + T)) (Metric.closedBall y R) w)
    (harea : ∀ t ∈ Set.Icc t₀ (t₀ + T), ∀ x ∈ Metric.closedBall y R,
      graphAreaElement (w t) x ≤ V) :
    ∀ z ∈ Metric.closedBall y (R / 2),
      graphSecondFFNormSq (w (t₀ + T)) z ≤
        (8 * (n : ℝ) + 98) * (R⁻¹ ^ 2 + T⁻¹) * V ^ 4 := by
  obtain ⟨⟨I', U', hI'_open, hU'_open, hI'_sub, hU'_sub, hcd⟩, hpde_on⟩ :=
    isGraphicalMCFOn_iff.mp hw
  let Q : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    Set.Icc t₀ (t₀ + T) ×ˢ Metric.closedBall y R
  have hw_cd4 (p : ℝ × EuclideanSpace ℝ (Fin n)) (hp : p ∈ Q) :
      ContDiffAt ℝ 4 (Function.uncurry w) p :=
    (hcd.contDiffAt ((hI'_open.prod hU'_open).mem_nhds ⟨hI'_sub hp.1, hU'_sub hp.2⟩)).of_le
      (by simp)
  have hQ_compact : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall y R)
  have hQ_ne : Q.Nonempty :=
    ⟨(t₀ + T, y), ⟨by linarith, le_rfl⟩, Metric.mem_closedBall_self hR.le⟩
  have hΦ_cont := continuousOn_eckerHuiskenPhi w y t₀ R T V hV hw_cd4 harea
  obtain ⟨⟨t₁, x₁⟩, hmem₁, hmax⟩ := hQ_compact.exists_isMaxOn hQ_ne hΦ_cont
  have hΦ_bound :
      eckerHuiskenPhi w y t₀ R T V t₁ x₁ ≤ (4 * (n : ℝ) + 48) * (R⁻¹ ^ 2 + T⁻¹) * V ^ 4 :=
    eckerHuisken_max_pt_bound w y x₁ t₀ t₁ R T V hR hT hV hmem₁.1 hmem₁.2
      (hw_cd4 (t₁, x₁) hmem₁) (harea t₁ hmem₁.1 x₁ hmem₁.2) hpde_on hmax
  intro z hz
  have hz_norm : ‖z - y‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hz_ballR : z ∈ Metric.closedBall y R := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  have hmem_z : (t₀ + T, z) ∈ Q := ⟨⟨by linarith, le_rfl⟩, hz_ballR⟩
  have hΦ_z_le := hmax hmem_z
  change eckerHuiskenPhi w y t₀ R T V (t₀ + T) z ≤ eckerHuiskenPhi w y t₀ R T V t₁ x₁ at hΦ_z_le
  have hη_z : (1 / 2 : ℝ) ≤ (1 - ‖z - y‖ ^ 2 / R ^ 2) ^ 2 * (((t₀ + T) - t₀) / T) := by
    have hτ : ((t₀ + T) - t₀) / T = 1 := by rw [add_sub_cancel_left, div_self hT.ne']
    have hdiv : ‖z - y‖ ^ 2 / R ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hR) (by norm_num : (0 : ℝ) < 4)]
      have hsq : ‖z - y‖ ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_norm 2
      linarith
    have hs : (3 / 4 : ℝ) ≤ 1 - ‖z - y‖ ^ 2 / R ^ 2 := by linarith
    rw [hτ, mul_one]
    have hsq : (3 / 4 : ℝ) ^ 2 ≤ (1 - ‖z - y‖ ^ 2 / R ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hs 2
    linarith
  have hh_z : 1 ≤ graphAreaElement (w (t₀ + T)) z ^ 2 /
      (1 - (2 * V ^ 2)⁻¹ * graphAreaElement (w (t₀ + T)) z ^ 2) := by
    have hv_ge := one_le_graphAreaElement (w (t₀ + T)) z
    have hv_le := harea (t₀ + T) ⟨by linarith, le_rfl⟩ z hz_ballR
    have hv2_ge : 1 ≤ graphAreaElement (w (t₀ + T)) z ^ 2 := by
      simpa using pow_le_pow_left₀ zero_le_one hv_ge 2
    have hv2_le : graphAreaElement (w (t₀ + T)) z ^ 2 ≤ V ^ 2 :=
      pow_le_pow_left₀ (graphAreaElement_pos (w (t₀ + T)) z).le hv_le 2
    have hk_nn : 0 ≤ (2 * V ^ 2)⁻¹ := by positivity
    have h2 : (2 * V ^ 2)⁻¹ * V ^ 2 = 1 / 2 := by field_simp
    have hD_pos : 0 < 1 - (2 * V ^ 2)⁻¹ * graphAreaElement (w (t₀ + T)) z ^ 2 := by
      have h3 : (2 * V ^ 2)⁻¹ * graphAreaElement (w (t₀ + T)) z ^ 2 ≤ (2 * V ^ 2)⁻¹ * V ^ 2 :=
        mul_le_mul_of_nonneg_left hv2_le hk_nn
      linarith
    have hD_le1 : 1 - (2 * V ^ 2)⁻¹ * graphAreaElement (w (t₀ + T)) z ^ 2 ≤ 1 := by
      have : 0 ≤ (2 * V ^ 2)⁻¹ * graphAreaElement (w (t₀ + T)) z ^ 2 :=
        mul_nonneg hk_nn (sq_nonneg _)
      linarith
    rw [one_le_div hD_pos]; linarith
  have hA_nn : 0 ≤ graphSecondFFNormSq (w (t₀ + T)) z :=
    graphSecondFFNormSq_nonneg ((contDiffAt_time_slice'' (hw_cd4 (t₀ + T, z) hmem_z)).of_le
      (by norm_num))
  have hhalf : (1 / 2 : ℝ) * graphSecondFFNormSq (w (t₀ + T)) z ≤
      eckerHuiskenPhi w y t₀ R T V (t₀ + T) z := by
    have hprod : (1 / 2 : ℝ) ≤ (1 - ‖z - y‖ ^ 2 / R ^ 2) ^ 2 * (((t₀ + T) - t₀) / T) *
        (graphAreaElement (w (t₀ + T)) z ^ 2 /
          (1 - (2 * V ^ 2)⁻¹ * graphAreaElement (w (t₀ + T)) z ^ 2)) :=
      hη_z.trans (le_mul_of_one_le_right (by linarith) hh_z)
    calc (1 / 2 : ℝ) * graphSecondFFNormSq (w (t₀ + T)) z
        ≤ _ * graphSecondFFNormSq (w (t₀ + T)) z := mul_le_mul_of_nonneg_right hprod hA_nn
      _ = eckerHuiskenPhi w y t₀ R T V (t₀ + T) z := by unfold eckerHuiskenPhi; ring
  have hfinal : graphSecondFFNormSq (w (t₀ + T)) z ≤
      (8 * (n : ℝ) + 96) * (R⁻¹ ^ 2 + T⁻¹) * V ^ 4 := by
    linarith [hhalf, hΦ_z_le, hΦ_bound]
  have hpad : 0 ≤ 2 * (R⁻¹ ^ 2 + T⁻¹) * V ^ 4 := by positivity
  linarith [hfinal, hpad]

end PaperLib.GeometricFlow
