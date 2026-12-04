/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.StochasticCompositional.EuclidProx
public import PaperLib.Optimization.StochasticCompositional.HuberPenalty
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.Algebra.Monoid

/-!
# Stochastic Compositional Optimization Problem Specification and Regularity

Deterministic regularity, measurability, differentiation-under-the-integral, and convexity theory
for constrained stochastic compositional optimization problems:
`\min_{x ∈ X} f (𝔼[g(x, ξ)]) + R(x)` subject to `q (𝔼[h(x, ξ)]) ≤ 0`.

## Main declarations

- `Optimization.CompositionalProblem`, `Optimization.meanMap`, `Optimization.compositionalF`,
  `Optimization.compositionalQ`, `Optimization.compositionalH`,
  `Optimization.huberCompositePenalty`, `Optimization.compositionalP`.
- Joint measurability, Fréchet differentiability, gradient norm bounds, Lipschitz gradient
  constants, and convexity lemmas for `meanMap`, `compositionalF`, `huberCompositePenalty`,
  `compositionalP`, `compositionalH`, and `compositionalQ`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace NNReal

namespace Optimization

/-- Constrained stochastic compositional optimization problem:
`\min_{x ∈ X} f (𝔼[g(x, ξ)]) + R(x)` subject to `q (𝔼[h(x, ξ)]) ≤ 0`, with one-sided Huber
constraint smoothing threshold `0 ≤ cHuber`. -/
structure CompositionalProblem (n m d J : ℕ) (Ξ : Type*) [MeasurableSpace Ξ] where
  /-- Probability law of the random shock `ξ`. -/
  probLaw : Measure Ξ
  [instProb : IsProbabilityMeasure probLaw]
  /-- Outer smooth objective map `f : ℝ^m → ℝ`. -/
  f : EuclideanSpace ℝ (Fin m) → ℝ
  /-- Outer smooth constraint map `q : ℝ^d → ℝ^J`. -/
  q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin J)
  /-- Inner stochastic objective map `g : ℝ^n × Ξ → ℝ^m`. -/
  g : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin m)
  /-- Inner stochastic constraint map `h : ℝ^n × Ξ → ℝ^d`. -/
  h : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin d)
  /-- Convex regularizer `R : ℝ^n → ℝ`. -/
  R : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonempty compact convex feasible domain `X ⊆ ℝ^n`. -/
  X : Set (EuclideanSpace ℝ (Fin n))
  /-- One-sided Huber penalty smoothing threshold `cHuber ≥ 0`. -/
  cHuber : ℝ
  /-- Uniform gradient norm bound `boundF ≥ 0` for `f`. -/
  boundF : ℝ
  /-- Lipschitz constant `lipF ≥ 0` for `∇f`. -/
  lipF : ℝ
  /-- Uniform Jacobian operator norm bound `boundQ ≥ 0` for `q`. -/
  boundQ : ℝ
  /-- Lipschitz constant `lipQ ≥ 0` for `Dq`. -/
  lipQ : ℝ
  /-- Uniform Jacobian operator norm bound `boundG ≥ 0` for `g(·, ξ)`. -/
  boundG : ℝ
  /-- Lipschitz constant `lipG ≥ 0` for `Dg(·, ξ)`. -/
  lipG : ℝ
  /-- Uniform Jacobian operator norm bound `boundH ≥ 0` for `h(·, ξ)`. -/
  boundH : ℝ
  /-- Lipschitz constant `lipH ≥ 0` for `Dh(·, ξ)`. -/
  lipH : ℝ
  /-- Second-moment upper bound `σ_g^2 ≥ 0` for `g(x, ξ)`. -/
  varG : ℝ
  /-- Second-moment upper bound `σ_h^2 ≥ 0` for `h(x, ξ)`. -/
  varH : ℝ
  hX_ne : X.Nonempty
  hX_compact : IsCompact X
  hX_convex : Convex ℝ X
  hf_diff : Differentiable ℝ f
  hB_f : 0 ≤ boundF
  hf_grad_bound : ∀ y, ‖fderiv ℝ f y‖ ≤ boundF
  hL_f : 0 ≤ lipF
  hf_grad_lip : ∀ y₁ y₂, ‖fderiv ℝ f y₁ - fderiv ℝ f y₂‖ ≤ lipF * ‖y₁ - y₂‖
  hq_diff : Differentiable ℝ q
  hB_q : 0 ≤ boundQ
  hq_grad_bound : ∀ z, ‖fderiv ℝ q z‖ ≤ boundQ
  hL_q : 0 ≤ lipQ
  hq_grad_lip : ∀ z₁ z₂, ‖fderiv ℝ q z₁ - fderiv ℝ q z₂‖ ≤ lipQ * ‖z₁ - z₂‖
  hg_meas : ∀ x, Measurable (g x)
  hg_diff : ∀ s, Differentiable ℝ (fun x ↦ g x s)
  hB_g : 0 ≤ boundG
  hg_grad_bound : ∀ x s, ‖fderiv ℝ (fun u ↦ g u s) x‖ ≤ boundG
  hL_g : 0 ≤ lipG
  hg_grad_lip : ∀ x₁ x₂ s,
    ‖fderiv ℝ (fun u ↦ g u s) x₁ - fderiv ℝ (fun u ↦ g u s) x₂‖ ≤ lipG * ‖x₁ - x₂‖
  hg_memLp : ∀ x, MemLp (g x) 2 probLaw
  hσ_gSq : 0 ≤ varG
  hg_second_moment : ∀ x, ∫ s, ‖g x s‖ ^ 2 ∂probLaw ≤ varG
  hh_meas : ∀ x, Measurable (h x)
  hh_diff : ∀ s, Differentiable ℝ (fun x ↦ h x s)
  hB_h : 0 ≤ boundH
  hh_grad_bound : ∀ x s, ‖fderiv ℝ (fun u ↦ h u s) x‖ ≤ boundH
  hL_h : 0 ≤ lipH
  hh_grad_lip : ∀ x₁ x₂ s,
    ‖fderiv ℝ (fun u ↦ h u s) x₁ - fderiv ℝ (fun u ↦ h u s) x₂‖ ≤ lipH * ‖x₁ - x₂‖
  hh_memLp : ∀ x, MemLp (h x) 2 probLaw
  hσ_hSq : 0 ≤ varH
  hh_second_moment : ∀ x, ∫ s, ‖h x s‖ ^ 2 ∂probLaw ≤ varH
  hcHuber_nonneg : 0 ≤ cHuber
  hcHuber_bound : ∀ x ∈ X, ∀ j : Fin J, (q (∫ s, h x s ∂probLaw)) j ≤ cHuber
  hR_convex : ConvexOn ℝ Set.univ R
  hF_convex : ConvexOn ℝ X (fun x ↦ f (∫ s, g x s ∂probLaw))
  hQ_convex : ∀ j : Fin J, ConvexOn ℝ X (fun x ↦ (q (∫ s, h x s ∂probLaw)) j)

attribute [instance] CompositionalProblem.instProb

/-- Expected inner map `x ↦ ∫ s, G x s ∂μ`. -/
noncomputable def meanMap {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  ∫ s, G x s ∂μ

/-- Definitional unfolding of `Optimization.meanMap`. -/
@[simp]
theorem meanMap_def {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    meanMap μ G x = ∫ s, G x s ∂μ := rfl

/-- Smooth outer compositional objective `F(x) = f (𝔼[g(x, ξ)])`. -/
noncomputable def compositionalF {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  prob.f (meanMap prob.probLaw prob.g x)

/-- Definitional unfolding of `Optimization.compositionalF`. -/
@[simp]
theorem compositionalF_def {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    compositionalF prob x = prob.f (meanMap prob.probLaw prob.g x) := rfl

/-- Compositional constraint map `Q(x) = q (𝔼[h(x, ξ)])`. -/
noncomputable def compositionalQ {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin J) :=
  prob.q (meanMap prob.probLaw prob.h x)

/-- Definitional unfolding of `Optimization.compositionalQ`. -/
@[simp]
theorem compositionalQ_def {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    compositionalQ prob x = prob.q (meanMap prob.probLaw prob.h x) := rfl

/-- Total objective `H(x) = F(x) + R(x)`. -/
noncomputable def compositionalH {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  compositionalF prob x + prob.R x

/-- Definitional unfolding of `Optimization.compositionalH`. -/
@[simp]
theorem compositionalH_def {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    compositionalH prob x = compositionalF prob x + prob.R x := rfl

/-- Composite one-sided Huber penalty `p(z) = sumOneSidedHuber cHuber (q z)`. -/
noncomputable def huberCompositePenalty {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sumOneSidedHuber prob.cHuber (prob.q z)

/-- Definitional unfolding of `Optimization.huberCompositePenalty`. -/
@[simp]
theorem huberCompositePenalty_def {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (z : EuclideanSpace ℝ (Fin d)) :
    huberCompositePenalty prob z = sumOneSidedHuber prob.cHuber (prob.q z) := rfl

/-- Expected composite constraint penalty `P(x) = p (𝔼[h(x, ξ)])`. -/
noncomputable def compositionalP {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  huberCompositePenalty prob (meanMap prob.probLaw prob.h x)

/-- Definitional unfolding of `Optimization.compositionalP`. -/
@[simp]
theorem compositionalP_def {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    compositionalP prob x = huberCompositePenalty prob (meanMap prob.probLaw prob.h x) := rfl

/-- Joint measurability of a Carathéodory map `(x, s) ↦ G x s` that is measurable in `s` and
differentiable in `x`. -/
theorem measurable_uncurry_innerMap {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k)}
    (hG_meas : ∀ x, Measurable (G x)) (hG_diff : ∀ s, Differentiable ℝ (fun u ↦ G u s)) :
    Measurable (Function.uncurry G) :=
  measurable_uncurry_of_continuous_of_measurable (fun s ↦ (hG_diff s).continuous) hG_meas

/-- Joint measurability of the Fréchet derivative `(x, s) ↦ fderiv ℝ (fun u ↦ G u s) x` via
dyadic directional difference quotients and canonical basis reconstruction. -/
theorem measurable_uncurry_fderiv_innerMap {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k)}
    (hG_meas : ∀ x, Measurable (G x)) (hG_diff : ∀ s, Differentiable ℝ (fun u ↦ G u s))
    {L_G : ℝ} (hG_lip : ∀ x₁ x₂ s,
      ‖fderiv ℝ (fun u ↦ G u s) x₁ - fderiv ℝ (fun u ↦ G u s) x₂‖ ≤ L_G * ‖x₁ - x₂‖) :
    Measurable (Function.uncurry fun x s ↦ fderiv ℝ (fun u ↦ G u s) x) := by
  have h_apply : ∀ x, Measurable (fun s ↦ fderiv ℝ (fun u ↦ G u s) x) := by
    intro x
    have h_dir : ∀ i : Fin n,
        Measurable (fun s ↦ fderiv ℝ (fun u ↦ G u s) x (EuclideanSpace.single i (1 : ℝ))) := by
      intro i
      let e_i : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
      let approx : ℕ → Ξ → EuclideanSpace ℝ (Fin k) :=
        fun N s ↦ (2 : ℝ) ^ N • (G (x + (2 : ℝ) ^ (-(N : ℤ)) • e_i) s - G x s)
      have h_approx_meas : ∀ N, Measurable (approx N) := fun N ↦
        ((hG_meas (x + (2 : ℝ) ^ (-(N : ℤ)) • e_i)).sub (hG_meas x)).const_smul ((2 : ℝ) ^ N)
      refine measurable_of_tendsto_metrizable h_approx_meas (tendsto_pi_nhds.2 fun s ↦ ?_)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      set T := fderiv ℝ (fun u ↦ G u s) x
      let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) := fun u ↦ G u s - T u
      have hψ_diff : Differentiable ℝ ψ := (hG_diff s).sub T.differentiable
      have hψ_fderiv : ∀ u, fderiv ℝ ψ u = fderiv ℝ (fun v ↦ G v s) u - T := fun u ↦ by
        rw [fderiv_fun_sub (hG_diff s u) T.differentiableAt, ContinuousLinearMap.fderiv]
      have he_norm : ‖e_i‖ ≤ 1 := by
        rw [PiLp.norm_single]
        norm_num
      have hbound : ∀ N : ℕ, ‖approx N s - T e_i‖ ≤ max L_G 0 * ((1 / 2 : ℝ) ^ N) := fun N ↦ by
        set rN : ℝ := (2 : ℝ) ^ (-(N : ℤ))
        have hrN_pos : 0 < rN := by positivity
        have hrN_inv : rN⁻¹ = (2 : ℝ) ^ N := by simp [rN, zpow_neg, zpow_natCast]
        have hseg : ∀ u ∈ segment ℝ x (x + rN • e_i),
            ‖fderiv ℝ ψ u‖ ≤ max L_G 0 * rN := fun u hu ↦ by
          rw [segment_eq_image] at hu
          obtain ⟨t, ht, rfl⟩ := hu
          dsimp only
          have hu_eq : (1 - t) • x + t • (x + rN • e_i) = x + (t * rN) • e_i := by module
          rw [hu_eq, hψ_fderiv]
          have h1 := (hG_lip (x + (t * rN) • e_i) x s).trans
            (mul_le_mul_of_nonneg_right (le_max_left L_G 0) (norm_nonneg _))
          have h2 : ‖(x + (t * rN) • e_i) - x‖ ≤ rN := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 hrN_pos.le)]
            have htr : t * rN ≤ rN := by nlinarith [ht.2, hrN_pos]
            exact (mul_le_mul_of_nonneg_left he_norm (mul_nonneg ht.1 hrN_pos.le)).trans
              (by simpa using htr)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (le_max_right L_G 0))
        have hmvt := (convex_segment x (x + rN • e_i)).norm_image_sub_le_of_norm_fderiv_le
          (fun u _ ↦ hψ_diff u) hseg
          (left_mem_segment ℝ x (x + rN • e_i)) (right_mem_segment ℝ x (x + rN • e_i))
        have hstep : ‖(x + rN • e_i) - x‖ ≤ rN := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrN_pos.le]
          simpa using mul_le_mul_of_nonneg_left he_norm hrN_pos.le
        have hlin : approx N s - T e_i = rN⁻¹ • (ψ (x + rN • e_i) - ψ x) := by
          have hTe : T (rN • e_i) = rN • T e_i := map_smul T rN e_i
          have h1 : ψ (x + rN • e_i) - ψ x =
              (G (x + rN • e_i) s - G x s) - rN • T e_i := by
            simp only [ψ, map_add, hTe]
            abel
          rw [h1, smul_sub, smul_smul, inv_mul_cancel₀ hrN_pos.ne', one_smul]
          simp [approx, rN]
        rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrN_pos.le)]
        have hmul := mul_le_mul_of_nonneg_left
          (hmvt.trans (mul_le_mul_of_nonneg_left hstep (by positivity)))
          (inv_nonneg.mpr hrN_pos.le)
        have hcancel : rN⁻¹ * (max L_G 0 * rN * rN) = max L_G 0 * ((1 / 2 : ℝ) ^ N) := by
          have hrN_eq : rN = (1 / 2 : ℝ) ^ N := by simp [rN, zpow_neg, zpow_natCast, one_div]
          rw [hrN_eq]
          field_simp
        exact hmul.trans_eq hcancel
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (max L_G 0)
    let term : Fin n → (Fin n → EuclideanSpace ℝ (Fin k)) →
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
      fun i M ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).smulRight (M i)
    let recons : (Fin n → EuclideanSpace ℝ (Fin k)) →
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
      fun M ↦ ∑ i : Fin n, term i M
    have hterm_cont : ∀ i : Fin n, Continuous (term i) := fun i ↦ by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ ↦ ?_).continuous
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hsub : term i y₁ - term i y₂ =
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).smulRight (y₁ i - y₂ i) := by
        ext v
        simp [term, smul_sub]
      rw [hsub]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (norm_le_pi_norm (y₁ - y₂) i) (PiLp.norm_apply_le v i)
        (abs_nonneg _) (norm_nonneg _)
    have hrecons_cont : Continuous recons := by
      have hgen : ∀ s : Finset (Fin n),
          Continuous (fun M : Fin n → EuclideanSpace ℝ (Fin k) ↦ ∑ i ∈ s, term i M) := by
        intro s
        induction s using Finset.induction with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have hadd : Continuous (fun M : Fin n → EuclideanSpace ℝ (Fin k) ↦
              term a M + ∑ i ∈ s, term i M) := (hterm_cont a).add ih
          simpa only [Finset.sum_insert ha] using hadd
      exact hgen Finset.univ
    have heq_recons :
        (fun s ↦ fderiv ℝ (fun u ↦ G u s) x) =
          recons ∘ (fun s ↦ fun i : Fin n ↦
            fderiv ℝ (fun u ↦ G u s) x (EuclideanSpace.single i (1 : ℝ))) := by
      funext s
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [Function.comp_apply, recons, term, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
      have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
        simpa only [PiLp.basisFun_apply, PiLp.basisFun_repr] using
          ((PiLp.basisFun 2 ℝ (Fin n)).sum_repr v).symm
      nth_rw 1 [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
    rw [heq_recons]
    exact hrecons_cont.measurable.comp (measurable_pi_iff.2 h_dir)
  refine measurable_uncurry_of_continuous_of_measurable (fun s ↦ ?_) h_apply
  exact (LipschitzWith.of_dist_le_mul (K := ⟨max L_G 0, le_max_right _ _⟩) fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact (hG_lip x₁ x₂ s).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))).continuous

/-- Fréchet differentiability under the expectation `meanMap μ G`. -/
theorem hasFDerivAt_meanMap {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k)}
    (hG_meas : ∀ x, Measurable (G x)) (hG_diff : ∀ s, Differentiable ℝ (fun u ↦ G u s))
    {B_G L_G : ℝ} (_hB_G : 0 ≤ B_G)
    (hG_bound : ∀ x s, ‖fderiv ℝ (fun u ↦ G u s) x‖ ≤ B_G)
    (hG_lip : ∀ x₁ x₂ s,
      ‖fderiv ℝ (fun u ↦ G u s) x₁ - fderiv ℝ (fun u ↦ G u s) x₂‖ ≤ L_G * ‖x₁ - x₂‖)
    (hG_memLp : ∀ x, MemLp (G x) 2 μ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (meanMap μ G) (∫ s, fderiv ℝ (fun u ↦ G u s) x₀ ∂μ) x₀ := by
  have hfderiv_meas : Measurable (fun s ↦ fderiv ℝ (fun u ↦ G u s) x₀) :=
    (measurable_uncurry_fderiv_innerMap hG_meas hG_diff hG_lip).comp
      (measurable_const.prodMk measurable_id)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Eventually.of_forall fun x ↦ (hG_meas x).aestronglyMeasurable)
    ((hG_memLp x₀).integrable one_le_two)
    hfderiv_meas.aestronglyMeasurable
    (Eventually.of_forall fun s x _ ↦ hG_bound x s)
    (integrable_const B_G)
    (Eventually.of_forall fun s x _ ↦ (hG_diff s x).hasFDerivAt)

/-- Uniform operator-norm bound `‖fderiv ℝ (meanMap μ G) x‖ ≤ B_G`. -/
theorem norm_fderiv_meanMap_le {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k)}
    (hG_meas : ∀ x, Measurable (G x)) (hG_diff : ∀ s, Differentiable ℝ (fun u ↦ G u s))
    {B_G L_G : ℝ} (hB_G : 0 ≤ B_G)
    (hG_bound : ∀ x s, ‖fderiv ℝ (fun u ↦ G u s) x‖ ≤ B_G)
    (hG_lip : ∀ x₁ x₂ s,
      ‖fderiv ℝ (fun u ↦ G u s) x₁ - fderiv ℝ (fun u ↦ G u s) x₂‖ ≤ L_G * ‖x₁ - x₂‖)
    (hG_memLp : ∀ x, MemLp (G x) 2 μ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (meanMap μ G) x‖ ≤ B_G := by
  rw [(hasFDerivAt_meanMap μ hG_meas hG_diff hB_G hG_bound hG_lip hG_memLp x).fderiv]
  calc
    ‖∫ s, fderiv ℝ (fun u ↦ G u s) x ∂μ‖
        ≤ ∫ s, ‖fderiv ℝ (fun u ↦ G u s) x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _s, B_G ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const B_G) (Eventually.of_forall fun s ↦ hG_bound x s)
    _ = B_G := by simp

/-- Lipschitz Jacobian bound
`‖fderiv ℝ (meanMap μ G) x₁ - fderiv ℝ (meanMap μ G) x₂‖ ≤ L_G * ‖x₁ - x₂‖`. -/
theorem norm_sub_fderiv_meanMap_le {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k)}
    (hG_meas : ∀ x, Measurable (G x)) (hG_diff : ∀ s, Differentiable ℝ (fun u ↦ G u s))
    {B_G L_G : ℝ} (hB_G : 0 ≤ B_G)
    (hG_bound : ∀ x s, ‖fderiv ℝ (fun u ↦ G u s) x‖ ≤ B_G)
    (hG_lip : ∀ x₁ x₂ s,
      ‖fderiv ℝ (fun u ↦ G u s) x₁ - fderiv ℝ (fun u ↦ G u s) x₂‖ ≤ L_G * ‖x₁ - x₂‖)
    (hG_memLp : ∀ x, MemLp (G x) 2 μ) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (meanMap μ G) x₁ - fderiv ℝ (meanMap μ G) x₂‖ ≤ L_G * ‖x₁ - x₂‖ := by
  have hmeas_unc := measurable_uncurry_fderiv_innerMap hG_meas hG_diff hG_lip
  have hint : ∀ x, Integrable (fun s ↦ fderiv ℝ (fun u ↦ G u s) x) μ := fun x ↦
    Integrable.of_bound
      (hmeas_unc.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      B_G (Eventually.of_forall fun s ↦ hG_bound x s)
  rw [(hasFDerivAt_meanMap μ hG_meas hG_diff hB_G hG_bound hG_lip hG_memLp x₁).fderiv,
    (hasFDerivAt_meanMap μ hG_meas hG_diff hB_G hG_bound hG_lip hG_memLp x₂).fderiv,
    ← integral_sub (hint x₁) (hint x₂)]
  calc
    ‖∫ s, (fderiv ℝ (fun u ↦ G u s) x₁ - fderiv ℝ (fun u ↦ G u s) x₂) ∂μ‖
        ≤ ∫ s, ‖fderiv ℝ (fun u ↦ G u s) x₁ - fderiv ℝ (fun u ↦ G u s) x₂‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _s, L_G * ‖x₁ - x₂‖ ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun s ↦ hG_lip x₁ x₂ s)
    _ = L_G * ‖x₁ - x₂‖ := by simp

/-- Global `B_G`-Lipschitz continuity of `meanMap μ G`. -/
theorem norm_sub_meanMap_le {n k : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin k)}
    (hG_meas : ∀ x, Measurable (G x)) (hG_diff : ∀ s, Differentiable ℝ (fun u ↦ G u s))
    {B_G L_G : ℝ} (hB_G : 0 ≤ B_G)
    (hG_bound : ∀ x s, ‖fderiv ℝ (fun u ↦ G u s) x‖ ≤ B_G)
    (hG_lip : ∀ x₁ x₂ s,
      ‖fderiv ℝ (fun u ↦ G u s) x₁ - fderiv ℝ (fun u ↦ G u s) x₂‖ ≤ L_G * ‖x₁ - x₂‖)
    (hG_memLp : ∀ x, MemLp (G x) 2 μ) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ‖meanMap μ G x₁ - meanMap μ G x₂‖ ≤ B_G * ‖x₁ - x₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hasFDerivAt_meanMap μ hG_meas hG_diff hB_G hG_bound hG_lip
      hG_memLp x).differentiableAt)
    (fun x _ ↦ norm_fderiv_meanMap_le μ hG_meas hG_diff hB_G hG_bound hG_lip hG_memLp x)
    (Set.mem_univ x₂) (Set.mem_univ x₁)

/-- Differentiability of `huberCompositePenalty prob`. -/
theorem differentiable_huberCompositePenalty {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) :
    Differentiable ℝ (huberCompositePenalty prob) :=
  fun z ↦ (hasFDerivAt_sumOneSidedHuber prob.hcHuber_nonneg (prob.q z)).differentiableAt.comp z
    (prob.hq_diff z)

/-- Adjoint gradient formula for `huberCompositePenalty prob`. -/
theorem euclidGrad_huberCompositePenalty {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (z : EuclideanSpace ℝ (Fin d)) :
    euclidGrad (huberCompositePenalty prob) z =
      (fderiv ℝ prob.q z).adjoint (gradSumOneSidedHuber prob.cHuber (prob.q z)) := by
  have h1 : euclidGrad (sumOneSidedHuber prob.cHuber) (prob.q z) =
      gradSumOneSidedHuber prob.cHuber (prob.q z) := by
    rw [euclidGrad_def, (hasFDerivAt_sumOneSidedHuber prob.hcHuber_nonneg (prob.q z)).fderiv]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin J))).symm_apply_apply _
  rw [← h1]
  exact euclidGrad_comp (prob.hq_diff z)
    (hasFDerivAt_sumOneSidedHuber prob.hcHuber_nonneg (prob.q z)).differentiableAt

/-- Uniform gradient norm bound
`‖euclidGrad (huberCompositePenalty prob) z‖ ≤ boundQ * (√J * cHuber)`. -/
theorem norm_euclidGrad_huberCompositePenalty_le {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖euclidGrad (huberCompositePenalty prob) z‖ ≤
      prob.boundQ * (Real.sqrt J * prob.cHuber) := by
  rw [euclidGrad_huberCompositePenalty]
  have hadj : ‖(fderiv ℝ prob.q z).adjoint‖ ≤ prob.boundQ := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact prob.hq_grad_bound z
  have hgrad : ‖gradSumOneSidedHuber prob.cHuber (prob.q z)‖ ≤ Real.sqrt J * prob.cHuber := by
    calc
      ‖gradSumOneSidedHuber prob.cHuber (prob.q z)‖
          ≤ Real.sqrt ((J : ℝ) * prob.cHuber ^ 2) :=
            Real.le_sqrt_of_sq_le
              (norm_gradSumOneSidedHuber_sq_le prob.hcHuber_nonneg (prob.q z))
      _ = Real.sqrt J * prob.cHuber := by
            rw [Real.sqrt_mul (Nat.cast_nonneg J), Real.sqrt_sq prob.hcHuber_nonneg]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hadj hgrad (norm_nonneg _) prob.hB_q)

/-- Lipschitz gradient bound for `huberCompositePenalty prob`. -/
theorem norm_sub_euclidGrad_huberCompositePenalty_le {n m d J : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] (prob : CompositionalProblem n m d J Ξ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin d)) :
    ‖euclidGrad (huberCompositePenalty prob) z₁ - euclidGrad (huberCompositePenalty prob) z₂‖ ≤
      (prob.boundQ ^ 2 + prob.lipQ * (Real.sqrt J * prob.cHuber)) * ‖z₁ - z₂‖ := by
  rw [euclidGrad_huberCompositePenalty, euclidGrad_huberCompositePenalty]
  set g₁ := gradSumOneSidedHuber prob.cHuber (prob.q z₁)
  set g₂ := gradSumOneSidedHuber prob.cHuber (prob.q z₂)
  set A₁ := (fderiv ℝ prob.q z₁).adjoint
  set A₂ := (fderiv ℝ prob.q z₂).adjoint
  have hsplit : A₁ g₁ - A₂ g₂ = A₁ (g₁ - g₂) + (A₁ - A₂) g₂ := by
    rw [map_sub, sub_apply]
    abel
  have hq_lip : ‖prob.q z₁ - prob.q z₂‖ ≤ prob.boundQ * ‖z₁ - z₂‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ prob.hq_diff z)
      (fun z _ ↦ prob.hq_grad_bound z) (Set.mem_univ z₂) (Set.mem_univ z₁)
  have hg_lip : ‖g₁ - g₂‖ ≤ prob.boundQ * ‖z₁ - z₂‖ := by
    have h := (lipschitzWith_gradSumOneSidedHuber prob.hcHuber_nonneg).dist_le_mul
      (prob.q z₁) (prob.q z₂)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
    exact h.trans hq_lip
  have h1 : ‖A₁ (g₁ - g₂)‖ ≤ prob.boundQ ^ 2 * ‖z₁ - z₂‖ := by
    calc
      ‖A₁ (g₁ - g₂)‖ ≤ ‖A₁‖ * ‖g₁ - g₂‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ prob.boundQ * (prob.boundQ * ‖z₁ - z₂‖) := by
          refine mul_le_mul ?_ hg_lip (norm_nonneg _) prob.hB_q
          rw [ContinuousLinearMap.adjoint.norm_map]
          exact prob.hq_grad_bound z₁
      _ = prob.boundQ ^ 2 * ‖z₁ - z₂‖ := by ring
  have h2 : ‖(A₁ - A₂) g₂‖ ≤ prob.lipQ * (Real.sqrt J * prob.cHuber) * ‖z₁ - z₂‖ := by
    have hA : ‖A₁ - A₂‖ ≤ prob.lipQ * ‖z₁ - z₂‖ := by
      rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
      exact prob.hq_grad_lip z₁ z₂
    have hg₂ : ‖g₂‖ ≤ Real.sqrt J * prob.cHuber := by
      calc
        ‖g₂‖ ≤ Real.sqrt ((J : ℝ) * prob.cHuber ^ 2) :=
            Real.le_sqrt_of_sq_le
              (norm_gradSumOneSidedHuber_sq_le prob.hcHuber_nonneg (prob.q z₂))
        _ = Real.sqrt J * prob.cHuber := by
            rw [Real.sqrt_mul (Nat.cast_nonneg J), Real.sqrt_sq prob.hcHuber_nonneg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hA hg₂ (norm_nonneg _) (mul_nonneg prob.hL_q (norm_nonneg _))).trans_eq
        (by ring))
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Differentiability of `compositionalF prob`. -/
theorem differentiable_compositionalF {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) : Differentiable ℝ (compositionalF prob) :=
  fun x ↦ (prob.hf_diff _).comp x
    (hasFDerivAt_meanMap prob.probLaw prob.hg_meas prob.hg_diff prob.hB_g prob.hg_grad_bound
      prob.hg_grad_lip prob.hg_memLp x).differentiableAt

/-- Adjoint gradient formula for `compositionalF prob`. -/
theorem euclidGrad_compositionalF {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidGrad (compositionalF prob) x =
      (fderiv ℝ (meanMap prob.probLaw prob.g) x).adjoint
        (euclidGrad prob.f (meanMap prob.probLaw prob.g x)) :=
  euclidGrad_comp
    (hasFDerivAt_meanMap prob.probLaw prob.hg_meas prob.hg_diff prob.hB_g prob.hg_grad_bound
      prob.hg_grad_lip prob.hg_memLp x).differentiableAt
    (prob.hf_diff _)

/-- Uniform gradient norm bound `‖euclidGrad (compositionalF prob) x‖ ≤ boundG * boundF`. -/
theorem norm_euclidGrad_compositionalF_le {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖euclidGrad (compositionalF prob) x‖ ≤ prob.boundG * prob.boundF := by
  rw [euclidGrad_compositionalF]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) prob.hB_g)
  · rw [ContinuousLinearMap.adjoint.norm_map]
    exact norm_fderiv_meanMap_le prob.probLaw prob.hg_meas prob.hg_diff prob.hB_g
      prob.hg_grad_bound prob.hg_grad_lip prob.hg_memLp x
  · rw [norm_euclidGrad]
    exact prob.hf_grad_bound _

/-- Lipschitz gradient bound for `compositionalF prob`. -/
theorem norm_sub_euclidGrad_compositionalF_le {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ‖euclidGrad (compositionalF prob) x₁ - euclidGrad (compositionalF prob) x₂‖ ≤
      (prob.boundG ^ 2 * prob.lipF + prob.lipG * prob.boundF) * ‖x₁ - x₂‖ := by
  rw [euclidGrad_compositionalF, euclidGrad_compositionalF]
  set A₁ := (fderiv ℝ (meanMap prob.probLaw prob.g) x₁).adjoint
  set A₂ := (fderiv ℝ (meanMap prob.probLaw prob.g) x₂).adjoint
  set y₁ := meanMap prob.probLaw prob.g x₁
  set y₂ := meanMap prob.probLaw prob.g x₂
  have hsplit : A₁ (euclidGrad prob.f y₁) - A₂ (euclidGrad prob.f y₂) =
      A₁ (euclidGrad prob.f y₁ - euclidGrad prob.f y₂) +
        (A₁ - A₂) (euclidGrad prob.f y₂) := by
    rw [map_sub, sub_apply]
    abel
  have hy_lip : ‖y₁ - y₂‖ ≤ prob.boundG * ‖x₁ - x₂‖ :=
    norm_sub_meanMap_le prob.probLaw prob.hg_meas prob.hg_diff prob.hB_g
      prob.hg_grad_bound prob.hg_grad_lip prob.hg_memLp x₁ x₂
  have hf_lip :
      ‖euclidGrad prob.f y₁ - euclidGrad prob.f y₂‖ ≤ prob.lipF * (prob.boundG * ‖x₁ - x₂‖) := by
    rw [euclidGrad_def, euclidGrad_def, ← map_sub,
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.norm_map]
    exact (prob.hf_grad_lip y₁ y₂).trans (mul_le_mul_of_nonneg_left hy_lip prob.hL_f)
  have h1 : ‖A₁ (euclidGrad prob.f y₁ - euclidGrad prob.f y₂)‖ ≤
      prob.boundG ^ 2 * prob.lipF * ‖x₁ - x₂‖ := by
    calc
      ‖A₁ (euclidGrad prob.f y₁ - euclidGrad prob.f y₂)‖
          ≤ ‖A₁‖ * ‖euclidGrad prob.f y₁ - euclidGrad prob.f y₂‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ prob.boundG * (prob.lipF * (prob.boundG * ‖x₁ - x₂‖)) := by
          refine mul_le_mul ?_ hf_lip (norm_nonneg _) prob.hB_g
          rw [ContinuousLinearMap.adjoint.norm_map]
          exact norm_fderiv_meanMap_le prob.probLaw prob.hg_meas prob.hg_diff prob.hB_g
            prob.hg_grad_bound prob.hg_grad_lip prob.hg_memLp x₁
      _ = prob.boundG ^ 2 * prob.lipF * ‖x₁ - x₂‖ := by ring
  have h2 : ‖(A₁ - A₂) (euclidGrad prob.f y₂)‖ ≤ prob.lipG * prob.boundF * ‖x₁ - x₂‖ := by
    have hA : ‖A₁ - A₂‖ ≤ prob.lipG * ‖x₁ - x₂‖ := by
      rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
      exact norm_sub_fderiv_meanMap_le prob.probLaw prob.hg_meas prob.hg_diff prob.hB_g
        prob.hg_grad_bound prob.hg_grad_lip prob.hg_memLp x₁ x₂
    have hf₂ : ‖euclidGrad prob.f y₂‖ ≤ prob.boundF := by
      rw [norm_euclidGrad]
      exact prob.hf_grad_bound y₂
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hA hf₂ (norm_nonneg _) (mul_nonneg prob.hL_g (norm_nonneg _))).trans_eq
        (by ring))
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Differentiability of `compositionalP prob`. -/
theorem differentiable_compositionalP {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) : Differentiable ℝ (compositionalP prob) :=
  fun x ↦ (differentiable_huberCompositePenalty prob _).comp x
    (hasFDerivAt_meanMap prob.probLaw prob.hh_meas prob.hh_diff prob.hB_h prob.hh_grad_bound
      prob.hh_grad_lip prob.hh_memLp x).differentiableAt

/-- Adjoint gradient formula for `compositionalP prob`. -/
theorem euclidGrad_compositionalP {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidGrad (compositionalP prob) x =
      (fderiv ℝ (meanMap prob.probLaw prob.h) x).adjoint
        (euclidGrad (huberCompositePenalty prob) (meanMap prob.probLaw prob.h x)) :=
  euclidGrad_comp
    (hasFDerivAt_meanMap prob.probLaw prob.hh_meas prob.hh_diff prob.hB_h prob.hh_grad_bound
      prob.hh_grad_lip prob.hh_memLp x).differentiableAt
    (differentiable_huberCompositePenalty prob _)

/-- Uniform gradient norm bound for `compositionalP prob`. -/
theorem norm_euclidGrad_compositionalP_le {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖euclidGrad (compositionalP prob) x‖ ≤
      prob.boundH * (prob.boundQ * (Real.sqrt J * prob.cHuber)) := by
  rw [euclidGrad_compositionalP]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) prob.hB_h)
  · rw [ContinuousLinearMap.adjoint.norm_map]
    exact norm_fderiv_meanMap_le prob.probLaw prob.hh_meas prob.hh_diff prob.hB_h
      prob.hh_grad_bound prob.hh_grad_lip prob.hh_memLp x
  · exact norm_euclidGrad_huberCompositePenalty_le prob _

/-- Lipschitz gradient bound for `compositionalP prob`. -/
theorem norm_sub_euclidGrad_compositionalP_le {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ‖euclidGrad (compositionalP prob) x₁ - euclidGrad (compositionalP prob) x₂‖ ≤
      (prob.boundH ^ 2 * (prob.boundQ ^ 2 + prob.lipQ * (Real.sqrt J * prob.cHuber)) +
        prob.lipH * (prob.boundQ * (Real.sqrt J * prob.cHuber))) * ‖x₁ - x₂‖ := by
  rw [euclidGrad_compositionalP, euclidGrad_compositionalP]
  set L_p := prob.boundQ ^ 2 + prob.lipQ * (Real.sqrt J * prob.cHuber)
  set B_p := prob.boundQ * (Real.sqrt J * prob.cHuber)
  set A₁ := (fderiv ℝ (meanMap prob.probLaw prob.h) x₁).adjoint
  set A₂ := (fderiv ℝ (meanMap prob.probLaw prob.h) x₂).adjoint
  set z₁ := meanMap prob.probLaw prob.h x₁
  set z₂ := meanMap prob.probLaw prob.h x₂
  have hsplit : A₁ (euclidGrad (huberCompositePenalty prob) z₁) -
      A₂ (euclidGrad (huberCompositePenalty prob) z₂) =
      A₁ (euclidGrad (huberCompositePenalty prob) z₁ -
        euclidGrad (huberCompositePenalty prob) z₂) +
      (A₁ - A₂) (euclidGrad (huberCompositePenalty prob) z₂) := by
    rw [map_sub, sub_apply]
    abel
  have hL_p : 0 ≤ L_p :=
    add_nonneg (sq_nonneg _)
      (mul_nonneg prob.hL_q (mul_nonneg (Real.sqrt_nonneg _) prob.hcHuber_nonneg))
  have hz_lip : ‖z₁ - z₂‖ ≤ prob.boundH * ‖x₁ - x₂‖ :=
    norm_sub_meanMap_le prob.probLaw prob.hh_meas prob.hh_diff prob.hB_h
      prob.hh_grad_bound prob.hh_grad_lip prob.hh_memLp x₁ x₂
  have hp_lip : ‖euclidGrad (huberCompositePenalty prob) z₁ -
      euclidGrad (huberCompositePenalty prob) z₂‖ ≤ L_p * (prob.boundH * ‖x₁ - x₂‖) :=
    (norm_sub_euclidGrad_huberCompositePenalty_le prob z₁ z₂).trans
      (mul_le_mul_of_nonneg_left hz_lip hL_p)
  have h1 : ‖A₁ (euclidGrad (huberCompositePenalty prob) z₁ -
      euclidGrad (huberCompositePenalty prob) z₂)‖ ≤ prob.boundH ^ 2 * L_p * ‖x₁ - x₂‖ := by
    calc
      ‖A₁ (euclidGrad (huberCompositePenalty prob) z₁ -
          euclidGrad (huberCompositePenalty prob) z₂)‖
          ≤ ‖A₁‖ * ‖euclidGrad (huberCompositePenalty prob) z₁ -
              euclidGrad (huberCompositePenalty prob) z₂‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ prob.boundH * (L_p * (prob.boundH * ‖x₁ - x₂‖)) := by
          refine mul_le_mul ?_ hp_lip (norm_nonneg _) prob.hB_h
          rw [ContinuousLinearMap.adjoint.norm_map]
          exact norm_fderiv_meanMap_le prob.probLaw prob.hh_meas prob.hh_diff prob.hB_h
            prob.hh_grad_bound prob.hh_grad_lip prob.hh_memLp x₁
      _ = prob.boundH ^ 2 * L_p * ‖x₁ - x₂‖ := by ring
  have h2 : ‖(A₁ - A₂) (euclidGrad (huberCompositePenalty prob) z₂)‖ ≤
      prob.lipH * B_p * ‖x₁ - x₂‖ := by
    have hA : ‖A₁ - A₂‖ ≤ prob.lipH * ‖x₁ - x₂‖ := by
      rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
      exact norm_sub_fderiv_meanMap_le prob.probLaw prob.hh_meas prob.hh_diff prob.hB_h
        prob.hh_grad_bound prob.hh_grad_lip prob.hh_memLp x₁ x₂
    have hp₂ : ‖euclidGrad (huberCompositePenalty prob) z₂‖ ≤ B_p :=
      norm_euclidGrad_huberCompositePenalty_le prob z₂
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hA hp₂ (norm_nonneg _) (mul_nonneg prob.hL_h (norm_nonneg _))).trans_eq
        (by ring))
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Nonnegativity of `compositionalP prob`. -/
theorem compositionalP_nonneg {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ compositionalP prob x :=
  sumOneSidedHuber_nonneg prob.hcHuber_nonneg _

/-- Vanishing of `compositionalP prob x` on feasible points `Q(x) ≤ 0`. -/
theorem compositionalP_eq_zero_of_feasible {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ j : Fin J, (compositionalQ prob x) j ≤ 0) :
    compositionalP prob x = 0 := by
  simp only [compositionalP, huberCompositePenalty, sumOneSidedHuber_apply]
  exact Finset.sum_eq_zero fun j _ ↦ oneSidedHuber_of_nonpos (hx j)

/-- Convexity of `compositionalP prob` on `prob.X`. -/
theorem convexOn_compositionalP {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) : ConvexOn ℝ prob.X (compositionalP prob) := by
  refine ⟨prob.hX_convex, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  simp only [compositionalP, huberCompositePenalty, sumOneSidedHuber_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hQ_conv : (compositionalQ prob (a • x₁ + b • x₂)) j ≤
      a * (compositionalQ prob x₁) j + b * (compositionalQ prob x₂) j := by
    simpa only [compositionalQ, meanMap, smul_eq_mul] using
      (prob.hQ_convex j).2 hx₁ hx₂ ha hb hab
  have h1 := oneSidedHuber_mono prob.hcHuber_nonneg hQ_conv
  have h2 := (convexOn_oneSidedHuber prob.hcHuber_nonneg).2
    (Set.mem_univ ((compositionalQ prob x₁) j))
    (Set.mem_univ ((compositionalQ prob x₂) j)) ha hb hab
  simp only [smul_eq_mul] at h2
  exact h1.trans h2

/-- Convexity of `compositionalH prob = compositionalF prob + prob.R` on `prob.X`. -/
theorem convexOn_compositionalH {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) : ConvexOn ℝ prob.X (compositionalH prob) :=
  prob.hF_convex.add (prob.hR_convex.subset (Set.subset_univ _) prob.hX_convex)

end Optimization
