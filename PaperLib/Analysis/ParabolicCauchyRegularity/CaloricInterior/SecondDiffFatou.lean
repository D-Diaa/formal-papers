/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symmetric Second Differences, Fatou's Lemma, and Time Integration by Parts

Auxiliary analytical lemmas supporting the viscosity-to-distributional bridge for the heat equation:

* `TauCeti.PDE.SpaceTime` and `TauCeti.PDE.spaceTimeCLE`: the $L^2$ inner product space
  $\mathbb{R}^n \times \mathbb{R}$ (`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`) and its canonical
  continuous linear equivalence with the Cartesian product.
* `TauCeti.PDE.convex_secondDiff_nonneg`: nonnegativity of symmetric second differences of globally
  convex functions.
* `TauCeti.PDE.tendsto_secondDiff_of_isLittleO`: convergence of symmetric second difference
  quotients to $\langle A v, v \rangle$ at a second-order Alexandrov differentiability point.
* `TauCeti.PDE.integral_mul_alexandrov_le`: Fatou inequality
  $\int \psi(z)\,q(z)\,dz \le \int g(z)\,D^2\psi(z)(v, v)\,dz$ for convex $g$, nonnegative
  $\psi \in C_c^2$, and the a.e. limit $q$ of symmetric second difference quotients.
* `TauCeti.PDE.integral_mul_deriv_time_eq_neg`: time integration by parts against $C_c^2$ test
  functions for locally Lipschitz functions on space-time.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ContDiff ENNReal NNReal

namespace TauCeti.PDE

section SecondDiffFatou

variable {n : ℕ}

/-- The $L^2$ Euclidean space-time inner product space $\mathbb{R}^n \times \mathbb{R}$. -/
abbrev SpaceTime (n : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)

/-- Canonical continuous linear equivalence between `SpaceTime n` and
`EuclideanSpace ℝ (Fin n) × ℝ`. -/
abbrev spaceTimeCLE (n : ℕ) : SpaceTime n ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
  WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ

lemma norm_toLp_sq (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖(WithLp.toLp 2 (x, t) : SpaceTime n)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]

lemma inner_toLp (x y : EuclideanSpace ℝ (Fin n)) (t s : ℝ) :
    ⟪(WithLp.toLp 2 (x, t) : SpaceTime n), WithLp.toLp 2 (y, s)⟫_ℝ = ⟪x, y⟫_ℝ + t * s := by
  rw [WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

lemma toLp_sub_eq (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (t₁ t₂ : ℝ) :
    (WithLp.toLp 2 (x₁, t₁) : SpaceTime n) - WithLp.toLp 2 (x₂, t₂) =
      WithLp.toLp 2 (x₁ - x₂, t₁ - t₂) := by
  apply (spaceTimeCLE n).injective
  rfl

lemma toLp_smul_eq (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    c • (WithLp.toLp 2 (x, t) : SpaceTime n) = WithLp.toLp 2 (c • x, c * t) := by
  apply (spaceTimeCLE n).injective
  rfl

/-- For a convex function $g : E \to \mathbb{R}$ on all of $E$, every symmetric second difference
$g(z + h v) - 2 g(z) + g(z - h v)$ is nonnegative. -/
theorem convex_secondDiff_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ConvexOn ℝ univ g) (z v : E) (h : ℝ) :
    0 ≤ g (z + h • v) - 2 * g z + g (z - h • v) := by
  have hmid := hg.2 (mem_univ (z + h • v)) (mem_univ (z - h • v))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • (z + h • v) + (1 / 2 : ℝ) • (z - h • v) = z := by
    module
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hmid
  linarith

/-- If $g$ has a second-order Alexandrov expansion at $z$ with Hessian $A$, then the symmetric
second difference quotient $(g(z + h v) - 2 g(z) + g(z - h v)) / h^2$ converges to
$\langle A v, v\rangle$ along $h = (k + 1)^{-1}$. -/
theorem tendsto_secondDiff_of_isLittleO {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → ℝ} {z p : E} {A : E →L[ℝ] E}
    (hT : (fun z' ↦ g z' - g z - ⟪p, z' - z⟫_ℝ - ⟪A (z' - z), z' - z⟫_ℝ / 2) =o[𝓝 z]
      fun z' ↦ ‖z' - z‖ ^ 2) (v : E) :
    Tendsto (fun k : ℕ ↦
      let h : ℝ := ((k : ℝ) + 1)⁻¹
      (g (z + h • v) - 2 * g z + g (z - h • v)) / h ^ 2) atTop (𝓝 ⟪A v, v⟫_ℝ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_cases hv : v = 0
  · simp only [hv, smul_zero, add_zero, sub_zero, map_zero, inner_zero_left]
    exact .of_forall fun k ↦ by
      have : g z - 2 * g z + g z = 0 := by ring
      rw [this, zero_div, dist_self]
      exact hε
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hbound := hT.bound (show (0 : ℝ) < ε / (4 * ‖v‖ ^ 2) by positivity)
  have h0 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_pos : Tendsto (fun k : ℕ ↦ z + (((k : ℝ) + 1)⁻¹ : ℝ) • v) atTop (𝓝 z) := by
    simpa using tendsto_const_nhds.add (h0.smul_const v)
  have h_neg : Tendsto (fun k : ℕ ↦ z - (((k : ℝ) + 1)⁻¹ : ℝ) • v) atTop (𝓝 z) := by
    simpa using tendsto_const_nhds.sub (h0.smul_const v)
  filter_upwards [h_pos.eventually hbound, h_neg.eventually hbound] with k hk₁ hk₂
  set h : ℝ := ((k : ℝ) + 1)⁻¹
  have hh : 0 < h := by positivity
  simp only [Real.norm_eq_abs, add_sub_cancel_left, sub_sub_cancel_left, norm_neg,
    norm_smul, abs_of_pos hh, mul_pow, map_smul, map_neg, real_inner_smul_left,
    real_inner_smul_right, inner_neg_left, inner_neg_right, neg_neg,
    abs_of_nonneg (show 0 ≤ h ^ 2 * ‖v‖ ^ 2 by positivity)] at hk₁ hk₂
  have hcomb : |(g (z + h • v) - 2 * g z + g (z - h • v)) - h ^ 2 * ⟪A v, v⟫_ℝ| ≤
      (ε / (2 * ‖v‖ ^ 2)) * (h ^ 2 * ‖v‖ ^ 2) := by
    have halg : (g (z + h • v) - 2 * g z + g (z - h • v)) - h ^ 2 * ⟪A v, v⟫_ℝ =
        (g (z + h • v) - g z - h * ⟪p, v⟫_ℝ - h * (h * ⟪A v, v⟫_ℝ) / 2) +
          (g (z - h • v) - g z - -(h * ⟪p, v⟫_ℝ) - h * (h * ⟪A v, v⟫_ℝ) / 2) := by ring
    rw [halg]
    calc |(g (z + h • v) - g z - h * ⟪p, v⟫_ℝ - h * (h * ⟪A v, v⟫_ℝ) / 2) +
            (g (z - h • v) - g z - -(h * ⟪p, v⟫_ℝ) - h * (h * ⟪A v, v⟫_ℝ) / 2)|
        ≤ |g (z + h • v) - g z - h * ⟪p, v⟫_ℝ - h * (h * ⟪A v, v⟫_ℝ) / 2| +
            |g (z - h • v) - g z - -(h * ⟪p, v⟫_ℝ) - h * (h * ⟪A v, v⟫_ℝ) / 2| := abs_add_le _ _
      _ ≤ ε / (4 * ‖v‖ ^ 2) * (h ^ 2 * ‖v‖ ^ 2) + ε / (4 * ‖v‖ ^ 2) * (h ^ 2 * ‖v‖ ^ 2) :=
          add_le_add hk₁ hk₂
      _ = (ε / (2 * ‖v‖ ^ 2)) * (h ^ 2 * ‖v‖ ^ 2) := by ring
  have hdiv : |(g (z + h • v) - 2 * g z + g (z - h • v)) / h ^ 2 - ⟪A v, v⟫_ℝ| ≤ ε / 2 := by
    have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
    rw [show (g (z + h • v) - 2 * g z + g (z - h • v)) / h ^ 2 - ⟪A v, v⟫_ℝ =
        ((g (z + h • v) - 2 * g z + g (z - h • v)) - h ^ 2 * ⟪A v, v⟫_ℝ) / h ^ 2 by
          field_simp [hh2.ne'],
      abs_div, abs_of_pos hh2, div_le_iff₀ hh2]
    calc |(g (z + h • v) - 2 * g z + g (z - h • v)) - h ^ 2 * ⟪A v, v⟫_ℝ|
        ≤ (ε / (2 * ‖v‖ ^ 2)) * (h ^ 2 * ‖v‖ ^ 2) := hcomb
      _ = ε / 2 * h ^ 2 := by field_simp [hv_pos.ne']
  rw [Real.dist_eq]
  linarith

/-- Symmetric second difference quotient of a $C^2$ function converges to the second directional
derivative $D^2 \psi(z)(v, v)$. -/
private lemma secondDiff_tendsto_fderiv_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (v : E) (z : E) :
    Tendsto (fun k : ℕ ↦
      let h : ℝ := ((k : ℝ) + 1)⁻¹
      (ψ (z + h • v) - 2 * ψ z + ψ (z - h • v)) / h ^ 2)
      atTop (𝓝 (fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v)) := by
  set f : ℝ → ℝ := fun s ↦ ψ (z + s • v)
  have hf' : ∀ s : ℝ, HasDerivAt f (fderiv ℝ ψ (z + s • v) v) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ z + r • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add z
    exact ((hψ.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt s h1
  have hf'' : HasDerivAt (fun s : ℝ ↦ fderiv ℝ ψ (z + s • v) v)
      (fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v) 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ z + r • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hcd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ ψ y v) :=
      (hψ.fderiv_right (by norm_num)).clm_apply contDiff_const
    have h2 : HasFDerivAt (fun y ↦ fderiv ℝ ψ y v)
        (fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z) (z + (0 : ℝ) • v) := by
      simpa using (hcd.differentiable one_ne_zero z).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  set g : ℝ → ℝ := fun s ↦ f s + f (-s)
  have hg : ∀ s : ℝ, HasDerivAt g (fderiv ℝ ψ (z + s • v) v - fderiv ℝ ψ (z + (-s) • v) v) s :=
    fun s ↦ by
      have hneg : HasDerivAt (fun r : ℝ ↦ f (-r)) (-(fderiv ℝ ψ (z + (-s) • v) v)) s := by
        have h := (hf' (-s)).comp s (hasDerivAt_neg s)
        simpa [Function.comp_def, mul_neg_one] using h
      exact ((hf' s).add hneg).congr_deriv (by ring)
  have hg_cont :
      Continuous (fun s : ℝ ↦ fderiv ℝ ψ (z + s • v) v - fderiv ℝ ψ (z + (-s) • v) v) := by
    have h1 : Continuous (fun s : ℝ ↦ fderiv ℝ ψ (z + s • v) v) :=
      ((hψ.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply continuous_const
    have h2 : Continuous (fun s : ℝ ↦ fderiv ℝ ψ (z + (-s) • v) v) :=
      h1.comp continuous_neg
    exact h1.sub h2
  have hdiff_o : (fun s : ℝ ↦ (fderiv ℝ ψ (z + s • v) v - fderiv ℝ ψ (z + (-s) • v) v) -
      2 * (fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v) * s) =o[𝓝 (0 : ℝ)] (fun s : ℝ ↦ s) := by
    have hneg : HasDerivAt (fun s : ℝ ↦ fderiv ℝ ψ (z + (-s) • v) v)
        (-(fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v)) (0 : ℝ) := by
      have hf''0 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ ψ (z + s • v) v)
          (fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v) (-0 : ℝ) := by
        simpa only [neg_zero] using hf''
      have h := hf''0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simpa [Function.comp_def] using h
    have h1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ ψ (z + s • v) v - fderiv ℝ ψ (z + (-s) • v) v)
        (2 * fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v) (0 : ℝ) := by
      exact (hf''.sub hneg).congr_deriv (by ring)
    have ho := h1.isLittleO
    refine ho.congr' (.of_forall fun s ↦ ?_) (.of_forall fun s ↦ by simp)
    simp only [neg_zero, zero_smul, add_zero, sub_self, sub_zero, smul_eq_mul]
    ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.eventually_nhds_iff.mp
    (hdiff_o.bound (show (0 : ℝ) < ε / 2 by positivity))
  have h0 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [h0.eventually (Iio_mem_nhds hδ)] with k hk
  set h : ℝ := ((k : ℝ) + 1)⁻¹
  have hh : 0 < h := by positivity
  have hftc : g h - g 0 = ∫ s in (0 : ℝ)..h,
      (fderiv ℝ ψ (z + s • v) v - fderiv ℝ ψ (z + (-s) • v) v) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg s)
      (hg_cont.intervalIntegrable 0 h)).symm
  have h2int : ∫ s in (0 : ℝ)..h, 2 * fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v * s =
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v * h ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hsub_int : (g h - g 0) - fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v * h ^ 2 =
      ∫ s in (0 : ℝ)..h, ((fderiv ℝ ψ (z + s • v) v - fderiv ℝ ψ (z + (-s) • v) v) -
        2 * fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v * s) := by
    rw [hftc, ← h2int]
    exact (intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 h)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 h)).symm
  have herr : |(g h - g 0) - fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v * h ^ 2| ≤
      (ε / 4) * h ^ 2 := by
    rw [hsub_int, ← Real.norm_eq_abs]
    calc ‖∫ s in (0 : ℝ)..h, ((fderiv ℝ ψ (z + s • v) v - fderiv ℝ ψ (z + (-s) • v) v) -
            2 * fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v * s)‖
        ≤ ∫ s in (0 : ℝ)..h, (ε / 2) * s := by
          refine intervalIntegral.norm_integral_le_of_norm_le hh.le ?_
            ((continuous_const.mul continuous_id).intervalIntegrable 0 h)
          filter_upwards with s hs
          have hs_dist : dist s 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
            exact hs.2.trans_lt hk
          have hb := hδ_bound hs_dist
          simpa [Real.norm_eq_abs, abs_of_pos hs.1] using hb
      _ = (ε / 4) * h ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          ring
  have hfeq : ψ (z + h • v) - 2 * ψ z + ψ (z - h • v) = g h - g 0 := by
    have hsub : z - h • v = z + (-h) • v := by rw [neg_smul, sub_eq_add_neg]
    simp only [g, f, neg_zero, zero_smul, add_zero, hsub]
    ring
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  dsimp only
  rw [hfeq, Real.dist_eq, show (g h - g 0) / h ^ 2 - fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v =
      ((g h - g 0) - fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v * h ^ 2) / h ^ 2 by
        field_simp [hh2.ne'],
    abs_div, abs_of_pos hh2, div_lt_iff₀ hh2]
  nlinarith

/-- Uniform second-difference bound for a $C^2$ function with bounded second directional
derivative. -/
private lemma abs_secondDiff_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (v : E) {C : ℝ}
    (hbdd : ∀ y : E, |fderiv ℝ (fun w ↦ fderiv ℝ ψ w v) y v| ≤ C) (z : E) {h : ℝ} (hh : 0 < h) :
    |(ψ (z + h • v) - 2 * ψ z + ψ (z - h • v)) / h ^ 2| ≤ C := by
  set f : ℝ → ℝ := fun s ↦ ψ (z + s • v)
  have hf' : ∀ s : ℝ, HasDerivAt f (fderiv ℝ ψ (z + s • v) v) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ z + r • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add z
    exact ((hψ.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt s h1
  have hf'' : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ fderiv ℝ ψ (z + r • v) v)
      (fderiv ℝ (fun w ↦ fderiv ℝ ψ w v) (z + s • v) v) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ z + r • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add z
    have hcd : ContDiff ℝ 1 (fun w ↦ fderiv ℝ ψ w v) :=
      (hψ.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact ((hcd.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s h1
  have hlip : ∀ s ∈ Icc (0 : ℝ) h, |fderiv ℝ ψ (z + s • v) v - fderiv ℝ ψ (z + (-s) • v) v| ≤
      2 * C * s := fun s hs ↦ by
    have hmv : ‖fderiv ℝ ψ (z + s • v) v - fderiv ℝ ψ (z + (-s) • v) v‖ ≤ C * ‖s - (-s)‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r ↦ fderiv ℝ ψ (z + r • v) v)
        (f' := fun r ↦ fderiv ℝ (fun w ↦ fderiv ℝ ψ w v) (z + r • v) v)
        (fun r _ ↦ (hf'' r).hasDerivWithinAt)
        (fun r _ ↦ by simpa [Real.norm_eq_abs] using hbdd (z + r • v))
        convex_univ (mem_univ _) (mem_univ _)
    have h2s : ‖s - (-s)‖ = 2 * s := by
      rw [Real.norm_eq_abs, sub_neg_eq_add, abs_of_nonneg (by linarith [hs.1])]
      ring
    rw [Real.norm_eq_abs, h2s] at hmv
    linarith
  set g : ℝ → ℝ := fun s ↦ f s + f (-s)
  have hg : ∀ s : ℝ, HasDerivAt g (fderiv ℝ ψ (z + s • v) v - fderiv ℝ ψ (z + (-s) • v) v) s :=
    fun s ↦ by
      have hneg : HasDerivAt (fun r : ℝ ↦ f (-r)) (-(fderiv ℝ ψ (z + (-s) • v) v)) s := by
        have h := (hf' (-s)).comp s (hasDerivAt_neg s)
        simpa [Function.comp_def] using h
      exact ((hf' s).add hneg).congr_deriv (by ring)
  have hg_cont :
      Continuous (fun s : ℝ ↦ fderiv ℝ ψ (z + s • v) v - fderiv ℝ ψ (z + (-s) • v) v) := by
    have h1 : Continuous (fun s : ℝ ↦ fderiv ℝ ψ (z + s • v) v) :=
      ((hψ.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply continuous_const
    have h2 : Continuous (fun s : ℝ ↦ fderiv ℝ ψ (z + (-s) • v) v) :=
      h1.comp continuous_neg
    exact h1.sub h2
  have hftc : g h - g 0 = ∫ s in (0 : ℝ)..h,
      (fderiv ℝ ψ (z + s • v) v - fderiv ℝ ψ (z + (-s) • v) v) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg s)
      (hg_cont.intervalIntegrable 0 h)).symm
  have hbound_int : |g h - g 0| ≤ C * h ^ 2 := by
    rw [hftc, ← Real.norm_eq_abs]
    calc ‖∫ s in (0 : ℝ)..h, (fderiv ℝ ψ (z + s • v) v - fderiv ℝ ψ (z + (-s) • v) v)‖
        ≤ ∫ s in (0 : ℝ)..h, 2 * C * s := by
          refine intervalIntegral.norm_integral_le_of_norm_le hh.le ?_
            ((continuous_const.mul continuous_id).intervalIntegrable 0 h)
          filter_upwards with s hs
          rw [Real.norm_eq_abs]
          exact hlip s ⟨hs.1.le, hs.2⟩
      _ = C * h ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          ring
  have hfeq : ψ (z + h • v) - 2 * ψ z + ψ (z - h • v) = g h - g 0 := by
    have hsub : z - h • v = z + (-h) • v := by rw [neg_smul, sub_eq_add_neg]
    simp only [g, f, neg_zero, zero_smul, add_zero, hsub]
    ring
  rw [hfeq, abs_div, abs_of_pos (sq_pos_of_pos hh), div_le_iff₀ (sq_pos_of_pos hh)]
  exact hbound_int

/-- Core Fatou inequality for a globally convex function $g : E \to \mathbb{R}$ integrated against a
nonnegative smooth compactly supported test function $\psi \ge 0$ along a direction $v$:
$\int \psi(z) q(z) \, dz \le \int g(z) \, D^2\psi(z)(v, v) \, dz$,
whenever $q(z)$ is the a.e. limit of the nonnegative symmetric second difference quotients of $g$.
-/
theorem integral_mul_alexandrov_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ z, 0 ≤ ψ z)
    (v : E) {q : E → ℝ} (hq_nn : ∀ᵐ z, 0 ≤ q z)
    (hq_lim : ∀ᵐ z, Tendsto (fun k : ℕ ↦
      let h : ℝ := ((k : ℝ) + 1)⁻¹
      (g (z + h • v) - 2 * g z + g (z - h • v)) / h ^ 2) atTop (𝓝 (q z))) :
    Integrable (fun z ↦ ψ z * q z) volume ∧
      ∫ z, ψ z * q z ≤ ∫ z, g z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v := by
  set F : ℕ → E → ℝ := fun k z ↦
    let h : ℝ := ((k : ℝ) + 1)⁻¹
    ψ z * ((g (z + h • v) - 2 * g z + g (z - h • v)) / h ^ 2)
  have hF_nn : ∀ k z, 0 ≤ F k z := fun k z ↦
    mul_nonneg (hψ0 z) (div_nonneg (convex_secondDiff_nonneg hg z v _) (sq_nonneg _))
  have hF_cont : ∀ k, Continuous (F k) := fun k ↦
    hψ.continuous.mul (((((hg_cont.comp (by fun_prop)).sub (continuous_const.mul hg_cont)).add
      (hg_cont.comp (by fun_prop)))).div_const _)
  have hF_int : ∀ k, Integrable (F k) volume := fun k ↦
    (hF_cont k).integrable_of_hasCompactSupport hψc.mul_right
  set G : ℕ → E → ℝ := fun k z ↦
    let h : ℝ := ((k : ℝ) + 1)⁻¹
    g z * ((ψ (z + h • v) - 2 * ψ z + ψ (z - h • v)) / h ^ 2)
  have hFG_eq : ∀ k, ∫ z, F k z = ∫ z, G k z := fun k ↦ by
    set h : ℝ := ((k : ℝ) + 1)⁻¹
    have hi1 : Integrable (fun z ↦ ψ z * g (z + h • v)) volume :=
      (hψ.continuous.mul (hg_cont.comp (by fun_prop))).integrable_of_hasCompactSupport
        hψc.mul_right
    have hi2 : Integrable (fun z ↦ ψ z * g z) volume :=
      (hψ.continuous.mul hg_cont).integrable_of_hasCompactSupport hψc.mul_right
    have hi2' : Integrable (fun z ↦ g z * ψ z) volume :=
      hi2.congr (.of_forall fun z ↦ mul_comm _ _)
    have hi3 : Integrable (fun z ↦ ψ z * g (z - h • v)) volume :=
      (hψ.continuous.mul (hg_cont.comp (by fun_prop))).integrable_of_hasCompactSupport
        hψc.mul_right
    have hj1 : Integrable (fun z ↦ g z * ψ (z + h • v)) volume :=
      (hg_cont.mul (hψ.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
        (hψc.comp_homeomorph (Homeomorph.addRight (h • v))).mul_left
    have hj3 : Integrable (fun z ↦ g z * ψ (z - h • v)) volume :=
      (hg_cont.mul (hψ.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
        (hψc.comp_homeomorph (Homeomorph.subRight (h • v))).mul_left
    have hshift1 : ∫ z, ψ z * g (z + h • v) = ∫ z, g z * ψ (z - h • v) := by
      rw [← integral_add_right_eq_self (fun z ↦ ψ z * g (z + h • v)) (-(h • v))]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp [sub_eq_add_neg, add_assoc, mul_comm]
    have hshift3 : ∫ z, ψ z * g (z - h • v) = ∫ z, g z * ψ (z + h • v) := by
      rw [← integral_add_right_eq_self (fun z ↦ ψ z * g (z - h • v)) (h • v)]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp [mul_comm]
    have hF_split : ∫ z, F k z =
        ((∫ z, ψ z * g (z + h • v)) - 2 * (∫ z, ψ z * g z) + (∫ z, ψ z * g (z - h • v))) /
          h ^ 2 := by
      have hrew : (fun z ↦ F k z) = fun z ↦
          ((ψ z * g (z + h • v) - 2 * (ψ z * g z)) + ψ z * g (z - h • v)) / h ^ 2 :=
        funext fun z ↦ by simp only [F, h]; ring
      rw [hrew, integral_div]
      have h12 : Integrable (fun z ↦ ψ z * g (z + h • v) - 2 * (ψ z * g z)) volume :=
        hi1.sub (hi2.const_mul 2)
      rw [integral_add h12 hi3, integral_sub hi1 (hi2.const_mul 2), integral_const_mul]
    have hG_split : ∫ z, G k z =
        ((∫ z, g z * ψ (z + h • v)) - 2 * (∫ z, g z * ψ z) + (∫ z, g z * ψ (z - h • v))) /
          h ^ 2 := by
      have hrew : (fun z ↦ G k z) = fun z ↦
          ((g z * ψ (z + h • v) - 2 * (g z * ψ z)) + g z * ψ (z - h • v)) / h ^ 2 :=
        funext fun z ↦ by simp only [G, h]; ring
      rw [hrew, integral_div]
      have h12 : Integrable (fun z ↦ g z * ψ (z + h • v) - 2 * (g z * ψ z)) volume :=
        hj1.sub (hi2'.const_mul 2)
      rw [integral_add h12 hj3, integral_sub hj1 (hi2'.const_mul 2), integral_const_mul]
    have hmid : ∫ z, ψ z * g z = ∫ z, g z * ψ z :=
      integral_congr_ae (.of_forall fun z ↦ mul_comm _ _)
    rw [hF_split, hG_split, hshift1, hshift3, hmid]
    ring
  have hD2_cont : Continuous (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v) :=
    (((hψ.fderiv_right (by norm_num)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have hD2_supp : HasCompactSupport (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v) :=
    (hψc.fderiv_apply (𝕜 := ℝ) v).fderiv_apply (𝕜 := ℝ) v
  obtain ⟨C₀, hC₀⟩ := hD2_cont.bounded_above_of_compact_support hD2_supp
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  set K : Set E := cthickening ‖v‖ (tsupport ψ)
  have hK_cpt : IsCompact K := hψc.isCompact.cthickening
  obtain ⟨Mg, hMg⟩ := hK_cpt.exists_bound_of_continuousOn hg_cont.continuousOn
  have hMg_nn : 0 ≤ max Mg 0 := le_max_right _ _
  have hG_dom : ∀ k z, ‖G k z‖ ≤ K.indicator (fun _ ↦ max Mg 0 * C₀) z := fun k z ↦ by
    set h : ℝ := ((k : ℝ) + 1)⁻¹
    have hh : 0 < h := by positivity
    have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    by_cases hzK : z ∈ K
    · rw [indicator_of_mem hzK, Real.norm_eq_abs, abs_mul]
      have hg_le : |g z| ≤ max Mg 0 :=
        (by simpa [Real.norm_eq_abs] using hMg z hzK : |g z| ≤ Mg).trans (le_max_left _ _)
      have hsd_le : |(ψ (z + h • v) - 2 * ψ z + ψ (z - h • v)) / h ^ 2| ≤ C₀ :=
        abs_secondDiff_le_of_bound hψ v
          (fun y ↦ by simpa [Real.norm_eq_abs] using hC₀ y) z hh
      exact mul_le_mul hg_le hsd_le (abs_nonneg _) hMg_nn
    · rw [indicator_of_notMem hzK]
      have h0_mid : ψ z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦
          hzK (self_subset_cthickening (tsupport ψ) hmem)
      have h0_pos : ψ (z + h • v) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ by
          refine hzK (mem_cthickening_of_dist_le z (z + h • v) ‖v‖ (tsupport ψ) hmem ?_)
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos hh]
          nlinarith [norm_nonneg v]
      have h0_neg : ψ (z - h • v) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ by
          refine hzK (mem_cthickening_of_dist_le z (z - h • v) ‖v‖ (tsupport ψ) hmem ?_)
          rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
          nlinarith [norm_nonneg v]
      simp [G, h, h0_mid, h0_pos, h0_neg]
  have hbound_int : Integrable (K.indicator fun _ : E ↦ max Mg 0 * C₀) volume :=
    (integrableOn_const (C := max Mg 0 * C₀) hK_cpt.measure_lt_top.ne).integrable_indicator
      hK_cpt.isClosed.measurableSet
  have hG_tendsto : Tendsto (fun k ↦ ∫ z, G k z) atTop
      (𝓝 (∫ z, g z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v)) := by
    refine tendsto_integral_of_dominated_convergence (K.indicator fun _ ↦ max Mg 0 * C₀)
      (fun k ↦ ((hg_cont.mul (((((hψ.continuous.comp (by fun_prop)).sub
        (continuous_const.mul hψ.continuous)).add
        (hψ.continuous.comp (by fun_prop)))).div_const _))).aestronglyMeasurable)
      hbound_int (fun k ↦ .of_forall (hG_dom k)) (.of_forall fun z ↦ ?_)
    exact (secondDiff_tendsto_fderiv_fderiv hψ v z).const_mul (g z)
  have hF_tendsto : Tendsto (fun k ↦ ∫ z, F k z) atTop
      (𝓝 (∫ z, g z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v)) := by
    simpa only [hFG_eq] using hG_tendsto
  have hfatou : ∫⁻ z, ENNReal.ofReal (ψ z * q z) ≤
      liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal (F k z)) atTop := by
    have hlim_ae : ∀ᵐ z, ENNReal.ofReal (ψ z * q z) =
        liminf (fun k ↦ ENNReal.ofReal (F k z)) atTop := by
      filter_upwards [hq_lim] with z hz
      exact (((ENNReal.continuous_ofReal.tendsto _).comp (hz.const_mul (ψ z))).liminf_eq).symm
    calc ∫⁻ z, ENNReal.ofReal (ψ z * q z)
        = ∫⁻ z, liminf (fun k ↦ ENNReal.ofReal (F k z)) atTop := lintegral_congr_ae hlim_ae
      _ ≤ liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal (F k z)) atTop :=
          lintegral_liminf_le' fun k ↦ (ENNReal.continuous_ofReal.comp (hF_cont k)).aemeasurable
  have hlhs_eq : (fun k ↦ ∫⁻ z, ENNReal.ofReal (F k z)) =
      fun k ↦ ENNReal.ofReal (∫ z, F k z) := funext fun k ↦
    (ofReal_integral_eq_lintegral_ofReal (hF_int k) (.of_forall (hF_nn k))).symm
  have hliminf_eq : liminf (fun k ↦ ∫⁻ z, ENNReal.ofReal (F k z)) atTop =
      ENNReal.ofReal (∫ z, g z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v) := by
    rw [hlhs_eq]
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hF_tendsto).liminf_eq
  rw [hliminf_eq] at hfatou
  have hfin : ∫⁻ z, ENNReal.ofReal (ψ z * q z) < ⊤ :=
    hfatou.trans_lt ENNReal.ofReal_lt_top
  have hψq_nn : ∀ᵐ z, 0 ≤ ψ z * q z := hq_nn.mono fun z hz ↦ mul_nonneg (hψ0 z) hz
  have hψq_meas : AEStronglyMeasurable (fun z ↦ ψ z * q z) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hF_cont k).aestronglyMeasurable)
      (hq_lim.mono fun z hz ↦ hz.const_mul (ψ z))
  have hψq_int : Integrable (fun z ↦ ψ z * q z) volume := by
    refine ⟨hψq_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun z ↦ (‖ψ z * q z‖ₑ : ℝ≥0∞)) =ᵐ[volume]
        fun z ↦ ENNReal.ofReal (ψ z * q z) := by
      filter_upwards [hψq_nn] with z hz
      rw [Real.eNorm_eq_ofReal hz]
    rwa [lintegral_congr_ae hcongr]
  refine ⟨hψq_int, ?_⟩
  have hI_nn : 0 ≤ ∫ z, g z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z v :=
    ge_of_tendsto hF_tendsto (.of_forall fun k ↦ integral_nonneg (hF_nn k))
  rw [← ofReal_integral_eq_lintegral_ofReal hψq_int hψq_nn] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hI_nn).mp hfatou

/-- Time integration by parts for a locally Lipschitz function $v : \mathrm{SpaceTime}\, n \to
\mathbb{R}$ against a smooth compactly supported test function
$\varphi \in C_c^2(\mathbb{R}^n \times \mathbb{R})$. -/
theorem integral_mul_deriv_time_eq_neg {v : SpaceTime n → ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hφc : HasCompactSupport (Function.uncurry φ))
    (hv_lip : ∀ K : Set (SpaceTime n), IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L v K)
    (hv_ae_diff : ∀ᵐ z : SpaceTime n, DifferentiableAt ℝ v z) :
    Integrable (fun z : SpaceTime n ↦
      φ z.ofLp.1 z.ofLp.2 * deriv (fun s ↦ v (WithLp.toLp 2 (z.ofLp.1, s))) z.ofLp.2) volume ∧
    ∫ z : SpaceTime n,
        φ z.ofLp.1 z.ofLp.2 * deriv (fun s ↦ v (WithLp.toLp 2 (z.ofLp.1, s))) z.ofLp.2 =
      -∫ z : SpaceTime n,
        v z * deriv (fun s ↦ φ z.ofLp.1 s) z.ofLp.2 := by
  have htoLp_cont : Continuous (WithLp.toLp 2 : EuclideanSpace ℝ (Fin n) × ℝ → SpaceTime n) :=
    WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin n)) ℝ
  have hv_cont : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨Lz, hLz⟩ := hv_lip (closedBall z 1) (isCompact_closedBall z 1)
    exact hLz.continuousOn.continuousAt (closedBall_mem_nhds z zero_lt_one)
  obtain ⟨R, hR_sub⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ)
  set M : ℝ := max R 0 + 1
  have hM : 0 < M := by positivity
  set Kx : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 M
  set Kt : Set ℝ := Icc (-M) M
  have hK_sub : tsupport (Function.uncurry φ) ⊆ ball 0 M ×ˢ Ioo (-M) M := fun p hp ↦ by
    have hmem := hR_sub hp
    rw [mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
    have h1 : ‖p.1‖ ≤ R := (le_max_left _ _).trans hmem
    have h2 : |p.2| ≤ R := by simpa [Real.norm_eq_abs] using (le_max_right _ _).trans hmem
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]; linarith [le_max_left R 0]
    · rw [mem_Ioo]; constructor <;> linarith [le_max_left R 0, (abs_le.mp h2).1, (abs_le.mp h2).2]
  have hK_cpt :
      IsCompact ((WithLp.toLp 2 : EuclideanSpace ℝ (Fin n) × ℝ → SpaceTime n) '' (Kx ×ˢ Kt)) :=
    ((isCompact_closedBall 0 M).prod isCompact_Icc).image htoLp_cont
  obtain ⟨L, hL⟩ := hv_lip _ hK_cpt
  have hv_lip_slice : ∀ x ∈ Kx, LipschitzOnWith L (fun s ↦ v (WithLp.toLp 2 (x, s))) Kt :=
    fun x hx ↦ by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
      have h := hL.dist_le_mul (WithLp.toLp 2 (x, s))
        (mem_image_of_mem _ (Set.mk_mem_prod hx hs))
        (WithLp.toLp 2 (x, t)) (mem_image_of_mem _ (Set.mk_mem_prod hx ht))
      have hdist : dist (WithLp.toLp 2 (x, s) : SpaceTime n) (WithLp.toLp 2 (x, t)) = dist s t := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsq : ‖(WithLp.toLp 2 (x, s) : SpaceTime n) - WithLp.toLp 2 (x, t)‖ ^ 2 =
            ‖s - t‖ ^ 2 := by
          rw [toLp_sub_eq, sub_self, norm_toLp_sq]
          simp [Real.norm_eq_abs]
        nlinarith [norm_nonneg ((WithLp.toLp 2 (x, s) : SpaceTime n) - WithLp.toLp 2 (x, t)),
          norm_nonneg (s - t)]
      rwa [hdist] at h
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hCφ_nn : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ (0, 0))
  have hmeas_prod : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        φ p.1 p.2 * deriv (fun s ↦ v (WithLp.toLp 2 (p.1, s))) p.2) volume := by
    have hv_ae_prod : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × ℝ,
        DifferentiableAt ℝ (fun s ↦ v (WithLp.toLp 2 (p.1, s))) p.2 := by
      have h1 := (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin n)) ℝ)
        |>.quasiMeasurePreserving.ae hv_ae_diff
      filter_upwards [h1] with p hp
      have hmap : DifferentiableAt ℝ (fun s : ℝ ↦ (WithLp.toLp 2 (p.1, s) : SpaceTime n)) p.2 :=
        ((spaceTimeCLE n).symm.differentiableAt).comp p.2
          ((differentiableAt_const p.1).prodMk differentiableAt_id)
      exact hp.comp p.2 hmap
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k : ℕ ↦ fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        let h : ℝ := ((k : ℝ) + 1)⁻¹
        φ p.1 p.2 * ((v (WithLp.toLp 2 (p.1, p.2 + h)) - v (WithLp.toLp 2 p)) / h))
      (fun k ↦ (hφ.continuous.mul (((hv_cont.comp (htoLp_cont.comp (by fun_prop))).sub
        (hv_cont.comp htoLp_cont)).div_const _)).aestronglyMeasurable) ?_
    filter_upwards [hv_ae_prod] with p hp
    have hd := hp.hasDerivAt.tendsto_slope_zero_right
    have h0 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        .of_forall fun k ↦ show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity⟩
    have hlim := hd.comp h0
    refine (hlim.congr fun k ↦ ?_).const_mul (φ p.1 p.2)
    simp only [Function.comp_apply, smul_eq_mul, inv_mul_eq_div]
  have hdom_prod : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      ‖φ p.1 p.2 * deriv (fun s ↦ v (WithLp.toLp 2 (p.1, s))) p.2‖ ≤
        (Kx ×ˢ Kt).indicator (fun _ ↦ Cφ * (L : ℝ)) p := fun p ↦ by
    by_cases hp : p ∈ ball 0 M ×ˢ Ioo (-M) M
    · have hpK : p ∈ Kx ×ˢ Kt := ⟨ball_subset_closedBall hp.1, Ioo_subset_Icc_self hp.2⟩
      rw [indicator_of_mem hpK, Real.norm_eq_abs, abs_mul]
      have hφp : |φ p.1 p.2| ≤ Cφ := by
        simpa [Real.norm_eq_abs, Function.uncurry] using hCφ p
      have hdp : |deriv (fun s ↦ v (WithLp.toLp 2 (p.1, s))) p.2| ≤ (L : ℝ) := by
        have hmem : Kt ∈ 𝓝 p.2 := Icc_mem_nhds hp.2.1 hp.2.2
        have hlip_at := norm_deriv_le_of_lipschitzOn hmem (hv_lip_slice p.1 hpK.1)
        simpa [Real.norm_eq_abs] using hlip_at
      exact mul_le_mul hφp hdp (abs_nonneg _) hCφ_nn
    · have hφ0 : φ p.1 p.2 = 0 :=
        show Function.uncurry φ p = 0 from
          image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) fun hmem ↦ hp (hK_sub hmem)
      rw [hφ0, zero_mul, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) p
  have hKxKt_cpt : IsCompact (Kx ×ˢ Kt) := (isCompact_closedBall 0 M).prod isCompact_Icc
  have hint_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        φ p.1 p.2 * deriv (fun s ↦ v (WithLp.toLp 2 (p.1, s))) p.2) volume :=
    ((integrableOn_const (C := Cφ * (L : ℝ)) hKxKt_cpt.measure_lt_top.ne).integrable_indicator
      hKxKt_cpt.isClosed.measurableSet).mono' hmeas_prod (.of_forall hdom_prod)
  have hφt_cont :
      Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun s ↦ φ p.1 s) p.2) := by
    have hrew : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun s ↦ φ p.1 s) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (0, 1) := funext fun p ↦ by
      have hp_d : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (((hφ.differentiable (by norm_num) p).hasFDerivAt).comp_hasDerivAt p.2 hp_d).deriv
    rw [hrew]
    exact (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hφt_supp : HasCompactSupport
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun s ↦ φ p.1 s) p.2) := by
    refine HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun p hp ↦ ?_
    by_contra hnot
    have h0 : (fun s ↦ φ p.1 s) =ᶠ[𝓝 p.2] fun _ ↦ 0 := by
      have hopen : (tsupport (Function.uncurry φ))ᶜ ∈ 𝓝 p :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
      have hslice : ∀ᶠ s in 𝓝 p.2, (p.1, s) ∉ tsupport (Function.uncurry φ) :=
        ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hopen
      filter_upwards [hslice] with s hs
      exact show Function.uncurry φ (p.1, s) = 0 from image_eq_zero_of_notMem_tsupport hs
    exact hp (show deriv (fun s ↦ φ p.1 s) p.2 = 0 by rw [h0.deriv_eq, deriv_const])
  have hint_rhs_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        v (WithLp.toLp 2 p) * deriv (fun s ↦ φ p.1 s) p.2) volume :=
    ((hv_cont.comp htoLp_cont).mul hφt_cont).integrable_of_hasCompactSupport hφt_supp.mul_left
  have heq_prod :
      ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
          φ p.1 p.2 * deriv (fun s ↦ v (WithLp.toLp 2 (p.1, s))) p.2 =
        -∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
          v (WithLp.toLp 2 p) * deriv (fun s ↦ φ p.1 s) p.2 := by
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod]),
      integral_prod _ (by rwa [← Measure.volume_eq_prod]), ← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change ∫ t : ℝ, φ x t * deriv (fun s ↦ v (WithLp.toLp 2 (x, s))) t =
      -∫ t : ℝ, v (WithLp.toLp 2 (x, t)) * deriv (fun s ↦ φ x s) t
    by_cases hx : x ∈ Kx
    · have h1_supp : ∀ t, t ∉ Ioc (-M) M →
          φ x t * deriv (fun s ↦ v (WithLp.toLp 2 (x, s))) t = 0 := fun t ht ↦ by
        have hφ0 : φ x t = 0 := show Function.uncurry φ (x, t) = 0 from
          image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) fun hm ↦
            ht ⟨(hK_sub hm).2.1, (hK_sub hm).2.2.le⟩
        rw [hφ0, zero_mul]
      have h2_supp : ∀ t, t ∉ Ioc (-M) M →
          v (WithLp.toLp 2 (x, t)) * deriv (fun s ↦ φ x s) t = 0 := fun t ht ↦ by
        have hnot : (x, t) ∉ tsupport (Function.uncurry φ) := fun hm ↦
          ht ⟨(hK_sub hm).2.1, (hK_sub hm).2.2.le⟩
        have hslice : ∀ᶠ s in 𝓝 t, (x, s) ∉ tsupport (Function.uncurry φ) :=
          ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually
            ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
        have heq0 : (fun s ↦ φ x s) =ᶠ[𝓝 t] fun _ ↦ 0 :=
          hslice.mono fun s hs ↦
            show Function.uncurry φ (x, s) = 0 from image_eq_zero_of_notMem_tsupport hs
        rw [heq0.deriv_eq, deriv_const, mul_zero]
      have hLHS_int : ∫ t : ℝ, φ x t * deriv (fun s ↦ v (WithLp.toLp 2 (x, s))) t =
          ∫ t in (-M)..M, φ x t * deriv (fun s ↦ v (WithLp.toLp 2 (x, s))) t := by
        rw [intervalIntegral.integral_of_le (by linarith),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero h1_supp]
      have hRHS_int : ∫ t : ℝ, v (WithLp.toLp 2 (x, t)) * deriv (fun s ↦ φ x s) t =
          ∫ t in (-M)..M, v (WithLp.toLp 2 (x, t)) * deriv (fun s ↦ φ x s) t := by
        rw [intervalIntegral.integral_of_le (by linarith),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero h2_supp]
      rw [hLHS_int, hRHS_int]
      have hv_ac : AbsolutelyContinuousOnInterval (fun s ↦ v (WithLp.toLp 2 (x, s))) (-M) M := by
        have hlip_u : LipschitzOnWith L (fun s ↦ v (WithLp.toLp 2 (x, s))) (uIcc (-M) M) := by
          simpa only [uIcc_of_le (by linarith : -M ≤ M)] using hv_lip_slice x hx
        exact hlip_u.absolutelyContinuousOnInterval
      have hφ_ac : AbsolutelyContinuousOnInterval (fun s ↦ φ x s) (-M) M := by
        have hcd : ContDiff ℝ 1 (fun s ↦ φ x s) :=
          (hφ.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)
        exact hcd.contDiffOn.absolutelyContinuousOnInterval
      have hibp := hv_ac.integral_deriv_mul_eq_sub hφ_ac
      have hbdry_pos : φ x M = 0 := show Function.uncurry φ (x, M) = 0 from
        image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) fun hm ↦
          (lt_irrefl M) (hK_sub hm).2.2
      have hbdry_neg : φ x (-M) = 0 := show Function.uncurry φ (x, -M) = 0 from
        image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) fun hm ↦
          (lt_irrefl (-M)) (hK_sub hm).2.1
      rw [hbdry_pos, hbdry_neg, mul_zero, mul_zero, sub_self] at hibp
      have hi_a : IntervalIntegrable
          (fun t ↦ deriv (fun s ↦ v (WithLp.toLp 2 (x, s))) t * φ x t) volume (-M) M :=
        (hv_ac.intervalIntegrable_deriv).mul_continuousOn
          (hφ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hi_b : IntervalIntegrable
          (fun t ↦ v (WithLp.toLp 2 (x, t)) * deriv (fun s ↦ φ x s) t) volume (-M) M :=
        ((hv_cont.comp (htoLp_cont.comp (continuous_const.prodMk continuous_id))).mul
          (hφt_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi_a hi_b] at hibp
      have hcomm : ∫ t in (-M)..M, φ x t * deriv (fun s ↦ v (WithLp.toLp 2 (x, s))) t =
          ∫ t in (-M)..M, deriv (fun s ↦ v (WithLp.toLp 2 (x, s))) t * φ x t :=
        intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
      linarith
    · have h1 : ∀ t, φ x t * deriv (fun s ↦ v (WithLp.toLp 2 (x, s))) t = 0 := fun t ↦ by
        have hφ0 : φ x t = 0 := show Function.uncurry φ (x, t) = 0 from
          image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) fun hm ↦
            hx (ball_subset_closedBall (hK_sub hm).1)
        rw [hφ0, zero_mul]
      have h2 : ∀ t, v (WithLp.toLp 2 (x, t)) * deriv (fun s ↦ φ x s) t = 0 := fun t ↦ by
        have hnot : (x, t) ∉ tsupport (Function.uncurry φ) := fun hm ↦
          hx (ball_subset_closedBall (hK_sub hm).1)
        have hslice : ∀ᶠ s in 𝓝 t, (x, s) ∉ tsupport (Function.uncurry φ) :=
          ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually
            ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
        have heq0 : (fun s ↦ φ x s) =ᶠ[𝓝 t] fun _ ↦ 0 :=
          hslice.mono fun s hs ↦
            show Function.uncurry φ (x, s) = 0 from image_eq_zero_of_notMem_tsupport hs
        rw [heq0.deriv_eq, deriv_const, mul_zero]
      simp [h1, h2]
  have hmp := WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin n)) ℝ
  have hmeas_emb : MeasurableEmbedding (WithLp.ofLp : SpaceTime n → EuclideanSpace ℝ (Fin n) × ℝ) :=
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)).symm.measurableEmbedding
  refine ⟨?_, ?_⟩
  · exact (hmp.integrable_comp_emb hmeas_emb).mpr hint_prod
  · rw [hmp.integral_comp hmeas_emb
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          φ p.1 p.2 * deriv (fun s ↦ v (WithLp.toLp 2 (p.1, s))) p.2),
      heq_prod,
      hmp.integral_comp hmeas_emb
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          v (WithLp.toLp 2 p) * deriv (fun s ↦ φ p.1 s) p.2)]

end SecondDiffFatou

end TauCeti.PDE
