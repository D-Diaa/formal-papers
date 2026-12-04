/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.LogSobolev.Entropy
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import PaperLib.Probability.Diffusion.ReflectedLangevin.SynchronousCoupling

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Sobolev $H^1(\mu)$, Positive-Time De Bruijn Dissipation, and Entropy Decay

This module develops the weighted Sobolev space $H^1(\mu)$, positive-time de Bruijn
Fisher-information dissipation, exponential relative-entropy decay under logarithmic Sobolev
inequalities, and an initial-time square-root regularity counterexample (proved under standard Lean
axioms):

1. **Weighted Sobolev space $H^1(\mu)$ via $C^1_c$ closure**
   (`PaperLib.MeasureTheory.MemSobolevH1`,
   `PaperLib.MeasureTheory.memSobolevH1_of_contDiff_hasCompactSupport`,
   `PaperLib.MeasureTheory.memSobolevH1_of_contDiff`,
   `PaperLib.MeasureTheory.logSobolev_memSobolevH1_of_hasCompactSupport`): $C^1_c(\mathbb{R}^d)$
   approximability of `(f, g)` in $L^2(\mu) \times L^2(\mu; \mathbb{R}^d)$, density of
   $C^1 \cap H^1(\mu)$, and extension of $C^1_c$ logarithmic Sobolev inequalities to
   arbitrary `(f, g) ∈ H^1(\mu)` with automatic `f^2 log (f^2) ∈ L^1(\mu)` integrability.
2. **Positive-time $H^1(\mu)$ de Bruijn dissipation and relative-entropy decay**
   (`PaperLib.ProbabilityTheory.HasPositiveTimeDeBruijn`,
   `PaperLib.ProbabilityTheory.klDiv_comp_le_two_rho_of_hasPositiveTimeDeBruijn`,
   `PaperLib.ProbabilityTheory.klDiv_comp_le_of_hasPositiveTimeDeBruijn`): sharp $e^{-2\rho t}$
   and $e^{-\rho t}$ Kullback–Leibler decay for all initial probability measures $\nu_0$
   (including $\mathrm{klDiv}(\nu_0, \mu) = \infty$), proved via data-processing monotonicity on
   $(0, t]$, integral Grönwall on $[a, t]$, and the $a \downarrow 0$ limit.
3. **Initial-time square-root regularity counterexample**
   (`PaperLib.ProbabilityTheory.exists_klDiv_lt_top_and_not_memSobolevH1_sqrt`):
   discontinuous density $h_0 = 2 \cdot \mathbf{1}_{(0, 1)}$ against uniform probability measure on
   $(-1, 1)$ with $\mathrm{klDiv}(h_0 \mu, \mu) = \log 2 < \infty$ whose square root $\sqrt{h_0}$
   admits no weak gradient in $H^1(\mu)$, illustrating why square-root $H^1(\mu)$ regularity in
   positive-time de Bruijn dissipation is restricted to strictly positive times $s > 0$.

## Main definitions

- `PaperLib.MeasureTheory.MemSobolevH1`.
- `PaperLib.ProbabilityTheory.HasPositiveTimeDeBruijn`.

## Main results

- `PaperLib.MeasureTheory.memSobolevH1_of_contDiff_hasCompactSupport`,
  `PaperLib.MeasureTheory.memSobolevH1_of_contDiff`,
  `PaperLib.MeasureTheory.logSobolev_memSobolevH1_of_hasCompactSupport`.
- `PaperLib.ProbabilityTheory.klDiv_comp_le_two_rho_of_hasPositiveTimeDeBruijn`,
  `PaperLib.ProbabilityTheory.klDiv_comp_le_of_hasPositiveTimeDeBruijn`.
- `PaperLib.ProbabilityTheory.exists_klDiv_lt_top_and_not_memSobolevH1_sqrt`.

## References

- F. Otto and C. Villani, *Generalization of an Inequality by Talagrand and Links with the
  Logarithmic Sobolev Inequality*, J. Funct. Anal. **173** (2000), 361–400,
  DOI `10.1006/jfan.1999.3557`.
- A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and
  Shannon*, Inf. Control **2** (1959), 101–112, DOI `10.1016/s0019-9958(59)90348-1`.
- C. Villani, *Optimal Transport: Old and New*, Springer, 2009,
  DOI `10.1007/978-3-540-71050-9`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Optimization ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace PaperLib

/-! ### Part 1: Weighted Sobolev space $H^1(\mu)$ via $C^1_c$ closure -/

namespace MeasureTheory

section SobolevH1

variable {d : ℕ}

/-- **Weighted Sobolev space $H^1(\mu)$ on `EuclideanSpace ℝ (Fin d)`**:
`(f, g)` belongs to $H^1(\mu)$ when `f ∈ L^2(μ)`, `g ∈ L^2(μ; ℝ^d)`, and there exists a sequence
of compactly supported `C¹` functions converging to `(f, g)` in `L^2(μ) × L^2(μ; ℝ^d)`. -/
def MemSobolevH1 (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemLp f 2 μ ∧ MemLp g 2 μ ∧
    ∃ seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ k, ContDiff ℝ 1 (seq k) ∧ HasCompactSupport (seq k)) ∧
      Tendsto (fun k ↦ eLpNorm (seq k - f) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (gradient (seq k) - g) 2 μ) atTop (𝓝 0)

/-- Characterization of `PaperLib.MeasureTheory.MemSobolevH1`. -/
theorem memSobolevH1_iff {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    MemSobolevH1 μ f g ↔
      MemLp f 2 μ ∧ MemLp g 2 μ ∧
        ∃ seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
          (∀ k, ContDiff ℝ 1 (seq k) ∧ HasCompactSupport (seq k)) ∧
          Tendsto (fun k ↦ eLpNorm (seq k - f) 2 μ) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ eLpNorm (gradient (seq k) - g) 2 μ) atTop (𝓝 0) := Iff.rfl

/-- Every compactly supported `C¹` function belongs to `MemSobolevH1 μ f (gradient f)` for any
finite measure `μ`. -/
theorem memSobolevH1_of_contDiff_hasCompactSupport {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
    MemSobolevH1 μ f (gradient f) := by
  have hgrad_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hf_c1.continuous_fderiv one_ne_zero)
  obtain ⟨M, hM⟩ := hf_cs.exists_bound_of_continuous hf_c1.continuous
  obtain ⟨G, hG⟩ := ((hf_cs.fderiv ℝ).comp_left (map_zero _)).exists_bound_of_continuous hgrad_cont
  refine ⟨MemLp.of_bound hf_c1.continuous.aestronglyMeasurable M (Eventually.of_forall hM),
    MemLp.of_bound hgrad_cont.aestronglyMeasurable G (Eventually.of_forall hG),
    fun _ ↦ f, fun _ ↦ ⟨hf_c1, hf_cs⟩, ?_, ?_⟩ <;> simp

private lemma tendsto_eLpNorm_two_zero_of_tendsto_integral_norm_sq
    {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {u : ℕ → α → E} (hu_lp : ∀ k, MemLp (u k) 2 μ)
    (h_tend : Tendsto (fun k ↦ ∫ x, ‖u k x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (u k) 2 μ) atTop (𝓝 0) := by
  have heq : (fun k ↦ eLpNorm (u k) 2 μ) =
      fun k ↦ ENNReal.ofReal ((∫ x, ‖u k x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ)) := by
    ext k
    rw [(hu_lp k).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp
  rw [heq]
  have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal (r ^ (1 / 2 : ℝ))) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const (by norm_num))
  have h0 : ENNReal.ofReal ((0 : ℝ) ^ (1 / 2 : ℝ)) = 0 := by simp
  rw [← h0]
  exact hcont.continuousAt.tendsto.comp h_tend

private lemma tendsto_integral_norm_sq_of_tendsto_eLpNorm_two
    {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {u : ℕ → α → E} (hu_lp : ∀ k, MemLp (u k) 2 μ)
    (h_tend : Tendsto (fun k ↦ eLpNorm (u k) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, ‖u k x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h_real : Tendsto (fun k ↦ (eLpNorm (u k) 2 μ).toReal) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_tend
  have heq : (fun k ↦ ((eLpNorm (u k) 2 μ).toReal) ^ 2) =
      fun k ↦ ∫ x, ‖u k x‖ ^ 2 ∂μ := by
    ext k
    rw [(hu_lp k).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hint_nn : 0 ≤ ∫ x, ‖u k x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hint_nn]
    norm_num
  simpa only [heq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h_real.pow 2

/-- **Density of $C^1_c$ in $C^1 \cap H^1(\mu)$**: every `f ∈ C¹(ℝ^d)` with `f ∈ L^2(μ)` and
`gradient f ∈ L^2(μ)` satisfies `MemSobolevH1 μ f (gradient f)`. -/
theorem memSobolevH1_of_contDiff {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_c1 : ContDiff ℝ 1 f)
    (hf_lp : MemLp f 2 μ) (hgrad_lp : MemLp (gradient f) 2 μ) :
    MemSobolevH1 μ f (gradient f) := by
  let ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦ ψ ((((k : ℝ) + 1)⁻¹) • x)
  have hχ_c1 : ∀ k, ContDiff ℝ 1 (χ k) := fun k ↦
    ψ.contDiff.comp (contDiff_id.const_smul (((k : ℝ) + 1)⁻¹))
  have hχ_cs : ∀ k, HasCompactSupport (χ k) := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * ((k : ℝ) + 1))) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    refine hx (ψ.zero_of_le_dist ?_)
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk),
      inv_mul_eq_div, le_div_iff₀ hk]; exact hgt.le
  have hψ_grad_cont : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (ψ.contDiff.continuous_fderiv one_ne_zero)
  obtain ⟨G₀, hG₀⟩ :=
    ((ψ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)).exists_bound_of_continuous hψ_grad_cont
  let G : ℝ := max G₀ 0
  have hψ_grad_bd : ∀ y, ‖gradient ψ y‖ ≤ G := fun y ↦ (hG₀ y).trans (le_max_left _ _)
  have hχ_grad_bd : ∀ k x, ‖gradient (χ k) x‖ ≤ G := fun k x ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (((k : ℝ) + 1)⁻¹) • y)
        (((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_id x).const_smul (((k : ℝ) + 1)⁻¹)
    have hfd : HasFDerivAt (χ k) _ x :=
      (ψ.contDiff.differentiable one_ne_zero _).hasFDerivAt.comp x hsc
    have hge : gradient (χ k) x = ((k : ℝ) + 1)⁻¹ • gradient ψ ((((k : ℝ) + 1)⁻¹) • x) := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective; ext v
      rw [toDual_gradient, hfd.fderiv, InnerProductSpace.toDual_apply_apply]
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, real_inner_smul_left,
        inner_gradient_left]
    rw [hge, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
    exact (mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (hψ_grad_bd _) (norm_nonneg _) zero_le_one).trans_eq (one_mul G)
  have hgrad_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hf_c1.continuous_fderiv one_ne_zero)
  have hχ_one : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin d)), ‖y‖ ≤ (k : ℝ) + 1 → χ k y = 1 :=
    fun k y hy ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      refine ψ.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hk), inv_mul_eq_div, div_le_iff₀ hk]
      change ‖y‖ ≤ 1 * ((k : ℝ) + 1); linarith
  have hf_sq : Integrable (fun x ↦ f x ^ 2) μ := hf_lp.integrable_sq
  have hgrad_sq : Integrable (fun x ↦ ‖gradient f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hgrad_cont.aestronglyMeasurable).mp hgrad_lp
  have hf_sub_cont : ∀ k, Continuous (fun x ↦ f x * χ k x - f x) := fun k ↦
    (hf_c1.continuous.mul (hχ_c1 k).continuous).sub hf_c1.continuous
  have hf_sub_bd : ∀ k x, ‖f x * χ k x - f x‖ ^ 2 ≤ f x ^ 2 := fun k x ↦ by
    rw [Real.norm_eq_abs, sq_abs, show f x * χ k x - f x = (χ k x - 1) * f x by ring, mul_pow]
    have hsq : (χ k x - 1) ^ 2 ≤ 1 := by
      dsimp only [χ]
      nlinarith [ψ.nonneg' (((k : ℝ) + 1)⁻¹ • x), ψ.le_one (x := ((k : ℝ) + 1)⁻¹ • x)]
    nlinarith [sq_nonneg (f x)]
  have hf_sub_lp : ∀ k, MemLp ((fun x ↦ f x * χ k x) - f) 2 μ := fun k ↦
    (memLp_two_iff_integrable_sq_norm (hf_sub_cont k).aestronglyMeasurable).mpr
      (hf_sq.mono' ((hf_sub_cont k).norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hf_sub_bd k x))
  have hbound_int : Integrable (fun x ↦ 2 * ‖gradient f x‖ ^ 2 + (2 * G ^ 2) * f x ^ 2) μ :=
    (hgrad_sq.const_mul 2).add (hf_sq.const_mul (2 * G ^ 2))
  have hgrad_sub_cont :
      ∀ k, Continuous (fun x ↦ gradient (fun y ↦ f y * χ k y) x - gradient f x) := fun k ↦
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      ((hf_c1.mul (hχ_c1 k)).continuous_fderiv one_ne_zero)).sub hgrad_cont
  have hgrad_sub_bd : ∀ k x,
      ‖gradient (fun y ↦ f y * χ k y) x - gradient f x‖ ^ 2 ≤
        2 * ‖gradient f x‖ ^ 2 + (2 * G ^ 2) * f x ^ 2 := fun k x ↦ by
    have hprod_grad : gradient (fun y ↦ f y * χ k y) x =
        χ k x • gradient f x + f x • gradient (χ k) x := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective; ext v
      rw [toDual_gradient, fderiv_fun_mul (hf_c1.differentiable one_ne_zero x)
        ((hχ_c1 k).differentiable one_ne_zero x), InnerProductSpace.toDual_apply_apply,
        inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_gradient_left,
        inner_gradient_left]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [hprod_grad, show χ k x • gradient f x + f x • gradient (χ k) x - gradient f x =
        (χ k x - 1) • gradient f x + f x • gradient (χ k) x by rw [sub_smul, one_smul]; abel]
    have h1 : ‖(χ k x - 1) • gradient f x‖ ≤ ‖gradient f x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |χ k x - 1| ≤ 1 := abs_le.mpr
        ⟨by linarith [ψ.nonneg' (((k : ℝ) + 1)⁻¹ • x)],
         by linarith [ψ.le_one (x := ((k : ℝ) + 1)⁻¹ • x)]⟩
      nlinarith [norm_nonneg (gradient f x)]
    have h2 : ‖f x • gradient (χ k) x‖ ≤ G * |f x| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm G |f x|]
      exact mul_le_mul_of_nonneg_left (hχ_grad_bd k x) (abs_nonneg _)
    have hsq : ‖(χ k x - 1) • gradient f x + f x • gradient (χ k) x‖ ^ 2 ≤
        (‖gradient f x‖ + G * |f x|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h1 h2)) 2
    have hamgm : (‖gradient f x‖ + G * |f x|) ^ 2 ≤
        2 * ‖gradient f x‖ ^ 2 + (2 * G ^ 2) * f x ^ 2 := by
      nlinarith [sq_nonneg (‖gradient f x‖ - G * |f x|), sq_abs (f x)]
    exact hsq.trans hamgm
  have hgrad_sub_lp : ∀ k, MemLp (gradient (fun y ↦ f y * χ k y) - gradient f) 2 μ := fun k ↦
    (memLp_two_iff_integrable_sq_norm (hgrad_sub_cont k).aestronglyMeasurable).mpr
      (hbound_int.mono' ((hgrad_sub_cont k).norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hgrad_sub_bd k x))
  refine ⟨hf_lp, hgrad_lp, fun k x ↦ f x * χ k x,
    fun k ↦ ⟨hf_c1.mul (hχ_c1 k), (hχ_cs k).mul_left⟩, ?_, ?_⟩
  · refine tendsto_eLpNorm_two_zero_of_tendsto_integral_norm_sq hf_sub_lp ?_
    have htend := tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2)
      (F := fun k x ↦ ‖((fun y ↦ f y * χ k y) - f) x‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun k ↦ ((hf_sub_cont k).norm.pow 2).aestronglyMeasurable) hf_sq
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hf_sub_bd k x)
      (Eventually.of_forall fun x ↦ by
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈‖x‖⌉₊) fun k hk ↦ ?_
        have hk1 : ‖x‖ ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
        simp [hχ_one k x (by linarith)])
    simpa using htend
  · refine tendsto_eLpNorm_two_zero_of_tendsto_integral_norm_sq hgrad_sub_lp ?_
    have htend := tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 * ‖gradient f x‖ ^ 2 + (2 * G ^ 2) * f x ^ 2)
      (F := fun k x ↦ ‖(gradient (fun y ↦ f y * χ k y) - gradient f) x‖ ^ 2)
      (f := fun _ ↦ (0 : ℝ))
      (fun k ↦ ((hgrad_sub_cont k).norm.pow 2).aestronglyMeasurable) hbound_int
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hgrad_sub_bd k x)
      (Eventually.of_forall fun x ↦ by
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈‖x‖⌉₊) fun k hk ↦ ?_
        have hk1 : ‖x‖ ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
        have hev_prod : (fun y ↦ f y * χ k y) =ᶠ[𝓝 x] f := by
          filter_upwards [Metric.isOpen_ball.mem_nhds
            (show x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1) by
              rw [Metric.mem_ball, dist_zero_right]; linarith)] with y hy
          rw [Metric.mem_ball, dist_zero_right] at hy
          simp [hχ_one k y hy.le]
        simp [gradient, hev_prod.fderiv_eq])
    simpa using htend

private lemma integrable_sq_mul_log_sq_of_hasCompactSupport
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_c1 : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
    Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ :=
  have hf2_cs : HasCompactSupport (fun x ↦ f x ^ 2) :=
    hf_cs.mono fun x hx h0 ↦ hx (by simpa [sq_eq_zero_iff] using h0)
  (Real.continuous_mul_log.comp (hf_c1.continuous.pow 2)).integrable_of_hasCompactSupport
    hf2_cs.mul_right

private lemma tendsto_integral_norm_sq_of_tendsto_integral_norm_sq_sub
    {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {seq : ℕ → α → E} {g : α → E}
    (hseq_lp : ∀ k, MemLp (seq k) 2 μ) (hg_lp : MemLp g 2 μ)
    (h_tend : Tendsto (fun k ↦ ∫ x, ‖seq k x - g x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, ‖seq k x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set C : ℝ := ∫ x, ‖g x‖ ^ 2 ∂μ
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  let δ : ℝ := ε / (2 * (C + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  let M : ℝ := 1 + δ⁻¹
  have hM : 0 < M := by positivity
  rw [Metric.tendsto_atTop] at h_tend
  obtain ⟨N, hN⟩ := h_tend (ε / (2 * M)) (div_pos hε (by positivity))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hdk := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hdk
  have h1 : Integrable (fun x ↦ ‖seq k x‖ ^ 2) μ := (hseq_lp k).norm.integrable_sq
  have h2 : Integrable (fun x ↦ ‖g x‖ ^ 2) μ := hg_lp.norm.integrable_sq
  have h3 : Integrable (fun x ↦ ‖seq k x - g x‖ ^ 2) μ := ((hseq_lp k).sub hg_lp).norm.integrable_sq
  have hpt : ∀ x, |‖seq k x‖ ^ 2 - ‖g x‖ ^ 2| ≤ M * ‖seq k x - g x‖ ^ 2 + δ * ‖g x‖ ^ 2 :=
    fun x ↦ by
      have hprod : |‖seq k x‖ ^ 2 - ‖g x‖ ^ 2| = |‖seq k x‖ - ‖g x‖| * (‖seq k x‖ + ‖g x‖) := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]; ring
      have hamgm : 2 * (‖seq k x - g x‖ * ‖g x‖) ≤ δ⁻¹ * ‖seq k x - g x‖ ^ 2 + δ * ‖g x‖ ^ 2 := by
        have hsq : 0 ≤ (‖seq k x - g x‖ - δ * ‖g x‖) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
        have hid : (‖seq k x - g x‖ - δ * ‖g x‖) ^ 2 / δ =
            δ⁻¹ * ‖seq k x - g x‖ ^ 2 + δ * ‖g x‖ ^ 2 - 2 * (‖seq k x - g x‖ * ‖g x‖) := by
          field_simp [hδ.ne']; ring
        linarith
      have hle : |‖seq k x‖ - ‖g x‖| * (‖seq k x‖ + ‖g x‖) ≤
          ‖seq k x - g x‖ * (‖seq k x - g x‖ + 2 * ‖g x‖) :=
        mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith [norm_le_insert' (seq k x) (g x)])
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      dsimp only [M]; linarith
  have hnorm_le : |∫ x, (‖seq k x‖ ^ 2 - ‖g x‖ ^ 2) ∂μ| ≤
      ∫ x, |‖seq k x‖ ^ 2 - ‖g x‖ ^ 2| ∂μ := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x ↦ ‖seq k x‖ ^ 2 - ‖g x‖ ^ 2) (μ := μ)
  have hL : Integrable (fun x ↦ |‖seq k x‖ ^ 2 - ‖g x‖ ^ 2|) μ := (h1.sub h2).abs
  have hR : Integrable (fun x ↦ M * ‖seq k x - g x‖ ^ 2 + δ * ‖g x‖ ^ 2) μ :=
    (h3.const_mul M).add (h2.const_mul δ)
  have hmono := integral_mono hL hR hpt
  rw [integral_add (h3.const_mul M) (h2.const_mul δ), integral_const_mul, integral_const_mul]
    at hmono
  rw [Real.dist_eq, ← integral_sub h1 h2]
  have h1_lt : M * ∫ x, ‖seq k x - g x‖ ^ 2 ∂μ < ε / 2 :=
    (mul_lt_mul_of_pos_left hdk hM).trans_eq (by field_simp [hM.ne'])
  have h2_lt : δ * C < ε / 2 := by
    dsimp only [δ]
    rw [show ε / (2 * (C + 1)) * C = (ε / 2) * (C / (C + 1)) by field_simp]
    nlinarith [(div_lt_one (by linarith : 0 < C + 1)).mpr (by linarith : C < C + 1), half_pos hε]
  dsimp only [C] at h2_lt; linarith

private lemma tendsto_integral_sq_of_tendsto_integral_sq_sub
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {seq : ℕ → α → ℝ} {f : α → ℝ}
    (hseq_lp : ∀ k, MemLp (seq k) 2 μ) (hf_lp : MemLp f 2 μ)
    (h_tend : Tendsto (fun k ↦ ∫ x, (seq k x - f x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, seq k x ^ 2 ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) := by
  simpa [Real.norm_eq_abs, sq_abs] using tendsto_integral_norm_sq_of_tendsto_integral_norm_sq_sub
    hseq_lp hf_lp (by simpa [Real.norm_eq_abs, sq_abs] using h_tend)

/-- **Extension of $C^1_c$ log-Sobolev inequality to $H^1(\mu)$ via Fatou's lemma**:
for any probability measure `μ` satisfying the log-Sobolev inequality with constant `2 * C`
(`0 ≤ C`) on `C^1_c(ℝ^d)` and any `(f, g)` satisfying `MemSobolevH1 μ f g`, `f^2 log(f^2)` is
`μ`-integrable and `μ.entropy (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖g x‖ ^ 2 ∂μ`. -/
theorem logSobolev_memSobolevH1_of_hasCompactSupport
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C)
    (hlsi : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      μ.entropy (fun x ↦ u x ^ 2) ≤ 2 * C * ∫ x, ‖gradient u x‖ ^ 2 ∂μ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfg : MemSobolevH1 μ f g) :
    Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ ∧
      μ.entropy (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  obtain ⟨hf_lp, hg_lp, seq, hseq_c1cs, hseq_f, hseq_g⟩ := hfg
  have hseq_lp : ∀ k, MemLp (seq k) 2 μ := fun k ↦
    (memSobolevH1_of_contDiff_hasCompactSupport (μ := μ) (hseq_c1cs k).1 (hseq_c1cs k).2).1
  have hgrad_lp : ∀ k, MemLp (gradient (seq k)) 2 μ := fun k ↦
    (memSobolevH1_of_contDiff_hasCompactSupport (μ := μ) (hseq_c1cs k).1 (hseq_c1cs k).2).2.1
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num) (by norm_num)
      hseq_f).exists_seq_tendsto_ae
  have hseq_f_int : Tendsto (fun k ↦ ∫ x, (seq k x - f x) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      tendsto_integral_norm_sq_of_tendsto_eLpNorm_two (fun k ↦ (hseq_lp k).sub hf_lp) hseq_f
  have hseq_g_int : Tendsto (fun k ↦ ∫ x, ‖gradient (seq k) x - g x‖ ^ 2 ∂μ) atTop (𝓝 0) :=
    tendsto_integral_norm_sq_of_tendsto_eLpNorm_two (fun k ↦ (hgrad_lp k).sub hg_lp) hseq_g
  have h_sq_tend : Tendsto (fun m ↦ ∫ x, seq (ns m) x ^ 2 ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) :=
    (tendsto_integral_sq_of_tendsto_integral_sq_sub hseq_lp hf_lp hseq_f_int).comp
      hns_mono.tendsto_atTop
  have h_grad_tend : Tendsto (fun m ↦ ∫ x, ‖gradient (seq (ns m)) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖g x‖ ^ 2 ∂μ)) :=
    (tendsto_integral_norm_sq_of_tendsto_integral_norm_sq_sub hgrad_lp hg_lp hseq_g_int).comp
      hns_mono.tendsto_atTop
  let e : ℝ := Real.exp (-1)
  have hneg_exp_le : ∀ {u : ℝ}, 0 ≤ u → -e ≤ u * Real.log u := fun hu ↦ by
    have h := entropyDefect_nonneg (Real.exp_pos (-1)) hu
    simp only [entropyDefect_apply, Real.log_exp] at h
    dsimp only [e]; linarith
  let φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun m x ↦ seq (ns m) x ^ 2 * Real.log (seq (ns m) x ^ 2) + e
  let φlim : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x ^ 2 * Real.log (f x ^ 2) + e
  have hφ_nn : ∀ m x, 0 ≤ φ m x := fun m x ↦ by
    dsimp only [φ]; linarith [hneg_exp_le (sq_nonneg (seq (ns m) x))]
  have hφlim_nn : ∀ x, 0 ≤ φlim x := fun x ↦ by
    dsimp only [φlim]; linarith [hneg_exp_le (sq_nonneg (f x))]
  have hφ_meas : ∀ m, AEStronglyMeasurable (φ m) μ := fun m ↦
    ((Real.continuous_mul_log.comp ((hseq_c1cs (ns m)).1.continuous.pow 2)).add
      continuous_const).aestronglyMeasurable
  have hφlim_meas : AEStronglyMeasurable φlim μ :=
    (Real.continuous_mul_log.comp_aestronglyMeasurable
      (hf_lp.aestronglyMeasurable.pow 2)).add aestronglyMeasurable_const
  have h_ae_lim : ∀ᵐ x ∂μ,
      ENNReal.ofReal (φlim x) = liminf (fun m ↦ ENNReal.ofReal (φ m x)) atTop := by
    filter_upwards [hns_ae] with x hx
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_mul_log.continuousAt.tendsto.comp (hx.pow 2)).add
        tendsto_const_nhds)).liminf_eq.symm
  have hfatou : ∫⁻ x, ENNReal.ofReal (φlim x) ∂μ ≤
      liminf (fun m ↦ ∫⁻ x, ENNReal.ofReal (φ m x) ∂μ) atTop :=
    (lintegral_congr_ae h_ae_lim).trans_le
      (lintegral_liminf_le' fun m ↦ (hφ_meas m).aemeasurable.ennreal_ofReal)
  let RHS_m : ℕ → ℝ := fun m ↦
    (∫ x, seq (ns m) x ^ 2 ∂μ) * Real.log (∫ x, seq (ns m) x ^ 2 ∂μ) +
      2 * C * ∫ x, ‖gradient (seq (ns m)) x‖ ^ 2 ∂μ + e
  let RHS_lim : ℝ :=
    (∫ x, f x ^ 2 ∂μ) * Real.log (∫ x, f x ^ 2 ∂μ) + 2 * C * ∫ x, ‖g x‖ ^ 2 ∂μ + e
  have hRHS_lim_nn : 0 ≤ RHS_lim := by
    have h1 := hneg_exp_le (integral_nonneg (μ := μ) fun x ↦ sq_nonneg (f x))
    have h2 : 0 ≤ 2 * C * ∫ x, ‖g x‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    dsimp only [RHS_lim]; linarith
  have hRHS_tend : Tendsto RHS_m atTop (𝓝 RHS_lim) :=
    ((Real.continuous_mul_log.continuousAt.tendsto.comp h_sq_tend).add
      (tendsto_const_nhds.mul h_grad_tend)).add tendsto_const_nhds
  have hm_le : ∀ m, ∫⁻ x, ENNReal.ofReal (φ m x) ∂μ ≤ ENNReal.ofReal (RHS_m m) := fun m ↦ by
    have hint1 := integrable_sq_mul_log_sq_of_hasCompactSupport (μ := μ)
      (hseq_c1cs (ns m)).1 (hseq_c1cs (ns m)).2
    have hφ_int : Integrable (φ m) μ := hint1.add (integrable_const e)
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall (hφ_nn m))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hadd : ∫ x, φ m x ∂μ = ∫ x, seq (ns m) x ^ 2 * Real.log (seq (ns m) x ^ 2) ∂μ + e := by
      dsimp only [φ]
      rw [integral_add hint1 (integrable_const e), integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    have hlsi_m := hlsi (seq (ns m)) (hseq_c1cs (ns m)).1 (hseq_c1cs (ns m)).2
    rw [Measure.entropy_def] at hlsi_m; dsimp only [RHS_m]; linarith
  have hlin_bound : ∫⁻ x, ENNReal.ofReal (φlim x) ∂μ ≤ ENNReal.ofReal RHS_lim :=
    (hfatou.trans (liminf_le_liminf (f := atTop) (Eventually.of_forall hm_le)
      (by isBoundedDefault) (by isBoundedDefault))).trans_eq
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRHS_tend).liminf_eq
  have hφlim_int : Integrable φlim μ :=
    (lintegral_ofReal_ne_top_iff_integrable hφlim_meas (Eventually.of_forall hφlim_nn)).mp
      (hlin_bound.trans_lt ENNReal.ofReal_lt_top).ne
  have hflog : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ := by
    have hsub := hφlim_int.sub (integrable_const e)
    rwa [show φlim - (fun _ ↦ e) = fun x ↦ f x ^ 2 * Real.log (f x ^ 2) by
      ext x; dsimp only [φlim, Pi.sub_apply]; ring] at hsub
  refine ⟨hflog, ?_⟩
  have hint_le : ∫ x, φlim x ∂μ ≤ RHS_lim := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hφlim_nn) hφlim_meas]
    have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_bound
    rwa [ENNReal.toReal_ofReal hRHS_lim_nn] at h_toReal
  have hφ_eq : ∫ x, φlim x ∂μ = ∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂μ + e := by
    dsimp only [φlim]
    rw [integral_add hflog (integrable_const e), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  rw [Measure.entropy_def]; dsimp only [RHS_lim] at hint_le; linarith

end SobolevH1

end MeasureTheory

namespace ProbabilityTheory

open PaperLib.MeasureTheory

/-! ### Part 2: Positive-time $H^1(\mu)$ de Bruijn dissipation and relative-entropy decay -/

section DeBruijnDecay

variable {d : ℕ}

/-- **Positive-time $H^1(\mu)$ de Bruijn dissipation**:
a Markov semigroup `P : ℝ → Kernel ℝ^d ℝ^d` with stationary probability measure `μ` satisfies
positive-time $H^1(\mu)$ de Bruijn dissipation if for every probability measure `ν₀` with
`klDiv ν₀ μ ≠ ⊤`, there exist measurable nonnegative unit-mean `L log L` density profiles
`h : ℝ → ℝ^d → ℝ` and weak-gradient profiles `g : ℝ → ℝ^d → ℝ^d` such that for all `s > 0`,
`P s ∘ₘ ν₀ = μ.withDensity (ofReal ∘ h s)` and `MemSobolevH1 μ (fun x ↦ √(h s x)) (g s)`, and on
every compact positive-time interval `[a, b] ⊆ (0, ∞)` (`0 < a ≤ b`),
`r ↦ (klDiv (P r ∘ₘ ν₀) μ).toReal` is continuous on `[a, b]`, `r ↦ ∫ x, ‖g r x‖^2 ∂μ` is
interval-integrable on `[a, b]`, and `(klDiv (P b ∘ₘ ν₀) μ).toReal - (klDiv (P a ∘ₘ ν₀) μ).toReal`
is at most `-4 * ∫ r in a..b, ∫ x, ‖g r x‖^2 ∂μ`. -/
def HasPositiveTimeDeBruijn
    (P : ℝ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ν₀ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν₀ → klDiv ν₀ μ ≠ ⊤ →
    ∃ (h : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ s > 0, P s ∘ₘ ν₀ = μ.withDensity (fun x ↦ ENNReal.ofReal (h s x)) ∧
        Measurable (h s) ∧ (∀ x, 0 ≤ h s x) ∧ Integrable (h s) μ ∧ ∫ x, h s x ∂μ = 1 ∧
        Integrable (fun x ↦ h s x * Real.log (h s x)) μ ∧
        MemSobolevH1 μ (fun x ↦ √(h s x)) (g s)) ∧
      ∀ a b, 0 < a → a ≤ b →
        ContinuousOn (fun r ↦ (klDiv (P r ∘ₘ ν₀) μ).toReal) (Set.Icc a b) ∧
        IntervalIntegrable (fun r ↦ ∫ x, ‖g r x‖ ^ 2 ∂μ) volume a b ∧
        (klDiv (P b ∘ₘ ν₀) μ).toReal - (klDiv (P a ∘ₘ ν₀) μ).toReal ≤
          -4 * ∫ r in a..b, ∫ x, ‖g r x‖ ^ 2 ∂μ

/-- Characterization of `PaperLib.ProbabilityTheory.HasPositiveTimeDeBruijn`. -/
theorem hasPositiveTimeDeBruijn_iff
    {P : ℝ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    HasPositiveTimeDeBruijn P μ ↔
      ∀ ν₀ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν₀ → klDiv ν₀ μ ≠ ⊤ →
        ∃ (h : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
          (g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          (∀ s > 0, P s ∘ₘ ν₀ = μ.withDensity (fun x ↦ ENNReal.ofReal (h s x)) ∧
            Measurable (h s) ∧ (∀ x, 0 ≤ h s x) ∧ Integrable (h s) μ ∧ ∫ x, h s x ∂μ = 1 ∧
            Integrable (fun x ↦ h s x * Real.log (h s x)) μ ∧
            MemSobolevH1 μ (fun x ↦ √(h s x)) (g s)) ∧
          ∀ a b, 0 < a → a ≤ b →
            ContinuousOn (fun r ↦ (klDiv (P r ∘ₘ ν₀) μ).toReal) (Set.Icc a b) ∧
            IntervalIntegrable (fun r ↦ ∫ x, ‖g r x‖ ^ 2 ∂μ) volume a b ∧
            (klDiv (P b ∘ₘ ν₀) μ).toReal - (klDiv (P a ∘ₘ ν₀) μ).toReal ≤
              -4 * ∫ r in a..b, ∫ x, ‖g r x‖ ^ 2 ∂μ := Iff.rfl

/-- **Sharp $e^{-2\rho t}$ exponential relative-entropy decay** from the logarithmic Sobolev
inequality with constant `2 / ρ` on `H^1(μ)` and positive-time de Bruijn dissipation, valid for
every initial probability measure `ν₀` (including `klDiv ν₀ μ = ⊤`) and every `t ≥ 0`. -/
theorem klDiv_comp_le_two_rho_of_hasPositiveTimeDeBruijn
    {P : ℝ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hP : IsMarkovSemigroup P) (hstat : ∀ s ≥ 0, P s ∘ₘ μ = μ)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t)
    (hlsi : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemSobolevH1 μ f g → μ.entropy (fun x ↦ f x ^ 2) ≤ (2 / ρ) * ∫ x, ‖g x‖ ^ 2 ∂μ)
    (hdb : HasPositiveTimeDeBruijn P μ)
    (ν₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν₀] :
    klDiv (P t ∘ₘ ν₀) μ ≤ ENNReal.ofReal (Real.exp (-2 * ρ * t)) * klDiv ν₀ μ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hP.zero_eq_id]
  by_cases htop : klDiv ν₀ μ = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    exact le_top
  obtain ⟨h, g, hs_prof, hab_diss⟩ := hdb ν₀ inferInstance htop
  have hkl_eq : ∀ s > 0, klDiv (P s ∘ₘ ν₀) μ = ENNReal.ofReal (μ.entropy (h s)) ∧
      (klDiv (P s ∘ₘ ν₀) μ).toReal = μ.entropy (h s) := fun s hs ↦ by
    obtain ⟨hPs, _, hh_nn, hh_int, hh_one, hh_log, _⟩ := hs_prof s hs
    have h1 : klDiv (P s ∘ₘ ν₀) μ = ENNReal.ofReal (μ.entropy (h s)) := by
      rw [hPs]
      exact Measure.klDiv_withDensity_eq_ofReal_entropy
        (Eventually.of_forall hh_nn) hh_int hh_log hh_one
    have hent_nn : 0 ≤ μ.entropy (h s) :=
      Measure.entropy_nonneg (Eventually.of_forall hh_nn) hh_int hh_log
    exact ⟨h1, by rw [h1, ENNReal.toReal_ofReal hent_nn]⟩
  have hbound_pos : ∀ a ∈ Set.Ioo (0 : ℝ) t,
      (klDiv (P t ∘ₘ ν₀) μ).toReal ≤ Real.exp (-2 * ρ * (t - a)) * (klDiv ν₀ μ).toReal := by
    intro a ⟨ha_pos, ha_lt⟩
    have hat : a ≤ t := ha_lt.le
    let D : ℝ → ℝ := fun u ↦ (klDiv (P (a + u) ∘ₘ ν₀) μ).toReal
    have hD_cont : ContinuousOn D (Set.Icc 0 (t - a)) := by
      have h1 := (hab_diss a t ha_pos hat).1
      refine h1.comp (continuous_const.add continuous_id).continuousOn fun u hu ↦ ?_
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hD_ineq : ∀ u v, 0 ≤ u → u ≤ v → v ≤ t - a →
        D v - D u ≤ -(2 * ρ) * ∫ w in u..v, D w := by
      intro u v hu huv _
      have hau_pos : 0 < a + u := by linarith
      have hauv : a + u ≤ a + v := by linarith
      obtain ⟨_, hg_int, hdiss_uv⟩ := hab_diss (a + u) (a + v) hau_pos hauv
      have hD_sub_cont : ContinuousOn (fun r ↦ (klDiv (P r ∘ₘ ν₀) μ).toReal)
          (Set.Icc (a + u) (a + v)) :=
        (hab_diss (a + u) (a + v) hau_pos hauv).1
      have hlsi_int : (2 * ρ) * ∫ r in (a + u)..(a + v), (klDiv (P r ∘ₘ ν₀) μ).toReal ≤
          4 * ∫ r in (a + u)..(a + v), ∫ x, ‖g r x‖ ^ 2 ∂μ := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        have h1_int : IntervalIntegrable
            (fun r ↦ 2 * ρ * (klDiv (P r ∘ₘ ν₀) μ).toReal) volume (a + u) (a + v) :=
          (continuousOn_const.mul
            (hD_sub_cont.mono (by rw [Set.uIcc_of_le hauv]))).intervalIntegrable
        refine intervalIntegral.integral_mono_on hauv h1_int (hg_int.const_mul 4) fun r hr ↦ ?_
        have hr_pos : 0 < r := lt_of_lt_of_le hau_pos hr.1
        obtain ⟨_, _, hh_nn, _, _, _, hh_h1⟩ := hs_prof r hr_pos
        have hlsi_r := hlsi _ _ hh_h1
        have hsq : (fun x ↦ (√(h r x)) ^ 2) = h r := funext fun x ↦ Real.sq_sqrt (hh_nn x)
        rw [hsq, ← (hkl_eq r hr_pos).2] at hlsi_r
        have hmul := mul_le_mul_of_nonneg_left hlsi_r (by positivity : (0 : ℝ) ≤ 2 * ρ)
        have hcancel : (2 * ρ) * ((2 / ρ) * ∫ x, ‖g r x‖ ^ 2 ∂μ) = 4 * ∫ x, ‖g r x‖ ^ 2 ∂μ := by
          field_simp [hρ.ne']; ring
        linarith
      have hshift : ∫ w in u..v, D w = ∫ r in (a + u)..(a + v), (klDiv (P r ∘ₘ ν₀) μ).toReal :=
        intervalIntegral.integral_comp_add_left (fun r ↦ (klDiv (P r ∘ₘ ν₀) μ).toReal) a
      dsimp only [D]
      rw [hshift]
      linarith
    have hgron := le_mul_exp_of_continuousOn_integral_sub_le
      (by positivity : 0 ≤ 2 * ρ) (sub_nonneg.mpr hat) hD_cont hD_ineq
    dsimp only [D] at hgron
    rw [add_sub_cancel, add_zero] at hgron
    have hPa_markov : IsMarkovKernel (P a) := hP.isMarkovKernel ha_pos.le
    have hdpi : klDiv (P a ∘ₘ ν₀) μ ≤ klDiv ν₀ μ := by
      calc klDiv (P a ∘ₘ ν₀) μ
          = klDiv (P a ∘ₘ ν₀) (P a ∘ₘ μ) := by rw [hstat a ha_pos.le]
        _ ≤ klDiv ν₀ μ := klDiv_comp_right_le ν₀ μ (P a)
    have hdpi_real : (klDiv (P a ∘ₘ ν₀) μ).toReal ≤ (klDiv ν₀ μ).toReal :=
      ENNReal.toReal_mono htop hdpi
    have hexp_eq : -(2 * ρ) * (t - a) = -2 * ρ * (t - a) := by ring
    rw [hexp_eq] at hgron
    exact hgron.trans (mul_le_mul_of_nonneg_left hdpi_real (Real.exp_pos _).le)
  have htend_rhs : Tendsto (fun a : ℝ ↦ Real.exp (-2 * ρ * (t - a)) * (klDiv ν₀ μ).toReal)
      (𝓝[>] 0) (𝓝 (Real.exp (-2 * ρ * t) * (klDiv ν₀ μ).toReal)) := by
    have hcont : Continuous (fun a : ℝ ↦ Real.exp (-2 * ρ * (t - a)) * (klDiv ν₀ μ).toReal) := by
      fun_prop
    have ht0 := (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [sub_zero] using ht0
  have hnev : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (klDiv (P t ∘ₘ ν₀) μ).toReal ≤ Real.exp (-2 * ρ * (t - a)) * (klDiv ν₀ μ).toReal := by
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with a ha
    exact hbound_pos a ha
  have hlim_real : (klDiv (P t ∘ₘ ν₀) μ).toReal ≤
      Real.exp (-2 * ρ * t) * (klDiv ν₀ μ).toReal :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs hev
  rw [(hkl_eq t ht_pos).1, ← (hkl_eq t ht_pos).2, ← ENNReal.ofReal_toReal htop,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hlim_real

/-- **Exponential relative-entropy decay** (`e^{-ρ t}` bound) from the logarithmic Sobolev
inequality with constant `2 / ρ` on `H^1(μ)` and positive-time de Bruijn dissipation. -/
theorem klDiv_comp_le_of_hasPositiveTimeDeBruijn
    {P : ℝ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hP : IsMarkovSemigroup P) (hstat : ∀ s ≥ 0, P s ∘ₘ μ = μ)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t)
    (hlsi : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemSobolevH1 μ f g → μ.entropy (fun x ↦ f x ^ 2) ≤ (2 / ρ) * ∫ x, ‖g x‖ ^ 2 ∂μ)
    (hdb : HasPositiveTimeDeBruijn P μ)
    (ν₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν₀] :
    klDiv (P t ∘ₘ ν₀) μ ≤ ENNReal.ofReal (Real.exp (-ρ * t)) * klDiv ν₀ μ := by
  refine (klDiv_comp_le_two_rho_of_hasPositiveTimeDeBruijn hP hstat hρ ht hlsi hdb ν₀).trans ?_
  have hexp : Real.exp (-2 * ρ * t) ≤ Real.exp (-ρ * t) := Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hexp) zero_le

end DeBruijnDecay

/-! ### Part 3: Initial-time square-root regularity counterexample -/

section InitialRegularityCounterexample

/-- **Failure of $t = 0$ square-root Sobolev regularity for finite-entropy step densities**:
on `EuclideanSpace ℝ (Fin 1)`, let `μ` be the uniform probability measure on `(-1, 1)` and let
`h₀(x) = 2 * 1_{(0, 1)}(x 0)`. Then `ν₀ = μ.withDensity (ofReal ∘ h₀)` is a probability measure
with finite Kullback–Leibler divergence `klDiv ν₀ μ = ofReal (log 2) < ⊤`, yet there exists
**no** `g` satisfying `MemSobolevH1 μ (fun x ↦ √(h₀ x)) g`. -/
theorem exists_klDiv_lt_top_and_not_memSobolevH1_sqrt :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (h₀ : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsProbabilityMeasure μ ∧ Measurable h₀ ∧ (∀ x, 0 ≤ h₀ x) ∧ ∫ x, h₀ x ∂μ = 1 ∧
        klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (h₀ x))) μ = ENNReal.ofReal (Real.log 2) ∧
        ¬ ∃ g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
            MemSobolevH1 μ (fun x ↦ √(h₀ x)) g := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans
      (LinearEquiv.funUnique (Fin 1) ℝ ℝ)).isometryOfInner fun x y ↦ by
      simp [PiLp.inner_apply]
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  let S : Set (EuclideanSpace ℝ (Fin 1)) := e ⁻¹' Set.Ioo (-1 : ℝ) 1
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (volume.restrict S).withDensity (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ))
  let h₀R : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ))
  let h₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ h₀R (e x)
  have hh₀R_meas : Measurable h₀R := measurable_const.indicator measurableSet_Ioo
  have hh₀_meas : Measurable h₀ := hh₀R_meas.comp e.continuous.measurable
  have hh₀R_nn : ∀ t, 0 ≤ h₀R t := fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_two) t
  have hh₀_nn : ∀ x, 0 ≤ h₀ x := fun x ↦ hh₀R_nn (e x)
  have hvol_Ioo : ∀ a b : ℝ, a ≤ b →
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (e ⁻¹' Set.Ioo a b) =
        ENNReal.ofReal (b - a) := fun a b _ ↦ by
    rw [he_mp.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
  have hμ_univ : μ Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const,
      Measure.restrict_apply_univ, hvol_Ioo (-1) 1 (by norm_num),
      show (1 : ℝ) - (-1) = 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hμ_prob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hmap_S : Measure.map e (volume.restrict S) =
      (volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1) := by
    ext A hA
    rw [Measure.map_apply e.continuous.measurable hA,
      Measure.restrict_apply (hA.preimage e.continuous.measurable),
      Measure.restrict_apply hA]
    change (volume : Measure _) (e ⁻¹' A ∩ e ⁻¹' Set.Ioo (-1 : ℝ) 1) = _
    rw [← Set.preimage_inter,
      he_mp.measure_preimage (hA.inter measurableSet_Ioo).nullMeasurableSet]
  have hμ_int_eq : ∀ φ : EuclideanSpace ℝ (Fin 1) → ℝ,
      ∫ x, φ x ∂μ = (1 / 2 : ℝ) * ∫ t in Set.Ioo (-1 : ℝ) 1, φ (e.symm t) := fun φ ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul measurable_const
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
    rw [integral_const_mul]
    congr 1
    rw [← hmap_S]
    have hme : MeasurableEmbedding e := e.toHomeomorph.isClosedEmbedding.measurableEmbedding
    rw [hme.integral_map]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
  have hh₀R_le : ∀ t, ‖h₀R t‖ ≤ 2 := fun t ↦ by
    rw [Real.norm_of_nonneg (hh₀R_nn t)]
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1 <;> simp [h₀R, ht]
  have hh₀_int : Integrable h₀ μ :=
    Integrable.of_bound hh₀_meas.aestronglyMeasurable 2
      (Eventually.of_forall fun x ↦ hh₀R_le (e x))
  have hh₀_one : ∫ x, h₀ x ∂μ = 1 := by
    rw [hμ_int_eq]
    have hcongr : (fun t : ℝ ↦ h₀ (e.symm t)) = h₀R := funext fun t ↦ by simp [h₀]
    rw [hcongr, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      show Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (-1 : ℝ) 1 = Set.Ioo 0 1 from
        Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo (by norm_num) le_rfl),
      setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]
    norm_num
  have hh₀_log_int : Integrable (fun x ↦ h₀ x * Real.log (h₀ x)) μ := by
    refine Integrable.of_bound
      (hh₀_meas.mul (Real.measurable_log.comp hh₀_meas)).aestronglyMeasurable
      (2 * Real.log 2) (Eventually.of_forall fun x ↦ ?_)
    dsimp only [h₀, h₀R]
    by_cases ht : e x ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht,
        Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.log_nonneg one_le_two))]
    · rw [Set.indicator_of_notMem ht, zero_mul, norm_zero]
      exact mul_nonneg zero_le_two (Real.log_nonneg one_le_two)
  have hkl : klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (h₀ x))) μ =
      ENNReal.ofReal (Real.log 2) := by
    rw [Measure.klDiv_withDensity_eq_ofReal_entropy
      (Eventually.of_forall hh₀_nn) hh₀_int hh₀_log_int hh₀_one]
    congr 1
    rw [Measure.entropy_def, hh₀_one, Real.log_one, mul_zero, sub_zero, hμ_int_eq]
    have hcongr : (fun t : ℝ ↦ h₀ (e.symm t) * Real.log (h₀ (e.symm t))) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ 2 * Real.log 2) := funext fun t ↦ by
      dsimp only [h₀, h₀R]
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1 <;> simp [ht, Set.indicator]
    rw [hcongr, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      show Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (-1 : ℝ) 1 = Set.Ioo 0 1 from
        Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo (by norm_num) le_rfl),
      setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]
    ring
  refine ⟨μ, h₀, hμ_prob, hh₀_meas, hh₀_nn, hh₀_one, hkl, ?_⟩
  rintro ⟨g, hsqrt_mu_lp, hg_lp, seq, hseq_c1cs, hseq_f, hseq_g⟩
  have hμ_fin : IsFiniteMeasure μ := ⟨hμ_prob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  have hseq_lp : ∀ k, MemLp (seq k) 2 μ := fun k ↦
    (@memSobolevH1_of_contDiff_hasCompactSupport 1 μ hμ_fin
      (seq k) (hseq_c1cs k).1 (hseq_c1cs k).2).left
  have hgrad_lp : ∀ k, MemLp (gradient (seq k)) 2 μ := fun k ↦
    (@memSobolevH1_of_contDiff_hasCompactSupport 1 μ hμ_fin
      (seq k) (hseq_c1cs k).1 (hseq_c1cs k).2).right.left
  have hseq_f_int : Tendsto (fun k ↦ ∫ x, (seq k x - √(h₀ x)) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      tendsto_integral_norm_sq_of_tendsto_eLpNorm_two
        (fun k ↦ (hseq_lp k).sub hsqrt_mu_lp) hseq_f
  have hseq_g_int : Tendsto (fun k ↦ ∫ x, ‖gradient (seq k) x - g x‖ ^ 2 ∂μ) atTop (𝓝 0) :=
    tendsto_integral_norm_sq_of_tendsto_eLpNorm_two (fun k ↦ (hgrad_lp k).sub hg_lp) hseq_g
  have hfin_Ioo : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let gR : ℝ → ℝ := fun t ↦ e (g (e.symm t))
  have hgR_lp : MemLp gR 2 ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := by
    have hg_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) μ := hg_lp.norm.integrable_sq
    rw [integrable_withDensity_iff_integrable_smul' measurable_const
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hg_sq
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul] at hg_sq
    have hg_vol : Integrable (fun x ↦ ‖g x‖ ^ 2) (volume.restrict S) := by
      simpa using hg_sq.const_mul 2
    have hg_meas_μ : AEStronglyMeasurable g μ := hg_lp.aestronglyMeasurable
    have hμ_eq_smul : μ = ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict S :=
      withDensity_const (ENNReal.ofReal (1 / 2 : ℝ))
    have hac : volume.restrict S ≪ μ := by
      intro A hA
      rw [hμ_eq_smul, smul_apply, smul_eq_mul] at hA
      exact (mul_eq_zero.mp hA).resolve_left
        ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne')
    have hg_vol_meas : AEStronglyMeasurable g (volume.restrict S) := hg_meas_μ.mono_ac hac
    have hme : MeasurableEmbedding e := e.toHomeomorph.isClosedEmbedding.measurableEmbedding
    have hg_symm_meas : AEStronglyMeasurable (fun t ↦ g (e.symm t))
        ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := by
      rw [← hmap_S]
      refine (hme.aestronglyMeasurable_map_iff).mpr ?_
      exact hg_vol_meas.congr (Eventually.of_forall fun x ↦ by simp)
    have hgR_meas : AEStronglyMeasurable gR
        ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) :=
      e.continuous.comp_aestronglyMeasurable hg_symm_meas
    have hgR_sq : Integrable (fun t ↦ gR t ^ 2)
        ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := by
      rw [← hmap_S, hme.integrable_map_iff]
      refine hg_vol.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_apply, gR]
      rw [LinearIsometryEquiv.symm_apply_apply, ← sq_abs (e (g x)), ← Real.norm_eq_abs, e.norm_map]
    exact (memLp_two_iff_integrable_sq hgR_meas).mpr hgR_sq
  have htest : ∀ m : ℕ, √2 ≤
      (∫ t in Set.Ioo (-1 : ℝ) 1, gR t ^ 2) ^ (1 / 2 : ℝ) *
        (2 / ((m : ℝ) + 2)) ^ (1 / 2 : ℝ) := by
    intro m
    let r : ℝ := 1 / ((m : ℝ) + 2)
    have hr_pos : 0 < r := by positivity
    have hr_lt1 : r < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    let ψ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
    have hψ_c1 : ContDiff ℝ 1 ψ := ψ.contDiff
    have hψ_dcont : Continuous (deriv ψ) := hψ_c1.continuous_deriv le_rfl
    have hψ_zero_outside : ∀ t : ℝ, r ≤ |t| → ψ t = 0 := fun t ht ↦ by
      refine ψ.zero_of_le_dist ?_
      rwa [Real.dist_eq, sub_zero]
    have hψ_neg1 : ψ (-1) = 0 := hψ_zero_outside (-1) (by rw [abs_neg, abs_one]; exact hr_lt1.le)
    have hψ_pos1 : ψ 1 = 0 := hψ_zero_outside 1 (by rw [abs_one]; exact hr_lt1.le)
    have hψ_zero : ψ 0 = 1 :=
      ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr_pos).le)
    have hftc_k : ∀ k : ℕ,
        ∫ t in Set.Ioo (-1 : ℝ) 1, seq k (e.symm t) * deriv ψ t =
          -∫ t in Set.Ioo (-1 : ℝ) 1, e (gradient (seq k) (e.symm t)) * ψ t := by
      intro k
      let φk : ℝ → ℝ := fun t ↦ seq k (e.symm t)
      have hφk_c1 : ContDiff ℝ 1 φk := (hseq_c1cs k).1.comp e.symm.contDiff
      have hderiv_φk : ∀ t : ℝ, deriv φk t = e (gradient (seq k) (e.symm t)) := fun t ↦ by
        have h1 : HasFDerivAt (seq k) (fderiv ℝ (seq k) (e.symm t)) (e.symm t) :=
          ((hseq_c1cs k).1.differentiable one_ne_zero (e.symm t)).hasFDerivAt
        have h2 : HasDerivAt e.symm (e.symm 1) t := by
          simpa using e.symm.toContinuousLinearMap.hasFDerivAt.hasDerivAt
        have hcomp : HasDerivAt φk (fderiv ℝ (seq k) (e.symm t) (e.symm 1)) t :=
          h1.comp_hasDerivAt t h2
        rw [hcomp.deriv, ← inner_gradient_left]
        have hiso := e.inner_map_map (gradient (seq k) (e.symm t)) (e.symm 1)
        simp only [LinearIsometryEquiv.apply_symm_apply, RCLike.inner_apply, conj_trivial] at hiso
        linarith
      have hprod_deriv : ∀ t : ℝ,
          HasDerivAt (fun u ↦ φk u * ψ u)
            (e (gradient (seq k) (e.symm t)) * ψ t + φk t * deriv ψ t) t := fun t ↦ by
        have hd1 : HasDerivAt φk (e (gradient (seq k) (e.symm t))) t :=
          hderiv_φk t ▸ (hφk_c1.differentiable one_ne_zero t).hasDerivAt
        have hd2 : HasDerivAt ψ (deriv ψ t) t := (hψ_c1.differentiable one_ne_zero t).hasDerivAt
        exact hd1.mul hd2
      have hcont1 : Continuous (fun t ↦ e (gradient (seq k) (e.symm t)) * ψ t) := by
        have hgc : Continuous (gradient (seq k)) :=
          (InnerProductSpace.toDual ℝ _).symm.continuous.comp
            ((hseq_c1cs k).1.continuous_fderiv one_ne_zero)
        exact (e.continuous.comp (hgc.comp e.symm.continuous)).mul hψ_c1.continuous
      have hcont2 : Continuous (fun t ↦ φk t * deriv ψ t) := hφk_c1.continuous.mul hψ_dcont
      have hint_sum := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (-1 : ℝ)) (b := 1) (fun t _ ↦ hprod_deriv t)
        ((hcont1.add hcont2).intervalIntegrable (-1) 1)
      rw [hψ_pos1, hψ_neg1, mul_zero, mul_zero, sub_self,
        intervalIntegral.integral_add (hcont1.intervalIntegrable _ _)
          (hcont2.intervalIntegrable _ _),
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hint_sum
      linarith
    obtain ⟨B_dψ, hB_dψ⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hψ_dcont.continuousOn
    have hψ_lp : MemLp ψ 2 ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) :=
      MemLp.of_bound hψ_c1.continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (ψ.nonneg' t)]; exact ψ.le_one)
    have hdψ_lp : MemLp (deriv ψ) 2 ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := by
      refine MemLp.of_bound hψ_dcont.aestronglyMeasurable B_dψ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hB_dψ t (Set.Ioo_subset_Icc_self ht)
    have hsqrt_lp : MemLp (fun t ↦ √(h₀ (e.symm t))) 2
        ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := by
      refine MemLp.of_bound ((Real.continuous_sqrt.measurable.comp
        (hh₀_meas.comp e.symm.continuous.measurable)).aestronglyMeasurable) 2
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.mpr ⟨zero_le_two,
        (Real.le_norm_self _).trans ((hh₀R_le t).trans (by norm_num))⟩
    have htend_lhs : Tendsto
        (fun k ↦ ∫ t in Set.Ioo (-1 : ℝ) 1, seq k (e.symm t) * deriv ψ t)
        atTop (𝓝 (∫ t in Set.Ioo (-1 : ℝ) 1, √(h₀ (e.symm t)) * deriv ψ t)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let C_dψ : ℝ := (∫ t in Set.Ioo (-1 : ℝ) 1, ‖deriv ψ t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + 1
      have hC_pos : 0 < C_dψ :=
        add_pos_of_nonneg_of_pos
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
          zero_lt_one
      have h_f2 : Tendsto (fun k ↦ 2 * ∫ x, (seq k x - √(h₀ x)) ^ 2 ∂μ) atTop (𝓝 0) := by
        simpa using hseq_f_int.const_mul 2
      rw [Metric.tendsto_atTop] at h_f2
      obtain ⟨N, hN⟩ := h_f2 ((ε / C_dψ) ^ 2) (by positivity)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hk_bd := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg zero_le_two
        (integral_nonneg fun _ ↦ sq_nonneg _))] at hk_bd
      have hdiff_eq : 2 * ∫ x, (seq k x - √(h₀ x)) ^ 2 ∂μ =
          ∫ t in Set.Ioo (-1 : ℝ) 1, ‖seq k (e.symm t) - √(h₀ (e.symm t))‖ ^ (2 : ℝ) := by
        rw [hμ_int_eq, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [hdiff_eq] at hk_bd
      obtain ⟨M_k, hM_k⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        ((hseq_c1cs k).1.continuous.comp e.symm.continuous).continuousOn
      have hseq_k_lp : MemLp (fun t ↦ seq k (e.symm t)) 2
          ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := by
        refine MemLp.of_bound (((hseq_c1cs k).1.continuous.comp
          e.symm.continuous).aestronglyMeasurable) M_k ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hM_k t (Set.Ioo_subset_Icc_self ht)
      have hsub_lp : MemLp (fun t ↦ seq k (e.symm t) - √(h₀ (e.symm t))) (ENNReal.ofReal 2)
          ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := by
        have h2 := hseq_k_lp.sub hsqrt_lp
        rwa [ENNReal.ofReal_ofNat]
      have hdψ_lp' : MemLp (deriv ψ) (ENNReal.ofReal 2)
          ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := by simpa using hdψ_lp
      have hf1_int : Integrable (fun t ↦ seq k (e.symm t) * deriv ψ t)
          ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := hseq_k_lp.integrable_mul hdψ_lp
      have hf2_int : Integrable (fun t ↦ √(h₀ (e.symm t)) * deriv ψ t)
          ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := hsqrt_lp.integrable_mul hdψ_lp
      rw [Real.dist_eq, ← integral_sub hf1_int hf2_int]
      have hrew : (fun t ↦ seq k (e.symm t) * deriv ψ t - √(h₀ (e.symm t)) * deriv ψ t) =
          fun t ↦ (seq k (e.symm t) - √(h₀ (e.symm t))) * deriv ψ t :=
        funext fun t ↦ (sub_mul _ _ _).symm
      rw [hrew]
      have habs_le : |∫ t in Set.Ioo (-1 : ℝ) 1,
          (seq k (e.symm t) - √(h₀ (e.symm t))) * deriv ψ t| ≤
          ∫ t in Set.Ioo (-1 : ℝ) 1,
            ‖seq k (e.symm t) - √(h₀ (e.symm t))‖ * ‖deriv ψ t‖ :=
        abs_integral_le_integral_abs.trans
          (setIntegral_mono_on (hseq_k_lp.sub hsqrt_lp |>.integrable_mul hdψ_lp).abs
            ((hseq_k_lp.sub hsqrt_lp).norm.integrable_mul hdψ_lp.norm) measurableSet_Ioo
            fun t _ ↦ by rw [abs_mul]; rfl)
      have hhold := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hsub_lp hdψ_lp'
      have hsq_lt : (∫ t in Set.Ioo (-1 : ℝ) 1,
          ‖seq k (e.symm t) - √(h₀ (e.symm t))‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) < ε / C_dψ := by
        have h1 := Real.rpow_lt_rpow
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hk_bd
          (by positivity : (0 : ℝ) < 1 / 2)
        rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h1
      have hle_C : (∫ t in Set.Ioo (-1 : ℝ) 1, ‖deriv ψ t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ C_dψ := by
        dsimp only [C_dψ]; linarith
      have hprod_lt : (∫ t in Set.Ioo (-1 : ℝ) 1,
          ‖seq k (e.symm t) - √(h₀ (e.symm t))‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫ t in Set.Ioo (-1 : ℝ) 1, ‖deriv ψ t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) < ε := by
        calc _ ≤ (∫ t in Set.Ioo (-1 : ℝ) 1,
              ‖seq k (e.symm t) - √(h₀ (e.symm t))‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * C_dψ :=
            mul_le_mul_of_nonneg_left hle_C
              (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
          _ < (ε / C_dψ) * C_dψ := mul_lt_mul_of_pos_right hsq_lt hC_pos
          _ = ε := div_mul_cancel₀ ε hC_pos.ne'
      exact (habs_le.trans hhold).trans_lt hprod_lt
    have htend_rhs : Tendsto
        (fun k ↦ -∫ t in Set.Ioo (-1 : ℝ) 1, e (gradient (seq k) (e.symm t)) * ψ t)
        atTop (𝓝 (-∫ t in Set.Ioo (-1 : ℝ) 1, gR t * ψ t)) := by
      refine Tendsto.neg ?_
      rw [Metric.tendsto_atTop]; intro ε hε
      let C_ψ : ℝ := (∫ t in Set.Ioo (-1 : ℝ) 1, ‖ψ t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + 1
      have hC_pos : 0 < C_ψ :=
        add_pos_of_nonneg_of_pos
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
          zero_lt_one
      have h_g2 : Tendsto (fun k ↦ 2 * ∫ x, ‖gradient (seq k) x - g x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
        simpa using hseq_g_int.const_mul 2
      rw [Metric.tendsto_atTop] at h_g2
      obtain ⟨N, hN⟩ := h_g2 ((ε / C_ψ) ^ 2) (by positivity)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hk_bd := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg zero_le_two
        (integral_nonneg fun _ ↦ sq_nonneg _))] at hk_bd
      have hdiff_eq : 2 * ∫ x, ‖gradient (seq k) x - g x‖ ^ 2 ∂μ =
          ∫ t in Set.Ioo (-1 : ℝ) 1, ‖e (gradient (seq k) (e.symm t)) - gR t‖ ^ (2 : ℝ) := by
        rw [hμ_int_eq, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        dsimp only [gR]
        rw [← map_sub, Real.rpow_two, e.norm_map]
      rw [hdiff_eq] at hk_bd
      have hgc : Continuous (gradient (seq k)) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((hseq_c1cs k).1.continuous_fderiv one_ne_zero)
      obtain ⟨M_g, hM_g⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        (e.continuous.comp (hgc.comp e.symm.continuous)).continuousOn
      have hgk_lp : MemLp (fun t ↦ e (gradient (seq k) (e.symm t))) 2
          ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := by
        refine MemLp.of_bound (e.continuous.comp (hgc.comp e.symm.continuous)).aestronglyMeasurable
          M_g ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact hM_g t (Set.Ioo_subset_Icc_self ht)
      have hsub_lp : MemLp (fun t ↦ e (gradient (seq k) (e.symm t)) - gR t) (ENNReal.ofReal 2)
          ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := by
        have h2 := hgk_lp.sub hgR_lp
        rwa [ENNReal.ofReal_ofNat]
      have hψ_lp' : MemLp ψ (ENNReal.ofReal 2)
          ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := by simpa using hψ_lp
      have hg1_int : Integrable (fun t ↦ e (gradient (seq k) (e.symm t)) * ψ t)
          ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := hgk_lp.integrable_mul hψ_lp
      have hg2_int : Integrable (fun t ↦ gR t * ψ t)
          ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := hgR_lp.integrable_mul hψ_lp
      rw [Real.dist_eq, ← integral_sub hg1_int hg2_int]
      have hrew : (fun t ↦ e (gradient (seq k) (e.symm t)) * ψ t - gR t * ψ t) =
          fun t ↦ (e (gradient (seq k) (e.symm t)) - gR t) * ψ t :=
        funext fun t ↦ (sub_mul _ _ _).symm
      rw [hrew]
      have habs_le : |∫ t in Set.Ioo (-1 : ℝ) 1,
          (e (gradient (seq k) (e.symm t)) - gR t) * ψ t| ≤
          ∫ t in Set.Ioo (-1 : ℝ) 1,
            ‖e (gradient (seq k) (e.symm t)) - gR t‖ * ‖ψ t‖ :=
        abs_integral_le_integral_abs.trans
          (setIntegral_mono_on (hgk_lp.sub hgR_lp |>.integrable_mul hψ_lp).abs
            ((hgk_lp.sub hgR_lp).norm.integrable_mul hψ_lp.norm) measurableSet_Ioo
            fun t _ ↦ by rw [abs_mul]; rfl)
      have hhold := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hsub_lp hψ_lp'
      have hsq_lt : (∫ t in Set.Ioo (-1 : ℝ) 1,
          ‖e (gradient (seq k) (e.symm t)) - gR t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) < ε / C_ψ := by
        have h1 := Real.rpow_lt_rpow
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hk_bd
          (by positivity : (0 : ℝ) < 1 / 2)
        rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h1
      have hle_C : (∫ t in Set.Ioo (-1 : ℝ) 1, ‖ψ t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ C_ψ := by
        dsimp only [C_ψ]; linarith
      have hprod_lt : (∫ t in Set.Ioo (-1 : ℝ) 1,
          ‖e (gradient (seq k) (e.symm t)) - gR t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫ t in Set.Ioo (-1 : ℝ) 1, ‖ψ t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) < ε := by
        calc _ ≤ (∫ t in Set.Ioo (-1 : ℝ) 1,
              ‖e (gradient (seq k) (e.symm t)) - gR t‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * C_ψ :=
            mul_le_mul_of_nonneg_left hle_C
              (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
          _ < (ε / C_ψ) * C_ψ := mul_lt_mul_of_pos_right hsq_lt hC_pos
          _ = ε := div_mul_cancel₀ ε hC_pos.ne'
      exact (habs_le.trans hhold).trans_lt hprod_lt
    have hibp_lim : ∫ t in Set.Ioo (-1 : ℝ) 1, √(h₀ (e.symm t)) * deriv ψ t =
        -∫ t in Set.Ioo (-1 : ℝ) 1, gR t * ψ t :=
      tendsto_nhds_unique htend_lhs (by simpa only [← hftc_k] using htend_rhs)
    have hlhs_val : ∫ t in Set.Ioo (-1 : ℝ) 1, √(h₀ (e.symm t)) * deriv ψ t = -√2 := by
      have hcongr : (fun t : ℝ ↦ √(h₀ (e.symm t)) * deriv ψ t) =
          (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ √2 * deriv ψ t) := funext fun t ↦ by
        dsimp only [h₀, h₀R]
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
        · simp [Set.indicator_of_mem ht]
        · simp [Set.indicator_of_notMem ht]
      rw [hcongr, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        show Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (-1 : ℝ) 1 = Set.Ioo 0 1 from
          Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo (by norm_num) le_rfl),
        integral_const_mul, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (hψ_c1.differentiable one_ne_zero t).hasDerivAt)
          (hψ_dcont.intervalIntegrable 0 1),
        hψ_pos1, hψ_zero]
      ring
    have hgψ_eq : √2 = ∫ t in Set.Ioo (-1 : ℝ) 1, gR t * ψ t := by linarith
    have hgR_lp' : MemLp gR (ENNReal.ofReal 2)
        ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := by simpa using hgR_lp
    have hψ_lp' : MemLp ψ (ENNReal.ofReal 2)
        ((volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)) := by simpa using hψ_lp
    have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hgR_lp' hψ_lp'
    have hψ_sq_le : ∫ t in Set.Ioo (-1 : ℝ) 1, ‖ψ t‖ ^ (2 : ℝ) ≤ 2 * r := by
      have hind_le : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
          ‖ψ t‖ ^ (2 : ℝ) ≤ (Set.Ioo (-r) r).indicator (fun _ ↦ (1 : ℝ)) t := fun t _ ↦ by
        rw [Real.rpow_two, Real.norm_of_nonneg (ψ.nonneg' t)]
        by_cases ht_r : t ∈ Set.Ioo (-r) r
        · rw [Set.indicator_of_mem ht_r]
          nlinarith [ψ.nonneg' t, ψ.le_one (x := t)]
        · have habs : r ≤ |t| := by
            rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht_r
            rcases ht_r with h1 | h2
            · exact le_abs.mpr (Or.inr (by linarith))
            · exact le_abs.mpr (Or.inl h2)
          rw [Set.indicator_of_notMem ht_r, hψ_zero_outside t habs]; norm_num
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (-1 : ℝ) 1) volume :=
        integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      refine (setIntegral_mono_on ?_
        (hconst_int.indicator measurableSet_Ioo) measurableSet_Ioo hind_le).trans ?_
      · refine (Continuous.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
        exact (hψ_c1.continuous.norm).rpow_const (fun _ ↦ Or.inr zero_le_two)
      · rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          show Set.Ioo (-r) r ∩ Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-r) r from
            Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo (by linarith) hr_lt1.le),
          setIntegral_const, Real.volume_real_Ioo_of_le (by linarith)]
        simp only [smul_eq_mul]; linarith
    have hg_rpow_eq : ∫ t in Set.Ioo (-1 : ℝ) 1, ‖gR t‖ ^ (2 : ℝ) =
        ∫ t in Set.Ioo (-1 : ℝ) 1, gR t ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hcs_step : ∫ t in Set.Ioo (-1 : ℝ) 1, gR t * ψ t ≤
        ∫ t in Set.Ioo (-1 : ℝ) 1, ‖gR t‖ * ‖ψ t‖ :=
      setIntegral_mono_on (hgR_lp.integrable_mul hψ_lp)
        (hgR_lp.norm.integrable_mul hψ_lp.norm) measurableSet_Ioo
        fun t _ ↦ le_trans (le_abs_self _) (by rw [abs_mul]; rfl)
    rw [hgψ_eq]
    refine (hcs_step.trans hholder).trans ?_
    rw [hg_rpow_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)
    rw [show (2 : ℝ) / ((m : ℝ) + 2) = 2 * r by dsimp [r]; ring]
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hψ_sq_le (by positivity)
  have htend_zero : Tendsto
      (fun m : ℕ ↦ (∫ t in Set.Ioo (-1 : ℝ) 1, gR t ^ 2) ^ (1 / 2 : ℝ) *
        (2 / ((m : ℝ) + 2)) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun m : ℕ ↦ 2 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrp : Tendsto (fun m : ℕ ↦ (2 / ((m : ℝ) + 2)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by positivity)
      rw [← h0]
      exact (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp
        hdiv
    have hmul :=
      (tendsto_const_nhds (x := (∫ t in Set.Ioo (-1 : ℝ) 1, gR t ^ 2) ^ (1 / 2 : ℝ))).mul hrp
    simpa only [mul_zero] using hmul
  have hle0 : √2 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend_zero
    (Eventually.of_forall htest)
  linarith [Real.sqrt_pos.mpr zero_lt_two]

end InitialRegularityCounterexample

end ProbabilityTheory

end PaperLib
