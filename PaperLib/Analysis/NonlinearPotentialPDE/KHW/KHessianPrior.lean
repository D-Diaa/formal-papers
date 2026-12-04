/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.MaximumPrinciple
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.EvansKrylov
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.HolderCompact
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianOp

import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KrylovHarnack
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform $C^{2,\alpha}$ A Priori Estimates for the Whole-Space $k$-Hessian Equation

Establishes second-difference integral identities and uniform $C^0$, $C^1$, $C^2$, compact-cone,
and Evans–Krylov $C^{2,\alpha_0}$ a priori estimates along the whole-space continuity family
$$
F_k\bigl(D^2 u(x) + (\varepsilon - c(x) u(x) + t q(x)) I\bigr) =
  (1 - t) \binom{N}{k}^{1/k} \varepsilon + t f(x), \qquad t \in [0, 1], \quad x \in \mathbb{R}^N.
$$

## Main declarations

* `TauCeti.PDE.second_diff_eq_double_integral`,
  `TauCeti.PDE.abs_second_diff_le_of_hessian_dir_le`,
  `TauCeti.PDE.hessian_dir_le_of_second_diff_le`,
  `TauCeti.PDE.lipschitz_and_second_diff_of_contDiff_two`.
* `TauCeti.PDE.uniform_c2_apriori_kHessian`,
  `TauCeti.PDE.exists_uniform_c2alpha_apriori_kHessian`.

## Source correspondence

* D. A. Labutin (2002), Duke Math. J. 111, 1–49; N. C. Phuc & I. E. Verbitsky (2008),
  Ann. of Math. 168, 859–914.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped Matrix Matrix.Norms.Operator NNReal

namespace TauCeti.PDE

/-! ### 1. Second-Difference Integral Representation and Hessian Convergence -/

section SecondDifference

variable {N : ℕ}

/-- Integral representation of the symmetric second difference of a `C²` function along any
direction `γ`:
`u(x + h γ) - 2 u(x) + u(x - h γ) = ∫ s in 0..h, ∫ r in (-s)..s, γᵀ D²u(x + r γ) γ`. -/
theorem second_diff_eq_double_integral {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (x γ : EuclideanSpace ℝ (Fin N)) (h : ℝ) :
    u (x + h • γ) - 2 * u x + u (x - h • γ) =
      ∫ s in (0 : ℝ)..h, ∫ r in (-s)..s,
        γ.ofLp ⬝ᵥ (euclidHessian u (x + r • γ) *ᵥ γ.ofLp) := by
  let g : ℝ → ℝ := fun r ↦ u (x + r • γ)
  let g' : ℝ → ℝ := fun r ↦ fderiv ℝ u (x + r • γ) γ
  let g'' : ℝ → ℝ := fun r ↦ fderiv ℝ (fderiv ℝ u) (x + r • γ) γ γ
  have hline : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ x + t • γ) γ r := fun r ↦ by
    have h0 := ((hasDerivAt_id r).smul_const γ).const_add x
    rw [one_smul] at h0
    exact h0
  have hg_deriv : ∀ r : ℝ, HasDerivAt g (g' r) r := fun r ↦
    ((hu.differentiable two_ne_zero (x + r • γ)).hasFDerivAt).comp_hasDerivAt r (hline r)
  have hg'_deriv : ∀ r : ℝ, HasDerivAt g' (g'' r) r := fun r ↦ by
    have hfd : ContDiff ℝ 1 (fderiv ℝ u) := ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2
    have h1 := ((hfd.differentiable one_ne_zero (x + r • γ)).hasFDerivAt).comp_hasDerivAt r
      (hline r)
    exact ((ContinuousLinearMap.apply ℝ ℝ γ).hasFDerivAt).comp_hasDerivAt r h1
  have hg'_cont : Continuous g' := by
    have hfd : Continuous (fderiv ℝ u) := (hu.of_le (by norm_num)).continuous_fderiv one_ne_zero
    exact ((hfd.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const)
  have hg''_cont : Continuous g'' := by
    have hfd2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
      (((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2).continuous_fderiv one_ne_zero
    exact (((hfd2.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).clm_apply continuous_const)
  have hinner : ∀ s : ℝ, ∫ r in (-s)..s, γ.ofLp ⬝ᵥ (euclidHessian u (x + r • γ) *ᵥ γ.ofLp) =
      g' s - g' (-s) := fun s ↦ by
    have hcongr : (fun r : ℝ ↦ γ.ofLp ⬝ᵥ (euclidHessian u (x + r • γ) *ᵥ γ.ofLp)) = g'' :=
      funext fun r ↦ (fderiv_fderiv_eq_dotProduct_hessianMatrix hu.contDiffAt γ γ).symm
    rw [hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hg'_deriv r)
      (hg''_cont.intervalIntegrable (-s) s)
  simp_rw [hinner]
  have h1 : ∫ s in (0 : ℝ)..h, g' s = g h - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
      (hg'_cont.intervalIntegrable 0 h)
  have h2 : ∫ s in (0 : ℝ)..h, g' (-s) = g 0 - g (-h) := by
    have hderiv_neg : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ -g (-t)) (g' (-s)) s := fun s ↦ by
      have hcomp : HasDerivAt (fun t : ℝ ↦ g (-t)) (g' (-s) * (-1)) s :=
        (hg_deriv (-s)).comp s (hasDerivAt_neg s)
      have hneg : HasDerivAt (fun t : ℝ ↦ -g (-t)) (-(g' (-s) * (-1))) s := hcomp.neg
      convert hneg using 1
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_neg s)
      ((hg'_cont.comp continuous_neg).intervalIntegrable 0 h)
    simpa [sub_eq_add_neg, add_comm] using h
  have hneg_int : IntervalIntegrable (fun s : ℝ ↦ g' (-s)) MeasureTheory.volume 0 h :=
    (hg'_cont.comp continuous_neg).intervalIntegrable 0 h
  rw [intervalIntegral.integral_sub (hg'_cont.intervalIntegrable 0 h) hneg_int, h1, h2]
  simp only [g, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg]
  ring

/-- Uniform bound on symmetric second difference quotients from a directional Hessian bound. -/
theorem abs_second_diff_le_of_hessian_dir_le {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) {M : ℝ} (x γ : EuclideanSpace ℝ (Fin N)) {h : ℝ}
    (hh : 0 < h)
    (hdir : ∀ y, |γ.ofLp ⬝ᵥ (euclidHessian u y *ᵥ γ.ofLp)| ≤ M) :
    |(u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2| ≤ M := by
  rw [second_diff_eq_double_integral hu x γ h, abs_div, abs_of_pos (sq_pos_of_pos hh)]
  refine (div_le_iff₀ (sq_pos_of_pos hh)).mpr ?_
  have hinner : ∀ s : ℝ, s ∈ Set.uIoc (0 : ℝ) h →
      ‖∫ r in (-s)..s, γ.ofLp ⬝ᵥ (euclidHessian u (x + r • γ) *ᵥ γ.ofLp)‖ ≤ 2 * M * s := by
    intro s hs
    rw [Set.uIoc_of_le hh.le] at hs
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -s) (b := s) (C := M)
      (f := fun r ↦ γ.ofLp ⬝ᵥ (euclidHessian u (x + r • γ) *ᵥ γ.ofLp)) fun r _ ↦ by
        rw [Real.norm_eq_abs]; exact hdir (x + r • γ)
    calc ‖∫ r in (-s)..s, γ.ofLp ⬝ᵥ (euclidHessian u (x + r • γ) *ᵥ γ.ofLp)‖
        ≤ M * |s - (-s)| := hle
      _ = 2 * M * s := by
          rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith [hs.1])]; ring
  have h2M_int : IntervalIntegrable (fun s : ℝ ↦ 2 * M * s) MeasureTheory.volume 0 h :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 h
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := h) hh.le
    (f := fun s ↦ ∫ r in (-s)..s, γ.ofLp ⬝ᵥ (euclidHessian u (x + r • γ) *ᵥ γ.ofLp))
    (g := fun s ↦ 2 * M * s)
    (Filter.Eventually.of_forall fun s hs ↦ hinner s (by rwa [Set.uIoc_of_le hh.le]))
    h2M_int
  have h2Ms : ∫ s in (0 : ℝ)..h, (2 * M * s) = M * h ^ 2 := by
    have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ M * t ^ 2) (2 * M * s) s := fun s ↦ by
      have := (hasDerivAt_pow 2 s).const_mul M
      convert this using 1; ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) h2M_int
    simpa using h
  rw [h2Ms, Real.norm_eq_abs] at hnorm_le
  exact hnorm_le

/-- Passing to the limit $h \to 0^+$: an upper bound on symmetric second difference quotients
implies the same upper bound on the directional second derivative $\gamma^\top D^2 u(x) \gamma$. -/
theorem hessian_dir_le_of_second_diff_le {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (x γ : EuclideanSpace ℝ (Fin N)) {M : ℝ}
    (hdiff : ∀ h : ℝ, 0 < h → (u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2 ≤ M) :
    γ.ofLp ⬝ᵥ (euclidHessian u x *ᵥ γ.ofLp) ≤ M := by
  let q : ℝ → ℝ := fun r ↦ γ.ofLp ⬝ᵥ (euclidHessian u (x + r • γ) *ᵥ γ.ofLp)
  have hq0 : q 0 = γ.ofLp ⬝ᵥ (euclidHessian u x *ᵥ γ.ofLp) := by simp [q]
  have hq_cont : Continuous q := by
    have heq : q = fun r ↦ fderiv ℝ (fderiv ℝ u) (x + r • γ) γ γ :=
      funext fun r ↦ (fderiv_fderiv_eq_dotProduct_hessianMatrix hu.contDiffAt γ γ).symm
    rw [heq]
    have hfd2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
      (((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2).continuous_fderiv one_ne_zero
    exact (((hfd2.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).clm_apply continuous_const)
  rw [← hq0]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (hq_cont.continuousAt (x := 0)) η hη
  set h : ℝ := δ / 2
  have hh : 0 < h := half_pos hδ
  have hlt : h < δ := half_lt_self hδ
  have hsub : q 0 - η ≤ (u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2 := by
    rw [second_diff_eq_double_integral hu x γ h]
    refine (le_div_iff₀ (sq_pos_of_pos hh)).mpr ?_
    have hconst_int : ∫ s in (0 : ℝ)..h, ∫ _r in (-s)..s, (q 0 - η) = (q 0 - η) * h ^ 2 := by
      have h1 : ∀ s : ℝ, ∫ _r in (-s)..s, (q 0 - η) = 2 * (q 0 - η) * s := fun s ↦ by
        simp [intervalIntegral.integral_const]; ring
      simp_rw [h1]
      have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (q 0 - η) * t ^ 2)
          (2 * (q 0 - η) * s) s := fun s ↦ by
        have := (hasDerivAt_pow 2 s).const_mul (q 0 - η)
        convert this using 1; ring
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 h)
      simpa using h
    rw [← hconst_int]
    refine intervalIntegral.integral_mono_on hh.le ?_ ?_ fun s hs ↦ ?_
    · have h1 : (fun s : ℝ ↦ ∫ _r in (-s)..s, (q 0 - η)) = fun s ↦ 2 * (q 0 - η) * s :=
        funext fun s ↦ by simp [intervalIntegral.integral_const]; ring
      rw [h1]; exact (continuous_const.mul continuous_id).intervalIntegrable 0 h
    · have h1 : Continuous (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, q r) :=
        intervalIntegral.continuous_primitive (fun a b ↦ hq_cont.intervalIntegrable a b) 0
      have hsplit : (fun s : ℝ ↦ ∫ r in (-s)..s, q r) =
          fun s ↦ (∫ r in (0 : ℝ)..s, q r) - (∫ r in (0 : ℝ)..(-s), q r) :=
        funext fun s ↦ by
          rw [sub_eq_add_neg, intervalIntegral.integral_symm (-s) 0, neg_neg, add_comm,
            intervalIntegral.integral_add_adjacent_intervals
              (hq_cont.intervalIntegrable (-s) 0) (hq_cont.intervalIntegrable 0 s)]
      rw [hsplit]; exact (h1.sub (h1.comp continuous_neg)).intervalIntegrable 0 h
    · refine intervalIntegral.integral_mono_on (by linarith [hs.1])
        intervalIntegrable_const (hq_cont.intervalIntegrable (-s) s) fun r hr ↦ ?_
      have hr_dist : dist r 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hr.1, hs.2, hlt], by linarith [hr.2, hs.2, hlt]⟩
      have hqr := hδ_ball hr_dist
      rw [Real.dist_eq, abs_lt] at hqr
      linarith [hqr.1]
  linarith [hdiff h hh]

/-- Convert a `C²` function with globally bounded first and second derivatives into global
Lipschitz and second-difference bounds. -/
theorem lipschitz_and_second_diff_of_contDiff_two {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : ContDiff ℝ 2 g) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hg1 : ∀ x (i : Fin N), |fderiv ℝ g x (EuclideanSpace.single i 1)| ≤ M₁)
    (hg2 : ∀ x (i j : Fin N), |euclidHessian g x i j| ≤ M₂) :
    (∀ x y, |g x - g y| ≤ ((N : ℝ) * M₁) * dist x y) ∧
    (∀ x γ h, ‖γ‖ = 1 → 0 < h →
      |(g (x + h • γ) - 2 * g x + g (x - h • γ)) / h ^ 2| ≤ (N : ℝ) ^ 2 * M₂) := by
  constructor
  · intro x y
    let Lnn : ℝ≥0 := ⟨(N : ℝ) * M₁, by positivity⟩
    have hlip : LipschitzWith Lnn g :=
      lipschitzWith_of_nnNorm_fderiv_le ((hg.of_le (by norm_num)).differentiable one_ne_zero)
        fun z ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]
          exact norm_fderiv_le_of_partial_le hM₁ (hg1 z)
    have hdist := hlip.dist_le_mul x y
    rw [Real.dist_eq] at hdist
    exact hdist
  · intro x γ h hγ hh
    refine abs_second_diff_le_of_hessian_dir_le hg x γ hh fun y ↦ ?_
    have hcoord : ∀ i : Fin N, |γ.ofLp i| ≤ 1 := fun i ↦ by
      have := PiLp.norm_apply_le γ i
      rwa [Real.norm_eq_abs, hγ] at this
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc |∑ i : Fin N, ∑ j : Fin N, γ.ofLp i * (euclidHessian g y i j * γ.ofLp j)|
        ≤ ∑ i : Fin N, ∑ j : Fin N, |γ.ofLp i * (euclidHessian g y i j * γ.ofLp j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, M₂ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          calc |γ.ofLp i| * (|euclidHessian g y i j| * |γ.ofLp j|)
              ≤ 1 * (M₂ * 1) := by gcongr; exacts [hcoord i, hg2 y i j, hcoord j]
            _ = M₂ := by ring
      _ = (N : ℝ) ^ 2 * M₂ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end SecondDifference

/-! ### 2. Uniform $C^0$, $C^1$, $C^2$, and Evans–Krylov $C^{2,\alpha_0}$ A Priori Estimates -/

section APrioriEstimates

variable {N : ℕ}

/-- Helper: second Fréchet derivative of a translated `C²` function. -/
private theorem fderiv_fderiv_translate_right {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (v x : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ u (y + v))) x = fderiv ℝ (fderiv ℝ u) (x + v) := by
  have h1 : fderiv ℝ (fun y ↦ u (y + v)) = fun y ↦ fderiv ℝ u (y + v) := funext fun z ↦ by
    have hcomp := ((hu.differentiable two_ne_zero (z + v)).hasFDerivAt).comp z
      ((hasFDerivAt_id z).add_const v)
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp.fderiv
  rw [h1]
  have hfd : ContDiff ℝ 1 (fderiv ℝ u) := ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2
  have hcomp := ((hfd.differentiable one_ne_zero (x + v)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).add_const v)
  rw [ContinuousLinearMap.comp_id] at hcomp
  exact hcomp.fderiv

/-- Helper: second Fréchet derivative of `fun y ↦ a * f y`. -/
private theorem fderiv_fderiv_mul_const {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiff ℝ 2 f) (a : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ a * f y)) x = a • fderiv ℝ (fderiv ℝ f) x := by
  have h1 : fderiv ℝ (fun y ↦ a * f y) = fun z ↦ a • fderiv ℝ f z := funext fun z ↦
    ((hf.differentiable two_ne_zero z).hasFDerivAt.const_smul a).fderiv
  rw [h1]
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := ((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2
  exact ((hfd.differentiable one_ne_zero x).hasFDerivAt.const_smul a).fderiv

/-- Helper: second Fréchet derivative of `fun y ↦ f₁ y + f₂ y`. -/
private theorem fderiv_fderiv_add_fun {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (x : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f₁ y + f₂ y)) x =
      fderiv ℝ (fderiv ℝ f₁) x + fderiv ℝ (fderiv ℝ f₂) x := by
  have hd1 : fderiv ℝ (fun y ↦ f₁ y + f₂ y) = fun z ↦ fderiv ℝ f₁ z + fderiv ℝ f₂ z :=
    funext fun z ↦ ((hf₁.differentiable two_ne_zero z).hasFDerivAt.add
      (hf₂.differentiable two_ne_zero z).hasFDerivAt).fderiv
  rw [hd1]
  exact (((((contDiff_succ_iff_fderiv (n := 1)).mp hf₁).2.2.differentiable
    one_ne_zero x).hasFDerivAt).add
    ((((contDiff_succ_iff_fderiv (n := 1)).mp hf₂).2.2.differentiable
      one_ne_zero x).hasFDerivAt)).fderiv

/-- Helper: Hessian of a first difference quotient `(u(y + h e) - u y) / h`. -/
private theorem hessianMatrix_first_diff {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (e x : EuclideanSpace ℝ (Fin N)) (h : ℝ) :
    euclidHessian (fun y ↦ (u (y + h • e) - u y) / h) x =
      h⁻¹ • (euclidHessian u (x + h • e) - euclidHessian u x) := by
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (u (y + h • e) - u y) / h
  have hcd1 : ContDiff ℝ 2 (fun y ↦ u (y + h • e)) := hu.comp (contDiff_id.add contDiff_const)
  have hw_cd : ContDiff ℝ 2 w := (hcd1.sub hu).div_const h
  have hcd_neg : ContDiff ℝ 2 (fun y ↦ (-1 : ℝ) * u y) := contDiff_const.mul hu
  have hw_eq : w = fun y ↦ h⁻¹ * (u (y + h • e) + (-1 : ℝ) * u y) := by
    ext y; simp only [w, div_eq_inv_mul]; ring
  have hfd2_w : fderiv ℝ (fderiv ℝ w) x =
      h⁻¹ • (fderiv ℝ (fderiv ℝ u) (x + h • e) + (-1 : ℝ) • fderiv ℝ (fderiv ℝ u) x) := by
    rw [hw_eq, fderiv_fderiv_mul_const (hcd1.add hcd_neg), fderiv_fderiv_add_fun hcd1 hcd_neg,
      fderiv_fderiv_mul_const hu, fderiv_fderiv_translate_right hu]
  ext i j
  have hdw := ((contDiff_succ_iff_fderiv (n := 1)).mp hw_cd).2.2.differentiable one_ne_zero x
  have hdu := ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2.differentiable one_ne_zero x
  have hdu' :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2.differentiable one_ne_zero (x + h • e)
  rw [← fderiv_fderiv_single_eq_hessianMatrix hdw, hfd2_w, Matrix.smul_apply, Matrix.sub_apply,
    ← fderiv_fderiv_single_eq_hessianMatrix hdu', ← fderiv_fderiv_single_eq_hessianMatrix hdu]
  simp only [smul_apply, add_apply, smul_eq_mul]; ring

/-- Helper: Hessian of the symmetric second difference `(u(y + h γ) - 2 u y + u(y - h γ)) / h²`. -/
private theorem hessianMatrix_second_diff {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (γ x : EuclideanSpace ℝ (Fin N)) (h : ℝ) :
    euclidHessian (fun y ↦ (u (y + h • γ) - 2 * u y + u (y - h • γ)) / h ^ 2) x =
      (h ^ 2)⁻¹ • (euclidHessian u (x + h • γ) - (2 : ℝ) • euclidHessian u x +
        euclidHessian u (x - h • γ)) := by
  let w : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ (u (y + h • γ) - 2 * u y + u (y - h • γ)) / h ^ 2
  have hcd1 : ContDiff ℝ 2 (fun y ↦ u (y + h • γ)) := hu.comp (contDiff_id.add contDiff_const)
  have hcd2 : ContDiff ℝ 2 (fun y ↦ u (y - h • γ)) := hu.comp (contDiff_id.sub contDiff_const)
  have hw_cd : ContDiff ℝ 2 w := ((hcd1.sub (contDiff_const.mul hu)).add hcd2).div_const _
  have hcd_neg : ContDiff ℝ 2 (fun y ↦ (-2 : ℝ) * u y) := contDiff_const.mul hu
  have hcd3 : ContDiff ℝ 2 (fun y ↦ (-2 : ℝ) * u y + u (y - h • γ)) := hcd_neg.add hcd2
  have hw_eq : w = fun y ↦ (h ^ 2)⁻¹ * (u (y + h • γ) + ((-2 : ℝ) * u y + u (y - h • γ))) := by
    ext y; simp only [w, div_eq_inv_mul]; ring
  have hsub_eq : (fun y ↦ u (y - h • γ)) = fun y ↦ u (y + -(h • γ)) := by
    ext y; simp [sub_eq_add_neg]
  have hfd2_w : fderiv ℝ (fderiv ℝ w) x =
      (h ^ 2)⁻¹ • (fderiv ℝ (fderiv ℝ u) (x + h • γ) +
        ((-2 : ℝ) • fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ u) (x - h • γ))) := by
    rw [hw_eq, fderiv_fderiv_mul_const (hcd1.add hcd3), fderiv_fderiv_add_fun hcd1 hcd3,
      fderiv_fderiv_add_fun hcd_neg hcd2, fderiv_fderiv_mul_const hu,
      fderiv_fderiv_translate_right hu, hsub_eq, fderiv_fderiv_translate_right hu, ← sub_eq_add_neg]
  ext i j
  have hdw := ((contDiff_succ_iff_fderiv (n := 1)).mp hw_cd).2.2.differentiable one_ne_zero x
  have hdu := ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2.differentiable one_ne_zero x
  have hdu1 :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2.differentiable one_ne_zero (x + h • γ)
  have hdu2 :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2.differentiable one_ne_zero (x - h • γ)
  rw [← fderiv_fderiv_single_eq_hessianMatrix hdw, hfd2_w, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, ← fderiv_fderiv_single_eq_hessianMatrix hdu1,
    ← fderiv_fderiv_single_eq_hessianMatrix hdu, ← fderiv_fderiv_single_eq_hessianMatrix hdu2]
  simp only [smul_apply, add_apply, smul_eq_mul]; ring

/-- Helper: entrywise bound `|H i j| ≤ M` for a real symmetric matrix from directional bounds
`|γᵀ H γ| ≤ M` for all unit vectors `γ`. -/
private theorem abs_entry_le_of_isHermitian_dir_le {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) {M : ℝ}
    (hdir : ∀ γ : EuclideanSpace ℝ (Fin N), ‖γ‖ = 1 → |γ.ofLp ⬝ᵥ (H *ᵥ γ.ofLp)| ≤ M)
    (i j : Fin N) : |H i j| ≤ M := by
  have he : ∀ k : Fin N, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1
  have hed : ∀ a b : Fin N, (EuclideanSpace.single a (1 : ℝ)).ofLp ⬝ᵥ
      (H *ᵥ (EuclideanSpace.single b (1 : ℝ)).ofLp) = H a b := fun a b ↦ by
    simp [dotProduct, Matrix.mulVec]
  by_cases hij : i = j
  · subst hij
    simpa only [hed i i] using hdir (EuclideanSpace.single i 1) (he i)
  · have horth : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 0 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).2 hij
    let up : EuclideanSpace ℝ (Fin N) :=
      (√2)⁻¹ • (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)
    let um : EuclideanSpace ℝ (Fin N) :=
      (√2)⁻¹ • (EuclideanSpace.single i 1 - EuclideanSpace.single j 1)
    have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hup_norm : ‖up‖ = 1 := by
      have hsq : ‖EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
        rw [norm_add_sq_real, he i, he j, horth]; ring
      have hrt : ‖EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)‖ = √2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hrt,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne']
    have hum_norm : ‖um‖ = 1 := by
      have hsq : ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, he i, he j, horth]; ring
      have hrt : ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ = √2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hrt,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne']
    have hsym : H j i = H i j := by
      have := congrFun (congrFun hH.eq i) j
      simpa [Matrix.conjTranspose] using this
    have hpol : up.ofLp ⬝ᵥ (H *ᵥ up.ofLp) - um.ofLp ⬝ᵥ (H *ᵥ um.ofLp) = 2 * H i j := by
      have hinv : ((√2)⁻¹ * (√2)⁻¹) = (1 / 2 : ℝ) := by
        rw [← mul_inv, ← sq, hsq2]; ring
      have hup_val : up.ofLp ⬝ᵥ (H *ᵥ up.ofLp) = (1 / 2) * (H i i + 2 * H i j + H j j) := by
        have h1 : up.ofLp = (√2)⁻¹ • ((EuclideanSpace.single i (1 : ℝ)).ofLp +
            (EuclideanSpace.single j (1 : ℝ)).ofLp) := rfl
        rw [h1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hed, hed, hed, hed,
          hsym]
        calc (√2)⁻¹ * ((√2)⁻¹ * (H i i + H i j + (H i j + H j j)))
            = ((√2)⁻¹ * (√2)⁻¹) * (H i i + 2 * H i j + H j j) := by ring
          _ = 1 / 2 * (H i i + 2 * H i j + H j j) := by rw [hinv]
      have hum_val : um.ofLp ⬝ᵥ (H *ᵥ um.ofLp) = (1 / 2) * (H i i - 2 * H i j + H j j) := by
        have h1 : um.ofLp = (√2)⁻¹ • ((EuclideanSpace.single i (1 : ℝ)).ofLp -
            (EuclideanSpace.single j (1 : ℝ)).ofLp) := rfl
        rw [h1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hed, hed, hed, hed,
          hsym]
        calc (√2)⁻¹ * ((√2)⁻¹ * (H i i - H i j - (H i j - H j j)))
            = ((√2)⁻¹ * (√2)⁻¹) * (H i i - 2 * H i j + H j j) := by ring
          _ = 1 / 2 * (H i i - 2 * H i j + H j j) := by rw [hinv]
      rw [hup_val, hum_val]; ring
    have h1 := hdir up hup_norm
    have h2 := hdir um hum_norm
    have habs : |2 * H i j| ≤ 2 * M := by
      rw [← hpol]
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos zero_lt_two] at habs
    linarith

/-- **Uniform $C^0$, $C^1$, $C^2$, and compact-cone a priori estimates** along the whole-space
$k$-Hessian continuity family ($t \in [0, 1]$), requiring ONLY `C²` regularity with bounded value
and zero higher-derivative assumptions on `u`. -/
theorem uniform_c2_apriori_kHessian {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {ε γ₀ Mc Mq Mf Lc Lq Lf C2c C2q C2f : ℝ}
    (hε : 0 < ε) (hγ₀ : 0 < γ₀)
    (hMc : 0 ≤ Mc) (hMq : 0 ≤ Mq) (hMf : 0 ≤ Mf)
    (hLc : 0 ≤ Lc) (hLq : 0 ≤ Lq) (hLf : 0 ≤ Lf)
    (hC2c : 0 ≤ C2c) (hC2q : 0 ≤ C2q) (hC2f : 0 ≤ C2f)
    {c q f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc_lo : ∀ x, γ₀ ≤ c x)
    (hf_lo : ∀ x, (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε ≤ f x)
    (hc0 : ∀ x, |c x| ≤ Mc) (hc1 : ∀ x y, |c x - c y| ≤ Lc * dist x y)
    (hc2 : ∀ x γ h, ‖γ‖ = 1 → 0 < h →
      |(c (x + h • γ) - 2 * c x + c (x - h • γ)) / h ^ 2| ≤ C2c)
    (hq0 : ∀ x, |q x| ≤ Mq) (hq1 : ∀ x y, |q x - q y| ≤ Lq * dist x y)
    (hq2 : ∀ x γ h, ‖γ‖ = 1 → 0 < h →
      |(q (x + h • γ) - 2 * q x + q (x - h • γ)) / h ^ 2| ≤ C2q)
    (hf0 : ∀ x, |f x| ≤ Mf) (hf1 : ∀ x y, |f x - f y| ≤ Lf * dist x y)
    (hf2 : ∀ x γ h, ‖γ‖ = 1 → 0 < h →
      |(f (x + h • γ) - 2 * f x + f (x - h • γ)) / h ^ 2| ≤ C2f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_bdd : Bornology.IsBounded (range u))
    (hA_adm : ∀ x, IsKAdmissibleMatrix k (euclidHessian u x + (ε - c x * u x + t * q x) • 1))
    (hPDE : ∀ x, kHessianRpow k (euclidHessian u x + (ε - c x * u x + t * q x) • 1) =
      (1 - t) * ((Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε) + t * f x) :
    let M₀ := (Mf + Mq) / γ₀
    let M₁ := (Lf + Lc * M₀ + Lq) / γ₀
    let M₂p := (C2f + 2 * Lc * M₁ + C2c * M₀ + C2q) / γ₀
    let Φmax := ε + Mc * M₀ + Mq
    let M₂ := (N : ℝ) * Φmax + (N : ℝ) * M₂p
    (∀ x, |u x| ≤ M₀) ∧
    (∀ x y, |u x - u y| ≤ M₁ * dist x y) ∧
    (∀ x (i : Fin N), |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ M₁) ∧
    (∀ x (i j : Fin N), |euclidHessian u x i j| ≤ M₂) ∧
    (∀ x, euclidHessian u x + (ε - c x * u x + t * q x) • 1 ∈
      kHessianCompactSet k ε (M₂ + Φmax)) := by
  have hN_pos : 0 < N := by omega
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set ck : ℝ := (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹)
  have hck_ge1 : 1 ≤ ck :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.choose_pos hkN)) (by positivity)
  have hck_pos : 0 < ck := zero_lt_one.trans_le hck_ge1
  let A : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
    fun x ↦ euclidHessian u x + (ε - c x * u x + t * q x) • 1
  let ft : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (1 - t) * (ck * ε) + t * f x
  have hft_lo : ∀ x, ck * ε ≤ ft x := fun x ↦ by
    have := hf_lo x
    have h1 : (1 - t) * (ck * ε) + t * (ck * ε) = ck * ε := by ring
    nlinarith [ht.1]
  have hA_strict : ∀ x, IsStrictKAdmKW k (A x) := fun x ↦ by
    have hFk_pos : 0 < kHessianRpow k (A x) := by
      rw [hPDE x]; exact lt_of_lt_of_le (mul_pos hck_pos hε) (hft_lo x)
    have hSk_nn : 0 ≤ elemSymmMatrix k (A x) :=
      ((isKAdmissibleMatrix_iff k (A x)).mp (hA_adm x)).2 k hk1 le_rfl
    have hSk_pos : 0 < elemSymmMatrix k (A x) := by
      by_contra hle
      have h0 : elemSymmMatrix k (A x) = 0 := le_antisymm (not_lt.mp hle) hSk_nn
      have hinv_ne : ((k : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      rw [kHessianRpow_def, h0, Real.zero_rpow hinv_ne] at hFk_pos
      exact lt_irrefl 0 hFk_pos
    exact isStrictKAdmissibleMatrix_of_isKAdmissibleMatrix_of_pos hkN (hA_adm x) hSk_pos
  obtain ⟨Bu, hBu⟩ := isBounded_iff_forall_norm_le.mp hu_bdd
  have hBu_abs : ∀ x, |u x| ≤ Bu := fun x ↦ by simpa [Real.norm_eq_abs] using hBu (u x) ⟨x, rfl⟩
  -- Step 1: C⁰ bound `|u x| ≤ M₀ := (Mf + Mq) / γ₀`.
  set M₀ : ℝ := (Mf + Mq) / γ₀
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hu_upper : ∀ x, u x ≤ M₀ := fun x ↦ by
    have hA0_strict : IsStrictKAdmKW k (ε • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
      isStrictKAdmissibleMatrix_smul_one hkN hε
    have hle := le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul
      (a := fun _ ↦ (N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ))
      (b := fun _ ↦ 0) (γ := c) (u := u) (γ₀ := γ₀) (β := 0) (T := 1) (F := Mq)
      hγ₀ hMq
      (fun _ ξ ↦ by
        rw [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
          smul_eq_mul]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))
      (fun _ ↦ by
        rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
          inv_mul_cancel₀ hN_r.ne'])
      (fun _ ↦ by simp) hc_lo hu ⟨Bu, by rintro _ ⟨y, rfl⟩; exact le_of_abs_le (hBu_abs y)⟩
      (fun y ↦ by
        have hconc := kHessianRpow_sub_le_trace_kHessianRpowGrad hk1 hkN hA0_strict (hA_adm y)
        rw [kHessianRpow_smul_one hk1 hkN hε.le, kHessianRpowGrad_smul_one hk1 hkN hε,
          hPDE y] at hconc
        have hdiff_mat : A y - ε • 1 = euclidHessian u y + (-c y * u y + t * q y) • 1 := by
          ext i j; simp [A]; ring
        rw [hdiff_mat, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add,
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hconc
        have htr_id : ∑ i, ∑ j, ((N : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) i j *
            fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            (N : ℝ)⁻¹ * (euclidHessian u y).trace := by
          rw [sum_mul_fderiv_fderiv_eq_trace_hessianMatrix
            (isHermitian_smul_real Matrix.isHermitian_one _) hu.contDiffAt, Matrix.smul_mul,
            Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
        rw [htr_id, map_zero, add_zero]
        have h0_le : 0 ≤ ck * ((N : ℝ)⁻¹ * (euclidHessian u y).trace +
            (-c y * u y + t * q y)) := by
          have h1 : (N : ℝ)⁻¹ * ck * ((euclidHessian u y).trace +
              (-c y * u y + t * q y) * (N : ℝ)) =
              ck * ((N : ℝ)⁻¹ * (euclidHessian u y).trace + (-c y * u y + t * q y)) := by
            field_simp
          linarith [hft_lo y]
        have hdiv := nonneg_of_mul_nonneg_right h0_le hck_pos
        have htq : t * q y ≤ Mq := by
          have h1 : |t * q y| ≤ Mq := by
            rw [abs_mul, abs_of_nonneg ht.1]
            exact (mul_le_mul ht.2 (hq0 y) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
          exact (abs_le.mp h1).2
        linarith) x
    exact hle.trans (div_le_div_of_nonneg_right (by linarith) hγ₀.le)
  have hu_lower : ∀ x, -u x ≤ M₀ := fun x ↦ by
    let T : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (kHessianRpowGrad k (A y)).trace
    have hT_ge1 : ∀ y, 1 ≤ T y := fun y ↦ one_le_trace_kHessianRpowGrad hk1 hkN (hA_strict y)
    have hT_pos : ∀ y, 0 < T y := fun y ↦ zero_lt_one.trans_le (hT_ge1 y)
    let aT : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
      fun y ↦ (T y)⁻¹ • kHessianRpowGrad k (A y)
    have hA0_adm : IsKAdmissibleMatrix k (ε • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
      (isStrictKAdmissibleMatrix_smul_one hkN hε).isKAdmissibleMatrix
    have hneg := le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul
      (a := aT) (b := fun _ ↦ 0) (γ := c) (u := -u) (γ₀ := γ₀) (β := 0) (T := 1) (F := Mf + Mq)
      hγ₀ (by positivity)
      (fun y ξ ↦ by
        rw [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (inv_pos.mpr (hT_pos y)).le
          (kHessianRpowGrad_posSemidef hk1 hkN (hA_strict y) ξ.ofLp))
      (fun y ↦ by
        dsimp only [aT]
        rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (hT_pos y).ne'])
      (fun _ ↦ by simp) hc_lo hu.neg
      ⟨Bu, by rintro _ ⟨y, rfl⟩; simp only [Pi.neg_apply]; linarith [(abs_le.mp (hBu_abs y)).1]⟩
      (fun y ↦ by
        have hconc := kHessianRpow_sub_le_trace_kHessianRpowGrad hk1 hkN (hA_strict y) hA0_adm
        rw [kHessianRpow_smul_one hk1 hkN hε.le, hPDE y] at hconc
        have hdiff_mat : ε • (1 : Matrix (Fin N) (Fin N) ℝ) - A y =
            euclidHessian (-u) y + (c y * u y - t * q y) • 1 := by
          have hneg_hess : euclidHessian (-u) y = -euclidHessian u y := by
            ext i j
            have hu_neg : ContDiff ℝ 2 (-u) := hu.neg
            have h1 := ((contDiff_succ_iff_fderiv (n := 1)).mp hu).2.2.differentiable one_ne_zero y
            have h2 :=
              ((contDiff_succ_iff_fderiv (n := 1)).mp hu_neg).2.2.differentiable one_ne_zero y
            rw [← fderiv_fderiv_single_eq_hessianMatrix h2, Matrix.neg_apply,
              ← fderiv_fderiv_single_eq_hessianMatrix h1]
            have hf1 : fderiv ℝ (-u) = -fderiv ℝ u := funext fun z ↦ fderiv_neg
            have hf2 : fderiv ℝ (-fderiv ℝ u) y = -fderiv ℝ (fderiv ℝ u) y := fderiv_neg
            rw [hf1, hf2]; simp
          rw [hneg_hess]; ext i j; simp [A]; ring
        rw [hdiff_mat, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, smul_eq_mul] at hconc
        have htr_id : ∑ i, ∑ j, aT y i j * fderiv ℝ (fderiv ℝ (-u)) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            (T y)⁻¹ * (kHessianRpowGrad k (A y) * euclidHessian (-u) y).trace := by
          have hu_neg_cd : ContDiff ℝ 2 (-u) := hu.neg
          rw [sum_mul_fderiv_fderiv_eq_trace_hessianMatrix
            (isHermitian_smul_real (kHessianRpowGrad_isHermitian k
              ((isStrictKAdmKW_iff k _).mp (hA_strict y)).1) _)
            hu_neg_cd.contDiffAt]
          simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [htr_id, map_zero, add_zero, Pi.neg_apply, mul_neg, sub_neg_eq_add]
        have hdiv := mul_le_mul_of_nonneg_left hconc (inv_pos.mpr (hT_pos y)).le
        have hcancel : (T y)⁻¹ * ((kHessianRpowGrad k (A y) * euclidHessian (-u) y).trace +
            (c y * u y - t * q y) * (kHessianRpowGrad k (A y)).trace) =
            (T y)⁻¹ * (kHessianRpowGrad k (A y) * euclidHessian (-u) y).trace +
            c y * u y - t * q y := by
          change (T y)⁻¹ * ((kHessianRpowGrad k (A y) * euclidHessian (-u) y).trace +
            (c y * u y - t * q y) * T y) = _
          have hTne : T y ≠ 0 := (hT_pos y).ne'
          field_simp; ring
        rw [hcancel] at hdiv
        have hft_sub : ft y - ck * ε ≤ Mf := by
          have h1 : ft y - ck * ε = t * (f y - ck * ε) := by dsimp only [ft]; ring
          have h2 : f y - ck * ε ≤ Mf := by
            have := (abs_le.mp (hf0 y)).2
            have := mul_pos hck_pos hε
            linarith
          have h3 : 0 ≤ f y - ck * ε := sub_nonneg.mpr (hf_lo y)
          rw [h1]
          exact (mul_le_mul ht.2 h2 h3 zero_le_one).trans (by rw [one_mul])
        have hdiv_lo : -Mf ≤ (T y)⁻¹ * (ck * ε - ft y) := by
          have h1 : (T y)⁻¹ * (ft y - ck * ε) ≤ Mf :=
            (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (hT_ge1 y))
              (sub_nonneg.mpr (hft_lo y))).trans (by rw [one_mul]; exact hft_sub)
          linarith
        have hdiv_lo' : -Mf ≤ (T y)⁻¹ *
            ((Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε - ((1 - t) * (ck * ε) + t * f y)) := hdiv_lo
        have htq : -Mq ≤ t * q y := by
          have h1 : |t * q y| ≤ Mq := by
            rw [abs_mul, abs_of_nonneg ht.1]
            exact (mul_le_mul ht.2 (hq0 y) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
          exact (abs_le.mp h1).1
        linarith) x
    simpa only [Pi.neg_apply] using hneg
  have hu0 : ∀ x, |u x| ≤ M₀ := fun x ↦ abs_le.mpr ⟨by linarith [hu_lower x], hu_upper x⟩
  -- Step 2: C¹ Lipschitz and gradient bound `|u(x + h e) - u x| / h ≤ M₁`.
  set M₁ : ℝ := (Lf + Lc * M₀ + Lq) / γ₀
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hu_diff1 : ∀ (e : EuclideanSpace ℝ (Fin N)), ‖e‖ = 1 → ∀ h : ℝ, 0 < h →
      ∀ x, |(u (x + h • e) - u x) / h| ≤ M₁ := by
    intro e he h hh x
    let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (u (y + h • e) - u y) / h
    have hw_cd : ContDiff ℝ 2 w :=
      ((hu.comp (contDiff_id.add contDiff_const)).sub hu).div_const h
    have hmv : ∀ y, ∃ B : Matrix (Fin N) (Fin N) ℝ, IsStrictKAdmKW k B ∧
        ft (y + h • e) - ft y = (kHessianRpowGrad k B * (A (y + h • e) - A y)).trace := fun y ↦ by
      let seg : ℝ → Matrix (Fin N) (Fin N) ℝ := fun s ↦ A y + s • (A (y + h • e) - A y)
      have hseg_strict : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          IsStrictKAdmKW k (seg s) := fun s hs ↦ by
        have hcomb : seg s = (1 - s) • A y + s • A (y + h • e) := by
          simp only [seg, sub_smul, one_smul, smul_sub]; abel
        rw [hcomb]
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simpa only [sub_zero, one_smul, zero_smul, add_zero] using hA_strict y
        · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt1
          · simpa only [sub_self, zero_smul, one_smul, zero_add] using hA_strict (y + h • e)
          · exact isStrictKAdmissibleMatrix_add hkN
              (isStrictKAdmissibleMatrix_smul (sub_pos.mpr hs_lt1) (hA_strict y))
              (isStrictKAdmissibleMatrix_smul hs_pos (hA_strict (y + h • e)))
      have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun r ↦ kHessianRpow k (seg r))
            ((kHessianRpowGrad k (seg s) * (A (y + h • e) - A y)).trace) s := fun s hs ↦ by
        have hpos : 0 < elemSymmMatrix k (seg s) :=
          ((isStrictKAdmKW_iff k _).mp (hseg_strict s hs)).2 k hk1 le_rfl
        have hseg_d : HasDerivAt seg (A (y + h • e) - A y) s := by
          have h0 := ((hasDerivAt_id s).smul_const (A (y + h • e) - A y)).const_add (A y)
          rw [one_smul] at h0
          exact h0
        have hcomp : HasDerivAt (fun r ↦ kHessianRpow k (seg r))
            (traceMulLeftCLM (kHessianRpowGrad k (seg s)) (A (y + h • e) - A y)) s :=
          (hasFDerivAt_kHessianRpow hk1 hpos).comp_hasDerivAt s hseg_d
        rwa [traceMulLeftCLM_apply] at hcomp
      obtain ⟨s, hs_mem, hs_eq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ kHessianRpow k (seg r))
        (fun s ↦ (kHessianRpowGrad k (seg s) * (A (y + h • e) - A y)).trace) zero_lt_one
        (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hderiv s ⟨hs.1.le, hs.2.le⟩)
      refine ⟨seg s, hseg_strict s ⟨hs_mem.1.le, hs_mem.2.le⟩, ?_⟩
      have h0 : seg 0 = A y := by simp [seg]
      have h1 : seg 1 = A (y + h • e) := by simp [seg]
      rw [h0, h1, hPDE y, hPDE (y + h • e), sub_zero, div_one] at hs_eq
      exact hs_eq.symm
    let B : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := fun y ↦ Classical.choose (hmv y)
    have hB_strict : ∀ y, IsStrictKAdmKW k (B y) :=
      fun y ↦ (Classical.choose_spec (hmv y)).1
    have hB_eq : ∀ y, ft (y + h • e) - ft y =
        (kHessianRpowGrad k (B y) * (A (y + h • e) - A y)).trace :=
      fun y ↦ (Classical.choose_spec (hmv y)).2
    let T : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (kHessianRpowGrad k (B y)).trace
    have hT_ge1 : ∀ y, 1 ≤ T y := fun y ↦ one_le_trace_kHessianRpowGrad hk1 hkN (hB_strict y)
    have hT_pos : ∀ y, 0 < T y := fun y ↦ zero_lt_one.trans_le (hT_ge1 y)
    let aT : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
      fun y ↦ (T y)⁻¹ • kHessianRpowGrad k (B y)
    exact abs_le_div_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le
      (a := aT) (b := fun _ ↦ 0) (γ := fun y ↦ c (y + h • e)) (u := w)
      (γ₀ := γ₀) (β := 0) (T := 1) (F := Lf + Lc * M₀ + Lq) hγ₀ (by positivity)
      (fun y ξ ↦ by
        rw [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (inv_pos.mpr (hT_pos y)).le
          (kHessianRpowGrad_posSemidef hk1 hkN (hB_strict y) ξ.ofLp))
      (fun y ↦ by
        dsimp only [aT]
        rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (hT_pos y).ne'])
      (fun _ ↦ by simp) (fun y ↦ hc_lo (y + h • e)) hw_cd
      (isBounded_iff_forall_norm_le.mpr ⟨2 * M₀ / h, by
        rintro _ ⟨y, rfl⟩
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hh]
        exact div_le_div_of_nonneg_right
          ((abs_sub _ _).trans (by linarith [hu0 (y + h • e), hu0 y])) hh.le⟩)
      (fun y ↦ by
        have hA_diff : h⁻¹ • (A (y + h • e) - A y) =
            euclidHessian w y +
              (-c (y + h • e) * w y - (c (y + h • e) - c y) / h * u y +
                t * ((q (y + h • e) - q y) / h)) • 1 := by
          rw [hessianMatrix_first_diff hu e y h]
          ext i j
          simp only [A, w, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
            smul_eq_mul, div_eq_inv_mul]
          split_ifs <;> ring
        have htr_id : ∑ i, ∑ j, aT y i j * fderiv ℝ (fderiv ℝ w) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            (aT y * euclidHessian w y).trace :=
          sum_mul_fderiv_fderiv_eq_trace_hessianMatrix
            (isHermitian_smul_real (kHessianRpowGrad_isHermitian k
              ((isStrictKAdmKW_iff k _).mp (hB_strict y)).1) _)
            hw_cd.contDiffAt
        have htr_aT : (aT y).trace = 1 := by
          dsimp only [aT]; rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (hT_pos y).ne']
        have hLHS : (aT y * (h⁻¹ • (A (y + h • e) - A y))).trace =
            (ft (y + h • e) - ft y) / (h * T y) := by
          simp only [aT, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
            ← hB_eq y]
          have hTne : T y ≠ 0 := (hT_pos y).ne'
          have hne : h ≠ 0 := hh.ne'
          field_simp
        rw [hA_diff, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, smul_eq_mul, htr_aT, mul_one] at hLHS
        rw [htr_id, map_zero, add_zero]
        have heq : (aT y * euclidHessian w y).trace - c (y + h • e) * w y =
            (ft (y + h • e) - ft y) / (h * T y) + (c (y + h • e) - c y) / h * u y -
              t * ((q (y + h • e) - q y) / h) := by linarith
        rw [heq]
        have hdist : dist (y + h • e) y = h := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le, he, mul_one]
        have h1 : |(ft (y + h • e) - ft y) / (h * T y)| ≤ Lf := by
          have hft_sub : ft (y + h • e) - ft y = t * (f (y + h • e) - f y) := by
            dsimp only [ft]; ring
          rw [hft_sub, abs_div, abs_mul, abs_of_nonneg ht.1,
            abs_of_pos (mul_pos hh (hT_pos y))]
          have hnum : t * |f (y + h • e) - f y| ≤ Lf * h := by
            calc t * |f (y + h • e) - f y| ≤ 1 * (Lf * dist (y + h • e) y) :=
                  mul_le_mul ht.2 (hf1 _ _) (abs_nonneg _) zero_le_one
              _ = Lf * h := by rw [hdist, one_mul]
          calc t * |f (y + h • e) - f y| / (h * T y) ≤ (Lf * h) / (h * 1) :=
                div_le_div₀ (by positivity) hnum (by positivity)
                  (mul_le_mul_of_nonneg_left (hT_ge1 y) hh.le)
            _ = Lf := by field_simp
        have h2 : |(c (y + h • e) - c y) / h * u y| ≤ Lc * M₀ := by
          rw [abs_mul, abs_div, abs_of_pos hh]
          have hc_bd : |c (y + h • e) - c y| / h ≤ Lc :=
            (div_le_iff₀ hh).mpr (by simpa only [hdist] using hc1 (y + h • e) y)
          exact mul_le_mul hc_bd (hu0 y) (abs_nonneg _) hLc
        have h3 : |t * ((q (y + h • e) - q y) / h)| ≤ Lq := by
          rw [abs_mul, abs_of_nonneg ht.1, abs_div, abs_of_pos hh]
          have hq_bd : |q (y + h • e) - q y| / h ≤ Lq :=
            (div_le_iff₀ hh).mpr (by simpa only [hdist] using hq1 (y + h • e) y)
          exact (mul_le_mul ht.2 hq_bd (by positivity) zero_le_one).trans (by rw [one_mul])
        calc |(ft (y + h • e) - ft y) / (h * T y) + (c (y + h • e) - c y) / h * u y -
                t * ((q (y + h • e) - q y) / h)|
            ≤ |(ft (y + h • e) - ft y) / (h * T y) + (c (y + h • e) - c y) / h * u y| +
                |t * ((q (y + h • e) - q y) / h)| := abs_sub _ _
          _ ≤ |(ft (y + h • e) - ft y) / (h * T y)| + |(c (y + h • e) - c y) / h * u y| +
                |t * ((q (y + h • e) - q y) / h)| := by
                linarith [abs_add_le ((ft (y + h • e) - ft y) / (h * T y))
                  ((c (y + h • e) - c y) / h * u y)]
          _ ≤ Lf + Lc * M₀ + Lq := by linarith) x
  have hu_lip : ∀ x y, |u x - u y| ≤ M₁ * dist x y := fun x y ↦ by
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
    · have hxy : x = y := dist_eq_zero.mp hd0.symm
      subst hxy; simp
    · let h : ℝ := dist x y
      let e : EuclideanSpace ℝ (Fin N) := h⁻¹ • (x - y)
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hdpos).le, ← dist_eq_norm,
          inv_mul_cancel₀ hdpos.ne']
      have hyhe : y + h • e = x := by
        have hne : h ≠ 0 := hdpos.ne'
        rw [show h • e = (h * h⁻¹) • (x - y) from smul_smul h h⁻¹ (x - y),
          mul_inv_cancel₀ hne, one_smul, add_sub_cancel]
      have h1 := hu_diff1 e he h hdpos y
      rw [hyhe, abs_div, abs_of_pos hdpos] at h1
      exact (div_le_iff₀ hdpos).mp h1
  have hu1 : ∀ x (i : Fin N), |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ M₁ := fun x i ↦ by
    have he : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i
    have hderiv : HasDerivAt (fun h : ℝ ↦ u (x + h • EuclideanSpace.single i 1))
        (fderiv ℝ u x (EuclideanSpace.single i 1)) 0 := by
      have hline : HasDerivAt (fun h : ℝ ↦ x + h • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i 1) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
          x
        rw [one_smul] at h0
        exact h0
      exact ((hu.differentiable two_ne_zero x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hline (by simp)
    have htend : Tendsto (fun h : ℝ ↦ |(u (x + h • EuclideanSpace.single i 1) - u x) / h|)
        (𝓝[>] (0 : ℝ)) (𝓝 |fderiv ℝ u x (EuclideanSpace.single i 1)|) := by
      have hslope := hderiv.tendsto_slope_zero_right
      simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul] using hslope.abs
    exact le_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh ↦
      hu_diff1 (EuclideanSpace.single i 1) he h hh x))
  -- Step 3: C² upper bound on directional second derivatives via discrete product identity.
  set M₂p : ℝ := (C2f + 2 * Lc * M₁ + C2c * M₀ + C2q) / γ₀
  have hM₂p_nn : 0 ≤ M₂p := by positivity
  have hu_dir_upper : ∀ x (γ : EuclideanSpace ℝ (Fin N)), ‖γ‖ = 1 →
      γ.ofLp ⬝ᵥ (euclidHessian u x *ᵥ γ.ofLp) ≤ M₂p := fun x γ hγ ↦ by
    refine hessian_dir_le_of_second_diff_le hu x γ fun h hh ↦ ?_
    let z : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ (u (y + h • γ) - 2 * u y + u (y - h • γ)) / h ^ 2
    have hz_cd : ContDiff ℝ 2 z :=
      (((hu.comp (contDiff_id.add contDiff_const)).sub (contDiff_const.mul hu)).add
        (hu.comp (contDiff_id.sub contDiff_const))).div_const _
    let T : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (kHessianRpowGrad k (A y)).trace
    have hT_ge1 : ∀ y, 1 ≤ T y := fun y ↦ one_le_trace_kHessianRpowGrad hk1 hkN (hA_strict y)
    have hT_pos : ∀ y, 0 < T y := fun y ↦ zero_lt_one.trans_le (hT_ge1 y)
    let aT : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
      fun y ↦ (T y)⁻¹ • kHessianRpowGrad k (A y)
    exact le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul
      (a := aT) (b := fun _ ↦ 0) (γ := c) (u := z) (γ₀ := γ₀) (β := 0) (T := 1)
      (F := C2f + 2 * Lc * M₁ + C2c * M₀ + C2q) hγ₀ (by positivity)
      (fun y ξ ↦ by
        rw [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (inv_pos.mpr (hT_pos y)).le
          (kHessianRpowGrad_posSemidef hk1 hkN (hA_strict y) ξ.ofLp))
      (fun y ↦ by
        dsimp only [aT]
        rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (hT_pos y).ne'])
      (fun _ ↦ by simp) hc_lo hz_cd
      ⟨4 * M₀ / h ^ 2, by
        rintro _ ⟨y, rfl⟩
        have h1 : u (y + h • γ) - 2 * u y + u (y - h • γ) ≤ 4 * M₀ := by
          linarith [(abs_le.mp (hu0 (y + h • γ))).2, (abs_le.mp (hu0 y)).1,
            (abs_le.mp (hu0 (y - h • γ))).2]
        exact div_le_div_of_nonneg_right h1 (sq_nonneg h)⟩
      (fun y ↦ by
        have h1 := kHessianRpow_sub_le_trace_kHessianRpowGrad hk1 hkN (hA_strict y)
          (hA_adm (y + h • γ))
        have h2 := kHessianRpow_sub_le_trace_kHessianRpowGrad hk1 hkN (hA_strict y)
          (hA_adm (y - h • γ))
        rw [hPDE y, hPDE (y + h • γ)] at h1
        rw [hPDE y, hPDE (y - h • γ)] at h2
        have hsum : (ft (y + h • γ) - 2 * ft y + ft (y - h • γ)) / (h ^ 2 * T y) ≤
            (aT y * ((h ^ 2)⁻¹ • (A (y + h • γ) - (2 : ℝ) • A y + A (y - h • γ)))).trace := by
          have hadd : ft (y + h • γ) - 2 * ft y + ft (y - h • γ) ≤
              (kHessianRpowGrad k (A y) *
                (A (y + h • γ) - (2 : ℝ) • A y + A (y - h • γ))).trace := by
            have hmat : A (y + h • γ) - A y + (A (y - h • γ) - A y) =
                A (y + h • γ) - (2 : ℝ) • A y + A (y - h • γ) := by
              ext i j; simp; ring
            rw [← hmat, Matrix.mul_add, Matrix.trace_add]
            dsimp only [ft]
            linarith
          have hmul := mul_le_mul_of_nonneg_left hadd (inv_pos.mpr (mul_pos (sq_pos_of_pos hh)
            (hT_pos y))).le
          have htr_eq : (aT y * ((h ^ 2)⁻¹ •
                (A (y + h • γ) - (2 : ℝ) • A y + A (y - h • γ)))).trace =
              (h ^ 2 * T y)⁻¹ *
                (kHessianRpowGrad k (A y) *
                  (A (y + h • γ) - (2 : ℝ) • A y + A (y - h • γ))).trace := by
            simp only [aT, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
              mul_inv]
            ring
          rw [htr_eq, div_eq_inv_mul]; exact hmul
        have hA_d2 : (h ^ 2)⁻¹ • (A (y + h • γ) - (2 : ℝ) • A y + A (y - h • γ)) =
            euclidHessian z y +
              (-c y * z y - (c (y + h • γ) - c y) / h * ((u (y + h • γ) - u y) / h) -
                (c (y - h • γ) - c y) / h * ((u (y - h • γ) - u y) / h) -
                (c (y + h • γ) - 2 * c y + c (y - h • γ)) / h ^ 2 * u y +
                t * ((q (y + h • γ) - 2 * q y + q (y - h • γ)) / h ^ 2)) • 1 := by
          rw [hessianMatrix_second_diff hu γ y h]
          have hne : h ≠ 0 := hh.ne'
          ext i j
          simp only [A, z, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
            smul_eq_mul]
          split_ifs <;> field_simp <;> ring
        have htr_aT : (aT y).trace = 1 := by
          dsimp only [aT]; rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (hT_pos y).ne']
        rw [hA_d2, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, smul_eq_mul, htr_aT, mul_one] at hsum
        rw [sum_mul_fderiv_fderiv_eq_trace_hessianMatrix
          (isHermitian_smul_real (kHessianRpowGrad_isHermitian k
            ((isStrictKAdmKW_iff k _).mp (hA_strict y)).1) _)
          hz_cd.contDiffAt, map_zero, add_zero]
        have hd_p : dist (y + h • γ) y = h := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le, hγ, mul_one]
        have hd_m : dist (y - h • γ) y = h := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hh.le,
            hγ, mul_one]
        have hft_bd : -C2f ≤ (ft (y + h • γ) - 2 * ft y + ft (y - h • γ)) / (h ^ 2 * T y) := by
          have hft_d2 : ft (y + h • γ) - 2 * ft y + ft (y - h • γ) =
              t * (f (y + h • γ) - 2 * f y + f (y - h • γ)) := by dsimp only [ft]; ring
          have habs : |(ft (y + h • γ) - 2 * ft y + ft (y - h • γ)) / (h ^ 2 * T y)| ≤ C2f := by
            have heq : (ft (y + h • γ) - 2 * ft y + ft (y - h • γ)) / (h ^ 2 * T y) =
                t * ((f (y + h • γ) - 2 * f y + f (y - h • γ)) / h ^ 2) * (T y)⁻¹ := by
              rw [hft_d2]; ring
            rw [heq, abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos (inv_pos.mpr (hT_pos y))]
            calc t * |(f (y + h • γ) - 2 * f y + f (y - h • γ)) / h ^ 2| * (T y)⁻¹
                ≤ 1 * C2f * 1 := mul_le_mul (mul_le_mul ht.2 (hf2 y γ h hγ hh) (abs_nonneg _)
                    zero_le_one) (inv_le_one_of_one_le₀ (hT_ge1 y))
                    (inv_pos.mpr (hT_pos y)).le (by positivity)
              _ = C2f := by ring
          exact (abs_le.mp habs).1
        have hp_bd : |(c (y + h • γ) - c y) / h * ((u (y + h • γ) - u y) / h)| ≤ Lc * M₁ := by
          rw [abs_mul, abs_div, abs_of_pos hh]
          refine mul_le_mul ((div_le_iff₀ hh).mpr (by simpa only [hd_p] using hc1 (y + h • γ) y))
            (hu_diff1 γ hγ h hh y) (abs_nonneg _) hLc
        have hm_bd : |(c (y - h • γ) - c y) / h * ((u (y - h • γ) - u y) / h)| ≤ Lc * M₁ := by
          rw [abs_mul, abs_div, abs_of_pos hh]
          have hu_m : |(u (y - h • γ) - u y) / h| ≤ M₁ := by
            have h1 := hu_diff1 (-γ) (by rwa [norm_neg]) h hh y
            simpa only [smul_neg, ← sub_eq_add_neg] using h1
          refine mul_le_mul ((div_le_iff₀ hh).mpr (by simpa only [hd_m] using hc1 (y - h • γ) y))
            hu_m (abs_nonneg _) hLc
        have hc2_bd : |(c (y + h • γ) - 2 * c y + c (y - h • γ)) / h ^ 2 * u y| ≤ C2c * M₀ := by
          rw [abs_mul]; exact mul_le_mul (hc2 y γ h hγ hh) (hu0 y) (abs_nonneg _) hC2c
        have hq2_bd : |t * ((q (y + h • γ) - 2 * q y + q (y - h • γ)) / h ^ 2)| ≤ C2q := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact (mul_le_mul ht.2 (hq2 y γ h hγ hh) (abs_nonneg _) zero_le_one).trans
            (by rw [one_mul])
        linarith [(abs_le.mp hp_bd).1, (abs_le.mp hm_bd).1, (abs_le.mp hc2_bd).1,
          (abs_le.mp hq2_bd).2]) x
  -- Step 4: Lower bound from `S₁(A(x)) = tr(A(x)) > 0` and eigenvalue sum, giving `|H_{ij}| ≤ M₂`.
  set Φmax : ℝ := ε + Mc * M₀ + Mq
  have hΦmax_nn : 0 ≤ Φmax := by positivity
  set M₂ : ℝ := (N : ℝ) * Φmax + (N : ℝ) * M₂p
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hφ_bd : ∀ x, |ε - c x * u x + t * q x| ≤ Φmax := fun x ↦ by
    have hcu : |c x * u x| ≤ Mc * M₀ := by
      rw [abs_mul]; exact mul_le_mul (hc0 x) (hu0 x) (abs_nonneg _) hMc
    have htq : |t * q x| ≤ Mq := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul ht.2 (hq0 x) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    calc |ε - c x * u x + t * q x| ≤ |ε - c x * u x| + |t * q x| := abs_add_le _ _
      _ ≤ (|ε| + |c x * u x|) + |t * q x| := by linarith [abs_sub ε (c x * u x)]
      _ ≤ ε + Mc * M₀ + Mq := by rw [abs_of_pos hε]; linarith
  have hu2 : ∀ x (i j : Fin N), |euclidHessian u x i j| ≤ M₂ := fun x i j ↦ by
    have hH_herm : (euclidHessian u x).IsHermitian :=
      hessianMatrix_isHermitian_of_contDiffAt (hu.contDiffAt (x := x))
    refine abs_entry_le_of_isHermitian_dir_le hH_herm (fun γ hγ ↦ ?_) i j
    have htr_A : 0 < (A x).trace := by
      have hS1 := ((isStrictKAdmKW_iff k (A x)).mp (hA_strict x)).2 1 le_rfl hk1
      have htr1 : (A x).trace = elemSymmMatrix 1 (A x) := by
        have h := trace_newtonTensor_mul (N := N) 0 (A x)
        simpa [kwNewtonTensor_zero] using h
      rwa [htr1]
    have htr_H : -((N : ℝ) * Φmax) ≤ (euclidHessian u x).trace := by
      have htr_eq : (A x).trace = (euclidHessian u x).trace +
          (ε - c x * u x + t * q x) * (N : ℝ) := by
        simp only [A, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul]
      have h1 : (ε - c x * u x + t * q x) * (N : ℝ) ≤ Φmax * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (abs_le.mp (hφ_bd x)).2 hN_r.le
      linarith
    have heig_le : ∀ m : Fin N, hH_herm.eigenvalues m ≤ M₂p := fun m ↦ by
      have h1 : hH_herm.eigenvalues m =
          (hH_herm.eigenvectorBasis m).ofLp ⬝ᵥ
            (euclidHessian u x *ᵥ (hH_herm.eigenvectorBasis m).ofLp) := by
        simpa [RCLike.re_to_real, star_trivial] using hH_herm.eigenvalues_eq m
      rw [h1]
      exact hu_dir_upper x (hH_herm.eigenvectorBasis m) (hH_herm.eigenvectorBasis.orthonormal.1 m)
    have htr_sum : (euclidHessian u x).trace = ∑ m : Fin N, hH_herm.eigenvalues m := by
      simpa using hH_herm.trace_eq_sum_eigenvalues
    have heig_ge : ∀ m : Fin N, -M₂ ≤ hH_herm.eigenvalues m := fun m ↦ by
      have hsum_erase : ∑ r ∈ Finset.univ.erase m, hH_herm.eigenvalues r ≤
          ((N : ℝ) - 1) * M₂p := by
        calc ∑ r ∈ Finset.univ.erase m, hH_herm.eigenvalues r
            ≤ ∑ _r ∈ Finset.univ.erase m, M₂p := Finset.sum_le_sum fun r _ ↦ heig_le r
          _ = ((Finset.univ.erase m).card : ℝ) * M₂p := by simp
          _ = ((N : ℝ) - 1) * M₂p := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin,
                Nat.cast_sub hN_pos, Nat.cast_one]
      have hsplit := Finset.add_sum_erase Finset.univ hH_herm.eigenvalues (Finset.mem_univ m)
      rw [← htr_sum] at hsplit
      dsimp only [M₂]
      linarith [hM₂p_nn]
    have hquad_ge : -M₂ ≤ γ.ofLp ⬝ᵥ (euclidHessian u x *ᵥ γ.ofLp) := by
      let b := hH_herm.eigenvectorBasis
      let coords : Fin N → ℝ := fun m ↦ inner ℝ (b m) γ
      have hsum_sq : ∑ m : Fin N, (coords m) ^ 2 = 1 := by
        have hparseval := b.sum_sq_norm_inner_right γ
        simpa only [coords, Real.norm_eq_abs, sq_abs, hγ, one_pow] using hparseval
      have hγ_exp : γ = ∑ m : Fin N, coords m • b m := (b.sum_repr' γ).symm
      have hquad : γ.ofLp ⬝ᵥ (euclidHessian u x *ᵥ γ.ofLp) =
          ∑ m : Fin N, hH_herm.eigenvalues m * (coords m) ^ 2 := by
        have hHγ : euclidHessian u x *ᵥ γ.ofLp =
            ∑ m : Fin N, (coords m * hH_herm.eigenvalues m) • (b m).ofLp := by
          conv_lhs => rw [hγ_exp]
          have hof : (∑ m : Fin N, coords m • b m).ofLp =
              ∑ m : Fin N, coords m • (b m).ofLp := by
            ext r; simp
          rw [hof, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Matrix.mulVec_smul, hH_herm.mulVec_eigenvectorBasis m, smul_smul]
        rw [hHγ, dotProduct_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [dotProduct_smul, smul_eq_mul]
        have hin : γ.ofLp ⬝ᵥ (b m).ofLp = coords m := by
          simp only [coords, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        rw [hin]; ring
      rw [hquad]
      calc -M₂ = ∑ m : Fin N, (-M₂) * (coords m) ^ 2 := by
            rw [← Finset.mul_sum, hsum_sq, mul_one]
        _ ≤ ∑ m : Fin N, hH_herm.eigenvalues m * (coords m) ^ 2 :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (heig_ge m) (sq_nonneg _)
    have hM₂p_le : M₂p ≤ M₂ := by
      dsimp only [M₂]
      have h1 : 1 * M₂p ≤ (N : ℝ) * M₂p :=
        mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hN_pos) hM₂p_nn
      nlinarith
    exact abs_le.mpr ⟨hquad_ge, (hu_dir_upper x γ hγ).trans hM₂p_le⟩
  refine ⟨hu0, hu_lip, hu1, hu2, fun x ↦ mem_kHessianCompactSet.mpr ⟨hA_adm x, ?_, fun i j ↦ ?_⟩⟩
  · rw [hPDE x]; exact hft_lo x
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one]
      exact (abs_add_le _ _).trans (add_le_add (hu2 x i j) (hφ_bd x))
    · rw [mul_zero, add_zero]
      exact (hu2 x i j).trans (le_add_of_nonneg_right hΦmax_nn)

/-- **Master uniform $C^{2,\alpha_0}$ a priori estimate** for the whole-space $k$-Hessian
continuity family ($t \in [0, 1]$), combining `uniform_c2_apriori_kHessian`, compact-cone uniform
ellipticity, and
`PaperLib.Analysis.NonlinearPotentialPDE.KHW.exists_evansKrylov_global_holder`. -/
theorem exists_uniform_c2alpha_apriori_kHessian {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {ε γ₀ Mc Mq Mf Lc Lq Lf C2c C2q C2f : ℝ}
    (hε : 0 < ε) (hγ₀ : 0 < γ₀)
    (hMc : 0 ≤ Mc) (hMq : 0 ≤ Mq) (hMf : 0 ≤ Mf)
    (hLc : 0 ≤ Lc) (hLq : 0 ≤ Lq) (hLf : 0 ≤ Lf)
    (hC2c : 0 ≤ C2c) (hC2q : 0 ≤ C2q) (hC2f : 0 ≤ C2f) :
    ∃ (M₀ M₁ M₂ M_A lam₀ Lam₀ C_H : ℝ) (α₀ : ℝ≥0),
      0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M_A ∧ 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 < C_H ∧
      0 < α₀ ∧ α₀ < 1 ∧
      ∀ (c q f : EuclideanSpace ℝ (Fin N) → ℝ),
        (∀ x, γ₀ ≤ c x) →
        (∀ x, (Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε ≤ f x) →
        (∀ x, |c x| ≤ Mc) → (∀ x y, |c x - c y| ≤ Lc * dist x y) →
        (∀ x γ h, ‖γ‖ = 1 → 0 < h →
          |(c (x + h • γ) - 2 * c x + c (x - h • γ)) / h ^ 2| ≤ C2c) →
        (∀ x, |q x| ≤ Mq) → (∀ x y, |q x - q y| ≤ Lq * dist x y) →
        (∀ x γ h, ‖γ‖ = 1 → 0 < h →
          |(q (x + h • γ) - 2 * q x + q (x - h • γ)) / h ^ 2| ≤ C2q) →
        (∀ x, |f x| ≤ Mf) → (∀ x y, |f x - f y| ≤ Lf * dist x y) →
        (∀ x γ h, ‖γ‖ = 1 → 0 < h →
          |(f (x + h • γ) - 2 * f x + f (x - h • γ)) / h ^ 2| ≤ C2f) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiff ℝ 2 u → Bornology.IsBounded (range u) →
          (∀ x, IsKAdmissibleMatrix k (euclidHessian u x + (ε - c x * u x + t * q x) • 1)) →
          (∀ x, kHessianRpow k (euclidHessian u x + (ε - c x * u x + t * q x) • 1) =
            (1 - t) * ((Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε) + t * f x) →
          (∀ x, |u x| ≤ M₀) ∧
          (∀ x (i : Fin N), |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ M₁) ∧
          (∀ x (i j : Fin N), |euclidHessian u x i j| ≤ M₂) ∧
          (∀ x, euclidHessian u x + (ε - c x * u x + t * q x) • 1 ∈
            kHessianCompactSet k ε M_A) ∧
          (∀ x y (i j : Fin N), |euclidHessian u x i j - euclidHessian u y i j| ≤
            C_H * dist x y ^ (α₀ : ℝ)) := by
  have hN_ne : NeZero N := ⟨by omega⟩
  set M₀ : ℝ := (Mf + Mq) / γ₀
  set M₁ : ℝ := (Lf + Lc * M₀ + Lq) / γ₀
  set M₂p : ℝ := (C2f + 2 * Lc * M₁ + C2c * M₀ + C2q) / γ₀
  set Φmax : ℝ := ε + Mc * M₀ + Mq
  set M₂ : ℝ := (N : ℝ) * Φmax + (N : ℝ) * M₂p
  set M_A : ℝ := M₂ + Φmax
  have hM₀ : 0 ≤ M₀ := by positivity
  have hM₁ : 0 ≤ M₁ := by positivity
  have hM₂p : 0 ≤ M₂p := by positivity
  have hΦmax : 0 ≤ Φmax := by positivity
  have hM₂ : 0 ≤ M₂ := by positivity
  have hMA : 0 ≤ M_A := by positivity
  let K : Set (Matrix (Fin N) (Fin N) ℝ) := kHessianCompactSet k ε M_A
  obtain ⟨lam₀, Lam₀, hlam₀, hle₀, hK_ell⟩ :=
    exists_uniform_ellipticity_kHessianRpowGrad_on_compact hk1 hkN
      (isCompact_kHessianCompactSet ε M_A)
      (fun A hA ↦ isStrictKAdmissibleMatrix_of_mem_kHessianCompactSet hk1 hkN hε hA)
  obtain ⟨α₀, hα₀_pos, hα₀_lt1, hEK⟩ :=
    @PaperLib.Analysis.NonlinearPotentialPDE.KHW.exists_evansKrylov_global_holder
      N hN_ne lam₀ Lam₀ hlam₀ hle₀
  set Cφ : ℝ :=
    max (Lc * M₀ + Mc * M₁ + Lq) (Mc * ((N : ℝ) ^ 2 * M₂) + 2 * Lc * M₁ + C2c * M₀ + C2q)
  set Cg : ℝ := max Lf C2f
  have hCφ : 0 ≤ Cφ := (by positivity : 0 ≤ Lc * M₀ + Mc * M₁ + Lq).trans (le_max_left _ _)
  have hCg : 0 ≤ Cg := hLf.trans (le_max_left _ _)
  obtain ⟨C_H, hC_H_pos, hEK_app⟩ := hEK M₂ Cφ Cg hM₂ hCφ hCg
  refine ⟨M₀, M₁, M₂, M_A, lam₀, Lam₀, C_H, α₀, hM₀, hM₁, hM₂, hMA, hlam₀, hle₀, hC_H_pos,
    hα₀_pos, hα₀_lt1, ?_⟩
  intro c q f hc_lo hf_lo hc0 hc1 hc2 hq0 hq1 hq2 hf0 hf1 hf2 t ht u hu hu_bdd hA_adm hPDE
  obtain ⟨hu0, hu_lip, hu1, hu2, hA_K⟩ := uniform_c2_apriori_kHessian hk1 hkN hε hγ₀
    hMc hMq hMf hLc hLq hLf hC2c hC2q hC2f hc_lo hf_lo hc0 hc1 hc2 hq0 hq1 hq2 hf0 hf1 hf2
    ht hu hu_bdd hA_adm hPDE
  have hu_lip' : ∀ x y, |u x - u y| ≤ M₁ * dist x y := hu_lip
  refine ⟨hu0, hu1, hu2, hA_K, ?_⟩
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ε - c x * u x + t * q x
  let g : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ (1 - t) * ((Nat.choose N k : ℝ) ^ ((k : ℝ)⁻¹) * ε) + t * f x
  have hK_conv : Convex ℝ K := convex_kHessianCompactSet hk1 hkN ε M_A
  refine hEK_app K (kHessianRpow k) (kHessianRpowGrad k) u φ g
    (fun A hA ↦ ⟨kHessianRpowGrad_isHermitian k
      ((isKAdmissibleMatrix_iff k A).mp (mem_kHessianCompactSet.mp hA).1).1,
      fun ξ ↦ (hK_ell A hA ξ).1, fun ξ ↦ (hK_ell A hA ξ).2⟩)
    (fun A hA B hB ↦ kHessianRpow_sub_le_trace_kHessianRpowGrad hk1 hkN
      (isStrictKAdmissibleMatrix_of_mem_kHessianCompactSet hk1 hkN hε hA)
      (mem_kHessianCompactSet.mp hB).1)
    (fun A hA B hB ↦ by
      let seg : ℝ → Matrix (Fin N) (Fin N) ℝ := fun s ↦ A + s • (B - A)
      have hseg_K : ∀ s ∈ Set.Icc (0 : ℝ) 1, seg s ∈ K := fun s hs ↦ by
        have hcomb : seg s = (1 - s) • A + s • B := by
          simp only [seg, sub_smul, one_smul, smul_sub]; abel
        rw [hcomb]; exact hK_conv hA hB (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun r ↦ kHessianRpow k (seg r))
            ((kHessianRpowGrad k (seg s) * (B - A)).trace) s := fun s hs ↦ by
        have hstrict :=
          isStrictKAdmissibleMatrix_of_mem_kHessianCompactSet hk1 hkN hε (hseg_K s hs)
        have hpos := ((isStrictKAdmKW_iff k _).mp hstrict).2 k hk1 le_rfl
        have hseg_d : HasDerivAt seg (B - A) s := by
          have h0 := ((hasDerivAt_id s).smul_const (B - A)).const_add A
          rw [one_smul] at h0
          exact h0
        have hcomp : HasDerivAt (fun r ↦ kHessianRpow k (seg r))
            (traceMulLeftCLM (kHessianRpowGrad k (seg s)) (B - A)) s :=
          (hasFDerivAt_kHessianRpow hk1 hpos).comp_hasDerivAt s hseg_d
        rwa [traceMulLeftCLM_apply] at hcomp
      obtain ⟨s, hs_mem, hs_eq⟩ := exists_hasDerivAt_eq_slope (fun r ↦ kHessianRpow k (seg r))
        (fun s ↦ (kHessianRpowGrad k (seg s) * (B - A)).trace) zero_lt_one
        (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hderiv s ⟨hs.1.le, hs.2.le⟩)
      have hC_mem : seg s ∈ K := hseg_K s ⟨hs_mem.1.le, hs_mem.2.le⟩
      refine ⟨kHessianRpowGrad k (seg s),
        kHessianRpowGrad_isHermitian k
          ((isKAdmissibleMatrix_iff k _).mp (mem_kHessianCompactSet.mp hC_mem).1).1,
        fun ξ ↦ (hK_ell _ hC_mem ξ).1, fun ξ ↦ (hK_ell _ hC_mem ξ).2, ?_⟩
      have h0 : seg 0 = A := by simp [seg]
      have h1 : seg 1 = B := by simp [seg]
      rw [h0, h1, sub_zero, div_one] at hs_eq
      exact hs_eq.symm)
    hu hA_K hPDE hu2
    (fun x y ↦ by
      have hsplit : φ x - φ y = -(c x - c y) * u x - c y * (u x - u y) + t * (q x - q y) := by
        dsimp only [φ]; ring
      rw [hsplit]
      have h1 : |-(c x - c y) * u x| ≤ Lc * M₀ * dist x y := by
        rw [abs_mul, abs_neg]
        calc |c x - c y| * |u x| ≤ (Lc * dist x y) * M₀ :=
              mul_le_mul (hc1 x y) (hu0 x) (abs_nonneg _) (by positivity)
          _ = Lc * M₀ * dist x y := by ring
      have h2 : |c y * (u x - u y)| ≤ Mc * M₁ * dist x y := by
        rw [abs_mul]
        calc |c y| * |u x - u y| ≤ Mc * (M₁ * dist x y) :=
              mul_le_mul (hc0 y) (hu_lip' x y) (abs_nonneg _) hMc
          _ = Mc * M₁ * dist x y := by ring
      have h3 : |t * (q x - q y)| ≤ Lq * dist x y := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_mul ht.2 (hq1 x y) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      calc |-(c x - c y) * u x - c y * (u x - u y) + t * (q x - q y)|
          ≤ |-(c x - c y) * u x - c y * (u x - u y)| + |t * (q x - q y)| := abs_add_le _ _
        _ ≤ (|-(c x - c y) * u x| + |c y * (u x - u y)|) + |t * (q x - q y)| := by
            linarith [abs_sub (-(c x - c y) * u x) (c y * (u x - u y))]
        _ ≤ (Lc * M₀ + Mc * M₁ + Lq) * dist x y := by linarith
        _ ≤ Cφ * dist x y := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    (fun x γ h hγ hh ↦ by
      have hne : h ≠ 0 := hh.ne'
      have hid : (φ (x + h • γ) - 2 * φ x + φ (x - h • γ)) / h ^ 2 =
          -c x * ((u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2) -
            (c (x + h • γ) - c x) / h * ((u (x + h • γ) - u x) / h) -
            (c (x - h • γ) - c x) / h * ((u (x - h • γ) - u x) / h) -
            (c (x + h • γ) - 2 * c x + c (x - h • γ)) / h ^ 2 * u x +
            t * ((q (x + h • γ) - 2 * q x + q (x - h • γ)) / h ^ 2) := by
        dsimp only [φ]; field_simp; ring
      rw [hid]
      have hu_d2 : |(u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2| ≤ (N : ℝ) ^ 2 * M₂ :=
        (lipschitz_and_second_diff_of_contDiff_two hu hM₁ hM₂ hu1 hu2).2 x γ h hγ hh
      have hd_p : dist (x + h • γ) x = h := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le, hγ, mul_one]
      have hd_m : dist (x - h • γ) x = h := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hh.le, hγ,
          mul_one]
      have h1 : |-c x * ((u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2)| ≤
          Mc * ((N : ℝ) ^ 2 * M₂) := by
        rw [abs_mul, abs_neg]; exact mul_le_mul (hc0 x) hu_d2 (abs_nonneg _) hMc
      have h2 : |(c (x + h • γ) - c x) / h * ((u (x + h • γ) - u x) / h)| ≤ Lc * M₁ := by
        rw [abs_mul, abs_div, abs_div, abs_of_pos hh]
        exact mul_le_mul ((div_le_iff₀ hh).mpr (by simpa only [hd_p] using hc1 (x + h • γ) x))
          ((div_le_iff₀ hh).mpr (by simpa only [hd_p] using hu_lip' (x + h • γ) x))
          (by positivity) hLc
      have h3 : |(c (x - h • γ) - c x) / h * ((u (x - h • γ) - u x) / h)| ≤ Lc * M₁ := by
        rw [abs_mul, abs_div, abs_div, abs_of_pos hh]
        exact mul_le_mul ((div_le_iff₀ hh).mpr (by simpa only [hd_m] using hc1 (x - h • γ) x))
          ((div_le_iff₀ hh).mpr (by simpa only [hd_m] using hu_lip' (x - h • γ) x))
          (by positivity) hLc
      have h4 : |(c (x + h • γ) - 2 * c x + c (x - h • γ)) / h ^ 2 * u x| ≤ C2c * M₀ := by
        rw [abs_mul]; exact mul_le_mul (hc2 x γ h hγ hh) (hu0 x) (abs_nonneg _) hC2c
      have h5 : |t * ((q (x + h • γ) - 2 * q x + q (x - h • γ)) / h ^ 2)| ≤ C2q := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_mul ht.2 (hq2 x γ h hγ hh) (abs_nonneg _) zero_le_one).trans
          (by rw [one_mul])
      have htri : |-c x * ((u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2) -
            (c (x + h • γ) - c x) / h * ((u (x + h • γ) - u x) / h) -
            (c (x - h • γ) - c x) / h * ((u (x - h • γ) - u x) / h) -
            (c (x + h • γ) - 2 * c x + c (x - h • γ)) / h ^ 2 * u x +
            t * ((q (x + h • γ) - 2 * q x + q (x - h • γ)) / h ^ 2)| ≤
          Mc * ((N : ℝ) ^ 2 * M₂) + 2 * Lc * M₁ + C2c * M₀ + C2q := by
        have ha1 := abs_add_le
          (-c x * ((u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2) -
            (c (x + h • γ) - c x) / h * ((u (x + h • γ) - u x) / h) -
            (c (x - h • γ) - c x) / h * ((u (x - h • γ) - u x) / h) -
            (c (x + h • γ) - 2 * c x + c (x - h • γ)) / h ^ 2 * u x)
          (t * ((q (x + h • γ) - 2 * q x + q (x - h • γ)) / h ^ 2))
        have ha2 := abs_sub
          (-c x * ((u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2) -
            (c (x + h • γ) - c x) / h * ((u (x + h • γ) - u x) / h) -
            (c (x - h • γ) - c x) / h * ((u (x - h • γ) - u x) / h))
          ((c (x + h • γ) - 2 * c x + c (x - h • γ)) / h ^ 2 * u x)
        have ha3 := abs_sub
          (-c x * ((u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2) -
            (c (x + h • γ) - c x) / h * ((u (x + h • γ) - u x) / h))
          ((c (x - h • γ) - c x) / h * ((u (x - h • γ) - u x) / h))
        have ha4 := abs_sub
          (-c x * ((u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2))
          ((c (x + h • γ) - c x) / h * ((u (x + h • γ) - u x) / h))
        linarith
      exact htri.trans (le_max_right _ _))
    (fun x y ↦ by
      have hsub : g x - g y = t * (f x - f y) := by dsimp only [g]; ring
      rw [hsub, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul ht.2 (hf1 x y) (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
    (fun x γ h hγ hh ↦ by
      have hd2 : (g (x + h • γ) - 2 * g x + g (x - h • γ)) / h ^ 2 =
          t * ((f (x + h • γ) - 2 * f x + f (x - h • γ)) / h ^ 2) := by dsimp only [g]; ring
      rw [hd2, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul ht.2 (hf2 x γ h hγ hh) (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact le_max_right _ _))

end APrioriEstimates

end TauCeti.PDE
