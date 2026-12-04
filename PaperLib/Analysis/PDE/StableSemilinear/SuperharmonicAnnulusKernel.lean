/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import PaperLib.Analysis.PDE.StableSemilinear.SuperharmonicBall

/-!
# Annular Cutoffs and Newtonian-Kernel Estimates for Superharmonic Functions

Annular radial kernel bounds, smooth annular cutoff construction with scale-invariant derivative
estimates, and weighted `L¹` branch bounds on `EuclideanSpace ℝ (Fin n)` (`n ≥ 3`):

1. Exterior and interior `‖x‖ ^ s` annular bounds
   (`PaperLib.Analysis.PDE.setIntegral_annulus_rpow_compl_le`,
   `PaperLib.Analysis.PDE.setIntegral_annulus_rpow_ball_le`) and the `ℝⁿ` Riesz-kernel convolution
   bound `PaperLib.Analysis.PDE.integrable_and_integral_norm_sub_rpow_mul_norm_rpow_le`.
2. Smooth annular cutoffs supported in `ball 0 (4 * R) \ closedBall 0 (r / 4)` and equal to `1`
   near `closedBall 0 (2 * R) \ ball 0 (r / 2)`
   (`PaperLib.Analysis.PDE.exists_annular_cutoff_bounds`).
3. Green-identity bound for `∫ (η * (-Δ u)) * ‖y‖ ^ (2 - n)` and Tonelli-Fubini annular branch
   bounds (`PaperLib.Analysis.PDE.integral_cutoff_mul_neg_laplacian_rpow_le`,
   `PaperLib.Analysis.PDE.lintegral_annulus_branch_le`).

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Analysis.PDE.setIntegral_annulus_rpow_compl_le`: exterior annular integral bound for
  `‖x‖ ^ s` when `(n : ℝ) + s ≤ -1`.
- `PaperLib.Analysis.PDE.setIntegral_annulus_rpow_ball_le`: annular integral bound for
  `‖x‖ ^ (1 - n)` via the enclosing ball `ball 0 R`.
- `PaperLib.Analysis.PDE.integrable_and_integral_norm_sub_rpow_mul_norm_rpow_le`: Riesz convolution
  integrability and scaling bound for `‖x - y‖ ^ (1 - n) * ‖x‖ ^ (1 - n)` in `n ≥ 3`.
- `PaperLib.Analysis.PDE.exists_annular_cutoff_bounds`: smooth annular cutoff with `r⁻¹`/`R⁻¹`
  derivative bounds.
- `PaperLib.Analysis.PDE.rpow_neg_mul_setIntegral_le_setAverage`: scaling comparison between
  `t⁻ⁿ ∫ |u|` and annular set averages.
- `PaperLib.Analysis.PDE.norm_fderiv_newtonianKernel_le_rpow`: global norm bound on the derivative
  of the Newtonian kernel in dimension `n ≥ 3`.
- `PaperLib.Analysis.PDE.integral_cutoff_mul_neg_laplacian_rpow_le`: weighted Green-identity bound
  on the annular cutoff.
- `PaperLib.Analysis.PDE.lintegral_annulus_branch_le`: Tonelli-Fubini branch estimate for the
  annular cutoff-Newtonian kernel.
-/

noncomputable section

namespace PaperLib.Analysis.PDE

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
  TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

section AnnularKernels

private lemma integrableOn_norm_rpow_compl_closedBall {n : ℕ} (hn : 1 ≤ n) {s R : ℝ} (hR : 0 < R)
    (hs : s < -(n : ℝ)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ s) (closedBall 0 R)ᶜ := by
  cases n with
  | zero => omega
  | succ m =>
    exact (integrableOn_norm_rpow_compl_closedBall_iff (E := EuclideanSpace ℝ (Fin (m + 1)))
      (mu := volume) hR).2 (by simpa [finrank_euclideanSpace_fin] using hs)

private lemma integral_norm_rpow_compl_closedBall {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s < -(n : ℝ)) {R : ℝ} (hR : 0 < R) :
    ∫ x : EuclideanSpace ℝ (Fin n) in (closedBall 0 R)ᶜ, ‖x‖ ^ s =
      (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        (-R ^ ((n : ℝ) + s) / ((n : ℝ) + s)) := by
  cases n with
  | zero => omega
  | succ m =>
    let f : ℝ → ℝ := (Ioi R).indicator fun r ↦ r ^ s
    have hnorm : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ f ‖x‖) =
        (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)ᶜ.indicator fun x ↦ ‖x‖ ^ s := by
      funext x; simp [f, Set.indicator, mem_closedBall, not_le]
    rw [← integral_indicator isClosed_closedBall.measurableSet.compl, ← hnorm,
      integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin]
    simp only [nsmul_eq_mul, smul_eq_mul, mul_assoc]
    refine congrArg (fun x : ℝ ↦
      ((m + 1 : ℕ) : ℝ) * (volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) * x)) ?_
    have heq : EqOn (fun r : ℝ ↦ r ^ ((m + 1) - 1) * f r)
        ((Ioi R).indicator fun r ↦ r ^ (((m + 1 : ℕ) : ℝ) - 1 + s)) (Ioi 0) := fun r hr ↦ by
      by_cases h : R < r
      · simp only [f, indicator_of_mem (show r ∈ Ioi R from h),
          ← Real.rpow_natCast r ((m + 1) - 1), Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hr]
      · simp [f, h]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 (Ioi_subset_Ioi hR.le),
      integral_Ioi_rpow_of_lt (a := ((m + 1 : ℕ) : ℝ) - 1 + s) (by linarith) hR]
    ring_nf

/-- Exterior annular integral bound for `‖x‖ ^ s` when `(n : ℝ) + s ≤ -1`. -/
public theorem setIntegral_annulus_rpow_compl_le {n : ℕ} (hn : 1 ≤ n) {s r R : ℝ}
    (hr : 0 < r) (hns : (n : ℝ) + s ≤ -1) :
    ∫ x : EuclideanSpace ℝ (Fin n) in ball 0 R \ closedBall 0 r, ‖x‖ ^ s ≤
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) * r ^ ((n : ℝ) + s) := by
  have hs : s < -(n : ℝ) := by linarith
  have hdiv : r ^ ((n : ℝ) + s) / (-((n : ℝ) + s)) ≤ r ^ ((n : ℝ) + s) :=
    div_le_self (Real.rpow_nonneg hr.le _) (by linarith)
  have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) R \ closedBall 0 r ⊆ (closedBall 0 r)ᶜ :=
    fun _ h ↦ h.2
  calc ∫ x : EuclideanSpace ℝ (Fin n) in ball 0 R \ closedBall 0 r, ‖x‖ ^ s
      ≤ ∫ x : EuclideanSpace ℝ (Fin n) in (closedBall 0 r)ᶜ, ‖x‖ ^ s :=
        setIntegral_mono_set
          (integrableOn_norm_rpow_compl_closedBall hn hr hs)
          (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset
    _ = (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          (r ^ ((n : ℝ) + s) / (-((n : ℝ) + s))) := by
        rw [integral_norm_rpow_compl_closedBall hn hs hr, neg_div, ← div_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (by positivity)

/-- Annular integral bound for `‖x‖ ^ (1 - n)` via the enclosing ball `ball 0 R`. -/
public theorem setIntegral_annulus_rpow_ball_le {n : ℕ} {r R : ℝ} (hR : 0 < R) :
    ∫ x : EuclideanSpace ℝ (Fin n) in ball 0 R \ closedBall 0 r, ‖x‖ ^ (1 - (n : ℝ)) ≤
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) * R := by
  calc ∫ x : EuclideanSpace ℝ (Fin n) in ball 0 R \ closedBall 0 r, ‖x‖ ^ (1 - (n : ℝ))
      ≤ ∫ x : EuclideanSpace ℝ (Fin n) in ball 0 R, ‖x‖ ^ (1 - (n : ℝ)) :=
        setIntegral_mono_set
          (integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith))
          (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) sdiff_subset.eventuallySubset
    _ = _ := by
        rw [integral_norm_rpow_ball (E := EuclideanSpace ℝ (Fin n))
            (by rw [finrank_euclideanSpace_fin]; linarith) hR.le,
          finrank_euclideanSpace_fin, show (n : ℝ) + (1 - (n : ℝ)) = 1 by ring,
          Real.rpow_one, div_one]

/-- Integrability and scaling bound for the Riesz-type convolution
`∫ x, ‖x - y‖ ^ (1 - n) * ‖x‖ ^ (1 - n)` in dimension `n ≥ 3`. -/
public theorem integrable_and_integral_norm_sub_rpow_mul_norm_rpow_le {n : ℕ} (hn : 3 ≤ n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let C_conv : ℝ := (n : ℝ) * ωₙ * (6 * (2 : ℝ) ^ (n - 1 : ℕ))
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (1 - (n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ))) ∧
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x - y‖ ^ (1 - (n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ)) ≤
        C_conv * ‖y‖ ^ (2 - (n : ℝ)) := by
  intro ωₙ C_conv
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hrpow_half {t : ℝ} (ht : 0 ≤ t) :
      (t / 2) ^ (1 - (n : ℝ)) = (2 : ℝ) ^ (n - 1 : ℕ) * t ^ (1 - (n : ℝ)) := by
    rw [Real.div_rpow ht zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
      show -(1 - (n : ℝ)) = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; ring,
      Real.rpow_natCast, mul_comm]
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (‖y‖ / 2)
  let B₂ : Set (EuclideanSpace ℝ (Fin n)) := ball y (4 * ‖y‖)
  let B₃ : Set (EuclideanSpace ℝ (Fin n)) := (closedBall 0 (2 * ‖y‖))ᶜ
  let c₀ : ℝ := (2 : ℝ) ^ (n - 1 : ℕ) * ‖y‖ ^ (1 - (n : ℝ))
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c₀ * ‖x‖ ^ (1 - (n : ℝ))
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c₀ * ‖y - x‖ ^ (1 - (n : ℝ))
  let f₃ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (2 : ℝ) ^ (n - 1 : ℕ) * ‖x‖ ^ (2 - 2 * (n : ℝ))
  have hi1 : Integrable (B₁.indicator f₁) := (integrable_indicator_iff measurableSet_ball).2
    ((integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul c₀)
  have hi2 : Integrable (B₂.indicator f₂) := (integrable_indicator_iff measurableSet_ball).2
    ((integrableOn_norm_sub_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith) y).const_mul
      c₀)
  have hi3 : Integrable (B₃.indicator f₃) :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet.compl).2
      ((integrableOn_norm_rpow_compl_closedBall (by omega) (by linarith) (by linarith)).const_mul _)
  have hdom (x : EuclideanSpace ℝ (Fin n)) :
      ‖‖x - y‖ ^ (1 - (n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ))‖ ≤
        (B₁.indicator f₁ + B₂.indicator f₂ + B₃.indicator f₃) x := by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    have hnn1 : 0 ≤ B₁.indicator f₁ x := indicator_nonneg (fun _ _ ↦ by positivity) _
    have hnn2 : 0 ≤ B₂.indicator f₂ x := indicator_nonneg (fun _ _ ↦ by positivity) _
    have hnn3 : 0 ≤ B₃.indicator f₃ x := indicator_nonneg (fun _ _ ↦ by positivity) _
    by_cases hx1 : x ∈ B₁
    · have hxy : ‖y‖ / 2 ≤ ‖x - y‖ := by
        have hx' : ‖x‖ < ‖y‖ / 2 := mem_ball_zero_iff.1 hx1
        linarith [norm_sub_norm_le y x, norm_sub_rev x y]
      have hbd : ‖x - y‖ ^ (1 - (n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ)) ≤ f₁ x :=
        mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_nonpos (by linarith) hxy
          (by linarith)).trans_eq (hrpow_half hy0.le)) (Real.rpow_nonneg (norm_nonneg _) _)
      simp only [Pi.add_apply]; linarith [indicator_of_mem hx1 f₁]
    · by_cases hx3 : x ∈ B₃
      · have hx' : 2 * ‖y‖ < ‖x‖ := not_le.1 (by simpa [B₃, mem_closedBall_zero_iff] using hx3)
        have h1 : ‖x - y‖ ^ (1 - (n : ℝ)) ≤ (2 : ℝ) ^ (n - 1 : ℕ) * ‖x‖ ^ (1 - (n : ℝ)) :=
          (Real.rpow_le_rpow_of_nonpos (by linarith)
            (by linarith [norm_sub_norm_le x y] : ‖x‖ / 2 ≤ ‖x - y‖)
            (by linarith)).trans_eq (hrpow_half (norm_nonneg x))
        have hbd : ‖x - y‖ ^ (1 - (n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ)) ≤ f₃ x :=
          (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq (by
            rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < ‖x‖),
              show (1 - (n : ℝ)) + (1 - (n : ℝ)) = 2 - 2 * (n : ℝ) by ring])
        simp only [Pi.add_apply]; linarith [indicator_of_mem hx3 f₃]
      · have hx_le : ‖x‖ ≤ 2 * ‖y‖ := by simpa [B₃, mem_closedBall_zero_iff] using hx3
        have hx_ge : ‖y‖ / 2 ≤ ‖x‖ := by simpa [B₁, mem_ball_zero_iff] using hx1
        have hx2 : x ∈ B₂ := by rw [mem_ball, dist_eq_norm]; linarith [norm_sub_le x y]
        have h1 : ‖x‖ ^ (1 - (n : ℝ)) ≤ c₀ :=
          (Real.rpow_le_rpow_of_nonpos (by linarith) hx_ge (by linarith)).trans_eq
            (hrpow_half hy0.le)
        have hbd : ‖x - y‖ ^ (1 - (n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ)) ≤ f₂ x := by
          rw [norm_sub_rev x y]
          exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq
            (mul_comm _ _)
        simp only [Pi.add_apply]; linarith [indicator_of_mem hx2 f₂]
  have hint := (hi1.add hi2 |>.add hi3).mono' (by fun_prop) (.of_forall hdom)
  refine ⟨hint, (integral_mono hint (hi1.add hi2 |>.add hi3) fun x ↦ ?_).trans ?_⟩
  · simpa [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))] using hdom x
  have hpow_y : ‖y‖ ^ (1 - (n : ℝ)) * ‖y‖ = ‖y‖ ^ (2 - (n : ℝ)) := by
    conv_lhs => rhs; rw [← Real.rpow_one ‖y‖]
    rw [← Real.rpow_add hy0]; ring_nf
  have hI1 :
      ∫ x, B₁.indicator f₁ x ≤ (n : ℝ) * ωₙ * (2 : ℝ) ^ (n - 1 : ℕ) * ‖y‖ ^ (2 - (n : ℝ)) := by
    rw [integral_indicator measurableSet_ball, integral_const_mul,
      integral_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith) (by linarith),
      finrank_euclideanSpace_fin, show (n : ℝ) + (1 - (n : ℝ)) = 1 by ring, Real.rpow_one, div_one]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith : ‖y‖ / 2 ≤ ‖y‖)
      (by positivity)) (by positivity)).trans_eq (by dsimp [c₀, ωₙ]; rw [← hpow_y]; ring)
  have hI2 : ∫ x, B₂.indicator f₂ x =
      (n : ℝ) * ωₙ * ((4 : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ)) * ‖y‖ ^ (2 - (n : ℝ)) := by
    rw [integral_indicator measurableSet_ball, integral_const_mul,
      integral_norm_sub_rpow_ball (by rw [finrank_euclideanSpace_fin]; linarith) (by linarith) y,
      finrank_euclideanSpace_fin, show (n : ℝ) + (1 - (n : ℝ)) = 1 by ring, Real.rpow_one, div_one]
    calc c₀ * ((n : ℝ) * ωₙ * (4 * ‖y‖))
        = (n : ℝ) * ωₙ * ((4 : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ)) * (‖y‖ ^ (1 - (n : ℝ)) * ‖y‖) := by
          dsimp [c₀]; ring
      _ = _ := by rw [hpow_y]
  have hI3 :
      ∫ x, B₃.indicator f₃ x ≤ (n : ℝ) * ωₙ * (2 : ℝ) ^ (n - 1 : ℕ) * ‖y‖ ^ (2 - (n : ℝ)) := by
    rw [integral_indicator isClosed_closedBall.measurableSet.compl, integral_const_mul,
      integral_norm_rpow_compl_closedBall (by omega) (by linarith) (by linarith)]
    have hneg : -(2 * ‖y‖) ^ ((n : ℝ) + (2 - 2 * (n : ℝ))) / ((n : ℝ) + (2 - 2 * (n : ℝ))) ≤
        ‖y‖ ^ (2 - (n : ℝ)) := by
      rw [show (n : ℝ) + (2 - 2 * (n : ℝ)) = 2 - (n : ℝ) by ring, neg_div, ← div_neg, neg_sub]
      have h1 : (2 * ‖y‖) ^ (2 - (n : ℝ)) / ((n : ℝ) - 2) ≤ (2 * ‖y‖) ^ (2 - (n : ℝ)) :=
        div_le_self (Real.rpow_nonneg (by positivity) _) (by linarith : (1 : ℝ) ≤ (n : ℝ) - 2)
      exact h1.trans (Real.rpow_le_rpow_of_nonpos hy0 (by linarith) (by linarith))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hneg (by positivity))
      (by positivity)).trans_eq (by dsimp [ωₙ]; ring)
  rw [show ∫ x, (B₁.indicator f₁ + B₂.indicator f₂ + B₃.indicator f₃) x =
    (∫ x, B₁.indicator f₁ x) + (∫ x, B₂.indicator f₂ x) + ∫ x, B₃.indicator f₃ x from
      (integral_add (hi1.add hi2) hi3).trans (congrArg (· + _) (integral_add hi1 hi2))]
  dsimp [C_conv]; linarith

end AnnularKernels

section AnnularCutoff

private lemma cutoff_piece_deriv_bounds {n : ℕ} {η η' : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {c t δ K_η : ℝ}
    (ht : 0 < t) (hK₁ : c / δ ≤ K_η) (hK₂ : c / δ ^ 2 ≤ K_η)
    (hη' : ContDiff ℝ ∞ η') (hgrad : ‖∇ η' y‖ ≤ c / (δ * t))
    (hhess : ‖fderiv ℝ (∇ η') y‖ ≤ c / (δ * t) ^ 2)
    (hfd : ‖fderiv ℝ η y‖ = ‖fderiv ℝ η' y‖)
    (hfd2 : ‖fderiv ℝ (fderiv ℝ η) y‖ = ‖fderiv ℝ (fderiv ℝ η') y‖) :
    ‖fderiv ℝ η y‖ ≤ K_η / t ∧ ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ K_η / t ^ 2 ∧
      |Δ η y| ≤ (n : ℝ) * (K_η / t ^ 2) := by
  have hg1 : ‖fderiv ℝ η y‖ ≤ K_η / t := by
    rw [hfd, ← norm_gradient_eq_norm_fderiv]
    refine hgrad.trans ?_; rw [← div_div]
    exact div_le_div_of_nonneg_right hK₁ ht.le
  have hg2 : ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ K_η / t ^ 2 := by
    rw [hfd2]
    refine (norm_fderiv_fderiv_le_gradient (hη'.of_le (by simp)) y).trans (hhess.trans ?_)
    rw [mul_pow, ← div_div]
    exact div_le_div_of_nonneg_right hK₂ (sq_nonneg t)
  exact ⟨hg1, hg2, by simpa [finrank_euclideanSpace_fin] using
    (norm_laplacian_le η y).trans (mul_le_mul_of_nonneg_left hg2 (Nat.cast_nonneg _))⟩

private lemma annularCutoff_ev_zero_in {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {ηo ηi : EuclideanSpace ℝ (Fin n) → ℝ}
    (ho_one : EqOn ηo 1 (closedBall 0 (9 / 4 * R)))
    (hi_one : EqOn ηi 1 (closedBall 0 (9 / 32 * r)))
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 9 / 32 * r) :
    (fun z ↦ ηo z - ηi z) =ᶠ[𝓝 y] fun _ ↦ 0 :=
  Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)) fun z hz ↦ by
    have hz' : ‖z‖ < 9 / 32 * r := mem_ball_zero_iff.1 hz
    have hzo : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 / 4 * R) :=
      mem_closedBall_zero_iff.2 (by linarith)
    have hzi : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 / 32 * r) :=
      mem_closedBall_zero_iff.2 hz'.le
    simp [ho_one hzo, hi_one hzi]

private lemma annularCutoff_ev_zero_out {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {ηo ηi : EuclideanSpace ℝ (Fin n) → ℝ}
    (ho_ts : tsupport ηo ⊆ closedBall 0 (15 / 4 * R))
    (hi_ts : tsupport ηi ⊆ closedBall 0 (15 / 32 * r))
    {y : EuclideanSpace ℝ (Fin n)} (hy : 15 / 4 * R < ‖y‖) :
    (fun z ↦ ηo z - ηi z) =ᶠ[𝓝 y] fun _ ↦ 0 :=
  Filter.Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds
    (show y ∉ closedBall 0 (15 / 4 * R) by simpa [mem_closedBall_zero_iff] using hy))
    fun z hz ↦ by
      have hz' : 15 / 4 * R < ‖z‖ := not_le.1 (by simpa [mem_closedBall_zero_iff] using hz)
      have hzi : z ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (15 / 32 * r) := by
        rw [mem_closedBall_zero_iff]; linarith
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (ho_ts h),
        image_eq_zero_of_notMem_tsupport fun h ↦ hzi (hi_ts h)]

private lemma annularCutoff_ev_one {n : ℕ} {r R : ℝ}
    {ηo ηi : EuclideanSpace ℝ (Fin n) → ℝ}
    (ho_one : EqOn ηo 1 (closedBall 0 (9 / 4 * R)))
    (hi_ts : tsupport ηi ⊆ closedBall 0 (15 / 32 * r))
    {y : EuclideanSpace ℝ (Fin n)} (hy1 : 15 / 32 * r < ‖y‖) (hy2 : ‖y‖ < 9 / 4 * R) :
    (fun z ↦ ηo z - ηi z) =ᶠ[𝓝 y] fun _ ↦ 1 := by
  have hmem : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (9 / 4 * R) \
      closedBall 0 (15 / 32 * r) :=
    ⟨mem_ball_zero_iff.2 hy2, fun h ↦ absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hy1)⟩
  refine Filter.Eventually.mono ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hmem)
    fun z hz ↦ ?_
  have hzo : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 / 4 * R) :=
    mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz.1).le
  simp [ho_one hzo, image_eq_zero_of_notMem_tsupport fun h ↦ hz.2 (hi_ts h)]

private lemma annularCutoff_tsupport {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {ηo ηi : EuclideanSpace ℝ (Fin n) → ℝ}
    (ho_one : EqOn ηo 1 (closedBall 0 (9 / 4 * R)))
    (ho_ts : tsupport ηo ⊆ closedBall 0 (15 / 4 * R))
    (hi_one : EqOn ηi 1 (closedBall 0 (9 / 32 * r)))
    (hi_ts : tsupport ηi ⊆ closedBall 0 (15 / 32 * r)) :
    tsupport (fun y ↦ ηo y - ηi y) ⊆ ball 0 (4 * R) \ closedBall 0 (r / 4) := by
  have hcl : IsClosed (closedBall (0 : EuclideanSpace ℝ (Fin n)) (15 / 4 * R) \
      ball 0 (9 / 32 * r)) := isClosed_closedBall.sdiff isOpen_ball
  have hsub : Function.support (fun y ↦ ηo y - ηi y) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin n)) (15 / 4 * R) \ ball 0 (9 / 32 * r) := by
    refine fun y hy ↦ ⟨?_, fun hy_in ↦ hy ?_⟩
    · by_contra hnot
      have ho0 : ηo y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hnot (ho_ts h)
      have hi0 : ηi y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        hnot (closedBall_subset_closedBall (by linarith) (hi_ts h))
      exact hy (by simp [ho0, hi0])
    · exact (annularCutoff_ev_zero_in hr hrR ho_one hi_one
        (mem_ball_zero_iff.1 hy_in)).self_of_nhds
  exact (closure_minimal hsub hcl).trans
    (sdiff_subset_sdiff (closedBall_subset_ball (by linarith [hr.trans hrR]))
      (closedBall_subset_ball (by linarith)))

private lemma annularCutoff_tsupport_fderiv {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {ηo ηi : EuclideanSpace ℝ (Fin n) → ℝ}
    (ho_one : EqOn ηo 1 (closedBall 0 (9 / 4 * R)))
    (ho_ts : tsupport ηo ⊆ closedBall 0 (15 / 4 * R))
    (hi_one : EqOn ηi 1 (closedBall 0 (9 / 32 * r)))
    (hi_ts : tsupport ηi ⊆ closedBall 0 (15 / 32 * r)) :
    tsupport (fderiv ℝ (fun y ↦ ηo y - ηi y)) ⊆
      (ball 0 (r / 2) \ closedBall 0 (r / 4)) ∪ (ball 0 (4 * R) \ closedBall 0 (2 * R)) := by
  have hcl : IsClosed
      ((closedBall (0 : EuclideanSpace ℝ (Fin n)) (15 / 32 * r) \ ball 0 (9 / 32 * r)) ∪
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) (15 / 4 * R) \ ball 0 (9 / 4 * R))) :=
    (isClosed_closedBall.sdiff isOpen_ball).union (isClosed_closedBall.sdiff isOpen_ball)
  refine (closure_minimal (fun y hy ↦ ?_) hcl).trans
    (union_subset_union
      (sdiff_subset_sdiff (closedBall_subset_ball (by linarith))
        (closedBall_subset_ball (by linarith)))
      (sdiff_subset_sdiff (closedBall_subset_ball (by linarith [hr.trans hrR]))
        (closedBall_subset_ball (by linarith [hr.trans hrR]))))
  by_contra hnot
  rcases lt_or_ge ‖y‖ (9 / 32 * r) with h1 | h1
  · exact hy (by simp [(annularCutoff_ev_zero_in hr hrR ho_one hi_one h1).fderiv_eq])
  · rcases le_or_gt ‖y‖ (15 / 32 * r) with h1b | h1b
    · exact hnot (Or.inl ⟨mem_closedBall_zero_iff.2 h1b, by simpa [mem_ball_zero_iff] using h1⟩)
    · rcases lt_or_ge ‖y‖ (9 / 4 * R) with h2 | h2
      · exact hy (by simp [(annularCutoff_ev_one ho_one hi_ts h1b h2).fderiv_eq])
      · rcases le_or_gt ‖y‖ (15 / 4 * R) with h2b | h2b
        · exact hnot (Or.inr ⟨mem_closedBall_zero_iff.2 h2b, by simpa [mem_ball_zero_iff] using h2⟩)
        · exact hy (by simp [(annularCutoff_ev_zero_out hr hrR ho_ts hi_ts h2b).fderiv_eq])

private lemma annularCutoff_laplacian_eq_zero {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {ηo ηi : EuclideanSpace ℝ (Fin n) → ℝ}
    (ho_one : EqOn ηo 1 (closedBall 0 (9 / 4 * R)))
    (ho_ts : tsupport ηo ⊆ closedBall 0 (15 / 4 * R))
    (hi_one : EqOn ηi 1 (closedBall 0 (9 / 32 * r)))
    (hi_ts : tsupport ηi ⊆ closedBall 0 (15 / 32 * r))
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∉ (ball 0 (r / 2) \ closedBall 0 (r / 4)) ∪ (ball 0 (4 * R) \ closedBall 0 (2 * R))) :
    Δ (fun z ↦ ηo z - ηi z) y = 0 := by
  rcases le_or_gt ‖y‖ (r / 4) with h1 | h1
  · exact (laplacian_congr_nhds
      (annularCutoff_ev_zero_in hr hrR ho_one hi_one (by linarith))).eq_of_nhds.trans
      (congrFun laplacian_const y)
  · rcases le_or_gt ‖y‖ (2 * R) with h2 | h2
    · have hyr : r / 2 ≤ ‖y‖ := not_lt.1 fun h ↦ hy (Or.inl ⟨mem_ball_zero_iff.2 h,
        by simpa [mem_closedBall_zero_iff] using h1⟩)
      exact (laplacian_congr_nhds
        (annularCutoff_ev_one ho_one hi_ts (by linarith) (by linarith))).eq_of_nhds.trans
        (congrFun laplacian_const y)
    · have hyR : 4 * R ≤ ‖y‖ := not_lt.1 fun h ↦ hy (Or.inr ⟨mem_ball_zero_iff.2 h,
        by simpa [mem_closedBall_zero_iff] using h2⟩)
      exact (laplacian_congr_nhds
        (annularCutoff_ev_zero_out hr hrR ho_ts hi_ts
          (by linarith [hr.trans hrR]))).eq_of_nhds.trans
        (congrFun laplacian_const y)

private lemma annularCutoff_support_props {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {ηo ηi : EuclideanSpace ℝ (Fin n) → ℝ}
    (ho_rng : range ηo ⊆ Icc 0 1) (ho_one : EqOn ηo 1 (closedBall 0 (9 / 4 * R)))
    (ho_ts : tsupport ηo ⊆ closedBall 0 (15 / 4 * R))
    (hi_rng : range ηi ⊆ Icc 0 1) (hi_one : EqOn ηi 1 (closedBall 0 (9 / 32 * r)))
    (hi_ts : tsupport ηi ⊆ closedBall 0 (15 / 32 * r)) :
    (∀ y, (ηo y - ηi y) ∈ Icc 0 1) ∧ HasCompactSupport (fun y ↦ ηo y - ηi y) ∧
      tsupport (fun y ↦ ηo y - ηi y) ⊆ ball 0 (4 * R) \ closedBall 0 (r / 4) ∧
      (∀ y ∈ closedBall 0 (2 * R) \ ball 0 (r / 2), (fun z ↦ ηo z - ηi z) =ᶠ[𝓝 y] 1) ∧
      tsupport (fderiv ℝ (fun y ↦ ηo y - ηi y)) ⊆
        (ball 0 (r / 2) \ closedBall 0 (r / 4)) ∪ (ball 0 (4 * R) \ closedBall 0 (2 * R)) ∧
      (∀ y ∉ (ball 0 (r / 2) \ closedBall 0 (r / 4)) ∪ (ball 0 (4 * R) \ closedBall 0 (2 * R)),
        Δ (fun y ↦ ηo y - ηi y) y = 0) := by
  have hi_eq0 {y} (hy : y ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (15 / 32 * r)) : ηi y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hi_ts h)
  have hrng (y : EuclideanSpace ℝ (Fin n)) : (ηo y - ηi y) ∈ Icc 0 1 := by
    by_cases hyi : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9 / 4 * R)
    · rw [ho_one hyi, Pi.one_apply]
      exact ⟨sub_nonneg.2 (hi_rng (mem_range_self y)).2,
        sub_le_self (1 : ℝ) (hi_rng (mem_range_self y)).1⟩
    · rw [hi_eq0 fun h ↦ hyi (closedBall_subset_closedBall (by linarith) h), sub_zero]
      exact ho_rng (mem_range_self y)
  have hcs : HasCompactSupport (fun y ↦ ηo y - ηi y) :=
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (15 / 4 * R))
      ((subset_tsupport _).trans ho_ts)).sub
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (15 / 32 * r))
        ((subset_tsupport _).trans hi_ts))
  refine ⟨hrng, hcs, annularCutoff_tsupport hr hrR ho_one ho_ts hi_one hi_ts,
    fun y hy ↦ annularCutoff_ev_one ho_one hi_ts
      (by linarith [not_lt.1 (by simpa [mem_ball_zero_iff] using hy.2)])
      (by linarith [mem_closedBall_zero_iff.1 hy.1]),
    annularCutoff_tsupport_fderiv hr hrR ho_one ho_ts hi_one hi_ts,
    fun _ hy ↦ annularCutoff_laplacian_eq_zero hr hrR ho_one ho_ts hi_one hi_ts hy⟩

/-- Smooth annular cutoff functions on `ball 0 (4 * R) \ closedBall 0 (r / 4)` equal to `1` near
`closedBall 0 (2 * R) \ ball 0 (r / 2)`, with uniform `K_η / r` and `K_η / R` derivative bounds. -/
public theorem exists_annular_cutoff_bounds (n : ℕ) :
    ∃ K_η : ℝ, 0 < K_η ∧ ∀ {r R : ℝ}, 0 < r → r < R →
      ∃ η : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ η ∧ (∀ y, η y ∈ Icc 0 1) ∧ HasCompactSupport η ∧
        tsupport η ⊆ ball 0 (4 * R) \ closedBall 0 (r / 4) ∧
        (∀ y ∈ closedBall 0 (2 * R) \ ball 0 (r / 2), η =ᶠ[𝓝 y] 1) ∧
        tsupport (fderiv ℝ η) ⊆
          (ball 0 (r / 2) \ closedBall 0 (r / 4)) ∪ (ball 0 (4 * R) \ closedBall 0 (2 * R)) ∧
        (∀ y ∉ (ball 0 (r / 2) \ closedBall 0 (r / 4)) ∪ (ball 0 (4 * R) \ closedBall 0 (2 * R)),
          Δ η y = 0) ∧
        (∀ y ∈ ball 0 (r / 2) \ closedBall 0 (r / 4),
          ‖fderiv ℝ η y‖ ≤ K_η / r ∧ ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ K_η / r ^ 2 ∧
            |Δ η y| ≤ (n : ℝ) * (K_η / r ^ 2)) ∧
        (∀ y ∈ ball 0 (4 * R) \ closedBall 0 (2 * R),
          ‖fderiv ℝ η y‖ ≤ K_η / R ∧ ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ K_η / R ^ 2 ∧
            |Δ η y| ≤ (n : ℝ) * (K_η / R ^ 2)) := by
  obtain ⟨c, hc0, hc⟩ := exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  let K_η : ℝ := max 1 (max (c / (3 / 16)) (c / (3 / 16) ^ 2))
  refine ⟨K_η, by positivity, fun {r R} hr hrR ↦ ?_⟩
  have hR : 0 < R := hr.trans hrR
  obtain ⟨ηo, ho_cd, ho_rng, ho_one, ho_ts, ho_grad, ho_hess⟩ :=
    hc 0 (r := 9 / 4 * R) (R := 15 / 4 * R) (by positivity) (by linarith)
  obtain ⟨ηi, hi_cd, hi_rng, hi_one, hi_ts, hi_grad, hi_hess⟩ :=
    hc 0 (r := 9 / 32 * r) (R := 15 / 32 * r) (by positivity) (by linarith)
  let η : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ηo y - ηi y
  obtain ⟨hrng, hcs, htsupp, hflat, htsupp_fd, hΔ0⟩ :=
    annularCutoff_support_props hr hrR ho_rng ho_one ho_ts hi_rng hi_one hi_ts
  have hK₁ : c / (3 / 16) ≤ K_η := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : c / (3 / 16) ^ 2 ≤ K_η := (le_max_right _ _).trans (le_max_right _ _)
  have hK₁o : c / (3 / 2) ≤ K_η := (div_le_div_of_nonneg_left hc0 (by norm_num)
    (by norm_num : (3 / 16 : ℝ) ≤ 3 / 2)).trans hK₁
  have hK₂o : c / (3 / 2) ^ 2 ≤ K_η := (div_le_div_of_nonneg_left hc0 (by norm_num)
    (by norm_num : (3 / 16 : ℝ) ^ 2 ≤ (3 / 2) ^ 2)).trans hK₂
  have hbd_in (y) (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) \ closedBall 0 (r / 4)) :
      ‖fderiv ℝ η y‖ ≤ K_η / r ∧ ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ K_η / r ^ 2 ∧
        |Δ η y| ≤ (n : ℝ) * (K_η / r ^ 2) := by
    have hev : η =ᶠ[𝓝 y] fun z ↦ 1 - ηi z := Filter.Eventually.mono (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 (by linarith [mem_ball_zero_iff.1 hy.1] : ‖y‖ < 9 / 4 * R)))
      fun z hz ↦ by simp [η, ho_one (mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz).le)]
    have hfd : ‖fderiv ℝ η y‖ = ‖fderiv ℝ ηi y‖ := by
      rw [hev.fderiv_eq,
        (((hi_cd.of_le (by norm_num)).differentiable one_ne_zero y).hasFDerivAt.const_sub
          1).fderiv, norm_neg]
    have hfd2 : ‖fderiv ℝ (fderiv ℝ η) y‖ = ‖fderiv ℝ (fderiv ℝ ηi) y‖ := by
      have hev' : fderiv ℝ η =ᶠ[𝓝 y] -fderiv ℝ ηi :=
        hev.fderiv.trans (Filter.Eventually.of_forall fun z ↦
          (((hi_cd.of_le (by norm_num)).differentiable one_ne_zero z).hasFDerivAt.const_sub
            1).fderiv)
      rw [hev'.fderiv_eq, fderiv_neg]
      exact norm_neg _
    exact cutoff_piece_deriv_bounds hr hK₁ hK₂ hi_cd
      ((hi_grad y).trans_eq (by ring_nf)) ((hi_hess y).trans_eq (by ring_nf)) hfd hfd2
  have hbd_out (y) (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (4 * R) \ closedBall 0 (2 * R)) :
      ‖fderiv ℝ η y‖ ≤ K_η / R ∧ ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ K_η / R ^ 2 ∧
        |Δ η y| ≤ (n : ℝ) * (K_η / R ^ 2) := by
    have hi_eq0 {z} (hz : z ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (15 / 32 * r)) :
        ηi z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hi_ts h)
    have hev : η =ᶠ[𝓝 y] ηo := Filter.Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds
      (show y ∉ closedBall 0 (15 / 32 * r) by
        simpa [mem_closedBall_zero_iff] using
          by linarith [not_le.1 (by simpa [mem_closedBall_zero_iff] using hy.2)]))
      fun z hz ↦ by simp [η, hi_eq0 hz]
    exact cutoff_piece_deriv_bounds hR hK₁o hK₂o ho_cd
      ((ho_grad y).trans_eq (by ring_nf)) ((ho_hess y).trans_eq (by ring_nf))
      (congrArg norm hev.fderiv_eq) (congrArg norm hev.fderiv.fderiv_eq)
  exact ⟨η, ho_cd.sub hi_cd, hrng, hcs, htsupp, hflat, htsupp_fd, hΔ0, hbd_in, hbd_out⟩

end AnnularCutoff

section KernelBounds

private lemma abs_laplacian_cutoff_mul_norm_rpow_le {n : ℕ} (hn : 3 ≤ n)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ ∞ η)
    {y : EuclideanSpace ℝ (Fin n)} {t K₁ K₂ c : ℝ} (ht : 0 < t) (hK₁ : 0 ≤ K₁) (hc : 0 < c)
    (hy : t / c ≤ ‖y‖) (hfd : ‖fderiv ℝ η y‖ ≤ K₁ / t) (hΔ : |Δ η y| ≤ K₂ / t ^ 2) :
    |Δ (fun z ↦ η z * ‖z‖ ^ (2 - (n : ℝ))) y| ≤
      (K₂ * c ^ (n - 2 : ℕ) + 2 * K₁ * ((n : ℝ) - 2) * c ^ (n - 1 : ℕ)) * t ^ (-(n : ℝ)) := by
  have hy0 : y ≠ 0 := norm_pos_iff.1 ((div_pos ht hc).trans_le hy)
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hK₂ : 0 ≤ K₂ / t ^ 2 := (abs_nonneg (Δ η y)).trans hΔ
  let p2 : ℝ := 2 - (n : ℝ)
  have hcd_p : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ p2) y :=
    (contDiffAt_norm ℝ hy0).rpow_const_of_ne (norm_ne_zero_iff.mpr hy0)
  have hleib := ((hη.of_le (by simp)).contDiffAt (x := y)).laplacian_fun_mul hcd_p
  have hΔp : Δ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ p2) y = 0 := by
    rw [laplacian_norm_rpow_of_ne p2 hy0, finrank_euclideanSpace_fin]; simp [p2]
  change Δ (fun z ↦ η z * ‖z‖ ^ p2) y = _ at hleib
  rw [hleib, hΔp, mul_zero, zero_add]
  have hgp : ‖∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ p2) y‖ =
      ((n : ℝ) - 2) * ‖y‖ ^ (1 - (n : ℝ)) := by
    rw [norm_gradient_eq_norm_fderiv, fderiv_norm_rpow_of_ne p2 hy0, norm_smul,
      innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_of_nonpos (by linarith : p2 ≤ 0),
      abs_of_nonneg (Real.rpow_nonneg hyn.le _)]
    have hp : ‖y‖ ^ (p2 - 2) * ‖y‖ = ‖y‖ ^ (1 - (n : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one ‖y‖]
      rw [← Real.rpow_add hyn, show p2 - 2 + 1 = 1 - (n : ℝ) by dsimp [p2]; ring]
    rw [mul_assoc, hp]; simp [p2]
  have hrpow (s : ℝ) (hs : s ≤ 0) (m : ℕ) (hm : -s = m) : ‖y‖ ^ s ≤ c ^ m * t ^ s :=
    (Real.rpow_le_rpow_of_nonpos (div_pos ht hc) hy hs).trans_eq (by
      rw [Real.div_rpow ht.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le, hm,
        Real.rpow_natCast, mul_comm])
  have hy_p2 := hrpow p2 (by linarith) (n - 2) (by rw [Nat.cast_sub (by omega)]; dsimp [p2]; ring)
  have hy_p1 := hrpow (1 - (n : ℝ)) (by linarith) (n - 1) (by rw [Nat.cast_sub (by omega)]; ring)
  have hn2_nn : 0 ≤ (n : ℝ) - 2 := by linarith
  have hinner : |2 * ⟪∇ η y, ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ p2) y⟫_ℝ| ≤
      2 * (K₁ / t) * (((n : ℝ) - 2) * (c ^ (n - 1 : ℕ) * t ^ (1 - (n : ℝ)))) := by
    rw [abs_mul, abs_two, mul_assoc 2]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) zero_le_two
    rw [norm_gradient_eq_norm_fderiv, hgp]
    exact mul_le_mul hfd (mul_le_mul_of_nonneg_left hy_p1 hn2_nn) (by positivity) (by positivity)
  have hterm1 : |‖y‖ ^ p2 * Δ η y| ≤ (K₂ / t ^ 2) * (c ^ (n - 2 : ℕ) * t ^ p2) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hyn.le _), mul_comm]
    exact mul_le_mul hΔ hy_p2 (Real.rpow_nonneg hyn.le _) hK₂
  refine (abs_add_le _ _).trans ((add_le_add hinner hterm1).trans_eq ?_)
  have hpow2 : (t⁻¹) ^ 2 * t ^ p2 = t ^ (-(n : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1; dsimp [p2]; ring
  have hpow1 : t⁻¹ * t ^ (1 - (n : ℝ)) = t ^ (-(n : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; ring_nf
  rw [div_eq_mul_inv K₁, div_eq_mul_inv K₂, ← inv_pow]
  calc 2 * (K₁ * t⁻¹) * (((n : ℝ) - 2) * (c ^ (n - 1 : ℕ) * t ^ (1 - (n : ℝ)))) +
        (K₂ * (t⁻¹) ^ 2) * (c ^ (n - 2 : ℕ) * t ^ p2)
      = K₂ * c ^ (n - 2 : ℕ) * ((t⁻¹) ^ 2 * t ^ p2) +
          2 * K₁ * ((n : ℝ) - 2) * c ^ (n - 1 : ℕ) * (t⁻¹ * t ^ (1 - (n : ℝ))) := by ring
    _ = _ := by rw [hpow2, hpow1]; ring

private lemma lintegral_ofReal_annulus_kernel_le {n : ℕ} (hn : n ≠ 2)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {K_η C_H C_ker C_h t : ℝ} (ht : 0 < t) (hKη : 0 ≤ K_η) (hCH : 0 ≤ C_H)
    (hCker : 0 ≤ C_ker) (hCh : 0 ≤ C_h)
    (h1 : ‖fderiv ℝ η y‖ ≤ K_η / t) (h2 : ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ K_η / t ^ 2)
    (hΔ : |Δ η y| ≤ (n : ℝ) * (K_η / t ^ 2))
    (hker : ∫⁻ x in A, ENNReal.ofReal
      (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))) ≤
      ENNReal.ofReal (C_ker * t ^ (2 - (n : ℝ))))
    (hh : ∫⁻ x in A, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ))) ≤
      ENNReal.ofReal (C_h * t ^ (1 - (n : ℝ)))) :
    ∫⁻ x in A, ENNReal.ofReal
      ((|Δ η y| * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
        2 * (n : ℝ) ^ 2 * (‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
          ‖fderiv ℝ η y‖ * (C_H * ‖x - y‖ ^ (-(n : ℝ))))) * ‖x‖ ^ (1 - (n : ℝ))) ≤
      ENNReal.ofReal (((n : ℝ) * K_η * C_ker +
        2 * (n : ℝ) ^ 2 * (K_η * C_ker + K_η * C_H * C_h)) * t ^ (-(n : ℝ))) := by
  let a₁ : ℝ := (n : ℝ) * (K_η / t ^ 2) + 2 * (n : ℝ) ^ 2 * (K_η / t ^ 2)
  let a₂ : ℝ := 2 * (n : ℝ) ^ 2 * (K_η / t) * C_H
  have hm_k1 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))) :=
    (((measurable_fderiv_newtonianKernel n hn).comp
      (measurable_id.sub measurable_const)).norm.mul (by fun_prop)).ennreal_ofReal
  have hm_k2 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ))) :=
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x - y‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ))).ennreal_ofReal
  have hpt (x : EuclideanSpace ℝ (Fin n)) :
      ENNReal.ofReal ((|Δ η y| * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
        2 * (n : ℝ) ^ 2 * (‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
          ‖fderiv ℝ η y‖ * (C_H * ‖x - y‖ ^ (-(n : ℝ))))) * ‖x‖ ^ (1 - (n : ℝ))) ≤
        ENNReal.ofReal a₁ *
          ENNReal.ofReal (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))) +
        ENNReal.ofReal a₂ * ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ))) := by
    have hle : ((|Δ η y| * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
          2 * (n : ℝ) ^ 2 * (‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
            ‖fderiv ℝ η y‖ * (C_H * ‖x - y‖ ^ (-(n : ℝ))))) * ‖x‖ ^ (1 - (n : ℝ))) ≤
        a₁ * (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))) +
        a₂ * (‖x - y‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ))) := by
      have hp1 : 0 ≤ ‖fderiv ℝ (newtonianKernel n) (x - y)‖ := norm_nonneg _
      have hp2 : 0 ≤ ‖x - y‖ ^ (-(n : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      have hp3 : 0 ≤ ‖x‖ ^ (1 - (n : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      calc _ ≤ ((n : ℝ) * (K_η / t ^ 2) * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
              2 * (n : ℝ) ^ 2 * ((K_η / t ^ 2) * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
                (K_η / t) * (C_H * ‖x - y‖ ^ (-(n : ℝ))))) * ‖x‖ ^ (1 - (n : ℝ)) := by gcongr
        _ = _ := by dsimp [a₁, a₂]; ring
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal
          (a₁ * (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))) +
            a₂ * (‖x - y‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ)))) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (a₁ * (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ)))) +
            ENNReal.ofReal (a₂ * (‖x - y‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ)))) :=
          ENNReal.ofReal_add (by dsimp [a₁]; positivity) (by dsimp [a₂]; positivity)
      _ = _ := by
          rw [ENNReal.ofReal_mul (p := a₁) (by dsimp [a₁]; positivity),
            ENNReal.ofReal_mul (p := a₂) (by dsimp [a₂]; positivity)]
  calc ∫⁻ x in A, _ ≤ ∫⁻ x in A,
        (ENNReal.ofReal a₁ *
          ENNReal.ofReal (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))) +
        ENNReal.ofReal a₂ * ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ)))) :=
      setLIntegral_mono_ae' hA (.of_forall fun x _ ↦ hpt x)
    _ = ENNReal.ofReal a₁ * (∫⁻ x in A, ENNReal.ofReal
            (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ)))) +
        ENNReal.ofReal a₂ *
          ∫⁻ x in A, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ))) := by
      rw [lintegral_add_left (hm_k1.const_mul _), lintegral_const_mul _ hm_k1,
        lintegral_const_mul _ hm_k2]
    _ ≤ ENNReal.ofReal a₁ * ENNReal.ofReal (C_ker * t ^ (2 - (n : ℝ))) +
        ENNReal.ofReal a₂ * ENNReal.ofReal (C_h * t ^ (1 - (n : ℝ))) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by dsimp [a₁]; positivity),
        ← ENNReal.ofReal_mul (by dsimp [a₂]; positivity),
        ← ENNReal.ofReal_add (by dsimp [a₁]; positivity) (by dsimp [a₂]; positivity)]
      congr 1
      have hpow2 : t⁻¹ ^ 2 * t ^ (2 - (n : ℝ)) = t ^ (-(n : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le,
          ← Real.rpow_add ht]; ring_nf
      have hpow1 : t⁻¹ * t ^ (1 - (n : ℝ)) = t ^ (-(n : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; ring_nf
      dsimp only [a₁, a₂]; rw [div_eq_mul_inv, ← inv_pow, div_eq_mul_inv]
      calc ((n : ℝ) * (K_η * (t⁻¹) ^ 2) + 2 * (n : ℝ) ^ 2 * (K_η * (t⁻¹) ^ 2)) *
              (C_ker * t ^ (2 - (n : ℝ))) +
            2 * (n : ℝ) ^ 2 * (K_η * t⁻¹) * C_H * (C_h * t ^ (1 - (n : ℝ)))
          = ((n : ℝ) * K_η * C_ker + 2 * (n : ℝ) ^ 2 * K_η * C_ker) *
              ((t⁻¹) ^ 2 * t ^ (2 - (n : ℝ))) +
            2 * (n : ℝ) ^ 2 * K_η * C_H * C_h * (t⁻¹ * t ^ (1 - (n : ℝ))) := by ring
        _ = _ := by rw [hpow2, hpow1]; ring

/-- Scaling comparison between `t ^ (-n) * ∫ |u|` on an annulus `ball 0 b \ closedBall 0 a`
(`0 < a < b ≤ c * t`) and the annular set average `⨍ |u|`. -/
public theorem rpow_neg_mul_setIntegral_le_setAverage {n : ℕ} (hn : 1 ≤ n)
    {a b c t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 0 < t) (hbt : b ≤ c * t)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    t ^ (-(n : ℝ)) * ∫ y in ball 0 b \ closedBall 0 a, |u y| ≤
      (c ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
        ⨍ z in ball 0 b \ closedBall 0 a, |u z| := by
  let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ωₙ := volume_real_unitBall_pos n
  have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) b \ closedBall 0 a) =
      (b ^ n - a ^ n) * ωₙ := by
    rw [measureReal_sdiff (closedBall_subset_ball hab) measurableSet_closedBall
        measure_ball_lt_top.ne, volume.addHaar_real_ball_of_pos 0 (ha.trans hab),
      volume.addHaar_real_closedBall 0 ha.le, finrank_euclideanSpace_fin, sub_mul]
  have hle_vol : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) b \ closedBall 0 a) ≤
      c ^ n * ωₙ * t ^ n := by
    rw [hvol]
    have h1 : b ^ n ≤ (c * t) ^ n := pow_le_pow_left₀ (by linarith) hbt n
    rw [mul_pow] at h1
    have hpow : b ^ n - a ^ n ≤ c ^ n * t ^ n := by linarith [pow_nonneg ha.le n]
    exact (mul_le_mul_of_nonneg_right hpow hω_pos.le).trans_eq (by ring)
  rw [setAverage_eq, smul_eq_mul]
  calc t ^ (-(n : ℝ)) * ∫ y in ball 0 b \ closedBall 0 a, |u y|
      = (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) b \ closedBall 0 a) * t ^ (-(n : ℝ))) *
          ((volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) b \ closedBall 0 a))⁻¹ *
            ∫ y in ball 0 b \ closedBall 0 a, |u y|) := by
          have hvol_pos : 0 < volume.real
              (ball (0 : EuclideanSpace ℝ (Fin n)) b \ closedBall 0 a) := by
            rw [hvol]; exact mul_pos (sub_pos.2 (pow_lt_pow_left₀ hab ha.le (by omega))) hω_pos
          field_simp
    _ ≤ (c ^ n * ωₙ) * ((volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) b \ closedBall 0 a))⁻¹ *
          ∫ y in ball 0 b \ closedBall 0 a, |u y|) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (inv_nonneg.2 measureReal_nonneg)
          (setIntegral_nonneg (measurableSet_ball.diff measurableSet_closedBall)
            fun _ _ ↦ abs_nonneg _))
        rw [Real.rpow_neg ht.le, Real.rpow_natCast, mul_inv_le_iff₀ (pow_pos ht n)]
        exact hle_vol

/-- Global norm bound on `fderiv ℝ (newtonianKernel n) z` for `n ≥ 3`, including `z = 0`. -/
public theorem norm_fderiv_newtonianKernel_le_rpow {n : ℕ} (hn : 3 ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (newtonianKernel n) z‖ ≤
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ‖z‖ ^ (1 - (n : ℝ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [fderiv_newtonianKernel n (by omega) 0]
    simp only [map_zero, smul_zero, norm_zero]
    positivity
  · exact (norm_fderiv_newtonianKernel n (by omega) hz).le

/-- Weighted Green-identity bound for `∫ (η * (-Δ u)) * ‖y‖ ^ (2 - n)` on the annular cutoff
`η`, reducing the Laplacian term to annular `L¹` norms of `u`. -/
public theorem integral_cutoff_mul_neg_laplacian_rpow_le {n : ℕ} (hn : 3 ≤ n)
    {r R K_η : ℝ} (hr : 0 < r) (hrR : r < R) (hKη : 0 ≤ K_η)
    {η u : EuclideanSpace ℝ (Fin n) → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ ball 0 (4 * R) \ closedBall 0 (r / 4))
    (hη_one : ∀ y ∈ closedBall 0 (2 * R) \ ball 0 (r / 2), η =ᶠ[𝓝 y] 1)
    (hbd_in : ∀ y ∈ ball 0 (r / 2) \ closedBall 0 (r / 4),
      ‖fderiv ℝ η y‖ ≤ K_η / r ∧ |Δ η y| ≤ (n : ℝ) * (K_η / r ^ 2))
    (hbd_out : ∀ y ∈ ball 0 (4 * R) \ closedBall 0 (2 * R),
      ‖fderiv ℝ η y‖ ≤ K_η / R ∧ |Δ η y| ≤ (n : ℝ) * (K_η / R ^ 2))
    (hu : ContDiff ℝ 2 u) :
    let C_ψ_in : ℝ := (n : ℝ) * K_η * (4 : ℝ) ^ (n - 2 : ℕ) +
      2 * K_η * ((n : ℝ) - 2) * (4 : ℝ) ^ (n - 1 : ℕ)
    let C_ψ_out : ℝ := (n : ℝ) * K_η * (1 : ℝ) ^ (n - 2 : ℕ) +
      2 * K_η * ((n : ℝ) - 2) * (1 : ℝ) ^ (n - 1 : ℕ)
    ∫ y, (η y * (-Δ u y)) * ‖y‖ ^ (2 - (n : ℝ)) ≤
      (C_ψ_in * r ^ (-(n : ℝ)) * ∫ y in ball 0 (r / 2) \ closedBall 0 (r / 4), |u y|) +
        C_ψ_out * R ^ (-(n : ℝ)) * ∫ y in ball 0 (4 * R) \ closedBall 0 (2 * R), |u y| := by
  intro C_ψ_in C_ψ_out
  have hR : 0 < R := hr.trans hrR
  let A_in : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (r / 2) \ closedBall 0 (r / 4)
  let A_out : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (4 * R) \ closedBall 0 (2 * R)
  let S : Set (EuclideanSpace ℝ (Fin n)) := A_in ∪ A_out
  let U : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (5 * R) \ closedBall 0 (r / 8)
  have hAin_m : MeasurableSet A_in := measurableSet_ball.diff measurableSet_closedBall
  have hAout_m : MeasurableSet A_out := measurableSet_ball.diff measurableSet_closedBall
  have hS_m : MeasurableSet S := hAin_m.union hAout_m
  have hη_U : tsupport η ⊆ U := hη_supp.trans (sdiff_subset_sdiff
    (ball_subset_ball (by linarith)) (closedBall_subset_closedBall (by linarith)))
  have hdisj : Disjoint A_in A_out := disjoint_left.2 fun y hy1 hy2 ↦ by
    have h1 : ‖y‖ < r / 2 := mem_ball_zero_iff.1 hy1.1
    have h2 : 2 * R < ‖y‖ := not_le.1 (by simpa [mem_closedBall_zero_iff] using hy2.2)
    linarith
  have hu_int_S : IntegrableOn (fun y ↦ |u y|) S :=
    (hu.continuous.abs.continuousOn.integrableOn_compact (isCompact_closedBall 0 (4 * R))).mono_set
      (union_subset (sdiff_subset.trans (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith)))) (sdiff_subset.trans ball_subset_closedBall))
  let p2 : ℝ := 2 - (n : ℝ)
  have hpow_cd : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ p2) U := fun z hz ↦
    have hz0 : z ≠ 0 := fun h ↦ by
      have := hz.2; rw [h, mem_closedBall_zero_iff, norm_zero] at this; linarith
    ((contDiffAt_norm ℝ hz0).rpow_const_of_ne (norm_ne_zero_iff.mpr hz0)).contDiffWithinAt
  have hψ_cd : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ η z * ‖z‖ ^ p2) := by
    simpa [mul_comm] using (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right
      hpow_cd hη_cd.contDiffOn (isOpen_ball.sdiff isClosed_closedBall) hη_U
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    ⟨fun z ↦ η z * ‖z‖ ^ p2, hψ_cd, hη_cs.mul_right, fun _ _ ↦ trivial⟩
  have hgreen := hu.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
  have h_eq : ∫ y, (η y * (-Δ u y)) * ‖y‖ ^ p2 = -∫ y, u y * Δ (ψ : _ → ℝ) y := by
    have h1 : (fun y ↦ (η y * (-Δ u y)) * ‖y‖ ^ p2) =
        fun y ↦ -((ψ : _ → ℝ) y * Δ u y) := funext fun y ↦ by
      change (η y * -Δ u y) * ‖y‖ ^ p2 = -((η y * ‖y‖ ^ p2) * Δ u y); ring
    simp only [smul_eq_mul] at hgreen
    rw [h1, integral_neg, show ∫ y, (ψ : _ → ℝ) y * Δ u y = ∫ y, Δ (ψ : _ → ℝ) y * u y from
      hgreen.symm]
    exact congrArg Neg.neg (integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _))
  have hΔψ_0 : ∀ y ∉ S, Δ (ψ : _ → ℝ) y = 0 := fun y hy ↦ by
    by_cases hy_supp : y ∈ tsupport η
    · have hy0 : y ≠ 0 := fun h ↦ by
        have := (hη_U hy_supp).2; rw [h, mem_closedBall_zero_iff, norm_zero] at this; linarith
      have hyS₁ := hη_supp hy_supp
      have hy_mid : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ ball 0 (r / 2) :=
        ⟨by by_contra hnot; exact hy (Or.inr ⟨hyS₁.1, hnot⟩),
          by by_contra hnot; exact hy (Or.inl ⟨hnot, hyS₁.2⟩)⟩
      have hev : (ψ : _ → ℝ) =ᶠ[𝓝 y] fun z ↦ ‖z‖ ^ p2 :=
        (hη_one y hy_mid).mono fun z (hz : η z = 1) ↦ by
          change η z * ‖z‖ ^ p2 = ‖z‖ ^ p2; rw [hz, one_mul]
      rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_norm_rpow_of_ne p2 hy0,
        finrank_euclideanSpace_fin]
      simp [p2]
    · have hψ0 : (ψ : _ → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        (notMem_tsupport_iff_eventuallyEq.1 hy_supp).mono fun z (hz : η z = 0) ↦ by
          change η z * ‖z‖ ^ p2 = 0; rw [hz, zero_mul]
      rw [(laplacian_congr_nhds hψ0).eq_of_nhds, laplacian_const]; simp
  have hΔψ_in : ∀ y ∈ A_in, |Δ (ψ : _ → ℝ) y| ≤ C_ψ_in * r ^ (-(n : ℝ)) := fun y hy ↦
    abs_laplacian_cutoff_mul_norm_rpow_le hn hη_cd hr hKη (by norm_num : (0 : ℝ) < 4)
      (not_le.1 (by simpa [A_in, mem_closedBall_zero_iff] using hy.2)).le
      (hbd_in y hy).1 ((hbd_in y hy).2.trans_eq (by ring))
  have hΔψ_out : ∀ y ∈ A_out, |Δ (ψ : _ → ℝ) y| ≤ C_ψ_out * R ^ (-(n : ℝ)) := fun y hy ↦
    abs_laplacian_cutoff_mul_norm_rpow_le hn hη_cd hR hKη one_pos (by
      rw [div_one]; linarith [not_le.1 (by simpa [A_out, mem_closedBall_zero_iff] using hy.2)])
      (hbd_out y hy).1 ((hbd_out y hy).2.trans_eq (by ring))
  have hint_S : IntegrableOn (fun y ↦ |u y * Δ (ψ : _ → ℝ) y|) S :=
    (hu_int_S.const_mul (max (C_ψ_in * r ^ (-(n : ℝ))) (C_ψ_out * R ^ (-(n : ℝ))))).mono'
      ((hu.continuous.mul ((ψ.contDiff.of_le
        (by simp)).continuous_laplacian)).abs.measurable.aestronglyMeasurable)
      ((ae_restrict_iff' hS_m).2 (.of_forall fun y hy ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, mul_comm]
        rcases hy with hy | hy
        · exact mul_le_mul_of_nonneg_right ((hΔψ_in y hy).trans (le_max_left _ _)) (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_right ((hΔψ_out y hy).trans (le_max_right _ _))
            (abs_nonneg _)))
  calc ∫ y, (η y * (-Δ u y)) * ‖y‖ ^ p2
      = -∫ y, u y * Δ (ψ : _ → ℝ) y := h_eq
    _ ≤ ∫ y, |u y * Δ (ψ : _ → ℝ) y| := (neg_le_abs _).trans abs_integral_le_integral_abs
    _ = ∫ y in S, |u y * Δ (ψ : _ → ℝ) y| := (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun y hy ↦ by simp [hΔψ_0 y hy]).symm
    _ = (∫ y in A_in, |u y * Δ (ψ : _ → ℝ) y|) + ∫ y in A_out, |u y * Δ (ψ : _ → ℝ) y| :=
        setIntegral_union hdisj hAout_m (hint_S.mono_set subset_union_left)
          (hint_S.mono_set subset_union_right)
    _ ≤ (∫ y in A_in, C_ψ_in * r ^ (-(n : ℝ)) * |u y|) +
          ∫ y in A_out, C_ψ_out * R ^ (-(n : ℝ)) * |u y| := add_le_add
        (setIntegral_mono_on (hint_S.mono_set subset_union_left)
          ((hu_int_S.mono_set subset_union_left).const_mul _) hAin_m fun y hy ↦ by
            rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hΔψ_in y hy)
              (abs_nonneg _)).trans_eq (mul_comm _ _))
        (setIntegral_mono_on (hint_S.mono_set subset_union_right)
          ((hu_int_S.mono_set subset_union_right).const_mul _) hAout_m fun y hy ↦ by
            rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hΔψ_out y hy)
              (abs_nonneg _)).trans_eq (mul_comm _ _))
    _ = _ := by rw [integral_const_mul, integral_const_mul]

/-- Tonelli-Fubini bound for one annular cutoff branch (`A_in` or `A_out`) against the weighted
Newtonian kernel on `A`. -/
public theorem lintegral_annulus_branch_le {n : ℕ} (hn : n ≠ 2)
    {A T : Set (EuclideanSpace ℝ (Fin n))} (hAm : MeasurableSet A) (hTm : MeasurableSet T)
    {η u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u)
    (huT : IntegrableOn (fun y ↦ |u y|) T) (hm_K : Measurable (Function.uncurry
      (fun x y : EuclideanSpace ℝ (Fin n) ↦
        (|Δ η y| * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
          2 * (n : ℝ) ^ 2 * (‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
            ‖fderiv ℝ η y‖ * ((((n : ℝ) + 1) *
              ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹) *
              ‖x - y‖ ^ (-(n : ℝ))))) * ‖x‖ ^ (1 - (n : ℝ)))))
    {K_η C_ker C_h t : ℝ} (ht : 0 < t) (hKη : 0 ≤ K_η) (hCker : 0 ≤ C_ker) (hCh : 0 ≤ C_h)
    (hbd : ∀ y ∈ T, ‖fderiv ℝ η y‖ ≤ K_η / t ∧
      ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ K_η / t ^ 2 ∧ |Δ η y| ≤ (n : ℝ) * (K_η / t ^ 2))
    (hker_T : ∀ y ∈ T, ∫⁻ x in A, ENNReal.ofReal
      (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))) ≤
      ENNReal.ofReal (C_ker * t ^ (2 - (n : ℝ))))
    (hh_T : ∀ y ∈ T, ∫⁻ x in A, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ))) ≤
      ENNReal.ofReal (C_h * t ^ (1 - (n : ℝ)))) :
    let C_H : ℝ := ((n : ℝ) + 1) *
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
    ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (T.indicator (fun z ↦ |u z|) y *
      ((|Δ η y| * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
        2 * (n : ℝ) ^ 2 * (‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
          ‖fderiv ℝ η y‖ * (C_H * ‖x - y‖ ^ (-(n : ℝ))))) * ‖x‖ ^ (1 - (n : ℝ)))) ≤
      ENNReal.ofReal ((((n : ℝ) * K_η * C_ker +
        2 * (n : ℝ) ^ 2 * (K_η * C_ker + K_η * C_H * C_h)) * t ^ (-(n : ℝ))) *
        ∫ y in T, |u y|) := by
  intro C_H
  let B : ℝ := ((n : ℝ) * K_η * C_ker +
    2 * (n : ℝ) ^ 2 * (K_η * C_ker + K_η * C_H * C_h)) * t ^ (-(n : ℝ))
  refine (setLIntegral_lintegral_ofReal_mul_le (B := fun _ ↦ B) hTm
    (Measurable.indicator hu_cont.abs.measurable hTm)
    (fun _ ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) _) (fun _ hy ↦ indicator_of_notMem hy _)
    hm_K fun y hy ↦ lintegral_ofReal_annulus_kernel_le hn hAm ht hKη (by positivity) hCker hCh
      (hbd y hy).1 (hbd y hy).2.1 (hbd y hy).2.2 (hker_T y hy) (hh_T y hy)).trans_eq ?_
  calc ∫⁻ y in T, ENNReal.ofReal (T.indicator (fun z ↦ |u z|) y * B)
      = ∫⁻ y in T, ENNReal.ofReal (|u y| * B) :=
        setLIntegral_congr_fun hTm fun y hy ↦ by rw [indicator_of_mem hy]
    _ = ENNReal.ofReal (B * ∫ y in T, |u y|) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (huT.mul_const B)
          (.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (by positivity)),
          integral_mul_const, mul_comm]

end KernelBounds

end PaperLib.Analysis.PDE
