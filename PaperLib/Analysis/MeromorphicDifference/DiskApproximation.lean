/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MeromorphicDifference.CartanSplitting
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Matrix Mercator Logarithm and Disk Homotopy-Exponential Runge Approximation

This module proves:

1. **Matrix Mercator logarithm (`matrixLog`)**: convergent power series for `‖X‖ < 1`,
   holomorphy under composition (`differentiableOn_matrixLog_comp`), and the matrix identity
   `exp (log (1 + X)) = 1 + X` (`exp_matrixLog`).
2. **Disk homotopy-exponential Runge approximation (`exists_entire_isUnit_approx_on_closedBall`)**:
   any holomorphic pointwise-invertible matrix family `G` on an open disk `B(0, R)` can be
   approximated uniformly on any smaller closed disk `closedBall 0 r` (`0 ≤ r < R`) by an
   entire pointwise-invertible matrix family `H : ℂ → GL_m(ℂ)`.
-/

public noncomputable section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace TauCeti.RiemannSurface.MeromorphicFunction

section DiskApproximation

/-- Matrix Mercator logarithm `log (1 + X) = ∑' n, ((-1)^n / (n + 1)) • X^(n + 1)`,
convergent for `‖X‖ < 1`. -/
def matrixLog {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑' n : ℕ, (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • X ^ (n + 1))

theorem summable_matrixLog {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ} (hX : ‖X‖ < 1) :
    Summable fun n : ℕ ↦ ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • X ^ (n + 1) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖X‖ ^ (n + 1))
    ((summable_geometric_of_lt_one (norm_nonneg X) hX).comp_injective Nat.succ_injective)
    fun n ↦ ?_
  rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos n
  calc 1 / ((n + 1 : ℕ) : ℝ) * ‖X ^ (n + 1)‖
      ≤ 1 * ‖X‖ ^ (n + 1) :=
        mul_le_mul h1 (norm_pow_le' X (Nat.succ_pos n)) (norm_nonneg _) zero_le_one
    _ = ‖X‖ ^ (n + 1) := one_mul _

/-- Composition of `matrixLog` with a holomorphic matrix function of norm `< 1` is holomorphic. -/
theorem differentiableOn_matrixLog_comp {m : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → Matrix (Fin m) (Fin m) ℂ} (hA : DifferentiableOn ℂ A U)
    (hA_lt : ∀ z ∈ U, ‖A z‖ < 1) :
    DifferentiableOn ℂ (fun z ↦ matrixLog (A z)) U := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  let r : ℝ := (‖A z₀‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith [norm_nonneg (A z₀)]
  have hr1 : r < 1 := by dsimp only [r]; linarith [hA_lt z₀ hz₀]
  have hcont : ContinuousAt A z₀ := hA.continuousOn.continuousAt (hU.mem_nhds hz₀)
  have hlt : ‖A z₀‖ < r := by dsimp only [r]; linarith [hA_lt z₀ hz₀]
  have hnhds : {z | z ∈ U ∧ ‖A z‖ < r} ∈ 𝓝 z₀ :=
    Filter.inter_mem (hU.mem_nhds hz₀) (hcont.norm.eventually (Iio_mem_nhds hlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let S : ℕ → ℂ → Matrix (Fin m) (Fin m) ℂ := fun N z ↦
    ∑ n ∈ Finset.range N, (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • (A z) ^ (n + 1))
  have hS_diff : ∀ N, DifferentiableOn ℂ (S N) (ball z₀ δ) := fun N ↦ by
    refine DifferentiableOn.fun_sum fun n _ ↦ ?_
    intro z hz
    have hpow := ((hA z (hball hz).1).mono (fun w hw ↦ (hball hw).1)).pow (n + 1)
    exact hpow.const_smul (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)))
  have hS_tail : ∀ N, ∀ z ∈ ball z₀ δ,
      ‖matrixLog (A z) - S N z‖ ≤ r ^ (N + 1) / (1 - r) := by
    intro N z hz
    have hAz_le : ‖A z‖ ≤ r := le_of_lt (hball hz).2
    have hAz_lt : ‖A z‖ < 1 := lt_of_le_of_lt hAz_le hr1
    have hsum := summable_matrixLog hAz_lt
    rw [matrixLog, ← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
    have hdom : ∀ k : ℕ,
        ‖((-1 : ℂ) ^ (k + N) / ((k + N + 1 : ℕ) : ℂ)) • (A z) ^ (k + N + 1)‖ ≤
          r ^ (N + 1) * r ^ k := fun k ↦ by
      rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
      have h1 : (1 : ℝ) / ((k + N + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos (k + N)
      calc 1 / ((k + N + 1 : ℕ) : ℝ) * ‖(A z) ^ (k + N + 1)‖
          ≤ 1 * ‖A z‖ ^ (k + N + 1) :=
            mul_le_mul h1 (norm_pow_le' (A z) (Nat.succ_pos _)) (norm_nonneg _) zero_le_one
        _ = ‖A z‖ ^ (N + 1) * ‖A z‖ ^ k := by rw [one_mul, ← pow_add]; congr 1; omega
        _ ≤ r ^ (N + 1) * r ^ k :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hAz_le _)
              (pow_le_pow_left₀ (norm_nonneg _) hAz_le _) (by positivity) (by positivity)
    have hgeom : Summable fun k : ℕ ↦ r ^ (N + 1) * r ^ k :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have hle :
        ‖∑' k : ℕ,
          ((-1 : ℂ) ^ (k + N) / ((k + N + 1 : ℕ) : ℂ)) • (A z) ^ (k + N + 1)‖ ≤
          ∑' k : ℕ, r ^ (N + 1) * r ^ k :=
      (norm_tsum_le_tsum_norm (hsum.comp_injective (add_left_injective N)).norm).trans
        (Summable.tsum_le_tsum hdom (hsum.comp_injective (add_left_injective N)).norm hgeom)
    rwa [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv] at hle
  have hlog_diff : DifferentiableOn ℂ (fun z ↦ matrixLog (A z)) (ball z₀ δ) := by
    refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
    have hunif : TendstoUniformlyOn (fun N z ↦ S N z i j) (fun z ↦ matrixLog (A z) i j) atTop
        (ball z₀ δ) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have htail_lim : Tendsto (fun N : ℕ ↦ r ^ (N + 1) / (1 - r)) atTop (𝓝 0) := by
        have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
        simpa using h1.div_const (1 - r)
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htail_lim).2 ε hε)
      refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN z hz ↦ ?_⟩
      rw [dist_eq_norm]
      calc ‖matrixLog (A z) i j - S N z i j‖ = ‖(matrixLog (A z) - S N z) i j‖ := rfl
        _ ≤ ‖matrixLog (A z) - S N z‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
        _ ≤ r ^ (N + 1) / (1 - r) := hS_tail N z hz
        _ < ε := hN₀ N hN
    exact hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun N ↦ (differentiableOn_matrix_iff.mp (hS_diff N)) i j)
      isOpen_ball
  exact hlog_diff.differentiableAt (ball_mem_nhds z₀ hδ)

private lemma norm_exp_sub_one_sub_le {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) :
    ‖NormedSpace.exp Z - 1 - Z‖ ≤ ‖Z‖ ^ 2 * Real.exp ‖Z‖ := by
  have hsum : Summable fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • Z ^ n) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Z).of_norm
  have hexp : NormedSpace.exp Z = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • Z ^ n) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  rw [hexp, ← hsum.sum_add_tsum_nat_add 2]
  have h01 : ∑ i ∈ Finset.range 2, ((i.factorial : ℂ)⁻¹ • Z ^ i) = 1 + Z := by
    simp [Finset.sum_range_succ]
  rw [h01, show (1 + Z + ∑' i, (((i + 2).factorial : ℂ)⁻¹ • Z ^ (i + 2))) - 1 - Z =
    ∑' i, (((i + 2).factorial : ℂ)⁻¹ • Z ^ (i + 2)) by abel]
  have hdom : ∀ i : ℕ, ‖(((i + 2).factorial : ℂ)⁻¹ • Z ^ (i + 2))‖ ≤
      ‖Z‖ ^ 2 * (‖Z‖ ^ i / (i.factorial : ℝ)) := fun i ↦ by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : (i.factorial : ℝ) ≤ ((i + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right i 2)
    have hinv : (((i + 2).factorial : ℝ))⁻¹ ≤ (i.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hfac
    calc (((i + 2).factorial : ℝ))⁻¹ * ‖Z ^ (i + 2)‖
        ≤ (i.factorial : ℝ)⁻¹ * ‖Z‖ ^ (i + 2) :=
          mul_le_mul hinv (norm_pow_le' Z (by omega)) (norm_nonneg _) (by positivity)
      _ = ‖Z‖ ^ 2 * (‖Z‖ ^ i / (i.factorial : ℝ)) := by rw [pow_add]; ring
  have hgs : Summable fun i : ℕ ↦ ‖Z‖ ^ 2 * (‖Z‖ ^ i / (i.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖Z‖).mul_left _
  have hle := (norm_tsum_le_tsum_norm (hsum.comp_injective (add_left_injective 2)).norm).trans
    (Summable.tsum_le_tsum hdom (hsum.comp_injective (add_left_injective 2)).norm hgs)
  rw [tsum_mul_left] at hle
  have hexpR : Real.exp ‖Z‖ = ∑' i : ℕ, ‖Z‖ ^ i / (i.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rwa [hexpR]

/-- Exponential inverts the matrix Mercator logarithm on the open unit ball:
`NormedSpace.exp (matrixLog X) = 1 + X` for `‖X‖ < 1`. -/
theorem exp_matrixLog {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ} (hX : ‖X‖ < 1) :
    NormedSpace.exp (matrixLog X) = 1 + X := by
  by_cases hX0 : X = 0
  · subst hX0
    simp [matrixLog, NormedSpace.exp_zero]
  have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
  let r₀ : ℝ := (1 + ‖X‖⁻¹) / 2
  have hr₀_gt1 : 1 < r₀ := by
    have : 1 < ‖X‖⁻¹ := (one_lt_inv₀ hXpos).mpr hX
    dsimp only [r₀]; linarith
  have hr₀_mul : r₀ * ‖X‖ < 1 := by
    have : r₀ * ‖X‖ = (‖X‖ + 1) / 2 := by dsimp only [r₀]; field_simp [ne_of_gt hXpos]
    linarith
  have ht_lt : ∀ t ∈ Ioo (-r₀) r₀, ‖(t : ℂ) • X‖ < 1 := fun t ht ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |t| < r₀ := abs_lt.mpr ht
    calc |t| * ‖X‖ < r₀ * ‖X‖ := mul_lt_mul_of_pos_right habs hXpos
      _ < 1 := hr₀_mul
  let g : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ matrixLog ((t : ℂ) • X)
  let k : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ (1 + (t : ℂ) • X)⁻¹
  have hk_tsum : ∀ t ∈ Ioo (-r₀) r₀,
      k t = ∑' n : ℕ, ((-(t : ℂ)) ^ n • X ^ n) := fun t ht ↦ by
    let Y : Matrix (Fin m) (Fin m) ℂ := -((t : ℂ) • X)
    have hYlt : ‖Y‖ < 1 := by simpa [Y] using ht_lt t ht
    have hYsum : Summable fun n : ℕ ↦ Y ^ n :=
      Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg Y) hYlt)
        fun n ↦ by
          rcases n with _ | n
          · simp [norm_one_matrix_le m]
          · exact norm_pow_le' Y (Nat.succ_pos n)
    have hprod : (1 - Y) * (∑' n : ℕ, Y ^ n) = 1 := by
      have h1 : (1 - Y) * (∑' n : ℕ, Y ^ n) =
          (∑' n : ℕ, Y ^ n) - ∑' n : ℕ, Y ^ (n + 1) := by
        rw [sub_mul, one_mul, ← (hYsum.hasSum.mul_left Y).tsum_eq]
        congr 1; refine tsum_congr fun n ↦ by rw [pow_succ']
      rw [h1, hYsum.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]
    have h1Y : 1 - Y = 1 + (t : ℂ) • X := by simp [Y]
    have hunit := (isUnit_one_add_of_norm_lt_one (ht_lt t ht)).1
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hS : k t = ∑' n : ℕ, Y ^ n := by
      calc k t = k t * ((1 + (t : ℂ) • X) * ∑' n : ℕ, Y ^ n) := by
            rw [← h1Y, hprod, Matrix.mul_one]
        _ = (k t * (1 + (t : ℂ) • X)) * ∑' n : ℕ, Y ^ n := (Matrix.mul_assoc _ _ _).symm
        _ = ∑' n : ℕ, Y ^ n := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    rw [hS]
    refine tsum_congr fun n ↦ ?_
    rw [show Y = (-(t : ℂ)) • X by simp [Y, neg_smul], smul_pow]
  have hg_deriv : ∀ t ∈ Ioo (-r₀) r₀, HasDerivAt g (k t * X) t := fun t ht ↦ by
    let term : ℕ → ℝ → Matrix (Fin m) (Fin m) ℂ := fun n s ↦
      (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) * (s : ℂ) ^ (n + 1)) • X ^ (n + 1)
    let term' : ℕ → ℝ → Matrix (Fin m) (Fin m) ℂ := fun n s ↦
      (((-1 : ℂ) ^ n * (s : ℂ) ^ n)) • X ^ (n + 1)
    have hg_eq : g = fun s ↦ ∑' n : ℕ, term n s := by
      funext s
      dsimp only [g, matrixLog, term]
      refine tsum_congr fun n ↦ ?_
      rw [smul_pow, smul_smul]
    have hdom : Summable fun n : ℕ ↦ (r₀ * ‖X‖) ^ n * ‖X‖ :=
      (summable_geometric_of_lt_one (by positivity) hr₀_mul).mul_right ‖X‖
    have hd_term : ∀ n, ∀ s ∈ Ioo (-r₀) r₀, HasDerivAt (term n) (term' n s) s :=
      fun n s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (s : ℂ) ^ n) s := by
        have hR : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * s ^ n) s := by
          simpa using hasDerivAt_pow (n + 1) s
        have hC := hR.ofReal_comp
        simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using hC
      have h2 := h1.const_mul ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ))
      have hcoeff :
          (-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) * (s : ℂ) ^ n) =
            (-1 : ℂ) ^ n * (s : ℂ) ^ n := by
        have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        field_simp [hne]
      rw [hcoeff] at h2
      simpa [term, term'] using h2.smul_const (X ^ (n + 1))
    have hbd_term : ∀ n, ∀ s ∈ Ioo (-r₀) r₀,
        ‖term' n s‖ ≤ (r₀ * ‖X‖) ^ n * ‖X‖ := fun n s hs ↦ by
      rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      have habs : |s| ≤ r₀ := le_of_lt (abs_lt.mpr hs)
      calc |s| ^ n * ‖X ^ (n + 1)‖
          ≤ r₀ ^ n * ‖X‖ ^ (n + 1) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg s) habs n)
              (norm_pow_le' X (Nat.succ_pos n)) (norm_nonneg _) (by positivity)
        _ = (r₀ * ‖X‖) ^ n * ‖X‖ := by rw [mul_pow, pow_succ]; ring
    have hsum0 : Summable fun n : ℕ ↦ term n 0 := by
      simp [term]
    have hres := hasDerivAt_tsum_of_isPreconnected hdom isOpen_Ioo isPreconnected_Ioo
      hd_term hbd_term ⟨by linarith, by linarith⟩ hsum0 ht
    rw [hg_eq]
    convert hres using 1
    rw [hk_tsum t ht]
    have hsum_k : Summable fun n : ℕ ↦ ((-(t : ℂ)) ^ n • X ^ n) := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hr₀_mul)
        fun n ↦ ?_
      rw [norm_smul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have habs : |t| ≤ r₀ := le_of_lt (abs_lt.mpr ht)
      rcases n with _ | n
      · simpa using norm_one_matrix_le m
      · calc |t| ^ (n + 1) * ‖X ^ (n + 1)‖
            ≤ r₀ ^ (n + 1) * ‖X‖ ^ (n + 1) :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) habs _)
                (norm_pow_le' X (Nat.succ_pos n)) (norm_nonneg _) (by positivity)
          _ = (r₀ * ‖X‖) ^ (n + 1) := (mul_pow _ _ _).symm
    rw [← (hsum_k.hasSum.mul_right X).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp only [term']
    rw [smul_mul_assoc, ← pow_succ,
      show (-(t : ℂ)) ^ n = (-1 : ℂ) ^ n * (t : ℂ) ^ n by rw [← mul_pow, neg_one_mul]]
  have hcomm_X_g : ∀ s, Commute X (g s) := fun s ↦ by
    by_cases hs : Summable fun n : ℕ ↦
        ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • ((s : ℂ) • X) ^ (n + 1)
    · dsimp only [g, matrixLog]
      rw [Commute, SemiconjBy, ← (hs.hasSum.mul_left X).tsum_eq,
        ← (hs.hasSum.mul_right X).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      simp only [smul_pow, mul_smul_comm, smul_mul_assoc]
      congr 2; exact (Commute.refl X).pow_right (n + 1)
    · dsimp only [g]
      rw [Commute, SemiconjBy, matrixLog, tsum_eq_zero_of_not_summable hs, mul_zero, zero_mul]
  have hcomm_g_g : ∀ s t, Commute (g s) (g t) := fun s t ↦ by
    by_cases ht' : Summable fun n : ℕ ↦
        ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • ((t : ℂ) • X) ^ (n + 1)
    · change g s * matrixLog ((t : ℂ) • X) = matrixLog ((t : ℂ) • X) * g s
      rw [matrixLog, ← (ht'.hasSum.mul_left (g s)).tsum_eq,
        ← (ht'.hasSum.mul_right (g s)).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      simp only [smul_pow, mul_smul_comm, smul_mul_assoc]
      congr 2; exact (hcomm_X_g s).symm.pow_right (n + 1)
    · change g s * matrixLog ((t : ℂ) • X) = matrixLog ((t : ℂ) • X) * g s
      rw [matrixLog, tsum_eq_zero_of_not_summable ht', mul_zero, zero_mul]
  have hexp_deriv : ∀ t ∈ Ioo (-r₀) r₀,
      HasDerivAt (fun s ↦ NormedSpace.exp (g s)) (NormedSpace.exp (g t) * (k t * X)) t :=
    fun t ht ↦ by
    rw [hasDerivAt_iff_tendsto_slope]
    have hgd := hasDerivAt_iff_tendsto_slope.mp (hg_deriv t ht)
    have hg_cont : ContinuousAt g t := (hg_deriv t ht).continuousAt
    have hfactor : slope (fun x ↦ NormedSpace.exp (g x)) t =
        fun s ↦ NormedSpace.exp (g t) *
          ((s - t)⁻¹ • (NormedSpace.exp (g s - g t) - 1)) := by
      funext s
      rw [slope_def_module, mul_smul_comm]
      congr 1
      have hadd : g s = g t + (g s - g t) := (add_sub_cancel _ _).symm
      have hcm : Commute (g t) (g s - g t) := (hcomm_g_g t s).sub_right (Commute.refl _)
      rw [hadd, NormedSpace.exp_add_of_commute hcm, mul_sub, mul_one, add_sub_cancel_left]
    rw [hfactor]
    refine tendsto_const_nhds.mul ?_
    have hsplit : (fun s : ℝ ↦ (s - t)⁻¹ • (NormedSpace.exp (g s - g t) - 1)) =
        fun s : ℝ ↦ slope g t s +
          (s - t)⁻¹ • (NormedSpace.exp (g s - g t) - 1 - (g s - g t)) := by
      funext s; rw [slope_def_module, ← smul_add]; congr 1; abel
    rw [hsplit, ← add_zero (k t * X)]
    refine hgd.add ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrem_lim :
        Tendsto (fun s : ℝ ↦ ‖slope g t s‖ * ‖g s - g t‖ * Real.exp ‖g s - g t‖)
          (𝓝[≠] t) (𝓝 (‖k t * X‖ * 0 * Real.exp 0)) := by
      have h1 : Tendsto (fun s ↦ ‖slope g t s‖) (𝓝[≠] t) (𝓝 ‖k t * X‖) := hgd.norm
      have h2 : Tendsto (fun s ↦ ‖g s - g t‖) (𝓝[≠] t) (𝓝 0) := by
        simpa using ((hg_cont.tendsto.mono_left nhdsWithin_le_nhds).sub_const (g t)).norm
      exact (h1.mul h2).mul (Real.continuous_exp.continuousAt.tendsto.comp h2)
    simp only [mul_zero, zero_mul] at hrem_lim
    refine squeeze_zero_norm' ?_ hrem_lim
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [norm_norm, norm_smul, Real.norm_eq_abs, abs_inv]
    calc |s - t|⁻¹ * ‖NormedSpace.exp (g s - g t) - 1 - (g s - g t)‖
        ≤ |s - t|⁻¹ * (‖g s - g t‖ ^ 2 * Real.exp ‖g s - g t‖) :=
          mul_le_mul_of_nonneg_left (norm_exp_sub_one_sub_le _) (by positivity)
      _ = (|s - t|⁻¹ * ‖g s - g t‖) * ‖g s - g t‖ * Real.exp ‖g s - g t‖ := by ring
      _ = ‖slope g t s‖ * ‖g s - g t‖ * Real.exp ‖g s - g t‖ := by
          rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv]
  have hk_cont : ContinuousOn k (Ioo (-r₀) r₀) :=
    continuousOn_matrix_inv
      (continuousOn_const.add ((Complex.ofRealCLM.continuous.smul continuous_const).continuousOn))
      fun s hs ↦ (isUnit_one_add_of_norm_lt_one (ht_lt s hs)).1
  have hk_deriv : ∀ t ∈ Ioo (-r₀) r₀, HasDerivAt k (-(k t * X * k t)) t := fun t ht ↦ by
    rw [hasDerivAt_iff_tendsto_slope]
    have hev : ∀ᶠ s in 𝓝[≠] t, slope k t s = -(k s * X * k t) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht), self_mem_nhdsWithin]
        with s hs hst
      have hne : s - t ≠ 0 := sub_ne_zero.mpr hst
      have hds :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_norm_lt_one (ht_lt s hs)).1
      have hdt :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_norm_lt_one (ht_lt t ht)).1
      have hdiff : k s - k t = -((s - t : ℝ) : ℂ) • (k s * X * k t) := by
        calc k s - k t = k s * (1 + (t : ℂ) • X) * k t - k s * (1 + (s : ℂ) • X) * k t := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdt, Matrix.mul_one,
                Matrix.nonsing_inv_mul _ hds, Matrix.one_mul]
          _ = k s * ((1 + (t : ℂ) • X) - (1 + (s : ℂ) • X)) * k t := by
              rw [← sub_mul, ← mul_sub]
          _ = k s * (-((s - t : ℝ) : ℂ) • X) * k t := by
              congr 2
              calc (1 + (t : ℂ) • X) - (1 + (s : ℂ) • X)
                  = (t : ℂ) • X - (s : ℂ) • X := by abel
                _ = ((t : ℂ) - (s : ℂ)) • X := (sub_smul _ _ _).symm
                _ = -((s - t : ℝ) : ℂ) • X := by push_cast; congr 1; ring
          _ = -((s - t : ℝ) : ℂ) • (k s * X * k t) := by
              simp only [mul_smul_comm, smul_mul_assoc]
      rw [slope_def_module, hdiff]
      have hcan :
          (s - t)⁻¹ • (-((s - t : ℝ) : ℂ) • (k s * X * k t)) = -(k s * X * k t) := by
        rw [← Complex.coe_smul, smul_smul]
        have hneC : ((s - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
        have hmul : (((s - t)⁻¹ : ℝ) : ℂ) * -((s - t : ℝ) : ℂ) = -1 := by
          rw [Complex.ofReal_inv, mul_neg, inv_mul_cancel₀ hneC]
        rw [hmul, neg_one_smul]
      exact hcan
    have hlim : Tendsto (fun s ↦ -(k s * X * k t)) (𝓝[≠] t) (𝓝 (-(k t * X * k t))) :=
      ((((hk_cont.continuousAt (isOpen_Ioo.mem_nhds ht)).tendsto.mono_left
        nhdsWithin_le_nhds).mul tendsto_const_nhds).mul tendsto_const_nhds).neg
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  let φ : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ NormedSpace.exp (g t) * k t
  have hφ_deriv : ∀ t ∈ Ioo (-r₀) r₀, HasDerivAt φ 0 t := fun t ht ↦ by
    have hprod := (hexp_deriv t ht).mul (hk_deriv t ht)
    convert hprod using 1
    simp only [mul_neg, Matrix.mul_assoc, add_neg_cancel]
  have hφ_const : φ 1 = φ 0 := by
    exact (convex_Ioo (-r₀) r₀).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hφ_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt ht)
          (hφ_deriv t ht).differentiableAt, (hφ_deriv t ht).hasFDerivAt.fderiv]
        simp)
      ⟨by linarith, hr₀_gt1⟩ ⟨by linarith, by linarith⟩
  have hφ0 : φ 0 = 1 := by
    simp [φ, g, k, matrixLog, NormedSpace.exp_zero]
  rw [hφ0] at hφ_const
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_norm_lt_one hX).1
  calc NormedSpace.exp (matrixLog X)
      = NormedSpace.exp (matrixLog X) * ((1 + X)⁻¹ * (1 + X)) := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    _ = φ 1 * (1 + X) := by simp [φ, g, k, Matrix.mul_assoc]
    _ = 1 + X := by rw [hφ_const, Matrix.one_mul]

/-- Uniform continuity on a compact metric space for a continuous matrix-valued function,
stated directly in terms of `‖·‖` to avoid `Matrix.instUniformSpace` unification. -/
theorem metric_uniform_of_continuousOn_compact {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : IsCompact s) {m : ℕ} {f : X → Matrix (Fin m) (Fin m) ℂ}
    (hf : ContinuousOn f s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → ‖f x - f y‖ < ε := by
  by_contra h
  push Not at h
  have hseq : ∀ n : ℕ,
      ∃ x ∈ s, ∃ y ∈ s, dist x y < ((n : ℝ) + 1)⁻¹ ∧ ε ≤ ‖f x - f y‖ :=
    fun n ↦ h ((n : ℝ) + 1)⁻¹ (by positivity)
  choose x hx y hy hdist hnorm using hseq
  obtain ⟨a, ha, φ, hφ_mono, hx_lim⟩ := hs.isSeqCompact hx
  have hy_lim : Tendsto (y ∘ φ) atTop (𝓝 a) := by
    rw [Metric.tendsto_nhds] at hx_lim ⊢
    intro r hr
    have h1 := hx_lim (r / 2) (half_pos hr)
    have h2 : ∀ᶠ n in atTop, dist (x (φ n)) (y (φ n)) < r / 2 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ (hdist (φ n)).trans ?_⟩
      have hlt : 2 / r < (φ n : ℝ) + 1 := by
        have hle : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ_mono.id_le n)
        linarith
      have hpos : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
      rw [inv_lt_comm₀ hpos (half_pos hr)]
      simpa [one_div_div] using hlt
    filter_upwards [h1, h2] with n hn1 hn2
    calc dist (y (φ n)) a ≤ dist (y (φ n)) (x (φ n)) + dist (x (φ n)) a := dist_triangle _ _ _
      _ = dist (x (φ n)) (y (φ n)) + dist (x (φ n)) a := by rw [dist_comm]
      _ < r / 2 + r / 2 := add_lt_add hn2 hn1
      _ = r := add_halves r
  have hfx : Tendsto (fun n ↦ f (x (φ n))) atTop (𝓝 (f a)) :=
    (hf a ha).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
      (Eventually.of_forall fun n ↦ hx (φ n)))
  have hfy : Tendsto (fun n ↦ f (y (φ n))) atTop (𝓝 (f a)) :=
    (hf a ha).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
      (Eventually.of_forall fun n ↦ hy (φ n)))
  have hdiff0 : Tendsto (fun n ↦ ‖f (x (φ n)) - f (y (φ n))‖) atTop (𝓝 0) := by
    simpa [sub_self] using (hfx.sub hfy).norm
  have hle0 : ε ≤ 0 := ge_of_tendsto hdiff0 (Eventually.of_forall fun n ↦ hnorm (φ n))
  linarith

/-- Norm bound for the matrix exponential: `‖exp X‖ ≤ exp ‖X‖`. -/
theorem norm_exp_matrix_le {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsum : Summable fun n : ℕ ↦ ‖(n.factorial : ℂ)⁻¹ • X ^ n‖ := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X
  refine (norm_tsum_le_tsum_norm hsum).trans
    (Summable.tsum_le_tsum (fun n ↦ ?_) hsum (Real.summable_pow_div_factorial ‖X‖))
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  cases n with
  | zero => simpa using norm_one_matrix_le m
  | succ k => exact norm_pow_le' X (Nat.succ_pos k)

/-- Quantitative Lipschitz estimate for the matrix exponential. -/
theorem norm_exp_sub_exp_le {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) :
    ‖NormedSpace.exp X - NormedSpace.exp Y‖ ≤
      ‖X - Y‖ * Real.exp (max ‖X‖ ‖Y‖) := by
  have hsumX : Summable fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • X ^ n) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X).of_norm
  have hsumY : Summable fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • Y ^ n) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Y).of_norm
  have hexpX : NormedSpace.exp X = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • X ^ n) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hexpY : NormedSpace.exp Y = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • Y ^ n) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  rw [hexpX, hexpY, ← (hsumX.hasSum.sub hsumY.hasSum).tsum_eq]
  let M : ℝ := max ‖X‖ ‖Y‖
  have hXM : ‖X‖ ≤ M := le_max_left _ _
  have hYM : ‖Y‖ ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := (norm_nonneg X).trans hXM
  have hpow_sub : ∀ n : ℕ, ‖X ^ (n + 1) - Y ^ (n + 1)‖ ≤
      ((n + 1 : ℕ) : ℝ) * M ^ n * ‖X - Y‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : X ^ (n + 2) - Y ^ (n + 2) =
          X * (X ^ (n + 1) - Y ^ (n + 1)) + (X - Y) * Y ^ (n + 1) := by
        rw [pow_succ' X (n + 1), pow_succ' Y (n + 1)]
        noncomm_ring
      rw [hsplit]
      have h1 : ‖X * (X ^ (n + 1) - Y ^ (n + 1))‖ ≤
          M * (((n + 1 : ℕ) : ℝ) * M ^ n * ‖X - Y‖) :=
        (norm_mul_le _ _).trans (mul_le_mul hXM ih (norm_nonneg _) hM0)
      have h2 : ‖(X - Y) * Y ^ (n + 1)‖ ≤ ‖X - Y‖ * M ^ (n + 1) := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_left
          ((norm_pow_le' Y (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg Y) hYM _))
          (norm_nonneg _)
      calc ‖X * (X ^ (n + 1) - Y ^ (n + 1)) + (X - Y) * Y ^ (n + 1)‖
          ≤ ‖X * (X ^ (n + 1) - Y ^ (n + 1))‖ + ‖(X - Y) * Y ^ (n + 1)‖ := norm_add_le _ _
        _ ≤ M * (((n + 1 : ℕ) : ℝ) * M ^ n * ‖X - Y‖) + ‖X - Y‖ * M ^ (n + 1) :=
            add_le_add h1 h2
        _ = ((n + 2 : ℕ) : ℝ) * M ^ (n + 1) * ‖X - Y‖ := by push_cast; rw [pow_succ]; ring
  rw [(hsumX.sub hsumY).tsum_eq_zero_add]
  simp only [pow_zero, sub_self, zero_add]
  have hdom : ∀ n : ℕ, ‖(((n + 1).factorial : ℂ)⁻¹ • X ^ (n + 1) -
      ((n + 1).factorial : ℂ)⁻¹ • Y ^ (n + 1))‖ ≤
      ‖X - Y‖ * (M ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [← smul_sub, norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    calc (((n + 1).factorial : ℝ))⁻¹ * ‖X ^ (n + 1) - Y ^ (n + 1)‖
        ≤ (((n + 1).factorial : ℝ))⁻¹ * (((n + 1 : ℕ) : ℝ) * M ^ n * ‖X - Y‖) :=
          mul_le_mul_of_nonneg_left (hpow_sub n) (by positivity)
      _ = ‖X - Y‖ * (M ^ n / (n.factorial : ℝ)) := by
          rw [hfac]
          have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hne1, hne2]
  have hsub_s := ((hsumX.sub hsumY).comp_injective Nat.succ_injective).norm
  have hgs : Summable fun n : ℕ ↦ ‖X - Y‖ * (M ^ n / (n.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial M).mul_left _
  have hle := (norm_tsum_le_tsum_norm hsub_s).trans (Summable.tsum_le_tsum hdom hsub_s hgs)
  rw [tsum_mul_left] at hle
  have hexpM : Real.exp M = ∑' n : ℕ, M ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rwa [hexpM]

/-- Perturbation bound for finite products of bounded matrices. -/
theorem norm_list_prod_sub_le {m : ℕ} {B : ℝ} (hB : 1 ≤ B) :
    ∀ {s : ℕ} {f g : Fin s → Matrix (Fin m) (Fin m) ℂ} {δ : ℝ},
      (∀ j, ‖f j‖ ≤ B) → (∀ j, ‖g j‖ ≤ B) → (∀ j, ‖f j - g j‖ ≤ δ) →
      ‖(List.ofFn f).prod - (List.ofFn g).prod‖ ≤ (s : ℝ) * B ^ s * δ := by
  intro s
  induction s with
  | zero => intro _ _ _ _ _ _; simp
  | succ s ih =>
    intro f g δ hf hg hfg
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hfg 0)
    let Pf := (List.ofFn (fun j : Fin s ↦ f j.succ)).prod
    let Pg := (List.ofFn (fun j : Fin s ↦ g j.succ)).prod
    have hsplit : f 0 * Pf - g 0 * Pg = (f 0 - g 0) * Pf + g 0 * (Pf - Pg) := by noncomm_ring
    change ‖f 0 * Pf - g 0 * Pg‖ ≤ _
    rw [hsplit]
    have hprod_le : ∀ (L : List (Matrix (Fin m) (Fin m) ℂ)),
        (∀ X ∈ L, ‖X‖ ≤ B) → ‖L.prod‖ ≤ B ^ L.length := by
      intro L
      induction L with
      | nil => intro _; simpa using norm_one_matrix_le m
      | cons X Xs ihL =>
        intro hL
        rw [List.prod_cons, List.length_cons, pow_succ']
        exact (norm_mul_le _ _).trans (mul_le_mul (hL X List.mem_cons_self)
          (ihL fun Y hY ↦ hL Y (List.mem_cons_of_mem X hY)) (norm_nonneg _) (by linarith))
    have hfp : ‖Pf‖ ≤ B ^ s := by
      have h1 := hprod_le (List.ofFn fun j : Fin s ↦ f j.succ) fun X hX ↦ by
        rw [List.mem_ofFn] at hX; rcases hX with ⟨j, rfl⟩; exact hf j.succ
      simpa [Pf] using h1
    have h1 : ‖(f 0 - g 0) * Pf‖ ≤ B ^ (s + 1) * δ := by
      have hBpow : B ^ s ≤ B ^ (s + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ B) s]
      calc ‖(f 0 - g 0) * Pf‖ ≤ ‖f 0 - g 0‖ * ‖Pf‖ := norm_mul_le _ _
        _ ≤ δ * B ^ s := mul_le_mul (hfg 0) hfp (norm_nonneg _) hδ0
        _ ≤ δ * B ^ (s + 1) := mul_le_mul_of_nonneg_left hBpow hδ0
        _ = B ^ (s + 1) * δ := mul_comm _ _
    have h2 : ‖g 0 * (Pf - Pg)‖ ≤ (s : ℝ) * B ^ (s + 1) * δ := by
      have hih := ih (fun j ↦ hf j.succ) (fun j ↦ hg j.succ) (fun j ↦ hfg j.succ)
      calc ‖g 0 * (Pf - Pg)‖ ≤ ‖g 0‖ * ‖Pf - Pg‖ := norm_mul_le _ _
        _ ≤ B * ((s : ℝ) * B ^ s * δ) := mul_le_mul (hg 0) hih (norm_nonneg _) (by linarith)
        _ = (s : ℝ) * B ^ (s + 1) * δ := by rw [pow_succ']; ring
    calc ‖(f 0 - g 0) * Pf + g 0 * (Pf - Pg)‖
        ≤ ‖(f 0 - g 0) * Pf‖ + ‖g 0 * (Pf - Pg)‖ := norm_add_le _ _
      _ ≤ B ^ (s + 1) * δ + (s : ℝ) * B ^ (s + 1) * δ := add_le_add h1 h2
      _ = ((s + 1 : ℕ) : ℝ) * B ^ (s + 1) * δ := by push_cast; ring

/-- Algebraic telescoping of a reversed step product
`∏_{j=0}^{s-1} M (s - j) * (M (s - 1 - j))⁻¹ = M s`. -/
private lemma list_ofFn_rev_step_prod {m : ℕ} (M : ℕ → Matrix (Fin m) (Fin m) ℂ)
    (h0 : M 0 = 1) :
    ∀ s : ℕ, (∀ k < s, IsUnit (M k)) →
      (List.ofFn fun j : Fin s ↦ M (s - j.1) * (M (s - 1 - j.1))⁻¹).prod = M s := by
  intro s
  induction s with
  | zero => intro _; simp [h0]
  | succ s ih =>
    intro hu
    rw [List.ofFn_succ, List.prod_cons]
    have htail :
        (List.ofFn fun j : Fin s ↦
          M (s + 1 - j.succ.1) * (M (s + 1 - 1 - j.succ.1))⁻¹) =
          List.ofFn fun j : Fin s ↦ M (s - j.1) * (M (s - 1 - j.1))⁻¹ := by
      congr 1; funext j
      have h1 : s + 1 - j.succ.1 = s - j.1 := by simp [Nat.succ_sub_succ_eq_sub]
      have h2 : s + 1 - 1 - j.succ.1 = s - 1 - j.1 := by
        simp only [Fin.val_succ]; omega
      rw [h1, h2]
    rw [htail, ih (fun k hk ↦ hu k (Nat.lt_succ_of_lt hk))]
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hu s (Nat.lt_succ_self s))
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]

/-- Uniform small-step subdivision along straight-line paths from `w₀` in a compact star-convex
set `K ⊆ U`. -/
private lemma exists_starConvex_subdivision {m : ℕ} {U K : Set ℂ} {w₀ : ℂ}
    (hK_comp : IsCompact K) (hKU : K ⊆ U)
    (hK_star : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ K,
      ((1 - t : ℝ) : ℂ) * w₀ + (t : ℂ) * w ∈ K)
    {M : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hM_cont : ContinuousOn M U) (hM_unit : ∀ w ∈ U, IsUnit (M w)) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ k : ℕ, k < N₁ → ∀ w ∈ K,
      let t0 : ℝ := (k : ℝ) / (N₁ : ℝ)
      let t1 : ℝ := ((k + 1 : ℕ) : ℝ) / (N₁ : ℝ)
      ‖M (((1 - t1 : ℝ) : ℂ) * w₀ + (t1 : ℂ) * w) *
        (M (((1 - t0 : ℝ) : ℂ) * w₀ + (t0 : ℂ) * w))⁻¹ - 1‖ < 1 / 2 := by
  have hMi_cont : ContinuousOn (fun w ↦ (M w)⁻¹) U := continuousOn_matrix_inv hM_cont hM_unit
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn (hMi_cont.mono hKU)
  let K₀ : ℝ := max B 0 + 1
  have hK₀_pos : 0 < K₀ := by positivity
  have hMi_bd : ∀ w ∈ K, ‖(M w)⁻¹‖ ≤ K₀ := fun w hw ↦
    (hB w hw).trans (by dsimp only [K₀]; linarith [le_max_left B 0])
  let γ : ℝ × ℂ → ℂ := fun p ↦ ((1 - p.1 : ℝ) : ℂ) * w₀ + (p.1 : ℂ) * p.2
  have hγ_maps : MapsTo γ (Icc (0 : ℝ) 1 ×ˢ K) K := fun p hp ↦ hK_star p.1 hp.1 p.2 hp.2
  have hγ_cont : Continuous γ := by
    have h1 : Continuous fun p : ℝ × ℂ ↦ ((1 - p.1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.continuous.comp (continuous_const.sub continuous_fst)
    have h2 : Continuous fun p : ℝ × ℂ ↦ (p.1 : ℂ) :=
      Complex.ofRealCLM.continuous.comp continuous_fst
    exact (h1.mul continuous_const).add (h2.mul continuous_snd)
  have hΦ_cont : ContinuousOn (M ∘ γ) (Icc (0 : ℝ) 1 ×ˢ K) :=
    (hM_cont.mono hKU).comp hγ_cont.continuousOn hγ_maps
  obtain ⟨δ, hδ, hδ_uc⟩ := metric_uniform_of_continuousOn_compact
    (isCompact_Icc.prod hK_comp) hΦ_cont (ε := 1 / (2 * K₀)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (δ⁻¹)
  refine ⟨N + 1, Nat.succ_pos N, fun k hk w hw ↦ ?_⟩
  let N₁ : ℕ := N + 1
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by positivity
  have hinv_lt : (N₁ : ℝ)⁻¹ < δ := by
    have hgt : δ⁻¹ < (N₁ : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ N)
    exact (inv_lt_comm₀ hδ hN₁_pos).mp hgt
  let t0 : ℝ := (k : ℝ) / (N₁ : ℝ)
  let t1 : ℝ := ((k + 1 : ℕ) : ℝ) / (N₁ : ℝ)
  have ht0 : t0 ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN₁_pos).mpr (by exact_mod_cast le_of_lt hk)⟩
  have ht1 : t1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN₁_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk)⟩
  have hw0 : γ (t0, w) ∈ K := hγ_maps ⟨ht0, hw⟩
  have hdist : dist (t1, w) (t0, w) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    have hsub : t1 - t0 = (N₁ : ℝ)⁻¹ := by
      dsimp only [t0, t1]; push_cast; field_simp [ne_of_gt hN₁_pos]; ring
    rw [hsub, abs_of_pos (inv_pos.mpr hN₁_pos)]
    exact hinv_lt
  have hdiff_M := hδ_uc (t1, w) ⟨ht1, hw⟩ (t0, w) ⟨ht0, hw⟩ hdist
  have hd0 := (Matrix.isUnit_iff_isUnit_det _).mp (hM_unit _ (hKU hw0))
  have hrew : M (γ (t1, w)) * (M (γ (t0, w)))⁻¹ - 1 =
      (M (γ (t1, w)) - M (γ (t0, w))) * (M (γ (t0, w)))⁻¹ := by
    rw [sub_mul, Matrix.mul_nonsing_inv _ hd0]
  change ‖M (γ (t1, w)) * (M (γ (t0, w)))⁻¹ - 1‖ < 1 / 2
  rw [hrew]
  calc ‖(M (γ (t1, w)) - M (γ (t0, w))) * (M (γ (t0, w)))⁻¹‖
      ≤ ‖M (γ (t1, w)) - M (γ (t0, w))‖ * ‖(M (γ (t0, w)))⁻¹‖ := norm_mul_le _ _
    _ ≤ ‖M (γ (t1, w)) - M (γ (t0, w))‖ * K₀ :=
        mul_le_mul_of_nonneg_left (hMi_bd _ hw0) (norm_nonneg _)
    _ < (1 / (2 * K₀)) * K₀ := mul_lt_mul_of_pos_right hdiff_M hK₀_pos
    _ = 1 / 2 := by field_simp [ne_of_gt hK₀_pos]

/-- **Star-convex homotopy-logarithm factorization**: if `G` is holomorphic and pointwise
invertible on `U`, and `V ⊆ K ⊆ U` with `V` open, `K` compact, and `K` star-convex at `w₀`,
then on `V`, `G w = (∏_j exp (L j w)) * G w₀` for finitely many holomorphic matrix functions
`L j` on `V`. -/
theorem exists_homotopy_log_factorization_of_starConvex {m : ℕ}
    {U K V : Set ℂ} {w₀ : ℂ} (hV : IsOpen V) (hK_comp : IsCompact K)
    (hVK : V ⊆ K) (hKU : K ⊆ U) (hw₀U : w₀ ∈ U)
    (hK_star : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ K,
      ((1 - t : ℝ) : ℂ) * w₀ + (t : ℂ) * w ∈ K)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hG_diff : DifferentiableOn ℂ G U) (hG_unit : ∀ w ∈ U, IsUnit (G w)) :
    ∃ (N₁ : ℕ) (L : Fin N₁ → ℂ → Matrix (Fin m) (Fin m) ℂ),
      (∀ k : Fin N₁, DifferentiableOn ℂ (L k) V) ∧
      (∀ w ∈ V,
        (List.ofFn fun j : Fin N₁ ↦ NormedSpace.exp (L j w)).prod * G w₀ = G w) := by
  let M : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ G w * (G w₀)⁻¹
  have hd0 : IsUnit (G w₀).det := (Matrix.isUnit_iff_isUnit_det (G w₀)).mp (hG_unit w₀ hw₀U)
  have hM_diff : DifferentiableOn ℂ M U := hG_diff.mul (differentiableOn_const _)
  have hM_unit : ∀ w ∈ U, IsUnit (M w) := fun w hw ↦
    (hG_unit w hw).mul (Units.isUnit
      ⟨(G w₀)⁻¹, G w₀, Matrix.nonsing_inv_mul _ hd0, Matrix.mul_nonsing_inv _ hd0⟩)
  have hM0 : M w₀ = 1 := Matrix.mul_nonsing_inv (G w₀) hd0
  have hMi_diff : DifferentiableOn ℂ (fun w ↦ (M w)⁻¹) U :=
    differentiableOn_matrix_inv hM_diff hM_unit
  obtain ⟨N₁, hN₁_pos_nat, hstep_lt⟩ := exists_starConvex_subdivision hK_comp hKU hK_star
    hM_diff.continuousOn hM_unit
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁_pos_nat
  let tPt : ℕ → ℝ := fun k ↦ (k : ℝ) / (N₁ : ℝ)
  let seg : ℕ → ℂ → ℂ := fun k w ↦ ((1 - tPt k : ℝ) : ℂ) * w₀ + (tPt k : ℂ) * w
  let step : ℕ → ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun k w ↦ M (seg (k + 1) w) * (M (seg k w))⁻¹
  have hseg_maps : ∀ k ≤ N₁, MapsTo (seg k) V U := fun k hk w hw ↦ by
    have ht : tPt k ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN₁_pos).mpr (by exact_mod_cast hk)⟩
    exact hKU (hK_star (tPt k) ht w (hVK hw))
  have hseg_diff : ∀ k : ℕ, DifferentiableOn ℂ (seg k) V := fun k ↦
    (differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)
  have hstep_diff : ∀ k < N₁, DifferentiableOn ℂ (step k) V := fun k hk ↦
    (hM_diff.comp (hseg_diff (k + 1)) (hseg_maps (k + 1) (Nat.succ_le_of_lt hk))).mul
      (hMi_diff.comp (hseg_diff k) (hseg_maps k (le_of_lt hk)))
  let L : Fin N₁ → ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun j w ↦ matrixLog (step (N₁ - 1 - j.1) w - 1)
  refine ⟨N₁, L, fun j ↦ ?_, fun w hw ↦ ?_⟩
  · have hlt : N₁ - 1 - j.1 < N₁ := by omega
    exact differentiableOn_matrixLog_comp hV
      ((hstep_diff _ hlt).sub (differentiableOn_const 1))
      fun w hw ↦ (hstep_lt _ hlt w (hVK hw)).trans (by norm_num)
  · have hlist : (List.ofFn fun j : Fin N₁ ↦ NormedSpace.exp (L j w)) =
        List.ofFn fun j : Fin N₁ ↦
          M (seg (N₁ - j.1) w) * (M (seg (N₁ - 1 - j.1) w))⁻¹ := by
      congr 1; funext j
      have hlt : N₁ - 1 - j.1 < N₁ := by omega
      have hsucc : N₁ - 1 - j.1 + 1 = N₁ - j.1 := by omega
      have hbd : ‖step (N₁ - 1 - j.1) w - 1‖ < 1 :=
        (hstep_lt _ hlt w (hVK hw)).trans (by norm_num)
      dsimp only [L]
      rw [exp_matrixLog hbd, add_sub_cancel]
      dsimp only [step]
      rw [hsucc]
    rw [hlist]
    have h0 : M (seg 0 w) = 1 := by simp [seg, tPt, hM0]
    have htele := list_ofFn_rev_step_prod (fun k ↦ M (seg k w)) h0 N₁
      (fun k hk ↦ hM_unit _ (hseg_maps k (le_of_lt hk) hw))
    rw [htele]
    have htN : tPt N₁ = 1 := div_self (ne_of_gt hN₁_pos)
    have hsegN : seg N₁ w = w := by simp [seg, htN]
    rw [hsegN]
    dsimp only [M]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd0, Matrix.mul_one]

/-- Entrywise Taylor-polynomial uniform approximation of a holomorphic matrix function on
`closedBall 0 r ⊂ ball 0 r₁`. -/
private lemma exists_entire_matrix_approx_on_closedBall {m : ℕ} {r r₁ : ℝ}
    (hr : 0 ≤ r) (hrr₁ : r < r₁)
    {L : ℂ → Matrix (Fin m) (Fin m) ℂ} (hL : DifferentiableOn ℂ L (ball (0 : ℂ) r₁))
    {η : ℝ} (hη : 0 < η) :
    ∃ Q : ℂ → Matrix (Fin m) (Fin m) ℂ,
      Differentiable ℂ Q ∧ ∀ w ∈ closedBall (0 : ℂ) r, ‖Q w - L w‖ < η := by
  let r₂ : ℝ := (r + r₁) / 2
  have hrr₂ : r < r₂ := by dsimp only [r₂]; linarith
  have hr₂r₁ : r₂ < r₁ := by dsimp only [r₂]; linarith
  have hr₂pos : 0 < r₂ := lt_of_le_of_lt hr hrr₂
  have hηm : 0 < η / ((m : ℝ) + 1) := div_pos hη (by positivity)
  have hentry : ∀ i j : Fin m, ∃ q : ℂ → ℂ,
      Differentiable ℂ q ∧
      ∀ w ∈ closedBall (0 : ℂ) r, ‖q w - L w i j‖ < η / ((m : ℝ) + 1) := by
    intro i j
    let r₂nn : NNReal := ⟨r₂, hr₂pos.le⟩
    have hL_cb : DifferentiableOn ℂ (fun w ↦ L w i j) (closedBall (0 : ℂ) r₂nn) :=
      ((differentiableOn_matrix_iff.mp hL) i j).mono (closedBall_subset_ball hr₂r₁)
    have hfps := hL_cb.hasFPowerSeriesOnBall (show (0 : NNReal) < r₂nn from hr₂pos)
    let r'nn : NNReal := ⟨(r + r₂) / 2, by linarith⟩
    have hr'_lt : (r'nn : ℝ≥0∞) < (r₂nn : ℝ≥0∞) := by
      exact_mod_cast (show (r + r₂) / 2 < r₂ by linarith)
    have hunif := hfps.tendstoUniformlyOn' hr'_lt
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨M_deg, hM_deg⟩ := Filter.eventually_atTop.mp (hunif (η / ((m : ℝ) + 1)) hηm)
    let q : ℂ → ℂ :=
      fun w ↦ (cauchyPowerSeries (fun z ↦ L z i j) 0 r₂nn).partialSum M_deg w
    refine ⟨q, ?_, fun w hw ↦ ?_⟩
    · have hq_eq : q = fun w ↦ ∑ n ∈ Finset.range M_deg,
          w ^ n • (cauchyPowerSeries (fun z ↦ L z i j) 0 r₂nn n fun _ ↦ 1) := by
        funext w
        dsimp only [q, FormalMultilinearSeries.partialSum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have h1 : (fun _ : Fin n ↦ w) = fun _ : Fin n ↦ w • (1 : ℂ) := by simp
        rw [h1, ContinuousMultilinearMap.map_smul_univ]
        simp [Finset.prod_const]
      rw [hq_eq]
      exact Differentiable.fun_sum fun n _ ↦ (differentiable_id.pow n).smul_const _
    · have hw' : w ∈ ball (0 : ℂ) (r'nn : ℝ) :=
        closedBall_subset_ball (show r < (r + r₂) / 2 by linarith) hw
      have hd := hM_deg M_deg le_rfl w hw'
      simpa [q, dist_eq_norm, norm_sub_rev] using hd
  choose q hq_d hq_cl using hentry
  refine ⟨fun w ↦ Matrix.of fun i j ↦ q i j w, differentiable_matrix_iff.mpr hq_d,
    fun w hw ↦ ?_⟩
  have hle : ‖(Matrix.of fun i j ↦ q i j w) - L w‖ ≤ (m : ℝ) * (η / ((m : ℝ) + 1)) :=
    matrix_norm_le_of_entry_le hηm.le fun i j ↦ (hq_cl i j w hw).le
  have hlt : (m : ℝ) * (η / ((m : ℝ) + 1)) < η := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [hη]
  exact lt_of_le_of_lt hle hlt

/-- **Disk homotopy-exponential Runge approximation**: any holomorphic invertible matrix family
`G` on `ball 0 R` can be approximated uniformly on `closedBall 0 r` (`0 ≤ r < R`) by an entire
pointwise-invertible matrix family `H : ℂ → Matrix (Fin m) (Fin m) ℂ`. -/
theorem exists_entire_isUnit_approx_on_closedBall {m : ℕ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) R))
    (hG_unit : ∀ w ∈ ball (0 : ℂ) R, IsUnit (G w))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℂ → Matrix (Fin m) (Fin m) ℂ,
      Differentiable ℂ H ∧
      (∀ w : ℂ, IsUnit (H w)) ∧
      (∀ w ∈ closedBall (0 : ℂ) r, ‖H w - G w‖ < ε) := by
  have hRpos : 0 < R := lt_of_le_of_lt hr hrR
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hRpos
  let r₁ : ℝ := (r + R) / 2
  have hrr₁ : r < r₁ := by dsimp only [r₁]; linarith
  have hr₁R : r₁ < R := by dsimp only [r₁]; linarith
  have hstar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall (0 : ℂ) r₁,
      ((1 - t : ℝ) : ℂ) * (0 : ℂ) + (t : ℂ) * w ∈ closedBall (0 : ℂ) r₁ := by
    intro t ⟨ht0, ht1⟩ w hw
    rw [mul_zero, zero_add]
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact (mul_le_mul_of_nonneg_right ht1 (norm_nonneg w)).trans (by simpa using hw)
  obtain ⟨N₁, L, hL_diff, hL_prod⟩ :=
    exists_homotopy_log_factorization_of_starConvex isOpen_ball
      (isCompact_closedBall (0 : ℂ) r₁) ball_subset_closedBall (closedBall_subset_ball hr₁R)
      h0R hstar hG_diff hG_unit
  have hL_bd_ex : ∀ k : Fin N₁,
      ∃ B : ℝ, ∀ w ∈ closedBall (0 : ℂ) r, ‖L k w‖ ≤ B := fun k ↦
    (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
      ((hL_diff k).continuousOn.mono (closedBall_subset_ball hrr₁))
  choose Bk hBk using hL_bd_ex
  let S_B : ℝ := ∑ k : Fin N₁, max (Bk k) 0
  let B₀ : ℝ := max 0 S_B + 1
  have hB₀_ge : 1 ≤ B₀ := by dsimp only [B₀]; linarith [le_max_left 0 S_B]
  have hL_le : ∀ k : Fin N₁, ∀ w ∈ closedBall (0 : ℂ) r, ‖L k w‖ ≤ B₀ :=
    fun k w hw ↦ by
    have h1 : max (Bk k) 0 ≤ S_B :=
      Finset.single_le_sum (fun j _ ↦ le_max_right (Bk j) 0) (Finset.mem_univ k)
    have h2 : Bk k ≤ max (Bk k) 0 := le_max_left _ _
    have h3 : S_B ≤ max 0 S_B := le_max_right _ _
    dsimp only [B₀]
    linarith [hBk k w hw]
  let Bexp : ℝ := Real.exp (B₀ + 1)
  have hBexp_ge1 : 1 ≤ Bexp := Real.one_le_exp (by linarith)
  let G0bd : ℝ := ‖G 0‖ + 1
  have hG0bd_pos : 0 < G0bd := by positivity
  let η' : ℝ := min 1 (ε / ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd + 1))
  have hη'_pos : 0 < η' := lt_min zero_lt_one (div_pos hε (by positivity))
  have happrox : ∀ k : Fin N₁, ∃ Q : ℂ → Matrix (Fin m) (Fin m) ℂ,
      Differentiable ℂ Q ∧ ∀ w ∈ closedBall (0 : ℂ) r, ‖Q w - L k w‖ < η' :=
    fun k ↦ exists_entire_matrix_approx_on_closedBall hr hrr₁ (hL_diff k) hη'_pos
  choose Q hQ_diff hQ_close using happrox
  let H : ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun w ↦ (List.ofFn fun j : Fin N₁ ↦ NormedSpace.exp (Q j w)).prod * G 0
  refine ⟨H, ?_, ?_, ?_⟩
  · have hexp_d : Differentiable ℂ (NormedSpace.exp : Matrix (Fin m) (Fin m) ℂ →
        Matrix (Fin m) (Fin m) ℂ) := fun X ↦ (NormedSpace.exp_analytic X).differentiableAt
    have hprod_d : ∀ s : ℕ, ∀ (f : Fin s → ℂ → Matrix (Fin m) (Fin m) ℂ),
        (∀ j, Differentiable ℂ (f j)) →
          Differentiable ℂ fun w ↦ (List.ofFn fun j ↦ f j w).prod := by
      intro s
      induction s with
      | zero => intro _ _; simp
      | succ s ih =>
        intro f hf
        have : (fun w ↦ (List.ofFn fun j : Fin (s + 1) ↦ f j w).prod) =
            fun w ↦ f 0 w * (List.ofFn fun j : Fin s ↦ f j.succ w).prod :=
          funext fun w ↦ by rw [List.ofFn_succ, List.prod_cons]
        rw [this]
        exact (hf 0).mul (ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ))
    exact (hprod_d N₁ (fun j w ↦ NormedSpace.exp (Q j w))
      (fun j ↦ hexp_d.comp (hQ_diff j))).mul (differentiable_const _)
  · intro w
    have hprod_u : ∀ (L₀ : List (Matrix (Fin m) (Fin m) ℂ)),
        (∀ X ∈ L₀, IsUnit X) → IsUnit L₀.prod := by
      intro L₀
      induction L₀ with
      | nil => intro _; exact isUnit_one
      | cons X Xs ih =>
        intro h
        rw [List.prod_cons]
        exact (h X List.mem_cons_self).mul (ih fun Y hY ↦ h Y (List.mem_cons_of_mem X hY))
    refine (hprod_u _ fun X hX ↦ ?_).mul (hG_unit 0 h0R)
    rw [List.mem_ofFn] at hX
    rcases hX with ⟨j, rfl⟩
    exact NormedSpace.isUnit_exp _
  · intro w hw
    let f : Fin N₁ → Matrix (Fin m) (Fin m) ℂ := fun j ↦ NormedSpace.exp (Q j w)
    let g : Fin N₁ → Matrix (Fin m) (Fin m) ℂ := fun j ↦ NormedSpace.exp (L j w)
    have hG_eq : (List.ofFn g).prod * G 0 = G w := hL_prod w (closedBall_subset_ball hrr₁ hw)
    have hQ_le : ∀ j : Fin N₁, ‖Q j w‖ ≤ B₀ + 1 := fun j ↦ by
      have h1 : ‖Q j w - L j w‖ ≤ 1 := (hQ_close j w hw).le.trans (min_le_left _ _)
      calc ‖Q j w‖ = ‖(Q j w - L j w) + L j w‖ := by abel_nf
        _ ≤ ‖Q j w - L j w‖ + ‖L j w‖ := norm_add_le _ _
        _ ≤ 1 + B₀ := add_le_add h1 (hL_le j w hw)
        _ = B₀ + 1 := add_comm _ _
    have hf_le : ∀ j : Fin N₁, ‖f j‖ ≤ Bexp := fun j ↦
      (norm_exp_matrix_le _).trans (Real.exp_le_exp.mpr (hQ_le j))
    have hg_le : ∀ j : Fin N₁, ‖g j‖ ≤ Bexp := fun j ↦
      (norm_exp_matrix_le _).trans
        (Real.exp_le_exp.mpr ((hL_le j w hw).trans (by linarith)))
    have hfg_le : ∀ j : Fin N₁, ‖f j - g j‖ ≤ η' * Bexp := fun j ↦ by
      have hmax : max ‖Q j w‖ ‖L j w‖ ≤ B₀ + 1 :=
        max_le (hQ_le j) ((hL_le j w hw).trans (by linarith))
      exact (norm_exp_sub_exp_le _ _).trans
        (mul_le_mul (hQ_close j w hw).le (Real.exp_le_exp.mpr hmax)
          (Real.exp_pos _).le hη'_pos.le)
    have hprod_diff := norm_list_prod_sub_le hBexp_ge1 hf_le hg_le hfg_le
    have hHG : H w - G w = ((List.ofFn f).prod - (List.ofFn g).prod) * G 0 := by
      dsimp only [H]; rw [← hG_eq, sub_mul]
    rw [hHG]
    have hη_le : η' ≤ ε / ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd + 1) := min_le_right _ _
    have hden_pos : 0 < (N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd + 1 := by positivity
    calc ‖((List.ofFn f).prod - (List.ofFn g).prod) * G 0‖
        ≤ ‖(List.ofFn f).prod - (List.ofFn g).prod‖ * ‖G 0‖ := norm_mul_le _ _
      _ ≤ ((N₁ : ℝ) * Bexp ^ N₁ * (η' * Bexp)) * G0bd :=
          mul_le_mul hprod_diff (by dsimp only [G0bd]; linarith) (norm_nonneg _) (by positivity)
      _ = η' * ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd) := by ring
      _ ≤ (ε / ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd + 1)) *
            ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd) :=
          mul_le_mul_of_nonneg_right hη_le (by positivity)
      _ < (ε / ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd + 1)) *
            ((N₁ : ℝ) * Bexp ^ N₁ * Bexp * G0bd + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden_pos)
      _ = ε := div_mul_cancel₀ ε hden_pos.ne'

end DiskApproximation

end TauCeti.RiemannSurface.MeromorphicFunction
