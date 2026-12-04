/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.Matrix.SpectralFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import PaperLib.Analysis.Matrix.SchattenDuhamel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Homogeneous
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Smoothness of Vector $\ell_p$ and Matrix Schatten-$p$ Norms

This module establishes the foundational quadratic smoothness bounds and norm sandwich
inequalities for vector $\ell_p$ norms ($2 \le p < \infty$) and symmetric/rectangular matrix
Schatten-$p$ norms ($2 \le p < \infty$), following Juditsky–Nemirovski (2008).

## Main declarations

- **Vector $\ell_p$ and $\ell_\infty$ seminorms** (`PaperLib.NormedSpace`):
  `PaperLib.NormedSpace.lpSeminorm`, `PaperLib.NormedSpace.lpSeminorm_apply`,
  `PaperLib.NormedSpace.lpSeminorm_eq_zero_iff`, `PaperLib.NormedSpace.lpSeminorm_two`,
  `PaperLib.NormedSpace.lpSeminorm_abs`, `PaperLib.NormedSpace.lInfSeminorm`,
  `PaperLib.NormedSpace.lInfSeminorm_apply`, `PaperLib.NormedSpace.abs_ofLp_le_lInfSeminorm`,
  `PaperLib.NormedSpace.lInfSeminorm_le_lpSeminorm`,
  `PaperLib.NormedSpace.lpSeminorm_le_card_rpow_mul_lInfSeminorm`,
  `PaperLib.NormedSpace.contDiff_two_abs_rpow`,
  `PaperLib.NormedSpace.contDiff_one_lpSeminorm_sq`,
  `PaperLib.NormedSpace.lpSeminorm_sq_add_le`.
- **Divided-difference inequality and matrix Schatten-$p$ smoothness** (`PaperLib.Matrix`):
  `PaperLib.Matrix.dslope_deriv_abs_rpow_le`, `PaperLib.Matrix.realSchattenSeminorm`,
  `PaperLib.Matrix.realSchattenSeminorm_apply`,
  `PaperLib.Matrix.realSchattenSeminorm_eq_zero_iff`, `PaperLib.Matrix.l2OpSeminorm`,
  `PaperLib.Matrix.l2OpSeminorm_apply`, `PaperLib.Matrix.l2OpSeminorm_eq_zero_iff`,
  `PaperLib.Matrix.l2OpSeminorm_le_schattenNorm`,
  `PaperLib.Matrix.schattenNorm_le_min_card_rpow_mul_l2OpSeminorm`,
  `PaperLib.Matrix.selfAdjointSchattenSeminorm`,
  `PaperLib.Matrix.selfAdjointSchattenSeminorm_apply`,
  `PaperLib.Matrix.selfAdjointSchattenSeminorm_eq_zero_iff`,
  `PaperLib.Matrix.selfAdjointL2OpSeminorm`, `PaperLib.Matrix.selfAdjointL2OpSeminorm_apply`,
  `PaperLib.Matrix.selfAdjointL2OpSeminorm_eq_zero_iff`,
  `PaperLib.Matrix.selfAdjointL2OpSeminorm_le_selfAdjointSchattenSeminorm`,
  `PaperLib.Matrix.selfAdjointSchattenSeminorm_le_card_rpow_mul_selfAdjointL2OpSeminorm`,
  `PaperLib.Matrix.schattenNorm_blockDilation`,
  `PaperLib.Matrix.contDiff_one_schattenNorm_sq_selfAdjoint`,
  `PaperLib.Matrix.schattenNorm_sq_add_le_selfAdjoint`,
  `PaperLib.Matrix.contDiff_one_schattenNorm_sq`,
  `PaperLib.Matrix.schattenNorm_sq_add_le`.
-/

public section

open Filter Set Topology
open scoped BigOperators ContDiff InnerProductSpace NNReal

/-! ### Private One-Dimensional and Segment Smoothness Helpers -/

private lemma quad_le_of_second_deriv_le {φ φ' : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, HasDerivAt φ' d t ∧ d ≤ M)
    (hcont : ContinuousOn φ' (Icc 0 1)) :
    φ 1 ≤ φ 0 + φ' 0 + M / 2 := by
  have hslope : ∀ t ∈ Icc (0 : ℝ) 1, φ' t ≤ φ' 0 + M * t := fun t ht ↦ by
    let ψ : ℝ → ℝ := fun u ↦ φ' u - M * u
    have hψ : ∀ s ∈ Icc (0 : ℝ) t, ∃ d, HasDerivAt ψ d s ∧ d ≤ 0 := fun s hs ↦ by
      obtain ⟨d, hd, hdM⟩ := h2 s ⟨hs.1, hs.2.trans ht.2⟩
      exact ⟨d - M, hd.sub (by simpa using (hasDerivAt_id s).const_mul M), by linarith⟩
    have hanti : AntitoneOn ψ (Icc 0 t) := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      ((hcont.mono (Icc_subset_Icc_right ht.2)).sub (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ (hψ s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        obtain ⟨d, hd, hd0⟩ := hψ s (interior_subset hs); rwa [hd.deriv])
    have hle := hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    dsimp only [ψ] at hle; linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ h1 t (uIcc_of_le (zero_le_one' ℝ) ▸ ht))
    (hcont.intervalIntegrable_of_Icc (zero_le_one' ℝ))
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (zero_le_one' ℝ)
    (hcont.intervalIntegrable_of_Icc (zero_le_one' ℝ))
    (Continuous.intervalIntegrable (by fun_prop) 0 1) hslope
  have hrhs : ∫ t in (0 : ℝ)..1, (φ' 0 + M * t) = φ' 0 + M / 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num; ring
  linarith

private lemma homogeneous_two_quad_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → ℝ} {κ p : ℝ} (hp : 2 ≤ p) (hκ : 1 ≤ κ) (hΦ_c1 : ContDiff ℝ 1 Φ)
    (hΦ_nn : ∀ z, 0 ≤ Φ z) (hΦ_smul : ∀ (a : ℝ) (z : E), Φ (a • z) = a ^ 2 * Φ z)
    (x h : E) (hseg : (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ≠ 0) →
      ∃ g g' g'' : ℝ → ℝ, (∀ t, Φ (x + t • h) = (g t) ^ (2 / p)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, 0 < g t) ∧ (∀ t, HasDerivAt g (g' t) t) ∧
        (∀ t, HasDerivAt g' (g'' t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (2 / p) * (g t) ^ (2 / p - 1) * g'' t ≤ 2 * κ * Φ h)) :
    Φ (x + h) ≤ Φ x + fderiv ℝ Φ x h + κ * Φ h := by
  have hp0 : 0 < p := by linarith
  have hΦ_diff : ∀ z, DifferentiableAt ℝ Φ z := fun z ↦ (hΦ_c1.differentiable one_ne_zero) z
  by_cases hzero : ∃ t ∈ Icc (0 : ℝ) 1, x + t • h = 0
  · obtain ⟨t, ht, hxt⟩ := hzero
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp only [zero_smul, add_zero] at hxt; subst hxt
      have hfd0 : fderiv ℝ Φ 0 h = 0 := by
        have hl : HasDerivAt (fun s : ℝ ↦ s • h) h 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
        have h1 : HasDerivAt (fun s : ℝ ↦ Φ (s • h)) (fderiv ℝ Φ 0 h) 0 := by
          simpa [Function.comp_def] using
            (hΦ_diff 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (zero_smul ℝ h).symm
        rw [show (fun s : ℝ ↦ Φ (s • h)) = fun s ↦ s ^ 2 * Φ h from
          funext fun s ↦ hΦ_smul s h] at h1
        exact h1.unique (by simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (Φ h))
      have hΦ0 : Φ 0 = 0 := by simpa using hΦ_smul 0 0
      rw [zero_add, hfd0, hΦ0]; nlinarith [hΦ_nn h]
    · have hh_eq : h = (-t⁻¹) • x := by
        calc h = t⁻¹ • (t • h) := by rw [inv_smul_smul₀ ht_pos.ne']
          _ = t⁻¹ • (-x) := by rw [eq_neg_of_add_eq_zero_right hxt]
          _ = (-t⁻¹) • x := by rw [smul_neg, neg_smul]
      set c : ℝ := -t⁻¹
      have heuler : fderiv ℝ Φ x x = 2 * Φ x := by
        have hl : HasDerivAt (fun s : ℝ ↦ s • x) x 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
        have h1 : HasDerivAt (fun s : ℝ ↦ Φ (s • x)) (fderiv ℝ Φ x x) 1 := by
          simpa [Function.comp_def] using
            (hΦ_diff x).hasFDerivAt.comp_hasDerivAt_of_eq 1 hl (one_smul ℝ x).symm
        rw [show (fun s : ℝ ↦ Φ (s • x)) = fun s ↦ s ^ 2 * Φ x from
          funext fun s ↦ hΦ_smul s x] at h1
        exact h1.unique (by simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (Φ x))
      rw [show x + h = (1 + c) • x by rw [hh_eq, add_smul, one_smul], hh_eq, map_smul,
        smul_eq_mul, heuler, hΦ_smul (1 + c) x, hΦ_smul c x]
      nlinarith [mul_nonneg (sq_nonneg c) (hΦ_nn x)]
  · push Not at hzero
    obtain ⟨g, g', g'', hφ_eq, hg_pos, hg_d1, hg_d2, hsecond⟩ := hseg hzero
    let φ : ℝ → ℝ := fun t ↦ Φ (x + t • h)
    let φ' : ℝ → ℝ := fun t ↦ (2 / p) * (g t) ^ (2 / p - 1) * g' t
    have hφ_d1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
      rw [show φ = fun s : ℝ ↦ (g s) ^ (2 / p) from funext hφ_eq]
      exact ((hg_d1 t).rpow_const (p := 2 / p) (Or.inl (hg_pos t ht).ne')).congr_deriv
        (by dsimp [φ']; ring)
    have hφ_d2 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, HasDerivAt φ' d t ∧ d ≤ 2 * κ * Φ h := fun t ht ↦ by
      have hgt := hg_pos t ht
      have hd_prod := (((hg_d1 t).rpow_const (p := 2 / p - 1) (Or.inl hgt.ne')).const_mul
        (2 / p)).mul (hg_d2 t)
      refine ⟨_, hd_prod, ?_⟩
      have h2p : 2 / p - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hp0]; exact hp
      have hnonpos : (2 / p) * (g' t * (2 / p - 1) * (g t) ^ (2 / p - 1 - 1)) * g' t ≤ 0 := by
        rw [show (2 / p) * (g' t * (2 / p - 1) * (g t) ^ (2 / p - 1 - 1)) * g' t =
            (2 / p) * (2 / p - 1) * (g t) ^ (2 / p - 1 - 1) * (g' t) ^ 2 by ring]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2p)
            (Real.rpow_nonneg hgt.le _)) (sq_nonneg _)
      linarith [hsecond t ht]
    have hφ'_cont : ContinuousOn φ' (Icc 0 1) := fun t ht ↦
      (hφ_d2 t ht).choose_spec.1.continuousAt.continuousWithinAt
    have hquad := quad_le_of_second_deriv_le hφ_d1 hφ_d2 hφ'_cont
    have hline0 : HasDerivAt (fun s : ℝ ↦ x + s • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
    have hφ'0 : φ' 0 = fderiv ℝ Φ x h :=
      (hφ_d1 0 ⟨le_rfl, zero_le_one⟩).unique
        (by simpa [φ, Function.comp_def] using
          (hΦ_diff x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline0 (by simp))
    simp only [φ, one_smul, zero_smul, add_zero, hφ'0] at hquad
    linarith

private lemma hasDerivAt_abs_rpow_first {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * |t| ^ (p - 2) * t) t := by
  rcases hp.eq_or_lt with rfl | hp_gt
  · rw [show (fun s : ℝ ↦ |s| ^ (2 : ℝ)) = fun s : ℝ ↦ s ^ 2 by ext s; rw [Real.rpow_two, sq_abs]]
    simpa [sub_self, Real.rpow_zero] using hasDerivAt_pow 2 t
  · have hne : ∀ y ≠ 0, HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * |y| ^ (p - 2) * y) y := fun y hy ↦ by
      rcases lt_or_gt_of_ne hy with h | h
      · exact ((hasDerivAt_abs_neg h).rpow_const (Or.inl (abs_ne_zero.mpr hy))).congr_deriv (by
          rw [abs_of_neg h, show (-y) ^ (p - 1) = (-y) * (-y) ^ (p - 2) by
            rw [← Real.rpow_one_add' (by linarith) (by linarith)]; congr 1; ring]; ring)
      · exact ((hasDerivAt_abs_pos h).rpow_const (Or.inl (abs_ne_zero.mpr hy))).congr_deriv (by
          rw [abs_of_pos h, show y ^ (p - 1) = y * y ^ (p - 2) by
            rw [← Real.rpow_one_add' h.le (by linarith)]; congr 1; ring]; ring)
    have hc : Continuous (fun y : ℝ ↦ p * |y| ^ (p - 2) * y) :=
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))).mul
        continuous_id
    exact hasDerivAt_of_hasDerivAt_of_ne' hne
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt hc.continuousAt t

private lemma hasDerivAt_abs_rpow_second {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ p * |s| ^ (p - 2) * s) (p * (p - 1) * |t| ^ (p - 2)) t := by
  rcases hp.eq_or_lt with rfl | hp_gt
  · simp only [sub_self, Real.rpow_zero, mul_one]
    exact ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by norm_num)
  · have hne : ∀ y ≠ 0,
        HasDerivAt (fun s : ℝ ↦ p * |s| ^ (p - 2) * s) (p * (p - 1) * |y| ^ (p - 2)) y :=
      fun y hy ↦ by
        rcases lt_or_gt_of_ne hy with h | h
        · exact ((((hasDerivAt_abs_neg h).rpow_const (p := p - 2)
            (Or.inl (abs_ne_zero.mpr hy))).const_mul p).mul (hasDerivAt_id y)).congr_deriv (by
              rw [id_eq, abs_of_neg h,
                show p * (-1 * (p - 2) * (-y) ^ (p - 2 - 1)) * y + p * (-y) ^ (p - 2) * 1 =
                  p * (p - 2) * ((-y) * (-y) ^ (p - 2 - 1)) + p * (-y) ^ (p - 2) by ring,
                ← Real.rpow_one_add' (by linarith) (by linarith),
                show 1 + (p - 2 - 1) = p - 2 by ring]; ring)
        · exact ((((hasDerivAt_abs_pos h).rpow_const (p := p - 2)
            (Or.inl (abs_ne_zero.mpr hy))).const_mul p).mul (hasDerivAt_id y)).congr_deriv (by
              rw [id_eq, abs_of_pos h,
                show p * (1 * (p - 2) * y ^ (p - 2 - 1)) * y + p * y ^ (p - 2) * 1 =
                  p * (p - 2) * (y * y ^ (p - 2 - 1)) + p * y ^ (p - 2) by ring,
                ← Real.rpow_one_add' h.le (by linarith),
                show 1 + (p - 2 - 1) = p - 2 by ring]; ring)
    have hc1 : Continuous (fun y : ℝ ↦ p * |y| ^ (p - 2) * y) :=
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))).mul
        continuous_id
    have hc2 : Continuous (fun y : ℝ ↦ p * (p - 1) * |y| ^ (p - 2)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    exact hasDerivAt_of_hasDerivAt_of_ne' hne hc1.continuousAt hc2.continuousAt t

private lemma deriv_abs_rpow {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    deriv (fun s : ℝ ↦ |s| ^ p) t = p * |t| ^ (p - 2) * t :=
  (hasDerivAt_abs_rpow_first hp t).deriv

private lemma deriv_deriv_abs_rpow {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ |s| ^ p)) t = p * (p - 1) * |t| ^ (p - 2) := by
  rw [funext (deriv_abs_rpow hp)]; exact (hasDerivAt_abs_rpow_second hp t).deriv

/-! ### Section 1: Vector $\ell_p$ and $\ell_\infty$ Norms and $(p - 1)$-Smoothness -/

namespace PaperLib.NormedSpace

noncomputable section

section LpVector

variable {ι : Type*} [Fintype ι]

/-- The vector $\ell_p$ seminorm (`1 ≤ p`) on `EuclideanSpace ℝ ι`:
`lpSeminorm p hp x = (∑ i : ι, |x.ofLp i| ^ p) ^ (1 / p)`. -/
def lpSeminorm (p : ℝ) (hp : 1 ≤ p) : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  Seminorm.of (fun x ↦ (∑ i : ι, |x.ofLp i| ^ p) ^ (1 / p))
    (fun x y ↦ by
      simpa only [WithLp.ofLp_add, Pi.add_apply] using Real.Lp_add_le Finset.univ x.ofLp y.ofLp hp)
    (fun c x ↦ by
      have hp0 : 0 < p := zero_lt_one.trans_le hp
      have hsum_nn : 0 ≤ ∑ i : ι, |x.ofLp i| ^ p :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
      calc (∑ i : ι, |(c • x).ofLp i| ^ p) ^ (1 / p)
          = (|c| ^ p * ∑ i : ι, |x.ofLp i| ^ p) ^ (1 / p) := by
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
              exact Real.mul_rpow (abs_nonneg c) (abs_nonneg _)
        _ = (|c| ^ p) ^ (1 / p) * (∑ i : ι, |x.ofLp i| ^ p) ^ (1 / p) :=
              Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) hsum_nn
        _ = ‖c‖ * (∑ i : ι, |x.ofLp i| ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp0.ne', Real.rpow_one,
                Real.norm_eq_abs])

@[simp, grind =]
theorem lpSeminorm_apply (p : ℝ) (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) :
    lpSeminorm p hp x = (∑ i : ι, |x.ofLp i| ^ p) ^ (1 / p) := by
  rw [lpSeminorm]; rfl

/-- `lpSeminorm p hp` is definite: `lpSeminorm p hp x = 0` if and only if `x = 0`. -/
theorem lpSeminorm_eq_zero_iff (p : ℝ) (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) :
    lpSeminorm p hp x = 0 ↔ x = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero _⟩
  rw [lpSeminorm_apply] at h
  have hsum_nn : 0 ≤ ∑ i : ι, |x.ofLp i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hsum0 := (Real.rpow_eq_zero hsum_nn (one_div_pos.mpr hp0).ne').mp h
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    Real.rpow_nonneg (abs_nonneg (x.ofLp j)) p).mp hsum0 i (Finset.mem_univ i)
  exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp hi)

/-- At `p = 2`, `lpSeminorm` coincides with the standard Euclidean norm. -/
theorem lpSeminorm_two (x : EuclideanSpace ℝ ι) :
    lpSeminorm 2 (by norm_num) x = ‖x‖ := by
  rw [lpSeminorm_apply, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.rpow_two, Real.norm_eq_abs]

/-- `PaperLib.NormedSpace.lpSeminorm` is an absolute norm: it depends only on `|x.ofLp i|`. -/
theorem lpSeminorm_abs (p : ℝ) (hp : 1 ≤ p) {x y : EuclideanSpace ℝ ι}
    (h : ∀ i, |x.ofLp i| = |y.ofLp i|) :
    lpSeminorm p hp x = lpSeminorm p hp y := by
  simp only [lpSeminorm_apply, h]

/-- The $\ell_\infty$ seminorm on `EuclideanSpace ℝ ι`:
`lInfSeminorm x = ((Finset.univ.sup fun i ↦ ‖x.ofLp i‖₊ : ℝ≥0) : ℝ)`. -/
def lInfSeminorm : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  Seminorm.ofSMulLE (fun x ↦ ((Finset.univ.sup fun i : ι ↦ ‖x.ofLp i‖₊ : ℝ≥0) : ℝ)) (by simp)
    (fun x y ↦ by
      rw [← NNReal.coe_add, NNReal.coe_le_coe]
      refine Finset.sup_le fun i _ ↦ (nnNorm_add_le (x.ofLp i) (y.ofLp i)).trans
        (add_le_add (Finset.le_sup (f := fun j : ι ↦ ‖x.ofLp j‖₊) (Finset.mem_univ i))
          (Finset.le_sup (f := fun j : ι ↦ ‖y.ofLp j‖₊) (Finset.mem_univ i))))
    (fun c x ↦ by
      rw [← coe_nnNorm, ← NNReal.coe_mul, NNReal.coe_le_coe]
      refine Finset.sup_le fun i _ ↦ ?_
      rw [WithLp.ofLp_smul, Pi.smul_apply, nnNorm_smul]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup (f := fun j : ι ↦ ‖x.ofLp j‖₊) (Finset.mem_univ i)) (by positivity))

@[simp, grind =]
theorem lInfSeminorm_apply (x : EuclideanSpace ℝ ι) :
    lInfSeminorm x = ((Finset.univ.sup fun i : ι ↦ ‖x.ofLp i‖₊ : ℝ≥0) : ℝ) := by
  rw [lInfSeminorm]; rfl

/-- Every coordinate modulus `|x.ofLp i|` is at most `lInfSeminorm x`. -/
theorem abs_ofLp_le_lInfSeminorm (x : EuclideanSpace ℝ ι) (i : ι) :
    |x.ofLp i| ≤ lInfSeminorm x := by
  rw [lInfSeminorm_apply, ← Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun j : ι ↦ ‖x.ofLp j‖₊) (Finset.mem_univ i)

/-- Lower sandwich bound: `lInfSeminorm x ≤ lpSeminorm p hp x` for `1 ≤ p`. -/
theorem lInfSeminorm_le_lpSeminorm (p : ℝ) (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) :
    lInfSeminorm x ≤ lpSeminorm p hp x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hle : ∀ i : ι, |x.ofLp i| ≤ lpSeminorm p hp x := fun i ↦ by
    have h1 := Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x.ofLp j)) p)
      (Finset.mem_univ i)
    calc |x.ofLp i| = (|x.ofLp i| ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (∑ j : ι, |x.ofLp j| ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) h1 (one_div_pos.mpr hp0).le
  rw [lInfSeminorm_apply]
  have hnn : 0 ≤ lpSeminorm p hp x := apply_nonneg _ _
  rw [← Real.coe_toNNReal (lpSeminorm p hp x) hnn, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnn, coe_nnNorm, Real.norm_eq_abs]; exact hle i

/-- Upper sandwich bound: `lpSeminorm p hp x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * lInfSeminorm x`. -/
theorem lpSeminorm_le_card_rpow_mul_lInfSeminorm (p : ℝ) (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) :
    lpSeminorm p hp x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * lInfSeminorm x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsum : ∑ i : ι, |x.ofLp i| ^ p ≤ (Fintype.card ι : ℝ) * lInfSeminorm x ^ p :=
    (Finset.sum_le_sum fun i _ ↦
      Real.rpow_le_rpow (abs_nonneg _) (abs_ofLp_le_lInfSeminorm x i) hp0.le).trans_eq (by simp)
  rw [lpSeminorm_apply]
  calc (∑ i : ι, |x.ofLp i| ^ p) ^ (1 / p)
      ≤ ((Fintype.card ι : ℝ) * lInfSeminorm x ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
          hsum (one_div_pos.mpr hp0).le
    _ = (Fintype.card ι : ℝ) ^ (1 / p) * lInfSeminorm x := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (apply_nonneg _ _) p),
          ← Real.rpow_mul (apply_nonneg _ _), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- For `2 ≤ p`, the scalar function `t ↦ |t| ^ p` is `C²` on `ℝ`. -/
theorem contDiff_two_abs_rpow {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ 2 (fun t : ℝ ↦ |t| ^ p) := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_abs_rpow_first hp t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [funext (deriv_abs_rpow hp), contDiff_one_iff_deriv,
    funext fun t ↦ (hasDerivAt_abs_rpow_second hp t).deriv]
  exact ⟨fun t ↦ (hasDerivAt_abs_rpow_second hp t).differentiableAt,
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))⟩

private lemma lpSeminorm_sq_eq_sum_rpow {p : ℝ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) :
    (lpSeminorm p hp x) ^ 2 = (∑ i : ι, |x.ofLp i| ^ p) ^ (2 / p) := by
  rw [lpSeminorm_apply, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
  congr 1; push_cast; ring

/-- For `2 ≤ p`, the squared $\ell_p$ norm `x ↦ (lpSeminorm p _ x) ^ 2` is `C¹` on
`EuclideanSpace ℝ ι`. -/
theorem contDiff_one_lpSeminorm_sq {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ ι ↦ (lpSeminorm p (by linarith) x) ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hc_on : ContDiffOn ℝ 1
      (fun x : EuclideanSpace ℝ ι ↦ (lpSeminorm p (by linarith) x) ^ 2) {0}ᶜ := by
    rw [funext fun x ↦ lpSeminorm_sq_eq_sum_rpow (by linarith) x]
    have hg : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, |x.ofLp i| ^ p) :=
      ContDiff.sum fun i _ ↦
        ((contDiff_two_abs_rpow hp).of_le (by norm_num)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine hg.contDiffOn.rpow_const_of_ne fun x hx hsum0 ↦ hx ?_
    refine (lpSeminorm_eq_zero_iff p (by linarith) x).mp ?_
    rw [lpSeminorm_apply, hsum0, Real.zero_rpow (one_div_pos.mpr hp0).ne']
  have h0 : (lpSeminorm p (by linarith) (0 : EuclideanSpace ℝ ι)) ^ 2 = 0 := by
    rw [map_zero, zero_pow two_ne_zero]
  refine TauCeti.contDiff_of_homogeneous (k := 1) (p := 2) hc_on h0 (fun t ht x ↦ ?_) (by norm_num)
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht, mul_pow, smul_eq_mul, Real.rpow_two]

private lemma lp_sum_abs_rpow_mul_sq_le {p : ℝ} (hp : 2 ≤ p) (y h : EuclideanSpace ℝ ι) :
    (∑ i : ι, |y.ofLp i| ^ p) ^ (2 / p - 1) * (∑ i : ι, |y.ofLp i| ^ (p - 2) * (h.ofLp i) ^ 2) ≤
      (lpSeminorm p (by linarith) h) ^ 2 := by
  rcases hp.eq_or_lt with rfl | hp_gt
  · rw [div_self (two_ne_zero' ℝ), sub_self, Real.rpow_zero, one_mul, lpSeminorm_two,
      EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum fun i _ ↦ by rw [sub_self, Real.rpow_zero, one_mul]
  · have hhp : (p / (p - 2)).HolderConjugate (p / 2) :=
      ⟨by field_simp [show p ≠ 0 by linarith, show p - 2 ≠ 0 by linarith]; ring,
        by positivity, by positivity⟩
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hhp
      (f := fun i : ι ↦ |y.ofLp i| ^ (p - 2)) (g := fun i : ι ↦ (h.ofLp i) ^ 2)
      (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun i _ ↦ sq_nonneg _)
    have h1 : (∑ i : ι, (|y.ofLp i| ^ (p - 2)) ^ (p / (p - 2))) ^ (1 / (p / (p - 2))) =
        (∑ i : ι, |y.ofLp i| ^ p) ^ ((p - 2) / p) := by
      rw [one_div_div]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ p (by linarith)]
    have h2 : (∑ i : ι, ((h.ofLp i) ^ 2) ^ (p / 2)) ^ (1 / (p / 2)) =
        (lpSeminorm p (by linarith) h) ^ 2 := by
      rw [one_div_div, lpSeminorm_sq_eq_sum_rpow (by linarith)]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sq_abs (h.ofLp i), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    rw [h1, h2] at hholder
    have hsy_nn : 0 ≤ ∑ i : ι, |y.ofLp i| ^ p :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hprod_le : (∑ i : ι, |y.ofLp i| ^ p) ^ (2 / p - 1) *
        (∑ i : ι, |y.ofLp i| ^ p) ^ ((p - 2) / p) ≤ 1 := by
      rcases eq_or_lt_of_le hsy_nn with h0 | hpos
      · rw [← h0, Real.zero_rpow (show (p - 2) / p ≠ 0 by positivity), mul_zero]; exact zero_le_one
      · rw [← Real.rpow_add hpos,
          show 2 / p - 1 + (p - 2) / p = 0 by field_simp [show p ≠ 0 by linarith]; ring,
          Real.rpow_zero]
    calc (∑ i : ι, |y.ofLp i| ^ p) ^ (2 / p - 1) *
            (∑ i : ι, |y.ofLp i| ^ (p - 2) * (h.ofLp i) ^ 2)
        ≤ (∑ i : ι, |y.ofLp i| ^ p) ^ (2 / p - 1) *
            ((∑ i : ι, |y.ofLp i| ^ p) ^ ((p - 2) / p) * (lpSeminorm p (by linarith) h) ^ 2) :=
          mul_le_mul_of_nonneg_left hholder (Real.rpow_nonneg hsy_nn _)
      _ = ((∑ i : ι, |y.ofLp i| ^ p) ^ (2 / p - 1) *
            (∑ i : ι, |y.ofLp i| ^ p) ^ ((p - 2) / p)) * (lpSeminorm p (by linarith) h) ^ 2 := by
          ring
      _ ≤ 1 * (lpSeminorm p (by linarith) h) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
      _ = (lpSeminorm p (by linarith) h) ^ 2 := one_mul _

/-- **$(p - 1)$-smoothness of the vector $\ell_p$ norm ($2 \le p < \infty$)** (Juditsky–Nemirovski):
for all `x, h : EuclideanSpace ℝ ι`,
`‖x + h‖_p² ≤ ‖x‖_p² + ⟪∇ (‖·‖_p²)(x), h⟫ + (p - 1) ‖h‖_p²`. -/
theorem lpSeminorm_sq_add_le {p : ℝ} (hp : 2 ≤ p) (x h : EuclideanSpace ℝ ι) :
    (lpSeminorm p (by linarith) (x + h)) ^ 2 ≤
      (lpSeminorm p (by linarith) x) ^ 2 +
        ⟪gradient (fun z : EuclideanSpace ℝ ι ↦ (lpSeminorm p (by linarith) z) ^ 2) x, h⟫_ℝ +
        (p - 1) * (lpSeminorm p (by linarith) h) ^ 2 := by
  rw [inner_gradient_left]
  refine homogeneous_two_quad_add_le hp (by linarith) (contDiff_one_lpSeminorm_sq hp)
    (fun _ ↦ sq_nonneg _)
    (fun a z ↦ by simp only [map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs]) x h fun hne ↦ ?_
  have hcoord_d (i : ι) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (x + s • h).ofLp i) (h.ofLp i) t := by
    rw [show (fun s : ℝ ↦ (x + s • h).ofLp i) = fun s ↦ x.ofLp i + s * h.ofLp i by
      ext s; simp [smul_eq_mul]]
    simpa using ((hasDerivAt_id t).mul_const (h.ofLp i)).const_add (x.ofLp i)
  refine ⟨fun t ↦ ∑ i : ι, |(x + t • h).ofLp i| ^ p,
    fun t ↦ ∑ i : ι, p * |(x + t • h).ofLp i| ^ (p - 2) * (x + t • h).ofLp i * h.ofLp i,
    fun t ↦ ∑ i : ι, p * (p - 1) * |(x + t • h).ofLp i| ^ (p - 2) * (h.ofLp i) ^ 2,
    fun t ↦ lpSeminorm_sq_eq_sum_rpow (by linarith) _, fun t ht ↦ ?_,
    fun t ↦ HasDerivAt.fun_sum fun i _ ↦ ?_,
    fun t ↦ HasDerivAt.fun_sum fun i _ ↦ ?_, fun t _ ↦ ?_⟩
  · refine (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p).lt_of_ne' fun h0 ↦
      hne t ht ((lpSeminorm_eq_zero_iff p (by linarith) _).mp ?_)
    rw [lpSeminorm_apply, h0, Real.zero_rpow (one_div_pos.mpr (by linarith)).ne']
  · exact (hasDerivAt_abs_rpow_first hp ((x + t • h).ofLp i)).comp t (hcoord_d i t)
  · have hc := ((hasDerivAt_abs_rpow_second hp ((x + t • h).ofLp i)).comp t
      (hcoord_d i t)).mul_const (h.ofLp i)
    exact hc.congr_deriv (by ring)
  · dsimp only
    rw [show (∑ i : ι, p * (p - 1) * |(x + t • h).ofLp i| ^ (p - 2) * (h.ofLp i) ^ 2) =
        p * (p - 1) * ∑ i : ι, |(x + t • h).ofLp i| ^ (p - 2) * (h.ofLp i) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show (2 / p) * (∑ i : ι, |(x + t • h).ofLp i| ^ p) ^ (2 / p - 1) *
          (p * (p - 1) * ∑ i : ι, |(x + t • h).ofLp i| ^ (p - 2) * (h.ofLp i) ^ 2) =
        2 * (p - 1) * ((∑ i : ι, |(x + t • h).ofLp i| ^ p) ^ (2 / p - 1) *
          ∑ i : ι, |(x + t • h).ofLp i| ^ (p - 2) * (h.ofLp i) ^ 2) by
        field_simp [show p ≠ 0 by linarith]]
    exact mul_le_mul_of_nonneg_left (lp_sum_abs_rpow_mul_sq_le hp (x + t • h) h) (by linarith)

end LpVector

end

end PaperLib.NormedSpace

/-! ### Section 2: Divided-Difference Bound and Matrix Schatten-$p$ Smoothness -/

namespace PaperLib.Matrix

open _root_.Matrix

noncomputable section

section DividedDiffBound

private lemma dslope_deriv_abs_rpow_nonneg_lt {p a b : ℝ} (hp : 2 ≤ p) (hb : 0 ≤ b) (hba : b < a) :
    dslope (deriv (fun t : ℝ ↦ |t| ^ p)) a b ≤
      (p * max 2 (p - 1) / 2) * (|a| ^ (p - 2) + |b| ^ (p - 2)) := by
  have ha : 0 < a := hb.trans_lt hba
  have hsub : 0 < a - b := sub_pos.mpr hba
  have hd_eq (t : ℝ) (ht : 0 ≤ t) : deriv (fun s : ℝ ↦ |s| ^ p) t = p * t ^ (p - 1) := by
    rw [deriv_abs_rpow hp t, abs_of_nonneg ht, mul_assoc,
      ← Real.rpow_add_one' ht (by linarith), show p - 2 + 1 = p - 1 by ring]
  rw [dslope_of_ne _ hba.ne, slope_def_field, hd_eq b hb, hd_eq a ha.le, abs_of_pos ha,
    abs_of_nonneg hb, show (p * b ^ (p - 1) - p * a ^ (p - 1)) / (b - a) =
      p * (a ^ (p - 1) - b ^ (p - 1)) / (a - b) by
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hba.ne
    field_simp [hba_ne, hsub.ne']; ring]
  have hsum_nn : 0 ≤ a ^ (p - 2) + b ^ (p - 2) :=
    add_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb _)
  rcases le_total p 3 with hp3 | hp3
  · have hnum : a ^ (p - 1) - b ^ (p - 1) ≤ (a ^ (p - 2) + b ^ (p - 2)) * (a - b) := by
      rw [show a ^ (p - 1) = a ^ (p - 2) * a by
            rw [← Real.rpow_add_one' ha.le (by linarith)]; congr 1; ring,
          show b ^ (p - 1) = b ^ (p - 2) * b by
            rw [← Real.rpow_add_one' hb (by linarith)]; congr 1; ring]
      have hcross : a ^ (p - 2) * b ≤ a * b ^ (p - 2) := by
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · rw [mul_zero]; exact mul_nonneg ha.le (Real.zero_rpow_nonneg _)
        · have hmul := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hb_pos hba.le (show p - 3 ≤ 0 by linarith))
            (mul_nonneg ha.le hb_pos.le)
          have ha2 : a ^ (p - 3) * (a * b) = a ^ (p - 2) * b := by
            rw [← mul_assoc, ← Real.rpow_add_one ha.ne', show p - 3 + 1 = p - 2 by ring]
          have hb2 : b ^ (p - 3) * (a * b) = a * b ^ (p - 2) := by
            rw [mul_left_comm, ← Real.rpow_add_one hb_pos.ne', show p - 3 + 1 = p - 2 by ring]
          linarith
      nlinarith
    have hdiv : p * (a ^ (p - 1) - b ^ (p - 1)) / (a - b) ≤ p * (a ^ (p - 2) + b ^ (p - 2)) := by
      rw [div_le_iff₀ hsub]
      calc p * (a ^ (p - 1) - b ^ (p - 1)) ≤ p * ((a ^ (p - 2) + b ^ (p - 2)) * (a - b)) :=
            mul_le_mul_of_nonneg_left hnum (by linarith)
        _ = p * (a ^ (p - 2) + b ^ (p - 2)) * (a - b) := by ring
    have hp_le : p ≤ p * max 2 (p - 1) / 2 := by
      linarith [mul_le_mul_of_nonneg_left (le_max_left 2 (p - 1)) (show (0 : ℝ) ≤ p by linarith)]
    exact hdiv.trans (mul_le_mul_of_nonneg_right hp_le hsum_nn)
  · have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (p - 2)) := convexOn_rpow (by linarith)
    have hcont : ContinuousOn (fun s : ℝ ↦ p * (p - 1) * ((1 - s) * b + s * a) ^ (p - 2))
        (Icc 0 1) :=
      continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).rpow_const
        fun _ _ ↦ Or.inr (by linarith))
    have hftc : ∫ s in (0 : ℝ)..1, p * (p - 1) * ((1 - s) * b + s * a) ^ (p - 2) =
        p * (a ^ (p - 1) - b ^ (p - 1)) / (a - b) := by
      have hd (s : ℝ) (_hs : s ∈ uIcc (0 : ℝ) 1) :
          HasDerivAt (fun u : ℝ ↦ p * ((1 - u) * b + u * a) ^ (p - 1) / (a - b))
            (p * (p - 1) * ((1 - s) * b + s * a) ^ (p - 2)) s := by
        have hlin : HasDerivAt (fun u : ℝ ↦ (1 - u) * b + u * a) (a - b) s := by
          rw [show (fun u : ℝ ↦ (1 - u) * b + u * a) = fun u ↦ b + u * (a - b) by ext u; ring]
          simpa using ((hasDerivAt_id s).mul_const (a - b)).const_add b
        exact (((hlin.rpow_const (p := p - 1) (Or.inr (by linarith))).const_mul p).div_const
          (a - b)).congr_deriv (by rw [show p - 1 - 1 = p - 2 by ring]; field_simp [hsub.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.intervalIntegrable_of_Icc zero_le_one)]
      simp only [sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero]; ring
    have hcoeff_nn : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (by linarith)
    have hbound := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (hcont.intervalIntegrable_of_Icc zero_le_one)
      (Continuous.intervalIntegrable
        (u := fun s : ℝ ↦ p * (p - 1) * ((1 - s) * b ^ (p - 2) + s * a ^ (p - 2)))
        (by fun_prop) 0 1) fun s hs ↦ by
        have hj : ((1 - s) * b + s * a) ^ (p - 2) ≤ (1 - s) * b ^ (p - 2) + s * a ^ (p - 2) := by
          simpa only [smul_eq_mul] using
            hconv.2 hb ha.le (sub_nonneg.mpr hs.2) hs.1 (by ring)
        exact mul_le_mul_of_nonneg_left hj hcoeff_nn
    have hrhs : ∫ s in (0 : ℝ)..1, p * (p - 1) * ((1 - s) * b ^ (p - 2) + s * a ^ (p - 2)) =
        (p * (p - 1) / 2) * (a ^ (p - 2) + b ^ (p - 2)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const, integral_id]
      norm_num; ring
    rw [hftc, hrhs] at hbound
    refine hbound.trans (mul_le_mul_of_nonneg_right ?_ hsum_nn)
    linarith [mul_le_mul_of_nonneg_left (le_max_right 2 (p - 1)) (show (0 : ℝ) ≤ p by linarith)]

/-- **Divided-difference inequality for $t \mapsto |t|^p$ ($p \ge 2$)**:
for all $a, b \in \mathbb{R}$,
`dslope (deriv (fun t ↦ |t| ^ p)) a b ≤ (p * max 2 (p - 1) / 2) * (|a| ^ (p - 2) + |b| ^ (p - 2))`.
-/
theorem dslope_deriv_abs_rpow_le {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    dslope (deriv (fun t : ℝ ↦ |t| ^ p)) a b ≤
      (p * max 2 (p - 1) / 2) * (|a| ^ (p - 2) + |b| ^ (p - 2)) := by
  have hdiag : ∀ x : ℝ, dslope (deriv (fun t : ℝ ↦ |t| ^ p)) x x ≤
      (p * max 2 (p - 1) / 2) * (|x| ^ (p - 2) + |x| ^ (p - 2)) := fun x ↦ by
    rw [dslope_same, deriv_deriv_abs_rpow hp,
      show (p * max 2 (p - 1) / 2) * (|x| ^ (p - 2) + |x| ^ (p - 2)) =
        p * max 2 (p - 1) * |x| ^ (p - 2) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right 2 (p - 1)) (by linarith))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hsymm : ∀ u v : ℝ,
      dslope (deriv (fun t : ℝ ↦ |t| ^ p)) u v = dslope (deriv (fun t : ℝ ↦ |t| ^ p)) v u :=
    fun u v ↦ by
      rcases eq_or_ne v u with rfl | hne
      · rfl
      · rw [dslope_of_ne _ hne, dslope_of_ne _ hne.symm, slope_comm]
  have heven : ∀ u v : ℝ, dslope (deriv (fun t : ℝ ↦ |t| ^ p)) (-u) (-v) =
      dslope (deriv (fun t : ℝ ↦ |t| ^ p)) u v := fun u v ↦ by
    rcases eq_or_ne v u with rfl | hne
    · rw [dslope_same, dslope_same, deriv_deriv_abs_rpow hp, deriv_deriv_abs_rpow hp, abs_neg]
    · have hneg_ne : -v ≠ -u := fun h ↦ hne (neg_inj.mp h)
      have hne' : v - u ≠ 0 := sub_ne_zero.mpr hne
      have hne'' : -v - -u ≠ 0 := sub_ne_zero.mpr hneg_ne
      rw [dslope_of_ne _ hneg_ne, dslope_of_ne _ hne, slope_def_field, slope_def_field,
        deriv_abs_rpow hp (-v), deriv_abs_rpow hp (-u), deriv_abs_rpow hp v, deriv_abs_rpow hp u,
        abs_neg, abs_neg, div_eq_div_iff hne'' hne']
      ring
  have hmain : ∀ u v : ℝ, 0 < u → |v| ≤ u → dslope (deriv (fun t : ℝ ↦ |t| ^ p)) u v ≤
      (p * max 2 (p - 1) / 2) * (|u| ^ (p - 2) + |v| ^ (p - 2)) := fun u v hu hvu ↦ by
    rcases lt_or_ge v 0 with hv_neg | hv_nn
    · set c : ℝ := -v
      have hc : 0 < c := neg_pos.mpr hv_neg
      have hne : v ≠ u := by linarith
      rw [dslope_of_ne _ hne, slope_def_field, deriv_abs_rpow hp v, deriv_abs_rpow hp u,
        abs_of_neg hv_neg, abs_of_pos hu]
      have hu1 : u ^ (p - 2) * u = u ^ (p - 1) := by
        rw [← Real.rpow_add_one hu.ne']; congr 1; ring
      have hc1 : c ^ (p - 2) * c = c ^ (p - 1) := by
        rw [← Real.rpow_add_one hc.ne']; congr 1; ring
      rw [show (p * c ^ (p - 2) * v - p * u ^ (p - 2) * u) / (v - u) =
          p * (u ^ (p - 1) + c ^ (p - 1)) / (u + c) by
        rw [div_eq_div_iff (sub_ne_zero.mpr hne) (by linarith), show v = -c by dsimp [c]; ring,
          mul_assoc p (u ^ (p - 2)), hu1,
          show p * c ^ (p - 2) * -c = -(p * (c ^ (p - 2) * c)) by ring, hc1]; ring]
      have hcross : u ^ (p - 1) + c ^ (p - 1) ≤ (u ^ (p - 2) + c ^ (p - 2)) * (u + c) := by
        rw [← hu1, ← hc1]
        nlinarith [mul_nonneg (Real.rpow_nonneg hu.le (p - 2)) hc.le,
          mul_nonneg (Real.rpow_nonneg hc.le (p - 2)) hu.le]
      have hsum_nn : 0 ≤ u ^ (p - 2) + c ^ (p - 2) :=
        add_nonneg (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hc.le _)
      have hdiv : p * (u ^ (p - 1) + c ^ (p - 1)) / (u + c) ≤ p * (u ^ (p - 2) + c ^ (p - 2)) := by
        rw [div_le_iff₀ (show 0 < u + c by linarith)]
        calc p * (u ^ (p - 1) + c ^ (p - 1)) ≤ p * ((u ^ (p - 2) + c ^ (p - 2)) * (u + c)) :=
              mul_le_mul_of_nonneg_left hcross (by linarith)
          _ = p * (u ^ (p - 2) + c ^ (p - 2)) * (u + c) := by ring
      have hp_le : p ≤ p * max 2 (p - 1) / 2 := by
        linarith [mul_le_mul_of_nonneg_left (le_max_left 2 (p - 1)) (show (0 : ℝ) ≤ p by linarith)]
      exact hdiv.trans (mul_le_mul_of_nonneg_right hp_le hsum_nn)
    · rcases eq_or_lt_of_le (abs_of_nonneg hv_nn ▸ hvu) with hveq | hlt
      · rw [hveq]; exact hdiag u
      · exact dslope_deriv_abs_rpow_nonneg_lt hp hv_nn hlt
  rcases eq_or_ne a b with rfl | hne
  · exact hdiag a
  · rcases le_total |b| |a| with hba | hab
    · have ha_ne : a ≠ 0 := by
        rintro rfl
        rw [abs_zero] at hba
        exact hne (abs_eq_zero.mp (le_antisymm hba (abs_nonneg b))).symm
      rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
      · rw [← heven a b, ← abs_neg a, ← abs_neg b]
        exact hmain (-a) (-b) (neg_pos.mpr ha_neg) (by simpa [abs_neg, abs_of_neg ha_neg] using hba)
      · exact hmain a b ha_pos (abs_of_pos ha_pos ▸ hba)
    · have hb_ne : b ≠ 0 := by
        rintro rfl
        rw [abs_zero] at hab
        exact hne (abs_eq_zero.mp (le_antisymm hab (abs_nonneg a)))
      rw [hsymm a b, add_comm (|a| ^ (p - 2))]
      rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
      · rw [← heven b a, ← abs_neg b, ← abs_neg a]
        exact hmain (-b) (-a) (neg_pos.mpr hb_neg) (by simpa [abs_neg, abs_of_neg hb_neg] using hab)
      · exact hmain b a hb_pos (abs_of_pos hb_pos ▸ hab)

end DividedDiffBound

/-! ### Schatten and Spectral Seminorms and Sandwich Bounds -/

section SchattenSeminorms

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The real matrix Schatten-$p$ norm (`1 ≤ p`) bundled as a `Seminorm ℝ (Matrix m n ℝ)`. -/
def realSchattenSeminorm (p : ℝ) (hp : 1 ≤ p) : Seminorm ℝ (Matrix m n ℝ) :=
  Seminorm.of (schattenNorm p) (schattenNorm_add_le hp) fun c X ↦
    schattenNorm_smul (zero_lt_one.trans_le hp) c X

@[simp, grind =]
theorem realSchattenSeminorm_apply (p : ℝ) (hp : 1 ≤ p) (X : Matrix m n ℝ) :
    realSchattenSeminorm p hp X = schattenNorm p X := by
  rw [realSchattenSeminorm]; rfl

theorem realSchattenSeminorm_eq_zero_iff (p : ℝ) (hp : 1 ≤ p) (X : Matrix m n ℝ) :
    realSchattenSeminorm p hp X = 0 ↔ X = 0 :=
  schattenNorm_eq_zero_iff (zero_lt_one.trans_le hp)

/-- The Euclidean operator (spectral) norm bundled as a `Seminorm ℝ (Matrix m n ℝ)`. -/
def l2OpSeminorm : Seminorm ℝ (Matrix m n ℝ) :=
  Seminorm.of (fun X : Matrix m n ℝ ↦ open scoped Matrix.Norms.L2Operator in ‖X‖)
    (fun X Y ↦ open scoped Matrix.Norms.L2Operator in norm_add_le X Y)
    (fun c X ↦ open scoped Matrix.Norms.L2Operator in norm_smul c X)

@[simp, grind =]
theorem l2OpSeminorm_apply (X : Matrix m n ℝ) :
    l2OpSeminorm X = open scoped Matrix.Norms.L2Operator in ‖X‖ := by
  rw [l2OpSeminorm]; rfl

theorem l2OpSeminorm_eq_zero_iff (X : Matrix m n ℝ) :
    l2OpSeminorm X = 0 ↔ X = 0 := by
  rw [l2OpSeminorm_apply]; open scoped Matrix.Norms.L2Operator in exact norm_eq_zero

/-- Lower spectral-norm sandwich: `l2OpSeminorm X ≤ schattenNorm p X` for `0 < p`. -/
theorem l2OpSeminorm_le_schattenNorm {p : ℝ} (hp : 0 < p) (X : Matrix m n ℝ) :
    l2OpSeminorm X ≤ schattenNorm p X :=
  l2_opNorm_le_schattenNorm hp X

/-- Sharp rectangular upper spectral-norm sandwich:
`schattenNorm p X ≤ (min (Fintype.card m) (Fintype.card n) : ℝ) ^ (1 / p) * l2OpSeminorm X`
for `0 < p`. -/
theorem schattenNorm_le_min_card_rpow_mul_l2OpSeminorm {p : ℝ} (hp : 0 < p)
    (X : Matrix m n ℝ) :
    schattenNorm p X ≤ (min (Fintype.card m) (Fintype.card n) : ℝ) ^ (1 / p) * l2OpSeminorm X := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [l2OpSeminorm_apply]
  rcases le_total (Fintype.card n) (Fintype.card m) with hnm | hmn
  · have hmin : min (Fintype.card m : ℝ) (Fintype.card n : ℝ) = (Fintype.card n : ℝ) :=
      min_eq_right (Nat.cast_le.mpr hnm)
    rw [hmin]
    exact schattenNorm_le_card_rpow_mul_l2_opNorm hp X
  · have hmin : min (Fintype.card m : ℝ) (Fintype.card n : ℝ) = (Fintype.card m : ℝ) :=
      min_eq_left (Nat.cast_le.mpr hmn)
    rw [hmin]
    calc schattenNorm p X = schattenNorm p Xᴴ := (schattenNorm_conjTranspose hp X).symm
      _ ≤ (Fintype.card m : ℝ) ^ (1 / p) * ‖Xᴴ‖ := schattenNorm_le_card_rpow_mul_l2_opNorm hp Xᴴ
      _ = (Fintype.card m : ℝ) ^ (1 / p) * ‖X‖ := by rw [l2_opNorm_conjTranspose]

/-- The Schatten-$p$ norm (`1 ≤ p`) on real symmetric matrices `selfAdjoint (Matrix n n ℝ)`. -/
def selfAdjointSchattenSeminorm (p : ℝ) (hp : 1 ≤ p) :
    Seminorm ℝ (selfAdjoint (Matrix n n ℝ)) :=
  (realSchattenSeminorm p hp).comp (selfAdjoint.submodule ℝ (Matrix n n ℝ)).subtype

@[simp, grind =]
theorem selfAdjointSchattenSeminorm_apply (p : ℝ) (hp : 1 ≤ p)
    (A : selfAdjoint (Matrix n n ℝ)) :
    selfAdjointSchattenSeminorm p hp A = schattenNorm p (A : Matrix n n ℝ) := by
  rw [selfAdjointSchattenSeminorm]; rfl

theorem selfAdjointSchattenSeminorm_eq_zero_iff (p : ℝ) (hp : 1 ≤ p)
    (A : selfAdjoint (Matrix n n ℝ)) :
    selfAdjointSchattenSeminorm p hp A = 0 ↔ A = 0 := by
  rw [selfAdjointSchattenSeminorm_apply, schattenNorm_eq_zero_iff (zero_lt_one.trans_le hp)]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ h ▸ rfl⟩

/-- The spectral norm on real symmetric matrices `selfAdjoint (Matrix n n ℝ)`. -/
def selfAdjointL2OpSeminorm : Seminorm ℝ (selfAdjoint (Matrix n n ℝ)) :=
  l2OpSeminorm.comp (selfAdjoint.submodule ℝ (Matrix n n ℝ)).subtype

@[simp, grind =]
theorem selfAdjointL2OpSeminorm_apply (A : selfAdjoint (Matrix n n ℝ)) :
    selfAdjointL2OpSeminorm A =
      open scoped Matrix.Norms.L2Operator in ‖(A : Matrix n n ℝ)‖ := by
  rw [selfAdjointL2OpSeminorm]; rfl

theorem selfAdjointL2OpSeminorm_eq_zero_iff (A : selfAdjoint (Matrix n n ℝ)) :
    selfAdjointL2OpSeminorm A = 0 ↔ A = 0 := by
  rw [selfAdjointL2OpSeminorm_apply]
  open scoped Matrix.Norms.L2Operator in rw [norm_eq_zero]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ h ▸ rfl⟩

/-- Lower spectral-norm sandwich on real symmetric matrices. -/
theorem selfAdjointL2OpSeminorm_le_selfAdjointSchattenSeminorm (p : ℝ) (hp : 1 ≤ p)
    (A : selfAdjoint (Matrix n n ℝ)) :
    selfAdjointL2OpSeminorm A ≤ selfAdjointSchattenSeminorm p hp A :=
  l2_opNorm_le_schattenNorm (zero_lt_one.trans_le hp) (A : Matrix n n ℝ)

/-- Upper spectral-norm sandwich on real symmetric matrices. -/
theorem selfAdjointSchattenSeminorm_le_card_rpow_mul_selfAdjointL2OpSeminorm (p : ℝ) (hp : 1 ≤ p)
    (A : selfAdjoint (Matrix n n ℝ)) :
    selfAdjointSchattenSeminorm p hp A ≤
      (Fintype.card n : ℝ) ^ (1 / p) * selfAdjointL2OpSeminorm A :=
  schattenNorm_le_card_rpow_mul_l2_opNorm (zero_lt_one.trans_le hp) (A : Matrix n n ℝ)

end SchattenSeminorms

/-! ### Self-Adjoint Matrix Schatten-$p$ Smoothness -/

section SchattenBridgeHelpers

open scoped Matrix.Norms.L2Operator MatrixOrder

private lemma isHermitian_abs_eq_cfc_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    CFC.abs A = cfc (abs : ℝ → ℝ) A := by
  have hsq_psd : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  have hAA : Aᴴ * A = cfc (fun t : ℝ ↦ t ^ 2) A := by
    rw [hA.eq, ← sq, cfc_pow_id A 2 hA.isSelfAdjoint]
  rw [CFC.abs, star_eq_conjTranspose, CFC.sqrt_eq_real_sqrt _ hsq_psd.nonneg, cfcₙ_eq_cfc, hAA,
    ← cfc_comp Real.sqrt (fun t : ℝ ↦ t ^ 2) A]
  exact cfc_congr fun t _ ↦ Real.sqrt_sq_eq_abs t

private lemma schattenNorm_rpow_eq_traceSpectralFun {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : 0 < p) (A : selfAdjoint (Matrix n n ℝ)) :
    (schattenNorm p (A : Matrix n n ℝ)) ^ p = traceSpectralFun (fun t : ℝ ↦ |t| ^ p) A := by
  have hA : (A : Matrix n n ℝ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  have hcfc : (CFC.abs (A : Matrix n n ℝ)) ^ p = cfc (fun t : ℝ ↦ |t| ^ p) (A : Matrix n n ℝ) := by
    rw [CFC.rpow_eq_cfc_real (CFC.abs_nonneg _), isHermitian_abs_eq_cfc_abs hA,
      ← cfc_comp (fun x : ℝ ↦ x ^ p) (abs : ℝ → ℝ) (A : Matrix n n ℝ)]
    rfl
  have htr_nn : 0 ≤ (cfc (fun t : ℝ ↦ |t| ^ p) (A : Matrix n n ℝ)).trace := by
    rw [hA.trace_cfc]; exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [schattenNorm_eq_re_trace_rpow, hcfc, RCLike.re_to_real,
    ← Real.rpow_mul htr_nn, one_div_mul_cancel hp.ne', Real.rpow_one, traceSpectralFun_def]

private lemma schattenNorm_sq_eq_traceSpectralFun_rpow {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : 0 < p) (A : selfAdjoint (Matrix n n ℝ)) :
    (schattenNorm p (A : Matrix n n ℝ)) ^ 2 =
      (traceSpectralFun (fun t : ℝ ↦ |t| ^ p) A) ^ (2 / p) := by
  rw [← schattenNorm_rpow_eq_traceSpectralFun hp A, ← Real.rpow_mul (schattenNorm_nonneg p _),
    mul_div_cancel₀ 2 hp.ne', Real.rpow_two]

private lemma trace_cfc_abs_rpow_mul_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : 2 ≤ p) (A H : selfAdjoint (Matrix n n ℝ)) :
    (cfc (fun t : ℝ ↦ |t| ^ (p - 2)) (A : Matrix n n ℝ) * (H : Matrix n n ℝ) ^ 2).trace ≤
      (schattenNorm p (A : Matrix n n ℝ)) ^ (p - 2) * (schattenNorm p (H : Matrix n n ℝ)) ^ 2 := by
  let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  have hA_sa : IsSelfAdjoint (A : Matrix n n ℝ) := A.2
  have hH_sa : IsSelfAdjoint (H : Matrix n n ℝ) := H.2
  have hH : (H : Matrix n n ℝ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr hH_sa
  rcases hp.eq_or_lt with rfl | hp_gt
  · simp only [sub_self, Real.rpow_zero]
    have hc1 : cfc (fun _ : ℝ ↦ (1 : ℝ)) (A : Matrix n n ℝ) = 1 :=
      cfc_const_one ℝ (A : Matrix n n ℝ) hA_sa
    rw [hc1, Matrix.one_mul, sq, one_mul]
    have htr : ((H : Matrix n n ℝ) * (H : Matrix n n ℝ)).trace =
        (schattenNorm 2 (H : Matrix n n ℝ)) ^ 2 := by
      have h2 := schattenNorm_two_sq_eq_re_trace_conjTranspose_mul (H : Matrix n n ℝ)
      rw [hH.eq, RCLike.re_to_real] at h2
      exact h2.symm
    exact htr.le
  · have htr_le : (cfc (fun t : ℝ ↦ |t| ^ (p - 2)) (A : Matrix n n ℝ) *
        (H : Matrix n n ℝ) ^ 2).trace ≤
        schattenNorm 1 (cfc (fun t : ℝ ↦ |t| ^ (p - 2)) (A : Matrix n n ℝ) *
          (H : Matrix n n ℝ) ^ 2) := by
      have h1 := norm_trace_le_schattenNorm_one
        (cfc (fun t : ℝ ↦ |t| ^ (p - 2)) (A : Matrix n n ℝ) * (H : Matrix n n ℝ) ^ 2)
      rw [Real.norm_eq_abs] at h1; exact (le_abs_self _).trans h1
    have hholder := schattenNorm_mul_le (p := p / (p - 2)) (q := p / 2) (r := 1)
      (by positivity) (by positivity) zero_lt_one
      (by field_simp [show p ≠ 0 by linarith, show p - 2 ≠ 0 by linarith]; ring)
      (cfc (fun t : ℝ ↦ |t| ^ (p - 2)) (A : Matrix n n ℝ)) ((H : Matrix n n ℝ) ^ 2)
    have hnormA : schattenNorm (p / (p - 2)) (cfc (fun t : ℝ ↦ |t| ^ (p - 2)) (A : Matrix n n ℝ)) =
        (schattenNorm p (A : Matrix n n ℝ)) ^ (p - 2) := by
      have hpsd : (cfc (fun t : ℝ ↦ |t| ^ (p - 2)) (A : Matrix n n ℝ)).PosSemidef :=
        posSemidef_cfc_of_nonneg fun t _ ↦ Real.rpow_nonneg (abs_nonneg t) _
      rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hpsd, CFC.rpow_eq_cfc_real hpsd.nonneg,
        ← cfc_comp (fun x : ℝ ↦ x ^ (p / (p - 2))) (fun t : ℝ ↦ |t| ^ (p - 2))
          (A : Matrix n n ℝ) hA_sa
          (((A : Matrix n n ℝ).finite_real_spectrum.image _).continuousOn _)
          ((A : Matrix n n ℝ).finite_real_spectrum.continuousOn _),
        cfc_congr (g := fun t : ℝ ↦ |t| ^ p) fun t _ ↦ by
          dsimp only [Function.comp_apply]
          rw [← Real.rpow_mul (abs_nonneg t), mul_div_cancel₀ p (by linarith)],
        RCLike.re_to_real, ← traceSpectralFun_def,
        ← schattenNorm_rpow_eq_traceSpectralFun (by linarith) A,
        ← Real.rpow_mul (schattenNorm_nonneg p _), one_div_div,
        mul_div_cancel₀ (p - 2) (by linarith)]
    have hnormH : schattenNorm (p / 2) ((H : Matrix n n ℝ) ^ 2) =
        (schattenNorm p (H : Matrix n n ℝ)) ^ 2 := by
      have hpsd : ((H : Matrix n n ℝ) ^ 2).PosSemidef := by
        rw [sq]
        have hself := posSemidef_conjTranspose_mul_self (H : Matrix n n ℝ)
        rwa [hH.eq] at hself
      have hH2_cfc : (H : Matrix n n ℝ) ^ 2 = cfc (fun x : ℝ ↦ x ^ 2) (H : Matrix n n ℝ) :=
        (cfc_pow_id (R := ℝ) (H : Matrix n n ℝ) 2 hH_sa).symm
      rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hpsd, CFC.rpow_eq_cfc_real hpsd.nonneg,
        hH2_cfc,
        ← cfc_comp (fun x : ℝ ↦ x ^ (p / 2)) (fun x : ℝ ↦ x ^ 2) (H : Matrix n n ℝ) hH_sa
          (((H : Matrix n n ℝ).finite_real_spectrum.image _).continuousOn _)
          ((H : Matrix n n ℝ).finite_real_spectrum.continuousOn _),
        cfc_congr (g := fun t : ℝ ↦ |t| ^ p) fun t _ ↦ by
          dsimp only [Function.comp_apply]
          rw [← sq_abs t, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
          congr 1; push_cast; ring,
        RCLike.re_to_real, ← traceSpectralFun_def,
        ← schattenNorm_rpow_eq_traceSpectralFun (by linarith) H,
        ← Real.rpow_mul (schattenNorm_nonneg p _), one_div_div,
        mul_div_cancel₀ 2 (by linarith), Real.rpow_two]
    exact htr_le.trans (hholder.trans_eq (by rw [hnormA, hnormH]))

/-- **Schatten-$p$ norm of the Jordan–Wielandt block dilation**: for `0 < p`,
`schattenNorm p (blockDilation X) = 2 ^ (1 / p) * schattenNorm p X`. -/
theorem schattenNorm_blockDilation {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {p : ℝ} (hp : 0 < p) (X : Matrix m n ℝ) :
    schattenNorm p (blockDilation X) = (2 : ℝ) ^ (1 / p) * schattenNorm p X := by
  have hS : (blockDilation X).IsHermitian := isHermitian_blockDilation X
  have hS_sa : IsSelfAdjoint (blockDilation X) := hS.isSelfAdjoint
  have hcfc : (CFC.abs (blockDilation X)) ^ p = cfc (fun t : ℝ ↦ |t| ^ p) (blockDilation X) := by
    rw [CFC.rpow_eq_cfc_real (CFC.abs_nonneg _), isHermitian_abs_eq_cfc_abs hS,
      ← cfc_comp (fun x : ℝ ↦ x ^ p) (abs : ℝ → ℝ) (blockDilation X) hS_sa
        (((blockDilation X).finite_real_spectrum.image _).continuousOn _)
        ((blockDilation X).finite_real_spectrum.continuousOn _)]
    rfl
  have htrace : (cfc (fun t : ℝ ↦ |t| ^ p) (blockDilation X)).trace =
      2 * (X.toEuclideanLin.singularValues.sum fun _ s ↦ |s| ^ p) := by
    simpa using trace_cfc_blockDilation_of_even X (f := fun t : ℝ ↦ |t| ^ p)
      (fun x ↦ by simp) (by simp [Real.zero_rpow hp.ne'])
  have hsum_eq : (X.toEuclideanLin.singularValues.sum fun _ s ↦ |s| ^ p) =
      ∑ i : Fin (Fintype.card n), (X.toEuclideanLin.singularValues i) ^ p := by
    rw [← X.toEuclideanLin.sum_fin_singularValues (fun s : ℝ ↦ |s| ^ p)
      (by simp [Real.zero_rpow hp.ne'])]
    exact Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun _ ↦ by
      simp [abs_of_nonneg (X.toEuclideanLin.singularValues_nonneg _)]
  rw [schattenNorm_eq_re_trace_rpow, hcfc, RCLike.re_to_real, htrace, hsum_eq,
    Real.mul_rpow zero_le_two (Finset.sum_nonneg fun i _ ↦
      Real.rpow_nonneg (X.toEuclideanLin.singularValues_nonneg _) p), schattenNorm_def]

end SchattenBridgeHelpers

section SchattenSelfAdjointSmooth

open scoped Matrix.Norms.Frobenius

local instance instContinuousSMulSelfAdjoint {ι : Type*} :
    ContinuousSMul ℝ (selfAdjoint (Matrix ι ι ℝ)) :=
  ⟨continuous_induced_rng.2 (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))⟩

private instance finiteDimensional_selfAdjoint_matrix {n : Type*} [Finite n] :
    FiniteDimensional ℝ (selfAdjoint (Matrix n n ℝ)) :=
  Module.Finite.equiv (LinearEquiv.refl ℝ (selfAdjoint.submodule ℝ (Matrix n n ℝ)))

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma contDiff_one_traceSpectralFun_abs_rpow {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ 1 (traceSpectralFun (ι := n) (𝕜 := ℝ) (fun t : ℝ ↦ |t| ^ p)) := by
  let f : ℝ → ℝ := fun t ↦ |t| ^ p
  have hf2 : ContDiff ℝ 2 f := NormedSpace.contDiff_two_abs_rpow hp
  have hf1 : ContDiff ℝ 1 f := hf2.of_le (by norm_num)
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun A ↦ (hasFDerivAt_traceSpectralFun hf1 A).differentiableAt, ?_⟩
  refine Metric.continuous_iff.mpr fun A ε hε ↦ ?_
  have hf1_deriv : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf2)).2.2
  have hcont : ContinuousAt (spectralFun (ι := n) (𝕜 := ℝ) (deriv f)) A :=
    (hasFDerivAt_spectralFun hf1_deriv A).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun B hB ↦ ?_⟩
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H ↦ ?_).trans_lt
    (half_lt_self hε)
  rw [sub_apply]
  have hfd (X : selfAdjoint (Matrix n n ℝ)) :
      (fderiv ℝ (traceSpectralFun f) X) H = traceSpectralGradCLM f X H := by
    rw [HasFDerivAt.fderiv (hasFDerivAt_traceSpectralFun hf1 X)]
  calc ‖(fderiv ℝ (traceSpectralFun f) B) H - (fderiv ℝ (traceSpectralFun f) A) H‖
      = ‖traceSpectralGradCLM f B H - traceSpectralGradCLM f A H‖ := by
          congr 2
          · convert hfd B
          · convert hfd A
    _ = ‖⟪spectralFun (deriv f) B - spectralFun (deriv f) A, (H : Matrix n n ℝ)⟫_ℝ‖ := by
          rw [traceSpectralGradCLM_eq_inner, traceSpectralGradCLM_eq_inner,
            spectralFun_def, spectralFun_def, ← inner_sub_left]
    _ ≤ ‖spectralFun (deriv f) B - spectralFun (deriv f) A‖ * ‖(H : Matrix n n ℝ)‖ :=
          norm_inner_le_norm _ _
    _ ≤ (ε / 2) * ‖H‖ :=
          mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact (hδ hB).le) (norm_nonneg H)

/-- For `2 ≤ p`, `A ↦ (schattenNorm p (A : Matrix n n ℝ)) ^ 2` is `C¹` on
`selfAdjoint (Matrix n n ℝ)` (equipped with the Frobenius norm). -/
theorem contDiff_one_schattenNorm_sq_selfAdjoint {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ 1
      (fun A : selfAdjoint (Matrix n n ℝ) ↦ (schattenNorm p (A : Matrix n n ℝ)) ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hc_on : ContDiffOn ℝ 1
      (fun A : selfAdjoint (Matrix n n ℝ) ↦ (schattenNorm p (A : Matrix n n ℝ)) ^ 2) {0}ᶜ := by
    rw [funext fun A ↦ schattenNorm_sq_eq_traceSpectralFun_rpow hp0 A]
    refine ContDiffOn.rpow_const_of_ne
      (contDiff_one_traceSpectralFun_abs_rpow (n := n) hp).contDiffOn fun A hA ↦ ?_
    rw [← schattenNorm_rpow_eq_traceSpectralFun hp0 A]
    refine (Real.rpow_pos_of_pos ((schattenNorm_nonneg p _).lt_of_ne' fun h0 ↦
      hA (Subtype.ext ((schattenNorm_eq_zero_iff hp0).mp h0))) p).ne'
  refine TauCeti.contDiff_of_homogeneous (k := 1) (p := 2) hc_on
    (by simp [schattenNorm_zero hp0]) (fun t ht A ↦ ?_) (by norm_num)
  have hcoe : ((t • A : selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) = t • (A : Matrix n n ℝ) := rfl
  rw [hcoe, schattenNorm_smul hp0, Real.norm_eq_abs, abs_of_pos ht, mul_pow, smul_eq_mul,
    Real.rpow_two]

/-- **$\max\{2, p - 1\}$-smoothness of the Schatten-$p$ norm on real symmetric matrices
($2 \le p < \infty$)** (Juditsky–Nemirovski): for all `A, H : selfAdjoint (Matrix n n ℝ)`,
`‖A + H‖_{S_p}² ≤ ‖A‖_{S_p}² + D(‖·‖_{S_p}²)(A)[H] + max 2 (p - 1) * ‖H‖_{S_p}²`. -/
theorem schattenNorm_sq_add_le_selfAdjoint {p : ℝ} (hp : 2 ≤ p)
    (A H : selfAdjoint (Matrix n n ℝ)) :
    (schattenNorm p (A + H : Matrix n n ℝ)) ^ 2 ≤
      (schattenNorm p (A : Matrix n n ℝ)) ^ 2 +
        fderiv ℝ (fun Z : selfAdjoint (Matrix n n ℝ) ↦ (schattenNorm p (Z : Matrix n n ℝ)) ^ 2)
          A H +
        max 2 (p - 1) * (schattenNorm p (H : Matrix n n ℝ)) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hmax1 : (1 : ℝ) ≤ max 2 (p - 1) := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  refine homogeneous_two_quad_add_le hp hmax1 (contDiff_one_schattenNorm_sq_selfAdjoint hp)
    (fun _ ↦ sq_nonneg _)
    (fun a Z ↦ by
      have hcoe : ((a • Z : selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) =
        a • (Z : Matrix n n ℝ) := rfl
      simp only [hcoe, schattenNorm_smul hp0, Real.norm_eq_abs, mul_pow, sq_abs])
    A H fun hzero ↦ ?_
  let f : ℝ → ℝ := fun t ↦ |t| ^ p
  have hf2 : ContDiff ℝ 2 f := NormedSpace.contDiff_two_abs_rpow hp
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ A + s • H) H t :=
    (((hasDerivAt_id t).smul_const H).const_add A).congr_deriv (by simp)
  refine ⟨fun t ↦ traceSpectralFun f (A + t • H),
    fun t ↦ traceSpectralGradCLM f (A + t • H) H,
    fun t ↦ traceSpectralHessianCLM f (A + t • H) H H,
    fun t ↦ schattenNorm_sq_eq_traceSpectralFun_rpow hp0 _, fun t ht ↦ ?_,
    fun t ↦ (hasFDerivAt_traceSpectralFun (hf2.of_le (by norm_num))
      (A + t • H)).comp_hasDerivAt t (hline t),
    fun t ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [f]
    rw [← schattenNorm_rpow_eq_traceSpectralFun hp0 (A + t • H)]
    exact Real.rpow_pos_of_pos ((schattenNorm_nonneg p _).lt_of_ne' fun h0 ↦
      hzero t ht (Subtype.ext ((schattenNorm_eq_zero_iff hp0).mp h0))) p
  · have hf1_deriv : ContDiff ℝ 1 (deriv f) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf2)).2.2
    have hsp := (hasFDerivAt_spectralFun hf1_deriv (A + t • H)).comp_hasDerivAt t (hline t)
    let L : Matrix n n ℝ →L[ℝ] ℝ :=
      { toFun := fun X ↦ ∑ i : n, ∑ j : n, (H : Matrix n n ℝ) i j * X i j
        map_add' := fun X Y ↦ by
          simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c X ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        cont := by fun_prop }
    have hd := L.hasFDerivAt.comp_hasDerivAt t hsp
    have hfun : (fun s : ℝ ↦ traceSpectralGradCLM f (A + s • H) H) =
        fun s : ℝ ↦ L (spectralFun (deriv f) (A + s • H)) := by
      ext s
      rw [traceSpectralGradCLM_eq_inner, spectralFun_def, real_inner_comm,
        frobenius_real_inner_eq_sum_mul]
      rfl
    have hval : L (daleckiiKreinCLM (deriv f) (A + t • H) H) =
        traceSpectralHessianCLM f (A + t • H) H H := by
      have hH_herm : (H : Matrix n n ℝ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr H.2
      change (∑ i : n, ∑ j : n,
        (H : Matrix n n ℝ) i j * daleckiiKreinCLM (deriv f) (A + t • H) H i j) = _
      rw [← frobenius_real_inner_eq_sum_mul, frobenius_inner_eq_trace_conjTranspose_mul,
        hH_herm.eq, trace_mul_comm, traceSpectralHessianCLM_apply]
    rw [hfun]; dsimp only; rw [← hval]
    exact hd
  · let c : ℝ := p * max 2 (p - 1)
    set M : Matrix n n ℝ := ((A + t • H : selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ)
    have hhess := re_traceSpectralHessianCLM_self_le_trace_cfc_mul_sq
      (f := f) (g := fun s : ℝ ↦ c * |s| ^ (p - 2)) (A := A + t • H)
      (fun i j ↦ (dslope_deriv_abs_rpow_le hp
        ((isHermitian_iff_isSelfAdjoint.mpr (A + t • H).2).eigenvalues i)
        ((isHermitian_iff_isSelfAdjoint.mpr (A + t • H).2).eigenvalues j)).trans_eq
        (by dsimp [c]; ring)) H
    simp only [RCLike.re_to_real] at hhess
    have hcfc_const : cfc (fun s : ℝ ↦ c * |s| ^ (p - 2)) M =
        c • cfc (fun s : ℝ ↦ |s| ^ (p - 2)) M := by
      open scoped Matrix.Norms.L2Operator in
      let _ : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
      exact cfc_const_mul c (fun s : ℝ ↦ |s| ^ (p - 2)) M (M.finite_real_spectrum.continuousOn _)
    rw [hcfc_const, Matrix.smul_mul, trace_smul, smul_eq_mul] at hhess
    have hg''_le : traceSpectralHessianCLM f (A + t • H) H H ≤
        c * schattenNorm p M ^ (p - 2) * (schattenNorm p (H : Matrix n n ℝ)) ^ 2 :=
      hhess.trans <| (mul_le_mul_of_nonneg_left (trace_cfc_abs_rpow_mul_sq_le hp (A + t • H) H)
        (by positivity)).trans_eq (mul_assoc _ _ _).symm
    have hs_pos : 0 < schattenNorm p M := (schattenNorm_nonneg p _).lt_of_ne' fun h0 ↦
      hzero t ht (Subtype.ext ((schattenNorm_eq_zero_iff hp0).mp h0))
    have hgt_eq : traceSpectralFun f (A + t • H) = schattenNorm p M ^ p :=
      (schattenNorm_rpow_eq_traceSpectralFun hp0 (A + t • H)).symm
    have hcancel : (traceSpectralFun f (A + t • H)) ^ (2 / p - 1) *
        schattenNorm p M ^ (p - 2) = 1 := by
      rw [hgt_eq, ← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos,
        show p * (2 / p - 1) + (p - 2) = 0 by field_simp [hp0.ne']; ring, Real.rpow_zero]
    calc (2 / p) * (traceSpectralFun f (A + t • H)) ^ (2 / p - 1) *
            traceSpectralHessianCLM f (A + t • H) H H
        ≤ (2 / p) * (traceSpectralFun f (A + t • H)) ^ (2 / p - 1) *
            (c * schattenNorm p M ^ (p - 2) * (schattenNorm p (H : Matrix n n ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hg''_le (mul_nonneg (by positivity)
            (Real.rpow_nonneg (hgt_eq ▸ Real.rpow_nonneg hs_pos.le p) _))
      _ = 2 * max 2 (p - 1) *
            ((traceSpectralFun f (A + t • H)) ^ (2 / p - 1) * schattenNorm p M ^ (p - 2)) *
            (schattenNorm p (H : Matrix n n ℝ)) ^ 2 := by dsimp [c]; field_simp [hp0.ne']
      _ = 2 * max 2 (p - 1) * (schattenNorm p (H : Matrix n n ℝ)) ^ 2 := by rw [hcancel, mul_one]

end SchattenSelfAdjointSmooth

/-! ### Jordan–Wielandt Dilation and Rectangular Matrix Schatten-$p$ Smoothness -/

section SchattenRectangularSmooth

open scoped Matrix.Norms.Frobenius

local instance instContinuousSMulSelfAdjointRect {ι : Type*} :
    ContinuousSMul ℝ (selfAdjoint (Matrix ι ι ℝ)) :=
  ⟨continuous_induced_rng.2 (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))⟩

private def blockDilationCLM {m n : Type*} [Finite m] [Finite n] :
    Matrix m n ℝ →L[ℝ] selfAdjoint (Matrix (m ⊕ n) (m ⊕ n) ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ ⟨blockDilation X, (isHermitian_blockDilation X).isSelfAdjoint⟩
      map_add' := fun X Y ↦ Subtype.ext (blockDilation_add X Y)
      map_smul' := fun c X ↦ Subtype.ext (blockDilation_smul c X) }

private lemma coe_blockDilationCLM_apply {m n : Type*} [Finite m] [Finite n]
    (X : Matrix m n ℝ) :
    ((blockDilationCLM X : selfAdjoint (Matrix (m ⊕ n) (m ⊕ n) ℝ)) :
      Matrix (m ⊕ n) (m ⊕ n) ℝ) = blockDilation X := by
  dsimp [blockDilationCLM]

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- For `2 ≤ p`, `X ↦ (schattenNorm p X) ^ 2` is `C¹` on `Matrix m n ℝ` (equipped with the
Frobenius norm). -/
theorem contDiff_one_schattenNorm_sq {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ 1 (fun X : Matrix m n ℝ ↦ (schattenNorm p X) ^ 2) := by
  classical
  have hp0 : 0 < p := by linarith
  have hfun : (fun X : Matrix m n ℝ ↦ (schattenNorm p X) ^ 2) =
      fun X ↦ ((2 : ℝ) ^ (2 / p))⁻¹ *
        (schattenNorm p ((blockDilationCLM X : selfAdjoint (Matrix (m ⊕ n) (m ⊕ n) ℝ)) :
          Matrix (m ⊕ n) (m ⊕ n) ℝ)) ^ 2 := by
    ext X
    rw [coe_blockDilationCLM_apply, schattenNorm_blockDilation hp0 X, mul_pow,
      show ((2 : ℝ) ^ (1 / p)) ^ 2 = (2 : ℝ) ^ (2 / p) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring,
      ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne', one_mul]
  rw [hfun]
  exact contDiff_const.mul ((contDiff_one_schattenNorm_sq_selfAdjoint hp).comp
    (blockDilationCLM (m := m) (n := n)).contDiff)

/-- **$\max\{2, p - 1\}$-smoothness of the Schatten-$p$ norm on rectangular matrices
($2 \le p < \infty$)** (Juditsky–Nemirovski): for all `X, H : Matrix m n ℝ`,
`‖X + H‖_{S_p}² ≤ ‖X‖_{S_p}² + D(‖·‖_{S_p}²)(X)[H] + max 2 (p - 1) * ‖H‖_{S_p}²`. -/
theorem schattenNorm_sq_add_le {p : ℝ} (hp : 2 ≤ p) (X H : Matrix m n ℝ) :
    (schattenNorm p (X + H)) ^ 2 ≤
      (schattenNorm p X) ^ 2 +
        fderiv ℝ (fun Z : Matrix m n ℝ ↦ (schattenNorm p Z) ^ 2) X H +
        max 2 (p - 1) * (schattenNorm p H) ^ 2 := by
  classical
  have hp0 : 0 < p := by linarith
  let L := blockDilationCLM (m := m) (n := n)
  let Ψ : selfAdjoint (Matrix (m ⊕ n) (m ⊕ n) ℝ) → ℝ :=
    fun Z ↦ (schattenNorm p (Z : Matrix (m ⊕ n) (m ⊕ n) ℝ)) ^ 2
  set c : ℝ := ((2 : ℝ) ^ (2 / p))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _)
  have hscale (Y : Matrix m n ℝ) : (schattenNorm p Y) ^ 2 = c * Ψ (L Y) := by
    dsimp only [Ψ, L]
    rw [coe_blockDilationCLM_apply, schattenNorm_blockDilation hp0 Y, mul_pow,
      show ((2 : ℝ) ^ (1 / p)) ^ 2 = (2 : ℝ) ^ (2 / p) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring]
    dsimp [c]; rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne', one_mul]
  have hfd : fderiv ℝ (fun Z : Matrix m n ℝ ↦ (schattenNorm p Z) ^ 2) X H =
      c * fderiv ℝ Ψ (L X) (L H) := by
    rw [funext hscale]
    have hdiff : DifferentiableAt ℝ Ψ (L X) :=
      ((contDiff_one_schattenNorm_sq_selfAdjoint (n := m ⊕ n) hp).differentiable
        one_ne_zero) (L X)
    have hcomp : HasFDerivAt (fun Z : Matrix m n ℝ ↦ c * Ψ (L Z))
        (c • ((fderiv ℝ Ψ (L X)).comp L)) X :=
      (hdiff.hasFDerivAt.comp X L.hasFDerivAt).const_mul c
    rw [hcomp.fderiv]
    simp [ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [hscale (X + H), hscale X, hscale H, hfd, map_add]
  have hmul : c * Ψ (L X + L H) ≤
      c * (Ψ (L X) + fderiv ℝ Ψ (L X) (L H) + max 2 (p - 1) * Ψ (L H)) :=
    mul_le_mul_of_nonneg_left (schattenNorm_sq_add_le_selfAdjoint hp (L X) (L H)) hc_pos.le
  linarith

end SchattenRectangularSmooth

end

end PaperLib.Matrix

/-! ### Section 3: Concrete Smoothness Witnesses on `Fin 2` -/

namespace PaperLib.NormedSpace

/-- Concrete `p = 2` smoothness witness on `EuclideanSpace ℝ (Fin 2)`:
`lpSeminorm 2` has `C¹` square and satisfies the `1`-smoothness inequality. -/
private theorem lpSeminorm_two_fin_two_smooth_witness :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (lpSeminorm 2 (by norm_num) x) ^ 2) ∧
      ∀ x h : EuclideanSpace ℝ (Fin 2),
        (lpSeminorm 2 (by norm_num) (x + h)) ^ 2 ≤
          (lpSeminorm 2 (by norm_num) x) ^ 2 +
            ⟪gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦
              (lpSeminorm 2 (by norm_num) z) ^ 2) x, h⟫_ℝ +
            (2 - 1) * (lpSeminorm 2 (by norm_num) h) ^ 2 :=
  ⟨contDiff_one_lpSeminorm_sq le_rfl, lpSeminorm_sq_add_le le_rfl⟩

/-- Concrete `p = 4` smoothness witness on `EuclideanSpace ℝ (Fin 2)`:
`lpSeminorm 4` has `C¹` square and satisfies the `3`-smoothness inequality. -/
private theorem lpSeminorm_four_fin_two_smooth_witness :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (lpSeminorm 4 (by norm_num) x) ^ 2) ∧
      ∀ x h : EuclideanSpace ℝ (Fin 2),
        (lpSeminorm 4 (by norm_num) (x + h)) ^ 2 ≤
          (lpSeminorm 4 (by norm_num) x) ^ 2 +
            ⟪gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦
              (lpSeminorm 4 (by norm_num) z) ^ 2) x, h⟫_ℝ +
            (4 - 1) * (lpSeminorm 4 (by norm_num) h) ^ 2 :=
  ⟨contDiff_one_lpSeminorm_sq (by norm_num), lpSeminorm_sq_add_le (by norm_num)⟩

end PaperLib.NormedSpace

namespace PaperLib.Matrix

open _root_.Matrix
open scoped Matrix.Norms.Frobenius

/-- Concrete `p = 2` Schatten-norm smoothness witness on `Matrix (Fin 2) (Fin 2) ℝ`:
the squared Schatten-$2$ norm is `C¹` and satisfies the `2`-smoothness inequality. -/
private theorem schattenNorm_two_fin_two_smooth_witness :
    ContDiff ℝ 1 (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ (schattenNorm 2 X) ^ 2) ∧
      ∀ X H : Matrix (Fin 2) (Fin 2) ℝ,
        (schattenNorm 2 (X + H)) ^ 2 ≤
          (schattenNorm 2 X) ^ 2 +
            fderiv ℝ (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ (schattenNorm 2 Z) ^ 2) X H +
            2 * (schattenNorm 2 H) ^ 2 := by
  refine ⟨contDiff_one_schattenNorm_sq le_rfl, fun X H ↦ ?_⟩
  simpa [show max (2 : ℝ) (2 - 1) = 2 by norm_num] using schattenNorm_sq_add_le le_rfl X H

/-- Concrete `p = 4` Schatten-norm smoothness witness on `Matrix (Fin 2) (Fin 2) ℝ`:
the squared Schatten-$4$ norm is `C¹` and satisfies the `3`-smoothness inequality. -/
private theorem schattenNorm_four_fin_two_smooth_witness :
    ContDiff ℝ 1 (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ (schattenNorm 4 X) ^ 2) ∧
      ∀ X H : Matrix (Fin 2) (Fin 2) ℝ,
        (schattenNorm 4 (X + H)) ^ 2 ≤
          (schattenNorm 4 X) ^ 2 +
            fderiv ℝ (fun Z : Matrix (Fin 2) (Fin 2) ℝ ↦ (schattenNorm 4 Z) ^ 2) X H +
            3 * (schattenNorm 4 H) ^ 2 := by
  refine ⟨contDiff_one_schattenNorm_sq (by norm_num), fun X H ↦ ?_⟩
  simpa [show max (2 : ℝ) (4 - 1) = 3 by norm_num] using
    schattenNorm_sq_add_le (by norm_num : (2 : ℝ) ≤ 4) X H

end PaperLib.Matrix
