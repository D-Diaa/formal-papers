/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import PaperLib.Analysis.PDE.MongeAmpere.ConstantDetApproximation
import PaperLib.Analysis.PDE.MongeAmpere.ConstantRhsPogorelov
import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interior `C^{2,α}` Regularity for `C^{1,1}` Monge–Ampère Solutions

Under standard Lean axioms, this module completes Caffarelli's dyadic perturbation / Campanato
iteration to prove interior `C^{2,1/4}` regularity, strict convexity (positive-definite Hessian),
and the classical pointwise equation `det (D² u) = f` for globally convex `C^{1,1}` Aleksandrov
solutions of `MA(u) = f · volume` with positive locally Lipschitz right-hand side `f` on an open
set `Ω ⊆ ℝⁿ` (`1 ≤ n`).

## Main declarations

- `PaperLib.MongeAmpere.contDiffOn_two_holder_of_c11_mongeAmpere`: upgrades a global `C^{1,1}`
  convex Aleksandrov solution of `det (D² u) = f` (with `f > 0` locally Lipschitz on an open set
  `Ω`) to a locally `C^{2, 1/4}` strictly convex classical solution on `Ω`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal Real RealInnerProductSpace

namespace PaperLib.MongeAmpere

section SingleShotAndDyadic

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

/-- Dyadic `C^{2, 1/4}` iteration: given a uniform `O(t^{9/4})` symmetric quadratic approximation
at every scale `0 < t ≤ t_*`, extract the limiting symmetric Hessian `A_∞` with uniform
`O(‖h‖^{9/4})` Taylor remainder. -/
private lemma exists_limit_hessian_of_single_shot {u : E → ℝ} {x : E} {L t_star C_q : ℝ}
    (hL : 0 < L) (ht_star : 0 < t_star) (hC_q : 0 ≤ C_q)
    (hquad_upper : ∀ h : E, |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ| ≤ (L / 2) * ‖h‖ ^ 2)
    (happrox : ∀ t : ℝ, 0 < t → t ≤ t_star →
      ∃ (a : ℝ) (b : E) (A : E →L[ℝ] E),
        (∀ v w : E, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) ∧
        ∀ h : E, ‖h‖ ≤ t →
          |(u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) -
            (a + ⟪b, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A h, h⟫_ℝ)| ≤ C_q * t ^ (9 / 4 : ℝ)) :
    ∃ A_inf : E →L[ℝ] E,
      (∀ v w : E, ⟪A_inf v, w⟫_ℝ = ⟪v, A_inf w⟫_ℝ) ∧
      ∀ h : E, ‖h‖ ≤ t_star →
        |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A_inf h, h⟫_ℝ| ≤
          ((2 + 4 / (1 - (2 : ℝ) ^ (-(5 / 4 : ℝ))) +
            16 / (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) * C_q * (2 : ℝ) ^ (9 / 4 : ℝ)) *
            ‖h‖ ^ (9 / 4 : ℝ) := by
  let t : ℕ → ℝ := fun k ↦ t_star / (2 : ℝ) ^ k
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp only [t]; positivity
  have ht_le : ∀ k, t k ≤ t_star := fun k ↦
    div_le_self ht_star.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have ht_succ : ∀ k, t (k + 1) = t k / 2 := fun k ↦ by dsimp only [t]; rw [pow_succ, div_div]
  have ht_tend0 : Tendsto t atTop (𝓝 0) := by
    have : t = fun k ↦ t_star * ((1 / 2 : ℝ) ^ k) := funext fun k ↦ by
      simp [t, div_eq_mul_inv, inv_pow]
    rw [this]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul t_star
  choose a b A hAsymm hP using fun k ↦ happrox (t k) (ht_pos k) (ht_le k)
  have hdiff : ∀ k : ℕ,
      |a k - a (k + 1)| ≤ 2 * C_q * (t k) ^ (9 / 4 : ℝ) ∧
      ‖b k - b (k + 1)‖ ≤ 4 * C_q * (t k) ^ (5 / 4 : ℝ) ∧
      ‖A k - A (k + 1)‖ ≤ 32 * C_q * (t k) ^ (1 / 4 : ℝ) := fun k ↦ by
    have htk := ht_pos k
    have htk1 := ht_pos (k + 1)
    have htk1_le : t (k + 1) ≤ t k := by rw [ht_succ]; linarith
    have hbound : ∀ h : E, ‖h‖ ≤ t (k + 1) →
        |(a k - a (k + 1)) + ⟪b k - b (k + 1), h⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(A k - A (k + 1)) h, h⟫_ℝ| ≤
        2 * C_q * (t k) ^ (9 / 4 : ℝ) := fun h hh ↦ by
      have h1 := hP k h (hh.trans htk1_le)
      have h2 := hP (k + 1) h hh
      have hrpow_le : (t (k + 1)) ^ (9 / 4 : ℝ) ≤ (t k) ^ (9 / 4 : ℝ) :=
        Real.rpow_le_rpow htk1.le htk1_le (by norm_num)
      have hcomb : (a k - a (k + 1)) + ⟪b k - b (k + 1), h⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(A k - A (k + 1)) h, h⟫_ℝ =
          ((u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) -
            (a (k + 1) + ⟪b (k + 1), h⟫_ℝ + (1 / 2 : ℝ) * ⟪A (k + 1) h, h⟫_ℝ)) -
          ((u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) -
            (a k + ⟪b k, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A k h, h⟫_ℝ)) := by
        simp only [inner_sub_left, sub_apply]; ring
      rw [hcomb]
      exact (abs_sub _ _).trans (by nlinarith)
    have hsymm_diff : ∀ v w : E, ⟪(A k - A (k + 1)) v, w⟫_ℝ = ⟪v, (A k - A (k + 1)) w⟫_ℝ :=
      fun v w ↦ by
        simp only [sub_apply, inner_sub_left, inner_sub_right]
        rw [hAsymm k v w, hAsymm (k + 1) v w]
    have hq := quadratic_poly_norm_bounds htk1 (by positivity) hsymm_diff hbound
    refine ⟨hq.1, hq.2.1.trans (le_of_eq ?_), hq.2.2.trans (le_of_eq ?_)⟩
    · rw [ht_succ, show (t k) ^ (9 / 4 : ℝ) = (t k) ^ (5 / 4 : ℝ) * t k by
        rw [← Real.rpow_add_one htk.ne']; norm_num]; field_simp; ring
    · rw [ht_succ, show (t k) ^ (9 / 4 : ℝ) = (t k) ^ (1 / 4 : ℝ) * (t k) ^ (2 : ℝ) by
        rw [← Real.rpow_add htk]; norm_num, Real.rpow_two]; field_simp; ring
  set rA : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  set rb : ℝ := (2 : ℝ) ^ (-(5 / 4 : ℝ))
  have hrA_lt1 : rA < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrb_lt1 : rb < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have ht_rpow : ∀ (p : ℝ) (k : ℕ), (t k) ^ p = (t_star ^ p) * ((2 : ℝ) ^ (-p)) ^ k := fun p k ↦ by
    dsimp only [t]
    rw [Real.div_rpow ht_star.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-p)), ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  have hA_step : ∀ k : ℕ, dist (A k) (A (k + 1)) ≤
      (32 * C_q * t_star ^ (1 / 4 : ℝ)) * rA ^ k := fun k ↦ by
    rw [dist_eq_norm]
    exact (hdiff k).2.2.trans (le_of_eq (by rw [ht_rpow (1 / 4 : ℝ) k]; ring))
  obtain ⟨A_inf, hA_tend⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric rA _ hrA_lt1 hA_step)
  have hA_inf_symm : ∀ v w : E, ⟪A_inf v, w⟫_ℝ = ⟪v, A_inf w⟫_ℝ := fun v w ↦ by
    have h1 : Tendsto (fun k ↦ ⟪A k v, w⟫_ℝ) atTop (𝓝 ⟪A_inf v, w⟫_ℝ) :=
      (((ContinuousLinearMap.apply ℝ E v).continuous.tendsto A_inf).comp hA_tend).inner
        tendsto_const_nhds
    have h2 : Tendsto (fun k ↦ ⟪v, A k w⟫_ℝ) atTop (𝓝 ⟪v, A_inf w⟫_ℝ) :=
      tendsto_const_nhds.inner
        (((ContinuousLinearMap.apply ℝ E w).continuous.tendsto A_inf).comp hA_tend)
    rw [show (fun k ↦ ⟪A k v, w⟫_ℝ) = fun k ↦ ⟪v, A k w⟫_ℝ from funext fun k ↦ hAsymm k v w] at h1
    exact tendsto_nhds_unique h1 h2
  have hA_tail : ∀ k : ℕ, ‖A k - A_inf‖ ≤
      (32 * C_q / (1 - rA)) * (t k) ^ (1 / 4 : ℝ) := fun k ↦ by
    have h := dist_le_of_le_geometric_of_tendsto rA _ hrA_lt1 hA_step hA_tend k
    rw [dist_eq_norm] at h
    exact h.trans (le_of_eq (by rw [ht_rpow (1 / 4 : ℝ) k]; ring))
  have hb_tend0 : Tendsto b atTop (𝓝 0) := by
    have hb_crude : ∀ k : ℕ, ‖b k‖ ≤ C_q * (t k) ^ (5 / 4 : ℝ) + (L / 2) * t k := fun k ↦ by
      have htk := ht_pos k
      have hinner : ∀ h : E, ‖h‖ ≤ t k →
          |⟪b k, h⟫_ℝ| ≤ C_q * (t k) ^ (9 / 4 : ℝ) + (L / 2) * (t k) ^ 2 := fun h hh ↦ by
        have h1 := hP k h hh
        have h2 := hP k (-h) (by simpa using hh)
        have hu1 : |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ| ≤ (L / 2) * (t k) ^ 2 :=
          (hquad_upper h).trans (by gcongr)
        have hu2 : |u (x + -h) - u x - ⟪∇ u x, -h⟫_ℝ| ≤ (L / 2) * (t k) ^ 2 := by
          refine (hquad_upper (-h)).trans ?_
          rw [norm_neg]
          gcongr
        set e1 : ℝ := (u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) -
          (a k + ⟪b k, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A k h, h⟫_ℝ)
        set e2 : ℝ := (u (x + -h) - u x - ⟪∇ u x, -h⟫_ℝ) -
          (a k + ⟪b k, -h⟫_ℝ + (1 / 2 : ℝ) * ⟪A k (-h), -h⟫_ℝ)
        have hcomb : 2 * ⟪b k, h⟫_ℝ =
            ((u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) - e1) -
            ((u (x + -h) - u x - ⟪∇ u x, -h⟫_ℝ) - e2) := by
          dsimp only [e1, e2]; simp only [inner_neg_right, map_neg, inner_neg_left, neg_neg]; ring
        have h2b : |2 * ⟪b k, h⟫_ℝ| ≤ 2 * (C_q * (t k) ^ (9 / 4 : ℝ) + (L / 2) * (t k) ^ 2) := by
          rw [hcomb]
          have := abs_sub ((u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) - e1)
            ((u (x + -h) - u x - ⟪∇ u x, -h⟫_ℝ) - e2)
          have := abs_sub (u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) e1
          have := abs_sub (u (x + -h) - u x - ⟪∇ u x, -h⟫_ℝ) e2
          linarith
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2b
        linarith
      by_cases hbk : b k = 0
      · rw [hbk, norm_zero]; positivity
      · have hbn : 0 < ‖b k‖ := norm_pos_iff.2 hbk
        have hi := hinner ((t k / ‖b k‖) • b k) (by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg htk.le hbn.le), div_mul_cancel₀ _ hbn.ne'])
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
          show t k / ‖b k‖ * ‖b k‖ ^ 2 = t k * ‖b k‖ by field_simp,
          abs_of_nonneg (mul_nonneg htk.le hbn.le)] at hi
        have hdiv : ‖b k‖ ≤ (C_q * (t k) ^ (9 / 4 : ℝ) + (L / 2) * (t k) ^ 2) / t k :=
          (le_div_iff₀ htk).2 (by linarith)
        refine hdiv.trans (le_of_eq ?_)
        rw [show (t k) ^ (9 / 4 : ℝ) = (t k) ^ (5 / 4 : ℝ) * t k by
          rw [← Real.rpow_add_one htk.ne']; norm_num]; field_simp
    have hrhs_tend0 : Tendsto (fun k ↦ C_q * (t k) ^ (5 / 4 : ℝ) + (L / 2) * t k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ (t k) ^ (5 / 4 : ℝ)) atTop (𝓝 ((0 : ℝ) ^ (5 / 4 : ℝ))) :=
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 4)).tendsto 0).comp ht_tend0
      rw [Real.zero_rpow (by norm_num)] at h1
      simpa using (h1.const_mul C_q).add (ht_tend0.const_mul (L / 2))
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun k ↦ norm_nonneg _) hb_crude hrhs_tend0)
  have hb_step : ∀ k : ℕ, dist (b k) (b (k + 1)) ≤
      (4 * C_q * t_star ^ (5 / 4 : ℝ)) * rb ^ k := fun k ↦ by
    rw [dist_eq_norm]
    exact (hdiff k).2.1.trans (le_of_eq (by rw [ht_rpow (5 / 4 : ℝ) k]; ring))
  have hb_tail : ∀ k : ℕ, ‖b k‖ ≤ (4 * C_q / (1 - rb)) * (t k) ^ (5 / 4 : ℝ) := fun k ↦ by
    have h := dist_le_of_le_geometric_of_tendsto rb _ hrb_lt1 hb_step hb_tend0 k
    rw [dist_zero_right] at h
    exact h.trans (le_of_eq (by rw [ht_rpow (5 / 4 : ℝ) k]; ring))
  have ha_bound : ∀ k : ℕ, |a k| ≤ C_q * (t k) ^ (9 / 4 : ℝ) := fun k ↦ by
    simpa [abs_neg] using hP k 0 (by simp [(ht_pos k).le])
  refine ⟨A_inf, hA_inf_symm, fun h hh ↦ ?_⟩
  by_cases hh0 : h = 0
  · subst hh0; simp [Real.zero_rpow (by norm_num : (9 / 4 : ℝ) ≠ 0)]
  · have hhn : 0 < ‖h‖ := norm_pos_iff.2 hh0
    have hex_lt : ∃ N : ℕ, t N < ‖h‖ := (ht_tend0.eventually (gt_mem_nhds hhn)).exists
    classical
    let N := Nat.find hex_lt
    have hN_lt : t N < ‖h‖ := Nat.find_spec hex_lt
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0] at hN_lt; simp only [t, pow_zero, div_one] at hN_lt; linarith
    set k : ℕ := N - 1
    have hle_k : ‖h‖ ≤ t k := not_lt.1 (Nat.find_min hex_lt (Nat.sub_lt hN_pos one_pos))
    have hgt_k1 : t (k + 1) < ‖h‖ := by rwa [show k + 1 = N from Nat.sub_add_cancel hN_pos]
    have htk_lt : t k < 2 * ‖h‖ := by rw [ht_succ] at hgt_k1; linarith
    have htk := ht_pos k
    have hstep1 := hP k h hle_k
    have hb_term : |⟪b k, h⟫_ℝ| ≤ (4 * C_q / (1 - rb)) * (t k) ^ (9 / 4 : ℝ) := by
      have : 0 < 1 - rb := sub_pos.2 hrb_lt1
      calc |⟪b k, h⟫_ℝ| ≤ ‖b k‖ * ‖h‖ := abs_real_inner_le_norm _ _
        _ ≤ ((4 * C_q / (1 - rb)) * (t k) ^ (5 / 4 : ℝ)) * t k :=
            mul_le_mul (hb_tail k) hle_k hhn.le (by positivity)
        _ = (4 * C_q / (1 - rb)) * (t k) ^ (9 / 4 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add_one htk.ne']; norm_num
    have hA_term : |(1 / 2 : ℝ) * ⟪(A k - A_inf) h, h⟫_ℝ| ≤
        (16 * C_q / (1 - rA)) * (t k) ^ (9 / 4 : ℝ) := by
      have h1 : |⟪(A k - A_inf) h, h⟫_ℝ| ≤ ‖A k - A_inf‖ * ‖h‖ ^ 2 := by
        calc |⟪(A k - A_inf) h, h⟫_ℝ| ≤ ‖(A k - A_inf) h‖ * ‖h‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖A k - A_inf‖ * ‖h‖) * ‖h‖ :=
              mul_le_mul_of_nonneg_right ((A k - A_inf).le_opNorm h) hhn.le
          _ = ‖A k - A_inf‖ * ‖h‖ ^ 2 := by ring
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1rA : 0 < 1 - rA := sub_pos.2 hrA_lt1
      have hsq : ‖h‖ ^ 2 ≤ (t k) ^ 2 := by nlinarith
      calc (1 / 2 : ℝ) * |⟪(A k - A_inf) h, h⟫_ℝ|
          ≤ (1 / 2 : ℝ) * (((32 * C_q / (1 - rA)) * (t k) ^ (1 / 4 : ℝ)) * (t k) ^ 2) := by
            have := mul_le_mul (hA_tail k) hsq (sq_nonneg _) (by positivity); linarith
        _ = (16 * C_q / (1 - rA)) * (t k) ^ (9 / 4 : ℝ) := by
            have : (t k) ^ (1 / 4 : ℝ) * (t k) ^ 2 = (t k) ^ (9 / 4 : ℝ) := by
              rw [← Real.rpow_two, ← Real.rpow_add htk]; norm_num
            rw [mul_assoc, this]; ring
    set e_k : ℝ := (u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) -
      (a k + ⟪b k, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A k h, h⟫_ℝ)
    have hsplit : u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A_inf h, h⟫_ℝ =
        ((e_k + a k) + ⟪b k, h⟫_ℝ) + (1 / 2 : ℝ) * ⟪(A k - A_inf) h, h⟫_ℝ := by
      dsimp only [e_k]; simp only [sub_apply, inner_sub_left]; ring
    have htri : |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A_inf h, h⟫_ℝ| ≤
        (2 + 4 / (1 - rb) + 16 / (1 - rA)) * C_q * (t k) ^ (9 / 4 : ℝ) := by
      rw [hsplit]
      have h1 := abs_add_le ((e_k + a k) + ⟪b k, h⟫_ℝ) ((1 / 2 : ℝ) * ⟪(A k - A_inf) h, h⟫_ℝ)
      have h2 := abs_add_le (e_k + a k) ⟪b k, h⟫_ℝ
      have h3 := abs_add_le e_k (a k)
      have ha_k := ha_bound k
      have hek : |e_k| ≤ C_q * (t k) ^ (9 / 4 : ℝ) := hstep1
      have hsum : C_q * (t k) ^ (9 / 4 : ℝ) + C_q * (t k) ^ (9 / 4 : ℝ) +
          (4 * C_q / (1 - rb)) * (t k) ^ (9 / 4 : ℝ) +
          (16 * C_q / (1 - rA)) * (t k) ^ (9 / 4 : ℝ) =
          (2 + 4 / (1 - rb) + 16 / (1 - rA)) * C_q * (t k) ^ (9 / 4 : ℝ) := by ring
      linarith
    have hpow_le : (t k) ^ (9 / 4 : ℝ) ≤ (2 : ℝ) ^ (9 / 4 : ℝ) * ‖h‖ ^ (9 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hhn.le]
      exact Real.rpow_le_rpow htk.le htk_lt.le (by norm_num)
    have hcoeff_nn : 0 ≤ (2 + 4 / (1 - rb) + 16 / (1 - rA)) * C_q := by
      have : 0 < 1 - rb := sub_pos.2 hrb_lt1
      have : 0 < 1 - rA := sub_pos.2 hrA_lt1
      positivity
    calc |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A_inf h, h⟫_ℝ|
        ≤ (2 + 4 / (1 - rb) + 16 / (1 - rA)) * C_q * (t k) ^ (9 / 4 : ℝ) := htri
      _ ≤ (2 + 4 / (1 - rb) + 16 / (1 - rA)) * C_q *
            ((2 : ℝ) ^ (9 / 4 : ℝ) * ‖h‖ ^ (9 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le hcoeff_nn
      _ = ((2 + 4 / (1 - rb) + 16 / (1 - rA)) * C_q * (2 : ℝ) ^ (9 / 4 : ℝ)) *
            ‖h‖ ^ (9 / 4 : ℝ) := by ring

/-- Two-point comparison from a uniform `O(‖h‖^{9/4})` symmetric quadratic Taylor expansion
on `ball x₀ R`, yielding `HasFDerivAt (∇ u) (A x) x` and `1/4`-Hölder continuity of `A`. -/
private lemma two_point_grad_hessian_of_quad_taylor {u : E → ℝ} {A : E → (E →L[ℝ] E)}
    {x₀ : E} {R t_star C_7 : ℝ} (ht_star : 0 < t_star) (hC_7 : 0 ≤ C_7)
    (hA_symm : ∀ x ∈ Metric.ball x₀ R, ∀ v w : E, ⟪A x v, w⟫_ℝ = ⟪v, A x w⟫_ℝ)
    (hA_tay : ∀ x ∈ Metric.ball x₀ R, ∀ h : E, ‖h‖ ≤ t_star →
      |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A x h, h⟫_ℝ| ≤
        C_7 * ‖h‖ ^ (9 / 4 : ℝ)) :
    (∀ x ∈ Metric.ball x₀ R, HasFDerivAt (∇ u) (A x) x) ∧
    (∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R, ‖y - x‖ ≤ t_star / 2 →
      ‖A y - A x‖ ≤ 4 * (C_7 * (1 + (2 : ℝ) ^ (9 / 4 : ℝ))) * ‖y - x‖ ^ (1 / 4 : ℝ)) := by
  set C_two : ℝ := C_7 * (1 + (2 : ℝ) ^ (9 / 4 : ℝ))
  have htwo : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R, ‖y - x‖ ≤ t_star / 2 →
      ‖∇ u y - ∇ u x - A x (y - x)‖ ≤ C_two * ‖y - x‖ ^ (5 / 4 : ℝ) ∧
      ‖A y - A x‖ ≤ 4 * C_two * ‖y - x‖ ^ (1 / 4 : ℝ) := by
    intro x hx y hy hdist
    by_cases hyx : y = x
    · subst hyx
      simp [Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    · set v : E := y - x
      set d : ℝ := ‖v‖
      have hd_pos : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      have hbound : ∀ z : E, ‖z‖ ≤ d →
          |(u y - u x - ⟪∇ u x, v⟫_ℝ - (1 / 2 : ℝ) * ⟪A x v, v⟫_ℝ) +
            ⟪∇ u y - ∇ u x - A x v, z⟫_ℝ +
            (1 / 2 : ℝ) * ⟪(A y - A x) z, z⟫_ℝ| ≤ C_two * d ^ (9 / 4 : ℝ) := by
        intro z hz
        have h1 := hA_tay y hy z (hz.trans (by linarith))
        have h2 := hA_tay x hx (v + z) ((norm_add_le v z).trans (by linarith))
        rw [show x + (v + z) = y + z by dsimp only [v]; abel] at h2
        have hsymm_x : ⟪A x z, v⟫_ℝ = ⟪A x v, z⟫_ℝ := by rw [hA_symm x hx z v, real_inner_comm]
        have hcomb : (u y - u x - ⟪∇ u x, v⟫_ℝ - (1 / 2 : ℝ) * ⟪A x v, v⟫_ℝ) +
            ⟪∇ u y - ∇ u x - A x v, z⟫_ℝ +
            (1 / 2 : ℝ) * ⟪(A y - A x) z, z⟫_ℝ =
            (u (y + z) - u x - ⟪∇ u x, v + z⟫_ℝ - (1 / 2 : ℝ) * ⟪A x (v + z), v + z⟫_ℝ) -
            (u (y + z) - u y - ⟪∇ u y, z⟫_ℝ - (1 / 2 : ℝ) * ⟪A y z, z⟫_ℝ) := by
          simp only [map_add, sub_apply, inner_add_left, inner_add_right, inner_sub_left]; linarith
        rw [hcomb]
        have hz_pow : ‖z‖ ^ (9 / 4 : ℝ) ≤ d ^ (9 / 4 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hz (by norm_num)
        have hvz_pow : ‖v + z‖ ^ (9 / 4 : ℝ) ≤ (2 : ℝ) ^ (9 / 4 : ℝ) * d ^ (9 / 4 : ℝ) := by
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd_pos.le]
          exact Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le v z).trans (by linarith))
            (by norm_num)
        exact (abs_sub _ _).trans <| (add_le_add h2 h1).trans (by dsimp only [C_two]; nlinarith)
      have hsymm_diff : ∀ w₁ w₂ : E, ⟪(A y - A x) w₁, w₂⟫_ℝ = ⟪w₁, (A y - A x) w₂⟫_ℝ :=
        fun w₁ w₂ ↦ by
          simp only [sub_apply, inner_sub_left, inner_sub_right]
          rw [hA_symm y hy w₁ w₂, hA_symm x hx w₁ w₂]
      have hq := quadratic_poly_norm_bounds hd_pos (by positivity) hsymm_diff hbound
      refine ⟨hq.2.1.trans (le_of_eq ?_), hq.2.2.trans (le_of_eq ?_)⟩
      · rw [show d ^ (9 / 4 : ℝ) = d ^ (5 / 4 : ℝ) * d by
          rw [← Real.rpow_add_one hd_pos.ne']; norm_num]; field_simp
      · rw [show d ^ (9 / 4 : ℝ) = d ^ (1 / 4 : ℝ) * d ^ (2 : ℝ) by
          rw [← Real.rpow_add hd_pos]; norm_num, Real.rpow_two]; field_simp
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hdist ↦ (htwo x hx y hy hdist).2⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
  have hpow_tend : Tendsto (fun h : E ↦ C_two * ‖h‖ ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : E ↦ ‖h‖ ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0).comp
        (by simpa using continuous_norm.tendsto (0 : E))
    rw [Real.zero_rpow (by norm_num)] at h1
    simpa using h1.const_mul C_two
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hδ₁ (half_pos ht_star)),
    hpow_tend.eventually (gt_mem_nhds hε)] with h hh hεh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hxh : x + h ∈ Metric.ball x₀ R := hsub₁ <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hh.trans_le (min_le_left _ _)
  have hbound := (htwo x hx (x + h) hxh (by
    rw [add_sub_cancel_left]; exact (hh.trans_le (min_le_right _ _)).le)).1
  rw [add_sub_cancel_left] at hbound
  by_cases hh0 : h = 0
  · simp [hh0]
  · have hhn : 0 < ‖h‖ := norm_pos_iff.2 hh0
    rw [show ‖h‖ ^ (5 / 4 : ℝ) = ‖h‖ ^ (1 / 4 : ℝ) * ‖h‖ by
      rw [← Real.rpow_add_one hhn.ne']; norm_num] at hbound
    calc ‖∇ u (x + h) - ∇ u x - A x h‖
        ≤ (C_two * ‖h‖ ^ (1 / 4 : ℝ)) * ‖h‖ := by linarith
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hεh.le hhn.le

/-- Single-shot `O(t^{9/4})` symmetric quadratic approximation of `u` at `x ∈ ball x₀ R` for
every scale `0 < t ≤ t_*`. -/
private lemma single_shot_quad_approx {u f : E → ℝ} {x₀ x : E}
    {R L Kf_r lam₀ Λ₀ c₀ ρ₀ δ₀ C₃ t : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hKf : 0 ≤ Kf_r) (hlam₀ : 0 < lam₀)
    (hρ₀_le : ρ₀ ≤ 1 / 4) (hC₃ : 0 ≤ C₃)
    (hu_conv : ConvexOn ℝ Set.univ u) (hu_cd : ContDiff ℝ 1 u)
    (hMA : TauCeti.mongeAmpereMeasure volume (fun y ↦ (u y : EReal)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    (hf_lip : ∀ y ∈ Metric.closedBall x₀ (4 * R), ∀ z ∈ Metric.closedBall x₀ (4 * R),
      |f y - f z| ≤ Kf_r * ‖y - z‖)
    (hf_bounds : ∀ z ∈ Metric.closedBall x₀ (4 * R), lam₀ ≤ f z ∧ f z ≤ Λ₀)
    (hquad_low : ∀ z ∈ Metric.ball x (2 * R),
      c₀ * ‖z - x‖ ^ 2 ≤ u z - u x - ⟪∇ u x, z - x⟫_ℝ)
    (hquad_up : ∀ z : E, u z - u x - ⟪∇ u x, z - x⟫_ℝ ≤ (L / 2) * ‖z - x‖ ^ 2)
    (hc₀ : 0 < c₀)
    (hC3_bound : ∀ {w u₀ : E → ℝ} {c : ℝ},
      lam₀ ≤ c → ContDiffOn ℝ ∞ w (Metric.ball 0 1) →
      ConvexOn ℝ (Metric.ball 0 1) w →
      (∀ z ∈ Metric.ball 0 1, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ w) z v, v⟫_ℝ) →
      (∀ z ∈ Metric.ball 0 1, (fderiv ℝ (∇ w) z).det = c) →
      (∀ z ∈ Metric.ball 0 1, c₀ * ‖z‖ ^ 2 ≤ u₀ z ∧ u₀ z ≤ (L / 2) * ‖z‖ ^ 2) →
      (∀ z ∈ Metric.ball 0 1, |w z - u₀ z| ≤ δ₀) →
      ∀ z ∈ Metric.ball 0 ρ₀, ‖iteratedFDeriv ℝ 3 w z‖ ≤ C₃)
    (hx : x ∈ Metric.ball x₀ R) (ht : 0 < t)
    (hs_lt_ρ₀ : t ^ (1 / 4 : ℝ) < ρ₀)
    (hr_le_R : (t ^ (1 / 4 : ℝ)) ^ 3 ≤ R)
    (hη_le : (Kf_r / lam₀) * (t ^ (1 / 4 : ℝ)) ^ 3 ≤ 1 / 2)
    (hCcomp_r : ((L / 2 + R + Λ₀ ^ (((m + 1 : ℕ) : ℝ)⁻¹) / 2 + R) * (Kf_r / lam₀) + 1) *
      (t ^ (1 / 4 : ℝ)) ^ 3 ≤ δ₀) :
    ∃ (a : ℝ) (b : E) (A : E →L[ℝ] E),
      (∀ v w : E, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) ∧
      ∀ h : E, ‖h‖ ≤ t →
        |(u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) -
          (a + ⟪b, h⟫_ℝ + (1 / 2 : ℝ) * ⟪A h, h⟫_ℝ)| ≤
          (((L / 2 + R + Λ₀ ^ (((m + 1 : ℕ) : ℝ)⁻¹) / 2 + R) * (Kf_r / lam₀) + 1) + C₃ / 6) *
            t ^ (9 / 4 : ℝ) := by
  classical
  set K_ratio : ℝ := Kf_r / lam₀
  have hKr_nn : 0 ≤ K_ratio := div_nonneg hKf hlam₀.le
  set C_comp : ℝ := (L / 2 + R + Λ₀ ^ (((m + 1 : ℕ) : ℝ)⁻¹) / 2 + R) * K_ratio + 1
  set s : ℝ := t ^ (1 / 4 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos ht _
  have hs_pow4 : s ^ 4 = t := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  set r : ℝ := s ^ 3
  have hr_pos : 0 < r := pow_pos hs_pos 3
  set c : ℝ := f x
  have hx_4R : x ∈ Metric.closedBall x₀ (4 * R) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx)
  have hc_lo : lam₀ ≤ c := (hf_bounds x hx_4R).1
  have hc_hi : c ≤ Λ₀ := (hf_bounds x hx_4R).2
  have hc_pos : 0 < c := hlam₀.trans_le hc_lo
  let u_r : E → ℝ := fun y ↦ (u (x + r • y) - u x - ⟪∇ u x, r • y⟫_ℝ) / r ^ 2
  have hu_r_cont : Continuous u_r := by
    have h1 : Continuous fun y : E ↦ u (x + r • y) :=
      hu_cd.continuous.comp (continuous_const.add (continuous_id.const_smul r))
    have h2 : Continuous fun y : E ↦ ⟪∇ u x, r • y⟫_ℝ :=
      continuous_const.inner (continuous_id.const_smul r)
    exact ((h1.sub continuous_const).sub h2).div_const (r ^ 2)
  have hu_r_quad : ∀ y ∈ Metric.closedBall (0 : E) 1,
      c₀ * ‖y‖ ^ 2 ≤ u_r y ∧ u_r y ≤ (L / 2) * ‖y‖ ^ 2 := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hy_ball : x + r • y ∈ Metric.ball x (2 * R) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr_pos.le]
      calc r * ‖y‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hy hr_pos.le
        _ < 2 * R := by linarith
    have hlow := hquad_low (x + r • y) hy_ball
    have hup := hquad_up (x + r • y)
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow] at hlow hup
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    exact ⟨(le_div_iff₀ hr2).2 (by linarith), (div_le_iff₀ hr2).2 (by linarith)⟩
  have hf_bnd_r : ∀ y ∈ Metric.ball (0 : E) 1,
      (1 - K_ratio * r) * c ≤ f (x + r • y) ∧ f (x + r • y) ≤ (1 + K_ratio * r) * c := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hmem4 : x + r • y ∈ Metric.closedBall x₀ (4 * R) := by
      rw [Metric.mem_closedBall]
      calc dist (x + r • y) x₀ ≤ dist (x + r • y) x + dist x x₀ := dist_triangle _ _ _
        _ ≤ r * ‖y‖ + R := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le]
            exact add_le_add le_rfl (Metric.mem_ball.1 hx).le
        _ ≤ R * 1 + R := by gcongr
        _ ≤ 4 * R := by linarith
    have hlip := hf_lip (x + r • y) hmem4 x hx_4R
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le] at hlip
    have hkf : Kf_r * (r * ‖y‖) ≤ K_ratio * r * c := by
      have h1 : Kf_r * (r * ‖y‖) ≤ Kf_r * r :=
        mul_le_mul_of_nonneg_left (by nlinarith) hKf
      have h2 : Kf_r * r = K_ratio * r * lam₀ := by dsimp only [K_ratio]; field_simp
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hc_lo (mul_nonneg hKr_nn hr_pos.le))
    have habs := abs_le.1 (hlip.trans hkf)
    constructor <;> linarith
  have hMA_r := mongeAmpereMeasure_rescale_bounds hr_pos hMA hf_bnd_r
  obtain ⟨w, hw_cd, hw_conv, hw_pd, hw_det, hw_close⟩ :=
    exists_smooth_const_det_approx hL hc_pos hc_hi hr_pos hr_le_R hKr_nn hη_le
      (convexOn_rescale hr_pos hu_conv) hu_r_cont
      (fun y hy ↦ by
        have hq := hu_r_quad y hy
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        have hsq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
        exact ⟨(mul_nonneg hc₀.le (sq_nonneg _)).trans hq.1, hq.2.trans (by nlinarith)⟩)
      hMA_r.1 hMA_r.2
  have hw_c3 : ∀ z ∈ Metric.ball (0 : E) ρ₀, ‖iteratedFDeriv ℝ 3 w z‖ ≤ C₃ :=
    hC3_bound hc_lo hw_cd hw_conv hw_pd hw_det
      (fun z hz ↦ hu_r_quad z (Metric.ball_subset_closedBall hz))
      (fun z hz ↦ (hw_close z hz).trans hCcomp_r)
  have hAsymm : ∀ v v' : E, ⟪fderiv ℝ (∇ w) 0 v, v'⟫_ℝ = ⟪v, fderiv ℝ (∇ w) 0 v'⟫_ℝ := by
    have hcd2 : ContDiffAt ℝ 2 w 0 :=
      (hw_cd.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
    have hgrad : ContDiffAt ℝ 1 (∇ w) 0 :=
      (toDual ℝ E).symm.contDiff.contDiffAt.comp 0 (hcd2.fderiv_right (m := 1) (by norm_num))
    exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
      ((hcd2.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num))
      (hgrad.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨r ^ 2 * w 0, r • ∇ w 0, fderiv ℝ (∇ w) 0, hAsymm, fun h hh ↦ ?_⟩
  set z : E := r⁻¹ • h
  have hz_norm : ‖z‖ = ‖h‖ / r := by
    simp [z, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), div_eq_inv_mul]
  have hz_ball : z ∈ Metric.ball (0 : E) ρ₀ := by
    rw [Metric.mem_ball, dist_zero_right, hz_norm, div_lt_iff₀ hr_pos]
    have hrs : r * s = t := by dsimp only [r]; rw [← pow_succ, hs_pow4]
    calc ‖h‖ ≤ t := hh
      _ = r * s := hrs.symm
      _ < r * ρ₀ := mul_lt_mul_of_pos_left hs_lt_ρ₀ hr_pos
      _ = ρ₀ * r := mul_comm _ _
  have htay := taylor_order3_bound_ball (hρ₀_le.trans (by norm_num)) hw_cd hw_c3 hz_ball
  have hcomp := hw_close z (Metric.ball_subset_ball (hρ₀_le.trans (by norm_num)) hz_ball)
  have hrewrite : (u (x + h) - u x - ⟪∇ u x, h⟫_ℝ) -
      (r ^ 2 * w 0 + ⟪r • ∇ w 0, h⟫_ℝ + (1 / 2 : ℝ) * ⟪fderiv ℝ (∇ w) 0 h, h⟫_ℝ) =
      r ^ 2 * ((u_r z - w z) +
        (w z - (w 0 + ⟪∇ w 0, z⟫_ℝ + (1 / 2 : ℝ) * ⟪fderiv ℝ (∇ w) 0 z, z⟫_ℝ))) := by
    have hrz : r • z = h := by simp [z, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    have hu_eq : r ^ 2 * u_r z = u (x + h) - u x - ⟪∇ u x, h⟫_ℝ := by
      simp only [u_r, hrz]; field_simp
    have hlin_eq : r ^ 2 * ⟪∇ w 0, z⟫_ℝ = ⟪r • ∇ w 0, h⟫_ℝ := by
      simp only [z, real_inner_smul_left, real_inner_smul_right]; field_simp
    have hquad_eq : r ^ 2 * ⟪fderiv ℝ (∇ w) 0 z, z⟫_ℝ = ⟪fderiv ℝ (∇ w) 0 h, h⟫_ℝ := by
      simp only [z, map_smul, real_inner_smul_left, real_inner_smul_right]; field_simp
    rw [mul_add, mul_sub, mul_sub, mul_add, mul_add, mul_left_comm (r ^ 2) (1 / 2 : ℝ),
      hu_eq, hlin_eq, hquad_eq]; ring
  have hr3_eq : r ^ 3 = t ^ (9 / 4 : ℝ) := by
    dsimp only [r, s]; rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  have ht3_div_r : t ^ 3 / r = t ^ (9 / 4 : ℝ) := by
    calc t ^ 3 / r = (s ^ 4) ^ 3 / s ^ 3 := by rw [hs_pow4]
      _ = s ^ 9 := by field_simp
      _ = t ^ (9 / 4 : ℝ) := by
          dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  rw [hrewrite, abs_mul, abs_of_pos (sq_pos_of_pos hr_pos)]
  calc r ^ 2 * |(u_r z - w z) +
          (w z - (w 0 + ⟪∇ w 0, z⟫_ℝ + (1 / 2 : ℝ) * ⟪fderiv ℝ (∇ w) 0 z, z⟫_ℝ))|
      ≤ r ^ 2 * (|u_r z - w z| +
          |w z - (w 0 + ⟪∇ w 0, z⟫_ℝ + (1 / 2 : ℝ) * ⟪fderiv ℝ (∇ w) 0 z, z⟫_ℝ)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
    _ ≤ r ^ 2 * (C_comp * r + (C₃ / 6) * (‖h‖ / r) ^ 3) := by
        rw [abs_sub_comm (u_r z) (w z), ← hz_norm]
        exact mul_le_mul_of_nonneg_left (add_le_add hcomp htay) (sq_nonneg _)
    _ = C_comp * r ^ 3 + (C₃ / 6) * (‖h‖ ^ 3 / r) := by field_simp
    _ ≤ C_comp * t ^ (9 / 4 : ℝ) + (C₃ / 6) * (t ^ 3 / r) := by
        rw [hr3_eq]
        have : ‖h‖ ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hh 3
        gcongr
    _ = (C_comp + C₃ / 6) * t ^ (9 / 4 : ℝ) := by rw [ht3_div_r]; ring

/-- Local `C^{2, 1/4}` regularity, strict convexity, and pointwise Monge–Ampère equation
around an arbitrary interior point `x₀ ∈ Ω`. -/
private lemma local_c2_quarter_of_c11_mongeAmpere
    {Ω : Set E} {u f : E → ℝ} {L : ℝ} (hL : 0 < L)
    (hu_conv : ConvexOn ℝ Set.univ u) (hu_cd : ContDiff ℝ 1 u)
    (hu_lip : ∀ x y : E, ‖∇ u x - ∇ u y‖ ≤ L * ‖x - y‖)
    (hf_pos : ∀ x ∈ Ω, 0 < f x)
    (hf_locLip : ∀ x ∈ Ω, ∃ r > 0, Metric.closedBall x r ⊆ Ω ∧
      ∃ Kf : ℝ≥0, LipschitzOnWith Kf f (Metric.closedBall x r))
    (hMA : TauCeti.mongeAmpereMeasure volume (fun x ↦ (u x : EReal)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∃ ρ > 0, Metric.closedBall x₀ ρ ⊆ Ω ∧
      ContDiffOn ℝ 2 u (Metric.ball x₀ ρ) ∧
      (∃ K : ℝ≥0, HolderOnWith K (1 / 4) (iteratedFDeriv ℝ 2 u) (Metric.closedBall x₀ ρ)) ∧
      (∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ) ∧
      (fderiv ℝ (∇ u) x₀).det = f x₀ := by
  classical
  obtain ⟨r₁, hr₁, hcl₁, Kf, hf_lip⟩ := hf_locLip x₀ hx₀
  set R : ℝ := r₁ / 4
  have hR : 0 < R := by positivity
  have h4R : 4 * R = r₁ := by dsimp only [R]; ring
  have hB4_sub : Metric.closedBall x₀ (4 * R) ⊆ Ω := by rwa [h4R]
  have hf_lip4 : LipschitzOnWith Kf f (Metric.closedBall x₀ (4 * R)) := by rwa [h4R]
  have hf_cont4 : ContinuousOn f (Metric.closedBall x₀ (4 * R)) := hf_lip4.continuousOn
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := (isCompact_closedBall x₀ (4 * R)).exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self (by positivity)⟩ hf_cont4
  obtain ⟨z_max, hz_max_mem, hz_max⟩ := (isCompact_closedBall x₀ (4 * R)).exists_isMaxOn
    ⟨x₀, Metric.mem_closedBall_self (by positivity)⟩ hf_cont4
  set lam₀ : ℝ := f z_min
  set Λ₀ : ℝ := f z_max
  have hlam₀ : 0 < lam₀ := hf_pos z_min (hB4_sub hz_min_mem)
  have hlam_le : lam₀ ≤ Λ₀ := hz_min hz_max_mem
  have hf_bounds : ∀ z ∈ Metric.closedBall x₀ (4 * R), lam₀ ≤ f z ∧ f z ≤ Λ₀ := fun z hz ↦
    ⟨hz_min hz, hz_max hz⟩
  have hMA_dom : (volume.restrict (Metric.ball x₀ (4 * R))).withDensity
      (fun _ ↦ ENNReal.ofReal lam₀) ≤
      TauCeti.mongeAmpereMeasure volume (fun y ↦ (u y : EReal)) := by
    rw [hMA]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs]
    calc ∫⁻ y in s ∩ Metric.ball x₀ (4 * R), ENNReal.ofReal lam₀ ∂volume
        ≤ ∫⁻ y in s ∩ Metric.ball x₀ (4 * R), ENNReal.ofReal (f y) ∂volume :=
          setLIntegral_mono' (hs.inter measurableSet_ball) fun y hy ↦
            ENNReal.ofReal_le_ofReal (hf_bounds y (Metric.ball_subset_closedBall hy.2)).1
      _ ≤ ∫⁻ y in s, ENNReal.ofReal (f y) ∂volume := lintegral_mono_set inter_subset_left
  obtain ⟨c₀, hc₀, hquad_low⟩ :=
    exists_quadratic_lower_bound_of_c11_mongeAmpere (n := m + 1) (Nat.succ_pos m) hL hlam₀
  have hquad_low' : ∀ x ∈ Metric.ball x₀ (2 * R), ∀ z ∈ Metric.ball x (2 * R),
      c₀ * ‖z - x‖ ^ 2 ≤ u z - u x - ⟪∇ u x, z - x⟫_ℝ := fun x hx z hz ↦ by
    have h := hquad_low (by positivity : 0 < 4 * R) hu_conv hu_cd hu_lip hMA_dom
    rw [show 4 * R / 2 = 2 * R by ring] at h; exact h x hx z hz
  have hquad_up := quad_upper_bound_of_grad_lip hu_cd hu_lip
  obtain ⟨ρ₀, δ₀, C₃, hρ₀_pos, hρ₀_le, hδ₀_pos, hC₃_nn, hC3_bound⟩ :=
    exists_const_det_ball_c2_c3_bounds (n := m + 1) (Nat.succ_pos m) hc₀ hL hlam₀
  set K_ratio : ℝ := (Kf : ℝ) / lam₀
  have hKr_nn : 0 ≤ K_ratio := div_nonneg (NNReal.coe_nonneg Kf) hlam₀.le
  set C_comp : ℝ := (L / 2 + R + Λ₀ ^ (((m + 1 : ℕ) : ℝ)⁻¹) / 2 + R) * K_ratio + 1
  have hC_comp_pos : 0 < C_comp := by
    have : 0 ≤ Λ₀ ^ (((m + 1 : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg (hlam₀.le.trans hlam_le) _
    dsimp only [C_comp]; positivity
  set s₀ : ℝ := min (ρ₀ / 2) (min 1 (min R (min (1 / (2 * (K_ratio + 1))) (δ₀ / C_comp))))
  have hs₀_pos : 0 < s₀ :=
    lt_min (by positivity) (lt_min one_pos (lt_min hR (lt_min (by positivity) (by positivity))))
  have hs₀_lt_ρ₀ : s₀ < ρ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀_pos)
  have hs₀_le_1 : s₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hs₀_cube_le : s₀ ^ 3 ≤ s₀ := by nlinarith [sq_nonneg s₀]
  set t_star : ℝ := s₀ ^ 4
  have ht_star_pos : 0 < t_star := pow_pos hs₀_pos 4
  set C_q : ℝ := C_comp + C₃ / 6
  set C_7 : ℝ := (2 + 4 / (1 - (2 : ℝ) ^ (-(5 / 4 : ℝ))) +
    16 / (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) * C_q * (2 : ℝ) ^ (9 / 4 : ℝ)
  have hC_7_nn : 0 ≤ C_7 := by
    have : 0 < 1 - (2 : ℝ) ^ (-(5 / 4 : ℝ)) :=
      sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    have : 0 < 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)) :=
      sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    dsimp only [C_7, C_q]; positivity
  have hlimit_each : ∀ x : E, x ∈ Metric.ball x₀ R →
      ∃ A_x : E →L[ℝ] E,
        (∀ v w : E, ⟪A_x v, w⟫_ℝ = ⟪v, A_x w⟫_ℝ) ∧
        ∀ h : E, ‖h‖ ≤ t_star →
          |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A_x h, h⟫_ℝ| ≤
            C_7 * ‖h‖ ^ (9 / 4 : ℝ) := fun x hx ↦
    exists_limit_hessian_of_single_shot hL ht_star_pos (by dsimp only [C_q]; positivity)
      (fun h ↦ by
        have hlow : 0 ≤ u (x + h) - u x - ⟪∇ u x, h⟫_ℝ := by
          have := inner_grad_le_sub_of_convex hu_conv (hu_cd.differentiable one_ne_zero x)
            (y := x + h)
          simpa [add_sub_cancel_left] using this
        rw [abs_of_nonneg hlow]
        simpa [add_sub_cancel_left] using hquad_up x (x + h))
      (fun t ht ht_le ↦ by
        have hs_le : t ^ (1 / 4 : ℝ) ≤ s₀ := by
          have h1 := Real.rpow_le_rpow ht.le ht_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rwa [show t_star ^ (1 / 4 : ℝ) = s₀ by
            dsimp only [t_star]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs₀_pos.le]; norm_num]
            at h1
        have hr_le_s₀ : (t ^ (1 / 4 : ℝ)) ^ 3 ≤ s₀ :=
          (pow_le_pow_left₀ (Real.rpow_nonneg ht.le _) hs_le 3).trans hs₀_cube_le
        refine single_shot_quad_approx hR hL (NNReal.coe_nonneg Kf) hlam₀ hρ₀_le hC₃_nn
          hu_conv hu_cd hMA
          (fun y hy z hz ↦ by
            simpa [Real.dist_eq, dist_eq_norm] using hf_lip4.dist_le_mul y hy z hz)
          hf_bounds
          (hquad_low' x (Metric.ball_subset_ball (by linarith) hx)) (hquad_up x) hc₀
          hC3_bound hx ht (hs_le.trans_lt hs₀_lt_ρ₀)
          (hr_le_s₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          ?_ ?_
        · have h1 : (t ^ (1 / 4 : ℝ)) ^ 3 ≤ 1 / (2 * (K_ratio + 1)) := hr_le_s₀.trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _))))
          calc K_ratio * (t ^ (1 / 4 : ℝ)) ^ 3
              ≤ K_ratio * (1 / (2 * (K_ratio + 1))) := mul_le_mul_of_nonneg_left h1 hKr_nn
            _ ≤ (K_ratio + 1) * (1 / (2 * (K_ratio + 1))) := by gcongr; linarith
            _ = 1 / 2 := by field_simp
        · exact (le_div_iff₀' hC_comp_pos).1 <| hr_le_s₀.trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _)))))
  classical
  let A_inf : E → (E →L[ℝ] E) := fun x ↦
    if hx : x ∈ Metric.ball x₀ R then (hlimit_each x hx).choose else 0
  have hA_symm : ∀ x ∈ Metric.ball x₀ R, ∀ v w : E, ⟪A_inf x v, w⟫_ℝ = ⟪v, A_inf x w⟫_ℝ :=
    fun x hx ↦ by
      dsimp only [A_inf]; rw [dite_eq_left hx]
      exact (hlimit_each x hx).choose_spec.1
  have hA_tay : ∀ x ∈ Metric.ball x₀ R, ∀ h : E, ‖h‖ ≤ t_star →
      |u (x + h) - u x - ⟪∇ u x, h⟫_ℝ - (1 / 2 : ℝ) * ⟪A_inf x h, h⟫_ℝ| ≤
        C_7 * ‖h‖ ^ (9 / 4 : ℝ) :=
    fun x hx ↦ by
      dsimp only [A_inf]; rw [dite_eq_left hx]
      exact (hlimit_each x hx).choose_spec.2
  obtain ⟨hgrad_fderiv, hA_holder⟩ :=
    two_point_grad_hessian_of_quad_taylor ht_star_pos hC_7_nn hA_symm hA_tay
  set C_two : ℝ := C_7 * (1 + (2 : ℝ) ^ (9 / 4 : ℝ))
  set ρ : ℝ := min (R / 2) (t_star / 4)
  have hρ_pos : 0 < ρ := lt_min (half_pos hR) (by positivity)
  have hcl_sub_R : Metric.closedBall x₀ ρ ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR))
  have hcl_sub_Ω : Metric.closedBall x₀ ρ ⊆ Ω :=
    hcl_sub_R.trans ((Metric.ball_subset_ball (by linarith)).trans
      (Metric.ball_subset_closedBall.trans hB4_sub))
  have hfderiv_eq : ∀ x ∈ Metric.ball x₀ R, fderiv ℝ (∇ u) x = A_inf x := fun x hx ↦
    (hgrad_fderiv x hx).fderiv
  have hholder_grad : HolderOnWith (Real.toNNReal (4 * C_two)) (1 / 4)
      (fderiv ℝ (∇ u)) (Metric.closedBall x₀ ρ) := fun x hx y hy ↦ by
    have hxR := hcl_sub_R hx
    have hyR := hcl_sub_R hy
    have hxy_le : ‖y - x‖ ≤ t_star / 2 := by
      have h1 := dist_triangle y x₀ x
      rw [dist_comm x₀ x] at h1
      have hρ_t : ρ ≤ t_star / 4 := min_le_right _ _
      rw [← dist_eq_norm]; linarith [Metric.mem_closedBall.1 hy, Metric.mem_closedBall.1 hx]
    have h2 := hA_holder x hxR y hyR hxy_le
    rw [hfderiv_eq x hxR, hfderiv_eq y hyR, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      norm_sub_rev (A_inf x) (A_inf y), norm_sub_rev x y,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  have hgrad_cd1 : ContDiffOn ℝ 1 (∇ u) (Metric.ball x₀ ρ) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hgrad_fderiv x (hcl_sub_R
      (Metric.ball_subset_closedBall hx))).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h,
      contDiffOn_zero.2 ((hholder_grad.continuousOn (by norm_num)).mono
        Metric.ball_subset_closedBall)⟩
  have hu_cd2 : ContDiffOn ℝ 2 u (Metric.ball x₀ ρ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨(hu_cd.differentiable one_ne_zero).differentiableOn, fun h ↦ by simp at h, ?_⟩
    have heq : fderiv ℝ u = (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap ∘ ∇ u := by
      ext x v; simp [gradient]
    rw [heq]
    exact (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      hgrad_cd1
  have hholder_it2 : HolderOnWith (Real.toNNReal (4 * C_two)) (1 / 4)
      (iteratedFDeriv ℝ 2 u) (Metric.closedBall x₀ ρ) :=
    iteratedFDeriv_two_holderOnWith_of_fderiv_grad
      (fun x hx ↦ by
        have heq : fderiv ℝ u =
            (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap ∘ ∇ u := by
          ext y v; simp [gradient]
        rw [heq]
        exact (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x
          (hgrad_fderiv x (hcl_sub_R hx)).differentiableAt)
      hholder_grad
  have hpd_x₀ : ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ := fun v hv ↦ by
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hx₀R : x₀ ∈ Metric.ball x₀ R := Metric.mem_ball_self hR
    have h_tend : Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) * ⟪A_inf x₀ v, v⟫_ℝ +
        C_7 * ‖v‖ ^ (9 / 4 : ℝ) * s ^ (1 / 4 : ℝ)) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * ⟪A_inf x₀ v, v⟫_ℝ)) := by
      have h1 : Tendsto (fun s : ℝ ↦ s ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      rw [Real.zero_rpow (by norm_num)] at h1
      simpa using tendsto_const_nhds.add (h1.const_mul (C_7 * ‖v‖ ^ (9 / 4 : ℝ)))
    have hlim : c₀ * ‖v‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪A_inf x₀ v, v⟫_ℝ := by
      refine ge_of_tendsto h_tend ?_
      filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min (by positivity : 0 < 2 * R) ht_star_pos) hvn)]
        with s hs
      have hsv : s * ‖v‖ < min (2 * R) t_star := (lt_div_iff₀ hvn).1 hs.2
      have hlow := hquad_low' x₀ (Metric.mem_ball_self (by positivity)) (x₀ + s • v) (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs.1.le]
        exact lt_of_lt_of_le hsv (min_le_left _ _))
      have hup := (abs_le.1 (hA_tay x₀ hx₀R (s • v) (by
        rw [norm_smul, Real.norm_of_nonneg hs.1.le]
        exact (lt_of_lt_of_le hsv (min_le_right _ _)).le))).2
      simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le, map_smul,
        real_inner_smul_left, real_inner_smul_right, mul_pow] at hlow hup
      have hcomb : c₀ * (s ^ 2 * ‖v‖ ^ 2) ≤
          (1 / 2 : ℝ) * (s * (s * ⟪A_inf x₀ v, v⟫_ℝ)) + C_7 * (s * ‖v‖) ^ (9 / 4 : ℝ) := by
        linarith
      rw [Real.mul_rpow hs.1.le hvn.le,
        show s ^ (9 / 4 : ℝ) = s ^ 2 * s ^ (1 / 4 : ℝ) by
          rw [← Real.rpow_two, ← Real.rpow_add hs.1]; norm_num] at hcomb
      have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
      nlinarith
    rw [hfderiv_eq x₀ hx₀R]
    nlinarith [mul_pos hc₀ (sq_pos_of_pos hvn)]
  have hdet_x₀ : (fderiv ℝ (∇ u) x₀).det = f x₀ := by
    have hMA_det := TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume isOpen_ball
      (hu_conv.subset (Set.subset_univ (Metric.ball x₀ ρ)) (convex_ball x₀ ρ))
      (hu_cd2.differentiableOn (by norm_num)) (hgrad_cd1.differentiableOn one_ne_zero)
    have hMA_res : TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ Metric.ball x₀ ρ then (u x : EReal) else ⊤) =
        (volume.restrict (Metric.ball x₀ ρ)).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
      have h1 := TauCeti.mongeAmpereMeasure_ite_eq_restrict (μ := (volume : Measure E))
        isOpen_ball (convex_ball x₀ ρ) (Set.subset_univ _) hu_conv
      simp only [Set.mem_univ, ↓reduceIte] at h1
      rw [h1, hMA, restrict_withDensity measurableSet_ball]
    have hdet_cont : ContinuousAt (fun x ↦ (fderiv ℝ (∇ u) x).det) x₀ := by
      have hfd_cont : ContinuousAt (fderiv ℝ (∇ u)) x₀ :=
        ((hholder_grad.continuousOn (by norm_num)).mono Metric.ball_subset_closedBall).continuousAt
          (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))
      exact ContinuousLinearMap.continuous_det.continuousAt.comp hfd_cont
    have hf_cont_at : ContinuousAt f x₀ :=
      (hf_cont4.mono ((Metric.ball_subset_closedBall.trans hcl_sub_R).trans
        ((Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall))).continuousAt
        (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))
    have hdet_nn : ∀ x ∈ Metric.ball x₀ ρ, 0 ≤ (fderiv ℝ (∇ u) x).det := fun x hx ↦ by
      have hpsd := PaperLib.PDE.mongeAmpereHessian_posSemidef_of_convexOn isOpen_ball
        (hu_conv.subset (Set.subset_univ _) (convex_ball x₀ ρ)) hu_cd2 hx
      rw [← PaperLib.PDE.mongeAmpereDet_apply, ← PaperLib.PDE.det_mongeAmpereHessian]
      exact hpsd.det_nonneg
    exact eq_at_center_of_withDensity_eq hρ_pos hdet_cont hf_cont_at hdet_nn
      (fun x hx ↦ (hf_pos x (hcl_sub_Ω (Metric.ball_subset_closedBall hx))).le)
      (by rw [← hMA_det, hMA_res])
  exact ⟨ρ, hρ_pos, hcl_sub_Ω, hu_cd2, ⟨Real.toNNReal (4 * C_two), hholder_it2⟩, hpd_x₀, hdet_x₀⟩

end SingleShotAndDyadic

/-- **Interior `C^{2,1/4}` regularity for `C^{1,1}` Monge–Ampère solutions with locally Lipschitz
positive right-hand side.**
If `1 ≤ n`, `Ω ⊆ ℝⁿ` is open, `u : ℝⁿ → ℝ` is globally convex and `C¹` with globally `L`-Lipschitz
gradient, `f : ℝⁿ → ℝ` is strictly positive and locally Lipschitz on `Ω`, and the Aleksandrov
Monge–Ampère measure of `u` equals `f · volume`, then `u` is `C²` on `Ω` with locally `1/4`-Hölder
second derivatives, strictly positive-definite Hessian everywhere on `Ω`, and satisfies
`(fderiv ℝ (∇ u) x).det = f x` for all `x ∈ Ω`. -/
theorem contDiffOn_two_holder_of_c11_mongeAmpere {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 < L)
    (hu_conv : ConvexOn ℝ Set.univ u)
    (hu_cd : ContDiff ℝ 1 u)
    (hu_lip : ∀ x y : EuclideanSpace ℝ (Fin n), ‖∇ u x - ∇ u y‖ ≤ L * ‖x - y‖)
    (hf_pos : ∀ x ∈ Ω, 0 < f x)
    (hf_locLip : ∀ x ∈ Ω, ∃ r > 0, Metric.closedBall x r ⊆ Ω ∧
      ∃ Kf : ℝ≥0, LipschitzOnWith Kf f (Metric.closedBall x r))
    (hMA : TauCeti.mongeAmpereMeasure volume (fun x ↦ (u x : EReal)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧
      ContDiffOn ℝ 2 u Ω ∧
      (∀ x ∈ Ω, ∃ r > 0, Metric.closedBall x r ⊆ Ω ∧
        ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) (Metric.closedBall x r)) ∧
      (∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ) ∧
      (∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det = f x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hloc : ∀ x ∈ Ω, ∃ ρ > 0, Metric.closedBall x ρ ⊆ Ω ∧
      ContDiffOn ℝ 2 u (Metric.ball x ρ) ∧
      (∃ K : ℝ≥0, HolderOnWith K (1 / 4) (iteratedFDeriv ℝ 2 u) (Metric.closedBall x ρ)) ∧
      (∀ v : EuclideanSpace ℝ (Fin (m + 1)), v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ) ∧
      (fderiv ℝ (∇ u) x).det = f x :=
    fun x hx ↦ local_c2_quarter_of_c11_mongeAmpere hL hu_conv hu_cd hu_lip hf_pos hf_locLip hMA hx
  refine ⟨1 / 4, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨ρ, hρ, _, hcd2, _, _, _⟩ := hloc x hx
    exact (hcd2.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).contDiffWithinAt
  · intro x hx
    obtain ⟨ρ, hρ, hsub, _, hhol, _, _⟩ := hloc x hx
    exact ⟨ρ, hρ, hsub, hhol⟩
  · intro x hx
    obtain ⟨_, _, _, _, _, hpd, _⟩ := hloc x hx
    exact hpd
  · intro x hx
    obtain ⟨_, _, _, _, _, _, hdet⟩ := hloc x hx
    exact hdet

end PaperLib.MongeAmpere
