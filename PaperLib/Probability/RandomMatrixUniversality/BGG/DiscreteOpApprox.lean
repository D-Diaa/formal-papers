/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.LocalizedBlock
public import PaperLib.Probability.RandomMatrixUniversality.BGG.QuadDiffRiemann
public import PaperLib.Probability.RandomMatrixUniversality.BGG.SemicircleRiemann

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete-to-Continuum Operator Approximation

Proves the exact algebraic decomposition of
`blockDiscreteOp y φ φ' φ'' u k - N * continuumOp s_L s_R φ φ' (u k)` and a unified
quantitative Riemann-sum error bound for ANY `C³` profile `φ` satisfying boundary-distance
derivative bounds `|φ t| ≤ M₀`, `|φ' t| ≤ M₁ / d_p(t)`, `|φ'' t| ≤ M₂ / d_p(t)²`,
`|φ''' t| ≤ M₃ / d_p(t)³` with `d_p(t) = min (t - p_L) (p_R - t)` on
`[s_L, s_R] ⊂ (p_L, p_R)`.

Main results:
1. `regHilbert_stdSemicircleDensity_window`: splits `regHilbert (-2) 2 ρ x = x / 2` onto
   `[s_L, s_R]`.
2. `discreteOp0_sub_continuumOp_eq`: exact identity separating the near-exterior sum
   `∑ r ∈ E_in, φ (y r) / (x - y r)²`, the interior `quadDiff` Riemann error, the exterior
   `1/(x-z)²` and `1/(x-z)` Riemann errors, and `- φ'' x`.
3. `quadDiff_riemann_err_le`: unified interior `quadDiff` Riemann-sum bound covering both
   `farPhi` and `barrierFn` with zero `rpow` case splits.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability Topology

namespace ProbabilityTheory

/-! ### 1. Exact algebraic decomposition of `discreteOp0 - N * continuumOp` -/

/-- Exact window identity for `regHilbert` of `stdSemicircleDensity`:
`regHilbert s_L s_R ρ x = x / 2 - ∫_{-2}^{s_L} ρ(t)/(x - t) - ∫_{s_R}^2 ρ(t)/(x - t)`. -/
theorem regHilbert_stdSemicircleDensity_window {s_L s_R x : ℝ}
    (hL2 : -2 ≤ s_L) (hL : s_L < x) (hR : x < s_R) (hR2 : s_R ≤ 2) :
    regHilbert s_L s_R stdSemicircleDensity x =
      x / 2 - (∫ t in (-2 : ℝ)..s_L, stdSemicircleDensity t / (x - t)) -
        (∫ t in s_R..2, stdSemicircleDensity t / (x - t)) := by
  have hx : x ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith only [hL2, hL], by linarith only [hR, hR2]⟩
  set a := (s_L + x) / 2 with ha_eq
  set b := (x + s_R) / 2 with hb_eq
  have hsub : Icc a b ⊆ Ioo (-2 : ℝ) 2 := fun t ht ↦
    ⟨by linarith only [hL2, hL, ht.1, ha_eq], by linarith only [hR, hR2, ht.2, hb_eq]⟩
  have hmid_ab : IntervalIntegrable
      (fun t ↦ (stdSemicircleDensity t - stdSemicircleDensity x) / (x - t)) volume a b := by
    have hloc := hasDerivAt_integral_diff_quot_local (a := a) (b := b) (x := x)
      (by linarith only [hL, ha_eq]) (by linarith only [hR, hb_eq])
      (fun t ht ↦ hasDerivAt_stdSemicircleDensity (hsub ht))
      (fun t ht ↦ hasDerivAt_stdSemicircleDensityDeriv (hsub ht))
      (by
        refine continuousOn_const.div ?_ fun t ht ↦ ?_
        · exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.pi * (4 - t ^ 2)).mul
            (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (4 - t ^ 2))).continuousOn
        · have hpos : 0 < 4 - t ^ 2 := by nlinarith only [(hsub ht).1, (hsub ht).2]
          have hsq := Real.sqrt_pos.mpr hpos
          positivity)
    exact hloc.1
  have hLa : IntervalIntegrable
      (fun t ↦ (stdSemicircleDensity t - stdSemicircleDensity x) / (x - t)) volume s_L a :=
    ((continuous_stdSemicircleDensity.continuousOn.sub continuousOn_const).div
      (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ by dsimp; linarith only [ht.2, hL, ha_eq]).intervalIntegrable_of_Icc
        (by linarith only [hL, ha_eq])
  have hbR : IntervalIntegrable
      (fun t ↦ (stdSemicircleDensity t - stdSemicircleDensity x) / (x - t)) volume b s_R :=
    ((continuous_stdSemicircleDensity.continuousOn.sub continuousOn_const).div
      (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ by dsimp; linarith only [ht.1, hR, hb_eq]).intervalIntegrable_of_Icc
        (by linarith only [hR, hb_eq])
  have houter := regHilbert_eq_add_outer hL2 hL hR hR2
    (continuous_stdSemicircleDensity.intervalIntegrable _ _)
    (continuous_stdSemicircleDensity.intervalIntegrable _ _) ((hLa.trans hmid_ab).trans hbR)
  rw [regHilbert_stdSemicircleDensity hx] at houter
  linarith only [houter]

/-- Discrete Dyson/block operator acting on a test profile `(φ, φ', φ'')` at coordinate `k`
(definitionally identical to `BlockScore.discreteOp0`). -/
def blockDiscreteOp {N a K : ℕ} (y : BlockExt N a K → ℝ)
    (φ φ' φ'' : ℝ → ℝ) (u : Fin K → ℝ) (k : Fin K) : ℝ :=
  (N : ℝ) / 2 * φ (u k)
    + ∑ j ∈ Finset.univ.erase k, (φ (u k) - φ (u j)) / (u k - u j) ^ 2
    + ∑ r : BlockExt N a K, φ (u k) / (u k - y r) ^ 2
    - φ' (u k) * (-(N : ℝ) / 2 * u k
        + ∑ j ∈ Finset.univ.erase k, 1 / (u k - u j)
        + ∑ r : BlockExt N a K, 1 / (u k - y r))
    - φ'' (u k)

/-- Definitional expansion of `ProbabilityTheory.blockDiscreteOp`. -/
theorem blockDiscreteOp_def {N a K : ℕ} (y : BlockExt N a K → ℝ)
    (φ φ' φ'' : ℝ → ℝ) (u : Fin K → ℝ) (k : Fin K) :
    blockDiscreteOp y φ φ' φ'' u k =
      (N : ℝ) / 2 * φ (u k)
        + ∑ j ∈ Finset.univ.erase k, (φ (u k) - φ (u j)) / (u k - u j) ^ 2
        + ∑ r : BlockExt N a K, φ (u k) / (u k - y r) ^ 2
        - φ' (u k) * (-(N : ℝ) / 2 * u k
            + ∑ j ∈ Finset.univ.erase k, 1 / (u k - u j)
            + ∑ r : BlockExt N a K, 1 / (u k - y r))
        - φ'' (u k) := (rfl)

@[simp] theorem blockDiscreteOp_zero {N a K : ℕ} (y : BlockExt N a K → ℝ)
    (u : Fin K → ℝ) (k : Fin K) :
    blockDiscreteOp y (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) u k = 0 := by
  simp [blockDiscreteOp_def]

/-- Exact algebraic decomposition of
`blockDiscreteOp y φ φ' φ'' u k - N * continuumOp s_L s_R φ φ' (u k)` for any block
configuration `u` inside `(s_L, s_R) ⊂ [-2, 2]` with merged vector `z = blockMerge h u y`. -/
theorem blockDiscreteOp_sub_continuumOp_eq {N a K : ℕ} (h : a + K ≤ N)
    {s_L s_R : ℝ} (hL2 : -2 ≤ s_L) (hR2 : s_R ≤ 2)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) (k : Fin K)
    (hu_in : ∀ j : Fin K, s_L < u j ∧ u j < s_R)
    (hu_ne : ∀ j : Fin K, j ≠ k → u j ≠ u k)
    (hy_ne : ∀ r : BlockExt N a K, y r ≠ u k)
    (φ φ' φ'' : ℝ → ℝ) :
    let x := u k
    let z := blockMerge h u y
    let S_in := Finset.univ.filter fun m : Fin N ↦ s_L < z m ∧ z m < s_R
    let S_L := Finset.univ.filter fun m : Fin N ↦ z m ≤ s_L
    let S_R := Finset.univ.filter fun m : Fin N ↦ s_R ≤ z m
    let E_in := Finset.univ.filter fun r : BlockExt N a K ↦ s_L < y r ∧ y r < s_R
    blockDiscreteOp y φ φ' φ'' u k - (N : ℝ) * continuumOp s_L s_R φ φ' x =
      (∑ r ∈ E_in, φ (y r) / (x - y r) ^ 2) +
      ((∑ m ∈ S_in.erase (blockIdx h k), quadDiff φ φ' φ'' x (z m)) -
        (N : ℝ) * ∫ t in s_L..s_R, quadDiff φ φ' φ'' x t * stdSemicircleDensity t) +
      φ x * (((∑ m ∈ S_L, 1 / (x - z m) ^ 2) -
          (N : ℝ) * ∫ t in (-2 : ℝ)..s_L, stdSemicircleDensity t / (x - t) ^ 2) +
        ((∑ m ∈ S_R, 1 / (x - z m) ^ 2) -
          (N : ℝ) * ∫ t in s_R..2, stdSemicircleDensity t / (x - t) ^ 2)) -
      φ' x * (((∑ m ∈ S_L, 1 / (x - z m)) -
          (N : ℝ) * ∫ t in (-2 : ℝ)..s_L, stdSemicircleDensity t / (x - t)) +
        ((∑ m ∈ S_R, 1 / (x - z m)) -
          (N : ℝ) * ∫ t in s_R..2, stdSemicircleDensity t / (x - t))) -
      φ'' x := by
  intro x z S_in S_L S_R E_in
  have hxL : s_L < x := (hu_in k).1
  have hxR : x < s_R := (hu_in k).2
  have hLR : s_L < s_R := lt_trans hxL hxR
  let E_L := Finset.univ.filter fun r : BlockExt N a K ↦ y r ≤ s_L
  let E_R := Finset.univ.filter fun r : BlockExt N a K ↦ s_R ≤ y r
  have hdisj_LR : Disjoint E_L E_R := Finset.disjoint_filter.mpr fun r _ h1 h2 ↦
    by linarith only [h1, h2, hLR]
  have hdisj_in : Disjoint (E_L ∪ E_R) E_in := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun r _ h1 h2 ↦ by linarith only [h1, h2.1],
      Finset.disjoint_filter.mpr fun r _ h1 h2 ↦ by linarith only [h1, h2.2]⟩
  have hpart : (Finset.univ : Finset (BlockExt N a K)) = (E_L ∪ E_R) ∪ E_in := by
    ext r
    simp only [E_L, E_R, E_in, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    by_cases h1 : y r ≤ s_L
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : s_R ≤ y r
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
  have hsum_ext : ∀ g : ℝ → ℝ, ∑ r : BlockExt N a K, g (y r) =
      (∑ r ∈ E_L, g (y r)) + (∑ r ∈ E_R, g (y r)) +
        (∑ r ∈ E_in, g (y r)) := fun g ↦ by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj_in, Finset.sum_union hdisj_LR]
  have hSL : ∀ g : ℝ → ℝ, ∑ r ∈ E_L, g (y r) = ∑ m ∈ S_L, g (z m) := fun g ↦
    (sum_blockMerge_exterior h u y hu_in g).1.symm
  have hSR : ∀ g : ℝ → ℝ, ∑ r ∈ E_R, g (y r) = ∑ m ∈ S_R, g (z m) := fun g ↦
    (sum_blockMerge_exterior h u y hu_in g).2.symm
  have hSin := sum_blockMerge_interior_erase h u y hu_in k (quadDiff φ φ' φ'' x)
  have hquad_u : ∑ j ∈ Finset.univ.erase k, quadDiff φ φ' φ'' x (u j) =
      (∑ j ∈ Finset.univ.erase k, (φ x - φ (u j)) / (x - u j) ^ 2) -
        φ' x * (∑ j ∈ Finset.univ.erase k, 1 / (x - u j)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : u j ≠ x := hu_ne j (Finset.ne_of_mem_erase hj)
    have hsub : x - u j ≠ 0 := sub_ne_zero.mpr hne.symm
    rw [quadDiff_of_ne hne]; field_simp [hsub]
  have hquad_y : ∑ r ∈ E_in, quadDiff φ φ' φ'' x (y r) +
      ∑ r ∈ E_in, φ (y r) / (x - y r) ^ 2 =
      (∑ r ∈ E_in, φ x / (x - y r) ^ 2) - φ' x * (∑ r ∈ E_in, 1 / (x - y r)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hne : y r ≠ x := hy_ne r
    have hsub : x - y r ≠ 0 := sub_ne_zero.mpr hne.symm
    rw [quadDiff_of_ne hne]; field_simp [hsub]; ring
  have hqint : ∫ t in s_L..s_R, quadDiff φ φ' φ'' x t * stdSemicircleDensity t =
      ∫ t in s_L..s_R,
        (φ x - φ t - φ' x * (x - t)) * stdSemicircleDensity t / (x - t) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ t ∂volume, t ≠ x := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton x
    filter_upwards [hae] with t ht _
    rw [quadDiff_of_ne ht]; ring
  have h1 := hsum_ext (fun t ↦ φ x / (x - t) ^ 2)
  have h2 := hsum_ext (fun t ↦ 1 / (x - t))
  have h3L : ∑ r ∈ E_L, φ x / (x - y r) ^ 2 = φ x * ∑ m ∈ S_L, 1 / (x - z m) ^ 2 := by
    rw [hSL (fun t ↦ φ x / (x - t) ^ 2), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have h3R : ∑ r ∈ E_R, φ x / (x - y r) ^ 2 = φ x * ∑ m ∈ S_R, 1 / (x - z m) ^ 2 := by
    rw [hSR (fun t ↦ φ x / (x - t) ^ 2), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have h4L : ∑ r ∈ E_L, 1 / (x - y r) = ∑ m ∈ S_L, 1 / (x - z m) :=
    hSL (fun t ↦ 1 / (x - t))
  have h4R : ∑ r ∈ E_R, 1 / (x - y r) = ∑ m ∈ S_R, 1 / (x - z m) :=
    hSR (fun t ↦ 1 / (x - t))
  rw [blockDiscreteOp_def, continuumOp_def,
    regHilbert_stdSemicircleDensity_window hL2 hxL hxR hR2, hqint]
  change (N : ℝ) / 2 * φ x + _ + _ - φ' x * (-(N : ℝ) / 2 * x + _ + _) - φ'' x - _ = _
  rw [h1, h2, h3L, h3R, h4L, h4R]
  have hSin' : ∑ m ∈ S_in.erase (blockIdx h k), quadDiff φ φ' φ'' x (z m) =
      (∑ j ∈ Finset.univ.erase k, quadDiff φ φ' φ'' x (u j)) +
        ∑ r ∈ E_in, quadDiff φ φ' φ'' x (y r) := hSin
  linarith only [hSin', hquad_u, hquad_y]

/-! ### 2. Elementary interval-integral bounds for singular kernels -/

private lemma integral_inv_cube_left_le {a b x : ℝ} (hab : a ≤ b) (hbx : b < x) :
    ∫ t in a..b, 1 / (x - t) ^ 3 ≤ 1 / (2 * (x - b) ^ 2) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (x - t) ^ 3) volume a b :=
    (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 3)
      fun t ht ↦ pow_ne_zero 3 (by dsimp; linarith only [ht.2, hbx])).intervalIntegrable_of_Icc
        hab
  have hftc : ∫ t in a..b, 1 / (x - t) ^ 3 =
      1 / (2 * (x - b) ^ 2) - 1 / (2 * (x - a) ^ 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ 1 / (2 * (x - r) ^ 2)) ?_ hint
    intro t ht; rw [uIcc_of_le hab] at ht
    have hne : x - t ≠ 0 := by linarith only [ht.2, hbx]
    have hd : HasDerivAt (fun r : ℝ ↦ x - r) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    have hsq : HasDerivAt (fun r : ℝ ↦ 2 * (x - r) ^ 2) (-4 * (x - t)) t :=
      ((hd.fun_pow 2).const_mul 2).congr_deriv (by norm_num; ring)
    refine ((hasDerivAt_const t (1 : ℝ)).div hsq
      (by positivity : 2 * (x - t) ^ 2 ≠ 0)).congr_deriv ?_
    field_simp [hne]; ring
  rw [hftc]
  have hnn : 0 ≤ 1 / (2 * (x - a) ^ 2) := by positivity
  linarith only [hnn]

private lemma integral_inv_sq_left_le {a b x : ℝ} (hab : a ≤ b) (hbx : b < x) :
    ∫ t in a..b, 1 / (x - t) ^ 2 ≤ 1 / (x - b) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (x - t) ^ 2) volume a b :=
    (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith only [ht.2, hbx])).intervalIntegrable_of_Icc
        hab
  have hftc : ∫ t in a..b, 1 / (x - t) ^ 2 = 1 / (x - b) - 1 / (x - a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ 1 / (x - r)) ?_ hint
    intro t ht; rw [uIcc_of_le hab] at ht
    have hne : x - t ≠ 0 := by linarith only [ht.2, hbx]
    have hd : HasDerivAt (fun r : ℝ ↦ x - r) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    exact ((hasDerivAt_const t (1 : ℝ)).div hd hne).congr_deriv (by ring)
  rw [hftc]
  have hnn : 0 ≤ 1 / (x - a) := div_nonneg zero_le_one (by linarith only [hab, hbx])
  linarith only [hnn]

private lemma integral_inv_left_le {a b p : ℝ} (hpa : p < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / (t - p) = Real.log ((b - p) / (a - p)) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (t - p)) volume a b :=
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      fun t ht ↦ by dsimp; linarith only [ht.1, hpa]).intervalIntegrable_of_Icc hab
  have hftc : ∫ t in a..b, 1 / (t - p) = Real.log (b - p) - Real.log (a - p) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ Real.log (r - p)) ?_ hint
    intro t ht; rw [uIcc_of_le hab] at ht
    have hpos : 0 < t - p := by linarith only [ht.1, hpa]
    exact (((hasDerivAt_id t).sub_const p).log hpos.ne').congr_deriv (by
      rw [show (1 : ℝ) / (id t - p) = 1 / (t - p) by rfl])
  rw [hftc, Real.log_div (by linarith only [hpa, hab]) (sub_pos.mpr hpa).ne']

private lemma integral_inv_dist_mul_sq_left_le {p_L p_R s_L x L_0 : ℝ}
    (hpL : p_L < s_L) (hL0 : 0 < L_0) (hsL_L0 : L_0 ≤ s_L - p_L)
    (hxR : x < p_R) (hspan : x - p_L ≤ 4)
    (hsL_x : s_L ≤ x - min (x - p_L) (p_R - x) / 8) :
    let D := min (x - p_L) (p_R - x)
    ∫ t in s_L..(x - D / 8), 1 / (min (t - p_L) (p_R - t) * (x - t) ^ 2) ≤
      (16 + 4 * max 0 (Real.log (4 / L_0))) / D ^ 2 := by
  intro D
  have hxL : p_L < x := by
    by_contra hle; push Not at hle
    have hD_eq : D = x - p_L := min_eq_left (by linarith only [hle, hxR])
    linarith only [hpL, hsL_x, hD_eq, hle]
  have hD : 0 < D := lt_min (sub_pos.mpr hxL) (sub_pos.mpr hxR)
  have hD_L : D ≤ x - p_L := min_le_left _ _
  have hD_R : D ≤ p_R - x := min_le_right _ _
  have hcont : ∀ {a b : ℝ}, s_L ≤ a → a ≤ b → b ≤ x - D / 8 →
      IntervalIntegrable
        (fun t : ℝ ↦ 1 / (min (t - p_L) (p_R - t) * (x - t) ^ 2)) volume a b := by
    intro a b ha hab hb
    refine (continuousOn_const.div ?_ fun t ht ↦ ?_).intervalIntegrable_of_Icc hab
    · exact (by fun_prop : Continuous fun t : ℝ ↦
        min (t - p_L) (p_R - t) * (x - t) ^ 2).continuousOn
    · have h1 : 0 < t - p_L := by linarith only [hpL, ha, ht.1]
      have h2 : 0 < p_R - t := by linarith only [hxR, hb, ht.2, hD]
      have h3 : 0 < x - t := by linarith only [hb, ht.2, hD]
      exact mul_ne_zero (lt_min h1 h2).ne' (pow_ne_zero 2 h3.ne')
  set mid := (p_L + x) / 2 with hmid_eq
  by_cases hcase : mid ≤ s_L
  · have hi_rhs : IntervalIntegrable (fun t : ℝ ↦ (2 / D) * (1 / (x - t) ^ 2)) volume s_L
        (x - D / 8) :=
      ((continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
        fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith only [ht.2, hD])).intervalIntegrable_of_Icc
        hsL_x).const_mul (2 / D)
    calc ∫ t in s_L..(x - D / 8), 1 / (min (t - p_L) (p_R - t) * (x - t) ^ 2)
        ≤ ∫ t in s_L..(x - D / 8), (2 / D) * (1 / (x - t) ^ 2) := by
          refine intervalIntegral.integral_mono_on hsL_x (hcont le_rfl hsL_x le_rfl) hi_rhs
            fun t ht ↦ ?_
          have h1 : D / 2 ≤ t - p_L := by linarith only [hcase, ht.1, hD_L, hmid_eq]
          have h2 : D / 2 ≤ p_R - t := by linarith only [ht.2, hD, hD_R]
          have hmin : D / 2 ≤ min (t - p_L) (p_R - t) := le_min h1 h2
          have hxt : 0 < (x - t) ^ 2 := sq_pos_of_pos (by linarith only [ht.2, hD])
          calc 1 / (min (t - p_L) (p_R - t) * (x - t) ^ 2)
              ≤ 1 / ((D / 2) * (x - t) ^ 2) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity)
                  (mul_le_mul_of_nonneg_right hmin hxt.le)
            _ = (2 / D) * (1 / (x - t) ^ 2) := by
                field_simp [hD.ne', (by linarith only [ht.2, hD] : x - t ≠ 0)]
      _ = (2 / D) * ∫ t in s_L..(x - D / 8), 1 / (x - t) ^ 2 :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (2 / D) * (1 / (x - (x - D / 8))) := mul_le_mul_of_nonneg_left
          (integral_inv_sq_left_le hsL_x (by linarith only [hD])) (by positivity)
      _ = 16 / D ^ 2 := by field_simp [hD.ne']; ring
      _ ≤ (16 + 4 * max 0 (Real.log (4 / L_0))) / D ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg D)
          have := le_max_left (0 : ℝ) (Real.log (4 / L_0))
          linarith only [this]
  · push Not at hcase
    have hmid_le : mid ≤ x - D / 8 := by linarith only [hD_L, hD, hmid_eq]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont le_rfl hcase.le hmid_le) (hcont hcase.le hmid_le le_rfl)).symm
    have hleft : ∫ t in s_L..mid, 1 / (min (t - p_L) (p_R - t) * (x - t) ^ 2) ≤
        4 * max 0 (Real.log (4 / L_0)) / D ^ 2 := by
      have hi1 : IntervalIntegrable
          (fun t : ℝ ↦ (4 / D ^ 2) * (1 / (t - p_L))) volume s_L mid :=
        ((continuousOn_const.div (continuousOn_id.sub continuousOn_const)
          fun t ht ↦ by dsimp; linarith only [ht.1, hpL]).intervalIntegrable_of_Icc
          hcase.le).const_mul (4 / D ^ 2)
      have hlog_le : Real.log ((mid - p_L) / (s_L - p_L)) ≤ max 0 (Real.log (4 / L_0)) := by
        refine (Real.log_le_log (div_pos (by linarith only [hxL, hmid_eq])
          (sub_pos.mpr hpL)) ?_).trans (le_max_right _ _)
        have h1 : mid - p_L ≤ 4 := by linarith only [hspan, hxL, hmid_eq]
        exact div_le_div₀ (by norm_num) h1 hL0 hsL_L0
      calc ∫ t in s_L..mid, 1 / (min (t - p_L) (p_R - t) * (x - t) ^ 2)
          ≤ ∫ t in s_L..mid, (4 / D ^ 2) * (1 / (t - p_L)) := by
            refine intervalIntegral.integral_mono_on hcase.le (hcont le_rfl hcase.le hmid_le) hi1
              fun t ht ↦ ?_
            have htL : 0 < t - p_L := by linarith only [hpL, ht.1]
            have hle_R : t - p_L ≤ p_R - t := by
              linarith only [ht.2, hxR, hmid_eq]
            have hmin_eq : min (t - p_L) (p_R - t) = t - p_L := min_eq_left hle_R
            have hxt : D / 2 ≤ x - t := by linarith only [ht.2, hD_L, hmid_eq]
            have hsq : (D / 2) ^ 2 ≤ (x - t) ^ 2 := by nlinarith only [hD, hxt]
            rw [hmin_eq]
            calc 1 / ((t - p_L) * (x - t) ^ 2)
                ≤ 1 / ((t - p_L) * (D / 2) ^ 2) :=
                  div_le_div_of_nonneg_left zero_le_one (by positivity)
                    (mul_le_mul_of_nonneg_left hsq htL.le)
              _ = (4 / D ^ 2) * (1 / (t - p_L)) := by field_simp [htL.ne', hD.ne']; ring
        _ = (4 / D ^ 2) * ∫ t in s_L..mid, 1 / (t - p_L) :=
            intervalIntegral.integral_const_mul _ _
        _ = (4 / D ^ 2) * Real.log ((mid - p_L) / (s_L - p_L)) := by
            rw [integral_inv_left_le hpL hcase.le]
        _ ≤ (4 / D ^ 2) * max 0 (Real.log (4 / L_0)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 4 * max 0 (Real.log (4 / L_0)) / D ^ 2 := by ring
    have hright : ∫ t in mid..(x - D / 8), 1 / (min (t - p_L) (p_R - t) * (x - t) ^ 2) ≤
        16 / D ^ 2 := by
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ (2 / D) * (1 / (x - t) ^ 2)) volume mid
          (x - D / 8) :=
        ((continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
          fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith only [ht.2, hD])).intervalIntegrable_of_Icc
          hmid_le).const_mul (2 / D)
      calc ∫ t in mid..(x - D / 8), 1 / (min (t - p_L) (p_R - t) * (x - t) ^ 2)
          ≤ ∫ t in mid..(x - D / 8), (2 / D) * (1 / (x - t) ^ 2) := by
            refine intervalIntegral.integral_mono_on hmid_le (hcont hcase.le hmid_le le_rfl) hi2
              fun t ht ↦ ?_
            have h1 : D / 2 ≤ t - p_L := by linarith only [ht.1, hD_L, hmid_eq]
            have h2 : D / 2 ≤ p_R - t := by linarith only [ht.2, hD, hD_R]
            have hmin : D / 2 ≤ min (t - p_L) (p_R - t) := le_min h1 h2
            have hxt : 0 < (x - t) ^ 2 := sq_pos_of_pos (by linarith only [ht.2, hD])
            calc 1 / (min (t - p_L) (p_R - t) * (x - t) ^ 2)
                ≤ 1 / ((D / 2) * (x - t) ^ 2) :=
                  div_le_div_of_nonneg_left zero_le_one (by positivity)
                    (mul_le_mul_of_nonneg_right hmin hxt.le)
              _ = (2 / D) * (1 / (x - t) ^ 2) := by
                  field_simp [hD.ne', (by linarith only [ht.2, hD] : x - t ≠ 0)]
        _ = (2 / D) * ∫ t in mid..(x - D / 8), 1 / (x - t) ^ 2 :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (2 / D) * (1 / (x - (x - D / 8))) := mul_le_mul_of_nonneg_left
            (integral_inv_sq_left_le hmid_le (by linarith only [hD])) (by positivity)
        _ = 16 / D ^ 2 := by field_simp [hD.ne']; ring
    rw [hsplit]
    calc _ ≤ 4 * max 0 (Real.log (4 / L_0)) / D ^ 2 + 16 / D ^ 2 := add_le_add hleft hright
      _ = (16 + 4 * max 0 (Real.log (4 / L_0))) / D ^ 2 := by ring

/-- Integrated kernel bound on the left far region `[s_L, x - D / 8]` multiplied by `ρ`. -/
private lemma integral_far_left_kernel_le {p_L p_R s_L x L_0 M₀ M₁ : ℝ}
    (hpL : p_L < s_L) (hL0 : 0 < L_0) (hsL_L0 : L_0 ≤ s_L - p_L)
    (hxR : x < p_R) (hspan : x - p_L ≤ 4) (hM0 : 0 ≤ M₀) (hM1 : 0 ≤ M₁)
    (hsL_x : s_L ≤ x - min (x - p_L) (p_R - x) / 8) :
    let D := min (x - p_L) (p_R - x)
    let K : ℝ → ℝ := fun t ↦
      32 * M₀ / (x - t) ^ 3 + 4 * M₁ / (D * (x - t) ^ 2) +
        8 * M₁ / (min (t - p_L) (p_R - t) * (x - t) ^ 2)
    ∫ t in s_L..(x - D / 8), K t * stdSemicircleDensity t ≤
      (1 / Real.pi) * ((1024 * M₀ +
        (160 + 32 * max 0 (Real.log (4 / L_0))) * M₁) / D ^ 2) := by
  intro D K
  have hxL : p_L < x := by
    by_contra hle; push Not at hle
    have hD_eq : D = x - p_L := min_eq_left (by linarith only [hle, hxR])
    linarith only [hpL, hsL_x, hD_eq, hle]
  have hD : 0 < D := lt_min (sub_pos.mpr hxL) (sub_pos.mpr hxR)
  have hbx : x - D / 8 < x := by linarith only [hD]
  have hc1 : ContinuousOn (fun t : ℝ ↦ 1 / (x - t) ^ 3) (Icc s_L (x - D / 8)) :=
    continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 3)
      fun t ht ↦ pow_ne_zero 3 (by dsimp; linarith only [ht.2, hbx])
  have hc2 : ContinuousOn (fun t : ℝ ↦ 1 / (x - t) ^ 2) (Icc s_L (x - D / 8)) :=
    continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith only [ht.2, hbx])
  have hc3 : ContinuousOn (fun t : ℝ ↦ 1 / (min (t - p_L) (p_R - t) * (x - t) ^ 2))
      (Icc s_L (x - D / 8)) := by
    refine continuousOn_const.div ?_ fun t ht ↦ ?_
    · exact (by fun_prop : Continuous fun t : ℝ ↦
        min (t - p_L) (p_R - t) * (x - t) ^ 2).continuousOn
    · have h1 : 0 < t - p_L := by linarith only [hpL, ht.1]
      have h2 : 0 < p_R - t := by linarith only [hxR, ht.2, hD]
      have h3 : 0 < x - t := by linarith only [ht.2, hbx]
      exact mul_ne_zero (lt_min h1 h2).ne' (pow_ne_zero 2 h3.ne')
  have hi1 : IntervalIntegrable _ volume _ _ := hc1.intervalIntegrable_of_Icc hsL_x
  have hi2 : IntervalIntegrable _ volume _ _ := hc2.intervalIntegrable_of_Icc hsL_x
  have hi3 : IntervalIntegrable _ volume _ _ := hc3.intervalIntegrable_of_Icc hsL_x
  have hK_eq : K = fun t ↦ (32 * M₀) * (1 / (x - t) ^ 3) +
      (4 * M₁ / D) * (1 / (x - t) ^ 2) +
      (8 * M₁) * (1 / (min (t - p_L) (p_R - t) * (x - t) ^ 2)) := by
    ext t; dsimp only [K]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hK_int : IntervalIntegrable K volume s_L (x - D / 8) := by
    rw [hK_eq]
    exact ((hi1.const_mul _).add (hi2.const_mul _)).add (hi3.const_mul _)
  have hK_cont : ContinuousOn K (Icc s_L (x - D / 8)) := by
    rw [hK_eq]
    exact ((continuousOn_const.mul hc1).add (continuousOn_const.mul hc2)).add
      (continuousOn_const.mul hc3)
  have hK_nn : ∀ t ∈ Icc s_L (x - D / 8), 0 ≤ K t := fun t ht ↦ by
    dsimp only [K]
    have h1 : 0 < x - t := by linarith only [ht.2, hbx]
    have h2 : 0 < min (t - p_L) (p_R - t) :=
      lt_min (by linarith only [hpL, ht.1]) (by linarith only [hxR, ht.2, hD])
    positivity
  have hρ_le : ∫ t in s_L..(x - D / 8), K t * stdSemicircleDensity t ≤
      (1 / Real.pi) * ∫ t in s_L..(x - D / 8), K t := by
    calc ∫ t in s_L..(x - D / 8), K t * stdSemicircleDensity t
        ≤ ∫ t in s_L..(x - D / 8), (1 / Real.pi) * K t := by
          refine intervalIntegral.integral_mono_on hsL_x
            ((hK_cont.mul continuous_stdSemicircleDensity.continuousOn).intervalIntegrable_of_Icc
              hsL_x)
            (hK_int.const_mul _) fun t ht ↦ ?_
          rw [mul_comm (1 / Real.pi), one_div]
          exact mul_le_mul_of_nonneg_left (stdSemicircleDensity_le_inv_pi t) (hK_nn t ht)
      _ = (1 / Real.pi) * ∫ t in s_L..(x - D / 8), K t := intervalIntegral.integral_const_mul _ _
  have hI1 : ∫ t in s_L..(x - D / 8), 1 / (x - t) ^ 3 ≤ 32 / D ^ 2 := by
    have h := integral_inv_cube_left_le hsL_x hbx
    rwa [show 1 / (2 * (x - (x - D / 8)) ^ 2) = 32 / D ^ 2 by field_simp [hD.ne']; ring] at h
  have hI2 : ∫ t in s_L..(x - D / 8), 1 / (x - t) ^ 2 ≤ 8 / D := by
    have h := integral_inv_sq_left_le hsL_x hbx
    rwa [show 1 / (x - (x - D / 8)) = 8 / D by field_simp [hD.ne']; ring] at h
  have hI3 := integral_inv_dist_mul_sq_left_le hpL hL0 hsL_L0 hxR hspan hsL_x
  have hsum : ∫ t in s_L..(x - D / 8), K t ≤
      (1024 * M₀ + (160 + 32 * max 0 (Real.log (4 / L_0))) * M₁) / D ^ 2 := by
    rw [hK_eq, intervalIntegral.integral_add ((hi1.const_mul _).add (hi2.const_mul _))
        (hi3.const_mul _),
      intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have t1 : (32 * M₀) * ∫ t in s_L..(x - D / 8), 1 / (x - t) ^ 3 ≤ 1024 * M₀ / D ^ 2 := by
      calc (32 * M₀) * _ ≤ (32 * M₀) * (32 / D ^ 2) :=
            mul_le_mul_of_nonneg_left hI1 (by positivity)
        _ = 1024 * M₀ / D ^ 2 := by ring
    have t2 : (4 * M₁ / D) * ∫ t in s_L..(x - D / 8), 1 / (x - t) ^ 2 ≤
        32 * M₁ / D ^ 2 := by
      calc (4 * M₁ / D) * _ ≤ (4 * M₁ / D) * (8 / D) :=
            mul_le_mul_of_nonneg_left hI2 (by positivity)
        _ = 32 * M₁ / D ^ 2 := by ring
    have t3 : (8 * M₁) * ∫ t in s_L..(x - D / 8),
        1 / (min (t - p_L) (p_R - t) * (x - t) ^ 2) ≤
        (128 + 32 * max 0 (Real.log (4 / L_0))) * M₁ / D ^ 2 := by
      calc (8 * M₁) * _ ≤ (8 * M₁) * ((16 + 4 * max 0 (Real.log (4 / L_0))) / D ^ 2) :=
            mul_le_mul_of_nonneg_left hI3 (by positivity)
        _ = (128 + 32 * max 0 (Real.log (4 / L_0))) * M₁ / D ^ 2 := by ring
    linarith only [t1, t2, t3, show 1024 * M₀ / D ^ 2 + 32 * M₁ / D ^ 2 +
      (128 + 32 * max 0 (Real.log (4 / L_0))) * M₁ / D ^ 2 =
      (1024 * M₀ + (160 + 32 * max 0 (Real.log (4 / L_0))) * M₁) / D ^ 2 by ring]
  exact hρ_le.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

/-- Right-side integrated kernel bound on `[x + D / 8, s_R]` by exact reflection `t ↦ -t`. -/
private lemma integral_far_right_kernel_le {p_L p_R s_R x L_0 M₀ M₁ : ℝ}
    (hpR : s_R < p_R) (hL0 : 0 < L_0) (hsR_L0 : L_0 ≤ p_R - s_R)
    (hxL : p_L < x) (hspan : p_R - x ≤ 4) (hM0 : 0 ≤ M₀) (hM1 : 0 ≤ M₁)
    (hsR_x : x + min (x - p_L) (p_R - x) / 8 ≤ s_R) :
    let D := min (x - p_L) (p_R - x)
    let K : ℝ → ℝ := fun t ↦
      32 * M₀ / (t - x) ^ 3 + 4 * M₁ / (D * (t - x) ^ 2) +
        8 * M₁ / (min (t - p_L) (p_R - t) * (t - x) ^ 2)
    ∫ t in (x + D / 8)..s_R, K t * stdSemicircleDensity t ≤
      (1 / Real.pi) * ((1024 * M₀ +
        (160 + 32 * max 0 (Real.log (4 / L_0))) * M₁) / D ^ 2) := by
  intro D K
  have hD_eq : min (-x - -p_R) (-p_L - -x) = D := by
    rw [show -x - -p_R = p_R - x by ring, show -p_L - -x = x - p_L by ring, min_comm]
  have h1 := integral_far_left_kernel_le (p_L := -p_R) (p_R := -p_L) (s_L := -s_R) (x := -x)
    (by linarith only [hpR]) hL0 (by linarith only [hsR_L0]) (by linarith only [hxL])
    (by linarith only [hspan]) hM0 hM1 (by rw [hD_eq]; linarith only [hsR_x])
  rw [hD_eq] at h1
  have heq : ∫ t in (x + D / 8)..s_R, K t * stdSemicircleDensity t =
      ∫ u in (-s_R)..(-x - D / 8),
        (32 * M₀ / (-x - u) ^ 3 + 4 * M₁ / (D * (-x - u) ^ 2) +
          8 * M₁ / (min (u - -p_R) (-p_L - u) * (-x - u) ^ 2)) * stdSemicircleDensity u := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ ↦
        (32 * M₀ / (-x - u) ^ 3 + 4 * M₁ / (D * (-x - u) ^ 2) +
          8 * M₁ / (min (u - -p_R) (-p_L - u) * (-x - u) ^ 2)) * stdSemicircleDensity u)
      (a := x + D / 8) (b := s_R)
    rw [show -(x + D / 8) = -x - D / 8 by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hρ : stdSemicircleDensity (-t) = stdSemicircleDensity t := by
      rw [stdSemicircleDensity_def, stdSemicircleDensity_def, neg_sq]
    have hmin : min (-t - -p_R) (-p_L - -t) = min (t - p_L) (p_R - t) := by
      rw [show -t - -p_R = p_R - t by ring, show -p_L - -t = t - p_L by ring, min_comm]
    dsimp only [K]
    rw [hρ, hmin, show -x - -t = t - x by ring]
  rwa [heq]

/-- Cardinality of cells `m ∈ S` whose interval `[q_m, q_{m+1}]` lies inside `[a, b]` is at most
`(N / π) * (b - a)`. -/
private lemma card_cells_in_Icc_le {N : ℕ} (hN : 1 ≤ N) (S : Finset (Fin N)) {a b : ℝ}
    (hab : a ≤ b)
    (hsub : ∀ m ∈ S, a ≤ semicircleCell N m.val ∧ semicircleCell N (m.val + 1) ≤ b) :
    (S.card : ℝ) ≤ (N : ℝ) * (b - a) / Real.pi := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : (S.card : ℝ) / (N : ℝ) ≤ ∫ t in a..b, stdSemicircleDensity t := by
    have h1 : (S.card : ℝ) / (N : ℝ) =
        ∑ m ∈ S, ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          stdSemicircleDensity t := by
      rw [Finset.sum_congr rfl fun m _ ↦ integral_stdSemicircleDensity_cell m,
        Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1]
    exact sum_integral_cell_le_integral hN S hab
      (continuous_stdSemicircleDensity.intervalIntegrable _ _)
      (fun t _ ↦ stdSemicircleDensity_nonneg t) hsub
  have hint : ∫ t in a..b, stdSemicircleDensity t ≤ (b - a) / Real.pi := by
    calc ∫ t in a..b, stdSemicircleDensity t
        ≤ ∫ _t in a..b, Real.pi⁻¹ :=
          intervalIntegral.integral_mono_on hab
            (continuous_stdSemicircleDensity.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ ↦ stdSemicircleDensity_le_inv_pi t
      _ = (b - a) * Real.pi⁻¹ := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = (b - a) / Real.pi := by rw [div_eq_mul_inv]
  have hle := hsum.trans hint
  calc (S.card : ℝ) = (N : ℝ) * ((S.card : ℝ) / (N : ℝ)) := by field_simp [hN_pos.ne']
    _ ≤ (N : ℝ) * ((b - a) / Real.pi) := mul_le_mul_of_nonneg_left hle hN_pos.le
    _ = (N : ℝ) * (b - a) / Real.pi := by ring

/-- Pointwise far bound on `|quadDiff x t|` when `|x - t| ≥ D / 8`. -/
private lemma abs_quadDiff_far_pointwise {φ φ' φ'' : ℝ → ℝ}
    {p_L p_R s_L s_R x t M₀ M₁ : ℝ}
    (hx : x ∈ Icc s_L s_R) (ht : t ∈ Icc s_L s_R) (hM0 : 0 ≤ M₀) (hM1 : 0 ≤ M₁)
    (hxL : p_L < x) (hxR : x < p_R)
    (hbd0 : ∀ r ∈ Icc s_L s_R, |φ r| ≤ M₀)
    (hbd1 : ∀ r ∈ Icc s_L s_R, |φ' r| ≤ M₁ / min (r - p_L) (p_R - r))
    (hsep : min (x - p_L) (p_R - x) / 8 ≤ |x - t|) :
    |quadDiff φ φ' φ'' x t| ≤ (128 * M₀ + 8 * M₁) / min (x - p_L) (p_R - x) ^ 2 := by
  set D := min (x - p_L) (p_R - x)
  have hD : 0 < D := lt_min (sub_pos.mpr hxL) (sub_pos.mpr hxR)
  have hxt_pos : 0 < |x - t| := lt_of_lt_of_le (by positivity) hsep
  have htx : t ≠ x := fun h ↦ by subst h; simp at hxt_pos
  have hne : x - t ≠ 0 := sub_ne_zero.mpr htx.symm
  rw [quadDiff_of_ne htx, show (φ x - φ t - φ' x * (x - t)) / (x - t) ^ 2 =
      (φ x - φ t) / (x - t) ^ 2 - φ' x / (x - t) by field_simp [hne]]
  have h1 : |(φ x - φ t) / (x - t) ^ 2| ≤ 128 * M₀ / D ^ 2 := by
    rw [abs_div, abs_pow, sq_abs]
    have hnum : |φ x - φ t| ≤ 2 * M₀ := by
      have := abs_sub (φ x) (φ t); linarith only [this, hbd0 x hx, hbd0 t ht]
    have hden : (D / 8) ^ 2 ≤ (x - t) ^ 2 := by
      rw [← sq_abs (x - t)]; exact pow_le_pow_left₀ (by positivity) hsep 2
    calc |φ x - φ t| / (x - t) ^ 2 ≤ (2 * M₀) / (D / 8) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 128 * M₀ / D ^ 2 := by ring
  have h2 : |φ' x / (x - t)| ≤ 8 * M₁ / D ^ 2 := by
    rw [abs_div]
    calc |φ' x| / |x - t| ≤ (M₁ / D) / (D / 8) :=
          div_le_div₀ (by positivity) (hbd1 x hx) (by positivity) hsep
      _ = 8 * M₁ / D ^ 2 := by ring
  calc |(φ x - φ t) / (x - t) ^ 2 - φ' x / (x - t)|
      ≤ |(φ x - φ t) / (x - t) ^ 2| + |φ' x / (x - t)| := abs_sub _ _
    _ ≤ 128 * M₀ / D ^ 2 + 8 * M₁ / D ^ 2 := add_le_add h1 h2
    _ = (128 * M₀ + 8 * M₁) / D ^ 2 := by ring

/-- Pointwise far bound on `|quadDiff x zm - quadDiff x t|` via the Mean Value Theorem on
`quadDiff`, used for both left and right far matched cells. -/
private lemma abs_quadDiff_sub_far_le {φ φ' φ'' : ℝ → ℝ}
    {p_L p_R s_L s_R x zm t L_0 R M₀ M₁ : ℝ}
    (hL0 : 0 < L_0) (hM0 : 0 ≤ M₀) (hM1 : 0 ≤ M₁)
    (hpL : p_L + L_0 ≤ s_L) (hpR : s_R + L_0 ≤ p_R) (hRL : R ≤ L_0 / 16)
    (hxL : p_L < x) (hxR : x < p_R) (hRD : R ≤ min (x - p_L) (p_R - x) / 16)
    (hx : x ∈ Icc s_L s_R) (hzm : zm ∈ Icc s_L s_R) (ht : t ∈ Icc s_L s_R)
    (hdist : |zm - t| ≤ R) (hfar : min (x - p_L) (p_R - x) / 8 ≤ |x - t|)
    (hφ : ∀ r ∈ Icc s_L s_R, HasDerivAt φ (φ' r) r)
    (hbd0 : ∀ r ∈ Icc s_L s_R, |φ r| ≤ M₀)
    (hbd1 : ∀ r ∈ Icc s_L s_R, |φ' r| ≤ M₁ / min (r - p_L) (p_R - r)) :
    let D := min (x - p_L) (p_R - x)
    |quadDiff φ φ' φ'' x zm - quadDiff φ φ' φ'' x t| ≤
      R * (32 * M₀ / |x - t| ^ 3 + 4 * M₁ / (D * |x - t| ^ 2) +
        8 * M₁ / (min (t - p_L) (p_R - t) * |x - t| ^ 2)) := by
  intro D
  have hR_nn : 0 ≤ R := (abs_nonneg _).trans hdist
  have hD : 0 < D := lt_min (sub_pos.mpr hxL) (sub_pos.mpr hxR)
  have hxt_pos : 0 < |x - t| := lt_of_lt_of_le (by positivity) hfar
  have hd_t : L_0 ≤ min (t - p_L) (p_R - t) :=
    le_min (by linarith only [hpL, ht.1]) (by linarith only [hpR, ht.2])
  set C := 32 * M₀ / |x - t| ^ 3 + 4 * M₁ / (D * |x - t| ^ 2) +
    8 * M₁ / (min (t - p_L) (p_R - t) * |x - t| ^ 2)
  have hC_nn : 0 ≤ C := by
    have : 0 < min (t - p_L) (p_R - t) := lt_of_lt_of_le hL0 hd_t
    dsimp only [C]; positivity
  by_cases heq : zm = t
  · rw [heq, sub_self, abs_zero]
    exact mul_nonneg hR_nn hC_nn
  · have hmvt : ∀ {a b : ℝ}, a < b →
        (∀ r ∈ Icc a b, r ∈ Icc s_L s_R ∧ |r - t| ≤ R) →
        |quadDiff φ φ' φ'' x b - quadDiff φ φ' φ'' x a| ≤ C * (b - a) := by
      intro a b hab hsub
      have hderiv : ∀ r ∈ Icc a b,
          HasDerivAt (quadDiff φ φ' φ'' x) (quadDiffDeriv φ φ' x r) r ∧
          |quadDiffDeriv φ φ' x r| ≤ C := by
        intro r hr
        have ⟨hr_in, hr_dist⟩ := hsub r hr
        have hxr_ge : |x - t| / 2 ≤ |x - r| := by
          have htri : |x - t| ≤ |x - r| + |r - t| := by
            simpa [sub_add_sub_cancel] using abs_sub_le x r t
          have hR_half : R ≤ |x - t| / 2 := by linarith only [hRD, hfar]
          linarith only [htri, hr_dist, hR_half]
        have hxr_pos : 0 < |x - r| := lt_of_lt_of_le (by positivity) hxr_ge
        have hrx : r ≠ x := fun h ↦ by subst h; simp at hxr_pos
        have hdt_r : min (t - p_L) (p_R - t) / 2 ≤ min (r - p_L) (p_R - r) := by
          have ha_r := abs_le.mp hr_dist
          have h1 : (t - p_L) - R ≤ r - p_L := by linarith only [ha_r.1]
          have h2 : (p_R - t) - R ≤ p_R - r := by linarith only [ha_r.2]
          have hR_le : R ≤ min (t - p_L) (p_R - t) / 2 := by linarith only [hRL, hd_t, hL0]
          exact le_min (by linarith only [h1, hR_le, min_le_left (t - p_L) (p_R - t)])
            (by linarith only [h2, hR_le, min_le_right (t - p_L) (p_R - t)])
        have hdp_pos : 0 < min (t - p_L) (p_R - t) := lt_of_lt_of_le hL0 hd_t
        have hbd := abs_quadDiffDeriv_far_le (φ := φ) (φ' := φ') hrx
        have ht1 : 2 * |φ x - φ r| / |x - r| ^ 3 ≤ 32 * M₀ / |x - t| ^ 3 := by
          have hnum : 2 * |φ x - φ r| ≤ 4 * M₀ := by
            have := abs_sub (φ x) (φ r)
            linarith only [this, hbd0 x hx, hbd0 r hr_in]
          have hden : (|x - t| / 2) ^ 3 ≤ |x - r| ^ 3 :=
            pow_le_pow_left₀ (by positivity) hxr_ge 3
          calc 2 * |φ x - φ r| / |x - r| ^ 3 ≤ (4 * M₀) / (|x - t| / 2) ^ 3 :=
                div_le_div₀ (by positivity) hnum (by positivity) hden
            _ = 32 * M₀ / |x - t| ^ 3 := by ring
        have ht2 : |φ' x| / (x - r) ^ 2 ≤ 4 * M₁ / (D * |x - t| ^ 2) := by
          rw [← sq_abs (x - r)]
          have hden : (|x - t| / 2) ^ 2 ≤ |x - r| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hxr_ge 2
          calc |φ' x| / |x - r| ^ 2 ≤ (M₁ / D) / (|x - t| / 2) ^ 2 :=
                div_le_div₀ (by positivity) (hbd1 x hx) (by positivity) hden
            _ = 4 * M₁ / (D * |x - t| ^ 2) := by ring
        have ht3 : |φ' r| / (x - r) ^ 2 ≤
            8 * M₁ / (min (t - p_L) (p_R - t) * |x - t| ^ 2) := by
          rw [← sq_abs (x - r)]
          have hφ'r : |φ' r| ≤ 2 * M₁ / min (t - p_L) (p_R - t) := by
            calc |φ' r| ≤ M₁ / min (r - p_L) (p_R - r) := hbd1 r hr_in
              _ ≤ M₁ / (min (t - p_L) (p_R - t) / 2) :=
                  div_le_div_of_nonneg_left hM1 (by positivity) hdt_r
              _ = 2 * M₁ / min (t - p_L) (p_R - t) := by ring
          have hden : (|x - t| / 2) ^ 2 ≤ |x - r| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hxr_ge 2
          calc |φ' r| / |x - r| ^ 2
              ≤ (2 * M₁ / min (t - p_L) (p_R - t)) / (|x - t| / 2) ^ 2 :=
                div_le_div₀ (by positivity) hφ'r (by positivity) hden
            _ = 8 * M₁ / (min (t - p_L) (p_R - t) * |x - t| ^ 2) := by ring
        refine ⟨hasDerivAt_quadDiff hrx (hφ r hr_in), ?_⟩
        rw [show (|φ' x| + |φ' r|) / (x - r) ^ 2 =
            |φ' x| / (x - r) ^ 2 + |φ' r| / (x - r) ^ 2 by ring] at hbd
        linarith only [hbd, ht1, ht2, ht3]
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (quadDiff φ φ' φ'' x)
        (quadDiffDeriv φ φ' x) hab
        (fun r hr ↦ (hderiv r hr).1.continuousAt.continuousWithinAt)
        (fun r hr ↦ (hderiv r ⟨hr.1.le, hr.2.le⟩).1)
      have hc_bd := (hderiv c ⟨hc.1.le, hc.2.le⟩).2
      have hba : 0 < b - a := sub_pos.mpr hab
      have heq' : quadDiff φ φ' φ'' x b - quadDiff φ φ' φ'' x a =
          quadDiffDeriv φ φ' x c * (b - a) := by
        rw [hslope]; field_simp [hba.ne']
      rw [heq', abs_mul, abs_of_pos hba]
      exact mul_le_mul_of_nonneg_right hc_bd hba.le
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · rw [abs_sub_comm]
      have h := hmvt hlt (fun r hr ↦
        ⟨⟨hzm.1.trans hr.1, hr.2.trans ht.2⟩,
          abs_le.mpr ⟨by linarith only [hr.1, (abs_le.mp hdist).1],
            by linarith only [hr.2, hR_nn]⟩⟩)
      calc |quadDiff φ φ' φ'' x t - quadDiff φ φ' φ'' x zm|
          ≤ C * (t - zm) := h
        _ ≤ C * R := mul_le_mul_of_nonneg_left
            (by linarith only [(abs_le.mp hdist).1]) hC_nn
        _ = R * C := mul_comm _ _
    · have h := hmvt hgt (fun r hr ↦
        ⟨⟨ht.1.trans hr.1, hr.2.trans hzm.2⟩,
          abs_le.mpr ⟨by linarith only [hr.1, hR_nn],
            by linarith only [hr.2, (abs_le.mp hdist).2]⟩⟩)
      calc |quadDiff φ φ' φ'' x zm - quadDiff φ φ' φ'' x t|
          ≤ C * (zm - t) := h
        _ ≤ C * R := mul_le_mul_of_nonneg_left
            (by linarith only [(abs_le.mp hdist).2]) hC_nn
        _ = R * C := mul_comm _ _

/-- Unified interior `quadDiff` Riemann-sum error bound for ANY `C³` profile `φ` satisfying
boundary-distance derivative bounds on `[s_L, s_R] ⊂ (p_L, p_R)`. Covers both `farPhi` and
`barrierFn` without `rpow` case splits. -/
theorem quadDiff_riemann_err_le {N : ℕ} (hN : 1 ≤ N)
    {p_L p_R s_L s_R x L_0 R M₀ M₁ M₂ M₃ : ℝ}
    (hL0 : 0 < L_0) (hR : 0 < R) (hM0 : 0 ≤ M₀) (hM1 : 0 ≤ M₁)
    (hM2 : 0 ≤ M₂) (hM3 : 0 ≤ M₃)
    (hpL : p_L + L_0 ≤ s_L) (hpR : s_R + L_0 ≤ p_R)
    (hspan_L : x - p_L ≤ 4) (hspan_R : p_R - x ≤ 4)
    (hx_margin : min (x - p_L) (p_R - x) / 4 ≤ min (x - s_L) (s_R - x))
    (hsL_gt : -2 < s_L) (hsR_lt : s_R < 2)
    (hRL : R ≤ L_0 / 16) (hRD : R ≤ min (x - p_L) (p_R - x) / 16)
    (z : Fin N → ℝ) (k : Fin N) (hz_k : z k = x)
    (hcell_bulk : ∀ m : Fin N,
      (s_L < z m ∧ z m < s_R) ∨
        (s_L < semicircleCell N m.val ∧ semicircleCell N (m.val + 1) ≤ s_R) →
      (∀ t ∈ Icc (semicircleCell N m.val) (semicircleCell N (m.val + 1)), |z m - t| ≤ R) ∧
        semicircleCell N (m.val + 1) - semicircleCell N m.val ≤ R)
    (hw_edge : ∀ m : Fin N,
      (semicircleCell N m.val ≤ s_L ∧ s_L < semicircleCell N (m.val + 1)) ∨
        (semicircleCell N m.val ≤ s_R ∧ s_R < semicircleCell N (m.val + 1)) →
      semicircleCell N (m.val + 1) - semicircleCell N m.val ≤ R)
    {φ φ' φ'' φ''' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc s_L s_R, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Icc s_L s_R, HasDerivAt φ' (φ'' t) t)
    (hφ'' : ∀ t ∈ Icc s_L s_R, HasDerivAt φ'' (φ''' t) t)
    (hbd0 : ∀ t ∈ Icc s_L s_R, |φ t| ≤ M₀)
    (hbd1 : ∀ t ∈ Icc s_L s_R, |φ' t| ≤ M₁ / min (t - p_L) (p_R - t))
    (hbd2 : ∀ t ∈ Icc s_L s_R, |φ'' t| ≤ M₂ / min (t - p_L) (p_R - t) ^ 2)
    (hbd3 : ∀ t ∈ Icc s_L s_R, |φ''' t| ≤ M₃ / min (t - p_L) (p_R - t) ^ 3) :
    let D := min (x - p_L) (p_R - x)
    let S_in := Finset.univ.filter fun m : Fin N ↦ s_L < z m ∧ z m < s_R
    |∑ m ∈ S_in.erase k, quadDiff φ φ' φ'' x (z m) -
      (N : ℝ) * ∫ t in s_L..s_R, quadDiff φ φ' φ'' x t * stdSemicircleDensity t| ≤
      ((N : ℝ) * R / Real.pi) *
        ((3072 * M₀ + (384 + 64 * max 0 (Real.log (4 / L_0))) * M₁ + M₃) / D ^ 2) +
        (256 * M₀ + 16 * M₁ + 2 * M₂) / D ^ 2 := by
  intro D S_in
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hD_pos : 0 < D := by
    by_contra hle; push Not at hle
    have : 0 < min (x - s_L) (s_R - x) ∨ min (x - s_L) (s_R - x) ≤ 0 := lt_or_ge _ _
    have hD_L : D ≤ x - p_L := min_le_left _ _
    have hD_R : D ≤ p_R - x := min_le_right _ _
    have h1 : x - p_L ≤ 0 ∨ p_R - x ≤ 0 := by rwa [min_le_iff] at hle
    rcases h1 with h | h
    · have : D / 4 ≤ x - s_L := hx_margin.trans (min_le_left _ _)
      linarith only [hpL, hL0, h, hD_L, this, hRL, hR, hRD]
    · have : D / 4 ≤ s_R - x := hx_margin.trans (min_le_right _ _)
      linarith only [hpR, hL0, h, hD_R, this, hRL, hR, hRD]
  have hxL_p : p_L < x := sub_pos.mp (lt_of_lt_of_le hD_pos (min_le_left _ _))
  have hxR_p : x < p_R := sub_pos.mp (lt_of_lt_of_le hD_pos (min_le_right _ _))
  have hxL_s : D / 4 ≤ x - s_L := hx_margin.trans (min_le_left _ _)
  have hxR_s : D / 4 ≤ s_R - x := hx_margin.trans (min_le_right _ _)
  have hsL_lt_x : s_L < x := by linarith only [hxL_s, hD_pos]
  have hx_lt_sR : x < s_R := by linarith only [hxR_s, hD_pos]
  have hLR : s_L < s_R := lt_trans hsL_lt_x hx_lt_sR
  have hx_in : x ∈ Icc s_L s_R := ⟨hsL_lt_x.le, hx_lt_sR.le⟩
  have hφ''_cont : ContinuousOn φ'' (Icc s_L s_R) := fun t ht ↦
    (hφ'' t ht).continuousAt.continuousWithinAt
  have hq_int_s : IntervalIntegrable (quadDiff φ φ' φ'' x) volume s_L s_R := by
    have hloc := (hasDerivAt_integral_diff_quot_local hsL_lt_x hx_lt_sR hφ hφ' hφ''_cont).2.1
    refine hloc.congr_ae ?_
    have hae : ∀ᵐ t ∂volume, t ≠ x := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton x
    filter_upwards [ae_restrict_of_ae hae] with t ht
    exact (quadDiff_of_ne ht).symm
  have hf_int : IntervalIntegrable
      (fun t ↦ quadDiff φ φ' φ'' x t * stdSemicircleDensity t) volume s_L s_R :=
    hq_int_s.mul_continuousOn continuous_stdSemicircleDensity.continuousOn
  obtain ⟨m_L, hmL⟩ := exists_interior_cell_bracket hN ⟨hsL_gt, lt_trans hLR hsR_lt⟩
  obtain ⟨m_R, hmR⟩ := exists_interior_cell_bracket hN ⟨lt_trans hsL_gt hLR, hsR_lt⟩
  have hmL_w : semicircleCell N (m_L.val + 1) - semicircleCell N m_L.val ≤ R :=
    hw_edge m_L (Or.inl hmL)
  have hmR_w : semicircleCell N (m_R.val + 1) - semicircleCell N m_R.val ≤ R :=
    hw_edge m_R (Or.inr hmR)
  have hmLR : m_L.val + 1 ≤ m_R.val := by
    by_contra hlt; push Not at hlt
    have hle : m_R.val ≤ m_L.val := by omega
    have hq := semicircleCell_le_of_le hN hle m_L.isLt.le
    have : s_R - s_L ≤ R := by linarith only [hmL.1, hmL.2, hmR.1, hmR.2, hmL_w, hmR_w, hq]
    linarith only [this, hxL_s, hxR_s, hRD, hD_pos]
  set M_edge := (128 * M₀ + 8 * M₁) / D ^ 2
  have hM_edge_nn : 0 ≤ M_edge := by dsimp only [M_edge]; positivity
  have hML : ∀ t ∈ Icc s_L (semicircleCell N (m_L.val + 1)),
      |quadDiff φ φ' φ'' x t| ≤ M_edge := fun t ht ↦ by
    have ht_le : t ≤ s_L + R := by linarith only [ht.2, hmL.1, hmL_w]
    have ht_in : t ∈ Icc s_L s_R :=
      ⟨ht.1, by linarith only [ht_le, hxL_s, hxR_s, hRD, hD_pos]⟩
    have hsep : D / 8 ≤ |x - t| := by
      rw [abs_of_pos (by linarith only [ht_le, hxL_s, hRD, hD_pos])]
      linarith only [ht_le, hxL_s, hRD, hD_pos]
    exact abs_quadDiff_far_pointwise hx_in ht_in hM0 hM1 hxL_p hxR_p hbd0 hbd1 hsep
  have hMR : ∀ t ∈ Icc (semicircleCell N m_R.val) s_R,
      |quadDiff φ φ' φ'' x t| ≤ M_edge := fun t ht ↦ by
    have ht_ge : s_R - R ≤ t := by linarith only [ht.1, hmR.2, hmR_w]
    have ht_in : t ∈ Icc s_L s_R :=
      ⟨by linarith only [ht_ge, hxL_s, hxR_s, hRD, hD_pos], ht.2⟩
    have hsep : D / 8 ≤ |x - t| := by
      rw [abs_of_neg (by linarith only [ht_ge, hxR_s, hRD, hD_pos])]
      linarith only [ht_ge, hxR_s, hRD, hD_pos]
    exact abs_quadDiff_far_pointwise hx_in ht_in hM0 hM1 hxL_p hxR_p hbd0 hbd1 hsep
  have hsplit := riemann_int_split_le hN hLR z k hf_int hM_edge_nn hM_edge_nn
    m_L m_R hmL hmR hmLR hML hMR
  let I_in := Finset.univ.filter fun m : Fin N ↦
    s_L < semicircleCell N m.val ∧ semicircleCell N (m.val + 1) ≤ s_R
  set F : ℝ → ℝ := fun t ↦ quadDiff φ φ' φ'' x t * stdSemicircleDensity t
  -- Term 1: omitted cell `k` (`≤ 2 * M₂ / D²`).
  have hbox_sub : Icc (x - D / 4) (x + D / 4) ⊆ Icc s_L s_R := fun t ht ↦
    ⟨by linarith only [ht.1, hxL_s], by linarith only [ht.2, hxR_s]⟩
  have hbox_dp : ∀ r ∈ Icc (x - D / 4) (x + D / 4),
      D / 2 ≤ min (r - p_L) (p_R - r) := fun r hr ↦
    le_min (by linarith only [hr.1, min_le_left (x - p_L) (p_R - x), hD_pos])
      (by linarith only [hr.2, min_le_right (x - p_L) (p_R - x), hD_pos])
  have hbox_φ2 : ∀ r ∈ Icc (x - D / 4) (x + D / 4),
      |φ'' r| ≤ 4 * M₂ / D ^ 2 := fun r hr ↦ by
    have hdp := hbox_dp r hr
    calc |φ'' r| ≤ M₂ / min (r - p_L) (p_R - r) ^ 2 := hbd2 r (hbox_sub hr)
      _ ≤ M₂ / (D / 2) ^ 2 := div_le_div_of_nonneg_left hM2 (by positivity)
          (pow_le_pow_left₀ (by positivity) hdp 2)
      _ = 4 * M₂ / D ^ 2 := by ring
  have hbox_φ3 : ∀ r ∈ Icc (x - D / 4) (x + D / 4),
      |φ''' r| ≤ 8 * M₃ / D ^ 3 := fun r hr ↦ by
    have hdp := hbox_dp r hr
    calc |φ''' r| ≤ M₃ / min (r - p_L) (p_R - r) ^ 3 := hbd3 r (hbox_sub hr)
      _ ≤ M₃ / (D / 2) ^ 3 := div_le_div_of_nonneg_left hM3 (by positivity)
          (pow_le_pow_left₀ (by positivity) hdp 3)
      _ = 8 * M₃ / D ^ 3 := by ring
  have hk_term : (if k ∈ I_in then
      (N : ℝ) * |∫ t in semicircleCell N k.val..semicircleCell N (k.val + 1), F t| else 0) ≤
      2 * M₂ / D ^ 2 := by
    split_ifs with hk
    · have hk_I := (Finset.mem_filter.mp hk).2
      have hq_le : semicircleCell N k.val ≤ semicircleCell N (k.val + 1) :=
        semicircleCell_le_of_le hN (Nat.le_succ _) k.isLt
      have hk_dist := (hcell_bulk k (Or.inr hk_I)).1
      have hhi : IntervalIntegrable F volume (semicircleCell N k.val)
          (semicircleCell N (k.val + 1)) :=
        hf_int.mono_set (by
          rw [uIcc_of_le hq_le, uIcc_of_le hLR.le]
          exact Icc_subset_Icc hk_I.1.le hk_I.2)
      have h1 : |∫ t in semicircleCell N k.val..semicircleCell N (k.val + 1), F t| ≤
          (2 * M₂ / D ^ 2) * (1 / (N : ℝ)) := by
        calc |∫ t in semicircleCell N k.val..semicircleCell N (k.val + 1), F t|
            ≤ ∫ t in semicircleCell N k.val..semicircleCell N (k.val + 1), |F t| :=
              intervalIntegral.abs_integral_le_integral_abs hq_le
          _ ≤ ∫ t in semicircleCell N k.val..semicircleCell N (k.val + 1),
                (2 * M₂ / D ^ 2) * stdSemicircleDensity t := by
              refine intervalIntegral.integral_mono_on hq_le hhi.abs
                ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul _)
                fun t ht ↦ ?_
              dsimp only [F]
              rw [abs_mul, abs_of_nonneg (stdSemicircleDensity_nonneg t)]
              have hd_t : |x - t| ≤ R := by rw [← hz_k]; exact hk_dist t ht
              have ht_box : t ∈ Icc (x - D / 4) (x + D / 4) :=
                ⟨by linarith only [(abs_le.mp hd_t).2, hRD, hD_pos],
                 by linarith only [(abs_le.mp hd_t).1, hRD, hD_pos]⟩
              have hqd := abs_quadDiff_le (a := x - D / 4) (b := x + D / 4) (x := x)
                ⟨by linarith only [hD_pos], by linarith only [hD_pos]⟩ ht_box (by positivity)
                (fun r hr ↦ hφ r (hbox_sub hr)) (fun r hr ↦ hφ' r (hbox_sub hr)) hbox_φ2
              rw [show (4 * M₂ / D ^ 2) / 2 = 2 * M₂ / D ^ 2 by ring] at hqd
              exact mul_le_mul_of_nonneg_right hqd (stdSemicircleDensity_nonneg t)
          _ = (2 * M₂ / D ^ 2) * (1 / (N : ℝ)) := by
              rw [intervalIntegral.integral_const_mul, integral_stdSemicircleDensity_cell k]
      calc (N : ℝ) * |∫ t in semicircleCell N k.val..semicircleCell N (k.val + 1), F t|
          ≤ (N : ℝ) * ((2 * M₂ / D ^ 2) * (1 / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hN_pos.le
        _ = 2 * M₂ / D ^ 2 := by field_simp [hN_pos.ne']
    · positivity
  -- Term 2: matched cells `(S_in ∩ I_in).erase k`, partitioned into `M_L`, `M_R`, `M_0`.
  set M_all := (S_in ∩ I_in).erase k
  let M_L := M_all.filter fun m : Fin N ↦ semicircleCell N (m.val + 1) ≤ x - D / 8
  let M_R := M_all.filter fun m : Fin N ↦ x + D / 8 ≤ semicircleCell N m.val
  let M_0 := M_all.filter fun m : Fin N ↦
    x - D / 8 < semicircleCell N (m.val + 1) ∧ semicircleCell N m.val < x + D / 8
  have hM_disj1 : Disjoint M_L M_R := Finset.disjoint_filter.mpr fun m _ h1 h2 ↦ by
    have hq_le := semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
    linarith only [h1, h2, hq_le, hD_pos]
  have hM_disj2 : Disjoint (M_L ∪ M_R) M_0 := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith only [h1, h2.1],
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith only [h1, h2.2]⟩
  have hM_part : M_all = (M_L ∪ M_R) ∪ M_0 := by
    ext m; simp only [M_L, M_R, M_0, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hm
      by_cases h1 : semicircleCell N (m.val + 1) ≤ x - D / 8
      · exact Or.inl (Or.inl ⟨hm, h1⟩)
      · by_cases h2 : x + D / 8 ≤ semicircleCell N m.val
        · exact Or.inl (Or.inr ⟨hm, h2⟩)
        · exact Or.inr ⟨hm, lt_of_not_ge h1, lt_of_not_ge h2⟩
    · rintro ((⟨hm, _⟩ | ⟨hm, _⟩) | ⟨hm, _⟩) <;> exact hm
  -- 2a. Near cells `M_0`: `[q_m, q_{m+1}]` and `z m` lie inside `[x - D / 4, x + D / 4]`.
  have hM0_bnd : ∑ m ∈ M_0,
      |quadDiff φ φ' φ'' x (z m) -
        (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
      ((N : ℝ) * R / Real.pi) * (M₃ / D ^ 2) := by
    have hsub_0 : ∀ m ∈ M_0, x - D / 4 ≤ semicircleCell N m.val ∧
        semicircleCell N (m.val + 1) ≤ x + D / 4 := by
      intro m hm
      have ⟨hmA, h1, h2⟩ := Finset.mem_filter.mp hm
      have hS := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hmA)).1).2
      have hw_m := (hcell_bulk m (Or.inl hS)).2
      exact ⟨by linarith only [h1, hw_m, hRD, hD_pos], by linarith only [h2, hw_m, hRD, hD_pos]⟩
    have hterm_0 : ∀ m ∈ M_0,
        |quadDiff φ φ' φ'' x (z m) -
          (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
        (2 * M₃ / D ^ 3) * R := by
      intro m hm
      have ⟨hmA, h1, h2⟩ := Finset.mem_filter.mp hm
      have hI := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hmA)).2).2
      have ⟨hdist, hw_m⟩ := hcell_bulk m (Or.inr hI)
      have hq_le : semicircleCell N m.val ≤ semicircleCell N (m.val + 1) :=
        semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
      have hhi : IntervalIntegrable F volume (semicircleCell N m.val)
          (semicircleCell N (m.val + 1)) :=
        hf_int.mono_set (by
          rw [uIcc_of_le hq_le, uIcc_of_le hLR.le]
          exact Icc_subset_Icc hI.1.le hI.2)
      have hdiff_eq : quadDiff φ φ' φ'' x (z m) -
          (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t =
          (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            (quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t) * stdSemicircleDensity t := by
        have h_c : (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            quadDiff φ φ' φ'' x (z m) * stdSemicircleDensity t =
            quadDiff φ φ' φ'' x (z m) := by
          rw [intervalIntegral.integral_const_mul, integral_stdSemicircleDensity_cell m]
          field_simp [hN_pos.ne']
        conv_lhs => rw [← h_c]
        rw [← mul_sub, ← intervalIntegral.integral_sub
          ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul _) hhi]
        congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [F]; ring
      rw [hdiff_eq, abs_mul, abs_of_pos hN_pos]
      have hzm_box : z m ∈ Icc (x - D / 4) (x + D / 4) := by
        have hd0 := hdist (semicircleCell N m.val) ⟨le_rfl, hq_le⟩
        have hd1 := hdist (semicircleCell N (m.val + 1)) ⟨hq_le, le_rfl⟩
        exact ⟨by linarith only [(abs_le.mp hd0).1, h1, hw_m, hRD, hD_pos],
               by linarith only [(abs_le.mp hd1).2, h2, hw_m, hRD, hD_pos]⟩
      have hint_bd : |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          (quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t) * stdSemicircleDensity t| ≤
          ((2 * M₃ / D ^ 3) * R) * (1 / (N : ℝ)) := by
        have hi_sub : IntervalIntegrable
            (fun t ↦ (quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t) *
              stdSemicircleDensity t) volume
            (semicircleCell N m.val) (semicircleCell N (m.val + 1)) := by
          simpa [sub_mul] using ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul
            (quadDiff φ φ' φ'' x (z m))).sub hhi
        calc |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              (quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t) * stdSemicircleDensity t|
            ≤ ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                |(quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t) *
                  stdSemicircleDensity t| :=
              intervalIntegral.abs_integral_le_integral_abs hq_le
          _ ≤ ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                ((2 * M₃ / D ^ 3) * R) * stdSemicircleDensity t := by
              refine intervalIntegral.integral_mono_on hq_le hi_sub.abs
                ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul _)
                fun t ht ↦ ?_
              rw [abs_mul, abs_of_nonneg (stdSemicircleDensity_nonneg t)]
              have ht_box : t ∈ Icc (x - D / 4) (x + D / 4) :=
                ⟨(hsub_0 m hm).1.trans ht.1, ht.2.trans (hsub_0 m hm).2⟩
              have hnr := abs_quadDiff_sub_near_le (a := x - D / 4) (b := x + D / 4) (x := x)
                ⟨by linarith only [hD_pos], by linarith only [hD_pos]⟩ hzm_box ht_box
                (by positivity) (fun r hr ↦ hφ r (hbox_sub hr))
                (fun r hr ↦ hφ' r (hbox_sub hr)) (fun r hr ↦ hφ'' r (hbox_sub hr)) hbox_φ3
              have hle' : |quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t| ≤
                  (2 * M₃ / D ^ 3) * R := by
                calc |quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t|
                    ≤ (8 * M₃ / D ^ 3) / 6 * |z m - t| := hnr
                  _ ≤ (8 * M₃ / D ^ 3) / 6 * R :=
                      mul_le_mul_of_nonneg_left (hdist t ht) (by positivity)
                  _ ≤ (2 * M₃ / D ^ 3) * R := by
                      have hnn : 0 ≤ M₃ / D ^ 3 * R := by positivity
                      linarith only [hnn, show (8 * M₃ / D ^ 3) / 6 * R =
                        (4 / 3 : ℝ) * (M₃ / D ^ 3 * R) by ring,
                        show (2 * M₃ / D ^ 3) * R = 2 * (M₃ / D ^ 3 * R) by ring]
              exact mul_le_mul_of_nonneg_right hle' (stdSemicircleDensity_nonneg t)
          _ = ((2 * M₃ / D ^ 3) * R) * (1 / (N : ℝ)) := by
              rw [intervalIntegral.integral_const_mul, integral_stdSemicircleDensity_cell m]
      calc (N : ℝ) * _ ≤ (N : ℝ) * (((2 * M₃ / D ^ 3) * R) * (1 / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hint_bd hN_pos.le
        _ = (2 * M₃ / D ^ 3) * R := by field_simp [hN_pos.ne']
    have hcard := card_cells_in_Icc_le hN M_0 (by linarith only [hD_pos]) hsub_0
    calc ∑ m ∈ M_0, _ ≤ ∑ _m ∈ M_0, (2 * M₃ / D ^ 3) * R := Finset.sum_le_sum hterm_0
      _ = (M_0.card : ℝ) * ((2 * M₃ / D ^ 3) * R) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) * ((x + D / 4) - (x - D / 4)) / Real.pi) * ((2 * M₃ / D ^ 3) * R) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((N : ℝ) * R / Real.pi) * (M₃ / D ^ 2) := by
          field_simp [hD_pos.ne', Real.pi_pos.ne']; ring
  -- 2b. Far-left matched cells `M_L`: `q_{m+1} ≤ x - D / 8`.
  have hML_bnd : ∑ m ∈ M_L,
      |quadDiff φ φ' φ'' x (z m) -
        (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
      ((N : ℝ) * R / Real.pi) *
        ((1024 * M₀ + (160 + 32 * max 0 (Real.log (4 / L_0))) * M₁) / D ^ 2) := by
    set K_L : ℝ → ℝ := fun t ↦
      32 * M₀ / (x - t) ^ 3 + 4 * M₁ / (D * (x - t) ^ 2) +
        8 * M₁ / (min (t - p_L) (p_R - t) * (x - t) ^ 2)
    have hKL_int : IntervalIntegrable (fun t ↦ K_L t * stdSemicircleDensity t)
        volume s_L (x - D / 8) := by
      have hc : ContinuousOn K_L (Icc s_L (x - D / 8)) := by
        refine ((continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 3)
            fun t ht ↦ pow_ne_zero 3 (by dsimp; linarith only [ht.2, hD_pos])).add
          (continuousOn_const.div (continuousOn_const.mul
            ((continuousOn_const.sub continuousOn_id).pow 2))
            fun t ht ↦ mul_ne_zero hD_pos.ne' (pow_ne_zero 2
              (by dsimp; linarith only [ht.2, hD_pos])))).add
          (continuousOn_const.div (by fun_prop : Continuous fun t : ℝ ↦
              min (t - p_L) (p_R - t) * (x - t) ^ 2).continuousOn fun t ht ↦ ?_)
        have h1 : 0 < t - p_L := by linarith only [hpL, hL0, ht.1]
        have h2 : 0 < p_R - t := by linarith only [hxR_p, ht.2, hD_pos]
        have h3 : 0 < x - t := by linarith only [ht.2, hD_pos]
        exact mul_ne_zero (lt_min h1 h2).ne' (pow_ne_zero 2 h3.ne')
      exact (hc.mul continuous_stdSemicircleDensity.continuousOn).intervalIntegrable_of_Icc
        (by linarith only [hxL_s, hD_pos])
    have hcell : ∀ m ∈ M_L,
        |quadDiff φ φ' φ'' x (z m) -
          (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
        (N : ℝ) * R * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          K_L t * stdSemicircleDensity t := by
      intro m hm
      have ⟨hmA, hq_R⟩ := Finset.mem_filter.mp hm
      have hS := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hmA)).1).2
      have hI := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hmA)).2).2
      have hdist := (hcell_bulk m (Or.inr hI)).1
      have hq_le : semicircleCell N m.val ≤ semicircleCell N (m.val + 1) :=
        semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
      have hhi : IntervalIntegrable F volume (semicircleCell N m.val)
          (semicircleCell N (m.val + 1)) :=
        hf_int.mono_set (by
          rw [uIcc_of_le hq_le, uIcc_of_le hLR.le]
          exact Icc_subset_Icc hI.1.le hI.2)
      have hhi_K : IntervalIntegrable (fun t ↦ K_L t * stdSemicircleDensity t) volume
          (semicircleCell N m.val) (semicircleCell N (m.val + 1)) :=
        hKL_int.mono_set (by
          rw [uIcc_of_le hq_le, uIcc_of_le (by linarith only [hxL_s, hD_pos])]
          exact Icc_subset_Icc hI.1.le hq_R)
      have hdiff_eq : quadDiff φ φ' φ'' x (z m) -
          (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t =
          (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            (quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t) * stdSemicircleDensity t := by
        have h_c : (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            quadDiff φ φ' φ'' x (z m) * stdSemicircleDensity t =
            quadDiff φ φ' φ'' x (z m) := by
          rw [intervalIntegral.integral_const_mul, integral_stdSemicircleDensity_cell m]
          field_simp [hN_pos.ne']
        conv_lhs => rw [← h_c]
        rw [← mul_sub, ← intervalIntegral.integral_sub
          ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul _) hhi]
        congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [F]; ring
      rw [hdiff_eq, abs_mul, abs_of_pos hN_pos, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
      have hi_sub : IntervalIntegrable
          (fun t ↦ (quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t) *
            stdSemicircleDensity t) volume
          (semicircleCell N m.val) (semicircleCell N (m.val + 1)) := by
        simpa [sub_mul] using ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul
          (quadDiff φ φ' φ'' x (z m))).sub hhi
      calc |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            (quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t) * stdSemicircleDensity t|
          ≤ ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              |(quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t) *
                stdSemicircleDensity t| :=
            intervalIntegral.abs_integral_le_integral_abs hq_le
        _ ≤ ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              R * (K_L t * stdSemicircleDensity t) := by
            refine intervalIntegral.integral_mono_on hq_le hi_sub.abs (hhi_K.const_mul R)
              fun t ht ↦ ?_
            rw [abs_mul, abs_of_nonneg (stdSemicircleDensity_nonneg t), ← mul_assoc]
            have hxt_pos : 0 < x - t := by linarith only [ht.2, hq_R, hD_pos]
            have hfar : D / 8 ≤ |x - t| := by
              rw [abs_of_pos hxt_pos]; linarith only [ht.2, hq_R]
            have hmv := abs_quadDiff_sub_far_le (φ'' := φ'') hL0 hM0 hM1 hpL hpR hRL hxL_p hxR_p
              hRD hx_in ⟨hS.1.le, hS.2.le⟩ ⟨hI.1.le.trans ht.1, ht.2.trans hI.2⟩
              (hdist t ht) hfar hφ hbd0 hbd1
            rw [abs_of_pos hxt_pos] at hmv
            exact mul_le_mul_of_nonneg_right hmv (stdSemicircleDensity_nonneg t)
        _ = R * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              K_L t * stdSemicircleDensity t := intervalIntegral.integral_const_mul _ _
    have hsum_cells : ∑ m ∈ M_L,
        ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          K_L t * stdSemicircleDensity t ≤
        ∫ t in s_L..(x - D / 8), K_L t * stdSemicircleDensity t :=
      sum_integral_cell_le_integral hN M_L (by linarith only [hxL_s, hD_pos]) hKL_int
        (fun t ht ↦ by
          dsimp only [K_L]
          have h1 : 0 < x - t := by linarith only [ht.2, hD_pos]
          have h2 : 0 < min (t - p_L) (p_R - t) :=
            lt_min (by linarith only [hpL, hL0, ht.1]) (by linarith only [hxR_p, ht.2, hD_pos])
          exact mul_nonneg (by positivity) (stdSemicircleDensity_nonneg t))
        fun m hm ↦ ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp
          (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1)).2).2.1.le,
          (Finset.mem_filter.mp hm).2⟩
    have hint := integral_far_left_kernel_le (s_L := s_L) (by linarith only [hpL, hL0]) hL0
      (by linarith only [hpL]) hxR_p hspan_L hM0 hM1 (by linarith only [hxL_s, hD_pos])
    calc ∑ m ∈ M_L, _
        ≤ ∑ m ∈ M_L, (N : ℝ) * R *
            ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              K_L t * stdSemicircleDensity t := Finset.sum_le_sum hcell
      _ = (N : ℝ) * R * ∑ m ∈ M_L,
            ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              K_L t * stdSemicircleDensity t := by rw [← Finset.mul_sum]
      _ ≤ (N : ℝ) * R * ((1 / Real.pi) * ((1024 * M₀ +
            (160 + 32 * max 0 (Real.log (4 / L_0))) * M₁) / D ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsum_cells.trans hint) (by positivity)
      _ = ((N : ℝ) * R / Real.pi) * ((1024 * M₀ +
            (160 + 32 * max 0 (Real.log (4 / L_0))) * M₁) / D ^ 2) := by ring
  -- 2c. Far-right matched cells `M_R`: `x + D / 8 ≤ q_m`.
  have hMR_bnd : ∑ m ∈ M_R,
      |quadDiff φ φ' φ'' x (z m) -
        (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
      ((N : ℝ) * R / Real.pi) *
        ((1024 * M₀ + (160 + 32 * max 0 (Real.log (4 / L_0))) * M₁) / D ^ 2) := by
    set K_R : ℝ → ℝ := fun t ↦
      32 * M₀ / (t - x) ^ 3 + 4 * M₁ / (D * (t - x) ^ 2) +
        8 * M₁ / (min (t - p_L) (p_R - t) * (t - x) ^ 2)
    have hKR_int : IntervalIntegrable (fun t ↦ K_R t * stdSemicircleDensity t)
        volume (x + D / 8) s_R := by
      have hc : ContinuousOn K_R (Icc (x + D / 8) s_R) := by
        refine ((continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 3)
            fun t ht ↦ pow_ne_zero 3 (by dsimp; linarith only [ht.1, hD_pos])).add
          (continuousOn_const.div (continuousOn_const.mul
            ((continuousOn_id.sub continuousOn_const).pow 2))
            fun t ht ↦ mul_ne_zero hD_pos.ne' (pow_ne_zero 2
              (by dsimp; linarith only [ht.1, hD_pos])))).add
          (continuousOn_const.div (by fun_prop : Continuous fun t : ℝ ↦
              min (t - p_L) (p_R - t) * (t - x) ^ 2).continuousOn fun t ht ↦ ?_)
        have h1 : 0 < t - p_L := by linarith only [hxL_p, ht.1, hD_pos]
        have h2 : 0 < p_R - t := by linarith only [hpR, hL0, ht.2]
        have h3 : 0 < t - x := by linarith only [ht.1, hD_pos]
        exact mul_ne_zero (lt_min h1 h2).ne' (pow_ne_zero 2 h3.ne')
      exact (hc.mul continuous_stdSemicircleDensity.continuousOn).intervalIntegrable_of_Icc
        (by linarith only [hxR_s, hD_pos])
    have hcell : ∀ m ∈ M_R,
        |quadDiff φ φ' φ'' x (z m) -
          (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
        (N : ℝ) * R * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          K_R t * stdSemicircleDensity t := by
      intro m hm
      have ⟨hmA, hq_L⟩ := Finset.mem_filter.mp hm
      have hS := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hmA)).1).2
      have hI := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hmA)).2).2
      have hdist := (hcell_bulk m (Or.inr hI)).1
      have hq_le : semicircleCell N m.val ≤ semicircleCell N (m.val + 1) :=
        semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
      have hhi : IntervalIntegrable F volume (semicircleCell N m.val)
          (semicircleCell N (m.val + 1)) :=
        hf_int.mono_set (by
          rw [uIcc_of_le hq_le, uIcc_of_le hLR.le]
          exact Icc_subset_Icc hI.1.le hI.2)
      have hhi_K : IntervalIntegrable (fun t ↦ K_R t * stdSemicircleDensity t) volume
          (semicircleCell N m.val) (semicircleCell N (m.val + 1)) :=
        hKR_int.mono_set (by
          rw [uIcc_of_le hq_le, uIcc_of_le (by linarith only [hxR_s, hD_pos])]
          exact Icc_subset_Icc hq_L hI.2)
      have hdiff_eq : quadDiff φ φ' φ'' x (z m) -
          (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t =
          (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            (quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t) * stdSemicircleDensity t := by
        have h_c : (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            quadDiff φ φ' φ'' x (z m) * stdSemicircleDensity t =
            quadDiff φ φ' φ'' x (z m) := by
          rw [intervalIntegral.integral_const_mul, integral_stdSemicircleDensity_cell m]
          field_simp [hN_pos.ne']
        conv_lhs => rw [← h_c]
        rw [← mul_sub, ← intervalIntegral.integral_sub
          ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul _) hhi]
        congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [F]; ring
      rw [hdiff_eq, abs_mul, abs_of_pos hN_pos, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
      have hi_sub : IntervalIntegrable
          (fun t ↦ (quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t) *
            stdSemicircleDensity t) volume
          (semicircleCell N m.val) (semicircleCell N (m.val + 1)) := by
        simpa [sub_mul] using ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul
          (quadDiff φ φ' φ'' x (z m))).sub hhi
      calc |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            (quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t) * stdSemicircleDensity t|
          ≤ ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              |(quadDiff φ φ' φ'' x (z m) - quadDiff φ φ' φ'' x t) *
                stdSemicircleDensity t| :=
            intervalIntegral.abs_integral_le_integral_abs hq_le
        _ ≤ ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              R * (K_R t * stdSemicircleDensity t) := by
            refine intervalIntegral.integral_mono_on hq_le hi_sub.abs (hhi_K.const_mul R)
              fun t ht ↦ ?_
            rw [abs_mul, abs_of_nonneg (stdSemicircleDensity_nonneg t), ← mul_assoc]
            have htx_pos : 0 < t - x := by linarith only [ht.1, hq_L, hD_pos]
            have hfar : D / 8 ≤ |x - t| := by
              rw [abs_of_neg (by linarith only [htx_pos])]; linarith only [ht.1, hq_L]
            have hmv := abs_quadDiff_sub_far_le (φ'' := φ'') hL0 hM0 hM1 hpL hpR hRL hxL_p hxR_p
              hRD hx_in ⟨hS.1.le, hS.2.le⟩ ⟨hI.1.le.trans ht.1, ht.2.trans hI.2⟩
              (hdist t ht) hfar hφ hbd0 hbd1
            rw [show |x - t| = t - x by rw [abs_of_neg (by linarith only [htx_pos])]; ring] at hmv
            exact mul_le_mul_of_nonneg_right hmv (stdSemicircleDensity_nonneg t)
        _ = R * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              K_R t * stdSemicircleDensity t := intervalIntegral.integral_const_mul _ _
    have hsum_cells : ∑ m ∈ M_R,
        ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          K_R t * stdSemicircleDensity t ≤
        ∫ t in (x + D / 8)..s_R, K_R t * stdSemicircleDensity t :=
      sum_integral_cell_le_integral hN M_R (by linarith only [hxR_s, hD_pos]) hKR_int
        (fun t ht ↦ by
          dsimp only [K_R]
          have h1 : 0 < t - x := by linarith only [ht.1, hD_pos]
          have h2 : 0 < min (t - p_L) (p_R - t) :=
            lt_min (by linarith only [hxL_p, ht.1, hD_pos]) (by linarith only [hpR, hL0, ht.2])
          exact mul_nonneg (by positivity) (stdSemicircleDensity_nonneg t))
        fun m hm ↦ ⟨(Finset.mem_filter.mp hm).2,
          (Finset.mem_filter.mp (Finset.mem_inter.mp
            (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1)).2).2.2⟩
    have hint := integral_far_right_kernel_le (s_R := s_R) (by linarith only [hpR, hL0]) hL0
      (by linarith only [hpR]) hxL_p hspan_R hM0 hM1 (by linarith only [hxR_s, hD_pos])
    calc ∑ m ∈ M_R, _
        ≤ ∑ m ∈ M_R, (N : ℝ) * R *
            ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              K_R t * stdSemicircleDensity t := Finset.sum_le_sum hcell
      _ = (N : ℝ) * R * ∑ m ∈ M_R,
            ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
              K_R t * stdSemicircleDensity t := by rw [← Finset.mul_sum]
      _ ≤ (N : ℝ) * R * ((1 / Real.pi) * ((1024 * M₀ +
            (160 + 32 * max 0 (Real.log (4 / L_0))) * M₁) / D ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsum_cells.trans hint) (by positivity)
      _ = ((N : ℝ) * R / Real.pi) * ((1024 * M₀ +
            (160 + 32 * max 0 (Real.log (4 / L_0))) * M₁) / D ^ 2) := by ring
  -- Term 3: boundary mismatch `(S_in \ I_in).erase k`.
  have hSI_bnd : ∑ m ∈ (S_in \ I_in).erase k, |quadDiff φ φ' φ'' x (z m)| ≤
      (4 * (N : ℝ) * R / Real.pi) * M_edge := by
    let SL_bd := ((S_in \ I_in).erase k).filter fun m : Fin N ↦ semicircleCell N m.val ≤ s_L
    let SR_bd := ((S_in \ I_in).erase k).filter fun m : Fin N ↦
      s_L < semicircleCell N m.val ∧ s_R < semicircleCell N (m.val + 1)
    have hdisj : Disjoint SL_bd SR_bd := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      by linarith only [h1, h2.1]
    have hpart : (S_in \ I_in).erase k = SL_bd ∪ SR_bd := by
      ext m; simp only [SL_bd, SR_bd, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hm
        have hnotI : ¬(s_L < semicircleCell N m.val ∧ semicircleCell N (m.val + 1) ≤ s_R) := by
          have := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hm)).2
          simpa [I_in] using this
        by_cases h1 : semicircleCell N m.val ≤ s_L
        · exact Or.inl ⟨hm, h1⟩
        · push Not at h1
          have h2 : s_R < semicircleCell N (m.val + 1) := by
            by_contra hle; push Not at hle; exact hnotI ⟨h1, hle⟩
          exact Or.inr ⟨hm, h1, h2⟩
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    have hL_bd : ∑ m ∈ SL_bd, |quadDiff φ φ' φ'' x (z m)| ≤
        (2 * (N : ℝ) * R / Real.pi) * M_edge := by
      have hterm : ∀ m ∈ SL_bd, |quadDiff φ φ' φ'' x (z m)| ≤ M_edge := fun m hm ↦ by
        have ⟨hm', hqL⟩ := Finset.mem_filter.mp hm
        have hS := (Finset.mem_filter.mp (Finset.mem_sdiff.mp
          (Finset.mem_of_mem_erase hm')).1).2
        have hq_le := semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
        have hd0 := (hcell_bulk m (Or.inl hS)).1 (semicircleCell N m.val) ⟨le_rfl, hq_le⟩
        have hzm_le : z m ≤ s_L + R := by linarith only [(abs_le.mp hd0).2, hqL]
        have hsep : D / 8 ≤ |x - z m| := by
          rw [abs_of_pos (by linarith only [hzm_le, hxL_s, hRD, hD_pos])]
          linarith only [hzm_le, hxL_s, hRD, hD_pos]
        exact abs_quadDiff_far_pointwise hx_in ⟨hS.1.le, hS.2.le⟩ hM0 hM1 hxL_p hxR_p
          hbd0 hbd1 hsep
      have hsub : ∀ m ∈ SL_bd, s_L - R ≤ semicircleCell N m.val ∧
          semicircleCell N (m.val + 1) ≤ s_L + R := fun m hm ↦ by
        have ⟨hm', hqL⟩ := Finset.mem_filter.mp hm
        have hS := (Finset.mem_filter.mp (Finset.mem_sdiff.mp
          (Finset.mem_of_mem_erase hm')).1).2
        have hq_le := semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
        have ⟨hdist, hw_m⟩ := hcell_bulk m (Or.inl hS)
        have hd0 := hdist (semicircleCell N m.val) ⟨le_rfl, hq_le⟩
        exact ⟨by linarith only [(abs_le.mp hd0).2, hS.1], by linarith only [hqL, hw_m]⟩
      have hcard := card_cells_in_Icc_le hN SL_bd (by linarith only [hR]) hsub
      calc ∑ m ∈ SL_bd, _ ≤ (SL_bd.card : ℝ) * M_edge := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm
        _ ≤ ((N : ℝ) * ((s_L + R) - (s_L - R)) / Real.pi) * M_edge :=
            mul_le_mul_of_nonneg_right hcard hM_edge_nn
        _ = (2 * (N : ℝ) * R / Real.pi) * M_edge := by ring
    have hR_bd : ∑ m ∈ SR_bd, |quadDiff φ φ' φ'' x (z m)| ≤
        (2 * (N : ℝ) * R / Real.pi) * M_edge := by
      have hterm : ∀ m ∈ SR_bd, |quadDiff φ φ' φ'' x (z m)| ≤ M_edge := fun m hm ↦ by
        have ⟨hm', _, hqR⟩ := Finset.mem_filter.mp hm
        have hS := (Finset.mem_filter.mp (Finset.mem_sdiff.mp
          (Finset.mem_of_mem_erase hm')).1).2
        have hq_le := semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
        have hd1 := (hcell_bulk m (Or.inl hS)).1 (semicircleCell N (m.val + 1)) ⟨hq_le, le_rfl⟩
        have hzm_ge : s_R - R ≤ z m := by linarith only [(abs_le.mp hd1).1, hqR]
        have hsep : D / 8 ≤ |x - z m| := by
          rw [abs_of_neg (by linarith only [hzm_ge, hxR_s, hRD, hD_pos])]
          linarith only [hzm_ge, hxR_s, hRD, hD_pos]
        exact abs_quadDiff_far_pointwise hx_in ⟨hS.1.le, hS.2.le⟩ hM0 hM1 hxL_p hxR_p
          hbd0 hbd1 hsep
      have hsub : ∀ m ∈ SR_bd, s_R - R ≤ semicircleCell N m.val ∧
          semicircleCell N (m.val + 1) ≤ s_R + R := fun m hm ↦ by
        have ⟨hm', _, hqR⟩ := Finset.mem_filter.mp hm
        have hS := (Finset.mem_filter.mp (Finset.mem_sdiff.mp
          (Finset.mem_of_mem_erase hm')).1).2
        have hq_le := semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
        have ⟨hdist, hw_m⟩ := hcell_bulk m (Or.inl hS)
        have hd1 := hdist (semicircleCell N (m.val + 1)) ⟨hq_le, le_rfl⟩
        exact ⟨by linarith only [hqR, hw_m], by linarith only [(abs_le.mp hd1).1, hS.2]⟩
      have hcard := card_cells_in_Icc_le hN SR_bd (by linarith only [hR]) hsub
      calc ∑ m ∈ SR_bd, _ ≤ (SR_bd.card : ℝ) * M_edge := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm
        _ ≤ ((N : ℝ) * ((s_R + R) - (s_R - R)) / Real.pi) * M_edge :=
            mul_le_mul_of_nonneg_right hcard hM_edge_nn
        _ = (2 * (N : ℝ) * R / Real.pi) * M_edge := by ring
    rw [hpart, Finset.sum_union hdisj]
    linarith only [hL_bd, hR_bd, show (2 * (N : ℝ) * R / Real.pi) * M_edge +
      (2 * (N : ℝ) * R / Real.pi) * M_edge = (4 * (N : ℝ) * R / Real.pi) * M_edge by ring]
  -- Term 4: boundary mismatch `(I_in \ S_in).erase k`.
  have hIS_bnd : ∑ m ∈ (I_in \ S_in).erase k,
      (N : ℝ) * |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
      (4 * (N : ℝ) * R / Real.pi) * M_edge := by
    let IL_bd := ((I_in \ S_in).erase k).filter fun m : Fin N ↦ z m ≤ s_L
    let IR_bd := ((I_in \ S_in).erase k).filter fun m : Fin N ↦ s_L < z m ∧ s_R ≤ z m
    have hdisj : Disjoint IL_bd IR_bd := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      by linarith only [h1, h2.1]
    have hpart : (I_in \ S_in).erase k = IL_bd ∪ IR_bd := by
      ext m; simp only [IL_bd, IR_bd, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hm
        have hnotS : ¬(s_L < z m ∧ z m < s_R) := by
          have := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hm)).2
          simpa [S_in] using this
        by_cases h1 : z m ≤ s_L
        · exact Or.inl ⟨hm, h1⟩
        · push Not at h1
          have h2 : s_R ≤ z m := by by_contra hlt; push Not at hlt; exact hnotS ⟨h1, hlt⟩
          exact Or.inr ⟨hm, h1, h2⟩
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    have hcell_le : ∀ m ∈ (I_in \ S_in).erase k,
        (∀ t ∈ Icc (semicircleCell N m.val) (semicircleCell N (m.val + 1)),
          |quadDiff φ φ' φ'' x t| ≤ M_edge) →
        (N : ℝ) * |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
          M_edge := by
      intro m hm ht_bd
      have hI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hm)).1).2
      have hq_le := semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
      have hhi : IntervalIntegrable F volume (semicircleCell N m.val)
          (semicircleCell N (m.val + 1)) :=
        hf_int.mono_set (by
          rw [uIcc_of_le hq_le, uIcc_of_le hLR.le]
          exact Icc_subset_Icc hI.1.le hI.2)
      have h1 : |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
          M_edge * (1 / (N : ℝ)) := by
        calc |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t|
            ≤ ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), |F t| :=
              intervalIntegral.abs_integral_le_integral_abs hq_le
          _ ≤ ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
                M_edge * stdSemicircleDensity t := by
              refine intervalIntegral.integral_mono_on hq_le hhi.abs
                ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul _)
                fun t ht ↦ ?_
              dsimp only [F]; rw [abs_mul, abs_of_nonneg (stdSemicircleDensity_nonneg t)]
              exact mul_le_mul_of_nonneg_right (ht_bd t ht) (stdSemicircleDensity_nonneg t)
          _ = M_edge * (1 / (N : ℝ)) := by
              rw [intervalIntegral.integral_const_mul, integral_stdSemicircleDensity_cell m]
      calc (N : ℝ) * _ ≤ (N : ℝ) * (M_edge * (1 / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hN_pos.le
        _ = M_edge := by field_simp [hN_pos.ne']
    have hL_bd : ∑ m ∈ IL_bd,
        (N : ℝ) * |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
        (2 * (N : ℝ) * R / Real.pi) * M_edge := by
      have hsub : ∀ m ∈ IL_bd, s_L ≤ semicircleCell N m.val ∧
          semicircleCell N (m.val + 1) ≤ s_L + 2 * R := fun m hm ↦ by
        have ⟨hm', hzL⟩ := Finset.mem_filter.mp hm
        have hI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp
          (Finset.mem_of_mem_erase hm')).1).2
        have hq_le := semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
        have ⟨hdist, hw_m⟩ := hcell_bulk m (Or.inr hI)
        have hd0 := hdist (semicircleCell N m.val) ⟨le_rfl, hq_le⟩
        exact ⟨hI.1.le, by linarith only [(abs_le.mp hd0).1, hzL, hw_m]⟩
      have hterm : ∀ m ∈ IL_bd,
          (N : ℝ) * |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
            M_edge := fun m hm ↦ by
        refine hcell_le m (Finset.mem_filter.mp hm).1 fun t ht ↦ ?_
        have hI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp
          (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1)).1).2
        have ht_le : t ≤ s_L + 2 * R := ht.2.trans (hsub m hm).2
        have hsep : D / 8 ≤ |x - t| := by
          rw [abs_of_pos (by linarith only [ht_le, hxL_s, hRD, hD_pos])]
          linarith only [ht_le, hxL_s, hRD, hD_pos]
        exact abs_quadDiff_far_pointwise hx_in ⟨hI.1.le.trans ht.1, ht.2.trans hI.2⟩ hM0 hM1
          hxL_p hxR_p hbd0 hbd1 hsep
      have hcard := card_cells_in_Icc_le hN IL_bd (by linarith only [hR]) hsub
      calc ∑ m ∈ IL_bd, _ ≤ (IL_bd.card : ℝ) * M_edge := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm
        _ ≤ ((N : ℝ) * ((s_L + 2 * R) - s_L) / Real.pi) * M_edge :=
            mul_le_mul_of_nonneg_right hcard hM_edge_nn
        _ = (2 * (N : ℝ) * R / Real.pi) * M_edge := by ring
    have hR_bd : ∑ m ∈ IR_bd,
        (N : ℝ) * |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
        (2 * (N : ℝ) * R / Real.pi) * M_edge := by
      have hsub : ∀ m ∈ IR_bd, s_R - 2 * R ≤ semicircleCell N m.val ∧
          semicircleCell N (m.val + 1) ≤ s_R := fun m hm ↦ by
        have ⟨hm', _, hzR⟩ := Finset.mem_filter.mp hm
        have hI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp
          (Finset.mem_of_mem_erase hm')).1).2
        have hq_le := semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
        have ⟨hdist, hw_m⟩ := hcell_bulk m (Or.inr hI)
        have hd1 := hdist (semicircleCell N (m.val + 1)) ⟨hq_le, le_rfl⟩
        exact ⟨by linarith only [(abs_le.mp hd1).2, hzR, hw_m], hI.2⟩
      have hterm : ∀ m ∈ IR_bd,
          (N : ℝ) * |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
            M_edge := fun m hm ↦ by
        refine hcell_le m (Finset.mem_filter.mp hm).1 fun t ht ↦ ?_
        have hI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp
          (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1)).1).2
        have ht_ge : s_R - 2 * R ≤ t := (hsub m hm).1.trans ht.1
        have hsep : D / 8 ≤ |x - t| := by
          rw [abs_of_neg (by linarith only [ht_ge, hxR_s, hRD, hD_pos])]
          linarith only [ht_ge, hxR_s, hRD, hD_pos]
        exact abs_quadDiff_far_pointwise hx_in ⟨hI.1.le.trans ht.1, ht.2.trans hI.2⟩ hM0 hM1
          hxL_p hxR_p hbd0 hbd1 hsep
      have hcard := card_cells_in_Icc_le hN IR_bd (by linarith only [hR]) hsub
      calc ∑ m ∈ IR_bd, _ ≤ (IR_bd.card : ℝ) * M_edge := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm
        _ ≤ ((N : ℝ) * (s_R - (s_R - 2 * R)) / Real.pi) * M_edge :=
            mul_le_mul_of_nonneg_right hcard hM_edge_nn
        _ = (2 * (N : ℝ) * R / Real.pi) * M_edge := by ring
    rw [hpart, Finset.sum_union hdisj]
    linarith only [hL_bd, hR_bd, show (2 * (N : ℝ) * R / Real.pi) * M_edge +
      (2 * (N : ℝ) * R / Real.pi) * M_edge = (4 * (N : ℝ) * R / Real.pi) * M_edge by ring]
  -- Combine all pieces cleanly!
  have hM_all : ∑ m ∈ M_all,
      |quadDiff φ φ' φ'' x (z m) -
        (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), F t| ≤
      ((N : ℝ) * R / Real.pi) *
        ((2048 * M₀ + (320 + 64 * max 0 (Real.log (4 / L_0))) * M₁ + M₃) / D ^ 2) := by
    rw [hM_part, Finset.sum_union hM_disj2, Finset.sum_union hM_disj1]
    linarith only [hML_bnd, hMR_bnd, hM0_bnd,
      show ((N : ℝ) * R / Real.pi) * ((1024 * M₀ +
          (160 + 32 * max 0 (Real.log (4 / L_0))) * M₁) / D ^ 2) +
        ((N : ℝ) * R / Real.pi) * ((1024 * M₀ +
          (160 + 32 * max 0 (Real.log (4 / L_0))) * M₁) / D ^ 2) +
        ((N : ℝ) * R / Real.pi) * (M₃ / D ^ 2) =
        ((N : ℝ) * R / Real.pi) *
          ((2048 * M₀ + (320 + 64 * max 0 (Real.log (4 / L_0))) * M₁ + M₃) / D ^ 2) by ring]
  have halg : ((N : ℝ) * R / Real.pi) *
        ((2048 * M₀ + (320 + 64 * max 0 (Real.log (4 / L_0))) * M₁ + M₃) / D ^ 2) +
      2 * M₂ / D ^ 2 + (4 * (N : ℝ) * R / Real.pi) * M_edge +
      (4 * (N : ℝ) * R / Real.pi) * M_edge + M_edge + M_edge =
      ((N : ℝ) * R / Real.pi) *
        ((3072 * M₀ + (384 + 64 * max 0 (Real.log (4 / L_0))) * M₁ + M₃) / D ^ 2) +
      (256 * M₀ + 16 * M₁ + 2 * M₂) / D ^ 2 := by
    dsimp only [M_edge]; ring
  linarith only [hsplit, hM_all, hk_term, hSI_bnd, hIS_bnd, halg]

end ProbabilityTheory
