/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Basic
public import PaperLib.NumericalAnalysis.Approximation.BSplineHolder

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Two-Layer Clamped B-Spline Kolmogorov–Arnold Networks

Univariate clamped uniform B-spline expansion edges (`Analysis.splineEdge`), continuity and
uniform density of degree-`p` (`p ≥ 1`) clamped uniform B-splines in `C([a, b], ℝ)` via
Stone–Weierstrass and de Boor–Fix Hölder quasi-interpolation, two-layer Kolmogorov–Arnold network
evaluation (`Analysis.twoLayerKANEval`), universal uniform approximation on compact subsets of
`ℝ^m` (`1 ≤ m`) by two-layer clamped B-spline networks, and bilinear separation witnesses.

## Main declarations

* `Analysis.splineEdge`, `Analysis.splineEdge_continuousOn`: univariate clamped uniform B-spline
  expansion edge of degree `p` on `[a, b]` and its continuity on `[a, b]` for `1 ≤ p ≤ n`.
* `BSpline.continuousOn_clampedBasis_clampedUniformKnot`,
  `BSpline.exists_splineEdge_eq_eval_of_natDegree_le`,
  `BSpline.exists_clampedSpline_approx_continuousOn`: continuity of clamped uniform B-splines on
  `[a, b]`, exact polynomial reproduction for degree `≤ p`, and uniform clamped B-spline density
  in `C([a, b], ℝ)` for `p ≥ 1`.
* `Analysis.twoLayerKANEval`, `Analysis.exists_twoLayerSplineKAN_approx_compact`: two-layer KAN
  evaluation operator and uniform approximation on compact `K ⊆ ℝ^m` (`1 ≤ m`, `1 ≤ p`) by
  two-layer clamped B-spline networks with shared inner spline edges.
* `Analysis.twoLayerKAN_mul_finTwo`, `Analysis.not_exists_additive_mul_finTwo`: exact width-2
  two-layer KAN representation of `(x, y) ↦ x * y` and impossibility of depth-1 additive
  representation.
-/

open scoped Polynomial Topology

namespace Analysis

/-- Univariate clamped uniform B-spline expansion edge of degree `p` with `n + 1` basis
functions on `[a, b]` and coefficient vector `η : Fin (n + 1) → ℝ`. -/
@[expose]
public noncomputable def splineEdge (p n : ℕ) (a b : ℝ) (η : Fin (n + 1) → ℝ) : ℝ → ℝ :=
  fun x ↦ ∑ i : Fin (n + 1),
    η i * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n i.val x

/-- Definitional formula for `Analysis.splineEdge`. -/
public theorem splineEdge_def (p n : ℕ) (a b : ℝ) (η : Fin (n + 1) → ℝ) :
    splineEdge p n a b η = fun x ↦
      ∑ i : Fin (n + 1),
        η i * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n i.val x := rfl

/-- Pointwise evaluation of `Analysis.splineEdge`. -/
@[simp, grind =]
public theorem splineEdge_apply (p n : ℕ) (a b : ℝ) (η : Fin (n + 1) → ℝ) (x : ℝ) :
    splineEdge p n a b η x =
      ∑ i : Fin (n + 1),
        η i * BSpline.clampedBasis (BSpline.clampedUniformKnot n p a b) p n i.val x := rfl

/-- Zero coefficients yield the identically zero spline edge. -/
@[grind =]
public theorem splineEdge_zero (p n : ℕ) (a b : ℝ) (x : ℝ) :
    splineEdge p n a b 0 x = 0 := by
  simp

/-- Linearity of `Analysis.splineEdge` with respect to pointwise addition of coefficients. -/
public theorem splineEdge_add (p n : ℕ) (a b : ℝ) (η₁ η₂ : Fin (n + 1) → ℝ) (x : ℝ) :
    splineEdge p n a b (η₁ + η₂) x = splineEdge p n a b η₁ x + splineEdge p n a b η₂ x := by
  simp [splineEdge_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `Analysis.splineEdge` with respect to scalar multiplication of coefficients. -/
public theorem splineEdge_smul (p n : ℕ) (a b c : ℝ) (η : Fin (n + 1) → ℝ) (x : ℝ) :
    splineEdge p n a b (c • η) x = c * splineEdge p n a b η x := by
  simp [splineEdge_apply, mul_assoc, Finset.mul_sum]

end Analysis

namespace BSpline

private lemma clampedUniformKnot_strictMono_mid {n p : ℕ} (hpn : p ≤ n) {a b : ℝ} (hab : a < b)
    {j : ℕ} (hjp : p ≤ j) (hjn : j ≤ n) :
    clampedUniformKnot n p a b j < clampedUniformKnot n p a b (j + 1) := by
  have hsub := clampedUniformKnot_sub hpn a b j (j + 1)
  rw [show min (j + 1) (n + 1) - min (j + 1) p = j - p + 1 by omega,
    show min j (n + 1) - min j p = j - p by omega] at hsub
  have hpos : 0 < (b - a) / ((n - p + 1 : ℕ) : ℝ) := div_pos (sub_pos.mpr hab) (by positivity)
  have h1 : (((j - p : ℕ) + 1 : ℕ) : ℝ) - ((j - p : ℕ) : ℝ) = 1 := by push_cast; ring
  rw [h1, one_mul] at hsub
  linarith

private lemma clampedUniformKnot_eq_a_of_eq_lt_b {n p : ℕ} (hpn : p ≤ n) {a b : ℝ} (hab : a < b)
    {j : ℕ} (heq : clampedUniformKnot n p a b j = clampedUniformKnot n p a b (j + 1))
    (hlt : clampedUniformKnot n p a b j < b) :
    j + 1 ≤ p ∧ clampedUniformKnot n p a b j = a := by
  have hjn : j ≤ n := by
    by_contra hgt
    have hge : clampedUniformKnot n p a b (n + 1) ≤ clampedUniformKnot n p a b j :=
      monotone_clampedUniformKnot n p hab.le (by omega)
    rw [clampedUniformKnot_of_ge hpn a b le_rfl] at hge
    linarith
  have hjp : j < p := by
    by_contra hle
    exact absurd heq (clampedUniformKnot_strictMono_mid hpn hab (not_lt.mp hle) hjn).ne
  exact ⟨hjp, clampedUniformKnot_of_le n p a b hjp.le⟩

private lemma continuousAt_basis_zero_mul_linear_left (k : ℕ → ℝ) (i : ℕ) {x : ℝ}
    (hki : k i < k (i + 1)) (hne : x ≠ k (i + 1)) :
    ContinuousAt (fun y ↦ ((y - k i) / (k (i + 1) - k i)) * basis k 0 i y) x := by
  rcases lt_trichotomy x (k i) with hx_lt | rfl | hx_gt
  · refine (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (Iio_mem_nhds hx_lt) fun y hy ↦ ?_)
    dsimp only
    rw [basis_zero_apply, ite_eq_right (by rintro ⟨h1, _⟩; exact not_le_of_gt hy h1), mul_zero]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hden : 0 < k (i + 1) - k i := sub_pos.mpr hki
    refine ⟨ε * (k (i + 1) - k i), mul_pos hε hden, fun {y} hy ↦ ?_⟩
    have h0 : ((k i - k i) / (k (i + 1) - k i)) * basis k 0 i (k i) = 0 := by simp
    rw [h0, Real.dist_eq, sub_zero, abs_mul]
    have hbasis_le : |basis k 0 i y| ≤ 1 := by
      rw [basis_zero_apply]
      split_ifs <;> norm_num
    calc
      |(y - k i) / (k (i + 1) - k i)| * |basis k 0 i y|
        ≤ |(y - k i) / (k (i + 1) - k i)| * 1 :=
          mul_le_mul_of_nonneg_left hbasis_le (abs_nonneg _)
      _ = |y - k i| / (k (i + 1) - k i) := by
          rw [mul_one, abs_div, abs_of_pos hden]
      _ < (ε * (k (i + 1) - k i)) / (k (i + 1) - k i) :=
          div_lt_div_of_pos_right (by simpa [Real.dist_eq] using hy) hden
      _ = ε := mul_div_cancel_right₀ ε hden.ne'
  · rcases lt_or_gt_of_ne hne with hx_mid | hx_after
    · refine ((((continuousAt_id.sub (continuousAt_const (y := k i))).div_const
          (k (i + 1) - k i)).mul (continuousAt_const (y := (1 : ℝ))))).congr
        (Filter.eventually_of_mem (Ioo_mem_nhds hx_gt hx_mid) fun y hy ↦ ?_)
      simp only [Pi.mul_apply, Pi.sub_apply, id_eq, mul_one]
      rw [basis_zero_apply, ite_eq_left ⟨hy.1.le, hy.2⟩, mul_one]
    · refine (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hx_after) fun y hy ↦ ?_)
      dsimp only
      rw [basis_zero_apply, ite_eq_right (by rintro ⟨_, h2⟩; exact not_lt_of_ge hy.le h2),
        mul_zero]

private lemma continuousAt_basis_zero_mul_linear_right (k : ℕ → ℝ) (i : ℕ) {x : ℝ}
    (hki : k (i + 1) < k (i + 2)) (hne : x ≠ k (i + 1)) :
    ContinuousAt (fun y ↦ ((k (i + 2) - y) / (k (i + 2) - k (i + 1))) * basis k 0 (i + 1) y) x := by
  rcases lt_trichotomy x (k (i + 2)) with hx_lt | rfl | hx_gt
  · rcases lt_or_gt_of_ne hne with hx_before | hx_mid
    · refine (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Iio_mem_nhds hx_before) fun y hy ↦ ?_)
      dsimp only
      rw [basis_zero_apply, ite_eq_right (by rintro ⟨h1, _⟩; exact not_le_of_gt hy h1), mul_zero]
    · refine ((((continuousAt_const (y := k (i + 2)).sub continuousAt_id).div_const
          (k (i + 2) - k (i + 1))).mul (continuousAt_const (y := (1 : ℝ))))).congr
        (Filter.eventually_of_mem (Ioo_mem_nhds hx_mid hx_lt) fun y hy ↦ ?_)
      simp only [Pi.mul_apply, Pi.sub_apply, id_eq, mul_one]
      rw [basis_zero_apply, ite_eq_left ⟨hy.1.le, hy.2⟩, mul_one]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hden : 0 < k (i + 2) - k (i + 1) := sub_pos.mpr hki
    refine ⟨ε * (k (i + 2) - k (i + 1)), mul_pos hε hden, fun {y} hy ↦ ?_⟩
    have h0 : ((k (i + 2) - k (i + 2)) / (k (i + 2) - k (i + 1))) * basis k 0 (i + 1) (k (i + 2)) =
        0 := by simp
    rw [h0, Real.dist_eq, sub_zero, abs_mul]
    have hbasis_le : |basis k 0 (i + 1) y| ≤ 1 := by
      rw [basis_zero_apply]
      split_ifs <;> norm_num
    calc
      |(k (i + 2) - y) / (k (i + 2) - k (i + 1))| * |basis k 0 (i + 1) y|
        ≤ |(k (i + 2) - y) / (k (i + 2) - k (i + 1))| * 1 :=
          mul_le_mul_of_nonneg_left hbasis_le (abs_nonneg _)
      _ = |y - k (i + 2)| / (k (i + 2) - k (i + 1)) := by
          rw [mul_one, abs_div, abs_sub_comm, abs_of_pos hden]
      _ < (ε * (k (i + 2) - k (i + 1))) / (k (i + 2) - k (i + 1)) :=
          div_lt_div_of_pos_right (by simpa [Real.dist_eq] using hy) hden
      _ = ε := mul_div_cancel_right₀ ε hden.ne'
  · refine (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (Ioi_mem_nhds hx_gt) fun y hy ↦ ?_)
    dsimp only
    rw [basis_zero_apply, ite_eq_right (by rintro ⟨_, h2⟩; exact not_lt_of_ge hy.le h2),
      mul_zero]

private lemma continuousOn_basis_one_Ico {p n : ℕ} (hpn : p ≤ n) {a b : ℝ} (hab : a < b)
    (i : ℕ) :
    ContinuousOn (basis (clampedUniformKnot n p a b) 1 i) (Set.Ico a b) := by
  let k := clampedUniformKnot n p a b
  have hk : Monotone k := monotone_clampedUniformKnot n p hab.le
  intro x hx
  by_cases hxi : x = k (i + 1)
  · rw [hxi] at hx ⊢
    rcases eq_or_lt_of_le (hk (by omega : i + 1 ≤ i + 2)) with heq2 | hlt2
    · obtain ⟨hi2, ha1⟩ := clampedUniformKnot_eq_a_of_eq_lt_b hpn hab heq2 hx.2
      have ha0 : k i = a := clampedUniformKnot_of_le n p a b (by omega)
      have heq1 : k (i + 1) = k i := by
        change clampedUniformKnot n p a b (i + 1) = k i
        rw [ha1, ha0]
      refine continuousWithinAt_const.congr (fun y _ ↦ ?_)
        (by rw [basis_succ_apply, ite_eq_left heq1, ite_eq_left heq2.symm, add_zero])
      rw [basis_succ_apply, ite_eq_left heq1, ite_eq_left heq2.symm, add_zero]
    · rcases eq_or_lt_of_le (hk (by omega : i ≤ i + 1)) with heq1 | hlt1
      · have hx_lt' : k i < b := by rw [heq1]; exact hx.2
        obtain ⟨_, ha1⟩ := clampedUniformKnot_eq_a_of_eq_lt_b hpn hab heq1 hx_lt'
        have ha2 : k (i + 1) = a := by
          change clampedUniformKnot n p a b (i + 1) = a
          have heq1' :
              clampedUniformKnot n p a b i = clampedUniformKnot n p a b (i + 1) := heq1
          rw [← heq1']
          exact ha1
        refine ((((continuousAt_const (y := k (i + 2)).sub continuousAt_id).div_const
          (k (i + 2) - k (i + 1))).continuousWithinAt)).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds hlt2)] with y hy1 hy2
          simp only [Pi.sub_apply, id_eq]
          rw [basis_succ_apply, ite_eq_left heq1.symm, zero_add, ite_eq_right hlt2.ne']
          have hy_ge : k (i + 1) ≤ y := ha2 ▸ hy1.1
          rw [basis_zero_apply, ite_eq_left ⟨hy_ge, hy2⟩, mul_one]
        · simp only [Pi.sub_apply, id_eq]
          rw [basis_succ_apply, ite_eq_left heq1.symm, zero_add, ite_eq_right hlt2.ne',
            basis_zero_apply, ite_eq_left ⟨le_rfl, hlt2⟩, mul_one]
      · have hcont : ContinuousAt (basis k 1 i) (k (i + 1)) := by
          rw [Metric.continuousAt_iff]
          intro ε hε
          let d : ℝ := min (k (i + 1) - k i) (k (i + 2) - k (i + 1))
          have hd : 0 < d := lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)
          refine ⟨min d (ε * d), lt_min hd (mul_pos hε hd), fun {y} hy ↦ ?_⟩
          have hy_abs : |y - k (i + 1)| < d := (Real.dist_eq y (k (i + 1)) ▸ hy).trans_le
            (min_le_left _ _)
          have hy_ed : |y - k (i + 1)| < ε * d := (Real.dist_eq y (k (i + 1)) ▸ hy).trans_le
            (min_le_right _ _)
          have hy_gt : k i < y := by
            have := (abs_lt.mp (hy_abs.trans_le (min_le_left _ _))).1
            linarith
          have hy_lt : y < k (i + 2) := by
            have := (abs_lt.mp (hy_abs.trans_le (min_le_right _ _))).2
            linarith
          have hval1 : basis k 1 i (k (i + 1)) = 1 := by
            rw [basis_succ_apply, ite_eq_right hlt1.ne', ite_eq_right hlt2.ne',
              basis_zero_apply, ite_eq_right (by rintro ⟨_, h2⟩; exact lt_irrefl _ h2),
              basis_zero_apply, ite_eq_left ⟨le_rfl, hlt2⟩, mul_zero, mul_one, zero_add,
              div_self (sub_ne_zero.mpr hlt2.ne')]
          rw [hval1, Real.dist_eq]
          by_cases hy_mid : y < k (i + 1)
          · have hby : basis k 1 i y = (y - k i) / (k (i + 1) - k i) := by
              rw [basis_succ_apply, ite_eq_right hlt1.ne', ite_eq_right hlt2.ne',
                basis_zero_apply, ite_eq_left ⟨hy_gt.le, hy_mid⟩,
                basis_zero_apply, ite_eq_right (by rintro ⟨h1, _⟩; exact not_le_of_gt hy_mid h1),
                mul_one, mul_zero, add_zero]
            rw [hby]
            have hdiff : (y - k i) / (k (i + 1) - k i) - 1 =
                -(k (i + 1) - y) / (k (i + 1) - k i) := by
              field_simp [sub_ne_zero.mpr hlt1.ne']
              ring
            rw [hdiff, abs_div, abs_neg, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt1)]
            calc
              |y - k (i + 1)| / (k (i + 1) - k i) < (ε * d) / (k (i + 1) - k i) :=
                div_lt_div_of_pos_right hy_ed (sub_pos.mpr hlt1)
              _ ≤ (ε * (k (i + 1) - k i)) / (k (i + 1) - k i) := by
                gcongr
                exact min_le_left _ _
              _ = ε := mul_div_cancel_right₀ ε (sub_pos.mpr hlt1).ne'
          · have hy_ge : k (i + 1) ≤ y := not_lt.mp hy_mid
            have hby : basis k 1 i y = (k (i + 2) - y) / (k (i + 2) - k (i + 1)) := by
              rw [basis_succ_apply, ite_eq_right hlt1.ne', ite_eq_right hlt2.ne',
                basis_zero_apply, ite_eq_right (by rintro ⟨_, h2⟩; exact not_lt_of_ge hy_ge h2),
                basis_zero_apply, ite_eq_left ⟨hy_ge, hy_lt⟩, mul_zero, zero_add, mul_one]
            rw [hby]
            have hdiff : (k (i + 2) - y) / (k (i + 2) - k (i + 1)) - 1 =
                -(y - k (i + 1)) / (k (i + 2) - k (i + 1)) := by
              field_simp [sub_ne_zero.mpr hlt2.ne']
              ring
            rw [hdiff, abs_div, abs_neg, abs_of_pos (sub_pos.mpr hlt2)]
            calc
              |y - k (i + 1)| / (k (i + 2) - k (i + 1)) < (ε * d) / (k (i + 2) - k (i + 1)) :=
                div_lt_div_of_pos_right hy_ed (sub_pos.mpr hlt2)
              _ ≤ (ε * (k (i + 2) - k (i + 1))) / (k (i + 2) - k (i + 1)) := by
                gcongr
                exact min_le_right _ _
              _ = ε := mul_div_cancel_right₀ ε (sub_pos.mpr hlt2).ne'
        exact hcont.continuousWithinAt
  · have hc1 : ContinuousAt
        (fun y ↦ if k (i + 1) = k i then 0 else ((y - k i) / (k (i + 1) - k i)) * basis k 0 i y)
        x := by
      by_cases heq1 : k (i + 1) = k i
      · simp [heq1, continuousAt_const]
      · have hlt1 : k i < k (i + 1) := lt_of_le_of_ne (hk (Nat.le_succ i)) (Ne.symm heq1)
        simpa [heq1] using continuousAt_basis_zero_mul_linear_left k i hlt1 hxi
    have hc2 : ContinuousAt
        (fun y ↦ if k (i + 2) = k (i + 1) then 0 else
          ((k (i + 2) - y) / (k (i + 2) - k (i + 1))) * basis k 0 (i + 1) y)
        x := by
      by_cases heq2 : k (i + 2) = k (i + 1)
      · simp [heq2, continuousAt_const]
      · have hlt2 : k (i + 1) < k (i + 2) := lt_of_le_of_ne (hk (Nat.le_succ _)) (Ne.symm heq2)
        simpa [heq2] using continuousAt_basis_zero_mul_linear_right k i hlt2 hxi
    have hfun : basis k 1 i =
        (fun y ↦ if k (i + 1) = k i then 0 else ((y - k i) / (k (i + 1) - k i)) * basis k 0 i y) +
        (fun y ↦ if k (i + 2) = k (i + 1) then 0 else
          ((k (i + 2) - y) / (k (i + 2) - k (i + 1))) * basis k 0 (i + 1) y) :=
      funext (basis_succ_apply k 0 i)
    rw [hfun]
    exact (hc1.add hc2).continuousWithinAt

private lemma continuousOn_basis_Ico {q p n : ℕ} (hq : 1 ≤ q) (hpn : p ≤ n) {a b : ℝ}
    (hab : a < b) (i : ℕ) :
    ContinuousOn (basis (clampedUniformKnot n p a b) q i) (Set.Ico a b) := by
  induction q generalizing i with
  | zero => omega
  | succ q ih =>
    cases q with
    | zero => exact continuousOn_basis_one_Ico hpn hab i
    | succ q' =>
      let k := clampedUniformKnot n p a b
      have h1 : ContinuousOn (fun y ↦ if k (i + (q' + 1) + 1) = k i then 0 else
          ((y - k i) / (k (i + (q' + 1) + 1) - k i)) * basis k (q' + 1) i y) (Set.Ico a b) := by
        by_cases heq : k (i + (q' + 1) + 1) = k i
        · simp [heq, continuousOn_const]
        · have hm : ContinuousOn (fun y ↦ ((y - k i) / (k (i + (q' + 1) + 1) - k i)) *
              basis k (q' + 1) i y) (Set.Ico a b) :=
            ((continuousOn_id.sub continuousOn_const).div_const _).mul (ih (Nat.succ_pos _) i)
          simpa [heq] using hm
      have h2 : ContinuousOn (fun y ↦ if k (i + (q' + 1) + 2) = k (i + 1) then 0 else
          ((k (i + (q' + 1) + 2) - y) / (k (i + (q' + 1) + 2) - k (i + 1))) *
            basis k (q' + 1) (i + 1) y) (Set.Ico a b) := by
        by_cases heq : k (i + (q' + 1) + 2) = k (i + 1)
        · simp [heq, continuousOn_const]
        · have hm : ContinuousOn (fun y ↦
              ((k (i + (q' + 1) + 2) - y) / (k (i + (q' + 1) + 2) - k (i + 1))) *
                basis k (q' + 1) (i + 1) y) (Set.Ico a b) :=
            ((continuousOn_const.sub continuousOn_id).div_const _).mul
              (ih (Nat.succ_pos _) (i + 1))
          simpa [heq] using hm
      have hfun : basis k (q' + 2) i =
          (fun y ↦ if k (i + (q' + 1) + 1) = k i then 0 else
            ((y - k i) / (k (i + (q' + 1) + 1) - k i)) * basis k (q' + 1) i y) +
          (fun y ↦ if k (i + (q' + 1) + 2) = k (i + 1) then 0 else
            ((k (i + (q' + 1) + 2) - y) / (k (i + (q' + 1) + 2) - k (i + 1))) *
              basis k (q' + 1) (i + 1) y) :=
        funext (basis_succ_apply k (q' + 1) i)
      rw [hfun]
      exact h1.add h2

/-- Continuity on `[a, b]` of each clamped uniform B-spline `BSpline.clampedBasis` of degree
`p ≥ 1` (`p ≤ n`, `a < b`, `i ≤ n`). -/
public theorem continuousOn_clampedBasis_clampedUniformKnot {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {a b : ℝ} (hab : a < b) {i : ℕ} (hi : i ≤ n) :
    ContinuousOn (clampedBasis (clampedUniformKnot n p a b) p n i) (Set.Icc a b) := by
  let k := clampedUniformKnot n p a b
  have hk : Monotone k := monotone_clampedUniformKnot n p hab.le
  have hkp : k p = a := clampedUniformKnot_of_le n p a b le_rfl
  have hkn1 : k (n + 1) = b := clampedUniformKnot_of_ge hpn a b le_rfl
  have hk_lt : k p < k (n + 1) := by rw [hkp, hkn1]; exact hab
  have hkn : k n < b := by
    have hlt := clampedUniformKnot_strictMono_mid hpn hab hpn le_rfl
    change k n < k (n + 1) at hlt
    rwa [hkn1] at hlt
  have h_ico : ContinuousOn (basis k p i) (Set.Ico a b) := continuousOn_basis_Ico hp hpn hab i
  intro x hx
  rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
  · rw [hx_eq]
    have h_last_eq : ∀ y ∈ Set.Icc (k n) b,
        clampedBasis k p n n y = ((y - k n) / (b - k n)) ^ p := by
      intro y hy
      rcases eq_or_lt_of_le hy.2 with hy_eq | hy_lt
      · rw [hy_eq, ← hkn1, clampedBasis_right hk_lt, ite_eq_left rfl, hkn1,
          div_self (sub_ne_zero.mpr hkn.ne'), one_pow]
      · have hy_lt' : y < k (n + 1) := by rw [hkn1]; exact hy_lt
        have hkn_lt : k n < k (n + 1) := by rw [hkn1]; exact hkn
        have hclamp : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1) := fun j hj _ ↦ by
          change clampedUniformKnot n p a b j = k (n + 1)
          rw [hkn1, clampedUniformKnot_of_ge hpn a b hj]
        rw [clampedBasis_eq_basis_of_lt k p n n hy_lt',
          basis_last_eq_pow_on_Ico hk hkn_lt hclamp ⟨hy.1, hy_lt'⟩, hkn1]
    have h_last_tendsto : Filter.Tendsto (clampedBasis k p n n)
        (nhdsWithin b (Set.Icc a b)) (nhds 1) := by
      have hpow : Filter.Tendsto (fun y ↦ ((y - k n) / (b - k n)) ^ p)
          (nhdsWithin b (Set.Icc a b)) (nhds 1) := by
        rw [← show ((b - k n) / (b - k n)) ^ p = 1 by
          rw [div_self (sub_ne_zero.mpr hkn.ne'), one_pow]]
        exact (((continuous_id.sub continuous_const).div_const _).pow p).continuousWithinAt.tendsto
      refine hpow.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hkn)] with y hy1 hy2
      exact (h_last_eq y ⟨hy2.le, hy1.2⟩).symm
    by_cases hin : i = n
    · rw [hin]
      have hcb : clampedBasis k p n n b = 1 := by
        rw [← hkn1, clampedBasis_right hk_lt, ite_eq_left rfl]
      rwa [ContinuousWithinAt, hcb]
    · have h0 : clampedBasis k p n i b = 0 := by
        rw [← hkn1, clampedBasis_right hk_lt, ite_eq_right hin]
      have h1_tendsto : Filter.Tendsto (fun y ↦ 1 - clampedBasis k p n n y)
          (nhdsWithin b (Set.Icc a b)) (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_last_tendsto
      rw [ContinuousWithinAt, h0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1_tendsto
        (Filter.Eventually.of_forall fun y ↦ clampedBasis_nonneg hk p n i y) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hsum := sum_clampedBasis_clampedUniformKnot_eq_one hpn hab hy
      let ifin : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
      let nfin : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      have hne_fin : ifin ≠ nfin := fun h ↦ hin (Fin.ext_iff.mp h)
      have hle_sum : clampedBasis k p n i y + clampedBasis k p n n y ≤
          ∑ j : Fin (n + 1), clampedBasis k p n j.val y := by
        have := Finset.add_le_sum (s := (Finset.univ : Finset (Fin (n + 1))))
          (f := fun j : Fin (n + 1) ↦ clampedBasis k p n j.val y)
          (fun j _ ↦ clampedBasis_nonneg hk p n j.val y) (Finset.mem_univ ifin)
          (Finset.mem_univ nfin) hne_fin
        simpa [ifin, nfin] using this
      linarith
  · have h_open : Set.Ico a b ∈ nhdsWithin x (Set.Icc a b) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio b, Iio_mem_nhds hx_lt, fun y ⟨hy1, hy2⟩ ↦ ⟨hy2.1, hy1⟩⟩
    have h_eq : nhdsWithin x (Set.Ico a b) = nhdsWithin x (Set.Icc a b) := by
      rw [nhdsWithin_eq_iff_eventuallyEqSet]
      filter_upwards [Iio_mem_nhds hx_lt] with y hy
      exact ⟨fun h ↦ ⟨h.1, hy.le⟩, fun h ↦ ⟨h.1, hy⟩⟩
    have hcont_ico : ContinuousWithinAt (basis k p i) (Set.Icc a b) x := by
      have hc := h_ico x ⟨hx.1, hx_lt⟩
      rwa [ContinuousWithinAt, h_eq] at hc
    exact hcont_ico.congr_of_eventuallyEq
      (Filter.eventually_of_mem h_open fun y hy ↦
        clampedBasis_eq_basis_of_lt k p n i (by simpa [hkn1] using hy.2))
      (clampedBasis_eq_basis_of_lt k p n i (by simpa [hkn1] using hx_lt))

end BSpline

namespace Analysis

/-- Continuity on `[a, b]` of `Analysis.splineEdge p n a b η` for `1 ≤ p ≤ n` and `a < b`. -/
public theorem splineEdge_continuousOn {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {a b : ℝ} (hab : a < b) (η : Fin (n + 1) → ℝ) :
    ContinuousOn (splineEdge p n a b η) (Set.Icc a b) := by
  rw [splineEdge_def]
  exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul
    (BSpline.continuousOn_clampedBasis_clampedUniformKnot hp hpn hab (Nat.le_of_lt_succ i.isLt))

end Analysis

namespace BSpline

/-- Exact reproduction of polynomials of degree `≤ p` on `[a, b]` by `Analysis.splineEdge p p a b`
with `M = 0` via `BSpline.hasHolderSmoothDerivOn_eval_of_natDegree_le`. -/
public theorem exists_splineEdge_eq_eval_of_natDegree_le {p : ℕ} {a b : ℝ} (hab : a < b)
    {q : ℝ[X]} (hq : q.natDegree ≤ p) :
    ∃ η : Fin (p + 1) → ℝ, ∀ x ∈ Set.Icc a b, q.eval x = Analysis.splineEdge p p a b η x := by
  have hholder : HasHolderSmoothDerivOn (fun x ↦ q.eval x) a b p 1 0 :=
    hasHolderSmoothDerivOn_eval_of_natDegree_le hq hab zero_lt_one le_rfl le_rfl
  obtain ⟨η, hη⟩ := exists_clampedSpline_approx_holder le_rfl le_rfl hholder
  refine ⟨η, fun x hx ↦ ?_⟩
  have hle : |q.eval x - Analysis.splineEdge p p a b η x| ≤ 0 := by
    simpa [Analysis.splineEdge_apply] using hη x hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- **Uniform clamped B-spline density in `C([a, b], ℝ)`**: for every degree `p ≥ 1`, `a < b`,
continuous `f : C(Set.Icc a b, ℝ)`, and `ε > 0`, there exist `n ≥ p` and coefficients
`η : Fin (n + 1) → ℝ` such that `|f x - Analysis.splineEdge p n a b η x| < ε` uniformly on
`[a, b]`. -/
public theorem exists_clampedSpline_approx_continuousOn {p : ℕ} (hp : 1 ≤ p)
    {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (η : Fin (n + 1) → ℝ), p ≤ n ∧
      ∀ (x : ℝ) (hx : x ∈ Set.Icc a b), |f ⟨x, hx⟩ - Analysis.splineEdge p n a b η x| < ε := by
  obtain ⟨q, hq⟩ := exists_polynomial_near_continuousMap a b f (ε / 2) (half_pos hε)
  have hq_err : ∀ x : Set.Icc a b, |q.eval x.1 - f x| < ε / 2 := by
    rw [ContinuousMap.norm_lt_iff _ (half_pos hε)] at hq
    intro x
    simpa [Real.norm_eq_abs] using hq x
  have hcd : ContDiff ℝ ((1 + 1 : ℕ) : ℕ) (fun x : ℝ ↦ q.eval x) := by
    simpa using q.contDiff_aeval (𝕜 := ℝ) 2
  have hderiv_cont : ContinuousOn (iteratedDeriv (1 + 1) (fun x : ℝ ↦ q.eval x)) (Set.Icc a b) :=
    (hcd.continuous_iteratedDeriv (1 + 1) le_rfl).continuousOn
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont
  let L₀ : ℝ := max 0 L
  have hL₀_nonneg : 0 ≤ L₀ := le_max_left _ _
  have hL₀ : ∀ x ∈ Set.Icc a b, |iteratedDeriv (1 + 1) (fun y ↦ q.eval y) x| ≤ L₀ := fun x hx ↦
    (by simpa [Real.norm_eq_abs] using hL x hx :
      |iteratedDeriv (1 + 1) (fun y ↦ q.eval y) x| ≤ L).trans (le_max_right _ _)
  have hholder : HasHolderSmoothDerivOn (fun x ↦ q.eval x) a b 1 1 (L₀ * (b - a) ^ (1 - (1 : ℝ))) :=
    HasHolderSmoothDerivOn.of_contDiff hab hcd hL₀_nonneg hL₀ zero_lt_one le_rfl
  let M : ℝ := L₀ * (b - a) ^ (1 - (1 : ℝ))
  let C : ℝ := holderApproxConst p 1 a b 1 * M
  have htend : Filter.Tendsto (fun n : ℕ ↦ C * ((n + 1 : ℝ) ^ (-((1 : ℝ) + 1))))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-2 : ℝ)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-2 : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)
      exact h1.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa [show -((1 : ℝ) + 1) = (-2 : ℝ) by norm_num] using hpow.const_mul C
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds (half_pos hε))).exists_forall_of_atTop
  let n : ℕ := max p N
  have hpn : p ≤ n := le_max_left p N
  have hNn : N ≤ n := le_max_right p N
  obtain ⟨η, hη⟩ := exists_clampedSpline_approx_holder hp hpn hholder
  refine ⟨n, η, hpn, fun x hx ↦ ?_⟩
  have hspline : |q.eval x - Analysis.splineEdge p n a b η x| < ε / 2 := by
    have hη_bound := hη x hx
    have hC_eq : holderApproxConst p 1 a b 1 * (L₀ * (b - a) ^ (1 - (1 : ℝ))) = C := rfl
    have hpow_eq : C * ((n + 1 : ℝ) ^ (-((1 : ℝ) + 1))) =
        holderApproxConst p 1 a b 1 * (L₀ * (b - a) ^ (1 - (1 : ℝ))) *
          ((n : ℝ) + 1) ^ (-((1 : ℕ) : ℝ) - 1) := by
      rw [hC_eq]
      norm_num
    have hη_bound' : |q.eval x - Analysis.splineEdge p n a b η x| ≤
        C * ((n + 1 : ℝ) ^ (-((1 : ℝ) + 1))) := by
      rw [hpow_eq]
      simpa [Analysis.splineEdge_apply, sub_eq_add_neg] using hη_bound
    exact hη_bound'.trans_lt (hN n hNn)
  have hpoly : |f ⟨x, hx⟩ - q.eval x| < ε / 2 := by
    rw [abs_sub_comm]
    exact hq_err ⟨x, hx⟩
  exact (abs_sub_le (f ⟨x, hx⟩) (q.eval x) (Analysis.splineEdge p n a b η x)).trans_lt
    (by linarith)

end BSpline

namespace Analysis

/-- Two-layer Kolmogorov–Arnold network (KAN) evaluation at vector input `y : Fin m → ℝ` and
output index `k : Fin r`, with inner univariate edge functions `ψ : Fin w → Fin m → (ℝ → ℝ)`
and outer univariate edge functions `Ψ : Fin r → Fin w → (ℝ → ℝ)`. -/
@[expose]
public def twoLayerKANEval {r w m : ℕ} (Ψ : Fin r → Fin w → (ℝ → ℝ))
    (ψ : Fin w → Fin m → (ℝ → ℝ)) (y : Fin m → ℝ) (k : Fin r) : ℝ :=
  ∑ q : Fin w, Ψ k q (∑ i : Fin m, ψ q i (y i))

/-- Definitional formula for `Analysis.twoLayerKANEval`. -/
public theorem twoLayerKANEval_def {r w m : ℕ} (Ψ : Fin r → Fin w → (ℝ → ℝ))
    (ψ : Fin w → Fin m → (ℝ → ℝ)) :
    twoLayerKANEval Ψ ψ = fun y k ↦ ∑ q : Fin w, Ψ k q (∑ i : Fin m, ψ q i (y i)) := rfl

/-- Pointwise evaluation of `Analysis.twoLayerKANEval`. -/
@[simp, grind =]
public theorem twoLayerKANEval_apply {r w m : ℕ} (Ψ : Fin r → Fin w → (ℝ → ℝ))
    (ψ : Fin w → Fin m → (ℝ → ℝ)) (y : Fin m → ℝ) (k : Fin r) :
    twoLayerKANEval Ψ ψ y k = ∑ q : Fin w, Ψ k q (∑ i : Fin m, ψ q i (y i)) := rfl

/-- Zero outer edges produce zero two-layer KAN output. -/
@[grind =]
public theorem twoLayerKANEval_zero_outer {r w m : ℕ} (ψ : Fin w → Fin m → (ℝ → ℝ))
    (y : Fin m → ℝ) (k : Fin r) :
    twoLayerKANEval (0 : Fin r → Fin w → (ℝ → ℝ)) ψ y k = 0 := by
  simp

/-- **Universal uniform approximation on compact sets `K ⊆ ℝ^m` by two-layer clamped B-spline
KANs**: for every `m ≥ 1`, spline degree `p ≥ 1`, compact `K : Set (Fin m → ℝ)`, finite family
`G : Fin r → C(K, ℝ)`, and `ε > 0`, there exist shared inner clamped spline edges
`ψ : Fin (2 * m + 1) → Fin m → ℝ → ℝ` (independent of `k`) and outer clamped spline edges
`Ψ : Fin r → Fin (2 * m + 1) → ℝ → ℝ`, each realized as an `Analysis.splineEdge` of degree `p`,
approximating `G k` uniformly within `ε` on `K`. -/
public theorem exists_twoLayerSplineKAN_approx_compact {m p r : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    {K : Set (Fin m → ℝ)} (hK : IsCompact K) (G : Fin r → C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : Fin (2 * m + 1) → Fin m → ℝ → ℝ) (Ψ : Fin r → Fin (2 * m + 1) → ℝ → ℝ),
      (∀ q i, ∃ (n : ℕ) (a b : ℝ) (η : Fin (n + 1) → ℝ),
        p ≤ n ∧ a < b ∧ ψ q i = splineEdge p n a b η) ∧
      (∀ k q, ∃ (n : ℕ) (a b : ℝ) (η : Fin (n + 1) → ℝ),
        p ≤ n ∧ a < b ∧ Ψ k q = splineEdge p n a b η) ∧
      ∀ (y : Fin m → ℝ) (hy : y ∈ K) (k : Fin r),
        |G k ⟨y, hy⟩ - twoLayerKANEval Ψ ψ y k| < ε := by
  obtain ⟨a, b, hab, hKB, ψ_cont, _, hrep⟩ := kolmogorov_superposition_compact hm hK
  obtain ⟨Ψ_cont, hΨ_rep⟩ := hrep G
  let W : ℕ := 2 * m + 1
  have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let _ : Nonempty (Fin W × Fin m) := ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, hm⟩)⟩
  have hinner_bd : ∀ q i, ∃ R : ℝ, ∀ t : Set.Icc a b, |ψ_cont q i t| ≤ R := by
    intro q i
    obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn
      (ψ_cont q i).continuous.continuousOn
    exact ⟨R, fun t ↦ by simpa [Real.norm_eq_abs] using hR t (Set.mem_univ t)⟩
  choose R_inner hR_inner using hinner_bd
  let R₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun qi : Fin W × Fin m ↦ max 0 (R_inner qi.1 qi.2)
  have hR₀_nonneg : 0 ≤ R₀ := le_trans (le_max_left 0 _)
    (Finset.le_sup' (fun qi : Fin W × Fin m ↦ max 0 (R_inner qi.1 qi.2))
      (Finset.mem_univ (⟨0, Nat.succ_pos _⟩, ⟨0, hm⟩)))
  have hψ_bound : ∀ q i (t : Set.Icc a b), |ψ_cont q i t| ≤ R₀ := fun q i t ↦
    (hR_inner q i t).trans ((le_max_right 0 _).trans
      (Finset.le_sup' (fun qi : Fin W × Fin m ↦ max 0 (R_inner qi.1 qi.2))
        (Finset.mem_univ (q, i))))
  let Mdom : ℝ := (m : ℝ) * R₀ + (m : ℝ) + 1
  have hMdom_pos : 0 < Mdom := by positivity
  have hMdom_lt : -Mdom < Mdom := by linarith
  have huc : ∀ (k : Fin r) (q : Fin W), ∃ η > 0,
      ∀ u v : Set.Icc (-Mdom) Mdom, dist u v < η → |Ψ_cont k q u - Ψ_cont k q v| < ε / (2 * W) :=
    fun k q ↦ ContinuousMap.uniform_continuity ((Ψ_cont k q).restrict (Set.Icc (-Mdom) Mdom))
      (ε / (2 * W)) (by positivity)
  choose η_uc hη_pos hη_uc using huc
  let η₀ : ℝ := if hr : r = 0 then 1 else
    let _ : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
    Finset.univ.inf' Finset.univ_nonempty fun kq : Fin r × Fin W ↦ η_uc kq.1 kq.2
  have hη₀_pos : 0 < η₀ := by
    by_cases hr : r = 0
    · simp [η₀, hr]
    · simp only [η₀, hr, dite_false]
      exact (Finset.lt_inf'_iff _).mpr fun kq _ ↦ hη_pos kq.1 kq.2
  let δ_in : ℝ := min 1 (η₀ / (m : ℝ))
  have hδ_in_pos : 0 < δ_in := lt_min zero_lt_one (div_pos hη₀_pos hm_pos)
  have hinner_approx : ∀ q i, ∃ (n : ℕ) (η : Fin (n + 1) → ℝ),
      p ≤ n ∧ ∀ x (hx : x ∈ Set.Icc a b), |ψ_cont q i ⟨x, hx⟩ - splineEdge p n a b η x| < δ_in :=
    fun q i ↦ BSpline.exists_clampedSpline_approx_continuousOn hp hab (ψ_cont q i) hδ_in_pos
  choose n_in η_in hn_in h_in_err using hinner_approx
  let ψ : Fin W → Fin m → ℝ → ℝ := fun q i ↦ splineEdge p (n_in q i) a b (η_in q i)
  have houter_approx : ∀ k q, ∃ (n : ℕ) (η : Fin (n + 1) → ℝ),
      p ≤ n ∧ ∀ u (hu : u ∈ Set.Icc (-Mdom) Mdom),
        |Ψ_cont k q u - splineEdge p n (-Mdom) Mdom η u| < ε / (2 * W) :=
    fun k q ↦ BSpline.exists_clampedSpline_approx_continuousOn hp hMdom_lt
      ((Ψ_cont k q).restrict (Set.Icc (-Mdom) Mdom)) (by positivity)
  choose n_out η_out hn_out h_out_err using houter_approx
  let Ψ : Fin r → Fin W → ℝ → ℝ := fun k q ↦ splineEdge p (n_out k q) (-Mdom) Mdom (η_out k q)
  refine ⟨ψ, Ψ,
    fun q i ↦ ⟨n_in q i, a, b, η_in q i, hn_in q i, hab, rfl⟩,
    fun k q ↦ ⟨n_out k q, -Mdom, Mdom, η_out k q, hn_out k q, hMdom_lt, rfl⟩,
    fun y hy k ↦ ?_⟩
  rw [hΨ_rep y hy k, twoLayerKANEval_apply]
  have h_sum_term : ∀ q : Fin W,
      |Ψ_cont k q (∑ i : Fin m, ψ_cont q i ⟨y i, hKB hy i (Set.mem_univ i)⟩) -
        Ψ k q (∑ i : Fin m, ψ q i (y i))| < ε / W := by
    intro q
    let u : ℝ := ∑ i : Fin m, ψ_cont q i ⟨y i, hKB hy i (Set.mem_univ i)⟩
    let v : ℝ := ∑ i : Fin m, ψ q i (y i)
    have hu_bd : |u| ≤ (m : ℝ) * R₀ :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hψ_bound q i _).trans_eq (by simp))
    have hu_mem : u ∈ Set.Icc (-Mdom) Mdom := abs_le.mp (hu_bd.trans (by linarith))
    have huv_diff : |u - v| < η₀ := by
      have hsum_diff : u - v = ∑ i : Fin m,
          (ψ_cont q i ⟨y i, hKB hy i (Set.mem_univ i)⟩ - ψ q i (y i)) := by
        simp [u, v, Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin m,
          |ψ_cont q i ⟨y i, hKB hy i (Set.mem_univ i)⟩ - ψ q i (y i)| < δ_in := fun i ↦
        h_in_err q i (y i) (hKB hy i (Set.mem_univ i))
      have hlt : |u - v| < (m : ℝ) * δ_in := by
        rw [hsum_diff]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_lt
          ((Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i).trans_eq
            (by simp))
      exact hlt.trans_le ((mul_le_mul_of_nonneg_left (min_le_right 1 (η₀ / (m : ℝ)))
        hm_pos.le).trans_eq (mul_div_cancel₀ η₀ hm_pos.ne'))
    have hv_mem : v ∈ Set.Icc (-Mdom) Mdom := by
      have huv_m : |u - v| ≤ (m : ℝ) := by
        have hsum_diff : u - v = ∑ i : Fin m,
            (ψ_cont q i ⟨y i, hKB hy i (Set.mem_univ i)⟩ - ψ q i (y i)) := by
          simp [u, v, Finset.sum_sub_distrib]
        rw [hsum_diff]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ ↦
            (h_in_err q i (y i) (hKB hy i (Set.mem_univ i))).le.trans (min_le_left _ _)).trans_eq
            (by simp))
      have hv_bd : |v| ≤ Mdom := by
        have htri : |v| ≤ |v - u| + |u| := by
          have := abs_add_le (v - u) u
          simpa using this
        rw [abs_sub_comm] at htri
        linarith
      exact abs_le.mp hv_bd
    have hr_ne : r ≠ 0 := (Fin.pos k).ne'
    have hdist_uv : dist (⟨u, hu_mem⟩ : Set.Icc (-Mdom) Mdom) ⟨v, hv_mem⟩ < η_uc k q := by
      have hη_le : η₀ ≤ η_uc k q := by
        simp only [η₀, hr_ne, dite_false]
        exact Finset.inf'_le (fun kq : Fin r × Fin W ↦ η_uc kq.1 kq.2) (Finset.mem_univ (k, q))
      rw [Subtype.dist_eq, Real.dist_eq]
      exact huv_diff.trans_le hη_le
    have h1 : |Ψ_cont k q u - Ψ_cont k q v| < ε / (2 * W) :=
      hη_uc k q ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ hdist_uv
    have h2 : |Ψ_cont k q v - Ψ k q v| < ε / (2 * W) := h_out_err k q v hv_mem
    have hhalf : ε / (2 * W) + ε / (2 * W) = ε / W := by ring
    exact (abs_sub_le (Ψ_cont k q u) (Ψ_cont k q v) (Ψ k q v)).trans_lt (by linarith)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc
    ∑ q : Fin W, |Ψ_cont k q (∑ i : Fin m, ψ_cont q i ⟨y i, hKB hy i (Set.mem_univ i)⟩) -
        Ψ k q (∑ i : Fin m, ψ q i (y i))|
      < ∑ _q : Fin W, (ε / (W : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ ↦ h_sum_term q
    _ = ε := by simp [mul_div_cancel₀ ε hW_pos.ne']

/-- Exact width-`2` two-layer KAN representation of `(y₀, y₁) ↦ y₀ * y₁` on `Fin 2 → ℝ` via the
polarization identity `((y₀ + y₁)² - (y₀ - y₁)²) / 4`. -/
public theorem twoLayerKAN_mul_finTwo :
    ∃ (Ψ : Fin 1 → Fin 2 → (ℝ → ℝ)) (ψ : Fin 2 → Fin 2 → (ℝ → ℝ)),
      (∀ k q, Continuous (Ψ k q)) ∧ (∀ q i, Continuous (ψ q i)) ∧
      ∀ y : Fin 2 → ℝ, y 0 * y 1 = twoLayerKANEval Ψ ψ y 0 := by
  let ψ : Fin 2 → Fin 2 → (ℝ → ℝ) := fun q i t ↦ if q = 0 then t else if i = 0 then t else -t
  let Ψ : Fin 1 → Fin 2 → (ℝ → ℝ) := fun _ q u ↦ if q = 0 then u ^ 2 / 4 else -(u ^ 2) / 4
  refine ⟨Ψ, ψ, ?_, ?_, fun y ↦ ?_⟩
  · intro _ q
    by_cases hq : q = 0 <;> simp only [Ψ, hq, ↓reduceIte] <;> fun_prop
  · intro q i
    by_cases hq : q = 0 <;> by_cases hi : i = 0 <;> simp only [ψ, hq, hi, ↓reduceIte] <;> fun_prop
  · simp [twoLayerKANEval_apply, Ψ, ψ, Fin.sum_univ_two]
    ring

/-- Depth-1 separation witness: multiplication `(x, y) ↦ x * y` on `ℝ²` cannot be written as an
uncomposed additive sum `φ₀ x + φ₁ y`. -/
public theorem not_exists_additive_mul_finTwo :
    ¬ ∃ φ₀ φ₁ : ℝ → ℝ, ∀ x y : ℝ, x * y = φ₀ x + φ₁ y := by
  rintro ⟨φ₀, φ₁, h⟩
  have h00 := h 0 0
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  linarith

end Analysis
