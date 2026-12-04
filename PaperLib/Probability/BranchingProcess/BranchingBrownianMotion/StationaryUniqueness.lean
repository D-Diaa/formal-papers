module

public import PaperLib.Probability.BranchingProcess.BranchingBrownianMotion.StationaryODE

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Global Uniqueness and Minimality for Half-Line Stationary McKean–KPP Equations

Establishes global uniqueness among `[0, 1]`-valued solutions vanishing at `0` and global
minimality among all non-negative classical solutions for one-dimensional half-line stationary
McKean–KPP equations
$$0 = \frac{1}{2} u''(x) + \lambda\bigl(G(u(x)) - u(x)\bigr) \qquad (x \ge 0)$$
driven by an arbitrary probabilistic generating polynomial $G \in \mathbb{R}[X]$
(`PaperLib.ProbabilityTheory.IsProbabilisticGenPoly G`), as well as the specialized corollaries for
the critical binary profile `PaperLib.ProbabilityTheory.binaryExplicitSol`.

## Main declarations

* `PaperLib.ProbabilityTheory.mckppPotential_eval_sub_lt_at_leastFixedPoint`: strict global maximum
  of the Newtonian potential `mckppPotential lam (fun s ↦ G.eval s - s)` on `[0, 1]` at the least
  fixed point `q ∈ [0, 1]` whenever `0 < q`.
* `PaperLib.ProbabilityTheory.mem_Icc_leastFixedPoint_and_tendsto_of_isHalfLineStationarySol`:
  every `[0, 1]`-valued half-line stationary solution vanishing at `0` takes values in `[0, q]` and
  converges to `q` as `x → +∞`.
* `PaperLib.ProbabilityTheory.eqOn_of_mem_Icc_isHalfLineStationarySol`: uniqueness among
  `[0, 1]`-valued half-line stationary solutions vanishing at `0`.
* `PaperLib.ProbabilityTheory.le_of_nonneg_isHalfLineStationarySol`: global minimality among all
  non-negative half-line stationary solutions on `[0, ∞)`.
* `PaperLib.ProbabilityTheory.binaryExplicitSol_eqOn_of_mem_Icc`,
  `PaperLib.ProbabilityTheory.binaryExplicitSol_le_of_nonneg`,
  `PaperLib.ProbabilityTheory.bundled_eq_of_mem_Icc`,
  `PaperLib.ProbabilityTheory.bundled_le_of_nonneg`,
  `PaperLib.ProbabilityTheory.bundled_eq_binaryExplicitSol_of_mem_Icc`,
  `PaperLib.ProbabilityTheory.bundled_binaryExplicitSol_le_of_nonneg`.
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Global Maximum of the Newtonian Potential at the Least Fixed Point -/

section PotentialMaximum

/-- For `0 < q < 1`, convexity of `s ↦ G.eval s - s` together with `G.eval 0 > 0` and
`G.eval q = q` forces `G.eval r - r < 0` on `(q, 1)`. -/
private lemma eval_sub_neg_Ioo_of_pos_leastFixedPoint {G : Polynomial ℝ}
    (hG : IsProbabilisticGenPoly G) {q : ℝ}
    (hq : IsLeast {s ∈ Icc 0 1 | G.eval s = s} q) (hq_pos : 0 < q) :
    ∀ r ∈ Ioo q 1, G.eval r - r < 0 := by
  obtain ⟨hG_coeff, hG_one⟩ := (isProbabilisticGenPoly_iff G).mp hG
  have h0_ne : G.eval 0 ≠ 0 := fun h0 ↦
    hq_pos.ne' ((IsProbabilisticGenPoly.least_fixedPoint_eq_zero_iff hq).mpr h0)
  intro r hr
  have h1q : 0 < 1 - q := sub_pos.mpr (hr.1.trans hr.2)
  have hle_r : G.eval r ≤ r := by
    let a := (1 - r) / (1 - q)
    let b := (r - q) / (1 - q)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr.2.le) h1q.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hr.1.le) h1q.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp [h1q.ne']
      ring
    have hpt : a • q + b • (1 : ℝ) = r := by
      simp only [smul_eq_mul]
      dsimp [a, b]
      field_simp [h1q.ne']
      ring
    have hcv := (IsProbabilisticGenPoly.convexOn_eval_sub hG).2
      (hq_pos.le : q ∈ Ici 0) (zero_le_one : (1 : ℝ) ∈ Ici 0) ha hb hab
    dsimp only at hcv
    rw [hpt, hq.1.2, hG_one, sub_self, sub_self, smul_eq_mul, smul_eq_mul] at hcv
    linarith
  refine lt_of_le_of_ne (sub_nonpos.mpr hle_r) fun heq0 ↦ ?_
  have hr_eq : G.eval r = r := sub_eq_zero.mp heq0
  let f : ℝ → ℝ := fun s ↦ G.eval s - s
  let df : ℝ → ℝ := fun s ↦ G.derivative.eval s - 1
  have hdf : ∀ s : ℝ, HasDerivAt f (df s) s := fun s ↦
    (Polynomial.hasDerivAt G s).sub (hasDerivAt_id s)
  have hddf : ∀ s : ℝ, HasDerivAt df (G.derivative.derivative.eval s) s := fun s ↦
    (Polynomial.hasDerivAt G.derivative s).sub_const 1
  obtain ⟨c₁, hc₁, hdfc₁⟩ := exists_deriv_eq_zero (f := f) hr.1
    ((G.continuous.sub continuous_id).continuousOn)
    (by simp [f, hq.1.2, hr_eq])
  rw [(hdf c₁).deriv] at hdfc₁
  obtain ⟨c₂, hc₂, hdfc₂⟩ := exists_deriv_eq_zero (f := f) hr.2
    ((G.continuous.sub continuous_id).continuousOn)
    (by simp [f, hr_eq, hG_one])
  rw [(hdf c₂).deriv] at hdfc₂
  obtain ⟨c₃, hc₃, hddfc₃⟩ := exists_deriv_eq_zero (f := df) (hc₁.2.trans hc₂.1)
    ((G.derivative.continuous.sub continuous_const).continuousOn)
    (by rw [hdfc₁, hdfc₂])
  rw [(hddf c₃).deriv] at hddfc₃
  have hc₃_pos : 0 < c₃ := hq_pos.trans (hc₁.1.trans hc₃.1)
  have hge2_zero : ∀ n : ℕ, G.coeff (n + 2) = 0 := by
    have hsum_dd : ∑ n ∈ Finset.range (G.derivative.derivative.natDegree + 1),
        G.derivative.derivative.coeff n * c₃ ^ n = 0 := by
      rw [← Polynomial.eval_eq_sum_range]
      exact hddfc₃
    have hnn_dd : ∀ n ∈ Finset.range (G.derivative.derivative.natDegree + 1),
        0 ≤ G.derivative.derivative.coeff n * c₃ ^ n := by
      intro n _
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      have hcoeff_eq : G.coeff (n + 1 + 1) = G.coeff (n + 2) := rfl
      rw [hcoeff_eq]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hG_coeff (n + 2)) (by positivity)) (by positivity))
        (pow_nonneg hc₃_pos.le n)
    intro n
    by_cases hn_deg : G.derivative.derivative.natDegree < n
    · have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt hn_deg
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at h0
      simp only [mul_eq_zero, Nat.cast_add_one_ne_zero, or_false] at h0
      exact h0
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_dd).mp hsum_dd n
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hn_deg)))
      have hpow_ne : c₃ ^ n ≠ 0 := pow_ne_zero n hc₃_pos.ne'
      have h0' : G.derivative.derivative.coeff n = 0 := (mul_eq_zero.mp h0).resolve_right hpow_ne
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at h0'
      simp only [mul_eq_zero, Nat.cast_add_one_ne_zero, or_false] at h0'
      exact h0'
  have hdeg2 : G.natDegree < 2 := by
    refine Nat.lt_succ_of_le ?_
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    exact hge2_zero k
  have heval_lin : ∀ s : ℝ, G.eval s = G.coeff 0 + G.coeff 1 * s := by
    intro s
    rw [Polynomial.eval_eq_sum_range' hdeg2]
    simp [Finset.sum_range_succ]
  have h1_lin : G.coeff 0 + G.coeff 1 = 1 := by
    have := heval_lin 1
    rw [hG_one, mul_one] at this
    exact this.symm
  have hq_lin : G.coeff 0 + G.coeff 1 * q = q := by
    have := heval_lin q
    rw [hq.1.2] at this
    exact this.symm
  have h0_eq : G.coeff 0 = 0 := by
    have hmul : G.coeff 0 * (1 - q) = 0 := by nlinarith [h1_lin, hq_lin]
    exact (mul_eq_zero.mp hmul).resolve_right h1q.ne'
  have heval0 : G.eval 0 = 0 := by
    rw [heval_lin 0, h0_eq, mul_zero, add_zero]
  exact h0_ne heval0

/-- Strict global maximum of `mckppPotential lam (fun s ↦ G.eval s - s)` on `[0, 1]` at the
least fixed point `q ∈ (0, 1]`. -/
theorem mckppPotential_eval_sub_lt_at_leastFixedPoint {lam q s : ℝ} (hlam : 0 < lam)
    {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G)
    (hq : IsLeast {r ∈ Icc 0 1 | G.eval r = r} q) (hq_pos : 0 < q)
    (hs : s ∈ Icc (0 : ℝ) 1) (hsq : s ≠ q) :
    mckppPotential lam (fun r ↦ G.eval r - r) s < mckppPotential lam (fun r ↦ G.eval r - r) q := by
  rcases lt_or_gt_of_ne hsq with hlt | hgt
  · exact mckppPotential_eval_sub_strictMonoOn_Icc hlam hG hq hq_pos
      ⟨hs.1, hlt.le⟩ ⟨hq.1.1.1, le_rfl⟩ hlt
  · have hneg := eval_sub_neg_Ioo_of_pos_leastFixedPoint hG hq hq_pos
    let g : ℝ → ℝ := fun r ↦ G.eval r - r
    let ng : ℝ → ℝ := fun r ↦ -g r
    have hg_cont : Continuous g := (Polynomial.continuous G).sub continuous_id
    have hng_cont : Continuous ng := hg_cont.neg
    have hsplit : mckppPotential lam g s - mckppPotential lam g q =
        2 * lam * ∫ r in q..s, g r := by
      rw [mckppPotential_def, mckppPotential_def, ← mul_sub,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable 0 q) (hg_cont.intervalIntegrable q s)]
      ring
    have hint_pos : 0 < ∫ r in Ioc q s, ng r := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsub : Ioo q s ⊆ Function.support ng ∩ Ioc q s := by
          intro r hr
          rcases eq_or_lt_of_le (hr.2.le.trans hs.2) with rfl | hr_lt
          · linarith [hr.2, hs.2]
          · refine ⟨?_, ⟨hr.1, hr.2.le⟩⟩
            have hgr := hneg r ⟨hr.1, hr_lt⟩
            dsimp [ng, g, Function.support]
            linarith
        exact lt_of_lt_of_le (by simp [hgt]) (MeasureTheory.measure_mono hsub)
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with r hr
        rcases eq_or_lt_of_le (hr.2.trans hs.2) with rfl | hr_lt
        · dsimp [ng, g]; rw [((isProbabilisticGenPoly_iff G).mp hG).2]; norm_num
        · exact neg_nonneg.mpr (hneg r ⟨hr.1, hr_lt⟩).le
      · exact hng_cont.integrableOn_Ioc
    have hint_neg : ∫ r in q..s, g r < 0 := by
      rw [intervalIntegral.integral_of_le hgt.le]
      have hneg_eq : ∫ r in Ioc q s, ng r = -(∫ r in Ioc q s, g r) :=
        MeasureTheory.integral_neg g
      linarith
    have hprod : 2 * lam * ∫ r in q..s, g r < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hint_neg
    linarith

end PotentialMaximum

/-! ### 2. Range Bound, Asymptotic Limit, Uniqueness, and Global Minimality -/

section GlobalUniquenessAndMinimality

/-- Helper: every `[0, 1]`-valued half-line stationary solution vanishing at `0` satisfies
`u x ≤ q` and has energy `E₀ ≤ mckppPotential lam (fun r ↦ G.eval r - r) q` when `0 < q`. -/
private lemma le_leastFixedPoint_and_energy_le_of_pos {lam q : ℝ} (hlam : 0 < lam)
    {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G)
    (hq : IsLeast {s ∈ Icc 0 1 | G.eval s = s} q) (hq_pos : 0 < q) {u : ℝ → ℝ}
    (hu : IsHalfLineStationarySol lam (fun s ↦ G.eval s) u)
    (hu0 : u 0 = 0) (hu_mem : ∀ x ∈ Ici (0 : ℝ), u x ∈ Icc 0 1) :
    (∀ x ∈ Ici (0 : ℝ), u x ≤ q) ∧
      (∀ x ∈ Ioi (0 : ℝ),
        (1 / 2 : ℝ) * (deriv u x) ^ 2 +
          mckppPotential lam (fun r ↦ G.eval r - r) (u x) ≤
          mckppPotential lam (fun r ↦ G.eval r - r) q) := by
  have hu_cd : ContDiffOn ℝ 2 u (Ici 0) := ((isHalfLineStationarySol_iff _ _ _).mp hu).1
  obtain ⟨E₀, hE0, _, hEx_Ioi⟩ := energy_const_of_isHalfLineStationarySol
    (Polynomial.continuous G) hu
  rw [hu0, mckppPotential_zero, add_zero] at hE0
  let V : ℝ → ℝ := mckppPotential lam (fun r ↦ G.eval r - r)
  have hE_le_Vq : E₀ ≤ V q := by
    by_contra hE_gt
    push Not at hE_gt
    let δ := Real.sqrt (2 * (E₀ - V q))
    have hδ : 0 < δ := Real.sqrt_pos.mpr (by linarith)
    have hsq_ge : ∀ x ∈ Ioi (0 : ℝ), δ ^ 2 ≤ (deriv u x) ^ 2 := by
      intro x hx
      have hEx := hEx_Ioi x hx
      have hVx_le : V (u x) ≤ V q := by
        by_cases huxq : u x = q
        · rw [huxq]
        · exact (mckppPotential_eval_sub_lt_at_leastFixedPoint hlam hG hq hq_pos
            (hu_mem x hx.le) huxq).le
      rw [Real.sq_sqrt (by linarith)]
      linarith
    have hne0 : ∀ x ∈ Ioi (0 : ℝ), deriv u x ≠ 0 := fun x hx h0_eq ↦ by
      have := hsq_ge x hx
      rw [h0_eq, zero_pow two_ne_zero] at this
      nlinarith [sq_pos_of_pos hδ]
    have hd_cont : ContinuousOn (deriv u) (Ioi 0) :=
      (continuousOn_derivWithin_of_contDiffOn_two_Ici hu_cd).mono Ioi_subset_Ici_self |>.congr
        fun x hx ↦ (derivWithin_Ici_eq_deriv hx).symm
    have hsign : (∀ x ∈ Ioi (0 : ℝ), δ ≤ deriv u x) ∨
        (∀ x ∈ Ioi (0 : ℝ), deriv u x ≤ -δ) := by
      rcases lt_or_gt_of_ne (hne0 1 zero_lt_one) with h1_neg | h1_pos
      · right; intro x hx
        have hneg : deriv u x < 0 := by
          by_contra hx_ge; push Not at hx_ge
          have hx_pos : 0 < deriv u x := lt_of_le_of_ne hx_ge (hne0 x hx).symm
          have hconn : IsPreconnected (Icc (min 1 x) (max 1 x)) := isPreconnected_Icc
          have hsub : Icc (min 1 x) (max 1 x) ⊆ Ioi (0 : ℝ) := fun y hy ↦
            (lt_min zero_lt_one hx).trans_le hy.1
          have h0_mem : (0 : ℝ) ∈ Icc (deriv u (min 1 x)) (deriv u (max 1 x)) ∨
              (0 : ℝ) ∈ Icc (deriv u (max 1 x)) (deriv u (min 1 x)) := by
            rcases le_total 1 x with h1x | hx1
            · left; simp only [min_eq_left h1x, max_eq_right h1x]; exact ⟨h1_neg.le, hx_pos.le⟩
            · right; simp only [min_eq_right hx1, max_eq_left hx1]; exact ⟨h1_neg.le, hx_pos.le⟩
          obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Icc (min 1 x) (max 1 x), deriv u z = 0 := by
            rcases h0_mem with h | h
            · exact hconn.intermediate_value (left_mem_Icc.mpr min_le_max)
                (right_mem_Icc.mpr min_le_max) (hd_cont.mono hsub) h
            · exact hconn.intermediate_value (right_mem_Icc.mpr min_le_max)
                (left_mem_Icc.mpr min_le_max) (hd_cont.mono hsub) h
          exact hne0 z (hsub hz) hz0
        have hsq := hsq_ge x hx; nlinarith
      · left; intro x hx
        have hpos : 0 < deriv u x := by
          by_contra hx_le; push Not at hx_le
          have hx_neg : deriv u x < 0 := lt_of_le_of_ne hx_le (hne0 x hx)
          have hconn : IsPreconnected (Icc (min 1 x) (max 1 x)) := isPreconnected_Icc
          have hsub : Icc (min 1 x) (max 1 x) ⊆ Ioi (0 : ℝ) := fun y hy ↦
            (lt_min zero_lt_one hx).trans_le hy.1
          have h0_mem : (0 : ℝ) ∈ Icc (deriv u (min 1 x)) (deriv u (max 1 x)) ∨
              (0 : ℝ) ∈ Icc (deriv u (max 1 x)) (deriv u (min 1 x)) := by
            rcases le_total 1 x with h1x | hx1
            · right; simp only [min_eq_left h1x, max_eq_right h1x]; exact ⟨hx_neg.le, h1_pos.le⟩
            · left; simp only [min_eq_right hx1, max_eq_left hx1]; exact ⟨hx_neg.le, h1_pos.le⟩
          obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Icc (min 1 x) (max 1 x), deriv u z = 0 := by
            rcases h0_mem with h | h
            · exact hconn.intermediate_value (left_mem_Icc.mpr min_le_max)
                (right_mem_Icc.mpr min_le_max) (hd_cont.mono hsub) h
            · exact hconn.intermediate_value (right_mem_Icc.mpr min_le_max)
                (left_mem_Icc.mpr min_le_max) (hd_cont.mono hsub) h
          exact hne0 z (hsub hz) hz0
        have hsq := hsq_ge x hx; nlinarith
    let M : ℝ := 2 / δ
    have hM_pos : 0 < M := div_pos zero_lt_two hδ
    have hcM : ContinuousOn u (Icc 0 M) :=
      (continuousOn_of_contDiffOn_two_Ici hu_cd).mono Icc_subset_Ici_self
    have hdM : DifferentiableOn ℝ u (Ioo 0 M) := fun y hy ↦
      (hasDerivAt_of_contDiffOn_two_Ici hu_cd hy.1).1.differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u hM_pos hcM hdM
    have huM_mem := hu_mem M hM_pos.le
    rw [hu0, sub_zero, sub_zero] at hslope
    have hmul : deriv u ξ * M = u M := by rw [hslope, div_mul_cancel₀ _ hM_pos.ne']
    have hδM : δ * M = 2 := by dsimp [M]; field_simp [hδ.ne']
    rcases hsign with hpos_sign | hneg_sign
    · have hle : 2 ≤ u M := by
        calc (2 : ℝ) = δ * M := hδM.symm
          _ ≤ deriv u ξ * M := mul_le_mul_of_nonneg_right (hpos_sign ξ hξ.1) hM_pos.le
          _ = u M := hmul
      linarith [huM_mem.2]
    · have hle : u M ≤ -2 := by
        calc u M = deriv u ξ * M := hmul.symm
          _ ≤ (-δ) * M := mul_le_mul_of_nonneg_right (hneg_sign ξ hξ.1) hM_pos.le
          _ = -2 := by linarith
      linarith [huM_mem.1]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_contra hx_gt
    push Not at hx_gt
    have hu_cont : ContinuousOn u (Icc 0 x) :=
      (continuousOn_of_contDiffOn_two_Ici hu_cd).mono Icc_subset_Ici_self
    have hq_mem : q ∈ Icc (u 0) (u x) := ⟨by linarith, hx_gt.le⟩
    obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc (mem_Ici.mp hx) hu_cont hq_mem
    have hx₁_pos : 0 < x₁ := by
      rcases eq_or_lt_of_le hx₁_mem.1 with rfl | hpos
      · linarith
      · exact hpos
    have hEx₁ := hEx_Ioi x₁ hx₁_pos
    rw [hx₁_eq] at hEx₁
    have hsq0 : (deriv u x₁) ^ 2 ≤ 0 := by
      have : (1 / 2 : ℝ) * (deriv u x₁) ^ 2 + V q ≤ V q := by linarith [hEx₁, hE_le_Vq]
      linarith
    have hder0 : deriv u x₁ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    have hdw0 : derivWithin u (Ici 0) x₁ = 0 := by
      rw [derivWithin_Ici_eq_deriv hx₁_pos, hder0]
    have hconst := eq_const_of_val_eq_and_deriv_eq_zero hu q
      (IsProbabilisticGenPoly.polynomial_lipschitz_around_root hlam hq.1.2
        (continuousOn_of_contDiffOn_two_Ici hu_cd))
      hx₁_pos.le hx₁_eq hdw0 x hx
    linarith
  · linarith [hEx_Ioi x hx, hE_le_Vq]

/-- Every `[0, 1]`-valued half-line stationary solution vanishing at `0` satisfies `u x ∈ [0, q]`
for all `x ≥ 0` and converges to `q` as `x → +∞`, where `q ∈ [0, 1]` is the least fixed point
of `G`. -/
theorem mem_Icc_leastFixedPoint_and_tendsto_of_isHalfLineStationarySol {lam q : ℝ} (hlam : 0 < lam)
    {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G)
    (hq : IsLeast {s ∈ Icc 0 1 | G.eval s = s} q) {u : ℝ → ℝ}
    (hu : IsHalfLineStationarySol lam (fun s ↦ G.eval s) u)
    (hu0 : u 0 = 0) (hu_mem : ∀ x ∈ Ici (0 : ℝ), u x ∈ Icc 0 1) :
    (∀ x ∈ Ici (0 : ℝ), u x ∈ Icc 0 q) ∧ Tendsto u atTop (𝓝 q) := by
  rcases eq_or_lt_of_le hq.1.1.1 with hq0 | hq_pos
  · subst hq0
    have h0 : G.eval 0 = 0 :=
      (IsProbabilisticGenPoly.least_fixedPoint_eq_zero_iff hq).mp rfl
    have heq := eqOn_zero_of_q_zero hlam hG h0 hu hu0 hu_mem
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [heq hx]; exact ⟨le_rfl, le_rfl⟩
    · exact tendsto_const_nhds.congr' (by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx; exact (heq hx).symm)
  · have hu_cd : ContDiffOn ℝ 2 u (Ici 0) := ((isHalfLineStationarySol_iff _ _ _).mp hu).1
    obtain ⟨hu_le_q, _⟩ := le_leastFixedPoint_and_energy_le_of_pos hlam hG hq hq_pos hu hu0 hu_mem
    have hu_Icc_q : ∀ x ∈ Ici (0 : ℝ), u x ∈ Icc 0 q := fun x hx ↦
      ⟨(hu_mem x hx).1, hu_le_q x hx⟩
    have hdd_nonpos : ∀ x ∈ Ioi (0 : ℝ), deriv (deriv u) x ≤ 0 := by
      intro x hx
      rw [deriv_deriv_eq_of_isHalfLineStationarySol hu hx]
      have hmem := hu_Icc_q x hx.le
      rcases eq_or_lt_of_le hmem.2 with hxq | hxlt
      · rw [hxq, hq.1.2, sub_self, mul_zero]
      · have hpos := (IsProbabilisticGenPoly.eval_sub_pos_and_strictAntiOn hG hq hq_pos).1
          (u x) ⟨hmem.1, hxlt⟩
        nlinarith
    have hmono : MonotoneOn u (Ici 0) :=
      monotoneOn_of_deriv_deriv_nonpos hu_cd (fun x hx ↦ (hu_mem x hx).1) hdd_nonpos
    let L : ℝ := sSup (u '' Ici 0)
    have himg_ne : (u '' Ici (0 : ℝ)).Nonempty := ⟨u 0, 0, le_rfl, rfl⟩
    have himg_bdd : BddAbove (u '' Ici (0 : ℝ)) := ⟨q, by
      rintro _ ⟨x, hx, rfl⟩
      exact hu_le_q x hx⟩
    have hL_le_q : L ≤ q := csSup_le himg_ne (by rintro _ ⟨x, hx, rfl⟩; exact hu_le_q x hx)
    have h0_le_L : 0 ≤ L := by
      have : u 0 ≤ L := le_csSup himg_bdd ⟨0, le_rfl, rfl⟩
      linarith
    have hL_eq_q : L = q := by
      by_contra hL_ne
      have hL_lt : L < q := lt_of_le_of_ne hL_le_q hL_ne
      have hgL_pos : 0 < G.eval L - L :=
        (IsProbabilisticGenPoly.eval_sub_pos_and_strictAntiOn hG hq hq_pos).1 L ⟨h0_le_L, hL_lt⟩
      let c : ℝ := 2 * lam * (G.eval L - L)
      have hc : 0 < c := by positivity
      have hdd_le : ∀ x ∈ Ioi (0 : ℝ), deriv (deriv u) x ≤ -c := by
        intro x hx
        rw [deriv_deriv_eq_of_isHalfLineStationarySol hu hx]
        have hux_le_L : u x ≤ L := le_csSup himg_bdd ⟨x, hx.le, rfl⟩
        have hanti : G.eval L - L ≤ G.eval (u x) - u x := by
          rcases eq_or_lt_of_le hux_le_L with heq | hlt
          · rw [heq]
          · exact ((IsProbabilisticGenPoly.strictAntiOn_eval_sub hG hq hq_pos)
              (hu_Icc_q x hx.le) ⟨h0_le_L, hL_le_q⟩ hlt).le
        dsimp [c]
        nlinarith
      exact absurd_of_deriv_deriv_le_neg_const hu_cd (fun x hx ↦ (hu_mem x hx).1) hc hdd_le
    refine ⟨hu_Icc_q, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    have hlt_sup : q - ε < sSup (u '' Ici 0) := by linarith [hL_eq_q]
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_gt⟩ := exists_lt_of_lt_csSup himg_ne hlt_sup
    refine ⟨x₀, fun x hx ↦ ?_⟩
    have hx_mem : x ∈ Ici (0 : ℝ) := (mem_Ici.mp hx₀).trans hx
    have hle1 : u x₀ ≤ u x := hmono hx₀ hx_mem hx
    have hle2 : u x ≤ q := hu_le_q x hx_mem
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- Uniqueness among `[0, 1]`-valued half-line stationary solutions vanishing at `0` for any
probabilistic generating polynomial `G`. -/
theorem eqOn_of_mem_Icc_isHalfLineStationarySol {lam : ℝ} (hlam : 0 < lam)
    {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsHalfLineStationarySol lam (fun s ↦ G.eval s) u₁)
    (hu₂ : IsHalfLineStationarySol lam (fun s ↦ G.eval s) u₂)
    (hu₁0 : u₁ 0 = 0) (hu₂0 : u₂ 0 = 0)
    (hu₁_mem : ∀ x ∈ Ici (0 : ℝ), u₁ x ∈ Icc 0 1)
    (hu₂_mem : ∀ x ∈ Ici (0 : ℝ), u₂ x ∈ Icc 0 1) :
    EqOn u₁ u₂ (Ici 0) := by
  obtain ⟨q, hq⟩ := IsProbabilisticGenPoly.exists_isLeast_fixedPoint hG
  rcases eq_or_lt_of_le hq.1.1.1 with hq0 | hq_pos
  · subst hq0
    have h0 : G.eval 0 = 0 :=
      (IsProbabilisticGenPoly.least_fixedPoint_eq_zero_iff hq).mp rfl
    have h1 := eqOn_zero_of_q_zero hlam hG h0 hu₁ hu₁0 hu₁_mem
    have h2 := eqOn_zero_of_q_zero hlam hG h0 hu₂ hu₂0 hu₂_mem
    exact fun x hx ↦ (h1 hx).trans (h2 hx).symm
  · obtain ⟨h1_mem, h1_tend⟩ :=
      mem_Icc_leastFixedPoint_and_tendsto_of_isHalfLineStationarySol hlam hG hq hu₁ hu₁0 hu₁_mem
    obtain ⟨h2_mem, h2_tend⟩ :=
      mem_Icc_leastFixedPoint_and_tendsto_of_isHalfLineStationarySol hlam hG hq hu₂ hu₂0 hu₂_mem
    have hanti := IsProbabilisticGenPoly.strictAntiOn_eval_sub hG hq hq_pos
    have hle12 := elliptic_comparison_Icc hlam hanti hu₁ hu₂ h1_mem h2_mem
      (by linarith [hu₁0, hu₂0]) h1_tend h2_tend
    have hle21 := elliptic_comparison_Icc hlam hanti hu₂ hu₁ h2_mem h1_mem
      (by linarith [hu₁0, hu₂0]) h2_tend h1_tend
    exact fun x hx ↦ le_antisymm (hle12 x hx) (hle21 x hx)

/-- Global minimality: the unique `[0, 1]`-valued half-line stationary solution `u` vanishing at `0`
satisfies `u x ≤ v x` for every non-negative half-line stationary solution `v` on `[0, ∞)`. -/
theorem le_of_nonneg_isHalfLineStationarySol {lam : ℝ} (hlam : 0 < lam)
    {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G) {u v : ℝ → ℝ}
    (hu : IsHalfLineStationarySol lam (fun s ↦ G.eval s) u)
    (hu0 : u 0 = 0) (hu_mem : ∀ x ∈ Ici (0 : ℝ), u x ∈ Icc 0 1)
    (hv : IsHalfLineStationarySol lam (fun s ↦ G.eval s) v)
    (hv_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ v x) :
    ∀ x ∈ Ici (0 : ℝ), u x ≤ v x := by
  obtain ⟨q, hq⟩ := IsProbabilisticGenPoly.exists_isLeast_fixedPoint hG
  obtain ⟨hu_Icc_q, hu_tend⟩ :=
    mem_Icc_leastFixedPoint_and_tendsto_of_isHalfLineStationarySol hlam hG hq hu hu0 hu_mem
  rcases eq_or_lt_of_le hq.1.1.1 with hq0 | hq_pos
  · subst hq0
    intro x hx
    exact (hu_Icc_q x hx).2.trans (hv_nonneg x hx)
  · have hu_cd : ContDiffOn ℝ 2 u (Ici 0) := ((isHalfLineStationarySol_iff _ _ _).mp hu).1
    have hv_cd : ContDiffOn ℝ 2 v (Ici 0) := ((isHalfLineStationarySol_iff _ _ _).mp hv).1
    by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx₀, hvx₀_lt⟩ := hnot
    let V : ℝ → ℝ := mckppPotential lam (fun r ↦ G.eval r - r)
    obtain ⟨_, hEu_le⟩ := le_leastFixedPoint_and_energy_le_of_pos hlam hG hq hq_pos hu hu0 hu_mem
    obtain ⟨Ev, hEv0, hEv_Ici, hEv_Ioi⟩ := energy_const_of_isHalfLineStationarySol
      (Polynomial.continuous G) hv
    have hV_mono := mckppPotential_eval_sub_strictMonoOn_Icc hlam hG hq hq_pos
    have hanti := IsProbabilisticGenPoly.strictAntiOn_eval_sub hG hq hq_pos
    by_cases hEv_lt : Ev < V q
    · have hv_lt_q : ∀ x ∈ Ici (0 : ℝ), v x < q := by
        intro x hx
        by_contra hx_ge
        push Not at hx_ge
        have hvx₀_lt_q : v x₀ < q := hvx₀_lt.trans_le (hu_Icc_q x₀ hx₀).2
        have hex_xq : ∃ xq ∈ Ici (0 : ℝ), v xq = q := by
          rcases le_total x₀ x with hx₀x | hxx₀
          · have hv_cont : ContinuousOn v (Icc x₀ x) :=
              (continuousOn_of_contDiffOn_two_Ici hv_cd).mono fun s hs ↦
                (mem_Ici.mp hx₀).trans hs.1
            obtain ⟨xq, hxq_mem, hxq_eq⟩ :=
              intermediate_value_Icc hx₀x hv_cont ⟨hvx₀_lt_q.le, hx_ge⟩
            exact ⟨xq, (mem_Ici.mp hx₀).trans hxq_mem.1, hxq_eq⟩
          · have hv_cont : ContinuousOn v (Icc x x₀) :=
              (continuousOn_of_contDiffOn_two_Ici hv_cd).mono fun s hs ↦
                (mem_Ici.mp hx).trans hs.1
            obtain ⟨xq, hxq_mem, hxq_eq⟩ :=
              intermediate_value_Icc' hxx₀ hv_cont ⟨hvx₀_lt_q.le, hx_ge⟩
            exact ⟨xq, (mem_Ici.mp hx).trans hxq_mem.1, hxq_eq⟩
        obtain ⟨xq, hxq_Ici, hxq_eq⟩ := hex_xq
        have hEq := hEv_Ici xq hxq_Ici
        rw [hxq_eq] at hEq
        have hsq_nn : 0 ≤ (1 / 2 : ℝ) * (derivWithin v (Ici 0) xq) ^ 2 := by positivity
        linarith
      have hEv_nonneg : 0 ≤ Ev := by
        have hv0_mem : v 0 ∈ Icc 0 q := ⟨hv_nonneg 0 le_rfl, (hv_lt_q 0 le_rfl).le⟩
        have hV0_le : V 0 ≤ V (v 0) := hV_mono.monotoneOn ⟨le_rfl, hq_pos.le⟩ hv0_mem hv0_mem.1
        have hsq_nn : 0 ≤ (1 / 2 : ℝ) * (derivWithin v (Ici 0) 0) ^ 2 := by positivity
        have hVz : V 0 = 0 := mckppPotential_zero lam _
        linarith [hEv_Ici 0 le_rfl]
      have hV_cont : ContinuousOn V (Icc 0 q) :=
        (continuous_iff_continuousAt.mpr fun s ↦
          (hasDerivAt_mckppPotential lam
            ((Polynomial.continuous G).sub continuous_id) s).continuousAt).continuousOn
      have hVz : V 0 = 0 := mckppPotential_zero lam _
      obtain ⟨s_star, hs_star_mem, hs_star_eq⟩ :=
        intermediate_value_Icc hq_pos.le hV_cont ⟨by linarith, hEv_lt.le⟩
      have hs_star_lt : s_star < q := by
        rcases eq_or_lt_of_le hs_star_mem.2 with rfl | hlt
        · linarith
        · exact hlt
      have hv_le_star : ∀ x ∈ Ici (0 : ℝ), v x ≤ s_star := by
        intro x hx
        by_contra hgt
        push Not at hgt
        have hvx_mem : v x ∈ Icc 0 q := ⟨hv_nonneg x hx, (hv_lt_q x hx).le⟩
        have hV_gt : V s_star < V (v x) := hV_mono hs_star_mem hvx_mem hgt
        have hEx := hEv_Ici x hx
        have hsq_nn : 0 ≤ (1 / 2 : ℝ) * (derivWithin v (Ici 0) x) ^ 2 := by positivity
        linarith
      have hgs_pos : 0 < G.eval s_star - s_star :=
        (IsProbabilisticGenPoly.eval_sub_pos_and_strictAntiOn hG hq hq_pos).1
          s_star ⟨hs_star_mem.1, hs_star_lt⟩
      let c : ℝ := 2 * lam * (G.eval s_star - s_star)
      have hc : 0 < c := by positivity
      have hdd_le : ∀ x ∈ Ioi (0 : ℝ), deriv (deriv v) x ≤ -c := by
        intro x hx
        rw [deriv_deriv_eq_of_isHalfLineStationarySol hv hx]
        have hvx_le := hv_le_star x hx.le
        have hanti_s : G.eval s_star - s_star ≤ G.eval (v x) - v x := by
          rcases eq_or_lt_of_le hvx_le with heq | hlt
          · rw [heq]
          · exact (hanti ⟨hv_nonneg x hx.le, (hv_lt_q x hx.le).le⟩ hs_star_mem hlt).le
        dsimp [c]
        nlinarith
      exact absurd_of_deriv_deriv_le_neg_const hv_cd hv_nonneg hc hdd_le
    · push Not at hEv_lt
      have hu₀_pos : 0 < u x₀ := lt_of_le_of_lt (hv_nonneg x₀ hx₀) hvx₀_lt
      have hx₀_pos : 0 < x₀ := by
        rcases eq_or_lt_of_le (mem_Ici.mp hx₀) with rfl | hpos
        · linarith
        · exact hpos
      have hvx₀_mem : v x₀ ∈ Icc 0 q := ⟨hv_nonneg x₀ hx₀, hvx₀_lt.le.trans (hu_Icc_q x₀ hx₀).2⟩
      have hV_lt : V (v x₀) < V (u x₀) := hV_mono hvx₀_mem (hu_Icc_q x₀ hx₀) hvx₀_lt
      have hEu_x₀ := hEu_le x₀ hx₀_pos
      have hEv_x₀ := hEv_Ioi x₀ hx₀_pos
      have hder_sq_lt : (deriv u x₀) ^ 2 < (deriv v x₀) ^ 2 := by linarith
      have hder_v_ne : deriv v x₀ ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero] at hder_sq_lt
        nlinarith [sq_nonneg (deriv u x₀)]
      rcases lt_or_gt_of_ne hder_v_ne with hdv_neg | hdv_pos
      · have hv_le_vx₀ : ∀ t ∈ Ici (0 : ℝ), v (x₀ + t) ≤ v x₀ := by
          intro t ht
          by_contra ht_gt
          push Not at ht_gt
          have ht_pos : 0 < t := by
            rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
            · simp at ht_gt
            · exact hpos
          have hv_cont_t : ContinuousOn v (Icc x₀ (x₀ + t)) :=
            (continuousOn_of_contDiffOn_two_Ici hv_cd).mono fun s hs ↦
              hx₀_pos.le.trans hs.1
          obtain ⟨x_min, hx_min_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn
            ⟨x₀, le_rfl, by linarith⟩ hv_cont_t
          have hslope := hasDerivAt_iff_tendsto_slope_zero.mp
            (hasDerivAt_of_contDiffOn_two_Ici hv_cd hx₀_pos).1
          have hev_neg : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (v (x₀ + s) - v x₀) < 0 :=
            (hslope.mono_left (nhdsGT_le_nhdsNE 0)).eventually (gt_mem_nhds hdv_neg)
          have hev_Ioo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 t := Ioo_mem_nhdsGT ht_pos
          obtain ⟨s, hs_neg, hs_Ioo⟩ := (hev_neg.and hev_Ioo).exists
          rw [smul_eq_mul] at hs_neg
          have hv_drop : v (x₀ + s) < v x₀ := by
            by_contra hge
            push Not at hge
            have hnn : 0 ≤ s⁻¹ * (v (x₀ + s) - v x₀) :=
              mul_nonneg (inv_nonneg.mpr hs_Ioo.1.le) (sub_nonneg.mpr hge)
            exact not_le_of_gt hs_neg hnn
          have hx_min_lt : v x_min < v x₀ :=
            lt_of_le_of_lt (hx_min ⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.2]⟩) hv_drop
          have hx₀_lt_min : x₀ < x_min := by
            rcases eq_or_lt_of_le hx_min_mem.1 with rfl | hlt
            · linarith
            · exact hlt
          have hmin_lt_end : x_min < x₀ + t := by
            rcases eq_or_lt_of_le hx_min_mem.2 with heq | hlt
            · rw [heq] at hx_min_lt; linarith
            · exact hlt
          have hloc_min : IsLocalMin v x_min :=
            hx_min.isLocalMin (Icc_mem_nhds hx₀_lt_min hmin_lt_end)
          have hder_min : deriv v x_min = 0 := hloc_min.deriv_eq_zero
          have hEx_min := hEv_Ioi x_min (hx₀_pos.trans hx₀_lt_min)
          rw [hder_min, zero_pow two_ne_zero, mul_zero, zero_add] at hEx_min
          have hvmin_mem : v x_min ∈ Icc 0 q :=
            ⟨hv_nonneg x_min (hx₀_pos.le.trans hx_min_mem.1),
              hx_min_lt.le.trans hvx₀_mem.2⟩
          have hV_min_lt : V (v x_min) < V q :=
            hV_mono hvmin_mem ⟨hq.1.1.1, le_rfl⟩ (hx_min_lt.trans_le hvx₀_mem.2)
          linarith
        let w : ℝ → ℝ := fun t ↦ v (x₀ + t)
        have hw_cd : ContDiffOn ℝ 2 w (Ici 0) :=
          hv_cd.comp ((contDiff_const.add contDiff_id).contDiffOn) fun t ht ↦
            mem_Ici.mpr (add_nonneg hx₀_pos.le (mem_Ici.mp ht))
        have hw_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ w t := fun t ht ↦
          hv_nonneg (x₀ + t) (add_nonneg hx₀_pos.le (mem_Ici.mp ht))
        have hgx₀_pos : 0 < G.eval (v x₀) - v x₀ :=
          (IsProbabilisticGenPoly.eval_sub_pos_and_strictAntiOn hG hq hq_pos).1
            (v x₀) ⟨hv_nonneg x₀ hx₀, hvx₀_lt.trans_le (hu_Icc_q x₀ hx₀).2⟩
        let c : ℝ := 2 * lam * (G.eval (v x₀) - v x₀)
        have hc : 0 < c := by positivity
        have hw_dd : ∀ t ∈ Ioi (0 : ℝ), deriv (deriv w) t ≤ -c := by
          intro t ht
          have hxt_pos : 0 < x₀ + t := by linarith [hx₀_pos, mem_Ioi.mp ht]
          have hshift : ∀ s : ℝ, HasDerivAt (fun r ↦ x₀ + r) 1 s := fun s ↦ by
            simpa using (hasDerivAt_id s).const_add x₀
          have hnhds : deriv w =ᶠ[𝓝 t] fun s ↦ deriv v (x₀ + s) := by
            filter_upwards [Ioi_mem_nhds ht] with s hs
            have hxs_pos : 0 < x₀ + s := by linarith [hx₀_pos, mem_Ioi.mp hs]
            have hcomp := (hasDerivAt_of_contDiffOn_two_Ici hv_cd hxs_pos).1.comp s (hshift s)
            simpa only [Function.comp_def, mul_one] using hcomp.deriv
          have h2 : HasDerivAt (fun s ↦ deriv v (x₀ + s)) (deriv (deriv v) (x₀ + t)) t := by
            have hcomp := (hasDerivAt_of_contDiffOn_two_Ici hv_cd hxt_pos).2.comp t (hshift t)
            simpa only [Function.comp_def, mul_one] using hcomp
          rw [hnhds.deriv_eq, h2.deriv, deriv_deriv_eq_of_isHalfLineStationarySol hv hxt_pos]
          have hvt_le : v (x₀ + t) ≤ v x₀ := hv_le_vx₀ t (mem_Ioi.mp ht).le
          have hanti_v : G.eval (v x₀) - v x₀ ≤ G.eval (v (x₀ + t)) - v (x₀ + t) := by
            rcases eq_or_lt_of_le hvt_le with heq | hlt
            · rw [heq]
            · exact (hanti ⟨hv_nonneg (x₀ + t) hxt_pos.le, hvt_le.trans hvx₀_mem.2⟩
                hvx₀_mem hlt).le
          dsimp [c]
          nlinarith
        exact absurd_of_deriv_deriv_le_neg_const hw_cd hw_nonneg hc hw_dd
      · have hdu_lt_dv : deriv u x₀ < deriv v x₀ := by nlinarith
        let d : ℝ → ℝ := fun x ↦ u x - v x
        have hd_cont : ContinuousOn d (Icc 0 x₀) :=
          ((continuousOn_of_contDiffOn_two_Ici hu_cd).sub
            (continuousOn_of_contDiffOn_two_Ici hv_cd)).mono Icc_subset_Ici_self
        obtain ⟨x₁, hx₁_mem, hx₁_max⟩ :=
          isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hx₀_pos.le⟩ hd_cont
        have hdx₀_pos : 0 < d x₀ := sub_pos.mpr hvx₀_lt
        have hdx₁_ge : d x₀ ≤ d x₁ := hx₁_max (⟨hx₀_pos.le, le_rfl⟩ : x₀ ∈ Icc 0 x₀)
        have hx₁_pos : 0 < x₁ := by
          rcases eq_or_lt_of_le hx₁_mem.1 with rfl | hpos
          · have hd0 : d 0 ≤ 0 := by dsimp [d]; linarith [hu0, hv_nonneg 0 le_rfl]
            linarith
          · exact hpos
        have hx₁_lt_x₀ : x₁ < x₀ := by
          have hd_x₀ : HasDerivAt d (deriv u x₀ - deriv v x₀) x₀ :=
            (hasDerivAt_of_contDiffOn_two_Ici hu_cd hx₀_pos).1.sub
              (hasDerivAt_of_contDiffOn_two_Ici hv_cd hx₀_pos).1
          have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd_x₀
          have hev_neg : ∀ᶠ s in 𝓝[<] (0 : ℝ),
              s⁻¹ • (d (x₀ + s) - d x₀) <
                deriv u x₀ - deriv v x₀ + (deriv v x₀ - deriv u x₀) / 2 :=
            (hslope.mono_left (nhdsLT_le_nhdsNE 0)).eventually (gt_mem_nhds (by linarith))
          have hev_Ioo : ∀ᶠ s in 𝓝[<] (0 : ℝ), s ∈ Ioo (-x₀) 0 :=
            Ioo_mem_nhdsLT (by linarith)
          obtain ⟨s, hs_neg, hs_Ioo⟩ := (hev_neg.and hev_Ioo).exists
          rw [smul_eq_mul] at hs_neg
          have hdiff_pos : 0 < d (x₀ + s) - d x₀ := by
            have hprod_neg : s⁻¹ * (d (x₀ + s) - d x₀) < 0 := by linarith
            exact ((mul_neg_iff.mp hprod_neg).resolve_left fun h ↦
              by linarith [inv_lt_zero.mpr hs_Ioo.2, h.1]).2
          have hx₀s_mem : x₀ + s ∈ Icc 0 x₀ := ⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.2]⟩
          have hdx₁_gt : d x₀ < d x₁ := lt_of_lt_of_le (by linarith) (hx₁_max hx₀s_mem)
          rcases eq_or_lt_of_le hx₁_mem.2 with heq | hlt
          · rw [heq] at hdx₁_gt; linarith
          · exact hlt
        have hmax_loc : IsLocalMax d x₁ :=
          hx₁_max.isLocalMax (Icc_mem_nhds hx₁_pos hx₁_lt_x₀)
        have hd_cd : ContDiffAt ℝ 2 d x₁ :=
          (contDiffAt_two_of_contDiffOn_two_Ici hu_cd hx₁_pos).sub
            (contDiffAt_two_of_contDiffOn_two_Ici hv_cd hx₁_pos)
        have hdd_nonpos : deriv (deriv d) x₁ ≤ 0 :=
          TauCeti.deriv_deriv_nonpos_of_isLocalMax hd_cd.continuousAt hmax_loc
        have hdd_eq : deriv (deriv d) x₁ = deriv (deriv u) x₁ - deriv (deriv v) x₁ := by
          obtain ⟨_, hu₂⟩ := hasDerivAt_of_contDiffOn_two_Ici hu_cd hx₁_pos
          obtain ⟨_, hv₂⟩ := hasDerivAt_of_contDiffOn_two_Ici hv_cd hx₁_pos
          have hnhds : deriv d =ᶠ[𝓝 x₁] fun y ↦ deriv u y - deriv v y := by
            filter_upwards [Ioi_mem_nhds hx₁_pos] with y hy
            obtain ⟨hy1, _⟩ := hasDerivAt_of_contDiffOn_two_Ici hu_cd hy
            obtain ⟨hy2, _⟩ := hasDerivAt_of_contDiffOn_two_Ici hv_cd hy
            exact (hy1.sub hy2).deriv
          rw [hnhds.deriv_eq]
          exact (hu₂.sub hv₂).deriv
        have hode_u := deriv_deriv_eq_of_isHalfLineStationarySol hu hx₁_pos
        have hode_v := deriv_deriv_eq_of_isHalfLineStationarySol hv hx₁_pos
        have hlt_x₁ : v x₁ < u x₁ := sub_pos.mp (lt_of_lt_of_le hdx₀_pos hdx₁_ge)
        have hvx₁_mem : v x₁ ∈ Icc 0 q :=
          ⟨hv_nonneg x₁ hx₁_pos.le, hlt_x₁.le.trans (hu_Icc_q x₁ hx₁_pos.le).2⟩
        have hanti_x₁ : G.eval (u x₁) - u x₁ < G.eval (v x₁) - v x₁ :=
          hanti hvx₁_mem (hu_Icc_q x₁ hx₁_pos.le) hlt_x₁
        rw [hdd_eq, hode_u, hode_v] at hdd_nonpos
        nlinarith

end GlobalUniquenessAndMinimality

/-! ### 3. Critical Binary Corollaries and Bundled `C(Ici 0, ℝ)` Forms -/

section BinaryAndBundled

private noncomputable def binaryGenPoly : Polynomial ℝ :=
  Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2

private lemma binaryGenPoly_eval (s : ℝ) : binaryGenPoly.eval s = (1 + s ^ 2) / 2 := by
  dsimp [binaryGenPoly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

private lemma binaryGenPoly_isProbabilistic : IsProbabilisticGenPoly binaryGenPoly := by
  rw [isProbabilisticGenPoly_iff]
  refine ⟨fun n ↦ ?_, by simp [binaryGenPoly_eval]⟩
  dsimp [binaryGenPoly]
  simp only [Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

/-- Uniqueness of `PaperLib.ProbabilityTheory.binaryExplicitSol` among `[0, 1]`-valued half-line
stationary solutions of `0 = (1/2) u'' + lam * ((1 + u^2)/2 - u)` vanishing at `0`. -/
theorem binaryExplicitSol_eqOn_of_mem_Icc {lam : ℝ} (hlam : 0 < lam) {u : ℝ → ℝ}
    (hu : IsHalfLineStationarySol lam (fun s ↦ (1 + s ^ 2) / 2) u)
    (hu0 : u 0 = 0) (hu_mem : ∀ x ∈ Ici (0 : ℝ), u x ∈ Icc 0 1) :
    EqOn u (binaryExplicitSol lam) (Ici 0) := by
  have hfun : (fun s ↦ (1 + s ^ 2) / 2) = fun s ↦ binaryGenPoly.eval s := by
    ext s
    exact (binaryGenPoly_eval s).symm
  rw [hfun] at hu
  have hbin :
      IsHalfLineStationarySol lam (fun s ↦ binaryGenPoly.eval s) (binaryExplicitSol lam) := by
    rw [← hfun]
    exact isHalfLineStationarySol_binaryExplicitSol hlam.le
  exact eqOn_of_mem_Icc_isHalfLineStationarySol hlam binaryGenPoly_isProbabilistic
    hu hbin hu0 (binaryExplicitSol_zero lam) hu_mem (fun _ hx ↦ binaryExplicitSol_mem_Icc lam hx)

/-- Global minimality of `PaperLib.ProbabilityTheory.binaryExplicitSol` among all non-negative
half-line stationary solutions of `0 = (1/2) u'' + lam * ((1 + u^2)/2 - u)`. -/
theorem binaryExplicitSol_le_of_nonneg {lam : ℝ} (hlam : 0 < lam) {v : ℝ → ℝ}
    (hv : IsHalfLineStationarySol lam (fun s ↦ (1 + s ^ 2) / 2) v)
    (hv_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ v x) :
    ∀ x ∈ Ici (0 : ℝ), binaryExplicitSol lam x ≤ v x := by
  have hfun : (fun s ↦ (1 + s ^ 2) / 2) = fun s ↦ binaryGenPoly.eval s := by
    ext s
    exact (binaryGenPoly_eval s).symm
  rw [hfun] at hv
  have hbin :
      IsHalfLineStationarySol lam (fun s ↦ binaryGenPoly.eval s) (binaryExplicitSol lam) := by
    rw [← hfun]
    exact isHalfLineStationarySol_binaryExplicitSol hlam.le
  exact le_of_nonneg_isHalfLineStationarySol hlam binaryGenPoly_isProbabilistic
    hbin (binaryExplicitSol_zero lam) (fun _ hx ↦ binaryExplicitSol_mem_Icc lam hx) hv hv_nonneg

/-- Bundled `C(Ici (0 : ℝ), ℝ)` uniqueness among `[0, 1]`-valued solutions vanishing at `0`. -/
theorem bundled_eq_of_mem_Icc {lam : ℝ} (hlam : 0 < lam)
    {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G) {u₁ u₂ : C(Ici (0 : ℝ), ℝ)}
    (hu₁ : IsBundledHalfLineStationarySol lam (fun s ↦ G.eval s) u₁)
    (hu₂ : IsBundledHalfLineStationarySol lam (fun s ↦ G.eval s) u₂)
    (hu₁0 : u₁ ⟨0, le_rfl⟩ = 0) (hu₂0 : u₂ ⟨0, le_rfl⟩ = 0)
    (hu₁_mem : ∀ x : Ici (0 : ℝ), u₁ x ∈ Icc 0 1)
    (hu₂_mem : ∀ x : Ici (0 : ℝ), u₂ x ∈ Icc 0 1) :
    u₁ = u₂ := by
  have heq := eqOn_of_mem_Icc_isHalfLineStationarySol hlam hG
    ((isBundledHalfLineStationarySol_iff _ _ _).mp hu₁)
    ((isBundledHalfLineStationarySol_iff _ _ _).mp hu₂)
    (by simpa using hu₁0)
    (by simpa using hu₂0)
    (fun _ _ ↦ hu₁_mem _)
    (fun _ _ ↦ hu₂_mem _)
  ext ⟨x, hx⟩
  have h := heq hx
  simpa [max_eq_right hx] using h

/-- Bundled `C(Ici (0 : ℝ), ℝ)` global minimality among non-negative solutions. -/
theorem bundled_le_of_nonneg {lam : ℝ} (hlam : 0 < lam)
    {G : Polynomial ℝ} (hG : IsProbabilisticGenPoly G) {u v : C(Ici (0 : ℝ), ℝ)}
    (hu : IsBundledHalfLineStationarySol lam (fun s ↦ G.eval s) u)
    (hu0 : u ⟨0, le_rfl⟩ = 0) (hu_mem : ∀ x : Ici (0 : ℝ), u x ∈ Icc 0 1)
    (hv : IsBundledHalfLineStationarySol lam (fun s ↦ G.eval s) v)
    (hv_nonneg : ∀ x : Ici (0 : ℝ), 0 ≤ v x) :
    u ≤ v := by
  intro ⟨x, hx⟩
  have hle := le_of_nonneg_isHalfLineStationarySol hlam hG
    ((isBundledHalfLineStationarySol_iff _ _ _).mp hu)
    (by simpa using hu0)
    (fun _ _ ↦ hu_mem _)
    ((isBundledHalfLineStationarySol_iff _ _ _).mp hv)
    (fun _ _ ↦ hv_nonneg _) x hx
  simpa [max_eq_right hx] using hle

/-- Bundled `C(Ici (0 : ℝ), ℝ)` uniqueness for `PaperLib.ProbabilityTheory.binaryExplicitSol`. -/
theorem bundled_eq_binaryExplicitSol_of_mem_Icc {lam : ℝ} (hlam : 0 < lam)
    {u : C(Ici (0 : ℝ), ℝ)}
    (hu : IsBundledHalfLineStationarySol lam (fun s ↦ (1 + s ^ 2) / 2) u)
    (hu0 : u ⟨0, le_rfl⟩ = 0) (hu_mem : ∀ x : Ici (0 : ℝ), u x ∈ Icc 0 1) :
    ∀ x : Ici (0 : ℝ), u x = binaryExplicitSol lam x := by
  have heq := binaryExplicitSol_eqOn_of_mem_Icc hlam
    ((isBundledHalfLineStationarySol_iff _ _ _).mp hu)
    (by simpa using hu0)
    (fun _ _ ↦ hu_mem _)
  intro ⟨x, hx⟩
  have h := heq hx
  simpa [max_eq_right hx] using h

/-- Bundled `C(Ici (0 : ℝ), ℝ)` global minimality for
`PaperLib.ProbabilityTheory.binaryExplicitSol`. -/
theorem bundled_binaryExplicitSol_le_of_nonneg {lam : ℝ} (hlam : 0 < lam)
    {v : C(Ici (0 : ℝ), ℝ)}
    (hv : IsBundledHalfLineStationarySol lam (fun s ↦ (1 + s ^ 2) / 2) v)
    (hv_nonneg : ∀ x : Ici (0 : ℝ), 0 ≤ v x) :
    ∀ x : Ici (0 : ℝ), binaryExplicitSol lam x ≤ v x := by
  intro ⟨x, hx⟩
  have hle := binaryExplicitSol_le_of_nonneg hlam
    ((isBundledHalfLineStationarySol_iff _ _ _).mp hv)
    (fun _ _ ↦ hv_nonneg _) x hx
  simpa [max_eq_right hx] using hle

end BinaryAndBundled

end PaperLib.ProbabilityTheory
