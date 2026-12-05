module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Massart's Tight Dvoretzky–Kiefer–Wolfowitz Inequality

This module proves Massart's (1990) tight finite-sample one-sided and two-sided
Dvoretzky–Kiefer–Wolfowitz inequalities for empirical cumulative distribution functions and
Kolmogorov–Smirnov uniform distances of mutually independent real random variables with common
Borel probability law $Q$ on $\mathbb{R}$, under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.exists_dkw_saddle_multiplier`: uniform Cramér–Chernoff multiplier bound.
- `ProbabilityTheory.sSup_cdf_sub_eq_sSup_rat`,
  `ProbabilityTheory.kolmogorovSmirnovDist_eq_max_sSup`,
  `ProbabilityTheory.measurable_sSup_empiricalCdfOfFintype_sub_cdf`,
  `ProbabilityTheory.measurable_sSup_cdf_sub_empiricalCdfOfFintype`: signed CDF supremum API.
- `ProbabilityTheory.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_le`,
  `ProbabilityTheory.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_ge_le`,
  `ProbabilityTheory.measureReal_sSup_cdf_sub_empiricalCdfOfFintype_gt_le`,
  `ProbabilityTheory.measureReal_sSup_cdf_sub_empiricalCdfOfFintype_ge_le`: tight one-sided DKW.
- `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le_tight`,
  `ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_gt_le_tight`,
  `ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_ge_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasure_gt_le`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_empiricalMeasure_ge_le`: tight two-sided DKW.
- `ProbabilityTheory.kolmogorovSmirnovDist_volume_restrict_Icc_eq_sSup_unitInterval`,
  `ProbabilityTheory.measureReal_sSup_abs_empiricalCdfOfFintype_sub_unitInterval_gt_le`,
  `ProbabilityTheory.measureReal_sSup_abs_empiricalCdfOfFintype_sub_unitInterval_ge_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_dirac_volume_restrict_Icc`,
  `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_fin_one_uniform_eq`,
  `ProbabilityTheory.exists_kolmogorovSmirnovDist_gt_prefactor_one_lt`,
  `ProbabilityTheory.exists_identical_copies_kolmogorovSmirnovDist_ge_gt_dkw`: uniform $[0, 1]$
  empirical process, exact $n = 1$ law, and sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section SaddleMultiplier

private lemma monotoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [interior_Icc] at hx; exact (hd x (Set.Ioo_subset_Icc_self hx)).deriv ▸ hnn x hx

private lemma antitoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hnp : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) :
    AntitoneOn f (Set.Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [interior_Icc] at hx; exact (hd x (Set.Ioo_subset_Icc_self hx)).deriv ▸ hnp x hx

private lemma two_mul_lt_log_one_add_div_one_sub {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    2 * v < Real.log ((1 + v) / (1 - v)) := by
  set g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hd : ∀ t ∈ Set.Icc 0 v, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
    have ht3 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd1 : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id' t).const_add 1).log ht1
    have hd3 : HasDerivAt (fun s ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id' t).const_mul 2
    refine ((hd1.fun_sub (((hasDerivAt_id' t).const_sub 1).log ht2)).fun_sub hd3).congr_deriv ?_
    field_simp [ht1, ht2, ht3]; ring
  have hlt := strictMonoOn_of_deriv_pos (convex_Icc 0 v)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hd t (Set.Ioo_subset_Icc_self ht)).deriv ▸
        div_pos (by nlinarith [ht.1]) (by nlinarith [ht.1, ht.2]))
    ⟨le_rfl, hv0.le⟩ ⟨hv0.le, le_rfl⟩ hv0
  have hgv : g v = Real.log ((1 + v) / (1 - v)) - 2 * v := by
    dsimp only [g]; rw [Real.log_div (by linarith) (by linarith)]
  have hg0 : g 0 = 0 := by simp [g]
  linarith

private lemma two_mul_log_one_add_div_one_sub_lt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * Real.log ((1 + u) / (1 - u)) < 4 * u / (1 - u ^ 2) := by
  set g : ℝ → ℝ := fun t ↦ 2 * Real.log (1 + t) - 2 * Real.log (1 - t) - 4 * t / (1 - t ^ 2)
  have hd : ∀ t ∈ Set.Icc 0 u, HasDerivAt g (-8 * t ^ 2 / (1 - t ^ 2) ^ 2) t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
    have ht3 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd1 := (((hasDerivAt_id' t).const_add 1).log ht1).const_mul 2
    have hd2 := (((hasDerivAt_id' t).const_sub 1).log ht2).const_mul 2
    have hd_num : HasDerivAt (fun s ↦ 4 * s) 4 t := by simpa using (hasDerivAt_id' t).const_mul 4
    have hd_den : HasDerivAt (fun s ↦ 1 - s ^ 2) (-(2 * t)) t :=
      (by simpa using (hasDerivAt_id' t).fun_pow 2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t)
        |>.const_sub 1
    refine ((hd1.fun_sub hd2).fun_sub (hd_num.fun_div hd_den ht3)).congr_deriv ?_
    field_simp [ht1, ht2, ht3]; ring
  have hlt := strictAntiOn_of_deriv_neg (convex_Icc 0 u)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hd t (Set.Ioo_subset_Icc_self ht)).deriv ▸
        div_neg_of_neg_of_pos (by nlinarith [ht.1]) (sq_pos_of_pos (by nlinarith [ht.1, ht.2])))
    ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
  have hgu : g u = 2 * Real.log ((1 + u) / (1 - u)) - 4 * u / (1 - u ^ 2) := by
    dsimp only [g]; rw [Real.log_div (by linarith) (by linarith)]; ring
  have hg0 : g 0 = 0 := by simp [g]
  linarith

private lemma binary_kl_ge_two_mul_sq {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  set ψ : ℝ → ℝ := fun t ↦
    t * (Real.log t - Real.log q) + (1 - t) * (Real.log (1 - t) - Real.log (1 - q)) -
      2 * (t - q) ^ 2
  set ψ' : ℝ → ℝ := fun t ↦
    Real.log t - Real.log q - Real.log (1 - t) + Real.log (1 - q) - 4 * (t - q)
  have hdψ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
    have hd1 := (hasDerivAt_id' t).fun_mul ((Real.hasDerivAt_log ht0).sub_const (Real.log q))
    have hd2 := hsub.fun_mul ((hsub.log ht1).sub_const (Real.log (1 - q)))
    have hd3 : HasDerivAt (fun s ↦ 2 * (s - q) ^ 2) (2 * (2 * (t - q))) t :=
      (by simpa using ((hasDerivAt_id' t).sub_const q).fun_pow 2 :
        HasDerivAt (fun s : ℝ ↦ (s - q) ^ 2) (2 * (t - q)) t).const_mul 2
    refine ((hd1.fun_add hd2).fun_sub hd3).congr_deriv ?_
    simp only [ψ', mul_inv_cancel₀ ht0]
    rw [show (1 - t) * (-1 / (1 - t)) = -1 from by field_simp [ht1]]; ring
  have hdψ' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ' ((1 - 2 * t) ^ 2 / (t * (1 - t))) t :=
    fun t ht ↦ by
      have ht0 : t ≠ 0 := ht.1.ne'
      have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
      have hd1 := (Real.hasDerivAt_log ht0).sub_const (Real.log q)
      have hd2 := ((hasDerivAt_id' t).const_sub 1).log ht1
      have hd3 : HasDerivAt (fun s ↦ 4 * (s - q)) 4 t := by
        simpa using ((hasDerivAt_id' t).sub_const q).const_mul 4
      refine (((hd1.fun_sub hd2).add_const (Real.log (1 - q))).fun_sub hd3).congr_deriv ?_
      field_simp [ht0, ht1]; ring
  have hψ'_mono : ∀ a b, 0 < a → b < 1 → MonotoneOn ψ' (Set.Icc a b) := fun a b ha hb ↦
    monotoneOn_Icc_of_hasDerivAt (fun t ht ↦ hdψ' t ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩)
      (fun t ht ↦ div_nonneg (sq_nonneg _)
        (mul_nonneg (ha.trans ht.1).le (sub_pos.mpr (ht.2.trans hb)).le))
  have hψq : ψ q = 0 := by simp [ψ]
  have hψ'q : ψ' q = 0 := by simp [ψ']
  have hψ_nn : 0 ≤ ψ p := by
    rcases le_total p q with hpq | hqp
    · linarith [antitoneOn_Icc_of_hasDerivAt
        (fun t ht ↦ hdψ t ⟨hp0.trans_le ht.1, ht.2.trans_lt hq1⟩)
        (fun t ht ↦ by linarith [hψ'_mono p q hp0 hq1 ⟨ht.1.le, ht.2.le⟩ ⟨hpq, le_rfl⟩ ht.2.le])
        ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq]
    · linarith [monotoneOn_Icc_of_hasDerivAt
        (fun t ht ↦ hdψ t ⟨hq0.trans_le ht.1, ht.2.trans_lt hp1⟩)
        (fun t ht ↦ by linarith [hψ'_mono q p hq0 hp1 ⟨le_rfl, hqp⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le])
        ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp]
  have hψp : ψ p = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) -
      2 * (p - q) ^ 2 := by
    dsimp only [ψ]; rw [Real.log_div hp0.ne' hq0.ne', Real.log_div (by linarith) (by linarith)]
  linarith

private lemma exists_dkw_saddle_root {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ x_star : ℝ, (1 - δ) / 2 < x_star ∧ x_star < 1 - δ ∧ x_star < 1 / 2 ∧
      Real.log (((x_star + δ) * (1 - x_star)) / (x_star * (1 - x_star - δ))) -
        δ / (x_star * (1 - x_star)) = 0 := by
  set h : ℝ → ℝ := fun x ↦
    Real.log (((x + δ) * (1 - x)) / (x * (1 - x - δ))) - δ / (x * (1 - x))
  set x_mid : ℝ := (1 - δ) / 2
  have hx_mid_pos : 0 < x_mid := by dsimp [x_mid]; linarith
  have hh_cont : ∀ {a b : ℝ}, 0 < a → b < 1 - δ → ContinuousOn h (Set.Icc a b) := by
    intro a b ha hb x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have hx1 : 0 < 1 - x - δ := by linarith [hx.2, hb]
    have hx2 : 0 < 1 - x := by linarith
    have hx3 : 0 < x + δ := by linarith
    have hrat_ne : ((x + δ) * (1 - x)) / (x * (1 - x - δ)) ≠ 0 := by positivity
    have hprod_ne : x * (1 - x) ≠ 0 := by positivity
    have hden_ne : x * (1 - x - δ) ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_; dsimp only [h]; fun_prop (disch := assumption)
  have hh_mid : h x_mid < 0 := by
    have hrat : ((x_mid + δ) * (1 - x_mid)) / (x_mid * (1 - x_mid - δ)) =
        ((1 + δ) / (1 - δ)) ^ 2 := by
      rw [show (x_mid + δ) * (1 - x_mid) = (1 + δ) ^ 2 / 4 from by dsimp [x_mid]; ring,
        show x_mid * (1 - x_mid - δ) = (1 - δ) ^ 2 / 4 from by dsimp [x_mid]; ring, div_pow]
      have hne : (1 - δ) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      field_simp [hne]
    have hsub : δ / (x_mid * (1 - x_mid)) = 4 * δ / (1 - δ ^ 2) := by
      rw [show x_mid * (1 - x_mid) = (1 - δ ^ 2) / 4 from by dsimp [x_mid]; ring]
      have hne : 1 - δ ^ 2 ≠ 0 := by nlinarith
      field_simp [hne]
    have hh_eq : h x_mid = 2 * Real.log ((1 + δ) / (1 - δ)) - 4 * δ / (1 - δ ^ 2) := by
      simp only [h, hrat, hsub, Real.log_pow, Nat.cast_ofNat]
    linarith [two_mul_log_one_add_div_one_sub_lt hδ0 hδ1]
  rcases lt_or_ge δ (1 / 2) with hδ_half | hδ_half
  · have hmid_lt_half : x_mid < 1 / 2 := by dsimp [x_mid]; linarith
    have hhalf_lt : (1 / 2 : ℝ) < 1 - δ := by linarith
    have hh_half : 0 < h (1 / 2) := by
      have hrat : (((1 / 2 : ℝ) + δ) * (1 - 1 / 2)) / ((1 / 2) * (1 - 1 / 2 - δ)) =
          (1 + 2 * δ) / (1 - 2 * δ) := by
        rw [show ((1 / 2 : ℝ) + δ) * (1 - 1 / 2) = (1 + 2 * δ) / 4 from by ring,
          show (1 / 2 : ℝ) * (1 - 1 / 2 - δ) = (1 - 2 * δ) / 4 from by ring]
        have hne : 1 - 2 * δ ≠ 0 := by linarith
        field_simp [hne]
      have hh_eq : h (1 / 2) = Real.log ((1 + 2 * δ) / (1 - 2 * δ)) - 2 * (2 * δ) := by
        simp only [h, hrat]; ring_nf
      linarith [two_mul_lt_log_one_add_div_one_sub (by linarith : 0 < 2 * δ) (by linarith)]
    obtain ⟨x_star, hx_mem, hx_eq⟩ := intermediate_value_Icc hmid_lt_half.le
      (hh_cont hx_mid_pos hhalf_lt) ⟨hh_mid.le, hh_half.le⟩
    have hx_gt : x_mid < x_star := lt_of_le_of_ne hx_mem.1 fun e ↦ by linarith [e ▸ hx_eq]
    have hx_lt_half : x_star < 1 / 2 := lt_of_le_of_ne hx_mem.2 fun e ↦ by linarith [e ▸ hx_eq]
    exact ⟨x_star, hx_gt, hx_lt_half.trans hhalf_lt, hx_lt_half, hx_eq⟩
  · set B : ℝ := 2 / (1 - δ) + 1
    set ε : ℝ := min ((1 - δ) / 4) (δ * Real.exp (-B))
    have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
    set x_hi : ℝ := 1 - δ - ε
    have hε1 : ε ≤ (1 - δ) / 4 := min_le_left _ _
    have hmid_lt_hi : x_mid < x_hi := by dsimp [x_mid, x_hi]; linarith
    have hhi_lt : x_hi < 1 - δ := by dsimp [x_hi]; linarith
    have hhi_pos : 0 < x_hi := hx_mid_pos.trans hmid_lt_hi
    have hh_hi : 0 < h x_hi := by
      have h1sub : 1 - x_hi = δ + ε := by dsimp [x_hi]; ring
      have h1subδ : 1 - x_hi - δ = ε := by dsimp [x_hi]; ring
      have hrat_gt : δ / ε < ((x_hi + δ) * (1 - x_hi)) / (x_hi * (1 - x_hi - δ)) := by
        rw [h1subδ, ← mul_div_mul_left δ ε hhi_pos.ne']
        exact div_lt_div_of_pos_right (by rw [h1sub]; nlinarith) (mul_pos hhi_pos hε_pos)
      have hexp_le : Real.exp B ≤ δ / ε := by
        rw [le_div_iff₀ hε_pos]
        calc Real.exp B * ε ≤ Real.exp B * (δ * Real.exp (-B)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos B).le
          _ = δ := by
              rw [show Real.exp B * (δ * Real.exp (-B)) = δ * (Real.exp B * Real.exp (-B)) from
                by ring, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have hlog_ge : B ≤ Real.log (((x_hi + δ) * (1 - x_hi)) / (x_hi * (1 - x_hi - δ))) :=
        (Real.log_exp B).symm ▸ Real.log_le_log (Real.exp_pos B) (hexp_le.trans hrat_gt.le)
      have hsub_lt : δ / (x_hi * (1 - x_hi)) < 2 / (1 - δ) := by
        rw [← show δ / (x_mid * δ) = 2 / (1 - δ) from by
          dsimp [x_mid]; have hne : 1 - δ ≠ 0 := by linarith
          field_simp [hne, hδ0.ne']]
        exact div_lt_div_of_pos_left hδ0 (mul_pos hx_mid_pos hδ0)
          (by rw [h1sub]; exact mul_lt_mul'' hmid_lt_hi (by linarith) hx_mid_pos.le hδ0.le)
      simp only [h]; dsimp [B] at hlog_ge; linarith
    obtain ⟨x_star, hx_mem, hx_eq⟩ := intermediate_value_Icc hmid_lt_hi.le
      (hh_cont hx_mid_pos hhi_lt) ⟨hh_mid.le, hh_hi.le⟩
    have hx_gt : x_mid < x_star := lt_of_le_of_ne hx_mem.1 fun e ↦ by linarith [e ▸ hx_eq]
    have hx_lt_hi : x_star < x_hi := lt_of_le_of_ne hx_mem.2 fun e ↦ by linarith [e ▸ hx_eq]
    exact ⟨x_star, hx_gt, hx_lt_hi.trans hhi_lt, by linarith, hx_eq⟩

private lemma dkw_phi_hasDerivAt {δ lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ (y + δ) * Real.log (1 + lam / y))
      (Real.log (1 + lam / x) - lam * (x + δ) / (x * (x + lam))) x ∧
    HasDerivAt (fun y ↦ Real.log (1 + lam / y) - lam * (y + δ) / (y * (y + lam)))
      (lam * (δ * lam + (2 * δ - lam) * x) / (x ^ 2 * (x + lam) ^ 2)) x := by
  have hxlam : 0 < x + lam := by linarith
  have hd_log : HasDerivAt (fun y : ℝ ↦ Real.log (y + lam)) (1 / (x + lam)) x := by
    simpa [one_div] using ((hasDerivAt_id' x).add_const lam).log hxlam.ne'
  constructor
  · have heq : (fun y : ℝ ↦ (y + δ) * (Real.log (y + lam) - Real.log y)) =ᶠ[𝓝 x]
        fun y ↦ (y + δ) * Real.log (1 + lam / y) := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      have hylam : 0 < y + lam := by linarith
      rw [show 1 + lam / y = (y + lam) / y from by field_simp [hy.ne'],
        Real.log_div hylam.ne' hy.ne']
    refine ((((hasDerivAt_id' x).add_const δ).fun_mul
      (hd_log.fun_sub (Real.hasDerivAt_log hx.ne'))).congr_of_eventuallyEq heq.symm).congr_deriv ?_
    rw [show 1 + lam / x = (x + lam) / x from by field_simp [hx.ne'],
      Real.log_div hxlam.ne' hx.ne']
    field_simp [hx.ne', hxlam.ne']; ring
  · have heq : (fun y : ℝ ↦
        Real.log (y + lam) - Real.log y + (δ - lam) * (y + lam)⁻¹ - δ * y⁻¹) =ᶠ[𝓝 x]
        fun y ↦ Real.log (1 + lam / y) - lam * (y + δ) / (y * (y + lam)) := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      have hylam : 0 < y + lam := by linarith
      rw [show 1 + lam / y = (y + lam) / y from by field_simp [hy.ne'],
        Real.log_div hylam.ne' hy.ne']
      field_simp [hy.ne', hylam.ne']; ring
    have hd3 := (((hasDerivAt_id' x).add_const lam).fun_inv hxlam.ne').const_mul (δ - lam)
    have hd4 := ((hasDerivAt_id' x).fun_inv hx.ne').const_mul δ
    refine ((((hd_log.fun_sub (Real.hasDerivAt_log hx.ne')).fun_add hd3).fun_sub hd4)
      |>.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    field_simp [hx.ne', hxlam.ne']; ring

/-- **One-dimensional saddle-point multiplier for Massart's DKW inequality.**
For every $\delta \in (0, 1)$, there exists $\lambda > 0$ such that
$(x + \delta) \log(1 + \lambda / x) - \log(1 + \lambda) \ge 2 \delta^2$ for all
$x \in (0, 1 - \delta]$. -/
theorem exists_dkw_saddle_multiplier {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ Set.Ioc (0 : ℝ) (1 - δ),
      2 * δ ^ 2 ≤ (x + δ) * Real.log (1 + lam / x) - Real.log (1 + lam) := by
  obtain ⟨x_star, hx_gt, hx_lt, hx_half, hx_root⟩ := exists_dkw_saddle_root hδ0 hδ1
  have hx_pos : 0 < x_star := by linarith
  have h1δx : 0 < 1 - δ - x_star := by linarith
  have h1x : 0 < 1 - x_star := by linarith
  set lam : ℝ := δ / (1 - δ - x_star)
  have hlam_pos : 0 < lam := div_pos hδ0 h1δx
  refine ⟨lam, hlam_pos, ?_⟩
  set φ : ℝ → ℝ := fun x ↦ (x + δ) * Real.log (1 + lam / x)
  set φ' : ℝ → ℝ := fun x ↦ Real.log (1 + lam / x) - lam * (x + δ) / (x * (x + lam))
  set L : ℝ → ℝ := fun x ↦ δ * lam + (2 * δ - lam) * x
  have hdφ : ∀ x : ℝ, 0 < x → HasDerivAt φ (φ' x) x :=
    fun x hx ↦ (dkw_phi_hasDerivAt hlam_pos hx).1
  have hdφ' : ∀ x : ℝ, 0 < x → HasDerivAt φ' (lam * L x / (x ^ 2 * (x + lam) ^ 2)) x :=
    fun x hx ↦ (dkw_phi_hasDerivAt hlam_pos hx).2
  have h1lam : 1 + lam = (1 - x_star) / (1 - δ - x_star) := by
    dsimp [lam]; field_simp [h1δx.ne']; ring
  have h1lam_x : 1 + lam / x_star =
      ((x_star + δ) * (1 - x_star)) / (x_star * (1 - δ - x_star)) := by
    dsimp [lam]; field_simp [hx_pos.ne', h1δx.ne']; ring
  have hφ'_star : φ' x_star = 0 := by
    have hsub : lam * (x_star + δ) / (x_star * (x_star + lam)) = δ / (x_star * (1 - x_star)) := by
      dsimp [lam]; field_simp [hx_pos.ne', h1δx.ne', h1x.ne']; ring
    simp only [φ', h1lam_x, hsub, show 1 - δ - x_star = 1 - x_star - δ from by ring]
    exact hx_root
  have hval_star : 2 * δ ^ 2 ≤ φ x_star - Real.log (1 + lam) := by
    have hkl := binary_kl_ge_two_mul_sq (p := x_star + δ) (q := x_star)
      (by linarith) (by linarith) hx_pos (by linarith)
    rw [show (x_star + δ - x_star) ^ 2 = δ ^ 2 from by ring] at hkl
    have hp : 0 < x_star + δ := by linarith
    have hid : φ x_star - Real.log (1 + lam) =
        (x_star + δ) * Real.log ((x_star + δ) / x_star) +
          (1 - (x_star + δ)) * Real.log ((1 - (x_star + δ)) / (1 - x_star)) := by
      simp only [φ, h1lam_x, h1lam]
      rw [Real.log_div (mul_pos hp h1x).ne' (mul_pos hx_pos h1δx).ne',
        Real.log_mul hp.ne' h1x.ne', Real.log_mul hx_pos.ne' h1δx.ne',
        Real.log_div h1x.ne' h1δx.ne', Real.log_div hp.ne' hx_pos.ne',
        show 1 - (x_star + δ) = 1 - δ - x_star from by ring, Real.log_div h1δx.ne' h1x.ne']
      ring
    linarith
  have hval_end : 2 * δ ^ 2 ≤ φ (1 - δ) - Real.log (1 + lam) := by
    have h1δ_pos : 0 < 1 - δ := by linarith
    have h1lam_pos : 0 < 1 + lam := by linarith
    have hlam_gt : 2 * δ < lam * (1 - δ) := by
      dsimp [lam]; rw [div_mul_eq_mul_div, lt_div_iff₀ h1δx]; nlinarith
    have hrat_gt : (1 + δ ^ 2) / (1 - δ ^ 2) < (1 - δ + lam) / ((1 - δ) * (1 + lam)) := by
      rw [div_lt_div_iff₀ (by nlinarith) (mul_pos h1δ_pos h1lam_pos)]
      have hdiff : (1 - δ + lam) * (1 - δ ^ 2) - (1 + δ ^ 2) * ((1 - δ) * (1 + lam)) =
          δ * (1 - δ) * (lam * (1 - δ) - 2 * δ) := by ring
      linarith [mul_pos (mul_pos hδ0 h1δ_pos) (sub_pos.mpr hlam_gt)]
    have hlog_end : φ (1 - δ) - Real.log (1 + lam) =
        Real.log ((1 - δ + lam) / ((1 - δ) * (1 + lam))) := by
      simp only [φ, sub_add_cancel, one_mul,
        show 1 + lam / (1 - δ) = (1 - δ + lam) / (1 - δ) from by field_simp [h1δ_pos.ne']]
      rw [← Real.log_div (div_pos (by linarith) h1δ_pos).ne' h1lam_pos.ne', div_div]
    linarith [two_mul_lt_log_one_add_div_one_sub (sq_pos_of_pos hδ0) (by nlinarith),
      Real.log_le_log (div_pos (by positivity) (by nlinarith)) hrat_gt.le]
  have hL0 : 0 < L 0 := by simp only [L, mul_zero, add_zero]; positivity
  have hL_star : 0 < L x_star := by
    rw [show L x_star = δ * (x_star + δ) * (1 - 2 * x_star) / (1 - δ - x_star) from by
      simp only [L, lam]; field_simp [h1δx.ne']; ring]
    have h12 : 0 < 1 - 2 * x_star := by linarith
    have hxd : 0 < x_star + δ := by linarith
    positivity
  have hφ'_le_of_L : ∀ {a b : ℝ}, 0 < a → a ≤ b → 0 ≤ L b → φ' a ≤ φ' b :=
    fun {a b} ha hab hLb ↦
      monotoneOn_Icc_of_hasDerivAt (fun t ht ↦ hdφ' t (ha.trans_le ht.1)) (fun t ht ↦ by
        have ht_pos : 0 < t := ha.trans ht.1
        have hb : 0 < b := ht_pos.trans ht.2
        have hLt : 0 < L t := by
          rw [show L t = (1 - t / b) * L 0 + (t / b) * L b from by
            simp only [L]; field_simp [hb.ne']; ring]
          linarith [mul_pos (sub_pos.mpr ((div_lt_one hb).mpr ht.2)) hL0,
            mul_nonneg (div_nonneg ht_pos.le hb.le) hLb]
        exact div_nonneg (mul_nonneg hlam_pos.le hLt.le) (by positivity))
        ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hφ'_ge_of_L : ∀ {a b : ℝ}, 0 < a → a ≤ b → L a < 0 → φ' b ≤ φ' a :=
    fun {a b} ha hab hLa ↦ by
      have hslope : 2 * δ - lam < 0 := by simp only [L] at hLa hL0; nlinarith
      refine antitoneOn_Icc_of_hasDerivAt (fun t ht ↦ hdφ' t (ha.trans_le ht.1)) (fun t ht ↦ ?_)
        ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      have ht_pos : 0 < t := ha.trans ht.1
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (by simp only [L] at hLa ⊢; nlinarith [ht.1]))
        (by positivity)
  intro x hx
  suffices hmin : min (φ x_star) (φ (1 - δ)) ≤ φ x by
    rcases min_cases (φ x_star) (φ (1 - δ)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  rcases le_or_gt x x_star with hle | hgt
  · exact (min_le_left _ _).trans (antitoneOn_Icc_of_hasDerivAt
      (fun t ht ↦ hdφ t (hx.1.trans_le ht.1))
      (fun t ht ↦ by linarith [hφ'_le_of_L (hx.1.trans ht.1) ht.2.le hL_star.le])
      ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle)
  · rcases le_or_gt 0 (φ' x) with hφ'x | hφ'x
    · refine (min_le_left _ _).trans (monotoneOn_Icc_of_hasDerivAt
        (fun t ht ↦ hdφ t (hx_pos.trans_le ht.1)) (fun t ht ↦ ?_)
        ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le)
      rcases le_or_gt 0 (L t) with hLt | hLt
      · linarith [hφ'_le_of_L hx_pos ht.1.le hLt]
      · linarith [hφ'_ge_of_L (hx_pos.trans ht.1) ht.2.le hLt]
    · have hLx : L x < 0 := by
        by_contra hLx; linarith [hφ'_le_of_L hx_pos hgt.le (not_lt.mp hLx)]
      exact (min_le_right _ _).trans (antitoneOn_Icc_of_hasDerivAt
        (fun t ht ↦ hdφ t (hx.1.trans_le ht.1))
        (fun t ht ↦ by linarith [hφ'_ge_of_L hx.1 ht.1.le hLx])
        ⟨le_rfl, hx.2⟩ ⟨hx.2, le_rfl⟩ hx.2)

end SaddleMultiplier

section FiniteGridStopping

private def unifIoo : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma isProbabilityMeasure_unifIoo : IsProbabilityMeasure unifIoo := ⟨by simp [unifIoo]⟩

private def unifCube (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ unifIoo

private lemma isProbabilityMeasure_unifCube (n : ℕ) : IsProbabilityMeasure (unifCube n) := by
  have := isProbabilityMeasure_unifIoo; dsimp [unifCube]; infer_instance

private lemma ae_mem_Ioo_unifCube (n : ℕ) :
    ∀ᵐ u ∂unifCube n, ∀ i : Fin n, u i ∈ Set.Ioo (0 : ℝ) 1 := by
  have := isProbabilityMeasure_unifIoo
  exact ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ unifIoo) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Ioo)

private lemma measureReal_unifIoo_Iic {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    unifIoo.real (Set.Iic c) = c := by
  rw [unifIoo, measureReal_def, Measure.restrict_apply measurableSet_Iic]
  have hsub1 : Set.Ioo (0 : ℝ) c ⊆ Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 :=
    fun x hx ↦ ⟨hx.2.le, hx.1, hx.2.trans_le hc1⟩
  have hsub2 : Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc (0 : ℝ) c := fun x hx ↦ ⟨hx.2.1, hx.1⟩
  have hvol : volume (Set.Iic c ∩ Set.Ioo (0 : ℝ) 1) = ENNReal.ofReal c :=
    le_antisymm ((measure_mono hsub2).trans_eq (by simp))
      ((by simp : ENNReal.ofReal c = volume (Set.Ioo (0 : ℝ) c)).trans_le (measure_mono hsub1))
  rw [hvol, ENNReal.toReal_ofReal hc0]

private def dkwFactor (lam a w : ℝ) : ℝ := (Set.Iic a).indicator (fun _ ↦ lam / a) w + 1

private lemma measurable_dkwFactor (lam a : ℝ) : Measurable (dkwFactor lam a) :=
  (measurable_const.indicator measurableSet_Iic).add measurable_const

private lemma dkwFactor_nonneg {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 0 < a) (w : ℝ) :
    0 ≤ dkwFactor lam a w := by
  dsimp [dkwFactor]; by_cases hw : w ≤ a
  · rw [Set.indicator_of_mem hw]; positivity
  · rw [Set.indicator_of_notMem hw]; norm_num

private lemma abs_dkwFactor_le {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 0 < a) (w : ℝ) :
    |dkwFactor lam a w| ≤ 1 + lam / a := by
  rw [abs_of_nonneg (dkwFactor_nonneg hlam ha w)]; dsimp [dkwFactor]
  by_cases hw : w ≤ a
  · rw [Set.indicator_of_mem hw, add_comm]
  · rw [Set.indicator_of_notMem hw, zero_add]; linarith [div_nonneg hlam ha.le]

private lemma setIntegral_dkwFactor_Iic {lam a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in Set.Iic b, dkwFactor lam a x ∂unifIoo = lam + b := by
  have := isProbabilityMeasure_unifIoo
  rw [← integral_indicator measurableSet_Iic]
  have hind : ∀ x : ℝ, (Set.Iic b).indicator (dkwFactor lam a) x =
      (Set.Iic a).indicator (fun _ ↦ lam / a) x + (Set.Iic b).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x; simp only [Set.indicator_apply, Set.mem_Iic, dkwFactor]
    by_cases hxa : x ≤ a; · simp [hxa, hxa.trans hab]
    · by_cases hxb : x ≤ b <;> simp [hxa, hxb]
  simp_rw [hind]
  rw [integral_add ((integrable_const (lam / a)).indicator measurableSet_Iic)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic),
    integral_indicator_const _ measurableSet_Iic, integral_indicator_const _ measurableSet_Iic,
    smul_eq_mul, smul_eq_mul, mul_one, measureReal_unifIoo_Iic ha.le (hab.trans hb),
    measureReal_unifIoo_Iic (ha.le.trans hab) hb, mul_div_cancel₀ _ ha.ne']

private def truncAbove {n : ℕ} (b : ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if u i ≤ b then 0 else u i

private lemma measurable_truncAbove {n : ℕ} (b : ℝ) : Measurable (truncAbove (n := n) b) :=
  measurable_pi_iff.mpr fun i ↦ Measurable.ite
    (measurableSet_le (measurable_pi_apply i) measurable_const)
    measurable_const (measurable_pi_apply i)

private lemma truncAbove_cons {m : ℕ} (b x : ℝ) (w : Fin m → ℝ) :
    truncAbove b (Fin.cons x w) = Fin.cons (if x ≤ b then 0 else x) (truncAbove b w) := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [truncAbove]

private lemma truncAbove_truncAbove_of_le {n : ℕ} {a b : ℝ} (hb : 0 ≤ b) (hab : a ≤ b)
    (u : Fin n → ℝ) : truncAbove b (truncAbove a u) = truncAbove b u := by
  ext i; dsimp [truncAbove]; by_cases hua : u i ≤ a <;> [simp [hua, hb, hua.trans hab]; simp [hua]]

private def dkwProd {n : ℕ} (lam a : ℝ) (u : Fin n → ℝ) : ℝ := ∏ i : Fin n, dkwFactor lam a (u i)

private lemma measurable_dkwProd {n : ℕ} (lam a : ℝ) : Measurable (dkwProd (n := n) lam a) :=
  Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_dkwFactor lam a).comp (measurable_pi_apply i)

private lemma dkwProd_nonneg {n : ℕ} {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 0 < a)
    (u : Fin n → ℝ) : 0 ≤ dkwProd lam a u :=
  Finset.prod_nonneg fun i _ ↦ dkwFactor_nonneg hlam ha (u i)

private lemma abs_dkwProd_le {n : ℕ} {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 0 < a)
    (u : Fin n → ℝ) : |dkwProd lam a u| ≤ (1 + lam / a) ^ n := by
  rw [abs_of_nonneg (dkwProd_nonneg hlam ha u), dkwProd]
  refine (Finset.prod_le_prod₀ (g := fun _ : Fin n ↦ 1 + lam / a)
    (fun i _ ↦ dkwFactor_nonneg hlam ha (u i)) fun i _ ↦ ?_).trans_eq (by simp)
  have h := abs_dkwFactor_le hlam ha (u i)
  rw [abs_of_nonneg (dkwFactor_nonneg hlam ha (u i))] at h
  exact h

private lemma integrable_mul_dkwProd {n : ℕ} {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 0 < a)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ u, |Φ u| ≤ C) :
    Integrable (fun u ↦ Φ u * dkwProd lam a u) (unifCube n) := by
  have := isProbabilityMeasure_unifCube n
  refine (integrable_const (C * (1 + lam / a) ^ n)).mono'
    (hΦ.mul (measurable_dkwProd lam a)).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hbdd u) (abs_dkwProd_le hlam ha u) (abs_nonneg _) hC

private lemma integral_mul_dkwProd_eq :
    ∀ (n : ℕ) {lam a b : ℝ}, 0 ≤ lam → 0 < a → a ≤ b → b ≤ 1 →
      ∀ {Ψ : (Fin n → ℝ) → ℝ}, Measurable Ψ → ∀ {C : ℝ}, 0 ≤ C →
      (∀ v, |Ψ v| ≤ C) →
      ∫ u, Ψ (truncAbove b u) * dkwProd lam a u ∂unifCube n =
        ∫ u, Ψ (truncAbove b u) * dkwProd lam b u ∂unifCube n
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [dkwProd]
  | m + 1, lam, a, b, hlam, ha, hab, hb, Ψ, hΨ, C, hC, hbdd => by
      have := isProbabilityMeasure_unifIoo
      have := isProbabilityMeasure_unifCube m
      have hb_pos : 0 < b := ha.trans_le hab
      have hmeas_F : ∀ c : ℝ, Measurable fun u : Fin (m + 1) → ℝ ↦
          Ψ (truncAbove b u) * dkwProd lam c u :=
        fun c ↦ (hΨ.comp (measurable_truncAbove b)).mul (measurable_dkwProd lam c)
      have hbdd_F : ∀ {c : ℝ}, 0 < c → ∀ u : Fin (m + 1) → ℝ,
          |Ψ (truncAbove b u) * dkwProd lam c u| ≤ C * (1 + lam / c) ^ (m + 1) :=
        fun hc u ↦ (abs_mul _ _).trans_le (mul_le_mul (hbdd _) (abs_dkwProd_le hlam hc u)
          (abs_nonneg _) hC)
      rw [unifCube, Measure.integral_pi_fin_succ_eq_integral_integral_finCons unifIoo _
          (Measure.integrable_comp_finCons_of_abs_le unifIoo (hmeas_F a) (hbdd_F ha)),
        Measure.integral_pi_fin_succ_eq_integral_integral_finCons unifIoo _
          (Measure.integrable_comp_finCons_of_abs_le unifIoo (hmeas_F b) (hbdd_F hb_pos))]
      change ∫ w, (∫ x, Ψ (truncAbove b (Fin.cons x w)) * dkwProd lam a (Fin.cons x w) ∂unifIoo)
          ∂unifCube m =
        ∫ w, (∫ x, Ψ (truncAbove b (Fin.cons x w)) * dkwProd lam b (Fin.cons x w) ∂unifIoo)
          ∂unifCube m
      have hstep1 : ∀ v : Fin m → ℝ,
          ∫ x, Ψ (Fin.cons (if x ≤ b then 0 else x) v) * dkwFactor lam a x ∂unifIoo =
            ∫ x, Ψ (Fin.cons (if x ≤ b then 0 else x) v) * dkwFactor lam b x ∂unifIoo := fun v ↦ by
        have hm_s : Measurable fun x : ℝ ↦ Ψ (Fin.cons (if x ≤ b then 0 else x) v) := by
          refine hΨ.comp (measurable_pi_iff.mpr fun i ↦ Fin.cases ?_ ?_ i)
          · simpa using Measurable.ite (measurableSet_le measurable_id measurable_const)
              measurable_const measurable_id
          · intro j; simp [measurable_const]
        have hint_s : ∀ {c : ℝ}, 0 < c → Integrable
            (fun x : ℝ ↦ Ψ (Fin.cons (if x ≤ b then 0 else x) v) * dkwFactor lam c x) unifIoo :=
          fun {c} hc ↦ (integrable_const (C * (1 + lam / c))).mono'
            (hm_s.mul (measurable_dkwFactor lam c)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hbdd _) (abs_dkwFactor_le hlam hc x) (abs_nonneg _) hC)
        rw [← integral_add_compl (s := Set.Iic b) measurableSet_Iic (hint_s ha),
          ← integral_add_compl (s := Set.Iic b) measurableSet_Iic (hint_s hb_pos)]
        refine congrArg₂ (· + ·) ?_ ?_
        · have heq_Iic : ∀ c : ℝ,
              ∫ x in Set.Iic b, Ψ (Fin.cons (if x ≤ b then 0 else x) v) * dkwFactor lam c x
                ∂unifIoo = Ψ (Fin.cons 0 v) * ∫ x in Set.Iic b, dkwFactor lam c x ∂unifIoo := by
            intro c; rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by simp [Set.mem_Iic.mp hx]
          rw [heq_Iic a, heq_Iic b, setIntegral_dkwFactor_Iic ha hab hb,
            setIntegral_dkwFactor_Iic hb_pos le_rfl hb]
        · refine setIntegral_congr_fun measurableSet_Iic.compl fun x hx ↦ ?_
          have hxb : ¬ x ≤ b := hx
          have hxa : ¬ x ≤ a := fun h ↦ hxb (h.trans hab)
          simp [dkwFactor, hxa, hxb]
      set Ψ' : (Fin m → ℝ) → ℝ := fun v ↦
        ∫ x, Ψ (Fin.cons (if x ≤ b then 0 else x) v) * dkwFactor lam b x ∂unifIoo
      have hΨ'_meas : Measurable Ψ' := by
        have hg_meas : Measurable fun p : ℝ × (Fin m → ℝ) ↦
            Ψ (Fin.cons (if p.1 ≤ b then 0 else p.1) p.2) * dkwFactor lam b p.1 := by
          refine (hΨ.comp (measurable_pi_iff.mpr fun i ↦ Fin.cases ?_ ?_ i)).mul
            ((measurable_dkwFactor lam b).comp measurable_fst)
          · simpa using Measurable.ite (measurableSet_le measurable_fst measurable_const)
              measurable_const measurable_fst
          · intro j; exact (measurable_pi_apply j).comp measurable_snd
        exact (StronglyMeasurable.integral_prod_left' hg_meas.stronglyMeasurable).measurable
      have hΨ'_bdd : ∀ v : Fin m → ℝ, |Ψ' v| ≤ C * (1 + lam / b) := fun v ↦ by
        have hnorm := norm_integral_le_of_norm_le_const (μ := unifIoo)
          (f := fun x ↦ Ψ (Fin.cons (if x ≤ b then 0 else x) v) * dkwFactor lam b x)
          (C := C * (1 + lam / b)) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hbdd _) (abs_dkwFactor_le hlam hb_pos x) (abs_nonneg _) hC)
        dsimp only [Ψ']; simpa [Real.norm_eq_abs, probReal_univ] using hnorm
      have hpull : ∀ (c : ℝ) (w : Fin m → ℝ),
          ∫ x, Ψ (truncAbove b (Fin.cons x w)) * dkwProd lam c (Fin.cons x w) ∂unifIoo =
            (∫ x, Ψ (Fin.cons (if x ≤ b then 0 else x) (truncAbove b w)) * dkwFactor lam c x
              ∂unifIoo) * dkwProd lam c w := fun c w ↦ by
        simp_rw [show ∀ x : ℝ, Ψ (truncAbove b (Fin.cons x w)) * dkwProd lam c (Fin.cons x w) =
            (Ψ (Fin.cons (if x ≤ b then 0 else x) (truncAbove b w)) * dkwFactor lam c x) *
              dkwProd lam c w from fun x ↦ by
          rw [truncAbove_cons, dkwProd, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, dkwProd]; ring, integral_mul_const]
      simp_rw [hpull a, hpull b, hstep1]
      exact integral_mul_dkwProd_eq m hlam ha hab hb hΨ'_meas (by positivity) hΨ'_bdd

private def indSum {n : ℕ} (a : ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (Set.Iic a).indicator (1 : ℝ → ℝ) (u i)

private lemma measurable_indSum {n : ℕ} (a : ℝ) : Measurable (indSum (n := n) a) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)

private lemma indSum_truncAbove_eq {n : ℕ} {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (u : Fin n → ℝ) : indSum a (truncAbove b u) = indSum a u := by
  dsimp [indSum, truncAbove]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hub : u i ≤ b <;> [simp [hub, hub.trans hba, hb.le.trans hba]; simp [hub]]

private lemma exp_mul_indSum_eq_dkwProd {n : ℕ} {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    (u : Fin n → ℝ) : Real.exp (Real.log (1 + lam / a) * indSum a u) = dkwProd lam a u := by
  have h1pos : 0 < 1 + lam / a := by positivity
  rw [indSum, Finset.mul_sum, Real.exp_sum, dkwProd]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp [dkwFactor]
  by_cases hui : u i ≤ a
  · rw [Set.indicator_of_mem hui, Set.indicator_of_mem hui]
    simp only [Pi.one_apply, mul_one]; rw [add_comm (lam / a) 1, Real.exp_log h1pos]
  · simp [hui]

private lemma integral_dkwProd_one (n : ℕ) (lam : ℝ) :
    ∫ u, dkwProd lam 1 u ∂unifCube n = (1 + lam) ^ n := by
  have := isProbabilityMeasure_unifCube n
  have hae : ∀ᵐ u ∂unifCube n, dkwProd lam 1 u = (1 + lam) ^ n := by
    filter_upwards [ae_mem_Ioo_unifCube n] with u hu
    calc dkwProd lam 1 u = ∏ _i : Fin n, (1 + lam) := Finset.prod_congr rfl fun i _ ↦ by
          have hui : u i ≤ 1 := (hu i).2.le
          simp [dkwFactor, hui, add_comm]
      _ = (1 + lam) ^ n := by simp
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private def indOne {α : Type*} (S : Set α) (x : α) : ℝ := S.indicator (fun _ ↦ (1 : ℝ)) x

private lemma abs_indOne_le {α : Type*} (S : Set α) (x : α) : |indOne S x| ≤ 1 := by
  dsimp [indOne]; by_cases hx : x ∈ S <;> simp [hx]

private lemma indOne_nonneg {α : Type*} (S : Set α) (x : α) : 0 ≤ indOne S x := by
  dsimp [indOne]; by_cases hx : x ∈ S <;> simp [hx]

private lemma measurable_indOne {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) : Measurable (indOne S) := measurable_const.indicator hS

private lemma dkw_list_stopping_le {n : ℕ} (hn : 1 ≤ n) {lam δ : ℝ} (hlam : 0 < lam)
    (hsaddle : ∀ x ∈ Set.Ioc (0 : ℝ) (1 - δ),
      2 * δ ^ 2 ≤ (x + δ) * Real.log (1 + lam / x) - Real.log (1 + lam)) :
    ∀ (L : List ℝ), L.Pairwise (fun x y ↦ y ≤ x) →
      (∀ x ∈ L, x ∈ Set.Ioc (0 : ℝ) (1 - δ)) →
      ∀ {b : ℝ}, 0 < b → b ≤ 1 → (∀ x ∈ L, x ≤ b) →
      ∀ {R : Set (Fin n → ℝ)}, MeasurableSet R → (∀ u, truncAbove b u ∈ R ↔ u ∈ R) →
      Real.exp (2 * (n : ℝ) * δ ^ 2) * (1 + lam) ^ n *
        (unifCube n).real (R ∩ {u | ∃ x ∈ L, (n : ℝ) * (x + δ) ≤ indSum x u}) ≤
        ∫ u, indOne R u * dkwProd lam b u ∂unifCube n := by
  intro L; induction L with
  | nil =>
      intro _ _ b hb0 _ _ R _ _
      have hemp : {u : Fin n → ℝ | ∃ x ∈ ([] : List ℝ), (n : ℝ) * (x + δ) ≤ indSum x u} = ∅ := by
        simp
      rw [hemp, Set.inter_empty, measureReal_empty, mul_zero]
      exact integral_nonneg fun u ↦ mul_nonneg (indOne_nonneg R u) (dkwProd_nonneg hlam.le hb0 u)
  | cons a L' ih =>
      intro hpw hL b hb0 hb1 hLb R hR_meas hR_inv
      have := isProbabilityMeasure_unifCube n
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have ha : a ∈ Set.Ioc (0 : ℝ) (1 - δ) := hL a List.mem_cons_self
      have hab : a ≤ b := hLb a List.mem_cons_self
      obtain ⟨hL'a, hpw'⟩ := List.pairwise_cons.mp hpw
      set P : ℝ → Set (Fin n → ℝ) := fun x ↦ {u | (n : ℝ) * (x + δ) ≤ indSum x u}
      have hPa_meas : MeasurableSet (P a) := measurableSet_le measurable_const (measurable_indSum a)
      have hR_ind : ∀ u, indOne R (truncAbove b u) = indOne R u := fun u ↦ by
        dsimp [indOne]
        by_cases hu : u ∈ R <;> [simp [hu, (hR_inv u).mpr hu]; simp [hu, mt (hR_inv u).mp hu]]
      have hstep : ∫ u, indOne R u * dkwProd lam b u ∂unifCube n =
          ∫ u, indOne R u * dkwProd lam a u ∂unifCube n := by
        have hfn : ∀ c, (fun u ↦ indOne R u * dkwProd lam c u) =
            fun u ↦ indOne R (truncAbove b u) * dkwProd lam c u :=
          fun c ↦ funext fun u ↦ by rw [hR_ind u]
        rw [hfn b, hfn a]
        exact (integral_mul_dkwProd_eq n hlam.le ha.1 hab hb1 (measurable_indOne hR_meas)
          zero_le_one (abs_indOne_le R)).symm
      have hsplit : ∫ u, indOne R u * dkwProd lam a u ∂unifCube n =
          (∫ u, indOne (R ∩ P a) u * dkwProd lam a u ∂unifCube n) +
            ∫ u, indOne (R \ P a) u * dkwProd lam a u ∂unifCube n := by
        rw [← integral_add
          (integrable_mul_dkwProd hlam.le ha.1 (measurable_indOne (hR_meas.inter hPa_meas))
            zero_le_one (abs_indOne_le _))
          (integrable_mul_dkwProd hlam.le ha.1 (measurable_indOne (hR_meas.diff hPa_meas))
            zero_le_one (abs_indOne_le _))]
        congr 1; ext u; dsimp [indOne]
        by_cases huR : u ∈ R <;> by_cases huP : u ∈ P a <;> simp [huR, huP]
      set c : ℝ := Real.exp (2 * (n : ℝ) * δ ^ 2) * (1 + lam) ^ n
      have hc_nn : 0 ≤ c := by positivity
      have hhit : c * (unifCube n).real (R ∩ P a) ≤
          ∫ u, indOne (R ∩ P a) u * dkwProd lam a u ∂unifCube n := by
        have hlog_nn : 0 ≤ Real.log (1 + lam / a) :=
          Real.log_nonneg (by have := div_pos hlam ha.1; linarith)
        have hexp_le : ∀ u ∈ R ∩ P a, c ≤ dkwProd lam a u := fun u hu ↦ by
          dsimp only [c]
          rw [← exp_mul_indSum_eq_dkwProd hlam ha.1 u,
            show (1 + lam) ^ n = Real.exp ((n : ℝ) * Real.log (1 + lam)) from by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm],
            ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : 2 * (n : ℝ) * δ ^ 2 + (n : ℝ) * Real.log (1 + lam) ≤
              (n : ℝ) * ((a + δ) * Real.log (1 + lam / a)) := by nlinarith [hsaddle a ha, hn_pos]
          linarith [h1, mul_le_mul_of_nonneg_left hu.2 hlog_nn]
        rw [show c * (unifCube n).real (R ∩ P a) =
          ∫ u, (R ∩ P a).indicator (fun _ ↦ c) u ∂unifCube n from by
            rw [integral_indicator_const _ (hR_meas.inter hPa_meas), smul_eq_mul, mul_comm]]
        refine integral_mono_ae ((integrable_const c).indicator (hR_meas.inter hPa_meas))
          (integrable_mul_dkwProd hlam.le ha.1 (measurable_indOne (hR_meas.inter hPa_meas))
            zero_le_one (abs_indOne_le _)) (ae_of_all _ fun u ↦ ?_)
        dsimp [indOne]; by_cases hu : u ∈ R ∩ P a <;> simp [hu, hexp_le u]
      have hmiss : c * (unifCube n).real ((R \ P a) ∩ {u | ∃ x ∈ L', u ∈ P x}) ≤
          ∫ u, indOne (R \ P a) u * dkwProd lam a u ∂unifCube n :=
        ih hpw' (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)) ha.1 (hab.trans hb1) hL'a
          (hR_meas.diff hPa_meas) fun u ↦ by
            simp only [Set.mem_sdiff, P, Set.mem_ofPred_eq, indSum_truncAbove_eq ha.1 le_rfl u]
            refine and_congr_left' ?_
            rw [← hR_inv (truncAbove a u), truncAbove_truncAbove_of_le hb0.le hab u, hR_inv u]
      have hcov : R ∩ {u | ∃ x ∈ a :: L', u ∈ P x} ⊆
          (R ∩ P a) ∪ ((R \ P a) ∩ {u | ∃ x ∈ L', u ∈ P x}) := by
        rintro u ⟨huR, x, hx, huPx⟩
        by_cases huPa : u ∈ P a
        · exact Or.inl ⟨huR, huPa⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact False.elim (huPa huPx)
          · exact Or.inr ⟨⟨huR, huPa⟩, x, hx', huPx⟩
      have hunion : c * (unifCube n).real
            (R ∩ {u | ∃ x ∈ a :: L', (n : ℝ) * (x + δ) ≤ indSum x u}) ≤
          c * ((unifCube n).real (R ∩ P a) +
            (unifCube n).real ((R \ P a) ∩ {u | ∃ x ∈ L', u ∈ P x})) :=
        mul_le_mul_of_nonneg_left ((measureReal_mono hcov).trans (measureReal_union_le _ _)) hc_nn
      rw [mul_add] at hunion
      rw [hstep, hsplit]
      exact hunion.trans (add_le_add hhit hmiss)

private lemma measureReal_unifCube_exists_finset_le {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : Finset ℝ}
    (hT : ∀ x ∈ T, x ∈ Set.Icc (0 : ℝ) 1) :
    (unifCube n).real {u | ∃ x ∈ T, δ ≤ indSum x u / (n : ℝ) - x} ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
  have := isProbabilityMeasure_unifCube n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let T' : Finset ℝ := T.filter fun x ↦ 0 < x ∧ x ≤ 1 - δ
  have hsub_ae : {u | ∃ x ∈ T, δ ≤ indSum x u / (n : ℝ) - x} ≤ᵐ[unifCube n]
      {u | ∃ x ∈ (T'.sort (· ≤ ·)).reverse, (n : ℝ) * (x + δ) ≤ indSum x u} := by
    filter_upwards [ae_mem_Ioo_unifCube n] with u hu ⟨x, hxT, hδx⟩
    have hx01 := hT x hxT
    have hx_pos : 0 < x := by
      by_contra hle; push Not at hle
      have hsum0 : indSum 0 u = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [not_le.mpr (hu i).1]
      rw [le_antisymm hle hx01.1, hsum0] at hδx; norm_num at hδx; linarith
    have hx_le : x ≤ 1 - δ := by
      by_contra hgt; push Not at hgt
      have hsum_le : indSum x u ≤ n :=
        (Finset.sum_le_sum (g := fun _ : Fin n ↦ (1 : ℝ)) fun i _ ↦ by
          by_cases h : u i ≤ x <;> simp [h]).trans_eq (by simp)
      linarith [(div_le_one hn_pos).mpr hsum_le]
    refine ⟨x, List.mem_reverse.mpr ((T'.mem_sort (· ≤ ·)).mpr
      (Finset.mem_filter.mpr ⟨hxT, hx_pos, hx_le⟩)), ?_⟩
    rw [le_sub_iff_add_le, le_div_iff₀ hn_pos] at hδx; linarith
  obtain ⟨lam, hlam_pos, hsaddle⟩ := exists_dkw_saddle_multiplier hδ0 hδ1
  let L : List ℝ := (T'.sort (· ≤ ·)).reverse
  have hmemL : ∀ x ∈ L, x ∈ Set.Ioc (0 : ℝ) (1 - δ) := fun x hx ↦
    (Finset.mem_filter.mp ((T'.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp hx))).2
  have hmain := dkw_list_stopping_le hn hlam_pos hsaddle L
    (List.pairwise_reverse.mpr (T'.pairwise_sort (· ≤ ·))) hmemL zero_lt_one le_rfl
    (fun x hx ↦ (hmemL x hx).2.trans (by linarith)) MeasurableSet.univ (by simp)
  rw [Set.univ_inter, show (fun u : Fin n → ℝ ↦ indOne Set.univ u * dkwProd lam 1 u) =
      dkwProd lam 1 from funext fun u ↦ by simp [indOne], integral_dkwProd_one n lam] at hmain
  have hpow_pos : 0 < (1 + lam) ^ n := pow_pos (by linarith) n
  have hle_L : (unifCube n).real {u | ∃ x ∈ L, (n : ℝ) * (x + δ) ≤ indSum x u} ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
    rw [show -2 * (n : ℝ) * δ ^ 2 = -(2 * (n : ℝ) * δ ^ 2) from by ring, Real.exp_neg]
    exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr (by nlinarith) |>.trans_eq (mul_one _)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans hle_L

end FiniteGridStopping

section MassartDkw

private lemma cdf_sub_le_one (μ ν : Measure ℝ) (t : ℝ) : cdf μ t - cdf ν t ≤ 1 := by
  linarith [cdf_le_one μ t, cdf_nonneg ν t]

private lemma bddAbove_range_cdf_sub (μ ν : Measure ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ cdf μ t - cdf ν t) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact cdf_sub_le_one μ ν t⟩

/-- Countable rational supremum representation for one-sided CDF differences:
$\sup_{t \in \mathbb{R}} (F_\mu(t) - F_\nu(t)) = \sup_{q \in \mathbb{Q}} (F_\mu(q) - F_\nu(q))$. -/
theorem sSup_cdf_sub_eq_sSup_rat (μ ν : Measure ℝ) :
    sSup (Set.range fun t : ℝ ↦ cdf μ t - cdf ν t) =
      sSup (Set.range fun q : ℚ ↦ cdf μ q - cdf ν q) := by
  have hbddQ : BddAbove (Set.range fun q : ℚ ↦ cdf μ q - cdf ν q) :=
    ⟨1, by rintro _ ⟨q, rfl⟩; exact cdf_sub_le_one μ ν q⟩
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, _, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto t
    choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_gt k)
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝[≥] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
          (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le))
        (Eventually.of_forall fun k ↦ (hq1 k).le)
    exact le_of_tendsto ((((cdf μ).right_continuous t).tendsto.comp hq_lim).sub
        (((cdf ν).right_continuous t).tendsto.comp hq_lim))
      (Eventually.of_forall fun k ↦ le_csSup hbddQ ⟨q k, rfl⟩)
  · exact csSup_le (Set.range_nonempty _) fun _ ⟨q, hq⟩ ↦
      hq ▸ le_csSup (bddAbove_range_cdf_sub μ ν) ⟨q, rfl⟩

/-- Decomposition of the Kolmogorov–Smirnov distance into the maximum of the upper and lower
one-sided cumulative distribution function suprema. -/
theorem kolmogorovSmirnovDist_eq_max_sSup (μ ν : Measure ℝ) :
    kolmogorovSmirnovDist μ ν =
      max (sSup (Set.range fun t : ℝ ↦ cdf μ t - cdf ν t))
        (sSup (Set.range fun t : ℝ ↦ cdf ν t - cdf μ t)) := by
  apply le_antisymm
  · rw [kolmogorovSmirnovDist_le_iff]; intro t; rw [abs_sub_le_iff]
    exact ⟨(le_csSup (bddAbove_range_cdf_sub μ ν) ⟨t, rfl⟩).trans (le_max_left _ _),
      (le_csSup (bddAbove_range_cdf_sub ν μ) ⟨t, rfl⟩).trans (le_max_right _ _)⟩
  · refine max_le (csSup_le (Set.range_nonempty _) ?_) (csSup_le (Set.range_nonempty _) ?_)
    · rintro _ ⟨t, rfl⟩; dsimp only
      exact (le_abs_self _).trans (abs_cdf_sub_le_kolmogorovSmirnovDist μ ν t)
    · rintro _ ⟨t, rfl⟩; dsimp only; rw [← neg_sub]
      exact (neg_le_abs _).trans (abs_cdf_sub_le_kolmogorovSmirnovDist μ ν t)

/-- Measurability of the upper one-sided empirical distribution function supremum
$x \mapsto \sup_{t \in \mathbb{R}} (\hat{F}_x(t) - F_\nu(t))$ on $\mathbb{R}^\kappa$. -/
theorem measurable_sSup_empiricalCdfOfFintype_sub_cdf
    {κ : Type*} [Fintype κ] [Nonempty κ] (ν : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦
      sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf ν t)) := by
  simp_rw [empiricalCdfOfFintype_def, sSup_cdf_sub_eq_sSup_rat, ← empiricalCdfOfFintype_def,
    sSup_range]
  exact Measurable.iSup fun q : ℚ ↦
    (measurable_empiricalCdfOfFintype_apply (q : ℝ)).sub measurable_const

/-- Measurability of the lower one-sided empirical distribution function supremum
$x \mapsto \sup_{t \in \mathbb{R}} (F_\nu(t) - \hat{F}_x(t))$ on $\mathbb{R}^\kappa$. -/
theorem measurable_sSup_cdf_sub_empiricalCdfOfFintype
    {κ : Type*} [Fintype κ] [Nonempty κ] (ν : Measure ℝ) :
    Measurable (fun x : κ → ℝ ↦
      sSup (Set.range fun t : ℝ ↦ cdf ν t - empiricalCdfOfFintype x t)) := by
  simp_rw [empiricalCdfOfFintype_def, sSup_cdf_sub_eq_sSup_rat, ← empiricalCdfOfFintype_def,
    sSup_range]
  exact Measurable.iSup fun q : ℚ ↦
    measurable_const.sub (measurable_empiricalCdfOfFintype_apply (q : ℝ))

private lemma sSup_cdf_sub_le_sSup_map_neg (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    sSup (Set.range fun t : ℝ ↦ cdf Q t - cdf P t) ≤
      sSup (Set.range fun s : ℝ ↦ cdf (P.map Neg.neg) s - cdf (Q.map Neg.neg) s) := by
  have : IsProbabilityMeasure (P.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hcdf_neg : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ),
      cdf (μ.map Neg.neg) s = 1 - μ.real (Set.Iio (-s)) := fun μ _ s ↦ by
    rw [cdf_eq_real, map_measureReal_apply measurable_neg measurableSet_Iic,
      show Neg.neg ⁻¹' Set.Iic s = (Set.Iio (-s))ᶜ from by ext y; simp,
      measureReal_compl measurableSet_Iio, probReal_univ]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩; dsimp only
  set b : ℕ → ℝ := fun m ↦ u + 1 / ((m : ℝ) + 1)
  have hb_anti : Antitone fun m : ℕ ↦ Set.Iio (b m) :=
    fun m₁ m₂ hm ↦ Set.Iio_subset_Iio (by dsimp [b]; gcongr)
  have hb_inter : (⋂ m : ℕ, Set.Iio (b m)) = Set.Iic u := by
    ext y; simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_Iic, b]
    refine ⟨fun hy ↦ ?_, fun hy m ↦ by
      have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith⟩
    by_contra hgt; push Not at hgt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt); linarith [hy m]
  have hlim_μ : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      Tendsto (fun m : ℕ ↦ μ.real (Set.Iio (b m))) atTop (𝓝 (cdf μ u)) := fun μ _ ↦ by
    rw [cdf_eq_real, ← hb_inter]; simp_rw [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iio.nullMeasurableSet)
        hb_anti ⟨0, measure_ne_top μ _⟩)
  exact le_of_tendsto ((hlim_μ Q).sub (hlim_μ P)) (Eventually.of_forall fun m ↦ by
    rw [show Q.real (Set.Iio (b m)) - P.real (Set.Iio (b m)) =
      cdf (P.map Neg.neg) (-b m) - cdf (Q.map Neg.neg) (-b m) from by
        rw [hcdf_neg P (-b m), hcdf_neg Q (-b m), neg_neg]; ring]
    exact le_csSup (bddAbove_range_cdf_sub _ _) ⟨-b m, rfl⟩)

private lemma sSup_cdf_sub_eq_sSup_map_neg (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    sSup (Set.range fun t : ℝ ↦ cdf Q t - cdf P t) =
      sSup (Set.range fun s : ℝ ↦ cdf (P.map Neg.neg) s - cdf (Q.map Neg.neg) s) := by
  have : IsProbabilityMeasure (P.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hinv : ∀ μ : Measure ℝ, (μ.map Neg.neg).map Neg.neg = μ := fun μ ↦ by
    rw [Measure.map_map measurable_neg measurable_neg,
      show (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id from by ext x; simp, Measure.map_id]
  refine le_antisymm (sSup_cdf_sub_le_sSup_map_neg P Q) ?_
  simpa only [hinv] using sSup_cdf_sub_le_sSup_map_neg (Q.map Neg.neg) (P.map Neg.neg)

private lemma measureReal_ge_le_of_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z) {c n : ℝ} (hc : 1 ≤ c)
    (hgt : ∀ ε : ℝ, 0 ≤ ε → μ.real {ω | ε < Z ω} ≤ c * Real.exp (-2 * n * ε ^ 2))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ Z ω} ≤ c * Real.exp (-2 * n * δ ^ 2) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simpa using measureReal_le_one.trans hc
  · set ε : ℕ → ℝ := fun m ↦ max 0 (δ - 1 / ((m : ℝ) + 1))
    have hε_lim : Tendsto ε atTop (𝓝 δ) := by
      have hlim : Tendsto ε atTop (𝓝 (max 0 (δ - 0))) := tendsto_const_nhds.max
        (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      rwa [sub_zero, max_eq_right hδ_pos.le] at hlim
    have hC_anti : Antitone fun m : ℕ ↦ {ω | ε m < Z ω} :=
      fun m₁ m₂ hm _ hω ↦ (by dsimp [ε]; gcongr : ε m₁ ≤ ε m₂).trans_lt hω
    have hC_inter : (⋂ m : ℕ, {ω | ε m < Z ω}) = {ω | δ ≤ Z ω} := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun hω ↦ le_of_tendsto hε_lim (Eventually.of_forall fun m ↦ (hω m).le), fun hω m ↦ ?_⟩
      have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact (max_lt hδ_pos (by linarith)).trans_le hω
    have hlim_lhs : Tendsto (fun m : ℕ ↦ μ.real {ω | ε m < Z ω}) atTop
        (𝓝 (μ.real {ω | δ ≤ Z ω})) := by
      rw [← hC_inter]; simp_rw [measureReal_def]
      exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
        (tendsto_measure_iInter_atTop
          (fun _ ↦ (measurableSet_lt measurable_const hZ).nullMeasurableSet)
          hC_anti ⟨0, measure_ne_top μ _⟩)
    have hlim_rhs : Tendsto (fun m : ℕ ↦ c * Real.exp (-2 * n * (ε m) ^ 2)) atTop
        (𝓝 (c * Real.exp (-2 * n * δ ^ 2))) :=
      tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp
        (tendsto_const_nhds.mul (hε_lim.pow 2)))
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Eventually.of_forall fun m ↦ hgt (ε m) (le_max_left _ _))

section GeneralSample

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Measure ℝ} [IsProbabilityMeasure Q]
  {κ : Type*} [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}

/-- **Massart's One-Sided Tight Dvoretzky–Kiefer–Wolfowitz Inequality (strict upper tail).**
For mutually independent measurable random variables $(X_i)_{i \in \kappa}$ with marginal law $Q$
and $\delta \ge 0$, $\mu\bigl(\sup_{t \in \mathbb{R}} (\hat{F}_X(t) - F_Q(t)) > \delta\bigr) \le
\exp(-2 |\kappa| \delta^2)$. -/
theorem measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_le
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ < sSup (Set.range fun t : ℝ ↦
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ0
  · simp [measureReal_le_one]
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · have hemp : {ω | δ < sSup (Set.range fun t : ℝ ↦
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (csSup_le (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦ ht ▸ cdf_sub_le_one _ Q t).trans hδ1
    rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
  set n : ℕ := Fintype.card κ
  have hn : 1 ≤ n := Fintype.card_pos
  have := isProbabilityMeasure_unifIoo
  have := isProbabilityMeasure_unifCube n
  let e : κ ≃ Fin n := Fintype.equivFin κ
  let Y : Fin n → Ω → ℝ := fun j ω ↦ X (e.symm j) ω
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ h_meas (e.symm j)
  have hY_map : μ.map (fun ω j ↦ Y j ω) = Measure.pi (fun _ : Fin n ↦ Q) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hY_meas j).aemeasurable)).mp
      (h_indep.precomp e.symm.injective)]
    congr 1; funext j; exact h_law (e.symm j)
  let qMap : (Fin n → ℝ) → (Fin n → ℝ) := fun u j ↦ Q.quantile (u j)
  have hqMap_meas : Measurable qMap :=
    measurable_pi_iff.mpr fun j ↦ Q.measurable_quantile.comp (measurable_pi_apply j)
  have hqMap_law : (unifCube n).map qMap = Measure.pi (fun _ : Fin n ↦ Q) :=
    (measurePreserving_pi (fun _ : Fin n ↦ unifIoo) (fun _ : Fin n ↦ Q)
      (fun _ ↦ Q.measurePreserving_quantile)).map_eq
  obtain ⟨q_enum, hq_surj⟩ := exists_surjective_nat ℚ
  set B : ℕ → Set (Fin n → ℝ) := fun M ↦ ⋃ m ∈ Finset.range M,
    {y | δ < empiricalCdfOfFintype y (q_enum m) - cdf Q (q_enum m)}
  have hB_meas : ∀ M, MeasurableSet (B M) := fun M ↦
    Finset.measurableSet_biUnion (Finset.range M) fun m _ ↦ measurableSet_lt measurable_const
      ((measurable_empiricalCdfOfFintype_apply (q_enum m : ℝ)).sub measurable_const)
  have hB_mono : Monotone B := fun M₁ M₂ hM y hy ↦ by
    rcases Set.mem_iUnion₂.mp hy with ⟨m, hm, hmy⟩
    exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr ((Finset.mem_range.mp hm).trans_le hM), hmy⟩
  set B_inf : Set (Fin n → ℝ) :=
    {y | δ < sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype y t - cdf Q t)}
  have hB_union : (⋃ M : ℕ, B M) = B_inf := by
    ext y
    have hrat_eq : sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype y t - cdf Q t) =
        sSup (Set.range fun q : ℚ ↦ empiricalCdfOfFintype y q - cdf Q q) :=
      sSup_cdf_sub_eq_sSup_rat _ Q
    have hbddQ : BddAbove (Set.range fun q : ℚ ↦ empiricalCdfOfFintype y q - cdf Q q) :=
      ⟨1, by rintro _ ⟨q, rfl⟩; exact cdf_sub_le_one _ Q q⟩
    simp only [Set.mem_iUnion, B, B_inf, Set.mem_ofPred_eq, hrat_eq]
    rw [lt_csSup_iff hbddQ (Set.range_nonempty _)]
    simp only [Set.mem_range, exists_exists_eq_and]
    refine ⟨fun ⟨_, m, _, hm⟩ ↦ ⟨q_enum m, hm⟩, fun ⟨q, hq⟩ ↦ ?_⟩
    obtain ⟨m, rfl⟩ := hq_surj q
    exact ⟨m + 1, m, Finset.mem_range.mpr (Nat.lt_succ_self m), hq⟩
  have hpre_eq : {ω | δ < sSup (Set.range fun t : ℝ ↦
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)} = (fun ω j ↦ Y j ω) ⁻¹' B_inf := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, B_inf]
    rw [show (fun i ↦ X i ω) = (fun j ↦ Y j ω) ∘ e from by ext i; simp [Y],
      empiricalCdfOfFintype_comp_equiv e]
  rw [hpre_eq, ← map_measureReal_apply (measurable_pi_iff.mpr hY_meas)
      (hB_union ▸ MeasurableSet.iUnion hB_meas), hY_map, ← hB_union]
  have hlim : Tendsto (fun M : ℕ ↦ (Measure.pi fun _ : Fin n ↦ Q).real (B M)) atTop
      (𝓝 ((Measure.pi fun _ : Fin n ↦ Q).real (⋃ M : ℕ, B M))) := by
    simp_rw [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hB_mono)
  refine le_of_tendsto hlim (Eventually.of_forall fun M ↦ ?_)
  rw [← hqMap_law, map_measureReal_apply hqMap_meas (hB_meas M)]
  let T : Finset ℝ := (Finset.range M).image fun m ↦ cdf Q (q_enum m)
  have hT_sub : ∀ x ∈ T, x ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩; exact ⟨cdf_nonneg Q _, cdf_le_one Q _⟩
  have hsub_ae : qMap ⁻¹' B M ≤ᵐ[unifCube n] {u | ∃ x ∈ T, δ ≤ indSum x u / (n : ℝ) - x} := by
    filter_upwards [ae_mem_Ioo_unifCube n] with u hu hpre
    rcases Set.mem_iUnion₂.mp hpre with ⟨m, hm, hlt⟩
    refine ⟨cdf Q (q_enum m), Finset.mem_image.mpr ⟨m, hm, rfl⟩, ?_⟩
    have heq : empiricalCdfOfFintype (qMap u) (q_enum m) =
        indSum (cdf Q (q_enum m)) u / (n : ℝ) := by
      rw [empiricalCdfOfFintype_apply, Fintype.card_fin, div_eq_inv_mul]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff := Q.quantile_le_iff (hu j).1 (hu j).2 (x := (q_enum m : ℝ))
      by_cases h : u j ≤ cdf Q (q_enum m) <;> [simp [qMap, h, hiff.mpr h];
        simp [qMap, h, mt hiff.mp h]]
    exact (heq ▸ hlt : δ < _).le
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
    (measureReal_unifCube_exists_finset_le hn hδ0 hδ1 hT_sub)

/-- **Massart's One-Sided Tight Dvoretzky–Kiefer–Wolfowitz Inequality (closed upper tail).** -/
theorem measureReal_sSup_empiricalCdfOfFintype_sub_cdf_ge_le
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ sSup (Set.range fun t : ℝ ↦
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  have hZ : Measurable fun ω ↦ sSup (Set.range fun t : ℝ ↦
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t) :=
    (measurable_sSup_empiricalCdfOfFintype_sub_cdf Q).comp (measurable_pi_iff.mpr h_meas)
  simpa only [one_mul] using measureReal_ge_le_of_gt_le hZ le_rfl (fun ε hε ↦ by
    simpa only [one_mul] using
      measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_le h_indep h_meas h_law hε) hδ

/-- **Massart's One-Sided Tight Dvoretzky–Kiefer–Wolfowitz Inequality (strict lower tail).** -/
theorem measureReal_sSup_cdf_sub_empiricalCdfOfFintype_gt_le
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ < sSup (Set.range fun t : ℝ ↦
      cdf Q t - empiricalCdfOfFintype (fun i ↦ X i ω) t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  let Q' : Measure ℝ := Q.map Neg.neg
  have : IsProbabilityMeasure Q' :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  let Y : κ → Ω → ℝ := fun i ω ↦ -X i ω
  have hY_indep : iIndepFun Y μ := h_indep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (h_meas i).neg
  have hY_law : ∀ i, μ.map (Y i) = Q' := fun i ↦ by
    change μ.map (Neg.neg ∘ X i) = Q.map Neg.neg
    rw [← Measure.map_map measurable_neg (h_meas i), h_law i]
  have hset_eq : {ω | δ < sSup (Set.range fun t : ℝ ↦
        cdf Q t - empiricalCdfOfFintype (fun i ↦ X i ω) t)} =
      {ω | δ < sSup (Set.range fun s : ℝ ↦
        empiricalCdfOfFintype (fun i ↦ Y i ω) s - cdf Q' s)} := by
    ext ω; simp only [Set.mem_ofPred_eq, empiricalCdfOfFintype_def]
    rw [sSup_cdf_sub_eq_sSup_map_neg
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q]
    have hemp_map :
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ).map Neg.neg =
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Y i ω) : Measure ℝ) :=
      Measure.ext fun B hB ↦ by
        rw [Measure.map_apply measurable_neg hB,
          TauCeti.Probability.empiricalMeasureOfFintype_apply (measurable_neg hB),
          TauCeti.Probability.empiricalMeasureOfFintype_apply hB]
        rfl
    rw [hemp_map]
  rw [hset_eq]
  exact measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_le hY_indep hY_meas hY_law hδ

/-- **Massart's One-Sided Tight Dvoretzky–Kiefer–Wolfowitz Inequality (closed lower tail).** -/
theorem measureReal_sSup_cdf_sub_empiricalCdfOfFintype_ge_le
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ sSup (Set.range fun t : ℝ ↦
      cdf Q t - empiricalCdfOfFintype (fun i ↦ X i ω) t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  have hZ : Measurable fun ω ↦ sSup (Set.range fun t : ℝ ↦
      cdf Q t - empiricalCdfOfFintype (fun i ↦ X i ω) t) :=
    (measurable_sSup_cdf_sub_empiricalCdfOfFintype Q).comp (measurable_pi_iff.mpr h_meas)
  simpa only [one_mul] using measureReal_ge_le_of_gt_le hZ le_rfl (fun ε hε ↦ by
    simpa only [one_mul] using
      measureReal_sSup_cdf_sub_empiricalCdfOfFintype_gt_le h_indep h_meas h_law hε) hδ

/-- **Massart's Tight Two-Sided Dvoretzky–Kiefer–Wolfowitz Inequality (strict tail).**
For mutually independent measurable random variables $(X_i)_{i \in \kappa}$ with marginal law $Q$
and $\delta \ge 0$, $\mu\bigl(D_{\mathrm{KS}}(\hat{P}_X, Q) > \delta\bigr) \le
2 \exp(-2 |\kappa| \delta^2)$. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  have hunion : {ω | δ < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} =
      {ω | δ < sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)} ∪
        {ω | δ < sSup (Set.range fun t : ℝ ↦
          cdf Q t - empiricalCdfOfFintype (fun i ↦ X i ω) t)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, kolmogorovSmirnovDist_eq_max_sSup,
      empiricalCdfOfFintype_def, lt_max_iff]
  rw [hunion]
  refine (measureReal_union_le _ _).trans ?_
  linarith [measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_le h_indep h_meas h_law hδ,
    measureReal_sSup_cdf_sub_empiricalCdfOfFintype_gt_le h_indep h_meas h_law hδ]

/-- **Massart's Tight Two-Sided Dvoretzky–Kiefer–Wolfowitz Inequality (closed tail).**
For mutually independent measurable random variables $(X_i)_{i \in \kappa}$ with marginal law $Q$
and $\delta \ge 0$, $\mu\bigl(D_{\mathrm{KS}}(\hat{P}_X, Q) \ge \delta\bigr) \le
2 \exp(-2 |\kappa| \delta^2)$. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le_tight
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) :=
  measureReal_ge_le_of_gt_le
    ((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q).comp
      (measurable_pi_iff.mpr h_meas)) (by norm_num)
    (fun _ hε ↦
      measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le h_indep h_meas h_law hε) hδ

end GeneralSample

/-- Product-measure specialization of Massart's strict two-sided DKW inequality on $Q^{\otimes
\kappa}$. -/
theorem measureReal_pi_kolmogorovSmirnovDist_gt_le_tight
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | δ < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) :=
  measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable) (fun i ↦ measurable_pi_apply i)
    (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ Q) i).map_eq) hδ

/-- Product-measure specialization of Massart's closed two-sided DKW inequality on $Q^{\otimes
\kappa}$. -/
theorem measureReal_pi_kolmogorovSmirnovDist_ge_le
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | δ ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) :=
  measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le_tight
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable) (fun i ↦ measurable_pi_apply i)
    (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ Q) i).map_eq) hδ

private lemma empiricalMeasure_toMeasure_eq_fintype (x : ℕ → ℝ) (n : ℕ) :
    (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) : Measure ℝ) := by
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm

/-- Sequence-prefix specialization of Massart's strict two-sided DKW inequality for the
$(n + 1)$-sample empirical measure `TauCeti.Probability.empiricalMeasure`. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasure_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * δ ^ 2) := by
  simp_rw [empiricalMeasure_toMeasure_eq_fintype]
  simpa only [Fintype.card_fin] using
    measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le
      (X := fun i : Fin (n + 1) ↦ X i)
      (h_indep.precomp Fin.val_injective) (fun i ↦ h_meas i) (fun i ↦ h_law i) hδ

/-- Sequence-prefix specialization of Massart's closed two-sided DKW inequality for the
$(n + 1)$-sample empirical measure `TauCeti.Probability.empiricalMeasure`. -/
theorem measureReal_kolmogorovSmirnovDist_empiricalMeasure_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = Q) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * δ ^ 2) := by
  simp_rw [empiricalMeasure_toMeasure_eq_fintype]
  simpa only [Fintype.card_fin] using
    measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le_tight
      (X := fun i : Fin (n + 1) ↦ X i)
      (h_indep.precomp Fin.val_injective) (fun i ↦ h_meas i) (fun i ↦ h_law i) hδ

end MassartDkw

section UniformAndSharpness

private lemma isProbabilityMeasure_volume_restrict_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩

private lemma cdf_volume_restrict_Icc (t : ℝ) :
    cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) t = min (max t 0) 1 := by
  have := isProbabilityMeasure_volume_restrict_Icc
  rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic,
    show Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min t 1) from by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩,
    Real.volume_Icc, sub_zero]
  rcases lt_or_ge t 0 with ht0 | ht0
  · rw [ENNReal.ofReal_of_nonpos (min_le_of_left_le ht0.le), ENNReal.toReal_zero,
      max_eq_right ht0.le, min_eq_left zero_le_one]
  · rw [ENNReal.toReal_ofReal (le_min ht0 zero_le_one), max_eq_left ht0]

/-- For every Borel measure $P$ on $\mathbb{R}$, the Kolmogorov–Smirnov distance from $P$ to
$\mathrm{Unif}[0, 1]$ coincides with $\sup_{x \in [0, 1]} |F_P(x) - x|$. -/
theorem kolmogorovSmirnovDist_volume_restrict_Icc_eq_sSup_unitInterval (P : Measure ℝ) :
    kolmogorovSmirnovDist P (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      sSup (Set.range fun x : unitInterval ↦ |cdf P x - (x : ℝ)|) := by
  have hbdd : BddAbove (Set.range fun x : unitInterval ↦ |cdf P x - (x : ℝ)|) :=
    ⟨1, fun _ ⟨x, hx⟩ ↦ hx ▸ abs_sub_le_iff.mpr
      ⟨by linarith [cdf_le_one P x, x.2.1], by linarith [cdf_nonneg P x, x.2.2]⟩⟩
  apply le_antisymm
  · rw [kolmogorovSmirnovDist_le_iff]; intro t; rw [cdf_volume_restrict_Icc]
    rcases lt_or_ge t 0 with ht0 | ht0
    · rw [max_eq_right ht0.le, min_eq_left zero_le_one, sub_zero, abs_of_nonneg (cdf_nonneg P t)]
      exact (by simpa [abs_of_nonneg (cdf_nonneg P 0)] using monotone_cdf P ht0.le :
        cdf P t ≤ |cdf P (0 : unitInterval) - ((0 : unitInterval) : ℝ)|).trans
          (le_csSup hbdd ⟨0, rfl⟩)
    · rcases le_or_gt t 1 with ht1 | ht1
      · rw [max_eq_left ht0, min_eq_left ht1]; exact le_csSup hbdd ⟨⟨t, ht0, ht1⟩, rfl⟩
      · rw [max_eq_left ht0, min_eq_right ht1.le]
        have h1 : |cdf P t - 1| ≤ |cdf P (1 : unitInterval) - ((1 : unitInterval) : ℝ)| := by
          change |cdf P t - 1| ≤ |cdf P 1 - 1|
          rw [abs_of_nonpos (by linarith [cdf_le_one P t]),
            abs_of_nonpos (by linarith [cdf_le_one P 1])]
          linarith [monotone_cdf P ht1.le]
        exact h1.trans (le_csSup hbdd ⟨1, rfl⟩)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩; dsimp only
    rw [show |cdf P x - (x : ℝ)| = |cdf P x - cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) x| from by
      rw [cdf_volume_restrict_Icc, max_eq_left x.2.1, min_eq_left x.2.2]]
    exact abs_cdf_sub_le_kolmogorovSmirnovDist P _ x

/-- Uniform $[0, 1]$ empirical process specialization of Massart's strict DKW inequality. -/
theorem measureReal_sSup_abs_empiricalCdfOfFintype_sub_unitInterval_gt_le
    {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ < sSup (Set.range fun x : unitInterval ↦
      |empiricalCdfOfFintype (fun i ↦ X i ω) x - (x : ℝ)|)} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  have := isProbabilityMeasure_volume_restrict_Icc
  simp_rw [empiricalCdfOfFintype_def,
    ← kolmogorovSmirnovDist_volume_restrict_Icc_eq_sSup_unitInterval]
  exact measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_gt_le h_indep h_meas h_law hδ

/-- Uniform $[0, 1]$ empirical process specialization of Massart's closed DKW inequality. -/
theorem measureReal_sSup_abs_empiricalCdfOfFintype_sub_unitInterval_ge_le
    {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (h_law : ∀ i, μ.map (X i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ sSup (Set.range fun x : unitInterval ↦
      |empiricalCdfOfFintype (fun i ↦ X i ω) x - (x : ℝ)|)} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  have := isProbabilityMeasure_volume_restrict_Icc
  simp_rw [empiricalCdfOfFintype_def,
    ← kolmogorovSmirnovDist_volume_restrict_Icc_eq_sSup_unitInterval]
  exact measureReal_kolmogorovSmirnovDist_empiricalMeasureOfFintype_ge_le_tight
    h_indep h_meas h_law hδ

/-- Exact Kolmogorov–Smirnov distance between a Dirac point mass at $u \in [0, 1]$ and
$\mathrm{Unif}[0, 1]$: $D_{\mathrm{KS}}(\delta_u, \mathrm{Unif}[0, 1]) = \max(u, 1 - u)$. -/
theorem kolmogorovSmirnovDist_dirac_volume_restrict_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    kolmogorovSmirnovDist (Measure.dirac u) (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      max u (1 - u) := by
  have hcdf_dirac : ∀ t : ℝ, cdf (Measure.dirac u) t = if u ≤ t then 1 else 0 := fun t ↦ by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases hut : u ≤ t <;> simp [hut]
  rw [kolmogorovSmirnovDist_volume_restrict_Icc_eq_sSup_unitInterval]
  set D : ℝ := sSup (Set.range fun x : unitInterval ↦ |cdf (Measure.dirac u) x - (x : ℝ)|)
  have hpt : ∀ x : unitInterval, |cdf (Measure.dirac u) x - (x : ℝ)| ≤ max u (1 - u) := fun x ↦ by
    rw [hcdf_dirac x]
    by_cases hux : u ≤ (x : ℝ)
    · simp only [hux, ↓reduceIte]; rw [abs_of_nonneg (by linarith [x.2.2])]
      exact (by linarith : 1 - (x : ℝ) ≤ 1 - u).trans (le_max_right _ _)
    · simp only [hux, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg x.2.1]
      exact (le_of_not_ge hux).trans (le_max_left _ _)
  have hbdd : BddAbove (Set.range fun x : unitInterval ↦ |cdf (Measure.dirac u) x - (x : ℝ)|) :=
    ⟨max u (1 - u), by rintro _ ⟨x, rfl⟩; exact hpt x⟩
  have hD_nn : 0 ≤ D := (abs_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
  apply le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ hpt x)
  refine max_le ?_ ?_
  · rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · exact hD_nn
    · by_contra hlt; push Not at hlt
      let x₀ : unitInterval := ⟨(u + D) / 2, by linarith, by linarith [hu.2]⟩
      have hx₀_lt : ¬ u ≤ (x₀ : ℝ) := not_le.mpr (by dsimp [x₀]; linarith)
      have hle : |cdf (Measure.dirac u) x₀ - (x₀ : ℝ)| ≤ D := le_csSup hbdd ⟨x₀, rfl⟩
      have hval : |cdf (Measure.dirac u) x₀ - (x₀ : ℝ)| = (u + D) / 2 := by
        rw [hcdf_dirac x₀]; simp only [hx₀_lt, ↓reduceIte, zero_sub, abs_neg]
        exact abs_of_nonneg x₀.2.1
      linarith
  · let u₀ : unitInterval := ⟨u, hu⟩
    have hle : |cdf (Measure.dirac u) u₀ - (u₀ : ℝ)| ≤ D := le_csSup hbdd ⟨u₀, rfl⟩
    have hu_le : u ≤ (u₀ : ℝ) := le_rfl
    have hval : |cdf (Measure.dirac u) u₀ - (u₀ : ℝ)| = 1 - u := by
      rw [hcdf_dirac u₀]; simp only [hu_le, ↓reduceIte]
      change |1 - u| = 1 - u; exact abs_of_nonneg (sub_nonneg.mpr hu.2)
    linarith

private lemma empiricalMeasureOfFintype_const_fin_succ (n : ℕ) (ω : ℝ) :
    (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin (n + 1) ↦ ω) : Measure ℝ) =
      Measure.dirac ω :=
  Measure.ext fun B hB ↦ by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hB, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Measure.dirac_apply' ω hB]
    exact ENNReal.inv_mul_cancel_left (by positivity) (ENNReal.natCast_ne_top (n + 1))

/-- **Exact single-sample uniform Kolmogorov–Smirnov tail probability.**
For sample size $n = 1$ (`Fin 1`), $Q = \mathrm{Unif}[0, 1]$, and $\delta \in [1 / 2, 1]$, the
exact tail probability is $2(1 - \delta)$. -/
theorem measureReal_kolmogorovSmirnovDist_fin_one_uniform_eq
    {δ : ℝ} (hδ1 : 1 / 2 ≤ δ) (hδ2 : δ ≤ 1) :
    (Measure.pi fun _ : Fin 1 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
      {x : Fin 1 → ℝ | δ ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
        (volume.restrict (Set.Icc (0 : ℝ) 1))} = 2 * (1 - δ) := by
  set U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have := isProbabilityMeasure_volume_restrict_Icc
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ U) 0
  have hemp_one : ∀ x : Fin 1 → ℝ,
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) = Measure.dirac (x 0) :=
    fun x ↦ (congrArg (fun f : Fin 1 → ℝ ↦
      (TauCeti.Probability.empiricalMeasureOfFintype f : Measure ℝ))
      (funext fun i ↦ congrArg x (Subsingleton.elim i 0))).trans
      (empiricalMeasureOfFintype_const_fin_succ 0 (x 0))
  have hpre : {x : Fin 1 → ℝ | δ ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) U} =
      (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' {u : ℝ | δ ≤ kolmogorovSmirnovDist (Measure.dirac u) U} := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hemp_one x]
  have hmS : MeasurableSet {u : ℝ | δ ≤ kolmogorovSmirnovDist (Measure.dirac u) U} := by
    have hfn : (fun u : ℝ ↦ kolmogorovSmirnovDist (Measure.dirac u) U) =
        fun u ↦ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin 1 ↦ u) : Measure ℝ) U :=
      funext fun u ↦ by rw [empiricalMeasureOfFintype_const_fin_succ 0 u]
    change MeasurableSet {u : ℝ | δ ≤ (fun u ↦ kolmogorovSmirnovDist (Measure.dirac u) U) u}
    rw [hfn]
    exact measurableSet_le measurable_const
      ((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype U).comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_id))
  rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) hmS, hmp.map_eq,
    measureReal_def, Measure.restrict_apply hmS]
  have hinter : {u : ℝ | δ ≤ kolmogorovSmirnovDist (Measure.dirac u) U} ∩ Set.Icc (0 : ℝ) 1 =
      Set.Icc 0 (1 - δ) ∪ Set.Icc δ 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_union]
    constructor
    · rintro ⟨hks, hu⟩
      rw [kolmogorovSmirnovDist_dirac_volume_restrict_Icc hu, le_max_iff] at hks
      rcases hks with h1 | h2 <;> [exact Or.inr ⟨h1, hu.2⟩; exact Or.inl ⟨hu.1, by linarith⟩]
    · rintro (⟨hu0, hu1⟩ | ⟨hu0, hu1⟩)
      · have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0, by linarith⟩
        exact ⟨(by linarith : δ ≤ 1 - u).trans ((le_max_right _ _).trans_eq
          (kolmogorovSmirnovDist_dirac_volume_restrict_Icc hu).symm), hu⟩
      · have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hu1⟩
        exact ⟨hu0.trans ((le_max_left _ _).trans_eq
          (kolmogorovSmirnovDist_dirac_volume_restrict_Icc hu).symm), hu⟩
  rw [hinter]
  rcases eq_or_lt_of_le hδ1 with rfl | hδ_gt
  · rw [show Set.Icc (0 : ℝ) (1 - 1 / 2) ∪ Set.Icc (1 / 2) 1 = Set.Icc (0 : ℝ) 1 from by
        ext u; simp only [Set.mem_union, Set.mem_Icc]
        refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        · rcases le_total u (1 / 2) with h | h <;>
            [exact Or.inl ⟨h1, by linarith⟩; exact Or.inr ⟨h, h2⟩],
      Real.volume_Icc]; norm_num
  · have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 - δ)) (Set.Icc δ 1) :=
      Set.disjoint_iff.mpr fun u ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ by linarith
    rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc, sub_zero,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith)]
    ring

/-- **Sharpness of Massart's leading constant $2$ (prefactor $1$ fails).**
At sample size $n = 1$ (`Fin 1`) and $\delta = 3 / 5$, $Q^{\otimes 1}(D_{\mathrm{KS}}(\hat{P}_x, Q)
\ge 3 / 5) = 4 / 5 > \exp(-2 \cdot 1 \cdot (3/5)^2)$ for $Q = \mathrm{Unif}[0, 1]$. -/
theorem exists_kolmogorovSmirnovDist_gt_prefactor_one_lt :
    ∃ (Q : Measure ℝ) (_ : IsProbabilityMeasure Q) (δ : ℝ), 0 < δ ∧
      Real.exp (-2 * (Fintype.card (Fin 1) : ℝ) * δ ^ 2) <
        (Measure.pi fun _ : Fin 1 ↦ Q).real
          {x : Fin 1 → ℝ | δ ≤ kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} := by
  refine ⟨volume.restrict (Set.Icc (0 : ℝ) 1), isProbabilityMeasure_volume_restrict_Icc,
    3 / 5, by norm_num, ?_⟩
  rw [measureReal_kolmogorovSmirnovDist_fin_one_uniform_eq (by norm_num) (by norm_num),
    Fintype.card_fin,
    show Real.exp (-2 * ((1 : ℕ) : ℝ) * (3 / 5 : ℝ) ^ 2) = (Real.exp (18 / 25 : ℝ))⁻¹ from by
      rw [← Real.exp_neg]; congr 1; norm_num,
    inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (18 / 25 : ℝ)]

/-- **Necessity of independence in Massart's DKW inequality.**
For every $n \ge 2$ (sample size $n + 1 \ge 3$), identical uniform $[0, 1]$ copies $X_i(\omega) =
\omega$ satisfy $\mu(D_{\mathrm{KS}}(\hat{P}_X, Q) \ge 1 / 2) = 1 >
2 \exp(-2 (n + 1) (1 / 2)^2)$. -/
theorem exists_identical_copies_kolmogorovSmirnovDist_ge_gt_dkw {n : ℕ} (hn : 2 ≤ n) :
    ∃ (μ Q : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure Q)
      (X : Fin (n + 1) → ℝ → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, μ.map (X i) = Q) ∧
        2 * Real.exp (-2 * (Fintype.card (Fin (n + 1)) : ℝ) * (1 / 2 : ℝ) ^ 2) <
          μ.real {ω | (1 / 2 : ℝ) ≤ kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} := by
  set U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hU : IsProbabilityMeasure U := isProbabilityMeasure_volume_restrict_Icc
  refine ⟨U, U, hU, hU, (fun _ ω ↦ ω), (fun _ ↦ measurable_id), (fun _ ↦ Measure.map_id), ?_⟩
  have hae_one : ∀ᵐ ω ∂U, (1 / 2 : ℝ) ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin (n + 1) ↦ ω) : Measure ℝ) U := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
    rw [empiricalMeasureOfFintype_const_fin_succ n ω,
      kolmogorovSmirnovDist_dirac_volume_restrict_Icc hω, le_max_iff]
    rcases le_total (1 / 2) ω with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)]
  have huniv : U {ω | (1 / 2 : ℝ) ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin (n + 1) ↦ ω) : Measure ℝ) U} =
      U Set.univ := measure_congr (ae_eq_univ.mpr hae_one)
  rw [measureReal_def, huniv, measure_univ, ENNReal.toReal_one, Fintype.card_fin]
  have hn3 : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
  have hexp_le : Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) ≤ Real.exp (-3 / 2 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hinv : Real.exp (-3 / 2 : ℝ) < 1 / 2 := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) from by ring, Real.exp_neg,
      inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (3 / 2 : ℝ)]
  linarith

end UniformAndSharpness

end ProbabilityTheory
