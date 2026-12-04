module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.TaylorIdempotent

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Equidistribution Realization for Large-Gap Taylor Idempotents

This module provides the deterministic equidistribution and telescoping frequency-gap realization
engine on `UnitAddCircle` ($\mathbb{T} = \mathbb{R}/\mathbb{Z}$):
1. **Generalized Fejér equidistribution** (`AddCircle.tendsto_setIntegral_mul_periodic`):
   for any $w \in L^1([a, b])$ and continuous $g : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
   that is $1$-periodic in the second coordinate,
   $\int_{[a, b]} w(x)\, g(x, M x)\,dx \to \int_{[a, b]} w(x) \int_0^1 g(x, y)\,dy\,dx$
   as $M \to \infty$.
2. **Telescoping frequency-gap realization** (`AddCircle.trigPoly3`, `AddCircle.avgRpow3`,
   `AddCircle.exists_taylorIdempotent_approx_prod_avgRpow3`): for any nonempty finite set
   $S \subset \mathbb{N}^3$ whose second-and-third frequency pairs are distinct, any scale list
   $s : \mathrm{Fin}\,R \to \mathbb{N}$, and any gap threshold $N \in \mathbb{N}$, rapidly growing
   fast frequencies realize the dilated product $\prod_t \mathrm{avgRpow3}(S, p, s_t x)$ within
   arbitrary tolerance $\tau > 0$ on both $E \cap [\alpha - \delta, \alpha + \delta]$ and $[0, 1]$
   by a single Taylor idempotent $T_H$ with `AddCircle.HasFreqGapsGt N H`.

## Main declarations

- `AddCircle.tendsto_setIntegral_mul_periodic`: generalized Fejér equidistribution with an $L^1$
  weight.
- `AddCircle.trigPoly3`, `AddCircle.avgRpow3`: three-frequency-coordinate idempotent trigonometric
  polynomials and their two-variable $L^p$ averages.
- `AddCircle.exists_taylorIdempotent_approx_prod_avgRpow3`: telescoping Fejér realization of finite
  products of dilated `AddCircle.avgRpow3` profiles by large-gap Taylor idempotents.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace AddCircle

/-! ### Part 1: Generalized Fejér Equidistribution -/

section FejerEquidistribution

private lemma periodic_eq_fract {h : ℝ → ℝ} (hper : Function.Periodic h 1) (y : ℝ) :
    h y = h (Int.fract y) := by
  have hmul : Int.fract y + (⌊y⌋ : ℝ) * 1 = y := by rw [Int.fract, mul_one, sub_add_cancel]
  conv_lhs => rw [← hmul]
  exact hper.int_mul ⌊y⌋ (Int.fract y)

private lemma intervalIntegral_periodic_nat_mul_add {h : ℝ → ℝ}
    (hper : Function.Periodic h 1) (a : ℝ) (k : ℕ) :
    (∫ t in a..(a + (k : ℝ)), h t) = (k : ℝ) * ∫ y in (0 : ℝ)..1, h y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcont_add : a + ((k + 1 : ℕ) : ℝ) = (a + (k : ℝ)) + 1 := by push_cast; ring
    rw [hcont_add]
    by_cases hint : IntervalIntegrable h volume 0 1
    · have hint0 : IntervalIntegrable h volume 0 (0 + 1) := by simpa only [zero_add] using hint
      have hint1 : IntervalIntegrable h volume a (a + (k : ℝ)) := by
        clear ih hcont_add
        induction k with
        | zero => simp
        | succ m ihm =>
          have hm : a + ((m + 1 : ℕ) : ℝ) = (a + (m : ℝ)) + 1 := by push_cast; ring
          rw [hm]
          have hstep : IntervalIntegrable h volume (a + (m : ℝ)) ((a + (m : ℝ)) + 1) :=
            (hper.intervalIntegrable_iff (t₁ := a + (m : ℝ)) (t₂ := 0)).mpr hint0
          exact ihm.trans hstep
      have hint2 : IntervalIntegrable h volume (a + (k : ℝ)) ((a + (k : ℝ)) + 1) :=
        (hper.intervalIntegrable_iff (t₁ := a + (k : ℝ)) (t₂ := 0)).mpr hint0
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, ih]
      have h1 : (∫ t in (a + (k : ℝ))..((a + (k : ℝ)) + 1), h t) = ∫ y in (0 : ℝ)..1, h y := by
        simpa only [zero_add] using hper.intervalIntegral_add_eq (a + (k : ℝ)) 0
      rw [h1]
      push_cast
      ring
    · have h0 : (∫ y in (0 : ℝ)..1, h y) = 0 := intervalIntegral.integral_undef hint
      have hnot : ¬ IntervalIntegrable h volume a ((a + (k : ℝ)) + 1) := by
        intro hok
        have hmem : a + (k : ℝ) ∈ Set.uIcc a ((a + (k : ℝ)) + 1) :=
          Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by linarith⟩)
        have hsub : IntervalIntegrable h volume (a + (k : ℝ)) ((a + (k : ℝ)) + 1) :=
          hok.mono_set (Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc)
        have h01 := (hper.intervalIntegrable_iff (t₁ := a + (k : ℝ)) (t₂ := 0)).mp hsub
        exact hint (by simpa only [zero_add] using h01)
      rw [intervalIntegral.integral_undef hnot, h0, mul_zero]

private lemma periodic_bounded_of_continuous {h : ℝ → ℝ} (hcont : Continuous h)
    (hper : Function.Periodic h 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, |h y| ≤ B := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨y₀, _, hy₀⟩ := hcomp.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩ hcont.abs.continuousOn
  refine ⟨|h y₀|, abs_nonneg _, fun y ↦ ?_⟩
  have hfrac_mem : Int.fract y ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  rw [periodic_eq_fract hper y]
  exact hy₀ hfrac_mem

private lemma tendsto_intervalIntegral_periodic_mul {h : ℝ → ℝ} (hcont : Continuous h)
    (hper : Function.Periodic h 1) {u v : ℝ} (huv : u ≤ v) :
    Tendsto (fun M : ℕ ↦ ∫ x in u..v, h ((M : ℝ) * x)) atTop
      (𝓝 ((v - u) * ∫ y in (0 : ℝ)..1, h y)) := by
  obtain ⟨B, hB_nn, hB⟩ := periodic_bounded_of_continuous hcont hper
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * (B + 1) / ε)
  refine ⟨max 1 M₀, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_left 1 M₀) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hM_gt : 2 * (B + 1) / ε < (M : ℝ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast (le_trans (le_max_right 1 M₀) hM))
  have hsub : (∫ x in u..v, h ((M : ℝ) * x)) =
      (M : ℝ)⁻¹ * ∫ t in ((M : ℝ) * u)..((M : ℝ) * v), h t := by
    have hcomp := intervalIntegral.integral_comp_mul_left h (a := u) (b := v) hM_pos.ne'
    simpa only [smul_eq_mul] using hcomp
  set k : ℕ := ⌊(M : ℝ) * (v - u)⌋₊
  have hlen_nn : 0 ≤ (M : ℝ) * (v - u) := mul_nonneg hM_pos.le (sub_nonneg.mpr huv)
  have hk_le : (k : ℝ) ≤ (M : ℝ) * (v - u) := Nat.floor_le hlen_nn
  have hk_lt : (M : ℝ) * (v - u) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsplit : (∫ t in ((M : ℝ) * u)..((M : ℝ) * v), h t) =
      (∫ t in ((M : ℝ) * u)..((M : ℝ) * u + (k : ℝ)), h t) +
        ∫ t in ((M : ℝ) * u + (k : ℝ))..((M : ℝ) * v), h t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [intervalIntegral_periodic_nat_mul_add hper ((M : ℝ) * u) k] at hsplit
  have hrem_le : |∫ t in ((M : ℝ) * u + (k : ℝ))..((M : ℝ) * v), h t| ≤ B := by
    have hle_end : (M : ℝ) * u + (k : ℝ) ≤ (M : ℝ) * v := by linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (M : ℝ) * u + (k : ℝ))
      (b := (M : ℝ) * v) (f := h) (C := B) (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hB t)
    rw [Real.norm_eq_abs] at hnorm
    have hdist : |(M : ℝ) * v - ((M : ℝ) * u + (k : ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    calc |∫ t in ((M : ℝ) * u + (k : ℝ))..((M : ℝ) * v), h t|
      _ ≤ B * |(M : ℝ) * v - ((M : ℝ) * u + (k : ℝ))| := hnorm
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hdist hB_nn
      _ = B := mul_one B
  have hint_le : |∫ y in (0 : ℝ)..1, h y| ≤ B := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := h) (C := B) (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hB t)
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hnorm
  rw [Real.dist_eq, hsub, hsplit]
  have hdiff : (M : ℝ)⁻¹ * ((k : ℝ) * (∫ y in (0 : ℝ)..1, h y) +
        ∫ t in ((M : ℝ) * u + (k : ℝ))..((M : ℝ) * v), h t) -
      (v - u) * (∫ y in (0 : ℝ)..1, h y) =
      (M : ℝ)⁻¹ * (((k : ℝ) - (M : ℝ) * (v - u)) * (∫ y in (0 : ℝ)..1, h y) +
        ∫ t in ((M : ℝ) * u + (k : ℝ))..((M : ℝ) * v), h t) := by
    field_simp [hM_pos.ne']
    ring
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
  have hfrac_le : |(k : ℝ) - (M : ℝ) * (v - u)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hnum_le : |((k : ℝ) - (M : ℝ) * (v - u)) * (∫ y in (0 : ℝ)..1, h y) +
      ∫ t in ((M : ℝ) * u + (k : ℝ))..((M : ℝ) * v), h t| ≤ 2 * B := by
    calc _ ≤ |((k : ℝ) - (M : ℝ) * (v - u)) * (∫ y in (0 : ℝ)..1, h y)| +
            |∫ t in ((M : ℝ) * u + (k : ℝ))..((M : ℝ) * v), h t| := abs_add_le _ _
      _ = |(k : ℝ) - (M : ℝ) * (v - u)| * |∫ y in (0 : ℝ)..1, h y| +
            |∫ t in ((M : ℝ) * u + (k : ℝ))..((M : ℝ) * v), h t| := by rw [abs_mul]
      _ ≤ 1 * B + B := add_le_add (mul_le_mul hfrac_le hint_le (abs_nonneg _) zero_le_one) hrem_le
      _ = 2 * B := by ring
  calc (M : ℝ)⁻¹ * |((k : ℝ) - (M : ℝ) * (v - u)) * (∫ y in (0 : ℝ)..1, h y) +
          ∫ t in ((M : ℝ) * u + (k : ℝ))..((M : ℝ) * v), h t|
    _ ≤ (M : ℝ)⁻¹ * (2 * B) := mul_le_mul_of_nonneg_left hnum_le (inv_pos.mpr hM_pos).le
    _ < (M : ℝ)⁻¹ * (2 * (B + 1)) := by
        refine mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hM_pos)
    _ < ε := by
        rw [inv_mul_lt_iff₀ hM_pos]
        have := (div_lt_iff₀ hε).mp hM_gt
        linarith

private lemma intervalIntegral_sum_partition {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} {K : ℕ} (hK : 1 ≤ K) :
    (∫ x in a..b, f x) =
      ∑ k ∈ Finset.range K,
        ∫ x in (a + (k : ℝ) * ((b - a) / (K : ℝ)))..
          (a + ((k + 1 : ℕ) : ℝ) * ((b - a) / (K : ℝ))),
          f x := by
  set h : ℝ := (b - a) / (K : ℝ)
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlast : a + (K : ℝ) * h = b := by
    dsimp only [h]
    field_simp [hK_ne]
    ring
  suffices hpart : ∀ n : ℕ,
      (∫ x in a..(a + (n : ℝ) * h), f x) =
        ∑ k ∈ Finset.range n,
          ∫ x in (a + (k : ℝ) * h)..(a + ((k + 1 : ℕ) : ℝ) * h), f x by
    simpa only [hlast] using hpart K
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih,
      intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)]

private lemma tendsto_intervalIntegral_continuous_periodic {H : ℝ × ℝ → ℝ} (hH_cont : Continuous H)
    (hH_per : ∀ x y : ℝ, H (x, y + 1) = H (x, y)) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun M : ℕ ↦ ∫ x in a..b, H (x, (M : ℝ) * x)) atTop
      (𝓝 (∫ x in a..b, ∫ y in (0 : ℝ)..1, H (x, y))) := by
  have havg_cont : Continuous fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, H (x, y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ H (x, y)) hH_cont 0 1
  rw [Metric.tendsto_atTop]
  intro ε hε
  set L : ℝ := b - a + 1
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  set η : ℝ := ε / (4 * L)
  have hη_pos : 0 < η := by positivity
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hH_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
  obtain ⟨K, hK_gt⟩ := exists_nat_gt ((b - a) / δ)
  let K' : ℕ := max 1 K
  have hK'_ge1 : 1 ≤ K' := le_max_left 1 K
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr hK'_ge1
  set step : ℝ := (b - a) / (K' : ℝ)
  have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) hK'_pos.le
  have hstep_lt : step < δ := by
    dsimp only [step]
    rw [div_lt_iff₀ hK'_pos]
    have hK'_gt : (b - a) / δ < (K' : ℝ) :=
      lt_of_lt_of_le hK_gt (by exact_mod_cast le_max_right 1 K)
    have := (div_lt_iff₀ hδ_pos).mp hK'_gt
    linarith
  have hH_close : ∀ ⦃x₁ x₂ : ℝ⦄, x₁ ∈ Set.Icc a b → x₂ ∈ Set.Icc a b → |x₁ - x₂| ≤ step →
      ∀ y : ℝ, |H (x₁, y) - H (x₂, y)| < η := by
    intro x₁ x₂ hx₁ hx₂ hdist y
    have hper_y : ∀ x : ℝ, H (x, y) = H (x, Int.fract y) := fun x ↦
      periodic_eq_fract (h := fun t ↦ H (x, t)) (fun t ↦ hH_per x t) y
    rw [hper_y x₁, hper_y x₂]
    have hfy : Int.fract y ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
    have hdist_prod : dist (x₁, Int.fract y) (x₂, Int.fract y) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
      exact lt_of_le_of_lt hdist hstep_lt
    simpa only [Real.dist_eq] using
      hδ (x₁, Int.fract y) ⟨hx₁, hfy⟩ (x₂, Int.fract y) ⟨hx₂, hfy⟩ hdist_prod
  let xk : ℕ → ℝ := fun k ↦ a + (k : ℝ) * step
  have hxk_mem : ∀ k ≤ K', xk k ∈ Set.Icc a b := fun k hk ↦ by
    dsimp only [xk]
    have hk_le : (k : ℝ) * step ≤ b - a := by
      dsimp only [step]
      have hk' : (k : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hk
      have hdiv : (k : ℝ) / (K' : ℝ) ≤ 1 := (div_le_one hK'_pos).mpr hk'
      calc (k : ℝ) * ((b - a) / (K' : ℝ)) = ((k : ℝ) / (K' : ℝ)) * (b - a) := by ring
        _ ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hab)
        _ = b - a := one_mul _
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hstep_nn], by linarith⟩
  have hstep_tend : ∀ k ∈ Finset.range K',
      Tendsto (fun M : ℕ ↦ ∫ x in (xk k)..(xk (k + 1)), H (xk k, (M : ℝ) * x)) atTop
        (𝓝 ((xk (k + 1) - xk k) * ∫ y in (0 : ℝ)..1, H (xk k, y))) := fun k _ ↦ by
    have hle : xk k ≤ xk (k + 1) := by
      dsimp only [xk]
      push_cast
      nlinarith
    exact tendsto_intervalIntegral_periodic_mul
      (hH_cont.comp (continuous_const.prodMk continuous_id))
      (fun y ↦ hH_per (xk k) y) hle
  have hsum_tend := tendsto_finsetSum (Finset.range K') hstep_tend
  rw [Metric.tendsto_atTop] at hsum_tend
  obtain ⟨M₀, hM₀⟩ := hsum_tend (ε / 2) (by positivity)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hM_close : dist (∑ k ∈ Finset.range K', ∫ x in (xk k)..(xk (k + 1)), H (xk k, (M : ℝ) * x))
      (∑ k ∈ Finset.range K', (xk (k + 1) - xk k) * ∫ y in (0 : ℝ)..1, H (xk k, y)) < ε / 2 :=
    hM₀ M hM
  have hcont_M : Continuous fun x : ℝ ↦ H (x, (M : ℝ) * x) :=
    hH_cont.comp (continuous_id.prodMk (continuous_const.mul continuous_id))
  have hlhs_part := intervalIntegral_sum_partition (a := a) (b := b) hcont_M hK'_ge1
  have hrhs_part := intervalIntegral_sum_partition (a := a) (b := b) havg_cont hK'_ge1
  have hxk_sub : ∀ k : ℕ, xk (k + 1) - xk k = step := fun k ↦ by
    dsimp only [xk]; push_cast; ring
  have hpiece_lhs : |((∫ x in a..b, H (x, (M : ℝ) * x)) -
      ∑ k ∈ Finset.range K', ∫ x in (xk k)..(xk (k + 1)), H (xk k, (M : ℝ) * x))| ≤
      (b - a) * η := by
    rw [hlhs_part, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range K', ((∫ x in (xk k)..(xk (k + 1)), H (x, (M : ℝ) * x)) -
            ∫ x in (xk k)..(xk (k + 1)), H (xk k, (M : ℝ) * x))|
      _ ≤ ∑ k ∈ Finset.range K', |(∫ x in (xk k)..(xk (k + 1)), H (x, (M : ℝ) * x)) -
            ∫ x in (xk k)..(xk (k + 1)), H (xk k, (M : ℝ) * x)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range K', step * η := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < K' := Finset.mem_range.mp hk
            have hle : xk k ≤ xk (k + 1) := by linarith [hxk_sub k]
            have hconst_M : Continuous fun x : ℝ ↦ H (xk k, (M : ℝ) * x) :=
              hH_cont.comp (continuous_const.prodMk (continuous_const.mul continuous_id))
            rw [← intervalIntegral.integral_sub (hcont_M.intervalIntegrable _ _)
              (hconst_M.intervalIntegrable _ _)]
            have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := xk k)
              (b := xk (k + 1)) (C := η)
              (f := fun x ↦ H (x, (M : ℝ) * x) - H (xk k, (M : ℝ) * x)) fun x hx ↦ by
                rw [Set.uIoc_of_le hle] at hx
                have hx_mem : x ∈ Set.Icc a b :=
                  ⟨le_trans (hxk_mem k hk_lt.le).1 hx.1.le, le_trans hx.2 (hxk_mem (k + 1) hk_lt).2⟩
                have hdiff_le : |x - xk k| ≤ step := by
                  rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2, hxk_sub k]
                have hcl := hH_close hx_mem (hxk_mem k hk_lt.le) hdiff_le ((M : ℝ) * x)
                simpa only [Real.norm_eq_abs] using hcl.le
            rw [Real.norm_eq_abs, hxk_sub k, abs_of_nonneg hstep_nn] at hbound
            linarith
      _ = (b - a) * η := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp only [step]
            field_simp [hK'_pos.ne']
  have hpiece_rhs : |((∫ x in a..b, ∫ y in (0 : ℝ)..1, H (x, y)) -
      ∑ k ∈ Finset.range K', (xk (k + 1) - xk k) * ∫ y in (0 : ℝ)..1, H (xk k, y))| ≤
      (b - a) * η := by
    rw [hrhs_part, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range K', ((∫ x in (xk k)..(xk (k + 1)), ∫ y in (0 : ℝ)..1, H (x, y)) -
            (xk (k + 1) - xk k) * ∫ y in (0 : ℝ)..1, H (xk k, y))|
      _ ≤ ∑ k ∈ Finset.range K', |(∫ x in (xk k)..(xk (k + 1)), ∫ y in (0 : ℝ)..1, H (x, y)) -
            (xk (k + 1) - xk k) * ∫ y in (0 : ℝ)..1, H (xk k, y)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range K', step * η := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_lt : k < K' := Finset.mem_range.mp hk
            have hle : xk k ≤ xk (k + 1) := by linarith [hxk_sub k]
            have hconst : (xk (k + 1) - xk k) * (∫ y in (0 : ℝ)..1, H (xk k, y)) =
                ∫ _x in (xk k)..(xk (k + 1)), ∫ y in (0 : ℝ)..1, H (xk k, y) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
            rw [hconst, ← intervalIntegral.integral_sub (havg_cont.intervalIntegrable _ _)
              intervalIntegrable_const]
            have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := xk k)
              (b := xk (k + 1)) (C := η)
              (f := fun x ↦ (∫ y in (0 : ℝ)..1, H (x, y)) - ∫ y in (0 : ℝ)..1, H (xk k, y))
              fun x hx ↦ by
                rw [Set.uIoc_of_le hle] at hx
                have hx_mem : x ∈ Set.Icc a b :=
                  ⟨le_trans (hxk_mem k hk_lt.le).1 hx.1.le, le_trans hx.2 (hxk_mem (k + 1) hk_lt).2⟩
                have hdiff_le : |x - xk k| ≤ step := by
                  rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2, hxk_sub k]
                have hc1 : Continuous fun y : ℝ ↦ H (x, y) :=
                  hH_cont.comp (continuous_const.prodMk continuous_id)
                have hc2 : Continuous fun y : ℝ ↦ H (xk k, y) :=
                  hH_cont.comp (continuous_const.prodMk continuous_id)
                rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub
                  (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
                have hin := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
                  (b := 1) (C := η) (f := fun y ↦ H (x, y) - H (xk k, y)) fun y _ ↦ by
                    have hcl := hH_close hx_mem (hxk_mem k hk_lt.le) hdiff_le y
                    simpa only [Real.norm_eq_abs] using hcl.le
                simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hin
            rw [Real.norm_eq_abs, hxk_sub k, abs_of_nonneg hstep_nn] at hbound
            linarith
      _ = (b - a) * η := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp only [step]
            field_simp [hK'_pos.ne']
  rw [Real.dist_eq] at hM_close ⊢
  have hba_eta : (b - a) * η ≤ ε / 4 := by
    dsimp only [η, L]
    have hdiv : (b - a) / (4 * (b - a + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    calc (b - a) * (ε / (4 * (b - a + 1))) = ((b - a) / (4 * (b - a + 1))) * ε := by ring
      _ ≤ (1 / 4) * ε := mul_le_mul_of_nonneg_right hdiv hε.le
      _ = ε / 4 := by ring
  have htri1 := abs_sub_le (∫ x in a..b, H (x, (M : ℝ) * x))
    (∑ k ∈ Finset.range K', ∫ x in (xk k)..(xk (k + 1)), H (xk k, (M : ℝ) * x))
    (∫ x in a..b, ∫ y in (0 : ℝ)..1, H (x, y))
  have htri2 := abs_sub_le
    (∑ k ∈ Finset.range K', ∫ x in (xk k)..(xk (k + 1)), H (xk k, (M : ℝ) * x))
    (∑ k ∈ Finset.range K', (xk (k + 1) - xk k) * ∫ y in (0 : ℝ)..1, H (xk k, y))
    (∫ x in a..b, ∫ y in (0 : ℝ)..1, H (x, y))
  have hsym : |(∑ k ∈ Finset.range K', (xk (k + 1) - xk k) * ∫ y in (0 : ℝ)..1, H (xk k, y)) -
      ∫ x in a..b, ∫ y in (0 : ℝ)..1, H (x, y)| ≤ (b - a) * η := by
    rwa [abs_sub_comm]
  linarith

/-- **Generalized Fejér equidistribution**: if $w$ is integrable on $[a, b]$ and
$g : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is continuous and $1$-periodic in its second
argument, then $\int_{[a, b]} w(x)\, g(x, M x)\,dx \to \int_{[a, b]} w(x) \int_0^1 g(x, y)\,dy\,dx$
as $M \to \infty$. -/
theorem tendsto_setIntegral_mul_periodic {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Set.Icc a b) volume) {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : ∀ x y : ℝ, g (x, y + 1) = g (x, y)) :
    Tendsto (fun M : ℕ ↦ ∫ x in Set.Icc a b, w x * g (x, (M : ℝ) * x)) atTop
      (𝓝 (∫ x in Set.Icc a b, w x * ∫ y in (0 : ℝ)..1, g (x, y))) := by
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hmem0 : (a, (0 : ℝ)) ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨le_rfl, hab⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨⟨x₀, y₀⟩, _, hmax⟩ := hcomp.exists_isMaxOn ⟨(a, 0), hmem0⟩ hg_cont.abs.continuousOn
  set B : ℝ := |g (x₀, y₀)| + 1
  have hB_pos : 0 < B := by positivity
  have hg_bound : ∀ x ∈ Set.Icc a b, ∀ y : ℝ, |g (x, y)| ≤ B := fun x hx y ↦ by
    have hper_y : g (x, y) = g (x, Int.fract y) :=
      periodic_eq_fract (h := fun t ↦ g (x, t)) (fun t ↦ hg_per x t) y
    rw [hper_y]
    have hfy : Int.fract y ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
    have hle : |g (x, Int.fract y)| ≤ |g (x₀, y₀)| := hmax ⟨hx, hfy⟩
    linarith
  have havg_cont : Continuous fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, g (x, y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ g (x, y)) hg_cont 0 1
  have havg_bound : ∀ x ∈ Set.Icc a b, |∫ y in (0 : ℝ)..1, g (x, y)| ≤ B := fun x hx ↦ by
    have hin := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun y ↦ g (x, y)) (C := B) fun y _ ↦ by
        simpa only [Real.norm_eq_abs] using hg_bound x hx y
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hin
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hind_int : Integrable (Set.indicator (Set.Icc a b) w) volume :=
    hw.integrable_indicator measurableSet_Icc
  obtain ⟨f, _, hf_close, hf_cont, hf_int⟩ :=
    hind_int.exists_hasCompactSupport_integral_sub_le (ε := ε / (4 * B)) (by positivity)
  have hf_Icc : (∫ x in Set.Icc a b, |w x - f x|) ≤ ε / (4 * B) := by
    calc ∫ x in Set.Icc a b, |w x - f x|
      _ = ∫ x in Set.Icc a b, ‖Set.indicator (Set.Icc a b) w x - f x‖ := by
          refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
          rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
      _ ≤ ∫ x, ‖Set.indicator (Set.Icc a b) w x - f x‖ :=
          setIntegral_le_integral (hind_int.sub hf_int).norm
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ ε / (4 * B) := hf_close
  have hH_cont : Continuous (fun p : ℝ × ℝ ↦ f p.1 * g p) :=
    (hf_cont.comp continuous_fst).mul hg_cont
  have hH_per : ∀ x y : ℝ, f x * g (x, y + 1) = f x * g (x, y) := fun x y ↦ by rw [hg_per]
  have hH_tend := tendsto_intervalIntegral_continuous_periodic hH_cont hH_per hab
  rw [Metric.tendsto_atTop] at hH_tend
  obtain ⟨M₀, hM₀⟩ := hH_tend (ε / 2) (by positivity)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hM_dist := hM₀ M hM
  rw [Real.dist_eq] at hM_dist ⊢
  have hM_lhs_eq : (∫ x in a..b, f x * g (x, (M : ℝ) * x)) =
      ∫ x in Set.Icc a b, f x * g (x, (M : ℝ) * x) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have hM_rhs_eq : (∫ x in a..b, ∫ y in (0 : ℝ)..1, f x * g (x, y)) =
      ∫ x in Set.Icc a b, f x * ∫ y in (0 : ℝ)..1, g (x, y) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    exact intervalIntegral.integral_const_mul (f x) (fun y ↦ g (x, y))
  rw [hM_lhs_eq, hM_rhs_eq] at hM_dist
  have hdiff_int : IntegrableOn (fun x ↦ |w x - f x|) (Set.Icc a b) volume :=
    (hw.sub hf_int.integrableOn).abs
  have happrox : ∀ {φ : ℝ → ℝ}, Continuous φ → (∀ x ∈ Set.Icc a b, |φ x| ≤ B) →
      |(∫ x in Set.Icc a b, w x * φ x) - (∫ x in Set.Icc a b, f x * φ x)| ≤ ε / 4 := by
    intro φ hφ_cont hφ_bound
    have hφ_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ‖φ x‖ ≤ B :=
      (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
        simpa only [Real.norm_eq_abs] using hφ_bound x hx
    have hwφ : IntegrableOn (fun x ↦ w x * φ x) (Set.Icc a b) volume :=
      Integrable.mul_bdd hw hφ_cont.aestronglyMeasurable hφ_ae
    have hfφ : IntegrableOn (fun x ↦ f x * φ x) (Set.Icc a b) volume :=
      (hf_cont.mul hφ_cont).integrableOn_Icc
    have hsub_eq : (∫ x in Set.Icc a b, w x * φ x) - (∫ x in Set.Icc a b, f x * φ x) =
        ∫ x in Set.Icc a b, (w x - f x) * φ x := by
      rw [← integral_sub hwφ hfφ]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      ring
    rw [hsub_eq]
    have hsub_int : IntegrableOn (fun x ↦ |(w x - f x) * φ x|) (Set.Icc a b) volume :=
      (Integrable.mul_bdd (hw.sub hf_int.integrableOn) hφ_cont.aestronglyMeasurable hφ_ae).abs
    calc |∫ x in Set.Icc a b, (w x - f x) * φ x|
      _ ≤ ∫ x in Set.Icc a b, |(w x - f x) * φ x| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun x ↦ (w x - f x) * φ x)
      _ ≤ ∫ x in Set.Icc a b, B * |w x - f x| := by
          refine setIntegral_mono_on hsub_int (hdiff_int.const_mul B) measurableSet_Icc
            fun x hx ↦ ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hφ_bound x hx) (abs_nonneg _)
      _ = B * ∫ x in Set.Icc a b, |w x - f x| := integral_const_mul B _
      _ ≤ B * (ε / (4 * B)) := mul_le_mul_of_nonneg_left hf_Icc hB_pos.le
      _ = ε / 4 := by field_simp [hB_pos.ne']
  have h1 := happrox (φ := fun x ↦ g (x, (M : ℝ) * x))
    (hg_cont.comp (continuous_id.prodMk (continuous_const.mul continuous_id)))
    (fun x hx ↦ hg_bound x hx ((M : ℝ) * x))
  have h2 := happrox havg_cont havg_bound
  have h2' : |(∫ x in Set.Icc a b, f x * ∫ y in (0 : ℝ)..1, g (x, y)) -
      (∫ x in Set.Icc a b, w x * ∫ y in (0 : ℝ)..1, g (x, y))| ≤ ε / 4 := by
    rwa [abs_sub_comm]
  have htri1 := abs_sub_le (∫ x in Set.Icc a b, w x * g (x, (M : ℝ) * x))
    (∫ x in Set.Icc a b, f x * g (x, (M : ℝ) * x))
    (∫ x in Set.Icc a b, w x * ∫ y in (0 : ℝ)..1, g (x, y))
  have htri2 := abs_sub_le (∫ x in Set.Icc a b, f x * g (x, (M : ℝ) * x))
    (∫ x in Set.Icc a b, f x * ∫ y in (0 : ℝ)..1, g (x, y))
    (∫ x in Set.Icc a b, w x * ∫ y in (0 : ℝ)..1, g (x, y))
  linarith

end FejerEquidistribution

/-! ### Part 2: Telescoping Frequency-Gap Realization -/

section TelescopingGapRealization

private lemma coe_add_one_unitAddCircle (x : ℝ) :
    ((x + 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]

private lemma fourier_natCast_mul_coe (k m : ℕ) (x : ℝ) :
    fourier (k : ℤ) (((m : ℝ) * x : ℝ) : UnitAddCircle) =
      fourier (((k * m : ℕ) : ℤ)) (x : UnitAddCircle) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  congr 1
  push_cast
  ring

private lemma finset_prod_fourier {ι : Type*} (s : Finset ι) (a : ι → ℤ) (u : UnitAddCircle) :
    ∏ i ∈ s, fourier (a i) u = fourier (∑ i ∈ s, a i) u := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, ← fourier_add]

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hf x (Finset.mem_cons_self x s))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Three-frequency-coordinate idempotent trigonometric polynomial
$Q_S(x, y, w) = \sum_{(a, b, c) \in S} e_a(\bar{x}) e_b(\bar{y}) e_c(\bar{w})$. -/
noncomputable def trigPoly3 (S : Finset (ℕ × ℕ × ℕ)) (x y w : ℝ) : ℂ :=
  ∑ t ∈ S, fourier (t.1 : ℤ) (x : UnitAddCircle) *
    fourier (t.2.1 : ℤ) (y : UnitAddCircle) * fourier (t.2.2 : ℤ) (w : UnitAddCircle)

/-- Two-variable $L^p$ average of `AddCircle.trigPoly3`:
$\Phi_{S, p}(x) = \int_0^1 \int_0^1 \|Q_S(x, y, w)\|^p\,dw\,dy$. -/
noncomputable def avgRpow3 (S : Finset (ℕ × ℕ × ℕ)) (p : ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, ‖trigPoly3 S x y w‖ ^ p

/-- Evaluation formula for `AddCircle.trigPoly3`. -/
theorem trigPoly3_apply (S : Finset (ℕ × ℕ × ℕ)) (x y w : ℝ) :
    trigPoly3 S x y w =
      ∑ t ∈ S, fourier (t.1 : ℤ) (x : UnitAddCircle) *
        fourier (t.2.1 : ℤ) (y : UnitAddCircle) * fourier (t.2.2 : ℤ) (w : UnitAddCircle) :=
  rfl

/-- Evaluation of `AddCircle.trigPoly3` on the empty frequency set. -/
@[simp]
theorem trigPoly3_empty (x y w : ℝ) : trigPoly3 ∅ x y w = 0 := by
  simp [trigPoly3]

/-- Evaluation formula for `AddCircle.avgRpow3`. -/
theorem avgRpow3_apply (S : Finset (ℕ × ℕ × ℕ)) (p x : ℝ) :
    avgRpow3 S p x = ∫ y in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, ‖trigPoly3 S x y w‖ ^ p :=
  rfl

/-- Continuity of `AddCircle.trigPoly3` in all three real variables. -/
theorem continuous_trigPoly3 (S : Finset (ℕ × ℕ × ℕ)) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ trigPoly3 S q.1 q.2.1 q.2.2) := by
  unfold trigPoly3
  refine continuous_finsetSum S fun t _ ↦ ?_
  have h1 : Continuous fun q : ℝ × ℝ × ℝ ↦ fourier (t.1 : ℤ) (q.1 : UnitAddCircle) :=
    (fourier (t.1 : ℤ)).continuous.comp ((AddCircle.continuous_mk' 1).comp continuous_fst)
  have h2 : Continuous fun q : ℝ × ℝ × ℝ ↦ fourier (t.2.1 : ℤ) (q.2.1 : UnitAddCircle) :=
    (fourier (t.2.1 : ℤ)).continuous.comp
      ((AddCircle.continuous_mk' 1).comp (continuous_fst.comp continuous_snd))
  have h3 : Continuous fun q : ℝ × ℝ × ℝ ↦ fourier (t.2.2 : ℤ) (q.2.2 : UnitAddCircle) :=
    (fourier (t.2.2 : ℤ)).continuous.comp
      ((AddCircle.continuous_mk' 1).comp (continuous_snd.comp continuous_snd))
  exact (h1.mul h2).mul h3

/-- $1$-periodicity of `AddCircle.trigPoly3` in the first coordinate. -/
@[simp]
theorem trigPoly3_add_one_left (S : Finset (ℕ × ℕ × ℕ)) (x y w : ℝ) :
    trigPoly3 S (x + 1) y w = trigPoly3 S x y w := by
  simp only [trigPoly3, coe_add_one_unitAddCircle]

/-- $1$-periodicity of `AddCircle.trigPoly3` in the second coordinate. -/
@[simp]
theorem trigPoly3_add_one_mid (S : Finset (ℕ × ℕ × ℕ)) (x y w : ℝ) :
    trigPoly3 S x (y + 1) w = trigPoly3 S x y w := by
  simp only [trigPoly3, coe_add_one_unitAddCircle]

/-- $1$-periodicity of `AddCircle.trigPoly3` in the third coordinate. -/
@[simp]
theorem trigPoly3_add_one_right (S : Finset (ℕ × ℕ × ℕ)) (x y w : ℝ) :
    trigPoly3 S x y (w + 1) = trigPoly3 S x y w := by
  simp only [trigPoly3, coe_add_one_unitAddCircle]

/-- Continuity of `AddCircle.avgRpow3` for every non-negative exponent $p \ge 0$. -/
theorem continuous_avgRpow3 (S : Finset (ℕ × ℕ × ℕ)) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (avgRpow3 S p) := by
  have hnorm_cont : Continuous fun q : (ℝ × ℝ) × ℝ ↦ ‖trigPoly3 S q.1.1 q.1.2 q.2‖ ^ p := by
    have hq : Continuous fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact ((continuous_trigPoly3 S).comp hq).norm.rpow_const fun _ ↦ Or.inr hp
  have hmid : Continuous fun q : ℝ × ℝ ↦ ∫ w in (0 : ℝ)..1, ‖trigPoly3 S q.1 q.2 w‖ ^ p :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) (w : ℝ) ↦ ‖trigPoly3 S q.1 q.2 w‖ ^ p) hnorm_cont 0 1
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x y : ℝ) ↦ ∫ w in (0 : ℝ)..1, ‖trigPoly3 S x y w‖ ^ p) hmid 0 1

/-- $1$-periodicity of `AddCircle.avgRpow3` at $x + 1$. -/
@[simp]
theorem avgRpow3_add_one (S : Finset (ℕ × ℕ × ℕ)) (p x : ℝ) :
    avgRpow3 S p (x + 1) = avgRpow3 S p x := by
  simp only [avgRpow3, trigPoly3_add_one_left]

/-- $1$-periodicity of `AddCircle.avgRpow3`. -/
theorem avgRpow3_periodic (S : Finset (ℕ × ℕ × ℕ)) (p : ℝ) :
    Function.Periodic (avgRpow3 S p) 1 :=
  avgRpow3_add_one S p

/-- Pointwise non-negativity of `AddCircle.avgRpow3`. -/
theorem avgRpow3_nonneg (S : Finset (ℕ × ℕ × ℕ)) (p x : ℝ) :
    0 ≤ avgRpow3 S p x :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) p

private lemma exists_large_nat_approx_two {α δ : ℝ} (hδ : 0 < δ) {E : Set ℝ}
    (hE : MeasurableSet E) {W : ℝ → ℝ} (hW : Continuous W) {g : ℝ × ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : ∀ x y : ℝ, g (x, y + 1) = g (x, y))
    (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, D < m ∧
      |(∫ x in E ∩ Set.Icc (α - δ) (α + δ), W x * g (x, (m : ℝ) * x)) -
        (∫ x in E ∩ Set.Icc (α - δ) (α + δ), W x * ∫ y in (0 : ℝ)..1, g (x, y))| < η ∧
      |(∫ x in (0 : ℝ)..1, W x * g (x, (m : ℝ) * x)) -
        (∫ x in (0 : ℝ)..1, W x * ∫ y in (0 : ℝ)..1, g (x, y))| < η := by
  have h1 := tendsto_setIntegral_mul_periodic (a := α - δ) (b := α + δ) (by linarith)
    (hW.integrableOn_Icc.indicator hE) hg_cont hg_per
  have h2 := tendsto_setIntegral_mul_periodic (a := 0) (b := 1) zero_le_one
    hW.integrableOn_Icc hg_cont hg_per
  rw [Metric.tendsto_atTop] at h1 h2
  obtain ⟨M₁, hM₁⟩ := h1 η hη
  obtain ⟨M₂, hM₂⟩ := h2 η hη
  let m : ℕ := max (D + 1) (max M₁ M₂)
  have hm_gt : D < m := by
    have : D + 1 ≤ m := le_max_left _ _
    omega
  have hm1 := hM₁ m (le_trans (le_max_left M₁ M₂) (le_max_right (D + 1) _))
  have hm2 := hM₂ m (le_trans (le_max_right M₁ M₂) (le_max_right (D + 1) _))
  rw [Real.dist_eq] at hm1 hm2
  have heq_E : ∀ φ : ℝ → ℝ,
      (∫ x in Set.Icc (α - δ) (α + δ), E.indicator W x * φ x) =
        ∫ x in E ∩ Set.Icc (α - δ) (α + δ), W x * φ x := fun φ ↦ by
    have hind : (fun x ↦ E.indicator W x * φ x) = E.indicator (fun x ↦ W x * φ x) := by
      ext x
      by_cases hx : x ∈ E <;> simp [hx]
    rw [hind, setIntegral_indicator hE, Set.inter_comm]
  have heq_01 : ∀ φ : ℝ → ℝ,
      (∫ x in Set.Icc (0 : ℝ) 1, W x * φ x) = ∫ x in (0 : ℝ)..1, W x * φ x := fun φ ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rw [heq_E (fun x ↦ g (x, (m : ℝ) * x)), heq_E (fun x ↦ ∫ y in (0 : ℝ)..1, g (x, y))] at hm1
  rw [heq_01 (fun x ↦ g (x, (m : ℝ) * x)), heq_01 (fun x ↦ ∫ y in (0 : ℝ)..1, g (x, y))] at hm2
  exact ⟨m, hm_gt, hm1, hm2⟩

private lemma exists_freqs_approx (S : Finset (ℕ × ℕ × ℕ)) {p : ℝ} (hp : 0 < p)
    {α δ : ℝ} (hδ : 0 < δ) {E : Set ℝ} (hE : MeasurableSet E)
    (R : ℕ) (s : Fin R → ℕ) (D : ℕ) {W : ℝ → ℝ} (hW : Continuous W) {τ : ℝ} (hτ : 0 < τ) :
    ∃ M₁ M₂ : Fin R → ℕ,
      (∀ t : Fin R,
        D + ∑ u ∈ Finset.univ.filter (· < t),
          (S.sup (fun q ↦ q.2.1) * M₁ u + S.sup (fun q ↦ q.2.2) * M₂ u) < M₁ t ∧
        D + ∑ u ∈ Finset.univ.filter (· < t),
          (S.sup (fun q ↦ q.2.1) * M₁ u + S.sup (fun q ↦ q.2.2) * M₂ u) +
          S.sup (fun q ↦ q.2.1) * M₁ t < M₂ t) ∧
      |(∫ x in E ∩ Set.Icc (α - δ) (α + δ),
          W x * ∏ t : Fin R, ‖trigPoly3 S ((s t : ℝ) * x) ((M₁ t : ℝ) * x) ((M₂ t : ℝ) * x)‖ ^ p) -
        (∫ x in E ∩ Set.Icc (α - δ) (α + δ),
          W x * ∏ t : Fin R, avgRpow3 S p ((s t : ℝ) * x))| < τ ∧
      |(∫ x in (0 : ℝ)..1,
          W x * ∏ t : Fin R, ‖trigPoly3 S ((s t : ℝ) * x) ((M₁ t : ℝ) * x) ((M₂ t : ℝ) * x)‖ ^ p) -
        (∫ x in (0 : ℝ)..1,
          W x * ∏ t : Fin R, avgRpow3 S p ((s t : ℝ) * x))| < τ := by
  induction R generalizing W τ with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, fun t ↦ Fin.elim0 t, ?_, ?_⟩ <;> simp [hτ]
  | succ R ih =>
    let s' : Fin R → ℕ := fun t ↦ s t.castSucc
    let sL : ℕ := s (Fin.last R)
    let W' : ℝ → ℝ := fun x ↦ W x * avgRpow3 S p ((sL : ℝ) * x)
    have hW'_cont : Continuous W' :=
      hW.mul ((continuous_avgRpow3 S hp.le).comp (continuous_const.mul continuous_id))
    obtain ⟨M₁', M₂', hgrow', hE_ih, h01_ih⟩ := ih s' hW'_cont (τ := τ / 2) (by positivity)
    let P' : ℝ → ℝ := fun x ↦
      ∏ t : Fin R, ‖trigPoly3 S ((s' t : ℝ) * x) ((M₁' t : ℝ) * x) ((M₂' t : ℝ) * x)‖ ^ p
    have hP'_cont : Continuous P' := by
      refine continuous_finsetProd Finset.univ fun t _ ↦ ?_
      have hq : Continuous fun x : ℝ ↦
          (((s' t : ℝ) * x), (((M₁' t : ℝ) * x), ((M₂' t : ℝ) * x))) :=
        (continuous_const.mul continuous_id).prodMk
          ((continuous_const.mul continuous_id).prodMk (continuous_const.mul continuous_id))
      exact ((continuous_trigPoly3 S).comp hq).norm.rpow_const fun _ ↦ Or.inr hp.le
    let Wprev : ℝ → ℝ := fun x ↦ W x * P' x
    have hWprev_cont : Continuous Wprev := hW.mul hP'_cont
    let Bmax : ℕ := S.sup fun q ↦ q.2.1
    let Cmax : ℕ := S.sup fun q ↦ q.2.2
    let Dlast : ℕ := D + ∑ u : Fin R, (Bmax * M₁' u + Cmax * M₂' u)
    let g₁ : ℝ × ℝ → ℝ := fun q ↦
      ∫ w in (0 : ℝ)..1, ‖trigPoly3 S ((sL : ℝ) * q.1) q.2 w‖ ^ p
    have hg₁_cont : Continuous g₁ := by
      have h3 : Continuous fun z : (ℝ × ℝ) × ℝ ↦
          ‖trigPoly3 S ((sL : ℝ) * z.1.1) z.1.2 z.2‖ ^ p := by
        have hq : Continuous fun z : (ℝ × ℝ) × ℝ ↦
            (((sL : ℝ) * z.1.1), (z.1.2, z.2)) :=
          (continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
        exact ((continuous_trigPoly3 S).comp hq).norm.rpow_const fun _ ↦ Or.inr hp.le
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : ℝ × ℝ) (w : ℝ) ↦ ‖trigPoly3 S ((sL : ℝ) * q.1) q.2 w‖ ^ p) h3 0 1
    have hg₁_per : ∀ x y : ℝ, g₁ (x, y + 1) = g₁ (x, y) := fun x y ↦ by
      simp only [g₁, trigPoly3_add_one_mid]
    obtain ⟨m₁, hm₁_gt, hE_m1, h01_m1⟩ :=
      exists_large_nat_approx_two (α := α) hδ hE hWprev_cont hg₁_cont hg₁_per Dlast
        (η := τ / 4) (by positivity)
    let g₂ : ℝ × ℝ → ℝ := fun q ↦
      ‖trigPoly3 S ((sL : ℝ) * q.1) ((m₁ : ℝ) * q.1) q.2‖ ^ p
    have hg₂_cont : Continuous g₂ := by
      have hq : Continuous fun q : ℝ × ℝ ↦
          (((sL : ℝ) * q.1), (((m₁ : ℝ) * q.1), q.2)) :=
        (continuous_const.mul continuous_fst).prodMk
          ((continuous_const.mul continuous_fst).prodMk continuous_snd)
      exact ((continuous_trigPoly3 S).comp hq).norm.rpow_const fun _ ↦ Or.inr hp.le
    have hg₂_per : ∀ x w : ℝ, g₂ (x, w + 1) = g₂ (x, w) := fun x w ↦ by
      simp only [g₂, trigPoly3_add_one_right]
    obtain ⟨m₂, hm₂_gt, hE_m2, h01_m2⟩ :=
      exists_large_nat_approx_two (α := α) hδ hE hWprev_cont hg₂_cont hg₂_per
        (Dlast + Bmax * m₁) (η := τ / 4) (by positivity)
    let M₁ : Fin (R + 1) → ℕ := Fin.snoc M₁' m₁
    let M₂ : Fin (R + 1) → ℕ := Fin.snoc M₂' m₂
    have hprod_P : ∀ x : ℝ,
        W x * ∏ t : Fin (R + 1),
          ‖trigPoly3 S ((s t : ℝ) * x) ((M₁ t : ℝ) * x) ((M₂ t : ℝ) * x)‖ ^ p =
        Wprev x * g₂ (x, (m₂ : ℝ) * x) := fun x ↦ by
      rw [Fin.prod_univ_castSucc]
      simp only [M₁, M₂, Fin.snoc_castSucc, Fin.snoc_last, Wprev, P', g₂, s', sL]
      ring
    have hprod_Q : ∀ x : ℝ,
        W x * ∏ t : Fin (R + 1), avgRpow3 S p ((s t : ℝ) * x) =
        W' x * ∏ t : Fin R, avgRpow3 S p ((s' t : ℝ) * x) := fun x ↦ by
      rw [Fin.prod_univ_castSucc]
      simp only [W', s', sL]
      ring
    have hmid_eq : ∀ x : ℝ,
        Wprev x * (∫ y in (0 : ℝ)..1, g₁ (x, y)) = W' x * P' x := fun x ↦ by
      simp only [Wprev, W', g₁, avgRpow3]
      ring
    have hmid2_eq : ∀ x : ℝ,
        Wprev x * (∫ w in (0 : ℝ)..1, g₂ (x, w)) = Wprev x * g₁ (x, (m₁ : ℝ) * x) := fun x ↦ by
      simp only [g₁, g₂]
    refine ⟨M₁, M₂, ?_, ?_, ?_⟩
    · intro t
      refine Fin.lastCases ?_ (fun v ↦ ?_) t
      · have hsum_last :
            (∑ u ∈ Finset.univ.filter (· < Fin.last R), (Bmax * M₁ u + Cmax * M₂ u)) =
              ∑ u : Fin R, (Bmax * M₁' u + Cmax * M₂' u) := by
          symm
          refine Finset.sum_bij (fun (u : Fin R) _ ↦ u.castSucc)
            (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last u⟩)
            (fun _ _ _ _ h ↦ Fin.castSucc_injective R h)
            (fun w hw ↦ ?_)
            (fun u _ ↦ by simp only [M₁, M₂, Fin.snoc_castSucc])
          have hw_lt : w < Fin.last R := (Finset.mem_filter.mp hw).2
          exact ⟨w.castPred (ne_of_lt hw_lt), Finset.mem_univ _, Fin.castSucc_castPred w _⟩
        simp only [M₁, M₂, Fin.snoc_last]
        change D + ∑ u ∈ Finset.univ.filter (· < Fin.last R), (Bmax * M₁ u + Cmax * M₂ u) < m₁ ∧
          D + ∑ u ∈ Finset.univ.filter (· < Fin.last R), (Bmax * M₁ u + Cmax * M₂ u) +
            Bmax * m₁ < m₂
        rw [hsum_last]
        exact ⟨hm₁_gt, hm₂_gt⟩
      · have hsum_cast :
            (∑ u ∈ Finset.univ.filter (· < v.castSucc), (Bmax * M₁ u + Cmax * M₂ u)) =
              ∑ u ∈ Finset.univ.filter (· < v), (Bmax * M₁' u + Cmax * M₂' u) := by
          symm
          refine Finset.sum_bij (fun (u : Fin R) _ ↦ u.castSucc)
            (fun u hu ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ _ _ h ↦ Fin.castSucc_injective R h)
            (fun w hw ↦ ?_)
            (fun u _ ↦ by simp only [M₁, M₂, Fin.snoc_castSucc])
          have hw_lt : w < v.castSucc := (Finset.mem_filter.mp hw).2
          have hw_last : w < Fin.last R := lt_trans hw_lt (Fin.castSucc_lt_last v)
          refine ⟨w.castPred (ne_of_lt hw_last), ?_, Fin.castSucc_castPred w _⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred w _]
          exact hw_lt
        simp only [M₁, M₂, Fin.snoc_castSucc]
        change D + ∑ u ∈ Finset.univ.filter (· < v.castSucc), (Bmax * M₁ u + Cmax * M₂ u) < M₁' v ∧
          D + ∑ u ∈ Finset.univ.filter (· < v.castSucc), (Bmax * M₁ u + Cmax * M₂ u) +
            Bmax * M₁' v < M₂' v
        rw [hsum_cast]
        exact hgrow' v
    · simp_rw [hprod_P, hprod_Q]
      simp_rw [hmid_eq] at hE_m1
      simp_rw [hmid2_eq] at hE_m2
      have htri := abs_sub_le
        (∫ x in E ∩ Set.Icc (α - δ) (α + δ), Wprev x * g₂ (x, (m₂ : ℝ) * x))
        (∫ x in E ∩ Set.Icc (α - δ) (α + δ), Wprev x * g₁ (x, (m₁ : ℝ) * x))
        (∫ x in E ∩ Set.Icc (α - δ) (α + δ), W' x * ∏ t : Fin R, avgRpow3 S p ((s' t : ℝ) * x))
      have htri2 := abs_sub_le
        (∫ x in E ∩ Set.Icc (α - δ) (α + δ), Wprev x * g₁ (x, (m₁ : ℝ) * x))
        (∫ x in E ∩ Set.Icc (α - δ) (α + δ), W' x * P' x)
        (∫ x in E ∩ Set.Icc (α - δ) (α + δ), W' x * ∏ t : Fin R, avgRpow3 S p ((s' t : ℝ) * x))
      linarith
    · simp_rw [hprod_P, hprod_Q]
      simp_rw [hmid_eq] at h01_m1
      simp_rw [hmid2_eq] at h01_m2
      have htri := abs_sub_le
        (∫ x in (0 : ℝ)..1, Wprev x * g₂ (x, (m₂ : ℝ) * x))
        (∫ x in (0 : ℝ)..1, Wprev x * g₁ (x, (m₁ : ℝ) * x))
        (∫ x in (0 : ℝ)..1, W' x * ∏ t : Fin R, avgRpow3 S p ((s' t : ℝ) * x))
      have htri2 := abs_sub_le
        (∫ x in (0 : ℝ)..1, Wprev x * g₁ (x, (m₁ : ℝ) * x))
        (∫ x in (0 : ℝ)..1, W' x * P' x)
        (∫ x in (0 : ℝ)..1, W' x * ∏ t : Fin R, avgRpow3 S p ((s' t : ℝ) * x))
      linarith

private lemma freq_gap_of_growth {S : Finset (ℕ × ℕ × ℕ)}
    (hS_inj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ × ℕ))) {R N : ℕ} {s M₁ M₂ : Fin R → ℕ}
    (hgrow : ∀ t : Fin R,
      N + ∑ u : Fin R, S.sup Prod.fst * s u +
        ∑ u ∈ Finset.univ.filter (· < t),
          (S.sup (fun q ↦ q.2.1) * M₁ u + S.sup (fun q ↦ q.2.2) * M₂ u) < M₁ t ∧
      N + ∑ u : Fin R, S.sup Prod.fst * s u +
        ∑ u ∈ Finset.univ.filter (· < t),
          (S.sup (fun q ↦ q.2.1) * M₁ u + S.sup (fun q ↦ q.2.2) * M₂ u) +
        S.sup (fun q ↦ q.2.1) * M₁ t < M₂ t)
    {f g : Fin R → ℕ × ℕ × ℕ}
    (hf : ∀ t : Fin R, f t ∈ S) (hg : ∀ t : Fin R, g t ∈ S) (hne : f ≠ g) :
    let h := fun k : Fin R → ℕ × ℕ × ℕ ↦
      ∑ t : Fin R, ((k t).1 * s t + (k t).2.1 * M₁ t + (k t).2.2 * M₂ t)
    h f + N < h g ∨ h g + N < h f := by
  intro h
  let T : Finset (Fin R) := Finset.univ.filter fun t ↦ f t ≠ g t
  have hT : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    funext t
    by_contra hft
    have ht : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hft⟩
    rw [hemp] at ht
    exact Finset.notMem_empty t ht
  let t₀ : Fin R := T.max' hT
  have ht₀_mem : t₀ ∈ T := Finset.max'_mem T hT
  have hfg_ne : f t₀ ≠ g t₀ := (Finset.mem_filter.mp ht₀_mem).2
  have hsnd_ne : (f t₀).2 ≠ (g t₀).2 := fun heq ↦
    hfg_ne (hS_inj (Finset.mem_coe.mpr (hf t₀)) (Finset.mem_coe.mpr (hg t₀)) heq)
  have hhigh_eq : ∀ t : Fin R, t₀ < t → f t = g t := fun t hgt ↦ by
    by_contra hft
    have ht : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hft⟩
    exact not_le_of_gt hgt (Finset.le_max' T t ht)
  let Slow : Finset (Fin R) := Finset.univ.filter (· < t₀)
  let Shigh : Finset (Fin R) := Finset.univ.filter (t₀ < ·)
  have hsplit : ∀ k : Fin R → ℕ × ℕ × ℕ,
      h k = (∑ t : Fin R, (k t).1 * s t) +
        (∑ u ∈ Slow, ((k u).2.1 * M₁ u + (k u).2.2 * M₂ u)) +
        ((k t₀).2.1 * M₁ t₀ + (k t₀).2.2 * M₂ t₀) +
        (∑ u ∈ Shigh, ((k u).2.1 * M₁ u + (k u).2.2 * M₂ u)) := fun k ↦ by
    have huniv : Finset.univ = Slow ∪ insert t₀ Shigh := by
      ext u
      simp only [Slow, Shigh, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        Finset.mem_insert, true_and, true_iff]
      rcases lt_trichotomy u t₀ with hlt | rfl | hgt
      · exact Or.inl hlt
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hgt)
    have hdisj1 : Disjoint Slow (insert t₀ Shigh) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Slow, Shigh, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ,
        true_and] at hu1 hu2
      rcases hu2 with rfl | hgt
      · exact lt_irrefl _ hu1
      · exact lt_asymm hu1 hgt
    have ht₀_notin : t₀ ∉ Shigh := by simp [Shigh]
    have hsep : h k = (∑ t : Fin R, (k t).1 * s t) +
        ∑ t : Fin R, ((k t).2.1 * M₁ t + (k t).2.2 * M₂ t) := by
      dsimp only [h]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    have hpart2 : (∑ t : Fin R, ((k t).2.1 * M₁ t + (k t).2.2 * M₂ t)) =
        (∑ u ∈ Slow, ((k u).2.1 * M₁ u + (k u).2.2 * M₂ u)) +
        ((k t₀).2.1 * M₁ t₀ + (k t₀).2.2 * M₂ t₀) +
        (∑ u ∈ Shigh, ((k u).2.1 * M₁ u + (k u).2.2 * M₂ u)) := by
      conv_lhs => rw [huniv, Finset.sum_union hdisj1, Finset.sum_insert ht₀_notin]
      ring
    rw [hsep, hpart2]
    ring
  have hShigh_eq :
      (∑ u ∈ Shigh, ((f u).2.1 * M₁ u + (f u).2.2 * M₂ u)) =
        ∑ u ∈ Shigh, ((g u).2.1 * M₁ u + (g u).2.2 * M₂ u) :=
    Finset.sum_congr rfl fun u hu ↦ by
      rw [hhigh_eq u (Finset.mem_filter.mp hu).2]
  have hAtot : ∀ k : Fin R → ℕ × ℕ × ℕ, (∀ t, k t ∈ S) →
      (∑ t : Fin R, (k t).1 * s t) ≤ ∑ t : Fin R, S.sup Prod.fst * s t := fun k hk ↦
    Finset.sum_le_sum fun t _ ↦ Nat.mul_le_mul_right (s t) (Finset.le_sup (f := Prod.fst) (hk t))
  have hLlow : ∀ k : Fin R → ℕ × ℕ × ℕ, (∀ t, k t ∈ S) →
      (∑ u ∈ Slow, ((k u).2.1 * M₁ u + (k u).2.2 * M₂ u)) ≤
        ∑ u ∈ Finset.univ.filter (· < t₀),
          (S.sup (fun q ↦ q.2.1) * M₁ u + S.sup (fun q ↦ q.2.2) * M₂ u) := fun k hk ↦
    Finset.sum_le_sum fun u _ ↦ Nat.add_le_add
      (Nat.mul_le_mul_right (M₁ u) (Finset.le_sup (f := fun q : ℕ × ℕ × ℕ ↦ q.2.1) (hk u)))
      (Nat.mul_le_mul_right (M₂ u) (Finset.le_sup (f := fun q : ℕ × ℕ × ℕ ↦ q.2.2) (hk u)))
  have hB_le : ∀ k : Fin R → ℕ × ℕ × ℕ, (∀ t, k t ∈ S) →
      (k t₀).2.1 * M₁ t₀ ≤ S.sup (fun q ↦ q.2.1) * M₁ t₀ := fun k hk ↦
    Nat.mul_le_mul_right (M₁ t₀) (Finset.le_sup (f := fun q : ℕ × ℕ × ℕ ↦ q.2.1) (hk t₀))
  have hM1 := (hgrow t₀).1
  have hM2 := (hgrow t₀).2
  rw [hsplit f, hsplit g, hShigh_eq]
  have hAf := hAtot f hf
  have hAg := hAtot g hg
  have hLf := hLlow f hf
  have hLg := hLlow g hg
  have hBf := hB_le f hf
  have hBg := hB_le g hg
  rcases lt_trichotomy (f t₀).2.2 (g t₀).2.2 with hlt | heq2 | hgt
  · left
    have hstep : (f t₀).2.2 * M₂ t₀ + M₂ t₀ ≤ (g t₀).2.2 * M₂ t₀ := by
      calc (f t₀).2.2 * M₂ t₀ + M₂ t₀ = ((f t₀).2.2 + 1) * M₂ t₀ := by ring
        _ ≤ (g t₀).2.2 * M₂ t₀ := Nat.mul_le_mul_right (M₂ t₀) hlt
    omega
  · have hb_ne : (f t₀).2.1 ≠ (g t₀).2.1 := fun heq1 ↦ hsnd_ne (Prod.ext heq1 heq2)
    rcases lt_trichotomy (f t₀).2.1 (g t₀).2.1 with hlt1 | heq1 | hgt1
    · left
      have hstep : (f t₀).2.1 * M₁ t₀ + M₁ t₀ ≤ (g t₀).2.1 * M₁ t₀ := by
        calc (f t₀).2.1 * M₁ t₀ + M₁ t₀ = ((f t₀).2.1 + 1) * M₁ t₀ := by ring
          _ ≤ (g t₀).2.1 * M₁ t₀ := Nat.mul_le_mul_right (M₁ t₀) hlt1
      rw [heq2]
      omega
    · exact False.elim (hb_ne heq1)
    · right
      have hstep : (g t₀).2.1 * M₁ t₀ + M₁ t₀ ≤ (f t₀).2.1 * M₁ t₀ := by
        calc (g t₀).2.1 * M₁ t₀ + M₁ t₀ = ((g t₀).2.1 + 1) * M₁ t₀ := by ring
          _ ≤ (f t₀).2.1 * M₁ t₀ := Nat.mul_le_mul_right (M₁ t₀) hgt1
      rw [heq2]
      omega
  · right
    have hstep : (g t₀).2.2 * M₂ t₀ + M₂ t₀ ≤ (f t₀).2.2 * M₂ t₀ := by
      calc (g t₀).2.2 * M₂ t₀ + M₂ t₀ = ((g t₀).2.2 + 1) * M₂ t₀ := by ring
        _ ≤ (f t₀).2.2 * M₂ t₀ := Nat.mul_le_mul_right (M₂ t₀) hgt
    omega

/-- **Telescoping frequency-gap realization**: for any nonempty finite set $S \subset \mathbb{N}^3$
whose second-and-third frequency pairs are distinct, any $p > 0$, any scale list
$s : \mathrm{Fin}\,R \to \mathbb{N}$, any gap threshold $N \in \mathbb{N}$, any interval
$[\alpha - \delta, \alpha + \delta]$ ($\delta > 0$) and measurable set $E \subseteq \mathbb{R}$,
and any tolerance $\tau > 0$, there exists a nonempty finite set $H \subset \mathbb{N}$ with
`AddCircle.HasFreqGapsGt N H` whose $L^p$ integrals over $E \cap [\alpha - \delta, \alpha + \delta]$
and $[0, 1]$ lie within $\tau$ of those of
$\prod_{t : \mathrm{Fin}\,R} \mathrm{avgRpow3}(S, p, s_t x)$. -/
theorem exists_taylorIdempotent_approx_prod_avgRpow3 {S : Finset (ℕ × ℕ × ℕ)}
    (hS : S.Nonempty) (hS_inj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ × ℕ)))
    {p : ℝ} (hp : 0 < p) {R : ℕ} (s : Fin R → ℕ) (N : ℕ) {α δ : ℝ} (hδ : 0 < δ)
    {E : Set ℝ} (hE : MeasurableSet E) {τ : ℝ} (hτ : 0 < τ) :
    ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
      |(∫ x in E ∩ Set.Icc (α - δ) (α + δ), ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) -
        (∫ x in E ∩ Set.Icc (α - δ) (α + δ), ∏ t : Fin R, avgRpow3 S p ((s t : ℝ) * x))| < τ ∧
      |(∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) -
        (∫ x in (0 : ℝ)..1, ∏ t : Fin R, avgRpow3 S p ((s t : ℝ) * x))| < τ := by
  let D : ℕ := N + ∑ u : Fin R, S.sup Prod.fst * s u
  obtain ⟨M₁, M₂, hgrow, hE_app, h01_app⟩ :=
    exists_freqs_approx S hp (α := α) hδ hE R s D (W := fun _ ↦ 1) continuous_const hτ
  let F : Finset (Fin R → ℕ × ℕ × ℕ) := Fintype.piFinset fun _ : Fin R ↦ S
  let h : (Fin R → ℕ × ℕ × ℕ) → ℕ := fun k ↦
    ∑ t : Fin R, ((k t).1 * s t + (k t).2.1 * M₁ t + (k t).2.2 * M₂ t)
  let H : Finset ℕ := F.image h
  have hgap_pair : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → h f + N < h g ∨ h g + N < h f := fun f hf g hg hne ↦
    freq_gap_of_growth hS_inj hgrow (Fintype.mem_piFinset.mp hf) (Fintype.mem_piFinset.mp hg) hne
  have hinj : Set.InjOn h (F : Set (Fin R → ℕ × ℕ × ℕ)) := fun f hf g hg heq ↦ by
    by_contra hne
    rcases hgap_pair f (Finset.mem_coe.mp hf) g (Finset.mem_coe.mp hg) hne with hlt | hgt <;>
      omega
  have hH_nonempty : H.Nonempty := by
    obtain ⟨t₀, ht₀⟩ := hS
    exact ⟨h (fun _ ↦ t₀), Finset.mem_image_of_mem h (Fintype.mem_piFinset.mpr fun _ ↦ ht₀)⟩
  have hH_gap : HasFreqGapsGt N H := by
    intro k hk k' hk' hlt
    rcases Finset.mem_image.mp hk with ⟨f, hf, rfl⟩
    rcases Finset.mem_image.mp hk' with ⟨g, hg, rfl⟩
    have hne : f ≠ g := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
    rcases hgap_pair f hf g hg hne with h1 | h2
    · exact h1
    · omega
  have hT_eq : ∀ x : ℝ,
      taylorIdempotent H (x : UnitAddCircle) =
        ∏ t : Fin R, trigPoly3 S ((s t : ℝ) * x) ((M₁ t : ℝ) * x) ((M₂ t : ℝ) * x) := fun x ↦ by
    rw [taylorIdempotent_apply, Finset.sum_image hinj]
    symm
    have hterm : ∀ (t : Fin R) (q : ℕ × ℕ × ℕ),
        fourier (q.1 : ℤ) (((s t : ℝ) * x : ℝ) : UnitAddCircle) *
          fourier (q.2.1 : ℤ) (((M₁ t : ℝ) * x : ℝ) : UnitAddCircle) *
          fourier (q.2.2 : ℤ) (((M₂ t : ℝ) * x : ℝ) : UnitAddCircle) =
        fourier (((q.1 * s t + q.2.1 * M₁ t + q.2.2 * M₂ t : ℕ) : ℤ)) (x : UnitAddCircle) := by
      intro t q
      rw [fourier_natCast_mul_coe, fourier_natCast_mul_coe, fourier_natCast_mul_coe,
        ← fourier_add, ← fourier_add]
      congr 1
    calc ∏ t : Fin R, trigPoly3 S ((s t : ℝ) * x) ((M₁ t : ℝ) * x) ((M₂ t : ℝ) * x)
      _ = ∏ t : Fin R, ∑ q ∈ S,
            fourier (((q.1 * s t + q.2.1 * M₁ t + q.2.2 * M₂ t : ℕ) : ℤ)) (x : UnitAddCircle) := by
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          exact Finset.sum_congr rfl fun q _ ↦ hterm t q
      _ = ∑ k ∈ F, ∏ t : Fin R,
            fourier ((((k t).1 * s t + (k t).2.1 * M₁ t + (k t).2.2 * M₂ t : ℕ) : ℤ))
              (x : UnitAddCircle) := Finset.prod_univ_sum (fun _ : Fin R ↦ S) _
      _ = ∑ k ∈ F, fourier ((h k : ℕ) : ℤ) (x : UnitAddCircle) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [finset_prod_fourier]
          congr 1
          dsimp only [h]
          push_cast
          rfl
  have hnorm_eq : ∀ x : ℝ,
      ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p =
        ∏ t : Fin R, ‖trigPoly3 S ((s t : ℝ) * x) ((M₁ t : ℝ) * x) ((M₂ t : ℝ) * x)‖ ^ p := by
    intro x
    rw [hT_eq x, norm_prod, finset_prod_rpow Finset.univ _ p fun _ _ ↦ norm_nonneg _]
  refine ⟨H, hH_nonempty, hH_gap, ?_, ?_⟩
  · simpa only [one_mul, hnorm_eq] using hE_app
  · simpa only [one_mul, hnorm_eq] using h01_app

end TelescopingGapRealization

end AddCircle
