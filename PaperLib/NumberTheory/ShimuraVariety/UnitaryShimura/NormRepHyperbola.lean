/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet Character Partial-Sum Truncations and Hyperbola Asymptotics for `normRepCount`

Establishes unconditional partial-sum truncations at `s = 1` for non-principal Dirichlet
`L`-functions and their derivatives together with the Dirichlet hyperbola identity and the
unconditional square-root hyperbola remainder for the imaginary-quadratic norm-representation
multiplicity `normRepCount D hD n = (1 ⋆ χ_{-D})(n)`, following Peter Gustav Lejeune Dirichlet
(*Abh. Königl. Preuß. Akad. Wiss. Berlin*, 1849, pp. 69–83) and Sarvadaman Chowla and Atle Selberg
(*J. Reine Angew. Math.* **227**, 1967, pp. 86–110).

## Main declarations

* `NormRepHyperbola.norm_char_partial_sum_le`:
  periodicity character sum bound `‖∑_{k < n} χ(k + 1)‖ ≤ cond` for `χ ≠ 1`.
* `NormRepHyperbola.norm_char_Icc_sum_le`:
  interval character sum bound `‖∑_{k ∈ Icc A B} χ k‖ ≤ 2 * cond` for `χ ≠ 1` and `1 ≤ A`.
* `NormRepHyperbola.norm_LFunction_one_sub_partial_le`:
  unconditional `s = 1` truncation `‖L(1, χ) - ∑_{k=1}^U χ(k)/k‖ ≤ 2 * cond / U`.
* `NormRepHyperbola.norm_deriv_LFunction_one_add_partial_le`:
  Cauchy-circle `s = 1` derivative truncation
  `‖L'(1, χ) + ∑_{k=1}^U χ(k) log k / k‖ ≤ 16 * cond * (1 + log U) / U`.
* `NormRepHyperbola.sum_Icc_divisors_hyperbola_eq`:
  combinatorial Dirichlet hyperbola identity over `Finset.Icc 1 M`.
* `NormRepHyperbola.nat_sqrt_div_bounds`:
  elementary integer square-root sandwich `√M / 2 ≤ ⌊√M⌋ ≤ √M`.
* `NormRepHyperbola.normRepCount_sum_hyperbola_bound`:
  unconditional hyperbola asymptotic
  `|∑_{n=1}^M normRepCount D hD n - M * Re L(1, χ_{-D})| ≤ 7 * D * √M`.
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Complex Filter Finset Metric Topology
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.NormRepHyperbola

/-! ### 1. Dirichlet Character Partial-Sum and `s = 1` `L`-Function Truncations -/

/-- Partial character sum bound `‖∑_{k < n} χ(k + 1)‖ ≤ cond` for `χ ≠ 1`. -/
theorem norm_char_partial_sum_le {cond : ℕ} [NeZero cond]
    {χ : DirichletCharacter ℂ cond} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, χ (k + 1 : ℕ)‖ ≤ (cond : ℝ) := by
  set S : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.range m, χ (k + 1 : ℕ)
  have hrange_zero : ∑ k ∈ Finset.range cond, χ (k : ℕ) = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hχ]
    exact (Finset.sum_bij (fun (j : ZMod cond) _ ↦ j.val)
      (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j))
      (fun _ _ _ _ h ↦ ZMod.val_injective cond h)
      (fun b hb ↦ ⟨(b : ZMod cond), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩)
      (fun _ _ ↦ by simp)).symm
  have hper_S : ∀ m : ℕ, S (m + cond) = S m := fun m ↦ by
    induction m with
    | zero =>
        have h12 : (∑ k ∈ Finset.range cond, χ (k + 1 : ℕ)) + χ (0 : ℕ) =
            (∑ k ∈ Finset.range cond, χ (k : ℕ)) + χ (cond : ℕ) :=
          (Finset.sum_range_succ' (fun k ↦ χ (k : ℕ)) cond).symm.trans
            (Finset.sum_range_succ (fun k ↦ χ (k : ℕ)) cond)
        rw [hrange_zero, zero_add, show χ (cond : ℕ) = χ (0 : ℕ) by simp] at h12
        dsimp only [S]
        rw [Nat.zero_add, Finset.sum_range_zero]
        exact add_right_cancel (h12.trans (zero_add (χ (0 : ℕ))).symm)
    | succ m ih =>
        dsimp only [S] at ih ⊢
        rw [Nat.succ_add, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        simp
  have hmod_S : ∀ r q : ℕ, S (r + cond * q) = S r := fun r q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper_S, ih]
  change ‖S n‖ ≤ (cond : ℝ)
  conv_lhs => rw [← Nat.mod_add_div n cond, hmod_S]
  calc ‖S (n % cond)‖
      ≤ ∑ k ∈ Finset.range (n % cond), ‖χ (k + 1 : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n % cond), (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ χ.norm_le_one _
    _ = ((n % cond : ℕ) : ℝ) := by simp
    _ ≤ (cond : ℝ) := by exact_mod_cast (Nat.mod_lt n (NeZero.pos cond)).le

/-- Interval character sum bound `‖∑_{k ∈ Icc A B} χ k‖ ≤ 2 * cond` for `χ ≠ 1` and `1 ≤ A`. -/
theorem norm_char_Icc_sum_le {cond : ℕ} [NeZero cond]
    {χ : DirichletCharacter ℂ cond} (hχ : χ ≠ 1) {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    ‖∑ k ∈ Finset.Icc A B, χ k‖ ≤ 2 * (cond : ℝ) := by
  by_cases hAB : A ≤ B
  · set S : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.range m, χ (k + 1 : ℕ)
    have hrange_split : ∀ m : ℕ, A - 1 ≤ m →
        S m = S (A - 1) + ∑ k ∈ Finset.Icc A m, χ k := fun m hm ↦ by
      refine Nat.le_induction ?_ ?_ m hm
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
      · intro r _ ih
        have hIcc_succ : Finset.Icc A (r + 1) = insert (r + 1) (Finset.Icc A r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot_mem : r + 1 ∉ Finset.Icc A r := by simp only [Finset.mem_Icc]; omega
        dsimp only [S] at ih ⊢
        rw [Finset.sum_range_succ, ih, hIcc_succ, Finset.sum_insert hnot_mem]
        ring
    rw [show (∑ k ∈ Finset.Icc A B, χ k) = S B - S (A - 1) by
      rw [hrange_split B (by omega)]; ring]
    calc ‖S B - S (A - 1)‖
        ≤ ‖S B‖ + ‖S (A - 1)‖ := norm_sub_le _ _
      _ ≤ (cond : ℝ) + (cond : ℝ) :=
          add_le_add (norm_char_partial_sum_le hχ B) (norm_char_partial_sum_le hχ (A - 1))
      _ = 2 * (cond : ℝ) := by ring
  · rw [Finset.Icc_eq_empty hAB, Finset.sum_empty, norm_zero]
    positivity

private lemma norm_cpow_nat_succ_sub_le {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w)‖ ≤
      ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) := by
  set a : ℝ := ((n + 1 : ℕ) : ℝ)
  set b : ℝ := ((n + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; exact_mod_cast Nat.le_succ (n + 1)
  have hsub : b - a = 1 := by dsimp only [a, b]; push_cast; ring
  have hnw : -w ≠ 0 := neg_ne_zero.mpr fun h0 ↦ by simp [h0] at hw
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-w)) ((-w) * (t : ℂ) ^ (-w - 1)) t :=
    fun t ht ↦ hasDerivAt_ofReal_cpow_const (ha_pos.trans_le ht.1).ne' hnw
  have hbound : ∀ t ∈ Set.Icc a b, ‖(-w) * (t : ℂ) ^ (-w - 1)‖ ≤ ‖w‖ * a ^ (-w.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := ha_pos.trans_le ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    simp only [sub_re, neg_re, one_re]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    rw [show -w.re - 1 = -(w.re + 1) by ring, Real.rpow_neg ht_pos.le, Real.rpow_neg ha_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos _)
      (Real.rpow_le_rpow ha_pos.le ht.1 (by linarith))
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun t ht ↦ (hderiv t ht).differentiableAt)
    (fun t ht ↦ (hderiv t ht).deriv.symm ▸ hbound t ht)
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a), hsub, mul_one, norm_sub_rev]
    at hmvt
  simpa [a, b] using hmvt

private lemma rpow_succ_neg_sub_one_le {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ (-σ - 1) ≤
      σ⁻¹ * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  set a : ℝ := (n : ℝ)
  set b : ℝ := ((n + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
  have hab : a ≤ b := by dsimp only [a, b]; exact_mod_cast Nat.le_succ n
  have hsub : b - a = 1 := by dsimp only [a, b]; push_cast; ring
  set g : ℝ → ℝ := fun t ↦ -(σ⁻¹ * t ^ (-σ))
  have hg_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt g (t ^ (-σ - 1)) t := fun t ht ↦ by
    have ht_pos : 0 < t := ha_pos.trans_le ht.1
    have hd := ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := -σ)).const_mul σ⁻¹).neg
    refine hd.congr_deriv ?_
    have hσ_ne : σ ≠ 0 := hσ.ne'
    field_simp [hσ_ne]
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc a b)) :=
    fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hg_ge : ∀ t ∈ interior (Set.Icc a b), b ^ (-σ - 1) ≤ deriv g t := fun t ht ↦ by
    have ht_mem : t ∈ Set.Icc a b := interior_subset ht
    have ht_pos : 0 < t := ha_pos.trans_le ht_mem.1
    rw [(hg_deriv t ht_mem).deriv, show -σ - 1 = -(σ + 1) by ring,
      Real.rpow_neg (ha_pos.trans_le hab).le, Real.rpow_neg ht_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _)
      (Real.rpow_le_rpow ht_pos.le ht_mem.2 (by linarith))
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b) hg_cont hg_diff hg_ge
    a (Set.left_mem_Icc.mpr hab) b (Set.right_mem_Icc.mpr hab) hab
  rw [hsub, mul_one] at hmvt
  refine hmvt.trans_eq ?_
  dsimp only [g]
  ring

private lemma tsum_rpow_tail_le {σ : ℝ} (hσ : 0 < σ) {U : ℕ} (hU : 1 ≤ U) :
    Summable (fun m : ℕ ↦ ((U + m + 1 : ℕ) : ℝ) ^ (-σ - 1)) ∧
      (∑' m : ℕ, ((U + m + 1 : ℕ) : ℝ) ^ (-σ - 1)) ≤ σ⁻¹ * (U : ℝ) ^ (-σ) := by
  have hsum_base : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(σ + 1))) := by
    simp_rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum_shift : Summable (fun m : ℕ ↦ ((U + m + 1 : ℕ) : ℝ) ^ (-σ - 1)) := by
    refine ((summable_nat_add_iff (U + 1)).mpr hsum_base).congr fun m ↦ ?_
    rw [show m + (U + 1) = U + m + 1 by omega, show -(σ + 1) = -σ - 1 by ring]
  refine ⟨hsum_shift, Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_⟩
  have htele : (∑ m ∈ Finset.range N,
        σ⁻¹ * (((U + m : ℕ) : ℝ) ^ (-σ) - ((U + m + 1 : ℕ) : ℝ) ^ (-σ))) =
      σ⁻¹ * ((U : ℝ) ^ (-σ) - ((U + N : ℕ) : ℝ) ^ (-σ)) := by
    induction N with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, show U + (k + 1) = U + k + 1 by omega]
        ring
  have hstep : (∑ m ∈ Finset.range N, ((U + m + 1 : ℕ) : ℝ) ^ (-σ - 1)) ≤
      ∑ m ∈ Finset.range N,
        σ⁻¹ * (((U + m : ℕ) : ℝ) ^ (-σ) - ((U + m + 1 : ℕ) : ℝ) ^ (-σ)) :=
    Finset.sum_le_sum fun m _ ↦ rpow_succ_neg_sub_one_le hσ (by omega)
  have hpos_tail : 0 ≤ σ⁻¹ * ((U + N : ℕ) : ℝ) ^ (-σ) := by positivity
  linarith [hstep.trans_eq htele]

private lemma norm_LFunction_sub_partial_le {cond : ℕ} [NeZero cond]
    {χ : DirichletCharacter ℂ cond} (hχ : χ ≠ 1) {U : ℕ} (hU : 1 ≤ U)
    {w : ℂ} (hw : 1 / 4 < w.re) :
    ‖χ.LFunction w - ∑ k ∈ Finset.Icc 1 U, χ k * (k : ℂ) ^ (-w)‖ ≤
      (cond : ℝ) * (1 + ‖w‖ / w.re) * (U : ℝ) ^ (-w.re) := by
  set S : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.range m, χ (k + 1 : ℕ)
  have hS_le : ∀ m : ℕ, ‖S m‖ ≤ (cond : ℝ) := norm_char_partial_sum_le hχ
  set F : ℕ → ℂ → ℂ := fun n z ↦
    S (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z))
  have hs98 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) := by
    have hb : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(9 / 8 : ℝ))) := by
      simp_rw [Real.rpow_neg (Nat.cast_nonneg _)]
      exact Real.summable_nat_rpow_inv.mpr (by norm_num)
    exact (summable_nat_add_iff 1).mpr hb
  set R : ℝ := ‖w‖ + 3
  set Ω : Set ℂ := {z : ℂ | 1 / 8 < z.re} ∩ ball 0 R
  have hΩ_open : IsOpen Ω := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  have hΩ_pre : IsPreconnected Ω :=
    ((convex_halfSpace_re_gt (1 / 8)).inter (convex_ball 0 R)).isPreconnected
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) Ω := fun n ↦ by
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    have hd1 : Differentiable ℂ (fun z : ℂ ↦ ((n + 1 : ℕ) : ℂ) ^ (-z)) :=
      fun _ ↦ differentiableAt_id.neg.const_cpow (.inl hn1)
    have hd2 : Differentiable ℂ (fun z : ℂ ↦ ((n + 2 : ℕ) : ℂ) ^ (-z)) :=
      fun _ ↦ differentiableAt_id.neg.const_cpow (.inl hn2)
    exact ((hd1.sub hd2).const_mul (S (n + 1))).differentiableOn
  have hF_le_Ω : ∀ (n : ℕ) (z : ℂ), z ∈ Ω →
      ‖F n z‖ ≤ (cond : ℝ) * R * ((n + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) := fun n z hz ↦ by
    have hz1 : (1 : ℝ) / 8 < z.re := hz.1
    have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz.2).le
    dsimp only [F]
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (hS_le (n + 1))
      ((norm_cpow_nat_succ_sub_le (by linarith) n).trans ?_)
      (norm_nonneg _) (Nat.cast_nonneg cond)
    exact mul_le_mul hzR
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) (by linarith))
      (by positivity) (by linarith [norm_nonneg z])
  have hG_diff : DifferentiableOn ℂ (fun z ↦ ∑' n : ℕ, F n z) Ω :=
    Complex.differentiableOn_tsum_of_summable_norm (hs98.mul_left ((cond : ℝ) * R))
      hF_diff hΩ_open hF_le_Ω
  have htele : ∀ (N : ℕ) (z : ℂ),
      ∑ k ∈ Finset.range N, χ (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-z) =
        (∑ k ∈ Finset.range N, F k z) + S N * ((N + 1 : ℕ) : ℂ) ^ (-z) := fun N z ↦ by
    induction N with
    | zero => simp [S]
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        dsimp only [F]
        rw [show S (N + 1) = S N + χ (N + 1 : ℕ) from Finset.sum_range_succ _ N]
        ring
  have heq_gt_one : ∀ z : ℂ, 1 < z.re → χ.LFunction z = ∑' n : ℕ, F n z := fun z hz ↦ by
    rw [χ.LFunction_eq_LSeries hz]
    have hF_sum : Summable (fun n : ℕ ↦ F n z) := by
      refine Summable.of_norm_bounded (hs98.mul_left ((cond : ℝ) * ‖z‖)) fun n ↦ ?_
      dsimp only [F]
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hS_le (n + 1))
        ((norm_cpow_nat_succ_sub_le (by linarith) n).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) (by linarith))
            (norm_nonneg z)))
        (norm_nonneg _) (Nat.cast_nonneg cond)
    have hrem_zero : Tendsto (fun N : ℕ ↦ S N * ((N + 1 : ℕ) : ℂ) ^ (-z)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N : ℕ ↦ (cond : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-z.re))
        (fun N ↦ ?_) ?_
      · rw [norm_mul, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.succ_pos N), neg_re]
        exact mul_le_mul_of_nonneg_right (hS_le N) (by positivity)
      · rw [show (0 : ℝ) = (cond : ℝ) * 0 by ring]
        exact Tendsto.const_mul (cond : ℝ) ((tendsto_rpow_neg_atTop (by linarith)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have h1 : HasSum (fun k : ℕ ↦ LSeries.term (χ ·) z (k + 1))
        (LSeries (χ ·) z - ∑ i ∈ Finset.range 1, LSeries.term (χ ·) z i) :=
      (hasSum_nat_add_iff' 1).mpr (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz).hasSum
    rw [Finset.sum_range_one, LSeries.term_zero, sub_zero] at h1
    have hterm : ∀ k : ℕ, LSeries.term (χ ·) z (k + 1) =
        χ (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-z) := fun k ↦ by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), Complex.cpow_neg, div_eq_mul_inv]
    have hlhs := (h1.congr_fun fun k ↦ (hterm k).symm).tendsto_sum_nat
    have hrhs : Tendsto (fun N ↦ (∑ k ∈ Finset.range N, F k z) + S N * ((N + 1 : ℕ) : ℂ) ^ (-z))
        atTop (𝓝 (∑' k : ℕ, F k z)) := by simpa using hF_sum.hasSum.tendsto_sum_nat.add hrem_zero
    exact tendsto_nhds_unique hlhs (hrhs.congr fun N ↦ (htele N z).symm)
  have h2Ω : (2 : ℂ) ∈ Ω := ⟨by norm_num, mem_ball_zero_iff.mpr (by
    dsimp only [R]
    linarith [norm_nonneg w, show ‖(2 : ℂ)‖ = 2 by norm_num])⟩
  have hwΩ : w ∈ Ω := ⟨show (1 : ℝ) / 8 < w.re by linarith, mem_ball_zero_iff.mpr (by
    dsimp only [R]; linarith)⟩
  have heq_w : χ.LFunction w = ∑' n : ℕ, F n w :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((χ.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hΩ_open)
      (hG_diff.analyticOnNhd hΩ_open) hΩ_pre h2Ω
      (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (2 : ℂ) ∈ {b : ℂ | (1 : ℝ) < b.re} by simp)] with z hz
        exact heq_gt_one z hz) hwΩ
  have hIcc_eq : ∑ k ∈ Finset.Icc 1 U, χ k * (k : ℂ) ^ (-w) =
      ∑ k ∈ Finset.range U, χ (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-w) :=
    Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by have h := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h₁ := (Finset.mem_Icc.mp hk₁).1
        have h₂ := (Finset.mem_Icc.mp hk₂).1
        omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩, by omega⟩)
      (fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1])
  have hF_sum_w : Summable (fun n : ℕ ↦ F n w) :=
    Summable.of_norm_bounded (hs98.mul_left ((cond : ℝ) * R)) fun n ↦ hF_le_Ω n w hwΩ
  rw [show χ.LFunction w - ∑ k ∈ Finset.Icc 1 U, χ k * (k : ℂ) ^ (-w) =
      (∑' m : ℕ, F (m + U) w) - S U * ((U + 1 : ℕ) : ℂ) ^ (-w) by
    rw [heq_w, hIcc_eq, htele U w, (hF_sum_w.sum_add_tsum_nat_add U).symm]
    ring]
  have hw_pos : 0 < w.re := by linarith
  obtain ⟨hsum_tail, htail_le⟩ := tsum_rpow_tail_le hw_pos hU
  have hFU_le : ∀ m : ℕ, ‖F (m + U) w‖ ≤
      ((cond : ℝ) * ‖w‖) * ((U + m + 1 : ℕ) : ℝ) ^ (-w.re - 1) := fun m ↦ by
    dsimp only [F]
    rw [norm_mul, show m + U + 1 = U + m + 1 by omega, show m + U + 2 = U + m + 1 + 1 by omega]
    exact (mul_le_mul (hS_le (U + m + 1)) (norm_cpow_nat_succ_sub_le hw_pos (U + m))
      (norm_nonneg _) (Nat.cast_nonneg cond)).trans_eq (by ring)
  have hdom := hsum_tail.mul_left ((cond : ℝ) * ‖w‖)
  have hnorm_tsum : ‖∑' m : ℕ, F (m + U) w‖ ≤
      (cond : ℝ) * (‖w‖ / w.re) * (U : ℝ) ^ (-w.re) := by
    have hc1 := norm_tsum_le_tsum_norm (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hFU_le)
    have hc2 := (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hFU_le).tsum_le_tsum hFU_le hdom
    have hc3 := mul_le_mul_of_nonneg_left htail_le (by positivity : 0 ≤ (cond : ℝ) * ‖w‖)
    rw [tsum_mul_left] at hc2
    have hrew : ((cond : ℝ) * ‖w‖) * (w.re⁻¹ * (U : ℝ) ^ (-w.re)) =
        (cond : ℝ) * (‖w‖ / w.re) * (U : ℝ) ^ (-w.re) := by
      rw [div_eq_mul_inv]; ring
    linarith
  have hnorm_SU : ‖S U * ((U + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ (cond : ℝ) * (U : ℝ) ^ (-w.re) := by
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.succ_pos U), neg_re]
    refine mul_le_mul (hS_le U) ?_ (by positivity) (Nat.cast_nonneg cond)
    have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hU_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hU_pos _)
      (Real.rpow_le_rpow hU_pos.le (by exact_mod_cast Nat.le_succ U) hw_pos.le)
  calc ‖(∑' m : ℕ, F (m + U) w) - S U * ((U + 1 : ℕ) : ℂ) ^ (-w)‖
      ≤ ‖∑' m : ℕ, F (m + U) w‖ + ‖S U * ((U + 1 : ℕ) : ℂ) ^ (-w)‖ := norm_sub_le _ _
    _ ≤ (cond : ℝ) * (‖w‖ / w.re) * (U : ℝ) ^ (-w.re) + (cond : ℝ) * (U : ℝ) ^ (-w.re) :=
        add_le_add hnorm_tsum hnorm_SU
    _ = (cond : ℝ) * (1 + ‖w‖ / w.re) * (U : ℝ) ^ (-w.re) := by ring

/-- Unconditional `s = 1` partial-sum truncation `‖L(1, χ) - ∑_{k=1}^U χ(k)/k‖ ≤ 2 * cond / U`. -/
theorem norm_LFunction_one_sub_partial_le {cond : ℕ} [NeZero cond]
    {χ : DirichletCharacter ℂ cond} (hχ : χ ≠ 1) {U : ℕ} (hU : 1 ≤ U) :
    ‖χ.LFunction 1 - ∑ k ∈ Finset.Icc 1 U, χ k / (k : ℂ)‖ ≤
      2 * (cond : ℝ) / (U : ℝ) := by
  have h1 := norm_LFunction_sub_partial_le hχ hU (w := 1) (by norm_num)
  have hsum_eq : (∑ k ∈ Finset.Icc 1 U, χ k * (k : ℂ) ^ (-(1 : ℂ))) =
      ∑ k ∈ Finset.Icc 1 U, χ k / (k : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.cpow_neg_one, div_eq_mul_inv]
  rw [hsum_eq, Complex.one_re, norm_one, div_one, Real.rpow_neg_one] at h1
  exact h1.trans_eq (by ring)

/-- Cauchy-circle `s = 1` derivative truncation
`‖L'(1, χ) + ∑_{k=1}^U χ(k) log k / k‖ ≤ 16 * cond * (1 + log U) / U` for `χ ≠ 1`. -/
theorem norm_deriv_LFunction_one_add_partial_le {cond : ℕ} [NeZero cond]
    {χ : DirichletCharacter ℂ cond} (hχ : χ ≠ 1) {U : ℕ} (hU : 1 ≤ U) :
    ‖deriv χ.LFunction 1 +
        ∑ k ∈ Finset.Icc 1 U, χ k * (Real.log (k : ℝ) : ℂ) / (k : ℂ)‖ ≤
      16 * (cond : ℝ) * (1 + Real.log (U : ℝ)) / (U : ℝ) := by
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hU)
  set r : ℝ := (2 * (1 + Real.log (U : ℝ)))⁻¹
  have hr_pos : 0 < r := by positivity
  have hr_le_half : r ≤ 1 / 2 := by
    dsimp only [r]; rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  set R_fn : ℂ → ℂ := fun w ↦ χ.LFunction w - ∑ k ∈ Finset.Icc 1 U, χ k * (k : ℂ) ^ (-w)
  have hterm_diff : ∀ k ∈ Finset.Icc 1 U,
      HasDerivAt (fun w : ℂ ↦ χ k * (k : ℂ) ^ (-w))
        (-(χ k * (Real.log (k : ℝ) : ℂ) / (k : ℂ))) 1 := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by linarith [(Finset.mem_Icc.mp hk).1])
    have hkne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hk).1])
    have hd := (((hasDerivAt_id' (1 : ℂ)).neg).const_cpow (Or.inl hkne)).const_mul (χ k)
    refine hd.congr_deriv ?_
    have hlog_eq : Complex.log (k : ℂ) = (Real.log (k : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hk_pos.le]
    rw [Pi.neg_apply, hlog_eq, Complex.cpow_neg_one, div_eq_mul_inv]
    ring
  have hsum_deriv : HasDerivAt (fun w : ℂ ↦ ∑ k ∈ Finset.Icc 1 U, χ k * (k : ℂ) ^ (-w))
      (∑ k ∈ Finset.Icc 1 U, -(χ k * (Real.log (k : ℝ) : ℂ) / (k : ℂ))) 1 :=
    HasDerivAt.fun_sum hterm_diff
  have hR_deriv : deriv R_fn 1 =
      deriv χ.LFunction 1 +
        ∑ k ∈ Finset.Icc 1 U, χ k * (Real.log (k : ℝ) : ℂ) / (k : ℂ) := by
    have hdL : HasDerivAt χ.LFunction (deriv χ.LFunction 1) 1 :=
      (χ.differentiable_LFunction hχ 1).hasDerivAt
    have hdR : HasDerivAt R_fn
        (deriv χ.LFunction 1 -
          ∑ k ∈ Finset.Icc 1 U, -(χ k * (Real.log (k : ℝ) : ℂ) / (k : ℂ))) 1 :=
      hdL.sub hsum_deriv
    rw [hdR.deriv, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hR_entire : Differentiable ℂ R_fn := by
    refine (χ.differentiable_LFunction hχ).sub ?_
    refine Differentiable.fun_sum fun k hk ↦ ?_
    have hkne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hk).1])
    exact fun _ ↦ (differentiableAt_id.neg.const_cpow (.inl hkne)).const_mul (χ k)
  have hsphere : ∀ z ∈ sphere (1 : ℂ) r, ‖R_fn z‖ ≤ 8 * (cond : ℝ) / (U : ℝ) := fun z hz ↦ by
    have hdist : ‖z - 1‖ = r := mem_sphere_iff_norm.mp hz
    have hre_sub : |z.re - 1| ≤ r := by
      have h1 := Complex.abs_re_le_norm (z - 1)
      rwa [Complex.sub_re, Complex.one_re, hdist] at h1
    have hz_re_ge : 1 - r ≤ z.re := by linarith [(abs_le.mp hre_sub).1]
    have hz_re_half : 1 / 2 ≤ z.re := by linarith
    have hz_norm_le : ‖z‖ ≤ 3 / 2 := by
      have htri : ‖z‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - 1) (1 : ℂ)
      rw [hdist, norm_one] at htri
      linarith
    have hbd := norm_LFunction_sub_partial_le hχ hU (w := z) (by linarith [hz_re_half])
    have hquot : 1 + ‖z‖ / z.re ≤ 4 := by
      have hdiv : ‖z‖ / z.re ≤ 3 :=
        (div_le_iff₀ (by linarith [hz_re_half])).mpr (by linarith [hz_re_half, hz_norm_le])
      linarith
    have hrpow_le : (U : ℝ) ^ (-z.re) ≤ 2 / (U : ℝ) := by
      rw [Real.rpow_def_of_pos hU_pos]
      have hexp_arg : Real.log (U : ℝ) * (-z.re) ≤ Real.log (U : ℝ) * (-1) + 1 / 2 := by
        have hmul : Real.log (U : ℝ) * (-z.re) ≤ Real.log (U : ℝ) * (-(1 - r)) :=
          mul_le_mul_of_nonneg_left (by linarith) hlogU_nn
        have hr_log : Real.log (U : ℝ) * r ≤ 1 / 2 := by
          dsimp only [r]
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          linarith
        linarith
      calc Real.exp (Real.log (U : ℝ) * (-z.re))
          ≤ Real.exp (Real.log (U : ℝ) * (-1) + 1 / 2) := Real.exp_le_exp.mpr hexp_arg
        _ = (U : ℝ)⁻¹ * Real.exp (1 / 2) := by
            rw [Real.exp_add, mul_neg_one, Real.exp_neg, Real.exp_log hU_pos]
        _ ≤ (U : ℝ)⁻¹ * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hexp := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 2) (by norm_num) (by norm_num)
            have hhi := (abs_le.mp hexp).2
            rw [Finset.sum_range_succ, Finset.sum_range_one] at hhi
            norm_num at hhi
            linarith
        _ = 2 / (U : ℝ) := by ring
    calc ‖R_fn z‖
        ≤ (cond : ℝ) * (1 + ‖z‖ / z.re) * (U : ℝ) ^ (-z.re) := hbd
      _ ≤ (cond : ℝ) * 4 * (2 / (U : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hquot (Nat.cast_nonneg cond)) hrpow_le
            (by positivity) (by positivity)
      _ = 8 * (cond : ℝ) / (U : ℝ) := by ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos
    hR_entire.differentiableOn.diffContOnCl hsphere
  rw [hR_deriv] at hcauchy
  refine hcauchy.trans_eq ?_
  dsimp only [r]
  rw [div_inv_eq_mul]
  ring

/-! ### 2. Combinatorial Dirichlet Hyperbola Identity and `normRepCount` Asymptotics -/

/-- Combinatorial Dirichlet hyperbola identity splitting `∑_{n=1}^M ∑_{d ∣ n} g(d, n/d)` at `⌊√M⌋`.
-/
theorem sum_Icc_divisors_hyperbola_eq {α : Type*} [AddCommGroup α]
    (M : ℕ) (g : ℕ → ℕ → α) :
    (∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, g d (n / d)) =
      (∑ a ∈ Finset.Icc 1 (Nat.sqrt M), ∑ b ∈ Finset.Icc 1 (M / a), g a b) +
      (∑ b ∈ Finset.Icc 1 (Nat.sqrt M),
        ∑ a ∈ Finset.Icc (Nat.sqrt M + 1) (M / b), g a b) := by
  set U : ℕ := Nat.sqrt M
  set H : Finset (ℕ × ℕ) := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ p.1 * p.2 ≤ M)
  have h1 : (∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, g d (n / d)) = ∑ p ∈ H, g p.1 p.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun (x : (_ : ℕ) × ℕ) _ ↦ (x.2, x.1 / x.2)) (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
      obtain ⟨⟨hn1, hnM⟩, ⟨hdn, _⟩⟩ := hx
      have hd_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hdn
      have hq_pos : 0 < x.1 / x.2 := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hmul; omega
      simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hab_le : x.2 * (x.1 / x.2) ≤ M := hmul.symm ▸ hnM
      exact ⟨⟨⟨hd_pos, le_trans (Nat.le_of_dvd (by omega) hdn) hnM⟩,
        ⟨hq_pos, le_trans (Nat.div_le_self _ _) hnM⟩⟩, hab_le⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx₁ hx₂
      have hd_eq : x₁.2 = x₂.2 := (Prod.mk.inj heq).1
      have hq_eq : x₁.1 / x₁.2 = x₂.1 / x₂.2 := (Prod.mk.inj heq).2
      have hn_eq : x₁.1 = x₂.1 := by
        rw [← Nat.mul_div_cancel' hx₁.2.1, ← Nat.mul_div_cancel' hx₂.2.1, hq_eq, hd_eq]
      exact Sigma.ext hn_eq (heq_of_eq hd_eq)
    · simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      obtain ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, habM⟩ := hp
      refine ⟨⟨p.1 * p.2, p.1⟩, ?_, Prod.ext rfl (Nat.mul_div_right p.2 ha1)⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨Nat.mul_pos ha1 hb1, habM⟩, ⟨⟨p.2, rfl⟩, mul_ne_zero (by omega) (by omega)⟩⟩
  rw [h1, ← Finset.sum_filter_add_sum_filter_not H (fun p ↦ p.1 ≤ U)]
  congr 1
  · rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ (⟨p.1, p.2⟩ : (_ : ℕ) × ℕ)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
      (fun y hy ↦ ⟨(y.1, y.2), ?_, rfl⟩) (fun _ _ ↦ rfl)
    · simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma]
        at hp ⊢
      exact ⟨⟨hp.1.1.1.1, hp.2⟩, ⟨hp.1.1.2.1, (Nat.le_div_iff_mul_le hp.1.1.1.1).mpr
        (mul_comm p.2 p.1 ▸ hp.1.2)⟩⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, H, Finset.mem_filter, Finset.mem_product]
        at hy ⊢
      exact ⟨⟨⟨⟨hy.1.1, le_trans hy.1.2 (Nat.sqrt_le_self M)⟩,
        ⟨hy.2.1, le_trans hy.2.2 (Nat.div_le_self M y.1)⟩⟩,
        mul_comm y.1 y.2 ▸ (Nat.le_div_iff_mul_le hy.1.1).mp hy.2.2⟩, hy.1.2⟩
  · rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1⟩ : (_ : ℕ) × ℕ)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2) (congrArg Sigma.fst h))
      (fun y hy ↦ ⟨(y.2, y.1), ?_, rfl⟩) (fun _ _ ↦ rfl)
    · simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma]
        at hp ⊢
      have ha_gt : U + 1 ≤ p.1 := by omega
      have hb_le_U : p.2 ≤ U := by
        by_contra hb_gt
        have hlt : M < (U + 1) * (U + 1) := Nat.lt_succ_sqrt M
        have hmul : (U + 1) * (U + 1) ≤ p.1 * p.2 := Nat.mul_le_mul ha_gt (by omega)
        omega
      exact ⟨⟨hp.1.1.2.1, hb_le_U⟩, ⟨ha_gt, (Nat.le_div_iff_mul_le hp.1.1.2.1).mpr hp.1.2⟩⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, H, Finset.mem_filter, Finset.mem_product]
        at hy ⊢
      exact ⟨⟨⟨⟨by omega, le_trans hy.2.2 (Nat.div_le_self M y.1)⟩,
        ⟨hy.1.1, le_trans hy.1.2 (Nat.sqrt_le_self M)⟩⟩,
        (Nat.le_div_iff_mul_le hy.1.1).mp hy.2.2⟩, by omega⟩

/-- Elementary integer square-root sandwich `1 ≤ ⌊√M⌋ ≤ √M` and `M / ⌊√M⌋ ≤ 2 √M` for `1 ≤ M`. -/
theorem nat_sqrt_div_bounds {M : ℕ} (hM : 1 ≤ M) :
    1 ≤ Nat.sqrt M ∧
      (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) ∧
      (M : ℝ) / (Nat.sqrt M : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  set U : ℕ := Nat.sqrt M
  have hU1 : 1 ≤ U := Nat.sqrt_pos.mpr (by omega)
  have hU_le : (U : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg U) (Nat.cast_nonneg M), sq]
    exact_mod_cast Nat.sqrt_le M
  have hsqrt_lt : Real.sqrt (M : ℝ) ≤ (U : ℝ) + 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hcast : (M : ℝ) ≤ (((U + 1) * (U + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_succ_sqrt M).le
    push_cast at hcast
    linarith
  have hU1_r : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr hU1
  have hsqrt_le_twoU : Real.sqrt (M : ℝ) ≤ 2 * (U : ℝ) := by linarith
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hU1, hU_le, (div_le_iff₀ hU_pos).mpr ?_⟩
  calc (M : ℝ) = Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg M)).symm
    _ ≤ Real.sqrt (M : ℝ) * (2 * (U : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le_twoU (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (M : ℝ) * (U : ℝ) := by ring

/-- **Unconditional Dirichlet Hyperbola Asymptotic for `normRepCount`**: for every fundamental
negative discriminant `-D` and every `M : ℕ`,
`|∑_{n=1}^M normRepCount D hD n - M * Re L(1, χ_{-D})| ≤ 7 * D * √M`. -/
theorem normRepCount_sum_hyperbola_bound
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (M : ℕ) :
    let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    |(∑ n ∈ Finset.Icc 1 M, normRepCount D hD n) -
        (M : ℝ) * ((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re| ≤
      7 * (D : ℝ) * Real.sqrt (M : ℝ) := by
  intro _inst
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
  have hχ := _root_.UnitaryShimura.quadChar_ne_one D hD
  obtain ⟨hU1, hU_le, hMU_le⟩ := nat_sqrt_div_bounds hM
  set U : ℕ := Nat.sqrt M
  have hcond_ge1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr (NeZero.pos D)
  set χ := _root_.UnitaryShimura.quadChar D hD
  have hre : (∑ n ∈ Finset.Icc 1 M, normRepCount D hD n) -
      (M : ℝ) * (χ.LFunction 1).re =
      ((∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, χ (d : ZMod D)) -
        (M : ℂ) * χ.LFunction 1).re := by
    rw [Complex.sub_re, Complex.re_sum, ← Complex.ofReal_natCast, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [normRepCount_def, Complex.re_sum]
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [sum_Icc_divisors_hyperbola_eq M (fun a _ ↦ χ (a : ZMod D))]
  set S₁ : ℂ := ∑ a ∈ Finset.Icc 1 U, ∑ _b ∈ Finset.Icc 1 (M / a), χ (a : ZMod D)
  set S₂ : ℂ := ∑ b ∈ Finset.Icc 1 U, ∑ a ∈ Finset.Icc (U + 1) (M / b), χ (a : ZMod D)
  set P : ℂ := ∑ a ∈ Finset.Icc 1 U, χ (a : ZMod D) / (a : ℂ)
  have hS₂_le : ‖S₂‖ ≤ 2 * (D : ℝ) * Real.sqrt (M : ℝ) := by
    calc ‖S₂‖
        ≤ ∑ b ∈ Finset.Icc 1 U, ‖∑ a ∈ Finset.Icc (U + 1) (M / b), χ (a : ZMod D)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _b ∈ Finset.Icc 1 U, 2 * (D : ℝ) :=
          Finset.sum_le_sum fun b _ ↦ norm_char_Icc_sum_le hχ (by omega) (M / b)
      _ = (U : ℝ) * (2 * (D : ℝ)) := by simp [Nat.card_Icc, show U + 1 - 1 = U by omega]
      _ ≤ Real.sqrt (M : ℝ) * (2 * (D : ℝ)) := mul_le_mul_of_nonneg_right hU_le (by positivity)
      _ = 2 * (D : ℝ) * Real.sqrt (M : ℝ) := by ring
  have hS₁_sub : ‖S₁ - (M : ℂ) * P‖ ≤ (D : ℝ) * Real.sqrt (M : ℝ) := by
    have hrew : S₁ - (M : ℂ) * P =
        ∑ a ∈ Finset.Icc 1 U, χ (a : ZMod D) * (((M / a : ℕ) : ℂ) - (M : ℂ) / (a : ℂ)) := by
      dsimp only [S₁, P]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_const, show (Finset.Icc 1 (M / a)).card = M / a by simp,
        nsmul_eq_mul, mul_comm ((M / a : ℕ) : ℂ)]
      ring
    rw [hrew]
    calc ‖∑ a ∈ Finset.Icc 1 U, χ (a : ZMod D) * (((M / a : ℕ) : ℂ) - (M : ℂ) / (a : ℂ))‖
        ≤ ∑ a ∈ Finset.Icc 1 U, ‖χ (a : ZMod D) * (((M / a : ℕ) : ℂ) - (M : ℂ) / (a : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _a ∈ Finset.Icc 1 U, (1 : ℝ) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
          rw [norm_mul]
          have hfrac : ‖((M / a : ℕ) : ℂ) - (M : ℂ) / (a : ℂ)‖ ≤ 1 := by
            set δ : ℝ := ((M / a : ℕ) : ℝ) - (M : ℝ) / (a : ℝ)
            have hreal : ((M / a : ℕ) : ℂ) - (M : ℂ) / (a : ℂ) = (δ : ℂ) := by
              dsimp only [δ]; push_cast; ring
            rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_le]
            have hlo : ((M / a : ℕ) : ℝ) ≤ (M : ℝ) / (a : ℝ) :=
              (le_div_iff₀ ha_pos).mpr (by exact_mod_cast Nat.div_mul_le_self M a)
            have hhi : (M : ℝ) / (a : ℝ) ≤ ((M / a : ℕ) : ℝ) + 1 := by
              rw [div_le_iff₀ ha_pos]
              have hdiv_lt : M < a * (M / a + 1) := by
                rw [mul_add, mul_one]
                have hmod := Nat.div_add_mod M a
                have hlt := Nat.mod_lt M ha1
                omega
              have hcast : (M : ℝ) ≤ ((a * (M / a + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hdiv_lt.le
              push_cast at hcast
              linarith
            dsimp only [δ]
            exact ⟨by linarith, by linarith⟩
          exact (mul_le_mul (χ.norm_le_one _) hfrac (norm_nonneg _) zero_le_one).trans_eq
            (mul_one 1)
      _ = (U : ℝ) := by simp
      _ ≤ 1 * Real.sqrt (M : ℝ) := by linarith
      _ ≤ (D : ℝ) * Real.sqrt (M : ℝ) :=
          mul_le_mul_of_nonneg_right hcond_ge1 (Real.sqrt_nonneg _)
  have hMP_sub : ‖(M : ℂ) * P - (M : ℂ) * χ.LFunction 1‖ ≤
      4 * (D : ℝ) * Real.sqrt (M : ℝ) := by
    rw [← mul_sub, norm_mul, Complex.norm_natCast, norm_sub_rev]
    calc (M : ℝ) * ‖χ.LFunction 1 - P‖
        ≤ (M : ℝ) * (2 * (D : ℝ) / (U : ℝ)) :=
          mul_le_mul_of_nonneg_left (norm_LFunction_one_sub_partial_le hχ hU1) (Nat.cast_nonneg M)
      _ = 2 * (D : ℝ) * ((M : ℝ) / (U : ℝ)) := by ring
      _ ≤ 2 * (D : ℝ) * (2 * Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hMU_le (by positivity)
      _ = 4 * (D : ℝ) * Real.sqrt (M : ℝ) := by ring
  rw [show S₁ + S₂ - (M : ℂ) * χ.LFunction 1 =
      (S₁ - (M : ℂ) * P) + ((M : ℂ) * P - (M : ℂ) * χ.LFunction 1) + S₂ by ring]
  calc ‖(S₁ - (M : ℂ) * P) + ((M : ℂ) * P - (M : ℂ) * χ.LFunction 1) + S₂‖
      ≤ ‖S₁ - (M : ℂ) * P‖ + ‖(M : ℂ) * P - (M : ℂ) * χ.LFunction 1‖ + ‖S₂‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (D : ℝ) * Real.sqrt (M : ℝ) + 4 * (D : ℝ) * Real.sqrt (M : ℝ) +
          2 * (D : ℝ) * Real.sqrt (M : ℝ) :=
        add_le_add (add_le_add hS₁_sub hMP_sub) hS₂_le
    _ = 7 * (D : ℝ) * Real.sqrt (M : ℝ) := by ring

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.NormRepHyperbola
