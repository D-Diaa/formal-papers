/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.Uniform.Modulus

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Convex.Uniform.Rpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Zălinescu's Quantitative Uniform Convexity and Boas–Clarkson Inequalities

This module develops two complementary quantitative pillars of uniform convexity in Banach,
Hilbert, and Lebesgue–Bochner spaces:

1. **Zălinescu's norm-power characterization of uniform convexity** (`[Zălinescu 1983, Lemma 2]`):
   a real seminormed space `E` is uniformly convex if and only if for every `t > 1` there exists a
   continuous, strictly increasing function `g : [0, 2] → [0, +∞)` (with `g 0 = 0`, or equivalently
   without prescribing `g 0 = 0`) such that
   `‖(1 / 2 : ℝ) • (x + y)‖ ^ t + max ‖x‖ ‖y‖ ^ t * g (‖x - y‖ / max ‖x‖ ‖y‖) ≤
     (1 / 2) * ‖x‖ ^ t + (1 / 2) * ‖y‖ ^ t`
   for all `x, y : E`, together with uniform convexity of `q`-sums of seminorms and
   `WithLp p (E × F)`.
2. **Boas's two-exponent `(r, s)`-inequalities** (`[Boas 1940, Theorem 1]`): the predicate
   `Convex.SatisfiesBoasInequality r s J`, its exponent monotonicity, modulus-of-convexity lower
   bound, conjugate-exponent necessity, stability under finite `q`-sums (`0 < s ≤ q ≤ r`) and
   arbitrary measure-space direct integrals (`0 < s ≤ q ≤ r`, without `σ`-finiteness), and its
   proof for all real inner product spaces (`2 ≤ r`, `r' ≤ s`) and Hilbert-valued
   Lebesgue–Bochner spaces `Lp H p μ` (`r' ≤ p ≤ r`, `r' ≤ s`) via complex Riesz–Thorin
   interpolation on `Fin 2` and two-vector Gram–Schmidt orthogonalization under standard Lean
   axioms.

## Main declarations

* **Zălinescu characterization & `q`-sums**:
  `Convex.exists_strictMonoOn_rpow_ineq_of_uniformConvexSpace`,
  `Convex.uniformConvexSpace_of_strictMonoOn_sq_ineq`,
  `Convex.uniformConvexSpace_iff_exists_strictMonoOn_rpow_ineq`,
  `Convex.uniformConvexSpace_iff_exists_strictMonoOn_rpow_ineq_of_nonneg`,
  `Convex.apply_zero_eq_zero_of_rpow_ineq`,
  `Convex.apply_zero_eq_zero_of_rpow_ineq_nontrivial`,
  `Convex.uniformConvexSpace_of_rpow_eq_add_rpow`, `WithLp.uniformConvexSpace`.
* **Boas `(r, s)`-inequality & calculus**: `Convex.SatisfiesBoasInequality`,
  `Convex.satisfiesBoasInequality_def`, `Convex.satisfiesBoasInequality_iff`,
  `Convex.satisfiesBoasInequality_iff_holderConjugate`,
  `Convex.SatisfiesBoasInequality.comp_addMonoidHom`,
  `Convex.SatisfiesBoasInequality.const_mul`, `Convex.SatisfiesBoasInequality.mono_left`,
  `Convex.SatisfiesBoasInequality.mono_right`, `Convex.SatisfiesBoasInequality.mono`,
  `Convex.SatisfiesBoasInequality.le_modulusOfConvexity_norm`,
  `Convex.SatisfiesBoasInequality.uniformConvexSpace_of_norm`,
  `Convex.SatisfiesBoasInequality.one_div_add_one_div_le_one_of_norm`,
  `Convex.SatisfiesBoasInequality.holderConjugate_le_of_norm`.
* **`q`-sum & direct-integral stability**: `Convex.SatisfiesBoasInequality.rpow_add_rpow`,
  `Convex.satisfiesBoasInequality_rpow_integral`,
  `Convex.satisfiesBoasInequality_directIntegral`,
  `MeasureTheory.Lp.satisfiesBoasInequality_norm_of_norm`.
* **Boas's theorem on Hilbert and `L^p` spaces**: `Convex.satisfiesBoasInequality_real_norm`,
  `Convex.satisfiesBoasInequality_innerProductSpace_norm`,
  `MeasureTheory.Lp.satisfiesBoasInequality_norm`,
  `Convex.satisfiesBoasInequality_lp_ofReal_norm`,
  `Convex.satisfiesBoasInequality_lp_ofReal_norm_of_div`.
* **Witnesses & sharpness**: `Convex.satisfiesBoasInequality_two_two_euclidean_fin_two`,
  `Convex.zalinescu_sq_euclidean_fin_two_witness`,
  `Convex.satisfiesBoasInequality_four_two_lp_three_euclidean_fin_two`,
  `Convex.not_satisfiesBoasInequality_pi_fin_two`,
  `Convex.not_satisfiesBoasInequality_two_two_pi_fin_two`,
  `Convex.not_uniformConvexSpace_pi_fin_two`,
  `Convex.not_satisfiesBoasInequality_real_of_lt_holderConjugate`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti
open scoped BigOperators ENNReal NNReal Topology

namespace Convex

/-! ### 1. Zălinescu's quantitative norm-power characterization of uniform convexity -/

section ZalinescuUniformConvexity

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_half_smul_add_eq (x y : E) : ‖(1 / 2 : ℝ) • (x + y)‖ = ‖x + y‖ / 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring

private lemma midpoint_rpow_le_avg_rpow {t : ℝ} (ht : 1 ≤ t) (x y : E) :
    ‖(1 / 2 : ℝ) • (x + y)‖ ^ t ≤ (1 / 2 : ℝ) * ‖x‖ ^ t + (1 / 2 : ℝ) * ‖y‖ ^ t := by
  have hle : ‖(1 / 2 : ℝ) • (x + y)‖ ≤ (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖y‖ := by
    rw [norm_half_smul_add_eq]; linarith [norm_add_le x y]
  refine (Real.rpow_le_rpow (norm_nonneg _) hle (by linarith)).trans ?_
  simpa [Fin.sum_univ_two] using Real.rpow_arith_mean_le_arith_mean_rpow
    (Finset.univ : Finset (Fin 2)) ![1 / 2, 1 / 2] ![‖x‖, ‖y‖] (by simp [Fin.forall_fin_two])
    (by norm_num [Fin.sum_univ_two]) (by simp [Fin.forall_fin_two]) ht

variable (E) in
private def rawDeficit (t u : ℝ) : ℝ :=
  sInf (insert 1 {d | ∃ x y : E, 0 < max ‖x‖ ‖y‖ ∧ u ≤ ‖x - y‖ / max ‖x‖ ‖y‖ ∧
    d = ((1 / 2 : ℝ) * ‖x‖ ^ t + (1 / 2 : ℝ) * ‖y‖ ^ t - ‖(1 / 2 : ℝ) • (x + y)‖ ^ t) /
      max ‖x‖ ‖y‖ ^ t})

private lemma rawDeficit_bddBelow {t : ℝ} (ht : 1 ≤ t) (u : ℝ) :
    BddBelow (insert (1 : ℝ) {d | ∃ x y : E, 0 < max ‖x‖ ‖y‖ ∧ u ≤ ‖x - y‖ / max ‖x‖ ‖y‖ ∧
      d = ((1 / 2 : ℝ) * ‖x‖ ^ t + (1 / 2 : ℝ) * ‖y‖ ^ t - ‖(1 / 2 : ℝ) • (x + y)‖ ^ t) /
        max ‖x‖ ‖y‖ ^ t}) := by
  refine ⟨0, ?_⟩
  rintro d (rfl | ⟨x, y, hM, -, rfl⟩)
  · exact zero_le_one
  · exact div_nonneg (sub_nonneg.2 (midpoint_rpow_le_avg_rpow ht x y)) (by positivity)

private lemma rawDeficit_nonneg {t : ℝ} (ht : 1 ≤ t) (u : ℝ) : 0 ≤ rawDeficit E t u := by
  refine le_csInf (insert_nonempty _ _) ?_
  rintro d (rfl | ⟨x, y, hM, -, rfl⟩)
  · exact zero_le_one
  · exact div_nonneg (sub_nonneg.2 (midpoint_rpow_le_avg_rpow ht x y)) (by positivity)

private lemma rawDeficit_le_one {t : ℝ} (ht : 1 ≤ t) (u : ℝ) : rawDeficit E t u ≤ 1 :=
  csInf_le (rawDeficit_bddBelow (E := E) ht u) (mem_insert _ _)

private lemma rawDeficit_mono {t : ℝ} (ht : 1 ≤ t) : Monotone (rawDeficit E t) := by
  intro u₁ u₂ hu
  refine csInf_le_csInf (rawDeficit_bddBelow (E := E) ht u₁) (insert_nonempty _ _) ?_
  rintro d (rfl | ⟨x, y, hM, hu₂, rfl⟩)
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨x, y, hM, hu.trans hu₂, rfl⟩

private lemma rawDeficit_le_ratio {t : ℝ} (ht : 1 ≤ t) {x y : E} (hM : 0 < max ‖x‖ ‖y‖) :
    rawDeficit E t (‖x - y‖ / max ‖x‖ ‖y‖) ≤
      ((1 / 2 : ℝ) * ‖x‖ ^ t + (1 / 2 : ℝ) * ‖y‖ ^ t - ‖(1 / 2 : ℝ) • (x + y)‖ ^ t) /
        max ‖x‖ ‖y‖ ^ t :=
  csInf_le (rawDeficit_bddBelow (E := E) ht _) (mem_insert_of_mem _ ⟨x, y, hM, le_rfl, rfl⟩)

private lemma rawDeficit_pos [UniformConvexSpace E] {t u : ℝ} (ht : 1 < t) (hu : 0 < u) :
    0 < rawDeficit E t u := by
  have ht0 : 0 < t := by linarith
  obtain ⟨δ, hδ, hUC⟩ :=
    exists_forall_norm_add_rpow_le (E := E) ht (half_pos (Real.rpow_pos_of_pos hu t))
  refine lt_of_lt_of_le (lt_min one_pos (half_pos hδ)) (le_csInf (insert_nonempty _ _) ?_)
  rintro d (rfl | ⟨x, y, hM, huxy, rfl⟩)
  · exact min_le_left _ _
  · refine (min_le_right _ _).trans ?_
    set M := max ‖x‖ ‖y‖
    have huM : u * M ≤ ‖x - y‖ := (le_div_iff₀ hM).1 huxy
    have hxt : ‖x‖ ^ t ≤ M ^ t := Real.rpow_le_rpow (norm_nonneg x) (le_max_left _ _) ht0.le
    have hyt : ‖y‖ ^ t ≤ M ^ t := Real.rpow_le_rpow (norm_nonneg y) (le_max_right _ _) ht0.le
    have hMt_le : M ^ t ≤ ‖x‖ ^ t + ‖y‖ ^ t := by
      rcases max_choice ‖x‖ ‖y‖ with h | h <;> dsimp only [M] <;> rw [h]
      · linarith [Real.rpow_nonneg (norm_nonneg y) t]
      · linarith [Real.rpow_nonneg (norm_nonneg x) t]
    have hsep : u ^ t / 2 * (‖x‖ ^ t + ‖y‖ ^ t) ≤ ‖x - y‖ ^ t :=
      calc u ^ t / 2 * (‖x‖ ^ t + ‖y‖ ^ t) ≤ u ^ t / 2 * (2 * M ^ t) := by gcongr; linarith
        _ = (u * M) ^ t := by rw [Real.mul_rpow hu.le hM.le]; ring
        _ ≤ ‖x - y‖ ^ t := Real.rpow_le_rpow (by positivity) huM ht0.le
    have hmid : ‖(1 / 2 : ℝ) • (x + y)‖ ^ t ≤
        (1 - δ) * ((1 / 2 : ℝ) * ‖x‖ ^ t + (1 / 2 : ℝ) * ‖y‖ ^ t) := by
      have h2t : 0 < (2 : ℝ) ^ t := by positivity
      have h2sub : (2 : ℝ) ^ (t - 1) / (2 : ℝ) ^ t = 1 / 2 := by
        rw [Real.rpow_sub_one two_ne_zero]; field_simp
      rw [norm_half_smul_add_eq, Real.div_rpow (norm_nonneg _) zero_le_two, div_le_iff₀ h2t]
      calc ‖x + y‖ ^ t ≤ (1 - δ) * 2 ^ (t - 1) * (‖x‖ ^ t + ‖y‖ ^ t) := hUC x y hsep
        _ = (1 - δ) * ((2 ^ (t - 1) / 2 ^ t) * (‖x‖ ^ t + ‖y‖ ^ t)) * 2 ^ t := by field_simp
        _ = (1 - δ) * ((1 / 2 : ℝ) * ‖x‖ ^ t + (1 / 2 : ℝ) * ‖y‖ ^ t) * 2 ^ t := by
            rw [h2sub]; ring
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hM t)]
    nlinarith

/-- **Forward direction of Zălinescu's Lemma 2** (`[Zălinescu 1983, Lemma 2]`): in any uniformly
convex real seminormed space `E`, for every `t > 1` there exists a continuous, monotone function
`g : ℝ → ℝ` that is strictly increasing on `[0, 2]`, vanishes at `0`, is nonnegative on `[0, ∞)`,
and satisfies Zălinescu's homogeneous `t`-power midpoint inequality for all `x, y : E`. -/
theorem exists_strictMonoOn_rpow_ineq_of_uniformConvexSpace [UniformConvexSpace E] {t : ℝ}
    (ht : 1 < t) :
    ∃ g : ℝ → ℝ,
      Continuous g ∧ Monotone g ∧ StrictMonoOn g (Set.Icc 0 2) ∧ g 0 = 0 ∧
      (∀ s : ℝ, 0 ≤ s → 0 ≤ g s) ∧
      ∀ x y : E,
        ‖(1 / 2 : ℝ) • (x + y)‖ ^ t + max ‖x‖ ‖y‖ ^ t * g (‖x - y‖ / max ‖x‖ ‖y‖) ≤
          (1 / 2 : ℝ) * ‖x‖ ^ t + (1 / 2 : ℝ) * ‖y‖ ^ t := by
  have ht1 : 1 ≤ t := ht.le
  have ht0 : 0 < t := by linarith
  let h : ℝ → ℝ := rawDeficit E t
  have hh_mono : Monotone h := rawDeficit_mono ht1
  have hh_int : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun _ _ ↦ hh_mono.intervalIntegrable
  let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, h u
  have hg0 : g 0 = 0 := by simp [g]
  have hg_cont : Continuous g := by
    refine Metric.continuous_iff.2 fun s₁ ε hε ↦ ⟨ε, hε, fun s₂ hs₂ ↦ ?_⟩
    have hdiff : g s₂ - g s₁ = (1 / 2 : ℝ) * ∫ u in s₁..s₂, h u := by
      dsimp only [g]
      linarith [intervalIntegral.integral_add_adjacent_intervals (hh_int 0 s₁) (hh_int s₁ s₂)]
    have hbd : |∫ u in s₁..s₂, h u| ≤ |s₂ - s₁| := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun u _ ↦ ?_).trans_eq
        (one_mul _)
      rw [Real.norm_of_nonneg (rawDeficit_nonneg (E := E) ht1 u)]
      exact rawDeficit_le_one (E := E) ht1 u
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_nonneg (by positivity)]
    rw [Real.dist_eq] at hs₂
    linarith [abs_nonneg (∫ u in s₁..s₂, h u)]
  have hg_mono : Monotone g := fun s₁ s₂ hs ↦ by
    have hnn : 0 ≤ ∫ u in s₁..s₂, h u :=
      intervalIntegral.integral_nonneg hs fun u _ ↦ rawDeficit_nonneg (E := E) ht1 u
    dsimp only [g]
    linarith [intervalIntegral.integral_add_adjacent_intervals (hh_int 0 s₁) (hh_int s₁ s₂)]
  have hg_strict : StrictMonoOn g (Set.Icc 0 2) := by
    intro s₁ hs₁ s₂ _ hslt
    let m := (s₁ + s₂) / 2
    have hm_pos : 0 < m := by dsimp only [m]; linarith [hs₁.1]
    have hs₁m : s₁ ≤ m := by dsimp only [m]; linarith
    have hms₂ : m < s₂ := by dsimp only [m]; linarith
    have hadj₁ := intervalIntegral.integral_add_adjacent_intervals (hh_int 0 s₁) (hh_int s₁ s₂)
    have hadj₂ := intervalIntegral.integral_add_adjacent_intervals (hh_int s₁ m) (hh_int m s₂)
    have hleft : 0 ≤ ∫ u in s₁..m, h u :=
      intervalIntegral.integral_nonneg hs₁m fun u _ ↦ rawDeficit_nonneg (E := E) ht1 u
    have hright : (s₂ - m) * h m ≤ ∫ u in m..s₂, h u :=
      calc (s₂ - m) * h m = ∫ _ in m..s₂, h m := by simp [smul_eq_mul]
        _ ≤ ∫ u in m..s₂, h u :=
          intervalIntegral.integral_mono_on hms₂.le intervalIntegrable_const (hh_int m s₂)
            fun u hu ↦ hh_mono hu.1
    have hpos : 0 < (s₂ - m) * h m :=
      mul_pos (sub_pos.2 hms₂) (rawDeficit_pos (E := E) ht hm_pos)
    dsimp only [g]
    linarith
  refine ⟨g, hg_cont, hg_mono, hg_strict, hg0, fun s hs ↦ hg0 ▸ hg_mono hs, fun x y ↦ ?_⟩
  set M := max ‖x‖ ‖y‖
  have hM_nn : 0 ≤ M := le_max_of_le_left (norm_nonneg x)
  rcases hM_nn.eq_or_lt with hM0 | hM
  · have hx0 : ‖x‖ = 0 := le_antisymm ((le_max_left ‖x‖ ‖y‖).trans_eq hM0.symm) (norm_nonneg x)
    have hy0 : ‖y‖ = 0 := le_antisymm ((le_max_right ‖x‖ ‖y‖).trans_eq hM0.symm) (norm_nonneg y)
    have hmid0 : ‖(1 / 2 : ℝ) • (x + y)‖ = 0 :=
      le_antisymm ((norm_half_smul_add_eq x y).trans_le (by linarith [norm_add_le x y]))
        (norm_nonneg _)
    rw [← hM0, hx0, hy0, hmid0, Real.zero_rpow ht0.ne']; simp
  · set s := ‖x - y‖ / M
    have hs_mem : s ∈ Set.Icc 0 2 := ⟨div_nonneg (norm_nonneg _) hM.le, (div_le_iff₀ hM).2
      (by linarith [norm_sub_le x y, le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖])⟩
    have hgs_le : g s ≤ h s := by
      have hint_le : ∫ u in (0 : ℝ)..s, h u ≤ s * h s :=
        calc ∫ u in (0 : ℝ)..s, h u ≤ ∫ _ in (0 : ℝ)..s, h s :=
              intervalIntegral.integral_mono_on hs_mem.1 (hh_int 0 s) intervalIntegrable_const
                fun u hu ↦ hh_mono hu.2
          _ = s * h s := by simp [smul_eq_mul]
      dsimp only [g]
      nlinarith [hs_mem.2, rawDeficit_nonneg (E := E) ht1 s]
    have hM_pos : 0 < M ^ t := Real.rpow_pos_of_pos hM t
    have hdef := (le_div_iff₀ hM_pos).1 (rawDeficit_le_ratio ht1 hM)
    nlinarith [mul_le_mul_of_nonneg_left hgs_le hM_pos.le]

/-- **Converse of Zălinescu's Lemma 2 at `t = 2`**: if a function `g : ℝ → ℝ` is strictly
increasing on `[0, 2]` with `0 ≤ g 0` and satisfies Zălinescu's quadratic midpoint inequality on
`E`, then `E` is uniformly convex. -/
theorem uniformConvexSpace_of_strictMonoOn_sq_ineq {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Icc 0 2)) (hg0 : 0 ≤ g 0)
    (hineq : ∀ x y : E,
      ‖(1 / 2 : ℝ) • (x + y)‖ ^ (2 : ℝ) + max ‖x‖ ‖y‖ ^ (2 : ℝ) * g (‖x - y‖ / max ‖x‖ ‖y‖) ≤
        (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℝ) + (1 / 2 : ℝ) * ‖y‖ ^ (2 : ℝ)) :
    UniformConvexSpace E := by
  refine ⟨fun ε hε ↦ ?_⟩
  by_cases hex : ∃ x₀ y₀ : E, ‖x₀‖ = 1 ∧ ‖y₀‖ = 1 ∧ ε ≤ ‖x₀ - y₀‖
  · obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := hex
    have hε_mem : ε ∈ Set.Icc 0 2 :=
      ⟨hε.le, hxy₀.trans ((norm_sub_le x₀ y₀).trans (by linarith))⟩
    have hgε_pos : 0 < g ε := hg0.trans_lt (hg_mono ⟨le_rfl, zero_le_two⟩ hε_mem hε)
    have hunit_bound : ∀ {x y : E}, ‖x‖ = 1 → ‖y‖ = 1 → ε ≤ ‖x - y‖ →
        (‖x + y‖ / 2) ^ 2 + g ε ≤ 1 := fun {x y} hx hy hxy ↦ by
      have hge := hg_mono.monotoneOn hε_mem
        ⟨hε.le.trans hxy, (norm_sub_le x y).trans (by linarith)⟩ hxy
      have h := hineq x y
      rw [hx, hy, max_self, div_one, Real.one_rpow, one_mul, norm_half_smul_add_eq,
        Real.rpow_two] at h
      linarith
    have hsqrt_lt : √(1 - g ε) < 1 :=
      calc √(1 - g ε) < √1 := Real.sqrt_lt_sqrt
            (by linarith [hunit_bound hx₀ hy₀ hxy₀, sq_nonneg (‖x₀ + y₀‖ / 2)]) (by linarith)
        _ = 1 := Real.sqrt_one
    refine ⟨2 * (1 - √(1 - g ε)), by linarith, fun x hx y hy hxy ↦ ?_⟩
    have hrt : ‖x + y‖ / 2 ≤ √(1 - g ε) := by
      simpa [Real.sqrt_sq (div_nonneg (norm_nonneg (x + y)) zero_le_two)] using
        Real.sqrt_le_sqrt (by linarith [hunit_bound hx hy hxy] : (‖x + y‖ / 2) ^ 2 ≤ 1 - g ε)
    linarith
  · exact ⟨1, one_pos, fun x hx y hy hxy ↦ (hex ⟨x, y, hx, hy, hxy⟩).elim⟩

/-- **Zălinescu's quantitative norm-power characterization of uniform convexity**
(`[Zălinescu 1983, Lemma 2]`): a real seminormed space `E` is uniformly convex if and only if for
every `t > 1` there exists a continuous, strictly increasing function `g : [0, 2] → [0, ∞)` with
`g 0 = 0` satisfying the homogeneous `t`-power midpoint inequality on `E`. -/
theorem uniformConvexSpace_iff_exists_strictMonoOn_rpow_ineq :
    UniformConvexSpace E ↔
      ∀ t : ℝ, 1 < t →
        ∃ g : ℝ → ℝ,
          ContinuousOn g (Set.Icc 0 2) ∧ StrictMonoOn g (Set.Icc 0 2) ∧ g 0 = 0 ∧
          (∀ s ∈ Set.Icc 0 2, 0 ≤ g s) ∧
          ∀ x y : E,
            ‖(1 / 2 : ℝ) • (x + y)‖ ^ t + max ‖x‖ ‖y‖ ^ t * g (‖x - y‖ / max ‖x‖ ‖y‖) ≤
              (1 / 2 : ℝ) * ‖x‖ ^ t + (1 / 2 : ℝ) * ‖y‖ ^ t := by
  refine ⟨fun _ t ht ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g, hcont, -, hstrict, hg0, hnn, hineq⟩ :=
      exists_strictMonoOn_rpow_ineq_of_uniformConvexSpace (E := E) ht
    exact ⟨g, hcont.continuousOn, hstrict, hg0, fun s hs ↦ hnn s hs.1, hineq⟩
  · obtain ⟨g, -, hstrict, hg0, -, hineq⟩ := h 2 one_lt_two
    exact uniformConvexSpace_of_strictMonoOn_sq_ineq hstrict hg0.symm.le hineq

/-- Variant of `Convex.uniformConvexSpace_iff_exists_strictMonoOn_rpow_ineq` omitting `g 0 = 0`
from the existential characterization. -/
theorem uniformConvexSpace_iff_exists_strictMonoOn_rpow_ineq_of_nonneg :
    UniformConvexSpace E ↔
      ∀ t : ℝ, 1 < t →
        ∃ g : ℝ → ℝ,
          ContinuousOn g (Set.Icc 0 2) ∧ StrictMonoOn g (Set.Icc 0 2) ∧
          (∀ s ∈ Set.Icc 0 2, 0 ≤ g s) ∧
          ∀ x y : E,
            ‖(1 / 2 : ℝ) • (x + y)‖ ^ t + max ‖x‖ ‖y‖ ^ t * g (‖x - y‖ / max ‖x‖ ‖y‖) ≤
              (1 / 2 : ℝ) * ‖x‖ ^ t + (1 / 2 : ℝ) * ‖y‖ ^ t := by
  refine ⟨fun hUC t ht ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g, hcont, hstrict, -, hnn, hineq⟩ :=
      (uniformConvexSpace_iff_exists_strictMonoOn_rpow_ineq (E := E)).1 hUC t ht
    exact ⟨g, hcont, hstrict, hnn, hineq⟩
  · obtain ⟨g, -, hstrict, hnn, hineq⟩ := h 2 one_lt_two
    exact uniformConvexSpace_of_strictMonoOn_sq_ineq hstrict (hnn 0 ⟨le_rfl, zero_le_two⟩) hineq

/-- Any function `g` with `0 ≤ g 0` satisfying Zălinescu's midpoint inequality on a space
containing an element of positive seminorm necessarily satisfies `g 0 = 0`. -/
theorem apply_zero_eq_zero_of_rpow_ineq {t : ℝ} {g : ℝ → ℝ} (hex : ∃ x : E, 0 < ‖x‖)
    (hg0 : 0 ≤ g 0)
    (hineq : ∀ x y : E,
      ‖(1 / 2 : ℝ) • (x + y)‖ ^ t + max ‖x‖ ‖y‖ ^ t * g (‖x - y‖ / max ‖x‖ ‖y‖) ≤
        (1 / 2 : ℝ) * ‖x‖ ^ t + (1 / 2 : ℝ) * ‖y‖ ^ t) :
    g 0 = 0 := by
  obtain ⟨x, hx⟩ := hex
  have hxx : (1 / 2 : ℝ) • (x + x) = x := by rw [← two_smul ℝ x, smul_smul]; norm_num
  have h := hineq x x
  rw [hxx, max_self, sub_self, norm_zero, zero_div] at h
  nlinarith [Real.rpow_pos_of_pos hx t]

/-- On a nontrivial real normed space, any function `g` with `0 ≤ g 0` satisfying Zălinescu's
midpoint inequality necessarily satisfies `g 0 = 0`. -/
theorem apply_zero_eq_zero_of_rpow_ineq_nontrivial {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] {t : ℝ} {g : ℝ → ℝ} (hg0 : 0 ≤ g 0)
    (hineq : ∀ x y : F,
      ‖(1 / 2 : ℝ) • (x + y)‖ ^ t + max ‖x‖ ‖y‖ ^ t * g (‖x - y‖ / max ‖x‖ ‖y‖) ≤
        (1 / 2 : ℝ) * ‖x‖ ^ t + (1 / 2 : ℝ) * ‖y‖ ^ t) :
    g 0 = 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  exact apply_zero_eq_zero_of_rpow_ineq ⟨x, norm_pos_iff.2 hx⟩ hg0 hineq

end ZalinescuUniformConvexity

/-! ### 2. Uniform convexity of `q`-sums of seminorms and `WithLp` products -/

section QSumUniformConvexity

private lemma zalinescu_sep_deficit {q a b d ε₁ : ℝ} {g : ℝ → ℝ} (hq0 : 0 < q)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hd : 0 ≤ d) (hsub : d ≤ a + b)
    (hε₁ : 0 < ε₁) (hε₁2 : ε₁ ≤ 2) (hsep : ε₁ ^ q ≤ d ^ q)
    (hg_mono : StrictMonoOn g (Set.Icc 0 2)) (hg0 : 0 ≤ g 0) :
    (ε₁ / 2) ^ q * g ε₁ ≤ max a b ^ q * g (d / max a b) := by
  have hd_ge : ε₁ ≤ d := (Real.rpow_le_rpow_iff hε₁.le hd hq0).1 hsep
  set M := max a b
  have hM_lb : ε₁ / 2 ≤ M := by linarith [le_max_left a b, le_max_right a b]
  have hM_pos : 0 < M := (half_pos hε₁).trans_le hM_lb
  have hM_ub : M ≤ 1 := max_le ha1 hb1
  have hrat_lb : ε₁ ≤ d / M := (le_div_iff₀ hM_pos).2 (by nlinarith)
  have hrat_ub : d / M ≤ 2 :=
    (div_le_iff₀ hM_pos).2 (by linarith [le_max_left a b, le_max_right a b])
  have hg_pos : 0 < g ε₁ := hg0.trans_lt (hg_mono ⟨le_rfl, zero_le_two⟩ ⟨hε₁.le, hε₁2⟩ hε₁)
  exact mul_le_mul (Real.rpow_le_rpow (half_pos hε₁).le hM_lb hq0.le)
    (hg_mono.monotoneOn ⟨hε₁.le, hε₁2⟩ ⟨hε₁.le.trans hrat_lb, hrat_ub⟩ hrat_lb)
    hg_pos.le (by positivity)

/-- **Uniform convexity of `q`-sums of seminorms**: if `‖x‖ ^ q = ‖ι x‖ ^ q + J x ^ q` (`1 < q`),
where `ι : V →ₗ[ℝ] E` maps into a uniformly convex space `E` and `J : V → ℝ` is nonnegative,
satisfies `J (x - y) ≤ J x + J y`, and obeys Zălinescu's midpoint inequality at exponent `q`,
then `V` is uniformly convex. -/
theorem uniformConvexSpace_of_rpow_eq_add_rpow {V E : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
    {q : ℝ} (hq : 1 < q) (ι : V →ₗ[ℝ] E) {J : V → ℝ} (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hJ_sub : ∀ x y, J (x - y) ≤ J x + J y)
    (hnorm : ∀ x : V, ‖x‖ ^ q = ‖ι x‖ ^ q + J x ^ q)
    {g : ℝ → ℝ} (hg_mono : StrictMonoOn g (Set.Icc 0 2))
    (hg_nonneg : ∀ s ∈ Set.Icc 0 2, 0 ≤ g s)
    (hJ_ineq : ∀ x y : V,
      J ((1 / 2 : ℝ) • (x + y)) ^ q + max (J x) (J y) ^ q * g (J (x - y) / max (J x) (J y)) ≤
        (1 / 2 : ℝ) * J x ^ q + (1 / 2 : ℝ) * J y ^ q) :
    UniformConvexSpace V := by
  have hq0 : 0 < q := by linarith
  obtain ⟨gE, -, -, hgE_mono, hgE0, -, hgE_ineq⟩ :=
    exists_strictMonoOn_rpow_ineq_of_uniformConvexSpace (E := E) hq
  have hJ_mid : ∀ x y : V,
      J ((1 / 2 : ℝ) • (x + y)) ^ q ≤ (1 / 2 : ℝ) * J x ^ q + (1 / 2 : ℝ) * J y ^ q := fun x y ↦ by
    set M := max (J x) (J y)
    have hM_nn : 0 ≤ M := le_max_of_le_left (hJ_nonneg x)
    have hmem : J (x - y) / M ∈ Set.Icc 0 2 := by
      rcases hM_nn.eq_or_lt with hM0 | hM
      · rw [← hM0, div_zero]; exact ⟨le_rfl, zero_le_two⟩
      · refine ⟨div_nonneg (hJ_nonneg _) hM.le, (div_le_iff₀ hM).2 ?_⟩
        linarith [hJ_sub x y, le_max_left (J x) (J y), le_max_right (J x) (J y)]
    have hnn := mul_nonneg (Real.rpow_nonneg hM_nn q) (hg_nonneg _ hmem)
    linarith [hJ_ineq x y]
  refine ⟨fun ε hε ↦ ?_⟩
  by_cases hex : ∃ x₀ y₀ : V, ‖x₀‖ = 1 ∧ ‖y₀‖ = 1 ∧ ε ≤ ‖x₀ - y₀‖
  · obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := hex
    have hε2 : ε ≤ 2 := hxy₀.trans ((norm_sub_le x₀ y₀).trans (by linarith))
    set ε₁ := ε / (2 : ℝ) ^ (1 / q)
    have hε₁_pos : 0 < ε₁ := div_pos hε (by positivity)
    have hε₁2 : ε₁ ≤ 2 :=
      (div_le_self hε.le (Real.one_lt_rpow one_lt_two (by positivity)).le).trans hε2
    have hg0 : 0 ≤ g 0 := hg_nonneg 0 ⟨le_rfl, zero_le_two⟩
    have hgE_pos : 0 < gE ε₁ := hgE0 ▸ hgE_mono ⟨le_rfl, zero_le_two⟩ ⟨hε₁_pos.le, hε₁2⟩ hε₁_pos
    have hg_pos : 0 < g ε₁ :=
      hg0.trans_lt (hg_mono ⟨le_rfl, zero_le_two⟩ ⟨hε₁_pos.le, hε₁2⟩ hε₁_pos)
    set c := (ε₁ / 2) ^ q * min (gE ε₁) (g ε₁)
    have hc_pos : 0 < c :=
      mul_pos (Real.rpow_pos_of_pos (half_pos hε₁_pos) q) (lt_min hgE_pos hg_pos)
    have hle_one_of_sum : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ q + b ^ q = 1 → a ≤ 1 :=
      fun {a b} ha hb heq ↦ (Real.rpow_le_rpow_iff ha zero_le_one hq0).1
        (by rw [Real.one_rpow]; linarith [Real.rpow_nonneg hb q])
    have hunit : ∀ {x y : V}, ‖x‖ = 1 → ‖y‖ = 1 → ε ≤ ‖x - y‖ →
        ‖(1 / 2 : ℝ) • (x + y)‖ ^ q ≤ 1 - c := fun {x y} hx hy hxy ↦ by
      have hx_eq : ‖ι x‖ ^ q + J x ^ q = 1 := by simpa [hx] using (hnorm x).symm
      have hy_eq : ‖ι y‖ ^ q + J y ^ q = 1 := by simpa [hy] using (hnorm y).symm
      have hιx1 := hle_one_of_sum (norm_nonneg _) (hJ_nonneg _) hx_eq
      have hιy1 := hle_one_of_sum (norm_nonneg _) (hJ_nonneg _) hy_eq
      have hJx1 := hle_one_of_sum (hJ_nonneg _) (norm_nonneg _) ((add_comm _ _).trans hx_eq)
      have hJy1 := hle_one_of_sum (hJ_nonneg _) (norm_nonneg _) ((add_comm _ _).trans hy_eq)
      have hsum_sep : 2 * ε₁ ^ q ≤ ‖ι x - ι y‖ ^ q + J (x - y) ^ q := by
        calc 2 * ε₁ ^ q = ε ^ q := by
              rw [div_rpow hε.le (by positivity), ← Real.rpow_mul zero_le_two,
                one_div_mul_cancel hq0.ne', Real.rpow_one]; ring
          _ ≤ ‖x - y‖ ^ q := Real.rpow_le_rpow hε.le hxy hq0.le
          _ = ‖ι x - ι y‖ ^ q + J (x - y) ^ q := by rw [hnorm (x - y), map_sub]
      have hmid_eq : ‖(1 / 2 : ℝ) • (x + y)‖ ^ q =
          ‖(1 / 2 : ℝ) • (ι x + ι y)‖ ^ q + J ((1 / 2 : ℝ) • (x + y)) ^ q := by
        rw [hnorm, map_smul, map_add]
      rcases le_or_gt (ε₁ ^ q) (‖ι x - ι y‖ ^ q) with hcase | hcase
      · have hc_le := (mul_le_mul_of_nonneg_left (min_le_left (gE ε₁) (g ε₁))
            (by positivity)).trans
          (zalinescu_sep_deficit hq0 hιx1 hιy1 (norm_nonneg _) (norm_sub_le _ _)
            hε₁_pos hε₁2 hcase hgE_mono hgE0.symm.le)
        linarith [hmid_eq, hgE_ineq (ι x) (ι y), hJ_mid x y, hx_eq, hy_eq]
      · have hc_le := (mul_le_mul_of_nonneg_left (min_le_right (gE ε₁) (g ε₁))
            (by positivity)).trans
          (zalinescu_sep_deficit hq0 hJx1 hJy1 (hJ_nonneg _) (hJ_sub x y)
            hε₁_pos hε₁2 (by linarith) hg_mono hg0)
        linarith [hmid_eq, midpoint_rpow_le_avg_rpow hq.le (ι x) (ι y), hJ_ineq x y, hx_eq, hy_eq]
    have h1mc_nn : 0 ≤ 1 - c := (Real.rpow_nonneg (norm_nonneg _) q).trans (hunit hx₀ hy₀ hxy₀)
    have hrt_lt : (1 - c) ^ (1 / q) < 1 :=
      (Real.rpow_lt_rpow h1mc_nn (by linarith) (by positivity)).trans_eq (Real.one_rpow _)
    refine ⟨2 * (1 - (1 - c) ^ (1 / q)), by linarith, fun x hx y hy hxy ↦ ?_⟩
    have hmid_le : ‖x + y‖ / 2 ≤ (1 - c) ^ (1 / q) :=
      calc ‖x + y‖ / 2 = (‖(1 / 2 : ℝ) • (x + y)‖ ^ q) ^ (1 / q) := by
            rw [← norm_half_smul_add_eq, ← Real.rpow_mul (norm_nonneg _),
              mul_one_div_cancel hq0.ne', Real.rpow_one]
        _ ≤ (1 - c) ^ (1 / q) := Real.rpow_le_rpow (by positivity) (hunit hx hy hxy) (by positivity)
    linarith
  · exact ⟨1, one_pos, fun x hx y hy hxy ↦ (hex ⟨x, y, hx, hy, hxy⟩).elim⟩

end QSumUniformConvexity

end Convex

namespace WithLp

/-- The `ℓ^p` product `WithLp p (E × F)` of two uniformly convex real seminormed spaces is
uniformly convex for every `1 < p < ∞`. -/
theorem uniformConvexSpace {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [UniformConvexSpace F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (WithLp p (E × F)) := by
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hq0 : 0 < p.toReal := by linarith
  obtain ⟨gF, -, -, hgF_mono, -, hgF_nn, hgF_ineq⟩ :=
    Convex.exists_strictMonoOn_rpow_ineq_of_uniformConvexSpace (E := F) hq
  refine Convex.uniformConvexSpace_of_rpow_eq_add_rpow hq (WithLp.fstₗ p ℝ E F)
    (J := fun z : WithLp p (E × F) ↦ ‖z.snd‖)
    (fun _ ↦ norm_nonneg _) (fun x y ↦ norm_sub_le x.snd y.snd) (fun z ↦ ?_)
    hgF_mono (fun s hs ↦ hgF_nn s hs.1) (fun x y ↦ hgF_ineq x.snd y.snd)
  rw [WithLp.prod_norm_eq_add hq0, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hq0.ne', Real.rpow_one, WithLp.fstₗ_apply]

end WithLp

namespace Convex

/-! ### 3. Boas `(r, s)`-inequality, monotonicity, modulus bound, and necessity -/

section BoasInequalityBasic

/-- A functional `J : V → ℝ` on an additive abelian group `V` satisfies the `(r, s)`-Boas
inequality if `J` is nonnegative and
`(J (u + v) ^ r + J (u - v) ^ r) ^ (1 / r) ≤ 2 ^ (1 - 1 / s) * (J u ^ s + J v ^ s) ^ (1 / s)`
for all `u, v : V`. -/
def SatisfiesBoasInequality {V : Type*} [AddCommGroup V] (r s : ℝ) (J : V → ℝ) : Prop :=
  (∀ u, 0 ≤ J u) ∧
    ∀ u v : V,
      (J (u + v) ^ r + J (u - v) ^ r) ^ (1 / r) ≤
        (2 : ℝ) ^ (1 - 1 / s) * (J u ^ s + J v ^ s) ^ (1 / s)

/-- Defining formula for `Convex.SatisfiesBoasInequality`. -/
theorem satisfiesBoasInequality_def {V : Type*} [AddCommGroup V] (r s : ℝ) (J : V → ℝ) :
    SatisfiesBoasInequality r s J =
      ((∀ u, 0 ≤ J u) ∧
        ∀ u v : V,
          (J (u + v) ^ r + J (u - v) ^ r) ^ (1 / r) ≤
            (2 : ℝ) ^ (1 - 1 / s) * (J u ^ s + J v ^ s) ^ (1 / s)) := rfl

/-- Characterization of `Convex.SatisfiesBoasInequality`. -/
@[simp, grind =]
theorem satisfiesBoasInequality_iff {V : Type*} [AddCommGroup V] {r s : ℝ} {J : V → ℝ} :
    SatisfiesBoasInequality r s J ↔
      (∀ u, 0 ≤ J u) ∧
        ∀ u v : V,
          (J (u + v) ^ r + J (u - v) ^ r) ^ (1 / r) ≤
            (2 : ℝ) ^ (1 - 1 / s) * (J u ^ s + J v ^ s) ^ (1 / s) := Iff.rfl

/-- Formulation of `Convex.SatisfiesBoasInequality` in terms of the Hölder conjugate `s'` of `s`,
replacing `2 ^ (1 - 1 / s)` with `2 ^ (1 / s')`. -/
theorem satisfiesBoasInequality_iff_holderConjugate {V : Type*} [AddCommGroup V]
    {r s s' : ℝ} (hs : s.HolderConjugate s') {J : V → ℝ} :
    SatisfiesBoasInequality r s J ↔
      (∀ u, 0 ≤ J u) ∧
        ∀ u v : V,
          (J (u + v) ^ r + J (u - v) ^ r) ^ (1 / r) ≤
            (2 : ℝ) ^ (1 / s') * (J u ^ s + J v ^ s) ^ (1 / s) := by
  have hexp : 1 - 1 / s = 1 / s' := by linarith [hs.one_div_add_one_div]
  rw [satisfiesBoasInequality_iff, hexp]

/-- Every functional satisfying `SatisfiesBoasInequality` is nonnegative. -/
theorem SatisfiesBoasInequality.nonneg {V : Type*} [AddCommGroup V] {r s : ℝ} {J : V → ℝ}
    (h : SatisfiesBoasInequality r s J) (u : V) : 0 ≤ J u := h.1 u

/-- The `(r, s)`-Boas sum-and-difference estimate for `u, v : V`. -/
theorem SatisfiesBoasInequality.apply_add_sub {V : Type*} [AddCommGroup V] {r s : ℝ} {J : V → ℝ}
    (h : SatisfiesBoasInequality r s J) (u v : V) :
    (J (u + v) ^ r + J (u - v) ^ r) ^ (1 / r) ≤
      (2 : ℝ) ^ (1 - 1 / s) * (J u ^ s + J v ^ s) ^ (1 / s) := h.2 u v

/-- Pulling back a functional along an additive group homomorphism preserves the `(r, s)`-Boas
inequality. -/
theorem SatisfiesBoasInequality.comp_addMonoidHom {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {r s : ℝ} {J : V → ℝ} (h : SatisfiesBoasInequality r s J) (φ : W →+ V) :
    SatisfiesBoasInequality r s (fun w ↦ J (φ w)) :=
  ⟨fun w ↦ h.1 (φ w), fun u v ↦ by simpa only [map_add, map_sub] using h.2 (φ u) (φ v)⟩

/-- Nonnegative scalar multiplication preserves the `(r, s)`-Boas inequality for `r, s > 0`. -/
theorem SatisfiesBoasInequality.const_mul {V : Type*} [AddCommGroup V] {r s c : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hc : 0 ≤ c) {J : V → ℝ} (h : SatisfiesBoasInequality r s J) :
    SatisfiesBoasInequality r s (fun u ↦ c * J u) := by
  refine ⟨fun u ↦ mul_nonneg hc (h.1 u), fun u v ↦ ?_⟩
  have hscale : ∀ {p x y : ℝ}, 0 < p → 0 ≤ x → 0 ≤ y →
      ((c * x) ^ p + (c * y) ^ p) ^ (1 / p) = c * (x ^ p + y ^ p) ^ (1 / p) := fun hp hx hy ↦ by
    rw [Real.mul_rpow hc hx, Real.mul_rpow hc hy, ← mul_add,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc,
      mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [hscale hr (h.1 _) (h.1 _), hscale hs (h.1 _) (h.1 _), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.2 u v) hc

/-- Increasing the left-hand exponent `r₁ ≤ r₂` (`0 < r₁`) preserves `SatisfiesBoasInequality`. -/
theorem SatisfiesBoasInequality.mono_left {V : Type*} [AddCommGroup V] {r₁ r₂ s : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) {J : V → ℝ} (h : SatisfiesBoasInequality r₁ s J) :
    SatisfiesBoasInequality r₂ s J := by
  refine ⟨h.1, fun u v ↦ ?_⟩
  have hle : (J (u + v) ^ r₂ + J (u - v) ^ r₂) ^ (1 / r₂) ≤
      (J (u + v) ^ r₁ + J (u - v) ^ r₁) ^ (1 / r₁) := by
    exact_mod_cast NNReal.rpow_add_rpow_le ⟨J (u + v), h.1 _⟩ ⟨J (u - v), h.1 _⟩ hr₁ hr
  exact hle.trans (h.2 u v)

/-- Increasing the right-hand exponent `s₁ ≤ s₂` (`0 < s₁`) preserves `SatisfiesBoasInequality`
by two-point power-mean monotonicity. -/
theorem SatisfiesBoasInequality.mono_right {V : Type*} [AddCommGroup V] {r s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) {J : V → ℝ} (h : SatisfiesBoasInequality r s₁ J) :
    SatisfiesBoasInequality r s₂ J := by
  have hs₂ : 0 < s₂ := hs₁.trans_le hs
  refine ⟨h.1, fun u v ↦ (h.2 u v).trans ?_⟩
  have ha : 0 ≤ J u := h.1 u
  have hb : 0 ≤ J v := h.1 v
  have hmean : ((1 / 2 : ℝ) * J u ^ s₁ + (1 / 2 : ℝ) * J v ^ s₁) ^ (s₂ / s₁) ≤
      (1 / 2 : ℝ) * J u ^ s₂ + (1 / 2 : ℝ) * J v ^ s₂ := by
    have hconv := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
      ![1 / 2, 1 / 2] ![J u ^ s₁, J v ^ s₁] (by simp [Fin.forall_fin_two])
      (by norm_num [Fin.sum_univ_two])
      (by simp [Fin.forall_fin_two, Real.rpow_nonneg ha, Real.rpow_nonneg hb])
      ((one_le_div hs₁).2 hs)
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_div_cancel₀ _ hs₁.ne'] using hconv
  have hroot := Real.rpow_le_rpow (by positivity) hmean (one_div_nonneg.2 hs₂.le)
  have hexp : s₂ / s₁ * (1 / s₂) = 1 / s₁ := by field_simp
  rw [← Real.rpow_mul (by positivity), hexp] at hroot
  have hrew : ∀ {p : ℝ}, 0 < p →
      2 * ((1 / 2 : ℝ) * J u ^ p + (1 / 2 : ℝ) * J v ^ p) ^ (1 / p) =
        (2 : ℝ) ^ (1 - 1 / p) * (J u ^ p + J v ^ p) ^ (1 / p) := fun {p} hp₀ ↦ by
    rw [show (1 / 2 : ℝ) * J u ^ p + (1 / 2 : ℝ) * J v ^ p = (J u ^ p + J v ^ p) / 2 by ring,
      Real.div_rpow (by positivity) zero_le_two, Real.rpow_sub two_pos, Real.rpow_one]
    ring
  have hmul := mul_le_mul_of_nonneg_left hroot zero_le_two
  rwa [hrew hs₁, hrew hs₂] at hmul

/-- Joint monotonicity of `SatisfiesBoasInequality` in both exponents `0 < r₁ ≤ r₂` and
`0 < s₁ ≤ s₂`. -/
theorem SatisfiesBoasInequality.mono {V : Type*} [AddCommGroup V] {r₁ r₂ s₁ s₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) {J : V → ℝ}
    (h : SatisfiesBoasInequality r₁ s₁ J) :
    SatisfiesBoasInequality r₂ s₂ J :=
  (h.mono_left hr₁ hr).mono_right hs₁ hs

/-- Quantitative lower bound on `TauCeti.modulusOfConvexity` whenever the seminorm of `E` satisfies
`SatisfiesBoasInequality r s` (`0 < r`, `0 < s`). -/
theorem SatisfiesBoasInequality.le_modulusOfConvexity_norm {E : Type*} [SeminormedAddCommGroup E]
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : SatisfiesBoasInequality r s (fun x : E ↦ ‖x‖))
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 2) :
    1 - (2 ^ r - ε ^ r) ^ (1 / r) / 2 ≤ modulusOfConvexity E ε := by
  have hepow : ε ^ r ≤ (2 : ℝ) ^ r := Real.rpow_le_rpow hε.1 hε.2 hr.le
  rw [le_modulusOfConvexity_iff]
  refine ⟨sub_le_self _ (div_nonneg (Real.rpow_nonneg (sub_nonneg.2 hepow) _) zero_le_two),
    fun x y hx hy hxy ↦ ?_⟩
  have hxs : ‖x‖ ^ s ≤ 1 := by simpa using Real.rpow_le_rpow (norm_nonneg x) hx hs.le
  have hys : ‖y‖ ^ s ≤ 1 := by simpa using Real.rpow_le_rpow (norm_nonneg y) hy hs.le
  have hboas : (‖x + y‖ ^ r + ‖x - y‖ ^ r) ^ (1 / r) ≤ 2 :=
    calc (‖x + y‖ ^ r + ‖x - y‖ ^ r) ^ (1 / r)
        ≤ (2 : ℝ) ^ (1 - 1 / s) * (‖x‖ ^ s + ‖y‖ ^ s) ^ (1 / s) := h.2 x y
      _ ≤ (2 : ℝ) ^ (1 - 1 / s) * (1 + 1) ^ (1 / s) := by gcongr
      _ = (2 : ℝ) ^ (1 - 1 / s) * (2 : ℝ) ^ (1 / s) := by congr 2; norm_num
      _ = 2 := by rw [← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_one]
  have hrpow : ‖x + y‖ ^ r + ‖x - y‖ ^ r ≤ 2 ^ r := by
    have h1 := Real.rpow_le_rpow (by positivity) hboas hr.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one] at h1
  have hadd : ‖x + y‖ ^ r ≤ 2 ^ r - ε ^ r := by
    linarith [Real.rpow_le_rpow hε.1 hxy hr.le]
  have hroot : ‖x + y‖ ≤ (2 ^ r - ε ^ r) ^ (1 / r) :=
    calc ‖x + y‖ = (‖x + y‖ ^ r) ^ (1 / r) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
      _ ≤ (2 ^ r - ε ^ r) ^ (1 / r) := Real.rpow_le_rpow (by positivity) hadd (by positivity)
  linarith

/-- Any seminormed group whose seminorm satisfies `SatisfiesBoasInequality r s` for some `r > 0`
and `s > 0` is uniformly convex. -/
theorem SatisfiesBoasInequality.uniformConvexSpace_of_norm {E : Type*} [SeminormedAddCommGroup E]
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : SatisfiesBoasInequality r s (fun x : E ↦ ‖x‖)) :
    UniformConvexSpace E := by
  refine ⟨fun ε hε ↦ ?_⟩
  by_cases hε2 : ε ≤ 2
  · have hmod := h.le_modulusOfConvexity_norm hr hs ⟨hε.le, hε2⟩
    have hεr : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
    have hepow : ε ^ r ≤ (2 : ℝ) ^ r := Real.rpow_le_rpow hε.le hε2 hr.le
    have hlt : (2 ^ r - ε ^ r) ^ (1 / r) < 2 :=
      calc (2 ^ r - ε ^ r) ^ (1 / r) < ((2 : ℝ) ^ r) ^ (1 / r) :=
            Real.rpow_lt_rpow (sub_nonneg.2 hepow) (by linarith) (by positivity)
        _ = 2 := by rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hr.ne', Real.rpow_one]
    refine ⟨2 - (2 ^ r - ε ^ r) ^ (1 / r), by linarith, fun x hx y hy hxy ↦ ?_⟩
    linarith [hmod.trans (modulusOfConvexity_le E hx.le hy.le hxy)]
  · exact ⟨1, one_pos, fun x hx y hy hxy ↦ by linarith [norm_sub_le x y]⟩

/-- Necessity of `1 / r + 1 / s ≤ 1`: if a seminormed group `E` contains an element of positive
seminorm and `‖·‖` satisfies `SatisfiesBoasInequality r s` (`0 < r`, `0 < s`), then
`1 / r + 1 / s ≤ 1`. -/
theorem SatisfiesBoasInequality.one_div_add_one_div_le_one_of_norm {E : Type*}
    [SeminormedAddCommGroup E] {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hex : ∃ u : E, 0 < ‖u‖)
    (h : SatisfiesBoasInequality r s (fun x : E ↦ ‖x‖)) :
    1 / r + 1 / s ≤ 1 := by
  obtain ⟨u, hu⟩ := hex
  have h0 := h.2 u 0
  dsimp only at h0
  simp only [add_zero, sub_zero, norm_zero, Real.zero_rpow hs.ne'] at h0
  have hlhs : (‖u‖ ^ r + ‖u‖ ^ r) ^ (1 / r) = (2 : ℝ) ^ (1 / r) * ‖u‖ := by
    rw [← two_mul, Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hu.le,
      mul_one_div_cancel hr.ne', Real.rpow_one]
  have hrhs : (‖u‖ ^ s) ^ (1 / s) = ‖u‖ := by
    rw [← Real.rpow_mul hu.le, mul_one_div_cancel hs.ne', Real.rpow_one]
  rw [hlhs, hrhs] at h0
  have hexp := (Real.rpow_le_rpow_left_iff one_lt_two).1 (le_of_mul_le_mul_right h0 hu)
  linarith

/-- On any nontrivial normed group, `SatisfiesBoasInequality r s (‖·‖)` (`s > 0`) with
`r.HolderConjugate r'` forces `r' ≤ s`. -/
theorem SatisfiesBoasInequality.holderConjugate_le_of_norm {E : Type*} [NormedAddCommGroup E]
    [Nontrivial E] {r r' s : ℝ} (hr : r.HolderConjugate r') (hs : 0 < s)
    (h : SatisfiesBoasInequality r s (fun x : E ↦ ‖x‖)) :
    r' ≤ s := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hsum := h.one_div_add_one_div_le_one_of_norm hr.pos hs ⟨u, norm_pos_iff.2 hu⟩
  have hinv : 1 / s ≤ 1 / r' := by linarith [hr.one_div_add_one_div]
  exact (one_div_le_one_div hs hr.symm.pos).1 hinv

end BoasInequalityBasic

/-! ### 4. `q`-sum stability and arbitrary-measure direct-integral stability -/

section BoasStability

private lemma two_point_minkowski {p : ℝ} (hp : 1 ≤ p) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    ((x₁ + y₁) ^ p + (x₂ + y₂) ^ p) ^ (1 / p) ≤
      (x₁ ^ p + x₂ ^ p) ^ (1 / p) + (y₁ ^ p + y₂ ^ p) ^ (1 / p) := by
  simpa [Fin.sum_univ_two] using Real.Lp_add_le_of_nonneg (Finset.univ : Finset (Fin 2))
    (f := ![x₁, x₂]) (g := ![y₁, y₂]) hp (by simp [Fin.forall_fin_two, hx₁, hx₂])
    (by simp [Fin.forall_fin_two, hy₁, hy₂])

/-- **`q`-sum stability of the `(r, s)`-Boas inequality**: if `0 < s ≤ q ≤ r` and
`J₁, J₂ : V → ℝ` satisfy the `(r, s)`-Boas inequality, then `u ↦ (J₁ u ^ q + J₂ u ^ q) ^ (1 / q)`
also satisfies the `(r, s)`-Boas inequality. -/
theorem SatisfiesBoasInequality.rpow_add_rpow {V : Type*} [AddCommGroup V] {r s q : ℝ}
    (hs : 0 < s) (hsq : s ≤ q) (hqr : q ≤ r) {J₁ J₂ : V → ℝ}
    (h₁ : SatisfiesBoasInequality r s J₁) (h₂ : SatisfiesBoasInequality r s J₂) :
    SatisfiesBoasInequality r s (fun u ↦ (J₁ u ^ q + J₂ u ^ q) ^ (1 / q)) := by
  have hq : 0 < q := hs.trans_le hsq
  have hr : 0 < r := hq.trans_le hqr
  set J : V → ℝ := fun u ↦ (J₁ u ^ q + J₂ u ^ q) ^ (1 / q)
  refine ⟨fun u ↦ Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (h₁.1 u) q)
    (Real.rpow_nonneg (h₂.1 u) q)) _, fun u v ↦ ?_⟩
  have h₁_add := h₁.1 (u + v); have h₁_sub := h₁.1 (u - v)
  have h₂_add := h₂.1 (u + v); have h₂_sub := h₂.1 (u - v)
  have h₁_u := h₁.1 u; have h₁_v := h₁.1 v; have h₂_u := h₂.1 u; have h₂_v := h₂.1 v
  have hpow_q : ∀ w : V, J w ^ r = (J₁ w ^ q + J₂ w ^ q) ^ (r / q) := fun w ↦ by
    rw [← Real.rpow_mul (by positivity [h₁.1 w, h₂.1 w]), one_div_mul_eq_div]
  have hpow_s : ∀ w : V, J w ^ s = (J₁ w ^ q + J₂ w ^ q) ^ (s / q) := fun w ↦ by
    rw [← Real.rpow_mul (by positivity [h₁.1 w, h₂.1 w]), one_div_mul_eq_div]
  have hstep1_inner :
      ((J₁ (u + v) ^ q + J₂ (u + v) ^ q) ^ (r / q) +
        (J₁ (u - v) ^ q + J₂ (u - v) ^ q) ^ (r / q)) ^ (1 / (r / q)) ≤
        (J₁ (u + v) ^ r + J₁ (u - v) ^ r) ^ (q / r) +
          (J₂ (u + v) ^ r + J₂ (u - v) ^ r) ^ (q / r) := by
    have hm := two_point_minkowski ((one_le_div hq).2 hqr) (Real.rpow_nonneg h₁_add q)
      (Real.rpow_nonneg h₁_sub q) (Real.rpow_nonneg h₂_add q) (Real.rpow_nonneg h₂_sub q)
    simpa only [← Real.rpow_mul h₁_add, ← Real.rpow_mul h₁_sub, ← Real.rpow_mul h₂_add,
      ← Real.rpow_mul h₂_sub, mul_div_cancel₀ _ hq.ne', one_div_div] using hm
  have hstep1 : (J (u + v) ^ r + J (u - v) ^ r) ^ (1 / r) ≤
      (((J₁ (u + v) ^ r + J₁ (u - v) ^ r) ^ (1 / r)) ^ q +
        ((J₂ (u + v) ^ r + J₂ (u - v) ^ r) ^ (1 / r)) ^ q) ^ (1 / q) := by
    rw [hpow_q (u + v), hpow_q (u - v)]
    have hrt := Real.rpow_le_rpow (by positivity) hstep1_inner (one_div_nonneg.2 hq.le)
    have hexp : q / r * (1 / q) = 1 / r := by field_simp
    rw [← Real.rpow_mul (by positivity), one_div_div, hexp] at hrt
    refine hrt.trans_eq ?_
    congr 1
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  have hstep2 : (((J₁ (u + v) ^ r + J₁ (u - v) ^ r) ^ (1 / r)) ^ q +
      ((J₂ (u + v) ^ r + J₂ (u - v) ^ r) ^ (1 / r)) ^ q) ^ (1 / q) ≤
      (2 : ℝ) ^ (1 - 1 / s) *
        ((J₁ u ^ s + J₁ v ^ s) ^ (q / s) + (J₂ u ^ s + J₂ v ^ s) ^ (q / s)) ^ (1 / q) := by
    have hb₁ := Real.rpow_le_rpow (by positivity) (h₁.2 u v) hq.le
    have hb₂ := Real.rpow_le_rpow (by positivity) (h₂.2 u v) hq.le
    have hsum := Real.rpow_le_rpow (by positivity) (add_le_add hb₁ hb₂) (one_div_nonneg.2 hq.le)
    refine hsum.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← mul_add,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hq.ne', Real.rpow_one, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  have hstep3_inner :
      ((J₁ u ^ s + J₁ v ^ s) ^ (q / s) + (J₂ u ^ s + J₂ v ^ s) ^ (q / s)) ^ (1 / (q / s)) ≤
        J u ^ s + J v ^ s := by
    have hm := two_point_minkowski ((one_le_div hs).2 hsq) (Real.rpow_nonneg h₁_u s)
      (Real.rpow_nonneg h₂_u s) (Real.rpow_nonneg h₁_v s) (Real.rpow_nonneg h₂_v s)
    rw [hpow_s u, hpow_s v]
    simpa only [← Real.rpow_mul h₁_u, ← Real.rpow_mul h₁_v, ← Real.rpow_mul h₂_u,
      ← Real.rpow_mul h₂_v, mul_div_cancel₀ _ hs.ne', one_div_div] using hm
  have hstep3 : ((J₁ u ^ s + J₁ v ^ s) ^ (q / s) + (J₂ u ^ s + J₂ v ^ s) ^ (q / s)) ^ (1 / q) ≤
      (J u ^ s + J v ^ s) ^ (1 / s) := by
    have hrt := Real.rpow_le_rpow (by positivity) hstep3_inner (one_div_nonneg.2 hs.le)
    have hexp : s / q * (1 / s) = 1 / q := by field_simp
    rwa [← Real.rpow_mul (by positivity), one_div_div, hexp] at hrt
  exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity)))

private lemma lintegral_rpow_add_lintegral_rpow_le {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {α : ℝ} (hα : 1 ≤ α) {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X m) (hY : AEMeasurable Y m) :
    ((∫⁻ ω, X ω ∂m) ^ α + (∫⁻ ω, Y ω ∂m) ^ α) ^ (1 / α) ≤
      ∫⁻ ω, (X ω ^ α + Y ω ^ α) ^ (1 / α) ∂m := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  set A := ∫⁻ ω, X ω ∂m
  set B := ∫⁻ ω, Y ω ∂m
  rcases eq_or_ne A ∞ with hA | hA
  · have hle : A ≤ ∫⁻ ω, (X ω ^ α + Y ω ^ α) ^ (1 / α) ∂m := lintegral_mono fun ω ↦ by
      calc X ω = (X ω ^ α) ^ (1 / α) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one]
        _ ≤ (X ω ^ α + Y ω ^ α) ^ (1 / α) := ENNReal.rpow_le_rpow le_self_add (by positivity)
    rw [hA, top_le_iff] at hle; rw [hle]; exact le_top
  rcases eq_or_ne B ∞ with hB | hB
  · have hle : B ≤ ∫⁻ ω, (X ω ^ α + Y ω ^ α) ^ (1 / α) ∂m := lintegral_mono fun ω ↦ by
      calc Y ω = (Y ω ^ α) ^ (1 / α) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one]
        _ ≤ (X ω ^ α + Y ω ^ α) ^ (1 / α) := ENNReal.rpow_le_rpow le_add_self (by positivity)
    rw [hB, top_le_iff] at hle; rw [hle]; exact le_top
  rcases hα.eq_or_lt with rfl | hα1
  · simp only [one_div_one, ENNReal.rpow_one]
    exact (lintegral_add_left' hX Y).ge
  · set α' := Real.conjExponent α
    have hconj : α.HolderConjugate α' := .conjExponent hα1
    set S := A ^ α + B ^ α
    have hS_top : S ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hα0.le hA,
        ENNReal.rpow_ne_top_of_nonneg hα0.le hB⟩
    rcases eq_or_ne S 0 with hS0 | hS0
    · rw [hS0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hα0)]; exact zero_le
    set c₁ := A ^ (α - 1)
    set c₂ := B ^ (α - 1)
    have hc_mul : ∀ {z : ℝ≥0∞}, z ≠ ∞ → z ^ (α - 1) * z = z ^ α := fun {z} hz ↦ by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [ENNReal.zero_rpow_of_pos hα0]
      · conv_lhs => enter [2]; rw [← ENNReal.rpow_one z]
        rw [← ENNReal.rpow_add _ _ hz0 hz, sub_add_cancel]
    have hcS : c₁ ^ α' + c₂ ^ α' = S := by
      dsimp only [c₁, c₂, S]
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hconj.sub_one_mul_conj]
    have hlin : S = ∫⁻ ω, (c₁ * X ω + c₂ * Y ω) ∂m := by
      rw [lintegral_add_left' (hX.const_mul c₁), lintegral_const_mul'' c₁ hX,
        lintegral_const_mul'' c₂ hY, hc_mul hA, hc_mul hB]
    have hpt : ∀ ω, c₁ * X ω + c₂ * Y ω ≤
        S ^ (1 / α') * (X ω ^ α + Y ω ^ α) ^ (1 / α) := fun ω ↦ by
      have hh := ENNReal.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin 2)) ![c₁, c₂] ![X ω, Y ω]
        hconj.symm
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hcS] using hh
    have hint_le : S ≤ S ^ (1 / α') * ∫⁻ ω, (X ω ^ α + Y ω ^ α) ^ (1 / α) ∂m :=
      calc S = ∫⁻ ω, (c₁ * X ω + c₂ * Y ω) ∂m := hlin
        _ ≤ ∫⁻ ω, S ^ (1 / α') * (X ω ^ α + Y ω ^ α) ^ (1 / α) ∂m := lintegral_mono hpt
        _ = S ^ (1 / α') * ∫⁻ ω, (X ω ^ α + Y ω ^ α) ^ (1 / α) ∂m :=
          lintegral_const_mul'' _ ((hX.pow_const α).add (hY.pow_const α) |>.pow_const _)
    have hS_split : S = S ^ (1 / α') * S ^ (1 / α) := by
      have hsum1 : 1 / α' + 1 / α = 1 := by simpa using hconj.symm.one_div_add_one_div
      rw [← ENNReal.rpow_add _ _ hS0 hS_top, hsum1, ENNReal.rpow_one]
    have hSα'_0 : S ^ (1 / α') ≠ 0 := by simp [hS0, hS_top]
    have hSα'_top : S ^ (1 / α') ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hconj.symm.one_div_pos.le hS_top
    refine (ENNReal.mul_le_mul_iff_right hSα'_0 hSα'_top).1 ?_
    exact hS_split ▸ hint_le

/-- **Direct-integral stability of the `(r, s)`-Boas inequality**: on any measure
space `(Ω, m)` (without `σ`-finiteness) and `0 < s ≤ q ≤ r`, if `F : V → Ω → ℝ` is `m`-a.e.
nonnegative and `m`-a.e. measurable with `ω ↦ F u ω ^ q` integrable for every `u : V`, and the
`(r, s)`-Boas inequality holds `m`-a.e. for every pair `u, v : V`, then the integrated functional
`u ↦ (∫ ω, F u ω ^ q ∂m) ^ (1 / q)` satisfies `SatisfiesBoasInequality r s`. -/
theorem satisfiesBoasInequality_rpow_integral {Ω V : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    [AddCommGroup V] {r s q : ℝ} (hs : 0 < s) (hsq : s ≤ q) (hqr : q ≤ r) {F : V → Ω → ℝ}
    (hF_nonneg : ∀ u, ∀ᵐ ω ∂m, 0 ≤ F u ω)
    (hF_meas : ∀ u, AEMeasurable (F u) m)
    (hF_int : ∀ u, Integrable (fun ω ↦ F u ω ^ q) m)
    (hF_boas : ∀ u v : V, ∀ᵐ ω ∂m,
      (F (u + v) ω ^ r + F (u - v) ω ^ r) ^ (1 / r) ≤
        (2 : ℝ) ^ (1 - 1 / s) * (F u ω ^ s + F v ω ^ s) ^ (1 / s)) :
    SatisfiesBoasInequality r s (fun u ↦ (∫ ω, F u ω ^ q ∂m) ^ (1 / q)) := by
  have hq : 0 < q := hs.trans_le hsq
  have hr : 0 < r := hq.trans_le hqr
  set J : V → ℝ := fun u ↦ (∫ ω, F u ω ^ q ∂m) ^ (1 / q)
  have hIq_nn : ∀ u, 0 ≤ ∫ ω, F u ω ^ q ∂m := fun u ↦
    integral_nonneg_of_ae ((hF_nonneg u).mono fun _ hω ↦ Real.rpow_nonneg hω q)
  have hJ_nn : ∀ u, 0 ≤ J u := fun u ↦ Real.rpow_nonneg (hIq_nn u) _
  refine ⟨hJ_nn, fun u v ↦ ?_⟩
  let G : V → Ω → ℝ≥0∞ := fun w ω ↦ ENNReal.ofReal (F w ω)
  have hG_meas : ∀ w, AEMeasurable (G w) m := fun w ↦ (hF_meas w).ennreal_ofReal
  have hJ_ofReal : ∀ w, ENNReal.ofReal (J w) = (∫⁻ ω, G w ω ^ q ∂m) ^ (1 / q) := fun w ↦ by
    have hlint : ∫⁻ ω, G w ω ^ q ∂m = ENNReal.ofReal (∫ ω, F w ω ^ q ∂m) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hF_int w)
        ((hF_nonneg w).mono fun _ hω ↦ Real.rpow_nonneg hω q)]
      refine lintegral_congr_ae ((hF_nonneg w).mono fun _ hω ↦ ?_)
      dsimp only [G]
      exact ENNReal.ofReal_rpow_of_nonneg hω hq.le
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg (hIq_nn w) (one_div_nonneg.2 hq.le)]
  have hexp_rq : q / r * (1 / q) = 1 / r := by field_simp
  have hlhs : ENNReal.ofReal ((J (u + v) ^ r + J (u - v) ^ r) ^ (1 / r)) =
      (((∫⁻ ω, G (u + v) ω ^ q ∂m) ^ (r / q) + (∫⁻ ω, G (u - v) ω ^ q ∂m) ^ (r / q)) ^
        (1 / (r / q))) ^ (1 / q) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity [hJ_nn (u + v), hJ_nn (u - v)])
        (one_div_nonneg.2 hr.le),
      ENNReal.ofReal_add (Real.rpow_nonneg (hJ_nn _) r) (Real.rpow_nonneg (hJ_nn _) r),
      ← ENNReal.ofReal_rpow_of_nonneg (hJ_nn _) hr.le,
      ← ENNReal.ofReal_rpow_of_nonneg (hJ_nn _) hr.le,
      hJ_ofReal (u + v), hJ_ofReal (u - v), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_eq_div, ← ENNReal.rpow_mul, one_div_div, hexp_rq]
  have hstep1 : (((∫⁻ ω, G (u + v) ω ^ q ∂m) ^ (r / q) +
      (∫⁻ ω, G (u - v) ω ^ q ∂m) ^ (r / q)) ^ (1 / (r / q))) ^ (1 / q) ≤
      (∫⁻ ω, (G (u + v) ω ^ r + G (u - v) ω ^ r) ^ (q / r) ∂m) ^ (1 / q) := by
    refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hq.le)
    refine (lintegral_rpow_add_lintegral_rpow_le ((one_le_div hq).2 hqr)
      ((hG_meas (u + v)).pow_const q) ((hG_meas (u - v)).pow_const q)).trans_eq
      (lintegral_congr fun ω ↦ ?_)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq.ne', one_div_div]
  set C : ℝ := (2 : ℝ) ^ (1 - 1 / s)
  have hC_pos : 0 < C := by positivity
  have hstep2 : (∫⁻ ω, (G (u + v) ω ^ r + G (u - v) ω ^ r) ^ (q / r) ∂m) ^ (1 / q) ≤
      ENNReal.ofReal C * (∫⁻ ω, (G u ω ^ s + G v ω ^ s) ^ (q / s) ∂m) ^ (1 / q) := by
    have hae : (fun ω ↦ (G (u + v) ω ^ r + G (u - v) ω ^ r) ^ (q / r)) ≤ᵐ[m]
        fun ω ↦ ENNReal.ofReal (C ^ q) * (G u ω ^ s + G v ω ^ s) ^ (q / s) := by
      filter_upwards [hF_nonneg (u + v), hF_nonneg (u - v), hF_nonneg u, hF_nonneg v,
        hF_boas u v] with ω huv₁ huv₂ huω hvω hboas
      have hpow_q : (F (u + v) ω ^ r + F (u - v) ω ^ r) ^ (q / r) ≤
          C ^ q * (F u ω ^ s + F v ω ^ s) ^ (q / s) := by
        have hp := Real.rpow_le_rpow (by positivity) hboas hq.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
          Real.mul_rpow hC_pos.le (by positivity),
          ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg huω s) (Real.rpow_nonneg hvω s)),
          one_div_mul_eq_div] at hp
        exact hp
      have hl_eq : (G (u + v) ω ^ r + G (u - v) ω ^ r) ^ (q / r) =
          ENNReal.ofReal ((F (u + v) ω ^ r + F (u - v) ω ^ r) ^ (q / r)) := by
        dsimp only [G]
        rw [ENNReal.ofReal_rpow_of_nonneg huv₁ hr.le, ENNReal.ofReal_rpow_of_nonneg huv₂ hr.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      have hr_eq : ENNReal.ofReal (C ^ q) * (G u ω ^ s + G v ω ^ s) ^ (q / s) =
          ENNReal.ofReal (C ^ q * (F u ω ^ s + F v ω ^ s) ^ (q / s)) := by
        dsimp only [G]
        rw [ENNReal.ofReal_rpow_of_nonneg huω hs.le, ENNReal.ofReal_rpow_of_nonneg hvω hs.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      rw [hl_eq, hr_eq]
      exact ENNReal.ofReal_le_ofReal hpow_q
    have hmeas_sum : AEMeasurable (fun ω ↦ (G u ω ^ s + G v ω ^ s) ^ (q / s)) m :=
      show AEMeasurable (fun ω ↦ ((fun x ↦ G u x ^ s) + (fun x ↦ G v x ^ s)) ω ^ (q / s)) m from
        (((hG_meas u).pow_const s).add ((hG_meas v).pow_const s)).pow_const (q / s)
    calc (∫⁻ ω, (G (u + v) ω ^ r + G (u - v) ω ^ r) ^ (q / r) ∂m) ^ (1 / q)
        ≤ (∫⁻ ω, ENNReal.ofReal (C ^ q) * (G u ω ^ s + G v ω ^ s) ^ (q / s) ∂m) ^ (1 / q) :=
          ENNReal.rpow_le_rpow (lintegral_mono_ae hae) (one_div_nonneg.2 hq.le)
      _ = ENNReal.ofReal C * (∫⁻ ω, (G u ω ^ s + G v ω ^ s) ^ (q / s) ∂m) ^ (1 / q) := by
          rw [lintegral_const_mul'' _ hmeas_sum,
            ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq.le),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hq.le),
            ← Real.rpow_mul hC_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]
  have hstep3 : (∫⁻ ω, (G u ω ^ s + G v ω ^ s) ^ (q / s) ∂m) ^ (1 / q) ≤
      ENNReal.ofReal ((J u ^ s + J v ^ s) ^ (1 / s)) := by
    have hmink := ENNReal.lintegral_Lp_add_le ((hG_meas u).pow_const s)
      ((hG_meas v).pow_const s) ((one_le_div hs).2 hsq)
    have hmink' : (∫⁻ ω, (G u ω ^ s + G v ω ^ s) ^ (q / s) ∂m) ^ (s / q) ≤
        (∫⁻ ω, G u ω ^ q ∂m) ^ (s / q) + (∫⁻ ω, G v ω ^ q ∂m) ^ (s / q) := by
      simpa only [Pi.add_apply, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hs.ne',
        one_div_div] using hmink
    have hrt := ENNReal.rpow_le_rpow hmink' (one_div_nonneg.2 hs.le)
    have hexp_sq : s / q * (1 / s) = 1 / q := by field_simp
    rw [← ENNReal.rpow_mul, hexp_sq] at hrt
    refine hrt.trans_eq ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity [hJ_nn u, hJ_nn v]) (one_div_nonneg.2 hs.le),
      ENNReal.ofReal_add (Real.rpow_nonneg (hJ_nn u) s) (Real.rpow_nonneg (hJ_nn v) s),
      ← ENNReal.ofReal_rpow_of_nonneg (hJ_nn u) hs.le,
      ← ENNReal.ofReal_rpow_of_nonneg (hJ_nn v) hs.le,
      hJ_ofReal u, hJ_ofReal v, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  have hcomb : ENNReal.ofReal ((J (u + v) ^ r + J (u - v) ^ r) ^ (1 / r)) ≤
      ENNReal.ofReal (C * (J u ^ s + J v ^ s) ^ (1 / s)) := by
    rw [hlhs, ENNReal.ofReal_mul hC_pos.le]
    exact hstep1.trans (hstep2.trans (mul_le_mul_right hstep3 _))
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity [hJ_nn u, hJ_nn v])).1 hcomb

/-- Fiberwise formulation of `Convex.satisfiesBoasInequality_rpow_integral` for a family
`J : Ω → V → ℝ` satisfying `SatisfiesBoasInequality r s (J ω)` for `m`-a.e. `ω`. -/
theorem satisfiesBoasInequality_directIntegral {Ω V : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    [AddCommGroup V] {r s q : ℝ} (hs : 0 < s) (hsq : s ≤ q) (hqr : q ≤ r) {J : Ω → V → ℝ}
    (hJ_boas : ∀ᵐ ω ∂m, SatisfiesBoasInequality r s (J ω))
    (hJ_meas : ∀ u, AEMeasurable (fun ω ↦ J ω u) m)
    (hJ_int : ∀ u, Integrable (fun ω ↦ J ω u ^ q) m) :
    SatisfiesBoasInequality r s (fun u ↦ (∫ ω, J ω u ^ q ∂m) ^ (1 / q)) :=
  satisfiesBoasInequality_rpow_integral hs hsq hqr
    (fun u ↦ hJ_boas.mono fun _ hω ↦ hω.1 u) hJ_meas hJ_int
    (fun u v ↦ hJ_boas.mono fun _ hω ↦ hω.2 u v)

end BoasStability

end Convex

namespace MeasureTheory.Lp

/-- **Lebesgue–Bochner inheritance of the `(r, s)`-Boas inequality**: if `(E, ‖·‖)` satisfies
`SatisfiesBoasInequality r s` and `0 < s ≤ p.toReal ≤ r` (`p ≠ ∞`), then `Lp E p μ` satisfies
`SatisfiesBoasInequality r s` on any measure space `(α, μ)`. -/
theorem satisfiesBoasInequality_norm_of_norm {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp_top : p ≠ ∞) {r s : ℝ} (hs : 0 < s)
    (hsp : s ≤ p.toReal) (hpr : p.toReal ≤ r)
    (hE : Convex.SatisfiesBoasInequality r s (fun x : E ↦ ‖x‖)) :
    Convex.SatisfiesBoasInequality r s (fun f : Lp E p μ ↦ ‖f‖) := by
  have hp_pos : 0 < p.toReal := hs.trans_le hsp
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp_pos
  have hint := Convex.satisfiesBoasInequality_rpow_integral (m := μ) (V := Lp E p μ) hs hsp hpr
    (F := fun f x ↦ ‖f x‖) (fun _ ↦ ae_of_all _ fun _ ↦ norm_nonneg _)
    (fun f ↦ (Lp.aestronglyMeasurable f).norm.aemeasurable)
    (fun f ↦ (Lp.memLp f).integrable_norm_rpow hp0 hp_top)
    (fun f g ↦ by
      filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g] with x hadd hsub
      simpa only [hadd, hsub, Pi.add_apply, Pi.sub_apply] using hE.2 (f x) (g x))
  have hnorm_eq : (fun f : Lp E p μ ↦ (∫ x, ‖f x‖ ^ p.toReal ∂μ) ^ (1 / p.toReal)) =
      fun f : Lp E p μ ↦ ‖f‖ := by
    ext f
    have hfn : 0 ≤ ‖f‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
    rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f, ← Real.rpow_mul hfn,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rwa [hnorm_eq] at hint

end MeasureTheory.Lp

namespace Convex

/-! ### 5. Boas's theorem on inner product spaces and Hilbert-valued `L^p` spaces -/

section BoasHilbertLp

private lemma eLpNorm_fin2_count_ofReal (g : Fin 2 → ℂ) {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) Measure.count = (‖g 0‖ₑ ^ p + ‖g 1‖ₑ ^ p) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    (measurable_of_finite g).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, lintegral_fintype]
  simp [Fin.sum_univ_two]

private lemma eLpNorm_fin2_count_one (g : Fin 2 → ℂ) :
    eLpNorm g 1 Measure.count = ‖g 0‖ₑ + ‖g 1‖ₑ := by
  simpa using eLpNorm_fin2_count_ofReal g one_pos

private lemma eLpNorm_fin2_count_two (g : Fin 2 → ℂ) :
    eLpNorm g 2 Measure.count = (‖g 0‖ₑ ^ (2 : ℝ) + ‖g 1‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  simpa using eLpNorm_fin2_count_ofReal g two_pos

/-- **Scalar Boas inequality on `ℝ`** (`2 ≤ r`, `r' ≤ s`): proved at the sharp exponent `s = r'`
via complex Riesz–Thorin interpolation of `(z₀, z₁) ↦ (z₀ + z₁, z₀ - z₁)` on `(Fin 2, count)`
between `(1, ∞)` (`M₀ = 1`) and `(2, 2)` (`M₁ = √2`), then upgraded to `s ≥ r'` by power-mean
monotonicity. -/
theorem satisfiesBoasInequality_real_norm {r r' s : ℝ} (hr : r.HolderConjugate r')
    (hr2 : 2 ≤ r) (hrs : r' ≤ s) :
    SatisfiesBoasInequality r s (fun x : ℝ ↦ ‖x‖) := by
  suffices hsharp : SatisfiesBoasInequality r r' (fun x : ℝ ↦ ‖x‖) from
    hsharp.mono_right hr.symm.pos hrs
  refine ⟨fun x ↦ norm_nonneg x, fun a b ↦ ?_⟩
  have hexp_s : 1 - 1 / r' = 1 / r := by linarith [hr.one_div_add_one_div]
  rw [hexp_s]
  rcases hr2.eq_or_lt with rfl | hr2_lt
  · obtain rfl : r' = 2 := by
      have h1 := hr.one_div_add_one_div; have := hr.symm.pos; field_simp at h1; linarith
    have hpar : ‖a + b‖ ^ (2 : ℝ) + ‖a - b‖ ^ (2 : ℝ) =
        2 * (‖a‖ ^ (2 : ℝ) + ‖b‖ ^ (2 : ℝ)) := by
      simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]; ring
    rw [hpar, Real.mul_rpow zero_le_two (by positivity)]
  · let ν : Measure (Fin 2) := Measure.count
    let T_raw : (Fin 2 → ℂ) → Fin 2 → ℂ := fun f i ↦ if i = 0 then f 0 + f 1 else f 0 - f 1
    let T : SimpleFunc (Fin 2) ℂ →ₗ[ℂ] (Fin 2 →ₘ[ν] ℂ) :=
      { toFun := fun f ↦ AEEqFun.mk (T_raw f) (measurable_of_finite _).aestronglyMeasurable
        map_add' := fun f g ↦ by
          rw [AEEqFun.mk_add_mk, AEEqFun.mk_eq_mk]
          refine ae_of_all _ fun i ↦ ?_
          by_cases hi : i = 0 <;>
            simp only [T_raw, hi, ↓reduceIte, FunLike.coe_add, Pi.add_apply] <;> ring
        map_smul' := fun c f ↦ by
          rw [RingHom.id_apply, AEEqFun.smul_mk, AEEqFun.mk_eq_mk]
          refine ae_of_all _ fun i ↦ ?_
          by_cases hi : i = 0 <;>
            simp only [T_raw, hi, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] <;>
            ring }
    have hT_eLpNorm : ∀ (f : SimpleFunc (Fin 2) ℂ) (q : ℝ≥0∞),
        eLpNorm (T f) q ν = eLpNorm (T_raw f) q ν := fun f q ↦
      eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
    have h₀ : ∀ f : SimpleFunc (Fin 2) ℂ,
        eLpNorm (T f) ∞ ν ≤ (1 : ℝ≥0) * eLpNorm f 1 ν := fun f ↦ by
      rw [hT_eLpNorm, ENNReal.coe_one, one_mul, eLpNorm_fin2_count_one,
        eLpNorm_exponent_top (measurable_of_finite _).aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun i ↦ ?_)
      by_cases hi : i = 0 <;> simp only [T_raw, hi, ↓reduceIte]
      · exact eNorm_add_le (f 0) (f 1)
      · simpa only [sub_eq_add_neg, eNorm_neg] using eNorm_add_le (f 0) (-f 1)
    let M₁ : ℝ≥0 := (2 : ℝ≥0) ^ (1 / 2 : ℝ)
    have h₁ : ∀ f : SimpleFunc (Fin 2) ℂ, eLpNorm (T f) 2 ν ≤ M₁ * eLpNorm f 2 ν := fun f ↦ by
      rw [hT_eLpNorm, eLpNorm_fin2_count_two, eLpNorm_fin2_count_two]
      have hparC := parallelogram_law_with_norm ℂ (f 0) (f 1)
      have hparE : ‖T_raw f 0‖ₑ ^ (2 : ℝ) + ‖T_raw f 1‖ₑ ^ (2 : ℝ) =
          (2 : ℝ≥0∞) * (‖f 0‖ₑ ^ (2 : ℝ) + ‖f 1‖ₑ ^ (2 : ℝ)) := by
        have h0 : T_raw f 0 = f 0 + f 1 := rfl
        have h1' : T_raw f 1 = f 0 - f 1 := rfl
        rw [h0, h1', ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          Real.rpow_two, Real.rpow_two, Real.rpow_two, Real.rpow_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), hparC,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      rw [hparE, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      exact le_of_eq (by congr 1; simp [M₁, ENNReal.coe_rpow_of_nonneg])
    set θ : ℝ := 2 / r
    have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos two_pos hr.pos, (div_lt_one hr.pos).2 hr2_lt⟩
    have hp_eq : (ENNReal.ofReal r')⁻¹ =
        ENNReal.ofReal (1 - θ) * 1⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
      have hreal : (1 - θ) + θ * (1 / 2) = r'⁻¹ := by
        have h1 := hr.inv_add_inv_eq_one; dsimp only [θ]; field_simp at h1 ⊢; linarith
      rw [← ENNReal.ofReal_inv_of_pos hr.symm.pos, inv_one, mul_one, ← hreal,
        ENNReal.ofReal_add (sub_nonneg.2 hθ.2.le) (by positivity),
        ENNReal.ofReal_mul hθ.1.le, one_div, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    have hq_eq : (ENNReal.ofReal r)⁻¹ =
        ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
      have hreal : θ * (1 / 2) = r⁻¹ := by dsimp only [θ]; ring
      rw [ENNReal.inv_top, mul_zero, zero_add, ← ENNReal.ofReal_inv_of_pos hr.pos, ← hreal,
        ENNReal.ofReal_mul hθ.1.le, one_div, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    let fab : SimpleFunc (Fin 2) ℂ :=
      SimpleFunc.ofFinite fun i ↦ if i = 0 then (a : ℂ) else (b : ℂ)
    have hrt := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := T) (μ := ν) (ν := ν)
      le_top one_le_two hθ hp_eq hq_eq ENNReal.ofReal_ne_top h₀ h₁ fab
    rw [hT_eLpNorm, eLpNorm_fin2_count_ofReal _ hr.pos,
      eLpNorm_fin2_count_ofReal _ hr.symm.pos] at hrt
    have hM_eq : (((1 : ℝ≥0) ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal ((2 : ℝ) ^ (1 / r)) := by
      have hnn : (1 : ℝ≥0) ^ (1 - θ) * M₁ ^ θ = (2 : ℝ≥0) ^ (1 / r) := by
        dsimp only [M₁, θ]; rw [NNReal.one_rpow, one_mul, ← NNReal.rpow_mul]; congr 1; ring
      rw [hnn, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, NNReal.coe_ofNat]
    have hnorm_c : ∀ x : ℝ, (‖(x : ℂ)‖ₑ : ℝ≥0∞) = ENNReal.ofReal ‖x‖ := fun x ↦ by
      rw [← ofReal_norm, Complex.norm_real]
    have hTab0 : T_raw fab 0 = ((a + b : ℝ) : ℂ) := Complex.ofReal_add a b |>.symm
    have hTab1 : T_raw fab 1 = ((a - b : ℝ) : ℂ) := Complex.ofReal_sub a b |>.symm
    have hfab0 : (fab : Fin 2 → ℂ) 0 = (a : ℂ) := rfl
    have hfab1 : (fab : Fin 2 → ℂ) 1 = (b : ℂ) := rfl
    rw [hTab0, hTab1, hfab0, hfab1, hnorm_c, hnorm_c, hnorm_c, hnorm_c, hM_eq,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.pos.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.pos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hr.pos.le),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.symm.pos.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.symm.pos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.2 hr.symm.pos.le),
      ← ENNReal.ofReal_mul (by positivity)] at hrt
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hrt

/-- **Boas's inequality on real inner product spaces**: for any real seminormed inner product space
`H`, `2 ≤ r` with Hölder conjugate `r'`, and `r' ≤ s`, the seminorm `‖·‖` on `H` satisfies the
`(r, s)`-Boas inequality. -/
theorem satisfiesBoasInequality_innerProductSpace_norm {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {r r' s : ℝ} (hr : r.HolderConjugate r') (hr2 : 2 ≤ r)
    (hrs : r' ≤ s) :
    SatisfiesBoasInequality r s (fun x : H ↦ ‖x‖) := by
  suffices hsharp : SatisfiesBoasInequality r r' (fun x : H ↦ ‖x‖) from
    hsharp.mono_right hr.symm.pos hrs
  have hr'2 : r' ≤ 2 := by
    have hinv : r⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ hr.pos two_pos).2 hr2
    have hr'inv : (2 : ℝ)⁻¹ ≤ r'⁻¹ := by
      linarith [hr.inv_add_inv_eq_one, show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num]
    exact (inv_le_inv₀ two_pos hr.symm.pos).1 hr'inv
  have hR := satisfiesBoasInequality_real_norm hr hr2 le_rfl
  let fstHom : ℝ × ℝ →+ ℝ := { toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let sndHom : ℝ × ℝ →+ ℝ := { toFun := Prod.snd, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let J₁ : ℝ × ℝ → ℝ := fun p ↦ ‖fstHom p‖
  let J₂ : ℝ × ℝ → ℝ := fun p ↦ ‖sndHom p‖
  have hEuc := (hR.comp_addMonoidHom fstHom).rpow_add_rpow hr.symm.pos hr'2 hr2
    (hR.comp_addMonoidHom sndHom)
  refine ⟨fun u ↦ norm_nonneg u, fun u v ↦ ?_⟩
  rcases (norm_nonneg u).eq_or_lt with hu0 | hu
  · have huv1 : ‖u + v‖ = ‖v‖ := le_antisymm (by linarith [norm_add_le u v])
      (by have h := norm_sub_le (u + v) u; rw [add_sub_cancel_left] at h; linarith)
    have huv2 : ‖u - v‖ = ‖v‖ := le_antisymm (by linarith [norm_sub_le u v])
      (by have h := norm_add_le (v - u) u; rw [sub_add_cancel, norm_sub_rev] at h; linarith)
    have hexp_s : 1 - 1 / r' = 1 / r := by linarith [hr.one_div_add_one_div]
    dsimp only
    rw [huv1, huv2, ← hu0, Real.zero_rpow hr.symm.pos.ne', zero_add, hexp_s, ← two_mul,
      Real.mul_rpow zero_le_two (by positivity),
      ← Real.rpow_mul (norm_nonneg v), mul_one_div_cancel hr.pos.ne',
      ← Real.rpow_mul (norm_nonneg v), mul_one_div_cancel hr.symm.pos.ne']
  · set a₁ : ℝ := ‖u‖
    set e₁ : H := a₁⁻¹ • u
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu.le), inv_mul_cancel₀ hu.ne']
    have hu_eq : a₁ • e₁ = u := smul_inv_smul₀ hu.ne' u
    set b₁ : ℝ := inner ℝ e₁ v
    set w : H := v - b₁ • e₁
    set b₂ : ℝ := ‖w‖
    have horth : inner ℝ e₁ w = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_mul_norm, he₁_norm]; ring
    have hv_eq : v = b₁ • e₁ + w := (add_sub_cancel _ _).symm
    have hpyth : ∀ c d : ℝ,
        ‖c • e₁ + d • w‖ = (‖c‖ ^ (2 : ℝ) + ‖d * b₂‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun c d ↦ by
      have ho : inner ℝ (c • e₁) (d • w) = 0 := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth, mul_zero, mul_zero]
      have hsq : ‖c • e₁ + d • w‖ ^ 2 = c ^ 2 + (d * b₂) ^ 2 := by
        have hp := norm_add_sq_real (c • e₁) (d • w)
        rw [ho, mul_zero, add_zero, norm_smul c e₁, norm_smul d w, he₁_norm, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs] at hp
        rw [mul_pow]
        exact hp
      calc ‖c • e₁ + d • w‖ = (‖c • e₁ + d • w‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel two_ne_zero, Real.rpow_one]
        _ = (‖c‖ ^ (2 : ℝ) + ‖d * b₂‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, hsq]
    have hnorm_u : ‖u‖ = (J₁ (a₁, 0) ^ (2 : ℝ) + J₂ (a₁, 0) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      simpa [hu_eq, J₁, J₂, fstHom, sndHom] using hpyth a₁ 0
    have hnorm_v : ‖v‖ = (J₁ (b₁, b₂) ^ (2 : ℝ) + J₂ (b₁, b₂) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      simpa [hv_eq, J₁, J₂, fstHom, sndHom] using hpyth b₁ 1
    have hnorm_add : ‖u + v‖ = (J₁ ((a₁, 0) + (b₁, b₂)) ^ (2 : ℝ) +
        J₂ ((a₁, 0) + (b₁, b₂)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 : u + v = (a₁ + b₁) • e₁ + (1 : ℝ) • w := by
        rw [← hu_eq, hv_eq, add_smul, one_smul]; abel
      simpa [h1, J₁, J₂, fstHom, sndHom] using hpyth (a₁ + b₁) 1
    have hnorm_sub : ‖u - v‖ = (J₁ ((a₁, 0) - (b₁, b₂)) ^ (2 : ℝ) +
        J₂ ((a₁, 0) - (b₁, b₂)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 : u - v = (a₁ - b₁) • e₁ + (-1 : ℝ) • w := by
        rw [← hu_eq, hv_eq, sub_smul, neg_one_smul]; abel
      simpa [h1, J₁, J₂, fstHom, sndHom] using hpyth (a₁ - b₁) (-1)
    have hEuc' : (((J₁ ((a₁, 0) + (b₁, b₂)) ^ (2 : ℝ) +
          J₂ ((a₁, 0) + (b₁, b₂)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ r +
        ((J₁ ((a₁, 0) - (b₁, b₂)) ^ (2 : ℝ) +
          J₂ ((a₁, 0) - (b₁, b₂)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ r) ^ (1 / r) ≤
        (2 : ℝ) ^ (1 - 1 / r') *
          (((J₁ (a₁, 0) ^ (2 : ℝ) + J₂ (a₁, 0) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ r' +
            ((J₁ (b₁, b₂) ^ (2 : ℝ) + J₂ (b₁, b₂) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ r') ^ (1 / r') :=
      hEuc.2 (a₁, 0) (b₁, b₂)
    rwa [← hnorm_add, ← hnorm_sub, ← hnorm_u, ← hnorm_v] at hEuc'

end BoasHilbertLp

end Convex

namespace MeasureTheory.Lp

/-- **Boas's `(r, s)`-inequality on Hilbert-valued `L^p` spaces** (`[Boas 1940, Theorem 1]`):
for any measure space `(α, μ)`, any real normed inner product space `H` (including `ℝ` and
`EuclideanSpace ℝ (Fin d)`), `p ≠ ∞`, and exponents `r.HolderConjugate r'` with
`r' ≤ p.toReal ≤ r` and `r' ≤ s`, the norm on `Lp H p μ` satisfies `SatisfiesBoasInequality r s`. -/
theorem satisfiesBoasInequality_norm {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p : ℝ≥0∞} (hp_top : p ≠ ∞)
    {r r' s : ℝ} (hr : r.HolderConjugate r') (hrp : r' ≤ p.toReal) (hpr : p.toReal ≤ r)
    (hrs : r' ≤ s) :
    Convex.SatisfiesBoasInequality r s (fun f : Lp H p μ ↦ ‖f‖) := by
  have hr2 : 2 ≤ r := by
    have hinv : 1 / r ≤ 1 / r' := one_div_le_one_div_of_le hr.symm.pos (hrp.trans hpr)
    have hsum : 2 / r ≤ 1 := by
      linarith [hr.one_div_add_one_div, show 2 / r = 1 / r + 1 / r by ring]
    exact (div_le_one hr.pos).1 hsum
  have hH := Convex.satisfiesBoasInequality_innerProductSpace_norm (H := H) hr hr2 le_rfl
  exact (satisfiesBoasInequality_norm_of_norm hp_top hr.symm.pos hrp hpr hH).mono_right
    hr.symm.pos hrs

end MeasureTheory.Lp

namespace Convex

section BoasLpRealExponents

/-- **Boas's `(r, s)`-inequality on `Lp H (ENNReal.ofReal p) μ`** (`[Boas 1940, Theorem 1]`) for
real exponent `p : ℝ` with `r.HolderConjugate r'`, `r' ≤ p ≤ r`, and `r' ≤ s` (in particular
whenever `r' ≤ s ≤ p ≤ r`). -/
theorem satisfiesBoasInequality_lp_ofReal_norm {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p r r' s : ℝ} (hr : r.HolderConjugate r')
    (hrp : r' ≤ p) (hpr : p ≤ r) (hrs : r' ≤ s) :
    SatisfiesBoasInequality r s (fun f : Lp H (ENNReal.ofReal p) μ ↦ ‖f‖) := by
  have htoReal : (ENNReal.ofReal p).toReal = p :=
    ENNReal.toReal_ofReal (hr.symm.pos.trans_le hrp).le
  exact MeasureTheory.Lp.satisfiesBoasInequality_norm ENNReal.ofReal_ne_top hr
    (htoReal.symm ▸ hrp) (htoReal.symm ▸ hpr) hrs

/-- Explicit conjugate-ratio form of `Convex.satisfiesBoasInequality_lp_ofReal_norm`: for `1 < r`,
`r / (r - 1) ≤ p ≤ r`, and `r / (r - 1) ≤ s`, the norm on `Lp H (ENNReal.ofReal p) μ` satisfies
`SatisfiesBoasInequality r s`. -/
theorem satisfiesBoasInequality_lp_ofReal_norm_of_div {α H : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p r s : ℝ} (hr : 1 < r)
    (hrp : r / (r - 1) ≤ p) (hpr : p ≤ r) (hrs : r / (r - 1) ≤ s) :
    SatisfiesBoasInequality r s (fun f : Lp H (ENNReal.ofReal p) μ ↦ ‖f‖) :=
  satisfiesBoasInequality_lp_ofReal_norm (.conjExponent hr) hrp hpr hrs

end BoasLpRealExponents

/-! ### 6. Concrete nontrivial witnesses and sharpness refutations -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` (`Nontrivial`): the Euclidean norm satisfies the
`(2, 2)`-Boas inequality. -/
theorem satisfiesBoasInequality_two_two_euclidean_fin_two :
    SatisfiesBoasInequality 2 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) :=
  satisfiesBoasInequality_innerProductSpace_norm
    (by rw [Real.holderConjugate_iff]; norm_num) le_rfl le_rfl

/-- Concrete Zălinescu modulus witness on `EuclideanSpace ℝ (Fin 2)` at `t = 2`: `g s = s ^ 2 / 4`
is continuous, nonnegative, and strictly increasing on `[0, 2]` with `g 0 = 0`, and satisfies
Zălinescu's quadratic midpoint inequality on `EuclideanSpace ℝ (Fin 2)`. -/
theorem zalinescu_sq_euclidean_fin_two_witness :
    let g : ℝ → ℝ := fun s ↦ s ^ 2 / 4
    ContinuousOn g (Set.Icc 0 2) ∧ StrictMonoOn g (Set.Icc 0 2) ∧ g 0 = 0 ∧
      (∀ s ∈ Set.Icc 0 2, 0 ≤ g s) ∧
      ∀ x y : EuclideanSpace ℝ (Fin 2),
        ‖(1 / 2 : ℝ) • (x + y)‖ ^ (2 : ℝ) +
          max ‖x‖ ‖y‖ ^ (2 : ℝ) * g (‖x - y‖ / max ‖x‖ ‖y‖) ≤
        (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℝ) + (1 / 2 : ℝ) * ‖y‖ ^ (2 : ℝ) := by
  refine ⟨by fun_prop, fun a ha b hb hab ↦ by dsimp only; nlinarith [ha.1, hb.1],
    by norm_num, fun _ _ ↦ by positivity, fun x y ↦ ?_⟩
  dsimp only
  simp only [Real.rpow_two]
  set M := max ‖x‖ ‖y‖
  have hM_nn : 0 ≤ M := le_max_of_le_left (norm_nonneg x)
  rcases hM_nn.eq_or_lt with hM0 | hM
  · have hx0 : ‖x‖ = 0 := le_antisymm ((le_max_left ‖x‖ ‖y‖).trans_eq hM0.symm) (norm_nonneg x)
    have hy0 : ‖y‖ = 0 := le_antisymm ((le_max_right ‖x‖ ‖y‖).trans_eq hM0.symm) (norm_nonneg y)
    have hmid0 : ‖(1 / 2 : ℝ) • (x + y)‖ = 0 :=
      le_antisymm ((norm_half_smul_add_eq x y).trans_le (by linarith [norm_add_le x y]))
        (norm_nonneg _)
    rw [← hM0, hx0, hy0, hmid0]; norm_num
  · have hterm : M ^ 2 * ((‖x - y‖ / M) ^ 2 / 4) = ‖x - y‖ ^ 2 / 4 := by
      field_simp [hM.ne']
    have hmid : ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 = ‖x + y‖ ^ 2 / 4 := by
      rw [norm_half_smul_add_eq]; ring
    linarith [parallelogram_law_with_norm ℝ x y]

/-- Non-Hilbert multi-exponent witness on `Lp (EuclideanSpace ℝ (Fin 2)) (ENNReal.ofReal 3) volume`:
the Bochner `L^3` norm satisfies the `(4, 2)`-Boas inequality (`r' = 4 / 3 ≤ 2 ≤ 3 ≤ 4`). -/
theorem satisfiesBoasInequality_four_two_lp_three_euclidean_fin_two :
    SatisfiesBoasInequality 4 2
      (fun f : Lp (EuclideanSpace ℝ (Fin 2)) (ENNReal.ofReal 3) (volume : Measure ℝ) ↦ ‖f‖) :=
  satisfiesBoasInequality_lp_ofReal_norm_of_div (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Negative witness on `Fin 2 → ℝ` (sup-norm `‖·‖_∞`): for every `r > 0` and every `s : ℝ`, the
supremum norm fails `SatisfiesBoasInequality r s` at `u = ![1, 1]` and `v = ![1, -1]`. -/
theorem not_satisfiesBoasInequality_pi_fin_two {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ¬ SatisfiesBoasInequality r s (fun x : Fin 2 → ℝ ↦ ‖x‖) := by
  intro h
  let u : Fin 2 → ℝ := ![1, 1]
  let v : Fin 2 → ℝ := ![1, -1]
  have hu : ‖u‖ = 1 := by rw [Pi.norm_def]; simp [u, Fin.univ_succ]
  have hv : ‖v‖ = 1 := by rw [Pi.norm_def]; simp [v, Fin.univ_succ]
  have huv_add : ‖u + v‖ = 2 := by rw [Pi.norm_def]; simp [u, v, Fin.univ_succ]; norm_num
  have huv_sub : ‖u - v‖ = 2 := by rw [Pi.norm_def]; simp [u, v, Fin.univ_succ]; norm_num
  have hboas := h.2 u v
  dsimp only at hboas
  rw [hu, hv, huv_add, huv_sub, Real.one_rpow] at hboas
  have hlhs : ((2 : ℝ) ^ r + (2 : ℝ) ^ r) ^ (1 / r) = (2 : ℝ) ^ (1 + 1 / r) := by
    rw [← two_mul, Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul zero_le_two,
      mul_one_div_cancel hr.ne', Real.rpow_add two_pos, Real.rpow_one, mul_comm]
  have hrhs : (2 : ℝ) ^ (1 - 1 / s) * (1 + 1 : ℝ) ^ (1 / s) = 2 := by
    rw [show (1 + 1 : ℝ) = 2 by norm_num, ← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_one]
  rw [hlhs, hrhs] at hboas
  have hgt : (2 : ℝ) < (2 : ℝ) ^ (1 + 1 / r) := by
    conv_lhs => rw [← Real.rpow_one 2]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith [one_div_pos.2 hr])
  linarith

/-- Concrete `(2, 2)` negative witness: `(Fin 2 → ℝ, ‖·‖_∞)` fails `SatisfiesBoasInequality 2 2`. -/
theorem not_satisfiesBoasInequality_two_two_pi_fin_two :
    ¬ SatisfiesBoasInequality 2 2 (fun x : Fin 2 → ℝ ↦ ‖x‖) :=
  not_satisfiesBoasInequality_pi_fin_two two_pos 2

/-- `(Fin 2 → ℝ, ‖·‖_∞)` is not uniformly convex. -/
theorem not_uniformConvexSpace_pi_fin_two : ¬ UniformConvexSpace (Fin 2 → ℝ) := by
  intro _
  obtain ⟨δ, hδ, h⟩ := exists_forall_sphere_dist_add_le_two_sub (Fin 2 → ℝ) two_pos
  let u : Fin 2 → ℝ := ![1, 1]
  let v : Fin 2 → ℝ := ![1, -1]
  have hu : ‖u‖ = 1 := by rw [Pi.norm_def]; simp [u, Fin.univ_succ]
  have hv : ‖v‖ = 1 := by rw [Pi.norm_def]; simp [v, Fin.univ_succ]
  have huv_add : ‖u + v‖ = 2 := by rw [Pi.norm_def]; simp [u, v, Fin.univ_succ]; norm_num
  have huv_sub : ‖u - v‖ = 2 := by rw [Pi.norm_def]; simp [u, v, Fin.univ_succ]; norm_num
  linarith [h hu hv huv_sub.symm.le]

/-- Sharpness of `r' ≤ s` on `ℝ`: for `r.HolderConjugate r'` and `0 < s < r'`, the absolute value
on `ℝ` fails `SatisfiesBoasInequality r s`. -/
theorem not_satisfiesBoasInequality_real_of_lt_holderConjugate {r r' s : ℝ}
    (hr : r.HolderConjugate r') (hs : 0 < s) (hlt : s < r') :
    ¬ SatisfiesBoasInequality r s (fun x : ℝ ↦ ‖x‖) := fun h ↦
  (not_le_of_gt hlt) (h.holderConjugate_le_of_norm hr hs)

end Witnesses

end Convex
