/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.Grid.Polyomino
public import PaperLib.Probability.StatisticalMechanics.IsingLeeYang
public import PaperLib.Probability.StatisticalMechanics.IsingSpecification

import Mathlib.Analysis.Normed.Group.FunctionSeries
import PaperLib.Probability.StatisticalMechanics.DobrushinUniqueness
import PaperLib.Probability.StatisticalMechanics.IsingPeierls
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Dobrushin Uniqueness, GKS Bounds, Peierls Coexistence, and Lee–Yang Bridges

Dobrushin high-temperature uniqueness, finite-volume ferromagnetic Griffiths–Kelly–Sherman (GKS)
inequalities, Peierls spontaneous magnetization and phase coexistence on $\mathbb{Z}^2$, and
finite-volume DLR Lee–Yang complex-partition zero-freeness bridges for the Ising DLR
specifications of `PaperLib.Probability.StatisticalMechanics.IsingSpecification` under standard
Lean axioms.

## Main results

- Dobrushin high-temperature uniqueness:
  `PaperLib.ProbabilityTheory.probTvDist_isingSiteKernel_le`,
  `PaperLib.ProbabilityTheory.isTVQuasilocal_isingSiteKernel`,
  `PaperLib.ProbabilityTheory.dobrushinEntry_isingSiteKernel_le_tanh`,
  `PaperLib.ProbabilityTheory.dobrushinEntry_isingSiteKernel_le`,
  `PaperLib.ProbabilityTheory.satisfiesDobrushin_isingSiteKernel`,
  `PaperLib.ProbabilityTheory.eq_of_isVolDLRCompatible_ising_of_dobrushin`,
  `PaperLib.ProbabilityTheory.eq_of_isVolDLRCompatible_intLatticeGraph_of_tanh_lt_one`.
- Finite-volume GKS bounds:
  `PaperLib.ProbabilityTheory.isingVolKernel_plus_gks_one`,
  `PaperLib.ProbabilityTheory.isingVolKernel_plus_gks_two`,
  `PaperLib.ProbabilityTheory.isingVolKernel_plus_mono_coupling_field`,
  `PaperLib.ProbabilityTheory.abs_integral_isingVolKernel_isingSpinProd_le_plus`,
  `PaperLib.ProbabilityTheory.isingVolKernel_plus_anti_volume`.
- Peierls phase coexistence on $\mathbb{Z}^2$:
  `PaperLib.ProbabilityTheory.exists_phase_coexistence_gridGraphZ2`,
  `PaperLib.ProbabilityTheory.exists_phase_coexistence_intLatticeGraph_two`.
- Lee–Yang DLR bridge:
  `PaperLib.ProbabilityTheory.isingVolKernel_leeYang_partition_zero_free`.

## References

- R. L. Dobrushin (1968), *The Description of a Random Field by Means of Conditional Probabilities
  and Conditions of Its Regularity*, Theory Probab. Appl. 13, 197–224, doi:10.1137/1113026.
- J. Ginibre (1970), *General formulation of Griffiths' inequalities*, Comm. Math. Phys. 16,
  310–328, doi:10.1007/BF01646537.
- T. D. Lee and C. N. Yang (1952), *Statistical Theory of Equations of State and Phase
  Transitions. II. Lattice Gas and Ising Model*, Phys. Rev. 87, 410–419,
  doi:10.1103/PhysRev.87.410.
- H.-O. Georgii (2011), *Gibbs Measures and Phase Transitions*, 2nd ed., Walter de Gruyter,
  doi:10.1515/9783110250329.
- S. Friedli and Y. Velenik (2017), *Statistical Mechanics of Lattice Systems*, Cambridge
  University Press, doi:10.1017/9781316882603.
- B. Simon (1993), *The Statistical Mechanics of Lattice Gases, Volume I*, Princeton University
  Press, doi:10.1515/9781400863433.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Finset Matrix Topology
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

section DobrushinUniquenessIsing

variable {I : Type*}

private lemma probTvDist_bool_eq (μ ν : Measure Bool) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : probTvDist μ ν = |μ.real {true} - ν.real {true}| := by
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine le_antisymm (ciSup_le fun B ↦ ?_) ?_
  · rw [ciSup_pos MeasurableSet.of_discrete]
    by_cases ht : true ∈ B <;> by_cases hf : false ∈ B
    · rw [show B = Set.univ by ext b; cases b <;> simp [ht, hf], probReal_univ, probReal_univ,
        sub_self, abs_zero]; exact abs_nonneg _
    · rw [show B = ({true} : Set Bool) by ext b; cases b <;> simp [ht, hf]]
    · rw [show B = ({true} : Set Bool)ᶜ by ext b; cases b <;> simp [ht, hf],
        measureReal_compl (measurableSet_singleton true),
        measureReal_compl (measurableSet_singleton true), probReal_univ, probReal_univ,
        show (1 - μ.real {true}) - (1 - ν.real {true}) = -(μ.real {true} - ν.real {true}) by ring,
        abs_neg]
    · rw [show B = ∅ by ext b; cases b <;> simp [ht, hf], measureReal_empty, measureReal_empty,
        sub_self, abs_zero]; exact abs_nonneg _
  · have hbdd :
        BddAbove (range fun B : Set Bool ↦ ⨆ (_ : MeasurableSet B), |μ.real B - ν.real B|) :=
      ⟨1, by rintro _ ⟨B, rfl⟩; dsimp only; rw [ciSup_pos MeasurableSet.of_discrete]
             exact (abs_measureReal_sub_le_probTvDist μ ν .of_discrete).trans
               (probTvDist_le_one μ ν)⟩
    have hsup := le_ciSup hbdd {true}; rwa [ciSup_pos (measurableSet_singleton true)] at hsup

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq]; exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).le

private lemma half_abs_tanh_sub_tanh_le {x y t : ℝ} (hxy : |x - y| ≤ 2 * t) :
    (1 / 2 : ℝ) * |Real.tanh x - Real.tanh y| ≤ Real.tanh t := by
  let u := (x + y) / 2; let r := |(x - y) / 2|
  have hr_le : r ≤ t := by
    simpa [r, abs_div] using div_le_div_of_nonneg_right hxy (by norm_num : (0 : ℝ) ≤ 2)
  have hmono : ∀ a b : ℝ, a ≤ b → Real.tanh a ≤ Real.tanh b := fun a b hab ↦ by
    rw [Real.tanh_eq, Real.tanh_eq, div_le_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    have h2 : Real.exp (a + (-b)) ≤ Real.exp (b + (-a)) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_add] at h2; linarith
  -- Step 1: Rewrite `|tanh x - tanh y|` as `tanh (u + r) - tanh (u - r)` for `r ≥ 0`
  have hdiff : |Real.tanh x - Real.tanh y| = Real.tanh (u + r) - Real.tanh (u - r) := by
    rcases le_or_gt 0 ((x - y) / 2) with hd | hd
    · rw [show u + r = x by simp only [r, abs_of_nonneg hd, u]; ring,
        show u - r = y by simp only [r, abs_of_nonneg hd, u]; ring,
        abs_of_nonneg (sub_nonneg.mpr (hmono y x (by linarith)))]
    · rw [show u + r = y by simp only [r, abs_of_neg hd, u]; ring,
        show u - r = x by simp only [r, abs_of_neg hd, u]; ring,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono x y (by linarith)))]
  -- Step 2: Express the difference in terms of `a = exp u`, `b = exp r` and minimize at `a = 1`
  let a := Real.exp u; let b := Real.exp r
  have ha_pos := Real.exp_pos u; have hb_pos := Real.exp_pos r
  have hnum_den : Real.tanh (u + r) - Real.tanh (u - r) =
      2 * (b ^ 2 - b⁻¹ ^ 2) / ((a * b + a⁻¹ * b⁻¹) * (a * b⁻¹ + a⁻¹ * b)) := by
    have ha : Real.exp u = a := rfl; have hb : Real.exp r = b := rfl
    have h1 : Real.exp (u - r) = a * b⁻¹ := by rw [Real.exp_sub, ha, hb, div_eq_mul_inv]
    have h2 : Real.exp (-(u - r)) = a⁻¹ * b := by
      rw [show -(u - r) = (-u) + r by ring, Real.exp_add, Real.exp_neg, ha, hb]
    have h3 : Real.exp (-(u + r)) = a⁻¹ * b⁻¹ := by
      rw [show -(u + r) = (-u) + (-r) by ring, Real.exp_add, Real.exp_neg, Real.exp_neg, ha, hb]
    rw [Real.tanh_eq, Real.tanh_eq, Real.exp_add, ha, hb, h1, h2, h3]
    have hp1 : a * b + a⁻¹ * b⁻¹ ≠ 0 := by dsimp [a, b]; positivity
    have hp2 : a * b⁻¹ + a⁻¹ * b ≠ 0 := by dsimp [a, b]; positivity
    rw [div_sub_div _ _ hp1 hp2]; congr 1
    calc (a * b - a⁻¹ * b⁻¹) * (a * b⁻¹ + a⁻¹ * b) - (a * b + a⁻¹ * b⁻¹) * (a * b⁻¹ - a⁻¹ * b)
      _ = (a * a⁻¹) * (b ^ 2 - b⁻¹ ^ 2) + (a * a⁻¹) * (b ^ 2 - b⁻¹ ^ 2) := by ring
      _ = 2 * (b ^ 2 - b⁻¹ ^ 2) := by rw [mul_inv_cancel₀ ha_pos.ne', one_mul]; ring
  have hden_ge : (b + b⁻¹) ^ 2 ≤ (a * b + a⁻¹ * b⁻¹) * (a * b⁻¹ + a⁻¹ * b) := by
    have hsq := sq_nonneg (a - a⁻¹)
    have hid : (a * b + a⁻¹ * b⁻¹) * (a * b⁻¹ + a⁻¹ * b) - (b + b⁻¹) ^ 2 = (a - a⁻¹) ^ 2 := by
      have ha1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha_pos.ne'
      have hb1 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb_pos.ne'
      calc (a * b + a⁻¹ * b⁻¹) * (a * b⁻¹ + a⁻¹ * b) - (b + b⁻¹) ^ 2
        _ = (b * b⁻¹) * (a ^ 2 + a⁻¹ ^ 2 - 2) + (a * a⁻¹ - 1) * (b ^ 2 + b⁻¹ ^ 2) := by ring
        _ = a ^ 2 + a⁻¹ ^ 2 - 2 * (a * a⁻¹) := by rw [hb1, ha1]; ring
        _ = (a - a⁻¹) ^ 2 := by ring
    linarith
  have hnum_nn : 0 ≤ b ^ 2 - b⁻¹ ^ 2 := by
    have hb1 : 1 ≤ b := Real.one_le_exp (abs_nonneg _)
    rw [sq_sub_sq]; exact mul_nonneg (by positivity)
      (sub_nonneg.mpr ((inv_le_one_of_one_le₀ hb1).trans hb1))
  -- Step 3: Conclude `(1 / 2) * (tanh (u + r) - tanh (u - r)) ≤ tanh r ≤ tanh t`
  have hbound : (1 / 2 : ℝ) * (Real.tanh (u + r) - Real.tanh (u - r)) ≤ Real.tanh r := by
    rw [hnum_den, Real.tanh_eq, Real.exp_neg]
    have hdiv := div_le_div_of_nonneg_left hnum_nn (by positivity : 0 < (b + b⁻¹) ^ 2) hden_ge
    have hfac : (b ^ 2 - b⁻¹ ^ 2) / ((b + b⁻¹) ^ 2) = (b - b⁻¹) / (b + b⁻¹) := by
      rw [inv_eq_one_div b]; field_simp; ring
    rw [mul_div_assoc', ← mul_assoc]; norm_num
    simpa only [← inv_pow] using hdiv.trans_eq hfac
  rw [hdiff]; exact hbound.trans (hmono r t hr_le)

private lemma isingSiteKernel_real_true [Countable I] [DecidableEq I] (β : ℝ) (J : I → I → ℝ)
    (h : I → ℝ) (i : I) (ξ : I → Bool) :
    (isingSiteKernel β J h i ξ).real {true} =
      (1 + Real.tanh (β * isingSiteField J h i ξ)) / 2 := by
  rw [isingSiteKernel_apply, latticeGibbsMeasure_real_apply (fun _ ↦ (Real.exp_pos _).le) {true}]
  simp only [Fintype.sum_bool, isingSpin_true, mul_one, isingSpin_false, mul_neg]
  rw [Set.indicator_of_mem (Set.mem_singleton true),
    Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)), add_zero, Real.tanh_eq]
  have hp := add_pos (Real.exp_pos (β * isingSiteField J h i ξ))
    (Real.exp_pos (-(β * isingSiteField J h i ξ)))
  simp only [isingSpin_true, mul_one]; field_simp [hp.ne']; ring

private lemma probTvDist_isingSiteKernel_le_of_field_diff [Countable I] [DecidableEq I] (β : ℝ)
    (J : I → I → ℝ) (h : I → ℝ) (i : I) {η ζ : I → Bool} {t : ℝ}
    (hdiff : |isingSiteField J h i η - isingSiteField J h i ζ| ≤ 2 * t) :
    probTvDist (isingSiteKernel β J h i η) (isingSiteKernel β J h i ζ) ≤ Real.tanh (|β| * t) := by
  rw [probTvDist_bool_eq, isingSiteKernel_real_true, isingSiteKernel_real_true,
    show |(1 + Real.tanh (β * isingSiteField J h i η)) / 2 -
        (1 + Real.tanh (β * isingSiteField J h i ζ)) / 2| = (1 / 2 : ℝ) *
        |Real.tanh (β * isingSiteField J h i η) - Real.tanh (β * isingSiteField J h i ζ)| by
      rw [show (1 + Real.tanh (β * isingSiteField J h i η)) / 2 -
          (1 + Real.tanh (β * isingSiteField J h i ζ)) / 2 = (1 / 2 : ℝ) *
          (Real.tanh (β * isingSiteField J h i η) - Real.tanh (β * isingSiteField J h i ζ)) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]]
  refine half_abs_tanh_sub_tanh_le ?_
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg β)).trans_eq (by ring)

private lemma summable_isingSiteField_term [DecidableEq I] {J : I → I → ℝ}
    (hJ_summ : ∀ i, Summable fun k ↦ |J i k|) (i : I) (ξ : I → Bool) :
    Summable (fun k : I ↦ if k = i then 0 else J i k * isingSpin (ξ k)) :=
  Summable.of_norm_bounded (hJ_summ i) fun k ↦ by
    by_cases hki : k = i <;> simp [hki, Real.norm_eq_abs, abs_isingSpin]

/-- Total-variation sensitivity bound for `isingSiteKernel`: changing boundary spin $j$ alters
$\pi_i$ by at most $\tanh(|\beta|\,|J_{i, j}|)$ in normalized total variation. -/
theorem probTvDist_isingSiteKernel_le [Countable I] [DecidableEq I] (β : ℝ) {J : I → I → ℝ}
    (hJ_summ : ∀ i, Summable (fun k ↦ |J i k|)) (h : I → ℝ) {i j : I}
    {η ζ : I → Bool} (heq : ∀ k, k ≠ j → η k = ζ k) :
    probTvDist (isingSiteKernel β J h i η) (isingSiteKernel β J h i ζ) ≤
      Real.tanh (|β| * |J i j|) := by
  refine probTvDist_isingSiteKernel_le_of_field_diff β J h i ?_
  have hs := summable_isingSiteField_term hJ_summ i
  rw [isingSiteField_apply, isingSiteField_apply, add_sub_add_left_eq_sub,
    ← (hs η).tsum_sub (hs ζ), tsum_eq_single j]
  · by_cases hji : j = i
    · simp [hji, abs_nonneg]
    · simp only [hji, ↓reduceIte, ← mul_sub, abs_mul]
      have h2 : |isingSpin (η j) - isingSpin (ζ j)| ≤ 2 := by cases η j <;> cases ζ j <;> norm_num
      exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (by ring)
  · intro k hkj; by_cases hki : k = i <;> simp [hki, heq k hkj]

/-- Every single-site Ising kernel with absolutely summable interaction is total-variation
quasilocal (`IsTVQuasilocal`) at all inverse temperatures $\beta \in \mathbb{R}$. -/
theorem isTVQuasilocal_isingSiteKernel [Countable I] [DecidableEq I] (β : ℝ) {J : I → I → ℝ}
    (hJ_summ : ∀ i, Summable (fun j ↦ |J i j|)) (h : I → ℝ) :
    IsTVQuasilocal (isingSiteKernel β J h) := by
  rw [isTVQuasilocal_iff]; intro i ε hε
  obtain ⟨W, hW⟩ : ∃ W : Finset I, |β| * ∑' j : ↥(W : Set I)ᶜ, |J i j| ≤ ε := by
    obtain ⟨W, hW⟩ := Metric.tendsto_atTop.mp ((hJ_summ i).hasSum) (ε / (|β| + 1))
      (div_pos hε (by positivity))
    have hdist := hW W le_rfl; rw [Real.dist_eq] at hdist
    have hcompl : ∑' j : ↥(W : Set I)ᶜ, |J i j| ≤ ε / (|β| + 1) := by
      linarith [(hJ_summ i).sum_add_tsum_compl (s := W), (abs_lt.mp hdist).1]
    refine ⟨W, (mul_le_mul (by linarith : |β| ≤ |β| + 1) hcompl
      (tsum_nonneg fun _ ↦ abs_nonneg _) (by positivity)).trans_eq ?_⟩
    field_simp [show |β| + 1 ≠ 0 by positivity]
  refine ⟨W, fun η ζ heq ↦ ?_⟩
  have ht_nn : 0 ≤ ∑' j : ↥(W : Set I)ᶜ, |J i j| := tsum_nonneg fun _ ↦ abs_nonneg _
  refine (probTvDist_isingSiteKernel_le_of_field_diff β J h i ?_).trans
    ((Real.tanh_le_self (mul_nonneg (abs_nonneg β) ht_nn)).trans hW)
  have hs := summable_isingSiteField_term hJ_summ i
  have hdiff := (hs η).sub (hs ζ)
  rw [isingSiteField_apply, isingSiteField_apply, add_sub_add_left_eq_sub,
    ← (hs η).tsum_sub (hs ζ), ← hdiff.sum_add_tsum_compl (s := W),
    Finset.sum_eq_zero (fun j hj ↦ by by_cases hji : j = i <;> simp [hji, heq j hj]),
    zero_add, ← Real.norm_eq_abs, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (hdiff.subtype _).norm).trans
    ((hdiff.subtype _).norm.tsum_le_tsum (fun j ↦ ?_) (((hJ_summ i).subtype _).mul_left 2))
  simp only [Function.comp_apply, Real.norm_eq_abs]
  by_cases hji : j.1 = i
  · simp only [hji, ↓reduceIte, sub_self, abs_zero]; positivity
  · simp only [hji, ↓reduceIte, ← mul_sub, abs_mul]
    have h2 : |isingSpin (η j.1) - isingSpin (ζ j.1)| ≤ 2 := by
      cases η j.1 <;> cases ζ j.1 <;> norm_num
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (by ring)

/-- **Ising Dobrushin matrix bound (hyperbolic tangent form)**:
$C_{i, j}(\pi^{\beta, J, h}) \le \tanh(|\beta|\,|J_{i, j}|)$. -/
theorem dobrushinEntry_isingSiteKernel_le_tanh [Countable I] [DecidableEq I] (β : ℝ)
    {J : I → I → ℝ} (hJ_summ : ∀ i, Summable (fun k ↦ |J i k|)) (h : I → ℝ) (i j : I) :
    dobrushinEntry (isingSiteKernel β J h) i j ≤ Real.tanh (|β| * |J i j|) := by
  rw [dobrushinEntry_def]
  exact dobrushinEntryOn_le_of_forall
    (tanh_nonneg_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    fun _ _ _ _ heq ↦ probTvDist_isingSiteKernel_le β hJ_summ h heq

/-- **Ising Dobrushin matrix bound (linear form)**:
$C_{i, j}(\pi^{\beta, J, h}) \le |\beta|\,|J_{i, j}|$. -/
theorem dobrushinEntry_isingSiteKernel_le [Countable I] [DecidableEq I] (β : ℝ)
    {J : I → I → ℝ} (hJ_summ : ∀ i, Summable (fun k ↦ |J i k|)) (h : I → ℝ) (i j : I) :
    dobrushinEntry (isingSiteKernel β J h) i j ≤ |β| * |J i j| :=
  (dobrushinEntry_isingSiteKernel_le_tanh β hJ_summ h i j).trans
    (Real.tanh_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)))

/-- Under Dobrushin's high-temperature condition $\sup_i \sum_j \tanh(|\beta|\,|J_{i, j}|) < 1$,
`isingSiteKernel β J h` satisfies `SatisfiesDobrushin`. -/
theorem satisfiesDobrushin_isingSiteKernel [Countable I] [DecidableEq I] (β : ℝ)
    {J : I → I → ℝ} (hJ_summ : ∀ i, Summable (fun k ↦ |J i k|)) (h : I → ℝ)
    (hdob : ∃ c < 1, ∀ i, ∑' j, Real.tanh (|β| * |J i j|) ≤ c) :
    SatisfiesDobrushin (isingSiteKernel β J h) := by
  rw [satisfiesDobrushin_iff]; obtain ⟨c, hc, hrow⟩ := hdob
  have hsumm_c (i : I) : Summable (dobrushinEntry (isingSiteKernel β J h) i) :=
    Summable.of_nonneg_of_le (fun j ↦ dobrushinEntry_nonneg _ i j)
      (fun j ↦ dobrushinEntry_isingSiteKernel_le β hJ_summ h i j) ((hJ_summ i).mul_left |β|)
  refine ⟨hsumm_c, c, hc, fun i ↦ ((hsumm_c i).tsum_le_tsum
    (fun j ↦ dobrushinEntry_isingSiteKernel_le_tanh β hJ_summ h i j)
    (Summable.of_nonneg_of_le
      (fun j ↦ tanh_nonneg_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
      (fun j ↦ Real.tanh_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
      ((hJ_summ i).mul_left |β|))).trans (hrow i)⟩

/-- **Ising Dobrushin Uniqueness Theorem**: if $\sup_i \sum_j \tanh(|\beta|\,|J_{i, j}|) < 1$, any
two `IsVolDLRCompatible` Ising Gibbs probability measures coincide. -/
theorem eq_of_isVolDLRCompatible_ising_of_dobrushin [Countable I] [DecidableEq I] (β : ℝ)
    {J : I → I → ℝ} (hJ_summ : ∀ i, Summable (fun k ↦ |J i k|)) (h : I → ℝ)
    (hdob : ∃ c < 1, ∀ i, ∑' j, Real.tanh (|β| * |J i j|) ≤ c)
    {Q₁ Q₂ : Measure (I → Bool)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsVolDLRCompatible (isingVolKernel β J h) Q₁)
    (hQ₂ : IsVolDLRCompatible (isingVolKernel β J h) Q₂) : Q₁ = Q₂ := by
  have hind : inducedSiteKernel (isingVolKernel β J h) = isingSiteKernel β J h :=
    funext fun i ↦ inducedSiteKernel_isingVolKernel_eq β J h i
  refine eq_of_isVolDLRCompatible_of_satisfiesDobrushin
    (isBoundaryOnlyVolKernel_isingVolKernel β J h) ?_ ?_ hQ₁ hQ₂ <;> rw [hind]
  · exact isTVQuasilocal_isingSiteKernel β hJ_summ h
  · exact satisfiesDobrushin_isingSiteKernel β hJ_summ h hdob

private lemma tsum_tanh_intLatticeGraph (d : ℕ) (β : ℝ) (x : Fin d → ℤ) :
    (∑' y : Fin d → ℤ,
        Real.tanh (|β| * |graphAdjInteraction (SimpleGraph.intLatticeGraph d) x y|)) =
      2 * (d : ℝ) * Real.tanh |β| := by
  rw [show (∑' y : Fin d → ℤ,
        Real.tanh (|β| * |graphAdjInteraction (SimpleGraph.intLatticeGraph d) x y|)) =
      ∑ _ ∈ SimpleGraph.intLatticeNeighbors x, Real.tanh |β| by
    rw [tsum_eq_sum (s := SimpleGraph.intLatticeNeighbors x)]
    · exact Finset.sum_congr rfl fun y hy ↦ by
        rw [graphAdjInteraction_apply, ite_eq_left (SimpleGraph.mem_intLatticeNeighbors.mp hy)]
        simp
    · intro y hy; rw [graphAdjInteraction_apply,
        ite_eq_right (mt SimpleGraph.mem_intLatticeNeighbors.mpr hy)]; simp,
    Finset.sum_const, SimpleGraph.card_intLatticeNeighbors, nsmul_eq_mul]
  push_cast; rfl

/-- **Lattice Ising Dobrushin Uniqueness on $\mathbb{Z}^d$**: if $2 d \tanh |\beta| < 1$, then
the `SimpleGraph.intLatticeGraph d` Ising specification admits at most one `IsVolDLRCompatible`
Gibbs probability measure. -/
theorem eq_of_isVolDLRCompatible_intLatticeGraph_of_tanh_lt_one (d : ℕ) (β : ℝ)
    (hβ : 2 * (d : ℝ) * Real.tanh |β| < 1) (h : (Fin d → ℤ) → ℝ)
    {Q₁ Q₂ : Measure ((Fin d → ℤ) → Bool)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsVolDLRCompatible
      (isingVolKernel β (graphAdjInteraction (SimpleGraph.intLatticeGraph d)) h) Q₁)
    (hQ₂ : IsVolDLRCompatible
      (isingVolKernel β (graphAdjInteraction (SimpleGraph.intLatticeGraph d)) h) Q₂) : Q₁ = Q₂ :=
  eq_of_isVolDLRCompatible_ising_of_dobrushin β
    (graphAdjInteraction_summable_of_locallyFinite (SimpleGraph.intLatticeGraph d)) h
    ⟨2 * (d : ℝ) * Real.tanh |β|, hβ, fun x ↦ (tsum_tanh_intLatticeGraph d β x).le⟩ hQ₁ hQ₂

end DobrushinUniquenessIsing

section GKSBoxes

variable {I : Type*}

private def xorSpin (a b : Bool) : Bool := (a == b)

private lemma isingSpin_xorSpin (a b : Bool) :
    isingSpin (xorSpin a b) = isingSpin a * isingSpin b := by
      cases a <;> cases b <;> norm_num [xorSpin]

private def xorSpinPerm {V : Type*} (σ : V → Bool) : (V → Bool) ≃ (V → Bool) where
  toFun u x := xorSpin (σ x) (u x)
  invFun u x := xorSpin (σ x) (u x)
  left_inv u := funext fun x ↦ by dsimp only [xorSpin]; cases σ x <;> cases u x <;> rfl
  right_inv u := funext fun x ↦ by dsimp only [xorSpin]; cases σ x <;> cases u x <;> rfl

private lemma isingBoltzmannWeight_mul_xorSpin {V : Type*} [Fintype V] (β : ℝ)
    (J : Matrix V V ℝ) (h₁ h₂ : V → ℝ) (σ u : V → Bool) :
    isingBoltzmannWeight β J h₁ σ *
        isingBoltzmannWeight β J h₂ (fun x ↦ xorSpin (σ x) (u x)) =
      isingBoltzmannWeight β
        (Matrix.of fun i j ↦ J i j + J i j * (isingSpin (u i) * isingSpin (u j)))
        (fun i ↦ h₁ i + h₂ i * isingSpin (u i)) σ := by
  simp only [isingBoltzmannWeight_def, isingHamiltonian_def, ← Real.exp_add, Matrix.of_apply,
    isingSpin_xorSpin]; congr 1
  rw [show (∑ i : V, ∑ j : V, (J i j + J i j * (isingSpin (u i) * isingSpin (u j))) *
        isingSpin (σ i) * isingSpin (σ j)) =
      (∑ i : V, ∑ j : V, J i j * isingSpin (σ i) * isingSpin (σ j)) +
        ∑ i : V, ∑ j : V, J i j * (isingSpin (σ i) * isingSpin (u i)) *
          (isingSpin (σ j) * isingSpin (u j)) by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (∑ i : V, (h₁ i + h₂ i * isingSpin (u i)) * isingSpin (σ i)) =
      (∑ i : V, h₁ i * isingSpin (σ i)) +
        ∑ i : V, h₂ i * (isingSpin (σ i) * isingSpin (u i)) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

private lemma abs_isingExpect_isingSpinProd_le_of_abs_le {V : Type*} [Fintype V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) {h h' : V → ℝ}
    (hh : ∀ x, |h' x| ≤ h x) (B : Finset V) :
    |isingExpect β J h' (isingSpinProd B)| ≤ isingExpect β J h (isingSpinProd B) := by
  classical
  have hsmul : ∀ s : ℝ, |s| ≤ 1 →
      0 ≤ isingExpect β J h (isingSpinProd B) + s * isingExpect β J h' (isingSpinProd B) := by
    intro s hs
    rw [show isingExpect β J h (isingSpinProd B) + s * isingExpect β J h' (isingSpinProd B) =
        (∑ σ : V → Bool, ∑ τ : V → Bool, isingBoltzmannWeight β J h σ *
            isingBoltzmannWeight β J h' τ * (isingSpinProd B σ + s * isingSpinProd B τ)) /
          (isingPartition β J h * isingPartition β J h') by
      rw [isingExpect_eq_sum, isingExpect_eq_sum, mul_div_assoc',
        div_add_div _ _ (isingPartition_pos β J h).ne' (isingPartition_pos β J h').ne',
        isingPartition_def, isingPartition_def,
        Subsingleton.elim (Fintype.ofFinite (V → Bool)) inferInstance]
      congr 1; simp only [Finset.sum_mul, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun σ _ ↦ by ring]
    refine div_nonneg ?_ (mul_pos (isingPartition_pos β J h) (isingPartition_pos β J h')).le
    rw [show (∑ σ : V → Bool, ∑ τ : V → Bool, isingBoltzmannWeight β J h σ *
          isingBoltzmannWeight β J h' τ * (isingSpinProd B σ + s * isingSpinProd B τ)) =
        ∑ u : V → Bool, (1 + s * isingSpinProd B u) * ∑ σ : V → Bool, isingSpinProd B σ *
          isingBoltzmannWeight β
            (Matrix.of fun i j ↦ J i j + J i j * (isingSpin (u i) * isingSpin (u j)))
            (fun i ↦ h i + h' i * isingSpin (u i)) σ by
      trans (∑ σ : V → Bool, ∑ u : V → Bool, (1 + s * isingSpinProd B u) * (isingSpinProd B σ *
          isingBoltzmannWeight β
            (Matrix.of fun i j ↦ J i j + J i j * (isingSpin (u i) * isingSpin (u j)))
            (fun i ↦ h i + h' i * isingSpin (u i)) σ))
      · refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← Equiv.sum_comp (xorSpinPerm σ)]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hpx : isingSpinProd B (fun x ↦ xorSpin (σ x) (u x)) =
            isingSpinProd B σ * isingSpinProd B u := by
          simp only [isingSpinProd_def, isingSpin_xorSpin, Finset.prod_mul_distrib]
        change isingBoltzmannWeight β J h σ *
            isingBoltzmannWeight β J h' (fun x ↦ xorSpin (σ x) (u x)) *
            (isingSpinProd B σ + s * isingSpinProd B (fun x ↦ xorSpin (σ x) (u x))) = _
        rw [isingBoltzmannWeight_mul_xorSpin, hpx]; ring
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]]
    refine Finset.sum_nonneg fun u _ ↦ mul_nonneg ?_ ?_
    · have hsb : |s * isingSpinProd B u| ≤ 1 := by
        rw [abs_mul, abs_isingSpinProd, mul_one]; exact hs
      linarith [neg_abs_le (s * isingSpinProd B u)]
    · convert sum_isingSpinProd_mul_isingBoltzmannWeight_nonneg hβ ?_ ?_ B
      · intro i j hij; simp only [Matrix.of_apply]
        have habs : |J i j * (isingSpin (u i) * isingSpin (u j))| = J i j := by
          rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one,
            abs_of_nonneg (hJ i j hij)]
        linarith [neg_abs_le (J i j * (isingSpin (u i) * isingSpin (u j)))]
      · intro x; have habs : |h' x * isingSpin (u x)| = |h' x| := by
          rw [abs_mul, abs_isingSpin, mul_one]
        linarith [neg_abs_le (h' x * isingSpin (u x)), hh x]
  rw [abs_le]
  exact ⟨by linarith [hsmul 1 (by norm_num)], by linarith [hsmul (-1) (by norm_num)]⟩

private lemma isingSpinProd_spliceExtend_eq_mul [DecidableEq I] (Λ A : Finset I)
    (σ : Λ → Bool) (ξ : I → Bool) :
    isingSpinProd A (spliceExtend Λ σ ξ) =
      (∏ v ∈ A.filter (· ∉ Λ), isingSpin (ξ v)) * isingSpinProd (A.subtype (· ∈ Λ)) σ := by
  rw [isingSpinProd_def, ← Finset.prod_filter_mul_prod_filter_not A (· ∈ Λ), mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun v hv ↦ by
      rw [spliceExtend_of_notMem _ _ (Finset.mem_filter.mp hv).2]
  · rw [isingSpinProd_def]
    exact Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun i hi ↦ Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i hi ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hi, i.2⟩, rfl⟩)
      fun i hi ↦ congrArg isingSpin (spliceExtend_of_mem _ _ (Finset.mem_filter.mp hi).2)

private lemma isingSpinProd_spliceExtend_true [DecidableEq I] (Λ A : Finset I) (σ : Λ → Bool) :
    isingSpinProd A (spliceExtend Λ σ (fun _ ↦ true)) = isingSpinProd (A.subtype (· ∈ Λ)) σ := by
  rw [isingSpinProd_spliceExtend_eq_mul]; simp [Finset.prod_const_one]

private lemma isingVolEffField_plus_nonneg [DecidableEq I] {J : I → I → ℝ}
    (hJ : ∀ i j, i ≠ j → 0 ≤ J i j) {h : I → ℝ} (hh : ∀ x, 0 ≤ h x) (Λ : Finset I) (u : Λ) :
    0 ≤ isingVolEffField J h Λ (fun _ ↦ true) u := by
  rw [isingVolEffField_apply]; refine add_nonneg (hh u.1) (tsum_nonneg fun v ↦ ?_)
  if hv : v ∈ Λ then simp [hv]
  else
    simp only [hv, ↓reduceIte, isingSpin_true, mul_one]
    exact hJ u.1 v fun heq ↦ hv (heq ▸ u.2)

private lemma abs_isingVolEffField_le_plus [DecidableEq I] {J : I → I → ℝ}
    (hJ_summ : ∀ i, Summable fun j ↦ |J i j|) (hJ : ∀ i j, i ≠ j → 0 ≤ J i j)
    {h : I → ℝ} (hh : ∀ x, 0 ≤ h x) (Λ : Finset I) (ξ : I → Bool) (u : Λ) :
    |isingVolEffField J h Λ ξ u| ≤ isingVolEffField J h Λ (fun _ ↦ true) u := by
  rw [isingVolEffField_apply, isingVolEffField_apply]
  have hs1 : Summable (fun v : I ↦ if v ∈ Λ then 0 else J u.1 v * isingSpin (ξ v)) :=
    Summable.of_norm_bounded (hJ_summ u.1) fun v ↦ by
      by_cases hv : v ∈ Λ <;> simp [hv, Real.norm_eq_abs, abs_isingSpin]
  have hs2 : Summable (fun v : I ↦ if v ∈ Λ then (0 : ℝ) else J u.1 v) :=
    Summable.of_norm_bounded (hJ_summ u.1) fun v ↦ by
      by_cases hv : v ∈ Λ <;> simp [hv, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg (hh u.1))) ?_)
  rw [← Real.norm_eq_abs]; simp only [isingSpin_true, mul_one]
  refine (norm_tsum_le_tsum_norm hs1.norm).trans (hs1.norm.tsum_le_tsum (fun v ↦ ?_) hs2)
  rw [Real.norm_eq_abs]; by_cases hv : v ∈ Λ
  · simp [hv]
  · simp [hv, abs_mul, abs_isingSpin, abs_of_nonneg (hJ u.1 v (fun heq ↦ hv (heq ▸ u.2)))]

/-- **Finite-volume GKS-I inequality** under all-plus boundary conditions: for $\beta \ge 0$,
ferromagnetic couplings $J$, and nonnegative external field $h \ge 0$, every multi-spin
expectation $\langle \sigma_A \rangle_{\Lambda}^+$ is nonnegative. -/
theorem isingVolKernel_plus_gks_one [Countable I] [DecidableEq I] {β : ℝ} (hβ : 0 ≤ β)
    {J : I → I → ℝ} (hJ : ∀ i j, i ≠ j → 0 ≤ J i j) {h : I → ℝ} (hh : ∀ x, 0 ≤ h x)
    (Λ A : Finset I) : 0 ≤ ∫ ω, isingSpinProd A ω ∂(isingVolKernel β J h Λ (fun _ ↦ true)) := by
  rw [integral_isingVolKernel_eq_isingExpect]; simp_rw [isingSpinProd_spliceExtend_true]
  exact isingExpect_isingSpinProd_nonneg hβ (fun u v huv ↦ hJ u.1 v.1 (Subtype.coe_ne_coe.mpr huv))
    (isingVolEffField_plus_nonneg hJ hh Λ) _

/-- **Finite-volume GKS-II inequality** under all-plus boundary conditions: for $\beta \ge 0$,
ferromagnetic $J$, and $h \ge 0$, any two multi-spin observables $\sigma_A$ and $\sigma_B$ have
nonnegative covariance under `isingVolKernel β J h Λ (fun _ ↦ true)`. -/
theorem isingVolKernel_plus_gks_two [Countable I] [DecidableEq I] {β : ℝ} (hβ : 0 ≤ β)
    {J : I → I → ℝ} (hJ : ∀ i j, i ≠ j → 0 ≤ J i j) {h : I → ℝ} (hh : ∀ x, 0 ≤ h x)
    (Λ A B : Finset I) :
    0 ≤ ∫ ω, isingSpinProd A ω * isingSpinProd B ω ∂(isingVolKernel β J h Λ (fun _ ↦ true)) -
      (∫ ω, isingSpinProd A ω ∂(isingVolKernel β J h Λ (fun _ ↦ true))) *
        (∫ ω, isingSpinProd B ω ∂(isingVolKernel β J h Λ (fun _ ↦ true))) := by
  simp_rw [integral_isingVolKernel_eq_isingExpect, isingSpinProd_spliceExtend_true]
  exact isingSpinCov_isingSpinProd_nonneg hβ
    (fun u v huv ↦ hJ u.1 v.1 (Subtype.coe_ne_coe.mpr huv))
    (isingVolEffField_plus_nonneg hJ hh Λ) _ _

/-- **Finite-volume GKS monotonicity in couplings and external fields**: increasing ferromagnetic
couplings $J_1 \le J_2$ and nonnegative external fields $0 \le h_1 \le h_2$ increases every
all-plus-boundary multi-spin expectation $\langle \sigma_A \rangle_\Lambda^+$. -/
theorem isingVolKernel_plus_mono_coupling_field [Countable I] [DecidableEq I] {β : ℝ} (hβ : 0 ≤ β)
    {J₁ J₂ : I → I → ℝ} (hJ₁ : ∀ i j, i ≠ j → 0 ≤ J₁ i j) (hJle : ∀ i j, i ≠ j → J₁ i j ≤ J₂ i j)
    (hJ₁_summ : ∀ i, Summable fun j ↦ |J₁ i j|) (hJ₂_summ : ∀ i, Summable fun j ↦ |J₂ i j|)
    {h₁ h₂ : I → ℝ} (hh₁ : ∀ x, 0 ≤ h₁ x) (hhle : ∀ x, h₁ x ≤ h₂ x) (Λ A : Finset I) :
    ∫ ω, isingSpinProd A ω ∂(isingVolKernel β J₁ h₁ Λ (fun _ ↦ true)) ≤
      ∫ ω, isingSpinProd A ω ∂(isingVolKernel β J₂ h₂ Λ (fun _ ↦ true)) := by
  simp_rw [integral_isingVolKernel_eq_isingExpect, isingSpinProd_spliceExtend_true]
  refine isingExpect_isingSpinProd_mono hβ
    (fun u v huv ↦ hJ₁ u.1 v.1 (Subtype.coe_ne_coe.mpr huv))
    (fun u v huv ↦ hJle u.1 v.1 (Subtype.coe_ne_coe.mpr huv))
    (isingVolEffField_plus_nonneg hJ₁ hh₁ Λ) (fun u ↦ ?_) _
  rw [isingVolEffField_apply, isingVolEffField_apply]
  refine add_le_add (hhle u.1) ?_; simp only [isingSpin_true, mul_one]
  exact (Summable.of_norm_bounded (hJ₁_summ u.1) fun v ↦ by
      by_cases hv : v ∈ Λ <;> simp [hv, Real.norm_eq_abs]).tsum_le_tsum
    (fun v ↦ if hv : v ∈ Λ then by simp [hv]
      else by simp [hv, hJle u.1 v (fun e ↦ hv (e ▸ u.2))])
    (Summable.of_norm_bounded (hJ₂_summ u.1) fun v ↦ by
      by_cases hv : v ∈ Λ <;> simp [hv, Real.norm_eq_abs])

/-- **Boundary domination of Ising multi-spin correlations**: for any boundary configuration
$\xi : I \to \mathrm{Bool}$, $|\langle \sigma_A \rangle_\Gamma^\xi| \le
\langle \sigma_A \rangle_\Gamma^+$. -/
theorem abs_integral_isingVolKernel_isingSpinProd_le_plus [Countable I] [DecidableEq I]
    {β : ℝ} (hβ : 0 ≤ β) {J : I → I → ℝ} (hJ_summ : ∀ i, Summable fun j ↦ |J i j|)
    (hJ : ∀ i j, i ≠ j → 0 ≤ J i j) {h : I → ℝ} (hh : ∀ x, 0 ≤ h x)
    (Γ A : Finset I) (ξ : I → Bool) :
    |∫ ω, isingSpinProd A ω ∂(isingVolKernel β J h Γ ξ)| ≤
      ∫ ω, isingSpinProd A ω ∂(isingVolKernel β J h Γ (fun _ ↦ true)) := by
  simp_rw [integral_isingVolKernel_eq_isingExpect, isingSpinProd_spliceExtend_true,
    isingSpinProd_spliceExtend_eq_mul]
  rw [show isingExpect β (Matrix.of fun u v : Γ ↦ J u.1 v.1) (isingVolEffField J h Γ ξ)
        (fun σ ↦ (∏ v ∈ A.filter (· ∉ Γ), isingSpin (ξ v)) *
          isingSpinProd (A.subtype (· ∈ Γ)) σ) =
      (∏ v ∈ A.filter (· ∉ Γ), isingSpin (ξ v)) *
        isingExpect β (Matrix.of fun u v : Γ ↦ J u.1 v.1) (isingVolEffField J h Γ ξ)
          (isingSpinProd (A.subtype (· ∈ Γ))) by
      simp_rw [isingExpect_def]; exact integral_const_mul _ _,
    abs_mul, show |∏ v ∈ A.filter (· ∉ Γ), isingSpin (ξ v)| = 1 by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one fun v _ ↦ abs_isingSpin _, one_mul]
  exact abs_isingExpect_isingSpinProd_le_of_abs_le hβ
    (fun u v huv ↦ hJ u.1 v.1 (Subtype.coe_ne_coe.mpr huv))
    (abs_isingVolEffField_le_plus hJ_summ hJ hh Γ ξ) _

/-- **Volume anti-monotonicity under all-plus boundary conditions**: if $\Gamma \subseteq \Lambda$,
then $\langle \sigma_A \rangle_\Lambda^+ \le \langle \sigma_A \rangle_\Gamma^+$. -/
theorem isingVolKernel_plus_anti_volume [Countable I] [DecidableEq I] {β : ℝ} (hβ : 0 ≤ β)
    {J : I → I → ℝ} (hJ_symm : ∀ i j, J i j = J j i)
    (hJ_summ : ∀ i, Summable fun j ↦ |J i j|) (hJ : ∀ i j, i ≠ j → 0 ≤ J i j)
    {h : I → ℝ} (hh : ∀ x, 0 ≤ h x) {Γ Λ : Finset I} (hΓΛ : Γ ⊆ Λ) (A : Finset I) :
    ∫ ω, isingSpinProd A ω ∂(isingVolKernel β J h Λ (fun _ ↦ true)) ≤
      ∫ ω, isingSpinProd A ω ∂(isingVolKernel β J h Γ (fun _ ↦ true)) := by
  rw [integral_isingVolKernel_spliceConfig_subset β hJ_symm hJ_summ h hΓΛ (fun _ ↦ true)]
  let μ := isingVolKernel β J h Λ (fun _ ↦ true)
  let c : ℝ := ∫ ω, isingSpinProd A ω ∂(isingVolKernel β J h Γ (fun _ ↦ true))
  have hint_lhs : Integrable (fun ξ : I → Bool ↦
      ∫ ξ', isingSpinProd A (spliceConfig Γ ξ' ξ) ∂(isingVolKernel β J h Γ ξ)) μ := by
    have hm := ((isFellerVolKernel_iff.mp (isFellerVolKernel_isingVolKernel β J hJ_summ h)) Γ
      ⟨isingSpinProd A, continuous_finsetProd _ fun i _ ↦
        (continuous_of_discreteTopology (f := isingSpin)).comp (continuous_apply i)⟩).measurable
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, integral_isingVolKernel_eq_isingExpect]
    simp_rw [spliceConfig_spliceExtend]; rw [isingExpect_def]
    calc |∫ x : Γ → Bool, isingSpinProd A (spliceExtend Γ x ξ) ∂isingGibbsMeasure _ _ _|
      _ ≤ ∫ x : Γ → Bool, |isingSpinProd A (spliceExtend Γ x ξ)| ∂isingGibbsMeasure _ _ _ :=
          abs_integral_le_integral_abs
      _ = 1 := by simp_rw [abs_isingSpinProd]; simp
  calc ∫ ξ, (∫ ξ', isingSpinProd A (spliceConfig Γ ξ' ξ) ∂(isingVolKernel β J h Γ ξ)) ∂μ
    _ ≤ ∫ _ : I → Bool, c ∂μ := integral_mono hint_lhs (integrable_const c) fun ξ ↦ by
        rw [show ∫ ξ', isingSpinProd A (spliceConfig Γ ξ' ξ) ∂(isingVolKernel β J h Γ ξ) =
            ∫ ξ', isingSpinProd A ξ' ∂(isingVolKernel β J h Γ ξ) by
          rw [integral_isingVolKernel_eq_isingExpect, integral_isingVolKernel_eq_isingExpect]
          simp_rw [spliceConfig_spliceExtend]]
        exact (le_abs_self _).trans
          (abs_integral_isingVolKernel_isingSpinProd_le_plus hβ hJ_summ hJ hh Γ A ξ)
    _ = c := by simp [μ]

end GKSBoxes

section PeierlsPhaseCoexistence

open Combinatorics.Grid

/-- **Peierls Phase Coexistence on `gridGraphZ2`**: for every inverse temperature $\beta$ with
$7 / 8 \le 1 - \exp(-2\beta)$, the zero-field nearest-neighbor Ising specification on
`gridGraphZ2` admits at least two distinct `IsVolDLRCompatible` Gibbs probability measures. -/
theorem exists_phase_coexistence_gridGraphZ2 {β : ℝ} (hβ : (7 : ℝ) / 8 ≤ 1 - Real.exp (-2 * β)) :
    ∃ μ_plus μ_minus : ProbabilityMeasure ((ℤ × ℤ) → Bool), μ_plus ≠ μ_minus ∧
      IsVolDLRCompatible (isingVolKernel β (graphAdjInteraction gridGraphZ2) 0)
        (μ_plus : Measure ((ℤ × ℤ) → Bool)) ∧
      IsVolDLRCompatible (isingVolKernel β (graphAdjInteraction gridGraphZ2) 0)
        (μ_minus : Measure ((ℤ × ℤ) → Bool)) := by
  -- Step 1: Extract weak-* cluster-point Gibbs measures from all-plus and all-minus boundaries
  have hβ₀ : 0 ≤ β := by
    have : Real.exp (-2 * β) < 1 := by linarith
    linarith [Real.exp_lt_one_iff.mp this]
  obtain ⟨μ_plus, hclus_p, hdlr_p⟩ := exists_isVolDLRCompatible_ising β
    (graphAdjInteraction_symm gridGraphZ2)
    (graphAdjInteraction_summable_of_locallyFinite gridGraphZ2) 0 (fun _ ↦ true)
  obtain ⟨μ_minus, hclus_m, hdlr_m⟩ := exists_isVolDLRCompatible_ising β
    (graphAdjInteraction_symm gridGraphZ2)
    (graphAdjInteraction_summable_of_locallyFinite gridGraphZ2) 0 (fun _ ↦ false)
  let A : Set ((ℤ × ℤ) → Bool) := {ω | ω (0, 0) = true}
  have hA_clopen : IsClopen A := by
    rw [show A = (({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).pi (fun _ ↦ ({true} : Set Bool)) by
      ext ω; simp [A]]
    exact isClopen_finset_pi_of_discrete {(0, 0)} (fun _ ↦ {true})
  have hint_eq (Λ : Finset (ℤ × ℤ)) (ξ : (ℤ × ℤ) → Bool) :
      (∫ ω, isingSpinProd {(0, 0)} ω
          ∂(isingVolKernel β (graphAdjInteraction gridGraphZ2) 0 Λ ξ)) =
        2 * (isingVolKernel β (graphAdjInteraction gridGraphZ2) 0 Λ ξ).real A - 1 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        show isingSpinProd {(0, 0)} ω = A.indicator (fun _ ↦ (2 : ℝ)) ω - 1 by
          cases h : ω (0, 0)
          · simp [A, h, isingSpinProd_singleton]
          · simp [A, h, isingSpinProd_singleton]; norm_num),
      integral_sub ((integrable_const _).indicator hA_clopen.isClosed.measurableSet)
        (integrable_const _),
      integral_indicator hA_clopen.isClosed.measurableSet, setIntegral_const, smul_eq_mul,
      integral_const, smul_eq_mul, probReal_univ, one_mul]; ring
  -- Step 2: Transfer the Peierls box bound to every finite volume via GKS volume anti-monotonicity
  have hplus_vol (Λ : Finset (ℤ × ℤ)) : (27 : ℝ) / 32 ≤
      (isingVolKernel β (graphAdjInteraction gridGraphZ2) 0 Λ (fun _ ↦ true)).real A := by
    let N : ℕ := Λ.sup fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs
    have hΛB : Λ ⊆ z2Box N := fun p hp ↦ mem_z2Box.mpr (by
      have hle := Finset.le_sup (f := fun q : ℤ × ℤ ↦ max q.1.natAbs q.2.natAbs) hp
      have h1 := le_trans (le_max_left _ _) hle; have h2 := le_trans (le_max_right _ _) hle; omega)
    have hbox_true : (27 : ℝ) / 32 ≤
        (isingVolKernel β (graphAdjInteraction gridGraphZ2) 0 (z2Box N) (fun _ ↦ true)).real A := by
      have hfalse := peierls_box_false_le hβ N
      rw [← show Aᶜ = {ω : (ℤ × ℤ) → Bool | ω (0, 0) = false} by
            ext ω; cases h : ω (0, 0) <;> simp [A, h],
        measureReal_compl hA_clopen.isClosed.measurableSet, probReal_univ] at hfalse
      linarith
    have hanti := isingVolKernel_plus_anti_volume hβ₀ (graphAdjInteraction_symm gridGraphZ2)
      (graphAdjInteraction_summable_of_locallyFinite gridGraphZ2)
      (fun u v _ ↦ graphAdjInteraction_nonneg gridGraphZ2 u v)
      (h := (0 : (ℤ × ℤ) → ℝ)) (fun _ ↦ le_rfl) hΛB {(0, 0)}
    rw [hint_eq (z2Box N), hint_eq Λ] at hanti; linarith
  -- Step 3: Separate cluster points on the clopen event `ω (0, 0) = true`
  have hμp := le_clusterPt_measureReal_of_isClopen hclus_p hA_clopen
    (Filter.Eventually.of_forall hplus_vol)
  have hμm := clusterPt_measureReal_le_of_isClopen hclus_m hA_clopen
    (Filter.Eventually.of_forall fun Λ ↦ show
        (isingVolKernel β (graphAdjInteraction gridGraphZ2) 0 Λ (fun _ ↦ false)).real A ≤ 5 / 32 by
      rw [← isingVolKernel_graphAdjInteraction_map_flip β Λ,
        map_measureReal_apply measurable_flipConfig hA_clopen.isClosed.measurableSet,
        show flipConfig ⁻¹' A = Aᶜ by ext ω; simp [A, flipConfig_apply],
        measureReal_compl hA_clopen.isClosed.measurableSet, probReal_univ]
      linarith [hplus_vol Λ])
  refine ⟨μ_plus, μ_minus, fun heq ↦ by rw [heq] at hμp; linarith, hdlr_p, hdlr_m⟩

private lemma mem_map_symm_gridGraphZ2Iso_iff (Γ : Finset (Fin 2 → ℤ)) (y : Fin 2 → ℤ) :
    gridGraphZ2IsoIntLatticeTwo.symm y ∈
        Γ.map gridGraphZ2IsoIntLatticeTwo.symm.toEquiv.toEmbedding ↔ y ∈ Γ := by
  simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨w, hw, hwv⟩ ↦ (gridGraphZ2IsoIntLatticeTwo.symm.injective hwv) ▸ hw,
    fun h ↦ ⟨y, h, rfl⟩⟩

private lemma isingVolKernel_gridGraphZ2_map_iso (β : ℝ) (Γ : Finset (Fin 2 → ℤ))
    (ξ : (ℤ × ℤ) → Bool) :
    (isingVolKernel β (graphAdjInteraction gridGraphZ2) 0
        (Γ.map gridGraphZ2IsoIntLatticeTwo.symm.toEquiv.toEmbedding) ξ).map
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) gridGraphZ2IsoIntLatticeTwo.toEquiv) =
      isingVolKernel β (graphAdjInteraction (SimpleGraph.intLatticeGraph 2)) 0 Γ
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) gridGraphZ2IsoIntLatticeTwo.toEquiv ξ) := by
  classical
  let e := gridGraphZ2IsoIntLatticeTwo
  let Φ : ((ℤ × ℤ) → Bool) ≃ᵐ ((Fin 2 → ℤ) → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.toEquiv
  have hΦ_apply (ω : (ℤ × ℤ) → Bool) (y : Fin 2 → ℤ) : Φ ω y = ω (e.symm y) := by
    simpa [e.apply_symm_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ Bool) e.toEquiv ω (e.symm y)
  let Γ₀ := Γ.map e.symm.toEquiv.toEmbedding
  let eΓ : Γ₀ ≃ Γ :=
    { toFun := fun u ↦ ⟨e u.1, by
        obtain ⟨v, hv, huv⟩ := Finset.mem_map.mp u.2
        rw [← show e.symm v = u.1 from huv, e.apply_symm_apply]; exact hv⟩
      invFun := fun v ↦ ⟨e.symm v.1, Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1) }
  let ψ : (Γ₀ → Bool) ≃ (Γ → Bool) :=
    ⟨fun σ v ↦ σ (eΓ.symm v), fun τ u ↦ τ (eΓ u),
      fun σ ↦ funext fun u ↦ congrArg σ (eΓ.symm_apply_apply u),
      fun τ ↦ funext fun v ↦ congrArg τ (eΓ.apply_symm_apply v)⟩
  have hJ (u v : ℤ × ℤ) : graphAdjInteraction gridGraphZ2 u v =
      graphAdjInteraction (SimpleGraph.intLatticeGraph 2) (e u) (e v) := by
    simp only [graphAdjInteraction_apply, e.map_rel_iff]
  have heff (u : Γ₀) : isingVolEffField (graphAdjInteraction gridGraphZ2) 0 Γ₀ ξ u =
      isingVolEffField (graphAdjInteraction (SimpleGraph.intLatticeGraph 2)) 0 Γ
        (Φ ξ) (eΓ u) := by
    simp only [isingVolEffField_apply, Pi.zero_apply, zero_add]; rw [← e.tsum_eq]
    refine tsum_congr fun v ↦ ?_
    have hv_iff : v ∈ Γ₀ ↔ e v ∈ Γ := by
      convert mem_map_symm_gridGraphZ2Iso_iff Γ (e v); exact (e.symm_apply_apply v).symm
    by_cases hv : v ∈ Γ₀
    · simp [hv, hv_iff.mp hv]
    · have hv' : e v ∉ Γ := mt hv_iff.mpr hv
      simp only [hv, RelIso.coe_fn_toEquiv, hv', ite_false, hΦ_apply, e.symm_apply_apply]
      rw [hJ u.1 v]; rfl
  have hcomp : (Φ ∘ fun σ : Γ₀ → Bool ↦ spliceExtend Γ₀ σ ξ) =
      (fun τ : Γ → Bool ↦ spliceExtend Γ τ (Φ ξ)) ∘ ψ := by
    ext σ y; simp only [Function.comp_apply, hΦ_apply]
    by_cases hy : y ∈ Γ
    · have hy₀ : e.symm y ∈ Γ₀ := (mem_map_symm_gridGraphZ2Iso_iff Γ y).mpr hy
      simp [hy, hy₀, ψ, eΓ]
    · have hy₀ : e.symm y ∉ Γ₀ := mt (mem_map_symm_gridGraphZ2Iso_iff Γ y).mp hy
      simp [hy, hy₀, hΦ_apply]
  rw [isingVolKernel_apply, isingVolKernel_apply,
    Measure.map_map Φ.measurable (measurable_of_finite _), hcomp,
    ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  congr 1; refine Measure.ext_of_singleton fun τ ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ),
    show ψ ⁻¹' ({τ} : Set (Γ → Bool)) = {ψ.symm τ} by
      ext σ; constructor <;> rintro rfl <;> simp [ψ],
    isingGibbsMeasure_singleton, isingGibbsMeasure_singleton]
  have hw_eq (σ : Γ₀ → Bool) :
      isingBoltzmannWeight β (Matrix.of fun u v : Γ₀ ↦ graphAdjInteraction gridGraphZ2 u.1 v.1)
          (isingVolEffField (graphAdjInteraction gridGraphZ2) 0 Γ₀ ξ) σ =
        isingBoltzmannWeight β
          (Matrix.of fun u v : Γ ↦ graphAdjInteraction (SimpleGraph.intLatticeGraph 2) u.1 v.1)
          (isingVolEffField (graphAdjInteraction (SimpleGraph.intLatticeGraph 2)) 0 Γ (Φ ξ))
          (ψ σ) := by
    rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def]; congr 1
    simp only [isingHamiltonian_def, Matrix.of_apply]
    have hq : (∑ i : Γ₀, ∑ j : Γ₀, graphAdjInteraction gridGraphZ2 i.1 j.1 *
          isingSpin (σ i) * isingSpin (σ j)) =
        ∑ i : Γ, ∑ j : Γ, graphAdjInteraction (SimpleGraph.intLatticeGraph 2) i.1 j.1 *
          isingSpin (ψ σ i) * isingSpin (ψ σ j) := by
      rw [← Equiv.sum_comp eΓ.symm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Equiv.sum_comp eΓ.symm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hJ (eΓ.symm u).1 (eΓ.symm v).1]; simp [eΓ, ψ]
    have hl : (∑ i : Γ₀, isingVolEffField (graphAdjInteraction gridGraphZ2) 0 Γ₀ ξ i *
          isingSpin (σ i)) =
        ∑ i : Γ, isingVolEffField (graphAdjInteraction (SimpleGraph.intLatticeGraph 2)) 0 Γ
          (Φ ξ) i * isingSpin (ψ σ i) := by
      rw [← Equiv.sum_comp eΓ.symm]; exact Finset.sum_congr rfl fun u _ ↦ by
        rw [heff (eΓ.symm u)]; simp [eΓ, ψ]
    rw [hq, hl]
  have hZ_eq : isingPartition β (Matrix.of fun u v : Γ₀ ↦ graphAdjInteraction gridGraphZ2 u.1 v.1)
        (isingVolEffField (graphAdjInteraction gridGraphZ2) 0 Γ₀ ξ) =
      isingPartition β
        (Matrix.of fun u v : Γ ↦ graphAdjInteraction (SimpleGraph.intLatticeGraph 2) u.1 v.1)
        (isingVolEffField (graphAdjInteraction (SimpleGraph.intLatticeGraph 2)) 0 Γ (Φ ξ)) := by
    let _ : Fintype (Γ₀ → Bool) := Fintype.ofFinite (Γ₀ → Bool)
    let _ : Fintype (Γ → Bool) := Fintype.ofFinite (Γ → Bool)
    rw [isingPartition_def, isingPartition_def, ← Equiv.sum_comp ψ.symm]
    exact Finset.sum_congr rfl fun s _ ↦ by simpa [ψ.apply_symm_apply] using hw_eq (ψ.symm s)
  have h1 := hw_eq (ψ.symm τ); rw [ψ.apply_symm_apply] at h1; rw [h1, hZ_eq]

private lemma isVolDLRCompatible_gridGraphZ2_map_iso (β : ℝ) {Q : Measure ((ℤ × ℤ) → Bool)}
    (hQ : IsVolDLRCompatible (isingVolKernel β (graphAdjInteraction gridGraphZ2) 0) Q) :
    IsVolDLRCompatible (isingVolKernel β (graphAdjInteraction (SimpleGraph.intLatticeGraph 2)) 0)
      (Q.map (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) gridGraphZ2IsoIntLatticeTwo.toEquiv)) := by
  let e := gridGraphZ2IsoIntLatticeTwo
  let Φ : ((ℤ × ℤ) → Bool) ≃ᵐ ((Fin 2 → ℤ) → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.toEquiv
  have hΦ_apply (ω : (ℤ × ℤ) → Bool) (y : Fin 2 → ℤ) : Φ ω y = ω (e.symm y) := by
    simpa [e.apply_symm_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ Bool) e.toEquiv ω (e.symm y)
  rw [isVolDLRCompatible_iff] at hQ ⊢; intro Γ g hg ⟨M, hM⟩
  let Γ₀ := Γ.map e.symm.toEquiv.toEmbedding
  have hsp (ξ' ξ : (ℤ × ℤ) → Bool) :
      Φ (spliceConfig Γ₀ ξ' ξ) = spliceConfig Γ (Φ ξ') (Φ ξ) := by
    ext y; simp only [hΦ_apply]; by_cases hy : y ∈ Γ
    · have hy₀ : e.symm y ∈ Γ₀ := (mem_map_symm_gridGraphZ2Iso_iff Γ y).mpr hy
      simp [hy, hy₀, hΦ_apply]
    · have hy₀ : e.symm y ∉ Γ₀ := mt (mem_map_symm_gridGraphZ2Iso_iff Γ y).mp hy
      simp [hy, hy₀, hΦ_apply]
  have hsm : StronglyMeasurable fun p : ((Fin 2 → ℤ) → Bool) × ((Fin 2 → ℤ) → Bool) ↦
      g (spliceConfig Γ p.2 p.1) :=
    hg.stronglyMeasurable.comp_measurable
      ((measurable_uncurry_spliceConfig Γ).comp measurable_swap)
  have hmeas_inner : Measurable fun η : (Fin 2 → ℤ) → Bool ↦
      ∫ η', g (spliceConfig Γ η' η) ∂isingVolKernel β
        (graphAdjInteraction (SimpleGraph.intLatticeGraph 2)) 0 Γ η :=
    hsm.integral_kernel_prod_right'.measurable
  rw [integral_map Φ.measurable.aemeasurable hg.aestronglyMeasurable,
    integral_map Φ.measurable.aemeasurable hmeas_inner.aestronglyMeasurable]
  change ∫ ξ, (g ∘ Φ) ξ ∂Q = _
  rw [hQ Γ₀ (g ∘ Φ) (hg.comp Φ.measurable) ⟨M, fun ξ ↦ hM (Φ ξ)⟩]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [Function.comp_apply, hsp]; symm; rw [← isingVolKernel_gridGraphZ2_map_iso β Γ ξ]
  exact integral_map Φ.measurable.aemeasurable
    ((hg.comp ((measurable_uncurry_spliceConfig Γ).comp
      (Measurable.prodMk measurable_id measurable_const))).aestronglyMeasurable)

/-- **Peierls Phase Coexistence on `intLatticeGraph 2`**: for every inverse temperature $\beta$ with
$7 / 8 \le 1 - \exp(-2\beta)$, the zero-field nearest-neighbor Ising specification on
`SimpleGraph.intLatticeGraph 2` admits at least two distinct `IsVolDLRCompatible` Gibbs
probability measures. -/
theorem exists_phase_coexistence_intLatticeGraph_two {β : ℝ}
    (hβ : (7 : ℝ) / 8 ≤ 1 - Real.exp (-2 * β)) :
    ∃ μ_plus μ_minus : ProbabilityMeasure ((Fin 2 → ℤ) → Bool), μ_plus ≠ μ_minus ∧
      IsVolDLRCompatible
        (isingVolKernel β (graphAdjInteraction (SimpleGraph.intLatticeGraph 2)) 0)
        (μ_plus : Measure ((Fin 2 → ℤ) → Bool)) ∧
      IsVolDLRCompatible
        (isingVolKernel β (graphAdjInteraction (SimpleGraph.intLatticeGraph 2)) 0)
        (μ_minus : Measure ((Fin 2 → ℤ) → Bool)) := by
  let Φ : ((ℤ × ℤ) → Bool) ≃ᵐ ((Fin 2 → ℤ) → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) gridGraphZ2IsoIntLatticeTwo.toEquiv
  obtain ⟨μ_plus, μ_minus, hne, hp, hm⟩ := exists_phase_coexistence_gridGraphZ2 hβ
  refine ⟨⟨(μ_plus : Measure _).map Φ,
      (Measure.isProbabilityMeasure_map_iff Φ.measurable.aemeasurable).mpr inferInstance⟩,
    ⟨(μ_minus : Measure _).map Φ,
      (Measure.isProbabilityMeasure_map_iff Φ.measurable.aemeasurable).mpr inferInstance⟩,
    ?_, isVolDLRCompatible_gridGraphZ2_map_iso β hp, isVolDLRCompatible_gridGraphZ2_map_iso β hm⟩
  intro heq
  have hmeas : ((μ_plus : Measure _).map Φ).map Φ.symm = ((μ_minus : Measure _).map Φ).map Φ.symm :=
    congrArg (Measure.map Φ.symm) (congrArg Subtype.val heq)
  rw [Measure.map_map Φ.symm.measurable Φ.measurable,
    Measure.map_map Φ.symm.measurable Φ.measurable,
    Φ.symm_comp_self, Measure.map_id, Measure.map_id] at hmeas
  exact hne (Subtype.ext hmeas)

end PeierlsPhaseCoexistence

section LeeYangBridgeAndWitnesses

variable {I : Type*}

/-- **Finite-Volume DLR Lee–Yang Partition Bridge and Zero-Freeness**: for $\beta \ge 0$,
symmetric ferromagnetic couplings $J$, any finite volume $\Lambda \Subset I$, and any boundary
condition $\xi : I \to \mathrm{Bool}$, let $J_\Lambda$ be the restricted coupling matrix on
$\Lambda$ and $h_{\Lambda}^{\mathrm{eff}}(\xi)$ be the real DLR effective field
`isingVolEffField J h Λ ξ`. Then:
1. `complexIsingPartition` at the real effective field agrees with `isingPartition` coerced to
   $\mathbb{C}$ and normalizes the singleton probabilities of `isingVolKernel β J h Λ ξ`;
2. any complexified effective field `hEff + w` whose $\beta$-rescaled local fields lie strictly in
   the right half-plane or strictly in the left half-plane has nonvanishing complex partition
   function;
3. any uniform complex zero $h_0$ of the internal partition function on $\Lambda$ satisfies
   $\mathrm{Re}(\beta h_0) = 0$, and when $0 \le h^{\mathrm{eff}}_\Lambda(\xi)$ any uniform-shift
   zero satisfies $\mathrm{Re}(\beta h_0) \le 0$. -/
theorem isingVolKernel_leeYang_partition_zero_free [Countable I] [DecidableEq I] {β : ℝ}
    (hβ : 0 ≤ β) {J : I → I → ℝ} (hJ_symm : ∀ i j, J i j = J j i)
    (hJ : ∀ i j, i ≠ j → 0 ≤ J i j) (h : I → ℝ) (Λ : Finset I) (ξ : I → Bool) :
    let JΛ : Matrix Λ Λ ℝ := Matrix.of fun u v : Λ ↦ J u.1 v.1
    let hEff : Λ → ℝ := isingVolEffField J h Λ ξ
    complexIsingPartition (β : ℂ) JΛ (fun u ↦ (hEff u : ℂ)) =
        (isingPartition β JΛ hEff : ℂ) ∧
      (∀ σ : Λ → Bool, (isingVolKernel β J h Λ ξ).real {spliceExtend Λ σ ξ} =
        isingBoltzmannWeight β JΛ hEff σ /
          (complexIsingPartition (β : ℂ) JΛ (fun u ↦ (hEff u : ℂ))).re) ∧
      (∀ w : Λ → ℂ, (∀ u : Λ, 0 < ((β : ℂ) * ((hEff u : ℂ) + w u)).re) →
        complexIsingPartition (β : ℂ) JΛ (fun u ↦ (hEff u : ℂ) + w u) ≠ 0) ∧
      (∀ w : Λ → ℂ, (∀ u : Λ, ((β : ℂ) * ((hEff u : ℂ) + w u)).re < 0) →
        complexIsingPartition (β : ℂ) JΛ (fun u ↦ (hEff u : ℂ) + w u) ≠ 0) ∧
      (∀ h₀ : ℂ, complexIsingPartition (β : ℂ) JΛ (fun _ ↦ h₀) = 0 →
        ((β : ℂ) * h₀).re = 0) ∧
      (∀ h₀ : ℂ, (∀ u : Λ, 0 ≤ hEff u) →
        complexIsingPartition (β : ℂ) JΛ (fun u ↦ (hEff u : ℂ) + h₀) = 0 →
        ((β : ℂ) * h₀).re ≤ 0) := by
  intro JΛ hEff
  have hJΛ_symm : ∀ u v : Λ, JΛ u v = JΛ v u := fun u v ↦ hJ_symm u.1 v.1
  have hJΛ_ferro : IsFerromagnetic JΛ := fun u v huv ↦ hJ u.1 v.1 (Subtype.coe_ne_coe.mpr huv)
  have hofReal : complexIsingPartition (β : ℂ) JΛ (fun u ↦ (hEff u : ℂ)) =
      (isingPartition β JΛ hEff : ℂ) := complexIsingPartition_ofReal β JΛ hEff
  have hre_pos : ∀ w : Λ → ℂ, (∀ u : Λ, 0 < ((β : ℂ) * ((hEff u : ℂ) + w u)).re) →
      complexIsingPartition (β : ℂ) JΛ (fun u ↦ (hEff u : ℂ) + w u) ≠ 0 :=
    fun _ hw ↦ complexIsingPartition_ne_zero_of_re_pos hβ hJΛ_symm hJΛ_ferro hw
  refine ⟨hofReal, fun σ ↦ ?_, hre_pos, fun _ hw ↦
      complexIsingPartition_ne_zero_of_re_neg hβ hJΛ_symm hJΛ_ferro hw,
    fun _ hz ↦ re_eq_zero_of_complexIsingPartition_uniform_eq_zero hβ hJΛ_symm hJΛ_ferro hz,
    fun h₀ hEff_nn hz ↦ ?_⟩
  · have hpre : (fun σ' : Λ → Bool ↦ spliceExtend Λ σ' ξ) ⁻¹' {spliceExtend Λ σ ξ} = {σ} := by
      ext σ'
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun heq ↦ funext fun u ↦ ?_, fun heq ↦ heq ▸ rfl⟩
      simpa [spliceExtend_of_mem _ _ u.2] using congrFun heq u.1
    rw [hofReal, Complex.ofReal_re, isingVolKernel_apply,
      map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _), hpre,
      isingGibbsMeasure_real_singleton]
  · by_contra! hgt
    have hβ_pos : 0 < β := by
      rcases hβ.eq_or_lt with rfl | hlt
      · simp at hgt
      · exact hlt
    refine hre_pos (fun _ ↦ h₀) (fun u ↦ ?_) hz
    rw [mul_add, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hβ_pos.le (hEff_nn u)) hgt

private lemma satisfiesDobrushin_intLatticeGraph_of_tanh_lt_one (d : ℕ) (β : ℝ)
    (hβ : 2 * (d : ℝ) * Real.tanh |β| < 1) (h : (Fin d → ℤ) → ℝ) :
    SatisfiesDobrushin
      (isingSiteKernel β (graphAdjInteraction (SimpleGraph.intLatticeGraph d)) h) :=
  satisfiesDobrushin_isingSiteKernel β
    (graphAdjInteraction_summable_of_locallyFinite (SimpleGraph.intLatticeGraph d)) h
    ⟨2 * (d : ℝ) * Real.tanh |β|, hβ, fun x ↦ (tsum_tanh_intLatticeGraph d β x).le⟩

private lemma peierls_threshold_at_two : (7 : ℝ) / 8 ≤ 1 - Real.exp (-2 * 2) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := by gcongr
      _ = Real.exp (4 * 1) := (Real.exp_nat_mul 1 4).symm
      _ = Real.exp 4 := by norm_num
  have hmul : Real.exp 4 * Real.exp (-2 * 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos := Real.exp_pos (-2 * 2 : ℝ)
  have hle : 16 * Real.exp (-2 * 2) ≤ 1 := by
    calc 16 * Real.exp (-2 * 2) ≤ Real.exp 4 * Real.exp (-2 * 2) :=
          mul_le_mul_of_nonneg_right h16 hpos.le
      _ = 1 := hmul
  norm_num at hle ⊢; linarith

/-- **Positive Ising Phase & Lee–Yang Witness**: unconditionally demonstrates on
`SimpleGraph.intLatticeGraph 2` and `Fin 2`:
1. high-temperature Dobrushin uniqueness (`SatisfiesDobrushin` and `∃!`) at $\beta = 1 / 8$;
2. low-temperature Peierls phase coexistence ($\mu_+ \neq \mu_-$) at $\beta = 2$;
3. finite-volume all-plus GKS-I nonnegativity at $\beta = 2$ on `SimpleGraph.intLatticeGraph 2` and
   at $\beta = 1$ on `⊤ : SimpleGraph (Fin 2)`;
4. the explicit two-site ferromagnetic Lee–Yang partition formula, nonvanishing at $h = 1$, and
   purely imaginary zero at $h_0 = \frac{i}{2}\arccos(-e^{-2})$. -/
private theorem exists_ising_dobrushin_peierls_leeYang_witness :
    let G2 := SimpleGraph.intLatticeGraph 2
    let J2 := graphAdjInteraction G2
    let J_two : Matrix (Fin 2) (Fin 2) ℝ := (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ
    let h₀ : ℂ := ((Real.arccos (-Real.exp (-2)) / 2 : ℝ) : ℂ) * Complex.I
    SatisfiesDobrushin (isingSiteKernel (1 / 8) J2 0) ∧
      (∃! μ : ProbabilityMeasure ((Fin 2 → ℤ) → Bool),
        IsVolDLRCompatible (isingVolKernel (1 / 8) J2 0) (μ : Measure ((Fin 2 → ℤ) → Bool))) ∧
      (∃ μ_plus μ_minus : ProbabilityMeasure ((Fin 2 → ℤ) → Bool), μ_plus ≠ μ_minus ∧
        IsVolDLRCompatible (isingVolKernel 2 J2 0) (μ_plus : Measure ((Fin 2 → ℤ) → Bool)) ∧
        IsVolDLRCompatible (isingVolKernel 2 J2 0) (μ_minus : Measure ((Fin 2 → ℤ) → Bool))) ∧
      (∀ Λ A : Finset (Fin 2 → ℤ),
        0 ≤ ∫ ω, isingSpinProd A ω ∂(isingVolKernel 2 J2 0 Λ (fun _ ↦ true))) ∧
      (∀ Λ A : Finset (Fin 2),
        0 ≤ ∫ ω, isingSpinProd A ω
          ∂(isingVolKernel 1 (graphAdjInteraction (⊤ : SimpleGraph (Fin 2))) 0 Λ (fun _ ↦ true))) ∧
      IsFerromagnetic J_two ∧ (∀ i j, J_two i j = J_two j i) ∧
      (∀ h : ℂ, complexIsingPartition 1 J_two (fun _ ↦ h) =
        2 * Complex.exp 1 * Complex.cosh (2 * h) + 2 * Complex.exp (-1)) ∧
      complexIsingPartition 1 J_two (fun _ ↦ 1) ≠ 0 ∧
      h₀.re = 0 ∧ complexIsingPartition 1 J_two (fun _ ↦ h₀) = 0 := by
  intro G2 J2 J_two h₀
  have hdob_bound : 2 * ((2 : ℕ) : ℝ) * Real.tanh |(1 / 8 : ℝ)| < 1 := by
    have ht : Real.tanh |(1 / 8 : ℝ)| ≤ |(1 / 8 : ℝ)| := Real.tanh_le_self (abs_nonneg _)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)] at ht ⊢
    norm_num at ht ⊢
    linarith
  have hdob_sat : SatisfiesDobrushin (isingSiteKernel (1 / 8) J2 0) :=
    satisfiesDobrushin_intLatticeGraph_of_tanh_lt_one 2 (1 / 8) hdob_bound 0
  have huniq : ∃! μ : ProbabilityMeasure ((Fin 2 → ℤ) → Bool),
      IsVolDLRCompatible (isingVolKernel (1 / 8) J2 0) (μ : Measure ((Fin 2 → ℤ) → Bool)) := by
    obtain ⟨μ, _, hμ⟩ := exists_isVolDLRCompatible_ising (1 / 8)
      (graphAdjInteraction_symm G2) (graphAdjInteraction_summable_of_locallyFinite G2)
      0 (fun _ ↦ true)
    refine ⟨μ, hμ, fun ν hν ↦ Subtype.ext ?_⟩
    exact eq_of_isVolDLRCompatible_intLatticeGraph_of_tanh_lt_one 2 (1 / 8) hdob_bound 0
      (Q₁ := (ν : Measure _)) (Q₂ := (μ : Measure _)) hν hμ
  have hpeierls := exists_phase_coexistence_intLatticeGraph_two peierls_threshold_at_two
  have hgks2 : ∀ Λ A : Finset (Fin 2 → ℤ),
      0 ≤ ∫ ω, isingSpinProd A ω ∂(isingVolKernel 2 J2 0 Λ (fun _ ↦ true)) :=
    fun Λ A ↦ isingVolKernel_plus_gks_one (by norm_num)
      (fun u v _ ↦ graphAdjInteraction_nonneg G2 u v) (fun _ ↦ le_rfl) Λ A
  have hgks_two : ∀ Λ A : Finset (Fin 2),
      0 ≤ ∫ ω, isingSpinProd A ω
        ∂(isingVolKernel 1 (graphAdjInteraction (⊤ : SimpleGraph (Fin 2))) 0 Λ (fun _ ↦ true)) :=
    fun Λ A ↦ isingVolKernel_plus_gks_one zero_le_one
      (fun u v _ ↦ graphAdjInteraction_nonneg (⊤ : SimpleGraph (Fin 2)) u v)
      (fun _ ↦ le_rfl) Λ A
  obtain ⟨hferro, hsym, hform, hne, hre0, hzero⟩ := exists_leeYang_twoSite_witness
  exact ⟨hdob_sat, huniq, hpeierls, hgks2, hgks_two, hferro, hsym, hform, hne, hre0, hzero⟩

/-- **Sharpness Witness for Dobrushin Uniqueness, Lee–Yang Zero-Freeness, and GKS Positivity**:
unconditionally exhibits:
1. failure of uniqueness on `SimpleGraph.intLatticeGraph 2` at $\beta = 2$ and failure of
   Dobrushin's condition (`¬ SatisfiesDobrushin`) for the induced single-site Ising kernel;
2. an antiferromagnetic two-site interaction violating Lee–Yang right half-plane zero-freeness;
3. an antiferromagnetic two-site interaction with `0 < β` and `0 ≤ h` where both GKS-I and GKS-II
   fail strictly. -/
private theorem exists_ising_uniqueness_and_ferro_sharpness_witness :
    let G2 := SimpleGraph.intLatticeGraph 2
    let J2 := graphAdjInteraction G2
    let J_af : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j ↦ if i = j then 0 else (-1 : ℝ))
    let h_af : ℂ := ((Real.arcosh (Real.exp 2) / 2 : ℝ) : ℂ) +
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
    (∃ μ₁ μ₂ : ProbabilityMeasure ((Fin 2 → ℤ) → Bool), μ₁ ≠ μ₂ ∧
        IsVolDLRCompatible (isingVolKernel 2 J2 0) (μ₁ : Measure ((Fin 2 → ℤ) → Bool)) ∧
        IsVolDLRCompatible (isingVolKernel 2 J2 0) (μ₂ : Measure ((Fin 2 → ℤ) → Bool))) ∧
      ¬ SatisfiesDobrushin (isingSiteKernel 2 J2 0) ∧
      (¬ IsFerromagnetic J_af ∧ 0 < h_af.re ∧ complexIsingPartition 1 J_af (fun _ ↦ h_af) = 0) ∧
      (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
        (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (A B : Finset V),
        0 < β ∧ ¬ IsFerromagnetic J ∧ (∀ x, 0 ≤ h x) ∧
          isingExpect β J h (isingSpinProd (symmDiff A B)) < 0 ∧
          isingSpinCov β J h A B < 0) := by
  intro G2 J2 J_af h_af
  obtain ⟨μ₁, μ₂, hne, h₁, h₂⟩ :=
    exists_phase_coexistence_intLatticeGraph_two peierls_threshold_at_two
  have hnot_dob : ¬ SatisfiesDobrushin (isingSiteKernel 2 J2 0) := by
    intro hdob
    have hind : inducedSiteKernel (isingVolKernel 2 J2 0) = isingSiteKernel 2 J2 0 :=
      funext fun i ↦ inducedSiteKernel_isingVolKernel_eq 2 J2 0 i
    have hql : IsTVQuasilocal (inducedSiteKernel (isingVolKernel 2 J2 0)) := by
      rw [hind]
      exact isTVQuasilocal_isingSiteKernel 2 (graphAdjInteraction_summable_of_locallyFinite G2) 0
    have hdob' : SatisfiesDobrushin (inducedSiteKernel (isingVolKernel 2 J2 0)) := by
      rwa [hind]
    exact hne (Subtype.ext (eq_of_isVolDLRCompatible_of_satisfiesDobrushin
      (isBoundaryOnlyVolKernel_isingVolKernel 2 J2 0) hql hdob'
      (Q₁ := (μ₁ : Measure _)) (Q₂ := (μ₂ : Measure _)) h₁ h₂))
  exact ⟨⟨μ₁, μ₂, hne, h₁, h₂⟩, hnot_dob, exists_antiferromagnetic_leeYang_violation,
    exists_nontrivial_griffiths_neg_of_not_isFerromagnetic⟩

end LeeYangBridgeAndWitnesses

end PaperLib.ProbabilityTheory
