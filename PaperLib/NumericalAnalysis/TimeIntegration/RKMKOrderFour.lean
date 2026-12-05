/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.MagnusOrderFour
public import PaperLib.NumericalAnalysis.TimeIntegration.SDIRK

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourth-Order Butcher Conditions and Explicit RKMK4 Convergence

Fourth-order convergence theory for explicit Runge–Kutta–Munthe–Kaas (RKMK) integrators
solving `Y'(t) = A(t) * Y(t)` in a Banach real algebra `R`:

* Verification of `ButcherTableau.IsOrderFour` for `NumericalAnalysis.classicalRK4Tableau`.
* $O(h^5)$ Lie-algebra matching `ButcherTableau.norm_rkmkExplicitInc_sub_magnus4Gen_le` against
  `NumericalAnalysis.magnus4Gen` for arbitrary explicit order-4 tableaus with `3 ≤ j`.
* $O(h^5)$ local truncation error `ButcherTableau.norm_rkmkExplicitStep_orderFour_local_le`,
  $O(h^4)$ global convergence
  `ButcherTableau.norm_rkmkExplicitRollout_orderFour_sub_dysonSeries_le`, and direct corollaries
  for classical RKMK4 (`j = 3`).

## Main declarations

- `NumericalAnalysis.classicalRK4Tableau_isOrderFour`,
  `ButcherTableau.rkmkOrderFourStageConst`, `ButcherTableau.rkmkOrderFourIncConst`,
  `ButcherTableau.norm_rkmkExplicitInc_sub_magnus4Gen_le`,
  `ButcherTableau.norm_rkmkExplicitStep_orderFour_local_le`,
  `ButcherTableau.norm_rkmkExplicitRollout_orderFour_sub_dysonSeries_le`,
  `NumericalAnalysis.norm_rkmkExplicitStep_classicalRK4_local_le`,
  `NumericalAnalysis.norm_rkmkExplicitRollout_classicalRK4_sub_dysonSeries_le`.
-/

@[expose] public section

open Filter MeasureTheory Metric Nat Set Topology
open scoped BigOperators Interval NNReal Topology

noncomputable section

namespace NumericalAnalysis
section LocalHelpers
private def derivChain5 {R : Type*} (f₀ f₁ f₂ f₃ f₄ : ℝ → R) : ℕ → ℝ → R
  | 0 => f₀ | 1 => f₁ | 2 => f₂ | 3 => f₃ | _ => f₄

private lemma derivChain5_hd {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {f₀ f₁ f₂ f₃ f₄ : ℝ → R} {a b : ℝ}
    (hf₁ : ∀ u ∈ Icc a b, HasDerivWithinAt f₀ (f₁ u) (Icc a b) u)
    (hf₂ : ∀ u ∈ Icc a b, HasDerivWithinAt f₁ (f₂ u) (Icc a b) u)
    (hf₃ : ∀ u ∈ Icc a b, HasDerivWithinAt f₂ (f₃ u) (Icc a b) u)
    (hf₄ : ∀ u ∈ Icc a b, HasDerivWithinAt f₃ (f₄ u) (Icc a b) u) :
    ∀ k ≤ 3, ∀ u ∈ Icc a b,
      HasDerivWithinAt (derivChain5 f₀ f₁ f₂ f₃ f₄ k)
        (derivChain5 f₀ f₁ f₂ f₃ f₄ (k + 1) u) (Icc a b) u
  | 0, _, u, hu => hf₁ u hu | 1, _, u, hu => hf₂ u hu
  | 2, _, u, hu => hf₃ u hu | 3, _, u, hu => hf₄ u hu
  | _ + 4, hk, _, _ => absurd hk (by omega)

private lemma norm_comm_le_of_le {R : Type*} [NormedRing R] {a b : R} {A B : ℝ}
    (hA : 0 ≤ A) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b - b * a‖ ≤ 2 * A * B := by
  have hB : 0 ≤ B := (norm_nonneg b).trans hb
  have h1 : ‖a * b‖ ≤ A * B := (norm_mul_le a b).trans (mul_le_mul ha hb (norm_nonneg b) hA)
  have h2 : ‖b * a‖ ≤ B * A := (norm_mul_le b a).trans (mul_le_mul hb ha (norm_nonneg a) hB)
  linarith [norm_sub_le (a * b) (b * a)]

private lemma comm_smul_both {R : Type*} [Ring R] [Module ℝ R] [IsScalarTower ℝ R R]
    [SMulCommClass ℝ R R] (r s : ℝ) (a b : R) :
    (r • a) * (s • b) - (s • b) * (r • a) = (r * s) • (a * b - b * a) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
    mul_comm s r, ← smul_sub]

private lemma comm_smul_left {R : Type*} [Ring R] [Module ℝ R] [IsScalarTower ℝ R R]
    [SMulCommClass ℝ R R] (r : ℝ) (a b : R) :
    (r • a) * b - b * (r • a) = r • (a * b - b * a) := by simpa using comm_smul_both r 1 a b

private lemma hasDerivWithinAt_shift {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {g g' : ℝ → R} {T t h : ℝ} (ht0 : 0 ≤ t) (htT : t + h ≤ T)
    (hg : ∀ s ∈ Icc 0 T, HasDerivWithinAt g (g' s) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 h, HasDerivWithinAt (fun u ↦ g (t + u)) (g' (t + s)) (Icc 0 h) s := fun s hs ↦
  ((hg (t + s) ⟨add_nonneg ht0 hs.1, by linarith [hs.2]⟩).scomp s
    ((hasDerivWithinAt_id s (Icc 0 h)).const_add t)
    fun u hu ↦ ⟨add_nonneg ht0 hu.1, by linarith [hu.2]⟩).congr_deriv (one_smul _ _)
end LocalHelpers
end NumericalAnalysis

/-! ### 1. Fourth-Order Butcher Conditions and Explicit RKMK Convergence -/

namespace NumericalAnalysis
section ClassicalRK4Props
private lemma classicalRK4_matrix_eq (i j : Fin 4) :
    classicalRK4Tableau.matrix i j = match i.1, j.1 with
      | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma classicalRK4_weights_eq (i : Fin 4) :
    classicalRK4Tableau.weights i = match i.1 with
      | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6 := by
  fin_cases i <;> rfl

private lemma classicalRK4_nodes_eq (i : Fin 4) :
    classicalRK4Tableau.nodes i = match i.1 with
      | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1 := by
  fin_cases i <;> rfl

/-- The classical 4-stage Runge–Kutta tableau satisfies `ButcherTableau.IsOrderFour`. -/
theorem classicalRK4Tableau_isOrderFour : classicalRK4Tableau.IsOrderFour := by
  rw [ButcherTableau.isOrderFour_iff]
  refine ⟨classicalRK4Tableau_isOrderThree, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_four, classicalRK4_weights_eq, classicalRK4_nodes_eq,
      classicalRK4_matrix_eq] <;> norm_num

/-- Every node of `classicalRK4Tableau` lies in `[0, 1]`. -/
lemma classicalRK4Tableau_nodes_mem_Icc :
    ∀ i : Fin 4, classicalRK4Tableau.nodes i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
  fin_cases i <;> norm_num [classicalRK4_nodes_eq]

/-- The $\ell^1$ weight norm of `classicalRK4Tableau` equals `1`. -/
@[simp, grind =] lemma classicalRK4Tableau_weightNorm : classicalRK4Tableau.weightNorm = 1 := by
  rw [ButcherTableau.weightNorm_def, Fin.sum_univ_four]
  norm_num [classicalRK4_weights_eq]

/-- The maximum absolute row sum of `classicalRK4Tableau` equals `1`. -/
@[simp, grind =] lemma classicalRK4Tableau_rowSumNorm : classicalRK4Tableau.rowSumNorm = 1 := by
  rw [ButcherTableau.rowSumNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 4 ↦ ∑ j : Fin 4, ‖classicalRK4Tableau.matrix i j‖₊) =
      (1 : ℝ≥0) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_one]
      fin_cases i <;>
        simp [Fin.sum_univ_four, classicalRK4_matrix_eq, coe_nnNorm] <;> norm_num
    · have h3 := Finset.le_sup
        (f := fun i : Fin 4 ↦ ∑ j : Fin 4, ‖classicalRK4Tableau.matrix i j‖₊)
        (Finset.mem_univ (3 : Fin 4))
      have h3_eq : (∑ j : Fin 4, ‖classicalRK4Tableau.matrix 3 j‖₊) = (1 : ℝ≥0) := by
        rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]
        simp [Fin.sum_univ_four, classicalRK4_matrix_eq, coe_nnNorm]
      exact h3_eq.symm.trans_le h3
  simp [hsup]
end ClassicalRK4Props
end NumericalAnalysis

namespace ButcherTableau
section RKMK4Helpers
variable {s : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal
private lemma norm_dexpInvTrunc_Ico_le' {m₀ j : ℕ} {x a : R} (hx : ‖x‖ ≤ 1 / 2) :
    ‖∑ k ∈ Finset.Ico m₀ j, ((bernoulli k / k.factorial : ℚ) : ℝ) •
        ((TauCeti.Lie.continuousCommutator ℝ x) ^ k) a‖ ≤
      (24 / 5 : ℝ) * (‖x‖ / Real.pi) ^ m₀ * ‖a‖ := by
  refine (norm_sum_le _ _).trans ?_
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hq_le : ‖x‖ / Real.pi ≤ 1 / 6 :=
    (div_le_div_of_nonneg_right hx Real.pi_pos.le).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le).trans_eq (by norm_num))
  have hpow_le : ∀ m : ℕ, ‖((TauCeti.Lie.continuousCommutator ℝ x) ^ m) a‖ ≤
      (2 * ‖x‖) ^ m * ‖a‖ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [_root_.pow_succ', mul_apply_eq_comp, _root_.pow_succ']
      exact ((TauCeti.Lie.continuousCommutator ℝ x).le_opNorm _).trans
        ((mul_le_mul (LieGroup.norm_continuousCommutator_le x) ih (norm_nonneg _)
          (by positivity)).trans_eq (by ring))
  have hterm : ∀ k ∈ Finset.Ico m₀ j, ‖((bernoulli k / k.factorial : ℚ) : ℝ) •
        ((TauCeti.Lie.continuousCommutator ℝ x) ^ k) a‖ ≤
      4 * (‖x‖ / Real.pi) ^ m₀ * ‖a‖ * (1 / 6 : ℝ) ^ (k - m₀) := fun k hk ↦ by
    have hmk : m₀ ≤ k := (Finset.mem_Ico.mp hk).1
    rw [norm_smul, Real.norm_eq_abs]
    have hB : |((bernoulli k / k.factorial : ℚ) : ℝ)| ≤ 4 / (2 * Real.pi) ^ k := by
      have hb := NormedSpace.abs_bernoulli_div_factorial_le k
      rw [inv_pow, ← div_eq_mul_inv] at hb
      simpa only [Rat.cast_div, Rat.cast_natCast] using hb
    have h1 := mul_le_mul hB (hpow_le k) (norm_nonneg _) (by positivity)
    have heq : (4 / (2 * Real.pi) ^ k) * ((2 * ‖x‖) ^ k * ‖a‖) =
        4 * (‖x‖ / Real.pi) ^ m₀ * ‖a‖ * (‖x‖ / Real.pi) ^ (k - m₀) := by
      rw [mul_right_comm _ ‖a‖, show 4 * (‖x‖ / Real.pi) ^ m₀ * (‖x‖ / Real.pi) ^ (k - m₀) =
        4 * ((‖x‖ / Real.pi) ^ m₀ * (‖x‖ / Real.pi) ^ (k - m₀)) by ring, ← pow_add,
        Nat.add_sub_cancel' hmk, div_pow, mul_pow, mul_pow]
      have hpi0 : Real.pi ^ k ≠ 0 := (pow_pos Real.pi_pos _).ne'
      have h20 : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hpi0, h20]
    exact h1.trans (heq ▸ by gcongr)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hgeom : (∑ k ∈ Finset.Ico m₀ j, (1 / 6 : ℝ) ^ (k - m₀)) ≤ 6 / 5 := by
    by_cases hmj : m₀ ≤ j
    · rw [Finset.sum_Ico_eq_sum_range]
      simp_rw [Nat.add_sub_cancel_left]
      exact ((hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 6)
        (by norm_num)).summable.sum_le_tsum (Finset.range _) (fun _ _ ↦ by positivity)).trans_eq
        (by rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num)
    · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hmj), Finset.sum_empty]; norm_num
  exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)

private lemma norm_dexpInvTrunc_tail_le {m₀ j : ℕ} (hmj : m₀ ≤ j) {x a : R} (hx : ‖x‖ ≤ 1 / 2) :
    ‖NumericalAnalysis.dexpInvTrunc j x a - NumericalAnalysis.dexpInvTrunc m₀ x a‖ ≤
      (24 / 5 : ℝ) * (‖x‖ / 3) ^ m₀ * ‖a‖ := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdiff : NumericalAnalysis.dexpInvTrunc j x a - NumericalAnalysis.dexpInvTrunc m₀ x a =
      ∑ k ∈ Finset.Ico m₀ j, ((bernoulli k / k.factorial : ℚ) : ℝ) •
        ((TauCeti.Lie.continuousCommutator ℝ x) ^ k) a := by
    rw [NumericalAnalysis.dexpInvTrunc_apply, NumericalAnalysis.dexpInvTrunc_apply,
      ← Finset.sum_range_add_sum_Ico _ hmj, add_sub_cancel_left]
  rw [hdiff]
  refine (norm_dexpInvTrunc_Ico_le' hx).trans ?_
  gcongr

private lemma norm_dexpInvTrunc_sub_self_le' {j : ℕ} (hj : 1 ≤ j) {x a : R} (hx : ‖x‖ ≤ 1 / 2) :
    ‖NumericalAnalysis.dexpInvTrunc j x a - a‖ ≤ 2 * ‖x‖ * ‖a‖ := by
  have h1 := norm_dexpInvTrunc_tail_le hj hx (a := a)
  rw [NumericalAnalysis.dexpInvTrunc_one_order] at h1
  exact h1.trans (by linarith [mul_nonneg (norm_nonneg x) (norm_nonneg a)])

private lemma norm_dexpInvTrunc_le' (j : ℕ) {x a : R} (hx : ‖x‖ ≤ 1 / 2) :
    ‖NumericalAnalysis.dexpInvTrunc j x a‖ ≤ 2 * ‖a‖ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have h1 := norm_dexpInvTrunc_sub_self_le' hj hx (a := a)
  have h2 := norm_le_norm_sub_add (NumericalAnalysis.dexpInvTrunc j x a) a
  linarith [mul_le_mul_of_nonneg_right hx (norm_nonneg a)]

private lemma norm_dexpInvTrunc_sub_two_order_le' {j : ℕ} (hj : 2 ≤ j) {x a : R}
    (hx : ‖x‖ ≤ 1 / 2) :
    ‖NumericalAnalysis.dexpInvTrunc j x a - NumericalAnalysis.dexpInvTrunc 2 x a‖ ≤
      ‖x‖ ^ 2 * ‖a‖ :=
  (norm_dexpInvTrunc_tail_le hj hx (a := a)).trans
    (by linarith [mul_nonneg (sq_nonneg ‖x‖) (norm_nonneg a)])

private lemma norm_dexpInvTrunc_sub_three_order_le {j : ℕ} (hj : 3 ≤ j) {x a : R}
    (hx : ‖x‖ ≤ 1 / 2) :
    ‖NumericalAnalysis.dexpInvTrunc j x a - NumericalAnalysis.dexpInvTrunc 3 x a‖ ≤
      ‖x‖ ^ 4 * ‖a‖ := by
  rcases eq_or_lt_of_le hj with rfl | hj4
  · simp only [sub_self, norm_zero]; positivity
  have hdiff : NumericalAnalysis.dexpInvTrunc j x a - NumericalAnalysis.dexpInvTrunc 3 x a =
      ∑ k ∈ Finset.Ico 4 j, ((bernoulli k / k.factorial : ℚ) : ℝ) •
        ((TauCeti.Lie.continuousCommutator ℝ x) ^ k) a := by
    rw [NumericalAnalysis.dexpInvTrunc_apply, NumericalAnalysis.dexpInvTrunc_apply,
      ← Finset.sum_range_add_sum_Ico _ hj, add_sub_cancel_left,
      Finset.sum_eq_sum_Ico_succ_bot hj4]
    have hB3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide : Odd 3) (by omega)
    simp [hB3]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [hdiff]
  refine (norm_dexpInvTrunc_Ico_le' hx).trans ?_
  calc (24 / 5 : ℝ) * (‖x‖ / Real.pi) ^ 4 * ‖a‖
      ≤ (24 / 5 : ℝ) * (‖x‖ / 3) ^ 4 * ‖a‖ := by gcongr
    _ ≤ 1 * ‖x‖ ^ 4 * ‖a‖ := by
        have : (24 / 5 : ℝ) * (‖x‖ / 3) ^ 4 = (8 / 135 : ℝ) * ‖x‖ ^ 4 := by ring
        rw [this]; gcongr; norm_num
    _ = ‖x‖ ^ 4 * ‖a‖ := by ring

private lemma sum_lt_eq_sum_of_isExplicit {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : ButcherTableau s) (hT : T.IsExplicit) (i : Fin s) (g : Fin s → E) :
    (∑ l : Fin s, if l.1 < i.1 then T.matrix i l • g l else 0) =
      ∑ l : Fin s, T.matrix i l • g l :=
  Finset.sum_congr rfl fun l _ ↦ by
    by_cases hl : l.1 < i.1
    · simp [hl]
    · have hle : i.1 ≤ l.1 := Nat.not_lt.mp hl
      simp [hl, hT i l hle]

private lemma norm_matrix_sum_le (T : ButcherTableau s) (i : Fin s) {v : Fin s → R} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ l : Fin s, ‖v l‖ ≤ B) :
    ‖∑ l : Fin s, T.matrix i l • v l‖ ≤ T.rowSumNorm * B := by
  calc ‖∑ l : Fin s, T.matrix i l • v l‖
      ≤ ∑ l : Fin s, ‖T.matrix i l • v l‖ := norm_sum_le _ _
    _ ≤ ∑ l : Fin s, |T.matrix i l| * B := Finset.sum_le_sum fun l _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hv l) (abs_nonneg _)
    _ = (∑ l : Fin s, |T.matrix i l|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ T.rowSumNorm * B := mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm i) hB

private lemma norm_weight_sum_le (T : ButcherTableau s) {v : Fin s → R} {B : ℝ}
    (hv : ∀ i : Fin s, ‖v i‖ ≤ B) :
    ‖∑ i : Fin s, T.weights i • v i‖ ≤ T.weightNorm * B := by
  calc ‖∑ i : Fin s, T.weights i • v i‖
      ≤ ∑ i : Fin s, ‖T.weights i • v i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin s, |T.weights i| * B := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ = T.weightNorm * B := by rw [← Finset.sum_mul, T.weightNorm_def]

private lemma rkmk_stage_apriori (T : ButcherTableau s) (j : ℕ)
    {A : ℝ → R} {T_end t h M₀ : ℝ} (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T_end)
    (hc : ∀ i : Fin s, T.nodes i ∈ Icc (0 : ℝ) 1)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀)
    (hbound : h * T.rowSumNorm * (2 * M₀) ≤ 1 / 2) :
    ∀ i : Fin s, ‖T.rkmkTheta j A t h i‖ ≤ 2 * T.rowSumNorm * M₀ * h ∧
      ‖T.rkmkStagesF j A t h i‖ ≤ 2 * M₀ := by
  have hT_nn : 0 ≤ T_end := by linarith
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hind : ∀ n : ℕ, ∀ i : Fin s, i.1 ≤ n →
      ‖T.rkmkTheta j A t h i‖ ≤ 2 * T.rowSumNorm * M₀ * h ∧
        ‖T.rkmkStagesF j A t h i‖ ≤ 2 * M₀ := by
    intro n; induction n with
    | zero =>
      intro i hi0
      have hθ0 : T.rkmkTheta j A t h i = 0 := by
        rw [rkmkTheta_apply]
        have : ∀ l : Fin s, ¬ l.1 < i.1 := fun l ↦ by omega
        simp [this]
      have hθ : ‖T.rkmkTheta j A t h i‖ ≤ 2 * T.rowSumNorm * M₀ * h := by
        rw [hθ0, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) T.rowSumNorm_nonneg) hM₀_nn) hh
      have hnode : t + h * T.nodes i ∈ Icc 0 T_end :=
        ⟨add_nonneg ht0 (mul_nonneg hh (hc i).1), by nlinarith [(hc i).2]⟩
      refine ⟨hθ, ?_⟩
      rw [rkmkStagesF_eq_dexpInvTrunc, hθ0]
      exact (norm_dexpInvTrunc_le' j (by norm_num)).trans
        (mul_le_mul_of_nonneg_left (hM₀ _ hnode) (by norm_num))
    | succ n ih =>
      intro i hin
      have hθ : ‖T.rkmkTheta j A t h i‖ ≤ 2 * T.rowSumNorm * M₀ * h := by
        rw [rkmkTheta_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
        have hsum : ‖∑ l : Fin s,
              if l.1 < i.1 then T.matrix i l • T.rkmkStagesF j A t h l else 0‖ ≤
            T.rowSumNorm * (2 * M₀) := by
          calc ‖∑ l : Fin s, if l.1 < i.1 then T.matrix i l • T.rkmkStagesF j A t h l else 0‖
              ≤ ∑ l : Fin s,
                  ‖if l.1 < i.1 then T.matrix i l • T.rkmkStagesF j A t h l else 0‖ :=
                norm_sum_le _ _
            _ ≤ ∑ l : Fin s, |T.matrix i l| * (2 * M₀) := Finset.sum_le_sum fun l _ ↦ by
                split_ifs with hli
                · rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_left (ih l (by omega)).2 (abs_nonneg _)
                · simp only [norm_zero]; positivity
            _ = (∑ l : Fin s, |T.matrix i l|) * (2 * M₀) := (Finset.sum_mul _ _ _).symm
            _ ≤ T.rowSumNorm * (2 * M₀) :=
                mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm i) (by positivity)
        exact (mul_le_mul_of_nonneg_left hsum hh).trans_eq (by ring)
      have hnode : t + h * T.nodes i ∈ Icc 0 T_end :=
        ⟨add_nonneg ht0 (mul_nonneg hh (hc i).1), by nlinarith [(hc i).2]⟩
      refine ⟨hθ, ?_⟩
      rw [rkmkStagesF_eq_dexpInvTrunc]
      exact (norm_dexpInvTrunc_le' j (hθ.trans (by linarith))).trans
        (mul_le_mul_of_nonneg_left (hM₀ _ hnode) (by norm_num))
  exact fun i ↦ hind i.1 i le_rfl
end RKMK4Helpers
end ButcherTableau

namespace ButcherTableau
section RKMK4Convergence
variable {s : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Explicit stage-expansion remainder constant for explicit order-4 RKMK (`3 ≤ j`). -/
def rkmkOrderFourStageConst (ρ M₀ M₁ M₂ M₃ M₄ : ℝ) : ℝ :=
  let K₁ := 4 * ρ * M₀ ^ 2 + M₁
  let K_c2 := 2 * ρ * K₁ * M₀ + 2 * M₀ * M₁
  let K₂ := 4 * ρ ^ 2 * M₀ ^ 3 + K_c2 / 2 + M₂ / 2
  let K_c3 := M₀ * M₂ + 2 * M₀ * ρ * K₂ + 2 * ρ * K₁ * M₁
  let K₃ := 8 * ρ ^ 3 * M₀ ^ 4 + ρ * M₀ * K_c2 / 3 + K_c3 / 2 + M₃ / 6
  let K_c4 := M₀ * M₃ / 3 + ρ * M₁ * M₂ + 2 * M₀ * ρ * K₃ + 2 * ρ * K₂ * M₁
  let K_dc4 := 2 * M₀ * K_c3 + 2 * ρ * K₁ * K_c2
  16 * ρ ^ 4 * M₀ ^ 5 + K_dc4 / 12 + K_c4 / 2 + M₄ / 24

/-- Definitional equality unfolding `ButcherTableau.rkmkOrderFourStageConst`. -/
lemma rkmkOrderFourStageConst_def (ρ M₀ M₁ M₂ M₃ M₄ : ℝ) :
    rkmkOrderFourStageConst ρ M₀ M₁ M₂ M₃ M₄ =
      let K₁ := 4 * ρ * M₀ ^ 2 + M₁
      let K_c2 := 2 * ρ * K₁ * M₀ + 2 * M₀ * M₁
      let K₂ := 4 * ρ ^ 2 * M₀ ^ 3 + K_c2 / 2 + M₂ / 2
      let K_c3 := M₀ * M₂ + 2 * M₀ * ρ * K₂ + 2 * ρ * K₁ * M₁
      let K₃ := 8 * ρ ^ 3 * M₀ ^ 4 + ρ * M₀ * K_c2 / 3 + K_c3 / 2 + M₃ / 6
      let K_c4 := M₀ * M₃ / 3 + ρ * M₁ * M₂ + 2 * M₀ * ρ * K₃ + 2 * ρ * K₂ * M₁
      let K_dc4 := 2 * M₀ * K_c3 + 2 * ρ * K₁ * K_c2
      16 * ρ ^ 4 * M₀ ^ 5 + K_dc4 / 12 + K_c4 / 2 + M₄ / 24 := rfl

/-- Explicit fifth-order discrepancy constant between explicit order-4 RKMK (`3 ≤ j`) and
Blanes–Casas–Ros fourth-order Magnus `magnus4Gen`. -/
def rkmkOrderFourIncConst (ρ W M₀ M₁ M₂ M₃ M₄ : ℝ) : ℝ :=
  W * rkmkOrderFourStageConst ρ M₀ M₁ M₂ M₃ M₄ + M₄ / 128 + M₀ * M₃ / 48 + M₁ * M₂ / 16

/-- Definitional equality unfolding `ButcherTableau.rkmkOrderFourIncConst`. -/
lemma rkmkOrderFourIncConst_def (ρ W M₀ M₁ M₂ M₃ M₄ : ℝ) :
    rkmkOrderFourIncConst ρ W M₀ M₁ M₂ M₃ M₄ =
      W * rkmkOrderFourStageConst ρ M₀ M₁ M₂ M₃ M₄ +
        M₄ / 128 + M₀ * M₃ / 48 + M₁ * M₂ / 16 := rfl

/-- Nonnegativity of `ButcherTableau.rkmkOrderFourIncConst` for nonnegative parameters. -/
lemma rkmkOrderFourIncConst_nonneg {ρ W M₀ M₁ M₂ M₃ M₄ : ℝ} (hρ : 0 ≤ ρ) (hW : 0 ≤ W)
    (h0 : 0 ≤ M₀) (h1 : 0 ≤ M₁) (h2 : 0 ≤ M₂) (h3 : 0 ≤ M₃) (h4 : 0 ≤ M₄) :
    0 ≤ rkmkOrderFourIncConst ρ W M₀ M₁ M₂ M₃ M₄ := by
  dsimp only [rkmkOrderFourIncConst, rkmkOrderFourStageConst]; positivity

private lemma rkmk_theta_err_le (T : ButcherTableau s) (hT_exp : T.IsExplicit)
    {j : ℕ} {A : ℝ → R} {t h : ℝ} (hh : 0 ≤ h) {P : Fin s → R}
    {p : ℝ} (hp : 0 ≤ p) (herr : ∀ l : Fin s, ‖T.rkmkStagesF j A t h l - P l‖ ≤ p)
    (i : Fin s) :
    ‖T.rkmkTheta j A t h i - h • ∑ l : Fin s, T.matrix i l • P l‖ ≤ T.rowSumNorm * p * h := by
  rw [rkmkTheta_apply, sum_lt_eq_sum_of_isExplicit T hT_exp, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hh, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  exact (mul_le_mul_of_nonneg_left (norm_matrix_sum_le T i hp herr) hh).trans_eq (by ring)

private lemma rkmk4_comm2_alg (Θ A₀ Ai δΘ : R) (r : ℝ) (hΘ : Θ = r • A₀ + δΘ) :
    Θ * Ai - Ai * Θ =
      (δΘ * Ai - Ai * δΘ) + ((r • A₀) * (Ai - A₀) - (Ai - A₀) * (r • A₀)) := by
  have h00 := NumericalAnalysis.comm_smul_left r A₀ A₀; rw [sub_self, smul_zero] at h00
  rw [hΘ]
  calc (r • A₀ + δΘ) * Ai - Ai * (r • A₀ + δΘ)
      = (δΘ * Ai - Ai * δΘ) +
          (((r • A₀) * (Ai - A₀) - (Ai - A₀) * (r • A₀)) + ((r • A₀) * A₀ - A₀ * (r • A₀))) := by
        simp only [add_mul, mul_add, sub_mul, mul_sub]; abel
    _ = _ := by rw [h00, add_zero]

private lemma rkmk4_comm3_alg (Θ A₀ A₁ Ai δΘ₁ δΘ₂ δA₂ : R) (r d : ℝ)
    (hΘ1 : Θ = r • A₀ + δΘ₁) (hΘ2 : δΘ₁ = d • A₁ + δΘ₂) (hA2 : Ai = A₀ + r • A₁ + δA₂) :
    (Θ * Ai - Ai * Θ) - (r ^ 2 - d) • (A₀ * A₁ - A₁ * A₀) =
      ((r • A₀) * δA₂ - δA₂ * (r • A₀)) + (δΘ₂ * A₀ - A₀ * δΘ₂) +
        (δΘ₁ * (Ai - A₀) - (Ai - A₀) * δΘ₁) := by
  have h00 := NumericalAnalysis.comm_smul_left r A₀ A₀; rw [sub_self, smul_zero] at h00
  have h1 : (r • A₀) * Ai - Ai * (r • A₀) =
      (r ^ 2) • (A₀ * A₁ - A₁ * A₀) + ((r • A₀) * δA₂ - δA₂ * (r • A₀)) := by
    rw [hA2]
    calc (r • A₀) * (A₀ + r • A₁ + δA₂) - (A₀ + r • A₁ + δA₂) * (r • A₀)
        = ((r • A₀) * A₀ - A₀ * (r • A₀)) + r ^ 2 • (A₀ * A₁ - A₁ * A₀) +
            ((r • A₀) * δA₂ - δA₂ * (r • A₀)) := by
          simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub,
            smul_smul]; module
      _ = _ := by rw [h00, zero_add]
  have h2 : δΘ₁ * A₀ - A₀ * δΘ₁ = (-d) • (A₀ * A₁ - A₁ * A₀) + (δΘ₂ * A₀ - A₀ * δΘ₂) := by
    rw [hΘ2]; simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_sub, neg_smul]; abel
  have h3 : Θ * Ai - Ai * Θ = ((r • A₀) * Ai - Ai * (r • A₀)) + (δΘ₁ * A₀ - A₀ * δΘ₁) +
      (δΘ₁ * (Ai - A₀) - (Ai - A₀) * δΘ₁) := by
    conv_lhs => rw [hΘ1]
    simp only [add_mul, mul_add, sub_mul, mul_sub]; abel
  rw [h3, h1, h2, sub_smul]; simp only [neg_smul]; abel

private lemma rkmk4_comm4_alg (Θ A₀ A₁ A₂ Ai δΘ₂ δΘ₃ δA₂ δA₃ : R) (r d e q : ℝ)
    (hΘ : Θ = r • A₀ + d • A₁ + δΘ₂)
    (hΘ3 : δΘ₂ = (e / 2) • A₂ - ((e - q) / 2) • (A₀ * A₁ - A₁ * A₀) + δΘ₃)
    (hA2 : Ai = A₀ + r • A₁ + δA₂) (hA3 : δA₂ = (r ^ 2 / 2) • A₂ + δA₃) :
    let C₀₁ := A₀ * A₁ - A₁ * A₀; let C₀₂ := A₀ * A₂ - A₂ * A₀; let C₀₀₁ := A₀ * C₀₁ - C₀₁ * A₀
    (Θ * Ai - Ai * Θ) - ((r ^ 2 - d) • C₀₁ + ((r ^ 3 - e) / 2) • C₀₂ +
        ((e - q) / 2) • C₀₀₁) =
      ((r • A₀) * δA₃ - δA₃ * (r • A₀)) + ((d • A₁) * δA₂ - δA₂ * (d • A₁)) +
        (δΘ₃ * A₀ - A₀ * δΘ₃) + (δΘ₂ * (Ai - A₀) - (Ai - A₀) * δΘ₂) := by
  intro C₀₁ C₀₂ C₀₀₁
  have h00 := NumericalAnalysis.comm_smul_left r A₀ A₀; rw [sub_self, smul_zero] at h00
  have h1 : (r • A₀) * Ai - Ai * (r • A₀) = (r ^ 2) • C₀₁ + (r ^ 3 / 2) • C₀₂ +
      ((r • A₀) * δA₃ - δA₃ * (r • A₀)) := by
    rw [hA2, hA3]
    calc (r • A₀) * (A₀ + r • A₁ + ((r ^ 2 / 2) • A₂ + δA₃)) -
          (A₀ + r • A₁ + ((r ^ 2 / 2) • A₂ + δA₃)) * (r • A₀)
        = ((r • A₀) * A₀ - A₀ * (r • A₀)) + r ^ 2 • C₀₁ + (r ^ 3 / 2) • C₀₂ +
            ((r • A₀) * δA₃ - δA₃ * (r • A₀)) := by
          dsimp only [C₀₁, C₀₂]; simp only [add_mul, mul_add, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_sub, smul_smul]; module
      _ = _ := by rw [h00, zero_add]
  have h2 : (d • A₁) * Ai - Ai * (d • A₁) = (-d) • C₀₁ + ((d • A₁) * δA₂ - δA₂ * (d • A₁)) := by
    rw [hA2]; dsimp only [C₀₁]
    have h11' := NumericalAnalysis.comm_smul_both d r A₁ A₁; rw [sub_self, smul_zero] at h11'
    calc (d • A₁) * (A₀ + r • A₁ + δA₂) - (A₀ + r • A₁ + δA₂) * (d • A₁)
        = ((d • A₁) * A₀ - A₀ * (d • A₁)) + ((d • A₁) * (r • A₁) - (r • A₁) * (d • A₁)) +
            ((d • A₁) * δA₂ - δA₂ * (d • A₁)) := by simp only [add_mul, mul_add]; abel
      _ = _ := by
        rw [h11', add_zero, NumericalAnalysis.comm_smul_left]; simp only [smul_sub, neg_smul]; abel
  have h3 : δΘ₂ * A₀ - A₀ * δΘ₂ =
      (-(e / 2)) • C₀₂ + ((e - q) / 2) • C₀₀₁ + (δΘ₃ * A₀ - A₀ * δΘ₃) := by
    rw [hΘ3]; dsimp only [C₀₁, C₀₂, C₀₀₁]
    simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_sub, neg_smul, mul_assoc]; abel
  have h4 : Θ * Ai - Ai * Θ = ((r • A₀) * Ai - Ai * (r • A₀)) +
      ((d • A₁) * Ai - Ai * (d • A₁)) + (δΘ₂ * A₀ - A₀ * δΘ₂) +
      (δΘ₂ * (Ai - A₀) - (Ai - A₀) * δΘ₂) := by
    conv_lhs => rw [hΘ]
    simp only [add_mul, mul_add, sub_mul, mul_sub]; abel
  rw [h4, h1, h2, h3, show (r ^ 3 - e) / 2 = r ^ 3 / 2 - e / 2 by ring]
  simp only [sub_smul, neg_smul]; abel

private lemma rkmk4_dcomm4_alg (Θ A₀ Ai δΘ₁ rem C₀₁ : R) (r w : ℝ)
    (hΘ : Θ = r • A₀ + δΘ₁) (hc : Θ * Ai - Ai * Θ = w • C₀₁ + rem) :
    (Θ * (Θ * Ai - Ai * Θ) - (Θ * Ai - Ai * Θ) * Θ) - (r * w) • (A₀ * C₀₁ - C₀₁ * A₀) =
      ((r • A₀) * rem - rem * (r • A₀)) +
        (δΘ₁ * (Θ * Ai - Ai * Θ) - (Θ * Ai - Ai * Θ) * δΘ₁) := by
  set X := Θ * Ai - Ai * Θ
  have h1 : Θ * X - X * Θ = ((r • A₀) * X - X * (r • A₀)) + (δΘ₁ * X - X * δΘ₁) := by
    rw [hΘ]; simp only [add_mul, mul_add]; abel
  have h2 : (r • A₀) * X - X * (r • A₀) =
      (r * w) • (A₀ * C₀₁ - C₀₁ * A₀) + ((r • A₀) * rem - rem * (r • A₀)) := by
    calc (r • A₀) * X - X * (r • A₀)
        = (r • A₀) * (w • C₀₁ + rem) - (w • C₀₁ + rem) * (r • A₀) := by rw [hc]
      _ = ((r • A₀) * (w • C₀₁) - (w • C₀₁) * (r • A₀)) +
            ((r • A₀) * rem - rem * (r • A₀)) := by simp only [mul_add, add_mul]; abel
      _ = _ := by rw [NumericalAnalysis.comm_smul_both]
  rw [h1, h2]; abel

private lemma rkmk4_node_taylor_diffs {A A' A'' A''' A'''' : ℝ → R}
    {T_end t h c M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T_end)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hA''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A'' (A''' u) (Icc 0 T_end) u)
    (hA'''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A''' (A'''' u) (Icc 0 T_end) u)
    (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁) (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂)
    (hM₃ : ∀ u ∈ Icc 0 T_end, ‖A''' u‖ ≤ M₃) (hM₄ : ∀ u ∈ Icc 0 T_end, ‖A'''' u‖ ≤ M₄) :
    ‖A (t + h * c) - A t‖ ≤ M₁ * (h * c) ∧
    ‖A (t + h * c) - (A t + (h * c) • A' t)‖ ≤ M₂ * (h * c) ^ 2 / 2 ∧
    ‖A (t + h * c) - (A t + (h * c) • A' t + ((h * c) ^ 2 / 2) • A'' t)‖ ≤ M₃ * (h * c) ^ 3 / 6 ∧
    ‖A (t + h * c) - (A t + (h * c) • A' t + ((h * c) ^ 2 / 2) • A'' t +
      ((h * c) ^ 3 / 6) • A''' t)‖ ≤ M₄ * (h * c) ^ 4 / 24 := by
  have ht_mem : t ∈ Icc 0 T_end := ⟨ht0, by linarith⟩
  have hnode : t + h * c ∈ Icc 0 T_end := ⟨add_nonneg ht0 (mul_nonneg hh hc0), by nlinarith⟩
  have hchain := NumericalAnalysis.derivChain5_hd hA' hA'' hA''' hA''''
  have hsub : t + h * c - t = h * c := add_sub_cancel_left t _
  have habs : |h * c| = h * c := abs_of_nonneg (mul_nonneg hh hc0)
  have h3f : ((3 : ℕ)! : ℝ) = 6 := by norm_num
  have h4f : ((4 : ℕ)! : ℝ) = 24 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := NumericalAnalysis.norm_taylor_chain_le 0 (fun k hk ↦ hchain k (by omega))
      hM₁ ht_mem hnode
    simpa [NumericalAnalysis.derivChain5, hsub, habs] using h0
  · have h1 := NumericalAnalysis.norm_taylor_chain_le 1 (fun k hk ↦ hchain k (by omega))
      hM₂ ht_mem hnode
    simpa [Finset.sum_range_succ, NumericalAnalysis.derivChain5, hsub, habs] using h1
  · have h2 := NumericalAnalysis.norm_taylor_chain_le 2 (fun k hk ↦ hchain k (by omega))
      hM₃ ht_mem hnode
    rw [h3f] at h2
    simpa [Finset.sum_range_succ, NumericalAnalysis.derivChain5, hsub, habs] using h2
  · have h3 := NumericalAnalysis.norm_taylor_chain_le 3 hchain hM₄ ht_mem hnode
    rw [h4f] at h3
    simpa [Finset.sum_range_succ, NumericalAnalysis.derivChain5, hsub, habs, h3f] using h3

private def rkmk4Order3Consts (ρ M₀ M₁ M₂ M₃ : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let K₁ := 4 * ρ * M₀ ^ 2 + M₁
  let K_c2 := 2 * ρ * K₁ * M₀ + 2 * M₀ * M₁
  let K₂ := 4 * ρ ^ 2 * M₀ ^ 3 + K_c2 / 2 + M₂ / 2
  let K_c3 := M₀ * M₂ + 2 * M₀ * ρ * K₂ + 2 * ρ * K₁ * M₁
  let K₃ := 8 * ρ ^ 3 * M₀ ^ 4 + ρ * M₀ * K_c2 / 3 + K_c3 / 2 + M₃ / 6
  (K₁, K_c2, K₂, K_c3, K₃)

private lemma rkmk4_stage_order3_bounds (T : ButcherTableau s) {j : ℕ} (hj : 3 ≤ j)
    (hT_exp : T.IsExplicit) (hT_nc : T.IsNodeConsistent) (hc : ∀ i : Fin s, T.nodes i ∈ Icc 0 1)
    {A A' A'' A''' A'''' : ℝ → R} {T_end t h M₀ M₁ M₂ M₃ M₄ : ℝ}
    (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T_end)
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hA''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A'' (A''' u) (Icc 0 T_end) u)
    (hA'''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A''' (A'''' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀) (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂) (hM₃ : ∀ u ∈ Icc 0 T_end, ‖A''' u‖ ≤ M₃)
    (hM₄ : ∀ u ∈ Icc 0 T_end, ‖A'''' u‖ ≤ M₄)
    (hbound : h * T.rowSumNorm * (2 * M₀) ≤ 1 / 2) :
    let ks := rkmk4Order3Consts T.rowSumNorm M₀ M₁ M₂ M₃
    let A₀ := A t; let A₁ := A' t; let A₂ := A'' t; let C₀₁ := A₀ * A₁ - A₁ * A₀
    let d_vec : Fin s → ℝ := fun i ↦ ∑ l : Fin s, T.matrix i l * T.nodes l
    ∀ i : Fin s,
      ‖T.rkmkTheta j A t h i - (h * T.nodes i) • A₀‖ ≤ T.rowSumNorm * ks.1 * h ^ 2 ∧
      ‖T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
        A (t + h * T.nodes i) * T.rkmkTheta j A t h i‖ ≤ ks.2.1 * h ^ 2 ∧
      ‖T.rkmkTheta j A t h i - ((h * T.nodes i) • A₀ + (h ^ 2 * d_vec i) • A₁)‖ ≤
        T.rowSumNorm * ks.2.2.1 * h ^ 3 ∧
      ‖(T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
        A (t + h * T.nodes i) * T.rkmkTheta j A t h i) -
        (h ^ 2 * (T.nodes i ^ 2 - d_vec i)) • C₀₁‖ ≤ ks.2.2.2.1 * h ^ 3 ∧
      ‖T.rkmkStagesF j A t h i - (A₀ + (h * T.nodes i) • A₁ +
        (h ^ 2 * T.nodes i ^ 2 / 2) • A₂ - (h ^ 2 * (T.nodes i ^ 2 - d_vec i) / 2) • C₀₁)‖ ≤
        ks.2.2.2.2 * h ^ 3 := by
  intro ks A₀ A₁ A₂ C₀₁ d_vec
  let ρ := T.rowSumNorm
  have hT_nn : 0 ≤ T_end := by linarith
  have hρ : 0 ≤ ρ := T.rowSumNorm_nonneg
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hT_nn⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT_nn⟩)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, hT_nn⟩)
  have ht_mem : t ∈ Icc 0 T_end := ⟨ht0, by linarith⟩
  have hnode : ∀ i : Fin s, t + h * T.nodes i ∈ Icc 0 T_end := fun i ↦
    ⟨add_nonneg ht0 (mul_nonneg hh (hc i).1), by nlinarith [(hc i).2]⟩
  have hF0 := rkmk_stage_apriori T j hh ht0 htT hc hM₀ hbound
  have hθ_half : ∀ i : Fin s, ‖T.rkmkTheta j A t h i‖ ≤ 1 / 2 := fun i ↦
    (hF0 i).1.trans (by linarith)
  have hc_pow_le : ∀ (i : Fin s) (n : ℕ), (h * T.nodes i) ^ n ≤ h ^ n := fun i n ↦
    pow_le_pow_left₀ (mul_nonneg hh (hc i).1) (mul_le_of_le_one_right hh (hc i).2) n
  have hA_d := fun i ↦ rkmk4_node_taylor_diffs hh ht0 htT (hc i).1 (hc i).2
    hA' hA'' hA''' hA'''' hM₁ hM₂ hM₃ hM₄
  have hA_diff1 : ∀ i : Fin s, ‖A (t + h * T.nodes i) - A₀‖ ≤ M₁ * h := fun i ↦
    (hA_d i).1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh (hc i).2) hM₁_nn)
  have hA_diff2 : ∀ i : Fin s, ‖A (t + h * T.nodes i) - (A₀ + (h * T.nodes i) • A₁)‖ ≤
      M₂ / 2 * h ^ 2 := fun i ↦
    ((hA_d i).2.1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc_pow_le i 2) hM₂_nn) (by norm_num))).trans_eq (by ring)
  have hA_diff3 : ∀ i : Fin s, ‖A (t + h * T.nodes i) - (A₀ + (h * T.nodes i) • A₁ +
      (h ^ 2 * T.nodes i ^ 2 / 2) • A₂)‖ ≤ M₃ / 6 * h ^ 3 := fun i ↦ by
    have h3 := (hA_d i).2.2.1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc_pow_le i 3) hM₃_nn) (by norm_num))
    simpa only [mul_pow] using h3.trans_eq (by ring)
  have hcA0 : ∀ i : Fin s, ‖(h * T.nodes i) • A₀‖ ≤ h * M₀ := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hh (hc i).1)]
    exact mul_le_mul (mul_le_of_le_one_right hh (hc i).2) (hM₀ _ ht_mem) (norm_nonneg _) hh
  have hks1 : 0 ≤ ks.1 := by dsimp [ks, rkmk4Order3Consts]; positivity
  have hks2 : 0 ≤ ks.2.1 := by dsimp [ks, rkmk4Order3Consts]; positivity
  have hks3 : 0 ≤ ks.2.2.1 := by dsimp [ks, rkmk4Order3Consts]; positivity
  have hks4 : 0 ≤ ks.2.2.2.1 := by dsimp [ks, rkmk4Order3Consts]; positivity
  have hF1 : ∀ i : Fin s, ‖T.rkmkStagesF j A t h i - A₀‖ ≤ ks.1 * h := fun i ↦ by
    rw [rkmkStagesF_eq_dexpInvTrunc]
    have ha : ‖NumericalAnalysis.dexpInvTrunc j (T.rkmkTheta j A t h i)
          (A (t + h * T.nodes i)) - A (t + h * T.nodes i)‖ ≤ 4 * ρ * M₀ ^ 2 * h :=
      (norm_dexpInvTrunc_sub_self_le' (by omega : 1 ≤ j) (hθ_half i)
        (a := A (t + h * T.nodes i))).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left (hF0 i).1 (by norm_num)) (hM₀ _ (hnode i))
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have htri := (norm_add_le _ _).trans (add_le_add ha (hA_diff1 i))
    rw [sub_add_sub_cancel] at htri
    exact htri.trans_eq (by dsimp only [ks, rkmk4Order3Consts, ρ]; ring)
  have hΘ1 : ∀ i : Fin s, ‖T.rkmkTheta j A t h i - (h * T.nodes i) • A₀‖ ≤ ρ * ks.1 * h ^ 2 :=
    fun i ↦ by
      have ht := rkmk_theta_err_le T hT_exp hh (by positivity) hF1 i
      have hs : h • ∑ l : Fin s, T.matrix i l • A₀ = (h * T.nodes i) • A₀ := by
        rw [← Finset.sum_smul, ← hT_nc i, smul_smul]
      rw [hs] at ht; exact ht.trans_eq (by ring)
  have hcomm2 : ∀ i : Fin s, ‖T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
      A (t + h * T.nodes i) * T.rkmkTheta j A t h i‖ ≤ ks.2.1 * h ^ 2 := fun i ↦ by
    rw [rkmk4_comm2_alg (T.rkmkTheta j A t h i) A₀ (A (t + h * T.nodes i))
      (T.rkmkTheta j A t h i - (h * T.nodes i) • A₀) (h * T.nodes i) (by abel)]
    have h1 := NumericalAnalysis.norm_comm_le_of_le (by positivity) (hΘ1 i) (hM₀ _ (hnode i))
    have h2 := NumericalAnalysis.norm_comm_le_of_le (by positivity) (hcA0 i) (hA_diff1 i)
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq
      (by dsimp only [ks, rkmk4Order3Consts, ρ]; ring)
  have hF2 : ∀ i : Fin s, ‖T.rkmkStagesF j A t h i - (A₀ + (h * T.nodes i) • A₁)‖ ≤
      ks.2.2.1 * h ^ 2 := fun i ↦ by
    rw [rkmkStagesF_eq_dexpInvTrunc]
    have ha : ‖NumericalAnalysis.dexpInvTrunc j (T.rkmkTheta j A t h i) (A (t + h * T.nodes i)) -
        NumericalAnalysis.dexpInvTrunc 2 (T.rkmkTheta j A t h i) (A (t + h * T.nodes i))‖ ≤
        4 * ρ ^ 2 * M₀ ^ 3 * h ^ 2 :=
      (norm_dexpInvTrunc_sub_two_order_le' (by omega : 2 ≤ j) (hθ_half i)
        (a := A (t + h * T.nodes i))).trans
        ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hF0 i).1 2) (hM₀ _ (hnode i))
          (norm_nonneg _) (by positivity)).trans_eq (by ring))
    rw [NumericalAnalysis.dexpInvTrunc_two_order] at ha
    have hb : ‖(1 / 2 : ℝ) • (T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
          A (t + h * T.nodes i) * T.rkmkTheta j A t h i)‖ ≤ ks.2.1 / 2 * h ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      exact (mul_le_mul_of_nonneg_left (hcomm2 i) (by norm_num)).trans_eq (by ring)
    have hsp : NumericalAnalysis.dexpInvTrunc j (T.rkmkTheta j A t h i) (A (t + h * T.nodes i)) -
          (A₀ + (h * T.nodes i) • A₁) =
        (NumericalAnalysis.dexpInvTrunc j (T.rkmkTheta j A t h i) (A (t + h * T.nodes i)) -
          (A (t + h * T.nodes i) - (1 / 2 : ℝ) •
            (T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
              A (t + h * T.nodes i) * T.rkmkTheta j A t h i))) -
          (1 / 2 : ℝ) • (T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
            A (t + h * T.nodes i) * T.rkmkTheta j A t h i) +
          (A (t + h * T.nodes i) - (A₀ + (h * T.nodes i) • A₁)) := by abel
    rw [hsp]; exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ha hb)) (hA_diff2 i))).trans_eq (by dsimp only [ks, rkmk4Order3Consts, ρ]; ring)
  have hΘ2 : ∀ i : Fin s, ‖T.rkmkTheta j A t h i -
      ((h * T.nodes i) • A₀ + (h ^ 2 * d_vec i) • A₁)‖ ≤ ρ * ks.2.2.1 * h ^ 3 := fun i ↦ by
    have ht := rkmk_theta_err_le T hT_exp hh (by positivity) hF2 i
    have hsum : h • ∑ l : Fin s, T.matrix i l • (A₀ + (h * T.nodes l) • A₁) =
        (h * T.nodes i) • A₀ + (h ^ 2 * d_vec i) • A₁ := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ← hT_nc i, smul_smul, d_vec]
      congr 1; congr 1
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum] at ht; exact ht.trans_eq (by ring)
  have hcomm3 : ∀ i : Fin s, ‖(T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
      A (t + h * T.nodes i) * T.rkmkTheta j A t h i) -
      (h ^ 2 * (T.nodes i ^ 2 - d_vec i)) • C₀₁‖ ≤ ks.2.2.2.1 * h ^ 3 := fun i ↦ by
    have halg := rkmk4_comm3_alg (T.rkmkTheta j A t h i) A₀ A₁ (A (t + h * T.nodes i))
      (T.rkmkTheta j A t h i - (h * T.nodes i) • A₀)
      (T.rkmkTheta j A t h i - ((h * T.nodes i) • A₀ + (h ^ 2 * d_vec i) • A₁))
      (A (t + h * T.nodes i) - (A₀ + (h * T.nodes i) • A₁)) (h * T.nodes i) (h ^ 2 * d_vec i)
      (by abel) (by abel) (by abel)
    rw [show (h * T.nodes i) ^ 2 - h ^ 2 * d_vec i =
      h ^ 2 * (T.nodes i ^ 2 - d_vec i) by ring] at halg
    have ht1 : ‖((h * T.nodes i) • A₀) * (A (t + h * T.nodes i) - (A₀ + (h * T.nodes i) • A₁)) -
          (A (t + h * T.nodes i) - (A₀ + (h * T.nodes i) • A₁)) * ((h * T.nodes i) • A₀)‖ ≤
        M₀ * M₂ * h ^ 3 :=
      (NumericalAnalysis.norm_comm_le_of_le (by positivity) (hcA0 i) (hA_diff2 i)).trans_eq
        (by ring)
    have ht2 : ‖(T.rkmkTheta j A t h i - ((h * T.nodes i) • A₀ + (h ^ 2 * d_vec i) • A₁)) * A₀ -
          A₀ * (T.rkmkTheta j A t h i - ((h * T.nodes i) • A₀ + (h ^ 2 * d_vec i) • A₁))‖ ≤
        2 * M₀ * ρ * ks.2.2.1 * h ^ 3 :=
      (NumericalAnalysis.norm_comm_le_of_le (by positivity) (hΘ2 i) (hM₀ _ ht_mem)).trans_eq
        (by ring)
    have ht3 : ‖(T.rkmkTheta j A t h i - (h * T.nodes i) • A₀) * (A (t + h * T.nodes i) - A₀) -
          (A (t + h * T.nodes i) - A₀) * (T.rkmkTheta j A t h i - (h * T.nodes i) • A₀)‖ ≤
        2 * ρ * ks.1 * M₁ * h ^ 3 :=
      (NumericalAnalysis.norm_comm_le_of_le (by positivity) (hΘ1 i) (hA_diff1 i)).trans_eq
        (by ring)
    rw [halg]; exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ht1 ht2)) ht3)).trans_eq (by dsimp only [ks, rkmk4Order3Consts, ρ]; ring)
  intro i
  refine ⟨hΘ1 i, hcomm2 i, hΘ2 i, hcomm3 i, ?_⟩
  rw [rkmkStagesF_eq_dexpInvTrunc]
  have htail : ‖NumericalAnalysis.dexpInvTrunc j (T.rkmkTheta j A t h i) (A (t + h * T.nodes i)) -
      NumericalAnalysis.dexpInvTrunc 3 (T.rkmkTheta j A t h i) (A (t + h * T.nodes i))‖ ≤
      8 * ρ ^ 3 * M₀ ^ 4 * h ^ 3 := by
    refine (norm_dexpInvTrunc_sub_three_order_le hj (hθ_half i)).trans ?_
    have h43 : ‖T.rkmkTheta j A t h i‖ ^ 4 ≤ ‖T.rkmkTheta j A t h i‖ ^ 3 := by
      calc ‖T.rkmkTheta j A t h i‖ ^ 4 = ‖T.rkmkTheta j A t h i‖ ^ 3 * ‖T.rkmkTheta j A t h i‖ :=
            by ring
        _ ≤ ‖T.rkmkTheta j A t h i‖ ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left ((hθ_half i).trans (by norm_num)) (by positivity)
        _ = ‖T.rkmkTheta j A t h i‖ ^ 3 := by ring
    exact ((mul_le_mul h43 (hM₀ _ (hnode i)) (norm_nonneg _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF0 i).1 3)
        hM₀_nn)).trans_eq (by ring)
  have hdc : ‖(1 / 12 : ℝ) • (T.rkmkTheta j A t h i *
        (T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
          A (t + h * T.nodes i) * T.rkmkTheta j A t h i) -
        (T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
          A (t + h * T.nodes i) * T.rkmkTheta j A t h i) * T.rkmkTheta j A t h i)‖ ≤
      ρ * M₀ * ks.2.1 / 3 * h ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (NumericalAnalysis.norm_comm_le_of_le (by positivity)
      (hF0 i).1 (hcomm2 i)) (by norm_num)).trans_eq (by ring)
  have hc3 : ‖(1 / 2 : ℝ) • ((T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
          A (t + h * T.nodes i) * T.rkmkTheta j A t h i) -
        (h ^ 2 * (T.nodes i ^ 2 - d_vec i)) • C₀₁)‖ ≤ ks.2.2.2.1 / 2 * h ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (hcomm3 i) (by norm_num)).trans_eq (by ring)
  have hsp : NumericalAnalysis.dexpInvTrunc j (T.rkmkTheta j A t h i) (A (t + h * T.nodes i)) -
        (A₀ + (h * T.nodes i) • A₁ + (h ^ 2 * T.nodes i ^ 2 / 2) • A₂ -
          (h ^ 2 * (T.nodes i ^ 2 - d_vec i) / 2) • C₀₁) =
      (NumericalAnalysis.dexpInvTrunc j (T.rkmkTheta j A t h i) (A (t + h * T.nodes i)) -
        NumericalAnalysis.dexpInvTrunc 3 (T.rkmkTheta j A t h i) (A (t + h * T.nodes i))) +
      (1 / 12 : ℝ) • (T.rkmkTheta j A t h i *
        (T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
          A (t + h * T.nodes i) * T.rkmkTheta j A t h i) -
        (T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
          A (t + h * T.nodes i) * T.rkmkTheta j A t h i) * T.rkmkTheta j A t h i) -
      (1 / 2 : ℝ) • ((T.rkmkTheta j A t h i * A (t + h * T.nodes i) -
          A (t + h * T.nodes i) * T.rkmkTheta j A t h i) -
        (h ^ 2 * (T.nodes i ^ 2 - d_vec i)) • C₀₁) +
      (A (t + h * T.nodes i) - (A₀ + (h * T.nodes i) • A₁ +
        (h ^ 2 * T.nodes i ^ 2 / 2) • A₂)) := by
    rw [NumericalAnalysis.dexpInvTrunc_three_order]; simp only [smul_sub, smul_smul]; module
  rw [hsp]; exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add htail hdc)) hc3))
    (hA_diff3 i))).trans_eq (by dsimp only [ks, rkmk4Order3Consts, ρ]; ring)

private lemma rkmk4_stage_approx (T : ButcherTableau s) {j : ℕ} (hj : 3 ≤ j)
    (hT_exp : T.IsExplicit) (hT_nc : T.IsNodeConsistent) (hc : ∀ i : Fin s, T.nodes i ∈ Icc 0 1)
    {A A' A'' A''' A'''' : ℝ → R} {T_end t h M₀ M₁ M₂ M₃ M₄ : ℝ}
    (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T_end)
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hA''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A'' (A''' u) (Icc 0 T_end) u)
    (hA'''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A''' (A'''' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀) (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂) (hM₃ : ∀ u ∈ Icc 0 T_end, ‖A''' u‖ ≤ M₃)
    (hM₄ : ∀ u ∈ Icc 0 T_end, ‖A'''' u‖ ≤ M₄)
    (hbound : h * T.rowSumNorm * (2 * M₀) ≤ 1 / 2) :
    let A₀ := A t; let A₁ := A' t; let A₂ := A'' t; let A₃ := A''' t
    let C₀₁ := A₀ * A₁ - A₁ * A₀
    let C₀₂ := A₀ * A₂ - A₂ * A₀
    let C₀₀₁ := A₀ * C₀₁ - C₀₁ * A₀
    ∀ i : Fin s,
      let c := T.nodes i
      let d := ∑ l : Fin s, T.matrix i l * T.nodes l
      let e := ∑ l : Fin s, T.matrix i l * T.nodes l ^ 2
      let q := ∑ l : Fin s, T.matrix i l * (∑ m : Fin s, T.matrix l m * T.nodes m)
      ‖T.rkmkStagesF j A t h i -
          (A₀ + (h * c) • A₁ + (h ^ 2 * c ^ 2 / 2) • A₂ + (h ^ 3 * c ^ 3 / 6) • A₃ -
            (h ^ 2 * (c ^ 2 - d) / 2) • C₀₁ - (h ^ 3 * (c ^ 3 - e) / 4) • C₀₂ +
            (h ^ 3 * (c ^ 3 / 12 - c * d / 12 - e / 4 + q / 4)) • C₀₀₁)‖ ≤
        rkmkOrderFourStageConst T.rowSumNorm M₀ M₁ M₂ M₃ M₄ * h ^ 4 := by
  intro A₀ A₁ A₂ A₃ C₀₁ C₀₂ C₀₀₁
  let ρ := T.rowSumNorm
  let ks := rkmk4Order3Consts ρ M₀ M₁ M₂ M₃
  let K_c4 := M₀ * M₃ / 3 + ρ * M₁ * M₂ + 2 * M₀ * ρ * ks.2.2.2.2 + 2 * ρ * ks.2.2.1 * M₁
  let K_dc4 := 2 * M₀ * ks.2.2.2.1 + 2 * ρ * ks.1 * ks.2.1
  have hT_nn : 0 ≤ T_end := by linarith
  have hρ : 0 ≤ ρ := T.rowSumNorm_nonneg
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hT_nn⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT_nn⟩)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, hT_nn⟩)
  have hM₄_nn : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ 0 ⟨le_rfl, hT_nn⟩)
  have hks1 : 0 ≤ ks.1 := by dsimp [ks, rkmk4Order3Consts]; positivity
  have hks3 : 0 ≤ ks.2.2.1 := by dsimp [ks, rkmk4Order3Consts]; positivity
  have hks5 : 0 ≤ ks.2.2.2.2 := by dsimp [ks, rkmk4Order3Consts]; positivity
  have ht_mem : t ∈ Icc 0 T_end := ⟨ht0, by linarith⟩
  have hnode : ∀ i : Fin s, t + h * T.nodes i ∈ Icc 0 T_end := fun i ↦
    ⟨add_nonneg ht0 (mul_nonneg hh (hc i).1), by nlinarith [(hc i).2]⟩
  have hF0 := rkmk_stage_apriori T j hh ht0 htT hc hM₀ hbound
  have hθ_half : ∀ i : Fin s, ‖T.rkmkTheta j A t h i‖ ≤ 1 / 2 := fun i ↦
    (hF0 i).1.trans (by linarith)
  have hc_pow_le : ∀ (i : Fin s) (n : ℕ), (h * T.nodes i) ^ n ≤ h ^ n := fun i n ↦
    pow_le_pow_left₀ (mul_nonneg hh (hc i).1) (mul_le_of_le_one_right hh (hc i).2) n
  have hA_d := fun i ↦ rkmk4_node_taylor_diffs hh ht0 htT (hc i).1 (hc i).2
    hA' hA'' hA''' hA'''' hM₁ hM₂ hM₃ hM₄
  have hA_diff1 : ∀ i : Fin s, ‖A (t + h * T.nodes i) - A₀‖ ≤ M₁ * h := fun i ↦
    (hA_d i).1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh (hc i).2) hM₁_nn)
  have hA_diff2 : ∀ i : Fin s, ‖A (t + h * T.nodes i) - (A₀ + (h * T.nodes i) • A₁)‖ ≤
      M₂ / 2 * h ^ 2 := fun i ↦
    ((hA_d i).2.1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc_pow_le i 2) hM₂_nn) (by norm_num))).trans_eq (by ring)
  have hA_diff3 : ∀ i : Fin s, ‖A (t + h * T.nodes i) - (A₀ + (h * T.nodes i) • A₁ +
      (h ^ 2 * T.nodes i ^ 2 / 2) • A₂)‖ ≤ M₃ / 6 * h ^ 3 := fun i ↦ by
    have h3 := (hA_d i).2.2.1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc_pow_le i 3) hM₃_nn) (by norm_num))
    simpa only [mul_pow] using h3.trans_eq (by ring)
  have hA_diff4 : ∀ i : Fin s, ‖A (t + h * T.nodes i) - (A₀ + (h * T.nodes i) • A₁ +
      (h ^ 2 * T.nodes i ^ 2 / 2) • A₂ + (h ^ 3 * T.nodes i ^ 3 / 6) • A₃)‖ ≤
      M₄ / 24 * h ^ 4 := fun i ↦ by
    have h4 := (hA_d i).2.2.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc_pow_le i 4) hM₄_nn) (by norm_num))
    simpa only [mul_pow] using h4.trans_eq (by ring)
  have hcA0 : ∀ i : Fin s, ‖(h * T.nodes i) • A₀‖ ≤ h * M₀ := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hh (hc i).1)]
    exact mul_le_mul (mul_le_of_le_one_right hh (hc i).2) (hM₀ _ ht_mem) (norm_nonneg _) hh
  have ho3 := rkmk4_stage_order3_bounds T hj hT_exp hT_nc hc hh ht0 htT
    hA' hA'' hA''' hA'''' hM₀ hM₁ hM₂ hM₃ hM₄ hbound
  let d_vec : Fin s → ℝ := fun i ↦ ∑ l : Fin s, T.matrix i l * T.nodes l
  let e_vec : Fin s → ℝ := fun i ↦ ∑ l : Fin s, T.matrix i l * T.nodes l ^ 2
  let q_vec : Fin s → ℝ := fun i ↦ ∑ l : Fin s, T.matrix i l * d_vec l
  have hΘ3 : ∀ i : Fin s, ‖T.rkmkTheta j A t h i -
      ((h * T.nodes i) • A₀ + (h ^ 2 * d_vec i) • A₁ + (h ^ 3 * e_vec i / 2) • A₂ -
        (h ^ 3 * (e_vec i - q_vec i) / 2) • C₀₁)‖ ≤ ρ * ks.2.2.2.2 * h ^ 4 := fun i ↦ by
    have ht := rkmk_theta_err_le T hT_exp hh (by positivity) (fun l ↦ (ho3 l).2.2.2.2) i
    have hsum : h • ∑ l : Fin s, T.matrix i l • (A₀ + (h * T.nodes l) • A₁ +
          (h ^ 2 * T.nodes l ^ 2 / 2) • A₂ - (h ^ 2 * (T.nodes l ^ 2 - d_vec l) / 2) • C₀₁) =
        (h * T.nodes i) • A₀ + (h ^ 2 * d_vec i) • A₁ + (h ^ 3 * e_vec i / 2) • A₂ -
          (h ^ 3 * (e_vec i - q_vec i) / 2) • C₀₁ := by
      simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have sm0 : h • ∑ l : Fin s, T.matrix i l • A₀ = (h * T.nodes i) • A₀ := by
        rw [← Finset.sum_smul, ← hT_nc i, smul_smul]
      have sm1 : h • ∑ l : Fin s, T.matrix i l • ((h * T.nodes l) • A₁) =
          (h ^ 2 * d_vec i) • A₁ := by
        simp only [smul_smul, ← Finset.sum_smul, d_vec]; refine congrArg (· • A₁) ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      have sm2 : h • ∑ l : Fin s, T.matrix i l • ((h ^ 2 * T.nodes l ^ 2 / 2) • A₂) =
          (h ^ 3 * e_vec i / 2) • A₂ := by
        simp only [smul_smul, ← Finset.sum_smul, e_vec]; refine congrArg (· • A₂) ?_
        rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have sm3 : h • ∑ l : Fin s,
            T.matrix i l • ((h ^ 2 * (T.nodes l ^ 2 - d_vec l) / 2) • C₀₁) =
          (h ^ 3 * (e_vec i - q_vec i) / 2) • C₀₁ := by
        simp only [smul_smul, ← Finset.sum_smul, e_vec, q_vec]; refine congrArg (· • C₀₁) ?_
        rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), Finset.mul_sum, Finset.sum_mul,
          mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [sm0, sm1, sm2, sm3]
    rw [hsum] at ht; exact ht.trans_eq (by ring)
  intro i
  let Θ := T.rkmkTheta j A t h i; let Ai := A (t + h * T.nodes i)
  have hcomm4 : ‖(Θ * Ai - Ai * Θ) - ((h ^ 2 * (T.nodes i ^ 2 - d_vec i)) • C₀₁ +
      (h ^ 3 * (T.nodes i ^ 3 - e_vec i) / 2) • C₀₂ +
      (h ^ 3 * (e_vec i - q_vec i) / 2) • C₀₀₁)‖ ≤ K_c4 * h ^ 4 := by
    have halg := rkmk4_comm4_alg Θ A₀ A₁ A₂ Ai
      (Θ - ((h * T.nodes i) • A₀ + (h ^ 2 * d_vec i) • A₁))
      (Θ - ((h * T.nodes i) • A₀ + (h ^ 2 * d_vec i) • A₁ + (h ^ 3 * e_vec i / 2) • A₂ -
        (h ^ 3 * (e_vec i - q_vec i) / 2) • C₀₁))
      (Ai - (A₀ + (h * T.nodes i) • A₁))
      (Ai - (A₀ + (h * T.nodes i) • A₁ + (h ^ 2 * T.nodes i ^ 2 / 2) • A₂))
      (h * T.nodes i) (h ^ 2 * d_vec i) (h ^ 3 * e_vec i) (h ^ 3 * q_vec i)
      (by abel) (by rw [show (h ^ 3 * e_vec i - h ^ 3 * q_vec i) / 2 =
        h ^ 3 * (e_vec i - q_vec i) / 2 by ring]; abel) (by abel)
      (by rw [show (h * T.nodes i) ^ 2 / 2 = h ^ 2 * T.nodes i ^ 2 / 2 by ring]; abel)
    dsimp only at halg
    rw [show (h * T.nodes i) ^ 2 - h ^ 2 * d_vec i = h ^ 2 * (T.nodes i ^ 2 - d_vec i) by ring,
      show ((h * T.nodes i) ^ 3 - h ^ 3 * e_vec i) / 2 =
        h ^ 3 * (T.nodes i ^ 3 - e_vec i) / 2 by ring,
      show (h ^ 3 * e_vec i - h ^ 3 * q_vec i) / 2 =
        h ^ 3 * (e_vec i - q_vec i) / 2 by ring] at halg
    have hd_abs : |d_vec i| ≤ ρ := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
          ⟨by linarith [(hc l).1], (hc l).2⟩)).trans (T.sum_abs_matrix_le_rowSumNorm i))
    have hdA1 : ‖(h ^ 2 * d_vec i) • A₁‖ ≤ ρ * M₁ * h ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hh 2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hd_abs (pow_nonneg hh 2))
        (hM₁ _ ht_mem) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have ht1 := (NumericalAnalysis.norm_comm_le_of_le (by positivity) (hcA0 i)
      (hA_diff3 i)).trans_eq (show 2 * (h * M₀) * (M₃ / 6 * h ^ 3) = M₀ * M₃ / 3 * h ^ 4 by ring)
    have ht2 := (NumericalAnalysis.norm_comm_le_of_le (by positivity) hdA1
      (hA_diff2 i)).trans_eq (show 2 * (ρ * M₁ * h ^ 2) * (M₂ / 2 * h ^ 2) =
        ρ * M₁ * M₂ * h ^ 4 by ring)
    have ht3 := (NumericalAnalysis.norm_comm_le_of_le (by positivity) (hΘ3 i)
      (hM₀ _ ht_mem)).trans_eq (show 2 * (ρ * ks.2.2.2.2 * h ^ 4) * M₀ =
        2 * M₀ * ρ * ks.2.2.2.2 * h ^ 4 by ring)
    have ht4 := (NumericalAnalysis.norm_comm_le_of_le (by positivity) (ho3 i).2.2.1
      (hA_diff1 i)).trans_eq (show 2 * (ρ * ks.2.2.1 * h ^ 3) * (M₁ * h) =
        2 * ρ * ks.2.2.1 * M₁ * h ^ 4 by ring)
    rw [halg]; exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)).trans_eq
      (by dsimp only [K_c4]; ring)
  have hdcomm4 : ‖(Θ * (Θ * Ai - Ai * Θ) - (Θ * Ai - Ai * Θ) * Θ) -
      (h ^ 3 * T.nodes i * (T.nodes i ^ 2 - d_vec i)) • C₀₀₁‖ ≤ K_dc4 * h ^ 4 := by
    have halg := rkmk4_dcomm4_alg Θ A₀ Ai (Θ - (h * T.nodes i) • A₀)
      ((Θ * Ai - Ai * Θ) - (h ^ 2 * (T.nodes i ^ 2 - d_vec i)) • C₀₁) C₀₁
      (h * T.nodes i) (h ^ 2 * (T.nodes i ^ 2 - d_vec i)) (by abel) (by abel)
    rw [show (h * T.nodes i) * (h ^ 2 * (T.nodes i ^ 2 - d_vec i)) =
      h ^ 3 * T.nodes i * (T.nodes i ^ 2 - d_vec i) by ring] at halg
    have ht1 : ‖((h * T.nodes i) • A₀) *
          ((Θ * Ai - Ai * Θ) - (h ^ 2 * (T.nodes i ^ 2 - d_vec i)) • C₀₁) -
          ((Θ * Ai - Ai * Θ) - (h ^ 2 * (T.nodes i ^ 2 - d_vec i)) • C₀₁) *
          ((h * T.nodes i) • A₀)‖ ≤ 2 * M₀ * ks.2.2.2.1 * h ^ 4 :=
      (NumericalAnalysis.norm_comm_le_of_le (by positivity) (hcA0 i) (ho3 i).2.2.2.1).trans_eq
        (by ring)
    have ht2 : ‖(Θ - (h * T.nodes i) • A₀) * (Θ * Ai - Ai * Θ) -
          (Θ * Ai - Ai * Θ) * (Θ - (h * T.nodes i) • A₀)‖ ≤ 2 * ρ * ks.1 * ks.2.1 * h ^ 4 :=
      (NumericalAnalysis.norm_comm_le_of_le (by positivity) (ho3 i).1 (ho3 i).2.1).trans_eq
        (by ring)
    rw [halg]; exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq
      (by dsimp only [K_dc4]; ring)
  rw [rkmkStagesF_eq_dexpInvTrunc]
  have htail4 : ‖NumericalAnalysis.dexpInvTrunc j Θ Ai - NumericalAnalysis.dexpInvTrunc 3 Θ Ai‖ ≤
      16 * ρ ^ 4 * M₀ ^ 5 * h ^ 4 :=
    (norm_dexpInvTrunc_sub_three_order_le hj (hθ_half i)).trans
      ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hF0 i).1 4) (hM₀ _ (hnode i))
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hsp4 : NumericalAnalysis.dexpInvTrunc j Θ Ai - (A₀ + (h * T.nodes i) • A₁ +
        (h ^ 2 * T.nodes i ^ 2 / 2) • A₂ + (h ^ 3 * T.nodes i ^ 3 / 6) • A₃ -
        (h ^ 2 * (T.nodes i ^ 2 - d_vec i) / 2) • C₀₁ -
        (h ^ 3 * (T.nodes i ^ 3 - e_vec i) / 4) • C₀₂ +
        (h ^ 3 * (T.nodes i ^ 3 / 12 - T.nodes i * d_vec i / 12 -
          e_vec i / 4 + q_vec i / 4)) • C₀₀₁) =
      (NumericalAnalysis.dexpInvTrunc j Θ Ai - NumericalAnalysis.dexpInvTrunc 3 Θ Ai) +
      (1 / 12 : ℝ) • ((Θ * (Θ * Ai - Ai * Θ) - (Θ * Ai - Ai * Θ) * Θ) -
        (h ^ 3 * T.nodes i * (T.nodes i ^ 2 - d_vec i)) • C₀₀₁) -
      (1 / 2 : ℝ) • ((Θ * Ai - Ai * Θ) - ((h ^ 2 * (T.nodes i ^ 2 - d_vec i)) • C₀₁ +
        (h ^ 3 * (T.nodes i ^ 3 - e_vec i) / 2) • C₀₂ +
        (h ^ 3 * (e_vec i - q_vec i) / 2) • C₀₀₁)) +
      (Ai - (A₀ + (h * T.nodes i) • A₁ + (h ^ 2 * T.nodes i ^ 2 / 2) • A₂ +
        (h ^ 3 * T.nodes i ^ 3 / 6) • A₃)) := by
    rw [NumericalAnalysis.dexpInvTrunc_three_order]
    simp only [smul_sub, smul_add, smul_smul]
    rw [show (1 / 2 : ℝ) * (h ^ 2 * (T.nodes i ^ 2 - d_vec i)) =
        h ^ 2 * (T.nodes i ^ 2 - d_vec i) / 2 by ring,
      show (1 / 2 : ℝ) * (h ^ 3 * (T.nodes i ^ 3 - e_vec i) / 2) =
        h ^ 3 * (T.nodes i ^ 3 - e_vec i) / 4 by ring,
      ← show (1 / 12 : ℝ) * (h ^ 3 * T.nodes i * (T.nodes i ^ 2 - d_vec i)) -
        (1 / 2 : ℝ) * (h ^ 3 * (e_vec i - q_vec i) / 2) =
        h ^ 3 * (T.nodes i ^ 3 / 12 - T.nodes i * d_vec i / 12 - e_vec i / 4 + q_vec i / 4) by
        ring, sub_smul]; abel
  have hd_bnd : ‖(1 / 12 : ℝ) • ((Θ * (Θ * Ai - Ai * Θ) - (Θ * Ai - Ai * Θ) * Θ) -
      (h ^ 3 * T.nodes i * (T.nodes i ^ 2 - d_vec i)) • C₀₀₁)‖ ≤ K_dc4 / 12 * h ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hdcomm4 (by norm_num)).trans_eq (by ring)
  have hc_bnd : ‖(1 / 2 : ℝ) • ((Θ * Ai - Ai * Θ) - ((h ^ 2 * (T.nodes i ^ 2 - d_vec i)) • C₀₁ +
      (h ^ 3 * (T.nodes i ^ 3 - e_vec i) / 2) • C₀₂ +
      (h ^ 3 * (e_vec i - q_vec i) / 2) • C₀₀₁))‖ ≤ K_c4 / 2 * h ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hcomm4 (by norm_num)).trans_eq (by ring)
  dsimp only; rw [hsp4]; exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add htail4 hd_bnd)) hc_bnd))
    (hA_diff4 i))).trans_eq
    (by dsimp only [rkmkOrderFourStageConst, ks, rkmk4Order3Consts, ρ, K_c4, K_dc4]; ring)
end RKMK4Convergence

section RKMK4MainTheorems
variable {s : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
private lemma rkmk4_butcher_poly_sum (T : ButcherTableau s) (hT : T.IsOrderFour)
    (A₀ A₁ A₂ A₃ C₀₁ C₀₂ C₀₀₁ : R) (h : ℝ) :
    h • ∑ i : Fin s, T.weights i • (
      let c := T.nodes i
      let d := ∑ l : Fin s, T.matrix i l * T.nodes l
      let e := ∑ l : Fin s, T.matrix i l * T.nodes l ^ 2
      let q := ∑ l : Fin s, T.matrix i l * (∑ m : Fin s, T.matrix l m * T.nodes m)
      A₀ + (h * c) • A₁ + (h ^ 2 * c ^ 2 / 2) • A₂ + (h ^ 3 * c ^ 3 / 6) • A₃ -
        (h ^ 2 * (c ^ 2 - d) / 2) • C₀₁ - (h ^ 3 * (c ^ 3 - e) / 4) • C₀₂ +
        (h ^ 3 * (c ^ 3 / 12 - c * d / 12 - e / 4 + q / 4)) • C₀₀₁) =
      h • A₀ + (h ^ 2 / 2) • A₁ + (h ^ 3 / 6) • A₂ + (h ^ 4 / 24) • A₃ -
        (h ^ 3 / 12) • C₀₁ - (h ^ 4 / 24) • C₀₂ := by
  have ho1 : ∑ i : Fin s, T.weights i = 1 := isOrderOne_iff.mp hT.isOrderOne
  have ho2 : ∑ i : Fin s, T.weights i * T.nodes i = 1 / 2 := (isOrderTwo_iff.mp hT.isOrderTwo).2
  have ho3a : ∑ i : Fin s, T.weights i * T.nodes i ^ 2 = 1 / 3 :=
    (isOrderThree_iff.mp hT.isOrderThree).2.1
  have ho3b : ∑ i : Fin s, ∑ l : Fin s, T.weights i * T.matrix i l * T.nodes l = 1 / 6 :=
    (isOrderThree_iff.mp hT.isOrderThree).2.2
  obtain ⟨_, ho4a, ho4b, ho4c, ho4d⟩ := isOrderFour_iff.mp hT
  have hd_sum : ∑ i : Fin s, T.weights i * (∑ l : Fin s, T.matrix i l * T.nodes l) = 1 / 6 := by
    rw [← ho3b]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have he_sum : ∑ i : Fin s, T.weights i * (∑ l : Fin s, T.matrix i l * T.nodes l ^ 2) =
      1 / 12 := by
    rw [← ho4c]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hcd_sum : ∑ i : Fin s, T.weights i * (T.nodes i *
      ∑ l : Fin s, T.matrix i l * T.nodes l) = 1 / 8 := by
    rw [← ho4b]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hq_sum : ∑ i : Fin s, T.weights i * (∑ l : Fin s, T.matrix i l *
      ∑ m : Fin s, T.matrix l m * T.nodes m) = 1 / 24 := by
    rw [← ho4d]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
  dsimp only
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have sc (g : Fin s → ℝ) (v : R) :
      h • ∑ i : Fin s, T.weights i • (g i • v) = (h * ∑ i : Fin s, T.weights i * g i) • v := by
    simp only [smul_smul, ← Finset.sum_smul]
  have s0 : h • ∑ i : Fin s, T.weights i • A₀ = h • A₀ := by
    rw [← Finset.sum_smul, ho1, one_smul]
  rw [s0, sc _ A₁, sc _ A₂, sc _ A₃, sc _ C₀₁, sc _ C₀₂, sc _ C₀₀₁]
  have c1 : h * ∑ i : Fin s, T.weights i * (h * T.nodes i) = h ^ 2 / 2 := by
    simp_rw [mul_left_comm (T.weights _) h, ← Finset.mul_sum, ho2]; ring
  have c2 : h * ∑ i : Fin s, T.weights i * (h ^ 2 * T.nodes i ^ 2 / 2) = h ^ 3 / 6 := by
    have : (∑ i : Fin s, T.weights i * (h ^ 2 * T.nodes i ^ 2 / 2)) =
        (h ^ 2 / 2) * ∑ i : Fin s, T.weights i * T.nodes i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, ho3a]; ring
  have c3 : h * ∑ i : Fin s, T.weights i * (h ^ 3 * T.nodes i ^ 3 / 6) = h ^ 4 / 24 := by
    have : (∑ i : Fin s, T.weights i * (h ^ 3 * T.nodes i ^ 3 / 6)) =
        (h ^ 3 / 6) * ∑ i : Fin s, T.weights i * T.nodes i ^ 3 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, ho4a]; ring
  have c4 : h * ∑ i : Fin s, T.weights i *
      (h ^ 2 * (T.nodes i ^ 2 - ∑ l : Fin s, T.matrix i l * T.nodes l) / 2) = h ^ 3 / 12 := by
    have : (∑ i : Fin s, T.weights i *
          (h ^ 2 * (T.nodes i ^ 2 - ∑ l : Fin s, T.matrix i l * T.nodes l) / 2)) =
        (h ^ 2 / 2) * ((∑ i : Fin s, T.weights i * T.nodes i ^ 2) -
          ∑ i : Fin s, T.weights i * ∑ l : Fin s, T.matrix i l * T.nodes l) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, ho3a, hd_sum]; ring
  have c5 : h * ∑ i : Fin s, T.weights i *
      (h ^ 3 * (T.nodes i ^ 3 - ∑ l : Fin s, T.matrix i l * T.nodes l ^ 2) / 4) = h ^ 4 / 24 := by
    have : (∑ i : Fin s, T.weights i *
          (h ^ 3 * (T.nodes i ^ 3 - ∑ l : Fin s, T.matrix i l * T.nodes l ^ 2) / 4)) =
        (h ^ 3 / 4) * ((∑ i : Fin s, T.weights i * T.nodes i ^ 3) -
          ∑ i : Fin s, T.weights i * ∑ l : Fin s, T.matrix i l * T.nodes l ^ 2) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, ho4a, he_sum]; ring
  have c6 : h * ∑ i : Fin s, T.weights i * (h ^ 3 * (T.nodes i ^ 3 / 12 -
      T.nodes i * (∑ l : Fin s, T.matrix i l * T.nodes l) / 12 -
      (∑ l : Fin s, T.matrix i l * T.nodes l ^ 2) / 4 +
      (∑ l : Fin s, T.matrix i l * ∑ m : Fin s, T.matrix l m * T.nodes m) / 4)) = 0 := by
    have : (∑ i : Fin s, T.weights i * (h ^ 3 * (T.nodes i ^ 3 / 12 -
          T.nodes i * (∑ l : Fin s, T.matrix i l * T.nodes l) / 12 -
          (∑ l : Fin s, T.matrix i l * T.nodes l ^ 2) / 4 +
          (∑ l : Fin s, T.matrix i l * ∑ m : Fin s, T.matrix l m * T.nodes m) / 4))) =
        (h ^ 3 / 12) * (∑ i : Fin s, T.weights i * T.nodes i ^ 3) -
        (h ^ 3 / 12) * (∑ i : Fin s, T.weights i *
          (T.nodes i * ∑ l : Fin s, T.matrix i l * T.nodes l)) -
        (h ^ 3 / 4) * (∑ i : Fin s, T.weights i * ∑ l : Fin s, T.matrix i l * T.nodes l ^ 2) +
        (h ^ 3 / 4) * (∑ i : Fin s, T.weights i *
          ∑ l : Fin s, T.matrix i l * ∑ m : Fin s, T.matrix l m * T.nodes m) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, ho4a, hcd_sum, he_sum, hq_sum]; ring
  rw [c1, c2, c3, c4, c5, c6, zero_smul, add_zero]

private lemma norm_magnus4Gen_sub_origin_poly_le {A A' A'' A''' A'''' : ℝ → R}
    {T_end t h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T_end)
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hA''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A'' (A''' u) (Icc 0 T_end) u)
    (hA'''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A''' (A'''' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀) (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂) (hM₃ : ∀ u ∈ Icc 0 T_end, ‖A''' u‖ ≤ M₃)
    (hM₄ : ∀ u ∈ Icc 0 T_end, ‖A'''' u‖ ≤ M₄) :
    ‖NumericalAnalysis.magnus4Gen A A' A'' t h -
        (h • A t + (h ^ 2 / 2) • A' t + (h ^ 3 / 6) • A'' t + (h ^ 4 / 24) • A''' t -
          (h ^ 3 / 12) • (A t * A' t - A' t * A t) -
          (h ^ 4 / 24) • (A t * A'' t - A'' t * A t))‖ ≤
      (M₄ / 128 + M₀ * M₃ / 48 + M₁ * M₂ / 16) * h ^ 5 := by
  have hT_nn : 0 ≤ T_end := by linarith
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hT_nn⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT_nn⟩)
  have ht_mem : t ∈ Icc 0 T_end := ⟨ht0, by linarith⟩
  have hmid_mem : t + h / 2 ∈ Icc 0 T_end := ⟨by linarith, by linarith⟩
  have hd_A := rkmk4_node_taylor_diffs hh ht0 htT (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    hA' hA'' hA''' hA'''' hM₁ hM₂ hM₃ hM₄
  rw [show t + h * (1 / 2 : ℝ) = t + h / 2 by ring,
    show h * (1 / 2 : ℝ) = h / 2 by ring] at hd_A
  have hA_mid : ‖A (t + h / 2) - (A t + (h / 2) • A' t + (h ^ 2 / 8) • A'' t +
      (h ^ 3 / 48) • A''' t)‖ ≤ M₄ / 384 * h ^ 4 := by
    have h4 := hd_A.2.2.2
    rw [show (h / 2) ^ 2 / 2 = h ^ 2 / 8 by ring,
      show (h / 2) ^ 3 / 6 = h ^ 3 / 48 by ring] at h4
    exact h4.trans_eq (by ring)
  have hA_lip2 : ‖A (t + h / 2) - (A t + (h / 2) • A' t)‖ ≤ M₂ / 8 * h ^ 2 :=
    hd_A.2.1.trans_eq (by ring)
  have hmid_sub : t + h / 2 - t = h / 2 := add_sub_cancel_left t _
  have habs : |h / 2| = h / 2 := abs_of_nonneg (by positivity)
  have hA1_lip : ‖A' (t + h / 2) - A' t‖ ≤ M₂ / 2 * h := by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hA'' hM₂ (convex_Icc 0 T_end)
      ht_mem hmid_mem
    rw [hmid_sub, Real.norm_eq_abs, habs] at hm; exact hm.trans_eq (by ring)
  have hA1_mid : ‖A' (t + h / 2) - (A' t + (h / 2) • A'' t)‖ ≤ M₃ / 8 * h ^ 2 := by
    let d' := NumericalAnalysis.derivChain5 A' A'' A''' A'''' A''''
    have ht := NumericalAnalysis.norm_taylor_chain_le 1 (d := d')
      (fun k hk u hu ↦ by interval_cases k <;> [exact hA'' u hu; exact hA''' u hu])
      hM₃ ht_mem hmid_mem
    rw [hmid_sub, habs] at ht
    simpa [Finset.sum_range_succ, d', NumericalAnalysis.derivChain5] using ht.trans_eq (by ring)
  have hA2_mid : ‖A'' (t + h / 2) - (A'' t + (h / 2) • A''' t)‖ ≤ M₄ / 8 * h ^ 2 := by
    let d'' := NumericalAnalysis.derivChain5 A'' A''' A'''' A'''' A''''
    have ht := NumericalAnalysis.norm_taylor_chain_le 1 (d := d'')
      (fun k hk u hu ↦ by interval_cases k <;> [exact hA''' u hu; exact hA'''' u hu])
      hM₄ ht_mem hmid_mem
    rw [hmid_sub, habs] at ht
    simpa [Finset.sum_range_succ, d'', NumericalAnalysis.derivChain5] using ht.trans_eq (by ring)
  have hcomm_mid : ‖(A (t + h / 2) * A' (t + h / 2) - A' (t + h / 2) * A (t + h / 2)) -
      ((A t * A' t - A' t * A t) + (h / 2) • (A t * A'' t - A'' t * A t))‖ ≤
      (M₀ * M₃ / 4 + 3 * M₁ * M₂ / 4) * h ^ 2 := by
    let rA2 := A (t + h / 2) - (A t + (h / 2) • A' t)
    let rA1 := A' (t + h / 2) - (A' t + (h / 2) • A'' t)
    have hsp : (A (t + h / 2) * A' (t + h / 2) - A' (t + h / 2) * A (t + h / 2)) -
          ((A t * A' t - A' t * A t) + (h / 2) • (A t * A'' t - A'' t * A t)) =
        (A t * rA1 - rA1 * A t) +
          (((h / 2) • A' t) * (A' (t + h / 2) - A' t) -
            (A' (t + h / 2) - A' t) * ((h / 2) • A' t)) +
          (rA2 * A' (t + h / 2) - A' (t + h / 2) * rA2) := by
      have ha : A (t + h / 2) = A t + (h / 2) • A' t + rA2 := by dsimp only [rA2]; abel
      have hb : A' (t + h / 2) = A' t + (h / 2) • A'' t + rA1 := by dsimp only [rA1]; abel
      have h11 := NumericalAnalysis.comm_smul_left (h / 2) (A' t) (A' t)
      rw [sub_self, smul_zero] at h11
      have hs1 : A t * A' (t + h / 2) - A' (t + h / 2) * A t =
          (A t * A' t - A' t * A t) + (h / 2) • (A t * A'' t - A'' t * A t) +
            (A t * rA1 - rA1 * A t) := by
        rw [hb]; simp only [mul_add, add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          smul_sub]; abel
      have hs2 : ((h / 2) • A' t) * A' (t + h / 2) - A' (t + h / 2) * ((h / 2) • A' t) =
          ((h / 2) • A' t) * (A' (t + h / 2) - A' t) -
            (A' (t + h / 2) - A' t) * ((h / 2) • A' t) := by
        rw [show ((h / 2) • A' t) * (A' (t + h / 2) - A' t) -
            (A' (t + h / 2) - A' t) * ((h / 2) • A' t) =
          (((h / 2) • A' t) * A' (t + h / 2) - A' (t + h / 2) * ((h / 2) • A' t)) -
          (((h / 2) • A' t) * A' t - A' t * ((h / 2) • A' t)) by
            simp only [mul_sub, sub_mul]; abel, h11, sub_zero]
      have hs0 : A (t + h / 2) * A' (t + h / 2) - A' (t + h / 2) * A (t + h / 2) =
          (A t * A' (t + h / 2) - A' (t + h / 2) * A t) +
            (((h / 2) • A' t) * A' (t + h / 2) - A' (t + h / 2) * ((h / 2) • A' t)) +
            (rA2 * A' (t + h / 2) - A' (t + h / 2) * rA2) := by
        conv_lhs => rw [ha]
        simp only [add_mul, mul_add]; abel
      rw [hs0, hs1, hs2]; abel
    have hA1s : ‖(h / 2) • A' t‖ ≤ h / 2 * M₁ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hM₁ _ ht_mem) (by positivity)
    have ht1 : ‖A t * rA1 - rA1 * A t‖ ≤ M₀ * M₃ / 4 * h ^ 2 :=
      (NumericalAnalysis.norm_comm_le_of_le hM₀_nn (hM₀ _ ht_mem) hA1_mid).trans_eq (by ring)
    have ht2 : ‖((h / 2) • A' t) * (A' (t + h / 2) - A' t) -
        (A' (t + h / 2) - A' t) * ((h / 2) • A' t)‖ ≤ M₁ * M₂ / 2 * h ^ 2 :=
      (NumericalAnalysis.norm_comm_le_of_le (by positivity) hA1s hA1_lip).trans_eq (by ring)
    have ht3 : ‖rA2 * A' (t + h / 2) - A' (t + h / 2) * rA2‖ ≤ M₁ * M₂ / 4 * h ^ 2 :=
      (NumericalAnalysis.norm_comm_le_of_le (by positivity) hA_lip2 (hM₁ _ hmid_mem)).trans_eq
        (by ring)
    rw [hsp]; exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ht1 ht2)) ht3)).trans_eq (by ring)
  have hsp : NumericalAnalysis.magnus4Gen A A' A'' t h -
        (h • A t + (h ^ 2 / 2) • A' t + (h ^ 3 / 6) • A'' t + (h ^ 4 / 24) • A''' t -
          (h ^ 3 / 12) • (A t * A' t - A' t * A t) -
          (h ^ 4 / 24) • (A t * A'' t - A'' t * A t)) =
      h • (A (t + h / 2) - (A t + (h / 2) • A' t + (h ^ 2 / 8) • A'' t + (h ^ 3 / 48) • A''' t)) +
      (h ^ 3 / 24 : ℝ) • (A'' (t + h / 2) - (A'' t + (h / 2) • A''' t)) -
      (h ^ 3 / 12 : ℝ) • ((A (t + h / 2) * A' (t + h / 2) - A' (t + h / 2) * A (t + h / 2)) -
        ((A t * A' t - A' t * A t) + (h / 2) • (A t * A'' t - A'' t * A t))) := by
    rw [NumericalAnalysis.magnus4Gen_def]; simp only [smul_add, smul_sub, smul_smul]; module
  have ht1 : ‖h • (A (t + h / 2) - (A t + (h / 2) • A' t + (h ^ 2 / 8) • A'' t +
      (h ^ 3 / 48) • A''' t))‖ ≤ M₄ / 384 * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    exact (mul_le_mul_of_nonneg_left hA_mid hh).trans_eq (by ring)
  have ht2 : ‖(h ^ 3 / 24 : ℝ) • (A'' (t + h / 2) - (A'' t + (h / 2) • A''' t))‖ ≤
      M₄ / 192 * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hA2_mid (by positivity)).trans_eq (by ring)
  have ht3 : ‖(h ^ 3 / 12 : ℝ) • ((A (t + h / 2) * A' (t + h / 2) -
        A' (t + h / 2) * A (t + h / 2)) -
      ((A t * A' t - A' t * A t) + (h / 2) • (A t * A'' t - A'' t * A t)))‖ ≤
      (M₀ * M₃ / 48 + M₁ * M₂ / 16) * h ^ 5 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hcomm_mid (by positivity)).trans_eq (by ring)
  rw [hsp]; exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ht1 ht2)) ht3)).trans_eq (by ring)

/-- **Fifth-Order Lie-Algebra Matching of Explicit Order-4 RKMK and Magnus4**:
for any explicit, node-consistent, order-4 Butcher tableau `T` with nodes in `[0, 1]`, `3 ≤ j`,
a $C^4$ curve `(A, A', A'', A''', A'''')` on `[0, T_end]`, and
`h * T.rowSumNorm * (2 * M₀) ≤ 1 / 2`,
`‖T.rkmkExplicitInc j A t h - magnus4Gen A A' A'' t h‖ ≤ C * h ^ 5`. -/
theorem norm_rkmkExplicitInc_sub_magnus4Gen_le (T : ButcherTableau s) {j : ℕ} (hj : 3 ≤ j)
    (hT_exp : T.IsExplicit) (hT_nc : T.IsNodeConsistent) (hT_ord : T.IsOrderFour)
    (hc : ∀ i : Fin s, T.nodes i ∈ Icc (0 : ℝ) 1)
    {A A' A'' A''' A'''' : ℝ → R} {T_end t h M₀ M₁ M₂ M₃ M₄ : ℝ}
    (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T_end)
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hA''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A'' (A''' u) (Icc 0 T_end) u)
    (hA'''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A''' (A'''' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀) (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂) (hM₃ : ∀ u ∈ Icc 0 T_end, ‖A''' u‖ ≤ M₃)
    (hM₄ : ∀ u ∈ Icc 0 T_end, ‖A'''' u‖ ≤ M₄)
    (hbound : h * T.rowSumNorm * (2 * M₀) ≤ 1 / 2) :
    ‖T.rkmkExplicitInc j A t h - NumericalAnalysis.magnus4Gen A A' A'' t h‖ ≤
      rkmkOrderFourIncConst T.rowSumNorm T.weightNorm M₀ M₁ M₂ M₃ M₄ * h ^ 5 := by
  have hstage := rkmk4_stage_approx T hj hT_exp hT_nc hc hh ht0 htT hA' hA'' hA''' hA''''
    hM₀ hM₁ hM₂ hM₃ hM₄ hbound
  let P_mag : R := h • A t + (h ^ 2 / 2) • A' t + (h ^ 3 / 6) • A'' t + (h ^ 4 / 24) • A''' t -
    (h ^ 3 / 12) • (A t * A' t - A' t * A t) - (h ^ 4 / 24) • (A t * A'' t - A'' t * A t)
  have hinc_err : ‖T.rkmkExplicitInc j A t h - P_mag‖ ≤
      T.weightNorm * rkmkOrderFourStageConst T.rowSumNorm M₀ M₁ M₂ M₃ M₄ * h ^ 5 := by
    have hpoly := rkmk4_butcher_poly_sum T hT_ord (A t) (A' t) (A'' t) (A''' t)
      (A t * A' t - A' t * A t) (A t * A'' t - A'' t * A t)
      (A t * (A t * A' t - A' t * A t) - (A t * A' t - A' t * A t) * A t) h
    rw [show P_mag = _ from hpoly.symm, rkmkExplicitInc_def, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hh, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
    exact (mul_le_mul_of_nonneg_left (norm_weight_sum_le T hstage) hh).trans_eq (by ring)
  have hmag_err := norm_magnus4Gen_sub_origin_poly_le hh ht0 htT hA' hA'' hA''' hA''''
    hM₀ hM₁ hM₂ hM₃ hM₄
  have htri := (norm_sub_le (T.rkmkExplicitInc j A t h - P_mag)
    (NumericalAnalysis.magnus4Gen A A' A'' t h - P_mag)).trans (add_le_add hinc_err hmag_err)
  rw [sub_sub_sub_cancel_right] at htri
  exact htri.trans_eq (by dsimp only [rkmkOrderFourIncConst]; ring)

/-- **Local Fifth-Order Truncation Error of Explicit Order-4 RKMK**:
on `[t, t + h] ⊆ [0, T_end]` with `3 ≤ j`, `T` explicit, node-consistent, order-4, nodes in
`[0, 1]`, `A` of class $C^4$, and `h * ((1 + T.rowSumNorm + T.weightNorm) * (2 * M₀)) < 1 / 2`,
`‖T.rkmkExplicitStep j A t h Y - dysonSeries (A ∘ (t + ·)) h * Y‖ ≤ C_loc * h ^ 5 * ‖Y‖`. -/
theorem norm_rkmkExplicitStep_orderFour_local_le [CompleteSpace R] (T : ButcherTableau s) {j : ℕ}
    (hj : 3 ≤ j) (hT_exp : T.IsExplicit) (hT_nc : T.IsNodeConsistent) (hT_ord : T.IsOrderFour)
    (hc : ∀ i : Fin s, T.nodes i ∈ Icc (0 : ℝ) 1)
    {A A' A'' A''' A'''' : ℝ → R} {T_end t h M₀ M₁ M₂ M₃ M₄ : ℝ}
    (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T_end)
    (hA_cont : ContinuousOn A (Icc 0 T_end))
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hA''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A'' (A''' u) (Icc 0 T_end) u)
    (hA'''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A''' (A'''' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀) (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂) (hM₃ : ∀ u ∈ Icc 0 T_end, ‖A''' u‖ ≤ M₃)
    (hM₄ : ∀ u ∈ Icc 0 T_end, ‖A'''' u‖ ≤ M₄)
    (hbound : h * ((1 + T.rowSumNorm + T.weightNorm) * (2 * M₀)) < 1 / 2) (Y : R) :
    ‖T.rkmkExplicitStep j A t h Y - LieGroup.dysonSeries (fun u ↦ A (t + u)) h * Y‖ ≤
      Real.exp 1 * (rkmkOrderFourIncConst T.rowSumNorm T.weightNorm M₀ M₁ M₂ M₃ M₄ +
        (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
          5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5)) * h ^ 5 * ‖Y‖ := by
  have hT_nn : 0 ≤ T_end := by linarith
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hbound_stage : h * T.rowSumNorm * (2 * M₀) ≤ 1 / 2 := by
    have : T.rowSumNorm ≤ 1 + T.rowSumNorm + T.weightNorm := by linarith [T.weightNorm_nonneg]
    have h1 : h * T.rowSumNorm * (2 * M₀) ≤ h * ((1 + T.rowSumNorm + T.weightNorm) * (2 * M₀)) := by
      rw [mul_assoc]; gcongr
    exact h1.trans hbound.le
  have hbound_M₀ : h * M₀ < 1 / 2 := by
    have : M₀ ≤ (1 + T.rowSumNorm + T.weightNorm) * (2 * M₀) := by
      have := T.rowSumNorm_nonneg; have := T.weightNorm_nonneg; nlinarith
    exact (mul_le_mul_of_nonneg_left this hh).trans_lt hbound
  let f : ℝ → R := fun u ↦ A (t + u)
  have hsub : MapsTo (fun u : ℝ ↦ t + u) (Icc 0 h) (Icc 0 T_end) := fun u hu ↦
    ⟨add_nonneg ht0 hu.1, by linarith [hu.2]⟩
  have hf_cont : ContinuousOn f (Icc 0 h) :=
    hA_cont.comp (continuous_const.add continuous_id).continuousOn hsub
  have h_int_half : ∫ u in (0 : ℝ)..h, ‖f u‖ < 1 / 2 :=
    ((intervalIntegral.integral_mono_on hh
      ((continuous_norm.comp_continuousOn hf_cont).intervalIntegrable_of_Icc hh)
      (intervalIntegrable_const (c := M₀)) fun u hu ↦ hM₀ _ (hsub hu)).trans_eq
      (by simp)).trans_lt hbound_M₀
  have hinc_bnd : ‖T.rkmkExplicitInc j A t h‖ ≤ 1 := by
    rw [rkmkExplicitInc_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    have hsum := norm_weight_sum_le T fun i ↦
      (rkmk_stage_apriori T j hh ht0 htT hc hM₀ hbound_stage i).2
    have h2 : h * (T.weightNorm * (2 * M₀)) ≤
        h * ((1 + T.rowSumNorm + T.weightNorm) * (2 * M₀)) := by
      have : T.weightNorm ≤ 1 + T.rowSumNorm + T.weightNorm := by linarith [T.rowSumNorm_nonneg]
      gcongr
    exact ((mul_le_mul_of_nonneg_left hsum hh).trans (h2.trans hbound.le)).trans (by norm_num)
  have hmsum_bnd : ‖LieGroup.magnusSum f h‖ ≤ 1 :=
    (LieGroup.norm_magnusSum_le hh hf_cont h_int_half.le ⟨hh, le_rfl⟩).trans
      (sub_le_self 1 (Real.sqrt_nonneg _))
  have hdiff_rkmk := norm_rkmkExplicitInc_sub_magnus4Gen_le T hj hT_exp hT_nc hT_ord hc hh ht0 htT
    hA' hA'' hA''' hA'''' hM₀ hM₁ hM₂ hM₃ hM₄ hbound_stage
  have hdiff_mag : ‖NumericalAnalysis.magnus4Gen A A' A'' t h - LieGroup.magnusSum f h‖ ≤
      (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
        5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5) * h ^ 5 := by
    rw [norm_sub_rev]
    have hmag_eq : NumericalAnalysis.magnus4Gen (fun s ↦ A (t + s)) (fun s ↦ A' (t + s))
        (fun s ↦ A'' (t + s)) 0 h = NumericalAnalysis.magnus4Gen A A' A'' t h := by
      simp [NumericalAnalysis.magnus4Gen_def]
    rw [← hmag_eq]
    exact NumericalAnalysis.norm_magnusSum_sub_magnus4Gen_le hh hf_cont
      (NumericalAnalysis.hasDerivWithinAt_shift ht0 htT hA')
      (NumericalAnalysis.hasDerivWithinAt_shift ht0 htT hA'')
      (NumericalAnalysis.hasDerivWithinAt_shift ht0 htT hA''')
      (NumericalAnalysis.hasDerivWithinAt_shift ht0 htT hA'''')
      (fun u hu ↦ hM₀ _ (hsub hu)) (fun u hu ↦ hM₁ _ (hsub hu)) (fun u hu ↦ hM₂ _ (hsub hu))
      (fun u hu ↦ hM₃ _ (hsub hu)) (fun u hu ↦ hM₄ _ (hsub hu)) hbound_M₀.le
  have hdiff_inc : ‖T.rkmkExplicitInc j A t h - LieGroup.magnusSum f h‖ ≤
      (rkmkOrderFourIncConst T.rowSumNorm T.weightNorm M₀ M₁ M₂ M₃ M₄ +
        (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
          5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5)) * h ^ 5 := by
    have htri := (norm_add_le
      (T.rkmkExplicitInc j A t h - NumericalAnalysis.magnus4Gen A A' A'' t h)
      (NumericalAnalysis.magnus4Gen A A' A'' t h - LieGroup.magnusSum f h)).trans
      (add_le_add hdiff_rkmk hdiff_mag)
    rw [sub_add_sub_cancel] at htri; exact htri.trans_eq (by ring)
  have hexp_eq : LieGroup.dysonSeries f h = NormedSpace.exp (LieGroup.magnusSum f h) :=
    (LieGroup.exp_magnusSum_eq_dysonSeries hh hf_cont h_int_half ⟨hh, le_rfl⟩).symm
  rw [rkmkExplicitStep_apply, hexp_eq, ← sub_mul]
  refine (norm_mul_le _ Y).trans ?_
  have hexp := (NumericalAnalysis.norm_exp_sub_exp_le hinc_bnd hmsum_bnd).trans
    (mul_le_mul_of_nonneg_left hdiff_inc (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq (by ring)

/-- **Global Order-4 Convergence of Explicit RKMK**:
for any explicit, node-consistent, order-4 tableau `T` with nodes in `[0, 1]`, `3 ≤ j`, and
`k * h ≤ T_end`, `‖T.rkmkExplicitRollout j A 0 h 1 k - dysonSeries A (k * h)‖ = O(h ^ 4)`. -/
theorem norm_rkmkExplicitRollout_orderFour_sub_dysonSeries_le [CompleteSpace R]
    (T : ButcherTableau s) {j : ℕ} (hj : 3 ≤ j) (hT_exp : T.IsExplicit)
    (hT_nc : T.IsNodeConsistent) (hT_ord : T.IsOrderFour)
    (hc : ∀ i : Fin s, T.nodes i ∈ Icc (0 : ℝ) 1)
    {A A' A'' A''' A'''' : ℝ → R} {T_end h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h)
    (hA_cont : ContinuousOn A (Icc 0 T_end))
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hA''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A'' (A''' u) (Icc 0 T_end) u)
    (hA'''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A''' (A'''' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀) (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂) (hM₃ : ∀ u ∈ Icc 0 T_end, ‖A''' u‖ ≤ M₃)
    (hM₄ : ∀ u ∈ Icc 0 T_end, ‖A'''' u‖ ≤ M₄)
    (hbound : h * ((1 + T.rowSumNorm + T.weightNorm) * (2 * M₀)) < 1 / 2)
    {k : ℕ} (hkT : (k : ℝ) * h ≤ T_end) :
    let C_loc : ℝ := Real.exp 1 *
      (rkmkOrderFourIncConst T.rowSumNorm T.weightNorm M₀ M₁ M₂ M₃ M₄ +
        (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
          5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5))
    ‖T.rkmkExplicitRollout j A 0 h 1 k - LieGroup.dysonSeries A (k * h)‖ ≤
      ‖(1 : R)‖ * Real.exp (T_end * max (T.weightNorm * (2 * M₀)) M₀) * C_loc * T_end * h ^ 4 := by
  intro C_loc
  have hT_nn : 0 ≤ T_end := (mul_nonneg (Nat.cast_nonneg k) hh).trans hkT
  have h0m : (0 : ℝ) ∈ Icc 0 T_end := ⟨le_rfl, hT_nn⟩
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 h0m)
  have hC_nn : 0 ≤ C_loc := by
    have hM₁_nn := (norm_nonneg _).trans (hM₁ 0 h0m)
    have hM₂_nn := (norm_nonneg _).trans (hM₂ 0 h0m)
    have hM₃_nn := (norm_nonneg _).trans (hM₃ 0 h0m)
    have hM₄_nn := (norm_nonneg _).trans (hM₄ 0 h0m)
    have hrc := rkmkOrderFourIncConst_nonneg T.rowSumNorm_nonneg T.weightNorm_nonneg
      hM₀_nn hM₁_nn hM₂_nn hM₃_nn hM₄_nn
    dsimp [C_loc]; positivity
  have hbound_stage : h * T.rowSumNorm * (2 * M₀) ≤ 1 / 2 := by
    have : T.rowSumNorm ≤ 1 + T.rowSumNorm + T.weightNorm := by linarith [T.weightNorm_nonneg]
    have h1 : h * T.rowSumNorm * (2 * M₀) ≤ h * ((1 + T.rowSumNorm + T.weightNorm) * (2 * M₀)) := by
      rw [mul_assoc]; gcongr
    exact h1.trans hbound.le
  have h_roll_eq : ∀ n : ℕ, T.rkmkExplicitRollout j A 0 h 1 n =
      Nat.rec (1 : R) (fun m cur ↦
        NumericalAnalysis.lieGroupExpStep (T.rkmkExplicitInc j A) (m * h) h cur) n := by
    intro n; induction n with
    | zero => rfl
    | succ m ih =>
      simp [rkmkExplicitRollout_succ, rkmkExplicitStep_apply,
        NumericalAnalysis.lieGroupExpStep_apply, ih]
  rw [h_roll_eq k]
  refine NumericalAnalysis.norm_expGenRollout_sub_dysonSeries_le_pow (p := 4)
    (Λ := T.weightNorm * (2 * M₀)) hh hC_nn (mul_nonneg T.weightNorm_nonneg
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩))))
    hA_cont hM₀ (fun t ht0 htT ↦ ?_) (fun t ht0 htT Y ↦ T.norm_rkmkExplicitStep_orderFour_local_le
      hj hT_exp hT_nc hT_ord hc hh ht0 htT hA_cont hA' hA'' hA''' hA''''
      hM₀ hM₁ hM₂ hM₃ hM₄ hbound Y) hkT
  rw [rkmkExplicitInc_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left (norm_weight_sum_le T fun i ↦
    (rkmk_stage_apriori T j hh ht0 htT hc hM₀ hbound_stage i).2) hh
end RKMK4MainTheorems
end ButcherTableau

namespace NumericalAnalysis
section ClassicalRKMK4Corollaries
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
private lemma classicalRK4_hbound {M₀ h : ℝ} (hb : h * (6 * M₀) < 1 / 2) :
    h * ((1 + classicalRK4Tableau.rowSumNorm + classicalRK4Tableau.weightNorm) *
      (2 * M₀)) < 1 / 2 := by
  rw [classicalRK4Tableau_rowSumNorm, classicalRK4Tableau_weightNorm]
  simpa [show (1 + 1 + 1 : ℝ) * (2 * M₀) = 6 * M₀ by ring] using hb

/-- **Local Fifth-Order Truncation Error of Classical RKMK4 (`j = 3`)**. -/
theorem norm_rkmkExplicitStep_classicalRK4_local_le {A A' A'' A''' A'''' : ℝ → R}
    {T_end t h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T_end)
    (hA_cont : ContinuousOn A (Icc 0 T_end))
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hA''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A'' (A''' u) (Icc 0 T_end) u)
    (hA'''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A''' (A'''' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀) (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂) (hM₃ : ∀ u ∈ Icc 0 T_end, ‖A''' u‖ ≤ M₃)
    (hM₄ : ∀ u ∈ Icc 0 T_end, ‖A'''' u‖ ≤ M₄) (hbound : h * (6 * M₀) < 1 / 2) (Y : R) :
    ‖classicalRK4Tableau.rkmkExplicitStep 3 A t h Y -
        LieGroup.dysonSeries (fun u ↦ A (t + u)) h * Y‖ ≤
      Real.exp 1 * (ButcherTableau.rkmkOrderFourIncConst 1 1 M₀ M₁ M₂ M₃ M₄ +
        (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
          5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5)) * h ^ 5 * ‖Y‖ := by
  simpa [classicalRK4Tableau_rowSumNorm, classicalRK4Tableau_weightNorm] using
    classicalRK4Tableau.norm_rkmkExplicitStep_orderFour_local_le (j := 3) le_rfl
      classicalRK4Tableau_isExplicit classicalRK4Tableau_isNodeConsistent
      classicalRK4Tableau_isOrderFour classicalRK4Tableau_nodes_mem_Icc
      hh ht0 htT hA_cont hA' hA'' hA''' hA'''' hM₀ hM₁ hM₂ hM₃ hM₄
      (classicalRK4_hbound hbound) Y

/-- **Global Order-4 Convergence of Classical RKMK4 (`j = 3`)**. -/
theorem norm_rkmkExplicitRollout_classicalRK4_sub_dysonSeries_le
    {A A' A'' A''' A'''' : ℝ → R} {T_end h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h)
    (hA_cont : ContinuousOn A (Icc 0 T_end))
    (hA' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A (A' u) (Icc 0 T_end) u)
    (hA'' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A' (A'' u) (Icc 0 T_end) u)
    (hA''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A'' (A''' u) (Icc 0 T_end) u)
    (hA'''' : ∀ u ∈ Icc 0 T_end, HasDerivWithinAt A''' (A'''' u) (Icc 0 T_end) u)
    (hM₀ : ∀ u ∈ Icc 0 T_end, ‖A u‖ ≤ M₀) (hM₁ : ∀ u ∈ Icc 0 T_end, ‖A' u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 T_end, ‖A'' u‖ ≤ M₂) (hM₃ : ∀ u ∈ Icc 0 T_end, ‖A''' u‖ ≤ M₃)
    (hM₄ : ∀ u ∈ Icc 0 T_end, ‖A'''' u‖ ≤ M₄) (hbound : h * (6 * M₀) < 1 / 2)
    {k : ℕ} (hkT : (k : ℝ) * h ≤ T_end) :
    let C_loc : ℝ := Real.exp 1 *
      (ButcherTableau.rkmkOrderFourIncConst 1 1 M₀ M₁ M₂ M₃ M₄ +
        (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
          5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5))
    ‖classicalRK4Tableau.rkmkExplicitRollout 3 A 0 h 1 k -
        LieGroup.dysonSeries A (k * h)‖ ≤
      ‖(1 : R)‖ * Real.exp (T_end * (2 * M₀)) * C_loc * T_end * h ^ 4 := by
  have hT_nn : 0 ≤ T_end := (mul_nonneg (Nat.cast_nonneg k) hh).trans hkT
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hmax : max (2 * M₀) M₀ = 2 * M₀ := max_eq_left (by linarith)
  simpa [classicalRK4Tableau_rowSumNorm, classicalRK4Tableau_weightNorm, hmax] using
    classicalRK4Tableau.norm_rkmkExplicitRollout_orderFour_sub_dysonSeries_le (j := 3) le_rfl
      classicalRK4Tableau_isExplicit classicalRK4Tableau_isNodeConsistent
      classicalRK4Tableau_isOrderFour classicalRK4Tableau_nodes_mem_Icc
      hh hA_cont hA' hA'' hA''' hA'''' hM₀ hM₁ hM₂ hM₃ hM₄ (classicalRK4_hbound hbound) hkT
end ClassicalRKMK4Corollaries
end NumericalAnalysis
