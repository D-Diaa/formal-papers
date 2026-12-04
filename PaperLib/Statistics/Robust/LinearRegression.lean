/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Linear Regression, Square-Root Lasso, and Holder Dual Adversarial Risk

Deterministic worst-case robust linear regression over matrix perturbation sets, equivalence of
column-wise Euclidean perturbations with Square-Root Lasso (Xu, Caramanis, and Mannor 2008;
Belloni, Chernozhukov, and Wang 2011), and closed-form Hölder dual representation and convexity of
sample-wise $\ell_p$-adversarial linear regression risk:

1. **Empirical adversarial and Square-Root Lasso objectives**:
   `ProbabilityTheory.empiricalAdvRisk`, `ProbabilityTheory.dualAdvRisk`, and
   `ProbabilityTheory.sqrtLassoObj`, with nonnegativity and boundary-evaluation identities.
2. **Finite-dimensional $\ell_p$/$\ell_q$ Hölder duality and dual norm attainment**:
   `ProbabilityTheory.abs_dotProduct_le_lp_mul_lq` and
   `ProbabilityTheory.exists_norm_eq_one_and_dotProduct_eq` on `WithLp p (κ → ℝ)` and
   `WithLp q (κ → ℝ)` across all conjugate exponent pairs $p, q \in [1, \infty]$.
3. **Closed-form inner maximization and convexity of empirical adversarial risk**:
   `ProbabilityTheory.isGreatest_advPerturbation`, `ProbabilityTheory.empiricalAdvRisk_eq_dual`,
   `ProbabilityTheory.convexOn_dualAdvRisk`, and `ProbabilityTheory.convexOn_empiricalAdvRisk`.
4. **Worst-case robust linear risk and column-wise Square-Root Lasso equivalence**:
   `ProbabilityTheory.robustLinearRisk`, `ProbabilityTheory.colL2UncertaintySet`,
   `ProbabilityTheory.rowLpUncertaintySet`, `ProbabilityTheory.isGreatest_robustLinearRisk_colL2`,
   `ProbabilityTheory.robustLinearRisk_colL2_eq_sqrtLassoObj`,
   `ProbabilityTheory.isMinOn_robustLinearRisk_colL2_iff`,
   `ProbabilityTheory.setOf_isMinOn_robustLinearRisk_colL2_eq`,
   `ProbabilityTheory.convexOn_sqrtLassoObj`, `ProbabilityTheory.convexOn_robustLinearRisk_colL2`,
   and a non-diagonal `Fin 2` witness
   `ProbabilityTheory.exists_nontrivial_fin2_robustLinearRegression_witness`.

## Main declarations

* `ProbabilityTheory.empiricalAdvRisk`, `ProbabilityTheory.dualAdvRisk`,
  `ProbabilityTheory.sqrtLassoObj`.
* `ProbabilityTheory.abs_dotProduct_le_lp_mul_lq`,
  `ProbabilityTheory.exists_norm_eq_one_and_dotProduct_eq`.
* `ProbabilityTheory.isGreatest_advPerturbation`, `ProbabilityTheory.empiricalAdvRisk_eq_dual`,
  `ProbabilityTheory.convexOn_dualAdvRisk`, `ProbabilityTheory.convexOn_empiricalAdvRisk`.
* `ProbabilityTheory.robustLinearRisk`, `ProbabilityTheory.colL2UncertaintySet`,
  `ProbabilityTheory.rowLpUncertaintySet`.
* `ProbabilityTheory.isGreatest_robustLinearRisk_colL2`,
  `ProbabilityTheory.robustLinearRisk_colL2_eq_sqrtLassoObj`,
  `ProbabilityTheory.isMinOn_robustLinearRisk_colL2_iff`,
  `ProbabilityTheory.setOf_isMinOn_robustLinearRisk_colL2_eq`,
  `ProbabilityTheory.convexOn_sqrtLassoObj`, `ProbabilityTheory.convexOn_robustLinearRisk_colL2`,
  `ProbabilityTheory.exists_nontrivial_fin2_robustLinearRegression_witness`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### 1. Adversarial Risk and Square-Root Lasso Objectives -/

section Objectives

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Sample-wise empirical $\ell_p$-adversarial squared risk of linear predictor $\beta$ on design
matrix $X$ and responses $y$ at covariate perturbation radius $\delta$. -/
def empiricalAdvRisk (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Matrix ι κ ℝ) (y : ι → ℝ) (δ : ℝ)
    (β : κ → ℝ) : ℝ :=
  (∑ i : ι, sSup ((fun dx : WithLp p (κ → ℝ) ↦
    (y i - dotProduct (X i + dx.ofLp) β) ^ 2) ''
      Metric.closedBall (0 : WithLp p (κ → ℝ)) δ)) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.empiricalAdvRisk`. -/
lemma empiricalAdvRisk_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Matrix ι κ ℝ) (y : ι → ℝ) (δ : ℝ)
    (β : κ → ℝ) :
    empiricalAdvRisk p X y δ β =
      (∑ i : ι, sSup ((fun dx : WithLp p (κ → ℝ) ↦
        (y i - dotProduct (X i + dx.ofLp) β) ^ 2) ''
          Metric.closedBall (0 : WithLp p (κ → ℝ)) δ)) / (Fintype.card ι : ℝ) := by
  rfl

/-- Nonnegativity of `ProbabilityTheory.empiricalAdvRisk`. -/
theorem empiricalAdvRisk_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (δ : ℝ) (β : κ → ℝ) :
    0 ≤ empiricalAdvRisk p X y δ β := by
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Real.sSup_nonneg ?_) (Nat.cast_nonneg _)
  rintro _ ⟨dx, _, rfl⟩
  exact sq_nonneg _

/-- Closed-form Hölder dual representation of the empirical $\ell_p$-adversarial squared risk with
dual exponent $q$. -/
def dualAdvRisk (q : ℝ≥0∞) (X : Matrix ι κ ℝ) (y : ι → ℝ) (δ : ℝ)
    (β : κ → ℝ) : ℝ :=
  (∑ i : ι, (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) ^ 2) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.dualAdvRisk`. -/
lemma dualAdvRisk_def (q : ℝ≥0∞) (X : Matrix ι κ ℝ) (y : ι → ℝ) (δ : ℝ)
    (β : κ → ℝ) :
    dualAdvRisk q X y δ β =
      (∑ i : ι, (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) ^ 2) /
        (Fintype.card ι : ℝ) := by
  rfl

/-- Nonnegativity of `ProbabilityTheory.dualAdvRisk`. -/
theorem dualAdvRisk_nonneg (q : ℝ≥0∞) (X : Matrix ι κ ℝ) (y : ι → ℝ) (δ : ℝ)
    (β : κ → ℝ) :
    0 ≤ dualAdvRisk q X y δ β := by
  rw [dualAdvRisk_def]
  positivity

/-- At perturbation radius $\delta = 0$, `ProbabilityTheory.dualAdvRisk` reduces to the unpenalized
empirical mean squared error. -/
@[simp, grind =]
theorem dualAdvRisk_zero_radius (q : ℝ≥0∞) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) :
    dualAdvRisk q X y 0 β = (∑ i : ι, (y i - (X *ᵥ β) i) ^ 2) / (Fintype.card ι : ℝ) := by
  simp [dualAdvRisk_def, sq_abs]

/-- At parameter vector $\beta = 0$, `ProbabilityTheory.dualAdvRisk` reduces to the mean squared
response regardless of perturbation radius. -/
@[simp, grind =]
theorem dualAdvRisk_zero_param (q : ℝ≥0∞) [Fact (1 ≤ q)] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (δ : ℝ) :
    dualAdvRisk q X y δ 0 = (∑ i : ι, y i ^ 2) / (Fintype.card ι : ℝ) := by
  have hzero : WithLp.toLp q (0 : κ → ℝ) = 0 := rfl
  simp [dualAdvRisk_def, hzero, sq_abs]

/-- Square-Root Lasso penalized objective $\|y - X\beta\|_2 + \delta \|\beta\|_1$. -/
def sqrtLassoObj (X : Matrix ι κ ℝ) (y : ι → ℝ) (δ : ℝ) (β : κ → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (y - X *ᵥ β)‖ + δ * ‖WithLp.toLp 1 β‖

/-- Definitional unfolding of `ProbabilityTheory.sqrtLassoObj`. -/
lemma sqrtLassoObj_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (δ : ℝ) (β : κ → ℝ) :
    sqrtLassoObj X y δ β = ‖WithLp.toLp 2 (y - X *ᵥ β)‖ + δ * ‖WithLp.toLp 1 β‖ := by
  rfl

/-- Nonnegativity of `ProbabilityTheory.sqrtLassoObj` for nonnegative regularization parameter. -/
theorem sqrtLassoObj_nonneg (X : Matrix ι κ ℝ) (y : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (β : κ → ℝ) :
    0 ≤ sqrtLassoObj X y δ β := by
  rw [sqrtLassoObj_def]
  positivity

/-- At regularization parameter $\delta = 0$, `ProbabilityTheory.sqrtLassoObj` reduces to the
Euclidean residual norm. -/
@[simp, grind =]
theorem sqrtLassoObj_zero_radius (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    sqrtLassoObj X y 0 β = ‖WithLp.toLp 2 (y - X *ᵥ β)‖ := by
  simp [sqrtLassoObj_def]

/-- At parameter vector $\beta = 0$, `ProbabilityTheory.sqrtLassoObj` reduces to the Euclidean
norm of the response vector. -/
@[simp, grind =]
theorem sqrtLassoObj_zero_param (X : Matrix ι κ ℝ) (y : ι → ℝ) (δ : ℝ) :
    sqrtLassoObj X y δ 0 = ‖WithLp.toLp 2 y‖ := by
  have hzero : WithLp.toLp 1 (0 : κ → ℝ) = 0 := rfl
  simp [sqrtLassoObj_def, hzero]

end Objectives

/-! ### 2. Hölder Inequality and Dual Norm Attainment on `WithLp` -/

section VectorHolder

variable {κ : Type*} [Fintype κ]

private lemma sign_ite_mul_self (t : ℝ) :
    (if 0 ≤ t then (1 : ℝ) else -1) * t = |t| := by
  split_ifs with ht
  · rw [one_mul, abs_of_nonneg ht]
  · rw [neg_one_mul, abs_of_neg (not_le.mp ht)]

private lemma norm_sign_ite (t : ℝ) :
    ‖if 0 ≤ t then (1 : ℝ) else -1‖ = 1 := by
  split_ifs <;> norm_num

/-- Hölder's inequality for the dot product on finite-dimensional `WithLp` spaces across all
conjugate exponent pairs $p, q \in [1, \infty]$. -/
theorem abs_dotProduct_le_lp_mul_lq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (u : WithLp p (κ → ℝ)) (v : WithLp q (κ → ℝ)) :
    |dotProduct u.ofLp v.ofLp| ≤ ‖u‖ * ‖v‖ := by
  rcases eq_or_ne p 1 with rfl | hp1
  · calc
      |dotProduct u.ofLp v.ofLp|
          = |∑ j : κ, u.ofLp j * v.ofLp j| := rfl
      _ ≤ ∑ j : κ, |u.ofLp j * v.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : κ, |u.ofLp j| * |v.ofLp j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : κ, |u.ofLp j| * ‖v‖ := by
        gcongr with j
        exact PiLp.norm_apply_le v j
      _ = (∑ j : κ, |u.ofLp j|) * ‖v‖ := (Finset.sum_mul Finset.univ _ ‖v‖).symm
      _ = ‖u‖ * ‖v‖ := by rw [PiLp.norm_eq_of_L1 (β := fun _ : κ ↦ ℝ) u]; rfl
  rcases eq_or_ne p ⊤ with rfl | hptop
  · obtain rfl : q = 1 := (@ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q hpq).mp rfl
    calc
      |dotProduct u.ofLp v.ofLp|
          = |∑ j : κ, u.ofLp j * v.ofLp j| := rfl
      _ ≤ ∑ j : κ, |u.ofLp j * v.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : κ, |u.ofLp j| * |v.ofLp j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : κ, ‖u‖ * |v.ofLp j| := by
        gcongr with j
        exact PiLp.norm_apply_le u j
      _ = ‖u‖ * ∑ j : κ, |v.ofLp j| := (Finset.mul_sum Finset.univ _ ‖u‖).symm
      _ = ‖u‖ * ‖v‖ := by rw [PiLp.norm_eq_of_L1 (β := fun _ : κ ↦ ℝ) v]; rfl
  have hp_lt : (1 : ℝ≥0∞) < p := lt_of_le_of_ne Fact.out hp1.symm
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp_lt
  have hpq_real : Real.HolderConjugate p.toReal q.toReal :=
    @ENNReal.HolderConjugate.toReal p q hp_real hpq
  calc
    |dotProduct u.ofLp v.ofLp|
        = |∑ j : κ, u.ofLp j * v.ofLp j| := rfl
    _ ≤ ∑ j : κ, |u.ofLp j * v.ofLp j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : κ, |u.ofLp j| * |v.ofLp j| := by simp_rw [abs_mul]
    _ ≤ (∑ j : κ, |u.ofLp j| ^ p.toReal) ^ (1 / p.toReal) *
          (∑ j : κ, |v.ofLp j| ^ q.toReal) ^ (1 / q.toReal) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq_real
        (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
    _ = ‖u‖ * ‖v‖ := by
      rw [PiLp.norm_eq_sum (β := fun _ : κ ↦ ℝ) hpq_real.pos u,
        PiLp.norm_eq_sum (β := fun _ : κ ↦ ℝ) hpq_real.symm.pos v]
      rfl

/-- Dual norm attainment for finite-dimensional `WithLp` spaces: every nonzero vector
$v \in \ell_q(\kappa)$ admits a unit-norm vector $u \in \ell_p(\kappa)$ with
$\langle u, v \rangle = \|v\|_q$. -/
theorem exists_norm_eq_one_and_dotProduct_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {v : WithLp q (κ → ℝ)} (hv : v ≠ 0) :
    ∃ u : WithLp p (κ → ℝ), ‖u‖ = 1 ∧ dotProduct u.ofLp v.ofLp = ‖v‖ := by
  classical
  have hκ : Nonempty κ := by
    obtain hκ | hκ := isEmpty_or_nonempty κ
    · exact False.elim (hv (PiLp.ext fun j ↦ False.elim (hκ.false j)))
    · exact hκ
  have hqp : q.HolderConjugate p := ENNReal.isConjExponent_comm.mp hpq
  rcases eq_or_ne p 1 with rfl | hp1
  · obtain rfl : q = ⊤ :=
      (@ENNReal.HolderConjugate.eq_top_iff_eq_one q 1 hqp).mpr rfl
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_max_image Finset.univ (fun j : κ ↦ |v.ofLp j|) Finset.univ_nonempty
    let s₀ : ℝ := if 0 ≤ v.ofLp j₀ then 1 else -1
    refine ⟨PiLp.single 1 j₀ s₀, ?_, ?_⟩
    · rw [PiLp.norm_single]
      exact norm_sign_ite (v.ofLp j₀)
    · have hv_norm : ‖v‖ = |v.ofLp j₀| := by
        rw [PiLp.norm_eq_ciSup (β := fun _ : κ ↦ ℝ)]
        simp_rw [Real.norm_eq_abs]
        exact le_antisymm (ciSup_le fun j ↦ hj₀ j (Finset.mem_univ j))
          (le_ciSup (Finite.bddAbove_range (fun j : κ ↦ |v.ofLp j|)) j₀)
      rw [hv_norm, dotProduct, PiLp.ofLp_single]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ False.elim (h (Finset.mem_univ j₀)))]
      rw [Pi.single_eq_same]
      exact sign_ite_mul_self (v.ofLp j₀)
  rcases eq_or_ne p ⊤ with rfl | hptop
  · obtain rfl : q = 1 :=
      (@ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q hpq).mp rfl
    refine ⟨WithLp.toLp ⊤ (fun j : κ ↦ if 0 ≤ v.ofLp j then 1 else -1), ?_, ?_⟩
    · rw [PiLp.norm_eq_ciSup (β := fun _ : κ ↦ ℝ)]
      have hcoord :
          ∀ j : κ, ‖(WithLp.toLp ⊤ fun j : κ ↦ if 0 ≤ v.ofLp j then (1 : ℝ) else -1) j‖ = 1 :=
        fun j ↦ norm_sign_ite (v.ofLp j)
      simp_rw [hcoord, ciSup_const]
    · rw [PiLp.norm_eq_of_L1 (β := fun _ : κ ↦ ℝ) v, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [WithLp.ofLp_toLp]
      exact sign_ite_mul_self (v.ofLp j)
  have hqtop : q ≠ ⊤ := (@ENNReal.HolderConjugate.ne_top_iff_ne_one q p hqp).mpr hp1
  have hp_lt : (1 : ℝ≥0∞) < p := lt_of_le_of_ne Fact.out hp1.symm
  have hp1_nn : (1 : ℝ≥0) < p.toNNReal := by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_one, ENNReal.coe_toNNReal hptop]
    exact hp_lt
  have hpq_nn : NNReal.HolderConjugate p.toNNReal q.toNNReal :=
    @ENNReal.HolderConjugate.toNNReal p q hp1_nn hpq
  obtain ⟨g, hg_mem, hg_sum⟩ :=
    (NNReal.isGreatest_Lp Finset.univ (fun j : κ ↦ ‖v j‖₊) hpq_nn.symm.coe).1
  let u : WithLp p (κ → ℝ) :=
    WithLp.toLp p (fun j : κ ↦ (if 0 ≤ v.ofLp j then (1 : ℝ) else -1) * (g j : ℝ))
  have hu_nnnorm : ∀ j : κ, ‖u j‖₊ = g j := fun j ↦ by
    apply NNReal.eq
    simp only [u, coe_nnNorm, norm_mul, norm_sign_ite, one_mul,
      Real.norm_of_nonneg (g j).coe_nonneg]
  have hu_le : ‖u‖ ≤ 1 := by
    have hp_real_pos : (0 : ℝ) < (p.toNNReal : ℝ) := hpq_nn.pos
    have hu_nn : ‖u‖₊ ≤ 1 := by
      rw [PiLp.nnNorm_eq_sum (β := fun _ : κ ↦ ℝ) hptop u, ← ENNReal.coe_toNNReal_eq_toReal]
      simp_rw [hu_nnnorm]
      exact NNReal.rpow_le_one hg_mem (by positivity)
    exact_mod_cast hu_nn
  have huv : dotProduct u.ofLp v.ofLp = ‖v‖ := by
    dsimp at hg_sum
    have hv_nn : ∑ j : κ, ‖v j‖₊ * g j = ‖v‖₊ := by
      rw [hg_sum, PiLp.nnNorm_eq_sum (β := fun _ : κ ↦ ℝ) hqtop v,
        ← ENNReal.coe_toNNReal_eq_toReal]
    have hv_real : (∑ j : κ, ((‖v j‖₊ * g j : ℝ≥0) : ℝ)) = ‖v‖ := by
      rw [← NNReal.coe_sum, hv_nn, coe_nnNorm]
    rw [← hv_real, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [u, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
    rw [mul_comm (if 0 ≤ v.ofLp j then (1 : ℝ) else -1), mul_assoc,
      sign_ite_mul_self (v.ofLp j), mul_comm]
  refine ⟨u, le_antisymm hu_le ?_, huv⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hholder := abs_dotProduct_le_lp_mul_lq hpq u v
  rw [huv, abs_of_nonneg hv_pos.le] at hholder
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hholder) hv_pos

/-- Closed-form attainment of the worst-case squared prediction error over an $\ell_p$-ball of
radius $\delta \ge 0$ around a covariate vector $x \in \mathbb{R}^\kappa$. -/
theorem isGreatest_advPerturbation {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (x β : κ → ℝ) (y : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsGreatest ((fun dx : WithLp p (κ → ℝ) ↦ (y - dotProduct (x + dx.ofLp) β) ^ 2) ''
      Metric.closedBall (0 : WithLp p (κ → ℝ)) δ)
      ((|y - dotProduct x β| + δ * ‖WithLp.toLp q β‖) ^ 2) := by
  let v : WithLp q (κ → ℝ) := WithLp.toLp q β
  let r : ℝ := y - dotProduct x β
  refine ⟨?_, ?_⟩
  · by_cases hv : v = 0
    · refine ⟨0, Metric.mem_closedBall_self hδ, ?_⟩
      have hv_norm : ‖WithLp.toLp q β‖ = 0 := by change ‖v‖ = 0; rw [hv, norm_zero]
      simp [hv_norm, sq_abs]
    · obtain ⟨u, hu_norm, huv⟩ := exists_norm_eq_one_and_dotProduct_eq hpq hv
      let s : ℝ := if 0 ≤ r then -δ else δ
      refine ⟨s • u, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
        dsimp [s]
        split_ifs
        · rw [abs_neg, abs_of_nonneg hδ]
        · rw [abs_of_nonneg hδ]
      · have hdot : dotProduct (x + (s • u).ofLp) β = dotProduct x β + s * ‖v‖ := by
          rw [add_dotProduct, WithLp.ofLp_smul, smul_dotProduct]
          congr 1
          exact congrArg (s * ·) huv
        dsimp only
        rw [hdot, sub_add_eq_sub_sub]
        change (r - s * ‖v‖) ^ 2 = (|r| + δ * ‖v‖) ^ 2
        dsimp [s]
        split_ifs with hr
        · rw [abs_of_nonneg hr]
          ring
        · rw [abs_of_neg (not_le.mp hr)]
          ring
  · rintro _ ⟨dx, hdx, rfl⟩
    rw [mem_closedBall_zero_iff] at hdx
    have habs : |y - dotProduct (x + dx.ofLp) β| ≤ |r| + δ * ‖WithLp.toLp q β‖ := by
      calc
        |y - dotProduct (x + dx.ofLp) β|
            = |r - dotProduct dx.ofLp v.ofLp| := by
          rw [add_dotProduct]
          dsimp [r, v]
          ring_nf
        _ ≤ |r| + |dotProduct dx.ofLp v.ofLp| := abs_sub _ _
        _ ≤ |r| + ‖dx‖ * ‖v‖ := by
          gcongr
          exact abs_dotProduct_le_lp_mul_lq hpq dx v
        _ ≤ |r| + δ * ‖WithLp.toLp q β‖ := by
          gcongr
    dsimp only
    rw [← sq_abs (y - dotProduct (x + dx.ofLp) β)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2

end VectorHolder

/-! ### 3. Dual Representation and Convexity of Empirical Adversarial Risk -/

section DualRepresentation

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Exact equality between the empirical $\ell_p$-adversarial squared risk and its closed-form
$\ell_q$ dual formulation for every conjugate pair $p, q \in [1, \infty]$ and radius $\delta \ge 0$.
-/
theorem empiricalAdvRisk_eq_dual {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (X : Matrix ι κ ℝ) (y : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (β : κ → ℝ) :
    empiricalAdvRisk p X y δ β = dualAdvRisk q X y δ β := by
  rw [empiricalAdvRisk_def, dualAdvRisk_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmax := isGreatest_advPerturbation hpq (X i) β (y i) hδ
  rw [hmax.csSup_eq]
  rfl

/-- At perturbation radius $\delta = 0$, `ProbabilityTheory.empiricalAdvRisk` reduces to the
empirical mean squared error. -/
@[simp, grind =]
theorem empiricalAdvRisk_zero_radius (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) :
    empiricalAdvRisk p X y 0 β = (∑ i : ι, (y i - (X *ᵥ β) i) ^ 2) / (Fintype.card ι : ℝ) := by
  let q := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq : Fact (1 ≤ q) := ⟨(ENNReal.isConjExponent_comm.mp hpq).one_le⟩
  rw [empiricalAdvRisk_eq_dual hpq X y le_rfl β, dualAdvRisk_zero_radius]

/-- At parameter vector $\beta = 0$, `ProbabilityTheory.empiricalAdvRisk` reduces to the mean
squared response for any perturbation radius $\delta \ge 0$. -/
theorem empiricalAdvRisk_zero_param (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    empiricalAdvRisk p X y δ 0 = (∑ i : ι, y i ^ 2) / (Fintype.card ι : ℝ) := by
  let q := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq : Fact (1 ≤ q) := ⟨(ENNReal.isConjExponent_comm.mp hpq).one_le⟩
  rw [empiricalAdvRisk_eq_dual hpq X y hδ 0, dualAdvRisk_zero_param]

/-- Global convexity of `ProbabilityTheory.dualAdvRisk` in the parameter vector $\beta$ for every
radius $\delta \ge 0$. -/
theorem convexOn_dualAdvRisk (q : ℝ≥0∞) [Fact (1 ≤ q)] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ConvexOn ℝ Set.univ (dualAdvRisk q X y δ) := by
  have hnorm : ConvexOn ℝ Set.univ (fun β : κ → ℝ ↦ ‖WithLp.toLp q β‖) :=
    (convexOn_univ_norm (E := WithLp q (κ → ℝ))).comp_linearMap
      (WithLp.linearEquiv q ℝ (κ → ℝ)).symm.toLinearMap
  have hterm : ∀ i : ι, ConvexOn ℝ Set.univ
      (fun β : κ → ℝ ↦ (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) ^ 2) := by
    intro i
    let L : (κ → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (Matrix.mulVecLin X)
    let A : (κ → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (κ → ℝ) (y i) - L.toAffineMap
    have hres : ConvexOn ℝ Set.univ (fun β : κ → ℝ ↦ |y i - (X *ᵥ β) i|) := by
      have hcomp := (convexOn_univ_norm (E := ℝ)).comp_affineMap A
      rw [Set.preimage_univ] at hcomp
      refine hcomp.congr fun β _ ↦ ?_
      simp [A, L, Real.norm_eq_abs]
    have hlin :
        ConvexOn ℝ Set.univ (fun β : κ → ℝ ↦ |y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) :=
      hres.add (hnorm.smul hδ)
    exact hlin.pow (fun β _ ↦ add_nonneg (abs_nonneg _) (mul_nonneg hδ (norm_nonneg _))) 2
  have hsum : ConvexOn ℝ Set.univ
      (fun β : κ → ℝ ↦ ∑ i : ι, (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) ^ 2) := by
    have hind : ConvexOn ℝ Set.univ
        (∑ i : ι, fun β : κ → ℝ ↦ (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) ^ 2) :=
      Finset.sum_induction _ (fun f ↦ ConvexOn ℝ Set.univ f)
        (fun _ _ hf hg ↦ hf.add hg) (convexOn_const 0 convex_univ) (fun i _ ↦ hterm i)
    refine hind.congr fun β _ ↦ ?_
    simp
  have hdiv : ConvexOn ℝ Set.univ
      (fun β : κ → ℝ ↦ (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, (|y i - (X *ᵥ β) i| + δ * ‖WithLp.toLp q β‖) ^ 2) :=
    hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine hdiv.congr fun β _ ↦ ?_
  rw [dualAdvRisk_def, div_eq_inv_mul]

/-- Global convexity of `ProbabilityTheory.empiricalAdvRisk` in the parameter vector $\beta$ for
every radius $\delta \ge 0$. -/
theorem convexOn_empiricalAdvRisk (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ConvexOn ℝ Set.univ (empiricalAdvRisk p X y δ) := by
  let q := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq : Fact (1 ≤ q) := ⟨(ENNReal.isConjExponent_comm.mp hpq).one_le⟩
  exact (convexOn_dualAdvRisk q X y hδ).congr fun β _ ↦
    (empiricalAdvRisk_eq_dual hpq X y hδ β).symm

end DualRepresentation

/-! ### 4. Worst-Case Robust Linear Risk and Matrix Uncertainty Sets -/

section RobustRisk

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Worst-case Euclidean residual norm of linear predictor $\beta$ on design matrix $X$ and
responses $y$ over matrix perturbation set $\mathcal{S} \subseteq \mathbb{R}^{\iota \times \kappa}$.
-/
def robustLinearRisk (X : Matrix ι κ ℝ) (y : ι → ℝ) (S : Set (Matrix ι κ ℝ))
    (β : κ → ℝ) : ℝ :=
  sSup ((fun Δ : Matrix ι κ ℝ ↦ ‖WithLp.toLp 2 (y - (X + Δ) *ᵥ β)‖) '' S)

/-- Definitional unfolding of `ProbabilityTheory.robustLinearRisk`. -/
lemma robustLinearRisk_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (S : Set (Matrix ι κ ℝ))
    (β : κ → ℝ) :
    robustLinearRisk X y S β =
      sSup ((fun Δ : Matrix ι κ ℝ ↦ ‖WithLp.toLp 2 (y - (X + Δ) *ᵥ β)‖) '' S) := by
  rfl

/-- Nonnegativity of `ProbabilityTheory.robustLinearRisk`. -/
theorem robustLinearRisk_nonneg (X : Matrix ι κ ℝ) (y : ι → ℝ) (S : Set (Matrix ι κ ℝ))
    (β : κ → ℝ) :
    0 ≤ robustLinearRisk X y S β := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨Δ, _, rfl⟩
  exact norm_nonneg _

end RobustRisk

section ColL2Set

variable {ι κ : Type*} [Fintype ι]

/-- Feature-wise Euclidean column uncertainty set of radius $\delta$, consisting of perturbation
matrices $\Delta \in \mathbb{R}^{\iota \times \kappa}$ whose columns each have $\ell_2$ norm at
most $\delta$. -/
def colL2UncertaintySet (δ : ℝ) : Set (Matrix ι κ ℝ) :=
  { Δ : Matrix ι κ ℝ | ∀ j : κ, ‖WithLp.toLp 2 (fun i ↦ Δ i j)‖ ≤ δ }

/-- Definitional unfolding of `ProbabilityTheory.colL2UncertaintySet`. -/
lemma colL2UncertaintySet_def (δ : ℝ) :
    (colL2UncertaintySet δ : Set (Matrix ι κ ℝ)) =
      { Δ : Matrix ι κ ℝ | ∀ j : κ, ‖WithLp.toLp 2 (fun i ↦ Δ i j)‖ ≤ δ } := by
  rfl

/-- Membership characterization for `ProbabilityTheory.colL2UncertaintySet`. -/
@[simp, grind =]
theorem mem_colL2UncertaintySet_iff (δ : ℝ) (Δ : Matrix ι κ ℝ) :
    Δ ∈ colL2UncertaintySet δ ↔ ∀ j : κ, ‖WithLp.toLp 2 (fun i ↦ Δ i j)‖ ≤ δ := by
  rfl

/-- The zero perturbation matrix belongs to `ProbabilityTheory.colL2UncertaintySet` for every
nonnegative radius $\delta \ge 0$. -/
theorem zero_mem_colL2UncertaintySet {δ : ℝ} (hδ : 0 ≤ δ) :
    (0 : Matrix ι κ ℝ) ∈ colL2UncertaintySet δ := by
  rw [mem_colL2UncertaintySet_iff]
  intro j
  have hzero : WithLp.toLp 2 (fun _ : ι ↦ (0 : ℝ)) = 0 := rfl
  simpa [hzero] using hδ

end ColL2Set

section RowLpSet

variable {ι κ : Type*} [Fintype κ]

/-- Sample-wise $\ell_p$ row uncertainty set of radius $\delta$, consisting of perturbation matrices
$\Delta \in \mathbb{R}^{\iota \times \kappa}$ whose rows each have $\ell_p$ norm at most $\delta$.
-/
def rowLpUncertaintySet (p : ℝ≥0∞) (δ : ℝ) : Set (Matrix ι κ ℝ) :=
  { Δ : Matrix ι κ ℝ | ∀ i : ι, ‖WithLp.toLp p (Δ i)‖ ≤ δ }

/-- Definitional unfolding of `ProbabilityTheory.rowLpUncertaintySet`. -/
lemma rowLpUncertaintySet_def (p : ℝ≥0∞) (δ : ℝ) :
    (rowLpUncertaintySet p δ : Set (Matrix ι κ ℝ)) =
      { Δ : Matrix ι κ ℝ | ∀ i : ι, ‖WithLp.toLp p (Δ i)‖ ≤ δ } := by
  rfl

/-- Membership characterization for `ProbabilityTheory.rowLpUncertaintySet`. -/
@[simp, grind =]
theorem mem_rowLpUncertaintySet_iff (p : ℝ≥0∞) (δ : ℝ) (Δ : Matrix ι κ ℝ) :
    Δ ∈ rowLpUncertaintySet p δ ↔ ∀ i : ι, ‖WithLp.toLp p (Δ i)‖ ≤ δ := by
  rfl

/-- The zero perturbation matrix belongs to `ProbabilityTheory.rowLpUncertaintySet` for every
nonnegative radius $\delta \ge 0$. -/
theorem zero_mem_rowLpUncertaintySet (p : ℝ≥0∞) [Fact (1 ≤ p)] {δ : ℝ} (hδ : 0 ≤ δ) :
    (0 : Matrix ι κ ℝ) ∈ rowLpUncertaintySet p δ := by
  rw [mem_rowLpUncertaintySet_iff]
  intro i
  have hzero : WithLp.toLp p ((0 : Matrix ι κ ℝ) i) = 0 := rfl
  simpa [hzero] using hδ

end RowLpSet

/-! ### 5. Column-Wise Euclidean Uncertainty and Square-Root Lasso (Xu–Caramanis–Mannor) -/

private lemma toLp_sub_add_mulVec {ι κ : Type*} [Fintype κ]
    (X Δ : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    WithLp.toLp 2 (y - (X + Δ) *ᵥ β) =
      WithLp.toLp 2 (y - X *ᵥ β) - ∑ j : κ, β j • WithLp.toLp 2 (fun i ↦ Δ i j) := by
  apply PiLp.ext
  intro i
  rw [PiLp.sub_apply, PiLp.toLp_apply, PiLp.toLp_apply, Pi.sub_apply, Pi.sub_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm (β _)]
  ring

section ColumnL2Equivalence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Closed-form attainment of the worst-case Euclidean residual norm over the column-wise
$\ell_2$-ball `ProbabilityTheory.colL2UncertaintySet` of radius $\delta \ge 0$ by
`ProbabilityTheory.sqrtLassoObj` over a nonempty finite sample index type $\iota$
(Xu, Caramanis, and Mannor 2008). -/
theorem isGreatest_robustLinearRisk_colL2 [Nonempty ι] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (β : κ → ℝ) :
    IsGreatest
      ((fun Δ : Matrix ι κ ℝ ↦ ‖WithLp.toLp 2 (y - (X + Δ) *ᵥ β)‖) ''
        colL2UncertaintySet δ)
      (sqrtLassoObj X y δ β) := by
  classical
  refine ⟨?_, ?_⟩
  · let r : WithLp 2 (ι → ℝ) := WithLp.toLp 2 (y - X *ᵥ β)
    let u : WithLp 2 (ι → ℝ) :=
      if hr : r = 0 then PiLp.single 2 (Classical.arbitrary ι) (1 : ℝ) else (‖r‖)⁻¹ • r
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      split_ifs with hr
      · rw [PiLp.norm_single, norm_one]
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]
    have hu_eq : ‖r‖ • u = r := by
      dsimp [u]
      split_ifs with hr
      · rw [hr, norm_zero, zero_smul]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr), one_smul]
    let Δ : Matrix ι κ ℝ :=
      Matrix.of fun i j ↦ -(if 0 ≤ β j then (1 : ℝ) else -1) * δ * u i
    have hcol : ∀ j : κ,
        WithLp.toLp 2 (fun i ↦ Δ i j) =
          (-(if 0 ≤ β j then (1 : ℝ) else -1) * δ) • u := by
      intro j
      apply PiLp.ext
      intro i
      rw [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [Δ]
    refine ⟨Δ, ?_, ?_⟩
    · rw [mem_colL2UncertaintySet_iff]
      intro j
      rw [hcol j, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg hδ]
      split_ifs <;> norm_num
    · dsimp only
      rw [toLp_sub_add_mulVec]
      have hsum :
          (∑ j : κ, β j • WithLp.toLp 2 (fun i ↦ Δ i j)) =
            (-(δ * ‖WithLp.toLp 1 β‖)) • u := by
        simp_rw [hcol, smul_smul]
        rw [← Finset.sum_smul]
        congr 1
        rw [PiLp.norm_eq_of_L1 (β := fun _ : κ ↦ ℝ)]
        simp only [Real.norm_eq_abs, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · rw [abs_of_nonneg hj]
          ring
        · rw [abs_of_neg (not_le.mp hj)]
          ring
      change ‖r - ∑ j : κ, β j • WithLp.toLp 2 (fun i ↦ Δ i j)‖ = sqrtLassoObj X y δ β
      rw [hsum, ← hu_eq, neg_smul, sub_neg_eq_add, ← add_smul, norm_smul, hu_norm, mul_one,
        Real.norm_eq_abs]
      change |‖r‖ + δ * ‖WithLp.toLp 1 β‖| = sqrtLassoObj X y δ β
      have hnonneg : 0 ≤ ‖r‖ + δ * ‖WithLp.toLp 1 β‖ := by positivity
      rw [abs_of_nonneg hnonneg, sqrtLassoObj_def]
  · rintro _ ⟨Δ, hΔ, rfl⟩
    rw [mem_colL2UncertaintySet_iff] at hΔ
    calc
      ‖WithLp.toLp 2 (y - (X + Δ) *ᵥ β)‖
          = ‖WithLp.toLp 2 (y - X *ᵥ β) - ∑ j : κ, β j • WithLp.toLp 2 (fun i ↦ Δ i j)‖ := by
        rw [toLp_sub_add_mulVec]
      _ ≤ ‖WithLp.toLp 2 (y - X *ᵥ β)‖ +
            ‖∑ j : κ, β j • WithLp.toLp 2 (fun i ↦ Δ i j)‖ := norm_sub_le _ _
      _ ≤ ‖WithLp.toLp 2 (y - X *ᵥ β)‖ +
            ∑ j : κ, ‖β j • WithLp.toLp 2 (fun i ↦ Δ i j)‖ :=
        add_le_add_right (norm_sum_le _ _) _
      _ = ‖WithLp.toLp 2 (y - X *ᵥ β)‖ +
            ∑ j : κ, |β j| * ‖WithLp.toLp 2 (fun i ↦ Δ i j)‖ := by
        simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖WithLp.toLp 2 (y - X *ᵥ β)‖ + ∑ j : κ, |β j| * δ := by
        gcongr with j
        exact hΔ j
      _ = ‖WithLp.toLp 2 (y - X *ᵥ β)‖ + δ * ‖WithLp.toLp 1 β‖ := by
        rw [← Finset.sum_mul, mul_comm _ δ, PiLp.norm_eq_of_L1 (β := fun _ : κ ↦ ℝ)]
        simp [Real.norm_eq_abs]
      _ = sqrtLassoObj X y δ β := (sqrtLassoObj_def X y δ β).symm

/-- Exact equality between the worst-case robust linear risk over column-wise $\ell_2$
perturbations of radius $\delta \ge 0$ and the Square-Root Lasso objective
`ProbabilityTheory.sqrtLassoObj` over a nonempty finite sample index type $\iota$. -/
theorem robustLinearRisk_colL2_eq_sqrtLassoObj [Nonempty ι] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (β : κ → ℝ) :
    robustLinearRisk X y (colL2UncertaintySet δ) β = sqrtLassoObj X y δ β :=
  (isGreatest_robustLinearRisk_colL2 X y hδ β).csSup_eq

/-- Over a nonempty finite sample index type $\iota$, at perturbation radius $\delta = 0$, the
column-wise $\ell_2$ robust linear risk reduces to the Euclidean residual norm. -/
@[simp, grind =]
theorem robustLinearRisk_colL2_zero_radius [Nonempty ι] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) :
    robustLinearRisk X y (colL2UncertaintySet 0) β = ‖WithLp.toLp 2 (y - X *ᵥ β)‖ := by
  rw [robustLinearRisk_colL2_eq_sqrtLassoObj X y le_rfl β, sqrtLassoObj_zero_radius]

/-- Over a nonempty finite sample index type $\iota$, at parameter vector $\beta = 0$, the
column-wise $\ell_2$ robust linear risk reduces to the Euclidean norm of the response vector for
any $\delta \ge 0$. -/
@[simp, grind =]
theorem robustLinearRisk_colL2_zero_param [Nonempty ι] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    robustLinearRisk X y (colL2UncertaintySet δ) 0 = ‖WithLp.toLp 2 y‖ := by
  rw [robustLinearRisk_colL2_eq_sqrtLassoObj X y hδ 0, sqrtLassoObj_zero_param]

/-- Over a nonempty finite sample index type $\iota$, global minimizers of column-wise $\ell_2$
robust linear regression coincide with global minimizers of Square-Root Lasso for every nonnegative
perturbation radius $\delta \ge 0$. -/
theorem isMinOn_robustLinearRisk_colL2_iff [Nonempty ι] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (β : κ → ℝ) :
    IsMinOn (robustLinearRisk X y (colL2UncertaintySet δ)) Set.univ β ↔
      IsMinOn (sqrtLassoObj X y δ) Set.univ β := by
  rw [isMinOn_iff, isMinOn_iff]
  simp only [Set.mem_univ, forall_true_left,
    robustLinearRisk_colL2_eq_sqrtLassoObj X y hδ]

/-- Over a nonempty finite sample index type $\iota$, the global minimizer sets of column-wise
$\ell_2$ robust linear regression and Square-Root Lasso coincide for every nonnegative perturbation
radius $\delta \ge 0$. -/
theorem setOf_isMinOn_robustLinearRisk_colL2_eq [Nonempty ι] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    { β : κ → ℝ | IsMinOn (robustLinearRisk X y (colL2UncertaintySet δ)) Set.univ β } =
      { β : κ → ℝ | IsMinOn (sqrtLassoObj X y δ) Set.univ β } := by
  ext β
  exact isMinOn_robustLinearRisk_colL2_iff X y hδ β

/-- Global convexity of `ProbabilityTheory.sqrtLassoObj` in the parameter vector $\beta$ for
every nonnegative regularization parameter $\delta \ge 0$. -/
theorem convexOn_sqrtLassoObj (X : Matrix ι κ ℝ) (y : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ConvexOn ℝ Set.univ (sqrtLassoObj X y δ) := by
  let L : (κ → ℝ) →ₗ[ℝ] WithLp 2 (ι → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.comp (Matrix.mulVecLin X)
  let A : (κ → ℝ) →ᵃ[ℝ] WithLp 2 (ι → ℝ) :=
    AffineMap.const ℝ (κ → ℝ) (WithLp.toLp 2 y) - L.toAffineMap
  have hres : ConvexOn ℝ Set.univ (fun β : κ → ℝ ↦ ‖WithLp.toLp 2 (y - X *ᵥ β)‖) := by
    have hcomp := (convexOn_univ_norm (E := WithLp 2 (ι → ℝ))).comp_affineMap A
    rw [Set.preimage_univ] at hcomp
    refine hcomp.congr fun β _ ↦ ?_
    congr 1
  have hpen : ConvexOn ℝ Set.univ (fun β : κ → ℝ ↦ δ * ‖WithLp.toLp 1 β‖) :=
    ((convexOn_univ_norm (E := WithLp 1 (κ → ℝ))).comp_linearMap
      (WithLp.linearEquiv 1 ℝ (κ → ℝ)).symm.toLinearMap).smul hδ
  refine (hres.add hpen).congr fun β _ ↦ ?_
  exact (sqrtLassoObj_def X y δ β).symm

/-- Global convexity of the column-wise $\ell_2$ robust linear risk in the parameter vector $\beta$
over a nonempty finite sample index type $\iota$ for every nonnegative perturbation radius
$\delta \ge 0$. -/
theorem convexOn_robustLinearRisk_colL2 [Nonempty ι] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ConvexOn ℝ Set.univ (robustLinearRisk X y (colL2UncertaintySet δ)) :=
  (convexOn_sqrtLassoObj X y hδ).congr fun β _ ↦
    (robustLinearRisk_colL2_eq_sqrtLassoObj X y hδ β).symm

/-- Non-trivial concrete `Fin 2` witness verifying `ProbabilityTheory.robustLinearRisk` over
`ProbabilityTheory.colL2UncertaintySet` against `ProbabilityTheory.sqrtLassoObj` and verifying
`ProbabilityTheory.empiricalAdvRisk` against `ProbabilityTheory.dualAdvRisk` on a non-diagonal
$2 \times 2$ design matrix. -/
theorem exists_nontrivial_fin2_robustLinearRegression_witness :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (y β : Fin 2 → ℝ) (δ : ℝ),
      X 0 1 ≠ 0 ∧ X 1 0 ≠ 0 ∧ y ≠ 0 ∧ β ≠ 0 ∧ 0 < δ ∧
        robustLinearRisk X y (colL2UncertaintySet δ) β = 28 ∧
        sqrtLassoObj X y δ β = 28 ∧
        empiricalAdvRisk 2 X y δ β = 841 / 2 ∧
        dualAdvRisk 2 X y δ β = 841 / 2 ∧
        empiricalAdvRisk 1 X y δ β = 685 / 2 ∧
        dualAdvRisk ⊤ X y δ β = 685 / 2 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 3 else 1)
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 41 else 43
  let β : Fin 2 → ℝ := fun j ↦ if j = 0 then 8 else 15
  refine ⟨X, y, β, 1, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · simp [X]
  · simp [X]
  · intro h
    have h0 := congrFun h 0
    simp [y] at h0
  · intro h
    have h0 := congrFun h 0
    simp [β] at h0
  · have hmul0 : (X *ᵥ β) 0 = 38 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [X, β]
      norm_num
    have hmul1 : (X *ᵥ β) 1 = 39 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [X, β]
      norm_num
    have hres2 : ‖WithLp.toLp 2 (y - X *ᵥ β)‖ = 5 := by
      rw [PiLp.norm_eq_of_L2 (β := fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
      simp only [Fin.isValue, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      dsimp [y]
      rw [hmul0, hmul1]
      norm_num
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hbeta1 : ‖WithLp.toLp 1 β‖ = 23 := by
      rw [PiLp.norm_eq_of_L1 (β := fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
      dsimp [β]
      norm_num
    have hbeta2 : ‖WithLp.toLp 2 β‖ = 17 := by
      rw [PiLp.norm_eq_of_L2 (β := fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
      dsimp [β]
      norm_num
      rw [show (289 : ℝ) = 17 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hbetaTop : ‖WithLp.toLp ⊤ β‖ = 15 := by
      rw [PiLp.norm_eq_ciSup (β := fun _ : Fin 2 ↦ ℝ)]
      refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
      · fin_cases j <;> simp [β]
        norm_num
      · refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) (1 : Fin 2))
        simp [β]
    have hsqrt : sqrtLassoObj X y 1 β = 28 := by
      rw [sqrtLassoObj_def, hres2, hbeta1]
      norm_num
    have hcol : robustLinearRisk X y (colL2UncertaintySet 1) β = 28 := by
      rw [robustLinearRisk_colL2_eq_sqrtLassoObj X y (by norm_num) β, hsqrt]
    have hpq2 : (2 : ℝ≥0∞).HolderConjugate 2 := inferInstance
    have hdual2 : dualAdvRisk 2 X y 1 β = 841 / 2 := by
      rw [dualAdvRisk_def, Fintype.card_fin, Fin.sum_univ_two, hbeta2, hmul0, hmul1]
      dsimp [y]
      norm_num
    have hadv2 : empiricalAdvRisk 2 X y 1 β = 841 / 2 := by
      rw [empiricalAdvRisk_eq_dual hpq2 X y (by norm_num) β, hdual2]
    have hpq1 : (1 : ℝ≥0∞).HolderConjugate ⊤ := ENNReal.HolderConjugate.one_top
    have hdualTop : dualAdvRisk ⊤ X y 1 β = 685 / 2 := by
      rw [dualAdvRisk_def, Fintype.card_fin, Fin.sum_univ_two, hbetaTop, hmul0, hmul1]
      dsimp [y]
      norm_num
    have hadv1 : empiricalAdvRisk 1 X y 1 β = 685 / 2 := by
      rw [empiricalAdvRisk_eq_dual hpq1 X y (by norm_num) β, hdualTop]
    exact ⟨hcol, hsqrt, hadv2, hdual2, hadv1, hdualTop⟩

end ColumnL2Equivalence

end ProbabilityTheory

end
