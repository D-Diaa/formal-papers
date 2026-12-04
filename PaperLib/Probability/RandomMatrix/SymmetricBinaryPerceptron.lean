/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Probability.Distributions.RectifiedGaussian.Univariate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.Probability.Distributions.FoldedNormal.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Symmetric Binary Perceptron: Feasibility, Thresholds, and Gaussian Inner Expectations

Foundational definitions and analytic-probabilistic estimates for the symmetric binary perceptron
(SBP) model with Gaussian disorder `G : Matrix (Fin m) (Fin n) ℝ` and threshold `κ ≥ 0`:

1. **Scaled binary hypercube and unit spheres**: `ProbabilityTheory.scaledBinaryCube`,
   `ProbabilityTheory.scaledBinaryCubeFinset`, `ProbabilityTheory.euclideanUnitSphere`,
   `ProbabilityTheory.nonnegUnitSphere`.
2. **Feasibility, discrepancy, and minimax representations**:
   `ProbabilityTheory.IsSbpFeasibleVec`, `ProbabilityTheory.IsSbpFeasible`,
   `ProbabilityTheory.sbpDiscrepancy`, `ProbabilityTheory.sbpMinimaxValue`, along with the exact
   clipping identities `ProbabilityTheory.sbpMinimaxValue_eq` and
   `ProbabilityTheory.not_isSbpFeasible_iff_sbpMinimaxValue_pos`.
3. **Statistical capacity and algorithmic thresholds**: `ProbabilityTheory.sbpUnsatSet`,
   `ProbabilityTheory.measureReal_sbpUnsatSet_mono`, `ProbabilityTheory.sbpUnsatDensities`,
   `ProbabilityTheory.sbpStorageCapacity`, polynomial-time solvability via
   `Computability.ComputableInPolyTime`, and ordering inequalities between
   `ProbabilityTheory.sbpLowerAlgoThreshold`, `ProbabilityTheory.sbpUpperAlgoThreshold`,
   and `ProbabilityTheory.sbpStorageCapacity`.
4. **Gaussian inner expectations and capacity curves**:
   `ProbabilityTheory.sbpTruncQuadSecondMoment`, `ProbabilityTheory.sbpFirstLevelCapacity`,
   `ProbabilityTheory.sbpCapacityFormula`,
   `ProbabilityTheory.integral_exp_mul_abs_add_gaussianReal`, and
   `ProbabilityTheory.integral_exp_neg_mul_max_abs_sub_sq_gaussianReal`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Scaled binary hypercube and unit spheres -/

section HypercubeAndSpheres

/-- The scaled binary hypercube `{(±1 / √n)}^n` inside `Fin n → ℝ`. -/
noncomputable def scaledBinaryCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i = (Real.sqrt n)⁻¹ ∨ x i = -(Real.sqrt n)⁻¹}

/-- Definitional unfolding of `scaledBinaryCube`. -/
theorem scaledBinaryCube_def (n : ℕ) :
    scaledBinaryCube n = {x | ∀ i, x i = (Real.sqrt n)⁻¹ ∨ x i = -(Real.sqrt n)⁻¹} := by
  rfl

/-- Membership characterization for `scaledBinaryCube`. -/
@[simp]
theorem mem_scaledBinaryCube_iff (n : ℕ) (x : Fin n → ℝ) :
    x ∈ scaledBinaryCube n ↔ ∀ i, x i = (Real.sqrt n)⁻¹ ∨ x i = -(Real.sqrt n)⁻¹ := by
  rfl

/-- `scaledBinaryCube n` is symmetric under negation. -/
theorem scaledBinaryCube_neg_mem {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ scaledBinaryCube n) :
    -x ∈ scaledBinaryCube n := by
  intro i
  rcases hx i with hi | hi
  · right; simp [hi]
  · left; simp [hi]

/-- Every point of `scaledBinaryCube n` has Euclidean squared norm `1` when `1 ≤ n`. -/
theorem scaledBinaryCube_sum_sq {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ scaledBinaryCube n) : ∑ i : Fin n, (x i) ^ 2 = 1 := by
  have hsq : ∀ i : Fin n, (x i) ^ 2 = (n : ℝ)⁻¹ := fun i ↦ by
    rcases hx i with hi | hi
    · rw [hi, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    · rw [hi, neg_sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact mul_inv_cancel₀ hn_pos.ne'

/-- Finite-set representation of `scaledBinaryCube n` as the image of `Fin n → Bool`. -/
noncomputable def scaledBinaryCubeFinset (n : ℕ) : Finset (Fin n → ℝ) :=
  let _ := Classical.decEq (Fin n → ℝ)
  (Finset.univ : Finset (Fin n → Bool)).image
    fun σ i ↦ if σ i then (Real.sqrt n)⁻¹ else -(Real.sqrt n)⁻¹

/-- Membership characterization for `scaledBinaryCubeFinset`. -/
@[simp]
theorem mem_scaledBinaryCubeFinset_iff (n : ℕ) (x : Fin n → ℝ) :
    x ∈ scaledBinaryCubeFinset n ↔
      ∀ i, x i = (Real.sqrt n)⁻¹ ∨ x i = -(Real.sqrt n)⁻¹ := by
  classical
  simp only [scaledBinaryCubeFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩ i
    by_cases h : σ i <;> simp [h]
  · intro hx
    refine ⟨fun i ↦ decide (x i = (Real.sqrt n)⁻¹), funext fun i ↦ ?_⟩
    rcases hx i with hi | hi
    · simp [hi]
    · split_ifs with h
      · exact (of_decide_eq_true h).symm
      · exact hi.symm

/-- `scaledBinaryCubeFinset n` is always nonempty. -/
theorem scaledBinaryCubeFinset_nonempty (n : ℕ) : (scaledBinaryCubeFinset n).Nonempty :=
  ⟨fun _ ↦ (Real.sqrt n)⁻¹, (mem_scaledBinaryCubeFinset_iff n _).mpr fun _ ↦ Or.inl rfl⟩

/-- Coercion of `scaledBinaryCubeFinset n` to `Set (Fin n → ℝ)` equals `scaledBinaryCube n`. -/
@[simp]
theorem coe_scaledBinaryCubeFinset (n : ℕ) :
    (scaledBinaryCubeFinset n : Set (Fin n → ℝ)) = scaledBinaryCube n := by
  ext x
  simp [mem_scaledBinaryCubeFinset_iff, mem_scaledBinaryCube_iff]

/-- The Euclidean unit sphere in `Fin m → ℝ`. -/
def euclideanUnitSphere (m : ℕ) : Set (Fin m → ℝ) :=
  {y | ∑ i, (y i) ^ 2 = 1}

/-- Definitional unfolding of `euclideanUnitSphere`. -/
theorem euclideanUnitSphere_def (m : ℕ) :
    euclideanUnitSphere m = {y | ∑ i, (y i) ^ 2 = 1} := by
  rfl

/-- Membership characterization for `euclideanUnitSphere`. -/
@[simp]
theorem mem_euclideanUnitSphere_iff (m : ℕ) (y : Fin m → ℝ) :
    y ∈ euclideanUnitSphere m ↔ ∑ i, (y i) ^ 2 = 1 := by
  rfl

/-- The nonnegative orthant of the Euclidean unit sphere in `Fin m → ℝ`. -/
def nonnegUnitSphere (m : ℕ) : Set (Fin m → ℝ) :=
  {y | (∑ i, (y i) ^ 2 = 1) ∧ ∀ i, 0 ≤ y i}

/-- Definitional unfolding of `nonnegUnitSphere`. -/
theorem nonnegUnitSphere_def (m : ℕ) :
    nonnegUnitSphere m = {y | (∑ i, (y i) ^ 2 = 1) ∧ ∀ i, 0 ≤ y i} := by
  rfl

/-- Membership characterization for `nonnegUnitSphere`. -/
@[simp]
theorem mem_nonnegUnitSphere_iff (m : ℕ) (y : Fin m → ℝ) :
    y ∈ nonnegUnitSphere m ↔ (∑ i, (y i) ^ 2 = 1) ∧ ∀ i, 0 ≤ y i := by
  rfl

end HypercubeAndSpheres

/-! ### 2. SBP feasibility, discrepancy, and minimax characterizations -/

section FeasibilityAndMinimax

/-- Feasibility of matrix `G` on `scaledBinaryCube n` with rowwise margin vector `b`. -/
def IsSbpFeasibleVec {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Prop :=
  ∃ x ∈ scaledBinaryCube n, ∀ i, |(G *ᵥ x) i| ≤ b i

/-- Definitional unfolding of `IsSbpFeasibleVec`. -/
theorem isSbpFeasibleVec_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsSbpFeasibleVec G b = (∃ x ∈ scaledBinaryCube n, ∀ i, |(G *ᵥ x) i| ≤ b i) := by
  rfl

/-- Equivalence characterization for `IsSbpFeasibleVec`. -/
@[simp]
theorem isSbpFeasibleVec_iff {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsSbpFeasibleVec G b ↔
      ∃ x, (∀ j, x j = (Real.sqrt n)⁻¹ ∨ x j = -(Real.sqrt n)⁻¹) ∧
        ∀ i, |(G *ᵥ x) i| ≤ b i := by
  simp [IsSbpFeasibleVec]

/-- Symmetric binary perceptron feasibility of `G` at uniform margin threshold `κ`. -/
def IsSbpFeasible {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (κ : ℝ) : Prop :=
  IsSbpFeasibleVec G (fun _ ↦ κ)

/-- Definitional unfolding of `IsSbpFeasible`. -/
theorem isSbpFeasible_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (κ : ℝ) :
    IsSbpFeasible G κ = IsSbpFeasibleVec G (fun _ ↦ κ) := by
  rfl

/-- Equivalence characterization for `IsSbpFeasible`. -/
@[simp]
theorem isSbpFeasible_iff {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (κ : ℝ) :
    IsSbpFeasible G κ ↔
      ∃ x, (∀ j, x j = (Real.sqrt n)⁻¹ ∨ x j = -(Real.sqrt n)⁻¹) ∧
        ∀ i, |(G *ᵥ x) i| ≤ κ := by
  simp [IsSbpFeasible]

/-- Restricting to the top `m₁` rows preserves SBP feasibility when `m₁ ≤ m₂`. -/
theorem isSbpFeasible_mono_rows {m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂)
    {G : Matrix (Fin m₂) (Fin n) ℝ} {κ : ℝ} (h : IsSbpFeasible G κ) :
    IsSbpFeasible (G.submatrix (Fin.castLE hm) id) κ := by
  rw [isSbpFeasible_def, isSbpFeasibleVec_def] at h ⊢
  rcases h with ⟨x, hx, hbx⟩
  refine ⟨x, hx, fun i ↦ ?_⟩
  have hrow : ((G.submatrix (Fin.castLE hm) id) *ᵥ x) i = (G *ᵥ x) (Fin.castLE hm i) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hrow]
  exact hbx (Fin.castLE hm i)

/-- SBP feasibility is monotone in the threshold parameter `κ`. -/
theorem isSbpFeasible_mono_kappa {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} {κ₁ κ₂ : ℝ}
    (hκ : κ₁ ≤ κ₂) (h : IsSbpFeasible G κ₁) : IsSbpFeasible G κ₂ := by
  rw [isSbpFeasible_def, isSbpFeasibleVec_def] at h ⊢
  rcases h with ⟨x, hx, hbx⟩
  exact ⟨x, hx, fun i ↦ (hbx i).trans hκ⟩

/-- Minimum `ℓ^∞` discrepancy `min_{x ∈ scaledBinaryCube n} ‖G *ᵥ x‖`. -/
noncomputable def sbpDiscrepancy {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (scaledBinaryCubeFinset n).inf' (scaledBinaryCubeFinset_nonempty n) (fun x ↦ ‖G *ᵥ x‖)

/-- Definitional unfolding of `sbpDiscrepancy`. -/
theorem sbpDiscrepancy_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    sbpDiscrepancy G =
      (scaledBinaryCubeFinset n).inf' (scaledBinaryCubeFinset_nonempty n) (fun x ↦ ‖G *ᵥ x‖) := by
  rfl

/-- `sbpDiscrepancy G` is always nonnegative. -/
theorem sbpDiscrepancy_nonneg {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ sbpDiscrepancy G := by
  obtain ⟨x₀, _, hx₀⟩ :=
    Finset.exists_mem_eq_inf' (scaledBinaryCubeFinset_nonempty n) (fun x ↦ ‖G *ᵥ x‖)
  rw [sbpDiscrepancy_def, hx₀]
  exact norm_nonneg _

/-- For `0 ≤ κ`, SBP feasibility is equivalent to `sbpDiscrepancy G ≤ κ`. -/
theorem isSbpFeasible_iff_sbpDiscrepancy_le {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) : IsSbpFeasible G κ ↔ sbpDiscrepancy G ≤ κ := by
  constructor
  · intro h
    rw [isSbpFeasible_def, isSbpFeasibleVec_def] at h
    rcases h with ⟨x, hx, hbx⟩
    have hx_fin : x ∈ scaledBinaryCubeFinset n := by
      rw [← Finset.mem_coe, coe_scaledBinaryCubeFinset]
      exact hx
    have hnorm : ‖G *ᵥ x‖ ≤ κ := by
      rw [pi_norm_le_iff_of_nonneg hκ]
      intro i
      simpa [Real.norm_eq_abs] using hbx i
    exact (Finset.inf'_le (fun v ↦ ‖G *ᵥ v‖) hx_fin).trans hnorm
  · intro h
    obtain ⟨x₀, hx₀, hx₀_eq⟩ :=
      Finset.exists_mem_eq_inf' (scaledBinaryCubeFinset_nonempty n) (fun x ↦ ‖G *ᵥ x‖)
    have hnorm : ‖G *ᵥ x₀‖ ≤ κ := by
      rwa [← hx₀_eq, ← sbpDiscrepancy_def]
    rw [pi_norm_le_iff_of_nonneg hκ] at hnorm
    rw [isSbpFeasible_def, isSbpFeasibleVec_def]
    refine ⟨x₀, ?_, fun i ↦ ?_⟩
    · rw [← coe_scaledBinaryCubeFinset]
      exact Finset.mem_coe.mpr hx₀
    · simpa [Real.norm_eq_abs] using hnorm i

/-- Minimax distance value `min_{x} inf_{|z|_∞ ≤ κ} sup_{‖y‖₂ = 1} ⟨y, G x - z⟩`. -/
noncomputable def sbpMinimaxValue {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (κ : ℝ) : ℝ :=
  (scaledBinaryCubeFinset n).inf' (scaledBinaryCubeFinset_nonempty n) fun x ↦
    sInf ((fun z : Fin m → ℝ ↦
      sSup ((fun y : Fin m → ℝ ↦ dotProduct y (G *ᵥ x) - dotProduct y z) ''
        euclideanUnitSphere m)) '' {z | ∀ i, |z i| ≤ κ})

/-- Definitional unfolding of `sbpMinimaxValue`. -/
theorem sbpMinimaxValue_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (κ : ℝ) :
    sbpMinimaxValue G κ =
      (scaledBinaryCubeFinset n).inf' (scaledBinaryCubeFinset_nonempty n) fun x ↦
        sInf ((fun z : Fin m → ℝ ↦
          sSup ((fun y : Fin m → ℝ ↦ dotProduct y (G *ᵥ x) - dotProduct y z) ''
            euclideanUnitSphere m)) '' {z | ∀ i, |z i| ≤ κ}) := by
  rfl

/-- Supremum of `dotProduct y v` over the Euclidean unit sphere equals the `ℓ²` norm of `v`. -/
theorem sSup_dotProduct_euclideanUnitSphere {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℝ) :
    sSup ((fun y ↦ dotProduct y v) '' euclideanUnitSphere m) =
      Real.sqrt (∑ i, (v i) ^ 2) := by
  let S : Set ℝ := (fun y ↦ dotProduct y v) '' euclideanUnitSphere m
  let r : ℝ := Real.sqrt (∑ i, (v i) ^ 2)
  have hub : ∀ a ∈ S, a ≤ r := by
    rintro _ ⟨y, hy, rfl⟩
    have hcs : (dotProduct y v) ^ 2 ≤ (∑ i, (y i) ^ 2) * (∑ i, (v i) ^ 2) := by
      simpa [dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y v
    rw [(mem_euclideanUnitSphere_iff m y).mp hy, one_mul] at hcs
    have habs : |dotProduct y v| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    exact (le_abs_self _).trans habs
  have hmem : r ∈ S := by
    by_cases hv : ∑ i, (v i) ^ 2 = 0
    · have hv0 : ∀ i, v i = 0 := fun i ↦ by
        have hle : (v i) ^ 2 ≤ ∑ j, (v j) ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ (v j) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have hsq0 : (v i) ^ 2 = 0 := le_antisymm (hv ▸ hle) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      let i₀ : Fin m := ⟨0, hm⟩
      let y₀ : Fin m → ℝ := fun i ↦ if i = i₀ then 1 else 0
      refine ⟨y₀, ?_, ?_⟩
      · rw [mem_euclideanUnitSphere_iff]
        simp [y₀]
      · simp [dotProduct, hv0, r]
    · have hv_pos : 0 < ∑ i, (v i) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hv)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_pos
      let y₀ : Fin m → ℝ := fun i ↦ v i / r
      refine ⟨y₀, ?_, ?_⟩
      · rw [mem_euclideanUnitSphere_iff]
        simp only [y₀, div_pow, ← Finset.sum_div]
        rw [Real.sq_sqrt hv_pos.le, div_self hv_pos.ne']
      · simp only [dotProduct, y₀, div_mul_eq_mul_div, ← Finset.sum_div, ← sq]
        rw [← Real.sq_sqrt hv_pos.le, sq, mul_div_cancel_right₀ _ hr_pos.ne']
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨r, hmem⟩ hub fun w hw ↦ ⟨r, hmem, hw⟩

/-- Infimum of `(v - z)^2` over `z ∈ [-κ, κ]` equals `(max (|v| - κ) 0)^2`. -/
theorem sInf_sq_sub_box {κ : ℝ} (hκ : 0 ≤ κ) (v : ℝ) :
    sInf ((fun z : ℝ ↦ (v - z) ^ 2) '' Set.Icc (-κ) κ) = (max (|v| - κ) 0) ^ 2 := by
  let T : Set ℝ := (fun z : ℝ ↦ (v - z) ^ 2) '' Set.Icc (-κ) κ
  have hlb : ∀ a ∈ T, (max (|v| - κ) 0) ^ 2 ≤ a := by
    rintro _ ⟨z, hz, rfl⟩
    have hz_abs : |z| ≤ κ := abs_le.mpr hz
    have htri : |v| - κ ≤ |v - z| := by
      have := abs_add_le (v - z) z
      rw [sub_add_cancel] at this
      linarith
    have hmax : max (|v| - κ) 0 ≤ |v - z| := max_le htri (abs_nonneg _)
    have hsq : (max (|v| - κ) 0) ^ 2 ≤ |v - z| ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) hmax 2
    simpa [sq_abs] using hsq
  have hmem : (max (|v| - κ) 0) ^ 2 ∈ T := by
    by_cases hv : |v| ≤ κ
    · refine ⟨v, abs_le.mp hv, ?_⟩
      simp [max_eq_right (sub_nonpos.mpr hv)]
    · have hv_gt : κ < |v| := lt_of_not_ge hv
      have hmax : max (|v| - κ) 0 = |v| - κ := max_eq_left (sub_nonneg.mpr hv_gt.le)
      rcases le_total 0 v with hv0 | hv0
      · refine ⟨κ, ⟨neg_le_self hκ, le_rfl⟩, ?_⟩
        rw [hmax, abs_of_nonneg hv0]
      · refine ⟨-κ, ⟨le_rfl, neg_le_self hκ⟩, ?_⟩
        rw [hmax, abs_of_nonpos hv0]
        ring
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, hmem⟩ hlb fun w hw ↦ ⟨_, hmem, hw⟩

/-- Closed-form Euclidean clipping identity for `sbpMinimaxValue`. -/
theorem sbpMinimaxValue_eq {m n : ℕ} (hm : 1 ≤ m) {κ : ℝ} (hκ : 0 ≤ κ)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    sbpMinimaxValue G κ =
      (scaledBinaryCubeFinset n).inf' (scaledBinaryCubeFinset_nonempty n)
        (fun x ↦ Real.sqrt (∑ i, (max (|(G *ᵥ x) i| - κ) 0) ^ 2)) := by
  rw [sbpMinimaxValue_def]
  refine Finset.inf'_congr (scaledBinaryCubeFinset_nonempty n) rfl fun x _ ↦ ?_
  let u : Fin m → ℝ := G *ᵥ x
  let B : Set (Fin m → ℝ) := {z | ∀ i, |z i| ≤ κ}
  have heq :
      (fun z : Fin m → ℝ ↦
        sSup ((fun y : Fin m → ℝ ↦ dotProduct y u - dotProduct y z) '' euclideanUnitSphere m)) =
      fun z : Fin m → ℝ ↦ Real.sqrt (∑ i, (u i - z i) ^ 2) := by
    ext z
    have hdot : (fun y : Fin m → ℝ ↦ dotProduct y u - dotProduct y z) =
        fun y ↦ dotProduct y (u - z) := by
      ext y
      simp [dotProduct_sub]
    rw [hdot, sSup_dotProduct_euclideanUnitSphere hm (u - z)]
    rfl
  rw [heq]
  let target : ℝ := Real.sqrt (∑ i, (max (|u i| - κ) 0) ^ 2)
  have hlb : ∀ a ∈ (fun z : Fin m → ℝ ↦ Real.sqrt (∑ i, (u i - z i) ^ 2)) '' B,
      target ≤ a := by
    rintro _ ⟨z, hz, rfl⟩
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have htri : |u i| - κ ≤ |u i - z i| := by
      have := abs_add_le (u i - z i) (z i)
      rw [sub_add_cancel] at this
      linarith [hz i]
    have hmax : max (|u i| - κ) 0 ≤ |u i - z i| := max_le htri (abs_nonneg _)
    have hsq : (max (|u i| - κ) 0) ^ 2 ≤ |u i - z i| ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) hmax 2
    simpa [sq_abs] using hsq
  have hmem : target ∈ (fun z : Fin m → ℝ ↦ Real.sqrt (∑ i, (u i - z i) ^ 2)) '' B := by
    let z₀ : Fin m → ℝ := fun i ↦ if |u i| ≤ κ then u i else if 0 ≤ u i then κ else -κ
    refine ⟨z₀, fun i ↦ ?_, ?_⟩
    · dsimp only [z₀]
      split_ifs with h1 h2
      · exact h1
      · exact (abs_of_nonneg hκ).le
      · rw [abs_neg, abs_of_nonneg hκ]
    · dsimp only [target]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [z₀]
      split_ifs with h1 h2
      · simp [max_eq_right (sub_nonpos.mpr h1)]
      · have hgt : κ < |u i| := lt_of_not_ge h1
        rw [max_eq_left (sub_nonneg.mpr hgt.le), abs_of_nonneg h2]
      · have hgt : κ < |u i| := lt_of_not_ge h1
        have hlt : u i < 0 := lt_of_not_ge h2
        rw [max_eq_left (sub_nonneg.mpr hgt.le), abs_of_neg hlt]
        ring
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨target, hmem⟩ hlb
    fun w hw ↦ ⟨target, hmem, hw⟩

/-- For `1 ≤ m` and `0 ≤ κ`, SBP infeasibility is equivalent to `0 < sbpMinimaxValue`. -/
theorem not_isSbpFeasible_iff_sbpMinimaxValue_pos {m n : ℕ} (hm : 1 ≤ m) {κ : ℝ} (hκ : 0 ≤ κ)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    ¬ IsSbpFeasible G κ ↔ 0 < sbpMinimaxValue G κ := by
  rw [sbpMinimaxValue_eq hm hκ G, Finset.lt_inf'_iff]
  rw [isSbpFeasible_def, isSbpFeasibleVec_def]
  push Not
  constructor
  · intro h x hx
    have hx' : x ∈ scaledBinaryCube n := by
      rw [← coe_scaledBinaryCubeFinset]
      exact Finset.mem_coe.mpr hx
    obtain ⟨i, hi⟩ := h x hx'
    rw [Real.sqrt_pos]
    refine Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
    have hpos : 0 < max (|(G *ᵥ x) i| - κ) 0 := lt_max_of_lt_left (sub_pos.mpr hi)
    exact pow_pos hpos 2
  · intro h x hx
    have hx' : x ∈ scaledBinaryCubeFinset n := by
      rw [← Finset.mem_coe, coe_scaledBinaryCubeFinset]
      exact hx
    have hsqrt : 0 < Real.sqrt (∑ i, (max (|(G *ᵥ x) i| - κ) 0) ^ 2) := h x hx'
    rw [Real.sqrt_pos] at hsqrt
    by_contra! hle
    have hzero : ∑ i, (max (|(G *ᵥ x) i| - κ) 0) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [max_eq_right (sub_nonpos.mpr (hle i))]
    linarith

end FeasibilityAndMinimax

/-! ### 3. Statistical capacity, monotonicity, and algorithmic thresholds -/

section CapacityAndAlgorithms

private lemma continuous_matrixEntry {m n : ℕ} (i : Fin m) (j : Fin n) :
    Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦ G i j) :=
  (continuous_apply j).comp (continuous_apply i : Continuous fun G : Fin m → Fin n → ℝ ↦ G i)

/-- The set of `m × n` matrices that fail to be SBP feasible at margin `κ`. -/
def sbpUnsatSet (m n : ℕ) (κ : ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {G | ¬ IsSbpFeasible G κ}

/-- Definitional unfolding of `sbpUnsatSet`. -/
theorem sbpUnsatSet_def (m n : ℕ) (κ : ℝ) :
    sbpUnsatSet m n κ = {G | ¬ IsSbpFeasible G κ} := by
  rfl

/-- Membership characterization for `sbpUnsatSet`. -/
@[simp]
theorem mem_sbpUnsatSet_iff (m n : ℕ) (κ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    G ∈ sbpUnsatSet m n κ ↔ ¬ IsSbpFeasible G κ := by
  rfl

/-- `sbpUnsatSet m n κ` is Borel measurable (a finite intersection of open unions). -/
theorem measurableSet_sbpUnsatSet (m n : ℕ) (κ : ℝ) :
    MeasurableSet (sbpUnsatSet m n κ) := by
  have heq : sbpUnsatSet m n κ =
      ⋂ x ∈ scaledBinaryCubeFinset n,
        ⋃ i : Fin m, {G : Matrix (Fin m) (Fin n) ℝ | κ < |(G *ᵥ x) i|} := by
    ext G
    simp only [mem_sbpUnsatSet_iff, isSbpFeasible_iff, Set.mem_iInter,
      mem_scaledBinaryCubeFinset_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    push Not
    rfl
  rw [heq]
  refine Finset.measurableSet_biInter (scaledBinaryCubeFinset n) fun x _ ↦ ?_
  refine MeasurableSet.iUnion fun i ↦ ?_
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦ |(G *ᵥ x) i|) := by
    have hrow : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦ ∑ j : Fin n, G i j * x j) := by
      refine Finset.induction_on Finset.univ
        (by simp only [Finset.sum_empty]; exact continuous_const) fun a s ha ih ↦ ?_
      simp only [Finset.sum_insert ha]
      exact ((continuous_matrixEntry i a).mul continuous_const).add ih
    exact continuous_abs.comp (hrow.congr fun G ↦ by simp [Matrix.mulVec, dotProduct])
  exact (isOpen_lt continuous_const hcont).measurableSet

/-- Adding rows cannot decrease the Gaussian probability of SBP unsatisfiability. -/
theorem measureReal_sbpUnsatSet_mono {m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂) (κ : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix m₁ n).real (sbpUnsatSet m₁ n κ) ≤
      (TauCeti.Probability.stdGaussianMatrix m₂ n).real (sbpUnsatSet m₂ n κ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hmp : MeasurePreserving
      (fun G : Matrix (Fin (m₁ + k)) (Fin n) ℝ ↦ G.submatrix (Fin.castAdd k) id)
      (TauCeti.Probability.stdGaussianMatrix (m₁ + k) n)
      (TauCeti.Probability.stdGaussianMatrix m₁ n) :=
    measurePreserving_fst.comp
      (TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix m₁ k n)
  rw [← hmp.measureReal_preimage (measurableSet_sbpUnsatSet m₁ n κ).nullMeasurableSet]
  refine measureReal_mono fun G hG ↦ ?_
  simp only [Set.mem_preimage, mem_sbpUnsatSet_iff] at hG ⊢
  intro hfeas
  apply hG
  have hsub := isSbpFeasible_mono_rows (Nat.le_add_right m₁ k) hfeas
  have hcast : Fin.castAdd k = Fin.castLE (Nat.le_add_right m₁ k) := rfl
  rwa [hcast]

/-- Densities `α ≥ 0` where Gaussian SBP unsatisfiability probability tends to `1`. -/
def sbpUnsatDensities (κ : ℝ) : Set ℝ :=
  {α : ℝ | 0 ≤ α ∧ Filter.Tendsto
    (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α * n)) n).real
      (sbpUnsatSet (Nat.floor (α * n)) n κ))
    Filter.atTop (nhds 1)}

/-- Definitional unfolding of `sbpUnsatDensities`. -/
theorem sbpUnsatDensities_def (κ : ℝ) :
    sbpUnsatDensities κ =
      {α : ℝ | 0 ≤ α ∧ Filter.Tendsto
        (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α * n)) n).real
          (sbpUnsatSet (Nat.floor (α * n)) n κ))
        Filter.atTop (nhds 1)} := by
  rfl

/-- Membership characterization for `sbpUnsatDensities`. -/
@[simp]
theorem mem_sbpUnsatDensities_iff (κ α : ℝ) :
    α ∈ sbpUnsatDensities κ ↔ 0 ≤ α ∧ Filter.Tendsto
      (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α * n)) n).real
        (sbpUnsatSet (Nat.floor (α * n)) n κ))
      Filter.atTop (nhds 1) := by
  rfl

/-- Statistical storage capacity `sInf (sbpUnsatDensities κ)`. -/
noncomputable def sbpStorageCapacity (κ : ℝ) : ℝ :=
  sInf (sbpUnsatDensities κ)

/-- Definitional unfolding of `sbpStorageCapacity`. -/
theorem sbpStorageCapacity_def (κ : ℝ) :
    sbpStorageCapacity κ = sInf (sbpUnsatDensities κ) := by
  rfl

private def sbpQuantizeCode (prec : ℕ) (x : ℝ) : Bool × ℕ :=
  let _ := Classical.propDecidable
  (decide (0 ≤ x), min (2 ^ (2 * prec + 1)) (Nat.floor (|x| * (2 : ℝ) ^ prec)))

private def sbpQuantizeCodeBits (prec : ℕ) (p : Bool × ℕ) : List Bool :=
  p.1 :: List.ofFn (fun j : Fin (2 * prec + 1) ↦ Nat.testBit p.2 j.1)

/-- Fixed-width dyadic entrywise quantization of a real scalar at precision `prec`. -/
def sbpQuantizeEntry (prec : ℕ) (x : ℝ) : List Bool :=
  sbpQuantizeCodeBits prec (sbpQuantizeCode prec x)

/-- Definitional unfolding of `sbpQuantizeEntry`. -/
theorem sbpQuantizeEntry_def (prec : ℕ) (x : ℝ) :
    sbpQuantizeEntry prec x =
      (let _ := Classical.propDecidable; decide (0 ≤ x)) ::
        List.ofFn (fun j : Fin (2 * prec + 1) ↦
          Nat.testBit (min (2 ^ (2 * prec + 1)) (Nat.floor (|x| * (2 : ℝ) ^ prec))) j.1) := by
  rfl

/-- Entrywise dyadic rational quantization of an `m × n` real matrix into `List Bool`. -/
def sbpQuantizeMatrix {m n : ℕ} (prec : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) : List Bool :=
  (List.finRange m).flatMap fun i ↦
    (List.finRange n).flatMap fun j ↦ sbpQuantizeEntry prec (G i j)

/-- Definitional unfolding of `sbpQuantizeMatrix`. -/
theorem sbpQuantizeMatrix_def {m n : ℕ} (prec : ℕ) (G : Matrix (Fin m) (Fin n) ℝ) :
    sbpQuantizeMatrix prec G =
      (List.finRange m).flatMap fun i ↦
        (List.finRange n).flatMap fun j ↦ sbpQuantizeEntry prec (G i j) := by
  rfl

/-- Decoding a Boolean output list to a vector in `scaledBinaryCube n`. -/
noncomputable def sbpDecodeBits (n : ℕ) (bits : List Bool) : Fin n → ℝ :=
  fun i ↦ if bits[i.1]?.getD false then (Real.sqrt n)⁻¹ else -(Real.sqrt n)⁻¹

/-- Definitional unfolding of `sbpDecodeBits`. -/
theorem sbpDecodeBits_def (n : ℕ) (bits : List Bool) :
    sbpDecodeBits n bits =
      fun i ↦ if bits[i.1]?.getD false then (Real.sqrt n)⁻¹ else -(Real.sqrt n)⁻¹ := by
  rfl

/-- Evaluation of `sbpDecodeBits` at coordinate `i`. -/
@[simp]
theorem sbpDecodeBits_apply (n : ℕ) (bits : List Bool) (i : Fin n) :
    sbpDecodeBits n bits i =
      if bits[i.1]?.getD false then (Real.sqrt n)⁻¹ else -(Real.sqrt n)⁻¹ := by
  rfl

/-- Every decoded vector `sbpDecodeBits n bits` lies in `scaledBinaryCube n`. -/
theorem sbpDecodeBits_mem_scaledBinaryCube (n : ℕ) (bits : List Bool) :
    sbpDecodeBits n bits ∈ scaledBinaryCube n := by
  intro i
  by_cases h : bits[i.1]?.getD false <;> simp [h]

/-- A discrete SBP solver is polynomial-time computable in its Boolean list input. -/
def IsPolyTimeSbpSolver (alg : List Bool → List Bool) : Prop :=
  Computability.ComputableInPolyTime (id : List Bool → List Bool) id alg

/-- Definitional unfolding of `IsPolyTimeSbpSolver`. -/
theorem isPolyTimeSbpSolver_def (alg : List Bool → List Bool) :
    IsPolyTimeSbpSolver alg =
      Computability.ComputableInPolyTime (id : List Bool → List Bool) id alg := by
  rfl

/-- Equivalence characterization for `IsPolyTimeSbpSolver`. -/
@[simp]
theorem isPolyTimeSbpSolver_iff (alg : List Bool → List Bool) :
    IsPolyTimeSbpSolver alg ↔
      Computability.ComputableInPolyTime (id : List Bool → List Bool) id alg := by
  rfl

/-- Density `α` is polynomial-time solvable at margin `κ` if a single `IsPolyTimeSbpSolver`
acting on polynomial-precision quantized matrices succeeds with probability tending to `1`. -/
def SbpPolyTimeSolvableAt (α κ : ℝ) : Prop :=
  0 ≤ α ∧ ∃ (alg : List Bool → List Bool) (prec : ℕ → ℕ) (B : Polynomial ℕ),
    IsPolyTimeSbpSolver alg ∧ (∀ n, prec n ≤ B.eval n) ∧
    Filter.Tendsto
      (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α * n)) n).real
        {G | ∀ i, |(G *ᵥ sbpDecodeBits n
          (alg (sbpQuantizeMatrix (prec n) G))) i| ≤ κ})
      Filter.atTop (nhds 1)

/-- Definitional unfolding of `SbpPolyTimeSolvableAt`. -/
theorem sbpPolyTimeSolvableAt_def (α κ : ℝ) :
    SbpPolyTimeSolvableAt α κ =
      (0 ≤ α ∧ ∃ (alg : List Bool → List Bool) (prec : ℕ → ℕ) (B : Polynomial ℕ),
        IsPolyTimeSbpSolver alg ∧ (∀ n, prec n ≤ B.eval n) ∧
        Filter.Tendsto
          (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α * n)) n).real
            {G | ∀ i, |(G *ᵥ sbpDecodeBits n
              (alg (sbpQuantizeMatrix (prec n) G))) i| ≤ κ})
          Filter.atTop (nhds 1)) := by
  rfl

/-- Equivalence characterization for `SbpPolyTimeSolvableAt`. -/
@[simp]
theorem sbpPolyTimeSolvableAt_iff (α κ : ℝ) :
    SbpPolyTimeSolvableAt α κ ↔
      0 ≤ α ∧ ∃ (alg : List Bool → List Bool) (prec : ℕ → ℕ) (B : Polynomial ℕ),
        IsPolyTimeSbpSolver alg ∧ (∀ n, prec n ≤ B.eval n) ∧
        Filter.Tendsto
          (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α * n)) n).real
            {G | ∀ i, |(G *ᵥ sbpDecodeBits n
              (alg (sbpQuantizeMatrix (prec n) G))) i| ≤ κ})
          Filter.atTop (nhds 1) := by
  rfl

/-- Set of densities `α ≥ 0` that are polynomial-time solvable at margin `κ`. -/
def sbpPolySolvableDensities (κ : ℝ) : Set ℝ :=
  {α | SbpPolyTimeSolvableAt α κ}

/-- Definitional unfolding of `sbpPolySolvableDensities`. -/
theorem sbpPolySolvableDensities_def (κ : ℝ) :
    sbpPolySolvableDensities κ = {α | SbpPolyTimeSolvableAt α κ} := by
  rfl

/-- Membership characterization for `sbpPolySolvableDensities`. -/
@[simp]
theorem mem_sbpPolySolvableDensities_iff (κ α : ℝ) :
    α ∈ sbpPolySolvableDensities κ ↔ SbpPolyTimeSolvableAt α κ := by
  rfl

/-- Set of densities `α ≥ 0` at and above which every polynomial-time solver fails w.h.p. -/
def sbpPolyUnsolvableDensities (κ : ℝ) : Set ℝ :=
  {α : ℝ | 0 ≤ α ∧ ∀ α' : ℝ, α ≤ α' →
    ∀ (alg : List Bool → List Bool) (prec : ℕ → ℕ) (B : Polynomial ℕ),
      IsPolyTimeSbpSolver alg → (∀ n, prec n ≤ B.eval n) →
      Filter.Tendsto
        (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α' * n)) n).real
          {G | ∃ i, κ < |(G *ᵥ sbpDecodeBits n
            (alg (sbpQuantizeMatrix (prec n) G))) i|})
        Filter.atTop (nhds 1)}

/-- Definitional unfolding of `sbpPolyUnsolvableDensities`. -/
theorem sbpPolyUnsolvableDensities_def (κ : ℝ) :
    sbpPolyUnsolvableDensities κ =
      {α : ℝ | 0 ≤ α ∧ ∀ α' : ℝ, α ≤ α' →
        ∀ (alg : List Bool → List Bool) (prec : ℕ → ℕ) (B : Polynomial ℕ),
          IsPolyTimeSbpSolver alg → (∀ n, prec n ≤ B.eval n) →
          Filter.Tendsto
            (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α' * n)) n).real
              {G | ∃ i, κ < |(G *ᵥ sbpDecodeBits n
                (alg (sbpQuantizeMatrix (prec n) G))) i|})
            Filter.atTop (nhds 1)} := by
  rfl

/-- Membership characterization for `sbpPolyUnsolvableDensities`. -/
@[simp]
theorem mem_sbpPolyUnsolvableDensities_iff (κ α : ℝ) :
    α ∈ sbpPolyUnsolvableDensities κ ↔
      0 ≤ α ∧ ∀ α' : ℝ, α ≤ α' →
        ∀ (alg : List Bool → List Bool) (prec : ℕ → ℕ) (B : Polynomial ℕ),
          IsPolyTimeSbpSolver alg → (∀ n, prec n ≤ B.eval n) →
          Filter.Tendsto
            (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α' * n)) n).real
              {G | ∃ i, κ < |(G *ᵥ sbpDecodeBits n
                (alg (sbpQuantizeMatrix (prec n) G))) i|})
            Filter.atTop (nhds 1) := by
  rfl

/-- Lower algorithmic threshold `sSup (sbpPolySolvableDensities κ)`. -/
noncomputable def sbpLowerAlgoThreshold (κ : ℝ) : ℝ :=
  sSup (sbpPolySolvableDensities κ)

/-- Definitional unfolding of `sbpLowerAlgoThreshold`. -/
theorem sbpLowerAlgoThreshold_def (κ : ℝ) :
    sbpLowerAlgoThreshold κ = sSup (sbpPolySolvableDensities κ) := by
  rfl

/-- Upper algorithmic threshold `sInf (sbpPolyUnsolvableDensities κ)`. -/
noncomputable def sbpUpperAlgoThreshold (κ : ℝ) : ℝ :=
  sInf (sbpPolyUnsolvableDensities κ)

/-- Definitional unfolding of `sbpUpperAlgoThreshold`. -/
theorem sbpUpperAlgoThreshold_def (κ : ℝ) :
    sbpUpperAlgoThreshold κ = sInf (sbpPolyUnsolvableDensities κ) := by
  rfl

/-- Statistical-computational gap `sbpStorageCapacity κ - sbpLowerAlgoThreshold κ`. -/
noncomputable def sbpStatCompGap (κ : ℝ) : ℝ :=
  sbpStorageCapacity κ - sbpLowerAlgoThreshold κ

/-- Definitional unfolding of `sbpStatCompGap`. -/
theorem sbpStatCompGap_def (κ : ℝ) :
    sbpStatCompGap κ = sbpStorageCapacity κ - sbpLowerAlgoThreshold κ := by
  rfl

private lemma measurable_sbpQuantizeCode (prec : ℕ) : Measurable (sbpQuantizeCode prec) := by
  let _ := Classical.propDecidable
  have hfloor : Measurable (fun x : ℝ ↦ Nat.floor (|x| * (2 : ℝ) ^ prec)) :=
    Nat.measurable_floor.comp (continuous_abs.measurable.mul measurable_const)
  have hmin : Measurable (fun x : ℝ ↦
      min (2 ^ (2 * prec + 1)) (Nat.floor (|x| * (2 : ℝ) ^ prec))) :=
    measurable_const.min hfloor
  have hsign : Measurable (fun x : ℝ ↦ decide (0 ≤ x)) := by
    have heq : (fun x : ℝ ↦ decide (0 ≤ x)) = fun x : ℝ ↦ if 0 ≤ x then true else false := by
      ext x; by_cases h : 0 ≤ x <;> simp [h]
    rw [heq]
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  exact hsign.prodMk hmin

private lemma measurableSet_sbpSolverSuccess (m n prec : ℕ) (κ : ℝ)
    (alg : List Bool → List Bool) :
    MeasurableSet
      {G : Matrix (Fin m) (Fin n) ℝ |
        ∀ i, |(G *ᵥ sbpDecodeBits n (alg (sbpQuantizeMatrix prec G))) i| ≤ κ} := by
  have heq :
      {G : Matrix (Fin m) (Fin n) ℝ |
        ∀ i, |(G *ᵥ sbpDecodeBits n (alg (sbpQuantizeMatrix prec G))) i| ≤ κ} =
      ⋂ i : Fin m, {G : Matrix (Fin m) (Fin n) ℝ |
        |(G *ᵥ sbpDecodeBits n (alg (sbpQuantizeMatrix prec G))) i| ≤ κ} := by
    ext G; simp
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  let codeOf : Matrix (Fin m) (Fin n) ℝ → Fin m × Fin n → Bool × ℕ :=
    fun G p ↦ sbpQuantizeCode prec (G p.1 p.2)
  have hcode : Measurable codeOf :=
    measurable_pi_iff.mpr fun p ↦
      (measurable_sbpQuantizeCode prec).comp (continuous_matrixEntry p.1 p.2).measurable
  let decOf : (Fin m × Fin n → Bool × ℕ) → Fin n → ℝ := fun φ ↦
    sbpDecodeBits n (alg ((List.finRange m).flatMap fun i' ↦
      (List.finRange n).flatMap fun j' ↦ sbpQuantizeCodeBits prec (φ (i', j'))))
  have hdec_eq : (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      sbpDecodeBits n (alg (sbpQuantizeMatrix prec G))) = decOf ∘ codeOf := by
    ext G j; rfl
  have hdec : Measurable (decOf ∘ codeOf) := (measurable_of_countable decOf).comp hcode
  have hmul : Measurable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      |(G *ᵥ sbpDecodeBits n (alg (sbpQuantizeMatrix prec G))) i|) := by
    have hrow : Measurable (fun G : Matrix (Fin m) (Fin n) ℝ ↦
        ∑ j : Fin n, G i j * (decOf ∘ codeOf) G j) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        (continuous_matrixEntry i j).measurable.mul ((measurable_pi_apply j).comp hdec)
    have hrow_eq (G : Matrix (Fin m) (Fin n) ℝ) :
        (G *ᵥ sbpDecodeBits n (alg (sbpQuantizeMatrix prec G))) i =
          ∑ j : Fin n, G i j * (decOf ∘ codeOf) G j := by
      simp only [Matrix.mulVec, dotProduct, ← hdec_eq]
    simp_rw [hrow_eq]
    exact continuous_abs.measurable.comp hrow
  exact hmul measurableSet_Iic

/-- Density `0` is always polynomial-time solvable whenever `0 ≤ κ`. -/
theorem zero_mem_sbpPolySolvableDensities {κ : ℝ} (_hκ : 0 ≤ κ) :
    (0 : ℝ) ∈ sbpPolySolvableDensities κ := by
  rw [mem_sbpPolySolvableDensities_iff, sbpPolyTimeSolvableAt_def]
  refine ⟨le_rfl, fun _ ↦ [], fun _ ↦ 0, 0, ?_, fun _ ↦ by simp, ?_⟩
  · exact Computability.computableInPolyTime_const id id []
  · have huniv : ∀ n : ℕ,
        {G : Matrix (Fin ⌊(0 : ℝ) * n⌋₊) (Fin n) ℝ |
          ∀ i, |(G *ᵥ sbpDecodeBits n (sbpQuantizeMatrix 0 G |> fun _ ↦ [])) i| ≤ κ} =
        Set.univ := by
      intro n
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro i
      exact Fin.elim0 (Fin.cast (by simp) i)
    simp_rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
    exact tendsto_const_nhds

/-- Every statistically unsatisfiable density belongs to `sbpPolyUnsolvableDensities κ`. -/
theorem sbpUnsat_subset_polyUnsolvable (κ : ℝ) :
    sbpUnsatDensities κ ⊆ sbpPolyUnsolvableDensities κ := by
  intro α hα
  rw [mem_sbpUnsatDensities_iff] at hα
  rw [mem_sbpPolyUnsolvableDensities_iff]
  refine ⟨hα.1, fun α' hα' alg prec _ _ _ ↦ ?_⟩
  have hle : ∀ n : ℕ,
      (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α * n)) n).real
        (sbpUnsatSet (Nat.floor (α * n)) n κ) ≤
      (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α' * n)) n).real
        {G | ∃ i, κ < |(G *ᵥ sbpDecodeBits n
          (alg (sbpQuantizeMatrix (prec n) G))) i|} := by
    intro n
    have hfl : Nat.floor (α * n) ≤ Nat.floor (α' * n) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right hα' (Nat.cast_nonneg n))
    have hmono := measureReal_sbpUnsatSet_mono hfl (n := n) κ
    refine hmono.trans (measureReal_mono fun G hG ↦ ?_)
    rw [mem_sbpUnsatSet_iff, isSbpFeasible_def, isSbpFeasibleVec_def] at hG
    push Not at hG
    exact hG (sbpDecodeBits n (alg (sbpQuantizeMatrix (prec n) G)))
      (sbpDecodeBits_mem_scaledBinaryCube n _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hα.2 tendsto_const_nhds hle
    fun n ↦ measureReal_le_one

/-- Every polynomial-time solvable density is at most every polynomial-time unsolvable density. -/
theorem sbpPolySolvable_le_polyUnsolvable {κ α₁ α₂ : ℝ}
    (h₁ : α₁ ∈ sbpPolySolvableDensities κ) (h₂ : α₂ ∈ sbpPolyUnsolvableDensities κ) :
    α₁ ≤ α₂ := by
  by_contra! hlt
  rw [mem_sbpPolySolvableDensities_iff, sbpPolyTimeSolvableAt_def] at h₁
  rw [mem_sbpPolyUnsolvableDensities_iff] at h₂
  rcases h₁ with ⟨_, alg, prec, B, halg, hB, hsuc⟩
  have hfail := h₂.2 α₁ hlt.le alg prec B halg hB
  have hcompl : ∀ n : ℕ,
      (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α₁ * n)) n).real
        {G | ∃ i, κ < |(G *ᵥ sbpDecodeBits n
          (alg (sbpQuantizeMatrix (prec n) G))) i|} =
      1 - (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α₁ * n)) n).real
        {G | ∀ i, |(G *ᵥ sbpDecodeBits n
          (alg (sbpQuantizeMatrix (prec n) G))) i| ≤ κ} := by
    intro n
    have heq :
        {G : Matrix (Fin (Nat.floor (α₁ * n))) (Fin n) ℝ |
          ∃ i, κ < |(G *ᵥ sbpDecodeBits n (alg (sbpQuantizeMatrix (prec n) G))) i|} =
        {G : Matrix (Fin (Nat.floor (α₁ * n))) (Fin n) ℝ |
          ∀ i, |(G *ᵥ sbpDecodeBits n (alg (sbpQuantizeMatrix (prec n) G))) i| ≤ κ}ᶜ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      push Not
      rfl
    rw [heq, measureReal_compl (measurableSet_sbpSolverSuccess _ _ _ _ _)]
    simp
  simp_rw [hcompl] at hfail
  have hzero : Filter.Tendsto
      (fun n : ℕ ↦ 1 - (TauCeti.Probability.stdGaussianMatrix (Nat.floor (α₁ * n)) n).real
        {G | ∀ i, |(G *ᵥ sbpDecodeBits n
          (alg (sbpQuantizeMatrix (prec n) G))) i| ≤ κ})
      Filter.atTop (nhds (1 - 1)) :=
    tendsto_const_nhds.sub hsuc
  rw [sub_self] at hzero
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hfail hzero
  norm_num at h10

/-- Every polynomial-time solvable density is at most every unsatisfiable density. -/
theorem sbpPolySolvable_le_unsat {κ α₁ α₂ : ℝ}
    (h₁ : α₁ ∈ sbpPolySolvableDensities κ) (h₂ : α₂ ∈ sbpUnsatDensities κ) :
    α₁ ≤ α₂ :=
  sbpPolySolvable_le_polyUnsolvable h₁ (sbpUnsat_subset_polyUnsolvable κ h₂)

/-- `sbpLowerAlgoThreshold κ ≤ sbpUpperAlgoThreshold κ` when both density sets are nonempty. -/
theorem sbpLowerAlgoThreshold_le_upper {κ : ℝ}
    (hS : (sbpPolySolvableDensities κ).Nonempty)
    (hU : (sbpPolyUnsolvableDensities κ).Nonempty) :
    sbpLowerAlgoThreshold κ ≤ sbpUpperAlgoThreshold κ := by
  rw [sbpLowerAlgoThreshold_def, sbpUpperAlgoThreshold_def]
  refine le_csInf hU fun α₂ hα₂ ↦ ?_
  exact csSup_le hS fun α₁ hα₁ ↦ sbpPolySolvable_le_polyUnsolvable hα₁ hα₂

/-- `sbpUpperAlgoThreshold κ ≤ sbpStorageCapacity κ` when `sbpUnsatDensities κ` is nonempty. -/
theorem sbpUpperAlgoThreshold_le_capacity {κ : ℝ}
    (hU : (sbpUnsatDensities κ).Nonempty) :
    sbpUpperAlgoThreshold κ ≤ sbpStorageCapacity κ := by
  rw [sbpUpperAlgoThreshold_def, sbpStorageCapacity_def]
  refine csInf_le_csInf ⟨0, fun α hα ↦ ((mem_sbpPolyUnsolvableDensities_iff κ α).mp hα).1⟩
    hU (sbpUnsat_subset_polyUnsolvable κ)

/-- `sbpLowerAlgoThreshold κ ≤ sbpStorageCapacity κ` when both sets are nonempty. -/
theorem sbpLowerAlgoThreshold_le_capacity {κ : ℝ}
    (hS : (sbpPolySolvableDensities κ).Nonempty)
    (hU : (sbpUnsatDensities κ).Nonempty) :
    sbpLowerAlgoThreshold κ ≤ sbpStorageCapacity κ :=
  (sbpLowerAlgoThreshold_le_upper hS (hU.mono (sbpUnsat_subset_polyUnsolvable κ))).trans
    (sbpUpperAlgoThreshold_le_capacity hU)

end CapacityAndAlgorithms

/-! ### 4. Exact Gaussian inner expectations and capacity curves -/

section InnerExpectationsAndCurves

/-- Truncated quadratic Gaussian second moment `𝔼[(max(|u| - κ, 0))^2]` for `u ~ N(0, 1)`. -/
noncomputable def sbpTruncQuadSecondMoment (κ : ℝ) : ℝ :=
  ∫ u, (max (|u| - κ) 0) ^ 2 ∂gaussianReal 0 1

/-- Definitional unfolding of `sbpTruncQuadSecondMoment`. -/
theorem sbpTruncQuadSecondMoment_def (κ : ℝ) :
    sbpTruncQuadSecondMoment κ = ∫ u, (max (|u| - κ) 0) ^ 2 ∂gaussianReal 0 1 := by
  rfl

/-- Exact closed-form evaluation of `sbpTruncQuadSecondMoment κ` for `0 ≤ κ`. -/
theorem sbpTruncQuadSecondMoment_eq {κ : ℝ} (hκ : 0 ≤ κ) :
    sbpTruncQuadSecondMoment κ =
      2 * (-κ * Real.exp (-κ ^ 2 / 2) / Real.sqrt (2 * Real.pi) +
        (κ ^ 2 + 1) * TauCeti.Real.erfc (κ / Real.sqrt 2) / 2) := by
  have hsplit : ∀ u : ℝ,
      (max (|u| - κ) 0) ^ 2 = (max (u - κ) 0) ^ 2 + (max (-u - κ) 0) ^ 2 := by
    intro u
    rcases le_total u 0 with hu | hu
    · have h1 : u - κ ≤ 0 := by linarith
      rw [abs_of_nonpos hu, max_eq_right h1, zero_pow two_ne_zero, zero_add]
    · have h2 : -u - κ ≤ 0 := by linarith
      rw [abs_of_nonneg hu, max_eq_right h2, zero_pow two_ne_zero, add_zero]
  have hint1 : Integrable (fun u : ℝ ↦ (max (u - κ) 0) ^ 2) (gaussianReal 0 1) := by
    have hmap : (gaussianReal 0 1).map (fun u : ℝ ↦ u - κ) = gaussianReal (-κ) 1 := by
      simpa using gaussianReal_map_sub_const (μ := (0 : ℝ)) (v := 1) κ
    have hmem := integrable_sq_max_zero_gaussianReal (-κ) 1
    rw [← hmap, integrable_map_measure (by fun_prop) (by fun_prop)] at hmem
    exact hmem
  have hint2 : Integrable (fun u : ℝ ↦ (max (-u - κ) 0) ^ 2) (gaussianReal 0 1) := by
    have hsym : (gaussianReal (0 : ℝ) 1).map (fun u : ℝ ↦ -u) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    rw [← hsym, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using hint1
  rw [sbpTruncQuadSecondMoment_def]
  simp_rw [hsplit]
  rw [integral_add hint1 hint2]
  have heven : (∫ u : ℝ, (max (-u - κ) 0) ^ 2 ∂gaussianReal 0 1) =
      ∫ u : ℝ, (max (u - κ) 0) ^ 2 ∂gaussianReal 0 1 := by
    have hsym : (gaussianReal (0 : ℝ) 1).map (fun u : ℝ ↦ -u) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    conv_rhs => rw [← hsym, integral_map (by fun_prop) (by fun_prop)]
  have hshift : (∫ u : ℝ, (max (u - κ) 0) ^ 2 ∂gaussianReal 0 1) =
      ∫ w : ℝ, (max w 0) ^ 2 ∂gaussianReal (-κ) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := by
    have hmap : (gaussianReal (0 : ℝ) 1).map (fun u : ℝ ↦ u - κ) =
        gaussianReal (-κ) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := by
      rw [gaussianReal_map_sub_const, zero_sub]
      congr 1; exact Subtype.ext (by norm_num)
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  rw [heven, ← two_mul, hshift, integral_sq_max_zero_gaussianReal (-κ) one_pos]
  have hpdf : gaussianPDFReal 0 1 (-κ / 1) = Real.exp (-κ ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
    rw [div_one, TauCeti.Probability.gaussianPDFReal_zero_neg,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp : -κ ^ 2 / 2 = -(κ ^ 2 / 2) := by ring
    rw [hexp]
    ring
  have hcdf : cdf (gaussianReal 0 1) (-κ / 1) = TauCeti.Real.erfc (κ / Real.sqrt 2) / 2 := by
    rw [div_one, TauCeti.Probability.cdf_gaussianReal_zero_one, neg_div, TauCeti.Real.erf_neg,
      TauCeti.Real.erfc_def]
    ring
  rw [hpdf, hcdf]
  ring

/-- `sbpTruncQuadSecondMoment κ` is strictly positive for `0 ≤ κ`. -/
theorem sbpTruncQuadSecondMoment_pos {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < sbpTruncQuadSecondMoment κ := by
  have hint_pos : Integrable (fun u : ℝ ↦ (max (|u| - κ) 0) ^ 2) (gaussianReal 0 1) := by
    have hmem : Integrable (fun u : ℝ ↦ id u ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) 2 (by simp)).integrable_sq
    refine hmem.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [id_eq]
    have hle : max (|u| - κ) 0 ≤ |u| := max_le (sub_le_self _ hκ) (abs_nonneg u)
    simpa [sq_abs] using pow_le_pow_left₀ (le_max_right _ _) hle 2
  have hset_ge : (gaussianReal (0 : ℝ) 1).real (Set.Ioi (κ + 1)) ≤
      ∫ u in Set.Ioi (κ + 1), (max (|u| - κ) 0) ^ 2 ∂gaussianReal 0 1 := by
    rw [show (gaussianReal (0 : ℝ) 1).real (Set.Ioi (κ + 1)) =
        ∫ _ in Set.Ioi (κ + 1), (1 : ℝ) ∂gaussianReal 0 1 by simp]
    refine setIntegral_mono_on (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _))
      hint_pos.integrableOn measurableSet_Ioi fun u hu ↦ ?_
    have hu_gt : κ + 1 < u := hu
    have hu_pos : 0 ≤ u := by linarith
    have hsub : 1 ≤ |u| - κ := by rw [abs_of_nonneg hu_pos]; linarith
    have hmax : 1 ≤ max (|u| - κ) 0 := hsub.trans (le_max_left _ _)
    nlinarith
  have hmono : ∫ u in Set.Ioi (κ + 1), (max (|u| - κ) 0) ^ 2 ∂gaussianReal 0 1 ≤
      sbpTruncQuadSecondMoment κ :=
    setIntegral_le_integral hint_pos (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hmeas_pos : 0 < (gaussianReal (0 : ℝ) 1).real (Set.Ioi (κ + 1)) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero (κ + 1)]
    exact half_pos (TauCeti.Real.erfc_pos _)
  linarith

/-- First-level (Gordon / annealed-convex) capacity `2 / (π * sbpTruncQuadSecondMoment κ)`. -/
noncomputable def sbpFirstLevelCapacity (κ : ℝ) : ℝ :=
  2 / (Real.pi * sbpTruncQuadSecondMoment κ)

/-- Definitional unfolding of `sbpFirstLevelCapacity`. -/
theorem sbpFirstLevelCapacity_def (κ : ℝ) :
    sbpFirstLevelCapacity κ = 2 / (Real.pi * sbpTruncQuadSecondMoment κ) := by
  rfl

/-- Explicit closed-form formula for `sbpFirstLevelCapacity κ` when `0 ≤ κ`. -/
theorem sbpFirstLevelCapacity_eq {κ : ℝ} (hκ : 0 ≤ κ) :
    sbpFirstLevelCapacity κ =
      (Real.pi * (-κ * Real.exp (-κ ^ 2 / 2) / Real.sqrt (2 * Real.pi) +
        (κ ^ 2 + 1) * TauCeti.Real.erfc (κ / Real.sqrt 2) / 2))⁻¹ := by
  have hdiv : ∀ y : ℝ, 2 / (2 * y) = y⁻¹ := fun y ↦ by
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [sbpFirstLevelCapacity_def, sbpTruncQuadSecondMoment_eq hκ, ← mul_assoc,
    mul_comm Real.pi 2, mul_assoc, hdiv]

/-- Annealed SBP capacity formula `-log 2 / log (erf (κ / √2))`. -/
noncomputable def sbpCapacityFormula (κ : ℝ) : ℝ :=
  -Real.log 2 / Real.log (TauCeti.Real.erf (κ / Real.sqrt 2))

/-- Definitional unfolding of `sbpCapacityFormula`. -/
theorem sbpCapacityFormula_def (κ : ℝ) :
    sbpCapacityFormula κ = -Real.log 2 / Real.log (TauCeti.Real.erf (κ / Real.sqrt 2)) := by
  rfl

/-- `sbpCapacityFormula κ` is strictly positive for `0 < κ`. -/
theorem sbpCapacityFormula_pos {κ : ℝ} (hκ : 0 < κ) : 0 < sbpCapacityFormula κ := by
  rw [sbpCapacityFormula_def]
  have harg : 0 < κ / Real.sqrt 2 := div_pos hκ (Real.sqrt_pos.mpr two_pos)
  have herf_pos : 0 < TauCeti.Real.erf (κ / Real.sqrt 2) := TauCeti.Real.erf_pos harg
  have herf_lt : TauCeti.Real.erf (κ / Real.sqrt 2) < 1 := TauCeti.Real.erf_lt_one _
  have hnum : -Real.log 2 < 0 := neg_lt_zero.mpr (Real.log_pos (by norm_num))
  have hden : Real.log (TauCeti.Real.erf (κ / Real.sqrt 2)) < 0 :=
    Real.log_neg herf_pos herf_lt
  exact div_pos_of_neg_of_neg hnum hden

/-- Exact folded-normal exponential inner expectation under `N(0, 1)`. -/
theorem integral_exp_mul_abs_add_gaussianReal {σ : ℝ} (hσ : 0 < σ) (c ζ : ℝ) :
    (∫ h, Real.exp (c * |σ * h + ζ|) ∂gaussianReal 0 1) =
      2⁻¹ * Real.exp (σ ^ 2 * c ^ 2 / 2) *
        (Real.exp (-c * ζ) * TauCeti.Real.erfc (-(c * σ - ζ / σ) / Real.sqrt 2) +
          Real.exp (c * ζ) * TauCeti.Real.erfc (-(c * σ + ζ / σ) / Real.sqrt 2)) := by
  have hlaw : (gaussianReal (0 : ℝ) 1).map (fun h : ℝ ↦ |σ * h + ζ|) =
      TauCeti.Probability.foldedNormalMeasure ζ σ := by
    have haff : (gaussianReal (0 : ℝ) 1).map (fun h : ℝ ↦ ζ + σ * h) =
        gaussianReal ζ (σ ^ 2).toNNReal := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      simp only [mul_zero, add_zero, mul_one]
      congr 1; ext; simp [Real.coe_toNNReal _ (sq_nonneg σ)]
    have hcomp : (fun h : ℝ ↦ |σ * h + ζ|) = (|·|) ∘ (fun h : ℝ ↦ ζ + σ * h) := by
      ext h; simp [add_comm]
    rw [hcomp, ← Measure.map_map continuous_abs.measurable (by fun_prop), haff,
      TauCeti.Probability.foldedNormalMeasure_of_scale_pos hσ]
  have hint : ∫ h, Real.exp (c * |σ * h + ζ|) ∂gaussianReal 0 1 =
      mgf id (TauCeti.Probability.foldedNormalMeasure ζ σ) c := by
    rw [mgf, ← hlaw, integral_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hint, TauCeti.Probability.mgf_id_foldedNormalMeasure ζ hσ c]
  have hcdf : ∀ x : ℝ, cdf (gaussianReal 0 1) x = 2⁻¹ * TauCeti.Real.erfc (-x / Real.sqrt 2) := by
    intro x
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one, ← neg_neg (x / Real.sqrt 2),
      TauCeti.Real.erf_neg, ← neg_div, TauCeti.Real.erfc_def]
    ring
  rw [hcdf, hcdf]
  have ha1 : -(ζ / σ + σ * c) / Real.sqrt 2 = -(c * σ + ζ / σ) / Real.sqrt 2 := by ring
  have ha2 : -(-ζ / σ + σ * c) / Real.sqrt 2 = -(c * σ - ζ / σ) / Real.sqrt 2 := by ring
  rw [ha1, ha2]
  have he1 : Real.exp (ζ * c + σ ^ 2 * c ^ 2 / 2) =
      Real.exp (σ ^ 2 * c ^ 2 / 2) * Real.exp (c * ζ) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-(ζ * c) + σ ^ 2 * c ^ 2 / 2) =
      Real.exp (σ ^ 2 * c ^ 2 / 2) * Real.exp (-c * ζ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he1, he2]
  ring

private lemma setIntegral_Ioi_exp_neg_mul_sq_mul_gaussianPDFReal {σ B δ : ℝ}
    (hσ : 0 < σ) (hB : 0 ≤ B) :
    ∫ u in Set.Ioi (-δ / σ), Real.exp (-B * (σ * u + δ) ^ 2) * gaussianPDFReal 0 1 u =
      Real.exp (-B * δ ^ 2 / (2 * σ ^ 2 * B + 1)) / (2 * Real.sqrt (2 * σ ^ 2 * B + 1)) *
        TauCeti.Real.erfc ((-δ / σ) / Real.sqrt (4 * σ ^ 2 * B + 2)) := by
  let A : ℝ := 2 * σ ^ 2 * B + 1
  have hA : 0 < A := by positivity
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  let m : ℝ := 2 * σ * B * δ / A
  let c₀ : ℝ := Real.exp (-B * δ ^ 2 / A)
  have hker : ∀ u : ℝ,
      Real.exp (-B * (σ * u + δ) ^ 2) * gaussianPDFReal 0 1 u =
        (c₀ / Real.sqrt A) *
          (Real.sqrt A * gaussianPDFReal 0 1 (Real.sqrt A * (u + m))) := by
    intro u
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp :
        -B * (σ * u + δ) ^ 2 + -(u ^ 2 / 2) =
          -B * δ ^ 2 / A + -((Real.sqrt A * (u + m)) ^ 2 / 2) := by
      rw [mul_pow, Real.sq_sqrt hA.le]
      dsimp only [m, A]
      field_simp [hA.ne']
      ring
    calc Real.exp (-B * (σ * u + δ) ^ 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-B * (σ * u + δ) ^ 2 + -(u ^ 2 / 2)) := by
          rw [Real.exp_add]; ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
            (c₀ * Real.exp (-((Real.sqrt A * (u + m)) ^ 2 / 2))) := by
          rw [hexp, Real.exp_add]
      _ = (c₀ / Real.sqrt A) *
            (Real.sqrt A * ((Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-((Real.sqrt A * (u + m)) ^ 2 / 2)))) := by
          field_simp [hsA.ne']
  simp_rw [hker]
  rw [integral_const_mul]
  let h : ℝ := -δ / σ
  have hshift :
      (∫ u in Set.Ioi h, Real.sqrt A * gaussianPDFReal 0 1 (Real.sqrt A * (u + m))) =
        ∫ w in Set.Ioi (h + m), Real.sqrt A * gaussianPDFReal 0 1 (Real.sqrt A * w) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hind : ∀ u : ℝ,
        (Set.Ioi h).indicator
            (fun x ↦ Real.sqrt A * gaussianPDFReal 0 1 (Real.sqrt A * (x + m))) u =
          (Set.Ioi (h + m)).indicator
            (fun x ↦ Real.sqrt A * gaussianPDFReal 0 1 (Real.sqrt A * x)) (u + m) := by
      intro u
      by_cases hu : h < u
      · have hu' : h + m < u + m := by linarith
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
      · have hu' : ¬ (h + m < u + m) := by linarith
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
    simp_rw [hind]
    exact integral_add_right_eq_self
      (fun x ↦ (Set.Ioi (h + m)).indicator
        (fun y ↦ Real.sqrt A * gaussianPDFReal 0 1 (Real.sqrt A * y)) x) m
  have hscale :
      (∫ w in Set.Ioi (h + m), Real.sqrt A * gaussianPDFReal 0 1 (Real.sqrt A * w)) =
        ∫ y in Set.Ioi (Real.sqrt A * (h + m)), gaussianPDFReal 0 1 y := by
    rw [integral_const_mul,
      integral_comp_mul_left_Ioi (gaussianPDFReal 0 1) (h + m) hsA, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hsA.ne', one_mul]
  have hbound : Real.sqrt A * (h + m) = h / Real.sqrt A := by
    have hhm : h + m = h / A := by
      dsimp only [h, m, A]
      field_simp [hσ.ne', hA.ne']
      ring
    rw [hhm]
    field_simp [hsA.ne']
    rw [Real.sq_sqrt hA.le]
    ring
  rw [hshift, hscale, hbound, integral_Ioi_gaussianPDFReal_zero_one]
  have hcdf : cdf (gaussianReal 0 1) (-(h / Real.sqrt A)) =
      2⁻¹ * TauCeti.Real.erfc (h / Real.sqrt (4 * σ ^ 2 * B + 2)) := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one, neg_div, TauCeti.Real.erf_neg,
      TauCeti.Real.erfc_def, div_div]
    have hsq : Real.sqrt A * Real.sqrt 2 = Real.sqrt (4 * σ ^ 2 * B + 2) := by
      rw [← Real.sqrt_mul hA.le]
      congr 1
      dsimp only [A]
      ring
    rw [hsq]
    ring
  rw [hcdf]
  dsimp only [c₀, A, h]
  ring

/-- Exact truncated-quadratic Gaussian inner expectation under `N(0, 1)`. -/
theorem integral_exp_neg_mul_max_abs_sub_sq_gaussianReal {σ B κ : ℝ}
    (hσ : 0 < σ) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (η : ℝ) :
    (∫ u, Real.exp (-B * (max (|σ * u + η| - κ) 0) ^ 2) ∂gaussianReal 0 1) =
      Real.exp (-B * (η - κ) ^ 2 / (2 * σ ^ 2 * B + 1)) /
          (2 * Real.sqrt (2 * σ ^ 2 * B + 1)) *
          TauCeti.Real.erfc ((-(η - κ) / σ) / Real.sqrt (4 * σ ^ 2 * B + 2)) +
        (2⁻¹ * TauCeti.Real.erfc ((-(η + κ) / σ) / Real.sqrt 2) -
          2⁻¹ * TauCeti.Real.erfc ((-(η - κ) / σ) / Real.sqrt 2)) +
        Real.exp (-B * (η + κ) ^ 2 / (2 * σ ^ 2 * B + 1)) /
          (2 * Real.sqrt (2 * σ ^ 2 * B + 1)) *
          TauCeti.Real.erfc (((η + κ) / σ) / Real.sqrt (4 * σ ^ 2 * B + 2)) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-B * (max (|σ * u + η| - κ) 0) ^ 2)
  let h_ : ℝ := -(η - κ) / σ
  let hp : ℝ := -(η + κ) / σ
  have hle : hp ≤ h_ := by
    dsimp only [hp, h_]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  have hf_int : Integrable f (gaussianReal 0 1) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) (sq_nonneg _)
  have hsplit1 : (∫ u, f u ∂gaussianReal 0 1) =
      (∫ u in Set.Iic h_, f u ∂gaussianReal 0 1) +
        (∫ u in Set.Ioi h_, f u ∂gaussianReal 0 1) := by
    have h :=
      integral_add_compl (s := Set.Iic h_) (μ := gaussianReal 0 1) measurableSet_Iic hf_int
    rw [compl_Iic] at h
    exact h.symm
  have hsplit2 : (∫ u in Set.Iic h_, f u ∂gaussianReal 0 1) =
      (∫ u in Set.Iio hp, f u ∂gaussianReal 0 1) +
        (∫ u in Set.Icc hp h_, f u ∂gaussianReal 0 1) := by
    have hunion : Set.Iic h_ = Set.Iio hp ∪ Set.Icc hp h_ := by
      ext u
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
      constructor
      · intro hu
        rcases lt_or_ge u hp with hlt | hge
        · exact Or.inl hlt
        · exact Or.inr ⟨hge, hu⟩
      · rintro (hlt | ⟨_, hu⟩)
        · exact hlt.le.trans hle
        · exact hu
    have hdisj : Disjoint (Set.Iio hp) (Set.Icc hp h_) := by
      rw [Set.disjoint_iff]
      intro u ⟨h1, h2⟩
      exact (h1 : u < hp).not_ge h2.1
    rw [hunion]
    exact setIntegral_union hdisj measurableSet_Icc hf_int.integrableOn hf_int.integrableOn
  have hmid : (∫ u in Set.Icc hp h_, f u ∂gaussianReal 0 1) =
      2⁻¹ * TauCeti.Real.erfc (hp / Real.sqrt 2) -
        2⁻¹ * TauCeti.Real.erfc (h_ / Real.sqrt 2) := by
    have hcongr : ∫ u in Set.Icc hp h_, f u ∂gaussianReal 0 1 =
        ∫ _ in Set.Icc hp h_, (1 : ℝ) ∂gaussianReal 0 1 := by
      refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
      dsimp only [f]
      have hu1 : -(η + κ) ≤ σ * u := by linarith [(div_le_iff₀ hσ).mp hu.1]
      have hu2 : σ * u ≤ -(η - κ) := by linarith [(le_div_iff₀ hσ).mp hu.2]
      have habs : |σ * u + η| ≤ κ := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [max_eq_right (sub_nonpos.mpr habs)]
      simp
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one,
      TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hle
        Set.Ioo_subset_Icc_self le_rfl]
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
    have hcdf : ∀ x : ℝ,
        cdf (gaussianReal 0 1) x = 1 - 2⁻¹ * TauCeti.Real.erfc (x / Real.sqrt 2) := by
      intro x
      rw [TauCeti.Probability.cdf_gaussianReal_zero_one, TauCeti.Real.erfc_def]
      ring
    rw [hcdf h_, hcdf hp]
    ring
  have hright : ∫ u in Set.Ioi h_, f u ∂gaussianReal 0 1 =
      Real.exp (-B * (η - κ) ^ 2 / (2 * σ ^ 2 * B + 1)) /
          (2 * Real.sqrt (2 * σ ^ 2 * B + 1)) *
        TauCeti.Real.erfc ((-(η - κ) / σ) / Real.sqrt (4 * σ ^ 2 * B + 2)) := by
    have hcongr : ∫ u in Set.Ioi h_, f u ∂gaussianReal 0 1 =
        ∫ u in Set.Ioi h_, Real.exp (-B * (σ * u + (η - κ)) ^ 2) ∂gaussianReal 0 1 := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      dsimp only [f]
      have hu_gt : -(η - κ) < σ * u := by linarith [(div_lt_iff₀ hσ).mp hu]
      have hpos : 0 < σ * u + η := by linarith
      have hsub : 0 < |σ * u + η| - κ := by rw [abs_of_pos hpos]; linarith
      rw [max_eq_left hsub.le, abs_of_pos hpos]
      ring_nf
    rw [hcongr, ← integral_indicator measurableSet_Ioi,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hsmul :
        (∫ x : ℝ, gaussianPDFReal 0 1 x •
            (Set.Ioi h_).indicator (fun u ↦ Real.exp (-B * (σ * u + (η - κ)) ^ 2)) x) =
          ∫ u in Set.Ioi h_, Real.exp (-B * (σ * u + (η - κ)) ^ 2) * gaussianPDFReal 0 1 u := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1 with u
      by_cases hu : u ∈ Set.Ioi h_
      · simp only [Set.indicator_of_mem hu, smul_eq_mul, mul_comm]
      · simp only [Set.indicator_of_notMem hu, smul_zero]
    rw [hsmul]
    exact setIntegral_Ioi_exp_neg_mul_sq_mul_gaussianPDFReal hσ hB
  have hleft : ∫ u in Set.Iio hp, f u ∂gaussianReal 0 1 =
      Real.exp (-B * (η + κ) ^ 2 / (2 * σ ^ 2 * B + 1)) /
          (2 * Real.sqrt (2 * σ ^ 2 * B + 1)) *
        TauCeti.Real.erfc (((η + κ) / σ) / Real.sqrt (4 * σ ^ 2 * B + 2)) := by
    have hsym : (gaussianReal (0 : ℝ) 1).map (fun u : ℝ ↦ -u) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    have hsym' : (gaussianReal (0 : ℝ) 1).map (MeasurableEquiv.neg ℝ) = gaussianReal 0 1 := hsym
    have hneg_int : ∫ u in Set.Iio hp, f u ∂gaussianReal 0 1 =
        ∫ u in Set.Ioi (-hp), f (-u) ∂gaussianReal 0 1 := by
      conv_lhs => rw [← hsym']
      have hmap_eq :=
        setIntegral_map_equiv (μ := gaussianReal (0 : ℝ) 1) (MeasurableEquiv.neg ℝ) f (Set.Iio hp)
      have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Iio hp = Set.Ioi (-hp) := by
        ext u; simp
      rw [hmap_eq, hpre]
      rfl
    have hbound_eq : -hp = -(-(η + κ)) / σ := by dsimp only [hp]; ring
    have hcongr : ∫ u in Set.Ioi (-hp), f (-u) ∂gaussianReal 0 1 =
        ∫ u in Set.Ioi (-(-(η + κ)) / σ),
          Real.exp (-B * (σ * u + -(η + κ)) ^ 2) ∂gaussianReal 0 1 := by
      rw [hbound_eq]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      dsimp only [f]
      have hneg_lt : (η + κ) / σ < u := by simpa [neg_neg] using hu
      have hu_lt : η + κ < σ * u := by linarith [(div_lt_iff₀ hσ).mp hneg_lt]
      have hneg_pos : σ * (-u) + η < 0 := by linarith
      have hsub : 0 < |σ * (-u) + η| - κ := by rw [abs_of_neg hneg_pos]; linarith
      rw [max_eq_left hsub.le, abs_of_neg hneg_pos]
      ring_nf
    rw [hneg_int, hcongr, ← integral_indicator measurableSet_Ioi,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hsmul :
        (∫ x : ℝ, gaussianPDFReal 0 1 x •
            (Set.Ioi (-(-(η + κ)) / σ)).indicator
              (fun u ↦ Real.exp (-B * (σ * u + -(η + κ)) ^ 2)) x) =
          ∫ u in Set.Ioi (-(-(η + κ)) / σ),
            Real.exp (-B * (σ * u + -(η + κ)) ^ 2) * gaussianPDFReal 0 1 u := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1 with u
      by_cases hu : u ∈ Set.Ioi (-(-(η + κ)) / σ)
      · simp only [Set.indicator_of_mem hu, smul_eq_mul, mul_comm]
      · simp only [Set.indicator_of_notMem hu, smul_zero]
    rw [hsmul, setIntegral_Ioi_exp_neg_mul_sq_mul_gaussianPDFReal hσ hB]
    have hsq : (-(η + κ)) ^ 2 = (η + κ) ^ 2 := by ring
    have hnum : -(-(η + κ)) / σ = (η + κ) / σ := by ring
    rw [hsq, hnum]
  rw [hsplit1, hsplit2, hmid, hright, hleft]
  ring

end InnerExpectationsAndCurves

end ProbabilityTheory
