/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.LiftedRandomDuality
public import PaperLib.Probability.RandomMatrix.SymmetricBinaryPerceptron

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Reduced Lifted Random Duality for the Symmetric Binary Perceptron

Definitions and structural properties for the reduced lifted random dual formulation of the
symmetric binary perceptron (SBP):

1. **Single-coordinate binary and spherical lifted dual terms**:
   `ProbabilityTheory.sbpBinarySingle` and `ProbabilityTheory.sbpSphericalSingle`, with
   nonnegativity, negation invariance, continuity, Borel measurability, and vanishing-increment
   evaluation.
2. **Reduced SBP lifted random dual and interior stationarity**:
   `ProbabilityTheory.sbpReducedRandomDual`, nonpositivity of nested Gaussian cumulants for
   nonpositive functionals (`ProbabilityTheory.nestedExpMoment_le_one_of_nonpos` and
   `ProbabilityTheory.nestedGaussianCumulant_nonpos_of_nonpos`), monotonicity of
   `ProbabilityTheory.sbpReducedRandomDual` in the constraint density `α`
   (`ProbabilityTheory.sbpReducedRandomDual_monotone_alpha`), vanishing-increment reduction
   (`ProbabilityTheory.sbpReducedRandomDual_eq_of_liftedIncrement_eq_zero`), and interior
   coordinate plus variational-parameter stationarity
   (`ProbabilityTheory.IsSbpReducedDualStationary`).
3. **SBP algorithmic threshold conjecture**:
   `ProbabilityTheory.IsSbpReducedDualZeroCrossing` and
   `ProbabilityTheory.SbpAlgorithmicThresholdConjecture`, together with the
   statistical-computational gap consequence
   `ProbabilityTheory.sbpStatCompGap_eq_formula_sub_of_conjecture`.

## Main declarations

* `ProbabilityTheory.sbpBinarySingle`, `ProbabilityTheory.sbpBinarySingle_def`,
  `ProbabilityTheory.sbpBinarySingle_apply`, `ProbabilityTheory.sbpBinarySingle_nonneg`,
  `ProbabilityTheory.sbpBinarySingle_neg`, `ProbabilityTheory.continuous_sbpBinarySingle`,
  `ProbabilityTheory.measurable_sbpBinarySingle`,
  `ProbabilityTheory.sbpBinarySingle_eq_zero_of_liftedIncrement_eq_zero`.
* `ProbabilityTheory.sbpSphericalSingle`, `ProbabilityTheory.sbpSphericalSingle_def`,
  `ProbabilityTheory.sbpSphericalSingle_apply`, `ProbabilityTheory.sbpSphericalSingle_nonneg`,
  `ProbabilityTheory.sbpSphericalSingle_neg`, `ProbabilityTheory.continuous_sbpSphericalSingle`,
  `ProbabilityTheory.measurable_sbpSphericalSingle`,
  `ProbabilityTheory.sbpSphericalSingle_eq_zero_of_liftedIncrement_eq_zero`.
* `ProbabilityTheory.sbpReducedRandomDual`, `ProbabilityTheory.sbpReducedRandomDual_def`,
  `ProbabilityTheory.sbpReducedRandomDual_apply`,
  `ProbabilityTheory.sbpReducedRandomDual_eq_of_liftedIncrement_eq_zero`,
  `ProbabilityTheory.nestedExpMoment_le_one_of_nonpos`,
  `ProbabilityTheory.nestedGaussianCumulant_nonpos_of_nonpos`,
  `ProbabilityTheory.sbpReducedRandomDual_monotone_alpha`,
  `ProbabilityTheory.IsSbpReducedDualStationary`,
  `ProbabilityTheory.isSbpReducedDualStationary_def`,
  `ProbabilityTheory.isSbpReducedDualStationary_iff`.
* `ProbabilityTheory.IsSbpReducedDualZeroCrossing`,
  `ProbabilityTheory.isSbpReducedDualZeroCrossing_def`,
  `ProbabilityTheory.isSbpReducedDualZeroCrossing_iff`,
  `ProbabilityTheory.SbpAlgorithmicThresholdConjecture`,
  `ProbabilityTheory.sbpAlgorithmicThresholdConjecture_def`,
  `ProbabilityTheory.sbpAlgorithmicThresholdConjecture_iff`,
  `ProbabilityTheory.sbpStatCompGap_eq_formula_sub_of_conjecture`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib.ProbabilityTheory
open scoped BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Single-Coordinate Binary and Spherical Lifted Dual Terms -/

section SingleCoordinateTerms

/-- Single-coordinate binary lifted dual term `|∑ j, liftedIncrement (k + 2) q j * h j|`. -/
def sbpBinarySingle (k : ℕ) (q : Fin (k + 4) → ℝ) (h : Fin (k + 2) → ℝ) : ℝ :=
  |∑ j : Fin (k + 2), liftedIncrement (k + 2) q j * h j|

/-- Definitional equality for `ProbabilityTheory.sbpBinarySingle`. -/
theorem sbpBinarySingle_def (k : ℕ) (q : Fin (k + 4) → ℝ) :
    sbpBinarySingle k q =
      fun h : Fin (k + 2) → ℝ ↦ |∑ j : Fin (k + 2), liftedIncrement (k + 2) q j * h j| := by
  rfl

@[simp]
theorem sbpBinarySingle_apply (k : ℕ) (q : Fin (k + 4) → ℝ) (h : Fin (k + 2) → ℝ) :
    sbpBinarySingle k q h = |∑ j : Fin (k + 2), liftedIncrement (k + 2) q j * h j| := by
  rfl

/-- `sbpBinarySingle k q h` is always nonnegative. -/
theorem sbpBinarySingle_nonneg (k : ℕ) (q : Fin (k + 4) → ℝ) (h : Fin (k + 2) → ℝ) :
    0 ≤ sbpBinarySingle k q h :=
  abs_nonneg _

/-- `sbpBinarySingle k q` is even under negation `h ↦ -h`. -/
theorem sbpBinarySingle_neg (k : ℕ) (q : Fin (k + 4) → ℝ) (h : Fin (k + 2) → ℝ) :
    sbpBinarySingle k q (-h) = sbpBinarySingle k q h := by
  simp only [sbpBinarySingle_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, abs_neg]

/-- `sbpBinarySingle k q` is continuous on `Fin (k + 2) → ℝ`. -/
theorem continuous_sbpBinarySingle (k : ℕ) (q : Fin (k + 4) → ℝ) :
    Continuous (sbpBinarySingle k q) := by
  rw [sbpBinarySingle_def]
  fun_prop

/-- `sbpBinarySingle k q` is Borel measurable on `Fin (k + 2) → ℝ`. -/
theorem measurable_sbpBinarySingle (k : ℕ) (q : Fin (k + 4) → ℝ) :
    Measurable (sbpBinarySingle k q) :=
  (continuous_sbpBinarySingle k q).measurable

/-- If all lifted increments of `q` vanish, then `sbpBinarySingle k q h = 0`. -/
theorem sbpBinarySingle_eq_zero_of_liftedIncrement_eq_zero {k : ℕ} {q : Fin (k + 4) → ℝ}
    (hq : ∀ j : Fin (k + 2), liftedIncrement (k + 2) q j = 0) (h : Fin (k + 2) → ℝ) :
    sbpBinarySingle k q h = 0 := by
  simp only [sbpBinarySingle_apply, hq, zero_mul, Finset.sum_const_zero, abs_zero]

/-- Single-coordinate spherical lifted dual term
`(max (|∑ j, liftedIncrement (k + 2) p j * u j| - κ) 0) ^ 2 / (4 * γsq)`. -/
def sbpSphericalSingle (k : ℕ) (p : Fin (k + 4) → ℝ) (κ γsq : ℝ)
    (u : Fin (k + 2) → ℝ) : ℝ :=
  (max (|∑ j : Fin (k + 2), liftedIncrement (k + 2) p j * u j| - κ) 0) ^ 2 / (4 * γsq)

/-- Definitional equality for `ProbabilityTheory.sbpSphericalSingle`. -/
theorem sbpSphericalSingle_def (k : ℕ) (p : Fin (k + 4) → ℝ) (κ γsq : ℝ) :
    sbpSphericalSingle k p κ γsq = fun u : Fin (k + 2) → ℝ ↦
      (max (|∑ j : Fin (k + 2), liftedIncrement (k + 2) p j * u j| - κ) 0) ^ 2 /
        (4 * γsq) := by
  rfl

@[simp]
theorem sbpSphericalSingle_apply (k : ℕ) (p : Fin (k + 4) → ℝ) (κ γsq : ℝ)
    (u : Fin (k + 2) → ℝ) :
    sbpSphericalSingle k p κ γsq u =
      (max (|∑ j : Fin (k + 2), liftedIncrement (k + 2) p j * u j| - κ) 0) ^ 2 /
        (4 * γsq) := by
  rfl

/-- `sbpSphericalSingle k p κ γsq u` is nonnegative whenever `0 ≤ γsq`. -/
theorem sbpSphericalSingle_nonneg {k : ℕ} {p : Fin (k + 4) → ℝ} {κ γsq : ℝ}
    (hγ : 0 ≤ γsq) (u : Fin (k + 2) → ℝ) :
    0 ≤ sbpSphericalSingle k p κ γsq u :=
  div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hγ)

/-- `sbpSphericalSingle k p κ γsq` is even under negation `u ↦ -u`. -/
theorem sbpSphericalSingle_neg (k : ℕ) (p : Fin (k + 4) → ℝ) (κ γsq : ℝ)
    (u : Fin (k + 2) → ℝ) :
    sbpSphericalSingle k p κ γsq (-u) = sbpSphericalSingle k p κ γsq u := by
  simp only [sbpSphericalSingle_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, abs_neg]

/-- `sbpSphericalSingle k p κ γsq` is continuous on `Fin (k + 2) → ℝ`. -/
theorem continuous_sbpSphericalSingle (k : ℕ) (p : Fin (k + 4) → ℝ) (κ γsq : ℝ) :
    Continuous (sbpSphericalSingle k p κ γsq) := by
  rw [sbpSphericalSingle_def]
  fun_prop

/-- `sbpSphericalSingle k p κ γsq` is Borel measurable on `Fin (k + 2) → ℝ`. -/
theorem measurable_sbpSphericalSingle (k : ℕ) (p : Fin (k + 4) → ℝ) (κ γsq : ℝ) :
    Measurable (sbpSphericalSingle k p κ γsq) :=
  (continuous_sbpSphericalSingle k p κ γsq).measurable

/-- If all lifted increments of `p` vanish and `0 ≤ κ`, then
`sbpSphericalSingle k p κ γsq u = 0`. -/
theorem sbpSphericalSingle_eq_zero_of_liftedIncrement_eq_zero {k : ℕ} {p : Fin (k + 4) → ℝ}
    {κ γsq : ℝ} (hp : ∀ j : Fin (k + 2), liftedIncrement (k + 2) p j = 0) (hκ : 0 ≤ κ)
    (u : Fin (k + 2) → ℝ) :
    sbpSphericalSingle k p κ γsq u = 0 := by
  simp only [sbpSphericalSingle_apply, hp, zero_mul, Finset.sum_const_zero, abs_zero, zero_sub,
    max_eq_right (neg_nonpos.mpr hκ)]
  rw [zero_pow (by norm_num), zero_div]

end SingleCoordinateTerms

/-! ### 2. Reduced SBP Lifted Random Dual, Monotonicity, and Stationarity -/

section ReducedRandomDual

/-- Reduced SBP lifted random dual functional at depth `k` (`r = k + 2`). -/
def sbpReducedRandomDual (k : ℕ) (α κ : ℝ) (p q c : Fin (k + 4) → ℝ) (γsq : ℝ) : ℝ :=
  liftedQuadTerm (k + 2) p q c
    - nestedGaussianCumulant (gaussianReal 0 1) k
        (fun j : Fin (k + 1) ↦ c ⟨j.val + 2, by omega⟩) (sbpBinarySingle k q)
    + γsq
    - α * nestedGaussianCumulant (gaussianReal 0 1) k
        (fun j : Fin (k + 1) ↦ c ⟨j.val + 2, by omega⟩)
        (fun u ↦ -sbpSphericalSingle k p κ γsq u)

/-- Definitional equality for `ProbabilityTheory.sbpReducedRandomDual`. -/
theorem sbpReducedRandomDual_def (k : ℕ) (α κ : ℝ) (p q c : Fin (k + 4) → ℝ) :
    sbpReducedRandomDual k α κ p q c = fun γsq ↦
      liftedQuadTerm (k + 2) p q c
        - nestedGaussianCumulant (gaussianReal 0 1) k
            (fun j : Fin (k + 1) ↦ c ⟨j.val + 2, by omega⟩) (sbpBinarySingle k q)
        + γsq
        - α * nestedGaussianCumulant (gaussianReal 0 1) k
            (fun j : Fin (k + 1) ↦ c ⟨j.val + 2, by omega⟩)
            (fun u ↦ -sbpSphericalSingle k p κ γsq u) := by
  rfl

@[simp]
theorem sbpReducedRandomDual_apply (k : ℕ) (α κ : ℝ) (p q c : Fin (k + 4) → ℝ) (γsq : ℝ) :
    sbpReducedRandomDual k α κ p q c γsq =
      liftedQuadTerm (k + 2) p q c
        - nestedGaussianCumulant (gaussianReal 0 1) k
            (fun j : Fin (k + 1) ↦ c ⟨j.val + 2, by omega⟩) (sbpBinarySingle k q)
        + γsq
        - α * nestedGaussianCumulant (gaussianReal 0 1) k
            (fun j : Fin (k + 1) ↦ c ⟨j.val + 2, by omega⟩)
            (fun u ↦ -sbpSphericalSingle k p κ γsq u) := by
  rfl

private theorem integral_le_one_of_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : ∀ ω, f ω ≤ 1) :
    ∫ ω, f ω ∂μ ≤ 1 := by
  by_cases hint : Integrable f μ
  · calc ∫ ω, f ω ∂μ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono hint (integrable_const 1) hf
      _ = 1 := by simp
  · rw [integral_undef hint]
    norm_num

/-- Under a probability measure and positive weights, the nested exponential moment of any
nonpositive functional is at most `1`. -/
theorem nestedExpMoment_le_one_of_nonpos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} {c : Fin (k + 1) → ℝ} (hc : ∀ i, 0 < c i)
    {F : (Fin (k + 1) → Ω) → ℝ} (hF : ∀ v, F v ≤ 0) :
    nestedExpMoment μ k c F ≤ 1 := by
  induction k with
  | zero =>
      simp only [nestedExpMoment_zero]
      refine integral_le_one_of_le_one μ fun ω ↦ Real.exp_le_one_iff.mpr ?_
      exact mul_nonpos_of_nonneg_of_nonpos (hc 0).le (hF _)
  | succ k ih =>
      simp only [nestedExpMoment_succ]
      refine integral_le_one_of_le_one μ fun ω ↦ ?_
      have hsub_nonneg : 0 ≤ nestedExpMoment μ k (fun i ↦ c i.castSucc)
          (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω)) :=
        nestedExpMoment_nonneg μ k _ _
      have hsub_le_one : nestedExpMoment μ k (fun i ↦ c i.castSucc)
          (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω)) ≤ 1 :=
        ih (fun i ↦ hc i.castSucc) (fun v ↦ hF _)
      have hpow_nonneg : 0 ≤ c (Fin.last (k + 1)) / c (Fin.last k).castSucc :=
        div_nonneg (hc _).le (hc _).le
      exact Real.rpow_le_one hsub_nonneg hsub_le_one hpow_nonneg

/-- Under a probability measure and positive weights, `nestedGaussianCumulant` of any nonpositive
functional is nonpositive. -/
theorem nestedGaussianCumulant_nonpos_of_nonpos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} {c : Fin (k + 1) → ℝ} (hc : ∀ i, 0 < c i)
    {F : (Fin (k + 2) → Ω) → ℝ} (hF : ∀ v, F v ≤ 0) :
    nestedGaussianCumulant μ k c F ≤ 0 := by
  rw [nestedGaussianCumulant_apply]
  have hint_nonpos : ∫ ω, Real.log (nestedExpMoment μ k c
      (fun v ↦ F (Fin.snoc (α := fun _ ↦ Ω) v ω))) ∂μ ≤ 0 := by
    refine integral_nonpos_of_ae (ae_of_all _ fun ω ↦ Real.log_nonpos ?_ ?_)
    · exact nestedExpMoment_nonneg μ k _ _
    · exact nestedExpMoment_le_one_of_nonpos μ hc (fun v ↦ hF _)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hc (Fin.last k)).le) hint_nonpos

/-- For `0 < γsq` and positive interior weights `c_j > 0`,
`α ↦ sbpReducedRandomDual k α κ p q c γsq` is monotone nondecreasing in `α`. -/
theorem sbpReducedRandomDual_monotone_alpha {k : ℕ} {κ : ℝ} {p q c : Fin (k + 4) → ℝ}
    {γsq : ℝ} (hγ : 0 < γsq) (hc : ∀ j : Fin (k + 1), 0 < c ⟨j.val + 2, by omega⟩) :
    Monotone (fun α ↦ sbpReducedRandomDual k α κ p q c γsq) := by
  intro α₁ α₂ hα
  have hcum : nestedGaussianCumulant (gaussianReal 0 1) k
      (fun j : Fin (k + 1) ↦ c ⟨j.val + 2, by omega⟩)
      (fun u ↦ -sbpSphericalSingle k p κ γsq u) ≤ 0 :=
    nestedGaussianCumulant_nonpos_of_nonpos (gaussianReal 0 1) hc fun u ↦
      neg_nonpos.mpr (sbpSphericalSingle_nonneg hγ.le u)
  simp only [sbpReducedRandomDual_apply]
  have hmul : α₂ * nestedGaussianCumulant (gaussianReal 0 1) k
      (fun j : Fin (k + 1) ↦ c ⟨j.val + 2, by omega⟩)
      (fun u ↦ -sbpSphericalSingle k p κ γsq u) ≤
      α₁ * nestedGaussianCumulant (gaussianReal 0 1) k
        (fun j : Fin (k + 1) ↦ c ⟨j.val + 2, by omega⟩)
        (fun u ↦ -sbpSphericalSingle k p κ γsq u) :=
    mul_le_mul_of_nonpos_right hα hcum
  linarith

/-- Interior and variational-parameter stationarity of `sbpReducedRandomDual`: all partial
derivatives with respect to `p_j, q_j, c_j` (`j = 2, ..., k + 2`) and `γsq` exist and equal `0`. -/
def IsSbpReducedDualStationary (k : ℕ) (α κ : ℝ) (p q c : Fin (k + 4) → ℝ) (γsq : ℝ) : Prop :=
  (∀ j : Fin (k + 1),
    let idx : Fin (k + 4) := ⟨j.val + 2, by omega⟩
    HasDerivAt (fun t : ℝ ↦ sbpReducedRandomDual k α κ (Function.update p idx t) q c γsq)
      0 (p idx) ∧
    HasDerivAt (fun t : ℝ ↦ sbpReducedRandomDual k α κ p (Function.update q idx t) c γsq)
      0 (q idx) ∧
    HasDerivAt (fun t : ℝ ↦ sbpReducedRandomDual k α κ p q (Function.update c idx t) γsq)
      0 (c idx)) ∧
  HasDerivAt (fun t : ℝ ↦ sbpReducedRandomDual k α κ p q c t) 0 γsq

/-- Definitional equality for `ProbabilityTheory.IsSbpReducedDualStationary`. -/
theorem isSbpReducedDualStationary_def (k : ℕ) (α κ : ℝ) (p q c : Fin (k + 4) → ℝ) (γsq : ℝ) :
    IsSbpReducedDualStationary k α κ p q c γsq =
      ((∀ j : Fin (k + 1),
        let idx : Fin (k + 4) := ⟨j.val + 2, by omega⟩
        HasDerivAt (fun t : ℝ ↦ sbpReducedRandomDual k α κ (Function.update p idx t) q c γsq)
          0 (p idx) ∧
        HasDerivAt (fun t : ℝ ↦ sbpReducedRandomDual k α κ p (Function.update q idx t) c γsq)
          0 (q idx) ∧
        HasDerivAt (fun t : ℝ ↦ sbpReducedRandomDual k α κ p q (Function.update c idx t) γsq)
          0 (c idx)) ∧
      HasDerivAt (fun t : ℝ ↦ sbpReducedRandomDual k α κ p q c t) 0 γsq) := by
  rfl

@[simp]
theorem isSbpReducedDualStationary_iff {k : ℕ} {α κ : ℝ} {p q c : Fin (k + 4) → ℝ}
    {γsq : ℝ} :
    IsSbpReducedDualStationary k α κ p q c γsq ↔
      (∀ j : Fin (k + 1),
        let idx : Fin (k + 4) := ⟨j.val + 2, by omega⟩
        HasDerivAt (fun t : ℝ ↦ sbpReducedRandomDual k α κ (Function.update p idx t) q c γsq)
          0 (p idx) ∧
        HasDerivAt (fun t : ℝ ↦ sbpReducedRandomDual k α κ p (Function.update q idx t) c γsq)
          0 (q idx) ∧
        HasDerivAt (fun t : ℝ ↦ sbpReducedRandomDual k α κ p q (Function.update c idx t) γsq)
          0 (c idx)) ∧
      HasDerivAt (fun t : ℝ ↦ sbpReducedRandomDual k α κ p q c t) 0 γsq := by
  rfl

end ReducedRandomDual

/-! ### 3. SBP Algorithmic Threshold Conjecture -/

section AlgorithmicThresholdConjecture

/-- Stationarized zero-crossing condition for `sbpReducedRandomDual` at lifting level
`r = k + 2` and density `α`: there exists a sequence of valid overlap/weight/variance tuples
eventually satisfying `IsSbpReducedDualStationary` with boundary limits `p₁, q₁, c₁ → 1` and
`sbpReducedRandomDual → 0` (subsuming exact stationary points at `p₁ = q₁ = c₁ = 1`). -/
def IsSbpReducedDualZeroCrossing (k : ℕ) (α κ : ℝ) : Prop :=
  ∃ (p q c : ℕ → Fin (k + 4) → ℝ) (γsq : ℕ → ℝ),
    (∀ᶠ i in atTop,
      IsLiftedOverlapSeq (k + 2) (p i) ∧
      IsLiftedOverlapSeq (k + 2) (q i) ∧
      IsLiftedWeightSeq (k + 2) (c i) ∧
      0 < γsq i ∧
      IsSbpReducedDualStationary k α κ (p i) (q i) (c i) (γsq i)) ∧
    Tendsto (fun i ↦ p i ⟨1, by omega⟩) atTop (𝓝 1) ∧
    Tendsto (fun i ↦ q i ⟨1, by omega⟩) atTop (𝓝 1) ∧
    Tendsto (fun i ↦ c i ⟨1, by omega⟩) atTop (𝓝 1) ∧
    Tendsto (fun i ↦ sbpReducedRandomDual k α κ (p i) (q i) (c i) (γsq i)) atTop (𝓝 0)

/-- Definitional equality for `ProbabilityTheory.IsSbpReducedDualZeroCrossing`. -/
theorem isSbpReducedDualZeroCrossing_def (k : ℕ) (α κ : ℝ) :
    IsSbpReducedDualZeroCrossing k α κ =
      (∃ (p q c : ℕ → Fin (k + 4) → ℝ) (γsq : ℕ → ℝ),
        (∀ᶠ i in atTop,
          IsLiftedOverlapSeq (k + 2) (p i) ∧
          IsLiftedOverlapSeq (k + 2) (q i) ∧
          IsLiftedWeightSeq (k + 2) (c i) ∧
          0 < γsq i ∧
          IsSbpReducedDualStationary k α κ (p i) (q i) (c i) (γsq i)) ∧
        Tendsto (fun i ↦ p i ⟨1, by omega⟩) atTop (𝓝 1) ∧
        Tendsto (fun i ↦ q i ⟨1, by omega⟩) atTop (𝓝 1) ∧
        Tendsto (fun i ↦ c i ⟨1, by omega⟩) atTop (𝓝 1) ∧
        Tendsto (fun i ↦ sbpReducedRandomDual k α κ (p i) (q i) (c i) (γsq i))
          atTop (𝓝 0)) := by
  rfl

@[simp]
theorem isSbpReducedDualZeroCrossing_iff {k : ℕ} {α κ : ℝ} :
    IsSbpReducedDualZeroCrossing k α κ ↔
      ∃ (p q c : ℕ → Fin (k + 4) → ℝ) (γsq : ℕ → ℝ),
        (∀ᶠ i in atTop,
          IsLiftedOverlapSeq (k + 2) (p i) ∧
          IsLiftedOverlapSeq (k + 2) (q i) ∧
          IsLiftedWeightSeq (k + 2) (c i) ∧
          0 < γsq i ∧
          IsSbpReducedDualStationary k α κ (p i) (q i) (c i) (γsq i)) ∧
        Tendsto (fun i ↦ p i ⟨1, by omega⟩) atTop (𝓝 1) ∧
        Tendsto (fun i ↦ q i ⟨1, by omega⟩) atTop (𝓝 1) ∧
        Tendsto (fun i ↦ c i ⟨1, by omega⟩) atTop (𝓝 1) ∧
        Tendsto (fun i ↦ sbpReducedRandomDual k α κ (p i) (q i) (c i) (γsq i))
          atTop (𝓝 0) := by
  rfl

/-- Canonical open conjecture for the SBP algorithmic threshold and statistical-computational gap:
for every margin `κ > 0`, statistical capacity equals `sbpCapacityFormula κ`, and there exists a
nonincreasing sequence `αr` of level-`(k + 2)` reduced dual zero-crossings bounding
`sbpLowerAlgoThreshold κ` from above and converging to `sbpLowerAlgoThreshold κ`. -/
def SbpAlgorithmicThresholdConjecture : Prop :=
  ∀ κ : ℝ, 0 < κ →
    sbpStorageCapacity κ = sbpCapacityFormula κ ∧
    ∃ αr : ℕ → ℝ,
      (∀ k : ℕ, IsSbpReducedDualZeroCrossing k (αr k) κ) ∧
      Antitone αr ∧
      (∀ k : ℕ, sbpLowerAlgoThreshold κ ≤ αr k) ∧
      Tendsto αr atTop (𝓝 (sbpLowerAlgoThreshold κ))

/-- Definitional equality for `ProbabilityTheory.SbpAlgorithmicThresholdConjecture`. -/
theorem sbpAlgorithmicThresholdConjecture_def :
    SbpAlgorithmicThresholdConjecture =
      (∀ κ : ℝ, 0 < κ →
        sbpStorageCapacity κ = sbpCapacityFormula κ ∧
        ∃ αr : ℕ → ℝ,
          (∀ k : ℕ, IsSbpReducedDualZeroCrossing k (αr k) κ) ∧
          Antitone αr ∧
          (∀ k : ℕ, sbpLowerAlgoThreshold κ ≤ αr k) ∧
          Tendsto αr atTop (𝓝 (sbpLowerAlgoThreshold κ))) := by
  rfl

@[simp]
theorem sbpAlgorithmicThresholdConjecture_iff :
    SbpAlgorithmicThresholdConjecture ↔
      ∀ κ : ℝ, 0 < κ →
        sbpStorageCapacity κ = sbpCapacityFormula κ ∧
        ∃ αr : ℕ → ℝ,
          (∀ k : ℕ, IsSbpReducedDualZeroCrossing k (αr k) κ) ∧
          Antitone αr ∧
          (∀ k : ℕ, sbpLowerAlgoThreshold κ ≤ αr k) ∧
          Tendsto αr atTop (𝓝 (sbpLowerAlgoThreshold κ)) := by
  rfl

/-- Under `SbpAlgorithmicThresholdConjecture`, the statistical-computational gap equals the limit
of `sbpCapacityFormula κ - αr k` along the zero-crossing threshold sequence `αr`. -/
theorem sbpStatCompGap_eq_formula_sub_of_conjecture (h : SbpAlgorithmicThresholdConjecture)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ αr : ℕ → ℝ,
      (∀ k : ℕ, IsSbpReducedDualZeroCrossing k (αr k) κ) ∧
      Antitone αr ∧
      (∀ k : ℕ, sbpLowerAlgoThreshold κ ≤ αr k) ∧
      Tendsto (fun k : ℕ ↦ sbpCapacityFormula κ - αr k) atTop (𝓝 (sbpStatCompGap κ)) := by
  obtain ⟨hcap, αr, hzc, hanti, hle, htend⟩ := h κ hκ
  refine ⟨αr, hzc, hanti, hle, ?_⟩
  rw [sbpStatCompGap_def, hcap]
  exact tendsto_const_nhds.sub htend

end AlgorithmicThresholdConjecture

/-! ### 4. Non-Degenerate Concrete Witnesses -/

section ConcreteWitnesses

/-- Concrete level-`2` (`k = 0`) witness evaluating `sbpBinarySingle` and `sbpSphericalSingle`
at nontrivial overlap vector `![1, 1, 1 / 2, 0]`, `κ = 1`, and `γsq = 1 / 2`. -/
theorem sbpBinarySingle_and_sphericalSingle_two_witness :
    let p : Fin 4 → ℝ := ![1, 1, 1 / 2, 0]
    let h : Fin 2 → ℝ := ![Real.sqrt 2, Real.sqrt 2]
    let u : Fin 2 → ℝ := ![Real.sqrt 2, -Real.sqrt 2]
    IsLiftedOverlapSeq 2 p ∧
    sbpBinarySingle 0 p h = 2 ∧
    sbpSphericalSingle 0 p 1 (1 / 2) h = 1 / 2 ∧
    sbpBinarySingle 0 p u = 0 ∧
    sbpSphericalSingle 0 p 1 (1 / 2) u = 0 := by
  intro p h u
  have hanti : Antitone p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [p]
  have hinc0 : liftedIncrement 2 p 0 = Real.sqrt (1 / 2) := by
    rw [liftedIncrement_apply]; norm_num [p]
  have hinc1 : liftedIncrement 2 p 1 = Real.sqrt (1 / 2) := by
    rw [liftedIncrement_apply]; norm_num [p]
  have hprod : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsum : ∑ j : Fin 2, liftedIncrement 2 p j * h j = 2 := by
    rw [Fin.sum_univ_two, hinc0, hinc1]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h]
    rw [hprod]
    norm_num
  have hsum_u : ∑ j : Fin 2, liftedIncrement 2 p j * u j = 0 := by
    rw [Fin.sum_univ_two, hinc0, hinc1]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, u,
      mul_neg, hprod, add_neg_cancel]
  refine ⟨isLiftedOverlapSeq_iff.mpr ⟨rfl, rfl, hanti⟩, ?_, ?_, ?_, ?_⟩
  · rw [sbpBinarySingle_apply, hsum]; norm_num
  · rw [sbpSphericalSingle_apply, hsum]; norm_num
  · rw [sbpBinarySingle_apply, hsum_u]; norm_num
  · rw [sbpSphericalSingle_apply, hsum_u]; norm_num

/-- Concrete level-`2` (`k = 0`) witness evaluating `sbpReducedRandomDual` when all increments
vanish (`p₀ = ![1, 0, 0, 0]`), alongside nontrivial monotonicity of `sbpReducedRandomDual` in `α`
at `p₁ = ![1, 1, 1 / 2, 0]`, `c = ![1, 1, 1 / 2, 0]`, and `γsq = 1 / 2`. -/
theorem sbpReducedRandomDual_zero_increments_and_monotone_witness :
    let p₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
    let p₁ : Fin 4 → ℝ := ![1, 1, 1 / 2, 0]
    let c : Fin 4 → ℝ := ![1, 1, 1 / 2, 0]
    IsLiftedOverlapSeq 2 p₀ ∧
    IsLiftedWeightSeq 2 c ∧
    (∀ α γsq : ℝ, sbpReducedRandomDual 0 α 1 p₀ p₀ c γsq = γsq) ∧
    liftedQuadTerm 2 p₁ p₁ c = 3 / 16 ∧
    Monotone (fun α ↦ sbpReducedRandomDual 0 α 1 p₁ p₁ c (1 / 2)) := by
  intro p₀ p₁ c
  have hanti₀ : Antitone p₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [p₀]
  have hc_seq : IsLiftedWeightSeq 2 c := by
    rw [isLiftedWeightSeq_iff]
    refine ⟨rfl, rfl, fun k hk0 hk2 ↦ ?_⟩
    fin_cases k <;> simp at hk0 hk2 <;> norm_num [c]
  have hquad₀ : liftedQuadTerm 2 p₀ p₀ c = 0 := by
    rw [liftedQuadTerm_apply, Fin.sum_univ_two]; norm_num [p₀, c]
  have hinc₀ : ∀ j : Fin 2, liftedIncrement 2 p₀ j = 0 := fun j ↦ by
    fin_cases j <;> simp [liftedIncrement_apply, p₀]
  have hc_pos : ∀ j : Fin 1, 0 < c ⟨j.val + 2, by omega⟩ := fun j ↦ by
    fin_cases j; norm_num [c]
  have hc_ne : ∀ j : Fin 1, c ⟨j.val + 2, by omega⟩ ≠ 0 := fun j ↦ (hc_pos j).ne'
  have hdual₀ : ∀ α γsq : ℝ, sbpReducedRandomDual 0 α 1 p₀ p₀ c γsq = γsq := by
    intro α γsq
    have hbin : sbpBinarySingle 0 p₀ = fun _ ↦ 0 := by
      funext h; simp only [sbpBinarySingle_apply, hinc₀, zero_mul, Finset.sum_const_zero, abs_zero]
    have hsph : (fun u ↦ -sbpSphericalSingle 0 p₀ 1 γsq u) = fun _ ↦ 0 := by
      funext u
      simp only [sbpSphericalSingle_apply, hinc₀, zero_mul, Finset.sum_const_zero, abs_zero]
      norm_num
    rw [sbpReducedRandomDual_apply, hquad₀, hbin, hsph,
      nestedGaussianCumulant_const (gaussianReal 0 1) 0 hc_ne 0]
    ring
  have hquad₁ : liftedQuadTerm 2 p₁ p₁ c = 3 / 16 := by
    rw [liftedQuadTerm_apply, Fin.sum_univ_two]; norm_num [p₁, c]
  exact ⟨isLiftedOverlapSeq_iff.mpr ⟨rfl, rfl, hanti₀⟩, hc_seq, hdual₀, hquad₁,
    sbpReducedRandomDual_monotone_alpha (by norm_num) hc_pos⟩

end ConcreteWitnesses

end ProbabilityTheory
