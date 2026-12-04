module

public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Bai–Yin Three-Way Truncation and Trace-Moment Operator-Norm Control

For standardized fourth-moment arrays satisfying uniform fourth-moment integrability
(`HasUniformFourthMomentIntegrability`), splitting entries at `n_k ^ (1 / 3)` and `δ_k √(n_k)`
yields an entrywise measurable truncated, recentered, and variance-rescaled array `W_k` whose
entries are mutually independent, mean zero, unit variance, uniformly fourth-moment bounded, and
pointwise bounded by `4 n_k ^ (1 / 3)`, while `n_k ^ (-1 / 2) (Z_k - W_k)` vanishes in Euclidean
operator norm in probability.

## Main declarations

* `Matrix.l2_opNorm_le_sqrt_row_col_sum`, `Matrix.l2_opNorm_le_of_sparse_entries`,
  `Matrix.l2_opNorm_le_sqrt_sum_sq`: Schur's test and Frobenius domination for the Euclidean
  operator norm.
* `ProbabilityTheory.IsBoundedStandardizedArray`: predicate for mutually independent mean-zero,
  unit-variance, pointwise-bounded random arrays.
* `ProbabilityTheory.exists_truncRescale_approximation`: three-way Bai–Yin truncation, recentering,
  and rescaling preserving measurability as a function of `Z_k`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology Matrix
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace Matrix

section SchurAndFrobenius

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq n]

/-- **Schur's test** for the Euclidean operator norm of a real matrix: if every row has `ℓ¹` norm
at most `R` and every column has `ℓ¹` norm at most `C`, then `‖A‖ ≤ √(R * C)`. -/
theorem l2_opNorm_le_sqrt_row_col_sum (A : Matrix p n ℝ) {R C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, |A i j| ≤ R) (hcol : ∀ j, ∑ i, |A i j| ≤ C) :
    ‖A‖ ≤ Real.sqrt (R * C) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := p) (n := n)).trans
      LinearMap.toContinuousLinearMap A) x‖ ^ 2 ≤ (R * C) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hlhs : ∀ i, ‖(((Matrix.toEuclideanLin (𝕜 := ℝ) (m := p) (n := n)).trans
        LinearMap.toContinuousLinearMap A) x) i‖ ^ 2 ≤
        R * ∑ j, |A i j| * ‖x j‖ ^ 2 := by
      intro i
      have happ : (((Matrix.toEuclideanLin (𝕜 := ℝ) (m := p) (n := n)).trans
          LinearMap.toContinuousLinearMap A) x) i = ∑ j, A i j * x j := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [happ, Real.norm_eq_abs, sq_abs]
      have hcs : (∑ j, A i j * x j) ^ 2 ≤
          (∑ j, |A i j|) * (∑ j, |A i j| * x j ^ 2) := by
        have h1 : |∑ j, A i j * x j| ≤ ∑ j, Real.sqrt |A i j| * (Real.sqrt |A i j| * |x j|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
        have h2 : (∑ j, A i j * x j) ^ 2 ≤
            (∑ j, Real.sqrt |A i j| * (Real.sqrt |A i j| * |x j|)) ^ 2 := by
          rw [← sq_abs (∑ j, A i j * x j)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        refine h2.trans ?_
        have hcs' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j ↦ Real.sqrt |A i j|) (fun j ↦ Real.sqrt |A i j| * |x j|)
        refine hcs'.trans_eq ?_
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
        · exact Finset.sum_congr rfl fun j _ ↦ by
            rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      refine hcs.trans ?_
      have hsum_nn : 0 ≤ ∑ j, |A i j| * x j ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ by positivity
      simpa [Real.norm_eq_abs, sq_abs] using mul_le_mul_of_nonneg_right (hrow i) hsum_nn
    calc
      ∑ i, ‖(((Matrix.toEuclideanLin (𝕜 := ℝ) (m := p) (n := n)).trans
            LinearMap.toContinuousLinearMap A) x) i‖ ^ 2
          ≤ ∑ i, R * ∑ j, |A i j| * ‖x j‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hlhs i
      _ = R * ∑ j, (∑ i, |A i j|) * ‖x j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
      _ ≤ R * ∑ j, C * ‖x j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hR
      _ = (R * C) * ∑ j, ‖x j‖ ^ 2 := by rw [← Finset.mul_sum]; ring
  have hle : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := p) (n := n)).trans
      LinearMap.toContinuousLinearMap A) x‖ ≤ Real.sqrt ((R * C) * ‖x‖ ^ 2) :=
    Real.le_sqrt_of_sq_le hsq
  simpa [Real.sqrt_mul (mul_nonneg hR hC), Real.sqrt_sq (norm_nonneg x)] using hle

/-- Sparse-matrix operator-norm bound: if every row and every column of `A` has at most `d`
nonzero entries, and every entry satisfies `|A i j| ≤ α`, then `‖A‖ ≤ d * α`. -/
theorem l2_opNorm_le_of_sparse_entries (A : Matrix p n ℝ) {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (habs : ∀ i j, |A i j| ≤ α)
    (hrow : ∀ i, (Finset.univ.filter fun j ↦ A i j ≠ 0).card ≤ d)
    (hcol : ∀ j, (Finset.univ.filter fun i ↦ A i j ≠ 0).card ≤ d) :
    ‖A‖ ≤ (d : ℝ) * α := by
  have hdα : 0 ≤ (d : ℝ) * α := by positivity
  have h1 : ∀ i, ∑ j, |A i j| ≤ (d : ℝ) * α := fun i ↦ by
    classical
    calc
      ∑ j, |A i j| = ∑ j ∈ Finset.univ.filter (fun j ↦ A i j ≠ 0), |A i j| := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
          simp [hj]
      _ ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ A i j ≠ 0), α :=
        Finset.sum_le_sum fun j _ ↦ habs i j
      _ = ((Finset.univ.filter fun j ↦ A i j ≠ 0).card : ℝ) * α := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * α := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hrow i)) hα
  have h2 : ∀ j, ∑ i, |A i j| ≤ (d : ℝ) * α := fun j ↦ by
    classical
    calc
      ∑ i, |A i j| = ∑ i ∈ Finset.univ.filter (fun i ↦ A i j ≠ 0), |A i j| := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          simp [hi]
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i ↦ A i j ≠ 0), α :=
        Finset.sum_le_sum fun i _ ↦ habs i j
      _ = ((Finset.univ.filter fun i ↦ A i j ≠ 0).card : ℝ) * α := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * α := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcol j)) hα
  exact (l2_opNorm_le_sqrt_row_col_sum A hdα hdα h1 h2).trans_eq
    (Real.sqrt_mul_self hdα)

/-- The Euclidean operator norm of a real matrix is bounded by its Frobenius norm
`√(∑ i, ∑ j, (A i j) ^ 2)`. -/
theorem l2_opNorm_le_sqrt_sum_sq (A : Matrix p n ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := p) (n := n)).trans
      LinearMap.toContinuousLinearMap A) x‖ ^ 2 ≤
      (∑ i, ∑ j, (A i j) ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have happ : (((Matrix.toEuclideanLin (𝕜 := ℝ) (m := p) (n := n)).trans
        LinearMap.toContinuousLinearMap A) x) i = ∑ j, A i j * x j := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [happ, Real.norm_eq_abs, sq_abs]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
  have hnn : 0 ≤ ∑ i, ∑ j, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := p) (n := n)).trans
      LinearMap.toContinuousLinearMap A) x‖ ≤
      Real.sqrt ((∑ i, ∑ j, (A i j) ^ 2) * ‖x‖ ^ 2) := Real.le_sqrt_of_sq_le hsq
  simpa [Real.sqrt_mul hnn, Real.sqrt_sq (norm_nonneg x)] using hle

end SchurAndFrobenius

end Matrix

namespace ProbabilityTheory

section TruncationHelpers

/-- A random `p × n` real matrix `W` is a `K`-bounded standardized array with fourth-moment bound
`M₄` if its entries are mutually independent, measurable, mean `0`, variance `1`, bounded pointwise
by `K`, and have fourth moments at most `M₄`. -/
@[expose] def IsBoundedStandardizedArray {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}
    (W : Ω → Matrix (Fin p) (Fin n) ℝ) (P : Measure Ω) (K M₄ : ℝ) : Prop :=
  IsStandardizedFourthMomentMatrix W P M₄ ∧
    (∀ ω i j, |W ω i j| ≤ K)

/-- For mutually independent events `E : ι → Set Ω` with `P (E j) ≤ q`, the probability that at
least `d` events occur simultaneously is at most `(Fintype.card ι : ℝ≥0∞) ^ d * q ^ d`. -/
lemma measure_card_filter_ge_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (hindep : iIndepFun X P)
    {S : Set ℝ} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) {q : ℝ≥0∞}
    (hq : ∀ j, P (X j ⁻¹' S) ≤ q) (d : ℕ) :
    P {ω | d ≤ (Finset.univ.filter fun j ↦ X j ω ∈ S).card} ≤
      ((Fintype.card ι : ℕ) : ℝ≥0∞) ^ d * q ^ d := by
  classical
  have hsub : {ω | d ≤ (Finset.univ.filter fun j ↦ X j ω ∈ S).card} ⊆
      ⋃ A ∈ Finset.powersetCard d (Finset.univ : Finset ι), ⋂ j ∈ A, X j ⁻¹' S := by
    intro ω hω
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hω
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩) ?_
    simp only [Set.mem_iInter, Set.mem_preimage]
    intro j hj
    exact (Finset.mem_filter.mp (hAsub hj)).2
  refine (measure_mono hsub).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ A ∈ Finset.powersetCard d (Finset.univ : Finset ι),
      P (⋂ j ∈ A, X j ⁻¹' S) ≤ q ^ d := by
    intro A hA
    have hcard : A.card = d := (Finset.mem_powersetCard.mp hA).2
    have hX' : ∀ j, X j =ᵐ[P] (hX j).mk (X j) := fun j ↦ (hX j).ae_eq_mk
    have hindep' : iIndepFun (fun j ↦ (hX j).mk (X j)) P := hindep.congr hX'
    have hEq : P (⋂ j ∈ A, X j ⁻¹' S) = P (⋂ j ∈ A, ((hX j).mk (X j)) ⁻¹' S) := by
      refine measure_congr ?_
      have hall : ∀ᵐ ω ∂P, ∀ j ∈ A, X j ω = (hX j).mk (X j) ω :=
        (Filter.eventually_all_finset A).mpr fun j _ ↦ hX' j
      filter_upwards [hall] with ω hω
      simp only [Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h j hj ↦ hω j hj ▸ h j hj, fun h j hj ↦ (hω j hj).symm ▸ h j hj⟩
    rw [hEq, hindep'.measure_inter_preimage_eq_mul A (fun _ _ ↦ hS)]
    calc
      ∏ j ∈ A, P (((hX j).mk (X j)) ⁻¹' S)
          = ∏ j ∈ A, P (X j ⁻¹' S) := by
            refine Finset.prod_congr rfl fun j _ ↦ measure_congr ?_
            filter_upwards [hX' j] with ω hω
            simp only [Set.mem_preimage, hω]
      _ ≤ ∏ _j ∈ A, q := by gcongr with j _; exact hq j
      _ = q ^ d := by rw [Finset.prod_const, hcard]
  calc
    ∑ A ∈ Finset.powersetCard d (Finset.univ : Finset ι), P (⋂ j ∈ A, X j ⁻¹' S)
        ≤ ∑ _A ∈ Finset.powersetCard d (Finset.univ : Finset ι), q ^ d :=
          Finset.sum_le_sum hterm
    _ = ((Finset.powersetCard d (Finset.univ : Finset ι)).card : ℝ≥0∞) * q ^ d := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Fintype.card ι : ℕ) : ℝ≥0∞) ^ d * q ^ d := by
          gcongr
          rw [Finset.card_powersetCard, Finset.card_univ]
          exact_mod_cast Nat.choose_le_pow (Fintype.card ι) d

/-- Markov fourth-moment tail bound for an entry `X` with `∫ X^4 ≤ M₄`. -/
lemma measure_abs_gt_le_of_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Integrable (fun ω ↦ X ω ^ 4) P) {M₄ R : ℝ} (hR : 0 < R)
    (hM₄ : ∫ ω, X ω ^ 4 ∂P ≤ M₄) :
    P {ω | R < |X ω|} ≤ ENNReal.ofReal (M₄ / R ^ 4) := by
  have hsub : {ω | R < |X ω|} ⊆ {ω | R ^ 4 ≤ X ω ^ 4} := by
    intro ω hω
    have h1 : R ^ 4 ≤ |X ω| ^ 4 := pow_le_pow_left₀ hR.le (le_of_lt hω) 4
    have h2 : |X ω| ^ 4 = X ω ^ 4 := by
      have : (|X ω| ^ 2) ^ 2 = (X ω ^ 2) ^ 2 := by rw [sq_abs]
      linarith [show |X ω| ^ 4 = (|X ω| ^ 2) ^ 2 by ring, show X ω ^ 4 = (X ω ^ 2) ^ 2 by ring]
    simpa [h2] using h1
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ by positivity) hX (R ^ 4)
  have hR4 : 0 < R ^ 4 := pow_pos hR 4
  have hreal : P.real {ω | R ^ 4 ≤ X ω ^ 4} ≤ M₄ / R ^ 4 := by
    rw [le_div_iff₀' hR4]
    exact hmk.trans hM₄
  have hfin : P {ω | R ^ 4 ≤ X ω ^ 4} ≠ ⊤ := by
    intro htop
    have := mul_meas_ge_le_lintegral₀ (hX.aemeasurable.eNorm) (ENNReal.ofReal (R ^ 4))
    have hne : ∫⁻ ω, ‖X ω ^ 4‖ₑ ∂P < ⊤ := hX.hasFiniteIntegral
    have hsub2 : {ω | R ^ 4 ≤ X ω ^ 4} ⊆ {ω | ENNReal.ofReal (R ^ 4) ≤ ‖X ω ^ 4‖ₑ} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal (show 0 ≤ X ω ^ 4 by positivity)]
      exact ENNReal.ofReal_le_ofReal hω
    have htop2 : P {ω | ENNReal.ofReal (R ^ 4) ≤ ‖X ω ^ 4‖ₑ} = ⊤ :=
      top_unique (htop ▸ measure_mono hsub2)
    rw [htop2, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hR4).ne'] at this
    exact hne.not_ge this
  calc
    P {ω | R < |X ω|} ≤ P {ω | R ^ 4 ≤ X ω ^ 4} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | R ^ 4 ≤ X ω ^ 4}) := (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal (M₄ / R ^ 4) := ENNReal.ofReal_le_ofReal hreal

/-- Truncated first-moment tail bound: `|∫_{|X| ≤ R} X| ≤ M₄ / R^3` when `∫ X = 0` and
`∫ X^4 ≤ M₄`. -/
lemma abs_integral_trunc_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX1 : Integrable X P) (hX0 : ∫ ω, X ω ∂P = 0)
    (hX4 : Integrable (fun ω ↦ X ω ^ 4) P) {M₄ R : ℝ} (hR : 0 < R)
    (hM₄ : ∫ ω, X ω ^ 4 ∂P ≤ M₄) :
    |∫ ω, (if |X ω| ≤ R then X ω else 0) ∂P| ≤ M₄ / R ^ 3 := by
  have hint_tr : Integrable (fun ω ↦ if |X ω| ≤ R then X ω else 0) P := by
    have haesm : AEStronglyMeasurable (fun ω ↦ if |X ω| ≤ R then X ω else 0) P :=
      ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const).comp_aemeasurable hX1.aemeasurable).aestronglyMeasurable
    refine hX1.norm.mono' haesm (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    split_ifs <;> simp
  have hint_tail : Integrable (fun ω ↦ if |X ω| ≤ R then 0 else X ω) P := by
    have heq : (fun ω ↦ if |X ω| ≤ R then 0 else X ω) =
        fun ω ↦ X ω - (if |X ω| ≤ R then X ω else 0) := by
      ext ω; split_ifs <;> ring
    rw [heq]; exact hX1.sub hint_tr
  have hsum : (∫ ω, (if |X ω| ≤ R then X ω else 0) ∂P) +
      (∫ ω, (if |X ω| ≤ R then 0 else X ω) ∂P) = 0 := by
    rw [← integral_add hint_tr hint_tail]
    simpa [show ∀ ω, (if |X ω| ≤ R then X ω else 0) + (if |X ω| ≤ R then 0 else X ω) = X ω from
      fun ω ↦ by split_ifs <;> ring] using hX0
  have heq_neg : ∫ ω, (if |X ω| ≤ R then X ω else 0) ∂P =
      -(∫ ω, (if |X ω| ≤ R then 0 else X ω) ∂P) := by linarith
  rw [heq_neg, abs_neg]
  have hpw : ∀ ω, |(if |X ω| ≤ R then 0 else X ω)| ≤ X ω ^ 4 / R ^ 3 := fun ω ↦ by
    split_ifs with h
    · rw [abs_zero]; positivity
    · push Not at h
      rw [le_div_iff₀ (pow_pos hR 3)]
      have h1 : |X ω| * R ^ 3 ≤ |X ω| * |X ω| ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le h.le 3) (abs_nonneg _)
      have h2 : |X ω| * |X ω| ^ 3 = X ω ^ 4 := by
        calc |X ω| * |X ω| ^ 3 = (|X ω| ^ 2) ^ 2 := by ring
          _ = (X ω ^ 2) ^ 2 := by rw [sq_abs]
          _ = X ω ^ 4 := by ring
      linarith
  calc
    |∫ ω, (if |X ω| ≤ R then 0 else X ω) ∂P|
        ≤ ∫ ω, |(if |X ω| ≤ R then 0 else X ω)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, X ω ^ 4 / R ^ 3 ∂P := integral_mono hint_tail.abs (hX4.div_const _) hpw
    _ = (∫ ω, X ω ^ 4 ∂P) / R ^ 3 := integral_div _ _
    _ ≤ M₄ / R ^ 3 := div_le_div_of_nonneg_right hM₄ (by positivity)

/-- Truncated second-moment deficit bound: `0 ≤ 1 - ∫_{|X| ≤ R} X^2 ≤ M₄ / R^2` when
`∫ X^2 = 1` and `∫ X^4 ≤ M₄`. -/
lemma one_sub_integral_trunc_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX1 : Integrable X P)
    (hX2 : ∫ ω, X ω ^ 2 ∂P = 1) (hX4 : Integrable (fun ω ↦ X ω ^ 4) P)
    {M₄ R : ℝ} (hR : 0 < R) (hM₄ : ∫ ω, X ω ^ 4 ∂P ≤ M₄) :
    0 ≤ 1 - ∫ ω, (if |X ω| ≤ R then X ω else 0) ^ 2 ∂P ∧
      1 - ∫ ω, (if |X ω| ≤ R then X ω else 0) ^ 2 ∂P ≤ M₄ / R ^ 2 := by
  have hint_sq : Integrable (fun ω ↦ X ω ^ 2) P := by
    refine (hX4.add (integrable_const (1 : ℝ))).mono'
      (hX1.aestronglyMeasurable.pow 2) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change X ω ^ 2 ≤ X ω ^ 4 + 1
    nlinarith [sq_nonneg (X ω ^ 2 - 1)]
  have hint_tr_sq : Integrable (fun ω ↦ (if |X ω| ≤ R then X ω else 0) ^ 2) P := by
    have haesm : AEStronglyMeasurable (fun ω ↦ (if |X ω| ≤ R then X ω else 0) ^ 2) P :=
      (((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const).pow_const 2).comp_aemeasurable
        hX1.aemeasurable).aestronglyMeasurable
    refine hint_sq.mono' haesm (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    split_ifs <;> simp [sq_nonneg]
  have hdiff : 1 - ∫ ω, (if |X ω| ≤ R then X ω else 0) ^ 2 ∂P =
      ∫ ω, (if |X ω| ≤ R then 0 else X ω ^ 2) ∂P := by
    rw [← hX2, ← integral_sub hint_sq hint_tr_sq]
    exact integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; split_ifs <;> ring)
  rw [hdiff]
  constructor
  · exact integral_nonneg fun ω ↦ by split_ifs <;> positivity
  · have hpw : ∀ ω, (if |X ω| ≤ R then (0 : ℝ) else X ω ^ 2) ≤ X ω ^ 4 / R ^ 2 := fun ω ↦ by
      split_ifs with h
      · positivity
      · push Not at h
        rw [le_div_iff₀ (sq_pos_of_pos hR)]
        have h1 : X ω ^ 2 * R ^ 2 ≤ X ω ^ 2 * |X ω| ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le h.le 2) (sq_nonneg _)
        rw [sq_abs] at h1
        linarith [show X ω ^ 2 * X ω ^ 2 = X ω ^ 4 by ring]
    calc
      ∫ ω, (if |X ω| ≤ R then (0 : ℝ) else X ω ^ 2) ∂P
          ≤ ∫ ω, X ω ^ 4 / R ^ 2 ∂P :=
            integral_mono (hint_sq.sub hint_tr_sq |>.congr (ae_of_all P fun ω ↦ by
              dsimp only [Pi.sub_apply]; split_ifs <;> ring)) (hX4.div_const _) hpw
      _ = (∫ ω, X ω ^ 4 ∂P) / R ^ 2 := integral_div _ _
      _ ≤ M₄ / R ^ 2 := div_le_div_of_nonneg_right hM₄ (by positivity)

/-- Entrywise truncation-recentering-rescaling scalar map: clamp at `R`, subtract `μ`, and divide
by `σ`. -/
def truncRescaleScalar (R μ σ x : ℝ) : ℝ :=
  ((if |x| ≤ R then x else 0) - μ) / σ

lemma measurable_truncRescaleScalar (R μ σ : ℝ) : Measurable (truncRescaleScalar R μ σ) := by
  unfold truncRescaleScalar
  refine ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const).sub measurable_const).div_const σ

/-- Given `HasUniformFourthMomentIntegrability Z P` and a Marchenko–Pastur schedule `(p, n, c)`,
there exists a positive sequence `δ k → 0` with `(n k)^(1/3) < δ k √(n k)` eventually and
`∑_{i, j} P(|Z k i j| > δ k √(n k)) → 0`. -/
lemma exists_slow_cutoff_sequence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ → ℕ} {c : ℝ} (hS : IsMarchenkoPasturSchedule p n c)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ_aem : ∀ k i j, AEMeasurable (fun ω ↦ Z k ω i j) P)
    (hUI : HasUniformFourthMomentIntegrability Z P) :
    ∃ δ : ℕ → ℝ,
      (∀ k, 0 < δ k) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, (n k : ℝ) ^ ((1 : ℝ) / 3) < δ k * Real.sqrt (n k)) ∧
      Tendsto (fun k ↦ ∑ i : Fin (p k), ∑ j : Fin (n k),
        P {ω | δ k * Real.sqrt (n k) < |Z k ω i j|}) atTop (𝓝 0) := by
  -- For each `m : ℕ`, choose `Rm m > 0` with fourth-moment tail `≤ 1 / (m + 1)^5`.
  have hRm_ex : ∀ m : ℕ, ∃ R : ℝ, 0 < R ∧
      ∀ k (i : Fin (p k)) (j : Fin (n k)),
        ∫⁻ ω in {ω : Ω | R < |Z k ω i j|}, ENNReal.ofReal ((Z k ω i j) ^ 4) ∂P ≤
          ENNReal.ofReal (((m : ℝ) + 1) ^ 5)⁻¹ := fun m ↦
    (hasUniformFourthMomentIntegrability_iff Z P).mp hUI (((m : ℝ) + 1) ^ 5)⁻¹ (by positivity)
  choose Rm hRm_pos hRm_bd using hRm_ex
  -- For each `m`, choose `Km m` such that for `k ≥ Km m`, `(m + 1)⁻¹ √(n k)` exceeds both
  -- `Rm m` and `(n k)^(1/3)`.
  have hKm_ex : ∀ m : ℕ, ∃ K : ℕ, ∀ k ≥ K,
      Rm m ≤ ((m : ℝ) + 1)⁻¹ * Real.sqrt (n k) ∧
      (n k : ℝ) ^ ((1 : ℝ) / 3) < ((m : ℝ) + 1)⁻¹ * Real.sqrt (n k) := by
    intro m
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_atTop : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop
    have hsqrt_atTop : Tendsto (fun k ↦ Real.sqrt (n k)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hn_atTop
    have hrpow_atTop : Tendsto (fun k ↦ (n k : ℝ) ^ ((1 : ℝ) / 6)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp hn_atTop
    have h1 := hsqrt_atTop.eventually_ge_atTop (((m : ℝ) + 1) * Rm m)
    have h2 := hrpow_atTop.eventually_gt_atTop ((m : ℝ) + 1)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (h1.and h2)
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨hk1, hk2⟩ := hK k hk
    have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hS.sampleSize_pos k)
    constructor
    · rw [inv_mul_eq_div, le_div_iff₀ hm_pos, mul_comm]; exact hk1
    · have hpow_eq : (n k : ℝ) ^ ((1 : ℝ) / 3) * (n k : ℝ) ^ ((1 : ℝ) / 6) = Real.sqrt (n k) := by
        rw [← Real.rpow_add hnk_pos, show (1 : ℝ) / 3 + 1 / 6 = 1 / 2 by norm_num,
          Real.sqrt_eq_rpow]
      rw [inv_mul_eq_div, lt_div_iff₀ hm_pos, ← hpow_eq]
      exact mul_lt_mul_of_pos_left hk2 (Real.rpow_pos_of_pos hnk_pos _)
  choose Km hKm using hKm_ex
  -- Build a strictly increasing threshold sequence `N m` with `Km m ≤ N m`.
  let N : ℕ → ℕ := Nat.rec (Km 0) fun m prev ↦ max (prev + 1) (Km (m + 1))
  have hN_Km : ∀ m, Km m ≤ N m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun m ↦
    lt_of_lt_of_le (Nat.lt_succ_self (N m)) (le_max_left _ _)
  have hN_ge_id : ∀ m, m ≤ N m := fun m ↦ hN_strict.id_le m
  -- Define `mOf k = max {m ≤ k | N m ≤ k}` (default `0` if `k < N 0`) and `δ k = (mOf k + 1)⁻¹`.
  let mOfAux (k : ℕ) : ℕ → ℕ :=
    Nat.rec 0 fun r prev ↦ @ite ℕ (N r ≤ k) (Nat.decLe (N r) k) r prev
  let mOf (k : ℕ) : ℕ := mOfAux k (k + 1)
  have hmOf_le : ∀ k, N 0 ≤ k → N (mOf k) ≤ k := fun k hk ↦ by
    have haux : ∀ r, N (mOfAux k r) ≤ k := fun r ↦ by
      induction r with
      | zero => exact hk
      | succ r ih =>
        dsimp only [mOfAux]
        split_ifs with h
        · exact h
        · exact ih
    exact haux (k + 1)
  have hle_mOf : ∀ M k, N M ≤ k → M ≤ mOf k := fun M k hk ↦ by
    have haux : ∀ r, M < r → M ≤ mOfAux k r := fun r ↦ by
      induction r with
      | zero => intro h; omega
      | succ r ih =>
        intro hr
        dsimp only [mOfAux]
        split_ifs with h
        · omega
        · by_cases hMr : M = r
          · exact absurd (hMr ▸ hk) h
          · exact ih (by omega)
    exact haux (k + 1) (Nat.lt_succ_of_le ((hN_ge_id M).trans hk))
  let δ (k : ℕ) : ℝ := ((mOf k : ℝ) + 1)⁻¹
  refine ⟨δ, fun k ↦ by dsimp only [δ]; positivity, ?_, ?_, ?_⟩
  · -- `δ k → 0`
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt ε⁻¹
    refine ⟨N M, fun k hk ↦ ?_⟩
    have hm : M ≤ mOf k := hle_mOf M k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by dsimp only [δ]; positivity)]
    dsimp only [δ]
    have h1 : ε⁻¹ < (mOf k : ℝ) + 1 := by
      have : (M : ℝ) ≤ (mOf k : ℝ) := Nat.cast_le.mpr hm
      linarith
    exact (inv_lt_comm₀ hε (by positivity)).mp h1
  · -- Eventually `(n k)^(1/3) < δ k √(n k)`
    filter_upwards [Filter.eventually_ge_atTop (N 0)] with k hk
    exact (hKm (mOf k) k ((hN_Km (mOf k)).trans (hmOf_le k hk))).2
  · -- `∑ i j, P(|Z k i j| > δ k √(n k)) → 0`
    have hupper : Tendsto (fun k ↦ ENNReal.ofReal (((p k : ℝ) / (n k : ℝ)) / ((mOf k : ℝ) + 1)))
        atTop (𝓝 0) := by
      have hreal : Tendsto (fun k ↦ ((p k : ℝ) / (n k : ℝ)) / ((mOf k : ℝ) + 1)) atTop (𝓝 0) := by
        have hδ_zero : Tendsto δ atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨M, hM⟩ := exists_nat_gt ε⁻¹
          refine ⟨N M, fun k hk ↦ ?_⟩
          have hm : M ≤ mOf k := hle_mOf M k hk
          rw [Real.dist_eq, sub_zero, abs_of_pos (by dsimp only [δ]; positivity)]
          dsimp only [δ]
          have h1 : ε⁻¹ < (mOf k : ℝ) + 1 := by
            have : (M : ℝ) ≤ (mOf k : ℝ) := Nat.cast_le.mpr hm
            linarith
          exact (inv_lt_comm₀ hε (by positivity)).mp h1
        simpa [δ, div_eq_mul_inv] using hS.tendsto_aspectRatio.mul hδ_zero
      simpa using ENNReal.tendsto_ofReal hreal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Filter.eventually_ge_atTop (N 0)] with k hk
    have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hS.sampleSize_pos k)
    have hRle : Rm (mOf k) ≤ δ k * Real.sqrt (n k) :=
      (hKm (mOf k) k ((hN_Km (mOf k)).trans (hmOf_le k hk))).1
    have hδ_pos' : 0 < δ k := by dsimp only [δ]; positivity
    have hth_pos : 0 < (δ k * Real.sqrt (n k)) ^ 4 := by positivity
    have hentry : ∀ (i : Fin (p k)) (j : Fin (n k)),
        P {ω | δ k * Real.sqrt (n k) < |Z k ω i j|} ≤
          ENNReal.ofReal ((((mOf k : ℝ) + 1) ^ 5)⁻¹ / (δ k * Real.sqrt (n k)) ^ 4) := by
      intro i j
      set g : Ω → ℝ := (hZ_aem k i j).mk (fun ω ↦ Z k ω i j)
      have hg_meas : Measurable g := (hZ_aem k i j).measurable_mk
      have hg_ae : (fun ω ↦ Z k ω i j) =ᵐ[P] g := (hZ_aem k i j).ae_eq_mk
      set A : Set Ω := {ω | δ k * Real.sqrt (n k) < |Z k ω i j|}
      set A' : Set Ω := {ω | δ k * Real.sqrt (n k) < |g ω|}
      set B : Set Ω := {ω | Rm (mOf k) < |Z k ω i j|}
      set B' : Set Ω := {ω | Rm (mOf k) < |g ω|}
      have hA_ae : A =ᵐ[P] A' := by
        filter_upwards [hg_ae] with ω hω
        simp only [A, A', Set.mem_ofPred_eq, hω]
      have hB_ae : B =ᵐ[P] B' := by
        filter_upwards [hg_ae] with ω hω
        simp only [B, B', Set.mem_ofPred_eq, hω]
      have hA'_meas : MeasurableSet A' :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hg_meas)
      have hAB' : A' ⊆ B' := fun ω hω ↦ hRle.trans_lt hω
      have hmul : ENNReal.ofReal ((δ k * Real.sqrt (n k)) ^ 4) * P A ≤
          ∫⁻ ω in B, ENNReal.ofReal ((Z k ω i j) ^ 4) ∂P := by
        calc
          ENNReal.ofReal ((δ k * Real.sqrt (n k)) ^ 4) * P A
              = ENNReal.ofReal ((δ k * Real.sqrt (n k)) ^ 4) * P A' := by
                rw [measure_congr hA_ae]
          _ = ∫⁻ _ in A', ENNReal.ofReal ((δ k * Real.sqrt (n k)) ^ 4) ∂P := by
                rw [setLIntegral_const]
          _ ≤ ∫⁻ ω in A', ENNReal.ofReal ((g ω) ^ 4) ∂P := by
                refine setLIntegral_mono_ae' hA'_meas (ae_of_all P fun ω hω ↦ ?_)
                exact ENNReal.ofReal_le_ofReal <| by
                  have h1 : (δ k * Real.sqrt (n k)) ^ 4 ≤ |g ω| ^ 4 :=
                    pow_le_pow_left₀ (by positivity) (le_of_lt hω) 4
                  have h2 : |g ω| ^ 4 = (g ω) ^ 4 := by
                    calc _ = (|g ω| ^ 2) ^ 2 := by ring
                      _ = ((g ω) ^ 2) ^ 2 := by rw [sq_abs]
                      _ = _ := by ring
                  linarith
          _ ≤ ∫⁻ ω in B', ENNReal.ofReal ((g ω) ^ 4) ∂P := lintegral_mono_set hAB'
          _ = ∫⁻ ω in B, ENNReal.ofReal ((Z k ω i j) ^ 4) ∂P := by
                rw [Measure.restrict_congr_set hB_ae.symm]
                refine lintegral_congr_ae ?_
                filter_upwards [ae_restrict_of_ae hg_ae] with ω hω
                simp [hω]
      have hle_tail : ENNReal.ofReal ((δ k * Real.sqrt (n k)) ^ 4) * P A ≤
          ENNReal.ofReal (((mOf k : ℝ) + 1) ^ 5)⁻¹ :=
        hmul.trans (hRm_bd (mOf k) k i j)
      rw [mul_comm] at hle_tail
      have hpa : P A ≤ ENNReal.ofReal (((mOf k : ℝ) + 1) ^ 5)⁻¹ /
          ENNReal.ofReal ((δ k * Real.sqrt (n k)) ^ 4) :=
        (ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.ofReal_pos.mpr hth_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr hle_tail
      exact hpa.trans_eq (ENNReal.ofReal_div_of_pos hth_pos).symm
    calc
      ∑ i : Fin (p k), ∑ j : Fin (n k), P {ω | δ k * Real.sqrt (n k) < |Z k ω i j|}
          ≤ ∑ _i : Fin (p k), ∑ _j : Fin (n k),
              ENNReal.ofReal ((((mOf k : ℝ) + 1) ^ 5)⁻¹ / (δ k * Real.sqrt (n k)) ^ 4) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = ENNReal.ofReal ((p k : ℝ) * (n k : ℝ) *
            ((((mOf k : ℝ) + 1) ^ 5)⁻¹ / (δ k * Real.sqrt (n k)) ^ 4)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_assoc, ← ENNReal.ofReal_natCast (p k), ← ENNReal.ofReal_natCast (n k),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (((p k : ℝ) / (n k : ℝ)) / ((mOf k : ℝ) + 1)) := by
            congr 1
            have hsq4 : (Real.sqrt (n k)) ^ 4 = (n k : ℝ) ^ 2 := by
              calc _ = ((Real.sqrt (n k)) ^ 2) ^ 2 := by ring
                _ = (n k : ℝ) ^ 2 := by rw [Real.sq_sqrt hnk_pos.le]
            dsimp only [δ]
            rw [mul_pow, hsq4, inv_pow]
            field_simp [hnk_pos.ne', show ((mOf k : ℝ) + 1) ≠ 0 by positivity]

private noncomputable def truncEntry {Ω : Type*} (R : ℝ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  if |X ω| ≤ R then X ω else 0

private noncomputable def truncMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ℝ) (X : Ω → ℝ) : ℝ :=
  ∫ ω, truncEntry R X ω ∂P

private noncomputable def truncVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ℝ) (X : Ω → ℝ) : ℝ :=
  ∫ ω, (truncEntry R X ω - truncMean P R X) ^ 2 ∂P

private noncomputable def truncStd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ℝ) (X : Ω → ℝ) : ℝ :=
  if 0 < truncVar P R X then Real.sqrt (truncVar P R X) else 1

private noncomputable def truncRescaleMatrix {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}
    (P : Measure Ω) (R : ℝ) (Z : Ω → Matrix (Fin p) (Fin n) ℝ)
    (M : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    truncRescaleScalar R (truncMean P R (fun ω ↦ Z ω i j))
      (truncStd P R (fun ω ↦ Z ω i j)) (M i j)

private lemma measurable_truncRescaleMatrix {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}
    (P : Measure Ω) (R : ℝ) (Z : Ω → Matrix (Fin p) (Fin n) ℝ) :
    Measurable (truncRescaleMatrix P R Z) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (measurable_truncRescaleScalar _ _ _).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply i))

private lemma truncVar_deficit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {R M₄ : ℝ} (hR : 0 < R)
    (hX_aem : AEMeasurable X P) (hX1 : Integrable X P) (hX_mean : ∫ ω, X ω ∂P = 0)
    (hX_sq : ∫ ω, X ω ^ 2 ∂P = 1) (hX4 : Integrable (fun ω ↦ X ω ^ 4) P)
    (hM₄ : ∫ ω, X ω ^ 4 ∂P ≤ M₄) :
    0 ≤ 1 - truncVar P R X ∧ 1 - truncVar P R X ≤ M₄ / R ^ 2 + (M₄ / R ^ 3) ^ 2 := by
  have ht_aem : AEMeasurable (truncEntry R X) P :=
    (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const).comp_aemeasurable hX_aem
  have ht_int : Integrable (truncEntry R X) P :=
    (integrable_const R).mono' ht_aem.aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        dsimp only [truncEntry]; rw [Real.norm_eq_abs]; split_ifs with h
        · exact h
        · rw [abs_zero]; exact hR.le)
  have ht_sq_int : Integrable (fun ω ↦ truncEntry R X ω ^ 2) P :=
    (integrable_const (R ^ 2)).mono' (ht_aem.pow_const 2).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        dsimp only [truncEntry]; split_ifs with h
        · exact pow_le_pow_left₀ (abs_nonneg _) h 2
        · simp [sq_nonneg])
  have hv_eq : truncVar P R X = (∫ ω, truncEntry R X ω ^ 2 ∂P) - truncMean P R X ^ 2 := by
    dsimp only [truncVar]
    have hexp : (fun ω ↦ (truncEntry R X ω - truncMean P R X) ^ 2) =
        fun ω ↦ (truncEntry R X ω ^ 2 - 2 * truncMean P R X * truncEntry R X ω) +
          truncMean P R X ^ 2 := by
      ext ω; ring
    rw [hexp,
      integral_add (f := fun ω ↦ truncEntry R X ω ^ 2 - 2 * truncMean P R X * truncEntry R X ω)
        (ht_sq_int.sub (ht_int.const_mul _)) (integrable_const _),
      integral_sub ht_sq_int (ht_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ ω, truncEntry R X ω ^ 2 ∂P) - 2 * truncMean P R X * truncMean P R X +
      truncMean P R X ^ 2 = _
    ring
  have hμ_bd : |truncMean P R X| ≤ M₄ / R ^ 3 :=
    abs_integral_trunc_le hX1 hX_mean hX4 hR hM₄
  have hsq_def := one_sub_integral_trunc_sq_le hX1 hX_sq hX4 hR hM₄
  have hμ_sq : truncMean P R X ^ 2 ≤ (M₄ / R ^ 3) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hμ_bd 2
  rw [hv_eq]
  dsimp only [truncEntry]
  exact ⟨by nlinarith [sq_nonneg (truncMean P R X), hsq_def.1], by linarith [hsq_def.2]⟩

private lemma isBoundedStandardizedArray_truncRescaleMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} {R M₄ : ℝ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M₄)
    (hR2 : 2 ≤ R) (hμ_leR : M₄ / R ^ 3 ≤ R)
    (hdef_le : M₄ / R ^ 2 + (M₄ / R ^ 3) ^ 2 ≤ (1 : ℝ) / 20)
    (hμ_tiny : M₄ / R ^ 3 ≤ min (1 / 100) (M₄ / 200)) :
    IsBoundedStandardizedArray (fun ω ↦ truncRescaleMatrix P R Z (Z ω)) P (4 * R) (2 * M₄) := by
  have hR_pos : 0 < R := by linarith
  have hμ_bd : ∀ i j, |truncMean P R (fun ω ↦ Z ω i j)| ≤ M₄ / R ^ 3 := fun i j ↦
    abs_integral_trunc_le (hZ.integrable_entry i j) (hZ.integral_entry i j)
      (hZ.integrable_pow_four_entry i j) hR_pos (hZ.integral_pow_four_entry_le i j)
  have hv_def : ∀ i j, 0 ≤ 1 - truncVar P R (fun ω ↦ Z ω i j) ∧
      1 - truncVar P R (fun ω ↦ Z ω i j) ≤ M₄ / R ^ 2 + (M₄ / R ^ 3) ^ 2 := fun i j ↦
    truncVar_deficit hR_pos (hZ.aemeasurable_entry i j) (hZ.integrable_entry i j)
      (hZ.integral_entry i j) (hZ.integral_sq_entry i j) (hZ.integrable_pow_four_entry i j)
      (hZ.integral_pow_four_entry_le i j)
  have hv_ge : ∀ i j, (19 : ℝ) / 20 ≤ truncVar P R (fun ω ↦ Z ω i j) := fun i j ↦ by
    linarith [(hv_def i j).2]
  have hσ_eq : ∀ i j, truncStd P R (fun ω ↦ Z ω i j) =
      Real.sqrt (truncVar P R (fun ω ↦ Z ω i j)) := fun i j ↦ by
    dsimp only [truncStd]; exact ite_eq_left (by linarith [hv_ge i j])
  have hσ_ge : ∀ i j, (1 : ℝ) / 2 ≤ truncStd P R (fun ω ↦ Z ω i j) := fun i j ↦ by
    rw [hσ_eq i j]
    refine (show (1 / 2 : ℝ) ≤ Real.sqrt (19 / 20) by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num).trans
      (Real.sqrt_le_sqrt (hv_ge i j))
  have hσ_pos : ∀ i j, 0 < truncStd P R (fun ω ↦ Z ω i j) := fun i j ↦ by linarith [hσ_ge i j]
  have hφ_apply : ∀ ω i j, truncRescaleMatrix P R Z (Z ω) i j =
      (truncEntry R (fun ω' ↦ Z ω' i j) ω - truncMean P R (fun ω' ↦ Z ω' i j)) /
        truncStd P R (fun ω' ↦ Z ω' i j) := fun _ _ _ ↦ rfl
  have hW_bdd : ∀ ω i j, |truncRescaleMatrix P R Z (Z ω) i j| ≤ 4 * R := fun ω i j ↦ by
    rw [hφ_apply, abs_div, abs_of_pos (hσ_pos i j), div_le_iff₀ (hσ_pos i j)]
    have ht_le : |truncEntry R (fun ω' ↦ Z ω' i j) ω| ≤ R := by
      dsimp only [truncEntry]; split_ifs with h
      · exact h
      · rw [abs_zero]; exact hR_pos.le
    have hsub : |truncEntry R (fun ω' ↦ Z ω' i j) ω - truncMean P R (fun ω' ↦ Z ω' i j)| ≤
        2 * R := (abs_sub _ _).trans (by linarith [hμ_bd i j])
    nlinarith [hσ_ge i j]
  have hW_aem : ∀ i j, AEMeasurable (fun ω ↦ truncRescaleMatrix P R Z (Z ω) i j) P := fun i j ↦
    (measurable_truncRescaleScalar _ _ _).comp_aemeasurable (hZ.aemeasurable_entry i j)
  have hW_indep : iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦
      truncRescaleMatrix P R Z (Z ω) ij.1 ij.2) P :=
    hZ.iIndepFun.comp
      (fun ij ↦ truncRescaleScalar R (truncMean P R (fun ω ↦ Z ω ij.1 ij.2))
        (truncStd P R (fun ω ↦ Z ω ij.1 ij.2)))
      (fun _ ↦ measurable_truncRescaleScalar _ _ _)
  have hW_int : ∀ i j, Integrable (fun ω ↦ truncRescaleMatrix P R Z (Z ω) i j) P := fun i j ↦
    (integrable_const (4 * R)).mono' (hW_aem i j).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hW_bdd ω i j)
  have hW_int4 : ∀ i j, Integrable (fun ω ↦ (truncRescaleMatrix P R Z (Z ω) i j) ^ 4) P :=
    fun i j ↦
      (integrable_const ((4 * R) ^ 4)).mono' ((hW_aem i j).pow_const 4).aestronglyMeasurable
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h4 : (truncRescaleMatrix P R Z (Z ω) i j) ^ 4 =
              |truncRescaleMatrix P R Z (Z ω) i j| ^ 4 := by
            calc _ = ((truncRescaleMatrix P R Z (Z ω) i j) ^ 2) ^ 2 := by ring
              _ = (|truncRescaleMatrix P R Z (Z ω) i j| ^ 2) ^ 2 := by rw [sq_abs]
              _ = _ := by ring
          rw [h4]
          exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd ω i j) 4)
  have ht_int : ∀ i j, Integrable (truncEntry R (fun ω ↦ Z ω i j)) P := fun i j ↦
    (integrable_const R).mono'
      ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const).comp_aemeasurable
        (hZ.aemeasurable_entry i j)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        dsimp only [truncEntry]; rw [Real.norm_eq_abs]; split_ifs with h
        · exact h
        · rw [abs_zero]; exact hR_pos.le)
  have hW_mean : ∀ i j, ∫ ω, truncRescaleMatrix P R Z (Z ω) i j ∂P = 0 := fun i j ↦ by
    simp_rw [hφ_apply]
    rw [integral_div, integral_sub (ht_int i j) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    change (truncMean P R (fun ω ↦ Z ω i j) - truncMean P R (fun ω ↦ Z ω i j)) / _ = 0
    simp
  have hW_var : ∀ i j, ∫ ω, (truncRescaleMatrix P R Z (Z ω) i j) ^ 2 ∂P = 1 := fun i j ↦ by
    simp_rw [hφ_apply, div_pow]
    rw [integral_div, hσ_eq i j, Real.sq_sqrt (by linarith [hv_ge i j])]
    change truncVar P R (fun ω ↦ Z ω i j) / truncVar P R (fun ω ↦ Z ω i j) = 1
    exact div_self (by linarith [hv_ge i j])
  have hW_m4 : ∀ i j, ∫ ω, (truncRescaleMatrix P R Z (Z ω) i j) ^ 4 ∂P ≤ 2 * M₄ := fun i j ↦ by
    simp_rw [hφ_apply, div_pow]
    rw [integral_div]
    have hσ4 : (3 : ℝ) / 4 ≤ truncStd P R (fun ω ↦ Z ω i j) ^ 4 := by
      rw [hσ_eq i j,
        show Real.sqrt (truncVar P R (fun ω ↦ Z ω i j)) ^ 4 =
          (Real.sqrt (truncVar P R (fun ω ↦ Z ω i j)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by linarith [hv_ge i j])]
      nlinarith [hv_ge i j]
    have hM4_nn : 0 ≤ M₄ :=
      (integral_nonneg fun _ ↦ by positivity).trans (hZ.integral_pow_four_entry_le i j)
    have hnum : ∫ ω, (truncEntry R (fun ω' ↦ Z ω' i j) ω -
        truncMean P R (fun ω' ↦ Z ω' i j)) ^ 4 ∂P ≤ (5 : ℝ) / 4 * M₄ := by
      have hμ_abs : |truncMean P R (fun ω ↦ Z ω i j)| ≤ min (1 / 100) (M₄ / 200) :=
        (hμ_bd i j).trans hμ_tiny
      have hμ1 : |truncMean P R (fun ω ↦ Z ω i j)| ≤ 1 / 100 := hμ_abs.trans (min_le_left _ _)
      have hμM : |truncMean P R (fun ω ↦ Z ω i j)| ≤ M₄ / 200 := hμ_abs.trans (min_le_right _ _)
      have hpw : ∀ ω, (truncEntry R (fun ω' ↦ Z ω' i j) ω -
          truncMean P R (fun ω' ↦ Z ω' i j)) ^ 4 ≤
          (1 + 14 * |truncMean P R (fun ω ↦ Z ω i j)|) * Z ω i j ^ 4 +
            15 * |truncMean P R (fun ω ↦ Z ω i j)| := fun ω ↦ by
        have ht_leZ : |truncEntry R (fun ω' ↦ Z ω' i j) ω| ≤ |Z ω i j| := by
          dsimp only [truncEntry]; split_ifs <;> simp
        have hsub4 : (truncEntry R (fun ω' ↦ Z ω' i j) ω -
            truncMean P R (fun ω' ↦ Z ω' i j)) ^ 4 ≤
            (|Z ω i j| + |truncMean P R (fun ω ↦ Z ω i j)|) ^ 4 := by
          have h1 : |truncEntry R (fun ω' ↦ Z ω' i j) ω -
              truncMean P R (fun ω' ↦ Z ω' i j)| ≤
              |Z ω i j| + |truncMean P R (fun ω ↦ Z ω i j)| :=
            (abs_sub _ _).trans (add_le_add ht_leZ le_rfl)
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 4
          have h3 : |truncEntry R (fun ω' ↦ Z ω' i j) ω -
              truncMean P R (fun ω' ↦ Z ω' i j)| ^ 4 =
              (truncEntry R (fun ω' ↦ Z ω' i j) ω -
                truncMean P R (fun ω' ↦ Z ω' i j)) ^ 4 := by
            calc _ = (|truncEntry R (fun ω' ↦ Z ω' i j) ω -
                  truncMean P R (fun ω' ↦ Z ω' i j)| ^ 2) ^ 2 := by ring
              _ = ((truncEntry R (fun ω' ↦ Z ω' i j) ω -
                  truncMean P R (fun ω' ↦ Z ω' i j)) ^ 2) ^ 2 := by rw [sq_abs]
              _ = _ := by ring
          exact h3 ▸ h2
        set a := |Z ω i j|
        set b := |truncMean P R (fun ω ↦ Z ω i j)|
        have ha : 0 ≤ a := abs_nonneg _
        have hb : 0 ≤ b := abs_nonneg _
        have hb1 : b ≤ 1 := by linarith
        have ha4 : a ^ 4 = Z ω i j ^ 4 := by
          calc a ^ 4 = (a ^ 2) ^ 2 := by ring
            _ = (Z ω i j ^ 2) ^ 2 := by rw [sq_abs]
            _ = _ := by ring
        have h3 : a ^ 3 ≤ 1 + a ^ 4 := by
          rcases le_or_gt a 1 with h | h
          · have : a ^ 3 ≤ 1 := by nlinarith [sq_nonneg a]
            linarith [pow_nonneg ha 4]
          · nlinarith [pow_nonneg ha 3]
        have h2 : a ^ 2 ≤ 1 + a ^ 4 := by nlinarith [sq_nonneg (a ^ 2 - 1)]
        have h1 : a ≤ 1 + a ^ 4 := by
          rcases le_or_gt a 1 with h | h
          · linarith [pow_nonneg ha 4]
          · nlinarith [sq_nonneg a]
        have hb2 : b ^ 2 ≤ b := by nlinarith
        have hb3 : b ^ 3 ≤ b := by nlinarith
        have hb4 : b ^ 4 ≤ b := by nlinarith
        have hexp : (a + b) ^ 4 = a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 +
            4 * a * b ^ 3 + b ^ 4 := by ring
        rw [← ha4]
        nlinarith
      have hint_lhs : Integrable (fun ω ↦ (truncEntry R (fun ω' ↦ Z ω' i j) ω -
          truncMean P R (fun ω' ↦ Z ω' i j)) ^ 4) P := by
        have heq : (fun ω ↦ (truncEntry R (fun ω' ↦ Z ω' i j) ω -
            truncMean P R (fun ω' ↦ Z ω' i j)) ^ 4) =
            fun ω ↦ (truncRescaleMatrix P R Z (Z ω) i j) ^ 4 *
              truncStd P R (fun ω' ↦ Z ω' i j) ^ 4 := by
          ext ω; rw [hφ_apply, div_pow, div_mul_cancel₀ _ (pow_ne_zero 4 (hσ_pos i j).ne')]
        rw [heq]; exact (hW_int4 i j).mul_const _
      have hint_rhs : Integrable (fun ω ↦ (1 + 14 * |truncMean P R (fun ω ↦ Z ω i j)|) *
          Z ω i j ^ 4 + 15 * |truncMean P R (fun ω ↦ Z ω i j)|) P :=
        ((hZ.integrable_pow_four_entry i j).const_mul _).add (integrable_const _)
      calc
        ∫ ω, (truncEntry R (fun ω' ↦ Z ω' i j) ω -
            truncMean P R (fun ω' ↦ Z ω' i j)) ^ 4 ∂P
            ≤ ∫ ω, ((1 + 14 * |truncMean P R (fun ω ↦ Z ω i j)|) * Z ω i j ^ 4 +
                15 * |truncMean P R (fun ω ↦ Z ω i j)|) ∂P :=
              integral_mono hint_lhs hint_rhs hpw
        _ = (1 + 14 * |truncMean P R (fun ω ↦ Z ω i j)|) * (∫ ω, Z ω i j ^ 4 ∂P) +
              15 * |truncMean P R (fun ω ↦ Z ω i j)| := by
              rw [integral_add ((hZ.integrable_pow_four_entry i j).const_mul _)
                (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
        _ ≤ (1 + 14 * |truncMean P R (fun ω ↦ Z ω i j)|) * M₄ +
              15 * |truncMean P R (fun ω ↦ Z ω i j)| := by
              gcongr
              exact hZ.integral_pow_four_entry_le i j
        _ ≤ (5 : ℝ) / 4 * M₄ := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact ⟨(isStandardizedFourthMomentMatrix_iff _ _ _).mpr
    ⟨hW_indep, hW_int, hW_mean, hW_var, hW_int4, hW_m4⟩, hW_bdd⟩

private lemma tendsto_sparse_exceedances_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ → ℕ} {c M₄ : ℝ} (hM4_nn : 0 ≤ M₄)
    (hS : IsMarchenkoPasturSchedule p n c)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    Tendsto (fun k ↦
      (∑ i : Fin (p k), P {ω | 6 ≤ (Finset.univ.filter fun j : Fin (n k) ↦
          (n k : ℝ) ^ ((1 : ℝ) / 3) < |Z k ω i j|).card}) +
      (∑ j : Fin (n k), P {ω | 6 ≤ (Finset.univ.filter fun i : Fin (p k) ↦
          (n k : ℝ) ^ ((1 : ℝ) / 3) < |Z k ω i j|).card})) atTop (𝓝 0) := by
  have htop_real : Tendsto (fun k ↦
      ((p k : ℝ) / (n k : ℝ) + ((p k : ℝ) / (n k : ℝ)) ^ 6) * M₄ ^ 6 / (n k : ℝ))
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun k ↦
        ((p k : ℝ) / (n k : ℝ) + ((p k : ℝ) / (n k : ℝ)) ^ 6) * M₄ ^ 6)
        atTop (𝓝 ((c + c ^ 6) * M₄ ^ 6)) :=
      (hS.tendsto_aspectRatio.add (hS.tendsto_aspectRatio.pow 6)).mul_const _
    exact hnum.div_atTop (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal htop_real)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with k _
  set Rk : ℝ := (n k : ℝ) ^ ((1 : ℝ) / 3)
  have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hS.sampleSize_pos k)
  have hR_pos : 0 < Rk := Real.rpow_pos_of_pos hnk_pos _
  have hR4 : Rk ^ 4 = (n k : ℝ) ^ ((4 : ℝ) / 3) := by
    dsimp only [Rk]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnk_pos.le]
    norm_num
  have hR24 : (Rk ^ 4) ^ 6 = (n k : ℝ) ^ 8 := by
    rw [hR4, ← Real.rpow_natCast, ← Real.rpow_mul hnk_pos.le]
    norm_num
  have hq : ∀ (i : Fin (p k)) (j : Fin (n k)),
      P {ω | Rk < |Z k ω i j|} ≤ ENNReal.ofReal (M₄ / Rk ^ 4) := fun i j ↦
    measure_abs_gt_le_of_pow_four ((hZ k).integrable_pow_four_entry i j)
      hR_pos ((hZ k).integral_pow_four_entry_le i j)
  have hS_meas : MeasurableSet {x : ℝ | Rk < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hrow : ∀ i : Fin (p k),
      P {ω | 6 ≤ (Finset.univ.filter fun j : Fin (n k) ↦ Rk < |Z k ω i j|).card} ≤
        ((n k : ℕ) : ℝ≥0∞) ^ 6 * (ENNReal.ofReal (M₄ / Rk ^ 4)) ^ 6 := by
    intro i
    have hind_row : iIndepFun (fun j : Fin (n k) ↦ fun ω ↦ Z k ω i j) P :=
      (hZ k).iIndepFun.precomp (g := fun j : Fin (n k) ↦ (i, j))
        (fun _ _ h ↦ congrArg Prod.snd h)
    simpa [Fintype.card_fin] using
      measure_card_filter_ge_le (fun j ↦ (hZ k).aemeasurable_entry i j) hind_row hS_meas
        (fun j ↦ hq i j) 6
  have hcol : ∀ j : Fin (n k),
      P {ω | 6 ≤ (Finset.univ.filter fun i : Fin (p k) ↦ Rk < |Z k ω i j|).card} ≤
        ((p k : ℕ) : ℝ≥0∞) ^ 6 * (ENNReal.ofReal (M₄ / Rk ^ 4)) ^ 6 := by
    intro j
    have hind_col : iIndepFun (fun i : Fin (p k) ↦ fun ω ↦ Z k ω i j) P :=
      (hZ k).iIndepFun.precomp (g := fun i : Fin (p k) ↦ (i, j))
        (fun _ _ h ↦ congrArg Prod.fst h)
    simpa [Fintype.card_fin] using
      measure_card_filter_ge_le (fun i ↦ (hZ k).aemeasurable_entry i j) hind_col hS_meas
        (fun i ↦ hq i j) 6
  have hpow_ofReal : (ENNReal.ofReal (M₄ / Rk ^ 4)) ^ 6 =
      ENNReal.ofReal (M₄ ^ 6 / (n k : ℝ) ^ 8) := by
    rw [← ENNReal.ofReal_pow (by positivity), div_pow, hR24]
  calc
    (∑ i : Fin (p k), P {ω | 6 ≤ (Finset.univ.filter fun j : Fin (n k) ↦
          Rk < |Z k ω i j|).card}) +
        (∑ j : Fin (n k), P {ω | 6 ≤ (Finset.univ.filter fun i : Fin (p k) ↦
          Rk < |Z k ω i j|).card})
        ≤ (∑ _i : Fin (p k), ((n k : ℕ) : ℝ≥0∞) ^ 6 *
            ENNReal.ofReal (M₄ ^ 6 / (n k : ℝ) ^ 8)) +
          (∑ _j : Fin (n k), ((p k : ℕ) : ℝ≥0∞) ^ 6 *
            ENNReal.ofReal (M₄ ^ 6 / (n k : ℝ) ^ 8)) := by
          rw [← hpow_ofReal]
          exact add_le_add (Finset.sum_le_sum fun i _ ↦ hrow i)
            (Finset.sum_le_sum fun j _ ↦ hcol j)
    _ = ENNReal.ofReal (((p k : ℝ) * (n k : ℝ) ^ 6 + (n k : ℝ) * (p k : ℝ) ^ 6) *
          (M₄ ^ 6 / (n k : ℝ) ^ 8)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, ← mul_assoc, ← add_mul,
            ← ENNReal.ofReal_natCast (p k), ← ENNReal.ofReal_natCast (n k),
            ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (((p k : ℝ) / (n k : ℝ) + ((p k : ℝ) / (n k : ℝ)) ^ 6) *
          M₄ ^ 6 / (n k : ℝ)) := by
          congr 1
          field_simp [hnk_pos.ne']

private lemma integral_truncEntry_sub_rescale_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {R M₄ : ℝ} (hM4_nn : 0 ≤ M₄)
    {Z : Ω → Matrix (Fin p) (Fin n) ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M₄)
    (hR2 : 2 ≤ R) (hdef_le : M₄ / R ^ 2 + (M₄ / R ^ 3) ^ 2 ≤ (1 : ℝ) / 20)
    (i : Fin p) (j : Fin n) :
    Integrable (fun ω ↦ (truncEntry R (fun ω' ↦ Z ω' i j) ω -
        truncRescaleMatrix P R Z (Z ω) i j) ^ 2) P ∧
    ∫ ω, (truncEntry R (fun ω' ↦ Z ω' i j) ω -
        truncRescaleMatrix P R Z (Z ω) i j) ^ 2 ∂P ≤
      16 * (M₄ + M₄ ^ 2) ^ 2 / R ^ 4 := by
  have hR_pos : 0 < R := by linarith
  have hμ_bd : |truncMean P R (fun ω ↦ Z ω i j)| ≤ M₄ / R ^ 3 :=
    abs_integral_trunc_le (hZ.integrable_entry i j) (hZ.integral_entry i j)
      (hZ.integrable_pow_four_entry i j) hR_pos (hZ.integral_pow_four_entry_le i j)
  have hv_def := truncVar_deficit hR_pos (hZ.aemeasurable_entry i j) (hZ.integrable_entry i j)
    (hZ.integral_entry i j) (hZ.integral_sq_entry i j) (hZ.integrable_pow_four_entry i j)
    (hZ.integral_pow_four_entry_le i j)
  have hv_ge : (19 : ℝ) / 20 ≤ truncVar P R (fun ω ↦ Z ω i j) := by linarith [hv_def.2]
  have hv_le1 : truncVar P R (fun ω ↦ Z ω i j) ≤ 1 := by linarith [hv_def.1]
  have hσ_eq : truncStd P R (fun ω ↦ Z ω i j) =
      Real.sqrt (truncVar P R (fun ω ↦ Z ω i j)) := by
    dsimp only [truncStd]; exact ite_eq_left (by linarith)
  have hσ_ge : (1 : ℝ) / 2 ≤ truncStd P R (fun ω ↦ Z ω i j) := by
    rw [hσ_eq]
    refine (show (1 / 2 : ℝ) ≤ Real.sqrt (19 / 20) by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num).trans (Real.sqrt_le_sqrt hv_ge)
  have hσ_le1 : truncStd P R (fun ω ↦ Z ω i j) ≤ 1 := by
    rw [hσ_eq]; exact Real.sqrt_le_one.mpr hv_le1
  have hσp : 0 < truncStd P R (fun ω ↦ Z ω i j) := by linarith
  have hφ_apply : ∀ ω, truncRescaleMatrix P R Z (Z ω) i j =
      (truncEntry R (fun ω' ↦ Z ω' i j) ω - truncMean P R (fun ω' ↦ Z ω' i j)) /
        truncStd P R (fun ω' ↦ Z ω' i j) := fun _ ↦ rfl
  have ht_aem : AEMeasurable (truncEntry R (fun ω ↦ Z ω i j)) P :=
    (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id measurable_const).comp_aemeasurable (hZ.aemeasurable_entry i j)
  have hW_aem : AEMeasurable (fun ω ↦ truncRescaleMatrix P R Z (Z ω) i j) P :=
    (measurable_truncRescaleScalar _ _ _).comp_aemeasurable (hZ.aemeasurable_entry i j)
  have hentry_int : Integrable (fun ω ↦ (truncEntry R (fun ω' ↦ Z ω' i j) ω -
      truncRescaleMatrix P R Z (Z ω) i j) ^ 2) P := by
    have hbdd : ∀ ω, |(truncEntry R (fun ω' ↦ Z ω' i j) ω -
        truncRescaleMatrix P R Z (Z ω) i j) ^ 2| ≤
        (5 * R + |truncMean P R (fun ω ↦ Z ω i j)| / truncStd P R (fun ω ↦ Z ω i j)) ^ 2 := by
      intro ω
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have ht : |truncEntry R (fun ω' ↦ Z ω' i j) ω| ≤ R := by
        dsimp only [truncEntry]; split_ifs with h
        · exact h
        · rw [abs_zero]; exact hR_pos.le
      have hW : |truncRescaleMatrix P R Z (Z ω) i j| ≤
          2 * R + |truncMean P R (fun ω ↦ Z ω i j)| / truncStd P R (fun ω ↦ Z ω i j) := by
        rw [hφ_apply, abs_div, abs_of_pos hσp]
        calc
          |truncEntry R (fun ω' ↦ Z ω' i j) ω - truncMean P R (fun ω ↦ Z ω i j)| /
              truncStd P R (fun ω ↦ Z ω i j)
              ≤ (|truncEntry R (fun ω' ↦ Z ω' i j) ω| + |truncMean P R (fun ω ↦ Z ω i j)|) /
                  truncStd P R (fun ω ↦ Z ω i j) :=
                div_le_div_of_nonneg_right (abs_sub _ _) hσp.le
          _ = |truncEntry R (fun ω' ↦ Z ω' i j) ω| / truncStd P R (fun ω ↦ Z ω i j) +
                |truncMean P R (fun ω ↦ Z ω i j)| / truncStd P R (fun ω ↦ Z ω i j) :=
              add_div _ _ _
          _ ≤ 2 * R + |truncMean P R (fun ω ↦ Z ω i j)| / truncStd P R (fun ω ↦ Z ω i j) := by
              gcongr
              rw [div_le_iff₀ hσp]; nlinarith
      exact (abs_sub _ _).trans (by linarith)
    exact (integrable_const _).mono' ((ht_aem.sub hW_aem).pow_const 2).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hbdd ω)
  refine ⟨hentry_int, ?_⟩
  set μij := truncMean P R (fun ω ↦ Z ω i j)
  set σij := truncStd P R (fun ω ↦ Z ω i j)
  set vij := truncVar P R (fun ω ↦ Z ω i j)
  have hpw : ∀ ω, (truncEntry R (fun ω' ↦ Z ω' i j) ω -
      truncRescaleMatrix P R Z (Z ω) i j) ^ 2 ≤
      2 * (1 - σij⁻¹) ^ 2 * truncEntry R (fun ω' ↦ Z ω' i j) ω ^ 2 +
        2 * (μij / σij) ^ 2 := fun ω ↦ by
    have heq : truncEntry R (fun ω' ↦ Z ω' i j) ω - truncRescaleMatrix P R Z (Z ω) i j =
        (1 - σij⁻¹) * truncEntry R (fun ω' ↦ Z ω' i j) ω + μij / σij := by
      rw [hφ_apply]; field_simp [hσp.ne']; ring
    rw [heq]
    nlinarith [sq_nonneg ((1 - σij⁻¹) * truncEntry R (fun ω' ↦ Z ω' i j) ω - μij / σij)]
  have ht_sq_int : Integrable (fun ω ↦ truncEntry R (fun ω' ↦ Z ω' i j) ω ^ 2) P :=
    (integrable_const (R ^ 2)).mono' (ht_aem.pow_const 2).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        dsimp only [truncEntry]; split_ifs with h
        · exact pow_le_pow_left₀ (abs_nonneg _) h 2
        · simp [sq_nonneg])
  have ht_sq_le1 : ∫ ω, truncEntry R (fun ω' ↦ Z ω' i j) ω ^ 2 ∂P ≤ 1 := by
    dsimp only [truncEntry]
    linarith [(one_sub_integral_trunc_sq_le (hZ.integrable_entry i j)
      (hZ.integral_sq_entry i j) (hZ.integrable_pow_four_entry i j) hR_pos
      (hZ.integral_pow_four_entry_le i j)).1]
  have hσ_diff : |1 - σij⁻¹| ≤ 2 * (1 - vij) := by
    have h1 : 0 ≤ σij⁻¹ - 1 := by rw [sub_nonneg, one_le_inv₀ hσp]; exact hσ_le1
    rw [abs_sub_comm, abs_of_nonneg h1]
    have h2 : 1 - vij = (1 - σij) * (1 + σij) := by
      rw [show σij = Real.sqrt vij from hσ_eq]
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ vij)]
    have h3 : 1 - σij ≤ 1 - vij := by nlinarith
    have h4 : σij⁻¹ - 1 = (1 - σij) / σij := by field_simp [hσp.ne']
    rw [h4, div_le_iff₀ hσp]
    nlinarith
  have hdef_R2 : 1 - vij ≤ (M₄ + M₄ ^ 2) / R ^ 2 := by
    have h1 := hv_def.2
    have hR4_ge : R ^ 2 ≤ R ^ 6 := pow_le_pow_right₀ (by linarith : 1 ≤ R) (by norm_num)
    have hsq : (M₄ / R ^ 3) ^ 2 ≤ M₄ ^ 2 / R ^ 2 := by
      rw [div_pow, show (R ^ 3) ^ 2 = R ^ 6 by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg M₄) (sq_pos_of_pos hR_pos) hR4_ge
    linarith [add_div M₄ (M₄ ^ 2) (R ^ 2)]
  have hterm1 : (1 - σij⁻¹) ^ 2 ≤ 4 * (M₄ + M₄ ^ 2) ^ 2 / R ^ 4 := by
    rw [← sq_abs (1 - σij⁻¹)]
    have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (hσ_diff.trans (mul_le_mul_of_nonneg_left hdef_R2 zero_le_two)) 2
    refine h1.trans_eq ?_; ring
  have hterm2 : (μij / σij) ^ 2 ≤ 4 * (M₄ + M₄ ^ 2) ^ 2 / R ^ 4 := by
    have h1 : |μij / σij| ≤ 2 * (M₄ / R ^ 3) := by
      rw [abs_div, abs_of_pos hσp, div_le_iff₀ hσp]
      have hq_nn : 0 ≤ M₄ / R ^ 3 := div_nonneg hM4_nn (pow_nonneg hR_pos.le 3)
      nlinarith [hμ_bd, hσ_ge]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    have hR6_ge : R ^ 4 ≤ R ^ 6 := pow_le_pow_right₀ (by linarith : 1 ≤ R) (by norm_num)
    have hM_le : M₄ ^ 2 ≤ (M₄ + M₄ ^ 2) ^ 2 := by nlinarith [sq_nonneg M₄]
    have h3 : (2 * (M₄ / R ^ 3)) ^ 2 = 4 * M₄ ^ 2 / R ^ 6 := by ring
    rw [h3] at h2
    exact h2.trans (div_le_div₀ (by positivity) (by nlinarith) (pow_pos hR_pos 4) hR6_ge)
  calc
    ∫ ω, (truncEntry R (fun ω' ↦ Z ω' i j) ω - truncRescaleMatrix P R Z (Z ω) i j) ^ 2 ∂P
        ≤ ∫ ω, (2 * (1 - σij⁻¹) ^ 2 * truncEntry R (fun ω' ↦ Z ω' i j) ω ^ 2 +
            2 * (μij / σij) ^ 2) ∂P :=
          integral_mono hentry_int ((ht_sq_int.const_mul _).add (integrable_const _)) hpw
    _ = 2 * (1 - σij⁻¹) ^ 2 * (∫ ω, truncEntry R (fun ω' ↦ Z ω' i j) ω ^ 2 ∂P) +
          2 * (μij / σij) ^ 2 := by
          rw [integral_add (ht_sq_int.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
    _ ≤ 2 * (1 - σij⁻¹) ^ 2 * 1 + 2 * (μij / σij) ^ 2 := by gcongr
    _ ≤ 2 * (4 * (M₄ + M₄ ^ 2) ^ 2 / R ^ 4) + 2 * (4 * (M₄ + M₄ ^ 2) ^ 2 / R ^ 4) := by linarith
    _ = 16 * (M₄ + M₄ ^ 2) ^ 2 / R ^ 4 := by ring

private lemma tendsto_truncRescale_l2_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c M₄ ε : ℝ} (hM4_nn : 0 ≤ M₄) (hε : 0 < ε)
    (hS : IsMarchenkoPasturSchedule p n c)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hev : ∀ᶠ k in atTop,
      2 ≤ (n k : ℝ) ^ ((1 : ℝ) / 3) ∧
      M₄ / ((n k : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 + (M₄ / ((n k : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) ^ 2 ≤
        (1 : ℝ) / 20) :
    Tendsto (fun k ↦
      P {ω | ε / 2 ≤ ‖((Real.sqrt (n k) : ℝ)⁻¹ •
        (Matrix.of (fun i j ↦ truncEntry ((n k : ℝ) ^ ((1 : ℝ) / 3))
          (fun ω' ↦ Z k ω' i j) ω) -
          truncRescaleMatrix P ((n k : ℝ) ^ ((1 : ℝ) / 3)) (Z k) (Z k ω)))‖})
      atTop (𝓝 0) := by
  have hF_bd : Tendsto (fun k ↦ ENNReal.ofReal (
      ((p k : ℝ) / (n k : ℝ)) * (16 * (M₄ + M₄ ^ 2) ^ 2 / (n k : ℝ) ^ ((1 : ℝ) / 3)) /
      (ε / 2) ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦
        ((p k : ℝ) / (n k : ℝ)) * (16 * (M₄ + M₄ ^ 2) ^ 2 / (n k : ℝ) ^ ((1 : ℝ) / 3)) /
        (ε / 2) ^ 2) atTop (𝓝 ((c * 0) / (ε / 2) ^ 2)) :=
      (hS.tendsto_aspectRatio.mul (tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by positivity)).comp
          (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)))).div_const _
    simpa using ENNReal.tendsto_ofReal h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF_bd
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hev] with k ⟨hR2, hdef_le⟩
  set Rk : ℝ := (n k : ℝ) ^ ((1 : ℝ) / 3)
  have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hS.sampleSize_pos k)
  let Ztr (ω : Ω) : Matrix (Fin (p k)) (Fin (n k)) ℝ :=
    Matrix.of fun i j ↦ truncEntry Rk (fun ω' ↦ Z k ω' i j) ω
  let Fsq (ω : Ω) : ℝ :=
    (n k : ℝ)⁻¹ * ∑ i : Fin (p k), ∑ j : Fin (n k),
      (truncEntry Rk (fun ω' ↦ Z k ω' i j) ω - truncRescaleMatrix P Rk (Z k) (Z k ω) i j) ^ 2
  have hFsq_ge : ∀ ω, ‖((Real.sqrt (n k) : ℝ)⁻¹ •
      (Ztr ω - truncRescaleMatrix P Rk (Z k) (Z k ω)))‖ ^ 2 ≤ Fsq ω := fun ω ↦ by
    have h1 := Matrix.l2_opNorm_le_sqrt_sum_sq
      ((Real.sqrt (n k) : ℝ)⁻¹ • (Ztr ω - truncRescaleMatrix P Rk (Z k) (Z k ω)))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hnn : 0 ≤ ∑ i : Fin (p k), ∑ j : Fin (n k),
        (((Real.sqrt (n k) : ℝ)⁻¹ •
          (Ztr ω - truncRescaleMatrix P Rk (Z k) (Z k ω))) i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.sq_sqrt hnn] at h2
    refine h2.trans_eq ?_
    dsimp only [Fsq, Ztr]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul, mul_pow,
      inv_pow, Real.sq_sqrt hnk_pos.le]
  have hentry := fun i j ↦
    integral_truncEntry_sub_rescale_sq_le hM4_nn (hZ k) hR2 hdef_le i j
  have hFsq_int : Integrable Fsq P :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hentry i j).1).const_mul _
  have hR4 : Rk ^ 4 = (n k : ℝ) * (n k : ℝ) ^ ((1 : ℝ) / 3) := by
    dsimp only [Rk]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnk_pos.le,
      show ((1 : ℝ) / 3) * (4 : ℕ) = 1 + (1 : ℝ) / 3 by norm_num,
      Real.rpow_add hnk_pos, Real.rpow_one]
  have hFsq_exp : ∫ ω, Fsq ω ∂P ≤
      ((p k : ℝ) / (n k : ℝ)) * (16 * (M₄ + M₄ ^ 2) ^ 2 / (n k : ℝ) ^ ((1 : ℝ) / 3)) := by
    dsimp only [Fsq]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hentry i j).1]
    simp_rw [integral_finsetSum _ fun j _ ↦ (hentry _ j).1]
    calc
      (n k : ℝ)⁻¹ * ∑ i : Fin (p k), ∑ j : Fin (n k),
          ∫ ω, (truncEntry Rk (fun ω' ↦ Z k ω' i j) ω -
            truncRescaleMatrix P Rk (Z k) (Z k ω) i j) ^ 2 ∂P
          ≤ (n k : ℝ)⁻¹ * ∑ _i : Fin (p k), ∑ _j : Fin (n k),
              16 * (M₄ + M₄ ^ 2) ^ 2 / Rk ^ 4 := by
            gcongr with i _ j _
            exact (hentry i j).2
      _ = (n k : ℝ)⁻¹ * ((p k : ℝ) * ((n k : ℝ) * (16 * (M₄ + M₄ ^ 2) ^ 2 / Rk ^ 4))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((p k : ℝ) / (n k : ℝ)) * (16 * (M₄ + M₄ ^ 2) ^ 2 / (n k : ℝ) ^ ((1 : ℝ) / 3)) := by
            rw [hR4]; field_simp [hnk_pos.ne', (Real.rpow_pos_of_pos hnk_pos _).ne']
  have hsub : {ω | ε / 2 ≤ ‖((Real.sqrt (n k) : ℝ)⁻¹ •
      (Ztr ω - truncRescaleMatrix P Rk (Z k) (Z k ω)))‖} ⊆
      {ω | (ε / 2) ^ 2 ≤ Fsq ω} := fun ω hω ↦
    (pow_le_pow_left₀ (by positivity) hω 2).trans (hFsq_ge ω)
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ by
    dsimp only [Fsq]; positivity) hFsq_int ((ε / 2) ^ 2)
  have hreal : P.real {ω | (ε / 2) ^ 2 ≤ Fsq ω} ≤
      ((p k : ℝ) / (n k : ℝ)) * (16 * (M₄ + M₄ ^ 2) ^ 2 / (n k : ℝ) ^ ((1 : ℝ) / 3)) /
      (ε / 2) ^ 2 := by
    rw [le_div_iff₀' (by positivity)]
    exact hmk.trans hFsq_exp
  calc
    P {ω | ε / 2 ≤ ‖((Real.sqrt (n k) : ℝ)⁻¹ •
        (Ztr ω - truncRescaleMatrix P Rk (Z k) (Z k ω)))‖}
        ≤ P {ω | (ε / 2) ^ 2 ≤ Fsq ω} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | (ε / 2) ^ 2 ≤ Fsq ω}) :=
          (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- **Bai–Yin three-way truncation and rescaling**: for any standardized fourth-moment array
sequence `Z k` along a Marchenko–Pastur schedule `(p, n, c)` satisfying uniform fourth-moment
integrability (`HasUniformFourthMomentIntegrability`), there exist deterministic entrywise
measurable maps `φ k : Matrix (Fin (p k)) (Fin (n k)) ℝ → Matrix (Fin (p k)) (Fin (n k)) ℝ` such
that:
1. Eventually `W k ω := φ k (Z k ω)` is a `4 * (n k)^(1/3)`-bounded standardized array with fourth
   moment bound `2 * M₄`;
2. `‖(√(n k))⁻¹ • (Z k - W k)‖ → 0` in probability (`TendstoInMeasure`).

Crucially, because `W k ω = φ k (Z k ω)` is a measurable deterministic function of `Z k ω`, any
random matrix `T k` independent of `Z k` is automatically independent of `W k`. -/
theorem exists_truncRescale_approximation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    (hUI : HasUniformFourthMomentIntegrability Z P) :
    ∃ φ : ∀ k, Matrix (Fin (p k)) (Fin (n k)) ℝ → Matrix (Fin (p k)) (Fin (n k)) ℝ,
      (∀ k, Measurable (φ k)) ∧
      (∀ᶠ k in atTop,
        IsBoundedStandardizedArray (fun ω ↦ φ k (Z k ω)) P (4 * (n k : ℝ) ^ ((1 : ℝ) / 3))
          (2 * M₄)) ∧
      TendstoInMeasure P
        (fun k ω ↦ ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - φ k (Z k ω)))‖)
        atTop (fun _ ↦ (0 : ℝ)) := by
  have hM4_nn : 0 ≤ M₄ :=
    (integral_nonneg fun ω ↦ by positivity).trans
      ((hZ 0).integral_pow_four_entry_le ⟨0, hS.featureDim_pos 0⟩ ⟨0, hS.sampleSize_pos 0⟩)
  let R (k : ℕ) : ℝ := (n k : ℝ) ^ ((1 : ℝ) / 3)
  have hR_tendsto : Tendsto R atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp
      (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
  let φ (k : ℕ) : Matrix (Fin (p k)) (Fin (n k)) ℝ → Matrix (Fin (p k)) (Fin (n k)) ℝ :=
    truncRescaleMatrix P (R k) (Z k)
  have hev_R : ∀ᶠ k in atTop,
      2 ≤ R k ∧ M₄ / R k ^ 3 ≤ R k ∧
      M₄ / R k ^ 2 + (M₄ / R k ^ 3) ^ 2 ≤ (1 : ℝ) / 20 ∧
      M₄ / R k ^ 3 ≤ min (1 / 100) (M₄ / 200) := by
    have h1 := hR_tendsto.eventually_ge_atTop
      (max 2 (max (100 * M₄ + 1) (max (200 : ℝ) (40 * M₄ + 1))))
    filter_upwards [h1] with k hk
    have hR2 : 2 ≤ R k := (le_max_left _ _).trans hk
    have hR100 : 100 * M₄ + 1 ≤ R k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    have hR200 : (200 : ℝ) ≤ R k :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk
    have hR_pos' : 0 < R k := by linarith
    have hR2_ge : R k ≤ R k ^ 2 := by nlinarith
    have hR3_ge : R k ^ 2 ≤ R k ^ 3 := by nlinarith
    have hμ_le100 : M₄ / R k ^ 3 ≤ 1 / 100 := by
      rw [div_le_iff₀ (pow_pos hR_pos' 3)]; nlinarith
    have hμ_leM : M₄ / R k ^ 3 ≤ M₄ / 200 := by
      rw [div_le_div_iff₀ (pow_pos hR_pos' 3) (by norm_num)]; nlinarith
    have hsq_le : M₄ / R k ^ 2 ≤ 1 / 100 := by
      rw [div_le_iff₀ (sq_pos_of_pos hR_pos')]; nlinarith
    refine ⟨hR2, by linarith, ?_, le_min hμ_le100 hμ_leM⟩
    have : (M₄ / R k ^ 3) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hμ_le100 2
    linarith
  have hW_std : ∀ᶠ k in atTop,
      IsBoundedStandardizedArray (fun ω ↦ φ k (Z k ω)) P (4 * R k) (2 * M₄) := by
    filter_upwards [hev_R] with k ⟨hR2, hμ_leR, hdef_le, hμ_tiny⟩
    exact isBoundedStandardizedArray_truncRescaleMatrix (hZ k) hR2 hμ_leR hdef_le hμ_tiny
  obtain ⟨δ, hδ_pos, hδ_zero, hδ_gt, hZ3_zero⟩ :=
    exists_slow_cutoff_sequence hS (fun k i j ↦ (hZ k).aemeasurable_entry i j) hUI
  refine ⟨φ, fun k ↦ measurable_truncRescaleMatrix P (R k) (Z k), hW_std, ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hB_zero := tendsto_sparse_exceedances_zero hM4_nn hS hZ
  have hC_zero := tendsto_truncRescale_l2_zero hM4_nn hε hS hZ
    (hev_R.mono fun _ h ↦ ⟨h.1, h.2.2.1⟩)
  have hδ_small : ∀ᶠ k in atTop, 6 * δ k < ε / 2 := by
    have h0 : Tendsto (fun k ↦ 6 * δ k) atTop (𝓝 (6 * 0)) := hδ_zero.const_mul 6
    rw [mul_zero] at h0
    filter_upwards [Metric.tendsto_nhds.mp h0 (ε / 2) (half_pos hε)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (by norm_num) (hδ_pos k))] at hk
    exact hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hZ3_zero.add hB_zero).add hC_zero)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hδ_small, hδ_gt] with k h6δ _
  have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hS.sampleSize_pos k)
  let Ztr (ω : Ω) : Matrix (Fin (p k)) (Fin (n k)) ℝ :=
    Matrix.of fun i j ↦ truncEntry (R k) (fun ω' ↦ Z k ω' i j) ω
  set E1 : Set Ω := ⋃ i : Fin (p k), ⋃ j : Fin (n k),
    {ω | δ k * Real.sqrt (n k) < |Z k ω i j|}
  set E2r : Set Ω := ⋃ i : Fin (p k),
    {ω | 6 ≤ (Finset.univ.filter fun j : Fin (n k) ↦ R k < |Z k ω i j|).card}
  set E2c : Set Ω := ⋃ j : Fin (n k),
    {ω | 6 ≤ (Finset.univ.filter fun i : Fin (p k) ↦ R k < |Z k ω i j|).card}
  set E3 : Set Ω :=
    {ω | ε / 2 ≤ ‖((Real.sqrt (n k) : ℝ)⁻¹ • (Ztr ω - φ k (Z k ω)))‖}
  have hsub : {ω | ε ≤ ‖‖((Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - φ k (Z k ω)))‖ - 0‖} ⊆
      (E1 ∪ (E2r ∪ E2c)) ∪ E3 := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨h1, h2r, h2c⟩, h3⟩
    simp only [E1, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at h1
    simp only [E2r, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at h2r
    simp only [E2c, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at h2c
    simp only [E3, Set.mem_ofPred_eq, not_le] at h3
    set D : Matrix (Fin (p k)) (Fin (n k)) ℝ :=
      (Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - Ztr ω)
    have hD_abs : ∀ i j, |D i j| ≤ δ k := fun i j ↦ by
      dsimp only [D, Ztr, truncEntry]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul, abs_mul,
        abs_inv, abs_of_pos (Real.sqrt_pos.mpr hnk_pos)]
      split_ifs with h
      · rw [sub_self, abs_zero, mul_zero]; exact (hδ_pos k).le
      · rw [sub_zero, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hnk_pos), mul_comm]
        exact h1 i j
    have hD_row : ∀ i, (Finset.univ.filter fun j ↦ D i j ≠ 0).card ≤ 5 := fun i ↦ by
      have hsub_f : (Finset.univ.filter fun j : Fin (n k) ↦ D i j ≠ 0) ⊆
          (Finset.univ.filter fun j : Fin (n k) ↦ R k < |Z k ω i j|) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hle; push Not at hle; apply hj; simp [D, Ztr, truncEntry, hle]
      exact (Finset.card_le_card hsub_f).trans (Nat.lt_succ_iff.mp (h2r i))
    have hD_col : ∀ j, (Finset.univ.filter fun i ↦ D i j ≠ 0).card ≤ 5 := fun j ↦ by
      have hsub_f : (Finset.univ.filter fun i : Fin (p k) ↦ D i j ≠ 0) ⊆
          (Finset.univ.filter fun i : Fin (p k) ↦ R k < |Z k ω i j|) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hle; push Not at hle; apply hi; simp [D, Ztr, truncEntry, hle]
      exact (Finset.card_le_card hsub_f).trans (Nat.lt_succ_iff.mp (h2c j))
    have hD_norm : ‖D‖ ≤ 5 * δ k := by
      simpa using Matrix.l2_opNorm_le_of_sparse_entries D (hδ_pos k).le hD_abs hD_row hD_col
    have hsplit : (Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - φ k (Z k ω)) =
        D + (Real.sqrt (n k) : ℝ)⁻¹ • (Ztr ω - φ k (Z k ω)) := by
      dsimp only [D]; rw [← smul_add, sub_add_sub_cancel]
    have htot : ‖(Real.sqrt (n k) : ℝ)⁻¹ • (Z k ω - φ k (Z k ω))‖ < ε := by
      rw [hsplit]
      calc
        ‖D + (Real.sqrt (n k) : ℝ)⁻¹ • (Ztr ω - φ k (Z k ω))‖
            ≤ ‖D‖ + ‖(Real.sqrt (n k) : ℝ)⁻¹ • (Ztr ω - φ k (Z k ω))‖ := norm_add_le _ _
        _ < 5 * δ k + ε / 2 := add_lt_add_of_le_of_lt hD_norm h3
        _ < ε := by linarith [hδ_pos k]
    simp only [Set.mem_ofPred_eq, sub_zero, norm_norm] at hω
    exact htot.not_ge hω
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans (add_le_add ?_ (le_of_eq (by simp [E3, Ztr, R, φ, one_div])))
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measure_iUnion_fintype_le P _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact measure_iUnion_fintype_le P _
  · refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · simpa [E2r, R, one_div] using measure_iUnion_fintype_le P (fun i : Fin (p k) ↦
        {ω | 6 ≤ (Finset.univ.filter fun j : Fin (n k) ↦ R k < |Z k ω i j|).card})
    · simpa [E2c, R, one_div] using measure_iUnion_fintype_le P (fun j : Fin (n k) ↦
        {ω | 6 ≤ (Finset.univ.filter fun i : Fin (p k) ↦ R k < |Z k ω i j|).card})

end TruncationHelpers

end ProbabilityTheory

