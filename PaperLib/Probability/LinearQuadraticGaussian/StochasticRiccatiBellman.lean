module

public import PaperLib.Probability.LinearQuadraticGaussian.StochasticRiccati

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Bellman–Kalaba Monotone Policy Iteration for Stochastic Riccati ODEs

This module provides matrix trace/coercivity bounds and the Bellman–Kalaba monotone policy
iteration convergence engine (`exists_stochRiccati_of_uniformHessian`) under standard Lean axioms
for continuous-time Carathéodory stochastic Riccati differential equations.

## Main declarations

- `ProbabilityTheory.abs_entry_le_trace_of_posSemidef`,
  `ProbabilityTheory.linfty_opNorm_le_of_nonneg_le`,
  `ProbabilityTheory.posDef_continuousOn_exists_smul_one_le`
- `ProbabilityTheory.closedLoop_data_meas_bdd`
- `ProbabilityTheory.exists_stochRiccati_of_uniformHessian`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability ODE
open scoped NNReal ENNReal Topology Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### 1. Matrix Trace, Norm, and Coercivity Helpers -/

section MatrixTraceAndCoercivityBounds

open scoped Matrix.Norms.Operator

/-- Entrywise bound on any positive-semidefinite real matrix by its trace:
`|M i j| ≤ M.trace`. -/
theorem abs_entry_le_trace_of_posSemidef {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (i j : n) : |M i j| ≤ M.trace := by
  classical
  have hdiag (k : n) : 0 ≤ M k k := by
    have := hM.dotProduct_mulVec_nonneg (Pi.single k 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
  have hsum_ij : M i i + M j j ≤ 2 * M.trace := by
    have h1 : M i i ≤ M.trace :=
      Finset.single_le_sum (fun k _ ↦ hdiag k) (Finset.mem_univ i)
    have h2 : M j j ≤ M.trace :=
      Finset.single_le_sum (fun k _ ↦ hdiag k) (Finset.mem_univ j)
    linarith
  have hplus := hM.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hminus := hM.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
    Matrix.mulVec_add, Matrix.mulVec_sub] at hplus hminus
  have hsingle (A : Matrix n n ℝ) (a b : n) :
      (Pi.single a (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single b 1) = A a b := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hsingle M i i, hsingle M i j, hsingle M j i, hsingle M j j,
    show M j i = M i j from by simpa using (hM.isHermitian).apply i j] at hplus hminus
  rw [abs_le]
  constructor <;> linarith

/-- `L∞` operator norm bound on `M` from `0 ≤ M ≤ B`: `‖M‖ ≤ card n * B.trace`. -/
theorem linfty_opNorm_le_of_nonneg_le {n : Type*} [Fintype n]
    {M B : Matrix n n ℝ} (hM : 0 ≤ M) (hle : M ≤ B) :
    ‖M‖ ≤ (Fintype.card n : ℝ) * B.trace := by
  have hM_psd : M.PosSemidef := by simpa only [sub_zero] using Matrix.le_iff.mp hM
  have hdiff_psd : (B - M).PosSemidef := Matrix.le_iff.mp hle
  have htr : M.trace ≤ B.trace := by
    have h0 : 0 ≤ (B - M).trace := Finset.sum_nonneg fun k _ ↦ by
      simpa using hdiff_psd.diag_nonneg (i := k)
    simpa [Matrix.trace_sub, sub_nonneg] using h0
  have hBtr_nn : 0 ≤ B.trace := by
    by_cases hn : Nonempty n
    · exact (abs_nonneg (M (Classical.arbitrary _) (Classical.arbitrary _))).trans
        ((abs_entry_le_trace_of_posSemidef hM_psd _ _).trans htr)
    · rw [not_nonempty_iff] at hn; simp [Matrix.trace]
  have hb : 0 ≤ (Fintype.card n : ℝ) * B.trace := mul_nonneg (Nat.cast_nonneg _) hBtr_nn
  rw [Matrix.linfty_opNorm_def]
  have hrow (i : n) : ∑ j : n, ‖M i j‖ ≤ (Fintype.card n : ℝ) * B.trace :=
    (Finset.sum_le_sum fun j _ ↦ by
      simpa only [Real.norm_eq_abs] using (abs_entry_le_trace_of_posSemidef hM_psd i j).trans htr
    ).trans_eq (by simp)
  have hnn : (Finset.univ.sup fun i : n ↦ ∑ j : n, ‖M i j‖₊) ≤
      Real.toNNReal ((Fintype.card n : ℝ) * B.trace) :=
    Finset.sup_le fun i _ ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hb]; push_cast; exact hrow i
  exact (NNReal.coe_le_coe.mpr hnn).trans_eq (Real.coe_toNNReal _ hb)

/-- On a compact interval `[a, b]`, any continuous positive-definite matrix curve `R` satisfies
a uniform Loewner lower bound `δ • 1 ≤ R t` (`0 < δ`). -/
theorem posDef_continuousOn_exists_smul_one_le {q : Type*} [Finite q] [DecidableEq q]
    {R : ℝ → Matrix q q ℝ} {a b : ℝ} (hab : a ≤ b) (hR_cont : ContinuousOn R (Set.Icc a b))
    (hR_pd : ∀ t ∈ Set.Icc a b, (R t).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc a b, δ • (1 : Matrix q q ℝ) ≤ R t := by
  have := Fintype.ofFinite q
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Set.Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  have hcont_sub : Continuous (fun t : Set.Icc a b ↦ R t.1) :=
    continuousOn_iff_continuous_domRestrict.mp hR_cont
  obtain ⟨δ, _, hδ, _, hbounds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (fun t : Set.Icc a b ↦ R t.1) hcont_sub
      (fun t ↦ hR_pd t.1 t.2)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr ((isHermitian_iff_isSymm.mp (hR_pd t ht).isHermitian).sub
      (Matrix.isSymm_one.smul δ))) fun x ↦ ?_
  have h1 := (hbounds ⟨t, ht⟩ (WithLp.toLp 2 x)).1
  have hnorm : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ q)‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  have hqf : (R t).toQuadraticForm' (WithLp.toLp 2 x) = x ⬝ᵥ (R t *ᵥ x) := by
    simp [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      mul_left_comm]
  rw [hnorm, hqf] at h1
  simpa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg] using h1

end MatrixTraceAndCoercivityBounds

/-! ### 2. Bellman–Kalaba Monotone Policy Iteration Engine -/

section BellmanKalabaEngine

open scoped Matrix.Norms.Operator

/-- Continuity of the `L∞` matrix operator norm along a continuous matrix family. -/
theorem continuousOn_linfty_opNorm_matrix {α r s : Type*} [TopologicalSpace α]
    [Fintype r] [Fintype s] {u : Set α} {M : α → Matrix r s ℝ}
    (hM : ContinuousOn M u) : ContinuousOn (fun t ↦ ‖M t‖) u := by
  classical
  have hrow (i : r) : ContinuousOn (fun t ↦ ∑ j : s, ‖M t i j‖₊) u :=
    Finset.univ.induction_on (by simp only [Finset.sum_empty]; exact continuousOn_const)
      fun a T ha ih ↦ by
        simp only [Finset.sum_insert ha]
        exact ((continuous_apply a).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hM)).nnNorm.add ih
  have hsup : ContinuousOn (fun t ↦ Finset.univ.sup fun i : r ↦ ∑ j : s, ‖M t i j‖₊) u :=
    Finset.univ.induction_on (by simp only [Finset.sup_empty]; exact continuousOn_const)
      fun a T _ ih ↦ by simp only [Finset.sup_insert]; exact (hrow a).sup ih
  simp_rw [Matrix.linfty_opNorm_def]
  exact continuous_subtype_val.comp_continuousOn hsup

/-- Measurability of the zero-extension outside `[a, b]` of a continuous matrix family. -/
theorem measurable_indicator_of_continuousOn_matrix {r s : Type*}
    {a b : ℝ} {P : ℝ → Matrix r s ℝ} (hP : ContinuousOn P (Set.Icc a b)) :
    Measurable (fun t : ℝ ↦ if t ∈ Set.Icc a b then P t else 0) := by
  classical
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  have hij : ContinuousOn (fun t ↦ P t i j) (Set.Icc a b) :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hP)
  have heq : (fun t : ℝ ↦ (if t ∈ Set.Icc a b then P t else 0) i j) =
      (Set.Icc a b).indicator (fun t ↦ P t i j) := by
    ext t; by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
  rw [heq]
  refine measurable_of_isClosed fun U hU ↦ ?_
  have h1 : IsClosed (Set.Icc a b ∩ (fun t ↦ P t i j) ⁻¹' U) :=
    hij.preimage_isClosed_of_isClosed isClosed_Icc hU
  have hpre : (Set.Icc a b).indicator (fun t ↦ P t i j) ⁻¹' U =
      (Set.Icc a b ∩ (fun t ↦ P t i j) ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then (Set.Icc a b)ᶜ else ∅) := by
    ext x; by_cases hx : x ∈ Set.Icc a b <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
  rw [hpre]
  exact h1.measurableSet.union (by split_ifs <;> simp [measurableSet_Icc])

private lemma measurable_matrix_inv {q : Type*} [Fintype q] [DecidableEq q]
    {M : ℝ → Matrix q q ℝ} (hM : Measurable M) :
    Measurable (fun t ↦ (M t)⁻¹) := by
  have heq : (fun t ↦ (M t)⁻¹) = fun t ↦ (M t).det⁻¹ • (M t).adjugate := by
    ext t i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  have hdet : Measurable (fun t ↦ (M t).det) := by
    simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact Finset.measurable_sum (Finset.univ : Finset (Equiv.Perm q)) fun σ _ ↦
      measurable_const.mul (Finset.measurable_prod Finset.univ fun k _ ↦ hM.eval_matrix)
  have hadj : Measurable (fun t ↦ (M t).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul,
      Matrix.updateRow_apply]
    refine Finset.measurable_sum (Finset.univ : Finset (Equiv.Perm q)) fun σ _ ↦
      measurable_const.mul (Finset.measurable_prod (Finset.univ : Finset q) fun k _ ↦ ?_)
    by_cases hk : σ k = j
    · simp only [hk, ↓reduceIte]; exact measurable_const
    · simp only [hk, ↓reduceIte]; exact hM.eval_matrix
  have hdet_inv : Measurable (fun t ↦ (M t).det⁻¹) := hdet.inv
  have hprod : Measurable (fun t ↦ (M t).det⁻¹ * (M t).adjugate i j) := hdet_inv.mul hadj
  simpa only [Matrix.smul_apply, smul_eq_mul] using hprod

/-- `L∞` operator norm bound for rectangular matrix transposition: `‖Mᵀ‖ ≤ card r * ‖M‖`. -/
theorem linfty_opNorm_transpose_le {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) : ‖Mᵀ‖ ≤ (Fintype.card r : ℝ) * ‖M‖ := by
  have hb : 0 ≤ (Fintype.card r : ℝ) * ‖M‖ := by positivity
  rw [Matrix.linfty_opNorm_def]
  have hrow (i : s) : ∑ j : r, ‖Mᵀ i j‖ ≤ (Fintype.card r : ℝ) * ‖M‖ :=
    (Finset.sum_le_sum fun j _ ↦ by
      simpa only [Matrix.transpose_apply] using Matrix.norm_apply_le_linfty_opNorm M j i).trans_eq
      (by simp)
  have hnn : (Finset.univ.sup fun i : s ↦ ∑ j : r, ‖Mᵀ i j‖₊) ≤
      Real.toNNReal ((Fintype.card r : ℝ) * ‖M‖) :=
    Finset.sup_le fun i _ ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hb]; push_cast; exact hrow i
  exact (NNReal.coe_le_coe.mpr hnn).trans_eq (Real.coe_toNNReal _ hb)

private lemma norm_stochRiccatiCross_le_ex {n q ι : Type*} [Fintype n] [Fintype q] [Fintype ι]
    {B : Matrix n q ℝ} {C : ι → Matrix n n ℝ} {D : ι → Matrix n q ℝ}
    {M : Matrix n q ℝ} {P : Matrix n n ℝ}
    {MB MM RP : ℝ} {MC MD : ι → ℝ} (hB : ‖B‖ ≤ MB) (hC : ∀ k, ‖C k‖ ≤ MC k)
    (hD : ∀ k, ‖D k‖ ≤ MD k) (hM : ‖M‖ ≤ MM) (hP : ‖P‖ ≤ RP)
    (hMB : 0 ≤ MB) (_hMC : ∀ k, 0 ≤ MC k) (hMD : ∀ k, 0 ≤ MD k) (hRP : 0 ≤ RP) :
    ‖stochRiccatiCross B C D M P‖ ≤ (Fintype.card n : ℝ) * MB * RP +
      (∑ k : ι, (Fintype.card n : ℝ) * MD k * RP * MC k) + (Fintype.card n : ℝ) * MM := by
  rw [stochRiccatiCross_def]
  have h1 : ‖Bᵀ * P‖ ≤ (Fintype.card n : ℝ) * MB * RP := (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul ((linfty_opNorm_transpose_le B).trans
      (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))) hP (norm_nonneg _) (by positivity))
  have h2 (k : ι) : ‖(D k)ᵀ * P * C k‖ ≤ (Fintype.card n : ℝ) * MD k * RP * MC k :=
    (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul ((linfty_opNorm_transpose_le (D k)).trans
        (mul_le_mul_of_nonneg_left (hD k) (Nat.cast_nonneg _))) hP (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (hMD k)))) (hC k) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMD k)) hRP))
  have h3 : ‖Mᵀ‖ ≤ (Fintype.card n : ℝ) * MM :=
    (linfty_opNorm_transpose_le M).trans (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _))
  have h12 : ‖Bᵀ * P + ∑ k : ι, (D k)ᵀ * P * C k‖ ≤
      (Fintype.card n : ℝ) * MB * RP + ∑ k : ι, (Fintype.card n : ℝ) * MD k * RP * MC k :=
    (norm_add_le _ _).trans (add_le_add h1 ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ ↦ h2 k)))
  exact (norm_add_le _ _).trans (add_le_add h12 h3)

private lemma norm_stochRiccatiClosedLoopQ_le_ex {n q : Type*} [Fintype n] [Fintype q]
    {Q : Matrix n n ℝ} {R : Matrix q q ℝ} {M : Matrix n q ℝ} {K : Matrix q n ℝ}
    {MQ MR MM MK : ℝ} (hQ : ‖Q‖ ≤ MQ) (hR : ‖R‖ ≤ MR) (hM : ‖M‖ ≤ MM) (hK : ‖K‖ ≤ MK)
    (hMR : 0 ≤ MR) (hMK : 0 ≤ MK) :
    ‖stochRiccatiClosedLoopQ Q R M K‖ ≤ MQ + (Fintype.card q : ℝ) * MK * MR * MK +
      MM * MK + (Fintype.card q : ℝ) * MK * ((Fintype.card n : ℝ) * MM) := by
  rw [stochRiccatiClosedLoopQ_def]
  have hKT : ‖Kᵀ‖ ≤ (Fintype.card q : ℝ) * MK :=
    (linfty_opNorm_transpose_le K).trans (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _))
  have hMT : ‖Mᵀ‖ ≤ (Fintype.card n : ℝ) * MM :=
    (linfty_opNorm_transpose_le M).trans (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _))
  have h1 : ‖Kᵀ * R * K‖ ≤ (Fintype.card q : ℝ) * MK * MR * MK :=
    (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul hKT hR (norm_nonneg _) (by positivity))) hK (norm_nonneg _) (by positivity))
  have h2 : ‖M * K‖ ≤ MM * MK :=
    (Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul hM hK (norm_nonneg _) ((norm_nonneg M).trans hM))
  have h3 : ‖Kᵀ * Mᵀ‖ ≤ (Fintype.card q : ℝ) * MK * ((Fintype.card n : ℝ) * MM) :=
    (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul hKT hMT (norm_nonneg _) (by positivity))
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hQ h1)) h2)) h3)

/-- Measurability and `[a, b]`-boundedness of closed-loop coefficients
`(A - B*K, C - D*K, Q_cl)`. -/
theorem closedLoop_data_meas_bdd {n q ι : Type*} [Fintype n] [Fintype q]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {M : ℝ → Matrix n q ℝ} {a b : ℝ}
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hC_meas : ∀ k, Measurable (C k)) (hD_meas : ∀ k, Measurable (D k))
    (hQ_meas : Measurable Q) (hR_meas : Measurable R) (hM_meas : Measurable M)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hB_bdd : BddAbove ((fun s ↦ ‖B s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hD_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
    (hR_bdd : BddAbove ((fun s ↦ ‖R s‖) '' Set.Icc a b))
    (hM_bdd : BddAbove ((fun s ↦ ‖M s‖) '' Set.Icc a b))
    {K : ℝ → Matrix q n ℝ} (hK_meas : Measurable K)
    (hK_bdd : BddAbove ((fun s ↦ ‖K s‖) '' Set.Icc a b)) :
    Measurable (fun s ↦ A s - B s * K s) ∧
      (∀ k : ι, Measurable (fun s ↦ C k s - D k s * K s)) ∧
      Measurable (fun s ↦ stochRiccatiClosedLoopQ (Q s) (R s) (M s) (K s)) ∧
      BddAbove ((fun s ↦ ‖A s - B s * K s‖) '' Set.Icc a b) ∧
      (∀ k : ι, BddAbove ((fun s ↦ ‖C k s - D k s * K s‖) '' Set.Icc a b)) ∧
      BddAbove ((fun s ↦ ‖stochRiccatiClosedLoopQ (Q s) (R s) (M s) (K s)‖) '' Set.Icc a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.measurable_iff.mpr fun i j ↦ hA_meas.eval_matrix.sub
      (Finset.measurable_sum Finset.univ fun r _ ↦ hB_meas.eval_matrix.mul hK_meas.eval_matrix)
  · intro k; exact Matrix.measurable_iff.mpr fun i j ↦ (hC_meas k).eval_matrix.sub
      (Finset.measurable_sum Finset.univ fun r _ ↦ (hD_meas k).eval_matrix.mul hK_meas.eval_matrix)
  · refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    simp only [stochRiccatiClosedLoopQ_def, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    refine (((hQ_meas.eval_matrix).add (Finset.measurable_sum Finset.univ fun r _ ↦
      (Finset.measurable_sum Finset.univ fun s _ ↦
        hK_meas.eval_matrix.mul hR_meas.eval_matrix).mul hK_meas.eval_matrix)).sub
      (Finset.measurable_sum Finset.univ fun r _ ↦ hM_meas.eval_matrix.mul hK_meas.eval_matrix)).sub
      (Finset.measurable_sum Finset.univ fun r _ ↦ hK_meas.eval_matrix.mul hM_meas.eval_matrix)
  · let MA := max 0 (sSup ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    let MB := max 0 (sSup ((fun s ↦ ‖B s‖) '' Set.Icc a b))
    let MK := max 0 (sSup ((fun s ↦ ‖K s‖) '' Set.Icc a b))
    refine ⟨MA + MB * MK, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add ((le_csSup hA_bdd ⟨s, hs, rfl⟩).trans
      (le_max_right _ _)) ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul
      ((le_csSup hB_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _))
      ((le_csSup hK_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left 0 _))))
  · intro k
    let MC := max 0 (sSup ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    let MD := max 0 (sSup ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
    let MK := max 0 (sSup ((fun s ↦ ‖K s‖) '' Set.Icc a b))
    refine ⟨MC + MD * MK, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add ((le_csSup (hC_bdd k) ⟨s, hs, rfl⟩).trans
      (le_max_right _ _)) ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul
      ((le_csSup (hD_bdd k) ⟨s, hs, rfl⟩).trans (le_max_right _ _))
      ((le_csSup hK_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left 0 _))))
  · let MQ := max 0 (sSup ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
    let MR := max 0 (sSup ((fun s ↦ ‖R s‖) '' Set.Icc a b))
    let MM := max 0 (sSup ((fun s ↦ ‖M s‖) '' Set.Icc a b))
    let MK := max 0 (sSup ((fun s ↦ ‖K s‖) '' Set.Icc a b))
    refine ⟨MQ + (Fintype.card q : ℝ) * MK * MR * MK + MM * MK +
        (Fintype.card q : ℝ) * MK * ((Fintype.card n : ℝ) * MM), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact norm_stochRiccatiClosedLoopQ_le_ex
      ((le_csSup hQ_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _))
      ((le_csSup hR_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _))
      ((le_csSup hM_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _))
      ((le_csSup hK_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _))
      (le_max_left 0 _) (le_max_left 0 _)

variable {n q ι : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype ι]

private lemma bellmanKalaba_step_exists
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {M : ℝ → Matrix n q ℝ} {F : Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hC_meas : ∀ k, Measurable (C k)) (hD_meas : ∀ k, Measurable (D k))
    (hQ_meas : Measurable Q) (hR_meas : Measurable R) (hM_meas : Measurable M)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hB_bdd : BddAbove ((fun s ↦ ‖B s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hD_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
    (hR_bdd : BddAbove ((fun s ↦ ‖R s‖) '' Set.Icc a b))
    (hM_bdd : BddAbove ((fun s ↦ ‖M s‖) '' Set.Icc a b))
    (hF_psd : F.PosSemidef) (hQ_symm : ∀ s ∈ Set.Icc a b, (Q s).IsSymm)
    (hR_symm : ∀ s ∈ Set.Icc a b, (R s).IsSymm)
    (hblock_psd : ∀ s ∈ Set.Icc a b,
      (Matrix.fromBlocks (Q s) (M s) (M s)ᵀ (R s)).PosSemidef)
    (K : ℝ → Matrix q n ℝ) (hK_meas : Measurable K)
    (hK_bdd : BddAbove ((fun s ↦ ‖K s‖) '' Set.Icc a b)) :
    ∃ P : ℝ → Matrix n n ℝ,
      ContinuousOn P (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, (P t).PosSemidef) ∧
      (∀ i j : n, IntegrableOn (fun s ↦ stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s)
        (fun k ↦ D k s) (Q s) (R s) (M s) (K s) (P s) i j) (Set.Icc a b)) ∧
      (∀ t ∈ Set.Icc a b, ∀ i j : n,
        P t i j = F i j + ∫ s in t..b, stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s)
          (fun k ↦ D k s) (Q s) (R s) (M s) (K s) (P s) i j) := by
  obtain ⟨hAcl_m, hCcl_m, hQcl_m, hAcl_b, hCcl_b, hQcl_b⟩ := closedLoop_data_meas_bdd
    hA_meas hB_meas hC_meas hD_meas hQ_meas hR_meas hM_meas
    hA_bdd hB_bdd hC_bdd hD_bdd hQ_bdd hR_bdd hM_bdd hK_meas hK_bdd
  obtain ⟨P, hP_cont, hP_int, hP_eq, _⟩ := existsUnique_backward_linearLyapIto F hab
    hAcl_m hCcl_m hQcl_m hAcl_b hCcl_b hQcl_b
  have hQcl_psd (s : ℝ) (hs : s ∈ Set.Icc a b) :
      (stochRiccatiClosedLoopQ (Q s) (R s) (M s) (K s)).PosSemidef :=
    posSemidef_stochRiccatiClosedLoopQ (hQ_symm s hs) (hR_symm s hs) (hblock_psd s hs) (K s)
  have hP_psd := posSemidef_of_backward_linearLyapIto hab hAcl_m hCcl_m hQcl_m
    hAcl_b hCcl_b hQcl_b hF_psd hQcl_psd hP_cont hP_int hP_eq
  exact ⟨P, hP_cont, hP_psd, hP_int, hP_eq⟩

/-- **Bellman–Kalaba uniform-Hessian existence engine**: given a uniform lower bound
`δ • 1 ≤ stochRiccatiHessian (R t) (D · t) (P t)` (`δ > 0`) on every policy-evaluation
iterate, Bellman–Kalaba iteration produces a continuous positive-semidefinite solution `P` of
`IsStochRiccatiSolOn` on `[a, b]` satisfying the same Hessian coercivity. -/
theorem exists_stochRiccati_of_uniformHessian
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {M : ℝ → Matrix n q ℝ} {F : Matrix n n ℝ} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hC_meas : ∀ k, Measurable (C k)) (hD_meas : ∀ k, Measurable (D k))
    (hQ_meas : Measurable Q) (hR_meas : Measurable R) (hM_meas : Measurable M)
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hB_bdd : BddAbove ((fun s ↦ ‖B s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hD_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
    (hQ_bdd : BddAbove ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
    (hR_bdd : BddAbove ((fun s ↦ ‖R s‖) '' Set.Icc a b))
    (hM_bdd : BddAbove ((fun s ↦ ‖M s‖) '' Set.Icc a b))
    (hF_psd : F.PosSemidef)
    (hblock_psd : ∀ s ∈ Set.Icc a b,
      (Matrix.fromBlocks (Q s) (M s) (M s)ᵀ (R s)).PosSemidef)
    (hhess : ∀ (K : ℝ → Matrix q n ℝ), Measurable K →
      BddAbove ((fun s ↦ ‖K s‖) '' Set.Icc a b) →
      ∀ (P : ℝ → Matrix n n ℝ), ContinuousOn P (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, (P t).PosSemidef) →
      (∀ i j : n, IntegrableOn (fun s ↦ stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s)
        (fun k ↦ D k s) (Q s) (R s) (M s) (K s) (P s) i j) (Set.Icc a b)) →
      (∀ t ∈ Set.Icc a b, ∀ i j : n,
        P t i j = F i j + ∫ s in t..b, stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s)
          (fun k ↦ D k s) (Q s) (R s) (M s) (K s) (P s) i j) →
      ∀ t ∈ Set.Icc a b, δ • (1 : Matrix q q ℝ) ≤
        stochRiccatiHessian (R t) (fun k ↦ D k t) (P t)) :
    ∃ P : ℝ → Matrix n n ℝ,
      (∀ t ∈ Set.Icc a b, (P t).PosSemidef) ∧
      (∀ t ∈ Set.Icc a b, δ • (1 : Matrix q q ℝ) ≤
        stochRiccatiHessian (R t) (fun k ↦ D k t) (P t)) ∧
      IsStochRiccatiSolOn A B C D Q R M F a b P := by
  have hQ_symm (s : ℝ) (hs : s ∈ Set.Icc a b) : (Q s).IsSymm := by
    simpa [Matrix.IsSymm, Matrix.fromBlocks_transpose] using
      congrArg Matrix.toBlocks₁₁ (hblock_psd s hs).isHermitian.eq
  have hR_symm (s : ℝ) (hs : s ∈ Set.Icc a b) : (R s).IsSymm := by
    simpa [Matrix.IsSymm, Matrix.fromBlocks_transpose] using
      congrArg Matrix.toBlocks₂₂ (hblock_psd s hs).isHermitian.eq
  let MA := max 0 (sSup ((fun s ↦ ‖A s‖) '' Set.Icc a b))
  let MB := max 0 (sSup ((fun s ↦ ‖B s‖) '' Set.Icc a b))
  let MC (k : ι) := max 0 (sSup ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
  let MD (k : ι) := max 0 (sSup ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
  let MQ := max 0 (sSup ((fun s ↦ ‖Q s‖) '' Set.Icc a b))
  let MR := max 0 (sSup ((fun s ↦ ‖R s‖) '' Set.Icc a b))
  let MM := max 0 (sSup ((fun s ↦ ‖M s‖) '' Set.Icc a b))
  have hA_le {s} (hs : s ∈ Set.Icc a b) : ‖A s‖ ≤ MA :=
    (le_csSup hA_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  have hB_le {s} (hs : s ∈ Set.Icc a b) : ‖B s‖ ≤ MB :=
    (le_csSup hB_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  have hC_le {k s} (hs : s ∈ Set.Icc a b) : ‖C k s‖ ≤ MC k :=
    (le_csSup (hC_bdd k) ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  have hD_le {k s} (hs : s ∈ Set.Icc a b) : ‖D k s‖ ≤ MD k :=
    (le_csSup (hD_bdd k) ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  have hQ_le {s} (hs : s ∈ Set.Icc a b) : ‖Q s‖ ≤ MQ :=
    (le_csSup hQ_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  have hR_le {s} (hs : s ∈ Set.Icc a b) : ‖R s‖ ≤ MR :=
    (le_csSup hR_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  have hM_le {s} (hs : s ∈ Set.Icc a b) : ‖M s‖ ≤ MM :=
    (le_csSup hM_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  let Step := Σ K : ℝ → Matrix q n ℝ,
    { P : ℝ → Matrix n n ℝ //
      Measurable K ∧ BddAbove ((fun s ↦ ‖K s‖) '' Set.Icc a b) ∧
      ContinuousOn P (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, (P t).PosSemidef) ∧
      (∀ t ∈ Set.Icc a b, δ • (1 : Matrix q q ℝ) ≤
        stochRiccatiHessian (R t) (fun k ↦ D k t) (P t)) ∧
      (∀ i j : n, IntegrableOn (fun s ↦ stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s)
        (fun k ↦ D k s) (Q s) (R s) (M s) (K s) (P s) i j) (Set.Icc a b)) ∧
      (∀ t ∈ Set.Icc a b, ∀ i j : n,
        P t i j = F i j + ∫ s in t..b, stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s)
          (fun k ↦ D k s) (Q s) (R s) (M s) (K s) (P s) i j) }
  let mkStep (K : ℝ → Matrix q n ℝ) (hKm : Measurable K)
      (hKb : BddAbove ((fun s ↦ ‖K s‖) '' Set.Icc a b)) : Step :=
    let h := bellmanKalaba_step_exists hab hA_meas hB_meas hC_meas hD_meas hQ_meas hR_meas hM_meas
      hA_bdd hB_bdd hC_bdd hD_bdd hQ_bdd hR_bdd hM_bdd hF_psd hQ_symm hR_symm hblock_psd
      K hKm hKb
    let P := Classical.choose h
    let hP := Classical.choose_spec h
    ⟨K, ⟨P, hKm, hKb, hP.1, hP.2.1,
      hhess K hKm hKb P hP.1 hP.2.1 hP.2.2.1 hP.2.2.2, hP.2.2.1, hP.2.2.2⟩⟩
  have hHext_m {P_ext : ℝ → Matrix n n ℝ} (hPm : Measurable P_ext) :
      Measurable (fun s ↦ stochRiccatiHessian (R s) (fun k ↦ D k s) (P_ext s)) := by
    refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    simp only [stochRiccatiHessian_def, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact hR_meas.eval_matrix.add (Finset.measurable_sum Finset.univ fun k _ ↦
      Finset.measurable_sum Finset.univ fun r _ ↦
        (Finset.measurable_sum Finset.univ fun u _ ↦
          (hD_meas k).eval_matrix.mul hPm.eval_matrix).mul (hD_meas k).eval_matrix)
  have nextGain (st : Step) :
      { K' : ℝ → Matrix q n ℝ //
        Measurable K' ∧ BddAbove ((fun s ↦ ‖K' s‖) '' Set.Icc a b) ∧
        ∀ s ∈ Set.Icc a b, K' s = stochRiccatiGain (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (M s) (R s) (st.2.1 s) } := by
    let P_ext : ℝ → Matrix n n ℝ := fun s ↦ if s ∈ Set.Icc a b then st.2.1 s else 0
    let H_ext : ℝ → Matrix q q ℝ := fun s ↦ stochRiccatiHessian (R s) (fun k ↦ D k s) (P_ext s)
    let G_ext : ℝ → Matrix q n ℝ := fun s ↦ stochRiccatiCross (B s) (fun k ↦ C k s)
      (fun k ↦ D k s) (M s) (P_ext s)
    let K' : ℝ → Matrix q n ℝ := fun s ↦ if s ∈ Set.Icc a b then (H_ext s)⁻¹ * G_ext s else 0
    have hPext_m : Measurable P_ext := measurable_indicator_of_continuousOn_matrix st.2.2.2.2.1
    have hGext_m : Measurable G_ext := by
      refine Matrix.measurable_iff.mpr fun i j ↦ ?_
      simp only [G_ext, stochRiccatiCross_def, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      refine ((Finset.measurable_sum Finset.univ fun r _ ↦
        hB_meas.eval_matrix.mul hPext_m.eval_matrix).add
        (Finset.measurable_sum Finset.univ fun k _ ↦
          Finset.measurable_sum Finset.univ fun r _ ↦
            (Finset.measurable_sum Finset.univ fun u _ ↦
              (hD_meas k).eval_matrix.mul hPext_m.eval_matrix).mul (hC_meas k).eval_matrix)).add
        hM_meas.eval_matrix
    have hK'_m : Measurable K' := Measurable.ite measurableSet_Icc (Matrix.measurable_iff.mpr
      fun i j ↦ Finset.measurable_sum Finset.univ fun r _ ↦
        (measurable_matrix_inv (hHext_m hPext_m)).eval_matrix.mul hGext_m.eval_matrix)
      measurable_const
    let hRP_ex : BddAbove ((fun s ↦ ‖st.2.1 s‖) '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn
        (continuousOn_linfty_opNorm_matrix st.2.2.2.2.1)).bddAbove
    let RP : ℝ := Classical.choose hRP_ex
    have hRP : ∀ s ∈ Set.Icc a b, ‖st.2.1 s‖ ≤ RP := fun s hs ↦
      Classical.choose_spec hRP_ex ⟨s, hs, rfl⟩
    let RP' := max 0 RP
    let Cinv := (Fintype.card q : ℝ) * δ⁻¹
    let BG := (Fintype.card n : ℝ) * MB * RP' +
      (∑ k : ι, (Fintype.card n : ℝ) * MD k * RP' * MC k) + (Fintype.card n : ℝ) * MM
    have hK'_b : BddAbove ((fun s ↦ ‖K' s‖) '' Set.Icc a b) := by
      refine ⟨Cinv * BG, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hinv_le : ‖(H_ext s)⁻¹‖ ≤ Cinv := by
        rw [show H_ext s = stochRiccatiHessian (R s) (fun k ↦ D k s) (st.2.1 s) by
          dsimp only [H_ext, P_ext]; split_ifs; rfl]
        exact linfty_opNorm_inv_le_of_smul_one_le hδ (st.2.2.2.2.2.2.1 s hs)
      have hG_le : ‖G_ext s‖ ≤ BG := by
        rw [show G_ext s = stochRiccatiCross (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (M s) (st.2.1 s) by dsimp only [G_ext, P_ext]; split_ifs; rfl]
        exact norm_stochRiccatiCross_le_ex (hB_le hs) (fun k ↦ hC_le hs) (fun k ↦ hD_le hs)
          (hM_le hs) ((hRP s hs).trans (le_max_right _ _)) (le_max_left 0 _)
          (fun k ↦ le_max_left 0 _) (fun k ↦ le_max_left 0 _) (le_max_left 0 _)
      dsimp only
      rw [show K' s = (H_ext s)⁻¹ * G_ext s by dsimp only [K']; split_ifs; rfl]
      exact (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul hinv_le hG_le (norm_nonneg _)
        (by positivity))
    exact ⟨K', hK'_m, hK'_b, fun s hs ↦ by
      dsimp only [K', H_ext, G_ext, P_ext]; split_ifs; rfl⟩
  let seq : ℕ → Step := Nat.rec
    (mkStep 0 measurable_const ⟨0, by rintro _ ⟨s, _, rfl⟩; simp⟩)
    fun _ st ↦ let g := nextGain st; mkStep g.1 g.2.1 g.2.2.1
  let P_seq (m : ℕ) : ℝ → Matrix n n ℝ := (seq m).2.1
  let K_seq (m : ℕ) : ℝ → Matrix q n ℝ := (seq m).1
  have hK_eq (m : ℕ) : ∀ s ∈ Set.Icc a b,
      K_seq (m + 1) s = stochRiccatiGain (B s) (fun k ↦ C k s) (fun k ↦ D k s)
        (M s) (R s) (P_seq m s) :=
    (nextGain (seq m)).2.2.2
  have hmono (m : ℕ) : ∀ t ∈ Set.Icc a b, P_seq (m + 1) t ≤ P_seq m t := by
    let A_cl : ℝ → Matrix n n ℝ := fun s ↦ A s - B s * K_seq (m + 1) s
    let C_cl : ι → ℝ → Matrix n n ℝ := fun k s ↦ C k s - D k s * K_seq (m + 1) s
    let Q₁ : ℝ → Matrix n n ℝ :=
      fun s ↦ stochRiccatiClosedLoopQ (Q s) (R s) (M s) (K_seq (m + 1) s)
    let P_ext : ℝ → Matrix n n ℝ := fun s ↦ if s ∈ Set.Icc a b then P_seq m s else 0
    let H_ext : ℝ → Matrix q q ℝ := fun s ↦ stochRiccatiHessian (R s) (fun k ↦ D k s) (P_ext s)
    let Δ (s : ℝ) : Matrix n n ℝ :=
      (K_seq m s - K_seq (m + 1) s)ᵀ * H_ext s * (K_seq m s - K_seq (m + 1) s)
    let Q₂ : ℝ → Matrix n n ℝ := fun s ↦ Q₁ s + Δ s
    obtain ⟨hAcl_m, hCcl_m, hQ₁_m, hAcl_b, hCcl_b, hQ₁_b⟩ := closedLoop_data_meas_bdd
      hA_meas hB_meas hC_meas hD_meas hQ_meas hR_meas hM_meas
      hA_bdd hB_bdd hC_bdd hD_bdd hQ_bdd hR_bdd hM_bdd
      (seq (m + 1)).2.2.1 (seq (m + 1)).2.2.2.1
    have hPm_ext_m : Measurable P_ext :=
      measurable_indicator_of_continuousOn_matrix (seq m).2.2.2.2.1
    have hKdiff_m : Measurable (fun s ↦ K_seq m s - K_seq (m + 1) s) :=
      Matrix.measurable_iff.mpr fun i j ↦
        (seq m).2.2.1.eval_matrix.sub (seq (m + 1)).2.2.1.eval_matrix
    have hΔ_m : Measurable Δ := Matrix.measurable_iff.mpr fun i j ↦
      Finset.measurable_sum Finset.univ fun r _ ↦
        (Finset.measurable_sum Finset.univ fun u _ ↦
          hKdiff_m.eval_matrix.mul (hHext_m hPm_ext_m).eval_matrix).mul hKdiff_m.eval_matrix
    have hQ₂_m : Measurable Q₂ :=
      Matrix.measurable_iff.mpr fun i j ↦ hQ₁_m.eval_matrix.add hΔ_m.eval_matrix
    obtain ⟨MKm, hMKm⟩ := (seq m).2.2.2.1
    obtain ⟨MKm1, hMKm1⟩ := (seq (m + 1)).2.2.2.1
    obtain ⟨RPm, hRPm⟩ := (isCompact_Icc.image_of_continuousOn
      (continuousOn_linfty_opNorm_matrix (seq m).2.2.2.2.1)).bddAbove
    let MK_diff := max 0 MKm + max 0 MKm1
    let MH := MR + ∑ k : ι, (Fintype.card n : ℝ) * MD k * max 0 RPm * MD k
    have hΔ_b : BddAbove ((fun s ↦ ‖Δ s‖) '' Set.Icc a b) := by
      refine ⟨(Fintype.card q : ℝ) * MK_diff * MH * MK_diff, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hKd : ‖K_seq m s - K_seq (m + 1) s‖ ≤ MK_diff := (norm_sub_le _ _).trans
        (add_le_add ((hMKm ⟨s, hs, rfl⟩).trans (le_max_right 0 _))
          ((hMKm1 ⟨s, hs, rfl⟩).trans (le_max_right 0 _)))
      have hKdT : ‖(K_seq m s - K_seq (m + 1) s)ᵀ‖ ≤ (Fintype.card q : ℝ) * MK_diff :=
        (linfty_opNorm_transpose_le _).trans (mul_le_mul_of_nonneg_left hKd (Nat.cast_nonneg _))
      have hPs_le : ‖P_seq m s‖ ≤ max 0 RPm := (hRPm ⟨s, hs, rfl⟩).trans (le_max_right _ _)
      have hHs : ‖H_ext s‖ ≤ MH := by
        have hHeq : H_ext s = stochRiccatiHessian (R s) (fun k ↦ D k s) (P_seq m s) := by
          dsimp only [H_ext, P_ext]; split_ifs; rfl
        rw [hHeq, stochRiccatiHessian_def]
        refine (norm_add_le _ _).trans (add_le_add (hR_le hs)
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)))
        exact (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans
          (mul_le_mul ((linfty_opNorm_transpose_le (D k s)).trans
            (mul_le_mul_of_nonneg_left (hD_le hs) (Nat.cast_nonneg _)))
            hPs_le (norm_nonneg _) (by positivity))) (hD_le hs) (norm_nonneg _) (by positivity))
      exact (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul hKdT hHs (norm_nonneg _) (by positivity))) hKd (norm_nonneg _) (by positivity))
    obtain ⟨MQ₁, hMQ₁⟩ := id hQ₁_b
    obtain ⟨MΔ, hMΔ⟩ := id hΔ_b
    have hQ₂_b : BddAbove ((fun s ↦ ‖Q₂ s‖) '' Set.Icc a b) :=
      ⟨MQ₁ + MΔ, (by
        rintro _ ⟨s, hs, rfl⟩
        exact (norm_add_le (Q₁ s) (Δ s)).trans
          (add_le_add (hMQ₁ ⟨s, hs, rfl⟩) (hMΔ ⟨s, hs, rfl⟩)))⟩
    have hΔ_eq (s : ℝ) (hs : s ∈ Set.Icc a b) :
        Δ s = stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (Q s) (R s) (M s) (K_seq m s) (P_seq m s) -
          stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (Q s) (R s) (M s) (K_seq (m + 1) s) (P_seq m s) := by
      have hPm_symm : (P_seq m s).IsSymm := ((seq m).2.2.2.2.2.1 s hs).isHermitian
      have hHm_unit : IsUnit (stochRiccatiHessian (R s) (fun k ↦ D k s) (P_seq m s)) :=
        (posDef_of_smul_one_le hδ ((seq m).2.2.2.2.2.2.1 s hs)).isUnit
      have h1 := stochRiccatiClosedLoopRHS_sub_stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
        (fun k ↦ D k s) (hQ_symm s hs) (hR_symm s hs) (M s) hPm_symm hHm_unit (K_seq m s)
      have h2 := stochRiccatiRHS_eq_closedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
        (hQ_symm s hs) (hR_symm s hs) (M s) hPm_symm hHm_unit
      rw [← hK_eq m s hs] at h1 h2
      dsimp only [Δ, H_ext, P_ext]; split_ifs
      rw [← h1, h2]
    have hPm_RHS (s : ℝ) (hs : s ∈ Set.Icc a b) :
        linearLyapItoRHS A_cl C_cl Q₂ s (P_seq m s) =
          stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
            (Q s) (R s) (M s) (K_seq m s) (P_seq m s) := by
      change linearLyapItoRHS A_cl C_cl (fun u ↦ Q₁ u + Δ u) s (P_seq m s) = _
      have hlin : linearLyapItoRHS A_cl C_cl (fun u ↦ Q₁ u + Δ u) s (P_seq m s) =
          stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
            (Q s) (R s) (M s) (K_seq (m + 1) s) (P_seq m s) + Δ s := by
        rw [linearLyapItoRHS_def, stochRiccatiClosedLoopRHS_def]
        simp only [A_cl, C_cl, Q₁]
        abel
      rw [hlin, hΔ_eq s hs]
      abel
    have hQ₁_le_Q₂ (s : ℝ) (hs : s ∈ Set.Icc a b) : Q₁ s ≤ Q₂ s := by
      rw [Matrix.le_iff]
      change (Q₁ s + Δ s - Q₁ s).PosSemidef
      rw [add_sub_cancel_left]
      have hH_psd : (H_ext s).PosSemidef := by
        dsimp only [H_ext, P_ext]; split_ifs
        exact (posDef_of_smul_one_le hδ ((seq m).2.2.2.2.2.2.1 s hs)).posSemidef
      change ((K_seq m s - K_seq (m + 1) s)ᵀ * H_ext s * (K_seq m s - K_seq (m + 1) s)).PosSemidef
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hH_psd.conjTranspose_mul_mul_same (K_seq m s - K_seq (m + 1) s)
    have hPm_int (i j : n) :
        IntegrableOn (fun s ↦ linearLyapItoRHS A_cl C_cl Q₂ s (P_seq m s) i j) (Set.Icc a b) :=
      ((seq m).2.2.2.2.2.2.2.1 i j).congr_fun (fun s hs ↦ (hPm_RHS s hs ▸ rfl)) measurableSet_Icc
    have hPm_eq (t : ℝ) (ht : t ∈ Set.Icc a b) (i j : n) :
        P_seq m t i j = F i j + ∫ s in t..b, linearLyapItoRHS A_cl C_cl Q₂ s (P_seq m s) i j := by
      change (seq m).2.1 t i j = _
      rw [(seq m).2.2.2.2.2.2.2.2 t ht i j]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.2] at hs
      rw [hPm_RHS s ⟨ht.1.trans hs.1, hs.2⟩]
    exact loewner_mono_of_backward_linearLyapIto hab hAcl_m hCcl_m hQ₁_m hQ₂_m hAcl_b hCcl_b
      hQ₁_b hQ₂_b le_rfl hQ₁_le_Q₂ (seq (m + 1)).2.2.2.2.1 (seq m).2.2.2.2.1
      (seq (m + 1)).2.2.2.2.2.2.2.1 hPm_int (seq (m + 1)).2.2.2.2.2.2.2.2 hPm_eq
  have hle_zero (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc a b) : P_seq m t ≤ P_seq 0 t := by
    induction m with
    | zero => exact le_rfl
    | succ k ih => exact (hmono k t ht).trans ih
  have htr_cont : ContinuousOn (fun t ↦ (P_seq 0 t).trace) (Set.Icc a b) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).comp_continuousOn ((continuous_apply i).comp_continuousOn
        (seq 0).2.2.2.2.1)
  obtain ⟨T₀, hT₀⟩ := (isCompact_Icc.image_of_continuousOn htr_cont).bddAbove
  let R_bnd : ℝ := max 0 ((Fintype.card n : ℝ) * max 0 T₀)
  have hP_unif (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc a b) : ‖P_seq m t‖ ≤ R_bnd := by
    have hnn : (0 : Matrix n n ℝ) ≤ P_seq m t := by
      rw [Matrix.le_iff, sub_zero]; exact (seq m).2.2.2.2.2.1 t ht
    exact (linfty_opNorm_le_of_nonneg_le hnn (hle_zero m t ht)).trans
      ((mul_le_mul_of_nonneg_left ((hT₀ ⟨t, ht, rfl⟩).trans (le_max_right 0 _))
        (Nat.cast_nonneg _)).trans (le_max_right 0 _))
  have hanti_qf (v : n → ℝ) (t : ℝ) (ht : t ∈ Set.Icc a b) :
      Antitone (fun m : ℕ ↦ v ⬝ᵥ (P_seq m t *ᵥ v)) :=
    antitone_nat_of_succ_le fun m ↦ by
      have h0 := (Matrix.le_iff.mp (hmono m t ht)).dotProduct_mulVec_nonneg v
      simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using h0
  have hbdd_qf (v : n → ℝ) (t : ℝ) (ht : t ∈ Set.Icc a b) :
      BddBelow (Set.range fun m : ℕ ↦ v ⬝ᵥ (P_seq m t *ᵥ v)) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; simpa only [star_trivial] using
      ((seq m).2.2.2.2.2.1 t ht).dotProduct_mulVec_nonneg v⟩
  let P (t : ℝ) : Matrix n n ℝ := Matrix.of fun i j ↦
    ((⨅ m : ℕ, (Pi.single i 1 + Pi.single j 1) ⬝ᵥ
        (P_seq m t *ᵥ (Pi.single i 1 + Pi.single j 1))) -
      (⨅ m : ℕ, (Pi.single i 1 : n → ℝ) ⬝ᵥ (P_seq m t *ᵥ Pi.single i 1)) -
      (⨅ m : ℕ, (Pi.single j 1 : n → ℝ) ⬝ᵥ (P_seq m t *ᵥ Pi.single j 1))) / 2
  have hP_tendsto (t : ℝ) (ht : t ∈ Set.Icc a b) (i j : n) :
      Tendsto (fun m : ℕ ↦ P_seq m t i j) atTop (𝓝 (P t i j)) := by
    have ht1 := tendsto_atTop_ciInf (hanti_qf (Pi.single i 1 + Pi.single j 1) t ht)
      (hbdd_qf (Pi.single i 1 + Pi.single j 1) t ht)
    have ht2 := tendsto_atTop_ciInf (hanti_qf (Pi.single i 1) t ht) (hbdd_qf (Pi.single i 1) t ht)
    have ht3 := tendsto_atTop_ciInf (hanti_qf (Pi.single j 1) t ht) (hbdd_qf (Pi.single j 1) t ht)
    have hid (m : ℕ) : P_seq m t i j =
        (((Pi.single i 1 + Pi.single j 1) ⬝ᵥ (P_seq m t *ᵥ (Pi.single i 1 + Pi.single j 1))) -
          ((Pi.single i 1 : n → ℝ) ⬝ᵥ (P_seq m t *ᵥ Pi.single i 1)) -
          ((Pi.single j 1 : n → ℝ) ⬝ᵥ (P_seq m t *ᵥ Pi.single j 1))) / 2 := by
      have hsymm : P_seq m t j i = P_seq m t i j := by
        simpa using ((seq m).2.2.2.2.2.1 t ht).isHermitian.apply i j
      have hsi (a b : n) :
          (Pi.single a (1 : ℝ)) ⬝ᵥ (P_seq m t *ᵥ Pi.single b 1) = P_seq m t a b := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      simp only [dotProduct_add, add_dotProduct, Matrix.mulVec_add, hsi, hsymm]
      ring
    simp_rw [hid]
    exact ((ht1.sub ht2).sub ht3).div_const 2
  have hP_symm (t : ℝ) (ht : t ∈ Set.Icc a b) : (P t).IsSymm := by
    ext i j
    have hji := hP_tendsto t ht j i
    have hij := hP_tendsto t ht i j
    have heq : (fun m : ℕ ↦ P_seq m t j i) = (fun m : ℕ ↦ P_seq m t i j) := funext fun m ↦ by
      simpa using ((seq m).2.2.2.2.2.1 t ht).isHermitian.apply i j
    rw [heq] at hji
    exact tendsto_nhds_unique hji hij
  have hP_psd (t : ℝ) (ht : t ∈ Set.Icc a b) : (P t).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (hP_symm t ht))
      fun x ↦ ?_
    have hqf : Tendsto (fun m : ℕ ↦ x ⬝ᵥ (P_seq m t *ᵥ x)) atTop (𝓝 (x ⬝ᵥ (P t *ᵥ x))) := by
      simp only [dotProduct, Matrix.mulVec]
      exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul
        (tendsto_finsetSum Finset.univ fun j _ ↦ (hP_tendsto t ht i j).mul tendsto_const_nhds)
    simpa only [star_trivial] using ge_of_tendsto hqf (Eventually.of_forall fun m ↦ by
      simpa only [star_trivial] using ((seq m).2.2.2.2.2.1 t ht).dotProduct_mulVec_nonneg x)
  have hP_hess (t : ℝ) (ht : t ∈ Set.Icc a b) :
      δ • (1 : Matrix q q ℝ) ≤ stochRiccatiHessian (R t) (fun k ↦ D k t) (P t) := by
    have hH_symm : (stochRiccatiHessian (R t) (fun k ↦ D k t) (P t)).IsSymm :=
      isSymm_stochRiccatiHessian (hR_symm t ht) (fun k ↦ D k t) (hP_symm t ht)
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hH_symm.sub (Matrix.isSymm_one.smul δ))) fun x ↦ ?_
    have hH_tend (a b : q) :
        Tendsto (fun m ↦ stochRiccatiHessian (R t) (fun k ↦ D k t) (P_seq m t) a b) atTop
          (𝓝 (stochRiccatiHessian (R t) (fun k ↦ D k t) (P t) a b)) := by
      simp only [stochRiccatiHessian_def, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      exact tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun k _ ↦
        tendsto_finsetSum Finset.univ fun r _ ↦ (tendsto_finsetSum Finset.univ fun u _ ↦
          tendsto_const_nhds.mul (hP_tendsto t ht u r)).mul tendsto_const_nhds)
    have hqf : Tendsto (fun m : ℕ ↦ x ⬝ᵥ
          ((stochRiccatiHessian (R t) (fun k ↦ D k t) (P_seq m t) - δ • 1) *ᵥ x)) atTop
        (𝓝 (x ⬝ᵥ ((stochRiccatiHessian (R t) (fun k ↦ D k t) (P t) - δ • 1) *ᵥ x))) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
      exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul
        (tendsto_finsetSum Finset.univ fun j _ ↦
          ((hH_tend i j).sub tendsto_const_nhds).mul tendsto_const_nhds)
    simpa only [star_trivial] using ge_of_tendsto hqf (Eventually.of_forall fun m ↦ by
      simpa only [star_trivial] using
        (Matrix.le_iff.mp ((seq m).2.2.2.2.2.2.1 t ht)).dotProduct_mulVec_nonneg x)
  have hK_unif (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ‖K_seq (m + 1) t‖ ≤ ((Fintype.card q : ℝ) * δ⁻¹) *
        ((Fintype.card n : ℝ) * MB * R_bnd +
          (∑ k : ι, (Fintype.card n : ℝ) * MD k * R_bnd * MC k) + (Fintype.card n : ℝ) * MM) := by
    rw [hK_eq m t ht, stochRiccatiGain_def]
    have hinv : ‖(stochRiccatiHessian (R t) (fun k ↦ D k t) (P_seq m t))⁻¹‖ ≤
        (Fintype.card q : ℝ) * δ⁻¹ :=
      linfty_opNorm_inv_le_of_smul_one_le hδ ((seq m).2.2.2.2.2.2.1 t ht)
    have hG := norm_stochRiccatiCross_le_ex (hB_le ht) (fun k : ι ↦ hC_le (k := k) ht)
      (fun k : ι ↦ hD_le (k := k) ht) (hM_le ht) (hP_unif m t ht) (le_max_left 0 _)
      (fun k ↦ le_max_left 0 _) (fun k ↦ le_max_left 0 _) (le_max_left 0 _)
    exact (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul hinv hG (norm_nonneg _) (by positivity))
  let K_bnd : ℝ := ((Fintype.card q : ℝ) * δ⁻¹) *
    ((Fintype.card n : ℝ) * MB * R_bnd +
      (∑ k : ι, (Fintype.card n : ℝ) * MD k * R_bnd * MC k) + (Fintype.card n : ℝ) * MM)
  let F_bnd : ℝ := (((MQ + (Fintype.card q : ℝ) * K_bnd * MR * K_bnd + MM * K_bnd +
    (Fintype.card q : ℝ) * K_bnd * ((Fintype.card n : ℝ) * MM)) +
    (Fintype.card n : ℝ) * (MA + MB * K_bnd) * R_bnd) + R_bnd * (MA + MB * K_bnd)) +
    ∑ k : ι, (Fintype.card n : ℝ) * (MC k + MD k * K_bnd) * R_bnd * (MC k + MD k * K_bnd)
  have hf_bnd (m : ℕ) (s : ℝ) (hs : s ∈ Set.Icc a b) (i j : n) :
      |stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
        (Q s) (R s) (M s) (K_seq (m + 1) s) (P_seq (m + 1) s) i j| ≤ F_bnd := by
    have hP_le := hP_unif (m + 1) s hs
    have hK_le := hK_unif m s hs
    have hAcl : ‖A s - B s * K_seq (m + 1) s‖ ≤ MA + MB * K_bnd :=
      (norm_sub_le _ _).trans (add_le_add (hA_le hs) ((Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul (hB_le hs) hK_le (norm_nonneg _) (le_max_left 0 _))))
    have hCcl (k : ι) : ‖C k s - D k s * K_seq (m + 1) s‖ ≤ MC k + MD k * K_bnd :=
      (norm_sub_le _ _).trans (add_le_add (hC_le hs) ((Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul (hD_le hs) hK_le (norm_nonneg _) (le_max_left 0 _))))
    have hQcl := norm_stochRiccatiClosedLoopQ_le_ex (hQ_le hs) (hR_le hs) (hM_le hs) hK_le
      (le_max_left 0 _) (by positivity)
    have hAP : ‖(A s - B s * K_seq (m + 1) s)ᵀ * P_seq (m + 1) s‖ ≤
        (Fintype.card n : ℝ) * (MA + MB * K_bnd) * R_bnd :=
      (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul ((linfty_opNorm_transpose_le _).trans
        (mul_le_mul_of_nonneg_left hAcl (Nat.cast_nonneg _))) hP_le (norm_nonneg _) (by positivity))
    have hPA : ‖P_seq (m + 1) s * (A s - B s * K_seq (m + 1) s)‖ ≤ R_bnd * (MA + MB * K_bnd) :=
      (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul hP_le hAcl (norm_nonneg _) (by positivity))
    have hCPC (k : ι) : ‖(C k s - D k s * K_seq (m + 1) s)ᵀ * P_seq (m + 1) s *
        (C k s - D k s * K_seq (m + 1) s)‖ ≤
        (Fintype.card n : ℝ) * (MC k + MD k * K_bnd) * R_bnd * (MC k + MD k * K_bnd) :=
      (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul ((Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul ((linfty_opNorm_transpose_le _).trans
          (mul_le_mul_of_nonneg_left (hCcl k) (Nat.cast_nonneg _))) hP_le (norm_nonneg _)
          (by positivity))) (hCcl k) (norm_nonneg _) (by positivity))
    have hRHS_norm : ‖stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
        (Q s) (R s) (M s) (K_seq (m + 1) s) (P_seq (m + 1) s)‖ ≤ F_bnd := by
      rw [stochRiccatiClosedLoopRHS_def]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hQcl hAP)) hPA))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hCPC k)))
    have hent : |stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (Q s) (R s) (M s) (K_seq (m + 1) s) (P_seq (m + 1) s) i j| ≤
        ‖stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (Q s) (R s) (M s) (K_seq (m + 1) s) (P_seq (m + 1) s)‖ := by
      simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm
        (stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (Q s) (R s) (M s) (K_seq (m + 1) s) (P_seq (m + 1) s)) i j
    exact hent.trans hRHS_norm
  have hK_tend (s : ℝ) (hs : s ∈ Set.Icc a b) (i : q) (j : n) :
      Tendsto (fun m : ℕ ↦ K_seq (m + 1) s i j) atTop
        (𝓝 (stochRiccatiGain (B s) (fun k ↦ C k s) (fun k ↦ D k s) (M s) (R s) (P s) i j)) := by
    let H (m : ℕ) := stochRiccatiHessian (R s) (fun k ↦ D k s) (P_seq m s)
    let Hs := stochRiccatiHessian (R s) (fun k ↦ D k s) (P s)
    have hH_det : Hs.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det Hs).mp
      (posDef_of_smul_one_le hδ (hP_hess s hs)).isUnit |>.ne_zero
    have hH_tend (a b : q) : Tendsto (fun m : ℕ ↦ H m a b) atTop (𝓝 (Hs a b)) := by
      simp only [H, Hs, stochRiccatiHessian_def, Matrix.add_apply, Matrix.sum_apply,
        Matrix.mul_apply, Matrix.transpose_apply]
      exact tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun k _ ↦
        tendsto_finsetSum Finset.univ fun r _ ↦ (tendsto_finsetSum Finset.univ fun u _ ↦
          tendsto_const_nhds.mul (hP_tendsto s hs u r)).mul tendsto_const_nhds)
    have hdet_tend : Tendsto (fun m : ℕ ↦ (H m).det) atTop (𝓝 Hs.det) := by
      simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      exact tendsto_finsetSum Finset.univ fun σ _ ↦ tendsto_const_nhds.mul
        (tendsto_finsetProd Finset.univ fun k _ ↦ hH_tend _ _)
    have hadj_tend (a b : q) :
        Tendsto (fun m : ℕ ↦ (H m).adjugate a b) atTop (𝓝 (Hs.adjugate a b)) := by
      simp_rw [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul,
        Matrix.updateRow_apply]
      refine tendsto_finsetSum Finset.univ fun σ _ ↦ tendsto_const_nhds.mul
        (tendsto_finsetProd Finset.univ fun k _ ↦ ?_)
      by_cases hk : σ k = b
      · simp only [hk, ↓reduceIte]; exact tendsto_const_nhds
      · simp only [hk, ↓reduceIte]; exact hH_tend _ _
    have hinv_tend (a b : q) : Tendsto (fun m : ℕ ↦ (H m)⁻¹ a b) atTop (𝓝 (Hs⁻¹ a b)) := by
      simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
      exact (hdet_tend.inv₀ hH_det).mul (hadj_tend a b)
    have hG_tend (a : q) (b : n) :
        Tendsto (fun m : ℕ ↦ stochRiccatiCross (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (M s) (P_seq m s) a b) atTop
          (𝓝 (stochRiccatiCross (B s) (fun k ↦ C k s) (fun k ↦ D k s) (M s) (P s) a b)) := by
      simp only [stochRiccatiCross_def, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      exact ((tendsto_finsetSum Finset.univ fun r _ ↦ tendsto_const_nhds.mul
        (hP_tendsto s hs r b)).add (tendsto_finsetSum Finset.univ fun k _ ↦
        tendsto_finsetSum Finset.univ fun r _ ↦ (tendsto_finsetSum Finset.univ fun u _ ↦
          tendsto_const_nhds.mul (hP_tendsto s hs u r)).mul tendsto_const_nhds)).add
        tendsto_const_nhds
    simp_rw [hK_eq _ s hs, stochRiccatiGain_def, Matrix.mul_apply]
    exact tendsto_finsetSum Finset.univ fun r _ ↦ (hinv_tend i r).mul (hG_tend r j)
  have hf_tend (s : ℝ) (hs : s ∈ Set.Icc a b) (i j : n) :
      Tendsto (fun m : ℕ ↦ stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (Q s) (R s) (M s) (K_seq (m + 1) s) (P_seq (m + 1) s) i j) atTop
        (𝓝 (stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s) (Q s) (R s) (M s)
          (P s) i j)) := by
    have hs_eq := stochRiccatiRHS_eq_closedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
      (hQ_symm s hs) (hR_symm s hs) (M s) (hP_symm s hs)
      (posDef_of_smul_one_le hδ (hP_hess s hs)).isUnit
    rw [hs_eq]
    have hP1 (a b : n) : Tendsto (fun m : ℕ ↦ P_seq (m + 1) s a b) atTop (𝓝 (P s a b)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (hP_tendsto s hs a b)
    simp only [stochRiccatiClosedLoopRHS_def, stochRiccatiClosedLoopQ_def, Matrix.add_apply,
      Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Tendsto.add (Tendsto.add (Tendsto.add ?_ ?_) ?_) ?_
    · exact (((tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun r _ ↦
        (tendsto_finsetSum Finset.univ fun u _ ↦ (hK_tend s hs u i).mul tendsto_const_nhds).mul
          (hK_tend s hs r j))).sub (tendsto_finsetSum Finset.univ fun r _ ↦
        tendsto_const_nhds.mul (hK_tend s hs r j))).sub (tendsto_finsetSum Finset.univ fun r _ ↦
        (hK_tend s hs r i).mul tendsto_const_nhds))
    · exact tendsto_finsetSum Finset.univ fun r _ ↦
        (tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ fun u _ ↦
          tendsto_const_nhds.mul (hK_tend s hs u i))).mul (hP1 r j)
    · exact tendsto_finsetSum Finset.univ fun r _ ↦ (hP1 i r).mul
        (tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ fun u _ ↦
          tendsto_const_nhds.mul (hK_tend s hs u j)))
    · exact tendsto_finsetSum Finset.univ fun k _ ↦
        tendsto_finsetSum Finset.univ fun r _ ↦
          (tendsto_finsetSum Finset.univ fun u _ ↦
            (tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ fun v _ ↦
              tendsto_const_nhds.mul (hK_tend s hs v i))).mul (hP1 u r)).mul
            (tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ fun v _ ↦
              tendsto_const_nhds.mul (hK_tend s hs v j)))
  have hRHS_int (i j : n) :
      IntegrableOn (fun s ↦ stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
        (Q s) (R s) (M s) (P s) i j) (Set.Icc a b) := by
    have hmeas : AEStronglyMeasurable (fun s ↦ stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
        (fun k ↦ D k s) (Q s) (R s) (M s) (P s) i j) (volume.restrict (Set.Icc a b)) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun m ↦ ((seq (m + 1)).2.2.2.2.2.2.2.1 i j).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ hf_tend s hs i j)
    refine (integrableOn_const (C := F_bnd) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_
    simpa only [Real.norm_eq_abs] using le_of_tendsto (hf_tend s hs i j).abs
      (Eventually.of_forall fun m ↦ hf_bnd m s hs i j)
  have hP_eq (t : ℝ) (ht : t ∈ Set.Icc a b) (i j : n) :
      P t i j = F i j + ∫ s in t..b, stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
        (fun k ↦ D k s) (Q s) (R s) (M s) (P s) i j := by
    have hlim_lhs : Tendsto (fun m : ℕ ↦ P_seq (m + 1) t i j) atTop (𝓝 (P t i j)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (hP_tendsto t ht i j)
    have hlim_rhs : Tendsto (fun m : ℕ ↦ F i j + ∫ s in t..b,
          stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
            (Q s) (R s) (M s) (K_seq (m + 1) s) (P_seq (m + 1) s) i j) atTop
        (𝓝 (F i j + ∫ s in t..b, stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
          (Q s) (R s) (M s) (P s) i j)) := by
      simp_rw [intervalIntegral.integral_of_le ht.2]
      refine tendsto_const_nhds.add (tendsto_integral_of_dominated_convergence (fun _ ↦ F_bnd)
        (fun m ↦ (((seq (m + 1)).2.2.2.2.2.2.2.1 i j).mono_set
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ht.1 le_rfl))).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun m ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          simpa only [Real.norm_eq_abs] using hf_bnd m s ⟨ht.1.trans hs.1.le, hs.2⟩ i j)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          hf_tend s ⟨ht.1.trans hs.1.le, hs.2⟩ i j))
    have hlim_lhs' : Tendsto (fun m : ℕ ↦ F i j + ∫ s in t..b,
          stochRiccatiClosedLoopRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
            (Q s) (R s) (M s) (K_seq (m + 1) s) (P_seq (m + 1) s) i j) atTop (𝓝 (P t i j)) :=
      hlim_lhs.congr fun m ↦ (seq (m + 1)).2.2.2.2.2.2.2.2 t ht i j
    exact tendsto_nhds_unique hlim_lhs' hlim_rhs
  have hP_cont : ContinuousOn P (Set.Icc a b) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    have hint : IntegrableOn (fun s ↦ stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
        (fun k ↦ D k s) (Q s) (R s) (M s) (P s) i j) (Set.uIcc a b) := by
      simpa only [Set.uIcc_of_le hab] using hRHS_int i j
    have hprim : ContinuousOn (fun t ↦ F i j + ∫ s in t..b, stochRiccatiRHS (A s) (B s)
        (fun k ↦ C k s) (fun k ↦ D k s) (Q s) (R s) (M s) (P s) i j) (Set.Icc a b) := by
      refine continuousOn_const.add ?_
      simpa only [Set.uIcc_of_le hab] using
        intervalIntegral.continuousOn_primitive_interval_left hint
    exact hprim.congr fun t ht ↦ hP_eq t ht i j
  exact ⟨P, hP_psd, hP_hess, hab, hP_cont, hRHS_int, hP_eq⟩

end BellmanKalabaEngine

end ProbabilityTheory

end
end
