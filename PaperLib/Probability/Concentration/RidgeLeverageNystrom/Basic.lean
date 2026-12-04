module

public import PaperLib.Analysis.Matrix.EffectiveRank
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Ridge Leverage Scores, Effective Dimension, and Nyström Projection Foundations

Foundational definitions and algebraic/spectral properties for randomized ridge-leverage Nyström
approximation of real positive semidefinite matrices `K : Matrix n n ℝ`:

## Main declarations

- **Ridge leverage scores and effective dimension**:
  `Matrix.kernelRidgeLeverageScore`, `Matrix.kernelRidgeLeverageScore_def`,
  `Matrix.ridgeEffectiveDim`, `Matrix.ridgeEffectiveDim_def`, `Matrix.posDef_add_smul_one`,
  `Matrix.mul_add_smul_one_inv_eq_cfc`, `Matrix.posSemidef_mul_add_smul_one_inv`,
  `Matrix.mul_add_smul_one_inv_le_one`, `Matrix.smul_add_smul_one_inv_nonneg_le_one`,
  `Matrix.kernelRidgeLeverageScore_nonneg`, `Matrix.kernelRidgeLeverageScore_le_one`,
  `Matrix.sum_kernelRidgeLeverageScore_eq_ridgeEffectiveDim`, `Matrix.ridgeEffectiveDim_nonneg`,
  `Matrix.ridgeEffectiveDim_le_card`, `Matrix.ridgeEffectiveDim_eq_sum_eigenvalues`,
  `Matrix.ridgeEffectiveDim_pos`, `Matrix.ridgeEffectiveDim_le_add_tailSum_div`,
  `Matrix.ridgeEffectiveDim_div_le_two_mul`, `Matrix.ridgeEffectiveDim_le_rank`.
- **Ridge leverage sampling measures**:
  `Matrix.kernelRidgeLeveragePMF`, `Matrix.kernelRidgeLeveragePMF_apply`,
  `Matrix.kernelRidgeLeveragePMF_toReal`, `Matrix.kernelRidgeLeverageProductMeasure`,
  `Matrix.kernelRidgeLeverageProductMeasure_def`,
  `Matrix.kernelRidgeLeverageProductMeasure_isProbabilityMeasure`.
- **Nyström approximation and range projection**:
  `Matrix.sampleSelectMatrix`, `Matrix.sampleSelectMatrix_apply`, `Matrix.nystromMatrix`,
  `Matrix.nystromMatrix_def`, `Matrix.nystromMatrix_eq_inv`, `Matrix.posDef_submatrix_of_posDef`,
  `Matrix.nystromSqrtProj`, `Matrix.nystromSqrtProj_def`,
  `Matrix.isHermitian_nystromSqrtProj`, `Matrix.nystromSqrtProj_mul_sqrt_sampleSelectMatrix`,
  `Matrix.nystromSqrtProj_mul_self`, `Matrix.toEuclideanLin_nystromSqrtProj`,
  `Matrix.nystromMatrix_eq_sqrt_mul_nystromSqrtProj_mul_sqrt`,
  `Matrix.sub_nystromMatrix_eq_sqrt_mul_one_sub_nystromSqrtProj_mul_sqrt`,
  `Matrix.posSemidef_sub_nystromMatrix`, `Matrix.posSemidef_nystromMatrix`,
  `Matrix.nystromMatrix_eq_of_range_eq`, `Matrix.range_toEuclideanLin_sqrt_mul_sampleSelectMatrix`,
  `Matrix.nystromMatrix_eq_image`, `Matrix.nystromMatrix_eq_self_of_range_sqrt_le`,
  `Matrix.nystromMatrix_eq_self_of_range_le`.
- **Ridge-normalized square-root summands**:
  `Matrix.ridgeNormalizedSqrt`, `Matrix.ridgeNormalizedSqrt_def`,
  `Matrix.ridgeNormalizedSqrt_mul_self`, `Matrix.sqrt_add_smul_one_mul_ridgeNormalizedSqrt`,
  `Matrix.ridgeNormalizedSqrt_mul_sqrt_add_smul_one`, `Matrix.ridgeLeverageSummand`,
  `Matrix.ridgeLeverageSummand_def`, `Matrix.ridgeLeverageSummand_nonneg`,
  `Matrix.ridgeLeverageSummand_le`, `Matrix.ridgeLeverageSummand_sq_le`,
  `Matrix.single_integral_ridgeLeverageSummand_eq`,
  `Matrix.sum_integral_ridgeLeverageSummand_eq`,
  `Matrix.sum_ridgeLeverageSummand_eq_mul_diagonal_mul`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Ridge Leverage Scores, Effective Dimension, and Spectral Splitting -/

section RidgeLeverageScores

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `i`-th **ridge leverage score** `(K * (K + lam • 1)⁻¹) i i` of a matrix `K` at
regularization `lam`. -/
def kernelRidgeLeverageScore (K : Matrix n n ℝ) (lam : ℝ) (i : n) : ℝ :=
  (K * (K + lam • 1)⁻¹) i i

/-- Definitional formula for `Matrix.kernelRidgeLeverageScore`. -/
theorem kernelRidgeLeverageScore_def (K : Matrix n n ℝ) (lam : ℝ) (i : n) :
    kernelRidgeLeverageScore K lam i = (K * (K + lam • 1)⁻¹) i i := by rfl

/-- The **ridge effective dimension** `tr(K * (K + lam • 1)⁻¹)` of `K` at regularization
`lam`. -/
def ridgeEffectiveDim (K : Matrix n n ℝ) (lam : ℝ) : ℝ :=
  (K * (K + lam • 1)⁻¹).trace

/-- Definitional formula for `Matrix.ridgeEffectiveDim`. -/
theorem ridgeEffectiveDim_def (K : Matrix n n ℝ) (lam : ℝ) :
    ridgeEffectiveDim K lam = (K * (K + lam • 1)⁻¹).trace := by rfl

omit [Fintype n] in
/-- For `K.PosSemidef` and `0 < lam`, the ridge-regularized matrix `K + lam • 1` is positive
definite. -/
theorem posDef_add_smul_one {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (K + lam • (1 : Matrix n n ℝ)).PosDef :=
  PosDef.posSemidef_add hK (PosDef.one.smul hlam)

private lemma add_smul_one_eq_cfc {K : Matrix n n ℝ} (hK : K.PosSemidef) (lam : ℝ) :
    K + lam • (1 : Matrix n n ℝ) = cfc (fun x : ℝ ↦ x + lam) K := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ K) := K.finite_real_spectrum.continuousOn f
  rw [cfc_add K (fun x : ℝ ↦ x) (fun _ : ℝ ↦ lam) (hcont _) (hcont _),
    cfc_id' ℝ K hK.isHermitian.isSelfAdjoint,
    cfc_const lam K hK.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

private lemma add_smul_one_inv_eq_cfc {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    (K + lam • (1 : Matrix n n ℝ))⁻¹ = cfc (fun x : ℝ ↦ (x + lam)⁻¹) K := by
  have hden : ∀ x ∈ spectrum ℝ K, x + lam ≠ 0 := fun x hx ↦
    ne_of_gt (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hK.nonneg hx) hlam)
  rw [add_smul_one_eq_cfc hK lam, nonsing_inv_eq_ringInverse,
    ← cfc_inv (fun x : ℝ ↦ x + lam) K hden (K.finite_real_spectrum.continuousOn _)
      hK.isHermitian.isSelfAdjoint]

/-- Functional-calculus representation `K * (K + lam • 1)⁻¹ = cfc (fun x ↦ x / (x + lam)) K` for
`K.PosSemidef` and `0 < lam`. -/
theorem mul_add_smul_one_inv_eq_cfc {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    K * (K + lam • (1 : Matrix n n ℝ))⁻¹ = cfc (fun x : ℝ ↦ x / (x + lam)) K := by
  rw [add_smul_one_inv_eq_cfc hK hlam, hK.isHermitian.mul_cfc]
  exact cfc_congr fun x _ ↦ (div_eq_mul_inv x (x + lam)).symm

/-- For `K.PosSemidef` and `0 < lam`, `K * (K + lam • 1)⁻¹` is positive semidefinite. -/
theorem posSemidef_mul_add_smul_one_inv {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    (K * (K + lam • (1 : Matrix n n ℝ))⁻¹).PosSemidef := by
  rw [mul_add_smul_one_inv_eq_cfc hK hlam, ← nonneg_iff_posSemidef]
  exact cfc_nonneg fun x hx ↦
    div_nonneg (spectrum_nonneg_of_nonneg hK.nonneg hx)
      (add_nonneg (spectrum_nonneg_of_nonneg hK.nonneg hx) hlam.le)

/-- For `K.PosSemidef` and `0 < lam`, `K * (K + lam • 1)⁻¹ ≤ 1` in the Loewner order. -/
theorem mul_add_smul_one_inv_le_one {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    K * (K + lam • (1 : Matrix n n ℝ))⁻¹ ≤ 1 := by
  rw [mul_add_smul_one_inv_eq_cfc hK hlam, ← cfc_one ℝ K]
  refine cfc_mono (fun x hx ↦ ?_) (K.finite_real_spectrum.continuousOn _)
    (K.finite_real_spectrum.continuousOn _)
  have hx0 := spectrum_nonneg_of_nonneg hK.nonneg hx
  exact (div_le_one (add_pos_of_nonneg_of_pos hx0 hlam)).mpr (le_add_of_nonneg_right hlam.le)

/-- For `K.PosSemidef` and `0 < lam`, `0 ≤ lam • (K + lam • 1)⁻¹ ≤ 1` in the Loewner order. -/
theorem smul_add_smul_one_inv_nonneg_le_one {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    0 ≤ lam • (K + lam • (1 : Matrix n n ℝ))⁻¹ ∧
      lam • (K + lam • (1 : Matrix n n ℝ))⁻¹ ≤ 1 := by
  have hcfc : lam • (K + lam • (1 : Matrix n n ℝ))⁻¹ =
      cfc (fun x : ℝ ↦ lam / (x + lam)) K := by
    rw [add_smul_one_inv_eq_cfc hK hlam,
      ← cfc_const_mul lam (fun x : ℝ ↦ (x + lam)⁻¹) K (K.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ (div_eq_mul_inv lam (x + lam)).symm
  rw [hcfc]
  refine ⟨cfc_nonneg fun x hx ↦ ?_, ?_⟩
  · exact div_nonneg hlam.le (add_nonneg (spectrum_nonneg_of_nonneg hK.nonneg hx) hlam.le)
  · rw [← cfc_one ℝ K]
    refine cfc_mono (fun x hx ↦ ?_) (K.finite_real_spectrum.continuousOn _)
      (K.finite_real_spectrum.continuousOn _)
    have hx0 := spectrum_nonneg_of_nonneg hK.nonneg hx
    exact (div_le_one (add_pos_of_nonneg_of_pos hx0 hlam)).mpr (le_add_of_nonneg_left hx0)

/-- Every ridge leverage score of a positive semidefinite matrix with `0 < lam` is nonnegative. -/
theorem kernelRidgeLeverageScore_nonneg {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) (i : n) :
    0 ≤ kernelRidgeLeverageScore K lam i :=
  (posSemidef_mul_add_smul_one_inv hK hlam).diag_nonneg

/-- Every ridge leverage score of a positive semidefinite matrix with `0 < lam` is at most `1`. -/
theorem kernelRidgeLeverageScore_le_one {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) (i : n) :
    kernelRidgeLeverageScore K lam i ≤ 1 := by
  have hle : (0 : ℝ) ≤ (1 - K * (K + lam • (1 : Matrix n n ℝ))⁻¹) i i :=
    (Matrix.le_iff.mp (mul_add_smul_one_inv_le_one hK hlam)).diag_nonneg
  rw [kernelRidgeLeverageScore_def]
  simpa only [Matrix.sub_apply, Matrix.one_apply_eq, sub_nonneg] using hle

/-- The sum of all ridge leverage scores equals the ridge effective dimension. -/
theorem sum_kernelRidgeLeverageScore_eq_ridgeEffectiveDim (K : Matrix n n ℝ) (lam : ℝ) :
    ∑ i : n, kernelRidgeLeverageScore K lam i = ridgeEffectiveDim K lam := by rfl

/-- The ridge effective dimension of a positive semidefinite matrix with `0 < lam` is
nonnegative. -/
theorem ridgeEffectiveDim_nonneg {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    0 ≤ ridgeEffectiveDim K lam :=
  (posSemidef_mul_add_smul_one_inv hK hlam).trace_nonneg

/-- The ridge effective dimension is at most `Fintype.card n`. -/
theorem ridgeEffectiveDim_le_card {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    ridgeEffectiveDim K lam ≤ (Fintype.card n : ℝ) := by
  rw [← sum_kernelRidgeLeverageScore_eq_ridgeEffectiveDim]
  calc ∑ i : n, kernelRidgeLeverageScore K lam i
      ≤ ∑ _i : n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ kernelRidgeLeverageScore_le_one hK hlam i
    _ = (Fintype.card n : ℝ) := by simp

/-- Spectral formula for the ridge effective dimension in terms of the sorted eigenvalues
`hK.isHermitian.eigenvalues₀`. -/
theorem ridgeEffectiveDim_eq_sum_eigenvalues {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    ridgeEffectiveDim K lam =
      ∑ j : Fin (Fintype.card n),
        hK.isHermitian.eigenvalues₀ j / (hK.isHermitian.eigenvalues₀ j + lam) := by
  rw [ridgeEffectiveDim_def, mul_add_smul_one_inv_eq_cfc hK hlam, hK.isHermitian.trace_cfc,
    ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hK.isHermitian.eigenvalues_apply_equivOfCardEq, RCLike.ofReal_real_eq_id, id_eq]

/-- A nonzero positive semidefinite matrix with `0 < lam` has strictly positive ridge effective
dimension. -/
theorem ridgeEffectiveDim_pos {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (hK_ne : K ≠ 0) :
    0 < ridgeEffectiveDim K lam := by
  refine (ridgeEffectiveDim_nonneg hK hlam).lt_of_ne' fun h0 ↦ hK_ne ?_
  rw [ridgeEffectiveDim_eq_sum_eigenvalues hK hlam] at h0
  have hterm : ∀ j : Fin (Fintype.card n),
      0 ≤ hK.isHermitian.eigenvalues₀ j / (hK.isHermitian.eigenvalues₀ j + lam) := fun j ↦
    div_nonneg (hK.eigenvalues₀_nonneg j) (add_nonneg (hK.eigenvalues₀_nonneg j) hlam.le)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm j).mp h0
  have heig0 : hK.isHermitian.eigenvalues = 0 := by
    ext i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have hmem := hzero (e.symm i) (Finset.mem_univ _)
    have hden : 0 < hK.isHermitian.eigenvalues₀ (e.symm i) + lam :=
      add_pos_of_nonneg_of_pos (hK.eigenvalues₀_nonneg _) hlam
    have hj : hK.isHermitian.eigenvalues₀ (e.symm i) = 0 :=
      (div_eq_zero_iff.mp hmem).resolve_right hden.ne'
    rw [← hK.isHermitian.eigenvalues_apply_equivOfCardEq] at hj
    simpa only [e, Equiv.apply_symm_apply, Pi.zero_apply] using hj
  exact hK.isHermitian.eigenvalues_eq_zero_iff.mp heig0

/-- **Head/tail spectral splitting inequality** for the ridge effective dimension: for any cutoff
`S : ℕ` and `0 < lam`, `ridgeEffectiveDim K lam ≤ S + tailSum / lam` where `tailSum` sums the
sorted eigenvalues from index `S` onward. -/
theorem ridgeEffectiveDim_le_add_tailSum_div {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) (S : ℕ) :
    ridgeEffectiveDim K lam ≤ (S : ℝ) +
      (∑ j : Fin (Fintype.card n),
        if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) / lam := by
  rw [ridgeEffectiveDim_eq_sum_eigenvalues hK hlam, Finset.sum_div]
  let head := Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < S)
  let tail := Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ ¬ (j : ℕ) < S)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < S)]
  have hhead : ∑ j ∈ head,
      hK.isHermitian.eigenvalues₀ j / (hK.isHermitian.eigenvalues₀ j + lam) ≤ (S : ℝ) := by
    have hcard : head.card ≤ S := by
      have hinj : Set.InjOn (fun j : Fin (Fintype.card n) ↦ (j : ℕ)) ↑head :=
        fun _ _ _ _ h ↦ Fin.ext h
      simpa only [Finset.card_range] using
        Finset.card_le_card_of_injOn (fun j : Fin (Fintype.card n) ↦ (j : ℕ))
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) hinj
    calc ∑ j ∈ head, hK.isHermitian.eigenvalues₀ j / (hK.isHermitian.eigenvalues₀ j + lam)
        ≤ ∑ _j ∈ head, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
          (div_le_one (add_pos_of_nonneg_of_pos (hK.eigenvalues₀_nonneg j) hlam)).mpr
            (le_add_of_nonneg_right hlam.le)
      _ = (head.card : ℝ) := by simp
      _ ≤ (S : ℝ) := Nat.cast_le.mpr hcard
  have htail : ∑ j ∈ tail,
      hK.isHermitian.eigenvalues₀ j / (hK.isHermitian.eigenvalues₀ j + lam) ≤
      ∑ j : Fin (Fintype.card n),
        (if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) / lam := by
    have hsum_eq : ∑ j : Fin (Fintype.card n),
        (if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) / lam =
        ∑ j ∈ tail, hK.isHermitian.eigenvalues₀ j / lam := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < S)]
      have h0 : ∑ j ∈ head,
          (if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) / lam = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hlt : (j : ℕ) < S := (Finset.mem_filter.mp hj).2
          simp [not_le.mpr hlt]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hge : S ≤ (j : ℕ) := not_lt.mp (Finset.mem_filter.mp hj).2
      simp [hge]
    rw [hsum_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact div_le_div_of_nonneg_left (hK.eigenvalues₀_nonneg j) hlam
      (le_add_of_nonneg_left (hK.eigenvalues₀_nonneg j))
  exact add_le_add hhead htail

/-- **Head/tail effective-dimension bound**: for `S > 0`, if the eigenvalue tail sum
`tailSum = ∑ j ≥ S, λ_j(K)` is positive and `lam = tailSum / S`, then
`ridgeEffectiveDim K lam ≤ 2 * S`. -/
theorem ridgeEffectiveDim_div_le_two_mul {K : Matrix n n ℝ} (hK : K.PosSemidef) {S : ℕ}
    (hS : 0 < S)
    (htail : 0 < ∑ j : Fin (Fintype.card n),
      if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) :
    let tailSum := ∑ j : Fin (Fintype.card n),
      if S ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0
    ridgeEffectiveDim K (tailSum / (S : ℝ)) ≤ 2 * (S : ℝ) := by
  intro tailSum
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hlam : 0 < tailSum / (S : ℝ) := div_pos htail hS_pos
  have hle := ridgeEffectiveDim_le_add_tailSum_div hK hlam S
  have hdiv : tailSum / (tailSum / (S : ℝ)) = (S : ℝ) := by
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ htail.ne']
  linarith [hle, hdiv]

/-- The ridge effective dimension of a positive semidefinite matrix is at most its rank. -/
theorem ridgeEffectiveDim_le_rank {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    ridgeEffectiveDim K lam ≤ (K.rank : ℝ) := by
  have hle := ridgeEffectiveDim_le_add_tailSum_div hK hlam K.rank
  have htail0 : ∑ j : Fin (Fintype.card n),
      (if K.rank ≤ (j : ℕ) then hK.isHermitian.eigenvalues₀ j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hj
      · exact hK.eigenvalues₀_eq_zero_of_rank_le le_rfl j hj
      · rfl
  rw [htail0, zero_div, add_zero] at hle
  exact hle

end RidgeLeverageScores

/-! ### 2. Ridge Leverage Sampling PMF and Product Measure -/

section RidgeLeveragePMF

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Ridge-leverage sampling PMF**
`p_i = kernelRidgeLeverageScore K lam i / ridgeEffectiveDim K lam`
for `K.PosSemidef`, `0 < lam`, and `K ≠ 0`. -/
def kernelRidgeLeveragePMF {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (hK_ne : K ≠ 0) : PMF n :=
  PMF.ofFintype
    (fun i : n ↦ ENNReal.ofReal (kernelRidgeLeverageScore K lam i / ridgeEffectiveDim K lam))
    (by
      have hdeff := ridgeEffectiveDim_pos hK hlam hK_ne
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
          div_nonneg (kernelRidgeLeverageScore_nonneg hK hlam i) hdeff.le),
        ← Finset.sum_div, sum_kernelRidgeLeverageScore_eq_ridgeEffectiveDim, div_self hdeff.ne',
        ENNReal.ofReal_one])

@[simp, grind =]
theorem kernelRidgeLeveragePMF_apply {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) (hK_ne : K ≠ 0) (i : n) :
    kernelRidgeLeveragePMF hK hlam hK_ne i =
      ENNReal.ofReal (kernelRidgeLeverageScore K lam i / ridgeEffectiveDim K lam) := by
  simp [kernelRidgeLeveragePMF]

theorem kernelRidgeLeveragePMF_toReal {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) (hK_ne : K ≠ 0) (i : n) :
    (kernelRidgeLeveragePMF hK hlam hK_ne i).toReal =
      kernelRidgeLeverageScore K lam i / ridgeEffectiveDim K lam := by
  rw [kernelRidgeLeveragePMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (kernelRidgeLeverageScore_nonneg hK hlam i)
      (ridgeEffectiveDim_pos hK hlam hK_ne).le)]

/-- The i.i.d. product probability measure on `Fin m → n` with marginal
`kernelRidgeLeveragePMF hK hlam hK_ne`. -/
def kernelRidgeLeverageProductMeasure [MeasurableSpace n] {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (hK_ne : K ≠ 0) (m : ℕ) : Measure (Fin m → n) :=
  Measure.pi fun _ : Fin m ↦ (kernelRidgeLeveragePMF hK hlam hK_ne).toMeasure

theorem kernelRidgeLeverageProductMeasure_def [MeasurableSpace n] {K : Matrix n n ℝ}
    (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (hK_ne : K ≠ 0) (m : ℕ) :
    kernelRidgeLeverageProductMeasure hK hlam hK_ne m =
      Measure.pi fun _ : Fin m ↦ (kernelRidgeLeveragePMF hK hlam hK_ne).toMeasure := by rfl

/-- Product of `kernelRidgeLeveragePMF` marginals is a probability measure. -/
instance kernelRidgeLeverageProductMeasure_isProbabilityMeasure [MeasurableSpace n]
    {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (hK_ne : K ≠ 0)
    (m : ℕ) :
    IsProbabilityMeasure (kernelRidgeLeverageProductMeasure hK hlam hK_ne m) := by
  rw [kernelRidgeLeverageProductMeasure_def]; infer_instance

end RidgeLeveragePMF

/-! ### 3. Nyström Approximation Matrix, Range Projection, and Image Invariance -/

section NystromMatrix

/-- Coordinate column-selection matrix `E ω : Matrix n ι ℝ` whose `t`-th column is the
standard basis vector `e_{ω t}`. -/
def sampleSelectMatrix {n ι : Type*} [DecidableEq n] (ω : ι → n) : Matrix n ι ℝ :=
  Matrix.of fun i t ↦ if i = ω t then 1 else 0

@[simp, grind =]
theorem sampleSelectMatrix_apply {n ι : Type*} [DecidableEq n] (ω : ι → n) (i : n) (t : ι) :
    sampleSelectMatrix ω i t = if i = ω t then 1 else 0 := by rfl

private lemma mul_sampleSelectMatrix {m n ι : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (ω : ι → n) :
    M * sampleSelectMatrix ω = M.submatrix id ω := by
  ext i t
  simp [Matrix.mul_apply, sampleSelectMatrix_apply]

private lemma transpose_sampleSelectMatrix_mul {m n ι : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n m ℝ) (ω : ι → n) :
    (sampleSelectMatrix ω)ᵀ * M = M.submatrix ω id := by
  ext t j
  simp [Matrix.mul_apply, sampleSelectMatrix_apply]

/-- The **Nyström approximation matrix**
`K_XC * K_CC⁺ * K_CX = (K.submatrix id ω) * (K.submatrix ω ω)⁺ * (K.submatrix ω id)`
for a sample tuple `ω : ι → n`. -/
def nystromMatrix {n : Type*} (K : Matrix n n ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ω : ι → n) : Matrix n n ℝ :=
  (K.submatrix id ω) * (K.submatrix ω ω).covariancePseudoInverse * (K.submatrix ω id)

/-- Definitional formula for `Matrix.nystromMatrix`. -/
theorem nystromMatrix_def {n : Type*} (K : Matrix n n ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ω : ι → n) :
    nystromMatrix K ω =
      (K.submatrix id ω) * (K.submatrix ω ω).covariancePseudoInverse * (K.submatrix ω id) := by
  rfl

/-- When the sampled principal submatrix `K.submatrix ω ω` is positive definite, the Nyström
approximation uses the ordinary inverse `(K.submatrix ω ω)⁻¹`. -/
theorem nystromMatrix_eq_inv {n : Type*} {K : Matrix n n ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω : ι → n} (hω : (K.submatrix ω ω).PosDef) :
    nystromMatrix K ω =
      (K.submatrix id ω) * (K.submatrix ω ω)⁻¹ * (K.submatrix ω id) := by
  rw [nystromMatrix_def, covariancePseudoInverse_of_posDef hω]

/-- If `K.PosDef` and `ω : ι → n` is injective, then `K.submatrix ω ω` is positive definite. -/
theorem posDef_submatrix_of_posDef {n : Type*} {K : Matrix n n ℝ} (hK : K.PosDef) {ι : Type*}
    {ω : ι → n} (hω : Function.Injective ω) :
    (K.submatrix ω ω).PosDef :=
  hK.submatrix hω

/-- Orthogonal projection matrix onto `range (CFC.sqrt K * sampleSelectMatrix ω)`, defined as
`A * (Aᵀ * A)⁺ * Aᵀ` for `A = CFC.sqrt K * sampleSelectMatrix ω`. -/
def nystromSqrtProj {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → n) : Matrix n n ℝ :=
  let A := CFC.sqrt K * sampleSelectMatrix ω
  A * (Aᵀ * A).covariancePseudoInverse * Aᵀ

/-- Definitional formula for `Matrix.nystromSqrtProj`. -/
theorem nystromSqrtProj_def {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → n) :
    nystromSqrtProj K ω =
      (CFC.sqrt K * sampleSelectMatrix ω) *
        ((CFC.sqrt K * sampleSelectMatrix ω)ᵀ *
          (CFC.sqrt K * sampleSelectMatrix ω)).covariancePseudoInverse *
        (CFC.sqrt K * sampleSelectMatrix ω)ᵀ := by
  rfl

private lemma transpose_mul_self_eq_zero_iff {m r : Type*} [Fintype m]
    (M : Matrix m r ℝ) :
    Mᵀ * M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i j
  have hjj : ∑ a : m, (M a j) ^ 2 = 0 := by
    have := congrFun (congrFun h j) j
    simpa [Matrix.mul_apply, sq] using this
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg (M a j)).mp hjj i
    (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi

/-- `nystromSqrtProj K ω` is symmetric (`IsHermitian`). -/
theorem isHermitian_nystromSqrtProj {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → n) :
    (nystromSqrtProj K ω).IsHermitian := by
  let A := CFC.sqrt K * sampleSelectMatrix ω
  have hC : ((Aᵀ * A).covariancePseudoInverse)ᵀ = (Aᵀ * A).covariancePseudoInverse := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_covariancePseudoInverse (Aᵀ * A)).isHermitian.eq
  change (nystromSqrtProj K ω)ᴴ = nystromSqrtProj K ω
  rw [nystromSqrtProj_def]
  change (A * (Aᵀ * A).covariancePseudoInverse * Aᵀ)ᴴ = A * (Aᵀ * A).covariancePseudoInverse * Aᵀ
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose, hC]
  simp only [A, Matrix.mul_assoc]

private lemma proj_mul_col_eq {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq ι]
    (A : Matrix n ι ℝ) :
    (A * (Aᵀ * A).covariancePseudoInverse * Aᵀ) * A = A := by
  classical
  set C := Aᵀ * A
  have hC : C.PosSemidef := by
    simpa only [C, conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  have hpen1 := mul_covariancePseudoInverse_mul hC
  have hpen2 := covariancePseudoInverse_mul_self_mul C
  have hCp := (posSemidef_covariancePseudoInverse C).isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at hCp
  set P := A * C.covariancePseudoInverse * Aᵀ
  have hD : (A - P * A)ᵀ * (A - P * A) = 0 := by
    have hPT : Pᵀ = P := by
      simp only [P, transpose_mul, transpose_transpose, hCp, Matrix.mul_assoc]
    rw [transpose_sub, transpose_mul, hPT, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : Aᵀ * (P * A) = C := by
      simpa only [P, C, Matrix.mul_assoc] using hpen1
    have h2 : Aᵀ * P * A = C := by
      simpa only [P, C, Matrix.mul_assoc] using hpen1
    have h3 : Aᵀ * P * (P * A) = C := by
      calc Aᵀ * P * (P * A)
          = C * C.covariancePseudoInverse * C * C.covariancePseudoInverse * C := by
              simp only [P, C, Matrix.mul_assoc]
        _ = C := by rw [hpen1, hpen1]
    rw [h1, h2, h3]
    simp [C]
  exact (sub_eq_zero.mp ((transpose_mul_self_eq_zero_iff _).mp hD)).symm

/-- `nystromSqrtProj K ω` acts as the identity on the columns of
`CFC.sqrt K * sampleSelectMatrix ω`. -/
theorem nystromSqrtProj_mul_sqrt_sampleSelectMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → n) :
    nystromSqrtProj K ω * (CFC.sqrt K * sampleSelectMatrix ω) = CFC.sqrt K * sampleSelectMatrix ω :=
  proj_mul_col_eq (CFC.sqrt K * sampleSelectMatrix ω)

/-- `nystromSqrtProj K ω` is idempotent: `P * P = P`. -/
theorem nystromSqrtProj_mul_self {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → n) :
    nystromSqrtProj K ω * nystromSqrtProj K ω = nystromSqrtProj K ω := by
  calc nystromSqrtProj K ω * nystromSqrtProj K ω
      = (nystromSqrtProj K ω * (CFC.sqrt K * sampleSelectMatrix ω)) *
          ((CFC.sqrt K * sampleSelectMatrix ω)ᵀ *
            (CFC.sqrt K * sampleSelectMatrix ω)).covariancePseudoInverse *
          (CFC.sqrt K * sampleSelectMatrix ω)ᵀ := by
        simp only [nystromSqrtProj_def, Matrix.mul_assoc]
    _ = nystromSqrtProj K ω := by
        rw [nystromSqrtProj_mul_sqrt_sampleSelectMatrix, nystromSqrtProj_def]

/-- `(nystromSqrtProj K ω).toEuclideanLin` is the orthogonal projection onto
`LinearMap.range (CFC.sqrt K * sampleSelectMatrix ω).toEuclideanLin`. -/
theorem toEuclideanLin_nystromSqrtProj {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → n) :
    (nystromSqrtProj K ω).toEuclideanLin =
      (LinearMap.range (CFC.sqrt K * sampleSelectMatrix ω).toEuclideanLin).starProjection := by
  set P := nystromSqrtProj K ω
  set A := CFC.sqrt K * sampleSelectMatrix ω
  have hsymm : P.toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (isHermitian_nystromSqrtProj K ω)
  have hidem : P.toEuclideanLin ∘ₗ P.toEuclideanLin = P.toEuclideanLin := by
    rw [show P.toEuclideanLin = toLpLin 2 2 P from rfl, ← toLpLin_mul_same,
      nystromSqrtProj_mul_self]
  have hp : P.toEuclideanLin.IsSymmetricProjection := ⟨hidem, hsymm⟩
  have hrange : LinearMap.range P.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨(((Aᵀ * A).covariancePseudoInverse * Aᵀ).toEuclideanLin) x, ?_⟩
      change A.toEuclideanLin (((Aᵀ * A).covariancePseudoInverse * Aᵀ).toEuclideanLin x) =
        P.toEuclideanLin x
      rw [← LinearMap.comp_apply, show A.toEuclideanLin = toLpLin 2 2 A from rfl,
        show ((Aᵀ * A).covariancePseudoInverse * Aᵀ).toEuclideanLin =
          toLpLin 2 2 ((Aᵀ * A).covariancePseudoInverse * Aᵀ) from rfl,
        ← toLpLin_mul_same, show P = A * ((Aᵀ * A).covariancePseudoInverse * Aᵀ) by
          simp only [P, nystromSqrtProj_def, A, Matrix.mul_assoc]]
    · rintro _ ⟨x, rfl⟩
      refine ⟨A.toEuclideanLin x, ?_⟩
      rw [← LinearMap.comp_apply, show P.toEuclideanLin = toLpLin 2 2 P from rfl,
        show A.toEuclideanLin = toLpLin 2 2 A from rfl, ← toLpLin_mul_same,
        nystromSqrtProj_mul_sqrt_sampleSelectMatrix]
  exact hp.ext (Submodule.isSymmetricProjection_starProjection (LinearMap.range A.toEuclideanLin))
    (hrange.trans (Submodule.range_starProjection _).symm)

/-- Spectral-square-root factorization of the Nyström approximation for `K.PosSemidef`:
`nystromMatrix K ω = CFC.sqrt K * nystromSqrtProj K ω * CFC.sqrt K`. -/
theorem nystromMatrix_eq_sqrt_mul_nystromSqrtProj_mul_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℝ} (hK : K.PosSemidef) {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → n) :
    nystromMatrix K ω = CFC.sqrt K * nystromSqrtProj K ω * CFC.sqrt K := by
  have hsq : CFC.sqrt K * CFC.sqrt K = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  have hST : (CFC.sqrt K)ᵀ = CFC.sqrt K := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq]
  have hKC : K.submatrix id ω = CFC.sqrt K * (CFC.sqrt K * sampleSelectMatrix ω) := by
    rw [← mul_sampleSelectMatrix, ← Matrix.mul_assoc, hsq]
  have hCK : K.submatrix ω id = (CFC.sqrt K * sampleSelectMatrix ω)ᵀ * CFC.sqrt K := by
    rw [transpose_mul, hST, ← transpose_sampleSelectMatrix_mul, Matrix.mul_assoc, hsq]
  have hCC : K.submatrix ω ω =
      (CFC.sqrt K * sampleSelectMatrix ω)ᵀ * (CFC.sqrt K * sampleSelectMatrix ω) := by
    rw [transpose_mul, hST, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt K),
      hsq, mul_sampleSelectMatrix, transpose_sampleSelectMatrix_mul, submatrix_submatrix]
    rfl
  rw [nystromMatrix_def, hKC, hCK, hCC, nystromSqrtProj_def]
  simp only [Matrix.mul_assoc]

/-- Spectral-square-root factorization of the Nyström residual for `K.PosSemidef`:
`K - nystromMatrix K ω = CFC.sqrt K * (1 - nystromSqrtProj K ω) * CFC.sqrt K`. -/
theorem sub_nystromMatrix_eq_sqrt_mul_one_sub_nystromSqrtProj_mul_sqrt {n : Type*} [Fintype n]
    [DecidableEq n] {K : Matrix n n ℝ} (hK : K.PosSemidef) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ω : ι → n) :
    K - nystromMatrix K ω =
      CFC.sqrt K * (1 - nystromSqrtProj K ω) * CFC.sqrt K := by
  have hsq : CFC.sqrt K * CFC.sqrt K = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  rw [nystromMatrix_eq_sqrt_mul_nystromSqrtProj_mul_sqrt hK ω, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hsq]

/-- For `K.PosSemidef`, the Nyström approximation residual `K - nystromMatrix K ω` is positive
semidefinite (`nystromMatrix K ω ≤ K`). -/
theorem posSemidef_sub_nystromMatrix {n : Type*} [Finite n] {K : Matrix n n ℝ}
    (hK : K.PosSemidef) {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → n) :
    (K - nystromMatrix K ω).PosSemidef := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  set Q := (1 : Matrix n n ℝ) - nystromSqrtProj K ω
  have hQ_herm : Q.IsHermitian := isHermitian_one.sub (isHermitian_nystromSqrtProj K ω)
  have hQ_idem : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      nystromSqrtProj_mul_self]
    abel
  have hS : (CFC.sqrt K)ᴴ = CFC.sqrt K :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq
  have hfac : K - nystromMatrix K ω = (Q * CFC.sqrt K)ᴴ * (Q * CFC.sqrt K) := by
    calc K - nystromMatrix K ω
        = CFC.sqrt K * Q * CFC.sqrt K :=
          sub_nystromMatrix_eq_sqrt_mul_one_sub_nystromSqrtProj_mul_sqrt hK ω
      _ = CFC.sqrt K * (Q * Q) * CFC.sqrt K := by rw [hQ_idem]
      _ = (Q * CFC.sqrt K)ᴴ * (Q * CFC.sqrt K) := by
          rw [conjTranspose_mul, hS, hQ_herm.eq]; simp only [Matrix.mul_assoc]
  rw [hfac]
  exact posSemidef_conjTranspose_mul_self _

/-- For `K.PosSemidef`, the Nyström approximation `nystromMatrix K ω` is positive semidefinite. -/
theorem posSemidef_nystromMatrix {n : Type*} [Finite n] {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → n) :
    (nystromMatrix K ω).PosSemidef := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  set P := nystromSqrtProj K ω
  have hP_herm : P.IsHermitian := isHermitian_nystromSqrtProj K ω
  have hS : (CFC.sqrt K)ᴴ = CFC.sqrt K :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq
  have hfac : nystromMatrix K ω = (P * CFC.sqrt K)ᴴ * (P * CFC.sqrt K) := by
    calc nystromMatrix K ω
        = CFC.sqrt K * P * CFC.sqrt K :=
          nystromMatrix_eq_sqrt_mul_nystromSqrtProj_mul_sqrt hK ω
      _ = CFC.sqrt K * (P * P) * CFC.sqrt K := by rw [nystromSqrtProj_mul_self]
      _ = (P * CFC.sqrt K)ᴴ * (P * CFC.sqrt K) := by
          rw [conjTranspose_mul, hS, hP_herm.eq]; simp only [Matrix.mul_assoc]
  rw [hfac]
  exact posSemidef_conjTranspose_mul_self _

private lemma starProjection_congr_submodule {n : Type*} [Fintype n]
    {U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ n)} (h : U₁ = U₂) :
    (U₁.starProjection : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) = U₂.starProjection := by
  subst h; rfl

/-- The Nyström approximation depends only on
`LinearMap.range (CFC.sqrt K * sampleSelectMatrix ω)`. -/
theorem nystromMatrix_eq_of_range_eq {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℝ}
    (hK : K.PosSemidef) {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {ω₁ : ι₁ → n} {ω₂ : ι₂ → n}
    (hrange : LinearMap.range (CFC.sqrt K * sampleSelectMatrix ω₁).toEuclideanLin =
      LinearMap.range (CFC.sqrt K * sampleSelectMatrix ω₂).toEuclideanLin) :
    nystromMatrix K ω₁ = nystromMatrix K ω₂ := by
  have hp : (nystromSqrtProj K ω₁).toEuclideanLin = (nystromSqrtProj K ω₂).toEuclideanLin := by
    rw [toEuclideanLin_nystromSqrtProj, toEuclideanLin_nystromSqrtProj]
    exact starProjection_congr_submodule hrange
  have hproj : nystromSqrtProj K ω₁ = nystromSqrtProj K ω₂ := Matrix.toEuclideanLin.injective hp
  rw [nystromMatrix_eq_sqrt_mul_nystromSqrtProj_mul_sqrt hK ω₁,
    nystromMatrix_eq_sqrt_mul_nystromSqrtProj_mul_sqrt hK ω₂, hproj]

private lemma range_toEuclideanLin_sampleSelectMatrix {n ι : Type*} [DecidableEq n]
    [Fintype ι] [DecidableEq ι] (ω : ι → n) :
    LinearMap.range (sampleSelectMatrix ω).toEuclideanLin =
      Submodule.span ℝ ((fun i : n ↦ EuclideanSpace.single i (1 : ℝ)) '' Set.range ω) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hsum : (sampleSelectMatrix ω).toEuclideanLin x =
        ∑ t : ι, x t • EuclideanSpace.single (ω t) (1 : ℝ) := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, sampleSelectMatrix_apply,
        EuclideanSpace.single]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      split_ifs <;> simp [mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨ω t, ⟨t, rfl⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, ⟨t, rfl⟩, rfl⟩
    refine ⟨EuclideanSpace.single t (1 : ℝ), ?_⟩
    ext j
    simp [toEuclideanLin, toLpLin_apply, sampleSelectMatrix_apply, EuclideanSpace.single,
      PiLp.single_apply]

/-- The range of `(CFC.sqrt K * sampleSelectMatrix ω).toEuclideanLin` equals the image of
`LinearMap.range (sampleSelectMatrix ω).toEuclideanLin` under
`(CFC.sqrt K).toEuclideanLin`. -/
theorem range_toEuclideanLin_sqrt_mul_sampleSelectMatrix {n ι : Type*} [Fintype n]
    [DecidableEq n] [Fintype ι] [DecidableEq ι] (K : Matrix n n ℝ) (ω : ι → n) :
    LinearMap.range (CFC.sqrt K * sampleSelectMatrix ω).toEuclideanLin =
      Submodule.map (CFC.sqrt K).toEuclideanLin
        (LinearMap.range (sampleSelectMatrix ω).toEuclideanLin) := by
  rw [show (CFC.sqrt K * sampleSelectMatrix ω).toEuclideanLin =
    (CFC.sqrt K).toEuclideanLin ∘ₗ (sampleSelectMatrix ω).toEuclideanLin by
      rw [show (CFC.sqrt K * sampleSelectMatrix ω).toEuclideanLin =
          toLpLin 2 2 (CFC.sqrt K * sampleSelectMatrix ω) from rfl, toLpLin_mul_same],
    LinearMap.range_comp]

/-- **Image invariance of the Nyström approximation**: sampling tuples with identical index
images (`Set.range ω₁ = Set.range ω₂`, including duplicates and reorderings) yield identical
Nyström matrices. -/
theorem nystromMatrix_eq_image {n : Type*} [Finite n] {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {ω₁ : ι₁ → n} {ω₂ : ι₂ → n} (him : Set.range ω₁ = Set.range ω₂) :
    nystromMatrix K ω₁ = nystromMatrix K ω₂ := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  refine nystromMatrix_eq_of_range_eq hK ?_
  rw [range_toEuclideanLin_sqrt_mul_sampleSelectMatrix,
    range_toEuclideanLin_sqrt_mul_sampleSelectMatrix, range_toEuclideanLin_sampleSelectMatrix,
    range_toEuclideanLin_sampleSelectMatrix, him]

/-- If `range (CFC.sqrt K) ≤ range (CFC.sqrt K * sampleSelectMatrix ω)`, then
`nystromMatrix K ω = K`. -/
theorem nystromMatrix_eq_self_of_range_sqrt_le {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℝ} (hK : K.PosSemidef) {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → n)
    (hle : LinearMap.range (CFC.sqrt K).toEuclideanLin ≤
      LinearMap.range (CFC.sqrt K * sampleSelectMatrix ω).toEuclideanLin) :
    nystromMatrix K ω = K := by
  have hmul : nystromSqrtProj K ω * CFC.sqrt K = CFC.sqrt K := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    have hmem : (CFC.sqrt K).toEuclideanLin x ∈
        LinearMap.range (CFC.sqrt K * sampleSelectMatrix ω).toEuclideanLin := hle ⟨x, rfl⟩
    rw [show (nystromSqrtProj K ω * CFC.sqrt K).toEuclideanLin x =
        (nystromSqrtProj K ω).toEuclideanLin ((CFC.sqrt K).toEuclideanLin x) by
          rw [← LinearMap.comp_apply,
            show (nystromSqrtProj K ω * CFC.sqrt K).toEuclideanLin =
              toLpLin 2 2 (nystromSqrtProj K ω * CFC.sqrt K) from rfl,
            toLpLin_mul_same],
      toEuclideanLin_nystromSqrtProj]
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  rw [nystromMatrix_eq_sqrt_mul_nystromSqrtProj_mul_sqrt hK ω, Matrix.mul_assoc, hmul,
    CFC.sqrt_mul_sqrt_self K hK.nonneg]

/-- If `range K ≤ range (K.submatrix id ω)`, then the Nyström approximation recovers `K`
exactly (`nystromMatrix K ω = K`). -/
theorem nystromMatrix_eq_self_of_range_le {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℝ} (hK : K.PosSemidef) {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → n)
    (hle : LinearMap.range K.toEuclideanLin ≤
      LinearMap.range (K.submatrix id ω).toEuclideanLin) :
    nystromMatrix K ω = K := by
  set A := CFC.sqrt K * sampleSelectMatrix ω
  have hAK : LinearMap.range A.toEuclideanLin ≤ LinearMap.range (CFC.sqrt K).toEuclideanLin := by
    rw [show A.toEuclideanLin =
        (CFC.sqrt K).toEuclideanLin ∘ₗ (sampleSelectMatrix ω).toEuclideanLin by
      rw [show A.toEuclideanLin = toLpLin 2 2 A from rfl, toLpLin_mul_same]]
    exact LinearMap.range_comp_le_range _ _
  have hmap : LinearMap.range (CFC.sqrt K).toEuclideanLin ≤
      Submodule.map (CFC.sqrt K).toEuclideanLin (LinearMap.range A.toEuclideanLin) := by
    rw [hK.range_toEuclideanLin_sqrt]
    refine hle.trans ?_
    rw [show K.submatrix id ω = CFC.sqrt K * A by
      rw [← mul_sampleSelectMatrix, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self K hK.nonneg],
      show (CFC.sqrt K * A).toEuclideanLin = (CFC.sqrt K).toEuclideanLin ∘ₗ A.toEuclideanLin by
        rw [show (CFC.sqrt K * A).toEuclideanLin = toLpLin 2 2 (CFC.sqrt K * A) from rfl,
          toLpLin_mul_same],
      LinearMap.range_comp]
  have hfin : Module.finrank ℝ (LinearMap.range (CFC.sqrt K).toEuclideanLin) ≤
      Module.finrank ℝ (LinearMap.range A.toEuclideanLin) :=
    (Submodule.finrank_mono hmap).trans (Submodule.finrank_map_le _ _)
  exact nystromMatrix_eq_self_of_range_sqrt_le hK ω
    (Submodule.eq_of_le_of_finrank_le hAK hfin).symm.le

end NystromMatrix

/-! ### 4. Randomized Ridge-Leverage Nyström Bounds and Exact Recovery -/

section RidgeLeverageNystrom

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Ridge-normalized spectral square root `Φ = cfc (fun x ↦ √(x / (x + lam))) K` satisfying
`Φ * Φ = K * (K + lam • 1)⁻¹` and `CFC.sqrt (K + lam • 1) * Φ = CFC.sqrt K`. -/
def ridgeNormalizedSqrt (K : Matrix n n ℝ) (lam : ℝ) : Matrix n n ℝ :=
  cfc (fun x : ℝ ↦ Real.sqrt (x / (x + lam))) K

/-- Definitional formula for `Matrix.ridgeNormalizedSqrt`. -/
theorem ridgeNormalizedSqrt_def (K : Matrix n n ℝ) (lam : ℝ) :
    ridgeNormalizedSqrt K lam = cfc (fun x : ℝ ↦ Real.sqrt (x / (x + lam))) K := by rfl

private lemma posSemidef_ridgeNormalizedSqrt (K : Matrix n n ℝ) (lam : ℝ) :
    (ridgeNormalizedSqrt K lam).PosSemidef := by
  rw [ridgeNormalizedSqrt_def, ← nonneg_iff_posSemidef]
  exact cfc_nonneg fun x _ ↦ Real.sqrt_nonneg _

/-- Squaring `ridgeNormalizedSqrt K lam` yields `K * (K + lam • 1)⁻¹`. -/
theorem ridgeNormalizedSqrt_mul_self {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    ridgeNormalizedSqrt K lam * ridgeNormalizedSqrt K lam =
      K * (K + lam • (1 : Matrix n n ℝ))⁻¹ := by
  rw [ridgeNormalizedSqrt_def, ← cfc_mul _ _ _ (K.finite_real_spectrum.continuousOn _)
      (K.finite_real_spectrum.continuousOn _), mul_add_smul_one_inv_eq_cfc hK hlam]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 := spectrum_nonneg_of_nonneg hK.nonneg hx
  exact Real.mul_self_sqrt (div_nonneg hx0 (add_nonneg hx0 hlam.le))

private lemma sqrt_add_smul_one_eq_cfc {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) :
    CFC.sqrt (K + lam • (1 : Matrix n n ℝ)) = cfc (fun x : ℝ ↦ Real.sqrt (x + lam)) K := by
  rw [CFC.sqrt_eq_iff (K + lam • (1 : Matrix n n ℝ)) (cfc (fun x : ℝ ↦ Real.sqrt (x + lam)) K)
      (posDef_add_smul_one hK hlam).posSemidef.nonneg (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _),
    ← cfc_mul _ _ _ (K.finite_real_spectrum.continuousOn _)
      (K.finite_real_spectrum.continuousOn _), add_smul_one_eq_cfc hK lam]
  exact cfc_congr fun x hx ↦
    Real.mul_self_sqrt (add_nonneg (spectrum_nonneg_of_nonneg hK.nonneg hx) hlam.le)

private lemma sqrt_eq_cfc_real {K : Matrix n n ℝ} (hK : K.PosSemidef) :
    CFC.sqrt K = cfc Real.sqrt K := by
  rw [CFC.sqrt_eq_iff K (cfc Real.sqrt K) hK.nonneg (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _),
    ← cfc_mul _ _ _ (K.finite_real_spectrum.continuousOn _)
      (K.finite_real_spectrum.continuousOn _)]
  calc cfc (fun x ↦ Real.sqrt x * Real.sqrt x) K
      = cfc (fun x ↦ x) K :=
        cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hK.nonneg hx)
    _ = K := cfc_id' ℝ K hK.isHermitian.isSelfAdjoint

/-- Left-multiplying `ridgeNormalizedSqrt K lam` by `CFC.sqrt (K + lam • 1)` gives
`CFC.sqrt K`. -/
theorem sqrt_add_smul_one_mul_ridgeNormalizedSqrt {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    CFC.sqrt (K + lam • (1 : Matrix n n ℝ)) * ridgeNormalizedSqrt K lam = CFC.sqrt K := by
  rw [sqrt_add_smul_one_eq_cfc hK hlam, ridgeNormalizedSqrt_def, sqrt_eq_cfc_real hK,
    ← cfc_mul _ _ _ (K.finite_real_spectrum.continuousOn _)
      (K.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 := spectrum_nonneg_of_nonneg hK.nonneg hx
  have hden : 0 < x + lam := add_pos_of_nonneg_of_pos hx0 hlam
  rw [← Real.sqrt_mul hden.le, mul_div_cancel₀ x hden.ne']

/-- Right-multiplying `ridgeNormalizedSqrt K lam` by `CFC.sqrt (K + lam • 1)` gives
`CFC.sqrt K`. -/
theorem ridgeNormalizedSqrt_mul_sqrt_add_smul_one {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    ridgeNormalizedSqrt K lam * CFC.sqrt (K + lam • (1 : Matrix n n ℝ)) = CFC.sqrt K := by
  rw [sqrt_add_smul_one_eq_cfc hK hlam, ridgeNormalizedSqrt_def, sqrt_eq_cfc_real hK,
    ← cfc_mul _ _ _ (K.finite_real_spectrum.continuousOn _)
      (K.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 := spectrum_nonneg_of_nonneg hK.nonneg hx
  have hden : 0 < x + lam := add_pos_of_nonneg_of_pos hx0 hlam
  rw [← Real.sqrt_mul (div_nonneg hx0 hden.le), div_mul_cancel₀ x hden.ne']

private lemma dotProduct_ridgeNormalizedSqrt_row_self {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (i : n) :
    ridgeNormalizedSqrt K lam i ⬝ᵥ ridgeNormalizedSqrt K lam i =
      kernelRidgeLeverageScore K lam i := by
  have hsymm := (posSemidef_ridgeNormalizedSqrt K lam).isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at hsymm
  calc ridgeNormalizedSqrt K lam i ⬝ᵥ ridgeNormalizedSqrt K lam i
      = ∑ j : n, ridgeNormalizedSqrt K lam i j * ridgeNormalizedSqrt K lam j i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show ridgeNormalizedSqrt K lam j i = (ridgeNormalizedSqrt K lam)ᵀ i j from rfl, hsymm]
    _ = (ridgeNormalizedSqrt K lam * ridgeNormalizedSqrt K lam) i i := by
        rw [Matrix.mul_apply]
    _ = kernelRidgeLeverageScore K lam i := by
        rw [ridgeNormalizedSqrt_mul_self hK hlam, kernelRidgeLeverageScore_def]

/-- Rank-one summand matrix for coordinate `t : Fin m` in the ridge-leverage Matrix Bernstein
argument: `(m * p (ω t))⁻¹ • vecMulVec (Φ (ω t)) (Φ (ω t))`. -/
def ridgeLeverageSummand {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (hK_ne : K ≠ 0) (m : ℕ) (t : Fin m) (ω : Fin m → n) : Matrix n n ℝ :=
  (((m : ℝ) * (kernelRidgeLeveragePMF hK hlam hK_ne (ω t)).toReal)⁻¹) •
    Matrix.vecMulVec (ridgeNormalizedSqrt K lam (ω t)) (ridgeNormalizedSqrt K lam (ω t))

/-- Definitional formula for `Matrix.ridgeLeverageSummand`. -/
theorem ridgeLeverageSummand_def {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) (hK_ne : K ≠ 0) (m : ℕ) (t : Fin m) (ω : Fin m → n) :
    ridgeLeverageSummand hK hlam hK_ne m t ω =
      (((m : ℝ) * (kernelRidgeLeveragePMF hK hlam hK_ne (ω t)).toReal)⁻¹) •
        Matrix.vecMulVec (ridgeNormalizedSqrt K lam (ω t)) (ridgeNormalizedSqrt K lam (ω t)) := by
  rfl

/-- Every `ridgeLeverageSummand` matrix is Loewner-nonnegative (`PosSemidef`). -/
theorem ridgeLeverageSummand_nonneg {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) (hK_ne : K ≠ 0) (m : ℕ) (t : Fin m) (ω : Fin m → n) :
    0 ≤ ridgeLeverageSummand hK hlam hK_ne m t ω := by
  rw [ridgeLeverageSummand_def, Matrix.nonneg_iff_posSemidef]
  have hv : (Matrix.vecMulVec (ridgeNormalizedSqrt K lam (ω t))
      (ridgeNormalizedSqrt K lam (ω t))).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (ridgeNormalizedSqrt K lam (ω t))
  exact hv.smul (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg m) ENNReal.toReal_nonneg))

private lemma vecMulVec_self_le_dotProduct_smul_one (v : n → ℝ) :
    Matrix.vecMulVec v v ≤ (v ⬝ᵥ v) • (1 : Matrix n n ℝ) := by
  rw [Matrix.le_iff]
  have hH : ((v ⬝ᵥ v) • (1 : Matrix n n ℝ) - Matrix.vecMulVec v v).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_one,
      conjTranspose_eq_transpose_of_trivial]
    have hV : (Matrix.vecMulVec v v)ᵀ = Matrix.vecMulVec v v := by
      ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
    rw [hV]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub, star_trivial,
    dotProduct_smul, smul_eq_mul,
    show x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (v ⬝ᵥ x) ^ 2 by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
      calc ∑ i : n, x i * ∑ j : n, v i * v j * x j
          = ∑ i : n, (x i * v i) * ∑ j : n, v j * x j :=
              Finset.sum_congr rfl fun i _ ↦ by simp only [Finset.mul_sum, mul_assoc]
        _ = (v ⬝ᵥ x) ^ 2 := by
              rw [← Finset.sum_mul, sq]
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _,
    sub_nonneg]
  exact (sq_abs (v ⬝ᵥ x)).symm ▸ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
      (fun j ↦ |v j|) (fun j ↦ |x j|)
    have h1 : |v ⬝ᵥ x| ≤ ∑ j : n, |v j| * |x j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    calc |v ⬝ᵥ x| ^ 2 ≤ (∑ j : n, |v j| * |x j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (∑ j : n, |v j| ^ 2) * ∑ j : n, |x j| ^ 2 := hcs
      _ = (v ⬝ᵥ v) * (x ⬝ᵥ x) := by simp [dotProduct, sq]

/-- Uniform spectral upper bound `ridgeLeverageSummand ≤ (ridgeEffectiveDim K lam / m) • 1` for
`0 < m`. -/
theorem ridgeLeverageSummand_le {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (hK_ne : K ≠ 0) {m : ℕ} (hm : 0 < m) (t : Fin m) (ω : Fin m → n) :
    ridgeLeverageSummand hK hlam hK_ne m t ω ≤
      (ridgeEffectiveDim K lam / (m : ℝ)) • (1 : Matrix n n ℝ) := by
  rw [ridgeLeverageSummand_def]
  set i := ω t
  set p := (kernelRidgeLeveragePMF hK hlam hK_ne i).toReal
  set c : ℝ := ((m : ℝ) * p)⁻¹
  have hp_nn : 0 ≤ p := ENNReal.toReal_nonneg
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg m) hp_nn)
  have hbase : Matrix.vecMulVec (ridgeNormalizedSqrt K lam i) (ridgeNormalizedSqrt K lam i) ≤
      kernelRidgeLeverageScore K lam i • (1 : Matrix n n ℝ) := by
    simpa only [dotProduct_ridgeNormalizedSqrt_row_self hK hlam i] using
      vecMulVec_self_le_dotProduct_smul_one (ridgeNormalizedSqrt K lam i)
  have hmul : c • Matrix.vecMulVec (ridgeNormalizedSqrt K lam i) (ridgeNormalizedSqrt K lam i) ≤
      (c * kernelRidgeLeverageScore K lam i) • (1 : Matrix n n ℝ) := by
    rw [Matrix.le_iff, ← smul_smul, ← smul_sub]
    exact (Matrix.le_iff.mp hbase).smul hc_nn
  refine hmul.trans ?_
  rw [Matrix.le_iff, ← sub_smul]
  refine PosSemidef.one.smul (sub_nonneg.mpr ?_)
  by_cases hlev : kernelRidgeLeverageScore K lam i = 0
  · rw [hlev, mul_zero]
    exact div_nonneg (ridgeEffectiveDim_nonneg hK hlam) (Nat.cast_nonneg m)
  · have hdeff := ridgeEffectiveDim_pos hK hlam hK_ne
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have heq : c * kernelRidgeLeverageScore K lam i = ridgeEffectiveDim K lam / (m : ℝ) := by
      simp only [c, p, kernelRidgeLeveragePMF_toReal]
      field_simp [hm0, hlev, hdeff.ne']
    exact heq.le

/-- Quadratic Loewner bound `(ridgeLeverageSummand ...)^2 ≤ (d_eff / m) • summand`. -/
theorem ridgeLeverageSummand_sq_le {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) (hK_ne : K ≠ 0) {m : ℕ} (hm : 0 < m) (t : Fin m) (ω : Fin m → n) :
    (ridgeLeverageSummand hK hlam hK_ne m t ω) ^ 2 ≤
      (ridgeEffectiveDim K lam / (m : ℝ)) • ridgeLeverageSummand hK hlam hK_ne m t ω := by
  rw [ridgeLeverageSummand_def]
  set i := ω t
  set v := ridgeNormalizedSqrt K lam i
  set p := (kernelRidgeLeveragePMF hK hlam hK_ne i).toReal
  set c : ℝ := ((m : ℝ) * p)⁻¹
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg m) ENNReal.toReal_nonneg)
  have hsq : (c • Matrix.vecMulVec v v) ^ 2 = (c * (v ⬝ᵥ v)) • (c • Matrix.vecMulVec v v) := by
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec]
    ext a b; simp [Matrix.vecMulVec_apply]; ring
  rw [hsq, Matrix.le_iff, ← sub_smul]
  have hv : (Matrix.vecMulVec v v).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star v
  refine (hv.smul hc_nn).smul (sub_nonneg.mpr ?_)
  rw [dotProduct_ridgeNormalizedSqrt_row_self hK hlam i]
  by_cases hlev : kernelRidgeLeverageScore K lam i = 0
  · rw [hlev, mul_zero]
    exact div_nonneg (ridgeEffectiveDim_nonneg hK hlam) (Nat.cast_nonneg m)
  · have hdeff := ridgeEffectiveDim_pos hK hlam hK_ne
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have heq : c * kernelRidgeLeverageScore K lam i = ridgeEffectiveDim K lam / (m : ℝ) := by
      simp only [c, p, kernelRidgeLeveragePMF_toReal]
      field_simp [hm0, hlev, hdeff.ne']
    exact heq.le

/-- Expected value of a single ridge-leverage summand is
`(m : ℝ)⁻¹ • (K * (K + lam • 1)⁻¹)`. -/
theorem single_integral_ridgeLeverageSummand_eq [MeasurableSpace n]
    [DiscreteMeasurableSpace n] {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (hK_ne : K ≠ 0) {m : ℕ} (hm : 0 < m) (t : Fin m) :
    ∫ ω, ridgeLeverageSummand hK hlam hK_ne m t ω
        ∂(kernelRidgeLeverageProductMeasure hK hlam hK_ne m) =
      ((m : ℝ)⁻¹) • (K * (K + lam • (1 : Matrix n n ℝ))⁻¹) := by
  let g : n → Matrix n n ℝ := fun i ↦
    (((m : ℝ) * (kernelRidgeLeveragePMF hK hlam hK_ne i).toReal)⁻¹) •
      Matrix.vecMulVec (ridgeNormalizedSqrt K lam i) (ridgeNormalizedSqrt K lam i)
  have hmp := measurePreserving_eval
    (fun _ : Fin m ↦ (kernelRidgeLeveragePMF hK hlam hK_ne).toMeasure) t
  have himap : ∫ ω, ridgeLeverageSummand hK hlam hK_ne m t ω
        ∂(kernelRidgeLeverageProductMeasure hK hlam hK_ne m) =
      ∫ i, g i ∂(kernelRidgeLeveragePMF hK hlam hK_ne).toMeasure := by
    rw [← hmp.map_eq, kernelRidgeLeverageProductMeasure_def]
    exact (integral_map
      (μ := Measure.pi fun _ : Fin m ↦ (kernelRidgeLeveragePMF hK hlam hK_ne).toMeasure)
      (measurable_pi_apply t).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable).symm
  rw [himap, PMF.integral_eq_sum]
  have hterm (i : n) :
      (kernelRidgeLeveragePMF hK hlam hK_ne i).toReal • g i =
        ((m : ℝ)⁻¹) •
          Matrix.vecMulVec (ridgeNormalizedSqrt K lam i) (ridgeNormalizedSqrt K lam i) := by
    set p := (kernelRidgeLeveragePMF hK hlam hK_ne i).toReal
    by_cases hpi : p = 0
    · have hdeff := ridgeEffectiveDim_pos hK hlam hK_ne
      have hlev : kernelRidgeLeverageScore K lam i = 0 := by
        have h1 : kernelRidgeLeverageScore K lam i / ridgeEffectiveDim K lam = 0 := by
          simpa only [p, kernelRidgeLeveragePMF_toReal] using hpi
        exact (div_eq_zero_iff.mp h1).resolve_right hdeff.ne'
      have hdot : ridgeNormalizedSqrt K lam i ⬝ᵥ ridgeNormalizedSqrt K lam i = 0 := by
        rw [dotProduct_ridgeNormalizedSqrt_row_self hK hlam i, hlev]
      have hrow : ridgeNormalizedSqrt K lam i = 0 := by
        ext j
        have hj : ∑ a : n, (ridgeNormalizedSqrt K lam i a) ^ 2 = 0 := by
          simpa [dotProduct, sq] using hdot
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          sq_nonneg (ridgeNormalizedSqrt K lam i a)).mp hj j (Finset.mem_univ j))
      simp [g, p, hpi, hrow]
    · simp only [g, smul_smul]
      congr 1
      change p * (((m : ℝ) * p)⁻¹) = (m : ℝ)⁻¹
      field_simp [Nat.cast_ne_zero.mpr hm.ne', hpi]
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1
  rw [← ridgeNormalizedSqrt_mul_self hK hlam]
  ext a b
  rw [Matrix.sum_apply, Matrix.mul_apply]
  have hsymm := (posSemidef_ridgeNormalizedSqrt K lam).isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at hsymm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.vecMulVec_apply, show ridgeNormalizedSqrt K lam i a =
    (ridgeNormalizedSqrt K lam)ᵀ a i from rfl, hsymm]

/-- **Unbiasedness of ridge-leverage summands**: the expected sum equals `K * (K + lam • 1)⁻¹`. -/
theorem sum_integral_ridgeLeverageSummand_eq [MeasurableSpace n] [DiscreteMeasurableSpace n]
    {K : Matrix n n ℝ} (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (hK_ne : K ≠ 0)
    {m : ℕ} (hm : 0 < m) :
    ∑ t : Fin m, ∫ ω, ridgeLeverageSummand hK hlam hK_ne m t ω
        ∂(kernelRidgeLeverageProductMeasure hK hlam hK_ne m) =
      K * (K + lam • (1 : Matrix n n ℝ))⁻¹ := by
  simp_rw [single_integral_ridgeLeverageSummand_eq hK hlam hK_ne hm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]

/-- Matrix factorization of the ridge-leverage summand sum as `Φ * S * D * Sᵀ * Φ`. -/
theorem sum_ridgeLeverageSummand_eq_mul_diagonal_mul {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (hK_ne : K ≠ 0) (m : ℕ) (ω : Fin m → n) :
    ∑ t : Fin m, ridgeLeverageSummand hK hlam hK_ne m t ω =
      ridgeNormalizedSqrt K lam * sampleSelectMatrix ω *
        Matrix.diagonal (fun t : Fin m ↦
          ((m : ℝ) * (kernelRidgeLeveragePMF hK hlam hK_ne (ω t)).toReal)⁻¹) *
        (sampleSelectMatrix ω)ᵀ * ridgeNormalizedSqrt K lam := by
  set Φ := ridgeNormalizedSqrt K lam
  set S := sampleSelectMatrix ω
  set D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun t : Fin m ↦
    ((m : ℝ) * (kernelRidgeLeveragePMF hK hlam hK_ne (ω t)).toReal)⁻¹
  have hsymm := (posSemidef_ridgeNormalizedSqrt K lam).isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at hsymm
  ext a b
  rw [Matrix.sum_apply]
  have ha (t : Fin m) : (Φ * S) a t = Φ (ω t) a := by
    rw [mul_sampleSelectMatrix, Matrix.submatrix_apply, id_eq]
    exact congrFun (congrFun hsymm (ω t)) a
  have hb (t : Fin m) : (Φ * S) b t = Φ (ω t) b := by
    rw [mul_sampleSelectMatrix, Matrix.submatrix_apply, id_eq]
    exact congrFun (congrFun hsymm (ω t)) b
  have hrhs : (Φ * S * D * Sᵀ * Φ) a b =
      ∑ t : Fin m, D t t * (Φ (ω t) a * Φ (ω t) b) := by
    calc (Φ * S * D * Sᵀ * Φ) a b
        = ((Φ * S) * D * (Φ * S)ᵀ) a b := by
            rw [transpose_mul, hsymm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ∑ t : Fin m, ((Φ * S) * D) a t * (Φ * S) b t := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ t : Fin m, D t t * (Φ (ω t) a * Φ (ω t) b) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Matrix.mul_diagonal, ha t, hb t]; simp only [D, Matrix.diagonal_apply_eq]; ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [ridgeLeverageSummand_def, Φ, Matrix.vecMulVec_apply, D]

end RidgeLeverageNystrom

end Matrix
