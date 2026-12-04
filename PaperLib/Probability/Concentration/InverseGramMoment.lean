module

public import PaperLib.Probability.Concentration.MatrixBernstein.Covariance
public import PaperLib.Analysis.EquiangularTightFrame.RelativeBound
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Empirical Gram Matrix Concentration and Inverse-Moment Bounds

This module develops deterministic spectral lower bounds for real symmetric matrices under
operator-norm perturbations, together with non-asymptotic exponential concentration and
inverse-Gram second-moment bounds for empirical Gram matrices of bounded independent feature
vectors:

1. **Deterministic spectral and inverse operator-norm bounds (`Matrix`)**:
   - Rank-one outer products `Matrix.vecMulVec x x` are positive semidefinite,
     Loewner-bounded by `(∑ i, x i ^ 2) • 1`, and have `L2Operator` norm at most
     `∑ i, x i ^ 2`.
   - Loewner lower bounds `c • 1 ≤ A` (`0 < c`) imply `A.PosDef` and `‖A⁻¹‖ ≤ c⁻¹`.
   - Symmetric perturbations `‖B - A‖ ≤ t` preserve Loewner lower bounds up to `lam - t`, and
     half-gap perturbations `‖B - A‖ ≤ lam / 2` yield `B.PosDef`, `‖B⁻¹‖ ≤ 2 / lam`, and
     `‖B⁻¹‖ ^ 2 ≤ (2 / lam) ^ 2`.
   - Ridge regularization `A + η • 1` (`η > 0`) on any positive semidefinite `A` yields
     `(A + η • 1).PosDef` and `‖(A + η • 1)⁻¹‖ ≤ η⁻¹`, while preserving `c⁻¹` whenever
     `c • 1 ≤ A` and `0 ≤ η`.
2. **Empirical Gram matrix concentration and inverse-moment bounds (`ProbabilityTheory`)**:
   - `ProbabilityTheory.sampleFeatureGramMatrix F ω =
     (m : ℝ)⁻¹ • ∑ s : Fin m, vecMulVec (F s ω) (F s ω)`.
   - All-`m` (`1 ≤ m`) and all-`t` (`0 < t`) exponential operator-norm concentration
     `ProbabilityTheory.probReal_sampleFeatureGramMatrix_sub_ge_le` via
     `Matrix.intrinsic_matrix_bernstein_norm_effective_real` and a small-exponent fallback.
   - Half-gap specialization `ProbabilityTheory.probReal_sampleFeatureGramMatrix_sub_ge_half_le`.
   - Three inverse-Gram second-moment bounds: good-event truncation
     (`ProbabilityTheory.integral_indicator_inv_sampleFeatureGramMatrix_sq_le`), ridge
     regularization (`ProbabilityTheory.integral_inv_sampleFeatureGramMatrix_add_ridge_sq_le` and
     its uniform-in-`m` exponentially decaying ridge corollary
     `ProbabilityTheory.integral_inv_sampleFeatureGramMatrix_add_exp_ridge_sq_le`), and a.s.
     eigenvalue floor (`ProbabilityTheory.integral_inv_sampleFeatureGramMatrix_sq_le_of_floor`).
3. **Non-degenerate positive and sharpness witnesses on `Fin 2`**:
   - Uniform Bernoulli features `F(b) = ![1, if b then 1 else 0]` satisfy all hypotheses with
     positive definite population Gram matrix (`lam = 1 / 6`) and `B = Real.sqrt 2`.
   - For every `m ≥ 1`, the unregularized empirical Gram matrix of `m` i.i.d. draws of this
     feature is singular with probability at least `2 / 2 ^ m`, demonstrating that truncation,
     ridge regularization, or an eigenvalue floor is genuinely necessary.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Matrix.vecMulVec_self_posSemidef`,
  `Matrix.vecMulVec_self_le_sq_smul_one`, `Matrix.l2_opNorm_vecMulVec_self_le`
* `Matrix.PosDef.of_smul_one_le`, `Matrix.smul_one_le_of_norm_sub_le`,
  `Matrix.PosDef.l2_opNorm_inv_le_of_smul_one_le`, `Matrix.PosDef.of_norm_sub_le_half`,
  `Matrix.PosDef.add_ridge_smul_one`, `Matrix.PosDef.l2_opNorm_add_ridge_inv_le_of_smul_one_le`
* `ProbabilityTheory.sampleFeatureGramMatrix`, `ProbabilityTheory.sampleFeatureGramMatrix_def`,
  `ProbabilityTheory.sampleFeatureGramMatrix_apply`,
  `ProbabilityTheory.sampleFeatureGramMatrix_isSymm`,
  `ProbabilityTheory.sampleFeatureGramMatrix_posSemidef`
* `ProbabilityTheory.probReal_sampleFeatureGramMatrix_sub_ge_le`,
  `ProbabilityTheory.probReal_sampleFeatureGramMatrix_sub_ge_half_le`,
  `ProbabilityTheory.sampleFeatureGramMatrix_posDef_of_norm_sub_le_half`,
  `ProbabilityTheory.integral_indicator_inv_sampleFeatureGramMatrix_sq_le`,
  `ProbabilityTheory.integral_inv_sampleFeatureGramMatrix_add_ridge_sq_le`,
  `ProbabilityTheory.integral_inv_sampleFeatureGramMatrix_add_exp_ridge_sq_le`,
  `ProbabilityTheory.integral_inv_sampleFeatureGramMatrix_sq_le_of_floor`
* `ProbabilityTheory.sampleFeatureGramMatrix_bernoulli_posDef_witness_fin_two`,
  `ProbabilityTheory.probReal_sampleFeatureGramMatrix_not_posDef_ge_two_div_pow`
-/

open scoped MatrixOrder Matrix.Norms.L2Operator BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset

public section

namespace Matrix

/-! ### Section 1: Deterministic Spectral Lower Bounds & Inverse Operator Norm -/

/-- The rank-one outer product `vecMulVec x x` of a real vector with itself is positive
semidefinite. -/
theorem vecMulVec_self_posSemidef {d : Type*} (x : d → ℝ) :
    (vecMulVec x x).PosSemidef := by
  refine ⟨isHermitian_iff_isSymm.mpr (vecMulVec_self_isSymm x), fun v ↦ ?_⟩
  have hq : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * vecMulVec x x i j * xj) =
      (v.sum fun i xi ↦ x i * xi) ^ 2 := by
    simp only [star_trivial, vecMulVec_apply, Finsupp.sum]
    calc
      ∑ i ∈ v.support, ∑ j ∈ v.support, v i * (x i * x j) * v j
          = ∑ i ∈ v.support, (x i * v i) * ∑ j ∈ v.support, x j * v j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
      _ = (∑ i ∈ v.support, x i * v i) * (∑ j ∈ v.support, x j * v j) :=
            (Finset.sum_mul _ _ _).symm
      _ = (∑ i ∈ v.support, x i * v i) ^ 2 := (sq _).symm
  rw [hq]
  exact sq_nonneg _

/-- By Cauchy–Schwarz, the rank-one outer product `vecMulVec x x` is Loewner-bounded above by
`(∑ i, x i ^ 2) • 1`. -/
theorem vecMulVec_self_le_sq_smul_one {d : Type*} [Fintype d] [DecidableEq d] (x : d → ℝ) :
    vecMulVec x x ≤ (∑ i : d, x i ^ 2) • (1 : Matrix d d ℝ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsym : ((∑ i : d, x i ^ 2) • (1 : Matrix d d ℝ) - vecMulVec x x).IsSymm := by
    have h1 : ((∑ i : d, x i ^ 2) • (1 : Matrix d d ℝ)).IsSymm := by simp [IsSymm]
    exact h1.sub (vecMulVec_self_isSymm x)
  refine ⟨isHermitian_iff_isSymm.mpr hsym, fun v ↦ ?_⟩
  have hq : star v ⬝ᵥ ((∑ i : d, x i ^ 2) • (1 : Matrix d d ℝ) - vecMulVec x x) *ᵥ v =
      (∑ i : d, x i ^ 2) * (∑ i : d, v i ^ 2) - (∑ i : d, x i * v i) ^ 2 := by
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hvv : v ⬝ᵥ v = ∑ i : d, v i ^ 2 := by simp [dotProduct, sq]
    have hxv : v ⬝ᵥ vecMulVec x x *ᵥ v = (∑ i : d, x i * v i) ^ 2 := by
      simp only [dotProduct, mulVec, vecMulVec_apply]
      calc
        ∑ i : d, v i * ∑ j : d, x i * x j * v j
            = ∑ i : d, (x i * v i) * ∑ j : d, x j * v j := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                ring
        _ = (∑ i : d, x i * v i) * (∑ j : d, x j * v j) := (Finset.sum_mul _ _ _).symm
        _ = (∑ i : d, x i * v i) ^ 2 := (sq _).symm
    rw [hvv, hxv]
  rw [hq]
  exact sub_nonneg.mpr (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x v)

/-- The `L2Operator` norm of a rank-one outer product `vecMulVec x x` is at most
`∑ i, x i ^ 2`. -/
theorem l2_opNorm_vecMulVec_self_le {d : Type*} [Fintype d] [DecidableEq d] (x : d → ℝ) :
    ‖vecMulVec x x‖ ≤ ∑ i : d, x i ^ 2 := by
  cases isEmpty_or_nonempty d with
  | inl h =>
    have h0 : vecMulVec x x = 0 := Subsingleton.elim _ _
    simp [h0]
  | inr h =>
    rw [← (vecMulVec_self_posSemidef x).lambdaMax_eq_norm,
      (vecMulVec_self_isSymm x).lambdaMax_le_iff_le_smul_one]
    exact vecMulVec_self_le_sq_smul_one x

private lemma isSymm_of_smul_one_le {d : Type*} [DecidableEq d]
    {A : Matrix d d ℝ} {c : ℝ} (hA : c • (1 : Matrix d d ℝ) ≤ A) : A.IsSymm := by
  rw [Matrix.le_iff] at hA
  have hsub : (A - c • (1 : Matrix d d ℝ)).IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have h1 : (c • (1 : Matrix d d ℝ)).IsSymm := by simp [IsSymm]
  simpa using hsub.add h1

/-- Any real matrix dominating a strictly positive multiple of the identity in Loewner order is
positive definite. -/
theorem PosDef.of_smul_one_le {d : Type*} [DecidableEq d]
    {A : Matrix d d ℝ} {c : ℝ} (hc : 0 < c) (hA : c • (1 : Matrix d d ℝ) ≤ A) :
    A.PosDef := by
  have hsym := isSymm_of_smul_one_le hA
  rw [Matrix.le_iff] at hA
  refine ⟨isHermitian_iff_isSymm.mpr hsym, fun v hv ↦ ?_⟩
  have hnonneg : 0 ≤ v.sum fun i xi ↦ v.sum fun j xj ↦
      star xi * (A - c • (1 : Matrix d d ℝ)) i j * xj := hA.2 v
  have hvv : 0 < ∑ i ∈ v.support, v i * v i := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hv
    have hvi : v i ≠ 0 := Finsupp.mem_support_iff.mp hi
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j)) ⟨i, hi, mul_self_pos.mpr hvi⟩
  have hdecomp : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * A i j * xj) =
      (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * (A - c • (1 : Matrix d d ℝ)) i j * xj) +
        c * ∑ i ∈ v.support, v i * v i := by
    simp only [star_trivial, Finsupp.sum, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hdiag : (∑ i ∈ v.support, ∑ j ∈ v.support,
        v i * (c * if i = j then (1 : ℝ) else 0) * v j) = c * ∑ i ∈ v.support, v i * v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hterm : (∑ j ∈ v.support, v i * (c * if i = j then (1 : ℝ) else 0) * v j) =
          ∑ j ∈ v.support, if j = i then c * (v i * v i) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simp; ring
        · have hij : i ≠ j := Ne.symm hji
          simp [hji, hij]
      rw [hterm, Finset.sum_ite_eq' v.support i, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdecomp]
  linarith [mul_pos hc hvv]

/-- A symmetric perturbation of operator norm at most `t` lowers a Loewner lower bound `lam • 1 ≤ A`
by at most `t`. -/
theorem smul_one_le_of_norm_sub_le {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A B : Matrix d d ℝ} {lam t : ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hlam : lam • (1 : Matrix d d ℝ) ≤ A) (hnorm : ‖B - A‖ ≤ t) :
    (lam - t) • (1 : Matrix d d ℝ) ≤ B := by
  have hAB : (A - B) ≤ t • (1 : Matrix d d ℝ) := by
    have hneg : (-(B - A)).lambdaMax ≤ t := ((hB.sub hA).norm_le_iff_lambdaMax_le t).mp hnorm |>.2
    rw [neg_sub] at hneg
    exact ((hA.sub hB).lambdaMax_le_iff_le_smul_one t).mp hneg
  rw [Matrix.le_iff] at hlam hAB ⊢
  have heq : B - (lam - t) • (1 : Matrix d d ℝ) =
      (A - lam • (1 : Matrix d d ℝ)) + (t • (1 : Matrix d d ℝ) - (A - B)) := by
    rw [sub_smul]
    abel
  rw [heq]
  exact hlam.add hAB

/-- If `c • 1 ≤ A` with `0 < c`, then `‖A⁻¹‖ ≤ c⁻¹` in the `L2Operator` norm. -/
private
theorem PosDef.l2_opNorm_inv_le_of_smul_one_le {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A : Matrix d d ℝ} {c : ℝ} (hc : 0 < c) (hA : c • (1 : Matrix d d ℝ) ≤ A) :
    ‖A⁻¹‖ ≤ c⁻¹ := by
  have hApd : A.PosDef := PosDef.of_smul_one_le hc hA
  have hAinv : A⁻¹.PosDef := hApd.inv
  have hAinv_symm : A⁻¹.IsSymm := isHermitian_iff_isSymm.mp hAinv.isHermitian
  rw [← hAinv.posSemidef.lambdaMax_eq_norm, hAinv_symm.lambdaMax_le_iff_le_smul_one, Matrix.le_iff,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsym : (c⁻¹ • (1 : Matrix d d ℝ) - A⁻¹).IsSymm := by
    have h1 : (c⁻¹ • (1 : Matrix d d ℝ)).IsSymm := by simp [IsSymm]
    exact h1.sub hAinv_symm
  refine ⟨isHermitian_iff_isSymm.mpr hsym, fun v ↦ ?_⟩
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hA
  have hAinv_psd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hAinv.posSemidef).2
  set w : d → ℝ := A⁻¹ *ᵥ v
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hApd.det_pos.ne'
  have hAw : A *ᵥ w = v := by
    simp only [w, mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, one_mulVec]
  have hq_nonneg : 0 ≤ v ⬝ᵥ w := by
    simpa [w, star_trivial] using hAinv_psd v
  have hcw : c * (w ⬝ᵥ w) ≤ v ⬝ᵥ w := by
    have h0 := hA.2 w
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, hAw] at h0
    rw [dotProduct_comm] at h0
    linarith
  have hcs : (v ⬝ᵥ w) ^ 2 ≤ (w ⬝ᵥ w) * (v ⬝ᵥ v) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
    have hsq : (∑ i : d, v i * w i) ^ 2 ≤ (∑ i : d, v i ^ 2) * (∑ i : d, w i ^ 2) := h
    have h1 : v ⬝ᵥ w = ∑ i : d, v i * w i := rfl
    have h2 : v ⬝ᵥ v = ∑ i : d, v i ^ 2 := by simp [dotProduct, sq]
    have h3 : w ⬝ᵥ w = ∑ i : d, w i ^ 2 := by simp [dotProduct, sq]
    rw [h1, h2, h3, mul_comm]
    exact hsq
  have hvv_nonneg : 0 ≤ v ⬝ᵥ v :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hquad : v ⬝ᵥ w ≤ c⁻¹ * (v ⬝ᵥ v) := by
    rcases eq_or_lt_of_le hq_nonneg with hq0 | hqpos
    · rw [← hq0]
      exact mul_nonneg (inv_nonneg.mpr hc.le) hvv_nonneg
    · have h1 : c * (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ w) * (v ⬝ᵥ v) :=
        calc
          c * (v ⬝ᵥ w) ^ 2 ≤ c * ((w ⬝ᵥ w) * (v ⬝ᵥ v)) :=
            mul_le_mul_of_nonneg_left hcs hc.le
          _ = (c * (w ⬝ᵥ w)) * (v ⬝ᵥ v) := by ring
          _ ≤ (v ⬝ᵥ w) * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right hcw hvv_nonneg
      have h2 : c * (v ⬝ᵥ w) ≤ v ⬝ᵥ v := by nlinarith
      exact (le_inv_mul_iff₀ hc).mpr h2
  have hgoal : star v ⬝ᵥ (c⁻¹ • (1 : Matrix d d ℝ) - A⁻¹) *ᵥ v =
      c⁻¹ * (v ⬝ᵥ v) - v ⬝ᵥ w := by
    simp [w, star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul]
  rw [hgoal]
  linarith

/-- Half-gap perturbation lemma: if `lam • 1 ≤ A` (`0 < lam`) and `‖B - A‖ ≤ lam / 2` for symmetric
`A, B`, then `B` is positive definite with `‖B⁻¹‖ ≤ 2 / lam` and `‖B⁻¹‖ ^ 2 ≤ (2 / lam) ^ 2`. -/
theorem PosDef.of_norm_sub_le_half {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {A B : Matrix d d ℝ} {lam : ℝ} (hlam_pos : 0 < lam) (hA : A.IsSymm) (hB : B.IsSymm)
    (hlam : lam • (1 : Matrix d d ℝ) ≤ A) (hnorm : ‖B - A‖ ≤ lam / 2) :
    B.PosDef ∧ ‖B⁻¹‖ ≤ 2 / lam ∧ ‖B⁻¹‖ ^ 2 ≤ (2 / lam) ^ 2 := by
  have hB_lo : (lam / 2) • (1 : Matrix d d ℝ) ≤ B := by
    have h := smul_one_le_of_norm_sub_le hA hB hlam hnorm
    rwa [show lam - lam / 2 = lam / 2 by ring] at h
  have hhalf : 0 < lam / 2 := half_pos hlam_pos
  have hBpd : B.PosDef := PosDef.of_smul_one_le hhalf hB_lo
  have hBinv : ‖B⁻¹‖ ≤ 2 / lam := by
    have h := PosDef.l2_opNorm_inv_le_of_smul_one_le hhalf hB_lo
    rwa [inv_div] at h
  refine ⟨hBpd, hBinv, ?_⟩
  exact pow_le_pow_left₀ (norm_nonneg _) hBinv 2

/-- Adding a positive ridge `η • 1` (`0 < η`) to any positive semidefinite real matrix produces a
positive definite matrix with inverse operator norm at most `η⁻¹`. -/
theorem PosDef.add_ridge_smul_one {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.PosSemidef) {η : ℝ} (hη : 0 < η) :
    (A + η • (1 : Matrix d d ℝ)).PosDef ∧ ‖(A + η • (1 : Matrix d d ℝ))⁻¹‖ ≤ η⁻¹ := by
  have hlo : η • (1 : Matrix d d ℝ) ≤ A + η • (1 : Matrix d d ℝ) := by
    rw [Matrix.le_iff]
    simpa using hA
  refine ⟨PosDef.of_smul_one_le hη hlo, ?_⟩
  cases isEmpty_or_nonempty d with
  | inl h =>
    have h0 : (A + η • (1 : Matrix d d ℝ))⁻¹ = 0 := Subsingleton.elim _ _
    simp [h0, inv_nonneg.mpr hη.le]
  | inr h =>
    exact PosDef.l2_opNorm_inv_le_of_smul_one_le hη hlo

/-- Adding a nonnegative ridge `η • 1` (`0 ≤ η`) preserves the inverse operator-norm upper bound
`c⁻¹` whenever `c • 1 ≤ A` (`0 < c`). -/
theorem PosDef.l2_opNorm_add_ridge_inv_le_of_smul_one_le {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {A : Matrix d d ℝ} {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    (hA : c • (1 : Matrix d d ℝ) ≤ A) :
    ‖(A + η • (1 : Matrix d d ℝ))⁻¹‖ ≤ c⁻¹ := by
  have hlo : c • (1 : Matrix d d ℝ) ≤ A + η • (1 : Matrix d d ℝ) := by
    rw [Matrix.le_iff] at hA ⊢
    have hη_psd : (η • (1 : Matrix d d ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hη
    have heq : A + η • (1 : Matrix d d ℝ) - c • (1 : Matrix d d ℝ) =
        (A - c • (1 : Matrix d d ℝ)) + η • (1 : Matrix d d ℝ) := by abel
    rw [heq]
    exact hA.add hη_psd
  exact PosDef.l2_opNorm_inv_le_of_smul_one_le hc hlo

end Matrix

namespace ProbabilityTheory

open scoped Matrix

/-! ### Section 2: Empirical Gram Matrix Concentration & Repaired Inverse-Moment Bounds -/

/-- The empirical Gram matrix of `m` real feature vectors `F : Fin m → Ω → (d → ℝ)`. -/
noncomputable def sampleFeatureGramMatrix {d Ω : Type*} {m : ℕ} (F : Fin m → Ω → (d → ℝ)) (ω : Ω) :
    Matrix d d ℝ :=
  ((m : ℝ)⁻¹) • ∑ s : Fin m, Matrix.vecMulVec (F s ω) (F s ω)

/-- Definitional unfolding lemma for `sampleFeatureGramMatrix`. -/
theorem sampleFeatureGramMatrix_def {d Ω : Type*} {m : ℕ} (F : Fin m → Ω → (d → ℝ)) (ω : Ω) :
    sampleFeatureGramMatrix F ω = ((m : ℝ)⁻¹) • ∑ s : Fin m, Matrix.vecMulVec (F s ω) (F s ω) := by
  rw [sampleFeatureGramMatrix]

/-- Entrywise formula for `sampleFeatureGramMatrix`. -/
@[simp]
theorem sampleFeatureGramMatrix_apply {d Ω : Type*} {m : ℕ} (F : Fin m → Ω → (d → ℝ)) (ω : Ω)
    (i j : d) :
    sampleFeatureGramMatrix F ω i j = (m : ℝ)⁻¹ * ∑ s : Fin m, F s ω i * F s ω j := by
  simp [sampleFeatureGramMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Every empirical Gram matrix is symmetric. -/
@[simp]
theorem sampleFeatureGramMatrix_isSymm {d Ω : Type*} {m : ℕ} (F : Fin m → Ω → (d → ℝ)) (ω : Ω) :
    (sampleFeatureGramMatrix F ω).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sampleFeatureGramMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Every empirical Gram matrix is positive semidefinite. -/
@[simp]
theorem sampleFeatureGramMatrix_posSemidef {d Ω : Type*} {m : ℕ}
    (F : Fin m → Ω → (d → ℝ)) (ω : Ω) :
    (sampleFeatureGramMatrix F ω).PosSemidef := by
  rw [sampleFeatureGramMatrix_def]
  have hsum : (∑ s : Fin m, Matrix.vecMulVec (F s ω) (F s ω)).PosSemidef := by
    classical
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => simp [Matrix.PosSemidef.zero]
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      exact (Matrix.vecMulVec_self_posSemidef (F a ω)).add ih
  exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg m))

private lemma measurable_vecMulVec_self {d : Type*} :
    Measurable (fun x : d → ℝ ↦ Matrix.vecMulVec x x) :=
  Matrix.measurable_iff.mpr fun i j ↦ (measurable_pi_apply i).mul (measurable_pi_apply j)

private lemma measurable_matrix_det {d : Type*} [Fintype d] [DecidableEq d] :
    Measurable (fun A : Matrix d d ℝ ↦ A.det) := by
  have heq : (fun A : Matrix d d ℝ ↦ A.det) =
      fun A ↦ ∑ σ : Equiv.Perm d, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : d, A (σ i) i := by
    ext A
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  have hprod : Measurable (fun A : Matrix d d ℝ ↦ ∏ i : d, A (σ i) i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ Matrix.measurable_apply
  exact hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)

private lemma measurable_matrix_inv {d : Type*} [Fintype d] [DecidableEq d] :
    Measurable (fun A : Matrix d d ℝ ↦ A⁻¹) := by
  have hadj : Measurable (fun A : Matrix d d ℝ ↦ A.adjugate) := by
    refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    have heq : (fun A : Matrix d d ℝ ↦ A.adjugate i j) =
        fun A ↦ (A.updateRow j (Pi.single i 1)).det := by
      ext A
      exact Matrix.adjugate_apply A i j
    rw [heq]
    refine measurable_matrix_det.comp (Matrix.measurable_iff.mpr fun r c ↦ ?_)
    by_cases hrc : r = j
    · subst hrc
      simp [Matrix.updateRow_self]
    · simp only [Matrix.updateRow_ne hrc]
      exact Matrix.measurable_apply
  have hinv_eq : (fun A : Matrix d d ℝ ↦ A⁻¹) = fun A ↦ A.det⁻¹ • A.adjugate := by
    ext A i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (measurable_inv.comp measurable_matrix_det).smul hadj

private noncomputable def quadFormCLM {d : Type*} [Fintype d] (v : d → ℝ) :
    Matrix d d ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ v ⬝ᵥ M *ᵥ v
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private noncomputable def entryCLM {d : Type*} [Fintype d] (i j : d) :
    Matrix d d ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma isSymm_integral_of_ae {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Matrix d d ℝ}
    (hX_int : Integrable X μ) (hX_symm : ∀ᵐ ω ∂μ, (X ω).IsSymm) :
    (∫ ω, X ω ∂μ).IsSymm := by
  ext i j
  have hij : (∫ ω, X ω ∂μ) j i = ∫ ω, X ω j i ∂μ :=
    ((entryCLM j i).integral_comp_comm hX_int).symm
  have hji : (∫ ω, X ω ∂μ) i j = ∫ ω, X ω i j ∂μ :=
    ((entryCLM i j).integral_comp_comm hX_int).symm
  rw [Matrix.transpose_apply, hij, hji]
  refine integral_congr_ae ?_
  filter_upwards [hX_symm] with ω hω
  exact congr_fun (congr_fun hω i) j

private lemma posSemidef_integral_of_ae {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Matrix d d ℝ}
    (hX_int : Integrable X μ) (hX_psd : ∀ᵐ ω ∂μ, (X ω).PosSemidef) :
    (∫ ω, X ω ∂μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsym : (∫ ω, X ω ∂μ).IsSymm :=
    isSymm_integral_of_ae hX_int (hX_psd.mono fun _ h ↦ Matrix.isHermitian_iff_isSymm.mp h.1)
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsym, fun v ↦ ?_⟩
  have hcomm : v ⬝ᵥ (∫ ω, X ω ∂μ) *ᵥ v = ∫ ω, v ⬝ᵥ X ω *ᵥ v ∂μ :=
    ((quadFormCLM v).integral_comp_comm hX_int).symm
  rw [star_trivial, hcomm]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hX_psd] with ω hω
  simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hω).2 v

private lemma integral_le_of_ae_le {d Ω : Type*} [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Matrix d d ℝ}
    {M : Matrix d d ℝ} (hX_int : Integrable X μ) (hX_le : ∀ᵐ ω ∂μ, X ω ≤ M) :
    ∫ ω, X ω ∂μ ≤ M := by
  rw [Matrix.le_iff]
  have hconst : Integrable (fun _ : Ω ↦ M) μ := integrable_const M
  have hsub : M - ∫ ω, X ω ∂μ = ∫ ω, (M - X ω) ∂μ := by
    rw [integral_sub hconst hX_int, integral_const]
    simp
  rw [hsub]
  refine posSemidef_integral_of_ae (hconst.sub hX_int) ?_
  filter_upwards [hX_le] with ω hω
  exact Matrix.le_iff.mp hω

private lemma l2_opNorm_sub_le_of_between_zero_smul_one {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {A G : Matrix d d ℝ} {c : ℝ}
    (hA0 : A.PosSemidef) (hAc : A ≤ c • (1 : Matrix d d ℝ))
    (hG0 : G.PosSemidef) (hGc : G ≤ c • (1 : Matrix d d ℝ)) :
    ‖A - G‖ ≤ c := by
  have hAs : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA0.1
  have hGs : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG0.1
  rw [(hAs.sub hGs).norm_le_iff_lambdaMax_le c,
    (hAs.sub hGs).lambdaMax_le_iff_le_smul_one c,
    neg_sub, (hGs.sub hAs).lambdaMax_le_iff_le_smul_one c]
  constructor
  · rw [Matrix.le_iff] at hAc ⊢
    have heq : c • (1 : Matrix d d ℝ) - (A - G) = (c • (1 : Matrix d d ℝ) - A) + G := by abel
    rw [heq]
    exact hAc.add hG0
  · rw [Matrix.le_iff] at hGc ⊢
    have heq : c • (1 : Matrix d d ℝ) - (G - A) = (c • (1 : Matrix d d ℝ) - G) + A := by abel
    rw [heq]
    exact hGc.add hA0

private lemma sq_le_sq_smul_one_of_isSymm_norm_le {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {Y : Matrix d d ℝ} {b : ℝ} (hYs : Y.IsSymm) (hYn : ‖Y‖ ≤ b) :
    Y ^ 2 ≤ b ^ 2 • (1 : Matrix d d ℝ) := by
  have hsq_eq : Y ^ 2 = Yᴴ * Y := by
    rw [sq, Matrix.conjTranspose_eq_transpose_of_trivial, hYs.eq]
  have hpsd : (Y ^ 2).PosSemidef := by
    rw [hsq_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self Y
  have hsym : (Y ^ 2).IsSymm := Matrix.isHermitian_iff_isSymm.mp hpsd.1
  rw [← hsym.lambdaMax_le_iff_le_smul_one, hpsd.lambdaMax_eq_norm, hsq_eq,
    Matrix.l2_opNorm_conjTranspose_mul_self, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg Y) hYn 2

private lemma aemeasurable_matrix_of_entries {d Ω : Type*} [Countable d]
    [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Matrix d d ℝ}
    (hf : ∀ i j, AEMeasurable (fun ω ↦ f ω i j) μ) :
    AEMeasurable f μ := by
  have hpi : AEMeasurable (fun ω i j ↦ f ω i j) μ :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hf i j
  exact (Matrix.ofMeasurableEquiv d d ℝ).measurable.comp_aemeasurable hpi

private lemma aemeasurable_matrix_add {d Ω : Type*} [Countable d]
    [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → Matrix d d ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEMeasurable (fun ω ↦ f ω + g ω) μ :=
  aemeasurable_matrix_of_entries fun _ _ ↦
    (Matrix.measurable_apply.comp_aemeasurable hf).add
      (Matrix.measurable_apply.comp_aemeasurable hg)

private lemma aemeasurable_matrix_const_smul {d Ω : Type*} [Countable d]
    [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Matrix d d ℝ} (c : ℝ)
    (hf : AEMeasurable f μ) :
    AEMeasurable (fun ω ↦ c • f ω) μ :=
  aemeasurable_matrix_of_entries fun _ _ ↦
    (Matrix.measurable_apply.comp_aemeasurable hf).const_mul c

private lemma aemeasurable_sampleFeatureGramMatrix {d Ω : Type*} [Countable d]
    [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ} {F : Fin m → Ω → (d → ℝ)}
    (hF_meas : ∀ s, AEMeasurable (F s) μ) :
    AEMeasurable (sampleFeatureGramMatrix F) μ := by
  have hsum : AEMeasurable (fun ω ↦ ∑ s : Fin m, Matrix.vecMulVec (F s ω) (F s ω)) μ := by
    classical
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact aemeasurable_const
    | @insert a s' ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact aemeasurable_matrix_add (measurable_vecMulVec_self.comp_aemeasurable (hF_meas a)) ih
  have heq : sampleFeatureGramMatrix F =
      fun ω ↦ ((m : ℝ)⁻¹) • ∑ s : Fin m, Matrix.vecMulVec (F s ω) (F s ω) :=
    funext (sampleFeatureGramMatrix_def F)
  rw [heq]
  exact aemeasurable_matrix_const_smul ((m : ℝ)⁻¹) hsum

private lemma nullMeasurableSet_preimage_of_aemeasurable {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} {f : Ω → α}
    (hf : AEMeasurable f μ) {A : Set α} (hA : MeasurableSet A) :
    NullMeasurableSet (f ⁻¹' A) μ := by
  refine ⟨hf.mk f ⁻¹' A, hf.measurable_mk hA, ?_⟩
  filter_upwards [hf.ae_eq_mk] with ω hω
  simp [Set.mem_preimage, hω]

private lemma indicator_ae_eq_of_set_ae_eq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Zero E] {S T : Set Ω} (hST : S =ᵐ[μ] T) (f : Ω → E) :
    S.indicator f =ᵐ[μ] T.indicator f := by
  filter_upwards [hST] with ω hω
  by_cases hS : ω ∈ S
  · have hT : ω ∈ T := hω.mp hS
    rw [Set.indicator_of_mem hS, Set.indicator_of_mem hT]
  · have hT : ω ∉ T := fun h ↦ hS (hω.mpr h)
    rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hT]

private lemma integral_indicator_const_of_nullMeasurableSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Set Ω} (hS : NullMeasurableSet S μ) (c : ℝ) :
    ∫ ω, S.indicator (fun _ ↦ c) ω ∂μ = c * μ.real S := by
  obtain ⟨T, hTm, hST⟩ := hS
  have hind_ae : S.indicator (fun _ ↦ c) =ᵐ[μ] T.indicator (fun _ ↦ c) :=
    indicator_ae_eq_of_set_ae_eq hST (fun _ ↦ c)
  rw [integral_congr_ae hind_ae, integral_indicator_const c hTm, smul_eq_mul, mul_comm]
  congr 1
  simp [Measure.real, measure_congr hST]

/-- **All-`m`, all-`t` empirical Gram matrix exponential concentration bound**: for `m ≥ 1`
independent bounded feature vectors with common population Gram matrix `G` and every `t > 0`,
`μ.real {ω | t ≤ ‖sampleFeatureGramMatrix F ω - G‖} ≤
  4 * card d * exp (-m * (t ^ 2 / 2) / (B ^ 4 + B ^ 2 * t / 3))`. -/
theorem probReal_sampleFeatureGramMatrix_sub_ge_le {d Ω : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) {F : Fin m → Ω → (d → ℝ)} (hF_ind : iIndepFun F μ)
    (hF_meas : ∀ s, AEMeasurable (F s) μ) {B : ℝ} (hB : 0 < B)
    (hF_bdd : ∀ s, ∀ᵐ ω ∂μ, ∑ i : d, F s ω i ^ 2 ≤ B ^ 2)
    {G : Matrix d d ℝ} (hG : ∀ s, ∫ ω, Matrix.vecMulVec (F s ω) (F s ω) ∂μ = G)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖sampleFeatureGramMatrix F ω - G‖} ≤
      4 * (Fintype.card d : ℝ) *
        Real.exp (-(m : ℝ) * (t ^ 2 / 2) / (B ^ 4 + B ^ 2 * t / 3)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set u : ℝ := (m : ℝ) * (t ^ 2 / 2) / (B ^ 4 + B ^ 2 * t / 3)
  have hexp_eq : -(m : ℝ) * (t ^ 2 / 2) / (B ^ 4 + B ^ 2 * t / 3) = -u := by
    simp only [u]
    ring
  rw [hexp_eq]
  by_cases hu : 2 / 5 ≤ u
  · let s₀ : Fin m := ⟨0, hm⟩
    have hX_meas : ∀ s : Fin m, AEMeasurable (fun ω ↦ Matrix.vecMulVec (F s ω) (F s ω)) μ :=
      fun s ↦ measurable_vecMulVec_self.comp_aemeasurable (hF_meas s)
    have hX_bdd : ∀ s : Fin m, ∀ᵐ ω ∂μ, ‖Matrix.vecMulVec (F s ω) (F s ω)‖ ≤ B ^ 2 := by
      intro s
      filter_upwards [hF_bdd s] with ω hω
      exact (Matrix.l2_opNorm_vecMulVec_self_le (F s ω)).trans hω
    have hX_int : ∀ s : Fin m, Integrable (fun ω ↦ Matrix.vecMulVec (F s ω) (F s ω)) μ :=
      fun s ↦ Integrable.of_bound (hX_meas s).aestronglyMeasurable (B ^ 2) (hX_bdd s)
    have hG_psd : G.PosSemidef := by
      rw [← hG s₀]
      exact posSemidef_integral_of_ae (hX_int s₀)
        (Filter.Eventually.of_forall fun ω ↦ Matrix.vecMulVec_self_posSemidef (F s₀ ω))
    have hG_le : G ≤ B ^ 2 • (1 : Matrix d d ℝ) := by
      rw [← hG s₀]
      refine integral_le_of_ae_le (hX_int s₀) ?_
      filter_upwards [hF_bdd s₀] with ω hω
      have h1 := Matrix.vecMulVec_self_le_sq_smul_one (F s₀ ω)
      have h2 : (∑ i : d, F s₀ ω i ^ 2) • (1 : Matrix d d ℝ) ≤ B ^ 2 • (1 : Matrix d d ℝ) := by
        rw [Matrix.le_iff, ← sub_smul]
        exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hω)
      exact h1.trans h2
    let Z : Fin m → Ω → Matrix d d ℝ :=
      fun s ω ↦ (m : ℝ)⁻¹ • (Matrix.vecMulVec (F s ω) (F s ω) - G)
    have hZ_sum : ∀ ω, ∑ s : Fin m, Z s ω = sampleFeatureGramMatrix F ω - G := by
      intro ω
      simp only [Z, sampleFeatureGramMatrix_def, ← Finset.smul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_sub, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
    have hZ_ind : iIndepFun Z μ :=
      hF_ind.comp (fun _ x ↦ (m : ℝ)⁻¹ • (Matrix.vecMulVec x x - G)) fun _ ↦
        Matrix.measurable_iff.mpr fun i j ↦
          (((measurable_pi_apply i).mul (measurable_pi_apply j)).sub measurable_const).const_mul _
    have hZ_meas : ∀ s, AEMeasurable (Z s) μ := fun s ↦
      aemeasurable_matrix_const_smul ((m : ℝ)⁻¹)
        (aemeasurable_matrix_of_entries fun _ _ ↦
          (Matrix.measurable_apply.comp_aemeasurable (hX_meas s)).sub aemeasurable_const)
    have hZ_symm : ∀ s ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ ω ∂μ, (Z s ω).IsSymm := by
      intro s _
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      exact ((Matrix.vecMulVec_self_isSymm (F s ω)).sub
        (Matrix.isHermitian_iff_isSymm.mp hG_psd.1)).smul _
    have hZ_mean : ∀ s ∈ (Finset.univ : Finset (Fin m)), ∫ ω, Z s ω ∂μ = 0 := by
      intro s _
      simp only [Z]
      rw [integral_smul, integral_sub (hX_int s) (integrable_const G), hG s, integral_const]
      simp
    have hZ_bdd : ∀ s ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ ω ∂μ, ‖Z s ω‖ ≤ B ^ 2 / (m : ℝ) := by
      intro s _
      filter_upwards [hF_bdd s] with ω hω
      have hXle : Matrix.vecMulVec (F s ω) (F s ω) ≤ B ^ 2 • (1 : Matrix d d ℝ) := by
        have h1 := Matrix.vecMulVec_self_le_sq_smul_one (F s ω)
        have h2 : (∑ i : d, F s ω i ^ 2) • (1 : Matrix d d ℝ) ≤ B ^ 2 • (1 : Matrix d d ℝ) := by
          rw [Matrix.le_iff, ← sub_smul]
          exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hω)
        exact h1.trans h2
      have hnorm := l2_opNorm_sub_le_of_between_zero_smul_one
        (Matrix.vecMulVec_self_posSemidef (F s ω)) hXle hG_psd hG_le
      simp only [Z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le),
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hm_pos.le)
    let b : ℝ := B ^ 2 / (m : ℝ)
    let v : ℝ := B ^ 4 / (m : ℝ)
    let V : Matrix d d ℝ := v • (1 : Matrix d d ℝ)
    have hb : 0 ≤ b := by positivity
    have hv : 0 < v := by positivity
    have hV_psd : V.PosSemidef := Matrix.PosSemidef.one.smul hv.le
    have hV_norm : ‖V‖ ≤ v := by
      simp only [V, norm_smul, Real.norm_eq_abs, abs_of_nonneg hv.le]
      calc
        v * ‖(1 : Matrix d d ℝ)‖ ≤ v * 1 :=
          mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hv.le
        _ = v := mul_one v
    have hV_le : ∑ s ∈ (Finset.univ : Finset (Fin m)), ∫ ω, (Z s ω) ^ 2 ∂μ ≤ V := by
      have hterm : ∀ s : Fin m, ∫ ω, (Z s ω) ^ 2 ∂μ ≤ b ^ 2 • (1 : Matrix d d ℝ) := by
        intro s
        have hZsq_meas : AEMeasurable (fun ω ↦ (Z s ω) ^ 2) μ := (hZ_meas s).pow_const 2
        have hZsq_bdd : ∀ᵐ ω ∂μ, ‖(Z s ω) ^ 2‖ ≤ b ^ 2 := by
          filter_upwards [hZ_symm s (Finset.mem_univ s), hZ_bdd s (Finset.mem_univ s)] with
            ω hsym hbd
          have hsq : ‖(Z s ω) ^ 2‖ = ‖Z s ω‖ ^ 2 := by
            calc
              ‖(Z s ω) ^ 2‖ = ‖(Z s ω)ᴴ * Z s ω‖ := by
                rw [sq, Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq]
              _ = ‖Z s ω‖ * ‖Z s ω‖ := Matrix.l2_opNorm_conjTranspose_mul_self (Z s ω)
              _ = ‖Z s ω‖ ^ 2 := (sq _).symm
          rw [hsq]
          exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
        have hZsq_int : Integrable (fun ω ↦ (Z s ω) ^ 2) μ :=
          Integrable.of_bound hZsq_meas.aestronglyMeasurable (b ^ 2) hZsq_bdd
        refine integral_le_of_ae_le hZsq_int ?_
        filter_upwards [hZ_symm s (Finset.mem_univ s), hZ_bdd s (Finset.mem_univ s)] with
          ω hsym hbd
        exact sq_le_sq_smul_one_of_isSymm_norm_le hsym hbd
      have hsum_le : ∑ s : Fin m, ∫ ω, (Z s ω) ^ 2 ∂μ ≤
          ∑ _s : Fin m, b ^ 2 • (1 : Matrix d d ℝ) := by
        rw [Matrix.le_iff]
        have heq : (∑ _s : Fin m, b ^ 2 • (1 : Matrix d d ℝ)) -
            (∑ s : Fin m, ∫ ω, (Z s ω) ^ 2 ∂μ) =
            ∑ s : Fin m, (b ^ 2 • (1 : Matrix d d ℝ) - ∫ ω, (Z s ω) ^ 2 ∂μ) := by
          rw [Finset.sum_sub_distrib]
        rw [heq]
        classical
        induction (Finset.univ : Finset (Fin m)) using Finset.induction with
        | empty => simp [Matrix.PosSemidef.zero]
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha]
          exact (Matrix.le_iff.mp (hterm a)).add ih
      have hsum_eq : (∑ _s : Fin m, b ^ 2 • (1 : Matrix d d ℝ)) = V := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, V, v, b]
        congr 1
        field_simp [hm_pos.ne']
      rwa [hsum_eq] at hsum_le
    have hu_eq : (t ^ 2 / 2) / (v + b * t / 3) = u := by
      simp only [u, v, b]
      field_simp [hm_pos.ne']
    have hV_tr : V.trace / v = (Fintype.card d : ℝ) := by
      simp only [V, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one]
      field_simp [hv.ne']
    have hmb := Matrix.intrinsic_matrix_bernstein_norm_effective_real hZ_ind hZ_meas
      (s_idx := Finset.univ) hb hZ_symm hZ_mean hZ_bdd hV_psd hV_le hv hV_norm ht
      (by rwa [hu_eq])
    simp_rw [hZ_sum] at hmb
    rw [hV_tr, neg_div, hu_eq] at hmb
    exact hmb
  · push Not at hu
    have hcard : (1 : ℝ) ≤ (Fintype.card d : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := d))
    have hexp : (3 / 5 : ℝ) ≤ Real.exp (-u) := by
      have h1 : (3 / 5 : ℝ) ≤ Real.exp (-(2 / 5 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(2 / 5 : ℝ))]
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    have hprob : μ.real {ω | t ≤ ‖sampleFeatureGramMatrix F ω - G‖} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
    have hlower : (1 : ℝ) ≤ 4 * (Fintype.card d : ℝ) * Real.exp (-u) := by nlinarith
    exact hprob.trans hlower

/-- Half-gap specialization of `probReal_sampleFeatureGramMatrix_sub_ge_le` at threshold
`t = lam / 2`. -/
theorem probReal_sampleFeatureGramMatrix_sub_ge_half_le {d Ω : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) {F : Fin m → Ω → (d → ℝ)} (hF_ind : iIndepFun F μ)
    (hF_meas : ∀ s, AEMeasurable (F s) μ) {B : ℝ} (hB : 0 < B)
    (hF_bdd : ∀ s, ∀ᵐ ω ∂μ, ∑ i : d, F s ω i ^ 2 ≤ B ^ 2)
    {G : Matrix d d ℝ} (hG : ∀ s, ∫ ω, Matrix.vecMulVec (F s ω) (F s ω) ∂μ = G)
    {lam : ℝ} (hlam_pos : 0 < lam) :
    μ.real {ω | lam / 2 ≤ ‖sampleFeatureGramMatrix F ω - G‖} ≤
      4 * (Fintype.card d : ℝ) *
        Real.exp (-(m : ℝ) * ((lam ^ 2 / 8) / (B ^ 4 + B ^ 2 * lam / 6))) := by
  have h :=
    probReal_sampleFeatureGramMatrix_sub_ge_le hm hF_ind hF_meas hB hF_bdd hG (half_pos hlam_pos)
  have hexp : -(m : ℝ) * ((lam / 2) ^ 2 / 2) / (B ^ 4 + B ^ 2 * (lam / 2) / 3) =
      -(m : ℝ) * ((lam ^ 2 / 8) / (B ^ 4 + B ^ 2 * lam / 6)) := by ring
  rwa [hexp] at h

/-- On the good concentration event `‖sampleFeatureGramMatrix F ω - G‖ ≤ lam / 2`, the
empirical Gram matrix is positive definite and its inverse satisfies
`‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2 ≤ (2 / lam) ^ 2`. -/
theorem sampleFeatureGramMatrix_posDef_of_norm_sub_le_half {d Ω : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {m : ℕ} {F : Fin m → Ω → (d → ℝ)} {G : Matrix d d ℝ} {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam : lam • (1 : Matrix d d ℝ) ≤ G) {ω : Ω}
    (hω : ‖sampleFeatureGramMatrix F ω - G‖ ≤ lam / 2) :
    (sampleFeatureGramMatrix F ω).PosDef ∧
      ‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2 ≤ (2 / lam) ^ 2 := by
  have hG_symm : G.IsSymm := Matrix.isSymm_of_smul_one_le hlam
  have h := Matrix.PosDef.of_norm_sub_le_half
    hlam_pos hG_symm (sampleFeatureGramMatrix_isSymm F ω) hlam hω
  exact ⟨h.1, h.2.2⟩

/-- **Good-event truncated inverse-Gram second-moment bound**: on the event
`E = {ω | ‖sampleFeatureGramMatrix F ω - G‖ ≤ lam / 2}`, the truncated second moment of the inverse
empirical Gram matrix is uniformly bounded by `(2 / lam) ^ 2`. -/
theorem integral_indicator_inv_sampleFeatureGramMatrix_sq_le {d Ω : Type*} [Fintype d]
    [DecidableEq d]
    [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {F : Fin m → Ω → (d → ℝ)} (hF_meas : ∀ s, AEMeasurable (F s) μ)
    {G : Matrix d d ℝ} {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : lam • (1 : Matrix d d ℝ) ≤ G) :
    ∫ ω, ({ω | ‖sampleFeatureGramMatrix F ω - G‖ ≤ lam / 2}.indicator
      (fun ω ↦ ‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2) ω) ∂μ ≤ (2 / lam) ^ 2 := by
  set E : Set Ω := {ω | ‖sampleFeatureGramMatrix F ω - G‖ ≤ lam / 2}
  have hS_meas : AEMeasurable (sampleFeatureGramMatrix F) μ :=
    aemeasurable_sampleFeatureGramMatrix hF_meas
  have hE_nm : NullMeasurableSet E μ :=
    nullMeasurableSet_preimage_of_aemeasurable ((hS_meas.sub aemeasurable_const).norm)
      measurableSet_Iic
  have hf_meas : AEMeasurable (E.indicator fun ω ↦ ‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2) μ := by
    obtain ⟨T, hTm, hET⟩ := hE_nm
    have hbase : AEMeasurable (fun ω ↦ ‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2) μ :=
      ((measurable_matrix_inv.comp_aemeasurable hS_meas).norm).pow_const 2
    exact (hbase.indicator hTm).congr (indicator_ae_eq_of_set_ae_eq hET.symm _)
  have hf_le : ∀ ω, E.indicator (fun ω ↦ ‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2) ω ≤
    (2 / lam) ^ 2 := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact (sampleFeatureGramMatrix_posDef_of_norm_sub_le_half hlam_pos hlam hω).2
    · rw [Set.indicator_of_notMem hω]
      exact sq_nonneg _
  have hf_int : Integrable (E.indicator fun ω ↦ ‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2) μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable ((2 / lam) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)]
        exact hf_le ω)
  calc
    ∫ ω, E.indicator (fun ω ↦ ‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2) ω ∂μ
        ≤ ∫ _ω, (2 / lam) ^ 2 ∂μ :=
          integral_mono hf_int (integrable_const _) hf_le
    _ = (2 / lam) ^ 2 := by simp

/-- **Ridge-regularized inverse-Gram second-moment bound**: adding a positive ridge `η • 1` yields
a finite second-moment bound combining the good-event bound `(2 / lam) ^ 2` with an exponentially
decaying bad-event tail. -/
theorem integral_inv_sampleFeatureGramMatrix_add_ridge_sq_le {d Ω : Type*} [Fintype d]
    [DecidableEq d]
    [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) {F : Fin m → Ω → (d → ℝ)} (hF_ind : iIndepFun F μ)
    (hF_meas : ∀ s, AEMeasurable (F s) μ) {B : ℝ} (hB : 0 < B)
    (hF_bdd : ∀ s, ∀ᵐ ω ∂μ, ∑ i : d, F s ω i ^ 2 ≤ B ^ 2)
    {G : Matrix d d ℝ} (hG : ∀ s, ∫ ω, Matrix.vecMulVec (F s ω) (F s ω) ∂μ = G)
    {lam η : ℝ} (hlam_pos : 0 < lam) (hlam : lam • (1 : Matrix d d ℝ) ≤ G) (hη : 0 < η) :
    ∫ ω, ‖(sampleFeatureGramMatrix F ω + η • (1 : Matrix d d ℝ))⁻¹‖ ^ 2 ∂μ ≤
      (2 / lam) ^ 2 +
        4 * (Fintype.card d : ℝ) * η⁻¹ ^ 2 *
          Real.exp (-(m : ℝ) * ((lam ^ 2 / 8) / (B ^ 4 + B ^ 2 * lam / 6))) := by
  set S : Set Ω := {ω | lam / 2 ≤ ‖sampleFeatureGramMatrix F ω - G‖}
  have hSG_meas : AEMeasurable (sampleFeatureGramMatrix F) μ :=
    aemeasurable_sampleFeatureGramMatrix hF_meas
  have hS_nm : NullMeasurableSet S μ :=
    nullMeasurableSet_preimage_of_aemeasurable ((hSG_meas.sub aemeasurable_const).norm)
      measurableSet_Ici
  have hf_meas : AEMeasurable
      (fun ω ↦ ‖(sampleFeatureGramMatrix F ω + η • (1 : Matrix d d ℝ))⁻¹‖ ^ 2) μ :=
    ((measurable_matrix_inv.comp_aemeasurable
      (aemeasurable_matrix_add hSG_meas aemeasurable_const)).norm).pow_const 2
  have hf_bdd : ∀ ω, ‖(sampleFeatureGramMatrix F ω + η • (1 : Matrix d d ℝ))⁻¹‖ ^ 2 ≤ η⁻¹ ^ 2 :=
    fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _)
      (Matrix.PosDef.add_ridge_smul_one (sampleFeatureGramMatrix_posSemidef F ω) hη).2 2
  have hf_int : Integrable
      (fun ω ↦ ‖(sampleFeatureGramMatrix F ω + η • (1 : Matrix d d ℝ))⁻¹‖ ^ 2) μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (η⁻¹ ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hf_bdd ω)
  have hind_int : Integrable (S.indicator fun _ ↦ η⁻¹ ^ 2) μ := by
    obtain ⟨T, hTm, hST⟩ := hS_nm
    exact ((integrable_const (η⁻¹ ^ 2)).indicator hTm).congr
      (indicator_ae_eq_of_set_ae_eq hST.symm _)
  have hG_symm : G.IsSymm := Matrix.isSymm_of_smul_one_le hlam
  have hpw : ∀ ω, ‖(sampleFeatureGramMatrix F ω + η • (1 : Matrix d d ℝ))⁻¹‖ ^ 2 ≤
      (2 / lam) ^ 2 + S.indicator (fun _ ↦ η⁻¹ ^ 2) ω := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      linarith [hf_bdd ω, sq_nonneg (2 / lam)]
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hlt : ‖sampleFeatureGramMatrix F ω - G‖ ≤ lam / 2 := le_of_not_ge hω
      have hlo : (lam / 2) • (1 : Matrix d d ℝ) ≤ sampleFeatureGramMatrix F ω := by
        have h := Matrix.smul_one_le_of_norm_sub_le
          hG_symm (sampleFeatureGramMatrix_isSymm F ω) hlam hlt
        rwa [show lam - lam / 2 = lam / 2 by ring] at h
      have hnorm := Matrix.PosDef.l2_opNorm_add_ridge_inv_le_of_smul_one_le
        (half_pos hlam_pos) hη.le hlo
      rw [inv_div] at hnorm
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have htail :=
    probReal_sampleFeatureGramMatrix_sub_ge_half_le hm hF_ind hF_meas hB hF_bdd hG hlam_pos
  calc
    ∫ ω, ‖(sampleFeatureGramMatrix F ω + η • (1 : Matrix d d ℝ))⁻¹‖ ^ 2 ∂μ
        ≤ ∫ ω, ((2 / lam) ^ 2 + S.indicator (fun _ ↦ η⁻¹ ^ 2) ω) ∂μ :=
          integral_mono hf_int ((integrable_const _).add hind_int) hpw
    _ = (2 / lam) ^ 2 + η⁻¹ ^ 2 * μ.real S := by
          rw [integral_add (integrable_const _) hind_int, integral_const,
            integral_indicator_const_of_nullMeasurableSet hS_nm]
          simp
    _ ≤ (2 / lam) ^ 2 +
          η⁻¹ ^ 2 * (4 * (Fintype.card d : ℝ) *
            Real.exp (-(m : ℝ) * ((lam ^ 2 / 8) / (B ^ 4 + B ^ 2 * lam / 6)))) := by
          gcongr
    _ = (2 / lam) ^ 2 +
          4 * (Fintype.card d : ℝ) * η⁻¹ ^ 2 *
            Real.exp (-(m : ℝ) * ((lam ^ 2 / 8) / (B ^ 4 + B ^ 2 * lam / 6))) := by ring

/-- **Uniform-in-`m` exponentially-decaying ridge corollary**: choosing
`η = Real.exp (-(m : ℝ) * c / 2)` with `c = (lam ^ 2 / 8) / (B ^ 4 + B ^ 2 * lam / 6)` gives an
inverse-Gram second-moment bound depending only on `(Fintype.card d, lam)`. -/
theorem integral_inv_sampleFeatureGramMatrix_add_exp_ridge_sq_le {d Ω : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) {F : Fin m → Ω → (d → ℝ)} (hF_ind : iIndepFun F μ)
    (hF_meas : ∀ s, AEMeasurable (F s) μ) {B : ℝ} (hB : 0 < B)
    (hF_bdd : ∀ s, ∀ᵐ ω ∂μ, ∑ i : d, F s ω i ^ 2 ≤ B ^ 2)
    {G : Matrix d d ℝ} (hG : ∀ s, ∫ ω, Matrix.vecMulVec (F s ω) (F s ω) ∂μ = G)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam • (1 : Matrix d d ℝ) ≤ G) :
    let c : ℝ := (lam ^ 2 / 8) / (B ^ 4 + B ^ 2 * lam / 6)
    ∫ ω, ‖(sampleFeatureGramMatrix F ω +
      Real.exp (-(m : ℝ) * c / 2) • (1 : Matrix d d ℝ))⁻¹‖ ^ 2 ∂μ ≤
      (2 / lam) ^ 2 + 4 * (Fintype.card d : ℝ) := by
  intro c
  have h := integral_inv_sampleFeatureGramMatrix_add_ridge_sq_le
    hm hF_ind hF_meas hB hF_bdd hG hlam_pos hlam (Real.exp_pos (-(m : ℝ) * c / 2))
  have hcancel : (Real.exp (-(m : ℝ) * c / 2))⁻¹ ^ 2 * Real.exp (-(m : ℝ) * c) = 1 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
    have hexp : (2 : ℕ) * -(-(m : ℝ) * c / 2) + -(m : ℝ) * c = 0 := by
      push_cast
      ring
    rw [hexp, Real.exp_zero]
  calc
    ∫ ω, ‖(sampleFeatureGramMatrix F ω + Real.exp (-(m : ℝ) * c / 2) • (1 : Matrix d d ℝ))⁻¹‖ ^ 2 ∂μ
        ≤ (2 / lam) ^ 2 +
            4 * (Fintype.card d : ℝ) * (Real.exp (-(m : ℝ) * c / 2))⁻¹ ^ 2 *
              Real.exp (-(m : ℝ) * c) := h
    _ = (2 / lam) ^ 2 +
          4 * (Fintype.card d : ℝ) *
            ((Real.exp (-(m : ℝ) * c / 2))⁻¹ ^ 2 * Real.exp (-(m : ℝ) * c)) := by ring
    _ = (2 / lam) ^ 2 + 4 * (Fintype.card d : ℝ) := by rw [hcancel, mul_one]

/-- **Eigenvalue-floor conditional inverse-Gram second-moment bound**: if the empirical Gram matrix
almost surely satisfies a uniform lower floor `δ • 1 ≤ sampleFeatureGramMatrix F ω` (`0 < δ`),
then its unregularized inverse second moment satisfies the corresponding tail-corrected bound. -/
theorem integral_inv_sampleFeatureGramMatrix_sq_le_of_floor {d Ω : Type*} [Fintype d]
    [DecidableEq d]
    [Nonempty d] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) {F : Fin m → Ω → (d → ℝ)} (hF_ind : iIndepFun F μ)
    (hF_meas : ∀ s, AEMeasurable (F s) μ) {B : ℝ} (hB : 0 < B)
    (hF_bdd : ∀ s, ∀ᵐ ω ∂μ, ∑ i : d, F s ω i ^ 2 ≤ B ^ 2)
    {G : Matrix d d ℝ} (hG : ∀ s, ∫ ω, Matrix.vecMulVec (F s ω) (F s ω) ∂μ = G)
    {lam δ : ℝ} (hlam_pos : 0 < lam) (hlam : lam • (1 : Matrix d d ℝ) ≤ G)
    (hδ : 0 < δ) (hfloor : ∀ᵐ ω ∂μ, δ • (1 : Matrix d d ℝ) ≤ sampleFeatureGramMatrix F ω) :
    ∫ ω, ‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2 ∂μ ≤
      (2 / lam) ^ 2 +
        4 * (Fintype.card d : ℝ) * δ⁻¹ ^ 2 *
          Real.exp (-(m : ℝ) * ((lam ^ 2 / 8) / (B ^ 4 + B ^ 2 * lam / 6))) := by
  set S : Set Ω := {ω | lam / 2 ≤ ‖sampleFeatureGramMatrix F ω - G‖}
  have hSG_meas : AEMeasurable (sampleFeatureGramMatrix F) μ :=
    aemeasurable_sampleFeatureGramMatrix hF_meas
  have hS_nm : NullMeasurableSet S μ :=
    nullMeasurableSet_preimage_of_aemeasurable ((hSG_meas.sub aemeasurable_const).norm)
      measurableSet_Ici
  have hf_meas : AEMeasurable (fun ω ↦ ‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2) μ :=
    ((measurable_matrix_inv.comp_aemeasurable hSG_meas).norm).pow_const 2
  have hf_bdd : ∀ᵐ ω ∂μ, ‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2 ≤ δ⁻¹ ^ 2 := by
    filter_upwards [hfloor] with ω hω
    exact pow_le_pow_left₀ (norm_nonneg _)
      (Matrix.PosDef.l2_opNorm_inv_le_of_smul_one_le hδ hω) 2
  have hf_int : Integrable (fun ω ↦ ‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2) μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (δ⁻¹ ^ 2) (by
      filter_upwards [hf_bdd] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hω)
  have hind_int : Integrable (S.indicator fun _ ↦ δ⁻¹ ^ 2) μ := by
    obtain ⟨T, hTm, hST⟩ := hS_nm
    exact ((integrable_const (δ⁻¹ ^ 2)).indicator hTm).congr
      (indicator_ae_eq_of_set_ae_eq hST.symm _)
  have hpw : ∀ᵐ ω ∂μ, ‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2 ≤
      (2 / lam) ^ 2 + S.indicator (fun _ ↦ δ⁻¹ ^ 2) ω := by
    filter_upwards [hf_bdd] with ω hω_bdd
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      linarith [sq_nonneg (2 / lam)]
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hlt : ‖sampleFeatureGramMatrix F ω - G‖ ≤ lam / 2 := le_of_not_ge hω
      exact (sampleFeatureGramMatrix_posDef_of_norm_sub_le_half hlam_pos hlam hlt).2
  have htail :=
    probReal_sampleFeatureGramMatrix_sub_ge_half_le hm hF_ind hF_meas hB hF_bdd hG hlam_pos
  calc
    ∫ ω, ‖(sampleFeatureGramMatrix F ω)⁻¹‖ ^ 2 ∂μ
        ≤ ∫ ω, ((2 / lam) ^ 2 + S.indicator (fun _ ↦ δ⁻¹ ^ 2) ω) ∂μ :=
          integral_mono_ae hf_int ((integrable_const _).add hind_int) hpw
    _ = (2 / lam) ^ 2 + δ⁻¹ ^ 2 * μ.real S := by
          rw [integral_add (integrable_const _) hind_int, integral_const,
            integral_indicator_const_of_nullMeasurableSet hS_nm]
          simp
    _ ≤ (2 / lam) ^ 2 +
          δ⁻¹ ^ 2 * (4 * (Fintype.card d : ℝ) *
            Real.exp (-(m : ℝ) * ((lam ^ 2 / 8) / (B ^ 4 + B ^ 2 * lam / 6)))) := by
          gcongr
    _ = (2 / lam) ^ 2 +
          4 * (Fintype.card d : ℝ) * δ⁻¹ ^ 2 *
            Real.exp (-(m : ℝ) * ((lam ^ 2 / 8) / (B ^ 4 + B ^ 2 * lam / 6))) := by ring

/-! ### Section 3: Non-Degenerate Positive & Sharpness Witnesses -/

private lemma isProbabilityMeasure_uniformBool :
    IsProbabilityMeasure
      ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)) := by
  constructor
  simp only [smul_apply, add_apply, Measure.dirac_apply,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma bernoulliGram_ge_one_sixth :
    (1 / 6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ !![1, 1 / 2; 1 / 2, 1 / 2] := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsym : (!![(1 : ℝ), 1 / 2; 1 / 2, 1 / 2] -
      (1 / 6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsym, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
    ite_true, ite_false, Fin.isValue, zero_ne_one, one_ne_zero]
  nlinarith [sq_nonneg (2 * v 1 + 3 * v 0), sq_nonneg (v 0)]

/-- **Non-degenerate positive witness on `Fin 2`**: i.i.d. uniform Bernoulli features
`F s ω = ![1, if ω s then 1 else 0]` satisfy all hypotheses of the concentration and
ridge-regularized inverse-Gram bounds with `B = Real.sqrt 2`, positive definite population Gram
matrix `G = !![1, 1 / 2; 1 / 2, 1 / 2]`, and spectral lower bound `lam = 1 / 6 > 0`. -/
theorem sampleFeatureGramMatrix_bernoulli_posDef_witness_fin_two (m : ℕ) :
    let uniformBool : Measure Bool :=
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
    let μ : Measure (Fin m → Bool) := Measure.pi (fun _ : Fin m ↦ uniformBool)
    let F : Fin m → (Fin m → Bool) → (Fin 2 → ℝ) :=
      fun s ω ↦ ![1, if ω s then 1 else 0]
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1 / 2]
    IsProbabilityMeasure μ ∧
      iIndepFun F μ ∧
      (∀ s, AEMeasurable (F s) μ) ∧
      (∀ s, ∀ᵐ ω ∂μ, ∑ i : Fin 2, F s ω i ^ 2 ≤ (Real.sqrt 2) ^ 2) ∧
      (∀ s, ∫ ω, Matrix.vecMulVec (F s ω) (F s ω) ∂μ = G) ∧
      G.PosDef ∧
      (1 / 6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ G := by
  intro uniformBool μ F G
  have : IsProbabilityMeasure uniformBool := isProbabilityMeasure_uniformBool
  have hprob : IsProbabilityMeasure μ := inferInstance
  let f0 : Bool → (Fin 2 → ℝ) := fun b ↦ ![1, if b then 1 else 0]
  have hind : iIndepFun F μ :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ (measurable_of_finite f0).aemeasurable)
  have hmeas : ∀ s, AEMeasurable (F s) μ :=
    fun s ↦ ((measurable_of_finite f0).comp (measurable_pi_apply s)).aemeasurable
  have hbdd : ∀ s, ∀ᵐ ω ∂μ, ∑ i : Fin 2, F s ω i ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    intro s
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Fin.sum_univ_two]
    cases hω : ω s
    · simp [F, hω]
    · simp [F, hω]; norm_num
  have hmean : ∀ s, ∫ ω, Matrix.vecMulVec (F s ω) (F s ω) ∂μ = G := by
    intro s
    have hmap : Measure.map (fun ω : Fin m → Bool ↦ ω s) μ = uniformBool :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ uniformBool) s).map_eq
    have hcomp : ∫ ω, Matrix.vecMulVec (F s ω) (F s ω) ∂μ =
        ∫ b, Matrix.vecMulVec (f0 b) (f0 b) ∂uniformBool := by
      rw [← hmap, integral_map (measurable_pi_apply s).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
    rw [hcomp]
    have hfin : Integrable (fun b ↦ Matrix.vecMulVec (f0 b) (f0 b))
        (Measure.dirac false) := integrable_dirac (by simp)
    have hfin' : Integrable (fun b ↦ Matrix.vecMulVec (f0 b) (f0 b))
        (Measure.dirac true) := integrable_dirac (by simp)
    simp only [uniformBool, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, integral_add_measure hfin hfin', integral_dirac]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, f0]
    norm_num
  have hG_lo : (1 / 6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ G := bernoulliGram_ge_one_sixth
  have hG_pd : G.PosDef := Matrix.PosDef.of_smul_one_le (by norm_num) hG_lo
  exact ⟨hprob, hind, hmeas, hbdd, hmean, hG_pd, hG_lo⟩

/-- **Sharpness / singularity witness**: for `d = Fin 2` and every `m ≥ 1`, i.i.d. uniform
Bernoulli features `F s ω = ![1, if ω s then 1 else 0]` produce a non-positive-definite (rank-one
singular) empirical Gram matrix with probability at least `2 / 2 ^ m`. -/
theorem probReal_sampleFeatureGramMatrix_not_posDef_ge_two_div_pow (m : ℕ) (hm : 1 ≤ m) :
    let uniformBool : Measure Bool :=
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
    let F : Fin m → (Fin m → Bool) → (Fin 2 → ℝ) :=
      fun s ω ↦ ![1, if ω s then 1 else 0]
    (2 : ℝ) / (2 : ℝ) ^ m ≤
      (Measure.pi (fun _ : Fin m ↦ uniformBool)).real
        {ω | ¬ (sampleFeatureGramMatrix F ω).PosDef} := by
  intro uniformBool F
  have : IsProbabilityMeasure uniformBool := isProbabilityMeasure_uniformBool
  let μ : Measure (Fin m → Bool) := Measure.pi (fun _ : Fin m ↦ uniformBool)
  let ω₀ : Fin m → Bool := fun _ ↦ false
  let ω₁ : Fin m → Bool := fun _ ↦ true
  have hne : ω₀ ≠ ω₁ := by
    intro h
    have h0 := congr_fun h ⟨0, hm⟩
    simp [ω₀, ω₁] at h0
  have hnot₀ : ¬ (sampleFeatureGramMatrix F ω₀).PosDef := by
    intro hpd
    let v : Fin 2 → ℝ := ![0, 1]
    have hv : v ≠ 0 := by
      intro h
      have h1 := congr_fun h 1
      simp [v] at h1
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv
    have hzero : star v ⬝ᵥ sampleFeatureGramMatrix F ω₀ *ᵥ v = 0 := by
      simp [v, ω₀, F, dotProduct, Matrix.mulVec, Fin.sum_univ_two, sampleFeatureGramMatrix_apply]
    linarith
  have hnot₁ : ¬ (sampleFeatureGramMatrix F ω₁).PosDef := by
    intro hpd
    let v : Fin 2 → ℝ := ![1, -1]
    have hv : v ≠ 0 := by
      intro h
      have h0 := congr_fun h 0
      simp [v] at h0
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv
    have hzero : star v ⬝ᵥ sampleFeatureGramMatrix F ω₁ *ᵥ v = 0 := by
      simp [v, ω₁, F, dotProduct, Matrix.mulVec, Fin.sum_univ_two, sampleFeatureGramMatrix_apply]
    linarith
  have hsub : ({ω₀, ω₁} : Set (Fin m → Bool)) ⊆ {ω | ¬ (sampleFeatureGramMatrix F ω).PosDef} := by
    intro ω hω
    rcases hω with rfl | rfl
    · exact hnot₀
    · exact hnot₁
  have hsing : ∀ b : Bool, uniformBool {b} = (2 : ℝ≥0∞)⁻¹ := by
    intro b
    cases b <;> simp [uniformBool]
  have hpi_sing : ∀ ω : Fin m → Bool, μ {ω} = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    intro ω
    have hset : ({ω} : Set (Fin m → Bool)) = Set.univ.pi (fun s ↦ {ω s}) := by
      ext f
      simp [funext_iff]
    rw [hset, Measure.pi_pi]
    simp [hsing, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
  have hpair : μ ({ω₀, ω₁} : Set (Fin m → Bool)) = 2 * ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    rw [Set.insert_eq ω₀ {ω₁},
      measure_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton ω₁),
      hpi_sing ω₀, hpi_sing ω₁, two_mul]
  have hpair_real : μ.real ({ω₀, ω₁} : Set (Fin m → Bool)) = (2 : ℝ) / (2 : ℝ) ^ m := by
    simp only [Measure.real, hpair, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_pow, div_eq_mul_inv]
  rw [← hpair_real]
  exact measureReal_mono hsub

end ProbabilityTheory

end
