module

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.Probability.Concentration.MatrixChernoff
public import PaperLib.Probability.StochasticApproximation.MartingaleNoise
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.NhdsWithin
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Matrix-Valued Martingales, Doob Decomposition, and Sublinear Growth

This module develops spectral minimum-eigenvalue perturbation bounds for real symmetric matrices,
matrix-valued martingales and submartingales in the Löwner order, the discrete-time matrix Doob
decomposition and its almost-sure uniqueness, and $o(\sqrt{n}\log n)$ almost-sure sublinear
growth for scalar and matrix-valued martingales under bounded conditional second moments:

1. **Frobenius uniform and order-closed instances (`Matrix.Norms.Frobenius`)**:
   `Matrix.frobeniusUniformSpace` and `Matrix.frobeniusOrderClosedTopology`, complementing
   `Matrix.frobeniusTopologicalSpace` and `Matrix.frobeniusCompleteSpace`.
2. **Minimum eigenvalue (`Matrix.lambdaMin`) and symmetric spectral inequalities**:
   sorted bottom-eigenvalue characterization `Matrix.IsHermitian.lambdaMin_eq_eigenvalues₀`,
   Rayleigh-form lower bounds `Matrix.IsSymm.lambdaMin_mul_sum_sq_le_dotProduct` and
   `Matrix.IsSymm.lambdaMin_le_dotProduct`, nullspace characterization
   `Matrix.PosSemidef.lambdaMin_eq_zero_of_mulVec_eq_zero`, Frobenius-vs-operator norm equivalence
   `Matrix.IsSymm.l2_opNorm_le_frobenius_norm` and
   `Matrix.IsSymm.frobenius_norm_le_sqrt_rank_mul_l2_opNorm`, Weyl's lower inequality
   `Matrix.IsSymm.le_lambdaMin_add`, and the Hoffman–Wielandt spectral Lipschitz bound
   `Matrix.IsSymm.abs_lambdaMin_sub_le_frobenius_norm`.
3. **Matrix-valued martingales and submartingales**:
   quadratic-form preservation `MeasureTheory.Martingale.dotProduct_mulVec`, entrywise martingale
   characterization `MeasureTheory.Martingale.matrix_entry` and
   `MeasureTheory.martingale_of_forall_entry_martingale`, symmetric polarization identity
   `Matrix.IsSymm.two_mul_apply_eq_polarization`, and conditional positive semidefiniteness
   `MeasureTheory.condExp_posSemidef`.
4. **Discrete-time matrix Doob decomposition and uniqueness**:
   `MeasureTheory.matrixDoobPredictable` and `MeasureTheory.matrixDoobMartingale` decomposing any
   symmetric matrix-valued submartingale `Y` into a predictable Löwner-nondecreasing process `A`
   with `A 0 = 0` and a symmetric matrix-valued martingale `M`, together with almost-sure
   uniqueness `MeasureTheory.matrixDoob_unique`.
5. **Local convergence and $o(\sqrt{n}\log n)$ martingale growth**:
   random predictable-scaling local convergence
   `MeasureTheory.Martingale.ae_tendsto_inv_smul_zero_of_summable_condExp_sq` and
   `MeasureTheory.Martingale.ae_tendsto_inv_smul_matrix_zero_of_summable_condExp_sq`, and
   almost-sure $(\sqrt{n}\log n)^{-1}$ decay under uniformly bounded conditional increment variance
   for both real martingales (`MeasureTheory.Martingale.ae_tendsto_div_sqrt_mul_log_zero`) and
   matrix-valued martingales (`MeasureTheory.Martingale.ae_tendsto_inv_smul_sqrt_mul_log_zero`).
6. **Non-vacuity and sharpness witnesses** on `TauCeti.Probability.rademacherMeasure`.

## Main declarations

* `Matrix.frobeniusUniformSpace`, `Matrix.frobeniusOrderClosedTopology`.
* `Matrix.IsHermitian.lambdaMin_eq_eigenvalues₀`,
  `Matrix.IsSymm.lambdaMin_eq_eigenvalues₀`, `Matrix.lambdaMin_of_not_isHermitian`,
  `Matrix.IsSymm.lambdaMin_le_eigenvalues₀`, `Matrix.IsSymm.lambdaMin_le_eigenvalues`,
  `Matrix.IsSymm.lambdaMin_mul_sum_sq_le_dotProduct`, `Matrix.IsSymm.lambdaMin_le_dotProduct`,
  `Matrix.IsSymm.exists_unit_eigenvector_lambdaMin`,
  `Matrix.PosSemidef.lambdaMin_eq_zero_of_mulVec_eq_zero`,
  `Matrix.IsSymm.abs_lambdaMin_le_l2_opNorm`.
* `Matrix.IsSymm.frobenius_norm_sq_eq_sum_eigenvalues₀_sq`,
  `Matrix.IsSymm.l2_opNorm_le_frobenius_norm`,
  `Matrix.IsSymm.frobenius_norm_le_sqrt_rank_mul_l2_opNorm`,
  `Matrix.IsSymm.le_lambdaMin_add`, `Matrix.IsSymm.abs_eigenvalues₀_sub_le_frobenius_norm`,
  `Matrix.IsSymm.abs_lambdaMin_sub_le_frobenius_norm`,
  `Matrix.IsSymm.tendsto_lambdaMin_of_tendsto_frobenius`.
* `MeasureTheory.Martingale.dotProduct_mulVec`, `MeasureTheory.Martingale.matrix_entry`,
  `MeasureTheory.martingale_of_forall_entry_martingale`,
  `Matrix.IsSymm.two_mul_apply_eq_polarization`, `MeasureTheory.condExp_isSymm`,
  `MeasureTheory.condExp_posSemidef`.
* `MeasureTheory.matrixDoobPredictable`, `MeasureTheory.matrixDoobPredictable_def`,
  `MeasureTheory.matrixDoobPredictable_zero`, `MeasureTheory.matrixDoobPredictable_succ`,
  `MeasureTheory.matrixDoobMartingale`, `MeasureTheory.matrixDoobMartingale_def`,
  `MeasureTheory.matrixDoobPredictable_add_martingale`,
  `MeasureTheory.stronglyMeasurable_matrixDoobPredictable_succ`,
  `MeasureTheory.stronglyAdapted_matrixDoobPredictable`,
  `MeasureTheory.integrable_matrixDoobPredictable`,
  `MeasureTheory.ae_isSymm_matrixDoobPredictable`,
  `MeasureTheory.ae_mono_matrixDoobPredictable`,
  `MeasureTheory.martingale_matrixDoobMartingale`,
  `MeasureTheory.ae_isSymm_matrixDoobMartingale`, `MeasureTheory.matrixDoob_unique`.
* `MeasureTheory.Martingale.ae_tendsto_inv_smul_zero_of_summable_condExp_sq`,
  `MeasureTheory.Martingale.ae_tendsto_inv_smul_matrix_zero_of_summable_condExp_sq`,
  `MeasureTheory.Martingale.ae_tendsto_div_sqrt_mul_log_zero`,
  `MeasureTheory.Martingale.ae_tendsto_inv_smul_sqrt_mul_log_zero`.
* `MeasureTheory.exists_nontrivial_matrixDoob_witness`,
  `MeasureTheory.exists_not_submartingale_matrixDoob_not_mono`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

/-! ### 0. Frobenius Uniform and Order-Closed Instances -/

namespace Matrix

/-- The uniformity underlying the Frobenius norm on finite matrices. -/
protected abbrev frobeniusUniformSpace (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [NormedAddCommGroup α] : UniformSpace (Matrix m n α) :=
  (Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := α)).toUniformSpace

/-- The Löwner order on real square matrices is closed in `Matrix.frobeniusTopologicalSpace`. -/
protected theorem frobeniusOrderClosedTopology {n : Type*} [Fintype n] :
    @OrderClosedTopology (Matrix n n ℝ) (Matrix.frobeniusTopologicalSpace n n ℝ) _ :=
  let _ : TopologicalSpace (Matrix n n ℝ) := Matrix.frobeniusTopologicalSpace n n ℝ
  { isClosed_le' := isClosed_le_of_isClosed_nonneg <| by
      classical
      have hentry (i j : n) : Continuous (fun A : Matrix n n ℝ ↦ A i j) := by
        let instN : NormedAddCommGroup (Matrix n n ℝ) := Matrix.frobeniusNormedAddCommGroup
        refine @Metric.continuous_iff (Matrix n n ℝ) ℝ
          instN.toPseudoMetricSpace _ _ |>.mpr fun A ε hε ↦ ⟨ε, hε, fun B hB ↦ ?_⟩
        rw [dist_eq_norm] at hB ⊢
        exact (Matrix.norm_apply_le_frobenius_norm (B - A) i j).trans_lt hB
      have hsum_cont : ∀ (s : Finset n) (g : n → Matrix n n ℝ → ℝ),
          (∀ k ∈ s, Continuous (g k)) → Continuous (fun A ↦ ∑ k ∈ s, g k A) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _ _; simpa only [Finset.sum_empty] using continuous_const
        | insert a s ha ih =>
            intro g hg
            have hstep : (fun A ↦ ∑ k ∈ insert a s, g k A) = fun A ↦ g a A + ∑ k ∈ s, g k A := by
              ext A; exact Finset.sum_insert ha
            rw [hstep]
            exact (hg a (Finset.mem_insert_self a s)).add
              (ih g fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))
      have heq : {A : Matrix n n ℝ | 0 ≤ A} =
          {A : Matrix n n ℝ | A.IsSymm} ∩
            ⋂ v : n → ℝ, {A : Matrix n n ℝ | 0 ≤ dotProduct v (A *ᵥ v)} := by
        ext A
        simp [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec,
          Matrix.isHermitian_iff_isSymm]
      rw [heq]
      refine IsClosed.inter ?_ (isClosed_iInter fun v ↦ isClosed_le continuous_const ?_)
      · have hsymm : {A : Matrix n n ℝ | A.IsSymm} =
            ⋂ i : n, ⋂ j : n, {A : Matrix n n ℝ | A j i = A i j} := by
          ext A; simp [Matrix.IsSymm, ← Matrix.ext_iff]
        rw [hsymm]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq (hentry j i) (hentry i j)
      · simp only [dotProduct, Matrix.mulVec]
        exact hsum_cont _ _ fun i _ ↦ continuous_const.mul
          (hsum_cont _ _ fun j _ ↦ (hentry i j).mul continuous_const) }

namespace Norms.Frobenius
attribute [scoped instance 1100] Matrix.frobeniusUniformSpace
attribute [scoped instance 1100] Matrix.frobeniusOrderClosedTopology
end Norms.Frobenius

/-! ### 1. Minimum Eigenvalue and Spectral Inequalities for Symmetric Matrices -/

section LambdaMin

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- On nonempty `d`, `lambdaMin` of Hermitian `A` is `hA.eigenvalues₀ ⟨Fintype.card d - 1, _⟩`. -/
theorem IsHermitian.lambdaMin_eq_eigenvalues₀ [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsHermitian) :
    A.lambdaMin =
      hA.eigenvalues₀ ⟨Fintype.card d - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩ := by
  let last : Fin (Fintype.card d) :=
    ⟨Fintype.card d - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  refine le_antisymm ?_ ?_
  · rw [← hA.eigenvalues_apply_equivOfCardEq]
    exact hA.lambdaMin_le_eigenvalues (e last)
  · obtain ⟨i, hi⟩ := hA.exists_eigenvalues_eq_lambdaMin
    rw [← hi, ← Equiv.apply_symm_apply e i, hA.eigenvalues_apply_equivOfCardEq]
    exact hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm i).isLt)

/-- On nonempty `d`, `lambdaMin` of real symmetric `A` is the bottom sorted eigenvalue. -/
theorem IsSymm.lambdaMin_eq_eigenvalues₀ [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) :
    A.lambdaMin = (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀
      ⟨Fintype.card d - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩ :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).lambdaMin_eq_eigenvalues₀

/-- For a non-Hermitian matrix, `lambdaMin` defaults to `0`. -/
theorem lambdaMin_of_not_isHermitian {A : Matrix d d ℝ} (hA : ¬ A.IsHermitian) :
    A.lambdaMin = 0 := by
  have hneg : ¬ (-A).IsHermitian := fun h ↦ hA (by simpa only [neg_neg] using h.neg)
  rw [lambdaMin_def, Matrix.lambdaMax_of_not_isHermitian hneg, neg_zero]

/-- Every sorted eigenvalue of a symmetric matrix is at least `A.lambdaMin`. -/
theorem IsSymm.lambdaMin_le_eigenvalues₀ [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) (i : Fin (Fintype.card d)) :
    A.lambdaMin ≤ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ i := by
  rw [hA.lambdaMin_eq_eigenvalues₀]
  exact (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.isLt)

/-- Every indexed eigenvalue of a symmetric matrix is at least `A.lambdaMin`. -/
theorem IsSymm.lambdaMin_le_eigenvalues {A : Matrix d d ℝ}
    (hA : A.IsSymm) (i : d) :
    A.lambdaMin ≤ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i :=
  (Matrix.isHermitian_iff_isSymm.mpr hA).lambdaMin_le_eigenvalues i

/-- Rayleigh lower bound for `Matrix.lambdaMin`: `A.lambdaMin * ∑ i, v i ^ 2 ≤ v ⬝ᵥ (A *ᵥ v)`. -/
theorem IsSymm.lambdaMin_mul_sum_sq_le_dotProduct {A : Matrix d d ℝ} (hA : A.IsSymm) (v : d → ℝ) :
    A.lambdaMin * (∑ i, v i ^ 2) ≤ dotProduct v (A *ᵥ v) := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    let U : Matrix d d ℝ := (hH.eigenvectorUnitary : Matrix d d ℝ)
    let D : Matrix d d ℝ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
    let w : d → ℝ := Uᵀ *ᵥ v
    have hspec : A = U * D * star U := hH.spectral_theorem
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hstar : star U = Uᵀ := rfl
    have hvU : v ᵥ* U = w := (Matrix.mulVec_transpose U v).symm
    have hquad : dotProduct v (A *ᵥ v) = ∑ i, hH.eigenvalues i * (w i) ^ 2 := by
      calc dotProduct v (A *ᵥ v)
          = dotProduct v ((U * D * Uᵀ) *ᵥ v) := by rw [← hstar, ← hspec]
        _ = dotProduct v (U *ᵥ (D *ᵥ w)) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, w]
        _ = (v ᵥ* U) ⬝ᵥ (D *ᵥ w) := Matrix.dotProduct_mulVec v U (D *ᵥ w)
        _ = dotProduct w (D *ᵥ w) := by rw [hvU]
        _ = ∑ i, hH.eigenvalues i * (w i) ^ 2 := by
            simp only [dotProduct, D, Matrix.mulVec_diagonal, Function.comp_apply,
              RCLike.ofReal_real_eq_id, id_eq]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hnorm : ∑ i, (w i) ^ 2 = ∑ i, (v i) ^ 2 := by
      have hww : dotProduct w w = dotProduct v v := by
        calc dotProduct w w
            = (v ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ v) := by rw [hvU]
          _ = dotProduct v (U *ᵥ (Uᵀ *ᵥ v)) := (Matrix.dotProduct_mulVec v U (Uᵀ *ᵥ v)).symm
          _ = dotProduct v ((U * star U) *ᵥ v) := by rw [Matrix.mulVec_mulVec, hstar]
          _ = dotProduct v v := by rw [hUU, Matrix.one_mulVec]
      simpa only [dotProduct, sq] using hww
    rw [hquad, ← hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hA.lambdaMin_le_eigenvalues i) (sq_nonneg _)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    simp

/-- Unit-vector Rayleigh bound: if `∑ i, v i ^ 2 = 1`, then `A.lambdaMin ≤ v ⬝ᵥ (A *ᵥ v)`. -/
theorem IsSymm.lambdaMin_le_dotProduct {A : Matrix d d ℝ} (hA : A.IsSymm) {v : d → ℝ}
    (hv : ∑ i, v i ^ 2 = 1) :
    A.lambdaMin ≤ dotProduct v (A *ᵥ v) := by
  simpa only [hv, mul_one] using hA.lambdaMin_mul_sum_sq_le_dotProduct v

/-- A real symmetric matrix on a nonempty index type admits a unit eigenvector achieving
`A.lambdaMin` both in the eigenvalue equation and in the Rayleigh quotient. -/
theorem IsSymm.exists_unit_eigenvector_lambdaMin [Nonempty d] {A : Matrix d d ℝ} (hA : A.IsSymm) :
    ∃ v : d → ℝ, (∑ i, v i ^ 2 = 1) ∧ A *ᵥ v = A.lambdaMin • v ∧
      dotProduct v (A *ᵥ v) = A.lambdaMin := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let idx : d := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d)))
    ⟨Fintype.card d - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩
  let v : d → ℝ := ⇑(hH.eigenvectorBasis idx)
  have hv_unit : ∑ i, v i ^ 2 = 1 := by
    have h1 := hH.eigenvectorBasis.orthonormal.1 idx
    rw [EuclideanSpace.norm_eq] at h1
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) h1
    rw [one_pow] at hsq
    simpa only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.norm_eq_abs,
      sq_abs, v] using hsq
  have heig_val : hH.eigenvalues idx = A.lambdaMin :=
    (hH.eigenvalues_apply_equivOfCardEq _).trans hA.lambdaMin_eq_eigenvalues₀.symm
  have hmul : A *ᵥ v = A.lambdaMin • v := by
    simpa only [v, heig_val] using hH.mulVec_eigenvectorBasis idx
  refine ⟨v, hv_unit, hmul, ?_⟩
  rw [hmul, dotProduct_smul, smul_eq_mul,
    show dotProduct v v = ∑ i, v i ^ 2 by simp only [dotProduct, sq], hv_unit, mul_one]

/-- A positive-semidefinite real matrix with a nontrivial null vector has `A.lambdaMin = 0`. -/
theorem PosSemidef.lambdaMin_eq_zero_of_mulVec_eq_zero {A : Matrix d d ℝ} (hA : A.PosSemidef)
    {v : d → ℝ} (hv : v ≠ 0) (hAv : A *ᵥ v = 0) :
    A.lambdaMin = 0 := by
  have hsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hle : A.lambdaMin * (∑ i, v i ^ 2) ≤ 0 := by
    simpa only [hAv, dotProduct_zero] using hsymm.lambdaMin_mul_sum_sq_le_dotProduct v
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hv_pos : 0 < ∑ i, v i ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  exact le_antisymm (nonpos_of_mul_nonpos_left hle hv_pos) hA.lambdaMin_nonneg

section SpectralNorms

open scoped Matrix.Norms.L2Operator

/-- For a real symmetric matrix, `|A.lambdaMin|` is bounded by the Euclidean operator norm. -/
theorem IsSymm.abs_lambdaMin_le_l2_opNorm {A : Matrix d d ℝ} (hA : A.IsSymm) :
    |A.lambdaMin| ≤ ‖A‖ := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    rw [hA.lambdaMin_eq_eigenvalues₀, ← hH.eigenvalues_apply_equivOfCardEq,
      hH.l2_opNorm_eq_norm_eigenvalues]
    exact norm_le_pi_norm hH.eigenvalues _
  · have : IsEmpty d := not_nonempty_iff.mp hd
    simp

/-- Weyl's lower inequality for `lambdaMin`: `A.lambdaMin + B.lambdaMin ≤ (A + B).lambdaMin`. -/
theorem IsSymm.le_lambdaMin_add {A B : Matrix d d ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    A.lambdaMin + B.lambdaMin ≤ (A + B).lambdaMin := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    let hHA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    let hHB : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
    let idx : Fin (Fintype.card d) :=
      ⟨Fintype.card d - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩
    have hk : (idx : ℕ) + Fintype.card d ≤ (idx : ℕ) + (idx : ℕ) + 1 := by
      dsimp only [idx]; have hpos : 1 ≤ Fintype.card d := Fintype.card_pos; omega
    rw [hA.lambdaMin_eq_eigenvalues₀, hB.lambdaMin_eq_eigenvalues₀,
      (hA.add hB).lambdaMin_eq_eigenvalues₀]
    exact hHA.le_eigenvalues₀_add hHB hk
  · have : IsEmpty d := not_nonempty_iff.mp hd
    simp

end SpectralNorms

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius

/-- For a real symmetric matrix, the squared Frobenius norm equals the sum of squared sorted
eigenvalues. -/
theorem IsSymm.frobenius_norm_sq_eq_sum_eigenvalues₀_sq {A : Matrix d d ℝ}
    (hA : A.IsSymm) :
    ‖A‖ ^ 2 = ∑ i : Fin (Fintype.card d),
      ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ i) ^ 2 := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hinner_tr : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul A A, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  let U : Matrix d d ℝ := (hH.eigenvectorUnitary : Matrix d d ℝ)
  let D : Matrix d d ℝ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hspec : A = U * D * star U := hH.spectral_theorem
  have hU_orth : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hD_symm : Dᵀ = D := by simp [D]
  have hAtA : Aᵀ * A = U * (D * D) * star U := by
    calc Aᵀ * A = (U * D * star U)ᵀ * (U * D * star U) := by rw [← hspec]
      _ = ((star U)ᵀ * Dᵀ * Uᵀ) * (U * D * star U) := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = U * D * (star U * U) * D * star U := by
          rw [hD_symm, show (star U)ᵀ = U from Matrix.transpose_transpose U,
            show Uᵀ = star U from rfl]
          simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hU_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hinner_tr, hAtA, Matrix.trace_mul_cycle, hU_orth, Matrix.one_mul]
  have hDD : (D * D).trace = ∑ i : d, (hH.eigenvalues i) ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [D, Matrix.diag_apply, sq]
  rw [hDD, ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d)))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hH.eigenvalues_apply_equivOfCardEq]

/-- For a real symmetric matrix, the Euclidean operator norm is at most the Frobenius norm. -/
theorem IsSymm.l2_opNorm_le_frobenius_norm {A : Matrix d d ℝ} (hA : A.IsSymm) :
    @norm (Matrix d d ℝ) Matrix.instL2OpNormedRing.toNorm A ≤ ‖A‖ := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    rw [hH.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
    have hi_eq := (hH.eigenvalues_apply_equivOfCardEq (e.symm i)).symm
    rw [Equiv.apply_symm_apply] at hi_eq
    have hsq : (hH.eigenvalues i) ^ 2 ≤ ‖A‖ ^ 2 := by
      rw [hA.frobenius_norm_sq_eq_sum_eigenvalues₀_sq, ← hi_eq]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (e.symm i))
    rw [Real.norm_eq_abs]
    nlinarith [norm_nonneg A, sq_abs (hH.eigenvalues i), abs_nonneg (hH.eigenvalues i)]
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hA0 : A = 0 := Subsingleton.elim A 0
    subst hA0
    change @norm (Matrix d d ℝ) Matrix.instL2OpNormedRing.toNorm 0 ≤ ‖(0 : Matrix d d ℝ)‖
    have h0 : @norm (Matrix d d ℝ) Matrix.instL2OpNormedRing.toNorm 0 = 0 :=
      @norm_zero _ Matrix.instL2OpNormedAddCommGroup.toSeminormedAddCommGroup.toSeminormedAddGroup
    rw [h0, norm_zero]

/-- For a real symmetric matrix, the Frobenius norm is at most `√(rank A)` times the Euclidean
operator norm. -/
theorem IsSymm.frobenius_norm_le_sqrt_rank_mul_l2_opNorm {A : Matrix d d ℝ}
    (hA : A.IsSymm) :
    ‖A‖ ≤ Real.sqrt (A.rank : ℝ) *
      @norm (Matrix d d ℝ) Matrix.instL2OpNormedRing.toNorm A := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  set opN : ℝ := @norm (Matrix d d ℝ) Matrix.instL2OpNormedRing.toNorm A
  have hopN_eq : opN = ‖hH.eigenvalues‖ := hH.l2_opNorm_eq_norm_eigenvalues
  have hopN_nn : 0 ≤ opN := hopN_eq ▸ norm_nonneg _
  have hsq : ‖A‖ ^ 2 ≤ (A.rank : ℝ) * opN ^ 2 := by
    rw [hA.frobenius_norm_sq_eq_sum_eigenvalues₀_sq, hH.rank_eq_card_non_zero_eigenvalues₀]
    let S : Finset (Fin (Fintype.card d)) := Finset.univ.filter fun i ↦ hH.eigenvalues₀ i ≠ 0
    have hsum_eq : ∑ i : Fin (Fintype.card d), (hH.eigenvalues₀ i) ^ 2 =
        ∑ i ∈ S, (hH.eigenvalues₀ i) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ hH.eigenvalues₀ i ≠ 0)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ hH.eigenvalues₀ i ≠ 0),
          (hH.eigenvalues₀ i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
      rw [hzero, add_zero]
    rw [hsum_eq, Fintype.card_subtype]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hle : |hH.eigenvalues₀ i| ≤ opN := by
      rw [hopN_eq, ← hH.eigenvalues_apply_equivOfCardEq]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg A), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq hopN_nn] at hsqrt

/-- Hoffman–Wielandt Lipschitz bound for every sorted eigenvalue of a symmetric matrix in the
Frobenius norm. -/
theorem IsSymm.abs_eigenvalues₀_sub_le_frobenius_norm {A B : Matrix d d ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (i : Fin (Fintype.card d)) :
    |(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ i -
      (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues₀ i| ≤ ‖A - B‖ := by
  let hHA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let hHB : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  have hsingle : (hHA.eigenvalues₀ i - hHB.eigenvalues₀ i) ^ 2 ≤ ‖A - B‖ ^ 2 :=
    (Finset.single_le_sum (f := fun j ↦ (hHA.eigenvalues₀ j - hHB.eigenvalues₀ j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      (hHA.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hHB)
  nlinarith [norm_nonneg (A - B), sq_abs (hHA.eigenvalues₀ i - hHB.eigenvalues₀ i),
    abs_nonneg (hHA.eigenvalues₀ i - hHB.eigenvalues₀ i)]

/-- Hoffman–Wielandt Lipschitz bound for `Matrix.lambdaMin` in the Frobenius norm:
`|A.lambdaMin - B.lambdaMin| ≤ ‖A - B‖_F`. -/
theorem IsSymm.abs_lambdaMin_sub_le_frobenius_norm {A B : Matrix d d ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    |A.lambdaMin - B.lambdaMin| ≤ ‖A - B‖ := by
  classical
  by_cases hd : Nonempty d
  · have : Nonempty d := hd; rw [hA.lambdaMin_eq_eigenvalues₀, hB.lambdaMin_eq_eigenvalues₀]
    exact hA.abs_eigenvalues₀_sub_le_frobenius_norm hB _
  · have : IsEmpty d := not_nonempty_iff.mp hd; simp

/-- Frobenius-norm convergence of symmetric matrices implies convergence of `Matrix.lambdaMin`. -/
theorem IsSymm.tendsto_lambdaMin_of_tendsto_frobenius {A : ℕ → Matrix d d ℝ}
    {L : Matrix d d ℝ} (hA : ∀ n, (A n).IsSymm) (hL : L.IsSymm)
    (hlim : Tendsto A atTop (𝓝 L)) :
    Tendsto (fun n ↦ (A n).lambdaMin) atTop (𝓝 L.lambdaMin) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq]
  exact ((hA n).abs_lambdaMin_sub_le_frobenius_norm hL).trans_lt
    (by simpa only [dist_eq_norm] using hN n hn)

end FrobeniusBounds

end LambdaMin

section Polarization

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Polarization identity for real symmetric matrices: `2 * A i j` equals the difference of
quadratic forms on `e_i + e_j`, `e_i`, and `e_j`. -/
theorem IsSymm.two_mul_apply_eq_polarization {A : Matrix d d ℝ} (hA : A.IsSymm) (i j : d) :
    2 * A i j =
      dotProduct (Pi.single i 1 + Pi.single j 1) (A *ᵥ (Pi.single i 1 + Pi.single j 1)) -
        dotProduct (Pi.single i 1) (A *ᵥ Pi.single i 1) -
        dotProduct (Pi.single j 1) (A *ᵥ Pi.single j 1) := by
  have hsingle (u v : d) : dotProduct (Pi.single u 1) (A *ᵥ Pi.single v 1) = A u v := by
    simp [dotProduct, Pi.single_apply]
  have hji : A j i = A i j := congrFun (congrFun hA i) j
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    hsingle i i, hsingle i j, hsingle j i, hsingle j j, hji]
  ring

end Polarization

end Matrix

/-! ### 2. Matrix-Valued Martingales, Conditional Positivity, and Doob Decomposition -/

namespace MeasureTheory

section MatrixMartingale

open scoped Matrix.Norms.Frobenius

variable {Ω d : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [Fintype d] {ℱ : Filtration ℕ mΩ}

/-- For any vector `v : d → ℝ`, the quadratic form `v ⬝ᵥ (M_n *ᵥ v)` of a matrix-valued
martingale `M` is a real-valued martingale. -/
theorem Martingale.dotProduct_mulVec {M : ℕ → Ω → Matrix d d ℝ} (hM : Martingale M ℱ μ)
    (v : d → ℝ) :
    Martingale (fun n ω ↦ dotProduct v (M n ω *ᵥ v)) ℱ μ := by
  classical
  let φ : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ dotProduct v (A *ᵥ v)
      map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r A ↦ by simp only [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  refine ⟨fun n ↦ φ.continuous.comp_stronglyMeasurable (hM.stronglyMeasurable n), fun i j hij ↦ ?_⟩
  exact (φ.comp_condExp_comm (m := ℱ i) (hM.integrable j)).symm.trans
    ((hM.condExp_ae_eq hij).mono fun ω hω ↦ congrArg φ hω)

/-- Each entry `(M_n)_{i,j}` of a matrix-valued martingale `M` is a real-valued martingale. -/
theorem Martingale.matrix_entry {M : ℕ → Ω → Matrix d d ℝ} (hM : Martingale M ℱ μ) (i j : d) :
    Martingale (fun n ω ↦ M n ω i j) ℱ μ := by
  classical
  let φ : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨fun n ↦ φ.continuous.comp_stronglyMeasurable (hM.stronglyMeasurable n), fun s t hst ↦ ?_⟩
  exact (φ.comp_condExp_comm (m := ℱ s) (hM.integrable t)).symm.trans
    ((hM.condExp_ae_eq hst).mono fun ω hω ↦ congrArg φ hω)

/-- An adapted matrix-valued process whose entries are all real-valued martingales is a
matrix-valued martingale. -/
theorem martingale_of_forall_entry_martingale {M : ℕ → Ω → Matrix d d ℝ}
    (hadp : StronglyAdapted ℱ M) (hentry : ∀ i j : d, Martingale (fun n ω ↦ M n ω i j) ℱ μ) :
    Martingale M ℱ μ := by
  classical
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  have hsum : ∀ A : Matrix d d ℝ,
      A = ∑ i : d, ∑ j : d, A i j • (Matrix.single i j (1 : ℝ)) := fun A ↦ by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hia]) (by simp),
      Finset.sum_eq_single b (fun j _ hjb ↦ by simp [hjb]) (by simp)]
    simp
  have hcomp : ∀ i j : d,
      μ[fun ω ↦ M t ω i j • (Matrix.single i j (1 : ℝ)) | ℱ s] =ᵐ[μ]
        fun ω ↦ M s ω i j • (Matrix.single i j (1 : ℝ)) := fun i j ↦ by
    let ψ : ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun r ↦ r • (Matrix.single i j (1 : ℝ))
        map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ _
        map_smul' := fun r₁ r₂ ↦ mul_smul r₁ r₂ _ }
    exact (ψ.comp_condExp_comm (m := ℱ s) ((hentry i j).integrable t)).symm.trans
      (((hentry i j).condExp_ae_eq hst).mono fun ω hω ↦ congrArg ψ hω)
  have hint : ∀ i j : d, Integrable (fun ω ↦ M t ω i j • (Matrix.single i j (1 : ℝ))) μ :=
    fun i j ↦ ((hentry i j).integrable t).smul_const (Matrix.single i j (1 : ℝ))
  have hcond_sum :
      μ[fun ω ↦ ∑ i : d, ∑ j : d, M t ω i j • (Matrix.single i j (1 : ℝ)) | ℱ s] =ᵐ[μ]
        fun ω ↦ ∑ i : d, ∑ j : d, M s ω i j • (Matrix.single i j (1 : ℝ)) := by
    have houter := condExp_finsetSum (μ := μ)
      (fun i (_ : i ∈ Finset.univ) ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j) (ℱ s)
    have hinner : ∀ i : d,
        μ[fun ω ↦ ∑ j : d, M t ω i j • (Matrix.single i j (1 : ℝ)) | ℱ s] =ᵐ[μ]
          fun ω ↦ ∑ j : d, M s ω i j • (Matrix.single i j (1 : ℝ)) := fun i ↦ by
      have hi := condExp_finsetSum (μ := μ) (fun j (_ : j ∈ Finset.univ) ↦ hint i j) (ℱ s)
      have hfun_i : (fun ω ↦ ∑ j : d, M t ω i j • (Matrix.single i j (1 : ℝ))) =
          ∑ j : d, fun ω ↦ M t ω i j • (Matrix.single i j (1 : ℝ)) := by
        ext ω; simp only [Finset.sum_apply]
      rw [hfun_i]
      filter_upwards [hi, (ae_all_iff).mpr fun j ↦ hcomp i j] with ω hω1 hω2
      rw [hω1]; simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ hω2 j
    have hfun_outer : (fun ω ↦ ∑ i : d, ∑ j : d, M t ω i j • (Matrix.single i j (1 : ℝ))) =
        ∑ i : d, fun ω ↦ ∑ j : d, M t ω i j • (Matrix.single i j (1 : ℝ)) := by
      ext ω; simp only [Finset.sum_apply]
    rw [hfun_outer]
    filter_upwards [houter, (ae_all_iff).mpr hinner] with ω hω1 hω2
    rw [hω1]; simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hω2 i
  have hMt_eq : (fun ω ↦ ∑ i : d, ∑ j : d, M t ω i j • (Matrix.single i j (1 : ℝ))) = M t :=
    funext fun ω ↦ (hsum (M t ω)).symm
  filter_upwards [hcond_sum] with ω hω
  rw [hMt_eq] at hω
  exact hω.trans (hsum (M s ω)).symm

/-- Conditional expectation preserves almost-sure matrix symmetry on any measure space. -/
theorem condExp_isSymm {𝒢 : MeasurableSpace Ω}
    {Z : Ω → Matrix d d ℝ} (hZ_int : Integrable Z μ) (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsSymm) :
    ∀ᵐ ω ∂μ, (μ[Z | 𝒢] ω).IsSymm := by
  classical
  let trCLM : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := fun r A ↦ Matrix.transpose_smul r A }
  filter_upwards [trCLM.comp_condExp_comm (m := 𝒢) hZ_int,
    condExp_congr_ae (hZ_symm.mono fun _ hω ↦ hω)] with ω hω1 hω2
  exact hω1.trans hω2

/-- Conditional expectation preserves almost-sure positive semidefiniteness on any measure
space. -/
theorem condExp_posSemidef {𝒢 : MeasurableSpace Ω}
    {Z : Ω → Matrix d d ℝ} (hZ_int : Integrable Z μ) (hZ_psd : ∀ᵐ ω ∂μ, (Z ω).PosSemidef) :
    ∀ᵐ ω ∂μ, (μ[Z | 𝒢] ω).PosSemidef := by
  classical
  have hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsSymm :=
    hZ_psd.mono fun _ hω ↦ Matrix.isHermitian_iff_isSymm.mp hω.isHermitian
  have hq : ∀ q : d → ℚ, ∀ᵐ ω ∂μ,
      0 ≤ dotProduct (fun i ↦ (q i : ℝ)) (μ[Z | 𝒢] ω *ᵥ (fun i ↦ (q i : ℝ))) := fun q ↦ by
    let v : d → ℝ := fun i ↦ (q i : ℝ)
    let φ : Matrix d d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ dotProduct v (A *ᵥ v),
        map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add],
        map_smul' := fun r A ↦ by
          simp only [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
    filter_upwards [φ.comp_condExp_comm (m := 𝒢) hZ_int,
      condExp_nonneg (hZ_psd.mono fun ω hω ↦ hω.dotProduct_mulVec_nonneg v)] with ω hω1 hω2
    change 0 ≤ (⇑φ ∘ μ[Z | 𝒢]) ω
    exact hω1 ▸ hω2
  filter_upwards [condExp_isSymm hZ_int hZ_symm, (ae_all_iff).mpr hq] with ω hsymm hqω
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun v ↦ ?_⟩
  have hf_cont : Continuous (fun u : d → ℝ ↦ dotProduct u (μ[Z | 𝒢] ω *ᵥ u)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  exact (DenseRange.piMap fun _ ↦ Rat.denseRange_cast).induction_on v
    (isClosed_le continuous_const hf_cont) hqω

/-! ### 3. Discrete-Time Matrix Doob Decomposition and Uniqueness -/

/-- The predictable Löwner-nondecreasing compensator `A_n = ∑_{k < n} μ[Y_{k+1} - Y_k | ℱ_k]`
in the discrete-time Doob decomposition of a matrix-valued process `Y`. -/
@[expose] def matrixDoobPredictable (Y : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) : Matrix d d ℝ :=
  ∑ k ∈ Finset.range n, μ[fun ω' ↦ Y (k + 1) ω' - Y k ω' | ℱ k] ω

/-- Definitional equation for `MeasureTheory.matrixDoobPredictable`. -/
theorem matrixDoobPredictable_def (Y : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ mΩ)
    (μ : Measure Ω) (n : ℕ) (ω : Ω) : matrixDoobPredictable Y ℱ μ n ω =
      ∑ k ∈ Finset.range n, μ[fun ω' ↦ Y (k + 1) ω' - Y k ω' | ℱ k] ω := rfl

/-- At `n = 0`, `matrixDoobPredictable` vanishes identically. -/
@[simp, grind =]
theorem matrixDoobPredictable_zero (Y : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ mΩ)
    (μ : Measure Ω) (ω : Ω) : matrixDoobPredictable Y ℱ μ 0 ω = 0 := by
  simp [matrixDoobPredictable_def]

/-- One-step recurrence for `matrixDoobPredictable`. -/
@[simp, grind =]
theorem matrixDoobPredictable_succ (Y : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ mΩ)
    (μ : Measure Ω) (n : ℕ) (ω : Ω) : matrixDoobPredictable Y ℱ μ (n + 1) ω =
      matrixDoobPredictable Y ℱ μ n ω + μ[fun ω' ↦ Y (n + 1) ω' - Y n ω' | ℱ n] ω := by
  rw [matrixDoobPredictable_def, Finset.sum_range_succ, ← matrixDoobPredictable_def]

/-- The martingale component `M_n = Y_n - matrixDoobPredictable Y ℱ μ n` in the discrete-time
matrix Doob decomposition. -/
@[expose] def matrixDoobMartingale (Y : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ mΩ)
    (μ : Measure Ω) (n : ℕ) (ω : Ω) : Matrix d d ℝ :=
  Y n ω - matrixDoobPredictable Y ℱ μ n ω

/-- Definitional equation for `MeasureTheory.matrixDoobMartingale`. -/
theorem matrixDoobMartingale_def (Y : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ mΩ)
    (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    matrixDoobMartingale Y ℱ μ n ω = Y n ω - matrixDoobPredictable Y ℱ μ n ω := rfl

/-- Exact pathwise Doob decomposition identity `Y n ω = A n ω + M n ω`. -/
@[simp, grind =]
theorem matrixDoobPredictable_add_martingale (Y : ℕ → Ω → Matrix d d ℝ) (ℱ : Filtration ℕ mΩ)
    (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    matrixDoobPredictable Y ℱ μ n ω + matrixDoobMartingale Y ℱ μ n ω = Y n ω := by
  simp [matrixDoobMartingale_def]

/-- Predictability: `matrixDoobPredictable Y ℱ μ (n + 1)` is strongly `ℱ n`-measurable. -/
theorem stronglyMeasurable_matrixDoobPredictable_succ (Y : ℕ → Ω → Matrix d d ℝ)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (n : ℕ) :
    StronglyMeasurable[ℱ n] (matrixDoobPredictable Y ℱ μ (n + 1)) := by
  rw [show matrixDoobPredictable Y ℱ μ (n + 1) =
      ∑ k ∈ Finset.range (n + 1), μ[fun ω' ↦ Y (k + 1) ω' - Y k ω' | ℱ k] by
    ext ω; simp only [matrixDoobPredictable_def, Finset.sum_apply]]
  exact Finset.stronglyMeasurable_sum _ fun k hk ↦
    stronglyMeasurable_condExp.mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Strong adaptedness of `matrixDoobPredictable Y ℱ μ` with respect to `ℱ`. -/
theorem stronglyAdapted_matrixDoobPredictable (Y : ℕ → Ω → Matrix d d ℝ)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : StronglyAdapted ℱ (matrixDoobPredictable Y ℱ μ)
  | 0 => by rw [show matrixDoobPredictable Y ℱ μ 0 = 0 by ext; simp]; exact stronglyMeasurable_const
  | n + 1 => (stronglyMeasurable_matrixDoobPredictable_succ Y ℱ μ n).mono (ℱ.mono (Nat.le_succ n))

/-- Integrability of `matrixDoobPredictable Y ℱ μ n`. -/
theorem integrable_matrixDoobPredictable (Y : ℕ → Ω → Matrix d d ℝ)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (n : ℕ) :
    Integrable (matrixDoobPredictable Y ℱ μ n) μ := by
  rw [show matrixDoobPredictable Y ℱ μ n =
      fun ω ↦ ∑ k ∈ Finset.range n, μ[fun ω' ↦ Y (k + 1) ω' - Y k ω' | ℱ k] ω from rfl]
  exact integrable_finsetSum _ fun k _ ↦
    integrable_condExp (μ := μ) (m := ℱ k) (f := fun ω' ↦ Y (k + 1) ω' - Y k ω')

/-- Almost-sure symmetry of `matrixDoobPredictable Y ℱ μ n` when `Y` is symmetric. -/
theorem ae_isSymm_matrixDoobPredictable
    {Y : ℕ → Ω → Matrix d d ℝ} (hY_int : ∀ n, Integrable (Y n) μ)
    (hY_symm : ∀ n, ∀ᵐ ω ∂μ, (Y n ω).IsSymm) (n : ℕ) :
    ∀ᵐ ω ∂μ, (matrixDoobPredictable Y ℱ μ n ω).IsSymm := by
  induction n with
  | zero => exact ae_of_all _ fun ω ↦ by simp [Matrix.IsSymm]
  | succ k ih =>
      have hinc : ∀ᵐ ω ∂μ, (μ[fun ω' ↦ Y (k + 1) ω' - Y k ω' | ℱ k] ω).IsSymm :=
        condExp_isSymm ((hY_int (k + 1)).sub (hY_int k))
          (by filter_upwards [hY_symm (k + 1), hY_symm k] with ω h1 h2; exact h1.sub h2)
      filter_upwards [ih, hinc] with ω h1 h2
      rw [matrixDoobPredictable_succ]; exact h1.add h2

/-- Löwner monotonicity of `matrixDoobPredictable Y ℱ μ` for any matrix-valued submartingale `Y`:
`A n ≤ A (n + 1)` almost everywhere. -/
theorem ae_mono_matrixDoobPredictable [SigmaFiniteFiltration μ ℱ]
    {Y : ℕ → Ω → Matrix d d ℝ} (hY : Submartingale Y ℱ μ) (n : ℕ) :
    ∀ᵐ ω ∂μ, matrixDoobPredictable Y ℱ μ n ω ≤ matrixDoobPredictable Y ℱ μ (n + 1) ω := by
  have hsub := condExp_sub (hY.integrable (n + 1)) (hY.integrable n) (ℱ n)
  have hself := condExp_of_stronglyMeasurable (ℱ.le n) (hY.stronglyAdapted n) (hY.integrable n)
  filter_upwards [hsub, hself.eventuallyEq, hY.ae_le_condExp (Nat.le_succ n)]
    with ω hsubω hselfω hleω
  rw [matrixDoobPredictable_succ, Matrix.le_iff, add_sub_cancel_left]
  change (μ[Y (n + 1) - Y n | ℱ n] ω).PosSemidef
  rw [hsubω, Pi.sub_apply, hselfω]
  exact Matrix.le_iff.mp hleω

/-- The martingale component `matrixDoobMartingale Y ℱ μ` of a matrix-valued submartingale `Y` is
a matrix-valued martingale with respect to `(ℱ, μ)`. -/
theorem martingale_matrixDoobMartingale [SigmaFiniteFiltration μ ℱ]
    {Y : ℕ → Ω → Matrix d d ℝ} (hY : Submartingale Y ℱ μ) :
    Martingale (matrixDoobMartingale Y ℱ μ) ℱ μ := by
  have hadp : StronglyAdapted ℱ (matrixDoobMartingale Y ℱ μ) := fun n ↦
    (hY.stronglyAdapted n).sub (stronglyAdapted_matrixDoobPredictable Y ℱ μ n)
  have hint : ∀ n, Integrable (matrixDoobMartingale Y ℱ μ n) μ := fun n ↦
    (hY.integrable n).sub (integrable_matrixDoobPredictable Y ℱ μ n)
  have hstep : ∀ k, μ[matrixDoobMartingale Y ℱ μ (k + 1) | ℱ k] =ᵐ[μ]
      matrixDoobMartingale Y ℱ μ k := fun k ↦ by
    have hA_int := integrable_matrixDoobPredictable Y ℱ μ (k + 1)
    have hsub := condExp_sub (hY.integrable (k + 1)) hA_int (ℱ k)
    have hA_ce := condExp_of_stronglyMeasurable (ℱ.le k)
      (stronglyMeasurable_matrixDoobPredictable_succ Y ℱ μ k) hA_int
    have hinc := condExp_sub (hY.integrable (k + 1)) (hY.integrable k) (ℱ k)
    have hYk := condExp_of_stronglyMeasurable (ℱ.le k) (hY.stronglyAdapted k) (hY.integrable k)
    have hdiff_eq : (fun ω' ↦ Y (k + 1) ω' - Y k ω') = Y (k + 1) - Y k := rfl
    filter_upwards [hsub, hA_ce.eventuallyEq, hinc, hYk.eventuallyEq] with ω h1 h2 h3 h4
    change μ[Y (k + 1) - matrixDoobPredictable Y ℱ μ (k + 1) | ℱ k] ω =
      Y k ω - matrixDoobPredictable Y ℱ μ k ω
    rw [h1, Pi.sub_apply, h2, matrixDoobPredictable_succ, hdiff_eq, h3, Pi.sub_apply, h4]; abel
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction k with
  | zero =>
      simpa only [Nat.add_zero] using
        (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)).eventuallyEq
  | succ m ih =>
      have htower : μ[matrixDoobMartingale Y ℱ μ (s + (m + 1)) | ℱ s] =ᵐ[μ]
          μ[μ[matrixDoobMartingale Y ℱ μ (s + m + 1) | ℱ (s + m)] | ℱ s] := by
        rw [Nat.add_assoc]
        exact (condExp_condExp_of_le (ℱ.mono (Nat.le_add_right s m)) (ℱ.le (s + m))).symm
      exact htower.trans ((condExp_congr_ae (hstep (s + m))).trans (ih (Nat.le_add_right s m)))

/-- Almost-sure symmetry of `matrixDoobMartingale Y ℱ μ n` when `Y` is symmetric. -/
theorem ae_isSymm_matrixDoobMartingale
    {Y : ℕ → Ω → Matrix d d ℝ} (hY_int : ∀ n, Integrable (Y n) μ)
    (hY_symm : ∀ n, ∀ᵐ ω ∂μ, (Y n ω).IsSymm) (n : ℕ) :
    ∀ᵐ ω ∂μ, (matrixDoobMartingale Y ℱ μ n ω).IsSymm := by
  filter_upwards [hY_symm n, ae_isSymm_matrixDoobPredictable (ℱ := ℱ) hY_int hY_symm n]
    with ω h1 h2
  rw [matrixDoobMartingale_def]; exact h1.sub h2

/-- Uniqueness of the discrete-time matrix Doob decomposition (without requiring symmetry or
submartingale monotonicity): any two predictable-plus-martingale decompositions of the same
process with a.s. equal initial predictable values agree almost surely at every time. -/
theorem matrixDoob_unique [SigmaFiniteFiltration μ ℱ]
    {A B M N : ℕ → Ω → Matrix d d ℝ}
    (hA0 : A 0 =ᵐ[μ] B 0)
    (hA_pred : ∀ n, StronglyMeasurable[ℱ n] (A (n + 1)))
    (hB_pred : ∀ n, StronglyMeasurable[ℱ n] (B (n + 1)))
    (hA_int : ∀ n, Integrable (A n) μ)
    (hB_int : ∀ n, Integrable (B n) μ)
    (hM : Martingale M ℱ μ) (hN : Martingale N ℱ μ)
    (heq : ∀ n, ∀ᵐ ω ∂μ, A n ω + M n ω = B n ω + N n ω) (n : ℕ) :
    A n =ᵐ[μ] B n ∧ M n =ᵐ[μ] N n := by
  induction n with
  | zero =>
      refine ⟨hA0, ?_⟩
      filter_upwards [hA0, heq 0] with ω h0 hsum
      calc M 0 ω = (A 0 ω + M 0 ω) - A 0 ω := (add_sub_cancel_left _ _).symm
        _ = (B 0 ω + N 0 ω) - B 0 ω := by rw [hsum, h0]
        _ = N 0 ω := add_sub_cancel_left _ _
  | succ k ih =>
      obtain ⟨hAk, hMk⟩ := ih
      have hce_self := condExp_of_stronglyMeasurable (ℱ.le k) ((hA_pred k).sub (hB_pred k))
        ((hA_int (k + 1)).sub (hB_int (k + 1)))
      have hdiff_ae : A (k + 1) - B (k + 1) =ᵐ[μ] N (k + 1) - M (k + 1) := by
        filter_upwards [heq (k + 1)] with ω hω
        simp only [Pi.sub_apply]
        calc A (k + 1) ω - B (k + 1) ω
            = (A (k + 1) ω + M (k + 1) ω) - M (k + 1) ω - B (k + 1) ω := by abel
          _ = N (k + 1) ω - M (k + 1) ω := by rw [hω]; abel
      have hAk1 : A (k + 1) =ᵐ[μ] B (k + 1) := by
        filter_upwards [hce_self.eventuallyEq, condExp_congr_ae hdiff_ae,
          condExp_sub (hN.integrable (k + 1)) (hM.integrable (k + 1)) (ℱ k),
          hN.condExp_ae_eq (Nat.le_succ k), hM.condExp_ae_eq (Nat.le_succ k), hAk, hMk]
          with ω h1 h2 h3 hNce hMce hAkω hMkω
        simp only [Pi.sub_apply] at h1 h2 h3
        exact sub_eq_zero.mp (by rw [← h1, h2, h3, hNce, hMce, ← hMkω, sub_self])
      refine ⟨hAk1, ?_⟩
      filter_upwards [hAk1, heq (k + 1)] with ω hAω hsum
      calc M (k + 1) ω = (A (k + 1) ω + M (k + 1) ω) - A (k + 1) ω := (add_sub_cancel_left _ _).symm
        _ = N (k + 1) ω := by rw [hsum, hAω, add_sub_cancel_left]

end MatrixMartingale

/-! ### 4. Local Convergence and `o(√n log n)` Growth of Martingales -/

section SublinearGrowth

private noncomputable def sqrtLogScale (n : ℕ) : ℝ :=
  if n < 3 then ((n : ℝ) + 1) / 2 else Real.sqrt (n : ℝ) * Real.log (n : ℝ)

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have h1 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  exact h1.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private lemma sqrtLogScale_pos (n : ℕ) : 0 < sqrtLogScale n := by
  dsimp only [sqrtLogScale]; split_ifs with hn
  · positivity
  · have hn3 : 3 ≤ n := le_of_not_gt hn
    exact mul_pos (Real.sqrt_pos.mpr (by positivity))
      (zero_lt_one.trans_le (one_le_log_of_three_le hn3))

private lemma sqrtLogScale_mono : Monotone sqrtLogScale := by
  intro m n hmn
  dsimp only [sqrtLogScale]; split_ifs with hm hn hn
  · have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith
  · have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hm
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_not_gt hn
    have hsqrt : (3 / 2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
    calc ((m : ℝ) + 1) / 2 ≤ (3 / 2) * 1 := by linarith
      _ ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul hsqrt (one_le_log_of_three_le (le_of_not_gt hn)) zero_le_one (Real.sqrt_nonneg _)
  · omega
  · have hm3 : 3 ≤ m := le_of_not_gt hm
    have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact mul_le_mul (Real.sqrt_le_sqrt hcast) (Real.log_le_log (by positivity) hcast)
      (zero_le_one.trans (one_le_log_of_three_le hm3)) (Real.sqrt_nonneg _)

private lemma tendsto_sqrtLogScale_atTop : Tendsto sqrtLogScale atTop atTop := by
  refine tendsto_atTop_mono' atTop (Filter.eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  dsimp only [sqrtLogScale]; simp only [not_lt.mpr hn, ↓reduceIte]
  calc Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) * 1 := (mul_one _).symm
    _ ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left (one_le_log_of_three_le hn) (Real.sqrt_nonneg _)

private lemma summable_one_div_sqrtLogScale_sq :
    Summable (fun k : ℕ ↦ 1 / (sqrtLogScale k) ^ 2) := by
  let f : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)
  have hf_nn : 0 ≤ᶠ[atTop] f :=
    Filter.eventually_ge_atTop 3 |>.mono fun k _ ↦ by dsimp only [f]; positivity
  have hf_anti : ∀ᶠ k in atTop, f (k + 1) ≤ f k := by
    refine Filter.eventually_ge_atTop 3 |>.mono fun k hk ↦ ?_
    dsimp only [f]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    have hlog_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans_le (one_le_log_of_three_le hk)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (Nat.cast_le.mpr (Nat.le_succ k))
        (pow_le_pow_left₀ hlog_pos.le
          (Real.log_le_log hk_pos (Nat.cast_le.mpr (Nat.le_succ k))) 2)
        (sq_nonneg _) (by positivity))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcond : Summable (fun j : ℕ ↦ (2 : ℝ) ^ j * f (2 ^ j)) := by
    refine ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left
      (1 / (Real.log 2) ^ 2)).congr fun j ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp [f]
    · have hj_real : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
      have hpow_ne : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
      dsimp only [f]; rw [Nat.cast_pow, Nat.cast_two, Real.log_pow]
      field_simp [hj_real, hlog2_pos.ne', hpow_ne]
  have hf_sum := (summable_condensed_iff_of_eventually_nonneg hf_nn hf_anti).mp hcond
  rw [← summable_nat_add_iff 3] at hf_sum ⊢
  refine hf_sum.congr fun k ↦ ?_
  dsimp only [f, sqrtLogScale]
  simp only [show ¬ (k + 3 < 3) by omega, ↓reduceIte, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma isMartingaleDifference_diff {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) :
    IsMartingaleDifference (fun k ω ↦ M (k + 1) ω - M k ω) ℱ μ := by
  refine isMartingaleDifference_iff.mpr ⟨fun k ↦ (hM.stronglyMeasurable (k + 1)).sub
      ((hM.stronglyMeasurable k).mono (ℱ.mono (Nat.le_succ k))),
    fun k ↦ (hM.integrable (k + 1)).sub (hM.integrable k), fun k ↦ ?_⟩
  have hsub := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)
  have hself := condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k) (hM.integrable k)
  have hsub_eq : (fun ω ↦ M (k + 1) ω - M k ω) = M (k + 1) - M k := rfl
  filter_upwards [hsub, hM.condExp_ae_eq (Nat.le_succ k), hself.eventuallyEq] with ω h1 h2 h3
  rw [hsub_eq, h1, Pi.sub_apply, h2, h3, sub_self, Pi.zero_apply]

/-- **Local convergence theorem under predictable scaling** (Hilbert-space form): for an $L^2$
martingale `M` in a complete real inner product space `E` and a predictable sequence `U` with
`0 < U_1 ≤ U_2 ≤ ⋯` diverging to `+∞`, `U_n⁻¹ • M_n → 0` almost everywhere on the event
`∑_{k=0}^∞ E[‖M_{k+1} - M_k‖^2 | ℱ_k] / U_{k+1}^2 < ∞`. -/
theorem Martingale.ae_tendsto_inv_smul_zero_of_summable_condExp_sq
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM_L2 : ∀ n, MemLp (M n) 2 μ)
    {U : ℕ → Ω → ℝ} (hU_meas : ∀ k, StronglyMeasurable[ℱ k] (U (k + 1)))
    (hU_pos : ∀ k ω, 0 < U (k + 1) ω)
    (hU_mono : ∀ ω, Monotone (fun k ↦ U (k + 1) ω))
    (hU_top : ∀ ω, Tendsto (fun k ↦ U (k + 1) ω) atTop atTop) :
    ∀ᵐ ω ∂μ,
      Summable (fun k ↦
        μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω / (U (k + 1) ω) ^ 2) →
      Tendsto (fun n ↦ (U (n + 1) ω)⁻¹ • M (n + 1) ω) atTop (𝓝 0) := by
  let d : ℕ → Ω → E := fun k ω ↦ M (k + 1) ω - M k ω
  have hd : IsMartingaleDifference d ℱ μ := isMartingaleDifference_diff hM
  have hd_L2 : ∀ k, MemLp (d k) 2 μ := fun k ↦ (hM_L2 (k + 1)).sub (hM_L2 k)
  let w : ℕ → Ω → ℝ := fun k ω ↦ (U (k + 1) ω)⁻¹
  have hw : StronglyAdapted ℱ w := fun k ↦ (hU_meas k).measurable.inv.stronglyMeasurable
  filter_upwards [hd.ae_exists_tendsto_weightedNoiseSum_on_event hd_L2 hw] with ω hω hsum_ω
  obtain ⟨s, hs⟩ := hω (hsum_ω.congr fun k ↦ by
    dsimp only [w, d]; rw [div_eq_mul_inv, inv_pow, mul_comm])
  have hterm_zero : Tendsto (fun n ↦ (U (n + 1) ω)⁻¹ • d n ω) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n ↦ weightedNoiseSum w d (n + 1) ω - weightedNoiseSum w d n ω)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using (hs.comp (tendsto_add_atTop_nat 1)).sub hs
    exact hdiff.congr fun n ↦ by rw [weightedNoiseSum_succ, add_sub_cancel_left]
  have hkron := Filter.tendsto_inv_smul_sum_kronecker
    (a := fun k ↦ (U (k + 1) ω)⁻¹ • d k ω) (b := fun k ↦ U (k + 1) ω)
    (fun k ↦ hU_pos k ω) (hU_mono ω) (hU_top ω)
    (by simpa only [weightedNoiseSum_def, w] using hs)
  have hkron' : Tendsto (fun n ↦ (U (n + 1) ω)⁻¹ • (M n ω - M 0 ω)) atTop (𝓝 0) := by
    refine hkron.congr fun n ↦ ?_
    congr 1
    have hsum_d : ∑ k ∈ Finset.range n, U (k + 1) ω • ((U (k + 1) ω)⁻¹ • d k ω) =
        ∑ k ∈ Finset.range n, (M (k + 1) ω - M k ω) :=
      Finset.sum_congr rfl fun k _ ↦ smul_inv_smul₀ (hU_pos k ω).ne' (d k ω)
    rw [hsum_d, Finset.sum_range_sub (fun k ↦ M k ω)]
  have h0_zero : Tendsto (fun n ↦ (U (n + 1) ω)⁻¹ • M 0 ω) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_smul] using
      (tendsto_inv_atTop_zero.comp (hU_top ω)).smul_const (M 0 ω)
  have hcomb := (hkron'.add hterm_zero).add h0_zero
  rw [zero_add, zero_add] at hcomb
  refine hcomb.congr fun n ↦ ?_
  dsimp only [d]; rw [← smul_add, ← smul_add]; congr 1; abel

private theorem ae_tendsto_inv_smul_sqrt_mul_log_zero_hilbert
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ)
    (h_sq_int : ∀ k, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) μ)
    (h_cond_bdd : ∃ C : ℝ, ∀ k, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) * Real.log (n : ℝ))⁻¹ • M n ω)
      atTop (𝓝 0) := by
  let d : ℕ → Ω → E := fun k ω ↦ M (k + 1) ω - M k ω
  have hd : IsMartingaleDifference d ℱ μ := isMartingaleDifference_diff hM
  have hd_L2 : ∀ k, MemLp (d k) 2 μ := fun k ↦
    (memLp_two_iff_integrable_sq_norm
      ((hd.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable).mpr (h_sq_int k)
  obtain ⟨C, hC⟩ := h_cond_bdd
  have hnn : ∀ k, 0 ≤ᵐ[μ] μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] := fun k ↦
    condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
  filter_upwards [hd.ae_tendsto_inv_smul_martingaleSum_zero_on_event hd_L2
    sqrtLogScale_pos sqrtLogScale_mono tendsto_sqrtLogScale_atTop,
    (ae_all_iff).mpr hC, (ae_all_iff).mpr hnn] with ω hkr hCω hnnω
  have hsum : Summable (fun k ↦ (1 / sqrtLogScale k ^ 2) * μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] ω) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hnnω k)) (fun k ↦ ?_)
      (summable_one_div_sqrtLogScale_sq.mul_left (max C 0))
    rw [mul_comm (max C 0)]
    exact mul_le_mul_of_nonneg_left ((hCω k).trans (le_max_left C 0)) (by positivity)
  have hlim_sub : Tendsto (fun n : ℕ ↦ (sqrtLogScale n)⁻¹ • (M n ω - M 0 ω)) atTop (𝓝 0) := by
    refine (hkr hsum).congr fun n ↦ ?_
    rw [martingaleSum_def]; congr 1; exact Finset.sum_range_sub (fun k ↦ M k ω) n
  have hlim_0 : Tendsto (fun n : ℕ ↦ (sqrtLogScale n)⁻¹ • M 0 ω) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_smul] using
      (tendsto_inv_atTop_zero.comp tendsto_sqrtLogScale_atTop).smul_const (M 0 ω)
  have hlim_all : Tendsto (fun n : ℕ ↦ (sqrtLogScale n)⁻¹ • M n ω) atTop (𝓝 0) := by
    simpa only [zero_add, ← smul_add, sub_add_cancel] using hlim_sub.add hlim_0
  refine hlim_all.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  dsimp only [sqrtLogScale]; simp only [not_lt.mpr hn, ↓reduceIte]

/-- **Sublinear `o(√n log n)` growth of real martingales**: if `m` is a real-valued martingale
with square-integrable increments and uniformly a.s. bounded conditional increment variance
`μ[(m_{k+1} - m_k)^2 | ℱ_k] ≤ C`, then `m_n / (√n log n) → 0` almost everywhere. -/
theorem Martingale.ae_tendsto_div_sqrt_mul_log_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : ℕ → Ω → ℝ} (hm : Martingale m ℱ μ)
    (h_sq_int : ∀ k, Integrable (fun ω ↦ (m (k + 1) ω - m k ω) ^ 2) μ)
    (h_cond_bdd : ∃ C : ℝ, ∀ k, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ (m (k + 1) ω' - m k ω') ^ 2 | ℱ k] ω ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ m n ω / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_inv_smul_sqrt_mul_log_zero_hilbert hm
    (fun k ↦ by simpa only [Real.norm_eq_abs, sq_abs] using h_sq_int k)
    (h_cond_bdd.imp fun C hC k ↦ by simpa only [Real.norm_eq_abs, sq_abs] using hC k)]
    with ω hω
  exact hω.congr fun n ↦ by rw [smul_eq_mul, inv_mul_eq_div]

section MatrixSublinear

open scoped Matrix.Norms.Frobenius

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_matrix_zero_of_entrywise {d : Type*} [Fintype d]
    {A : ℕ → Matrix d d ℝ} (h : ∀ i j : d, Tendsto (fun n ↦ A n i j) atTop (𝓝 0)) :
    Tendsto A atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖A n‖ ^ 2) atTop (𝓝 0) := by
    rw [show (fun n ↦ ‖A n‖ ^ 2) = fun n ↦ ∑ i : d, ∑ j : d, (A n i j) ^ 2 by
      ext n; rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]]
    exact tendsto_finset_sum_zero Finset.univ fun i _ ↦
      tendsto_finset_sum_zero Finset.univ fun j _ ↦ by simpa using (h i j).pow 2
  simpa only [Real.sqrt_zero] using
    ((Real.continuous_sqrt.tendsto 0).comp hsq).congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

private lemma norm_entry_sq_le_frobenius_sq {d : Type*} [Fintype d] (A : Matrix d d ℝ) (i j : d) :
    ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_apply_le_frobenius_norm A i j) 2

private lemma integrable_sq_norm_sub_of_memLp {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) (k : ℕ) :
    Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm
    (((hM.stronglyMeasurable (k + 1)).sub
      ((hM.stronglyMeasurable k).mono (ℱ.mono (Nat.le_succ k)))).mono
      (ℱ.le (k + 1))).aestronglyMeasurable).mp ((hL2 (k + 1)).sub (hL2 k))

/-- **Sublinear `o(√n log n)` growth of matrix-valued martingales**: if `M` is a matrix-valued
martingale with Frobenius-square-integrable increments and uniformly a.s. bounded conditional
Frobenius variance `μ[‖M_{k+1} - M_k‖_F^2 | ℱ_k] ≤ C`, then `(√n log n)⁻¹ • M_n → 0`
almost everywhere. -/
theorem Martingale.ae_tendsto_inv_smul_sqrt_mul_log_zero
    {Ω d : Type*} {mΩ : MeasurableSpace Ω} [Fintype d]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ → Ω → Matrix d d ℝ} (hM : Martingale M ℱ μ)
    (h_sq_int : ∀ k, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) μ)
    (h_cond_bdd : ∃ C : ℝ, ∀ k, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) * Real.log (n : ℝ))⁻¹ • M n ω)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := h_cond_bdd
  have hentry : ∀ i j : d, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ M n ω i j / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 0) := by
    intro i j
    have hm_ij := hM.matrix_entry i j
    have hle_sq : ∀ k ω, (M (k + 1) ω i j - M k ω i j) ^ 2 ≤ ‖M (k + 1) ω - M k ω‖ ^ 2 :=
      fun k ω ↦ by
        simpa only [Real.norm_eq_abs, sq_abs, Matrix.sub_apply] using
          norm_entry_sq_le_frobenius_sq (M (k + 1) ω - M k ω) i j
    have h_sq_ij : ∀ k, Integrable (fun ω ↦ (M (k + 1) ω i j - M k ω i j) ^ 2) μ := fun k ↦ by
      have hmeas : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ (M (k + 1) ω i j - M k ω i j) ^ 2) :=
        ((hm_ij.stronglyMeasurable (k + 1)).sub
          ((hm_ij.stronglyMeasurable k).mono (ℱ.mono (Nat.le_succ k)))).pow 2
      refine (h_sq_int k).mono' (hmeas.mono (ℱ.le (k + 1))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle_sq k ω
    have h_cond_ij : ∃ C' : ℝ, ∀ k, ∀ᵐ ω ∂μ,
        μ[fun ω' ↦ (M (k + 1) ω' i j - M k ω' i j) ^ 2 | ℱ k] ω ≤ C' :=
      ⟨C, fun k ↦ by
        filter_upwards [condExp_mono (h_sq_ij k) (h_sq_int k) (ae_of_all _ (hle_sq k)) (m := ℱ k),
          hC k] with ω h1 h2
        exact h1.trans h2⟩
    exact hm_ij.ae_tendsto_div_sqrt_mul_log_zero h_sq_ij h_cond_ij
  filter_upwards [(ae_all_iff).mpr fun i ↦ (ae_all_iff).mpr fun j ↦ hentry i j] with ω hω
  exact tendsto_matrix_zero_of_entrywise fun i j ↦
    (hω i j).congr fun n ↦ by rw [Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div]

/-- **Local convergence theorem under predictable scaling** (matrix form): for a Frobenius-$L^2$
matrix-valued martingale `M` and a predictable sequence `U` with `0 < U_1 ≤ U_2 ≤ ⋯` diverging
to `+∞`, `U_n⁻¹ • M_n → 0` almost everywhere on the event
`∑_{k=0}^∞ E[‖M_{k+1} - M_k‖_F^2 | ℱ_k] / U_{k+1}^2 < ∞`. -/
theorem Martingale.ae_tendsto_inv_smul_matrix_zero_of_summable_condExp_sq
    {Ω d : Type*} {mΩ : MeasurableSpace Ω} [Fintype d]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ → Ω → Matrix d d ℝ} (hM : Martingale M ℱ μ) (hM_L2 : ∀ n, MemLp (M n) 2 μ)
    {U : ℕ → Ω → ℝ} (hU_meas : ∀ k, StronglyMeasurable[ℱ k] (U (k + 1)))
    (hU_pos : ∀ k ω, 0 < U (k + 1) ω)
    (hU_mono : ∀ ω, Monotone (fun k ↦ U (k + 1) ω))
    (hU_top : ∀ ω, Tendsto (fun k ↦ U (k + 1) ω) atTop atTop) :
    ∀ᵐ ω ∂μ,
      Summable (fun k ↦
        μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω / (U (k + 1) ω) ^ 2) →
      Tendsto (fun n ↦ (U (n + 1) ω)⁻¹ • M (n + 1) ω) atTop (𝓝 0) := by
  have hentry : ∀ i j : d, ∀ᵐ ω ∂μ,
      Summable (fun k ↦
        μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω / (U (k + 1) ω) ^ 2) →
      Tendsto (fun n ↦ (U (n + 1) ω)⁻¹ • M (n + 1) ω i j) atTop (𝓝 0) := by
    intro i j
    have hm_ij := hM.matrix_entry i j
    have hm_ij_L2 : ∀ n, MemLp (fun ω ↦ M n ω i j) 2 μ := fun n ↦
      (hM_L2 n).of_le_mul (c := 1) ((hm_ij.stronglyMeasurable n).mono (ℱ.le n)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          simpa only [one_mul] using Matrix.norm_apply_le_frobenius_norm (M n ω) i j)
    have hle_sq : ∀ k ω, ‖M (k + 1) ω i j - M k ω i j‖ ^ 2 ≤ ‖M (k + 1) ω - M k ω‖ ^ 2 :=
      fun k ω ↦ by
        simpa only [Matrix.sub_apply] using norm_entry_sq_le_frobenius_sq (M (k + 1) ω - M k ω) i j
    have hce_le : ∀ k, μ[fun ω' ↦ ‖M (k + 1) ω' i j - M k ω' i j‖ ^ 2 | ℱ k] ≤ᵐ[μ]
        μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] := fun k ↦
      condExp_mono (integrable_sq_norm_sub_of_memLp hm_ij hm_ij_L2 k)
        (integrable_sq_norm_sub_of_memLp hM hM_L2 k) (ae_of_all _ (hle_sq k)) (m := ℱ k)
    have hce_nn : ∀ k, 0 ≤ᵐ[μ] μ[fun ω' ↦ ‖M (k + 1) ω' i j - M k ω' i j‖ ^ 2 | ℱ k] := fun k ↦
      condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    filter_upwards [hm_ij.ae_tendsto_inv_smul_zero_of_summable_condExp_sq
      hm_ij_L2 hU_meas hU_pos hU_mono hU_top,
      (ae_all_iff).mpr hce_le, (ae_all_iff).mpr hce_nn] with ω hω hleω hnnω hsum
    exact hω (Summable.of_nonneg_of_le (fun k ↦ div_nonneg (hnnω k) (sq_nonneg _))
      (fun k ↦ div_le_div_of_nonneg_right (hleω k) (sq_nonneg _)) hsum)
  filter_upwards [(ae_all_iff).mpr fun i ↦ (ae_all_iff).mpr fun j ↦ hentry i j] with ω hω hsum
  exact tendsto_matrix_zero_of_entrywise fun i j ↦ hω i j hsum

end MatrixSublinear

end SublinearGrowth

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open TauCeti.Probability
open scoped Matrix.Norms.Frobenius

private noncomputable def rademacherStepFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace ℝ) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' m n hmn := by
    dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
  le' n := by split_ifs; exacts [bot_le, le_rfl]

private def witnessDiag : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

private noncomputable def witnessMatrixProcess (n : ℕ) (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if n = 0 then 0 else (n : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ω • witnessDiag

private lemma witnessMatrixProcess_isSymm (n : ℕ) (ω : ℝ) :
    (witnessMatrixProcess n ω).IsSymm := by
  dsimp only [witnessMatrixProcess]; split_ifs
  · exact Matrix.isSymm_zero
  · refine (Matrix.isSymm_one.smul (n : ℝ)).add ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessDiag]

private lemma witnessMatrixProcess_stronglyAdapted :
    StronglyAdapted rademacherStepFiltration witnessMatrixProcess
  | 0 => by
      rw [show witnessMatrixProcess 0 = 0 by ext; simp [witnessMatrixProcess]]
      exact stronglyMeasurable_const
  | n + 1 => by
      have hfn : rademacherStepFiltration (n + 1) = (inferInstance : MeasurableSpace ℝ) := rfl
      rw [hfn, show witnessMatrixProcess (n + 1) =
          fun ω : ℝ ↦ ((n + 1 : ℕ) : ℝ) • 1 + ω • witnessDiag by ext; simp [witnessMatrixProcess]]
      exact stronglyMeasurable_const.add (stronglyMeasurable_id.smul_const witnessDiag)

/-- **Non-vacuity witness for matrix Doob decomposition and sublinear growth**: on the Rademacher
probability space, `Y_0 = 0`, `Y_n(ω) = n I_2 + ω diag(1, -1)` (`n ≥ 1`) is a strict matrix-valued
submartingale whose Doob decomposition has predictable compensator `A_n = n I_2` a.s.
(`A_n < A_{n+1}` a.s.), nontrivial martingale part `M_n`, uniformly bounded conditional Frobenius
increment variance `≤ 2`, and `(√n log n)⁻¹ • M_n → 0` almost everywhere. -/
theorem exists_nontrivial_matrixDoob_witness :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ))
      (Y : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      Submartingale Y ℱ rademacherMeasure ∧
      (∀ n ω, (Y n ω).IsSymm) ∧
      (∀ n, ∀ᵐ ω ∂rademacherMeasure, matrixDoobPredictable Y ℱ rademacherMeasure n ω =
        (n : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ n, ∀ᵐ ω ∂rademacherMeasure, matrixDoobPredictable Y ℱ rademacherMeasure n ω <
        matrixDoobPredictable Y ℱ rademacherMeasure (n + 1) ω) ∧
      (∃ ω, matrixDoobMartingale Y ℱ rademacherMeasure 1 ω ≠ 0) ∧
      (∀ k, Integrable (fun ω ↦
        ‖matrixDoobMartingale Y ℱ rademacherMeasure (k + 1) ω -
          matrixDoobMartingale Y ℱ rademacherMeasure k ω‖ ^ 2) rademacherMeasure) ∧
      (∃ C : ℝ, ∀ k, ∀ᵐ ω ∂rademacherMeasure,
        rademacherMeasure[fun ω' ↦
          ‖matrixDoobMartingale Y ℱ rademacherMeasure (k + 1) ω' -
            matrixDoobMartingale Y ℱ rademacherMeasure k ω'‖ ^ 2 | ℱ k] ω ≤ C) ∧
      (∀ᵐ ω ∂rademacherMeasure,
        Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) * Real.log (n : ℝ))⁻¹ •
          matrixDoobMartingale Y ℱ rademacherMeasure n ω) atTop (𝓝 0)) := by
  have hae_pm : ∀ᵐ ω ∂rademacherMeasure, ω = 1 ∨ ω = -1 :=
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have hint_w : ∀ n, Integrable (witnessMatrixProcess n) rademacherMeasure :=
    fun _ ↦ integrable_rademacherMeasure _
  have hinc_ce : ∀ k : ℕ,
      rademacherMeasure[fun ω' ↦ witnessMatrixProcess (k + 1) ω' - witnessMatrixProcess k ω' |
        rademacherStepFiltration k] =ᵐ[rademacherMeasure]
        fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · have hf0 : rademacherStepFiltration 0 = ⊥ := rfl
      rw [hf0, condExp_bot]
      refine ae_of_all _ fun _ ↦ ?_
      rw [show (fun ω' : ℝ ↦ witnessMatrixProcess 1 ω' - witnessMatrixProcess 0 ω') =
          fun ω' : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) + ω' • witnessDiag by
        ext; simp [witnessMatrixProcess], integral_rademacherMeasure]
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessDiag] <;> norm_num
    · have hfk : rademacherStepFiltration k = (inferInstance : MeasurableSpace ℝ) :=
        ite_eq_right fun h0 ↦ (hk h0).elim
      have hdiff : (fun ω' : ℝ ↦ witnessMatrixProcess (k + 1) ω' - witnessMatrixProcess k ω') =
          fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        funext ω'; simp only [witnessMatrixProcess, Nat.succ_ne_zero, ↓reduceIte, hk,
          Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
      rw [hfk, hdiff, condExp_const le_rfl]
  have hsub : Submartingale witnessMatrixProcess rademacherStepFiltration rademacherMeasure := by
    refine ⟨witnessMatrixProcess_stronglyAdapted, fun s t hst ↦ ?_, hint_w⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
    induction k with
    | zero =>
        rw [Nat.add_zero]
        exact ae_of_all _ fun ω ↦ by
          rw [condExp_of_stronglyMeasurable (rademacherStepFiltration.le s)
            (witnessMatrixProcess_stronglyAdapted s) (hint_w s)]
    | succ m ih =>
        have htower : rademacherMeasure[witnessMatrixProcess (s + (m + 1)) |
              rademacherStepFiltration s] =ᵐ[rademacherMeasure]
            rademacherMeasure[rademacherMeasure[witnessMatrixProcess (s + m + 1) |
              rademacherStepFiltration (s + m)] | rademacherStepFiltration s] := by
          rw [Nat.add_assoc]
          exact (condExp_condExp_of_le (rademacherStepFiltration.mono (Nat.le_add_right s m))
            (rademacherStepFiltration.le (s + m))).symm
        have hstep_le : witnessMatrixProcess (s + m) ≤ᵐ[rademacherMeasure]
            rademacherMeasure[witnessMatrixProcess (s + m + 1) |
              rademacherStepFiltration (s + m)] := by
          have hsub_ce := condExp_sub (hint_w (s + m + 1)) (hint_w (s + m))
            (rademacherStepFiltration (s + m))
          have hself := condExp_of_stronglyMeasurable (rademacherStepFiltration.le (s + m))
            (witnessMatrixProcess_stronglyAdapted (s + m)) (hint_w (s + m))
          have hdiff_fun : (fun ω' ↦ witnessMatrixProcess (s + m + 1) ω' -
              witnessMatrixProcess (s + m) ω') =
              witnessMatrixProcess (s + m + 1) - witnessMatrixProcess (s + m) := rfl
          filter_upwards [hsub_ce, hself.eventuallyEq, hinc_ce (s + m)] with ω h1 h2 h3
          rw [Matrix.le_iff, show rademacherMeasure[witnessMatrixProcess (s + m + 1) |
              rademacherStepFiltration (s + m)] ω - witnessMatrixProcess (s + m) ω =
              (1 : Matrix (Fin 2) (Fin 2) ℝ) by rw [← h3, hdiff_fun, h1, Pi.sub_apply, h2]]
          exact Matrix.PosSemidef.one
        have hmono_ce := condExp_mono (hint_w (s + m))
          (integrable_condExp (m := rademacherStepFiltration (s + m))) hstep_le
          (m := rademacherStepFiltration s)
        filter_upwards [ih (Nat.le_add_right s m), hmono_ce, htower] with ω h1 h2 h3
        exact h1.trans (h2.trans_eq h3.symm)
  have hA_ae : ∀ n, ∀ᵐ ω ∂rademacherMeasure,
      matrixDoobPredictable witnessMatrixProcess rademacherStepFiltration rademacherMeasure n ω =
        (n : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun n ↦ by
    induction n with
    | zero => exact ae_of_all _ fun ω ↦ by simp
    | succ k ih =>
        filter_upwards [ih, hinc_ce k] with ω h1 h2
        rw [matrixDoobPredictable_succ, h1, h2, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  have hA_strict : ∀ n, ∀ᵐ ω ∂rademacherMeasure,
      matrixDoobPredictable witnessMatrixProcess rademacherStepFiltration rademacherMeasure n ω <
        matrixDoobPredictable witnessMatrixProcess rademacherStepFiltration
          rademacherMeasure (n + 1) ω := fun n ↦ by
    filter_upwards [hA_ae n, hA_ae (n + 1)] with ω h1 h2
    rw [h1, h2, lt_iff_le_and_ne]
    refine ⟨?_, fun heq ↦ ?_⟩
    · rw [Matrix.le_iff, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_sub_cancel_left]
      exact Matrix.PosSemidef.one
    · have h00 := congrFun (congrFun heq 0) 0
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Nat.cast_add,
        Nat.cast_one] at h00; linarith
  have hM1_ne : ∃ ω, matrixDoobMartingale witnessMatrixProcess rademacherStepFiltration
      rademacherMeasure 1 ω ≠ 0 := by
    obtain ⟨ω, hAω, hω_pm⟩ := ((hA_ae 1).and hae_pm).exists
    refine ⟨ω, fun hzero ↦ ?_⟩
    rw [matrixDoobMartingale_def, hAω] at hzero
    have h00 := congrFun (congrFun hzero 0) 0
    rcases hω_pm with rfl | rfl <;> simp [witnessMatrixProcess, witnessDiag] at h00
  let M := matrixDoobMartingale witnessMatrixProcess rademacherStepFiltration rademacherMeasure
  have hM_mart : Martingale M rademacherStepFiltration rademacherMeasure :=
    martingale_matrixDoobMartingale hsub
  have hM_diff_ae : ∀ k, ∀ᵐ ω ∂rademacherMeasure,
      M (k + 1) ω - M k ω = if k = 0 then ω • witnessDiag else 0 := fun k ↦ by
    filter_upwards [hA_ae k, hA_ae (k + 1)] with ω hk hk1
    dsimp only [M]; rw [matrixDoobMartingale_def, matrixDoobMartingale_def, hk, hk1]
    rcases eq_or_ne k 0 with rfl | hk_ne
    · simp only [Nat.succ_ne_zero, ↓reduceIte, witnessMatrixProcess, Nat.cast_zero, zero_smul,
        sub_zero, add_sub_cancel_left]
    · simp only [hk_ne, ↓reduceIte, witnessMatrixProcess, Nat.succ_ne_zero, Nat.cast_add,
        Nat.cast_one, add_smul, one_smul]; abel
  have hM_sq_int : ∀ k, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) rademacherMeasure :=
    fun _ ↦ integrable_rademacherMeasure _
  have hM_cond_bdd : ∃ C : ℝ, ∀ k, ∀ᵐ ω ∂rademacherMeasure,
      rademacherMeasure[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 |
        rademacherStepFiltration k] ω ≤ C := by
    refine ⟨2, fun k ↦ ?_⟩
    have hbound_ae : (fun ω' : ℝ ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) ≤ᵐ[rademacherMeasure]
        fun ω' : ℝ ↦ 2 * ω' ^ 2 := by
      filter_upwards [hM_diff_ae k] with ω hω
      rw [hω]; split_ifs
      · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hmat : ‖witnessDiag‖ ^ 2 = 2 := by
          rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
          norm_num [Fin.sum_univ_two, witnessDiag]
        rw [hmat, mul_comm]
      · rw [norm_zero, zero_pow two_ne_zero]; positivity
    have hce_mono := condExp_mono (hM_sq_int k) (integrable_rademacherMeasure _) hbound_ae
      (m := rademacherStepFiltration k)
    rcases eq_or_ne k 0 with rfl | hk_ne
    · have hf0 : rademacherStepFiltration 0 = ⊥ := rfl
      rw [hf0]
      filter_upwards [hce_mono] with ω h1
      rw [Nat.zero_add]
      exact h1.trans_eq ((congrFun (condExp_bot (f := fun ω' : ℝ ↦ 2 * ω' ^ 2)) ω).trans
        (by rw [integral_rademacherMeasure]; norm_num))
    · have hfk : rademacherStepFiltration k = (inferInstance : MeasurableSpace ℝ) :=
        ite_eq_right fun h0 ↦ (hk_ne h0).elim
      have hce_top : rademacherMeasure[fun ω' : ℝ ↦ 2 * ω' ^ 2 | rademacherStepFiltration k] =
          fun ω' : ℝ ↦ 2 * ω' ^ 2 := by
        rw [hfk]
        exact condExp_of_stronglyMeasurable le_rfl (by fun_prop) (integrable_rademacherMeasure _)
      filter_upwards [hce_mono, hae_pm] with ω h1 hω_pm
      rw [hce_top] at h1
      rcases hω_pm with rfl | rfl <;> linarith
  exact ⟨rademacherStepFiltration, witnessMatrixProcess, hsub, witnessMatrixProcess_isSymm,
    hA_ae, hA_strict, hM1_ne, hM_sq_int, hM_cond_bdd,
    hM_mart.ae_tendsto_inv_smul_sqrt_mul_log_zero hM_sq_int hM_cond_bdd⟩

/-- **Sharpness witness for matrix Doob monotonicity**: without the submartingale hypothesis
`Y_n ≤ E[Y_{n+1} | ℱ_n]`, `matrixDoobPredictable` need not be Löwner nondecreasing (`Y_n = -n I_2`
has `A_0 = 0` and `A_1 = -I_2 < 0`). -/
theorem exists_not_submartingale_matrixDoob_not_mono :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ))
      (Y : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      ¬ Submartingale Y ℱ rademacherMeasure ∧
      ¬ (∀ᵐ ω ∂rademacherMeasure,
        matrixDoobPredictable Y ℱ rademacherMeasure 0 ω ≤
          matrixDoobPredictable Y ℱ rademacherMeasure 1 ω) := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Y : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun n _ ↦ -((n : ℝ) • I2)
  have hY1 : Y 1 = fun _ ↦ -I2 := by ext; simp [Y, I2]
  have hA1 : matrixDoobPredictable Y rademacherStepFiltration rademacherMeasure 1 =
      fun _ ↦ -I2 := by
    ext ω i j
    rw [matrixDoobPredictable_succ, matrixDoobPredictable_zero, zero_add,
      show (fun ω' : ℝ ↦ Y 1 ω' - Y 0 ω') = fun _ : ℝ ↦ -I2 by ext; simp [Y, I2],
      condExp_const (rademacherStepFiltration.le 0)]
  refine ⟨rademacherStepFiltration, Y, fun hsub ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨ω, hω⟩ := (hsub.ae_le_condExp (Nat.zero_le 1)).exists
    rw [hY1, condExp_const (rademacherStepFiltration.le 0), Matrix.le_iff] at hω
    have hq := hω.dotProduct_mulVec_nonneg (Pi.single 0 (1 : ℝ))
    simp [Y, I2, dotProduct, Pi.single_apply] at hq; linarith
  · obtain ⟨ω, hω⟩ := hle.exists
    rw [matrixDoobPredictable_zero, hA1, Matrix.le_iff, sub_zero] at hω
    have hq := hω.dotProduct_mulVec_nonneg (Pi.single 0 (1 : ℝ))
    simp [I2, dotProduct, Pi.single_apply] at hq; linarith

end Witnesses

end MeasureTheory
