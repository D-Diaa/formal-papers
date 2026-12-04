module

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Statistics.HighDimensional.PhaseSyncMinimax

import PaperLib.Probability.Concentration.MatrixBernstein.Classic
import PaperLib.Probability.Concentration.MatrixBernstein.RectangularExt
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Bernoulli Mask Matrix Concentration Inequalities

This module proves matrix Bernstein concentration bounds under independent entrywise Bernoulli
sampling (`Optimization.bernoulliMaskMeasure` with sampling probability `q ∈ (0, 1]`), matching
standard matrix completion and low-rank recovery primitives on `Matrix (Fin n₁) (Fin n₂) ℝ`:

1. **Tangent-space projection operator concentration**:
   `PaperLib.Optimization.tangentProjOp_bernoulli_concentration` bounds the Frobenius operator
   deviation of `T_op - q⁻¹ • T_op ∘ R_Ω ∘ T_op` on `Matrix (Fin n₁) (Fin n₂) ℝ` via classic
   Matrix Bernstein (`Matrix.matrix_bernstein_norm`) applied to the rank-one frame
   `T_op (E_{ij}) ⊗ T_op (E_{ij})`.
2. **Entrywise rectangular operator-norm concentration**:
   `PaperLib.Optimization.bernoulli_entrywise_opNorm_concentration` bounds
   `‖Z - q⁻¹ • R_Ω(Z)‖` via `Matrix.matrix_bernstein_rectangular_norm` in terms of the maximum
   row/column Euclidean norms and entrywise `ℓ^∞` bound of `Z`.
3. **Row and column projected Euclidean norm concentration**:
   `PaperLib.Optimization.bernoulli_row_proj_norm_concentration` and its transposed dual
   `PaperLib.Optimization.bernoulli_col_proj_norm_concentration` bound the projected row/column
   norms `‖((Z - q⁻¹ • R_Ω(Z)) * P_V)_a‖₂` and `‖(P_U * (Z - q⁻¹ • R_Ω(Z)))_b‖₂`.
4. **Tangent-projection entrywise concentration**:
   `PaperLib.Optimization.bernoulli_tangent_entry_concentration` bounds
   `|T_op (Z - q⁻¹ • R_Ω(Z)) a b|` via three `1 × 1` scalar Matrix Bernstein bounds and a union
   bound.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.Optimization.tangentProjOp_bernoulli_concentration`
- `PaperLib.Optimization.bernoulli_entrywise_opNorm_concentration`
- `PaperLib.Optimization.bernoulli_row_proj_norm_concentration`
- `PaperLib.Optimization.bernoulli_col_proj_norm_concentration`
- `PaperLib.Optimization.bernoulli_tangent_entry_concentration`

## References

* Joel A. Tropp, *User-friendly tail bounds for sums of random matrices*, Found. Comput. Math.
  12 (2012), no. 4, 389–434, doi:10.1007/s10208-011-9099-z.
* Joel A. Tropp, *An introduction to matrix concentration inequalities*, Found. Trends Mach. Learn.
  8 (2015), no. 1–2, 1–230, doi:10.1561/2200000048.
* Yudong Chen, *Incoherence-optimal matrix completion*, IEEE Trans. Inform. Theory 61 (2015),
  no. 5, 2909–2923, doi:10.1109/TIT.2015.2415195.
-/

public section

noncomputable section

open MeasureTheory Optimization ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

namespace PaperLib.Optimization

section Helpers

private def bernoulliCentered (q : ℝ) (b : Bool) : ℝ :=
  1 - q⁻¹ * if b then 1 else 0

private lemma abs_bernoulliCentered_le_inv {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) (b : Bool) :
    |bernoulliCentered q b| ≤ q⁻¹ := by
  have h1_le : (1 : ℝ) ≤ q⁻¹ := (one_le_inv₀ hq₀).mpr hq₁
  cases b
  · simp [bernoulliCentered, h1_le]
  · simp only [bernoulliCentered, ↓reduceIte, mul_one]
    rw [abs_of_nonpos (sub_nonpos.mpr h1_le), neg_sub]
    linarith

private lemma bernoulliMaskMeasure_coord_indep {n₁ n₂ : ℕ} {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    iIndepFun (fun (ij : Fin n₁ × Fin n₂) (mask : Fin n₁ × Fin n₂ → Bool) ↦ mask ij)
      (bernoulliMaskMeasure n₁ n₂ q hq₀ hq₁) := by
  rw [bernoulliMaskMeasure_def]
  exact iIndepFun_pi (X := fun _ ↦ (id : Bool → Bool)) (fun _ ↦ aemeasurable_id)

private lemma integral_bernoulliMaskMeasure_coord {n₁ n₂ : ℕ} {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (ij : Fin n₁ × Fin n₂) (f : Bool → ℝ) :
    ∫ mask, f (mask ij) ∂(bernoulliMaskMeasure n₁ n₂ q hq₀ hq₁) =
      q * f true + (1 - q) * f false := by
  let pI : unitInterval := ⟨q, ⟨hq₀, hq₁⟩⟩
  have mp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin n₁ × Fin n₂ ↦ ProbabilityTheory.bernoulliMeasure true false pI) ij
  have hmap : ∫ mask, f (Function.eval ij mask) ∂(bernoulliMaskMeasure n₁ n₂ q hq₀ hq₁) =
      ∫ b, f b ∂(ProbabilityTheory.bernoulliMeasure true false pI) := by
    rw [← mp.map_eq, bernoulliMaskMeasure_def]
    exact (MeasureTheory.integral_map (measurable_pi_apply ij).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable).symm
  rw [hmap, ProbabilityTheory.integral_bernoulliMeasure]
  simp [pI, smul_eq_mul]

private lemma integral_bernoulliCentered_eq_zero {n₁ n₂ : ℕ} {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (ij : Fin n₁ × Fin n₂) :
    ∫ mask, bernoulliCentered q (mask ij) ∂(bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁) = 0 := by
  rw [integral_bernoulliMaskMeasure_coord hq₀.le hq₁ ij (bernoulliCentered q)]
  simp only [bernoulliCentered, ↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, sub_zero]
  field_simp [hq₀.ne']
  ring

private lemma integral_bernoulliCentered_sq_eq {n₁ n₂ : ℕ} {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (ij : Fin n₁ × Fin n₂) :
    ∫ mask, bernoulliCentered q (mask ij) ^ 2 ∂(bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁) =
      q⁻¹ - 1 := by
  rw [integral_bernoulliMaskMeasure_coord hq₀.le hq₁ ij (fun b ↦ bernoulliCentered q b ^ 2)]
  simp only [bernoulliCentered, ↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, sub_zero,
    one_pow]
  field_simp [hq₀.ne']
  ring

private lemma integral_bernoulliCentered_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {n₁ n₂ : ℕ} {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (ij : Fin n₁ × Fin n₂) (A : E) :
    ∫ mask, bernoulliCentered q (mask ij) • A ∂(bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁) = 0 := by
  rw [integral_smul_const, integral_bernoulliCentered_eq_zero hq₀ hq₁ ij, zero_smul]

private lemma l2_opNorm_smul_one {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {c : ℝ} (hc : 0 ≤ c) : ‖c • (1 : Matrix d d ℝ)‖ = c := by
  rw [norm_smul, Real.norm_of_nonneg hc, ← Matrix.PosDef.one.posSemidef.lambdaMax_eq_norm,
    Matrix.lambdaMax_one, mul_one]

private lemma l2_opNorm_singleton_fin_one (x : ℝ) :
    ‖Matrix.of (fun _ _ : Fin 1 ↦ x)‖ = |x| := by
  rw [show Matrix.of (fun _ _ : Fin 1 ↦ x) = Matrix.diagonal (fun _ : Fin 1 ↦ x) from by
    ext i j; fin_cases i; fin_cases j; simp]
  rw [Matrix.l2_opNorm_diagonal]
  simp [Pi.norm_def]

private lemma l2_opNorm_rowMatrix_eq_sqrt {n : Type*} [Fintype n] [DecidableEq n] (w : n → ℝ) :
    ‖Matrix.of (fun (_ : Fin 1) (k : n) ↦ w k)‖ = Real.sqrt (∑ k : n, w k ^ 2) := by
  let R : Matrix (Fin 1) n ℝ := Matrix.of (fun _ k ↦ w k)
  have hRRt : R * Rᵀ = Matrix.of (fun _ _ : Fin 1 ↦ ∑ k : n, w k ^ 2) := by
    ext i j
    fin_cases i; fin_cases j
    simp [R, Matrix.mul_apply, sq]
  have hsq : ‖R‖ ^ 2 = ∑ k : n, w k ^ 2 := by
    have hc : ‖Rᴴ * R‖ = ‖R‖ * ‖R‖ := Matrix.l2_opNorm_conjTranspose_mul_self R
    have hct : ‖Rᴴ‖ = ‖R‖ := Matrix.l2_opNorm_conjTranspose R
    have hmul : ‖R * Rᴴ‖ = ‖R‖ ^ 2 := by
      have h1 := Matrix.l2_opNorm_conjTranspose_mul_self Rᴴ
      rw [Matrix.conjTranspose_conjTranspose, hct, ← sq] at h1
      exact h1
    rw [← hmul, Matrix.conjTranspose_eq_transpose_of_trivial, hRRt, l2_opNorm_singleton_fin_one,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [← hsq, Real.sqrt_sq (norm_nonneg R)]

private lemma proj_diag_eq_sum_sq {n : Type*} [Fintype n] (P : Matrix n n ℝ) (hPs : Pᵀ = P)
    (hPi : P * P = P) (j : n) : ∑ k : n, P j k ^ 2 = P j j := by
  calc ∑ k : n, P j k ^ 2
      = ∑ k : n, P j k * P k j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hjk : P k j = P j k := by
            simpa only [Matrix.transpose_apply] using (congrFun (congrFun hPs k) j).symm
          rw [hjk, sq]
    _ = (P * P) j j := by rw [Matrix.mul_apply]
    _ = P j j := by rw [hPi]

private lemma proj_diag_eq_sum_sq_col {n : Type*} [Fintype n] (P : Matrix n n ℝ) (hPs : Pᵀ = P)
    (hPi : P * P = P) (i : n) : ∑ k : n, P k i ^ 2 = P i i := by
  have h1 : ∀ k, P k i = P i k := fun k ↦ by
    simpa only [Matrix.transpose_apply] using (congrFun (congrFun hPs k) i).symm
  simp_rw [h1]
  exact proj_diag_eq_sum_sq P hPs hPi i

private lemma proj_diag_nonneg {n : Type*} [Fintype n] (P : Matrix n n ℝ) (hPs : Pᵀ = P)
    (hPi : P * P = P) (j : n) : 0 ≤ P j j := by
  rw [← proj_diag_eq_sum_sq P hPs hPi j]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma vecMulVec_self_transpose {d : Type*} (v : d → ℝ) :
    (Matrix.vecMulVec v v)ᵀ = Matrix.vecMulVec v v := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

private lemma vecMulVec_mulVec_real {d : Type*} [Fintype d] (u v x : d → ℝ) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma posSemidef_vecMulVec_self {d : Type*} [Finite d] (v : d → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  let : Fintype d := Fintype.ofFinite d
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, vecMulVec_self_transpose]
  · rw [vecMulVec_mulVec_real, dotProduct_smul, smul_eq_mul, star_trivial, dotProduct_comm v x,
    ← sq]
    exact sq_nonneg _

private lemma l2_opNorm_vecMulVec_self_le {d : Type*} [Fintype d] [DecidableEq d] (v : d → ℝ) :
    ‖Matrix.vecMulVec v v‖ ≤ v ⬝ᵥ v := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (norm_nonneg _))).mp ?_
  have hact : ‖(Matrix.vecMulVec v v).toEuclideanLin x‖ ^ 2 =
      (v ⬝ᵥ x.ofLp) ^ 2 * (v ⬝ᵥ v) := by
    change ‖(Matrix.toLpLin 2 2 (Matrix.vecMulVec v v)) x‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Matrix.toLpLin_apply, vecMulVec_mulVec_real,
      Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [← Finset.mul_sum]
    congr 1
    simp [dotProduct, sq]
  have hcs : (v ⬝ᵥ x.ofLp) ^ 2 ≤ (v ⬝ᵥ v) * (x.ofLp ⬝ᵥ x.ofLp) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x.ofLp
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hx : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [dotProduct, sq]
  change ‖(Matrix.vecMulVec v v).toEuclideanLin x‖ ^ 2 ≤ ((v ⬝ᵥ v) * ‖x‖) ^ 2
  rw [hact, mul_pow, hx]
  calc (v ⬝ᵥ x.ofLp) ^ 2 * (v ⬝ᵥ v)
      ≤ ((v ⬝ᵥ v) * (x.ofLp ⬝ᵥ x.ofLp)) * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right hcs hvv
    _ = (v ⬝ᵥ v) ^ 2 * (x.ofLp ⬝ᵥ x.ofLp) := by ring

private lemma vecMulVec_sq_self {d : Type*} [Fintype d] [DecidableEq d] (v : d → ℝ) :
    (Matrix.vecMulVec v v) ^ 2 = (v ⬝ᵥ v) • Matrix.vecMulVec v v := by
  ext i j
  rw [sq, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.vecMulVec_apply, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma matrix_le_diagonal_of_forall {d : Type*} [DecidableEq d]
    {a : d → ℝ} {c : ℝ} (h : ∀ i, a i ≤ c) :
    Matrix.diagonal a ≤ c • (1 : Matrix d d ℝ) := by
  rw [Matrix.le_iff]
  have hdiff : c • (1 : Matrix d d ℝ) - Matrix.diagonal a =
      Matrix.diagonal (fun i ↦ c - a i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff]
  exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (h i)

private lemma matrix_le_of_dotProduct_le {d : Type*} [Fintype d]
    {A B : Matrix d d ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hquad : ∀ x : d → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) : A ≤ B := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hB.sub hA)) fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  exact hquad x

private lemma isSymm_finsetSum_local {d ι : Type*} {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.IsSymm]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tangentOp_idem {n₁ n₂ : ℕ}
    (P_U : Matrix (Fin n₁) (Fin n₁) ℝ) (hPU_idem : P_U * P_U = P_U)
    (P_V : Matrix (Fin n₂) (Fin n₂) ℝ) (hPV_idem : P_V * P_V = P_V)
    (H : Matrix (Fin n₁) (Fin n₂) ℝ) :
    let T_op : Matrix (Fin n₁) (Fin n₂) ℝ → Matrix (Fin n₁) (Fin n₂) ℝ :=
      fun X ↦ P_U * X + X * P_V - P_U * X * P_V
    T_op (T_op H) = T_op H := by
  intro T_op
  have hcomp (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
      X - T_op X = (1 - P_U) * X * (1 - P_V) := by
    simp only [T_op, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    abel
  have hP : (1 - P_U) * (1 - P_U) = 1 - P_U := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPU_idem]
    abel
  have hQ : (1 - P_V) * (1 - P_V) = 1 - P_V := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPV_idem]
    abel
  have hzero : (1 - P_U) * (T_op H) * (1 - P_V) = 0 := by
    have hid : T_op H = H - (1 - P_U) * H * (1 - P_V) := by
      rw [← hcomp H, sub_sub_cancel]
    calc (1 - P_U) * (T_op H) * (1 - P_V)
        = (1 - P_U) * H * (1 - P_V) -
            ((1 - P_U) * (1 - P_U)) * H * ((1 - P_V) * (1 - P_V)) := by
            rw [hid, Matrix.mul_sub (1 - P_U), Matrix.sub_mul _ _ (1 - P_V)]
            simp only [Matrix.mul_assoc]
      _ = (1 - P_U) * H * (1 - P_V) - (1 - P_U) * H * (1 - P_V) := by rw [hP, hQ]
      _ = 0 := sub_self _
  exact (sub_eq_zero.mp ((hcomp (T_op H)).trans hzero)).symm

private lemma trace_transpose_tangentOp_mul {n₁ n₂ : ℕ}
    (P_U : Matrix (Fin n₁) (Fin n₁) ℝ) (hPU_symm : P_Uᵀ = P_U)
    (P_V : Matrix (Fin n₂) (Fin n₂) ℝ) (hPV_symm : P_Vᵀ = P_V)
    (A B : Matrix (Fin n₁) (Fin n₂) ℝ) :
    let T_op : Matrix (Fin n₁) (Fin n₂) ℝ → Matrix (Fin n₁) (Fin n₂) ℝ :=
      fun X ↦ P_U * X + X * P_V - P_U * X * P_V
    ((T_op A)ᵀ * B).trace = (Aᵀ * T_op B).trace := by
  intro T_op
  simp only [T_op, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    hPU_symm, hPV_symm, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.trace_sub, Matrix.trace_add]
  have h1 : (Aᵀ * P_U * B).trace = (Aᵀ * (P_U * B)).trace := by rw [Matrix.mul_assoc]
  have h2 : (P_V * Aᵀ * B).trace = (Aᵀ * (B * P_V)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm P_V (Aᵀ * B), Matrix.mul_assoc]
  have h3 : (P_V * (Aᵀ * P_U) * B).trace = (Aᵀ * (P_U * B * P_V)).trace := by
    rw [Matrix.mul_assoc P_V, Matrix.trace_mul_comm P_V, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1, h2, h3]

private lemma matrixFrobNorm_tangentOp_le {n₁ n₂ : ℕ}
    (P_U : Matrix (Fin n₁) (Fin n₁) ℝ) (hPU_symm : P_Uᵀ = P_U) (hPU_idem : P_U * P_U = P_U)
    (P_V : Matrix (Fin n₂) (Fin n₂) ℝ) (hPV_symm : P_Vᵀ = P_V) (hPV_idem : P_V * P_V = P_V)
    (H : Matrix (Fin n₁) (Fin n₂) ℝ) :
    let T_op : Matrix (Fin n₁) (Fin n₂) ℝ → Matrix (Fin n₁) (Fin n₂) ℝ :=
      fun X ↦ P_U * X + X * P_V - P_U * X * P_V
    Matrix.matrixFrobNorm (T_op H) ≤ Matrix.matrixFrobNorm H := by
  intro T_op
  refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
  have horth : ((H - T_op H)ᵀ * T_op H).trace = 0 := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub,
      trace_transpose_tangentOp_mul P_U hPU_symm P_V hPV_symm H (T_op H),
      tangentOp_idem P_U hPU_idem P_V hPV_idem H, sub_self]
  have horth' : ((T_op H)ᵀ * (H - T_op H)).trace = 0 := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact horth
  have hsplit : H = T_op H + (H - T_op H) := by abel
  have hsq : Matrix.matrixFrobNorm H ^ 2 =
      Matrix.matrixFrobNorm (T_op H) ^ 2 + Matrix.matrixFrobNorm (H - T_op H) ^ 2 := by
    conv_lhs => rw [hsplit]
    simp only [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real,
      Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
      horth, horth', add_zero, zero_add]
  linarith [sq_nonneg (Matrix.matrixFrobNorm (H - T_op H))]

end Helpers

section Concentration

/-- **Bernoulli concentration for the low-rank tangent-space projection operator** (Candes–Recht /
Recht 2011): for symmetric orthogonal projections `P_U` and `P_V` satisfying
`P_U i i + P_V j j ≤ B_op` and sampling rate `q ∈ (0, 1]`, the operator norm of
`T_op - q⁻¹ • T_op ∘ R_Ω ∘ T_op` on Frobenius space deviates above `t ≥ 0` with probability at
most `2 * n₁ * n₂ * exp (-(t ^ 2 / 2) / (B_op / q + (B_op / q) * t / 3))`. -/
theorem tangentProjOp_bernoulli_concentration {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (P_U : Matrix (Fin n₁) (Fin n₁) ℝ) (hPU_symm : P_Uᵀ = P_U) (hPU_idem : P_U * P_U = P_U)
    (P_V : Matrix (Fin n₂) (Fin n₂) ℝ) (hPV_symm : P_Vᵀ = P_V) (hPV_idem : P_V * P_V = P_V)
    {B_op t : ℝ} (hBop_nn : 0 ≤ B_op) (ht : 0 ≤ t)
    (hBop : ∀ (i : Fin n₁) (j : Fin n₂), P_U i i + P_V j j ≤ B_op) :
    let T_op : Matrix (Fin n₁) (Fin n₂) ℝ → Matrix (Fin n₁) (Fin n₂) ℝ :=
      fun H ↦ P_U * H + H * P_V - P_U * H * P_V
    (bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁).real
      {mask | ∃ H : Matrix (Fin n₁) (Fin n₂) ℝ,
        t * Matrix.matrixFrobNorm H <
          Matrix.matrixFrobNorm
            (T_op H - q⁻¹ • T_op (Matrix.of fun i j ↦ if mask (i, j) then T_op H i j else 0))} ≤
      2 * ((n₁ * n₂ : ℕ) : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (B_op / q + (B_op / q) * t / 3)) := by
  intro T_op
  have _ : Nonempty (Fin n₁) := Fin.pos_iff_nonempty.mp hn₁
  have _ : Nonempty (Fin n₂) := Fin.pos_iff_nonempty.mp hn₂
  let μ := bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁
  let vecMat : Matrix (Fin n₁) (Fin n₂) ℝ → (Fin n₁ × Fin n₂ → ℝ) := fun A ij ↦ A ij.1 ij.2
  let matVec : (Fin n₁ × Fin n₂ → ℝ) → Matrix (Fin n₁) (Fin n₂) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ x (i, j)
  let E_basis : Fin n₁ × Fin n₂ → Matrix (Fin n₁) (Fin n₂) ℝ :=
    fun ij ↦ Matrix.single ij.1 ij.2 (1 : ℝ)
  let v : Fin n₁ × Fin n₂ → (Fin n₁ × Fin n₂ → ℝ) := fun ij ↦ vecMat (T_op (E_basis ij))
  let A : Fin n₁ × Fin n₂ → Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
    fun ij ↦ Matrix.vecMulVec (v ij) (v ij)
  let Z : (Fin n₁ × Fin n₂) → (Fin n₁ × Fin n₂ → Bool) →
      Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
    fun ij mask ↦ bernoulliCentered q (mask ij) • A ij
  have hT_lin_add (X Y : Matrix (Fin n₁) (Fin n₂) ℝ) : T_op (X + Y) = T_op X + T_op Y := by
    simp only [T_op, Matrix.mul_add, Matrix.add_mul]
    abel
  have hT_lin_smul (c : ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ) : T_op (c • X) = c • T_op X := by
    simp only [T_op, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
  have hT_sum (c : Fin n₁ × Fin n₂ → ℝ) :
      T_op (∑ ij : Fin n₁ × Fin n₂, c ij • E_basis ij) =
        ∑ ij : Fin n₁ × Fin n₂, c ij • T_op (E_basis ij) := by
    have hadd : ∀ s : Finset (Fin n₁ × Fin n₂),
        T_op (∑ ij ∈ s, c ij • E_basis ij) = ∑ ij ∈ s, c ij • T_op (E_basis ij) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [T_op]
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hT_lin_add, hT_lin_smul, ih]
    exact hadd Finset.univ
  have hmat_expand (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
      X = ∑ ij : Fin n₁ × Fin n₂, X ij.1 ij.2 • E_basis ij := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E_basis, Matrix.single_apply]
    rw [Finset.sum_eq_single (a, b)]
    · simp
    · intro ij _ hij
      have hne : ¬ (ij.1 = a ∧ ij.2 = b) := fun ⟨h1, h2⟩ ↦ hij (Prod.ext h1 h2)
      simp [hne]
    · simp
  have hv_dot (ij : Fin n₁ × Fin n₂) (H : Matrix (Fin n₁) (Fin n₂) ℝ) :
      v ij ⬝ᵥ vecMat H = T_op H ij.1 ij.2 := by
    have htr : v ij ⬝ᵥ vecMat H = ((T_op (E_basis ij))ᵀ * H).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, v, vecMat, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [htr, trace_transpose_tangentOp_mul P_U hPU_symm P_V hPV_symm (E_basis ij) H]
    have hE : ((E_basis ij)ᵀ * T_op H).trace = T_op H ij.1 ij.2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        E_basis, Matrix.single_apply]
      rw [Finset.sum_eq_single ij.2]
      · rw [Finset.sum_eq_single ij.1] <;> simp (config := {contextual := true}) [eq_comm]
      · intro b _ hb
        exact Finset.sum_eq_zero fun a _ ↦ by simp [hb.symm]
      · simp
    exact hE
  have hA_mulVec (H : Matrix (Fin n₁) (Fin n₂) ℝ) :
      (∑ ij : Fin n₁ × Fin n₂, A ij) *ᵥ vecMat H = vecMat (T_op H) := by
    ext p
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    simp only [A, vecMulVec_mulVec_real, Pi.smul_apply, smul_eq_mul, hv_dot]
    have hexp := congrArg T_op (hmat_expand (T_op H))
    rw [show T_op (T_op H) = T_op H from tangentOp_idem P_U hPU_idem P_V hPV_idem H,
      hT_sum] at hexp
    have hp := congrFun (congrFun hexp p.1) p.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hp
    change ∑ x, T_op H x.1 x.2 * T_op (E_basis x) p.1 p.2 = T_op H p.1 p.2
    exact hp.symm
  have hZ_mulVec (mask : Fin n₁ × Fin n₂ → Bool) (H : Matrix (Fin n₁) (Fin n₂) ℝ) :
      (∑ ij : Fin n₁ × Fin n₂, Z ij mask) *ᵥ vecMat H =
        vecMat (T_op H -
          q⁻¹ • T_op (Matrix.of fun i j ↦ if mask (i, j) then T_op H i j else 0)) := by
    ext p
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    let M_mask := Matrix.of fun i j ↦ if mask (i, j) then T_op H i j else 0
    have hM_exp := congrArg T_op (hmat_expand M_mask)
    rw [hT_sum] at hM_exp
    have hp := congrFun (congrFun hM_exp p.1) p.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, M_mask, Matrix.of_apply] at hp
    have hA_p := congrFun (hA_mulVec H) p
    rw [Matrix.sum_mulVec, Finset.sum_apply] at hA_p
    simp only [Z, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, bernoulliCentered,
      sub_mul, one_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
      vecMat, Matrix.sub_apply, Matrix.smul_apply]
    rw [hA_p, hp]
    congr 2
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [A, vecMulVec_mulVec_real, Pi.smul_apply, smul_eq_mul, hv_dot, v, vecMat]
    split_ifs
    · simp
    · simp
  have hfrob_eq_norm (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
      Matrix.matrixFrobNorm X = ‖WithLp.toLp 2 (vecMat X)‖ := by
    rw [Matrix.matrixFrobNorm_def, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_prod_type]
  have hsingle_diag (ij : Fin n₁ × Fin n₂) :
      T_op (E_basis ij) ij.1 ij.2 =
        P_U ij.1 ij.1 + P_V ij.2 ij.2 - P_U ij.1 ij.1 * P_V ij.2 ij.2 := by
    simp only [T_op, Matrix.sub_apply, Matrix.add_apply, E_basis,
      Matrix.mul_single_apply_same, Matrix.single_mul_apply_same, mul_one, one_mul,
      Matrix.mul_assoc]
    have h3 : (P_U * (Matrix.single ij.1 ij.2 (1 : ℝ) * P_V)) ij.1 ij.2 =
        P_U ij.1 ij.1 * P_V ij.2 ij.2 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ij.1]
      · simp [Matrix.mul_apply, Matrix.single_apply]
      · intro k _ hk
        simp [Matrix.mul_apply, hk.symm]
      · simp
    rw [← Matrix.mul_assoc, Matrix.mul_assoc P_U (Matrix.single ij.1 ij.2 (1 : ℝ)) P_V, h3]
  have hv_sq (ij : Fin n₁ × Fin n₂) : v ij ⬝ᵥ v ij ≤ B_op := by
    have hv_eq : v ij ⬝ᵥ v ij = Matrix.matrixFrobNorm (T_op (E_basis ij)) ^ 2 := by
      rw [Matrix.matrixFrobNorm_sq]
      simp only [dotProduct, v, vecMat, Fintype.sum_prod_type, Real.norm_eq_abs]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [sq_abs, sq]
    have hE_frob : Matrix.matrixFrobNorm (T_op (E_basis ij)) ^ 2 =
        T_op (E_basis ij) ij.1 ij.2 := by
      have hidem : T_op (T_op (E_basis ij)) = T_op (E_basis ij) :=
        tangentOp_idem P_U hPU_idem P_V hPV_idem _
      have htr1 : ((T_op (E_basis ij))ᵀ * T_op (E_basis ij)).trace =
          ((E_basis ij)ᵀ * T_op (T_op (E_basis ij))).trace :=
        trace_transpose_tangentOp_mul P_U hPU_symm P_V hPV_symm
          (E_basis ij) (T_op (E_basis ij))
      have htr2 : ((E_basis ij)ᵀ * T_op (T_op (E_basis ij))).trace =
          ((E_basis ij)ᵀ * T_op (E_basis ij)).trace :=
        congrArg (fun M ↦ ((E_basis ij)ᵀ * M).trace) hidem
      rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real, htr1, htr2]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        E_basis, Matrix.single_apply]
      rw [Finset.sum_eq_single ij.2]
      · rw [Finset.sum_eq_single ij.1] <;> simp (config := {contextual := true}) [eq_comm]
      · intro b _ hb
        exact Finset.sum_eq_zero fun a _ ↦ by simp [hb.symm]
      · simp
    rw [hv_eq, hE_frob, hsingle_diag ij]
    have hPU_nn := proj_diag_nonneg P_U hPU_symm hPU_idem ij.1
    have hPV_nn := proj_diag_nonneg P_V hPV_symm hPV_idem ij.2
    linarith [mul_nonneg hPU_nn hPV_nn, hBop ij.1 ij.2]
  have hZ_ind : iIndepFun Z μ :=
    (bernoulliMaskMeasure_coord_indep hq₀.le hq₁).comp
      (fun ij b ↦ bernoulliCentered q b • A ij) (fun _ ↦ measurable_of_finite _)
  have hZ_meas : ∀ ij, AEMeasurable (Z ij) μ := fun ij ↦
    ((measurable_of_finite (fun b ↦ bernoulliCentered q b • A ij)).comp
      (measurable_pi_apply ij)).aemeasurable
  have hZ_symm : ∀ ij ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)),
      ∀ᵐ mask ∂μ, (Z ij mask).IsSymm := fun ij _ ↦ Filter.Eventually.of_forall fun mask ↦ by
    dsimp only [Z, A]
    rw [Matrix.IsSymm, Matrix.transpose_smul, vecMulVec_self_transpose]
  have hZ_mean : ∀ ij ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)), ∫ mask, Z ij mask ∂μ = 0 :=
    fun ij _ ↦ integral_bernoulliCentered_smul hq₀ hq₁ ij (A ij)
  have hZ_bdd : ∀ ij ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)),
      ∀ᵐ mask ∂μ, ‖Z ij mask‖ ≤ B_op / q := fun ij _ ↦ Filter.Eventually.of_forall fun mask ↦ by
    rw [norm_smul, Real.norm_eq_abs, div_eq_mul_inv, mul_comm B_op q⁻¹]
    exact mul_le_mul (abs_bernoulliCentered_le_inv hq₀ hq₁ (mask ij))
      ((l2_opNorm_vecMulVec_self_le (v ij)).trans (hv_sq ij))
      (norm_nonneg _) (inv_nonneg.mpr hq₀.le)
  have hsumA_le_one : ∑ ij : Fin n₁ × Fin n₂, A ij ≤ 1 := by
    refine matrix_le_of_dotProduct_le
      (isSymm_finsetSum_local fun ij _ ↦ by
        dsimp only [A]; rw [Matrix.IsSymm, vecMulVec_self_transpose])
      Matrix.isSymm_one fun x ↦ ?_
    rw [Matrix.one_mulVec]
    let H : Matrix (Fin n₁) (Fin n₂) ℝ := matVec x
    have hx_vec : vecMat H = x := by ext p; rfl
    have hx_sum : x ⬝ᵥ ((∑ ij : Fin n₁ × Fin n₂, A ij) *ᵥ x) =
        Matrix.matrixFrobNorm (T_op H) ^ 2 := by
      rw [← hx_vec, hA_mulVec H]
      have htr : vecMat H ⬝ᵥ vecMat (T_op H) = (Hᵀ * T_op H).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          dotProduct, vecMat, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      have hidem : T_op (T_op H) = T_op H := tangentOp_idem P_U hPU_idem P_V hPV_idem H
      have htr2 : ((T_op H)ᵀ * T_op H).trace = (Hᵀ * T_op (T_op H)).trace :=
        trace_transpose_tangentOp_mul P_U hPU_symm P_V hPV_symm H (T_op H)
      rw [hidem] at htr2
      rw [htr, ← htr2, Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real]
    have hx_norm : x ⬝ᵥ x = Matrix.matrixFrobNorm H ^ 2 := by
      rw [Matrix.matrixFrobNorm_sq]
      simp only [dotProduct, H, matVec, Matrix.of_apply, Fintype.sum_prod_type, Real.norm_eq_abs]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [sq_abs, sq]
    rw [hx_sum, hx_norm]
    exact pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
      (matrixFrobNorm_tangentOp_le P_U hPU_symm hPU_idem P_V hPV_symm hPV_idem H) 2
  have hvar_le : ∑ ij : Fin n₁ × Fin n₂, ∫ mask, Z ij mask ^ 2 ∂μ ≤ (B_op / q) • 1 := by
    have hterm (ij : Fin n₁ × Fin n₂) :
        ∫ mask, Z ij mask ^ 2 ∂μ = ((q⁻¹ - 1) * (v ij ⬝ᵥ v ij)) • A ij := by
      dsimp only [Z, A]
      simp_rw [smul_pow, vecMulVec_sq_self (v ij), smul_smul, integral_smul_const,
        integral_mul_const]
      rw [show (∫ mask, bernoulliCentered q (mask ij) ^ 2 ∂μ) = q⁻¹ - 1 from
        integral_bernoulliCentered_sq_eq hq₀ hq₁ ij]
    have hcoeff (ij : Fin n₁ × Fin n₂) :
        (q⁻¹ - 1) * (v ij ⬝ᵥ v ij) ≤ B_op / q := by
      have hqinv : 0 ≤ q⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hq₀).mpr hq₁)
      have hqle : q⁻¹ - 1 ≤ q⁻¹ := by linarith
      have hvv_nn : 0 ≤ v ij ⬝ᵥ v ij := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      rw [div_eq_mul_inv, mul_comm B_op q⁻¹]
      exact mul_le_mul hqle (hv_sq ij) hvv_nn (inv_nonneg.mpr hq₀.le)
    have hstep1 : ∑ ij : Fin n₁ × Fin n₂, ∫ mask, Z ij mask ^ 2 ∂μ ≤
        ∑ ij : Fin n₁ × Fin n₂, (B_op / q) • A ij := by
      rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
      exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.PosSemidef.zero fun ij _ ↦ by
          rw [hterm ij, ← sub_smul]
          exact (posSemidef_vecMulVec_self (v ij)).smul (sub_nonneg.mpr (hcoeff ij))
    have hstep2 : ∑ ij : Fin n₁ × Fin n₂, (B_op / q) • A ij ≤ (B_op / q) • 1 := by
      rw [← Finset.smul_sum, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hsumA_le_one).smul (div_nonneg hBop_nn hq₀.le)
    exact hstep1.trans hstep2
  have hbern := Matrix.matrix_bernstein_norm hZ_ind hZ_meas (div_nonneg hBop_nn hq₀.le)
    hZ_symm hZ_mean hZ_bdd hvar_le ht
  have hVnorm : ‖(B_op / q) • (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ)‖ = B_op / q :=
    l2_opNorm_smul_one (div_nonneg hBop_nn hq₀.le)
  have hsub : {mask | ∃ H : Matrix (Fin n₁) (Fin n₂) ℝ,
      t * Matrix.matrixFrobNorm H <
        Matrix.matrixFrobNorm
          (T_op H - q⁻¹ • T_op (Matrix.of fun i j ↦ if mask (i, j) then T_op H i j else 0))} ⊆
      {mask | t ≤ ‖∑ ij : Fin n₁ × Fin n₂, Z ij mask‖} := by
    intro mask ⟨H, hH⟩
    rw [Set.mem_ofPred_eq]
    have hnorm_bound :
        Matrix.matrixFrobNorm
            (T_op H - q⁻¹ • T_op (Matrix.of fun i j ↦ if mask (i, j) then T_op H i j else 0)) ≤
          ‖∑ ij : Fin n₁ × Fin n₂, Z ij mask‖ * Matrix.matrixFrobNorm H := by
      rw [hfrob_eq_norm, hfrob_eq_norm (X := H), ← hZ_mulVec mask H]
      exact (∑ ij : Fin n₁ × Fin n₂, Z ij mask).l2_opNorm_mulVec (WithLp.toLp 2 (vecMat H))
    have hlt : t * Matrix.matrixFrobNorm H <
        ‖∑ ij : Fin n₁ × Fin n₂, Z ij mask‖ * Matrix.matrixFrobNorm H := hH.trans_le hnorm_bound
    have hH_pos : 0 < Matrix.matrixFrobNorm H := by
      by_contra hle
      have h0 : Matrix.matrixFrobNorm H = 0 :=
        le_antisymm (not_lt.mp hle) (Matrix.matrixFrobNorm_nonneg H)
      simp [h0] at hlt
    exact (lt_of_mul_lt_mul_right hlt hH_pos.le).le
  refine (measureReal_mono hsub).trans (hbern.trans_eq ?_)
  rw [hVnorm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **Bernoulli concentration for entrywise masked rectangular matrices** in spectral norm: for any
matrix `Z : Matrix (Fin n₁) (Fin n₂) ℝ` with row `ℓ²` norms `≤ B_row`, column `ℓ²` norms
`≤ B_col`, and entrywise `ℓ^∞` norm `≤ B_inf`, the deviation `‖Z - q⁻¹ • R_Ω(Z)‖ ≥ t` has
probability at most
`(n₁ + n₂) * exp (-(t ^ 2 / 2) / (max (B_row ^ 2 / q) (B_col ^ 2 / q) + (B_inf / q) * t / 3))`. -/
theorem bernoulli_entrywise_opNorm_concentration {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) (Z : Matrix (Fin n₁) (Fin n₂) ℝ)
    {B_row B_col B_inf t : ℝ} (_hBrow_nn : 0 ≤ B_row) (_hBcol_nn : 0 ≤ B_col)
    (hBinf_nn : 0 ≤ B_inf) (ht : 0 ≤ t)
    (hrow : ∀ i : Fin n₁, ∑ j : Fin n₂, Z i j ^ 2 ≤ B_row ^ 2)
    (hcol : ∀ j : Fin n₂, ∑ i : Fin n₁, Z i j ^ 2 ≤ B_col ^ 2)
    (hinf : ∀ i : Fin n₁, ∀ j : Fin n₂, |Z i j| ≤ B_inf) :
    (bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁).real
      {mask | t ≤ ‖Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0‖} ≤
      ((n₁ : ℝ) + (n₂ : ℝ)) *
        Real.exp (-(t ^ 2 / 2) / (max (B_row ^ 2 / q) (B_col ^ 2 / q) + (B_inf / q) * t / 3)) := by
  have _ : Nonempty (Fin n₁) := Fin.pos_iff_nonempty.mp hn₁
  have _ : Nonempty (Fin n₂) := Fin.pos_iff_nonempty.mp hn₂
  let μ := bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁
  let S : (Fin n₁ × Fin n₂) → (Fin n₁ × Fin n₂ → Bool) → Matrix (Fin n₁) (Fin n₂) ℝ :=
    fun ij mask ↦ bernoulliCentered q (mask ij) • Matrix.single ij.1 ij.2 (Z ij.1 ij.2)
  have hsum_eq (mask : Fin n₁ × Fin n₂ → Bool) :
      ∑ ij : Fin n₁ × Fin n₂, S ij mask =
        Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0 := by
    ext i j
    simp only [Matrix.sum_apply, S, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      Matrix.sub_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (i, j)]
    · simp only [and_self, ↓reduceIte, bernoulliCentered]
      split_ifs <;> ring
    · intro ij _ hij
      have hne : ¬ (ij.1 = i ∧ ij.2 = j) := fun ⟨h1, h2⟩ ↦ hij (Prod.ext h1 h2)
      simp [hne]
    · simp
  have hS_ind : iIndepFun S μ :=
    (bernoulliMaskMeasure_coord_indep hq₀.le hq₁).comp
      (fun ij b ↦ bernoulliCentered q b • Matrix.single ij.1 ij.2 (Z ij.1 ij.2))
      (fun _ ↦ measurable_of_finite _)
  have hS_meas : ∀ ij, AEMeasurable (S ij) μ := fun ij ↦
    ((measurable_of_finite (fun b ↦ bernoulliCentered q b •
      Matrix.single ij.1 ij.2 (Z ij.1 ij.2))).comp (measurable_pi_apply ij)).aemeasurable
  have hS_mean : ∀ ij ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)), ∫ mask, S ij mask ∂μ = 0 :=
    fun ij _ ↦ integral_bernoulliCentered_smul hq₀ hq₁ ij (Matrix.single ij.1 ij.2 (Z ij.1 ij.2))
  have hsingle_norm (i : Fin n₁) (j : Fin n₂) : ‖Matrix.single i j (Z i j)‖ ≤ |Z i j| := by
    refine (Matrix.l2_opNorm_le_matrixFrobNorm (Matrix.single i j (Z i j))).trans_eq ?_
    rw [Matrix.matrixFrobNorm_def, Finset.sum_eq_single i
      (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm])
      (by simp), Finset.sum_eq_single j
      (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
    simp only [Matrix.single_apply, and_self, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq_eq_abs _
  have hS_bdd : ∀ ij ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)),
      ∀ᵐ mask ∂μ, ‖S ij mask‖ ≤ B_inf / q := fun ij _ ↦ Filter.Eventually.of_forall fun mask ↦ by
    rw [norm_smul, Real.norm_eq_abs, div_eq_mul_inv, mul_comm B_inf q⁻¹]
    exact mul_le_mul (abs_bernoulliCentered_le_inv hq₀ hq₁ (mask ij))
      ((hsingle_norm ij.1 ij.2).trans (hinf ij.1 ij.2)) (norm_nonneg _) (inv_nonneg.mpr hq₀.le)
  let V₁ : Matrix (Fin n₁) (Fin n₁) ℝ := (B_row ^ 2 / q) • 1
  let V₂ : Matrix (Fin n₂) (Fin n₂) ℝ := (B_col ^ 2 / q) • 1
  have hqinv : 0 ≤ q⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hq₀).mpr hq₁)
  have hqle : q⁻¹ - 1 ≤ q⁻¹ := by linarith
  have hV₁_le : ∑ ij : Fin n₁ × Fin n₂, ∫ mask, S ij mask * (S ij mask)ᵀ ∂μ ≤ V₁ := by
    have hterm (ij : Fin n₁ × Fin n₂) :
        ∫ mask, S ij mask * (S ij mask)ᵀ ∂μ =
          (q⁻¹ - 1) • (Matrix.single ij.1 ij.2 (Z ij.1 ij.2) *
            (Matrix.single ij.1 ij.2 (Z ij.1 ij.2))ᵀ) := by
      have hpw (mask : Fin n₁ × Fin n₂ → Bool) :
          S ij mask * (S ij mask)ᵀ =
            bernoulliCentered q (mask ij) ^ 2 •
              (Matrix.single ij.1 ij.2 (Z ij.1 ij.2) *
                (Matrix.single ij.1 ij.2 (Z ij.1 ij.2))ᵀ) := by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
      simp_rw [hpw, integral_smul_const]
      rw [show (∫ mask, bernoulliCentered q (mask ij) ^ 2 ∂μ) = q⁻¹ - 1 from
        integral_bernoulliCentered_sq_eq hq₀ hq₁ ij]
    have hdiag : ∑ ij : Fin n₁ × Fin n₂, ∫ mask, S ij mask * (S ij mask)ᵀ ∂μ =
        Matrix.diagonal (fun i : Fin n₁ ↦ (q⁻¹ - 1) * ∑ j : Fin n₂, Z i j ^ 2) := by
      simp_rw [hterm]
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_apply_eq, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.single_apply]
          rw [Finset.sum_eq_single j]
          · simp [sq]
          · intro x _ hx; simp [hx.symm]
          · simp
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ ↦ by
            simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.single_apply]
            simp [hi]
        · simp
      · simp only [Matrix.diagonal_apply_ne _ hab]
        exact Finset.sum_eq_zero fun ij _ ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.single_apply]
          rw [Finset.sum_eq_zero fun k _ ↦ ?_, mul_zero]
          by_cases h1 : ij.1 = a
          · subst h1
            have h2 : ij.1 ≠ b := hab
            simp [h2]
          · simp [h1]
    rw [hdiag]
    refine matrix_le_diagonal_of_forall fun i ↦ ?_
    rw [div_eq_mul_inv, mul_comm (B_row ^ 2) q⁻¹]
    exact mul_le_mul hqle (hrow i) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (inv_nonneg.mpr hq₀.le)
  have hV₂_le : ∑ ij : Fin n₁ × Fin n₂, ∫ mask, (S ij mask)ᵀ * S ij mask ∂μ ≤ V₂ := by
    have hterm (ij : Fin n₁ × Fin n₂) :
        ∫ mask, (S ij mask)ᵀ * S ij mask ∂μ =
          (q⁻¹ - 1) • ((Matrix.single ij.1 ij.2 (Z ij.1 ij.2))ᵀ *
            Matrix.single ij.1 ij.2 (Z ij.1 ij.2)) := by
      have hpw (mask : Fin n₁ × Fin n₂ → Bool) :
          (S ij mask)ᵀ * S ij mask =
            bernoulliCentered q (mask ij) ^ 2 •
              ((Matrix.single ij.1 ij.2 (Z ij.1 ij.2))ᵀ *
                Matrix.single ij.1 ij.2 (Z ij.1 ij.2)) := by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
      simp_rw [hpw, integral_smul_const]
      rw [show (∫ mask, bernoulliCentered q (mask ij) ^ 2 ∂μ) = q⁻¹ - 1 from
        integral_bernoulliCentered_sq_eq hq₀ hq₁ ij]
    have hdiag : ∑ ij : Fin n₁ × Fin n₂, ∫ mask, (S ij mask)ᵀ * S ij mask ∂μ =
        Matrix.diagonal (fun j : Fin n₂ ↦ (q⁻¹ - 1) * ∑ i : Fin n₁, Z i j ^ 2) := by
      simp_rw [hterm]
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_apply_eq, Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.sum_eq_single a]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.single_apply]
          rw [Finset.sum_eq_single i]
          · simp [sq]
          · intro x _ hx; simp [hx.symm]
          · simp
        · intro j _ hj
          exact Finset.sum_eq_zero fun i _ ↦ by
            simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.single_apply]
            simp [hj]
        · simp
      · simp only [Matrix.diagonal_apply_ne _ hab]
        exact Finset.sum_eq_zero fun ij _ ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.single_apply]
          rw [Finset.sum_eq_zero fun k _ ↦ ?_, mul_zero]
          by_cases h1 : ij.2 = a
          · subst h1
            have h2 : ij.2 ≠ b := hab
            simp [h2]
          · simp [h1]
    rw [hdiag]
    refine matrix_le_diagonal_of_forall fun j ↦ ?_
    rw [div_eq_mul_inv, mul_comm (B_col ^ 2) q⁻¹]
    exact mul_le_mul hqle (hcol j) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (inv_nonneg.mpr hq₀.le)
  have hrect := Matrix.matrix_bernstein_rectangular_norm hS_ind hS_meas (div_nonneg hBinf_nn hq₀.le)
    hS_mean hS_bdd hV₁_le hV₂_le ht
  have hV₁_norm : ‖V₁‖ = B_row ^ 2 / q := l2_opNorm_smul_one (div_nonneg (sq_nonneg B_row) hq₀.le)
  have hV₂_norm : ‖V₂‖ = B_col ^ 2 / q := l2_opNorm_smul_one (div_nonneg (sq_nonneg B_col) hq₀.le)
  simpa only [hsum_eq, Fintype.card_fin, hV₁_norm, hV₂_norm] using hrect

/-- **Bernoulli row-projection norm concentration**: for a symmetric orthogonal projection `P_V`
with `P_V j j ≤ B_v`, fixed row `a`, and sampling rate `q ∈ (0, 1]`, the Euclidean norm of row `a`
of `(Z - q⁻¹ • R_Ω(Z)) * P_V` deviates above `t ≥ 0` with probability at most
`(1 + n₂) * exp (-(t ^ 2 / 2) / (B_row ^ 2 * B_v / q + (B_inf * √B_v / q) * t / 3))`. -/
theorem bernoulli_row_proj_norm_concentration {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) (Z : Matrix (Fin n₁) (Fin n₂) ℝ)
    (P_V : Matrix (Fin n₂) (Fin n₂) ℝ) (hPV_symm : P_Vᵀ = P_V) (hPV_idem : P_V * P_V = P_V)
    (a : Fin n₁) {B_row B_v B_inf t : ℝ} (_hBrow_nn : 0 ≤ B_row) (hBv_nn : 0 ≤ B_v)
    (hBinf_nn : 0 ≤ B_inf) (ht : 0 ≤ t)
    (hrow : ∑ j : Fin n₂, Z a j ^ 2 ≤ B_row ^ 2)
    (hPv : ∀ j : Fin n₂, P_V j j ≤ B_v)
    (hinf : ∀ j : Fin n₂, |Z a j| ≤ B_inf) :
    (bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁).real
      {mask | t ≤ Real.sqrt (∑ k : Fin n₂,
        (((Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0) * P_V) a k) ^ 2)} ≤
      (1 + (n₂ : ℝ)) *
        Real.exp (-(t ^ 2 / 2) / ((B_row ^ 2 * B_v / q) +
          (B_inf * Real.sqrt B_v / q) * t / 3)) := by
  have _ : Nonempty (Fin n₁) := Fin.pos_iff_nonempty.mp hn₁
  have _ : Nonempty (Fin n₂) := Fin.pos_iff_nonempty.mp hn₂
  let μ := bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁
  let R : Fin n₂ → Matrix (Fin 1) (Fin n₂) ℝ := fun j ↦ Matrix.of fun _ k ↦ Z a j * P_V j k
  let S : Fin n₂ → (Fin n₁ × Fin n₂ → Bool) → Matrix (Fin 1) (Fin n₂) ℝ :=
    fun j mask ↦ bernoulliCentered q (mask (a, j)) • R j
  have hsum_norm (mask : Fin n₁ × Fin n₂ → Bool) :
      ‖∑ j : Fin n₂, S j mask‖ = Real.sqrt (∑ k : Fin n₂,
        (((Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0) * P_V) a k) ^ 2) := by
    have hmat : ∑ j : Fin n₂, S j mask = Matrix.of fun (_ : Fin 1) (k : Fin n₂) ↦
        ((Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0) * P_V) a k := by
      ext _ k
      simp only [Matrix.sum_apply, S, Matrix.smul_apply, smul_eq_mul, R, Matrix.of_apply,
        Matrix.mul_apply, Matrix.sub_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [bernoulliCentered]
      split_ifs <;> ring
    rw [hmat, l2_opNorm_rowMatrix_eq_sqrt]
  have hcoord_ind : iIndepFun (fun j mask ↦ mask (a, j)) μ :=
    (bernoulliMaskMeasure_coord_indep hq₀.le hq₁).precomp (g := fun j ↦ (a, j))
      fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).2
  have hS_ind : iIndepFun S μ :=
    hcoord_ind.comp (fun j b ↦ bernoulliCentered q b • R j) (fun _ ↦ measurable_of_finite _)
  have hS_meas : ∀ j, AEMeasurable (S j) μ := fun j ↦
    ((measurable_of_finite (fun b ↦ bernoulliCentered q b • R j)).comp
      (measurable_pi_apply (a, j))).aemeasurable
  have hS_mean : ∀ j ∈ (Finset.univ : Finset (Fin n₂)), ∫ mask, S j mask ∂μ = 0 :=
    fun j _ ↦ integral_bernoulliCentered_smul hq₀ hq₁ (a, j) (R j)
  have hR_norm (j : Fin n₂) : ‖R j‖ ≤ B_inf * Real.sqrt B_v := by
    have hsum_pv : ∑ k : Fin n₂, (Z a j * P_V j k) ^ 2 = Z a j ^ 2 * P_V j j := by
      simp_rw [mul_pow, ← Finset.mul_sum, proj_diag_eq_sum_sq P_V hPV_symm hPV_idem j]
    rw [show R j = Matrix.of (fun _ k ↦ Z a j * P_V j k) from rfl,
      l2_opNorm_rowMatrix_eq_sqrt, hsum_pv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    exact mul_le_mul (hinf j) (Real.sqrt_le_sqrt (hPv j)) (Real.sqrt_nonneg _) hBinf_nn
  have hS_bdd : ∀ j ∈ (Finset.univ : Finset (Fin n₂)),
      ∀ᵐ mask ∂μ, ‖S j mask‖ ≤ B_inf * Real.sqrt B_v / q :=
    fun j _ ↦ Filter.Eventually.of_forall fun mask ↦ by
      rw [norm_smul, Real.norm_eq_abs, div_eq_mul_inv, mul_comm (B_inf * Real.sqrt B_v) q⁻¹]
      exact mul_le_mul (abs_bernoulliCentered_le_inv hq₀ hq₁ (mask (a, j))) (hR_norm j)
        (norm_nonneg _) (inv_nonneg.mpr hq₀.le)
  have hqinv : 0 ≤ q⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hq₀).mpr hq₁)
  have hqle : q⁻¹ - 1 ≤ q⁻¹ := by linarith
  let v_bound : ℝ := B_row ^ 2 * B_v / q
  have hv_nn : 0 ≤ v_bound := div_nonneg (mul_nonneg (sq_nonneg B_row) hBv_nn) hq₀.le
  let V₁ : Matrix (Fin 1) (Fin 1) ℝ := v_bound • 1
  let V₂ : Matrix (Fin n₂) (Fin n₂) ℝ := v_bound • 1
  have hV₁_le : ∑ j : Fin n₂, ∫ mask, S j mask * (S j mask)ᵀ ∂μ ≤ V₁ := by
    have hterm (j : Fin n₂) :
        ∫ mask, S j mask * (S j mask)ᵀ ∂μ = (q⁻¹ - 1) • (R j * (R j)ᵀ) := by
      have hpw (mask : Fin n₁ × Fin n₂ → Bool) :
          S j mask * (S j mask)ᵀ = bernoulliCentered q (mask (a, j)) ^ 2 • (R j * (R j)ᵀ) := by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
      simp_rw [hpw, integral_smul_const]
      rw [show (∫ mask, bernoulliCentered q (mask (a, j)) ^ 2 ∂μ) = q⁻¹ - 1 from
        integral_bernoulliCentered_sq_eq hq₀ hq₁ (a, j)]
    have hdiag : ∑ j : Fin n₂, ∫ mask, S j mask * (S j mask)ᵀ ∂μ =
        Matrix.diagonal (fun _ : Fin 1 ↦ ∑ j : Fin n₂, (q⁻¹ - 1) * (Z a j ^ 2 * P_V j j)) := by
      simp_rw [hterm]
      ext i₁ i₂
      fin_cases i₁; fin_cases i₂
      rw [Matrix.sum_apply, Matrix.diagonal_apply_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, R,
        Matrix.of_apply]
      congr 1
      have hmul : ∑ k : Fin n₂, Z a j * P_V j k * (Z a j * P_V j k) =
          Z a j ^ 2 * ∑ k : Fin n₂, P_V j k ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul, proj_diag_eq_sum_sq P_V hPV_symm hPV_idem j]
    rw [hdiag]
    refine matrix_le_diagonal_of_forall fun _ ↦ ?_
    have hsum_le : ∑ j : Fin n₂, (q⁻¹ - 1) * (Z a j ^ 2 * P_V j j) ≤
        ∑ j : Fin n₂, q⁻¹ * (Z a j ^ 2 * B_v) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul hqle
        (mul_le_mul_of_nonneg_left (hPv j) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (proj_diag_nonneg P_V hPV_symm hPV_idem j))
        (inv_nonneg.mpr hq₀.le)
    refine hsum_le.trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [v_bound, div_eq_mul_inv]
    rw [mul_comm (B_row ^ 2 * B_v) q⁻¹]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrow hBv_nn) (inv_nonneg.mpr hq₀.le)
  have hV₂_le : ∑ j : Fin n₂, ∫ mask, (S j mask)ᵀ * S j mask ∂μ ≤ V₂ := by
    have hterm (j : Fin n₂) :
        ∫ mask, (S j mask)ᵀ * S j mask ∂μ = (q⁻¹ - 1) • ((R j)ᵀ * R j) := by
      have hpw (mask : Fin n₁ × Fin n₂ → Bool) :
          (S j mask)ᵀ * S j mask = bernoulliCentered q (mask (a, j)) ^ 2 • ((R j)ᵀ * R j) := by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
      simp_rw [hpw, integral_smul_const]
      rw [show (∫ mask, bernoulliCentered q (mask (a, j)) ^ 2 ∂μ) = q⁻¹ - 1 from
        integral_bernoulliCentered_sq_eq hq₀ hq₁ (a, j)]
    have hRtR (j : Fin n₂) : (R j)ᵀ * R j =
        Z a j ^ 2 • Matrix.vecMulVec (fun k ↦ P_V j k) (fun k ↦ P_V j k) := by
      ext k₁ k₂
      simp [R, Matrix.mul_apply, Matrix.vecMulVec_apply]
      ring
    simp_rw [hterm, hRtR, smul_smul]
    refine matrix_le_of_dotProduct_le
      (isSymm_finsetSum_local fun j _ ↦ by
        rw [Matrix.IsSymm, Matrix.transpose_smul, vecMulVec_self_transpose])
      (Matrix.isSymm_one.smul v_bound) fun x ↦ ?_
    rw [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    have hquad_j (j : Fin n₂) :
        x ⬝ᵥ ((((q⁻¹ - 1) * Z a j ^ 2) •
          Matrix.vecMulVec (fun k ↦ P_V j k) (fun k ↦ P_V j k)) *ᵥ x) =
          (q⁻¹ - 1) * Z a j ^ 2 * (∑ k : Fin n₂, P_V j k * x k) ^ 2 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec_real,
        dotProduct_smul, smul_eq_mul]
      simp only [dotProduct]
      have hcomm : ∑ k : Fin n₂, x k * P_V j k = ∑ k : Fin n₂, P_V j k * x k :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hcomm]
      ring
    simp_rw [hquad_j]
    have hcs_j (j : Fin n₂) :
        (∑ k : Fin n₂, P_V j k * x k) ^ 2 ≤ B_v * (x ⬝ᵥ x) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ P_V j k) x
      rw [proj_diag_eq_sum_sq P_V hPV_symm hPV_idem j] at hcs
      have hxx : ∑ k : Fin n₂, x k ^ 2 = x ⬝ᵥ x := by simp [dotProduct, sq]
      rw [hxx] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right (hPv j)
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
    have hsum_cs : ∑ j : Fin n₂, (q⁻¹ - 1) * Z a j ^ 2 * (∑ k : Fin n₂, P_V j k * x k) ^ 2 ≤
        ∑ j : Fin n₂, q⁻¹ * Z a j ^ 2 * (B_v * (x ⬝ᵥ x)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right hqle (sq_nonneg _))
        (hcs_j j) (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hq₀.le) (sq_nonneg _))
    refine hsum_cs.trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp only [v_bound, div_eq_mul_inv]
    have hxx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hmul : q⁻¹ * ((∑ j, Z a j ^ 2) * (B_v * (x ⬝ᵥ x))) ≤
        q⁻¹ * (B_row ^ 2 * (B_v * (x ⬝ᵥ x))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hrow (mul_nonneg hBv_nn hxx_nn))
        (inv_nonneg.mpr hq₀.le)
    calc (q⁻¹ * ∑ i, Z a i ^ 2) * (B_v * (x ⬝ᵥ x))
        = q⁻¹ * ((∑ j, Z a j ^ 2) * (B_v * (x ⬝ᵥ x))) := by ring
      _ ≤ q⁻¹ * (B_row ^ 2 * (B_v * (x ⬝ᵥ x))) := hmul
      _ = B_row ^ 2 * B_v * q⁻¹ * (x ⬝ᵥ x) := by ring
  have hrect := Matrix.matrix_bernstein_rectangular_norm hS_ind hS_meas
    (div_nonneg (mul_nonneg hBinf_nn (Real.sqrt_nonneg B_v)) hq₀.le)
    hS_mean hS_bdd hV₁_le hV₂_le ht
  have hV₁_norm : ‖V₁‖ = v_bound := l2_opNorm_smul_one hv_nn
  have hV₂_norm : ‖V₂‖ = v_bound := l2_opNorm_smul_one hv_nn
  simpa only [hsum_norm, Fintype.card_fin, Nat.cast_one, hV₁_norm, hV₂_norm, max_self] using hrect

/-- **Bernoulli column-projection norm concentration**: transposed dual of
`Optimization.bernoulli_row_proj_norm_concentration` for a symmetric orthogonal projection `P_U`
with `P_U i i ≤ B_u` and fixed column `b`. -/
theorem bernoulli_col_proj_norm_concentration {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) (Z : Matrix (Fin n₁) (Fin n₂) ℝ)
    (P_U : Matrix (Fin n₁) (Fin n₁) ℝ) (hPU_symm : P_Uᵀ = P_U) (hPU_idem : P_U * P_U = P_U)
    (b : Fin n₂) {B_col B_u B_inf t : ℝ} (hBcol_nn : 0 ≤ B_col) (hBu_nn : 0 ≤ B_u)
    (hBinf_nn : 0 ≤ B_inf) (ht : 0 ≤ t)
    (hcol : ∑ i : Fin n₁, Z i b ^ 2 ≤ B_col ^ 2)
    (hPu : ∀ i : Fin n₁, P_U i i ≤ B_u)
    (hinf : ∀ i : Fin n₁, |Z i b| ≤ B_inf) :
    (bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁).real
      {mask | t ≤ Real.sqrt (∑ k : Fin n₁,
        ((P_U * (Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0)) k b) ^ 2)} ≤
      (1 + (n₁ : ℝ)) *
        Real.exp (-(t ^ 2 / 2) / ((B_col ^ 2 * B_u / q) +
          (B_inf * Real.sqrt B_u / q) * t / 3)) := by
  let pI : unitInterval := ⟨q, ⟨hq₀.le, hq₁⟩⟩
  let e : (Fin n₁ × Fin n₂) ≃ (Fin n₂ × Fin n₁) := Equiv.prodComm (Fin n₁) (Fin n₂)
  let Φ : (Fin n₁ × Fin n₂ → Bool) ≃ᵐ (Fin n₂ × Fin n₁ → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
  have hmp : MeasurePreserving Φ
      (bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁)
      (bernoulliMaskMeasure n₂ n₁ q hq₀.le hq₁) := by
    rw [bernoulliMaskMeasure_def, bernoulliMaskMeasure_def]
    exact MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin n₂ × Fin n₁ ↦ ProbabilityTheory.bernoulliMeasure true false pI) e
  have hpre : {mask : Fin n₁ × Fin n₂ → Bool | t ≤ Real.sqrt (∑ k : Fin n₁,
      ((P_U * (Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0)) k b) ^ 2)} =
      Φ ⁻¹' {mask' : Fin n₂ × Fin n₁ → Bool | t ≤ Real.sqrt (∑ k : Fin n₁,
        (((Zᵀ - q⁻¹ • Matrix.of fun j i ↦ if mask' (j,
          i) then Zᵀ j i else 0) * P_U) b k) ^ 2)} := by
    ext mask
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hsum_eq :
        (∑ k : Fin n₁,
          ((P_U * (Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0)) k b) ^ 2) =
        ∑ k : Fin n₁,
          (((Zᵀ - q⁻¹ • Matrix.of fun j i ↦
            if Φ mask (j, i) then Zᵀ j i else 0) * P_U) b k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (fun x : ℝ ↦ x ^ 2) ?_
      have hPU_t : ∀ i, P_U k i = P_U i k := fun i ↦ by
        simpa only [Matrix.transpose_apply] using congrFun (congrFun hPU_symm i) k
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.transpose_apply, Φ, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply, e]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hPU_t i]
      have he_symm : (Equiv.prodComm (Fin n₁) (Fin n₂)).symm (b, i) = (i, b) := rfl
      change P_U i k * (Z i b - q⁻¹ * if mask (i, b) then Z i b else 0) =
        (Z i b - q⁻¹ * if mask ((Equiv.prodComm (Fin n₁) (Fin n₂)).symm (i, b).swap) then
          Z i b else 0) * P_U i k
      have hswap : (i, b).swap = (b, i) := rfl
      rw [hswap, he_symm]
      ring
    rw [hsum_eq]
  rw [hpre, MeasureTheory.measureReal_def,
    hmp.measure_preimage (MeasurableSet.of_discrete).nullMeasurableSet]
  exact bernoulli_row_proj_norm_concentration hn₂ hn₁ hq₀ hq₁ Zᵀ P_U hPU_symm hPU_idem b
    hBcol_nn hBu_nn hBinf_nn ht (by simpa [Matrix.transpose_apply] using hcol) hPu
    (by simpa [Matrix.transpose_apply] using hinf)

/-- **Bernoulli entrywise concentration for the tangent projection `T_op (Z - q⁻¹ • R_Ω(Z))`**:
combining three scalar `1 × 1` Matrix Bernstein bounds for `(P_U * H) a b`, `(H * P_V) a b`, and
`(P_U * H * P_V) a b`, the absolute `(a, b)` entry of `T_op (Z - q⁻¹ • R_Ω(Z))` exceeds `3 * t`
with probability at most `6 * exp (-(t ^ 2 / 2) / (V_max + M_max * t / 3))`. -/
theorem bernoulli_tangent_entry_concentration {n₁ n₂ : ℕ} (_hn₁ : 1 ≤ n₁) (_hn₂ : 1 ≤ n₂)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) (Z : Matrix (Fin n₁) (Fin n₂) ℝ)
    (P_U : Matrix (Fin n₁) (Fin n₁) ℝ) (hPU_symm : P_Uᵀ = P_U) (hPU_idem : P_U * P_U = P_U)
    (P_V : Matrix (Fin n₂) (Fin n₂) ℝ) (hPV_symm : P_Vᵀ = P_V) (hPV_idem : P_V * P_V = P_V)
    (a : Fin n₁) (b : Fin n₂)
    {B_row B_col B_u B_v B_inf t : ℝ} (_hBrow_nn : 0 ≤ B_row) (_hBcol_nn : 0 ≤ B_col)
    (hBu_nn : 0 ≤ B_u) (_hBv_nn : 0 ≤ B_v) (hBinf_nn : 0 ≤ B_inf) (ht : 0 ≤ t)
    (hrow : ∑ j : Fin n₂, Z a j ^ 2 ≤ B_row ^ 2)
    (hcol : ∑ i : Fin n₁, Z i b ^ 2 ≤ B_col ^ 2)
    (hPu : ∀ i : Fin n₁, |P_U a i| ≤ B_u)
    (hPv : ∀ j : Fin n₂, |P_V j b| ≤ B_v)
    (hPU_diag : P_U a a ≤ B_u) (hPV_diag : P_V b b ≤ B_v)
    (_hPU_le_one : ∀ i : Fin n₁, |P_U a i| ≤ 1)
    (hPV_le_one : ∀ j : Fin n₂, |P_V j b| ≤ 1)
    (hinf : ∀ i : Fin n₁, ∀ j : Fin n₂, |Z i j| ≤ B_inf) :
    let T_op : Matrix (Fin n₁) (Fin n₂) ℝ → Matrix (Fin n₁) (Fin n₂) ℝ :=
      fun H ↦ P_U * H + H * P_V - P_U * H * P_V
    let V_max := max (max (B_col ^ 2 * B_u ^ 2 / q) (B_row ^ 2 * B_v ^ 2 / q))
      (B_inf ^ 2 * B_u * B_v / q)
    let M_max := max (B_inf * B_u / q) (B_inf * B_v / q)
    (bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁).real
      {mask | 3 * t ≤
        |T_op (Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0) a b|} ≤
      6 * Real.exp (-(t ^ 2 / 2) / (V_max + M_max * t / 3)) := by
  intro T_op V_max M_max
  let μ := bernoulliMaskMeasure n₁ n₂ q hq₀.le hq₁
  let H : (Fin n₁ × Fin n₂ → Bool) → Matrix (Fin n₁) (Fin n₂) ℝ :=
    fun mask ↦ Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0
  have hH_entry (mask : Fin n₁ × Fin n₂ → Bool) (i : Fin n₁) (j : Fin n₂) :
      H mask i j = bernoulliCentered q (mask (i, j)) * Z i j := by
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      bernoulliCentered]
    split_ifs <;> ring
  have hqinv : 0 ≤ q⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hq₀).mpr hq₁)
  have hqle : q⁻¹ - 1 ≤ q⁻¹ := by linarith
  have hV_nn : 0 ≤ V_max := le_max_of_le_left
    (le_max_of_le_left (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hq₀.le))
  have hM_nn : 0 ≤ M_max := le_max_of_le_left (div_nonneg (mul_nonneg hBinf_nn hBu_nn) hq₀.le)
  let V : Matrix (Fin 1) (Fin 1) ℝ := V_max • 1
  have hVnorm : ‖V‖ = V_max := l2_opNorm_smul_one hV_nn
  let S₁ : Fin n₁ → (Fin n₁ × Fin n₂ → Bool) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun i mask ↦ Matrix.of fun _ _ ↦ bernoulliCentered q (mask (i, b)) * (P_U a i * Z i b)
  let S₂ : Fin n₂ → (Fin n₁ × Fin n₂ → Bool) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun j mask ↦ Matrix.of fun _ _ ↦ bernoulliCentered q (mask (a, j)) * (Z a j * P_V j b)
  let S₃ : (Fin n₁ × Fin n₂) → (Fin n₁ × Fin n₂ → Bool) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun ij mask ↦ Matrix.of fun _ _ ↦
      bernoulliCentered q (mask ij) * (P_U a ij.1 * Z ij.1 ij.2 * P_V ij.2 b)
  have hbound₁ : μ.real {mask | t ≤ |(P_U * H mask) a b|} ≤
      2 * Real.exp (-(t ^ 2 / 2) / (V_max + M_max * t / 3)) := by
    have hsum₁ (mask : Fin n₁ × Fin n₂ → Bool) :
        ‖∑ i : Fin n₁, S₁ i mask‖ = |(P_U * H mask) a b| := by
      have hmat : ∑ i : Fin n₁, S₁ i mask = Matrix.of fun _ _ : Fin 1 ↦ (P_U * H mask) a b := by
        ext _ _
        simp only [Matrix.sum_apply, S₁, Matrix.of_apply, Matrix.mul_apply, hH_entry]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hmat, l2_opNorm_singleton_fin_one]
    have hcoord₁ : iIndepFun (fun i mask ↦ mask (i, b)) μ :=
      (bernoulliMaskMeasure_coord_indep hq₀.le hq₁).precomp (g := fun i ↦ (i, b))
        fun i₁ i₂ h ↦ (Prod.ext_iff.mp h).1
    have hS₁_ind : iIndepFun S₁ μ :=
      hcoord₁.comp (fun i c ↦ Matrix.of fun _ _ ↦ bernoulliCentered q c * (P_U a i * Z i b))
        (fun _ ↦ measurable_of_finite _)
    have hS₁_meas : ∀ i, AEMeasurable (S₁ i) μ := fun i ↦
      ((measurable_of_finite (fun c ↦ Matrix.of fun _ _ : Fin 1 ↦
        bernoulliCentered q c * (P_U a i * Z i b))).comp
        (measurable_pi_apply (i, b))).aemeasurable
    have hS₁_symm : ∀ i ∈ (Finset.univ : Finset (Fin n₁)), ∀ᵐ mask ∂μ, (S₁ i mask).IsSymm :=
      fun i _ ↦ Filter.Eventually.of_forall fun mask ↦ by
        ext r s; fin_cases r; fin_cases s; rfl
    have hS₁_mean : ∀ i ∈ (Finset.univ : Finset (Fin n₁)), ∫ mask, S₁ i mask ∂μ = 0 := by
      intro i _
      have hsm : ∀ mask, S₁ i mask =
          bernoulliCentered q (mask (i, b)) • Matrix.of fun _ _ ↦ P_U a i * Z i b := by
        intro mask; ext _ _; simp [S₁]
      simp_rw [hsm]
      exact integral_bernoulliCentered_smul hq₀ hq₁ (i, b) _
    have hS₁_bdd : ∀ i ∈ (Finset.univ : Finset (Fin n₁)),
        ∀ᵐ mask ∂μ, ‖S₁ i mask‖ ≤ M_max := fun i _ ↦ Filter.Eventually.of_forall fun mask ↦ by
      rw [show S₁ i mask = Matrix.of (fun _ _ ↦
          bernoulliCentered q (mask (i, b)) * (P_U a i * Z i b)) from rfl,
        l2_opNorm_singleton_fin_one, abs_mul, abs_mul]
      refine le_trans ?_ (le_max_left (B_inf * B_u / q) (B_inf * B_v / q))
      rw [div_eq_mul_inv, mul_comm (B_inf * B_u) q⁻¹]
      exact mul_le_mul (abs_bernoulliCentered_le_inv hq₀ hq₁ (mask (i, b)))
        (by rw [mul_comm B_inf B_u]
            exact mul_le_mul (hPu i) (hinf i b) (abs_nonneg _) hBu_nn)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr hq₀.le)
    have hV₁_le : ∑ i : Fin n₁, ∫ mask, S₁ i mask ^ 2 ∂μ ≤ V := by
      have hterm (i : Fin n₁) : ∫ mask, S₁ i mask ^ 2 ∂μ =
          Matrix.diagonal (fun _ : Fin 1 ↦ (q⁻¹ - 1) * (P_U a i * Z i b) ^ 2) := by
        have hpw (mask : Fin n₁ × Fin n₂ → Bool) :
            S₁ i mask ^ 2 = (bernoulliCentered q (mask (i, b)) ^ 2) •
              Matrix.diagonal (fun _ : Fin 1 ↦ (P_U a i * Z i b) ^ 2) := by
          ext r s; fin_cases r; fin_cases s
          simp [S₁, sq, Matrix.mul_apply]; ring
        simp_rw [hpw, integral_smul_const]
        rw [show (∫ mask, bernoulliCentered q (mask (i, b)) ^ 2 ∂μ) = q⁻¹ - 1 from
          integral_bernoulliCentered_sq_eq hq₀ hq₁ (i, b)]
        ext r s; fin_cases r; fin_cases s; simp
      have hdiag : ∑ i : Fin n₁, ∫ mask, S₁ i mask ^ 2 ∂μ =
          Matrix.diagonal (fun _ : Fin 1 ↦ ∑ i : Fin n₁, (q⁻¹ - 1) * (P_U a i * Z i b) ^ 2) := by
        simp_rw [hterm]
        ext r s; fin_cases r; fin_cases s; simp [Matrix.sum_apply]
      rw [hdiag]
      refine matrix_le_diagonal_of_forall fun _ ↦ le_trans ?_
        (le_max_of_le_left (le_max_left (B_col ^ 2 * B_u ^ 2 / q) (B_row ^ 2 * B_v ^ 2 / q)))
      have hsum_le : ∑ i : Fin n₁, (q⁻¹ - 1) * (P_U a i * Z i b) ^ 2 ≤
          ∑ i : Fin n₁, q⁻¹ * (B_u ^ 2 * Z i b ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [mul_pow]
        have hPsq : P_U a i ^ 2 ≤ B_u ^ 2 := by
          rw [← sq_abs (P_U a i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hPu i) 2
        exact mul_le_mul hqle (mul_le_mul_of_nonneg_right hPsq (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (inv_nonneg.mpr hq₀.le)
      refine hsum_le.trans ?_
      simp_rw [← Finset.mul_sum]
      rw [div_eq_mul_inv, mul_comm (B_col ^ 2 * B_u ^ 2) q⁻¹]
      exact mul_le_mul_of_nonneg_left
        (by rw [mul_comm (B_col ^ 2) (B_u ^ 2)]
            exact mul_le_mul_of_nonneg_left hcol (sq_nonneg B_u))
        (inv_nonneg.mpr hq₀.le)
    have hmb := Matrix.matrix_bernstein_norm hS₁_ind hS₁_meas hM_nn hS₁_symm hS₁_mean hS₁_bdd
      hV₁_le ht
    simpa only [hsum₁, Fintype.card_fin, Nat.cast_one, mul_one, hVnorm] using hmb
  have hbound₂ : μ.real {mask | t ≤ |(H mask * P_V) a b|} ≤
      2 * Real.exp (-(t ^ 2 / 2) / (V_max + M_max * t / 3)) := by
    have hsum₂ (mask : Fin n₁ × Fin n₂ → Bool) :
        ‖∑ j : Fin n₂, S₂ j mask‖ = |(H mask * P_V) a b| := by
      have hmat : ∑ j : Fin n₂, S₂ j mask = Matrix.of fun _ _ : Fin 1 ↦ (H mask * P_V) a b := by
        ext _ _
        simp only [Matrix.sum_apply, S₂, Matrix.of_apply, Matrix.mul_apply, hH_entry]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hmat, l2_opNorm_singleton_fin_one]
    have hcoord₂ : iIndepFun (fun j mask ↦ mask (a, j)) μ :=
      (bernoulliMaskMeasure_coord_indep hq₀.le hq₁).precomp (g := fun j ↦ (a, j))
        fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).2
    have hS₂_ind : iIndepFun S₂ μ :=
      hcoord₂.comp (fun j c ↦ Matrix.of fun _ _ ↦ bernoulliCentered q c * (Z a j * P_V j b))
        (fun _ ↦ measurable_of_finite _)
    have hS₂_meas : ∀ j, AEMeasurable (S₂ j) μ := fun j ↦
      ((measurable_of_finite (fun c ↦ Matrix.of fun _ _ : Fin 1 ↦
        bernoulliCentered q c * (Z a j * P_V j b))).comp
        (measurable_pi_apply (a, j))).aemeasurable
    have hS₂_symm : ∀ j ∈ (Finset.univ : Finset (Fin n₂)), ∀ᵐ mask ∂μ, (S₂ j mask).IsSymm :=
      fun j _ ↦ Filter.Eventually.of_forall fun mask ↦ by
        ext r s; fin_cases r; fin_cases s; rfl
    have hS₂_mean : ∀ j ∈ (Finset.univ : Finset (Fin n₂)), ∫ mask, S₂ j mask ∂μ = 0 := by
      intro j _
      have hsm : ∀ mask, S₂ j mask =
          bernoulliCentered q (mask (a, j)) • Matrix.of fun _ _ ↦ Z a j * P_V j b := by
        intro mask; ext _ _; simp [S₂]
      simp_rw [hsm]
      exact integral_bernoulliCentered_smul hq₀ hq₁ (a, j) _
    have hS₂_bdd : ∀ j ∈ (Finset.univ : Finset (Fin n₂)),
        ∀ᵐ mask ∂μ, ‖S₂ j mask‖ ≤ M_max := fun j _ ↦ Filter.Eventually.of_forall fun mask ↦ by
      rw [show S₂ j mask = Matrix.of (fun _ _ ↦
          bernoulliCentered q (mask (a, j)) * (Z a j * P_V j b)) from rfl,
        l2_opNorm_singleton_fin_one, abs_mul, abs_mul]
      refine le_trans ?_ (le_max_right (B_inf * B_u / q) (B_inf * B_v / q))
      rw [div_eq_mul_inv, mul_comm (B_inf * B_v) q⁻¹]
      exact mul_le_mul (abs_bernoulliCentered_le_inv hq₀ hq₁ (mask (a, j)))
        (mul_le_mul (hinf a j) (hPv j) (abs_nonneg _) hBinf_nn)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr hq₀.le)
    have hV₂_le : ∑ j : Fin n₂, ∫ mask, S₂ j mask ^ 2 ∂μ ≤ V := by
      have hterm (j : Fin n₂) : ∫ mask, S₂ j mask ^ 2 ∂μ =
          Matrix.diagonal (fun _ : Fin 1 ↦ (q⁻¹ - 1) * (Z a j * P_V j b) ^ 2) := by
        have hpw (mask : Fin n₁ × Fin n₂ → Bool) :
            S₂ j mask ^ 2 = (bernoulliCentered q (mask (a, j)) ^ 2) •
              Matrix.diagonal (fun _ : Fin 1 ↦ (Z a j * P_V j b) ^ 2) := by
          ext r s; fin_cases r; fin_cases s
          simp [S₂, sq, Matrix.mul_apply]; ring
        simp_rw [hpw, integral_smul_const]
        rw [show (∫ mask, bernoulliCentered q (mask (a, j)) ^ 2 ∂μ) = q⁻¹ - 1 from
          integral_bernoulliCentered_sq_eq hq₀ hq₁ (a, j)]
        ext r s; fin_cases r; fin_cases s; simp
      have hdiag : ∑ j : Fin n₂, ∫ mask, S₂ j mask ^ 2 ∂μ =
          Matrix.diagonal (fun _ : Fin 1 ↦ ∑ j : Fin n₂, (q⁻¹ - 1) * (Z a j * P_V j b) ^ 2) := by
        simp_rw [hterm]
        ext r s; fin_cases r; fin_cases s; simp [Matrix.sum_apply]
      rw [hdiag]
      refine matrix_le_diagonal_of_forall fun _ ↦ le_trans ?_
        (le_max_of_le_left (le_max_right (B_col ^ 2 * B_u ^ 2 / q) (B_row ^ 2 * B_v ^ 2 / q)))
      have hsum_le : ∑ j : Fin n₂, (q⁻¹ - 1) * (Z a j * P_V j b) ^ 2 ≤
          ∑ j : Fin n₂, q⁻¹ * (B_v ^ 2 * Z a j ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_pow, mul_comm (Z a j ^ 2)]
        have hPsq : P_V j b ^ 2 ≤ B_v ^ 2 := by
          rw [← sq_abs (P_V j b)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hPv j) 2
        exact mul_le_mul hqle (mul_le_mul_of_nonneg_right hPsq (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (inv_nonneg.mpr hq₀.le)
      refine hsum_le.trans ?_
      simp_rw [← Finset.mul_sum]
      rw [div_eq_mul_inv, mul_comm (B_row ^ 2 * B_v ^ 2) q⁻¹]
      exact mul_le_mul_of_nonneg_left
        (by rw [mul_comm (B_row ^ 2) (B_v ^ 2)]
            exact mul_le_mul_of_nonneg_left hrow (sq_nonneg B_v))
        (inv_nonneg.mpr hq₀.le)
    have hmb := Matrix.matrix_bernstein_norm hS₂_ind hS₂_meas hM_nn hS₂_symm hS₂_mean hS₂_bdd
      hV₂_le ht
    simpa only [hsum₂, Fintype.card_fin, Nat.cast_one, mul_one, hVnorm] using hmb
  have hbound₃ : μ.real {mask | t ≤ |(P_U * H mask * P_V) a b|} ≤
      2 * Real.exp (-(t ^ 2 / 2) / (V_max + M_max * t / 3)) := by
    have hsum₃ (mask : Fin n₁ × Fin n₂ → Bool) :
        ‖∑ ij : Fin n₁ × Fin n₂, S₃ ij mask‖ = |(P_U * H mask * P_V) a b| := by
      have hmat : ∑ ij : Fin n₁ × Fin n₂, S₃ ij mask =
          Matrix.of fun _ _ : Fin 1 ↦ (P_U * H mask * P_V) a b := by
        ext _ _
        simp only [Matrix.sum_apply, S₃, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hH_entry]
        ring
      rw [hmat, l2_opNorm_singleton_fin_one]
    have hS₃_ind : iIndepFun S₃ μ :=
      (bernoulliMaskMeasure_coord_indep hq₀.le hq₁).comp
        (fun ij c ↦ Matrix.of fun _ _ ↦
          bernoulliCentered q c * (P_U a ij.1 * Z ij.1 ij.2 * P_V ij.2 b))
        (fun _ ↦ measurable_of_finite _)
    have hS₃_meas : ∀ ij, AEMeasurable (S₃ ij) μ := fun ij ↦
      ((measurable_of_finite (fun c ↦ Matrix.of fun _ _ : Fin 1 ↦
        bernoulliCentered q c * (P_U a ij.1 * Z ij.1 ij.2 * P_V ij.2 b))).comp
        (measurable_pi_apply ij)).aemeasurable
    have hS₃_symm : ∀ ij ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)),
        ∀ᵐ mask ∂μ, (S₃ ij mask).IsSymm := fun ij _ ↦ Filter.Eventually.of_forall fun mask ↦ by
      ext r s; fin_cases r; fin_cases s; rfl
    have hS₃_mean : ∀ ij ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)),
        ∫ mask, S₃ ij mask ∂μ = 0 := by
      intro ij _
      have hsm : ∀ mask, S₃ ij mask = bernoulliCentered q (mask ij) •
          Matrix.of fun _ _ ↦ P_U a ij.1 * Z ij.1 ij.2 * P_V ij.2 b := by
        intro mask; ext _ _; simp [S₃]
      simp_rw [hsm]
      exact integral_bernoulliCentered_smul hq₀ hq₁ ij _
    have hS₃_bdd : ∀ ij ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)),
        ∀ᵐ mask ∂μ, ‖S₃ ij mask‖ ≤ M_max := fun ij _ ↦ Filter.Eventually.of_forall fun mask ↦ by
      rw [show S₃ ij mask = Matrix.of (fun _ _ ↦
          bernoulliCentered q (mask ij) * (P_U a ij.1 * Z ij.1 ij.2 * P_V ij.2 b)) from rfl,
        l2_opNorm_singleton_fin_one, abs_mul, abs_mul, abs_mul]
      refine le_trans ?_ (le_max_left (B_inf * B_u / q) (B_inf * B_v / q))
      rw [div_eq_mul_inv, mul_comm (B_inf * B_u) q⁻¹]
      have hmid : |P_U a ij.1| * |Z ij.1 ij.2| * |P_V ij.2 b| ≤ B_u * B_inf * 1 :=
        mul_le_mul (mul_le_mul (hPu ij.1) (hinf ij.1 ij.2) (abs_nonneg _) hBu_nn)
          (hPV_le_one ij.2) (abs_nonneg _) (mul_nonneg hBu_nn hBinf_nn)
      rw [mul_one, mul_comm B_u B_inf] at hmid
      exact mul_le_mul (abs_bernoulliCentered_le_inv hq₀ hq₁ (mask ij)) hmid
        (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
        (inv_nonneg.mpr hq₀.le)
    have hV₃_le : ∑ ij : Fin n₁ × Fin n₂, ∫ mask, S₃ ij mask ^ 2 ∂μ ≤ V := by
      have hterm (ij : Fin n₁ × Fin n₂) : ∫ mask, S₃ ij mask ^ 2 ∂μ =
          Matrix.diagonal (fun _ : Fin 1 ↦
            (q⁻¹ - 1) * (P_U a ij.1 * Z ij.1 ij.2 * P_V ij.2 b) ^ 2) := by
        have hpw (mask : Fin n₁ × Fin n₂ → Bool) :
            S₃ ij mask ^ 2 = (bernoulliCentered q (mask ij) ^ 2) •
              Matrix.diagonal (fun _ : Fin 1 ↦ (P_U a ij.1 * Z ij.1 ij.2 * P_V ij.2 b) ^ 2) := by
          ext r s; fin_cases r; fin_cases s
          simp [S₃, sq, Matrix.mul_apply]; ring
        simp_rw [hpw, integral_smul_const]
        rw [show (∫ mask, bernoulliCentered q (mask ij) ^ 2 ∂μ) = q⁻¹ - 1 from
          integral_bernoulliCentered_sq_eq hq₀ hq₁ ij]
        ext r s; fin_cases r; fin_cases s; simp
      have hdiag : ∑ ij : Fin n₁ × Fin n₂, ∫ mask, S₃ ij mask ^ 2 ∂μ =
          Matrix.diagonal (fun _ : Fin 1 ↦ ∑ ij : Fin n₁ × Fin n₂,
            (q⁻¹ - 1) * (P_U a ij.1 * Z ij.1 ij.2 * P_V ij.2 b) ^ 2) := by
        simp_rw [hterm]
        ext r s; fin_cases r; fin_cases s; simp [Matrix.sum_apply]
      rw [hdiag]
      refine matrix_le_diagonal_of_forall fun _ ↦ le_trans ?_
        (le_max_right (max (B_col ^ 2 * B_u ^ 2 / q) (B_row ^ 2 * B_v ^ 2 / q))
          (B_inf ^ 2 * B_u * B_v / q))
      have hsum_le : ∑ ij : Fin n₁ × Fin n₂,
            (q⁻¹ - 1) * (P_U a ij.1 * Z ij.1 ij.2 * P_V ij.2 b) ^ 2 ≤
          ∑ ij : Fin n₁ × Fin n₂, q⁻¹ * (B_inf ^ 2 * (P_U a ij.1 ^ 2 * P_V ij.2 b ^ 2)) := by
        refine Finset.sum_le_sum fun ij _ ↦ ?_
        have hZsq : Z ij.1 ij.2 ^ 2 ≤ B_inf ^ 2 := by
          rw [← sq_abs (Z ij.1 ij.2)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hinf ij.1 ij.2) 2
        have hterm_le : (P_U a ij.1 * Z ij.1 ij.2 * P_V ij.2 b) ^ 2 ≤
            B_inf ^ 2 * (P_U a ij.1 ^ 2 * P_V ij.2 b ^ 2) := by
          calc (P_U a ij.1 * Z ij.1 ij.2 * P_V ij.2 b) ^ 2
              = Z ij.1 ij.2 ^ 2 * (P_U a ij.1 ^ 2 * P_V ij.2 b ^ 2) := by ring
            _ ≤ B_inf ^ 2 * (P_U a ij.1 ^ 2 * P_V ij.2 b ^ 2) :=
                mul_le_mul_of_nonneg_right hZsq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        exact mul_le_mul hqle hterm_le (sq_nonneg _) (inv_nonneg.mpr hq₀.le)
      refine hsum_le.trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
      have hprod : ∑ i : Fin n₁, ∑ j : Fin n₂, P_U a i ^ 2 * P_V j b ^ 2 =
          P_U a a * P_V b b := by
        simp_rw [← Finset.mul_sum, proj_diag_eq_sum_sq_col P_V hPV_symm hPV_idem b,
          ← Finset.sum_mul, proj_diag_eq_sum_sq P_U hPU_symm hPU_idem a]
      rw [hprod]
      have hPU_nn := proj_diag_nonneg P_U hPU_symm hPU_idem a
      have hPV_nn := proj_diag_nonneg P_V hPV_symm hPV_idem b
      rw [div_eq_mul_inv, mul_comm (B_inf ^ 2 * B_u * B_v) q⁻¹, mul_assoc (B_inf ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul hPU_diag hPV_diag hPV_nn hBu_nn) (sq_nonneg B_inf))
        (inv_nonneg.mpr hq₀.le)
    have hmb := Matrix.matrix_bernstein_norm hS₃_ind hS₃_meas hM_nn hS₃_symm hS₃_mean hS₃_bdd
      hV₃_le ht
    simpa only [hsum₃, Fintype.card_fin, Nat.cast_one, mul_one, hVnorm] using hmb
  have hsub : {mask | 3 * t ≤ |T_op (H mask) a b|} ⊆
      ({mask | t ≤ |(P_U * H mask) a b|} ∪ {mask | t ≤ |(H mask * P_V) a b|}) ∪
        {mask | t ≤ |(P_U * H mask * P_V) a b|} := by
    intro mask hmask
    rw [Set.mem_ofPred_eq] at hmask
    have htri : |T_op (H mask) a b| ≤
        |(P_U * H mask) a b| + |(H mask * P_V) a b| + |(P_U * H mask * P_V) a b| := by
      simp only [T_op, Matrix.add_apply, sub_eq_add_neg]
      calc |(P_U * H mask) a b + (H mask * P_V) a b + -(P_U * H mask * P_V) a b|
          ≤ |(P_U * H mask) a b + (H mask * P_V) a b| + |-(P_U * H mask * P_V) a b| :=
            abs_add_le _ _
        _ ≤ (|(P_U * H mask) a b| + |(H mask * P_V) a b|) + |(P_U * H mask * P_V) a b| :=
            add_le_add (abs_add_le _ _) (abs_neg _).le
    have hsum3 : 3 * t ≤
        |(P_U * H mask) a b| + |(H mask * P_V) a b| + |(P_U * H mask * P_V) a b| :=
      hmask.trans htri
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith
  have hunion : μ.real {mask | 3 * t ≤ |T_op (H mask) a b|} ≤
      μ.real {mask | t ≤ |(P_U * H mask) a b|} +
        μ.real {mask | t ≤ |(H mask * P_V) a b|} +
        μ.real {mask | t ≤ |(P_U * H mask * P_V) a b|} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl))
  linarith

end Concentration

section Witness

/-- **Non-vacuity witness on `Fin 2 × Fin 2`** for all five Bernoulli matrix concentration
inequalities: with rank-one projectors `P_U = P_V = E_{0,0}`, `Z = E_{0,0}`, `q = 1 / 2`, and
`t = 1 / 4`, every hypothesis of Theorems 1–5 holds jointly, every tail probability is at least
`1 / 2` (from the event `mask (0, 0) = false`), and every concentration upper bound holds. -/
private theorem bernoulli_matrix_concentration_witness_fin_two :
    let q : ℝ := 1 / 2
    let P_U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
    let P_V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
    let T_op : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun H ↦ P_U * H + H * P_V - P_U * H * P_V
    let μ := bernoulliMaskMeasure 2 2 q (by norm_num) (by norm_num)
    let t : ℝ := 1 / 4
    P_Uᵀ = P_U ∧ P_U * P_U = P_U ∧ P_Vᵀ = P_V ∧ P_V * P_V = P_V ∧
      (1 / 2 : ℝ) ≤ μ.real {mask | ∃ H : Matrix (Fin 2) (Fin 2) ℝ,
        t * Matrix.matrixFrobNorm H <
          Matrix.matrixFrobNorm
            (T_op H - q⁻¹ • T_op (Matrix.of fun i j ↦ if mask (i, j) then T_op H i j else 0))} ∧
      μ.real {mask | ∃ H : Matrix (Fin 2) (Fin 2) ℝ,
        t * Matrix.matrixFrobNorm H <
          Matrix.matrixFrobNorm
            (T_op H - q⁻¹ • T_op (Matrix.of fun i j ↦ if mask (i, j) then T_op H i j else 0))} ≤
        2 * ((2 * 2 : ℕ) : ℝ) *
          Real.exp (-(t ^ 2 / 2) / (2 / q + (2 / q) * t / 3)) ∧
      (1 / 2 : ℝ) ≤ μ.real
        {mask | t ≤ ‖Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0‖} ∧
      μ.real {mask | t ≤ ‖Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0‖} ≤
        ((2 : ℝ) + (2 : ℝ)) *
          Real.exp (-(t ^ 2 / 2) / (max (1 ^ 2 / q) (1 ^ 2 / q) + (1 / q) * t / 3)) ∧
      (1 / 2 : ℝ) ≤ μ.real {mask | t ≤ Real.sqrt (∑ k : Fin 2,
        (((Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0) * P_V) 0 k) ^ 2)} ∧
      μ.real {mask | t ≤ Real.sqrt (∑ k : Fin 2,
        (((Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0) * P_V) 0 k) ^ 2)} ≤
        (1 + (2 : ℝ)) *
          Real.exp (-(t ^ 2 / 2) / ((1 ^ 2 * 1 / q) + (1 * Real.sqrt 1 / q) * t / 3)) ∧
      (1 / 2 : ℝ) ≤ μ.real {mask | t ≤ Real.sqrt (∑ k : Fin 2,
        ((P_U * (Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0)) k 0) ^ 2)} ∧
      μ.real {mask | t ≤ Real.sqrt (∑ k : Fin 2,
        ((P_U * (Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0)) k 0) ^ 2)} ≤
        (1 + (2 : ℝ)) *
          Real.exp (-(t ^ 2 / 2) / ((1 ^ 2 * 1 / q) + (1 * Real.sqrt 1 / q) * t / 3)) ∧
      (1 / 2 : ℝ) ≤ μ.real {mask | 3 * t ≤
        |T_op (Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0) 0 0|} ∧
      μ.real {mask | 3 * t ≤
        |T_op (Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0) 0 0|} ≤
        6 * Real.exp (-(t ^ 2 / 2) /
          (max (max (1 ^ 2 * 1 ^ 2 / q) (1 ^ 2 * 1 ^ 2 / q)) (1 ^ 2 * 1 * 1 / q) +
            max (1 * 1 / q) (1 * 1 / q) * t / 3)) := by
  intro q P_U P_V Z T_op μ t
  have hPU_symm : P_Uᵀ = P_U := by ext i j; fin_cases i <;> fin_cases j <;> simp [P_U]
  have hPU_idem : P_U * P_U = P_U := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P_U, Matrix.mul_apply, Fin.sum_univ_two]
  have hPV_symm : P_Vᵀ = P_V := hPU_symm
  have hPV_idem : P_V * P_V = P_V := hPU_idem
  have hBop : ∀ i j : Fin 2, P_U i i + P_V j j ≤ (2 : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [P_U, P_V]
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, Z i j ^ 2 ≤ (1 : ℝ) ^ 2 := fun i ↦ by
    fin_cases i <;> norm_num [Fin.sum_univ_two, Z]
  have hcol : ∀ j : Fin 2, ∑ i : Fin 2, Z i j ^ 2 ≤ (1 : ℝ) ^ 2 := fun j ↦ by
    fin_cases j <;> norm_num [Fin.sum_univ_two, Z]
  have hinf : ∀ i j : Fin 2, |Z i j| ≤ (1 : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [Z]
  have hPu : ∀ i : Fin 2, |P_U 0 i| ≤ (1 : ℝ) := fun i ↦ by fin_cases i <;> norm_num [P_U]
  have hPv : ∀ j : Fin 2, |P_V j 0| ≤ (1 : ℝ) := fun j ↦ by fin_cases j <;> norm_num [P_V]
  have hPu_diag : ∀ i : Fin 2, P_U i i ≤ (1 : ℝ) := fun i ↦ by fin_cases i <;> norm_num [P_U]
  have hPv_diag : ∀ j : Fin 2, P_V j j ≤ (1 : ℝ) := fun j ↦ by fin_cases j <;> norm_num [P_V]
  let E : Set (Fin 2 × Fin 2 → Bool) := {mask | mask (0, 0) = false}
  have hE_prob : μ.real E = 1 / 2 := by
    let pI : unitInterval := ⟨q, ⟨by norm_num, by norm_num⟩⟩
    have mp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin 2 × Fin 2 ↦ ProbabilityTheory.bernoulliMeasure true false pI) (0, 0)
    have hmap : μ.real E = (ProbabilityTheory.bernoulliMeasure true false pI).real {false} := by
      simp only [μ, bernoulliMaskMeasure_def, measureReal_def,
        show E = Function.eval (0, 0) ⁻¹' ({false} : Set Bool) from rfl]
      exact congrArg ENNReal.toReal
        (mp.measure_preimage (MeasurableSet.singleton false).nullMeasurableSet)
    rw [hmap, ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem pI
      (MeasurableSet.singleton false) (by simp) (by simp)]
    norm_num [pI, q]
  have hE_zero (mask : Fin 2 × Fin 2 → Bool) (hm : mask ∈ E) :
      (Matrix.of fun i j : Fin 2 ↦ if mask (i, j) then Z i j else 0) = 0 := by
    have hm0 : mask (0, 0) = false := hm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z, hm0]
  have hT_Z : T_op Z = Z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T_op, P_U, P_V, Z]
  have hZ_frob : Matrix.matrixFrobNorm Z = 1 := by
    rw [Matrix.matrixFrobNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Z]
  have hZ_op : ‖Z‖ = 1 := by
    refine le_antisymm ((Matrix.l2_opNorm_le_matrixFrobNorm Z).trans_eq hZ_frob) ?_
    simpa [Z] using Matrix.norm_apply_le_l2_opNorm Z 0 0
  have hE1 : E ⊆ {mask | ∃ H : Matrix (Fin 2) (Fin 2) ℝ,
      t * Matrix.matrixFrobNorm H <
        Matrix.matrixFrobNorm
          (T_op H - q⁻¹ • T_op (Matrix.of fun i j ↦ if mask (i, j) then T_op H i j else 0))} :=
    fun mask hm ↦ ⟨Z, by
      rw [hT_Z, hE_zero mask hm]
      simp only [T_op, Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_zero, smul_zero,
        hZ_frob, mul_one]
      norm_num [t]⟩
  have hE2 : E ⊆ {mask | t ≤
      ‖Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0‖} := fun mask hm ↦ by
    simp only [Set.mem_ofPred_eq, hE_zero mask hm, smul_zero, sub_zero, hZ_op]
    norm_num [t]
  have hE3 : E ⊆ {mask | t ≤ Real.sqrt (∑ k : Fin 2,
      (((Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0) * P_V) 0 k) ^ 2)} :=
    fun mask hm ↦ by
      simp only [Set.mem_ofPred_eq, hE_zero mask hm, smul_zero, sub_zero]
      have hmul : (Z * P_V) = Z := hPU_idem
      rw [hmul, Fin.sum_univ_two]
      norm_num [Z, t]
  have hE4 : E ⊆ {mask | t ≤ Real.sqrt (∑ k : Fin 2,
      ((P_U * (Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0)) k 0) ^ 2)} :=
    fun mask hm ↦ by
      simp only [Set.mem_ofPred_eq, hE_zero mask hm, smul_zero, sub_zero]
      have hmul : (P_U * Z) = Z := hPU_idem
      rw [hmul, Fin.sum_univ_two]
      norm_num [Z, t]
  have hE5 : E ⊆ {mask | 3 * t ≤
      |T_op (Z - q⁻¹ • Matrix.of fun i j ↦ if mask (i, j) then Z i j else 0) 0 0|} :=
    fun mask hm ↦ by
      simp only [Set.mem_ofPred_eq, hE_zero mask hm, smul_zero, sub_zero, hT_Z]
      norm_num [Z, t]
  refine ⟨hPU_symm, hPU_idem, hPV_symm, hPV_idem,
    hE_prob.ge.trans (measureReal_mono hE1),
    tangentProjOp_bernoulli_concentration (by decide) (by decide) (by norm_num) (by norm_num)
      P_U hPU_symm hPU_idem P_V hPV_symm hPV_idem (by norm_num) (by norm_num) hBop,
    hE_prob.ge.trans (measureReal_mono hE2),
    bernoulli_entrywise_opNorm_concentration (by decide) (by decide) (by norm_num) (by norm_num) Z
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hrow hcol hinf,
    hE_prob.ge.trans (measureReal_mono hE3),
    bernoulli_row_proj_norm_concentration (by decide) (by decide) (by norm_num) (by norm_num) Z
      P_V hPV_symm hPV_idem 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hrow 0)
      hPv_diag (hinf 0),
    hE_prob.ge.trans (measureReal_mono hE4),
    bernoulli_col_proj_norm_concentration (by decide) (by decide) (by norm_num) (by norm_num) Z
      P_U hPU_symm hPU_idem 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hcol 0)
      hPu_diag (fun i ↦ hinf i 0),
    hE_prob.ge.trans (measureReal_mono hE5),
    bernoulli_tangent_entry_concentration (by decide) (by decide) (by norm_num) (by norm_num) Z
      P_U hPU_symm hPU_idem P_V hPV_symm hPV_idem 0 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (hrow 0) (hcol 0) hPu hPv (hPu_diag 0)
      (hPv_diag 0) hPu hPv hinf⟩

end Witness

end PaperLib.Optimization
