module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic

@[expose] public section

/-!
# Entrywise Eigenvector Perturbation Framework

This module formalizes the deterministic and leave-one-out entrywise (`ℓ_{2→∞}`) eigenvector
perturbation framework for real symmetric matrices `A = A⋆ + E`, where `A⋆` has low rank with
eigendecomposition `A⋆ = U⋆ Λ⋆ U⋆ᵀ` and eigengap `Δ⋆ > 0`.

## Main definitions
- `opNorm`, `frobNormSq`, `frobNorm`, `rowNorm`, `twoToInfNorm`: Euclidean operator, Frobenius,
  row-wise `ℓ₂`, and `ℓ_{2→∞}` matrix norms on real matrices.
- `IsOrthonormalCols`: predicate `Uᵀ * U = 1` for orthonormal-column matrices.
- `looPerturbation`, `looMatrix`, `looDiff`: leave-one-out perturbation obtained by zeroing
  row `m` and column `m` of `E`, and the corresponding leave-one-out matrix `A^{(m)}`.

## Main results
1. `davisKahan_subspace_perturbation`: Davis-Kahan `sin Θ` and Procrustes-aligned Frobenius and
   operator norm subspace perturbation bounds `‖U - U⋆ O‖_F ≤ √(2 r) ‖E‖_op / δ` and
   `‖U - U⋆ O‖_op ≤ √2 ‖E‖_op / δ`.
2. `leaveOneOut_proximity_bound`: deterministic leave-one-out proximity bound controlling
   `‖U^{(m)} O^{(m)} - U O‖_op`, `‖U^{(m)} O^{(m)} - U O‖_F`, and projector distance
   `‖U^{(m)} (U^{(m)})ᵀ - U Uᵀ‖_op` in terms of `‖(E U^{(m)})_m‖_2` and `‖E‖_op ‖U^{(m)}_m‖_2`.
3. `entrywise_firstOrder_expansion`, `entrywise_eigenvector_perturbation`, and
   `entrywise_eigenvector_perturbation_bootstrap`: first-order `ℓ_{2→∞}` expansion bounds for
   `‖U O - A U⋆ Λ⋆⁻¹‖_{2→∞}` and `‖U O - U⋆‖_{2→∞}`.
-/

namespace PaperLib.Analysis.Spectral.EntrywiseEigenvectorPerturbation

open scoped Matrix BigOperators RealInnerProductSpace

section Norms

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

/-- The Euclidean (`ℓ₂ → ℓ₂`) operator norm of a real matrix. -/
noncomputable def opNorm (A : Matrix ι κ ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap‖

/-- The squared Frobenius norm of a real matrix. -/
def frobNormSq (A : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, (A i j) ^ 2

/-- The Frobenius norm of a real matrix. -/
noncomputable def frobNorm (A : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- The Euclidean (`ℓ₂`) norm of the `i`-th row of a real matrix. -/
noncomputable def rowNorm (A : Matrix ι κ ℝ) (i : ι) : ℝ :=
  Real.sqrt (∑ j : κ, (A i j) ^ 2)

/-- The `ℓ_{2→∞}` norm (maximum row Euclidean norm) of a real matrix. -/
noncomputable def twoToInfNorm (A : Matrix ι κ ℝ) : ℝ :=
  ⨆ i : ι, rowNorm A i

/-- Predicate asserting that the columns of `U` are orthonormal (`Uᵀ * U = 1`). -/
def IsOrthonormalCols (U : Matrix ι κ ℝ) : Prop :=
  Uᵀ * U = 1

omit [DecidableEq ι] in
lemma opNorm_nonneg (A : Matrix ι κ ℝ) : 0 ≤ opNorm A :=
  norm_nonneg _

omit [DecidableEq ι] in
lemma opNorm_zero : opNorm (0 : Matrix ι κ ℝ) = 0 := by
  simp [opNorm]

omit [DecidableEq ι] in
lemma opNorm_neg (A : Matrix ι κ ℝ) : opNorm (-A) = opNorm A := by
  simp [opNorm]

omit [DecidableEq ι] in
lemma opNorm_add_le (A B : Matrix ι κ ℝ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  simpa [opNorm, map_add] using
    norm_add_le (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
      (Matrix.toEuclideanLin (𝕜 := ℝ) B).toContinuousLinearMap

omit [DecidableEq ι] in
lemma opNorm_sub_le (A B : Matrix ι κ ℝ) : opNorm (A - B) ≤ opNorm A + opNorm B := by
  rw [sub_eq_add_neg]
  exact (opNorm_add_le A (-B)).trans_eq (by rw [opNorm_neg])

omit [DecidableEq ι] in
lemma norm_toEuclideanLin_le_opNorm (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ‖Matrix.toEuclideanLin (𝕜 := ℝ) A x‖ ≤ opNorm A * ‖x‖ := by
  exact (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap.le_opNorm x

omit [DecidableEq ι] in
lemma opNorm_le_iff (A : Matrix ι κ ℝ) {c : ℝ} (hc : 0 ≤ c) :
    opNorm A ≤ c ↔ ∀ x : EuclideanSpace ℝ κ, ‖Matrix.toEuclideanLin (𝕜 := ℝ) A x‖ ≤ c * ‖x‖ := by
  exact ContinuousLinearMap.opNorm_le_iff hc

omit [DecidableEq ι] in
lemma opNorm_mul_le (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  classical
  rw [opNorm_le_iff _ (mul_nonneg (opNorm_nonneg A) (opNorm_nonneg B))]
  intro x
  have hAB : Matrix.toEuclideanLin (𝕜 := ℝ) (A * B) x =
      Matrix.toEuclideanLin (𝕜 := ℝ) A (Matrix.toEuclideanLin (𝕜 := ℝ) B x) := by
    simp [Matrix.toEuclideanLin]
  rw [hAB]
  calc
    ‖Matrix.toEuclideanLin (𝕜 := ℝ) A (Matrix.toEuclideanLin (𝕜 := ℝ) B x)‖
        ≤ opNorm A * ‖Matrix.toEuclideanLin (𝕜 := ℝ) B x‖ :=
      norm_toEuclideanLin_le_opNorm A _
    _ ≤ opNorm A * (opNorm B * ‖x‖) :=
      mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_opNorm B x) (opNorm_nonneg A)
    _ = opNorm A * opNorm B * ‖x‖ := by ring

lemma opNorm_transpose (A : Matrix ι κ ℝ) : opNorm Aᵀ = opNorm A := by
  have inner_eq : ∀ (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ),
      ⟪y, Matrix.toEuclideanLin (𝕜 := ℝ) Aᵀ x⟫ = ⟪Matrix.toEuclideanLin (𝕜 := ℝ) A y, x⟫ := by
    intro x y
    have hL : ⟪y, Matrix.toEuclideanLin (𝕜 := ℝ) Aᵀ x⟫ =
        ∑ j : κ, ∑ i : ι, A i j * x i * y j := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
    have hR : ⟪Matrix.toEuclideanLin (𝕜 := ℝ) A y, x⟫ =
        ∑ i : ι, ∑ j : κ, x i * (A i j * y j) := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  apply le_antisymm
  · rw [opNorm_le_iff Aᵀ (opNorm_nonneg A)]
    intro x
    set y := Matrix.toEuclideanLin (𝕜 := ℝ) Aᵀ x
    have hsq : ‖y‖ ^ 2 ≤ (opNorm A * ‖y‖) * ‖x‖ := by
      calc ‖y‖ ^ 2 = ⟪y, y⟫ := (real_inner_self_eq_norm_sq y).symm
        _ = ⟪Matrix.toEuclideanLin (𝕜 := ℝ) A y, x⟫ := inner_eq x y
        _ ≤ ‖Matrix.toEuclideanLin (𝕜 := ℝ) A y‖ * ‖x‖ := real_inner_le_norm _ _
        _ ≤ (opNorm A * ‖y‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le_opNorm A y) (norm_nonneg x)
    by_cases hy : ‖y‖ = 0
    · rw [hy]; exact mul_nonneg (opNorm_nonneg A) (norm_nonneg x)
    · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
      nlinarith
  · rw [opNorm_le_iff A (opNorm_nonneg Aᵀ)]
    intro y
    set x := Matrix.toEuclideanLin (𝕜 := ℝ) A y
    have hsq : ‖x‖ ^ 2 ≤ ‖y‖ * (opNorm Aᵀ * ‖x‖) := by
      calc ‖x‖ ^ 2 = ⟪x, x⟫ := (real_inner_self_eq_norm_sq x).symm
        _ = ⟪y, Matrix.toEuclideanLin (𝕜 := ℝ) Aᵀ x⟫ := (inner_eq x y).symm
        _ ≤ ‖y‖ * ‖Matrix.toEuclideanLin (𝕜 := ℝ) Aᵀ x‖ := real_inner_le_norm _ _
        _ ≤ ‖y‖ * (opNorm Aᵀ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_opNorm Aᵀ x) (norm_nonneg y)
    by_cases hx : ‖x‖ = 0
    · rw [hx]; exact mul_nonneg (opNorm_nonneg Aᵀ) (norm_nonneg y)
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      nlinarith

omit [DecidableEq ι] [DecidableEq κ] in
lemma frobNormSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] [DecidableEq κ] in
lemma frobNorm_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

omit [DecidableEq ι] [DecidableEq κ] in
lemma frobNorm_sq (A : Matrix ι κ ℝ) : (frobNorm A) ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

omit [DecidableEq ι] [DecidableEq κ] in
lemma frobNormSq_eq_trace_transpose_mul (A : Matrix ι κ ℝ) :
    frobNormSq A = (Aᵀ * A).trace := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    sq]
  exact Finset.sum_comm

omit [DecidableEq ι] [DecidableEq κ] in
lemma frobNormSq_transpose (A : Matrix ι κ ℝ) : frobNormSq Aᵀ = frobNormSq A := by
  simpa [frobNormSq] using Finset.sum_comm

omit [DecidableEq ι] [DecidableEq κ] in
lemma frobNorm_transpose (A : Matrix ι κ ℝ) : frobNorm Aᵀ = frobNorm A := by
  rw [frobNorm, frobNorm, frobNormSq_transpose]

omit [DecidableEq ι] [DecidableEq κ] in
lemma frobNorm_neg (A : Matrix ι κ ℝ) : frobNorm (-A) = frobNorm A := by
  simp [frobNorm, frobNormSq]

omit [DecidableEq ι] [DecidableEq κ] in
lemma frobNorm_add_le (A B : Matrix ι κ ℝ) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hnorm (M : Matrix ι κ ℝ) :
      ‖(WithLp.toLp 2 (fun p : ι × κ => M p.1 p.2) : EuclideanSpace ℝ (ι × κ))‖ = frobNorm M := by
    rw [EuclideanSpace.norm_eq, frobNorm, frobNormSq, Fintype.sum_prod_type]
    simp [Real.norm_eq_abs, sq_abs]
  rw [← hnorm (A + B), ← hnorm A, ← hnorm B]
  exact norm_add_le
    (WithLp.toLp 2 (fun p : ι × κ => A p.1 p.2) : EuclideanSpace ℝ (ι × κ))
    (WithLp.toLp 2 (fun p : ι × κ => B p.1 p.2) : EuclideanSpace ℝ (ι × κ))

omit [DecidableEq ι] [DecidableEq κ] in
lemma frobNorm_sub_le (A B : Matrix ι κ ℝ) : frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg]
  exact (frobNorm_add_le A (-B)).trans_eq (by rw [frobNorm_neg])

omit [DecidableEq ι] in
lemma opNorm_le_frobNorm (A : Matrix ι κ ℝ) : opNorm A ≤ frobNorm A := by
  classical
  rw [opNorm_le_iff A (frobNorm_nonneg A)]
  intro x
  have hsq : ‖Matrix.toEuclideanLin (𝕜 := ℝ) A x‖ ^ 2 ≤ (frobNorm A * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, frobNorm_sq, frobNormSq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (𝕜 := ℝ) A x),
    mul_nonneg (frobNorm_nonneg A) (norm_nonneg x)]

omit [DecidableEq ι] [DecidableEq μ] in
lemma frobNorm_mul_le_opNorm_mul_frobNorm (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    frobNorm (A * B) ≤ opNorm A * frobNorm B := by
  classical
  rw [frobNorm, frobNorm]
  calc
    Real.sqrt (frobNormSq (A * B))
        ≤ Real.sqrt ((opNorm A) ^ 2 * frobNormSq B) := by
          apply Real.sqrt_le_sqrt
          have h1 : frobNormSq (A * B) = ∑ j : μ, ∑ i : ι, ((A * B) i j) ^ 2 := by
            rw [frobNormSq, Finset.sum_comm]
          have h2 : (opNorm A) ^ 2 * frobNormSq B =
              ∑ j : μ, (opNorm A) ^ 2 * ∑ k : κ, (B k j) ^ 2 := by
            rw [frobNormSq, Finset.sum_comm, Finset.mul_sum]
          rw [h1, h2]
          refine Finset.sum_le_sum fun j _ => ?_
          let x : EuclideanSpace ℝ κ := WithLp.toLp 2 (fun k => B k j)
          have hx : ‖x‖ ^ 2 = ∑ k : κ, (B k j) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [x, Real.norm_eq_abs, sq_abs]
          have hAx : ‖Matrix.toEuclideanLin (𝕜 := ℝ) A x‖ ^ 2 = ∑ i : ι, ((A * B) i j) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [x, Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.mulVec,
              dotProduct, Matrix.mul_apply]
          rw [← hAx, ← hx]
          have hle := norm_toEuclideanLin_le_opNorm A x
          calc
            ‖Matrix.toEuclideanLin (𝕜 := ℝ) A x‖ ^ 2
                ≤ (opNorm A * ‖x‖) ^ 2 := by gcongr
            _ = (opNorm A) ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _
    _ = opNorm A * Real.sqrt (frobNormSq B) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (opNorm_nonneg A)]

omit [DecidableEq ι] [DecidableEq κ] in
lemma frobNorm_mul_le_frobNorm_mul_opNorm (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    frobNorm (A * B) ≤ frobNorm A * opNorm B := by
  classical
  calc
    frobNorm (A * B) = frobNorm ((A * B)ᵀ) := (frobNorm_transpose _).symm
    _ = frobNorm (Bᵀ * Aᵀ) := by rw [Matrix.transpose_mul]
    _ ≤ opNorm Bᵀ * frobNorm Aᵀ := frobNorm_mul_le_opNorm_mul_frobNorm Bᵀ Aᵀ
    _ = frobNorm A * opNorm B := by rw [opNorm_transpose, frobNorm_transpose, mul_comm]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma rowNorm_nonneg (A : Matrix ι κ ℝ) (i : ι) : 0 ≤ rowNorm A i :=
  Real.sqrt_nonneg _

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma rowNorm_neg (A : Matrix ι κ ℝ) (i : ι) : rowNorm (-A) i = rowNorm A i := by
  simp [rowNorm]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma rowNorm_add_le (A B : Matrix ι κ ℝ) (i : ι) :
    rowNorm (A + B) i ≤ rowNorm A i + rowNorm B i := by
  have h : ∀ M : Matrix ι κ ℝ, rowNorm M i = ‖(WithLp.toLp 2 (M i) : EuclideanSpace ℝ κ)‖ := by
    intro M
    rw [rowNorm, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [h (A + B), h A, h B]
  have hadd : (WithLp.toLp 2 ((A + B) i) : EuclideanSpace ℝ κ) =
      WithLp.toLp 2 (A i) + WithLp.toLp 2 (B i) := by
    ext j
    rfl
  rw [hadd]
  exact norm_add_le _ _

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma rowNorm_sub_le (A B : Matrix ι κ ℝ) (i : ι) :
    rowNorm (A - B) i ≤ rowNorm A i + rowNorm B i := by
  have h : ∀ M : Matrix ι κ ℝ, rowNorm M i = ‖(WithLp.toLp 2 (M i) : EuclideanSpace ℝ κ)‖ := by
    intro M
    rw [rowNorm, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [h (A - B), h A, h B]
  have hsub : (WithLp.toLp 2 ((A - B) i) : EuclideanSpace ℝ κ) =
      WithLp.toLp 2 (A i) - WithLp.toLp 2 (B i) := by
    ext j
    rfl
  rw [hsub]
  exact norm_sub_le _ _

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma rowNorm_le_twoToInfNorm [Finite ι] (A : Matrix ι κ ℝ) (i : ι) :
    rowNorm A i ≤ twoToInfNorm A :=
  le_ciSup (Set.finite_range _).bddAbove i

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma twoToInfNorm_nonneg (A : Matrix ι κ ℝ) : 0 ≤ twoToInfNorm A :=
  Real.iSup_nonneg fun _ => Real.sqrt_nonneg _

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma twoToInfNorm_le_iff [Finite ι] (A : Matrix ι κ ℝ) {c : ℝ} (hc : 0 ≤ c) :
    twoToInfNorm A ≤ c ↔ ∀ i : ι, rowNorm A i ≤ c :=
  ⟨fun h i => (rowNorm_le_twoToInfNorm A i).trans h, fun h => Real.iSup_le h hc⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma twoToInfNorm_add_le [Finite ι] (A B : Matrix ι κ ℝ) :
    twoToInfNorm (A + B) ≤ twoToInfNorm A + twoToInfNorm B := by
  classical
  have := Fintype.ofFinite ι
  rw [twoToInfNorm_le_iff _ (add_nonneg (twoToInfNorm_nonneg A) (twoToInfNorm_nonneg B))]
  intro i
  exact (rowNorm_add_le A B i).trans
    (add_le_add (rowNorm_le_twoToInfNorm A i) (rowNorm_le_twoToInfNorm B i))

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma twoToInfNorm_neg (A : Matrix ι κ ℝ) : twoToInfNorm (-A) = twoToInfNorm A := by
  simp [twoToInfNorm, rowNorm]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma twoToInfNorm_sub_le [Finite ι] (A B : Matrix ι κ ℝ) :
    twoToInfNorm (A - B) ≤ twoToInfNorm A + twoToInfNorm B := by
  rw [sub_eq_add_neg]
  exact (twoToInfNorm_add_le A (-B)).trans_eq (by rw [twoToInfNorm_neg])

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma rowNorm_mul_le_rowNorm_mul_opNorm (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) (i : ι) :
    rowNorm (A * B) i ≤ rowNorm A i * opNorm B := by
  classical
  let x : EuclideanSpace ℝ κ := WithLp.toLp 2 (A i)
  have hx : ‖x‖ = rowNorm A i := by
    rw [EuclideanSpace.norm_eq, rowNorm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [x, Real.norm_eq_abs]
  have hy : ‖Matrix.toEuclideanLin (𝕜 := ℝ) Bᵀ x‖ = rowNorm (A * B) i := by
    rw [EuclideanSpace.norm_eq, rowNorm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (Matrix.toEuclideanLin (𝕜 := ℝ) Bᵀ x) k = (A * B) i k := by
      simp [x, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
    rw [hk, Real.norm_eq_abs, sq_abs]
  calc
    rowNorm (A * B) i = ‖Matrix.toEuclideanLin (𝕜 := ℝ) Bᵀ x‖ := hy.symm
    _ ≤ opNorm Bᵀ * ‖x‖ := norm_toEuclideanLin_le_opNorm Bᵀ x
    _ = rowNorm A i * opNorm B := by rw [opNorm_transpose, hx, mul_comm]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma twoToInfNorm_mul_le [Finite ι] (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    twoToInfNorm (A * B) ≤ twoToInfNorm A * opNorm B := by
  classical
  have := Fintype.ofFinite ι
  rw [twoToInfNorm_le_iff _ (mul_nonneg (twoToInfNorm_nonneg A) (opNorm_nonneg B))]
  intro i
  exact (rowNorm_mul_le_rowNorm_mul_opNorm A B i).trans
    (mul_le_mul_of_nonneg_right (rowNorm_le_twoToInfNorm A i) (opNorm_nonneg B))

omit [DecidableEq ι] in
lemma rowNorm_le_opNorm (A : Matrix ι κ ℝ) (i : ι) : rowNorm A i ≤ opNorm A := by
  classical
  have h1 : rowNorm (1 : Matrix ι ι ℝ) i = 1 := by
    rw [rowNorm]
    have hsum : ∑ j : ι, ((1 : Matrix ι ι ℝ) i j) ^ 2 = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, Real.sqrt_one]
  simpa [h1] using rowNorm_mul_le_rowNorm_mul_opNorm (1 : Matrix ι ι ℝ) A i

lemma opNorm_diagonal_le (d : κ → ℝ) {c : ℝ} (hc : 0 ≤ c) (hd : ∀ j, |d j| ≤ c) :
    opNorm (Matrix.diagonal d) ≤ c := by
  rw [opNorm_le_iff _ hc]
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))]
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      Matrix.mulVec_diagonal,
    Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [abs_le.mp (hd j)]) (sq_nonneg _)

omit [DecidableEq ι] in
lemma opNorm_le_one_of_isOrthonormalCols {U : Matrix ι κ ℝ} (hU : IsOrthonormalCols U) :
    opNorm U ≤ 1 := by
  classical
  rw [opNorm_le_iff U zero_le_one]
  intro x
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanLin (𝕜 := ℝ) U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct]
    calc
      ∑ i : ι, (∑ j : κ, U i j * x j) ^ 2
          = ∑ i : ι, ∑ j : κ, ∑ k : κ, (U i j * U i k) * (x j * x k) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = ∑ j : κ, ∑ k : κ, (∑ i : ι, U i j * U i k) * (x j * x k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ j : κ, ∑ k : κ, (Uᵀ * U) j k * (x j * x k) := by
            simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ j : κ, ∑ k : κ, (1 : Matrix κ κ ℝ) j k * (x j * x k) := by
            rw [hU]
      _ = ∑ j : κ, x j ^ 2 := by
            simp [Matrix.one_apply, sq]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (𝕜 := ℝ) U x), norm_nonneg x]

omit [DecidableEq ι] in
lemma frobNormSq_of_isOrthonormalCols {U : Matrix ι κ ℝ} (hU : IsOrthonormalCols U) :
    frobNormSq U = Fintype.card κ := by
  classical
  rw [frobNormSq_eq_trace_transpose_mul, hU, Matrix.trace_one]

omit [DecidableEq ι] in
lemma frobNorm_of_isOrthonormalCols {U : Matrix ι κ ℝ} (hU : IsOrthonormalCols U) :
    frobNorm U = Real.sqrt (Fintype.card κ) := by
  rw [frobNorm, frobNormSq_of_isOrthonormalCols hU]

lemma opNorm_proj_compl_le_one {U : Matrix ι κ ℝ} (hU : IsOrthonormalCols U) :
    opNorm (1 - U * Uᵀ) ≤ 1 := by
  rw [opNorm_le_iff _ zero_le_one]
  intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [sq, Matrix.toEuclideanLin]
  change ((1 - U * Uᵀ) *ᵥ WithLp.ofLp x) ⬝ᵥ ((1 - U * Uᵀ) *ᵥ WithLp.ofLp x) ≤
    WithLp.ofLp x ⬝ᵥ WithLp.ofLp x
  have hP : (1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Uᵀ, hU, Matrix.one_mul, sub_self, sub_zero]
  set v : ι → ℝ := WithLp.ofLp x
  calc
    ((1 - U * Uᵀ) *ᵥ v) ⬝ᵥ ((1 - U * Uᵀ) *ᵥ v)
      = v ⬝ᵥ ((1 - U * Uᵀ)ᵀ *ᵥ ((1 - U * Uᵀ) *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    _ = v ⬝ᵥ (((1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ)) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]
    _ = v ⬝ᵥ ((1 - U * Uᵀ) *ᵥ v) := by rw [hP]
    _ = v ⬝ᵥ v - v ⬝ᵥ ((U * Uᵀ) *ᵥ v) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    _ = v ⬝ᵥ v - (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ ≤ v ⬝ᵥ v := by
          have hnn : 0 ≤ (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) :=
            Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          linarith

lemma isOrthonormalCols_of_mem_orthogonalGroup {O : Matrix κ κ ℝ}
    (hO : O ∈ Matrix.orthogonalGroup κ ℝ) : IsOrthonormalCols O := by
  rwa [Matrix.mem_orthogonalGroup_iff'] at hO

lemma opNorm_le_one_of_mem_orthogonalGroup {O : Matrix κ κ ℝ}
    (hO : O ∈ Matrix.orthogonalGroup κ ℝ) : opNorm O ≤ 1 :=
  opNorm_le_one_of_isOrthonormalCols (isOrthonormalCols_of_mem_orthogonalGroup hO)

lemma transpose_mem_orthogonalGroup {O : Matrix κ κ ℝ}
    (hO : O ∈ Matrix.orthogonalGroup κ ℝ) : Oᵀ ∈ Matrix.orthogonalGroup κ ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  rwa [Matrix.mem_orthogonalGroup_iff'] at hO

omit [Fintype ι] [DecidableEq ι] in
lemma rowNorm_mul_orthogonal (A : Matrix ι κ ℝ) {O : Matrix κ κ ℝ}
    (hO : O ∈ Matrix.orthogonalGroup κ ℝ) (i : ι) :
    rowNorm (A * O) i = rowNorm A i := by
  classical
  apply le_antisymm
  · calc
      rowNorm (A * O) i ≤ rowNorm A i * opNorm O := rowNorm_mul_le_rowNorm_mul_opNorm A O i
      _ ≤ rowNorm A i * 1 :=
        mul_le_mul_of_nonneg_left (opNorm_le_one_of_mem_orthogonalGroup hO) (Real.sqrt_nonneg _)
      _ = rowNorm A i := mul_one _
  · have hOOt : O * Oᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hO
    calc
      rowNorm A i = rowNorm (A * O * Oᵀ) i := by rw [Matrix.mul_assoc, hOOt, Matrix.mul_one]
      _ ≤ rowNorm (A * O) i * opNorm Oᵀ := rowNorm_mul_le_rowNorm_mul_opNorm (A * O) Oᵀ i
      _ ≤ rowNorm (A * O) i * 1 :=
        mul_le_mul_of_nonneg_left
          (opNorm_le_one_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hO))
          (Real.sqrt_nonneg _)
      _ = rowNorm (A * O) i := mul_one _

omit [Fintype ι] [DecidableEq ι] in
lemma twoToInfNorm_mul_orthogonal (A : Matrix ι κ ℝ) {O : Matrix κ κ ℝ}
    (hO : O ∈ Matrix.orthogonalGroup κ ℝ) :
    twoToInfNorm (A * O) = twoToInfNorm A := by
  simp [twoToInfNorm, rowNorm_mul_orthogonal A hO]

omit [DecidableEq ι] in
lemma frobNorm_mul_orthogonal (A : Matrix ι κ ℝ) {O : Matrix κ κ ℝ}
    (hO : O ∈ Matrix.orthogonalGroup κ ℝ) :
    frobNorm (A * O) = frobNorm A := by
  classical
  have hOO : O * Oᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hO
  rw [frobNorm, frobNorm, frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul,
    Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hOO, Matrix.one_mul]

omit [DecidableEq ι] in
lemma opNorm_mul_orthogonal (A : Matrix ι κ ℝ) {O : Matrix κ κ ℝ}
    (hO : O ∈ Matrix.orthogonalGroup κ ℝ) :
    opNorm (A * O) = opNorm A := by
  classical
  apply le_antisymm
  · calc
      opNorm (A * O) ≤ opNorm A * opNorm O := opNorm_mul_le A O
      _ ≤ opNorm A * 1 :=
        mul_le_mul_of_nonneg_left (opNorm_le_one_of_mem_orthogonalGroup hO) (opNorm_nonneg A)
      _ = opNorm A := mul_one _
  · have hOOt : O * Oᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hO
    calc
      opNorm A = opNorm ((A * O) * Oᵀ) := by rw [Matrix.mul_assoc, hOOt, Matrix.mul_one]
      _ ≤ opNorm (A * O) * opNorm Oᵀ := opNorm_mul_le (A * O) Oᵀ
      _ ≤ opNorm (A * O) * 1 :=
        mul_le_mul_of_nonneg_left
          (opNorm_le_one_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hO))
          (opNorm_nonneg (A * O))
      _ = opNorm (A * O) := mul_one _

end Norms

section PolarAlignment

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The squared Frobenius `sin Θ` distance between two orthonormal-column matrices `U` and `U⋆`. -/
lemma frobNormSq_proj_compl_mul {U Ustar : Matrix ι κ ℝ}
    (hU : IsOrthonormalCols U) (hUstar : IsOrthonormalCols Ustar) :
    frobNormSq ((1 - Ustar * Ustarᵀ) * U) = (Fintype.card κ : ℝ) - frobNormSq (Ustarᵀ * U) := by
  rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul]
  have hP_trans : (1 - Ustar * Ustarᵀ)ᵀ = 1 - Ustar * Ustarᵀ := by
    simp [Matrix.transpose_sub, Matrix.transpose_mul]
  have hP_idem : (1 - Ustar * Ustarᵀ) * (1 - Ustar * Ustarᵀ) = 1 - Ustar * Ustarᵀ := by
    have h1 : Ustar * Ustarᵀ * (Ustar * Ustarᵀ) = Ustar * Ustarᵀ := by
      calc
        Ustar * Ustarᵀ * (Ustar * Ustarᵀ) = Ustar * (Ustarᵀ * Ustar) * Ustarᵀ := by
          simp [Matrix.mul_assoc]
        _ = Ustar * Ustarᵀ := by rw [hUstar, Matrix.mul_one]
    calc
      (1 - Ustar * Ustarᵀ) * (1 - Ustar * Ustarᵀ)
          = 1 - Ustar * Ustarᵀ - Ustar * Ustarᵀ + Ustar * Ustarᵀ * (Ustar * Ustarᵀ) := by
        noncomm_ring
      _ = 1 - Ustar * Ustarᵀ := by rw [h1]; abel
  have hprod :
      ((1 - Ustar * Ustarᵀ) * U)ᵀ * ((1 - Ustar * Ustarᵀ) * U) =
        1 - (Ustarᵀ * U)ᵀ * (Ustarᵀ * U) := by
    calc
      ((1 - Ustar * Ustarᵀ) * U)ᵀ * ((1 - Ustar * Ustarᵀ) * U)
          = Uᵀ * ((1 - Ustar * Ustarᵀ) * (1 - Ustar * Ustarᵀ)) * U := by
        rw [Matrix.transpose_mul, hP_trans]
        simp [Matrix.mul_assoc]
      _ = Uᵀ * (1 - Ustar * Ustarᵀ) * U := by rw [hP_idem]
      _ = Uᵀ * U - Uᵀ * Ustar * (Ustarᵀ * U) := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
        simp [Matrix.mul_assoc]
      _ = 1 - (Ustarᵀ * U)ᵀ * (Ustarᵀ * U) := by
        rw [hU, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hprod, Matrix.trace_sub, Matrix.trace_one]

/-- For any contraction `H : Matrix κ κ ℝ` (`opNorm H ≤ 1`), every eigenvalue of `Hᵀ * H` lies
in `[0, 1]`. -/
lemma eigenvalues_transpose_mul_self_mem_Icc (H : Matrix κ κ ℝ) (hH : opNorm H ≤ 1)
    (hHtH : (Hᵀ * H).IsHermitian) (j : κ) :
    0 ≤ hHtH.eigenvalues j ∧ hHtH.eigenvalues j ≤ 1 := by
  set v : EuclideanSpace ℝ κ := hHtH.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hHtH.eigenvectorBasis.orthonormal.1 j
  have hv_eig : Matrix.toEuclideanLin (𝕜 := ℝ) (Hᵀ * H) v = hHtH.eigenvalues j • v := by
    ext i
    simpa [Matrix.toEuclideanLin, Matrix.toLin_apply, v] using
      congrFun (hHtH.mulVec_eigenvectorBasis j) i
  have hquad : ⟪v, Matrix.toEuclideanLin (𝕜 := ℝ) (Hᵀ * H) v⟫ =
      ‖Matrix.toEuclideanLin (𝕜 := ℝ) H v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hmul : Matrix.toEuclideanLin (𝕜 := ℝ) (Hᵀ * H) v =
        Matrix.toEuclideanLin (𝕜 := ℝ) Hᴴ (Matrix.toEuclideanLin (𝕜 := ℝ) H v) := by
      simp [Matrix.toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hmul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have heig : hHtH.eigenvalues j = ‖Matrix.toEuclideanLin (𝕜 := ℝ) H v‖ ^ 2 := by
    have h1 : ⟪v, Matrix.toEuclideanLin (𝕜 := ℝ) (Hᵀ * H) v⟫ = hHtH.eigenvalues j := by
      rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    rw [← h1, hquad]
  have hle : ‖Matrix.toEuclideanLin (𝕜 := ℝ) H v‖ ≤ 1 := by
    calc
      ‖Matrix.toEuclideanLin (𝕜 := ℝ) H v‖ ≤ opNorm H * ‖v‖ :=
        norm_toEuclideanLin_le_opNorm H v
      _ = opNorm H := by rw [hv_norm, mul_one]
      _ ≤ 1 := hH
  rw [heig]
  exact ⟨sq_nonneg _, by nlinarith [norm_nonneg (Matrix.toEuclideanLin (𝕜 := ℝ) H v)]⟩

/-- Any orthonormal family of vectors indexed by a decidable subtype of `κ` in `EuclideanSpace ℝ κ`
extends to the columns of an orthogonal matrix `W ∈ O(κ)`. -/
lemma exists_orthogonal_col_extension (p : κ → Prop)
    (f : {j : κ // p j} → EuclideanSpace ℝ κ) (hf : Orthonormal ℝ f) :
    ∃ W ∈ Matrix.orthogonalGroup κ ℝ,
      ∀ j (hj : p j) (i : κ), W i j = f ⟨j, hj⟩ i := by
  classical
  let S : Submodule ℝ (EuclideanSpace ℝ κ) := Submodule.span ℝ (Set.range f)
  have hS : Module.finrank ℝ S = Fintype.card {j : κ // p j} :=
    finrank_span_eq_card hf.linearIndependent
  have hadd := Submodule.finrank_add_finrank_orthogonal S
  rw [finrank_euclideanSpace, hS] at hadd
  have hcard : Fintype.card {j : κ // ¬ p j} = Module.finrank ℝ Sᗮ := by
    have hcompl := Fintype.card_subtype_compl p
    have hle := Fintype.card_subtype_le p
    omega
  let b := stdOrthonormalBasis ℝ Sᗮ
  let e : {j : κ // ¬ p j} ≃ Fin (Module.finrank ℝ Sᗮ) :=
    Fintype.equivOfCardEq (by simp [hcard])
  let g : κ → EuclideanSpace ℝ κ := fun j =>
    if hj : p j then f ⟨j, hj⟩ else (b (e ⟨j, hj⟩) : EuclideanSpace ℝ κ)
  let W : Matrix κ κ ℝ := Matrix.of fun i j => g j i
  refine ⟨W, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext j k
    have hinner : ⟪g j, g k⟫ = if j = k then 1 else 0 := by
      by_cases hj : p j <;> by_cases hk : p k
      · simp only [g, hj, hk, dite_true]
        rw [orthonormal_iff_ite.mp hf ⟨j, hj⟩ ⟨k, hk⟩]
        simp
      · simp only [g, hj, hk, dite_true, dite_false]
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        rw [ite_eq_right hjk]
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self (f := f) ⟨j, hj⟩)) (b (e ⟨k, hk⟩)).2
      · simp only [g, hj, hk, dite_true, dite_false]
        have hjk : j ≠ k := fun h => hj (h ▸ hk)
        rw [ite_eq_right hjk]
        exact Submodule.inner_left_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self (f := f) ⟨k, hk⟩)) (b (e ⟨j, hj⟩)).2
      · simp only [g, hj, hk, dite_false]
        change ⟪b (e ⟨j, hj⟩), b (e ⟨k, hk⟩)⟫ = if j = k then 1 else 0
        rw [orthonormal_iff_ite.mp b.orthonormal (e ⟨j, hj⟩) (e ⟨k, hk⟩)]
        simp
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [W, Matrix.transpose_apply, Matrix.of_apply]
    rw [← hinner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  · intro j hj i
    simp [W, g, hj]

/-- Polar orthogonal alignment for a contraction `H : Matrix κ κ ℝ`: produces an orthogonal
matrix `O` whose polar factor `S = Oᵀ * H` is symmetric, satisfies `S² = Hᵀ H`, dominates
`Hᵀ H` in trace, and satisfies `‖1 - Oᵀ H‖_op ≤ ‖1 - Hᵀ H‖_op`. -/
lemma exists_polar_orthogonal (H : Matrix κ κ ℝ) (hH : opNorm H ≤ 1) :
    ∃ O ∈ Matrix.orthogonalGroup κ ℝ,
      Oᵀ * H = Hᵀ * O ∧
      (Oᵀ * H) * (Oᵀ * H) = Hᵀ * H ∧
      (Hᵀ * H).trace ≤ (Oᵀ * H).trace ∧
      opNorm (1 - Oᵀ * H) ≤ opNorm (1 - Hᵀ * H) := by
  have hHtH : (Hᵀ * H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  let μ : κ → ℝ := hHtH.eigenvalues
  let σ : κ → ℝ := fun j => Real.sqrt (μ j)
  have hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 1 := eigenvalues_transpose_mul_self_mem_Icc H hH hHtH
  let V : Matrix κ κ ℝ := (hHtH.eigenvectorUnitary : Matrix κ κ ℝ)
  have hV_mem : V ∈ Matrix.orthogonalGroup κ ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hHtH.eigenvectorUnitary.prop)
  have hV_mul : V * Vᵀ = 1 := by
    rw [← Matrix.mem_orthogonalGroup_iff]
    exact hV_mem
  have hVt_mul : Vᵀ * V = 1 := isOrthonormalCols_of_mem_orthogonalGroup hV_mem
  have hspec : Hᵀ * H = V * Matrix.diagonal μ * Vᵀ := by
    simpa [V, μ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using hHtH.spectral_theorem
  have hHVtHV : (H * V)ᵀ * (H * V) = Matrix.diagonal μ := by
    calc
      (H * V)ᵀ * (H * V) = Vᵀ * (Hᵀ * H) * V := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * (V * Matrix.diagonal μ * Vᵀ) * V := by rw [hspec]
      _ = (Vᵀ * V) * Matrix.diagonal μ * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal μ := by rw [hVt_mul, Matrix.one_mul, Matrix.mul_one]
  let f : {j : κ // 0 < μ j} → EuclideanSpace ℝ κ :=
    fun j => WithLp.toLp 2 (fun i => (H * V) i j.1 / σ j.1)
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [PiLp.inner_apply]
    simp only [f, RCLike.inner_apply, conj_trivial]
    have hsum : ∑ i : κ, (H * V) i k.1 / σ k.1 * ((H * V) i j.1 / σ j.1) =
        ((H * V)ᵀ * (H * V)) j.1 k.1 / (σ j.1 * σ k.1) := by
      rw [Matrix.mul_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.transpose_apply]
      ring
    rw [hsum, hHVtHV]
    by_cases hjk : j = k
    · subst hjk
      have hσpos : 0 < σ j.1 := Real.sqrt_pos.mpr j.2
      have hσsq : σ j.1 * σ j.1 = μ j.1 := Real.mul_self_sqrt (le_of_lt j.2)
      rw [ite_eq_left rfl, Matrix.diagonal_apply_eq, ← hσsq,
          div_self (mul_ne_zero hσpos.ne' hσpos.ne')]
    · have hjk' : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
      rw [ite_eq_right hjk, Matrix.diagonal_apply_ne _ hjk', zero_div]
  obtain ⟨W, hW_mem, hW_col⟩ := exists_orthogonal_col_extension (fun j => 0 < μ j) f hf
  have hW_mul : W * Wᵀ = 1 := by
    rw [← Matrix.mem_orthogonalGroup_iff]
    exact hW_mem
  have hWtW : Wᵀ * W = 1 := isOrthonormalCols_of_mem_orthogonalGroup hW_mem
  have hHV_eq : H * V = W * Matrix.diagonal σ := by
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hj : 0 < μ j
    · have hσne : σ j ≠ 0 := (Real.sqrt_pos.mpr hj).ne'
      have hWij : W i j = (H * V) i j / σ j := by
        simpa [f] using hW_col j hj i
      rw [hWij, div_mul_cancel₀ _ hσne]
    · have hμ0 : μ j = 0 := le_antisymm (not_lt.mp hj) (hμ j).1
      have hσ0 : σ j = 0 := by simp [σ, hμ0]
      rw [hσ0, mul_zero]
      have hsum0 : ∑ k : κ, ((H * V) k j) ^ 2 = 0 := by
        have hdiag : ((H * V)ᵀ * (H * V)) j j = 0 := by
          rw [hHVtHV, Matrix.diagonal_apply_eq, hμ0]
        rw [Matrix.mul_apply] at hdiag
        simpa [Matrix.transpose_apply, sq] using hdiag
      have hsq0 : ((H * V) i j) ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (fun k _ => sq_nonneg ((H * V) k j)) (Finset.mem_univ i)).trans_eq
            hsum0)
          (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
  let O : Matrix κ κ ℝ := W * Vᵀ
  have hO_mem : O ∈ Matrix.orthogonalGroup κ ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    calc
      O * Oᵀ = W * Vᵀ * (V * Wᵀ) := by simp [O, Matrix.transpose_mul]
      _ = W * (Vᵀ * V) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = W * Wᵀ := by rw [hVt_mul, Matrix.mul_one]
      _ = 1 := hW_mul
  have hOtH : Oᵀ * H = V * Matrix.diagonal σ * Vᵀ := by
    have hH_eq : H = W * Matrix.diagonal σ * Vᵀ := by
      calc
        H = H * (V * Vᵀ) := by rw [hV_mul, Matrix.mul_one]
        _ = (H * V) * Vᵀ := by rw [Matrix.mul_assoc]
        _ = W * Matrix.diagonal σ * Vᵀ := by rw [hHV_eq]
    calc
      Oᵀ * H = (V * Wᵀ) * (W * Matrix.diagonal σ * Vᵀ) := by
        simp [O, Matrix.transpose_mul, hH_eq]
      _ = V * (Wᵀ * W) * Matrix.diagonal σ * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal σ * Vᵀ := by rw [hWtW, Matrix.mul_one]
  have hsymm : Oᵀ * H = Hᵀ * O := by
    have htr : (Oᵀ * H)ᵀ = Oᵀ * H := by
      rw [hOtH]
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    simpa [Matrix.transpose_mul] using htr.symm
  have hsq : (Oᵀ * H) * (Oᵀ * H) = Hᵀ * H := by
    have hdiag_sq : Matrix.diagonal σ * Matrix.diagonal σ = Matrix.diagonal μ := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext j
      exact Real.mul_self_sqrt (hμ j).1
    calc
      (Oᵀ * H) * (Oᵀ * H) = (V * Matrix.diagonal σ * Vᵀ) * (V * Matrix.diagonal σ * Vᵀ) := by
        rw [hOtH]
      _ = V * Matrix.diagonal σ * (Vᵀ * V) * Matrix.diagonal σ * Vᵀ := by
        simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
        rw [hVt_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal μ * Vᵀ := by rw [hdiag_sq]
      _ = Hᵀ * H := hspec.symm
  have hσ_le_one : ∀ j, σ j ≤ 1 := fun j => by
    have : σ j ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hμ j).2
    simpa using this
  have hμ_le_σ : ∀ j, μ j ≤ σ j := fun j => by
    have h1 : μ j = σ j * σ j := (Real.mul_self_sqrt (hμ j).1).symm
    have h2 : σ j * σ j ≤ σ j * 1 :=
      mul_le_mul_of_nonneg_left (hσ_le_one j) (Real.sqrt_nonneg _)
    linarith
  have htrace : (Hᵀ * H).trace ≤ (Oᵀ * H).trace := by
    have htr_diag : ∀ d : κ → ℝ, (V * Matrix.diagonal d * Vᵀ).trace = ∑ j : κ, d j := fun d => by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVt_mul, Matrix.one_mul, Matrix.trace_diagonal]
    rw [hspec, hOtH, htr_diag μ, htr_diag σ]
    exact Finset.sum_le_sum fun j _ => hμ_le_σ j
  have hop_conj : ∀ D : Matrix κ κ ℝ, opNorm (V * D * Vᵀ) = opNorm D := fun D => by
    rw [opNorm_mul_orthogonal (V * D) (transpose_mem_orthogonalGroup hV_mem)]
    rw [← opNorm_transpose (V * D), Matrix.transpose_mul]
    rw [opNorm_mul_orthogonal Dᵀ (transpose_mem_orthogonalGroup hV_mem), opNorm_transpose]
  have hop : opNorm (1 - Oᵀ * H) ≤ opNorm (1 - Hᵀ * H) := by
    have h1_sub : ∀ d : κ → ℝ, (1 : Matrix κ κ ℝ) - V * Matrix.diagonal d * Vᵀ =
        V * Matrix.diagonal (fun j => 1 - d j) * Vᵀ := fun d => by
      have h1 : (1 : Matrix κ κ ℝ) = V * Matrix.diagonal (fun _ => (1 : ℝ)) * Vᵀ := by
        simp [Matrix.diagonal_one, hV_mul]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hOtH, hspec, h1_sub σ, h1_sub μ, hop_conj, hop_conj]
    refine opNorm_diagonal_le (fun j => 1 - σ j) (opNorm_nonneg _) fun j => ?_
    have h1σ : 0 ≤ 1 - σ j := sub_nonneg.mpr (hσ_le_one j)
    have h1μ : 0 ≤ 1 - μ j := sub_nonneg.mpr (hμ j).2
    rw [abs_of_nonneg h1σ]
    have hle1 : 1 - σ j ≤ 1 - μ j := sub_le_sub_left (hμ_le_σ j) 1
    have hle2 : 1 - μ j ≤ rowNorm (Matrix.diagonal (fun k => 1 - μ k)) j := by
      rw [rowNorm]
      have hsum : ∑ k : κ, (Matrix.diagonal (fun k => 1 - μ k) j k) ^ 2 = (1 - μ j) ^ 2 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [Matrix.diagonal_apply_ne _ hkj.symm]
        · intro hj_mem
          exact absurd (Finset.mem_univ j) hj_mem
      rw [hsum, Real.sqrt_sq h1μ]
    exact hle1.trans (hle2.trans (rowNorm_le_opNorm _ j))
  exact ⟨O, hO_mem, hsymm, hsq, htrace, hop⟩


private lemma opNorm_sq_le_opNorm_transpose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℝ) :
    (opNorm A) ^ 2 ≤ opNorm (Aᵀ * A) := by
  classical
  have hle : opNorm A ≤ Real.sqrt (opNorm (Aᵀ * A)) := by
    rw [opNorm_le_iff _ (Real.sqrt_nonneg _)]
    intro x
    have hsq : ‖Matrix.toEuclideanLin (𝕜 := ℝ) A x‖ ^ 2 ≤ opNorm (Aᵀ * A) * ‖x‖ ^ 2 := by
      have hinner : ‖Matrix.toEuclideanLin (𝕜 := ℝ) A x‖ ^ 2 =
          ⟪x, Matrix.toEuclideanLin (𝕜 := ℝ) (Aᵀ * A) x⟫ := by
        rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        congr 1
        simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin]
      rw [hinner]
      calc ⟪x, Matrix.toEuclideanLin (𝕜 := ℝ) (Aᵀ * A) x⟫
          ≤ ‖x‖ * ‖Matrix.toEuclideanLin (𝕜 := ℝ) (Aᵀ * A) x‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖x‖ * (opNorm (Aᵀ * A) * ‖x‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_opNorm (Aᵀ * A) x) (norm_nonneg x)
        _ = opNorm (Aᵀ * A) * ‖x‖ ^ 2 := by ring
    have hsq' : ‖Matrix.toEuclideanLin (𝕜 := ℝ) A x‖ ^ 2 ≤
        (Real.sqrt (opNorm (Aᵀ * A)) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (opNorm_nonneg _)]
      exact hsq
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (𝕜 := ℝ) A x),
      mul_nonneg (Real.sqrt_nonneg (opNorm (Aᵀ * A))) (norm_nonneg x)]
  calc (opNorm A) ^ 2 ≤ (Real.sqrt (opNorm (Aᵀ * A))) ^ 2 := by
        nlinarith [opNorm_nonneg A, Real.sqrt_nonneg (opNorm (Aᵀ * A))]
    _ = opNorm (Aᵀ * A) := Real.sq_sqrt (opNorm_nonneg _)

private lemma opNorm_smul_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι κ ℝ) :
    opNorm (c • A) = c * opNorm A := by
  simp [opNorm, map_smul, norm_smul, Real.norm_of_nonneg hc]

private lemma opNorm_orthogonal_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {O : Matrix κ κ ℝ} (hO : O ∈ Matrix.orthogonalGroup κ ℝ)
    (A : Matrix κ ι ℝ) :
    opNorm (O * A) = opNorm A := by
  calc opNorm (O * A) = opNorm ((O * A)ᵀ) := (opNorm_transpose _).symm
    _ = opNorm (Aᵀ * Oᵀ) := by rw [Matrix.transpose_mul]
    _ = opNorm Aᵀ := opNorm_mul_orthogonal Aᵀ (transpose_mem_orthogonalGroup hO)
    _ = opNorm A := opNorm_transpose A

/-- Subspace alignment bounds: given orthonormal-column matrices `U` and `U⋆`, there exists an
orthogonal matrix `O ∈ O(κ)` simultaneously controlling `‖U - U⋆ O‖_F`, `‖U - U⋆ O‖_op`,
the quadratic alignment error `‖U⋆ᵀ U - O‖_op`, and the projector difference `‖U Uᵀ - U⋆ U⋆ᵀ‖_op`
in terms of `sin Θ` norms `‖(1 - U⋆ U⋆ᵀ) U‖`. -/
lemma exists_orthogonal_subspace_bounds {U Ustar : Matrix ι κ ℝ}
    (hU : IsOrthonormalCols U) (hUstar : IsOrthonormalCols Ustar) :
    ∃ O ∈ Matrix.orthogonalGroup κ ℝ,
      frobNorm (U - Ustar * O) ≤ Real.sqrt 2 * frobNorm ((1 - Ustar * Ustarᵀ) * U) ∧
      opNorm (U - Ustar * O) ≤ Real.sqrt 2 * opNorm ((1 - Ustar * Ustarᵀ) * U) ∧
      opNorm (Ustarᵀ * U - O) ≤ (opNorm ((1 - Ustar * Ustarᵀ) * U)) ^ 2 ∧
      opNorm (U * Uᵀ - Ustar * Ustarᵀ) ≤ 2 * Real.sqrt 2 * opNorm ((1 - Ustar * Ustarᵀ) * U) := by
  set H : Matrix κ κ ℝ := Ustarᵀ * U with hH_def
  set P : Matrix ι κ ℝ := (1 - Ustar * Ustarᵀ) * U with hP_def
  have hH_op : opNorm H ≤ 1 := by
    calc opNorm H ≤ opNorm Ustarᵀ * opNorm U := opNorm_mul_le Ustarᵀ U
      _ = opNorm Ustar * opNorm U := by rw [opNorm_transpose]
      _ ≤ 1 * 1 := mul_le_mul (opNorm_le_one_of_isOrthonormalCols hUstar)
          (opNorm_le_one_of_isOrthonormalCols hU) (opNorm_nonneg U) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨O, hO, hSymm, _, hTr, hOp⟩ := exists_polar_orthogonal H hH_op
  have hO_mul : O * Oᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hO
  have hO_mul' : Oᵀ * O = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hO
  have hHt : Hᵀ = Uᵀ * Ustar := by
    simp [hH_def, Matrix.transpose_mul]
  have hDiff_sq : (U - Ustar * O)ᵀ * (U - Ustar * O) = (2 : ℝ) • (1 - Oᵀ * H) := by
    have h1 : (U - Ustar * O)ᵀ * (U - Ustar * O) =
        Uᵀ * U - Uᵀ * Ustar * O - Oᵀ * Ustarᵀ * U + Oᵀ * (Ustarᵀ * Ustar) * O := by
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc]
      abel
    rw [h1, hU, hUstar, Matrix.mul_one, hO_mul']
    have h2 : Uᵀ * Ustar * O = Oᵀ * H := by
      rw [← hHt, hSymm]
    have h3 : Oᵀ * Ustarᵀ * U = Oᵀ * H := by
      rw [hH_def, Matrix.mul_assoc]
    rw [h2, h3, two_smul]
    abel
  have hP_sq : Pᵀ * P = 1 - Hᵀ * H := by
    have hproj_symm : (1 - Ustar * Ustarᵀ)ᵀ = 1 - Ustar * Ustarᵀ := by
      simp [Matrix.transpose_sub, Matrix.transpose_mul]
    have hproj_idem : (1 - Ustar * Ustarᵀ) * (1 - Ustar * Ustarᵀ) = 1 - Ustar * Ustarᵀ := by
      calc (1 - Ustar * Ustarᵀ) * (1 - Ustar * Ustarᵀ)
          = 1 - Ustar * Ustarᵀ - Ustar * Ustarᵀ + Ustar * (Ustarᵀ * Ustar) * Ustarᵀ := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]
            abel
        _ = 1 - Ustar * Ustarᵀ := by
            rw [hUstar, Matrix.mul_one]
            abel
    calc Pᵀ * P = Uᵀ * ((1 - Ustar * Ustarᵀ)ᵀ * (1 - Ustar * Ustarᵀ)) * U := by
          simp only [hP_def, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * (1 - Ustar * Ustarᵀ) * U := by rw [hproj_symm, hproj_idem]
      _ = Uᵀ * U - (Uᵀ * Ustar) * (Ustarᵀ * U) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 - Hᵀ * H := by rw [hU, hHt, hH_def]
  have hFrob : frobNorm (U - Ustar * O) ≤ Real.sqrt 2 * frobNorm P := by
    have hsq : frobNormSq (U - Ustar * O) ≤ 2 * frobNormSq P := by
      rw [frobNormSq_eq_trace_transpose_mul, hDiff_sq, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_sub, Matrix.trace_one, frobNormSq_proj_compl_mul hU hUstar,
        frobNormSq_eq_trace_transpose_mul]
      linarith
    have hsq' : (frobNorm (U - Ustar * O)) ^ 2 ≤ (Real.sqrt 2 * frobNorm P) ^ 2 := by
      rw [frobNorm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), frobNorm_sq]
      exact hsq
    nlinarith [frobNorm_nonneg (U - Ustar * O),
      mul_nonneg (Real.sqrt_nonneg 2) (frobNorm_nonneg P)]
  have hOp_diff : opNorm (U - Ustar * O) ≤ Real.sqrt 2 * opNorm P := by
    have hsq : (opNorm (U - Ustar * O)) ^ 2 ≤ 2 * (opNorm P) ^ 2 := by
      calc (opNorm (U - Ustar * O)) ^ 2
          ≤ opNorm ((U - Ustar * O)ᵀ * (U - Ustar * O)) :=
            opNorm_sq_le_opNorm_transpose_mul (U - Ustar * O)
        _ = opNorm ((2 : ℝ) • (1 - Oᵀ * H)) := by rw [hDiff_sq]
        _ = 2 * opNorm (1 - Oᵀ * H) := opNorm_smul_nonneg (by norm_num) _
        _ ≤ 2 * opNorm (1 - Hᵀ * H) := by linarith
        _ = 2 * opNorm (Pᵀ * P) := by rw [hP_sq]
        _ ≤ 2 * (opNorm Pᵀ * opNorm P) := by
            linarith [opNorm_mul_le Pᵀ P]
        _ = 2 * (opNorm P) ^ 2 := by rw [opNorm_transpose, sq]
    have hsq' : (opNorm (U - Ustar * O)) ^ 2 ≤ (Real.sqrt 2 * opNorm P) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact hsq
    nlinarith [opNorm_nonneg (U - Ustar * O),
      mul_nonneg (Real.sqrt_nonneg 2) (opNorm_nonneg P)]
  have hOp_HO : opNorm (H - O) ≤ (opNorm P) ^ 2 := by
    have hHO : H - O = -(O * (1 - Oᵀ * H)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hO_mul, Matrix.one_mul]
      abel
    calc opNorm (H - O) = opNorm (-(O * (1 - Oᵀ * H))) := by rw [hHO]
      _ = opNorm (O * (1 - Oᵀ * H)) := opNorm_neg _
      _ = opNorm (1 - Oᵀ * H) := opNorm_orthogonal_mul hO _
      _ ≤ opNorm (1 - Hᵀ * H) := hOp
      _ = opNorm (Pᵀ * P) := by rw [hP_sq]
      _ ≤ opNorm Pᵀ * opNorm P := opNorm_mul_le Pᵀ P
      _ = (opNorm P) ^ 2 := by rw [opNorm_transpose, sq]
  have hOp_proj : opNorm (U * Uᵀ - Ustar * Ustarᵀ) ≤ 2 * Real.sqrt 2 * opNorm P := by
    have hdecomp : U * Uᵀ - Ustar * Ustarᵀ =
        (U - Ustar * O) * Uᵀ + (Ustar * O) * (U - Ustar * O)ᵀ := by
      have h1 : (U - Ustar * O) * Uᵀ + (Ustar * O) * (U - Ustar * O)ᵀ =
          U * Uᵀ - Ustar * O * Uᵀ + Ustar * O * Uᵀ - Ustar * (O * Oᵀ) * Ustarᵀ := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_mul,
          Matrix.mul_assoc]
        abel
      rw [h1, hO_mul, Matrix.mul_one]
      abel
    calc opNorm (U * Uᵀ - Ustar * Ustarᵀ)
        = opNorm ((U - Ustar * O) * Uᵀ + (Ustar * O) * (U - Ustar * O)ᵀ) := by rw [hdecomp]
      _ ≤ opNorm ((U - Ustar * O) * Uᵀ) + opNorm ((Ustar * O) * (U - Ustar * O)ᵀ) :=
          opNorm_add_le _ _
      _ ≤ opNorm (U - Ustar * O) * opNorm Uᵀ + opNorm (Ustar * O) * opNorm (U - Ustar * O)ᵀ :=
          add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
      _ = opNorm (U - Ustar * O) * opNorm U + opNorm Ustar * opNorm (U - Ustar * O) := by
          rw [opNorm_transpose U, opNorm_mul_orthogonal Ustar hO, opNorm_transpose (U - Ustar * O)]
      _ ≤ opNorm (U - Ustar * O) * 1 + 1 * opNorm (U - Ustar * O) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (opNorm_le_one_of_isOrthonormalCols hU) (opNorm_nonneg _))
            (mul_le_mul_of_nonneg_right
              (opNorm_le_one_of_isOrthonormalCols hUstar) (opNorm_nonneg _))
      _ = 2 * opNorm (U - Ustar * O) := by ring
      _ ≤ 2 * (Real.sqrt 2 * opNorm P) := by linarith
      _ = 2 * Real.sqrt 2 * opNorm P := by ring
  exact ⟨O, hO, hFrob, hOp_diff, hOp_HO, hOp_proj⟩

end PolarAlignment

section DavisKahan

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Exact Sylvester-type identity for `(1 - U⋆ U⋆ᵀ) U` when `A⋆ = U⋆ Λ⋆ U⋆ᵀ` and `A U = U Λ`. -/
lemma proj_compl_mul_eq_of_lowRank {Astar E A : Matrix ι ι ℝ} {Ustar U : Matrix ι κ ℝ}
    {Λstar Λ : κ → ℝ} (hA : A = Astar + E)
    (hAstar : Astar = Ustar * Matrix.diagonal Λstar * Ustarᵀ)
    (hUstar : IsOrthonormalCols Ustar) (hAU : A * U = U * Matrix.diagonal Λ)
    (hΛ : ∀ j, Λ j ≠ 0) :
    (1 - Ustar * Ustarᵀ) * U =
      (1 - Ustar * Ustarᵀ) * E * U * Matrix.diagonal (fun j => (Λ j)⁻¹) := by
  have hP : (1 - Ustar * Ustarᵀ) * Ustar = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUstar, Matrix.mul_one, sub_self]
  have hPAstar : (1 - Ustar * Ustarᵀ) * Astar = 0 := by
    rw [hAstar, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.zero_mul, Matrix.zero_mul]
  have hdiag : Matrix.diagonal Λ * Matrix.diagonal (fun j => (Λ j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun j => Λ j * (Λ j)⁻¹) = fun _ => (1 : ℝ) := by
      funext j
      exact mul_inv_cancel₀ (hΛ j)
    rw [hfun, Matrix.diagonal_one]
  calc
    (1 - Ustar * Ustarᵀ) * U
        = (1 - Ustar * Ustarᵀ) * U * 1 := (Matrix.mul_one _).symm
    _ = (1 - Ustar * Ustarᵀ) * U * (Matrix.diagonal Λ * Matrix.diagonal (fun j => (Λ j)⁻¹)) := by
        rw [hdiag]
    _ = (1 - Ustar * Ustarᵀ) * (U * Matrix.diagonal Λ) * Matrix.diagonal (fun j => (Λ j)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (1 - Ustar * Ustarᵀ) * (A * U) * Matrix.diagonal (fun j => (Λ j)⁻¹) := by
        rw [hAU]
    _ = (1 - Ustar * Ustarᵀ) * A * U * Matrix.diagonal (fun j => (Λ j)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (1 - Ustar * Ustarᵀ) * E * U * Matrix.diagonal (fun j => (Λ j)⁻¹) := by
        rw [hA, mul_add, hPAstar, zero_add]

/-- Operator-norm Davis-Kahan `sin Θ` bound for a perturbed low-rank symmetric matrix. -/
lemma sinTheta_opNorm_le_davisKahan {Astar E A : Matrix ι ι ℝ} {Ustar U : Matrix ι κ ℝ}
    {Λstar Λ : κ → ℝ} {δ : ℝ} (hA : A = Astar + E)
    (hAstar : Astar = Ustar * Matrix.diagonal Λstar * Ustarᵀ)
    (hUstar : IsOrthonormalCols Ustar) (hU : IsOrthonormalCols U)
    (hAU : A * U = U * Matrix.diagonal Λ) (hδ : 0 < δ) (hΛ : ∀ j, δ ≤ |Λ j|) :
    opNorm ((1 - Ustar * Ustarᵀ) * U) ≤ opNorm E / δ := by
  have hΛ_ne : ∀ j, Λ j ≠ 0 := fun j => abs_pos.mp (lt_of_lt_of_le hδ (hΛ j))
  have hdiag : opNorm (Matrix.diagonal (fun j => (Λ j)⁻¹)) ≤ δ⁻¹ := by
    refine opNorm_diagonal_le _ (inv_nonneg.mpr hδ.le) (fun j => ?_)
    rw [abs_inv]
    exact inv_anti₀ hδ (hΛ j)
  rw [proj_compl_mul_eq_of_lowRank hA hAstar hUstar hAU hΛ_ne]
  calc
    opNorm ((1 - Ustar * Ustarᵀ) * E * U * Matrix.diagonal (fun j => (Λ j)⁻¹))
      ≤ opNorm ((1 - Ustar * Ustarᵀ) * E * U) * opNorm (Matrix.diagonal (fun j => (Λ j)⁻¹)) :=
        opNorm_mul_le _ _
    _ ≤ (opNorm ((1 - Ustar * Ustarᵀ) * E) * opNorm U) * δ⁻¹ :=
        mul_le_mul (opNorm_mul_le _ _) hdiag (opNorm_nonneg _)
          (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))
    _ ≤ ((opNorm (1 - Ustar * Ustarᵀ) * opNorm E) * 1) * δ⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hδ.le)
        exact mul_le_mul (opNorm_mul_le _ _) (opNorm_le_one_of_isOrthonormalCols hU)
          (opNorm_nonneg _) (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))
    _ ≤ ((1 * opNorm E) * 1) * δ⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hδ.le)
        refine mul_le_mul_of_nonneg_right ?_ zero_le_one
        exact mul_le_mul_of_nonneg_right (opNorm_proj_compl_le_one hUstar) (opNorm_nonneg _)
    _ = opNorm E / δ := by
        rw [one_mul, mul_one, div_eq_mul_inv]

/-- Frobenius-norm Davis-Kahan `sin Θ` bound for a perturbed low-rank symmetric matrix. -/
lemma sinTheta_frobNorm_le_davisKahan {Astar E A : Matrix ι ι ℝ} {Ustar U : Matrix ι κ ℝ}
    {Λstar Λ : κ → ℝ} {δ : ℝ} (hA : A = Astar + E)
    (hAstar : Astar = Ustar * Matrix.diagonal Λstar * Ustarᵀ)
    (hUstar : IsOrthonormalCols Ustar) (hU : IsOrthonormalCols U)
    (hAU : A * U = U * Matrix.diagonal Λ) (hδ : 0 < δ) (hΛ : ∀ j, δ ≤ |Λ j|) :
    frobNorm ((1 - Ustar * Ustarᵀ) * U) ≤ Real.sqrt (Fintype.card κ) * opNorm E / δ := by
  have hΛ0 : ∀ j, Λ j ≠ 0 := fun j hj => by
    have := hΛ j
    rw [hj, abs_zero] at this
    linarith
  have hdiag : opNorm (Matrix.diagonal (fun j => (Λ j)⁻¹)) ≤ δ⁻¹ := by
    apply opNorm_diagonal_le _ (inv_nonneg.mpr hδ.le)
    intro j
    rw [abs_inv]
    exact inv_anti₀ hδ (hΛ j)
  calc
    frobNorm ((1 - Ustar * Ustarᵀ) * U)
      = frobNorm ((1 - Ustar * Ustarᵀ) * E * U * Matrix.diagonal (fun j => (Λ j)⁻¹)) := by
          rw [proj_compl_mul_eq_of_lowRank hA hAstar hUstar hAU hΛ0]
    _ ≤ frobNorm ((1 - Ustar * Ustarᵀ) * E * U) * opNorm (Matrix.diagonal (fun j => (Λ j)⁻¹)) :=
          frobNorm_mul_le_frobNorm_mul_opNorm _ _
    _ ≤ (opNorm ((1 - Ustar * Ustarᵀ) * E) * frobNorm U) *
          opNorm (Matrix.diagonal (fun j => (Λ j)⁻¹)) :=
          mul_le_mul_of_nonneg_right (frobNorm_mul_le_opNorm_mul_frobNorm _ _) (opNorm_nonneg _)
    _ ≤ (opNorm ((1 - Ustar * Ustarᵀ) * E) * frobNorm U) * δ⁻¹ :=
          mul_le_mul_of_nonneg_left hdiag (mul_nonneg (opNorm_nonneg _) (frobNorm_nonneg _))
    _ ≤ ((opNorm (1 - Ustar * Ustarᵀ) * opNorm E) * frobNorm U) * δ⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (frobNorm_nonneg _))
            (inv_nonneg.mpr hδ.le)
    _ ≤ ((1 * opNorm E) * Real.sqrt (Fintype.card κ)) * δ⁻¹ := by
          rw [frobNorm_of_isOrthonormalCols hU]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (opNorm_proj_compl_le_one hUstar) (opNorm_nonneg _))
              (Real.sqrt_nonneg _))
            (inv_nonneg.mpr hδ.le)
    _ = Real.sqrt (Fintype.card κ) * opNorm E / δ := by
          rw [one_mul, mul_comm (opNorm E), div_eq_mul_inv]

/-- **Davis-Kahan Subspace Perturbation Theorem.**
For `A = A⋆ + E` where `A⋆ = U⋆ Λ⋆ U⋆ᵀ` has orthonormal columns `U⋆` and `A U = U Λ` with
eigenvalues bounded below in magnitude by `δ > 0`, there exists an orthogonal matrix
`O ∈ O(κ)` simultaneously satisfying Frobenius, operator, and quadratic alignment bounds. -/
theorem davisKahan_subspace_perturbation {Astar E A : Matrix ι ι ℝ} {Ustar U : Matrix ι κ ℝ}
    {Λstar Λ : κ → ℝ} {δ : ℝ} (hA : A = Astar + E)
    (hAstar : Astar = Ustar * Matrix.diagonal Λstar * Ustarᵀ)
    (hUstar : IsOrthonormalCols Ustar) (hU : IsOrthonormalCols U)
    (hAU : A * U = U * Matrix.diagonal Λ) (hδ : 0 < δ) (hΛ : ∀ j, δ ≤ |Λ j|) :
    ∃ O ∈ Matrix.orthogonalGroup κ ℝ,
      frobNorm (U - Ustar * O) ≤
        Real.sqrt 2 * Real.sqrt (Fintype.card κ) * opNorm E / δ ∧
      opNorm (U - Ustar * O) ≤ Real.sqrt 2 * opNorm E / δ ∧
      opNorm (Ustarᵀ * U - O) ≤ (opNorm E / δ) ^ 2 := by
  obtain ⟨O, hO, hfrob, hop, hquad, _⟩ := exists_orthogonal_subspace_bounds hU hUstar
  have hsin_op := sinTheta_opNorm_le_davisKahan hA hAstar hUstar hU hAU hδ hΛ
  have hsin_frob := sinTheta_frobNorm_le_davisKahan hA hAstar hUstar hU hAU hδ hΛ
  refine ⟨O, hO, ?_, ?_, ?_⟩
  · calc
      frobNorm (U - Ustar * O) ≤ Real.sqrt 2 * frobNorm ((1 - Ustar * Ustarᵀ) * U) := hfrob
      _ ≤ Real.sqrt 2 * (Real.sqrt (Fintype.card κ) * opNorm E / δ) :=
        mul_le_mul_of_nonneg_left hsin_frob (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 * Real.sqrt (Fintype.card κ) * opNorm E / δ := by ring
  · calc
      opNorm (U - Ustar * O) ≤ Real.sqrt 2 * opNorm ((1 - Ustar * Ustarᵀ) * U) := hop
      _ ≤ Real.sqrt 2 * (opNorm E / δ) :=
        mul_le_mul_of_nonneg_left hsin_op (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 * opNorm E / δ := by ring
  · exact hquad.trans (pow_le_pow_left₀ (opNorm_nonneg _) hsin_op 2)

end DavisKahan

end PaperLib.Analysis.Spectral.EntrywiseEigenvectorPerturbation
