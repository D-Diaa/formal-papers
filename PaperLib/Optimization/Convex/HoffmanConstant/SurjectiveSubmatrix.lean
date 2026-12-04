/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.HoffmanConstant.Defs

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Surjective Submatrices and the Peña–Vera–Zuluaga Hoffman Constant Formula

This module develops the row-submatrix surjectivity theory and exact combinatorial-minimax
characterization of the norm-parameterized Hoffman constant due to Peña, Vera, and Zuluaga (2020):

1. **Row submatrices, $A$-surjective subsets, and dual norms**: row restriction
   `PaperLib.Optimization.rowSubmatrix`, $A$-surjective subsets
   `PaperLib.Optimization.IsSurjectiveSubmatrix`, empty, Farkas/Gordan dual, full-row-rank, and
   all-ones surjectivity criteria, coordinate-monotone norms
   `PaperLib.Optimization.IsCoordinateMonotoneNorm` ($\ell_\infty$ and $\ell_2$ instances),
   primal-induced vector dual norms `PaperLib.Optimization.vecDualNorm`, zero-extension
   `PaperLib.Optimization.zeroExtendVec`, and restricted submatrix dual norms
   `PaperLib.Optimization.submatrixDualNorm`.
2. **Peña–Vera–Zuluaga minimax and combinatorial characterization**: subproblem Hoffman modulus
   `PaperLib.Optimization.submatrixHoffmanConstant` (guarded by
   `J.Nonempty ∧ IsSurjectiveSubmatrix A J`), primal-dual minimax identity
   `PaperLib.Optimization.submatrixHoffmanConstant_eq_primal_minimax`, the surjective submatrix
   family `PaperLib.Optimization.surjectiveSubmatrices`, the exact Peña–Vera–Zuluaga maximum
   theorem `PaperLib.Optimization.hoffmanConstant_eq_sup_surjectiveSubmatrix`, and the
   coordinate-monotonicity sharpness witness
   `PaperLib.Optimization.hoffmanConstant_lt_sup_surjectiveSubmatrix_nonMonotone`.

## Main definitions

- `PaperLib.Optimization.rowSubmatrix`, `PaperLib.Optimization.IsSurjectiveSubmatrix`,
  `PaperLib.Optimization.surjectiveSubmatrices`: row submatrices and the $A$-surjective family.
- `PaperLib.Optimization.IsCoordinateMonotoneNorm`: coordinate-monotone norms on `Fin m → ℝ`.
- `PaperLib.Optimization.vecDualNorm`, `PaperLib.Optimization.zeroExtendVec`,
  `PaperLib.Optimization.submatrixDualNorm`: primal-induced and restricted dual norms.
- `PaperLib.Optimization.submatrixHoffmanConstant`, `PaperLib.Optimization.twoByOneFirstMatrix`,
  `PaperLib.Optimization.nonMonotoneTwoEquiv`: subproblem Hoffman modulus and counterexample data.

## Main results

- `PaperLib.Optimization.isSurjectiveSubmatrix_empty`,
  `PaperLib.Optimization.isSurjectiveSubmatrix_iff_forall_transpose_mulVec_eq_zero`,
  `PaperLib.Optimization.isSurjectiveSubmatrix_of_rows_linearIndependent`,
  `PaperLib.Optimization.isSurjectiveSubmatrix_ones`: $A$-surjectivity criteria.
- `PaperLib.Optimization.isCoordinateMonotoneNorm_refl`,
  `PaperLib.Optimization.isCoordinateMonotoneNorm_withLp_two`: $\ell_\infty$ and $\ell_2$
  coordinate-monotonicity.
- `PaperLib.Optimization.dotProduct_le_vecDualNorm_mul_norm`,
  `PaperLib.Optimization.exists_norm_le_one_dotProduct_eq_vecDualNorm`,
  `PaperLib.Optimization.continuous_vecDualNorm`,
  `PaperLib.Optimization.submatrixDualNorm_eq_sSup`: dual norm properties.
- `PaperLib.Optimization.submatrixHoffmanConstant_eq_primal_minimax`,
  `PaperLib.Optimization.surjectiveSubmatrices_nonempty`,
  `PaperLib.Optimization.hoffmanConstant_eq_sup_surjectiveSubmatrix`,
  `PaperLib.Optimization.hoffmanConstant_lt_sup_surjectiveSubmatrix_nonMonotone`: PVZ minimax
  characterization and coordinate-monotonicity sharpness.

## References

- J. Peña, J. C. Vera, and L. F. Zuluaga, *New characterizations of Hoffman constants for systems
  of linear constraints*, Mathematical Programming **187** (2021), 79–109,
  `doi:10.1007/s10107-020-01473-6`.
- A. J. Hoffman, *On approximate solutions of systems of linear inequalities*, Journal of Research
  of the National Bureau of Standards **49** (1952), 263–265, `doi:10.6028/jres.049.027`.
- O. Güler, A. J. Hoffman, and U. G. Rothblum, *Approximations to solutions to systems of linear
  inequalities*, SIAM Journal on Matrix Analysis and Applications **16** (1995), no. 2, 688–696,
  `doi:10.1137/s0895479892237744`.
- J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer,
  New York, 2000, `doi:10.1007/978-1-4612-1394-9`.
-/

public section

noncomputable section

open Metric Set
open scoped Matrix RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Row submatrices and $A$-surjective subsets -/

section SurjectiveSubmatrix

/-- Row submatrix `A_J` formed by restricting `A : Matrix (Fin m) (Fin n) ℝ` to the rows indexed
by `J : Finset (Fin m)`. -/
def rowSubmatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    Matrix J (Fin n) ℝ :=
  A.submatrix Subtype.val id

/-- Definitional equality for `PaperLib.Optimization.rowSubmatrix`. -/
lemma rowSubmatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    rowSubmatrix A J = A.submatrix Subtype.val id := by
  rfl

/-- Entry evaluation of `PaperLib.Optimization.rowSubmatrix`. -/
@[simp, grind =]
lemma rowSubmatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m))
    (j : J) (k : Fin n) :
    rowSubmatrix A J j k = A j.1 k := by
  rfl

/-- Row-wise matrix-vector product evaluation for `PaperLib.Optimization.rowSubmatrix`. -/
@[simp, grind =]
lemma rowSubmatrix_mulVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m))
    (x : Fin n → ℝ) (j : J) :
    (rowSubmatrix A J *ᵥ x) j = (A *ᵥ x) j.1 := by
  rfl

/-- Transpose matrix-vector product `(rowSubmatrix A J)ᵀ *ᵥ v` expanded as a linear combination of
the selected rows of `A`. -/
lemma transpose_rowSubmatrix_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (v : J → ℝ) :
    (rowSubmatrix A J)ᵀ *ᵥ v = ∑ j : J, v j • A j.1 := by
  ext k
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- A row subset `J : Finset (Fin m)` is *`A`-surjective* if for every `z : J → ℝ`, the
restricted inequality system `rowSubmatrix A J *ᵥ x ≤ z` admits a solution `x : Fin n → ℝ`. -/
def IsSurjectiveSubmatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    Prop :=
  ∀ z : J → ℝ, ∃ x : Fin n → ℝ, rowSubmatrix A J *ᵥ x ≤ z

/-- Definitional equality for `PaperLib.Optimization.IsSurjectiveSubmatrix`. -/
lemma isSurjectiveSubmatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    IsSurjectiveSubmatrix A J = ∀ z : J → ℝ, ∃ x : Fin n → ℝ, rowSubmatrix A J *ᵥ x ≤ z := by
  rfl

/-- Characterization of `PaperLib.Optimization.IsSurjectiveSubmatrix`. -/
@[grind =]
lemma isSurjectiveSubmatrix_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {J : Finset (Fin m)} :
    IsSurjectiveSubmatrix A J ↔ ∀ z : J → ℝ, ∃ x : Fin n → ℝ, rowSubmatrix A J *ᵥ x ≤ z :=
  Iff.rfl

/-- Finite family `S(A)` of all `A`-surjective row subsets `J : Finset (Fin m)`. -/
noncomputable def surjectiveSubmatrices {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter (IsSurjectiveSubmatrix A)

/-- Definitional equality for `PaperLib.Optimization.surjectiveSubmatrices`. -/
lemma surjectiveSubmatrices_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    surjectiveSubmatrices A = by classical exact Finset.univ.filter (IsSurjectiveSubmatrix A) := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.surjectiveSubmatrices`. -/
@[simp, grind =]
lemma mem_surjectiveSubmatrices_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {J : Finset (Fin m)} :
    J ∈ surjectiveSubmatrices A ↔ IsSurjectiveSubmatrix A J := by
  classical
  rw [surjectiveSubmatrices_def]
  simp

/-- The empty row subset `∅` is always `A`-surjective. -/
theorem isSurjectiveSubmatrix_empty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsSurjectiveSubmatrix A ∅ :=
  fun _ ↦ ⟨0, fun j ↦ False.elim (Finset.notMem_empty _ j.2)⟩

/-- **Farkas/Gordan dual characterization of $A$-surjectivity.** A row subset `J` is
`A`-surjective if and only if `0` is the only nonnegative vector `v : J → ℝ` satisfying
`(rowSubmatrix A J)ᵀ *ᵥ v = 0`. -/
theorem isSurjectiveSubmatrix_iff_forall_transpose_mulVec_eq_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    IsSurjectiveSubmatrix A J ↔ ∀ v : J → ℝ, 0 ≤ v → (rowSubmatrix A J)ᵀ *ᵥ v = 0 → v = 0 := by
  constructor
  · intro hJ v hv0 hvA
    obtain ⟨x, hx⟩ := hJ (-v)
    have hle : 0 ≤ -∑ j : J, v j * v j := by
      have hpair : dotProduct ((rowSubmatrix A J)ᵀ *ᵥ v) x =
          dotProduct v (rowSubmatrix A J *ᵥ x) := by
        rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
      have hdot : dotProduct v (rowSubmatrix A J *ᵥ x) ≤ dotProduct v (-v) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx j) (hv0 j)
      rw [hvA, zero_dotProduct] at hpair
      have hneg : dotProduct v (-v) = -∑ j : J, v j * v j := by
        simp [dotProduct]
      linarith
    have hsum0 : ∑ j : J, v j * v j = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v j))
    ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (v k)).mp hsum0 j
      (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  · intro h z
    rw [(rowSubmatrix A J).exists_mulVec_le_iff_not_exists_dual z]
    rintro ⟨w, hw0, hwA, hwz⟩
    rw [h w hw0 hwA, zero_dotProduct] at hwz
    exact lt_irrefl 0 hwz

/-- Any row subset `J` whose corresponding rows `fun j : J ↦ A j.1` are linearly independent in
`Fin n → ℝ` is `A`-surjective. -/
theorem isSurjectiveSubmatrix_of_rows_linearIndependent {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {J : Finset (Fin m)}
    (hJ : LinearIndependent ℝ (fun j : J ↦ A j.1)) :
    IsSurjectiveSubmatrix A J := by
  rw [isSurjectiveSubmatrix_iff_forall_transpose_mulVec_eq_zero]
  intro v _ hv
  ext j
  have hsum : ∑ k : J, v k • A k.1 = 0 := by
    rw [← transpose_rowSubmatrix_mulVec]
    exact hv
  exact (Fintype.linearIndependent_iff.mp hJ) v hsum j

/-- For any `n > 0`, every row subset `J` of the `m × n` all-ones matrix is surjective. -/
theorem isSurjectiveSubmatrix_ones {m n : ℕ} (hn : 0 < n) (J : Finset (Fin m)) :
    IsSurjectiveSubmatrix (Matrix.of fun (_ : Fin m) (_ : Fin n) ↦ (1 : ℝ)) J := by
  rw [isSurjectiveSubmatrix_iff_forall_transpose_mulVec_eq_zero]
  intro v hv0 hv
  have h0 := congrFun hv ⟨0, hn⟩
  simp only [transpose_rowSubmatrix_mulVec, Finset.sum_apply, Pi.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_one, Pi.zero_apply] at h0
  ext j
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hv0 k).mp h0 j (Finset.mem_univ j)

end SurjectiveSubmatrix

/-! ### 2. Coordinate-monotone norms and dual norms -/

section CoordinateMonotoneAndDualNorms

/-- A norm on `Fin m → ℝ` presented via `eY : (Fin m → ℝ) ≃ₗ[ℝ] Y` is *coordinate-monotone*
if `|u i| ≤ |v i|` for all `i : Fin m` implies `‖eY u‖ ≤ ‖eY v‖`. -/
def IsCoordinateMonotoneNorm {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y) : Prop :=
  ∀ u v : Fin m → ℝ, (∀ i, |u i| ≤ |v i|) → ‖eY u‖ ≤ ‖eY v‖

/-- Definitional equality for `PaperLib.Optimization.IsCoordinateMonotoneNorm`. -/
lemma isCoordinateMonotoneNorm_def {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y) :
    IsCoordinateMonotoneNorm eY =
      ∀ u v : Fin m → ℝ, (∀ i, |u i| ≤ |v i|) → ‖eY u‖ ≤ ‖eY v‖ := by
  rfl

/-- Characterization of `PaperLib.Optimization.IsCoordinateMonotoneNorm`. -/
@[grind =]
lemma isCoordinateMonotoneNorm_iff {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {eY : (Fin m → ℝ) ≃ₗ[ℝ] Y} :
    IsCoordinateMonotoneNorm eY ↔
      ∀ u v : Fin m → ℝ, (∀ i, |u i| ≤ |v i|) → ‖eY u‖ ≤ ‖eY v‖ :=
  Iff.rfl

/-- The standard supremum ($\ell_\infty$) norm on `Fin m → ℝ` is coordinate-monotone. -/
theorem isCoordinateMonotoneNorm_refl {m : ℕ} :
    IsCoordinateMonotoneNorm (LinearEquiv.refl ℝ (Fin m → ℝ)) := by
  intro u v huv
  simp only [LinearEquiv.refl_apply]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  exact (huv i).trans (Real.norm_eq_abs (v i) ▸ norm_le_pi_norm v i)

/-- The Euclidean ($\ell_2$) norm on `Fin m → ℝ` via `WithLp.linearEquiv 2 ℝ (Fin m → ℝ)` is
coordinate-monotone. -/
theorem isCoordinateMonotoneNorm_withLp_two {m : ℕ} :
    IsCoordinateMonotoneNorm (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm := by
  intro u v huv
  simp only [WithLp.linearEquiv_symm_apply, EuclideanSpace.norm_eq, Real.norm_eq_abs]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  exact sq_le_sq.mpr (by simpa [abs_abs] using huv i)

/-- Dual norm on `Fin d → ℝ` induced by a normed space `(E, eE)` via
`‖w‖_E^* = sup { ⟪w, x⟫ : x ∈ Fin d → ℝ, ‖eE x‖ ≤ 1 }`. -/
noncomputable def vecDualNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) (w : Fin d → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin d → ℝ, ‖eE x‖ ≤ 1 ∧ r = dotProduct w x}

/-- Definitional equality for `PaperLib.Optimization.vecDualNorm`. -/
lemma vecDualNorm_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) (w : Fin d → ℝ) :
    vecDualNorm eE w = sSup {r : ℝ | ∃ x : Fin d → ℝ, ‖eE x‖ ≤ 1 ∧ r = dotProduct w x} := by
  rfl

private lemma exists_norm_le_mul_equiv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖x‖ ≤ C * ‖eE x‖ := by
  have hfin : FiniteDimensional ℝ E := eE.finiteDimensional
  let L : E →L[ℝ] (Fin d → ℝ) := eE.symm.toContinuousLinearEquiv
  refine ⟨‖L‖, norm_nonneg L, fun x ↦ ?_⟩
  have hx : L (eE x) = x := eE.symm_apply_apply x
  simpa [hx] using L.le_opNorm (eE x)

private lemma isCompact_unitBall_equiv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) :
    IsCompact {x : Fin d → ℝ | ‖eE x‖ ≤ 1} := by
  have hfin : FiniteDimensional ℝ E := eE.finiteDimensional
  have hprop : ProperSpace E := FiniteDimensional.proper_real E
  let eC : (Fin d → ℝ) ≃L[ℝ] E := eE.toContinuousLinearEquiv
  have heq : {x : Fin d → ℝ | ‖eE x‖ ≤ 1} = eC ⁻¹' Metric.closedBall (0 : E) 1 := by
    ext x
    simp [eC, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact eC.toHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 1)

private lemma dualBallSet_nonempty {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) (w : Fin d → ℝ) :
    {r : ℝ | ∃ x : Fin d → ℝ, ‖eE x‖ ≤ 1 ∧ r = dotProduct w x}.Nonempty :=
  ⟨0, 0, by simp, by simp⟩

private lemma dualBallSet_bddAbove {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) (w : Fin d → ℝ) :
    BddAbove {r : ℝ | ∃ x : Fin d → ℝ, ‖eE x‖ ≤ 1 ∧ r = dotProduct w x} := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_mul_equiv eE
  refine ⟨(∑ i : Fin d, |w i|) * C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxC : ‖x‖ ≤ C := (hC x).trans (by simpa using mul_le_mul_of_nonneg_left hx hC0)
  calc dotProduct w x = ∑ i : Fin d, w i * x i := rfl
    _ ≤ ∑ i : Fin d, |w i| * C := Finset.sum_le_sum fun i _ ↦ by
        have hxi : |x i| ≤ C := (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans hxC
        calc w i * x i ≤ |w i * x i| := le_abs_self _
          _ = |w i| * |x i| := abs_mul _ _
          _ ≤ |w i| * C := mul_le_mul_of_nonneg_left hxi (abs_nonneg _)
    _ = (∑ i : Fin d, |w i|) * C := (Finset.sum_mul _ _ _).symm

/-- The dual norm `vecDualNorm eE w` is always nonnegative. -/
theorem vecDualNorm_nonneg {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) (w : Fin d → ℝ) :
    0 ≤ vecDualNorm eE w :=
  le_csSup (dualBallSet_bddAbove eE w) ⟨0, by simp, by simp⟩

/-- Dual norm attainment: for every `w : Fin d → ℝ`, there exists `x : Fin d → ℝ` with
`‖eE x‖ ≤ 1` and `dotProduct w x = vecDualNorm eE w`. -/
theorem exists_norm_le_one_dotProduct_eq_vecDualNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) (w : Fin d → ℝ) :
    ∃ x : Fin d → ℝ, ‖eE x‖ ≤ 1 ∧ dotProduct w x = vecDualNorm eE w := by
  let f : (Fin d → ℝ) → ℝ := fun x ↦ dotProduct w x
  have hf_cont : Continuous f := by
    have heq : f = fun x ↦ ∑ i : Fin d, w i * x i := rfl
    rw [heq]
    fun_prop
  obtain ⟨x₀, hx₀, hx₀_max⟩ :=
    (isCompact_unitBall_equiv eE).exists_isMaxOn ⟨0, by simp⟩ hf_cont.continuousOn
  refine ⟨x₀, hx₀, le_antisymm ?_ ?_⟩
  · exact le_csSup (dualBallSet_bddAbove eE w) ⟨x₀, hx₀, rfl⟩
  · refine csSup_le (dualBallSet_nonempty eE w) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx₀_max hx

/-- Generalized Cauchy–Schwarz / dual-pairing inequality
`dotProduct w x ≤ vecDualNorm eE w * ‖eE x‖`. -/
theorem dotProduct_le_vecDualNorm_mul_norm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) (w x : Fin d → ℝ) :
    dotProduct w x ≤ vecDualNorm eE w * ‖eE x‖ := by
  rcases (norm_nonneg (eE x)).eq_or_lt with h0 | hpos
  · have hx0 : x = 0 := eE.map_eq_zero_iff.mp (norm_eq_zero.mp h0.symm)
    simp [hx0]
  · let x' : Fin d → ℝ := ‖eE x‖⁻¹ • x
    have hx' : ‖eE x'‖ ≤ 1 := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hle : dotProduct w x' ≤ vecDualNorm eE w :=
      le_csSup (dualBallSet_bddAbove eE w) ⟨x', hx', rfl⟩
    have hdot : dotProduct w x' = ‖eE x‖⁻¹ * dotProduct w x := dotProduct_smul ‖eE x‖⁻¹ w x
    rw [hdot, inv_mul_le_iff₀ hpos] at hle
    simpa [mul_comm] using hle

/-- The dual norm of the zero vector is `0`. -/
@[simp]
theorem vecDualNorm_zero {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) :
    vecDualNorm eE 0 = 0 := by
  refine le_antisymm (csSup_le (dualBallSet_nonempty eE 0) ?_) (vecDualNorm_nonneg eE 0)
  rintro _ ⟨x, _, rfl⟩
  simp

/-- `vecDualNorm eE w = 0` if and only if `w = 0`. -/
@[simp]
theorem vecDualNorm_eq_zero_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) {w : Fin d → ℝ} :
    vecDualNorm eE w = 0 ↔ w = 0 := by
  classical
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, vecDualNorm_zero]⟩
  ext i
  have hle := dotProduct_le_vecDualNorm_mul_norm eE w (Pi.single i (w i))
  rw [h0, zero_mul] at hle
  have hsingle : dotProduct w (Pi.single i (w i)) = w i * w i := by
    simp [dotProduct, Pi.single_apply]
  rw [hsingle] at hle
  exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg (w i)))

/-- Negation invariance `vecDualNorm eE (-w) = vecDualNorm eE w`. -/
@[simp]
theorem vecDualNorm_neg {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) (w : Fin d → ℝ) :
    vecDualNorm eE (-w) = vecDualNorm eE w := by
  rw [vecDualNorm_def, vecDualNorm_def]
  refine congrArg sSup ?_
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, by simpa using hx, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, by simpa using hx, by simp⟩

private lemma vecDualNorm_smul_of_nonneg {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c) (w : Fin d → ℝ) :
    vecDualNorm eE (c • w) = c * vecDualNorm eE w := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · refine le_antisymm ?_ ?_
    · refine csSup_le (dualBallSet_nonempty eE (c • w)) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [smul_dotProduct]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (dualBallSet_bddAbove eE w) ⟨x, hx, rfl⟩) hc_pos.le
    · obtain ⟨x, hx, heq⟩ := exists_norm_le_one_dotProduct_eq_vecDualNorm eE w
      calc c * vecDualNorm eE w = c * dotProduct w x := by rw [heq]
        _ = dotProduct (c • w) x := (smul_dotProduct c w x).symm
        _ ≤ vecDualNorm eE (c • w) :=
            le_csSup (dualBallSet_bddAbove eE (c • w)) ⟨x, hx, rfl⟩

/-- Positive homogeneity `vecDualNorm eE (c • w) = |c| * vecDualNorm eE w`. -/
theorem vecDualNorm_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) (c : ℝ) (w : Fin d → ℝ) :
    vecDualNorm eE (c • w) = |c| * vecDualNorm eE w := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, vecDualNorm_smul_of_nonneg eE hc]
  · have heq : c • w = (-c) • (-w) := by simp
    rw [heq, vecDualNorm_smul_of_nonneg eE (neg_nonneg.mpr hc), vecDualNorm_neg, abs_of_nonpos hc]

/-- Triangle inequality for `vecDualNorm eE`. -/
theorem vecDualNorm_add_le {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) (w₁ w₂ : Fin d → ℝ) :
    vecDualNorm eE (w₁ + w₂) ≤ vecDualNorm eE w₁ + vecDualNorm eE w₂ := by
  obtain ⟨x, hx, heq⟩ := exists_norm_le_one_dotProduct_eq_vecDualNorm eE (w₁ + w₂)
  rw [← heq, add_dotProduct]
  have h1 := (dotProduct_le_vecDualNorm_mul_norm eE w₁ x).trans
    (mul_le_mul_of_nonneg_left hx (vecDualNorm_nonneg eE w₁))
  have h2 := (dotProduct_le_vecDualNorm_mul_norm eE w₂ x).trans
    (mul_le_mul_of_nonneg_left hx (vecDualNorm_nonneg eE w₂))
  linarith

/-- Continuity of `vecDualNorm eE : (Fin d → ℝ) → ℝ`. -/
theorem continuous_vecDualNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) :
    Continuous (vecDualNorm eE) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_mul_equiv eE
  let L : NNReal := ⟨(Fintype.card (Fin d) : ℝ) * C, by positivity⟩
  refine LipschitzWith.continuous (K := L) fun w₁ w₂ ↦ ?_
  rw [edist_dist, dist_eq_norm, Real.norm_eq_abs, edist_dist, dist_eq_norm]
  have hsub1 : vecDualNorm eE w₁ - vecDualNorm eE w₂ ≤ vecDualNorm eE (w₁ - w₂) := by
    have h := vecDualNorm_add_le eE (w₁ - w₂) w₂
    rw [sub_add_cancel] at h
    linarith
  have hsub2 : vecDualNorm eE w₂ - vecDualNorm eE w₁ ≤ vecDualNorm eE (w₁ - w₂) := by
    have h := vecDualNorm_add_le eE (w₂ - w₁) w₁
    rw [sub_add_cancel, show w₂ - w₁ = -(w₁ - w₂) by abel, vecDualNorm_neg] at h
    linarith
  have habs : |vecDualNorm eE w₁ - vecDualNorm eE w₂| ≤ vecDualNorm eE (w₁ - w₂) :=
    abs_le.mpr ⟨by linarith, hsub1⟩
  have hbound : vecDualNorm eE (w₁ - w₂) ≤ (L : ℝ) * ‖w₁ - w₂‖ := by
    obtain ⟨x, hx, heq⟩ := exists_norm_le_one_dotProduct_eq_vecDualNorm eE (w₁ - w₂)
    rw [← heq]
    have hxC : ‖x‖ ≤ C := (hC x).trans (by simpa using mul_le_mul_of_nonneg_left hx hC0)
    calc dotProduct (w₁ - w₂) x = ∑ i : Fin d, (w₁ - w₂) i * x i := rfl
      _ ≤ ∑ _i : Fin d, ‖w₁ - w₂‖ * C := Finset.sum_le_sum fun i _ ↦ by
          have hwi : |(w₁ - w₂) i| ≤ ‖w₁ - w₂‖ :=
            Real.norm_eq_abs ((w₁ - w₂) i) ▸ norm_le_pi_norm (w₁ - w₂) i
          have hxi : |x i| ≤ C := (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans hxC
          calc (w₁ - w₂) i * x i ≤ |(w₁ - w₂) i * x i| := le_abs_self _
            _ = |(w₁ - w₂) i| * |x i| := abs_mul _ _
            _ ≤ ‖w₁ - w₂‖ * C :=
                mul_le_mul hwi hxi (abs_nonneg _) (norm_nonneg _)
      _ = (L : ℝ) * ‖w₁ - w₂‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          change (d : ℝ) * (‖w₁ - w₂‖ * C) = ((Fintype.card (Fin d) : ℝ) * C) * ‖w₁ - w₂‖
          simp only [Fintype.card_fin]
          ring
  exact (ENNReal.ofReal_le_ofReal (habs.trans hbound)).trans_eq
    (by rw [ENNReal.ofReal_mul (NNReal.coe_nonneg L), ENNReal.ofReal_coe_nnreal])

private lemma le_vecDualNorm_of_forall_dotProduct_le {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (eE : (Fin d → ℝ) ≃ₗ[ℝ] E) {w : Fin d → ℝ} {c : ℝ}
    (hc : ∀ x : Fin d → ℝ, ‖eE x‖ ≤ 1 → dotProduct w x ≤ c) :
    vecDualNorm eE w ≤ c := by
  refine csSup_le (dualBallSet_nonempty eE w) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hc x hx

/-- Zero-extension of a vector `v : J → ℝ` indexed by `J : Finset (Fin m)` to `Fin m → ℝ`. -/
def zeroExtendVec {m : ℕ} (J : Finset (Fin m)) (v : J → ℝ) : Fin m → ℝ :=
  fun i ↦ if hi : i ∈ J then v ⟨i, hi⟩ else 0

/-- Definitional equality for `PaperLib.Optimization.zeroExtendVec`. -/
lemma zeroExtendVec_def {m : ℕ} (J : Finset (Fin m)) (v : J → ℝ) :
    zeroExtendVec J v = fun i ↦ if hi : i ∈ J then v ⟨i, hi⟩ else 0 := by
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.zeroExtendVec`. -/
@[simp, grind =]
lemma zeroExtendVec_apply {m : ℕ} (J : Finset (Fin m)) (v : J → ℝ) (i : Fin m) :
    zeroExtendVec J v i = if hi : i ∈ J then v ⟨i, hi⟩ else 0 := by
  rfl

/-- Inner product pairing with `zeroExtendVec J v` restricts to the coordinates in `J`. -/
lemma dotProduct_zeroExtendVec {m : ℕ} (J : Finset (Fin m)) (v : J → ℝ) (y : Fin m → ℝ) :
    dotProduct (zeroExtendVec J v) y = dotProduct v (fun j : J ↦ y j.1) := by
  rw [dotProduct, dotProduct,
    ← Finset.sum_subset (Finset.subset_univ J) (fun i _ hi ↦ by simp [zeroExtendVec_apply, hi]),
    ← Finset.sum_coe_sort J]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [zeroExtendVec_apply, j.2]

/-- Restricted dual norm on `J → ℝ` induced by `(Y, eY)` via zero-extension `zeroExtendVec J`. -/
noncomputable def submatrixDualNorm {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y) (J : Finset (Fin m)) (v : J → ℝ) : ℝ :=
  vecDualNorm eY (zeroExtendVec J v)

/-- Definitional equality for `PaperLib.Optimization.submatrixDualNorm`. -/
lemma submatrixDualNorm_def {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y) (J : Finset (Fin m)) (v : J → ℝ) :
    submatrixDualNorm eY J v = vecDualNorm eY (zeroExtendVec J v) := by
  rfl

/-- Supremum formula `submatrixDualNorm eY J v = sup { ⟪v, y_J⟫ : ‖eY y‖ ≤ 1 }`. -/
theorem submatrixDualNorm_eq_sSup {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y) (J : Finset (Fin m)) (v : J → ℝ) :
    submatrixDualNorm eY J v =
      sSup {r : ℝ | ∃ y : Fin m → ℝ, ‖eY y‖ ≤ 1 ∧ r = dotProduct v (fun j : J ↦ y j.1)} := by
  rw [submatrixDualNorm_def, vecDualNorm_def]
  simp_rw [dotProduct_zeroExtendVec]

/-- The restricted dual norm `submatrixDualNorm eY J v` is always nonnegative. -/
theorem submatrixDualNorm_nonneg {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y) (J : Finset (Fin m)) (v : J → ℝ) :
    0 ≤ submatrixDualNorm eY J v :=
  vecDualNorm_nonneg eY (zeroExtendVec J v)

/-- `submatrixDualNorm eY J v = 0` if and only if `v = 0`. -/
@[simp]
theorem submatrixDualNorm_eq_zero_iff {m : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y) (J : Finset (Fin m)) {v : J → ℝ} :
    submatrixDualNorm eY J v = 0 ↔ v = 0 := by
  rw [submatrixDualNorm_def, vecDualNorm_eq_zero_iff]
  refine ⟨fun h0 ↦ funext fun j ↦ ?_, fun h0 ↦ by ext i; simp [h0, zeroExtendVec_apply]⟩
  have hj := congrFun h0 j.1
  simpa [zeroExtendVec_apply, j.2] using hj

/-- Positive homogeneity `submatrixDualNorm eY J (c • v) = |c| * submatrixDualNorm eY J v`. -/
theorem submatrixDualNorm_smul {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y) (J : Finset (Fin m)) (c : ℝ) (v : J → ℝ) :
    submatrixDualNorm eY J (c • v) = |c| * submatrixDualNorm eY J v := by
  have heq : zeroExtendVec J (c • v) = c • zeroExtendVec J v := by
    ext i
    simp only [zeroExtendVec_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [submatrixDualNorm_def, heq, vecDualNorm_smul, submatrixDualNorm_def]

/-- Dual pairing bound `dotProduct v (fun j : J ↦ y j.1) ≤ submatrixDualNorm eY J v * ‖eY y‖`. -/
theorem dotProduct_subvec_le_submatrixDualNorm_mul_norm {m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (J : Finset (Fin m)) (v : J → ℝ) (y : Fin m → ℝ) :
    dotProduct v (fun j : J ↦ y j.1) ≤ submatrixDualNorm eY J v * ‖eY y‖ := by
  rw [← dotProduct_zeroExtendVec, submatrixDualNorm_def]
  exact dotProduct_le_vecDualNorm_mul_norm eY (zeroExtendVec J v) y

/-- Dual norm attainment for `submatrixDualNorm eY J v`. -/
theorem exists_norm_le_one_dotProduct_subvec_eq_submatrixDualNorm {m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (J : Finset (Fin m)) (v : J → ℝ) :
    ∃ y : Fin m → ℝ, ‖eY y‖ ≤ 1 ∧ dotProduct v (fun j : J ↦ y j.1) = submatrixDualNorm eY J v := by
  obtain ⟨y, hy, heq⟩ := exists_norm_le_one_dotProduct_eq_vecDualNorm eY (zeroExtendVec J v)
  exact ⟨y, hy, by rwa [← dotProduct_zeroExtendVec]⟩

/-- Continuity of `submatrixDualNorm eY J : (J → ℝ) → ℝ`. -/
theorem continuous_submatrixDualNorm {m : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y) (J : Finset (Fin m)) :
    Continuous (submatrixDualNorm eY J) := by
  have hlin : Continuous (zeroExtendVec J) := by
    refine continuous_pi fun i ↦ ?_
    simp only [zeroExtendVec_apply]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  exact (continuous_vecDualNorm eY).comp hlin

end CoordinateMonotoneAndDualNorms

/-! ### 3. Peña–Vera–Zuluaga minimax and combinatorial characterization -/

section PenaVeraZuluaga

private lemma exists_min_dual_unit_sphere {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) {J : Finset (Fin m)} (hJne : J.Nonempty) :
    ∃ vStar : J → ℝ, 0 ≤ vStar ∧ submatrixDualNorm eY J vStar = 1 ∧
      ∀ v : J → ℝ, 0 ≤ v → submatrixDualNorm eY J v = 1 →
        vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ vStar) ≤
          vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ v) := by
  classical
  obtain ⟨j₀, hj₀⟩ := hJne
  let u₀ : J → ℝ := Pi.single ⟨j₀, hj₀⟩ 1
  have hu₀_mem : u₀ ∈ Metric.sphere (0 : J → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_) ?_
    · dsimp only [u₀]
      by_cases hj : j = ⟨j₀, hj₀⟩
      · subst hj; simp
      · simp [hj]
    · have h0 : ‖u₀ ⟨j₀, hj₀⟩‖ ≤ ‖u₀‖ := norm_le_pi_norm u₀ ⟨j₀, hj₀⟩
      simpa [u₀] using h0
  obtain ⟨vmin, hvmin_mem, hvmin_min⟩ :=
    (isCompact_sphere (0 : J → ℝ) 1).exists_isMinOn ⟨u₀, hu₀_mem⟩
      (continuous_submatrixDualNorm eY J).continuousOn
  let δ : ℝ := submatrixDualNorm eY J vmin
  have hδ_pos : 0 < δ := by
    refine lt_of_le_of_ne (submatrixDualNorm_nonneg eY J vmin) (Ne.symm ?_)
    intro h0
    have hv0 : vmin = 0 := (submatrixDualNorm_eq_zero_iff eY J).mp h0
    rw [Metric.mem_sphere, hv0, dist_zero_right, norm_zero] at hvmin_mem
    norm_num at hvmin_mem
  let K : Set (J → ℝ) := {v : J → ℝ | 0 ≤ v ∧ submatrixDualNorm eY J v = 1}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {v : J → ℝ | 0 ≤ v} := by
      have heq : {v : J → ℝ | 0 ≤ v} = ⋂ j : J, {v : J → ℝ | 0 ≤ v j} := by
        ext v; simp [Pi.le_def]
      rw [heq]
      exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {v : J → ℝ | submatrixDualNorm eY J v = 1} :=
      isClosed_eq (continuous_submatrixDualNorm eY J) continuous_const
    exact h1.inter h2
  have hK_sub : K ⊆ Metric.closedBall (0 : J → ℝ) δ⁻¹ := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases (norm_nonneg v).eq_or_lt with h0 | hv_pos
    · rw [← h0]; exact inv_nonneg.mpr hδ_pos.le
    · have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : J → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hv_pos.ne']
      have hle : δ ≤ submatrixDualNorm eY J (‖v‖⁻¹ • v) := hvmin_min hunit
      rw [submatrixDualNorm_smul, abs_of_nonneg (inv_nonneg.mpr hv_pos.le), hv.2,
        mul_one] at hle
      exact (le_inv_comm₀ hδ_pos hv_pos).mp hle
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : J → ℝ) δ⁻¹).of_isClosed_subset
    hK_closed hK_sub
  let c₀ : ℝ := submatrixDualNorm eY J u₀
  have hc₀_pos : 0 < c₀ := by
    refine lt_of_le_of_ne (submatrixDualNorm_nonneg eY J u₀) (Ne.symm ?_)
    intro h0
    have hu0 : u₀ = 0 := (submatrixDualNorm_eq_zero_iff eY J).mp h0
    have h1 := congrFun hu0 ⟨j₀, hj₀⟩
    simp [u₀] at h1
  let v₀ : J → ℝ := c₀⁻¹ • u₀
  have hv₀_mem : v₀ ∈ K := by
    refine ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr hc₀_pos.le) ?_, ?_⟩
    · dsimp only [u₀]
      by_cases hj : j = ⟨j₀, hj₀⟩
      · subst hj; simp
      · simp [hj]
    · rw [submatrixDualNorm_smul, abs_of_nonneg (inv_nonneg.mpr hc₀_pos.le)]
      exact inv_mul_cancel₀ hc₀_pos.ne'
  have hobj_cont : Continuous (fun v : J → ℝ ↦ vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ v)) := by
    have hmul_cont : Continuous (fun v : J → ℝ ↦ (rowSubmatrix A J)ᵀ *ᵥ v) := by
      refine continuous_pi fun k ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact (continuous_vecDualNorm eX).comp hmul_cont
  obtain ⟨vStar, hvStar_mem, hvStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨v₀, hv₀_mem⟩ hobj_cont.continuousOn
  exact ⟨vStar, hvStar_mem.1, hvStar_mem.2, fun v hv0 hv1 ↦ hvStar_min ⟨hv0, hv1⟩⟩

private lemma sInf_dual_unit_sphere_pos {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) {J : Finset (Fin m)}
    (hJne : J.Nonempty) (hJ : IsSurjectiveSubmatrix A J) :
    0 < sInf {r : ℝ | ∃ v : J → ℝ, 0 ≤ v ∧ submatrixDualNorm eY J v = 1 ∧
      r = vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ v)} := by
  let S_dual : Set ℝ := {r : ℝ | ∃ v : J → ℝ, 0 ≤ v ∧ submatrixDualNorm eY J v = 1 ∧
    r = vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ v)}
  obtain ⟨vStar, hvStar0, hvStar1, hvStar_min⟩ := exists_min_dual_unit_sphere eX eY A hJne
  have hS_dual_ne : S_dual.Nonempty :=
    ⟨vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ vStar), vStar, hvStar0, hvStar1, rfl⟩
  have hS_dual_bdd : BddBelow S_dual :=
    ⟨0, by rintro _ ⟨v, _, _, rfl⟩; exact vecDualNorm_nonneg eX _⟩
  have hsInf_eq : sInf S_dual = vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ vStar) := by
    refine le_antisymm (csInf_le hS_dual_bdd ⟨vStar, hvStar0, hvStar1, rfl⟩)
      (le_csInf hS_dual_ne ?_)
    rintro _ ⟨v, hv0, hv1, rfl⟩
    exact hvStar_min v hv0 hv1
  change 0 < sInf S_dual
  rw [hsInf_eq]
  refine lt_of_le_of_ne (vecDualNorm_nonneg eX _) (Ne.symm ?_)
  intro h0
  have hAv : (rowSubmatrix A J)ᵀ *ᵥ vStar = 0 := (vecDualNorm_eq_zero_iff eX).mp h0
  have hv0 : vStar = 0 :=
    (isSurjectiveSubmatrix_iff_forall_transpose_mulVec_eq_zero A J).mp hJ vStar hvStar0 hAv
  rw [hv0, submatrixDualNorm_def, show zeroExtendVec J 0 = 0 by ext i; simp,
    vecDualNorm_zero] at hvStar1
  norm_num at hvStar1

/-- Subproblem Hoffman modulus $H_J(A)$ associated with a row subset `J : Finset (Fin m)`,
defined as `(inf { ‖A_Jᵀ v‖_X^* : v ≥ 0, ‖v‖_{Y_J}^* = 1 })⁻¹` when `J.Nonempty` and
`IsSurjectiveSubmatrix A J` (where the compact-sphere minimum is strictly positive), and as `0`
when `J = ∅` or `¬ IsSurjectiveSubmatrix A J`. -/
noncomputable def submatrixHoffmanConstant {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) : ℝ := by
  classical
  exact if J.Nonempty ∧ IsSurjectiveSubmatrix A J then
    1 / sInf {r : ℝ | ∃ v : J → ℝ, 0 ≤ v ∧ submatrixDualNorm eY J v = 1 ∧
      r = vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ v)}
  else 0

/-- Definitional equality for `PaperLib.Optimization.submatrixHoffmanConstant`. -/
lemma submatrixHoffmanConstant_def {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    submatrixHoffmanConstant eX eY A J = by
      classical
      exact if J.Nonempty ∧ IsSurjectiveSubmatrix A J then
        1 / sInf {r : ℝ | ∃ v : J → ℝ, 0 ≤ v ∧ submatrixDualNorm eY J v = 1 ∧
          r = vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ v)}
      else 0 := by
  rfl

/-- On any nonempty `A`-surjective subset `J`, `submatrixHoffmanConstant eX eY A J` equals
`1 / sInf { ‖A_Jᵀ v‖_X^* : v ≥ 0, ‖v‖_{Y_J}^* = 1 }`. -/
theorem submatrixHoffmanConstant_of_surjective {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) {J : Finset (Fin m)}
    (hJne : J.Nonempty) (hJ : IsSurjectiveSubmatrix A J) :
    submatrixHoffmanConstant eX eY A J =
      1 / sInf {r : ℝ | ∃ v : J → ℝ, 0 ≤ v ∧ submatrixDualNorm eY J v = 1 ∧
        r = vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ v)} := by
  classical
  rw [submatrixHoffmanConstant_def, ite_eq_left ⟨hJne, hJ⟩]

/-- When `J` is not `A`-surjective, `submatrixHoffmanConstant eX eY A J = 0`. -/
theorem submatrixHoffmanConstant_of_not_surjective {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) {J : Finset (Fin m)} (hJ : ¬ IsSurjectiveSubmatrix A J) :
    submatrixHoffmanConstant eX eY A J = 0 := by
  classical
  rw [submatrixHoffmanConstant_def, ite_eq_right fun h ↦ hJ h.2]

/-- For the empty row subset `∅`, the subproblem Hoffman modulus vanishes. -/
@[simp]
theorem submatrixHoffmanConstant_empty {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    submatrixHoffmanConstant eX eY A ∅ = 0 := by
  classical
  rw [submatrixHoffmanConstant_def, ite_eq_right fun h ↦ Finset.not_nonempty_empty h.1]

/-- For any nonempty `A`-surjective subset `J`, `0 < submatrixHoffmanConstant eX eY A J`. -/
theorem submatrixHoffmanConstant_pos_of_surjective {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) {J : Finset (Fin m)}
    (hJne : J.Nonempty) (hJ : IsSurjectiveSubmatrix A J) :
    0 < submatrixHoffmanConstant eX eY A J := by
  rw [submatrixHoffmanConstant_of_surjective eX eY A hJne hJ]
  exact one_div_pos.mpr (sInf_dual_unit_sphere_pos eX eY A hJne hJ)

/-- The subproblem Hoffman modulus `submatrixHoffmanConstant eX eY A J` is always nonnegative. -/
theorem submatrixHoffmanConstant_nonneg {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    0 ≤ submatrixHoffmanConstant eX eY A J := by
  classical
  by_cases h : J.Nonempty ∧ IsSurjectiveSubmatrix A J
  · exact (submatrixHoffmanConstant_pos_of_surjective eX eY A h.1 h.2).le
  · rw [submatrixHoffmanConstant_def, ite_eq_right h]

private lemma exists_dual_certificate_of_dist_pos {ι : Type*} [Fintype ι]
    {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (B : Matrix ι (Fin n) ℝ) (d : ι → ℝ)
    (hne : (Matrix.matrixPolyhedron B d).Nonempty) (u : Fin n → ℝ)
    (hr : 0 < pointPolyhedronDist eX (Matrix.matrixPolyhedron B d) u) :
    ∃ (I : Finset ι) (μ : ι → ℝ),
      LinearIndependent ℝ (fun i : I ↦ B i.1) ∧
      (∀ i : ι, 0 ≤ μ i) ∧
      (∀ i : ι, i ∉ I → μ i = 0) ∧
      0 < ∑ i ∈ I, μ i * ((B *ᵥ u) i - d i) ∧
      pointPolyhedronDist eX (Matrix.matrixPolyhedron B d) u * vecDualNorm eX (Bᵀ *ᵥ μ) ≤
        ∑ i ∈ I, μ i * ((B *ᵥ u) i - d i) := by
  classical
  let r : ℝ := pointPolyhedronDist eX (Matrix.matrixPolyhedron B d) u
  let φX : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let eC : (Fin n → ℝ) ≃L[ℝ] X := eX.toContinuousLinearEquiv
  let φC : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := φX.toContinuousLinearEquiv
  have hinner_eq (i : ι) (x : Fin n → ℝ) : ⟪φX (B i), φX x⟫ = (B *ᵥ x) i := by
    rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  let U : Set (EuclideanSpace ℝ (Fin n)) := {z | ‖eX (u - φX.symm z)‖ < r}
  let P_E : Set (EuclideanSpace ℝ (Fin n)) := {z | ∀ i : ι, ⟪φX (B i), z⟫ ≤ d i}
  have hU_conv : Convex ℝ U := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, U] at hz₁ hz₂ ⊢
    have hlin : u - φX.symm (a • z₁ + b • z₂) =
        a • (u - φX.symm z₁) + b • (u - φX.symm z₂) := by
      calc u - φX.symm (a • z₁ + b • z₂)
          = (a + b) • u - (a • φX.symm z₁ + b • φX.symm z₂) := by
              rw [hab, one_smul, map_add, map_smul, map_smul]
        _ = a • (u - φX.symm z₁) + b • (u - φX.symm z₂) := by
              rw [add_smul, smul_sub, smul_sub]
              abel
    rw [hlin, map_add, map_smul, map_smul]
    calc ‖a • eX (u - φX.symm z₁) + b • eX (u - φX.symm z₂)‖
        ≤ ‖a • eX (u - φX.symm z₁)‖ + ‖b • eX (u - φX.symm z₂)‖ := norm_add_le _ _
      _ = a * ‖eX (u - φX.symm z₁)‖ + b * ‖eX (u - φX.symm z₂)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * r + b * r := by
          rcases ha.eq_or_lt with rfl | ha_pos
          · rw [zero_add] at hab; subst hab; simpa using hz₂
          · rcases hb.eq_or_lt with rfl | hb_pos
            · rw [add_zero] at hab; subst hab; simpa using hz₁
            · exact add_lt_add (mul_lt_mul_of_pos_left hz₁ ha_pos)
                (mul_lt_mul_of_pos_left hz₂ hb_pos)
      _ = r := by linear_combination r * hab
  have hU_open : IsOpen U := by
    have heq : U = {z : EuclideanSpace ℝ (Fin n) | ‖eC (u - φC.symm z)‖ < r} := rfl
    rw [heq]
    exact isOpen_lt (by fun_prop) continuous_const
  have hPE_conv : Convex ℝ P_E :=
    (TauCeti.isConvexPolyhedron_halfspaceInter (fun i ↦ φX (B i)) d).convex
  have hdisj : Disjoint U P_E := by
    rw [Set.disjoint_left]
    intro z hzU hzP
    have hxP : φX.symm z ∈ Matrix.matrixPolyhedron B d := fun i ↦ by
      have := hzP i
      rwa [← φX.apply_symm_apply z, hinner_eq] at this
    exact not_lt_of_ge (pointPolyhedronDist_le eX hxP u) hzU
  obtain ⟨f, u_sep, hfU, hfP⟩ := geometric_hahn_banach_open hU_conv hU_open hPE_conv hdisj
  let w_E : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hf_eq (z : EuclideanSpace ℝ (Fin n)) : f z = ⟪w_E, z⟫ := by simp [w_E]
  let w : Fin n → ℝ := φX.symm w_E
  have hw_dot (ξ : Fin n → ℝ) : dotProduct w ξ = ⟪w_E, φX ξ⟫ := by
    have hw_eq : φX w = w_E := φX.apply_symm_apply w_E
    rw [← hw_eq, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  obtain ⟨xStar, hxStar, hxStar_dist⟩ :=
    exists_nearest_mem_of_isClosed eX (Matrix.isClosed_matrixPolyhedron B d) hne u
  let zStar : EuclideanSpace ℝ (Fin n) := φX xStar
  have hzStar_P : zStar ∈ P_E := fun i ↦ by
    rw [hinner_eq]
    exact hxStar i
  have hf_le : ∀ z : EuclideanSpace ℝ (Fin n), ‖eX (u - φX.symm z)‖ ≤ r → f z ≤ u_sep := by
    intro z hz
    by_contra hgt
    push Not at hgt
    let ε : ℝ := f z - u_sep
    have hε : 0 < ε := sub_pos.mpr hgt
    let y : EuclideanSpace ℝ (Fin n) := z - φX u
    have hfz : f z = f (φX u) + f y := by
      have : z = φX u + y := by simp [y]
      rw [this, map_add]
    obtain ⟨k, hk⟩ := exists_nat_gt (|f y| / ε)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let t : ℝ := (k : ℝ) / ((k : ℝ) + 1)
    have ht_nonneg : 0 ≤ t := div_nonneg (Nat.cast_nonneg k) hk1_pos.le
    have ht_lt : t < 1 := (div_lt_one hk1_pos).mpr (by linarith)
    let zt : EuclideanSpace ℝ (Fin n) := φX u + t • y
    have hzt_mem : zt ∈ U := by
      simp only [Set.mem_ofPred_eq, U]
      have hsub : u - φX.symm zt = t • (u - φX.symm z) := by
        simp only [zt, y, map_add, map_sub, map_smul, φX.symm_apply_apply]
        rw [smul_sub, smul_sub]
        abel
      rw [hsub, map_smul, norm_smul, Real.norm_of_nonneg ht_nonneg]
      calc t * ‖eX (u - φX.symm z)‖ ≤ t * r := mul_le_mul_of_nonneg_left hz ht_nonneg
        _ < 1 * r := mul_lt_mul_of_pos_right ht_lt hr
        _ = r := one_mul r
    have hft : f zt < u_sep := hfU zt hzt_mem
    have hft_eq : f zt = f (φX u) + t * f y := by simp [zt]
    have h1t : 1 - t = 1 / ((k : ℝ) + 1) := by
      dsimp only [t]
      field_simp [hk1_pos.ne']
      ring
    have hfy_le : f y ≤ |f y| := le_abs_self _
    have hprod_le : (1 / ((k : ℝ) + 1)) * f y ≤ |f y| / ((k : ℝ) + 1) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hfy_le hk1_pos.le
    have hdiv_lt : |f y| / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hk1_pos]
      have hk' : |f y| < ↑k * ε := (div_lt_iff₀ hε).mp hk
      nlinarith
    have hcomb : ε < (1 - t) * f y := by linarith [hft_eq, hfz]
    rw [h1t] at hcomb
    linarith [hcomb, hprod_le, hdiv_lt]
  have hf_zStar : f zStar = u_sep := by
    refine le_antisymm (hf_le zStar ?_) (hfP zStar hzStar_P)
    simpa [zStar] using hxStar_dist.le
  have hu_mem : φX u ∈ U := by
    simp only [Set.mem_ofPred_eq, U, φX.symm_apply_apply, sub_self, map_zero, norm_zero]
    exact hr
  have hw_pos : 0 < dotProduct w (xStar - u) := by
    have hlt : f (φX u) < f zStar := by rw [hf_zStar]; exact hfU (φX u) hu_mem
    have hdiff : f zStar - f (φX u) = dotProduct w (xStar - u) := by
      rw [hf_eq, hf_eq, ← inner_sub_right, ← map_sub, hw_dot]
    linarith
  have hdual_le : r * vecDualNorm eX w ≤ dotProduct w (xStar - u) := by
    rw [← le_div_iff₀' hr]
    refine le_vecDualNorm_of_forall_dotProduct_le eX fun ξ hξ ↦ ?_
    let zξ : EuclideanSpace ℝ (Fin n) := φX u + r • φX ξ
    have hzξ_le : ‖eX (u - φX.symm zξ)‖ ≤ r := by
      have hsub : u - φX.symm zξ = -(r • ξ) := by
        simp only [zξ, map_add, map_smul, φX.symm_apply_apply]
        abel
      rw [hsub, map_neg, norm_neg, map_smul, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hξ
    have hfzξ : f zξ ≤ u_sep := hf_le zξ hzξ_le
    have hfzξ_eq : f zξ = f (φX u) + r * f (φX ξ) := by simp [zξ]
    have hdiff : f zStar - f (φX u) = dotProduct w (xStar - u) := by
      rw [hf_eq, hf_eq, ← inner_sub_right, ← map_sub, hw_dot]
    have hξ_eq : f (φX ξ) = dotProduct w ξ := by rw [hf_eq, hw_dot]
    rw [hξ_eq] at hfzξ_eq
    have hr' : 0 < r := hr
    change dotProduct w ξ ≤ dotProduct w (xStar - u) / r
    rw [le_div_iff₀' hr']
    linarith [hf_zStar, hfzξ_eq, hdiff]
  obtain ⟨c₀, hc₀_nonneg, hc₀_inact, hv_sum⟩ :=
    TauCeti.mem_active_cone_of_forall_inner_le_zero (fun i ↦ φX (B i)) d
      (fun i ↦ by rw [hinner_eq]; exact hxStar i)
      (fun z hz ↦ by
        rw [inner_neg_left, neg_nonpos, inner_sub_right, ← hf_eq, ← hf_eq, hf_zStar]
        exact sub_nonneg.mpr (hfP z hz))
  obtain ⟨I, μ, hI_li_E, hμ_nonneg, hμ_notMem, hμ_supp, hvμ⟩ :=
    TauCeti.exists_linearIndependent_nonneg_sum_eq hc₀_nonneg hv_sum
  have hI_li : LinearIndependent ℝ (fun i : I ↦ B i.1) := by
    rw [Fintype.linearIndependent_iff] at hI_li_E ⊢
    intro g hg
    apply hI_li_E g
    have hmap : φX (∑ i : I, g i • B i.1) = 0 := by rw [hg, map_zero]
    simpa [map_sum, map_smul] using hmap
  have hw_eq_neg : w = -(Bᵀ *ᵥ μ) := by
    have hsymm := congrArg φX.symm hvμ
    simp only [map_neg, map_sum, map_smul, φX.symm_apply_apply] at hsymm
    have hsum_all : ∑ i ∈ I, μ i • B i = ∑ i : ι, μ i • B i :=
      Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hμ_notMem i hi]
    have hBμ : Bᵀ *ᵥ μ = ∑ i : ι, μ i • B i := by
      ext k
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum_all, ← hBμ] at hsymm
    exact neg_eq_iff_eq_neg.mp hsymm
  have hcomp_sum : dotProduct w (xStar - u) = ∑ i ∈ I, μ i * ((B *ᵥ u) i - d i) := by
    rw [hw_eq_neg, neg_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    have hsub : -(μ ⬝ᵥ (B *ᵥ (xStar - u))) =
        ∑ i : ι, μ i * ((B *ᵥ u) i - (B *ᵥ xStar) i) := by
      rw [dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec_sub, Pi.sub_apply]
      ring
    rw [hsub]
    have hterm (i : ι) : μ i * ((B *ᵥ u) i - (B *ᵥ xStar) i) = μ i * ((B *ᵥ u) i - d i) := by
      rcases (hxStar i).eq_or_lt with heq | hlt
      · rw [heq]
      · have hc0 : c₀ i = 0 := hc₀_inact i (by rwa [hinner_eq])
        simp [hμ_supp i hc0]
    simp_rw [hterm]
    exact (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hμ_notMem i hi]).symm
  refine ⟨I, μ, hI_li, hμ_nonneg, hμ_notMem, ?_, ?_⟩
  · rwa [← hcomp_sum]
  · change r * vecDualNorm eX (Bᵀ *ᵥ μ) ≤ ∑ i ∈ I, μ i * ((B *ᵥ u) i - d i)
    rw [← hcomp_sum, ← vecDualNorm_neg eX (Bᵀ *ᵥ μ), ← hw_eq_neg]
    exact hdual_le

/-- For any `A`-surjective row subset `J` and any `y` in the primal `eY`-unit ball `‖eY y‖ ≤ 1`,
the distance from `0` to `{x | rowSubmatrix A J *ᵥ x ≤ y_J}` is bounded above by
`submatrixHoffmanConstant eX eY A J`. -/
theorem pointPolyhedronDist_zero_le_submatrixHoffmanConstant {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) {J : Finset (Fin m)}
    (hJ : IsSurjectiveSubmatrix A J) {y : Fin m → ℝ} (hy : ‖eY y‖ ≤ 1) :
    pointPolyhedronDist eX
        (Matrix.matrixPolyhedron (rowSubmatrix A J) (fun j : J ↦ y j.1)) 0 ≤
      submatrixHoffmanConstant eX eY A J := by
  by_cases hJne : J.Nonempty
  · let P_J := Matrix.matrixPolyhedron (rowSubmatrix A J) (fun j : J ↦ y j.1)
    let r : ℝ := pointPolyhedronDist eX P_J 0
    rcases (pointPolyhedronDist_nonneg eX P_J 0).eq_or_lt with hr0 | hr_pos
    · rw [← hr0]; exact submatrixHoffmanConstant_nonneg eX eY A J
    · classical
      let S_dual : Set ℝ := {s : ℝ | ∃ v : J → ℝ, 0 ≤ v ∧ submatrixDualNorm eY J v = 1 ∧
        s = vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ v)}
      have hS_dual_bdd : BddBelow S_dual :=
        ⟨0, by rintro _ ⟨v, _, _, rfl⟩; exact vecDualNorm_nonneg eX _⟩
      have hsInf_pos : 0 < sInf S_dual := sInf_dual_unit_sphere_pos eX eY A hJne hJ
      have hne_J : P_J.Nonempty := hJ (fun j : J ↦ y j.1)
      obtain ⟨I, μ, _, hμ0, hμ_notMem, hpos_sum, hcert⟩ :=
        exists_dual_certificate_of_dist_pos eX (rowSubmatrix A J) (fun j : J ↦ y j.1)
          hne_J 0 hr_pos
      have hsum_eq : ∑ j ∈ I, μ j * ((rowSubmatrix A J *ᵥ 0) j - y j.1) =
          dotProduct μ (fun j : J ↦ (-y) j.1) := by
        have hsub : ∑ j ∈ I, μ j * ((rowSubmatrix A J *ᵥ 0) j - y j.1) =
            ∑ j : J, μ j * ((rowSubmatrix A J *ᵥ 0) j - y j.1) :=
          Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [hμ_notMem j hj]
        rw [hsub, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.mulVec_zero]
      rw [hsum_eq] at hpos_sum hcert
      have hdot_le : dotProduct μ (fun j : J ↦ (-y) j.1) ≤ submatrixDualNorm eY J μ := by
        have h1 := dotProduct_subvec_le_submatrixDualNorm_mul_norm eY J μ (-y)
        have hy' : ‖eY (-y)‖ ≤ 1 := by simpa using hy
        exact h1.trans (mul_le_of_le_one_right (submatrixDualNorm_nonneg eY J μ) hy')
      have hc_pos : 0 < submatrixDualNorm eY J μ := hpos_sum.trans_le hdot_le
      let c : ℝ := submatrixDualNorm eY J μ
      let vHat : J → ℝ := c⁻¹ • μ
      have hvHat0 : 0 ≤ vHat := fun j ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (hμ0 j)
      have hvHat1 : submatrixDualNorm eY J vHat = 1 := by
        rw [submatrixDualNorm_smul, abs_of_nonneg (inv_nonneg.mpr hc_pos.le)]
        exact inv_mul_cancel₀ hc_pos.ne'
      have hsInf_le : sInf S_dual ≤ vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ vHat) :=
        csInf_le hS_dual_bdd ⟨vHat, hvHat0, hvHat1, rfl⟩
      have hvHat_norm : vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ vHat) =
          c⁻¹ * vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ μ) := by
        rw [Matrix.mulVec_smul, vecDualNorm_smul, abs_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      rw [hvHat_norm, le_inv_mul_iff₀ hc_pos] at hsInf_le
      have hmul : r * (c * sInf S_dual) ≤ c := by
        calc r * (c * sInf S_dual) ≤ r * vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ μ) :=
              mul_le_mul_of_nonneg_left hsInf_le hr_pos.le
          _ ≤ dotProduct μ (fun j : J ↦ (-y) j.1) := hcert
          _ ≤ c := hdot_le
      have hrs : r * sInf S_dual ≤ 1 := by
        have hmul' : (r * sInf S_dual) * c ≤ 1 * c := by linarith
        exact le_of_mul_le_mul_right hmul' hc_pos
      rw [submatrixHoffmanConstant_of_surjective eX eY A hJne hJ, le_div_iff₀ hsInf_pos]
      exact hrs
  · rw [Finset.not_nonempty_iff_eq_empty] at hJne
    subst hJne
    have h0 : (0 : Fin n → ℝ) ∈
        Matrix.matrixPolyhedron (rowSubmatrix A ∅) (fun j : (∅ : Finset (Fin m)) ↦ y j.1) :=
      fun j ↦ False.elim (Finset.notMem_empty _ j.2)
    rw [pointPolyhedronDist_eq_zero_of_mem eX h0, submatrixHoffmanConstant_empty]

/-- **Primal-dual minimax formula for `submatrixHoffmanConstant`.** Whenever `J` is
`A`-surjective, `submatrixHoffmanConstant eX eY A J` equals the supremum over the primal `eY`-unit
ball `{y | ‖eY y‖ ≤ 1}` of the `eX`-distance from `0` to `{x | rowSubmatrix A J *ᵥ x ≤ y_J}`. -/
theorem submatrixHoffmanConstant_eq_primal_minimax {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m))
    (hJ : IsSurjectiveSubmatrix A J) :
    submatrixHoffmanConstant eX eY A J =
      sSup {r : ℝ | ∃ y : Fin m → ℝ, ‖eY y‖ ≤ 1 ∧
        r = pointPolyhedronDist eX
          (Matrix.matrixPolyhedron (rowSubmatrix A J) (fun j : J ↦ y j.1)) 0} := by
  let S_primal : Set ℝ := {r : ℝ | ∃ y : Fin m → ℝ, ‖eY y‖ ≤ 1 ∧
    r = pointPolyhedronDist eX
      (Matrix.matrixPolyhedron (rowSubmatrix A J) (fun j : J ↦ y j.1)) 0}
  have hprimal_ne : S_primal.Nonempty :=
    ⟨pointPolyhedronDist eX
      (Matrix.matrixPolyhedron (rowSubmatrix A J) (fun _ : J ↦ 0)) 0, 0, by simp, rfl⟩
  have hupper : ∀ r ∈ S_primal, r ≤ submatrixHoffmanConstant eX eY A J := by
    rintro _ ⟨y, hy, rfl⟩
    exact pointPolyhedronDist_zero_le_submatrixHoffmanConstant eX eY A hJ hy
  have hprimal_bdd : BddAbove S_primal := ⟨submatrixHoffmanConstant eX eY A J, hupper⟩
  refine le_antisymm ?_ (csSup_le hprimal_ne hupper)
  by_cases hJne : J.Nonempty
  · let S_dual : Set ℝ := {r : ℝ | ∃ v : J → ℝ, 0 ≤ v ∧ submatrixDualNorm eY J v = 1 ∧
      r = vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ v)}
    obtain ⟨vStar, hvStar0, hvStar1, hvStar_min⟩ := exists_min_dual_unit_sphere eX eY A hJne
    have hS_dual_ne : S_dual.Nonempty :=
      ⟨vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ vStar), vStar, hvStar0, hvStar1, rfl⟩
    have hS_dual_bdd : BddBelow S_dual :=
      ⟨0, by rintro _ ⟨v, _, _, rfl⟩; exact vecDualNorm_nonneg eX _⟩
    have hsInf_eq : sInf S_dual = vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ vStar) := by
      refine le_antisymm (csInf_le hS_dual_bdd ⟨vStar, hvStar0, hvStar1, rfl⟩)
        (le_csInf hS_dual_ne ?_)
      rintro _ ⟨v, hv0, hv1, rfl⟩
      exact hvStar_min v hv0 hv1
    have hsInf_pos : 0 < sInf S_dual := sInf_dual_unit_sphere_pos eX eY A hJne hJ
    obtain ⟨y₀, hy₀, hdot_y₀⟩ :=
      exists_norm_le_one_dotProduct_subvec_eq_submatrixDualNorm eY J vStar
    let y : Fin m → ℝ := -y₀
    have hy : ‖eY y‖ ≤ 1 := by simpa [y] using hy₀
    let P_J := Matrix.matrixPolyhedron (rowSubmatrix A J) (fun j : J ↦ y j.1)
    have hne_J : P_J.Nonempty := hJ (fun j : J ↦ y j.1)
    obtain ⟨xStar, hxStar, hxStar_dist⟩ :=
      exists_nearest_mem_of_isClosed eX (Matrix.isClosed_matrixPolyhedron _ _) hne_J 0
    have h1 : (1 : ℝ) ≤ sInf S_dual * pointPolyhedronDist eX P_J 0 := by
      have hdot1 : dotProduct vStar (fun j : J ↦ y₀ j.1) = 1 := hdot_y₀.trans hvStar1
      have hneg_dot : dotProduct vStar (fun j : J ↦ y j.1) = -1 := by
        have heq : (fun j : J ↦ y j.1) = -(fun j : J ↦ y₀ j.1) := rfl
        rw [heq, dotProduct_neg, hdot1]
      have hle_Ax : dotProduct vStar (rowSubmatrix A J *ᵥ xStar) ≤
          dotProduct vStar (fun j : J ↦ y j.1) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxStar j) (hvStar0 j)
      have hpair : dotProduct ((rowSubmatrix A J)ᵀ *ᵥ vStar) (-xStar) =
          -dotProduct vStar (rowSubmatrix A J *ᵥ xStar) := by
        rw [dotProduct_neg, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
          Matrix.dotProduct_mulVec]
      have hcs : dotProduct ((rowSubmatrix A J)ᵀ *ᵥ vStar) (-xStar) ≤
          vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ vStar) * ‖eX (-xStar)‖ :=
        dotProduct_le_vecDualNorm_mul_norm eX _ (-xStar)
      have hdist_eq : ‖eX (-xStar)‖ = pointPolyhedronDist eX P_J 0 := by
        simpa [zero_sub] using hxStar_dist
      rw [hsInf_eq, ← hdist_eq]
      linarith
    have hle_dist : submatrixHoffmanConstant eX eY A J ≤ pointPolyhedronDist eX P_J 0 := by
      rw [submatrixHoffmanConstant_of_surjective eX eY A hJne hJ, div_le_iff₀ hsInf_pos]
      linarith
    exact hle_dist.trans (le_csSup hprimal_bdd ⟨y, hy, rfl⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hJne
    subst hJne
    rw [submatrixHoffmanConstant_empty]
    exact le_csSup hprimal_bdd ⟨0, by simp,
      (pointPolyhedronDist_eq_zero_of_mem eX
        fun j ↦ False.elim (Finset.notMem_empty _ j.2)).symm⟩

/-- The finite collection `surjectiveSubmatrices A` of all `A`-surjective row subsets of `Fin m`
is always nonempty because it contains `∅`. -/
theorem surjectiveSubmatrices_nonempty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (surjectiveSubmatrices A).Nonempty :=
  ⟨∅, mem_surjectiveSubmatrices_iff.mpr (isSurjectiveSubmatrix_empty A)⟩

/-- **Peña–Vera–Zuluaga (2018) characterization of the Hoffman constant.** For any matrix
`A : Matrix (Fin m) (Fin n) ℝ`, any norm on `Fin n → ℝ` presented by `eX`, and any
coordinate-monotone norm on `Fin m → ℝ` presented by `eY`, the global Hoffman constant
`hoffmanConstant eX eY A` equals the maximum of `submatrixHoffmanConstant eX eY A J` over
`surjectiveSubmatrices A`. -/
theorem hoffmanConstant_eq_sup_surjectiveSubmatrix {m n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (eX : (Fin n → ℝ) ≃ₗ[ℝ] X) (eY : (Fin m → ℝ) ≃ₗ[ℝ] Y)
    (A : Matrix (Fin m) (Fin n) ℝ) (hY : IsCoordinateMonotoneNorm eY) :
    hoffmanConstant eX eY A =
      (surjectiveSubmatrices A).sup'
        (surjectiveSubmatrices_nonempty A) (submatrixHoffmanConstant eX eY A) := by
  let M : ℝ := (surjectiveSubmatrices A).sup'
    (surjectiveSubmatrices_nonempty A) (submatrixHoffmanConstant eX eY A)
  change hoffmanConstant eX eY A = M
  refine le_antisymm ?_ ?_
  · have hM0 : 0 ≤ M :=
      (submatrixHoffmanConstant_nonneg eX eY A ∅).trans
        (Finset.le_sup' (submatrixHoffmanConstant eX eY A)
          (mem_surjectiveSubmatrices_iff.mpr (isSurjectiveSubmatrix_empty A)))
    refine hoffmanConstant_le_of_forall eX eY A hM0 fun b hne u ↦ ?_
    let r : ℝ := pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) u
    rcases (pointPolyhedronDist_nonneg eX (Matrix.matrixPolyhedron A b) u).eq_or_lt with
      hr0 | hr_pos
    · rw [← hr0]; exact mul_nonneg hM0 (norm_nonneg _)
    · classical
      obtain ⟨J, μ, hJ_li, hμ0, hμ_notMem, hpos_sum, hcert⟩ :=
        exists_dual_certificate_of_dist_pos eX A b hne u hr_pos
      have hJ_surj : IsSurjectiveSubmatrix A J :=
        isSurjectiveSubmatrix_of_rows_linearIndependent hJ_li
      let v : J → ℝ := fun j ↦ μ j.1
      have hv0 : 0 ≤ v := fun j ↦ hμ0 j.1
      have hAv_eq : (rowSubmatrix A J)ᵀ *ᵥ v = Aᵀ *ᵥ μ := by
        rw [transpose_rowSubmatrix_mulVec, Finset.sum_coe_sort J (fun j ↦ μ j • A j)]
        have hsum_all : ∑ j ∈ J, μ j • A j = ∑ j : Fin m, μ j • A j :=
          Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by simp [hμ_notMem j hj]
        rw [hsum_all]
        ext k
        simp [Matrix.mulVec, dotProduct, mul_comm]
      have hsum_v : ∑ j ∈ J, μ j * ((A *ᵥ u) j - b j) =
          dotProduct v (fun j : J ↦ (A *ᵥ u - b) j.1) := by
        rw [← Finset.sum_coe_sort J (fun j ↦ μ j * ((A *ᵥ u) j - b j)), dotProduct]
        rfl
      have hpos_v : 0 < dotProduct v (fun j : J ↦ (A *ᵥ u - b) j.1) := by
        rwa [← hsum_v]
      have hle_posPart : dotProduct v (fun j : J ↦ (A *ᵥ u - b) j.1) ≤
          dotProduct v (fun j : J ↦ posPartVec (A *ᵥ u - b) j.1) :=
        Finset.sum_le_sum fun j _ ↦ by
          dsimp only; rw [posPartVec_apply]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hv0 j)
      have hdot_le : dotProduct v (fun j : J ↦ posPartVec (A *ᵥ u - b) j.1) ≤
          submatrixDualNorm eY J v * ‖eY (posPartVec (A *ᵥ u - b))‖ :=
        dotProduct_subvec_le_submatrixDualNorm_mul_norm eY J v (posPartVec (A *ᵥ u - b))
      have hv_ne : v ≠ 0 := fun hv_zero ↦ by
        rw [hv_zero, zero_dotProduct] at hpos_v
        exact lt_irrefl 0 hpos_v
      have hJne : J.Nonempty := by
        by_contra hnot
        rw [Finset.not_nonempty_iff_eq_empty] at hnot
        apply hv_ne; ext j
        have hj : j.1 ∈ (∅ : Finset (Fin m)) := hnot ▸ j.2
        exact False.elim (Finset.notMem_empty _ hj)
      have hc_pos : 0 < submatrixDualNorm eY J v := by
        refine lt_of_le_of_ne (submatrixDualNorm_nonneg eY J v) (Ne.symm ?_)
        exact fun h0 ↦ hv_ne ((submatrixDualNorm_eq_zero_iff eY J).mp h0)
      let c : ℝ := submatrixDualNorm eY J v
      let vHat : J → ℝ := c⁻¹ • v
      have hvHat0 : 0 ≤ vHat := fun j ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (hv0 j)
      have hvHat1 : submatrixDualNorm eY J vHat = 1 := by
        rw [submatrixDualNorm_smul, abs_of_nonneg (inv_nonneg.mpr hc_pos.le)]
        exact inv_mul_cancel₀ hc_pos.ne'
      let S_dual : Set ℝ := {s : ℝ | ∃ w : J → ℝ, 0 ≤ w ∧ submatrixDualNorm eY J w = 1 ∧
        s = vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ w)}
      have hS_dual_bdd : BddBelow S_dual :=
        ⟨0, by rintro _ ⟨w, _, _, rfl⟩; exact vecDualNorm_nonneg eX _⟩
      have hsInf_pos : 0 < sInf S_dual := sInf_dual_unit_sphere_pos eX eY A hJne hJ_surj
      have hsInf_le : sInf S_dual ≤ vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ vHat) :=
        csInf_le hS_dual_bdd ⟨vHat, hvHat0, hvHat1, rfl⟩
      have hvHat_norm : vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ vHat) =
          c⁻¹ * vecDualNorm eX ((rowSubmatrix A J)ᵀ *ᵥ v) := by
        rw [Matrix.mulVec_smul, vecDualNorm_smul, abs_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      rw [hvHat_norm, le_inv_mul_iff₀ hc_pos, hAv_eq] at hsInf_le
      have hmul : r * (c * sInf S_dual) ≤ c * ‖eY (posPartVec (A *ᵥ u - b))‖ := by
        calc r * (c * sInf S_dual) ≤ r * vecDualNorm eX (Aᵀ *ᵥ μ) :=
              mul_le_mul_of_nonneg_left hsInf_le hr_pos.le
          _ ≤ ∑ j ∈ J, μ j * ((A *ᵥ u) j - b j) := hcert
          _ = dotProduct v (fun j : J ↦ (A *ᵥ u - b) j.1) := hsum_v
          _ ≤ dotProduct v (fun j : J ↦ posPartVec (A *ᵥ u - b) j.1) := hle_posPart
          _ ≤ c * ‖eY (posPartVec (A *ᵥ u - b))‖ := hdot_le
      have hrs : r * sInf S_dual ≤ ‖eY (posPartVec (A *ᵥ u - b))‖ :=
        le_of_mul_le_mul_right (by linarith) hc_pos
      have hr_le : r ≤ submatrixHoffmanConstant eX eY A J * ‖eY (posPartVec (A *ᵥ u - b))‖ := by
        rw [submatrixHoffmanConstant_of_surjective eX eY A hJne hJ_surj,
          one_div_mul_eq_div, le_div_iff₀ hsInf_pos]
        exact hrs
      have hJ_mem : J ∈ surjectiveSubmatrices A := mem_surjectiveSubmatrices_iff.mpr hJ_surj
      have hsub_le_M : submatrixHoffmanConstant eX eY A J ≤ M :=
        Finset.le_sup' (submatrixHoffmanConstant eX eY A) hJ_mem
      exact hr_le.trans (mul_le_mul_of_nonneg_right hsub_le_M (norm_nonneg _))
  · refine Finset.sup'_le (surjectiveSubmatrices_nonempty A) _ fun J hJ_mem ↦ ?_
    have hJ : IsSurjectiveSubmatrix A J := mem_surjectiveSubmatrices_iff.mp hJ_mem
    by_cases hJne : J.Nonempty
    · rw [submatrixHoffmanConstant_eq_primal_minimax eX eY A J hJ]
      have hprimal_ne :
          {r : ℝ | ∃ y : Fin m → ℝ, ‖eY y‖ ≤ 1 ∧
            r = pointPolyhedronDist eX
              (Matrix.matrixPolyhedron (rowSubmatrix A J) (fun j : J ↦ y j.1)) 0}.Nonempty :=
        ⟨pointPolyhedronDist eX
          (Matrix.matrixPolyhedron (rowSubmatrix A J) (fun _ : J ↦ 0)) 0, 0, by simp, rfl⟩
      refine csSup_le hprimal_ne ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x₀, hx₀⟩ := hJ (fun j : J ↦ y j.1)
      let b : Fin m → ℝ := fun i ↦ if i ∈ J then y i else max ((A *ᵥ x₀) i) 0
      have hx₀_b : x₀ ∈ Matrix.matrixPolyhedron A b := fun i ↦ by
        dsimp only [b]; split_ifs with hi
        · exact hx₀ ⟨i, hi⟩
        · exact le_max_left _ _
      have hne_b : (Matrix.matrixPolyhedron A b).Nonempty := ⟨x₀, hx₀_b⟩
      have hsub_P : Matrix.matrixPolyhedron A b ⊆
          Matrix.matrixPolyhedron (rowSubmatrix A J) (fun j : J ↦ y j.1) := fun x hx j ↦ by
        have hxj := hx j.1; dsimp only [b] at hxj; split_ifs at hxj with hj
        · exact hxj
        · exact absurd j.2 hj
      have hdist_le : pointPolyhedronDist eX
          (Matrix.matrixPolyhedron (rowSubmatrix A J) (fun j : J ↦ y j.1)) 0 ≤
          pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) 0 :=
        le_pointPolyhedronDist eX hne_b fun x hx ↦ pointPolyhedronDist_le eX (hsub_P hx) 0
      have hcoord : ∀ i : Fin m, |posPartVec (A *ᵥ 0 - b) i| ≤ |y i| := fun i ↦ by
        rw [posPartVec_apply, Matrix.mulVec_zero, zero_sub, Pi.neg_apply]
        dsimp only [b]
        split_ifs with hi
        · rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (neg_le_abs (y i)) (abs_nonneg (y i))
        · rw [max_eq_right (neg_nonpos.mpr (le_max_right _ _)), abs_zero]
          exact abs_nonneg (y i)
      have hnorm_le : ‖eY (posPartVec (A *ᵥ 0 - b))‖ ≤ 1 := (hY _ y hcoord).trans hy
      calc pointPolyhedronDist eX
            (Matrix.matrixPolyhedron (rowSubmatrix A J) (fun j : J ↦ y j.1)) 0
          ≤ pointPolyhedronDist eX (Matrix.matrixPolyhedron A b) 0 := hdist_le
        _ ≤ hoffmanConstant eX eY A * ‖eY (posPartVec (A *ᵥ 0 - b))‖ :=
            hoffman_bound eX eY A hne_b 0
        _ ≤ hoffmanConstant eX eY A * 1 :=
            mul_le_mul_of_nonneg_left hnorm_le (hoffmanConstant_nonneg eX eY A)
        _ = hoffmanConstant eX eY A := mul_one _
    · rw [Finset.not_nonempty_iff_eq_empty] at hJne
      subst hJne
      rw [submatrixHoffmanConstant_empty]
      exact hoffmanConstant_nonneg eX eY A

/-! ### 4. Coordinate-Monotonicity Sharpness Witness -/

/-- The `2 × 1` matrix `[[1], [0]]` witnessing necessity of coordinate-monotonicity on `Y` in
`hoffmanConstant_eq_sup_surjectiveSubmatrix`. -/
def twoByOneFirstMatrix : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Definitional equality for `PaperLib.Optimization.twoByOneFirstMatrix`. -/
lemma twoByOneFirstMatrix_def :
    twoByOneFirstMatrix = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then 1 else 0 := by rfl

/-- Entry evaluation of `PaperLib.Optimization.twoByOneFirstMatrix`. -/
@[simp, grind =]
lemma twoByOneFirstMatrix_apply (i : Fin 2) (j : Fin 1) :
    twoByOneFirstMatrix i j = if i = 0 then 1 else 0 := by rfl

/-- Shear linear equivalence `(y₀, y₁) ↦ (y₀ - y₁, y₁)` on `Fin 2 → ℝ`, inducing a
non-coordinate-monotone norm under the ambient supremum norm. -/
def nonMonotoneTwoEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun y i := if i = 0 then y 0 - y 1 else y 1
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp; ring
  invFun z i := if i = 0 then z 0 + z 1 else z 1
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp

/-- Definitional equality for `PaperLib.Optimization.nonMonotoneTwoEquiv`. -/
lemma nonMonotoneTwoEquiv_def (y : Fin 2 → ℝ) :
    nonMonotoneTwoEquiv y = fun i ↦ if i = 0 then y 0 - y 1 else y 1 := by rfl

/-- Coordinate evaluation of `PaperLib.Optimization.nonMonotoneTwoEquiv`. -/
@[simp, grind =]
lemma nonMonotoneTwoEquiv_apply (y : Fin 2 → ℝ) (i : Fin 2) :
    nonMonotoneTwoEquiv y i = if i = 0 then y 0 - y 1 else y 1 := by rfl

/-- Coordinate evaluation of `PaperLib.Optimization.nonMonotoneTwoEquiv.symm`. -/
@[simp, grind =]
lemma nonMonotoneTwoEquiv_symm_apply (z : Fin 2 → ℝ) (i : Fin 2) :
    nonMonotoneTwoEquiv.symm z i = if i = 0 then z 0 + z 1 else z 1 := by rfl

/-- `nonMonotoneTwoEquiv` is not coordinate-monotone (`u = (1, -1)` and `v = (1, 1)` have equal
coordinate absolute values `1`, yet `‖eY u‖_∞ = 2 > 1 = ‖eY v‖_∞`). -/
theorem not_isCoordinateMonotoneNorm_nonMonotoneTwoEquiv :
    ¬ IsCoordinateMonotoneNorm nonMonotoneTwoEquiv := by
  intro hmono
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let v : Fin 2 → ℝ := fun _ ↦ 1
  have habs : ∀ i : Fin 2, |u i| ≤ |v i| := fun i ↦ by fin_cases i <;> simp [u, v]
  have hle := hmono u v habs
  have hv_le : ‖nonMonotoneTwoEquiv v‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    fin_cases i <;> simp [v]
  have hu_ge : (2 : ℝ) ≤ ‖nonMonotoneTwoEquiv u‖ := by
    have h0 := norm_le_pi_norm (nonMonotoneTwoEquiv u) 0
    simp only [nonMonotoneTwoEquiv_apply, ↓reduceIte, u, Fin.isValue, one_ne_zero] at h0
    norm_num at h0
    exact h0
  linarith

/-- The singleton row subset `{0}` is `twoByOneFirstMatrix`-surjective. -/
theorem isSurjectiveSubmatrix_twoByOneFirstMatrix_zero :
    IsSurjectiveSubmatrix twoByOneFirstMatrix ({0} : Finset (Fin 2)) := by
  intro z
  refine ⟨fun _ ↦ z ⟨0, Finset.mem_singleton_self 0⟩, fun j ↦ ?_⟩
  have hj : j = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Finset.mem_singleton.mp j.2)
  subst hj
  simp [Matrix.mulVec, dotProduct]

/-- Under `eX = refl` and `eY = nonMonotoneTwoEquiv`, the positive-part Hoffman constant of
`twoByOneFirstMatrix = [[1], [0]]` equals `1`. -/
theorem hoffmanConstant_twoByOneFirstMatrix_nonMonotone :
    hoffmanConstant (LinearEquiv.refl ℝ (Fin 1 → ℝ)) nonMonotoneTwoEquiv
      twoByOneFirstMatrix = 1 := by
  let eX := LinearEquiv.refl ℝ (Fin 1 → ℝ)
  refine le_antisymm ?_ ?_
  · refine hoffmanConstant_le_of_forall eX nonMonotoneTwoEquiv twoByOneFirstMatrix zero_le_one
      fun b hne u ↦ ?_
    obtain ⟨x₀, hx₀⟩ := hne
    have hb1 : 0 ≤ b 1 := by simpa [Matrix.mulVec, dotProduct] using hx₀ 1
    rcases le_or_gt (u 0) (b 0) with hub | hub
    · have hu_mem : u ∈ Matrix.matrixPolyhedron twoByOneFirstMatrix b := fun i ↦ by
        fin_cases i <;> simpa [Matrix.mulVec, dotProduct]
      rw [pointPolyhedronDist_eq_zero_of_mem eX hu_mem]
      positivity
    · let x : Fin 1 → ℝ := fun _ ↦ b 0
      have hx_mem : x ∈ Matrix.matrixPolyhedron twoByOneFirstMatrix b := fun i ↦ by
        fin_cases i <;> simp [x, Matrix.mulVec, dotProduct, hb1]
      have hdist : pointPolyhedronDist eX (Matrix.matrixPolyhedron twoByOneFirstMatrix b) u ≤
          u 0 - b 0 := by
        refine (pointPolyhedronDist_le eX hx_mem u).trans ?_
        refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun j ↦ ?_
        fin_cases j
        change |u 0 - b 0| ≤ u 0 - b 0
        rw [abs_of_pos (by linarith)]
      have hres : u 0 - b 0 ≤
          ‖nonMonotoneTwoEquiv (posPartVec (twoByOneFirstMatrix *ᵥ u - b))‖ := by
        have h0 := norm_le_pi_norm
          (nonMonotoneTwoEquiv (posPartVec (twoByOneFirstMatrix *ᵥ u - b))) 0
        have hp0 : posPartVec (twoByOneFirstMatrix *ᵥ u - b) 0 = u 0 - b 0 := by
          rw [posPartVec_apply]
          simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
            twoByOneFirstMatrix_apply, ↓reduceIte, one_mul]
          exact max_eq_left (by linarith)
        have hp1 : posPartVec (twoByOneFirstMatrix *ᵥ u - b) 1 = 0 := by
          rw [posPartVec_apply]
          simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
            twoByOneFirstMatrix_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_mul, zero_sub]
          exact max_eq_right (by linarith)
        simp only [nonMonotoneTwoEquiv_apply, ↓reduceIte, hp0, hp1, sub_zero,
          Real.norm_eq_abs] at h0
        rwa [abs_of_pos (by linarith)] at h0
      linarith
  · have hne0 : (Matrix.matrixPolyhedron twoByOneFirstMatrix 0).Nonempty :=
      ⟨0, fun _ ↦ by simp [Matrix.mulVec]⟩
    let u : Fin 1 → ℝ := fun _ ↦ 1
    have hbound := hoffman_bound eX nonMonotoneTwoEquiv twoByOneFirstMatrix hne0 u
    have hdist_ge :
        (1 : ℝ) ≤ pointPolyhedronDist eX (Matrix.matrixPolyhedron twoByOneFirstMatrix 0) u := by
      refine le_pointPolyhedronDist eX hne0 fun x hx ↦ ?_
      have hx0 : x 0 ≤ 0 := by simpa [Matrix.mulVec, dotProduct] using hx 0
      have h0 := norm_le_pi_norm (eX (u - x)) 0
      change |1 - x 0| ≤ ‖eX (u - x)‖ at h0
      rw [abs_of_nonneg (by linarith)] at h0
      linarith
    have hres_le : ‖nonMonotoneTwoEquiv (posPartVec (twoByOneFirstMatrix *ᵥ u - 0))‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp [u, posPartVec_apply, Matrix.mulVec, dotProduct]
    have hmul_le : hoffmanConstant eX nonMonotoneTwoEquiv twoByOneFirstMatrix *
        ‖nonMonotoneTwoEquiv (posPartVec (twoByOneFirstMatrix *ᵥ u - 0))‖ ≤
        hoffmanConstant eX nonMonotoneTwoEquiv twoByOneFirstMatrix * 1 :=
      mul_le_mul_of_nonneg_left hres_le
        (hoffmanConstant_nonneg eX nonMonotoneTwoEquiv twoByOneFirstMatrix)
    linarith

/-- **Sharpness of coordinate-monotonicity in `hoffmanConstant_eq_sup_surjectiveSubmatrix`.**
Without `IsCoordinateMonotoneNorm eY`, the positive-part Hoffman constant of
`twoByOneFirstMatrix = [[1], [0]]` under `nonMonotoneTwoEquiv` equals `1`, strictly below
`2 ≤ submatrixHoffmanConstant ... {0} ≤ max_{J ∈ S(A)} H_J(A)`. -/
theorem hoffmanConstant_lt_sup_surjectiveSubmatrix_nonMonotone :
    hoffmanConstant (LinearEquiv.refl ℝ (Fin 1 → ℝ)) nonMonotoneTwoEquiv
        twoByOneFirstMatrix = 1 ∧
      2 ≤ submatrixHoffmanConstant (LinearEquiv.refl ℝ (Fin 1 → ℝ)) nonMonotoneTwoEquiv
        twoByOneFirstMatrix {0} ∧
      hoffmanConstant (LinearEquiv.refl ℝ (Fin 1 → ℝ)) nonMonotoneTwoEquiv
        twoByOneFirstMatrix <
        (surjectiveSubmatrices twoByOneFirstMatrix).sup'
          (surjectiveSubmatrices_nonempty twoByOneFirstMatrix)
          (submatrixHoffmanConstant (LinearEquiv.refl ℝ (Fin 1 → ℝ)) nonMonotoneTwoEquiv
            twoByOneFirstMatrix) := by
  let eX := LinearEquiv.refl ℝ (Fin 1 → ℝ)
  have hH : hoffmanConstant eX nonMonotoneTwoEquiv twoByOneFirstMatrix = 1 :=
    hoffmanConstant_twoByOneFirstMatrix_nonMonotone
  have hsurj : IsSurjectiveSubmatrix twoByOneFirstMatrix ({0} : Finset (Fin 2)) :=
    isSurjectiveSubmatrix_twoByOneFirstMatrix_zero
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else -1
  have hy : ‖nonMonotoneTwoEquiv y‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    fin_cases i <;> simp [y]; norm_num
  obtain ⟨x₀, hx₀⟩ := hsurj (fun j : ({0} : Finset (Fin 2)) ↦ y j.1)
  have hne_y : (Matrix.matrixPolyhedron (rowSubmatrix twoByOneFirstMatrix {0})
      (fun j : ({0} : Finset (Fin 2)) ↦ y j.1)).Nonempty :=
    ⟨x₀, Matrix.mem_matrixPolyhedron_iff.mpr hx₀⟩
  have hdist_ge : (2 : ℝ) ≤ pointPolyhedronDist eX
      (Matrix.matrixPolyhedron (rowSubmatrix twoByOneFirstMatrix {0})
        (fun j : ({0} : Finset (Fin 2)) ↦ y j.1)) 0 := by
    refine le_pointPolyhedronDist eX hne_y fun x hx ↦ ?_
    have hx0 : x 0 ≤ -2 := by
      have h := (Matrix.mem_matrixPolyhedron_iff.mp hx) ⟨0, Finset.mem_singleton_self 0⟩
      simpa [y, Matrix.mulVec, dotProduct] using h
    have h0 := norm_le_pi_norm (eX (0 - x)) 0
    change |0 - x 0| ≤ ‖eX (0 - x)‖ at h0
    rw [zero_sub, abs_neg, abs_of_nonpos (by linarith)] at h0
    linarith
  have h2_le : 2 ≤ submatrixHoffmanConstant eX nonMonotoneTwoEquiv twoByOneFirstMatrix {0} :=
    hdist_ge.trans (pointPolyhedronDist_zero_le_submatrixHoffmanConstant
      eX nonMonotoneTwoEquiv twoByOneFirstMatrix hsurj hy)
  have hle_sup : submatrixHoffmanConstant eX nonMonotoneTwoEquiv twoByOneFirstMatrix {0} ≤
      (surjectiveSubmatrices twoByOneFirstMatrix).sup'
        (surjectiveSubmatrices_nonempty twoByOneFirstMatrix)
        (submatrixHoffmanConstant eX nonMonotoneTwoEquiv twoByOneFirstMatrix) :=
    Finset.le_sup' (submatrixHoffmanConstant eX nonMonotoneTwoEquiv twoByOneFirstMatrix)
      (mem_surjectiveSubmatrices_iff.mpr hsurj)
  exact ⟨hH, h2_le, by linarith⟩

end PenaVeraZuluaga

end PaperLib.Optimization
