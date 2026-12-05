/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.VectorBeurling.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Matrix Toeplitz Operators, Commutant Lifting, and Inner Matrix Multipliers

Develops matrix Toeplitz operators `HardySpace.matrixToeplitzOp` acting between vector-valued Hardy
spaces `PiLp 2 (fun _ : Fin r ↦ TauCeti.HardySpace)` and
`PiLp 2 (fun _ : Fin m ↦ TauCeti.HardySpace)`, analytic matrix symbols
`HardySpace.IsAnalyticMatrix`, the shift-intertwining commutant
characterization, inner matrix multipliers `HardySpace.IsInnerMatrixMultiplier`, matrix model spaces
`HardySpace.matrixModelSpace`, pointwise boundary and disk matrices (`HardySpace.boundaryMatrix`,
`HardySpace.diskMatrix`), and constant-matrix embeddings `HardySpace.matrixConstLinf`.

## Main declarations

- `HardySpace.matrixToeplitzOp`, `HardySpace.matrixToeplitzOp_zero`,
  `HardySpace.matrixToeplitzOp_one`, `HardySpace.matrixToeplitzOp_add`,
  `HardySpace.matrixToeplitzOp_smul`, `HardySpace.matrixToeplitzOp_injective`,
  `HardySpace.adjoint_matrixToeplitzOp`: matrix Toeplitz operators and their linearity,
  injectivity, and adjoint calculus.
- `HardySpace.IsAnalyticMatrix`, `HardySpace.matrixToeplitzOp_mul`,
  `HardySpace.piLpShift_comp_matrixToeplitzOp`,
  `HardySpace.existsUnique_matrixToeplitzOp_eq_iff_intertwine`:
  analytic $H^\infty_{m \times r}(\mathbb{T})$ matrix multipliers and the shift-commutant theorem.
- `HardySpace.IsInnerMatrixMultiplier`,
  `HardySpace.isometry_matrixToeplitzOp_iff_conjTranspose_mul_self`,
  `HardySpace.IsInnerMatrixMultiplier.isometry`,
  `HardySpace.isClosed_range_matrixToeplitzOp_of_isInnerMatrixMultiplier`,
  `HardySpace.matrixModelSpace`, `HardySpace.isClosed_matrixModelSpace`,
  `HardySpace.adjoint_piLpShift_mem_matrixModelSpace`,
  `HardySpace.IsInnerMatrixMultiplier.mul_conjTranspose_eq_one`:
  inner matrix multipliers, isometry equivalence, square unitary property, and $S_m^*$-invariant
  matrix model spaces.
- `HardySpace.boundaryMatrix`, `HardySpace.diskMatrix`, `HardySpace.diskMatrix_mul`,
  `HardySpace.matrixConstLinf`, `HardySpace.isInnerMatrixMultiplier_matrixConstLinf_iff`,
  `HardySpace.exists_const_of_isAnalyticMatrix_conjTranspose`:
  almost-everywhere boundary matrices, holomorphic disk extensions, constant unitary matrices,
  and constancy of simultaneously analytic and coanalytic matrix symbols.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace HardySpace

open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev LinfT := Lp ℂ ∞ μT

private lemma piLp_sum_apply {r : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → PiLp 2 (fun _ : Fin r ↦ HardySpace)) (k : Fin r) :
    (∑ i ∈ s, g i) k = ∑ i ∈ s, g i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma toLp_eq_sum_single {m : ℕ} (v : Fin m → HardySpace) :
    WithLp.toLp 2 v = ∑ i : Fin m, PiLp.single 2 i (v i) := by
  refine PiLp.ext fun k ↦ ?_
  rw [PiLp.toLp_apply, piLp_sum_apply, Finset.sum_eq_single k]
  · rw [PiLp.single_eq_same 2]
  · intro i _ hik
    rw [PiLp.single_eq_of_ne 2 hik.symm]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

private lemma toeplitz_one :
    toeplitz (1 : LinfT) = ContinuousLinearMap.id ℂ HardySpace := by
  simpa only [map_one, one_smul] using toeplitz_algebraMap 1

/-! ### Section 1: Matrix Toeplitz Operators -/

section MatrixToeplitzOp

/-- Matrix Toeplitz operator $T_A : H^2(\mathbb{T}; \mathbb{C}^r) \to H^2(\mathbb{T};
\mathbb{C}^m)$ associated with a matrix symbol $A \in L^\infty_{m \times r}(\mathbb{T})$,
acting by $(T_A f)_i = \sum_{j=0}^{r-1} T_{A_{ij}}(f_j)$. -/
def matrixToeplitzOp {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    PiLp 2 (fun _ : Fin r ↦ HardySpace) →L[ℂ] PiLp 2 (fun _ : Fin m ↦ HardySpace) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin r, toeplitz (A i j) (f j))
      map_add' := fun f g ↦ PiLp.ext fun i ↦ by
        simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ PiLp.ext fun i ↦ by
        simp only [PiLp.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum] }
    (∑ i : Fin m, ∑ j : Fin r, ‖A i j‖)
    fun f ↦ by
      let v : Fin m → HardySpace := fun i ↦ ∑ j : Fin r, toeplitz (A i j) (f j)
      have hv : ∀ i : Fin m, ‖v i‖ ≤ (∑ j : Fin r, ‖A i j‖) * ‖f‖ := fun i ↦ by
        calc ‖v i‖
            ≤ ∑ j : Fin r, ‖toeplitz (A i j) (f j)‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin r, ‖toeplitz (A i j)‖ * ‖f j‖ :=
            Finset.sum_le_sum fun j _ ↦ ContinuousLinearMap.le_opNorm _ _
          _ = ∑ j : Fin r, ‖A i j‖ * ‖f j‖ := by
            simp_rw [norm_toeplitz]
          _ ≤ ∑ j : Fin r, ‖A i j‖ * ‖f‖ :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (PiLp.norm_apply_le f j) (norm_nonneg _)
          _ = (∑ j : Fin r, ‖A i j‖) * ‖f‖ := (Finset.sum_mul _ _ _).symm
      have htri : ‖WithLp.toLp 2 v‖ ≤ ∑ i : Fin m, ‖v i‖ := by
        rw [toLp_eq_sum_single]
        refine (norm_sum_le Finset.univ fun i : Fin m ↦ PiLp.single 2 i (v i)).trans_eq ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact PiLp.norm_single 2 (fun _ : Fin m ↦ HardySpace) i (v i)
      calc ‖WithLp.toLp 2 v‖
          ≤ ∑ i : Fin m, ‖v i‖ := htri
        _ ≤ ∑ i : Fin m, (∑ j : Fin r, ‖A i j‖) * ‖f‖ :=
          Finset.sum_le_sum fun i _ ↦ hv i
        _ = (∑ i : Fin m, ∑ j : Fin r, ‖A i j‖) * ‖f‖ := (Finset.sum_mul _ _ _).symm

/-- Definitional unfolding of `HardySpace.matrixToeplitzOp`. -/
theorem matrixToeplitzOp_def {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) :
    matrixToeplitzOp A f =
      WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin r, toeplitz (A i j) (f j)) :=
  rfl

/-- Coordinatewise action of `HardySpace.matrixToeplitzOp`. -/
@[simp, grind =]
theorem matrixToeplitzOp_apply {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) (i : Fin m) :
    matrixToeplitzOp A f i = ∑ j : Fin r, toeplitz (A i j) (f j) :=
  rfl

/-- The zero symbol matrix induces the zero operator. -/
@[simp]
theorem matrixToeplitzOp_zero {m r : ℕ} :
    matrixToeplitzOp
      (0 : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) = 0 := by
  ext f : 1
  refine PiLp.ext fun i ↦ ?_
  simp

/-- The identity symbol matrix induces the identity operator. -/
@[simp]
theorem matrixToeplitzOp_one {m : ℕ} :
    matrixToeplitzOp
      (1 : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) = 1 := by
  ext f : 1
  refine PiLp.ext fun i ↦ ?_
  rw [matrixToeplitzOp_apply, one_apply_eq_self, Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, toeplitz_one, ContinuousLinearMap.id_apply]
  · intro j _ hji
    rw [Matrix.one_apply_ne hji.symm, map_zero, zero_apply]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Matrix Toeplitz assignment is additive in the symbol matrix. -/
theorem matrixToeplitzOp_add {m r : ℕ}
    (A B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    matrixToeplitzOp (A + B) = matrixToeplitzOp A + matrixToeplitzOp B := by
  ext f : 1
  refine PiLp.ext fun i ↦ ?_
  simp [map_add, Finset.sum_add_distrib]

/-- Matrix Toeplitz assignment is homogeneous in the symbol matrix. -/
theorem matrixToeplitzOp_smul {m r : ℕ} (c : ℂ)
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    matrixToeplitzOp (c • A) = c • matrixToeplitzOp A := by
  ext f : 1
  refine PiLp.ext fun i ↦ ?_
  simp [map_smul, Finset.smul_sum]

/-- Matrix Toeplitz assignment respects negation of the symbol matrix. -/
theorem matrixToeplitzOp_neg {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    matrixToeplitzOp (-A) = -matrixToeplitzOp A := by
  ext f : 1
  refine PiLp.ext fun i ↦ ?_
  simp

/-- Matrix Toeplitz assignment respects subtraction of symbol matrices. -/
theorem matrixToeplitzOp_sub {m r : ℕ}
    (A B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    matrixToeplitzOp (A - B) = matrixToeplitzOp A - matrixToeplitzOp B := by
  rw [sub_eq_add_neg, matrixToeplitzOp_add, matrixToeplitzOp_neg, ← sub_eq_add_neg]

/-- The matrix Toeplitz symbol assignment $A \mapsto T_A$ is injective. -/
theorem matrixToeplitzOp_injective {m r : ℕ} :
    Function.Injective (matrixToeplitzOp (m := m) (r := r)) := by
  intro A B hAB
  refine Matrix.ext fun i j ↦ ?_
  apply toeplitz_injective
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have heval : ∀ M : Matrix (Fin m) (Fin r) LinfT,
      matrixToeplitzOp M (PiLp.single 2 j x) i = toeplitz (M i j) x := fun M ↦ by
    rw [matrixToeplitzOp_apply, Finset.sum_eq_single j]
    · rw [PiLp.single_eq_same]
    · intro k _ hkj
      rw [PiLp.single_eq_of_ne 2 hkj, map_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [← heval A, ← heval B, hAB]

/-- The Hilbert adjoint of $T_A$ is $T_{A^*}$. -/
@[simp]
theorem adjoint_matrixToeplitzOp {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    ContinuousLinearMap.adjoint (matrixToeplitzOp A) = matrixToeplitzOp Aᴴ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, matrixToeplitzOp_apply, Matrix.conjTranspose_apply]
  simp_rw [sum_inner, inner_sum, ← adjoint_toeplitz, ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

end MatrixToeplitzOp

/-! ### Section 2: Analytic Matrix Symbols and Shift-Commutant Theorem -/

section AnalyticAndCommutant

/-- An essentially bounded matrix symbol $A \in L^\infty_{m \times r}(\mathbb{T})$ is *analytic*
($A \in H^\infty_{m \times r}(\mathbb{T})$) if every entry belongs to
`TauCeti.hardyMultiplierAlgebra`. -/
def IsAnalyticMatrix {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) : Prop :=
  ∀ i j, A i j ∈ hardyMultiplierAlgebra

/-- Explicit propositional formula for `HardySpace.IsAnalyticMatrix`. -/
theorem isAnalyticMatrix_def {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    IsAnalyticMatrix A = (∀ i j, A i j ∈ hardyMultiplierAlgebra) :=
  rfl

/-- Definitional characterization of `HardySpace.IsAnalyticMatrix`. -/
@[simp, grind =]
theorem isAnalyticMatrix_iff {m r : ℕ}
    {A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))} :
    IsAnalyticMatrix A ↔ ∀ i j, A i j ∈ hardyMultiplierAlgebra :=
  Iff.rfl

/-- The zero matrix is analytic. -/
theorem isAnalyticMatrix_zero {m r : ℕ} :
    IsAnalyticMatrix
      (0 : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :=
  fun _ _ ↦ zero_mem hardyMultiplierAlgebra

/-- The identity matrix is analytic. -/
theorem isAnalyticMatrix_one {m : ℕ} :
    IsAnalyticMatrix
      (1 : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :=
  fun i j ↦ by
    by_cases h : i = j
    · subst h; simp
    · simp [h, zero_mem]

/-- Sums of analytic matrices are analytic. -/
theorem IsAnalyticMatrix.add {m r : ℕ}
    {A B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsAnalyticMatrix A) (hB : IsAnalyticMatrix B) : IsAnalyticMatrix (A + B) :=
  fun i j ↦ add_mem (hA i j) (hB i j)

/-- Scalar multiples of analytic matrices are analytic. -/
theorem IsAnalyticMatrix.smul {m r : ℕ} (c : ℂ)
    {A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsAnalyticMatrix A) : IsAnalyticMatrix (c • A) :=
  fun i j ↦ Subalgebra.smul_mem hardyMultiplierAlgebra (hA i j) c

/-- Negatives of analytic matrices are analytic. -/
theorem IsAnalyticMatrix.neg {m r : ℕ}
    {A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsAnalyticMatrix A) : IsAnalyticMatrix (-A) :=
  fun i j ↦ neg_mem (hA i j)

/-- Differences of analytic matrices are analytic. -/
theorem IsAnalyticMatrix.sub {m r : ℕ}
    {A B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsAnalyticMatrix A) (hB : IsAnalyticMatrix B) : IsAnalyticMatrix (A - B) :=
  fun i j ↦ sub_mem (hA i j) (hB i j)

/-- Matrix products of analytic matrices are analytic. -/
theorem IsAnalyticMatrix.mul {m r s : ℕ}
    {A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {B : Matrix (Fin r) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsAnalyticMatrix A) (hB : IsAnalyticMatrix B) : IsAnalyticMatrix (A * B) :=
  fun i k ↦ by
    rw [Matrix.mul_apply]
    exact sum_mem fun j _ ↦ mul_mem (hA i j) (hB j k)

/-- Matrix Toeplitz composition $T_{A B} = T_A T_B$ whenever the right factor $B$ is analytic. -/
theorem matrixToeplitzOp_mul {m r s : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    {B : Matrix (Fin r) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hB : IsAnalyticMatrix B) :
    matrixToeplitzOp (A * B) = matrixToeplitzOp A ∘L matrixToeplitzOp B := by
  ext f : 1
  refine PiLp.ext fun i ↦ ?_
  simp only [matrixToeplitzOp_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply, map_sum,
    sum_apply]
  have hmul : ∀ j k, toeplitz (A i j * B j k) (f k) = toeplitz (A i j) (toeplitz (B j k) (f k)) :=
    fun j k ↦ by
      rw [← ContinuousLinearMap.comp_apply,
        toeplitz_comp_of_analytic (A i j) (B j k) ((mem_hardyMultiplierAlgebra_iff _).mp (hB j k))]
  simp_rw [hmul]
  exact Finset.sum_comm

/-- Analytic matrix Toeplitz operators intertwine the vector unilateral shifts:
$S_m T_A = T_A S_r$. -/
@[simp]
theorem piLpShift_comp_matrixToeplitzOp {m r : ℕ}
    {A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsAnalyticMatrix A) :
    piLpShift m ∘L matrixToeplitzOp A = matrixToeplitzOp A ∘L piLpShift r := by
  ext f : 1
  refine PiLp.ext fun i ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, piLpShift_apply, matrixToeplitzOp_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm := ((commute_toeplitz_fourierLp_one_iff (A i j)).mpr (hA i j)).eq
  simpa only [hardyShift_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
    congrArg (fun S : HardySpace →L[ℂ] HardySpace ↦ S (f j)) hcomm.symm

private def coordIn {r : ℕ} (j : Fin r) :
    HardySpace →L[ℂ] PiLp 2 (fun _ : Fin r ↦ HardySpace) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ PiLp.single 2 j x
      map_add' := fun x y ↦ PiLp.single_add 2 j
      map_smul' := fun c x ↦ PiLp.ext fun k ↦ by
        by_cases hk : k = j <;> simp [hk] }
    1 fun x ↦ by simp [PiLp.norm_single]

private lemma piLpShift_comp_coordIn {r : ℕ} (j : Fin r) :
    piLpShift r ∘L coordIn j = coordIn j ∘L hardyShift := by
  ext x : 1
  refine PiLp.ext fun k ↦ ?_
  by_cases hk : k = j
  · subst hk; simp [coordIn]
  · simp [coordIn, hk]

private lemma proj_comp_piLpShift {m : ℕ} (i : Fin m) :
    PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin m ↦ HardySpace) i ∘L piLpShift m =
      hardyShift ∘L PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin m ↦ HardySpace) i := by
  ext f : 1
  rfl

/-- **Matrix Shift-Commutant Theorem.** A bounded linear operator
$T : H^2(\mathbb{T}; \mathbb{C}^r) \to H^2(\mathbb{T}; \mathbb{C}^m)$ intertwines the vector
unilateral shifts ($S_m T = T S_r$) if and only if $T = T_A$ for a unique analytic matrix symbol
$A \in H^\infty_{m \times r}(\mathbb{T})$. -/
theorem existsUnique_matrixToeplitzOp_eq_iff_intertwine {m r : ℕ}
    (T : PiLp 2 (fun _ : Fin r ↦ HardySpace) →L[ℂ] PiLp 2 (fun _ : Fin m ↦ HardySpace)) :
    (∃! A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
      IsAnalyticMatrix A ∧ matrixToeplitzOp A = T) ↔
      piLpShift m ∘L T = T ∘L piLpShift r := by
  classical
  constructor
  · rintro ⟨A, ⟨hA, rfl⟩, _⟩
    exact piLpShift_comp_matrixToeplitzOp hA
  · intro hT
    let proj := fun i : Fin m ↦
      PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin m ↦ HardySpace) i
    let Tblock : Fin m → Fin r → (HardySpace →L[ℂ] HardySpace) :=
      fun i j ↦ proj i ∘L T ∘L coordIn j
    have hcomm : ∀ i j, Commute (Tblock i j) (toeplitz (fourierLp (T := 1) ∞ 1)) := fun i j ↦ by
      rw [← hardyShift_def]
      refine (commute_iff_eq _ _).mpr ?_
      calc Tblock i j ∘L hardyShift
          = proj i ∘L T ∘L (coordIn j ∘L hardyShift) := by
            simp only [Tblock, ContinuousLinearMap.comp_assoc]
        _ = proj i ∘L T ∘L (piLpShift r ∘L coordIn j) := by rw [piLpShift_comp_coordIn]
        _ = proj i ∘L (T ∘L piLpShift r) ∘L coordIn j := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = proj i ∘L (piLpShift m ∘L T) ∘L coordIn j := by rw [hT]
        _ = (proj i ∘L piLpShift m) ∘L T ∘L coordIn j := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = (hardyShift ∘L proj i) ∘L T ∘L coordIn j := by rw [proj_comp_piLpShift]
        _ = hardyShift ∘L Tblock i j := by simp only [Tblock, ContinuousLinearMap.comp_assoc]
    have hex : ∀ i j, ∃! a : hardyMultiplierAlgebra, toeplitz (a : LinfT) = Tblock i j :=
      fun i j ↦ (existsUnique_toeplitz_eq_iff_commute (Tblock i j)).mpr (hcomm i j)
    let A : Matrix (Fin m) (Fin r) LinfT := Matrix.of fun i j ↦ ((hex i j).choose : LinfT)
    have hA_an : IsAnalyticMatrix A := fun i j ↦ (hex i j).choose.property
    have hA_eq : matrixToeplitzOp A = T := by
      ext f : 1
      refine PiLp.ext fun i ↦ ?_
      have hf_sum : f = ∑ j : Fin r, coordIn j (f j) := by
        simpa [coordIn] using toLp_eq_sum_single (fun j ↦ f j)
      have hTf : T f i = ∑ j : Fin r, Tblock i j (f j) := by
        calc T f i
            = proj i (T (∑ j : Fin r, coordIn j (f j))) := by rw [← hf_sum]; rfl
          _ = ∑ j : Fin r, proj i (T (coordIn j (f j))) := by
            rw [map_sum, map_sum]
          _ = ∑ j : Fin r, Tblock i j (f j) := rfl
      rw [matrixToeplitzOp_apply, hTf]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hspec : toeplitz ((hex i j).choose : LinfT) = Tblock i j := (hex i j).choose_spec.1
      change toeplitz ((hex i j).choose : LinfT) (f j) = Tblock i j (f j)
      rw [hspec]
    exact ⟨A, ⟨hA_an, hA_eq⟩, fun B ⟨_, hB⟩ ↦ matrixToeplitzOp_injective (hB.trans hA_eq.symm)⟩

end AnalyticAndCommutant

/-! ### Section 3: Inner Matrix Multipliers, Model Spaces, Boundary and Disk Matrices -/

section InnerAndModelSpace

/-- An analytic matrix symbol $\Theta \in H^\infty_{m \times r}(\mathbb{T})$ is an
*inner matrix multiplier* if $\Theta^* \Theta = I_r$ in $L^\infty_{r \times r}(\mathbb{T})$. -/
def IsInnerMatrixMultiplier {m r : ℕ}
    (Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) : Prop :=
  IsAnalyticMatrix Θ ∧ Θᴴ * Θ = 1

/-- Explicit propositional formula for `HardySpace.IsInnerMatrixMultiplier`. -/
theorem isInnerMatrixMultiplier_def {m r : ℕ}
    (Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    IsInnerMatrixMultiplier Θ = (IsAnalyticMatrix Θ ∧ Θᴴ * Θ = 1) :=
  rfl

/-- Definitional characterization of `HardySpace.IsInnerMatrixMultiplier`. -/
@[simp, grind =]
theorem isInnerMatrixMultiplier_iff {m r : ℕ}
    {Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))} :
    IsInnerMatrixMultiplier Θ ↔ IsAnalyticMatrix Θ ∧ Θᴴ * Θ = 1 :=
  Iff.rfl

/-- Every inner matrix multiplier is analytic. -/
theorem IsInnerMatrixMultiplier.isAnalyticMatrix {m r : ℕ}
    {Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hΘ : IsInnerMatrixMultiplier Θ) : IsAnalyticMatrix Θ :=
  hΘ.1

/-- Every inner matrix multiplier satisfies $\Theta^* \Theta = I_r$. -/
theorem IsInnerMatrixMultiplier.conjTranspose_mul_self {m r : ℕ}
    {Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hΘ : IsInnerMatrixMultiplier Θ) : Θᴴ * Θ = 1 :=
  hΘ.2

/-- The identity matrix is an inner matrix multiplier. -/
theorem isInnerMatrixMultiplier_one {m : ℕ} :
    IsInnerMatrixMultiplier
      (1 : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :=
  ⟨isAnalyticMatrix_one, by simp⟩

/-- Negative witness: the zero matrix is not an inner matrix multiplier when $r \ge 1$. -/
theorem not_isInnerMatrixMultiplier_zero {m r : ℕ} (hr : 1 ≤ r) :
    ¬ IsInnerMatrixMultiplier
      (0 : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) := by
  intro h
  have h1 := h.conjTranspose_mul_self
  rw [Matrix.conjTranspose_zero, Matrix.zero_mul] at h1
  have h01 := congrArg (fun M : Matrix (Fin r) (Fin r) LinfT ↦ M ⟨0, hr⟩ ⟨0, hr⟩) h1
  simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h01
  exact zero_ne_one h01

/-- Products of inner matrix multipliers are inner matrix multipliers. -/
theorem IsInnerMatrixMultiplier.mul {m r s : ℕ}
    {Θ₁ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {Θ₂ : Matrix (Fin r) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (h₁ : IsInnerMatrixMultiplier Θ₁) (h₂ : IsInnerMatrixMultiplier Θ₂) :
    IsInnerMatrixMultiplier (Θ₁ * Θ₂) := by
  refine ⟨h₁.1.mul h₂.1, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Θ₁ᴴ Θ₁ Θ₂,
    h₁.2, Matrix.one_mul, h₂.2]

/-- A diagonal matrix of scalar inner multipliers is an inner matrix multiplier. -/
theorem isInnerMatrixMultiplier_diagonal {m : ℕ}
    {d : Fin m → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hd : ∀ i, IsInnerMultiplier (d i)) :
    IsInnerMatrixMultiplier (Matrix.diagonal d) := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      simpa [Matrix.diagonal_apply_eq] using (isInnerMultiplier_iff.mp (hd i)).1
    · simp [Matrix.diagonal_apply_ne _ hij, zero_mem]
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      dsimp only [Pi.star_apply]
      apply Lp.ext
      filter_upwards [Lp.coeFn_mul (star (d i)) (d i), Lp.coeFn_star (d i),
        Lp.coeFn_one (E := ℂ) (μ := μT), (isInnerMultiplier_iff.mp (hd i)).2]
        with t hmul hstar h1 hnorm
      rw [hmul, Pi.mul_apply, hstar, Pi.star_apply, h1, Pi.one_apply, RCLike.star_def,
        Complex.conj_mul']
      have hsq : ‖d i t‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      exact_mod_cast hsq
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Non-constant $2 \times 2$ witness: `diag(e_1, 1)` is an inner matrix multiplier. -/
theorem isInnerMatrixMultiplier_shift_diag_two :
    IsInnerMatrixMultiplier
      (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then fourierLp (T := 1) ∞ 1 else 1) := by
  refine isInnerMatrixMultiplier_diagonal fun i ↦ ?_
  fin_cases i
  · simpa using isInnerMultiplier_fourierLp_natCast 1
  · simpa using isInnerMultiplier_one

/-- A $1 \times 1$ matrix is an inner matrix multiplier iff its unique entry is a scalar inner
multiplier. -/
theorem isInnerMatrixMultiplier_fin_one_iff
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsInnerMatrixMultiplier (Matrix.of fun (_ _ : Fin 1) ↦ θ) ↔ IsInnerMultiplier θ := by
  constructor
  · intro h
    rw [isInnerMultiplier_iff]
    refine ⟨h.1 0 0, ?_⟩
    have hmul := congrArg (fun M : Matrix (Fin 1) (Fin 1) LinfT ↦ M 0 0) h.2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq] at hmul
    have hae : ∀ᵐ t ∂μT, ‖θ t‖ ^ 2 = 1 := by
      filter_upwards [Lp.coeFn_mul (star θ) θ, Lp.coeFn_star θ,
        Lp.coeFn_one (E := ℂ) (μ := μT)] with t h1 hstar hunit
      have hpt : (star θ * θ : LinfT) t = (1 : LinfT) t := by rw [hmul]
      rw [h1, Pi.mul_apply, hstar, Pi.star_apply, hunit, Pi.one_apply, RCLike.star_def,
        Complex.conj_mul'] at hpt
      exact_mod_cast hpt
    exact hae.mono fun t ht ↦ by nlinarith [norm_nonneg (θ t)]
  · intro h
    simpa [Matrix.diagonal_unique] using
      isInnerMatrixMultiplier_diagonal (m := 1) (d := fun _ ↦ θ) (fun _ ↦ h)

/-- An analytic matrix Toeplitz operator $T_\Theta$ is an isometry if and only if
$\Theta^* \Theta = I_r$. -/
theorem isometry_matrixToeplitzOp_iff_conjTranspose_mul_self {m r : ℕ}
    {Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hΘ : IsAnalyticMatrix Θ) :
    Isometry (matrixToeplitzOp Θ) ↔ Θᴴ * Θ = 1 := by
  rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self, adjoint_matrixToeplitzOp,
    ← matrixToeplitzOp_mul Θᴴ hΘ, ← matrixToeplitzOp_one (m := r)]
  exact matrixToeplitzOp_injective.eq_iff

/-- Every inner matrix multiplier induces an isometric matrix Toeplitz operator. -/
theorem IsInnerMatrixMultiplier.isometry {m r : ℕ}
    {Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hΘ : IsInnerMatrixMultiplier Θ) :
    Isometry (matrixToeplitzOp Θ) :=
  (isometry_matrixToeplitzOp_iff_conjTranspose_mul_self hΘ.1).mpr hΘ.2

/-- The range of an inner matrix Toeplitz operator is closed. -/
theorem isClosed_range_matrixToeplitzOp_of_isInnerMatrixMultiplier {m r : ℕ}
    {Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hΘ : IsInnerMatrixMultiplier Θ) :
    IsClosed ((LinearMap.range (matrixToeplitzOp Θ).toLinearMap) :
      Set (PiLp 2 (fun _ : Fin m ↦ HardySpace))) :=
  hΘ.isometry.isClosedEmbedding.isClosed_range

/-- The matrix model space $K_\Theta = \mathrm{ran}(T_\Theta)^\perp \subseteq
H^2(\mathbb{T}; \mathbb{C}^m)$. -/
def matrixModelSpace {m r : ℕ}
    (Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    Submodule ℂ (PiLp 2 (fun _ : Fin m ↦ HardySpace)) :=
  (LinearMap.range (matrixToeplitzOp Θ).toLinearMap)ᗮ

/-- Definitional unfolding of `HardySpace.matrixModelSpace`. -/
theorem matrixModelSpace_def {m r : ℕ}
    (Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    matrixModelSpace Θ = (LinearMap.range (matrixToeplitzOp Θ).toLinearMap)ᗮ :=
  rfl

/-- Every matrix model space $K_\Theta$ is closed. -/
theorem isClosed_matrixModelSpace {m r : ℕ}
    (Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    IsClosed (matrixModelSpace Θ : Set (PiLp 2 (fun _ : Fin m ↦ HardySpace))) :=
  Submodule.isClosed_orthogonal _

/-- The matrix model space $K_\Theta$ of an analytic matrix $\Theta$ is invariant under the
adjoint shift $S_m^*$. -/
theorem adjoint_piLpShift_mem_matrixModelSpace {m r : ℕ}
    {Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hΘ : IsAnalyticMatrix Θ)
    {f : PiLp 2 (fun _ : Fin m ↦ HardySpace)} (hf : f ∈ matrixModelSpace Θ) :
    ContinuousLinearMap.adjoint (piLpShift m) f ∈ matrixModelSpace Θ := by
  rw [matrixModelSpace_def, Submodule.mem_orthogonal] at hf ⊢
  rintro _ ⟨g, rfl⟩
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_right]
  have hS : piLpShift m (matrixToeplitzOp Θ g) = matrixToeplitzOp Θ (piLpShift r g) := by
    have := congrArg (fun T ↦ T g) (piLpShift_comp_matrixToeplitzOp hΘ)
    simpa only [ContinuousLinearMap.comp_apply] using this
  change ⟪piLpShift m (matrixToeplitzOp Θ g), f⟫_ℂ = 0
  rw [hS]
  exact hf _ ⟨piLpShift r g, rfl⟩

/-- A square inner matrix multiplier satisfies $\Theta \Theta^* = I_m$. -/
theorem IsInnerMatrixMultiplier.mul_conjTranspose_eq_one {m : ℕ}
    {Θ : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hΘ : IsInnerMatrixMultiplier Θ) : Θ * Θᴴ = 1 :=
  mul_eq_one_comm.mpr hΘ.2

/-- Pointwise evaluation of an essentially bounded matrix symbol on `UnitAddCircle`. -/
def boundaryMatrix {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (t : UnitAddCircle) : Matrix (Fin m) (Fin r) ℂ :=
  Matrix.of fun i j ↦ A i j t

/-- Definitional unfolding of `HardySpace.boundaryMatrix`. -/
theorem boundaryMatrix_def {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (t : UnitAddCircle) :
    boundaryMatrix A t = Matrix.of fun i j ↦ A i j t :=
  rfl

/-- Entrywise evaluation of `HardySpace.boundaryMatrix`. -/
@[simp, grind =]
theorem boundaryMatrix_apply {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (t : UnitAddCircle) (i : Fin m) (j : Fin r) :
    boundaryMatrix A t i j = A i j t :=
  rfl

/-- Almost everywhere, `boundaryMatrix Aᴴ t` equals `(boundaryMatrix A t)ᴴ`. -/
theorem ae_boundaryMatrix_conjTranspose {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    ∀ᵐ t ∂AddCircle.haarAddCircle, boundaryMatrix Aᴴ t = (boundaryMatrix A t)ᴴ := by
  have h : ∀ j i, ∀ᵐ t ∂AddCircle.haarAddCircle,
      boundaryMatrix Aᴴ t j i = (boundaryMatrix A t)ᴴ j i := fun j i ↦ by
    filter_upwards [Lp.coeFn_star (A i j)] with t ht
    rw [boundaryMatrix_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      boundaryMatrix_apply, ht, Pi.star_apply]
  exact (ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun i ↦ h j i).mono fun t ht ↦
    Matrix.ext fun j i ↦ ht j i

/-- Almost everywhere, `boundaryMatrix (A * B) t` equals
`boundaryMatrix A t * boundaryMatrix B t`. -/
theorem ae_boundaryMatrix_mul {m r s : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (B : Matrix (Fin r) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    ∀ᵐ t ∂AddCircle.haarAddCircle,
      boundaryMatrix (A * B) t = boundaryMatrix A t * boundaryMatrix B t := by
  have hmul : ∀ i j k, ∀ᵐ t ∂AddCircle.haarAddCircle,
      ((A i j * B j k : LinfT) t) = A i j t * B j k t := fun i j k ↦ by
    filter_upwards [Lp.coeFn_mul (A i j) (B j k)] with t ht
    exact ht
  have hsum : ∀ i k, ∀ᵐ t ∂AddCircle.haarAddCircle,
      ((∑ j : Fin r, A i j * B j k : LinfT) t) = ∑ j : Fin r, ((A i j * B j k : LinfT) t) :=
    fun i k ↦ by
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Fin r ↦ A i j * B j k)] with t ht
      simpa using ht
  have h : ∀ i k, ∀ᵐ t ∂AddCircle.haarAddCircle,
      boundaryMatrix (A * B) t i k = (boundaryMatrix A t * boundaryMatrix B t) i k :=
    fun i k ↦ by
      have hmul_ik : ∀ᵐ t ∂AddCircle.haarAddCircle,
          ∀ j : Fin r, ((A i j * B j k : LinfT) t) = A i j t * B j k t :=
        ae_all_iff.mpr fun j ↦ hmul i j k
      filter_upwards [hsum i k, hmul_ik] with t hs hm
      simp only [boundaryMatrix_apply, Matrix.mul_apply] at hs ⊢
      rw [hs]
      exact Finset.sum_congr rfl fun j _ ↦ hm j
  exact (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ h i k).mono fun t ht ↦
    Matrix.ext fun i k ↦ ht i k

/-- Almost everywhere, `boundaryMatrix 1 t = 1`. -/
theorem ae_boundaryMatrix_one {m : ℕ} :
    ∀ᵐ t ∂AddCircle.haarAddCircle,
      boundaryMatrix
        (1 : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) t = 1 := by
  have h : ∀ i j : Fin m, ∀ᵐ t ∂AddCircle.haarAddCircle,
      boundaryMatrix
        (1 : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) t i j =
        (1 : Matrix (Fin m) (Fin m) ℂ) i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht
      simp [Matrix.one_apply_eq, ht]
    · filter_upwards [Lp.coeFn_zero ℂ ∞ μT] with t ht
      rw [boundaryMatrix_apply, Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, ht]
      rfl
  exact (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ h i j).mono fun t ht ↦
    Matrix.ext fun i j ↦ ht i j

/-- Almost everywhere characterization of $\Theta^* \Theta = I_r$. -/
theorem conjTranspose_mul_self_eq_one_iff_ae {m r : ℕ}
    (Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    Θᴴ * Θ = 1 ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle, (boundaryMatrix Θ t)ᴴ * boundaryMatrix Θ t = 1 := by
  have hprod : ∀ᵐ t ∂μT,
      boundaryMatrix (Θᴴ * Θ) t = (boundaryMatrix Θ t)ᴴ * boundaryMatrix Θ t := by
    filter_upwards [ae_boundaryMatrix_mul Θᴴ Θ, ae_boundaryMatrix_conjTranspose Θ]
      with t hm hct
    rw [hm, hct]
  constructor
  · intro h
    filter_upwards [hprod, ae_boundaryMatrix_one (m := r)] with t ht h1
    rw [← ht, h, h1]
  · intro hae
    refine Matrix.ext fun i j ↦ Lp.ext ?_
    filter_upwards [hprod, ae_boundaryMatrix_one (m := r), hae] with t ht h1 hinner
    have hij := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ M i j)
      (ht.trans hinner |>.trans h1.symm)
    simpa [boundaryMatrix_apply] using hij

/-- An analytic matrix multiplier $\Theta$ is inner if and only if $\Theta(t)$ is an isometry
($\Theta(t)^* \Theta(t) = I_r$) for almost every $t \in \mathbb{T}$. -/
theorem isInnerMatrixMultiplier_iff_ae {m r : ℕ}
    {Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))} :
    IsInnerMatrixMultiplier Θ ↔
      IsAnalyticMatrix Θ ∧
        ∀ᵐ t ∂AddCircle.haarAddCircle, (boundaryMatrix Θ t)ᴴ * boundaryMatrix Θ t = 1 :=
  and_congr_right fun _ ↦ conjTranspose_mul_self_eq_one_iff_ae Θ

/-- Every inner matrix multiplier satisfies $\Theta(t)^* \Theta(t) = I_r$ almost everywhere. -/
theorem IsInnerMatrixMultiplier.ae_conjTranspose_mul_self {m r : ℕ}
    {Θ : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hΘ : IsInnerMatrixMultiplier Θ) :
    ∀ᵐ t ∂AddCircle.haarAddCircle, (boundaryMatrix Θ t)ᴴ * boundaryMatrix Θ t = 1 :=
  (conjTranspose_mul_self_eq_one_iff_ae Θ).mp hΘ.2

/-- Every square inner matrix multiplier satisfies $\Theta(t) \Theta(t)^* = I_m$ almost
everywhere. -/
theorem IsInnerMatrixMultiplier.ae_mul_conjTranspose {m : ℕ}
    {Θ : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hΘ : IsInnerMatrixMultiplier Θ) :
    ∀ᵐ t ∂AddCircle.haarAddCircle, boundaryMatrix Θ t * (boundaryMatrix Θ t)ᴴ = 1 :=
  hΘ.ae_conjTranspose_mul_self.mono fun _ ht ↦ mul_eq_one_comm.mpr ht

/-- Holomorphic extension to the unit disk of an essentially bounded matrix symbol, evaluated
entrywise via `HardySpace.diskFunction`. -/
def diskMatrix {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (z : ℂ) : Matrix (Fin m) (Fin r) ℂ :=
  Matrix.of fun i j ↦ (toeplitz (A i j) (hardyBasis 0)).diskFunction z

/-- Definitional unfolding of `HardySpace.diskMatrix`. -/
theorem diskMatrix_def {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (z : ℂ) :
    diskMatrix A z = Matrix.of fun i j ↦ (toeplitz (A i j) (hardyBasis 0)).diskFunction z :=
  rfl

/-- Entrywise evaluation of `HardySpace.diskMatrix`. -/
@[simp, grind =]
theorem diskMatrix_apply {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (z : ℂ) (i : Fin m) (j : Fin r) :
    diskMatrix A z i j = (toeplitz (A i j) (hardyBasis 0)).diskFunction z :=
  rfl

private lemma diskFunction_finset_sum {ι : Type*} (s : Finset ι) (g : ι → HardySpace)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (∑ j ∈ s, g j).diskFunction z = ∑ j ∈ s, (g j).diskFunction z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HardySpace.diskFunction_add _ _ hz, ih]

/-- The disk matrix of the zero symbol vanishes identically. -/
@[simp]
theorem diskMatrix_zero {m r : ℕ} (z : ℂ) :
    diskMatrix
      (0 : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) z = 0 := by
  ext i j
  simp

/-- The disk matrix of the identity symbol is the identity matrix. -/
@[simp]
theorem diskMatrix_one {m : ℕ} (z : ℂ) :
    diskMatrix
      (1 : Matrix (Fin m) (Fin m) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) z = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply_eq, toeplitz_one]
  · simp [Matrix.one_apply_ne hij]

/-- Additivity of `HardySpace.diskMatrix` on the open unit disk. -/
theorem diskMatrix_add {m r : ℕ}
    (A B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    {z : ℂ} (hz : ‖z‖ < 1) :
    diskMatrix (A + B) z = diskMatrix A z + diskMatrix B z := by
  ext i j
  simp [map_add, HardySpace.diskFunction_add _ _ hz]

/-- Scalar homogeneity of `HardySpace.diskMatrix`. -/
theorem diskMatrix_smul {m r : ℕ} (c : ℂ)
    (A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (z : ℂ) :
    diskMatrix (c • A) z = c • diskMatrix A z := by
  ext i j
  simp [map_smul, HardySpace.diskFunction_smul]

/-- Multiplicativity of `HardySpace.diskMatrix` on the open unit disk for analytic matrix
symbols. -/
theorem diskMatrix_mul {m r s : ℕ}
    {A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {B : Matrix (Fin r) (Fin s) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsAnalyticMatrix A) (hB : IsAnalyticMatrix B) {z : ℂ} (hz : ‖z‖ < 1) :
    diskMatrix (A * B) z = diskMatrix A z * diskMatrix B z := by
  ext i k
  simp only [diskMatrix_apply, Matrix.mul_apply, map_sum, sum_apply,
    diskFunction_finset_sum _ _ hz]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp : toeplitz (A i j * B j k) = toeplitz (A i j) ∘L toeplitz (B j k) :=
    (toeplitz_comp_of_analytic (A i j) (B j k)
      ((mem_hardyMultiplierAlgebra_iff _).mp (hB j k))).symm
  rw [hcomp, ContinuousLinearMap.comp_apply, diskFunction_toeplitz_apply (hA i j) _ hz]

/-- Two analytic matrix symbols with the same disk matrix on the open unit disk are equal. -/
theorem eq_of_eqOn_diskMatrix {m r : ℕ}
    {A B : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsAnalyticMatrix A) (hB : IsAnalyticMatrix B)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMatrix A z = diskMatrix B z) : A = B := by
  refine Matrix.ext fun i j ↦ ?_
  exact eq_of_eqOn_diskFunction_toeplitz (hA i j) (hB i j) fun z hz ↦
    congrArg (fun M : Matrix (Fin m) (Fin r) ℂ ↦ M i j) (heq z hz)

/-- Constant matrix embedding
$\mathbb{C}^{m \times r} \hookrightarrow L^\infty_{m \times r}(\mathbb{T})$. -/
def matrixConstLinf {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℂ) :
    Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  Matrix.of fun i j ↦ Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) (U i j)

/-- Definitional unfolding of `HardySpace.matrixConstLinf`. -/
theorem matrixConstLinf_def {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℂ) :
    matrixConstLinf U =
      Matrix.of fun i j ↦ Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) (U i j) :=
  rfl

/-- Entrywise evaluation of `HardySpace.matrixConstLinf`. -/
@[simp, grind =]
theorem matrixConstLinf_apply {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℂ)
    (i : Fin m) (j : Fin r) :
    matrixConstLinf U i j = Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) (U i j) :=
  rfl

private lemma const_linf_eq_algebraMap (c : ℂ) :
    Lp.const ∞ μT c = algebraMap ℂ LinfT c := by
  simpa only [Algebra.algebraMap_self_apply] using
    (Lp.algebraMap_eq_const (R := ℂ) (μ := μT) c).symm

/-- Every constant matrix embedding is analytic. -/
theorem isAnalyticMatrix_matrixConstLinf {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℂ) :
    IsAnalyticMatrix (matrixConstLinf U) := fun i j ↦ by
  rw [matrixConstLinf_apply, const_linf_eq_algebraMap]
  exact Subalgebra.algebraMap_mem hardyMultiplierAlgebra (U i j)

/-- Action of the Toeplitz operator associated with a constant matrix. -/
theorem matrixToeplitzOp_matrixConstLinf {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℂ)
    (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) :
    matrixToeplitzOp (matrixConstLinf U) f =
      WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin r, U i j • f j) := by
  refine PiLp.ext fun i ↦ ?_
  simp only [matrixToeplitzOp_apply, matrixConstLinf_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toeplitz_const, smul_apply, ContinuousLinearMap.id_apply]

/-- Coordinatewise action of `matrixToeplitzOp (matrixConstLinf U)`. -/
theorem matrixToeplitzOp_matrixConstLinf_apply {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℂ)
    (f : PiLp 2 (fun _ : Fin r ↦ HardySpace)) (i : Fin m) :
    matrixToeplitzOp (matrixConstLinf U) f i = ∑ j : Fin r, U i j • f j := by
  rw [matrixToeplitzOp_matrixConstLinf]

/-- Embedding of the zero matrix is the zero symbol matrix. -/
@[simp]
theorem matrixConstLinf_zero {m r : ℕ} :
    matrixConstLinf (0 : Matrix (Fin m) (Fin r) ℂ) = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [matrixConstLinf_apply, Matrix.zero_apply, const_linf_eq_algebraMap, map_zero,
    Matrix.zero_apply]

/-- Embedding of the identity matrix is the identity symbol matrix. -/
@[simp]
theorem matrixConstLinf_one {m : ℕ} :
    matrixConstLinf (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [matrixConstLinf_apply, const_linf_eq_algebraMap]
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply_eq]
  · simp [Matrix.one_apply_ne hij]

/-- Constant matrix embedding is additive. -/
theorem matrixConstLinf_add {m r : ℕ} (U V : Matrix (Fin m) (Fin r) ℂ) :
    matrixConstLinf (U + V) = matrixConstLinf U + matrixConstLinf V := by
  refine Matrix.ext fun i j ↦ ?_
  simp [const_linf_eq_algebraMap]

/-- Constant matrix embedding is homogeneous. -/
theorem matrixConstLinf_smul {m r : ℕ} (c : ℂ) (U : Matrix (Fin m) (Fin r) ℂ) :
    matrixConstLinf (c • U) = c • matrixConstLinf U := by
  refine Matrix.ext fun i j ↦ ?_
  simp [const_linf_eq_algebraMap, Algebra.smul_def]

/-- Constant matrix embedding preserves matrix multiplication. -/
theorem matrixConstLinf_mul {m r s : ℕ}
    (U : Matrix (Fin m) (Fin r) ℂ) (V : Matrix (Fin r) (Fin s) ℂ) :
    matrixConstLinf (U * V) = matrixConstLinf U * matrixConstLinf V := by
  refine Matrix.ext fun i k ↦ ?_
  simp [Matrix.mul_apply, const_linf_eq_algebraMap, map_sum]

/-- Constant matrix embedding commutes with conjugate transpose. -/
theorem matrixConstLinf_conjTranspose {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℂ) :
    (matrixConstLinf U)ᴴ = matrixConstLinf Uᴴ := by
  refine Matrix.ext fun j i ↦ Lp.ext ?_
  filter_upwards [Lp.coeFn_star (Lp.const ∞ μT (U i j)), Lp.coeFn_const ∞ μT (U i j),
    Lp.coeFn_const ∞ μT (star (U i j))] with t hs hc hsc
  rw [Matrix.conjTranspose_apply, matrixConstLinf_apply, matrixConstLinf_apply,
    Matrix.conjTranspose_apply, hs, Pi.star_apply, hc, hsc]
  rfl

/-- The constant matrix embedding into $L^\infty_{m \times r}(\mathbb{T})$ is injective. -/
theorem matrixConstLinf_injective {m r : ℕ} :
    Function.Injective (matrixConstLinf (m := m) (r := r)) := by
  intro U V hUV
  refine Matrix.ext fun i j ↦ ?_
  have hij : Lp.const ∞ μT (U i j) = Lp.const ∞ μT (V i j) :=
    congrArg (fun M : Matrix (Fin m) (Fin r) LinfT ↦ M i j) hUV
  have hint : ∫ t : UnitAddCircle, (Lp.const ∞ μT (U i j) : UnitAddCircle → ℂ) t ∂μT =
      ∫ t : UnitAddCircle, (Lp.const ∞ μT (V i j) : UnitAddCircle → ℂ) t ∂μT := by
    rw [hij]
  rw [integral_congr_ae (Lp.coeFn_const ∞ μT (U i j)),
    integral_congr_ae (Lp.coeFn_const ∞ μT (V i j))] at hint
  simp_rw [Function.const_apply] at hint
  rw [integral_const, integral_const, probReal_univ, one_smul, one_smul] at hint
  exact hint

/-- A constant matrix $U \in \mathbb{C}^{m \times r}$ embeds as an inner matrix multiplier if and
only if $U^* U = I_r$. -/
theorem isInnerMatrixMultiplier_matrixConstLinf_iff {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℂ) :
    IsInnerMatrixMultiplier (matrixConstLinf U) ↔ Uᴴ * U = 1 := by
  rw [isInnerMatrixMultiplier_iff, and_iff_right (isAnalyticMatrix_matrixConstLinf U),
    matrixConstLinf_conjTranspose, ← matrixConstLinf_mul, ← matrixConstLinf_one]
  exact matrixConstLinf_injective.eq_iff

private lemma eq_const_of_mem_hardyMultiplierAlgebra_star {a : LinfT}
    (ha : a ∈ hardyMultiplierAlgebra) (hsa : star a ∈ hardyMultiplierAlgebra) :
    a = Lp.const ∞ μT (fourierCoeff (a : UnitAddCircle → ℂ) 0) := by
  let c : ℂ := fourierCoeff (a : UnitAddCircle → ℂ) 0
  have hfc_a : ∀ k : ℤ, k ≠ 0 → fourierCoeff (a : UnitAddCircle → ℂ) k = 0 := by
    intro k hk
    rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
    · exact (mem_hardyMultiplierAlgebra_iff a).mp ha k hk_neg
    · have hs := (mem_hardyMultiplierAlgebra_iff (star a)).mp hsa (-k) (by omega)
      rwa [Lp.fourierCoeff_star, neg_neg, star_eq_zero] at hs
  have hfc_c : ∀ k : ℤ,
      fourierCoeff (Lp.const ∞ μT c : UnitAddCircle → ℂ) k = if k = 0 then c else 0 := by
    intro k
    rw [fourierCoeff_congr_ae (Lp.coeFn_const ∞ μT c)]
    by_cases hk : k = 0
    · subst hk
      simp only [fourierCoeff, Function.const_apply, neg_zero, fourier_zero, one_smul,
        integral_const, probReal_univ, ↓reduceIte]
    · simp only [fourierCoeff, Function.const_apply, smul_eq_mul, integral_mul_const]
      have h0 : (∫ t : UnitAddCircle, (fourier (T := 1) (-k) t : ℂ) ∂μT) =
          fourierCoeff (⇑(fourier (T := 1) 0)) k := by
        simp [fourierCoeff]
      rw [h0, congrFun (fourierCoeff_fourier (T := 1) 0) k, Pi.single_apply, ite_eq_right hk,
        zero_mul, ite_eq_right hk]
  have hae : (a : UnitAddCircle → ℂ) =ᵐ[μT] (Lp.const ∞ μT c : UnitAddCircle → ℂ) := by
    refine ((Lp.memLp a).integrable le_top).ae_eq_of_forall_fourierCoeff_eq
      ((Lp.memLp _).integrable le_top) fun k ↦ ?_
    rw [hfc_c]
    by_cases hk : k = 0
    · subst hk; simp [c]
    · simp [hk, hfc_a k hk]
  exact Lp.ext hae

/-- If both $A$ and $A^*$ are analytic matrix symbols, then $A$ is constant almost everywhere. -/
theorem exists_const_of_isAnalyticMatrix_conjTranspose {m r : ℕ}
    {A : Matrix (Fin m) (Fin r) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    (hA : IsAnalyticMatrix A) (hA_adj : IsAnalyticMatrix Aᴴ) :
    ∃ U : Matrix (Fin m) (Fin r) ℂ, A = matrixConstLinf U := by
  let U : Matrix (Fin m) (Fin r) ℂ :=
    Matrix.of fun i j ↦ fourierCoeff (A i j : UnitAddCircle → ℂ) 0
  refine ⟨U, ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  exact eq_const_of_mem_hardyMultiplierAlgebra_star (hA i j) (hA_adj j i)

end InnerAndModelSpace

end HardySpace
