module

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Topology.Algebra.OrthogonalGroup
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Normalized Haar Measure and Symmetries on Real Orthogonal Groups

This module develops index-equivalence reindexing and row/column orthonormality bounds on
`Matrix.orthogonalGroup n ℝ` (reusing the compact topological group structure from
`TauCeti.Topology.Algebra.UnitaryGroup` and `TauCeti.Topology.Algebra.OrthogonalGroup`), defines
the normalized bi-invariant Haar probability measure `MeasureTheory.orthogonalHaar n` for any
finite index type `n` by pushing forward canonical `MeasureTheory.orthogonalHaarProbMeasure` along
`Fintype.equivFin n`, constructs explicit orthogonal symmetry elements (using `Matrix.givensMatrix`
for `π / 4` Givens rotations), and establishes odd-multiplicity sign-flip vanishing together with
exact first- and second-order entry moments.

## Main declarations

* `Matrix.mul_transpose_self_orthogonalGroup`, `Matrix.transpose_mul_self_orthogonalGroup`,
  `Matrix.sum_mul_row_of_mem_orthogonalGroup`, `Matrix.sum_sq_row_of_mem_orthogonalGroup`,
  `Matrix.sum_mul_col_of_mem_orthogonalGroup`, `Matrix.sum_sq_col_of_mem_orthogonalGroup`,
  `Matrix.abs_entry_le_one_of_mem_orthogonalGroup`: row and column orthonormality and entry bounds.
* `Matrix.reindexOrthogonalGroup`, `Matrix.reindexOrthogonalGroup_def`,
  `Matrix.coe_reindexOrthogonalGroup`, `Matrix.continuous_reindexOrthogonalGroup`,
  `Matrix.measurable_reindexOrthogonalGroup`: multiplicative homeomorphism of orthogonal groups
  induced by an index equivalence `e : n ≃ m`.
* `MeasureTheory.orthogonalHaar`, `MeasureTheory.orthogonalHaar_def`,
  `MeasureTheory.orthogonalHaar_fin`, `MeasureTheory.measurePreserving_mul_left_orthogonalHaar`,
  `MeasureTheory.measurePreserving_mul_right_orthogonalHaar`,
  `MeasureTheory.measurePreserving_inv_orthogonalHaar`,
  `MeasureTheory.integrable_of_continuous_orthogonalHaar`,
  `MeasureTheory.integral_mul_left_orthogonalHaar`,
  `MeasureTheory.integral_mul_right_orthogonalHaar`, `MeasureTheory.integral_inv_orthogonalHaar`,
  `MeasureTheory.integral_transpose_orthogonalHaar`: normalized bi-invariant, inversion-invariant,
  and transpose-invariant Haar probability measure on `Matrix.orthogonalGroup n ℝ`.
* `Matrix.signFlipOrthogonal`, `Matrix.reflectOrthogonal`, `Matrix.permOrthogonal`,
  `Matrix.givensQuarterPiOrthogonal`, `Matrix.integral_perm_left_orthogonalHaar`,
  `Matrix.integral_perm_right_orthogonalHaar`: explicit sign-flip, coordinate-reflection,
  permutation, and `π / 4` Givens-rotation elements of `Matrix.orthogonalGroup n ℝ`.
* `Matrix.integral_finset_prod_orthogonalHaar_eq_zero_of_odd_row`,
  `Matrix.integral_finset_prod_orthogonalHaar_eq_zero_of_odd_col`,
  `Matrix.integral_entry_orthogonalHaar`, `Matrix.integral_entry_mul_entry_orthogonalHaar`:
  odd-multiplicity sign-flip vanishing and exact first and second entry moments for arbitrary finite
  index types `n`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix Topology

/-! ### 1. Orthonormality, Entry Bounds, and Reindexing on `Matrix.orthogonalGroup n ℝ` -/

namespace Matrix

section OrthonormalityAndReindex

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma coe_mul_orthogonalGroup (U V : Matrix.orthogonalGroup n ℝ) :
    ((U * V : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (U : Matrix n n ℝ) * (V : Matrix n n ℝ) := by rfl

private lemma coe_inv_orthogonalGroup (V : Matrix.orthogonalGroup n ℝ) :
    ((V⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) = (V : Matrix n n ℝ)ᵀ := by
  rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Right orthogonality `V * Vᵀ = 1` for `V : Matrix.orthogonalGroup n ℝ`. -/
theorem mul_transpose_self_orthogonalGroup (V : Matrix.orthogonalGroup n ℝ) :
    (V : Matrix n n ℝ) * (V : Matrix n n ℝ)ᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).1 V.2

/-- Left orthogonality `Vᵀ * V = 1` for `V : Matrix.orthogonalGroup n ℝ`. -/
theorem transpose_mul_self_orthogonalGroup (V : Matrix.orthogonalGroup n ℝ) :
    (V : Matrix n n ℝ)ᵀ * (V : Matrix n n ℝ) = 1 := (mem_orthogonalGroup_iff' n ℝ).1 V.2

/-- Row inner product of a real orthogonal matrix equals the Kronecker delta. -/
theorem sum_mul_row_of_mem_orthogonalGroup {A : Matrix n n ℝ}
    (hA : A ∈ Matrix.orthogonalGroup n ℝ) (i j : n) :
    ∑ k : n, A i k * A j k = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    congrFun (congrFun ((mem_orthogonalGroup_iff n ℝ).1 hA) i) j

/-- Squared Euclidean norm of each row of a real orthogonal matrix equals `1`. -/
theorem sum_sq_row_of_mem_orthogonalGroup {A : Matrix n n ℝ}
    (hA : A ∈ Matrix.orthogonalGroup n ℝ) (i : n) : ∑ k : n, A i k ^ 2 = 1 := by
  simpa [sq] using sum_mul_row_of_mem_orthogonalGroup hA i i

/-- Column inner product of a real orthogonal matrix equals the Kronecker delta. -/
theorem sum_mul_col_of_mem_orthogonalGroup {A : Matrix n n ℝ}
    (hA : A ∈ Matrix.orthogonalGroup n ℝ) (j k : n) :
    ∑ i : n, A i j * A i k = if j = k then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    congrFun (congrFun ((mem_orthogonalGroup_iff' n ℝ).1 hA) j) k

/-- Squared Euclidean norm of each column of a real orthogonal matrix equals `1`. -/
theorem sum_sq_col_of_mem_orthogonalGroup {A : Matrix n n ℝ}
    (hA : A ∈ Matrix.orthogonalGroup n ℝ) (j : n) : ∑ i : n, A i j ^ 2 = 1 := by
  simpa [sq] using sum_mul_col_of_mem_orthogonalGroup hA j j

/-- Every entry of a real orthogonal matrix has absolute value at most `1`. -/
theorem abs_entry_le_one_of_mem_orthogonalGroup {A : Matrix n n ℝ}
    (hA : A ∈ Matrix.orthogonalGroup n ℝ) (i j : n) : |A i j| ≤ 1 := by
  have hle : A i j ^ 2 ≤ ∑ k : n, A i k ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (A i k)) (Finset.mem_univ j)
  rw [sum_sq_row_of_mem_orthogonalGroup hA i] at hle
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Group isomorphism between `Matrix.orthogonalGroup n ℝ` and `Matrix.orthogonalGroup m ℝ`
induced by an index equivalence `e : n ≃ m`. -/
def reindexOrthogonalGroup {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m) :
    Matrix.orthogonalGroup n ℝ ≃* Matrix.orthogonalGroup m ℝ where
  toFun V := ⟨Matrix.reindex e e (V : Matrix n n ℝ), by
    rw [mem_orthogonalGroup_iff, Matrix.transpose_reindex]
    have hmul : Matrix.reindex e e (V : Matrix n n ℝ) *
          Matrix.reindex e e ((V : Matrix n n ℝ)ᵀ) =
        Matrix.reindexAlgEquiv ℝ ℝ e ((V : Matrix n n ℝ) * (V : Matrix n n ℝ)ᵀ) :=
      (map_mul (Matrix.reindexAlgEquiv ℝ ℝ e) _ _).symm
    rw [hmul, (mem_orthogonalGroup_iff n ℝ).1 V.2]
    exact map_one (Matrix.reindexAlgEquiv ℝ ℝ e)⟩
  invFun W := ⟨Matrix.reindex e.symm e.symm (W : Matrix m m ℝ), by
    rw [mem_orthogonalGroup_iff, Matrix.transpose_reindex]
    have hmul : Matrix.reindex e.symm e.symm (W : Matrix m m ℝ) *
          Matrix.reindex e.symm e.symm ((W : Matrix m m ℝ)ᵀ) =
        Matrix.reindexAlgEquiv ℝ ℝ e.symm ((W : Matrix m m ℝ) * (W : Matrix m m ℝ)ᵀ) :=
      (map_mul (Matrix.reindexAlgEquiv ℝ ℝ e.symm) _ _).symm
    rw [hmul, (mem_orthogonalGroup_iff m ℝ).1 W.2]
    exact map_one (Matrix.reindexAlgEquiv ℝ ℝ e.symm)⟩
  left_inv V := by ext i j; simp
  right_inv W := by ext i j; simp
  map_mul' U V := by
    ext i j
    exact congrFun (congrFun (map_mul (Matrix.reindexAlgEquiv ℝ ℝ e)
      (U : Matrix n n ℝ) (V : Matrix n n ℝ)) i) j

/-- Definitional unfolding of `Matrix.reindexOrthogonalGroup`. -/
theorem reindexOrthogonalGroup_def {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (V : Matrix.orthogonalGroup n ℝ) :
    (reindexOrthogonalGroup e V : Matrix m m ℝ) = Matrix.reindex e e (V : Matrix n n ℝ) := by rfl

/-- Coercion of `Matrix.reindexOrthogonalGroup e V` to `Matrix m m ℝ`. -/
@[simp, grind =] theorem coe_reindexOrthogonalGroup {m : Type*} [Fintype m] [DecidableEq m]
    (e : n ≃ m) (V : Matrix.orthogonalGroup n ℝ) :
    (reindexOrthogonalGroup e V : Matrix m m ℝ) = Matrix.reindex e e (V : Matrix n n ℝ) := by rfl

/-- Continuity of `Matrix.reindexOrthogonalGroup e`. -/
@[continuity, fun_prop] theorem continuous_reindexOrthogonalGroup
    {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m) :
    Continuous (reindexOrthogonalGroup e) := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  exact (continuous_apply (e.symm j)).comp
    ((continuous_apply (e.symm i)).comp continuous_subtype_val)

/-- Borel measurability of `Matrix.reindexOrthogonalGroup e`. -/
@[fun_prop] theorem measurable_reindexOrthogonalGroup
    {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m) :
    Measurable (reindexOrthogonalGroup e) :=
  (continuous_reindexOrthogonalGroup e).measurable

end OrthonormalityAndReindex

end Matrix

/-! ### 2. Normalized Haar Probability Measure on `Matrix.orthogonalGroup n ℝ` -/

namespace MeasureTheory

section OrthogonalHaarMeasure

/-- Normalized Haar probability measure on `Matrix.orthogonalGroup n ℝ` for any finite index
type `n`, defined by pushing forward `MeasureTheory.orthogonalHaarProbMeasure (Fintype.card n)`
along `Fintype.equivFin n`. -/
def orthogonalHaar (n : Type*) [Fintype n] [DecidableEq n] :
    Measure (Matrix.orthogonalGroup n ℝ) :=
  (orthogonalHaarProbMeasure (Fintype.card n)).map
    (Matrix.reindexOrthogonalGroup (Fintype.equivFin n).symm)

/-- Definitional unfolding of `MeasureTheory.orthogonalHaar`. -/
theorem orthogonalHaar_def (n : Type*) [Fintype n] [DecidableEq n] :
    orthogonalHaar n =
      (orthogonalHaarProbMeasure (Fintype.card n)).map
        (Matrix.reindexOrthogonalGroup (Fintype.equivFin n).symm) := by rfl

instance instIsHaarMeasureOrthogonalHaar (n : Type*) [Fintype n] [DecidableEq n] :
    (orthogonalHaar n).IsHaarMeasure := by
  rw [orthogonalHaar_def]
  let Φ := Matrix.reindexOrthogonalGroup (Fintype.equivFin n).symm
  exact Measure.isHaarMeasure_map_of_isFiniteMeasure (orthogonalHaarProbMeasure (Fintype.card n))
    Φ.toMonoidHom (Matrix.continuous_reindexOrthogonalGroup _) Φ.surjective

instance instIsProbabilityMeasureOrthogonalHaar (n : Type*) [Fintype n] [DecidableEq n] :
    IsProbabilityMeasure (orthogonalHaar n) :=
  ⟨by rw [orthogonalHaar_def, Measure.map_apply
    (Matrix.measurable_reindexOrthogonalGroup _) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

instance instIsMulLeftInvariantOrthogonalHaar (n : Type*) [Fintype n] [DecidableEq n] :
    (orthogonalHaar n).IsMulLeftInvariant := inferInstance

instance instIsMulRightInvariantOrthogonalHaar (n : Type*) [Fintype n] [DecidableEq n] :
    (orthogonalHaar n).IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (orthogonalHaar n)

instance instIsInvInvariantOrthogonalHaar (n : Type*) [Fintype n] [DecidableEq n] :
    (orthogonalHaar n).IsInvInvariant :=
  Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (orthogonalHaar n)

/-- On `Fin N`, `MeasureTheory.orthogonalHaar (Fin N)` coincides with the canonical
`MeasureTheory.orthogonalHaarProbMeasure N`. -/
@[simp] theorem orthogonalHaar_fin (N : ℕ) :
    orthogonalHaar (Fin N) = orthogonalHaarProbMeasure N := by
  simpa using eq_orthogonalHaarProbMeasure_of_isMulLeftInvariant N (orthogonalHaar (Fin N))

/-- Group inversion `V ↦ V⁻¹` preserves `MeasureTheory.orthogonalHaar n`. -/
theorem measurePreserving_inv_orthogonalHaar (n : Type*) [Fintype n] [DecidableEq n] :
    MeasurePreserving Inv.inv (orthogonalHaar n) (orthogonalHaar n) :=
  ⟨(Homeomorph.inv (Matrix.orthogonalGroup n ℝ)).continuous.measurable, by simp⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Left multiplication by any `U : Matrix.orthogonalGroup n ℝ` preserves
`MeasureTheory.orthogonalHaar n`. -/
theorem measurePreserving_mul_left_orthogonalHaar (U : Matrix.orthogonalGroup n ℝ) :
    MeasurePreserving (U * ·) (orthogonalHaar n) (orthogonalHaar n) :=
  ⟨(Homeomorph.mulLeft U).continuous.measurable, map_mul_left_eq_self (orthogonalHaar n) U⟩

/-- Right multiplication by any `U : Matrix.orthogonalGroup n ℝ` preserves
`MeasureTheory.orthogonalHaar n`. -/
theorem measurePreserving_mul_right_orthogonalHaar (U : Matrix.orthogonalGroup n ℝ) :
    MeasurePreserving (· * U) (orthogonalHaar n) (orthogonalHaar n) :=
  ⟨(Homeomorph.mulRight U).continuous.measurable, map_mul_right_eq_self (orthogonalHaar n) U⟩

/-- Every continuous real-valued function on `Matrix.orthogonalGroup n ℝ` is integrable against
`MeasureTheory.orthogonalHaar n`. -/
theorem integrable_of_continuous_orthogonalHaar
    {f : Matrix.orthogonalGroup n ℝ → ℝ} (hf : Continuous f) :
    Integrable f (orthogonalHaar n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Left translation invariance of the Haar integral on `Matrix.orthogonalGroup n ℝ`. -/
theorem integral_mul_left_orthogonalHaar
    (f : Matrix.orthogonalGroup n ℝ → ℝ) (U : Matrix.orthogonalGroup n ℝ) :
    ∫ V, f (U * V) ∂orthogonalHaar n = ∫ V, f V ∂orthogonalHaar n := by
  have hmp : MeasurePreserving ((Homeomorph.mulLeft U).toMeasurableEquiv)
      (orthogonalHaar n) (orthogonalHaar n) :=
    measurePreserving_mul_left_orthogonalHaar U
  simpa using hmp.integral_comp' f

/-- Right translation invariance of the Haar integral on `Matrix.orthogonalGroup n ℝ`. -/
theorem integral_mul_right_orthogonalHaar
    (f : Matrix.orthogonalGroup n ℝ → ℝ) (U : Matrix.orthogonalGroup n ℝ) :
    ∫ V, f (V * U) ∂orthogonalHaar n = ∫ V, f V ∂orthogonalHaar n := by
  have hmp : MeasurePreserving ((Homeomorph.mulRight U).toMeasurableEquiv)
      (orthogonalHaar n) (orthogonalHaar n) :=
    measurePreserving_mul_right_orthogonalHaar U
  simpa using hmp.integral_comp' f

/-- Inversion invariance of the Haar integral on `Matrix.orthogonalGroup n ℝ`. -/
theorem integral_inv_orthogonalHaar (f : Matrix.orthogonalGroup n ℝ → ℝ) :
    ∫ V, f V⁻¹ ∂orthogonalHaar n = ∫ V, f V ∂orthogonalHaar n := by
  have hmp : MeasurePreserving ((Homeomorph.inv (Matrix.orthogonalGroup n ℝ)).toMeasurableEquiv)
      (orthogonalHaar n) (orthogonalHaar n) :=
    measurePreserving_inv_orthogonalHaar n
  simpa using hmp.integral_comp' f

/-- Matrix transpose `V ↦ Vᵀ` preserves `MeasureTheory.orthogonalHaar n` integrals. -/
theorem integral_transpose_orthogonalHaar (f : Matrix n n ℝ → ℝ) :
    ∫ V : Matrix.orthogonalGroup n ℝ, f (V : Matrix n n ℝ)ᵀ ∂orthogonalHaar n =
      ∫ V : Matrix.orthogonalGroup n ℝ, f (V : Matrix n n ℝ) ∂orthogonalHaar n := by
  have h : (fun V : Matrix.orthogonalGroup n ℝ ↦ f (V : Matrix n n ℝ)ᵀ) =
      fun V : Matrix.orthogonalGroup n ℝ ↦
        f ((V⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) := by
    ext V; rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [h]; exact integral_inv_orthogonalHaar
    (fun V : Matrix.orthogonalGroup n ℝ ↦ f (V : Matrix n n ℝ))

end OrthogonalHaarMeasure

end MeasureTheory

/-! ### 3. Explicit Orthogonal Symmetry Elements -/

namespace Matrix

section ExplicitElements

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma continuous_entry_orthogonalGroup (i j : n) :
    Continuous (fun V : Matrix.orthogonalGroup n ℝ ↦ (V : Matrix n n ℝ) i j) :=
  continuous_subtype_val.matrix_elem i j

private lemma integral_eq_zero_of_mul_left_neg {g : Matrix.orthogonalGroup n ℝ}
    {f : Matrix.orthogonalGroup n ℝ → ℝ} (hf : ∀ V, f (g * V) = -f V) :
    ∫ V, f V ∂MeasureTheory.orthogonalHaar n = 0 := by
  have h := MeasureTheory.integral_mul_left_orthogonalHaar f g
  simp_rw [hf, MeasureTheory.integral_neg] at h
  linarith

private lemma integral_eq_zero_of_mul_right_neg {g : Matrix.orthogonalGroup n ℝ}
    {f : Matrix.orthogonalGroup n ℝ → ℝ} (hf : ∀ V, f (V * g) = -f V) :
    ∫ V, f V ∂MeasureTheory.orthogonalHaar n = 0 := by
  have h := MeasureTheory.integral_mul_right_orthogonalHaar f g
  simp_rw [hf, MeasureTheory.integral_neg] at h
  linarith

/-- Diagonal sign-flip orthogonal matrix `diag(s)` for `s : n → ℝ` with `∀ i, s i ^ 2 = 1`. -/
def signFlipOrthogonal (s : n → ℝ) (hs : ∀ i, s i ^ 2 = 1) : Matrix.orthogonalGroup n ℝ :=
  ⟨Matrix.diagonal s, by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; simpa [sq] using hs i⟩

/-- Definitional unfolding of `Matrix.signFlipOrthogonal`. -/
theorem signFlipOrthogonal_def (s : n → ℝ) (hs : ∀ i, s i ^ 2 = 1) :
    (signFlipOrthogonal s hs : Matrix n n ℝ) = Matrix.diagonal s := by rfl

/-- Coercion of `Matrix.signFlipOrthogonal` to `Matrix n n ℝ`. -/
@[simp, grind =] theorem coe_signFlipOrthogonal (s : n → ℝ) (hs : ∀ i, s i ^ 2 = 1) :
    (signFlipOrthogonal s hs : Matrix n n ℝ) = Matrix.diagonal s := by rfl

/-- Left multiplication by `signFlipOrthogonal s hs` scales row `i` by `s i`. -/
@[simp] theorem signFlipOrthogonal_mul_apply (s : n → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (V : Matrix.orthogonalGroup n ℝ) (i j : n) :
    ((signFlipOrthogonal s hs * V : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) i j =
      s i * (V : Matrix n n ℝ) i j := by
  rw [coe_mul_orthogonalGroup, coe_signFlipOrthogonal, diagonal_mul]

/-- Right multiplication by `signFlipOrthogonal s hs` scales column `j` by `s j`. -/
@[simp] theorem mul_signFlipOrthogonal_apply (s : n → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (V : Matrix.orthogonalGroup n ℝ) (i j : n) :
    ((V * signFlipOrthogonal s hs : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) i j =
      (V : Matrix n n ℝ) i j * s j := by
  rw [coe_mul_orthogonalGroup, coe_signFlipOrthogonal, mul_diagonal]

/-- Hyperplane reflection across coordinate `r : n`, negating coordinate `r` and fixing all
others. -/
def reflectOrthogonal (r : n) : Matrix.orthogonalGroup n ℝ :=
  signFlipOrthogonal (fun i ↦ if i = r then -1 else 1) (fun i ↦ by split_ifs <;> norm_num)

/-- Definitional unfolding of `Matrix.reflectOrthogonal`. -/
theorem reflectOrthogonal_def (r : n) :
    reflectOrthogonal r =
      signFlipOrthogonal (fun i ↦ if i = r then -1 else 1) (fun i ↦ by split_ifs <;> norm_num) := by
  rfl

/-- Coercion of `Matrix.reflectOrthogonal r` to `Matrix n n ℝ`. -/
@[simp, grind =] theorem coe_reflectOrthogonal (r : n) :
    (reflectOrthogonal r : Matrix n n ℝ) = Matrix.diagonal (fun i ↦ if i = r then -1 else 1) := by
  rfl

/-- Left multiplication by `reflectOrthogonal r` negates row `r` and preserves all other rows. -/
@[simp] theorem reflectOrthogonal_mul_apply (r : n) (V : Matrix.orthogonalGroup n ℝ) (i j : n) :
    ((reflectOrthogonal r * V : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) i j =
      if i = r then -(V : Matrix n n ℝ) r j else (V : Matrix n n ℝ) i j := by
  rw [reflectOrthogonal_def, signFlipOrthogonal_mul_apply]; split_ifs with h <;> simp [h]

/-- Right multiplication by `reflectOrthogonal c` negates column `c` and preserves all other
columns. -/
@[simp] theorem mul_reflectOrthogonal_apply (c : n) (V : Matrix.orthogonalGroup n ℝ) (i j : n) :
    ((V * reflectOrthogonal c : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) i j =
      if j = c then -(V : Matrix n n ℝ) i c else (V : Matrix n n ℝ) i j := by
  rw [reflectOrthogonal_def, mul_signFlipOrthogonal_apply]; split_ifs with h <;> simp [h]

/-- Determinant of `reflectOrthogonal r` is `-1`. -/
theorem det_reflectOrthogonal (r : n) : (reflectOrthogonal r : Matrix n n ℝ).det = -1 := by
  rw [coe_reflectOrthogonal, det_diagonal]; simp

/-- Permutation orthogonal matrix associated to `σ : Equiv.Perm n`. -/
def permOrthogonal (σ : Equiv.Perm n) : Matrix.orthogonalGroup n ℝ :=
  ⟨Equiv.Perm.permMatrix ℝ σ, by
    rw [mem_orthogonalGroup_iff, transpose_permMatrix, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one]⟩

/-- Definitional unfolding of `Matrix.permOrthogonal`. -/
theorem permOrthogonal_def (σ : Equiv.Perm n) :
    (permOrthogonal σ : Matrix n n ℝ) = Equiv.Perm.permMatrix ℝ σ := by rfl

/-- Coercion of `Matrix.permOrthogonal σ` to `Matrix n n ℝ`. -/
@[simp, grind =] theorem coe_permOrthogonal (σ : Equiv.Perm n) :
    (permOrthogonal σ : Matrix n n ℝ) = Equiv.Perm.permMatrix ℝ σ := by rfl

/-- Left multiplication by `permOrthogonal σ` permutes rows via `i ↦ σ i`. -/
@[simp] theorem permOrthogonal_mul_apply (σ : Equiv.Perm n) (V : Matrix.orthogonalGroup n ℝ)
    (i j : n) :
    ((permOrthogonal σ * V : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) i j =
      (V : Matrix n n ℝ) (σ i) j := by
  have hcol : (Equiv.Perm.permMatrix ℝ σ * (V : Matrix n n ℝ)) i j =
      (Equiv.Perm.permMatrix ℝ σ *ᵥ (V : Matrix n n ℝ).col j) i := rfl
  rw [coe_mul_orthogonalGroup, coe_permOrthogonal, hcol, permMatrix_mulVec]; rfl

/-- Right multiplication by `permOrthogonal σ` permutes columns via `j ↦ σ⁻¹ j`. -/
@[simp] theorem mul_permOrthogonal_apply (σ : Equiv.Perm n) (V : Matrix.orthogonalGroup n ℝ)
    (i j : n) :
    ((V * permOrthogonal σ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) i j =
      (V : Matrix n n ℝ) i (σ⁻¹ j) := by
  have hrow : ((V : Matrix n n ℝ) * Equiv.Perm.permMatrix ℝ σ) i j =
      ((V : Matrix n n ℝ).row i ᵥ* Equiv.Perm.permMatrix ℝ σ) j := rfl
  rw [coe_mul_orthogonalGroup, coe_permOrthogonal, hrow, vecMul_permMatrix]; rfl

/-- Row-permutation invariance of `MeasureTheory.orthogonalHaar n` integrals. -/
theorem integral_perm_left_orthogonalHaar (σ : Equiv.Perm n) (f : Matrix n n ℝ → ℝ) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        f (Matrix.of fun i j ↦ (V : Matrix n n ℝ) (σ i) j) ∂MeasureTheory.orthogonalHaar n =
      ∫ V : Matrix.orthogonalGroup n ℝ, f (V : Matrix n n ℝ) ∂MeasureTheory.orthogonalHaar n := by
  have hfun : (fun V : Matrix.orthogonalGroup n ℝ ↦
      f (Matrix.of fun i j ↦ (V : Matrix n n ℝ) (σ i) j)) =
      fun V : Matrix.orthogonalGroup n ℝ ↦
        f ((permOrthogonal σ * V : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) := by
    ext V; congr 1; ext i j; simp
  rw [hfun]; exact MeasureTheory.integral_mul_left_orthogonalHaar
    (fun V : Matrix.orthogonalGroup n ℝ ↦ f (V : Matrix n n ℝ)) (permOrthogonal σ)

/-- Column-permutation invariance of `MeasureTheory.orthogonalHaar n` integrals. -/
theorem integral_perm_right_orthogonalHaar (τ : Equiv.Perm n) (f : Matrix n n ℝ → ℝ) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        f (Matrix.of fun i j ↦ (V : Matrix n n ℝ) i (τ j)) ∂MeasureTheory.orthogonalHaar n =
      ∫ V : Matrix.orthogonalGroup n ℝ, f (V : Matrix n n ℝ) ∂MeasureTheory.orthogonalHaar n := by
  have hfun : (fun V : Matrix.orthogonalGroup n ℝ ↦
      f (Matrix.of fun i j ↦ (V : Matrix n n ℝ) i (τ j))) =
      fun V : Matrix.orthogonalGroup n ℝ ↦
        f ((V * permOrthogonal τ⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) := by
    ext V; congr 1; ext i j; simp
  rw [hfun]; exact MeasureTheory.integral_mul_right_orthogonalHaar
    (fun V : Matrix.orthogonalGroup n ℝ ↦ f (V : Matrix n n ℝ)) (permOrthogonal τ⁻¹)

private lemma sum_erase_two {a b : n} (hab : a ≠ b) (f : n → ℝ) :
    ∑ k : n, f k = f a + (f b + ∑ k ∈ (Finset.univ.erase a).erase b, f k) := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]

/-- Planar `π / 4` Givens rotation in coordinates `(a, b)` (`a ≠ b`), realized via canonical
`Matrix.givensMatrix` as an element of `Matrix.orthogonalGroup n ℝ`. -/
def givensQuarterPiOrthogonal {a b : n} (hab : a ≠ b) : Matrix.orthogonalGroup n ℝ :=
  ⟨givensMatrix a b (Real.sqrt 2 / 2) (-(Real.sqrt 2 / 2)),
    givensMatrix_mem_unitaryGroup hab (by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [Real.norm_eq_abs, sq_abs]
      linarith)⟩

/-- Definitional unfolding of `Matrix.givensQuarterPiOrthogonal`. -/
theorem givensQuarterPiOrthogonal_def {a b : n} (hab : a ≠ b) :
    (givensQuarterPiOrthogonal hab : Matrix n n ℝ) =
      givensMatrix a b (Real.sqrt 2 / 2) (-(Real.sqrt 2 / 2)) := by rfl

/-- Coercion of `Matrix.givensQuarterPiOrthogonal hab` to `Matrix n n ℝ`. -/
@[simp, grind =] theorem coe_givensQuarterPiOrthogonal {a b : n} (hab : a ≠ b) :
    (givensQuarterPiOrthogonal hab : Matrix n n ℝ) =
      givensMatrix a b (Real.sqrt 2 / 2) (-(Real.sqrt 2 / 2)) := by rfl

/-- Left multiplication by `givensQuarterPiOrthogonal hab` replaces row `a` with
`(√2 / 2) * (row a - row b)`. -/
theorem givensQuarterPiOrthogonal_mul_apply_fst {a b : n} (hab : a ≠ b)
    (V : Matrix.orthogonalGroup n ℝ) (j : n) :
    ((givensQuarterPiOrthogonal hab * V : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) a j =
      (Real.sqrt 2 / 2) * ((V : Matrix n n ℝ) a j - (V : Matrix n n ℝ) b j) := by
  rw [coe_mul_orthogonalGroup, coe_givensQuarterPiOrthogonal, Matrix.mul_apply, sum_erase_two hab]
  have hzero : ∑ k ∈ (Finset.univ.erase a).erase b,
      givensMatrix a b (Real.sqrt 2 / 2) (-(Real.sqrt 2 / 2)) a k *
        (V : Matrix n n ℝ) k j = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [givensMatrix_apply_of_ne_col (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        (Finset.mem_erase.mp hk).1]
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm]
  rw [hzero, givensMatrix_apply_pp, givensMatrix_apply_pq hab]; ring

/-- Left multiplication by `givensQuarterPiOrthogonal hab` replaces row `b` with
`(√2 / 2) * (row a + row b)`. -/
theorem givensQuarterPiOrthogonal_mul_apply_snd {a b : n} (hab : a ≠ b)
    (V : Matrix.orthogonalGroup n ℝ) (j : n) :
    ((givensQuarterPiOrthogonal hab * V : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) b j =
      (Real.sqrt 2 / 2) * ((V : Matrix n n ℝ) a j + (V : Matrix n n ℝ) b j) := by
  rw [coe_mul_orthogonalGroup, coe_givensQuarterPiOrthogonal, Matrix.mul_apply, sum_erase_two hab]
  have hzero : ∑ k ∈ (Finset.univ.erase a).erase b,
      givensMatrix a b (Real.sqrt 2 / 2) (-(Real.sqrt 2 / 2)) b k *
        (V : Matrix n n ℝ) k j = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [givensMatrix_apply_of_ne_col (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        (Finset.mem_erase.mp hk).1]
      simp [(Finset.mem_erase.mp hk).1.symm]
  rw [hzero, givensMatrix_apply_qp hab, givensMatrix_apply_qq hab, star_trivial, star_trivial,
    neg_neg]; ring

/-- Left multiplication by `givensQuarterPiOrthogonal hab` leaves all rows `i ∉ {a, b}`
unchanged. -/
theorem givensQuarterPiOrthogonal_mul_apply_of_ne {a b i : n} (hab : a ≠ b)
    (hia : i ≠ a) (hib : i ≠ b) (V : Matrix.orthogonalGroup n ℝ) (j : n) :
    ((givensQuarterPiOrthogonal hab * V : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) i j =
      (V : Matrix n n ℝ) i j := by
  rw [coe_mul_orthogonalGroup, coe_givensQuarterPiOrthogonal, Matrix.mul_apply,
    Finset.sum_eq_single i (fun k _ hki ↦ by
      rw [givensMatrix_apply_of_ne_row hia hib]; simp [hki.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    givensMatrix_apply_of_ne_row hia hib]
  simp

end ExplicitElements

/-! ### 4. Odd-Multiplicity Sign-Flip Vanishing and First/Second Entry Moments -/

section SignFlipAndLowMoments

/-- **Odd-multiplicity row sign-flip vanishing.** If row `r : n` appears an odd number of times
among the factors of a finite product of entries `∏ k ∈ s, V (row k) (col k)`, its Haar
expectation vanishes. -/
theorem integral_finset_prod_orthogonalHaar_eq_zero_of_odd_row
    {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (row col : ι → n) (r : n) (hodd : Odd (s.filter fun k ↦ row k = r).card) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        ∏ k ∈ s, (V : Matrix n n ℝ) (row k) (col k) ∂MeasureTheory.orthogonalHaar n = 0 := by
  refine integral_eq_zero_of_mul_left_neg (g := reflectOrthogonal r) fun V ↦ ?_
  have hprod : ∏ k ∈ s,
      ((reflectOrthogonal r * V : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) (row k) (col k) =
      (∏ k ∈ s, if row k = r then (-1 : ℝ) else 1) *
        ∏ k ∈ s, (V : Matrix n n ℝ) (row k) (col k) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [reflectOrthogonal_mul_apply]; split_ifs with h <;> simp [h]
  have hsign : (∏ k ∈ s, if row k = r then (-1 : ℝ) else 1) = -1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hodd.neg_one_pow]
  rw [hprod, hsign, neg_one_mul]

/-- **Odd-multiplicity column sign-flip vanishing.** If column `c : n` appears an odd number of
times among the factors of a finite product of entries `∏ k ∈ s, V (row k) (col k)`, its Haar
expectation vanishes. -/
theorem integral_finset_prod_orthogonalHaar_eq_zero_of_odd_col
    {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (row col : ι → n) (c : n) (hodd : Odd (s.filter fun k ↦ col k = c).card) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        ∏ k ∈ s, (V : Matrix n n ℝ) (row k) (col k) ∂MeasureTheory.orthogonalHaar n = 0 := by
  refine integral_eq_zero_of_mul_right_neg (g := reflectOrthogonal c) fun V ↦ ?_
  have hprod : ∏ k ∈ s,
      ((V * reflectOrthogonal c : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) (row k) (col k) =
      (∏ k ∈ s, if col k = c then (-1 : ℝ) else 1) *
        ∏ k ∈ s, (V : Matrix n n ℝ) (row k) (col k) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [mul_reflectOrthogonal_apply]; split_ifs with h <;> simp [h]
  have hsign : (∏ k ∈ s, if col k = c then (-1 : ℝ) else 1) = -1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hodd.neg_one_pow]
  rw [hprod, hsign, neg_one_mul]

/-- **First moment of a Haar-orthogonal matrix entry**: for any finite index type `n`, every
entry `(V : Matrix n n ℝ) i j` has Haar expectation `0`. -/
theorem integral_entry_orthogonalHaar {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i j ∂MeasureTheory.orthogonalHaar n = 0 :=
  integral_eq_zero_of_mul_left_neg (g := reflectOrthogonal i) fun V ↦ by simp

/-- **Second moment of Haar-orthogonal matrix entries** for any finite index type `n`:
`𝔼[V i j * V m k] = if i = m ∧ j = k then (Fintype.card n : ℝ)⁻¹ else 0`. -/
theorem integral_entry_mul_entry_orthogonalHaar {n : Type*} [Fintype n] [DecidableEq n]
    (i m j k : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) m k ∂MeasureTheory.orthogonalHaar n =
      if i = m ∧ j = k then (Fintype.card n : ℝ)⁻¹ else 0 := by
  by_cases him : i = m
  · subst him
    by_cases hjk : j = k
    · subst hjk; simp only [and_self, ↓reduceIte]
      have hcol : ∀ c : n,
          (∫ V : Matrix.orthogonalGroup n ℝ,
            (V : Matrix n n ℝ) i c * (V : Matrix n n ℝ) i c ∂MeasureTheory.orthogonalHaar n) =
          ∫ V : Matrix.orthogonalGroup n ℝ,
            (V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) i j ∂MeasureTheory.orthogonalHaar n :=
        fun c ↦ by
          simpa using integral_perm_right_orthogonalHaar (Equiv.swap j c)
            (fun A : Matrix n n ℝ ↦ A i j * A i j)
      have hcont : ∀ c : n, Continuous fun V : Matrix.orthogonalGroup n ℝ ↦
          (V : Matrix n n ℝ) i c * (V : Matrix n n ℝ) i c :=
        fun c ↦ (continuous_entry_orthogonalGroup i c).mul (continuous_entry_orthogonalGroup i c)
      have hsum : (∑ c : n, ∫ V : Matrix.orthogonalGroup n ℝ,
          (V : Matrix n n ℝ) i c * (V : Matrix n n ℝ) i c ∂MeasureTheory.orthogonalHaar n) = 1 := by
        rw [← MeasureTheory.integral_finsetSum _ fun c _ ↦
          MeasureTheory.integrable_of_continuous_orthogonalHaar (hcont c)]
        have h1 : ∀ V : Matrix.orthogonalGroup n ℝ,
            (∑ c : n, (V : Matrix n n ℝ) i c * (V : Matrix n n ℝ) i c) = (1 : ℝ) := fun V ↦ by
          simpa [sq] using sum_sq_row_of_mem_orthogonalGroup V.2 i
        simp_rw [h1, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
      simp_rw [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      exact eq_inv_of_mul_eq_one_right hsum
    · simp only [hjk, and_false, ↓reduceIte]
      exact integral_eq_zero_of_mul_right_neg (g := reflectOrthogonal j) fun V ↦ by
        simp [Ne.symm hjk]
  · simp only [him, false_and, ↓reduceIte]
    exact integral_eq_zero_of_mul_left_neg (g := reflectOrthogonal i) fun V ↦ by
      simp [Ne.symm him]

end SignFlipAndLowMoments

end Matrix
