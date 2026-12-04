module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Optimization.Conic.ExposedFace
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Euclidean Distance Matrices, Schoenberg Duality, and Chordal Completion

This module develops the conic geometry of Euclidean distance matrices (EDMs) and chordal partial
EDM completion under standard Lean axioms:

1. **Hollow and centered symmetric subspaces**: `Matrix.SymmFrobenius.hollowSymmSubmodule`,
   `Matrix.SymmFrobenius.offDiag`, `Matrix.SymmFrobenius.centeredSubmodule`,
   `Matrix.SymmFrobenius.centeringProjMatrix`, `Matrix.SymmFrobenius.centerVec`,
   `Matrix.SymmFrobenius.centerProj`, and `Matrix.SymmFrobenius.centeredPsdCone`.
2. **Lindenstrauss map, adjoint, and Moore–Penrose pseudoinverse**:
   `Matrix.SymmFrobenius.lindenstrauss`, `Matrix.SymmFrobenius.lindenstraussAdjoint`,
   `Matrix.SymmFrobenius.lindenstraussPinv`, and `Matrix.SymmFrobenius.lindenstraussEquiv`.
3. **Schoenberg characterization and the EDM cone**: `Matrix.IsEuclideanDistMatrix`,
   `Matrix.SymmFrobenius.isEuclideanDistMatrix_iff_hollow_and_pinv_psd`,
   `Matrix.isEuclideanDistMatrix_iff_exists_card`, `ProperCone.edmCone`, and
   `ProperCone.isFaciallyExposed_edmCone`, plus `Fin 3` EDM and non-EDM witnesses.
4. **Chordal EDM completion (Bakonyi–Johnson 1995)**: `SimpleGraph.HasEDMCompletion`,
   `SimpleGraph.IsChordal.hasEDMCompletion_iff_forall_isClique`, and a `cycleGraph 4` non-chordal
   obstruction witness.
-/

public section

open scoped InnerProductSpace Matrix

/-! ### 1. Hollow and centered symmetric subspaces and the centered PSD cone -/

namespace Matrix.SymmFrobenius

/-- The subspace of hollow (zero-diagonal) symmetric matrices in `Matrix.SymmFrobenius n`. -/
def hollowSymmSubmodule (n : Type*) : Submodule ℝ (SymmFrobenius n) where
  carrier := {X | ∀ i, X.toMatrix i i = 0}
  add_mem' hX hY i := by simp [hX i, hY i]
  zero_mem' i := by simp
  smul_mem' c _ hX i := by simp [hX i]

lemma hollowSymmSubmodule_def (n : Type*) :
    (hollowSymmSubmodule n : Set (SymmFrobenius n)) = {X | ∀ i, X.toMatrix i i = 0} := by rfl

lemma mem_hollowSymmSubmodule_iff {n : Type*} {X : SymmFrobenius n} :
    X ∈ hollowSymmSubmodule n ↔ ∀ i, X.toMatrix i i = 0 := by rfl

/-- Orthogonal projection onto `hollowSymmSubmodule n` zeroing the diagonal entries. -/
def offDiag (n : Type*) [DecidableEq n] : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n where
  toFun X := ofIsSymm (Matrix.of fun i j ↦ if i = j then 0 else X.toMatrix i j) <| by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, X.toMatrix_apply_comm j i]
  map_add' X Y := toMatrix_injective <| Matrix.ext fun i j ↦ by
    change (if i = j then (0 : ℝ) else (X + Y).toMatrix i j) =
      (if i = j then 0 else X.toMatrix i j) + (if i = j then 0 else Y.toMatrix i j)
    rw [map_add, Matrix.add_apply]; split_ifs <;> ring
  map_smul' c X := toMatrix_injective <| Matrix.ext fun i j ↦ by
    change (if i = j then (0 : ℝ) else (c • X).toMatrix i j) =
      c * (if i = j then 0 else X.toMatrix i j)
    rw [map_smul, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma offDiag_def (n : Type*) [DecidableEq n] (X : SymmFrobenius n) :
    (offDiag n X).toMatrix = Matrix.of fun i j ↦ if i = j then 0 else X.toMatrix i j := by rfl

@[simp, grind =] lemma toMatrix_offDiag_apply {n : Type*} [DecidableEq n]
    (X : SymmFrobenius n) (i j : n) :
    (offDiag n X).toMatrix i j = if i = j then 0 else X.toMatrix i j := by rfl

theorem offDiag_mem_hollowSymmSubmodule {n : Type*} [DecidableEq n]
    (X : SymmFrobenius n) :
    offDiag n X ∈ hollowSymmSubmodule n := fun i ↦ by simp

theorem offDiag_eq_self_of_mem {n : Type*} [DecidableEq n] {X : SymmFrobenius n}
    (hX : X ∈ hollowSymmSubmodule n) : offDiag n X = X := by
  ext i j; rw [toMatrix_offDiag_apply]; split_ifs with h
  · subst h; exact (hX i).symm
  · rfl

@[simp] theorem offDiag_idem {n : Type*} [DecidableEq n] (X : SymmFrobenius n) :
    offDiag n (offDiag n X) = offDiag n X :=
  offDiag_eq_self_of_mem (offDiag_mem_hollowSymmSubmodule X)

/-- `offDiag n` is self-adjoint with respect to the Frobenius inner product. -/
@[simp] theorem adjoint_offDiag (n : Type*) [Fintype n] [DecidableEq n] :
    LinearMap.adjoint (offDiag n) = offDiag n := by
  apply LinearMap.ext; intro X; refine ext_inner_left ℝ fun Z ↦ ?_
  rw [LinearMap.adjoint_inner_right]; simp only [inner_eq_sum, toMatrix_offDiag_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

/-- The subspace of centered (zero row-sum) symmetric matrices in `Matrix.SymmFrobenius n`. -/
def centeredSubmodule (n : Type*) [Fintype n] : Submodule ℝ (SymmFrobenius n) where
  carrier := {X | ∀ i, ∑ j, X.toMatrix i j = 0}
  add_mem' hX hY i := by simp [Finset.sum_add_distrib, hX i, hY i]
  zero_mem' i := by simp
  smul_mem' c _ hX i := by simp [← Finset.mul_sum, hX i]

lemma centeredSubmodule_def (n : Type*) [Fintype n] :
    (centeredSubmodule n : Set (SymmFrobenius n)) = {X | ∀ i, ∑ j, X.toMatrix i j = 0} := by rfl

lemma mem_centeredSubmodule_iff {n : Type*} [Fintype n] {X : SymmFrobenius n} :
    X ∈ centeredSubmodule n ↔ ∀ i, ∑ j, X.toMatrix i j = 0 := by rfl

theorem mulVec_const_eq_zero_of_mem_centeredSubmodule {n : Type*} [Fintype n]
    {X : SymmFrobenius n} (hX : X ∈ centeredSubmodule n) (c : ℝ) :
    X.toMatrix *ᵥ (fun _ : n ↦ c) = 0 := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, ← Finset.sum_mul, hX i, zero_mul]

/-- The centering projection matrix $J_n = I_n - \frac{1}{|n|} e e^\top$ (zero when `IsEmpty n`). -/
noncomputable def centeringProjMatrix (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℝ :=
  Matrix.of fun i j ↦ (if i = j then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹

lemma centeringProjMatrix_def (n : Type*) [Fintype n] [DecidableEq n] :
    centeringProjMatrix n =
      Matrix.of fun i j ↦ (if i = j then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹ := by rfl

@[simp, grind =] lemma centeringProjMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) :
    centeringProjMatrix n i j = (if i = j then (1 : ℝ) else 0) - (Fintype.card n : ℝ)⁻¹ := by rfl

theorem isSymm_centeringProjMatrix (n : Type*) [Fintype n] [DecidableEq n] :
    (centeringProjMatrix n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, centeringProjMatrix_apply, eq_comm]

theorem sum_centeringProjMatrix {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    ∑ j : n, centeringProjMatrix n i j = 0 := by
  have : Nonempty n := ⟨i⟩
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centeringProjMatrix_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]; ring

theorem centeringProjMatrix_mulVec_const (n : Type*) [Fintype n] [DecidableEq n] (c : ℝ) :
    centeringProjMatrix n *ᵥ (fun _ : n ↦ c) = 0 := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, ← Finset.sum_mul,
    sum_centeringProjMatrix i, zero_mul]

/-- `centeringProjMatrix n` is idempotent: $J_n^2 = J_n$. -/
@[simp] theorem centeringProjMatrix_mul_self (n : Type*) [Fintype n] [DecidableEq n] :
    centeringProjMatrix n * centeringProjMatrix n = centeringProjMatrix n := by
  ext i j; rw [Matrix.mul_apply]
  have hsum : ∑ k : n, centeringProjMatrix n i k * centeringProjMatrix n k j =
      (∑ k : n, centeringProjMatrix n i k * (if k = j then (1 : ℝ) else 0)) -
        (∑ k : n, centeringProjMatrix n i k) * (Fintype.card n : ℝ)⁻¹ := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [centeringProjMatrix_apply k j]; ring
  rw [hsum, sum_centeringProjMatrix i, zero_mul, sub_zero]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Vector centering linear map $v \mapsto J_n v$ on `n → ℝ`. -/
noncomputable def centerVec (n : Type*) [Fintype n] [DecidableEq n] : (n → ℝ) →ₗ[ℝ] (n → ℝ) :=
  Matrix.mulVecLin (centeringProjMatrix n)

lemma centerVec_def (n : Type*) [Fintype n] [DecidableEq n] :
    centerVec n = Matrix.mulVecLin (centeringProjMatrix n) := by rfl

@[simp] lemma centerVec_apply {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) (i : n) :
    centerVec n v i = v i - (Fintype.card n : ℝ)⁻¹ * ∑ j : n, v j := by
  simp only [centerVec, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    centeringProjMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

theorem sum_centerVec {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    ∑ i : n, centerVec n v i = 0 := by
  by_cases hne : Nonempty n
  · have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [centerVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hcard]; ring
  · have : IsEmpty n := not_nonempty_iff.mp hne; simp

@[simp] theorem centerVec_idem {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    centerVec n (centerVec n v) = centerVec n v := by
  simp only [centerVec, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, centeringProjMatrix_mul_self]

/-- Congruence centering projection $X \mapsto J_n X J_n$ on `Matrix.SymmFrobenius n`. -/
noncomputable def centerProj (n : Type*) [Fintype n] [DecidableEq n] :
    SymmFrobenius n →ₗ[ℝ] SymmFrobenius n where
  toFun X :=
    ofIsSymm (centeringProjMatrix n * X.toMatrix * centeringProjMatrix n) <| by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        (isSymm_centeringProjMatrix n).eq, X.isSymm_toMatrix.eq, Matrix.mul_assoc]
  map_add' X Y := toMatrix_injective <| by
    change centeringProjMatrix n * (X + Y).toMatrix * centeringProjMatrix n =
      centeringProjMatrix n * X.toMatrix * centeringProjMatrix n +
        centeringProjMatrix n * Y.toMatrix * centeringProjMatrix n
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := toMatrix_injective <| by
    change centeringProjMatrix n * (c • X).toMatrix * centeringProjMatrix n =
      c • (centeringProjMatrix n * X.toMatrix * centeringProjMatrix n)
    simp

lemma centerProj_def (n : Type*) [Fintype n] [DecidableEq n] (X : SymmFrobenius n) :
    (centerProj n X).toMatrix =
      centeringProjMatrix n * X.toMatrix * centeringProjMatrix n := by rfl

@[simp] lemma toMatrix_centerProj {n : Type*} [Fintype n] [DecidableEq n] (X : SymmFrobenius n) :
    (centerProj n X).toMatrix =
      centeringProjMatrix n * X.toMatrix * centeringProjMatrix n := by rfl

theorem centerProj_mem_centeredSubmodule {n : Type*} [Fintype n] [DecidableEq n]
    (X : SymmFrobenius n) : centerProj n X ∈ centeredSubmodule n := fun i ↦ by
  rw [toMatrix_centerProj]; simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [← Finset.mul_sum, sum_centeringProjMatrix k, mul_zero]

theorem centerProj_eq_self_of_mem {n : Type*} [Fintype n] [DecidableEq n] {X : SymmFrobenius n}
    (hX : X ∈ centeredSubmodule n) : centerProj n X = X := by
  have hJX : centeringProjMatrix n * X.toMatrix = X.toMatrix := by
    ext i j
    simp only [Matrix.mul_apply, centeringProjMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    have hcol : ∑ k : n, X.toMatrix k j = 0 := by simpa only [X.toMatrix_apply_comm _ j] using hX j
    rw [hcol, mul_zero, sub_zero]
  ext i j; rw [toMatrix_centerProj, hJX]
  simp only [Matrix.mul_apply, centeringProjMatrix_apply, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul,
    hX i, zero_mul, sub_zero]

@[simp] theorem centerProj_idem {n : Type*} [Fintype n] [DecidableEq n] (X : SymmFrobenius n) :
    centerProj n (centerProj n X) = centerProj n X :=
  centerProj_eq_self_of_mem (centerProj_mem_centeredSubmodule X)

/-- `centerProj n` is self-adjoint with respect to the Frobenius inner product. -/
@[simp] theorem adjoint_centerProj (n : Type*) [Fintype n] [DecidableEq n] :
    LinearMap.adjoint (centerProj n) = centerProj n := by
  apply LinearMap.ext; intro X; refine ext_inner_left ℝ fun Z ↦ ?_
  rw [LinearMap.adjoint_inner_right]; simp only [inner_eq_trace_mul, toMatrix_centerProj]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (centeringProjMatrix n)]
  simp only [Matrix.mul_assoc]

theorem range_centerProj_eq_centeredSubmodule (n : Type*) [Fintype n] [DecidableEq n] :
    LinearMap.range (centerProj n) = centeredSubmodule n := by
  ext X
  exact ⟨fun ⟨Y, hY⟩ ↦ hY ▸ centerProj_mem_centeredSubmodule Y,
    fun hX ↦ ⟨X, centerProj_eq_self_of_mem hX⟩⟩

theorem centerProj_mem_psdCone {n : Type*} [Fintype n] [DecidableEq n] {X : SymmFrobenius n}
    (hX : X ∈ ProperCone.psdCone n) : centerProj n X ∈ ProperCone.psdCone n := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_centerProj]
  have hJ : (centeringProjMatrix n)ᴴ = centeringProjMatrix n :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_centeringProjMatrix n)
  simpa only [hJ, Matrix.mul_assoc] using hX.conjTranspose_mul_mul_same (centeringProjMatrix n)

/-- The proper cone $\mathbb{S}_+^n \cap \mathbb{S}_c^n$ of centered PSD matrices. -/
noncomputable def centeredPsdCone (n : Type*) [Fintype n] : ProperCone ℝ (SymmFrobenius n) where
  carrier := {X | X ∈ ProperCone.psdCone n ∧ X ∈ centeredSubmodule n}
  add_mem' hX hY := ⟨(ProperCone.psdCone n).add_mem hX.1 hY.1, add_mem hX.2 hY.2⟩
  zero_mem' := ⟨(ProperCone.psdCone n).zero_mem, zero_mem _⟩
  smul_mem' c _ hX := ⟨(ProperCone.psdCone n).smul_mem' c hX.1, Submodule.smul_mem _ (c : ℝ) hX.2⟩
  isClosed' := (ProperCone.psdCone n).isClosed.inter (Submodule.isClosed_of_finiteDimensional _)

lemma centeredPsdCone_def (n : Type*) [Fintype n] :
    (centeredPsdCone n : Set (SymmFrobenius n)) =
      {X | X ∈ ProperCone.psdCone n ∧ X ∈ centeredSubmodule n} := by rfl

@[simp, grind =] lemma mem_centeredPsdCone_iff {n : Type*} [Fintype n] {X : SymmFrobenius n} :
    X ∈ centeredPsdCone n ↔ X ∈ ProperCone.psdCone n ∧ X ∈ centeredSubmodule n := by rfl

/-- `centeredPsdCone n` is the face of `ProperCone.psdCone n` exposed by $e e^\top$. -/
theorem centeredPsdCone_eq_exposeBy (n : Type*) [Fintype n] :
    (centeredPsdCone n : PointedCone ℝ (SymmFrobenius n)) =
      (ProperCone.psdCone n : PointedCone ℝ (SymmFrobenius n)).exposeBy
        (outerSelf (WithLp.toLp 2 fun _ : n ↦ (1 : ℝ))) := by
  let e : EuclideanSpace ℝ n := WithLp.toLp 2 fun _ : n ↦ (1 : ℝ)
  ext X
  change X ∈ centeredPsdCone n ↔
    X ∈ (ProperCone.psdCone n : PointedCone ℝ (SymmFrobenius n)).exposeBy (outerSelf e)
  rw [mem_centeredPsdCone_iff, PointedCone.mem_exposeBy_iff]
  refine and_congr_right fun hX ↦ ?_
  rw [ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX
    (ProperCone.outerSelf_mem_psdCone e), mem_centeredSubmodule_iff]
  refine ⟨fun h ↦ by ext i j; simp [Matrix.mul_apply, toMatrix_outerSelf_apply, e, h i],
    fun h i ↦ ?_⟩
  simpa [Matrix.mul_apply, toMatrix_outerSelf_apply, e] using congrFun (congrFun h i) i

/-- `centeredPsdCone n` is an exposed face of `ProperCone.psdCone n`. -/
theorem isExposedFaceOf_centeredPsdCone (n : Type*) [Fintype n] :
    (centeredPsdCone n : PointedCone ℝ (SymmFrobenius n)).IsExposedFaceOf
      (ProperCone.psdCone n : PointedCone ℝ (SymmFrobenius n)) := by
  let e : EuclideanSpace ℝ n := WithLp.toLp 2 fun _ : n ↦ (1 : ℝ)
  rw [PointedCone.isExposedFaceOf_iff]
  refine ⟨outerSelf e, PointedCone.exposes_iff.mpr ⟨?_, (centeredPsdCone_eq_exposeBy n).symm⟩⟩
  rw [← PointedCone.toPointedCone_properCone_innerDual]
  change outerSelf e ∈ ProperCone.innerDual (ProperCone.psdCone n : Set (SymmFrobenius n))
  rw [ProperCone.innerDual_psdCone]; exact ProperCone.outerSelf_mem_psdCone e

/-- `centeredPsdCone n` is facially exposed. -/
theorem isFaciallyExposed_centeredPsdCone (n : Type*) [Fintype n] :
    (centeredPsdCone n : PointedCone ℝ (SymmFrobenius n)).IsFaciallyExposed := by
  rw [PointedCone.isFaciallyExposed_iff]; intro F hF
  have hface : F.IsFaceOf (ProperCone.psdCone n : PointedCone ℝ (SymmFrobenius n)) :=
    hF.trans (isExposedFaceOf_centeredPsdCone n).isFaceOf
  obtain ⟨V, hV⟩ := PointedCone.isExposedFaceOf_iff.mp
    ((PointedCone.isFaciallyExposed_iff.mp (ProperCone.isFaciallyExposed_psdCone n)) hface)
  obtain ⟨hV_dual, hV_exp⟩ := PointedCone.exposes_iff.mp hV
  have hle : (centeredPsdCone n : PointedCone ℝ (SymmFrobenius n)) ≤
      (ProperCone.psdCone n : PointedCone ℝ (SymmFrobenius n)) := fun _ hX ↦ hX.1
  refine PointedCone.isExposedFaceOf_iff.mpr
    ⟨V, PointedCone.exposes_iff.mpr ⟨PointedCone.innerDual_anti (fun _ hX ↦ hle hX) hV_dual, ?_⟩⟩
  ext X; rw [PointedCone.mem_exposeBy_iff]
  refine ⟨fun ⟨hXc, hXV⟩ ↦ ?_, fun hXF ↦ ?_⟩
  · have h : X ∈ (ProperCone.psdCone n : PointedCone ℝ (SymmFrobenius n)).exposeBy V :=
      PointedCone.mem_exposeBy_iff.mpr ⟨hle hXc, hXV⟩
    rwa [hV_exp] at h
  · have h : X ∈ (ProperCone.psdCone n : PointedCone ℝ (SymmFrobenius n)).exposeBy V := by
      rwa [hV_exp]
    exact ⟨hF.le hXF, (PointedCone.mem_exposeBy_iff.mp h).2⟩

/-! ### 2. Lindenstrauss map, adjoint, and Moore–Penrose pseudoinverse -/

/-- The Lindenstrauss map $\mathcal{K}(X)_{ij} = X_{ii} + X_{jj} - 2 X_{ij}$. -/
def lindenstrauss (n : Type*) : SymmFrobenius n →ₗ[ℝ] SymmFrobenius n where
  toFun X :=
    ofIsSymm (Matrix.of fun i j ↦ X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j) <| by
      ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, X.toMatrix_apply_comm j i]; ring
  map_add' X Y := toMatrix_injective <| Matrix.ext fun i j ↦ by
    change (X + Y).toMatrix i i + (X + Y).toMatrix j j - 2 * (X + Y).toMatrix i j =
      (X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j) +
        (Y.toMatrix i i + Y.toMatrix j j - 2 * Y.toMatrix i j)
    simp only [map_add, Matrix.add_apply]; ring
  map_smul' c X := toMatrix_injective <| Matrix.ext fun i j ↦ by
    change (c • X).toMatrix i i + (c • X).toMatrix j j - 2 * (c • X).toMatrix i j =
      c * (X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j)
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul]; ring

lemma lindenstrauss_def (n : Type*) (X : SymmFrobenius n) :
    (lindenstrauss n X).toMatrix =
      Matrix.of fun i j ↦ X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j := by rfl

@[simp, grind =] lemma toMatrix_lindenstrauss_apply {n : Type*}
    (X : SymmFrobenius n) (i j : n) :
    (lindenstrauss n X).toMatrix i j =
      X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j := by rfl

theorem lindenstrauss_mem_hollowSymmSubmodule {n : Type*} (X : SymmFrobenius n) :
    lindenstrauss n X ∈ hollowSymmSubmodule n := fun i ↦ by rw [toMatrix_lindenstrauss_apply]; ring

/-- On a Gram matrix $X_{ij} = \langle p_i, p_j \rangle$, `lindenstrauss` evaluates to
$\|p_i - p_j\|^2$. -/
theorem lindenstrauss_gram {n E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : n → E) {X : SymmFrobenius n}
    (hX : ∀ i j, X.toMatrix i j = ⟪p i, p j⟫_ℝ) (i j : n) :
    (lindenstrauss n X).toMatrix i j = ‖p i - p j‖ ^ 2 := by
  rw [toMatrix_lindenstrauss_apply, hX i i, hX j j, hX i j, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_sub_sq_real]; ring

/-- The Frobenius adjoint $\mathcal{K}^*(D) = 2(\mathrm{Diag}(De) - D)$ of `lindenstrauss n`. -/
def lindenstraussAdjoint (n : Type*) [Fintype n] [DecidableEq n] :
    SymmFrobenius n →ₗ[ℝ] SymmFrobenius n where
  toFun D :=
    ofIsSymm
      (Matrix.of fun i j ↦ 2 * ((if i = j then ∑ k, D.toMatrix i k else 0) - D.toMatrix i j)) <| by
      ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, D.toMatrix_apply_comm j i]
  map_add' D₁ D₂ := toMatrix_injective <| Matrix.ext fun i j ↦ by
    change 2 * ((if i = j then ∑ k, (D₁ + D₂).toMatrix i k else 0) - (D₁ + D₂).toMatrix i j) =
      2 * ((if i = j then ∑ k, D₁.toMatrix i k else 0) - D₁.toMatrix i j) +
        2 * ((if i = j then ∑ k, D₂.toMatrix i k else 0) - D₂.toMatrix i j)
    simp only [map_add, Matrix.add_apply, Finset.sum_add_distrib]; split_ifs <;> ring
  map_smul' c D := toMatrix_injective <| Matrix.ext fun i j ↦ by
    change 2 * ((if i = j then ∑ k, (c • D).toMatrix i k else 0) - (c • D).toMatrix i j) =
      c * (2 * ((if i = j then ∑ k, D.toMatrix i k else 0) - D.toMatrix i j))
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]; split_ifs <;> ring

lemma lindenstraussAdjoint_def (n : Type*) [Fintype n] [DecidableEq n] (D : SymmFrobenius n) :
    (lindenstraussAdjoint n D).toMatrix =
      Matrix.of fun i j ↦
        2 * ((if i = j then ∑ k, D.toMatrix i k else 0) - D.toMatrix i j) := by rfl

@[simp, grind =] lemma toMatrix_lindenstraussAdjoint_apply {n : Type*} [Fintype n] [DecidableEq n]
    (D : SymmFrobenius n) (i j : n) :
    (lindenstraussAdjoint n D).toMatrix i j =
      2 * ((if i = j then ∑ k, D.toMatrix i k else 0) - D.toMatrix i j) := by rfl

/-- `lindenstraussAdjoint n` is the Frobenius adjoint of `lindenstrauss n`. -/
@[simp] theorem adjoint_lindenstrauss (n : Type*) [Fintype n] [DecidableEq n] :
    LinearMap.adjoint (lindenstrauss n) = lindenstraussAdjoint n := by
  apply LinearMap.ext; intro D; refine ext_inner_left ℝ fun X ↦ ?_
  rw [LinearMap.adjoint_inner_right]
  simp only [inner_eq_sum, toMatrix_lindenstrauss_apply, toMatrix_lindenstraussAdjoint_apply]
  have hL :
      ∑ i : n, ∑ j : n, (X.toMatrix i i + X.toMatrix j j - 2 * X.toMatrix i j) * D.toMatrix i j =
        (∑ i : n, ∑ j : n, X.toMatrix i i * D.toMatrix i j) +
        (∑ i : n, ∑ j : n, X.toMatrix j j * D.toMatrix i j) -
        ∑ i : n, ∑ j : n, 2 * (X.toMatrix i j * D.toMatrix i j) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsym : ∑ i : n, ∑ j : n, X.toMatrix j j * D.toMatrix i j =
      ∑ i : n, ∑ j : n, X.toMatrix i i * D.toMatrix i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [D.toMatrix_apply_comm i j]
  have hR :
      ∑ i : n, ∑ j : n,
        X.toMatrix i j * (2 * ((if i = j then ∑ k : n, D.toMatrix i k else 0) - D.toMatrix i j)) =
      (∑ i : n, ∑ j : n, 2 * (if i = j then X.toMatrix i j * ∑ k : n, D.toMatrix i k else 0)) -
      ∑ i : n, ∑ j : n, 2 * (X.toMatrix i j * D.toMatrix i j) := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hL, hsym, hR]; simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

theorem lindenstraussAdjoint_mem_centeredSubmodule {n : Type*} [Fintype n] [DecidableEq n]
    (D : SymmFrobenius n) : lindenstraussAdjoint n D ∈ centeredSubmodule n := fun i ↦ by
  simp only [toMatrix_lindenstraussAdjoint_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, mul_zero]

/-- The Moore–Penrose pseudoinverse $-\frac{1}{2} J_n \,\mathrm{offDiag}(D)\, J_n$. -/
noncomputable def lindenstraussPinv (n : Type*) [Fintype n] [DecidableEq n] :
    SymmFrobenius n →ₗ[ℝ] SymmFrobenius n :=
  -(1 / 2 : ℝ) • ((centerProj n).comp (offDiag n))

lemma lindenstraussPinv_def (n : Type*) [Fintype n] [DecidableEq n] :
    lindenstraussPinv n = -(1 / 2 : ℝ) • ((centerProj n).comp (offDiag n)) := by rfl

@[simp] lemma lindenstraussPinv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (D : SymmFrobenius n) :
    lindenstraussPinv n D = -(1 / 2 : ℝ) • centerProj n (offDiag n D) := by rfl

theorem lindenstraussPinv_mem_centeredSubmodule {n : Type*} [Fintype n] [DecidableEq n]
    (D : SymmFrobenius n) : lindenstraussPinv n D ∈ centeredSubmodule n :=
  Submodule.smul_mem _ _ (centerProj_mem_centeredSubmodule _)

private lemma toMatrix_centerProj_apply {n : Type*} [Fintype n] [DecidableEq n]
    (X : SymmFrobenius n) (i j : n) :
    (centerProj n X).toMatrix i j =
      X.toMatrix i j - (Fintype.card n : ℝ)⁻¹ * (∑ k, X.toMatrix i k) -
        (Fintype.card n : ℝ)⁻¹ * (∑ k, X.toMatrix j k) +
        (Fintype.card n : ℝ)⁻¹ * (Fintype.card n : ℝ)⁻¹ * ∑ a, ∑ b, X.toMatrix a b := by
  have h1 : ∀ a : n, (centeringProjMatrix n * X.toMatrix) i a =
      X.toMatrix i a - (Fintype.card n : ℝ)⁻¹ * ∑ k, X.toMatrix k a := fun a ↦ by
    simp only [Matrix.mul_apply, centeringProjMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  rw [toMatrix_centerProj, Matrix.mul_apply]
  have h2 : ∑ a : n, (centeringProjMatrix n * X.toMatrix) i a * centeringProjMatrix n a j =
      (centeringProjMatrix n * X.toMatrix) i j -
        (Fintype.card n : ℝ)⁻¹ * ∑ a : n, (centeringProjMatrix n * X.toMatrix) i a := by
    simp only [centeringProjMatrix_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]; ring
  have hsum : ∑ a : n, (centeringProjMatrix n * X.toMatrix) i a =
      (∑ a : n, X.toMatrix i a) - (Fintype.card n : ℝ)⁻¹ * ∑ k : n, ∑ a : n, X.toMatrix k a := by
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hsym : ∑ k : n, X.toMatrix k j = ∑ k : n, X.toMatrix j k :=
    Finset.sum_congr rfl fun k _ ↦ X.toMatrix_apply_comm k j
  rw [h2, h1 j, hsum, hsym]; ring

/-- Right inverse identity: $\mathcal{K}(\mathcal{K}^+(D)) = D$ for every hollow matrix $D$. -/
theorem lindenstrauss_lindenstraussPinv_of_mem_hollow {n : Type*} [Fintype n] [DecidableEq n]
    {D : SymmFrobenius n} (hD : D ∈ hollowSymmSubmodule n) :
    lindenstrauss n (lindenstraussPinv n D) = D := by
  ext i j
  rw [toMatrix_lindenstrauss_apply, lindenstraussPinv_apply, offDiag_eq_self_of_mem hD]
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul, toMatrix_centerProj_apply, hD i, hD j]; ring

/-- General composition identity: $\mathcal{K}^+(\mathcal{K}(X)) = J_n X J_n$. -/
theorem lindenstraussPinv_lindenstrauss {n : Type*} [Fintype n] [DecidableEq n]
    (X : SymmFrobenius n) : lindenstraussPinv n (lindenstrauss n X) = centerProj n X := by
  rw [lindenstraussPinv_apply, offDiag_eq_self_of_mem (lindenstrauss_mem_hollowSymmSubmodule X)]
  have hmat :
      centeringProjMatrix n * (lindenstrauss n X).toMatrix * centeringProjMatrix n =
        (-2 : ℝ) • (centeringProjMatrix n * X.toMatrix * centeringProjMatrix n) := by
    ext a b
    simp only [Matrix.mul_apply, toMatrix_lindenstrauss_apply, Matrix.smul_apply, smul_eq_mul]
    have hrow : ∀ x : n,
        ∑ k : n, centeringProjMatrix n a k *
          (X.toMatrix k k + X.toMatrix x x - 2 * X.toMatrix k x) =
        (∑ k : n, centeringProjMatrix n a k * X.toMatrix k k) -
          2 * ∑ k : n, centeringProjMatrix n a k * X.toMatrix k x := fun x ↦ by
      have hs :
          ∑ k : n, centeringProjMatrix n a k *
            (X.toMatrix k k + X.toMatrix x x - 2 * X.toMatrix k x) =
          (∑ k : n, centeringProjMatrix n a k * X.toMatrix k k) +
          (∑ k : n, centeringProjMatrix n a k) * X.toMatrix x x -
          2 * ∑ k : n, centeringProjMatrix n a k * X.toMatrix k x := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs, sum_centeringProjMatrix a, zero_mul, add_zero]
    simp_rw [hrow]
    have hsplit :
        ∑ x : n, ((∑ k : n, centeringProjMatrix n a k * X.toMatrix k k) -
            2 * ∑ k : n, centeringProjMatrix n a k * X.toMatrix k x) *
            centeringProjMatrix n x b =
        (∑ k : n, centeringProjMatrix n a k * X.toMatrix k k) *
          (∑ x : n, centeringProjMatrix n x b) -
        2 * ∑ x : n, (∑ k : n, centeringProjMatrix n a k * X.toMatrix k x) *
          centeringProjMatrix n x b := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hcol : ∑ x : n, centeringProjMatrix n x b = 0 := by
      simpa only [← (isSymm_centeringProjMatrix n).apply] using sum_centeringProjMatrix b
    rw [hsplit, hcol, mul_zero, zero_sub]; ring
  ext i j
  rw [map_smul, toMatrix_centerProj, hmat, toMatrix_centerProj]
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- Left inverse identity: $\mathcal{K}^+(\mathcal{K}(X)) = X$ for every centered matrix $X$. -/
theorem lindenstraussPinv_lindenstrauss_of_mem_centered {n : Type*} [Fintype n] [DecidableEq n]
    {X : SymmFrobenius n} (hX : X ∈ centeredSubmodule n) :
    lindenstraussPinv n (lindenstrauss n X) = X := by
  rw [lindenstraussPinv_lindenstrauss, centerProj_eq_self_of_mem hX]

/-- Linear equivalence between centered symmetric matrices and hollow symmetric matrices. -/
noncomputable def lindenstraussEquiv (n : Type*) [Fintype n] [DecidableEq n] :
    centeredSubmodule n ≃ₗ[ℝ] hollowSymmSubmodule n where
  toFun X := ⟨lindenstrauss n X.1, lindenstrauss_mem_hollowSymmSubmodule X.1⟩
  map_add' X Y := by ext i j; simp
  map_smul' c X := by ext i j; simp
  invFun D := ⟨lindenstraussPinv n D.1, lindenstraussPinv_mem_centeredSubmodule D.1⟩
  left_inv X := Subtype.ext (lindenstraussPinv_lindenstrauss_of_mem_centered X.2)
  right_inv D := Subtype.ext (lindenstrauss_lindenstraussPinv_of_mem_hollow D.2)

@[simp] lemma lindenstraussEquiv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (X : centeredSubmodule n) :
    (lindenstraussEquiv n X : SymmFrobenius n) = lindenstrauss n X.1 := by rfl

@[simp] lemma lindenstraussEquiv_symm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (D : hollowSymmSubmodule n) :
    ((lindenstraussEquiv n).symm D : SymmFrobenius n) = lindenstraussPinv n D.1 := by rfl

end Matrix.SymmFrobenius

/-! ### 3. Euclidean distance matrices, Schoenberg's theorem, and `ProperCone.edmCone` -/

namespace Matrix

/-- A real matrix $D$ is a *Euclidean distance matrix* (EDM) if there exist a dimension $d \in
\mathbb{N}$ and points $p : n \to \mathbb{R}^d$ with $D_{ij} = \|p_i - p_j\|^2$. -/
def IsEuclideanDistMatrix {n : Type*} (D : Matrix n n ℝ) : Prop :=
  ∃ (d : ℕ) (p : n → EuclideanSpace ℝ (Fin d)), ∀ i j, D i j = ‖p i - p j‖ ^ 2

lemma isEuclideanDistMatrix_def {n : Type*} (D : Matrix n n ℝ) :
    D.IsEuclideanDistMatrix =
      ∃ (d : ℕ) (p : n → EuclideanSpace ℝ (Fin d)), ∀ i j, D i j = ‖p i - p j‖ ^ 2 := by rfl

lemma isEuclideanDistMatrix_iff {n : Type*} {D : Matrix n n ℝ} :
    D.IsEuclideanDistMatrix ↔
      ∃ (d : ℕ) (p : n → EuclideanSpace ℝ (Fin d)), ∀ i j, D i j = ‖p i - p j‖ ^ 2 := by rfl

namespace IsEuclideanDistMatrix

theorem isSymm {n : Type*} {D : Matrix n n ℝ} (hD : D.IsEuclideanDistMatrix) : D.IsSymm := by
  obtain ⟨_, p, hp⟩ := hD; ext i j; rw [Matrix.transpose_apply, hp j i, hp i j, norm_sub_rev]

theorem diag_eq_zero {n : Type*} {D : Matrix n n ℝ} (hD : D.IsEuclideanDistMatrix) (i : n) :
    D i i = 0 := by obtain ⟨_, p, hp⟩ := hD; simp [hp i i]

theorem nonneg {n : Type*} {D : Matrix n n ℝ} (hD : D.IsEuclideanDistMatrix) (i j : n) :
    0 ≤ D i j := by obtain ⟨_, p, hp⟩ := hD; rw [hp i j]; exact sq_nonneg _

theorem submatrix {m n : Type*} {D : Matrix n n ℝ} (hD : D.IsEuclideanDistMatrix) (f : m → n) :
    (D.submatrix f f).IsEuclideanDistMatrix := by
  obtain ⟨d, p, hp⟩ := hD; exact ⟨d, p ∘ f, fun i j ↦ hp (f i) (f j)⟩

theorem sqrt_triangle {n : Type*} {D : Matrix n n ℝ} (hD : D.IsEuclideanDistMatrix) (i j k : n) :
    Real.sqrt (D i k) ≤ Real.sqrt (D i j) + Real.sqrt (D j k) := by
  obtain ⟨_, p, hp⟩ := hD
  rw [hp i k, hp i j, hp j k, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact norm_sub_le_norm_sub_add_norm_sub (p i) (p j) (p k)

end IsEuclideanDistMatrix

private lemma exists_gram_euclideanSpace_card {n : Type*} [Fintype n] {G : Matrix n n ℝ}
    (hG : G.PosSemidef) :
    ∃ p : n → EuclideanSpace ℝ (Fin (Fintype.card n)), ∀ i j, G i j = ⟪p i, p j⟫_ℝ := by
  classical
  open scoped MatrixOrder in
  let R : Matrix n n ℝ := CFC.sqrt G
  have hR_symm : R.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg G)).isHermitian
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  refine ⟨fun i ↦ WithLp.toLp 2 fun k ↦ R i (e.symm k), fun i j ↦ ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, ← hRR, Matrix.mul_apply]
  simp only [dotProduct, star_trivial]
  rw [e.symm.sum_comp (fun k ↦ R j k * R i k)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hR_symm.apply k j, mul_comm]

end Matrix

namespace Matrix.SymmFrobenius

/-- **Schoenberg's theorem (1935)**: a symmetric matrix $D$ is an EDM iff $D$ is hollow and
$\mathcal{K}^+(D) = -\frac{1}{2} J_n D J_n \succeq 0$. -/
theorem isEuclideanDistMatrix_iff_hollow_and_pinv_psd {n : Type*} [Fintype n] [DecidableEq n]
    {D : SymmFrobenius n} :
    D.toMatrix.IsEuclideanDistMatrix ↔
      D ∈ hollowSymmSubmodule n ∧ lindenstraussPinv n D ∈ ProperCone.psdCone n := by
  constructor
  · intro hD
    refine ⟨fun i ↦ hD.diag_eq_zero i, ?_⟩
    obtain ⟨d, p, hp⟩ := hD
    let G : SymmFrobenius n :=
      ofIsSymm (Matrix.gram ℝ p) <| by ext i j; simp [Matrix.gram_apply, real_inner_comm]
    have hG_psd : G ∈ ProperCone.psdCone n := by
      rw [ProperCone.mem_psdCone_iff]; exact Matrix.posSemidef_gram ℝ p
    have hKG : lindenstrauss n G = D := by
      ext i j; rw [lindenstrauss_gram p (fun a b ↦ rfl), hp i j]
    rw [← hKG, lindenstraussPinv_lindenstrauss]; exact centerProj_mem_psdCone hG_psd
  · rintro ⟨hhol, hpsd⟩
    obtain ⟨p, hp⟩ := Matrix.exists_gram_euclideanSpace_card hpsd
    refine ⟨Fintype.card n, p, fun i j ↦ ?_⟩
    rw [← lindenstrauss_lindenstraussPinv_of_mem_hollow hhol, lindenstrauss_gram p hp]

/-- A symmetric matrix $D$ is an EDM iff it lies in the image of `centeredPsdCone n` under
`lindenstrauss n`. -/
theorem isEuclideanDistMatrix_iff_mem_map_centeredPsdCone {n : Type*} [Fintype n]
    {D : SymmFrobenius n} :
    D.toMatrix.IsEuclideanDistMatrix ↔
      D ∈ (centeredPsdCone n : PointedCone ℝ (SymmFrobenius n)).map (lindenstrauss n) := by
  classical
  rw [isEuclideanDistMatrix_iff_hollow_and_pinv_psd, PointedCone.mem_map]
  refine ⟨fun ⟨hhol, hpsd⟩ ↦
      ⟨lindenstraussPinv n D, ⟨hpsd, lindenstraussPinv_mem_centeredSubmodule D⟩,
        lindenstrauss_lindenstraussPinv_of_mem_hollow hhol⟩,
    fun ⟨X, ⟨hXpsd, hXcen⟩, hEq⟩ ↦ hEq ▸ ⟨lindenstrauss_mem_hollowSymmSubmodule X,
      by rwa [lindenstraussPinv_lindenstrauss_of_mem_centered hXcen]⟩⟩

end Matrix.SymmFrobenius

namespace Matrix

/-- **Realization dimension bound**: every EDM on a finite index set `n` admits a realization in
$\mathbb{R}^{|n|}$. -/
theorem isEuclideanDistMatrix_iff_exists_card {n : Type*} [Fintype n] {D : Matrix n n ℝ} :
    D.IsEuclideanDistMatrix ↔
      ∃ p : n → EuclideanSpace ℝ (Fin (Fintype.card n)), ∀ i j, D i j = ‖p i - p j‖ ^ 2 := by
  classical
  refine ⟨fun hD ↦ ?_, fun ⟨p, hp⟩ ↦ ⟨Fintype.card n, p, hp⟩⟩
  let Ds : SymmFrobenius n := SymmFrobenius.ofIsSymm D hD.isSymm
  have hDs : Ds.toMatrix.IsEuclideanDistMatrix := hD
  obtain ⟨hhol, hpsd⟩ := SymmFrobenius.isEuclideanDistMatrix_iff_hollow_and_pinv_psd.mp hDs
  obtain ⟨p, hp⟩ := exists_gram_euclideanSpace_card hpsd
  refine ⟨p, fun i j ↦ ?_⟩
  have hK := SymmFrobenius.lindenstrauss_lindenstraussPinv_of_mem_hollow hhol
  have hentry := congrFun (congrFun (congrArg SymmFrobenius.toMatrix hK) i) j
  rw [SymmFrobenius.lindenstrauss_gram p hp] at hentry; exact hentry.symm

end Matrix

namespace ProperCone

/-- The proper convex cone $\mathcal{E}^n$ of $n \times n$ Euclidean distance matrices in
`Matrix.SymmFrobenius n`. -/
noncomputable def edmCone (n : Type*) [Fintype n] [DecidableEq n] :
    ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {D | D ∈ Matrix.SymmFrobenius.hollowSymmSubmodule n ∧
    Matrix.SymmFrobenius.lindenstraussPinv n D ∈ psdCone n}
  add_mem' h₁ h₂ := ⟨add_mem h₁.1 h₂.1, by rw [map_add]; exact (psdCone n).add_mem h₁.2 h₂.2⟩
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact (psdCone n).zero_mem⟩
  smul_mem' c _ hD :=
    ⟨Submodule.smul_mem _ (c : ℝ) hD.1, by
      change Matrix.SymmFrobenius.lindenstraussPinv n ((c : ℝ) • _) ∈ psdCone n
      rw [map_smul]; exact (psdCone n).smul_mem' c hD.2⟩
  isClosed' :=
    (Submodule.isClosed_of_finiteDimensional _).inter
      ((psdCone n).isClosed.preimage (LinearMap.continuous_of_finiteDimensional _))

lemma edmCone_def (n : Type*) [Fintype n] [DecidableEq n] :
    (edmCone n : Set (Matrix.SymmFrobenius n)) =
      {D | D ∈ Matrix.SymmFrobenius.hollowSymmSubmodule n ∧
        Matrix.SymmFrobenius.lindenstraussPinv n D ∈ psdCone n} := by rfl

@[simp, grind =] lemma mem_edmCone_iff {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix.SymmFrobenius n} : D ∈ edmCone n ↔ D.toMatrix.IsEuclideanDistMatrix :=
  Matrix.SymmFrobenius.isEuclideanDistMatrix_iff_hollow_and_pinv_psd.symm

theorem edmCone_eq_map_centeredPsdCone (n : Type*) [Fintype n] [DecidableEq n] :
    (edmCone n : PointedCone ℝ (Matrix.SymmFrobenius n)) =
      (Matrix.SymmFrobenius.centeredPsdCone n : PointedCone ℝ (Matrix.SymmFrobenius n)).map
        (Matrix.SymmFrobenius.lindenstrauss n) := by
  ext D; change D ∈ edmCone n ↔ _
  rw [mem_edmCone_iff, Matrix.SymmFrobenius.isEuclideanDistMatrix_iff_mem_map_centeredPsdCone]

/-- The Euclidean distance matrix cone `ProperCone.edmCone n` is facially exposed. -/
theorem isFaciallyExposed_edmCone (n : Type*) [Fintype n] [DecidableEq n] :
    (edmCone n : PointedCone ℝ (Matrix.SymmFrobenius n)).IsFaciallyExposed := by
  rw [PointedCone.isFaciallyExposed_iff]; intro F hF
  let K := Matrix.SymmFrobenius.lindenstrauss n
  let Kp := Matrix.SymmFrobenius.lindenstraussPinv n
  let G : PointedCone ℝ (Matrix.SymmFrobenius n) := F.map Kp
  have hF_edm : ∀ {D}, D ∈ F → D ∈ edmCone n := fun hD ↦ hF.le hD
  have hG_le : G ≤ (Matrix.SymmFrobenius.centeredPsdCone n : PointedCone ℝ _) := by
    rintro _ ⟨D, hDF, rfl⟩
    exact ⟨(hF_edm hDF).2, Matrix.SymmFrobenius.lindenstraussPinv_mem_centeredSubmodule D⟩
  have hG_face : G.IsFaceOf (Matrix.SymmFrobenius.centeredPsdCone n : PointedCone ℝ _) := by
    refine PointedCone.IsFaceOf.of_mem_of_add_mem_left hG_le fun {X Y} hX hY ⟨D, hDF, hKpD⟩ ↦ ?_
    change Kp D = X + Y at hKpD
    have hKX : K X ∈ edmCone n := mem_edmCone_iff.mpr
      (Matrix.SymmFrobenius.isEuclideanDistMatrix_iff_mem_map_centeredPsdCone.mpr ⟨X, hX, rfl⟩)
    have hKY : K Y ∈ edmCone n := mem_edmCone_iff.mpr
      (Matrix.SymmFrobenius.isEuclideanDistMatrix_iff_mem_map_centeredPsdCone.mpr ⟨Y, hY, rfl⟩)
    have hsum : K X + K Y ∈ F := by
      rw [← map_add, ← hKpD]
      have hinv :=
        Matrix.SymmFrobenius.lindenstrauss_lindenstraussPinv_of_mem_hollow (hF_edm hDF).1
      change K (Kp D) ∈ F; rw [show K (Kp D) = D from hinv]; exact hDF
    exact ⟨K X, hF.mem_of_add_mem_left hKX hKY hsum,
      Matrix.SymmFrobenius.lindenstraussPinv_lindenstrauss_of_mem_centered hX.2⟩
  obtain ⟨W, hW⟩ := PointedCone.isExposedFaceOf_iff.mp
    ((PointedCone.isFaciallyExposed_iff.mp
      (Matrix.SymmFrobenius.isFaciallyExposed_centeredPsdCone n)) hG_face)
  obtain ⟨hW_dual, hW_exp⟩ := PointedCone.exposes_iff.mp hW
  let V : Matrix.SymmFrobenius n := LinearMap.adjoint Kp W
  refine PointedCone.isExposedFaceOf_iff.mpr ⟨V, PointedCone.exposes_iff.mpr ⟨?_, ?_⟩⟩
  · refine PointedCone.mem_innerDual_iff.mpr fun D hD ↦ ?_
    change 0 ≤ ⟪D, LinearMap.adjoint Kp W⟫_ℝ; rw [LinearMap.adjoint_inner_right]
    exact PointedCone.mem_innerDual_iff.mp hW_dual
      ⟨hD.2, Matrix.SymmFrobenius.lindenstraussPinv_mem_centeredSubmodule D⟩
  · ext D; rw [PointedCone.mem_exposeBy_iff]
    constructor
    · rintro ⟨hD_edm, hDV⟩
      have hKpD_exp :
          Kp D ∈ (Matrix.SymmFrobenius.centeredPsdCone n : PointedCone ℝ _).exposeBy W :=
        PointedCone.mem_exposeBy_iff.mpr
          ⟨⟨hD_edm.2, Matrix.SymmFrobenius.lindenstraussPinv_mem_centeredSubmodule D⟩,
            by rwa [← LinearMap.adjoint_inner_right]⟩
      rw [hW_exp] at hKpD_exp
      obtain ⟨D', hD'F, hEq⟩ := hKpD_exp; change Kp D' = Kp D at hEq
      have hD_eq : D' = D := by
        have := congrArg K hEq
        rwa [Matrix.SymmFrobenius.lindenstrauss_lindenstraussPinv_of_mem_hollow (hF_edm hD'F).1,
          Matrix.SymmFrobenius.lindenstrauss_lindenstraussPinv_of_mem_hollow hD_edm.1] at this
      rwa [← hD_eq]
    · intro hDF
      refine ⟨hF_edm hDF, ?_⟩
      change ⟪D, LinearMap.adjoint Kp W⟫_ℝ = 0; rw [LinearMap.adjoint_inner_right]
      have hKpD_G : Kp D ∈ G := ⟨D, hDF, rfl⟩
      rw [← hW_exp] at hKpD_G; exact (PointedCone.mem_exposeBy_iff.mp hKpD_G).2

theorem isSalient_edmCone (n : Type*) [Fintype n] [DecidableEq n] : (edmCone n).IsSalient := by
  rw [isSalient_iff]; intro D hD hneg; ext i j
  have h1 : 0 ≤ D.toMatrix i j := (mem_edmCone_iff.mp hD).nonneg i j
  have h2 : 0 ≤ (-D).toMatrix i j := (mem_edmCone_iff.mp hneg).nonneg i j
  rw [map_neg, Matrix.neg_apply, Left.nonneg_neg_iff] at h2
  rw [map_zero, Matrix.zero_apply]; exact le_antisymm h2 h1

theorem not_isSolid_edmCone (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    ¬ (edmCone n).IsSolid := by
  intro hsolid
  have hle : Submodule.span ℝ (edmCone n : Set (Matrix.SymmFrobenius n)) ≤
      Matrix.SymmFrobenius.hollowSymmSubmodule n := Submodule.span_le.mpr fun _ hD ↦ hD.1
  rw [hsolid.span_eq_top] at hle
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hzero : (Matrix.SymmFrobenius.symmSingle i₀ i₀).toMatrix i₀ i₀ = 0 :=
    hle Submodule.mem_top i₀
  rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left] at hzero; exact one_ne_zero hzero

/-- Concrete nonzero `Fin 3` EDM witness (right triangle with squared edge lengths `1, 1, 2`). -/
theorem exists_nonzero_mem_edmCone_fin_three :
    ∃ D : Matrix.SymmFrobenius (Fin 3), D ∈ edmCone (Fin 3) ∧ D ≠ 0 := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ match i with
    | 0 => WithLp.toLp 2 ![0, 0] | 1 => WithLp.toLp 2 ![1, 0] | 2 => WithLp.toLp 2 ![0, 1]
  let D : Matrix.SymmFrobenius (Fin 3) :=
    Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2) <| by
      ext i j; simp [norm_sub_rev]
  refine ⟨D, mem_edmCone_iff.mpr ⟨2, p, fun i j ↦ rfl⟩, fun h0 ↦ ?_⟩
  have h01 := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h0) 0) 1
  rw [map_zero, Matrix.zero_apply] at h01
  have hne : p 0 ≠ p 1 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; norm_num [p] at this
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h01)))

/-- Concrete `Fin 3` hollow symmetric nonnegative matrix not in `ProperCone.edmCone (Fin 3)`. -/
theorem exists_hollow_nonneg_not_mem_edmCone_fin_three :
    ∃ D : Matrix.SymmFrobenius (Fin 3),
      D ∈ Matrix.SymmFrobenius.hollowSymmSubmodule (Fin 3) ∧
      (∀ i j, 0 ≤ D.toMatrix i j) ∧ D ∉ edmCone (Fin 3) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 9; 1, 0, 1; 9, 1, 0]
  have hMsym : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  let D : Matrix.SymmFrobenius (Fin 3) := Matrix.SymmFrobenius.ofIsSymm M hMsym
  have hDmat : D.toMatrix = M := Matrix.SymmFrobenius.toMatrix_ofIsSymm M hMsym
  refine ⟨D, fun i ↦ by rw [hDmat]; fin_cases i <;> simp [M],
    fun i j ↦ by rw [hDmat]; fin_cases i <;> fin_cases j <;> norm_num [M], fun hD ↦ ?_⟩
  have htri := (mem_edmCone_iff.mp hD).sqrt_triangle 0 1 2
  rw [hDmat] at htri
  have h02 : M 0 2 = 9 := by norm_num [M]
  have h01 : M 0 1 = 1 := by norm_num [M]
  have h12 : M 1 2 = 1 := by norm_num [M]
  rw [h02, h01, h12, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    Real.sqrt_one] at htri
  linarith

end ProperCone

/-! ### 4. Partial EDMs and the Bakonyi–Johnson (1995) chordal completion theorem -/

namespace SimpleGraph

/-- A partial distance matrix `A` on `G` admits an *EDM completion* if there exists
$D \in \mathcal{E}^V$ agreeing with `A` on every edge of `G`. -/
def HasEDMCompletion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop :=
  ∃ D ∈ ProperCone.edmCone V, ∀ ⦃i j : V⦄, G.Adj i j → D.toMatrix i j = A i j

lemma hasEDMCompletion_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Matrix V V ℝ) :
    G.HasEDMCompletion A =
      ∃ D ∈ ProperCone.edmCone V, ∀ ⦃i j : V⦄, G.Adj i j → D.toMatrix i j = A i j := by rfl

lemma hasEDMCompletion_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} :
    G.HasEDMCompletion A ↔
      ∃ D ∈ ProperCone.edmCone V, ∀ ⦃i j : V⦄, G.Adj i j → D.toMatrix i j = A i j := by rfl

private lemma exists_embed_le {α : Type*} {d k : ℕ} (hkd : k ≤ d)
    (q : α → EuclideanSpace ℝ (Fin k)) :
    ∃ q' : α → EuclideanSpace ℝ (Fin d), ∀ i j, ‖q' i - q' j‖ ^ 2 = ‖q i - q j‖ ^ 2 := by
  let f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) := fun x ↦
    WithLp.toLp 2 fun m ↦ if h : m.val < k then x.ofLp ⟨m.val, h⟩ else 0
  refine ⟨fun i ↦ f (q i), fun i j ↦ ?_⟩
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hsub : ∀ m : Fin d, (f (q i) - f (q j)).ofLp m =
      if h : m.val < k then (q i - q j).ofLp ⟨m.val, h⟩ else 0 := fun m ↦ by
    simp only [f, PiLp.sub_apply]; split_ifs <;> simp
  simp_rw [hsub]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin d ↦ m.val < k)]
  have hzero : ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ ¬ m.val < k),
      (if h : m.val < k then (q i - q j).ofLp ⟨m.val, h⟩ else 0) ^ 2 = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm; simp [hm]
  rw [hzero, add_zero]; symm
  refine Finset.sum_bij (fun (m : Fin k) _ ↦ Fin.castLE hkd m)
    (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hkd h)
    (fun m hm ↦ ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩)
    (fun m _ ↦ by simp [Fin.castLE])

private lemma glue_realization {V : Type*} [DecidableEq V] {d : ℕ}
    {A : Matrix V V ℝ} {U C : Finset V}
    (p : V → EuclideanSpace ℝ (Fin d)) (q : C → EuclideanSpace ℝ (Fin d))
    (hp_inter : ∀ x ∈ U ∩ C, ∀ y ∈ U ∩ C, ‖p x - p y‖ ^ 2 = A x y)
    (hq : ∀ x y : C, ‖q x - q y‖ ^ 2 = A x.1 y.1) :
    ∃ p' : V → EuclideanSpace ℝ (Fin d),
      (∀ v ∈ U, p' v = p v) ∧ (∀ x ∈ C, ∀ y ∈ C, ‖p' x - p' y‖ ^ 2 = A x y) := by
  by_cases hne : (U ∩ C).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have hs₀C : s₀ ∈ C := (Finset.mem_inter.mp hs₀).2
    let v : {x // x ∈ U ∩ C} → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ q ⟨s.1, (Finset.mem_inter.mp s.2).2⟩ - q ⟨s₀, hs₀C⟩
    let w : {x // x ∈ U ∩ C} → EuclideanSpace ℝ (Fin d) := fun s ↦ p s.1 - p s₀
    have hinner : ∀ s t : {x // x ∈ U ∩ C}, ⟪v s, v t⟫_ℝ = ⟪w s, w t⟫_ℝ := fun s t ↦ by
      have hvs : ‖v s‖ ^ 2 = ‖w s‖ ^ 2 := by
        simp only [v, w, hq ⟨s.1, (Finset.mem_inter.mp s.2).2⟩ ⟨s₀, hs₀C⟩, hp_inter s.1 s.2 s₀ hs₀]
      have hvt : ‖v t‖ ^ 2 = ‖w t‖ ^ 2 := by
        simp only [v, w, hq ⟨t.1, (Finset.mem_inter.mp t.2).2⟩ ⟨s₀, hs₀C⟩, hp_inter t.1 t.2 s₀ hs₀]
      have hsub : ‖v s - v t‖ ^ 2 = ‖w s - w t‖ ^ 2 := by
        have hvsub : v s - v t =
            q ⟨s.1, (Finset.mem_inter.mp s.2).2⟩ - q ⟨t.1, (Finset.mem_inter.mp t.2).2⟩ := by
          simp [v]
        have hwsub : w s - w t = p s.1 - p t.1 := by simp [w]
        rw [hvsub, hwsub, hq ⟨s.1, _⟩ ⟨t.1, _⟩, hp_inter s.1 s.2 t.1 t.2]
      have := norm_sub_sq_real (v s) (v t); have := norm_sub_sq_real (w s) (w t); linarith
    obtain ⟨φ, hφ⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq hinner
    let q' : C → EuclideanSpace ℝ (Fin d) := fun c ↦ φ (q c - q ⟨s₀, hs₀C⟩) + p s₀
    refine ⟨fun x ↦ if hx : x ∈ C then q' ⟨x, hx⟩ else p x, fun x hxU ↦ ?_, fun x hx y hy ↦ ?_⟩
    · by_cases hxC : x ∈ C
      · simp only [hxC, ↓reduceDIte, q']
        have hstep := hφ ⟨x, Finset.mem_inter.mpr ⟨hxU, hxC⟩⟩
        simp only [v, w] at hstep; rw [hstep, sub_add_cancel]
      · simp [hxC]
    · simp only [hx, hy, ↓reduceDIte, q', add_sub_add_right_eq_sub, ← map_sub,
        sub_sub_sub_cancel_right, LinearIsometryEquiv.norm_map]
      exact hq ⟨x, hx⟩ ⟨y, hy⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun x ↦ if hx : x ∈ C then q ⟨x, hx⟩ else p x, fun x hxU ↦ ?_, fun x hx y hy ↦ ?_⟩
    · have hxC : x ∉ C := fun hxC ↦ by
        have : x ∈ U ∩ C := Finset.mem_inter.mpr ⟨hxU, hxC⟩
        rw [hne] at this; exact Finset.notMem_empty x this
      simp [hxC]
    · simp only [hx, hy, ↓reduceDIte]; exact hq ⟨x, hx⟩ ⟨y, hy⟩

private lemma treeParent_mem_uniquePath_of_not_isAncestor {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {r c B : I} (hc : c ≠ r) (hnot : ¬ hT.IsAncestor r c B) :
    hT.treeParent r c ∈ (hT.uniquePath B c).support := by
  classical
  let b := hT.treeParent r c
  have hcb_not : c ∉ (hT.uniquePath r b).support := fun hmem ↦
    (hT.isChild_treeParent hc).ne (hT.isAncestor_antisymm (hT.treeParent_isAncestor hc) hmem)
  let w : T.Walk b B := (hT.uniquePath r b).reverse.append (hT.uniquePath r B)
  let q : T.Walk b B := w.toPath.1
  have hc_not_q : c ∉ q.support := fun hmem ↦ by
    have hmem_w : c ∈ w.support := Walk.support_toPath_subset_support w hmem
    rw [Walk.support_append, List.mem_append] at hmem_w
    rcases hmem_w with h1 | h2
    · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hcb_not h1
    · exact hnot (List.mem_of_mem_tail h2)
  have hc_not_qrev : c ∉ q.reverse.support := by rwa [Walk.support_reverse, List.mem_reverse]
  let p : T.Walk B c := q.reverse.concat (hT.adj_treeParent hc)
  have hp_path : p.IsPath := w.toPath.2.reverse.concat hc_not_qrev (hT.adj_treeParent hc)
  have := hT.isAcyclic.subsingleton_path B c
  have hp_eq : hT.uniquePath B c = p :=
    congrArg Subtype.val
      (Subsingleton.elim (⟨hT.uniquePath B c, hT.uniquePath_isPath B c⟩ : T.Path B c)
        ⟨p, hp_path⟩)
  rw [hp_eq]; simp only [p, Walk.support_concat, List.mem_append]
  exact Or.inl (Walk.end_mem_support q.reverse)

/-- **Bakonyi–Johnson (1995) chordal EDM completion theorem**: a partial hollow matrix specified on
a chordal graph `G` admits an EDM completion iff every clique principal submatrix is an EDM
(symmetry on edges is implied automatically by both sides). -/
theorem IsChordal.hasEDMCompletion_iff_forall_isClique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsChordal) {A : Matrix V V ℝ} (hAdiag : ∀ i, A i i = 0) :
    G.HasEDMCompletion A ↔
      ∀ C : Finset V, G.IsClique (C : Set V) →
        (A.submatrix ((↑) : C → V) ((↑) : C → V)).IsEuclideanDistMatrix := by
  constructor
  · rintro ⟨D, hD, hDA⟩ C hC
    have hsub : A.submatrix ((↑) : C → V) ((↑) : C → V) =
        D.toMatrix.submatrix ((↑) : C → V) ((↑) : C → V) := by
      ext i j; simp only [Matrix.submatrix_apply]
      by_cases hij : i = j
      · subst hij; rw [hAdiag i.1, (ProperCone.mem_edmCone_iff.mp hD).diag_eq_zero i.1]
      · exact (hDA (hC i.2 j.2 fun h ↦ hij (Subtype.ext h))).symm
    rw [hsub]; exact (ProperCone.mem_edmCone_iff.mp hD).submatrix _
  · intro hcliques
    by_cases hVne : Nonempty V
    · obtain ⟨v₀⟩ := hVne
      obtain ⟨T, hJT⟩ := hG.exists_isJunctionTree_on_maximalCliques
      let I := {C : Finset V // C ∈ G.maximalCliquesFinset}
      have hT : T.IsTree := hJT.isTree
      obtain ⟨C₀, hC₀, _⟩ := G.exists_mem_maximalCliquesFinset_of_isClique
        (show G.IsClique (({v₀} : Finset V) : Set V) by simp [SimpleGraph.isClique_iff])
      let r : I := ⟨C₀, hC₀⟩
      let d := Fintype.card V
      have hclique_embed : ∀ B : I, ∃ q : B.1 → EuclideanSpace ℝ (Fin d),
          ∀ x y : B.1, ‖q x - q y‖ ^ 2 = A x.1 y.1 := fun B ↦ by
        obtain ⟨q₀, hq₀⟩ := Matrix.isEuclideanDistMatrix_iff_exists_card.mp
          (hcliques B.1 (G.isClique_of_mem_maximalCliquesFinset B.2))
        obtain ⟨q, hq⟩ := exists_embed_le (d := d)
          (by rw [Fintype.card_coe]; exact Finset.card_le_univ B.1) q₀
        exact ⟨q, fun x y ↦ (hq x y).trans (hq₀ x y).symm⟩
      have hind : ∀ k : ℕ, ∀ F : Finset I, F.card = k →
          (∀ c ∈ F, c ≠ r → hT.treeParent r c ∈ F) →
          ∃ p : V → EuclideanSpace ℝ (Fin d),
            ∀ B ∈ F, ∀ x ∈ B.1, ∀ y ∈ B.1, ‖p x - p y‖ ^ 2 = A x y := by
        intro k; induction k with
        | zero =>
          intro F hF _; rw [Finset.card_eq_zero.mp hF]
          exact ⟨0, fun _ hB ↦ absurd hB (Finset.notMem_empty _)⟩
        | succ k ih =>
          intro F hF hclosed
          obtain ⟨c, hcF, hcmax⟩ :=
            F.exists_max_image (fun x ↦ T.vertexLength r x) (Finset.card_pos.mp (by omega))
          let F' : Finset I := F.erase c
          have hF'card : F'.card = k := by rw [Finset.card_erase_of_mem hcF, hF]; omega
          have hF'closed : ∀ x ∈ F', x ≠ r → hT.treeParent r x ∈ F' := fun x hxF' hxr ↦ by
            have hxF := Finset.mem_of_mem_erase hxF'
            refine Finset.mem_erase.mpr ⟨fun hpar ↦ ?_, hclosed x hxF hxr⟩
            have hlen := hT.vertexLength_treeParent_add_one hxr
            rw [hpar] at hlen; have := hcmax x hxF; omega
          obtain ⟨p, hp⟩ := ih F' hF'card hF'closed
          obtain ⟨q, hq⟩ := hclique_embed c
          let U : Finset V := F'.biUnion (fun B ↦ B.1)
          have hp_inter : ∀ x ∈ U ∩ c.1, ∀ y ∈ U ∩ c.1, ‖p x - p y‖ ^ 2 = A x y := by
            intro x hx y hy
            by_cases hcr : c = r
            · obtain ⟨B, hBF', _⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1
              have hlenB := hcmax B (Finset.mem_of_mem_erase hBF')
              rw [hcr, SimpleGraph.vertexLength_self] at hlenB
              exact absurd
                ((hT.vertexLength_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlenB)).trans hcr.symm)
                (Finset.mem_erase.mp hBF').1
            · let b := hT.treeParent r c
              have hbF' : b ∈ F' := Finset.mem_erase.mpr
                ⟨(hT.isChild_treeParent hcr).ne, hclosed c hcF hcr⟩
              have hsub_b : ∀ z ∈ U ∩ c.1, z ∈ b.1 := fun z hz ↦ by
                obtain ⟨hzU, hzc⟩ := Finset.mem_inter.mp hz
                obtain ⟨B, hBF', hzB⟩ := Finset.mem_biUnion.mp hzU
                have hnotanc : ¬ hT.IsAncestor r c B := fun hanc ↦ by
                  have hlt := hT.vertexLength_lt_of_isAncestor_ne hanc
                    (Finset.mem_erase.mp hBF').1.symm
                  have := hcmax B (Finset.mem_of_mem_erase hBF'); omega
                exact hJT.isTreeDecomposition.inter_subset_of_mem_path
                  (hT.uniquePath_isPath B c)
                  (treeParent_mem_uniquePath_of_not_isAncestor hT hcr hnotanc) ⟨hzB, hzc⟩
              exact hp b hbF' x (hsub_b x hx) y (hsub_b y hy)
          obtain ⟨p', hp'_U, hp'_c⟩ := glue_realization p q hp_inter hq
          refine ⟨p', fun B hBF x hx y hy ↦ ?_⟩
          by_cases hBc : B = c
          · subst hBc; exact hp'_c x hx y hy
          · have hBF' : B ∈ F' := Finset.mem_erase.mpr ⟨hBc, hBF⟩
            rw [hp'_U x (Finset.mem_biUnion.mpr ⟨B, hBF', hx⟩),
              hp'_U y (Finset.mem_biUnion.mpr ⟨B, hBF', hy⟩)]
            exact hp B hBF' x hx y hy
      obtain ⟨p, hp⟩ :=
        hind (Finset.univ : Finset I).card Finset.univ rfl (fun _ _ _ ↦ Finset.mem_univ _)
      let D : Matrix.SymmFrobenius V :=
        Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2) <| by
          ext i j; simp [norm_sub_rev]
      refine ⟨D, ProperCone.mem_edmCone_iff.mpr ⟨d, p, fun i j ↦ rfl⟩, fun i j hadj ↦ ?_⟩
      have hpair : G.IsClique (({i, j} : Finset V) : Set V) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl hab
      obtain ⟨C, hC, hsub⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hpair
      exact hp ⟨C, hC⟩ (Finset.mem_univ _) i (hsub (by simp)) j (hsub (by simp))
    · have : IsEmpty V := not_nonempty_iff.mp hVne
      exact ⟨0, (ProperCone.edmCone V).zero_mem, fun i _ _ ↦ isEmptyElim i⟩

/-- Concrete non-chordal obstruction on `cycleGraph 4`: edge squared distances `(1, 1, 1, 100)`
are clique-wise Euclidean (every clique has size `≤ 2`), yet admit no EDM completion. -/
theorem exists_forall_isClique_isEuclideanDistMatrix_not_hasEDMCompletion_cycleGraph_four :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      A.IsSymm ∧ (∀ i, A i i = 0) ∧
      (∀ C : Finset (Fin 4), (cycleGraph 4).IsClique (C : Set (Fin 4)) →
        (A.submatrix ((↑) : C → Fin 4) ((↑) : C → Fin 4)).IsEuclideanDistMatrix) ∧
      ¬ (cycleGraph 4).HasEDMCompletion A := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 1, 0, 100; 1, 0, 1, 0; 0, 1, 0, 1; 100, 0, 1, 0]
  have hAsym : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAdiag : ∀ i, A i i = 0 := fun i ↦ by fin_cases i <;> simp [A]
  have hAnonneg : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  refine ⟨A, hAsym, hAdiag, fun C hC ↦ ?_, ?_⟩
  · have h02 : ¬ (0 ∈ C ∧ 2 ∈ C) := fun ⟨h0, h2⟩ ↦ by
      have h := hC h0 h2 (by decide); rw [SimpleGraph.cycleGraph_adj] at h; revert h; decide
    have h13 : ¬ (1 ∈ C ∧ 3 ∈ C) := fun ⟨h1, h3⟩ ↦ by
      have h := hC h1 h3 (by decide); rw [SimpleGraph.cycleGraph_adj] at h; revert h; decide
    have h1 : (C ∩ {0, 2}).card < ({0, 2} : Finset (Fin 4)).card :=
      Finset.card_lt_card ⟨Finset.inter_subset_right, fun hsub ↦
        h02 ⟨(Finset.mem_inter.mp (hsub (by simp))).1, (Finset.mem_inter.mp (hsub (by simp))).1⟩⟩
    have h2 : (C ∩ {1, 3}).card < ({1, 3} : Finset (Fin 4)).card :=
      Finset.card_lt_card ⟨Finset.inter_subset_right, fun hsub ↦
        h13 ⟨(Finset.mem_inter.mp (hsub (by simp))).1, (Finset.mem_inter.mp (hsub (by simp))).1⟩⟩
    have hcard : C.card ≤ 2 := by
      have hunion : C = (C ∩ {0, 2}) ∪ (C ∩ {1, 3}) := by ext x; fin_cases x <;> simp
      rw [hunion]; have h1' : (C ∩ {0, 2}).card ≤ 1 := by simp at h1; omega
      have h2' : (C ∩ {1, 3}).card ≤ 1 := by simp at h2; omega
      exact (Finset.card_union_le _ _).trans (by omega)
    by_cases hle1 : C.card ≤ 1
    · refine ⟨0, 0, fun i j ↦ ?_⟩
      have : Subsingleton C := by
        rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_coe]; exact hle1
      obtain rfl : i = j := Subsingleton.elim i j; simp [hAdiag i.1]
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (by omega : C.card = 2)
      let p : ({a, b} : Finset (Fin 4)) → EuclideanSpace ℝ (Fin 1) :=
        fun x ↦ if x.1 = a then 0 else WithLp.toLp 2 fun _ ↦ Real.sqrt (A a b)
      refine ⟨1, p, fun i j ↦ ?_⟩
      have hi : i.1 = a ∨ i.1 = b := by
        rcases Finset.mem_insert.mp i.2 with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_singleton.mp h)
      have hj : j.1 = a ∨ j.1 = b := by
        rcases Finset.mem_insert.mp j.2 with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_singleton.mp h)
      rcases hi with hia | hib <;> rcases hj with hja | hjb
      · simp [p, hia, hja, hAdiag a]
      · simp only [Matrix.submatrix_apply, p, hia, hjb, ↓reduceIte, hab.symm, zero_sub, norm_neg,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (hAnonneg a b)]
      · simp only [Matrix.submatrix_apply, p, hib, hja, ↓reduceIte, hab.symm, sub_zero,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (hAnonneg a b)]
        exact (hAsym.apply b a).symm
      · simp [p, hib, hjb, hAdiag b]
  · rintro ⟨D, hD, hDA⟩
    have hEDM := ProperCone.mem_edmCone_iff.mp hD
    have h01 : D.toMatrix 0 1 = 1 := by
      rw [hDA (by rw [SimpleGraph.cycleGraph_adj]; decide)]; norm_num [A]
    have h12 : D.toMatrix 1 2 = 1 := by
      rw [hDA (by rw [SimpleGraph.cycleGraph_adj]; decide)]; norm_num [A]
    have h23 : D.toMatrix 2 3 = 1 := by
      rw [hDA (by rw [SimpleGraph.cycleGraph_adj]; decide)]; norm_num [A]
    have h03 : D.toMatrix 0 3 = 100 := by
      rw [hDA (by rw [SimpleGraph.cycleGraph_adj]; decide)]; norm_num [A]
    have ht1 := hEDM.sqrt_triangle 0 1 3; have ht2 := hEDM.sqrt_triangle 1 2 3
    rw [h01, h03, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_one] at ht1
    rw [h12, h23, Real.sqrt_one] at ht2; linarith

end SimpleGraph
