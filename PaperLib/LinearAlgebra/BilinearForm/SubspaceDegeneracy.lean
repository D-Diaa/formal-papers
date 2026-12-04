/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.BilinearForm.HyperbolicSplitting
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Ring

/-!
# Grassmannian Degeneracy Loci of Real Bilinear Forms

Develops the Grassmannian degeneracy stratification for real bilinear forms on arbitrary real
vector spaces, inner product subspaces, and finite-dimensional Euclidean spaces. All results are
proved unconditionally under standard Lean axioms.

## Main declarations

- **Degeneracy loci & stratification**: `PaperLib.LinearMap.BilinForm.subspaceDegeneracyExact`,
  `PaperLib.LinearMap.BilinForm.subspaceDegeneracyGe`,
  `PaperLib.LinearMap.BilinForm.nullityOn_le_finrank`,
  `PaperLib.LinearMap.BilinForm.nullityOn_submodule_le`,
  `PaperLib.LinearMap.BilinForm.disjoint_subspaceDegeneracyExact`,
  `PaperLib.LinearMap.BilinForm.subspaceDegeneracyGe_eq_exact_union_succ`,
  `PaperLib.LinearMap.BilinForm.iUnion_subspaceDegeneracyExact`, and
  `PaperLib.LinearMap.BilinForm.subspaceDegeneracyGe_eq_biUnion_exact`.
- **Restricted operator & spectrum**: `PaperLib.LinearMap.BilinForm.restrictSelfAdjointOp`,
  `PaperLib.LinearMap.BilinForm.inner_restrictSelfAdjointOp_left`,
  `PaperLib.LinearMap.BilinForm.isSymmetric_restrictSelfAdjointOp`,
  `PaperLib.LinearMap.BilinForm.nullityOn_eq_finrank_ker_restrictSelfAdjointOp`,
  `PaperLib.LinearMap.BilinForm.card_filter_eigenvalues_zero_eq_nullityOn`, and
  `PaperLib.LinearMap.BilinForm.span_eigenvectorBasis_zero_eq_ker`.
- **Gram matrix criteria**: `PaperLib.LinearMap.BilinForm.gramMatrix`,
  `PaperLib.LinearMap.BilinForm.gramMatrix_eq_toMatrix`,
  `PaperLib.LinearMap.BilinForm.nullityOn_add_rank_gramMatrix`,
  `PaperLib.LinearMap.BilinForm.nullityOn_eq_sub_rank_gramMatrix`,
  `PaperLib.LinearMap.BilinForm.nullityOn_eq_zero_iff_gramMatrix_det_ne_zero`, and
  `PaperLib.LinearMap.BilinForm.one_le_nullityOn_iff_gramMatrix_det_eq_zero`.
- **Euclidean matrix bilinear forms**: `PaperLib.LinearMap.BilinForm.toEuclideanBilin`,
  `PaperLib.LinearMap.BilinForm.toEuclideanBilin_apply`,
  `PaperLib.LinearMap.BilinForm.toEuclideanBilin_one_apply`,
  `PaperLib.LinearMap.BilinForm.toEuclideanBilin_diagonal_apply`,
  `PaperLib.LinearMap.BilinForm.isSymm_toEuclideanBilin_iff`, and
  `PaperLib.LinearMap.BilinForm.nondegenerate_toEuclideanBilin_iff_det_ne_zero`.
-/

public section

namespace PaperLib.LinearMap.BilinForm

open _root_.LinearMap (BilinForm)
open _root_.LinearMap.BilinForm (mem_radicalOn_iff nullityOn_def radicalOn_le)
open scoped InnerProductSpace Matrix

section DegeneracyLoci

/-- The locus of `m`-dimensional subspaces `U ∈ Gr_ℝ(m, V)` on which `B` has nullity `j`. -/
def subspaceDegeneracyExact {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (m j : ℕ) : Set (Grassmannian ℝ m V) :=
  {U | B.nullityOn U.submodule = j}

/-- Membership characterization for `subspaceDegeneracyExact`. -/
@[simp, grind =]
theorem mem_subspaceDegeneracyExact_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BilinForm ℝ V} {m j : ℕ} {U : Grassmannian ℝ m V} :
    U ∈ subspaceDegeneracyExact B m j ↔ B.nullityOn U.submodule = j :=
  Iff.rfl

/-- The locus of `m`-dimensional subspaces `U ∈ Gr_ℝ(m, V)` on which `B` has nullity `≥ j`. -/
def subspaceDegeneracyGe {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (m j : ℕ) : Set (Grassmannian ℝ m V) :=
  {U | j ≤ B.nullityOn U.submodule}

/-- Membership characterization for `subspaceDegeneracyGe`. -/
@[simp, grind =]
theorem mem_subspaceDegeneracyGe_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BilinForm ℝ V} {m j : ℕ} {U : Grassmannian ℝ m V} :
    U ∈ subspaceDegeneracyGe B m j ↔ j ≤ B.nullityOn U.submodule :=
  Iff.rfl

/-- For `j ≤ k`, `subspaceDegeneracyExact B m k ⊆ subspaceDegeneracyGe B m j`. -/
theorem subspaceDegeneracyExact_subset_ge {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) {m j k : ℕ} (hjk : j ≤ k) :
    subspaceDegeneracyExact B m k ⊆ subspaceDegeneracyGe B m j :=
  fun _ hU ↦ hjk.trans_eq hU.symm

/-- Antitonicity of `subspaceDegeneracyGe` in the nullity threshold. -/
theorem subspaceDegeneracyGe_antitone {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (m : ℕ) {i j : ℕ} (hij : i ≤ j) :
    subspaceDegeneracyGe B m j ⊆ subspaceDegeneracyGe B m i :=
  fun _ hU ↦ hij.trans hU

/-- Threshold `0` covers the whole Grassmannian. -/
@[simp]
theorem subspaceDegeneracyGe_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (m : ℕ) :
    subspaceDegeneracyGe B m 0 = Set.univ := by
  ext U; simp

/-- The nullity of a bilinear form on a finite-dimensional subspace `U` is at most
`Module.finrank ℝ U`. -/
theorem nullityOn_le_finrank {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (U : Submodule ℝ V) [FiniteDimensional ℝ U] :
    B.nullityOn U ≤ Module.finrank ℝ U := by
  rw [nullityOn_def]; exact Submodule.finrank_mono (radicalOn_le B U)

/-- On an `m`-plane `U ∈ Gr_ℝ(m, V)`, `B.nullityOn U.submodule ≤ m`. -/
theorem nullityOn_submodule_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) {m : ℕ} (U : Grassmannian ℝ m V) :
    B.nullityOn U.submodule ≤ m :=
  (nullityOn_le_finrank B U.submodule).trans_eq U.finrank_submodule

/-- Exact degeneracy loci of nullity strictly exceeding `m` are empty on `Gr_ℝ(m, V)`. -/
theorem subspaceDegeneracyExact_eq_empty_of_lt {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) {m j : ℕ} (hmj : m < j) :
    subspaceDegeneracyExact B m j = ∅ := by
  ext U
  simp only [mem_subspaceDegeneracyExact_iff, Set.mem_empty_iff_false, iff_false]
  have hle := nullityOn_submodule_le B U
  omega

/-- Cumulative degeneracy loci of nullity threshold strictly exceeding `m` are empty on
`Gr_ℝ(m, V)`. -/
theorem subspaceDegeneracyGe_eq_empty_of_lt {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) {m j : ℕ} (hmj : m < j) :
    subspaceDegeneracyGe B m j = ∅ := by
  ext U
  simp only [mem_subspaceDegeneracyGe_iff, Set.mem_empty_iff_false, iff_false]
  have hle := nullityOn_submodule_le B U
  omega

/-- Distinct exact nullity strata on `Gr_ℝ(m, V)` are disjoint. -/
theorem disjoint_subspaceDegeneracyExact {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (m : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (subspaceDegeneracyExact B m i) (subspaceDegeneracyExact B m j) :=
  Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj)

/-- The exact nullity-`j` stratum is disjoint from the cumulative nullity-`(j + 1)` stratum. -/
theorem disjoint_subspaceDegeneracyExact_ge_succ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (m j : ℕ) :
    Disjoint (subspaceDegeneracyExact B m j) (subspaceDegeneracyGe B m (j + 1)) :=
  Set.disjoint_left.mpr fun _ hi hj ↦ by
    rw [mem_subspaceDegeneracyExact_iff] at hi
    rw [mem_subspaceDegeneracyGe_iff] at hj
    omega

/-- Inductive stratification of cumulative degeneracy loci:
`Σ_{≥ j}(B, m) = Σ_{= j}(B, m) ∪ Σ_{≥ j + 1}(B, m)`. -/
theorem subspaceDegeneracyGe_eq_exact_union_succ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (m j : ℕ) :
    subspaceDegeneracyGe B m j =
      subspaceDegeneracyExact B m j ∪ subspaceDegeneracyGe B m (j + 1) := by
  ext U
  simp only [mem_subspaceDegeneracyGe_iff, Set.mem_union, mem_subspaceDegeneracyExact_iff]
  omega

/-- The exact nullity strata for `0 ≤ j ≤ m` cover all of `Gr_ℝ(m, V)`. -/
theorem iUnion_subspaceDegeneracyExact {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (m : ℕ) :
    (⋃ j ≤ m, subspaceDegeneracyExact B m j) = Set.univ := by
  ext U
  simp only [Set.mem_iUnion, mem_subspaceDegeneracyExact_iff, Set.mem_univ, iff_true]
  exact ⟨B.nullityOn U.submodule, nullityOn_submodule_le B U, rfl⟩

/-- Every cumulative degeneracy locus `Σ_{≥ j}(B, m)` is the union of the exact strata
`Σ_{= k}(B, m)` for `k ≥ j`. -/
theorem subspaceDegeneracyGe_eq_biUnion_exact {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (m j : ℕ) :
    subspaceDegeneracyGe B m j = ⋃ k ≥ j, subspaceDegeneracyExact B m k := by
  ext U
  simp only [mem_subspaceDegeneracyGe_iff, Set.mem_iUnion, mem_subspaceDegeneracyExact_iff]
  exact ⟨fun h ↦ ⟨B.nullityOn U.submodule, h, rfl⟩, fun ⟨_, hk, heq⟩ ↦ heq ▸ hk⟩

end DegeneracyLoci

section SelfAdjointSpectral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The linear endomorphism on a finite-dimensional subspace `U` representing `B` via the
induced inner product on `U`. -/
noncomputable def restrictSelfAdjointOp (B : BilinForm ℝ V) (U : Submodule ℝ V)
    [FiniteDimensional ℝ U] : U →ₗ[ℝ] U where
  toFun u :=
    let b := stdOrthonormalBasis ℝ U
    ∑ i, B u.1 (b i).1 • b i
  map_add' u₁ u₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [smul_smul, Finset.smul_sum]

/-- Pointwise evaluation formula for `restrictSelfAdjointOp`. -/
@[simp]
theorem restrictSelfAdjointOp_apply (B : BilinForm ℝ V) (U : Submodule ℝ V)
    [FiniteDimensional ℝ U] (u : U) :
    restrictSelfAdjointOp B U u =
      ∑ i, B u.1 (stdOrthonormalBasis ℝ U i).1 • stdOrthonormalBasis ℝ U i := by
  rfl

/-- Riesz representation identity: `⟪restrictSelfAdjointOp B U u, w⟫_ℝ = B u w` for `u, w ∈ U`. -/
theorem inner_restrictSelfAdjointOp_left (B : BilinForm ℝ V) (U : Submodule ℝ V)
    [FiniteDimensional ℝ U] (u w : U) :
    ⟪restrictSelfAdjointOp B U u, w⟫_ℝ = B u.1 w.1 := by
  let b := stdOrthonormalBasis ℝ U
  rw [restrictSelfAdjointOp_apply, sum_inner]
  have hsum : ∑ i, ⟪B u.1 (b i).1 • b i, w⟫_ℝ = ∑ i, ⟪b i, w⟫_ℝ * B u.1 (b i).1 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, mul_comm]
  rw [hsum]
  have hw : w = ∑ i, ⟪b i, w⟫_ℝ • b i := (b.sum_repr' w).symm
  conv_rhs => rw [hw]
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul]

/-- When `B` is symmetric, `restrictSelfAdjointOp B U` is a self-adjoint operator on `U`. -/
theorem isSymmetric_restrictSelfAdjointOp (B : BilinForm ℝ V) (hB : B.IsSymm)
    (U : Submodule ℝ V) [FiniteDimensional ℝ U] :
    (restrictSelfAdjointOp B U).IsSymmetric := by
  intro u w
  rw [inner_restrictSelfAdjointOp_left, hB.eq u.1 w.1,
    ← inner_restrictSelfAdjointOp_left B U w u, real_inner_comm]

/-- A vector `u ∈ U` lies in `ker (restrictSelfAdjointOp B U)` iff `u ∈ B.radicalOn U`. -/
theorem mem_ker_restrictSelfAdjointOp_iff (B : BilinForm ℝ V) (U : Submodule ℝ V)
    [FiniteDimensional ℝ U] (u : U) :
    u ∈ _root_.LinearMap.ker (restrictSelfAdjointOp B U) ↔ u.1 ∈ B.radicalOn U := by
  rw [_root_.LinearMap.mem_ker, mem_radicalOn_iff]
  refine ⟨fun h ↦ ⟨u.2, fun v hv ↦ ?_⟩, fun ⟨_, hu⟩ ↦ ?_⟩
  · have h1 := congr_arg (fun z : U ↦ ⟪z, ⟨v, hv⟩⟫_ℝ) h
    rw [inner_restrictSelfAdjointOp_left, inner_zero_left] at h1
    exact h1
  · apply ext_inner_right ℝ
    intro w
    rw [inner_restrictSelfAdjointOp_left, inner_zero_left]
    exact hu w.1 w.2

/-- The image of `ker (restrictSelfAdjointOp B U)` in `V` equals `B.radicalOn U`. -/
theorem map_subtype_ker_restrictSelfAdjointOp (B : BilinForm ℝ V) (U : Submodule ℝ V)
    [FiniteDimensional ℝ U] :
    (_root_.LinearMap.ker (restrictSelfAdjointOp B U)).map U.subtype = B.radicalOn U := by
  ext x
  simp only [Submodule.mem_map, Submodule.coe_subtype, mem_ker_restrictSelfAdjointOp_iff]
  exact ⟨by rintro ⟨⟨y, hy⟩, hyrad, rfl⟩; exact hyrad,
    fun hx ↦ ⟨⟨x, (mem_radicalOn_iff.mp hx).1⟩, hx, rfl⟩⟩

/-- The nullity `B.nullityOn U` equals `finrank (ker (restrictSelfAdjointOp B U))`. -/
theorem nullityOn_eq_finrank_ker_restrictSelfAdjointOp (B : BilinForm ℝ V)
    (U : Submodule ℝ V) [FiniteDimensional ℝ U] :
    B.nullityOn U = Module.finrank ℝ (_root_.LinearMap.ker (restrictSelfAdjointOp B U)) := by
  rw [nullityOn_def, ← map_subtype_ker_restrictSelfAdjointOp B U,
    Submodule.finrank_map_subtype_eq]

/-- By the spectral theorem, the number of zero eigenvalues of `restrictSelfAdjointOp B U` equals
`B.nullityOn U`. -/
theorem card_filter_eigenvalues_zero_eq_nullityOn {B : BilinForm ℝ V} (hB : B.IsSymm)
    {U : Submodule ℝ V} [FiniteDimensional ℝ U] {d : ℕ} (hd : Module.finrank ℝ U = d) :
    (Finset.univ.filter fun i : Fin d ↦
        (isSymmetric_restrictSelfAdjointOp B hB U).eigenvalues hd i = 0).card =
      B.nullityOn U := by
  rw [nullityOn_eq_finrank_ker_restrictSelfAdjointOp, ← Module.End.eigenspace_zero]
  exact (isSymmetric_restrictSelfAdjointOp B hB U).card_filter_eigenvalues_eq hd 0

/-- An eigenvector from `IsSymmetric.eigenvectorBasis` lies in `ker (restrictSelfAdjointOp B U)`
iff its eigenvalue is zero. -/
theorem eigenvectorBasis_mem_ker_iff_eigenvalue_eq_zero {B : BilinForm ℝ V} (hB : B.IsSymm)
    {U : Submodule ℝ V} [FiniteDimensional ℝ U] {d : ℕ} (hd : Module.finrank ℝ U = d)
    (i : Fin d) :
    (isSymmetric_restrictSelfAdjointOp B hB U).eigenvectorBasis hd i ∈
        _root_.LinearMap.ker (restrictSelfAdjointOp B U) ↔
      (isSymmetric_restrictSelfAdjointOp B hB U).eigenvalues hd i = 0 := by
  let T := restrictSelfAdjointOp B U
  let hT := isSymmetric_restrictSelfAdjointOp B hB U
  have heig : T (hT.eigenvectorBasis hd i) = hT.eigenvalues hd i • hT.eigenvectorBasis hd i :=
    hT.apply_eigenvectorBasis hd i
  have hne : hT.eigenvectorBasis hd i ≠ 0 := (hT.eigenvectorBasis hd).toBasis.ne_zero i
  rw [_root_.LinearMap.mem_ker]
  change T (hT.eigenvectorBasis hd i) = 0 ↔ hT.eigenvalues hd i = 0
  rw [heig, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hne, fun h ↦ Or.inl h⟩

/-- The span of the zero-eigenvalue eigenvectors of `IsSymmetric.eigenvectorBasis` equals
`ker (restrictSelfAdjointOp B U)`. -/
theorem span_eigenvectorBasis_zero_eq_ker {B : BilinForm ℝ V} (hB : B.IsSymm)
    {U : Submodule ℝ V} [FiniteDimensional ℝ U] {d : ℕ} (hd : Module.finrank ℝ U = d) :
    Submodule.span ℝ
        ((fun i : Fin d ↦ (isSymmetric_restrictSelfAdjointOp B hB U).eigenvectorBasis hd i) ''
          {i : Fin d | (isSymmetric_restrictSelfAdjointOp B hB U).eigenvalues hd i = 0}) =
      _root_.LinearMap.ker (restrictSelfAdjointOp B U) := by
  let hT := isSymmetric_restrictSelfAdjointOp B hB U
  let S : Set (Fin d) := {i : Fin d | hT.eigenvalues hd i = 0}
  have hle : Submodule.span ℝ ((fun i ↦ hT.eigenvectorBasis hd i) '' S) ≤
      _root_.LinearMap.ker (restrictSelfAdjointOp B U) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact (eigenvectorBasis_mem_ker_iff_eigenvalue_eq_zero hB hd i).mpr hi
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have hli : LinearIndependent ℝ (fun i : S ↦ hT.eigenvectorBasis hd i.1) :=
    (hT.eigenvectorBasis hd).toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have himg : Set.range (fun i : S ↦ hT.eigenvectorBasis hd i.1) =
      (fun i ↦ hT.eigenvectorBasis hd i) '' S := by
    ext x; simp [S]
  have hdim : Module.finrank ℝ (Submodule.span ℝ ((fun i ↦ hT.eigenvectorBasis hd i) '' S)) =
      (Finset.univ.filter fun i : Fin d ↦ hT.eigenvalues hd i = 0).card := by
    rw [← himg, finrank_span_eq_card hli, Fintype.card_subtype]
    simp only [S, Set.mem_ofPred_eq]
  rw [hdim, card_filter_eigenvalues_zero_eq_nullityOn hB hd,
    nullityOn_eq_finrank_ker_restrictSelfAdjointOp]

end SelfAdjointSpectral

section GramMatrixCriterion

/-- Gram matrix of a bilinear form `B` on a subspace `U` with respect to a basis `b` of `U`. -/
noncomputable def gramMatrix {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) {U : Submodule ℝ V} (b : Module.Basis ι ℝ U) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ B (b i).1 (b j).1

/-- Entry formula for `gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) {U : Submodule ℝ V} (b : Module.Basis ι ℝ U) (i j : ι) :
    gramMatrix B b i j = B (b i).1 (b j).1 := by
  rfl

/-- Identification of `gramMatrix B b` with `LinearMap.BilinForm.toMatrix b (B.restrict U)`. -/
theorem gramMatrix_eq_toMatrix {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (B : BilinForm ℝ V) {U : Submodule ℝ V} (b : Module.Basis ι ℝ U) :
    gramMatrix B b = BilinForm.toMatrix b (B.restrict U) := by
  ext i j; simp [BilinForm.toMatrix_apply]

/-- The image of `ker (B.restrict U)` in `V` equals `B.radicalOn U`. -/
theorem map_subtype_ker_restrict_eq_radicalOn {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (U : Submodule ℝ V) :
    (_root_.LinearMap.ker (B.restrict U)).map U.subtype = B.radicalOn U := by
  ext x
  simp only [Submodule.mem_map, Submodule.coe_subtype, _root_.LinearMap.mem_ker]
  rw [mem_radicalOn_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, hyker, rfl⟩
    exact ⟨hy, fun v hv ↦ by simpa using congr_arg (fun φ : Module.Dual ℝ U ↦ φ ⟨v, hv⟩) hyker⟩
  · rintro ⟨hxU, hxrad⟩
    refine ⟨⟨x, hxU⟩, ?_, rfl⟩
    ext ⟨v, hv⟩; exact hxrad v hv

/-- `B.nullityOn U` equals `Module.finrank ℝ (LinearMap.ker (B.restrict U))`. -/
theorem nullityOn_eq_finrank_ker_restrict {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (U : Submodule ℝ V) :
    B.nullityOn U = Module.finrank ℝ (_root_.LinearMap.ker (B.restrict U)) := by
  rw [nullityOn_def, ← map_subtype_ker_restrict_eq_radicalOn B U,
    Submodule.finrank_map_subtype_eq]

private theorem comap_ker_transpose_mulVecLin_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) {U : Submodule ℝ V} {m : ℕ} (b : Module.Basis (Fin m) ℝ U) :
    (_root_.LinearMap.ker (gramMatrix B b)ᵀ.mulVecLin).comap b.equivFun.toLinearMap =
      _root_.LinearMap.ker (B.restrict U) := by
  ext x
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe, _root_.LinearMap.mem_ker,
    Matrix.mulVecLin_apply]
  have hxsum : ∑ i, b.equivFun x i • b i = x := b.sum_equivFun x
  have hterm : ∀ j : Fin m, (B.restrict U x) (b j) = ((gramMatrix B b)ᵀ *ᵥ b.equivFun x) j := by
    intro j
    conv_lhs => rw [← hxsum]
    change B (↑(∑ i, b.equivFun x i • b i)) (b j).1 = _
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
      _root_.LinearMap.sum_apply, _root_.LinearMap.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, gramMatrix_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  constructor
  · intro hx
    ext y
    have hy : ∑ j, b.equivFun y j • b j = y := b.sum_equivFun y
    conv_lhs => rw [← hy, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, hterm j, congrFun hx j, Pi.zero_apply, mul_zero]
  · intro hx
    ext j
    rw [← hterm j, hx]; rfl

/-- Rank-nullity relation on a subspace `U` of dimension `m`:
`B.nullityOn U + (gramMatrix B b).rank = m`. -/
theorem nullityOn_add_rank_gramMatrix {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) {U : Submodule ℝ V} {m : ℕ} (b : Module.Basis (Fin m) ℝ U) :
    B.nullityOn U + (gramMatrix B b).rank = m := by
  have hker_dim : Module.finrank ℝ (_root_.LinearMap.ker (B.restrict U)) =
      Module.finrank ℝ (_root_.LinearMap.ker (gramMatrix B b)ᵀ.mulVecLin) := by
    rw [← comap_ker_transpose_mulVecLin_eq B b,
      Submodule.comap_equiv_eq_map_symm b.equivFun
        (_root_.LinearMap.ker (gramMatrix B b)ᵀ.mulVecLin)]
    exact (Submodule.equivMapOfInjective b.equivFun.symm.toLinearMap b.equivFun.symm.injective
      (_root_.LinearMap.ker (gramMatrix B b)ᵀ.mulVecLin)).finrank_eq.symm
  have hrn := _root_.LinearMap.finrank_range_add_finrank_ker (gramMatrix B b)ᵀ.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hrank : Module.finrank ℝ (_root_.LinearMap.range (gramMatrix B b)ᵀ.mulVecLin) =
      (gramMatrix B b).rank := by
    rw [← Matrix.rank_transpose (gramMatrix B b), Matrix.rank]
  rw [nullityOn_eq_finrank_ker_restrict, hker_dim, ← hrank]
  omega

/-- Exact nullity formula in terms of the Gram matrix rank:
`B.nullityOn U = m - (gramMatrix B b).rank`. -/
theorem nullityOn_eq_sub_rank_gramMatrix {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) {U : Submodule ℝ V} {m : ℕ} (b : Module.Basis (Fin m) ℝ U) :
    B.nullityOn U = m - (gramMatrix B b).rank := by
  have h := nullityOn_add_rank_gramMatrix B b
  omega

/-- Nondegeneracy determinant criterion: `B.nullityOn U = 0 ↔ (gramMatrix B b).det ≠ 0`. -/
theorem nullityOn_eq_zero_iff_gramMatrix_det_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) {U : Submodule ℝ V} {m : ℕ} (b : Module.Basis (Fin m) ℝ U) :
    B.nullityOn U = 0 ↔ (gramMatrix B b).det ≠ 0 := by
  have _ : FiniteDimensional ℝ U := b.finiteDimensional_of_finite
  rw [nullityOn_eq_finrank_ker_restrict, Submodule.finrank_eq_zero,
    ← BilinForm.nondegenerate_iff_ker_eq_bot,
    BilinForm.nondegenerate_iff_det_ne_zero b, gramMatrix_eq_toMatrix]

/-- Degeneracy determinant criterion: `1 ≤ B.nullityOn U ↔ (gramMatrix B b).det = 0`. -/
theorem one_le_nullityOn_iff_gramMatrix_det_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) {U : Submodule ℝ V} {m : ℕ} (b : Module.Basis (Fin m) ℝ U) :
    1 ≤ B.nullityOn U ↔ (gramMatrix B b).det = 0 := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, nullityOn_eq_zero_iff_gramMatrix_det_ne_zero B b, not_not]

end GramMatrixCriterion

section EuclideanBilin

/-- Bilinear form on `EuclideanSpace ℝ (Fin n)` induced by an `n × n` real matrix `A`. -/
noncomputable def toEuclideanBilin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    BilinForm ℝ (EuclideanSpace ℝ (Fin n)) :=
  A.toBilin'.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

/-- Dot-product evaluation formula for `toEuclideanBilin`. -/
@[simp, grind =]
theorem toEuclideanBilin_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    toEuclideanBilin A x y = x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp [toEuclideanBilin, Matrix.toBilin'_apply']

/-- Double-sum evaluation formula for `toEuclideanBilin`. -/
theorem toEuclideanBilin_apply_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    toEuclideanBilin A x y = ∑ i, ∑ j, x.ofLp i * A i j * y.ofLp j := by
  simp [toEuclideanBilin, Matrix.toBilin'_apply]

/-- Evaluation of `toEuclideanBilin 1` as the Euclidean inner product. -/
theorem toEuclideanBilin_one_apply {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    toEuclideanBilin (1 : Matrix (Fin n) (Fin n) ℝ) x y = ⟪x, y⟫_ℝ := by
  rw [toEuclideanBilin_apply, Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- Evaluation of `toEuclideanBilin` for a diagonal matrix. -/
theorem toEuclideanBilin_diagonal_apply {n : ℕ} (d : Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    toEuclideanBilin (Matrix.diagonal d) x y = ∑ i, d i * (x.ofLp i * y.ofLp i) := by
  rw [toEuclideanBilin_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- Symmetry of `toEuclideanBilin A` holds iff `Aᵀ = A`. -/
theorem isSymm_toEuclideanBilin_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (toEuclideanBilin A).IsSymm ↔ Aᵀ = A := by
  constructor
  · intro hsymm
    ext i j
    simpa [toEuclideanBilin_apply_sum, EuclideanSpace.basisFun_apply] using
      hsymm.eq (EuclideanSpace.basisFun (Fin n) ℝ j) (EuclideanSpace.basisFun (Fin n) ℝ i)
  · intro hA
    refine ⟨fun x y ↦ ?_⟩
    rw [toEuclideanBilin_apply, toEuclideanBilin_apply, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hA, dotProduct_comm]

/-- Nondegeneracy of `toEuclideanBilin A` is equivalent to `A.toBilin'.Nondegenerate`. -/
theorem nondegenerate_toEuclideanBilin_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (toEuclideanBilin A).Nondegenerate ↔ A.toBilin'.Nondegenerate := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have heq : BilinForm.congr e A.toBilin' = toEuclideanBilin A := by
    ext x y
    simp [BilinForm.congr_apply, e, Matrix.toBilin'_apply']
  rw [← heq, BilinForm.nondegenerate_congr_iff]

/-- Nondegeneracy of `toEuclideanBilin A` is equivalent to `A.det ≠ 0`. -/
theorem nondegenerate_toEuclideanBilin_iff_det_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (toEuclideanBilin A).Nondegenerate ↔ A.det ≠ 0 :=
  (nondegenerate_toEuclideanBilin_iff A).trans
    BilinForm.nondegenerate_toBilin'_iff_det_ne_zero

end EuclideanBilin

end PaperLib.LinearMap.BilinForm

end
