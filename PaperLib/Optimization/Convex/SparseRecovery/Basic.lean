module

public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.RelIso.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Simplicial Support Complexes, Generalized Nullspace Property, and Sparse Recovery

This module develops generalized sparse recovery over finite coordinate index types $\iota$ and
simplicial support complexes $\Delta \subseteq 2^\iota$:

1. **Simplicial support complexes and cardinality complexes**:
   `PaperLib.Optimization.SimplicialSupportComplex`, its `SetLike` and `PartialOrder` instances,
   and `PaperLib.Optimization.cardSupportComplex`.
2. **Sparse coordinate cones**: `PaperLib.Optimization.sparseCone`, closure under negation and
   scalar multiplication, and equivalence with `Matrix.IsSparseVec` on
   `PaperLib.Optimization.cardSupportComplex`.
3. **Product support complexes**: `PaperLib.Optimization.tupleSupportFaces`,
   `PaperLib.Optimization.flattenFinset`, `PaperLib.Optimization.fiberFinset`,
   `PaperLib.Optimization.piSupportOrderIso`, `PaperLib.Optimization.piSupportComplex`, and
   additive $\ell_1$ decompositions (`PaperLib.Optimization.vecL1Norm_uncurry`,
   `PaperLib.Optimization.vecL1NormOn_piSupportOrderIso`,
   `PaperLib.Optimization.vecL1NormCompl_piSupportOrderIso`).
4. **Generalized nullspace property and nullspace constant**:
   `PaperLib.Optimization.HasGenNullspaceProp`, `PaperLib.Matrix.HasGenNullspaceProp`,
   `PaperLib.Matrix.HasNullspaceProp`, `PaperLib.Optimization.nullspaceConstant`,
   `PaperLib.Matrix.nullspaceConstant`, compactness attainment on the $\ell_1$ unit sphere
   (`PaperLib.Optimization.exists_unit_l1_eq_nullspaceConstant`), and the unconditional equivalence
   `PaperLib.Optimization.hasGenNullspaceProp_iff_nullspaceConstant_lt`.
5. **Basis Pursuit unique recovery and $\Delta$-injectivity**:
   `PaperLib.Optimization.IsBasisPursuitUnique`,
   `PaperLib.Optimization.isBasisPursuitUnique_iff_hasGenNullspaceProp`,
   `PaperLib.Optimization.isBasisPursuitUnique_iff_unique_argmin`,
   `PaperLib.Optimization.colSubmatrix`, `PaperLib.Optimization.IsDeltaInjective`, and
   `PaperLib.Optimization.isDeltaInjective_iff_ker_colSubmatrix`.
6. **Mutual coherence sufficient condition**: `PaperLib.Matrix.hasNullspaceProp_of_mutualCoherence`
   and `PaperLib.Matrix.HasBoundedMutualCoherence.mutualCoherence_le` (building on
   `Matrix.mutualCoherence` from `PaperLib.LinearAlgebra.Matrix.Spark`).
7. **Concrete non-vacuity and sharpness witnesses**: `PaperLib.Optimization.nspPosMatrix`,
   `PaperLib.Optimization.nspTightMatrix`, and `PaperLib.Optimization.unequalNormMatrix`.

## Main declarations

- `PaperLib.Optimization.SimplicialSupportComplex`, `PaperLib.Optimization.cardSupportComplex`,
  `PaperLib.Optimization.sparseCone`, `PaperLib.Optimization.piSupportOrderIso`,
  `PaperLib.Optimization.piSupportComplex`.
- `PaperLib.Optimization.HasGenNullspaceProp`, `PaperLib.Matrix.HasGenNullspaceProp`,
  `PaperLib.Matrix.HasNullspaceProp`, `PaperLib.Optimization.nullspaceConstant`,
  `PaperLib.Matrix.nullspaceConstant`,
  `PaperLib.Optimization.exists_unit_l1_eq_nullspaceConstant`,
  `PaperLib.Optimization.hasGenNullspaceProp_iff_nullspaceConstant_lt`.
- `PaperLib.Optimization.IsBasisPursuitUnique`,
  `PaperLib.Optimization.isBasisPursuitUnique_iff_hasGenNullspaceProp`,
  `PaperLib.Optimization.isBasisPursuitUnique_iff_unique_argmin`,
  `PaperLib.Optimization.colSubmatrix`, `PaperLib.Optimization.IsDeltaInjective`,
  `PaperLib.Optimization.isDeltaInjective_iff_ker_colSubmatrix`.
- `PaperLib.Matrix.hasNullspaceProp_of_mutualCoherence`,
  `PaperLib.Matrix.HasBoundedMutualCoherence.mutualCoherence_le`.
- `PaperLib.Optimization.nspPosMatrix`, `PaperLib.Optimization.nspTightMatrix`,
  `PaperLib.Optimization.unequalNormMatrix`.
-/

public section

open scoped InnerProductSpace
open PaperLib.Matrix

namespace PaperLib.Optimization

/-! ### 1. Simplicial support complexes and cardinality complexes -/

section SimplicialSupportComplex

/-- A simplicial support complex $\Delta$ on an index type $\iota$ is a nonempty down-closed
collection of finite support subsets of $\iota$. -/
@[ext]
structure SimplicialSupportComplex (ι : Type*) where
  /-- The family of admissible support finsets (faces) of the complex. -/
  faces : Set (Finset ι)
  /-- The empty support belongs to every simplicial support complex. -/
  empty_mem : (∅ : Finset ι) ∈ faces
  /-- Every subset of an admissible support finset is also admissible. -/
  down_closed : ∀ {S T : Finset ι}, S ∈ faces → T ⊆ S → T ∈ faces

instance {ι : Type*} : SetLike (SimplicialSupportComplex ι) (Finset ι) where
  coe Δ := Δ.faces
  coe_injective Δ₁ Δ₂ h := by cases Δ₁; cases Δ₂; congr

instance {ι : Type*} : PartialOrder (SimplicialSupportComplex ι) :=
  .ofSetLike (SimplicialSupportComplex ι)

/-- Membership in `Δ.faces` coincides with `SetLike` membership in `Δ`. -/
@[simp, grind =]
lemma mem_faces {ι : Type*} {Δ : SimplicialSupportComplex ι} {S : Finset ι} :
    S ∈ Δ.faces ↔ S ∈ Δ := Iff.rfl

/-- The empty finset belongs to every simplicial support complex. -/
@[simp]
lemma empty_mem_complex {ι : Type*} (Δ : SimplicialSupportComplex ι) :
    (∅ : Finset ι) ∈ Δ := Δ.empty_mem

/-- Down-closure of simplicial support complexes expressed via `SetLike` membership. -/
lemma down_closed_mem {ι : Type*} {Δ : SimplicialSupportComplex ι} {S T : Finset ι}
    (hS : S ∈ Δ) (hTS : T ⊆ S) : T ∈ Δ :=
  Δ.down_closed hS hTS

/-- The $s$-sparse cardinality support complex $\{S \subseteq \iota : |S| \le s\}$ on a finite
index type $\iota$. -/
def cardSupportComplex (ι : Type*) (s : ℕ) : SimplicialSupportComplex ι where
  faces := {S | S.card ≤ s}
  empty_mem := by simp
  down_closed hS hTS := (Finset.card_le_card hTS).trans hS

/-- Membership characterization for `PaperLib.Optimization.cardSupportComplex`. -/
@[simp, grind =]
lemma mem_cardSupportComplex_iff {ι : Type*} {s : ℕ} {S : Finset ι} :
    S ∈ cardSupportComplex ι s ↔ S.card ≤ s := Iff.rfl

/-- Monotonicity of `PaperLib.Optimization.cardSupportComplex` in the sparsity level $s$. -/
theorem cardSupportComplex_mono {ι : Type*} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    cardSupportComplex ι s₁ ≤ cardSupportComplex ι s₂ :=
  fun _ hS ↦ (mem_cardSupportComplex_iff.mp hS).trans hs

end SimplicialSupportComplex

/-! ### 2. Sparse coordinate cones -/

section SparseCone

variable {ι : Type*} [Fintype ι]

/-- The cone of vectors $x \in \mathbb{R}^\iota$ whose nonzero coordinate support belongs to
$\Delta$. -/
noncomputable def sparseCone (Δ : SimplicialSupportComplex ι) : Set (ι → ℝ) :=
  {x : ι → ℝ | Matrix.sparseSupport x ∈ Δ}

/-- Definitional unfolding of `PaperLib.Optimization.sparseCone`. -/
lemma sparseCone_def (Δ : SimplicialSupportComplex ι) :
    sparseCone Δ = {x : ι → ℝ | Matrix.sparseSupport x ∈ Δ} := by rfl

/-- Membership characterization for `PaperLib.Optimization.sparseCone`. -/
@[simp, grind =]
lemma mem_sparseCone_iff {Δ : SimplicialSupportComplex ι} {x : ι → ℝ} :
    x ∈ sparseCone Δ ↔ Matrix.sparseSupport x ∈ Δ := Iff.rfl

/-- The zero vector belongs to every sparse coordinate cone. -/
lemma zero_mem_sparseCone (Δ : SimplicialSupportComplex ι) : (0 : ι → ℝ) ∈ sparseCone Δ := by simp

/-- Sparse coordinate cones are symmetric under negation. -/
lemma neg_mem_sparseCone {Δ : SimplicialSupportComplex ι} {x : ι → ℝ} (hx : x ∈ sparseCone Δ) :
    -x ∈ sparseCone Δ := by simpa using hx

private lemma sparseSupport_smul_subset (c : ℝ) (x : ι → ℝ) :
    Matrix.sparseSupport (c • x) ⊆ Matrix.sparseSupport x := by
  intro i hi
  rw [Matrix.mem_sparseSupport_iff] at hi ⊢
  exact right_ne_zero_of_mul hi

/-- Sparse coordinate cones are closed under arbitrary real scalar multiplication. -/
lemma smul_mem_sparseCone {Δ : SimplicialSupportComplex ι} (c : ℝ) {x : ι → ℝ}
    (hx : x ∈ sparseCone Δ) : c • x ∈ sparseCone Δ :=
  Δ.down_closed hx (sparseSupport_smul_subset c x)

/-- Monotonicity of `PaperLib.Optimization.sparseCone` in the underlying support complex. -/
lemma sparseCone_mono {Δ₁ Δ₂ : SimplicialSupportComplex ι} (hΔ : Δ₁ ≤ Δ₂) :
    sparseCone Δ₁ ⊆ sparseCone Δ₂ := fun _ hx ↦ hΔ hx

/-- Vectors in the sparse cone of `PaperLib.Optimization.cardSupportComplex ι s` are precisely the
$s$-sparse vectors in the sense of `Matrix.IsSparseVec`. -/
theorem mem_sparseCone_cardSupportComplex_iff {s : ℕ} {x : ι → ℝ} :
    x ∈ sparseCone (cardSupportComplex ι s) ↔ Matrix.IsSparseVec s x :=
  Matrix.isSparseVec_iff_card_sparseSupport_le.symm

end SparseCone

/-! ### 3. Product support complexes and coordinate flattening -/

section ProductComplex

/-- Family of indexed support tuples $S : \kappa \to \mathrm{Finset}\,\iota$ whose fibers all
belong to $\Delta$. -/
def tupleSupportFaces {κ ι : Type*} (Δ : SimplicialSupportComplex ι) : Set (κ → Finset ι) :=
  {S | ∀ k, S k ∈ Δ}

/-- Definitional unfolding of `PaperLib.Optimization.tupleSupportFaces`. -/
lemma tupleSupportFaces_def (κ : Type*) {ι : Type*} (Δ : SimplicialSupportComplex ι) :
    tupleSupportFaces (κ := κ) Δ = {S | ∀ k, S k ∈ Δ} := by rfl

/-- Membership characterization for `PaperLib.Optimization.tupleSupportFaces`. -/
@[grind =]
lemma mem_tupleSupportFaces_iff {κ ι : Type*} {Δ : SimplicialSupportComplex ι}
    {S : κ → Finset ι} : S ∈ tupleSupportFaces Δ ↔ ∀ k, S k ∈ Δ := Iff.rfl

/-- Flattening of an indexed family of finsets $S : \kappa \to \mathrm{Finset}\,\iota$ into a
finset of pairs in $\kappa \times \iota$. -/
def flattenFinset {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (S : κ → Finset ι) : Finset (κ × ι) :=
  Finset.univ.biUnion fun k ↦ (S k).map ⟨Prod.mk k, fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Definitional unfolding of `PaperLib.Optimization.flattenFinset`. -/
lemma flattenFinset_def {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (S : κ → Finset ι) :
    flattenFinset S =
      Finset.univ.biUnion fun k ↦ (S k).map ⟨Prod.mk k, fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by rfl

/-- Membership characterization for `PaperLib.Optimization.flattenFinset`. -/
@[simp, grind =]
lemma mem_flattenFinset_iff {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    {S : κ → Finset ι} {p : κ × ι} : p ∈ flattenFinset S ↔ p.2 ∈ S p.1 := by
  simp only [flattenFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
  exact ⟨fun ⟨k, i, hi, hEq⟩ ↦ hEq ▸ hi, fun hp ↦ ⟨p.1, p.2, hp, rfl⟩⟩

/-- Fiber projection $\{i \in \iota : (k, i) \in T\}$ of a finset $T \subseteq \kappa \times \iota$
at index $k \in \kappa$. -/
noncomputable def fiberFinset {κ ι : Type*} (T : Finset (κ × ι)) (k : κ) : Finset ι := by
  classical exact (T.filter fun p ↦ p.1 = k).image Prod.snd

/-- Definitional unfolding of `PaperLib.Optimization.fiberFinset`. -/
lemma fiberFinset_def {κ ι : Type*} (T : Finset (κ × ι)) (k : κ) :
    fiberFinset T k = (by classical exact (T.filter fun p ↦ p.1 = k).image Prod.snd) := by rfl

/-- Membership characterization for `PaperLib.Optimization.fiberFinset`. -/
@[simp, grind =]
lemma mem_fiberFinset_iff {κ ι : Type*} {T : Finset (κ × ι)} {k : κ} {i : ι} :
    i ∈ fiberFinset T k ↔ (k, i) ∈ T := by
  classical
  simp only [fiberFinset, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨⟨k', i'⟩, ⟨hpT, hpk⟩, hpi⟩ ↦ by cases hpk; cases hpi; exact hpT,
    fun hki ↦ ⟨(k, i), ⟨hki, rfl⟩, rfl⟩⟩

/-- The fiber projection of the empty finset is empty. -/
@[simp]
lemma fiberFinset_empty {κ ι : Type*} (k : κ) : fiberFinset (∅ : Finset (κ × ι)) k = ∅ := by
  ext; simp

/-- Monotonicity of `PaperLib.Optimization.fiberFinset` under finset inclusion. -/
lemma fiberFinset_mono {κ ι : Type*} {T₁ T₂ : Finset (κ × ι)} (hT : T₁ ⊆ T₂) (k : κ) :
    fiberFinset T₁ k ⊆ fiberFinset T₂ k := fun _ hi ↦
  mem_fiberFinset_iff.mpr (hT (mem_fiberFinset_iff.mp hi))

/-- Fiber projection is a left inverse to `PaperLib.Optimization.flattenFinset`. -/
@[simp]
lemma fiberFinset_flattenFinset {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (S : κ → Finset ι) : fiberFinset (flattenFinset S) = S := by
  ext k i; simp

/-- `PaperLib.Optimization.flattenFinset` is a right inverse to fiber projection. -/
@[simp]
lemma flattenFinset_fiberFinset {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (T : Finset (κ × ι)) : flattenFinset (fiberFinset T) = T := by
  ext ⟨k, i⟩; simp

/-- Order isomorphism between support tuples $\kappa \to \mathrm{Finset}\,\iota$ and product
finsets $\mathrm{Finset}(\kappa \times \iota)$. -/
noncomputable def piSupportOrderIso {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι] :
    (κ → Finset ι) ≃o Finset (κ × ι) where
  toFun := flattenFinset
  invFun := fiberFinset
  left_inv := fiberFinset_flattenFinset
  right_inv := flattenFinset_fiberFinset
  map_rel_iff' {S₁ S₂} := by
    change flattenFinset S₁ ⊆ flattenFinset S₂ ↔ ∀ k, S₁ k ⊆ S₂ k
    refine ⟨fun h k i hi ↦ ?_, fun h ⟨k, i⟩ hki ↦ ?_⟩
    · exact (mem_flattenFinset_iff (p := (k, i))).mp
        (h ((mem_flattenFinset_iff (p := (k, i))).mpr hi))
    · exact mem_flattenFinset_iff.mpr (h k (mem_flattenFinset_iff.mp hki))

/-- Forward evaluation of `PaperLib.Optimization.piSupportOrderIso`. -/
@[simp]
lemma piSupportOrderIso_apply {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (S : κ → Finset ι) : piSupportOrderIso S = flattenFinset S := by rfl

/-- Inverse evaluation of `PaperLib.Optimization.piSupportOrderIso`. -/
@[simp]
lemma piSupportOrderIso_symm_apply {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (T : Finset (κ × ι)) : piSupportOrderIso.symm T = fiberFinset T := by rfl

/-- The product simplicial support complex on $\kappa \times \iota$ whose faces are those finsets
$T \subseteq \kappa \times \iota$ every fiber of which belongs to $\Delta$. -/
def piSupportComplex {κ ι : Type*}
    (Δ : SimplicialSupportComplex ι) : SimplicialSupportComplex (κ × ι) where
  faces := {T | ∀ k, fiberFinset T k ∈ Δ}
  empty_mem k := by simp
  down_closed hT hT' k := Δ.down_closed (hT k) (fiberFinset_mono hT' k)

/-- Membership characterization for `PaperLib.Optimization.piSupportComplex`. -/
@[grind =]
lemma mem_piSupportComplex_iff {κ ι : Type*}
    {Δ : SimplicialSupportComplex ι} {T : Finset (κ × ι)} :
    T ∈ piSupportComplex Δ ↔ ∀ k, fiberFinset T k ∈ Δ := Iff.rfl

/-- `PaperLib.Optimization.piSupportOrderIso` identifies `PaperLib.Optimization.tupleSupportFaces Δ`
with the faces of `PaperLib.Optimization.piSupportComplex Δ`. -/
theorem piSupportOrderIso_mem_piSupportComplex_iff {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] {Δ : SimplicialSupportComplex ι} {S : κ → Finset ι} :
    piSupportOrderIso S ∈ piSupportComplex Δ ↔ S ∈ tupleSupportFaces Δ := by
  simp [mem_piSupportComplex_iff, mem_tupleSupportFaces_iff, fiberFinset_flattenFinset]

private lemma fiberFinset_sparseSupport_uncurry {κ ι : Type*} [Fintype κ] [Fintype ι]
    (U : κ → ι → ℝ) (k : κ) :
    fiberFinset (Matrix.sparseSupport (Function.uncurry U)) k = Matrix.sparseSupport (U k) := by
  ext i; simp [mem_fiberFinset_iff, Matrix.mem_sparseSupport_iff]

/-- An uncurried matrix/tuple $U : \kappa \to \iota \to \mathbb{R}$ lies in the sparse cone of
`PaperLib.Optimization.piSupportComplex Δ` if and only if each fiber $U(k)$ lies in
`sparseCone Δ`. -/
theorem uncurry_mem_sparseCone_piSupportComplex_iff {κ ι : Type*} [Fintype κ] [Fintype ι]
    {Δ : SimplicialSupportComplex ι} {U : κ → ι → ℝ} :
    Function.uncurry U ∈ sparseCone (piSupportComplex Δ) ↔ ∀ k, U k ∈ sparseCone Δ := by
  classical
  rw [mem_sparseCone_iff, mem_piSupportComplex_iff]
  simp only [fiberFinset_sparseSupport_uncurry, mem_sparseCone_iff]

/-- Additive decomposition of the full coordinate $\ell_1$ norm of an uncurried function. -/
theorem vecL1Norm_uncurry {κ ι : Type*} [Fintype κ] [Fintype ι] (U : κ → ι → ℝ) :
    vecL1Norm (Function.uncurry U) = ∑ k : κ, vecL1Norm (U k) := by
  rw [vecL1Norm_def, Fintype.sum_prod_type]; rfl

/-- Additive decomposition of the active-set $\ell_1$ seminorm over `piSupportOrderIso S`. -/
theorem vecL1NormOn_piSupportOrderIso {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (S : κ → Finset ι) (U : κ → ι → ℝ) :
    vecL1NormOn (piSupportOrderIso S) (Function.uncurry U) =
      ∑ k : κ, vecL1NormOn (S k) (U k) := by
  rw [vecL1NormOn_def, piSupportOrderIso_apply, flattenFinset_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_map, vecL1NormOn_def]; rfl
  · intro k₁ _ k₂ _ hk
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hk ?_
    rcases Finset.mem_map.mp hp₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨i₂, _, hEq⟩
    exact (Prod.mk.inj hEq).1.symm

/-- Additive decomposition of the complement $\ell_1$ seminorm outside `piSupportOrderIso S`. -/
theorem vecL1NormCompl_piSupportOrderIso {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (S : κ → Finset ι) (U : κ → ι → ℝ) :
    vecL1NormCompl (piSupportOrderIso S) (Function.uncurry U) =
      ∑ k : κ, vecL1NormCompl (S k) (U k) := by
  rw [vecL1NormCompl_def, vecL1Norm_uncurry, vecL1NormOn_piSupportOrderIso,
    ← Finset.sum_sub_distrib]; rfl

/-- Product submodule on $\kappa \times \iota \to \mathbb{R}$ induced by a fiberwise family of
submodules $U : \kappa \to \mathrm{Submodule}\,\mathbb{R}\,(\iota \to \mathbb{R})$. -/
def piSubmodule {κ ι : Type*} (U : κ → Submodule ℝ (ι → ℝ)) : Submodule ℝ (κ × ι → ℝ) where
  carrier := {h | ∀ k, (fun i ↦ h (k, i)) ∈ U k}
  zero_mem' k := (U k).zero_mem
  add_mem' ha hb k := (U k).add_mem (ha k) (hb k)
  smul_mem' c _ ha k := (U k).smul_mem c (ha k)

/-- Membership characterization for `PaperLib.Optimization.piSubmodule`. -/
@[grind =]
lemma mem_piSubmodule_iff {κ ι : Type*} {U : κ → Submodule ℝ (ι → ℝ)} {h : κ × ι → ℝ} :
    h ∈ piSubmodule U ↔ ∀ k, (fun i ↦ h (k, i)) ∈ U k := Iff.rfl

end ProductComplex

/-! ### 4. Generalized nullspace property and nullspace constant -/

section NullspaceProperty

private lemma continuous_vecL1NormOn_subtype {ι : Type*} (U : Submodule ℝ (ι → ℝ))
    (S : Finset ι) : Continuous (fun h : U ↦ vecL1NormOn S h.1) := by
  classical
  simp_rw [vecL1NormOn_def]
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_abs.comp ((continuous_apply a).comp continuous_subtype_val)).add ih

variable {ι : Type*} [Fintype ι]

private lemma vecL1Norm_pos_of_ne_zero {h : ι → ℝ} (hne : h ≠ 0) : 0 < vecL1Norm h :=
  lt_of_le_of_ne (vecL1Norm_nonneg h)
    fun h0 ↦ hne (vecL1Norm_eq_zero_iff.mp h0.symm)

/-- Generalized nullspace property for a subspace $U \subseteq \mathbb{R}^\iota$ with respect to a
simplicial support complex $\Delta$: every nonzero $h \in U$ satisfies $\|h_S\|_1 < \|h_{S^c}\|_1$
for all $S \in \Delta$. -/
def HasGenNullspaceProp (U : Submodule ℝ (ι → ℝ)) (Δ : SimplicialSupportComplex ι) : Prop :=
  ∀ h ∈ U, h ≠ 0 → ∀ S ∈ Δ, vecL1NormOn S h < vecL1NormCompl S h

/-- Definitional unfolding of `PaperLib.Optimization.HasGenNullspaceProp`. -/
lemma hasGenNullspaceProp_def (U : Submodule ℝ (ι → ℝ)) (Δ : SimplicialSupportComplex ι) :
    HasGenNullspaceProp U Δ =
      (∀ h ∈ U, h ≠ 0 → ∀ S ∈ Δ, vecL1NormOn S h < vecL1NormCompl S h) := by rfl

/-- Characterization of `PaperLib.Optimization.HasGenNullspaceProp`. -/
@[grind =]
lemma hasGenNullspaceProp_iff {U : Submodule ℝ (ι → ℝ)} {Δ : SimplicialSupportComplex ι} :
    HasGenNullspaceProp U Δ ↔
      ∀ h ∈ U, h ≠ 0 → ∀ S ∈ Δ, vecL1NormOn S h < vecL1NormCompl S h := Iff.rfl

/-- The trivial subspace $\bot$ satisfies the generalized nullspace property for every complex. -/
lemma hasGenNullspaceProp_bot (Δ : SimplicialSupportComplex ι) :
    HasGenNullspaceProp ⊥ Δ :=
  fun _ hh hne ↦ (hne ((Submodule.mem_bot ℝ).mp hh)).elim

/-- Antitonicity of `PaperLib.Optimization.HasGenNullspaceProp` in the subspace $U$. -/
lemma HasGenNullspaceProp.anti_subspace {U₁ U₂ : Submodule ℝ (ι → ℝ)}
    {Δ : SimplicialSupportComplex ι} (hU : U₁ ≤ U₂) (h : HasGenNullspaceProp U₂ Δ) :
    HasGenNullspaceProp U₁ Δ :=
  fun _ hh hne S hS ↦ h _ (hU hh) hne S hS

/-- Antitonicity of `PaperLib.Optimization.HasGenNullspaceProp` in the support complex $\Delta$. -/
lemma HasGenNullspaceProp.anti_complex {U : Submodule ℝ (ι → ℝ)}
    {Δ₁ Δ₂ : SimplicialSupportComplex ι} (hΔ : Δ₁ ≤ Δ₂) (h : HasGenNullspaceProp U Δ₂) :
    HasGenNullspaceProp U Δ₁ :=
  fun _ hh hne S hS ↦ h _ hh hne S (hΔ hS)

/-- The generalized nullspace constant
$\alpha(U, \Delta) = \sup \{ \|h_S\|_1 / \|h\|_1 : S \in \Delta,\; h \in U \setminus \{0\} \}$. -/
noncomputable def nullspaceConstant (U : Submodule ℝ (ι → ℝ))
    (Δ : SimplicialSupportComplex ι) : ℝ :=
  sSup { r : ℝ | ∃ S ∈ Δ, ∃ h ∈ U, h ≠ 0 ∧
    r = vecL1NormOn S h / vecL1Norm h }

/-- Definitional unfolding of `PaperLib.Optimization.nullspaceConstant`. -/
lemma nullspaceConstant_def (U : Submodule ℝ (ι → ℝ)) (Δ : SimplicialSupportComplex ι) :
    nullspaceConstant U Δ =
      sSup { r : ℝ | ∃ S ∈ Δ, ∃ h ∈ U, h ≠ 0 ∧
        r = vecL1NormOn S h / vecL1Norm h } := by rfl

private lemma bddAbove_nullspaceConstant_set (U : Submodule ℝ (ι → ℝ))
    (Δ : SimplicialSupportComplex ι) :
    BddAbove { r : ℝ | ∃ S ∈ Δ, ∃ h ∈ U, h ≠ 0 ∧
      r = vecL1NormOn S h / vecL1Norm h } := by
  refine ⟨1, ?_⟩
  rintro r ⟨S, _, h, _, hne, rfl⟩
  exact (div_le_one (vecL1Norm_pos_of_ne_zero hne)).mpr (vecL1NormOn_le_vecL1Norm S h)

private lemma nullspaceConstant_set_nonempty_of_ne_bot {U : Submodule ℝ (ι → ℝ)}
    (hU : U ≠ ⊥) (Δ : SimplicialSupportComplex ι) :
    { r : ℝ | ∃ S ∈ Δ, ∃ h ∈ U, h ≠ 0 ∧
      r = vecL1NormOn S h / vecL1Norm h }.Nonempty := by
  obtain ⟨h, hh, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  exact ⟨0, ∅, Δ.empty_mem, h, hh, hne, by simp⟩

/-- The nullspace constant of the trivial subspace $\bot$ is zero. -/
@[simp]
theorem nullspaceConstant_bot (Δ : SimplicialSupportComplex ι) :
    nullspaceConstant ⊥ Δ = 0 := by
  have hemp : { r : ℝ | ∃ S ∈ Δ, ∃ h ∈ (⊥ : Submodule ℝ (ι → ℝ)), h ≠ 0 ∧
      r = vecL1NormOn S h / vecL1Norm h } = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun _ _ _ hh hne _ ↦ hne ((Submodule.mem_bot ℝ).mp hh)
  rw [nullspaceConstant_def, hemp, Real.sSup_empty]

/-- The generalized nullspace constant is always nonnegative. -/
theorem nullspaceConstant_nonneg (U : Submodule ℝ (ι → ℝ)) (Δ : SimplicialSupportComplex ι) :
    0 ≤ nullspaceConstant U Δ := by
  by_cases hU : U = ⊥
  · subst hU; simp
  · obtain ⟨h, hh, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    exact le_csSup (bddAbove_nullspaceConstant_set U Δ) ⟨∅, Δ.empty_mem, h, hh, hne, by simp⟩

/-- The generalized nullspace constant is at most $1$. -/
theorem nullspaceConstant_le_one (U : Submodule ℝ (ι → ℝ)) (Δ : SimplicialSupportComplex ι) :
    nullspaceConstant U Δ ≤ 1 := by
  by_cases hU : U = ⊥
  · subst hU; simp
  · refine csSup_le (nullspaceConstant_set_nonempty_of_ne_bot hU Δ) ?_
    rintro r ⟨S, _, h, _, hne, rfl⟩
    exact (div_le_one (vecL1Norm_pos_of_ne_zero hne)).mpr (vecL1NormOn_le_vecL1Norm S h)

/-- Monotonicity of `PaperLib.Optimization.nullspaceConstant` in the subspace $U$. -/
theorem nullspaceConstant_mono_subspace {U₁ U₂ : Submodule ℝ (ι → ℝ)} (hU : U₁ ≤ U₂)
    (Δ : SimplicialSupportComplex ι) : nullspaceConstant U₁ Δ ≤ nullspaceConstant U₂ Δ := by
  by_cases h1 : U₁ = ⊥
  · subst h1; simpa using nullspaceConstant_nonneg U₂ Δ
  · refine csSup_le_csSup (bddAbove_nullspaceConstant_set U₂ Δ)
      (nullspaceConstant_set_nonempty_of_ne_bot h1 Δ) ?_
    rintro r ⟨S, hS, h, hh, hne, rfl⟩
    exact ⟨S, hS, h, hU hh, hne, rfl⟩

/-- Monotonicity of `PaperLib.Optimization.nullspaceConstant` in the support complex $\Delta$. -/
theorem nullspaceConstant_mono_complex (U : Submodule ℝ (ι → ℝ))
    {Δ₁ Δ₂ : SimplicialSupportComplex ι} (hΔ : Δ₁ ≤ Δ₂) :
    nullspaceConstant U Δ₁ ≤ nullspaceConstant U Δ₂ := by
  by_cases hU : U = ⊥
  · subst hU; simp
  · refine csSup_le_csSup (bddAbove_nullspaceConstant_set U Δ₂)
      (nullspaceConstant_set_nonempty_of_ne_bot hU Δ₁) ?_
    rintro r ⟨S, hS, h, hh, hne, rfl⟩
    exact ⟨S, hΔ hS, h, hh, hne, rfl⟩

/-- Every vector $h \in U$ and face $S \in \Delta$ satisfy
$\|h_S\|_1 \le \alpha(U, \Delta) \|h\|_1$. -/
theorem vecL1NormOn_le_nullspaceConstant_mul {U : Submodule ℝ (ι → ℝ)}
    {Δ : SimplicialSupportComplex ι} {h : ι → ℝ} (hh : h ∈ U) {S : Finset ι} (hS : S ∈ Δ) :
    vecL1NormOn S h ≤ nullspaceConstant U Δ * vecL1Norm h := by
  by_cases hne : h = 0
  · subst hne; simp
  · exact (div_le_iff₀ (vecL1Norm_pos_of_ne_zero hne)).mp
      (le_csSup (bddAbove_nullspaceConstant_set U Δ) ⟨S, hS, h, hh, hne, rfl⟩)

private lemma isCompact_unit_l1_sphere (U : Submodule ℝ (ι → ℝ)) :
    IsCompact {h : U | vecL1Norm h.1 = 1} := by
  have hcont : Continuous (fun h : U ↦ vecL1Norm h.1) := by
    simpa only [vecL1NormOn_univ] using continuous_vecL1NormOn_subtype U Finset.univ
  have hsub : {h : U | vecL1Norm h.1 = 1} ⊆ Metric.closedBall (0 : U) 1 := by
    intro h hh
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖h.1‖ ≤ 1
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← hh]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (h.1 j)) (Finset.mem_univ i)
  exact (isCompact_closedBall (0 : U) 1).of_isClosed_subset
    (isClosed_eq hcont continuous_const) hsub

private lemma nonempty_unit_l1_sphere {U : Submodule ℝ (ι → ℝ)} (hU : U ≠ ⊥) :
    {h : U | vecL1Norm h.1 = 1}.Nonempty := by
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have hpos := vecL1Norm_pos_of_ne_zero hne
  refine ⟨⟨(vecL1Norm u)⁻¹ • u, U.smul_mem _ hu⟩, ?_⟩
  change vecL1Norm ((vecL1Norm u)⁻¹ • u) = 1
  rw [vecL1Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- **Attainment of the generalized nullspace constant**: whenever $U \ne \bot$, there exist a
face $S \in \Delta$ and a unit-$\ell_1$ vector $h \in U$ ($\|h\|_1 = 1$) attaining
$\|h_S\|_1 = \alpha(U, \Delta)$. -/
theorem exists_unit_l1_eq_nullspaceConstant {U : Submodule ℝ (ι → ℝ)} (hU : U ≠ ⊥)
    (Δ : SimplicialSupportComplex ι) :
    ∃ S ∈ Δ, ∃ h ∈ U, vecL1Norm h = 1 ∧
      vecL1NormOn S h = nullspaceConstant U Δ := by
  classical
  let K : Set U := {h : U | vecL1Norm h.1 = 1}
  have hex : ∀ S : Finset ι, ∃ hS ∈ K, IsMaxOn (fun h : U ↦ vecL1NormOn S h.1) K hS :=
    fun S ↦ (isCompact_unit_l1_sphere U).exists_isMaxOn (nonempty_unit_l1_sphere hU)
      (continuous_vecL1NormOn_subtype U S).continuousOn
  let hMax : Finset ι → U := fun S ↦ Classical.choose (hex S)
  obtain ⟨S₀, hS₀F, hS₀_max⟩ := Finset.exists_max_image Δ.faces.toFinset
    (fun S ↦ vecL1NormOn S (hMax S).1) ⟨∅, Set.mem_toFinset.mpr Δ.empty_mem⟩
  have hS₀ : S₀ ∈ Δ := Set.mem_toFinset.mp hS₀F
  have hh₀_norm : vecL1Norm (hMax S₀).1 = 1 := (Classical.choose_spec (hex S₀)).1
  have hh₀_ne : (hMax S₀).1 ≠ 0 := fun h0 ↦ by
    rw [h0, vecL1Norm_zero] at hh₀_norm; exact zero_ne_one hh₀_norm
  refine ⟨S₀, hS₀, (hMax S₀).1, (hMax S₀).2, hh₀_norm, le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_nullspaceConstant_set U Δ)
      ⟨S₀, hS₀, (hMax S₀).1, (hMax S₀).2, hh₀_ne, by rw [hh₀_norm, div_one]⟩
  · refine csSup_le (nullspaceConstant_set_nonempty_of_ne_bot hU Δ) ?_
    rintro r ⟨S, hS, h, hh, hne, rfl⟩
    have hpos := vecL1Norm_pos_of_ne_zero hne
    let hn : U := ⟨(vecL1Norm h)⁻¹ • h, U.smul_mem _ hh⟩
    have hn_mem : hn ∈ K := by
      change vecL1Norm ((vecL1Norm h)⁻¹ • h) = 1
      rw [vecL1Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hdiv_eq : vecL1NormOn S h / vecL1Norm h = vecL1NormOn S hn.1 := by
      change vecL1NormOn S h / vecL1Norm h =
        vecL1NormOn S ((vecL1Norm h)⁻¹ • h)
      rw [vecL1NormOn_smul, abs_of_pos (inv_pos.mpr hpos), div_eq_inv_mul]
    rw [hdiv_eq]
    exact ((Classical.choose_spec (hex S)).2 hn_mem).trans (hS₀_max S (Set.mem_toFinset.mpr hS))

/-- **Unconditional characterization of the generalized nullspace property**: a subspace
$U \subseteq \mathbb{R}^\iota$ satisfies `HasGenNullspaceProp U Δ` if and only if its generalized
nullspace constant satisfies $\alpha(U, \Delta) < 1 / 2$. -/
theorem hasGenNullspaceProp_iff_nullspaceConstant_lt (U : Submodule ℝ (ι → ℝ))
    (Δ : SimplicialSupportComplex ι) :
    HasGenNullspaceProp U Δ ↔ nullspaceConstant U Δ < 1 / 2 := by
  by_cases hU : U = ⊥
  · subst hU
    simp only [hasGenNullspaceProp_bot, nullspaceConstant_bot, true_iff]
    norm_num
  · refine ⟨fun hNSP ↦ ?_, fun hlt h hh hne S hS ↦ ?_⟩
    · obtain ⟨S, hS, h, hh, hnorm, heq⟩ := exists_unit_l1_eq_nullspaceConstant hU Δ
      have hne : h ≠ 0 := fun h0 ↦ by
        rw [h0, vecL1Norm_zero] at hnorm; exact zero_ne_one hnorm
      have hlt_compl := hNSP h hh hne S hS
      have hsum := vecL1NormOn_add_vecL1NormCompl S h
      rw [hnorm] at hsum
      linarith
    · have hlt_half : vecL1NormOn S h < (1 / 2) * vecL1Norm h :=
        (vecL1NormOn_le_nullspaceConstant_mul hh hS).trans_lt
          (mul_lt_mul_of_pos_right hlt (vecL1Norm_pos_of_ne_zero hne))
      linarith [vecL1NormOn_add_vecL1NormCompl S h]

/-- Product-complex characterization of the generalized nullspace property: a fiberwise product
subspace satisfies `HasGenNullspaceProp` on `piSupportComplex Δ` if and only if each fiber
subspace satisfies `HasGenNullspaceProp` on `Δ`. -/
theorem hasGenNullspaceProp_piSubmodule_iff {κ : Type*} [Fintype κ]
    (U : κ → Submodule ℝ (ι → ℝ)) (Δ : SimplicialSupportComplex ι) :
    HasGenNullspaceProp (piSubmodule U) (piSupportComplex Δ) ↔
      ∀ k, HasGenNullspaceProp (U k) Δ := by
  classical
  refine ⟨fun hProd k₀ h₀ hh₀ hne₀ S₀ hS₀ ↦ ?_, fun hFib h hh hne T hT ↦ ?_⟩
  · let H : κ → ι → ℝ := fun k ↦ if k = k₀ then h₀ else 0
    let S : κ → Finset ι := fun k ↦ if k = k₀ then S₀ else ∅
    have hH_mem : Function.uncurry H ∈ piSubmodule U := by
      intro k; change H k ∈ U k; dsimp only [H]
      split_ifs with hk; · subst hk; exact hh₀
      · exact (U k).zero_mem
    have hH_ne : Function.uncurry H ≠ 0 := fun h0 ↦ hne₀ <| funext fun i ↦ by
      simpa [H] using congrFun h0 (k₀, i)
    have hS_mem : piSupportOrderIso S ∈ piSupportComplex Δ := by
      rw [piSupportOrderIso_mem_piSupportComplex_iff, mem_tupleSupportFaces_iff]
      intro k; dsimp only [S]
      split_ifs with hk; · subst hk; exact hS₀
      · exact Δ.empty_mem
    have hlt := hProd (Function.uncurry H) hH_mem hH_ne (piSupportOrderIso S) hS_mem
    rw [vecL1NormOn_piSupportOrderIso, vecL1NormCompl_piSupportOrderIso] at hlt
    have hsum_on : ∑ k : κ, vecL1NormOn (S k) (H k) = vecL1NormOn S₀ h₀ := by
      rw [Finset.sum_eq_single k₀]
      · simp [S, H]
      · intro k _ hk; simp [S, H, hk]
      · intro hk; exact (hk (Finset.mem_univ k₀)).elim
    have hsum_compl : ∑ k : κ, vecL1NormCompl (S k) (H k) =
        vecL1NormCompl S₀ h₀ := by
      rw [Finset.sum_eq_single k₀]
      · simp [S, H]
      · intro k _ hk; simp [S, H, hk]
      · intro hk; exact (hk (Finset.mem_univ k₀)).elim
    rwa [hsum_on, hsum_compl] at hlt
  · have hT_eq : piSupportOrderIso (piSupportOrderIso.symm T) = T :=
      piSupportOrderIso.apply_symm_apply T
    let S : κ → Finset ι := piSupportOrderIso.symm T
    have hS : ∀ k, S k ∈ Δ := fun k ↦ (mem_piSupportComplex_iff.mp hT) k
    let H : κ → ι → ℝ := Function.curry h
    have hH_ne : ∃ k₀, H k₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne <| funext fun ⟨k, i⟩ ↦ congrFun (hall k) i
    obtain ⟨k₀, hk₀⟩ := hH_ne
    rw [← hT_eq, ← Function.uncurry_curry h, vecL1NormOn_piSupportOrderIso,
      vecL1NormCompl_piSupportOrderIso]
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · change vecL1NormOn (S k) (H k) ≤ vecL1NormCompl (S k) (H k)
      by_cases hk : H k = 0
      · rw [hk, vecL1NormOn_zero, vecL1NormCompl_zero]
      · exact (hFib k (H k) (hh k) hk (S k) (hS k)).le
    · exact hFib k₀ (H k₀) (hh k₀) hk₀ (S k₀) (hS k₀)

end NullspaceProperty

end PaperLib.Optimization

namespace PaperLib.Matrix

section MatrixNullspaceProperty

variable {m ι : Type*} [Fintype ι]

/-- Generalized nullspace property for a measurement matrix $\Theta \in \mathbb{R}^{m \times \iota}$
with respect to a simplicial support complex $\Delta$: `PaperLib.Optimization.HasGenNullspaceProp`
applied to $\ker(\Theta)$. -/
def HasGenNullspaceProp (Θ : Matrix m ι ℝ) (Δ : Optimization.SimplicialSupportComplex ι) :
    Prop :=
  Optimization.HasGenNullspaceProp (LinearMap.ker Θ.mulVecLin) Δ

/-- Definitional unfolding of `PaperLib.Matrix.HasGenNullspaceProp`. -/
lemma hasGenNullspaceProp_def (Θ : Matrix m ι ℝ)
    (Δ : Optimization.SimplicialSupportComplex ι) :
    HasGenNullspaceProp Θ Δ =
      Optimization.HasGenNullspaceProp (LinearMap.ker Θ.mulVecLin) Δ := by rfl

/-- Characterization of `PaperLib.Matrix.HasGenNullspaceProp`. -/
@[simp, grind =]
lemma hasGenNullspaceProp_iff {Θ : Matrix m ι ℝ} {Δ : Optimization.SimplicialSupportComplex ι} :
    HasGenNullspaceProp Θ Δ ↔
      Optimization.HasGenNullspaceProp (LinearMap.ker Θ.mulVecLin) Δ := Iff.rfl

/-- Elementary vector characterization of `PaperLib.Matrix.HasGenNullspaceProp` in terms of
`Θ.mulVec`. -/
lemma hasGenNullspaceProp_iff_forall_mulVec_eq_zero {Θ : Matrix m ι ℝ}
    {Δ : Optimization.SimplicialSupportComplex ι} :
    HasGenNullspaceProp Θ Δ ↔
      ∀ h : ι → ℝ, Θ.mulVec h = 0 → h ≠ 0 →
        ∀ S ∈ Δ, vecL1NormOn S h < vecL1NormCompl S h := by
  simp [HasGenNullspaceProp, Optimization.HasGenNullspaceProp, LinearMap.mem_ker]

/-- Classical $s$-sparse nullspace property of a matrix $\Theta \in \mathbb{R}^{m \times \iota}$:
every nonzero $h \in \ker(\Theta)$ satisfies $\|h_S\|_1 < \|h_{S^c}\|_1$ whenever $|S| \le s$. -/
def HasNullspaceProp (Θ : Matrix m ι ℝ) (s : ℕ) : Prop :=
  HasGenNullspaceProp Θ (Optimization.cardSupportComplex ι s)

/-- Definitional unfolding of `PaperLib.Matrix.HasNullspaceProp`. -/
lemma hasNullspaceProp_def (Θ : Matrix m ι ℝ) (s : ℕ) :
    HasNullspaceProp Θ s = HasGenNullspaceProp Θ (Optimization.cardSupportComplex ι s) := by rfl

/-- Characterization of `PaperLib.Matrix.HasNullspaceProp`. -/
@[simp, grind =]
lemma hasNullspaceProp_iff {Θ : Matrix m ι ℝ} {s : ℕ} :
    HasNullspaceProp Θ s ↔ HasGenNullspaceProp Θ (Optimization.cardSupportComplex ι s) := Iff.rfl

/-- Elementary vector characterization of `PaperLib.Matrix.HasNullspaceProp` in terms of
`Θ.mulVec`. -/
lemma hasNullspaceProp_iff_forall_mulVec_eq_zero {Θ : Matrix m ι ℝ} {s : ℕ} :
    HasNullspaceProp Θ s ↔
      ∀ h : ι → ℝ, Θ.mulVec h = 0 → h ≠ 0 →
        ∀ S : Finset ι, S.card ≤ s → vecL1NormOn S h < vecL1NormCompl S h := by
  rw [hasNullspaceProp_iff, hasGenNullspaceProp_iff_forall_mulVec_eq_zero]; rfl

/-- Monotonicity of `PaperLib.Matrix.HasNullspaceProp` in the sparsity order $s$. -/
lemma HasNullspaceProp.mono {Θ : Matrix m ι ℝ} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (h : HasNullspaceProp Θ s₂) : HasNullspaceProp Θ s₁ :=
  Optimization.HasGenNullspaceProp.anti_complex (Optimization.cardSupportComplex_mono hs) h

/-- Generalized nullspace constant $\alpha(\Theta, \Delta) := \alpha(\ker(\Theta), \Delta)$ of a
matrix $\Theta \in \mathbb{R}^{m \times \iota}$ relative to $\Delta$. -/
noncomputable def nullspaceConstant (Θ : Matrix m ι ℝ)
    (Δ : Optimization.SimplicialSupportComplex ι) : ℝ :=
  Optimization.nullspaceConstant (LinearMap.ker Θ.mulVecLin) Δ

/-- Definitional unfolding of `PaperLib.Matrix.nullspaceConstant`. -/
lemma nullspaceConstant_def (Θ : Matrix m ι ℝ) (Δ : Optimization.SimplicialSupportComplex ι) :
    nullspaceConstant Θ Δ = Optimization.nullspaceConstant (LinearMap.ker Θ.mulVecLin) Δ := by rfl

/-- The matrix nullspace constant is nonnegative. -/
lemma nullspaceConstant_nonneg (Θ : Matrix m ι ℝ) (Δ : Optimization.SimplicialSupportComplex ι) :
    0 ≤ nullspaceConstant Θ Δ :=
  Optimization.nullspaceConstant_nonneg _ Δ

/-- The matrix nullspace constant is at most $1$. -/
lemma nullspaceConstant_le_one (Θ : Matrix m ι ℝ) (Δ : Optimization.SimplicialSupportComplex ι) :
    nullspaceConstant Θ Δ ≤ 1 :=
  Optimization.nullspaceConstant_le_one _ Δ

/-- Unconditional characterization of `PaperLib.Matrix.HasGenNullspaceProp` via
$\alpha(\Theta, \Delta) < 1 / 2$. -/
theorem hasGenNullspaceProp_iff_nullspaceConstant_lt (Θ : Matrix m ι ℝ)
    (Δ : Optimization.SimplicialSupportComplex ι) :
    HasGenNullspaceProp Θ Δ ↔ nullspaceConstant Θ Δ < 1 / 2 :=
  Optimization.hasGenNullspaceProp_iff_nullspaceConstant_lt _ Δ

end MatrixNullspaceProperty

end PaperLib.Matrix

namespace PaperLib.Optimization

/-! ### 5. Basis Pursuit unique recovery and $\Delta$-injectivity -/

section BasisPursuitAndInjectivity

variable {m ι : Type*}

/-- Exact Basis Pursuit ($\ell_1$ minimization) unique recovery over `sparseCone Δ`: for every
$x^* \in \mathrm{sparseCone}(\Delta)$, every distinct $x \in \mathbb{R}^\iota$ with
$\Theta x = \Theta x^*$ satisfies $\|x^*\|_1 < \|x\|_1$. -/
def IsBasisPursuitUnique [Fintype ι] (Θ : Matrix m ι ℝ) (Δ : SimplicialSupportComplex ι) :
    Prop :=
  ∀ xStar ∈ sparseCone Δ, ∀ x : ι → ℝ,
    Θ.mulVec x = Θ.mulVec xStar → x ≠ xStar → vecL1Norm xStar < vecL1Norm x

/-- Definitional unfolding of `PaperLib.Optimization.IsBasisPursuitUnique`. -/
lemma isBasisPursuitUnique_def [Fintype ι] (Θ : Matrix m ι ℝ) (Δ : SimplicialSupportComplex ι) :
    IsBasisPursuitUnique Θ Δ =
      (∀ xStar ∈ sparseCone Δ, ∀ x : ι → ℝ,
        Θ.mulVec x = Θ.mulVec xStar → x ≠ xStar →
          vecL1Norm xStar < vecL1Norm x) := by rfl

/-- Characterization of `PaperLib.Optimization.IsBasisPursuitUnique`. -/
@[grind =]
lemma isBasisPursuitUnique_iff [Fintype ι] {Θ : Matrix m ι ℝ} {Δ : SimplicialSupportComplex ι} :
    IsBasisPursuitUnique Θ Δ ↔
      ∀ xStar ∈ sparseCone Δ, ∀ x : ι → ℝ,
        Θ.mulVec x = Θ.mulVec xStar → x ≠ xStar →
          vecL1Norm xStar < vecL1Norm x := Iff.rfl

/-- **Fundamental theorem of Basis Pursuit recovery**: a measurement matrix $\Theta$ uniquely
recovers every vector in `sparseCone Δ` via $\ell_1$ minimization if and only if $\Theta$
satisfies the generalized nullspace property `PaperLib.Matrix.HasGenNullspaceProp Θ Δ`. -/
theorem isBasisPursuitUnique_iff_hasGenNullspaceProp [Fintype ι] (Θ : Matrix m ι ℝ)
    (Δ : SimplicialSupportComplex ι) :
    IsBasisPursuitUnique Θ Δ ↔ PaperLib.Matrix.HasGenNullspaceProp Θ Δ := by
  classical
  rw [isBasisPursuitUnique_iff, PaperLib.Matrix.hasGenNullspaceProp_iff_forall_mulVec_eq_zero]
  refine ⟨fun hBP h hmul hne S hS ↦ ?_, fun hNSP xStar hxStar x hmul hne ↦ ?_⟩
  · let xStar : ι → ℝ := Matrix.vecRestrict S (-h)
    let x : ι → ℝ := xStar + h
    have hxStar_mem : xStar ∈ sparseCone Δ := by
      refine Δ.down_closed hS fun j hj ↦ ?_
      rw [Matrix.mem_sparseSupport_iff] at hj
      by_contra hjS
      exact hj (by simp [xStar, hjS])
    have hlt := hBP xStar hxStar_mem x (by simp [x, Matrix.mulVec_add, hmul])
      (fun heq ↦ hne (add_eq_left.mp heq))
    have hnorm_star : vecL1Norm xStar = vecL1NormOn S h := by
      rw [Matrix.vecL1Norm_vecRestrict, vecL1NormOn_neg]
    have hnorm_x : vecL1Norm x = vecL1NormCompl S h := by
      have hx_eq : x = h - Matrix.vecRestrict S h := by
        simp only [x, xStar, Matrix.vecRestrict_neg]; abel
      rw [hx_eq, Matrix.vecL1Norm_sub_vecRestrict]
    rwa [hnorm_star, hnorm_x] at hlt
  · set S : Finset ι := Matrix.sparseSupport xStar
    have hsupp : ∀ j ∉ S, xStar j = 0 := fun j hj ↦ by
      by_contra h0; exact hj (Matrix.mem_sparseSupport_iff.mpr h0)
    have hnsp := hNSP (x - xStar) (by rw [Matrix.mulVec_sub, hmul, sub_self])
      (sub_ne_zero.mpr hne) S hxStar
    have hstar_on : vecL1Norm xStar = vecL1NormOn S xStar :=
      vecL1Norm_eq_vecL1NormOn_of_support_subset hsupp
    have hcompl_eq : vecL1NormCompl S x = vecL1NormCompl S (x - xStar) :=
      (vecL1NormCompl_sub_eq_of_support_subset hsupp).symm
    have hrev : vecL1NormOn S xStar - vecL1NormOn S x ≤
        vecL1NormOn S (x - xStar) := by
      have hsub := vecL1NormOn_sub_le S xStar x
      rwa [show xStar - x = -(x - xStar) by abel, vecL1NormOn_neg] at hsub
    linarith [vecL1NormOn_add_vecL1NormCompl S x]

/-- Characterization of `PaperLib.Optimization.IsBasisPursuitUnique` via unique global $\ell_1$
minimizer sets on affine fibers $\{x : \Theta x = \Theta x^*\}$. -/
theorem isBasisPursuitUnique_iff_unique_argmin [Fintype ι] (Θ : Matrix m ι ℝ)
    (Δ : SimplicialSupportComplex ι) :
    IsBasisPursuitUnique Θ Δ ↔
      ∀ xStar ∈ sparseCone Δ,
        {x ∈ {z : ι → ℝ | Θ.mulVec z = Θ.mulVec xStar} |
          IsMinOn vecL1Norm {z : ι → ℝ | Θ.mulVec z = Θ.mulVec xStar} x} = {xStar} := by
  refine ⟨fun hBP xStar hxStar ↦ ?_, fun hmin xStar hxStar x hx hne ↦ ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx_eq, hmin_x⟩ ↦ ?_, fun hx_eq ↦ ?_⟩
    · by_contra hne
      have hlt := hBP xStar hxStar x hx_eq hne
      have hle : vecL1Norm x ≤ vecL1Norm xStar := hmin_x rfl
      linarith
    · rw [hx_eq]
      refine ⟨rfl, fun z hz ↦ ?_⟩
      change vecL1Norm xStar ≤ vecL1Norm z
      by_cases hzx : z = xStar
      · rw [hzx]
      · exact (hBP xStar hxStar z hz hzx).le
  · have hmem_star : xStar ∈
        {x ∈ {z : ι → ℝ | Θ.mulVec z = Θ.mulVec xStar} |
          IsMinOn vecL1Norm {z : ι → ℝ | Θ.mulVec z = Θ.mulVec xStar} x} := by
      rw [hmin xStar hxStar]; exact Set.mem_singleton xStar
    have hmin_star : IsMinOn vecL1Norm
        {z : ι → ℝ | Θ.mulVec z = Θ.mulVec xStar} xStar :=
      (Set.mem_sep_iff.mp hmem_star).2
    refine lt_of_le_of_ne (hmin_star hx) fun heq ↦ hne ?_
    have hmem_x : x ∈
        {x ∈ {z : ι → ℝ | Θ.mulVec z = Θ.mulVec xStar} |
          IsMinOn vecL1Norm {z : ι → ℝ | Θ.mulVec z = Θ.mulVec xStar} x} :=
      ⟨hx, fun z hz ↦ heq ▸ hmin_star hz⟩
    rw [hmin xStar hxStar] at hmem_x
    exact Set.mem_singleton_iff.mp hmem_x

/-- Restriction of a matrix $\Theta \in \mathbb{R}^{m \times \iota}$ to the columns indexed by a
finset $T \subseteq \iota$. -/
def colSubmatrix (Θ : Matrix m ι ℝ) (T : Finset ι) : Matrix m ↥T ℝ :=
  Θ.submatrix id Subtype.val

/-- Definitional unfolding of `PaperLib.Optimization.colSubmatrix`. -/
lemma colSubmatrix_def (Θ : Matrix m ι ℝ) (T : Finset ι) :
    colSubmatrix Θ T = Θ.submatrix id Subtype.val := by rfl

/-- Entrywise evaluation of `PaperLib.Optimization.colSubmatrix`. -/
@[simp, grind =]
lemma colSubmatrix_apply (Θ : Matrix m ι ℝ) (T : Finset ι) (i : m) (j : ↥T) :
    colSubmatrix Θ T i j = Θ i j.1 := by rfl

/-- $\Delta$-injectivity of a measurement matrix $\Theta \in \mathbb{R}^{m \times \iota}$: $\Theta$
is injective on `sparseCone Δ`. -/
def IsDeltaInjective [Fintype ι] (Θ : Matrix m ι ℝ) (Δ : SimplicialSupportComplex ι) : Prop :=
  ∀ x ∈ sparseCone Δ, ∀ x' ∈ sparseCone Δ, Θ.mulVec x = Θ.mulVec x' → x = x'

/-- Definitional unfolding of `PaperLib.Optimization.IsDeltaInjective`. -/
lemma isDeltaInjective_def [Fintype ι] (Θ : Matrix m ι ℝ) (Δ : SimplicialSupportComplex ι) :
    IsDeltaInjective Θ Δ =
      (∀ x ∈ sparseCone Δ, ∀ x' ∈ sparseCone Δ, Θ.mulVec x = Θ.mulVec x' → x = x') := by rfl

/-- Characterization of `PaperLib.Optimization.IsDeltaInjective`. -/
@[grind =]
lemma isDeltaInjective_iff [Fintype ι] {Θ : Matrix m ι ℝ}
    {Δ : SimplicialSupportComplex ι} :
    IsDeltaInjective Θ Δ ↔
      ∀ x ∈ sparseCone Δ, ∀ x' ∈ sparseCone Δ, Θ.mulVec x = Θ.mulVec x' → x = x' := Iff.rfl

/-- Unique Basis Pursuit recovery implies $\Delta$-injectivity. -/
theorem IsBasisPursuitUnique.isDeltaInjective [Fintype ι] {Θ : Matrix m ι ℝ}
    {Δ : SimplicialSupportComplex ι} (hBP : IsBasisPursuitUnique Θ Δ) :
    IsDeltaInjective Θ Δ := by
  intro x hx x' hx' hmul
  by_contra hne
  exact lt_asymm (hBP x hx x' hmul.symm (Ne.symm hne)) (hBP x' hx' x hmul hne)

/-- The generalized nullspace property implies $\Delta$-injectivity. -/
theorem isDeltaInjective_of_hasGenNullspaceProp [Fintype ι] {Θ : Matrix m ι ℝ}
    {Δ : SimplicialSupportComplex ι} (hNSP : PaperLib.Matrix.HasGenNullspaceProp Θ Δ) :
    IsDeltaInjective Θ Δ :=
  ((isBasisPursuitUnique_iff_hasGenNullspaceProp Θ Δ).mpr hNSP).isDeltaInjective

private noncomputable def extendByZero [DecidableEq ι] (T : Finset ι) (v : ↥T → ℝ) : ι → ℝ :=
  fun j ↦ if hj : j ∈ T then v ⟨j, hj⟩ else 0

private lemma mulVec_extendByZero [Fintype ι] [DecidableEq ι] (Θ : Matrix m ι ℝ) (T : Finset ι)
    (v : ↥T → ℝ) : Θ.mulVec (extendByZero T v) = (colSubmatrix Θ T).mulVec v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, extendByZero]
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj ↦ by simp [hj])]
  rw [← Finset.sum_coe_sort T (fun j ↦ Θ i j * if hj : j ∈ T then v ⟨j, hj⟩ else 0)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma extendByZero_eq_zero_iff [DecidableEq ι] {T : Finset ι} {v : ↥T → ℝ} :
    extendByZero T v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ funext fun j ↦ by simp [extendByZero, h]⟩
  simpa [extendByZero, j.2] using congrFun h j.1

/-- **Kernel characterization of $\Delta$-injectivity**: $\Theta$ is injective on `sparseCone Δ`
if and only if every column submatrix $\Theta_{S \cup S'}$ indexed by the union of two faces
$S, S' \in \Delta$ has trivial kernel. -/
theorem isDeltaInjective_iff_ker_colSubmatrix [Fintype ι] [DecidableEq ι] (Θ : Matrix m ι ℝ)
    (Δ : SimplicialSupportComplex ι) :
    IsDeltaInjective Θ Δ ↔
      ∀ S ∈ Δ, ∀ S' ∈ Δ, LinearMap.ker (colSubmatrix Θ (S ∪ S')).mulVecLin = ⊥ := by
  refine ⟨fun hInj S hS S' hS' ↦ ?_, fun hker x hx x' hx' hmul ↦ ?_⟩
  · rw [Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    let v₁ : ι → ℝ := fun j ↦ if hj : j ∈ S then v ⟨j, Finset.mem_union_left S' hj⟩ else 0
    let v₂ : ι → ℝ := fun j ↦
      if hj : j ∈ S' \ S then -v ⟨j, Finset.mem_union_right S (Finset.sdiff_subset hj)⟩ else 0
    have hv₁_mem : v₁ ∈ sparseCone Δ := by
      refine Δ.down_closed hS fun j hj ↦ ?_
      by_contra hjS
      exact (Matrix.mem_sparseSupport_iff.mp hj)
        (dite_eq_right_iff.mpr fun h ↦ (hjS h).elim)
    have hv₂_mem : v₂ ∈ sparseCone Δ := by
      refine Δ.down_closed hS' fun j hj ↦ ?_
      by_contra hjS'
      exact (Matrix.mem_sparseSupport_iff.mp hj)
        (dite_eq_right_iff.mpr fun h ↦ (hjS' (Finset.sdiff_subset h)).elim)
    have hdiff : v₁ - v₂ = extendByZero (S ∪ S') v := by
      ext j
      simp only [Pi.sub_apply]
      by_cases hjS : j ∈ S
      · have hjU : j ∈ S ∪ S' := Finset.mem_union_left S' hjS
        have h1 : v₁ j = v ⟨j, hjU⟩ := by simp only [v₁, hjS, ↓reduceDIte]
        have h2 : v₂ j = 0 :=
          dite_eq_right fun h ↦ ((Finset.mem_sdiff.mp h).2 hjS).elim
        have h3 : extendByZero (S ∪ S') v j = v ⟨j, hjU⟩ := by
          simp only [extendByZero, hjU, ↓reduceDIte]
        rw [h1, h2, h3, sub_zero]
      · by_cases hjS' : j ∈ S'
        · have hjD : j ∈ S' \ S := Finset.mem_sdiff.mpr ⟨hjS', hjS⟩
          have hjU : j ∈ S ∪ S' := Finset.mem_union_right S hjS'
          have h1 : v₁ j = 0 := dite_eq_right fun h ↦ (hjS h).elim
          have h2 : v₂ j = -v ⟨j, hjU⟩ := by simp only [v₂, hjD, ↓reduceDIte]
          have h3 : extendByZero (S ∪ S') v j = v ⟨j, hjU⟩ := by
            simp only [extendByZero, hjU, ↓reduceDIte]
          rw [h1, h2, h3, zero_sub, neg_neg]
        · have h1 : v₁ j = 0 := dite_eq_right fun h ↦ (hjS h).elim
          have h2 : v₂ j = 0 :=
            dite_eq_right fun h ↦ (hjS' (Finset.sdiff_subset h)).elim
          have h3 : extendByZero (S ∪ S') v j = 0 :=
            dite_eq_right fun h ↦ (Finset.notMem_union.mpr ⟨hjS, hjS'⟩ h).elim
          rw [h1, h2, h3, sub_zero]
    have hmul_eq : Θ.mulVec v₁ = Θ.mulVec v₂ := by
      rw [← sub_eq_zero, ← Matrix.mulVec_sub, hdiff, mulVec_extendByZero, hv]
    rw [← extendByZero_eq_zero_iff, ← hdiff, hInj v₁ hv₁_mem v₂ hv₂_mem hmul_eq, sub_self]
  · set S : Finset ι := Matrix.sparseSupport x
    set S' : Finset ι := Matrix.sparseSupport x'
    have hsub : ∀ j ∉ S ∪ S', (x - x') j = 0 := by
      intro j hj
      rw [Finset.mem_union, not_or] at hj
      have hx0 : x j = 0 := by
        by_contra h0; exact hj.1 (Matrix.mem_sparseSupport_iff.mpr h0)
      have hx'0 : x' j = 0 := by
        by_contra h0; exact hj.2 (Matrix.mem_sparseSupport_iff.mpr h0)
      simp [hx0, hx'0]
    let d : ↥(S ∪ S') → ℝ := fun j ↦ (x - x') j.1
    have hd_ext : extendByZero (S ∪ S') d = x - x' := by
      ext j
      by_cases hj : j ∈ S ∪ S'
      · simp [extendByZero, d, hj]
      · simp [extendByZero, hj, hsub j hj]
    have hd_ker : (colSubmatrix Θ (S ∪ S')).mulVec d = 0 := by
      rw [← mulVec_extendByZero, hd_ext, Matrix.mulVec_sub, hmul, sub_self]
    have hd0 : d = 0 := (Matrix.ker_mulVecLin_eq_bot_iff.mp (hker S hx S' hx')) d hd_ker
    have h0 : x - x' = 0 := by
      rw [← hd_ext, extendByZero_eq_zero_iff]
      exact hd0
    exact sub_eq_zero.mp h0

end BasisPursuitAndInjectivity

end PaperLib.Optimization

namespace PaperLib.Matrix

/-! ### 6. Mutual coherence sufficient condition -/

section MutualCoherence

open _root_.Matrix (col_apply colEuclidean_apply mutualCoherence_le_iff vecL2Norm
  vecL2Norm_def vecL2Norm_eq_norm_toLp sq_vecL2Norm)

/-- Euclidean inner product of `Matrix.colEuclidean` columns equals coordinate `dotProduct`. -/
lemma inner_colEuclidean_eq_dotProduct {m ι : Type*} [Fintype m]
    (Θ : Matrix m ι ℝ) (i j : ι) :
    ⟪Θ.colEuclidean i, Θ.colEuclidean j⟫_ℝ = dotProduct (Θ.col i) (Θ.col j) := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simp [RCLike.inner_apply, colEuclidean_apply, col_apply, mul_comm]

/-- Euclidean norm of `Matrix.colEuclidean` equals `Matrix.vecL2Norm` of the matrix column. -/
lemma norm_colEuclidean_eq_vecL2Norm {m ι : Type*} [Fintype m]
    (Θ : Matrix m ι ℝ) (j : ι) :
    ‖Θ.colEuclidean j‖ = vecL2Norm (Θ.col j) :=
  (vecL2Norm_eq_norm_toLp (Θ.col j)).symm

/-- Off-diagonal normalized column inner-product bound in terms of `Matrix.mutualCoherence`. -/
theorem abs_dotProduct_col_div_le_mutualCoherence {m ι : Type*} [Fintype m]
    (Θ : Matrix m ι ℝ) {i j : ι} (hij : i ≠ j) :
    |dotProduct (Θ.col i) (Θ.col j)| /
      (vecL2Norm (Θ.col i) * vecL2Norm (Θ.col j)) ≤ Θ.mutualCoherence := by
  rw [← inner_colEuclidean_eq_dotProduct, ← norm_colEuclidean_eq_vecL2Norm,
    ← norm_colEuclidean_eq_vecL2Norm]
  exact (mutualCoherence_le_iff Θ Θ.mutualCoherence_nonneg).mp le_rfl i j hij

/-- Off-diagonal column inner-product bound in terms of `Matrix.mutualCoherence`. -/
theorem abs_dotProduct_col_le_mutualCoherence_mul {m ι : Type*} [Fintype m]
    (Θ : Matrix m ι ℝ) {i j : ι} (hij : i ≠ j) :
    |dotProduct (Θ.col i) (Θ.col j)| ≤
      Θ.mutualCoherence * (vecL2Norm (Θ.col i) * vecL2Norm (Θ.col j)) := by
  rw [← inner_colEuclidean_eq_dotProduct, ← norm_colEuclidean_eq_vecL2Norm,
    ← norm_colEuclidean_eq_vecL2Norm, ← mul_assoc]
  exact Θ.abs_inner_colEuclidean_le_mutualCoherence hij

private lemma dotProduct_col_mulVec {m ι : Type*} [Fintype m] [Fintype ι]
    (Θ : Matrix m ι ℝ) (i : ι) (h : ι → ℝ) :
    dotProduct (Θ.col i) (Θ.mulVec h) = ∑ j : ι, h j * dotProduct (Θ.col i) (Θ.col j) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.col_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Mutual coherence nullspace recovery criterion**: if $\Theta \in \mathbb{R}^{m \times \iota}$
has equal nonzero column norms $\|\Theta_j\|_2 = c > 0$ and mutual coherence
$\mu(\Theta) < \frac{1}{2s - 1}$ for some $s \ge 1$, then $\Theta$ satisfies `HasNullspaceProp s`.
-/
theorem hasNullspaceProp_of_mutualCoherence {m ι : Type*} [Fintype m] [Fintype ι]
    {Θ : Matrix m ι ℝ} {s : ℕ} {c : ℝ}
    (hs : 1 ≤ s) (hc : 0 < c) (hcol : ∀ j, vecL2Norm (Θ.col j) = c)
    (hcoh : Θ.mutualCoherence < 1 / (2 * (s : ℝ) - 1)) :
    HasNullspaceProp Θ s := by
  classical
  rw [hasNullspaceProp_iff_forall_mulVec_eq_zero]
  intro h hmul hne S hS
  set μ : ℝ := Θ.mutualCoherence
  have hμ0 : 0 ≤ μ := Θ.mutualCoherence_nonneg
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have hμ_lt : 2 * (s : ℝ) * μ < 1 + μ := by
    have h1 := (lt_div_iff₀ (by linarith : 0 < 2 * (s : ℝ) - 1)).mp hcoh
    linarith
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have hcoord : ∀ i : ι, (1 + μ) * |h i| ≤ μ * vecL1Norm h := by
    intro i
    have hdot0 : dotProduct (Θ.col i) (Θ.mulVec h) = 0 := by rw [hmul, dotProduct_zero]
    rw [dotProduct_col_mulVec, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hdot0
    have hdiag : dotProduct (Θ.col i) (Θ.col i) = c ^ 2 := by
      rw [← vecL2NormSq_eq_dotProduct, ← sq_vecL2Norm, hcol i]
    rw [hdiag] at hdot0
    have h_iso : c ^ 2 * h i =
        -(∑ j ∈ Finset.univ.erase i, h j * dotProduct (Θ.col i) (Θ.col j)) := by linarith
    have h_abs : c ^ 2 * |h i| ≤ μ * c ^ 2 * (vecL1Norm h - |h i|) := by
      have habs_eq : c ^ 2 * |h i| =
          |∑ j ∈ Finset.univ.erase i, h j * dotProduct (Θ.col i) (Θ.col j)| := by
        rw [← abs_of_pos hc2_pos, ← abs_mul, h_iso, abs_neg]
      rw [habs_eq]
      calc |∑ j ∈ Finset.univ.erase i, h j * dotProduct (Θ.col i) (Θ.col j)|
        _ ≤ ∑ j ∈ Finset.univ.erase i, |h j * dotProduct (Θ.col i) (Θ.col j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i, |h j| * (μ * c ^ 2) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hbound := abs_dotProduct_col_le_mutualCoherence_mul Θ
              (Finset.ne_of_mem_erase hj).symm
            rwa [hcol i, hcol j, ← sq] at hbound
        _ = μ * c ^ 2 * (∑ j ∈ Finset.univ.erase i, |h j|) := by rw [← Finset.sum_mul, mul_comm]
        _ = μ * c ^ 2 * (vecL1Norm h - |h i|) := by
            congr 1
            rw [vecL1Norm_def, ← Finset.add_sum_erase Finset.univ (fun j ↦ |h j|)
              (Finset.mem_univ i)]
            ring
    have hcancel : |h i| ≤ μ * (vecL1Norm h - |h i|) :=
      le_of_mul_le_mul_left (by linarith) hc2_pos
    linarith
  have hsum_S : (1 + μ) * vecL1NormOn S h ≤ (s : ℝ) * μ * vecL1Norm h := by
    calc (1 + μ) * vecL1NormOn S h
      _ = ∑ i ∈ S, (1 + μ) * |h i| := by rw [vecL1NormOn_def, Finset.mul_sum]
      _ ≤ ∑ _i ∈ S, μ * vecL1Norm h := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (S.card : ℝ) * (μ * vecL1Norm h) := by simp
      _ ≤ (s : ℝ) * (μ * vecL1Norm h) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS)
            (mul_nonneg hμ0 (vecL1Norm_nonneg h))
      _ = (s : ℝ) * μ * vecL1Norm h := by ring
  have hnorm_pos : 0 < vecL1Norm h :=
    lt_of_le_of_ne (vecL1Norm_nonneg h) fun h0 ↦ hne (vecL1Norm_eq_zero_iff.mp h0.symm)
  have h2_lt : (1 + μ) * (2 * vecL1NormOn S h) < (1 + μ) * vecL1Norm h := by
    calc (1 + μ) * (2 * vecL1NormOn S h)
      _ = 2 * ((1 + μ) * vecL1NormOn S h) := by ring
      _ ≤ 2 * ((s : ℝ) * μ * vecL1Norm h) := mul_le_mul_of_nonneg_left hsum_S zero_le_two
      _ = (2 * (s : ℝ) * μ) * vecL1Norm h := by ring
      _ < (1 + μ) * vecL1Norm h := mul_lt_mul_of_pos_right hμ_lt hnorm_pos
  have h2_on : 2 * vecL1NormOn S h < vecL1Norm h := lt_of_mul_lt_mul_left h2_lt (by linarith)
  linarith [vecL1NormOn_add_vecL1NormCompl S h]

/-- Bridge between empirical unit-column mutual coherence
(`PaperLib.Matrix.HasBoundedMutualCoherence`) and `Matrix.mutualCoherence`. -/
theorem HasBoundedMutualCoherence.mutualCoherence_le {m ι : Type*} [Fintype m] [Nonempty m]
    {Θ : Matrix m ι ℝ} {μ : ℝ} (hCoh : HasBoundedMutualCoherence Θ μ) :
    Θ.mutualCoherence ≤ μ := by
  refine (mutualCoherence_le_iff Θ hCoh.nonneg).mpr fun i j hij ↦ ?_
  have hM_pos : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcol_norm : ∀ k : ι, ‖Θ.colEuclidean k‖ = Real.sqrt (Fintype.card m : ℝ) := by
    intro k
    have hd := hCoh.diag_eq_one k
    rw [empiricalGram_apply, one_div, inv_mul_eq_one₀ hM_pos.ne'] at hd
    rw [norm_colEuclidean_eq_vecL2Norm, vecL2Norm_def, vecL2NormSq_def]
    congr 1
    simpa only [col_apply, sq] using hd.symm
  rw [inner_colEuclidean_eq_dotProduct, hcol_norm i, hcol_norm j,
    ← Real.sqrt_mul hM_pos.le, Real.sqrt_mul_self hM_pos.le]
  have hoff := hCoh.abs_offDiag_le hij
  rw [empiricalGram_apply, abs_mul, abs_of_pos (one_div_pos.mpr hM_pos), one_div,
    inv_mul_le_iff₀ hM_pos] at hoff
  rw [div_le_iff₀ hM_pos]
  simpa only [dotProduct, col_apply, mul_comm μ] using hoff

end MutualCoherence

end PaperLib.Matrix

namespace PaperLib.Optimization

/-! ### 7. Concrete non-vacuity and sharpness witnesses -/

section ConcreteWitnesses

/-- Positive witness matrix $\Theta_1 = \begin{pmatrix} 1 & 0 & 1 \\ 0 & 1 & 1 \end{pmatrix}
\in \mathbb{R}^{2 \times 3}$, whose kernel is spanned by $(1, 1, -1)^\top$. -/
def nspPosMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ j = 2 then 1 else 0

/-- Entrywise evaluation of `PaperLib.Optimization.nspPosMatrix`. -/
@[simp, grind =]
lemma nspPosMatrix_apply (i : Fin 2) (j : Fin 3) :
    nspPosMatrix i j = if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ j = 2 then 1 else 0 := by rfl

private lemma nspPosMatrix_vec_mulVec :
    nspPosMatrix.mulVec (![1, 1, -1] : Fin 3 → ℝ) = 0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `PaperLib.Optimization.nspPosMatrix` has a nontrivial nullspace ($\ker(\Theta_1) \ne \bot$). -/
theorem ker_nspPosMatrix_ne_bot : LinearMap.ker nspPosMatrix.mulVecLin ≠ ⊥ := by
  intro hbot
  have hmem : (![1, 1, -1] : Fin 3 → ℝ) ∈ LinearMap.ker nspPosMatrix.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact nspPosMatrix_vec_mulVec
  rw [hbot] at hmem
  have h00 := congrFun ((Submodule.mem_bot ℝ).mp hmem) 0
  norm_num at h00

private lemma nspPosMatrix_ker_coords {h : Fin 3 → ℝ} (hmul : nspPosMatrix.mulVec h = 0) :
    h 0 = -h 2 ∧ h 1 = -h 2 := by
  have h0 := congrFun hmul 0
  have h1 := congrFun hmul 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, nspPosMatrix_apply,
    Pi.zero_apply] at h0 h1
  norm_num at h0 h1
  exact ⟨by linarith, by linarith⟩

private lemma nspPosMatrix_l1_relations {h : Fin 3 → ℝ} (hmul : nspPosMatrix.mulVec h = 0)
    (hne : h ≠ 0) {S : Finset (Fin 3)} (hS : S.card ≤ 1) :
    0 < |h 2| ∧ vecL1Norm h = 3 * |h 2| ∧ vecL1NormOn S h ≤ |h 2| := by
  obtain ⟨h0, h1⟩ := nspPosMatrix_ker_coords hmul
  have habs : ∀ j : Fin 3, |h j| = |h 2| := fun j ↦ by fin_cases j <;> simp [h0, h1]
  have h2_pos : 0 < |h 2| := abs_pos.mpr fun hz ↦ hne (funext fun j ↦ by
    fin_cases j <;> simp [h0, h1, hz])
  refine ⟨h2_pos, ?_, ?_⟩
  · rw [vecL1Norm_def, Fin.sum_univ_three, habs 0, habs 1, habs 2]; ring
  · rw [vecL1NormOn_def]
    calc ∑ j ∈ S, |h j|
      _ = ∑ _j ∈ S, |h 2| := Finset.sum_congr rfl fun j _ ↦ habs j
      _ = (S.card : ℝ) * |h 2| := by simp
      _ ≤ 1 * |h 2| := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) h2_pos.le
      _ = |h 2| := one_mul _

/-- `PaperLib.Optimization.nspPosMatrix` satisfies `PaperLib.Matrix.HasNullspaceProp` at order
$s = 1$. -/
theorem nspPosMatrix_hasNullspaceProp_one : PaperLib.Matrix.HasNullspaceProp nspPosMatrix 1 := by
  rw [PaperLib.Matrix.hasNullspaceProp_iff_forall_mulVec_eq_zero]
  intro h hmul hne S hS
  obtain ⟨h2_pos, hl1, hon⟩ := nspPosMatrix_l1_relations hmul hne hS
  linarith [vecL1NormOn_add_vecL1NormCompl S h]

/-- The order-$1$ nullspace constant of `PaperLib.Optimization.nspPosMatrix` equals $1 / 3$. -/
theorem nspPosMatrix_nullspaceConstant_one :
    PaperLib.Matrix.nullspaceConstant nspPosMatrix (cardSupportComplex (Fin 3) 1) = 1 / 3 := by
  rw [PaperLib.Matrix.nullspaceConstant_def]
  have hmem : (1 / 3 : ℝ) ∈
      { r : ℝ | ∃ S ∈ cardSupportComplex (Fin 3) 1,
        ∃ h ∈ LinearMap.ker nspPosMatrix.mulVecLin, h ≠ 0 ∧
          r = vecL1NormOn S h / vecL1Norm h } := by
    refine ⟨{0}, by simp, ![1, 1, -1], ?_, ?_, ?_⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact nspPosMatrix_vec_mulVec
    · intro h0; have h00 := congrFun h0 0; norm_num at h00
    · simp only [vecL1NormOn_def, vecL1Norm_def, Finset.sum_singleton,
        Fin.sum_univ_three]; norm_num
  refine le_antisymm ?_ (le_csSup (bddAbove_nullspaceConstant_set _ _) hmem)
  refine csSup_le ⟨1 / 3, hmem⟩ ?_
  rintro r ⟨S, hS, h, hh, hne, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hh
  obtain ⟨h2_pos, hl1, hon⟩ := nspPosMatrix_l1_relations hh hne (mem_cardSupportComplex_iff.mp hS)
  rw [hl1, div_le_iff₀ (by positivity)]
  linarith

/-- `PaperLib.Optimization.nspPosMatrix` uniquely recovers all $1$-sparse vectors via Basis
Pursuit. -/
theorem nspPosMatrix_isBasisPursuitUnique_one :
    IsBasisPursuitUnique nspPosMatrix (cardSupportComplex (Fin 3) 1) :=
  (isBasisPursuitUnique_iff_hasGenNullspaceProp _ _).mpr nspPosMatrix_hasNullspaceProp_one

/-- `PaperLib.Optimization.nspPosMatrix` fails $2$-sparse injectivity because $(1, 1, 0)$ and
$(0, 0, 1)$ are both $2$-sparse and share the image $(1, 1)^\top$. -/
theorem not_nspPosMatrix_isDeltaInjective_two :
    ¬ IsDeltaInjective nspPosMatrix (cardSupportComplex (Fin 3) 2) := by
  intro hInj
  have hx : (![1, 1, 0] : Fin 3 → ℝ) ∈ sparseCone (cardSupportComplex (Fin 3) 2) := by
    rw [mem_sparseCone_cardSupportComplex_iff]
    exact ⟨{0, 1}, by decide, fun j hj ↦ by fin_cases j <;> simp at hj ⊢⟩
  have hx' : (![0, 0, 1] : Fin 3 → ℝ) ∈ sparseCone (cardSupportComplex (Fin 3) 2) := by
    rw [mem_sparseCone_cardSupportComplex_iff]
    exact ⟨{2}, by decide, fun j hj ↦ by fin_cases j <;> simp at hj ⊢⟩
  have hmul : nspPosMatrix.mulVec (![1, 1, 0] : Fin 3 → ℝ) =
      nspPosMatrix.mulVec (![0, 0, 1] : Fin 3 → ℝ) := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h0 := congrFun (hInj _ hx _ hx' hmul) 0
  norm_num at h0

/-- Threshold boundary matrix $\Theta_2 = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 1 \end{pmatrix}
\in \mathbb{R}^{2 \times 3}$, with repeated columns $1$ and $2$ and nullspace constant $1 / 2$. -/
def nspTightMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j ≠ 0) then 1 else 0

/-- Entrywise evaluation of `PaperLib.Optimization.nspTightMatrix`. -/
@[simp, grind =]
lemma nspTightMatrix_apply (i : Fin 2) (j : Fin 3) :
    nspTightMatrix i j = if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j ≠ 0) then 1 else 0 := by rfl

private lemma nspTightMatrix_vec_mulVec :
    nspTightMatrix.mulVec (![0, 1, -1] : Fin 3 → ℝ) = 0 := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma nspTightMatrix_ker_coords {h : Fin 3 → ℝ} (hmul : nspTightMatrix.mulVec h = 0) :
    h 0 = 0 ∧ h 1 = -h 2 := by
  have h0 := congrFun hmul 0
  have h1 := congrFun hmul 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, nspTightMatrix_apply,
    Pi.zero_apply] at h0 h1
  norm_num at h0 h1
  exact ⟨by linarith, by linarith⟩

/-- `PaperLib.Optimization.nspTightMatrix` fails `PaperLib.Matrix.HasNullspaceProp 1`. -/
theorem not_nspTightMatrix_hasNullspaceProp_one :
    ¬ PaperLib.Matrix.HasNullspaceProp nspTightMatrix 1 := by
  rw [PaperLib.Matrix.hasNullspaceProp_iff_forall_mulVec_eq_zero]
  intro hNSP
  have hne : (![0, 1, -1] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 1; norm_num at h1
  have hlt := hNSP (![0, 1, -1] : Fin 3 → ℝ) nspTightMatrix_vec_mulVec hne {1} (by simp)
  simp only [vecL1NormCompl_def, vecL1Norm_def, vecL1NormOn_def,
    Finset.sum_singleton, Fin.sum_univ_three] at hlt
  norm_num at hlt

/-- The order-$1$ nullspace constant of `PaperLib.Optimization.nspTightMatrix` equals $1 / 2$,
demonstrating sharpness of the strict inequality $\alpha < 1 / 2$. -/
theorem nspTightMatrix_nullspaceConstant_one :
    PaperLib.Matrix.nullspaceConstant nspTightMatrix (cardSupportComplex (Fin 3) 1) = 1 / 2 := by
  rw [PaperLib.Matrix.nullspaceConstant_def]
  have hmem : (1 / 2 : ℝ) ∈
      { r : ℝ | ∃ S ∈ cardSupportComplex (Fin 3) 1,
        ∃ h ∈ LinearMap.ker nspTightMatrix.mulVecLin, h ≠ 0 ∧
          r = vecL1NormOn S h / vecL1Norm h } := by
    refine ⟨{1}, by simp, ![0, 1, -1], ?_, ?_, ?_⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact nspTightMatrix_vec_mulVec
    · intro h0; have h1 := congrFun h0 1; norm_num at h1
    · simp only [vecL1NormOn_def, vecL1Norm_def, Finset.sum_singleton,
        Fin.sum_univ_three]; norm_num
  refine le_antisymm ?_ (le_csSup (bddAbove_nullspaceConstant_set _ _) hmem)
  refine csSup_le ⟨1 / 2, hmem⟩ ?_
  rintro r ⟨S, hS, h, hh, hne, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hh
  obtain ⟨h0, h1⟩ := nspTightMatrix_ker_coords hh
  have h2_pos : 0 < |h 2| := abs_pos.mpr fun hz ↦ hne (funext fun j ↦ by
    fin_cases j <;> simp [h0, h1, hz])
  have hl1 : vecL1Norm h = 2 * |h 2| := by
    rw [vecL1Norm_def, Fin.sum_univ_three, h0, h1]; simp [two_mul]
  have hon : vecL1NormOn S h ≤ |h 2| := by
    rw [vecL1NormOn_def]
    calc ∑ j ∈ S, |h j|
      _ ≤ ∑ _j ∈ S, |h 2| := Finset.sum_le_sum fun j _ ↦ by
          fin_cases j <;> simp [h0, h1, h2_pos.le]
      _ = (S.card : ℝ) * |h 2| := by simp
      _ ≤ 1 * |h 2| := mul_le_mul_of_nonneg_right
          (by exact_mod_cast mem_cardSupportComplex_iff.mp hS) h2_pos.le
      _ = |h 2| := one_mul _
  rw [hl1, div_le_iff₀ (by positivity)]
  linarith

/-- Unequal-column-norm matrix
$\Theta_3 = \begin{pmatrix} 1 & 0 & 1/3 \\ 0 & 1 & 1/3 \end{pmatrix} \in \mathbb{R}^{2 \times 3}$,
having mutual coherence $1 / \sqrt{2} < 1$ yet failing `PaperLib.Matrix.HasNullspaceProp 1`. -/
noncomputable def unequalNormMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
    else if j = 2 then 1 / 3 else 0

/-- Entrywise evaluation of `PaperLib.Optimization.unequalNormMatrix`. -/
@[simp, grind =]
lemma unequalNormMatrix_apply (i : Fin 2) (j : Fin 3) :
    unequalNormMatrix i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1
      else if j = 2 then 1 / 3 else 0 := by rfl

private lemma unequalNormMatrix_col_norms :
    Matrix.vecL2Norm (unequalNormMatrix.col 0) = 1 ∧
      Matrix.vecL2Norm (unequalNormMatrix.col 1) = 1 ∧
      Matrix.vecL2Norm (unequalNormMatrix.col 2) = Real.sqrt 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.vecL2Norm_def, vecL2NormSq_def, Fin.sum_univ_two]; simp [Matrix.col_apply]
  · rw [Matrix.vecL2Norm_def, vecL2NormSq_def, Fin.sum_univ_two]; simp [Matrix.col_apply]
  · rw [Matrix.vecL2Norm_def, vecL2NormSq_def, Fin.sum_univ_two]
    simp only [Matrix.col_apply, unequalNormMatrix_apply]; norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]

/-- The mutual coherence of `PaperLib.Optimization.unequalNormMatrix` equals $1 / \sqrt{2}$. -/
theorem unequalNormMatrix_mutualCoherence_eq :
    unequalNormMatrix.mutualCoherence = 1 / Real.sqrt 2 := by
  obtain ⟨hn0, hn1, hn2⟩ := unequalNormMatrix_col_norms
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hcol2 : ∀ k : Fin 3, k ≠ 2 →
      |dotProduct (unequalNormMatrix.col k) (unequalNormMatrix.col 2)| /
        (Matrix.vecL2Norm (unequalNormMatrix.col k) *
          Matrix.vecL2Norm (unequalNormMatrix.col 2)) = 1 / Real.sqrt 2 := by
    intro k hk
    have hnk : Matrix.vecL2Norm (unequalNormMatrix.col k) = 1 := by
      fin_cases k
      · exact hn0
      · exact hn1
      · exact (hk rfl).elim
    have hdot : dotProduct (unequalNormMatrix.col k) (unequalNormMatrix.col 2) = 1 / 3 := by
      fin_cases k <;> [simp [dotProduct, Matrix.col_apply];
        simp [dotProduct, Matrix.col_apply]; exact (hk rfl).elim]
    rw [hnk, hn2, hdot, abs_of_pos (by positivity)]
    field_simp [hsqrt2_pos.ne']
  have h01 : dotProduct (unequalNormMatrix.col 0) (unequalNormMatrix.col 1) = 0 := by
    simp [dotProduct, Matrix.col_apply]
  refine le_antisymm ?_ ?_
  · refine (Matrix.mutualCoherence_le_iff unequalNormMatrix (by positivity)).mpr fun i j hij ↦ ?_
    rw [PaperLib.Matrix.inner_colEuclidean_eq_dotProduct,
      PaperLib.Matrix.norm_colEuclidean_eq_vecL2Norm,
      PaperLib.Matrix.norm_colEuclidean_eq_vecL2Norm]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
    · exact (hij rfl).elim
    · rw [h01, abs_zero, zero_div]; positivity
    · exact (hcol2 0 (by decide)).le
    · rw [dotProduct_comm, h01, abs_zero, zero_div]; positivity
    · exact (hij rfl).elim
    · exact (hcol2 1 (by decide)).le
    · rw [dotProduct_comm, mul_comm]; exact (hcol2 0 (by decide)).le
    · rw [dotProduct_comm, mul_comm]; exact (hcol2 1 (by decide)).le
    · exact (hij rfl).elim
  · rw [← hcol2 0 (by decide)]
    exact PaperLib.Matrix.abs_dotProduct_col_div_le_mutualCoherence unequalNormMatrix (by decide)

/-- The mutual coherence of `PaperLib.Optimization.unequalNormMatrix` is strictly less than $1$. -/
theorem unequalNormMatrix_mutualCoherence_lt_one : unequalNormMatrix.mutualCoherence < 1 := by
  rw [unequalNormMatrix_mutualCoherence_eq, div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Despite having $\mu(\Theta_3) < 1 = \frac{1}{2 \cdot 1 - 1}$,
`PaperLib.Optimization.unequalNormMatrix` violates `PaperLib.Matrix.HasNullspaceProp 1` due to
unequal column norms. -/
theorem not_unequalNormMatrix_hasNullspaceProp_one :
    ¬ PaperLib.Matrix.HasNullspaceProp unequalNormMatrix 1 := by
  rw [PaperLib.Matrix.hasNullspaceProp_iff_forall_mulVec_eq_zero]
  intro hNSP
  have hmul : unequalNormMatrix.mulVec (![1, 1, -3] : Fin 3 → ℝ) = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hne : (![1, 1, -3] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have h2 := congrFun h0 2; norm_num at h2
  have hlt := hNSP (![1, 1, -3] : Fin 3 → ℝ) hmul hne {2} (by simp)
  simp only [vecL1NormCompl_def, vecL1Norm_def, vecL1NormOn_def,
    Finset.sum_singleton, Fin.sum_univ_three] at hlt
  norm_num at hlt

/-- Combined non-vacuity and sharpness witness package on `Fin 2 × Fin 3` over $\mathbb{R}$. -/
private theorem exists_fin_three_nullspace_witnesses :
    (∃ Θ : Matrix (Fin 2) (Fin 3) ℝ,
      LinearMap.ker Θ.mulVecLin ≠ ⊥ ∧ PaperLib.Matrix.HasNullspaceProp Θ 1 ∧
        PaperLib.Matrix.nullspaceConstant Θ (cardSupportComplex (Fin 3) 1) < 1 / 2) ∧
    (∃ Θ : Matrix (Fin 2) (Fin 3) ℝ,
      ¬ PaperLib.Matrix.HasNullspaceProp Θ 1 ∧
        PaperLib.Matrix.nullspaceConstant Θ (cardSupportComplex (Fin 3) 1) = 1 / 2) ∧
    (∃ Θ : Matrix (Fin 2) (Fin 3) ℝ,
      Θ.mutualCoherence < 1 ∧ ¬ PaperLib.Matrix.HasNullspaceProp Θ 1) :=
  ⟨⟨nspPosMatrix, ker_nspPosMatrix_ne_bot, nspPosMatrix_hasNullspaceProp_one, by
      rw [nspPosMatrix_nullspaceConstant_one]; norm_num⟩,
    ⟨nspTightMatrix, not_nspTightMatrix_hasNullspaceProp_one, nspTightMatrix_nullspaceConstant_one⟩,
    ⟨unequalNormMatrix, unequalNormMatrix_mutualCoherence_lt_one,
      not_unequalNormMatrix_hasNullspaceProp_one⟩⟩

end ConcreteWitnesses

end PaperLib.Optimization
