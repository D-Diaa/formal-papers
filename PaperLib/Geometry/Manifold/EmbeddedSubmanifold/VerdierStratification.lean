/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.EuclideanDefinable
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Analysis.InnerProductSpace.SubspaceGapEquiv
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.CurveCalculus
public import PaperLib.Topology.Sets.Stratification

import Mathlib.Analysis.Convex.Topology

/-!
# Verdier and Whitney (a) Stratifications on Embedded Submanifolds

Develops $C^r$ embedded submanifold stratifications, o-minimal definable embedded stratifications,
the Verdier regularity condition, and the Whitney (a) regularity condition in finite-dimensional
real normed and inner product spaces:

1. **Embedded submanifold stratifications**: `Manifold.IsEmbeddedSubmanifoldStratification` equips
   a locally finite stratification (`Topology.IsStratification`) with finite indexing, connected
   strata, and $C^r$ embedded submanifold charts (`Manifold.IsEmbeddedSubmanifold`), together with
   regularity monotonicity and equivalence between the relative frontier union condition on
   $\overline{M_\alpha} \cap S$ and on $(\overline{M_\alpha} \cap S) \setminus M_\alpha$.
2. **Definable embedded stratifications**: `Manifold.IsDefinableEmbeddedStratification` adds
   o-minimal Euclidean definability (`Real.OMinimalStructure.IsDefinableEuclidean`) of the ambient
   set and strata, with monotonicity in both regularity and the o-minimal structure, plus finite
   union recovery (`Manifold.isDefinableEmbeddedStratification_of_strata`).
3. **Verdier and Whitney (a) regularity**: `Manifold.IsVerdierStratification` and
   `Manifold.IsWhitneyAStratification` phrase tangent-space regularity using
   `Manifold.subspaceSemigap` and `Optimization.embeddedTangentSubspace`. Every Verdier
   stratification satisfies Whitney (a)
   (`Manifold.IsVerdierStratification.isWhitneyAStratification`),
   and Whitney (a) yields tangent-limit inclusion along convergent sequences and filters
   (`Manifold.IsWhitneyAStratification.sub_le_of_tendsto`,
   `Manifold.IsWhitneyAStratification.le_of_subspaceSemigap_tendsto`).
4. **Canonical constructors and witnesses**: singleton and open-connected unit-indexed Verdier
   stratifications, a semialgebraic planar hyperplane stratification witness satisfying
   definability, Verdier, and Whitney (a), and a negative witness on $\mathbb{R}$ via
   $[0, \infty)$.

## Main declarations

- `Manifold.IsEmbeddedSubmanifoldStratification`,
  `Manifold.isEmbeddedSubmanifoldStratification_def`,
  `Manifold.isEmbeddedSubmanifoldStratification_iff`,
  `Manifold.frontier_sdiff_eq_strataUnion_iff`,
  `Manifold.frontier_sdiff_eq_strataUnion_of_isStratification`.
- `Manifold.IsDefinableEmbeddedStratification`,
  `Manifold.isDefinableEmbeddedStratification_def`,
  `Manifold.isDefinableEmbeddedStratification_iff`,
  `Manifold.isDefinableEmbeddedStratification_of_strata`.
- `Manifold.IsVerdierStratification`, `Manifold.isVerdierStratification_def`,
  `Manifold.isVerdierStratification_iff`.
- `Manifold.IsWhitneyAStratification`, `Manifold.isWhitneyAStratification_def`,
  `Manifold.isWhitneyAStratification_iff`,
  `Manifold.IsVerdierStratification.isWhitneyAStratification`,
  `Manifold.IsWhitneyAStratification.sub_le_of_tendsto`,
  `Manifold.IsWhitneyAStratification.le_of_subspaceSemigap_tendsto`.
- `Manifold.isVerdierStratification_singleton`,
  `Manifold.isVerdierStratification_of_isOpen_isConnected`,
  `Manifold.isDefinable_isVerdier_isWhitneyA_hyperplane_fin2`,
  `Manifold.not_isEmbeddedSubmanifoldStratification_Ici_real`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### 1. Embedded Submanifold Stratifications -/

section EmbeddedSubmanifoldStratification

/-- A `C^r` **embedded submanifold stratification** of `S ⊆ E` indexed by `A` is a locally finite
stratification `Topology.IsStratification S M` with finite index type `A` such that every stratum
`M α` is connected and is a `C^r` embedded submanifold of `E` of some dimension `d`. -/
def IsEmbeddedSubmanifoldStratification
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ∞ω) (S : Set E) {A : Type*} (M : A → Set E) : Prop :=
  Topology.IsStratification S M ∧ Finite A ∧ (∀ α : A, IsConnected (M α)) ∧
    (∀ α : A, ∃ d : ℕ, IsEmbeddedSubmanifold 𝓘(ℝ, E) r d (M α))

/-- Definitional unfolding of `Manifold.IsEmbeddedSubmanifoldStratification`. -/
theorem isEmbeddedSubmanifoldStratification_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ∞ω) (S : Set E) {A : Type*} (M : A → Set E) :
    IsEmbeddedSubmanifoldStratification r S M =
      (Topology.IsStratification S M ∧ Finite A ∧ (∀ α : A, IsConnected (M α)) ∧
        (∀ α : A, ∃ d : ℕ, IsEmbeddedSubmanifold 𝓘(ℝ, E) r d (M α))) := by
  rfl

/-- Logical characterization of `Manifold.IsEmbeddedSubmanifoldStratification`. -/
@[simp, grind =]
theorem isEmbeddedSubmanifoldStratification_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E} :
    IsEmbeddedSubmanifoldStratification r S M ↔
      Topology.IsStratification S M ∧ Finite A ∧ (∀ α : A, IsConnected (M α)) ∧
        (∀ α : A, ∃ d : ℕ, IsEmbeddedSubmanifold 𝓘(ℝ, E) r d (M α)) := by
  rfl

/-- Extracts the underlying `Topology.IsStratification` from an embedded submanifold
stratification. -/
theorem IsEmbeddedSubmanifoldStratification.isStratification
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsEmbeddedSubmanifoldStratification r S M) : Topology.IsStratification S M :=
  h.1

/-- Extracts finiteness of the index type from an embedded submanifold stratification. -/
theorem IsEmbeddedSubmanifoldStratification.finite_index
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsEmbeddedSubmanifoldStratification r S M) : Finite A :=
  h.2.1

/-- Every stratum of an embedded submanifold stratification is connected. -/
theorem IsEmbeddedSubmanifoldStratification.isConnected_stratum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsEmbeddedSubmanifoldStratification r S M) (α : A) : IsConnected (M α) :=
  h.2.2.1 α

/-- Every stratum of a `C^r` embedded submanifold stratification is a `C^r` embedded submanifold
of some dimension `d`. -/
theorem IsEmbeddedSubmanifoldStratification.exists_isEmbeddedSubmanifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsEmbeddedSubmanifoldStratification r S M) (α : A) :
    ∃ d : ℕ, IsEmbeddedSubmanifold 𝓘(ℝ, E) r d (M α) :=
  h.2.2.2 α

/-- Every stratum of an embedded submanifold stratification is nonempty. -/
theorem IsEmbeddedSubmanifoldStratification.nonempty_stratum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsEmbeddedSubmanifoldStratification r S M) (α : A) : (M α).Nonempty :=
  h.isStratification.nonempty_stratum α

/-- Distinct strata of an embedded submanifold stratification are pairwise disjoint. -/
theorem IsEmbeddedSubmanifoldStratification.pairwiseDisjoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsEmbeddedSubmanifoldStratification r S M) : Pairwise (Disjoint on M) :=
  h.isStratification.pairwiseDisjoint

/-- The union of all strata of an embedded submanifold stratification equals the ambient set `S`.
-/
theorem IsEmbeddedSubmanifoldStratification.iUnion_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsEmbeddedSubmanifoldStratification r S M) : (⋃ α, M α) = S :=
  h.isStratification.iUnion_eq

/-- Every stratum of an embedded submanifold stratification is locally closed in the ambient
space. -/
theorem IsEmbeddedSubmanifoldStratification.isLocallyClosed_stratum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsEmbeddedSubmanifoldStratification r S M) (α : A) : IsLocallyClosed (M α) :=
  h.isStratification.isLocallyClosed_stratum α

/-- Regularity monotonicity: a `C^r` embedded submanifold stratification is also a `C^{r'}`
embedded submanifold stratification for every `r' ≤ r`. -/
theorem IsEmbeddedSubmanifoldStratification.mono_regularity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r r' : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsEmbeddedSubmanifoldStratification r S M) (hrr' : r' ≤ r) :
    IsEmbeddedSubmanifoldStratification r' S M := by
  refine ⟨h.isStratification, h.finite_index, h.isConnected_stratum, fun α ↦ ?_⟩
  obtain ⟨d, hd⟩ := h.exists_isEmbeddedSubmanifold α
  exact ⟨d, isEmbeddedSubmanifold_mono_regularity hrr' hd⟩

/-- For a pairwise disjoint family `M : A → Set X` with `M α ⊆ S`, expressing the relative
frontier `(closure (M α) ∩ S) \ M α` as a union of strata is equivalent to expressing
`closure (M α) ∩ S` as a union of strata. -/
theorem frontier_sdiff_eq_strataUnion_iff {X : Type*} [TopologicalSpace X] {A : Type*}
    {S : Set X} {M : A → Set X} {α : A}
    (hdisj : Pairwise (Disjoint on M)) (hsub : M α ⊆ S) :
    (∃ B : Set A, (closure (M α) ∩ S) \ M α = Topology.strataUnion M B) ↔
      ∃ B : Set A, closure (M α) ∩ S = Topology.strataUnion M B := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B ∪ {α}, ?_⟩
    rw [Topology.strataUnion_union, Topology.strataUnion_singleton, ← hB]
    have hMsub : M α ⊆ closure (M α) ∩ S := subset_inter subset_closure hsub
    ext x
    simp only [mem_union, Set.mem_sdiff]
    exact ⟨fun hx ↦ by by_cases hxM : x ∈ M α <;> [exact Or.inr hxM; exact Or.inl ⟨hx, hxM⟩],
      fun hx ↦ hx.elim And.left fun hxM ↦ hMsub hxM⟩
  · rintro ⟨B, hB⟩
    refine ⟨B \ {α}, ?_⟩
    rw [hB]
    ext x
    simp only [Set.mem_sdiff, Topology.mem_strataUnion, mem_singleton_iff]
    constructor
    · rintro ⟨⟨β, hβB, hxβ⟩, hxnot⟩
      exact ⟨β, ⟨hβB, fun hβα ↦ hxnot (hβα ▸ hxβ)⟩, hxβ⟩
    · rintro ⟨β, ⟨hβB, hβα⟩, hxβ⟩
      exact ⟨⟨β, hβB, hxβ⟩, Set.disjoint_left.mp (hdisj hβα) hxβ⟩

/-- For any `Topology.IsStratification S M`, the relative frontier `(closure (M α) ∩ S) \ M α`
of each stratum `M α` is a union of strata of `M`. -/
theorem frontier_sdiff_eq_strataUnion_of_isStratification {X : Type*} [TopologicalSpace X]
    {A : Type*} {S : Set X} {M : A → Set X}
    (hS : Topology.IsStratification S M) (α : A) :
    ∃ B : Set A, (closure (M α) ∩ S) \ M α = Topology.strataUnion M B :=
  (frontier_sdiff_eq_strataUnion_iff hS.pairwiseDisjoint (hS.stratum_subset α)).2
    (hS.frontier_cond α)

/-- For an embedded submanifold stratification, the relative frontier `(closure (M α) ∩ S) \ M α`
of every stratum is a union of strata. -/
theorem IsEmbeddedSubmanifoldStratification.frontier_sdiff_eq_strataUnion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsEmbeddedSubmanifoldStratification r S M) (α : A) :
    ∃ B : Set A, (closure (M α) ∩ S) \ M α = Topology.strataUnion M B :=
  frontier_sdiff_eq_strataUnion_of_isStratification h.isStratification α

end EmbeddedSubmanifoldStratification

/-! ### 2. O-Minimal Definable Embedded Stratifications -/

section DefinableStratification

/-- A `C^r` embedded submanifold stratification of `S ⊆ EuclideanSpace ℝ (Fin n)` is
**definable** in an o-minimal structure `D` if `S` and every stratum `M α` are Euclidean
`D`-definable sets. -/
def IsDefinableEmbeddedStratification (D : Real.OMinimalStructure) {n : ℕ} (r : ℕ∞ω)
    (S : Set (EuclideanSpace ℝ (Fin n))) {A : Type*} (M : A → Set (EuclideanSpace ℝ (Fin n))) :
    Prop :=
  IsEmbeddedSubmanifoldStratification r S M ∧ D.IsDefinableEuclidean S ∧
    ∀ α : A, D.IsDefinableEuclidean (M α)

/-- Definitional unfolding of `Manifold.IsDefinableEmbeddedStratification`. -/
theorem isDefinableEmbeddedStratification_def (D : Real.OMinimalStructure) {n : ℕ} (r : ℕ∞ω)
    (S : Set (EuclideanSpace ℝ (Fin n))) {A : Type*} (M : A → Set (EuclideanSpace ℝ (Fin n))) :
    IsDefinableEmbeddedStratification D r S M =
      (IsEmbeddedSubmanifoldStratification r S M ∧ D.IsDefinableEuclidean S ∧
        ∀ α : A, D.IsDefinableEuclidean (M α)) := by
  rfl

/-- Logical characterization of `Manifold.IsDefinableEmbeddedStratification`. -/
@[simp, grind =]
theorem isDefinableEmbeddedStratification_iff {D : Real.OMinimalStructure} {n : ℕ} {r : ℕ∞ω}
    {S : Set (EuclideanSpace ℝ (Fin n))} {A : Type*} {M : A → Set (EuclideanSpace ℝ (Fin n))} :
    IsDefinableEmbeddedStratification D r S M ↔
      IsEmbeddedSubmanifoldStratification r S M ∧ D.IsDefinableEuclidean S ∧
        ∀ α : A, D.IsDefinableEuclidean (M α) := by
  rfl

/-- Extracts `Manifold.IsEmbeddedSubmanifoldStratification` from a definable embedded
stratification. -/
theorem IsDefinableEmbeddedStratification.isEmbeddedSubmanifoldStratification
    {D : Real.OMinimalStructure} {n : ℕ} {r : ℕ∞ω}
    {S : Set (EuclideanSpace ℝ (Fin n))} {A : Type*} {M : A → Set (EuclideanSpace ℝ (Fin n))}
    (h : IsDefinableEmbeddedStratification D r S M) :
    IsEmbeddedSubmanifoldStratification r S M :=
  h.1

/-- Extracts Euclidean `D`-definability of the ambient stratified set `S`. -/
theorem IsDefinableEmbeddedStratification.isDefinableEuclidean_ambient
    {D : Real.OMinimalStructure} {n : ℕ} {r : ℕ∞ω}
    {S : Set (EuclideanSpace ℝ (Fin n))} {A : Type*} {M : A → Set (EuclideanSpace ℝ (Fin n))}
    (h : IsDefinableEmbeddedStratification D r S M) : D.IsDefinableEuclidean S :=
  h.2.1

/-- Extracts Euclidean `D`-definability of each stratum `M α`. -/
theorem IsDefinableEmbeddedStratification.isDefinableEuclidean_stratum
    {D : Real.OMinimalStructure} {n : ℕ} {r : ℕ∞ω}
    {S : Set (EuclideanSpace ℝ (Fin n))} {A : Type*} {M : A → Set (EuclideanSpace ℝ (Fin n))}
    (h : IsDefinableEmbeddedStratification D r S M) (α : A) : D.IsDefinableEuclidean (M α) :=
  h.2.2 α

/-- Regularity monotonicity for definable embedded stratifications (`r' ≤ r`). -/
theorem IsDefinableEmbeddedStratification.mono_regularity
    {D : Real.OMinimalStructure} {n : ℕ} {r r' : ℕ∞ω}
    {S : Set (EuclideanSpace ℝ (Fin n))} {A : Type*} {M : A → Set (EuclideanSpace ℝ (Fin n))}
    (h : IsDefinableEmbeddedStratification D r S M) (hrr' : r' ≤ r) :
    IsDefinableEmbeddedStratification D r' S M :=
  ⟨h.isEmbeddedSubmanifoldStratification.mono_regularity hrr',
    h.isDefinableEuclidean_ambient, h.isDefinableEuclidean_stratum⟩

/-- Structure monotonicity: a `D₁`-definable embedded stratification is also `D₂`-definable
whenever `D₁ ≤ D₂`. -/
theorem IsDefinableEmbeddedStratification.mono_structure
    {D₁ D₂ : Real.OMinimalStructure} {n : ℕ} {r : ℕ∞ω}
    {S : Set (EuclideanSpace ℝ (Fin n))} {A : Type*} {M : A → Set (EuclideanSpace ℝ (Fin n))}
    (h : IsDefinableEmbeddedStratification D₁ r S M) (hD : D₁ ≤ D₂) :
    IsDefinableEmbeddedStratification D₂ r S M :=
  ⟨h.isEmbeddedSubmanifoldStratification,
    Real.OMinimalStructure.isDefinableEuclidean_iff.2
      ((Real.OMinimalStructure.le_iff.1 hD) n _
        (Real.OMinimalStructure.isDefinableEuclidean_iff.1 h.isDefinableEuclidean_ambient)),
    fun α ↦ Real.OMinimalStructure.isDefinableEuclidean_iff.2
      ((Real.OMinimalStructure.le_iff.1 hD) n _
        (Real.OMinimalStructure.isDefinableEuclidean_iff.1
          (h.isDefinableEuclidean_stratum α)))⟩

private theorem isDefinableEuclidean_iUnion_of_finite {D : Real.OMinimalStructure} {n : ℕ}
    {A : Type*} (hfin : Finite A) {M : A → Set (EuclideanSpace ℝ (Fin n))}
    (hdef : ∀ α : A, D.IsDefinableEuclidean (M α)) :
    D.IsDefinableEuclidean (⋃ α, M α) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hbi : (⋃ α ∈ (Finset.univ : Finset A), M α) = ⋃ α, M α := by
    ext x; simp
  rw [← hbi]
  refine Finset.induction_on (Finset.univ : Finset A) ?_ ?_
  · simpa using Real.OMinimalStructure.IsDefinableEuclidean.empty D n
  · intro α s _ ih
    rw [Finset.set_biUnion_insert]
    exact (hdef α).union ih

/-- An embedded submanifold stratification whose strata are individually Euclidean `D`-definable
automatically has `D`-definable ambient union `S` (using finiteness of `A`), yielding
`Manifold.IsDefinableEmbeddedStratification`. -/
theorem isDefinableEmbeddedStratification_of_strata
    {D : Real.OMinimalStructure} {n : ℕ} {r : ℕ∞ω}
    {S : Set (EuclideanSpace ℝ (Fin n))} {A : Type*} {M : A → Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsEmbeddedSubmanifoldStratification r S M)
    (hdef : ∀ α : A, D.IsDefinableEuclidean (M α)) :
    IsDefinableEmbeddedStratification D r S M :=
  ⟨hM, (isDefinableEuclidean_iUnion_of_finite hM.finite_index hdef).of_eq hM.iUnion_eq, hdef⟩

end DefinableStratification

/-! ### 3. Verdier and Whitney (a) Regularity Conditions -/

section VerdierAndWhitneyA

/-- A `C^r` embedded submanifold stratification `M` of `S ⊆ E` satisfies the **Verdier**
regularity condition if whenever `M α ⊆ closure (M β) \ M β` and `xBar ∈ M α`, there exist
`C > 0` and a neighborhood `U ∈ 𝓝 xBar` such that
`subspaceSemigap (T_x M_α) (T_y M_β) ≤ C * ‖x - y‖` for all `x ∈ M α ∩ U` and `y ∈ M β ∩ U`.
-/
def IsVerdierStratification {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℕ∞ω) (S : Set E) {A : Type*} (M : A → Set E) : Prop :=
  IsEmbeddedSubmanifoldStratification r S M ∧
    ∀ α β : A, M α ⊆ closure (M β) \ M β → ∀ xBar ∈ M α,
      ∃ C > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∀ x ∈ M α ∩ U, ∀ y ∈ M β ∩ U,
        subspaceSemigap (Optimization.embeddedTangentSubspace (M α) x)
          (Optimization.embeddedTangentSubspace (M β) y) ≤ C * ‖x - y‖

/-- Definitional unfolding of `Manifold.IsVerdierStratification`. -/
theorem isVerdierStratification_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℕ∞ω) (S : Set E) {A : Type*} (M : A → Set E) :
    IsVerdierStratification r S M =
      (IsEmbeddedSubmanifoldStratification r S M ∧
        ∀ α β : A, M α ⊆ closure (M β) \ M β → ∀ xBar ∈ M α,
          ∃ C > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∀ x ∈ M α ∩ U, ∀ y ∈ M β ∩ U,
            subspaceSemigap (Optimization.embeddedTangentSubspace (M α) x)
              (Optimization.embeddedTangentSubspace (M β) y) ≤ C * ‖x - y‖) := by
  rfl

/-- Logical characterization of `Manifold.IsVerdierStratification`. -/
@[simp, grind =]
theorem isVerdierStratification_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E} :
    IsVerdierStratification r S M ↔
      IsEmbeddedSubmanifoldStratification r S M ∧
        ∀ α β : A, M α ⊆ closure (M β) \ M β → ∀ xBar ∈ M α,
          ∃ C > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∀ x ∈ M α ∩ U, ∀ y ∈ M β ∩ U,
            subspaceSemigap (Optimization.embeddedTangentSubspace (M α) x)
              (Optimization.embeddedTangentSubspace (M β) y) ≤ C * ‖x - y‖ := by
  rfl

/-- Extracts `Manifold.IsEmbeddedSubmanifoldStratification` from a Verdier stratification. -/
theorem IsVerdierStratification.isEmbeddedSubmanifoldStratification
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsVerdierStratification r S M) : IsEmbeddedSubmanifoldStratification r S M :=
  h.1

/-- Extracts the local Lipschitz tangent-gap bound at `xBar ∈ M α` for incident strata
`M α ⊆ closure (M β) \ M β` of a Verdier stratification. -/
theorem IsVerdierStratification.verdier_cond
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsVerdierStratification r S M) {α β : A} (hinc : M α ⊆ closure (M β) \ M β)
    {xBar : E} (hxBar : xBar ∈ M α) :
    ∃ C > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∀ x ∈ M α ∩ U, ∀ y ∈ M β ∩ U,
      subspaceSemigap (Optimization.embeddedTangentSubspace (M α) x)
        (Optimization.embeddedTangentSubspace (M β) y) ≤ C * ‖x - y‖ :=
  h.2 α β hinc xBar hxBar

/-- Regularity monotonicity for Verdier stratifications (`r' ≤ r`). -/
theorem IsVerdierStratification.mono_regularity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r r' : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsVerdierStratification r S M) (hrr' : r' ≤ r) :
    IsVerdierStratification r' S M :=
  ⟨h.isEmbeddedSubmanifoldStratification.mono_regularity hrr', h.2⟩

/-- A `C^r` embedded submanifold stratification `M` of `S ⊆ E` satisfies the **Whitney (a)**
regularity condition if whenever `M α ⊆ closure (M β) \ M β` and `xBar ∈ M α`, the directed
semigap `subspaceSemigap (T_{xBar} M_α) (T_y M_β)` converges to `0` as `y → xBar` within
`M β`. -/
def IsWhitneyAStratification {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℕ∞ω) (S : Set E) {A : Type*} (M : A → Set E) : Prop :=
  IsEmbeddedSubmanifoldStratification r S M ∧
    ∀ α β : A, M α ⊆ closure (M β) \ M β → ∀ xBar ∈ M α,
      Tendsto (fun y ↦ subspaceSemigap
        (Optimization.embeddedTangentSubspace (M α) xBar)
        (Optimization.embeddedTangentSubspace (M β) y)) (𝓝[M β] xBar) (𝓝 0)

/-- Definitional unfolding of `Manifold.IsWhitneyAStratification`. -/
theorem isWhitneyAStratification_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℕ∞ω) (S : Set E) {A : Type*} (M : A → Set E) :
    IsWhitneyAStratification r S M =
      (IsEmbeddedSubmanifoldStratification r S M ∧
        ∀ α β : A, M α ⊆ closure (M β) \ M β → ∀ xBar ∈ M α,
          Tendsto (fun y ↦ subspaceSemigap
            (Optimization.embeddedTangentSubspace (M α) xBar)
            (Optimization.embeddedTangentSubspace (M β) y)) (𝓝[M β] xBar) (𝓝 0)) := by
  rfl

/-- Logical characterization of `Manifold.IsWhitneyAStratification`. -/
@[simp, grind =]
theorem isWhitneyAStratification_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E} :
    IsWhitneyAStratification r S M ↔
      IsEmbeddedSubmanifoldStratification r S M ∧
        ∀ α β : A, M α ⊆ closure (M β) \ M β → ∀ xBar ∈ M α,
          Tendsto (fun y ↦ subspaceSemigap
            (Optimization.embeddedTangentSubspace (M α) xBar)
            (Optimization.embeddedTangentSubspace (M β) y)) (𝓝[M β] xBar) (𝓝 0) := by
  rfl

/-- Extracts `Manifold.IsEmbeddedSubmanifoldStratification` from a Whitney (a) stratification. -/
theorem IsWhitneyAStratification.isEmbeddedSubmanifoldStratification
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsWhitneyAStratification r S M) : IsEmbeddedSubmanifoldStratification r S M :=
  h.1

/-- Extracts the Whitney (a) tangent-semigap convergence condition along `𝓝[M β] xBar`. -/
theorem IsWhitneyAStratification.whitneyA_cond
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsWhitneyAStratification r S M) {α β : A} (hinc : M α ⊆ closure (M β) \ M β)
    {xBar : E} (hxBar : xBar ∈ M α) :
    Tendsto (fun y ↦ subspaceSemigap
      (Optimization.embeddedTangentSubspace (M α) xBar)
      (Optimization.embeddedTangentSubspace (M β) y)) (𝓝[M β] xBar) (𝓝 0) :=
  h.2 α β hinc xBar hxBar

/-- Regularity monotonicity for Whitney (a) stratifications (`r' ≤ r`). -/
theorem IsWhitneyAStratification.mono_regularity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r r' : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsWhitneyAStratification r S M) (hrr' : r' ≤ r) :
    IsWhitneyAStratification r' S M :=
  ⟨h.isEmbeddedSubmanifoldStratification.mono_regularity hrr', h.2⟩

/-- Every Verdier stratification satisfies the Whitney (a) condition. -/
theorem IsVerdierStratification.isWhitneyAStratification
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsVerdierStratification r S M) : IsWhitneyAStratification r S M := by
  refine ⟨h.isEmbeddedSubmanifoldStratification, fun α β hinc xBar hxBar ↦ ?_⟩
  obtain ⟨C, _, U, hU, hbound⟩ := h.verdier_cond hinc hxBar
  have hxBar_mem : xBar ∈ M α ∩ U := ⟨hxBar, mem_of_mem_nhds hU⟩
  have hupper : Tendsto (fun y ↦ C * ‖xBar - y‖) (𝓝[M β] xBar) (𝓝 0) := by
    have hcont : Continuous (fun y : E ↦ C * ‖xBar - y‖) := by fun_prop
    have h0 : C * ‖xBar - xBar‖ = 0 := by simp
    exact (h0 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ subspaceSemigap_nonneg _ _) ?_
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hU)] with y hy
  exact hbound xBar hxBar_mem y hy

/-- Whitney (a) tangent-limit inclusion along an arbitrary nontrivial filter converging to
`xBar` within `M β`: if `subspaceSemigap (T_{y i} M_β) τ → 0`, then `T_{xBar} M_α ≤ τ`. -/
theorem IsWhitneyAStratification.sub_le_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsWhitneyAStratification r S M) {α β : A} (hinc : M α ⊆ closure (M β) \ M β)
    {xBar : E} (hxBar : xBar ∈ M α) {ι : Type*} {l : Filter ι} [l.NeBot]
    {y : ι → E} (hy_tend : Tendsto y l (𝓝[M β] xBar)) {τ : Submodule ℝ E}
    (hτ : Tendsto (fun i ↦ subspaceSemigap
      (Optimization.embeddedTangentSubspace (M β) (y i)) τ) l (𝓝 0)) :
    Optimization.embeddedTangentSubspace (M α) xBar ≤ τ := by
  have h1 : Tendsto (fun i ↦ subspaceSemigap
      (Optimization.embeddedTangentSubspace (M α) xBar)
      (Optimization.embeddedTangentSubspace (M β) (y i))) l (𝓝 0) :=
    (h.whitneyA_cond hinc hxBar).comp hy_tend
  have hsum : Tendsto (fun i ↦
      subspaceSemigap (Optimization.embeddedTangentSubspace (M α) xBar)
        (Optimization.embeddedTangentSubspace (M β) (y i)) +
      subspaceSemigap (Optimization.embeddedTangentSubspace (M β) (y i)) τ) l (𝓝 0) := by
    simpa only [add_zero] using h1.add hτ
  have hle : subspaceSemigap (Optimization.embeddedTangentSubspace (M α) xBar) τ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hsum fun i ↦
      subspaceSemigap_triangle _ _ _
  have heq : subspaceSemigap (Optimization.embeddedTangentSubspace (M α) xBar) τ = 0 :=
    le_antisymm hle (subspaceSemigap_nonneg _ _)
  exact subspaceSemigap_eq_zero_iff.1 heq

/-- Sequential Whitney (a) tangent-limit inclusion: if `y k ∈ M β` converges to `xBar ∈ M α`
with `M α ⊆ closure (M β) \ M β` and `subspaceSemigap (T_{y k} M_β) τ → 0`, then
`T_{xBar} M_α ≤ τ`. -/
theorem IsWhitneyAStratification.le_of_subspaceSemigap_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ∞ω} {S : Set E} {A : Type*} {M : A → Set E}
    (h : IsWhitneyAStratification r S M) {α β : A} (hinc : M α ⊆ closure (M β) \ M β)
    {xBar : E} (hxBar : xBar ∈ M α) {y : ℕ → E} (hy_mem : ∀ k : ℕ, y k ∈ M β)
    (hy_tend : Tendsto y atTop (𝓝 xBar)) {τ : Submodule ℝ E}
    (hτ : Tendsto (fun k ↦ subspaceSemigap
      (Optimization.embeddedTangentSubspace (M β) (y k)) τ) atTop (𝓝 0)) :
    Optimization.embeddedTangentSubspace (M α) xBar ≤ τ :=
  h.sub_le_of_tendsto hinc hxBar
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tend
      (Eventually.of_forall hy_mem))
    hτ

end VerdierAndWhitneyA

/-! ### 4. Constructors and Positive/Negative Witnesses -/

section ConstructorsAndWitnesses

private theorem isVerdier_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℕ∞ω} {S : Set E} {A : Type*}
    [Subsingleton A] {M : A → Set E} (h : IsEmbeddedSubmanifoldStratification r S M) :
    IsVerdierStratification r S M := by
  refine ⟨h, fun α β hinc xBar hxBar ↦ ?_⟩
  rcases Subsingleton.elim α β with rfl
  exact False.elim ((hinc hxBar).2 hxBar)

/-- Any singleton `{x}` in a finite-dimensional real inner product space, indexed by `Unit`, forms
a `C^r` Verdier stratification for every regularity `r : ℕ∞ω`. -/
theorem isVerdierStratification_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (r : ℕ∞ω) (x : E) :
    IsVerdierStratification r ({x} : Set E) (fun _ : Unit ↦ ({x} : Set E)) := by
  refine isVerdier_of_subsingleton ⟨?_, inferInstance, ?_, ?_⟩
  · rw [← Topology.singletonStrata_def]
    exact Topology.isStratification_singleton (singleton_nonempty x)
      isClosed_singleton.isLocallyClosed
  · intro _; exact isConnected_singleton
  · intro _; exact ⟨0, isEmbeddedSubmanifold_singleton (I := 𝓘(ℝ, E)) x⟩

/-- Any nonempty open connected subset `U ⊆ E` in a finite-dimensional real inner product space,
indexed by `Unit`, forms a `C^r` Verdier stratification for every regularity `r : ℕ∞ω`. -/
theorem isVerdierStratification_of_isOpen_isConnected {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (r : ℕ∞ω) {U : Set E}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) :
    IsVerdierStratification r U (fun _ : Unit ↦ U) := by
  refine isVerdier_of_subsingleton ⟨?_, inferInstance, fun _ ↦ hU_conn, ?_⟩
  · rw [← Topology.singletonStrata_def]
    exact Topology.isStratification_singleton hU_conn.nonempty hU_open.isLocallyClosed
  · intro _; exact ⟨Module.finrank ℝ E, isEmbeddedSubmanifold_isOpen hU_open⟩

private theorem closure_pos_halfPlane :
    closure {p : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < p 1} =
      {p : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) ≤ p 1} := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun (p : EuclideanSpace ℝ (Fin 2)) (hp : (0 : ℝ) < p 1) ↦ hp.le) ?_
    exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)
  · intro p (hp : (0 : ℝ) ≤ p 1)
    rcases eq_or_lt_of_le hp with hp0 | hp_pos
    · let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
      let q : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ p + ((1 : ℝ) / ((k : ℝ) + 1)) • e₁
      have hq_mem : ∀ k : ℕ, q k ∈ {p : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < p 1} := fun k ↦ by
        simp only [mem_ofPred_eq, q, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.isValue, PiLp.single_eq_same, mul_one, ← hp0, zero_add]
        positivity
      have hq_tend : Tendsto q atTop (𝓝 p) := by
        have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hsmul : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) • e₁) atTop (𝓝 0) := by
          simpa using hinv.smul_const e₁
        simpa [q] using tendsto_const_nhds.add hsmul
      exact mem_closure_of_tendsto hq_tend (Eventually.of_forall hq_mem)
    · exact subset_closure hp_pos

private theorem closure_neg_halfPlane :
    closure {p : EuclideanSpace ℝ (Fin 2) | p 1 < (0 : ℝ)} =
      {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ (0 : ℝ)} := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun (p : EuclideanSpace ℝ (Fin 2)) (hp : p 1 < (0 : ℝ)) ↦ hp.le) ?_
    exact isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const
  · intro p (hp : p 1 ≤ (0 : ℝ))
    rcases eq_or_lt_of_le hp with hp0 | hp_neg
    · let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
      let q : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ p - ((1 : ℝ) / ((k : ℝ) + 1)) • e₁
      have hq_mem : ∀ k : ℕ, q k ∈ {p : EuclideanSpace ℝ (Fin 2) | p 1 < (0 : ℝ)} := fun k ↦ by
        simp only [mem_ofPred_eq, q, e₁, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.isValue, PiLp.single_eq_same, mul_one, hp0, zero_sub]
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      have hq_tend : Tendsto q atTop (𝓝 p) := by
        have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hsmul : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) • e₁) atTop (𝓝 0) := by
          simpa using hinv.smul_const e₁
        simpa [q] using tendsto_const_nhds.sub hsmul
      exact mem_closure_of_tendsto hq_tend (Eventually.of_forall hq_mem)
    · exact subset_closure hp_neg

/-- Positive planar witness: decomposing `EuclideanSpace ℝ (Fin 2)` into the coordinate line
`{p | p 1 = 0}` and the two open half-planes `{p | 0 < p 1}` and `{p | p 1 < 0}` yields a
`C^⊤` stratification that is simultaneously semialgebraic-definable, Verdier, and Whitney (a). -/
theorem isDefinable_isVerdier_isWhitneyA_hyperplane_fin2 :
    let M : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
      match i.1 with
      | 0 => {p | p 1 = 0}
      | 1 => {p | 0 < p 1}
      | _ => {p | p 1 < 0}
    IsDefinableEmbeddedStratification Real.semialgebraicOMinimalStructure ⊤ Set.univ M ∧
      IsVerdierStratification ⊤ Set.univ M ∧
      IsWhitneyAStratification ⊤ Set.univ M := by
  intro M
  have hopen₁ : IsOpen (M 1) := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
  have hopen₂ : IsOpen (M 2) := isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const
  have hclosed₀ : IsClosed (M 0) := isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const
  have hcl₀ : closure (M 0) = M 0 := hclosed₀.closure_eq
  have hcl₁ : closure (M 1) = {p : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) ≤ p 1} :=
    closure_pos_halfPlane
  have hcl₂ : closure (M 2) = {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ (0 : ℝ)} :=
    closure_neg_halfPlane
  have hne : ∀ i : Fin 3, (M i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨0, by simp [M]⟩
    · exact ⟨EuclideanSpace.single 1 1, by simp [M]⟩
    · exact ⟨EuclideanSpace.single 1 (-1), by simp [M]⟩
  have hstrat : Topology.IsStratification Set.univ M := by
    refine ⟨locallyFinite_of_finite M, hne, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hclosed₀.isLocallyClosed
      · exact hopen₁.isLocallyClosed
      · exact hopen₂.isLocallyClosed
    · intro i j hij
      rw [Function.onFun, disjoint_left]
      intro p hpi hpj
      fin_cases i <;> fin_cases j <;> simp_all [M] <;> linarith
    · ext p
      simp only [mem_iUnion, mem_univ, iff_true]
      rcases lt_trichotomy (p 1) 0 with hlt | heq | hgt
      · exact ⟨2, hlt⟩
      · exact ⟨0, heq⟩
      · exact ⟨1, hgt⟩
    · intro i
      fin_cases i
      · refine ⟨{0}, ?_⟩
        change closure (M 0) ∩ univ = Topology.strataUnion M {0}
        rw [inter_univ, hcl₀, Topology.strataUnion_singleton]
      · refine ⟨{0, 1}, ?_⟩
        change closure (M 1) ∩ univ = Topology.strataUnion M {0, 1}
        rw [inter_univ, hcl₁]
        ext p
        simp only [mem_ofPred_eq, Topology.mem_strataUnion, mem_insert_iff, mem_singleton_iff]
        refine ⟨fun hp ↦ ?_, ?_⟩
        · rcases eq_or_lt_of_le hp with h0 | hpos
          · exact ⟨0, Or.inl rfl, h0.symm⟩
          · exact ⟨1, Or.inr rfl, hpos⟩
        · rintro ⟨j, rfl | rfl, hpj⟩
          · exact le_of_eq hpj.symm
          · exact hpj.le
      · refine ⟨{0, 2}, ?_⟩
        change closure (M 2) ∩ univ = Topology.strataUnion M {0, 2}
        rw [inter_univ, hcl₂]
        ext p
        simp only [mem_ofPred_eq, Topology.mem_strataUnion, mem_insert_iff, mem_singleton_iff]
        refine ⟨fun hp ↦ ?_, ?_⟩
        · rcases eq_or_lt_of_le hp with h0 | hneg
          · exact ⟨0, Or.inl rfl, h0⟩
          · exact ⟨2, Or.inr rfl, hneg⟩
        · rintro ⟨j, rfl | rfl, hpj⟩
          · exact le_of_eq hpj
          · exact hpj.le
  have hconn : ∀ i : Fin 3, IsConnected (M i) := fun i ↦ by
    refine Convex.isConnected ?_ (hne i)
    fin_cases i
    · intro x hx y hy a b _ _ hab
      change a * x 1 + b * y 1 = 0
      rw [hx, hy, mul_zero, mul_zero, add_zero]
    · intro x hx y hy a b ha hb hab
      change 0 < a * x 1 + b * y 1
      change 0 < x 1 at hx
      change 0 < y 1 at hy
      cases eq_or_lt_of_le ha with
      | inl ha0 =>
        have hb1 : b = 1 := by linarith
        simpa [← ha0, hb1] using hy
      | inr hapos =>
        nlinarith [mul_pos hapos hx, mul_nonneg hb (le_of_lt hy)]
    · intro x hx y hy a b ha hb hab
      change a * x 1 + b * y 1 < 0
      change x 1 < 0 at hx
      change y 1 < 0 at hy
      cases eq_or_lt_of_le ha with
      | inl ha0 =>
        have hb1 : b = 1 := by linarith
        simpa [← ha0, hb1] using hy
      | inr hapos =>
        nlinarith [mul_pos hapos (neg_pos.mpr hx), mul_nonneg hb (neg_nonneg.mpr hy.le)]
  have hemb : ∀ i : Fin 3,
      ∃ d : ℕ, IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ⊤ d (M i) := fun i ↦ by
    fin_cases i
    · exact ⟨1, isEmbeddedSubmanifold_coordLine⟩
    · exact ⟨2, by simpa [finrank_euclideanSpace_fin] using
        isEmbeddedSubmanifold_isOpen (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (r := ⊤) hopen₁⟩
    · exact ⟨2, by simpa [finrank_euclideanSpace_fin] using
        isEmbeddedSubmanifold_isOpen (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (r := ⊤) hopen₂⟩
  have hEmbStrat : IsEmbeddedSubmanifoldStratification ⊤ Set.univ M :=
    ⟨hstrat, inferInstance, hconn, hemb⟩
  have hDef :
      IsDefinableEmbeddedStratification Real.semialgebraicOMinimalStructure ⊤ Set.univ M := by
    refine isDefinableEmbeddedStratification_of_strata hEmbStrat fun i ↦ ?_
    let D := Real.semialgebraicOMinimalStructure
    have hcoord := Real.OMinimalStructure.IsDefinableEuclideanFun.coord
      (Real.OMinimalStructure.IsDefinableEuclidean.univ D 2) 1
    have hzero := Real.OMinimalStructure.IsDefinableEuclideanFun.const
      (Real.OMinimalStructure.IsDefinableEuclidean.univ D 2) 0
    fin_cases i
    · exact (Real.OMinimalStructure.IsDefinableEuclidean.eq_fun hcoord hzero).of_eq
        (by ext p; simp [M])
    · exact (Real.OMinimalStructure.IsDefinableEuclidean.lt_fun hzero hcoord).of_eq
        (by ext p; simp [M])
    · exact (Real.OMinimalStructure.IsDefinableEuclidean.lt_fun hcoord hzero).of_eq
        (by ext p; simp [M])
  have hVerdier : IsVerdierStratification ⊤ Set.univ M := by
    refine ⟨hEmbStrat, fun α β hinc xBar hxBar ↦ ?_⟩
    have hopen_top : ∀ y : EuclideanSpace ℝ (Fin 2),
        (β = 1 ∨ β = 2) → y ∈ M β →
          Optimization.embeddedTangentSubspace (M β) y = ⊤ := by
      intro y hβ hy
      rw [Optimization.embeddedTangentSubspace_eq_euclideanTangentSubspace]
      rcases hβ with rfl | rfl
      · exact euclideanTangentSubspace_of_isOpen hopen₁ hy
      · exact euclideanTangentSubspace_of_isOpen hopen₂ hy
    fin_cases β
    · exfalso
      have h0 : xBar ∈ M 0 := by simpa [hcl₀] using (hinc hxBar).1
      fin_cases α
      · exact (hinc hxBar).2 hxBar
      · have : xBar 1 = 0 := h0
        have : 0 < xBar 1 := hxBar
        linarith
      · have : xBar 1 = 0 := h0
        have : xBar 1 < 0 := hxBar
        linarith
    · refine ⟨1, zero_lt_one, Set.univ, Filter.univ_mem, fun x _ y hy ↦ ?_⟩
      rw [hopen_top y (Or.inl rfl) hy.1, subspaceSemigap_top_right]
      exact mul_nonneg zero_le_one (norm_nonneg _)
    · refine ⟨1, zero_lt_one, Set.univ, Filter.univ_mem, fun x _ y hy ↦ ?_⟩
      rw [hopen_top y (Or.inr rfl) hy.1, subspaceSemigap_top_right]
      exact mul_nonneg zero_le_one (norm_nonneg _)
  exact ⟨hDef, hVerdier, hVerdier.isWhitneyAStratification⟩

/-- Negative witness on `ℝ`: the partition `{[0, ∞), (-∞, 0)}` indexed by `Bool` fails
`Manifold.IsEmbeddedSubmanifoldStratification ⊤ Set.univ S` because `[0, ∞)` is not an embedded
submanifold of `ℝ`. -/
theorem not_isEmbeddedSubmanifoldStratification_Ici_real :
    let S : Bool → Set ℝ := fun b ↦ if b then Set.Ici (0 : ℝ) else Set.Iio (0 : ℝ)
    ¬ IsEmbeddedSubmanifoldStratification ⊤ Set.univ S := by
  intro S h
  obtain ⟨d, hd⟩ := h.exists_isEmbeddedSubmanifold true
  exact not_isEmbeddedSubmanifold_Ici ⊤ d hd

end ConstructorsAndWitnesses

end Manifold
