module

public import PaperLib.AlgebraicGeometry.Singularity.SchemeStratification.Frontier
public import Mathlib.Topology.LocallyClosed

import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Index-Ordered Topological Stratifications and Codimension Filtrations

This module develops index-ordered topological stratifications on topological spaces and subsets,
their dimension level and sublevel filtrations, codimension strata and tail filtrations, closedness
of sublevel and tail unions over finite index sets, local closedness and relative openness of
strata, thin (codimension-at-least-two) boundary decompositions, continuous preimage and coarsening
functoriality, the bridge to and strict separation from
`PaperLib.TopologicalSpace.IsFrontierStratification`, and Euclidean sharpness witnesses.

## Main declarations

* `PaperLib.TopologicalSpace.IsIndexOrderedStratification`,
  `PaperLib.TopologicalSpace.IsSubsetIndexStratification`,
  `PaperLib.TopologicalSpace.isSubsetIndexStratification_univ_iff`,
  `PaperLib.TopologicalSpace.isSubsetIndexStratification_iff_of_isClosed`: index-ordered
  stratifications on ambient spaces and subsets, equivalence at `Set.univ`, and closed-subset
  frontier simplification.
* `PaperLib.TopologicalSpace.dimLevelUnion`, `PaperLib.TopologicalSpace.dimLeUnion`,
  `PaperLib.TopologicalSpace.codimStratum`, `PaperLib.TopologicalSpace.codimTailUnion`,
  `PaperLib.TopologicalSpace.dimLeUnion_sdiff_pred_eq`,
  `PaperLib.TopologicalSpace.codimTailUnion_sdiff_succ_eq`: dimension level/sublevel unions,
  codimension strata/tail filtrations, and stepwise differences.
* `PaperLib.TopologicalSpace.closure_stratum_subset_dimLeUnion`,
  `PaperLib.TopologicalSpace.disjoint_closure_of_le_of_ne`,
  `PaperLib.TopologicalSpace.isClosed_dimLeUnion`,
  `PaperLib.TopologicalSpace.isClosed_codimTailUnion`,
  `PaperLib.TopologicalSpace.isOpen_topStratum`,
  `PaperLib.TopologicalSpace.isLocallyClosed_stratum`,
  `PaperLib.TopologicalSpace.isOpen_preimage_dimLeUnion_stratum`,
  `PaperLib.TopologicalSpace.isOpen_preimage_dimLevelUnion_stratum`,
  `PaperLib.TopologicalSpace.compl_topStratum_eq_codimTailUnion_two`: closure bounds, closed
  filtrations, openness of the top stratum, local closedness and subspace openness of strata, and
  thin codimension-at-least-two boundary complement identities.
* `PaperLib.TopologicalSpace.IsIndexOrderedStratification.preimage`,
  `PaperLib.TopologicalSpace.reindexStrata`,
  `PaperLib.TopologicalSpace.isIndexOrderedStratification_reindexStrata`,
  `PaperLib.TopologicalSpace.IsFrontierStratification.isIndexOrderedStratification`,
  `PaperLib.TopologicalSpace.unitIntervalComplStrata`,
  `PaperLib.TopologicalSpace.isIndexOrderedStratification_unitIntervalComplStrata`,
  `PaperLib.TopologicalSpace.not_isFrontierStratification_unitIntervalComplStrata`: continuous
  preimages, index-respecting coarsenings, comparison with `IsFrontierStratification`, and Euclidean
  witnesses (`puncturedPlaneStrata` and `harmonicSingletonStrata`).
-/

public section

open Function Set TopologicalSpace

namespace PaperLib.TopologicalSpace

/-! ### 1. Index-ordered stratifications on spaces and subsets -/

section Defs

variable {X α : Type*} [TopologicalSpace X]

/-- A family `S : α → Set X` with integer index map `dim : α → ℤ` and upper bound `d : ℤ` is an
index-ordered stratification of `X` if `(⋃ a, S a) = univ`, the strata are pairwise disjoint,
`dim a ≤ d`, and `closure (S a) \ S a ⊆ ⋃_{dim b < dim a} S b` for all `a`. -/
def IsIndexOrderedStratification (S : α → Set X) (dim : α → ℤ) (d : ℤ) : Prop :=
  (⋃ a, S a) = univ ∧ Pairwise (Disjoint on S) ∧ (∀ a, dim a ≤ d) ∧
    ∀ a, closure (S a) \ S a ⊆ ⋃ (b : α) (_ : dim b < dim a), S b

@[grind =] theorem isIndexOrderedStratification_iff {S : α → Set X} {dim : α → ℤ} {d : ℤ} :
    IsIndexOrderedStratification S dim d ↔
      (⋃ a, S a) = univ ∧ Pairwise (Disjoint on S) ∧ (∀ a, dim a ≤ d) ∧
        ∀ a, closure (S a) \ S a ⊆ ⋃ (b : α) (_ : dim b < dim a), S b := Iff.rfl

/-- A family `S : α → Set X` with integer index map `dim : α → ℤ` and upper bound `d : ℤ` is a
subset index-ordered stratification of `Y ⊆ X` if `(⋃ a, S a) = Y`, the strata are pairwise
disjoint, `dim a ≤ d`, and `(closure (S a) ∩ Y) \ S a ⊆ ⋃_{dim b < dim a} S b` for all `a`. -/
def IsSubsetIndexStratification (Y : Set X) (S : α → Set X) (dim : α → ℤ) (d : ℤ) : Prop :=
  (⋃ a, S a) = Y ∧ Pairwise (Disjoint on S) ∧ (∀ a, dim a ≤ d) ∧
    ∀ a, (closure (S a) ∩ Y) \ S a ⊆ ⋃ (b : α) (_ : dim b < dim a), S b

@[grind =] theorem isSubsetIndexStratification_iff {Y : Set X} {S : α → Set X} {dim : α → ℤ}
    {d : ℤ} : IsSubsetIndexStratification Y S dim d ↔
      (⋃ a, S a) = Y ∧ Pairwise (Disjoint on S) ∧ (∀ a, dim a ≤ d) ∧
        ∀ a, (closure (S a) ∩ Y) \ S a ⊆ ⋃ (b : α) (_ : dim b < dim a), S b := Iff.rfl

/-- At `Y = Set.univ`, `IsSubsetIndexStratification` coincides with
`IsIndexOrderedStratification`. -/
@[simp, grind =] theorem isSubsetIndexStratification_univ_iff {S : α → Set X} {dim : α → ℤ}
    {d : ℤ} : IsSubsetIndexStratification univ S dim d ↔ IsIndexOrderedStratification S dim d := by
  simp [IsSubsetIndexStratification, IsIndexOrderedStratification]

/-- Monotonicity of `IsIndexOrderedStratification` in the upper bound `d ≤ d'`. -/
theorem IsIndexOrderedStratification.mono_bound {S : α → Set X} {dim : α → ℤ} {d d' : ℤ}
    (h : IsIndexOrderedStratification S dim d) (hdd' : d ≤ d') :
    IsIndexOrderedStratification S dim d' :=
  ⟨h.1, h.2.1, fun a ↦ (h.2.2.1 a).trans hdd', h.2.2.2⟩

/-- Monotonicity of `IsSubsetIndexStratification` in the upper bound `d ≤ d'`. -/
theorem IsSubsetIndexStratification.mono_bound {Y : Set X} {S : α → Set X} {dim : α → ℤ}
    {d d' : ℤ} (h : IsSubsetIndexStratification Y S dim d) (hdd' : d ≤ d') :
    IsSubsetIndexStratification Y S dim d' :=
  ⟨h.1, h.2.1, fun a ↦ (h.2.2.1 a).trans hdd', h.2.2.2⟩

/-- When `Y ⊆ X` is closed, `IsSubsetIndexStratification Y S dim d` simplifies `(closure (S a) ∩ Y)`
to `closure (S a)`. -/
theorem isSubsetIndexStratification_iff_of_isClosed {Y : Set X} (hY : IsClosed Y) {S : α → Set X}
    {dim : α → ℤ} {d : ℤ} : IsSubsetIndexStratification Y S dim d ↔
      (⋃ a, S a) = Y ∧ Pairwise (Disjoint on S) ∧ (∀ a, dim a ≤ d) ∧
        ∀ a, closure (S a) \ S a ⊆ ⋃ (b : α) (_ : dim b < dim a), S b := by
  rw [isSubsetIndexStratification_iff]
  refine and_congr_right fun hunion ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun a ↦ ?_
  rw [inter_eq_self_of_subset_left
    (hY.closure_subset_iff.mpr ((subset_iUnion S a).trans hunion.subset))]

/-- Equivalence between `IsSubsetIndexStratification Y S dim d` in `X` and
`IsIndexOrderedStratification` on the subspace `Y` together with `(⋃ a, S a) = Y`. -/
theorem isSubsetIndexStratification_iff_subspace {Y : Set X} {S : α → Set X} {dim : α → ℤ}
    {d : ℤ} : IsSubsetIndexStratification Y S dim d ↔ (⋃ a, S a) = Y ∧
      IsIndexOrderedStratification (fun a ↦ (Subtype.val ⁻¹' S a : Set Y)) dim d := by
  rw [isSubsetIndexStratification_iff, isIndexOrderedStratification_iff]
  refine and_congr_right fun hunion ↦ ?_
  have hsub : ∀ a, S a ⊆ Y := fun a ↦ (subset_iUnion S a).trans hunion.subset
  have hcov : (⋃ a, (Subtype.val ⁻¹' S a : Set Y)) = univ := by
    rw [← preimage_iUnion, hunion]; ext ⟨y, hy⟩; simp
  simp only [hcov, true_and]
  refine and_congr ?_ (and_congr_right fun _ ↦ forall_congr' fun a ↦ ?_)
  · refine ⟨fun hdisj i j hij ↦ (hdisj hij).preimage Subtype.val, fun hdisj i j hij ↦ ?_⟩
    rw [Function.onFun, disjoint_left]; intro x hxi hxj
    exact disjoint_left.mp (hdisj hij) (show (⟨x, hsub i hxi⟩ : Y) ∈ Subtype.val ⁻¹' S i from hxi)
      (show (⟨x, hsub i hxi⟩ : Y) ∈ Subtype.val ⁻¹' S j from hxj)
  · have himg : Subtype.val '' (Subtype.val ⁻¹' S a : Set Y) = S a := by
      rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right (hsub a)]
    have hcl : closure (Subtype.val ⁻¹' S a : Set Y) = Subtype.val ⁻¹' closure (S a) := by
      ext ⟨y, hy⟩; simp [closure_subtype, himg]
    rw [hcl]
    refine ⟨fun h ⟨y, hy⟩ ⟨hycl, hnya⟩ ↦ ?_, fun h x ⟨⟨hxcl, hxY⟩, hnxa⟩ ↦ ?_⟩
    · rcases mem_iUnion₂.mp (h ⟨⟨hycl, hy⟩, hnya⟩) with ⟨b, hba, hyb⟩
      exact mem_iUnion₂.mpr ⟨b, hba, hyb⟩
    · rcases mem_iUnion₂.mp (h (a := ⟨x, hxY⟩) ⟨hxcl, hnxa⟩) with ⟨b, hba, hxb⟩
      exact mem_iUnion₂.mpr ⟨b, hba, hxb⟩

end Defs

/-! ### 2. Dimension level unions, sublevel unions, and codimension filtrations -/

section Filtrations

variable {X α : Type*}

/-- The union `⋃_{dim a = k} S a` of strata of exact index `k : ℤ`. -/
def dimLevelUnion (S : α → Set X) (dim : α → ℤ) (k : ℤ) : Set X := ⋃ (a : α) (_ : dim a = k), S a

theorem dimLevelUnion_def (S : α → Set X) (dim : α → ℤ) (k : ℤ) :
    dimLevelUnion S dim k = ⋃ (a : α) (_ : dim a = k), S a := by rfl

@[grind =] theorem mem_dimLevelUnion_iff {S : α → Set X} {dim : α → ℤ} {k : ℤ} {x : X} :
    x ∈ dimLevelUnion S dim k ↔ ∃ a, dim a = k ∧ x ∈ S a := by simp [dimLevelUnion]

/-- The union `⋃_{dim a ≤ k} S a` of strata of index at most `k : ℤ`. -/
def dimLeUnion (S : α → Set X) (dim : α → ℤ) (k : ℤ) : Set X := ⋃ (a : α) (_ : dim a ≤ k), S a

theorem dimLeUnion_def (S : α → Set X) (dim : α → ℤ) (k : ℤ) :
    dimLeUnion S dim k = ⋃ (a : α) (_ : dim a ≤ k), S a := by rfl

@[grind =] theorem mem_dimLeUnion_iff {S : α → Set X} {dim : α → ℤ} {k : ℤ} {x : X} :
    x ∈ dimLeUnion S dim k ↔ ∃ a, dim a ≤ k ∧ x ∈ S a := by simp [dimLeUnion]

/-- The codimension-`j` stratum union `dimLevelUnion S dim (d - j)` relative to top index `d`. -/
def codimStratum (S : α → Set X) (dim : α → ℤ) (d : ℤ) (j : ℕ) : Set X :=
  dimLevelUnion S dim (d - j)

theorem codimStratum_def (S : α → Set X) (dim : α → ℤ) (d : ℤ) (j : ℕ) :
    codimStratum S dim d j = dimLevelUnion S dim (d - j) := by rfl

@[grind =] theorem mem_codimStratum_iff {S : α → Set X} {dim : α → ℤ} {d : ℤ} {j : ℕ}
    {x : X} : x ∈ codimStratum S dim d j ↔ ∃ a, dim a = d - j ∧ x ∈ S a := by
  simp [codimStratum, mem_dimLevelUnion_iff]

@[simp, grind =] theorem codimStratum_zero (S : α → Set X) (dim : α → ℤ) (d : ℤ) :
    codimStratum S dim d 0 = dimLevelUnion S dim d := by simp [codimStratum]

/-- The codimension-at-least-`j` tail union `dimLeUnion S dim (d - j)` relative to top index `d`. -/
def codimTailUnion (S : α → Set X) (dim : α → ℤ) (d : ℤ) (j : ℕ) : Set X :=
  dimLeUnion S dim (d - j)

theorem codimTailUnion_def (S : α → Set X) (dim : α → ℤ) (d : ℤ) (j : ℕ) :
    codimTailUnion S dim d j = dimLeUnion S dim (d - j) := by rfl

@[grind =] theorem mem_codimTailUnion_iff {S : α → Set X} {dim : α → ℤ} {d : ℤ} {j : ℕ}
    {x : X} : x ∈ codimTailUnion S dim d j ↔ ∃ a, dim a ≤ d - j ∧ x ∈ S a := by
  simp [codimTailUnion, mem_dimLeUnion_iff]

/-- Every stratum `S a` is contained in its own level union `dimLevelUnion S dim (dim a)`. -/
theorem subset_dimLevelUnion (S : α → Set X) (dim : α → ℤ) (a : α) :
    S a ⊆ dimLevelUnion S dim (dim a) := fun _ hx ↦ mem_dimLevelUnion_iff.mpr ⟨a, rfl, hx⟩

/-- Every level union `dimLevelUnion S dim k` is contained in `dimLeUnion S dim k`. -/
theorem dimLevelUnion_subset_dimLeUnion (S : α → Set X) (dim : α → ℤ) (k : ℤ) :
    dimLevelUnion S dim k ⊆ dimLeUnion S dim k := fun _ hx ↦ by
  rcases mem_dimLevelUnion_iff.mp hx with ⟨a, rfl, hxa⟩
  exact mem_dimLeUnion_iff.mpr ⟨a, le_rfl, hxa⟩

/-- Every stratum `S a` with `dim a ≤ k` is contained in `dimLeUnion S dim k`. -/
theorem subset_dimLeUnion {S : α → Set X} {dim : α → ℤ} {a : α} {k : ℤ} (h : dim a ≤ k) :
    S a ⊆ dimLeUnion S dim k := fun _ hx ↦ mem_dimLeUnion_iff.mpr ⟨a, h, hx⟩

/-- Monotonicity of `dimLeUnion S dim` in the integer threshold `k`. -/
theorem dimLeUnion_mono (S : α → Set X) (dim : α → ℤ) : Monotone (dimLeUnion S dim) :=
  fun _ _ hle _ hx ↦ by
    rcases mem_dimLeUnion_iff.mp hx with ⟨a, ha, hxa⟩
    exact mem_dimLeUnion_iff.mpr ⟨a, ha.trans hle, hxa⟩

/-- Antitonicity of `codimTailUnion S dim d` in the codimension `j : ℕ`. -/
theorem codimTailUnion_antitone (S : α → Set X) (dim : α → ℤ) (d : ℤ) :
    Antitone (codimTailUnion S dim d) :=
  fun i j hij ↦ dimLeUnion_mono S dim (by omega : d - (j : ℤ) ≤ d - i)

/-- `dimLeUnion S dim k` decomposes as the union of `dimLevelUnion S dim l` over `l ≤ k`. -/
theorem dimLeUnion_eq_biUnion_dimLevelUnion (S : α → Set X) (dim : α → ℤ) (k : ℤ) :
    dimLeUnion S dim k = ⋃ (l : ℤ) (_ : l ≤ k), dimLevelUnion S dim l := by
  ext x; simp only [mem_dimLeUnion_iff, mem_iUnion, mem_dimLevelUnion_iff]
  exact ⟨fun ⟨a, ha, hxa⟩ ↦ ⟨dim a, ha, a, rfl, hxa⟩,
    fun ⟨_, hl, a, ha, hxa⟩ ↦ ⟨a, ha.le.trans hl, hxa⟩⟩

/-- Stepwise union decomposition `dimLeUnion S dim k = dimLeUnion S dim (k - 1) ∪ dimLevelUnion`. -/
theorem dimLeUnion_eq_union_pred (S : α → Set X) (dim : α → ℤ) (k : ℤ) :
    dimLeUnion S dim k = dimLeUnion S dim (k - 1) ∪ dimLevelUnion S dim k := by
  ext x; simp only [mem_dimLeUnion_iff, mem_union, mem_dimLevelUnion_iff]
  refine ⟨fun ⟨a, ha, hxa⟩ ↦ ?_, ?_⟩
  · exact (eq_or_lt_of_le ha).elim (fun h ↦ Or.inr ⟨a, h, hxa⟩) (fun h ↦ Or.inl ⟨a, by omega, hxa⟩)
  · rintro (⟨a, ha, hxa⟩ | ⟨a, rfl, hxa⟩)
    · exact ⟨a, by omega, hxa⟩
    · exact ⟨a, le_rfl, hxa⟩

/-- Stepwise union decomposition `codimTailUnion j = codimTailUnion (j + 1) ∪ codimStratum j`. -/
theorem codimTailUnion_eq_union_succ (S : α → Set X) (dim : α → ℤ) (d : ℤ) (j : ℕ) :
    codimTailUnion S dim d j = codimTailUnion S dim d (j + 1) ∪ codimStratum S dim d j := by
  have hsub : d - (j : ℤ) - 1 = d - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
  simpa only [codimTailUnion, codimStratum, hsub] using dimLeUnion_eq_union_pred S dim (d - j)

/-- When `dim a ≤ d` for all `a`, `codimTailUnion S dim d j = ⋃_{i ≥ j} codimStratum S dim d i`. -/
theorem codimTailUnion_eq_biUnion_codimStratum {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (hdim : ∀ a, dim a ≤ d) (j : ℕ) :
    codimTailUnion S dim d j = ⋃ (i : ℕ) (_ : j ≤ i), codimStratum S dim d i := by
  ext x; simp only [mem_codimTailUnion_iff, mem_iUnion, mem_codimStratum_iff]
  refine ⟨fun ⟨a, ha, hxa⟩ ↦ ?_, fun ⟨i, hij, a, ha, hxa⟩ ↦ ⟨a, by omega, hxa⟩⟩
  have hnonneg : 0 ≤ d - dim a := sub_nonneg.mpr (hdim a)
  refine ⟨(d - dim a).toNat, ?_, a, ?_, hxa⟩ <;> omega

/-- Pairwise disjointness of `dimLevelUnion S dim` from pairwise disjointness of `S`. -/
theorem pairwise_disjoint_dimLevelUnion {S : α → Set X} (hdisj : Pairwise (Disjoint on S))
    (dim : α → ℤ) : Pairwise (Disjoint on dimLevelUnion S dim) := by
  intro k₁ k₂ hk; rw [Function.onFun, disjoint_left]; intro x hx₁ hx₂
  rcases mem_dimLevelUnion_iff.mp hx₁ with ⟨a, ha, hxa⟩
  rcases mem_dimLevelUnion_iff.mp hx₂ with ⟨b, hb, hxb⟩
  exact disjoint_left.mp (hdisj fun h ↦ hk (ha.symm.trans ((congrArg dim h).trans hb))) hxa hxb

/-- Pairwise disjointness of `codimStratum S dim d` from pairwise disjointness of `S`. -/
theorem pairwise_disjoint_codimStratum {S : α → Set X} (hdisj : Pairwise (Disjoint on S))
    (dim : α → ℤ) (d : ℤ) : Pairwise (Disjoint on codimStratum S dim d) :=
  fun j₁ j₂ hj ↦ pairwise_disjoint_dimLevelUnion hdisj dim (by omega : d - (j₁ : ℤ) ≠ d - j₂)

private lemma disjoint_dimLeUnion_pred_dimLevelUnion {S : α → Set X}
    (hdisj : Pairwise (Disjoint on S)) (dim : α → ℤ) (k : ℤ) :
    Disjoint (dimLeUnion S dim (k - 1)) (dimLevelUnion S dim k) := by
  rw [disjoint_left]; intro x hx₁ hx₂
  rcases mem_dimLeUnion_iff.mp hx₁ with ⟨a, ha, hxa⟩
  rcases mem_dimLevelUnion_iff.mp hx₂ with ⟨b, rfl, hxb⟩
  exact disjoint_left.mp (hdisj fun h ↦ by subst h; omega) hxa hxb

/-- Stepwise difference identity `dimLeUnion k \ dimLeUnion (k - 1) = dimLevelUnion k`. -/
theorem dimLeUnion_sdiff_pred_eq {S : α → Set X} (hdisj : Pairwise (Disjoint on S))
    (dim : α → ℤ) (k : ℤ) :
    dimLeUnion S dim k \ dimLeUnion S dim (k - 1) = dimLevelUnion S dim k := by
  rw [dimLeUnion_eq_union_pred, union_sdiff_cancel_left
    (disjoint_dimLeUnion_pred_dimLevelUnion hdisj dim k).le_bot]

/-- Stepwise difference identity `codimTailUnion j \ codimTailUnion (j + 1) = codimStratum j`. -/
theorem codimTailUnion_sdiff_succ_eq {S : α → Set X} (hdisj : Pairwise (Disjoint on S))
    (dim : α → ℤ) (d : ℤ) (j : ℕ) :
    codimTailUnion S dim d j \ codimTailUnion S dim d (j + 1) = codimStratum S dim d j := by
  have hsub : d - (j : ℤ) - 1 = d - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
  simpa only [codimTailUnion, codimStratum, hsub] using dimLeUnion_sdiff_pred_eq hdisj dim (d - j)

/-- When `S` covers `X` and `dim a ≤ d` for all `a`, `dimLeUnion S dim k = univ` for `d ≤ k`. -/
theorem dimLeUnion_eq_univ_of_le {S : α → Set X} {dim : α → ℤ} {d k : ℤ}
    (hcov : (⋃ a, S a) = univ) (hdim : ∀ a, dim a ≤ d) (hdk : d ≤ k) :
    dimLeUnion S dim k = univ := by
  rw [← univ_subset_iff, ← hcov]
  exact iUnion_subset fun a ↦ subset_dimLeUnion ((hdim a).trans hdk)

/-- For an `IsIndexOrderedStratification S dim d`, `dimLeUnion S dim d = Set.univ`. -/
@[simp, grind =] theorem dimLeUnion_top_eq_univ [TopologicalSpace X] {S : α → Set X} {dim : α → ℤ}
    {d : ℤ} (h : IsIndexOrderedStratification S dim d) : dimLeUnion S dim d = univ :=
  dimLeUnion_eq_univ_of_le h.1 h.2.2.1 le_rfl

/-- For an `IsIndexOrderedStratification S dim d`, `codimTailUnion S dim d 0 = Set.univ`. -/
@[simp, grind =] theorem codimTailUnion_zero_eq_univ [TopologicalSpace X] {S : α → Set X}
    {dim : α → ℤ} {d : ℤ} (h : IsIndexOrderedStratification S dim d) :
    codimTailUnion S dim d 0 = univ := by simpa [codimTailUnion] using dimLeUnion_top_eq_univ h

/-- When `dim a ≤ d` for all `a`, `dimLevelUnion S dim k = ∅` for `d < k`. -/
theorem dimLevelUnion_eq_empty_of_gt {S : α → Set X} {dim : α → ℤ} {d k : ℤ}
    (hdim : ∀ a, dim a ≤ d) (hk : d < k) : dimLevelUnion S dim k = ∅ := by
  rw [eq_empty_iff_forall_notMem]; rintro x hx
  rcases mem_dimLevelUnion_iff.mp hx with ⟨a, rfl, -⟩
  exact absurd (hdim a) (not_le.mpr hk)

/-- When `S` covers `X` and `dim a ≤ d` for all `a`, `(⋃ j, codimStratum S dim d j) = univ`. -/
theorem iUnion_codimStratum_eq_univ {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (hcov : (⋃ a, S a) = univ) (hdim : ∀ a, dim a ≤ d) :
    (⋃ j : ℕ, codimStratum S dim d j) = univ := by
  have h0 : codimTailUnion S dim d 0 = univ := by
    simpa [codimTailUnion] using dimLeUnion_eq_univ_of_le hcov hdim le_rfl
  rw [← h0, codimTailUnion_eq_biUnion_codimStratum hdim 0]; simp

/-- Complement formula `codimTailUnion S dim d j = (⋃ i < j, codimStratum S dim d i)ᶜ`. -/
theorem codimTailUnion_eq_compl_biUnion [TopologicalSpace X] {S : α → Set X} {dim : α → ℤ}
    {d : ℤ} (h : IsIndexOrderedStratification S dim d) (j : ℕ) :
    codimTailUnion S dim d j = (⋃ (i : ℕ) (_ : i < j), codimStratum S dim d i)ᶜ := by
  ext x
  have huniv : x ∈ ⋃ i : ℕ, codimStratum S dim d i := by
    rw [iUnion_codimStratum_eq_univ h.1 h.2.2.1]; trivial
  rcases mem_iUnion.mp huniv with ⟨m, hxm⟩
  rw [codimTailUnion_eq_biUnion_codimStratum h.2.2.1 j]
  simp only [mem_iUnion, mem_compl_iff]
  refine ⟨fun ⟨i, hji, hxi⟩ ⟨k, hkj, hxk⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · have hik : i = k := by
      by_contra hne
      exact disjoint_left.mp (pairwise_disjoint_codimStratum h.2.1 dim d hne) hxi hxk
    omega
  · exact if hjm : j ≤ m then ⟨m, hjm, hxm⟩ else (hnot ⟨m, by omega, hxm⟩).elim

/-- For an `IsIndexOrderedStratification S dim d`,
`codimTailUnion S dim d 1 = (codimStratum S dim d 0)ᶜ`. -/
theorem codimTailUnion_one_eq_compl_codimStratum_zero [TopologicalSpace X] {S : α → Set X}
    {dim : α → ℤ} {d : ℤ} (h : IsIndexOrderedStratification S dim d) :
    codimTailUnion S dim d 1 = (codimStratum S dim d 0)ᶜ := by
  rw [codimTailUnion_eq_compl_biUnion h 1]; congr 1; ext x; simp

/-- Equivalent form `codimTailUnion S dim d 1 = (dimLevelUnion S dim d)ᶜ`. -/
theorem codimTailUnion_one_eq_compl_topStratum [TopologicalSpace X] {S : α → Set X} {dim : α → ℤ}
    {d : ℤ} (h : IsIndexOrderedStratification S dim d) :
    codimTailUnion S dim d 1 = (dimLevelUnion S dim d)ᶜ := by
  rw [codimTailUnion_one_eq_compl_codimStratum_zero h, codimStratum_zero]

end Filtrations

/-! ### 3. Closure bounds, closed filtrations, and local closedness of strata -/

section CoreTheorems

variable {X α : Type*} [TopologicalSpace X]

/-- Every stratum closure `closure (S a)` is contained in `dimLeUnion S dim (dim a)`. -/
theorem closure_stratum_subset_dimLeUnion {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (a : α) :
    closure (S a) ⊆ dimLeUnion S dim (dim a) := by
  intro x hx
  by_cases hxa : x ∈ S a
  · exact mem_dimLeUnion_iff.mpr ⟨a, le_rfl, hxa⟩
  · rcases mem_iUnion₂.mp (h.2.2.2 a ⟨hx, hxa⟩) with ⟨b, hba, hxb⟩
    exact mem_dimLeUnion_iff.mpr ⟨b, hba.le, hxb⟩

/-- If `(closure (S a) ∩ S b).Nonempty` for `a ≠ b`, then `dim b < dim a`. -/
theorem lt_dim_of_nonempty_closure_inter_of_ne {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) {a b : α} (hne : a ≠ b)
    (hinter : (closure (S a) ∩ S b).Nonempty) : dim b < dim a := by
  rcases hinter with ⟨x, hxcl, hxb⟩
  rcases mem_iUnion₂.mp (h.2.2.2 a ⟨hxcl, disjoint_right.mp (h.2.1 hne) hxb⟩) with ⟨c, hca, hxc⟩
  have hbc : b = c := by by_contra hbc; exact disjoint_left.mp (h.2.1 hbc) hxb hxc
  exact hbc ▸ hca

/-- If `dim a ≤ dim b` and `a ≠ b`, then `closure (S a)` is disjoint from `S b`. -/
theorem disjoint_closure_of_le_of_ne {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) {a b : α} (hle : dim a ≤ dim b) (hne : a ≠ b) :
    Disjoint (closure (S a)) (S b) := by
  rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
  exact fun x hx ↦ absurd (lt_dim_of_nonempty_closure_inter_of_ne h hne ⟨x, hx⟩) (not_lt.mpr hle)

/-- For any `IsIndexOrderedStratification`, `dimLeUnion S dim k` equals `⋃_{dim a ≤ k} closure`. -/
theorem dimLeUnion_eq_biUnion_closure {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (k : ℤ) :
    dimLeUnion S dim k = ⋃ (a : α) (_ : dim a ≤ k), closure (S a) :=
  Subset.antisymm
    (iUnion₂_subset fun a ha _ hx ↦ mem_iUnion₂.mpr ⟨a, ha, subset_closure hx⟩)
    (iUnion₂_subset fun a ha ↦ (closure_stratum_subset_dimLeUnion h a).trans
      (dimLeUnion_mono S dim ha))

/-- Over a finite index type `[Finite α]`, every sublevel union `dimLeUnion S dim k` is closed. -/
theorem isClosed_dimLeUnion [Finite α] {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (k : ℤ) : IsClosed (dimLeUnion S dim k) := by
  rw [dimLeUnion_eq_biUnion_closure h k]
  exact isClosed_iUnion_of_finite fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure

/-- Over a finite index type `[Finite α]`, every tail union `codimTailUnion S dim d j` is closed. -/
theorem isClosed_codimTailUnion [Finite α] {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (j : ℕ) : IsClosed (codimTailUnion S dim d j) :=
  isClosed_dimLeUnion h (d - j)

/-- Over `[Finite α]`, the top-dimensional union `dimLevelUnion S dim d` is open in `X`. -/
theorem isOpen_topStratum [Finite α] {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) : IsOpen (dimLevelUnion S dim d) := by
  rw [← compl_compl (dimLevelUnion S dim d), ← codimTailUnion_one_eq_compl_topStratum h]
  exact (isClosed_codimTailUnion h 1).isOpen_compl

/-- Over `[Finite α]`, `codimStratum S dim d 0` is open in `X`. -/
theorem isOpen_codimStratum_zero [Finite α] {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) : IsOpen (codimStratum S dim d 0) := by
  rw [codimStratum_zero]; exact isOpen_topStratum h

private lemma isClosed_dimLeUnion_sdiff_stratum [Finite α] {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (a : α) :
    IsClosed (dimLeUnion S dim (dim a) \ S a) := by
  have heq : dimLeUnion S dim (dim a) \ S a =
      ⋃ (b : α) (_ : dim b ≤ dim a ∧ b ≠ a), closure (S b) := by
    refine Subset.antisymm (fun x ⟨hxle, hnxa⟩ ↦ ?_) (iUnion₂_subset fun b ⟨hle, hne⟩ ↦ ?_)
    · rcases mem_dimLeUnion_iff.mp hxle with ⟨b, hba, hxb⟩
      exact mem_iUnion₂.mpr ⟨b, ⟨hba, fun heq ↦ hnxa (heq ▸ hxb)⟩, subset_closure hxb⟩
    · exact subset_sdiff.mpr ⟨(closure_stratum_subset_dimLeUnion h b).trans
        (dimLeUnion_mono S dim hle), disjoint_closure_of_le_of_ne h hle hne⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure

/-- Over `[Finite α]`, each stratum `S a` is open in the subspace `dimLeUnion S dim (dim a)`. -/
theorem isOpen_preimage_dimLeUnion_stratum [Finite α] {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (a : α) :
    IsOpen ((Subtype.val : dimLeUnion S dim (dim a) → X) ⁻¹' S a) := by
  rw [isOpen_induced_iff]
  exact ⟨(dimLeUnion S dim (dim a) \ S a)ᶜ, (isClosed_dimLeUnion_sdiff_stratum h a).isOpen_compl,
    by ext ⟨x, hx⟩; simp⟩

/-- Over `[Finite α]`, every stratum `S a` of an `IsIndexOrderedStratification` is locally closed
in `X`. -/
theorem isLocallyClosed_stratum [Finite α] {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (a : α) : IsLocallyClosed (S a) := by
  refine ⟨(dimLeUnion S dim (dim a) \ S a)ᶜ, dimLeUnion S dim (dim a),
    (isClosed_dimLeUnion_sdiff_stratum h a).isOpen_compl, isClosed_dimLeUnion h (dim a), ?_⟩
  have hsub : S a ⊆ dimLeUnion S dim (dim a) := subset_dimLeUnion le_rfl
  ext x; simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
  exact ⟨fun hx ↦ ⟨fun h ↦ h.2 hx, hsub hx⟩,
    fun ⟨hnot, hx⟩ ↦ by by_contra hna; exact hnot ⟨hx, hna⟩⟩

/-- Over `[Finite α]`, every level union `dimLevelUnion S dim k` is locally closed in `X`. -/
theorem isLocallyClosed_dimLevelUnion [Finite α] {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (k : ℤ) :
    IsLocallyClosed (dimLevelUnion S dim k) := by
  refine ⟨(dimLeUnion S dim (k - 1))ᶜ, dimLeUnion S dim k,
    (isClosed_dimLeUnion h (k - 1)).isOpen_compl, isClosed_dimLeUnion h k, ?_⟩
  rw [← dimLeUnion_sdiff_pred_eq h.2.1 dim k, sdiff_eq, inter_comm]

/-- Over `[Finite α]`, every codimension stratum `codimStratum S dim d j` is locally closed. -/
theorem isLocallyClosed_codimStratum [Finite α] {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (j : ℕ) :
    IsLocallyClosed (codimStratum S dim d j) := isLocallyClosed_dimLevelUnion h (d - j)

/-- Over `[Finite α]`, for `dim a = k`, `S a` is open in the subspace `dimLevelUnion S dim k`. -/
theorem isOpen_preimage_dimLevelUnion_stratum [Finite α] {S : α → Set X} {dim : α → ℤ} {d k : ℤ}
    (h : IsIndexOrderedStratification S dim d) {a : α} (ha : dim a = k) :
    IsOpen ((Subtype.val : dimLevelUnion S dim k → X) ⁻¹' S a) := by
  subst ha; rw [isOpen_induced_iff]
  have hsub := dimLevelUnion_subset_dimLeUnion S dim (dim a)
  exact ⟨(dimLeUnion S dim (dim a) \ S a)ᶜ, (isClosed_dimLeUnion_sdiff_stratum h a).isOpen_compl,
    by ext ⟨x, hx⟩; simp [hsub hx]⟩

/-- Unconditionally (without `[Finite α]`), for `dim a = k`, `S a` is closed in the subspace
`dimLevelUnion S dim k`. -/
theorem isClosed_preimage_dimLevelUnion_stratum {S : α → Set X} {dim : α → ℤ} {d k : ℤ}
    (h : IsIndexOrderedStratification S dim d) {a : α} (ha : dim a = k) :
    IsClosed ((Subtype.val : dimLevelUnion S dim k → X) ⁻¹' S a) := by
  subst ha; rw [isClosed_induced_iff]
  refine ⟨closure (S a), isClosed_closure, ?_⟩
  ext ⟨x, hx⟩; simp only [mem_preimage]
  refine ⟨fun hcl ↦ ?_, fun hxa ↦ subset_closure hxa⟩
  rcases mem_dimLevelUnion_iff.mp hx with ⟨b, hba, hxb⟩
  by_cases hab : a = b
  · exact hab ▸ hxb
  · exact (disjoint_left.mp (disjoint_closure_of_le_of_ne h hba.symm.le hab) hcl hxb).elim

/-- Over `[Finite α]`, for `dim a = k`, `S a` is clopen in the subspace `dimLevelUnion S dim k`. -/
theorem isClopen_preimage_dimLevelUnion_stratum [Finite α] {S : α → Set X} {dim : α → ℤ}
    {d k : ℤ} (h : IsIndexOrderedStratification S dim d) {a : α} (ha : dim a = k) :
    IsClopen ((Subtype.val : dimLevelUnion S dim k → X) ⁻¹' S a) :=
  ⟨isClosed_preimage_dimLevelUnion_stratum h ha, isOpen_preimage_dimLevelUnion_stratum h ha⟩

end CoreTheorems

section SubspaceLevelCover

variable {X α : Type*}

/-- In the subspace `dimLevelUnion S dim k`, the pulled-back strata are pairwise disjoint. -/
theorem pairwise_disjoint_preimage_dimLevelUnion_stratum {S : α → Set X}
    (hdisj : Pairwise (Disjoint on S)) (dim : α → ℤ) (k : ℤ) :
    Pairwise (Disjoint on fun a : α ↦ ((Subtype.val : dimLevelUnion S dim k → X) ⁻¹' S a)) :=
  fun _ _ hab ↦ (hdisj hab).preimage Subtype.val

/-- In the subspace `dimLevelUnion S dim k`, the strata `{S a | dim a = k}` cover the whole
subspace. -/
theorem biUnion_preimage_dimLevelUnion_stratum (S : α → Set X) (dim : α → ℤ) (k : ℤ) :
    (⋃ (a : α) (_ : dim a = k), ((Subtype.val : dimLevelUnion S dim k → X) ⁻¹' S a)) = univ := by
  ext ⟨x, hx⟩; simpa using mem_dimLevelUnion_iff.mp hx

end SubspaceLevelCover

/-! ### 4. Thin stratifications (codimension-at-least-two boundary) -/

section ThinSet

variable {X α : Type*}

/-- `codimStratum S dim d 1 = ∅` holds iff every nonempty stratum has `dim a = d` or
`dim a ≤ d - 2`. -/
theorem codimStratum_one_eq_empty_iff {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (hdim : ∀ a, dim a ≤ d) :
    codimStratum S dim d 1 = ∅ ↔ ∀ a, (S a).Nonempty → dim a = d ∨ dim a ≤ d - 2 := by
  rw [eq_empty_iff_forall_notMem]
  refine ⟨fun hemp a ⟨x, hxa⟩ ↦ ?_, fun hgap x hx ↦ ?_⟩
  · have hle := hdim a
    exact if heq : dim a = d - 1 then
      (hemp x (mem_codimStratum_iff.mpr ⟨a, by omega, hxa⟩)).elim else by omega
  · rcases mem_codimStratum_iff.mp hx with ⟨a, ha, hxa⟩
    rcases hgap a ⟨x, hxa⟩ with hd | hle <;> omega

/-- When `∀ a, dim a = d ∨ dim a ≤ d - 2`, the codimension-`1` stratum vanishes. -/
theorem codimStratum_one_eq_empty_of_thin {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (hthin : ∀ a, dim a = d ∨ dim a ≤ d - 2) : codimStratum S dim d 1 = ∅ :=
  (codimStratum_one_eq_empty_iff fun a ↦ (hthin a).elim (fun h ↦ h.le) (fun h ↦ by omega)).mpr
    fun a _ ↦ hthin a

end ThinSet

section ThinStratifications

variable {X α : Type*} [TopologicalSpace X]

/-- When `codimStratum S dim d 1 = ∅`, `(dimLevelUnion S dim d)ᶜ = codimTailUnion S dim d 2`. -/
theorem compl_topStratum_eq_codimTailUnion_two_of_codimStratum_one_eq_empty {S : α → Set X}
    {dim : α → ℤ} {d : ℤ} (h : IsIndexOrderedStratification S dim d)
    (hemp : codimStratum S dim d 1 = ∅) :
    (dimLevelUnion S dim d)ᶜ = codimTailUnion S dim d 2 := by
  rw [← codimTailUnion_one_eq_compl_topStratum h, codimTailUnion_eq_union_succ S dim d 1, hemp,
    union_empty]

/-- Under `∀ a, dim a = d ∨ dim a ≤ d - 2`,
`(dimLevelUnion S dim d)ᶜ = codimTailUnion S dim d 2`. -/
theorem compl_topStratum_eq_codimTailUnion_two {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (hthin : ∀ a, dim a = d ∨ dim a ≤ d - 2) :
    (dimLevelUnion S dim d)ᶜ = codimTailUnion S dim d 2 :=
  compl_topStratum_eq_codimTailUnion_two_of_codimStratum_one_eq_empty h
    (codimStratum_one_eq_empty_of_thin hthin)

/-- Equivalent codimension-`0` complement form `(codimStratum S dim d 0)ᶜ = codimTailUnion 2`. -/
theorem compl_codimStratum_zero_eq_codimTailUnion_two {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (hthin : ∀ a, dim a = d ∨ dim a ≤ d - 2) :
    (codimStratum S dim d 0)ᶜ = codimTailUnion S dim d 2 := by
  rw [codimStratum_zero, compl_topStratum_eq_codimTailUnion_two h hthin]

/-- Over `[Finite α]`, under `∀ a, dim a = d ∨ dim a ≤ d - 2`, `(dimLevelUnion S dim d)ᶜ` is
closed in `X`. -/
theorem isClosed_compl_topStratum_of_thin [Finite α] {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (hthin : ∀ a, dim a = d ∨ dim a ≤ d - 2) :
    IsClosed (dimLevelUnion S dim d)ᶜ := by
  rw [compl_topStratum_eq_codimTailUnion_two h hthin]; exact isClosed_codimTailUnion h 2

end ThinStratifications

/-! ### 5. Continuous preimage and fiber pullback invariance -/

section PreimageSet

variable {Z X α : Type*}

@[simp] theorem dimLevelUnion_preimage (f : Z → X) (S : α → Set X) (dim : α → ℤ) (k : ℤ) :
    dimLevelUnion (fun a ↦ f ⁻¹' S a) dim k = f ⁻¹' dimLevelUnion S dim k := by
  ext z; simp [mem_dimLevelUnion_iff]

@[simp] theorem dimLeUnion_preimage (f : Z → X) (S : α → Set X) (dim : α → ℤ) (k : ℤ) :
    dimLeUnion (fun a ↦ f ⁻¹' S a) dim k = f ⁻¹' dimLeUnion S dim k := by
  ext z; simp [mem_dimLeUnion_iff]

@[simp] theorem codimStratum_preimage (f : Z → X) (S : α → Set X) (dim : α → ℤ) (d : ℤ) (j : ℕ) :
    codimStratum (fun a ↦ f ⁻¹' S a) dim d j = f ⁻¹' codimStratum S dim d j := by
  ext z; simp [mem_codimStratum_iff]

@[simp] theorem codimTailUnion_preimage (f : Z → X) (S : α → Set X) (dim : α → ℤ) (d : ℤ)
    (j : ℕ) : codimTailUnion (fun a ↦ f ⁻¹' S a) dim d j = f ⁻¹' codimTailUnion S dim d j := by
  ext z; simp [mem_codimTailUnion_iff]

end PreimageSet

section PreimageTop

variable {Z X P α : Type*} [TopologicalSpace Z] [TopologicalSpace X]

/-- Continuous preimage invariance of `IsSubsetIndexStratification`. -/
theorem IsSubsetIndexStratification.preimage {Y : Set X} {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsSubsetIndexStratification Y S dim d) {f : Z → X} (hf : Continuous f) :
    IsSubsetIndexStratification (f ⁻¹' Y) (fun a ↦ f ⁻¹' S a) dim d := by
  refine ⟨by rw [← preimage_iUnion, h.1], fun i j hij ↦ (h.2.1 hij).preimage f, h.2.2.1,
    fun a z ⟨⟨hzcl, hzY⟩, hnza⟩ ↦ ?_⟩
  rcases mem_iUnion₂.mp (h.2.2.2 a ⟨⟨hf.closure_preimage_subset (S a) hzcl, hzY⟩, hnza⟩) with
    ⟨b, hba, hzb⟩
  exact mem_iUnion₂.mpr ⟨b, hba, hzb⟩

/-- Continuous preimage invariance of `IsIndexOrderedStratification`. -/
theorem IsIndexOrderedStratification.preimage {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) {f : Z → X} (hf : Continuous f) :
    IsIndexOrderedStratification (fun a ↦ f ⁻¹' S a) dim d := by
  rw [← isSubsetIndexStratification_univ_iff] at h ⊢; simpa using h.preimage hf

/-- Restricting an `IsIndexOrderedStratification S dim d` on `X` to any fiber `π ⁻¹' {p}` gives an
`IsIndexOrderedStratification` on the fiber subspace. -/
theorem IsIndexOrderedStratification.fiber {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (π : X → P) (p : P) :
    IsIndexOrderedStratification (fun a ↦ (Subtype.val : π ⁻¹' {p} → X) ⁻¹' S a) dim d :=
  h.preimage continuous_subtype_val

/-- Restricting an `IsIndexOrderedStratification S dim d` on `X` by intersecting each stratum with
a fiber `π ⁻¹' {p}` yields a `IsSubsetIndexStratification` of `π ⁻¹' {p}` in `X`. -/
theorem IsIndexOrderedStratification.subsetFiber {S : α → Set X} {dim : α → ℤ} {d : ℤ}
    (h : IsIndexOrderedStratification S dim d) (π : X → P) (p : P) :
    IsSubsetIndexStratification (π ⁻¹' {p}) (fun a ↦ S a ∩ π ⁻¹' {p}) dim d := by
  rw [isSubsetIndexStratification_iff_subspace]
  refine ⟨by rw [← iUnion_inter, h.1, univ_inter], ?_⟩
  have heq : (fun a ↦ (Subtype.val : π ⁻¹' {p} → X) ⁻¹' (S a ∩ π ⁻¹' {p})) =
      fun a ↦ (Subtype.val : π ⁻¹' {p} → X) ⁻¹' S a := by ext a ⟨x, hx⟩; simp
  rw [heq]; exact h.fiber π p

end PreimageTop

/-! ### 6. Coarsening and re-indexing of strata -/

section ReindexSet

variable {X α β : Type*}

/-- Grouped stratum family `(reindexStrata g S) b = ⋃_{g a = b} S a` along `g : α → β`. -/
def reindexStrata (g : α → β) (S : α → Set X) (b : β) : Set X := ⋃ (a : α) (_ : g a = b), S a

theorem reindexStrata_def (g : α → β) (S : α → Set X) (b : β) :
    reindexStrata g S b = ⋃ (a : α) (_ : g a = b), S a := by rfl

@[grind =] theorem mem_reindexStrata_iff {g : α → β} {S : α → Set X} {b : β} {x : X} :
    x ∈ reindexStrata g S b ↔ ∃ a, g a = b ∧ x ∈ S a := by simp [reindexStrata]

@[simp, grind =] theorem reindexStrata_dim_eq_dimLevelUnion (S : α → Set X) (dim : α → ℤ) :
    reindexStrata dim S = dimLevelUnion S dim := by rfl

end ReindexSet

section Coarsening

variable {X α β : Type*} [TopologicalSpace X]

/-- Coarsening criterion under explicit fiberwise closure distribution
`closure (reindexStrata g S b) = ⋃_{g a = b} closure (S a)`. -/
theorem isIndexOrderedStratification_reindexStrata_of_closure_eq {S : α → Set X}
    (hcov : (⋃ a, S a) = univ) (hdisj : Pairwise (Disjoint on S)) {g : α → β} {dim' : β → ℤ}
    {d : ℤ} (hdim' : ∀ b, dim' b ≤ d)
    (hcl : ∀ b, closure (reindexStrata g S b) = ⋃ (a : α) (_ : g a = b), closure (S a))
    (hbdry : ∀ a, closure (S a) \ S a ⊆ ⋃ (a' : α) (_ : dim' (g a') < dim' (g a)), S a') :
    IsIndexOrderedStratification (reindexStrata g S) dim' d := by
  refine ⟨?_, ?_, hdim', fun b x ⟨hxcl, hnxb⟩ ↦ ?_⟩
  · rw [← univ_subset_iff, ← hcov]
    exact iUnion_subset fun a x hxa ↦ mem_iUnion.mpr ⟨g a, mem_reindexStrata_iff.mpr ⟨a, rfl, hxa⟩⟩
  · intro b₁ b₂ hb; rw [Function.onFun, disjoint_left]; intro x hx₁ hx₂
    rcases mem_reindexStrata_iff.mp hx₁ with ⟨a₁, ha₁, hxa₁⟩
    rcases mem_reindexStrata_iff.mp hx₂ with ⟨a₂, ha₂, hxa₂⟩
    exact disjoint_left.mp (hdisj fun h ↦ hb (ha₁.symm.trans ((congrArg g h).trans ha₂))) hxa₁ hxa₂
  · rcases mem_iUnion₂.mp (hcl b ▸ hxcl) with ⟨a, rfl, hxcla⟩
    have hnxa : x ∉ S a := fun hxa ↦ hnxb (mem_reindexStrata_iff.mpr ⟨a, rfl, hxa⟩)
    rcases mem_iUnion₂.mp (hbdry a ⟨hxcla, hnxa⟩) with ⟨a', hlt, hxa'⟩
    exact mem_iUnion₂.mpr ⟨g a', hlt, mem_reindexStrata_iff.mpr ⟨a', rfl, hxa'⟩⟩

/-- Over `[Finite α]`, grouping strata `reindexStrata g S` along `g : α → β` with `dim' : β → ℤ`
satisfying `dim' b ≤ d` and `closure (S a) \ S a ⊆ ⋃_{dim' (g a') < dim' (g a)} S a'` yields an
`IsIndexOrderedStratification`. -/
theorem isIndexOrderedStratification_reindexStrata [Finite α] {S : α → Set X}
    (hcov : (⋃ a, S a) = univ) (hdisj : Pairwise (Disjoint on S)) {g : α → β} {dim' : β → ℤ}
    {d : ℤ} (hdim' : ∀ b, dim' b ≤ d)
    (hbdry : ∀ a, closure (S a) \ S a ⊆ ⋃ (a' : α) (_ : dim' (g a') < dim' (g a)), S a') :
    IsIndexOrderedStratification (reindexStrata g S) dim' d :=
  isIndexOrderedStratification_reindexStrata_of_closure_eq hcov hdisj hdim'
    (fun b ↦ by simp only [reindexStrata_def, closure_iUnion_of_finite]) hbdry

/-- Over `[Finite α]`, grouping an `IsIndexOrderedStratification S dim d` by dimension into
`dimLevelUnion S dim` with clamped index `k ↦ min k d` yields an `IsIndexOrderedStratification`. -/
theorem isIndexOrderedStratification_dimLevelUnion [Finite α] {S : α → Set X} {dim : α → ℤ}
    {d : ℤ} (h : IsIndexOrderedStratification S dim d) :
    IsIndexOrderedStratification (dimLevelUnion S dim) (fun k ↦ min k d) d := by
  rw [← reindexStrata_dim_eq_dimLevelUnion]
  refine isIndexOrderedStratification_reindexStrata h.1 h.2.1 (fun k ↦ min_le_right k d) fun a ↦ ?_
  refine (h.2.2.2 a).trans (iUnion₂_subset fun a' hlt _ hx ↦ mem_iUnion₂.mpr ⟨a', ?_, hx⟩)
  rw [min_eq_left (h.2.2.1 a'), min_eq_left (h.2.2.1 a)]; exact hlt

/-- Grouping an `IsIndexOrderedStratification S dim d` into `codimStratum S dim d` indexed by `ℕ`
yields an `IsIndexOrderedStratification` whenever every sublevel union `dimLeUnion S dim k` is
closed. -/
theorem isIndexOrderedStratification_codimStratum_of_isClosed {S : α → Set X} {dim : α → ℤ}
    {d : ℤ} (h : IsIndexOrderedStratification S dim d)
    (hcl : ∀ k, IsClosed (dimLeUnion S dim k)) :
    IsIndexOrderedStratification (codimStratum S dim d) (fun j : ℕ ↦ d - j) d := by
  refine ⟨iUnion_codimStratum_eq_univ h.1 h.2.2.1, pairwise_disjoint_codimStratum h.2.1 dim d,
    fun j ↦ sub_le_self d (Nat.cast_nonneg j), fun j x ⟨hxcl, hnxj⟩ ↦ ?_⟩
  have hmem : x ∈ codimTailUnion S dim d j :=
    (hcl (d - j)).closure_subset_iff.mpr (dimLevelUnion_subset_dimLeUnion S dim (d - j)) hxcl
  rw [codimTailUnion_eq_union_succ] at hmem
  rcases hmem with htail | hxj
  · rw [codimTailUnion_eq_biUnion_codimStratum h.2.2.1 (j + 1)] at htail
    rcases mem_iUnion₂.mp htail with ⟨i, hij, hxi⟩
    exact mem_iUnion₂.mpr ⟨i, by dsimp only; omega, hxi⟩
  · exact (hnxj hxj).elim

/-- Over `[Finite α]`, `codimStratum S dim d` forms an `IsIndexOrderedStratification` indexed by
`ℕ` with index `j ↦ d - j`. -/
theorem isIndexOrderedStratification_codimStratum [Finite α] {S : α → Set X} {dim : α → ℤ}
    {d : ℤ} (h : IsIndexOrderedStratification S dim d) :
    IsIndexOrderedStratification (codimStratum S dim d) (fun j : ℕ ↦ d - j) d :=
  isIndexOrderedStratification_codimStratum_of_isClosed h (isClosed_dimLeUnion h)

end Coarsening

/-! ### 7. Bridge to and strict separation from `IsFrontierStratification` -/

section FrontierBridge

variable {X α : Type*} [TopologicalSpace X]

/-- Every `IsFrontierStratification univ S` whose index map `dim : α → ℤ` satisfies `dim a ≤ d`
and strict specialization drop `a ≠ b → S b ⊆ closure (S a) → dim b < dim a` is an
`IsIndexOrderedStratification S dim d`. -/
theorem IsFrontierStratification.isIndexOrderedStratification {S : α → Set X}
    (hf : IsFrontierStratification univ S) {dim : α → ℤ} {d : ℤ} (hdim : ∀ a, dim a ≤ d)
    (hdrop : ∀ a b, a ≠ b → S b ⊆ closure (S a) → dim b < dim a) :
    IsIndexOrderedStratification S dim d := by
  rcases isFrontierStratification_iff.mp hf with ⟨hunion, hdisj, hcl⟩
  refine ⟨hunion, hdisj, hdim, fun a x ⟨hxcl, hnxa⟩ ↦ ?_⟩
  rcases hcl a with ⟨B, hB⟩
  rw [inter_univ] at hB
  rcases mem_iUnion₂.mp (hB ▸ hxcl) with ⟨b, hbB, hxb⟩
  exact mem_iUnion₂.mpr ⟨b,
    hdrop a b (fun heq ↦ hnxa (heq ▸ hxb)) (hB.symm ▸ fun y hy ↦ mem_iUnion₂.mpr ⟨b, hbB, hy⟩),
    hxb⟩

/-- Two-stratum partition of `ℝ` into `Set.Ioo 0 1` and `(Set.Ioo 0 1)ᶜ` separating
`IsIndexOrderedStratification` from `IsFrontierStratification`. -/
def unitIntervalComplStrata : Fin 2 → Set ℝ | 0 => Ioo 0 1 | 1 => (Ioo 0 1)ᶜ

theorem unitIntervalComplStrata_def (i : Fin 2) :
    unitIntervalComplStrata i = match i with | 0 => Ioo 0 1 | 1 => (Ioo 0 1)ᶜ := by rfl

@[simp, grind =] theorem unitIntervalComplStrata_zero : unitIntervalComplStrata 0 = Ioo 0 1 := by
  rfl

@[simp, grind =] theorem unitIntervalComplStrata_one : unitIntervalComplStrata 1 = (Ioo 0 1)ᶜ := by
  rfl

/-- Dimension assignment `0 ↦ 1`, `1 ↦ 0` for `unitIntervalComplStrata`. -/
def unitIntervalComplDim : Fin 2 → ℤ | 0 => 1 | 1 => 0

theorem unitIntervalComplDim_def (i : Fin 2) :
    unitIntervalComplDim i = match i with | 0 => 1 | 1 => 0 := by rfl

@[simp, grind =] theorem unitIntervalComplDim_zero : unitIntervalComplDim 0 = 1 := by rfl

@[simp, grind =] theorem unitIntervalComplDim_one : unitIntervalComplDim 1 = 0 := by rfl

/-- `unitIntervalComplStrata` with `unitIntervalComplDim` and `d = 1` is an
`IsIndexOrderedStratification` of `ℝ`. -/
theorem isIndexOrderedStratification_unitIntervalComplStrata :
    IsIndexOrderedStratification unitIntervalComplStrata unitIntervalComplDim 1 := by
  refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> decide, fun i x ⟨hxcl, hnxi⟩ ↦ ?_⟩
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]
    exact if hx : x ∈ Ioo (0 : ℝ) 1 then ⟨0, hx⟩ else ⟨1, hx⟩
  · intro i j hij; rw [Function.onFun, disjoint_left]; intro x hxi hxj
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | exact hxj hxi | exact hxi hxj
  · fin_cases i
    · exact mem_iUnion₂.mpr ⟨1, by decide, hnxi⟩
    · have hclosed : IsClosed (unitIntervalComplStrata 1) := isOpen_Ioo.isClosed_compl
      exact (hnxi (hclosed.closure_subset hxcl)).elim

/-- `unitIntervalComplStrata` is NOT an `IsFrontierStratification` of `ℝ`. -/
theorem not_isFrontierStratification_unitIntervalComplStrata :
    ¬ IsFrontierStratification univ unitIntervalComplStrata := by
  intro hf
  have hinc := isFrontierStratification_iff_inter_closure_subset.mp hf
  have hnonempty : (unitIntervalComplStrata 1 ∩ closure (unitIntervalComplStrata 0)).Nonempty := by
    refine ⟨0, by simp, ?_⟩
    rw [unitIntervalComplStrata_zero, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  have htwo : (2 : ℝ) ∈ closure (unitIntervalComplStrata 0) :=
    hinc.2.2 1 0 hnonempty (show (2 : ℝ) ∈ (Ioo 0 1)ᶜ by simp)
  rw [unitIntervalComplStrata_zero, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at htwo
  linarith [htwo.2]

/-- Explicit separation witness on `ℝ`: an `IsIndexOrderedStratification` that is not an
`IsFrontierStratification`. -/
theorem exists_isIndexOrderedStratification_not_isFrontierStratification :
    ∃ (S : Fin 2 → Set ℝ) (dim : Fin 2 → ℤ),
      IsIndexOrderedStratification S dim 1 ∧ ¬ IsFrontierStratification univ S :=
  ⟨unitIntervalComplStrata, unitIntervalComplDim,
    isIndexOrderedStratification_unitIntervalComplStrata,
    not_isFrontierStratification_unitIntervalComplStrata⟩

end FrontierBridge

/-! ### 8. Euclidean witnesses and infinite-index sharpness counterexample -/

section Witnesses

/-- Punctured-plane stratification `(ℝ × ℝ) \ {(0, 0)}` and `{(0, 0)}` of `ℝ × ℝ`. -/
def puncturedPlaneStrata : Fin 2 → Set (ℝ × ℝ) | 0 => {(0, 0)}ᶜ | 1 => {(0, 0)}

theorem puncturedPlaneStrata_def (i : Fin 2) :
    puncturedPlaneStrata i = match i with | 0 => {(0, 0)}ᶜ | 1 => {(0, 0)} := by rfl

@[simp, grind =] theorem puncturedPlaneStrata_zero : puncturedPlaneStrata 0 = {(0, 0)}ᶜ := by rfl

@[simp, grind =] theorem puncturedPlaneStrata_one : puncturedPlaneStrata 1 = {(0, 0)} := by rfl

/-- Dimension map `0 ↦ 2`, `1 ↦ 0` for `puncturedPlaneStrata`. -/
def puncturedPlaneDim : Fin 2 → ℤ | 0 => 2 | 1 => 0

theorem puncturedPlaneDim_def (i : Fin 2) :
    puncturedPlaneDim i = match i with | 0 => 2 | 1 => 0 := by rfl

@[simp, grind =] theorem puncturedPlaneDim_zero : puncturedPlaneDim 0 = 2 := by rfl

@[simp, grind =] theorem puncturedPlaneDim_one : puncturedPlaneDim 1 = 0 := by rfl

/-- Swapped dimension map `0 ↦ 0`, `1 ↦ 2` breaking `IsIndexOrderedStratification`. -/
def puncturedPlaneSwappedDim : Fin 2 → ℤ | 0 => 0 | 1 => 2

theorem puncturedPlaneSwappedDim_def (i : Fin 2) :
    puncturedPlaneSwappedDim i = match i with | 0 => 0 | 1 => 2 := by rfl

@[simp, grind =] theorem puncturedPlaneSwappedDim_zero : puncturedPlaneSwappedDim 0 = 0 := by rfl

@[simp, grind =] theorem puncturedPlaneSwappedDim_one : puncturedPlaneSwappedDim 1 = 2 := by rfl

private lemma origin_mem_closure_puncturedPlaneStrata_zero :
    ((0 : ℝ), (0 : ℝ)) ∈ closure (puncturedPlaneStrata 0) := by
  rw [Metric.mem_closure_iff]; intro ε hε
  refine ⟨(ε / 2, 0), ?_, ?_⟩
  · simp only [puncturedPlaneStrata_zero, mem_compl_iff, mem_singleton_iff, Prod.mk.injEq]
    intro h; linarith [h.1]
  · rw [Prod.dist_eq]
    have hdist : dist (0 : ℝ) (ε / 2) = ε / 2 := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)]
    rw [hdist, dist_self, max_eq_left (half_pos hε).le]; exact half_lt_self hε

/-- `puncturedPlaneStrata` with `puncturedPlaneDim` and `d = 2` is a thin codimension-`2`
`IsIndexOrderedStratification` of `ℝ × ℝ`. -/
theorem isIndexOrderedStratification_puncturedPlaneStrata :
    IsIndexOrderedStratification puncturedPlaneStrata puncturedPlaneDim 2 ∧
      ∀ a, puncturedPlaneDim a = 2 ∨ puncturedPlaneDim a ≤ 2 - 2 := by
  refine ⟨⟨?_, ?_, fun i ↦ by fin_cases i <;> decide, fun i p ⟨hpcl, hnpi⟩ ↦ ?_⟩,
    fun i ↦ by fin_cases i <;> decide⟩
  · ext p; simp only [mem_iUnion, mem_univ, iff_true]
    exact if hp : p = (0, 0) then ⟨1, hp⟩ else ⟨0, hp⟩
  · intro i j hij; rw [Function.onFun, disjoint_left]; intro p hpi hpj
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | exact hpj hpi | exact hpi hpj
  · fin_cases i
    · have hp0 : p = (0, 0) := by simpa using hnpi
      exact mem_iUnion₂.mpr ⟨1, by decide, hp0⟩
    · have hclosed : IsClosed (puncturedPlaneStrata 1) := isClosed_singleton
      exact (hnpi (hclosed.closure_subset hpcl)).elim

/-- `puncturedPlaneStrata` is also a frontier stratification of `ℝ × ℝ`. -/
theorem isFrontierStratification_puncturedPlaneStrata :
    IsFrontierStratification univ puncturedPlaneStrata := by
  have hstrat := isIndexOrderedStratification_puncturedPlaneStrata.1
  refine isFrontierStratification_iff.mpr ⟨hstrat.1, hstrat.2.1, fun i ↦ ?_⟩
  fin_cases i
  · refine ⟨univ, (inter_univ _).trans (Subset.antisymm (fun _ _ ↦ by simp [hstrat.1]) ?_)⟩
    rw [biUnion_univ, hstrat.1]; intro p _
    exact if hp : p = (0, 0) then hp ▸ origin_mem_closure_puncturedPlaneStrata_zero
      else subset_closure hp
  · exact ⟨{1}, by simp⟩

/-- Swapping the dimensions of `puncturedPlaneStrata` breaks `IsIndexOrderedStratification`. -/
theorem not_isIndexOrderedStratification_puncturedPlaneSwappedDim :
    ¬ IsIndexOrderedStratification puncturedPlaneStrata puncturedPlaneSwappedDim 2 := by
  intro h
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ closure (puncturedPlaneStrata 0) \ puncturedPlaneStrata 0 :=
    ⟨origin_mem_closure_puncturedPlaneStrata_zero, by simp⟩
  rcases mem_iUnion₂.mp (h.2.2.2 0 hmem) with ⟨b, hlt, -⟩
  fin_cases b <;> simp at hlt

/-- Combined positive and negative witnesses for `IsIndexOrderedStratification` on `ℝ × ℝ`. -/
theorem exists_isIndexOrderedStratification_and_not :
    (∃ (S : Fin 2 → Set (ℝ × ℝ)) (dim : Fin 2 → ℤ),
        IsIndexOrderedStratification S dim 2 ∧ (∀ a, dim a = 2 ∨ dim a ≤ 2 - 2)) ∧
      ∃ (S : Fin 2 → Set (ℝ × ℝ)) (dim : Fin 2 → ℤ),
        ¬ IsIndexOrderedStratification S dim 2 :=
  ⟨⟨puncturedPlaneStrata, puncturedPlaneDim, isIndexOrderedStratification_puncturedPlaneStrata⟩,
    ⟨puncturedPlaneStrata, puncturedPlaneSwappedDim,
      not_isIndexOrderedStratification_puncturedPlaneSwappedDim⟩⟩

/-- Infinite-index strata on `ℝ`: singletons `{1 / (n + 1 : ℝ)}` (`Sum.inl n`) of dimension `0`
together with the complement `ℝ \ ⋃ n, {1 / (n + 1 : ℝ)}` (`Sum.inr ()`) of dimension `1`. -/
noncomputable def harmonicSingletonStrata : (ℕ ⊕ Unit) → Set ℝ
  | Sum.inl n => {(1 : ℝ) / ((n : ℝ) + 1)}
  | Sum.inr () => (⋃ n : ℕ, ({(1 : ℝ) / ((n : ℝ) + 1)} : Set ℝ))ᶜ

theorem harmonicSingletonStrata_def (a : ℕ ⊕ Unit) :
    harmonicSingletonStrata a = match a with
      | Sum.inl n => {(1 : ℝ) / ((n : ℝ) + 1)}
      | Sum.inr () => (⋃ n : ℕ, ({(1 : ℝ) / ((n : ℝ) + 1)} : Set ℝ))ᶜ := by rfl

@[simp, grind =] theorem harmonicSingletonStrata_inl (n : ℕ) :
    harmonicSingletonStrata (Sum.inl n) = {(1 : ℝ) / ((n : ℝ) + 1)} := by rfl

@[simp, grind =] theorem harmonicSingletonStrata_inr :
    harmonicSingletonStrata (Sum.inr ()) =
      (⋃ n : ℕ, ({(1 : ℝ) / ((n : ℝ) + 1)} : Set ℝ))ᶜ := by rfl

/-- Dimension assignment `Sum.inl n ↦ 0` and `Sum.inr () ↦ 1` for `harmonicSingletonStrata`. -/
def harmonicSingletonDim : (ℕ ⊕ Unit) → ℤ | Sum.inl _ => 0 | Sum.inr () => 1

theorem harmonicSingletonDim_def (a : ℕ ⊕ Unit) :
    harmonicSingletonDim a = match a with | Sum.inl _ => 0 | Sum.inr () => 1 := by rfl

@[simp, grind =] theorem harmonicSingletonDim_inl (n : ℕ) :
    harmonicSingletonDim (Sum.inl n) = 0 := by rfl

@[simp, grind =] theorem harmonicSingletonDim_inr : harmonicSingletonDim (Sum.inr ()) = 1 := by rfl

/-- `harmonicSingletonStrata` with `harmonicSingletonDim` and `d = 1` is an infinite-index
`IsIndexOrderedStratification` of `ℝ`. -/
theorem isIndexOrderedStratification_harmonicSingletonStrata :
    IsIndexOrderedStratification harmonicSingletonStrata harmonicSingletonDim 1 := by
  refine ⟨?_, ?_, fun a ↦ by rcases a with _ | ⟨⟩; exacts [zero_le_one, le_rfl], ?_⟩
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ n : ℕ, ({(1 : ℝ) / ((n : ℝ) + 1)} : Set ℝ)
    · rcases mem_iUnion.mp hx with ⟨n, hxn⟩; exact ⟨Sum.inl n, hxn⟩
    · exact ⟨Sum.inr (), hx⟩
  · intro a b hab; rw [Function.onFun, disjoint_left]; intro x hxa hxb
    rcases a with m | ⟨⟩ <;> rcases b with n | ⟨⟩
    · simp only [harmonicSingletonStrata_inl, mem_singleton_iff] at hxa hxb
      have heq := hxa.symm.trans hxb
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmnR : (m : ℝ) + 1 = (n : ℝ) + 1 := by field_simp [hm.ne', hn.ne'] at heq; linarith
      have hmn : m = n := by exact_mod_cast add_right_cancel hmnR
      exact hab (hmn ▸ rfl)
    · exact hxb (mem_iUnion.mpr ⟨m, hxa⟩)
    · exact hxa (mem_iUnion.mpr ⟨n, hxb⟩)
    · exact hab rfl
  · rintro (n | ⟨⟩) x ⟨hxcl, hnxa⟩
    · have hclosed : IsClosed (harmonicSingletonStrata (Sum.inl n)) := isClosed_singleton
      exact (hnxa (hclosed.closure_subset hxcl)).elim
    · rw [harmonicSingletonStrata_inr, mem_compl_iff, not_not] at hnxa
      rcases mem_iUnion.mp hnxa with ⟨n, hxn⟩
      exact mem_iUnion₂.mpr ⟨Sum.inl n, zero_lt_one, hxn⟩

/-- Infinite-index sharpness counterexample: `dimLeUnion harmonicSingletonStrata ... 0` is NOT
closed in `ℝ`, proving that `[Finite α]` is sharp for `isClosed_dimLeUnion`. -/
theorem not_isClosed_dimLeUnion_harmonicSingletonStrata :
    ¬ IsClosed (dimLeUnion harmonicSingletonStrata harmonicSingletonDim 0) := by
  intro hclosed
  have hzero_cl :
      (0 : ℝ) ∈ closure (dimLeUnion harmonicSingletonStrata harmonicSingletonDim 0) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨1 / ((n : ℝ) + 1), mem_dimLeUnion_iff.mpr ⟨Sum.inl n, le_rfl, rfl⟩, ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr hn1), div_lt_iff₀ hn1]
    have hgt : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    linarith
  rcases mem_dimLeUnion_iff.mp (hclosed.closure_subset hzero_cl) with ⟨n | ⟨⟩, hle, hmem⟩
  · simp only [harmonicSingletonStrata_inl, mem_singleton_iff] at hmem
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · rw [harmonicSingletonDim_inr] at hle; omega

/-- Correspondingly, the top-dimensional stratum of `harmonicSingletonStrata` is NOT open in `ℝ`. -/
theorem not_isOpen_topStratum_harmonicSingletonStrata :
    ¬ IsOpen (dimLevelUnion harmonicSingletonStrata harmonicSingletonDim 1) := by
  intro hopen; apply not_isClosed_dimLeUnion_harmonicSingletonStrata
  have heq : dimLeUnion harmonicSingletonStrata harmonicSingletonDim 0 =
      (dimLevelUnion harmonicSingletonStrata harmonicSingletonDim 1)ᶜ := by
    simpa [codimTailUnion] using
      codimTailUnion_one_eq_compl_topStratum isIndexOrderedStratification_harmonicSingletonStrata
  rw [heq]; exact hopen.isClosed_compl

end Witnesses

end PaperLib.TopologicalSpace
