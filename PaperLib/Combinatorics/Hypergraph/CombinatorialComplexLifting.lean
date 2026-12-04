module

public import PaperLib.Combinatorics.Hypergraph.CombinatorialComplex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Graph Lifting for Combinatorial Complexes: Induced Cycles and Simple Paths

This module formalizes loop-based (induced-cycle) and path-based graph lifting constructions into
`CombinatorialComplex` following Hajij et al. (2023), together with rank-fiber characterizations,
the universal combinatorial dimension bound `dim ≤ 2`, attainability of `dim = 2`, subcomplex
monotonicity, and concrete separation witnesses on `SimpleGraph.cycleGraph 3`, `⊥`, and
`SimpleGraph.pathGraph 3`.

## Main declarations

- `SimpleGraph.cellLiftCC`: shared `2`-dimensional combinatorial complex constructor adjoining a
  family `faces` of finite subsets of cardinality at least `3` as rank-`2` cells over the vertices
  and edges of `G`.
- `SimpleGraph.IsInducedCycleSet`, `SimpleGraph.loopLiftCC`, `SimpleGraph.inducedCycleCC`,
  `SimpleGraph.loopLiftCC_rankCells_zero`, `SimpleGraph.loopLiftCC_rankCells_one`,
  `SimpleGraph.loopLiftCC_rankCells_two`, `SimpleGraph.loopLiftCC_dim_le_two`,
  `SimpleGraph.loopLiftCC_dim_eq_two`: induced-cycle vertex sets, loop-based graph lifting, full
  induced-cycle complex, rank-fiber characterizations, dimension bounds, and witnesses on
  `cycleGraph 3` (`dim = 2`) and `⊥` (`dim = 0`).
- `SimpleGraph.IsSimplePathVertexSet`, `SimpleGraph.pathLiftCC`,
  `SimpleGraph.pathLiftCC_rankCells_zero`, `SimpleGraph.pathLiftCC_rankCells_one`,
  `SimpleGraph.pathLiftCC_rankCells_two`, `SimpleGraph.pathLiftCC_dim_le_two`,
  `SimpleGraph.pathLiftCC_dim_eq_two`, `SimpleGraph.isSubcomplex_pathLiftCC_mono_sources`:
  source-rooted `k`-vertex simple path sets, path-based lifting for `3 ≤ k`, rank-fiber
  characterizations, source monotonicity, and separation witness on `pathGraph 3` (`dim = 2` for
  `pathLiftCC` vs `rankCells 2 = ∅` for `inducedCycleCC`).
-/

public section

namespace SimpleGraph

section CellLift

variable {S : Type*}

/-- Canonical `2`-dimensional combinatorial complex over `G : SimpleGraph S` adjoining a family
`faces : Set (Set S)` of finite sets of cardinality at least `3` as rank-`2` cells. -/
@[expose] noncomputable def cellLiftCC (G : SimpleGraph S) (faces : Set (Set S))
    (hfaces : ∀ C ∈ faces, C.Finite ∧ 3 ≤ C.ncard) : CombinatorialComplex S where
  cells := (Set.range (fun s : S ↦ ({s} : Set S)) ∪ {e : Set S | ∃ u w, G.Adj u w ∧ e = {u, w}}) ∪
    faces
  nonempty_of_mem_cells := by
    rintro x ((⟨s, rfl⟩ | ⟨u, w, _, rfl⟩) | hx)
    · exact ⟨s, rfl⟩
    · exact ⟨u, Set.mem_insert u {w}⟩
    · exact Set.nonempty_of_ncard_ne_zero (by have := (hfaces x hx).2; omega)
  singleton_mem_cells s := Or.inl (Or.inl ⟨s, rfl⟩)
  rank x := by
    classical
    exact if x ∈ faces then 2 else if ∃ u w, G.Adj u w ∧ x = {u, w} then 1 else 0
  rank_eq_zero_of_notMem x hx := by
    classical
    split_ifs with h₁ h₂
    · exact absurd (Or.inr h₁) hx
    · exact absurd (Or.inl (Or.inr h₂)) hx
    · rfl
  rank_mono {x y} hx hy hxy := by
    classical
    have hy_fin : y.Finite := by
      rcases hy with (⟨s, rfl⟩ | ⟨u, w, _, rfl⟩) | hyf
      · exact Set.finite_singleton s
      · exact (Set.finite_singleton w).insert u
      · exact (hfaces y hyf).1
    have hncard : x.ncard ≤ y.ncard := Set.ncard_le_ncard hxy hy_fin
    by_cases hx₂ : x ∈ faces
    · have h3 : 3 ≤ y.ncard := (hfaces x hx₂).2.trans hncard
      have hy₂ : y ∈ faces := by
        rcases hy with (⟨s, rfl⟩ | ⟨u, w, _, rfl⟩) | hyf
        · rw [Set.ncard_singleton] at h3; omega
        · have hle2 : ({u, w} : Set S).ncard ≤ 2 := (Set.ncard_insert_le u {w}).trans (by simp)
          omega
        · exact hyf
      change (if x ∈ faces then 2 else _) ≤ (if y ∈ faces then 2 else _)
      split_ifs
      exact le_rfl
    · by_cases hx₁ : ∃ u w, G.Adj u w ∧ x = {u, w}
      · obtain ⟨u, w, hadj, rfl⟩ := hx₁
        rw [Set.ncard_pair (G.ne_of_adj hadj)] at hncard
        have hy_ns : y ∉ Set.range (fun s : S ↦ ({s} : Set S)) := by
          rintro ⟨s, rfl⟩; rw [Set.ncard_singleton] at hncard; omega
        have hx_edge : ∃ a b, G.Adj a b ∧ ({u, w} : Set S) = {a, b} := ⟨u, w, hadj, rfl⟩
        change (if {u, w} ∈ faces then 2 else
          if ∃ a b, G.Adj a b ∧ ({u, w} : Set S) = {a, b} then 1 else 0) ≤
          (if y ∈ faces then 2 else if ∃ a b, G.Adj a b ∧ y = {a, b} then 1 else 0)
        by_cases hy₂ : y ∈ faces
        · split_ifs
          omega
        · have hy₁ : ∃ a b, G.Adj a b ∧ y = {a, b} := by
            rcases hy with (hs | he) | hf
            · exact absurd hs hy_ns
            · exact he
            · exact absurd hf hy₂
          split_ifs
          exact le_rfl
      · change (if x ∈ faces then 2 else if ∃ u w, G.Adj u w ∧ x = {u, w} then 1 else 0) ≤ _
        split_ifs <;> omega

/-- Definitional description of the cells of `G.cellLiftCC faces hfaces`. -/
theorem cellLiftCC_cells (G : SimpleGraph S) (faces : Set (Set S))
    (hfaces : ∀ C ∈ faces, C.Finite ∧ 3 ≤ C.ncard) :
    (G.cellLiftCC faces hfaces).cells =
      (Set.range (fun s : S ↦ ({s} : Set S)) ∪ {e : Set S | ∃ u w, G.Adj u w ∧ e = {u, w}}) ∪
        faces := rfl

/-- Every singleton `{s}` has rank `0` in `G.cellLiftCC faces hfaces`. -/
@[simp] theorem cellLiftCC_rank_singleton (G : SimpleGraph S) (faces : Set (Set S))
    (hfaces : ∀ C ∈ faces, C.Finite ∧ 3 ≤ C.ncard) (s : S) :
    (G.cellLiftCC faces hfaces).rank {s} = 0 := by
  classical
  change (if ({s} : Set S) ∈ faces then 2 else
    if ∃ u w, G.Adj u w ∧ ({s} : Set S) = {u, w} then 1 else 0) = 0
  split_ifs with h₁ h₂
  · have h3 := (hfaces {s} h₁).2; rw [Set.ncard_singleton] at h3; omega
  · obtain ⟨u, w, hadj, heq⟩ := h₂
    have hu : u = s := Set.mem_singleton_iff.mp (heq ▸ Set.mem_insert u {w})
    have hw : w = s := Set.mem_singleton_iff.mp (heq ▸ Set.mem_insert_of_mem u rfl)
    exact absurd (hu.trans hw.symm) (G.ne_of_adj hadj)
  · rfl

/-- Every edge `{u, w}` (`G.Adj u w`) has rank `1` in `G.cellLiftCC faces hfaces`. -/
@[simp] theorem cellLiftCC_rank_pair (G : SimpleGraph S) (faces : Set (Set S))
    (hfaces : ∀ C ∈ faces, C.Finite ∧ 3 ≤ C.ncard) {u w : S} (h : G.Adj u w) :
    (G.cellLiftCC faces hfaces).rank {u, w} = 1 := by
  classical
  change (if ({u, w} : Set S) ∈ faces then 2 else
    if ∃ a b, G.Adj a b ∧ ({u, w} : Set S) = {a, b} then 1 else 0) = 1
  split_ifs with h₁ h₂
  · have h3 := (hfaces {u, w} h₁).2; rw [Set.ncard_pair (G.ne_of_adj h)] at h3; omega
  · rfl
  · exact absurd ⟨u, w, h, rfl⟩ h₂

/-- Every `C ∈ faces` has rank `2` in `G.cellLiftCC faces hfaces`. -/
@[simp] theorem cellLiftCC_rank_of_mem_faces (G : SimpleGraph S) (faces : Set (Set S))
    (hfaces : ∀ C ∈ faces, C.Finite ∧ 3 ≤ C.ncard) {C : Set S} (hC : C ∈ faces) :
    (G.cellLiftCC faces hfaces).rank C = 2 := by
  classical
  change (if C ∈ faces then 2 else _) = 2
  split_ifs
  rfl

/-- The rank-`0` cells of `G.cellLiftCC faces hfaces` are the singletons. -/
@[simp] theorem cellLiftCC_rankCells_zero (G : SimpleGraph S) (faces : Set (Set S))
    (hfaces : ∀ C ∈ faces, C.Finite ∧ 3 ≤ C.ncard) :
    (G.cellLiftCC faces hfaces).rankCells 0 = Set.range (fun s : S ↦ ({s} : Set S)) := by
  ext x; simp only [CombinatorialComplex.mem_rankCells_iff, cellLiftCC_cells, Set.mem_union]
  constructor
  · rintro ⟨(⟨s, rfl⟩ | ⟨u, w, hadj, rfl⟩) | hC, hrank⟩
    · exact ⟨s, rfl⟩
    · rw [cellLiftCC_rank_pair G faces hfaces hadj] at hrank; omega
    · rw [cellLiftCC_rank_of_mem_faces G faces hfaces hC] at hrank; omega
  · rintro ⟨s, rfl⟩
    exact ⟨Or.inl (Or.inl ⟨s, rfl⟩), cellLiftCC_rank_singleton G faces hfaces s⟩

/-- The rank-`1` cells of `G.cellLiftCC faces hfaces` are the edges of `G`. -/
@[simp] theorem cellLiftCC_rankCells_one (G : SimpleGraph S) (faces : Set (Set S))
    (hfaces : ∀ C ∈ faces, C.Finite ∧ 3 ≤ C.ncard) :
    (G.cellLiftCC faces hfaces).rankCells 1 = {e : Set S | ∃ u w, G.Adj u w ∧ e = {u, w}} := by
  ext x; simp only [CombinatorialComplex.mem_rankCells_iff, cellLiftCC_cells, Set.mem_union,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨(⟨s, rfl⟩ | he) | hC, hrank⟩
    · rw [cellLiftCC_rank_singleton] at hrank; omega
    · exact he
    · rw [cellLiftCC_rank_of_mem_faces G faces hfaces hC] at hrank; omega
  · rintro ⟨u, w, hadj, rfl⟩
    exact ⟨Or.inl (Or.inr ⟨u, w, hadj, rfl⟩), cellLiftCC_rank_pair G faces hfaces hadj⟩

/-- The rank-`2` cells of `G.cellLiftCC faces hfaces` are the elements of `faces`. -/
@[simp] theorem cellLiftCC_rankCells_two (G : SimpleGraph S) (faces : Set (Set S))
    (hfaces : ∀ C ∈ faces, C.Finite ∧ 3 ≤ C.ncard) :
    (G.cellLiftCC faces hfaces).rankCells 2 = faces := by
  ext x; simp only [CombinatorialComplex.mem_rankCells_iff, cellLiftCC_cells, Set.mem_union]
  constructor
  · rintro ⟨(⟨s, rfl⟩ | ⟨u, w, hadj, rfl⟩) | hC, hrank⟩
    · rw [cellLiftCC_rank_singleton] at hrank; omega
    · rw [cellLiftCC_rank_pair G faces hfaces hadj] at hrank; omega
    · exact hC
  · intro hC
    exact ⟨Or.inr hC, cellLiftCC_rank_of_mem_faces G faces hfaces hC⟩

/-- For `r ≥ 3`, `G.cellLiftCC faces hfaces` has no cells of rank `r`. -/
theorem cellLiftCC_rankCells_eq_empty_of_three_le (G : SimpleGraph S) (faces : Set (Set S))
    (hfaces : ∀ C ∈ faces, C.Finite ∧ 3 ≤ C.ncard) {r : ℕ} (hr : 3 ≤ r) :
    (G.cellLiftCC faces hfaces).rankCells r = ∅ := by
  ext x; simp only [CombinatorialComplex.mem_rankCells_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro _ hrank
  classical
  change (if x ∈ faces then 2 else if ∃ u w, G.Adj u w ∧ x = {u, w} then 1 else 0) = r at hrank
  split_ifs at hrank <;> omega

/-- `G.cellLiftCC faces hfaces` is node-zero-ranked. -/
theorem isNodeZeroRanked_cellLiftCC (G : SimpleGraph S) (faces : Set (Set S))
    (hfaces : ∀ C ∈ faces, C.Finite ∧ 3 ≤ C.ncard) :
    (G.cellLiftCC faces hfaces).IsNodeZeroRanked :=
  CombinatorialComplex.isNodeZeroRanked_iff.mpr (cellLiftCC_rank_singleton G faces hfaces)

/-- `G.cellLiftCC faces hfaces` has combinatorial dimension at most `2`. -/
theorem cellLiftCC_dim_le_two (G : SimpleGraph S) (faces : Set (Set S))
    (hfaces : ∀ C ∈ faces, C.Finite ∧ 3 ≤ C.ncard) :
    (G.cellLiftCC faces hfaces).dim ≤ 2 := by
  refine CombinatorialComplex.dim_le_of_forall_rank_le fun x _ ↦ ?_
  classical
  change (if x ∈ faces then 2 else if ∃ u w, G.Adj u w ∧ x = {u, w} then 1 else 0) ≤ 2
  split_ifs <;> omega

/-- When `faces` is nonempty, `G.cellLiftCC faces hfaces` has combinatorial dimension `2`. -/
theorem cellLiftCC_dim_eq_two (G : SimpleGraph S) (faces : Set (Set S))
    (hfaces : ∀ C ∈ faces, C.Finite ∧ 3 ≤ C.ncard) (hne : faces.Nonempty) :
    (G.cellLiftCC faces hfaces).dim = 2 := by
  obtain ⟨C, hC⟩ := hne
  refine CombinatorialComplex.dim_eq_of_le_of_exists (fun x _ ↦ ?_)
    ⟨C, Or.inr hC, cellLiftCC_rank_of_mem_faces G faces hfaces hC⟩
  classical
  change (if x ∈ faces then 2 else if ∃ u w, G.Adj u w ∧ x = {u, w} then 1 else 0) ≤ 2
  split_ifs <;> omega

/-- Inclusion `faces₁ ⊆ faces₂` induces a subcomplex inclusion on `cellLiftCC`. -/
theorem isSubcomplex_cellLiftCC_mono (G : SimpleGraph S) {faces₁ faces₂ : Set (Set S)}
    (h₁ : ∀ C ∈ faces₁, C.Finite ∧ 3 ≤ C.ncard) (h₂ : ∀ C ∈ faces₂, C.Finite ∧ 3 ≤ C.ncard)
    (hsub : faces₁ ⊆ faces₂) :
    CombinatorialComplex.IsSubcomplex (G.cellLiftCC faces₁ h₁) (G.cellLiftCC faces₂ h₂) := by
  refine CombinatorialComplex.isSubcomplex_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hx with (hs | he) | hf
    · exact Or.inl (Or.inl hs)
    · exact Or.inl (Or.inr he)
    · exact Or.inr (hsub hf)
  · rcases hx with (⟨s, rfl⟩ | ⟨u, w, hadj, rfl⟩) | hf
    · rw [cellLiftCC_rank_singleton, cellLiftCC_rank_singleton]
    · rw [cellLiftCC_rank_pair G faces₁ h₁ hadj, cellLiftCC_rank_pair G faces₂ h₂ hadj]
    · rw [cellLiftCC_rank_of_mem_faces G faces₁ h₁ hf,
        cellLiftCC_rank_of_mem_faces G faces₂ h₂ (hsub hf)]

end CellLift

/-! ### Loop-Based (Induced-Cycle) Lifting -/

section LoopLift

variable {S : Type*}

/-- `G.IsInducedCycleSet C` holds when `C : Set S` is the vertex set of an induced cycle of
length `k ≥ 3` in `G`. -/
@[expose] def IsInducedCycleSet (G : SimpleGraph S) (C : Set S) : Prop :=
  ∃ (k : ℕ) (_ : 3 ≤ k) (v : Fin k ↪ S),
    Set.range v = C ∧
      ∀ i j : Fin k, G.Adj (v i) (v j) ↔
        ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val)

/-- Definitional unfolding of `SimpleGraph.IsInducedCycleSet`. -/
lemma isInducedCycleSet_def (G : SimpleGraph S) (C : Set S) : G.IsInducedCycleSet C ↔
    ∃ (k : ℕ) (_ : 3 ≤ k) (v : Fin k ↪ S), Set.range v = C ∧ ∀ i j : Fin k,
      G.Adj (v i) (v j) ↔ ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) := Iff.rfl

/-- Logical characterization of `SimpleGraph.IsInducedCycleSet`. -/
theorem isInducedCycleSet_iff {G : SimpleGraph S} {C : Set S} :
    G.IsInducedCycleSet C ↔
      ∃ (k : ℕ) (_ : 3 ≤ k) (v : Fin k ↪ S),
        Set.range v = C ∧
          ∀ i j : Fin k, G.Adj (v i) (v j) ↔
            ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) := Iff.rfl

/-- Every induced cycle vertex set is finite. -/
theorem IsInducedCycleSet.finite {G : SimpleGraph S} {C : Set S}
    (h : G.IsInducedCycleSet C) : C.Finite := by
  obtain ⟨_, _, v, rfl, _⟩ := h; exact Set.finite_range v

/-- Every induced cycle vertex set has cardinality at least `3`. -/
theorem IsInducedCycleSet.three_le_ncard {G : SimpleGraph S} {C : Set S}
    (h : G.IsInducedCycleSet C) : 3 ≤ C.ncard := by
  obtain ⟨k, hk, v, rfl, _⟩ := h; rwa [Set.ncard_range_of_injective v.injective, Nat.card_fin]

/-- Every induced cycle vertex set is nonempty. -/
theorem IsInducedCycleSet.nonempty {G : SimpleGraph S} {C : Set S}
    (h : G.IsInducedCycleSet C) : C.Nonempty := by
  obtain ⟨k, hk, v, rfl, _⟩ := h; exact ⟨v ⟨0, by omega⟩, Set.mem_range_self _⟩

/-- The empty graph `⊥` has no induced cycle vertex sets. -/
theorem not_isInducedCycleSet_bot (C : Set S) : ¬ (⊥ : SimpleGraph S).IsInducedCycleSet C := by
  rintro ⟨k, hk, v, _, hadj⟩
  exact (hadj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr
    (Or.inl (by dsimp only; exact Nat.mod_eq_of_lt (by omega)))

/-- Loop-based lifting `G.loopLiftCC cycles hcycles` adjoining a chosen family `cycles` of
induced cycle vertex sets as rank-`2` cells. -/
@[expose] noncomputable def loopLiftCC (G : SimpleGraph S) (cycles : Set (Set S))
    (hcycles : ∀ C ∈ cycles, G.IsInducedCycleSet C) : CombinatorialComplex S :=
  G.cellLiftCC cycles fun C hC ↦ ⟨(hcycles C hC).finite, (hcycles C hC).three_le_ncard⟩

/-- Definitional description of the cells of `G.loopLiftCC cycles hcycles`. -/
theorem loopLiftCC_cells (G : SimpleGraph S) (cycles : Set (Set S))
    (hcycles : ∀ C ∈ cycles, G.IsInducedCycleSet C) :
    (G.loopLiftCC cycles hcycles).cells =
      (Set.range (fun s : S ↦ ({s} : Set S)) ∪ {e : Set S | ∃ u w, G.Adj u w ∧ e = {u, w}}) ∪
        cycles := rfl

/-- The rank-`0` cells of `G.loopLiftCC cycles hcycles` are the singletons. -/
@[simp] theorem loopLiftCC_rankCells_zero (G : SimpleGraph S) (cycles : Set (Set S))
    (hcycles : ∀ C ∈ cycles, G.IsInducedCycleSet C) :
    (G.loopLiftCC cycles hcycles).rankCells 0 = Set.range (fun s : S ↦ ({s} : Set S)) :=
  G.cellLiftCC_rankCells_zero cycles _

/-- The rank-`1` cells of `G.loopLiftCC cycles hcycles` are the edges of `G`. -/
@[simp] theorem loopLiftCC_rankCells_one (G : SimpleGraph S) (cycles : Set (Set S))
    (hcycles : ∀ C ∈ cycles, G.IsInducedCycleSet C) :
    (G.loopLiftCC cycles hcycles).rankCells 1 = {e : Set S | ∃ u w, G.Adj u w ∧ e = {u, w}} :=
  G.cellLiftCC_rankCells_one cycles _

/-- The rank-`2` cells of `G.loopLiftCC cycles hcycles` are the chosen induced cycles `cycles`. -/
@[simp] theorem loopLiftCC_rankCells_two (G : SimpleGraph S) (cycles : Set (Set S))
    (hcycles : ∀ C ∈ cycles, G.IsInducedCycleSet C) :
    (G.loopLiftCC cycles hcycles).rankCells 2 = cycles :=
  G.cellLiftCC_rankCells_two cycles _

/-- For `r ≥ 3`, `G.loopLiftCC cycles hcycles` has no cells of rank `r`. -/
theorem loopLiftCC_rankCells_eq_empty_of_three_le (G : SimpleGraph S) (cycles : Set (Set S))
    (hcycles : ∀ C ∈ cycles, G.IsInducedCycleSet C) {r : ℕ} (hr : 3 ≤ r) :
    (G.loopLiftCC cycles hcycles).rankCells r = ∅ :=
  G.cellLiftCC_rankCells_eq_empty_of_three_le cycles _ hr

/-- `G.loopLiftCC cycles hcycles` is node-zero-ranked. -/
theorem isNodeZeroRanked_loopLiftCC (G : SimpleGraph S) (cycles : Set (Set S))
    (hcycles : ∀ C ∈ cycles, G.IsInducedCycleSet C) :
    (G.loopLiftCC cycles hcycles).IsNodeZeroRanked :=
  G.isNodeZeroRanked_cellLiftCC cycles _

/-- `G.loopLiftCC cycles hcycles` has combinatorial dimension at most `2`. -/
theorem loopLiftCC_dim_le_two (G : SimpleGraph S) (cycles : Set (Set S))
    (hcycles : ∀ C ∈ cycles, G.IsInducedCycleSet C) :
    (G.loopLiftCC cycles hcycles).dim ≤ 2 :=
  G.cellLiftCC_dim_le_two cycles _

/-- When `cycles` is nonempty, `G.loopLiftCC cycles hcycles` has combinatorial dimension `2`. -/
theorem loopLiftCC_dim_eq_two (G : SimpleGraph S) (cycles : Set (Set S))
    (hcycles : ∀ C ∈ cycles, G.IsInducedCycleSet C) (hne : cycles.Nonempty) :
    (G.loopLiftCC cycles hcycles).dim = 2 :=
  G.cellLiftCC_dim_eq_two cycles _ hne

/-- Inclusion `cycles₁ ⊆ cycles₂` induces a subcomplex inclusion on `loopLiftCC`. -/
theorem isSubcomplex_loopLiftCC_mono (G : SimpleGraph S) {cycles₁ cycles₂ : Set (Set S)}
    (h₁ : ∀ C ∈ cycles₁, G.IsInducedCycleSet C) (h₂ : ∀ C ∈ cycles₂, G.IsInducedCycleSet C)
    (hsub : cycles₁ ⊆ cycles₂) :
    CombinatorialComplex.IsSubcomplex (G.loopLiftCC cycles₁ h₁) (G.loopLiftCC cycles₂ h₂) :=
  G.isSubcomplex_cellLiftCC_mono _ _ hsub

/-- Full induced-cycle combinatorial complex `G.inducedCycleCC`, adjoining all induced cycle
vertex sets of `G` as rank-`2` cells. -/
@[expose] noncomputable def inducedCycleCC (G : SimpleGraph S) : CombinatorialComplex S :=
  G.loopLiftCC {C : Set S | G.IsInducedCycleSet C} (fun _ h ↦ h)

/-- Definitional unfolding of `SimpleGraph.inducedCycleCC`. -/
lemma inducedCycleCC_def (G : SimpleGraph S) :
    G.inducedCycleCC = G.loopLiftCC {C : Set S | G.IsInducedCycleSet C} (fun _ h ↦ h) := rfl

/-- The rank-`0` cells of `G.inducedCycleCC` are the singletons. -/
@[simp] theorem inducedCycleCC_rankCells_zero (G : SimpleGraph S) :
    G.inducedCycleCC.rankCells 0 = Set.range (fun s : S ↦ ({s} : Set S)) :=
  G.loopLiftCC_rankCells_zero _ _

/-- The rank-`1` cells of `G.inducedCycleCC` are the edges of `G`. -/
@[simp] theorem inducedCycleCC_rankCells_one (G : SimpleGraph S) :
    G.inducedCycleCC.rankCells 1 = {e : Set S | ∃ u w, G.Adj u w ∧ e = {u, w}} :=
  G.loopLiftCC_rankCells_one _ _

/-- The rank-`2` cells of `G.inducedCycleCC` are all induced cycle vertex sets of `G`. -/
@[simp] theorem inducedCycleCC_rankCells_two (G : SimpleGraph S) :
    G.inducedCycleCC.rankCells 2 = {C : Set S | G.IsInducedCycleSet C} :=
  G.loopLiftCC_rankCells_two _ _

/-- `G.inducedCycleCC` has combinatorial dimension at most `2`. -/
theorem inducedCycleCC_dim_le_two (G : SimpleGraph S) : G.inducedCycleCC.dim ≤ 2 :=
  G.loopLiftCC_dim_le_two _ _

/-- Whenever `G` contains at least one induced cycle, `G.inducedCycleCC` has dimension `2`. -/
theorem inducedCycleCC_dim_eq_two (G : SimpleGraph S) (hne : ∃ C, G.IsInducedCycleSet C) :
    G.inducedCycleCC.dim = 2 :=
  G.loopLiftCC_dim_eq_two _ _ hne

/-- Any partial loop lifting `G.loopLiftCC cycles hcycles` is a subcomplex of `G.inducedCycleCC`.
-/
theorem isSubcomplex_loopLiftCC_inducedCycleCC (G : SimpleGraph S) (cycles : Set (Set S))
    (hcycles : ∀ C ∈ cycles, G.IsInducedCycleSet C) :
    CombinatorialComplex.IsSubcomplex (G.loopLiftCC cycles hcycles) G.inducedCycleCC :=
  G.isSubcomplex_loopLiftCC_mono hcycles (fun _ h ↦ h) (fun _ hC ↦ hcycles _ hC)

/-- For `k ≥ 3`, `Set.univ` is an induced cycle vertex set of `cycleGraph k`. -/
theorem cycleGraph_isInducedCycleSet_univ {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).IsInducedCycleSet Set.univ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  refine ⟨m + 3, hk, Function.Embedding.refl (Fin (m + 3)), Set.range_id, fun i j ↦ ?_⟩
  simp only [Function.Embedding.refl_apply, cycleGraph_adj, sub_eq_iff_eq_add', Fin.ext_iff,
    Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
  tauto

/-- For `k ≥ 3`, `(cycleGraph k).inducedCycleCC` has combinatorial dimension `2`. -/
theorem cycleGraph_inducedCycleCC_dim {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).inducedCycleCC.dim = 2 :=
  (cycleGraph k).inducedCycleCC_dim_eq_two ⟨Set.univ, cycleGraph_isInducedCycleSet_univ hk⟩

/-- Witness: `Set.univ` is an induced cycle vertex set of `cycleGraph 3`. -/
theorem cycleGraph_three_isInducedCycleSet_univ :
    (cycleGraph 3).IsInducedCycleSet Set.univ :=
  cycleGraph_isInducedCycleSet_univ le_rfl

/-- Witness: `(cycleGraph 3).inducedCycleCC` has combinatorial dimension `2`. -/
theorem cycleGraph_three_inducedCycleCC_dim :
    (cycleGraph 3).inducedCycleCC.dim = 2 :=
  cycleGraph_inducedCycleCC_dim le_rfl

/-- Witness: `(⊥ : SimpleGraph S).inducedCycleCC` has no rank-`2` cells. -/
theorem inducedCycleCC_bot_rankCells_two (S : Type*) :
    (⊥ : SimpleGraph S).inducedCycleCC.rankCells 2 = ∅ := by
  ext C; simp only [inducedCycleCC_rankCells_two, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false]
  exact not_isInducedCycleSet_bot C

/-- Witness: `(⊥ : SimpleGraph S).inducedCycleCC` has combinatorial dimension `0`. -/
@[simp] theorem inducedCycleCC_bot_dim (S : Type*) :
    (⊥ : SimpleGraph S).inducedCycleCC.dim = 0 := by
  refine le_antisymm (CombinatorialComplex.dim_le_of_forall_rank_le fun x hx ↦ ?_) (Nat.zero_le _)
  rcases hx with (⟨s, rfl⟩ | ⟨u, w, hadj, _⟩) | hC
  · dsimp only; rw [inducedCycleCC_def, loopLiftCC, cellLiftCC_rank_singleton]
  · exact False.elim hadj
  · exact False.elim (not_isInducedCycleSet_bot x hC)

end LoopLift

/-! ### Path-Based Lifting -/

section PathLift

variable {S : Type*}

/-- `G.IsSimplePathVertexSet sources k C` holds when `C : Set S` is the vertex set of a `k`-vertex
simple path in `G` starting in `sources`. -/
@[expose] def IsSimplePathVertexSet (G : SimpleGraph S) (sources : Set S) (k : ℕ) (C : Set S) :
    Prop :=
  ∃ (hk : 1 ≤ k) (v : Fin k ↪ S),
    v ⟨0, hk⟩ ∈ sources ∧ Set.range v = C ∧
      ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)

/-- Definitional unfolding of `SimpleGraph.IsSimplePathVertexSet`. -/
lemma isSimplePathVertexSet_def (G : SimpleGraph S) (sources : Set S) (k : ℕ) (C : Set S) :
    G.IsSimplePathVertexSet sources k C ↔ ∃ (hk : 1 ≤ k) (v : Fin k ↪ S), v ⟨0, hk⟩ ∈ sources ∧
      Set.range v = C ∧ ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsSimplePathVertexSet`. -/
theorem isSimplePathVertexSet_iff {G : SimpleGraph S} {sources : Set S} {k : ℕ}
    {C : Set S} :
    G.IsSimplePathVertexSet sources k C ↔
      ∃ (hk : 1 ≤ k) (v : Fin k ↪ S),
        v ⟨0, hk⟩ ∈ sources ∧ Set.range v = C ∧
          ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) := Iff.rfl

/-- Every simple path vertex set is finite. -/
theorem IsSimplePathVertexSet.finite {G : SimpleGraph S} {sources : Set S} {k : ℕ} {C : Set S}
    (h : G.IsSimplePathVertexSet sources k C) : C.Finite := by
  obtain ⟨_, v, _, rfl, _⟩ := h; exact Set.finite_range v

/-- Every `k`-vertex simple path vertex set has cardinality `k`. -/
theorem IsSimplePathVertexSet.ncard_eq {G : SimpleGraph S} {sources : Set S} {k : ℕ} {C : Set S}
    (h : G.IsSimplePathVertexSet sources k C) : C.ncard = k := by
  obtain ⟨_, v, _, rfl, _⟩ := h; rw [Set.ncard_range_of_injective v.injective, Nat.card_fin]

/-- Enlarging `sources` preserves `IsSimplePathVertexSet`. -/
theorem IsSimplePathVertexSet.mono_sources {G : SimpleGraph S} {sources₁ sources₂ : Set S}
    {k : ℕ} {C : Set S} (hsub : sources₁ ⊆ sources₂)
    (h : G.IsSimplePathVertexSet sources₁ k C) : G.IsSimplePathVertexSet sources₂ k C := by
  obtain ⟨hk, v, hv0, hrange, hadj⟩ := h; exact ⟨hk, v, hsub hv0, hrange, hadj⟩

/-- Path-based lifting `G.pathLiftCC sources k hk` (for `3 ≤ k`) adjoining all `k`-vertex simple
path vertex sets rooted in `sources` as rank-`2` cells. -/
@[expose] noncomputable def pathLiftCC (G : SimpleGraph S) (sources : Set S) (k : ℕ) (hk : 3 ≤ k) :
    CombinatorialComplex S :=
  G.cellLiftCC {C : Set S | G.IsSimplePathVertexSet sources k C}
    fun _ hC ↦ ⟨hC.finite, hC.ncard_eq ▸ hk⟩

/-- Definitional description of the cells of `G.pathLiftCC sources k hk`. -/
theorem pathLiftCC_cells (G : SimpleGraph S) (sources : Set S) (k : ℕ) (hk : 3 ≤ k) :
    (G.pathLiftCC sources k hk).cells =
      (Set.range (fun s : S ↦ ({s} : Set S)) ∪ {e : Set S | ∃ u w, G.Adj u w ∧ e = {u, w}}) ∪
        {C : Set S | G.IsSimplePathVertexSet sources k C} := rfl

/-- The rank-`0` cells of `G.pathLiftCC sources k hk` are the singletons. -/
@[simp] theorem pathLiftCC_rankCells_zero (G : SimpleGraph S) (sources : Set S) (k : ℕ)
    (hk : 3 ≤ k) :
    (G.pathLiftCC sources k hk).rankCells 0 = Set.range (fun s : S ↦ ({s} : Set S)) :=
  G.cellLiftCC_rankCells_zero _ _

/-- The rank-`1` cells of `G.pathLiftCC sources k hk` are the edges of `G`. -/
@[simp] theorem pathLiftCC_rankCells_one (G : SimpleGraph S) (sources : Set S) (k : ℕ)
    (hk : 3 ≤ k) :
    (G.pathLiftCC sources k hk).rankCells 1 = {e : Set S | ∃ u w, G.Adj u w ∧ e = {u, w}} :=
  G.cellLiftCC_rankCells_one _ _

/-- The rank-`2` cells of `G.pathLiftCC sources k hk` are the `k`-vertex simple path sets rooted
in `sources`. -/
@[simp] theorem pathLiftCC_rankCells_two (G : SimpleGraph S) (sources : Set S) (k : ℕ)
    (hk : 3 ≤ k) :
    (G.pathLiftCC sources k hk).rankCells 2 = {C : Set S | G.IsSimplePathVertexSet sources k C} :=
  G.cellLiftCC_rankCells_two _ _

/-- For `r ≥ 3`, `G.pathLiftCC sources k hk` has no cells of rank `r`. -/
theorem pathLiftCC_rankCells_eq_empty_of_three_le (G : SimpleGraph S) (sources : Set S) (k : ℕ)
    (hk : 3 ≤ k) {r : ℕ} (hr : 3 ≤ r) :
    (G.pathLiftCC sources k hk).rankCells r = ∅ :=
  G.cellLiftCC_rankCells_eq_empty_of_three_le _ _ hr

/-- `G.pathLiftCC sources k hk` is node-zero-ranked. -/
theorem isNodeZeroRanked_pathLiftCC (G : SimpleGraph S) (sources : Set S) (k : ℕ) (hk : 3 ≤ k) :
    (G.pathLiftCC sources k hk).IsNodeZeroRanked :=
  G.isNodeZeroRanked_cellLiftCC _ _

/-- `G.pathLiftCC sources k hk` has combinatorial dimension at most `2`. -/
theorem pathLiftCC_dim_le_two (G : SimpleGraph S) (sources : Set S) (k : ℕ) (hk : 3 ≤ k) :
    (G.pathLiftCC sources k hk).dim ≤ 2 :=
  G.cellLiftCC_dim_le_two _ _

/-- When at least one `k`-vertex simple path starts in `sources`, `G.pathLiftCC sources k hk` has
combinatorial dimension `2`. -/
theorem pathLiftCC_dim_eq_two (G : SimpleGraph S) (sources : Set S) (k : ℕ) (hk : 3 ≤ k)
    (hne : ∃ C, G.IsSimplePathVertexSet sources k C) :
    (G.pathLiftCC sources k hk).dim = 2 :=
  G.cellLiftCC_dim_eq_two _ _ hne

/-- Monotonicity of `SimpleGraph.pathLiftCC` with respect to `IsSubcomplex` in `sources`. -/
theorem isSubcomplex_pathLiftCC_mono_sources (G : SimpleGraph S) {sources₁ sources₂ : Set S}
    (k : ℕ) (hk : 3 ≤ k) (hsub : sources₁ ⊆ sources₂) :
    CombinatorialComplex.IsSubcomplex (G.pathLiftCC sources₁ k hk)
      (G.pathLiftCC sources₂ k hk) :=
  G.isSubcomplex_cellLiftCC_mono _ _ fun _ hC ↦ hC.mono_sources hsub

/-- On `pathGraph k` (`3 ≤ k`), `Set.univ` is a `k`-vertex simple path vertex set whenever
`⟨0, _⟩ ∈ sources`. -/
theorem pathGraph_isSimplePathVertexSet_univ {k : ℕ} (hk : 3 ≤ k) {sources : Set (Fin k)}
    (h0 : ⟨0, by omega⟩ ∈ sources) :
    (pathGraph k).IsSimplePathVertexSet sources k Set.univ :=
  ⟨by omega, Function.Embedding.refl (Fin k), h0, Set.range_id,
    fun i hi ↦ pathGraph_adj.mpr (Or.inl rfl)⟩

/-- For `k ≥ 3` and `⟨0, _⟩ ∈ sources`, `(pathGraph k).pathLiftCC sources k hk` has combinatorial
dimension `2`. -/
theorem pathGraph_pathLiftCC_dim {k : ℕ} (hk : 3 ≤ k) {sources : Set (Fin k)}
    (h0 : ⟨0, by omega⟩ ∈ sources) :
    ((pathGraph k).pathLiftCC sources k hk).dim = 2 :=
  (pathGraph k).pathLiftCC_dim_eq_two sources k hk
    ⟨Set.univ, pathGraph_isSimplePathVertexSet_univ hk h0⟩

/-- Separation witness (positive side): `Set.univ` is a `3`-vertex simple path set in
`pathGraph 3` rooted at `{0}`, so `((pathGraph 3).pathLiftCC {0} 3 le_rfl).dim = 2`. -/
theorem pathGraph_three_pathLiftCC_dim :
    ((pathGraph 3).pathLiftCC ({0} : Set (Fin 3)) 3 le_rfl).dim = 2 :=
  pathGraph_pathLiftCC_dim le_rfl (Set.mem_singleton 0)

/-- `pathGraph 3` contains no induced cycle vertex set. -/
theorem not_isInducedCycleSet_pathGraph_three (C : Set (Fin 3)) :
    ¬ (pathGraph 3).IsInducedCycleSet C := by
  rintro ⟨k, hk, v, _, hadj⟩
  have hk_le : k ≤ 3 := by simpa using Fintype.card_le_of_injective v v.injective
  have hk_eq : k = 3 := by omega
  subst hk_eq
  have h01 : (pathGraph 3).Adj (v 0) (v 1) := (hadj 0 1).mpr (by decide)
  have h12 : (pathGraph 3).Adj (v 1) (v 2) := (hadj 1 2).mpr (by decide)
  have h20 : (pathGraph 3).Adj (v 2) (v 0) := (hadj 2 0).mpr (by decide)
  rw [pathGraph_adj] at h01 h12 h20
  omega

/-- Separation witness (negative side): `(pathGraph 3).inducedCycleCC` has empty rank-`2` fiber.
-/
theorem pathGraph_three_inducedCycleCC_rankCells_two :
    (pathGraph 3).inducedCycleCC.rankCells 2 = ∅ := by
  ext C; simp only [inducedCycleCC_rankCells_two, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false]
  exact not_isInducedCycleSet_pathGraph_three C

/-- `(pathGraph 3).inducedCycleCC` has combinatorial dimension `1`. -/
theorem pathGraph_three_inducedCycleCC_dim :
    (pathGraph 3).inducedCycleCC.dim = 1 := by
  have h01 : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  refine CombinatorialComplex.dim_eq_of_le_of_exists (fun x hx ↦ ?_)
    ⟨{0, 1}, Or.inl (Or.inr ⟨0, 1, h01, rfl⟩), ?_⟩
  · rcases hx with (⟨s, rfl⟩ | ⟨u, w, hadj, rfl⟩) | hC
    · dsimp only
      rw [inducedCycleCC_def, loopLiftCC, cellLiftCC_rank_singleton]
      exact Nat.zero_le 1
    · rw [inducedCycleCC_def, loopLiftCC, cellLiftCC_rank_pair _ _ _ hadj]
    · exact False.elim (not_isInducedCycleSet_pathGraph_three x hC)
  · rw [inducedCycleCC_def, loopLiftCC, cellLiftCC_rank_pair _ _ _ h01]

end PathLift

end SimpleGraph
