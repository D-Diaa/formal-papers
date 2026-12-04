/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.FactorCritical
public import PaperLib.Combinatorics.SimpleGraph.Fragment

import Mathlib.Tactic.Linarith

/-!
# Fragment-Atom Theory and Watkins's Vertex-Connectivity Bound

This module develops Mader–Watkins fragment and atom set identities and proves Watkins's (1970)
lower bound on vertex connectivity for finite connected vertex-transitive simple graphs:

1. **Fragment boundaries, intersections, and minimum-cardinality atoms**:
   - `SimpleGraph.fragmentCompl`: the exterior $\overline{A} = (A \cup N(A))^c$ of $A \subseteq V$.
   - `SimpleGraph.IsGraphFragment` and `SimpleGraph.IsGraphAtom`: vertex-set predicates for
     minimum-cut fragments and minimum-cardinality fragments (*atoms*).
   - Boundary and exterior identities (`externalNeighborSet_inter_subset`,
     `externalNeighborSet_union_eq`, `fragmentCompl_inter_subset`, `fragmentCompl_union`),
     overlapping fragment intersection (`IsGraphFragment.inter`), and the atom trichotomy
     (`IsGraphAtom.trichotomy_of_isGraphFragment`, `IsGraphAtom.eq_or_disjoint`).
2. **Watkins's (1970) vertex-connectivity theorem**:
   - `SimpleGraph.IsVertexTransitive.two_mul_add_one_le_three_mul_vertexConnectivity`: every finite
     connected vertex-transitive graph of degree $k \ge 2$ satisfies $2(k + 1) \le 3\kappa(G)$.
   - `SimpleGraph.IsVertexTransitive.isVertexConnected_three_of_three_le_degree`: every finite
     connected vertex-transitive graph of degree $k \ge 3$ is $3$-vertex-connected.
3. **Sharpness witnesses**: boundary counterexample on $K_2$ ($k = 1$) and tight witness on $C_6$.
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Fragment Boundaries, Intersections, and Minimum-Cardinality Atoms -/

section FragmentsAndAtoms

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The **complementary exterior** $\overline{A} = (A \cup N(A))^c$ of $A \subseteq V$ in $G$,
consisting of all vertices neither in $A$ nor adjacent to any vertex of $A$. -/
def fragmentCompl (G : SimpleGraph V) (A : Set V) : Set V :=
  (A ∪ G.externalNeighborSet A)ᶜ

/-- Definitional unfolding of `SimpleGraph.fragmentCompl`. -/
theorem fragmentCompl_def (G : SimpleGraph V) (A : Set V) :
    G.fragmentCompl A = (A ∪ G.externalNeighborSet A)ᶜ := by rfl

@[simp]
theorem mem_fragmentCompl_iff {A : Set V} {v : V} :
    v ∈ G.fragmentCompl A ↔ v ∉ A ∧ v ∉ G.externalNeighborSet A := by
  simp [fragmentCompl]

/-- Every vertex of $V$ belongs to $A$, $N(A)$, or $\overline{A}$. -/
theorem mem_or_mem_externalNeighborSet_or_mem_fragmentCompl (G : SimpleGraph V) (A : Set V)
    (v : V) : v ∈ A ∨ v ∈ G.externalNeighborSet A ∨ v ∈ G.fragmentCompl A := by
  by_cases hvA : v ∈ A
  · exact Or.inl hvA
  · by_cases hvN : v ∈ G.externalNeighborSet A
    · exact Or.inr (Or.inl hvN)
    · exact Or.inr (Or.inr (mem_fragmentCompl_iff.mpr ⟨hvA, hvN⟩))

theorem disjoint_fragmentCompl_left (G : SimpleGraph V) (A : Set V) :
    Disjoint A (G.fragmentCompl A) :=
  Set.disjoint_left.mpr fun _ hvA hvC ↦ (mem_fragmentCompl_iff.mp hvC).1 hvA

theorem disjoint_externalNeighborSet_fragmentCompl (G : SimpleGraph V) (A : Set V) :
    Disjoint (G.externalNeighborSet A) (G.fragmentCompl A) :=
  Set.disjoint_left.mpr fun _ hvN hvC ↦ (mem_fragmentCompl_iff.mp hvC).2 hvN

theorem not_adj_of_mem_of_mem_fragmentCompl {A : Set V} {u v : V}
    (hu : u ∈ A) (hv : v ∈ G.fragmentCompl A) : ¬ G.Adj u v := by
  intro hadj
  obtain ⟨hvA, hvN⟩ := mem_fragmentCompl_iff.mp hv
  exact hvN ⟨hvA, u, hu, hadj⟩

/-- $A$ is always contained in $\overline{\overline{A}}$. -/
theorem subset_fragmentCompl_fragmentCompl (G : SimpleGraph V) (A : Set V) :
    A ⊆ G.fragmentCompl (G.fragmentCompl A) := by
  intro u hu
  rw [mem_fragmentCompl_iff]
  refine ⟨fun huC ↦ (mem_fragmentCompl_iff.mp huC).1 hu, ?_⟩
  rintro ⟨_, w, hwC, hadj⟩
  exact not_adj_of_mem_of_mem_fragmentCompl hu hwC hadj.symm

/-- External neighborhood of an intersection:
$N(A \cap B) \subseteq (A \cap N(B)) \cup (N(A) \cap B) \cup (N(A) \cap N(B))$. -/
theorem externalNeighborSet_inter_subset (G : SimpleGraph V) (A B : Set V) :
    G.externalNeighborSet (A ∩ B) ⊆
      (A ∩ G.externalNeighborSet B) ∪ (G.externalNeighborSet A ∩ B) ∪
        (G.externalNeighborSet A ∩ G.externalNeighborSet B) := by
  rintro x ⟨hxAB, u, ⟨huA, huB⟩, hadj⟩
  by_cases hxA : x ∈ A
  · have hxB : x ∉ B := fun hxB ↦ hxAB ⟨hxA, hxB⟩
    exact Or.inl (Or.inl ⟨hxA, hxB, u, huB, hadj⟩)
  · by_cases hxB : x ∈ B
    · exact Or.inl (Or.inr ⟨⟨hxA, u, huA, hadj⟩, hxB⟩)
    · exact Or.inr ⟨⟨hxA, u, huA, hadj⟩, ⟨hxB, u, huB, hadj⟩⟩

/-- Exact external neighborhood of a union:
$N(A \cup B) = (N(A) \cap \overline{B}) \cup (\overline{A} \cap N(B)) \cup (N(A) \cap N(B))$. -/
theorem externalNeighborSet_union_eq (G : SimpleGraph V) (A B : Set V) :
    G.externalNeighborSet (A ∪ B) =
      (G.externalNeighborSet A ∩ G.fragmentCompl B) ∪
        (G.fragmentCompl A ∩ G.externalNeighborSet B) ∪
        (G.externalNeighborSet A ∩ G.externalNeighborSet B) := by
  ext x
  constructor
  · rintro ⟨hxAB, u, huAB, hadj⟩
    have hxA : x ∉ A := fun h ↦ hxAB (Or.inl h)
    have hxB : x ∉ B := fun h ↦ hxAB (Or.inr h)
    rcases huAB with huA | huB
    · have hxNA : x ∈ G.externalNeighborSet A := ⟨hxA, u, huA, hadj⟩
      by_cases hxNB : x ∈ G.externalNeighborSet B
      · exact Or.inr ⟨hxNA, hxNB⟩
      · exact Or.inl (Or.inl ⟨hxNA, mem_fragmentCompl_iff.mpr ⟨hxB, hxNB⟩⟩)
    · have hxNB : x ∈ G.externalNeighborSet B := ⟨hxB, u, huB, hadj⟩
      by_cases hxNA : x ∈ G.externalNeighborSet A
      · exact Or.inr ⟨hxNA, hxNB⟩
      · exact Or.inl (Or.inr ⟨mem_fragmentCompl_iff.mpr ⟨hxA, hxNA⟩, hxNB⟩)
  · rintro ((⟨hxNA, hxCB⟩ | ⟨hxCA, hxNB⟩) | ⟨hxNA, _⟩)
    · obtain ⟨hxA, u, huA, hadj⟩ := hxNA
      have hxB : x ∉ B := (mem_fragmentCompl_iff.mp hxCB).1
      exact ⟨fun h ↦ h.elim hxA hxB, u, Or.inl huA, hadj⟩
    · obtain ⟨hxB, u, huB, hadj⟩ := hxNB
      have hxA : x ∉ A := (mem_fragmentCompl_iff.mp hxCA).1
      exact ⟨fun h ↦ h.elim hxA hxB, u, Or.inr huB, hadj⟩
    · obtain ⟨hxA, u, huA, hadj⟩ := hxNA
      have hxB : x ∉ B := ‹x ∈ G.externalNeighborSet B›.1
      exact ⟨fun h ↦ h.elim hxA hxB, u, Or.inl huA, hadj⟩

/-- Exterior superadditivity on intersections:
$\overline{A} \cup \overline{B} \subseteq \overline{A \cap B}$. -/
theorem fragmentCompl_inter_subset (G : SimpleGraph V) (A B : Set V) :
    G.fragmentCompl A ∪ G.fragmentCompl B ⊆ G.fragmentCompl (A ∩ B) := by
  rintro x (hxA | hxB)
  · obtain ⟨hxnotA, hxnotNA⟩ := mem_fragmentCompl_iff.mp hxA
    refine mem_fragmentCompl_iff.mpr ⟨fun h ↦ hxnotA h.1, ?_⟩
    rintro ⟨_, u, ⟨huA, _⟩, hadj⟩
    exact hxnotNA ⟨hxnotA, u, huA, hadj⟩
  · obtain ⟨hxnotB, hxnotNB⟩ := mem_fragmentCompl_iff.mp hxB
    refine mem_fragmentCompl_iff.mpr ⟨fun h ↦ hxnotB h.2, ?_⟩
    rintro ⟨_, u, ⟨_, huB⟩, hadj⟩
    exact hxnotNB ⟨hxnotB, u, huB, hadj⟩

/-- Exact exterior of a union: $\overline{A \cup B} = \overline{A} \cap \overline{B}$. -/
theorem fragmentCompl_union (G : SimpleGraph V) (A B : Set V) :
    G.fragmentCompl (A ∪ B) = G.fragmentCompl A ∩ G.fragmentCompl B := by
  ext x
  simp only [Set.mem_inter_iff, mem_fragmentCompl_iff, Set.mem_union, mem_externalNeighborSet_iff,
    not_or, not_and, not_exists]
  constructor
  · rintro ⟨⟨hxA, hxB⟩, hN⟩
    refine ⟨⟨hxA, fun _ u huA hadj ↦ hN ⟨hxA, hxB⟩ u (Or.inl huA) hadj⟩,
      ⟨hxB, fun _ u huB hadj ↦ hN ⟨hxA, hxB⟩ u (Or.inr huB) hadj⟩⟩
  · rintro ⟨⟨hxA, hNA⟩, ⟨hxB, hNB⟩⟩
    refine ⟨⟨hxA, hxB⟩, fun _ u huAB hadj ↦ ?_⟩
    rcases huAB with huA | huB
    · exact hNA hxA u huA hadj
    · exact hNB hxB u huB hadj

/-- A subset $A \subseteq V$ is a **graph fragment** of $G$ if $(N(A), A)$ is a fragment in Mader's
sense: $A \ne \emptyset$, $\overline{A} \ne \emptyset$, and $|N(A)| = \kappa(G)$. -/
def IsGraphFragment (G : SimpleGraph V) (A : Set V) : Prop :=
  G.IsFragment (G.externalNeighborSet A) A

theorem isGraphFragment_def (G : SimpleGraph V) (A : Set V) :
    G.IsGraphFragment A = G.IsFragment (G.externalNeighborSet A) A := by rfl

theorem isGraphFragment_iff {A : Set V} :
    G.IsGraphFragment A ↔
      A.Nonempty ∧ (G.fragmentCompl A).Nonempty ∧
        (G.externalNeighborSet A).encard = G.vertexConnectivity := by
  rw [IsGraphFragment, isFragment_def, isSemifragment_def, fragmentCompl_def, Set.union_comm]
  refine ⟨fun ⟨⟨_, hA, hC, _⟩, hcard⟩ ↦ ⟨hA, hC, hcard⟩,
    fun ⟨hA, hC, hcard⟩ ↦ ⟨⟨G.disjoint_externalNeighborSet A, hA, hC, Set.Subset.rfl⟩, hcard⟩⟩

theorem IsGraphFragment.map_iso (e : G ≃g H) {A : Set V} (hA : G.IsGraphFragment A) :
    H.IsGraphFragment (e '' A) := by
  rw [IsGraphFragment, e.externalNeighborSet_image, e.isFragment_iff]
  exact hA

theorem IsGraphFragment.compl [Finite V] {A : Set V} (hA : G.IsGraphFragment A) :
    G.IsGraphFragment (G.fragmentCompl A) := by
  have hcomp : G.IsFragment (G.externalNeighborSet A) (G.fragmentCompl A) := by
    simpa [fragmentCompl_def, Set.union_comm] using IsFragment.compl hA
  have heq : G.externalNeighborSet (G.fragmentCompl A) = G.externalNeighborSet A :=
    hcomp.externalNeighborSet_eq (Set.toFinite _)
  rwa [IsGraphFragment, heq]

theorem IsGraphFragment.externalNeighborSet_fragmentCompl [Finite V] {A : Set V}
    (hA : G.IsGraphFragment A) :
    G.externalNeighborSet (G.fragmentCompl A) = G.externalNeighborSet A := by
  have hcomp : G.IsFragment (G.externalNeighborSet A) (G.fragmentCompl A) := by
    simpa [fragmentCompl_def, Set.union_comm] using IsFragment.compl hA
  exact hcomp.externalNeighborSet_eq (Set.toFinite _)

/-- On a finite graph, every fragment $A$ satisfies $\overline{\overline{A}} = A$ because
$N(\overline{A}) = N(A)$. -/
theorem IsGraphFragment.fragmentCompl_fragmentCompl [Finite V] {A : Set V}
    (hA : G.IsGraphFragment A) :
    G.fragmentCompl (G.fragmentCompl A) = A := by
  rw [fragmentCompl_def, hA.externalNeighborSet_fragmentCompl]
  ext x
  simp only [Set.mem_compl_iff, Set.mem_union, fragmentCompl_def, not_or]
  by_cases hxA : x ∈ A
  · refine ⟨fun _ ↦ hxA, fun _ ↦ ⟨fun h ↦ h.1 hxA, fun hN ↦ hN.1 hxA⟩⟩
  · simp [hxA]

/-- Submodularity of external neighborhood cardinalities on a finite vertex type:
$|N(A \cap B)| + |N(A \cup B)| \le |N(A)| + |N(B)|$. -/
theorem ncard_externalNeighborSet_inter_add_union_le [Finite V] (G : SimpleGraph V) (A B : Set V) :
    (G.externalNeighborSet (A ∩ B)).ncard + (G.externalNeighborSet (A ∪ B)).ncard ≤
      (G.externalNeighborSet A).ncard + (G.externalNeighborSet B).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let fI := (G.externalNeighborSet (A ∩ B)).toFinset
  let fU := (G.externalNeighborSet (A ∪ B)).toFinset
  let fA := (G.externalNeighborSet A).toFinset
  let fB := (G.externalNeighborSet B).toFinset
  have hsum : fI.card + fU.card ≤ fA.card + fB.card := by
    rw [← Finset.card_union_add_card_inter fI fU, ← Finset.card_union_add_card_inter fA fB]
    refine Nat.add_le_add (Finset.card_le_card ?_) (Finset.card_le_card ?_)
    · intro x hx
      simp only [fI, fU, fA, fB, Finset.mem_union, Set.mem_toFinset] at hx ⊢
      rcases hx with hxI | hxU
      · rcases G.externalNeighborSet_inter_subset A B hxI with (⟨_, hxNB⟩ | ⟨hxNA, _⟩) | ⟨hxNA, _⟩
        · exact Or.inr hxNB
        · exact Or.inl hxNA
        · exact Or.inl hxNA
      · exact G.externalNeighborSet_union_subset A B hxU
    · intro x hx
      simp only [fI, fU, fA, fB, Finset.mem_inter, Set.mem_toFinset] at hx ⊢
      obtain ⟨⟨_, u, ⟨huA, huB⟩, hadj⟩, ⟨hxAB, _⟩⟩ := hx
      exact ⟨⟨fun h ↦ hxAB (Or.inl h), u, huA, hadj⟩, ⟨fun h ↦ hxAB (Or.inr h), u, huB, hadj⟩⟩
  simpa only [fI, fU, fA, fB, Set.ncard_eq_toFinset_card'] using hsum

/-- **Fragment Intersection Theorem**: if $A$ and $B$ are fragments of a finite graph $G$ with
$A \cap B \ne \emptyset$ and $|A| \le |\overline{B}|$, then $A \cap B$ (and $A \cup B$) is a
fragment of $G$. -/
theorem IsGraphFragment.inter [Finite V] {A B : Set V}
    (hA : G.IsGraphFragment A) (hB : G.IsGraphFragment B)
    (hAB : (A ∩ B).Nonempty) (hle : A.ncard ≤ (G.fragmentCompl B).ncard) :
    G.IsGraphFragment (A ∩ B) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨_, hCA_ne, hNA_eq⟩ := isGraphFragment_iff.mp hA
  obtain ⟨_, _, hNB_eq⟩ := isGraphFragment_iff.mp hB
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, G.vertexConnectivity = κ := by
    have hlt : G.vertexConnectivity < ⊤ :=
      (G.vertexConnectivity_le_card).trans_lt (by simp [ENat.card_eq_coe_fintype_card])
    exact ⟨G.vertexConnectivity.toNat, (ENat.natCast_toNat hlt.ne).symm⟩
  have hNA_card : (G.externalNeighborSet A).ncard = κ :=
    hA.ncard_eq_of_vertexConnectivity_eq hκ
  have hNB_card : (G.externalNeighborSet B).ncard = κ :=
    hB.ncard_eq_of_vertexConnectivity_eq hκ
  have hC_inter_ne : (G.fragmentCompl (A ∩ B)).Nonempty :=
    hCA_ne.mono ((Set.subset_union_left).trans (G.fragmentCompl_inter_subset A B))
  have hsemi_inter : G.IsSemifragment (G.externalNeighborSet (A ∩ B)) (A ∩ B) := by
    refine ⟨G.disjoint_externalNeighborSet _, hAB, ?_, Set.Subset.rfl⟩
    simpa [fragmentCompl_def, Set.union_comm] using hC_inter_ne
  have hNI_ge : κ ≤ (G.externalNeighborSet (A ∩ B)).ncard := by
    have hle_e : G.vertexConnectivity ≤ (G.externalNeighborSet (A ∩ B)).encard :=
      hsemi_inter.isVertexCut.vertexConnectivity_le
    rw [hκ, ← (Set.toFinite (G.externalNeighborSet (A ∩ B))).cast_ncard_eq] at hle_e
    exact Nat.cast_le.mp hle_e
  -- Show `(G.fragmentCompl (A ∪ B)).Nonempty` by counting `A` vs `fragmentCompl B`.
  have hC_union_ne : (G.fragmentCompl (A ∪ B)).Nonempty := by
    rw [G.fragmentCompl_union A B]
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    -- Partition `A` into `A ∩ B`, `A ∩ N(B)`, `A ∩ fragmentCompl B`
    have hA_part : A = (A ∩ B) ∪ (A ∩ G.externalNeighborSet B) ∪ (A ∩ G.fragmentCompl B) := by
      ext x
      constructor
      · intro hxA
        rcases G.mem_or_mem_externalNeighborSet_or_mem_fragmentCompl B x with hxB | hxNB | hxCB
        · exact Or.inl (Or.inl ⟨hxA, hxB⟩)
        · exact Or.inl (Or.inr ⟨hxA, hxNB⟩)
        · exact Or.inr ⟨hxA, hxCB⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hCB_sub : G.fragmentCompl B =
        (A ∩ G.fragmentCompl B) ∪ (G.externalNeighborSet A ∩ G.fragmentCompl B) := by
      ext x
      constructor
      · intro hxCB
        rcases G.mem_or_mem_externalNeighborSet_or_mem_fragmentCompl A x with hxA | hxNA | hxCA
        · exact Or.inl ⟨hxA, hxCB⟩
        · exact Or.inr ⟨hxNA, hxCB⟩
        · exfalso
          have : x ∈ G.fragmentCompl A ∩ G.fragmentCompl B := ⟨hxCA, hxCB⟩
          rw [hemp] at this
          exact this
      · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
    have hA_sum : A.ncard = (A ∩ B).ncard + (A ∩ G.externalNeighborSet B).ncard +
        (A ∩ G.fragmentCompl B).ncard := by
      have hd1 : Disjoint (A ∩ B) (A ∩ G.externalNeighborSet B) :=
        Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h2.1 h1
      have hd2 : Disjoint ((A ∩ B) ∪ (A ∩ G.externalNeighborSet B)) (A ∩ G.fragmentCompl B) := by
        refine Set.disjoint_left.mpr fun _ h ⟨_, hCB⟩ ↦ ?_
        rcases h with ⟨_, hB'⟩ | ⟨_, hNB⟩
        · exact (mem_fragmentCompl_iff.mp hCB).1 hB'
        · exact (mem_fragmentCompl_iff.mp hCB).2 hNB
      conv_lhs => rw [hA_part]
      rw [Set.ncard_union_eq hd2, Set.ncard_union_eq hd1]
    have hCB_sum : (G.fragmentCompl B).ncard =
        (A ∩ G.fragmentCompl B).ncard + (G.externalNeighborSet A ∩ G.fragmentCompl B).ncard := by
      have hd : Disjoint (A ∩ G.fragmentCompl B) (G.externalNeighborSet A ∩ G.fragmentCompl B) :=
        Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ h2.1 h1
      conv_lhs => rw [hCB_sub]
      rw [Set.ncard_union_eq hd]
    have hAB_pos : 0 < (A ∩ B).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hAB
    have ha_lt_d :
        (A ∩ G.externalNeighborSet B).ncard <
          (G.externalNeighborSet A ∩ G.fragmentCompl B).ncard := by
      omega
    have hNA_sum : (G.externalNeighborSet A).ncard =
        (G.externalNeighborSet A ∩ B).ncard +
          (G.externalNeighborSet A ∩ G.externalNeighborSet B).ncard +
          (G.externalNeighborSet A ∩ G.fragmentCompl B).ncard := by
      have hpart : G.externalNeighborSet A =
          (G.externalNeighborSet A ∩ B) ∪
            (G.externalNeighborSet A ∩ G.externalNeighborSet B) ∪
            (G.externalNeighborSet A ∩ G.fragmentCompl B) := by
        ext x
        constructor
        · intro hxNA
          rcases G.mem_or_mem_externalNeighborSet_or_mem_fragmentCompl B x with hxB | hxNB | hxCB
          · exact Or.inl (Or.inl ⟨hxNA, hxB⟩)
          · exact Or.inl (Or.inr ⟨hxNA, hxNB⟩)
          · exact Or.inr ⟨hxNA, hxCB⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hd1 : Disjoint (G.externalNeighborSet A ∩ B)
          (G.externalNeighborSet A ∩ G.externalNeighborSet B) :=
        Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h2.1 h1
      have hd2 : Disjoint
          ((G.externalNeighborSet A ∩ B) ∪ (G.externalNeighborSet A ∩ G.externalNeighborSet B))
          (G.externalNeighborSet A ∩ G.fragmentCompl B) := by
        refine Set.disjoint_left.mpr fun _ h ⟨_, hCB⟩ ↦ ?_
        rcases h with ⟨_, hB'⟩ | ⟨_, hNB⟩
        · exact (mem_fragmentCompl_iff.mp hCB).1 hB'
        · exact (mem_fragmentCompl_iff.mp hCB).2 hNB
      conv_lhs => rw [hpart]
      rw [Set.ncard_union_eq hd2, Set.ncard_union_eq hd1]
    have hNI_upper : (G.externalNeighborSet (A ∩ B)).ncard ≤
        (A ∩ G.externalNeighborSet B).ncard + (G.externalNeighborSet A ∩ B).ncard +
          (G.externalNeighborSet A ∩ G.externalNeighborSet B).ncard := by
      calc
        (G.externalNeighborSet (A ∩ B)).ncard ≤
            (((A ∩ G.externalNeighborSet B) ∪ (G.externalNeighborSet A ∩ B)) ∪
              (G.externalNeighborSet A ∩ G.externalNeighborSet B)).ncard :=
          Set.ncard_le_ncard (G.externalNeighborSet_inter_subset A B)
        _ ≤ ((A ∩ G.externalNeighborSet B) ∪ (G.externalNeighborSet A ∩ B)).ncard +
            (G.externalNeighborSet A ∩ G.externalNeighborSet B).ncard :=
          Set.ncard_union_le _ _
        _ ≤ (A ∩ G.externalNeighborSet B).ncard + (G.externalNeighborSet A ∩ B).ncard +
            (G.externalNeighborSet A ∩ G.externalNeighborSet B).ncard :=
          Nat.add_le_add_right (Set.ncard_union_le _ _) _
    omega
  have hsemi_union : G.IsSemifragment (G.externalNeighborSet (A ∪ B)) (A ∪ B) := by
    refine ⟨G.disjoint_externalNeighborSet _,
      (hAB.mono Set.inter_subset_left).mono Set.subset_union_left, ?_, Set.Subset.rfl⟩
    simpa [fragmentCompl_def, Set.union_comm] using hC_union_ne
  have hNU_ge : κ ≤ (G.externalNeighborSet (A ∪ B)).ncard := by
    have hle_e : G.vertexConnectivity ≤ (G.externalNeighborSet (A ∪ B)).encard :=
      hsemi_union.isVertexCut.vertexConnectivity_le
    rw [hκ, ← (Set.toFinite (G.externalNeighborSet (A ∪ B))).cast_ncard_eq] at hle_e
    exact Nat.cast_le.mp hle_e
  have hsubmod := G.ncard_externalNeighborSet_inter_add_union_le A B
  have hNI_eq : (G.externalNeighborSet (A ∩ B)).ncard = κ := by omega
  refine isGraphFragment_iff.mpr ⟨hAB, hC_inter_ne, ?_⟩
  rw [← (Set.toFinite (G.externalNeighborSet (A ∩ B))).cast_ncard_eq, hNI_eq, hκ]

/-- A subset $A \subseteq V$ is a **graph atom** of $G$ if $A$ is a fragment of $G$ of minimum
cardinality among all fragments of $G$. -/
def IsGraphAtom (G : SimpleGraph V) (A : Set V) : Prop :=
  G.IsGraphFragment A ∧ ∀ B : Set V, G.IsGraphFragment B → A.ncard ≤ B.ncard

theorem isGraphAtom_def (G : SimpleGraph V) (A : Set V) :
    G.IsGraphAtom A =
      (G.IsGraphFragment A ∧ ∀ B : Set V, G.IsGraphFragment B → A.ncard ≤ B.ncard) := by rfl

theorem IsGraphAtom.isEnd [Finite V] {A : Set V} (hA : G.IsGraphAtom A) :
    G.IsEnd (G.externalNeighborSet A) A := by
  refine ⟨hA.1, fun S' F' hF' hsub ↦ ?_⟩
  have hGF' : G.IsGraphFragment F' := by
    have heq := hF'.externalNeighborSet_eq (Set.toFinite S')
    rwa [IsGraphFragment, heq]
  exact Set.eq_of_subset_of_ncard_le hsub (hA.2 F' hGF') (Set.toFinite A)

theorem IsGraphAtom.map_iso (e : G ≃g H) {A : Set V}
    (hA : G.IsGraphAtom A) : H.IsGraphAtom (e '' A) := by
  refine ⟨hA.1.map_iso e, fun B hB ↦ ?_⟩
  have hpre : G.IsGraphFragment (e.symm '' B) := hB.map_iso e.symm
  have hle := hA.2 (e.symm '' B) hpre
  rwa [Set.ncard_image_of_injective A e.injective,
    ← Set.ncard_image_of_injective B e.symm.injective]

/-- Every non-complete finite simple graph admits at least one atom. -/
theorem exists_isGraphAtom_of_ne_top [Finite V] (hne : G ≠ ⊤) :
    ∃ A : Set V, G.IsGraphAtom A := by
  obtain ⟨S₀, F₀, hF₀⟩ := exists_isFragment_of_ne_top hne
  have hGF₀ : G.IsGraphFragment F₀ := by
    have heq := hF₀.externalNeighborSet_eq (Set.toFinite S₀)
    rwa [IsGraphFragment, heq]
  let P : ℕ → Prop := fun m ↦ ∃ A : Set V, G.IsGraphFragment A ∧ A.ncard = m
  have hex : ∃ m, P m := ⟨F₀.ncard, F₀, hGF₀, rfl⟩
  classical
  obtain ⟨A, hGA, hcard⟩ := Nat.find_spec hex
  refine ⟨A, hGA, fun B hB ↦ ?_⟩
  rw [hcard]
  exact Nat.find_min' hex ⟨B, hB, rfl⟩

/-- **Atom Trichotomy**: if $A$ is an atom and $B$ is a fragment of a finite graph $G$, then $A$ is
contained in $B$, $N(B)$, or $\overline{B}$ (and since $A \ne \emptyset$, these three cases are
mutually exclusive). -/
theorem IsGraphAtom.trichotomy_of_isGraphFragment [Finite V] {A B : Set V}
    (hA : G.IsGraphAtom A) (hB : G.IsGraphFragment B) :
    (A ⊆ B ∧ Disjoint A (G.externalNeighborSet B) ∧ Disjoint A (G.fragmentCompl B)) ∨
      (A ⊆ G.externalNeighborSet B ∧ Disjoint A B ∧ Disjoint A (G.fragmentCompl B)) ∨
      (A ⊆ G.fragmentCompl B ∧ Disjoint A B ∧ Disjoint A (G.externalNeighborSet B)) := by
  by_cases hAB : (A ∩ B).Nonempty
  · have hfrag := hA.1.inter hB hAB (hA.2 _ hB.compl)
    have heq : A ∩ B = A :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_left (hA.2 _ hfrag) (Set.toFinite A)
    have hsub : A ⊆ B := heq ▸ Set.inter_subset_right
    exact Or.inl ⟨hsub, Disjoint.mono_left hsub (G.disjoint_externalNeighborSet B),
      Disjoint.mono_left hsub (G.disjoint_fragmentCompl_left B)⟩
  · by_cases hACB : (A ∩ G.fragmentCompl B).Nonempty
    · have hCB : G.IsGraphFragment (G.fragmentCompl B) := hB.compl
      have hfrag := hA.1.inter hCB hACB (hA.2 _ hCB.compl)
      have heq : A ∩ G.fragmentCompl B = A :=
        Set.eq_of_subset_of_ncard_le Set.inter_subset_left (hA.2 _ hfrag) (Set.toFinite A)
      have hsub : A ⊆ G.fragmentCompl B := heq ▸ Set.inter_subset_right
      exact Or.inr (Or.inr ⟨hsub, Disjoint.mono_left hsub (G.disjoint_fragmentCompl_left B).symm,
        Disjoint.mono_left hsub (G.disjoint_externalNeighborSet_fragmentCompl B).symm⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hAB hACB
      have hdisjB : Disjoint A B := Set.disjoint_iff_inter_eq_empty.mpr hAB
      have hdisjCB : Disjoint A (G.fragmentCompl B) := Set.disjoint_iff_inter_eq_empty.mpr hACB
      refine Or.inr (Or.inl ⟨fun x hxA ↦ ?_, hdisjB, hdisjCB⟩)
      rcases G.mem_or_mem_externalNeighborSet_or_mem_fragmentCompl B x with hxB | hxNB | hxCB
      · exact False.elim (Set.disjoint_left.mp hdisjB hxA hxB)
      · exact hxNB
      · exact False.elim (Set.disjoint_left.mp hdisjCB hxA hxCB)

/-- Any two atoms of a finite simple graph are either equal or disjoint. -/
theorem IsGraphAtom.eq_or_disjoint [Finite V] {A B : Set V}
    (hA : G.IsGraphAtom A) (hB : G.IsGraphAtom B) : A = B ∨ Disjoint A B := by
  rcases hA.trichotomy_of_isGraphFragment hB.1 with ⟨hsub, _, _⟩ | ⟨_, hdB, _⟩ | ⟨_, hdB, _⟩
  · exact Or.inl (Set.eq_of_subset_of_ncard_le hsub (hB.2 A hA.1) (Set.toFinite B))
  · exact Or.inr hdB
  · exact Or.inr hdB

end FragmentsAndAtoms

/-! ### 2. Watkins's (1970) Vertex-Connectivity Lower Bound -/

section Watkins

/-- **Watkins's Vertex-Connectivity Lower Bound (1970)**: for every finite connected
vertex-transitive simple graph $G$ of degree $k \ge 2$,
$$2(k + 1) \le 3 \kappa(G).$$ -/
theorem IsVertexTransitive.two_mul_add_one_le_three_mul_vertexConnectivity
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 2 ≤ k) :
    (2 * (k + 1) : ℕ∞) ≤ 3 * G.vertexConnectivity := by
  classical
  have hneV : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := hneV
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, G.vertexConnectivity = κ := by
    have hlt : G.vertexConnectivity < ⊤ :=
      G.vertexConnectivity_le_card.trans_lt (by simp [ENat.card_eq_coe_fintype_card])
    exact ⟨G.vertexConnectivity.toNat, (ENat.natCast_toNat hlt.ne).symm⟩
  suffices hnat : 2 * (k + 1) ≤ 3 * κ by
    rw [hκ]
    exact_mod_cast hnat
  by_cases htop : G = ⊤
  · subst htop
    have hk_eq : k = Fintype.card V - 1 := by
      have hdeg := hreg v₀
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
      have hnb : (⊤ : SimpleGraph V).neighborFinset v₀ = Finset.univ.erase v₀ := by
        ext x; simp [eq_comm]
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hdeg
      exact hdeg.symm
    have hκ_eq : κ = Fintype.card V - 1 := by
      have hvc := SimpleGraph.vertexConnectivity_top (V := V)
      rw [hκ, ENat.card_eq_coe_fintype_card] at hvc
      have hsub : ((Fintype.card V : ℕ∞) - 1) = ((Fintype.card V - 1 : ℕ) : ℕ∞) := by simp
      rw [hsub] at hvc
      exact Nat.cast_injective hvc
    omega
  · obtain ⟨A, hAtom⟩ := exists_isGraphAtom_of_ne_top htop
    obtain ⟨hA_ne, hCA_ne, _⟩ := isGraphFragment_iff.mp hAtom.1
    have hNA_card : (G.externalNeighborSet A).ncard = κ :=
      hAtom.1.ncard_eq_of_vertexConnectivity_eq hκ
    set m := A.ncard
    have hm_pos : 1 ≤ m := (Set.ncard_pos (Set.toFinite A)).mpr hA_ne
    obtain ⟨a₀, ha₀⟩ := hA_ne
    -- Every neighbor of `a₀` lies in `(A \ {a₀}) ∪ N(A)`, giving `k ≤ (m - 1) + κ`.
    have hk_le : k ≤ (m - 1) + κ := by
      have hsub : G.neighborSet a₀ ⊆ (A \ {a₀}) ∪ G.externalNeighborSet A := by
        intro y hy
        by_cases hyA : y ∈ A
        · exact Or.inl ⟨hyA, (G.ne_of_adj hy).symm⟩
        · exact Or.inr ⟨hyA, a₀, ha₀, hy⟩
      have hk_deg : (G.neighborSet a₀).ncard = k := by
        have hfin_eq : (G.neighborSet a₀).toFinset = G.neighborFinset a₀ := by
          ext x; simp
        rw [Set.ncard_eq_toFinset_card', hfin_eq, G.card_neighborFinset_eq_degree, hreg a₀]
      have hle1 : k ≤ ((A \ {a₀}) ∪ G.externalNeighborSet A).ncard :=
        hk_deg ▸ Set.ncard_le_ncard hsub
      have hle2 : ((A \ {a₀}) ∪ G.externalNeighborSet A).ncard ≤
          (A \ {a₀}).ncard + (G.externalNeighborSet A).ncard := Set.ncard_union_le _ _
      have hsdiff : (A \ {a₀}).ncard = m - 1 := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha₀), Set.ncard_singleton]
      omega
    by_cases hm1 : m = 1
    · omega
    · have hm2 : 2 ≤ m := by omega
      -- Family of atomic translates `φ '' A` forms a partition of `V` into blocks of size `m`.
      let blocks : Finset (Finset V) :=
        Finset.univ.filter fun B : Finset V ↦ ∃ φ : G ≃g G, (B : Set V) = φ '' A
      have hblock_atom : ∀ B ∈ blocks, G.IsGraphAtom (B : Set V) := by
        intro B hB
        obtain ⟨φ, hφ⟩ := (Finset.mem_filter.mp hB).2
        rw [hφ]
        exact hAtom.map_iso φ
      have hblock_card : ∀ B ∈ blocks, B.card = m := by
        intro B hB
        obtain ⟨φ, hφ⟩ := (Finset.mem_filter.mp hB).2
        rw [← Set.ncard_coe_finset, hφ, Set.ncard_image_of_injective A φ.injective]
      have hblock_disj : (blocks : Set (Finset V)).PairwiseDisjoint id := by
        intro B₁ hB₁ B₂ hB₂ hne
        rcases (hblock_atom B₁ hB₁).eq_or_disjoint (hblock_atom B₂ hB₂) with heq | hdisj
        · exact False.elim (hne (Finset.coe_injective heq))
        · exact Finset.disjoint_coe.mp hdisj
      have hmem_block : ∀ x : V, ∃ B ∈ blocks, x ∈ B := by
        intro x
        obtain ⟨φ, hφ⟩ := hvt a₀ x
        refine ⟨(φ '' A).toFinset, ?_, Set.mem_toFinset.mpr ⟨a₀, ha₀, hφ⟩⟩
        simp only [blocks, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨φ, Set.coe_toFinset _⟩
      let subBlocks : Finset (Finset V) :=
        blocks.filter fun B ↦ (B : Set V) ⊆ G.externalNeighborSet A
      have hNA_eq_biUnion :
          (G.externalNeighborSet A).toFinset = subBlocks.biUnion id := by
        ext x
        simp only [Set.mem_toFinset, Finset.mem_biUnion, id_eq]
        constructor
        · intro hxN
          obtain ⟨B, hB, hxB⟩ := hmem_block x
          refine ⟨B, Finset.mem_filter.mpr ⟨hB, ?_⟩, hxB⟩
          rcases (hblock_atom B hB).trichotomy_of_isGraphFragment hAtom.1 with
            ⟨_, hdN, _⟩ | ⟨hsubN, _, _⟩ | ⟨_, _, hdN⟩
          · exact False.elim (Set.disjoint_left.mp hdN hxB hxN)
          · exact hsubN
          · exact False.elim (Set.disjoint_left.mp hdN hxB hxN)
        · rintro ⟨B, hB, hxB⟩
          exact (Finset.mem_filter.mp hB).2 hxB
      have hκ_eq_mul : κ = subBlocks.card * m := by
        rw [← hNA_card, Set.ncard_eq_toFinset_card', hNA_eq_biUnion,
          Finset.card_biUnion (hblock_disj.subset (Finset.filter_subset _ _))]
        have hsum_eq : ∑ B ∈ subBlocks, (id B).card = ∑ _B ∈ subBlocks, m :=
          Finset.sum_congr rfl fun B hB ↦ hblock_card B (Finset.mem_filter.mp hB).1
        rw [hsum_eq, Finset.sum_const, smul_eq_mul]
      -- Connectivity forces `1 ≤ subBlocks.card` (`N(A)` nonempty).
      have hNA_ne : (G.externalNeighborSet A).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hnp := hAtom.1.1.not_preconnected
        rw [hemp, Set.compl_empty] at hnp
        have hpre : (G.induce Set.univ).Preconnected := fun ⟨x, _⟩ ⟨y, _⟩ ↦ by
          obtain ⟨p⟩ := hconn x y
          exact ⟨p.induce Set.univ fun _ _ ↦ trivial⟩
        exact hnp hpre
      have ht_pos : 1 ≤ subBlocks.card := by
        by_contra ht0
        have h0 : subBlocks.card = 0 := by omega
        rw [h0, zero_mul] at hκ_eq_mul
        have hpos : 0 < (G.externalNeighborSet A).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr hNA_ne
        omega
      -- And `subBlocks.card ≠ 1`: if `N(A) = B` were a single atom, `N(B)` would contain both `A`
      -- and an atom meeting `fragmentCompl A`, giving `κ = |N(B)| ≥ 2m > m = κ`!
      have ht_ge2 : 2 ≤ subBlocks.card := by
        by_contra htlt
        have ht1 : subBlocks.card = 1 := by omega
        obtain ⟨B, hB_only⟩ := Finset.card_eq_one.mp ht1
        have hB_mem : B ∈ subBlocks := hB_only ▸ Finset.mem_singleton_self B
        have hB_atom : G.IsGraphAtom (B : Set V) :=
          hblock_atom B (Finset.mem_filter.mp hB_mem).1
        have hNA_eq_B : G.externalNeighborSet A = (B : Set V) := by
          have hfin_eq : (G.externalNeighborSet A).toFinset = B := by
            rw [hNA_eq_biUnion, hB_only]
            simp
          simpa using congrArg (fun s : Finset V ↦ (s : Set V)) hfin_eq
        -- Pick an edge between `A` and `B = N(A)` -> `A ⊆ N(B)`
        obtain ⟨b₁, hb₁N⟩ := hNA_ne
        have hb₁B : b₁ ∈ (B : Set V) := hNA_eq_B ▸ hb₁N
        obtain ⟨_, a₁, ha₁A, hadj₁⟩ := hb₁N
        have ha₁_notB : a₁ ∉ (B : Set V) := by
          rw [← hNA_eq_B]
          exact fun h ↦ h.1 ha₁A
        have ha₁NB' : a₁ ∈ G.externalNeighborSet (B : Set V) := ⟨ha₁_notB, b₁, hb₁B, hadj₁.symm⟩
        have hA_sub_NB : A ⊆ G.externalNeighborSet (B : Set V) := by
          rcases hAtom.trichotomy_of_isGraphFragment hB_atom.1 with
            ⟨_, hdN, _⟩ | ⟨hsub, _, _⟩ | ⟨_, _, hdN⟩
          · exact False.elim (Set.disjoint_left.mp hdN ha₁A ha₁NB')
          · exact hsub
          · exact False.elim (Set.disjoint_left.mp hdN ha₁A ha₁NB')
        -- Also `N(fragmentCompl A) = N(A) = B`, which is nonempty, so pick `b₂ ∈ B` adjacent to
        -- some `z ∈ fragmentCompl A`!
        have hNCA_eq_B : G.externalNeighborSet (G.fragmentCompl A) = (B : Set V) := by
          rw [hAtom.1.externalNeighborSet_fragmentCompl, hNA_eq_B]
        have hb₁NCA : b₁ ∈ G.externalNeighborSet (G.fragmentCompl A) := hNCA_eq_B.symm ▸ hb₁B
        obtain ⟨_, z, hzCA, hadj₂⟩ := hb₁NCA
        have hz_notB : z ∉ (B : Set V) := by
          rw [← hNA_eq_B]
          exact (mem_fragmentCompl_iff.mp hzCA).2
        have hzNB : z ∈ G.externalNeighborSet (B : Set V) := ⟨hz_notB, b₁, hb₁B, hadj₂.symm⟩
        obtain ⟨C, hC_blk, hzC⟩ := hmem_block z
        have hC_atom : G.IsGraphAtom (C : Set V) := hblock_atom C hC_blk
        have hC_sub_NB : (C : Set V) ⊆ G.externalNeighborSet (B : Set V) := by
          rcases hC_atom.trichotomy_of_isGraphFragment hB_atom.1 with
            ⟨_, hdN, _⟩ | ⟨hsub, _, _⟩ | ⟨_, _, hdN⟩
          · exact False.elim (Set.disjoint_left.mp hdN hzC hzNB)
          · exact hsub
          · exact False.elim (Set.disjoint_left.mp hdN hzC hzNB)
        have hAC_disj : Disjoint A (C : Set V) := by
          rcases hAtom.eq_or_disjoint hC_atom with heq | hdisj
          · exfalso
            exact (mem_fragmentCompl_iff.mp hzCA).1 (heq.symm ▸ hzC)
          · exact hdisj
        have hNB_card : (G.externalNeighborSet (B : Set V)).ncard = κ :=
          hB_atom.1.ncard_eq_of_vertexConnectivity_eq hκ
        have h2m_le : 2 * m ≤ κ := by
          calc
            2 * m = A.ncard + (C : Set V).ncard := by
              rw [Set.ncard_coe_finset, hblock_card C hC_blk]
              omega
            _ = (A ∪ (C : Set V)).ncard := (Set.ncard_union_eq hAC_disj).symm
            _ ≤ (G.externalNeighborSet (B : Set V)).ncard :=
              Set.ncard_le_ncard (Set.union_subset hA_sub_NB hC_sub_NB)
            _ = κ := hNB_card
        have hκ_eq_m : κ = m := by rw [hκ_eq_mul, ht1, one_mul]
        omega
      -- Now `k ≤ (m - 1) + t * m`, `2 ≤ m`, `2 ≤ t` gives `2 * (k + 1) ≤ 3 * (t * m) = 3 * κ`!
      set t := subBlocks.card
      have h1 : 2 * (k + 1) ≤ 2 * m * (t + 1) := by
        have : k + 1 ≤ m * (t + 1) := by
          calc
            k + 1 ≤ m + t * m := by omega
            _ = m * (t + 1) := by ring
        linarith
      have h2 : 2 * m * (t + 1) ≤ 3 * (t * m) := by nlinarith
      omega

/-- Every finite connected vertex-transitive graph of degree $k \ge 3$ is $3$-vertex-connected. -/
theorem IsVertexTransitive.isVertexConnected_three_of_three_le_degree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 3 ≤ k) :
    G.IsVertexConnected 3 := by
  have _ : Nonempty V := hconn.nonempty
  change G.IsVertexConnected ((3 : ℕ) : ℕ∞)
  rw [isVertexConnected_iff_le_vertexConnectivity]
  have hbound :=
    hvt.two_mul_add_one_le_three_mul_vertexConnectivity hconn hreg (by omega : 2 ≤ k)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, G.vertexConnectivity = κ := by
    have hlt : G.vertexConnectivity < ⊤ :=
      G.vertexConnectivity_le_card.trans_lt (by simp [ENat.card_eq_coe_fintype_card])
    exact ⟨G.vertexConnectivity.toNat, (ENat.natCast_toNat hlt.ne).symm⟩
  rw [hκ] at hbound ⊢
  have hnat : 2 * (k + 1) ≤ 3 * κ := by exact_mod_cast hbound
  exact_mod_cast (show 3 ≤ κ by omega)

end Watkins

/-! ### 3. Boundary Sharpness on $K_2$ and Tight Witness on $C_6$ -/

section SharpnessWitnesses

/-- Boundary sharpness on $K_2$: $K_2$ is connected, vertex-transitive, and $1$-regular with
$\kappa(K_2) = 1$, showing that $k \ge 2$ in Watkins's bound $2(k + 1) \le 3\kappa$ is sharp. -/
theorem completeGraph_fin_two_watkins_boundary :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (⊤ : SimpleGraph (Fin 2)).IsVertexTransitive ∧
      (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 ∧
      (⊤ : SimpleGraph (Fin 2)).vertexConnectivity = 1 := by
  refine ⟨SimpleGraph.connected_top, ?_, ?_, ?_⟩
  · intro u v
    exact ⟨SimpleGraph.Iso.completeGraph (Equiv.swap u v), Equiv.swap_apply_left u v⟩
  · intro v
    fin_cases v <;> decide
  · rw [SimpleGraph.vertexConnectivity_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rfl

/-- Positive witness on $C_6$: $C_6$ is connected, vertex-transitive, and $2$-regular, so
$2(2 + 1) \le 3 \kappa(C_6)$ gives $2 \le \kappa(C_6)$. -/
theorem cycleGraph_six_watkins_witness :
    (SimpleGraph.cycleGraph 6).Connected ∧
      (SimpleGraph.cycleGraph 6).IsVertexTransitive ∧
      (SimpleGraph.cycleGraph 6).IsRegularOfDegree 2 ∧
      (6 : ℕ∞) ≤ 3 * (SimpleGraph.cycleGraph 6).vertexConnectivity := by
  have hconn : (SimpleGraph.cycleGraph 6).Connected := by
    have h01 : (SimpleGraph.cycleGraph 6).Adj 0 1 := by decide
    have h12 : (SimpleGraph.cycleGraph 6).Adj 1 2 := by decide
    have h23 : (SimpleGraph.cycleGraph 6).Adj 2 3 := by decide
    have h34 : (SimpleGraph.cycleGraph 6).Adj 3 4 := by decide
    have h45 : (SimpleGraph.cycleGraph 6).Adj 4 5 := by decide
    have hr : ∀ v : Fin 6, (SimpleGraph.cycleGraph 6).Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact .rfl
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
      · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
      · exact (((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable).trans
          h45.reachable
    exact SimpleGraph.Connected.mk fun u v ↦ (hr u).symm.trans (hr v)
  have hvt : (SimpleGraph.cycleGraph 6).IsVertexTransitive := by
    intro u v
    refine ⟨{ toEquiv := Equiv.addRight (v - u), map_rel_iff' := ?_ }, ?_⟩
    · intro a b
      change (SimpleGraph.cycleGraph 6).Adj (a + (v - u)) (b + (v - u)) ↔
        (SimpleGraph.cycleGraph 6).Adj a b
      revert u v a b; decide
    · change u + (v - u) = v
      exact add_sub_cancel u v
  have hreg : (SimpleGraph.cycleGraph 6).IsRegularOfDegree 2 := by
    intro v; fin_cases v <;> decide
  refine ⟨hconn, hvt, hreg, ?_⟩
  have h6 : (6 : ℕ∞) = 2 * (2 + 1) := by decide
  rw [h6]
  exact hvt.two_mul_add_one_le_three_mul_vertexConnectivity hconn hreg (by decide : 2 ≤ 2)

end SharpnessWitnesses

end SimpleGraph
