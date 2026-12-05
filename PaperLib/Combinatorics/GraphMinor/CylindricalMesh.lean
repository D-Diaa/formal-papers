module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.Grid.ParityGrid
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.GraphMinor.OddCyclePacking

/-!
# Annulus Grids, Elementary Annulus Walls, and Cylindrical Meshes

This module formalizes annulus grids (`Combinatorics.Grid.annulusGrid`), elementary annulus
walls (`Combinatorics.Grid.elementaryAnnulusWall`), the topological-minor annulus-wall predicate
(`SimpleGraph.IsAnnulusWall`), and cylindrical meshes (`SimpleGraph.CylindricalMesh`), extending
`Combinatorics.Grid.rectGridGraph`, `Combinatorics.Grid.cylindricalGrid`,
`SimpleGraph.IsTopologicalMinor`, and `SimpleGraph.HasOddCyclePacking`, together with the
canonical cylindrical mesh witness `Combinatorics.Grid.cylindricalGridCylindricalMesh`. All proofs
use standard Lean axioms only.
-/

public section

universe u

namespace Combinatorics.Grid

/-! ### 1. Annulus Grids and Elementary Annulus Walls -/

section AnnulusWall

/-- The $(n \times m)$-annulus grid on `Fin n × Fin m`: `rectGridGraph n m` plus the horizontal
wrap-around edges `{(i, 0), (i, m - 1)}` for `3 ≤ m`. -/
@[expose] def annulusGrid (n m : ℕ) : SimpleGraph (Fin n × Fin m) where
  Adj u v := (rectGridGraph n m).Adj u v ∨
    (3 ≤ m ∧ u.1 = v.1 ∧ ((u.2.1 = 0 ∧ v.2.1 = m - 1) ∨ (u.2.1 = m - 1 ∧ v.2.1 = 0)))
  symm := ⟨fun _ _ h ↦ h.elim (fun h' ↦ Or.inl h'.symm) (fun ⟨hm, h1, h2⟩ ↦ Or.inr ⟨hm, h1.symm,
    h2.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩)⟩
  loopless := ⟨fun u h ↦ h.elim (fun h' ↦ (rectGridGraph n m).loopless.irrefl u h')
    (fun ⟨hm, _, h2⟩ ↦ by rcases h2 with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega)⟩

/-- Definitional unfolding of `Combinatorics.Grid.annulusGrid`. -/
lemma annulusGrid_def (n m : ℕ) : annulusGrid n m =
    { Adj := fun u v ↦ (rectGridGraph n m).Adj u v ∨
        (3 ≤ m ∧ u.1 = v.1 ∧ ((u.2.1 = 0 ∧ v.2.1 = m - 1) ∨ (u.2.1 = m - 1 ∧ v.2.1 = 0)))
      symm := (annulusGrid n m).symm, loopless := (annulusGrid n m).loopless } := rfl

/-- Adjacency characterization in `Combinatorics.Grid.annulusGrid`. -/
@[simp, grind =] lemma annulusGrid_adj {n m : ℕ} {u v : Fin n × Fin m} :
    (annulusGrid n m).Adj u v ↔ (rectGridGraph n m).Adj u v ∨
      (3 ≤ m ∧ u.1 = v.1 ∧ ((u.2.1 = 0 ∧ v.2.1 = m - 1) ∨ (u.2.1 = m - 1 ∧ v.2.1 = 0))) :=
  Iff.rfl

/-- `rectGridGraph n m` is a spanning subgraph of `annulusGrid n m`. -/
theorem rectGridGraph_le_annulusGrid (n m : ℕ) : rectGridGraph n m ≤ annulusGrid n m :=
  fun _ _ h ↦ Or.inl h

private lemma fin_sub_val_eq_one_iff {m : ℕ} (a b : Fin m) :
    (a - b : Fin m).val = 1 ↔ (2 ≤ m ∧ (b.1 + 1 = a.1 ∨ (a.1 = 0 ∧ b.1 = m - 1))) := by
  have ha := a.isLt; have hb := b.isLt; rw [Fin.val_sub]
  constructor
  · intro h
    have hm2 : 2 ≤ m := by
      by_contra hlt; have hm1 : m = 1 := by omega
      subst hm1; simp at h
    refine ⟨hm2, ?_⟩
    by_cases hab : b.1 ≤ a.1
    · rw [show m - b.1 + a.1 = m + (a.1 - b.1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at h
      exact Or.inl (by omega)
    · rw [Nat.mod_eq_of_lt (by omega)] at h; exact Or.inr ⟨by omega, by omega⟩
  · rintro ⟨hm2, h1 | ⟨h0, hm1⟩⟩
    · rw [show m - b.1 + a.1 = m + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [show m - b.1 + a.1 = 1 by omega, Nat.mod_eq_of_lt (by omega)]

/-- `annulusGrid n m` coincides with `cylindricalGrid n m` for all `n` and `m`. -/
theorem annulusGrid_eq_cylindricalGrid (n m : ℕ) : annulusGrid n m = cylindricalGrid n m := by
  ext u v
  rw [annulusGrid_adj, cylindricalGrid_adj_iff, rectGridGraph_eq_boxProd, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
  have hu2 := u.2.isLt; have hv2 := v.2.isLt
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h2, h1⟩) | ⟨hm3, h1, ⟨h0, hm1⟩ | ⟨hm1, h0⟩⟩)
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨?_, h1⟩
      rcases h2 with h2 | h2
      · exact Or.inr ((fin_sub_val_eq_one_iff v.2 u.2).mpr ⟨by omega, Or.inl h2⟩)
      · exact Or.inl ((fin_sub_val_eq_one_iff u.2 v.2).mpr ⟨by omega, Or.inl h2⟩)
    · exact Or.inr ⟨Or.inl ((fin_sub_val_eq_one_iff u.2 v.2).mpr ⟨by omega, Or.inr ⟨h0, hm1⟩⟩), h1⟩
    · exact Or.inr ⟨Or.inr ((fin_sub_val_eq_one_iff v.2 u.2).mpr ⟨by omega, Or.inr ⟨h0, hm1⟩⟩), h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h2 | h2, h1⟩)
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · rcases (fin_sub_val_eq_one_iff u.2 v.2).mp h2 with ⟨hm2, hstep | ⟨h0, hm1⟩⟩
      · exact Or.inl (Or.inr ⟨Or.inr hstep, h1⟩)
      · by_cases hm3 : 3 ≤ m
        · exact Or.inr ⟨hm3, h1, Or.inl ⟨h0, hm1⟩⟩
        · exact Or.inl (Or.inr ⟨Or.inl (by omega), h1⟩)
    · rcases (fin_sub_val_eq_one_iff v.2 u.2).mp h2 with ⟨hm2, hstep | ⟨h0, hm1⟩⟩
      · exact Or.inl (Or.inr ⟨Or.inl hstep, h1⟩)
      · by_cases hm3 : 3 ≤ m
        · exact Or.inr ⟨hm3, h1, Or.inr ⟨hm1, h0⟩⟩
        · exact Or.inl (Or.inr ⟨Or.inr (by omega), h1⟩)

/-- Canonical graph isomorphism between `annulusGrid n m` and `cylindricalGrid n m`. -/
@[expose] def annulusGridIsoCylindricalGrid (n m : ℕ) : annulusGrid n m ≃g cylindricalGrid n m where
  toEquiv := Equiv.refl (Fin n × Fin m)
  map_rel_iff' := by intro a b; simp [annulusGrid_eq_cylindricalGrid]

/-- Definitional unfolding of `Combinatorics.Grid.annulusGridIsoCylindricalGrid`. -/
lemma annulusGridIsoCylindricalGrid_def (n m : ℕ) :
    (annulusGridIsoCylindricalGrid n m).toEquiv = Equiv.refl (Fin n × Fin m) := rfl

/-- Evaluation of `Combinatorics.Grid.annulusGridIsoCylindricalGrid`. -/
@[simp, grind =] lemma annulusGridIsoCylindricalGrid_apply {n m : ℕ} (u : Fin n × Fin m) :
    annulusGridIsoCylindricalGrid n m u = u := rfl

/-- Inverse evaluation of `Combinatorics.Grid.annulusGridIsoCylindricalGrid`. -/
@[simp, grind =] lemma annulusGridIsoCylindricalGrid_symm_apply {n m : ℕ} (u : Fin n × Fin m) :
    (annulusGridIsoCylindricalGrid n m).symm u = u := rfl

/-- Every annulus grid of even circumference is bipartite. -/
theorem isBipartite_annulusGrid_even {n m : ℕ} (hm : Even m) : (annulusGrid n m).IsBipartite := by
  rw [annulusGrid_eq_cylindricalGrid]; exact isBipartite_cylindricalGrid hm

/-- Elementary $(n \times m)$-annulus wall on `Fin n × Fin (2 * m)`: `annulusGrid n (2 * m)` minus
vertical edges `{(i, j), (i + 1, j)}` with `i % 2 ≠ j % 2`. -/
@[expose] def elementaryAnnulusWall (n m : ℕ) : SimpleGraph (Fin n × Fin (2 * m)) where
  Adj u v := (annulusGrid n (2 * m)).Adj u v ∧
    (u.2 = v.2 → min (u.1 : ℕ) (v.1 : ℕ) % 2 = (u.2 : ℕ) % 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hc ↦ by rw [min_comm, hc]; exact h.2 hc.symm⟩⟩
  loopless := ⟨fun u h ↦ (annulusGrid n (2 * m)).loopless.irrefl u h.1⟩

/-- Definitional unfolding of `Combinatorics.Grid.elementaryAnnulusWall`. -/
lemma elementaryAnnulusWall_def (n m : ℕ) : elementaryAnnulusWall n m =
    { Adj := fun u v ↦ (annulusGrid n (2 * m)).Adj u v ∧
        (u.2 = v.2 → min (u.1 : ℕ) (v.1 : ℕ) % 2 = (u.2 : ℕ) % 2)
      symm := (elementaryAnnulusWall n m).symm
      loopless := (elementaryAnnulusWall n m).loopless } := rfl

/-- Adjacency characterization in `Combinatorics.Grid.elementaryAnnulusWall`. -/
@[simp, grind =] lemma elementaryAnnulusWall_adj {n m : ℕ} {u v : Fin n × Fin (2 * m)} :
    (elementaryAnnulusWall n m).Adj u v ↔ (annulusGrid n (2 * m)).Adj u v ∧
      (u.2 = v.2 → min (u.1 : ℕ) (v.1 : ℕ) % 2 = (u.2 : ℕ) % 2) := Iff.rfl

/-- `elementaryAnnulusWall n m` is a spanning subgraph of `annulusGrid n (2 * m)`. -/
theorem elementaryAnnulusWall_le_annulusGrid (n m : ℕ) :
    elementaryAnnulusWall n m ≤ annulusGrid n (2 * m) := fun _ _ h ↦ h.1

/-- Every elementary $(n \times m)$-annulus wall is bipartite. -/
theorem isBipartite_elementaryAnnulusWall (n m : ℕ) : (elementaryAnnulusWall n m).IsBipartite :=
  let ⟨c⟩ := isBipartite_annulusGrid_even (n := n) (even_two_mul m)
  ⟨c.comp (SimpleGraph.Hom.ofLE (elementaryAnnulusWall_le_annulusGrid n m))⟩

/-- Every elementary $(n \times m)$-annulus wall has no odd cycle packing of size $1$. -/
theorem not_hasOddCyclePacking_elementaryAnnulusWall (n m : ℕ) :
    ¬ (elementaryAnnulusWall n m).HasOddCyclePacking 1 := by
  rw [SimpleGraph.HasOddCyclePacking.one_iff_not_isBipartite, not_not]
  exact isBipartite_elementaryAnnulusWall n m

end AnnulusWall

end Combinatorics.Grid

namespace SimpleGraph

open Combinatorics.Grid

variable {V : Type u}

/-! ### 2. Annulus Walls and Cylindrical Meshes -/

/-- A graph `G` contains an $(n \times m)$-annulus wall if `elementaryAnnulusWall n m` is a
topological minor of `G`. -/
@[expose] def IsAnnulusWall (G : SimpleGraph V) (n m : ℕ) : Prop :=
  IsTopologicalMinor (elementaryAnnulusWall n m) G

/-- Definitional unfolding of `SimpleGraph.IsAnnulusWall`. -/
lemma isAnnulusWall_def (G : SimpleGraph V) (n m : ℕ) :
    G.IsAnnulusWall n m = IsTopologicalMinor (elementaryAnnulusWall n m) G := rfl

/-- Unfolding characterization of `SimpleGraph.IsAnnulusWall`. -/
@[simp, grind =] lemma isAnnulusWall_iff {G : SimpleGraph V} {n m : ℕ} :
    G.IsAnnulusWall n m ↔ IsTopologicalMinor (elementaryAnnulusWall n m) G := Iff.rfl

/-- Every elementary $(n \times m)$-annulus wall satisfies `IsAnnulusWall`. -/
theorem isAnnulusWall_elementaryAnnulusWall (n m : ℕ) :
    (elementaryAnnulusWall n m).IsAnnulusWall n m := IsTopologicalMinor.refl _

/-- Containing an annulus wall is monotone under supergraphs. -/
theorem IsAnnulusWall.mono {G₁ G₂ : SimpleGraph V} {n m : ℕ} (hle : G₁ ≤ G₂)
    (h : G₁.IsAnnulusWall n m) : G₂.IsAnnulusWall n m :=
  h.trans (Copy.ofLE G₁ G₂ hle).isTopologicalMinor

/-- Every graph containing an $(n \times m)$-annulus wall has it as a minor. -/
theorem IsAnnulusWall.isMinor {G : SimpleGraph V} {n m : ℕ} (h : G.IsAnnulusWall n m) :
    IsMinor (elementaryAnnulusWall n m) G := IsTopologicalMinor.isMinor h

/-- Negative witness: `⊥` on `Fin 2` does not contain a $(2 \times 2)$-annulus wall. -/
theorem not_isAnnulusWall_bot : ¬ (⊥ : SimpleGraph (Fin 2)).IsAnnulusWall 2 2 := by
  rintro ⟨f, hf, _⟩; have hle := Fintype.card_le_of_injective f hf; simp at hle

/-- An $(n \times m)$-cylindrical mesh in `G`: $m$ pairwise vertex-disjoint concentric cycles and
$n$ pairwise vertex-disjoint radial paths (rails) meeting in shared paths (singletons on the
boundary cycles/rails) in consistent cyclic and sequential order. -/
structure CylindricalMesh (G : SimpleGraph V) (n m : ℕ) where
  /-- Base vertex of each concentric cycle (on rail `0` when `0 < n`). -/
  cycleStart : Fin m → V
  /-- The $m$ concentric cycles in `G`. -/
  cycles : ∀ i : Fin m, G.Walk (cycleStart i) (cycleStart i)
  /-- Each concentric walk is a cycle. -/
  cycles_isCycle : ∀ i : Fin m, (cycles i).IsCycle
  /-- Concentric cycles are pairwise vertex-disjoint. -/
  cycles_disjoint : Pairwise fun i₁ i₂ ↦
    Disjoint {v : V | v ∈ (cycles i₁).support} {v : V | v ∈ (cycles i₂).support}
  /-- Starting vertex of each radial path (on cycle `0` when `0 < m`). -/
  railStart : Fin n → V
  /-- Ending vertex of each radial path (on cycle `m - 1` when `0 < m`). -/
  railEnd : Fin n → V
  /-- The $n$ radial paths (rails) in `G`. -/
  rails : ∀ j : Fin n, G.Walk (railStart j) (railEnd j)
  /-- Each radial walk is a simple path. -/
  rails_isPath : ∀ j : Fin n, (rails j).IsPath
  /-- Radial paths are pairwise vertex-disjoint. -/
  rails_disjoint : Pairwise fun j₁ j₂ ↦
    Disjoint {v : V | v ∈ (rails j₁).support} {v : V | v ∈ (rails j₂).support}
  /-- When `0 < n`, `cycleStart i` lies on `rails 0`. -/
  cycleStart_mem : ∀ (i : Fin m) (hn : 0 < n), cycleStart i ∈ (rails ⟨0, hn⟩).support
  /-- When `0 < m`, each rail starts on `cycles 0`. -/
  railStart_mem : ∀ (j : Fin n) (hm : 0 < m), railStart j ∈ (cycles ⟨0, hm⟩).support
  /-- When `0 < m`, each rail ends on `cycles (m - 1)`. -/
  railEnd_mem : ∀ (j : Fin n) (hm : 0 < m),
    railEnd j ∈ (cycles ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).support
  /-- Every intersection `cycles i ∩ rails j` is a nonempty path shared by both walks. -/
  inter_isPath : ∀ (i : Fin m) (j : Fin n), ∃ (a b : V) (q : G.Walk a b), q.IsPath ∧
    (∀ v : V, v ∈ q.support ↔ v ∈ (cycles i).support ∧ v ∈ (rails j).support) ∧
    (∀ e ∈ q.edges, e ∈ (cycles i).edges ∧ e ∈ (rails j).edges)
  /-- On boundary cycles or boundary rails, `cycles i ∩ rails j` has at most one vertex. -/
  inter_subsingleton : ∀ (i : Fin m) (j : Fin n),
    (i.1 = 0 ∨ i.1 = m - 1 ∨ j.1 = 0 ∨ j.1 = n - 1) →
    ({v : V | v ∈ (cycles i).support} ∩ {v : V | v ∈ (rails j).support}).Subsingleton
  /-- Traversing `cycles i` from `cycleStart i` encounters `rails 0, ..., rails (n - 1)` in
  either forward cyclic order or reverse cyclic order (`P_0, P_{n-1}, ..., P_1`). -/
  cycle_order : ∀ (i : Fin m),
    (∀ ⦃j₁ j₂ : Fin n⦄, j₁ < j₂ → ∀ ⦃k₁ k₂ : ℕ⦄, k₁ < (cycles i).length → k₂ < (cycles i).length →
      (cycles i).getVert k₁ ∈ (rails j₁).support → (cycles i).getVert k₂ ∈ (rails j₂).support →
      k₁ < k₂) ∨
    (∀ ⦃j₁ j₂ : Fin n⦄, 0 < j₁.1 → j₁ < j₂ → ∀ ⦃k₁ k₂ : ℕ⦄, k₁ < (cycles i).length →
      k₂ < (cycles i).length → (cycles i).getVert k₁ ∈ (rails j₁).support →
      (cycles i).getVert k₂ ∈ (rails j₂).support → k₂ < k₁)
  /-- Traversing `rails j` encounters `cycles 0, ..., cycles (m - 1)` in strictly increasing
  order. -/
  rail_order : ∀ (j : Fin n) ⦃i₁ i₂ : Fin m⦄, i₁ < i₂ →
    ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ (rails j).length → k₂ ≤ (rails j).length →
      (rails j).getVert k₁ ∈ (cycles i₁).support → (rails j).getVert k₂ ∈ (cycles i₂).support →
      k₁ < k₂

namespace CylindricalMesh

variable {G : SimpleGraph V} {n m : ℕ}

/-- Vertex set of the $i$-th concentric cycle. -/
@[expose] def cycleSet (M : G.CylindricalMesh n m) (i : Fin m) : Set V :=
  {v : V | v ∈ (M.cycles i).support}

/-- Definitional unfolding of `SimpleGraph.CylindricalMesh.cycleSet`. -/
lemma cycleSet_def (M : G.CylindricalMesh n m) (i : Fin m) :
    M.cycleSet i = {v : V | v ∈ (M.cycles i).support} := rfl

/-- Membership characterization for `SimpleGraph.CylindricalMesh.cycleSet`. -/
@[simp, grind =] lemma mem_cycleSet_iff {M : G.CylindricalMesh n m} {i : Fin m} {v : V} :
    v ∈ M.cycleSet i ↔ v ∈ (M.cycles i).support := Iff.rfl

/-- Vertex set of the $j$-th radial path. -/
@[expose] def railSet (M : G.CylindricalMesh n m) (j : Fin n) : Set V :=
  {v : V | v ∈ (M.rails j).support}

/-- Definitional unfolding of `SimpleGraph.CylindricalMesh.railSet`. -/
lemma railSet_def (M : G.CylindricalMesh n m) (j : Fin n) :
    M.railSet j = {v : V | v ∈ (M.rails j).support} := rfl

/-- Membership characterization for `SimpleGraph.CylindricalMesh.railSet`. -/
@[simp, grind =] lemma mem_railSet_iff {M : G.CylindricalMesh n m} {j : Fin n} {v : V} :
    v ∈ M.railSet j ↔ v ∈ (M.rails j).support := Iff.rfl

/-- Every concentric cycle meets every radial path in a nonempty set of vertices. -/
theorem inter_nonempty (M : G.CylindricalMesh n m) (i : Fin m) (j : Fin n) :
    (M.cycleSet i ∩ M.railSet j).Nonempty := by
  obtain ⟨a, _, q, _, hv, _⟩ := M.inter_isPath i j
  exact ⟨a, (hv a).mp (Walk.start_mem_support q)⟩

/-- On boundary cycles or boundary rails, `cycles i ∩ rails j` has a unique vertex. -/
theorem inter_unique (M : G.CylindricalMesh n m) (i : Fin m) (j : Fin n)
    (hb : i.1 = 0 ∨ i.1 = m - 1 ∨ j.1 = 0 ∨ j.1 = n - 1) :
    ∃! v : V, v ∈ M.cycleSet i ∩ M.railSet j := by
  obtain ⟨v, hv⟩ := M.inter_nonempty i j
  exact ⟨v, hv, fun w hw ↦ M.inter_subsingleton i j hb hw hv⟩

/-- Union of all vertex sets of concentric cycles and radial paths of a cylindrical mesh. -/
@[expose] def vertexSet (M : G.CylindricalMesh n m) : Set V :=
  (⋃ i : Fin m, M.cycleSet i) ∪ (⋃ j : Fin n, M.railSet j)

/-- Definitional unfolding of `SimpleGraph.CylindricalMesh.vertexSet`. -/
lemma vertexSet_def (M : G.CylindricalMesh n m) :
    M.vertexSet = (⋃ i : Fin m, M.cycleSet i) ∪ (⋃ j : Fin n, M.railSet j) := rfl

/-- Membership characterization for `SimpleGraph.CylindricalMesh.vertexSet`. -/
@[simp, grind =] lemma mem_vertexSet_iff {M : G.CylindricalMesh n m} {v : V} :
    v ∈ M.vertexSet ↔ (∃ i : Fin m, v ∈ M.cycleSet i) ∨ (∃ j : Fin n, v ∈ M.railSet j) := by
  simp [vertexSet_def]

/-- Union subgraph `C_0 ∪ ... ∪ C_{m-1} ∪ P_0 ∪ ... ∪ P_{n-1}` on `M.vertexSet`. -/
@[expose] def graph (M : G.CylindricalMesh n m) : SimpleGraph M.vertexSet where
  Adj u v := (∃ i : Fin m, s(u.1, v.1) ∈ (M.cycles i).edges) ∨
    (∃ j : Fin n, s(u.1, v.1) ∈ (M.rails j).edges)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, by rwa [Sym2.eq_swap]⟩)
    (fun ⟨j, hj⟩ ↦ Or.inr ⟨j, by rwa [Sym2.eq_swap]⟩)⟩
  loopless := ⟨fun u h ↦ h.elim
    (fun ⟨i, hi⟩ ↦ G.loopless.irrefl u.1 ((M.cycles i).edges_subset_edgeSet hi))
    (fun ⟨j, hj⟩ ↦ G.loopless.irrefl u.1 ((M.rails j).edges_subset_edgeSet hj))⟩

/-- Definitional unfolding of `SimpleGraph.CylindricalMesh.graph`. -/
lemma graph_def (M : G.CylindricalMesh n m) : M.graph =
    { Adj := fun u v ↦ (∃ i : Fin m, s(u.1, v.1) ∈ (M.cycles i).edges) ∨
        (∃ j : Fin n, s(u.1, v.1) ∈ (M.rails j).edges)
      symm := M.graph.symm, loopless := M.graph.loopless } := rfl

/-- Adjacency characterization in `SimpleGraph.CylindricalMesh.graph`. -/
@[simp, grind =] lemma graph_adj {M : G.CylindricalMesh n m} {u v : M.vertexSet} :
    M.graph.Adj u v ↔ (∃ i : Fin m, s(u.1, v.1) ∈ (M.cycles i).edges) ∨
      (∃ j : Fin n, s(u.1, v.1) ∈ (M.rails j).edges) := Iff.rfl

/-- Every edge of `M.graph` is an edge of `G.induce M.vertexSet`. -/
theorem graph_le_induce (M : G.CylindricalMesh n m) : M.graph ≤ G.induce M.vertexSet :=
  fun _ _ h ↦ h.elim (fun ⟨i, hi⟩ ↦ (M.cycles i).edges_subset_edgeSet hi)
    (fun ⟨j, hj⟩ ↦ (M.rails j).edges_subset_edgeSet hj)

/-- A cylindrical mesh is bipartite if its union graph `M.graph` is bipartite. -/
@[expose] def IsBipartite (M : G.CylindricalMesh n m) : Prop := M.graph.IsBipartite

/-- Definitional unfolding of `SimpleGraph.CylindricalMesh.IsBipartite`. -/
lemma isBipartite_def (M : G.CylindricalMesh n m) : M.IsBipartite = M.graph.IsBipartite := rfl

/-- Unfolding characterization of `SimpleGraph.CylindricalMesh.IsBipartite`. -/
@[simp, grind =] lemma isBipartite_iff {M : G.CylindricalMesh n m} :
    M.IsBipartite ↔ M.graph.IsBipartite := Iff.rfl

/-- Every cylindrical mesh inside a bipartite graph is bipartite. -/
theorem isBipartite_of_isBipartite (M : G.CylindricalMesh n m) (hG : G.IsBipartite) :
    M.IsBipartite := by
  obtain ⟨c⟩ := hG
  exact ⟨c.comp ((Embedding.induce M.vertexSet).toHom.comp (Hom.ofLE M.graph_le_induce))⟩

end CylindricalMesh

/-- Negative witness: `⊥` on `Fin 2` admits no $(1 \times 1)$-cylindrical mesh. -/
theorem not_cylindricalMesh_bot : IsEmpty ((⊥ : SimpleGraph (Fin 2)).CylindricalMesh 1 1) := by
  refine ⟨fun M ↦ ?_⟩
  have hlen : 3 ≤ (M.cycles 0).length := (M.cycles_isCycle 0).three_le_length
  cases h : M.cycles 0 with
  | nil => simp [h] at hlen
  | cons hadj _ => exact hadj

end SimpleGraph

namespace Combinatorics.Grid

/-! ### 2b. Canonical Cylindrical Mesh on a Cylindrical Grid -/

private def gridRowPathAux (m n : ℕ) (i : Fin m) :
    ∀ (k : ℕ) (hk : k < n), (cylindricalGrid m n).Walk (i, ⟨k, hk⟩) (i, ⟨n - 1, by omega⟩) :=
  fun k hk ↦ if hlt : k + 1 < n then
      SimpleGraph.Walk.cons (by
        rw [← annulusGrid_eq_cylindricalGrid, annulusGrid_adj]
        exact Or.inl (IsRightStep.adj (by simp [isRightStep_iff])))
        (gridRowPathAux m n i (k + 1) hlt)
    else SimpleGraph.Walk.nil.copy rfl (Prod.ext rfl (Fin.ext (show k = n - 1 by omega)))
termination_by k => n - 1 - k

private lemma gridRowPathAux_len (m n : ℕ) (i : Fin m) (k : ℕ) (hk : k < n) :
    (gridRowPathAux m n i k hk).length = n - 1 - k := by
  unfold gridRowPathAux; split_ifs with hlt
  · simp only [SimpleGraph.Walk.length_cons]
    have := gridRowPathAux_len m n i (k + 1) hlt; omega
  · simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil]; omega
termination_by n - 1 - k

private lemma gridRowPathAux_gv (m n : ℕ) (i : Fin m) (k : ℕ) (hk : k < n) (t : ℕ)
    (ht : t ≤ n - 1 - k) : (gridRowPathAux m n i k hk).getVert t = (i, ⟨k + t, by omega⟩) := by
  unfold gridRowPathAux; split_ifs with hlt
  · cases t with
    | zero => simp
    | succ t' =>
      simp only [SimpleGraph.Walk.getVert_cons_succ]
      rw [gridRowPathAux_gv m n i (k + 1) hlt t' (by omega)]
      exact Prod.ext rfl (Fin.ext (show k + 1 + t' = k + (t' + 1) by omega))
  · have ht0 : t = 0 := by omega
    subst ht0
    simp only [SimpleGraph.Walk.getVert_zero]
    exact Prod.ext rfl (Fin.ext (Nat.add_zero k).symm)
termination_by n - 1 - k

private lemma gridRowPathAux_no_wrap (m n : ℕ) (hn : 3 ≤ n) (i : Fin m) (k : ℕ) (hk : k < n) :
    s((i, ⟨n - 1, by omega⟩), (i, ⟨0, by omega⟩)) ∉ (gridRowPathAux m n i k hk).edges := by
  unfold gridRowPathAux; split_ifs with hlt
  · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨?_, gridRowPathAux_no_wrap m n hn i (k + 1) hlt⟩
    rw [Sym2.eq_iff]; rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
    · have := congrArg (fun x : Fin m × Fin n ↦ x.2.1) h2; dsimp at this; omega
    · have e1 := congrArg (fun x : Fin m × Fin n ↦ x.2.1) h1
      have e2 := congrArg (fun x : Fin m × Fin n ↦ x.2.1) h2; dsimp at e1 e2; omega
  · simp only [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_nil, List.not_mem_nil,
      not_false_eq_true]
termination_by n - 1 - k

private def gridColPathAux (m n : ℕ) (j : Fin n) :
    ∀ (k : ℕ) (hk : k < m), (cylindricalGrid m n).Walk (⟨k, hk⟩, j) (⟨m - 1, by omega⟩, j) :=
  fun k hk ↦ if hlt : k + 1 < m then
      SimpleGraph.Walk.cons (by
        rw [← annulusGrid_eq_cylindricalGrid, annulusGrid_adj]
        exact Or.inl (IsDownStep.adj (by simp [isDownStep_iff])))
        (gridColPathAux m n j (k + 1) hlt)
    else SimpleGraph.Walk.nil.copy rfl (Prod.ext (Fin.ext (show k = m - 1 by omega)) rfl)
termination_by k => m - 1 - k

private lemma gridColPathAux_len (m n : ℕ) (j : Fin n) (k : ℕ) (hk : k < m) :
    (gridColPathAux m n j k hk).length = m - 1 - k := by
  unfold gridColPathAux; split_ifs with hlt
  · simp only [SimpleGraph.Walk.length_cons]
    have := gridColPathAux_len m n j (k + 1) hlt; omega
  · simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil]; omega
termination_by m - 1 - k

private lemma gridColPathAux_gv (m n : ℕ) (j : Fin n) (k : ℕ) (hk : k < m) (t : ℕ)
    (ht : t ≤ m - 1 - k) : (gridColPathAux m n j k hk).getVert t = (⟨k + t, by omega⟩, j) := by
  unfold gridColPathAux; split_ifs with hlt
  · cases t with
    | zero => simp
    | succ t' =>
      simp only [SimpleGraph.Walk.getVert_cons_succ]
      rw [gridColPathAux_gv m n j (k + 1) hlt t' (by omega)]
      exact Prod.ext (Fin.ext (show k + 1 + t' = k + (t' + 1) by omega)) rfl
  · have ht0 : t = 0 := by omega
    subst ht0
    simp only [SimpleGraph.Walk.getVert_zero]
    exact Prod.ext (Fin.ext (Nat.add_zero k).symm) rfl
termination_by m - 1 - k

private def cylMeshRowCyc (m n : ℕ) (hn : 3 ≤ n) (hn0 : 0 < n) (i : Fin m) :
    (cylindricalGrid m n).Walk (i, ⟨0, hn0⟩) (i, ⟨0, hn0⟩) :=
  let wrapAdj : (cylindricalGrid m n).Adj (i, ⟨n - 1, by omega⟩) (i, ⟨0, hn0⟩) := by
    rw [← annulusGrid_eq_cylindricalGrid, annulusGrid_adj]
    exact Or.inr ⟨hn, rfl, Or.inr ⟨rfl, rfl⟩⟩
  (gridRowPathAux m n i 0 hn0).append (.cons wrapAdj .nil)

private lemma cylMeshRowCyc_len (m n : ℕ) (hn : 3 ≤ n) (hn0 : 0 < n) (i : Fin m) :
    (cylMeshRowCyc m n hn hn0 i).length = n := by
  simp only [cylMeshRowCyc, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_nil, gridRowPathAux_len]
  omega

private lemma cylMeshRowCyc_gv (m n : ℕ) (hn : 3 ≤ n) (hn0 : 0 < n) (i : Fin m)
    (k : ℕ) (hk : k < n) : (cylMeshRowCyc m n hn hn0 i).getVert k = (i, ⟨k, hk⟩) := by
  dsimp [cylMeshRowCyc]
  rw [SimpleGraph.Walk.getVert_append, gridRowPathAux_len]
  simp only [Nat.sub_zero]
  split_ifs with hlt
  · simpa using gridRowPathAux_gv m n i 0 hn0 k (by omega)
  · rw [show k - (n - 1) = 0 by omega]
    exact Prod.ext rfl (Fin.ext (show n - 1 = k by omega))

private lemma cylMeshRowCyc_mem (m n : ℕ) (hn : 3 ≤ n) (hn0 : 0 < n) (i : Fin m)
    (v : Fin m × Fin n) : v ∈ (cylMeshRowCyc m n hn hn0 i).support ↔ v.1 = i := by
  constructor
  · intro hv
    obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
    rw [cylMeshRowCyc_len m n hn hn0 i] at hk
    by_cases hlt : k < n
    · rw [cylMeshRowCyc_gv m n hn hn0 i k hlt]
    · cases (show k = n by omega)
      have hgv := SimpleGraph.Walk.getVert_length (cylMeshRowCyc m n hn hn0 i)
      rw [cylMeshRowCyc_len m n hn hn0 i] at hgv
      rw [hgv]
  · intro hv
    rw [SimpleGraph.Walk.mem_support_iff_exists_getVert]
    exact ⟨v.2.1,
      by rw [cylMeshRowCyc_gv m n hn hn0 i v.2.1 v.2.isLt]; exact Prod.ext hv.symm rfl,
      by rw [cylMeshRowCyc_len m n hn hn0 i]; omega⟩

private lemma cylMeshColRail_len (m n : ℕ) (hm0 : 0 < m) (j : Fin n) :
    (gridColPathAux m n j 0 hm0).length = m - 1 := by
  simp [gridColPathAux_len]

private lemma cylMeshColRail_mem (m n : ℕ) (hm0 : 0 < m) (j : Fin n) (v : Fin m × Fin n) :
    v ∈ (gridColPathAux m n j 0 hm0).support ↔ v.2 = j := by
  constructor
  · intro hv
    obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
    rw [cylMeshColRail_len m n hm0 j] at hk
    rw [gridColPathAux_gv m n j 0 hm0 k (by omega)]
  · intro hv
    rw [SimpleGraph.Walk.mem_support_iff_exists_getVert]
    exact ⟨v.1.1, by
      rw [gridColPathAux_gv m n j 0 hm0 v.1.1 (by omega)]
      exact Prod.ext (Fin.ext (Nat.zero_add _)) hv.symm,
      by rw [cylMeshColRail_len m n hm0 j]; omega⟩

/-- Positive witness: `cylindricalGrid m n` (equivalently `annulusGrid m n`) carries a canonical
$(n \times m)$-cylindrical mesh whenever `1 ≤ m` and `3 ≤ n`. -/
def cylindricalGridCylindricalMesh (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n) :
    (cylindricalGrid m n).CylindricalMesh n m where
  cycleStart i := (i, ⟨0, by omega⟩)
  cycles i := cylMeshRowCyc m n hn (by omega) i
  cycles_isCycle i := by
    have hn0 : 0 < n := by omega
    have hpath : (gridRowPathAux m n i 0 hn0).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_getElem]
      intro a b hab
      have hgv (t : Fin (gridRowPathAux m n i 0 hn0).support.length) :
          (gridRowPathAux m n i 0 hn0).support[t.1] = (i, ⟨t.1, by
            have h1 := t.isLt
            have h2 := (gridRowPathAux m n i 0 hn0).length_support
            have h3 := gridRowPathAux_len m n i 0 hn0
            omega⟩) := by
        have h1 := t.isLt
        have h2 := (gridRowPathAux m n i 0 hn0).length_support
        have h3 := gridRowPathAux_len m n i 0 hn0
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega),
          gridRowPathAux_gv _ _ _ _ _ _ (by omega)]
        exact Prod.ext rfl (Fin.ext (Nat.zero_add _))
      dsimp only at hab; rw [hgv a, hgv b] at hab
      exact Fin.ext (congrArg (fun x : Fin m × Fin n ↦ x.2.1) hab)
    have hwrap : (cylindricalGrid m n).Adj (i, ⟨n - 1, by omega⟩) (i, ⟨0, hn0⟩) := by
      rw [← annulusGrid_eq_cylindricalGrid, annulusGrid_adj]
      exact Or.inr ⟨hn, rfl, Or.inr ⟨rfl, rfl⟩⟩
    have hrev : (cylMeshRowCyc m n hn hn0 i).reverse =
        .cons hwrap.symm (gridRowPathAux m n i 0 hn0).reverse := by
      simp [cylMeshRowCyc, SimpleGraph.Walk.reverse_append]
    rw [← SimpleGraph.Walk.isCycle_reverse, hrev, SimpleGraph.Walk.cons_isCycle_iff,
      SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
    exact ⟨hpath.reverse, gridRowPathAux_no_wrap m n hn i 0 hn0⟩
  cycles_disjoint i₁ i₂ hne := Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
    hne (((cylMeshRowCyc_mem m n hn (by omega) i₁ v).mp hv₁).symm.trans
      ((cylMeshRowCyc_mem m n hn (by omega) i₂ v).mp hv₂))
  railStart j := (⟨0, by omega⟩, j)
  railEnd j := (⟨m - 1, by omega⟩, j)
  rails j := gridColPathAux m n j 0 (by omega)
  rails_isPath j := by
    have hm0 : 0 < m := by omega
    rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_getElem]
    intro a b hab
    have hgv (t : Fin (gridColPathAux m n j 0 hm0).support.length) :
        (gridColPathAux m n j 0 hm0).support[t.1] = (⟨t.1, by
          have h1 := t.isLt
          have h2 := (gridColPathAux m n j 0 hm0).length_support
          have h3 := cylMeshColRail_len m n hm0 j
          omega⟩, j) := by
      have h1 := t.isLt
      have h2 := (gridColPathAux m n j 0 hm0).length_support
      have h3 := cylMeshColRail_len m n hm0 j
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega),
        gridColPathAux_gv m n j 0 hm0 t.1 (by omega)]
      exact Prod.ext (Fin.ext (Nat.zero_add _)) rfl
    dsimp only at hab; rw [hgv a, hgv b] at hab
    exact Fin.ext (congrArg (fun x : Fin m × Fin n ↦ x.1.1) hab)
  rails_disjoint j₁ j₂ hne := Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
    hne (((cylMeshColRail_mem m n (by omega) j₁ v).mp hv₁).symm.trans
      ((cylMeshColRail_mem m n (by omega) j₂ v).mp hv₂))
  cycleStart_mem i _ := (cylMeshColRail_mem m n (by omega) ⟨0, by omega⟩ (i, ⟨0, by omega⟩)).mpr rfl
  railStart_mem j _ := (cylMeshRowCyc_mem m n hn (by omega) ⟨0, by omega⟩
    (⟨0, by omega⟩, j)).mpr rfl
  railEnd_mem j _ := (cylMeshRowCyc_mem m n hn (by omega) ⟨m - 1, by omega⟩
    (⟨m - 1, by omega⟩, j)).mpr rfl
  inter_isPath i j := ⟨(i, j), (i, j), .nil, .nil, fun v ↦ by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton,
      cylMeshRowCyc_mem m n hn (by omega), cylMeshColRail_mem m n (by omega)]
    exact ⟨fun h ↦ by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2⟩,
    fun _ h ↦ by simp at h⟩
  inter_subsingleton i j _ v hv w hw := Prod.ext
    (((cylMeshRowCyc_mem m n hn (by omega) i v).mp hv.1).trans
      ((cylMeshRowCyc_mem m n hn (by omega) i w).mp hw.1).symm)
    (((cylMeshColRail_mem m n (by omega) j v).mp hv.2).trans
      ((cylMeshColRail_mem m n (by omega) j w).mp hw.2).symm)
  cycle_order i := Or.inl fun j₁ j₂ hlt k₁ k₂ hk₁ hk₂ hm₁ hm₂ ↦ by
    rw [cylMeshRowCyc_len m n hn (by omega) i] at hk₁ hk₂
    rw [cylMeshRowCyc_gv m n hn (by omega) i k₁ hk₁,
      cylMeshColRail_mem m n (by omega)] at hm₁
    rw [cylMeshRowCyc_gv m n hn (by omega) i k₂ hk₂,
      cylMeshColRail_mem m n (by omega)] at hm₂
    have h1 : k₁ = j₁.1 := congrArg Fin.val hm₁
    have h2 : k₂ = j₂.1 := congrArg Fin.val hm₂
    omega
  rail_order j i₁ i₂ hlt k₁ k₂ hk₁ hk₂ hm₁ hm₂ := by
    rw [cylMeshColRail_len m n (by omega) j] at hk₁ hk₂
    have hgv₁ : (gridColPathAux m n j 0 (by omega)).getVert k₁ = (⟨k₁, by omega⟩, j) := by
      simpa using gridColPathAux_gv m n j 0 (by omega) k₁ (by omega)
    have hgv₂ : (gridColPathAux m n j 0 (by omega)).getVert k₂ = (⟨k₂, by omega⟩, j) := by
      simpa using gridColPathAux_gv m n j 0 (by omega) k₂ (by omega)
    rw [hgv₁, cylMeshRowCyc_mem m n hn (by omega)] at hm₁
    rw [hgv₂, cylMeshRowCyc_mem m n hn (by omega)] at hm₂
    have h1 : k₁ = i₁.1 := congrArg Fin.val hm₁
    have h2 : k₂ = i₂.1 := congrArg Fin.val hm₂
    omega

/-- The concentric cycle vertex sets of `cylindricalGridCylindricalMesh m n hm hn` are the grid
rows. -/
@[simp, grind =] lemma cylindricalGridCylindricalMesh_cycleSet (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n)
    (i : Fin m) :
    (cylindricalGridCylindricalMesh m n hm hn).cycleSet i = {v : Fin m × Fin n | v.1 = i} := by
  ext v
  simpa [SimpleGraph.CylindricalMesh.cycleSet_def, cylindricalGridCylindricalMesh] using
    cylMeshRowCyc_mem m n hn (by omega) i v

/-- The radial rail vertex sets of `cylindricalGridCylindricalMesh m n hm hn` are the grid
columns. -/
@[simp, grind =] lemma cylindricalGridCylindricalMesh_railSet (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n)
    (j : Fin n) :
    (cylindricalGridCylindricalMesh m n hm hn).railSet j = {v : Fin m × Fin n | v.2 = j} := by
  ext v
  simpa [SimpleGraph.CylindricalMesh.railSet_def, cylindricalGridCylindricalMesh] using
    cylMeshColRail_mem m n (by omega) j v

/-- The vertex set of `cylindricalGridCylindricalMesh m n hm hn` is the whole cylindrical grid. -/
@[simp] lemma cylindricalGridCylindricalMesh_vertexSet (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n) :
    (cylindricalGridCylindricalMesh m n hm hn).vertexSet = Set.univ := by
  ext ⟨i, j⟩
  simp only [SimpleGraph.CylindricalMesh.mem_vertexSet_iff,
    cylindricalGridCylindricalMesh_cycleSet, cylindricalGridCylindricalMesh_railSet, Set.mem_univ,
    iff_true]
  exact Or.inl ⟨i, rfl⟩

end Combinatorics.Grid
