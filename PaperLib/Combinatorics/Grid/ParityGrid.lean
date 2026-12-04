module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.GraphMinor.OddMinor
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cylindrical Grids, Parity Handles, Parity Vortices, and Universal Parity Grids

This module formalizes cylindrical grid graphs `Combinatorics.Grid.cylindricalGrid` on
$\mathrm{Fin}\,k \times \mathrm{Fin}\,\ell$, their concentric cycles and radial paths, parity
handles `Combinatorics.Grid.parityHandle`, parity vortices `Combinatorics.Grid.parityVortex`,
and universal parity grids `Combinatorics.Grid.universalParityGrid`, together with their
bipartiteness, non-bipartiteness, and spanning-subgraph odd-minor properties. Odd-minor embeddings
of `parityHandle k` and `parityVortex k` into `universalParityGrid (3 * k)` are established in
`PaperLib.Combinatorics.Grid.ParityGridMinor`.

## Main declarations

* `Combinatorics.Grid.cylindricalGrid`, `cylindricalGrid_def`, `cylindricalGrid_adj`,
  `cylindricalGrid_adj_iff`, `isBipartite_cylindricalGrid`,
  `not_isBipartite_cylindricalGrid_of_odd`, `not_isBipartite_cylindricalGrid_odd`,
  `isBipartite_cylindricalGrid_two_four`: cylindrical grids `pathGraph k □ cycleGraph ℓ`,
  bipartiteness for even `ℓ`, and odd-cycle witnesses.
* `Combinatorics.Grid.cylindricalConcentricCycle`, `cylindricalRadialPath` (with `_def`,
  `mem_*_iff`, disjointness, isomorphism, and connectedness API): concentric cycle layers and
  radial paths.
* `Combinatorics.Grid.parityHandle` (with `_def`, `_adj`, `_adj_chord`,
  `cylindricalGrid_le_parityHandle`, `isOddMinor_cylindricalGrid_parityHandle`,
  `not_isBipartite_parityHandle`, `not_isBipartite_parityHandle_one`) and
  `Combinatorics.Grid.parityVortex` (with corresponding API): cylindrical grids with $k$ nested
  or disjoint parity-breaking outer chords.
* `Combinatorics.Grid.universalParityGrid` (with `_def`, `_adj`, `_adj_inl_inl`, `_adj_inl_inr`,
  `_adj_inr_inl`, `_adj_inr_inr`, `universalParityGrid_not_adj_bridge_edge`,
  `not_isBipartite_universalParityGrid`, `not_isBipartite_universalParityGrid_one`):
  $(2k) \times (2k + 1)$ rectangular grids with even-row middle edges subdivided by bridge
  vertices `Sum.inr i`.
-/

public section

namespace Combinatorics.Grid

/-! ### 1. Cylindrical Grids, Concentric Cycles, and Radial Paths -/

section CylindricalGrid

/-- The cylindrical grid graph realized as the box product
`(SimpleGraph.pathGraph k).boxProd (SimpleGraph.cycleGraph ℓ)` on `Fin k × Fin ℓ`. -/
@[expose] def cylindricalGrid (k ℓ : ℕ) : SimpleGraph (Fin k × Fin ℓ) :=
  (SimpleGraph.pathGraph k).boxProd (SimpleGraph.cycleGraph ℓ)

/-- Definitional unfolding of `Combinatorics.Grid.cylindricalGrid`. -/
lemma cylindricalGrid_def (k ℓ : ℕ) :
    cylindricalGrid k ℓ = (SimpleGraph.pathGraph k).boxProd (SimpleGraph.cycleGraph ℓ) := rfl

/-- Adjacency in `Combinatorics.Grid.cylindricalGrid` expands into radial path steps and
concentric cycle steps. -/
@[simp, grind =]
lemma cylindricalGrid_adj {k ℓ : ℕ} {u v : Fin k × Fin ℓ} :
    (cylindricalGrid k ℓ).Adj u v ↔
      ((SimpleGraph.pathGraph k).Adj u.1 v.1 ∧ u.2 = v.2) ∨
        ((SimpleGraph.cycleGraph ℓ).Adj u.2 v.2 ∧ u.1 = v.1) :=
  Iff.rfl

/-- Explicit coordinate characterization of adjacency in `Combinatorics.Grid.cylindricalGrid`. -/
lemma cylindricalGrid_adj_iff {k ℓ : ℕ} {u v : Fin k × Fin ℓ} :
    (cylindricalGrid k ℓ).Adj u v ↔
      (((u.1 : ℕ) + 1 = v.1 ∨ (v.1 : ℕ) + 1 = u.1) ∧ u.2 = v.2) ∨
        (((u.2 - v.2 : Fin ℓ).val = 1 ∨ (v.2 - u.2 : Fin ℓ).val = 1) ∧ u.1 = v.1) := by
  rw [cylindricalGrid_adj, SimpleGraph.pathGraph_adj, SimpleGraph.cycleGraph_adj']

/-- A cylindrical grid `Combinatorics.Grid.cylindricalGrid` $k$ $\ell$ with even cycle length
$\ell$ is bipartite. -/
theorem isBipartite_cylindricalGrid {k ℓ : ℕ} (hℓ : Even ℓ) :
    (cylindricalGrid k ℓ).IsBipartite := by
  let col : Fin k × Fin ℓ → Fin 2 := fun u ↦ ⟨((u.1 : ℕ) + (u.2 : ℕ)) % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨SimpleGraph.Coloring.mk col fun {u v} hadj ↦ ?_⟩
  rw [cylindricalGrid_adj] at hadj
  rcases hadj with ⟨hp, h2⟩ | ⟨hc, h1⟩
  · rw [SimpleGraph.pathGraph_adj] at hp
    have hu2 : (u.2 : ℕ) = v.2 := congrArg Fin.val h2
    intro heq
    have hval : ((u.1 : ℕ) + u.2) % 2 = ((v.1 : ℕ) + v.2) % 2 := congrArg Fin.val heq
    rcases hp with h | h <;> omega
  · rcases ℓ with _ | _ | ℓ'
    · exact u.2.elim0
    · exact absurd hc SimpleGraph.cycleGraph_one_adj
    · have : NeZero (ℓ' + 2) := ⟨by omega⟩
      have hdvd : 2 ∣ ℓ' + 2 := even_iff_two_dvd.mp hℓ
      have hu1 : (u.1 : ℕ) = v.1 := congrArg Fin.val h1
      have h1val : (1 : Fin (ℓ' + 2)).val = 1 := by
        change 1 % (ℓ' + 2) = 1
        exact Nat.mod_eq_of_lt (by omega)
      have hsucc : ∀ x : Fin (ℓ' + 2), ((x + 1 : Fin (ℓ' + 2)).val) % 2 = (x.val + 1) % 2 :=
        fun x ↦ by rw [Fin.val_add, h1val, Nat.mod_mod_of_dvd _ hdvd]
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hc with h | h
      · have hmod : (v.2 : ℕ) % 2 = ((u.2 : ℕ) + 1) % 2 := by rw [h]; exact hsucc u.2
        intro heq
        have hval : ((u.1 : ℕ) + u.2) % 2 = ((v.1 : ℕ) + v.2) % 2 := congrArg Fin.val heq
        omega
      · have hmod : (u.2 : ℕ) % 2 = ((v.2 : ℕ) + 1) % 2 := by rw [h]; exact hsucc v.2
        intro heq
        have hval : ((u.1 : ℕ) + u.2) % 2 = ((v.1 : ℕ) + v.2) % 2 := congrArg Fin.val heq
        omega

/-- A nonempty cylindrical grid `Combinatorics.Grid.cylindricalGrid` $k$ $\ell$ of odd cycle
length $\ell \ge 3$ is not bipartite. -/
theorem not_isBipartite_cylindricalGrid_of_odd {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ3 : 3 ≤ ℓ)
    (hℓ : Odd ℓ) : ¬ (cylindricalGrid k ℓ).IsBipartite := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 3 := ⟨ℓ - 3, by omega⟩
  intro hbip
  let emb : SimpleGraph.cycleGraph (n + 3) ↪g cylindricalGrid k (n + 3) :=
    (SimpleGraph.pathGraph k).boxProdRight (SimpleGraph.cycleGraph (n + 3)) ⟨0, hk⟩
  let c : (SimpleGraph.cycleGraph (n + 3)).Walk 0 0 := SimpleGraph.cycleGraph.cycle n
  let w : (cylindricalGrid k (n + 3)).Walk (emb 0) (emb 0) := c.map emb.toHom
  have heven : Even w.length := SimpleGraph.isBipartite_iff_forall_walk_even.mp hbip (emb 0) w
  have hlen : w.length = n + 3 := by simp [w, c]
  rw [hlen] at heven
  exact (Nat.not_even_iff_odd.mpr hℓ) heven

/-- Concrete negative witness: `Combinatorics.Grid.cylindricalGrid` $1$ $3$ is not bipartite. -/
theorem not_isBipartite_cylindricalGrid_odd : ¬ (cylindricalGrid 1 3).IsBipartite :=
  not_isBipartite_cylindricalGrid_of_odd le_rfl le_rfl (by decide)

/-- Concrete positive witness: `Combinatorics.Grid.cylindricalGrid` $2$ $4$ is bipartite. -/
theorem isBipartite_cylindricalGrid_two_four : (cylindricalGrid 2 4).IsBipartite :=
  isBipartite_cylindricalGrid (by decide)

/-- The $i$-th concentric cycle vertex set `{x | x.1 = i}` in a cylindrical grid of dimensions
$k \times \ell$. -/
@[expose] def cylindricalConcentricCycle (k ℓ : ℕ) (i : Fin k) : Set (Fin k × Fin ℓ) :=
  {x | x.1 = i}

/-- Definitional unfolding of `Combinatorics.Grid.cylindricalConcentricCycle`. -/
lemma cylindricalConcentricCycle_def (k ℓ : ℕ) (i : Fin k) :
    cylindricalConcentricCycle k ℓ i = {x | x.1 = i} := rfl

/-- Membership characterization for `Combinatorics.Grid.cylindricalConcentricCycle`. -/
@[simp, grind =]
lemma mem_cylindricalConcentricCycle_iff {k ℓ : ℕ} {i : Fin k} {x : Fin k × Fin ℓ} :
    x ∈ cylindricalConcentricCycle k ℓ i ↔ x.1 = i := Iff.rfl

/-- Every concentric cycle layer of a cylindrical grid is nonempty when $\ell \ne 0$. -/
lemma cylindricalConcentricCycle_nonempty {k ℓ : ℕ} [NeZero ℓ] (i : Fin k) :
    (cylindricalConcentricCycle k ℓ i).Nonempty :=
  ⟨(i, 0), rfl⟩

/-- Distinct concentric cycle layers of a cylindrical grid are pairwise disjoint. -/
lemma pairwise_disjoint_cylindricalConcentricCycle (k ℓ : ℕ) :
    Pairwise (fun i₁ i₂ : Fin k ↦
      Disjoint (cylindricalConcentricCycle k ℓ i₁) (cylindricalConcentricCycle k ℓ i₂)) := by
  intro i₁ i₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- Canonical graph isomorphism between the subgraph induced on the $i$-th concentric cycle layer
and `SimpleGraph.cycleGraph ℓ`. -/
@[expose] def cylindricalConcentricCycleIso (k ℓ : ℕ) (i : Fin k) :
    (cylindricalGrid k ℓ).induce (cylindricalConcentricCycle k ℓ i) ≃g
      SimpleGraph.cycleGraph ℓ where
  toFun x := x.1.2
  invFun j := ⟨(i, j), rfl⟩
  left_inv x := Subtype.ext (Prod.ext x.2.symm rfl)
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    change (SimpleGraph.cycleGraph ℓ).Adj x.1.2 y.1.2 ↔ (cylindricalGrid k ℓ).Adj x.1 y.1
    rw [cylindricalGrid_adj]
    have hx : x.1.1 = i := x.2
    have hy : y.1.1 = i := y.2
    constructor
    · intro h; exact Or.inr ⟨h, hx.trans hy.symm⟩
    · rintro (⟨hp, _⟩ | ⟨hc, _⟩)
      · exact False.elim ((SimpleGraph.pathGraph k).ne_of_adj hp (hx.trans hy.symm))
      · exact hc

/-- Definitional unfolding of the forward map of
`Combinatorics.Grid.cylindricalConcentricCycleIso`. -/
lemma cylindricalConcentricCycleIso_def (k ℓ : ℕ) (i : Fin k) :
    (cylindricalConcentricCycleIso k ℓ i :
      cylindricalConcentricCycle k ℓ i → Fin ℓ) = fun x ↦ x.1.2 := rfl

/-- Evaluation of `Combinatorics.Grid.cylindricalConcentricCycleIso`. -/
@[simp, grind =]
lemma cylindricalConcentricCycleIso_apply {k ℓ : ℕ} (i : Fin k)
    (x : cylindricalConcentricCycle k ℓ i) :
    cylindricalConcentricCycleIso k ℓ i x = x.1.2 := rfl

/-- Inverse evaluation of `Combinatorics.Grid.cylindricalConcentricCycleIso`. -/
@[simp, grind =]
lemma cylindricalConcentricCycleIso_symm_apply {k ℓ : ℕ} (i : Fin k) (j : Fin ℓ) :
    (cylindricalConcentricCycleIso k ℓ i).symm j = ⟨(i, j), rfl⟩ := rfl

/-- Each concentric cycle layer induces a connected subgraph whenever $\ell \ne 0$. -/
theorem connected_induce_cylindricalConcentricCycle {k ℓ : ℕ} [NeZero ℓ] (i : Fin k) :
    ((cylindricalGrid k ℓ).induce (cylindricalConcentricCycle k ℓ i)).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 :=
    ⟨ℓ - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos ℓ)).symm⟩
  exact (cylindricalConcentricCycleIso k (m + 1) i).symm.connected_iff.mp
    SimpleGraph.connected_cycleGraph_add_one

/-- The $j$-th radial path vertex set `{x | x.2 = j}` in a cylindrical grid of dimensions
$k \times \ell$. -/
@[expose] def cylindricalRadialPath (k ℓ : ℕ) (j : Fin ℓ) : Set (Fin k × Fin ℓ) :=
  {x | x.2 = j}

/-- Definitional unfolding of `Combinatorics.Grid.cylindricalRadialPath`. -/
lemma cylindricalRadialPath_def (k ℓ : ℕ) (j : Fin ℓ) :
    cylindricalRadialPath k ℓ j = {x | x.2 = j} := rfl

/-- Membership characterization for `Combinatorics.Grid.cylindricalRadialPath`. -/
@[simp, grind =]
lemma mem_cylindricalRadialPath_iff {k ℓ : ℕ} {j : Fin ℓ} {x : Fin k × Fin ℓ} :
    x ∈ cylindricalRadialPath k ℓ j ↔ x.2 = j := Iff.rfl

/-- Every radial path of a cylindrical grid is nonempty when $k \ne 0$. -/
lemma cylindricalRadialPath_nonempty {k ℓ : ℕ} [NeZero k] (j : Fin ℓ) :
    (cylindricalRadialPath k ℓ j).Nonempty :=
  ⟨(0, j), rfl⟩

/-- Distinct radial paths of a cylindrical grid are pairwise disjoint. -/
lemma pairwise_disjoint_cylindricalRadialPath (k ℓ : ℕ) :
    Pairwise (fun j₁ j₂ : Fin ℓ ↦
      Disjoint (cylindricalRadialPath k ℓ j₁) (cylindricalRadialPath k ℓ j₂)) := by
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- Canonical graph isomorphism between the subgraph induced on the $j$-th radial path and
`SimpleGraph.pathGraph k`. -/
@[expose] def cylindricalRadialPathIso (k ℓ : ℕ) (j : Fin ℓ) :
    (cylindricalGrid k ℓ).induce (cylindricalRadialPath k ℓ j) ≃g SimpleGraph.pathGraph k where
  toFun x := x.1.1
  invFun i := ⟨(i, j), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.2.symm)
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    change (SimpleGraph.pathGraph k).Adj x.1.1 y.1.1 ↔ (cylindricalGrid k ℓ).Adj x.1 y.1
    rw [cylindricalGrid_adj]
    have hx : x.1.2 = j := x.2
    have hy : y.1.2 = j := y.2
    constructor
    · intro h; exact Or.inl ⟨h, hx.trans hy.symm⟩
    · rintro (⟨hp, _⟩ | ⟨hc, _⟩)
      · exact hp
      · exact False.elim ((SimpleGraph.cycleGraph ℓ).ne_of_adj hc (hx.trans hy.symm))

/-- Definitional unfolding of the forward map of `Combinatorics.Grid.cylindricalRadialPathIso`. -/
lemma cylindricalRadialPathIso_def (k ℓ : ℕ) (j : Fin ℓ) :
    (cylindricalRadialPathIso k ℓ j : cylindricalRadialPath k ℓ j → Fin k) = fun x ↦ x.1.1 := rfl

/-- Evaluation of `Combinatorics.Grid.cylindricalRadialPathIso`. -/
@[simp, grind =]
lemma cylindricalRadialPathIso_apply {k ℓ : ℕ} (j : Fin ℓ) (x : cylindricalRadialPath k ℓ j) :
    cylindricalRadialPathIso k ℓ j x = x.1.1 := rfl

/-- Inverse evaluation of `Combinatorics.Grid.cylindricalRadialPathIso`. -/
@[simp, grind =]
lemma cylindricalRadialPathIso_symm_apply {k ℓ : ℕ} (j : Fin ℓ) (i : Fin k) :
    (cylindricalRadialPathIso k ℓ j).symm i = ⟨(i, j), rfl⟩ := rfl

/-- Each radial path induces a connected subgraph whenever $k \ne 0$. -/
theorem connected_induce_cylindricalRadialPath {k ℓ : ℕ} [NeZero k] (j : Fin ℓ) :
    ((cylindricalGrid k ℓ).induce (cylindricalRadialPath k ℓ j)).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
    ⟨k - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos k)).symm⟩
  exact (cylindricalRadialPathIso (m + 1) ℓ j).symm.connected_iff.mp
    (SimpleGraph.connected_pathGraph_add_one m)

end CylindricalGrid

/-! ### 2. Parity Handles and Parity Vortices -/

section ParityHandleVortex

private lemma not_isBipartite_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : ¬ G.IsBipartite := by
  intro hbip
  have heven := SimpleGraph.isBipartite_iff_forall_walk_even.mp hbip a
    (.cons hab (.cons hbc (.cons hca .nil)))
  exact (by decide : ¬ Even 3) (by simpa using heven)

private lemma cyl_outer_step_adj {k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    {a b : ℕ} (ha : a < 4 * k) (hb : b < 4 * k) (hstep : (a + 1) % (4 * k) = b) :
    (cylindricalGrid k (4 * k)).Adj (r, ⟨a, ha⟩) (r, ⟨b, hb⟩) := by
  have : NeZero (4 * k) := ⟨by omega⟩
  have h1val : (1 : Fin (4 * k)).val = 1 := by
    change 1 % (4 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
  refine Or.inr ⟨?_, rfl⟩
  have h := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 4 * k) ⟨a, ha⟩
  have heq : (⟨a, ha⟩ + 1 : Fin (4 * k)) = ⟨b, hb⟩ := by
    ext; rw [Fin.val_add, h1val]; exact hstep
  rwa [heq] at h

/-- The parity handle of order $k$, obtained from `Combinatorics.Grid.cylindricalGrid` $k$
$(4k)$ by adding $k$ nested parity-breaking chords between `(⟨k - 1, _⟩, ⟨2 * i, _⟩)` and
`(⟨k - 1, _⟩, ⟨4 * k - 2 - 2 * i, _⟩)` on the outer cycle for $i \in \mathrm{Fin}\,k$. -/
@[expose] def parityHandle (k : ℕ) : SimpleGraph (Fin k × Fin (4 * k)) where
  Adj u v :=
    (cylindricalGrid k (4 * k)).Adj u v ∨
      (u.1.1 = k - 1 ∧ v.1.1 = k - 1 ∧
        ∃ i : Fin k,
          (u.2.1 = 2 * i.1 ∧ v.2.1 = 4 * k - 2 - 2 * i.1) ∨
            (u.2.1 = 4 * k - 2 - 2 * i.1 ∧ v.2.1 = 2 * i.1))
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) fun ⟨hu, hv, i, hch⟩ ↦
    Or.inr ⟨hv, hu, i, hch.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩⟩
  loopless := ⟨fun u h ↦ h.elim (fun h1 ↦ (cylindricalGrid k (4 * k)).loopless.irrefl u h1)
    fun ⟨_, _, i, hch⟩ ↦ by have hi := i.isLt; rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Definitional unfolding of `Combinatorics.Grid.parityHandle`. -/
lemma parityHandle_def (k : ℕ) :
    parityHandle k =
      { Adj := fun u v ↦
          (cylindricalGrid k (4 * k)).Adj u v ∨
            (u.1.1 = k - 1 ∧ v.1.1 = k - 1 ∧
              ∃ i : Fin k,
                (u.2.1 = 2 * i.1 ∧ v.2.1 = 4 * k - 2 - 2 * i.1) ∨
                  (u.2.1 = 4 * k - 2 - 2 * i.1 ∧ v.2.1 = 2 * i.1))
        symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) fun ⟨hu, hv, i, hch⟩ ↦
          Or.inr ⟨hv, hu, i, hch.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩⟩
        loopless := ⟨fun u h ↦ h.elim (fun h1 ↦ (cylindricalGrid k (4 * k)).loopless.irrefl u h1)
          fun ⟨_, _, i, hch⟩ ↦ by
            have hi := i.isLt; rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ } := rfl

/-- Adjacency characterization for `Combinatorics.Grid.parityHandle`. -/
@[simp, grind =]
lemma parityHandle_adj {k : ℕ} {u v : Fin k × Fin (4 * k)} :
    (parityHandle k).Adj u v ↔
      (cylindricalGrid k (4 * k)).Adj u v ∨
        (u.1.1 = k - 1 ∧ v.1.1 = k - 1 ∧
          ∃ i : Fin k,
            (u.2.1 = 2 * i.1 ∧ v.2.1 = 4 * k - 2 - 2 * i.1) ∨
              (u.2.1 = 4 * k - 2 - 2 * i.1 ∧ v.2.1 = 2 * i.1)) := Iff.rfl

/-- Each parity-breaking handle chord is an edge of `Combinatorics.Grid.parityHandle`. -/
lemma parityHandle_adj_chord {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (parityHandle k).Adj
      (⟨k - 1, by omega⟩, ⟨2 * i.1, by omega⟩)
      (⟨k - 1, by omega⟩, ⟨4 * k - 2 - 2 * i.1, by omega⟩) :=
  Or.inr ⟨rfl, rfl, i, Or.inl ⟨rfl, rfl⟩⟩

/-- `Combinatorics.Grid.cylindricalGrid` $k$ $(4k)$ is a spanning subgraph of
`Combinatorics.Grid.parityHandle` $k$. -/
theorem cylindricalGrid_le_parityHandle (k : ℕ) :
    cylindricalGrid k (4 * k) ≤ parityHandle k :=
  fun _ _ h ↦ Or.inl h

/-- `Combinatorics.Grid.cylindricalGrid` $k$ $(4k)$ is an odd minor of
`Combinatorics.Grid.parityHandle` $k$. -/
theorem isOddMinor_cylindricalGrid_parityHandle (k : ℕ) :
    SimpleGraph.IsOddMinor (cylindricalGrid k (4 * k)) (parityHandle k) :=
  SimpleGraph.IsOddMinor.of_le (cylindricalGrid_le_parityHandle k)

/-- For $1 \le k$, `Combinatorics.Grid.parityHandle` $k$ contains a triangle and hence is not
bipartite. -/
theorem not_isBipartite_parityHandle {k : ℕ} (hk : 1 ≤ k) :
    ¬ (parityHandle k).IsBipartite := by
  let r₀ : Fin k := ⟨k - 1, by omega⟩
  have ha := cyl_outer_step_adj hk r₀ (by omega : 4 * k - 1 < 4 * k) (by omega : 0 < 4 * k)
    (by rw [show 4 * k - 1 + 1 = 4 * k by omega, Nat.mod_self])
  have hb := cyl_outer_step_adj hk r₀ (by omega : 4 * k - 2 < 4 * k) (by omega : 4 * k - 1 < 4 * k)
    (by rw [show 4 * k - 2 + 1 = 4 * k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
  have hca : (parityHandle k).Adj (r₀, ⟨4 * k - 2, by omega⟩) (r₀, ⟨0, by omega⟩) :=
    Or.inr ⟨rfl, rfl, ⟨0, hk⟩, Or.inr ⟨by simp, by simp⟩⟩
  exact not_isBipartite_of_triangle
    (cylindricalGrid_le_parityHandle k ha).symm
    (cylindricalGrid_le_parityHandle k hb).symm hca

/-- Concrete negative witness: `Combinatorics.Grid.parityHandle` $1$ is not bipartite. -/
theorem not_isBipartite_parityHandle_one : ¬ (parityHandle 1).IsBipartite :=
  not_isBipartite_parityHandle le_rfl

/-- The parity vortex of order $k$, obtained from `Combinatorics.Grid.cylindricalGrid` $k$
$(4k)$ by adding $k$ disjoint parity-breaking chords between `(⟨k - 1, _⟩, ⟨4 * i, _⟩)` and
`(⟨k - 1, _⟩, ⟨4 * i + 2, _⟩)` on the outer cycle for $i \in \mathrm{Fin}\,k$. -/
@[expose] def parityVortex (k : ℕ) : SimpleGraph (Fin k × Fin (4 * k)) where
  Adj u v :=
    (cylindricalGrid k (4 * k)).Adj u v ∨
      (u.1.1 = k - 1 ∧ v.1.1 = k - 1 ∧
        ∃ i : Fin k,
          (u.2.1 = 4 * i.1 ∧ v.2.1 = 4 * i.1 + 2) ∨
            (u.2.1 = 4 * i.1 + 2 ∧ v.2.1 = 4 * i.1))
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) fun ⟨hu, hv, i, hch⟩ ↦
    Or.inr ⟨hv, hu, i, hch.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩⟩
  loopless := ⟨fun u h ↦ h.elim (fun h1 ↦ (cylindricalGrid k (4 * k)).loopless.irrefl u h1)
    fun ⟨_, _, i, hch⟩ ↦ by rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Definitional unfolding of `Combinatorics.Grid.parityVortex`. -/
lemma parityVortex_def (k : ℕ) :
    parityVortex k =
      { Adj := fun u v ↦
          (cylindricalGrid k (4 * k)).Adj u v ∨
            (u.1.1 = k - 1 ∧ v.1.1 = k - 1 ∧
              ∃ i : Fin k,
                (u.2.1 = 4 * i.1 ∧ v.2.1 = 4 * i.1 + 2) ∨
                  (u.2.1 = 4 * i.1 + 2 ∧ v.2.1 = 4 * i.1))
        symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) fun ⟨hu, hv, i, hch⟩ ↦
          Or.inr ⟨hv, hu, i, hch.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩⟩
        loopless := ⟨fun u h ↦ h.elim (fun h1 ↦ (cylindricalGrid k (4 * k)).loopless.irrefl u h1)
          fun ⟨_, _, i, hch⟩ ↦ by rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ } := rfl

/-- Adjacency characterization for `Combinatorics.Grid.parityVortex`. -/
@[simp, grind =]
lemma parityVortex_adj {k : ℕ} {u v : Fin k × Fin (4 * k)} :
    (parityVortex k).Adj u v ↔
      (cylindricalGrid k (4 * k)).Adj u v ∨
        (u.1.1 = k - 1 ∧ v.1.1 = k - 1 ∧
          ∃ i : Fin k,
            (u.2.1 = 4 * i.1 ∧ v.2.1 = 4 * i.1 + 2) ∨
              (u.2.1 = 4 * i.1 + 2 ∧ v.2.1 = 4 * i.1)) := Iff.rfl

/-- Each parity-breaking vortex chord is an edge of `Combinatorics.Grid.parityVortex`. -/
lemma parityVortex_adj_chord {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (parityVortex k).Adj
      (⟨k - 1, by omega⟩, ⟨4 * i.1, by omega⟩)
      (⟨k - 1, by omega⟩, ⟨4 * i.1 + 2, by omega⟩) :=
  Or.inr ⟨rfl, rfl, i, Or.inl ⟨rfl, rfl⟩⟩

/-- `Combinatorics.Grid.cylindricalGrid` $k$ $(4k)$ is a spanning subgraph of
`Combinatorics.Grid.parityVortex` $k$. -/
theorem cylindricalGrid_le_parityVortex (k : ℕ) :
    cylindricalGrid k (4 * k) ≤ parityVortex k :=
  fun _ _ h ↦ Or.inl h

/-- `Combinatorics.Grid.cylindricalGrid` $k$ $(4k)$ is an odd minor of
`Combinatorics.Grid.parityVortex` $k$. -/
theorem isOddMinor_cylindricalGrid_parityVortex (k : ℕ) :
    SimpleGraph.IsOddMinor (cylindricalGrid k (4 * k)) (parityVortex k) :=
  SimpleGraph.IsOddMinor.of_le (cylindricalGrid_le_parityVortex k)

/-- For $1 \le k$, `Combinatorics.Grid.parityVortex` $k$ contains a triangle and hence is not
bipartite. -/
theorem not_isBipartite_parityVortex {k : ℕ} (hk : 1 ≤ k) :
    ¬ (parityVortex k).IsBipartite := by
  let r₀ : Fin k := ⟨k - 1, by omega⟩
  exact not_isBipartite_of_triangle
    (cylindricalGrid_le_parityVortex k (cyl_outer_step_adj hk r₀ (by omega) (by omega)
      (Nat.mod_eq_of_lt (by omega))))
    (cylindricalGrid_le_parityVortex k (cyl_outer_step_adj hk r₀ (by omega) (by omega)
      (Nat.mod_eq_of_lt (by omega))))
    (parityVortex_adj_chord hk ⟨0, hk⟩).symm

/-- Concrete negative witness: `Combinatorics.Grid.parityVortex` $1$ is not bipartite. -/
theorem not_isBipartite_parityVortex_one : ¬ (parityVortex 1).IsBipartite :=
  not_isBipartite_parityVortex le_rfl

end ParityHandleVortex

/-! ### 3. Universal Parity Grids -/

section UniversalParityGrid

/-- The universal parity grid of order $k$, obtained from `Combinatorics.Grid.rectGridGraph`
$(2k)$ $(2k + 1)$ by deleting the $k$ even-row horizontal bridge edges
$\{(2i, k - 1), (2i, k)\}$ ($i \in \mathrm{Fin}\,k$) and joining each bridge vertex
`Sum.inr i` to both $(2i, k - 1)$ and $(2i, k)$. -/
@[expose] def universalParityGrid (k : ℕ) :
    SimpleGraph ((Fin (2 * k) × Fin (2 * k + 1)) ⊕ Fin k) where
  Adj
  | .inl u, .inl v =>
      (rectGridGraph (2 * k) (2 * k + 1)).Adj u v ∧
        ¬ (u.1.1 = v.1.1 ∧
          ∃ i : Fin k, u.1.1 = 2 * i.1 ∧
            ((u.2.1 = k - 1 ∧ v.2.1 = k) ∨ (u.2.1 = k ∧ v.2.1 = k - 1)))
  | .inl u, .inr i => u.1.1 = 2 * i.1 ∧ (u.2.1 = k - 1 ∨ u.2.1 = k)
  | .inr i, .inl v => v.1.1 = 2 * i.1 ∧ (v.2.1 = k - 1 ∨ v.2.1 = k)
  | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> try exact h
    exact ⟨h.1.symm, fun ⟨h1, i, hi, h2⟩ ↦ h.2 ⟨h1.symm, i, h1 ▸ hi,
      h2.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact (rectGridGraph (2 * k) (2 * k + 1)).loopless.irrefl _ h.1
    · exact h⟩

/-- Definitional unfolding of `Combinatorics.Grid.universalParityGrid`. -/
lemma universalParityGrid_def (k : ℕ) :
    universalParityGrid k =
      { Adj := fun x y ↦ match x, y with
          | .inl u, .inl v =>
              (rectGridGraph (2 * k) (2 * k + 1)).Adj u v ∧
                ¬ (u.1.1 = v.1.1 ∧
                  ∃ i : Fin k, u.1.1 = 2 * i.1 ∧
                    ((u.2.1 = k - 1 ∧ v.2.1 = k) ∨ (u.2.1 = k ∧ v.2.1 = k - 1)))
          | .inl u, .inr i => u.1.1 = 2 * i.1 ∧ (u.2.1 = k - 1 ∨ u.2.1 = k)
          | .inr i, .inl v => v.1.1 = 2 * i.1 ∧ (v.2.1 = k - 1 ∨ v.2.1 = k)
          | .inr _, .inr _ => False
        symm := ⟨fun x y h ↦ by
          cases x <;> cases y <;> try exact h
          exact ⟨h.1.symm, fun ⟨h1, i, hi, h2⟩ ↦ h.2 ⟨h1.symm, i, h1 ▸ hi,
            h2.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩⟩⟩
        loopless := ⟨fun x h ↦ by
          cases x
          · exact (rectGridGraph (2 * k) (2 * k + 1)).loopless.irrefl _ h.1
          · exact h⟩ } := rfl

/-- Adjacency characterization between two grid cells in
`Combinatorics.Grid.universalParityGrid`. -/
@[simp, grind =]
lemma universalParityGrid_adj_inl_inl {k : ℕ} {u v : Fin (2 * k) × Fin (2 * k + 1)} :
    (universalParityGrid k).Adj (.inl u) (.inl v) ↔
      (rectGridGraph (2 * k) (2 * k + 1)).Adj u v ∧
        ¬ (u.1.1 = v.1.1 ∧
          ∃ i : Fin k, u.1.1 = 2 * i.1 ∧
            ((u.2.1 = k - 1 ∧ v.2.1 = k) ∨ (u.2.1 = k ∧ v.2.1 = k - 1))) :=
  Iff.rfl

/-- Adjacency characterization between a grid cell and a bridge vertex in
`Combinatorics.Grid.universalParityGrid`. -/
@[simp, grind =]
lemma universalParityGrid_adj_inl_inr {k : ℕ} {u : Fin (2 * k) × Fin (2 * k + 1)} {i : Fin k} :
    (universalParityGrid k).Adj (.inl u) (.inr i) ↔
      u.1.1 = 2 * i.1 ∧ (u.2.1 = k - 1 ∨ u.2.1 = k) :=
  Iff.rfl

/-- Adjacency characterization between a bridge vertex and a grid cell in
`Combinatorics.Grid.universalParityGrid`. -/
@[simp, grind =]
lemma universalParityGrid_adj_inr_inl {k : ℕ} {i : Fin k} {v : Fin (2 * k) × Fin (2 * k + 1)} :
    (universalParityGrid k).Adj (.inr i) (.inl v) ↔
      v.1.1 = 2 * i.1 ∧ (v.2.1 = k - 1 ∨ v.2.1 = k) :=
  Iff.rfl

/-- No two bridge vertices are directly adjacent in `Combinatorics.Grid.universalParityGrid`. -/
@[simp]
lemma universalParityGrid_adj_inr_inr {k : ℕ} {i j : Fin k} :
    ¬ (universalParityGrid k).Adj (.inr i) (.inr j) :=
  id

/-- General pattern characterization of adjacency in `Combinatorics.Grid.universalParityGrid`. -/
lemma universalParityGrid_adj {k : ℕ}
    {x y : (Fin (2 * k) × Fin (2 * k + 1)) ⊕ Fin k} :
    (universalParityGrid k).Adj x y ↔ match x, y with
      | .inl u, .inl v =>
          (rectGridGraph (2 * k) (2 * k + 1)).Adj u v ∧
            ¬ (u.1.1 = v.1.1 ∧
              ∃ i : Fin k, u.1.1 = 2 * i.1 ∧
                ((u.2.1 = k - 1 ∧ v.2.1 = k) ∨ (u.2.1 = k ∧ v.2.1 = k - 1)))
      | .inl u, .inr i => u.1.1 = 2 * i.1 ∧ (u.2.1 = k - 1 ∨ u.2.1 = k)
      | .inr i, .inl v => v.1.1 = 2 * i.1 ∧ (v.2.1 = k - 1 ∨ v.2.1 = k)
      | .inr _, .inr _ => False := by
  cases x <;> cases y <;> rfl

/-- The deleted horizontal bridge edge at even row $2i$ between columns $k - 1$ and $k$ is absent
from `Combinatorics.Grid.universalParityGrid` $k$. -/
lemma universalParityGrid_not_adj_bridge_edge {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    ¬ (universalParityGrid k).Adj
      (.inl (⟨2 * i.1, by omega⟩, ⟨k - 1, by omega⟩))
      (.inl (⟨2 * i.1, by omega⟩, ⟨k, by omega⟩)) := by
  rw [universalParityGrid_adj_inl_inl]
  rintro ⟨_, hdel⟩
  exact hdel ⟨rfl, i, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- For $1 \le k$, `Combinatorics.Grid.universalParityGrid` $k$ contains a $5$-cycle and hence
is not bipartite. -/
theorem not_isBipartite_universalParityGrid {k : ℕ} (hk : 1 ≤ k) :
    ¬ (universalParityGrid k).IsBipartite := by
  let p₀ : (Fin (2 * k) × Fin (2 * k + 1)) ⊕ Fin k := .inl (⟨0, by omega⟩, ⟨k - 1, by omega⟩)
  let p₁ : (Fin (2 * k) × Fin (2 * k + 1)) ⊕ Fin k := .inr ⟨0, hk⟩
  let p₂ : (Fin (2 * k) × Fin (2 * k + 1)) ⊕ Fin k := .inl (⟨0, by omega⟩, ⟨k, by omega⟩)
  let p₃ : (Fin (2 * k) × Fin (2 * k + 1)) ⊕ Fin k := .inl (⟨1, by omega⟩, ⟨k, by omega⟩)
  let p₄ : (Fin (2 * k) × Fin (2 * k + 1)) ⊕ Fin k := .inl (⟨1, by omega⟩, ⟨k - 1, by omega⟩)
  have h01 : (universalParityGrid k).Adj p₀ p₁ := by simp [p₀, p₁]
  have h12 : (universalParityGrid k).Adj p₁ p₂ := by simp [p₁, p₂]
  have h23 : (universalParityGrid k).Adj p₂ p₃ := by
    rw [universalParityGrid_adj_inl_inl, rectGridGraph_adj_iff]
    exact ⟨Or.inr ⟨rfl, Or.inl (by simp)⟩, fun ⟨h1, _⟩ ↦ by simp at h1⟩
  have h34 : (universalParityGrid k).Adj p₃ p₄ := by
    rw [universalParityGrid_adj_inl_inl, rectGridGraph_adj_iff]
    exact ⟨Or.inl ⟨rfl, Or.inr (by simp; omega)⟩, fun ⟨_, i, hi, _⟩ ↦ by
      change 1 = 2 * i.1 at hi; omega⟩
  have h40 : (universalParityGrid k).Adj p₄ p₀ := by
    rw [universalParityGrid_adj_inl_inl, rectGridGraph_adj_iff]
    exact ⟨Or.inr ⟨rfl, Or.inr (by simp)⟩, fun ⟨h1, _⟩ ↦ by simp at h1⟩
  intro hbip
  have heven := SimpleGraph.isBipartite_iff_forall_walk_even.mp hbip p₀
    (.cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h40 .nil)))))
  exact (by decide : ¬ Even 5) (by simpa using heven)

/-- Concrete negative witness: `Combinatorics.Grid.universalParityGrid` $1$ is not bipartite. -/
theorem not_isBipartite_universalParityGrid_one : ¬ (universalParityGrid 1).IsBipartite :=
  not_isBipartite_universalParityGrid le_rfl

end UniversalParityGrid

end Combinatorics.Grid
