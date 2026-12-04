/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.Grid.UnitCube
public import PaperLib.SetTheory.Descriptive.AddSchreierGraph
public import PaperLib.SetTheory.Descriptive.BernoulliFreePart
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Action
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge

/-!
# Borel Perfect Matchings, Marker Sets, and Linings for Additive Schreier Graphs

Combinatorial and descriptive-set-theoretic foundations for perfect matchings, orbit-metric marker
sets, edge colorings, and linings on integer lattices and additive Schreier graphs.

## Main definitions

* `PaperLib.Combinatorics.Grid.gridCharge`: parity sign $\pm 1$ on $\mathbb{Z}^n$ reversing across
  nearest-neighbor edges of `SimpleGraph.intLatticeGraph n`.
* `PaperLib.Descriptive.IsMarkerSet`, `PaperLib.Descriptive.IsClopenMarkerSet`: $d$-separated,
  $d$-dense subsets of `Descriptive.addFreePart A (Fin n → ℤ)` with respect to
  `Descriptive.orbitDist`.
* `PaperLib.SimpleGraph.IsPerfectMatchingMap`, `PaperLib.SimpleGraph.HasBorelPerfectMatching`,
  `PaperLib.SimpleGraph.HasContinuousPerfectMatching`: involutive perfect matching maps and their
  Borel and continuous existence predicates.
* `PaperLib.AddAction.IsDirectedPerfectMatching`,
  `PaperLib.AddAction.HasBorelDirectedPerfectMatching`: generator-directed perfect matchings for
  $\mathbb{Z}^n$-actions.
* `PaperLib.SimpleGraph.Subgraph.IsLineSection`, `PaperLib.AddAction.IsCompleteLineSection`,
  `PaperLib.AddAction.IsSingleLineSection`, `PaperLib.AddAction.IsLining`,
  `PaperLib.AddAction.IsBorelLining`, `PaperLib.AddAction.IsClopenLining`,
  `PaperLib.AddAction.HasBorelLining`, `PaperLib.AddAction.HasClopenLining`: line sections,
  linings, and their Borel and clopen variants.

## Main results

* `PaperLib.Descriptive.isClopenMarkerSet_zero_univ`,
  `PaperLib.Descriptive.not_isMarkerSet_empty`: trivial and empty witnesses for marker sets.
* `PaperLib.SimpleGraph.IsPerfectMatchingMap.toSubgraph_isPerfectMatching`: bridge from involutive
  matching maps to `SimpleGraph.Subgraph.IsPerfectMatching`.
* `PaperLib.SimpleGraph.edgeColorable_iff_exists_isProperEdgeColoring`: equivalence between
  `SimpleGraph.EdgeColorable` and proper `Fin n`-valued edge labelings.
* `PaperLib.SimpleGraph.hasContinuousPerfectMatching_intLatticeGraph`,
  `PaperLib.SimpleGraph.hasBorelPerfectMatching_intLatticeGraph`,
  `PaperLib.SimpleGraph.not_hasBorelPerfectMatching_bot`: lattice and edgeless matching witnesses.
* `PaperLib.AddAction.hasBorelPerfectMatching_stdIntSchreierGraph_iff_directed`: equivalence
  between Borel and directed Borel perfect matchings on free $\mathbb{Z}^n$-actions.
* `PaperLib.AddAction.hasBorelPerfectMatching_schreierGraph_of_measurable_equivariant`,
  `PaperLib.AddAction.hasBorelPerfectMatching_stdIntSchreierGraph_of_addFreePart`,
  `PaperLib.AddAction.hasBorelPerfectMatching_stdIntSchreierGraph_of_le`: equivariant pullback,
  universality of $F(2^{\mathbb{Z}^n})$, and dimensional monotonicity for Borel perfect matchings.
* `PaperLib.AddAction.hasBorelLining_schreierGraph_of_measurable_equivariant`,
  `PaperLib.AddAction.hasBorelLining_stdIntSchreierGraph_of_addFreePart`: equivariant pullback and
  universality of $F(2^{\mathbb{Z}^n})$ for Borel linings.
* `PaperLib.AddAction.isClopenLining_top_stdIntSchreierGraph_one`,
  `PaperLib.AddAction.hasClopenLining_stdIntSchreierGraph_one`,
  `PaperLib.AddAction.hasBorelLining_stdIntSchreierGraph_one`,
  `PaperLib.AddAction.not_hasBorelLining_stdIntSchreierGraph_zero`: dimension $1$ and $0$ lining
  witnesses.

## References

* T. Cieśla and M. Sabok, *Measurable Hall's theorem for actions of abelian groups*,
  J. Eur. Math. Soc. (2021), doi:10.4171/jems/1164.
* S. Gao and S. Jackson, *Countable abelian group actions and hyperfinite equivalence relations*,
  Invent. Math. (2015), doi:10.1007/s00222-015-0603-y.
* S. Gao, S. Jackson, E. Krohne, and B. Seward, *Continuous Combinatorics of Abelian Group
  Actions*, Mem. Amer. Math. Soc. (2025), doi:10.1090/memo/1573.
* O. Pikhurko, *Borel combinatorics of locally finite graphs*, Cambridge Univ. Press (2021),
  doi:10.1017/9781009036214.008.
* B. Seward and R. D. Tucker-Drob, *Borel structurability on the 2-shift of a countable group*,
  Ann. Pure Appl. Logic (2015), doi:10.1016/j.apal.2015.07.005.
-/

public section

open scoped Pointwise Topology

namespace PaperLib

/-! ### Grid charge on `ℤⁿ` -/

namespace Combinatorics.Grid

open _root_.Combinatorics.Grid

/-- The parity charge of a lattice point $x \in \mathbb{Z}^n$: $+1$ if $\sum_i x_i$ is even and
$-1$ otherwise. -/
def gridCharge {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  if Even (∑ i : Fin n, x i) then 1 else -1

lemma gridCharge_def {n : ℕ} (x : Fin n → ℤ) :
    gridCharge x = if Even (∑ i : Fin n, x i) then 1 else -1 := by rfl

@[simp, grind =] lemma gridCharge_eq_one_iff {n : ℕ} {x : Fin n → ℤ} :
    gridCharge x = 1 ↔ Even (∑ i : Fin n, x i) := by
  rw [gridCharge_def]; split_ifs with h <;> simp [h]

@[simp, grind =] lemma gridCharge_eq_neg_one_iff {n : ℕ} {x : Fin n → ℤ} :
    gridCharge x = -1 ↔ ¬ Even (∑ i : Fin n, x i) := by
  rw [gridCharge_def]; split_ifs with h <;> simp [h]

/-- The parity charge `gridCharge x` is never zero. -/
lemma gridCharge_ne_zero {n : ℕ} (x : Fin n → ℤ) : gridCharge x ≠ 0 := by
  rw [gridCharge_def]; split_ifs <;> norm_num

/-- The square of `gridCharge x` is `1`. -/
@[simp] lemma gridCharge_sq {n : ℕ} (x : Fin n → ℤ) : gridCharge x ^ 2 = 1 := by
  rw [gridCharge_def]; split_ifs <;> norm_num

private lemma sum_stdBasisVec {n : ℕ} (k : Fin n) : (∑ i : Fin n, stdBasisVec n k i) = 1 := by
  rw [Finset.sum_eq_single k (fun _ _ h ↦ stdBasisVec_ne h)
    (fun hk ↦ (hk (Finset.mem_univ k)).elim), stdBasisVec_self]

/-- Adding a standard basis vector negates `gridCharge`. -/
lemma gridCharge_add_stdBasisVec {n : ℕ} (x : Fin n → ℤ) (k : Fin n) :
    gridCharge (x + stdBasisVec n k) = -gridCharge x := by
  have hsum : (∑ i : Fin n, (x + stdBasisVec n k) i) = (∑ i : Fin n, x i) + 1 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_stdBasisVec]
  rw [gridCharge_def, gridCharge_def, hsum]
  by_cases hx : Even (∑ i : Fin n, x i)
  · have h1 : ¬ Even ((∑ i : Fin n, x i) + 1) := fun h ↦
      Int.not_even_one ((Int.even_add.mp h).mp hx)
    simp [hx, h1]
  · have h1 : Even ((∑ i : Fin n, x i) + 1) := (Int.not_even_iff_odd.mp hx).add_odd odd_one
    simp [hx, h1]

/-- Subtracting a standard basis vector negates `gridCharge`. -/
lemma gridCharge_sub_stdBasisVec {n : ℕ} (x : Fin n → ℤ) (k : Fin n) :
    gridCharge (x - stdBasisVec n k) = -gridCharge x := by
  have h := gridCharge_add_stdBasisVec (x - stdBasisVec n k) k
  rw [sub_add_cancel] at h; linarith

/-- Adjacent vertices in `_root_.SimpleGraph.intLatticeGraph n` have opposite parity charges. -/
lemma gridCharge_eq_neg_of_intLatticeGraph_adj {n : ℕ} {x y : Fin n → ℤ}
    (h : (_root_.SimpleGraph.intLatticeGraph n).Adj x y) : gridCharge y = -gridCharge x := by
  rw [← _root_.AddAction.stdIntSchreierGraph_intVec n,
    _root_.AddAction.stdIntSchreierGraph_adj_iff] at h
  obtain ⟨_, k, hk | hk⟩ := h
  · rw [← hk, vadd_eq_add, add_comm]; exact gridCharge_add_stdBasisVec x k
  · rw [← hk, vadd_eq_add, add_comm, ← sub_eq_add_neg]; exact gridCharge_sub_stdBasisVec x k

end Combinatorics.Grid

/-! ### Orbit-metric marker sets on the Bernoulli free part -/

namespace Descriptive

open _root_.Descriptive

/-- A subset $M \subseteq F(A^{\mathbb{Z}^n})$ is a **$d$-marker set** if distinct points of $M$
have orbit distance $> d$ and every point lies at orbit distance $\le d$ from $M$. -/
def IsMarkerSet {A : Type*} {n : ℕ} (d : ℕ) (M : Set (addFreePart A (Fin n → ℤ))) : Prop :=
  (∀ x ∈ M, ∀ y ∈ M, x ≠ y → (d : ℕ∞) < orbitDist x y) ∧
    (∀ x, ∃ y ∈ M, orbitDist x y ≤ (d : ℕ∞))

lemma isMarkerSet_def {A : Type*} {n : ℕ} (d : ℕ) (M : Set (addFreePart A (Fin n → ℤ))) :
    IsMarkerSet d M = ((∀ x ∈ M, ∀ y ∈ M, x ≠ y → (d : ℕ∞) < orbitDist x y) ∧
      (∀ x, ∃ y ∈ M, orbitDist x y ≤ (d : ℕ∞))) := by rfl

lemma isMarkerSet_iff {A : Type*} {n : ℕ} {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} :
    IsMarkerSet d M ↔ (∀ x ∈ M, ∀ y ∈ M, x ≠ y → (d : ℕ∞) < orbitDist x y) ∧
      (∀ x, ∃ y ∈ M, orbitDist x y ≤ (d : ℕ∞)) := by exact Iff.rfl

/-- Distinct points of a `d`-marker set lie at orbit distance strictly greater than `d`. -/
lemma IsMarkerSet.dist_gt {A : Type*} {n : ℕ} {d : ℕ} {M : Set (addFreePart A (Fin n → ℤ))}
    (hM : IsMarkerSet d M) {x y : addFreePart A (Fin n → ℤ)}
    (hx : x ∈ M) (hy : y ∈ M) (hne : x ≠ y) : (d : ℕ∞) < orbitDist x y := hM.1 x hx y hy hne

/-- Every point lies within orbit distance at most `d` of some point in a `d`-marker set. -/
lemma IsMarkerSet.exists_dist_le {A : Type*} {n : ℕ} {d : ℕ} {M : Set (addFreePart A (Fin n → ℤ))}
    (hM : IsMarkerSet d M) (x : addFreePart A (Fin n → ℤ)) :
    ∃ y ∈ M, orbitDist x y ≤ (d : ℕ∞) := hM.2 x

/-- A clopen $d$-marker set in $F(A^{\mathbb{Z}^n})$. -/
def IsClopenMarkerSet {A : Type*} [TopologicalSpace A] {n : ℕ} (d : ℕ)
    (M : Set (addFreePart A (Fin n → ℤ))) : Prop :=
  IsClopen M ∧ IsMarkerSet d M

lemma isClopenMarkerSet_def {A : Type*} [TopologicalSpace A] {n : ℕ} (d : ℕ)
    (M : Set (addFreePart A (Fin n → ℤ))) :
    IsClopenMarkerSet d M = (IsClopen M ∧ IsMarkerSet d M) := by rfl

@[grind =] lemma isClopenMarkerSet_iff {A : Type*} [TopologicalSpace A] {n : ℕ} {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} :
    IsClopenMarkerSet d M ↔ IsClopen M ∧ IsMarkerSet d M := by exact Iff.rfl

/-- A clopen marker set is clopen. -/
lemma IsClopenMarkerSet.isClopen {A : Type*} [TopologicalSpace A] {n : ℕ} {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} (hM : IsClopenMarkerSet d M) : IsClopen M := hM.1

/-- A clopen marker set is a marker set. -/
lemma IsClopenMarkerSet.isMarkerSet {A : Type*} [TopologicalSpace A] {n : ℕ} {d : ℕ}
    {M : Set (addFreePart A (Fin n → ℤ))} (hM : IsClopenMarkerSet d M) : IsMarkerSet d M := hM.2

/-- The whole space `Set.univ` is a clopen `0`-marker set in $F(A^{\mathbb{Z}^n})$. -/
theorem isClopenMarkerSet_zero_univ {A : Type*} [TopologicalSpace A] {n : ℕ} :
    IsClopenMarkerSet 0 (Set.univ : Set (addFreePart A (Fin n → ℤ))) :=
  ⟨isClopen_univ, fun _ _ _ _ hne ↦ pos_iff_ne_zero.mpr fun h0 ↦ hne (orbitDist_eq_zero_iff.mp h0),
    fun x ↦ ⟨x, Set.mem_univ x, by simp [orbitDist_self]⟩⟩

/-- The empty set is never a `d`-marker set when the free part is nonempty. -/
theorem not_isMarkerSet_empty {A : Type*} {n : ℕ} [Nonempty (addFreePart A (Fin n → ℤ))]
    (d : ℕ) : ¬ IsMarkerSet d (∅ : Set (addFreePart A (Fin n → ℤ))) := by
  intro hM
  obtain ⟨x⟩ := ‹Nonempty (addFreePart A (Fin n → ℤ))›
  obtain ⟨_, hy, _⟩ := hM.exists_dist_le x
  exact Set.notMem_empty _ hy

end Descriptive

/-! ### Perfect matching maps, Borel/continuous matchings, and edge colorings -/

namespace SimpleGraph

open _root_.SimpleGraph

section MatchingMaps

variable {X : Type*}

/-- A map `m : X → X` is a **perfect matching map** of `G` if every vertex `x` is adjacent to
`m x` and `m (m x) = x`. -/
def IsPerfectMatchingMap (G : SimpleGraph X) (m : X → X) : Prop :=
  ∀ x : X, G.Adj x (m x) ∧ m (m x) = x

lemma isPerfectMatchingMap_def (G : SimpleGraph X) (m : X → X) :
    IsPerfectMatchingMap G m = ∀ x : X, G.Adj x (m x) ∧ m (m x) = x := by rfl

lemma isPerfectMatchingMap_iff {G : SimpleGraph X} {m : X → X} :
    IsPerfectMatchingMap G m ↔ ∀ x : X, G.Adj x (m x) ∧ m (m x) = x := by exact Iff.rfl

/-- Every vertex is adjacent to its partner under a perfect matching map. -/
lemma IsPerfectMatchingMap.adj {G : SimpleGraph X} {m : X → X}
    (hm : IsPerfectMatchingMap G m) (x : X) : G.Adj x (m x) := (hm x).1

/-- A perfect matching map is involutive. -/
lemma IsPerfectMatchingMap.involutive {G : SimpleGraph X} {m : X → X}
    (hm : IsPerfectMatchingMap G m) : Function.Involutive m := fun x ↦ (hm x).2

/-- A perfect matching map is bijective. -/
lemma IsPerfectMatchingMap.bijective {G : SimpleGraph X} {m : X → X}
    (hm : IsPerfectMatchingMap G m) : Function.Bijective m := hm.involutive.bijective

/-- A perfect matching map has no fixed points. -/
lemma IsPerfectMatchingMap.ne_self {G : SimpleGraph X} {m : X → X}
    (hm : IsPerfectMatchingMap G m) (x : X) : m x ≠ x := (hm.adj x).ne.symm

/-- A perfect matching map of a subgraph `G ≤ H` is also a perfect matching map of `H`. -/
lemma IsPerfectMatchingMap.mono {G H : SimpleGraph X} (hGH : G ≤ H) {m : X → X}
    (hm : IsPerfectMatchingMap G m) : IsPerfectMatchingMap H m :=
  fun x ↦ ⟨hGH (hm.adj x), hm.involutive x⟩

/-- The spanning matching subgraph of `G` associated to a perfect matching map `m`. -/
def IsPerfectMatchingMap.toSubgraph {G : SimpleGraph X} {m : X → X}
    (hm : IsPerfectMatchingMap G m) : G.Subgraph where
  verts := Set.univ
  Adj u v := m u = v
  adj_sub := fun {u _} h ↦ h ▸ hm.adj u
  edge_vert := fun _ ↦ Set.mem_univ _
  symm := ⟨fun _ _ h ↦ h ▸ hm.involutive _⟩

lemma IsPerfectMatchingMap.toSubgraph_def {G : SimpleGraph X} {m : X → X}
    (hm : IsPerfectMatchingMap G m) :
    hm.toSubgraph =
      { verts := Set.univ, Adj := fun u v ↦ m u = v, adj_sub := fun {u _} h ↦ h ▸ hm.adj u,
        edge_vert := fun _ ↦ Set.mem_univ _, symm := ⟨fun _ _ h ↦ h ▸ hm.involutive _⟩ } := by rfl

@[simp, grind =] lemma IsPerfectMatchingMap.toSubgraph_verts {G : SimpleGraph X} {m : X → X}
    (hm : IsPerfectMatchingMap G m) : hm.toSubgraph.verts = Set.univ := by rfl

@[simp, grind =] lemma IsPerfectMatchingMap.toSubgraph_adj {G : SimpleGraph X} {m : X → X}
    (hm : IsPerfectMatchingMap G m) {u v : X} : hm.toSubgraph.Adj u v ↔ m u = v := by
  exact Iff.rfl

/-- The subgraph induced by a perfect matching map is a Mathlib perfect matching
`SimpleGraph.Subgraph.IsPerfectMatching`. -/
theorem IsPerfectMatchingMap.toSubgraph_isPerfectMatching {G : SimpleGraph X} {m : X → X}
    (hm : IsPerfectMatchingMap G m) : hm.toSubgraph.IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  exact fun v ↦ ⟨m v, hm.toSubgraph_adj.mpr rfl, fun _ hw ↦ (hm.toSubgraph_adj.mp hw).symm⟩

/-- A graph `G` on a measurable space has a **Borel perfect matching** if it admits a measurable
perfect matching map. -/
def HasBorelPerfectMatching [MeasurableSpace X] (G : SimpleGraph X) : Prop :=
  ∃ m : X → X, Measurable m ∧ IsPerfectMatchingMap G m

lemma hasBorelPerfectMatching_def [MeasurableSpace X] (G : SimpleGraph X) :
    HasBorelPerfectMatching G = ∃ m : X → X, Measurable m ∧ IsPerfectMatchingMap G m := by rfl

lemma hasBorelPerfectMatching_iff [MeasurableSpace X] {G : SimpleGraph X} :
    HasBorelPerfectMatching G ↔ ∃ m : X → X, Measurable m ∧ IsPerfectMatchingMap G m := by
  exact Iff.rfl

/-- Existence of a Borel perfect matching is monotone under adding edges. -/
lemma HasBorelPerfectMatching.mono [MeasurableSpace X] {G H : SimpleGraph X} (hGH : G ≤ H)
    (hG : HasBorelPerfectMatching G) : HasBorelPerfectMatching H :=
  let ⟨m, hmeas, hm⟩ := hG; ⟨m, hmeas, hm.mono hGH⟩

/-- A graph `G` on a topological space has a **continuous perfect matching** if it admits a
continuous perfect matching map. -/
def HasContinuousPerfectMatching [TopologicalSpace X] (G : SimpleGraph X) : Prop :=
  ∃ m : X → X, Continuous m ∧ IsPerfectMatchingMap G m

lemma hasContinuousPerfectMatching_def [TopologicalSpace X] (G : SimpleGraph X) :
    HasContinuousPerfectMatching G = ∃ m : X → X, Continuous m ∧ IsPerfectMatchingMap G m := by rfl

lemma hasContinuousPerfectMatching_iff [TopologicalSpace X] {G : SimpleGraph X} :
    HasContinuousPerfectMatching G ↔ ∃ m : X → X, Continuous m ∧ IsPerfectMatchingMap G m := by
  exact Iff.rfl

/-- Every continuous perfect matching on a Borel space is a Borel perfect matching. -/
theorem HasContinuousPerfectMatching.hasBorelPerfectMatching
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {G : SimpleGraph X}
    (h : HasContinuousPerfectMatching G) : HasBorelPerfectMatching G :=
  let ⟨m, hcont, hm⟩ := h; ⟨m, hcont.measurable, hm⟩

end MatchingMaps

section EdgeColoring

variable {X α : Type*}

/-- Contrapositive vertex-incidence characterization of `SimpleGraph.IsProperEdgeColoring`:
distinct neighbors of any vertex receive distinct edge colors. -/
theorem isProperEdgeColoring_iff_forall_adj_ne {G : SimpleGraph X} {k : G.EdgeLabeling α} :
    G.IsProperEdgeColoring k ↔
      ∀ x y z : X, (hxy : G.Adj x y) → (hxz : G.Adj x z) → y ≠ z →
        k ⟨s(x, y), hxy⟩ ≠ k ⟨s(x, z), hxz⟩ := by
  rw [isProperEdgeColoring_iff_forall_adj]
  exact ⟨fun hk x y z hxy hxz hyz hcol ↦ hyz (hk x y z hxy hxz hcol),
    fun hk x y z hxy hxz hcol ↦ by by_contra hyz; exact hk x y z hxy hxz hyz hcol⟩

/-- `G.EdgeColorable n` is equivalent to the existence of a proper `Fin n`-valued edge labeling
`G.EdgeLabeling (Fin n)`. -/
theorem edgeColorable_iff_exists_isProperEdgeColoring {G : SimpleGraph X} {n : ℕ} :
    G.EdgeColorable n ↔ ∃ k : G.EdgeLabeling (Fin n), G.IsProperEdgeColoring k :=
  colorable_lineGraph_iff_exists_isProperEdgeColoring

end EdgeColoring

section LatticeMatchingWitnesses

open _root_.Combinatorics.Grid

/-- For every $n \ge 1$, the integer lattice graph $\mathbb{Z}^n$ admits a continuous perfect
matching by pairing each vertex along coordinate $0$ according to the parity of $x_0$. -/
theorem hasContinuousPerfectMatching_intLatticeGraph {n : ℕ} (hn : 1 ≤ n) :
    HasContinuousPerfectMatching (intLatticeGraph n) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let m : (Fin n → ℤ) → (Fin n → ℤ) := fun x ↦
    if Even (x i₀) then x + stdBasisVec n i₀ else x - stdBasisVec n i₀
  refine ⟨m, continuous_of_discreteTopology, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [intLatticeGraph_adj_iff_exists_unique_coord]
    refine ⟨i₀, fun j hj ↦ ?_, ?_⟩
    · dsimp only [m]; split_ifs <;> simp [stdBasisVec_ne hj]
    · dsimp only [m]; split_ifs <;> simp [stdBasisVec_self]
  · dsimp only [m]
    by_cases hx : Even (x i₀)
    · have h1 : ¬ Even (x i₀ + 1) := fun h ↦ Int.not_even_one ((Int.even_add.mp h).mp hx)
      simp [hx, h1, stdBasisVec_self]
    · have h1 : Even (x i₀ - 1) := Int.even_sub.mpr (by simp [hx, Int.not_even_one])
      simp [hx, h1, stdBasisVec_self]

/-- For every $n \ge 1$, the integer lattice graph $\mathbb{Z}^n$ admits a Borel perfect
matching. -/
theorem hasBorelPerfectMatching_intLatticeGraph {n : ℕ} (hn : 1 ≤ n) :
    HasBorelPerfectMatching (intLatticeGraph n) :=
  (hasContinuousPerfectMatching_intLatticeGraph hn).hasBorelPerfectMatching

/-- An edgeless graph on a nonempty measurable space has no Borel perfect matching. -/
theorem not_hasBorelPerfectMatching_bot {X : Type*} [Nonempty X] [MeasurableSpace X] :
    ¬ HasBorelPerfectMatching (⊥ : SimpleGraph X) := by
  rintro ⟨m, _, hm⟩; obtain ⟨x⟩ := ‹Nonempty X›; exact hm.adj x

end LatticeMatchingWitnesses

end SimpleGraph

/-! ### Directed Borel perfect matchings and equivariant pullbacks -/

namespace AddAction

open _root_.AddAction
open _root_.Combinatorics.Grid

section DirectedMatching

/-- A pair `(B, f)` of a base set `B : Set X` and a direction map `f : X → Fin n` is a
**directed perfect matching** for a $\mathbb{Z}^n$-action on `X` if stepping from `x ∈ B` along
`e_{f x}` lands outside `B`, is injective on `B`, and covers `Bᶜ`. -/
def IsDirectedPerfectMatching (n : ℕ) (X : Type*) [AddAction (Fin n → ℤ) X]
    (B : Set X) (f : X → Fin n) : Prop :=
  (∀ x ∈ B, stdBasisVec n (f x) +ᵥ x ∉ B) ∧
    (∀ x ∈ B, ∀ y ∈ B, stdBasisVec n (f x) +ᵥ x = stdBasisVec n (f y) +ᵥ y → x = y) ∧
    (∀ z : X, z ∈ B ∨ ∃ x ∈ B, stdBasisVec n (f x) +ᵥ x = z)

lemma isDirectedPerfectMatching_def (n : ℕ) (X : Type*) [AddAction (Fin n → ℤ) X]
    (B : Set X) (f : X → Fin n) :
    IsDirectedPerfectMatching n X B f = ((∀ x ∈ B, stdBasisVec n (f x) +ᵥ x ∉ B) ∧
      (∀ x ∈ B, ∀ y ∈ B, stdBasisVec n (f x) +ᵥ x = stdBasisVec n (f y) +ᵥ y → x = y) ∧
      (∀ z : X, z ∈ B ∨ ∃ x ∈ B, stdBasisVec n (f x) +ᵥ x = z)) := by rfl

lemma isDirectedPerfectMatching_iff {n : ℕ} {X : Type*} [AddAction (Fin n → ℤ) X]
    {B : Set X} {f : X → Fin n} :
    IsDirectedPerfectMatching n X B f ↔ (∀ x ∈ B, stdBasisVec n (f x) +ᵥ x ∉ B) ∧
      (∀ x ∈ B, ∀ y ∈ B, stdBasisVec n (f x) +ᵥ x = stdBasisVec n (f y) +ᵥ y → x = y) ∧
      (∀ z : X, z ∈ B ∨ ∃ x ∈ B, stdBasisVec n (f x) +ᵥ x = z) := by exact Iff.rfl

/-- A measurable $\mathbb{Z}^n$-space has a **Borel directed perfect matching** if it admits a
measurable base set `B` and measurable direction map `f` forming a directed perfect matching. -/
def HasBorelDirectedPerfectMatching (n : ℕ) (X : Type*) [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] : Prop :=
  ∃ (B : Set X) (f : X → Fin n), MeasurableSet B ∧ Measurable f ∧ IsDirectedPerfectMatching n X B f

lemma hasBorelDirectedPerfectMatching_def (n : ℕ) (X : Type*) [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] :
    HasBorelDirectedPerfectMatching n X = ∃ (B : Set X) (f : X → Fin n),
      MeasurableSet B ∧ Measurable f ∧ IsDirectedPerfectMatching n X B f := by rfl

lemma hasBorelDirectedPerfectMatching_iff {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] :
    HasBorelDirectedPerfectMatching n X ↔ ∃ (B : Set X) (f : X → Fin n),
      MeasurableSet B ∧ Measurable f ∧ IsDirectedPerfectMatching n X B f := by exact Iff.rfl

private lemma measurable_of_finite_cover {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Finite ι] {P : ι → Set X} {g : ι → X → Y} {m : X → Y}
    (hP_meas : ∀ i, MeasurableSet (P i)) (hP_cov : ∀ x, ∃ i, x ∈ P i)
    (hg_meas : ∀ i, Measurable (g i)) (heq : ∀ i, ∀ x ∈ P i, m x = g i x) : Measurable m := by
  intro U hU
  have hpre : m ⁻¹' U = ⋃ i : ι, P i ∩ g i ⁻¹' U := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx ↦ let ⟨i, hi⟩ := hP_cov x; ⟨i, hi, heq i x hi ▸ hx⟩,
      fun ⟨i, hi, hgi⟩ ↦ by rwa [heq i x hi]⟩
  rw [hpre]; exact MeasurableSet.iUnion fun i ↦ (hP_meas i).inter (hg_meas i hU)

private lemma measurable_isEmptyElim {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [IsEmpty X] : Measurable (isEmptyElim : X → Y) :=
  fun _ _ ↦ by simp [Set.eq_empty_of_isEmpty]

private lemma stdBasisVec_ne_neg_stdBasisVec {n : ℕ} (k₁ k₂ : Fin n) :
    stdBasisVec n k₁ ≠ -stdBasisVec n k₂ := by
  intro h; have hk := congr_fun h k₁
  simp only [stdBasisVec_self, Pi.neg_apply] at hk
  by_cases h12 : k₁ = k₂
  · subst h12; simp [stdBasisVec_self] at hk
  · simp [stdBasisVec_ne h12] at hk

private lemma directed_of_hasBorelPerfectMatching_stdIntSchreierGraph
    {n : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    (hfree : IsFreeAction (Fin n → ℤ) X)
    (hmatch : PaperLib.SimpleGraph.HasBorelPerfectMatching (stdIntSchreierGraph n X)) :
    HasBorelDirectedPerfectMatching n X := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases hmatch with ⟨m, _, hm⟩
    have : IsEmpty X := ⟨fun x ↦ let ⟨_, k, _⟩ := stdIntSchreierGraph_adj_iff.mp (hm.adj x)
      k.elim0⟩
    exact ⟨∅, isEmptyElim, MeasurableSet.empty, measurable_isEmptyElim,
      fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun z ↦ isEmptyElim z⟩
  -- Step 1: Partition the forward-directed base set `B = ⋃ k, A k` by generator index `k`.
  rcases hmatch with ⟨m, hm_meas, hm⟩
  let k₀ : Fin n := ⟨0, hn⟩
  let A : Fin n → Set X := fun k ↦ {x : X | stdBasisVec n k +ᵥ x = m x}
  let B : Set X := ⋃ k : Fin n, A k
  have hA_meas : ∀ k : Fin n, MeasurableSet (A k) := fun k ↦
    measurableSet_eq_fun (measurable_const_vadd _) hm_meas
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion hA_meas
  have hA_disj : ∀ {k₁ k₂ : Fin n} {x : X}, x ∈ A k₁ → x ∈ A k₂ → k₁ = k₂ :=
    fun h1 h2 ↦ stdBasisVec_injective n (hfree.vadd_left_injective _ (h1.trans h2.symm))
  -- Step 2: Define the measurable direction map `f` and verify `m x = e_{f x} +ᵥ x` on `B`.
  let f : X → Fin n := fun x ↦
    if h : ∃ k : Fin n, stdBasisVec n k +ᵥ x = m x then h.choose else k₀
  have hf_eq : ∀ {x : X} {k : Fin n}, x ∈ A k → f x = k := by
    intro x k hx; dsimp only [f]; split_ifs with hex
    · exact hA_disj hex.choose_spec hx
    · exact (hex ⟨k, hx⟩).elim
  have hf_mem : ∀ {x : X}, x ∈ B → stdBasisVec n (f x) +ᵥ x = m x := fun hx ↦ by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx; rw [hf_eq hk]; exact hk
  have hf_meas : Measurable f := by
    refine measurable_of_finite_cover (ι := Option (Fin n)) (P := Option.elim' Bᶜ A)
      (g := Option.elim' (fun _ ↦ k₀) (fun k _ ↦ k)) ?_ ?_ ?_ ?_
    · rintro (_ | k); exacts [hB_meas.compl, hA_meas k]
    · intro x
      by_cases hx : x ∈ B
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx; exact ⟨some k, hk⟩
      · exact ⟨none, hx⟩
    · rintro (_ | k) <;> exact measurable_const
    · rintro (_ | k) x hx
      · dsimp only [f]
        exact dite_eq_right_iff.mpr fun ⟨j, hj⟩ ↦ (hx (Set.mem_iUnion.mpr ⟨j, hj⟩)).elim
      · exact hf_eq hx
  -- Step 3: Verify disjointness `B ∩ m(B) = ∅`, injectivity on `B`, and covering of `Bᶜ`.
  refine ⟨B, f, hB_meas, hf_meas, ?_, ?_, ?_⟩
  · intro x hx hmxB
    rw [hf_mem hx] at hmxB; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmxB
    have hstep : (stdBasisVec n k + stdBasisVec n (f x)) +ᵥ x = x := by
      rw [add_vadd, hf_mem hx, hk, hm.involutive x]
    exact stdBasisVec_ne_neg_stdBasisVec k (f x)
      (eq_neg_of_add_eq_zero_left (hfree.eq_zero_of_vadd_eq hstep))
  · intro x hx y hy hxy; rw [hf_mem hx, hf_mem hy] at hxy; exact hm.bijective.1 hxy
  · intro z
    by_cases hz : z ∈ B
    · exact Or.inl hz
    · right
      obtain ⟨_, k, hk | hk⟩ := stdIntSchreierGraph_adj_iff.mp (hm.adj z)
      · exact (hz (Set.mem_iUnion.mpr ⟨k, hk⟩)).elim
      · have hmz : stdBasisVec n k +ᵥ m z = m (m z) := by
          rw [hm.involutive z, ← hk, ← add_vadd, add_neg_cancel, zero_vadd]
        have hmzB : m z ∈ B := Set.mem_iUnion.mpr ⟨k, hmz⟩
        exact ⟨m z, hmzB, by rw [hf_mem hmzB, hm.involutive z]⟩

private lemma hasBorelPerfectMatching_stdIntSchreierGraph_of_directed
    {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    (hfree : IsFreeAction (Fin n → ℤ) X) (hdir : HasBorelDirectedPerfectMatching n X) :
    PaperLib.SimpleGraph.HasBorelPerfectMatching (stdIntSchreierGraph n X) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | _
  · rcases hdir with ⟨_, f, _, _, _⟩
    have : IsEmpty X := ⟨fun x ↦ (f x).elim0⟩
    exact ⟨isEmptyElim, measurable_isEmptyElim, fun x ↦ isEmptyElim x⟩
  -- Step 1: Partition `Bᶜ` into the inverse-step sets `C k`.
  rcases hdir with ⟨B, f, hB_meas, hf_meas, hnotB, hinj, hcov⟩
  let C : Fin n → Set X := fun k ↦
    Bᶜ ∩ ((fun z ↦ (-stdBasisVec n k) +ᵥ z) ⁻¹' (B ∩ f ⁻¹' {k}))
  have hC_meas : ∀ k : Fin n, MeasurableSet (C k) := fun k ↦
    hB_meas.compl.inter
      ((measurable_const_vadd _) (hB_meas.inter (hf_meas (measurableSet_singleton k))))
  have hC_uniq : ∀ {z : X} {k₁ k₂ : Fin n}, z ∈ C k₁ → z ∈ C k₂ → k₁ = k₂ := by
    intro z k₁ k₂ ⟨_, hx1B, hfx1⟩ ⟨_, hx2B, hfx2⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hfx1 hfx2
    have h1 : stdBasisVec n (f ((-stdBasisVec n k₁) +ᵥ z)) +ᵥ
        ((-stdBasisVec n k₁) +ᵥ z) = z := by rw [hfx1, ← add_vadd, add_neg_cancel, zero_vadd]
    have h2 : stdBasisVec n (f ((-stdBasisVec n k₂) +ᵥ z)) +ᵥ
        ((-stdBasisVec n k₂) +ᵥ z) = z := by rw [hfx2, ← add_vadd, add_neg_cancel, zero_vadd]
    exact stdBasisVec_injective n (neg_inj.mp (hfree.vadd_left_injective z
      (hinj _ hx1B _ hx2B (h1.trans h2.symm))))
  have hC_cov : ∀ {z : X}, z ∉ B → ∃ k : Fin n, z ∈ C k := by
    intro z hzB
    rcases hcov z with hz | ⟨x, hxB, hxz⟩
    · exact (hzB hz).elim
    · refine ⟨f x, hzB, ?_, ?_⟩
      · change (-stdBasisVec n (f x)) +ᵥ z ∈ B
        rw [← hxz, ← add_vadd, neg_add_cancel, zero_vadd]; exact hxB
      · change f ((-stdBasisVec n (f x)) +ᵥ z) = f x
        rw [← hxz, ← add_vadd, neg_add_cancel, zero_vadd]
  -- Step 2: Assemble the piecewise measurable involution `m` on `B` and `C k`.
  let m : X → X := fun z ↦ if z ∈ B then stdBasisVec n (f z) +ᵥ z
    else if h : ∃ k : Fin n, z ∈ C k then (-stdBasisVec n h.choose) +ᵥ z else z
  have hm_B : ∀ {z : X}, z ∈ B → m z = stdBasisVec n (f z) +ᵥ z := fun hz ↦ by
    dsimp only [m]; exact ite_eq_left_iff.mpr fun h ↦ (h hz).elim
  have hm_C : ∀ {z : X} {k : Fin n}, z ∈ C k → m z = (-stdBasisVec n k) +ᵥ z := by
    intro z k hzC; dsimp only [m]; split_ifs with h1 h2
    · exact (hzC.1 h1).elim
    · rw [hC_uniq h2.choose_spec hzC]
    · exact (h2 ⟨k, hzC⟩).elim
  have hm_meas : Measurable m := by
    refine measurable_of_finite_cover (P := Sum.elim (fun k ↦ B ∩ f ⁻¹' {k}) C)
      (g := Sum.elim (fun k z ↦ stdBasisVec n k +ᵥ z) (fun k z ↦ (-stdBasisVec n k) +ᵥ z))
      ?_ ?_ ?_ ?_
    · rintro (k | k)
      · exact hB_meas.inter (hf_meas (measurableSet_singleton k))
      · exact hC_meas k
    · intro z
      by_cases hz : z ∈ B
      · exact ⟨Sum.inl (f z), hz, rfl⟩
      · obtain ⟨k, hk⟩ := hC_cov hz; exact ⟨Sum.inr k, hk⟩
    · rintro (k | k) <;> exact measurable_const_vadd _
    · rintro (k | k) z hz
      · rcases hz with ⟨hzB, hfz⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hfz
        rw [hm_B hzB, hfz]; rfl
      · rw [hm_C hz]; rfl
  -- Step 3: Verify adjacency and involutivity of `m`.
  refine ⟨m, hm_meas, fun z ↦ ?_⟩
  by_cases hz : z ∈ B
  · have hmz : m z = stdBasisVec n (f z) +ᵥ z := hm_B hz
    have hmzC : m z ∈ C (f z) := by
      refine ⟨hmz ▸ hnotB z hz, ?_, ?_⟩
      · change (-stdBasisVec n (f z)) +ᵥ m z ∈ B
        rw [hmz, ← add_vadd, neg_add_cancel, zero_vadd]; exact hz
      · change f ((-stdBasisVec n (f z)) +ᵥ m z) = f z
        rw [hmz, ← add_vadd, neg_add_cancel, zero_vadd]
    refine ⟨stdIntSchreierGraph_adj_iff.mpr ⟨fun heq ↦
      stdBasisVec_ne_zero (f z) (hfree.eq_zero_of_vadd_eq (hmz ▸ heq.symm)),
      f z, Or.inl hmz.symm⟩, ?_⟩
    rw [hm_C hmzC, hmz, ← add_vadd, neg_add_cancel, zero_vadd]
  · obtain ⟨k, hk⟩ := hC_cov hz
    have hmz : m z = (-stdBasisVec n k) +ᵥ z := hm_C hk
    have hmzB : m z ∈ B := hmz ▸ hk.2.1
    have hfmz : f (m z) = k := by rw [hmz]; exact hk.2.2
    refine ⟨stdIntSchreierGraph_adj_iff.mpr ⟨fun heq ↦
      stdBasisVec_ne_zero k (neg_eq_zero.mp (hfree.eq_zero_of_vadd_eq (hmz ▸ heq.symm))),
      k, Or.inr hmz.symm⟩, ?_⟩
    rw [hm_B hmzB, hfmz, hmz, ← add_vadd, add_neg_cancel, zero_vadd]

/-- For a free measurable $\mathbb{Z}^n$-action on a measurable space with measurable diagonal
(in particular any standard Borel space), the standard Schreier graph admits a Borel perfect
matching if and only if the action admits a Borel directed perfect matching. -/
theorem hasBorelPerfectMatching_stdIntSchreierGraph_iff_directed
    {n : ℕ} {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    (hfree : IsFreeAction (Fin n → ℤ) X) :
    PaperLib.SimpleGraph.HasBorelPerfectMatching (stdIntSchreierGraph n X) ↔
      HasBorelDirectedPerfectMatching n X :=
  ⟨directed_of_hasBorelPerfectMatching_stdIntSchreierGraph hfree,
    hasBorelPerfectMatching_stdIntSchreierGraph_of_directed hfree⟩

end DirectedMatching

section MatchingPullback

/-- Given a finite symmetric generating set `S : Finset G` (`-S = S`), a measurable
`G`-equivariant map `π : X → Y` into a free `G`-space `Y` with measurable diagonal (such as a
standard Borel space), any Borel perfect matching of `schreierGraph G S Y` pulls back to a Borel
perfect matching of `schreierGraph G S X`. -/
theorem hasBorelPerfectMatching_schreierGraph_of_measurable_equivariant
    {G X Y : Type*} [AddGroup G] [DecidableEq G] [AddAction G X] [AddAction G Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] [MeasurableConstVAdd G X]
    {S : Finset G} (hS : -S = S) {π : X → Y} (hπ_meas : Measurable π)
    (hπ_eq : ∀ (g : G) (x : X), π (g +ᵥ x) = g +ᵥ π x) (hfreeY : IsFreeAction G Y)
    (hmatch : PaperLib.SimpleGraph.HasBorelPerfectMatching (schreierGraph G (S : Set G) Y)) :
    PaperLib.SimpleGraph.HasBorelPerfectMatching (schreierGraph G (S : Set G) X) := by
  classical
  obtain ⟨mY, hmY_meas, hmY⟩ := hmatch
  have hSset : -(S : Set G) = (S : Set G) := by rw [← Finset.coe_neg, hS]
  let P : S → Set X := fun s ↦ {x : X | π (s.1 +ᵥ x) = mY (π x)}
  have hP_meas : ∀ s : S, MeasurableSet (P s) := fun s ↦
    measurableSet_eq_fun (hπ_meas.comp (measurable_const_vadd s.1)) (hmY_meas.comp hπ_meas)
  have hP_cov : ∀ x : X, ∃ s : S, x ∈ P s := by
    intro x
    obtain ⟨_, s, hs, hsy⟩ := (schreierGraph_adj_of_neg_eq hSset).mp (hmY.adj (π x))
    refine ⟨⟨s, hs⟩, ?_⟩; change π (s +ᵥ x) = mY (π x); rw [hπ_eq, hsy]
  have hP_uniq : ∀ {x : X} {s₁ s₂ : S}, x ∈ P s₁ → x ∈ P s₂ → s₁ = s₂ := by
    intro x s₁ s₂ h1 h2; apply Subtype.ext
    have h1' : s₁.1 +ᵥ π x = mY (π x) := by rwa [← hπ_eq]
    have h2' : s₂.1 +ᵥ π x = mY (π x) := by rwa [← hπ_eq]
    exact hfreeY.vadd_left_injective (π x) (h1'.trans h2'.symm)
  let mX : X → X := fun x ↦ (hP_cov x).choose.1 +ᵥ x
  have hmX_eq : ∀ {x : X} {s : S}, x ∈ P s → mX x = s.1 +ᵥ x := fun hxs ↦ by
    dsimp only [mX]; rw [hP_uniq (hP_cov _).choose_spec hxs]
  have hmX_meas : Measurable mX := measurable_of_finite_cover (P := P) (g := fun s x ↦ s.1 +ᵥ x)
    hP_meas hP_cov (fun s ↦ measurable_const_vadd s.1) (fun _ _ hx ↦ hmX_eq hx)
  refine ⟨mX, hmX_meas, fun x ↦ ?_⟩
  obtain ⟨s, hs⟩ := hP_cov x
  have hmx : mX x = s.1 +ᵥ x := hmX_eq hs
  have hπmx : π (mX x) = mY (π x) := hmx.symm ▸ hs
  refine ⟨(schreierGraph_adj_of_neg_eq hSset).mpr
    ⟨fun heq ↦ hmY.ne_self (π x) (by rw [← hπmx, ← heq]), s.1, s.2, hmx.symm⟩, ?_⟩
  have hneg_mem : -s.1 ∈ S := by rw [← Finset.mem_coe, ← hSset, Set.mem_neg, neg_neg]; exact s.2
  have hmx_mem : mX x ∈ P ⟨-s.1, hneg_mem⟩ := by
    change π ((-s.1) +ᵥ mX x) = mY (π (mX x))
    rw [hπmx, hmx, ← add_vadd, neg_add_cancel, zero_vadd, hmY.involutive (π x)]
  rw [hmX_eq hmx_mem, hmx, ← add_vadd, neg_add_cancel, zero_vadd]

/-- If the standard Schreier graph on $F(2^{\mathbb{Z}^n})$ admits a Borel perfect matching, then
the standard Schreier graph of every free Borel $\mathbb{Z}^n$-action on a standard Borel space
admits a Borel perfect matching. -/
theorem hasBorelPerfectMatching_stdIntSchreierGraph_of_addFreePart
    {n : ℕ} {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    (hfree : IsFreeAction (Fin n → ℤ) X)
    (hmatch : PaperLib.SimpleGraph.HasBorelPerfectMatching
      (_root_.Descriptive.stdSchreierGraph Bool n)) :
    PaperLib.SimpleGraph.HasBorelPerfectMatching (stdIntSchreierGraph n X) := by
  obtain ⟨φ, hφ_meas, hφ_eq⟩ :=
    _root_.Descriptive.exists_measurable_equivariant_addFreePart_bool hfree
  rw [← stdIntSchreierGraph_addFreePart Bool n, stdIntSchreierGraph_def, stdIntGenSet_def] at hmatch
  rw [stdIntSchreierGraph_def, stdIntGenSet_def]
  exact hasBorelPerfectMatching_schreierGraph_of_measurable_equivariant
    (neg_stdIntGenFinset n) hφ_meas
    (fun g x ↦ by rw [hφ_eq, _root_.Descriptive.vadd_addFreePart_eq_freeShift])
    (isFreeAction_addFreePart Bool (Fin n → ℤ)) hmatch

private def restrictIntVecHom (m n : ℕ) : (Fin m → ℤ) →+ (Fin n → ℤ) where
  toFun v j := if h : j.val < m then v ⟨j.val, h⟩ else 0
  map_zero' := by ext j; split_ifs <;> rfl
  map_add' v w := by ext j; split_ifs with h <;> simp [h]

private lemma restrictIntVecHom_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (restrictIntVecHom m n) := fun _ _ h ↦ by
  ext k; simpa [restrictIntVecHom, k.isLt] using congr_fun h (Fin.castLE hmn k)

private lemma restrictIntVecHom_stdBasisVec {m n : ℕ} (hmn : m ≤ n) (k : Fin m) :
    restrictIntVecHom m n (stdBasisVec m k) = stdBasisVec n (Fin.castLE hmn k) := by
  ext j
  change (if h : j.val < m then stdBasisVec m k ⟨j.val, h⟩ else 0) =
    stdBasisVec n (Fin.castLE hmn k) j
  split_ifs with hj
  · by_cases hjk : (⟨j.val, hj⟩ : Fin m) = k
    · have hjeq : j = Fin.castLE hmn k := Fin.ext (congrArg Fin.val hjk : j.val = k.val)
      rw [hjk, hjeq, stdBasisVec_self, stdBasisVec_self]
    · have hjne : j ≠ Fin.castLE hmn k := fun heq ↦
        hjk (Fin.ext (congrArg Fin.val heq : j.val = k.val))
      rw [stdBasisVec_ne hjk, stdBasisVec_ne hjne]
  · have hjne : j ≠ Fin.castLE hmn k := fun heq ↦ hj (heq ▸ k.isLt)
    rw [stdBasisVec_ne hjne]

/-- Dimensional monotonicity for Borel perfect matchings: if $m \le n$ and the standard Schreier
graph on $F(2^{\mathbb{Z}^m})$ admits a Borel perfect matching, then the standard Schreier graph
of every free Borel $\mathbb{Z}^n$-action on a standard Borel space admits a Borel perfect
matching. -/
theorem hasBorelPerfectMatching_stdIntSchreierGraph_of_le
    {m n : ℕ} (hmn : m ≤ n) {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    (hfree : IsFreeAction (Fin n → ℤ) X)
    (hmatch : PaperLib.SimpleGraph.HasBorelPerfectMatching
      (_root_.Descriptive.stdSchreierGraph Bool m)) :
    PaperLib.SimpleGraph.HasBorelPerfectMatching (stdIntSchreierGraph n X) := by
  let instAct : AddAction (Fin m → ℤ) X := AddAction.compHom X (restrictIntVecHom m n)
  have instMeas : MeasurableConstVAdd (Fin m → ℤ) X :=
    ⟨fun v ↦ measurable_const_vadd (restrictIntVecHom m n v)⟩
  have hfree_m : IsFreeAction (Fin m → ℤ) X := fun v x hv ↦ restrictIntVecHom_injective hmn
    (by simpa [map_zero] using hfree (restrictIntVecHom m n v) x hv)
  have hm_match : PaperLib.SimpleGraph.HasBorelPerfectMatching (stdIntSchreierGraph m X) :=
    hasBorelPerfectMatching_stdIntSchreierGraph_of_addFreePart hfree_m hmatch
  refine hm_match.mono fun x y hadj ↦ ?_
  rw [stdIntSchreierGraph_adj_iff] at hadj ⊢
  obtain ⟨hne, k, hk | hk⟩ := hadj
  · refine ⟨hne, Fin.castLE hmn k, Or.inl ?_⟩
    change restrictIntVecHom m n (stdBasisVec m k) +ᵥ x = y at hk
    rwa [restrictIntVecHom_stdBasisVec hmn k] at hk
  · refine ⟨hne, Fin.castLE hmn k, Or.inr ?_⟩
    change restrictIntVecHom m n (-stdBasisVec m k) +ᵥ x = y at hk
    rwa [map_neg, restrictIntVecHom_stdBasisVec hmn k] at hk

end MatchingPullback

end AddAction

/-! ### Line sections and linings -/

namespace SimpleGraph.Subgraph

/-- A subgraph `H` of `G` is a **line section** if every vertex in `H.verts` has degree `2` in
`H`. -/
def IsLineSection {X : Type*} {G : _root_.SimpleGraph X} (H : G.Subgraph) : Prop :=
  ∀ v ∈ H.verts, (H.neighborSet v).encard = 2

lemma isLineSection_def {X : Type*} {G : _root_.SimpleGraph X} (H : G.Subgraph) :
    IsLineSection H = ∀ v ∈ H.verts, (H.neighborSet v).encard = 2 := by rfl

lemma isLineSection_iff {X : Type*} {G : _root_.SimpleGraph X} {H : G.Subgraph} :
    IsLineSection H ↔ ∀ v ∈ H.verts, (H.neighborSet v).encard = 2 := by exact Iff.rfl

end SimpleGraph.Subgraph

namespace AddAction

open _root_.AddAction

section LiningDefs

/-- A subgraph `H` of `schreierGraph G S X` is a **complete line section** if it is a line
section meeting every `G`-orbit. -/
def IsCompleteLineSection (G : Type*) (S : Set G) {X : Type*} [AddGroup G] [AddAction G X]
    (H : (schreierGraph G S X).Subgraph) : Prop :=
  SimpleGraph.Subgraph.IsLineSection H ∧ ∀ x : X, ∃ g : G, g +ᵥ x ∈ H.verts

lemma isCompleteLineSection_def (G : Type*) (S : Set G) {X : Type*} [AddGroup G] [AddAction G X]
    (H : (schreierGraph G S X).Subgraph) :
    IsCompleteLineSection G S H =
      (SimpleGraph.Subgraph.IsLineSection H ∧ ∀ x : X, ∃ g : G, g +ᵥ x ∈ H.verts) := by rfl

lemma isCompleteLineSection_iff {G X : Type*} [AddGroup G] [AddAction G X]
    {S : Set G} {H : (schreierGraph G S X).Subgraph} :
    IsCompleteLineSection G S H ↔
      SimpleGraph.Subgraph.IsLineSection H ∧ ∀ x : X, ∃ g : G, g +ᵥ x ∈ H.verts := by
  exact Iff.rfl

/-- Every complete line section is a line section. -/
lemma IsCompleteLineSection.isLineSection {G X : Type*} [AddGroup G] [AddAction G X]
    {S : Set G} {H : (schreierGraph G S X).Subgraph} (h : IsCompleteLineSection G S H) :
    SimpleGraph.Subgraph.IsLineSection H := h.1

/-- A complete line section meets every `G`-orbit. -/
lemma IsCompleteLineSection.exists_vadd_mem {G X : Type*} [AddGroup G] [AddAction G X]
    {S : Set G} {H : (schreierGraph G S X).Subgraph} (h : IsCompleteLineSection G S H) (x : X) :
    ∃ g : G, g +ᵥ x ∈ H.verts := h.2 x

/-- A subgraph `H` of `schreierGraph G S X` is a **single line section** if it is a complete line
section whose restriction to each `G`-orbit is connected. -/
def IsSingleLineSection (G : Type*) (S : Set G) {X : Type*} [AddGroup G] [AddAction G X]
    (H : (schreierGraph G S X).Subgraph) : Prop :=
  SimpleGraph.Subgraph.IsLineSection H ∧ (∀ x : X, ∃ g : G, g +ᵥ x ∈ H.verts) ∧
    (∀ u v : H.verts, (∃ g : G, g +ᵥ u.1 = v.1) → H.coe.Reachable u v)

lemma isSingleLineSection_def (G : Type*) (S : Set G) {X : Type*} [AddGroup G] [AddAction G X]
    (H : (schreierGraph G S X).Subgraph) :
    IsSingleLineSection G S H =
      (SimpleGraph.Subgraph.IsLineSection H ∧ (∀ x : X, ∃ g : G, g +ᵥ x ∈ H.verts) ∧
        (∀ u v : H.verts, (∃ g : G, g +ᵥ u.1 = v.1) → H.coe.Reachable u v)) := by rfl

lemma isSingleLineSection_iff {G X : Type*} [AddGroup G] [AddAction G X]
    {S : Set G} {H : (schreierGraph G S X).Subgraph} :
    IsSingleLineSection G S H ↔
      SimpleGraph.Subgraph.IsLineSection H ∧ (∀ x : X, ∃ g : G, g +ᵥ x ∈ H.verts) ∧
        (∀ u v : H.verts, (∃ g : G, g +ᵥ u.1 = v.1) → H.coe.Reachable u v) := by exact Iff.rfl

/-- Every single line section is a complete line section. -/
lemma IsSingleLineSection.isCompleteLineSection {G X : Type*} [AddGroup G] [AddAction G X]
    {S : Set G} {H : (schreierGraph G S X).Subgraph} (h : IsSingleLineSection G S H) :
    IsCompleteLineSection G S H := ⟨h.1, h.2.1⟩

/-- Vertices of a single line section in the same `G`-orbit are reachable in `H`. -/
lemma IsSingleLineSection.reachable {G X : Type*} [AddGroup G] [AddAction G X]
    {S : Set G} {H : (schreierGraph G S X).Subgraph} (h : IsSingleLineSection G S H)
    {u v : H.verts} (huv : ∃ g : G, g +ᵥ u.1 = v.1) : H.coe.Reachable u v := h.2.2 u v huv

/-- A **lining** of `schreierGraph G S X` is a spanning single line section. -/
def IsLining (G : Type*) (S : Set G) {X : Type*} [AddGroup G] [AddAction G X]
    (H : (schreierGraph G S X).Subgraph) : Prop :=
  IsSingleLineSection G S H ∧ H.verts = Set.univ

lemma isLining_def (G : Type*) (S : Set G) {X : Type*} [AddGroup G] [AddAction G X]
    (H : (schreierGraph G S X).Subgraph) :
    IsLining G S H = (IsSingleLineSection G S H ∧ H.verts = Set.univ) := by rfl

@[grind =] lemma isLining_iff {G X : Type*} [AddGroup G] [AddAction G X] {S : Set G}
    {H : (schreierGraph G S X).Subgraph} :
    IsLining G S H ↔ IsSingleLineSection G S H ∧ H.verts = Set.univ := by exact Iff.rfl

/-- Every lining is a single line section. -/
lemma IsLining.isSingleLineSection {G X : Type*} [AddGroup G] [AddAction G X] {S : Set G}
    {H : (schreierGraph G S X).Subgraph} (h : IsLining G S H) : IsSingleLineSection G S H := h.1

/-- Every lining is a complete line section. -/
lemma IsLining.isCompleteLineSection {G X : Type*} [AddGroup G] [AddAction G X] {S : Set G}
    {H : (schreierGraph G S X).Subgraph} (h : IsLining G S H) :
    IsCompleteLineSection G S H := h.1.isCompleteLineSection

/-- A lining is spanning. -/
lemma IsLining.verts_eq_univ {G X : Type*} [AddGroup G] [AddAction G X] {S : Set G}
    {H : (schreierGraph G S X).Subgraph} (h : IsLining G S H) : H.verts = Set.univ := h.2

/-- A subgraph `H` of `schreierGraph G S X` is **Borel** if `{x | H.Adj x (s +ᵥ x)}` is
measurable for every `s ∈ S`. -/
def IsBorelSubgraph (G : Type*) (S : Set G) {X : Type*} [MeasurableSpace X]
    [AddGroup G] [AddAction G X] (H : (schreierGraph G S X).Subgraph) : Prop :=
  ∀ s ∈ S, MeasurableSet {x : X | H.Adj x (s +ᵥ x)}

lemma isBorelSubgraph_def (G : Type*) (S : Set G) {X : Type*} [MeasurableSpace X]
    [AddGroup G] [AddAction G X] (H : (schreierGraph G S X).Subgraph) :
    IsBorelSubgraph G S H = ∀ s ∈ S, MeasurableSet {x : X | H.Adj x (s +ᵥ x)} := by rfl

lemma isBorelSubgraph_iff {G X : Type*} [MeasurableSpace X] [AddGroup G]
    [AddAction G X] {S : Set G} {H : (schreierGraph G S X).Subgraph} :
    IsBorelSubgraph G S H ↔ ∀ s ∈ S, MeasurableSet {x : X | H.Adj x (s +ᵥ x)} := by exact Iff.rfl

/-- A subgraph `H` of `schreierGraph G S X` is **clopen** if `{x | H.Adj x (s +ᵥ x)}` is clopen
for every `s ∈ S`. -/
def IsClopenSubgraph (G : Type*) (S : Set G) {X : Type*} [TopologicalSpace X]
    [AddGroup G] [AddAction G X] (H : (schreierGraph G S X).Subgraph) : Prop :=
  ∀ s ∈ S, IsClopen {x : X | H.Adj x (s +ᵥ x)}

lemma isClopenSubgraph_def (G : Type*) (S : Set G) {X : Type*} [TopologicalSpace X]
    [AddGroup G] [AddAction G X] (H : (schreierGraph G S X).Subgraph) :
    IsClopenSubgraph G S H = ∀ s ∈ S, IsClopen {x : X | H.Adj x (s +ᵥ x)} := by rfl

lemma isClopenSubgraph_iff {G X : Type*} [TopologicalSpace X] [AddGroup G]
    [AddAction G X] {S : Set G} {H : (schreierGraph G S X).Subgraph} :
    IsClopenSubgraph G S H ↔ ∀ s ∈ S, IsClopen {x : X | H.Adj x (s +ᵥ x)} := by exact Iff.rfl

/-- Every clopen subgraph on a Borel space is a Borel subgraph. -/
lemma IsClopenSubgraph.isBorelSubgraph {G X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [AddGroup G] [AddAction G X] {S : Set G} {H : (schreierGraph G S X).Subgraph}
    (h : IsClopenSubgraph G S H) : IsBorelSubgraph G S H :=
  fun s hs ↦ (h s hs).isOpen.measurableSet

/-- A Borel line section of `schreierGraph G S X`. -/
def IsBorelLineSection (G : Type*) (S : Set G) {X : Type*} [MeasurableSpace X]
    [AddGroup G] [AddAction G X] (H : (schreierGraph G S X).Subgraph) : Prop :=
  SimpleGraph.Subgraph.IsLineSection H ∧ IsBorelSubgraph G S H

lemma isBorelLineSection_def (G : Type*) (S : Set G) {X : Type*} [MeasurableSpace X]
    [AddGroup G] [AddAction G X] (H : (schreierGraph G S X).Subgraph) :
    IsBorelLineSection G S H =
      (SimpleGraph.Subgraph.IsLineSection H ∧ IsBorelSubgraph G S H) := by rfl

@[grind =] lemma isBorelLineSection_iff {G X : Type*} [MeasurableSpace X] [AddGroup G]
    [AddAction G X] {S : Set G} {H : (schreierGraph G S X).Subgraph} :
    IsBorelLineSection G S H ↔
      SimpleGraph.Subgraph.IsLineSection H ∧ IsBorelSubgraph G S H := by exact Iff.rfl

/-- A Borel line section is a line section. -/
lemma IsBorelLineSection.isLineSection {G X : Type*} [MeasurableSpace X] [AddGroup G]
    [AddAction G X] {S : Set G} {H : (schreierGraph G S X).Subgraph}
    (h : IsBorelLineSection G S H) : SimpleGraph.Subgraph.IsLineSection H := h.1

/-- A Borel line section is a Borel subgraph. -/
lemma IsBorelLineSection.isBorelSubgraph {G X : Type*} [MeasurableSpace X] [AddGroup G]
    [AddAction G X] {S : Set G} {H : (schreierGraph G S X).Subgraph}
    (h : IsBorelLineSection G S H) : IsBorelSubgraph G S H := h.2

/-- A clopen line section of `schreierGraph G S X`. -/
def IsClopenLineSection (G : Type*) (S : Set G) {X : Type*} [TopologicalSpace X]
    [AddGroup G] [AddAction G X] (H : (schreierGraph G S X).Subgraph) : Prop :=
  SimpleGraph.Subgraph.IsLineSection H ∧ IsClopenSubgraph G S H

lemma isClopenLineSection_def (G : Type*) (S : Set G) {X : Type*} [TopologicalSpace X]
    [AddGroup G] [AddAction G X] (H : (schreierGraph G S X).Subgraph) :
    IsClopenLineSection G S H =
      (SimpleGraph.Subgraph.IsLineSection H ∧ IsClopenSubgraph G S H) := by rfl

@[grind =] lemma isClopenLineSection_iff {G X : Type*} [TopologicalSpace X] [AddGroup G]
    [AddAction G X] {S : Set G} {H : (schreierGraph G S X).Subgraph} :
    IsClopenLineSection G S H ↔
      SimpleGraph.Subgraph.IsLineSection H ∧ IsClopenSubgraph G S H := by exact Iff.rfl

/-- A clopen line section is a line section. -/
lemma IsClopenLineSection.isLineSection {G X : Type*} [TopologicalSpace X] [AddGroup G]
    [AddAction G X] {S : Set G} {H : (schreierGraph G S X).Subgraph}
    (h : IsClopenLineSection G S H) : SimpleGraph.Subgraph.IsLineSection H := h.1

/-- A clopen line section is a clopen subgraph. -/
lemma IsClopenLineSection.isClopenSubgraph {G X : Type*} [TopologicalSpace X] [AddGroup G]
    [AddAction G X] {S : Set G} {H : (schreierGraph G S X).Subgraph}
    (h : IsClopenLineSection G S H) : IsClopenSubgraph G S H := h.2

/-- A Borel lining of `schreierGraph G S X`. -/
def IsBorelLining (G : Type*) (S : Set G) {X : Type*} [MeasurableSpace X]
    [AddGroup G] [AddAction G X] (H : (schreierGraph G S X).Subgraph) : Prop :=
  IsLining G S H ∧ IsBorelSubgraph G S H

lemma isBorelLining_def (G : Type*) (S : Set G) {X : Type*} [MeasurableSpace X]
    [AddGroup G] [AddAction G X] (H : (schreierGraph G S X).Subgraph) :
    IsBorelLining G S H = (IsLining G S H ∧ IsBorelSubgraph G S H) := by rfl

@[grind =] lemma isBorelLining_iff {G X : Type*} [MeasurableSpace X] [AddGroup G]
    [AddAction G X] {S : Set G} {H : (schreierGraph G S X).Subgraph} :
    IsBorelLining G S H ↔ IsLining G S H ∧ IsBorelSubgraph G S H := by exact Iff.rfl

/-- A Borel lining is a lining. -/
lemma IsBorelLining.isLining {G X : Type*} [MeasurableSpace X] [AddGroup G] [AddAction G X]
    {S : Set G} {H : (schreierGraph G S X).Subgraph} (h : IsBorelLining G S H) :
    IsLining G S H := h.1

/-- A Borel lining is a Borel subgraph. -/
lemma IsBorelLining.isBorelSubgraph {G X : Type*} [MeasurableSpace X] [AddGroup G] [AddAction G X]
    {S : Set G} {H : (schreierGraph G S X).Subgraph} (h : IsBorelLining G S H) :
    IsBorelSubgraph G S H := h.2

/-- A clopen lining of `schreierGraph G S X`. -/
def IsClopenLining (G : Type*) (S : Set G) {X : Type*} [TopologicalSpace X]
    [AddGroup G] [AddAction G X] (H : (schreierGraph G S X).Subgraph) : Prop :=
  IsLining G S H ∧ IsClopenSubgraph G S H

lemma isClopenLining_def (G : Type*) (S : Set G) {X : Type*} [TopologicalSpace X]
    [AddGroup G] [AddAction G X] (H : (schreierGraph G S X).Subgraph) :
    IsClopenLining G S H = (IsLining G S H ∧ IsClopenSubgraph G S H) := by rfl

@[grind =] lemma isClopenLining_iff {G X : Type*} [TopologicalSpace X] [AddGroup G]
    [AddAction G X] {S : Set G} {H : (schreierGraph G S X).Subgraph} :
    IsClopenLining G S H ↔ IsLining G S H ∧ IsClopenSubgraph G S H := by exact Iff.rfl

/-- A clopen lining is a lining. -/
lemma IsClopenLining.isLining {G X : Type*} [TopologicalSpace X] [AddGroup G] [AddAction G X]
    {S : Set G} {H : (schreierGraph G S X).Subgraph} (h : IsClopenLining G S H) :
    IsLining G S H := h.1

/-- A clopen lining is a clopen subgraph. -/
lemma IsClopenLining.isClopenSubgraph {G X : Type*} [TopologicalSpace X] [AddGroup G]
    [AddAction G X] {S : Set G} {H : (schreierGraph G S X).Subgraph}
    (h : IsClopenLining G S H) : IsClopenSubgraph G S H := h.2

/-- Every clopen lining on a Borel space is a Borel lining. -/
theorem IsClopenLining.isBorelLining {G X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [AddGroup G] [AddAction G X] {S : Set G} {H : (schreierGraph G S X).Subgraph}
    (h : IsClopenLining G S H) : IsBorelLining G S H := ⟨h.1, h.2.isBorelSubgraph⟩

/-- Existence of a Borel lining of `schreierGraph G S X`. -/
def HasBorelLining (G : Type*) (S : Set G) (X : Type*) [MeasurableSpace X]
    [AddGroup G] [AddAction G X] : Prop :=
  ∃ H : (schreierGraph G S X).Subgraph, IsBorelLining G S H

lemma hasBorelLining_def (G : Type*) (S : Set G) (X : Type*) [MeasurableSpace X]
    [AddGroup G] [AddAction G X] :
    HasBorelLining G S X = ∃ H : (schreierGraph G S X).Subgraph, IsBorelLining G S H := by rfl

lemma hasBorelLining_iff {G X : Type*} [MeasurableSpace X] [AddGroup G]
    [AddAction G X] {S : Set G} :
    HasBorelLining G S X ↔ ∃ H : (schreierGraph G S X).Subgraph, IsBorelLining G S H := by
  exact Iff.rfl

/-- Existence of a clopen lining of `schreierGraph G S X`. -/
def HasClopenLining (G : Type*) (S : Set G) (X : Type*) [TopologicalSpace X]
    [AddGroup G] [AddAction G X] : Prop :=
  ∃ H : (schreierGraph G S X).Subgraph, IsClopenLining G S H

lemma hasClopenLining_def (G : Type*) (S : Set G) (X : Type*) [TopologicalSpace X]
    [AddGroup G] [AddAction G X] :
    HasClopenLining G S X = ∃ H : (schreierGraph G S X).Subgraph, IsClopenLining G S H := by rfl

lemma hasClopenLining_iff {G X : Type*} [TopologicalSpace X] [AddGroup G]
    [AddAction G X] {S : Set G} :
    HasClopenLining G S X ↔ ∃ H : (schreierGraph G S X).Subgraph, IsClopenLining G S H := by
  exact Iff.rfl

/-- Every Schreier graph with a clopen lining on a Borel space admits a Borel lining. -/
theorem HasClopenLining.hasBorelLining {G X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [AddGroup G] [AddAction G X] {S : Set G} (h : HasClopenLining G S X) :
    HasBorelLining G S X := let ⟨H, hH⟩ := h; ⟨H, hH.isBorelLining⟩

end LiningDefs

section LiningPullback

private lemma lift_walk_lining {G X Y : Type*} [AddGroup G] [AddAction G X] [AddAction G Y]
    {S : Set G} (hS : -S = S) {π : X → Y} (hπ_eq : ∀ (g : G) (x : X), π (g +ᵥ x) = g +ᵥ π x)
    {HY : (schreierGraph G S Y).Subgraph} (HX : (schreierGraph G S X).Subgraph)
    (hHX_verts : HX.verts = Set.univ)
    (hHX_adj : ∀ x₁ x₂, HX.Adj x₁ x₂ ↔ (schreierGraph G S X).Adj x₁ x₂ ∧ HY.Adj (π x₁) (π x₂))
    {y₁ y₂ : HY.verts} (p : HY.coe.Walk y₁ y₂) :
    ∀ x₁ : X, π x₁ = y₁.1 → ∃ g : G, g +ᵥ y₁.1 = y₂.1 ∧
      HX.coe.Reachable ⟨x₁, hHX_verts.symm ▸ Set.mem_univ x₁⟩
        ⟨g +ᵥ x₁, hHX_verts.symm ▸ Set.mem_univ (g +ᵥ x₁)⟩ := by
  induction p with
  | nil =>
    intro x₁ _; refine ⟨0, zero_vadd _ _, ?_⟩
    convert _root_.SimpleGraph.Reachable.refl _; exact zero_vadd G x₁
  | @cons y₁ y₂ y₃ hadj _ ih =>
    intro x₁ hx₁
    obtain ⟨hneY, s, hs, hsy⟩ := (schreierGraph_adj_of_neg_eq hS).mp (HY.adj_sub hadj)
    let x₂ : X := s +ᵥ x₁
    have hx₂ : π x₂ = y₂.1 := by dsimp only [x₂]; rw [hπ_eq, hx₁, hsy]
    have hXadj : HX.Adj x₁ x₂ := (hHX_adj x₁ x₂).mpr
      ⟨(schreierGraph_adj_of_neg_eq hS).mpr
        ⟨fun heq ↦ hneY (by rw [← hx₁, heq, hx₂]), s, hs, rfl⟩, by rwa [hx₁, hx₂]⟩
    obtain ⟨g', hg'y, hreach⟩ := ih x₂ hx₂
    refine ⟨g' + s, by rw [add_vadd, hsy, hg'y], ?_⟩
    have hstep : HX.coe.Adj ⟨x₁, hHX_verts.symm ▸ Set.mem_univ x₁⟩
        ⟨x₂, hHX_verts.symm ▸ Set.mem_univ x₂⟩ := hXadj
    rw [show (⟨(g' + s) +ᵥ x₁, hHX_verts.symm ▸ Set.mem_univ _⟩ : HX.verts) =
      ⟨g' +ᵥ x₂, hHX_verts.symm ▸ Set.mem_univ _⟩ from Subtype.ext (add_vadd g' s x₁)]
    exact hstep.reachable.trans hreach

/-- Pullback of Borel linings along a measurable `G`-equivariant map `π : X → Y` into a free
`G`-space `Y` (freeness of `X` follows automatically from freeness of `Y` and equivariance). -/
theorem hasBorelLining_schreierGraph_of_measurable_equivariant
    {G X Y : Type*} [AddGroup G] [AddAction G X] [AddAction G Y]
    [MeasurableSpace X] [MeasurableSpace Y] {S : Set G} (hS : -S = S)
    {π : X → Y} (hπ_meas : Measurable π)
    (hπ_eq : ∀ (g : G) (x : X), π (g +ᵥ x) = g +ᵥ π x) (hfreeY : IsFreeAction G Y)
    (hlin : HasBorelLining G S Y) : HasBorelLining G S X := by
  obtain ⟨HY, ⟨⟨hHY_deg, _, hHY_reach⟩, hHY_univ⟩, hHY_borel⟩ := hlin
  let HX : (schreierGraph G S X).Subgraph :=
    { verts := Set.univ
      Adj := fun x₁ x₂ ↦ (schreierGraph G S X).Adj x₁ x₂ ∧ HY.Adj (π x₁) (π x₂)
      adj_sub := fun h ↦ h.1, edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ }
  refine ⟨HX, ⟨⟨?_, fun x ↦ ⟨0, Set.mem_univ _⟩, ?_⟩, rfl⟩, ?_⟩
  · -- Step 1: Show every vertex has degree `2` in `HX` via bijection onto `HY.neighborSet (π x)`.
    intro x _
    have hbij : Set.BijOn π (HX.neighborSet x) (HY.neighborSet (π x)) := by
      refine ⟨fun _ hx' ↦ hx'.2, ?_, ?_⟩
      · intro x₁ hx₁ x₂ hx₂ hπ12
        obtain ⟨_, s₁, _, rfl⟩ := (schreierGraph_adj_of_neg_eq hS).mp hx₁.1
        obtain ⟨_, s₂, _, rfl⟩ := (schreierGraph_adj_of_neg_eq hS).mp hx₂.1
        rw [hπ_eq, hπ_eq] at hπ12; rw [hfreeY.vadd_left_injective (π x) hπ12]
      · intro y hy
        obtain ⟨hneY, s, hs, hsy⟩ := (schreierGraph_adj_of_neg_eq hS).mp (HY.adj_sub hy)
        refine ⟨s +ᵥ x, ⟨(schreierGraph_adj_of_neg_eq hS).mpr
          ⟨fun heq ↦ hneY (by rw [← hsy, ← hπ_eq, ← heq]), s, hs, rfl⟩,
          by rwa [hπ_eq, hsy]⟩, by rw [hπ_eq, hsy]⟩
    rw [← hbij.injOn.encard_image, hbij.image_eq]
    exact hHY_deg (π x) (hHY_univ.symm ▸ Set.mem_univ (π x))
  · -- Step 2: Lift walks within each `G`-orbit from `HY` to `HX`.
    rintro u v ⟨g, hguv⟩
    have hπuv : g +ᵥ π u.1 = π v.1 := by rw [← hπ_eq, hguv]
    obtain ⟨p⟩ := hHY_reach ⟨π u.1, hHY_univ.symm ▸ Set.mem_univ _⟩
      ⟨π v.1, hHY_univ.symm ▸ Set.mem_univ _⟩ ⟨g, hπuv⟩
    obtain ⟨g', hg'y, hXreach⟩ :=
      lift_walk_lining hS hπ_eq HX rfl (fun _ _ ↦ Iff.rfl) p u.1 rfl
    have hg_eq : g' = g := hfreeY.vadd_left_injective (π u.1) (hg'y.trans hπuv.symm)
    subst hg_eq
    rw [show u = ⟨u.1, Set.mem_univ u.1⟩ from Subtype.ext rfl,
      show v = ⟨g' +ᵥ u.1, Set.mem_univ _⟩ from Subtype.ext hguv.symm]
    exact hXreach
  · -- Step 3: Pull back Borel measurability of generator edge-sets along `π`.
    intro s hs
    have hset : {x : X | HX.Adj x (s +ᵥ x)} = π ⁻¹' {y : Y | HY.Adj y (s +ᵥ y)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      refine ⟨fun hx ↦ by have h2 := hx.2; rwa [hπ_eq] at h2, fun hy ↦ ?_⟩
      refine ⟨(schreierGraph_adj_of_neg_eq hS).mpr
        ⟨fun heq ↦ (HY.adj_sub hy).ne (by rw [← hπ_eq, ← heq]), s, hs, rfl⟩, by rwa [hπ_eq]⟩
    rw [hset]; exact hπ_meas (hHY_borel s hs)

/-- If the standard Schreier graph on $F(2^{\mathbb{Z}^n})$ admits a Borel lining, then every free
Borel $\mathbb{Z}^n$-action on a standard Borel space admits a Borel lining. -/
theorem hasBorelLining_stdIntSchreierGraph_of_addFreePart
    {n : ℕ} {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    (hfree : IsFreeAction (Fin n → ℤ) X)
    (hlin : HasBorelLining (Fin n → ℤ) (_root_.Combinatorics.Grid.stdIntGenSet n)
      (_root_.Descriptive.addFreePart Bool (Fin n → ℤ))) :
    HasBorelLining (Fin n → ℤ) (_root_.Combinatorics.Grid.stdIntGenSet n) X := by
  obtain ⟨φ, hφ_meas, hφ_eq⟩ :=
    _root_.Descriptive.exists_measurable_equivariant_addFreePart_bool hfree
  exact hasBorelLining_schreierGraph_of_measurable_equivariant
    (_root_.Combinatorics.Grid.neg_stdIntGenSet n) hφ_meas
    (fun g x ↦ by rw [hφ_eq, _root_.Descriptive.vadd_addFreePart_eq_freeShift])
    (isFreeAction_addFreePart Bool (Fin n → ℤ)) hlin

end LiningPullback

section LiningWitnesses

open _root_.Combinatorics.Grid

/-- For any free $\mathbb{Z}^1$-action on a topological space, the full standard Schreier graph
`⊤` is a clopen lining. -/
theorem isClopenLining_top_stdIntSchreierGraph_one
    {X : Type*} [TopologicalSpace X] [AddAction (Fin 1 → ℤ) X]
    (hfree : IsFreeAction (Fin 1 → ℤ) X) :
    IsClopenLining (Fin 1 → ℤ) (stdIntGenSet 1)
      (⊤ : (schreierGraph (Fin 1 → ℤ) (stdIntGenSet 1) X).Subgraph) := by
  let G₁ := schreierGraph (Fin 1 → ℤ) (stdIntGenSet 1) X
  let e₀ : Fin 1 → ℤ := stdBasisVec 1 0
  have he₀_ne : e₀ ≠ 0 := stdBasisVec_ne_zero 0
  have he₀_mem : e₀ ∈ stdIntGenSet 1 := mem_stdIntGenSet_iff.mpr ⟨0, Or.inl rfl⟩
  have hnege₀_mem : -e₀ ∈ stdIntGenSet 1 := mem_stdIntGenSet_iff.mpr ⟨0, Or.inr rfl⟩
  have hS : -stdIntGenSet 1 = stdIntGenSet 1 := neg_stdIntGenSet 1
  have hadj_e₀ : ∀ x : X, G₁.Adj x (e₀ +ᵥ x) := fun x ↦ (schreierGraph_adj_of_neg_eq hS).mpr
    ⟨fun h ↦ he₀_ne (hfree.eq_zero_of_vadd_eq h.symm), e₀, he₀_mem, rfl⟩
  have hadj_nege₀ : ∀ x : X, G₁.Adj x ((-e₀) +ᵥ x) := fun x ↦ (schreierGraph_adj_of_neg_eq hS).mpr
    ⟨fun h ↦ he₀_ne (neg_eq_zero.mp (hfree.eq_zero_of_vadd_eq h.symm)), -e₀, hnege₀_mem, rfl⟩
  refine ⟨⟨⟨?_, fun x ↦ ⟨0, Set.mem_univ _⟩, ?_⟩, rfl⟩, ?_⟩
  · -- Step 1: Identify the `⊤`-neighborhood of `x` as the two-element set `{e₀ +ᵥ x, -e₀ +ᵥ x}`.
    intro x _
    have hnb : ((⊤ : G₁.Subgraph).neighborSet x) = {e₀ +ᵥ x, (-e₀) +ᵥ x} := by
      ext y
      simp only [_root_.SimpleGraph.Subgraph.mem_neighborSet, _root_.SimpleGraph.Subgraph.top_adj,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [show G₁.Adj x y ↔ _ from schreierGraph_adj_of_neg_eq hS]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, s, hs, rfl⟩
        obtain ⟨k, rfl | rfl⟩ := mem_stdIntGenSet_iff.mp hs
        · rw [Subsingleton.elim k 0]; exact Or.inl rfl
        · rw [Subsingleton.elim k 0]; exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨fun h ↦ he₀_ne (hfree.eq_zero_of_vadd_eq h.symm), e₀, he₀_mem, rfl⟩
        · exact ⟨fun h ↦ he₀_ne (neg_eq_zero.mp (hfree.eq_zero_of_vadd_eq h.symm)),
            -e₀, hnege₀_mem, rfl⟩
    rw [hnb, Set.encard_pair]
    intro hpair
    have h0 := congr_fun (hfree.vadd_left_injective x hpair) 0
    simp [e₀, stdBasisVec_self] at h0
  · -- Step 2: Connect any two points in the same `ℤ¹`-orbit by induction on the integer step.
    rintro u v ⟨g, hguv⟩
    have hg_eq : g = g 0 • e₀ := by
      ext j; rw [Subsingleton.elim j 0]; simp [e₀, stdBasisVec_self]
    have hreach : ∀ k : ℤ, (⊤ : G₁.Subgraph).coe.Reachable u ⟨(k • e₀) +ᵥ u.1, Set.mem_univ _⟩ := by
      intro k; induction k using Int.induction_on with
      | zero => rw [show (⟨((0 : ℤ) • e₀) +ᵥ u.1, Set.mem_univ _⟩ : (⊤ : G₁.Subgraph).verts) = u
          from Subtype.ext (by simp)]
      | succ m ih =>
        have hstep : (⊤ : G₁.Subgraph).coe.Adj ⟨((m : ℤ) • e₀) +ᵥ u.1, Set.mem_univ _⟩
            ⟨(((m : ℤ) + 1) • e₀) +ᵥ u.1, Set.mem_univ _⟩ := by
          change G₁.Adj _ _; rw [add_zsmul, one_zsmul, add_comm, add_vadd]; exact hadj_e₀ _
        exact ih.trans hstep.reachable
      | pred m ih =>
        have hstep : (⊤ : G₁.Subgraph).coe.Adj ⟨((-(m : ℤ)) • e₀) +ᵥ u.1, Set.mem_univ _⟩
            ⟨((-(m : ℤ) - 1) • e₀) +ᵥ u.1, Set.mem_univ _⟩ := by
          change G₁.Adj _ _; rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, add_comm, add_vadd]
          exact hadj_nege₀ _
        exact ih.trans hstep.reachable
    rw [show v = ⟨(g 0 • e₀) +ᵥ u.1, Set.mem_univ _⟩ from Subtype.ext (by rw [← hg_eq, hguv])]
    exact hreach (g 0)
  · -- Step 3: Show `{x | (⊤ : G₁.Subgraph).Adj x (s +ᵥ x)} = Set.univ` is clopen for each `s`.
    intro s hs
    have hset : {x : X | (⊤ : G₁.Subgraph).Adj x (s +ᵥ x)} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, _root_.SimpleGraph.Subgraph.top_adj, Set.mem_univ,
        iff_true]
      obtain ⟨k, rfl | rfl⟩ := mem_stdIntGenSet_iff.mp hs
      · rw [Subsingleton.elim k 0]; exact hadj_e₀ x
      · rw [Subsingleton.elim k 0]; exact hadj_nege₀ x
    rw [hset]; exact isClopen_univ

/-- The standard $\mathbb{Z}^1$-Schreier graph on $\mathbb{Z}^1$ admits a clopen lining. -/
theorem hasClopenLining_stdIntSchreierGraph_one :
    HasClopenLining (Fin 1 → ℤ) (stdIntGenSet 1) (Fin 1 → ℤ) :=
  ⟨⊤, isClopenLining_top_stdIntSchreierGraph_one (isFreeAction_self (Fin 1 → ℤ))⟩

/-- The standard $\mathbb{Z}^1$-Schreier graph on $\mathbb{Z}^1$ admits a Borel lining. -/
theorem hasBorelLining_stdIntSchreierGraph_one :
    HasBorelLining (Fin 1 → ℤ) (stdIntGenSet 1) (Fin 1 → ℤ) :=
  hasClopenLining_stdIntSchreierGraph_one.hasBorelLining

/-- The standard $\mathbb{Z}^0$-Schreier graph on $\mathbb{Z}^0$ has no Borel lining. -/
theorem not_hasBorelLining_stdIntSchreierGraph_zero :
    ¬ HasBorelLining (Fin 0 → ℤ) (stdIntGenSet 0) (Fin 0 → ℤ) := by
  rintro ⟨H, ⟨⟨hdeg, _, _⟩, huniv⟩, _⟩
  have h0 : (H.neighborSet (0 : Fin 0 → ℤ)).encard = 2 := hdeg 0 (huniv.symm ▸ Set.mem_univ 0)
  have hemp : H.neighborSet (0 : Fin 0 → ℤ) = ∅ := by
    ext y; simp only [_root_.SimpleGraph.Subgraph.mem_neighborSet, Set.mem_empty_iff_false,
      iff_false]
    exact fun hadj ↦ (H.adj_sub hadj).ne (Subsingleton.elim 0 y)
  rw [hemp, Set.encard_empty] at h0; norm_num at h0

end LiningWitnesses

end AddAction

end PaperLib
