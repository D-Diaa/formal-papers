module

public import PaperLib.Topology.Category.InverseLimit
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Cellular Graphs, Cellular Inverse Sequences, and Disjoint-Sum Semicontinuity

This module develops the basic infrastructure for cellular graphs, countable inverse sequences of
cellular graphs, closeness and Cauchy convergence of cells, and set-valued semicontinuity on
countable disconnected topological sums:

- `Topology.CellularGraph`, its iterated neighborhoods `ball`, `ballSet`, `ballTwo`, and
  `ballThree`, and canonical diagonal and complete cellular graphs (`CellularGraph.ofEq`,
  `CellularGraph.complete`).
- `Topology.CellularInverseSeq`, bridging directly to `Topology.InverseSeq` and
  `Topology.InverseLimit`, together with iterated relation-preserving bonding maps, the limit
  relation `CellularInverseSeq.limitRel`, cell closeness `CellularInverseSeq.CloseCells`, Cauchy
  sequences of cells `CellularInverseSeq.IsCauchyCellSeq`, convergence
  `CellularInverseSeq.ConvergesToThread`, and completeness `CellularInverseSeq.IsCompleteCellSeq`,
  plus concrete complete and incomplete nontrivial witnesses.
- `Topology.lowerHemicontinuous_sigma_iff`, `Topology.upperHemicontinuous_sigma_iff`, and
  `Topology.UpperHemicontinuous.isOpen_levelSlice_subset`: characterizations of lower and upper
  hemicontinuity for set-valued maps between countable topological disjoint sums `Σ n, α n` and
  `Σ k, β k`, together with a negative witness showing that single-summand upper semicontinuity is
  strictly weaker than full upper hemicontinuity.

## Main declarations

* `Topology.CellularGraph`, `Topology.CellularGraph.ball`, `Topology.CellularGraph.ballSet`,
  `Topology.CellularGraph.ballTwo`, `Topology.CellularGraph.ballThree`.
* `Topology.CellularInverseSeq`, `Topology.CellularInverseSeq.toInverseSeq`,
  `Topology.CellularInverseSeq.limitRel`, `Topology.CellularInverseSeq.CloseCells`,
  `Topology.CellularInverseSeq.IsCauchyCellSeq`, `Topology.CellularInverseSeq.ConvergesToThread`,
  `Topology.CellularInverseSeq.IsCompleteCellSeq`.
* `Topology.lowerHemicontinuous_sigma_iff`, `Topology.upperHemicontinuous_sigma_iff`,
  `Topology.UpperHemicontinuous.isOpen_levelSlice_subset`,
  `Topology.exists_singleSummandUpper_not_upperHemicontinuous`.
-/

@[expose] public section

open Filter Set

namespace Topology

universe u v

section CellularGraph

/-- A cellular graph `(G, r)`: a nonempty topological space equipped with a reflexive, symmetric
adjacency relation `rel`. -/
structure CellularGraph : Type (u + 1) where
  /-- Underlying type of cells or vertices. -/
  carrier : Type u
  /-- Topology on the underlying space. -/
  [topology : TopologicalSpace carrier]
  /-- Nonemptiness of the underlying space. -/
  [nonempty : Nonempty carrier]
  /-- Adjacency relation on `carrier`. -/
  rel : carrier → carrier → Prop
  /-- Reflexivity of `rel`. -/
  refl : ∀ x : carrier, rel x x
  /-- Symmetry of `rel`. -/
  symm : ∀ ⦃x y : carrier⦄, rel x y → rel y x

namespace CellularGraph

instance instCoeSort : CoeSort CellularGraph.{u} (Type u) :=
  ⟨CellularGraph.carrier⟩

attribute [instance] topology nonempty

/-- Diagonal cellular graph `(X, Δ_X)` on any nonempty topological space `X`. -/
def ofEq (X : Type u) [TopologicalSpace X] [Nonempty X] : CellularGraph.{u} where
  carrier := X
  rel x y := x = y
  refl _ := rfl
  symm _ _ h := h.symm

/-- Complete (simplex) cellular graph `(X, X × X)` on any nonempty topological space `X`. -/
def complete (X : Type u) [TopologicalSpace X] [Nonempty X] : CellularGraph.{u} where
  carrier := X
  rel _ _ := True
  refl _ := trivial
  symm _ _ _ := trivial

/-- `Topology.CellularGraph` is nontrivial in every universe `u`, witnessed by the diagonal and
complete cellular graphs on `ULift.{u} Bool`. -/
instance instNontrivial : Nontrivial CellularGraph.{u} := by
  refine ⟨ofEq (ULift.{u} Bool), complete (ULift.{u} Bool), fun h ↦ ?_⟩
  let hasNonEdge : CellularGraph.{u} → Prop := fun G ↦ ∃ x y : G.carrier, ¬ G.rel x y
  have h1 : hasNonEdge (ofEq (ULift.{u} Bool)) :=
    ⟨⟨true⟩, ⟨false⟩, fun heq ↦ Bool.noConfusion (congrArg ULift.down heq)⟩
  rw [h] at h1
  rcases h1 with ⟨_, _, hne⟩
  exact hne trivial

/-- Unit neighborhood $B(u, r) = \{v \in G \mid (u, v) \in r\}$ of a point `u` in a cellular
graph `G`. -/
def ball (G : CellularGraph.{u}) (u : G) : Set G :=
  {v : G | G.rel u v}

/-- Definitional unfolding of `Topology.CellularGraph.ball`. -/
lemma ball_def (G : CellularGraph.{u}) (u : G) : G.ball u = {v : G | G.rel u v} := rfl

/-- Membership characterization for `Topology.CellularGraph.ball`. -/
@[simp, grind =]
lemma mem_ball_iff {G : CellularGraph.{u}} {u v : G} : v ∈ G.ball u ↔ G.rel u v :=
  Iff.rfl

/-- Every vertex is adjacent to itself under `G.rel`. -/
@[simp]
lemma rel_self (G : CellularGraph.{u}) (u : G) : G.rel u u :=
  G.refl u

/-- Every point lies in its own unit neighborhood `G.ball u`. -/
lemma mem_ball_self (G : CellularGraph.{u}) (u : G) : u ∈ G.ball u :=
  G.refl u

/-- Symmetry of membership in unit neighborhoods. -/
lemma mem_ball_comm {G : CellularGraph.{u}} {u v : G} : v ∈ G.ball u ↔ u ∈ G.ball v :=
  ⟨fun h ↦ G.symm h, fun h ↦ G.symm h⟩

/-- Neighborhood $B(A, r) = \bigcup_{a \in A} B(a, r)$ of a subset `A` in a cellular graph `G`. -/
def ballSet (G : CellularGraph.{u}) (A : Set G) : Set G :=
  ⋃ a ∈ A, G.ball a

/-- Definitional unfolding of `Topology.CellularGraph.ballSet`. -/
lemma ballSet_def (G : CellularGraph.{u}) (A : Set G) :
    G.ballSet A = ⋃ a ∈ A, G.ball a := rfl

/-- Membership characterization for `Topology.CellularGraph.ballSet`. -/
@[simp, grind =]
lemma mem_ballSet_iff {G : CellularGraph.{u}} {A : Set G} {v : G} :
    v ∈ G.ballSet A ↔ ∃ a ∈ A, G.rel a v := by
  simp [ballSet]

/-- Every subset `A` is contained in its neighborhood `G.ballSet A`. -/
lemma subset_ballSet (G : CellularGraph.{u}) (A : Set G) : A ⊆ G.ballSet A :=
  fun a ha ↦ mem_ballSet_iff.mpr ⟨a, ha, G.refl a⟩

/-- Monotonicity of `Topology.CellularGraph.ballSet`. -/
lemma ballSet_mono {G : CellularGraph.{u}} {A B : Set G} (h : A ⊆ B) :
    G.ballSet A ⊆ G.ballSet B := by
  intro v hv
  rcases mem_ballSet_iff.mp hv with ⟨a, ha, hav⟩
  exact mem_ballSet_iff.mpr ⟨a, h ha, hav⟩

/-- Neighborhood $B(u, 2r) = B(B(u, r), r)$ of radius $2r$ around `u`. -/
def ballTwo (G : CellularGraph.{u}) (u : G) : Set G :=
  G.ballSet (G.ball u)

/-- Definitional unfolding of `Topology.CellularGraph.ballTwo`. -/
lemma ballTwo_def (G : CellularGraph.{u}) (u : G) :
    G.ballTwo u = G.ballSet (G.ball u) := rfl

/-- Membership characterization for `Topology.CellularGraph.ballTwo`. -/
@[simp, grind =]
lemma mem_ballTwo_iff {G : CellularGraph.{u}} {u v : G} :
    v ∈ G.ballTwo u ↔ ∃ b, G.rel u b ∧ G.rel b v := by
  simp [ballTwo]

/-- Neighborhood $B(u, 3r) = B(B(u, 2r), r)$ of radius $3r$ around `u`. -/
def ballThree (G : CellularGraph.{u}) (u : G) : Set G :=
  G.ballSet (G.ballTwo u)

/-- Definitional unfolding of `Topology.CellularGraph.ballThree`. -/
lemma ballThree_def (G : CellularGraph.{u}) (u : G) :
    G.ballThree u = G.ballSet (G.ballTwo u) := rfl

/-- Membership characterization for `Topology.CellularGraph.ballThree`. -/
@[simp, grind =]
lemma mem_ballThree_iff {G : CellularGraph.{u}} {u v : G} :
    v ∈ G.ballThree u ↔ ∃ b, v ∈ G.ball b ∧ b ∈ G.ballTwo u := by
  simp [ballThree, and_comm]

/-- Inclusion $B(u, r) \subseteq B(u, 2r)$. -/
lemma ball_subset_ballTwo (G : CellularGraph.{u}) (u : G) : G.ball u ⊆ G.ballTwo u :=
  G.subset_ballSet (G.ball u)

/-- Inclusion $B(u, 2r) \subseteq B(u, 3r)$. -/
lemma ballTwo_subset_ballThree (G : CellularGraph.{u}) (u : G) :
    G.ballTwo u ⊆ G.ballThree u :=
  G.subset_ballSet (G.ballTwo u)

@[simp, grind =]
lemma ball_ofEq {X : Type u} [TopologicalSpace X] [Nonempty X] (u : X) :
    (ofEq X).ball u = {u} := by
  ext v
  change u = v ↔ v = u
  exact eq_comm

@[simp, grind =]
lemma ball_complete {X : Type u} [TopologicalSpace X] [Nonempty X] (u : X) :
    (complete X).ball u = Set.univ := by
  ext v
  simp [ball, complete]

end CellularGraph

end CellularGraph

section CellularInverseSeq

/-- A countable inverse sequence of cellular graphs `{(G_n, r_n), g_n^{n+1}}_{n ∈ ℕ}` with
continuous, relation-preserving single-step bonding maps. -/
structure CellularInverseSeq : Type (u + 1) where
  /-- Level cellular graphs `(G_n, r_n)`. -/
  graph : ℕ → CellularGraph.{u}
  /-- Single-step bonding maps `g_n^{n+1} : G_{n+1} → G_n`. -/
  bond : ∀ n : ℕ, graph (n + 1) → graph n
  /-- Continuity of each single-step bonding map. -/
  continuous_bond : ∀ n : ℕ, Continuous (bond n)
  /-- Each single-step bonding map sends `r_{n+1}`-edges to `r_n`-edges. -/
  map_rel_bond : ∀ (n : ℕ) {x y : graph (n + 1)},
    (graph (n + 1)).rel x y → (graph n).rel (bond n x) (bond n y)

namespace CellularInverseSeq

/-- The underlying `Topology.InverseSeq` of a `CellularInverseSeq`. -/
def toInverseSeq (C : CellularInverseSeq.{u}) : InverseSeq.{u} where
  obj n := C.graph n
  bond := C.bond

/-- Definitional unfolding of `Topology.CellularInverseSeq.toInverseSeq`. -/
lemma toInverseSeq_def (C : CellularInverseSeq.{u}) :
    C.toInverseSeq = ⟨fun n ↦ C.graph n, C.bond⟩ := rfl

@[simp, grind =]
lemma toInverseSeq_obj (C : CellularInverseSeq.{u}) (n : ℕ) :
    C.toInverseSeq.obj n = C.graph n := rfl

@[simp, grind =]
lemma toInverseSeq_bond (C : CellularInverseSeq.{u}) (n : ℕ) :
    C.toInverseSeq.bond n = C.bond n := rfl

/-- The constant cellular inverse sequence `(G, id_G)_{n ∈ ℕ}` associated to a cellular graph
`G`. -/
def const (G : CellularGraph.{u}) : CellularInverseSeq.{u} where
  graph _ := G
  bond _ := id
  continuous_bond _ := continuous_id
  map_rel_bond _ _ _ h := h

/-- `Topology.CellularInverseSeq` is nontrivial in every universe `u`. -/
instance instNontrivial : Nontrivial CellularInverseSeq.{u} := by
  refine ⟨const (CellularGraph.ofEq (ULift.{u} Bool)),
    const (CellularGraph.complete (ULift.{u} Bool)), fun h ↦ ?_⟩
  let hasNonEdge0 : CellularInverseSeq.{u} → Prop :=
    fun C ↦ ∃ x y : (C.graph 0).carrier, ¬ (C.graph 0).rel x y
  have h1 : hasNonEdge0 (const (CellularGraph.ofEq (ULift.{u} Bool))) :=
    ⟨⟨true⟩, ⟨false⟩, fun heq ↦ Bool.noConfusion (congrArg ULift.down heq)⟩
  rw [h] at h1
  rcases h1 with ⟨_, _, hne⟩
  exact hne trivial

/-- Iterated multi-step bonding map `g_n^m : G_m → G_n` (`n ≤ m`), delegating to
`Topology.InverseSeq.bondingMap`. -/
def bondingMap (C : CellularInverseSeq.{u}) (n m : ℕ) (h : n ≤ m) :
    C.graph m → C.graph n :=
  C.toInverseSeq.bondingMap n m h

/-- Definitional unfolding of `Topology.CellularInverseSeq.bondingMap`. -/
lemma bondingMap_def (C : CellularInverseSeq.{u}) (n m : ℕ) (h : n ≤ m) :
    C.bondingMap n m h = C.toInverseSeq.bondingMap n m h := rfl

@[simp, grind =]
lemma bondingMap_self (C : CellularInverseSeq.{u}) (n : ℕ) :
    C.bondingMap n n (le_refl n) = id :=
  C.toInverseSeq.bondingMap_self n

@[simp, grind =]
lemma bondingMap_succ_right (C : CellularInverseSeq.{u}) {n m : ℕ} (h : n ≤ m)
    (x : C.graph (m + 1)) :
    C.bondingMap n (m + 1) (Nat.le_succ_of_le h) x = C.bondingMap n m h (C.bond m x) :=
  C.toInverseSeq.bondingMap_succ_right h x

lemma bondingMap_succ (C : CellularInverseSeq.{u}) (n : ℕ) (x : C.graph (n + 1)) :
    C.bondingMap n (n + 1) (Nat.le_succ n) x = C.bond n x :=
  C.toInverseSeq.bondingMap_succ n x

@[simp, grind =]
lemma bondingMap_comp (C : CellularInverseSeq.{u}) {n k m : ℕ} (h₁ : n ≤ k) (h₂ : k ≤ m)
    (x : C.graph m) :
    C.bondingMap n k h₁ (C.bondingMap k m h₂ x) = C.bondingMap n m (le_trans h₁ h₂) x :=
  C.toInverseSeq.bondingMap_comp h₁ h₂ x

/-- Continuity of every multi-step bonding map `g_n^m` (`n ≤ m`). -/
lemma continuous_bondingMap (C : CellularInverseSeq.{u}) {n m : ℕ} (h : n ≤ m) :
    Continuous (C.bondingMap n m h) := by
  let _ : ∀ k : ℕ, TopologicalSpace (C.toInverseSeq.obj k) := fun k ↦ (C.graph k).topology
  exact C.toInverseSeq.continuous_bondingMap C.continuous_bond h

/-- Every multi-step bonding map `g_n^m` (`n ≤ m`) preserves the cellular relations. -/
lemma map_rel_bondingMap (C : CellularInverseSeq.{u}) {n m : ℕ} (h : n ≤ m)
    {x y : C.graph m} (hxy : (C.graph m).rel x y) :
    (C.graph n).rel (C.bondingMap n m h x) (C.bondingMap n m h y) := by
  induction h with
  | refl => simpa using hxy
  | @step k hnk ih =>
    rw [C.bondingMap_succ_right hnk x, C.bondingMap_succ_right hnk y]
    exact ih (C.map_rel_bond k hxy)

/-- The coordinatewise limit relation `r = {(x̄, ȳ) ∈ G_∞ × G_∞ | ∀ n, (x_n, y_n) ∈ r_n}` on
`InverseLimit C.toInverseSeq`. -/
def limitRel (C : CellularInverseSeq.{u}) (x y : InverseLimit C.toInverseSeq) : Prop :=
  ∀ n : ℕ, (C.graph n).rel (x n) (y n)

/-- Definitional unfolding of `Topology.CellularInverseSeq.limitRel`. -/
lemma limitRel_def (C : CellularInverseSeq.{u}) (x y : InverseLimit C.toInverseSeq) :
    C.limitRel x y = (∀ n : ℕ, (C.graph n).rel (x n) (y n)) := rfl

@[simp, grind =]
lemma limitRel_iff (C : CellularInverseSeq.{u}) {x y : InverseLimit C.toInverseSeq} :
    C.limitRel x y ↔ ∀ n : ℕ, (C.graph n).rel (x n) (y n) := Iff.rfl

/-- Reflexivity of `Topology.CellularInverseSeq.limitRel`. -/
lemma limitRel_refl (C : CellularInverseSeq.{u}) (x : InverseLimit C.toInverseSeq) :
    C.limitRel x x :=
  fun n ↦ (C.graph n).refl (x n)

/-- Symmetry of `Topology.CellularInverseSeq.limitRel`. -/
lemma limitRel_symm (C : CellularInverseSeq.{u}) {x y : InverseLimit C.toInverseSeq}
    (h : C.limitRel x y) : C.limitRel y x :=
  fun n ↦ (C.graph n).symm (h n)

/-- Closeness of two cells `a ∈ G_m` and `b ∈ G_n`: `(g_k^m a, g_k^n b) ∈ r_k` for
`k = min m n`. -/
def CloseCells (C : CellularInverseSeq.{u}) {m n : ℕ} (a : C.graph m) (b : C.graph n) : Prop :=
  (C.graph (min m n)).rel
    (C.bondingMap (min m n) m (min_le_left m n) a)
    (C.bondingMap (min m n) n (min_le_right m n) b)

/-- Definitional unfolding of `Topology.CellularInverseSeq.CloseCells`. -/
lemma closeCells_def (C : CellularInverseSeq.{u}) {m n : ℕ} (a : C.graph m) (b : C.graph n) :
    C.CloseCells a b =
      (C.graph (min m n)).rel
        (C.bondingMap (min m n) m (min_le_left m n) a)
        (C.bondingMap (min m n) n (min_le_right m n) b) := rfl

private lemma closeCells_iff_of_min_eq (C : CellularInverseSeq.{u}) {m n k : ℕ}
    (hk : min m n = k) (a : C.graph m) (b : C.graph n) :
    C.CloseCells a b ↔
      (C.graph k).rel
        (C.bondingMap k m (hk ▸ min_le_left m n) a)
        (C.bondingMap k n (hk ▸ min_le_right m n) b) := by
  subst hk
  rfl

/-- Closeness at equal indices reduces to the level relation `r_n`. -/
@[simp, grind =]
lemma closeCells_same_iff (C : CellularInverseSeq.{u}) {n : ℕ} (a b : C.graph n) :
    C.CloseCells a b ↔ (C.graph n).rel a b := by
  rw [C.closeCells_iff_of_min_eq (min_self n) a b, bondingMap_self]
  rfl

/-- Closeness characterization when `m ≤ n`. -/
lemma closeCells_iff_of_le (C : CellularInverseSeq.{u}) {m n : ℕ} (h : m ≤ n)
    (a : C.graph m) (b : C.graph n) :
    C.CloseCells a b ↔ (C.graph m).rel a (C.bondingMap m n h b) := by
  rw [C.closeCells_iff_of_min_eq (min_eq_left h) a b, bondingMap_self, id_eq]

/-- Closeness characterization when `n ≤ m`. -/
lemma closeCells_iff_of_ge (C : CellularInverseSeq.{u}) {m n : ℕ} (h : n ≤ m)
    (a : C.graph m) (b : C.graph n) :
    C.CloseCells a b ↔ (C.graph n).rel (C.bondingMap n m h a) b := by
  rw [C.closeCells_iff_of_min_eq (min_eq_right h) a b, bondingMap_self, id_eq]

/-- Symmetry of `Topology.CellularInverseSeq.CloseCells`. -/
lemma closeCells_symm (C : CellularInverseSeq.{u}) {m n : ℕ} {a : C.graph m} {b : C.graph n}
    (h : C.CloseCells a b) : C.CloseCells b a := by
  by_cases hmn : m ≤ n
  · rw [C.closeCells_iff_of_ge hmn]
    rw [C.closeCells_iff_of_le hmn] at h
    exact (C.graph m).symm h
  · have hnm : n ≤ m := Nat.le_of_not_le hmn
    rw [C.closeCells_iff_of_le hnm]
    rw [C.closeCells_iff_of_ge hnm] at h
    exact (C.graph n).symm h

/-- Any two coordinates of the same thread `x ∈ InverseLimit C.toInverseSeq` are close. -/
lemma closeCells_thread (C : CellularInverseSeq.{u}) (x : InverseLimit C.toInverseSeq)
    (m n : ℕ) : C.CloseCells (x m) (x n) := by
  dsimp [CloseCells]
  rw [C.bondingMap_def, C.bondingMap_def]
  rw [InverseLimit.bondingMap_proj x (min_le_left m n),
    InverseLimit.bondingMap_proj x (min_le_right m n)]
  exact (C.graph (min m n)).refl _

/-- If `a ∈ G_m` is related to `x m`, then `a` is close to `x n` for every `n`. -/
lemma closeCells_of_rel_thread (C : CellularInverseSeq.{u}) (x : InverseLimit C.toInverseSeq)
    {m : ℕ} {a : C.graph m} (ha : (C.graph m).rel a (x m)) (n : ℕ) :
    C.CloseCells a (x n) := by
  dsimp [CloseCells]
  rw [C.bondingMap_def, C.bondingMap_def, InverseLimit.bondingMap_proj x (min_le_right m n)]
  have hrel := C.map_rel_bondingMap (min_le_left m n) ha
  rwa [C.bondingMap_def, InverseLimit.bondingMap_proj x (min_le_left m n)] at hrel

/-- A sequence of cells `u : ℕ → Σ n, C.graph n` is a Cauchy sequence if its degrees tend to `∞`
and `u m` and `u n` are close for all sufficiently large `m, n`. -/
def IsCauchyCellSeq (C : CellularInverseSeq.{u}) (u : ℕ → Σ n, C.graph n) : Prop :=
  Tendsto (fun j ↦ (u j).1) atTop atTop ∧
    ∃ N : ℕ, ∀ m n : ℕ, N < m → N < n → C.CloseCells (u m).2 (u n).2

/-- Definitional unfolding of `Topology.CellularInverseSeq.IsCauchyCellSeq`. -/
lemma isCauchyCellSeq_def (C : CellularInverseSeq.{u}) (u : ℕ → Σ n, C.graph n) :
    C.IsCauchyCellSeq u =
      (Tendsto (fun j ↦ (u j).1) atTop atTop ∧
        ∃ N : ℕ, ∀ m n : ℕ, N < m → N < n → C.CloseCells (u m).2 (u n).2) := rfl

/-- Every thread `x ∈ InverseLimit C.toInverseSeq` induces a canonical Cauchy sequence of cells
`j ↦ ⟨j, x j⟩`. -/
lemma isCauchyCellSeq_thread (C : CellularInverseSeq.{u}) (x : InverseLimit C.toInverseSeq) :
    C.IsCauchyCellSeq (fun j ↦ ⟨j, x j⟩) :=
  ⟨tendsto_id, 0, fun m n _ _ ↦ C.closeCells_thread x m n⟩

/-- A sequence of cells `u : ℕ → Σ n, C.graph n` converges to a thread `x` if its degrees tend to
`∞` and `x i` is close to `u j` for all sufficiently large `i, j`. -/
def ConvergesToThread (C : CellularInverseSeq.{u}) (u : ℕ → Σ n, C.graph n)
    (x : InverseLimit C.toInverseSeq) : Prop :=
  Tendsto (fun j ↦ (u j).1) atTop atTop ∧
    ∃ N : ℕ, ∀ i j : ℕ, N < i → N < j → C.CloseCells (x i) (u j).2

/-- Definitional unfolding of `Topology.CellularInverseSeq.ConvergesToThread`. -/
lemma convergesToThread_def (C : CellularInverseSeq.{u}) (u : ℕ → Σ n, C.graph n)
    (x : InverseLimit C.toInverseSeq) :
    C.ConvergesToThread u x =
      (Tendsto (fun j ↦ (u j).1) atTop atTop ∧
        ∃ N : ℕ, ∀ i j : ℕ, N < i → N < j → C.CloseCells (x i) (u j).2) := rfl

/-- Completeness of a cellular inverse sequence: every Cauchy sequence of cells converges to some
thread in `InverseLimit C.toInverseSeq`. -/
def IsCompleteCellSeq (C : CellularInverseSeq.{u}) : Prop :=
  ∀ u : ℕ → Σ n, C.graph n, C.IsCauchyCellSeq u →
    ∃ x : InverseLimit C.toInverseSeq, C.ConvergesToThread u x

/-- Definitional unfolding of `Topology.CellularInverseSeq.IsCompleteCellSeq`. -/
lemma isCompleteCellSeq_def (C : CellularInverseSeq.{u}) :
    C.IsCompleteCellSeq =
      (∀ u : ℕ → Σ n, C.graph n, C.IsCauchyCellSeq u →
        ∃ x : InverseLimit C.toInverseSeq, C.ConvergesToThread u x) := rfl

/-- The constant complete cellular inverse sequence on `Bool` is complete. -/
theorem isCompleteCellSeq_const_complete_bool :
    (const (CellularGraph.complete Bool)).IsCompleteCellSeq := by
  intro u hu
  refine ⟨⟨fun _ ↦ true, fun _ ↦ rfl⟩, hu.1, 0, fun i j _ _ ↦ ?_⟩
  dsimp [CloseCells]
  trivial

/-- An incomplete cellular inverse sequence on the tail subsets `{m : ℕ // n ≤ m}` with complete
level graphs and inclusion bonding maps: its inverse limit is empty, while `j ↦ ⟨j, ⟨j, le_rfl⟩⟩`
is a Cauchy sequence of cells. -/
theorem exists_nontrivial_not_isCompleteCellSeq :
    ∃ C : CellularInverseSeq.{0}, ¬ C.IsCompleteCellSeq := by
  let G : ℕ → CellularGraph.{0} := fun n ↦
    let _ : TopologicalSpace {m : ℕ // n ≤ m} := ⊥
    let _ : Nonempty {m : ℕ // n ≤ m} := ⟨⟨n, le_rfl⟩⟩
    CellularGraph.complete {m : ℕ // n ≤ m}
  let C : CellularInverseSeq.{0} :=
    { graph := G
      bond := fun n x ↦ ⟨x.1, Nat.le_of_succ_le x.2⟩
      continuous_bond := fun _ ↦ continuous_bot
      map_rel_bond := fun _ _ _ _ ↦ trivial }
  refine ⟨C, fun hcomp ↦ ?_⟩
  let u : ℕ → Σ n, C.graph n := fun j ↦ ⟨j, ⟨j, le_rfl⟩⟩
  have hu : C.IsCauchyCellSeq u :=
    ⟨tendsto_id, 0, fun m n _ _ ↦ by dsimp [CloseCells]; trivial⟩
  obtain ⟨x, _⟩ := hcomp u hu
  have hle : ∀ k : ℕ, (x k).1 = (x 0).1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hbond := congrArg Subtype.val (InverseLimit.bond_proj x k)
      change (x (k + 1)).1 = (x k).1 at hbond
      exact hbond.trans ih
  have hge : (x 0).1 + 1 ≤ (x ((x 0).1 + 1)).1 := (x ((x 0).1 + 1)).2
  rw [hle ((x 0).1 + 1)] at hge
  omega

end CellularInverseSeq

end CellularInverseSeq

section SigmaHemicontinuity

/-- A set-valued map `f : (Σ n, α n) → Set (Σ k, β k)` between countable disjoint sums is lower
hemicontinuous (`LowerHemicontinuous f`) if and only if for every index `k` and every open subset
`W ⊆ β k`, the set `{x | (f x ∩ (Sigma.mk k '' W)).Nonempty}` is open in `Σ n, α n`. -/
theorem lowerHemicontinuous_sigma_iff {α : ℕ → Type u} {β : ℕ → Type v}
    [∀ n, TopologicalSpace (α n)] [∀ k, TopologicalSpace (β k)]
    (f : (Σ n, α n) → Set (Σ k, β k)) :
    LowerHemicontinuous f ↔
      ∀ (k : ℕ) (W : Set (β k)), IsOpen W →
        IsOpen {x : Σ n, α n | (f x ∩ (Sigma.mk k '' W)).Nonempty} := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  refine ⟨fun h k W hW ↦ h (Sigma.mk k '' W) (isOpenMap_sigmaMk W hW), fun h U hU ↦ ?_⟩
  have heq : {x : Σ n, α n | (f x ∩ U).Nonempty} =
      ⋃ k : ℕ, {x : Σ n, α n | (f x ∩ (Sigma.mk k '' (Sigma.mk k ⁻¹' U))).Nonempty} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.Nonempty, Set.mem_inter_iff, Set.mem_image,
      Set.mem_preimage]
    constructor
    · rintro ⟨⟨k, y⟩, hyf, hyU⟩
      exact ⟨k, ⟨k, y⟩, hyf, y, hyU, rfl⟩
    · rintro ⟨k, z, hzf, y, hyU, rfl⟩
      exact ⟨⟨k, y⟩, hzf, hyU⟩
  rw [heq]
  exact isOpen_iUnion fun k ↦ h k (Sigma.mk k ⁻¹' U) (isOpen_sigma_iff.mp hU k)

/-- A set-valued map `f : (Σ n, α n) → Set (Σ k, β k)` between countable disjoint sums is upper
hemicontinuous (`UpperHemicontinuous f`) if and only if `{x | f x ⊆ ⋃ k, Sigma.mk k '' W k}` is
open for every family of open subsets `W k ⊆ β k`. -/
theorem upperHemicontinuous_sigma_iff {α : ℕ → Type u} {β : ℕ → Type v}
    [∀ n, TopologicalSpace (α n)] [∀ k, TopologicalSpace (β k)]
    (f : (Σ n, α n) → Set (Σ k, β k)) :
    UpperHemicontinuous f ↔
      ∀ W : ∀ k : ℕ, Set (β k), (∀ k, IsOpen (W k)) →
        IsOpen {x : Σ n, α n | f x ⊆ ⋃ k : ℕ, Sigma.mk k '' W k} := by
  rw [upperHemicontinuous_iff_isOpen_preimage_Iic]
  refine ⟨fun h W hW ↦ ?_, fun h U hU ↦ ?_⟩
  · have hUo : IsOpen (⋃ k : ℕ, Sigma.mk k '' W k) :=
      isOpen_iUnion fun k ↦ isOpenMap_sigmaMk (W k) (hW k)
    simpa [Set.preimage, Set.Iic] using h _ hUo
  · have hUeq : U = ⋃ k : ℕ, Sigma.mk k '' (Sigma.mk k ⁻¹' U) := by
      ext ⟨k, y⟩
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
      refine ⟨fun hy ↦ ⟨k, y, hy, rfl⟩, ?_⟩
      rintro ⟨i, x, hx, hix⟩
      cases hix
      exact hx
    have hopen := h (fun k ↦ Sigma.mk k ⁻¹' U) fun k ↦ isOpen_sigma_iff.mp hU k
    rw [← hUeq] at hopen
    simpa [Set.preimage, Set.Iic] using hopen

/-- If `f : (Σ n, α n) → Set (Σ k, β k)` is upper hemicontinuous, then for every `k` and every
open set `W ⊆ β k`, the level-slice upper preimage `{x | Sigma.mk k ⁻¹' f x ⊆ W}` is open in
`Σ n, α n`. -/
theorem UpperHemicontinuous.isOpen_levelSlice_subset {α : ℕ → Type u} {β : ℕ → Type v}
    [∀ n, TopologicalSpace (α n)] [∀ k, TopologicalSpace (β k)]
    {f : (Σ n, α n) → Set (Σ k, β k)} (hf : UpperHemicontinuous f)
    (k : ℕ) {W : Set (β k)} (hW : IsOpen W) :
    IsOpen {x : Σ n, α n | Sigma.mk k ⁻¹' f x ⊆ W} := by
  classical
  let Wfam : ∀ m : ℕ, Set (β m) := fun m ↦ if h : m = k then h ▸ W else Set.univ
  have hWfam : ∀ m, IsOpen (Wfam m) := fun m ↦ by
    by_cases hm : m = k
    · subst hm
      simpa [Wfam] using hW
    · simp [Wfam, hm]
  have heq : {x : Σ n, α n | Sigma.mk k ⁻¹' f x ⊆ W} =
      {x : Σ n, α n | f x ⊆ ⋃ m : ℕ, Sigma.mk m '' Wfam m} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.subset_def, Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro h ⟨m, y⟩ hyf
      by_cases hm : m = k
      · subst hm
        exact ⟨m, y, by simpa [Wfam] using h y hyf, rfl⟩
      · exact ⟨m, y, by simp [Wfam, hm], rfl⟩
    · intro h y hyf
      rcases h ⟨k, y⟩ hyf with ⟨m, z, hzW, hmk⟩
      cases hmk
      simpa [Wfam] using hzW
  rw [heq]
  exact (upperHemicontinuous_sigma_iff f).mp hf Wfam hWfam

/-- A step correspondence from `Σ n : ℕ, ℝ` to `Set (Σ k : ℕ, ℝ)` whose values always intersect
both summand `0` and summand `1`, jumping from `0` to `1` on `(0, ∞)` in summand `0`. -/
noncomputable def sigmaStepMap (x : Σ _n : ℕ, ℝ) : Set (Σ _k : ℕ, ℝ) :=
  {⟨0, if x.2 ≤ 0 then 0 else 1⟩, ⟨1, 0⟩}

/-- Definitional unfolding of `Topology.sigmaStepMap`. -/
lemma sigmaStepMap_def (x : Σ _n : ℕ, ℝ) :
    sigmaStepMap x = {⟨0, if x.2 ≤ 0 then 0 else 1⟩, ⟨1, 0⟩} := rfl

/-- The single-summand upper condition `∀ k W, IsOpen W → IsOpen {x | f x ⊆ Sigma.mk k '' W}` is
strictly weaker than `UpperHemicontinuous`: `Topology.sigmaStepMap` satisfies the single-summand
condition vacuously while failing `UpperHemicontinuous`. -/
theorem exists_singleSummandUpper_not_upperHemicontinuous :
    ∃ (f : (Σ _n : ℕ, ℝ) → Set (Σ _k : ℕ, ℝ)),
      (∀ (k : ℕ) (W : Set ℝ), IsOpen W → IsOpen {x | f x ⊆ Sigma.mk k '' W}) ∧
      ¬ UpperHemicontinuous f := by
  refine ⟨sigmaStepMap, fun k W _ ↦ ?_, fun hf ↦ ?_⟩
  · have hemp : {x : Σ _n : ℕ, ℝ | sigmaStepMap x ⊆ Sigma.mk k '' W} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.subset_def,
        sigmaStepMap]
      intro hsub
      rcases hsub ⟨0, _⟩ (Set.mem_insert _ _) with ⟨_, _, h0⟩
      rcases hsub ⟨1, 0⟩ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) with ⟨_, _, h1⟩
      have h0k : 0 = k := (Sigma.mk.inj_iff.mp h0).1.symm
      have h1k : 1 = k := (Sigma.mk.inj_iff.mp h1).1.symm
      omega
    rw [hemp]
    exact isOpen_empty
  · have hopen : IsOpen {x : Σ _n : ℕ, ℝ | Sigma.mk 0 ⁻¹' sigmaStepMap x ⊆ Set.Ioo (-1 : ℝ) 1} :=
      UpperHemicontinuous.isOpen_levelSlice_subset hf 0 isOpen_Ioo
    have hopen0 : IsOpen {t : ℝ | Sigma.mk 0 ⁻¹' sigmaStepMap ⟨0, t⟩ ⊆ Set.Ioo (-1 : ℝ) 1} :=
      isOpen_sigma_iff.mp hopen 0
    have heq : {t : ℝ | Sigma.mk 0 ⁻¹' sigmaStepMap ⟨0, t⟩ ⊆ Set.Ioo (-1 : ℝ) 1} =
        Set.Iic (0 : ℝ) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, Set.subset_def, Set.mem_preimage, sigmaStepMap,
        Set.mem_insert_iff, Set.mem_singleton_iff, Sigma.mk.inj_iff, heq_eq_eq, true_and]
      constructor
      · intro h
        by_contra ht
        have h1 := h 1 (Or.inl (by simp [ht]))
        linarith [h1.2]
      · intro ht y hy
        rcases hy with hy0 | hfalse
        · simp only [ht, ↓reduceIte] at hy0
          subst hy0
          constructor <;> norm_num
        · exact absurd hfalse.1 (by decide)
    rw [heq] at hopen0
    rcases Metric.isOpen_iff.mp hopen0 0 (Set.mem_Iic.mpr le_rfl) with ⟨ε, hε, hball⟩
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hle : ε / 2 ≤ 0 := hball hmem
    linarith

end SigmaHemicontinuity

end Topology
