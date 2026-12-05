module

public import PaperLib.Combinatorics.GraphMinor.CylindricalMesh
public import PaperLib.Combinatorics.GraphMinor.SurfaceWallSegment
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.GraphMinor.OddCyclePacking

import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Extended Surface Walls and Parity Surface Walls

This module formalizes extended surface walls (`SimpleGraph.IsExtendedSurfaceWall`), topological
minor branch-path unions (`SimpleGraph.walkEdgeGraph`, `SimpleGraph.edgePathUnionGraph`,
`SimpleGraph.edgePathUnionVerts`), and parity surface walls (`SimpleGraph.IsParitySurfaceWall`),
extending `Combinatorics.Grid.cylindricalClosure`, `SimpleGraph.IsTopologicalMinor`, and
`SimpleGraph.IsBipartite`, together with the bipartiteness obstruction and positive/negative
concrete witnesses. All proofs use standard Lean axioms only.
-/

public section

universe u

namespace SimpleGraph

open Combinatorics.Grid

variable {V : Type u}

/-! ### 4. Extended Surface Walls and Parity Surface Walls -/

section SurfaceWalls

/-- Subgraph of `G` consisting solely of the edges of a walk `w`. -/
@[expose] def walkEdgeGraph {G : SimpleGraph V} {x y : V} (w : G.Walk x y) : SimpleGraph V where
  Adj a b := s(a, b) ∈ w.edges
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun a h ↦ G.loopless.irrefl a (w.edges_subset_edgeSet h)⟩

/-- Definitional unfolding of `SimpleGraph.walkEdgeGraph`. -/
lemma walkEdgeGraph_def {G : SimpleGraph V} {x y : V} (w : G.Walk x y) : walkEdgeGraph w =
    { Adj := fun a b ↦ s(a, b) ∈ w.edges, symm := (walkEdgeGraph w).symm,
      loopless := (walkEdgeGraph w).loopless } := rfl

/-- Adjacency characterization in `SimpleGraph.walkEdgeGraph`. -/
@[simp, grind =] lemma walkEdgeGraph_adj {G : SimpleGraph V} {x y a b : V} (w : G.Walk x y) :
    (walkEdgeGraph w).Adj a b ↔ s(a, b) ∈ w.edges := Iff.rfl

/-- `walkEdgeGraph w` is a subgraph of `G`. -/
theorem walkEdgeGraph_le {G : SimpleGraph V} {x y : V} (w : G.Walk x y) :
    walkEdgeGraph w ≤ G := fun _ _ h ↦ w.edges_subset_edgeSet h

/-- Subgraph of `G` formed by the union of branch paths `P h` over edges satisfying `Q`. -/
@[expose] def edgePathUnionGraph {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    (Q : W → W → Prop) : SimpleGraph V where
  Adj x y := ∃ (u v : W) (h : H.Adj u v), Q u v ∧ s(x, y) ∈ (P h).edges
  symm := ⟨fun _ _ ⟨u, v, h, hQ, he⟩ ↦ ⟨u, v, h, hQ, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x ⟨u, v, h, _, he⟩ ↦ G.loopless.irrefl x ((P h).edges_subset_edgeSet he)⟩

/-- Definitional unfolding of `SimpleGraph.edgePathUnionGraph`. -/
lemma edgePathUnionGraph_def {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)) (Q : W → W → Prop) :
    edgePathUnionGraph P Q =
      { Adj := fun x y ↦ ∃ (u v : W) (h : H.Adj u v), Q u v ∧ s(x, y) ∈ (P h).edges
        symm := (edgePathUnionGraph P Q).symm, loopless := (edgePathUnionGraph P Q).loopless } :=
  rfl

/-- Adjacency characterization in `SimpleGraph.edgePathUnionGraph`. -/
@[simp, grind =] lemma edgePathUnionGraph_adj {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)) (Q : W → W → Prop) {x y : V} :
    (edgePathUnionGraph P Q).Adj x y ↔
      ∃ (u v : W) (h : H.Adj u v), Q u v ∧ s(x, y) ∈ (P h).edges := Iff.rfl

/-- Every `edgePathUnionGraph P Q` is a subgraph of `G`. -/
theorem edgePathUnionGraph_le {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)) (Q : W → W → Prop) :
    edgePathUnionGraph P Q ≤ G := fun _ _ ⟨_, _, h, _, he⟩ ↦ (P h).edges_subset_edgeSet he

/-- Vertex set of the union of branch paths `P h` for edges satisfying `Q`, plus `f` on `R`. -/
@[expose] def edgePathUnionVerts {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    (Q : W → W → Prop) (R : W → Prop) : Set V :=
  {x | (∃ w : W, R w ∧ f w = x) ∨ ∃ (u v : W) (h : H.Adj u v), Q u v ∧ x ∈ (P h).support}

/-- Definitional unfolding of `SimpleGraph.edgePathUnionVerts`. -/
lemma edgePathUnionVerts_def {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {f : W → V} (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    (Q : W → W → Prop) (R : W → Prop) : edgePathUnionVerts P Q R =
      {x | (∃ w : W, R w ∧ f w = x) ∨ ∃ (u v : W) (h : H.Adj u v), Q u v ∧ x ∈ (P h).support} :=
  rfl

/-- Membership characterization for `SimpleGraph.edgePathUnionVerts`. -/
@[simp, grind =] lemma mem_edgePathUnionVerts_iff {W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {f : W → V} (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v))
    (Q : W → W → Prop) (R : W → Prop) {x : V} : x ∈ edgePathUnionVerts P Q R ↔
      (∃ w : W, R w ∧ f w = x) ∨ ∃ (u v : W) (h : H.Adj u v), Q u v ∧ x ∈ (P h).support := Iff.rfl

/-- A graph `G` contains an extended $n$-surface-wall of signature `(h, c, b)` if it contains a
subdivision of the cylindrical closure of `1` wall, `h` handle, `c` crosscap, and `b` vortex
elementary $n$-segments. -/
@[expose] def IsExtendedSurfaceWall (G : SimpleGraph V) (n h c b : ℕ) : Prop :=
  ∃ kinds : List SegmentKind, IsSurfaceWallKinds kinds h c b ∧
    IsTopologicalMinor (cylindricalClosure n kinds) G

/-- Definitional unfolding of `SimpleGraph.IsExtendedSurfaceWall`. -/
lemma isExtendedSurfaceWall_def (G : SimpleGraph V) (n h c b : ℕ) :
    G.IsExtendedSurfaceWall n h c b = (∃ kinds : List SegmentKind,
      IsSurfaceWallKinds kinds h c b ∧ IsTopologicalMinor (cylindricalClosure n kinds) G) := rfl

/-- Unfolding characterization of `SimpleGraph.IsExtendedSurfaceWall`. -/
@[simp, grind =] lemma isExtendedSurfaceWall_iff {G : SimpleGraph V} {n h c b : ℕ} :
    G.IsExtendedSurfaceWall n h c b ↔ ∃ kinds : List SegmentKind,
      IsSurfaceWallKinds kinds h c b ∧ IsTopologicalMinor (cylindricalClosure n kinds) G := Iff.rfl

/-- Positive witness: `elementaryExtendedSurfaceWall n h c b` is an extended $n$-surface-wall. -/
theorem isExtendedSurfaceWall_elementary (n h c b : ℕ) :
    (elementaryExtendedSurfaceWall n h c b).IsExtendedSurfaceWall n h c b :=
  ⟨canonicalSurfaceWallKinds h c b, isSurfaceWallKinds_canonical h c b, IsTopologicalMinor.refl _⟩

/-- Containing an extended surface wall is monotone under supergraphs. -/
theorem IsExtendedSurfaceWall.mono {G₁ G₂ : SimpleGraph V} {n h c b : ℕ} (hle : G₁ ≤ G₂)
    (hW : G₁.IsExtendedSurfaceWall n h c b) : G₂.IsExtendedSurfaceWall n h c b := by
  obtain ⟨kinds, hk, htm⟩ := hW
  exact ⟨kinds, hk, htm.trans (Copy.ofLE G₁ G₂ hle).isTopologicalMinor⟩

/-- Negative witness: `⊥` on `Fin 2` is not an extended $2$-surface-wall of signature `(0,0,0)`. -/
theorem not_isExtendedSurfaceWall_bot :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsExtendedSurfaceWall 2 0 0 0 := by
  rintro ⟨kinds, hk, f, hf, _⟩
  obtain ⟨idx, _⟩ := List.mem_iff_get.mp (List.count_pos_iff.mp (by rw [hk.1]; omega))
  have hinj : Function.Injective (fun u : Fin 2 × Fin 16 ↦
      f ⟨idx, segmentBaseVertex 2 (kinds.get idx) u⟩) := fun a b hab ↦
    segmentBaseVertex_injective 2 (kinds.get idx) (eq_of_heq (Sigma.mk.inj (hf hab)).2)
  have hle := Fintype.card_le_of_injective _ hinj; simp at hle

/-- Predicate expressing that `(f, P)` is a topological minor model of `H` in `G`. -/
@[expose] def IsTopologicalMinorPaths {W : Type*} (H : SimpleGraph W) (G : SimpleGraph V)
    (f : W → V) (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)) : Prop :=
  Function.Injective f ∧ (∀ ⦃u v⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
    (∀ ⦃u v⦄ (h : H.Adj u v), (P h).IsPath) ∧
    (∀ ⦃u v⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
    ∀ ⦃u₁ v₁ u₂ v₂⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)

/-- Definitional unfolding of `SimpleGraph.IsTopologicalMinorPaths`. -/
lemma isTopologicalMinorPaths_def {W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V)
    (P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v)) :
    IsTopologicalMinorPaths H G f P = (Function.Injective f ∧
      (∀ ⦃u v⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
      (∀ ⦃u v⦄ (h : H.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
      ∀ ⦃u₁ v₁ u₂ v₂⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
        ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
          (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) := rfl

/-- Even-segment condition: segment `idx` admits a 2-coloring extending `c_base` on `S ∩ W'`. -/
@[expose] def IsEvenSurfaceSegment {n : ℕ} {kinds : List SegmentKind} {G : SimpleGraph V}
    {f : CylindricalClosureVertex n kinds → V}
    (P : ∀ ⦃u v⦄, (cylindricalClosure n kinds).Adj u v → G.Walk (f u) (f v))
    (c_base : (edgePathUnionGraph P (IsBaseWallEdge n kinds)).Coloring (Fin 2))
    (idx : Fin kinds.length) : Prop :=
  ∃ cS : (edgePathUnionGraph P (IsSegmentEdge n kinds idx)).Coloring (Fin 2),
    ∀ x ∈ edgePathUnionVerts P (IsSegmentBaseEdge n kinds idx)
      (fun w ↦ ∃ a, w = ⟨idx, segmentBaseVertex n (kinds.get idx) a⟩), cS x = c_base x

/-- Definitional unfolding of `SimpleGraph.IsEvenSurfaceSegment`. -/
lemma isEvenSurfaceSegment_def {n : ℕ} {kinds : List SegmentKind} {G : SimpleGraph V}
    {f : CylindricalClosureVertex n kinds → V}
    (P : ∀ ⦃u v⦄, (cylindricalClosure n kinds).Adj u v → G.Walk (f u) (f v))
    (c_base : (edgePathUnionGraph P (IsBaseWallEdge n kinds)).Coloring (Fin 2))
    (idx : Fin kinds.length) : IsEvenSurfaceSegment P c_base idx =
      (∃ cS : (edgePathUnionGraph P (IsSegmentEdge n kinds idx)).Coloring (Fin 2),
        ∀ x ∈ edgePathUnionVerts P (IsSegmentBaseEdge n kinds idx)
          (fun w ↦ ∃ a, w = ⟨idx, segmentBaseVertex n (kinds.get idx) a⟩), cS x = c_base x) := rfl

/-- Odd handle/crosscap condition: for every attachment branch path `P h` of segment `idx`,
`(S ∩ W') ∪ P h` is non-bipartite. -/
@[expose] def IsOddAttachmentSegment {n : ℕ} {kinds : List SegmentKind} {G : SimpleGraph V}
    {f : CylindricalClosureVertex n kinds → V}
    (P : ∀ ⦃u v⦄, (cylindricalClosure n kinds).Adj u v → G.Walk (f u) (f v))
    (idx : Fin kinds.length) : Prop :=
  ∀ ⦃u v⦄ (h : (cylindricalClosure n kinds).Adj u v), IsSegmentAttachmentEdge n kinds idx u v →
    ¬ (edgePathUnionGraph P (IsSegmentBaseEdge n kinds idx) ⊔ walkEdgeGraph (P h)).IsBipartite

/-- Definitional unfolding of `SimpleGraph.IsOddAttachmentSegment`. -/
lemma isOddAttachmentSegment_def {n : ℕ} {kinds : List SegmentKind} {G : SimpleGraph V}
    {f : CylindricalClosureVertex n kinds → V}
    (P : ∀ ⦃u v⦄, (cylindricalClosure n kinds).Adj u v → G.Walk (f u) (f v))
    (idx : Fin kinds.length) : IsOddAttachmentSegment P idx =
      (∀ ⦃u v⦄ (h : (cylindricalClosure n kinds).Adj u v), IsSegmentAttachmentEdge n kinds idx u v →
        ¬ (edgePathUnionGraph P (IsSegmentBaseEdge n kinds idx) ⊔
            walkEdgeGraph (P h)).IsBipartite) := rfl

/-- Odd vortex condition: every nest cycle of `S'` has odd length and every odd cycle in `S'`
separates the inner cycle of `S'` from the base cycle `C_1 ∩ S'` of `W`. -/
@[expose] def IsOddVortexSegment {n : ℕ} {kinds : List SegmentKind} {G : SimpleGraph V}
    {f : CylindricalClosureVertex n kinds → V}
    (P : ∀ ⦃u v⦄, (cylindricalClosure n kinds).Adj u v → G.Walk (f u) (f v))
    (idx : Fin kinds.length) (hk : kinds.get idx = .vortex) : Prop :=
  (∀ r : Fin n, Odd (∑ c : Fin (8 * n), (P (vortexNestStep_adj n kinds idx hk r c)).length)) ∧
  (∀ (hn : 0 < n) (v : V) (w : (edgePathUnionGraph P (IsSegmentEdge n kinds idx)).Walk v v),
    w.IsCycle → Odd w.length →
    ∀ a ∈ edgePathUnionVerts P (IsVortexNestRowEdge n kinds idx hk
        ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      (fun u ↦ ∃ c : Fin (8 * n),
        u = vortexNestVertex n kinds idx hk (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, c)),
    ∀ b ∈ edgePathUnionVerts P (IsSegmentBaseRowEdge n kinds idx ⟨0, hn⟩)
      (fun u ↦ ∃ c : Fin (8 * n),
        u = ⟨idx, segmentBaseVertex n (kinds.get idx) (⟨0, hn⟩, c)⟩),
    ∀ q : (edgePathUnionGraph P (IsSegmentEdge n kinds idx)).Walk a b,
      ∃ x ∈ q.support, x ∈ w.support)

/-- Definitional unfolding of `SimpleGraph.IsOddVortexSegment`. -/
lemma isOddVortexSegment_def {n : ℕ} {kinds : List SegmentKind} {G : SimpleGraph V}
    {f : CylindricalClosureVertex n kinds → V}
    (P : ∀ ⦃u v⦄, (cylindricalClosure n kinds).Adj u v → G.Walk (f u) (f v))
    (idx : Fin kinds.length) (hk : kinds.get idx = .vortex) :
    IsOddVortexSegment P idx hk =
      ((∀ r : Fin n, Odd (∑ c : Fin (8 * n), (P (vortexNestStep_adj n kinds idx hk r c)).length)) ∧
        (∀ (hn : 0 < n) (v : V) (w : (edgePathUnionGraph P (IsSegmentEdge n kinds idx)).Walk v v),
          w.IsCycle → Odd w.length →
          ∀ a ∈ edgePathUnionVerts P (IsVortexNestRowEdge n kinds idx hk
              ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
            (fun u ↦ ∃ c : Fin (8 * n),
              u = vortexNestVertex n kinds idx hk (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, c)),
          ∀ b ∈ edgePathUnionVerts P (IsSegmentBaseRowEdge n kinds idx ⟨0, hn⟩)
            (fun u ↦ ∃ c : Fin (8 * n),
              u = ⟨idx, segmentBaseVertex n (kinds.get idx) (⟨0, hn⟩, c)⟩),
          ∀ q : (edgePathUnionGraph P (IsSegmentEdge n kinds idx)).Walk a b,
            ∃ x ∈ q.support, x ∈ w.support)) := rfl

/-- A graph `G` contains a parity $n$-surface-wall of signature `(h_o, h_e, c_o, c_e, b_o, b_e)` if
it contains a subdivided extended $n$-surface-wall with bipartite base wall `W'` and a parity
classification `isOdd` matching the signature counts and even/odd segment conditions. -/
@[expose] def IsParitySurfaceWall (G : SimpleGraph V) (n h_o h_e c_o c_e b_o b_e : ℕ) : Prop :=
  ∃ (kinds : List SegmentKind)
    (_hk : IsSurfaceWallKinds kinds (h_o + h_e) (c_o + c_e) (b_o + b_e))
    (f : CylindricalClosureVertex n kinds → V)
    (P : ∀ ⦃u v⦄, (cylindricalClosure n kinds).Adj u v → G.Walk (f u) (f v)),
    IsTopologicalMinorPaths (cylindricalClosure n kinds) G f P ∧
    ∃ (c_base : (edgePathUnionGraph P (IsBaseWallEdge n kinds)).Coloring (Fin 2))
      (isOdd : Fin kinds.length → Bool),
      (Finset.univ.filter fun i ↦ kinds.get i = .handle ∧ isOdd i = true).card = h_o ∧
      (Finset.univ.filter fun i ↦ kinds.get i = .handle ∧ isOdd i = false).card = h_e ∧
      (Finset.univ.filter fun i ↦ kinds.get i = .crosscap ∧ isOdd i = true).card = c_o ∧
      (Finset.univ.filter fun i ↦ kinds.get i = .crosscap ∧ isOdd i = false).card = c_e ∧
      (Finset.univ.filter fun i ↦ kinds.get i = .vortex ∧ isOdd i = true).card = b_o ∧
      (Finset.univ.filter fun i ↦ kinds.get i = .vortex ∧ isOdd i = false).card = b_e ∧
      ∀ idx : Fin kinds.length, match hk_eq : kinds.get idx with
        | .wall => True
        | .handle => if isOdd idx = false then IsEvenSurfaceSegment P c_base idx
            else IsOddAttachmentSegment P idx
        | .crosscap => if isOdd idx = false then IsEvenSurfaceSegment P c_base idx
            else IsOddAttachmentSegment P idx
        | .vortex => if isOdd idx = false then IsEvenSurfaceSegment P c_base idx
            else IsOddVortexSegment P idx hk_eq

/-- Definitional unfolding of `SimpleGraph.IsParitySurfaceWall`. -/
lemma isParitySurfaceWall_def (G : SimpleGraph V) (n h_o h_e c_o c_e b_o b_e : ℕ) :
    G.IsParitySurfaceWall n h_o h_e c_o c_e b_o b_e =
      (∃ (kinds : List SegmentKind)
        (_hk : IsSurfaceWallKinds kinds (h_o + h_e) (c_o + c_e) (b_o + b_e))
        (f : CylindricalClosureVertex n kinds → V)
        (P : ∀ ⦃u v⦄, (cylindricalClosure n kinds).Adj u v → G.Walk (f u) (f v)),
        IsTopologicalMinorPaths (cylindricalClosure n kinds) G f P ∧
        ∃ (c_base : (edgePathUnionGraph P (IsBaseWallEdge n kinds)).Coloring (Fin 2))
          (isOdd : Fin kinds.length → Bool),
          (Finset.univ.filter fun i ↦ kinds.get i = .handle ∧ isOdd i = true).card = h_o ∧
          (Finset.univ.filter fun i ↦ kinds.get i = .handle ∧ isOdd i = false).card = h_e ∧
          (Finset.univ.filter fun i ↦ kinds.get i = .crosscap ∧ isOdd i = true).card = c_o ∧
          (Finset.univ.filter fun i ↦ kinds.get i = .crosscap ∧ isOdd i = false).card = c_e ∧
          (Finset.univ.filter fun i ↦ kinds.get i = .vortex ∧ isOdd i = true).card = b_o ∧
          (Finset.univ.filter fun i ↦ kinds.get i = .vortex ∧ isOdd i = false).card = b_e ∧
          ∀ idx : Fin kinds.length, match hk_eq : kinds.get idx with
            | .wall => True
            | .handle => if isOdd idx = false then IsEvenSurfaceSegment P c_base idx
                else IsOddAttachmentSegment P idx
            | .crosscap => if isOdd idx = false then IsEvenSurfaceSegment P c_base idx
                else IsOddAttachmentSegment P idx
            | .vortex => if isOdd idx = false then IsEvenSurfaceSegment P c_base idx
                else IsOddVortexSegment P idx hk_eq) := rfl

/-- Every parity $n$-surface-wall is an extended $n$-surface-wall of signature
`(h_o + h_e, c_o + c_e, b_o + b_e)`. -/
theorem IsParitySurfaceWall.isExtendedSurfaceWall {G : SimpleGraph V}
    {n h_o h_e c_o c_e b_o b_e : ℕ} (hW : G.IsParitySurfaceWall n h_o h_e c_o c_e b_o b_e) :
    G.IsExtendedSurfaceWall n (h_o + h_e) (c_o + c_e) (b_o + b_e) := by
  obtain ⟨kinds, hk, f, P, ⟨hf, hsymm, hpath, havoid, hdisj⟩, _⟩ := hW
  exact ⟨kinds, hk, f, hf, P, hsymm, hpath, havoid, hdisj⟩

private def closedWalkFromSteps {G : SimpleGraph V} {m : ℕ} (hm : 0 < m) (v : Fin m → V)
    (step : ∀ k : Fin m, G.Walk (v k) (v ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩)) :
    ∀ (t : ℕ), t ≤ m → G.Walk (v ⟨0, hm⟩) (v ⟨t % m, Nat.mod_lt _ hm⟩)
  | 0, _ => by simpa using (Walk.nil : G.Walk (v ⟨0, hm⟩) (v ⟨0, hm⟩))
  | t + 1, ht =>
    have ht' : t < m := by omega
    ((closedWalkFromSteps hm v step t (by omega)).copy rfl
      (by congr 1; exact Fin.ext (Nat.mod_eq_of_lt ht'))).append (step ⟨t, ht'⟩)

private lemma closedWalkFromSteps_length {G : SimpleGraph V} {m : ℕ} (hm : 0 < m) (v : Fin m → V)
    (step : ∀ k : Fin m, G.Walk (v k) (v ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩))
    (t : ℕ) (ht : t ≤ m) :
    (closedWalkFromSteps hm v step t ht).length =
      ∑ k : Fin m, if k.1 < t then (step k).length else 0 := by
  induction t with
  | zero => simp [closedWalkFromSteps]
  | succ t ih =>
    have ht' : t < m := by omega
    simp only [closedWalkFromSteps, Walk.length_append, Walk.length_copy, ih (by omega)]
    rw [show (step ⟨t, ht'⟩).length = ∑ k : Fin m, if k = ⟨t, ht'⟩ then (step k).length else 0
      by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h1 : k.1 < t
    · have h3 : k ≠ ⟨t, ht'⟩ := fun h ↦ by
        have hval : k.1 = t := congrArg Fin.val h
        omega
      simp [h1, show k.1 < t + 1 by omega, h3]
    · by_cases h2 : k.1 = t
      · have hkeq : k = ⟨t, ht'⟩ := Fin.ext h2
        simp [hkeq]
      · simp [h1, show k ≠ ⟨t, ht'⟩ from fun h ↦ h2 (congrArg Fin.val h),
          show ¬ k.1 < t + 1 by omega]

private lemma false_of_oddAttachment_of_isBipartite {n : ℕ} {kinds : List SegmentKind}
    {G : SimpleGraph V} {f : CylindricalClosureVertex n kinds → V}
    {P : ∀ ⦃u v⦄, (cylindricalClosure n kinds).Adj u v → G.Walk (f u) (f v)}
    {idx : Fin kinds.length} (cG : G.Coloring (Fin 2)) (hodd : IsOddAttachmentSegment P idx)
    (a b : Fin n × Fin (8 * n))
    (hatt : (kinds.get idx = .handle ∧ HandleSegmentEdge n a b) ∨
      (kinds.get idx = .crosscap ∧ CrosscapSegmentEdge n a b)) : False := by
  let u : CylindricalClosureVertex n kinds := ⟨idx, segmentBaseVertex n (kinds.get idx) a⟩
  let v : CylindricalClosureVertex n kinds := ⟨idx, segmentBaseVertex n (kinds.get idx) b⟩
  have hadj : (cylindricalClosure n kinds).Adj u v := by
    refine Or.inl ⟨rfl, ?_⟩
    change (segmentGraph n (kinds.get idx)).Adj (segmentBaseVertex n (kinds.get idx) a)
      (segmentBaseVertex n (kinds.get idx) b)
    rcases hatt with ⟨hk, he⟩ | ⟨hk, he⟩
    · generalize hk' : kinds.get idx = k at hk ⊢; subst hk; exact Or.inr he
    · generalize hk' : kinds.get idx = k at hk ⊢; subst hk; exact Or.inr he
  exact hodd hadj ⟨a, b, rfl, rfl, hatt⟩ ⟨cG.comp (Hom.ofLE (sup_le (edgePathUnionGraph_le P _)
    (walkEdgeGraph_le (P hadj))))⟩

private lemma exists_odd_kind_idx {kinds : List SegmentKind} {isOdd : Fin kinds.length → Bool}
    {k : SegmentKind} {m : ℕ}
    (hc : (Finset.univ.filter fun i ↦ kinds.get i = k ∧ isOdd i = true).card = m) (hne : m ≠ 0) :
    ∃ idx : Fin kinds.length, kinds.get idx = k ∧ isOdd idx = true := by
  obtain ⟨idx, hidx⟩ := Finset.card_pos.mp (hc ▸ Nat.pos_of_ne_zero hne)
  rw [Finset.mem_filter] at hidx
  exact ⟨idx, hidx.2⟩

/-- In a bipartite graph `G`, any parity $n$-surface-wall with `1 ≤ n` has zero odd handles,
zero odd crosscaps, and zero odd vortices. -/
theorem IsParitySurfaceWall.eq_zero_odd_of_isBipartite {G : SimpleGraph V}
    {n h_o h_e c_o c_e b_o b_e : ℕ} (hn : 1 ≤ n) (hG : G.IsBipartite)
    (hW : G.IsParitySurfaceWall n h_o h_e c_o c_e b_o b_e) :
    h_o = 0 ∧ c_o = 0 ∧ b_o = 0 := by
  obtain ⟨kinds, _, f, P, _, _, isOdd, hho, _, hco, _, hbo, _, hseg⟩ := hW
  obtain ⟨cG⟩ := hG
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hne
  · obtain ⟨idx, hk, ho⟩ := exists_odd_kind_idx hho hne
    have hcond := hseg idx; split at hcond
    all_goals first
      | exact absurd hk (by rename_i heq; rw [heq]; decide)
      | (simp only [ho, Bool.true_eq_false, ↓reduceIte] at hcond
         exact false_of_oddAttachment_of_isBipartite cG hcond
           (⟨0, hn⟩, ⟨1, by omega⟩) (⟨0, hn⟩, ⟨6 * n - 1, by omega⟩)
           (Or.inl ⟨hk, rfl, rfl, ⟨0, hn⟩, Or.inl ⟨rfl, rfl⟩⟩))
  · obtain ⟨idx, hk, ho⟩ := exists_odd_kind_idx hco hne
    have hcond := hseg idx; split at hcond
    all_goals first
      | exact absurd hk (by rename_i heq; rw [heq]; decide)
      | (simp only [ho, Bool.true_eq_false, ↓reduceIte] at hcond
         exact false_of_oddAttachment_of_isBipartite cG hcond
           (⟨0, hn⟩, ⟨1, by omega⟩) (⟨0, hn⟩, ⟨4 * n + 1, by omega⟩)
           (Or.inr ⟨hk, rfl, rfl, ⟨0, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩))
  · obtain ⟨idx, hk, ho⟩ := exists_odd_kind_idx hbo hne
    have hcond := hseg idx; split at hcond
    all_goals first
      | exact absurd hk (by rename_i heq; rw [heq]; decide)
      | (simp only [ho, Bool.true_eq_false, ↓reduceIte] at hcond
         rename_i hk_eq; have hodd := hcond.1 ⟨0, hn⟩; have h8n : 0 < 8 * n := by omega
         let vert : Fin (8 * n) → V := fun c ↦ f (vortexNestVertex n kinds idx hk_eq (⟨0, hn⟩, c))
         let step : ∀ c : Fin (8 * n),
             G.Walk (vert c) (vert ⟨(c.1 + 1) % (8 * n), Nat.mod_lt _ h8n⟩) :=
           fun c ↦ P (vortexNestStep_adj n kinds idx hk_eq ⟨0, hn⟩ c)
         let w : G.Walk (vert ⟨0, h8n⟩) (vert ⟨0, h8n⟩) :=
           (closedWalkFromSteps h8n vert step (8 * n) le_rfl).copy rfl
             (by congr 1; exact Fin.ext (Nat.mod_self (8 * n)))
         have hlen : w.length = ∑ c : Fin (8 * n), (step c).length := by
           rw [Walk.length_copy, closedWalkFromSteps_length]
           exact Finset.sum_congr rfl fun c _ ↦ by simp [c.isLt]
         have heven := isBipartite_iff_forall_walk_even.mp ⟨cG⟩ (vert ⟨0, h8n⟩) w
         rw [hlen] at heven; exact (Nat.not_even_iff_odd.mpr hodd) heven)

private lemma card_filter_list_get_eq {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (Finset.univ.filter fun i : Fin l.length ↦ l.get i = x).card = l.count x := by
  rw [List.count_eq_countP]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ← ih, Fin.univ_succ]
    simp only [Finset.filter_cons, Finset.filter_map, List.get_eq_getElem,
      Function.Embedding.coeFn_mk]
    by_cases ha : a = x
    · subst ha; simp
    · simp [ha, beq_false_of_ne ha]

/-- Positive witness: `elementaryExtendedSurfaceWall n 0 0 b` is a parity $n$-surface-wall of
signature `(0, 0, 0, 0, 0, b)` (all vortex segments even). -/
theorem isParitySurfaceWall_elementaryExtendedSurfaceWall_evenVortex (n b : ℕ) :
    (elementaryExtendedSurfaceWall n 0 0 b).IsParitySurfaceWall n 0 0 0 0 0 b := by
  obtain ⟨cG⟩ := isBipartite_elementaryExtendedSurfaceWall_zero_handles_crosscaps n b
  let P : ∀ ⦃u v : CylindricalClosureVertex n (canonicalSurfaceWallKinds 0 0 b)⦄,
      (cylindricalClosure n (canonicalSurfaceWallKinds 0 0 b)).Adj u v →
      (elementaryExtendedSurfaceWall n 0 0 b).Walk u v :=
    fun _ _ h ↦ Walk.cons (elementaryExtendedSurfaceWall_adj.mpr h) .nil
  refine ⟨canonicalSurfaceWallKinds 0 0 b, by simpa using isSurfaceWallKinds_canonical 0 0 b, id, P,
    ⟨Function.injective_id, fun _ _ _ ↦ rfl,
      fun _ _ h ↦ Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne]),
      fun _ _ _ w hw ↦ by
        dsimp only [P] at hw
        rw [Walk.support_cons, Walk.support_nil] at hw
        simpa using hw,
      fun _ _ _ _ _ _ _ z hz₁ hz₂ ↦ by
        dsimp only [P] at hz₁ hz₂
        rw [Walk.support_cons, Walk.support_nil] at hz₁ hz₂
        exact ⟨by simpa using hz₁, by simpa using hz₂⟩⟩,
    cG.comp (Hom.ofLE (edgePathUnionGraph_le P _)), fun _ ↦ false,
    by simp, ?_, by simp, ?_, by simp, ?_, fun idx ↦ ?_⟩
  · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h ↦ by
      have : SegmentKind.handle ∈ canonicalSurfaceWallKinds 0 0 b := h.1 ▸ List.get_mem _ _
      simp [canonicalSurfaceWallKinds_def] at this)
  · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h ↦ by
      have : SegmentKind.crosscap ∈ canonicalSurfaceWallKinds 0 0 b := h.1 ▸ List.get_mem _ _
      simp [canonicalSurfaceWallKinds_def] at this)
  · have hfilt : (Finset.univ.filter fun i : Fin (canonicalSurfaceWallKinds 0 0 b).length ↦
        (canonicalSurfaceWallKinds 0 0 b).get i = .vortex ∧ (false : Bool) = false) =
        Finset.univ.filter fun i : Fin (canonicalSurfaceWallKinds 0 0 b).length ↦
          (canonicalSurfaceWallKinds 0 0 b).get i = .vortex := by ext i; simp
    rw [hfilt, card_filter_list_get_eq]; exact (isSurfaceWallKinds_canonical 0 0 b).2.2.2
  · split <;> first | trivial | exact ⟨cG.comp (Hom.ofLE (edgePathUnionGraph_le P _)),
    fun _ _ ↦ rfl⟩

/-- Concrete positive witness: `elementaryExtendedSurfaceWall 2 0 0 0` is a parity $2$-surface-wall
of signature `(0, 0, 0, 0, 0, 0)`. -/
theorem isParitySurfaceWall_elementaryExtendedSurfaceWall_two_zero :
    (elementaryExtendedSurfaceWall 2 0 0 0).IsParitySurfaceWall 2 0 0 0 0 0 0 :=
  isParitySurfaceWall_elementaryExtendedSurfaceWall_evenVortex 2 0

/-- Negative witness: `⊥` on `Fin 2` is not a parity $2$-surface-wall of signature
`(0, 0, 0, 0, 0, 0)`. -/
theorem not_isParitySurfaceWall_bot :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsParitySurfaceWall 2 0 0 0 0 0 0 :=
  fun h ↦ not_isExtendedSurfaceWall_bot h.isExtendedSurfaceWall

/-- Negative witness: `elementaryExtendedSurfaceWall 2 0 0 0` has no odd handle. -/
theorem not_isParitySurfaceWall_bipartite_oddHandle :
    ¬ (elementaryExtendedSurfaceWall 2 0 0 0).IsParitySurfaceWall 2 1 0 0 0 0 0 := fun h ↦ by
  have hz := h.eq_zero_odd_of_isBipartite (by omega)
    (isBipartite_elementaryExtendedSurfaceWall_zero_handles_crosscaps 2 0)
  omega

/-- Negative witness: `elementaryExtendedSurfaceWall 2 0 0 0` has no odd crosscap. -/
theorem not_isParitySurfaceWall_bipartite_oddCrosscap :
    ¬ (elementaryExtendedSurfaceWall 2 0 0 0).IsParitySurfaceWall 2 0 0 1 0 0 0 := fun h ↦ by
  have hz := h.eq_zero_odd_of_isBipartite (by omega)
    (isBipartite_elementaryExtendedSurfaceWall_zero_handles_crosscaps 2 0)
  omega

/-- Negative witness: `elementaryExtendedSurfaceWall 2 0 0 0` has no odd vortex. -/
theorem not_isParitySurfaceWall_bipartite_oddVortex :
    ¬ (elementaryExtendedSurfaceWall 2 0 0 0).IsParitySurfaceWall 2 0 0 0 0 1 0 := fun h ↦ by
  have hz := h.eq_zero_odd_of_isBipartite (by omega)
    (isBipartite_elementaryExtendedSurfaceWall_zero_handles_crosscaps 2 0)
  omega

end SurfaceWalls

end SimpleGraph
