module

public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Combinatorial Disk Triangulations and Half-Edge Shoelace Cancellation

Develops finite oriented combinatorial triangulations of an $n$-gon disk on vertex set `Fin N`
(`PaperLib.DiskTriangulationComplex n N`), where vertices $0, \dots, n - 1$ form the
counterclockwise boundary $n$-gon:

* **Combinatorial map structure**: `PaperLib.DiskTriangulationComplex`, darts `Dart`, reversal
  `alpha`, face permutation `phi`, and vertex rotation `rho := phi * alpha`
  (`rho_sameCycle_iff`).
* **Double-counting, vertex bounds, and finiteness**: `card_dart` ($|\mathrm{Dart}| = 3|F| + n$),
  `faces_card_pos`, `le_three_mul_faces_card` ($N \le 3|F|$),
  `finite_complexes_of_faces_card_eq`, and `finite_vertices_of_faces_card_eq`.
* **Characteristic-free shoelace cancellation**: `sum_faces_shoelace_eq_boundary` over any
  commutative ring $R$ and alternating bilinear form $\omega$ on a torsor $P$.

## Main definitions

* `PaperLib.DiskTriangulationComplex`, `PaperLib.DiskTriangulationComplex.Dart`,
  `PaperLib.DiskTriangulationComplex.alpha`, `PaperLib.DiskTriangulationComplex.phi`,
  `PaperLib.DiskTriangulationComplex.rho`: combinatorial disk triangulation complexes, directed
  darts, reversal involution, face permutation, and vertex rotation.
* `PaperLib.DiskTriangulationComplex.graph`, `PaperLib.DiskTriangulationComplex.boundaryVertex`,
  `PaperLib.DiskTriangulationComplex.boundaryPolygon`: $1$-skeleton simple graph and
  counterclockwise boundary $n$-gon.

## Main results

* `PaperLib.DiskTriangulationComplex.rho_sameCycle_iff`: single-cycle vertex-link
  characterization via shared tail vertices.
* `PaperLib.DiskTriangulationComplex.card_dart`,
  `PaperLib.DiskTriangulationComplex.faces_card_pos`,
  `PaperLib.DiskTriangulationComplex.le_three_mul_faces_card`,
  `PaperLib.DiskTriangulationComplex.finite_complexes_of_faces_card_eq`,
  `PaperLib.DiskTriangulationComplex.finite_vertices_of_faces_card_eq`: double-counting,
  vertex-count upper bound $N \le 3|F|$, and finiteness theorems.
* `PaperLib.DiskTriangulationComplex.sum_faces_shoelace_eq_boundary`: characteristic-free
  half-edge shoelace cancellation identity.

## References

* B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press (2001),
  DOI `10.56021/9780801866890`, ISBN `978-0-8018-6689-0`.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Springer (2004),
  DOI `10.1007/978-3-540-38361-1`.
* W. T. Tutte, *A Census of Planar Triangulations*, Canadian Journal of Mathematics (1962),
  DOI `10.4153/cjm-1962-002-9`.
* G. A. Jones and D. Singerman, *Theory of Maps on Orientable Surfaces*, Proceedings of the London
  Mathematical Society (1978), DOI `10.1112/plms/s3-37.2.273`.
-/

namespace PaperLib

public section

open Equiv Equiv.Perm

/-! ### Section 1: Oriented Triangle Half-Edges and `DiskTriangulationComplex` -/

namespace DiskTriangulationComplex

/-- Oriented triangle membership modulo cyclic permutation in `faces`. -/
abbrev HasTriangle {N : ℕ} (faces : Finset (Fin N × Fin N × Fin N)) (u v w : Fin N) : Prop :=
  (u, v, w) ∈ faces ∨ (v, w, u) ∈ faces ∨ (w, u, v) ∈ faces

/-- Directed half-edge predicate for an oriented triple `t = (a, b, c)`. -/
abbrev TriangleHasDart {N : ℕ} (t : Fin N × Fin N × Fin N) (u v : Fin N) : Prop :=
  (t.1 = u ∧ t.2.1 = v) ∨ (t.2.1 = u ∧ t.2.2 = v) ∨ (t.2.2 = u ∧ t.1 = v)

/-- Predicate asserting that `(u, v)` is a directed half-edge of some face in `faces`. -/
abbrev IsFaceDart {N : ℕ} (faces : Finset (Fin N × Fin N × Fin N)) (u v : Fin N) : Prop :=
  ∃ w : Fin N, HasTriangle faces u v w

/-- Exterior clockwise boundary dart predicate on the first `n` vertices of `Fin N`. -/
abbrev IsExteriorDart {n N : ℕ} (hN : n ≤ N) (u v : Fin N) : Prop :=
  ∃ i : Fin n, u = ⟨(finRotate n i).1, lt_of_lt_of_le (finRotate n i).2 hN⟩ ∧
    v = ⟨i.1, lt_of_lt_of_le i.2 hN⟩

/-- Raw dart predicate: either an interior face dart or an exterior boundary dart. -/
abbrev IsRawDart {n N : ℕ} (faces : Finset (Fin N × Fin N × Fin N)) (hN : n ≤ N)
    (u v : Fin N) : Prop :=
  IsFaceDart faces u v ∨ IsExteriorDart hN u v

/-- Underlying undirected simple graph induced by symmetric non-loop raw darts. -/
@[expose]
def rawGraph {n N : ℕ} (faces : Finset (Fin N × Fin N × Fin N)) (hN : n ≤ N) :
    SimpleGraph (Fin N) where
  Adj u v := IsRawDart faces hN u v ∧ IsRawDart faces hN v u ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2 rfl⟩

/-- Definitional adjacency characterization of `rawGraph`. -/
lemma rawGraph_adj_iff {n N : ℕ} (faces : Finset (Fin N × Fin N × Fin N)) (hN : n ≤ N)
    {u v : Fin N} :
    (rawGraph faces hN).Adj u v ↔ IsRawDart faces hN u v ∧ IsRawDart faces hN v u ∧ u ≠ v :=
  Iff.rfl

/-- Decidability of adjacency in `rawGraph`. -/
instance instDecidableRelRawGraph {n N : ℕ} (faces : Finset (Fin N × Fin N × Fin N))
    (hN : n ≤ N) : DecidableRel (rawGraph faces hN).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (IsRawDart faces hN u v ∧ IsRawDart faces hN v u ∧ u ≠ v))

/-- Computable lookup for the third vertex `w` of an oriented triangle `(u, v, w)` in `faces`. -/
@[expose]
def nextVertex {N : ℕ} (faces : Finset (Fin N × Fin N × Fin N)) (u v : Fin N) : Option (Fin N) :=
  (List.finRange N).find? (fun w : Fin N ↦ decide (HasTriangle faces u v w))

/-- Raw face-successor map advancing interior darts around their triangle and exterior darts
clockwise around the boundary $n$-gon. -/
@[expose]
def rawFaceStep {n N : ℕ} (faces : Finset (Fin N × Fin N × Fin N)) (hN : n ≤ N)
    (d : Fin N × Fin N) : Fin N × Fin N :=
  match nextVertex faces d.1 d.2 with
  | some w => (d.2, w)
  | none =>
    if h : d.2.1 < n then
      (d.2, if d.2.1 = 0 then ⟨n - 1, by omega⟩ else ⟨d.2.1 - 1, by omega⟩)
    else d

/-- Raw vertex-rotation step `d ↦ rawFaceStep (d.2, d.1)`. -/
@[expose]
def rawRotStep {n N : ℕ} (faces : Finset (Fin N × Fin N × Fin N)) (hN : n ≤ N)
    (d : Fin N × Fin N) : Fin N × Fin N :=
  rawFaceStep faces hN (d.2, d.1)

/-- Definitional unfolding of `nextVertex`. -/
lemma nextVertex_def {N : ℕ} (faces : Finset (Fin N × Fin N × Fin N)) (u v : Fin N) :
    nextVertex faces u v =
      (List.finRange N).find? (fun w : Fin N ↦ decide (HasTriangle faces u v w)) := rfl

/-- If `nextVertex faces u v = some w`, then `(u, v, w)` is an oriented triangle in `faces`. -/
lemma hasTriangle_of_nextVertex_eq_some {N : ℕ} {faces : Finset (Fin N × Fin N × Fin N)}
    {u v w : Fin N} (h : nextVertex faces u v = some w) : HasTriangle faces u v w :=
  of_decide_eq_true (List.find?_some (p := fun z : Fin N ↦ decide (HasTriangle faces u v z)) h)

/-- `nextVertex faces u v = none` iff `(u, v)` is not a face dart of `faces`. -/
@[simp]
lemma nextVertex_eq_none_iff_not_isFaceDart {N : ℕ} {faces : Finset (Fin N × Fin N × Fin N)}
    {u v : Fin N} : nextVertex faces u v = none ↔ ¬ IsFaceDart faces u v := by
  rw [nextVertex_def, List.find?_eq_none]
  simp [IsFaceDart, List.mem_finRange]

/-- Definitional unfolding of `rawFaceStep`. -/
lemma rawFaceStep_def {n N : ℕ} (faces : Finset (Fin N × Fin N × Fin N)) (hN : n ≤ N)
    (d : Fin N × Fin N) :
    rawFaceStep faces hN d =
      match nextVertex faces d.1 d.2 with
      | some w => (d.2, w)
      | none =>
        if h : d.2.1 < n then
          (d.2, if d.2.1 = 0 then ⟨n - 1, by omega⟩ else ⟨d.2.1 - 1, by omega⟩)
        else d := rfl

/-- Definitional unfolding of `rawRotStep`. -/
lemma rawRotStep_def {n N : ℕ} (faces : Finset (Fin N × Fin N × Fin N)) (hN : n ≤ N)
    (d : Fin N × Fin N) : rawRotStep faces hN d = rawFaceStep faces hN (d.2, d.1) := rfl

end DiskTriangulationComplex

/-- An oriented combinatorial triangulation of an $n$-gon disk on vertex set `Fin N`, where
vertices $0, \dots, n - 1$ form the counterclockwise boundary $n$-gon and `faces` records one
oriented triple per triangle with unique directed half-edge ownership, connected $1$-skeleton,
and single-cycle vertex links. -/
@[ext]
structure DiskTriangulationComplex (n N : ℕ) where
  /-- Oriented triangles of the triangulation, each represented once up to cyclic shift. -/
  faces : Finset (Fin N × Fin N × Fin N)
  /-- The boundary polygon has at least $3$ vertices. -/
  three_le_n : 3 ≤ n
  /-- The $n$ boundary vertices are the initial segment of `Fin N`. -/
  n_le_N : n ≤ N
  /-- Every oriented triangle has three pairwise distinct vertices. -/
  face_distinct : ∀ t ∈ faces, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1
  /-- Each directed edge belongs to at most one oriented triangle in `faces`. -/
  dart_unique_face : ∀ t₁ ∈ faces, ∀ t₂ ∈ faces, ∀ u v : Fin N,
    DiskTriangulationComplex.TriangleHasDart t₁ u v →
    DiskTriangulationComplex.TriangleHasDart t₂ u v → t₁ = t₂
  /-- Every counterclockwise boundary edge is an interior half-edge of some triangle. -/
  boundary_mem_face : ∀ i : Fin n,
    DiskTriangulationComplex.IsFaceDart faces
      ⟨i.1, lt_of_lt_of_le i.2 n_le_N⟩
      ⟨(finRotate n i).1, lt_of_lt_of_le (finRotate n i).2 n_le_N⟩
  /-- No clockwise exterior boundary edge belongs to any triangle. -/
  exterior_not_mem_face : ∀ i : Fin n,
    ¬ DiskTriangulationComplex.IsFaceDart faces
      ⟨(finRotate n i).1, lt_of_lt_of_le (finRotate n i).2 n_le_N⟩
      ⟨i.1, lt_of_lt_of_le i.2 n_le_N⟩
  /-- The total dart relation (interior plus exterior boundary darts) is symmetric. -/
  dart_symm : ∀ u v : Fin N,
    DiskTriangulationComplex.IsRawDart faces n_le_N u v →
    DiskTriangulationComplex.IsRawDart faces n_le_N v u
  /-- The $1$-skeleton of the triangulation is connected. -/
  connected : (DiskTriangulationComplex.rawGraph faces n_le_N).Connected
  /-- Outgoing darts at each vertex form a single rotation orbit under `rawRotStep`. -/
  vertex_single_orbit : ∀ u v₁ v₂ : Fin N,
    DiskTriangulationComplex.IsRawDart faces n_le_N u v₁ →
    DiskTriangulationComplex.IsRawDart faces n_le_N u v₂ →
    ∃ k : ℕ, (DiskTriangulationComplex.rawRotStep faces n_le_N)^[k] (u, v₁) = (u, v₂)

namespace DiskTriangulationComplex

variable {n N : ℕ}

section BasicAPI

variable (K : DiskTriangulationComplex n N)

/-- The $i$-th counterclockwise boundary vertex of `K` in `Fin N`. -/
@[expose]
def boundaryVertex (i : Fin n) : Fin N := ⟨i.1, lt_of_lt_of_le i.2 K.n_le_N⟩

/-- Definitional unfolding of `DiskTriangulationComplex.boundaryVertex`. -/
lemma boundaryVertex_def (i : Fin n) :
    K.boundaryVertex i = ⟨i.1, lt_of_lt_of_le i.2 K.n_le_N⟩ := rfl

/-- Value of `DiskTriangulationComplex.boundaryVertex` in `ℕ`. -/
@[simp, grind =] lemma val_boundaryVertex (i : Fin n) : (K.boundaryVertex i).1 = i.1 := rfl

/-- `DiskTriangulationComplex.boundaryVertex` is injective. -/
lemma boundaryVertex_injective : Function.Injective K.boundaryVertex :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

/-- Counterclockwise boundary $n$-gon of `K`. -/
@[expose]
def boundaryPolygon : Polygon (Fin N) n := ⟨K.boundaryVertex⟩

/-- Definitional unfolding of `DiskTriangulationComplex.boundaryPolygon`. -/
lemma boundaryPolygon_def : K.boundaryPolygon = ⟨K.boundaryVertex⟩ := rfl

/-- Vertex evaluation of `DiskTriangulationComplex.boundaryPolygon`. -/
@[simp, grind =] lemma boundaryPolygon_apply (i : Fin n) :
    K.boundaryPolygon i = K.boundaryVertex i := rfl

/-- Oriented triangle predicate `(u, v, w)` up to cyclic shift in `K.faces`. -/
abbrev HasOrientedTriangle (u v w : Fin N) : Prop := HasTriangle K.faces u v w

/-- Cyclic shift invariance of `DiskTriangulationComplex.HasOrientedTriangle`. -/
lemma hasOrientedTriangle_cyclic {u v w : Fin N} (h : K.HasOrientedTriangle u v w) :
    K.HasOrientedTriangle v w u := by
  rcases h with h | h | h
  exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]

/-- Interior face dart predicate on `K`. -/
abbrev IsInteriorDart (u v : Fin N) : Prop := IsFaceDart K.faces u v

/-- Exterior boundary dart predicate on `K`. -/
abbrev IsExterior (u v : Fin N) : Prop := IsExteriorDart K.n_le_N u v

/-- Total dart predicate (interior or exterior) on `K`. -/
abbrev IsDart (u v : Fin N) : Prop := IsRawDart K.faces K.n_le_N u v

/-- Underlying $1$-skeleton simple graph of `K`. -/
@[expose]
def graph : SimpleGraph (Fin N) := rawGraph K.faces K.n_le_N

/-- Definitional unfolding of `DiskTriangulationComplex.graph`. -/
lemma graph_def : K.graph = rawGraph K.faces K.n_le_N := rfl

/-- The $1$-skeleton `K.graph` is connected. -/
lemma graph_connected : K.graph.Connected := K.connected

/-- A directed dart (interior or exterior) of `K`, represented by its tail and head vertices. -/
@[ext]
structure Dart : Type where
  /-- Tail vertex of the dart. -/
  tail : Fin N
  /-- Head vertex of the dart. -/
  head : Fin N
  /-- Proof that `(tail, head)` is a dart of `K`. -/
  isDart : K.IsDart tail head
  deriving DecidableEq

/-- Ordered vertex pair `(d.tail, d.head)` of a dart `d : K.Dart`. -/
@[expose]
def Dart.toProd (d : K.Dart) : Fin N × Fin N := (d.tail, d.head)

/-- Equivalence between `K.Dart` and the subtype `{d : Fin N × Fin N // K.IsDart d.1 d.2}`. -/
@[expose]
def Dart.equivSubtype : K.Dart ≃ {d : Fin N × Fin N // K.IsDart d.1 d.2} where
  toFun d := ⟨(d.tail, d.head), d.isDart⟩
  invFun d := ⟨d.1.1, d.1.2, d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `K.Dart`. -/
noncomputable instance instFintypeDart : Fintype K.Dart :=
  Fintype.ofEquiv {d : Fin N × Fin N // K.IsDart d.1 d.2} (Dart.equivSubtype K).symm

/-- Explicit `ℕ`-value formula for `finRotate m i`. -/
lemma finRotate_val_eq {m : ℕ} (i : Fin m) :
    (finRotate m i).1 = if i.1 + 1 = m then 0 else i.1 + 1 := by
  rcases m with _ | m
  · exact i.elim0
  · rw [finRotate_apply, Fin.val_add_one]
    have hi : i.1 ≤ m := Nat.le_of_lt_succ i.2
    by_cases h : i = Fin.last m
    · subst h; simp
    · have hne : i.1 ≠ m := fun heq ↦ h (Fin.ext heq)
      simp [h, hne]

private lemma finRotate_symm_val {m : ℕ} (i : Fin m) :
    ((finRotate m).symm i).1 = if i.1 = 0 then m - 1 else i.1 - 1 := by
  have h1 := congrArg Fin.val ((finRotate m).apply_symm_apply i)
  rw [finRotate_val_eq] at h1
  split_ifs at h1 ⊢ <;> omega

/-- Any oriented triangle of `K` has three pairwise distinct vertices. -/
lemma hasOrientedTriangle_distinct {u v w : Fin N} (h : K.HasOrientedTriangle u v w) :
    u ≠ v ∧ v ≠ w ∧ w ≠ u := by
  rcases h with h | h | h
  · exact K.face_distinct _ h
  · obtain ⟨h1, h2, h3⟩ := K.face_distinct _ h; exact ⟨h3, h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := K.face_distinct _ h; exact ⟨h2, h3, h1⟩

/-- Every dart of `K` has distinct endpoints (`u ≠ v`). -/
lemma ne_of_isDart {u v : Fin N} (h : K.IsDart u v) : u ≠ v := by
  rcases h with ⟨w, hw⟩ | ⟨i, rfl, rfl⟩
  · exact (K.hasOrientedTriangle_distinct hw).1
  · intro heq
    have hv := congrArg Fin.val (K.boundaryVertex_injective heq)
    rw [finRotate_val_eq] at hv; have := K.three_le_n; split_ifs at hv <;> omega

/-- Adjacency in `K.graph` is equivalent to `K.IsDart`. -/
@[simp, grind =] lemma graph_adj_iff {u v : Fin N} : K.graph.Adj u v ↔ K.IsDart u v :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, K.dart_symm u v h, K.ne_of_isDart h⟩⟩

/-- Interior darts and exterior darts of `K` are disjoint. -/
lemma not_isInteriorDart_of_isExterior {u v : Fin N} (h : K.IsExterior u v) :
    ¬ K.IsInteriorDart u v := by
  rcases h with ⟨i, rfl, rfl⟩; exact K.exterior_not_mem_face i

/-- A dart of `K` is non-interior iff it is exterior. -/
lemma not_isInteriorDart_iff_isExterior (d : K.Dart) :
    ¬ K.IsInteriorDart d.tail d.head ↔ K.IsExterior d.tail d.head :=
  ⟨fun h ↦ d.isDart.resolve_left h, K.not_isInteriorDart_of_isExterior⟩

/-- Uniqueness of the third vertex `w` of an oriented triangle `(u, v, w)` in `K`. -/
lemma hasOrientedTriangle_unique {u v w₁ w₂ : Fin N}
    (h₁ : K.HasOrientedTriangle u v w₁) (h₂ : K.HasOrientedTriangle u v w₂) : w₁ = w₂ := by
  have hex : ∀ {w}, K.HasOrientedTriangle u v w →
      ∃ t ∈ K.faces, TriangleHasDart t u v ∧ (t = (u, v, w) ∨ t = (v, w, u) ∨ t = (w, u, v)) := by
    rintro w (hw | hw | hw)
    · exact ⟨(u, v, w), hw, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
    · exact ⟨(v, w, u), hw, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl rfl)⟩
    · exact ⟨(w, u, v), hw, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr rfl)⟩
  obtain ⟨t₁, ht₁, hd₁, hc₁⟩ := hex h₁; obtain ⟨t₂, ht₂, hd₂, hc₂⟩ := hex h₂
  have ht := K.dart_unique_face t₁ ht₁ t₂ ht₂ u v hd₁ hd₂
  have hne := (K.hasOrientedTriangle_distinct h₁).1; subst ht
  rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with h | h | h <;> simp only [Prod.mk.injEq] at h
  all_goals first | exact h.2.2 | exact h.2.1 | exact h.1 |
    exact absurd h.1 hne | exact absurd h.1.symm hne | exact absurd h.2.1 hne |
    exact absurd h.2.1.symm hne | exact absurd h.2.2 hne | exact absurd h.2.2.symm hne

/-- `nextVertex K.faces u v = some w` iff `K.HasOrientedTriangle u v w`. -/
lemma nextVertex_eq_some_iff {u v w : Fin N} :
    nextVertex K.faces u v = some w ↔ K.HasOrientedTriangle u v w := by
  constructor
  · intro h
    rw [nextVertex_def] at h
    exact of_decide_eq_true
      (List.find?_some (p := fun x : Fin N ↦ decide (HasTriangle K.faces u v x)) h)
  · intro h
    cases hfind : nextVertex K.faces u v with
    | none =>
      rw [nextVertex_def] at hfind
      exact absurd (decide_eq_true h)
        (by simp [List.find?_eq_none.mp hfind w (List.mem_finRange w)])
    | some w' =>
      rw [nextVertex_def] at hfind
      have hw' : K.HasOrientedTriangle u v w' := of_decide_eq_true
        (List.find?_some (p := fun x : Fin N ↦ decide (HasTriangle K.faces u v x)) hfind)
      rw [K.hasOrientedTriangle_unique hw' h]

/-- `nextVertex K.faces u v = none` iff `¬ K.IsInteriorDart u v`. -/
lemma nextVertex_eq_none_iff {u v : Fin N} :
    nextVertex K.faces u v = none ↔ ¬ K.IsInteriorDart u v := by
  rw [nextVertex_def, List.find?_eq_none]; simp [List.mem_finRange]

/-- On an interior dart `(u, v)` of `(u, v, w)`, `rawFaceStep` sends `(u, v)` to `(v, w)`. -/
lemma rawFaceStep_of_hasOrientedTriangle {u v w : Fin N} (h : K.HasOrientedTriangle u v w) :
    rawFaceStep K.faces K.n_le_N (u, v) = (v, w) := by
  rw [rawFaceStep_def, (K.nextVertex_eq_some_iff).mpr h]

/-- On an exterior dart `(v_{i+1}, v_i)`, `rawFaceStep` advances clockwise to `(v_i, v_{i-1})`. -/
lemma rawFaceStep_exterior (i : Fin n) :
    rawFaceStep K.faces K.n_le_N (K.boundaryVertex (finRotate n i), K.boundaryVertex i) =
      (K.boundaryVertex i, K.boundaryVertex ((finRotate n).symm i)) := by
  have hnone : nextVertex K.faces (K.boundaryVertex (finRotate n i)) (K.boundaryVertex i) = none :=
    (K.nextVertex_eq_none_iff).mpr (K.exterior_not_mem_face i)
  rw [rawFaceStep_def, hnone]
  simp only [val_boundaryVertex, i.2, ↓reduceDIte]
  refine Prod.ext rfl (Fin.ext ?_)
  by_cases h0 : i.1 = 0 <;> simp only [h0, ↓reduceIte, val_boundaryVertex, finRotate_symm_val]

/-- `rawFaceStep` maps every dart of `K` to a dart of `K`. -/
lemma rawFaceStep_isDart {u v : Fin N} (h : K.IsDart u v) :
    K.IsDart (rawFaceStep K.faces K.n_le_N (u, v)).1 (rawFaceStep K.faces K.n_le_N (u, v)).2 := by
  rcases h with ⟨w, hw⟩ | ⟨i, rfl, rfl⟩
  · rw [K.rawFaceStep_of_hasOrientedTriangle hw]; exact Or.inl ⟨u, K.hasOrientedTriangle_cyclic hw⟩
  · change K.IsDart (rawFaceStep K.faces K.n_le_N
        (K.boundaryVertex (finRotate n i), K.boundaryVertex i)).1
      (rawFaceStep K.faces K.n_le_N (K.boundaryVertex (finRotate n i), K.boundaryVertex i)).2
    rw [K.rawFaceStep_exterior i]
    exact Or.inr ⟨(finRotate n).symm i,
      Fin.ext (congrArg Fin.val ((finRotate n).apply_symm_apply i)).symm, rfl⟩

/-- Dart reversal involution `(u, v) ↦ (v, u)` on `K.Dart`. -/
@[expose]
def alpha : Perm K.Dart where
  toFun d := ⟨d.head, d.tail, K.dart_symm d.tail d.head d.isDart⟩
  invFun d := ⟨d.head, d.tail, K.dart_symm d.tail d.head d.isDart⟩
  left_inv d := by cases d; rfl
  right_inv d := by cases d; rfl

/-- Definitional unfolding of `DiskTriangulationComplex.alpha`. -/
lemma alpha_def (d : K.Dart) :
    K.alpha d = ⟨d.head, d.tail, K.dart_symm d.tail d.head d.isDart⟩ := rfl

/-- Tail vertex of `K.alpha d`. -/
@[simp, grind =] lemma alpha_tail (d : K.Dart) : (K.alpha d).tail = d.head := rfl

/-- Head vertex of `K.alpha d`. -/
@[simp, grind =] lemma alpha_head (d : K.Dart) : (K.alpha d).head = d.tail := rfl

/-- Ordered pair evaluation of `DiskTriangulationComplex.alpha`. -/
@[simp, grind =] lemma alpha_toProd (d : K.Dart) :
    (K.alpha d).toProd = (d.head, d.tail) := rfl

/-- `DiskTriangulationComplex.alpha` is an involution. -/
@[simp, grind =] lemma alpha_alpha (d : K.Dart) : K.alpha (K.alpha d) = d := by cases d; rfl

/-- Face permutation on `K.Dart`, sending each interior dart `(u, v)` of `(u, v, w)` to `(v, w)`
and each exterior boundary dart `(v_{i+1}, v_i)` to `(v_i, v_{i-1})`. -/
@[expose]
noncomputable def phi : Perm K.Dart :=
  Equiv.ofBijective
    (fun d : K.Dart ↦
      ⟨(rawFaceStep K.faces K.n_le_N d.toProd).1,
       (rawFaceStep K.faces K.n_le_N d.toProd).2, K.rawFaceStep_isDart d.isDart⟩)
    (Finite.injective_iff_bijective.mp fun d₁ d₂ hEq ↦ by
      have hstep : rawFaceStep K.faces K.n_le_N d₁.toProd =
          rawFaceStep K.faces K.n_le_N d₂.toProd :=
        Prod.ext (congrArg Dart.tail hEq) (congrArg Dart.head hEq)
      have hext_not : ∀ (u v : Fin N) (i : Fin n), K.IsInteriorDart u v →
          rawFaceStep K.faces K.n_le_N (u, v) ≠
            rawFaceStep K.faces K.n_le_N
              (K.boundaryVertex (finRotate n i), K.boundaryVertex i) := by
        rintro u v i ⟨w, hw⟩ he
        rw [K.rawFaceStep_of_hasOrientedTriangle hw, K.rawFaceStep_exterior i] at he
        obtain ⟨hv, hw'⟩ := Prod.mk.inj he
        have hint :
            K.IsInteriorDart (K.boundaryVertex i) (K.boundaryVertex ((finRotate n).symm i)) :=
          ⟨u, hv ▸ hw' ▸ K.hasOrientedTriangle_cyclic hw⟩
        exact K.not_isInteriorDart_of_isExterior
          ⟨(finRotate n).symm i,
            Fin.ext (congrArg Fin.val ((finRotate n).apply_symm_apply i)).symm, rfl⟩ hint
      rcases d₁ with ⟨u₁, v₁, h₁⟩; rcases d₂ with ⟨u₂, v₂, h₂⟩
      dsimp only [Dart.toProd] at hstep
      have hpair : (u₁, v₁) = (u₂, v₂) := by
        rcases h₁ with ⟨w₁, hw₁⟩ | ⟨i₁, hi₁, hj₁⟩ <;> rcases h₂ with ⟨w₂, hw₂⟩ | ⟨i₂, hi₂, hj₂⟩
        · rw [K.rawFaceStep_of_hasOrientedTriangle hw₁, K.rawFaceStep_of_hasOrientedTriangle hw₂]
            at hstep
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep
          exact Prod.ext (K.hasOrientedTriangle_unique (K.hasOrientedTriangle_cyclic hw₁)
            (K.hasOrientedTriangle_cyclic hw₂)) rfl
        · exfalso; rw [hi₂, hj₂] at hstep
          exact hext_not u₁ v₁ i₂ ⟨w₁, hw₁⟩ hstep
        · exfalso; rw [hi₁, hj₁] at hstep
          exact hext_not u₂ v₂ i₁ ⟨w₂, hw₂⟩ hstep.symm
        · rw [hi₁, hj₁, hi₂, hj₂] at hstep
          change rawFaceStep K.faces K.n_le_N
              (K.boundaryVertex (finRotate n i₁), K.boundaryVertex i₁) =
            rawFaceStep K.faces K.n_le_N
              (K.boundaryVertex (finRotate n i₂), K.boundaryVertex i₂) at hstep
          rw [K.rawFaceStep_exterior i₁, K.rawFaceStep_exterior i₂] at hstep
          have hi := K.boundaryVertex_injective (Prod.mk.inj hstep).1
          exact Prod.ext (by rw [hi₁, hi₂, hi]) (by rw [hj₁, hj₂, hi])
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      rfl)

/-- Definitional unfolding of `DiskTriangulationComplex.phi`. -/
lemma phi_def (d : K.Dart) :
    K.phi d =
      ⟨(rawFaceStep K.faces K.n_le_N d.toProd).1,
       (rawFaceStep K.faces K.n_le_N d.toProd).2, K.rawFaceStep_isDart d.isDart⟩ := rfl

/-- Ordered pair evaluation of `DiskTriangulationComplex.phi`. -/
lemma phi_toProd (d : K.Dart) :
    (K.phi d).toProd = rawFaceStep K.faces K.n_le_N d.toProd := rfl

/-- The tail of `K.phi d` equals the head of `d`. -/
@[simp, grind =] lemma phi_tail (d : K.Dart) : (K.phi d).tail = d.head := by
  rcases d with ⟨u, v, h⟩
  rcases h with ⟨w, hw⟩ | ⟨i, hi, hj⟩
  · change (rawFaceStep K.faces K.n_le_N (u, v)).1 = v
    rw [K.rawFaceStep_of_hasOrientedTriangle hw]
  · change (rawFaceStep K.faces K.n_le_N (u, v)).1 = v
    rw [hi, hj]; exact congrArg Prod.fst (K.rawFaceStep_exterior i)

/-- Vertex-rotation permutation `K.rho := K.phi * K.alpha`, rotating outgoing darts around their
shared tail vertex. -/
@[expose]
noncomputable def rho : Perm K.Dart := K.phi * K.alpha

/-- Definitional unfolding of `DiskTriangulationComplex.rho`. -/
lemma rho_def : K.rho = K.phi * K.alpha := rfl

/-- Ordered pair evaluation of `DiskTriangulationComplex.rho`. -/
lemma rho_toProd (d : K.Dart) :
    (K.rho d).toProd = rawRotStep K.faces K.n_le_N d.toProd := rfl

/-- Ordered pair evaluation of natural powers of `DiskTriangulationComplex.rho`. -/
lemma rho_pow_toProd (k : ℕ) (d : K.Dart) :
    ((K.rho ^ k) d).toProd = (rawRotStep K.faces K.n_le_N)^[k] d.toProd := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', rho_toProd, ih]

/-- `DiskTriangulationComplex.rho` preserves the tail vertex of every dart. -/
@[simp, grind =] lemma rho_tail (d : K.Dart) : (K.rho d).tail = d.tail := by
  change (K.phi (K.alpha d)).tail = d.tail; rw [K.phi_tail, K.alpha_head]

/-- Every natural power of `DiskTriangulationComplex.rho` preserves the tail vertex. -/
@[simp, grind =] lemma rho_pow_tail (k : ℕ) (d : K.Dart) :
    ((K.rho ^ k) d).tail = d.tail := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, K.rho_tail, ih]

/-- Two darts of `K` lie in the same `K.rho`-cycle iff they share the same tail vertex. -/
theorem rho_sameCycle_iff (d₁ d₂ : K.Dart) : K.rho.SameCycle d₁ d₂ ↔ d₁.tail = d₂.tail := by
  constructor
  · intro h; obtain ⟨k, hk⟩ := h.exists_nat_pow_eq; rw [← hk, K.rho_pow_tail]
  · intro htail
    rcases d₁ with ⟨u, v₁, h₁⟩; rcases d₂ with ⟨u', v₂, h₂⟩
    dsimp only at htail; subst htail
    obtain ⟨k, hk⟩ := K.vertex_single_orbit u v₁ v₂ h₁ h₂
    exact ⟨(k : ℤ), by
      rw [zpow_natCast]
      have hp := (K.rho_pow_toProd k ⟨u, v₁, h₁⟩).trans hk
      exact Dart.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

end BasicAPI

/-! ### Section 2: Combinatorial Double-Counting, Vertex Bounds, and Finiteness -/

section Counting

variable (K : DiskTriangulationComplex n N)

private def faceDartOfIndex (t : Fin N × Fin N × Fin N) : Fin 3 → Fin N × Fin N
  | ⟨0, _⟩ => (t.1, t.2.1)
  | ⟨1, _⟩ => (t.2.1, t.2.2)
  | ⟨2, _⟩ => (t.2.2, t.1)

private lemma faceDartOfIndex_isInterior {t : Fin N × Fin N × Fin N} (ht : t ∈ K.faces)
    (k : Fin 3) : K.IsInteriorDart (faceDartOfIndex t k).1 (faceDartOfIndex t k).2 := by
  fin_cases k
  · exact ⟨t.2.2, Or.inl ht⟩
  · exact ⟨t.1, Or.inr (Or.inr ht)⟩
  · exact ⟨t.2.1, Or.inr (Or.inl ht)⟩

private noncomputable def faceDartEquiv :
    K.faces × Fin 3 ≃ {d : K.Dart // K.IsInteriorDart d.tail d.head} :=
  Equiv.ofBijective
    (fun p ↦ ⟨⟨(faceDartOfIndex p.1.1 p.2).1, (faceDartOfIndex p.1.1 p.2).2,
        Or.inl (K.faceDartOfIndex_isInterior p.1.2 p.2)⟩,
      K.faceDartOfIndex_isInterior p.1.2 p.2⟩)
    ⟨by
      rintro ⟨⟨t₁, ht₁⟩, k₁⟩ ⟨⟨t₂, ht₂⟩, k₂⟩ hEq
      have hpair : faceDartOfIndex t₁ k₁ = faceDartOfIndex t₂ k₂ :=
        congrArg (fun d : {d : K.Dart // K.IsInteriorDart d.tail d.head} ↦ d.1.toProd) hEq
      have hthd : ∀ (t : Fin N × Fin N × Fin N) (k : Fin 3),
          TriangleHasDart t (faceDartOfIndex t k).1 (faceDartOfIndex t k).2 := by
        intro t k; fin_cases k
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      have ht_eq := K.dart_unique_face t₁ ht₁ t₂ ht₂ _ _ (hthd t₁ k₁) (hpair ▸ hthd t₂ k₂)
      subst ht_eq; rcases t₁ with ⟨a, b, c⟩
      obtain ⟨h1, h2, h3⟩ := K.face_distinct (a, b, c) ht₁
      refine Prod.ext rfl ?_
      fin_cases k₁ <;> fin_cases k₂
      · rfl
      · exact absurd (Prod.mk.inj hpair).1 h1
      · exact absurd (Prod.mk.inj hpair).1 h3.symm
      · exact absurd (Prod.mk.inj hpair).1 h1.symm
      · rfl
      · exact absurd (Prod.mk.inj hpair).1 h2
      · exact absurd (Prod.mk.inj hpair).1 h3
      · exact absurd (Prod.mk.inj hpair).1 h2.symm
      · rfl,
     by
      rintro ⟨⟨u, v, _⟩, w, hw⟩
      rcases hw with hw | hw | hw
      · exact ⟨(⟨(u, v, w), hw⟩, 0), rfl⟩
      · exact ⟨(⟨(v, w, u), hw⟩, 2), rfl⟩
      · exact ⟨(⟨(w, u, v), hw⟩, 1), rfl⟩⟩

private noncomputable def extDartEquiv : Fin n ≃ {d : K.Dart // K.IsExterior d.tail d.head} :=
  Equiv.ofBijective
    (fun i ↦ ⟨⟨K.boundaryVertex (finRotate n i), K.boundaryVertex i, Or.inr ⟨i, rfl, rfl⟩⟩,
      ⟨i, rfl, rfl⟩⟩)
    ⟨fun _ _ h ↦ K.boundaryVertex_injective (congrArg (fun d ↦ d.1.head) h),
     fun ⟨⟨_, _, _⟩, i, hi1, hi2⟩ ↦ ⟨i, Subtype.ext (Dart.ext hi1.symm hi2.symm)⟩⟩

/-- **Combinatorial half-edge double-counting**: the total number of darts of `K` equals
$3|F| + n$. -/
theorem card_dart : Fintype.card K.Dart = 3 * K.faces.card + n := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K.Dart))
    (p := fun d : K.Dart ↦ K.IsInteriorDart d.tail d.head)
  have hint : (Finset.univ.filter fun d : K.Dart ↦ K.IsInteriorDart d.tail d.head).card =
      3 * K.faces.card := by
    rw [← Fintype.card_subtype (fun d : K.Dart ↦ K.IsInteriorDart d.tail d.head),
      ← Fintype.card_congr K.faceDartEquiv, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin, mul_comm]
  have hext : (Finset.univ.filter fun d : K.Dart ↦ ¬ K.IsInteriorDart d.tail d.head).card = n := by
    have hfilt : (Finset.univ.filter fun d : K.Dart ↦ ¬ K.IsInteriorDart d.tail d.head) =
        Finset.univ.filter fun d : K.Dart ↦ K.IsExterior d.tail d.head := by
      ext d; simp [K.not_isInteriorDart_iff_isExterior]
    rw [hfilt, ← Fintype.card_subtype (fun d : K.Dart ↦ K.IsExterior d.tail d.head),
      ← Fintype.card_congr K.extDartEquiv, Fintype.card_fin]
  rw [← Finset.card_univ, ← hpart, hint, hext]

/-- Every disk triangulation complex has at least one triangle. -/
theorem faces_card_pos : 0 < K.faces.card := by
  obtain ⟨w, hw⟩ := K.boundary_mem_face ⟨0, by have := K.three_le_n; omega⟩
  rcases hw with hw | hw | hw <;> exact Finset.card_pos.mpr ⟨_, hw⟩

/-- Every vertex of `K` is the tail of at least one interior dart. -/
theorem exists_isInteriorDart_of_vertex (u : Fin N) : ∃ v : Fin N, K.IsInteriorDart u v := by
  by_cases hu : u.1 < n
  · exact ⟨K.boundaryVertex (finRotate n ⟨u.1, hu⟩), K.boundary_mem_face ⟨u.1, hu⟩⟩
  · have h0 : 0 < n := by have := K.three_le_n; omega
    have hstep : ∀ {y : Fin N}, K.graph.Walk u y → u ≠ y → ∃ w, K.IsDart u w := fun p hne ↦ by
      cases p with
      | nil => exact absurd rfl hne
      | @cons _ w _ hadj _ => exact ⟨w, K.graph_adj_iff.mp hadj⟩
    obtain ⟨p⟩ := K.connected u (K.boundaryVertex ⟨0, h0⟩)
    obtain ⟨w, hw⟩ := hstep p (fun heq ↦ hu (by rw [heq]; exact h0))
    rcases hw with hint | ⟨i, hi, _⟩
    · exact ⟨w, hint⟩
    · exact absurd (by rw [hi]; exact (finRotate n i).2) hu

/-- Every disk triangulation complex satisfies the vertex bound $N \le 3|F|$. -/
theorem le_three_mul_faces_card : N ≤ 3 * K.faces.card := by
  classical
  have hsurj : Function.Surjective
      (fun d : {d : K.Dart // K.IsInteriorDart d.tail d.head} ↦ d.1.tail) := fun u ↦ by
    obtain ⟨v, hv⟩ := K.exists_isInteriorDart_of_vertex u
    exact ⟨⟨⟨u, v, Or.inl hv⟩, hv⟩, rfl⟩
  have hle := Fintype.card_le_of_surjective _ hsurj
  rw [Fintype.card_fin, ← Fintype.card_congr K.faceDartEquiv, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, mul_comm] at hle
  exact hle

/-- Decidable equality on `DiskTriangulationComplex n N` via face sets. -/
instance instDecidableEq : DecidableEq (DiskTriangulationComplex n N) :=
  fun K₁ K₂ ↦ decidable_of_iff (K₁.faces = K₂.faces) DiskTriangulationComplex.ext_iff.symm

/-- Finiteness of `DiskTriangulationComplex n N` via injection into
`Finset (Fin N × Fin N × Fin N)`. -/
noncomputable instance instFintype : Fintype (DiskTriangulationComplex n N) :=
  Fintype.ofInjective (fun K : DiskTriangulationComplex n N ↦ K.faces)
    (fun _ _ h ↦ DiskTriangulationComplex.ext h)

/-- For fixed `n`, `N`, and `F`, there are finitely many complexes with `F` faces. -/
theorem finite_complexes_of_faces_card_eq (n N F : ℕ) :
    {K : DiskTriangulationComplex n N | K.faces.card = F}.Finite := Set.toFinite _

/-- For fixed boundary size `n` and face count `F`, only finitely many vertex counts `N` admit a
`DiskTriangulationComplex n N` with `F` faces. -/
theorem finite_vertices_of_faces_card_eq (n F : ℕ) :
    {N : ℕ | ∃ K : DiskTriangulationComplex n N, K.faces.card = F}.Finite :=
  (Set.finite_Iic (3 * F)).subset fun _ ⟨K, hF⟩ ↦ hF ▸ K.le_three_mul_faces_card

end Counting

/-! ### Section 3: Characteristic-Free Half-Edge Shoelace Cancellation -/

section Shoelace

variable {R V M P : Type*}
variable [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddTorsor V P]

/-- Characteristic-free cancellation of an antisymmetric edge weight summed over any
`K.alpha`-invariant set of darts. -/
lemma sum_filter_alpha_inv_eq_zero (K : DiskTriangulationComplex n N)
    (Q : K.Dart → Prop) [DecidablePred Q] (hQ : ∀ d : K.Dart, Q (K.alpha d) ↔ Q d)
    (g : Fin N → Fin N → M) (hg : ∀ u v : Fin N, g u v + g v u = 0) :
    ∑ d ∈ Finset.univ.filter Q, g d.tail d.head = 0 := by
  let A : Finset K.Dart := Finset.univ.filter fun d ↦ Q d ∧ d.tail < d.head
  let B : Finset K.Dart := Finset.univ.filter fun d ↦ Q d ∧ d.head < d.tail
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hA hB ↦
    lt_asymm (Finset.mem_filter.mp hA).2.2 (Finset.mem_filter.mp hB).2.2
  have hunion : A ∪ B = Finset.univ.filter Q := by
    ext d; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
    rcases lt_or_gt_of_ne (K.ne_of_isDart d.isDart) with hlt | hgt
    exacts [Or.inl ⟨h, hlt⟩, Or.inr ⟨h, hgt⟩]
  have hB : ∑ d ∈ B, g d.tail d.head = ∑ d ∈ A, g d.head d.tail :=
    (Finset.sum_bij (fun (d : K.Dart) _ ↦ K.alpha d)
      (fun d hd ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hQ d).mpr (Finset.mem_filter.mp hd).2.1,
          (Finset.mem_filter.mp hd).2.2⟩)
      (fun _ _ _ _ hEq ↦ K.alpha.injective hEq)
      (fun d hd ↦ ⟨K.alpha d, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hQ d).mpr (Finset.mem_filter.mp hd).2.1,
          (Finset.mem_filter.mp hd).2.2⟩, K.alpha_alpha d⟩)
      (fun _ _ ↦ rfl)).symm
  rw [← hunion, Finset.sum_union hdisj, hB, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun d _ ↦ hg d.tail d.head

/-- Expansion of `Polygon.shoelace ω` of a $3$-gon `(a, b, c)` relative to an arbitrary basepoint
`p₀`. -/
lemma shoelace_triangle_eq_edge_sum {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0)
    (p₀ : P) (a b c : P) :
    (Polygon.mk ![a, b, c]).shoelace ω =
      ω (a -ᵥ p₀) (b -ᵥ p₀) + ω (b -ᵥ p₀) (c -ᵥ p₀) + ω (c -ᵥ p₀) (a -ᵥ p₀) := by
  rw [Polygon.shoelace_eq_shoelaceAt hω p₀, Polygon.shoelaceAt_def, Fin.sum_univ_three]
  have hrot : finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 := by decide
  rw [hrot.1, hrot.2.1, hrot.2.2]; simp [add_assoc]

/-- Cyclic shift of vertices preserves `Polygon.shoelace` of a $3$-gon. -/
lemma shoelace_triangle_cyclic {ω : V →ₗ[R] V →ₗ[R] M} (a b c : P) :
    (Polygon.mk ![b, c, a]).shoelace ω = (Polygon.mk ![a, b, c]).shoelace ω := by
  have hrot : (Polygon.mk ![a, b, c]).rotate = Polygon.mk ![b, c, a] :=
    congrArg Polygon.mk (funext fun i ↦ by
      rw [Polygon.rotate_apply]
      have h0 : finRotate 3 0 = 1 := by decide
      have h1 : finRotate 3 1 = 2 := by decide
      have h2 : finRotate 3 2 = 0 := by decide
      fin_cases i <;> simp [h0, h1, h2])
  rw [← hrot, Polygon.shoelace_rotate]

/-- **Characteristic-free half-edge shoelace cancellation**: over any commutative ring $R$,
alternating bilinear map $\omega : V \to_R V \to_R M$, $V$-torsor $P$, and vertex map
$\nu : \mathrm{Fin}\,N \to P$, the sum of `Polygon.shoelace ω` over all oriented faces of `K`
equals `Polygon.shoelace ω` of the counterclockwise boundary $n$-gon. -/
theorem sum_faces_shoelace_eq_boundary (K : DiskTriangulationComplex n N)
    {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (ν : Fin N → P) :
    ∑ t ∈ K.faces, (Polygon.mk ![ν t.1, ν t.2.1, ν t.2.2]).shoelace ω =
      (K.boundaryPolygon.map ν).shoelace ω := by
  classical
  let p₀ : P := Classical.arbitrary P
  let g : Fin N → Fin N → M := fun u v ↦ ω (ν u -ᵥ p₀) (ν v -ᵥ p₀)
  have hg : ∀ u v : Fin N, g u v + g v u = 0 := fun u v ↦ by
    dsimp only [g]; rw [← LinearMap.IsAlt.neg hω (ν u -ᵥ p₀) (ν v -ᵥ p₀), add_neg_cancel]
  have htot : ∑ d : K.Dart, g d.tail d.head = 0 := by
    simpa using K.sum_filter_alpha_inv_eq_zero (fun _ ↦ True) (fun _ ↦ Iff.rfl) g hg
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset K.Dart))
    (p := fun d : K.Dart ↦ K.IsInteriorDart d.tail d.head) (f := fun d : K.Dart ↦ g d.tail d.head)
  have hint_sum : ∑ d ∈ Finset.univ.filter (fun d : K.Dart ↦ K.IsInteriorDart d.tail d.head),
      g d.tail d.head = ∑ t ∈ K.faces, (Polygon.mk ![ν t.1, ν t.2.1, ν t.2.2]).shoelace ω := by
    have hbij : ∑ p : K.faces × Fin 3,
        g (faceDartOfIndex p.1.1 p.2).1 (faceDartOfIndex p.1.1 p.2).2 =
        ∑ d ∈ Finset.univ.filter (fun d : K.Dart ↦ K.IsInteriorDart d.tail d.head),
          g d.tail d.head :=
      Finset.sum_bij (fun p _ ↦ (K.faceDartEquiv p).1)
        (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (K.faceDartEquiv p).2⟩)
        (fun _ _ _ _ h ↦ K.faceDartEquiv.injective (Subtype.ext h))
        (fun d hd ↦ ⟨K.faceDartEquiv.symm ⟨d, (Finset.mem_filter.mp hd).2⟩, Finset.mem_univ _,
          congrArg Subtype.val (K.faceDartEquiv.apply_symm_apply _)⟩)
        (fun _ _ ↦ rfl)
    rw [← hbij, Fintype.sum_prod_type, Finset.sum_coe_sort K.faces
      (fun t ↦ ∑ y : Fin 3, g (faceDartOfIndex t y).1 (faceDartOfIndex t y).2)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fin.sum_univ_three, shoelace_triangle_eq_edge_sum hω p₀]; rfl
  have hext_sum : ∑ d ∈ Finset.univ.filter (fun d : K.Dart ↦ ¬ K.IsInteriorDart d.tail d.head),
      g d.tail d.head = -(K.boundaryPolygon.map ν).shoelace ω := by
    have hbij : ∑ i : Fin n, g (K.boundaryVertex (finRotate n i)) (K.boundaryVertex i) =
        ∑ d ∈ Finset.univ.filter (fun d : K.Dart ↦ ¬ K.IsInteriorDart d.tail d.head),
          g d.tail d.head :=
      Finset.sum_bij (fun i _ ↦ (K.extDartEquiv i).1)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          K.not_isInteriorDart_of_isExterior (K.extDartEquiv i).2⟩)
        (fun _ _ _ _ h ↦ K.extDartEquiv.injective (Subtype.ext h))
        (fun d hd ↦ ⟨K.extDartEquiv.symm ⟨d, (K.not_isInteriorDart_iff_isExterior d).mp
          (Finset.mem_filter.mp hd).2⟩, Finset.mem_univ _,
          congrArg Subtype.val (K.extDartEquiv.apply_symm_apply _)⟩)
        (fun _ _ ↦ rfl)
    rw [← hbij, (K.boundaryPolygon.map ν).shoelace_eq_shoelaceAt hω p₀, Polygon.shoelaceAt_def,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polygon.map_apply, boundaryPolygon_apply]
    exact eq_neg_of_add_eq_zero_left (hg _ _)
  rw [hint_sum, hext_sum, htot] at hpart
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hpart)

end Shoelace

end DiskTriangulationComplex

end

end PaperLib
