module

public import PaperLib.Geometry.Euclidean.EnclosedDelaunay

import Mathlib.Data.Sym.Card

/-!
# Strict Oriented Planar Triangulations and Diagonal Flips

This module develops oriented combinatorial disk triangulations, Euler edge and triangle counts,
diagonal flips, and explicit five-vertex Delaunay and flip realizations.

1. **Oriented triangles and strict triangulations** (`OrientedTriangle`, `StrictTriangulation`):
   cyclic-shift classes of injective triples with directed/undirected edges, Euler counts
   `|F_int| = 2 * |V| - 5` and `|E| = 3 * |V| - 6` (`2 * n + 1` and `3 * n + 3` for `n` interior).
2. **Diagonal flips** (`IsFlipPair`): symmetry (`IsFlipPair.symm`), shared edge characterization
   (`IsFlipPair.inter_edges_eq_erase`), and shared edge counts `|E₁ ∩ E₂| = |E₁| - 1` (`3 * n + 2`).
3. **Explicit `Fin 5` realizations**: Delaunay-generic five-site realization (`fin5Triangulation`,
   `fin5EnclosedConfig`, `fin5EnclosedConfig_isDelaunayGeneric`, `fin5Triangulation_delaunay_edges`)
   and combinatorial diagonal flip witness (`fin5FlippedTriangulation`, `fin5_isFlipPair`).

## Main declarations

`OrientedTriangle`, `StrictTriangulation`, `StrictTriangulation.two_mul_card_edges_eq`,
`StrictTriangulation.card_tris`, `StrictTriangulation.card_edges`,
`StrictTriangulation.card_tris_add_three`, `StrictTriangulation.card_edges_add_three`,
`IsFlipPair`, `IsFlipPair.symm`, `IsFlipPair.inter_edges_eq_erase`, `IsFlipPair.card_inter_edges`,
`IsFlipPair.card_inter_edges_add_three`, `fin5Edges`, `fin5Tris`, `fin5Triangulation`, `fin5Pos`,
`fin5EnclosedConfig`, `fin5EnclosedConfig_isDelaunayGeneric`, `fin5Triangulation_delaunay_edges`,
`fin5FlippedEdges`, `fin5FlippedTris`, `fin5FlippedTriangulation`, `fin5_isFlipPair` (all in
namespace `EuclideanGeometry`).
-/

public section

namespace EuclideanGeometry

open PaperLib.EuclideanGeometry

universe u

section PlanarTriangulations

private def orientedTriangleSetoid (V : Type u) :
    Setoid {f : Fin 3 → V // Function.Injective f} where
  r f g := ∃ k : Fin 3, ∀ i : Fin 3, f.1 i = g.1 (i + k)
  iseqv := ⟨fun _ ↦ ⟨0, fun i ↦ by simp⟩,
    fun ⟨k, hk⟩ ↦ ⟨-k, fun i ↦ by
      have h := hk (i + -k); simp only [add_assoc, neg_add_cancel, add_zero] at h; exact h.symm⟩,
    fun ⟨k₁, h1⟩ ⟨k₂, h2⟩ ↦ ⟨k₁ + k₂, fun i ↦ by rw [h1 i, h2 (i + k₁), add_assoc]⟩⟩

private instance instDecidableRelOrientedTriangle {V : Type u} [DecidableEq V] :
    DecidableRel (orientedTriangleSetoid V).r := fun f g ↦
  inferInstanceAs (Decidable (∃ k : Fin 3, ∀ i : Fin 3, f.1 i = g.1 (i + k)))

/-- An oriented triangle on vertex type `V`: an equivalence class of injective triples
`Fin 3 → V` modulo cyclic rotation. -/
def OrientedTriangle (V : Type u) : Type u := Quotient (orientedTriangleSetoid V)

/-- Decidable equality on `OrientedTriangle`. -/
def OrientedTriangle.decidableEq {V : Type u} [DecidableEq V] :
    DecidableEq (OrientedTriangle V) := Quotient.decidableEq

instance instDecidableEqOrientedTriangle {V : Type u} [DecidableEq V] :
    DecidableEq (OrientedTriangle V) := OrientedTriangle.decidableEq

/-- Construct an `OrientedTriangle` from an injective map `Fin 3 → V`. -/
def OrientedTriangle.ofVec {V : Type u} (f : Fin 3 → V) (hf : Function.Injective f) :
    OrientedTriangle V := ⟦⟨f, hf⟩⟧

/-- Construct an `OrientedTriangle` from three pairwise distinct vertices `(a, b, c)`. -/
def OrientedTriangle.mk {V : Type u} (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    OrientedTriangle V :=
  OrientedTriangle.ofVec ![a, b, c] fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all

/-- Cyclic invariance `(a, b, c) = (b, c, a)`. -/
theorem OrientedTriangle.mk_cyclic {V : Type u} (a b c : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    OrientedTriangle.mk a b c hab hbc hca = OrientedTriangle.mk b c a hbc hca hab :=
  Quotient.sound ⟨2, fun i ↦ by fin_cases i <;> rfl⟩

/-- Every `OrientedTriangle` is represented by some triple `(a, b, c)` of pairwise distinct
vertices. -/
theorem OrientedTriangle.exists_mk {V : Type u} (t : OrientedTriangle V) :
    ∃ (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a),
      t = OrientedTriangle.mk a b c hab hbc hca := by
  rcases Quotient.exists_rep t with ⟨⟨f, hf⟩, rfl⟩
  exact ⟨f 0, f 1, f 2, hf.ne (by decide), hf.ne (by decide), hf.ne (by decide),
    Quotient.sound ⟨0, fun i ↦ by fin_cases i <;> rfl⟩⟩

/-- Predicate asserting that `(u, v)` is a directed boundary edge of `t`. -/
def OrientedTriangle.hasDirectedEdge {V : Type u} (t : OrientedTriangle V) (u v : V) : Prop :=
  Quotient.liftOn t (fun f ↦ ∃ i : Fin 3, f.1 i = u ∧ f.1 (i + 1) = v)
    fun _ _ ⟨k, hk⟩ ↦ propext ⟨fun ⟨i, h1, h2⟩ ↦ ⟨i + k, (hk i).symm.trans h1,
        by rw [add_right_comm]; exact (hk (i + 1)).symm.trans h2⟩,
      fun ⟨j, h1, h2⟩ ↦ ⟨j - k, (hk (j - k)).trans (by simpa [sub_add_cancel] using h1), by
        have h := hk (j - k + 1); have hjk : ∀ a b : Fin 3, a - b + 1 + b = a + 1 := by decide
        rw [hjk j k] at h; exact h.trans h2⟩⟩

/-- Decidability of `OrientedTriangle.hasDirectedEdge`. -/
def OrientedTriangle.decidableHasDirectedEdge {V : Type u} [DecidableEq V]
    (t : OrientedTriangle V) (u v : V) : Decidable (t.hasDirectedEdge u v) :=
  Quotient.recOnSubsingleton t fun f ↦
    inferInstanceAs (Decidable (∃ i : Fin 3, f.1 i = u ∧ f.1 (i + 1) = v))

instance instDecidableHasDirectedEdge {V : Type u} [DecidableEq V]
    (t : OrientedTriangle V) (u v : V) : Decidable (t.hasDirectedEdge u v) :=
  t.decidableHasDirectedEdge u v

/-- Directed boundary edge characterization for `OrientedTriangle.ofVec`. -/
@[simp, grind =] theorem OrientedTriangle.hasDirectedEdge_ofVec {V : Type u} (f : Fin 3 → V)
    (hf : Function.Injective f) (u v : V) :
    (OrientedTriangle.ofVec f hf).hasDirectedEdge u v ↔
      ∃ i : Fin 3, f i = u ∧ f (i + 1) = v := Iff.rfl

/-- Directed boundary edge characterization for `OrientedTriangle.mk`. -/
@[simp, grind =] theorem OrientedTriangle.hasDirectedEdge_mk {V : Type u} (a b c : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (u v : V) :
    (OrientedTriangle.mk a b c hab hbc hca).hasDirectedEdge u v ↔
      (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a) := by
  change (∃ i : Fin 3, (![a, b, c] : Fin 3 → V) i = u ∧
    (![a, b, c] : Fin 3 → V) (i + 1) = v) ↔ _
  refine ⟨fun ⟨i, hi1, hi2⟩ ↦ by subst hi1 hi2; fin_cases i <;> simp, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  exacts [⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩, ⟨2, rfl, rfl⟩]

/-- Endpoints of any directed boundary edge of an `OrientedTriangle` are distinct. -/
theorem OrientedTriangle.hasDirectedEdge_ne {V : Type u} {t : OrientedTriangle V} {u v : V}
    (h : t.hasDirectedEdge u v) : u ≠ v := by
  rcases Quotient.exists_rep t with ⟨⟨f, hf⟩, rfl⟩
  rcases h with ⟨i, rfl, rfl⟩; exact hf.ne (by fin_cases i <;> decide)

/-- An `OrientedTriangle` never contains both `(u, v)` and `(v, u)` as directed edges. -/
theorem OrientedTriangle.not_hasDirectedEdge_swap {V : Type u} {t : OrientedTriangle V} {u v : V}
    (h : t.hasDirectedEdge u v) : ¬ t.hasDirectedEdge v u := by
  rcases Quotient.exists_rep t with ⟨⟨f, hf⟩, rfl⟩
  rintro ⟨j, hj1, hj2⟩; rcases h with ⟨i, hi1, hi2⟩
  have h1 : j = i + 1 := hf (hj1.trans hi2.symm); have h2 : j + 1 = i := hf (hj2.trans hi1.symm)
  subst h1; fin_cases i <;> simp at h2

/-- Extensionality for `OrientedTriangle`: two oriented triangles with the same directed
boundary edges are equal. -/
@[ext] theorem OrientedTriangle.ext {V : Type u} {t₁ t₂ : OrientedTriangle V}
    (h : ∀ u v, t₁.hasDirectedEdge u v ↔ t₂.hasDirectedEdge u v) : t₁ = t₂ := by
  rcases Quotient.exists_rep t₁ with ⟨⟨f, hf⟩, rfl⟩
  rcases Quotient.exists_rep t₂ with ⟨⟨g, hg⟩, rfl⟩
  rcases (h (f 0) (f 1)).mp ⟨0, rfl, rfl⟩ with ⟨k, hk0, hk1⟩
  rcases (h (f 1) (f 2)).mp ⟨1, rfl, rfl⟩ with ⟨j, hj1, hj2⟩
  have hjk : j = k + 1 := hg (hj1.trans hk1.symm); subst hjk
  refine Quotient.sound ⟨k, fun i ↦ ?_⟩
  have h1 : ∀ a : Fin 3, (1 : Fin 3) + a = a + 1 := by decide
  have h2 : ∀ a : Fin 3, (2 : Fin 3) + a = a + 1 + 1 := by decide
  fin_cases i
  exacts [by simpa using hk0.symm, by simpa [h1 k] using hk1.symm, by simpa [h2 k] using hj2.symm]

/-- The `3`-element set of undirected edges of an `OrientedTriangle`. -/
def OrientedTriangle.edges {V : Type u} [DecidableEq V] (t : OrientedTriangle V) :
    Finset (Sym2 V) :=
  Quotient.liftOn t (fun f ↦ {s(f.1 0, f.1 1), s(f.1 1, f.1 2), s(f.1 2, f.1 0)})
    fun f g ⟨k, hk⟩ ↦ by ext e; fin_cases k <;> simp [hk 0, hk 1, hk 2] <;> tauto

/-- Undirected edge membership in terms of directed edges. -/
@[simp, grind =] theorem OrientedTriangle.mk_mem_edges_iff {V : Type u} [DecidableEq V]
    (t : OrientedTriangle V) (u v : V) :
    s(u, v) ∈ t.edges ↔ t.hasDirectedEdge u v ∨ t.hasDirectedEdge v u := by
  rcases Quotient.exists_rep t with ⟨⟨f, hf⟩, rfl⟩
  change s(u, v) ∈ ({s(f 0, f 1), s(f 1, f 2), s(f 2, f 0)} : Finset (Sym2 V)) ↔
    (∃ i : Fin 3, f i = u ∧ f (i + 1) = v) ∨ (∃ i : Fin 3, f i = v ∧ f (i + 1) = u)
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; constructor
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
    exacts [Or.inl ⟨0, rfl, rfl⟩, Or.inr ⟨0, rfl, rfl⟩, Or.inl ⟨1, rfl, rfl⟩,
      Or.inr ⟨1, rfl, rfl⟩, Or.inl ⟨2, rfl, rfl⟩, Or.inr ⟨2, rfl, rfl⟩]
  · rintro (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩) <;> fin_cases i <;> simp

/-- Every `OrientedTriangle` has exactly `3` edges. -/
@[simp] theorem OrientedTriangle.card_edges {V : Type u} [DecidableEq V] (t : OrientedTriangle V) :
    t.edges.card = 3 := by
  rcases Quotient.exists_rep t with ⟨⟨f, hf⟩, rfl⟩
  change ({s(f 0, f 1), s(f 1, f 2), s(f 2, f 0)} : Finset (Sym2 V)).card = 3
  have h1 : s(f 0, f 1) ∉ ({s(f 1, f 2), s(f 2, f 0)} : Finset (Sym2 V)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; rintro ((h | h) | (h | h))
    exacts [(by decide : (0 : Fin 3) ≠ 1) (hf h.1), (by decide : (0 : Fin 3) ≠ 2) (hf h.1),
      (by decide : (0 : Fin 3) ≠ 2) (hf h.1), (by decide : (1 : Fin 3) ≠ 2) (hf h.2)]
  have h2 : s(f 1, f 2) ≠ s(f 2, f 0) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (h | h)
    exacts [(by decide : (1 : Fin 3) ≠ 2) (hf h.1), (by decide : (1 : Fin 3) ≠ 0) (hf h.1)]
  rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]

/-- No edge of an `OrientedTriangle` is a self-loop. -/
theorem OrientedTriangle.not_isDiag_of_mem_edges {V : Type u} [DecidableEq V]
    {t : OrientedTriangle V} {e : Sym2 V} (he : e ∈ t.edges) : ¬ e.IsDiag := by
  rcases Quotient.exists_rep t with ⟨⟨f, hf⟩, rfl⟩
  change e ∈ ({s(f 0, f 1), s(f 1, f 2), s(f 2, f 0)} : Finset (Sym2 V)) at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp [Sym2.mk_isDiag_iff, hf.ne]

/-- An oriented combinatorial triangulation of a topological disk bounded by a distinguished
outer triangle `outer : Fin 3 → V`. -/
structure StrictTriangulation (V : Type u) [Fintype V] [DecidableEq V] where
  /-- Ordered vertices of the outer boundary triangle. -/
  outer : Fin 3 → V
  /-- The three outer boundary vertices are pairwise distinct. -/
  outer_inj : Function.Injective outer
  /-- Undirected edges of the triangulation. -/
  edges : Finset (Sym2 V)
  /-- Oriented interior triangles of the triangulation. -/
  tris : Finset (OrientedTriangle V)
  /-- All outer boundary edges belong to `edges`. -/
  outer_edges_subset : (OrientedTriangle.ofVec outer outer_inj).edges ⊆ edges
  /-- Every edge of every interior triangle belongs to `edges`. -/
  tri_edges_subset : ∀ t ∈ tris, t.edges ⊆ edges
  /-- Each outer boundary edge bounds one interior triangle with compatible orientation and zero
  reversed. -/
  outer_edge_count : ∀ i : Fin 3,
    (tris.filter (fun t ↦ t.hasDirectedEdge (outer i) (outer (i + 1)))).card = 1 ∧
      (tris.filter (fun t ↦ t.hasDirectedEdge (outer (i + 1)) (outer i))).card = 0
  /-- Every non-outer edge is non-diagonal and bounds two interior triangles with opposite
  orientations. -/
  interior_edge_count : ∀ e ∈ edges, e ∉ (OrientedTriangle.ofVec outer outer_inj).edges →
    ¬ e.IsDiag ∧ ∀ u v, e = s(u, v) →
      (tris.filter (fun t ↦ t.hasDirectedEdge u v)).card = 1 ∧
        (tris.filter (fun t ↦ t.hasDirectedEdge v u)).card = 1
  /-- Planar Euler characteristic `|V| + (|F_int| + 1) = |E| + 2`. -/
  euler_rel : Fintype.card V + (tris.card + 1) = edges.card + 2

/-- The outer boundary triangle of a `StrictTriangulation` as an `OrientedTriangle`. -/
def StrictTriangulation.outerTriangle {V : Type u} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) : OrientedTriangle V := OrientedTriangle.ofVec T.outer T.outer_inj

/-- Definitional unfolding of `StrictTriangulation.outerTriangle`. -/
theorem StrictTriangulation.outerTriangle_def {V : Type u} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) :
    T.outerTriangle = OrientedTriangle.ofVec T.outer T.outer_inj := by
  unfold StrictTriangulation.outerTriangle; rfl

/-- Every `StrictTriangulation` has at least `3` vertices. -/
theorem StrictTriangulation.three_le_card_vertices {V : Type u} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) : 3 ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective T.outer T.outer_inj

private lemma StrictTriangulation.card_filter_mem_edges {V : Type u} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) (u v : V) :
    (T.tris.filter (fun t ↦ s(u, v) ∈ t.edges)).card =
      (T.tris.filter (fun t ↦ t.hasDirectedEdge u v)).card +
        (T.tris.filter (fun t ↦ t.hasDirectedEdge v u)).card := by
  rw [show T.tris.filter (fun t ↦ s(u, v) ∈ t.edges) =
      T.tris.filter (fun t ↦ t.hasDirectedEdge u v) ∪
        T.tris.filter (fun t ↦ t.hasDirectedEdge v u) by
      ext t; simp only [Finset.mem_filter, Finset.mem_union, OrientedTriangle.mk_mem_edges_iff]
      tauto]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ t.not_hasDirectedEdge_swap h1 h2)

private lemma StrictTriangulation.edge_incidence_count {V : Type u} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) {e : Sym2 V} (he : e ∈ T.edges) :
    (T.tris.filter (fun t ↦ e ∈ t.edges)).card = if e ∈ T.outerTriangle.edges then 1 else 2 := by
  rcases e with ⟨u, v⟩; split_ifs with hout
  · rcases (T.outerTriangle.mk_mem_edges_iff u v).mp hout with ⟨i, hi1, hi2⟩ | ⟨i, hi1, hi2⟩
    · change T.outer i = u at hi1; change T.outer (i + 1) = v at hi2; subst hi1 hi2
      rw [T.card_filter_mem_edges, (T.outer_edge_count i).1, (T.outer_edge_count i).2]
    · change T.outer i = v at hi1; change T.outer (i + 1) = u at hi2; subst hi1 hi2
      rw [T.card_filter_mem_edges, (T.outer_edge_count i).2, (T.outer_edge_count i).1]
  · obtain ⟨_, hcnt⟩ := T.interior_edge_count s(u, v) he hout
    rw [T.card_filter_mem_edges, (hcnt u v rfl).1, (hcnt u v rfl).2]

/-- Double-counting edge–triangle incidences: `2 * |E| = 3 * |F_int| + 3`. -/
theorem StrictTriangulation.two_mul_card_edges_eq {V : Type u} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) : 2 * T.edges.card = 3 * T.tris.card + 3 := by
  have hsub : T.outerTriangle.edges ⊆ T.edges := T.outerTriangle_def ▸ T.outer_edges_subset
  have h3 : 3 ≤ T.edges.card := by
    simpa [T.outerTriangle.card_edges] using Finset.card_le_card hsub
  have h1 : (∑ t ∈ T.tris, ∑ e ∈ T.edges, if e ∈ t.edges then 1 else 0) = 3 * T.tris.card := by
    rw [Finset.sum_congr rfl (fun t ht ↦ show (∑ e ∈ T.edges, if e ∈ t.edges then 1 else 0) = 3 by
        rw [← Finset.card_filter, show T.edges.filter (fun e ↦ e ∈ t.edges) = t.edges by
            ext e; exact ⟨fun h ↦ (Finset.mem_filter.mp h).2,
              fun h ↦ Finset.mem_filter.mpr ⟨T.tri_edges_subset t ht h, h⟩⟩, t.card_edges]),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : (∑ e ∈ T.edges, ∑ t ∈ T.tris, if e ∈ t.edges then 1 else 0) =
      2 * T.edges.card - 3 := by
    have hinc : ∀ e ∈ T.edges, (∑ t ∈ T.tris, if e ∈ t.edges then 1 else 0) =
        if e ∈ T.outerTriangle.edges then 1 else 2 := fun e he ↦ by
      rw [← Finset.card_filter]; exact T.edge_incidence_count he
    have hs1 : (∑ e ∈ T.edges \ T.outerTriangle.edges,
        if e ∈ T.outerTriangle.edges then 1 else 2) =
        2 * (T.edges \ T.outerTriangle.edges).card := by
      rw [Finset.sum_congr rfl (fun e he ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_sdiff.mp he).2)),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hs2 : (∑ e ∈ T.outerTriangle.edges,
        if e ∈ T.outerTriangle.edges then 1 else 2) = T.outerTriangle.edges.card := by
      rw [Finset.sum_congr rfl (fun e he ↦ ite_eq_left_iff.mpr (fun h ↦ absurd he h)),
        Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hinc, ← Finset.sum_sdiff hsub, hs1, hs2,
      Finset.card_sdiff_of_subset hsub, T.outerTriangle.card_edges]
    omega
  rw [Finset.sum_comm] at h1; omega

/-- Number of interior triangles in a `StrictTriangulation`: `|F_int| = 2 * |V| - 5`. -/
theorem StrictTriangulation.card_tris {V : Type u} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) : T.tris.card = 2 * Fintype.card V - 5 := by
  have := T.euler_rel; have := T.two_mul_card_edges_eq; have := T.three_le_card_vertices; omega

/-- Number of edges in a `StrictTriangulation`: `|E| = 3 * |V| - 6`. -/
theorem StrictTriangulation.card_edges {V : Type u} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) : T.edges.card = 3 * Fintype.card V - 6 := by
  have := T.euler_rel; have := T.two_mul_card_edges_eq; have := T.three_le_card_vertices; omega

/-- For `|V| = n + 3` (`n` interior vertices), `|F_int| = 2 * n + 1`. -/
theorem StrictTriangulation.card_tris_add_three {V : Type u} [Fintype V] [DecidableEq V]
    {n : ℕ} (T : StrictTriangulation V) (hV : Fintype.card V = n + 3) :
    T.tris.card = 2 * n + 1 := by rw [T.card_tris, hV]; omega

/-- For `|V| = n + 3` (`n` interior vertices), `|E| = 3 * n + 3`. -/
theorem StrictTriangulation.card_edges_add_three {V : Type u} [Fintype V] [DecidableEq V]
    {n : ℕ} (T : StrictTriangulation V) (hV : Fintype.card V = n + 3) :
    T.edges.card = 3 * n + 3 := by rw [T.card_edges, hV]; omega

private lemma StrictTriangulation.directed_edge_unique {V : Type u} [Fintype V] [DecidableEq V]
    (T : StrictTriangulation V) {t₁ t₂ : OrientedTriangle V} (h1 : t₁ ∈ T.tris) (h2 : t₂ ∈ T.tris)
    {u v : V} (he1 : t₁.hasDirectedEdge u v) (he2 : t₂.hasDirectedEdge u v) : t₁ = t₂ := by
  have hcard : (T.tris.filter (fun t ↦ t.hasDirectedEdge u v)).card = 1 := by
    have heE := T.tri_edges_subset t₁ h1 ((t₁.mk_mem_edges_iff u v).mpr (Or.inl he1))
    by_cases hout : s(u, v) ∈ T.outerTriangle.edges
    · rcases (T.outerTriangle.mk_mem_edges_iff u v).mp hout with ⟨i, hi1, hi2⟩ | ⟨i, hi1, hi2⟩
      · change T.outer i = u at hi1; change T.outer (i + 1) = v at hi2
        subst hi1 hi2; exact (T.outer_edge_count i).1
      · change T.outer i = v at hi1; change T.outer (i + 1) = u at hi2; subst hi1 hi2
        have h0 := (T.outer_edge_count i).2
        have hp : 0 < (T.tris.filter
            (fun t ↦ t.hasDirectedEdge (T.outer (i + 1)) (T.outer i))).card :=
          Finset.card_pos.mpr ⟨t₁, Finset.mem_filter.mpr ⟨h1, he1⟩⟩
        omega
    · exact ((T.interior_edge_count s(u, v) heE hout).2 u v rfl).1
  rcases Finset.card_eq_one.mp hcard with ⟨t0, ht0⟩
  have hm1 : t₁ ∈ ({t0} : Finset (OrientedTriangle V)) := ht0 ▸ Finset.mem_filter.mpr ⟨h1, he1⟩
  have hm2 : t₂ ∈ ({t0} : Finset (OrientedTriangle V)) := ht0 ▸ Finset.mem_filter.mpr ⟨h2, he2⟩
  exact (Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm

/-- Two `StrictTriangulation`s `T₁, T₂` form a diagonal flip pair on the convex quadrilateral
`(u, v, w, z)` in counterclockwise order if `T₁` has triangles `(u, v, w), (u, w, z)` sharing
diagonal `s(u, w)` and `T₂` replaces them by `(u, v, z), (v, w, z)` sharing diagonal `s(v, z)`,
preserving the outer triangle and all other interior triangles. -/
def IsFlipPair {V : Type u} [Fintype V] [DecidableEq V]
    (T₁ T₂ : StrictTriangulation V) (u v w z : V) : Prop :=
  ∃ (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z),
    T₁.outer = T₂.outer ∧ OrientedTriangle.mk u v w huv hvw hwu ∈ T₁.tris ∧
    OrientedTriangle.mk u w z hwu.symm hwz hzu ∈ T₁.tris ∧
    OrientedTriangle.mk u v z huv hvz hzu ∈ T₂.tris ∧
    OrientedTriangle.mk v w z hvw hwz hvz.symm ∈ T₂.tris ∧
    (T₁.tris.erase (OrientedTriangle.mk u v w huv hvw hwu)).erase
      (OrientedTriangle.mk u w z hwu.symm hwz hzu) =
    (T₂.tris.erase (OrientedTriangle.mk u v z huv hvz hzu)).erase
      (OrientedTriangle.mk v w z hvw hwz hvz.symm)

/-- Definitional unfolding of `IsFlipPair`. -/
theorem isFlipPair_def {V : Type u} [Fintype V] [DecidableEq V] (T₁ T₂ : StrictTriangulation V)
    (u v w z : V) : IsFlipPair T₁ T₂ u v w z ↔
      ∃ (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z),
        T₁.outer = T₂.outer ∧ OrientedTriangle.mk u v w huv hvw hwu ∈ T₁.tris ∧
        OrientedTriangle.mk u w z hwu.symm hwz hzu ∈ T₁.tris ∧
        OrientedTriangle.mk u v z huv hvz hzu ∈ T₂.tris ∧
        OrientedTriangle.mk v w z hvw hwz hvz.symm ∈ T₂.tris ∧
        (T₁.tris.erase (OrientedTriangle.mk u v w huv hvw hwu)).erase
          (OrientedTriangle.mk u w z hwu.symm hwz hzu) =
        (T₂.tris.erase (OrientedTriangle.mk u v z huv hvz hzu)).erase
          (OrientedTriangle.mk v w z hvw hwz hvz.symm) := Iff.rfl

/-- Equivalence unfolding of `IsFlipPair`. -/
@[simp, grind =] theorem isFlipPair_iff {V : Type u} [Fintype V] [DecidableEq V]
    (T₁ T₂ : StrictTriangulation V) (u v w z : V) : IsFlipPair T₁ T₂ u v w z ↔
      ∃ (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z),
        T₁.outer = T₂.outer ∧ OrientedTriangle.mk u v w huv hvw hwu ∈ T₁.tris ∧
        OrientedTriangle.mk u w z hwu.symm hwz hzu ∈ T₁.tris ∧
        OrientedTriangle.mk u v z huv hvz hzu ∈ T₂.tris ∧
        OrientedTriangle.mk v w z hvw hwz hvz.symm ∈ T₂.tris ∧
        (T₁.tris.erase (OrientedTriangle.mk u v w huv hvw hwu)).erase
          (OrientedTriangle.mk u w z hwu.symm hwz hzu) =
        (T₂.tris.erase (OrientedTriangle.mk u v z huv hvz hzu)).erase
          (OrientedTriangle.mk v w z hvw hwz hvz.symm) := Iff.rfl

/-- Symmetry of diagonal flips: flipping `(u, v, w, z)` from `T₁` to `T₂` gives a flip along
`(v, w, z, u)` from `T₂` to `T₁`. -/
theorem IsFlipPair.symm {V : Type u} [Fintype V] [DecidableEq V]
    {T₁ T₂ : StrictTriangulation V} {u v w z : V} (h : IsFlipPair T₁ T₂ u v w z) :
    IsFlipPair T₂ T₁ v w z u := by
  rcases h with ⟨huv, hvw, hwu, hwz, hzu, hvz, hout, ht1, ht2, ht1', ht2', hrest⟩
  have e1 := OrientedTriangle.mk_cyclic u v w huv hvw hwu
  have e2 := OrientedTriangle.mk_cyclic u w z hwu.symm hwz hzu
  have e3 := OrientedTriangle.mk_cyclic u v z huv hvz hzu
  refine ⟨hvw, hwz, hvz.symm, hzu, huv, hwu, hout.symm, ht2', e3 ▸ ht1', e1 ▸ ht1, e2 ▸ ht2, ?_⟩
  rw [← e1, ← e2, ← e3]; ext t
  have ht := Finset.ext_iff.mp hrest t
  simp only [Finset.mem_erase] at ht ⊢; tauto

private lemma StrictTriangulation.mem_edges_iff_outer_or_tris {V : Type u} [Fintype V]
    [DecidableEq V] (T : StrictTriangulation V) {e : Sym2 V} :
    e ∈ T.edges ↔ e ∈ T.outerTriangle.edges ∨ ∃ t ∈ T.tris, e ∈ t.edges := by
  refine ⟨fun he ↦ ?_,
    fun h ↦ h.elim (fun hm ↦ T.outer_edges_subset (T.outerTriangle_def ▸ hm))
      (fun ⟨t, ht, het⟩ ↦ T.tri_edges_subset t ht het)⟩
  by_cases hout : e ∈ T.outerTriangle.edges
  · exact Or.inl hout
  · rcases e with ⟨u, v⟩
    obtain ⟨t, ht⟩ := Finset.card_pos.mp
      (by rw [((T.interior_edge_count s(u, v) he hout).2 u v rfl).1]; exact Nat.one_pos)
    rcases Finset.mem_filter.mp ht with ⟨ht_tris, hdir⟩
    exact Or.inr ⟨t, ht_tris, (t.mk_mem_edges_iff u v).mpr (Or.inl hdir)⟩

/-- Across a diagonal flip, the common edge set `T₁.edges ∩ T₂.edges` equals
`T₁.edges.erase s(u, w)`. -/
theorem IsFlipPair.inter_edges_eq_erase {V : Type u} [Fintype V] [DecidableEq V]
    {T₁ T₂ : StrictTriangulation V} {u v w z : V} (h : IsFlipPair T₁ T₂ u v w z) :
    T₁.edges ∩ T₂.edges = T₁.edges.erase s(u, w) := by
  rcases h with ⟨huv, hvw, hwu, hwz, hzu, hvz, hout, ht1, ht2, ht1', ht2', hrest⟩
  let t1 := OrientedTriangle.mk u v w huv hvw hwu
  let t2 := OrientedTriangle.mk u w z hwu.symm hwz hzu
  let t1' := OrientedTriangle.mk u v z huv hvz hzu
  let t2' := OrientedTriangle.mk v w z hvw hwz hvz.symm
  have hedge : ∀ {e : Sym2 V} {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x),
      e ∈ (OrientedTriangle.mk x y z hxy hyz hzx).edges →
      e = s(x, y) ∨ e = s(y, z) ∨ e = s(z, x) := by
    rintro ⟨a, b⟩ x y z hxy hyz hzx hmem
    simp only [OrientedTriangle.mk_mem_edges_iff, OrientedTriangle.hasDirectedEdge_mk,
      Sym2.eq_iff] at hmem ⊢; tauto
  have huw_in : s(u, w) ∈ T₁.edges := T₁.tri_edges_subset t2 ht2 (by simp [t2])
  have huw_not_outer : s(u, w) ∉ T₁.outerTriangle.edges := fun hm ↦ by
    have hcnt := T₁.edge_incidence_count huw_in
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)] at hcnt
    have ht12 : t1 ≠ t2 := fun heq ↦ by
      have hd : t2.hasDirectedEdge u v := heq ▸ (by simp [t1] : t1.hasDirectedEdge u v)
      simp [t2, hvw, hwu.symm, hzu.symm] at hd
    have hsub : ({t1, t2} : Finset (OrientedTriangle V)) ⊆
        T₁.tris.filter (fun t ↦ s(u, w) ∈ t.edges) := fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      exacts [Finset.mem_filter.mpr ⟨ht1, by simp [t1]⟩,
        (Finset.mem_singleton.mp ht') ▸ Finset.mem_filter.mpr ⟨ht2, by simp [t2]⟩]
    have h2 : 2 ≤ ({t1, t2} : Finset (OrientedTriangle V)).card := by rw [Finset.card_pair ht12]
    have := Finset.card_le_card hsub; omega
  have hout_tri : T₁.outerTriangle = T₂.outerTriangle := by
    simp [StrictTriangulation.outerTriangle_def, hout]
  have huw_not_T2 : s(u, w) ∉ T₂.edges := fun hmem ↦ by
    rcases T₂.mem_edges_iff_outer_or_tris.mp hmem with hm | ⟨t, ht_tris, het⟩
    · exact huw_not_outer (hout_tri ▸ hm)
    · have hne_pair : t ≠ t1' ∧ t ≠ t2' := by
        have hnot_uw : ∀ x y : V, (x ≠ u ∧ x ≠ w) ∨ (y ≠ u ∧ y ≠ w) → s(u, w) ≠ s(x, y) := by
          intro x y hxy heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
        refine ⟨?_, ?_⟩ <;> rintro rfl <;> rcases hedge _ _ _ het with he | he | he
        · exact hnot_uw u v (Or.inr ⟨huv.symm, hvw⟩) he
        · exact hnot_uw v z (Or.inl ⟨huv.symm, hvw⟩) he
        · exact hnot_uw z u (Or.inl ⟨hzu, hwz.symm⟩) he
        · exact hnot_uw v w (Or.inl ⟨huv.symm, hvw⟩) he
        · exact hnot_uw w z (Or.inr ⟨hzu, hwz.symm⟩) he
        · exact hnot_uw z v (Or.inl ⟨hzu, hwz.symm⟩) he
      have hm' : t ∈ (T₁.tris.erase t1).erase t2 := by
        rw [hrest]
        exact Finset.mem_erase.mpr ⟨hne_pair.2, Finset.mem_erase.mpr ⟨hne_pair.1, ht_tris⟩⟩
      have ht_in1 := Finset.erase_subset _ _ (Finset.erase_subset _ _ hm')
      rcases (t.mk_mem_edges_iff u w).mp het with hd | hd
      · exact (Finset.mem_erase.mp hm').1
          (T₁.directed_edge_unique ht_in1 ht2 hd (by dsimp only [t2]; simp))
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hm').2).1
          (T₁.directed_edge_unique ht_in1 ht1 hd (by dsimp only [t1]; simp))
  ext e; simp only [Finset.mem_inter, Finset.mem_erase]
  refine ⟨fun ⟨he1, he2⟩ ↦ ⟨fun heq ↦ huw_not_T2 (heq ▸ he2), he1⟩, fun ⟨hne, he1⟩ ↦ ⟨he1, ?_⟩⟩
  rcases T₁.mem_edges_iff_outer_or_tris.mp he1 with hm | ⟨t, ht_tris, het⟩
  · rw [hout_tri] at hm; exact T₂.outer_edges_subset hm
  · by_cases h1 : t = t1
    · rcases hedge _ _ _ (h1 ▸ het) with rfl | rfl | rfl
      exacts [T₂.tri_edges_subset t1' ht1' (by simp [t1']),
        T₂.tri_edges_subset t2' ht2' (by simp [t2']), absurd Sym2.eq_swap hne]
    · by_cases h2 : t = t2
      · rcases hedge _ _ _ (h2 ▸ het) with rfl | rfl | rfl
        exacts [absurd rfl hne, T₂.tri_edges_subset t2' ht2' (by simp [t2']),
          T₂.tri_edges_subset t1' ht1' (by simp [t1'])]
      · exact T₂.tri_edges_subset t (Finset.erase_subset _ _ (Finset.erase_subset _ _
          (hrest ▸ Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, ht_tris⟩⟩))) het

/-- Across a diagonal flip, the number of shared edges satisfies
`|(T₁.edges ∩ T₂.edges)| = T₁.edges.card - 1`. -/
theorem IsFlipPair.card_inter_edges {V : Type u} [Fintype V] [DecidableEq V]
    {T₁ T₂ : StrictTriangulation V} {u v w z : V} (h : IsFlipPair T₁ T₂ u v w z) :
    (T₁.edges ∩ T₂.edges).card = T₁.edges.card - 1 := by
  have hcp := h; rcases hcp with ⟨huv, hvw, hwu, hwz, hzu, hvz, -, -, ht2, -⟩
  rw [h.inter_edges_eq_erase, Finset.card_erase_of_mem (T₁.tri_edges_subset _ ht2 (by simp))]

/-- For `|V| = n + 3` (`n` interior vertices), a diagonal flip shares `3 * n + 2` edges. -/
theorem IsFlipPair.card_inter_edges_add_three {V : Type u} [Fintype V] [DecidableEq V]
    {T₁ T₂ : StrictTriangulation V} {u v w z : V} {n : ℕ}
    (h : IsFlipPair T₁ T₂ u v w z) (hV : Fintype.card V = n + 3) :
    (T₁.edges ∩ T₂.edges).card = 3 * n + 2 := by
  rw [h.card_inter_edges, T₁.card_edges_add_three hV]; omega

/-! ### Explicit `n = 2` (`Fin 5`) Delaunay Triangulation and Flip Realizations -/

/-- The `9` edges of the canonical `5`-vertex planar triangulation with outer triangle `(0, 1, 2)`
and interior vertices `3, 4`. -/
def fin5Edges : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4), s(2, 3), s(3, 4)}

/-- Definitional unfolding of `fin5Edges`. -/
theorem fin5Edges_def : fin5Edges =
    {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3), s(1, 4), s(2, 3), s(3, 4)} := by
  unfold fin5Edges; rfl

/-- The `5` oriented interior triangles of the canonical `5`-vertex triangulation. -/
def fin5Tris : Finset (OrientedTriangle (Fin 5)) :=
  { OrientedTriangle.mk 1 2 3 (by decide) (by decide) (by decide),
    OrientedTriangle.mk 2 0 3 (by decide) (by decide) (by decide),
    OrientedTriangle.mk 0 1 4 (by decide) (by decide) (by decide),
    OrientedTriangle.mk 1 3 4 (by decide) (by decide) (by decide),
    OrientedTriangle.mk 3 0 4 (by decide) (by decide) (by decide) }

/-- Definitional unfolding of `fin5Tris`. -/
theorem fin5Tris_def : fin5Tris =
    { OrientedTriangle.mk 1 2 3 (by decide) (by decide) (by decide),
      OrientedTriangle.mk 2 0 3 (by decide) (by decide) (by decide),
      OrientedTriangle.mk 0 1 4 (by decide) (by decide) (by decide),
      OrientedTriangle.mk 1 3 4 (by decide) (by decide) (by decide),
      OrientedTriangle.mk 3 0 4 (by decide) (by decide) (by decide) } := by
  unfold fin5Tris; rfl

private lemma fin5_int_edge_ok {E : Finset (Sym2 (Fin 5))} {T : Finset (OrientedTriangle (Fin 5))}
    (hnd : ∀ x ∈ E, ¬ x.IsDiag)
    (hcnt : ∀ u v : Fin 5, s(u, v) ∈ E → s(u, v) ∉
      (OrientedTriangle.ofVec (![0, 1, 2] : Fin 3 → Fin 5) (by decide)).edges →
      (T.filter (fun t ↦ t.hasDirectedEdge u v)).card = 1 ∧
      (T.filter (fun t ↦ t.hasDirectedEdge v u)).card = 1)
    {e : Sym2 (Fin 5)} (he : e ∈ E)
    (hout : e ∉ (OrientedTriangle.ofVec (![0, 1, 2] : Fin 3 → Fin 5) (by decide)).edges) :
    ¬ e.IsDiag ∧ ∀ u v, e = s(u, v) → (T.filter (fun t ↦ t.hasDirectedEdge u v)).card = 1 ∧
      (T.filter (fun t ↦ t.hasDirectedEdge v u)).card = 1 :=
  ⟨hnd e he, fun u v huv ↦ hcnt u v (huv ▸ he) (huv ▸ hout)⟩

/-- Explicit `StrictTriangulation (Fin 5)` with `9` edges and `5` interior triangles. -/
def fin5Triangulation : StrictTriangulation (Fin 5) where
  outer := ![0, 1, 2]
  outer_inj := by decide
  edges := fin5Edges
  tris := fin5Tris
  outer_edges_subset := by decide
  tri_edges_subset := by decide
  outer_edge_count := by decide
  interior_edge_count _ he hout := fin5_int_edge_ok (by decide) (by decide) he hout
  euler_rel := by simp only [Fintype.card_fin]; decide

/-- The outer boundary map of `fin5Triangulation`. -/
@[simp] theorem fin5Triangulation_outer : fin5Triangulation.outer = ![0, 1, 2] := by
  unfold fin5Triangulation; rfl

/-- The edge set of `fin5Triangulation` equals `fin5Edges`. -/
@[simp] theorem fin5Triangulation_edges : fin5Triangulation.edges = fin5Edges := by
  unfold fin5Triangulation; rfl

/-- The interior triangle set of `fin5Triangulation` equals `fin5Tris`. -/
@[simp] theorem fin5Triangulation_tris : fin5Triangulation.tris = fin5Tris := by
  unfold fin5Triangulation; rfl

/-- `fin5Triangulation` has `9` edges. -/
theorem fin5Triangulation_card_edges : fin5Triangulation.edges.card = 9 := by
  simpa using fin5Triangulation.card_edges

/-- `fin5Triangulation` has `5` interior triangles. -/
theorem fin5Triangulation_card_tris : fin5Triangulation.tris.card = 5 := by
  simpa using fin5Triangulation.card_tris

/-- Concrete planar coordinates on `Fin 5` realizing `fin5Triangulation` as a generic Delaunay
triangulation inside an outer triangle. -/
def fin5Pos : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![ WithLp.toLp 2 ![(-10 : ℝ), 0], WithLp.toLp 2 ![(10 : ℝ), 0],
     WithLp.toLp 2 ![(0 : ℝ), 20], WithLp.toLp 2 ![(0 : ℝ), 6],
     WithLp.toLp 2 ![(0 : ℝ), 2] ]

/-- Definitional unfolding of `fin5Pos`. -/
theorem fin5Pos_def : fin5Pos =
    ![ WithLp.toLp 2 ![(-10 : ℝ), 0], WithLp.toLp 2 ![(10 : ℝ), 0],
       WithLp.toLp 2 ![(0 : ℝ), 20], WithLp.toLp 2 ![(0 : ℝ), 6],
       WithLp.toLp 2 ![(0 : ℝ), 2] ] := by
  unfold fin5Pos; rfl

private lemma fin5Pos_inj : Function.Injective fin5Pos := fun i j hij ↦ by
  have h01 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) hij
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [fin5Pos] at h01

/-- The enclosed configuration of the two interior vertices `3, 4` inside the outer triangle
`(0, 1, 2)` of `fin5Pos`. -/
noncomputable def fin5EnclosedConfig :
    EnclosedConfig (EuclideanSpace ℝ (Fin 2)) (Fin 2)
      (fun i : Fin 3 ↦ fin5Pos ⟨i.1, by omega⟩) where
  toFun i := fin5Pos ⟨i.1 + 3, by omega⟩
  inj' i j hij := by have := fin5Pos_inj hij; fin_cases i <;> fin_cases j <;> simp_all
  mem_interior' i := by
    let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ↦ fin5Pos ⟨k.1, by omega⟩
    have hdet : planarCross (p 1 - p 0) (p 2 - p 0) ≠ 0 := by
      rw [planarCross_def]; simp only [p, fin5Pos, PiLp.sub_apply, Fin.isValue]; norm_num
    have hmk : ∀ (w : Fin 3 → ℝ) (k : Fin 2), (∀ j, 0 < w j) → ∑ j, w j = 1 →
        (∑ j : Fin 3, w j • p j = fin5Pos ⟨k.1 + 3, by omega⟩) →
        fin5Pos ⟨k.1 + 3, by omega⟩ ∈ interior (convexHull ℝ (Set.range p)) :=
      fun _ _ hp hs hc ↦ hc ▸ mem_interior_convexHull_of_pos_bary hdet hp hs
    fin_cases i
    · exact hmk ![7 / 20, 7 / 20, 6 / 20] 0 (fun j ↦ by fin_cases j <;> norm_num)
        (by simp [Fin.sum_univ_three]; norm_num)
        (by ext j; fin_cases j <;> simp [p, fin5Pos, Fin.sum_univ_three])
    · exact hmk ![9 / 20, 9 / 20, 2 / 20] 1 (fun j ↦ by fin_cases j <;> norm_num)
        (by simp [Fin.sum_univ_three]; norm_num)
        (by ext j; fin_cases j <;> simp [p, fin5Pos, Fin.sum_univ_three])

/-- Pointwise evaluation of `fin5EnclosedConfig`. -/
@[simp] theorem fin5EnclosedConfig_apply (i : Fin 2) :
    fin5EnclosedConfig i = fin5Pos ⟨i.1 + 3, by omega⟩ := by
  unfold fin5EnclosedConfig; rfl

private lemma fin5SiteFinset_eq_image :
    fin5EnclosedConfig.siteFinset = Finset.univ.image fin5Pos := by
  ext x; simp only [EnclosedConfig.mem_siteFinset, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rcases h with ⟨a, rfl⟩ | ⟨i, rfl⟩
    exacts [⟨⟨a.1, by omega⟩, rfl⟩, ⟨⟨i.1 + 3, by omega⟩, rfl⟩]
  · subst hk; fin_cases k
    exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, Or.inl ⟨2, rfl⟩, Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩]

private lemma fin5_dist_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, pow_two]

/-- The `5`-vertex site set `fin5EnclosedConfig.siteFinset` is Delaunay-generic. -/
theorem fin5EnclosedConfig_isDelaunayGeneric :
    IsDelaunayGeneric fin5EnclosedConfig.siteFinset := by
  rw [isDelaunayGeneric_iff]; intro q hq
  rw [isEmptyCocircularQuad_iff] at hq
  rcases hq with ⟨hqS, hq4, c, R, -, hqc, -⟩
  have hlt : q.card < (Finset.univ.image fin5Pos).card := by
    rw [hq4, Finset.card_image_of_injective _ fin5Pos_inj, Finset.card_fin]; decide
  obtain ⟨_, hm_im, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨m, -, hm_eq⟩ := Finset.mem_image.mp hm_im; rw [← hm_eq] at hm_not
  have hq_eq : q = (Finset.univ.erase m).image fin5Pos := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp (fin5SiteFinset_eq_image ▸ hqS hx)
      hk ▸ Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨fun h ↦ hm_not (h ▸ hk ▸ hx),
        Finset.mem_univ k⟩))
    (by rw [Finset.card_image_of_injective _ fin5Pos_inj,
        Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin, hq4])
  have hd : ∀ k : Fin 5, k ≠ m → (c 0 - fin5Pos k 0) ^ 2 + (c 1 - fin5Pos k 1) ^ 2 = R ^ 2 :=
    fun k hk ↦ by rw [← fin5_dist_sq, hqc _ (hq_eq ▸ Finset.mem_image_of_mem _
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩))]
  have h234 : m = 0 ∨ m = 1 → False := fun hm01 ↦ by
    have h2 := hd 2 (by rcases hm01 with rfl | rfl <;> decide)
    have h3 := hd 3 (by rcases hm01 with rfl | rfl <;> decide)
    have h4 := hd 4 (by rcases hm01 with rfl | rfl <;> decide)
    simp only [fin5Pos, Fin.isValue, Matrix.cons_val] at h2 h3 h4
    have hc : (504 : ℝ) = 0 := by linear_combination 7 * (h4 - h3) - 2 * (h3 - h2)
    norm_num at hc
  fin_cases m
  exacts [h234 (Or.inl rfl), h234 (Or.inr rfl),
    by have h0 := hd 0 (by decide); have h1 := hd 1 (by decide)
       have h3 := hd 3 (by decide); have h4 := hd 4 (by decide)
       simp only [fin5Pos, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
         at h0 h1 h3 h4
       have hc : (224 : ℝ) = 0 := by linear_combination h0 + h1 + h3 - 3 * h4
       norm_num at hc,
    by have h0 := hd 0 (by decide); have h1 := hd 1 (by decide)
       have h2 := hd 2 (by decide); have h4 := hd 4 (by decide)
       simp only [fin5Pos, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
         at h0 h1 h2 h4
       have hc : (2520 : ℝ) = 0 := by linear_combination 9 * h0 + 9 * h1 + 2 * h2 - 20 * h4
       norm_num at hc,
    by have h0 := hd 0 (by decide); have h1 := hd 1 (by decide)
       have h2 := hd 2 (by decide); have h3 := hd 3 (by decide)
       simp only [fin5Pos, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
         at h0 h1 h2 h3
       have hc : (3080 : ℝ) = 0 := by linear_combination 7 * h0 + 7 * h1 + 6 * h2 - 20 * h3
       norm_num at hc]

private lemma fin5_isDelaunayTriangle_of (i j k : Fin 5) (hijk : i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (cx cy Rsq : ℝ) (hR : 0 < Rsq)
    (hm : ∀ m : Fin 5, if m = i ∨ m = j ∨ m = k then
      dist (WithLp.toLp 2 ![cx, cy]) (fin5Pos m) ^ 2 = Rsq
      else Rsq < dist (WithLp.toLp 2 ![cx, cy]) (fin5Pos m) ^ 2) :
    IsDelaunayTriangle fin5EnclosedConfig.siteFinset {fin5Pos i, fin5Pos j, fin5Pos k} := by
  rw [isDelaunayTriangle_iff]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![cx, cy]
  let R : ℝ := Real.sqrt Rsq; have hRp : 0 < R := Real.sqrt_pos.mpr hR
  have hRsq : R ^ 2 = Rsq := Real.sq_sqrt hR.le
  refine ⟨fun x hx ↦ ?_, by rw [Finset.card_insert_of_notMem (by
      simp [fin5Pos_inj.ne hijk.1, fin5Pos_inj.ne hijk.2.1]),
      Finset.card_pair (fin5Pos_inj.ne hijk.2.2)], c, R, hRp, fun x hx ↦ ?_, fun y hyS hyt ↦ ?_⟩
  · rw [fin5SiteFinset_eq_image]; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · have hm_eq : ∀ {m : Fin 5}, m = i ∨ m = j ∨ m = k → dist c (fin5Pos m) ^ 2 = R ^ 2 :=
      fun {m} h ↦ by have h' := hm m; simp only [h, ↓reduceIte] at h'; exact h'.trans hRsq.symm
    have hsq : dist c x ^ 2 = R ^ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hm_eq (Or.inl rfl), hm_eq (Or.inr (Or.inl rfl)), hm_eq (Or.inr (Or.inr rfl))]
    nlinarith [dist_nonneg (x := c) (y := x), hRp]
  · rw [fin5SiteFinset_eq_image, Finset.mem_image] at hyS; rcases hyS with ⟨m, -, rfl⟩
    have hnot : ¬(m = i ∨ m = j ∨ m = k) := by rintro (rfl | rfl | rfl) <;> exact hyt (by simp)
    have hsq := hm m; simp only [hnot, ↓reduceIte, ← hRsq] at hsq
    nlinarith [dist_nonneg (x := c) (y := fin5Pos m), hRp]

private lemma fin5_tri_014 :
    IsDelaunayTriangle fin5EnclosedConfig.siteFinset {fin5Pos 0, fin5Pos 1, fin5Pos 4} :=
  fin5_isDelaunayTriangle_of 0 1 4 (by decide) 0 (-24) 676 (by norm_num) fun m ↦ by
    fin_cases m <;> dsimp only <;> simp only [fin5_dist_sq, fin5Pos] <;> norm_num

private lemma fin5_tri_134 :
    IsDelaunayTriangle fin5EnclosedConfig.siteFinset {fin5Pos 1, fin5Pos 3, fin5Pos 4} :=
  fin5_isDelaunayTriangle_of 1 3 4 (by decide) (28 / 5) 4 (884 / 25) (by norm_num) fun m ↦ by
    fin_cases m <;> dsimp only <;> simp only [fin5_dist_sq, fin5Pos] <;> norm_num

private lemma fin5_tri_304 :
    IsDelaunayTriangle fin5EnclosedConfig.siteFinset {fin5Pos 3, fin5Pos 0, fin5Pos 4} :=
  fin5_isDelaunayTriangle_of 3 0 4 (by decide) (-28 / 5) 4 (884 / 25) (by norm_num) fun m ↦ by
    fin_cases m <;> dsimp only <;> simp only [fin5_dist_sq, fin5Pos] <;> norm_num

private lemma fin5_tri_123 :
    IsDelaunayTriangle fin5EnclosedConfig.siteFinset {fin5Pos 1, fin5Pos 2, fin5Pos 3} :=
  fin5_isDelaunayTriangle_of 1 2 3 (by decide) 11 13 170 (by norm_num) fun m ↦ by
    fin_cases m <;> dsimp only <;> simp only [fin5_dist_sq, fin5Pos] <;> norm_num

private lemma fin5_tri_203 :
    IsDelaunayTriangle fin5EnclosedConfig.siteFinset {fin5Pos 2, fin5Pos 0, fin5Pos 3} :=
  fin5_isDelaunayTriangle_of 2 0 3 (by decide) (-11) 13 170 (by norm_num) fun m ↦ by
    fin_cases m <;> dsimp only <;> simp only [fin5_dist_sq, fin5Pos] <;> norm_num

/-- Explicit Delaunay realization of `fin5Triangulation`: the image of its `9` edges under
`fin5Pos` coincides identically with `delaunayEdges fin5EnclosedConfig.siteFinset`. -/
theorem fin5Triangulation_delaunay_edges :
    fin5Triangulation.edges.image (Sym2.map fin5Pos) =
      delaunayEdges fin5EnclosedConfig.siteFinset := by
  ext e; rcases e with ⟨x, y⟩; rw [Finset.mem_image]; constructor
  · rintro ⟨e0, he0, heq⟩; rw [← heq]
    rcases (by simpa [fin5Edges] using he0 : e0 = s(0, 1) ∨ e0 = s(0, 2) ∨ e0 = s(0, 3) ∨
        e0 = s(0, 4) ∨ e0 = s(1, 2) ∨ e0 = s(1, 3) ∨ e0 = s(1, 4) ∨ e0 = s(2, 3) ∨
        e0 = s(3, 4)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Sym2.map_mk, mk_mem_delaunayEdges_iff]
    exacts [fin5_tri_014.isDelaunayEdge (by simp) (by simp) (fin5Pos_inj.ne (by decide)),
      fin5_tri_203.isDelaunayEdge (by simp) (by simp) (fin5Pos_inj.ne (by decide)),
      fin5_tri_304.isDelaunayEdge (by simp) (by simp) (fin5Pos_inj.ne (by decide)),
      fin5_tri_014.isDelaunayEdge (by simp) (by simp) (fin5Pos_inj.ne (by decide)),
      fin5_tri_123.isDelaunayEdge (by simp) (by simp) (fin5Pos_inj.ne (by decide)),
      fin5_tri_134.isDelaunayEdge (by simp) (by simp) (fin5Pos_inj.ne (by decide)),
      fin5_tri_014.isDelaunayEdge (by simp) (by simp) (fin5Pos_inj.ne (by decide)),
      fin5_tri_123.isDelaunayEdge (by simp) (by simp) (fin5Pos_inj.ne (by decide)),
      fin5_tri_134.isDelaunayEdge (by simp) (by simp) (fin5Pos_inj.ne (by decide))]
  · intro he; rw [mk_mem_delaunayEdges_iff, isDelaunayEdge_iff] at he
    rcases he with ⟨hu, hv, huv, c, R, hR, hdx, hdy, hstr⟩
    rw [fin5SiteFinset_eq_image, Finset.mem_image] at hu hv
    rcases hu with ⟨a, -, rfl⟩; rcases hv with ⟨b, -, rfl⟩
    by_cases h24 : s(a, b) = s(2, 4)
    · have hpair : dist c (fin5Pos 2) ^ 2 = R ^ 2 ∧ dist c (fin5Pos 4) ^ 2 = R ^ 2 := by
        rcases Sym2.eq_iff.mp h24 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨by rw [hdx], by rw [hdy]⟩, ⟨by rw [hdy], by rw [hdx]⟩]
      have hne : fin5Pos 3 ≠ fin5Pos a ∧ fin5Pos 3 ≠ fin5Pos b := by
        rcases Sym2.eq_iff.mp h24 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨fin5Pos_inj.ne (by decide), fin5Pos_inj.ne (by decide)⟩
      have hd3 := hstr (fin5Pos 3)
        (fin5SiteFinset_eq_image ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 3)) hne.1 hne.2
      have h3 : R ^ 2 < dist c (fin5Pos 3) ^ 2 := by
        nlinarith [dist_nonneg (x := c) (y := fin5Pos 3), hR]
      have hid : 9 * dist c (fin5Pos 3) ^ 2 - 2 * dist c (fin5Pos 2) ^ 2 -
          7 * dist c (fin5Pos 4) ^ 2 = -504 := by
        simp only [fin5_dist_sq, fin5Pos, Fin.isValue, Matrix.cons_val]; ring
      linarith
    · exact ⟨s(a, b), (by decide : ∀ x y : Fin 5, x ≠ y → s(x, y) ≠ s(2, 4) → s(x, y) ∈ fin5Edges)
        a b (fun h ↦ huv (h ▸ rfl)) h24, rfl⟩

/-- The `9` edges obtained from `fin5Edges` by flipping diagonal `s(1, 3)` to `s(2, 4)`. -/
def fin5FlippedEdges : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 4), s(2, 3), s(2, 4), s(3, 4)}

/-- Definitional unfolding of `fin5FlippedEdges`. -/
theorem fin5FlippedEdges_def : fin5FlippedEdges = {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2),
    s(1, 4), s(2, 3), s(2, 4), s(3, 4)} := by
  unfold fin5FlippedEdges; rfl

/-- The `5` oriented interior triangles obtained from `fin5Tris` by flipping `(1, 2, 3)` and
`(1, 3, 4)` to `(1, 2, 4)` and `(2, 3, 4)`. -/
def fin5FlippedTris : Finset (OrientedTriangle (Fin 5)) :=
  { OrientedTriangle.mk 2 0 3 (by decide) (by decide) (by decide),
    OrientedTriangle.mk 0 1 4 (by decide) (by decide) (by decide),
    OrientedTriangle.mk 3 0 4 (by decide) (by decide) (by decide),
    OrientedTriangle.mk 1 2 4 (by decide) (by decide) (by decide),
    OrientedTriangle.mk 2 3 4 (by decide) (by decide) (by decide) }

/-- Definitional unfolding of `fin5FlippedTris`. -/
theorem fin5FlippedTris_def : fin5FlippedTris =
    { OrientedTriangle.mk 2 0 3 (by decide) (by decide) (by decide),
      OrientedTriangle.mk 0 1 4 (by decide) (by decide) (by decide),
      OrientedTriangle.mk 3 0 4 (by decide) (by decide) (by decide),
      OrientedTriangle.mk 1 2 4 (by decide) (by decide) (by decide),
      OrientedTriangle.mk 2 3 4 (by decide) (by decide) (by decide) } := by
  unfold fin5FlippedTris; rfl

/-- Explicit flipped `StrictTriangulation (Fin 5)` obtained from `fin5Triangulation` by flipping
diagonal `s(1, 3)` to `s(2, 4)`. -/
def fin5FlippedTriangulation : StrictTriangulation (Fin 5) where
  outer := ![0, 1, 2]; outer_inj := by decide
  edges := fin5FlippedEdges; tris := fin5FlippedTris
  outer_edges_subset := by decide
  tri_edges_subset := by decide
  outer_edge_count := by decide
  interior_edge_count _ he hout := fin5_int_edge_ok (by decide) (by decide) he hout
  euler_rel := by simp only [Fintype.card_fin]; decide

/-- The outer boundary map of `fin5FlippedTriangulation`. -/
@[simp] theorem fin5FlippedTriangulation_outer :
    fin5FlippedTriangulation.outer = ![0, 1, 2] := by
  unfold fin5FlippedTriangulation; rfl

/-- The edge set of `fin5FlippedTriangulation` equals `fin5FlippedEdges`. -/
@[simp] theorem fin5FlippedTriangulation_edges :
    fin5FlippedTriangulation.edges = fin5FlippedEdges := by
  unfold fin5FlippedTriangulation; rfl

/-- The interior triangle set of `fin5FlippedTriangulation` equals `fin5FlippedTris`. -/
@[simp] theorem fin5FlippedTriangulation_tris :
    fin5FlippedTriangulation.tris = fin5FlippedTris := by
  unfold fin5FlippedTriangulation; rfl

/-- Non-vacuity witness for `IsFlipPair`: flipping diagonal `s(1, 3)` to `s(2, 4)` transforms
`fin5Triangulation` into `fin5FlippedTriangulation` on quadrilateral `(1, 2, 3, 4)`. -/
theorem fin5_isFlipPair :
    IsFlipPair fin5Triangulation fin5FlippedTriangulation 1 2 3 4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl,
    by decide, by decide, by decide, by decide, by decide⟩

end PlanarTriangulations

end EuclideanGeometry
