/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.SurfaceEmbedding.Basic

import PaperLib.Combinatorics.SurfaceEmbedding.Examples
import PaperLib.Combinatorics.SurfaceEmbedding.SphereOrientability
import PaperLib.Combinatorics.SurfaceEmbedding.TorusWitness
import Mathlib.Tactic.FinCases

/-!
# Face Hypergraphs of Closed 2-Cell Embeddings and Planar Triangulations

Given a closed 2-cell surface embedding `Φ` of a simple graph `G` (`SimpleGraph.SurfaceEmbedding`),
its *face hypergraph* `Φ.faceHypergraph` (Kündgen–Ramamurthi) is the simple hypergraph on the
vertex type `V` whose hyperedges are the face boundary vertex sets `Φ.faceVertices f`. We also
develop triangulations (`IsTriangulation'`), planar closed 2-cell embeddings (`IsPlanar`, proved
equivalent to `Φ.eulerChar = 2`), and planar triangulations (`IsPlanarTriangulation`), together with
`3`-uniformity and concrete witnesses on $K_4$ and $K_{3,3}$.

## Main declarations

- `SimpleGraph.SurfaceEmbedding.faceHypergraph`: the face hypergraph of a closed 2-cell embedding.
- `SimpleGraph.SurfaceEmbedding.IsTriangulation'`: every face is a simple 3-cycle.
- `SimpleGraph.SurfaceEmbedding.IsPlanar`: orientable closed 2-cell embedding of genus `0`
  (equivalently `Φ.eulerChar = 2`).
- `SimpleGraph.SurfaceEmbedding.IsPlanarTriangulation`: planar closed 2-cell triangulation.
- `SimpleGraph.SurfaceEmbedding.IsTriangulation'.isUniform_faceHypergraph`: the face hypergraph of
  any triangulation is `3`-uniform.
- `SimpleGraph.exists_isPlanarTriangulation_fin4`,
  `SimpleGraph.exists_not_isPlanar_and_not_isTriangulation`: positive and negative witnesses on
  $K_4$ and $K_{3,3}$.
-/

public section

universe u w w'

namespace SimpleGraph

namespace SurfaceEmbedding

section FaceHypergraph

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- The *face hypergraph* of a closed 2-cell surface embedding `Φ` (Kündgen–Ramamurthi): the
simple hypergraph on vertex set `Set.univ` whose hyperedges are the boundary vertex sets
`Φ.faceVertices f` for `f : Φ.Face`. -/
@[expose] def faceHypergraph : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := Set.range Φ.faceVertices
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `SimpleGraph.SurfaceEmbedding.faceHypergraph`. -/
lemma faceHypergraph_def :
    Φ.faceHypergraph =
      { vertexSet := Set.univ
        edgeSet := Set.range Φ.faceVertices
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- The vertex set of `Φ.faceHypergraph` is `Set.univ`. -/
@[simp]
theorem faceHypergraph_vertexSet : Φ.faceHypergraph.vertexSet = Set.univ := rfl

/-- The hyperedge set of `Φ.faceHypergraph` is `Set.range Φ.faceVertices`. -/
theorem faceHypergraph_edgeSet : Φ.faceHypergraph.edgeSet = Set.range Φ.faceVertices := rfl

/-- Membership characterization for hyperedges of `Φ.faceHypergraph`. -/
@[simp, grind =]
theorem mem_faceHypergraph_edgeSet_iff {e : Set V} :
    e ∈ Φ.faceHypergraph.edgeSet ↔ ∃ f : Φ.Face, Φ.faceVertices f = e := Iff.rfl

/-- Every vertex boundary set `Φ.faceVertices f` belongs to `Φ.faceHypergraph.edgeSet`. -/
theorem faceVertices_mem_faceHypergraph (f : Φ.Face) :
    Φ.faceVertices f ∈ Φ.faceHypergraph.edgeSet := ⟨f, rfl⟩

/-- The order of `Φ.faceHypergraph` equals `Nat.card V`. -/
theorem faceHypergraph_order : Φ.faceHypergraph.order = Nat.card V := by
  rw [Hypergraph.order_def, faceHypergraph_vertexSet, Set.ncard_univ]

/-- The number of hyperedges of `Φ.faceHypergraph` is at most `Nat.card Φ.Face`. -/
theorem faceHypergraph_size_le : Φ.faceHypergraph.size ≤ Nat.card Φ.Face := by
  have _ : Finite Φ.Face := Φ.finite_face
  rw [Hypergraph.size_def, faceHypergraph_edgeSet, ← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ Φ.Face)

/-- Exact hyperedge count when `Φ.faceVertices` is injective:
`Φ.faceHypergraph.size = Nat.card Φ.Face`. -/
theorem faceHypergraph_size_of_injective (hinj : Function.Injective Φ.faceVertices) :
    Φ.faceHypergraph.size = Nat.card Φ.Face := by
  rw [Hypergraph.size_def, faceHypergraph_edgeSet, ← Set.image_univ,
    hinj.injOn.ncard_image, Set.ncard_univ]

/-- Every face boundary vertex set `Φ.faceVertices f` is finite. -/
theorem finite_faceVertices (f : Φ.Face) : (Φ.faceVertices f).Finite := by
  rw [faceVertices_def]
  exact Set.finite_range _

/-- In a strong surface embedding, each face `f` has `(Φ.faceVertices f).ncard = Φ.sides f`. -/
theorem IsStrong.ncard_faceVertices {Φ : G.SurfaceEmbedding.{u, w}} (hs : Φ.IsStrong)
    (f : Φ.Face) : (Φ.faceVertices f).ncard = Φ.sides f := by
  have hinj : Function.Injective (Φ.faceVertex f) := (Φ.isStrong_iff.mp hs f).2
  rw [faceVertices_def, ← Set.image_univ, hinj.injOn.ncard_image, Set.ncard_univ, Nat.card_fin]

/-- The face hypergraph of a strong surface embedding has nonempty hyperedges. -/
theorem IsStrong.faceHypergraph_hasNonemptyEdges {Φ : G.SurfaceEmbedding.{u, w}}
    (hs : Φ.IsStrong) : Φ.faceHypergraph.HasNonemptyEdges := by
  rintro e ⟨f, rfl⟩
  exact (Set.ncard_pos (Φ.finite_faceVertices f)).mp
    (by rw [hs.ncard_faceVertices f]; exact Φ.sides_pos f)

/-- If `Φ` is strong and every face has length `k`, then `Φ.faceHypergraph` is `k`-uniform. -/
theorem IsStrong.isUniform_faceHypergraph_of_const {Φ : G.SurfaceEmbedding.{u, w}}
    (hs : Φ.IsStrong) {k : ℕ} (hk : ∀ f : Φ.Face, Φ.sides f = k) :
    Φ.faceHypergraph.IsUniform k := by
  rintro e ⟨f, rfl⟩
  exact ⟨Φ.finite_faceVertices f, (hs.ncard_faceVertices f).trans (hk f)⟩

private lemma reindexFace_faceVertices {F' : Type w'} (e : F' ≃ Φ.Face) (f' : F') :
    (Φ.reindexFace e).faceVertices f' = Φ.faceVertices (e f') := by
  refine ((Φ.reindexFace e).faceVertices_def f').trans
    (Eq.trans ?_ (Φ.faceVertices_def (e f')).symm)
  apply Set.ext
  intro v
  rw [Set.mem_range, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    have hv : (Φ.reindexFace e).faceVertex f' i = Φ.faceVertex (e f') i :=
      ((Φ.reindexFace e).faceVertex_def f' i).trans
        (congrArg (fun d : G.Dart ↦ d.fst) (Φ.reindexFace_side e f' i))
    exact ⟨i, hv.symm.trans hi⟩
  · rintro ⟨i, hi⟩
    have hv : (Φ.reindexFace e).faceVertex f' i = Φ.faceVertex (e f') i :=
      ((Φ.reindexFace e).faceVertex_def f' i).trans
        (congrArg (fun d : G.Dart ↦ d.fst) (Φ.reindexFace_side e f' i))
    exact ⟨i, hv.trans hi⟩

/-- Reindexing faces preserves `Φ.faceHypergraph`. -/
@[simp]
theorem reindexFace_faceHypergraph {F' : Type w'} (e : F' ≃ Φ.Face) :
    (Φ.reindexFace e).faceHypergraph = Φ.faceHypergraph := by
  apply Hypergraph.ext
  · rfl
  · apply Set.ext
    intro x
    rw [mem_faceHypergraph_edgeSet_iff, mem_faceHypergraph_edgeSet_iff]
    constructor
    · rintro ⟨f', hf'⟩
      let f₀ : F' := f'
      exact ⟨e f₀, (reindexFace_faceVertices Φ e f₀).symm.trans hf'⟩
    · rintro ⟨f, hf⟩
      let f₀ : (Φ.reindexFace e).Face := e.symm f
      exact ⟨f₀, (reindexFace_faceVertices Φ e (e.symm f)).trans (by simpa using hf)⟩

end FaceHypergraph

section PlanarTriangulation

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- A closed 2-cell surface embedding `Φ` is a *triangulation* if it is strong and every face
has `3` sides. -/
def IsTriangulation' : Prop :=
  Φ.IsStrong ∧ ∀ f : Φ.Face, Φ.sides f = 3

/-- Characterization of `SimpleGraph.SurfaceEmbedding.IsTriangulation'`. -/
theorem isTriangulation_iff' :
    Φ.IsTriangulation' ↔ Φ.IsStrong ∧ ∀ f : Φ.Face, Φ.sides f = 3 := Iff.rfl

theorem IsTriangulation'.isStrong {Φ : G.SurfaceEmbedding.{u, w}} (ht : Φ.IsTriangulation') :
    Φ.IsStrong := ht.1

theorem IsTriangulation'.sides_eq {Φ : G.SurfaceEmbedding.{u, w}} (ht : Φ.IsTriangulation')
    (f : Φ.Face) : Φ.sides f = 3 := ht.2 f

/-- The face hypergraph of any triangulation is `3`-uniform. -/
theorem IsTriangulation'.isUniform_faceHypergraph {Φ : G.SurfaceEmbedding.{u, w}}
    (ht : Φ.IsTriangulation') : Φ.faceHypergraph.IsUniform 3 :=
  ht.isStrong.isUniform_faceHypergraph_of_const ht.sides_eq

/-- Handshaking for triangulations: `3 * Nat.card Φ.Face = 2 * G.edgeSet.ncard`. -/
theorem IsTriangulation'.three_mul_faceCard {Φ : G.SurfaceEmbedding.{u, w}}
    (ht : Φ.IsTriangulation') : 3 * Nat.card Φ.Face = 2 * G.edgeSet.ncard := by
  have _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
  have hsum := Φ.sum_sides_eq_two_mul_edgeCard
  rw [finsum_eq_sum_of_fintype] at hsum
  have h3 : ∑ f : Φ.Face, Φ.sides f = 3 * Nat.card Φ.Face := by
    calc ∑ f : Φ.Face, Φ.sides f = ∑ _f : Φ.Face, 3 :=
          Finset.sum_congr rfl fun f _ ↦ ht.sides_eq f
      _ = 3 * Nat.card Φ.Face := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
            mul_comm]
  omega

/-- Reindexing faces preserves `IsTriangulation'`. -/
theorem reindexFace_isTriangulation_iff {F' : Type w'} (e : F' ≃ Φ.Face) :
    (Φ.reindexFace e).IsTriangulation' ↔ Φ.IsTriangulation' := by
  rw [isTriangulation_iff', isTriangulation_iff', Φ.reindexFace_isStrong_iff e]
  exact and_congr_right fun _ ↦ e.forall_congr fun _ ↦ Iff.rfl

/-- A closed 2-cell surface embedding `Φ` is *planar* (spherical) if it is orientable of
combinatorial genus `0`. -/
def IsPlanar : Prop :=
  Φ.IsOrientable ∧ Φ.genus = 0

/-- Definitional unfolding of `SimpleGraph.SurfaceEmbedding.IsPlanar`. -/
lemma isPlanar_def : Φ.IsPlanar ↔ Φ.IsOrientable ∧ Φ.genus = 0 := Iff.rfl

/-- Characterization of `SimpleGraph.SurfaceEmbedding.IsPlanar`. -/
theorem isPlanar_iff : Φ.IsPlanar ↔ Φ.IsOrientable ∧ Φ.genus = 0 := Iff.rfl

theorem IsPlanar.isOrientable {Φ : G.SurfaceEmbedding.{u, w}} (hp : Φ.IsPlanar) :
    Φ.IsOrientable := hp.1

theorem IsPlanar.genus_eq_zero {Φ : G.SurfaceEmbedding.{u, w}} (hp : Φ.IsPlanar) :
    Φ.genus = 0 := hp.2

/-- Every planar closed 2-cell embedding has Euler characteristic `2`. -/
theorem IsPlanar.eulerChar_eq_two {Φ : G.SurfaceEmbedding.{u, w}} (hp : Φ.IsPlanar) :
    Φ.eulerChar = 2 := by
  have h := Φ.eulerChar_eq_two_sub_two_mul_genus hp.isOrientable
  rw [hp.genus_eq_zero] at h
  omega

/-- Any closed 2-cell surface embedding with Euler characteristic `2` is planar. -/
theorem isPlanar_of_eulerChar_eq_two {Φ : G.SurfaceEmbedding.{u, w}} (hχ : Φ.eulerChar = 2) :
    Φ.IsPlanar := by
  have ho : Φ.IsOrientable := by
    rw [isOrientable_iff]
    exact Φ.toSurfaceModel.isOrientable_of_eulerChar_eq_two Φ.toSurfaceModel_isClosed
      ((eulerChar_def Φ).symm.trans hχ)
  have h := Φ.eulerChar_eq_two_sub_two_mul_genus ho
  rw [hχ] at h
  exact ⟨ho, by omega⟩

/-- A closed 2-cell surface embedding is planar if and only if its Euler characteristic is `2`. -/
theorem isPlanar_iff_eulerChar_eq_two : Φ.IsPlanar ↔ Φ.eulerChar = 2 :=
  ⟨IsPlanar.eulerChar_eq_two, isPlanar_of_eulerChar_eq_two⟩

/-- Reindexing faces preserves `IsPlanar`. -/
theorem reindexFace_isPlanar_iff {F' : Type w'} (e : F' ≃ Φ.Face) :
    (Φ.reindexFace e).IsPlanar ↔ Φ.IsPlanar := by
  rw [isPlanar_iff, isPlanar_iff, Φ.reindexFace_isOrientable_iff e, Φ.reindexFace_genus e]

/-- A closed 2-cell surface embedding `Φ` is a *planar triangulation* if it is both planar
and a triangulation. -/
def IsPlanarTriangulation : Prop :=
  Φ.IsPlanar ∧ Φ.IsTriangulation'

/-- Definitional unfolding of `SimpleGraph.SurfaceEmbedding.IsPlanarTriangulation`. -/
lemma isPlanarTriangulation_def :
    Φ.IsPlanarTriangulation ↔ Φ.IsPlanar ∧ Φ.IsTriangulation' := Iff.rfl

/-- Characterization of `SimpleGraph.SurfaceEmbedding.IsPlanarTriangulation`. -/
theorem isPlanarTriangulation_iff :
    Φ.IsPlanarTriangulation ↔ Φ.IsPlanar ∧ Φ.IsTriangulation' := Iff.rfl

theorem IsPlanarTriangulation.isPlanar {Φ : G.SurfaceEmbedding.{u, w}}
    (h : Φ.IsPlanarTriangulation) : Φ.IsPlanar := h.1

theorem IsPlanarTriangulation.isTriangulation {Φ : G.SurfaceEmbedding.{u, w}}
    (h : Φ.IsPlanarTriangulation) : Φ.IsTriangulation' := h.2

/-- The face hypergraph of any planar triangulation is `3`-uniform. -/
theorem IsPlanarTriangulation.isUniform_faceHypergraph {Φ : G.SurfaceEmbedding.{u, w}}
    (h : Φ.IsPlanarTriangulation) : Φ.faceHypergraph.IsUniform 3 :=
  h.isTriangulation.isUniform_faceHypergraph

/-- Reindexing faces preserves `IsPlanarTriangulation`. -/
theorem reindexFace_isPlanarTriangulation_iff {F' : Type w'} (e : F' ≃ Φ.Face) :
    (Φ.reindexFace e).IsPlanarTriangulation ↔ Φ.IsPlanarTriangulation := by
  rw [isPlanarTriangulation_iff, isPlanarTriangulation_iff, Φ.reindexFace_isPlanar_iff e,
    Φ.reindexFace_isTriangulation_iff e]

end PlanarTriangulation

end SurfaceEmbedding

section NonVacuityWitnesses

/-- Positive witness: the tetrahedral embedding of $K_4$ is a planar triangulation with
`3`-uniform face hypergraph of order `4`. -/
theorem exists_isPlanarTriangulation_fin4 :
    ∃ Φ : (⊤ : SimpleGraph (Fin 4)).SurfaceEmbedding.{0, 0},
      Φ.IsPlanarTriangulation ∧
      Φ.faceHypergraph.IsUniform 3 ∧
      Φ.faceHypergraph.order = 4 := by
  classical
  let Φ := completeGraphFin4SurfaceEmbedding
  have hp : Φ.IsPlanar :=
    ⟨isOrientable_completeGraphFin4SurfaceEmbedding, genus_completeGraphFin4SurfaceEmbedding⟩
  have hs : Φ.IsStrong := isStrong_completeGraphFin4SurfaceEmbedding
  have hχ : Φ.eulerChar = 2 := hp.eulerChar_eq_two
  have hcardE : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide
  have hF : Nat.card Φ.Face = 4 := by
    have he := hχ
    rw [SurfaceEmbedding.eulerChar_def, TauCeti.PolygonalComplex.eulerChar_def] at he
    change (Nat.card (Fin 4) : ℤ) -
      Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.GeomEdge + Nat.card Φ.Face = 2 at he
    rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet, hcardE, Nat.card_fin] at he
    omega
  have hsum : (∑ᶠ f : Φ.Face, Φ.sides f) = 12 := by
    rw [Φ.sum_sides_eq_two_mul_edgeCard, hcardE]
  have hsides : ∀ f : Φ.Face, Φ.sides f = 3 := by
    have _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
    rw [finsum_eq_sum_of_fintype] at hsum
    intro f
    by_contra hne
    have hge : 3 ≤ Φ.sides f := (Φ.isStrong_iff.mp hs f).1
    have hgt : 4 ≤ Φ.sides f := by omega
    have hsum_ge : 13 ≤ ∑ g : Φ.Face, Φ.sides g := by
      have hex : ∑ g : Φ.Face, Φ.sides g =
          Φ.sides f + ∑ g ∈ Finset.univ.erase f, Φ.sides g := by
        rw [← Finset.add_sum_erase Finset.univ Φ.sides (Finset.mem_univ f)]
      have hrest : 3 * (Finset.univ.erase f).card ≤ ∑ g ∈ Finset.univ.erase f, Φ.sides g := by
        calc 3 * (Finset.univ.erase f).card = ∑ _g ∈ Finset.univ.erase f, 3 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ g ∈ Finset.univ.erase f, Φ.sides g :=
              Finset.sum_le_sum fun g _ ↦ (Φ.isStrong_iff.mp hs g).1
      have hcard_er : (Finset.univ.erase f).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ,
          ← Nat.card_eq_fintype_card, hF]
      omega
    omega
  have hpt : Φ.IsPlanarTriangulation := ⟨hp, hs, hsides⟩
  exact ⟨Φ, hpt, hpt.isUniform_faceHypergraph, by rw [SurfaceEmbedding.faceHypergraph_order,
    Nat.card_fin]⟩

/-- Negative witness: the toroidal embedding of $K_{3,3}$ is neither planar nor a triangulation. -/
theorem exists_not_isPlanar_and_not_isTriangulation :
    ∃ (V : Type) (G : SimpleGraph V) (Φ : G.SurfaceEmbedding.{0, 0}),
      ¬ Φ.IsPlanar ∧ ¬ Φ.IsTriangulation' := by
  let Φ := k33TorusEmbedding
  refine ⟨Fin 6, k33Graph, Φ, fun hp ↦ ?_, fun ht ↦ ?_⟩
  · have hg := hp.genus_eq_zero
    rw [genus_k33TorusEmbedding] at hg
    omega
  · have hχ : Φ.eulerChar = 0 := by
      have h := Φ.eulerChar_eq_two_sub_two_mul_genus isOrientable_k33TorusEmbedding
      rw [genus_k33TorusEmbedding] at h
      omega
    have hcardE : k33Graph.edgeSet.ncard = 9 := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      decide
    have hF : Nat.card Φ.Face = 3 := by
      have he := hχ
      rw [SurfaceEmbedding.eulerChar_def, TauCeti.PolygonalComplex.eulerChar_def] at he
      change (Nat.card (Fin 6) : ℤ) -
        Nat.card k33Graph.toSerreGraph.GeomEdge + Nat.card Φ.Face = 0 at he
      rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet, hcardE, Nat.card_fin] at he
      omega
    have hmul := ht.three_mul_faceCard
    rw [hF, hcardE] at hmul
    omega

end NonVacuityWitnesses

end SimpleGraph
