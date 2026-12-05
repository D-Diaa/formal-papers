/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.Basic
public import PaperLib.Combinatorics.SurfaceEmbedding.Examples
public import PaperLib.Combinatorics.SurfaceEmbedding.TorusWitness
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import PaperLib.Combinatorics.SurfaceEmbedding.CutComponents
import PaperLib.Combinatorics.SurfaceEmbedding.Homology
import PaperLib.Combinatorics.SurfaceEmbedding.Iso
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Oriented Planar Triangulations, Trivalent Dual Graphs, and Vertex-Link Cycles

This module develops the combinatorial duality theory of oriented planar triangulations on
`SimpleGraph.SurfaceEmbedding`, their trivalent simple dual graphs, and primal vertex-link
dual cycles:

1. **Oriented triangulations and edge-partner duality**: `SurfaceEmbedding.IsTriangulation`,
   `SurfaceEmbedding.IsConsistentOrientation`, `SurfaceEmbedding.IsOrientedPlanarTriangulation`,
   `cornerDartEquiv`, `cornerOfDart`, `faceOfDart`, `faceOfDart_ne_faceOfDart_symm`.
2. **Simple trivalent dual graphs**: `SurfaceEmbedding.dualGraph`, `SurfaceEmbedding.IsSimpleDual`,
   automatic dual simplicity for triangulations on at least `4` vertices
   (`isSimpleDual_of_four_le_card`), reversal-equivariant `dualDartEquiv`, trivalence
   (`dualGraph_degree_eq_three`), and connectivity (`dualGraph_connected`).
3. **Vertex-link rotation and dual cycles**: `vertexRotPerm`, `linkLen`, `three_le_linkLen`,
   `vertexLinkDart`, `vertexLinkFaces`, and the closed dual walk `vertexLinkDualWalk` around every
   primal vertex.
4. **Concrete `[Nontrivial]` triangulation witnesses**: `completeGraphFin4SurfaceEmbedding` ($K_4$)
   and negative witness `k33TorusEmbedding` ($K_{3,3}$).

## Main declarations

* `SimpleGraph.SurfaceEmbedding.IsTriangulation`,
  `SimpleGraph.SurfaceEmbedding.IsConsistentOrientation`,
  `SimpleGraph.SurfaceEmbedding.IsOrientedPlanarTriangulation`.
* `SimpleGraph.SurfaceEmbedding.cornerDartEquiv`, `SimpleGraph.SurfaceEmbedding.cornerOfDart`,
  `SimpleGraph.SurfaceEmbedding.faceOfDart`,
  `SimpleGraph.SurfaceEmbedding.faceOfDart_ne_faceOfDart_symm`.
* `SimpleGraph.SurfaceEmbedding.dualGraph`, `SimpleGraph.SurfaceEmbedding.IsSimpleDual`,
  `SimpleGraph.SurfaceEmbedding.isSimpleDual_of_four_le_card`,
  `SimpleGraph.SurfaceEmbedding.dualDartEquiv`,
  `SimpleGraph.SurfaceEmbedding.dualGraph_degree_eq_three`,
  `SimpleGraph.SurfaceEmbedding.dualGraph_connected`.
* `SimpleGraph.SurfaceEmbedding.vertexRotPerm`, `SimpleGraph.SurfaceEmbedding.linkLen`,
  `SimpleGraph.SurfaceEmbedding.three_le_linkLen`, `SimpleGraph.SurfaceEmbedding.vertexLinkDart`,
  `SimpleGraph.SurfaceEmbedding.vertexLinkFaces`,
  `SimpleGraph.SurfaceEmbedding.vertexLinkDualWalk`.
-/

public section

universe u w

namespace SimpleGraph

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

namespace SurfaceEmbedding

section TriangulationAndOrientation

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- A closed 2-cell embedding is a *triangulation* if it is strong and every face has `3` sides. -/
def IsTriangulation : Prop := Φ.IsStrong ∧ ∀ f : Φ.Face, Φ.sides f = 3

theorem isTriangulation_def :
    Φ.IsTriangulation = (Φ.IsStrong ∧ ∀ f : Φ.Face, Φ.sides f = 3) := by rfl

@[simp, grind =] theorem isTriangulation_iff :
    Φ.IsTriangulation ↔ Φ.IsStrong ∧ ∀ f : Φ.Face, Φ.sides f = 3 := Iff.rfl

/-- A closed 2-cell embedding is *consistently oriented* if any two distinct corners on the same
geometric edge carry mutually reverse darts (`σ ≡ true` orientation). -/
def IsConsistentOrientation : Prop :=
  ∀ c₁ c₂ : Φ.toSurfaceModel.Corner, c₁ ≠ c₂ →
    G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₁) =
      G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₂) →
    Φ.toSurfaceModel.outgoing c₂ = (Φ.toSurfaceModel.outgoing c₁).symm

theorem isConsistentOrientation_def : Φ.IsConsistentOrientation =
    (∀ c₁ c₂ : Φ.toSurfaceModel.Corner, c₁ ≠ c₂ →
      G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₁) =
        G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₂) →
      Φ.toSurfaceModel.outgoing c₂ = (Φ.toSurfaceModel.outgoing c₁).symm) := by rfl

@[simp, grind =] theorem isConsistentOrientation_iff : Φ.IsConsistentOrientation ↔
    ∀ c₁ c₂ : Φ.toSurfaceModel.Corner, c₁ ≠ c₂ →
      G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₁) =
        G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₂) →
      Φ.toSurfaceModel.outgoing c₂ = (Φ.toSurfaceModel.outgoing c₁).symm := Iff.rfl

variable {Φ} in
/-- Every consistently oriented surface embedding is orientable. -/
theorem IsConsistentOrientation.isOrientable (h : Φ.IsConsistentOrientation) : Φ.IsOrientable := by
  rw [Φ.isOrientable_iff, PolygonalComplex.isOrientable_iff]
  exact ⟨fun _ ↦ true, fun c₁ c₂ hne hgeom ↦ by
    rw [orientedSide_of_eq_true _ rfl, orientedSide_of_eq_true _ rfl]; exact h c₁ c₂ hne hgeom⟩

/-- An *oriented planar triangulation* is a consistently oriented triangulation with `χ = 2`. -/
def IsOrientedPlanarTriangulation : Prop :=
  Φ.IsTriangulation ∧ Φ.IsConsistentOrientation ∧ Φ.eulerChar = 2

theorem isOrientedPlanarTriangulation_def : Φ.IsOrientedPlanarTriangulation =
    (Φ.IsTriangulation ∧ Φ.IsConsistentOrientation ∧ Φ.eulerChar = 2) := by rfl

@[simp, grind =] theorem isOrientedPlanarTriangulation_iff : Φ.IsOrientedPlanarTriangulation ↔
    Φ.IsTriangulation ∧ Φ.IsConsistentOrientation ∧ Φ.eulerChar = 2 := Iff.rfl

variable {Φ} in
/-- Every oriented planar triangulation has combinatorial genus `0`. -/
theorem IsOrientedPlanarTriangulation.genus_eq_zero (h : Φ.IsOrientedPlanarTriangulation) :
    Φ.genus = 0 := by
  obtain ⟨-, ho, hχ2⟩ := Φ.isOrientedPlanarTriangulation_iff.mp h
  have hχ := Φ.eulerChar_eq_two_sub_two_mul_genus ho.isOrientable; omega

/-- Under a consistent orientation, `Φ.toSurfaceModel.outgoing` is bijective. -/
theorem outgoing_bijective (ho : Φ.IsConsistentOrientation) :
    Function.Bijective Φ.toSurfaceModel.outgoing := by
  classical
  let S := Φ.toSurfaceModel
  have _ : Finite S.Corner := inferInstance; have _ : Finite S.graph.E := Φ.finite_dart
  have _ : Fintype S.Corner := Fintype.ofFinite _; have _ : Fintype S.graph.E := Fintype.ofFinite _
  refine (Fintype.bijective_iff_injective_and_card S.outgoing).mpr ⟨fun c₁ c₂ heq ↦ ?_, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Φ.toSurfaceModel_isClosed.natCard_corner_eq_two_mul_geomEdge,
      S.natCard_dart_eq_two_mul_geomEdge]⟩
  by_contra hne
  have hrev := ho c₁ c₂ hne (congrArg G.toSerreGraph.toGeomEdge heq)
  rw [heq] at hrev; exact S.graph.rev_ne _ hrev.symm

/-- Canonical equivalence between corners of a consistently oriented embedding and primal darts. -/
noncomputable def cornerDartEquiv (ho : Φ.IsConsistentOrientation) :
    Φ.toSurfaceModel.Corner ≃ G.Dart :=
  Equiv.ofBijective Φ.toSurfaceModel.outgoing (Φ.outgoing_bijective ho)

@[simp, grind =] theorem cornerDartEquiv_apply (ho : Φ.IsConsistentOrientation)
    (c : Φ.toSurfaceModel.Corner) : Φ.cornerDartEquiv ho c = Φ.toSurfaceModel.outgoing c := by rfl

/-- The unique corner of a consistently oriented embedding whose outgoing boundary dart is `d`. -/
noncomputable def cornerOfDart (ho : Φ.IsConsistentOrientation) (d : G.Dart) :
    Φ.toSurfaceModel.Corner := (Φ.cornerDartEquiv ho).symm d

theorem cornerOfDart_def (ho : Φ.IsConsistentOrientation) (d : G.Dart) :
    Φ.cornerOfDart ho d = (Φ.cornerDartEquiv ho).symm d := by rfl

@[simp, grind =] theorem cornerDartEquiv_symm_apply (ho : Φ.IsConsistentOrientation) (d : G.Dart) :
    (Φ.cornerDartEquiv ho).symm d = Φ.cornerOfDart ho d := by rfl

/-- The unique face of a consistently oriented embedding containing `d` as a boundary side. -/
@[expose] noncomputable def faceOfDart (ho : Φ.IsConsistentOrientation) (d : G.Dart) : Φ.Face :=
  (Φ.cornerOfDart ho d).1

theorem faceOfDart_def (ho : Φ.IsConsistentOrientation) (d : G.Dart) :
    Φ.faceOfDart ho d = (Φ.cornerOfDart ho d).1 := by rfl

@[simp, grind =] theorem outgoing_cornerOfDart (ho : Φ.IsConsistentOrientation) (d : G.Dart) :
    Φ.toSurfaceModel.outgoing (Φ.cornerOfDart ho d) = d := (Φ.cornerDartEquiv ho).apply_symm_apply d

@[simp, grind =] theorem side_cornerOfDart (ho : Φ.IsConsistentOrientation) (d : G.Dart) :
    Φ.side (Φ.faceOfDart ho d) (Φ.cornerOfDart ho d).2 = d := by
  have h := Φ.outgoing_cornerOfDart ho d; rwa [Φ.toSurfaceModel.outgoing_def] at h

@[simp, grind =] theorem cornerOfDart_outgoing (ho : Φ.IsConsistentOrientation)
    (c : Φ.toSurfaceModel.Corner) : Φ.cornerOfDart ho (Φ.toSurfaceModel.outgoing c) = c :=
  (Φ.cornerDartEquiv ho).symm_apply_apply c

@[simp, grind =] theorem cornerOfDart_side (ho : Φ.IsConsistentOrientation) (f : Φ.Face)
    (i : Fin (Φ.sides f)) : Φ.cornerOfDart ho (Φ.side f i) = ⟨f, i⟩ := by
  have h : Φ.toSurfaceModel.outgoing (⟨f, i⟩ : Φ.toSurfaceModel.Corner) = Φ.side f i :=
    Φ.toSurfaceModel.outgoing_def ⟨f, i⟩
  simpa [h] using Φ.cornerOfDart_outgoing ho ⟨f, i⟩

@[simp, grind =] theorem faceOfDart_side (ho : Φ.IsConsistentOrientation) (f : Φ.Face)
    (i : Fin (Φ.sides f)) : Φ.faceOfDart ho (Φ.side f i) = f := by
  rw [faceOfDart_def, cornerOfDart_side]

/-- Under a consistent orientation, every dart appears on a unique corner of `Φ`. -/
theorem existsUnique_corner_outgoing (ho : Φ.IsConsistentOrientation) (d : G.Dart) :
    ∃! c : Φ.toSurfaceModel.Corner, Φ.toSurfaceModel.outgoing c = d :=
  ⟨Φ.cornerOfDart ho d, Φ.outgoing_cornerOfDart ho d,
    fun _ hc ↦ by rw [← hc, Φ.cornerOfDart_outgoing ho]⟩

/-- In a strong consistently oriented embedding, mutually reverse darts belong to distinct faces. -/
theorem faceOfDart_ne_faceOfDart_symm (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (d : G.Dart) : Φ.faceOfDart ho d ≠ Φ.faceOfDart ho d.symm := by
  intro heq
  rcases h1eq : Φ.cornerOfDart ho d with ⟨(f₁ : Φ.Face), (i₁ : Fin (Φ.sides f₁))⟩
  rcases h2eq : Φ.cornerOfDart ho d.symm with ⟨(f₂ : Φ.Face), (i₂ : Fin (Φ.sides f₂))⟩
  have hf : f₁ = f₂ := (show Φ.faceOfDart ho d = f₁ by rw [faceOfDart_def, h1eq]).symm.trans
    (heq.trans (by rw [faceOfDart_def, h2eq]))
  subst hf
  have h1 : Φ.side f₁ i₁ = d := by
    have := Φ.outgoing_cornerOfDart ho d; rwa [h1eq, Φ.toSurfaceModel.outgoing_def] at this
  have h2 : Φ.side f₁ i₂ = d.symm := by
    have := Φ.outgoing_cornerOfDart ho d.symm; rwa [h2eq, Φ.toSurfaceModel.outgoing_def] at this
  obtain ⟨h3, hinj⟩ := (Φ.isStrong_iff.mp hstr) f₁
  have hrot1 : finRotate (Φ.sides f₁) i₁ = i₂ := hinj <| by
    change (Φ.side f₁ (finRotate (Φ.sides f₁) i₁)).fst = (Φ.side f₁ i₂).fst
    rw [← Φ.tgt_side f₁ i₁, h1, h2]; rfl
  have hrot2 : finRotate (Φ.sides f₁) i₂ = i₁ := hinj <| by
    change (Φ.side f₁ (finRotate (Φ.sides f₁) i₂)).fst = (Φ.side f₁ i₁).fst
    rw [← Φ.tgt_side f₁ i₂, h1, h2]; rfl
  have hval : ∀ j : Fin (Φ.sides f₁),
      (finRotate (Φ.sides f₁) j : ℕ) = (j.1 + 1) % Φ.sides f₁ := fun j ↦ by
    have _ : NeZero (Φ.sides f₁) := ⟨(Φ.sides_pos f₁).ne'⟩
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have htwo := congrArg Fin.val (hrot1 ▸ hrot2)
  rw [hval, hval, Nat.mod_add_mod] at htwo; have hi₁ := i₁.2
  by_cases hlt : i₁.1 + 2 < Φ.sides f₁
  · rw [show i₁.1 + 1 + 1 = i₁.1 + 2 by omega, Nat.mod_eq_of_lt hlt] at htwo; omega
  · rw [show i₁.1 + 1 + 1 = (i₁.1 + 2 - Φ.sides f₁) + Φ.sides f₁ by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at htwo; omega

end TriangulationAndOrientation

section DualGraph

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- The simple dual graph on the faces of `Φ`: distinct faces sharing a geometric edge of `G`. -/
def dualGraph : SimpleGraph Φ.Face where
  Adj u w := u ≠ w ∧ ∃ c₁ c₂ : Φ.toSurfaceModel.Corner, c₁.1 = u ∧ c₂.1 = w ∧
    G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₁) =
      G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₂)
  symm := ⟨fun _ _ ⟨hne, c₁, c₂, h1, h2, heq⟩ ↦ ⟨hne.symm, c₂, c₁, h2, h1, heq.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem dualGraph_adj_iff {u w : Φ.Face} :
    Φ.dualGraph.Adj u w ↔ u ≠ w ∧ ∃ c₁ c₂ : Φ.toSurfaceModel.Corner, c₁.1 = u ∧ c₂.1 = w ∧
      G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₁) =
        G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₂) := Iff.rfl

/-- Under a consistent orientation, two faces are adjacent in `Φ.dualGraph` iff they are distinct
and separated by some dart `d` and its reverse `d.symm`. -/
theorem dualGraph_adj_iff_exists_dart (ho : Φ.IsConsistentOrientation) {u w : Φ.Face} :
    Φ.dualGraph.Adj u w ↔
      u ≠ w ∧ ∃ d : G.Dart, Φ.faceOfDart ho d = u ∧ Φ.faceOfDart ho d.symm = w := by
  rw [dualGraph_adj_iff]; refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro ⟨c₁, c₂, rfl, rfl, hgeom⟩
    have hrev := ho c₁ c₂ (fun h ↦ hne (congrArg Sigma.fst h)) hgeom
    refine ⟨Φ.toSurfaceModel.outgoing c₁, congrArg Sigma.fst (Φ.cornerOfDart_outgoing ho c₁), ?_⟩
    exact congrArg Sigma.fst (by rw [← hrev]; exact Φ.cornerOfDart_outgoing ho c₂)
  · rintro ⟨d, rfl, rfl⟩
    refine ⟨Φ.cornerOfDart ho d, Φ.cornerOfDart ho d.symm, rfl, rfl, ?_⟩
    rw [outgoing_cornerOfDart, outgoing_cornerOfDart]
    exact (G.toSerreGraph.toGeomEdge_rev d).symm

private lemma toGeomEdge_eq_iff_edge_eq {x y : G.Dart} :
    G.toSerreGraph.toGeomEdge x = G.toSerreGraph.toGeomEdge y ↔ x.edge = y.edge := by
  let x' : G.toSerreGraph.E := x; let y' : G.toSerreGraph.E := y
  change G.toSerreGraph.toGeomEdge x' = G.toSerreGraph.toGeomEdge y' ↔
    s(x.fst, x.snd) = s(y.fst, y.snd)
  rw [G.toSerreGraph.toGeomEdge_eq_toGeomEdge_iff, Sym2.eq_iff]
  refine ⟨fun h ↦ h.elim (fun h ↦ by have : y = x := h; subst this; exact .inl ⟨rfl, rfl⟩)
      (fun h ↦ by have : y = x.symm := h; subst this; exact .inr ⟨rfl, rfl⟩),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl (Dart.ext _ _ (Prod.ext h1.symm h2.symm)))
      (fun ⟨h1, h2⟩ ↦ .inr (Dart.ext _ _ (Prod.ext h2.symm h1.symm)))⟩

/-- The dual graph of every closed 2-cell surface embedding is connected. -/
theorem dualGraph_connected : Φ.dualGraph.Connected := by
  refine (SimpleGraph.connected_iff Φ.dualGraph).mpr ⟨fun f₀ f₁ ↦ ?_, ?_⟩
  · let A : Set Φ.Face := {f | Φ.dualGraph.Reachable f₀ f}
    have hsum : Φ.faceSumEdges A = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      obtain ⟨_, c₁, c₂, h1, h2, hA1, hA2⟩ := Φ.mem_faceSumEdges_iff_exists_corners.mp he
      have hadj : Φ.dualGraph.Adj c₁.1 c₂.1 :=
        ⟨fun h ↦ hA2 (h ▸ hA1), c₁, c₂, rfl, rfl,
          toGeomEdge_eq_iff_edge_eq.mpr (h1.trans h2.symm)⟩
      exact hA2 (hA1.trans hadj.reachable)
    rcases (Φ.faceSumEdges_eq_empty_iff A).mp hsum with hemp | huniv
    · exact absurd (Set.eq_empty_iff_forall_notMem.mp hemp f₀ (Reachable.refl f₀)) id
    · have hf₁ : f₁ ∈ A := by rw [huniv]; trivial
      exact hf₁
  · obtain ⟨e⟩ := (inferInstance : Nonempty Φ.toSurfaceModel.graph.E)
    obtain ⟨c, -⟩ := Φ.toSurfaceModel.exists_outgoing_eq e; exact ⟨c.1⟩

/-- A surface embedding has a *simple dual* if any two distinct faces share at most one edge. -/
def IsSimpleDual : Prop :=
  ∀ c₁ c₂ d₁ d₂ : Φ.toSurfaceModel.Corner,
    c₁.1 ≠ c₂.1 → c₁.1 = d₁.1 → c₂.1 = d₂.1 →
    G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₁) =
      G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₂) →
    G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing d₁) =
      G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing d₂) →
    G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₁) =
      G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing d₁)

theorem isSimpleDual_def :
    Φ.IsSimpleDual =
      (∀ c₁ c₂ d₁ d₂ : Φ.toSurfaceModel.Corner,
        c₁.1 ≠ c₂.1 → c₁.1 = d₁.1 → c₂.1 = d₂.1 →
        G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₁) =
          G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₂) →
        G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing d₁) =
          G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing d₂) →
        G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₁) =
          G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing d₁)) := by rfl

@[simp, grind =]
theorem isSimpleDual_iff :
    Φ.IsSimpleDual ↔
      ∀ c₁ c₂ d₁ d₂ : Φ.toSurfaceModel.Corner,
        c₁.1 ≠ c₂.1 → c₁.1 = d₁.1 → c₂.1 = d₂.1 →
        G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₁) =
          G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₂) →
        G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing d₁) =
          G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing d₂) →
        G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing c₁) =
          G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing d₁) := Iff.rfl

private lemma mem_faceVertices_of_mem_edge {f : Φ.Face} {i : Fin (Φ.sides f)} {w : V}
    (hw : w ∈ (Φ.side f i).edge) : w ∈ Φ.faceVertices f := by
  rw [Φ.mem_faceVertices_iff]
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  exacts [⟨i, rfl⟩, ⟨finRotate (Φ.sides f) i, (Φ.tgt_side f i).symm⟩]

private lemma triangle_edge_mem_of_mem_faceVertices (htri : Φ.IsTriangulation) (f : Φ.Face)
    {u w : V} (hne : u ≠ w) (hu : u ∈ Φ.faceVertices f) (hw : w ∈ Φ.faceVertices f) :
    s(u, w) ∈ Φ.faceEdges f := by
  obtain ⟨i, rfl⟩ := Φ.mem_faceVertices_iff.mp hu; obtain ⟨j, rfl⟩ := Φ.mem_faceVertices_iff.mp hw
  have haux : ∀ {n : ℕ} (hn : n = 3) (a b : Fin n), a ≠ b →
      b = finRotate n a ∨ a = finRotate n b := fun hn a b hab ↦ by
    subst hn; fin_cases a <;> fin_cases b <;> simp [finRotate_apply] at hab ⊢
  rw [Φ.mem_faceEdges_iff]
  rcases haux (htri.2 f) i j (fun h ↦ hne (congrArg (Φ.faceVertex f) h)) with rfl | rfl
  · exact ⟨i, by rw [Φ.faceVertex_def, Φ.faceVertex_def, ← Φ.tgt_side f i]; rfl⟩
  · exact ⟨j, by rw [Φ.faceVertex_def, Φ.faceVertex_def, ← Φ.tgt_side f j, Sym2.eq_swap]; rfl⟩

/-- Every closed triangulation on at least `4` vertices has a simple dual graph. -/
theorem isSimpleDual_of_four_le_card (htri : Φ.IsTriangulation) (hcard : 4 ≤ Nat.card V) :
    Φ.IsSimpleDual := by
  classical
  rintro ⟨(f₁ : Φ.Face), (i₁ : Fin (Φ.sides f₁))⟩ ⟨(f₂ : Φ.Face), (i₂ : Fin (Φ.sides f₂))⟩
    ⟨(f₁' : Φ.Face), (j₁ : Fin (Φ.sides f₁'))⟩ ⟨(f₂' : Φ.Face), (j₂ : Fin (Φ.sides f₂'))⟩
    hfne hf1 hf2 hge1 hge2
  dsimp only at hfne hf1 hf2; subst hf1; subst hf2; by_contra hneq
  have hi₁j₁ : i₁ ≠ j₁ := fun h ↦ hneq (by subst h; rfl)
  have he1 : (Φ.side f₁ i₁).edge = (Φ.side f₂ i₂).edge := by
    rw [Φ.toSurfaceModel.outgoing_def, Φ.toSurfaceModel.outgoing_def] at hge1
    exact toGeomEdge_eq_iff_edge_eq.mp hge1
  have he2 : (Φ.side f₁ j₁).edge = (Φ.side f₂ j₂).edge := by
    rw [Φ.toSurfaceModel.outgoing_def, Φ.toSurfaceModel.outgoing_def] at hge2
    exact toGeomEdge_eq_iff_edge_eq.mp hge2
  have hstr := Φ.isStrong_iff.mp htri.1
  have hsub : Φ.faceVertices f₁ ⊆ Φ.faceVertices f₂ := fun w hw ↦ by
    obtain ⟨k, rfl⟩ := Φ.mem_faceVertices_iff.mp hw
    have hmem : ∀ {n : ℕ} (hn : n = 3) (a b c : Fin n), a ≠ b →
        c = a ∨ c = finRotate n a ∨ c = b ∨ c = finRotate n b := fun hn a b c hab ↦ by
      subst hn; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [finRotate_apply] at hab ⊢
    rcases hmem (htri.2 f₁) i₁ j₁ k hi₁j₁ with rfl | rfl | rfl | rfl
    · exact Φ.mem_faceVertices_of_mem_edge (by rw [← he1]; exact Sym2.mem_mk_left _ _)
    · rw [Φ.faceVertex_def, ← Φ.tgt_side f₁ i₁]
      exact Φ.mem_faceVertices_of_mem_edge (by rw [← he1]; exact Sym2.mem_mk_right _ _)
    · exact Φ.mem_faceVertices_of_mem_edge (by rw [← he2]; exact Sym2.mem_mk_left _ _)
    · rw [Φ.faceVertex_def, ← Φ.tgt_side f₁ j₁]
      exact Φ.mem_faceVertices_of_mem_edge (by rw [← he2]; exact Sym2.mem_mk_right _ _)
  have hfv_eq : Φ.faceVertices f₁ = Φ.faceVertices f₂ := by
    have hfin2 : (Φ.faceVertices f₂).Finite := by rw [Φ.faceVertices_def]; exact Set.finite_range _
    refine Set.eq_of_subset_of_ncard_le hsub ?_ hfin2
    rw [Φ.faceVertices_def, Φ.faceVertices_def, Set.ncard_range_of_injective (hstr f₁).2,
      Set.ncard_range_of_injective (hstr f₂).2, Nat.card_fin, Nat.card_fin, htri.2 f₁, htri.2 f₂]
  have hfe_eq : Φ.faceEdges f₁ = Φ.faceEdges f₂ := by
    ext e; constructor <;> intro he <;> obtain ⟨k, rfl⟩ := Φ.mem_faceEdges_iff.mp he
    · exact Φ.triangle_edge_mem_of_mem_faceVertices htri f₂ (Φ.side f₁ k).adj.ne
        (hfv_eq ▸ Φ.mem_faceVertices_of_mem_edge (Sym2.mem_mk_left _ _))
        (hfv_eq ▸ Φ.mem_faceVertices_of_mem_edge (Sym2.mem_mk_right _ _))
    · exact Φ.triangle_edge_mem_of_mem_faceVertices htri f₁ (Φ.side f₂ k).adj.ne
        (hfv_eq.symm ▸ Φ.mem_faceVertices_of_mem_edge (Sym2.mem_mk_left _ _))
        (hfv_eq.symm ▸ Φ.mem_faceVertices_of_mem_edge (Sym2.mem_mk_right _ _))
  have hsum : Φ.faceSumEdges ({f₁, f₂} : Set Φ.Face) = ∅ := by
    ext e; simp only [Set.mem_empty_iff_false, iff_false]
    rw [Φ.faceSumEdges_eq_odd_faceEdges_of_isStrong htri.1]; rintro ⟨_, hodd⟩
    by_cases h1 : e ∈ Φ.faceEdges f₁
    · have hset : {f : Φ.Face | f ∈ ({f₁, f₂} : Set Φ.Face) ∧ e ∈ Φ.faceEdges f} = {f₁, f₂} := by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          and_iff_left_iff_imp]; rintro (rfl | rfl); exacts [h1, hfe_eq ▸ h1]
      have h2 : Nat.card {f : Φ.Face // f ∈ ({f₁, f₂} : Set Φ.Face) ∧ e ∈ Φ.faceEdges f} = 2 := by
        change Nat.card
          (↑({f : Φ.Face | f ∈ ({f₁, f₂} : Set Φ.Face) ∧ e ∈ Φ.faceEdges f} : Set _)) = 2
        rw [Nat.card_coe_set_eq, hset]; exact Set.ncard_pair hfne
      rw [h2] at hodd; exact Nat.not_odd_iff_even.mpr even_two hodd
    · have hset : {f : Φ.Face | f ∈ ({f₁, f₂} : Set Φ.Face) ∧ e ∈ Φ.faceEdges f} = ∅ := by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]; rintro (rfl | rfl); exacts [h1, hfe_eq ▸ h1]
      have h0 : Nat.card {f : Φ.Face // f ∈ ({f₁, f₂} : Set Φ.Face) ∧ e ∈ Φ.faceEdges f} = 0 := by
        change Nat.card
          (↑({f : Φ.Face | f ∈ ({f₁, f₂} : Set Φ.Face) ∧ e ∈ Φ.faceEdges f} : Set _)) = 0
        rw [Nat.card_coe_set_eq, hset, Set.ncard_empty]
      rw [h0] at hodd; exact Nat.not_odd_iff_even.mpr Even.zero hodd
  have huniv : ({f₁, f₂} : Set Φ.Face) = Set.univ :=
    ((Φ.faceSumEdges_eq_empty_iff _).mp hsum).resolve_left (Set.insert_nonempty _ _).ne_empty
  have hall : ∀ v : V, v ∈ Φ.faceVertices f₁ := fun v ↦ by
    obtain ⟨-, hconn, -⟩ := (Φ.toSurfaceModel.hasSurfaceLink_iff v).mp (Φ.hasSurfaceLink v)
    obtain ⟨⟨⟨e, he⟩⟩, -⟩ := (Φ.toSurfaceModel.vertexLink v).connected_iff.mp hconn
    let ed : G.Dart := e
    obtain ⟨⟨(f : Φ.Face), (k : Fin (Φ.sides f))⟩, hfk | hfk⟩ :=
      Φ.toSurfaceModel.exists_outgoing_eq e
    · have hside : Φ.side f k = ed := (Φ.toSurfaceModel.outgoing_def ⟨f, k⟩).symm.trans hfk
      have hfv : v ∈ Φ.faceVertices f :=
        Φ.mem_faceVertices_iff.mpr ⟨k, (congrArg (fun d : G.Dart ↦ d.fst) hside).trans he⟩
      rcases Set.mem_insert_iff.mp (huniv.symm ▸ Set.mem_univ f) with rfl | rfl
      exacts [hfv, hfv_eq.symm ▸ hfv]
    · have hside : Φ.side f k = ed.symm := (Φ.toSurfaceModel.outgoing_def ⟨f, k⟩).symm.trans hfk
      have hfv : v ∈ Φ.faceVertices f := Φ.mem_faceVertices_of_mem_edge (i := k) <| by
        rw [hside, Dart.edge_symm]; exact (show ed.fst = v from he) ▸ Sym2.mem_mk_left _ _
      rcases Set.mem_insert_iff.mp (huniv.symm ▸ Set.mem_univ f) with rfl | rfl
      exacts [hfv, hfv_eq.symm ▸ hfv]
  have _ : Finite V := Φ.finite_vertex
  have hle3 := Nat.card_le_card_of_surjective (Φ.faceVertex f₁)
    (fun w ↦ Φ.mem_faceVertices_iff.mp (hall w))
  rw [Nat.card_fin, htri.2 f₁] at hle3; omega

/-- Under `IsStrong`, `IsConsistentOrientation`, and `IsSimpleDual`, a primal dart is uniquely
determined by `(faceOfDart ho d, faceOfDart ho d.symm)`. -/
theorem dart_eq_of_faceOfDart_eq (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) {d₁ d₂ : G.Dart}
    (hf1 : Φ.faceOfDart ho d₁ = Φ.faceOfDart ho d₂)
    (hf2 : Φ.faceOfDart ho d₁.symm = Φ.faceOfDart ho d₂.symm) : d₁ = d₂ := by
  have hge := hsd (Φ.cornerOfDart ho d₁) (Φ.cornerOfDart ho d₁.symm)
    (Φ.cornerOfDart ho d₂) (Φ.cornerOfDart ho d₂.symm)
    (Φ.faceOfDart_ne_faceOfDart_symm hstr ho d₁) hf1 hf2
    (by rw [outgoing_cornerOfDart, outgoing_cornerOfDart]
        exact (G.toSerreGraph.toGeomEdge_rev d₁).symm)
    (by rw [outgoing_cornerOfDart, outgoing_cornerOfDart]
        exact (G.toSerreGraph.toGeomEdge_rev d₂).symm)
  rw [outgoing_cornerOfDart, outgoing_cornerOfDart] at hge
  rcases Sym2.eq_iff.mp (toGeomEdge_eq_iff_edge_eq.mp hge) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Dart.ext _ _ (Prod.ext h1 h2)
  · exact (Φ.faceOfDart_ne_faceOfDart_symm hstr ho d₁
      (hf1.trans (congrArg (Φ.faceOfDart ho) (Dart.ext _ _ (Prod.ext h2.symm h1.symm))))).elim

/-- Reversal-equivariant bijection between dual darts (`Φ.dualGraph.Dart`) and primal darts. -/
noncomputable def dualDartEquiv (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) : Φ.dualGraph.Dart ≃ G.Dart :=
  (Equiv.ofBijective
    (fun d : G.Dart ↦ (⟨(Φ.faceOfDart ho d, Φ.faceOfDart ho d.symm),
      (Φ.dualGraph_adj_iff_exists_dart ho).mpr
        ⟨Φ.faceOfDart_ne_faceOfDart_symm hstr ho d, d, rfl, rfl⟩⟩ : Φ.dualGraph.Dart))
    ⟨fun _ _ h ↦ Φ.dart_eq_of_faceOfDart_eq hstr ho hsd
        (congrArg (fun e : Φ.dualGraph.Dart ↦ e.fst) h)
        (congrArg (fun e : Φ.dualGraph.Dart ↦ e.snd) h),
     fun e ↦ by
       obtain ⟨_, d, h1, h2⟩ := (Φ.dualGraph_adj_iff_exists_dart ho).mp e.adj
       exact ⟨d, Dart.ext _ _ (Prod.ext h1 h2)⟩⟩).symm

@[simp, grind =] theorem dualDartEquiv_symm_fst (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (d : G.Dart) :
    ((Φ.dualDartEquiv hstr ho hsd).symm d).fst = Φ.faceOfDart ho d := by rfl

@[simp, grind =] theorem dualDartEquiv_symm_snd (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (d : G.Dart) :
    ((Φ.dualDartEquiv hstr ho hsd).symm d).snd = Φ.faceOfDart ho d.symm := by rfl

@[simp, grind =] theorem dualDartEquiv_symm_map_symm (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (d : G.Dart) :
    (Φ.dualDartEquiv hstr ho hsd).symm d.symm = ((Φ.dualDartEquiv hstr ho hsd).symm d).symm := by
  ext <;> simp

@[simp, grind =] theorem dualDartEquiv_map_symm (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    Φ.dualDartEquiv hstr ho hsd e.symm = (Φ.dualDartEquiv hstr ho hsd e).symm := by
  apply (Φ.dualDartEquiv hstr ho hsd).symm.injective
  rw [Equiv.symm_apply_apply, dualDartEquiv_symm_map_symm, Equiv.symm_apply_apply]

@[simp, grind =] theorem faceOfDart_dualDartEquiv (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    Φ.faceOfDart ho (Φ.dualDartEquiv hstr ho hsd e) = e.fst :=
  congrArg (fun z : Φ.dualGraph.Dart ↦ z.fst) ((Φ.dualDartEquiv hstr ho hsd).symm_apply_apply e)

@[simp, grind =] theorem faceOfDart_dualDartEquiv_symm (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (e : Φ.dualGraph.Dart) :
    Φ.faceOfDart ho (Φ.dualDartEquiv hstr ho hsd e).symm = e.snd :=
  congrArg (fun z : Φ.dualGraph.Dart ↦ z.snd) ((Φ.dualDartEquiv hstr ho hsd).symm_apply_apply e)

/-- In a strong consistently oriented simple-dual embedding, `Φ.dualGraph.degree u = Φ.sides u`. -/
theorem dualGraph_degree_eq_sides [Fintype Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (u : Φ.Face) :
    Φ.dualGraph.degree u = Φ.sides u := by
  rw [SimpleGraph.degree, ← Fintype.card_fin (Φ.sides u)]; symm
  refine Finset.card_bij (fun (i : Fin (Φ.sides u)) _ ↦ Φ.faceOfDart ho (Φ.side u i).symm)
    (fun i _ ↦ ?_) (fun i _ j _ heq ↦ ?_) (fun w hw ↦ ?_)
  · rw [Φ.dualGraph.mem_neighborFinset, Φ.dualGraph_adj_iff_exists_dart ho]
    exact ⟨by simpa [Φ.faceOfDart_side ho u i] using
      Φ.faceOfDart_ne_faceOfDart_symm hstr ho (Φ.side u i), Φ.side u i,
      Φ.faceOfDart_side ho u i, rfl⟩
  · have hd : Φ.side u i = Φ.side u j := Φ.dart_eq_of_faceOfDart_eq hstr ho hsd
      ((Φ.faceOfDart_side ho u i).trans (Φ.faceOfDart_side ho u j).symm) heq
    have hc : (⟨u, i⟩ : Φ.toSurfaceModel.Corner) = ⟨u, j⟩ := by
      rw [← Φ.cornerOfDart_side ho u i, ← Φ.cornerOfDart_side ho u j, hd]
    exact eq_of_heq (Sigma.mk.inj_iff.mp hc).2
  · have hadj : Φ.dualGraph.Adj u w := (Φ.dualGraph.mem_neighborFinset u w).mp hw
    let d : G.Dart := Φ.dualDartEquiv hstr ho hsd ⟨(u, w), hadj⟩
    have hf : Φ.faceOfDart ho d = u := Φ.faceOfDart_dualDartEquiv hstr ho hsd ⟨(u, w), hadj⟩
    have hf' : Φ.faceOfDart ho d.symm = w :=
      Φ.faceOfDart_dualDartEquiv_symm hstr ho hsd ⟨(u, w), hadj⟩
    rcases hc : Φ.cornerOfDart ho d with ⟨(f : Φ.Face), (i : Fin (Φ.sides f))⟩
    have hfu : f = u := (show Φ.faceOfDart ho d = f by rw [faceOfDart_def, hc]).symm.trans hf
    subst hfu
    have hside : Φ.side f i = d := by
      have := Φ.outgoing_cornerOfDart ho d; rwa [hc, Φ.toSurfaceModel.outgoing_def] at this
    exact ⟨i, Finset.mem_univ _, by rw [hside, hf']⟩

/-- The dual graph of a consistently oriented simple-dual triangulation is 3-regular (trivalent). -/
theorem dualGraph_degree_eq_three [Fintype Φ.Face] [DecidableRel Φ.dualGraph.Adj]
    (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual)
    (u : Φ.Face) : Φ.dualGraph.degree u = 3 :=
  (Φ.dualGraph_degree_eq_sides htri.1 ho hsd u).trans (htri.2 u)

end DualGraph

section VertexLinkCycles

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- The cyclic vertex-rotation permutation on primal darts induced by a consistent orientation. -/
noncomputable def vertexRotPerm (ho : Φ.IsConsistentOrientation) : Equiv.Perm G.Dart where
  toFun d := Φ.toSurfaceModel.outgoing (Φ.toSurfaceModel.nextCorner (Φ.cornerOfDart ho d.symm))
  invFun d := (Φ.toSurfaceModel.incoming (Φ.cornerOfDart ho d)).symm
  left_inv d := by
    simp only [cornerOfDart_outgoing, incoming_nextCorner, outgoing_cornerOfDart, Dart.symm_symm]
  right_inv d := by
    dsimp only; rw [incoming_eq_outgoing_prevCorner]
    have hss : ((Φ.toSurfaceModel.outgoing (Φ.toSurfaceModel.prevCorner (Φ.cornerOfDart ho d)) :
        G.Dart).symm).symm =
        Φ.toSurfaceModel.outgoing (Φ.toSurfaceModel.prevCorner (Φ.cornerOfDart ho d)) :=
      Dart.symm_symm _
    rw [hss, cornerOfDart_outgoing, nextCorner_prevCorner, outgoing_cornerOfDart]

theorem vertexRotPerm_apply (ho : Φ.IsConsistentOrientation) (d : G.Dart) :
    Φ.vertexRotPerm ho d =
      Φ.toSurfaceModel.outgoing (Φ.toSurfaceModel.nextCorner (Φ.cornerOfDart ho d.symm)) := by rfl

theorem vertexRotPerm_symm_apply (ho : Φ.IsConsistentOrientation) (d : G.Dart) :
    (Φ.vertexRotPerm ho).symm d = (Φ.toSurfaceModel.incoming (Φ.cornerOfDart ho d)).symm := by rfl

@[simp, grind =] theorem vertexRotPerm_fst (ho : Φ.IsConsistentOrientation) (d : G.Dart) :
    (Φ.vertexRotPerm ho d).fst = d.fst := by
  rw [vertexRotPerm_apply]
  have h1 : (Φ.toSurfaceModel.outgoing (Φ.toSurfaceModel.nextCorner
      (Φ.cornerOfDart ho d.symm))).fst =
      Φ.toSurfaceModel.cornerVertex (Φ.toSurfaceModel.nextCorner (Φ.cornerOfDart ho d.symm)) :=
    Φ.toSurfaceModel.src_outgoing _
  rw [h1, ← Φ.toSurfaceModel.tgt_outgoing (Φ.cornerOfDart ho d.symm), outgoing_cornerOfDart]; rfl

@[simp, grind =] theorem faceOfDart_vertexRotPerm (ho : Φ.IsConsistentOrientation) (d : G.Dart) :
    Φ.faceOfDart ho (Φ.vertexRotPerm ho d) = Φ.faceOfDart ho d.symm := by
  rw [faceOfDart_def, vertexRotPerm_apply, cornerOfDart_outgoing, nextCorner_fst, faceOfDart_def]

/-- Two primal darts with the same source vertex lie in the same cycle of `vertexRotPerm ho`. -/
theorem vertexRotPerm_sameCycle (ho : Φ.IsConsistentOrientation) {d₁ d₂ : G.Dart}
    (hsrc : d₁.fst = d₂.fst) : (Φ.vertexRotPerm ho).SameCycle d₁ d₂ := by
  let S := Φ.toSurfaceModel; set v := d₁.fst
  obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
  obtain ⟨p⟩ := (S.vertexLink v).preconnected_iff.mp
    ((S.vertexLink v).connected_iff.mp hconn).2 ⟨d₁, rfl⟩ ⟨d₂, hsrc.symm⟩
  have hpath : ∀ {a b : (S.vertexLink v).V}, (S.vertexLink v).Path a b →
      (Φ.vertexRotPerm ho).SameCycle a.1 b.1 := by
    intro a b q; induction q with
    | nil => exact Equiv.Perm.SameCycle.refl _ _
    | @cons x y _ e ih =>
      obtain ⟨⟨⟨c, hc⟩, b0⟩, hs, ht⟩ := e; refine ih.trans ?_
      have hstepOf : ∀ (p q : G.Dart), (S.outgoing c : G.Dart) = p →
          (S.incoming c : G.Dart).symm = q → (Φ.vertexRotPerm ho).symm p = q := fun p q hp hq ↦
        (Φ.vertexRotPerm_symm_apply ho p).trans <|
          (congrArg (fun d : G.Dart ↦ (S.incoming (Φ.cornerOfDart ho d) : G.Dart).symm)
            hp.symm).trans <|
          (congrArg (fun c' : S.Corner ↦ (S.incoming c' : G.Dart).symm)
            (Φ.cornerOfDart_outgoing ho c)).trans hq
      cases b0
      · have hst := hstepOf y.1 x.1
          ((S.vertexLink_src_true ⟨c, hc⟩).symm.trans (congrArg Subtype.val ht))
          ((S.vertexLink_src_false ⟨c, hc⟩).symm.trans (congrArg Subtype.val hs))
        exact ⟨1, by rw [zpow_one]; exact (Φ.vertexRotPerm ho).eq_symm_apply.mp hst.symm⟩
      · have hst := hstepOf x.1 y.1
          ((S.vertexLink_src_true ⟨c, hc⟩).symm.trans (congrArg Subtype.val hs))
          ((S.vertexLink_src_false ⟨c, hc⟩).symm.trans (congrArg Subtype.val ht))
        exact ⟨-1, by rw [zpow_neg, zpow_one]; exact hst⟩
  exact hpath p

/-- The length of the vertex link around a primal vertex `v`. -/
noncomputable def linkLen (v : V) : ℕ := Nat.card (Φ.toSurfaceModel.vertexLink v).V

theorem linkLen_def (v : V) : Φ.linkLen v = Nat.card {d : G.Dart // d.fst = v} := by rfl

/-- Every vertex link of a surface embedding has positive length. -/
theorem linkLen_pos (v : V) : 0 < Φ.linkLen v := by
  have _ : Finite G.Dart := Φ.finite_dart
  obtain ⟨-, hconn, -⟩ := (Φ.toSurfaceModel.hasSurfaceLink_iff v).mp (Φ.hasSurfaceLink v)
  obtain ⟨⟨d⟩, -⟩ := (Φ.toSurfaceModel.vertexLink v).connected_iff.mp hconn
  rw [linkLen_def, Nat.card_pos_iff]; exact ⟨⟨d⟩, inferInstance⟩

/-- Instance witnessing `Φ.linkLen v ≠ 0` so `0 : Fin (Φ.linkLen v)` is available directly. -/
instance instNeZeroLinkLen (v : V) : NeZero (Φ.linkLen v) := ⟨(Φ.linkLen_pos v).ne'⟩

private noncomputable def baseDartAt (v : V) : {d : G.Dart // d.fst = v} :=
  Classical.choice <| by
    obtain ⟨-, hconn, -⟩ := (Φ.toSurfaceModel.hasSurfaceLink_iff v).mp (Φ.hasSurfaceLink v)
    exact ((Φ.toSurfaceModel.vertexLink v).connected_iff.mp hconn).1

/-- The cyclic sequence of primal darts starting at vertex `v` in link order. -/
noncomputable def vertexLinkDart (ho : Φ.IsConsistentOrientation) (v : V) :
    Fin (Φ.linkLen v) → G.Dart := fun m ↦ ((Φ.vertexRotPerm ho) ^ (m : ℕ)) (Φ.baseDartAt v).1

private lemma vertexRotPerm_zpow_fst (ho : Φ.IsConsistentOrientation) (k : ℤ) (d : G.Dart) :
    (((Φ.vertexRotPerm ho) ^ k) d).fst = d.fst := by
  induction k using Int.induction_on generalizing d with
  | zero => simp
  | succ _ ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, vertexRotPerm_fst]
  | pred _ ih =>
    rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, ih]
    simpa using (Φ.vertexRotPerm_fst ho ((Φ.vertexRotPerm ho)⁻¹ d)).symm

@[simp, grind =] theorem vertexLinkDart_fst (ho : Φ.IsConsistentOrientation) (v : V)
    (m : Fin (Φ.linkLen v)) : (Φ.vertexLinkDart ho v m).fst = v := by
  change (((Φ.vertexRotPerm ho) ^ (m : ℕ)) (Φ.baseDartAt v).1).fst = v
  rw [← zpow_natCast, vertexRotPerm_zpow_fst]; exact (Φ.baseDartAt v).2

private lemma minimalPeriod_vertexRotPerm (ho : Φ.IsConsistentOrientation) (v : V) :
    Function.minimalPeriod (Φ.vertexRotPerm ho) (Φ.baseDartAt v).1 = Φ.linkLen v := by
  classical
  let π := Φ.vertexRotPerm ho; let d₀ := (Φ.baseDartAt v).1
  have _ : Finite G.Dart := Φ.finite_dart; have _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have hper : d₀ ∈ Function.periodicPts π :=
    ⟨orderOf π, orderOf_pos π, by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
  set p := Function.minimalPeriod π d₀
  have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hp_fix : (π ^ p) d₀ = d₀ := by rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  let φ : Fin p → {d : G.Dart // d.fst = v} := fun m ↦
    ⟨(π ^ (m : ℕ)) d₀, by rw [← zpow_natCast, vertexRotPerm_zpow_fst]; exact (Φ.baseDartAt v).2⟩
  have hφ_inj : Function.Injective φ := fun a b hab ↦ Fin.ext <|
    Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 (by
      simpa [φ, Equiv.Perm.coe_pow] using congrArg Subtype.val hab)
  have hφ_surj : Function.Surjective φ := fun ⟨d, hd⟩ ↦ by
    obtain ⟨k, hk⟩ := Φ.vertexRotPerm_sameCycle ho ((Φ.baseDartAt v).2.trans hd.symm)
    let r : ℕ := (k % (p : ℤ)).toNat
    have hnn := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hp_pos.ne')
    have hr_lt : r < p := by have := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hp_pos); omega
    have hk_eq : k = (r : ℤ) + (p : ℤ) * (k / (p : ℤ)) := by
      have := Int.mul_ediv_add_emod k (p : ℤ); omega
    have hpm : ∀ q : ℤ, (π ^ ((p : ℤ) * q)) d₀ = d₀ := fun q ↦ by
      induction q using Int.induction_on with
      | zero => simp
      | succ m ih => rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hp_fix, ih]
      | pred m ih =>
        rw [mul_sub, mul_one, zpow_sub, Equiv.Perm.mul_apply]
        have hinv : (π ^ (p : ℤ))⁻¹ d₀ = d₀ := by
          apply (π ^ (p : ℤ)).injective
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, zpow_natCast, hp_fix]
        rw [hinv, ih]
    refine ⟨⟨r, hr_lt⟩, Subtype.ext ?_⟩
    change (π ^ r) d₀ = d
    rw [← hk, hk_eq, zpow_add, Equiv.Perm.mul_apply, hpm, zpow_natCast]
  rw [linkLen_def, ← Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩), Nat.card_fin]

/-- `vertexLinkDart ho v` enumerates all primal darts starting at `v` bijectively. -/
theorem vertexLinkDart_bijective (ho : Φ.IsConsistentOrientation) (v : V) :
    Function.Bijective (fun m : Fin (Φ.linkLen v) ↦
      (⟨Φ.vertexLinkDart ho v m, Φ.vertexLinkDart_fst ho v m⟩ : {d : G.Dart // d.fst = v})) := by
  classical
  have _ : Finite G.Dart := Φ.finite_dart
  have _ : Fintype {d : G.Dart // d.fst = v} := Fintype.ofFinite _
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, linkLen_def]⟩
  have hval : ((Φ.vertexRotPerm ho) ^ (a : ℕ)) (Φ.baseDartAt v).1 =
      ((Φ.vertexRotPerm ho) ^ (b : ℕ)) (Φ.baseDartAt v).1 := congrArg Subtype.val hab
  rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at hval
  exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
    (by rw [Φ.minimalPeriod_vertexRotPerm ho v]; exact a.2)
    (by rw [Φ.minimalPeriod_vertexRotPerm ho v]; exact b.2) hval)

/-- Advancing one step along `vertexLinkDart ho v` applies `vertexRotPerm ho`. -/
@[grind =] theorem vertexLinkDart_finRotate (ho : Φ.IsConsistentOrientation) (v : V)
    (m : Fin (Φ.linkLen v)) :
    Φ.vertexLinkDart ho v (finRotate (Φ.linkLen v) m) =
      Φ.vertexRotPerm ho (Φ.vertexLinkDart ho v m) := by
  change ((Φ.vertexRotPerm ho) ^ (finRotate (Φ.linkLen v) m : ℕ)) (Φ.baseDartAt v).1 =
    (Φ.vertexRotPerm ho) (((Φ.vertexRotPerm ho) ^ (m : ℕ)) (Φ.baseDartAt v).1)
  rw [show (finRotate (Φ.linkLen v) m : ℕ) = (m.1 + 1) % Φ.linkLen v by
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]]
  by_cases hlt : m.1 + 1 < Φ.linkLen v
  · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
  · have heq : m.1 + 1 = Φ.linkLen v := by omega
    rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
      heq, Equiv.Perm.coe_pow, ← Φ.minimalPeriod_vertexRotPerm ho v]
    exact (Function.iterate_minimalPeriod (f := Φ.vertexRotPerm ho) (x := (Φ.baseDartAt v).1)).symm

/-- The cyclic sequence of dual faces incident to primal vertex `v`. -/
noncomputable def vertexLinkFaces (ho : Φ.IsConsistentOrientation) (v : V) :
    Fin (Φ.linkLen v) → Φ.Face := fun m ↦ Φ.faceOfDart ho (Φ.vertexLinkDart ho v m)

theorem vertexLinkFaces_def (ho : Φ.IsConsistentOrientation) (v : V) (m : Fin (Φ.linkLen v)) :
    Φ.vertexLinkFaces ho v m = Φ.faceOfDart ho (Φ.vertexLinkDart ho v m) := by rfl

/-- Advancing one step along `vertexLinkFaces ho v` crosses to the face of the reversed dart. -/
@[grind =] theorem vertexLinkFaces_finRotate (ho : Φ.IsConsistentOrientation) (v : V)
    (m : Fin (Φ.linkLen v)) : Φ.vertexLinkFaces ho v (finRotate (Φ.linkLen v) m) =
      Φ.faceOfDart ho (Φ.vertexLinkDart ho v m).symm := by
  rw [vertexLinkFaces_def, vertexLinkDart_finRotate, faceOfDart_vertexRotPerm]

/-- Consecutive faces in `vertexLinkFaces ho v` are adjacent in `Φ.dualGraph`. -/
theorem vertexLinkFaces_adj_finRotate (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (v : V) (m : Fin (Φ.linkLen v)) :
    Φ.dualGraph.Adj (Φ.vertexLinkFaces ho v m)
      (Φ.vertexLinkFaces ho v (finRotate (Φ.linkLen v) m)) := by
  rw [Φ.vertexLinkFaces_finRotate ho v m, Φ.dualGraph_adj_iff_exists_dart ho]
  exact ⟨Φ.faceOfDart_ne_faceOfDart_symm hstr ho _, Φ.vertexLinkDart ho v m, rfl, rfl⟩

/-- In a strong consistently oriented simple-dual embedding, every vertex has link length `≥ 3`. -/
theorem three_le_linkLen (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (v : V) : 3 ≤ Φ.linkLen v := by
  have hpos := Φ.linkLen_pos v; by_contra hlt
  rcases (by omega : Φ.linkLen v = 1 ∨ Φ.linkLen v = 2) with h1 | h2
  · have hrot : finRotate (Φ.linkLen v) 0 = 0 := Fin.ext (by
      rw [finRotate_apply, Fin.val_add, Fin.val_zero, zero_add, Fin.val_one', h1])
    have hface := Φ.vertexLinkFaces_finRotate ho v 0
    rw [hrot, vertexLinkFaces_def] at hface
    exact Φ.faceOfDart_ne_faceOfDart_symm hstr ho (Φ.vertexLinkDart ho v 0) hface
  · let i₀ : Fin (Φ.linkLen v) := ⟨0, by omega⟩; let i₁ : Fin (Φ.linkLen v) := ⟨1, by omega⟩
    have hrot0 : finRotate (Φ.linkLen v) i₀ = i₁ := Fin.ext (by
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]; simp [i₀, i₁, h2])
    have hrot1 : finRotate (Φ.linkLen v) i₁ = i₀ := Fin.ext (by
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]; simp [i₀, i₁, h2])
    have hf0 := Φ.vertexLinkFaces_finRotate ho v i₀; have hf1 := Φ.vertexLinkFaces_finRotate ho v i₁
    rw [hrot0, vertexLinkFaces_def] at hf0; rw [hrot1, vertexLinkFaces_def] at hf1
    have hd : Φ.vertexLinkDart ho v i₀ = (Φ.vertexLinkDart ho v i₁).symm :=
      Φ.dart_eq_of_faceOfDart_eq hstr ho hsd hf1 (by rw [Dart.symm_symm, hf0])
    have ha := (Φ.vertexLinkDart ho v i₀).adj
    rw [Φ.vertexLinkDart_fst ho v i₀,
      show (Φ.vertexLinkDart ho v i₀).snd = v by rw [hd]; exact Φ.vertexLinkDart_fst ho v i₁] at ha
    exact G.loopless.irrefl v ha

private noncomputable def vertexLinkDualDartList (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (v : V) : List Φ.dualGraph.Dart :=
  List.ofFn fun m : Fin (Φ.linkLen v) ↦
    (Φ.dualDartEquiv hstr ho hsd).symm (Φ.vertexLinkDart ho v m)

/-- The closed dual walk around a primal vertex `v`, traversing every dual edge incident to `v`
once in cyclic link order. -/
noncomputable def vertexLinkDualWalk (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (v : V) :
    Φ.dualGraph.Walk (Φ.vertexLinkFaces ho v 0) (Φ.vertexLinkFaces ho v 0) :=
  (Walk.ofDarts (Φ.vertexLinkDualDartList hstr ho hsd v)
    (by rw [vertexLinkDualDartList, ne_eq, List.ofFn_eq_nil_iff]; exact (Φ.linkLen_pos v).ne')
    (by
      rw [vertexLinkDualDartList, List.isChain_iff_getElem]
      intro i hi; simp only [List.length_ofFn, List.getElem_ofFn] at hi ⊢
      change Φ.faceOfDart ho (Φ.vertexLinkDart ho v ⟨i, by omega⟩).symm =
        Φ.faceOfDart ho (Φ.vertexLinkDart ho v ⟨i + 1, hi⟩)
      have hrot : finRotate (Φ.linkLen v) ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := Fin.ext <| by
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hi]
      rw [← hrot, ← vertexLinkFaces_def, vertexLinkFaces_finRotate])).copy
    (by rw [List.head_eq_getElem_zero]; simp [vertexLinkDualDartList, vertexLinkFaces_def])
    (by
      have hpos := Φ.linkLen_pos v; rw [List.getLast_eq_getElem]
      have hlast : (Φ.vertexLinkDualDartList hstr ho hsd v)[
          (Φ.vertexLinkDualDartList hstr ho hsd v).length - 1]'(by
            simp [vertexLinkDualDartList]; omega) =
          (Φ.dualDartEquiv hstr ho hsd).symm
            (Φ.vertexLinkDart ho v ⟨Φ.linkLen v - 1, by omega⟩) := by simp [vertexLinkDualDartList]
      rw [hlast, dualDartEquiv_symm_snd]
      let lastM : Fin (Φ.linkLen v) := ⟨Φ.linkLen v - 1, by omega⟩
      have hrot : finRotate (Φ.linkLen v) lastM = 0 := Fin.ext <| by
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        change (Φ.linkLen v - 1 + 1) % Φ.linkLen v = 0
        rw [show Φ.linkLen v - 1 + 1 = Φ.linkLen v by omega, Nat.mod_self]
      have hf := Φ.vertexLinkFaces_finRotate ho v lastM; rw [hrot] at hf; exact hf.symm)

@[simp] theorem darts_vertexLinkDualWalk (hstr : Φ.IsStrong) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (v : V) :
    (Φ.vertexLinkDualWalk hstr ho hsd v).darts =
      List.ofFn fun m : Fin (Φ.linkLen v) ↦
        (Φ.dualDartEquiv hstr ho hsd).symm (Φ.vertexLinkDart ho v m) := by
  unfold vertexLinkDualWalk; rw [Walk.darts_copy, Walk.darts_ofDarts, vertexLinkDualDartList]

@[simp, grind =] theorem length_vertexLinkDualWalk (hstr : Φ.IsStrong)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (v : V) :
    (Φ.vertexLinkDualWalk hstr ho hsd v).length = Φ.linkLen v := by
  rw [← Walk.length_darts, darts_vertexLinkDualWalk, List.length_ofFn]

end VertexLinkCycles

end SurfaceEmbedding

section ConcreteWitnesses

/-- The tetrahedral embedding of $K_4$ has Euler characteristic `2`. -/
@[simp, grind =] theorem eulerChar_completeGraphFin4SurfaceEmbedding :
    completeGraphFin4SurfaceEmbedding.eulerChar = 2 := by
  have h := completeGraphFin4SurfaceEmbedding.eulerChar_eq_two_sub_two_mul_genus
    isOrientable_completeGraphFin4SurfaceEmbedding
  rw [genus_completeGraphFin4SurfaceEmbedding] at h; omega

/-- The tetrahedral embedding of $K_4$ is a triangulation (`sides f = 3` for every face `f`). -/
theorem isTriangulation_completeGraphFin4SurfaceEmbedding :
    completeGraphFin4SurfaceEmbedding.IsTriangulation := by
  classical
  refine ⟨isStrong_completeGraphFin4SurfaceEmbedding, fun f ↦ ?_⟩
  have _ : Fintype completeGraphFin4SurfaceEmbedding.Face := Fintype.ofFinite _
  have hχ := eulerChar_completeGraphFin4SurfaceEmbedding
  rw [SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def] at hχ
  have hV : Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V = 4 := Nat.card_fin 4
  have hE : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide
  have hEg : Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.GeomEdge = 6 :=
    (SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet _).trans hE
  have hF : Fintype.card completeGraphFin4SurfaceEmbedding.Face = 4 := by
    rw [← Nat.card_eq_fintype_card]
    change (Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V : ℤ) -
      Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.GeomEdge +
      Nat.card completeGraphFin4SurfaceEmbedding.Face = 2 at hχ; omega
  have hsum := completeGraphFin4SurfaceEmbedding.sum_sides_eq_two_mul_edgeCard
  rw [finsum_eq_sum_of_fintype, hE] at hsum
  have hle : ∀ x ∈ (Finset.univ : Finset completeGraphFin4SurfaceEmbedding.Face),
      3 ≤ completeGraphFin4SurfaceEmbedding.sides x := fun x _ ↦
    ((completeGraphFin4SurfaceEmbedding.isStrong_iff.mp
      isStrong_completeGraphFin4SurfaceEmbedding) x).1
  have heq : ∑ _x : completeGraphFin4SurfaceEmbedding.Face, 3 =
      ∑ x : completeGraphFin4SurfaceEmbedding.Face, completeGraphFin4SurfaceEmbedding.sides x := by
    rw [Finset.sum_const, Finset.card_univ, hF, hsum]; rfl
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp heq f (Finset.mem_univ f)).symm

/-- The tetrahedral embedding of $K_4$ has a simple dual graph. -/
theorem isSimpleDual_completeGraphFin4SurfaceEmbedding :
    completeGraphFin4SurfaceEmbedding.IsSimpleDual :=
  completeGraphFin4SurfaceEmbedding.isSimpleDual_of_four_le_card
    isTriangulation_completeGraphFin4SurfaceEmbedding (by rw [Nat.card_fin])

/-- Negative witness: `k33TorusEmbedding` of $K_{3,3}$ is not a triangulation. -/
theorem not_isTriangulation_k33TorusEmbedding :
    ¬ k33TorusEmbedding.IsTriangulation ∧ ¬ k33TorusEmbedding.IsOrientedPlanarTriangulation := by
  have hnot : ¬ k33TorusEmbedding.IsTriangulation := fun h ↦ by
    have hE :=
      k33TorusEmbedding.toSurfaceModel_isClosed.natCard_geomEdge_eq_of_forall_sides_eq_three h.2
    have hEg : Nat.card k33TorusEmbedding.toSurfaceModel.graph.GeomEdge = 9 := by
      change Nat.card k33Graph.toSerreGraph.GeomEdge = 9
      rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet, ← SimpleGraph.coe_edgeFinset,
        Set.ncard_coe_finset]; decide
    have hV : Nat.card k33TorusEmbedding.toSurfaceModel.graph.V = 6 := Nat.card_fin 6
    have hχ : k33TorusEmbedding.toSurfaceModel.eulerChar = 0 := by
      rw [← k33TorusEmbedding.eulerChar_def]; exact eulerChar_k33TorusEmbedding
    omega
  exact ⟨hnot, fun h ↦ hnot h.1⟩

end ConcreteWitnesses

end SimpleGraph
