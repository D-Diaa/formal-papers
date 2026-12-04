/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CactusGraph.Attach

/-!
# Triangular, Square, and Ortho/Para Chain Cactus Graphs

Layer 3 theory of triangular cacti, chain triangular cacti, square cacti, chain square cacti,
ortho-square and para-square blocks, and ortho-chain / para-chain square cacti built on canonical
Mathlib `SimpleGraph` carriers and Layer 3 `CactusGraph.Basic` / `CactusGraph.Attach` APIs.

## Main declarations

- **Triangular and chain triangular cacti**: `SimpleGraph.IsTriangularCactus`,
  `SimpleGraph.isTriangularCactus_iff`, `SimpleGraph.IsTriangularCactus.isCactus`,
  `SimpleGraph.Iso.isTriangularCactus_iff`, `SimpleGraph.IsTriangularCactus.attachTriangle`,
  `SimpleGraph.IsChainTriangularCactus`, `SimpleGraph.isChainTriangularCactus_iff`,
  `SimpleGraph.IsChainTriangularCactus.isTriangularCactus`,
  `SimpleGraph.Iso.isChainTriangularCactus_iff`.
- **Square, chain square, ortho-square, and para-square cacti**: `SimpleGraph.IsSquareCactus`,
  `SimpleGraph.isSquareCactus_iff`, `SimpleGraph.IsSquareCactus.isCactus`,
  `SimpleGraph.Iso.isSquareCactus_iff`, `SimpleGraph.IsSquareCactus.attachSquare`,
  `SimpleGraph.IsChainSquareCactus`, `SimpleGraph.isChainSquareCactus_iff`,
  `SimpleGraph.IsChainSquareCactus.isSquareCactus`, `SimpleGraph.Iso.isChainSquareCactus_iff`,
  `SimpleGraph.IsOrthoSquareBlock`, `SimpleGraph.isOrthoSquareBlock_iff`,
  `SimpleGraph.Iso.isOrthoSquareBlock_image_iff`, `SimpleGraph.IsParaSquareBlock`,
  `SimpleGraph.isParaSquareBlock_iff`, `SimpleGraph.Iso.isParaSquareBlock_image_iff`,
  `SimpleGraph.IsOrthoChainSquareCactus`, `SimpleGraph.isOrthoChainSquareCactus_iff`,
  `SimpleGraph.IsOrthoChainSquareCactus.isChainSquareCactus`,
  `SimpleGraph.Iso.isOrthoChainSquareCactus_iff`, `SimpleGraph.IsParaChainSquareCactus`,
  `SimpleGraph.isParaChainSquareCactus_iff`,
  `SimpleGraph.IsParaChainSquareCactus.isChainSquareCactus`,
  `SimpleGraph.Iso.isParaChainSquareCactus_iff`.
- **Ortho/para mutual exclusivity and characterization**:
  `SimpleGraph.IsOrthoSquareBlock.not_isParaSquareBlock_of_exists_ne_isCutVertex`,
  `SimpleGraph.isOrthoSquareBlock_iff_adj_of_ncard_le_two`,
  `SimpleGraph.isParaSquareBlock_iff_not_adj_of_ncard_le_two`,
  `SimpleGraph.isOrthoSquareBlock_iff_not_isParaSquareBlock`.
- **Concrete positive and negative witnesses**: `SimpleGraph.isTriangularCactus_cycleGraph_three`,
  `SimpleGraph.isChainTriangularCactus_cycleGraph_three`,
  `SimpleGraph.not_isSquareCactus_cycleGraph_three`,
  `SimpleGraph.not_isChainSquareCactus_cycleGraph_three`,
  `SimpleGraph.isChainTriangularCactus_twoTriangleCactus`,
  `SimpleGraph.isSquareCactus_cycleGraph_four`, `SimpleGraph.isChainSquareCactus_cycleGraph_four`,
  `SimpleGraph.isOrthoChainSquareCactus_cycleGraph_four`,
  `SimpleGraph.isParaChainSquareCactus_cycleGraph_four`,
  `SimpleGraph.not_isTriangularCactus_cycleGraph_four`,
  `SimpleGraph.not_isChainTriangularCactus_cycleGraph_four`,
  `SimpleGraph.orthoThreeSquareCactus`, `SimpleGraph.orthoThreeSquareCactus_def`,
  `SimpleGraph.paraThreeSquareCactus`, `SimpleGraph.paraThreeSquareCactus_def`,
  `SimpleGraph.isOrthoChainSquareCactus_orthoThreeSquareCactus`,
  `SimpleGraph.not_isParaChainSquareCactus_orthoThreeSquareCactus`,
  `SimpleGraph.isParaChainSquareCactus_paraThreeSquareCactus`,
  `SimpleGraph.not_isOrthoChainSquareCactus_paraThreeSquareCactus`.
-/

@[expose] public section

namespace SimpleGraph

open Set

section ChainHelpers

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma image_symm_image (e : G ≃g H) (C : Set W) : e '' (e.symm '' C) = C := by
  ext w
  simp [RelIso.apply_symm_apply]

private lemma chainCondition_of_iso (e : G ≃g H)
    (h1 : ∀ B, G.IsBlock B → (B ∩ {v | G.IsCutVertex v}).ncard ≤ 2)
    (h2 : ∀ v, G.IsCutVertex v → {B : Set V | G.IsBlock B ∧ v ∈ B}.ncard = 2) :
    (∀ C, H.IsBlock C → (C ∩ {w | H.IsCutVertex w}).ncard ≤ 2) ∧
      (∀ w, H.IsCutVertex w → {C : Set W | H.IsBlock C ∧ w ∈ C}.ncard = 2) := by
  refine ⟨fun C hC ↦ ?_, fun w hw ↦ ?_⟩
  · have hB : G.IsBlock (e.symm '' C) := (e.symm.isBlock_image_iff (B := C)).mpr hC
    rw [← image_symm_image e C, e.ncard_inter_isCutVertex_image_eq]
    exact h1 _ hB
  · have hv : G.IsCutVertex (e.symm w) := (e.symm.isCutVertex_iff (v := w)).mpr hw
    have hw_eq : e (e.symm w) = w := e.apply_symm_apply w
    rw [← hw_eq, e.ncard_isBlock_and_mem_eq]
    exact h2 _ hv

private lemma finite_of_nonempty_iso_cycleGraph {B : Set V} {i : ℕ}
    (hIso : Nonempty (G.induce B ≃g cycleGraph i)) : B.Finite := by
  obtain ⟨e⟩ := hIso
  have : Finite B := Finite.of_equiv (Fin i) e.symm.toEquiv
  exact Set.toFinite B

private lemma eq_or_eq_of_ncard_le_two {α : Type*} {S : Set α} {u v w : α}
    (hfin : S.Finite) (hcard : S.ncard ≤ 2)
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hw : w ∈ S) :
    w = u ∨ w = v := by
  by_contra h
  push Not at h
  have hsub : ({w, u, v} : Set α) ⊆ S := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hle : ({w, u, v} : Set α).ncard ≤ S.ncard := Set.ncard_le_ncard hsub hfin
  have h3 : ({w, u, v} : Set α).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h.1, h.2]), Set.ncard_pair huv]
  omega

end ChainHelpers

section TriangularCacti

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph is a **triangular cactus** if it is a `3`-uniform cactus (connected and every
block induces a triangle `cycleGraph 3`). -/
def IsTriangularCactus (G : SimpleGraph V) : Prop :=
  G.IsUniformCactus 3

/-- Characterization of triangular cacti as `3`-uniform cacti. -/
theorem isTriangularCactus_iff : G.IsTriangularCactus ↔ G.IsUniformCactus 3 :=
  Iff.rfl

/-- Every triangular cactus is a cactus graph. -/
theorem IsTriangularCactus.isCactus (h : G.IsTriangularCactus) : G.IsCactus :=
  IsUniformCactus.isCactus h

/-- The triangular-cactus property is invariant under graph isomorphism. -/
theorem Iso.isTriangularCactus_iff (e : G ≃g H) :
    H.IsTriangularCactus ↔ G.IsTriangularCactus :=
  e.isUniformCactus_iff 3

/-- Attaching a triangle block (`pathGraph 2` joined to `v₀` on all vertices) preserves triangular
cacti. -/
theorem IsTriangularCactus.attachTriangle {v₀ : V} (h : G.IsTriangularCactus) :
    (SimpleGraph.attachGraph G v₀ Set.univ (pathGraph 2)).IsTriangularCactus :=
  IsUniformCactus.attachTriangle h

/-- A simple graph is a **chain triangular cactus** if it is a triangular cactus in which every
block contains at most two cut vertices and every cut vertex lies in exactly two blocks. -/
def IsChainTriangularCactus (G : SimpleGraph V) : Prop :=
  G.IsTriangularCactus ∧
    (∀ B, G.IsBlock B → (B ∩ {v | G.IsCutVertex v}).ncard ≤ 2) ∧
    (∀ v, G.IsCutVertex v → {B : Set V | G.IsBlock B ∧ v ∈ B}.ncard = 2)

/-- Characterization of chain triangular cacti via triangle blocks and block-cut incidence
bounds. -/
theorem isChainTriangularCactus_iff :
    G.IsChainTriangularCactus ↔
      G.IsTriangularCactus ∧
        (∀ B, G.IsBlock B → (B ∩ {v | G.IsCutVertex v}).ncard ≤ 2) ∧
        (∀ v, G.IsCutVertex v → {B : Set V | G.IsBlock B ∧ v ∈ B}.ncard = 2) :=
  Iff.rfl

/-- Every chain triangular cactus is a triangular cactus. -/
theorem IsChainTriangularCactus.isTriangularCactus (h : G.IsChainTriangularCactus) :
    G.IsTriangularCactus :=
  h.1

private lemma isChainTriangularCactus_of_iso (e : G ≃g H) (hG : G.IsChainTriangularCactus) :
    H.IsChainTriangularCactus :=
  ⟨e.isTriangularCactus_iff.mpr hG.1, chainCondition_of_iso e hG.2.1 hG.2.2⟩

/-- The chain-triangular-cactus property is invariant under graph isomorphism. -/
theorem Iso.isChainTriangularCactus_iff (e : G ≃g H) :
    H.IsChainTriangularCactus ↔ G.IsChainTriangularCactus :=
  ⟨isChainTriangularCactus_of_iso e.symm, isChainTriangularCactus_of_iso e⟩

end TriangularCacti

section SquareCacti

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {B : Set V}

/-- A simple graph is a **square cactus** if it is a `4`-uniform cactus (connected and every
block induces a `4`-cycle `cycleGraph 4`). -/
def IsSquareCactus (G : SimpleGraph V) : Prop :=
  G.IsUniformCactus 4

/-- Characterization of square cacti as `4`-uniform cacti. -/
theorem isSquareCactus_iff : G.IsSquareCactus ↔ G.IsUniformCactus 4 :=
  Iff.rfl

/-- Every square cactus is a cactus graph. -/
theorem IsSquareCactus.isCactus (h : G.IsSquareCactus) : G.IsCactus :=
  IsUniformCactus.isCactus h

/-- The square-cactus property is invariant under graph isomorphism. -/
theorem Iso.isSquareCactus_iff (e : G ≃g H) : H.IsSquareCactus ↔ G.IsSquareCactus :=
  e.isUniformCactus_iff 4

/-- Attaching a square block (`pathGraph 3` joined to `v₀` at `{0, 2}`) preserves square cacti. -/
theorem IsSquareCactus.attachSquare {v₀ : V} (h : G.IsSquareCactus) :
    (SimpleGraph.attachGraph G v₀ ({0, 2} : Set (Fin 3)) (pathGraph 3)).IsSquareCactus :=
  IsUniformCactus.attachSquare h

/-- A simple graph is a **chain square cactus** if it is a square cactus in which every block
contains at most two cut vertices and every cut vertex lies in exactly two blocks. -/
def IsChainSquareCactus (G : SimpleGraph V) : Prop :=
  G.IsSquareCactus ∧
    (∀ B, G.IsBlock B → (B ∩ {v | G.IsCutVertex v}).ncard ≤ 2) ∧
    (∀ v, G.IsCutVertex v → {B : Set V | G.IsBlock B ∧ v ∈ B}.ncard = 2)

/-- Characterization of chain square cacti via `4`-cycle blocks and block-cut incidence bounds. -/
theorem isChainSquareCactus_iff :
    G.IsChainSquareCactus ↔
      G.IsSquareCactus ∧
        (∀ B, G.IsBlock B → (B ∩ {v | G.IsCutVertex v}).ncard ≤ 2) ∧
        (∀ v, G.IsCutVertex v → {B : Set V | G.IsBlock B ∧ v ∈ B}.ncard = 2) :=
  Iff.rfl

/-- Every chain square cactus is a square cactus. -/
theorem IsChainSquareCactus.isSquareCactus (h : G.IsChainSquareCactus) : G.IsSquareCactus :=
  h.1

private lemma isChainSquareCactus_of_iso (e : G ≃g H) (hG : G.IsChainSquareCactus) :
    H.IsChainSquareCactus :=
  ⟨e.isSquareCactus_iff.mpr hG.1, chainCondition_of_iso e hG.2.1 hG.2.2⟩

/-- The chain-square-cactus property is invariant under graph isomorphism. -/
theorem Iso.isChainSquareCactus_iff (e : G ≃g H) :
    H.IsChainSquareCactus ↔ G.IsChainSquareCactus :=
  ⟨isChainSquareCactus_of_iso e.symm, isChainSquareCactus_of_iso e⟩

/-- A block of a simple graph is an **ortho-square block** if it induces a `4`-cycle and any two
distinct cut vertices of `G` contained in the block are adjacent. -/
def IsOrthoSquareBlock (G : SimpleGraph V) (B : Set V) : Prop :=
  G.IsBlock B ∧ Nonempty (G.induce B ≃g cycleGraph 4) ∧
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.IsCutVertex u → G.IsCutVertex v → G.Adj u v

/-- Characterization of ortho-square blocks. -/
theorem isOrthoSquareBlock_iff :
    G.IsOrthoSquareBlock B ↔
      G.IsBlock B ∧ Nonempty (G.induce B ≃g cycleGraph 4) ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.IsCutVertex u → G.IsCutVertex v → G.Adj u v :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect ortho-square blocks via vertex-set image. -/
@[simp]
theorem Iso.isOrthoSquareBlock_image_iff (e : G ≃g H) (B : Set V) :
    H.IsOrthoSquareBlock (e '' B) ↔ G.IsOrthoSquareBlock B := by
  rw [isOrthoSquareBlock_iff, isOrthoSquareBlock_iff, e.isBlock_image_iff]
  let φ : G.induce B ≃g H.induce (e '' B) := e.induce e.injective.injOn.bijOn_image
  refine and_congr_right fun _ ↦
    and_congr ⟨fun ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨φ.symm.trans ψ⟩⟩ ⟨fun h u hu v hv huv huc hvc ↦ ?_,
      fun h u' hu' v' hv' huv' hu'c hv'c ↦ ?_⟩
  · exact e.map_adj_iff.mp (h (e u) (mem_image_of_mem _ hu) (e v) (mem_image_of_mem _ hv)
      (e.injective.ne huv) ((e.isCutVertex_iff (v := u)).mpr huc) ((e.isCutVertex_iff (v :=
        v)).mpr hvc))
  · obtain ⟨u, hu, rfl⟩ := hu'
    obtain ⟨v, hv, rfl⟩ := hv'
    exact e.map_adj_iff.mpr (h u hu v hv (fun heq ↦ huv' (congrArg e heq))
      ((e.isCutVertex_iff (v := u)).mp hu'c) ((e.isCutVertex_iff (v := v)).mp hv'c))

/-- A block of a simple graph is a **para-square block** if it induces a `4`-cycle and any two
distinct cut vertices of `G` contained in the block are non-adjacent. -/
def IsParaSquareBlock (G : SimpleGraph V) (B : Set V) : Prop :=
  G.IsBlock B ∧ Nonempty (G.induce B ≃g cycleGraph 4) ∧
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.IsCutVertex u → G.IsCutVertex v → ¬G.Adj u v

/-- Characterization of para-square blocks. -/
theorem isParaSquareBlock_iff :
    G.IsParaSquareBlock B ↔
      G.IsBlock B ∧ Nonempty (G.induce B ≃g cycleGraph 4) ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.IsCutVertex u → G.IsCutVertex v → ¬G.Adj u v :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect para-square blocks via vertex-set image. -/
@[simp]
theorem Iso.isParaSquareBlock_image_iff (e : G ≃g H) (B : Set V) :
    H.IsParaSquareBlock (e '' B) ↔ G.IsParaSquareBlock B := by
  rw [isParaSquareBlock_iff, isParaSquareBlock_iff, e.isBlock_image_iff]
  let φ : G.induce B ≃g H.induce (e '' B) := e.induce e.injective.injOn.bijOn_image
  refine and_congr_right fun _ ↦
    and_congr ⟨fun ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨φ.symm.trans ψ⟩⟩ ⟨fun h u hu v hv huv huc hvc ↦ ?_,
      fun h u' hu' v' hv' huv' hu'c hv'c ↦ ?_⟩
  · intro hadj
    exact h (e u) (mem_image_of_mem _ hu) (e v) (mem_image_of_mem _ hv)
      (e.injective.ne huv) ((e.isCutVertex_iff (v := u)).mpr huc) ((e.isCutVertex_iff (v :=
        v)).mpr hvc)
      (e.map_adj_iff.mpr hadj)
  · obtain ⟨u, hu, rfl⟩ := hu'
    obtain ⟨v, hv, rfl⟩ := hv'
    intro hadj
    exact h u hu v hv (fun heq ↦ huv' (congrArg e heq))
      ((e.isCutVertex_iff (v := u)).mp hu'c) ((e.isCutVertex_iff (v := v)).mp hv'c)
      (e.map_adj_iff.mp hadj)

/-- A simple graph is an **ortho-chain square cactus** if it is a chain square cactus every block
of which is an ortho-square block. -/
def IsOrthoChainSquareCactus (G : SimpleGraph V) : Prop :=
  G.IsChainSquareCactus ∧ ∀ B, G.IsBlock B → G.IsOrthoSquareBlock B

/-- Characterization of ortho-chain square cacti. -/
theorem isOrthoChainSquareCactus_iff :
    G.IsOrthoChainSquareCactus ↔
      G.IsChainSquareCactus ∧ ∀ B, G.IsBlock B → G.IsOrthoSquareBlock B :=
  Iff.rfl

/-- Every ortho-chain square cactus is a chain square cactus. -/
theorem IsOrthoChainSquareCactus.isChainSquareCactus (h : G.IsOrthoChainSquareCactus) :
    G.IsChainSquareCactus :=
  h.1

private lemma isOrthoChainSquareCactus_of_iso (e : G ≃g H) (hG : G.IsOrthoChainSquareCactus) :
    H.IsOrthoChainSquareCactus := by
  refine ⟨e.isChainSquareCactus_iff.mpr hG.1, fun C hC ↦ ?_⟩
  have hB : G.IsBlock (e.symm '' C) := (e.symm.isBlock_image_iff (B := C)).mpr hC
  exact image_symm_image e C ▸ (e.isOrthoSquareBlock_image_iff _).mpr (hG.2 _ hB)

/-- The ortho-chain-square-cactus property is invariant under graph isomorphism. -/
theorem Iso.isOrthoChainSquareCactus_iff (e : G ≃g H) :
    H.IsOrthoChainSquareCactus ↔ G.IsOrthoChainSquareCactus :=
  ⟨isOrthoChainSquareCactus_of_iso e.symm, isOrthoChainSquareCactus_of_iso e⟩

/-- A simple graph is a **para-chain square cactus** if it is a chain square cactus every block
of which is a para-square block. -/
def IsParaChainSquareCactus (G : SimpleGraph V) : Prop :=
  G.IsChainSquareCactus ∧ ∀ B, G.IsBlock B → G.IsParaSquareBlock B

/-- Characterization of para-chain square cacti. -/
theorem isParaChainSquareCactus_iff :
    G.IsParaChainSquareCactus ↔
      G.IsChainSquareCactus ∧ ∀ B, G.IsBlock B → G.IsParaSquareBlock B :=
  Iff.rfl

/-- Every para-chain square cactus is a chain square cactus. -/
theorem IsParaChainSquareCactus.isChainSquareCactus (h : G.IsParaChainSquareCactus) :
    G.IsChainSquareCactus :=
  h.1

private lemma isParaChainSquareCactus_of_iso (e : G ≃g H) (hG : G.IsParaChainSquareCactus) :
    H.IsParaChainSquareCactus := by
  refine ⟨e.isChainSquareCactus_iff.mpr hG.1, fun C hC ↦ ?_⟩
  have hB : G.IsBlock (e.symm '' C) := (e.symm.isBlock_image_iff (B := C)).mpr hC
  exact image_symm_image e C ▸ (e.isParaSquareBlock_image_iff _).mpr (hG.2 _ hB)

/-- The para-chain-square-cactus property is invariant under graph isomorphism. -/
theorem Iso.isParaChainSquareCactus_iff (e : G ≃g H) :
    H.IsParaChainSquareCactus ↔ G.IsParaChainSquareCactus :=
  ⟨isParaChainSquareCactus_of_iso e.symm, isParaChainSquareCactus_of_iso e⟩

end SquareCacti

section OrthoParaCharacterization

variable {V : Type*} {G : SimpleGraph V} {B : Set V}

/-- An ortho-square block containing two distinct cut vertices of `G` cannot be a para-square
block. -/
theorem IsOrthoSquareBlock.not_isParaSquareBlock_of_exists_ne_isCutVertex
    (hO : G.IsOrthoSquareBlock B)
    (hcut : ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ G.IsCutVertex u ∧ G.IsCutVertex v) :
    ¬G.IsParaSquareBlock B := by
  obtain ⟨u, huB, v, hvB, huv, hucut, hvcut⟩ := hcut
  intro hP
  exact hP.2.2 u huB v hvB huv hucut hvcut (hO.2.2 u huB v hvB huv hucut hvcut)

/-- A `4`-cycle block containing at most two cut vertices, including two distinct cut vertices `u`
and `v`, is an ortho-square block iff `u` and `v` are adjacent. -/
theorem isOrthoSquareBlock_iff_adj_of_ncard_le_two
    (hB : G.IsBlock B) (hIso : Nonempty (G.induce B ≃g cycleGraph 4))
    (hcard : (B ∩ {x | G.IsCutVertex x}).ncard ≤ 2)
    {u v : V} (huB : u ∈ B) (hvB : v ∈ B) (huv : u ≠ v)
    (hucut : G.IsCutVertex u) (hvcut : G.IsCutVertex v) :
    G.IsOrthoSquareBlock B ↔ G.Adj u v := by
  refine ⟨fun hO ↦ hO.2.2 u huB v hvB huv hucut hvcut, fun hadj ↦ ⟨hB, hIso, ?_⟩⟩
  have hfin : (B ∩ {x | G.IsCutVertex x}).Finite :=
    (finite_of_nonempty_iso_cycleGraph hIso).inter_of_left _
  intro x hxB y hyB hxy hxcut hycut
  have hx := eq_or_eq_of_ncard_le_two hfin hcard ⟨huB, hucut⟩ ⟨hvB, hvcut⟩ huv ⟨hxB, hxcut⟩
  have hy := eq_or_eq_of_ncard_le_two hfin hcard ⟨huB, hucut⟩ ⟨hvB, hvcut⟩ huv ⟨hyB, hycut⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact hadj
  · exact hadj.symm
  · exact (hxy rfl).elim

/-- A `4`-cycle block containing at most two cut vertices, including two distinct cut vertices `u`
and `v`, is a para-square block iff `u` and `v` are non-adjacent. -/
theorem isParaSquareBlock_iff_not_adj_of_ncard_le_two
    (hB : G.IsBlock B) (hIso : Nonempty (G.induce B ≃g cycleGraph 4))
    (hcard : (B ∩ {x | G.IsCutVertex x}).ncard ≤ 2)
    {u v : V} (huB : u ∈ B) (hvB : v ∈ B) (huv : u ≠ v)
    (hucut : G.IsCutVertex u) (hvcut : G.IsCutVertex v) :
    G.IsParaSquareBlock B ↔ ¬G.Adj u v := by
  refine ⟨fun hP ↦ hP.2.2 u huB v hvB huv hucut hvcut, fun hnadj ↦ ⟨hB, hIso, ?_⟩⟩
  have hfin : (B ∩ {x | G.IsCutVertex x}).Finite :=
    (finite_of_nonempty_iso_cycleGraph hIso).inter_of_left _
  intro x hxB y hyB hxy hxcut hycut
  have hx := eq_or_eq_of_ncard_le_two hfin hcard ⟨huB, hucut⟩ ⟨hvB, hvcut⟩ huv ⟨hxB, hxcut⟩
  have hy := eq_or_eq_of_ncard_le_two hfin hcard ⟨huB, hucut⟩ ⟨hvB, hvcut⟩ huv ⟨hyB, hycut⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact hnadj
  · exact fun h ↦ hnadj h.symm
  · exact (hxy rfl).elim

/-- A `4`-cycle block containing at most two cut vertices, including two distinct cut vertices,
is an ortho-square block iff it is not a para-square block. -/
theorem isOrthoSquareBlock_iff_not_isParaSquareBlock
    (hB : G.IsBlock B) (hIso : Nonempty (G.induce B ≃g cycleGraph 4))
    (hcard : (B ∩ {x | G.IsCutVertex x}).ncard ≤ 2)
    {u v : V} (huB : u ∈ B) (hvB : v ∈ B) (huv : u ≠ v)
    (hucut : G.IsCutVertex u) (hvcut : G.IsCutVertex v) :
    G.IsOrthoSquareBlock B ↔ ¬G.IsParaSquareBlock B := by
  rw [isOrthoSquareBlock_iff_adj_of_ncard_le_two hB hIso hcard huB hvB huv hucut hvcut,
    isParaSquareBlock_iff_not_adj_of_ncard_le_two hB hIso hcard huB hvB huv hucut hvcut,
    not_not]

end OrthoParaCharacterization

section ConcreteWitnesses

/-! #### `cycleGraph 3` and `twoTriangleCactus` witnesses -/

/-- `cycleGraph 3` is a triangular cactus. -/
theorem isTriangularCactus_cycleGraph_three : (cycleGraph 3).IsTriangularCactus :=
  isUniformCactus_cycleGraph_three

/-- `cycleGraph 3` is a chain triangular cactus. -/
theorem isChainTriangularCactus_cycleGraph_three : (cycleGraph 3).IsChainTriangularCactus := by
  refine ⟨isTriangularCactus_cycleGraph_three, fun B _ ↦ ?_,
    fun v hv ↦ (not_isCutVertex_cycleGraph_three v hv).elim⟩
  have hemp : B ∩ {v | (cycleGraph 3).IsCutVertex v} = ∅ := by
    ext v
    simp [not_isCutVertex_cycleGraph_three]
  simp [hemp]

/-- `cycleGraph 3` is not a square cactus. -/
theorem not_isSquareCactus_cycleGraph_three : ¬(cycleGraph 3).IsSquareCactus :=
  not_isUniformCactus_cycleGraph_three_four

/-- `cycleGraph 3` is not a chain square cactus. -/
theorem not_isChainSquareCactus_cycleGraph_three : ¬(cycleGraph 3).IsChainSquareCactus :=
  fun h ↦ not_isSquareCactus_cycleGraph_three h.isSquareCactus

private lemma isBlock_twoTriangleCactus_iff {B : Set (Fin 3 ⊕ Fin 2)} :
    twoTriangleCactus.IsBlock B ↔
      B = attachRightSet (0 : Fin 3) (Fin 2) ∨ B = Sum.inl '' Set.univ := by
  rw [twoTriangleCactus_def,
    isBlock_attachGraph_iff connected_cycleGraph_three
      (connected_induce_attachTriangle (cycleGraph 3) 0)
      (not_isCutVertex_induce_attachTriangle (cycleGraph 3) 0)]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨B', hB', rfl⟩
    rw [isBlock_cycleGraph_three_iff.mp hB']
  · rintro rfl
    exact ⟨Set.univ, isBlock_cycleGraph_three_iff.mpr rfl, rfl⟩

/-- `twoTriangleCactus` is a nontrivial chain triangular cactus with a cut vertex shared by two
triangle blocks. -/
theorem isChainTriangularCactus_twoTriangleCactus : twoTriangleCactus.IsChainTriangularCactus := by
  refine ⟨isUniformCactus_twoTriangleCactus, fun B _ ↦ ?_, fun v hv ↦ ?_⟩
  · have hsub : B ∩ {x | twoTriangleCactus.IsCutVertex x} ⊆ {Sum.inl 0} := by
      rintro x ⟨-, hx⟩
      simpa [isCutVertex_twoTriangleCactus_iff] using hx
    have hle : (B ∩ {x | twoTriangleCactus.IsCutVertex x}).ncard ≤
        ({Sum.inl (0 : Fin 3)} : Set (Fin 3 ⊕ Fin 2)).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_singleton _)
    rw [Set.ncard_singleton] at hle
    omega
  · obtain rfl := (isCutVertex_twoTriangleCactus_iff v).mp hv
    have hset : {B : Set (Fin 3 ⊕ Fin 2) | twoTriangleCactus.IsBlock B ∧ Sum.inl 0 ∈ B} =
        {attachRightSet (0 : Fin 3) (Fin 2), Sum.inl '' Set.univ} := by
      ext B
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, isBlock_twoTriangleCactus_iff]
      constructor
      · rintro ⟨hB, -⟩
        exact hB
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, (mem_attachRightSet_inl (0 : Fin 3) 0).mpr rfl⟩
        · exact ⟨Or.inr rfl, ⟨0, mem_univ 0, rfl⟩⟩
    have hne : attachRightSet (0 : Fin 3) (Fin 2) ≠ Sum.inl '' (Set.univ : Set (Fin 3)) := by
      intro h
      have h0 : (Sum.inr 0 : Fin 3 ⊕ Fin 2) ∈ Sum.inl '' (Set.univ : Set (Fin 3)) :=
        h ▸ mem_attachRightSet_inr (0 : Fin 3) (0 : Fin 2)
      simp at h0
    rw [hset, Set.ncard_pair hne]

/-! #### `cycleGraph 4` witnesses -/

/-- `cycleGraph 4` is a square cactus. -/
theorem isSquareCactus_cycleGraph_four : (cycleGraph 4).IsSquareCactus :=
  isUniformCactus_cycleGraph_four

/-- `cycleGraph 4` is a chain square cactus. -/
theorem isChainSquareCactus_cycleGraph_four : (cycleGraph 4).IsChainSquareCactus := by
  refine ⟨isSquareCactus_cycleGraph_four, fun B _ ↦ ?_,
    fun v hv ↦ (not_isCutVertex_cycleGraph_four v hv).elim⟩
  have hemp : B ∩ {v | (cycleGraph 4).IsCutVertex v} = ∅ := by
    ext v
    simp [not_isCutVertex_cycleGraph_four]
  simp [hemp]

/-- `cycleGraph 4` is an ortho-chain square cactus. -/
theorem isOrthoChainSquareCactus_cycleGraph_four : (cycleGraph 4).IsOrthoChainSquareCactus :=
  ⟨isChainSquareCactus_cycleGraph_four, fun B hB ↦
    ⟨hB, ((isUniformCactus_iff 4).mp (isSquareCactus_iff.mp isSquareCactus_cycleGraph_four)).2.2
        B hB,
      fun u _ _ _ _ hu ↦ (not_isCutVertex_cycleGraph_four u hu).elim⟩⟩

/-- `cycleGraph 4` is a para-chain square cactus. -/
theorem isParaChainSquareCactus_cycleGraph_four : (cycleGraph 4).IsParaChainSquareCactus :=
  ⟨isChainSquareCactus_cycleGraph_four, fun B hB ↦
    ⟨hB, ((isUniformCactus_iff 4).mp (isSquareCactus_iff.mp isSquareCactus_cycleGraph_four)).2.2
        B hB,
      fun u _ _ _ _ hu ↦ (not_isCutVertex_cycleGraph_four u hu).elim⟩⟩

/-- `cycleGraph 4` is not a triangular cactus. -/
theorem not_isTriangularCactus_cycleGraph_four : ¬(cycleGraph 4).IsTriangularCactus :=
  not_isUniformCactus_cycleGraph_four_three

/-- `cycleGraph 4` is not a chain triangular cactus. -/
theorem not_isChainTriangularCactus_cycleGraph_four : ¬(cycleGraph 4).IsChainTriangularCactus :=
  fun h ↦ not_isTriangularCactus_cycleGraph_four h.isTriangularCactus

/-! #### Concrete 3-block ortho- and para-chain square cactus witnesses -/

private abbrev attachTwoSquareCactus (k : Fin 4) : SimpleGraph ((Fin 4 ⊕ Fin 3) ⊕ Fin 3) :=
  attachGraph twoSquareCactus (Sum.inl k) ({0, 2} : Set (Fin 3)) (pathGraph 3)

private abbrev leftSquareBlock : Set ((Fin 4 ⊕ Fin 3) ⊕ Fin 3) :=
  Sum.inl '' attachRightSet (0 : Fin 4) (Fin 3)

private abbrev midSquareBlock : Set ((Fin 4 ⊕ Fin 3) ⊕ Fin 3) :=
  Sum.inl '' (Sum.inl '' (Set.univ : Set (Fin 4)))

private abbrev rightSquareBlock (k : Fin 4) : Set ((Fin 4 ⊕ Fin 3) ⊕ Fin 3) :=
  attachRightSet (Sum.inl k : Fin 4 ⊕ Fin 3) (Fin 3)

private lemma connected_twoSquareCactus : twoSquareCactus.Connected :=
  ((isUniformCactus_iff 4).mp isUniformCactus_twoSquareCactus).2.1

private lemma isBlock_twoSquareCactus_iff {B : Set (Fin 4 ⊕ Fin 3)} :
    twoSquareCactus.IsBlock B ↔
      B = attachRightSet (0 : Fin 4) (Fin 3) ∨ B = Sum.inl '' Set.univ := by
  rw [twoSquareCactus_def,
    isBlock_attachGraph_iff connected_cycleGraph_four
      (connected_induce_attachSquare (cycleGraph 4) 0)
      (not_isCutVertex_induce_attachSquare (cycleGraph 4) 0)]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨B', hB', rfl⟩
    rw [isBlock_cycleGraph_four_iff.mp hB']
  · rintro rfl
    exact ⟨Set.univ, isBlock_cycleGraph_four_iff.mpr rfl, rfl⟩

private lemma isBlock_attachTwoSquareCactus_iff (k : Fin 4)
    {B : Set ((Fin 4 ⊕ Fin 3) ⊕ Fin 3)} :
    (attachTwoSquareCactus k).IsBlock B ↔
      B = rightSquareBlock k ∨ B = leftSquareBlock ∨ B = midSquareBlock := by
  rw [isBlock_attachGraph_iff connected_twoSquareCactus
    (connected_induce_attachSquare twoSquareCactus (Sum.inl k))
    (not_isCutVertex_induce_attachSquare twoSquareCactus (Sum.inl k))]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨B', hB', rfl⟩
    rcases isBlock_twoSquareCactus_iff.mp hB' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨attachRightSet (0 : Fin 4) (Fin 3),
        isBlock_twoSquareCactus_iff.mpr (Or.inl rfl), rfl⟩
    · exact ⟨Sum.inl '' Set.univ, isBlock_twoSquareCactus_iff.mpr (Or.inr rfl), rfl⟩

private lemma isCutVertex_attachTwoSquareCactus_iff (k : Fin 4)
    (a : (Fin 4 ⊕ Fin 3) ⊕ Fin 3) :
    (attachTwoSquareCactus k).IsCutVertex a ↔
      a = Sum.inl (Sum.inl 0) ∨ a = Sum.inl (Sum.inl k) := by
  rw [isCutVertex_attachGraph_iff_of_not_isCutVertex connected_twoSquareCactus
    ⟨0, by simp⟩ (not_isCutVertex_induce_attachSquare twoSquareCactus (Sum.inl k))]
  constructor
  · rintro ⟨x, rfl, hx | rfl⟩
    · exact Or.inl (congrArg Sum.inl ((isCutVertex_twoSquareCactus_iff x).mp hx))
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Sum.inl 0, rfl, Or.inl ((isCutVertex_twoSquareCactus_iff _).mpr rfl)⟩
    · exact ⟨Sum.inl k, rfl, Or.inr rfl⟩

private lemma leftSquareBlock_ne_midSquareBlock : leftSquareBlock ≠ midSquareBlock := by
  intro h
  have hmem : Sum.inl (Sum.inr (0 : Fin 3)) ∈ midSquareBlock :=
    h ▸ mem_image_of_mem _ (mem_attachRightSet_inr (0 : Fin 4) (0 : Fin 3))
  simp at hmem

private lemma rightSquareBlock_ne_midSquareBlock (k : Fin 4) :
    rightSquareBlock k ≠ midSquareBlock := by
  intro h
  have hmem : (Sum.inr (0 : Fin 3) : (Fin 4 ⊕ Fin 3) ⊕ Fin 3) ∈ midSquareBlock :=
    h ▸ mem_attachRightSet_inr (Sum.inl k : Fin 4 ⊕ Fin 3) (0 : Fin 3)
  simp at hmem

private lemma isChainSquareCactus_attachTwoSquareCactus_of_ne_zero {k : Fin 4} (hk : k ≠ 0) :
    (attachTwoSquareCactus k).IsChainSquareCactus := by
  refine ⟨IsSquareCactus.attachSquare (isSquareCactus_iff.mpr isUniformCactus_twoSquareCactus),
    fun B _ ↦ ?_, fun v hv ↦ ?_⟩
  · have hsub : B ∩ {x | (attachTwoSquareCactus k).IsCutVertex x} ⊆
        {Sum.inl (Sum.inl 0), Sum.inl (Sum.inl k)} := by
      rintro x ⟨-, hx⟩
      simpa [isCutVertex_attachTwoSquareCactus_iff] using hx
    have hle := Set.ncard_le_ncard hsub
      ((Set.finite_singleton _).union (Set.finite_singleton _))
    have hpair : ({Sum.inl (Sum.inl (0 : Fin 4)), Sum.inl (Sum.inl k)} :
        Set ((Fin 4 ⊕ Fin 3) ⊕ Fin 3)).ncard = 2 :=
      Set.ncard_pair (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)).symm)
    omega
  · rcases (isCutVertex_attachTwoSquareCactus_iff k v).mp hv with rfl | rfl
    · have hset : {B : Set ((Fin 4 ⊕ Fin 3) ⊕ Fin 3) |
          (attachTwoSquareCactus k).IsBlock B ∧ Sum.inl (Sum.inl 0) ∈ B} =
          {leftSquareBlock, midSquareBlock} := by
        ext B
        simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
          isBlock_attachTwoSquareCactus_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hmem⟩
          · rw [mem_attachRightSet_inl] at hmem
            exact (hk (Sum.inl.inj hmem).symm).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl),
              mem_image_of_mem _ ((mem_attachRightSet_inl (0 : Fin 4) 0).mpr rfl)⟩
          · exact ⟨Or.inr (Or.inr rfl), mem_image_of_mem _ (mem_image_of_mem _ (mem_univ 0))⟩
      rw [hset, Set.ncard_pair leftSquareBlock_ne_midSquareBlock]
    · have hset : {B : Set ((Fin 4 ⊕ Fin 3) ⊕ Fin 3) |
          (attachTwoSquareCactus k).IsBlock B ∧ Sum.inl (Sum.inl k) ∈ B} =
          {rightSquareBlock k, midSquareBlock} := by
        ext B
        simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
          isBlock_attachTwoSquareCactus_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hmem⟩
          · exact Or.inl rfl
          · obtain ⟨y, hy, hyk⟩ := hmem
            obtain rfl := Sum.inl.inj hyk
            exact (hk ((mem_attachRightSet_inl (0 : Fin 4) k).mp hy)).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, (mem_attachRightSet_inl (Sum.inl k : Fin 4 ⊕ Fin 3) _).mpr rfl⟩
          · exact ⟨Or.inr (Or.inr rfl), mem_image_of_mem _ (mem_image_of_mem _ (mem_univ k))⟩
      rw [hset, Set.ncard_pair (rightSquareBlock_ne_midSquareBlock k)]

private lemma false_of_two_cutVertices_right {k : Fin 4} (hk : k ≠ 0)
    {u v : (Fin 4 ⊕ Fin 3) ⊕ Fin 3} (hu : u ∈ rightSquareBlock k) (hv : v ∈ rightSquareBlock k)
    (huv : u ≠ v) (huc : (attachTwoSquareCactus k).IsCutVertex u)
    (hvc : (attachTwoSquareCactus k).IsCutVertex v) : False := by
  rcases (isCutVertex_attachTwoSquareCactus_iff k u).mp huc with rfl | rfl
  · exact hk (Sum.inl.inj ((mem_attachRightSet_inl _ _).mp hu)).symm
  · rcases (isCutVertex_attachTwoSquareCactus_iff k v).mp hvc with rfl | rfl
    · exact hk (Sum.inl.inj ((mem_attachRightSet_inl _ _).mp hv)).symm
    · exact huv rfl

private lemma false_of_two_cutVertices_left {k : Fin 4} (hk : k ≠ 0)
    {u v : (Fin 4 ⊕ Fin 3) ⊕ Fin 3} (hu : u ∈ leftSquareBlock) (hv : v ∈ leftSquareBlock)
    (huv : u ≠ v) (huc : (attachTwoSquareCactus k).IsCutVertex u)
    (hvc : (attachTwoSquareCactus k).IsCutVertex v) : False := by
  rcases (isCutVertex_attachTwoSquareCactus_iff k u).mp huc with rfl | rfl
  · rcases (isCutVertex_attachTwoSquareCactus_iff k v).mp hvc with rfl | rfl
    · exact huv rfl
    · obtain ⟨y, hy, hyk⟩ := hv
      obtain rfl := Sum.inl.inj hyk
      exact hk ((mem_attachRightSet_inl (0 : Fin 4) k).mp hy)
  · obtain ⟨y, hy, hyk⟩ := hu
    obtain rfl := Sum.inl.inj hyk
    exact hk ((mem_attachRightSet_inl (0 : Fin 4) k).mp hy)

private lemma attachTwoSquareCactus_adj_inl_inl_iff (k a b : Fin 4) :
    (attachTwoSquareCactus k).Adj (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) ↔
      (cycleGraph 4).Adj a b := by
  rw [attachGraph_adj_inl_inl, twoSquareCactus_def, attachGraph_adj_inl_inl]

/-- Concrete 3-block ortho-chain square cactus obtained by attaching a third square to
`twoSquareCactus` at `Sum.inl 1` (adjacent to the cut vertex `Sum.inl 0` in the middle `C_4`). -/
def orthoThreeSquareCactus : SimpleGraph ((Fin 4 ⊕ Fin 3) ⊕ Fin 3) :=
  attachGraph twoSquareCactus (Sum.inl 1) ({0, 2} : Set (Fin 3)) (pathGraph 3)

/-- Characterization of `orthoThreeSquareCactus`. -/
theorem orthoThreeSquareCactus_def :
    orthoThreeSquareCactus =
      attachGraph twoSquareCactus (Sum.inl 1) ({0, 2} : Set (Fin 3)) (pathGraph 3) :=
  rfl

/-- Concrete 3-block para-chain square cactus obtained by attaching a third square to
`twoSquareCactus` at `Sum.inl 2` (opposite the cut vertex `Sum.inl 0` in the middle `C_4`). -/
def paraThreeSquareCactus : SimpleGraph ((Fin 4 ⊕ Fin 3) ⊕ Fin 3) :=
  attachGraph twoSquareCactus (Sum.inl 2) ({0, 2} : Set (Fin 3)) (pathGraph 3)

/-- Characterization of `paraThreeSquareCactus`. -/
theorem paraThreeSquareCactus_def :
    paraThreeSquareCactus =
      attachGraph twoSquareCactus (Sum.inl 2) ({0, 2} : Set (Fin 3)) (pathGraph 3) :=
  rfl

/-- `orthoThreeSquareCactus` is an ortho-chain square cactus whose middle block contains two
distinct adjacent cut vertices. -/
theorem isOrthoChainSquareCactus_orthoThreeSquareCactus :
    orthoThreeSquareCactus.IsOrthoChainSquareCactus := by
  rw [orthoThreeSquareCactus_def]
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have hchain := isChainSquareCactus_attachTwoSquareCactus_of_ne_zero h1
  have hblocks := ((isUniformCactus_iff 4).mp (isSquareCactus_iff.mp hchain.isSquareCactus)).2.2
  refine ⟨hchain, fun B hB ↦ ?_⟩
  rcases (isBlock_attachTwoSquareCactus_iff 1).mp hB with rfl | rfl | rfl
  · exact ⟨hB, hblocks _ hB,
      fun _ hu _ hv huv huc hvc ↦ (false_of_two_cutVertices_right h1 hu hv huv huc hvc).elim⟩
  · exact ⟨hB, hblocks _ hB,
      fun _ hu _ hv huv huc hvc ↦ (false_of_two_cutVertices_left h1 hu hv huv huc hvc).elim⟩
  · exact (isOrthoSquareBlock_iff_adj_of_ncard_le_two hB (hblocks _ hB) (hchain.2.1 _ hB)
      (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ 0)))
      (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ 1)))
      (fun h ↦ h1 (Sum.inl.inj (Sum.inl.inj h)).symm)
      ((isCutVertex_attachTwoSquareCactus_iff 1 _).mpr (Or.inl rfl))
      ((isCutVertex_attachTwoSquareCactus_iff 1 _).mpr (Or.inr rfl))).mpr
      ((attachTwoSquareCactus_adj_inl_inl_iff 1 0 1).mpr (by decide))

/-- `orthoThreeSquareCactus` is not a para-chain square cactus (its middle block has two adjacent
cut vertices). -/
theorem not_isParaChainSquareCactus_orthoThreeSquareCactus :
    ¬orthoThreeSquareCactus.IsParaChainSquareCactus := by
  intro hP
  have hO := isOrthoChainSquareCactus_orthoThreeSquareCactus
  rw [orthoThreeSquareCactus_def] at hP hO
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have hMid : (attachTwoSquareCactus 1).IsBlock midSquareBlock :=
    (isBlock_attachTwoSquareCactus_iff 1).mpr (Or.inr (Or.inr rfl))
  exact (hO.2 _ hMid).not_isParaSquareBlock_of_exists_ne_isCutVertex
    ⟨Sum.inl (Sum.inl 0), mem_image_of_mem _ (mem_image_of_mem _ (mem_univ 0)),
     Sum.inl (Sum.inl 1), mem_image_of_mem _ (mem_image_of_mem _ (mem_univ 1)),
     fun h ↦ h1 (Sum.inl.inj (Sum.inl.inj h)).symm,
     (isCutVertex_attachTwoSquareCactus_iff 1 _).mpr (Or.inl rfl),
     (isCutVertex_attachTwoSquareCactus_iff 1 _).mpr (Or.inr rfl)⟩
    (hP.2 _ hMid)

/-- `paraThreeSquareCactus` is a para-chain square cactus whose middle block contains two distinct
non-adjacent cut vertices. -/
theorem isParaChainSquareCactus_paraThreeSquareCactus :
    paraThreeSquareCactus.IsParaChainSquareCactus := by
  rw [paraThreeSquareCactus_def]
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have hchain := isChainSquareCactus_attachTwoSquareCactus_of_ne_zero h2
  have hblocks := ((isUniformCactus_iff 4).mp (isSquareCactus_iff.mp hchain.isSquareCactus)).2.2
  refine ⟨hchain, fun B hB ↦ ?_⟩
  rcases (isBlock_attachTwoSquareCactus_iff 2).mp hB with rfl | rfl | rfl
  · exact ⟨hB, hblocks _ hB,
      fun _ hu _ hv huv huc hvc ↦ (false_of_two_cutVertices_right h2 hu hv huv huc hvc).elim⟩
  · exact ⟨hB, hblocks _ hB,
      fun _ hu _ hv huv huc hvc ↦ (false_of_two_cutVertices_left h2 hu hv huv huc hvc).elim⟩
  · exact (isParaSquareBlock_iff_not_adj_of_ncard_le_two hB (hblocks _ hB) (hchain.2.1 _ hB)
      (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ 0)))
      (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ 2)))
      (fun h ↦ h2 (Sum.inl.inj (Sum.inl.inj h)).symm)
      ((isCutVertex_attachTwoSquareCactus_iff 2 _).mpr (Or.inl rfl))
      ((isCutVertex_attachTwoSquareCactus_iff 2 _).mpr (Or.inr rfl))).mpr
      (fun hadj ↦ (by decide : ¬(cycleGraph 4).Adj 0 2)
        ((attachTwoSquareCactus_adj_inl_inl_iff 2 0 2).mp hadj))

/-- `paraThreeSquareCactus` is not an ortho-chain square cactus (its middle block has two
non-adjacent cut vertices). -/
theorem not_isOrthoChainSquareCactus_paraThreeSquareCactus :
    ¬paraThreeSquareCactus.IsOrthoChainSquareCactus := by
  intro hO
  have hP := isParaChainSquareCactus_paraThreeSquareCactus
  rw [paraThreeSquareCactus_def] at hO hP
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have hMid : (attachTwoSquareCactus 2).IsBlock midSquareBlock :=
    (isBlock_attachTwoSquareCactus_iff 2).mpr (Or.inr (Or.inr rfl))
  exact (hO.2 _ hMid).not_isParaSquareBlock_of_exists_ne_isCutVertex
    ⟨Sum.inl (Sum.inl 0), mem_image_of_mem _ (mem_image_of_mem _ (mem_univ 0)),
     Sum.inl (Sum.inl 2), mem_image_of_mem _ (mem_image_of_mem _ (mem_univ 2)),
     fun h ↦ h2 (Sum.inl.inj (Sum.inl.inj h)).symm,
     (isCutVertex_attachTwoSquareCactus_iff 2 _).mpr (Or.inl rfl),
     (isCutVertex_attachTwoSquareCactus_iff 2 _).mpr (Or.inr rfl)⟩
    (hP.2 _ hMid)

end ConcreteWitnesses

end SimpleGraph
