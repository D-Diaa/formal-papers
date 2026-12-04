/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import PaperLib.Combinatorics.SimpleGraph.Tangle.Compactification

/-!
# Topological Direction Space and End-Space Compactness of Infinite Graphs

This module develops, under standard Lean axioms, the inverse-limit topological direction space of
an arbitrary simple graph `G : SimpleGraph V`, the Diestel--Kühn topological homeomorphism between
the ray-equivalence end space `G.GraphEnd` and the direction space `G.DirectionSpace`, and
Diestel's characterization of when `G.GraphEnd` is compact in terms of non-rayless components
outside finite vertex sets.

## Main declarations

* `SimpleGraph.InfComponentCompl`, `SimpleGraph.infComponentComplHom`,
  `SimpleGraph.DirectionSpace`, `SimpleGraph.DirectionSpace.component`,
  `SimpleGraph.directionCylinder`, `SimpleGraph.isOpen_directionCylinder`,
  `SimpleGraph.isClopen_directionCylinder`, `SimpleGraph.isTopologicalBasis_directionCylinders`,
  and `SimpleGraph.directionSpaceEquivEnd`: discrete fiber of infinite components of $G - X$,
  bonding maps, inverse-limit topological direction space, clopen direction cylinders, cylinder
  topological basis, and bijection with `G.end`.
* `SimpleGraph.graphEndToDirection`, `SimpleGraph.isEmbedding_graphEndToDirection`,
  `SimpleGraph.surjective_graphEndToDirection`, `SimpleGraph.graphEndHomeomorphDirectionSpace`,
  `SimpleGraph.t2Space_graphEnd`, and `SimpleGraph.isTopologicalBasis_endSpaceBasis`: canonical
  comparison map from combinatorial ends to directions, Diestel--Kühn homeomorphism
  `G.GraphEnd ≃ₜ G.DirectionSpace`, Hausdorffness of `G.GraphEnd`, and topological basis property
  of `G.endSpaceBasis`.
* `SimpleGraph.NonRaylessComponentCompl`,
  `SimpleGraph.mem_nonRaylessComponentCompl_iff_exists_ray`,
  `SimpleGraph.mem_nonRaylessComponentCompl_iff_exists_graphEnd`,
  `SimpleGraph.endCylinder_nonempty_iff`, `SimpleGraph.compactSpace_graphEnd_iff`,
  `SimpleGraph.compactSpace_graphEnd_of_locallyFinite`, and
  `SimpleGraph.isEmpty_graphEnd_of_isRayless`: non-rayless components outside finite vertex sets,
  characterizations via rays and ends, and Diestel's compactness theorem
  `CompactSpace G.GraphEnd ↔ ∀ X : Finset V, (G.NonRaylessComponentCompl X).Finite`.
* `SimpleGraph.compactSpace_graphEnd_hasse_int`, `SimpleGraph.nontrivial_graphEnd_hasse_int`,
  `SimpleGraph.graphEnd_hasse_int_eq_pos_or_neg`, `SimpleGraph.natCard_graphEnd_hasse_int`,
  `SimpleGraph.disjointRaysGraph`, and
  `SimpleGraph.not_compactSpace_graphEnd_disjointRaysGraph`: concrete positive and negative
  compactness witnesses on the two-way infinite path `SimpleGraph.hasse ℤ` and the countable union
  of disjoint rays `SimpleGraph.disjointRaysGraph`.
-/

public section

universe u

namespace SimpleGraph

/-! ### 1. Topological Direction Space -/

section DirectionSpace

variable {V : Type u}

/-- The carrier of infinite connected components of $G - X$ for a finite vertex set $X$, equipped
with the discrete topology for forming the inverse-limit direction space. -/
@[ext] structure InfComponentCompl (G : SimpleGraph V) (X : Finset V) : Type u where
  /-- The underlying connected component of `G` outside `(X : Set V)`. -/
  val : G.ComponentCompl (X : Set V)
  /-- Proof that the vertex support of `val` is infinite. -/
  infinite : (val : Set V).Infinite

/-- Discrete topology on `G.InfComponentCompl X`. -/
instance InfComponentCompl.instTopologicalSpace (G : SimpleGraph V) (X : Finset V) :
    TopologicalSpace (G.InfComponentCompl X) := ⊥

/-- `G.InfComponentCompl X` carries the discrete topology. -/
instance InfComponentCompl.instDiscreteTopology (G : SimpleGraph V) (X : Finset V) :
    DiscreteTopology (G.InfComponentCompl X) := ⟨rfl⟩

/-- Natural bonding map `G.InfComponentCompl Y → G.InfComponentCompl X` induced by inclusion
`X ⊆ Y` of finite vertex sets. -/
def infComponentComplHom (G : SimpleGraph V) {X Y : Finset V} (h : X ⊆ Y)
    (C : G.InfComponentCompl Y) : G.InfComponentCompl X :=
  ⟨C.val.hom (Finset.coe_subset.mpr h), C.val.hom_infinite (Finset.coe_subset.mpr h) C.infinite⟩

lemma infComponentComplHom_def (G : SimpleGraph V) {X Y : Finset V} (h : X ⊆ Y) :
    G.infComponentComplHom h = fun C ↦ ⟨C.val.hom (Finset.coe_subset.mpr h),
      C.val.hom_infinite (Finset.coe_subset.mpr h) C.infinite⟩ := by rfl

@[simp, grind =] theorem infComponentComplHom_val (G : SimpleGraph V) {X Y : Finset V}
    (h : X ⊆ Y) (C : G.InfComponentCompl Y) :
    (G.infComponentComplHom h C).val = C.val.hom (Finset.coe_subset.mpr h) := by rfl

@[simp] theorem infComponentComplHom_refl (G : SimpleGraph V) (X : Finset V)
    (C : G.InfComponentCompl X) : G.infComponentComplHom (Finset.Subset.refl X) C = C :=
  InfComponentCompl.ext C.val.hom_refl

@[simp] theorem infComponentComplHom_trans (G : SimpleGraph V) {X Y Z : Finset V}
    (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) (C : G.InfComponentCompl Z) :
    G.infComponentComplHom h₁ (G.infComponentComplHom h₂ C) =
      G.infComponentComplHom (h₁.trans h₂) C :=
  InfComponentCompl.ext
    (C.val.hom_trans (Finset.coe_subset.mpr h₂) (Finset.coe_subset.mpr h₁)).symm

/-- Every bonding map `G.infComponentComplHom h` is continuous on the discrete fibers. -/
@[continuity, fun_prop] theorem continuous_infComponentComplHom (G : SimpleGraph V)
    {X Y : Finset V} (h : X ⊆ Y) : Continuous (G.infComponentComplHom h) :=
  continuous_of_discreteTopology

/-- The topological direction space of a simple graph `G`, realized as the directed topological
inverse limit $\varprojlim_{X \subseteq_{\mathrm{fin}} V} \mathcal{C}_\infty(G - X)$ of the
discrete spaces `G.InfComponentCompl X` of infinite components outside finite vertex sets. -/
@[expose] def DirectionSpace (G : SimpleGraph V) : Type u :=
  Topology.DirectedInverseLimit G.InfComponentCompl (fun _ _ h ↦ G.infComponentComplHom h)

lemma directionSpace_def (G : SimpleGraph V) : G.DirectionSpace =
    Topology.DirectedInverseLimit G.InfComponentCompl (fun _ _ h ↦ G.infComponentComplHom h) :=
  by rfl

/-- Inverse-limit subspace topology on `G.DirectionSpace`. -/
instance DirectionSpace.instTopologicalSpace (G : SimpleGraph V) :
    TopologicalSpace G.DirectionSpace := Topology.DirectedInverseLimit.instTopologicalSpace

/-- `G.DirectionSpace` is Hausdorff as an inverse limit of discrete spaces. -/
instance DirectionSpace.instT2Space (G : SimpleGraph V) : T2Space G.DirectionSpace :=
  Topology.DirectedInverseLimit.instT2Space

/-- The connected component of $G - X$ selected by a direction `d : G.DirectionSpace` at a finite
vertex set $X$. -/
def DirectionSpace.component {G : SimpleGraph V} (d : G.DirectionSpace) (X : Finset V) :
    G.ComponentCompl (X : Set V) := (d.1 X).val

lemma DirectionSpace.component_def {G : SimpleGraph V} (d : G.DirectionSpace) (X : Finset V) :
    d.component X = (d.1 X).val := by rfl

/-- Every component selected by a direction `d : G.DirectionSpace` has infinite vertex support. -/
theorem DirectionSpace.component_infinite {G : SimpleGraph V} (d : G.DirectionSpace)
    (X : Finset V) : (d.component X : Set V).Infinite := (d.1 X).infinite

/-- Coherence of `DirectionSpace.component` with component bonding maps under `X ⊆ Y`. -/
theorem DirectionSpace.hom_component {G : SimpleGraph V} (d : G.DirectionSpace) {X Y : Finset V}
    (h : X ⊆ Y) : (d.component Y).hom (Finset.coe_subset.mpr h) = d.component X :=
  congrArg InfComponentCompl.val (d.bond h)

/-- Inclusion of vertex supports of components chosen by a direction: if `X ⊆ Y`, then
`d.component Y ⊆ d.component X`. -/
theorem DirectionSpace.component_subset_of_subset {G : SimpleGraph V} (d : G.DirectionSpace)
    {X Y : Finset V} (h : X ⊆ Y) : (d.component Y : Set V) ⊆ (d.component X : Set V) :=
  (ComponentCompl.hom_eq_iff_le _ _ _).mp (d.hom_component h)

/-- Extensionality for elements of `G.DirectionSpace` via their selected components at all finite
vertex sets. -/
@[ext] theorem DirectionSpace.ext {G : SimpleGraph V} {d₁ d₂ : G.DirectionSpace}
    (h : ∀ X : Finset V, d₁.component X = d₂.component X) : d₁ = d₂ :=
  Topology.DirectedInverseLimit.ext fun X ↦ InfComponentCompl.ext (h X)

/-- Basic direction cylinder $\{d \in \mathcal{D}(G) \mid d(X) = C\}$ in `G.DirectionSpace`. -/
def directionCylinder (G : SimpleGraph V) (X : Finset V)
    (C : G.ComponentCompl (X : Set V)) : Set G.DirectionSpace :=
  {d : G.DirectionSpace | d.component X = C}

lemma directionCylinder_def (G : SimpleGraph V) (X : Finset V)
    (C : G.ComponentCompl (X : Set V)) :
    G.directionCylinder X C = {d : G.DirectionSpace | d.component X = C} := by rfl

@[simp, grind =] theorem mem_directionCylinder_iff {G : SimpleGraph V} {X : Finset V}
    {C : G.ComponentCompl (X : Set V)} {d : G.DirectionSpace} :
    d ∈ G.directionCylinder X C ↔ d.component X = C := by rfl

/-- Every direction cylinder `G.directionCylinder X C` is clopen in `G.DirectionSpace`. -/
theorem isClopen_directionCylinder (G : SimpleGraph V) (X : Finset V)
    (C : G.ComponentCompl (X : Set V)) : IsClopen (G.directionCylinder X C) :=
  have hpre : G.directionCylinder X C =
      Topology.DirectedInverseLimit.proj X ⁻¹' {D : G.InfComponentCompl X | D.val = C} := rfl
  hpre ▸ (isClopen_discrete {D : G.InfComponentCompl X | D.val = C}).preimage
    (Topology.DirectedInverseLimit.continuous_proj X)

/-- Every direction cylinder `G.directionCylinder X C` is open in `G.DirectionSpace`. -/
theorem isOpen_directionCylinder (G : SimpleGraph V) (X : Finset V)
    (C : G.ComponentCompl (X : Set V)) : IsOpen (G.directionCylinder X C) :=
  (G.isClopen_directionCylinder X C).isOpen

/-- Every direction cylinder `G.directionCylinder X C` is closed in `G.DirectionSpace`. -/
theorem isClosed_directionCylinder (G : SimpleGraph V) (X : Finset V)
    (C : G.ComponentCompl (X : Set V)) : IsClosed (G.directionCylinder X C) :=
  (G.isClopen_directionCylinder X C).isClosed

/-- The family of direction cylinders `{G.directionCylinder X C | X, C}` forms a topological basis
for `G.DirectionSpace`, since finite intersections of coordinate conditions at `X₁, ..., Xₖ`
collapse to a single cylinder at their union `X₁ ∪ ... ∪ Xₖ`. -/
theorem isTopologicalBasis_directionCylinders (G : SimpleGraph V) :
    TopologicalSpace.IsTopologicalBasis
      {s : Set G.DirectionSpace | ∃ (X : Finset V) (C : G.ComponentCompl (X : Set V)),
        s = G.directionCylinder X C} := by
  classical
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨X, C, hs⟩ ↦ hs ▸ G.isOpen_directionCylinder X C) fun d U hd hU ↦ ?_
  obtain ⟨W, hW, rfl⟩ := Topology.DirectedInverseLimit.isInducing_val.isOpen_iff.mp hU
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hW d.1 hd
  let Y : Finset V := I.sup id
  refine ⟨G.directionCylinder Y (d.component Y), ⟨Y, d.component Y, rfl⟩,
    G.mem_directionCylinder_iff.mpr rfl, fun d' hd' ↦ hsub fun X hX ↦ ?_⟩
  have hXY : X ⊆ Y := Finset.le_sup (f := id) hX
  have heqX : d'.1 X = d.1 X := by
    rw [← d'.bond hXY, InfComponentCompl.ext (G.mem_directionCylinder_iff.mp hd'), d.bond hXY]
  exact heqX ▸ (ht X hX).2

/-- Canonical bijection between the topological direction space `G.DirectionSpace` and Mathlib's
categorical section space `G.end`. -/
def directionSpaceEquivEnd (G : SimpleGraph V) : G.DirectionSpace ≃ G.end where
  toFun d := ⟨fun K ↦ d.component K.unop, fun {_ _} f ↦
    d.hom_component (CategoryTheory.le_of_op_hom f)⟩
  invFun s := ⟨fun X ↦ ⟨«end».component s X, «end».component_infinite s X⟩,
    fun {_ _} h ↦ InfComponentCompl.ext (by simp [«end».hom_component s h])⟩
  left_inv _ := DirectionSpace.ext fun _ ↦ rfl
  right_inv _ := «end».ext fun _ ↦ rfl

lemma directionSpaceEquivEnd_def (G : SimpleGraph V) :
    (G.directionSpaceEquivEnd : G.DirectionSpace → G.end) =
      fun d ↦ ⟨fun K ↦ d.component K.unop, fun {_ _} f ↦
        d.hom_component (CategoryTheory.le_of_op_hom f)⟩ := by rfl

@[simp, grind =] theorem directionSpaceEquivEnd_apply_component (G : SimpleGraph V)
    (d : G.DirectionSpace) (X : Finset V) :
    «end».component (G.directionSpaceEquivEnd d) X = d.component X := by rfl

@[simp, grind =] theorem directionSpaceEquivEnd_symm_apply_component (G : SimpleGraph V)
    (s : G.end) (X : Finset V) :
    (G.directionSpaceEquivEnd.symm s).component X = «end».component s X := by rfl

end DirectionSpace

/-! ### 2. Diestel--Kühn Topological Homeomorphism -/

section DiestelKuhnHomeomorph

variable {V : Type u}

/-- Canonical comparison map from combinatorial ray-equivalence ends `G.GraphEnd` to the
topological direction space `G.DirectionSpace`, sending `ω` at `X` to the infinite component
`ω.endComponent X.finite_toSet`. -/
noncomputable def graphEndToDirection (G : SimpleGraph V) (ω : G.GraphEnd) : G.DirectionSpace :=
  G.directionSpaceEquivEnd.symm ω.toEnd

lemma graphEndToDirection_def (G : SimpleGraph V) :
    G.graphEndToDirection = fun ω ↦ G.directionSpaceEquivEnd.symm ω.toEnd := by rfl

@[simp, grind =] theorem graphEndToDirection_component (G : SimpleGraph V) (ω : G.GraphEnd)
    (X : Finset V) : (G.graphEndToDirection ω).component X = ω.endComponent X.finite_toSet := by
  simp [graphEndToDirection]

@[simp, grind =] theorem directionSpaceEquivEnd_graphEndToDirection (G : SimpleGraph V)
    (ω : G.GraphEnd) : G.directionSpaceEquivEnd (G.graphEndToDirection ω) = ω.toEnd :=
  G.directionSpaceEquivEnd.apply_symm_apply ω.toEnd

/-- Preimage of a direction cylinder `G.directionCylinder X C` under `G.graphEndToDirection` is the
corresponding end cylinder `G.endCylinder X C`. -/
@[simp, grind =] theorem preimage_graphEndToDirection_directionCylinder (G : SimpleGraph V)
    (X : Finset V) (C : G.ComponentCompl (X : Set V)) :
    G.graphEndToDirection ⁻¹' G.directionCylinder X C = G.endCylinder X C := by ext ω; simp

/-- `G.graphEndToDirection` is injective for every simple graph `G`. -/
theorem injective_graphEndToDirection (G : SimpleGraph V) :
    Function.Injective G.graphEndToDirection :=
  G.directionSpaceEquivEnd.symm.injective.comp GraphEnd.toEnd_injective

/-- `G.graphEndToDirection` is surjective for every simple graph `G`, by the Diestel--Kühn
direction theorem. -/
theorem surjective_graphEndToDirection (G : SimpleGraph V) :
    Function.Surjective G.graphEndToDirection :=
  G.directionSpaceEquivEnd.symm.surjective.comp GraphEnd.toEnd_surjective

/-- `G.graphEndToDirection` is bijective for every simple graph `G`. -/
theorem bijective_graphEndToDirection (G : SimpleGraph V) :
    Function.Bijective G.graphEndToDirection :=
  ⟨G.injective_graphEndToDirection, G.surjective_graphEndToDirection⟩

/-- `G.graphEndToDirection` is continuous with respect to the cylinder topology on `G.GraphEnd` and
the inverse-limit topology on `G.DirectionSpace`. -/
@[continuity, fun_prop] theorem continuous_graphEndToDirection (G : SimpleGraph V) :
    Continuous G.graphEndToDirection := by
  rw [G.isTopologicalBasis_directionCylinders.continuous_iff]
  rintro _ ⟨X, C, rfl⟩
  rw [G.preimage_graphEndToDirection_directionCylinder X C]
  exact G.isOpen_endCylinder X C

/-- `G.graphEndToDirection : G.GraphEnd → G.DirectionSpace` is a topological embedding. -/
theorem isEmbedding_graphEndToDirection (G : SimpleGraph V) :
    Topology.IsEmbedding G.graphEndToDirection :=
  ⟨⟨le_antisymm (continuous_iff_le_induced.mp G.continuous_graphEndToDirection)
    (le_generateFrom fun _ ⟨X, C, hs⟩ ↦ hs ▸ ⟨G.directionCylinder X C,
      G.isOpen_directionCylinder X C,
      G.preimage_graphEndToDirection_directionCylinder X C⟩)⟩,
    G.injective_graphEndToDirection⟩

/-- The Diestel--Kühn topological homeomorphism `G.GraphEnd ≃ₜ G.DirectionSpace` between the
combinatorial end space and the inverse-limit direction space of an arbitrary simple graph `G`. -/
noncomputable def graphEndHomeomorphDirectionSpace (G : SimpleGraph V) :
    G.GraphEnd ≃ₜ G.DirectionSpace where
  toEquiv := G.graphEndEquivEnd.trans G.directionSpaceEquivEnd.symm
  continuous_toFun := G.continuous_graphEndToDirection
  continuous_invFun := continuous_def.mpr fun U hU ↦ by
    let e : G.GraphEnd ≃ G.DirectionSpace :=
      G.graphEndEquivEnd.trans G.directionSpaceEquivEnd.symm
    obtain ⟨W, hW, hWU⟩ := G.isEmbedding_graphEndToDirection.isInducing.isOpen_iff.mp hU
    have heq : e.symm ⁻¹' U = W := by
      ext d; change e.symm d ∈ U ↔ d ∈ W
      rw [← hWU, Set.mem_preimage]
      have happly : G.graphEndToDirection (e.symm d) = d := e.apply_symm_apply d
      rw [happly]
    exact heq ▸ hW

lemma graphEndHomeomorphDirectionSpace_def (G : SimpleGraph V) :
    (G.graphEndHomeomorphDirectionSpace : G.GraphEnd → G.DirectionSpace) =
      G.graphEndToDirection := by rfl

@[simp, grind =] theorem graphEndHomeomorphDirectionSpace_apply (G : SimpleGraph V)
    (ω : G.GraphEnd) : G.graphEndHomeomorphDirectionSpace ω = G.graphEndToDirection ω := by rfl

@[simp, grind =] theorem graphEndHomeomorphDirectionSpace_symm_apply (G : SimpleGraph V)
    (d : G.DirectionSpace) : G.graphEndHomeomorphDirectionSpace.symm d =
      G.graphEndEquivEnd.symm (G.directionSpaceEquivEnd d) := by rfl

/-- Component evaluation of `G.graphEndHomeomorphDirectionSpace.symm` at a finite set `X`. -/
theorem graphEndHomeomorphDirectionSpace_symm_endComponent (G : SimpleGraph V)
    (d : G.DirectionSpace) (X : Finset V) :
    (G.graphEndHomeomorphDirectionSpace.symm d).endComponent X.finite_toSet = d.component X := by
  simp

/-- The combinatorial end space `G.GraphEnd` of every simple graph `G` is Hausdorff. -/
theorem t2Space_graphEnd (G : SimpleGraph V) : T2Space G.GraphEnd :=
  G.isEmbedding_endTangle.t2Space

/-- The cylinder collection `G.endSpaceBasis` is a topological basis for `G.GraphEnd`. -/
theorem isTopologicalBasis_endSpaceBasis (G : SimpleGraph V) :
    TopologicalSpace.IsTopologicalBasis G.endSpaceBasis := by
  have hbasis := G.isEmbedding_graphEndToDirection.isInducing.isTopologicalBasis
    G.isTopologicalBasis_directionCylinders
  convert hbasis using 1; ext s
  change (∃ (X : Finset V) (C : G.ComponentCompl (X : Set V)), s = G.endCylinder X C) ↔
    s ∈ (fun t ↦ G.graphEndToDirection ⁻¹' t) '' _
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨X, C, hs⟩ ↦ ⟨G.directionCylinder X C, ⟨X, C, rfl⟩,
      hs ▸ G.preimage_graphEndToDirection_directionCylinder X C⟩,
    fun ⟨_, ⟨X, C, hC⟩, hs⟩ ↦ ⟨X, C,
      hs.symm.trans (hC ▸ G.preimage_graphEndToDirection_directionCylinder X C)⟩⟩

end DiestelKuhnHomeomorph

/-! ### 3. Non-Rayless Components and Diestel's Compactness Characterization -/

section CompactnessCharacterization

variable {V : Type u}

/-- The set of connected components of $G - X$ whose induced subgraph is not rayless, i.e.,
components of $G - X$ that contain at least one ray of $G$. -/
def NonRaylessComponentCompl (G : SimpleGraph V) (X : Finset V) :
    Set (G.ComponentCompl (X : Set V)) :=
  {C : G.ComponentCompl (X : Set V) | ¬ (G.induce (C : Set V)).IsRayless}

lemma nonRaylessComponentCompl_def (G : SimpleGraph V) (X : Finset V) :
    G.NonRaylessComponentCompl X =
      {C : G.ComponentCompl (X : Set V) | ¬ (G.induce (C : Set V)).IsRayless} := by rfl

@[simp, grind =] theorem mem_nonRaylessComponentCompl_iff {G : SimpleGraph V} {X : Finset V}
    {C : G.ComponentCompl (X : Set V)} :
    C ∈ G.NonRaylessComponentCompl X ↔ ¬ (G.induce (C : Set V)).IsRayless := by rfl

/-- A component `C` of `G - X` belongs to `G.NonRaylessComponentCompl X` if and only if `G` admits
a ray all of whose vertices lie in `C`. -/
theorem mem_nonRaylessComponentCompl_iff_exists_ray {G : SimpleGraph V} {X : Finset V}
    {C : G.ComponentCompl (X : Set V)} :
    C ∈ G.NonRaylessComponentCompl X ↔ ∃ r : G.Ray, ∀ n : ℕ, r.1 n ∈ C := by
  rw [mem_nonRaylessComponentCompl_iff, (G.induce (C : Set V)).isRayless_iff]; push Not
  exact ⟨fun ⟨r₀, hr₀⟩ ↦ ⟨⟨fun n ↦ (r₀ n).1,
      fun _ _ h ↦ (isRay_iff.mp hr₀).1 (Subtype.ext h), fun n ↦ (isRay_iff.mp hr₀).2 n⟩,
    fun n ↦ (r₀ n).2⟩,
    fun ⟨r, hmem⟩ ↦ ⟨fun n ↦ ⟨r.1 n, hmem n⟩,
      isRay_iff.mpr ⟨fun _ _ h ↦ r.injective (congrArg Subtype.val h), fun n ↦ r.adj n⟩⟩⟩

/-- A component `C` of `G - X` belongs to `G.NonRaylessComponentCompl X` if and only if some end
`ω : G.GraphEnd` selects `C` at `X`. -/
theorem mem_nonRaylessComponentCompl_iff_exists_graphEnd {G : SimpleGraph V} {X : Finset V}
    {C : G.ComponentCompl (X : Set V)} :
    C ∈ G.NonRaylessComponentCompl X ↔ ∃ ω : G.GraphEnd, ω.endComponent X.finite_toSet = C := by
  rw [mem_nonRaylessComponentCompl_iff_exists_ray]
  refine ⟨fun ⟨r, hmem⟩ ↦ ⟨r.toEnd, ?_⟩, ?_⟩
  · rw [GraphEnd.endComponent_toEnd, Ray.endComponent_eq_iff]; exact ⟨0, fun n _ ↦ hmem n⟩
  · rintro ⟨ω, rfl⟩
    induction ω using GraphEnd.ind with
    | h r =>
      rw [GraphEnd.endComponent_toEnd]
      obtain ⟨N, hN⟩ := r.eventually_mem_endComponent X.finite_toSet
      refine ⟨⟨fun k ↦ r.1 (N + k), fun _ _ hij ↦ Nat.add_left_cancel (r.injective hij),
        fun k ↦ ?_⟩, fun k ↦ hN (N + k) (Nat.le_add_right N k)⟩
      simpa only [Nat.add_assoc] using r.adj (N + k)

/-- An end cylinder `G.endCylinder X C` is nonempty if and only if `C` is a non-rayless component
of `G - X`. -/
theorem endCylinder_nonempty_iff {G : SimpleGraph V} {X : Finset V}
    {C : G.ComponentCompl (X : Set V)} :
    (G.endCylinder X C).Nonempty ↔ C ∈ G.NonRaylessComponentCompl X := by
  rw [mem_nonRaylessComponentCompl_iff_exists_graphEnd]; rfl

/-- Every end `ω : G.GraphEnd` selects a non-rayless component at every finite vertex set `X`. -/
theorem endComponent_mem_nonRaylessComponentCompl {G : SimpleGraph V} (ω : G.GraphEnd)
    (X : Finset V) : ω.endComponent X.finite_toSet ∈ G.NonRaylessComponentCompl X :=
  mem_nonRaylessComponentCompl_iff_exists_graphEnd.mpr ⟨ω, rfl⟩

/-- Every direction `d : G.DirectionSpace` selects a non-rayless component at every finite vertex
set `X`. -/
theorem DirectionSpace.component_mem_nonRaylessComponentCompl {G : SimpleGraph V}
    (d : G.DirectionSpace) (X : Finset V) : d.component X ∈ G.NonRaylessComponentCompl X := by
  obtain ⟨ω, rfl⟩ := G.surjective_graphEndToDirection d
  simpa using endComponent_mem_nonRaylessComponentCompl ω X

/-- Every non-rayless component outside a finite vertex set has infinite vertex support. -/
theorem infinite_of_mem_nonRaylessComponentCompl {G : SimpleGraph V} {X : Finset V}
    {C : G.ComponentCompl (X : Set V)} (hC : C ∈ G.NonRaylessComponentCompl X) :
    (C : Set V).Infinite := by
  obtain ⟨r, hmem⟩ := mem_nonRaylessComponentCompl_iff_exists_ray.mp hC
  exact (Set.infinite_range_of_injective r.injective).mono (by rintro _ ⟨n, rfl⟩; exact hmem n)

/-- Component bonding maps preserve `NonRaylessComponentCompl` under `X ⊆ Y`. -/
theorem hom_mem_nonRaylessComponentCompl {G : SimpleGraph V} {X Y : Finset V} (h : X ⊆ Y)
    {C : G.ComponentCompl (Y : Set V)} (hC : C ∈ G.NonRaylessComponentCompl Y) :
    C.hom (Finset.coe_subset.mpr h) ∈ G.NonRaylessComponentCompl X := by
  obtain ⟨r, hmem⟩ := mem_nonRaylessComponentCompl_iff_exists_ray.mp hC
  exact mem_nonRaylessComponentCompl_iff_exists_ray.mpr
    ⟨r, fun n ↦ C.subset_hom (Finset.coe_subset.mpr h) (hmem n)⟩

private abbrev nonRaylessInfFiber (G : SimpleGraph V) (X : Finset V) : Type u :=
  {C : G.InfComponentCompl X // C.val ∈ G.NonRaylessComponentCompl X}

private def nonRaylessInfBond (G : SimpleGraph V) {X Y : Finset V} (h : X ⊆ Y)
    (C : G.nonRaylessInfFiber Y) : G.nonRaylessInfFiber X :=
  ⟨G.infComponentComplHom h C.1, hom_mem_nonRaylessComponentCompl h C.2⟩

private noncomputable def directionSpaceHomeomorphNonRaylessLimit (G : SimpleGraph V) :
    G.DirectionSpace ≃ₜ Topology.DirectedInverseLimit G.nonRaylessInfFiber
      (fun _ _ h ↦ G.nonRaylessInfBond h) where
  toFun d := ⟨fun X ↦ ⟨d.1 X, d.component_mem_nonRaylessComponentCompl X⟩,
    fun {_ _} h ↦ Subtype.ext (d.bond h)⟩
  invFun y := ⟨fun X ↦ (y.1 X).1, fun {_ _} h ↦ congrArg Subtype.val (y.bond h)⟩
  left_inv _ := DirectionSpace.ext fun _ ↦ rfl
  right_inv _ := Topology.DirectedInverseLimit.ext fun _ ↦ Subtype.ext rfl
  continuous_toFun := continuous_induced_rng.mpr <| continuous_pi fun X ↦
    (Topology.DirectedInverseLimit.continuous_proj X).subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr <| continuous_pi fun X ↦
    continuous_subtype_val.comp (Topology.DirectedInverseLimit.continuous_proj X)

/-- Diestel's end-space compactness characterization: the combinatorial end space `G.GraphEnd` of
an arbitrary simple graph `G` is compact if and only if for every finite vertex set `X`, only
finitely many connected components of `G - X` contain a ray (`G.NonRaylessComponentCompl X` is
finite). -/
theorem compactSpace_graphEnd_iff (G : SimpleGraph V) :
    CompactSpace G.GraphEnd ↔ ∀ X : Finset V, (G.NonRaylessComponentCompl X).Finite := by
  constructor
  · intro _ X
    have hcov : (Set.univ : Set G.GraphEnd) ⊆
        ⋃ C : ↥(G.NonRaylessComponentCompl X), G.endCylinder X C.1 := fun ω _ ↦
      Set.mem_iUnion.mpr ⟨⟨ω.endComponent X.finite_toSet,
        endComponent_mem_nonRaylessComponentCompl ω X⟩, rfl⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun C : ↥(G.NonRaylessComponentCompl X) ↦ G.endCylinder X C.1)
      (fun C ↦ G.isOpen_endCylinder X C.1) hcov
    refine (s.finite_toSet.image Subtype.val).subset fun C hC ↦ ?_
    obtain ⟨ω, hω⟩ := mem_nonRaylessComponentCompl_iff_exists_graphEnd.mp hC
    obtain ⟨D, hDs, hωD⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ ω))
    exact ⟨D, hDs, (G.mem_endCylinder_iff.mp hωD).symm.trans hω⟩
  · intro hfin
    have hcomp_fiber : ∀ X : Finset V, CompactSpace (G.nonRaylessInfFiber X) := fun X ↦ by
      have hset : {C : G.InfComponentCompl X | C.val ∈ G.NonRaylessComponentCompl X}.Finite :=
        (hfin X).preimage fun _ _ _ _ h ↦ InfComponentCompl.ext h
      have := hset.to_subtype; exact Finite.compactSpace
    have hcomp_lim : CompactSpace (Topology.DirectedInverseLimit G.nonRaylessInfFiber
        (fun _ _ h ↦ G.nonRaylessInfBond h)) :=
      Topology.compactSpace_directedInverseLimit fun _ _ _ ↦ continuous_of_discreteTopology
    have hcomp_dir : CompactSpace G.DirectionSpace :=
      G.directionSpaceHomeomorphNonRaylessLimit.symm.compactSpace
    exact G.graphEndHomeomorphDirectionSpace.symm.compactSpace

/-- Every preconnected locally finite simple graph has a compact end space. -/
theorem compactSpace_graphEnd_of_locallyFinite (G : SimpleGraph V)
    (hloc : ∀ v : V, (G.neighborSet v).Finite) (hconn : G.Preconnected) :
    CompactSpace G.GraphEnd := by
  let _ : G.LocallyFinite := fun v ↦ (hloc v).fintype
  have _ : Fact G.Preconnected := ⟨hconn⟩
  refine G.compactSpace_graphEnd_iff.mpr fun X ↦ ?_
  have := G.componentCompl_finite X; exact Set.toFinite (G.NonRaylessComponentCompl X)

/-- Every rayless graph has an empty (and therefore compact) end space, even when it has vertices
of infinite degree. -/
theorem isEmpty_graphEnd_of_isRayless {G : SimpleGraph V} (h : G.IsRayless) :
    IsEmpty G.GraphEnd :=
  ⟨fun ω ↦ by induction ω using GraphEnd.ind with | h r => exact G.isRayless_iff.mp h ⟨r.1, r.2⟩⟩

end CompactnessCharacterization

/-! ### 4. Concrete Positive and Negative Compactness Witnesses -/

section Witnesses

private lemma exists_walk_hasse_int_of_sub_eq :
    ∀ (k : ℕ) (a b : ℤ), b - a = k → ∃ p : (hasse ℤ).Walk a b, ∀ z ∈ p.support, a ≤ z ∧ z ≤ b
  | 0, a, b, h => by obtain rfl : b = a := (by omega); exact ⟨.nil, by simp⟩
  | k + 1, a, b, h => by
    obtain ⟨p, hp⟩ := exists_walk_hasse_int_of_sub_eq k (a + 1) b (by omega)
    refine ⟨.cons (adj_hasse_int_iff.mpr (.inl rfl)) p, fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · obtain ⟨h₁, h₂⟩ := hp z hz; omega

private lemma exists_walk_hasse_int_of_le {a b : ℤ} (h : a ≤ b) :
    ∃ p : (hasse ℤ).Walk a b, ∀ z ∈ p.support, a ≤ z ∧ z ≤ b :=
  exists_walk_hasse_int_of_sub_eq (b - a).toNat a b (by omega)

private lemma connected_hasse_int : (hasse ℤ).Connected :=
  ⟨fun a b ↦ (le_total a b).elim (fun h ↦ ⟨(exists_walk_hasse_int_of_le h).choose⟩)
    (fun h ↦ ⟨(exists_walk_hasse_int_of_le h).choose.reverse⟩)⟩

/-- Positive nontrivial witness: the two-way infinite integer line `SimpleGraph.hasse ℤ` has a
compact end space. -/
theorem compactSpace_graphEnd_hasse_int : CompactSpace (hasse ℤ).GraphEnd := by
  refine compactSpace_graphEnd_of_locallyFinite (hasse ℤ) (fun v ↦ ?_)
    connected_hasse_int.preconnected
  refine ((Set.finite_singleton (v + 1)).insert (v - 1)).subset fun w hw ↦ ?_
  rcases adj_hasse_int_iff.mp hw with h | h <;> simp <;> omega

/-- Positive nontrivial witness: `(SimpleGraph.hasse ℤ).GraphEnd` is nontrivial, since its
rightward and leftward rays determine distinct ends. -/
theorem nontrivial_graphEnd_hasse_int : Nontrivial (hasse ℤ).GraphEnd :=
  ⟨⟨hasseIntPosRay.toEnd, hasseIntNegRay.toEnd, fun h ↦
    not_rayEquiv_hasseIntPosRay_hasseIntNegRay (Ray.toEnd_eq_iff.mp h)⟩⟩

private lemma ray_hasse_int_sign_keep {r : (hasse ℤ).Ray} {N₀ : ℕ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (h0 : ∀ n ≥ N₀, r.1 n ≠ 0) (hs : 0 < ε * r.1 N₀) :
    ∀ k : ℕ, 0 < ε * r.1 (N₀ + k)
  | 0 => by simpa using hs
  | k + 1 => by
    rw [← Nat.add_assoc]
    have ih := ray_hasse_int_sign_keep hε h0 hs k
    have hne := h0 (N₀ + k + 1) (by omega)
    have hadj := adj_hasse_int_iff.mp (r.adj (N₀ + k))
    rcases hε with rfl | rfl <;> rcases hadj with h | h <;> omega

private lemma rayEquiv_hasse_int_of_sign {r₁ r₂ : (hasse ℤ).Ray} {N₀ : ℕ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (h₁ : ∀ n ≥ N₀, 0 < ε * r₁.1 n) (h₂ : ∀ n ≥ N₀, 0 < ε * r₂.1 n) :
    (hasse ℤ).RayEquiv r₁ r₂ := by
  classical
  rw [rayEquiv_iff]; intro K hK
  have hKi : (Int.natAbs '' K).Finite := hK.image Int.natAbs
  let B : ℕ := hKi.toFinset.sup id
  have hB : ∀ z ∈ K, -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ) := fun z hz ↦ by
    have : z.natAbs ≤ B := Finset.le_sup (f := id) (hKi.mem_toFinset.mpr ⟨z, hz, rfl⟩); omega
  obtain ⟨N₁, hN₁⟩ := r₁.eventually_notMem_of_finite (Set.finite_Icc (-(B : ℤ)) B)
  obtain ⟨N₂, hN₂⟩ := r₂.eventually_notMem_of_finite (Set.finite_Icc (-(B : ℤ)) B)
  obtain ⟨N₃, hN₃⟩ := r₁.eventually_mem_endComponent hK
  obtain ⟨N₄, hN₄⟩ := r₂.eventually_mem_endComponent hK
  let m := max (max N₀ (max N₁ N₂)) (max N₃ N₄)
  have hs₁ := h₁ m (by omega); have hs₂ := h₂ m (by omega)
  have hb₁ := hN₁ m (by omega); have hb₂ := hN₂ m (by omega)
  simp only [Set.mem_Icc, not_and_or, not_le] at hb₁ hb₂
  have hwalk : ∃ p : (hasse ℤ).Walk (r₁.1 m) (r₂.1 m), ∀ z ∈ p.support, z ∉ K := by
    rcases le_total (r₁.1 m) (r₂.1 m) with hle | hle
    · obtain ⟨p, hp⟩ := exists_walk_hasse_int_of_le hle
      refine ⟨p, fun z hz hzK ↦ ?_⟩
      obtain ⟨hl, hr⟩ := hp z hz; obtain ⟨hk₁, hk₂⟩ := hB z hzK
      rcases hε with rfl | rfl <;> rcases hb₁ with h | h <;> rcases hb₂ with h' | h' <;> omega
    · obtain ⟨p, hp⟩ := exists_walk_hasse_int_of_le hle
      refine ⟨p.reverse, fun z hz hzK ↦ ?_⟩
      rw [Walk.support_reverse, List.mem_reverse] at hz
      obtain ⟨hl, hr⟩ := hp z hz; obtain ⟨hk₁, hk₂⟩ := hB z hzK
      rcases hε with rfl | rfl <;> rcases hb₁ with h | h <;> rcases hb₂ with h' | h' <;> omega
  obtain ⟨p, hp⟩ := hwalk
  have hsame := ComponentCompl.mem_of_walk_avoiding (hN₃ m (by omega)) p hp
  exact ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨_, hsame, hN₄ m (by omega)⟩)

/-- Every end of `SimpleGraph.hasse ℤ` is equal either to the positive ray end
`hasseIntPosRay.toEnd` or to the negative ray end `hasseIntNegRay.toEnd`. -/
theorem graphEnd_hasse_int_eq_pos_or_neg (ω : (hasse ℤ).GraphEnd) :
    ω = hasseIntPosRay.toEnd ∨ ω = hasseIntNegRay.toEnd := by
  induction ω using GraphEnd.ind with
  | h r =>
    obtain ⟨N₀, hN₀⟩ := r.eventually_notMem_of_finite (Set.finite_singleton (0 : ℤ))
    have h0 : ∀ n ≥ N₀, r.1 n ≠ 0 := fun n hn ↦ by simpa using hN₀ n hn
    rcases lt_trichotomy (r.1 N₀) 0 with hneg | hzero | hpos
    · right; refine Ray.toEnd_eq_iff.mpr (rayEquiv_hasse_int_of_sign (N₀ := max N₀ 1) (.inr rfl)
        (fun n hn ↦ ?_) (fun n hn ↦ ?_))
      · simpa [Nat.add_sub_of_le ((le_max_left N₀ 1).trans hn)] using
          ray_hasse_int_sign_keep (.inr rfl) h0 (by omega) (n - N₀)
      · change 0 < (-1 : ℤ) * -(n : ℤ); have : 1 ≤ n := (le_max_right N₀ 1).trans hn; omega
    · exact absurd hzero (h0 N₀ (le_refl N₀))
    · left; refine Ray.toEnd_eq_iff.mpr (rayEquiv_hasse_int_of_sign (N₀ := max N₀ 1) (.inl rfl)
        (fun n hn ↦ ?_) (fun n hn ↦ ?_))
      · simpa [Nat.add_sub_of_le ((le_max_left N₀ 1).trans hn)] using
          ray_hasse_int_sign_keep (.inl rfl) h0 (by omega) (n - N₀)
      · change 0 < (1 : ℤ) * (n : ℤ); have : 1 ≤ n := (le_max_right N₀ 1).trans hn; omega

/-- The end space `(SimpleGraph.hasse ℤ).GraphEnd` of the two-way infinite path has cardinality
exactly `2`. -/
theorem natCard_graphEnd_hasse_int : Nat.card (hasse ℤ).GraphEnd = 2 := by
  classical
  have hne : hasseIntPosRay.toEnd ≠ hasseIntNegRay.toEnd := fun h ↦
    not_rayEquiv_hasseIntPosRay_hasseIntNegRay (Ray.toEnd_eq_iff.mp h)
  let e : Bool ≃ (hasse ℤ).GraphEnd :=
    Equiv.ofBijective (fun b ↦ if b then hasseIntPosRay.toEnd else hasseIntNegRay.toEnd)
      ⟨fun b₁ b₂ hb ↦ by cases b₁ <;> cases b₂ <;> simp_all,
       fun ω ↦ (graphEnd_hasse_int_eq_pos_or_neg ω).elim
        (fun h ↦ ⟨true, h.symm⟩) (fun h ↦ ⟨false, h.symm⟩)⟩
  simpa using Nat.card_congr e.symm

/-- Countable disjoint union of infinite rays indexed by `ℕ`, with vertex set `ℕ × ℕ` and edges
connecting `(i, m)` to `(i, n)` whenever `natRayGraph.Adj m n`. -/
def disjointRaysGraph : SimpleGraph (ℕ × ℕ) where
  Adj u v := u.1 = v.1 ∧ natRayGraph.Adj u.2 v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ natRayGraph.loopless.irrefl _ h.2⟩

lemma disjointRaysGraph_def : disjointRaysGraph =
    { Adj := fun u v ↦ u.1 = v.1 ∧ natRayGraph.Adj u.2 v.2
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ natRayGraph.loopless.irrefl _ h.2⟩ } := by rfl

@[simp, grind =] theorem disjointRaysGraph_adj (u v : ℕ × ℕ) :
    disjointRaysGraph.Adj u v ↔ u.1 = v.1 ∧ natRayGraph.Adj u.2 v.2 := by rfl

private def disjointRayAt (i : ℕ) : disjointRaysGraph.Ray :=
  ⟨fun n ↦ (i, n), fun _ _ h ↦ (Prod.mk.inj h).2,
    fun n ↦ ⟨rfl, (natRayGraph_adj n (n + 1)).mpr (.inl rfl)⟩⟩

private lemma fst_eq_of_walk_disjointRaysGraph {u v : ℕ × ℕ} :
    disjointRaysGraph.Walk u v → u.1 = v.1
  | .nil => rfl
  | .cons h p => h.1.trans (fst_eq_of_walk_disjointRaysGraph p)

/-- Negative witness: the end space `disjointRaysGraph.GraphEnd` of countably many disjoint rays is
not compact, because removing `∅` leaves infinitely many non-rayless components. -/
theorem not_compactSpace_graphEnd_disjointRaysGraph :
    ¬ CompactSpace disjointRaysGraph.GraphEnd := by
  rw [disjointRaysGraph.compactSpace_graphEnd_iff]; intro hfin
  have hempty := (∅ : Finset (ℕ × ℕ)).finite_toSet
  let f : ℕ → disjointRaysGraph.ComponentCompl ((∅ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
    fun i ↦ (disjointRayAt i).endComponent hempty
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    obtain ⟨N₁, hN₁⟩ := (disjointRayAt i).eventually_mem_endComponent hempty
    obtain ⟨N₂, hN₂⟩ := (disjointRayAt j).eventually_mem_endComponent hempty
    have hi : (i, N₁) ∈ f i := hN₁ N₁ (le_refl N₁)
    have hj : (j, N₂) ∈ f i := hij ▸ (hN₂ N₂ (le_refl N₂) : (j, N₂) ∈ f j)
    obtain ⟨p, -⟩ := (f i).exists_walk_mem hi hj
    exact fst_eq_of_walk_disjointRaysGraph p
  have hf_mem : Set.range f ⊆ disjointRaysGraph.NonRaylessComponentCompl ∅ := by
    rintro _ ⟨i, rfl⟩
    simpa [f, GraphEnd.endComponent_toEnd] using
      endComponent_mem_nonRaylessComponentCompl (disjointRayAt i).toEnd ∅
  exact (Set.infinite_range_of_injective hf_inj) ((hfin ∅).subset hf_mem)

end Witnesses

end SimpleGraph
