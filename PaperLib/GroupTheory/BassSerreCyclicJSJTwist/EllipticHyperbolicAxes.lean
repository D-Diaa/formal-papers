module

public import TauCeti.GroupTheory.GTree.Axis
public import TauCeti.GroupTheory.GTree.Cayley
public import TauCeti.GroupTheory.GTree.Line
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Torsion

import TauCeti.Combinatorics.Graph.Serre.Quotient
import TauCeti.GroupTheory.GTree.FixedPoint
import TauCeti.GroupTheory.GraphOfGroups.PathGroup

/-!
# Elliptic–Hyperbolic Dynamics, Axis Translations, Torsion Criteria, and Free Actions

Develops group transport and subgroup restriction on Serre `G`-trees (`TauCeti.GTree`), tree
geodesics, nearest-vertex convex projections, isometric `ℤ`-axis parameterizations
(`IsHyperbolic.axisIntEquiv`), pairwise elliptic/hyperbolic translation-length formulas, the signed
centralizer axis-translation homomorphism, Serre's torsion and finite-generation fixed-point
theorems, Serre's free-action characterization of free groups with Nielsen–Schreier, and
non-vacuity witnesses on `GTree.line` and `GTree.cayley (Fin 2)`, all under standard Lean axioms.

*Self-containment note*: Built directly on `TauCeti.GroupTheory.GTree.*` and `Mathlib` without
importing legacy `PaperLib.GroupTheory.BassSerre.{Axis,SubgroupTheorem,NormalSubgroup}` because
those modules currently fail to build against pinned `TauCeti.SerreGraph.Aut` and `Mathlib`.
-/

public section

universe u v w x

/-! ### Section 1: Group-isomorphism transport (`mapGroupEquiv`) and restriction (`ofSubgroup`) -/

namespace TauCeti.GTree

open SerreGraph _root_.MulAction

section MapGroupEquivAPI

variable {G : Type w} [Group G] {G' : Type x} [Group G']

/-- Transport a `G`-tree along a group isomorphism `φ : G ≃* G'` via `φ.symm`. -/
@[expose] def mapGroupEquiv (T : GTree.{u, v} G) (φ : G ≃* G') : GTree.{u, v} G' where
  toSerreGraph := T.toSerreGraph
  isTree := T.isTree
  action := T.action.comp φ.symm.toMonoidHom
  action_smul_ne_rev g' e := T.action_smul_ne_rev (φ.symm g') e

/-- Definitional unfolding of the action on `T.mapGroupEquiv φ`. -/
theorem mapGroupEquiv_def (T : GTree.{u, v} G) (φ : G ≃* G') :
    (T.mapGroupEquiv φ).action = T.action.comp φ.symm.toMonoidHom := rfl

/-- The underlying Serre graph of `T.mapGroupEquiv φ` is `T.toSerreGraph`. -/
@[simp] theorem mapGroupEquiv_toSerreGraph (T : GTree.{u, v} G) (φ : G ≃* G') :
    (T.mapGroupEquiv φ).toSerreGraph = T.toSerreGraph := rfl

variable (T : GTree.{u, v} G) (φ : G ≃* G')

/-- Vertex action on `T.mapGroupEquiv φ` evaluates via `φ.symm`. -/
theorem mapGroupEquiv_smul_vertex (g' : G') (v : (T.mapGroupEquiv φ).V) :
    g' • v = φ.symm g' • (show T.V from v) := rfl

/-- Dart action on `T.mapGroupEquiv φ` evaluates via `φ.symm`. -/
theorem mapGroupEquiv_smul_dart (g' : G') (e : (T.mapGroupEquiv φ).E) :
    g' • e = φ.symm g' • (show T.E from e) := rfl

/-- Distance on `T.mapGroupEquiv φ` agrees with distance on `T`. -/
@[simp, grind =] theorem mapGroupEquiv_dist (a b : (T.mapGroupEquiv φ).V) :
    (T.mapGroupEquiv φ).dist a b = T.dist (show T.V from a) (show T.V from b) := rfl

/-- Transporting a `G`-tree across `φ : G ≃* G'` transports translation lengths via `φ.symm`. -/
@[simp, grind =] theorem mapGroupEquiv_translationLength (g' : G') :
    (T.mapGroupEquiv φ).translationLength g' = T.translationLength (φ.symm g') := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := T.exists_dist_eq_translationLength (φ.symm g')
    exact ((T.mapGroupEquiv φ).translationLength_le g' v).trans_eq hv
  · obtain ⟨v, hv⟩ := (T.mapGroupEquiv φ).exists_dist_eq_translationLength g'
    exact (T.translationLength_le (φ.symm g') v).trans_eq hv

/-- An element `g'` is elliptic on `T.mapGroupEquiv φ` iff `φ.symm g'` is elliptic on `T`. -/
@[simp, grind =] theorem mapGroupEquiv_isElliptic_iff (g' : G') :
    (T.mapGroupEquiv φ).IsElliptic g' ↔ T.IsElliptic (φ.symm g') := by
  rw [← translationLength_eq_zero_iff, ← translationLength_eq_zero_iff,
    mapGroupEquiv_translationLength]

/-- An element `g'` is hyperbolic on `T.mapGroupEquiv φ` iff `φ.symm g'` is hyperbolic on `T`. -/
@[simp, grind =] theorem mapGroupEquiv_isHyperbolic_iff (g' : G') :
    (T.mapGroupEquiv φ).IsHyperbolic g' ↔ T.IsHyperbolic (φ.symm g') := by
  rw [← translationLength_pos_iff, ← translationLength_pos_iff, mapGroupEquiv_translationLength]

/-- Vertex stabilizers of `T.mapGroupEquiv φ` are images of vertex stabilizers of `T`. -/
@[simp, grind =] theorem stabilizer_mapGroupEquiv_vertex (v : (T.mapGroupEquiv φ).V) :
    @MulAction.stabilizer G' (T.mapGroupEquiv φ).V _ (T.mapGroupEquiv φ).instMulActionV v =
      (MulAction.stabilizer G (show T.V from v)).map φ.toMonoidHom := by
  ext g'; rw [Subgroup.mem_map_equiv, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
    mapGroupEquiv_smul_vertex]; rfl

/-- Dart stabilizers of `T.mapGroupEquiv φ` are images of dart stabilizers of `T`. -/
@[simp, grind =] theorem stabilizer_mapGroupEquiv_dart (e : (T.mapGroupEquiv φ).E) :
    @MulAction.stabilizer G' (T.mapGroupEquiv φ).E _ (T.mapGroupEquiv φ).instMulActionE e =
      (MulAction.stabilizer G (show T.E from e)).map φ.toMonoidHom := by
  ext g'; rw [Subgroup.mem_map_equiv, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
    mapGroupEquiv_smul_dart]; rfl

end MapGroupEquivAPI

section OfSubgroupAPI

variable {G : Type w} [Group G] (T : GTree.{u, v} G) (H : Subgroup G)

/-- Restrict a `G`-tree `T` to a subgroup `H ≤ G` via `H.subtype`. -/
@[expose] def ofSubgroup : GTree.{u, v} H where
  toSerreGraph := T.toSerreGraph
  isTree := T.isTree
  action := T.action.comp H.subtype
  action_smul_ne_rev h e := T.action_smul_ne_rev (h : G) e

/-- Definitional unfolding of the action on `T.ofSubgroup H`. -/
theorem ofSubgroup_def : (T.ofSubgroup H).action = T.action.comp H.subtype := rfl

/-- The underlying Serre graph of `T.ofSubgroup H` is `T.toSerreGraph`. -/
@[simp] theorem ofSubgroup_toSerreGraph : (T.ofSubgroup H).toSerreGraph = T.toSerreGraph := rfl

/-- Vertex action on `T.ofSubgroup H` agrees with the ambient `G`-action. -/
theorem ofSubgroup_smul_vertex (h : H) (v : (T.ofSubgroup H).V) :
    h • v = (h : G) • (show T.V from v) := rfl

/-- Dart action on `T.ofSubgroup H` agrees with the ambient `G`-action. -/
theorem ofSubgroup_smul_dart (h : H) (e : (T.ofSubgroup H).E) :
    h • e = (h : G) • (show T.E from e) := rfl

/-- Distance on `T.ofSubgroup H` agrees with distance on `T`. -/
@[simp, grind =] theorem ofSubgroup_dist (a b : (T.ofSubgroup H).V) :
    (T.ofSubgroup H).dist a b = T.dist (show T.V from a) (show T.V from b) := rfl

/-- Translation length on `T.ofSubgroup H` agrees with translation length on `T`. -/
@[simp, grind =] theorem ofSubgroup_translationLength (h : H) :
    (T.ofSubgroup H).translationLength h = T.translationLength (h : G) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := T.exists_dist_eq_translationLength (h : G)
    exact ((T.ofSubgroup H).translationLength_le h v).trans_eq hv
  · obtain ⟨v, hv⟩ := (T.ofSubgroup H).exists_dist_eq_translationLength h
    exact (T.translationLength_le (h : G) v).trans_eq hv

/-- An element `h : H` is elliptic on `T.ofSubgroup H` iff `(h : G)` is elliptic on `T`. -/
@[simp, grind =] theorem ofSubgroup_isElliptic_iff (h : H) :
    (T.ofSubgroup H).IsElliptic h ↔ T.IsElliptic (h : G) := by
  rw [← translationLength_eq_zero_iff, ← translationLength_eq_zero_iff,
    ofSubgroup_translationLength]

/-- An element `h : H` is hyperbolic on `T.ofSubgroup H` iff `(h : G)` is hyperbolic on `T`. -/
@[simp, grind =] theorem ofSubgroup_isHyperbolic_iff (h : H) :
    (T.ofSubgroup H).IsHyperbolic h ↔ T.IsHyperbolic (h : G) := by
  rw [← translationLength_pos_iff, ← translationLength_pos_iff, ofSubgroup_translationLength]

/-- Membership in a vertex stabilizer of `T.ofSubgroup H` reduces to the ambient stabilizer. -/
theorem mem_stabilizer_ofSubgroup_vertex (v : (T.ofSubgroup H).V) (h : H) :
    h ∈ @MulAction.stabilizer H (T.ofSubgroup H).V _ (T.ofSubgroup H).instMulActionV v ↔
      (h : G) ∈ MulAction.stabilizer G (show T.V from v) := by
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ofSubgroup_smul_vertex]; rfl

/-- Vertex stabilizers in `T.ofSubgroup H` are intersections with `H`. -/
theorem stabilizer_ofSubgroup_vertex (v : (T.ofSubgroup H).V) :
    @MulAction.stabilizer H (T.ofSubgroup H).V _ (T.ofSubgroup H).instMulActionV v =
      (MulAction.stabilizer G (show T.V from v)).subgroupOf H := by
  ext h; exact mem_stabilizer_ofSubgroup_vertex T H v h

/-- Dart stabilizers in `T.ofSubgroup H` are intersections with `H`. -/
theorem stabilizer_ofSubgroup_dart (e : (T.ofSubgroup H).E) :
    @MulAction.stabilizer H (T.ofSubgroup H).E _ (T.ofSubgroup H).instMulActionE e =
      (MulAction.stabilizer G (show T.E from e)).subgroupOf H := by
  ext h; rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
    ofSubgroup_smul_dart]; rfl

end OfSubgroupAPI

end TauCeti.GTree

/-! ### Section 2: Geodesics, convex projections, bridge distance, and hyperbolic axes -/

namespace TauCeti.SerreGraph

section TreeGeodesicsAndProj

variable {Γ : SerreGraph.{u, v}}

/-- The unique reduced path (geodesic) joining two vertices `a` and `b` in a tree `Γ`. -/
noncomputable def IsTree.geodesicPath (hT : Γ.IsTree) (a b : Γ.V) : Γ.Path a b :=
  (hT.existsUnique_isReduced a b).choose

/-- Definitional unfolding of `IsTree.geodesicPath`. -/
theorem IsTree.geodesicPath_def (hT : Γ.IsTree) (a b : Γ.V) :
    hT.geodesicPath a b = (hT.existsUnique_isReduced a b).choose := by rfl

/-- `hT.geodesicPath a b` is reduced. -/
@[simp] theorem IsTree.geodesicPath_isReduced (hT : Γ.IsTree) (a b : Γ.V) :
    Path.IsReduced Γ (hT.geodesicPath a b) :=
  (hT.existsUnique_isReduced a b).choose_spec.1

/-- Any reduced path from `a` to `b` in a tree equals `hT.geodesicPath a b`. -/
theorem IsTree.eq_geodesicPath_of_isReduced (hT : Γ.IsTree) {a b : Γ.V} {p : Γ.Path a b}
    (hp : Path.IsReduced Γ p) : p = hT.geodesicPath a b :=
  (hT.existsUnique_isReduced a b).choose_spec.2 p hp

/-- The length of `hT.geodesicPath a b` equals `Γ.dist a b`. -/
@[simp, grind =] theorem IsTree.length_geodesicPath (hT : Γ.IsTree) (a b : Γ.V) :
    (hT.geodesicPath a b).length = Γ.dist a b :=
  (hT.isAcyclic.dist_eq_length (hT.geodesicPath_isReduced a b)).symm

/-- The geodesic path from a vertex to itself is `Quiver.Path.nil`. -/
@[simp] theorem IsTree.geodesicPath_self (hT : Γ.IsTree) (a : Γ.V) :
    hT.geodesicPath a a = Quiver.Path.nil :=
  (hT.eq_geodesicPath_of_isReduced (Path.isReduced_nil Γ a)).symm

/-- Reversing `hT.geodesicPath a b` gives `hT.geodesicPath b a`. -/
@[simp] theorem IsTree.reverse_geodesicPath (hT : Γ.IsTree) (a b : Γ.V) :
    (hT.geodesicPath a b).reverse = hT.geodesicPath b a :=
  hT.eq_geodesicPath_of_isReduced
    ((Path.isReduced_reverse Γ _).mpr (hT.geodesicPath_isReduced a b))

/-- Every path in a tree reduces to the geodesic path between its endpoints. -/
theorem IsTree.reduce_eq_geodesicPath (hT : Γ.IsTree) {a b : Γ.V} (p : Γ.Path a b) :
    Path.reduce Γ p = hT.geodesicPath a b :=
  hT.eq_geodesicPath_of_isReduced (Path.isReduced_reduce Γ p)

/-- Any two paths with the same endpoints in a tree are backtrack homotopic. -/
theorem IsTree.homotopic_of_isTree (hT : Γ.IsTree) {a b : Γ.V} (p q : Γ.Path a b) :
    Path.Homotopic Γ p q := by
  rw [Path.homotopic_iff_reduce_eq, hT.reduce_eq_geodesicPath p, hT.reduce_eq_geodesicPath q]

/-- In a tree, a nonempty convex vertex set has a unique vertex nearest to any given vertex `v`. -/
theorem IsTree.existsUnique_dist_le_of_isConvex (hT : Γ.IsTree) {C : Set Γ.V} (hC : Γ.IsConvex C)
    (hC_ne : C.Nonempty) (v : Γ.V) :
    ∃! a : Γ.V, a ∈ C ∧ ∀ b ∈ C, Γ.dist v a ≤ Γ.dist v b := by
  obtain ⟨a, ha, hmin⟩ := SerreGraph.exists_forall_dist_le hC_ne v
  refine ⟨a, ⟨ha, hmin⟩, fun b ⟨hb, hmin_b⟩ ↦ ?_⟩
  have hpC : ∀ e ∈ (Path.darts Γ (hT.geodesicPath v a)).getLast?, Γ.src e ∉ C := fun e he ↦
    hT.isAcyclic.src_notMem_of_forall_dist_le hmin (hT.geodesicPath_isReduced v a)
      (List.mem_of_mem_getLast? he)
  have hpq_red := hC.isReduced_comp ha hb (hT.geodesicPath_isReduced v a) hpC
    (hT.geodesicPath_isReduced a b)
  have hdist : Γ.dist v b = Γ.dist v a + Γ.dist a b := by
    rw [hT.isAcyclic.dist_eq_length hpq_red, Quiver.Path.length_comp,
      hT.length_geodesicPath v a, hT.length_geodesicPath a b]
  have hab0 : Γ.dist a b = 0 := by have := hmin_b a ha; omega
  exact ((dist_eq_zero_iff (hT.nonempty_path a b)).mp hab0).symm

/-- Nearest-vertex projection onto a nonempty convex set `C` in a tree `Γ`. -/
noncomputable def IsTree.convexProj (hT : Γ.IsTree) {C : Set Γ.V} (hC : Γ.IsConvex C)
    (hC_ne : C.Nonempty) (v : Γ.V) : Γ.V :=
  (hT.existsUnique_dist_le_of_isConvex hC hC_ne v).choose

/-- Definitional unfolding of `IsTree.convexProj`. -/
theorem IsTree.convexProj_def (hT : Γ.IsTree) {C : Set Γ.V} (hC : Γ.IsConvex C)
    (hC_ne : C.Nonempty) (v : Γ.V) :
    hT.convexProj hC hC_ne v = (hT.existsUnique_dist_le_of_isConvex hC hC_ne v).choose := by rfl

/-- The convex projection `hT.convexProj hC hC_ne v` lies in `C`. -/
theorem IsTree.convexProj_mem (hT : Γ.IsTree) {C : Set Γ.V} (hC : Γ.IsConvex C)
    (hC_ne : C.Nonempty) (v : Γ.V) : hT.convexProj hC hC_ne v ∈ C :=
  (hT.existsUnique_dist_le_of_isConvex hC hC_ne v).choose_spec.1.1

/-- `hT.convexProj hC hC_ne v` minimizes distance from `v` over `C`. -/
theorem IsTree.dist_convexProj_le (hT : Γ.IsTree) {C : Set Γ.V} (hC : Γ.IsConvex C)
    (hC_ne : C.Nonempty) (v : Γ.V) {b : Γ.V} (hb : b ∈ C) :
    Γ.dist v (hT.convexProj hC hC_ne v) ≤ Γ.dist v b :=
  (hT.existsUnique_dist_le_of_isConvex hC hC_ne v).choose_spec.1.2 b hb

/-- Uniqueness of the nearest vertex in `C` to `v`. -/
theorem IsTree.eq_convexProj_of_dist_le (hT : Γ.IsTree) {C : Set Γ.V} (hC : Γ.IsConvex C)
    (hC_ne : C.Nonempty) {v a : Γ.V} (ha : a ∈ C) (hmin : ∀ b ∈ C, Γ.dist v a ≤ Γ.dist v b) :
    a = hT.convexProj hC hC_ne v :=
  (hT.existsUnique_dist_le_of_isConvex hC hC_ne v).choose_spec.2 a ⟨ha, hmin⟩

/-- Convex projection fixes every point already in `C`. -/
@[simp] theorem IsTree.convexProj_eq_self (hT : Γ.IsTree) {C : Set Γ.V} (hC : Γ.IsConvex C)
    (hC_ne : C.Nonempty) {v : Γ.V} (hv : v ∈ C) : hT.convexProj hC hC_ne v = v :=
  (hT.eq_convexProj_of_dist_le hC hC_ne hv fun _ _ ↦ by
    rw [dist_self]; exact Nat.zero_le _).symm

/-- Distance from `v` to any `b ∈ C` factors additively through `hT.convexProj hC hC_ne v`. -/
theorem IsTree.dist_eq_dist_convexProj_add (hT : Γ.IsTree) {C : Set Γ.V} (hC : Γ.IsConvex C)
    (hC_ne : C.Nonempty) (v : Γ.V) {b : Γ.V} (hb : b ∈ C) :
    Γ.dist v b = Γ.dist v (hT.convexProj hC hC_ne v) + Γ.dist (hT.convexProj hC hC_ne v) b := by
  let a := hT.convexProj hC hC_ne v
  have hpC : ∀ e ∈ (Path.darts Γ (hT.geodesicPath v a)).getLast?, Γ.src e ∉ C := fun e he ↦
    hT.isAcyclic.src_notMem_of_forall_dist_le (fun _ hc ↦ hT.dist_convexProj_le hC hC_ne v hc)
      (hT.geodesicPath_isReduced v a) (List.mem_of_mem_getLast? he)
  have hpq := hC.isReduced_comp (hT.convexProj_mem hC hC_ne v) hb (hT.geodesicPath_isReduced v a)
    hpC (hT.geodesicPath_isReduced a b)
  rw [hT.isAcyclic.dist_eq_length hpq, Quiver.Path.length_comp, hT.length_geodesicPath v a,
    hT.length_geodesicPath a b]

end TreeGeodesicsAndProj

section SetMinDist

variable (Γ : SerreGraph.{u, v})

/-- Minimum vertex-to-vertex distance between two sets of vertices `A` and `B` of `Γ`. -/
noncomputable def setMinDist (A B : Set Γ.V) : ℕ :=
  sInf {d : ℕ | ∃ a ∈ A, ∃ b ∈ B, Γ.dist a b = d}

/-- Definitional unfolding of `SerreGraph.setMinDist`. -/
theorem setMinDist_def (A B : Set Γ.V) :
    Γ.setMinDist A B = sInf {d : ℕ | ∃ a ∈ A, ∃ b ∈ B, Γ.dist a b = d} := by rfl

variable {Γ}

/-- `Γ.setMinDist A B ≤ Γ.dist a b` for any `a ∈ A` and `b ∈ B`. -/
theorem setMinDist_le {A B : Set Γ.V} {a b : Γ.V} (ha : a ∈ A) (hb : b ∈ B) :
    Γ.setMinDist A B ≤ Γ.dist a b :=
  Nat.sInf_le ⟨a, ha, b, hb, rfl⟩

/-- Nonempty sets `A` and `B` attain `Γ.setMinDist A B` at a pair `(a, b)`. -/
theorem exists_dist_eq_setMinDist {A B : Set Γ.V} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, Γ.dist a b = Γ.setMinDist A B := by
  obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
  have hne : {d : ℕ | ∃ a ∈ A, ∃ b ∈ B, Γ.dist a b = d}.Nonempty :=
    ⟨Γ.dist a b, a, ha, b, hb, rfl⟩
  exact Nat.sInf_mem hne

/-- Disjoint nonempty vertex sets in a connected graph have `0 < Γ.setMinDist A B`. -/
theorem setMinDist_pos_of_disjoint (hΓ : Γ.Connected) {A B : Set Γ.V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) :
    0 < Γ.setMinDist A B := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_dist_eq_setMinDist hA hB
  rw [← hab]
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have heq := (dist_eq_zero_iff (Γ.preconnected_iff.mp (Γ.connected_iff.mp hΓ).2 a b)).mp h0
  exact Set.disjoint_left.mp hd ha (heq ▸ hb)

end SetMinDist

end TauCeti.SerreGraph

namespace TauCeti.GTree

open SerreGraph _root_.MulAction

section AxisProjAPI

variable {G : Type w} [Group G] {T : GTree.{u, v} G}

/-- `v ∈ T.axis g` iff `[v, g • v]` has no backtracking when translated by `g`. -/
theorem mem_axis_iff_no_backtrack {g : G} {v : T.V} :
    v ∈ T.axis g ↔
      ∀ e ∈ (Path.darts T.toSerreGraph (T.isTree.geodesicPath v (g • v))).getLast?,
        ∀ f ∈ (Path.darts T.toSerreGraph (T.isTree.geodesicPath v (g • v))).head?,
          g • f ≠ T.rev e :=
  ⟨fun hv ↦ smul_ne_rev_of_mem_axis hv (T.isTree.geodesicPath_isReduced v (g • v)),
    fun hno ↦ mem_axis_of_isReduced (T.isTree.geodesicPath_isReduced v (g • v)) hno⟩

/-- Transporting across `φ : G ≃* G'` maps `axis` via `φ.symm`. -/
@[simp, grind =] theorem mapGroupEquiv_axis {G' : Type x} [Group G']
    (T : GTree.{u, v} G) (φ : G ≃* G') (g' : G') :
    (T.mapGroupEquiv φ).axis g' = T.axis (φ.symm g') := by
  ext v
  refine (mem_axis_iff (T := T.mapGroupEquiv φ)).trans ?_
  rw [mapGroupEquiv_translationLength]
  exact (@mem_axis_iff _ _ T (φ.symm g') v).symm

/-- Restricting to `H ≤ G` preserves `axis`. -/
@[simp, grind =] theorem ofSubgroup_axis (T : GTree.{u, v} G) (H : Subgroup G) (h : H) :
    (T.ofSubgroup H).axis h = T.axis (h : G) := by
  ext v
  refine (mem_axis_iff (T := T.ofSubgroup H)).trans ?_
  rw [ofSubgroup_translationLength]
  exact (@mem_axis_iff _ _ T (h : G) v).symm

variable (T)

/-- Nearest-vertex projection onto `T.axis g`. -/
noncomputable def projAxis (g : G) (v : T.V) : T.V :=
  T.isTree.convexProj (T.isConvex_axis g) (T.axis_nonempty g) v

/-- Definitional unfolding of `TauCeti.GTree.projAxis`. -/
theorem projAxis_def (g : G) (v : T.V) :
    T.projAxis g v = T.isTree.convexProj (T.isConvex_axis g) (T.axis_nonempty g) v := by rfl

variable {T}

/-- `T.projAxis g v` lies in `T.axis g`. -/
theorem projAxis_mem (g : G) (v : T.V) : T.projAxis g v ∈ T.axis g :=
  T.isTree.convexProj_mem (T.isConvex_axis g) (T.axis_nonempty g) v

/-- `T.projAxis g v` minimizes distance from `v` over `T.axis g`. -/
theorem dist_projAxis_le (g : G) (v : T.V) {b : T.V} (hb : b ∈ T.axis g) :
    T.dist v (T.projAxis g v) ≤ T.dist v b :=
  T.isTree.dist_convexProj_le (T.isConvex_axis g) (T.axis_nonempty g) v hb

/-- `T.projAxis g` fixes vertices already in `T.axis g`. -/
@[simp] theorem projAxis_eq_self {g : G} {v : T.V} (hv : v ∈ T.axis g) :
    T.projAxis g v = v :=
  T.isTree.convexProj_eq_self (T.isConvex_axis g) (T.axis_nonempty g) hv

/-- Exact displacement formula: `d(v, g • v) = ℓ(g) + 2 d(v, projAxis g v)`. -/
theorem dist_smul_eq_translationLength_add_two_mul_axis (g : G) (v : T.V) :
    T.dist v (g • v) = T.translationLength g + 2 * T.dist v (T.projAxis g v) :=
  T.dist_smul_eq_translationLength_add_two_mul_dist
    (projAxis_mem g v) fun _ hb ↦ dist_projAxis_le g v hb

end AxisProjAPI

section AxisIntEquivAPI

variable {G : Type w} [Group G] {T : GTree.{u, v} G}

/-- Isometric `ℤ`-parameterization `ℤ ≃ ↥(T.axis h)` of the axis of `h`. -/
noncomputable def IsHyperbolic.axisIntEquiv {h : G} (hh : T.IsHyperbolic h) :
    ℤ ≃ ↥(T.axis h) :=
  let hex := hh.exists_range_eq_axis (T.axis_nonempty h).some_mem
  let c := hex.choose
  have hc_dist := hex.choose_spec.2.1
  have hc_range := hex.choose_spec.2.2.2
  Equiv.ofBijective (fun m ↦ ⟨c m, hc_range ▸ Set.mem_range_self m⟩)
    ⟨fun m n hmn ↦ by
      have hcmn : c m = c n := congrArg Subtype.val hmn
      have hd : T.dist (c m) (c n) = 0 := by rw [hcmn, dist_self]
      rw [hc_dist, Int.natAbs_eq_zero] at hd; omega,
    fun ⟨v, hv⟩ ↦ by
      rw [← hc_range] at hv
      obtain ⟨m, hm⟩ := hv
      exact ⟨m, Subtype.ext hm⟩⟩

/-- Definitional evaluation of `IsHyperbolic.axisIntEquiv` on `m : ℤ`. -/
theorem IsHyperbolic.axisIntEquiv_def {h : G} (hh : T.IsHyperbolic h) (m : ℤ) :
    (hh.axisIntEquiv m).1 =
      (hh.exists_range_eq_axis (T.axis_nonempty h).some_mem).choose m := by
  rfl

/-- `hh.axisIntEquiv` is an isometry from `ℤ` into `T`. -/
@[simp, grind =] theorem IsHyperbolic.dist_axisIntEquiv {h : G} (hh : T.IsHyperbolic h)
    (m n : ℤ) :
    T.dist (hh.axisIntEquiv m).1 (hh.axisIntEquiv n).1 = (m - n).natAbs :=
  (hh.exists_range_eq_axis (T.axis_nonempty h).some_mem).choose_spec.2.1 m n

/-- `h` translates `hh.axisIntEquiv m` by `+ T.translationLength h`. -/
@[simp] theorem IsHyperbolic.smul_axisIntEquiv {h : G} (hh : T.IsHyperbolic h) (m : ℤ) :
    h • (hh.axisIntEquiv m).1 = (hh.axisIntEquiv (m + T.translationLength h)).1 :=
  (hh.exists_range_eq_axis (T.axis_nonempty h).some_mem).choose_spec.2.2.1 m

/-- Every integer power `h ^ k` shifts `hh.axisIntEquiv m` by `k * T.translationLength h`. -/
@[simp, grind =] theorem IsHyperbolic.zpow_smul_axisIntEquiv {h : G} (hh : T.IsHyperbolic h)
    (k m : ℤ) :
    h ^ k • (hh.axisIntEquiv m).1 =
      (hh.axisIntEquiv (m + k * T.translationLength h)).1 := by
  simpa only [smul_eq_mul] using zpow_smul_eq_add_zsmul (hh.smul_axisIntEquiv) k m

/-- Any `g`-invariant isometric `ℤ`-line in `T` coincides with `T.axis g`. -/
theorem IsHyperbolic.eq_axis_of_isometric_int {g : G} (hg : T.IsHyperbolic g)
    {S : Set T.V} (hinv : ∀ (n : ℤ), ∀ v ∈ S, g ^ n • v ∈ S) (e : ℤ ≃ ↥S)
    (he : ∀ m n : ℤ, T.dist (e m).1 (e n).1 = (m - n).natAbs) :
    S = T.axis g := by
  let c : ℤ → T.V := fun m ↦ (e m).1
  have hrange : Set.range c = S := by
    ext v; exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ (e m).2, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp [c]⟩⟩
  have hgc : ∀ m : ℤ, g • c m ∈ Set.range c := fun m ↦ by
    rw [hrange]; simpa only [zpow_one] using hinv 1 (e m).1 (e m).2
  rw [← hrange]
  exact hg.range_eq_axis he hgc

end AxisIntEquivAPI

/-! ### Section 3: Pairwise elliptic/hyperbolic dynamics and coherent overlap -/

section PairwiseDynamics

variable {G : Type w} [Group G] {T : GTree.{u, v} G}

private theorem length_cast_eq {Γ : SerreGraph} {a a' b b' : Γ.V} (ha : a = a') (hb : b = b')
    (p : Γ.Path a b) : (p.cast ha hb).length = p.length := by subst ha hb; rfl

private theorem no_backtrack_of_disjoint_axis {s t : G}
    (hd : Disjoint (T.axis s) (T.axis t))
    {a b : T.V} (ha : a ∈ T.axis t) (hb : b ∈ T.axis s)
    (hmin_ab : ∀ x ∈ T.axis t, ∀ y ∈ T.axis s, T.dist a b ≤ T.dist x y) :
    T.translationLength (s * t) =
      T.translationLength s + T.translationLength t + 2 * T.dist a b := by
  have hab : a ≠ b := fun h ↦ Set.disjoint_left.mp hd (h ▸ hb) ha
  let q := T.isTree.geodesicPath a b
  have hq_red := T.isTree.geodesicPath_isReduced a b
  have hq_ne : Path.darts T.toSerreGraph q ≠ [] := fun h ↦ hab (Path.eq_of_darts_eq_nil _ q h)
  have hq_darts : ∀ e ∈ Path.darts T.toSerreGraph q,
      T.tgt e ∉ T.axis t ∧ T.src e ∉ T.axis s := by
    intro e he
    obtain ⟨q₁, q₂, hq⟩ := Path.exists_eq_cons_comp_of_mem_darts T.toSerreGraph q he
    have hlen_q : q₁.length + 1 + q₂.length = T.dist a b := by
      rw [← T.isTree.length_geodesicPath a b]
      change q₁.length + 1 + q₂.length = q.length
      rw [hq, Quiver.Path.length_comp, Quiver.Path.length_cons]
    refine ⟨fun ht_tgt ↦ ?_, fun hs_src ↦ ?_⟩
    · have := (hmin_ab _ ht_tgt b hb).trans (dist_le_length q₂); omega
    · have := (hmin_ab a ha _ hs_src).trans (dist_le_length q₁); omega
  let p_t := T.isTree.geodesicPath (t⁻¹ • a) a
  let p_s := T.isTree.geodesicPath b (s • b)
  have ht_inv : t⁻¹ • a ∈ T.axis t := inv_smul_mem_axis_iff.mpr ha
  have hs_smul : s • b ∈ T.axis s := smul_mem_axis_iff.mpr hb
  have hp_t_red := T.isTree.geodesicPath_isReduced (t⁻¹ • a) a
  have hp_s_red := T.isTree.geodesicPath_isReduced b (s • b)
  have hp_t_q_red : Path.IsReduced T.toSerreGraph (p_t.comp q) := by
    refine (Path.isReduced_comp_iff _ _ _).mpr ⟨hp_t_red, hq_red, fun e he f hf hfe ↦ ?_⟩
    have he_src := (T.isConvex_axis t).src_mem ht_inv ha hp_t_red
      (List.mem_of_mem_getLast? he)
    have hf_tgt := (hq_darts f (List.mem_of_mem_head? hf)).1
    rw [hfe, tgt_rev] at hf_tgt; exact hf_tgt he_src
  have hq_ps_red : Path.IsReduced T.toSerreGraph ((p_t.comp q).comp p_s) := by
    refine (Path.isReduced_comp_iff _ _ _).mpr ⟨hp_t_q_red, hp_s_red, fun e he f hf hfe ↦ ?_⟩
    rw [Path.darts_comp, List.getLast?_append_of_ne_nil _ hq_ne] at he
    have he_src := (hq_darts e (List.mem_of_mem_getLast? he)).2
    have hf_tgt := (T.isConvex_axis s).tgt_mem hb hs_smul hp_s_red
      (List.mem_of_mem_head? hf)
    rw [hfe, tgt_rev] at hf_tgt; exact he_src hf_tgt
  let q_rev : T.Path (s • b) (s • a) := smulPath s q.reverse
  have hq_rev_ne : Path.darts T.toSerreGraph q_rev ≠ [] := by
    rw [darts_smulPath, Path.darts_reverse]; simp [hq_ne]
  let P : T.Path (t⁻¹ • a) ((s * t) • (t⁻¹ • a)) :=
    (((p_t.comp q).comp p_s).comp q_rev).cast rfl (by rw [mul_smul, smul_inv_smul])
  have hP_red : Path.IsReduced T.toSerreGraph P := by
    rw [Path.isReduced_cast, Path.isReduced_comp_iff]
    refine ⟨hq_ps_red, (isReduced_smulPath s _).mpr ((Path.isReduced_reverse _ _).mpr hq_red),
      fun e he f hf hfe ↦ ?_⟩
    rw [darts_smulPath, Path.darts_reverse, List.head?_map, List.head?_map, List.head?_reverse,
      Option.mem_def, Option.map_eq_some_iff] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := hf
    obtain ⟨f₁, hf₁, rfl⟩ := Option.map_eq_some_iff.mp hf₀
    cases hp_s_darts : Path.darts T.toSerreGraph p_s with
    | nil =>
      have hbs : b = s • b := Path.eq_of_darts_eq_nil _ p_s hp_s_darts
      rw [Path.darts_comp, hp_s_darts, List.append_nil, Path.darts_comp,
        List.getLast?_append_of_ne_nil _ hq_ne] at he
      have hef : e = f₁ := Option.some.inj ((Option.mem_def.mp he).symm.trans hf₁)
      have hs_f₁ : s • f₁ = f₁ := T.rev_injective (by rw [T.rev_smul, hfe, hef])
      have hsrc_mem : T.src f₁ ∈ T.axis s := by
        rw [(isElliptic_iff.mpr ⟨b, hbs.symm⟩).axis_eq_fixedBy, mem_fixedBy,
          ← T.src_smul s f₁, hs_f₁]
      exact (hq_darts f₁ (List.mem_of_mem_getLast? hf₁)).2 hsrc_mem
    | cons d ds =>
      have hne_ps : Path.darts T.toSerreGraph p_s ≠ [] := by simp [hp_s_darts]
      rw [Path.darts_comp, List.getLast?_append_of_ne_nil _ hne_ps] at he
      have he_src := (T.isConvex_axis s).src_mem hb hs_smul hp_s_red
        (List.mem_of_mem_getLast? he)
      have hsrc_eq : T.src e = s • T.src f₁ := by
        rw [← T.tgt_rev e, ← hfe, T.tgt_smul, T.tgt_rev]
      rw [hsrc_eq, smul_mem_axis_iff] at he_src
      exact (hq_darts f₁ (List.mem_of_mem_getLast? hf₁)).2 he_src
  have hP_no : ∀ d ∈ (Path.darts T.toSerreGraph P).getLast?,
      ∀ f ∈ (Path.darts T.toSerreGraph P).head?, (s * t) • f ≠ T.rev d := by
    intro d hd f hf hcontra
    rw [Path.darts_cast, Path.darts_comp, List.getLast?_append_of_ne_nil _ hq_rev_ne,
      darts_smulPath, Path.darts_reverse, List.getLast?_map, List.getLast?_map,
      List.getLast?_reverse, Option.mem_def, Option.map_eq_some_iff] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := hd
    obtain ⟨d₁, hd₁, rfl⟩ := Option.map_eq_some_iff.mp hd₀
    rw [rev_smul, rev_rev, mul_smul] at hcontra
    have htf : t • f = d₁ := smul_left_cancel s hcontra
    cases hp_t_darts : Path.darts T.toSerreGraph p_t with
    | nil =>
      have hta : t • a = a := by
        simpa [eq_comm] using inv_smul_eq_iff.mp (Path.eq_of_darts_eq_nil _ p_t hp_t_darts)
      have hp_tq_ne : Path.darts T.toSerreGraph ((p_t.comp q).comp p_s) ≠ [] := by
        rw [Path.darts_comp]; intro h
        have h' := List.append_eq_nil_iff.mp h
        rw [Path.darts_comp] at h'; exact hq_ne (List.append_eq_nil_iff.mp h'.1).2
      rw [Path.darts_cast, Path.darts_comp, List.head?_append_of_ne_nil _ hp_tq_ne,
        Path.darts_comp, List.head?_append_of_ne_nil _ (by
          rw [Path.darts_comp, hp_t_darts, List.nil_append]; exact hq_ne),
        Path.darts_comp, hp_t_darts, List.nil_append] at hf
      have hfd : f = d₁ := Option.some.inj ((Option.mem_def.mp hf).symm.trans hd₁)
      have htd₁ : t • d₁ = d₁ := hfd ▸ htf
      have htgt_mem : T.tgt d₁ ∈ T.axis t := by
        rw [(isElliptic_iff.mpr ⟨a, hta⟩).axis_eq_fixedBy, mem_fixedBy,
          ← T.tgt_smul t d₁, htd₁]
      exact (hq_darts d₁ (List.mem_of_mem_head? hd₁)).1 htgt_mem
    | cons d' ds' =>
      have hne_pt : Path.darts T.toSerreGraph p_t ≠ [] := by simp [hp_t_darts]
      have hp_tq_ne : Path.darts T.toSerreGraph (p_t.comp q) ≠ [] := by
        rw [Path.darts_comp]; exact List.append_ne_nil_of_left_ne_nil hne_pt _
      have hp_tqs_ne : Path.darts T.toSerreGraph ((p_t.comp q).comp p_s) ≠ [] := by
        rw [Path.darts_comp]; exact List.append_ne_nil_of_left_ne_nil hp_tq_ne _
      rw [Path.darts_cast, Path.darts_comp, List.head?_append_of_ne_nil _ hp_tqs_ne,
        Path.darts_comp, List.head?_append_of_ne_nil _ hp_tq_ne,
        Path.darts_comp, List.head?_append_of_ne_nil _ hne_pt] at hf
      have hf_tgt := (T.isConvex_axis t).tgt_mem ht_inv ha hp_t_red
        (List.mem_of_mem_head? hf)
      have hd₁_tgt := (hq_darts d₁ (List.mem_of_mem_head? hd₁)).1
      rw [← htf, tgt_smul, smul_mem_axis_iff] at hd₁_tgt
      exact hd₁_tgt hf_tgt
  have hdist := dist_smul_eq_translationLength_of_isReduced hP_red hP_no
  have hP_dist : T.dist (t⁻¹ • a) ((s * t) • (t⁻¹ • a)) = P.length :=
    T.isTree.isAcyclic.dist_eq_length hP_red
  have hpt_len : p_t.length = T.translationLength t := by
    rw [T.isTree.length_geodesicPath, ← dist_smul T t (t⁻¹ • a), smul_inv_smul,
      mem_axis_iff.mp ha]
  have hps_len : p_s.length = T.translationLength s := by
    rw [T.isTree.length_geodesicPath, mem_axis_iff.mp hb]
  have hq_len : q.length = T.dist a b := T.isTree.length_geodesicPath a b
  have hqr_len : q_rev.length = q.length := by rw [length_smulPath, Quiver.Path.length_reverse]
  rw [← hdist, hP_dist, length_cast_eq, Quiver.Path.length_comp, Quiver.Path.length_comp,
    Quiver.Path.length_comp, hpt_len, hps_len, hqr_len, hq_len]; omega

/-- **Disjoint axis product formula**: `ℓ(s * t) = ℓ(s) + ℓ(t) + 2 d(Axis(s), Axis(t))`. -/
theorem translationLength_mul_of_disjoint_axis {s t : G}
    (hd : Disjoint (T.axis s) (T.axis t)) :
    T.translationLength (s * t) =
      T.translationLength s + T.translationLength t +
        2 * T.setMinDist (T.axis s) (T.axis t) := by
  obtain ⟨b, hb, a, ha, hab⟩ :=
    exists_dist_eq_setMinDist (T.axis_nonempty s) (T.axis_nonempty t)
  rw [← hab, dist_comm b a]
  exact no_backtrack_of_disjoint_axis hd ha hb fun x hx y hy ↦ by
    rw [dist_comm a b, hab, dist_comm x y]; exact setMinDist_le hy hx

/-- If two elliptic elements have disjoint fixed-point sets, `ℓ(s * t) = 2 d(Fix(s), Fix(t))`. -/
theorem translationLength_mul_of_isElliptic_of_disjoint {s t : G}
    (hs : T.IsElliptic s) (ht : T.IsElliptic t)
    (hd : Disjoint (fixedBy T.V s) (fixedBy T.V t)) :
    T.translationLength (s * t) = 2 * T.setMinDist (fixedBy T.V s) (fixedBy T.V t) := by
  have hd_axis : Disjoint (T.axis s) (T.axis t) := by
    simpa only [hs.axis_eq_fixedBy, ht.axis_eq_fixedBy] using hd
  rw [translationLength_mul_of_disjoint_axis hd_axis, hs.axis_eq_fixedBy,
    ht.axis_eq_fixedBy, translationLength_eq_zero_iff.mpr hs,
    translationLength_eq_zero_iff.mpr ht, zero_add, zero_add]

/-- **Product of two elliptics**: either `s` and `t` share a fixed vertex (so `s * t` is elliptic),
or their fixed-point sets are disjoint and `ℓ(s * t) = 2 d(Fix(s), Fix(t))`. -/
theorem translationLength_mul_of_isElliptic {s t : G}
    (hs : T.IsElliptic s) (ht : T.IsElliptic t) :
    ((∃ v : T.V, s • v = v ∧ t • v = v) ∧ T.IsElliptic (s * t)) ∨
      (Disjoint (fixedBy T.V s) (fixedBy T.V t) ∧ T.IsHyperbolic (s * t) ∧
        T.translationLength (s * t) = 2 * T.setMinDist (fixedBy T.V s) (fixedBy T.V t)) := by
  by_cases hd : Disjoint (fixedBy T.V s) (fixedBy T.V t)
  · exact Or.inr ⟨hd, isHyperbolic_mul_of_disjoint hs ht hd,
      translationLength_mul_of_isElliptic_of_disjoint hs ht hd⟩
  · obtain ⟨v, hvs, hvt⟩ := Set.not_disjoint_iff.mp hd
    rw [mem_fixedBy] at hvs hvt
    exact Or.inl ⟨⟨v, hvs, hvt⟩, isElliptic_iff.mpr ⟨v, by rw [mul_smul, hvt, hvs]⟩⟩

/-- For `T.src e ∈ T.axis g`, `e` starts `[T.src e, g • T.src e]` iff
`T.dist (T.tgt e) (g • T.src e) + 1 = T.translationLength g`. -/
theorem head?_geodesicPath_smul_iff_dist {g : G} (e : T.E) (hsrc : T.src e ∈ T.axis g) :
    e ∈ (Path.darts T.toSerreGraph (T.isTree.geodesicPath (T.src e) (g • T.src e))).head? ↔
      T.dist (T.tgt e) (g • T.src e) + 1 = T.translationLength g := by
  have hlen : (T.isTree.geodesicPath (T.src e) (g • T.src e)).length = T.translationLength g := by
    rw [T.isTree.length_geodesicPath, mem_axis_iff.mp hsrc]
  refine ⟨fun he ↦ ?_, fun hd ↦ ?_⟩
  · have hcomp : (T.dart e).toPath.comp (T.isTree.geodesicPath (T.tgt e) (g • T.src e)) =
        T.isTree.geodesicPath (T.src e) (g • T.src e) := by
      have hne :
          Path.darts T.toSerreGraph (T.isTree.geodesicPath (T.src e) (g • T.src e)) ≠ [] :=
        fun h ↦ by simp [h] at he
      obtain ⟨w, f, q, hq, _⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp
        (T.isTree.geodesicPath (T.src e) (g • T.src e))).mp
          (by rw [← Path.length_darts]; exact List.length_pos_of_ne_nil hne |>.ne')
      have hf : f.1 = e := by
        have hhd := congrArg (fun p ↦ (Path.darts T.toSerreGraph p).head?) hq
        rw [Path.darts_comp, Path.darts_toPath] at hhd
        simp only [List.cons_append, List.nil_append, List.head?_cons] at hhd
        exact Option.some.inj (hhd.symm.trans (Option.mem_def.mp he))
      rcases f with ⟨f₀, hs, ht⟩
      dsimp at hf; subst f₀; subst w
      have hqt : q = T.isTree.geodesicPath (T.tgt e) (g • T.src e) :=
        T.isTree.eq_geodesicPath_of_isReduced
          ((hq ▸ T.isTree.geodesicPath_isReduced _ _).of_comp_right _)
      have hd_eq : (⟨e, hs, rfl⟩ : T.src e ⟶ T.tgt e) = T.dart e :=
        Subtype.ext (T.dart_val e).symm
      rw [← hd_eq, ← hqt, ← hq]
    have hl := congrArg Quiver.Path.length hcomp
    rw [Quiver.Path.length_comp, Quiver.Path.length_toPath, T.isTree.length_geodesicPath,
      hlen] at hl; omega
  · let q : T.Path (T.src e) (g • T.src e) :=
      (T.dart e).toPath.comp (T.isTree.geodesicPath (T.tgt e) (g • T.src e))
    have hq_len : q.length ≤ T.dist (T.src e) (g • T.src e) := by
      simp only [q, Quiver.Path.length_comp, Quiver.Path.length_toPath,
        T.isTree.length_geodesicPath, mem_axis_iff.mp hsrc]; omega
    have hq_eq : q = T.isTree.geodesicPath (T.src e) (g • T.src e) :=
      T.isTree.eq_geodesicPath_of_isReduced (Path.isReduced_of_length_le_dist hq_len)
    rw [← hq_eq, Path.darts_comp, Path.darts_toPath]; simp

/-- **Coherent hyperbolic overlap**: if `g` and `h` shift a shared directed edge `e`
coherently along `T.axis g ∩ T.axis h`, then `ℓ(g * h) = ℓ(g) + ℓ(h)`. -/
theorem translationLength_mul_of_coherent_overlap {g h : G} (e : T.E)
    (hsrc_g : T.src e ∈ T.axis g) (hsrc_h : T.src e ∈ T.axis h)
    (hdir_g : T.dist (T.tgt e) (g • T.src e) + 1 = T.translationLength g)
    (hdir_h : T.dist (T.tgt e) (h • T.src e) + 1 = T.translationLength h) :
    T.IsHyperbolic (g * h) ∧
      T.translationLength (g * h) = T.translationLength g + T.translationLength h := by
  set v := T.src e
  have he_g := (head?_geodesicPath_smul_iff_dist e hsrc_g).mpr hdir_g
  have he_h := (head?_geodesicPath_smul_iff_dist e hsrc_h).mpr hdir_h
  let p_h : T.Path (h⁻¹ • v) v :=
    (T.smulPath h⁻¹ (T.isTree.geodesicPath v (h • v))).cast rfl (inv_smul_smul h v)
  let p_g : T.Path v (g • v) := T.isTree.geodesicPath v (g • v)
  let P : T.Path (h⁻¹ • v) ((g * h) • (h⁻¹ • v)) :=
    (p_h.comp p_g).cast rfl (by rw [mul_smul, smul_inv_smul])
  have hp_h_darts : Path.darts T.toSerreGraph p_h =
      (Path.darts T.toSerreGraph (T.isTree.geodesicPath v (h • v))).map (h⁻¹ • ·) := by
    rw [Path.darts_cast, darts_smulPath]
  have hp_h_red : Path.IsReduced T.toSerreGraph p_h := by
    rw [Path.isReduced_cast, isReduced_smulPath]; exact T.isTree.geodesicPath_isReduced v (h • v)
  have hno_h := mem_axis_iff_no_backtrack.mp hsrc_h
  have hno_g := mem_axis_iff_no_backtrack.mp hsrc_g
  have hp_red : Path.IsReduced T.toSerreGraph P := by
    rw [Path.isReduced_cast, Path.isReduced_comp_iff]
    refine ⟨hp_h_red, T.isTree.geodesicPath_isReduced v (g • v), fun d hd f hf hfd ↦ ?_⟩
    rw [hp_h_darts, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hd
    obtain ⟨d₀, hd₀, rfl⟩ := hd
    have hfe : f = e := Option.some.inj ((Option.mem_def.mp hf).symm.trans (Option.mem_def.mp he_g))
    have hrev : h • e = T.rev d₀ := by
      have h0 := congrArg (h • ·) (hfe ▸ hfd); rwa [← T.rev_smul, smul_inv_smul] at h0
    exact hno_h d₀ hd₀ e he_h hrev
  have hp_h_ne : Path.darts T.toSerreGraph p_h ≠ [] := by
    rw [hp_h_darts]; intro hemp
    have hhead : (Path.darts T.toSerreGraph (T.isTree.geodesicPath v (h • v))).head? = none :=
      List.head?_eq_none_iff.mpr (List.map_eq_nil_iff.mp hemp)
    rw [Option.mem_def, hhead] at he_h; cases he_h
  have hp_g_ne : Path.darts T.toSerreGraph p_g ≠ [] := fun hemp ↦ by
    rw [Option.mem_def, List.head?_eq_none_iff.mpr hemp] at he_g; cases he_g
  have hno_P : ∀ d ∈ (Path.darts T.toSerreGraph P).getLast?,
      ∀ f ∈ (Path.darts T.toSerreGraph P).head?, (g * h) • f ≠ T.rev d := by
    intro d hd f hf hfe
    rw [Path.darts_cast, Path.darts_comp, List.getLast?_append_of_ne_nil _ hp_g_ne] at hd
    rw [Path.darts_cast, Path.darts_comp, List.head?_append_of_ne_nil _ hp_h_ne, hp_h_darts,
      List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := hf
    have hfe₀ : f₀ = e :=
      Option.some.inj ((Option.mem_def.mp hf₀).symm.trans (Option.mem_def.mp he_h))
    rw [hfe₀, mul_smul, smul_inv_smul] at hfe
    exact hno_g d hd e he_g hfe
  have hdist_eq := dist_smul_eq_translationLength_of_isReduced hp_red hno_P
  have hP_dist : T.dist (h⁻¹ • v) ((g * h) • (h⁻¹ • v)) = P.length :=
    T.isTree.isAcyclic.dist_eq_length hp_red
  have hlen1 : p_h.length = T.translationLength h := by
    rw [length_cast_eq, length_smulPath, T.isTree.length_geodesicPath, mem_axis_iff.mp hsrc_h]
  have hlen2 : p_g.length = T.translationLength g := by
    rw [T.isTree.length_geodesicPath, mem_axis_iff.mp hsrc_g]
  have hlen_eq : T.translationLength (g * h) = T.translationLength g + T.translationLength h := by
    rw [← hdist_eq, hP_dist, length_cast_eq, Quiver.Path.length_comp, hlen1, hlen2, Nat.add_comm]
  refine ⟨?_, hlen_eq⟩
  rw [← translationLength_pos_iff, hlen_eq]; omega

/-- Axis-parameterized form of coherent hyperbolic overlap on a unit step `m ↦ m + 1`. -/
theorem translationLength_mul_of_axisIntEquiv_succ {g h : G}
    (hg : T.IsHyperbolic g) (hh : T.IsHyperbolic h) (mg mh : ℤ)
    (h0 : (hg.axisIntEquiv mg).1 = (hh.axisIntEquiv mh).1)
    (h1 : (hg.axisIntEquiv (mg + 1)).1 = (hh.axisIntEquiv (mh + 1)).1) :
    T.IsHyperbolic (g * h) ∧
      T.translationLength (g * h) = T.translationLength g + T.translationLength h := by
  have hd1 : T.dist (hg.axisIntEquiv mg).1 (hg.axisIntEquiv (mg + 1)).1 = 1 := by
    rw [hg.dist_axisIntEquiv]; omega
  obtain ⟨e, he_src, he_tgt⟩ := exists_src_eq_and_tgt_eq_of_dist_eq_one hd1
  have hlg : 0 < T.translationLength g := translationLength_pos_iff.mpr hg
  have hlh : 0 < T.translationLength h := translationLength_pos_iff.mpr hh
  refine translationLength_mul_of_coherent_overlap e (he_src ▸ (hg.axisIntEquiv mg).2)
    (he_src ▸ h0 ▸ (hh.axisIntEquiv mh).2) ?_ ?_
  · rw [he_tgt, he_src, hg.smul_axisIntEquiv, hg.dist_axisIntEquiv]; omega
  · rw [he_tgt, he_src, h0, h1, hh.smul_axisIntEquiv, hh.dist_axisIntEquiv]; omega

end PairwiseDynamics

/-! ### Section 4: Commuting centralizers and the signed axis-translation homomorphism -/

section CentralizerAxisHom

variable {G : Type w} [Group G] (T : GTree.{u, v} G)

/-- Elements commuting with `h` preserve `T.axis h`. -/
theorem smul_mem_axis_of_mem_centralizer {h g : G}
    (hg : g ∈ Subgroup.centralizer ({h} : Set G)) {v : T.V} (hv : v ∈ T.axis h) :
    g • v ∈ T.axis h :=
  (smul_mem_axis_iff_of_commute (Subgroup.mem_centralizer_iff.mp hg h rfl)).mpr hv

private theorem int_isometry_form_centralizer {f : ℤ → ℤ}
    (hf : ∀ m n : ℤ, (f m - f n).natAbs = (m - n).natAbs) :
    (∀ m : ℤ, f m = m + f 0) ∨ (∀ m : ℤ, f m = f 0 - m) := by
  rcases Int.natAbs_eq_iff.mp (hf 1 0) with _ | _
  · left; intro m; rcases Int.natAbs_eq_iff.mp (hf m 0) with _ | _ <;>
      rcases Int.natAbs_eq_iff.mp (hf m 1) with _ | _ <;> omega
  · right; intro m; rcases Int.natAbs_eq_iff.mp (hf m 0) with _ | _ <;>
      rcases Int.natAbs_eq_iff.mp (hf m 1) with _ | _ <;> omega

private noncomputable def centralizerAxisStep {h : G} (hh : T.IsHyperbolic h)
    (g : Subgroup.centralizer ({h} : Set G)) : ℤ :=
  hh.axisIntEquiv.symm ⟨(g : G) • (hh.axisIntEquiv 0).1,
    smul_mem_axis_of_mem_centralizer T g.2 (hh.axisIntEquiv 0).2⟩

private theorem centralizer_preserves_axis_orientation {h : G} (hh : T.IsHyperbolic h)
    (g : Subgroup.centralizer ({h} : Set G)) :
    ∀ m : ℤ, (g : G) • (hh.axisIntEquiv m).1 =
      (hh.axisIntEquiv (m + centralizerAxisStep T hh g)).1 := by
  let α := hh.axisIntEquiv
  let f : ℤ → ℤ := fun m ↦
    α.symm ⟨(g : G) • (α m).1, smul_mem_axis_of_mem_centralizer T g.2 (α m).2⟩
  have hf_val : ∀ m : ℤ, (α (f m)).1 = (g : G) • (α m).1 := fun m ↦ by simp [f]
  have hf_iso : ∀ m n : ℤ, (f m - f n).natAbs = (m - n).natAbs := fun m n ↦ by
    rw [← hh.dist_axisIntEquiv, hf_val, hf_val, T.dist_smul, hh.dist_axisIntEquiv]
  have hcomm : h * (g : G) = (g : G) * h :=
    Subgroup.mem_centralizer_iff.mp g.2 h (Set.mem_singleton h)
  have hL : 0 < (T.translationLength h : ℤ) :=
    Int.natCast_pos.mpr (translationLength_pos_iff.mpr hh)
  have hfL : f (T.translationLength h : ℤ) = f 0 + (T.translationLength h : ℤ) := by
    apply α.injective; apply Subtype.ext
    rw [hf_val, ← zero_add (T.translationLength h : ℤ), ← hh.smul_axisIntEquiv, ← mul_smul,
      ← hcomm, mul_smul, ← hf_val 0, hh.smul_axisIntEquiv]; simp [α]
  have hf_trans : ∀ m : ℤ, f m = m + f 0 := by
    rcases int_isometry_form_centralizer hf_iso with htr | hrefl
    · exact htr
    · exfalso; have h1 := hrefl (T.translationLength h : ℤ); omega
  have hf0 : f 0 = centralizerAxisStep T hh g := rfl
  intro m; rw [← hf_val m, hf_trans m, hf0]

/-- Signed axis-translation homomorphism `Subgroup.centralizer {h} →* Multiplicative ℤ` for a
hyperbolic element `h` on `T`. -/
noncomputable def axisTranslationHom {h : G} (hh : T.IsHyperbolic h) :
    Subgroup.centralizer ({h} : Set G) →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (centralizerAxisStep T hh g)
  map_one' := by
    have h0 : centralizerAxisStep T hh 1 = 0 := by
      apply hh.axisIntEquiv.injective; apply Subtype.ext; simp [centralizerAxisStep]
    rw [h0, ofAdd_zero]
  map_mul' g₁ g₂ := by
    let α := hh.axisIntEquiv
    have hact : ((g₁ * g₂ : Subgroup.centralizer ({h} : Set G)) : G) • (α 0).1 =
        (α (centralizerAxisStep T hh g₁ + centralizerAxisStep T hh g₂)).1 := by
      rw [Subgroup.coe_mul, mul_smul, centralizer_preserves_axis_orientation T hh g₂ 0, zero_add,
        centralizer_preserves_axis_orientation T hh g₁, add_comm]
    have hsum : centralizerAxisStep T hh (g₁ * g₂) =
        centralizerAxisStep T hh g₁ + centralizerAxisStep T hh g₂ := by
      apply α.injective; apply Subtype.ext
      change (α (α.symm _)).1 = _
      rw [Equiv.apply_symm_apply]; exact hact
    rw [hsum, ofAdd_add]

/-- Definitional unfolding of `TauCeti.GTree.axisTranslationHom`. -/
theorem axisTranslationHom_def {h : G} (hh : T.IsHyperbolic h)
    (g : Subgroup.centralizer ({h} : Set G)) :
    T.axisTranslationHom hh g = Multiplicative.ofAdd (hh.axisIntEquiv.symm
      ⟨(g : G) • (hh.axisIntEquiv 0).1,
        smul_mem_axis_of_mem_centralizer T g.2 (hh.axisIntEquiv 0).2⟩) := by
  rfl

/-- `axisTranslationHom hh g` computes the signed shift of `g` on `hh.axisIntEquiv m`. -/
theorem axisTranslationHom_smul_axisIntEquiv {h : G} (hh : T.IsHyperbolic h)
    (g : Subgroup.centralizer ({h} : Set G)) (m : ℤ) :
    (g : G) • (hh.axisIntEquiv m).1 =
      (hh.axisIntEquiv (m + (T.axisTranslationHom hh g).toAdd)).1 := by
  simpa [axisTranslationHom_def, centralizerAxisStep] using
    centralizer_preserves_axis_orientation T hh g m

/-- Uniqueness of the signed shift `(T.axisTranslationHom hh g).toAdd` along `hh.axisIntEquiv`. -/
theorem axisTranslationHom_unique {h : G} (hh : T.IsHyperbolic h)
    (g : Subgroup.centralizer ({h} : Set G)) {m τ : ℤ}
    (hshift : (g : G) • (hh.axisIntEquiv m).1 = (hh.axisIntEquiv (m + τ)).1) :
    (T.axisTranslationHom hh g).toAdd = τ := by
  have heq := (axisTranslationHom_smul_axisIntEquiv T hh g m).symm.trans hshift
  have hinj := hh.axisIntEquiv.injective (Subtype.ext heq); omega

/-- On `h` itself, `T.axisTranslationHom hh` equals `Multiplicative.ofAdd (T.translationLength h)`.
-/
@[simp, grind =] theorem axisTranslationHom_self {h : G} (hh : T.IsHyperbolic h) :
    T.axisTranslationHom hh ⟨h, Subgroup.mem_centralizer_iff.mpr fun _ hk ↦
      (Set.mem_singleton_iff.mp hk) ▸ rfl⟩ =
      Multiplicative.ofAdd (T.translationLength h : ℤ) := by
  apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd]
  exact axisTranslationHom_unique T hh _ (m := 0) (hh.smul_axisIntEquiv 0)

variable {T}

/-- `T.translationLength (g : G) = (T.axisTranslationHom hh g).toAdd.natAbs` for `g ∈ C_G(h)`. -/
@[simp, grind =] theorem translationLength_eq_natAbs_axisTranslationHom {h : G}
    (hh : T.IsHyperbolic h) (g : Subgroup.centralizer ({h} : Set G)) :
    T.translationLength (g : G) = (T.axisTranslationHom hh g).toAdd.natAbs := by
  set τ := (T.axisTranslationHom hh g).toAdd
  set v := (hh.axisIntEquiv 0).1
  have hgv_dist : T.dist v ((g : G) • v) = τ.natAbs := by
    have hact := axisTranslationHom_smul_axisIntEquiv T hh g 0
    rw [zero_add] at hact; rw [hact, hh.dist_axisIntEquiv, zero_sub, Int.natAbs_neg]
  by_cases hτ : τ = 0
  · have hfix : (g : G) • v = v := by
      have hact := axisTranslationHom_smul_axisIntEquiv T hh g 0
      rw [hact]; congr 2; change 0 + τ = 0; omega
    rw [hτ, Int.natAbs_zero, translationLength_eq_zero_iff]; exact isElliptic_iff.mpr ⟨v, hfix⟩
  · have hpow : ∀ n : ℕ, T.dist v ((g : G) ^ n • v) = n * τ.natAbs := fun n ↦ by
      have hgpow := axisTranslationHom_smul_axisIntEquiv T hh (g ^ n) 0
      rw [map_pow, toAdd_pow, nsmul_eq_mul, zero_add] at hgpow
      change ((g : G) ^ n) • v = (hh.axisIntEquiv (n * τ)).1 at hgpow
      rw [hgpow, hh.dist_axisIntEquiv, zero_sub, Int.natAbs_neg, Int.natAbs_mul,
        Int.natAbs_natCast]
    obtain ⟨w, hw⟩ := T.exists_dist_eq_translationLength (g : G)
    refine le_antisymm (hgv_dist ▸ T.translationLength_le (g : G) v) ?_
    set n := 2 * T.dist v w + 1
    have h1 := hpow n; have h2 := T.dist_pow_smul_le (g : G) w n
    have h3 := T.dist_smul_le_dist_smul_add_two_mul_dist ((g : G) ^ n) w v
    rw [hw] at h2
    have hlt : n * τ.natAbs < n * (T.translationLength (g : G) + 1) := by
      rw [mul_add, mul_one]; omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)

/-- `g ∈ ker (T.axisTranslationHom hh)` iff `g` fixes `T.axis h` pointwise. -/
theorem axisTranslationHom_eq_one_iff_fixes_axis {h : G} (hh : T.IsHyperbolic h)
    (g : Subgroup.centralizer ({h} : Set G)) :
    T.axisTranslationHom hh g = 1 ↔ ∀ v ∈ T.axis h, (g : G) • v = v := by
  refine ⟨fun h1 v hv ↦ ?_, fun hfix ↦ ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, (hh.axisIntEquiv m).1 = v :=
      ⟨hh.axisIntEquiv.symm ⟨v, hv⟩, by simp⟩
    rw [← hm, axisTranslationHom_smul_axisIntEquiv, h1, toAdd_one, add_zero]
  · apply Multiplicative.toAdd.injective; rw [toAdd_one]
    exact axisTranslationHom_unique T hh g (m := 0)
      (by simpa using hfix _ (hh.axisIntEquiv 0).2)

/-- `g ∈ ker (T.axisTranslationHom hh)` iff `g` is elliptic on `T`. -/
@[simp, grind =] theorem axisTranslationHom_eq_one_iff {h : G} (hh : T.IsHyperbolic h)
    (g : Subgroup.centralizer ({h} : Set G)) :
    T.axisTranslationHom hh g = 1 ↔ T.IsElliptic (g : G) := by
  rw [← translationLength_eq_zero_iff, translationLength_eq_natAbs_axisTranslationHom,
    Int.natAbs_eq_zero, ← toAdd_one, EmbeddingLike.apply_eq_iff_eq]

/-- **Centralizer Hyperbolic–Elliptic Trichotomy**: every `g ∈ C_G(h)` either translates
`T.axis h` nontrivially or fixes `T.axis h` pointwise. -/
theorem centralizer_isHyperbolic_trichotomy {h : G} (hh : T.IsHyperbolic h)
    (g : Subgroup.centralizer ({h} : Set G)) :
    (T.IsHyperbolic (g : G) ∧ T.axis (g : G) = T.axis h ∧
        T.axisTranslationHom hh g ≠ 1) ∨
      (T.IsElliptic (g : G) ∧ (∀ v ∈ T.axis h, (g : G) • v = v) ∧
        T.axisTranslationHom hh g = 1) := by
  by_cases h1 : T.axisTranslationHom hh g = 1
  · exact Or.inr ⟨(axisTranslationHom_eq_one_iff hh g).mp h1,
      (axisTranslationHom_eq_one_iff_fixes_axis hh g).mp h1, h1⟩
  · have hhyp : T.IsHyperbolic (g : G) := by
      rw [← not_not (a := T.IsHyperbolic (g : G)), not_isHyperbolic_iff]
      exact fun hell ↦ h1 ((axisTranslationHom_eq_one_iff hh g).mpr hell)
    have hinv : ∀ (n : ℤ), ∀ v ∈ T.axis h, (g : G) ^ n • v ∈ T.axis h :=
      fun n v hv ↦ smul_mem_axis_of_mem_centralizer T
        (Subgroup.zpow_mem (Subgroup.centralizer ({h} : Set G)) g.2 n) hv
    have hmin : T.axis h = T.axis (g : G) :=
      hhyp.eq_axis_of_isometric_int hinv hh.axisIntEquiv hh.dist_axisIntEquiv
    exact Or.inl ⟨hhyp, hmin.symm, h1⟩

end CentralizerAxisHom

/-! ### Section 5: Finite-generation and torsion fixed-point theorems -/

section FiniteGenerationFixedPoint

variable {G : Type w} [Group G] (T : GTree.{u, v} G)

/-- Every finite-order element acts elliptically on every `G`-tree. -/
theorem isElliptic_of_isOfFinOrder {g : G} (hg : IsOfFinOrder g) : T.IsElliptic g := by
  obtain ⟨n, hn_pos, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  obtain ⟨v, hv⟩ := T.axis_nonempty g
  have hpow := dist_pow_smul_eq_mul (T.isTree.geodesicPath_isReduced v (g • v))
    (mem_axis_iff_no_backtrack.mp hv) n
  rw [hgn, one_smul, dist_self] at hpow
  have hdist0 : T.dist v (g • v) = 0 :=
    (Nat.mul_eq_zero.mp hpow.symm).resolve_left hn_pos.ne'
  exact isElliptic_iff.mpr ⟨v, ((dist_eq_zero_iff (T.nonempty_path v (g • v))).mp hdist0).symm⟩

/-- A finitely generated group acting elliptically on `T` fixes a vertex of `T`. -/
theorem exists_fixed_vertex_of_fg_isElliptic [hfg : Group.FG G] (h : ∀ g : G, T.IsElliptic g) :
    ∃ v : T.V, ∀ g : G, g • v = v := by
  have htop : T.IsEllipticSubgroup (⊤ : Subgroup G) :=
    IsEllipticSubgroup.of_fg (Subgroup.isMulFG_top_iff.mpr hfg) fun g _ ↦ h g
  exact isEllipticSubgroup_iff_forall.mp htop |>.imp fun _ hv g ↦ hv g (Subgroup.mem_top g)

/-- **Serre's Pairwise Elliptic Generator Fixed-Point Theorem**. -/
theorem exists_fixed_vertex_of_fg_isElliptic_pair {S : Set G} (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) (h₁ : ∀ s ∈ S, T.IsElliptic s)
    (h₂ : S.Pairwise fun s t ↦ T.IsElliptic (s * t)) :
    ∃ v : T.V, ∀ g : G, g • v = v := by
  have htop : T.IsEllipticSubgroup (⊤ : Subgroup G) :=
    hgen ▸ isEllipticSubgroup_closure hS h₁ h₂
  exact isEllipticSubgroup_iff_forall.mp htop |>.imp fun _ hv g ↦ hv g (Subgroup.mem_top g)

/-- **Finite-Order Pairwise Generator Fixed-Point Theorem**. -/
theorem exists_fixed_vertex_of_finite_order_pair {S : Set G} (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) (h₁ : ∀ s ∈ S, IsOfFinOrder s)
    (h₂ : S.Pairwise fun s t ↦ IsOfFinOrder (s * t)) :
    ∃ v : T.V, ∀ g : G, g • v = v :=
  T.exists_fixed_vertex_of_fg_isElliptic_pair hS hgen
    (fun s hs ↦ T.isElliptic_of_isOfFinOrder (h₁ s hs))
    (fun _ hs _ ht hne ↦ T.isElliptic_of_isOfFinOrder (h₂ hs ht hne))

end FiniteGenerationFixedPoint

end TauCeti.GTree

/-! ### Section 6: Serre's free-action characterization and Nielsen–Schreier -/

namespace TauCeti.GTree

open SerreGraph _root_.MulAction

section FreeActionCharacterization

private theorem cast_nil {Γ : SerreGraph} {a b : Γ.V} (h : a = b) :
    (Quiver.Path.nil : Γ.Path a a).cast h h = Quiver.Path.nil := by subst h; rfl

private theorem cast_comp {Γ : SerreGraph} {a a' b b' c c' : Γ.V}
    (ha : a = a') (hb : b = b') (hc : c = c') (p : Γ.Path a b) (q : Γ.Path b c) :
    (p.comp q).cast ha hc = (p.cast ha hb).comp (q.cast hb hc) := by subst ha hb hc; rfl

private theorem cast_cons {Γ : SerreGraph} {a a' b b' c c' : Γ.V}
    (ha : a = a') (hb : b = b') (hc : c = c') (p : Γ.Path a b) (e : Quiver.Hom b c) :
    (p.cons e).cast ha hc = (p.cast ha hb).cons ⟨e.1, hb ▸ e.2.1, hc ▸ e.2.2⟩ := by
  subst ha hb hc; rfl

private theorem cast_homotopic {Γ : SerreGraph} {a a' b b' : Γ.V}
    (ha : a = a') (hb : b = b') {p q : Γ.Path a b} (h : Path.Homotopic Γ p q) :
    Path.Homotopic Γ (p.cast ha hb) (q.cast ha hb) := by subst ha hb; exact h

private theorem cast_isReduced {Γ : SerreGraph} {a a' b b' : Γ.V}
    (ha : a = a') (hb : b = b') {p : Γ.Path a b} :
    Path.IsReduced Γ (p.cast ha hb) ↔ Path.IsReduced Γ p := by subst ha hb; rfl

private theorem length_cast_quot {Γ : SerreGraph} {a a' b b' : Γ.V}
    (ha : a = a') (hb : b = b') (p : Γ.Path a b) :
    (p.cast ha hb).length = p.length := by subst ha hb; rfl

private theorem cast_comp_cast_eq {Γ : SerreGraph} {a b b' c c' : Γ.V}
    (hb : b = b') (hc : c = b') (hc' : c' = c) (hgh : c' = b')
    (p : Γ.Path a b) (q : Γ.Path b' c) :
    ((p.comp (q.cast hb.symm hc'.symm)).cast rfl hgh) =
      (p.cast rfl hb).comp (q.cast rfl hc) := by subst hb hc hc'; rfl

private noncomputable def quotientMapPath {G : Type w} [Group G] (T : GTree.{u, v} G)
    {a b : T.V} (p : T.Path a b) :
    T.quotient.Path (T.quotientMap.mapV a) (T.quotientMap.mapV b) :=
  (T.quotientMap.toPrefunctor.mapPath p).cast
    (T.quotientMap.toPrefunctor_obj a) (T.quotientMap.toPrefunctor_obj b)

private theorem quotientMapPath_nil {G : Type w} [Group G] (T : GTree.{u, v} G) (a : T.V) :
    quotientMapPath T (Quiver.Path.nil : T.Path a a) = Quiver.Path.nil := by
  rw [quotientMapPath, Prefunctor.mapPath_nil, cast_nil]

private theorem quotientMapPath_cons {G : Type w} [Group G] (T : GTree.{u, v} G)
    {a b c : T.V} (p : T.Path a b) (e : Quiver.Hom b c) :
    quotientMapPath T (p.cons e) = (quotientMapPath T p).cons
      ⟨T.quotientMap.mapE e.1, by rw [T.quotientMap.map_src, e.2.1],
        by rw [T.quotientMap.map_tgt, e.2.2]⟩ := by
  rw [quotientMapPath, Prefunctor.mapPath_cons, cast_cons]; rfl

private theorem quotientMapPath_comp {G : Type w} [Group G] (T : GTree.{u, v} G)
    {a b c : T.V} (p : T.Path a b) (q : T.Path b c) :
    quotientMapPath T (p.comp q) = (quotientMapPath T p).comp (quotientMapPath T q) := by
  rw [quotientMapPath, Prefunctor.mapPath_comp, cast_comp]; rfl

private theorem quotientMapPath_cast {G : Type w} [Group G] (T : GTree.{u, v} G)
    {a a' b b' : T.V} (ha : a = a') (hb : b = b') (p : T.Path a b) :
    quotientMapPath T (p.cast ha hb) = (quotientMapPath T p).cast
      (congrArg T.quotientMap.mapV ha) (congrArg T.quotientMap.mapV hb) := by subst ha hb; rfl

private theorem quotientMapPath_smulPath {G : Type w} [Group G] (T : GTree.{u, v} G)
    (g : G) {a b : T.V} (p : T.Path a b) :
    quotientMapPath T (T.smulPath g p) =
      (quotientMapPath T p).cast (T.quotientMap_mapV_smul g a).symm
        (T.quotientMap_mapV_smul g b).symm := by
  induction p with
  | nil => rw [smulPath_nil, quotientMapPath_nil, quotientMapPath_nil, cast_nil]
  | @cons b c p e ih =>
    rw [smulPath_cons, quotientMapPath_cons, quotientMapPath_cons, ih,
      cast_cons (T.quotientMap_mapV_smul g a).symm (T.quotientMap_mapV_smul g b).symm
        (T.quotientMap_mapV_smul g c).symm]
    congr 1; exact Subtype.ext (T.quotientMap_mapE_smul g e.1)

private theorem homotopic_quotientMapPath {G : Type w} [Group G] (T : GTree.{u, v} G)
    {a b : T.V} {p q : T.Path a b} (h : Path.Homotopic T.toSerreGraph p q) :
    Path.Homotopic T.quotient (quotientMapPath T p) (quotientMapPath T q) :=
  cast_homotopic _ _ (Path.Homotopic.mapPath T.toSerreGraph T.quotientMap h)

private theorem quotientMap_local_inj {G : Type w} [Group G] (T : GTree.{u, v} G)
    (hfree : ∀ (g : G) (v : T.V), g • v = v → g = 1) (e₁ e₂ : T.E)
    (hsrc : T.src e₁ = T.src e₂) (hmap : T.quotientMap.mapE e₁ = T.quotientMap.mapE e₂) :
    e₁ = e₂ := by
  obtain ⟨g, hg⟩ := T.quotientMap_mapE_eq_iff.mp hmap
  have hgs : g • T.src e₁ = T.src e₁ := by rw [← T.src_smul, hg, hsrc]
  rw [hfree g (T.src e₁) hgs, one_smul] at hg; exact hg

private noncomputable def liftDartAt {G : Type w} [Group G] (T : GTree.{u, v} G)
    {a : T.V} {y : T.quotient.E} (hy : T.quotient.src y = T.quotientMap.mapV a) : T.E :=
  (SerreGraph.exists_quotientMap_mapE_eq_of_src_eq hy).choose

private theorem src_liftDartAt {G : Type w} [Group G] (T : GTree.{u, v} G)
    {a : T.V} {y : T.quotient.E} (hy : T.quotient.src y = T.quotientMap.mapV a) :
    T.src (liftDartAt T hy) = a :=
  (SerreGraph.exists_quotientMap_mapE_eq_of_src_eq hy).choose_spec.1

private theorem quotientMap_liftDartAt {G : Type w} [Group G] (T : GTree.{u, v} G)
    {a : T.V} {y : T.quotient.E} (hy : T.quotient.src y = T.quotientMap.mapV a) :
    T.quotientMap.mapE (liftDartAt T hy) = y :=
  (SerreGraph.exists_quotientMap_mapE_eq_of_src_eq hy).choose_spec.2

private noncomputable def liftPathObj {G : Type w} [Group G] (T : GTree.{u, v} G) (a : T.V) :
    ∀ {b : T.quotient.V}, T.quotient.Path (T.quotientMap.mapV a) b →
      {v : T.V // T.quotientMap.mapV v = b}
  | _, .nil => ⟨a, rfl⟩
  | _, .cons p f =>
    ⟨T.tgt (liftDartAt T (f.2.1.trans (liftPathObj T a p).2.symm)),
      by rw [← Hom.map_tgt, quotientMap_liftDartAt, f.2.2]⟩

private noncomputable def liftPath {G : Type w} [Group G] (T : GTree.{u, v} G) (a : T.V) :
    ∀ {b : T.quotient.V} (p : T.quotient.Path (T.quotientMap.mapV a) b),
      T.Path a (liftPathObj T a p).1
  | _, .nil => .nil
  | _, .cons p f => (liftPath T a p).cons
      ⟨liftDartAt T (f.2.1.trans (liftPathObj T a p).2.symm), src_liftDartAt T _, rfl⟩

private theorem quotientMapPath_liftPath {G : Type w} [Group G] (T : GTree.{u, v} G) (a : T.V) :
    ∀ {b : T.quotient.V} (p : T.quotient.Path (T.quotientMap.mapV a) b),
      (quotientMapPath T (liftPath T a p)).cast rfl (liftPathObj T a p).2 = p
  | _, .nil => by dsimp only [liftPath, liftPathObj]; rw [quotientMapPath_nil, cast_nil]
  | _, .cons p f => by
    have ih := quotientMapPath_liftPath T a p
    dsimp only [liftPath, liftPathObj]
    rw [quotientMapPath_cons, cast_cons rfl (liftPathObj T a p).2
      (by rw [← Hom.map_tgt, quotientMap_liftDartAt, f.2.2]), ih]
    congr 1; dsimp only
    exact Subtype.ext (quotientMap_liftDartAt T (f.2.1.trans (liftPathObj T a p).2.symm))

private theorem isReduced_of_isReduced_quotientMapPath {G : Type w} [Group G]
    (T : GTree.{u, v} G) {a b : T.V} (p : T.Path a b)
    (hf : Path.IsReduced T.quotient (quotientMapPath T p)) : Path.IsReduced T.toSerreGraph p := by
  rw [quotientMapPath, cast_isReduced] at hf
  induction p with
  | nil => exact Path.isReduced_nil _ _
  | cons p e ih =>
    cases p with
    | nil => exact Path.isReduced_toPath _ e
    | cons p d =>
      rw [Prefunctor.mapPath_cons, Prefunctor.mapPath_cons, Path.isReduced_cons_cons] at hf
      rw [Path.isReduced_cons_cons]
      refine ⟨ih hf.1, fun hrev ↦ hf.2 ?_⟩
      simpa only [Hom.toPrefunctor_map_val, T.quotientMap.map_rev] using
        congrArg T.quotientMap.mapE hrev

private noncomputable def freeActionToPathGroup {G : Type w} [Group G] (T : GTree.{w, w} G)
    (x₀ : T.V) : G →* T.quotient.PathGroup (T.quotientMap.mapV x₀) where
  toFun g := PathGroup.ofPath
    ((quotientMapPath T (T.isTree.geodesicPath x₀ (g • x₀))).cast rfl
      (T.quotientMap_mapV_smul g x₀))
  map_one' := by
    have h1 : (1 : G) • x₀ = x₀ := one_smul G x₀
    have hgp : T.isTree.geodesicPath x₀ ((1 : G) • x₀) =
        (Quiver.Path.nil : T.Path x₀ x₀).cast rfl h1.symm :=
      (T.isTree.eq_geodesicPath_of_isReduced ((cast_isReduced rfl h1.symm).mpr
        (Path.isReduced_nil _ x₀))).symm
    rw [hgp, quotientMapPath_cast, quotientMapPath_nil, Quiver.Path.cast_cast, cast_nil,
      PathGroup.ofPath_nil]
  map_mul' g h := by
    rw [← PathGroup.ofPath_comp, PathGroup.ofPath_eq_iff_homotopic]
    let q : T.Path x₀ ((g * h) • x₀) :=
      ((T.isTree.geodesicPath x₀ (g • x₀)).comp
        (T.smulPath g (T.isTree.geodesicPath x₀ (h • x₀)))).cast rfl (mul_smul g h x₀).symm
    refine (cast_homotopic rfl (T.quotientMap_mapV_smul (g * h) x₀)
      (homotopic_quotientMapPath T (T.isTree.homotopic_of_isTree _ q))).trans ?_
    dsimp only [q]
    rw [quotientMapPath_cast, quotientMapPath_comp, quotientMapPath_smulPath,
      Quiver.Path.cast_cast, cast_comp_cast_eq (T.quotientMap_mapV_smul g x₀)
        (T.quotientMap_mapV_smul h x₀) (T.quotientMap_mapV_smul g (h • x₀)) _]
    exact .refl _

private theorem freeActionToPathGroup_bijective {G : Type w} [Group G] (T : GTree.{w, w} G)
    (hfree : ∀ (g : G) (v : T.V), g • v = v → g = 1) (x₀ : T.V) :
    Function.Bijective (freeActionToPathGroup T x₀) := by
  refine ⟨(injective_iff_map_eq_one _).mpr fun g hg ↦ ?_, fun γ ↦ ?_⟩
  · let p_g := T.isTree.geodesicPath x₀ (g • x₀)
    have hred_map : Path.IsReduced T.quotient
        ((quotientMapPath T p_g).cast rfl (T.quotientMap_mapV_smul g x₀)) := by
      rw [cast_isReduced, quotientMapPath, cast_isReduced]
      exact T.quotientMap.isReduced_mapPath (quotientMap_local_inj T hfree) _
        (T.isTree.geodesicPath_isReduced x₀ (g • x₀))
    have hto := congrArg PathGroup.toPath hg
    rw [freeActionToPathGroup, MonoidHom.coe_mk, OneHom.coe_mk, PathGroup.toPath_ofPath,
      Path.reduce_eq_self_of_isReduced _ _ hred_map, PathGroup.toPath_one] at hto
    have hlen : p_g.length = 0 := by
      have hl := congrArg Quiver.Path.length hto
      rwa [length_cast_quot, quotientMapPath, length_cast_quot, Prefunctor.length_mapPath,
        Quiver.Path.length_nil] at hl
    have hdist0 : T.dist x₀ (g • x₀) = 0 := by rw [← T.isTree.length_geodesicPath, hlen]
    exact hfree g x₀ ((dist_eq_zero_iff (T.nonempty_path x₀ (g • x₀))).mp hdist0).symm
  · let p := γ.toPath
    have hv : T.quotientMap.mapV (liftPathObj T x₀ p).1 = T.quotientMap.mapV x₀ :=
      (liftPathObj T x₀ p).2
    obtain ⟨g, hg⟩ := T.quotientMap_mapV_eq_iff.mp hv.symm
    have hred_lift : Path.IsReduced T.toSerreGraph (liftPath T x₀ p) :=
      isReduced_of_isReduced_quotientMapPath T _ (by
        rw [← cast_isReduced rfl hv, quotientMapPath_liftPath]; exact γ.isReduced)
    have hgeod : (liftPath T x₀ p).cast rfl hg.symm = T.isTree.geodesicPath x₀ (g • x₀) :=
      T.isTree.eq_geodesicPath_of_isReduced ((cast_isReduced rfl hg.symm).mpr hred_lift)
    have hcast : ((quotientMapPath T (T.isTree.geodesicPath x₀ (g • x₀))).cast rfl
        (T.quotientMap_mapV_smul g x₀)) = p := by
      rw [← hgeod, quotientMapPath_cast,
        Quiver.Path.cast_cast]; exact quotientMapPath_liftPath T x₀ p
    refine ⟨g, PathGroup.ext ?_⟩
    rw [freeActionToPathGroup, MonoidHom.coe_mk, OneHom.coe_mk, PathGroup.toPath_ofPath,
      Path.reduce_eq_self_of_isReduced _ _ (hcast ▸ γ.isReduced), hcast]

/-- **Serre's Free-Action Characterization of Free Groups**: a group `G` admits a `G`-tree
with trivial vertex stabilizers iff `G` is a free group. -/
theorem exists_free_gtree_iff_isFreeGroup (G : Type w) [Group G] :
    (∃ T : GTree.{w, w} G, ∀ v : T.V, MulAction.stabilizer G v = ⊥) ↔ IsFreeGroup G := by
  refine ⟨fun ⟨T, hfree⟩ ↦ ?_, fun _ ↦ ?_⟩
  · have hfree' : ∀ (g : G) (v : T.V), g • v = v → g = 1 := fun g v hgv ↦
      Subgroup.mem_bot.mp (hfree v ▸ MulAction.mem_stabilizer_iff.mpr hgv)
    obtain ⟨x₀⟩ := (inferInstance : Nonempty T.V)
    obtain ⟨S⟩ := T.quotient.exists_spanningTree T.quotient_connected
    obtain ⟨O, hO⟩ := T.quotient.exists_isOrientation
    let e₁ : G ≃* T.quotient.PathGroup (T.quotientMap.mapV x₀) :=
      MulEquiv.ofBijective (freeActionToPathGroup T x₀)
        (freeActionToPathGroup_bijective T hfree' x₀)
    exact (FreeGroupBasis.ofRepr
      (e₁.trans (S.pathGroupEquivFreeGroup (T.quotientMap.mapV x₀) hO))).isFreeGroup
  · refine ⟨(cayley (IsFreeGroup.Generators G)).mapGroupEquiv (IsFreeGroup.mulEquiv G),
      fun v ↦ ?_⟩
    let T₀ := cayley (IsFreeGroup.Generators G)
    change @MulAction.stabilizer G (T₀.mapGroupEquiv (IsFreeGroup.mulEquiv G)).V _
      (T₀.mapGroupEquiv (IsFreeGroup.mulEquiv G)).instMulActionV v = ⊥
    rw [stabilizer_mapGroupEquiv_vertex, cayley_stabilizer_vertex, Subgroup.map_bot]

end FreeActionCharacterization

end TauCeti.GTree

namespace Subgroup

open TauCeti.GTree

/-- **Nielsen–Schreier Subgroup Theorem**: every subgroup of a free group is a free group. -/
theorem isFreeGroup_of_isFreeGroup {G : Type w} [Group G] [IsFreeGroup G]
    (H : Subgroup G) : IsFreeGroup H := by
  obtain ⟨T, hfree⟩ := (exists_free_gtree_iff_isFreeGroup G).mpr inferInstance
  refine (exists_free_gtree_iff_isFreeGroup H).mp ⟨T.ofSubgroup H, fun v ↦ ?_⟩
  rw [stabilizer_ofSubgroup_vertex, hfree (show T.V from v), Subgroup.bot_subgroupOf]

end Subgroup

/-! ### Section 7: Non-vacuity witnesses -/

section Witnesses

namespace TauCeti.GTree

/-- Witness on `FreeGroup (Fin 2)` acting freely on `TauCeti.GTree.cayley (Fin 2)`:
`FreeGroup.of 0` has translation length `1` and `[FreeGroup.of 0, FreeGroup.of 1]` has exact
translation length `4`. -/
theorem exists_nontrivial_freeGroup_fin_two_cayley_witness :
    Nontrivial (FreeGroup (Fin 2)) ∧
      Nontrivial (cayley (Fin 2)).V ∧
      (∀ v : (cayley (Fin 2)).V, MulAction.stabilizer (FreeGroup (Fin 2)) v = ⊥) ∧
      (cayley (Fin 2)).IsHyperbolic (FreeGroup.of 0) ∧
      (cayley (Fin 2)).IsHyperbolic
        (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) ∧
      (cayley (Fin 2)).translationLength (FreeGroup.of 0) = 1 ∧
      (cayley (Fin 2)).translationLength
        (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) = 4 := by
  let T := cayley (Fin 2)
  let x₀ : T.V := (1 : FreeGroup (Fin 2))
  have hne0 : (FreeGroup.of (0 : Fin 2) : FreeGroup (Fin 2)) ≠ 1 := FreeGroup.of_ne_one 0
  have hhyp0 : T.IsHyperbolic (FreeGroup.of 0) := cayley_isHyperbolic_iff.mpr hne0
  have hmk : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
      (FreeGroup.of 1)⁻¹ =
      FreeGroup.mk [(0, true), (1, true), (0, false), (1, false)] := by
    change FreeGroup.mk [(0, true)] * FreeGroup.mk [(1, true)] *
      (FreeGroup.mk [(0, true)])⁻¹ * (FreeGroup.mk [(1, true)])⁻¹ = _
    rw [FreeGroup.inv_mk_singleton, FreeGroup.inv_mk_singleton,
      FreeGroup.mul_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]; rfl
  have hw_word : (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
      (FreeGroup.of 1)⁻¹).toWord = [(0, true), (1, true), (0, false), (1, false)] := by
    rw [hmk, FreeGroup.toWord_mk]
    exact FreeGroup.IsReduced.reduce_eq (by simp [FreeGroup.IsReduced])
  have hcyc : FreeGroup.reduceCyclically
      ([(0, true), (1, true), (0, false), (1, false)] : List (Fin 2 × Bool)) =
      [(0, true), (1, true), (0, false), (1, false)] := by
    simpa [show ((1 : Fin 2) = 0) ↔ False by decide] using
      FreeGroup.reduceCyclically.cons_append (a := ((0 : Fin 2), true))
        (b := ((1 : Fin 2), false)) [(1, true), (0, false)]
  have hlen4 : T.translationLength
      (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) = 4 := by
    rw [cayley_translationLength, hw_word, hcyc]; rfl
  exact ⟨⟨⟨FreeGroup.of 0, 1, hne0⟩⟩, ⟨⟨(FreeGroup.of (0 : Fin 2)) • x₀, x₀,
    isHyperbolic_iff.mp hhyp0 x₀⟩⟩, fun v ↦ cayley_stabilizer_vertex v, hhyp0,
    by rw [← translationLength_pos_iff, hlen4]; decide,
    cayley_translationLength_of 0, hlen4⟩

/-- On `GTree.line`, `axisTranslationHom` sends `Multiplicative.ofAdd 1` to `ofAdd 1`. -/
theorem line_axisTranslationHom_ofAdd_one
    (hh : line.IsHyperbolic (Multiplicative.ofAdd (1 : ℤ))) :
    line.axisTranslationHom hh
      ⟨Multiplicative.ofAdd (1 : ℤ), Subgroup.mem_centralizer_iff.mpr fun _ hk ↦
        (Set.mem_singleton_iff.mp hk) ▸ rfl⟩ =
      Multiplicative.ofAdd (1 : ℤ) := by
  rw [axisTranslationHom_self, line_translationLength, toAdd_ofAdd]; rfl

/-- Hyperbolic centralizer witness on `GTree.line` over `line.axis (ofAdd 1) = Set.univ`. -/
theorem exists_nontrivial_line_axisTranslationHom :
    ∃ (hh : line.IsHyperbolic (Multiplicative.ofAdd (1 : ℤ))),
      Nontrivial (Multiplicative ℤ) ∧ Nontrivial line.V ∧ line.IsMinimal ∧
      line.axis (Multiplicative.ofAdd (1 : ℤ)) = Set.univ ∧
      (hh.axisIntEquiv 0).1 ≠ (hh.axisIntEquiv 1).1 ∧
      line.axisTranslationHom hh
        ⟨Multiplicative.ofAdd (1 : ℤ), Subgroup.mem_centralizer_iff.mpr fun _ hk ↦
          (Set.mem_singleton_iff.mp hk) ▸ rfl⟩ =
        Multiplicative.ofAdd (1 : ℤ) := by
  have hh : line.IsHyperbolic (Multiplicative.ofAdd (1 : ℤ)) := line_isHyperbolic (by decide)
  have hne : (hh.axisIntEquiv 0).1 ≠ (hh.axisIntEquiv 1).1 := fun h ↦ by
    have hd := hh.dist_axisIntEquiv 0 1; rw [h, SerreGraph.dist_self] at hd; omega
  exact ⟨hh, ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩,
    ⟨⟨(hh.axisIntEquiv 0).1, (hh.axisIntEquiv 1).1, hne⟩⟩, line_isMinimal,
    line_axis _, hne, line_axisTranslationHom_ofAdd_one hh⟩

end TauCeti.GTree

end Witnesses
