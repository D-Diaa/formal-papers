module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Duality
public import PaperLib.Combinatorics.RibbonGraph.PlaneMap
public import PaperLib.Combinatorics.RibbonGraph.CutCycleDuality

import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Combinatorial Medial Map and Canonical Medial Orientation of a Ribbon Graph

This module constructs the combinatorial medial map `M.medialMap` on `M.D × Bool` for an arbitrary
uncolored finite ribbon graph `M : PaperLib.RibbonGraph.{u}` (allowing self-loops, multi-edges, and
vertices of degree `1`), establishes its cell bijections and topological invariants, lifts the
construction to `CombinatorialMap.SphericalGraph`, develops the canonical medial digraph
orientation `M.medialOrientation` (`DM(M)`), and verifies concrete planar and toroidal witnesses:

1. **Medial ribbon graph `PaperLib.RibbonGraph.medialMap`**: defined on darts `M.D × Bool` with
   4-cycle vertex rotation `medialRot` (`(d, false) ↦ (d, true) ↦ (M.edgeRev d, false)`) and
   edge-reversal involution `medialEdgeRev` (`(d, false) ↦ (M.rot⁻¹ d, true)`,
   `(d, true) ↦ (M.rot d, false)`). Its face permutation `M.medialMap.facePerm` acts as `M.rot⁻¹` on
   `(·, false)` and `M.facePerm⁻¹ = M.edgeRev * M.rot` on `(·, true)`.
2. **Cell bijections, 4-regularity, checkerboard faces, and duality**:
   * `medialVertexEquiv : M.medialMap.Vertex ≃ M.Edge` (`vertexCount_medialMap`) and 4-regularity
     (`vertexDegree_medialMap v = 4`).
   * `medialEdgeEquiv : M.medialMap.Edge ≃ M.D` (`edgeCount_medialMap = Fintype.card M.D = 2 * E`).
   * `medialFaceEquiv : M.Vertex ⊕ M.Face ≃ M.medialMap.Face` (`faceCount_medialMap = V + F`,
     checkerboard face-bipartiteness `isFaceBipartite_medialMap`, and face-degree preservation).
   * Invariance of Euler characteristic (`eulerChar_medialMap`), connectedness
     (`isConnected_medialMap_iff`), genus (`genus_medialMap`), planarity
     (`isPlanar_medialMap_iff`), and toroidality (`isToroidal_medialMap_iff`), plus
     `medialDualIso : M.dual.medialMap.Iso M.medialMap`, mirror compatibility (`medialMirrorIso`),
     and lift `CombinatorialMap.SphericalGraph.medial`.
3. **Canonical medial digraph orientation (`DM(M)`)**:
   `medialOrientation := {p : M.D × Bool | p.2 = false}` is a `SerreGraph` orientation alternating
   under `M.medialMap.rot` (`2` outgoing and `2` incoming darts at every medial vertex), satisfying
   the Eulerian balanced-cut law (`medialOutCutCount A = medialInCutCount A`, hence
   `2 * medialOutCutCount A = (M.medialMap.cutFinset (M.medialCutSetoid A)).card`) and opposite
   boundary senses on vertex-faces vs. face-faces.
4. **Non-vacuity witnesses**: explicit counts and planarity separation on `planarBouquet.medialMap`
   and `torusBouquet.medialMap`.

## Main declarations

* `PaperLib.RibbonGraph.medialRot`, `PaperLib.RibbonGraph.medialEdgeRev`,
  `PaperLib.RibbonGraph.isPerfectMatching_medialEdgeRev`, `PaperLib.RibbonGraph.medialMap`:
  permutations and medial ribbon graph construction.
* `PaperLib.RibbonGraph.medialVertexEquiv`, `PaperLib.RibbonGraph.vertexCount_medialMap`,
  `PaperLib.RibbonGraph.vertexDegree_medialMap`, `PaperLib.RibbonGraph.medialEdgeEquiv`,
  `PaperLib.RibbonGraph.edgeCount_medialMap`, `PaperLib.RibbonGraph.medialFaceEquiv`,
  `PaperLib.RibbonGraph.faceCount_medialMap`, `PaperLib.RibbonGraph.isFaceBipartite_medialMap`:
  cell equivalences, 4-regularity, and checkerboard bipartiteness.
* `PaperLib.RibbonGraph.eulerChar_medialMap`, `PaperLib.RibbonGraph.isConnected_medialMap_iff`,
  `PaperLib.RibbonGraph.genus_medialMap`, `PaperLib.RibbonGraph.isPlanar_medialMap_iff`,
  `PaperLib.RibbonGraph.medialDualIso`, `CombinatorialMap.SphericalGraph.medial`:
  topological invariants, Poincaré duality invariance, and spherical lift.
* `PaperLib.RibbonGraph.medialOrientation`, `PaperLib.RibbonGraph.isOrientation_medialOrientation`,
  `PaperLib.RibbonGraph.card_outDarts_medialMap`, `PaperLib.RibbonGraph.card_inDarts_medialMap`,
  `PaperLib.RibbonGraph.medialOutCutCount_eq_medialInCutCount`,
  `PaperLib.RibbonGraph.two_mul_medialOutCutCount_eq_card_cutFinset`:
  medial digraph orientation, 2-in/2-out alternation, balanced cuts, and face boundary senses.
* `PaperLib.RibbonGraph.isPlanar_medialMap_planarBouquet`,
  `PaperLib.RibbonGraph.not_isPlanar_medialMap_torusBouquet`: concrete witnesses.
-/

public section

universe u

namespace PaperLib.RibbonGraph
open TauCeti PaperLib

/-! ### 1. Medial permutations and `PaperLib.RibbonGraph.medialMap` -/

section MedialDef

variable (M : PaperLib.RibbonGraph.{u})

/-- The vertex rotation permutation of the medial ribbon graph on `M.D × Bool`, cycling each
edge-vertex through `(d, false) ↦ (d, true) ↦ (M.edgeRev d, false) ↦ (M.edgeRev d, true)`. -/
def medialRot : Equiv.Perm (M.D × Bool) where
  toFun p := if p.2 then (M.edgeRev p.1, false) else (p.1, true)
  invFun p := if p.2 then (p.1, false) else (M.edgeRev p.1, true)
  left_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp
  right_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp

/-- Definitional characterization of `PaperLib.RibbonGraph.medialRot`. -/
theorem medialRot_def :
    M.medialRot =
      { toFun := fun p ↦ if p.2 then (M.edgeRev p.1, false) else (p.1, true)
        invFun := fun p ↦ if p.2 then (p.1, false) else (M.edgeRev p.1, true)
        left_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp
        right_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp } := (rfl)

@[simp]
theorem medialRot_false (d : M.D) : M.medialRot (d, false) = (d, true) := (rfl)

@[simp]
theorem medialRot_true (d : M.D) : M.medialRot (d, true) = (M.edgeRev d, false) := (rfl)

@[simp]
theorem medialRot_inv_false (d : M.D) : M.medialRot⁻¹ (d, false) = (M.edgeRev d, true) := (rfl)

@[simp]
theorem medialRot_inv_true (d : M.D) : M.medialRot⁻¹ (d, true) = (d, false) := (rfl)

@[simp]
theorem medialRot_sq (p : M.D × Bool) : (M.medialRot ^ 2) p = (M.edgeRev p.1, p.2) := by
  rcases p with ⟨d, b⟩
  rw [sq, Equiv.Perm.mul_apply]
  cases b <;> simp

@[simp]
theorem medialRot_pow_four : M.medialRot ^ 4 = 1 := by
  apply Equiv.Perm.ext
  rintro ⟨d, b⟩
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Equiv.Perm.mul_apply,
    M.medialRot_sq, M.medialRot_sq]
  simp

/-- Squaring `medialRot` moves every dart to the opposite dart of the underlying edge. -/
theorem medialRot_sq_ne (p : M.D × Bool) : (M.medialRot ^ 2) p ≠ p := by
  rw [M.medialRot_sq]
  intro h
  exact M.edgeRev_ne p.1 (congrArg Prod.fst h)

/-- The edge-reversal involution of the medial ribbon graph on `M.D × Bool`, pairing
`(d, false)` with `(M.rot⁻¹ d, true)` and `(d, true)` with `(M.rot d, false)`. -/
def medialEdgeRev : Equiv.Perm (M.D × Bool) where
  toFun p := if p.2 then (M.rot p.1, false) else (M.rot⁻¹ p.1, true)
  invFun p := if p.2 then (M.rot p.1, false) else (M.rot⁻¹ p.1, true)
  left_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp
  right_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp

/-- Definitional characterization of `PaperLib.RibbonGraph.medialEdgeRev`. -/
theorem medialEdgeRev_def :
    M.medialEdgeRev =
      { toFun := fun p ↦ if p.2 then (M.rot p.1, false) else (M.rot⁻¹ p.1, true)
        invFun := fun p ↦ if p.2 then (M.rot p.1, false) else (M.rot⁻¹ p.1, true)
        left_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp
        right_inv := fun ⟨d, b⟩ ↦ by cases b <;> simp } := (rfl)

@[simp]
theorem medialEdgeRev_false (d : M.D) :
    M.medialEdgeRev (d, false) = (M.rot⁻¹ d, true) := (rfl)

@[simp]
theorem medialEdgeRev_true (d : M.D) :
    M.medialEdgeRev (d, true) = (M.rot d, false) := (rfl)

@[simp, grind =]
theorem medialEdgeRev_apply_apply (p : M.D × Bool) :
    M.medialEdgeRev (M.medialEdgeRev p) = p := by
  rcases p with ⟨d, b⟩
  cases b <;> simp

/-- Involutivity of `medialEdgeRev`. -/
theorem involutive_medialEdgeRev : Function.Involutive M.medialEdgeRev :=
  M.medialEdgeRev_apply_apply

@[simp]
theorem medialEdgeRev_ne (p : M.D × Bool) : M.medialEdgeRev p ≠ p := by
  rcases p with ⟨d, b⟩
  cases b <;> simp

/-- `medialEdgeRev` is a fixed-point-free involution (`TauCeti.IsPerfectMatching`). -/
theorem isPerfectMatching_medialEdgeRev : IsPerfectMatching M.medialEdgeRev :=
  isPerfectMatching_iff.mpr ⟨M.involutive_medialEdgeRev, M.medialEdgeRev_ne⟩

/-- The combinatorial medial ribbon graph `M.medialMap` on `M.D × Bool`, whose vertices correspond
to edges of `M` (each of degree `4`) and whose faces correspond to vertices and faces of `M`. -/
@[expose, reducible] def medialMap : PaperLib.RibbonGraph.{u} where
  D := M.D × Bool
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := M.medialRot
  edgeRev := M.medialEdgeRev
  isPerfectMatching_edgeRev := M.isPerfectMatching_medialEdgeRev

/-- Definitional characterization of `PaperLib.RibbonGraph.medialMap`. -/
theorem medialMap_def :
    M.medialMap =
      { D := M.D × Bool
        fintypeD := inferInstance
        decidableEqD := inferInstance
        rot := M.medialRot
        edgeRev := M.medialEdgeRev
        isPerfectMatching_edgeRev := M.isPerfectMatching_medialEdgeRev } := (rfl)

theorem rot_medialMap : M.medialMap.rot = M.medialRot := (rfl)

theorem edgeRev_medialMap : M.medialMap.edgeRev = M.medialEdgeRev := (rfl)

theorem medialMap_rot_false (d : M.D) : M.medialMap.rot (d, false) = (d, true) := (rfl)

theorem medialMap_rot_true (d : M.D) : M.medialMap.rot (d, true) = (M.edgeRev d, false) := (rfl)

theorem medialMap_rot_inv_false (d : M.D) :
    M.medialMap.rot⁻¹ (d, false) = (M.edgeRev d, true) := (rfl)

theorem medialMap_rot_inv_true (d : M.D) : M.medialMap.rot⁻¹ (d, true) = (d, false) := (rfl)

theorem medialMap_edgeRev_false (d : M.D) :
    M.medialMap.edgeRev (d, false) = (M.rot⁻¹ d, true) := (rfl)

theorem medialMap_edgeRev_true (d : M.D) :
    M.medialMap.edgeRev (d, true) = (M.rot d, false) := (rfl)

theorem card_D_medialMap : Fintype.card M.medialMap.D = 2 * Fintype.card M.D := by
  change Fintype.card (M.D × Bool) = 2 * Fintype.card M.D
  simp [mul_comm]

private theorem medialEdgeRev_mul_medialRot_false (d : M.D) :
    (M.medialEdgeRev * M.medialRot) (d, false) = (M.rot d, false) := (rfl)

private theorem medialEdgeRev_mul_medialRot_true (d : M.D) :
    (M.medialEdgeRev * M.medialRot) (d, true) = (M.facePerm d, true) := by
  rw [Equiv.Perm.mul_apply, M.medialRot_true, M.medialEdgeRev_false,
    M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]

@[simp]
theorem facePerm_medialMap_false (d : M.D) :
    M.medialMap.facePerm (d, false) = (M.rot⁻¹ d, false) := by
  change (M.medialEdgeRev * M.medialRot)⁻¹ (d, false) = (M.rot⁻¹ d, false)
  apply (M.medialEdgeRev * M.medialRot).injective
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
    M.medialEdgeRev_mul_medialRot_false]
  simp

@[simp]
theorem facePerm_medialMap_true (d : M.D) :
    M.medialMap.facePerm (d, true) = (M.edgeRev (M.rot d), true) := by
  change (M.medialEdgeRev * M.medialRot)⁻¹ (d, true) = (M.edgeRev (M.rot d), true)
  apply (M.medialEdgeRev * M.medialRot).injective
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
    M.medialEdgeRev_mul_medialRot_true, M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
  simp

/-- On `true`-darts, `M.medialMap.facePerm` acts as `M.facePerm⁻¹` on the underlying dart. -/
theorem facePerm_medialMap_true_eq_facePerm_inv (d : M.D) :
    M.medialMap.facePerm (d, true) = (M.facePerm⁻¹ d, true) := by
  rw [M.facePerm_medialMap_true, M.facePerm_def, inv_inv, Equiv.Perm.mul_apply]

end MedialDef

/-! ### 2. Vertex, edge, and checkerboard face equivalences and 4-regularity -/

section MedialCells

variable (M : PaperLib.RibbonGraph.{u})

private theorem medialRot_zpow_fst (z : ℤ) (p : M.D × Bool) :
    ((M.medialRot ^ z) p).1 = p.1 ∨ ((M.medialRot ^ z) p).1 = M.edgeRev p.1 := by
  induction z using Int.induction_on with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rcases hq : (M.medialRot ^ (n : ℤ)) p with ⟨d, b⟩
    have hfst' : ((M.medialRot ^ (n : ℤ)) p).1 = d := congrArg Prod.fst hq
    have hfst : d = p.1 ∨ d = M.edgeRev p.1 := by
      rw [← hfst']
      exact ih
    cases b
    · simpa [M.medialRot_false] using hfst
    · simp only [M.medialRot_true]
      rcases hfst with h | h
      · exact Or.inr (congrArg M.edgeRev h)
      · exact Or.inl (by rw [h, M.edgeRev_apply_apply])
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply]
    rcases hq : (M.medialRot ^ (-(n : ℤ))) p with ⟨d, b⟩
    have hfst' : ((M.medialRot ^ (-(n : ℤ))) p).1 = d := congrArg Prod.fst hq
    have hfst : d = p.1 ∨ d = M.edgeRev p.1 := by
      rw [← hfst']
      exact ih
    cases b
    · simp only [M.medialRot_inv_false]
      rcases hfst with h | h
      · exact Or.inr (congrArg M.edgeRev h)
      · exact Or.inl (by rw [h, M.edgeRev_apply_apply])
    · simpa [M.medialRot_inv_true] using hfst

private theorem medialRot_sameCycle_iff {p q : M.D × Bool} :
    M.medialRot.SameCycle p q ↔ q.1 = p.1 ∨ q.1 = M.edgeRev p.1 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact M.medialRot_zpow_fst z p
  · rintro (h | h)
    · rcases p with ⟨d, bp⟩
      rcases q with ⟨d', bq⟩
      dsimp only at h
      subst h
      cases bp <;> cases bq
      · exact Equiv.Perm.SameCycle.rfl
      · exact ⟨(1 : ℤ), rfl⟩
      · exact ⟨(-1 : ℤ), rfl⟩
      · exact Equiv.Perm.SameCycle.rfl
    · rcases p with ⟨d, bp⟩
      rcases q with ⟨d', bq⟩
      dsimp only at h
      subst h
      cases bp <;> cases bq
      · exact ⟨(2 : ℤ), by simp⟩
      · exact ⟨(-1 : ℤ), rfl⟩
      · exact ⟨(1 : ℤ), rfl⟩
      · exact ⟨(2 : ℤ), by simp⟩

/-- Two medial darts share a medial vertex iff their first coordinates lie on the same edge of
`M`. -/
theorem vertexOf_medialMap_eq_iff {p q : M.D × Bool} :
    M.medialMap.vertexOf p = M.medialMap.vertexOf q ↔ M.edgeOf p.1 = M.edgeOf q.1 := by
  have hv : M.medialMap.vertexOf p = M.medialMap.vertexOf q ↔ M.medialMap.rot.SameCycle p q :=
    PaperLib.RibbonGraph.vertexOf_eq_vertexOf_iff M.medialMap (d := p) (d' := q)
  rw [hv]
  change M.medialRot.SameCycle p q ↔ M.edgeOf p.1 = M.edgeOf q.1
  rw [M.medialRot_sameCycle_iff, M.edgeOf_eq_edgeOf_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, M.edgeRev_apply_apply])
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, M.edgeRev_apply_apply])

@[simp]
theorem vertexOf_medialMap_true (d : M.D) :
    M.medialMap.vertexOf (d, true) = M.medialMap.vertexOf (d, false) :=
  (M.vertexOf_medialMap_eq_iff).mpr rfl

@[simp]
theorem vertexOf_medialMap_edgeRev (d : M.D) (b : Bool) :
    M.medialMap.vertexOf (M.edgeRev d, b) = M.medialMap.vertexOf (d, false) :=
  (M.vertexOf_medialMap_eq_iff).mpr (M.edgeOf_edgeRev d)

/-- Canonical bijection between medial vertices `M.medialMap.Vertex` and edges `M.Edge` of `M`. -/
def medialVertexEquiv : M.medialMap.Vertex ≃ M.Edge where
  toFun := Quotient.lift (fun p : M.D × Bool ↦ M.edgeOf p.1) fun p q h ↦
    (M.vertexOf_medialMap_eq_iff).mp (Quotient.sound h)
  invFun := Quotient.lift (fun d : M.D ↦ M.medialMap.vertexOf (d, false)) fun _ _ h ↦
    (M.vertexOf_medialMap_eq_iff).mpr (Quotient.sound h)
  left_inv := Quotient.ind fun ⟨d, b⟩ ↦ by
    change M.medialMap.vertexOf (d, false) = M.medialMap.vertexOf (d, b)
    cases b <;> simp
  right_inv := Quotient.ind fun _ ↦ rfl

@[simp]
theorem medialVertexEquiv_vertexOf (p : M.D × Bool) :
    M.medialVertexEquiv (M.medialMap.vertexOf p) = M.edgeOf p.1 := (rfl)

@[simp]
theorem medialVertexEquiv_symm_edgeOf (d : M.D) :
    M.medialVertexEquiv.symm (M.edgeOf d) = M.medialMap.vertexOf (d, false) := (rfl)

/-- The medial ribbon graph has as many vertices as `M` has edges. -/
theorem vertexCount_medialMap : M.medialMap.vertexCount = M.edgeCount :=
  Fintype.card_congr M.medialVertexEquiv

/-- Every vertex of the medial ribbon graph `M.medialMap` has degree `4`. -/
theorem vertexDegree_medialMap (v : M.medialMap.Vertex) : M.medialMap.vertexDegree v = 4 := by
  obtain ⟨⟨d, b⟩, rfl⟩ := M.medialMap.vertexOf_surjective v
  have hv : M.medialMap.vertexOf (d, b) = M.medialMap.vertexOf (d, false) := by cases b <;> simp
  rw [hv, M.medialMap.vertexDegree_def]
  have hcard :
      (Finset.univ.filter fun q : M.medialMap.D ↦
        M.medialMap.vertexOf q = M.medialMap.vertexOf (d, false)).card =
      (Finset.univ : Finset (Bool × Bool)).card := by
    refine (Finset.card_bij
      (fun (x : Bool × Bool) _ ↦ (if x.1 then M.edgeRev d else d, x.2)) ?_ ?_ ?_).symm
    · intro ⟨x₁, x₂⟩ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [M.vertexOf_medialMap_eq_iff]
      cases x₁ <;> simp
    · intro ⟨x₁, x₂⟩ _ ⟨y₁, y₂⟩ _ h
      have hfst := congrArg Prod.fst h
      have hsnd := congrArg Prod.snd h
      dsimp only at hfst hsnd
      subst hsnd
      cases x₁ <;> cases y₁
      · rfl
      · exact False.elim (M.edgeRev_ne d hfst.symm)
      · exact False.elim (M.edgeRev_ne d hfst)
      · rfl
    · intro ⟨q₁, q₂⟩ hq
      have hq' := (M.vertexOf_medialMap_eq_iff).mp (Finset.mem_filter.mp hq).2
      rcases M.edgeOf_eq_edgeOf_iff.mp hq' with h1 | h1
      · exact ⟨(false, q₂), Finset.mem_univ _, Prod.ext h1.symm rfl⟩
      · exact ⟨(true, q₂), Finset.mem_univ _, Prod.ext h1.symm rfl⟩
  exact hcard.trans (by decide)

/-- Canonical bijection between medial edges `M.medialMap.Edge` and darts `M.D` of `M`, mapping the
edge of `(d, false)` to `d` and the edge of `(d, true)` to `M.rot d`. -/
def medialEdgeEquiv : M.medialMap.Edge ≃ M.D where
  toFun := Quotient.lift (fun p : M.D × Bool ↦ if p.2 then M.rot p.1 else p.1) fun p q h ↦ by
    rcases M.medialMap.edgeOf_eq_edgeOf_iff.mp (Quotient.sound h) with rfl | hp
    · rfl
    · subst hp
      rcases q with ⟨d, b⟩
      cases b <;> simp
  invFun d := M.medialMap.edgeOf (d, false)
  left_inv := Quotient.ind fun ⟨d, b⟩ ↦ by
    cases b
    · rfl
    · change M.medialMap.edgeOf (M.rot d, false) = M.medialMap.edgeOf (d, true)
      rw [← M.medialMap_edgeRev_true d, M.medialMap.edgeOf_edgeRev]
  right_inv _ := rfl

@[simp]
theorem medialEdgeEquiv_edgeOf_false (d : M.D) :
    M.medialEdgeEquiv (M.medialMap.edgeOf (d, false)) = d := (rfl)

@[simp]
theorem medialEdgeEquiv_edgeOf_true (d : M.D) :
    M.medialEdgeEquiv (M.medialMap.edgeOf (d, true)) = M.rot d := (rfl)

@[simp]
theorem medialEdgeEquiv_symm (d : M.D) :
    M.medialEdgeEquiv.symm d = M.medialMap.edgeOf (d, false) := (rfl)

/-- The medial ribbon graph has as many edges as `M` has darts. -/
theorem edgeCount_medialMap : M.medialMap.edgeCount = Fintype.card M.D :=
  Fintype.card_congr M.medialEdgeEquiv

/-- The medial ribbon graph has twice as many edges as `M`. -/
theorem edgeCount_medialMap_eq_two_mul : M.medialMap.edgeCount = 2 * M.edgeCount := by
  rw [M.edgeCount_medialMap, M.two_mul_edgeCount]

private theorem facePerm_medialMap_inv_false (d : M.D) :
    M.medialMap.facePerm⁻¹ (d, false) = (M.rot d, false) := by
  change (M.medialEdgeRev * M.medialRot)⁻¹⁻¹ (d, false) = (M.rot d, false)
  rw [inv_inv, M.medialEdgeRev_mul_medialRot_false]

private theorem facePerm_medialMap_inv_true (d : M.D) :
    M.medialMap.facePerm⁻¹ (d, true) = (M.facePerm d, true) := by
  change (M.medialEdgeRev * M.medialRot)⁻¹⁻¹ (d, true) = (M.facePerm d, true)
  rw [inv_inv, M.medialEdgeRev_mul_medialRot_true]

private theorem facePerm_medialMap_zpow_false (z : ℤ) (d : M.D) :
    (M.medialMap.facePerm ^ z) ((d, false) : M.medialMap.D) = ((M.rot⁻¹ ^ z) d, false) := by
  induction z using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_one, zpow_add, zpow_one]
    change M.medialMap.facePerm ((M.medialMap.facePerm ^ (n : ℤ)) ((d, false) : M.medialMap.D)) =
      (M.rot⁻¹ ((M.rot⁻¹ ^ (n : ℤ)) d), false)
    rw [ih, M.facePerm_medialMap_false]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
      zpow_add, zpow_neg_one]
    change M.medialMap.facePerm⁻¹
        ((M.medialMap.facePerm ^ (-(n : ℤ))) ((d, false) : M.medialMap.D)) =
      ((M.rot⁻¹)⁻¹ ((M.rot⁻¹ ^ (-(n : ℤ))) d), false)
    rw [ih, M.facePerm_medialMap_inv_false, inv_inv]

private theorem facePerm_medialMap_zpow_true (z : ℤ) (d : M.D) :
    (M.medialMap.facePerm ^ z) ((d, true) : M.medialMap.D) = ((M.facePerm⁻¹ ^ z) d, true) := by
  induction z using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add, zpow_one, zpow_add, zpow_one]
    change M.medialMap.facePerm ((M.medialMap.facePerm ^ (n : ℤ)) ((d, true) : M.medialMap.D)) =
      (M.facePerm⁻¹ ((M.facePerm⁻¹ ^ (n : ℤ)) d), true)
    rw [ih, M.facePerm_medialMap_true_eq_facePerm_inv]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
      zpow_add, zpow_neg_one]
    change M.medialMap.facePerm⁻¹
        ((M.medialMap.facePerm ^ (-(n : ℤ))) ((d, true) : M.medialMap.D)) =
      ((M.facePerm⁻¹)⁻¹ ((M.facePerm⁻¹ ^ (-(n : ℤ))) d), true)
    rw [ih, M.facePerm_medialMap_inv_true, inv_inv]

private theorem facePerm_medialMap_sameCycle_snd {M : PaperLib.RibbonGraph.{u}} {p q :
  M.medialMap.D}
    (h : M.medialMap.facePerm.SameCycle p q) : p.2 = q.2 := by
  obtain ⟨z, hz⟩ := h
  rw [← hz]
  rcases p with ⟨d, b⟩
  cases b
  · rw [M.facePerm_medialMap_zpow_false z d]
  · rw [M.facePerm_medialMap_zpow_true z d]

private theorem facePerm_medialMap_sameCycle_false {M : PaperLib.RibbonGraph.{u}} {d₁ d₂ : M.D} :
    M.medialMap.facePerm.SameCycle ((d₁, false) : M.medialMap.D) (d₂, false) ↔
      M.rot.SameCycle d₁ d₂ := by
  rw [← Equiv.Perm.sameCycle_inv (f := M.rot)]
  constructor
  · rintro ⟨z, hz⟩
    rw [M.facePerm_medialMap_zpow_false z d₁] at hz
    exact ⟨z, congrArg Prod.fst hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [M.facePerm_medialMap_zpow_false z d₁, hz]⟩

private theorem facePerm_medialMap_sameCycle_true {M : PaperLib.RibbonGraph.{u}} {d₁ d₂ : M.D} :
    M.medialMap.facePerm.SameCycle ((d₁, true) : M.medialMap.D) (d₂, true) ↔
      M.facePerm.SameCycle d₁ d₂ := by
  rw [← Equiv.Perm.sameCycle_inv (f := M.facePerm)]
  constructor
  · rintro ⟨z, hz⟩
    rw [M.facePerm_medialMap_zpow_true z d₁] at hz
    exact ⟨z, congrArg Prod.fst hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [M.facePerm_medialMap_zpow_true z d₁, hz]⟩

/-- Checkerboard face bijection `M.Vertex ⊕ M.Face ≃ M.medialMap.Face`: `Sum.inl v` corresponds to
the vertex-face on `false`-darts around `v`, and `Sum.inr f` corresponds to the face-face on
`true`-darts around `f`. -/
def medialFaceEquiv : M.Vertex ⊕ M.Face ≃ M.medialMap.Face where
  toFun := Sum.elim
    (Quotient.lift (fun d : M.D ↦ M.medialMap.faceOf (d, false)) fun _ _ h ↦
      Quotient.sound (facePerm_medialMap_sameCycle_false.mpr h))
    (Quotient.lift (fun d : M.D ↦ M.medialMap.faceOf (d, true)) fun _ _ h ↦
      Quotient.sound (facePerm_medialMap_sameCycle_true.mpr h))
  invFun := Quotient.lift
    (fun p : M.medialMap.D ↦ if p.2 then Sum.inr (M.faceOf p.1) else Sum.inl (M.vertexOf p.1))
    fun ⟨d₁, b₁⟩ ⟨d₂, b₂⟩ h ↦ by
      have hb : b₁ = b₂ := facePerm_medialMap_sameCycle_snd h
      subst hb
      cases b₁
      · exact congrArg Sum.inl (Quotient.sound (facePerm_medialMap_sameCycle_false.mp h))
      · exact congrArg Sum.inr (Quotient.sound (facePerm_medialMap_sameCycle_true.mp h))
  left_inv x := by
    rcases x with v | f
    · obtain ⟨d, rfl⟩ := M.vertexOf_surjective v; rfl
    · obtain ⟨d, rfl⟩ := M.faceOf_surjective f; rfl
  right_inv q := by
    obtain ⟨⟨d, b⟩, rfl⟩ := M.medialMap.faceOf_surjective q
    cases b <;> rfl

@[simp]
theorem medialFaceEquiv_inl_vertexOf (d : M.D) :
    M.medialFaceEquiv (Sum.inl (M.vertexOf d)) = M.medialMap.faceOf (d, false) := (rfl)

@[simp]
theorem medialFaceEquiv_inr_faceOf (d : M.D) :
    M.medialFaceEquiv (Sum.inr (M.faceOf d)) = M.medialMap.faceOf (d, true) := (rfl)

@[simp]
theorem medialFaceEquiv_symm_faceOf_false (d : M.D) :
    M.medialFaceEquiv.symm (M.medialMap.faceOf (d, false)) = Sum.inl (M.vertexOf d) := (rfl)

@[simp]
theorem medialFaceEquiv_symm_faceOf_true (d : M.D) :
    M.medialFaceEquiv.symm (M.medialMap.faceOf (d, true)) = Sum.inr (M.faceOf d) := (rfl)

/-- Every vertex-face of `M.medialMap` has the same degree as the corresponding vertex of `M`. -/
@[simp]
theorem faceDegree_medialMap_inl (v : M.Vertex) :
    M.medialMap.faceDegree (M.medialFaceEquiv (Sum.inl v)) = M.vertexDegree v := by
  obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
  rw [M.medialMap.faceDegree_def, M.vertexDegree_def, medialFaceEquiv_inl_vertexOf]
  refine (Finset.card_bij (fun (x : M.D) _ ↦ ((x, false) : M.medialMap.D)) ?_ ?_ ?_).symm
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (M.medialMap.faceOf_eq_faceOf_iff (d := (x, false)) (d' := (d, false))).mpr
      (facePerm_medialMap_sameCycle_false.mpr (M.vertexOf_eq_vertexOf_iff.mp
        (Finset.mem_filter.mp hx).2))
  · intro _ _ _ _ h
    exact congrArg Prod.fst h
  · intro ⟨x, b⟩ hx
    have hsc := (M.medialMap.faceOf_eq_faceOf_iff (d := (x, b)) (d' := (d, false))).mp
      (Finset.mem_filter.mp hx).2
    have hb : b = false := facePerm_medialMap_sameCycle_snd hsc
    subst hb
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact M.vertexOf_eq_vertexOf_iff.mpr (facePerm_medialMap_sameCycle_false.mp hsc)

/-- Every face-face of `M.medialMap` has the same degree as the corresponding face of `M`. -/
@[simp]
theorem faceDegree_medialMap_inr (f : M.Face) :
    M.medialMap.faceDegree (M.medialFaceEquiv (Sum.inr f)) = M.faceDegree f := by
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  rw [M.medialMap.faceDegree_def, M.faceDegree_def, medialFaceEquiv_inr_faceOf]
  refine (Finset.card_bij (fun (x : M.D) _ ↦ ((x, true) : M.medialMap.D)) ?_ ?_ ?_).symm
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (M.medialMap.faceOf_eq_faceOf_iff (d := (x, true)) (d' := (d, true))).mpr
      (facePerm_medialMap_sameCycle_true.mpr (M.faceOf_eq_faceOf_iff.mp
        (Finset.mem_filter.mp hx).2))
  · intro _ _ _ _ h
    exact congrArg Prod.fst h
  · intro ⟨x, b⟩ hx
    have hsc := (M.medialMap.faceOf_eq_faceOf_iff (d := (x, b)) (d' := (d, true))).mp
      (Finset.mem_filter.mp hx).2
    have hb : b = true := facePerm_medialMap_sameCycle_snd hsc
    subst hb
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact M.faceOf_eq_faceOf_iff.mpr (facePerm_medialMap_sameCycle_true.mp hsc)

/-- The medial ribbon graph has `M.vertexCount + M.faceCount` faces. -/
theorem faceCount_medialMap : M.medialMap.faceCount = M.vertexCount + M.faceCount := by
  rw [M.medialMap.faceCount_def, M.vertexCount_def, M.faceCount_def,
    ← Fintype.card_sum, Fintype.card_congr M.medialFaceEquiv]

/-- Every medial ribbon graph is face-bipartite (checkerboard 2-colorable). -/
theorem isFaceBipartite_medialMap : M.medialMap.IsFaceBipartite := by
  rw [M.medialMap.isFaceBipartite_iff]
  refine ⟨fun q ↦ Sum.elim (fun _ ↦ false) (fun _ ↦ true) (M.medialFaceEquiv.symm q), ?_⟩
  rintro ⟨d, b⟩
  cases b <;> simp

end MedialCells

/-! ### 3. Topological invariants, duality isomorphism, and `SphericalGraph.medial` -/

section MedialInvariants

variable (M : PaperLib.RibbonGraph.{u})

/-- The medial construction preserves Euler characteristic. -/
@[simp]
theorem eulerChar_medialMap : M.medialMap.eulerChar = M.eulerChar := by
  rw [M.medialMap.eulerChar_def, M.eulerChar_def, M.vertexCount_medialMap,
    M.edgeCount_medialMap_eq_two_mul, M.faceCount_medialMap]
  omega

private theorem isConnected_of_medialMap (hM : M.medialMap.IsConnected) : M.IsConnected := by
  rw [M.medialMap.isConnected_iff, M.isConnected_iff] at *
  rcases hM with ⟨⟨⟨d₀, _⟩⟩, hpre⟩
  refine ⟨⟨d₀⟩, ⟨fun d₁ d₂ ↦ ?_⟩⟩
  obtain ⟨⟨g, hg⟩, hgd⟩ := hpre.exists_smul_eq ((d₁, false) : M.medialMap.D) (d₂, false)
  have hlift : ∀ τ ∈ M.medialMap.monodromyGroup,
      ∀ (d : M.D) (b : Bool), ∃ m ∈ M.monodromyGroup, (τ (d, b)).1 = m d := by
    intro τ hτ
    rw [M.medialMap.monodromyGroup_def] at hτ
    induction hτ using Subgroup.closure_induction with
    | mem σ hσ =>
      rcases hσ with rfl | rfl
      · intro d b
        cases b
        · exact ⟨1, one_mem _, rfl⟩
        · exact ⟨M.edgeRev, M.edgeRev_mem_monodromyGroup, rfl⟩
      · intro d b
        cases b
        · exact ⟨M.rot⁻¹, inv_mem M.rot_mem_monodromyGroup, rfl⟩
        · exact ⟨M.rot, M.rot_mem_monodromyGroup, rfl⟩
    | one => intro d b; exact ⟨1, one_mem _, rfl⟩
    | mul σ₁ σ₂ _ _ h₁ h₂ =>
      intro d b
      obtain ⟨m₂, hm₂, h2⟩ := h₂ d b
      obtain ⟨m₁, hm₁, h1⟩ := h₁ (σ₂ (d, b)).1 (σ₂ (d, b)).2
      refine ⟨m₁ * m₂, mul_mem hm₁ hm₂, ?_⟩
      change (σ₁ (σ₂ (d, b))).1 = m₁ (m₂ d)
      rw [← h2]
      exact h1
    | inv σ _ ih =>
      intro d b
      let p : M.medialMap.D := σ⁻¹ (d, b)
      obtain ⟨m, hm, hm_eq⟩ := ih p.1 p.2
      have hinv : σ (p.1, p.2) = (d, b) := σ.apply_symm_apply (d, b)
      rw [hinv] at hm_eq
      refine ⟨m⁻¹, inv_mem hm, ?_⟩
      change p.1 = m⁻¹ d
      dsimp only at hm_eq
      rw [hm_eq, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  obtain ⟨m, hm, hm_eq⟩ := hlift g hg d₁ false
  have hfst : g (d₁, false) = (d₂, false) := hgd
  exact ⟨⟨m, hm⟩, by
    change m d₁ = d₂
    rw [← hm_eq, hfst]⟩

private theorem medialMap_isConnected_of (hM : M.IsConnected) : M.medialMap.IsConnected := by
  rw [M.isConnected_iff, M.medialMap.isConnected_iff] at *
  rcases hM with ⟨⟨d₀⟩, hpre⟩
  refine ⟨⟨(d₀, false)⟩, ⟨fun ⟨d₁, b₁⟩ ⟨d₂, b₂⟩ ↦ ?_⟩⟩
  let H : Subgroup (Equiv.Perm M.medialMap.D) := M.medialMap.monodromyGroup
  have hrot : M.medialMap.rot ∈ H := M.medialMap.rot_mem_monodromyGroup
  have hfpInv : M.medialMap.facePerm⁻¹ ∈ H := inv_mem M.medialMap.facePerm_mem_monodromyGroup
  have hrot2 : M.medialMap.rot ^ 2 ∈ H := pow_mem hrot 2
  have hlift : ∀ τ ∈ M.monodromyGroup,
      ∃ g : H, ∀ x : M.D, (g : Equiv.Perm M.medialMap.D) (x, false) = (τ x, false) := by
    intro τ hτ
    rw [M.monodromyGroup_def] at hτ
    induction hτ using Subgroup.closure_induction with
    | mem σ hσ =>
      rcases hσ with rfl | rfl
      · exact ⟨⟨M.medialMap.facePerm⁻¹, hfpInv⟩, fun x ↦ by
          change (M.medialEdgeRev * M.medialRot) (x, false) = (M.rot x, false)
          rfl⟩
      · exact ⟨⟨M.medialMap.rot ^ 2, hrot2⟩, fun x ↦ by
          change (M.medialRot ^ 2) (x, false) = (M.edgeRev x, false)
          simp⟩
    | one => exact ⟨1, fun _ ↦ rfl⟩
    | mul σ₁ σ₂ _ _ h₁ h₂ =>
      obtain ⟨g₁, hg₁⟩ := h₁
      obtain ⟨g₂, hg₂⟩ := h₂
      exact ⟨g₁ * g₂, fun x ↦ by
        change g₁.1 (g₂.1 (x, false)) = (σ₁ (σ₂ x), false)
        rw [hg₂, hg₁]⟩
    | inv σ _ ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨g⁻¹, fun x ↦ ?_⟩
      have h1 := hg (σ⁻¹ x)
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
      change g.1⁻¹ (x, false) = (σ⁻¹ x, false)
      rw [← h1]
      exact g.1.symm_apply_apply (σ⁻¹ x, false)
  have htoFalse : ∀ (d : M.D) (b : Bool),
      ∃ g : H, (g : Equiv.Perm M.medialMap.D) (d, b) = (d, false) := fun d b ↦ by
    cases b
    · exact ⟨1, rfl⟩
    · exact ⟨⟨M.medialMap.rot⁻¹, inv_mem hrot⟩, rfl⟩
  obtain ⟨⟨m, hm⟩, hmd⟩ := hpre.exists_smul_eq d₁ d₂
  obtain ⟨gm, hgm⟩ := hlift m hm
  obtain ⟨g₁, hg₁⟩ := htoFalse d₁ b₁
  obtain ⟨g₂, hg₂⟩ := htoFalse d₂ b₂
  refine ⟨g₂⁻¹ * gm * g₁, ?_⟩
  change g₂.1⁻¹ (gm.1 (g₁.1 (d₁, b₁))) = (d₂, b₂)
  rw [hg₁, hgm]
  have hmd' : m d₁ = d₂ := hmd
  rw [hmd', ← hg₂]
  exact g₂.1.symm_apply_apply (d₂, b₂)

/-- The medial ribbon graph `M.medialMap` is connected iff `M` is connected. -/
@[simp]
theorem isConnected_medialMap_iff : M.medialMap.IsConnected ↔ M.IsConnected :=
  ⟨M.isConnected_of_medialMap, M.medialMap_isConnected_of⟩

/-- The medial construction preserves combinatorial genus. -/
@[simp]
theorem genus_medialMap : M.medialMap.genus = M.genus := by
  rw [M.medialMap.genus_def, M.genus_def, M.eulerChar_medialMap]

/-- The medial ribbon graph `M.medialMap` is planar iff `M` is planar. -/
@[simp]
theorem isPlanar_medialMap_iff : M.medialMap.IsPlanar ↔ M.IsPlanar := by
  rw [M.medialMap.isPlanar_iff, M.isPlanar_iff, M.isConnected_medialMap_iff, M.genus_medialMap]

/-- The medial ribbon graph `M.medialMap` is toroidal iff `M` is toroidal. -/
@[simp]
theorem isToroidal_medialMap_iff : M.medialMap.IsToroidal ↔ M.IsToroidal := by
  rw [M.medialMap.isToroidal_iff, M.isToroidal_iff, M.isConnected_medialMap_iff,
    M.eulerChar_medialMap]

/-- Functoriality of `medial` on oriented ribbon-graph isomorphisms. -/
def Iso.medial {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) : M.medialMap.Iso N.medialMap where
  dart := Equiv.prodCongr f.dart (Equiv.refl Bool)
  map_rot := by
    rintro ⟨d, b⟩
    cases b
    · rfl
    · change (f.dart (M.edgeRev d), false) = (N.edgeRev (f.dart d), false)
      rw [f.map_edgeRev]
  map_edgeRev := by
    rintro ⟨d, b⟩
    cases b
    · change (f.dart (M.rot⁻¹ d), true) = (N.rot⁻¹ (f.dart d), true)
      congr 1
      apply N.rot.injective
      rw [← f.map_rot]
      simp
    · change (f.dart (M.rot d), false) = (N.rot (f.dart d), false)
      rw [f.map_rot]

@[simp]
theorem Iso.medial_dart_apply {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) (p : M.D × Bool) :
    f.medial.dart p = (f.dart p.1, p.2) := (rfl)

/-- Orientation reversal commutes with the medial construction up to canonical isomorphism
`(d, b) ↦ (d, !b)`. -/
def medialMirrorIso :
    (PaperLib.RibbonGraph.mirror M).medialMap.Iso (PaperLib.RibbonGraph.mirror M.medialMap) where
  dart := Equiv.prodCongr (Equiv.refl M.D) (Equiv.swap false true)
  map_rot := by
    rintro ⟨d, b⟩
    cases b <;> rfl
  map_edgeRev := by
    rintro ⟨d, b⟩
    cases b <;> rfl

@[simp]
theorem medialMirrorIso_dart_apply (p : M.D × Bool) :
    M.medialMirrorIso.dart p = (p.1, !p.2) := by
  rcases p with ⟨d, b⟩
  cases b <;> rfl

/-- Unoriented isomorphism is preserved by the medial construction. -/
theorem AreUnorientedIso.medial {M N : PaperLib.RibbonGraph.{u}} (h : M.AreUnorientedIso N) :
    M.medialMap.AreUnorientedIso N.medialMap := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact Or.inl ⟨f.medial⟩
  · exact Or.inr ⟨f.medial.trans N.medialMirrorIso⟩

/-- **Duality invariance of the medial map.** The medial ribbon graph of the Poincaré dual
`M.dual.medialMap` is canonically isomorphic to `M.medialMap` via `M.medialRot`. -/
def medialDualIso : M.dual.medialMap.Iso M.medialMap where
  dart := M.medialRot
  map_rot := by
    rintro ⟨d, b⟩
    cases b <;> rfl
  map_edgeRev := by
    rintro ⟨d, b⟩
    let d' : M.D := d
    cases b
    · change M.medialRot (M.dual.rot⁻¹ d', true) = M.medialEdgeRev (d', true)
      have hrot : M.dual.rot⁻¹ d' = M.edgeRev (M.rot d') := by
        change M.facePerm⁻¹ d' = M.edgeRev (M.rot d')
        rw [M.facePerm_def, inv_inv, Equiv.Perm.mul_apply]
      rw [hrot, M.medialRot_true, M.edgeRev_apply_apply, M.medialEdgeRev_true]
    · change M.medialRot (M.dual.rot d', false) = M.medialEdgeRev (M.edgeRev d', false)
      have hrot : M.dual.rot d' = M.rot⁻¹ (M.edgeRev d') := by
        change M.facePerm d' = M.rot⁻¹ (M.edgeRev d')
        rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
      rw [hrot, M.medialRot_false, M.medialEdgeRev_false]

@[simp]
theorem medialDualIso_dart_apply (p : M.D × Bool) :
    M.medialDualIso.dart p = M.medialRot p := (rfl)

end MedialInvariants

end PaperLib.RibbonGraph

namespace CombinatorialMap.SphericalGraph

open TauCeti

/-- Lift of the medial ribbon graph construction to spherical graphs. -/
def medial (S : SphericalGraph.{u}) : SphericalGraph.{u} where
  map := S.map.medialMap
  isPlanar := S.map.isPlanar_medialMap_iff.mpr S.isPlanar

@[simp]
theorem medial_map (S : SphericalGraph.{u}) : S.medial.map = S.map.medialMap := (rfl)

/-- Unoriented isomorphism of spherical graphs is preserved by `medial`. -/
theorem Iso.medial {S₁ S₂ : SphericalGraph.{u}} (h : S₁.Iso S₂) : S₁.medial.Iso S₂.medial :=
  PaperLib.RibbonGraph.AreUnorientedIso.medial h

/-- The medial map of the Poincaré dual spherical graph is isomorphic to the medial map. -/
theorem dual_medial_iso (S : SphericalGraph.{u}) : S.dual.medial.Iso S.medial :=
  Or.inl ⟨S.map.medialDualIso⟩

end CombinatorialMap.SphericalGraph

/-! ### 4. Canonical medial orientation `DM(M)`, 2-in/2-out, balanced cuts, and faces -/

namespace PaperLib.RibbonGraph
open TauCeti PaperLib

section MedialOrientation

variable (M : PaperLib.RibbonGraph.{u})

/-- The canonical medial digraph orientation `DM(M)` on `M.medialMap`, selecting the `false`-darts
`(d, false)`. -/
def medialOrientation : Set M.medialMap.D :=
  {p : M.medialMap.D | p.2 = false}

/-- Definitional characterization of `PaperLib.RibbonGraph.medialOrientation`. -/
theorem medialOrientation_def :
    M.medialOrientation = {p : M.medialMap.D | p.2 = false} := (rfl)

@[simp, grind =]
theorem mem_medialOrientation_iff (p : M.medialMap.D) :
    p ∈ M.medialOrientation ↔ p.2 = false := Iff.rfl

instance instDecidableMemMedialOrientation (p : M.medialMap.D) :
    Decidable (p ∈ M.medialOrientation) :=
  decidable_of_iff (p.2 = false) (M.mem_medialOrientation_iff p).symm

/-- `M.medialOrientation` is a valid `SerreGraph` orientation of `M.medialMap.toSerreGraph`. -/
theorem isOrientation_medialOrientation :
    M.medialMap.toSerreGraph.IsOrientation M.medialOrientation := by
  refine (TauCeti.SerreGraph.isOrientation_iff (Γ := M.medialMap.toSerreGraph)
    M.medialOrientation).mpr fun (p : M.medialMap.D) ↦ ?_
  change p ∈ M.medialOrientation ↔ M.medialMap.edgeRev p ∉ M.medialOrientation
  rcases p with ⟨d, b⟩
  cases b <;> rw [M.mem_medialOrientation_iff, M.mem_medialOrientation_iff] <;> simp

/-- Stepping around a medial vertex by `M.medialMap.rot` alternates membership in
`M.medialOrientation`. -/
@[simp]
theorem medialRot_mem_medialOrientation_iff (p : M.medialMap.D) :
    M.medialMap.rot p ∈ M.medialOrientation ↔ p ∉ M.medialOrientation := by
  rcases p with ⟨d, b⟩
  cases b <;> simp [M.mem_medialOrientation_iff]

/-- Edge reversal swaps membership in `M.medialOrientation`. -/
@[simp]
theorem mem_medialOrientation_edgeRev_iff (p : M.medialMap.D) :
    M.medialMap.edgeRev p ∈ M.medialOrientation ↔ p ∉ M.medialOrientation := by
  rcases p with ⟨d, b⟩
  cases b <;> simp [M.mem_medialOrientation_iff]

/-- Around any medial vertex `M.medialMap.vertexOf (d, false)`, the four cyclic darts alternate
in-orientation, out-of-orientation, in-orientation, out-of-orientation. -/
theorem alternating_medialRot_orientation (d : M.D) :
    (d, false) ∈ M.medialOrientation ∧
      M.medialMap.rot (d, false) ∉ M.medialOrientation ∧
      (M.medialMap.rot ^ 2) (d, false) ∈ M.medialOrientation ∧
      (M.medialMap.rot ^ 3) (d, false) ∉ M.medialOrientation := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [M.mem_medialOrientation_iff]
  · rw [sq, Equiv.Perm.mul_apply]
    simp [M.mem_medialOrientation_iff]
  · rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply, sq,
      Equiv.Perm.mul_apply]
    simp [M.mem_medialOrientation_iff]

/-- The two outgoing `medialOrientation`-darts at `M.medialMap.vertexOf (d, false)` are `(d, false)`
and `(M.edgeRev d, false)`. -/
theorem outDarts_medialMap_eq (d : M.D) :
    (Finset.univ.filter fun p : M.medialMap.D ↦
      M.medialMap.vertexOf p = M.medialMap.vertexOf (d, false) ∧ p ∈ M.medialOrientation) =
      {(d, false), (M.edgeRev d, false)} := by
  ext ⟨x, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, M.vertexOf_medialMap_eq_iff, M.mem_medialOrientation_iff]
  constructor
  · rintro ⟨hx, rfl⟩
    rcases M.edgeOf_eq_edgeOf_iff.mp hx with h | h <;> simp [h]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨M.edgeOf_edgeRev d, rfl⟩

/-- Every medial vertex has out-degree `2` in `DM(M)`. -/
theorem card_outDarts_medialMap (v : M.medialMap.Vertex) :
    (Finset.univ.filter fun p : M.medialMap.D ↦
      M.medialMap.vertexOf p = v ∧ p ∈ M.medialOrientation).card = 2 := by
  obtain ⟨⟨d, b⟩, rfl⟩ := M.medialMap.vertexOf_surjective v
  have hv : M.medialMap.vertexOf (d, b) = M.medialMap.vertexOf (d, false) := by cases b <;> simp
  rw [hv, M.outDarts_medialMap_eq d, Finset.card_pair]
  intro h
  exact M.edgeRev_ne d (congrArg Prod.fst h).symm

/-- The two incoming `medialOrientation`-darts at `M.medialMap.vertexOf (d, false)` are
`M.medialMap.edgeRev (d, true)` and `M.medialMap.edgeRev (M.edgeRev d, true)`. -/
theorem inDarts_medialMap_eq (d : M.D) :
    (Finset.univ.filter fun p : M.medialMap.D ↦
      M.medialMap.vertexOf (M.medialMap.edgeRev p) = M.medialMap.vertexOf (d, false) ∧
        p ∈ M.medialOrientation) =
      {M.medialMap.edgeRev (d, true), M.medialMap.edgeRev (M.edgeRev d, true)} := by
  ext ⟨x, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, M.mem_medialOrientation_iff]
  change (M.medialMap.vertexOf (M.medialMap.edgeRev (x, b)) = M.medialMap.vertexOf (d, false) ∧
      b = false) ↔
    (x, b) = (M.rot d, false) ∨ (x, b) = (M.rot (M.edgeRev d), false)
  rw [Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨hv, rfl⟩
    rw [M.medialMap_edgeRev_false, M.vertexOf_medialMap_eq_iff] at hv
    dsimp only at hv
    rcases M.edgeOf_eq_edgeOf_iff.mp hv with h | h
    · exact Or.inl ⟨by rw [← h]; simp, rfl⟩
    · exact Or.inr ⟨by rw [← h]; simp, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by simp, rfl⟩
    · exact ⟨by simp, rfl⟩

/-- Every medial vertex has in-degree `2` in `DM(M)`. -/
theorem card_inDarts_medialMap (v : M.medialMap.Vertex) :
    (Finset.univ.filter fun p : M.medialMap.D ↦
      M.medialMap.vertexOf (M.medialMap.edgeRev p) = v ∧ p ∈ M.medialOrientation).card = 2 := by
  obtain ⟨⟨d, b⟩, rfl⟩ := M.medialMap.vertexOf_surjective v
  have hv : M.medialMap.vertexOf (d, b) = M.medialMap.vertexOf (d, false) := by cases b <;> simp
  rw [hv, M.inDarts_medialMap_eq d, Finset.card_pair]
  intro h
  have h1 := congrArg Prod.fst h
  dsimp only at h1
  exact M.edgeRev_ne d (M.rot.injective h1).symm

/-- Number of `medialOrientation`-darts leaving vertex subset `A`. -/
def medialOutCutCount (A : Finset M.medialMap.Vertex) : ℕ :=
  (Finset.univ.filter fun p : M.medialMap.D ↦
    p ∈ M.medialOrientation ∧ M.medialMap.vertexOf p ∈ A ∧
      M.medialMap.vertexOf (M.medialMap.edgeRev p) ∉ A).card

/-- Definitional characterization of `PaperLib.RibbonGraph.medialOutCutCount`. -/
theorem medialOutCutCount_def (A : Finset M.medialMap.Vertex) :
    M.medialOutCutCount A = (Finset.univ.filter fun p : M.medialMap.D ↦
      p ∈ M.medialOrientation ∧ M.medialMap.vertexOf p ∈ A ∧
        M.medialMap.vertexOf (M.medialMap.edgeRev p) ∉ A).card := (rfl)

/-- Number of `medialOrientation`-darts entering vertex subset `A`. -/
def medialInCutCount (A : Finset M.medialMap.Vertex) : ℕ :=
  (Finset.univ.filter fun p : M.medialMap.D ↦
    p ∈ M.medialOrientation ∧ M.medialMap.vertexOf p ∉ A ∧
      M.medialMap.vertexOf (M.medialMap.edgeRev p) ∈ A).card

/-- Definitional characterization of `PaperLib.RibbonGraph.medialInCutCount`. -/
theorem medialInCutCount_def (A : Finset M.medialMap.Vertex) :
    M.medialInCutCount A = (Finset.univ.filter fun p : M.medialMap.D ↦
      p ∈ M.medialOrientation ∧ M.medialMap.vertexOf p ∉ A ∧
        M.medialMap.vertexOf (M.medialMap.edgeRev p) ∈ A).card := (rfl)

/-- Number of medial darts leaving `A` (in either orientation sense), equal to the cutset size
of `{A, Aᶜ}`. -/
def medialCutDartCount (A : Finset M.medialMap.Vertex) : ℕ :=
  (Finset.univ.filter fun p : M.medialMap.D ↦
    M.medialMap.vertexOf p ∈ A ∧ M.medialMap.vertexOf (M.medialMap.edgeRev p) ∉ A).card

/-- Definitional characterization of `PaperLib.RibbonGraph.medialCutDartCount`. -/
theorem medialCutDartCount_def (A : Finset M.medialMap.Vertex) :
    M.medialCutDartCount A = (Finset.univ.filter fun p : M.medialMap.D ↦
      M.medialMap.vertexOf p ∈ A ∧ M.medialMap.vertexOf (M.medialMap.edgeRev p) ∉ A).card := (rfl)

/-- **Eulerian balanced cut property.** For any subset `A` of medial vertices, the number of
`medialOrientation`-darts leaving `A` equals the number entering `A`. -/
theorem medialOutCutCount_eq_medialInCutCount (A : Finset M.medialMap.Vertex) :
    M.medialOutCutCount A = M.medialInCutCount A := by
  have houtSum :
      (Finset.univ.filter fun p : M.medialMap.D ↦
        p ∈ M.medialOrientation ∧ M.medialMap.vertexOf p ∈ A).card = 2 * A.card := by
    have hpart :
        (Finset.univ.filter fun p : M.medialMap.D ↦
          p ∈ M.medialOrientation ∧ M.medialMap.vertexOf p ∈ A) =
        A.biUnion fun v ↦ Finset.univ.filter fun p : M.medialMap.D ↦
          M.medialMap.vertexOf p = v ∧ p ∈ M.medialOrientation := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun ⟨ho, hv⟩ ↦ ⟨_, hv, rfl, ho⟩, fun ⟨_, hv, rfl, ho⟩ ↦ ⟨ho, hv⟩⟩
    rw [hpart, Finset.card_biUnion]
    · simp_rw [M.card_outDarts_medialMap, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro v _ w _ hvw
      exact Finset.disjoint_left.mpr fun p hv hw ↦ hvw
        ((Finset.mem_filter.mp hv).2.1.symm.trans (Finset.mem_filter.mp hw).2.1)
  have hinSum :
      (Finset.univ.filter fun p : M.medialMap.D ↦
        p ∈ M.medialOrientation ∧ M.medialMap.vertexOf (M.medialMap.edgeRev p) ∈ A).card =
      2 * A.card := by
    have hpart :
        (Finset.univ.filter fun p : M.medialMap.D ↦
          p ∈ M.medialOrientation ∧ M.medialMap.vertexOf (M.medialMap.edgeRev p) ∈ A) =
        A.biUnion fun v ↦ Finset.univ.filter fun p : M.medialMap.D ↦
          M.medialMap.vertexOf (M.medialMap.edgeRev p) = v ∧ p ∈ M.medialOrientation := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun ⟨ho, hv⟩ ↦ ⟨_, hv, rfl, ho⟩, fun ⟨_, hv, rfl, ho⟩ ↦ ⟨ho, hv⟩⟩
    rw [hpart, Finset.card_biUnion]
    · simp_rw [M.card_inDarts_medialMap, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro v _ w _ hvw
      exact Finset.disjoint_left.mpr fun p hv hw ↦ hvw
        ((Finset.mem_filter.mp hv).2.1.symm.trans (Finset.mem_filter.mp hw).2.1)
  have houtSplit :=
    Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun p : M.medialMap.D ↦
        p ∈ M.medialOrientation ∧ M.medialMap.vertexOf p ∈ A)
      (p := fun p : M.medialMap.D ↦ M.medialMap.vertexOf (M.medialMap.edgeRev p) ∈ A)
  have hinSplit :=
    Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun p : M.medialMap.D ↦
        p ∈ M.medialOrientation ∧ M.medialMap.vertexOf (M.medialMap.edgeRev p) ∈ A)
      (p := fun p : M.medialMap.D ↦ M.medialMap.vertexOf p ∈ A)
  have heqMid :
      {a ∈ Finset.univ.filter fun p : M.medialMap.D ↦
          p ∈ M.medialOrientation ∧ M.medialMap.vertexOf p ∈ A |
          M.medialMap.vertexOf (M.medialMap.edgeRev a) ∈ A}.card =
      {a ∈ Finset.univ.filter fun p : M.medialMap.D ↦
          p ∈ M.medialOrientation ∧ M.medialMap.vertexOf (M.medialMap.edgeRev p) ∈ A |
          M.medialMap.vertexOf a ∈ A}.card := by
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have houtCut :
      {a ∈ Finset.univ.filter fun p : M.medialMap.D ↦
          p ∈ M.medialOrientation ∧ M.medialMap.vertexOf p ∈ A |
          ¬ M.medialMap.vertexOf (M.medialMap.edgeRev a) ∈ A}.card =
      M.medialOutCutCount A := by
    rw [M.medialOutCutCount_def]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hinCut :
      {a ∈ Finset.univ.filter fun p : M.medialMap.D ↦
          p ∈ M.medialOrientation ∧ M.medialMap.vertexOf (M.medialMap.edgeRev p) ∈ A |
          ¬ M.medialMap.vertexOf a ∈ A}.card =
      M.medialInCutCount A := by
    rw [M.medialInCutCount_def]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [houtSum, houtCut] at houtSplit
  rw [hinSum, hinCut, ← heqMid] at hinSplit
  omega

/-- Twice the number of outgoing `medialOrientation`-darts across `A` equals
`medialCutDartCount A`. -/
theorem two_mul_medialOutCutCount_eq_medialCutDartCount (A : Finset M.medialMap.Vertex) :
    2 * M.medialOutCutCount A = M.medialCutDartCount A := by
  have hsplit :=
    Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun p : M.medialMap.D ↦
        M.medialMap.vertexOf p ∈ A ∧ M.medialMap.vertexOf (M.medialMap.edgeRev p) ∉ A)
      (p := fun p : M.medialMap.D ↦ p ∈ M.medialOrientation)
  have h1 :
      {a ∈ Finset.univ.filter fun p : M.medialMap.D ↦
          M.medialMap.vertexOf p ∈ A ∧ M.medialMap.vertexOf (M.medialMap.edgeRev p) ∉ A |
          a ∈ M.medialOrientation}.card = M.medialOutCutCount A := by
    rw [M.medialOutCutCount_def]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h2 :
      {a ∈ Finset.univ.filter fun p : M.medialMap.D ↦
          M.medialMap.vertexOf p ∈ A ∧ M.medialMap.vertexOf (M.medialMap.edgeRev p) ∉ A |
          ¬ a ∈ M.medialOrientation}.card = M.medialInCutCount A := by
    rw [M.medialInCutCount_def]
    refine Finset.card_bij (fun p _ ↦ M.medialMap.edgeRev p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(M.mem_medialOrientation_edgeRev_iff p).mpr hp.2, hp.1.2,
        by simpa only [M.medialMap.edgeRev_apply_apply] using hp.1.1⟩
    · intro _ _ _ _ h
      exact M.medialMap.edgeRev.injective h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨M.medialMap.edgeRev q, ?_, M.medialMap.edgeRev_apply_apply q⟩
      rw [M.medialMap.edgeRev_apply_apply, M.mem_medialOrientation_edgeRev_iff]
      exact ⟨⟨hq.2.2, hq.2.1⟩, fun hnot ↦ hnot hq.1⟩
  rw [h1, h2, ← M.medialOutCutCount_eq_medialInCutCount, ← M.medialCutDartCount_def] at hsplit
  omega

/-- Every cut across `A` in `M.medialMap` has even cardinality. -/
theorem even_medialCutDartCount (A : Finset M.medialMap.Vertex) :
    Even (M.medialCutDartCount A) :=
  ⟨M.medialOutCutCount A, by rw [← M.two_mul_medialOutCutCount_eq_medialCutDartCount]; ring⟩

/-- Two-part vertex partition of `M.medialMap` separating `A` from its complement. -/
def medialCutSetoid (A : Finset M.medialMap.Vertex) : Setoid M.medialMap.Vertex :=
  Setoid.ker fun v ↦ decide (v ∈ A)

instance instDecidableRelMedialCutSetoid (A : Finset M.medialMap.Vertex) :
    DecidableRel (M.medialCutSetoid A).r :=
  fun u v ↦ inferInstanceAs (Decidable (decide (u ∈ A) = decide (v ∈ A)))

@[simp]
theorem medialCutSetoid_iff (A : Finset M.medialMap.Vertex) (u v : M.medialMap.Vertex) :
    M.medialCutSetoid A u v ↔ (u ∈ A ↔ v ∈ A) := by
  change (decide (u ∈ A) = decide (v ∈ A)) ↔ (u ∈ A ↔ v ∈ A)
  simp

/-- `medialCutDartCount A` equals the cardinality of the two-part cutset `M.medialMap.cutFinset` for
the indicator partition `M.medialCutSetoid A`. -/
theorem medialCutDartCount_eq_card_cutFinset (A : Finset M.medialMap.Vertex) :
    M.medialCutDartCount A = (M.medialMap.cutFinset (M.medialCutSetoid A)).card := by
  rw [M.medialCutDartCount_def]
  refine Finset.card_bij (fun p _ ↦ M.medialMap.edgeOf p) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [M.medialMap.mem_cutFinset_iff]
    refine ⟨p, rfl, ?_⟩
    rw [M.medialCutSetoid_iff]
    exact fun hiff ↦ hp.2.2 (hiff.mp hp.2.1)
  · intro p hp q hq heq
    rw [Finset.mem_filter] at hp hq
    rcases M.medialMap.edgeOf_eq_edgeOf_iff.mp heq with rfl | hrev
    · rfl
    · exfalso
      have hp1 : M.medialMap.vertexOf (M.medialMap.edgeRev q) ∈ A := hrev ▸ hp.2.1
      exact hq.2.2 hp1
  · intro e he
    rw [M.medialMap.mem_cutFinset_iff] at he
    rcases he with ⟨p, rfl, hne⟩
    rw [M.medialCutSetoid_iff] at hne
    by_cases hsrc : M.medialMap.vertexOf p ∈ A
    · have htgt : M.medialMap.vertexOf (M.medialMap.edgeRev p) ∉ A := fun hmem ↦
        hne ⟨fun _ ↦ hmem, fun _ ↦ hsrc⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc, htgt⟩, rfl⟩
    · have htgt : M.medialMap.vertexOf (M.medialMap.edgeRev p) ∈ A := by
        by_contra hmem
        exact hne ⟨fun h ↦ False.elim (hsrc h), fun h ↦ False.elim (hmem h)⟩
      refine ⟨M.medialMap.edgeRev p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htgt, ?_⟩, ?_⟩
      · simpa only [M.medialMap.edgeRev_apply_apply] using hsrc
      · exact M.medialMap.edgeOf_edgeRev p

/-- Twice the number of outgoing `medialOrientation`-darts across `A` equals the cardinality of the
cutset `M.medialMap.cutFinset (M.medialCutSetoid A)`. -/
theorem two_mul_medialOutCutCount_eq_card_cutFinset (A : Finset M.medialMap.Vertex) :
    2 * M.medialOutCutCount A = (M.medialMap.cutFinset (M.medialCutSetoid A)).card :=
  (M.two_mul_medialOutCutCount_eq_medialCutDartCount A).trans
    (M.medialCutDartCount_eq_card_cutFinset A)

/-- Every two-part cutset `M.medialMap.cutFinset (M.medialCutSetoid A)` has even cardinality. -/
theorem even_card_cutFinset_medialMap (A : Finset M.medialMap.Vertex) :
    Even (M.medialMap.cutFinset (M.medialCutSetoid A)).card := by
  rw [← M.medialCutDartCount_eq_card_cutFinset]
  exact M.even_medialCutDartCount A

/-- Every dart on a vertex-face `M.medialMap.faceOf (d, false)` belongs to `M.medialOrientation`,
giving a directed cycle in `DM(M)` around `M.vertexOf d`. -/
theorem mem_medialOrientation_of_faceOf_false {d : M.D} {p : M.medialMap.D}
    (hp : M.medialMap.faceOf p = M.medialMap.faceOf (d, false)) : p ∈ M.medialOrientation := by
  have hb := facePerm_medialMap_sameCycle_snd
    ((M.medialMap.faceOf_eq_faceOf_iff (d := p) (d' := (d, false))).mp hp)
  exact (M.mem_medialOrientation_iff p).mpr hb

/-- Every dart on a face-face `M.medialMap.faceOf (d, true)` is outside `M.medialOrientation`. -/
theorem notMem_medialOrientation_of_faceOf_true {d : M.D} {p : M.medialMap.D}
    (hp : M.medialMap.faceOf p = M.medialMap.faceOf (d, true)) : p ∉ M.medialOrientation := by
  have hb := facePerm_medialMap_sameCycle_snd
    ((M.medialMap.faceOf_eq_faceOf_iff (d := p) (d' := (d, true))).mp hp)
  rw [M.mem_medialOrientation_iff, hb]
  simp

/-- Every dart on a face-face `M.medialMap.faceOf (d, true)` has its reverse dart in
`M.medialOrientation`, traversing the boundary of `M.faceOf d` in the opposite sense. -/
theorem edgeRev_mem_medialOrientation_of_faceOf_true {d : M.D} {p : M.medialMap.D}
    (hp : M.medialMap.faceOf p = M.medialMap.faceOf (d, true)) :
    M.medialMap.edgeRev p ∈ M.medialOrientation :=
  (M.mem_medialOrientation_edgeRev_iff p).mpr (M.notMem_medialOrientation_of_faceOf_true hp)

end MedialOrientation

/-! ### 5. Non-vacuity witnesses (`planarBouquet` and `torusBouquet`) -/

section MedialWitnesses

@[simp]
theorem vertexCount_medialMap_planarBouquet : planarBouquet.medialMap.vertexCount = 2 := by
  rw [planarBouquet.vertexCount_medialMap, edgeCount_planarBouquet]

@[simp]
theorem edgeCount_medialMap_planarBouquet : planarBouquet.medialMap.edgeCount = 4 := by
  rw [planarBouquet.edgeCount_medialMap, card_D_planarBouquet]

@[simp]
theorem faceCount_medialMap_planarBouquet : planarBouquet.medialMap.faceCount = 4 := by
  rw [planarBouquet.faceCount_medialMap, vertexCount_planarBouquet, faceCount_planarBouquet]

/-- The medial map of `planarBouquet` is planar (`V = 2, E = 4, F = 4`). -/
theorem isPlanar_medialMap_planarBouquet : planarBouquet.medialMap.IsPlanar :=
  planarBouquet.isPlanar_medialMap_iff.mpr isPlanar_planarBouquet

@[simp]
theorem vertexCount_medialMap_torusBouquet : torusBouquet.medialMap.vertexCount = 2 := by
  rw [torusBouquet.vertexCount_medialMap, edgeCount_torusBouquet]

@[simp]
theorem edgeCount_medialMap_torusBouquet : torusBouquet.medialMap.edgeCount = 4 := by
  rw [torusBouquet.edgeCount_medialMap, card_D_torusBouquet]

@[simp]
theorem faceCount_medialMap_torusBouquet : torusBouquet.medialMap.faceCount = 2 := by
  rw [torusBouquet.faceCount_medialMap, vertexCount_torusBouquet, faceCount_torusBouquet]

/-- The medial map of `torusBouquet` is not planar (`V = 2, E = 4, F = 2, χ = 0`). -/
theorem not_isPlanar_medialMap_torusBouquet : ¬ torusBouquet.medialMap.IsPlanar := by
  rw [torusBouquet.isPlanar_medialMap_iff]
  exact not_isPlanar_torusBouquet

/-- The medial map of `torusBouquet` is toroidal. -/
theorem isToroidal_medialMap_torusBouquet : torusBouquet.medialMap.IsToroidal := by
  rw [torusBouquet.isToroidal_medialMap_iff, torusBouquet.isToroidal_iff]
  exact ⟨isConnected_torusBouquet, eulerChar_torusBouquet⟩

end MedialWitnesses

end PaperLib.RibbonGraph
