module

public import PaperLib.AlgebraicGeometry.Moduli.StableCurve
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Enhanced Level Graphs, Global Residue Conditions, Level Consolidation, and Prong-Matching Groups

Multi-scale enhanced level graphs on `TauCeti.DualGraph`: vertical/horizontal partitions, canonical
degree balancing, the global order-genus law, twisted residues with $\mathfrak{R}$-global residue
conditions, monotone level consolidation to at most three levels, and prong-matching, level
rotation, twist, simple twist, and ghost automorphism groups with boundary degree formulas.

## Main declarations

* `TauCeti.DualGraph.halfEdgesAt`, `TauCeti.DualGraph.EnhancedLevelGraph`, `level`, `codimension`,
  `halfEdgeOrder`, `sum_ord_eq_two_mul_arithmeticGenus_sub_two`, `transportIso`.
* `TauCeti.DualGraph.TwistedResidue`, `IsClosedUpperCut`, `TwistedResidue.SatisfiesGRC`,
  `legRes_eq_zero_of_numPassages_eq_zero`, `unmarkedTopEllipticTail_enhancement_and_order`,
  `halfEdgeRes_eq_zero_of_unmarkedTopTail`, `exists_twistedResidue_satisfiesGRC_and_not_singleton`.
* `IsPurelyVertical`, `consolidate`, `consolidateGraph`, `consolidateContracted`,
  `consolidateThreeLevel`, `consolidateThreeLevel_genus_of_depth_eq`, `consolidateTopTwoLevel`,
  `consolidateBottomTwoLevel`.
* `ProngGroup`, `prongProduct`, `levelLcm`, `levelRotationHom`, `twistGroup`, `simpleTwistGroup`,
  `GhostAutGroup`, `ProngEquivClass`, `LevelGraphAut`, `openProjDegree`, `openCoverDegree`,
  `HasNoLongEdges`, `HasNoLongEdges.subsingleton_ghostAutGroup`,
  `HasNoLongEdges.openProjDegree_eq_prod`,
  `openProjDegree_div_openCoverDegree_of_numPassages_eq_one`, `longEdgeThreeLevel`,
  `card_ghostAutGroup_longEdgeThreeLevel`.
-/

@[expose] public section
namespace TauCeti.DualGraph
open Finset Function
universe u u' v w

section EnhancedLevelGraphCore
variable {ι : Type v}
/-- The finite set of half-edges `(e, i)` of `G` attached to a vertex `v : G.Vertex`. -/
def halfEdgesAt (G : DualGraph.{u, v} ι) (v : G.Vertex) : Finset (G.Edge × Fin 2) :=
  Finset.univ.filter fun h ↦ G.endpoint h.1 h.2 = v

lemma halfEdgesAt_def (G : DualGraph.{u, v} ι) (v : G.Vertex) :
    G.halfEdgesAt v = Finset.univ.filter (fun h ↦ G.endpoint h.1 h.2 = v) := rfl

@[simp, grind =] theorem mem_halfEdgesAt_iff {G : DualGraph.{u, v} ι} {v : G.Vertex}
    {h : G.Edge × Fin 2} : h ∈ G.halfEdgesAt v ↔ G.endpoint h.1 h.2 = v := by simp [halfEdgesAt_def]

@[simp, grind =] theorem card_halfEdgesAt (G : DualGraph.{u, v} ι) (v : G.Vertex) :
    (G.halfEdgesAt v).card = G.valence v := by rw [halfEdgesAt_def, valence_def]

/-- An **enhanced level graph** on `G` with marking orders `ord : ι → ℤ`. -/
structure EnhancedLevelGraph [Fintype ι] (G : DualGraph.{u, v} ι) (ord : ι → ℤ) where
  /-- Number `L` of level passages strictly below the top level `0`. -/
  numPassages : ℕ
  /-- Depth `d(v) ∈ {0, ..., L}` of each vertex (`0` top, `L` bottom). -/
  depth : G.Vertex → Fin (numPassages + 1)
  /-- Every depth `0, ..., L` is attained by at least one vertex. -/
  surjective_depth : Function.Surjective depth
  /-- Positive integer enhancement `κ_e` on vertical edges and `0` on horizontal edges. -/
  enhancement : G.Edge → ℕ
  /-- Every vertical edge has enhancement at least `1`. -/
  enhancement_pos_of_ne (e : G.Edge) :
    depth (G.endpoint e 0) ≠ depth (G.endpoint e 1) → 1 ≤ enhancement e
  /-- Every horizontal edge has enhancement `0`. -/
  enhancement_eq_zero_of_eq (e : G.Edge) :
    depth (G.endpoint e 0) = depth (G.endpoint e 1) → enhancement e = 0
  /-- Canonical degree balancing at every vertex `v : G.Vertex`. -/
  vertexCanonicalBalance (v : G.Vertex) :
    2 * (G.genus v : ℤ) - 2 = (∑ a ∈ Finset.univ.filter (G.marking · = v), ord a) +
      ∑ h ∈ G.halfEdgesAt v,
        if depth (G.endpoint h.1 h.2) < depth (G.endpoint h.1 h.2.rev) then
          (enhancement h.1 : ℤ) - 1
        else if depth (G.endpoint h.1 h.2.rev) < depth (G.endpoint h.1 h.2) then
          -((enhancement h.1 : ℤ) + 1) else -1

namespace EnhancedLevelGraph
variable [Fintype ι] {G : DualGraph.{u, v} ι} {ord : ι → ℤ}
/-- The nonpositive integer **level** `ℓ(v) = -depth(v) ∈ {-L, ..., 0}` of a vertex `v`. -/
def level (Γ : EnhancedLevelGraph G ord) (v : G.Vertex) : ℤ := -(Γ.depth v : ℤ)

lemma level_def (Γ : EnhancedLevelGraph G ord) (v : G.Vertex) : Γ.level v = -(Γ.depth v : ℤ) := rfl

/-- Every vertex level `Γ.level v` lies in the integer interval `[-(Γ.numPassages : ℤ), 0]`. -/
theorem level_mem_range (Γ : EnhancedLevelGraph G ord) (v : G.Vertex) :
    -(Γ.numPassages : ℤ) ≤ Γ.level v ∧ Γ.level v ≤ 0 := by
  have := Nat.le_of_lt_succ (Γ.depth v).2; rw [level_def]; omega

/-- Surjectivity of `Γ.level` onto the integer interval `[-(Γ.numPassages : ℤ), 0]`. -/
theorem surjective_level (Γ : EnhancedLevelGraph G ord) {z : ℤ} (hlo : -(Γ.numPassages : ℤ) ≤ z)
    (hhi : z ≤ 0) : ∃ v : G.Vertex, Γ.level v = z := by
  obtain ⟨v, hv⟩ := Γ.surjective_depth ⟨(-z).toNat, by omega⟩
  exact ⟨v, by rw [level_def, hv]; change -(((-z).toNat : ℕ) : ℤ) = z; omega⟩

/-- An edge `e` is **vertical** if its two endpoints lie at distinct depths. -/
def IsVerticalEdge (Γ : EnhancedLevelGraph G ord) (e : G.Edge) : Prop :=
  Γ.depth (G.endpoint e 0) ≠ Γ.depth (G.endpoint e 1)

lemma isVerticalEdge_def (Γ : EnhancedLevelGraph G ord) (e : G.Edge) :
    Γ.IsVerticalEdge e = (Γ.depth (G.endpoint e 0) ≠ Γ.depth (G.endpoint e 1)) := rfl

@[simp, grind =] theorem isVerticalEdge_iff {Γ : EnhancedLevelGraph G ord} {e : G.Edge} :
    Γ.IsVerticalEdge e ↔ Γ.depth (G.endpoint e 0) ≠ Γ.depth (G.endpoint e 1) := Iff.rfl

/-- Decidability of `Γ.IsVerticalEdge`. -/
instance instDecidablePredIsVerticalEdge (Γ : EnhancedLevelGraph G ord) :
    DecidablePred Γ.IsVerticalEdge := fun _ ↦ inferInstanceAs (Decidable (_ ≠ _))

/-- An edge `e` is **horizontal** if its two endpoints lie at the same depth. -/
def IsHorizontalEdge (Γ : EnhancedLevelGraph G ord) (e : G.Edge) : Prop :=
  Γ.depth (G.endpoint e 0) = Γ.depth (G.endpoint e 1)

lemma isHorizontalEdge_def (Γ : EnhancedLevelGraph G ord) (e : G.Edge) :
    Γ.IsHorizontalEdge e = (Γ.depth (G.endpoint e 0) = Γ.depth (G.endpoint e 1)) := rfl

@[simp, grind =] theorem isHorizontalEdge_iff {Γ : EnhancedLevelGraph G ord} {e : G.Edge} :
    Γ.IsHorizontalEdge e ↔ Γ.depth (G.endpoint e 0) = Γ.depth (G.endpoint e 1) := Iff.rfl

/-- Decidability of `Γ.IsHorizontalEdge`. -/
instance instDecidablePredIsHorizontalEdge (Γ : EnhancedLevelGraph G ord) :
    DecidablePred Γ.IsHorizontalEdge := fun _ ↦ inferInstanceAs (Decidable (_ = _))

/-- An edge is non-vertical if and only if it is horizontal. -/
theorem not_isVerticalEdge_iff_isHorizontalEdge {Γ : EnhancedLevelGraph G ord}
    {e : G.Edge} : ¬ Γ.IsVerticalEdge e ↔ Γ.IsHorizontalEdge e := not_not

/-- An edge is vertical if and only if its enhancement is at least `1`. -/
theorem isVerticalEdge_iff_one_le_enhancement {Γ : EnhancedLevelGraph G ord} {e : G.Edge} :
    Γ.IsVerticalEdge e ↔ 1 ≤ Γ.enhancement e :=
  ⟨Γ.enhancement_pos_of_ne e, fun _ hEq ↦ by have := Γ.enhancement_eq_zero_of_eq e hEq; omega⟩

/-- An edge is horizontal if and only if its enhancement equals `0`. -/
theorem isHorizontalEdge_iff_enhancement_eq_zero {Γ : EnhancedLevelGraph G ord} {e : G.Edge} :
    Γ.IsHorizontalEdge e ↔ Γ.enhancement e = 0 :=
  ⟨Γ.enhancement_eq_zero_of_eq e, fun _ ↦ by_contra fun hne ↦ by
    have := Γ.enhancement_pos_of_ne e hne; omega⟩

/-- Every loop edge of `G` is horizontal in `Γ`. -/
theorem isHorizontalEdge_of_isLoop {Γ : EnhancedLevelGraph G ord} {e : G.Edge}
    (hloop : G.IsLoop e) : Γ.IsHorizontalEdge e := by rw [isHorizontalEdge_iff, isLoop_iff.mp hloop]

/-- An enhanced level graph is **purely vertical** if every edge is vertical. -/
def IsPurelyVertical (Γ : EnhancedLevelGraph G ord) : Prop := ∀ e : G.Edge, Γ.IsVerticalEdge e

lemma isPurelyVertical_def (Γ : EnhancedLevelGraph G ord) :
    Γ.IsPurelyVertical = ∀ e : G.Edge, Γ.IsVerticalEdge e := rfl

/-- The finite set of vertical edges of `Γ`. -/
def verticalEdgeFinset (Γ : EnhancedLevelGraph G ord) : Finset G.Edge :=
  Finset.univ.filter Γ.IsVerticalEdge

lemma verticalEdgeFinset_def (Γ : EnhancedLevelGraph G ord) :
    Γ.verticalEdgeFinset = Finset.univ.filter Γ.IsVerticalEdge := rfl

@[simp, grind =] theorem mem_verticalEdgeFinset_iff {Γ : EnhancedLevelGraph G ord} {e : G.Edge} :
    e ∈ Γ.verticalEdgeFinset ↔ Γ.IsVerticalEdge e := by simp [verticalEdgeFinset_def]

/-- The finite set of horizontal edges of `Γ`. -/
def horizontalEdgeFinset (Γ : EnhancedLevelGraph G ord) : Finset G.Edge :=
  Finset.univ.filter Γ.IsHorizontalEdge

lemma horizontalEdgeFinset_def (Γ : EnhancedLevelGraph G ord) :
    Γ.horizontalEdgeFinset = Finset.univ.filter Γ.IsHorizontalEdge := rfl

@[simp, grind =] theorem mem_horizontalEdgeFinset_iff {Γ : EnhancedLevelGraph G ord} {e : G.Edge} :
    e ∈ Γ.horizontalEdgeFinset ↔ Γ.IsHorizontalEdge e := by simp [horizontalEdgeFinset_def]

/-- The vertical and horizontal edge sets of `Γ` are disjoint. -/
theorem disjoint_verticalEdgeFinset_horizontalEdgeFinset (Γ : EnhancedLevelGraph G ord) :
    Disjoint Γ.verticalEdgeFinset Γ.horizontalEdgeFinset :=
  Finset.disjoint_left.mpr fun _ hv hh ↦
    (mem_verticalEdgeFinset_iff.mp hv) (mem_horizontalEdgeFinset_iff.mp hh)

@[simp] theorem verticalEdgeFinset_union_horizontalEdgeFinset (Γ : EnhancedLevelGraph G ord) :
    Γ.verticalEdgeFinset ∪ Γ.horizontalEdgeFinset = Finset.univ := by
  ext e; simp only [mem_union, mem_verticalEdgeFinset_iff, mem_horizontalEdgeFinset_iff, mem_univ,
    iff_true, isVerticalEdge_iff, isHorizontalEdge_iff]; exact ne_or_eq _ _

/-- The vertical and horizontal edge counts sum to `Fintype.card G.Edge`. -/
theorem card_verticalEdgeFinset_add_card_horizontalEdgeFinset (Γ : EnhancedLevelGraph G ord) :
    Γ.verticalEdgeFinset.card + Γ.horizontalEdgeFinset.card = Fintype.card G.Edge := by
  rw [← Finset.card_union_of_disjoint Γ.disjoint_verticalEdgeFinset_horizontalEdgeFinset,
    Γ.verticalEdgeFinset_union_horizontalEdgeFinset, Finset.card_univ]

/-- The boundary stratum **codimension** of `Γ`: `numPassages + card horizontalEdgeFinset`. -/
def codimension (Γ : EnhancedLevelGraph G ord) : ℕ := Γ.numPassages + Γ.horizontalEdgeFinset.card

lemma codimension_def (Γ : EnhancedLevelGraph G ord) :
    Γ.codimension = Γ.numPassages + Γ.horizontalEdgeFinset.card := rfl

/-- Differential order at `h = (e, i)`: `κ_e - 1` down, `-(κ_e + 1)` up, `-1` horizontal. -/
def halfEdgeOrder (Γ : EnhancedLevelGraph G ord) (h : G.Edge × Fin 2) : ℤ :=
  if Γ.depth (G.endpoint h.1 h.2) < Γ.depth (G.endpoint h.1 h.2.rev) then
    (Γ.enhancement h.1 : ℤ) - 1
  else if Γ.depth (G.endpoint h.1 h.2.rev) < Γ.depth (G.endpoint h.1 h.2) then
    -((Γ.enhancement h.1 : ℤ) + 1) else -1

lemma halfEdgeOrder_def (Γ : EnhancedLevelGraph G ord) (h : G.Edge × Fin 2) :
    Γ.halfEdgeOrder h =
      if Γ.depth (G.endpoint h.1 h.2) < Γ.depth (G.endpoint h.1 h.2.rev) then
        (Γ.enhancement h.1 : ℤ) - 1
      else if Γ.depth (G.endpoint h.1 h.2.rev) < Γ.depth (G.endpoint h.1 h.2) then
        -((Γ.enhancement h.1 : ℤ) + 1) else -1 := rfl

/-- On a downward-pointing half-edge `(e, i)`, `halfEdgeOrder` equals `κ_e - 1`. -/
theorem halfEdgeOrder_of_lt {Γ : EnhancedLevelGraph G ord} {e : G.Edge} {i : Fin 2}
    (hlt : Γ.depth (G.endpoint e i) < Γ.depth (G.endpoint e i.rev)) :
    Γ.halfEdgeOrder (e, i) = (Γ.enhancement e : ℤ) - 1 := by simp [halfEdgeOrder_def, hlt]

/-- On an upward-pointing half-edge `(e, i)`, `halfEdgeOrder` equals `-(κ_e + 1)`. -/
theorem halfEdgeOrder_of_gt {Γ : EnhancedLevelGraph G ord} {e : G.Edge} {i : Fin 2}
    (hgt : Γ.depth (G.endpoint e i.rev) < Γ.depth (G.endpoint e i)) :
    Γ.halfEdgeOrder (e, i) = -((Γ.enhancement e : ℤ) + 1) := by
  simp [halfEdgeOrder_def, not_lt_of_gt hgt, hgt]

/-- On a horizontal half-edge `(e, i)`, `halfEdgeOrder` equals `-1`. -/
theorem halfEdgeOrder_of_eq {Γ : EnhancedLevelGraph G ord} {e : G.Edge} {i : Fin 2}
    (heq : Γ.depth (G.endpoint e i) = Γ.depth (G.endpoint e i.rev)) :
    Γ.halfEdgeOrder (e, i) = -1 := by simp [halfEdgeOrder_def, heq]

/-- Vertex canonical balance rewritten in terms of `halfEdgeOrder`. -/
theorem vertexCanonicalBalance_eq (Γ : EnhancedLevelGraph G ord) (v : G.Vertex) :
    2 * (G.genus v : ℤ) - 2 = (∑ a ∈ Finset.univ.filter (G.marking · = v), ord a) +
      ∑ h ∈ G.halfEdgesAt v, Γ.halfEdgeOrder h := Γ.vertexCanonicalBalance v

/-- The two half-edge orders along any edge `e` sum to `-2`. -/
@[simp, grind =] theorem halfEdgeOrder_add_rev (Γ : EnhancedLevelGraph G ord) (e : G.Edge)
    (i : Fin 2) : Γ.halfEdgeOrder (e, i) + Γ.halfEdgeOrder (e, i.rev) = -2 := by
  rcases lt_trichotomy (Γ.depth (G.endpoint e i)) (Γ.depth (G.endpoint e i.rev)) with h | h | h
  · rw [Γ.halfEdgeOrder_of_lt h, Γ.halfEdgeOrder_of_gt (by simpa using h)]; ring
  · rw [Γ.halfEdgeOrder_of_eq h, Γ.halfEdgeOrder_of_eq (by simpa using h.symm)]; ring
  · rw [Γ.halfEdgeOrder_of_gt h, Γ.halfEdgeOrder_of_lt (by simpa using h)]; ring

/-- **Global order-genus theorem**: `∑ a : ι, ord a = 2 * (G.arithmeticGenus : ℤ) - 2`. -/
theorem sum_ord_eq_two_mul_arithmeticGenus_sub_two (Γ : EnhancedLevelGraph G ord) :
    ∑ a : ι, ord a = 2 * (G.arithmeticGenus : ℤ) - 2 := by
  have hsum : ∑ v : G.Vertex, (2 * (G.genus v : ℤ) - 2) =
      (∑ v : G.Vertex, ∑ a ∈ Finset.univ.filter (G.marking · = v), ord a) +
      ∑ v : G.Vertex, ∑ h ∈ G.halfEdgesAt v, Γ.halfEdgeOrder h := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ Γ.vertexCanonicalBalance_eq v
  have hmark := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := G.marking)
    (fun _ _ ↦ Finset.mem_univ _) ord
  have hhalf : ∑ v : G.Vertex, ∑ h ∈ G.halfEdgesAt v, Γ.halfEdgeOrder h =
      -2 * (Fintype.card G.Edge : ℤ) := by
    simp_rw [halfEdgesAt_def]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (g := fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2) (fun _ _ ↦ Finset.mem_univ _)
      Γ.halfEdgeOrder, Fintype.sum_prod_type]
    simp [show ∀ e : G.Edge, ∑ i : Fin 2, Γ.halfEdgeOrder (e, i) = -2 from
      fun e ↦ (Fin.sum_univ_two _).trans (Γ.halfEdgeOrder_add_rev e 0), mul_comm]
  have hgen : (G.arithmeticGenus : ℤ) + (Fintype.card G.Vertex : ℤ) =
      (∑ v : G.Vertex, (G.genus v : ℤ)) + (Fintype.card G.Edge : ℤ) + 1 :=
    by exact_mod_cast G.arithmeticGenus_add_card_vertex
  rw [hmark, hhalf, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum; linarith

/-- Transport an enhanced level graph `Γ` along a dual-graph isomorphism `f : G.Iso H`. -/
def transportIso (Γ : EnhancedLevelGraph G ord) {H : DualGraph.{u', v} ι} (f : G.Iso H) :
    EnhancedLevelGraph H ord where
  numPassages := Γ.numPassages; depth w := Γ.depth (f.vertexEquiv.symm w)
  surjective_depth d := let ⟨v, hv⟩ := Γ.surjective_depth d; ⟨f.vertexEquiv v, by simpa using hv⟩
  enhancement e' := Γ.enhancement (f.edgeEquiv.symm e')
  enhancement_pos_of_ne e' hne := Γ.enhancement_pos_of_ne (f.edgeEquiv.symm e') fun heq ↦ hne <| by
    rcases Sym2.eq_iff.mp (f.symm.mk_endpoint_edgeEquiv e') with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp only [Iso.symm_vertexEquiv, Iso.symm_edgeEquiv] at h0 h1 <;>
      [rw [← h0, ← h1, heq]; rw [← h0, ← h1, heq.symm]]
  enhancement_eq_zero_of_eq e' heq := Γ.enhancement_eq_zero_of_eq (f.edgeEquiv.symm e') <| by
    rcases Sym2.eq_iff.mp (f.symm.mk_endpoint_edgeEquiv e') with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp only [Iso.symm_vertexEquiv, Iso.symm_edgeEquiv] at h0 h1 <;>
      [rw [h0, h1, heq]; rw [h0, h1, heq.symm]]
  vertexCanonicalBalance w := by
    let v := f.vertexEquiv.symm w
    have hmark : Finset.univ.filter (H.marking · = w) = Finset.univ.filter (G.marking · = v) := by
      ext a; simp only [mem_filter, mem_univ, true_and, v, ← f.vertexEquiv_marking a,
        ← Equiv.eq_symm_apply]
    have hhalf : (∑ h ∈ H.halfEdgesAt w,
        if Γ.depth (f.vertexEquiv.symm (H.endpoint h.1 h.2)) <
            Γ.depth (f.vertexEquiv.symm (H.endpoint h.1 h.2.rev)) then
          (Γ.enhancement (f.edgeEquiv.symm h.1) : ℤ) - 1
        else if Γ.depth (f.vertexEquiv.symm (H.endpoint h.1 h.2.rev)) <
            Γ.depth (f.vertexEquiv.symm (H.endpoint h.1 h.2)) then
          -((Γ.enhancement (f.edgeEquiv.symm h.1) : ℤ) + 1) else -1) =
        ∑ h ∈ G.halfEdgesAt v, Γ.halfEdgeOrder h := by
      simp only [halfEdgesAt_def, Finset.sum_filter, Fintype.sum_prod_type, ← f.edgeEquiv.sum_comp]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hvw : f.vertexEquiv v = w := f.vertexEquiv.apply_symm_apply w
      rcases Sym2.eq_iff.mp (f.mk_endpoint_edgeEquiv e) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        simp only [Fin.sum_univ_two, show (0 : Fin 2).rev = 1 from rfl,
          show (1 : Fin 2).rev = 0 from rfl, h0, h1, ← hvw, Equiv.symm_apply_apply,
          f.vertexEquiv.injective.eq_iff, halfEdgeOrder_def, add_comm]
    rw [show H.genus w = G.genus v from by simpa [v] using f.genus_vertexEquiv v, hmark, hhalf]
    exact Γ.vertexCanonicalBalance_eq v

@[simp, grind =] theorem transportIso_numPassages (Γ : EnhancedLevelGraph G ord)
    {H : DualGraph.{u', v} ι} (f : G.Iso H) : (Γ.transportIso f).numPassages = Γ.numPassages := rfl

@[simp, grind =] theorem transportIso_depth (Γ : EnhancedLevelGraph G ord)
    {H : DualGraph.{u', v} ι} (f : G.Iso H) (v : G.Vertex) :
    (Γ.transportIso f).depth (f.vertexEquiv v) = Γ.depth v := by simp [transportIso]

@[simp, grind =] theorem transportIso_level (Γ : EnhancedLevelGraph G ord)
    {H : DualGraph.{u', v} ι} (f : G.Iso H) (v : G.Vertex) :
    (Γ.transportIso f).level (f.vertexEquiv v) = Γ.level v := by simp [level_def]

@[simp, grind =] theorem transportIso_enhancement (Γ : EnhancedLevelGraph G ord)
    {H : DualGraph.{u', v} ι} (f : G.Iso H) (e : G.Edge) :
    (Γ.transportIso f).enhancement (f.edgeEquiv e) = Γ.enhancement e := by simp [transportIso]

/-- Transport along a dual-graph isomorphism preserves `IsVerticalEdge`. -/
theorem transportIso_isVerticalEdge_iff (Γ : EnhancedLevelGraph G ord)
    {H : DualGraph.{u', v} ι} (f : G.Iso H) (e : G.Edge) :
    (Γ.transportIso f).IsVerticalEdge (f.edgeEquiv e) ↔ Γ.IsVerticalEdge e := by
  rw [isVerticalEdge_iff_one_le_enhancement, isVerticalEdge_iff_one_le_enhancement,
    transportIso_enhancement]

/-- Transport along a dual-graph isomorphism preserves `IsHorizontalEdge`. -/
theorem transportIso_isHorizontalEdge_iff (Γ : EnhancedLevelGraph G ord)
    {H : DualGraph.{u', v} ι} (f : G.Iso H) (e : G.Edge) :
    (Γ.transportIso f).IsHorizontalEdge (f.edgeEquiv e) ↔ Γ.IsHorizontalEdge e := by
  rw [isHorizontalEdge_iff_enhancement_eq_zero, isHorizontalEdge_iff_enhancement_eq_zero,
    transportIso_enhancement]

@[simp, grind =] theorem transportIso_codimension (Γ : EnhancedLevelGraph G ord)
    {H : DualGraph.{u', v} ι} (f : G.Iso H) : (Γ.transportIso f).codimension = Γ.codimension := by
  rw [codimension_def, codimension_def, transportIso_numPassages]; congr 1
  rw [← Fintype.card_coe, ← Fintype.card_coe]; exact Fintype.card_congr
    ⟨fun e ↦ ⟨f.edgeEquiv.symm e.1, mem_horizontalEdgeFinset_iff.mpr
        ((Γ.transportIso_isHorizontalEdge_iff f _).mp
          (by simpa using mem_horizontalEdgeFinset_iff.mp e.2))⟩,
      fun e ↦ ⟨f.edgeEquiv e.1, mem_horizontalEdgeFinset_iff.mpr
        ((Γ.transportIso_isHorizontalEdge_iff f _).mpr (mem_horizontalEdgeFinset_iff.mp e.2))⟩,
      fun e ↦ Subtype.ext (f.edgeEquiv.apply_symm_apply e.1),
      fun e ↦ Subtype.ext (f.edgeEquiv.symm_apply_apply e.1)⟩
end EnhancedLevelGraph
end EnhancedLevelGraphCore

section TwistedResidues
variable {ι : Type v} [Fintype ι] {G : DualGraph.{u, v} ι} {ord : ι → ℤ}
/-- A **twisted residue assignment** on `Γ` valued in an `AddCommGroup M`. -/
@[ext] structure TwistedResidue (Γ : EnhancedLevelGraph G ord) (M : Type w) [AddCommGroup M] where
  /-- Residue assigned to each half-edge `(e, i)` of `G`. -/
  halfEdgeRes : G.Edge × Fin 2 → M
  /-- Residue assigned to each marked leg `a : ι`. -/
  legRes : ι → M
  /-- Non-pole markings (`ord a ≥ 0`) carry zero residue. -/
  legRes_eq_zero_of_nonneg (a : ι) : 0 ≤ ord a → legRes a = 0
  /-- Vertex residue theorem: half-edge and leg residues at each vertex `v` sum to `0`. -/
  vertex_sum_res (v : G.Vertex) : (∑ h ∈ G.halfEdgesAt v, halfEdgeRes h) +
    (∑ a ∈ Finset.univ.filter (G.marking · = v), legRes a) = 0
  /-- Horizontal node balancing: branch residues across a horizontal edge sum to `0`. -/
  horizontal_balancing (e : G.Edge) :
    Γ.IsHorizontalEdge e → halfEdgeRes (e, 0) + halfEdgeRes (e, 1) = 0
  /-- Vertical top-branch vanishing: the upper half-edge of a vertical edge has residue `0`. -/
  vertical_upper_zero (e : G.Edge) (i : Fin 2) :
    Γ.depth (G.endpoint e i) < Γ.depth (G.endpoint e i.rev) → halfEdgeRes (e, i) = 0

/-- A closed union `(Y, S)` of components strictly above depth `k` avoiding external poles. -/
def EnhancedLevelGraph.IsClosedUpperCut (Γ : EnhancedLevelGraph G ord) (ℛ : Finset (Finset ι))
    (k : Fin (Γ.numPassages + 1)) (Y : Finset G.Vertex) (S : Finset (Finset ι)) : Prop :=
  (∀ v ∈ Y, Γ.depth v < k) ∧ S ⊆ ℛ ∧
  (∀ e : G.Edge, Γ.depth (G.endpoint e 0) < k → Γ.depth (G.endpoint e 1) < k →
    (G.endpoint e 0 ∈ Y ↔ G.endpoint e 1 ∈ Y)) ∧
  (∀ R ∈ ℛ, ∀ a ∈ R, Γ.depth (G.marking a) < k → (R ∈ S ↔ G.marking a ∈ Y)) ∧
  (∀ a : ι, ord a < 0 → G.marking a ∈ Y → ∃ R ∈ S, a ∈ R)

/-- The **$\mathfrak{R}$-global residue condition ($\mathfrak{R}$-GRC)** across all depths `k`. -/
def TwistedResidue.SatisfiesGRC {Γ : EnhancedLevelGraph G ord} {M : Type w} [AddCommGroup M]
    (ρ : TwistedResidue Γ M) (ℛ : Finset (Finset ι)) : Prop :=
  ∀ (k : Fin (Γ.numPassages + 1)) (Y : Finset G.Vertex) (S : Finset (Finset ι)),
    Γ.IsClosedUpperCut ℛ k Y S →
    (∑ h ∈ Finset.univ.filter (fun h : G.Edge × Fin 2 ↦
        Γ.depth (G.endpoint h.1 h.2) = k ∧ G.endpoint h.1 h.2.rev ∈ Y), ρ.halfEdgeRes h) +
      (∑ R ∈ S, ∑ a ∈ R.filter (fun a : ι ↦ Γ.depth (G.marking a) = k), ρ.legRes a) = 0

/-- On a single-level graph (`numPassages = 0`), `SatisfiesGRC ℛ` forces `∑ a ∈ R, legRes a = 0`. -/
theorem TwistedResidue.SatisfiesGRC.sum_legRes_eq_zero_of_numPassages_eq_zero
    {Γ : EnhancedLevelGraph G ord} {M : Type w} [AddCommGroup M] {ρ : TwistedResidue Γ M}
    {ℛ : Finset (Finset ι)} (hGRC : ρ.SatisfiesGRC ℛ) (hL : Γ.numPassages = 0)
    {R : Finset ι} (hR : R ∈ ℛ) : ∑ a ∈ R, ρ.legRes a = 0 := by
  let k0 : Fin (Γ.numPassages + 1) := ⟨0, Nat.zero_lt_succ _⟩
  have hfilter : R.filter (fun a : ι ↦ Γ.depth (G.marking a) = k0) = R :=
    Finset.filter_true_of_mem fun a _ ↦ Fin.ext (by have := (Γ.depth (G.marking a)).2; omega)
  simpa [hfilter] using hGRC k0 ∅ {R}
    ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, Finset.singleton_subset_iff.mpr hR,
     fun _ h0 _ ↦ absurd h0 (Nat.not_lt_zero _), fun _ _ _ _ ha ↦ absurd ha (Nat.not_lt_zero _),
     fun _ _ h ↦ (Finset.notMem_empty _ h).elim⟩

/-- **Single-level residuelessness**: singleton pole parts `{a} ∈ ℛ` force `ρ.legRes a = 0`. -/
theorem TwistedResidue.SatisfiesGRC.legRes_eq_zero_of_numPassages_eq_zero
    {Γ : EnhancedLevelGraph G ord} {M : Type w} [AddCommGroup M] {ρ : TwistedResidue Γ M}
    {ℛ : Finset (Finset ι)} (hGRC : ρ.SatisfiesGRC ℛ) (hL : Γ.numPassages = 0)
    (hsing : ∀ a : ι, ord a < 0 → ({a} : Finset ι) ∈ ℛ) (a : ι) : ρ.legRes a = 0 :=
  if ha : ord a < 0 then
    by simpa using hGRC.sum_legRes_eq_zero_of_numPassages_eq_zero hL (hsing a ha)
  else ρ.legRes_eq_zero_of_nonneg a (not_lt.mp ha)

/-- Unmarked genus-`1` valence-`1` top tails have `κ_e = 1` and bottom order `-2`. -/
theorem EnhancedLevelGraph.unmarkedTopEllipticTail_enhancement_and_order
    {Γ : EnhancedLevelGraph G ord} {v : G.Vertex} {e : G.Edge} {i : Fin 2}
    (hg : G.genus v = 1) (hval : G.valence v = 1) (hunm : ∀ a : ι, G.marking a ≠ v)
    (he : G.endpoint e i = v) (hdown : Γ.depth v < Γ.depth (G.endpoint e i.rev)) :
    Γ.enhancement e = 1 ∧ Γ.halfEdgeOrder (e, i.rev) = -2 := by
  have hsingle : G.halfEdgesAt v = {(e, i)} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_halfEdgesAt_iff.mpr he, fun h hh ↦
      Finset.card_le_one.mp (by rw [card_halfEdgesAt, hval]) h hh (e, i)
        (mem_halfEdgesAt_iff.mpr he)⟩
  have hbal := Γ.vertexCanonicalBalance_eq v
  rw [hg, Finset.filter_eq_empty_iff.mpr fun a _ ↦ hunm a, Finset.sum_empty, zero_add, hsingle,
    Finset.sum_singleton, Γ.halfEdgeOrder_of_lt (he.symm ▸ hdown)] at hbal
  have henh : Γ.enhancement e = 1 := by omega
  exact ⟨henh, by rw [Γ.halfEdgeOrder_of_gt (by simpa [he] using hdown), henh]; norm_num⟩

/-- **Elliptic-tail global residue vanishing** on the descending lower branch at depth `k`. -/
theorem TwistedResidue.SatisfiesGRC.halfEdgeRes_eq_zero_of_unmarkedTopTail
    {Γ : EnhancedLevelGraph G ord} {M : Type w} [AddCommGroup M] {ρ : TwistedResidue Γ M}
    {ℛ : Finset (Finset ι)} (hGRC : ρ.SatisfiesGRC ℛ) {v : G.Vertex} {e : G.Edge} {i : Fin 2}
    {k : Fin (Γ.numPassages + 1)} (hval : G.valence v = 1) (hunm : ∀ a : ι, G.marking a ≠ v)
    (he : G.endpoint e i = v) (hvk : Γ.depth v < k) (hbot : Γ.depth (G.endpoint e i.rev) = k) :
    ρ.halfEdgeRes (e, i.rev) = 0 := by
  have huniq : ∀ h : G.Edge × Fin 2, G.endpoint h.1 h.2 = v → h = (e, i) := fun h hh ↦
    Finset.card_le_one.mp (by rw [card_halfEdgesAt, hval]) h (mem_halfEdgesAt_iff.mpr hh) (e, i)
      (mem_halfEdgesAt_iff.mpr he)
  have hcut : Γ.IsClosedUpperCut ℛ k {v} ∅ := by
    refine ⟨fun w hw ↦ Finset.mem_singleton.mp hw ▸ hvk, Finset.empty_subset _,
      fun e' h0 h1 ↦ ⟨fun hv' ↦ ?_, fun hv' ↦ ?_⟩,
      fun _ _ a _ _ ↦ by simp [hunm a], fun a _ ha ↦ absurd (Finset.mem_singleton.mp ha) (hunm a)⟩
    · obtain ⟨rfl, hi⟩ := Prod.mk.inj (huniq (e', 0) (Finset.mem_singleton.mp hv'))
      rw [← hi, show (0 : Fin 2).rev = 1 from rfl] at hbot; exact absurd (hbot ▸ h1) (lt_irrefl _)
    · obtain ⟨rfl, hi⟩ := Prod.mk.inj (huniq (e', 1) (Finset.mem_singleton.mp hv'))
      rw [← hi, show (1 : Fin 2).rev = 0 from rfl] at hbot; exact absurd (hbot ▸ h0) (lt_irrefl _)
  have hfilt : Finset.univ.filter (fun h : G.Edge × Fin 2 ↦
      Γ.depth (G.endpoint h.1 h.2) = k ∧ G.endpoint h.1 h.2.rev ∈ ({v} : Finset G.Vertex)) =
      {(e, i.rev)} := Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [hbot, he], fun h hh ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (huniq (h.1, h.2.rev)
      (Finset.mem_singleton.mp (Finset.mem_filter.mp hh).2.2))
    exact Prod.ext h1 (by simpa using congrArg Fin.rev h2)⟩
  have h := hGRC k {v} ∅ hcut
  rw [hfilt, Finset.sum_singleton, Finset.sum_empty, add_zero] at h; exact h
end TwistedResidues

section LevelConsolidation
variable {ι : Type v} [Fintype ι] {G : DualGraph.{u, v} ι} {ord : ι → ℤ}
namespace EnhancedLevelGraph
/-- A vertical edge `e` is **collapsed** by `φ` if `φ` identifies its two endpoint depths. -/
def IsCollapsedEdge (Γ : EnhancedLevelGraph G ord) {L' : ℕ}
    (φ : Fin (Γ.numPassages + 1) → Fin (L' + 1)) (e : G.Edge) : Prop :=
  Γ.IsVerticalEdge e ∧ φ (Γ.depth (G.endpoint e 0)) = φ (Γ.depth (G.endpoint e 1))

/-- Decidability of `Γ.IsCollapsedEdge φ`. -/
instance instDecidablePredIsCollapsedEdge (Γ : EnhancedLevelGraph G ord) {L' : ℕ}
    (φ : Fin (Γ.numPassages + 1) → Fin (L' + 1)) : DecidablePred (Γ.IsCollapsedEdge φ) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

private lemma consolidate_ite_eq (Γ : EnhancedLevelGraph G ord) {L' : ℕ}
    {φ : Fin (Γ.numPassages + 1) → Fin (L' + 1)} (hmono : Monotone φ)
    {e : G.Edge} (hnc : ¬ Γ.IsCollapsedEdge φ e) (i : Fin 2) :
    (if φ (Γ.depth (G.endpoint e i)) < φ (Γ.depth (G.endpoint e i.rev)) then
      (Γ.enhancement e : ℤ) - 1
    else if φ (Γ.depth (G.endpoint e i.rev)) < φ (Γ.depth (G.endpoint e i)) then
      -((Γ.enhancement e : ℤ) + 1) else -1) = Γ.halfEdgeOrder (e, i) := by
  have hlt : ∀ j : Fin 2, φ (Γ.depth (G.endpoint e j)) < φ (Γ.depth (G.endpoint e j.rev)) ↔
      Γ.depth (G.endpoint e j) < Γ.depth (G.endpoint e j.rev) := fun j ↦
    ⟨fun h ↦ by_contra fun hle ↦ (not_lt_of_ge (hmono (not_lt.mp hle))) h, fun h ↦
      lt_of_le_of_ne (hmono h.le) fun heq ↦ hnc (by
        fin_cases j; exacts [⟨ne_of_lt h, heq⟩, ⟨ne_of_gt h, heq.symm⟩])⟩
  have h1 := hlt i; have h2 := hlt i.rev; rw [Fin.rev_rev] at h2
  simp only [halfEdgeOrder_def, h1, h2]

/-- **Monotone level consolidation on `G`** when `φ` collapses no vertical edge. -/
def consolidate (Γ : EnhancedLevelGraph G ord) {L' : ℕ}
    (φ : Fin (Γ.numPassages + 1) → Fin (L' + 1)) (hmono : Monotone φ)
    (hsurj : Function.Surjective φ) (hnc : ∀ e : G.Edge, ¬ Γ.IsCollapsedEdge φ e) :
    EnhancedLevelGraph G ord where
  numPassages := L'; depth v := φ (Γ.depth v); enhancement := Γ.enhancement
  surjective_depth d :=
    let ⟨d0, hd0⟩ := hsurj d; let ⟨v, hv⟩ := Γ.surjective_depth d0; ⟨v, by dsimp only; rw [hv, hd0]⟩
  enhancement_pos_of_ne e hne := Γ.enhancement_pos_of_ne e fun heq ↦ hne (congrArg φ heq)
  enhancement_eq_zero_of_eq e heq := Γ.enhancement_eq_zero_of_eq e <| by_contra fun hne ↦
    hnc e ⟨hne, heq⟩
  vertexCanonicalBalance v := by
    rw [Γ.vertexCanonicalBalance_eq v]
    exact congrArg _ (Finset.sum_congr rfl fun h _ ↦
      (consolidate_ite_eq Γ hmono (hnc h.1) h.2).symm)

/-- `consolidate` preserves `halfEdgeOrder` at every half-edge `h`. -/
@[simp, grind =] theorem consolidate_halfEdgeOrder (Γ : EnhancedLevelGraph G ord) {L' : ℕ}
    (φ : Fin (Γ.numPassages + 1) → Fin (L' + 1)) (hmono : Monotone φ)
    (hsurj : Function.Surjective φ) (hnc : ∀ e : G.Edge, ¬ Γ.IsCollapsedEdge φ e)
    (h : G.Edge × Fin 2) :
    (Γ.consolidate φ hmono hsurj hnc).halfEdgeOrder h = Γ.halfEdgeOrder h :=
  consolidate_ite_eq Γ hmono (hnc h.1) h.2

/-- Symmetric adjacency relation generated by vertical edges collapsed by `φ`. -/
def CollapsedStep (Γ : EnhancedLevelGraph G ord) {L' : ℕ}
    (φ : Fin (Γ.numPassages + 1) → Fin (L' + 1)) (v w : G.Vertex) : Prop :=
  ∃ e : G.Edge, Γ.IsCollapsedEdge φ e ∧
    ((G.endpoint e 0 = v ∧ G.endpoint e 1 = w) ∨ (G.endpoint e 0 = w ∧ G.endpoint e 1 = v))

/-- Equivalence setoid on `G.Vertex` generated by vertical edges collapsed by `φ`. -/
def consolidateSetoid (Γ : EnhancedLevelGraph G ord) {L' : ℕ}
    (φ : Fin (Γ.numPassages + 1) → Fin (L' + 1)) : Setoid G.Vertex where
  r := Relation.ReflTransGen (Γ.CollapsedStep φ)
  iseqv := by
    have _ : Std.Symm (Γ.CollapsedStep φ) := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
    exact ⟨fun _ ↦ .refl, fun h ↦ symm_of _ h, fun h1 h2 ↦ h1.trans h2⟩

private lemma consolidate_card_fiber_le (Γ : EnhancedLevelGraph G ord) {L' : ℕ}
    (φ : Fin (Γ.numPassages + 1) → Fin (L' + 1))
    [DecidableEq (Quotient (Γ.consolidateSetoid φ))] (C : Quotient (Γ.consolidateSetoid φ)) :
    (Finset.univ.filter (Quotient.mk (Γ.consolidateSetoid φ) · = C)).card ≤
      (Finset.univ.filter (fun e ↦ Γ.IsCollapsedEdge φ e ∧
        Quotient.mk (Γ.consolidateSetoid φ) (G.endpoint e 0) = C)).card + 1 := by
  obtain ⟨v0, rfl⟩ := Quotient.exists_rep C
  have hmem : ∀ e : G.Edge, Γ.IsCollapsedEdge φ e →
      Quotient.mk (Γ.consolidateSetoid φ) (G.endpoint e 0) =
      Quotient.mk (Γ.consolidateSetoid φ) (G.endpoint e 1) := fun e he ↦
    Quotient.sound (.single ⟨e, he, .inl ⟨rfl, rfl⟩⟩)
  let H : DualGraph.{u, 0} Empty :=
    { Vertex := {v : G.Vertex // Quotient.mk (Γ.consolidateSetoid φ) v = ⟦v0⟧}
      vertexNonempty := ⟨⟨v0, rfl⟩⟩, genus := fun _ ↦ 0, marking := Empty.elim
      Edge := {e : G.Edge // Γ.IsCollapsedEdge φ e ∧
        Quotient.mk (Γ.consolidateSetoid φ) (G.endpoint e 0) = ⟦v0⟧}
      endpoint := fun e i ↦ ⟨G.endpoint e.1 i, by
        fin_cases i; exacts [e.2.2, (hmem e.1 e.2.1).symm.trans e.2.2]⟩
      connected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        induction Quotient.exact (ha.trans hb.symm) with
        | refl => exact .refl
        | @tail x y hax hxy ih =>
          have hx := (Quotient.sound hax).symm.trans ha
          obtain ⟨e, he, ⟨hx0, hy1⟩ | ⟨hy0, hx1⟩⟩ := hxy
          · exact (ih hx).tail ⟨⟨e, he, hx0.symm ▸ hx⟩, .inl ⟨Subtype.ext hx0, Subtype.ext hy1⟩⟩
          · exact (ih hx).tail ⟨⟨e, he, hy0.symm ▸ hb⟩, .inr ⟨Subtype.ext hy0, Subtype.ext hx1⟩⟩ }
  simpa [H, Fintype.card_subtype] using H.card_vertex_le_card_edge_add_one

/-- Consolidated dual graph contracting all vertical edges collapsed by `φ`. -/
noncomputable def consolidateGraph (Γ : EnhancedLevelGraph G ord) {L' : ℕ}
    (φ : Fin (Γ.numPassages + 1) → Fin (L' + 1)) : DualGraph.{u, v} ι where
  Vertex := Quotient (Γ.consolidateSetoid φ); Edge := {e : G.Edge // ¬ Γ.IsCollapsedEdge φ e}
  vertexFintype := @Fintype.ofFinite _ (Quotient.finite (Γ.consolidateSetoid φ))
  vertexDecidableEq := Classical.decEq _
  vertexNonempty := ⟨Quotient.mk _ (Classical.arbitrary G.Vertex)⟩
  endpoint e i := Quotient.mk (Γ.consolidateSetoid φ) (G.endpoint e.1 i)
  marking a := Quotient.mk (Γ.consolidateSetoid φ) (G.marking a)
  genus C :=
    let _ := Classical.decEq (Quotient (Γ.consolidateSetoid φ))
    (∑ v ∈ Finset.univ.filter (Quotient.mk _ · = C), G.genus v) +
    ((Finset.univ.filter (fun e ↦ Γ.IsCollapsedEdge φ e ∧ Quotient.mk _ (G.endpoint e 0) = C)).card
      + 1 - (Finset.univ.filter (Quotient.mk _ · = C)).card)
  connected :=
    G.connected_of_surjective (f := fun (e : {e : G.Edge // ¬ Γ.IsCollapsedEdge φ e}) i ↦
        Quotient.mk (Γ.consolidateSetoid φ) (G.endpoint e.1 i))
      (Quotient.mk _) Quotient.mk_surjective fun e ↦
        if hc : Γ.IsCollapsedEdge φ e then .inl (Quotient.sound (.single ⟨e, hc, .inl ⟨rfl, rfl⟩⟩))
        else .inr ⟨⟨e, hc⟩, .inl ⟨rfl, rfl⟩⟩

private lemma sum_fiber_eq_filter {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [DecidableEq γ] (f : α → β) (q : β → γ) (C : γ) (w : α → ℤ) :
    ∑ v ∈ Finset.univ.filter (q · = C), ∑ a ∈ Finset.univ.filter (f · = v), w a =
      ∑ a ∈ Finset.univ.filter (fun a ↦ q (f a) = C), w a := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ.filter (q · = C))
    (s := Finset.univ.filter (fun a ↦ q (f a) = C))
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩) w]
  refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr (by
    ext a; simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact ⟨fun h ↦ ⟨h ▸ hv, h⟩, fun h ↦ h.2⟩) fun _ _ ↦ rfl

/-- **Unconditional contracted level consolidation** for any monotone surjection `φ`. -/
noncomputable def consolidateContracted (Γ : EnhancedLevelGraph G ord) {L' : ℕ}
    (φ : Fin (Γ.numPassages + 1) → Fin (L' + 1)) (hmono : Monotone φ)
    (hsurj : Function.Surjective φ) : EnhancedLevelGraph (Γ.consolidateGraph φ) ord where
  numPassages := L'; enhancement e := Γ.enhancement e.1
  depth := Quotient.lift (fun v ↦ φ (Γ.depth v)) fun _ _ h ↦ by
    induction h with
    | refl => rfl
    | tail _ hr ih =>
      obtain ⟨e, ⟨_, hφ⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hr; exacts [ih.trans hφ, ih.trans hφ.symm]
  surjective_depth d :=
    let ⟨d0, hd0⟩ := hsurj d; let ⟨v, hv⟩ := Γ.surjective_depth d0
    ⟨Quotient.mk _ v, by change φ (Γ.depth v) = d; rw [hv, hd0]⟩
  enhancement_pos_of_ne e hne := Γ.enhancement_pos_of_ne e.1 fun heq ↦ hne (congrArg φ heq)
  enhancement_eq_zero_of_eq e heq := Γ.enhancement_eq_zero_of_eq e.1 <| by_contra fun hne ↦
    e.2 ⟨hne, heq⟩
  vertexCanonicalBalance C := by
    let _ : DecidableEq (Quotient (Γ.consolidateSetoid φ)) :=
      (Γ.consolidateGraph φ).vertexDecidableEq
    let q : G.Vertex → (Γ.consolidateGraph φ).Vertex := Quotient.mk (Γ.consolidateSetoid φ)
    let VC := Finset.univ.filter (q · = C)
    let EC := Finset.univ.filter (fun e : G.Edge ↦ Γ.IsCollapsedEdge φ e ∧ q (G.endpoint e 0) = C)
    have hle : VC.card ≤ EC.card + 1 := consolidate_card_fiber_le Γ φ C
    have hgenZ : 2 * (((Γ.consolidateGraph φ).genus C : ℕ) : ℤ) - 2 =
        (∑ v ∈ VC, (2 * (G.genus v : ℤ) - 2)) + 2 * (EC.card : ℤ) := by
      have hZ : (((Γ.consolidateGraph φ).genus C : ℤ) + (VC.card : ℤ)) =
          (∑ v ∈ VC, (G.genus v : ℤ)) + (EC.card : ℤ) + 1 := by
        exact_mod_cast (show (∑ v ∈ VC, G.genus v) + (EC.card + 1 - VC.card) + VC.card =
          (∑ v ∈ VC, G.genus v) + EC.card + 1 by omega)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; linarith
    have hsumBal : ∑ v ∈ VC, (2 * (G.genus v : ℤ) - 2) =
        (∑ a ∈ Finset.univ.filter (fun a : ι ↦ q (G.marking a) = C), ord a) +
        ∑ h ∈ Finset.univ.filter (fun h : G.Edge × Fin 2 ↦ q (G.endpoint h.1 h.2) = C),
          Γ.halfEdgeOrder h := by
      rw [← sum_fiber_eq_filter G.marking q C ord,
        ← sum_fiber_eq_filter (fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2) q C Γ.halfEdgeOrder,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ Γ.vertexCanonicalBalance_eq v
    have hcollSum : ∑ h ∈ Finset.univ.filter
        (fun h : G.Edge × Fin 2 ↦ q (G.endpoint h.1 h.2) = C ∧ Γ.IsCollapsedEdge φ h.1),
        Γ.halfEdgeOrder h = -2 * (EC.card : ℤ) := by
      have hmem : ∀ e : G.Edge, Γ.IsCollapsedEdge φ e → q (G.endpoint e 0) = q (G.endpoint e 1) :=
        fun e he ↦ Quotient.sound (.single ⟨e, he, .inl ⟨rfl, rfl⟩⟩)
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hterm : ∀ e : G.Edge, (∑ i : Fin 2, if q (G.endpoint e i) = C ∧ Γ.IsCollapsedEdge φ e
          then Γ.halfEdgeOrder (e, i) else 0) = if e ∈ EC then (-2 : ℤ) else 0 := fun e ↦ by
        rw [Fin.sum_univ_two]
        by_cases he : Γ.IsCollapsedEdge φ e
        · by_cases hC : q (G.endpoint e 0) = C
          · simp only [hC, (hmem e he).symm.trans hC, he, and_self, ↓reduceIte, mem_filter,
              mem_univ, EC]; exact Γ.halfEdgeOrder_add_rev e 0
          · simp [hC, show q (G.endpoint e 1) ≠ C from fun h ↦ hC ((hmem e he).trans h), he, EC]
        · simp [he, EC]
      simp [hterm, mul_comm]
    have hsurvSum : ∑ h ∈ Finset.univ.filter
          (fun h : G.Edge × Fin 2 ↦ q (G.endpoint h.1 h.2) = C ∧ ¬ Γ.IsCollapsedEdge φ h.1),
          Γ.halfEdgeOrder h =
        ∑ h ∈ (Γ.consolidateGraph φ).halfEdgesAt C,
          if φ (Γ.depth (G.endpoint h.1.1 h.2)) < φ (Γ.depth (G.endpoint h.1.1 h.2.rev)) then
            (Γ.enhancement h.1.1 : ℤ) - 1
          else if φ (Γ.depth (G.endpoint h.1.1 h.2.rev)) < φ (Γ.depth (G.endpoint h.1.1 h.2)) then
            -((Γ.enhancement h.1.1 : ℤ) + 1) else -1 :=
      Finset.sum_bij (fun h hh ↦ (⟨h.1, (Finset.mem_filter.mp hh).2.2⟩, h.2))
        (fun h hh ↦ mem_halfEdgesAt_iff.mpr (Finset.mem_filter.mp hh).2.1)
        (fun _ _ _ _ heq ↦ Prod.ext (congrArg Subtype.val (Prod.mk.inj heq).1) (Prod.mk.inj heq).2)
        (fun h hh ↦ ⟨(h.1.1, h.2), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, mem_halfEdgesAt_iff.mp hh, h.1.2⟩, by cases h; rfl⟩)
        fun h hh ↦ (consolidate_ite_eq Γ hmono (Finset.mem_filter.mp hh).2.2 h.2).symm
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun h : G.Edge × Fin 2 ↦ q (G.endpoint h.1 h.2) = C))
      (fun h : G.Edge × Fin 2 ↦ Γ.IsCollapsedEdge φ h.1) Γ.halfEdgeOrder).symm
    simp only [Finset.filter_filter] at hsplit; rw [hcollSum, hsurvSum] at hsplit
    change 2 * (((Γ.consolidateGraph φ).genus C : ℕ) : ℤ) - 2 =
      (∑ a ∈ Finset.univ.filter (fun a : ι ↦ q (G.marking a) = C), ord a) +
      ∑ h ∈ (Γ.consolidateGraph φ).halfEdgesAt C,
        if φ (Γ.depth (G.endpoint h.1.1 h.2)) < φ (Γ.depth (G.endpoint h.1.1 h.2.rev)) then
          (Γ.enhancement h.1.1 : ℤ) - 1
        else if φ (Γ.depth (G.endpoint h.1.1 h.2.rev)) < φ (Γ.depth (G.endpoint h.1.1 h.2)) then
          -((Γ.enhancement h.1.1 : ℤ) + 1) else -1
    linarith

/-- Consolidation preserves `IsPurelyVertical`. -/
theorem consolidateContracted_isPurelyVertical {Γ : EnhancedLevelGraph G ord}
    (hpv : Γ.IsPurelyVertical) {L' : ℕ} (φ : Fin (Γ.numPassages + 1) → Fin (L' + 1))
    (hmono : Monotone φ) (hsurj : Function.Surjective φ) :
    (Γ.consolidateContracted φ hmono hsurj).IsPurelyVertical := fun e hEq ↦ e.2 ⟨hpv e.1, hEq⟩

/-- Consolidation preserves the arithmetic genus of the underlying dual graph. -/
theorem consolidateGraph_arithmeticGenus (Γ : EnhancedLevelGraph G ord) {L' : ℕ}
    (φ : Fin (Γ.numPassages + 1) → Fin (L' + 1)) (hmono : Monotone φ)
    (hsurj : Function.Surjective φ) :
    (Γ.consolidateGraph φ).arithmeticGenus = G.arithmeticGenus := by
  have h1 := (Γ.consolidateContracted φ hmono hsurj).sum_ord_eq_two_mul_arithmeticGenus_sub_two
  have h2 := Γ.sum_ord_eq_two_mul_arithmeticGenus_sub_two; omega

@[simp] theorem consolidateContracted_halfEdgeOrder (Γ : EnhancedLevelGraph G ord) {L' : ℕ}
    (φ : Fin (Γ.numPassages + 1) → Fin (L' + 1)) (hmono : Monotone φ)
    (hsurj : Function.Surjective φ) (e : (Γ.consolidateGraph φ).Edge) (i : Fin 2) :
    (Γ.consolidateContracted φ hmono hsurj).halfEdgeOrder (e, i) = Γ.halfEdgeOrder (e.1, i) :=
  consolidate_ite_eq Γ hmono e.2 i

/-- The 3-level collapsing map sending depths `< d` to `0`, `d` to `1`, and depths `> d` to `2`. -/
def threeLevelMap {L : ℕ} (d : Fin (L + 1)) : Fin (L + 1) → Fin 3 :=
  fun x ↦ if x.1 < d.1 then 0 else if x.1 = d.1 then 1 else 2

/-- **Three-level consolidation** around an interior depth `0 < d < Γ.numPassages`. -/
noncomputable def consolidateThreeLevel (Γ : EnhancedLevelGraph G ord) {d : Fin (Γ.numPassages + 1)}
    (h0 : 0 < d.1) (hL : d.1 < Γ.numPassages) :
    EnhancedLevelGraph (Γ.consolidateGraph (threeLevelMap d)) ord :=
  Γ.consolidateContracted (threeLevelMap d)
    (fun x y hxy ↦ by simp only [threeLevelMap]; split_ifs <;> simp only [Fin.le_def] <;>
      have hxy' : x.1 ≤ y.1 := hxy <;> omega)
    fun y ↦ by fin_cases y; exacts [⟨⟨0, Nat.zero_lt_succ _⟩, by simp [threeLevelMap, h0]⟩,
      ⟨d, by simp [threeLevelMap]⟩, ⟨⟨Γ.numPassages, Nat.lt_succ_self _⟩,
        by simp [threeLevelMap, not_lt_of_ge hL.le, ne_of_gt hL]⟩]

/-- Every vertex at depth `d` retains its genus and incident edges in `consolidateThreeLevel`. -/
theorem consolidateThreeLevel_genus_of_depth_eq (Γ : EnhancedLevelGraph G ord)
    {d : Fin (Γ.numPassages + 1)} {v : G.Vertex} (hv : Γ.depth v = d) :
    (Γ.consolidateGraph (threeLevelMap d)).genus
        (Quotient.mk (Γ.consolidateSetoid (threeLevelMap d)) v) = G.genus v ∧
      ∀ e : G.Edge, (G.endpoint e 0 = v ∨ G.endpoint e 1 = v) →
        ¬ Γ.IsCollapsedEdge (threeLevelMap d) e := by
  let _ : DecidableEq (Quotient (Γ.consolidateSetoid (threeLevelMap d))) :=
    (Γ.consolidateGraph (threeLevelMap d)).vertexDecidableEq
  let q : G.Vertex → (Γ.consolidateGraph (threeLevelMap d)).Vertex :=
    Quotient.mk (Γ.consolidateSetoid (threeLevelMap d))
  have huniq : ∀ x : Fin (Γ.numPassages + 1), threeLevelMap d x = threeLevelMap d (Γ.depth v) →
      x = Γ.depth v := fun x hx ↦ by
    rw [hv] at hx ⊢; simp only [threeLevelMap, lt_irrefl, ↓reduceIte] at hx
    by_cases hlt : x.1 < d.1; · simp [hlt] at hx
    by_cases heq : x.1 = d.1; · exact Fin.ext heq
    simp [hlt, heq] at hx
  have hno : ∀ e : G.Edge, (G.endpoint e 0 = v ∨ G.endpoint e 1 = v) →
      ¬ Γ.IsCollapsedEdge (threeLevelMap d) e := fun e he ⟨hve, hφ⟩ ↦ hve <| by
    rcases he with rfl | rfl; exacts [(huniq _ hφ.symm).symm, huniq _ hφ]
  have hsingV : Finset.univ.filter (q · = q v) = {v} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp, fun w hw ↦ by
      cases Quotient.exact (Finset.mem_filter.mp hw).2 with
      | refl => rfl
      | tail _ hxy =>
        obtain ⟨e, he, ⟨_, h1⟩ | ⟨h0, _⟩⟩ := hxy
        exacts [absurd he (hno e (.inr h1)), absurd he (hno e (.inl h0))]⟩
  have hemptyE : Finset.univ.filter (fun e : G.Edge ↦
      Γ.IsCollapsedEdge (threeLevelMap d) e ∧ q (G.endpoint e 0) = q v) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun e _ ⟨he, hq⟩ ↦ hno e (.inl (Finset.mem_singleton.mp
      (hsingV ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩))) he
  refine ⟨?_, hno⟩
  change (∑ w ∈ Finset.univ.filter (q · = q v), G.genus w) +
    ((Finset.univ.filter (fun e ↦ Γ.IsCollapsedEdge (threeLevelMap d) e ∧
      q (G.endpoint e 0) = q v)).card + 1 - (Finset.univ.filter (q · = q v)).card) = G.genus v
  rw [hsingV, hemptyE]; simp

/-- Two-level top consolidation map (`0 ↦ 0`, `x > 0 ↦ 1`). -/
def topTwoLevelMap {L : ℕ} : Fin (L + 1) → Fin 2 := fun x ↦ if x.1 = 0 then 0 else 1

/-- Two-level bottom consolidation map (`x < L ↦ 0`, `L ↦ 1`). -/
def bottomTwoLevelMap {L : ℕ} : Fin (L + 1) → Fin 2 := fun x ↦ if x.1 < L then 0 else 1

/-- **Two-level top consolidation** for `1 ≤ Γ.numPassages`. -/
noncomputable def consolidateTopTwoLevel (Γ : EnhancedLevelGraph G ord) (hL : 1 ≤ Γ.numPassages) :
    EnhancedLevelGraph (Γ.consolidateGraph (topTwoLevelMap (L := Γ.numPassages))) ord :=
  Γ.consolidateContracted topTwoLevelMap
    (fun x y hxy ↦ by simp only [topTwoLevelMap]; split_ifs <;> simp only [Fin.le_def] <;>
      have hxy' : x.1 ≤ y.1 := hxy <;> omega)
    fun y ↦ by fin_cases y; exacts [⟨⟨0, Nat.zero_lt_succ _⟩, by simp [topTwoLevelMap]⟩,
      ⟨⟨1, by omega⟩, by simp [topTwoLevelMap]⟩]

/-- **Two-level bottom consolidation** for `1 ≤ Γ.numPassages`. -/
noncomputable def consolidateBottomTwoLevel (Γ : EnhancedLevelGraph G ord)
    (hL : 1 ≤ Γ.numPassages) :
    EnhancedLevelGraph (Γ.consolidateGraph (bottomTwoLevelMap (L := Γ.numPassages))) ord :=
  Γ.consolidateContracted bottomTwoLevelMap
    (fun x y hxy ↦ by simp only [bottomTwoLevelMap]; split_ifs <;> simp only [Fin.le_def] <;>
      have hxy' : x.1 ≤ y.1 := hxy <;> omega)
    fun y ↦ by fin_cases y; exacts [⟨⟨0, Nat.zero_lt_succ _⟩, by
      simp [bottomTwoLevelMap, show (0 : ℕ) < Γ.numPassages by omega]⟩,
      ⟨⟨Γ.numPassages, Nat.lt_succ_self _⟩, by simp [bottomTwoLevelMap]⟩]
end EnhancedLevelGraph
end LevelConsolidation

section ProngAndGhostGroups
variable {ι : Type v} [Fintype ι] {G : DualGraph.{u, v} ι} {ord : ι → ℤ}
namespace EnhancedLevelGraph
variable (Γ : EnhancedLevelGraph G ord)
/-- Every vertical edge has nonzero enhancement. -/
instance instNeZeroEnhancementVertical (e : Γ.verticalEdgeFinset) : NeZero (Γ.enhancement e.1) :=
  ⟨Nat.pos_iff_ne_zero.mp (isVerticalEdge_iff_one_le_enhancement.mp
    (mem_verticalEdgeFinset_iff.mp e.2))⟩

/-- The **prong-matching group** $P_\Gamma = \prod_{e \in E^{\mathrm{v}}(\Gamma)}
\mathbb{Z} / \kappa_e \mathbb{Z}$, written additively. -/
abbrev ProngGroup : Type u := ∀ e : Γ.verticalEdgeFinset, ZMod (Γ.enhancement e.1)

/-- The **prong product** $K_\Gamma = \prod_{e \in E^{\mathrm{v}}(\Gamma)} \kappa_e$. -/
def prongProduct : ℕ := ∏ e ∈ Γ.verticalEdgeFinset, Γ.enhancement e

lemma prongProduct_def : Γ.prongProduct = ∏ e ∈ Γ.verticalEdgeFinset, Γ.enhancement e := rfl

/-- The **global enhancement least common multiple** $\ell_\Gamma = \mathrm{lcm}_e \kappa_e$. -/
def levelLcm : ℕ := Γ.verticalEdgeFinset.lcm Γ.enhancement

lemma levelLcm_def : Γ.levelLcm = Γ.verticalEdgeFinset.lcm Γ.enhancement := rfl

/-- The prong product `Γ.prongProduct` is at least `1`. -/
theorem one_le_prongProduct : 1 ≤ Γ.prongProduct :=
  Finset.one_le_prod fun _ he ↦
    isVerticalEdge_iff_one_le_enhancement.mp (mem_verticalEdgeFinset_iff.mp he)

/-- The global enhancement least common multiple `Γ.levelLcm` is at least `1`. -/
theorem one_le_levelLcm : 1 ≤ Γ.levelLcm := by
  rw [levelLcm_def, Nat.one_le_iff_ne_zero]; intro h0
  obtain ⟨_, he, _⟩ := Finset.lcm_eq_zero_iff.mp h0
  have := isVerticalEdge_iff_one_le_enhancement.mp (mem_verticalEdgeFinset_iff.mp he); omega

/-- The global enhancement least common multiple divides the prong product. -/
theorem levelLcm_dvd_prongProduct : Γ.levelLcm ∣ Γ.prongProduct :=
  Finset.lcm_dvd fun _ he ↦ Finset.dvd_prod_of_mem Γ.enhancement he

/-- Cardinality of `Γ.ProngGroup` equals `Γ.prongProduct`. -/
theorem card_prongGroup : Fintype.card Γ.ProngGroup = Γ.prongProduct := by
  rw [Fintype.card_pi, prongProduct_def, ← Finset.prod_attach Γ.verticalEdgeFinset]
  exact Finset.prod_congr rfl fun e _ ↦ ZMod.card (Γ.enhancement e.1)

/-- An edge `e` **crosses passage `p`** if `min(d₀, d₁) ≤ p < max(d₀, d₁)`. -/
def CrossesPassage (e : G.Edge) (p : Fin Γ.numPassages) : Prop :=
  (min (Γ.depth (G.endpoint e 0)) (Γ.depth (G.endpoint e 1))).1 ≤ p.1 ∧
    p.1 < (max (Γ.depth (G.endpoint e 0)) (Γ.depth (G.endpoint e 1))).1

/-- Decidability of `Γ.CrossesPassage e p`. -/
instance instDecidableCrossesPassage (e : G.Edge) (p : Fin Γ.numPassages) :
    Decidable (Γ.CrossesPassage e p) := inferInstanceAs (Decidable (_ ∧ _))

/-- The vertical edges crossing passage `p`. -/
def passageEdgeFinset (p : Fin Γ.numPassages) : Finset G.Edge :=
  Γ.verticalEdgeFinset.filter (Γ.CrossesPassage · p)

/-- Product of enhancements of vertical edges crossing passage `p`. -/
def passageProduct (p : Fin Γ.numPassages) : ℕ := ∏ e ∈ Γ.passageEdgeFinset p, Γ.enhancement e

/-- Least common multiple of enhancements of vertical edges crossing passage `p`. -/
def passageLcm (p : Fin Γ.numPassages) : ℕ := (Γ.passageEdgeFinset p).lcm Γ.enhancement

/-- `Γ.passageLcm p` is at least `1` for every passage `p`. -/
theorem one_le_passageLcm (p : Fin Γ.numPassages) : 1 ≤ Γ.passageLcm p := by
  rw [passageLcm, Nat.one_le_iff_ne_zero]; intro h0
  obtain ⟨_, he, _⟩ := Finset.lcm_eq_zero_iff.mp h0
  have := isVerticalEdge_iff_one_le_enhancement.mp
    (mem_verticalEdgeFinset_iff.mp (Finset.mem_filter.mp he).1); omega

/-- `Γ.passageLcm p` is nonzero for every passage `p`. -/
instance instNeZeroPassageLcm (p : Fin Γ.numPassages) : NeZero (Γ.passageLcm p) :=
  ⟨Nat.pos_iff_ne_zero.mp (Γ.one_le_passageLcm p)⟩

/-- `Γ.passageLcm p` divides `Γ.passageProduct p` for every passage `p`. -/
theorem passageLcm_dvd_passageProduct (p : Fin Γ.numPassages) :
    Γ.passageLcm p ∣ Γ.passageProduct p :=
  Finset.lcm_dvd fun _ he ↦ Finset.dvd_prod_of_mem Γ.enhancement he

/-- The **level rotation homomorphism** $R_\Gamma = \mathbb{Z}^{L} \to P_\Gamma$. -/
def levelRotationHom : (Fin Γ.numPassages → ℤ) →+ Γ.ProngGroup where
  toFun a e :=
    ((∑ p ∈ Finset.univ.filter (Γ.CrossesPassage e.1), a p : ℤ) : ZMod (Γ.enhancement e.1))
  map_zero' := by ext e; simp
  map_add' _ _ := by ext e; simp only [Pi.add_apply, Finset.sum_add_distrib, Int.cast_add]

@[simp, grind =] theorem levelRotationHom_apply (a : Fin Γ.numPassages → ℤ)
    (e : Γ.verticalEdgeFinset) : Γ.levelRotationHom a e =
      ((∑ p ∈ Finset.univ.filter (Γ.CrossesPassage e.1), a p : ℤ) : ZMod (Γ.enhancement e.1)) := rfl

/-- The **twist group** $Tw_\Gamma = \ker(R_\Gamma \to P_\Gamma)$. -/
def twistGroup : AddSubgroup (Fin Γ.numPassages → ℤ) := Γ.levelRotationHom.ker

lemma twistGroup_def : Γ.twistGroup = Γ.levelRotationHom.ker := rfl

/-- Characterization of `Γ.twistGroup` by passage-sum divisibility across every vertical edge. -/
theorem mem_twistGroup_iff {a : Fin Γ.numPassages → ℤ} :
    a ∈ Γ.twistGroup ↔ ∀ e : Γ.verticalEdgeFinset, (Γ.enhancement e.1 : ℤ) ∣
      ∑ p ∈ Finset.univ.filter (Γ.CrossesPassage e.1), a p := by
  rw [twistGroup_def, AddMonoidHom.mem_ker, funext_iff]
  exact forall_congr' fun _ ↦ ZMod.intCast_zmod_eq_zero_iff_dvd _ _

/-- The **simple twist group** $Tw_\Gamma^s \le Tw_\Gamma$. -/
def simpleTwistGroup : AddSubgroup (Fin Γ.numPassages → ℤ) :=
  AddSubgroup.closure
    {a : Fin Γ.numPassages → ℤ | a ∈ Γ.twistGroup ∧ ∃ p : Fin Γ.numPassages, ∀ q ≠ p, a q = 0}

lemma simpleTwistGroup_def : Γ.simpleTwistGroup = AddSubgroup.closure
    {a : Fin Γ.numPassages → ℤ | a ∈ Γ.twistGroup ∧ ∃ p : Fin Γ.numPassages, ∀ q ≠ p, a q = 0} :=
  rfl

/-- The simple twist group is an additive subgroup of `Γ.twistGroup`. -/
theorem simpleTwistGroup_le_twistGroup : Γ.simpleTwistGroup ≤ Γ.twistGroup :=
  (AddSubgroup.closure_le Γ.twistGroup).mpr fun _ h ↦ h.1

/-- Any twist supported on a single passage belongs to `Γ.simpleTwistGroup`. -/
theorem single_mem_simpleTwistGroup {p : Fin Γ.numPassages} {m : ℤ}
    (hm : Pi.single p m ∈ Γ.twistGroup) : Pi.single p m ∈ Γ.simpleTwistGroup :=
  AddSubgroup.subset_closure ⟨hm, p, fun _ hq ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℤ) hq m⟩

/-- The **ghost automorphism group** $\mathrm{Aut}^{\mathrm{ghost}}(\Gamma) = Tw_\Gamma /
Tw_\Gamma^s$. -/
abbrev GhostAutGroup : Type := Γ.twistGroup ⧸ Γ.simpleTwistGroup.addSubgroupOf Γ.twistGroup

/-- The **prong-matching equivalence classes** $P_\Gamma / \mathrm{im}(R_\Gamma)$. -/
abbrev ProngEquivClass : Type u := Γ.ProngGroup ⧸ Γ.levelRotationHom.range

private def passageModHom :
    (Fin Γ.numPassages → ℤ) →+ ∀ p : Fin Γ.numPassages, ZMod (Γ.passageLcm p) where
  toFun a p := (a p : ZMod (Γ.passageLcm p)); map_zero' := by ext p; simp
  map_add' _ _ := by ext p; simp

/-- `GhostAutGroup Γ` is always finite. -/
instance instFiniteGhostAutGroup : Finite Γ.GhostAutGroup := by
  let ψ := passageModHom Γ
  have hker_le : ψ.ker ≤ Γ.simpleTwistGroup := fun a ha ↦ by
    rw [show a = ∑ p : Fin Γ.numPassages, Pi.single p (a p) from by
      ext q; simp [Finset.sum_apply, Pi.single_apply]]
    refine AddSubgroup.sum_mem _ fun p _ ↦ Γ.single_mem_simpleTwistGroup
      (Γ.mem_twistGroup_iff.mpr fun e ↦ ?_)
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (congrFun (AddMonoidHom.mem_ker.mp ha) p)
    by_cases hcr : Γ.CrossesPassage e.1 p
    · rw [Finset.sum_eq_single p (fun q _ hqp ↦ Pi.single_eq_of_ne hqp _)
        (fun hp ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩) hp), Pi.single_eq_same]
      exact (Int.natCast_dvd_natCast.mpr
        (Finset.dvd_lcm (Finset.mem_filter.mpr ⟨e.2, hcr⟩))).trans hdiv
    · rw [Finset.sum_eq_zero fun q hq ↦ Pi.single_eq_of_ne
        (fun hqp ↦ hcr (by rw [← hqp]; exact (Finset.mem_filter.mp hq).2)) _]; exact dvd_zero _
  have _ : Finite ((Fin Γ.numPassages → ℤ) ⧸ ψ.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange ψ).symm.toEquiv
  have _ : Finite ((Fin Γ.numPassages → ℤ) ⧸ Γ.simpleTwistGroup) :=
    Finite.of_surjective
      (QuotientAddGroup.map ψ.ker Γ.simpleTwistGroup (.id _) (by simpa using hker_le))
      fun y ↦ QuotientAddGroup.induction_on y fun a ↦ ⟨a, rfl⟩
  refine Finite.of_injective
    (QuotientAddGroup.map (Γ.simpleTwistGroup.addSubgroupOf Γ.twistGroup) Γ.simpleTwistGroup
      Γ.twistGroup.subtype le_rfl) fun x y hxy ↦ ?_
  induction x using QuotientAddGroup.induction_on; induction y using QuotientAddGroup.induction_on
  rename_i a b
  change QuotientAddGroup.mk (s := Γ.simpleTwistGroup) a.1 =
    QuotientAddGroup.mk (s := Γ.simpleTwistGroup) b.1 at hxy
  rw [QuotientAddGroup.eq] at hxy ⊢; exact hxy

/-- An **automorphism of an enhanced level graph `Γ`**. -/
@[ext] structure LevelGraphAut where
  /-- Underlying half-edge automorphism of `G`. -/
  toHalfEdgeAut : HalfEdgeAut G
  /-- Preservation of vertex depths. -/
  depth_vertexEquiv (v : G.Vertex) : Γ.depth (toHalfEdgeAut.vertexEquiv v) = Γ.depth v
  /-- Preservation of edge enhancements. -/
  enhancement_edgeEquiv (e : G.Edge) : Γ.enhancement (toHalfEdgeAut.edgeEquiv e) = Γ.enhancement e
namespace LevelGraphAut
variable {Γ}
/-- Composition of enhanced level-graph automorphisms. -/
instance instMul : Mul Γ.LevelGraphAut where
  mul φ' φ := ⟨φ'.toHalfEdgeAut * φ.toHalfEdgeAut,
    fun v ↦ by simp [φ'.depth_vertexEquiv, φ.depth_vertexEquiv],
    fun e ↦ by simp [φ'.enhancement_edgeEquiv, φ.enhancement_edgeEquiv]⟩

/-- Identity enhanced level-graph automorphism. -/
instance instOne : One Γ.LevelGraphAut where one := ⟨1, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Inverse of an enhanced level-graph automorphism. -/
instance instInv : Inv Γ.LevelGraphAut where
  inv φ := ⟨φ.toHalfEdgeAut⁻¹,
    fun v ↦ by simpa using (φ.depth_vertexEquiv (φ.toHalfEdgeAut.vertexEquiv⁻¹ v)).symm,
    fun e ↦ by simpa using (φ.enhancement_edgeEquiv (φ.toHalfEdgeAut.edgeEquiv⁻¹ e)).symm⟩

/-- Group structure on `Γ.LevelGraphAut`. -/
instance instGroup : Group Γ.LevelGraphAut where
  mul_assoc _ _ _ := LevelGraphAut.ext (mul_assoc _ _ _)
  one_mul _ := LevelGraphAut.ext (one_mul _)
  mul_one _ := LevelGraphAut.ext (mul_one _)
  inv_mul_cancel _ := LevelGraphAut.ext (inv_mul_cancel _)

/-- Computable `Fintype` instance on `Γ.LevelGraphAut`. -/
instance instFintype : Fintype Γ.LevelGraphAut :=
  Fintype.ofEquiv {φ : HalfEdgeAut G // (∀ v, Γ.depth (φ.vertexEquiv v) = Γ.depth v) ∧
    (∀ e, Γ.enhancement (φ.edgeEquiv e) = Γ.enhancement e)}
    ⟨fun ⟨φ, h1, h2⟩ ↦ ⟨φ, h1, h2⟩,
     fun φ ↦ ⟨φ.toHalfEdgeAut, φ.depth_vertexEquiv, φ.enhancement_edgeEquiv⟩,
     fun ⟨_, _, _⟩ ↦ rfl, fun _ ↦ rfl⟩
end LevelGraphAut

/-- Open boundary projection degree $\deg(p_\Gamma^o) = |P_\Gamma / \mathrm{im}(R_\Gamma)|$. -/
noncomputable def openProjDegree : ℕ := Nat.card Γ.ProngEquivClass

lemma openProjDegree_def : Γ.openProjDegree = Nat.card Γ.ProngEquivClass := rfl

/-- Open boundary covering degree $\deg(c_\Gamma^o) = |\mathrm{Aut}^{\mathrm{ghost}}(\Gamma)| \cdot
|\mathrm{Aut}(\Gamma)|$. -/
noncomputable def openCoverDegree : ℕ := Nat.card Γ.GhostAutGroup * Fintype.card Γ.LevelGraphAut

lemma openCoverDegree_def :
    Γ.openCoverDegree = Nat.card Γ.GhostAutGroup * Fintype.card Γ.LevelGraphAut := rfl

/-- **Prong-equivalence Lagrange identity**:
`Nat.card (ProngEquivClass Γ) * Nat.card (levelRotationHom Γ).range = Γ.prongProduct`. -/
theorem card_prongEquivClass_mul_card_range :
    Nat.card Γ.ProngEquivClass * Nat.card Γ.levelRotationHom.range = Γ.prongProduct := by
  have hlag := AddSubgroup.card_mul_index Γ.levelRotationHom.range
  rw [Nat.card_eq_fintype_card (α := Γ.ProngGroup), Γ.card_prongGroup, mul_comm] at hlag
  simpa [AddSubgroup.index] using hlag

/-- An enhanced level graph `Γ` **has no long edges** if every vertical edge connects consecutive
depths (`Nat.dist d₀ d₁ = 1`). -/
def HasNoLongEdges : Prop :=
  ∀ e : G.Edge, Γ.IsVerticalEdge e →
    Nat.dist (Γ.depth (G.endpoint e 0)).1 (Γ.depth (G.endpoint e 1)).1 = 1

/-- Every 2-level enhanced level graph (`Γ.numPassages = 1`) has no long edges. -/
theorem hasNoLongEdges_of_numPassages_eq_one (hL : Γ.numPassages = 1) : Γ.HasNoLongEdges := by
  intro e hv
  have hne : (Γ.depth (G.endpoint e 0)).1 ≠ (Γ.depth (G.endpoint e 1)).1 := fun h ↦ hv (Fin.ext h)
  have := (Γ.depth (G.endpoint e 0)).2; have := (Γ.depth (G.endpoint e 1)).2; rw [Nat.dist]; omega

private lemma HasNoLongEdges.crossesPassage_iff_and_lt {Γ : EnhancedLevelGraph G ord}
    (hnl : Γ.HasNoLongEdges) {e : G.Edge} (hv : Γ.IsVerticalEdge e) :
    min (Γ.depth (G.endpoint e 0)).1 (Γ.depth (G.endpoint e 1)).1 < Γ.numPassages ∧
      ∀ p : Fin Γ.numPassages, Γ.CrossesPassage e p ↔
        p.1 = min (Γ.depth (G.endpoint e 0)).1 (Γ.depth (G.endpoint e 1)).1 := by
  have hdist := hnl e hv
  have hne : (Γ.depth (G.endpoint e 0)).1 ≠ (Γ.depth (G.endpoint e 1)).1 := fun h ↦ hv (Fin.ext h)
  have := (Γ.depth (G.endpoint e 0)).2; have := (Γ.depth (G.endpoint e 1)).2
  rw [Nat.dist] at hdist
  refine ⟨by omega, fun p ↦ ?_⟩; rw [CrossesPassage, Fin.val_min, Fin.val_max]; omega

/-- Under `HasNoLongEdges`, a level rotation lies in `Γ.twistGroup` iff each coordinate `a p` is
divisible by `Γ.passageLcm p`. -/
theorem HasNoLongEdges.mem_twistGroup_iff {Γ : EnhancedLevelGraph G ord}
    (hnl : Γ.HasNoLongEdges) {a : Fin Γ.numPassages → ℤ} :
    a ∈ Γ.twistGroup ↔ ∀ p : Fin Γ.numPassages, (Γ.passageLcm p : ℤ) ∣ a p := by
  rw [Γ.mem_twistGroup_iff]
  let pOf : Γ.verticalEdgeFinset → Fin Γ.numPassages := fun e ↦
    ⟨_, (hnl.crossesPassage_iff_and_lt (mem_verticalEdgeFinset_iff.mp e.2)).1⟩
  have hsum : ∀ e : Γ.verticalEdgeFinset,
      ∑ p ∈ Finset.univ.filter (Γ.CrossesPassage e.1), a p = a (pOf e) := fun e ↦ by
    rw [show Finset.univ.filter (Γ.CrossesPassage e.1) = {pOf e} from by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, pOf]
      exact (hnl.crossesPassage_iff_and_lt (mem_verticalEdgeFinset_iff.mp e.2)).2 p,
      Finset.sum_singleton]
  refine ⟨fun h p ↦ Int.natCast_dvd.mpr (Finset.lcm_dvd fun e he ↦ ?_), fun h e ↦ ?_⟩
  · obtain ⟨hv, hcr⟩ := Finset.mem_filter.mp he
    have hp := ((hnl.crossesPassage_iff_and_lt (mem_verticalEdgeFinset_iff.mp hv)).2 p).mp hcr
    have hd := h ⟨e, hv⟩; rw [hsum ⟨e, hv⟩, show pOf ⟨e, hv⟩ = p from Fin.ext hp.symm] at hd
    exact Int.natCast_dvd.mp hd
  · rw [hsum e]
    exact (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm (Finset.mem_filter.mpr ⟨e.2,
      ((hnl.crossesPassage_iff_and_lt (mem_verticalEdgeFinset_iff.mp e.2)).2 (pOf e)).mpr
        rfl⟩))).trans (h (pOf e))

/-- Under `HasNoLongEdges`, `Γ.simpleTwistGroup = Γ.twistGroup`. -/
theorem HasNoLongEdges.simpleTwistGroup_eq_twistGroup {Γ : EnhancedLevelGraph G ord}
    (hnl : Γ.HasNoLongEdges) : Γ.simpleTwistGroup = Γ.twistGroup := by
  refine le_antisymm Γ.simpleTwistGroup_le_twistGroup fun a ha ↦ ?_
  have hdiv := hnl.mem_twistGroup_iff.mp ha
  rw [show a = ∑ p : Fin Γ.numPassages, Pi.single p (a p) from by
    ext q; simp [Finset.sum_apply, Pi.single_apply]]
  refine AddSubgroup.sum_mem _ fun p _ ↦ Γ.single_mem_simpleTwistGroup
    (hnl.mem_twistGroup_iff.mpr fun q ↦ ?_)
  by_cases hqp : q = p <;> [subst hqp; skip]; exacts [by simpa using hdiv q, by simp [hqp]]

/-- Under `HasNoLongEdges`, `GhostAutGroup Γ` is trivial (`Subsingleton`). -/
theorem HasNoLongEdges.subsingleton_ghostAutGroup {Γ : EnhancedLevelGraph G ord}
    (hnl : Γ.HasNoLongEdges) : Subsingleton Γ.GhostAutGroup := by
  have htop : Γ.simpleTwistGroup.addSubgroupOf Γ.twistGroup = ⊤ := by
    rw [hnl.simpleTwistGroup_eq_twistGroup]; exact AddSubgroup.addSubgroupOf_self _
  refine ⟨fun x y ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on; induction y using QuotientAddGroup.induction_on
  rw [QuotientAddGroup.eq, htop]; trivial

/-- Under `HasNoLongEdges`, `Nat.card Γ.GhostAutGroup = 1`. -/
theorem HasNoLongEdges.card_ghostAutGroup_eq_one {Γ : EnhancedLevelGraph G ord}
    (hnl : Γ.HasNoLongEdges) : Nat.card Γ.GhostAutGroup = 1 :=
  @Nat.card_unique _ ⟨0⟩ hnl.subsingleton_ghostAutGroup

/-- Under `HasNoLongEdges`, `Γ.levelRotationHom.range` has cardinality `∏ p, Γ.passageLcm p`. -/
theorem HasNoLongEdges.card_range_levelRotationHom {Γ : EnhancedLevelGraph G ord}
    (hnl : Γ.HasNoLongEdges) :
    Nat.card Γ.levelRotationHom.range = ∏ p : Fin Γ.numPassages, Γ.passageLcm p := by
  have hsurj : Function.Surjective (passageModHom Γ) := fun y ↦ by
    choose f hf using fun p ↦ ZMod.intCast_surjective (y p); exact ⟨f, funext hf⟩
  have hker : (passageModHom Γ).ker = Γ.levelRotationHom.ker := by
    ext a; rw [← twistGroup_def, hnl.mem_twistGroup_iff, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun p ↦ ZMod.intCast_zmod_eq_zero_iff_dvd (a p) (Γ.passageLcm p)
  have e := (QuotientAddGroup.quotientKerEquivRange Γ.levelRotationHom).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (passageModHom Γ) hsurj))
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  exact Finset.prod_congr rfl fun p _ ↦ ZMod.card (Γ.passageLcm p)

/-- **Passage factorization of `openProjDegree`**: under `HasNoLongEdges`,
`Γ.openProjDegree = ∏ p : Fin Γ.numPassages, Γ.passageProduct p / Γ.passageLcm p`. -/
theorem HasNoLongEdges.openProjDegree_eq_prod {Γ : EnhancedLevelGraph G ord}
    (hnl : Γ.HasNoLongEdges) :
    Γ.openProjDegree = ∏ p : Fin Γ.numPassages, Γ.passageProduct p / Γ.passageLcm p := by
  have hlag := Γ.card_prongEquivClass_mul_card_range
  rw [← openProjDegree_def, hnl.card_range_levelRotationHom] at hlag
  have hprod : Γ.prongProduct = ∏ p : Fin Γ.numPassages, Γ.passageProduct p := by
    rw [prongProduct_def, ← show Finset.univ.biUnion Γ.passageEdgeFinset = Γ.verticalEdgeFinset
      from by
        ext e; simp only [mem_biUnion, mem_univ, true_and, passageEdgeFinset, mem_filter]
        refine ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ?_⟩
        have hve := (hnl.crossesPassage_iff_and_lt (mem_verticalEdgeFinset_iff.mp hv))
        exact ⟨⟨_, hve.1⟩, hv, (hve.2 _).mpr rfl⟩,
      Finset.prod_biUnion fun p _ q _ hpq ↦ Finset.disjoint_left.mpr fun e hp hq ↦ by
        have hve := hnl.crossesPassage_iff_and_lt
          (mem_verticalEdgeFinset_iff.mp (Finset.mem_filter.mp hp).1)
        exact hpq (Fin.ext (((hve.2 p).mp (Finset.mem_filter.mp hp).2).trans
          ((hve.2 q).mp (Finset.mem_filter.mp hq).2).symm))]; rfl
  have hmul : (∏ p : Fin Γ.numPassages, Γ.passageProduct p / Γ.passageLcm p) *
      (∏ p : Fin Γ.numPassages, Γ.passageLcm p) = Γ.prongProduct := by
    rw [← Finset.prod_mul_distrib, hprod]
    exact Finset.prod_congr rfl fun p _ ↦ Nat.div_mul_cancel (Γ.passageLcm_dvd_passageProduct p)
  exact Nat.eq_of_mul_eq_mul_right (Finset.one_le_prod fun p _ ↦ Γ.one_le_passageLcm p)
    (hlag.trans hmul.symm)

/-- On any two-level graph (`numPassages = 1`), `Nat.card Γ.levelRotationHom.range = Γ.levelLcm`. -/
theorem card_range_levelRotationHom_of_numPassages_eq_one (hL : Γ.numPassages = 1) :
    Nat.card Γ.levelRotationHom.range = Γ.levelLcm := by
  have hnl := Γ.hasNoLongEdges_of_numPassages_eq_one hL
  rw [hnl.card_range_levelRotationHom]
  let p0 : Fin Γ.numPassages := ⟨0, by omega⟩
  rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ p0, fun p _ ↦ Fin.ext (by omega)⟩,
    Finset.prod_singleton, passageLcm, levelLcm_def]; congr 1
  refine Finset.filter_true_of_mem fun e he ↦ ?_
  have hve := hnl.crossesPassage_iff_and_lt (mem_verticalEdgeFinset_iff.mp he)
  have := hve.1; exact (hve.2 p0).mpr (by change 0 = _; omega)

/-- On any two-level graph (`numPassages = 1`), `Γ.openProjDegree = Γ.prongProduct / Γ.levelLcm`. -/
theorem openProjDegree_of_numPassages_eq_one (hL : Γ.numPassages = 1) :
    Γ.openProjDegree = Γ.prongProduct / Γ.levelLcm := by
  have hlag := Γ.card_prongEquivClass_mul_card_range
  rw [← openProjDegree_def, Γ.card_range_levelRotationHom_of_numPassages_eq_one hL] at hlag
  exact Nat.eq_of_mul_eq_mul_right Γ.one_le_levelLcm
    (hlag.trans (Nat.div_mul_cancel Γ.levelLcm_dvd_prongProduct).symm)

/-- **Two-level boundary correspondence degree ratio**: for `Γ.numPassages = 1`,
`(openProjDegree : ℚ) / (openCoverDegree : ℚ) = prongProduct / (levelLcm * card LevelGraphAut)`. -/
theorem openProjDegree_div_openCoverDegree_of_numPassages_eq_one (hL : Γ.numPassages = 1) :
    (Γ.openProjDegree : ℚ) / (Γ.openCoverDegree : ℚ) =
      (Γ.prongProduct : ℚ) / ((Γ.levelLcm : ℚ) * (Fintype.card Γ.LevelGraphAut : ℚ)) := by
  have hnl := Γ.hasNoLongEdges_of_numPassages_eq_one hL
  have hlcm_ne : (Γ.levelLcm : ℚ) ≠ 0 :=
    by exact_mod_cast (Nat.pos_iff_ne_zero.mp Γ.one_le_levelLcm)
  have hdivQ : ((Γ.prongProduct / Γ.levelLcm : ℕ) : ℚ) = (Γ.prongProduct : ℚ) / (Γ.levelLcm : ℚ) :=
    (eq_div_iff hlcm_ne).mpr (by exact_mod_cast Nat.div_mul_cancel Γ.levelLcm_dvd_prongProduct)
  rw [Γ.openProjDegree_of_numPassages_eq_one hL, openCoverDegree_def,
    hnl.card_ghostAutGroup_eq_one, one_mul, hdivQ, div_div]
end EnhancedLevelGraph
end ProngAndGhostGroups

section Witnesses
/-- Non-vacuity and separation witness for `TwistedResidue` and `SatisfiesGRC`: a single-level
genus-`0` graph admits nonzero opposite leg residues `(1, -1)` on two simple poles `![-1, -1]`
satisfying `SatisfiesGRC {univ}` while failing `SatisfiesGRC {{0}, {1}}`. -/
theorem exists_twistedResidue_satisfiesGRC_and_not_singleton :
    ∃ (G : DualGraph.{0, 0} (Fin 2)) (Γ : EnhancedLevelGraph G ![-1, -1]) (ρ : TwistedResidue Γ ℤ),
      ρ.legRes 0 = 1 ∧ ρ.SatisfiesGRC {Finset.univ} ∧ ¬ ρ.SatisfiesGRC {{0}, {1}} := by
  let G : DualGraph.{0, 0} (Fin 2) :=
    { Vertex := Unit, Edge := Empty, genus := fun _ ↦ 0, marking := fun _ ↦ (),
      endpoint := fun e ↦ Empty.elim e, connected := fun _ _ ↦ .refl }
  let Γ : EnhancedLevelGraph G ![-1, -1] :=
    { numPassages := 0, depth := fun _ ↦ 0,
      surjective_depth := fun d ↦ ⟨(), Fin.ext (Nat.lt_one_iff.mp d.2).symm⟩,
      enhancement := fun e ↦ Empty.elim e, enhancement_pos_of_ne := fun e ↦ Empty.elim e,
      enhancement_eq_zero_of_eq := fun e ↦ Empty.elim e,
      vertexCanonicalBalance := fun v ↦ by cases v; decide }
  let ρ : TwistedResidue Γ ℤ :=
    { halfEdgeRes := fun h ↦ Empty.elim h.1, legRes := ![1, -1],
      legRes_eq_zero_of_nonneg := fun a ha ↦ by fin_cases a <;> exact absurd ha (by decide),
      vertex_sum_res := fun v ↦ by cases v; decide,
      horizontal_balancing := fun e ↦ Empty.elim e, vertical_upper_zero := fun e ↦ Empty.elim e }
  refine ⟨G, Γ, ρ, rfl, fun k Y S ⟨hY, hS, _, _, _⟩ ↦ ?_, fun hsing ↦
    absurd (hsing.legRes_eq_zero_of_numPassages_eq_zero rfl
      (fun a _ ↦ by fin_cases a <;> decide) 0) (by decide)⟩
  have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.2)
  have hY0 : Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    have := hY v hv; rw [hk] at this; exact Nat.not_lt_zero _ this
  subst hk hY0
  have h0 : (∑ h ∈ Finset.univ.filter (fun h : G.Edge × Fin 2 ↦
      Γ.depth (G.endpoint h.1 h.2) = 0 ∧ G.endpoint h.1 h.2.rev ∈ (∅ : Finset G.Vertex)),
      ρ.halfEdgeRes h) = 0 := by simp
  rw [h0, zero_add]
  exact Finset.sum_eq_zero fun R hR ↦ by rw [Finset.mem_singleton.mp (hS hR)]; rfl

/-- Three-vertex, 3-edge dual graph (`g = 2, 0, 0`, `ord = ![1, 3]`, edges `0–1`, `1–2`, `0–2`). -/
abbrev longEdgeGraph : DualGraph.{0, 0} (Fin 2) where
  Vertex := Fin 3; Edge := Fin 3; genus := ![2, 0, 0]; marking := ![0, 2]
  endpoint | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2 | 2, 0 => 0 | 2, 1 => 2
  connected v w := by
    fin_cases v <;> fin_cases w
    exacts [.refl, .single ⟨0, .inl ⟨rfl, rfl⟩⟩, .single ⟨2, .inl ⟨rfl, rfl⟩⟩,
      .single ⟨0, .inr ⟨rfl, rfl⟩⟩, .refl, .single ⟨1, .inl ⟨rfl, rfl⟩⟩,
      .single ⟨2, .inr ⟨rfl, rfl⟩⟩, .single ⟨1, .inr ⟨rfl, rfl⟩⟩, .refl]

/-- Explicit `[Nontrivial]` 3-level enhanced level graph with long-edge enhancement `κ₀₂ = 2`. -/
abbrev longEdgeThreeLevel : EnhancedLevelGraph longEdgeGraph ![1, 3] where
  numPassages := 2; depth := id; surjective_depth := Function.surjective_id
  enhancement := ![1, 1, 2]
  enhancement_pos_of_ne e _ := by fin_cases e <;> decide
  enhancement_eq_zero_of_eq e h := by fin_cases e <;> exact absurd h (by decide)
  vertexCanonicalBalance v := by fin_cases v <;> decide

/-- Negative witness: `longEdgeThreeLevel` violates `HasNoLongEdges` via edge `0 → 2`. -/
theorem not_hasNoLongEdges_longEdgeThreeLevel : ¬ longEdgeThreeLevel.HasNoLongEdges := by
  intro hnl; have h := hnl 2 (by decide); revert h; decide

/-- Characterization of `longEdgeThreeLevel.twistGroup` by `2 ∣ a 0 + a 1`. -/
theorem mem_twistGroup_longEdgeThreeLevel_iff (a : Fin 2 → ℤ) :
    a ∈ longEdgeThreeLevel.twistGroup ↔ (2 : ℤ) ∣ a 0 + a 1 := by
  rw [longEdgeThreeLevel.mem_twistGroup_iff]
  have hfilt : Finset.univ.filter (longEdgeThreeLevel.CrossesPassage 2) = Finset.univ := by decide
  refine ⟨fun h ↦ by have h2 := h ⟨2, by decide⟩; rw [hfilt, Fin.sum_univ_two] at h2; exact h2,
    fun h ⟨e, _⟩ ↦ ?_⟩
  fin_cases e; exacts [one_dvd _, one_dvd _, by
    change (2 : ℤ) ∣ ∑ p ∈ Finset.univ.filter (longEdgeThreeLevel.CrossesPassage 2), a p
    rw [hfilt, Fin.sum_univ_two]; exact h]

/-- Canonical additive isomorphism `GhostAutGroup longEdgeThreeLevel ≃+ ZMod 2`. -/
noncomputable def ghostAutGroupLongEdgeThreeLevelEquiv :
    longEdgeThreeLevel.GhostAutGroup ≃+ ZMod 2 := by
  let φ : longEdgeThreeLevel.twistGroup →+ ZMod 2 :=
    { toFun := fun x ↦ (x.1 0 : ZMod 2), map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  have hsurj : Function.Surjective φ := fun z ↦ by
    fin_cases z
    · exact ⟨0, by change ((0 : ℤ) : ZMod 2) = 0; rfl⟩
    · exact ⟨⟨![1, 1], (mem_twistGroup_longEdgeThreeLevel_iff _).mpr (by decide)⟩,
        by change ((1 : ℤ) : ZMod 2) = 1; rfl⟩
  have hker : φ.ker = longEdgeThreeLevel.simpleTwistGroup.addSubgroupOf
      longEdgeThreeLevel.twistGroup := by
    let H : AddSubgroup (Fin 2 → ℤ) :=
      { carrier := {x | (2 : ℤ) ∣ x 0 ∧ (2 : ℤ) ∣ x 1}, zero_mem' := ⟨dvd_zero _, dvd_zero _⟩,
        add_mem' := fun ⟨h0, h1⟩ ⟨h0', h1'⟩ ↦ ⟨dvd_add h0 h0', dvd_add h1 h1'⟩,
        neg_mem' := fun ⟨h0, h1⟩ ↦ ⟨dvd_neg.mpr h0, dvd_neg.mpr h1⟩ }
    have hle : longEdgeThreeLevel.simpleTwistGroup ≤ H :=
      (AddSubgroup.closure_le H).mpr fun x ⟨hxt, p, hp⟩ ↦ by
        have hsum := (mem_twistGroup_longEdgeThreeLevel_iff x).mp hxt
        fin_cases p <;> [have hx := hp 1 (by decide); have hx := hp 0 (by decide)]
        exacts [⟨by rw [hx, add_zero] at hsum; exact hsum, hx.symm ▸ dvd_zero _⟩,
          ⟨hx.symm ▸ dvd_zero _, by rw [hx, zero_add] at hsum; exact hsum⟩]
    ext ⟨a, ha⟩; rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    change (a 0 : ZMod 2) = 0 ↔ a ∈ longEdgeThreeLevel.simpleTwistGroup
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun h0 ↦ ?_, fun hs ↦ (hle hs).1⟩
    have h1 : (2 : ℤ) ∣ a 1 := by
      simpa using dvd_sub ((mem_twistGroup_longEdgeThreeLevel_iff a).mp ha) h0
    rw [show a = Pi.single 0 (a 0) + Pi.single 1 (a 1) from by ext i; fin_cases i <;> simp]
    exact AddSubgroup.add_mem _
      (longEdgeThreeLevel.single_mem_simpleTwistGroup
        ((mem_twistGroup_longEdgeThreeLevel_iff _).mpr (by simpa using h0)))
      (longEdgeThreeLevel.single_mem_simpleTwistGroup
        ((mem_twistGroup_longEdgeThreeLevel_iff _).mpr (by simpa using h1)))
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- **Sharpness of `HasNoLongEdges`**: `Nat.card (GhostAutGroup longEdgeThreeLevel) = 2 ≠ 1`. -/
theorem card_ghostAutGroup_longEdgeThreeLevel :
    Nat.card longEdgeThreeLevel.GhostAutGroup = 2 := by
  rw [Nat.card_congr ghostAutGroupLongEdgeThreeLevelEquiv.toEquiv, Nat.card_eq_fintype_card,
    ZMod.card]

/-- `[Nontrivial]` instance on `longEdgeThreeLevel.GhostAutGroup`. -/
scoped instance instNontrivialGhostAutGroupLongEdgeThreeLevel :
    Nontrivial longEdgeThreeLevel.GhostAutGroup := by
  have _ : Finite longEdgeThreeLevel.GhostAutGroup :=
    Finite.of_equiv (ZMod 2) ghostAutGroupLongEdgeThreeLevelEquiv.symm.toEquiv
  exact (Finite.one_lt_card_iff_nontrivial).mp
    (by rw [card_ghostAutGroup_longEdgeThreeLevel]; omega)
end Witnesses
end TauCeti.DualGraph
