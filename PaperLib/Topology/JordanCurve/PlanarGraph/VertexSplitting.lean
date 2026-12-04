module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PaperLib.Topology.JordanCurve.PlanarGraph.Subdivision

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Positivity
import PaperLib.Topology.Path.Arc

/-!
# Circular-Neighborhood Planar Vertex Splitting

This module establishes degree bounds and topological planarity permanence under single-vertex
circular-neighborhood splitting and simultaneous circular splitting across an independent set of
vertices into vertices of degree at most `3` under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.splitVertexPathGraph`, `PaperLib.SimpleGraph.splitVertexListGraph`:
  splitting a single vertex `v` along a neighbor bijection or neighbor list into a path of vertices
  of degree at most `3`.
* `PaperLib.SimpleGraph.IsCircularRayOrder`, `PaperLib.SimpleGraph.MultiSplitVert`,
  `PaperLib.SimpleGraph.multiSplitIndepGraph`: circular ray-order predicate around `ν v` and
  simultaneous path-splitting of an independent set of vertices.

## Main results

* `PaperLib.SimpleGraph.degree_splitVertexPathGraph_inl`,
  `PaperLib.SimpleGraph.degree_splitVertexPathGraph_inr_le_three`,
  `PaperLib.SimpleGraph.isTopologicallyPlanar_splitVertex_of_straightLinePlanar`,
  `PaperLib.SimpleGraph.isTopologicallyPlanar_splitVertex_list_of_straightLinePlanar`: degree bounds
  and topological planarity of single-vertex splitting.
* `PaperLib.SimpleGraph.isCircularRayOrder_of_length_le_three`,
  `PaperLib.SimpleGraph.isTopologicallyPlanar_multiSplitIndepGraph`: automatic circularity for at
  most `3` neighbors and simultaneous topological planarity of independent-set vertex splitting.

## References

* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017, Chapter 4.
* B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001.
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph Complex Function Set Topology

/-! ### 1. Private Segment and Ray Helpers -/

section PrivateHelpers

private lemma exists_pos_forall_finset {α : Type*} (s : Finset α) (P : α → ℝ → Prop)
    (hP : ∀ a ∈ s, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → P a ε) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ a ∈ s, P a ε := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, fun _ _ _ _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  | @insert a t _ ih =>
    obtain ⟨ε₁, hε₁, h1⟩ := hP a (Finset.mem_insert_self a t)
    obtain ⟨ε₂, hε₂, h2⟩ := ih (fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε0 hε b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbt
    · exact h1 ε hε0 (lt_of_lt_of_le hε (min_le_left _ _))
    · exact h2 ε hε0 (lt_of_lt_of_le hε (min_le_right _ _)) b hbt

private lemma segment_range_eq_segment (a b : ℂ) :
    Set.range (_root_.Path.segment a b) = segment ℝ a b :=
  _root_.Path.range_segment a b

private lemma segment_image_Ioo_eq_openSegment (a b : ℂ) :
    _root_.Path.segment a b '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ a b := by
  ext z
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr ht1, ht0, sub_add_cancel _ _, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · rintro ⟨r1, r2, hr1, hr2, hr12, rfl⟩
    have hr2_lt : r2 < 1 := by linarith
    refine ⟨⟨r2, hr2.le, hr2_lt.le⟩, ⟨hr2, hr2_lt⟩, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    have hr1_eq : 1 - r2 = r1 := by linarith
    simp only [hr1_eq]

private lemma isCompact_segment_complex (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [← segment_range_eq_segment]
  exact isCompact_range (_root_.Path.segment a b).continuous

private lemma unit_ne_of_disjoint_openSegment {c a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hdisj : Disjoint (openSegment ℝ c (c + a)) (openSegment ℝ c (c + b))) :
    ‖a‖⁻¹ • a ≠ ‖b‖⁻¹ • b := by
  intro heq
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hb_eq : b = (‖b‖ / ‖a‖) • a := by
    have h1 := congrArg (fun z : ℂ ↦ ‖b‖ • z) heq
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hbn.ne', one_smul] at h1
    rw [div_eq_mul_inv]; exact h1.symm
  let t₁ : ℝ := min (1 / 2) (‖b‖ / (2 * ‖a‖))
  let t₂ : ℝ := (‖a‖ / ‖b‖) * t₁
  have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (div_pos hbn (by positivity))
  have ht₁_lt : t₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht₂_pos : 0 < t₂ := mul_pos (div_pos han hbn) ht₁_pos
  have ht₂_lt : t₂ < 1 := by
    have h1 : t₁ ≤ ‖b‖ / (2 * ‖a‖) := min_le_right _ _
    have h2 : t₂ ≤ (‖a‖ / ‖b‖) * (‖b‖ / (2 * ‖a‖)) :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg han.le hbn.le)
    have h3 : (‖a‖ / ‖b‖) * (‖b‖ / (2 * ‖a‖)) = 1 / 2 := by field_simp [han.ne', hbn.ne']
    linarith
  have hpt_eq : c + t₁ • a = c + t₂ • b := by
    rw [hb_eq, smul_smul]; congr 1; congr 1; dsimp only [t₂]; field_simp [han.ne', hbn.ne']
  have h1 : c + t₁ • a ∈ openSegment ℝ c (c + a) :=
    ⟨1 - t₁, t₁, sub_pos.mpr ht₁_lt, ht₁_pos, sub_add_cancel _ _,
      by rw [sub_smul, one_smul, smul_add]; abel⟩
  have h2 : c + t₁ • a ∈ openSegment ℝ c (c + b) := by
    rw [hpt_eq]
    exact ⟨1 - t₂, t₂, sub_pos.mpr ht₂_lt, ht₂_pos, sub_add_cancel _ _,
      by rw [sub_smul, one_smul, smul_add]; abel⟩
  exact Set.disjoint_left.mp hdisj h1 h2

end PrivateHelpers

/-! ### 2. Single-Vertex and Simultaneous Independent-Set Circular Splitting -/

section VertexSplitting

variable {V : Type*}

/-- Graph obtained from `G` by splitting a vertex `v` along an ordering
`order : Fin d ≃ G.neighborSet v` of its neighbors into a path `0 — 1 — ⋯ — (d - 1)`, where each
split vertex `j : Fin d` is adjacent to `(order j).1`. -/
def splitVertexPathGraph (G : _root_.SimpleGraph V) (v : V) {d : ℕ}
    (order : Fin d ≃ G.neighborSet v) :
    _root_.SimpleGraph ({x : V // x ≠ v} ⊕ Fin d) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x.1 y.1
    | Sum.inl x, Sum.inr j => x.1 = (order j).1
    | Sum.inr i, Sum.inl y => y.1 = (order i).1
    | Sum.inr i, Sum.inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨by
    rintro (x | i) (y | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | i) h
    · exact G.loopless.irrefl x.1 h
    · omega⟩

/-- Adjacency between preserved vertices in `PaperLib.SimpleGraph.splitVertexPathGraph`. -/
@[simp, grind =]
theorem splitVertexPathGraph_adj_inl_inl (G : _root_.SimpleGraph V) (v : V) {d : ℕ}
    (order : Fin d ≃ G.neighborSet v) (x y : {x : V // x ≠ v}) :
    (splitVertexPathGraph G v order).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x.1 y.1 := Iff.rfl

/-- Adjacency between a preserved vertex and a split vertex in
`PaperLib.SimpleGraph.splitVertexPathGraph`. -/
@[simp, grind =]
theorem splitVertexPathGraph_adj_inl_inr (G : _root_.SimpleGraph V) (v : V) {d : ℕ}
    (order : Fin d ≃ G.neighborSet v) (x : {x : V // x ≠ v}) (j : Fin d) :
    (splitVertexPathGraph G v order).Adj (Sum.inl x) (Sum.inr j) ↔ x.1 = (order j).1 := Iff.rfl

/-- Adjacency between a split vertex and a preserved vertex in
`PaperLib.SimpleGraph.splitVertexPathGraph`. -/
@[simp, grind =]
theorem splitVertexPathGraph_adj_inr_inl (G : _root_.SimpleGraph V) (v : V) {d : ℕ}
    (order : Fin d ≃ G.neighborSet v) (i : Fin d) (y : {x : V // x ≠ v}) :
    (splitVertexPathGraph G v order).Adj (Sum.inr i) (Sum.inl y) ↔ y.1 = (order i).1 := Iff.rfl

/-- Adjacency along the split path in `PaperLib.SimpleGraph.splitVertexPathGraph`. -/
@[simp, grind =]
theorem splitVertexPathGraph_adj_inr_inr (G : _root_.SimpleGraph V) (v : V) {d : ℕ}
    (order : Fin d ≃ G.neighborSet v) (i j : Fin d) :
    (splitVertexPathGraph G v order).Adj (Sum.inr i) (Sum.inr j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

instance instDecidableRelSplitVertexPathGraphAdj (G : _root_.SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (v : V) {d : ℕ} (order : Fin d ≃ G.neighborSet v) :
    DecidableRel (splitVertexPathGraph G v order).Adj
  | Sum.inl x, Sum.inl y => inferInstanceAs (Decidable (G.Adj x.1 y.1))
  | Sum.inl x, Sum.inr j => inferInstanceAs (Decidable (x.1 = (order j).1))
  | Sum.inr i, Sum.inl y => inferInstanceAs (Decidable (y.1 = (order i).1))
  | Sum.inr i, Sum.inr j => inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

/-- Every preserved vertex `x ≠ v` keeps its exact degree in
`PaperLib.SimpleGraph.splitVertexPathGraph`. -/
theorem degree_splitVertexPathGraph_inl [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (v : V) {d : ℕ} (order : Fin d ≃ G.neighborSet v)
    (x : {x : V // x ≠ v}) :
    (splitVertexPathGraph G v order).degree (Sum.inl x) = G.degree x.1 := by
  let e : (splitVertexPathGraph G v order).neighborSet (Sum.inl x) ≃ G.neighborSet x.1 :=
    { toFun := fun
        | ⟨Sum.inl y, h⟩ => ⟨y.1, h⟩
        | ⟨Sum.inr j, h⟩ => ⟨v, by
            change x.1 = (order j).1 at h; rw [h]; exact (order j).2.symm⟩
      invFun := fun ⟨w, hw⟩ ↦
        if hwv : w = v then ⟨Sum.inr (order.symm ⟨x.1, (hwv ▸ hw).symm⟩), by simp⟩
        else ⟨Sum.inl ⟨w, hwv⟩, hw⟩
      left_inv := by
        rintro ⟨y | j, hy⟩
        · simp [y.2]
        · change x.1 = (order j).1 at hy
          simp only [↓reduceDIte]
          exact Subtype.ext (congrArg Sum.inr (order.symm_apply_eq.mpr (Subtype.ext hy)))
      right_inv := by
        rintro ⟨w, hw⟩
        by_cases hwv : w = v
        · subst hwv; simp
        · simp [hwv] }
  rw [← G.card_neighborSet_eq_degree, ← _root_.SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr e

/-- Every new split vertex `i : Fin d` has degree at most `3` in
`PaperLib.SimpleGraph.splitVertexPathGraph`. -/
theorem degree_splitVertexPathGraph_inr_le_three [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (v : V) {d : ℕ}
    (order : Fin d ≃ G.neighborSet v) (i : Fin d) :
    (splitVertexPathGraph G v order).degree (Sum.inr i) ≤ 3 := by
  let f : (splitVertexPathGraph G v order).neighborSet (Sum.inr i) → Fin 3 := fun
    | ⟨Sum.inl _, _⟩ => 0
    | ⟨Sum.inr j, _⟩ => if j.val + 1 = i.val then 1 else 2
  have hf : Injective f := by
    rintro ⟨(x | j₁), h₁⟩ ⟨(y | j₂), h₂⟩ heq
    · change x.1 = (order i).1 at h₁; change y.1 = (order i).1 at h₂
      exact Subtype.ext (congrArg Sum.inl (Subtype.ext (h₁.trans h₂.symm)))
    · dsimp only [f] at heq; split_ifs at heq <;> exact absurd heq (by decide)
    · dsimp only [f] at heq; split_ifs at heq <;> exact absurd heq (by decide)
    · rw [mem_neighborSet, splitVertexPathGraph_adj_inr_inr] at h₁ h₂
      dsimp only [f] at heq
      split_ifs at heq with h1 h2 h2
      · exact Subtype.ext (congrArg Sum.inr (Fin.ext (by omega)))
      · exact absurd heq (by decide)
      · exact absurd heq (by decide)
      · have h1' : i.val + 1 = j₁.val := h₁.resolve_right h1
        have h2' : i.val + 1 = j₂.val := h₂.resolve_right h2
        exact Subtype.ext (congrArg Sum.inr (Fin.ext (by omega)))
  rw [← _root_.SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_le_of_injective f hf).trans (by simp)

private lemma norm_real_smul_exp_mul_I {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖r • Complex.exp ((θ : ℂ) * I)‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma arg_real_smul_exp_mul_I {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg (r • Complex.exp ((θ : ℂ) * I)) = θ := by
  rw [Complex.real_smul, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

private lemma convexComb_mem_Ioc {a b t : ℝ} (ha : a ∈ Set.Ioc (-Real.pi) Real.pi)
    (hb : b ∈ Set.Ioc (-Real.pi) Real.pi) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * a + t * b ∈ Set.Ioc (-Real.pi) Real.pi := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  constructor
  · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using ha.1
    · have h1 : (1 - t) * (-Real.pi) ≤ (1 - t) * a := mul_le_mul_of_nonneg_left ha.1.le h1t
      have h2 : t * (-Real.pi) < t * b := mul_lt_mul_of_pos_left hb.1 ht_pos
      linarith
  · have h1 : (1 - t) * a ≤ (1 - t) * Real.pi := mul_le_mul_of_nonneg_left ha.2 h1t
    have h2 : t * b ≤ t * Real.pi := mul_le_mul_of_nonneg_left hb.2 ht0
    linarith

private lemma unit_eq_exp_arg_mul_I {z : ℂ} (hz : z ≠ 0) :
    ‖z‖⁻¹ • z = Complex.exp ((z.arg : ℂ) * I) := by
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [← Complex.real_smul, smul_smul, inv_mul_cancel₀ hnorm, one_smul]

/-- **Vertex splitting from straight-line planarity**: for any finite straight-line planar graph
`G` and any vertex `v : V`, there exists a linear ordering `order : Fin (G.degree v) ≃
G.neighborSet v` of the neighbors of `v` such that `splitVertexPathGraph G v order` is
topologically planar. -/
theorem isTopologicallyPlanar_splitVertex_of_straightLinePlanar [Finite V]
    {G : _root_.SimpleGraph V} (hG : HasStraightLineDrawing G) (v : V) [Fintype (G.neighborSet v)] :
    ∃ order : Fin (G.degree v) ≃ G.neighborSet v,
      (splitVertexPathGraph G v order).IsTopologicallyPlanar := by
  have : Fintype V := Fintype.ofFinite V
  have hcardNbr : Fintype.card (G.neighborSet v) = G.degree v := G.card_neighborSet_eq_degree v
  by_cases hd0 : G.degree v = 0
  · let order : Fin (G.degree v) ≃ G.neighborSet v :=
      (Fintype.equivFinOfCardEq hcardNbr).symm
    have hbot : ∀ i : Fin (G.degree v), False := fun i ↦ Nat.not_lt_zero i.val (hd0 ▸ i.isLt)
    let f : Copy (splitVertexPathGraph G v order) G :=
      { toHom :=
          { toFun := Sum.elim Subtype.val (fun i ↦ (hbot i).elim)
            map_rel' := by
              rintro (x | i) (y | j) h
              exacts [h, (hbot j).elim, (hbot i).elim, (hbot i).elim] }
        injective' := by
          rintro (x | i) (y | j) h
          exacts [congrArg Sum.inl (Subtype.ext h), (hbot j).elim, (hbot i).elim, (hbot i).elim] }
    exact ⟨order, f.isTopologicallyPlanar hG.isTopologicallyPlanar⟩
  · obtain ⟨ν, hD⟩ := hG
    let d := G.degree v
    let ang : G.neighborSet v → ℝ := fun w ↦ Complex.arg (ν w.1 - ν v)
    have hang_inj : Injective ang := by
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
      by_contra hne
      have hw12 : w₁ ≠ w₂ := fun h ↦ hne (Subtype.ext h)
      have hsne : s(v, w₁) ≠ s(v, w₂) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun e ↦ hw12 e.2) (fun e ↦ hw₂.ne e.1)
      have hdisj : Disjoint (openSegment ℝ (ν v) (ν v + (ν w₁ - ν v)))
          (openSegment ℝ (ν v) (ν v + (ν w₂ - ν v))) := by
        simpa only [add_sub_cancel, ← segment_image_Ioo_eq_openSegment] using
          hD.disjoint_image_Ioo hw₁ hw₂ hsne
      have hz₁ : ν w₁ - ν v ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hw₁.ne.symm)
      have hz₂ : ν w₂ - ν v ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hw₂.ne.symm)
      have hunit := unit_ne_of_disjoint_openSegment hz₁ hz₂ hdisj
      rw [unit_eq_exp_arg_mul_I hz₁, unit_eq_exp_arg_mul_I hz₂] at hunit
      exact hunit (congrArg (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * I)) heq)
    let S : Finset ℝ := Finset.univ.image ang
    have hScard : S.card = d :=
      (Finset.card_image_of_injective Finset.univ hang_inj).trans
        (Finset.card_univ.trans hcardNbr)
    let iso : Fin d ≃o S := S.orderIsoOfFin hScard
    let eAng : G.neighborSet v ≃ S :=
      Equiv.ofBijective (fun w ↦ ⟨ang w, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩)
        ⟨fun _ _ h ↦ hang_inj (congrArg Subtype.val h),
         fun ⟨_, hy⟩ ↦ by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨w, rfl⟩⟩
    let order : Fin d ≃ G.neighborSet v := iso.toEquiv.trans eAng.symm
    let α : Fin d → ℝ := fun i ↦ ang (order i)
    have hα_strictMono : StrictMono α := fun i j hij ↦ by
      have h1 : (eAng (order i) : ℝ) = (iso i : ℝ) := by simp [order]
      have h2 : (eAng (order j) : ℝ) = (iso j : ℝ) := by simp [order]
      change (eAng (order i) : ℝ) < (eAng (order j) : ℝ)
      rw [h1, h2]; exact iso.strictMono hij
    have hα_mem : ∀ i : Fin d, α i ∈ Set.Ioc (-Real.pi) Real.pi := fun i ↦ Complex.arg_mem_Ioc _
    have hr_exists : ∃ r > 0,
        (∀ x : V, x ≠ v → r < ‖ν x - ν v‖) ∧
        (∀ a b : V, G.Adj a b → a ≠ v → b ≠ v →
          Disjoint (Metric.closedBall (ν v) r) (segment ℝ (ν a) (ν b))) := by
      classical
      have hv_rad : ∃ r₁ > 0, ∀ x : V, x ≠ v → r₁ < ‖ν x - ν v‖ := by
        let δ₁ : V → ℝ := fun x ↦ if _ : x = v then 1 else ‖ν x - ν v‖
        let m₁ : ℝ := Finset.univ.inf' ⟨v, Finset.mem_univ v⟩ δ₁
        have hm₁_pos : 0 < m₁ := (Finset.lt_inf'_iff _).mpr fun x _ ↦ by
          dsimp only [δ₁]; split_ifs with h
          · exact zero_lt_one
          · exact norm_pos_iff.mpr (sub_ne_zero.mpr (hD.injective_vertex.ne h))
        refine ⟨m₁ / 2, half_pos hm₁_pos, fun x hxv ↦ ?_⟩
        have hle : m₁ ≤ δ₁ x := Finset.inf'_le δ₁ (Finset.mem_univ x)
        have hδx : δ₁ x = ‖ν x - ν v‖ := dite_eq_right hxv
        linarith [half_lt_self hm₁_pos]
      have he_rad : ∃ r₂ > 0, ∀ a b : V, G.Adj a b → a ≠ v → b ≠ v →
          Disjoint (Metric.closedBall (ν v) r₂) (segment ℝ (ν a) (ν b)) := by
        let S₂ : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v
        obtain ⟨ε₂, hε₂, hall⟩ := exists_pos_forall_finset S₂ _ fun p hp ↦ by
          have h := (Finset.mem_filter.mp hp).2
          have hnot : ν v ∉ segment ℝ (ν p.1) (ν p.2) := by
            rw [← segment_range_eq_segment]
            exact hD.vertex_notMem_range h.1 h.2.1.symm h.2.2.symm
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
            (isCompact_segment_complex (ν p.1) (ν p.2)).isClosed.isOpen_compl (ν v) hnot
          exact ⟨δ, hδ, fun ε _ hlt ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦
            hball (Metric.closedBall_subset_ball hlt hz1) hz2⟩
        exact ⟨ε₂ / 2, half_pos hε₂, fun a b hab hav hbv ↦
          hall (ε₂ / 2) (half_pos hε₂) (half_lt_self hε₂) (a, b)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hav, hbv⟩)⟩
      obtain ⟨r₁, hr₁, h1⟩ := hv_rad; obtain ⟨r₂, hr₂, h2⟩ := he_rad
      exact ⟨min r₁ r₂, lt_min hr₁ hr₂,
        fun x hxv ↦ lt_of_le_of_lt (min_le_left _ _) (h1 x hxv),
        fun a b hab hav hbv ↦ (h2 a b hab hav hbv).mono_left
          (Metric.closedBall_subset_closedBall (min_le_right _ _))⟩
    obtain ⟨r, hr_pos, hr_verts, hr_edges⟩ := hr_exists
    let ρ : ℝ := r / 2; have hρ_pos : 0 < ρ := half_pos hr_pos
    have hρ_lt_r : ρ < r := half_lt_self hr_pos
    let ζ : Fin d → ℂ := fun i ↦ ν v + ρ • Complex.exp ((α i : ℂ) * I)
    let ν' : {x : V // x ≠ v} ⊕ Fin d → ℂ := Sum.elim (fun x ↦ ν x.1) ζ
    have hζ_norm : ∀ i : Fin d, ‖ζ i - ν v‖ = ρ := fun i ↦ by
      simp only [ζ, add_sub_cancel_left]; exact norm_real_smul_exp_mul_I hρ_pos.le (α i)
    have hζ_arg : ∀ i : Fin d, Complex.arg (ζ i - ν v) = α i := fun i ↦ by
      simp only [ζ, add_sub_cancel_left]; exact arg_real_smul_exp_mul_I hρ_pos (hα_mem i)
    have hζ_ball : ∀ i : Fin d, ζ i ∈ Metric.closedBall (ν v) r := fun i ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, hζ_norm i]; exact hρ_lt_r.le
    have h_inl_ne_inr : ∀ (x : {x : V // x ≠ v}) (i : Fin d), ν x.1 ≠ ζ i := fun x i heq ↦ by
      have h1 := hr_verts x.1 x.2; have h2 := congrArg (fun z ↦ ‖z - ν v‖) heq
      rw [hζ_norm i] at h2; linarith
    have hν'_inj : Injective ν' := by
      rintro (x | i) (y | j) heq
      · exact congrArg Sum.inl (Subtype.ext (hD.injective_vertex heq))
      · exact (h_inl_ne_inr x j heq).elim
      · exact (h_inl_ne_inr y i heq.symm).elim
      · have harg : α i = α j := by
          rw [← hζ_arg i, ← hζ_arg j]; exact congrArg (fun z : ℂ ↦ Complex.arg (z - ν v)) heq
        exact congrArg Sum.inr (hα_strictMono.injective harg)
    have hspoke_props : ∀ (i : Fin d) {z : ℂ},
        z ∈ openSegment ℝ (ζ i) (ν (order i).1) →
        ρ < ‖z - ν v‖ ∧ z ∈ openSegment ℝ (ν v) (ν (order i).1) := by
      intro i z ⟨r₁, r₂, hr₁, hr₂, hr12, hcomb⟩
      let w : ℂ := ν (order i).1; let R : ℝ := ‖w - ν v‖
      have hR_gt_r : r < R := hr_verts (order i).1 (order i).2.ne.symm
      have hR_pos : 0 < R := lt_trans hr_pos hR_gt_r
      have hw_eq : w = ν v + R • Complex.exp ((α i : ℂ) * I) := by
        have h := Complex.norm_mul_exp_arg_mul_I (w - ν v)
        change (R : ℂ) * Complex.exp ((α i : ℂ) * I) = w - ν v at h
        rw [← Complex.real_smul] at h; rw [h]; abel
      let s : ℝ := r₁ * ρ + r₂ * R
      have hz_eq : z = ν v + s • Complex.exp ((α i : ℂ) * I) := by
        rw [← hcomb]; change r₁ • ζ i + r₂ • w = _
        rw [hw_eq]; simp only [ζ, s, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
        have hr12C : (r₁ : ℂ) + (r₂ : ℂ) = 1 := by exact_mod_cast hr12
        linear_combination (ν v) * hr12C
      have hs_gt_ρ : ρ < s := by
        have h1 : ρ = r₁ * ρ + r₂ * ρ := by rw [← add_mul, hr12, one_mul]
        nlinarith [mul_lt_mul_of_pos_left (by linarith : ρ < R) hr₂]
      have hs_lt_R : s < R := by
        have h1 : R = r₁ * R + r₂ * R := by rw [← add_mul, hr12, one_mul]
        nlinarith [mul_lt_mul_of_pos_left (by linarith : ρ < R) hr₁]
      have hnorm_z : ‖z - ν v‖ = s := by
        rw [hz_eq, add_sub_cancel_left]
        exact norm_real_smul_exp_mul_I (le_trans hρ_pos.le hs_gt_ρ.le) (α i)
      refine ⟨hnorm_z ▸ hs_gt_ρ, 1 - s / R, s / R, sub_pos.mpr ((div_lt_one hR_pos).mpr hs_lt_R),
        div_pos (lt_trans hρ_pos hs_gt_ρ) hR_pos, sub_add_cancel _ _, ?_⟩
      change (1 - s / R) • ν v + (s / R) • w = z
      rw [hz_eq, hw_eq]
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
      field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne']; ring
    let θArc : Fin d → Fin d → unitInterval → ℝ := fun i j t ↦
      (1 - (t : ℝ)) * α i + (t : ℝ) * α j
    let arcPath : ∀ i j : Fin d, _root_.Path (ζ i) (ζ j) := fun i j ↦
      { toFun := fun t ↦ ν v + ρ • Complex.exp ((θArc i j t : ℂ) * I)
        continuous_toFun := by fun_prop
        source' := by simp [θArc, ζ]
        target' := by simp [θArc, ζ] }
    have harc_norm : ∀ (i j : Fin d) (t : unitInterval), ‖arcPath i j t - ν v‖ = ρ :=
      fun i j t ↦ by
        simp only [arcPath, _root_.Path.coe_mk_mk, add_sub_cancel_left]
        exact norm_real_smul_exp_mul_I hρ_pos.le (θArc i j t)
    have harc_arg : ∀ (i j : Fin d) (t : unitInterval),
        Complex.arg (arcPath i j t - ν v) = θArc i j t := fun i j t ↦ by
      simp only [arcPath, _root_.Path.coe_mk_mk, add_sub_cancel_left]
      exact arg_real_smul_exp_mul_I hρ_pos (convexComb_mem_Ioc (hα_mem i) (hα_mem j) t.2.1 t.2.2)
    have harc_inj : ∀ {i j : Fin d}, i ≠ j → Injective (arcPath i j) := by
      intro i j hij s t hst
      have harg := congrArg (fun z : ℂ ↦ Complex.arg (z - ν v)) hst
      rw [harc_arg, harc_arg] at harg
      have hαne : α j - α i ≠ 0 := sub_ne_zero.mpr (hα_strictMono.injective.ne hij.symm)
      have hdiff : ((s : ℝ) - (t : ℝ)) * (α j - α i) = 0 := by dsimp only [θArc] at harg; linarith
      exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hαne))
    have harc_ioo_arg : ∀ {i j : Fin d} {z : ℂ},
        (i.val + 1 = j.val ∨ j.val + 1 = i.val) → z ∈ arcPath i j '' Ioo (0 : unitInterval) 1 →
        ‖z - ν v‖ = ρ ∧ (∃ m : Fin d, ∃ hm : m.val + 1 < d,
          (i = m ∧ j = ⟨m.val + 1, hm⟩ ∨ j = m ∧ i = ⟨m.val + 1, hm⟩) ∧
          Complex.arg (z - ν v) ∈ Set.Ioo (α m) (α ⟨m.val + 1, hm⟩)) := by
      rintro i j z hij ⟨t, ht, rfl⟩
      refine ⟨harc_norm i j t, ?_⟩
      rw [harc_arg]
      have ht0 : (0 : ℝ) < t := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
      rcases hij with hlt | hgt
      · have hm : i.val + 1 < d := hlt ▸ j.isLt
        have hαlt : α i < α ⟨i.val + 1, hm⟩ := hα_strictMono (Fin.lt_def.mpr (by simp))
        have hj_eq : j = ⟨i.val + 1, hm⟩ := Fin.ext hlt.symm
        exact ⟨i, hm, Or.inl ⟨rfl, hj_eq⟩,
          by dsimp only [θArc]; rw [hj_eq]; nlinarith,
          by dsimp only [θArc]; rw [hj_eq]; nlinarith⟩
      · have hm : j.val + 1 < d := hgt ▸ i.isLt
        have hαlt : α j < α ⟨j.val + 1, hm⟩ := hα_strictMono (Fin.lt_def.mpr (by simp))
        have hi_eq : i = ⟨j.val + 1, hm⟩ := Fin.ext hgt.symm
        exact ⟨j, hm, Or.inr ⟨rfl, hi_eq⟩,
          by dsimp only [θArc]; rw [hi_eq]; nlinarith,
          by dsimp only [θArc]; rw [hi_eq]; nlinarith⟩
    let γ' : ∀ ⦃a b : {x : V // x ≠ v} ⊕ Fin d⦄,
        (splitVertexPathGraph G v order).Adj a b → _root_.Path (ν' a) (ν' b)
      | Sum.inl x, Sum.inl y, _ => (_root_.Path.segment (ν x.1) (ν y.1)).cast rfl rfl
      | Sum.inl x, Sum.inr j, _ => (_root_.Path.segment (ν x.1) (ζ j)).cast rfl rfl
      | Sum.inr i, Sum.inl y, _ => (_root_.Path.segment (ζ i) (ν y.1)).cast rfl rfl
      | Sum.inr i, Sum.inr j, _ => (arcPath i j).cast rfl rfl
    have hγ'_inj : ∀ ⦃a b⦄ (h : (splitVertexPathGraph G v order).Adj a b), Injective (γ' h) := by
      rintro (x | i) (y | j) h
      exacts [_root_.Path.segment_injective_of_ne (hν'_inj.ne h.ne),
        _root_.Path.segment_injective_of_ne (hν'_inj.ne h.ne),
        _root_.Path.segment_injective_of_ne (hν'_inj.ne h.ne),
        harc_inj (fun heq ↦ h.ne (congrArg Sum.inr heq))]
    have hedge_ioo : ∀ {a b} (h : (splitVertexPathGraph G v order).Adj a b),
        (∃ x y : {x : V // x ≠ v}, G.Adj x.1 y.1 ∧ s(a, b) = s(Sum.inl x, Sum.inl y) ∧
          γ' h '' Ioo (0 : unitInterval) 1 = openSegment ℝ (ν x.1) (ν y.1)) ∨
        (∃ k : Fin d, s(a, b) = s(Sum.inl ⟨(order k).1, (order k).2.ne.symm⟩, Sum.inr k) ∧
          γ' h '' Ioo (0 : unitInterval) 1 = openSegment ℝ (ζ k) (ν (order k).1)) ∨
        (∃ i j : Fin d, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
          s(a, b) = s(Sum.inr i, Sum.inr j) ∧
          γ' h '' Ioo (0 : unitInterval) 1 = arcPath i j '' Ioo (0 : unitInterval) 1) := by
      rintro (x | i) (y | j) h
      · exact Or.inl ⟨x, y, h, rfl, segment_image_Ioo_eq_openSegment (ν x.1) (ν y.1)⟩
      · change x.1 = (order j).1 at h
        have hx : x = ⟨(order j).1, (order j).2.ne.symm⟩ := Subtype.ext h; subst hx
        refine Or.inr (Or.inl ⟨j, rfl, ?_⟩)
        change (_root_.Path.segment (ν (order j).1) (ζ j)) '' Ioo 0 1 = _
        rw [segment_image_Ioo_eq_openSegment, openSegment_symm]
      · change y.1 = (order i).1 at h
        have hy : y = ⟨(order i).1, (order i).2.ne.symm⟩ := Subtype.ext h; subst hy
        refine Or.inr (Or.inl ⟨i, Sym2.eq_swap, ?_⟩)
        change (_root_.Path.segment (ζ i) (ν (order i).1)) '' Ioo 0 1 = _
        rw [segment_image_Ioo_eq_openSegment]
      · exact Or.inr (Or.inr ⟨i, j, h, rfl, rfl⟩)
    refine ⟨order, IsPlanarDrawing.of_unsymmetrized hν'_inj γ' hγ'_inj ?_ ?_⟩
    · intro a b hab w hmem
      rcases hedge_ioo hab with ⟨x, y, hxy, _, himg⟩ | ⟨k, _, himg⟩ | ⟨i, j, hij, _, himg⟩
      · rw [himg] at hmem
        rcases w with w | k
        · exact hD.vertex_notMem_image_Ioo hxy w.1
            ((segment_image_Ioo_eq_openSegment _ _).symm ▸ hmem)
        · exact Set.disjoint_left.mp (hr_edges x.1 y.1 hxy x.2 y.2) (hζ_ball k)
            (openSegment_subset_segment ℝ _ _ hmem)
      · rw [himg] at hmem
        obtain ⟨hnorm, hopen⟩ := hspoke_props k hmem
        rcases w with w | m
        · exact hD.vertex_notMem_image_Ioo (order k).2 w.1
            ((segment_image_Ioo_eq_openSegment _ _).symm ▸ hopen)
        · have hm : ‖ν' (Sum.inr m) - ν v‖ = ρ := hζ_norm m; linarith
      · rw [himg] at hmem
        rcases w with w | k
        · obtain ⟨hnorm, _⟩ := harc_ioo_arg hij hmem
          have hw := hr_verts w.1 w.2
          dsimp only [ν', Sum.elim_inl] at hnorm; linarith
        · obtain ⟨_, m, hm, _, harg⟩ := harc_ioo_arg hij hmem
          change Complex.arg (ζ k - ν v) ∈ Set.Ioo (α m) (α ⟨m.val + 1, hm⟩) at harg
          rw [hζ_arg k] at harg
          by_cases hkm : k ≤ m
          · have := hα_strictMono.monotone hkm; linarith [harg.1]
          · have hmk : (⟨m.val + 1, hm⟩ : Fin d) ≤ k := Fin.le_def.mpr (by omega)
            have := hα_strictMono.monotone hmk; linarith [harg.2]
    · have h_old_spoke : ∀ (x y : {x : V // x ≠ v}) (k : Fin d), G.Adj x.1 y.1 →
          Disjoint (openSegment ℝ (ν x.1) (ν y.1)) (openSegment ℝ (ζ k) (ν (order k).1)) := by
        intro x y k hxy
        have hsne : s(x.1, y.1) ≠ s(v, (order k).1) := fun h ↦
          (Sym2.eq_iff.mp h).elim (fun e ↦ x.2 e.1) (fun e ↦ y.2 e.2)
        have hdisj : Disjoint (openSegment ℝ (ν x.1) (ν y.1))
            (openSegment ℝ (ν v) (ν (order k).1)) := by
          rw [← segment_image_Ioo_eq_openSegment, ← segment_image_Ioo_eq_openSegment]
          exact hD.disjoint_image_Ioo hxy (order k).2 hsne
        exact hdisj.mono_right (fun _ hz ↦ (hspoke_props k hz).2)
      have h_old_arc : ∀ (x y : {x : V // x ≠ v}) (i j : Fin d), G.Adj x.1 y.1 →
          (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
          Disjoint (openSegment ℝ (ν x.1) (ν y.1)) (arcPath i j '' Ioo (0 : unitInterval) 1) := by
        intro x y i j hxy hij; rw [Set.disjoint_left]; intro z hz1 hz2
        obtain ⟨hnorm, _⟩ := harc_ioo_arg hij hz2
        have hz_ball : z ∈ Metric.closedBall (ν v) r := by
          rw [Metric.mem_closedBall, dist_eq_norm, hnorm]; exact hρ_lt_r.le
        exact Set.disjoint_left.mp (hr_edges x.1 y.1 hxy x.2 y.2) hz_ball
          (openSegment_subset_segment ℝ _ _ hz1)
      have h_spoke_spoke : ∀ {k₁ k₂ : Fin d}, k₁ ≠ k₂ →
          Disjoint (openSegment ℝ (ζ k₁) (ν (order k₁).1))
            (openSegment ℝ (ζ k₂) (ν (order k₂).1)) := by
        intro k₁ k₂ hk
        have hsne : s(v, (order k₁).1) ≠ s(v, (order k₂).1) := fun h ↦
          (Sym2.eq_iff.mp h).elim (fun e ↦ hk (order.injective (Subtype.ext e.2)))
            (fun e ↦ (order k₂).2.ne e.1)
        have hdisj : Disjoint (openSegment ℝ (ν v) (ν (order k₁).1))
            (openSegment ℝ (ν v) (ν (order k₂).1)) := by
          rw [← segment_image_Ioo_eq_openSegment, ← segment_image_Ioo_eq_openSegment]
          exact hD.disjoint_image_Ioo (order k₁).2 (order k₂).2 hsne
        exact hdisj.mono (fun _ hz ↦ (hspoke_props k₁ hz).2) (fun _ hz ↦ (hspoke_props k₂ hz).2)
      have h_spoke_arc : ∀ (k i j : Fin d), (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
          Disjoint (openSegment ℝ (ζ k) (ν (order k).1))
            (arcPath i j '' Ioo (0 : unitInterval) 1) := by
        intro k i j hij; rw [Set.disjoint_left]; intro z hz1 hz2
        obtain ⟨h1, _⟩ := hspoke_props k hz1; obtain ⟨h2, _⟩ := harc_ioo_arg hij hz2; linarith
      intro a₁ b₁ a₂ b₂ hab hcd hne
      rcases hedge_ioo hab with
        ⟨x₁, y₁, hxy₁, hs1, himg1⟩ | ⟨k₁, hs1, himg1⟩ | ⟨i₁, j₁, hij₁, hs1, himg1⟩ <;>
      rcases hedge_ioo hcd with
        ⟨x₂, y₂, hxy₂, hs2, himg2⟩ | ⟨k₂, hs2, himg2⟩ | ⟨i₂, j₂, hij₂, hs2, himg2⟩
      · rw [himg1, himg2, ← segment_image_Ioo_eq_openSegment, ← segment_image_Ioo_eq_openSegment]
        refine hD.disjoint_image_Ioo hxy₁ hxy₂ fun heq ↦ hne ?_
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hs1, hs2, Subtype.ext h1, Subtype.ext h2]
        · rw [hs1, hs2, Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
      · rw [himg1, himg2]; exact h_old_spoke x₁ y₁ k₂ hxy₁
      · rw [himg1, himg2]; exact h_old_arc x₁ y₁ i₂ j₂ hxy₁ hij₂
      · rw [himg1, himg2]; exact (h_old_spoke x₂ y₂ k₁ hxy₂).symm
      · rw [himg1, himg2]
        by_cases hk : k₁ = k₂
        · subst hk; exact (hne (hs1.trans hs2.symm)).elim
        · exact h_spoke_spoke hk
      · rw [himg1, himg2]; exact h_spoke_arc k₁ i₂ j₂ hij₂
      · rw [himg1, himg2]; exact (h_old_arc x₂ y₂ i₁ j₁ hxy₂ hij₁).symm
      · rw [himg1, himg2]; exact (h_spoke_arc k₂ i₁ j₁ hij₁).symm
      · rw [himg1, himg2, Set.disjoint_left]; intro z hz1 hz2
        obtain ⟨_, m₁, hm₁, hpair₁, harg₁⟩ := harc_ioo_arg hij₁ hz1
        obtain ⟨_, m₂, hm₂, hpair₂, harg₂⟩ := harc_ioo_arg hij₂ hz2
        have hm_ne : m₁ ≠ m₂ := by
          rintro rfl
          rcases hpair₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hpair₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hs1, hs2, h1, h2] at hne; exact hne rfl
          · rw [hs1, hs2, h1, h2, Sym2.eq_swap] at hne; exact hne rfl
          · rw [hs1, hs2, h1, h2, Sym2.eq_swap] at hne; exact hne rfl
          · rw [hs1, hs2, h1, h2] at hne; exact hne rfl
        rcases lt_or_gt_of_ne hm_ne with hlt | hgt
        · have := hα_strictMono.monotone (Fin.le_def.mpr hlt : (⟨m₁.val + 1, hm₁⟩ : Fin d) ≤ m₂)
          linarith [harg₁.2, harg₂.1]
        · have := hα_strictMono.monotone (Fin.le_def.mpr hgt : (⟨m₂.val + 1, hm₂⟩ : Fin d) ≤ m₁)
          linarith [harg₂.2, harg₁.1]

/-- List-indexed vertex splitting graph: replaces `v` by a path `0 — 1 — ⋯ — (nbrs.length - 1)`
where each `j : Fin nbrs.length` connects to `nbrs[j.val]`. -/
def splitVertexListGraph (G : _root_.SimpleGraph V) (v : V) (nbrs : List V) :
    _root_.SimpleGraph ({x : V // x ≠ v} ⊕ Fin nbrs.length) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x.1 y.1
    | Sum.inl x, Sum.inr j => x.1 = nbrs[j.val]
    | Sum.inr i, Sum.inl y => y.1 = nbrs[i.val]
    | Sum.inr i, Sum.inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨by
    rintro (x | i) (y | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | i) h
    · exact G.loopless.irrefl x.1 h
    · omega⟩

/-- Adjacency between preserved vertices in `PaperLib.SimpleGraph.splitVertexListGraph`. -/
@[simp, grind =]
theorem splitVertexListGraph_adj_inl_inl (G : _root_.SimpleGraph V) (v : V)
    (nbrs : List V) (x y : {x : V // x ≠ v}) :
    (splitVertexListGraph G v nbrs).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x.1 y.1 := Iff.rfl

/-- Adjacency between a preserved vertex and a split vertex in
`PaperLib.SimpleGraph.splitVertexListGraph`. -/
@[simp, grind =]
theorem splitVertexListGraph_adj_inl_inr (G : _root_.SimpleGraph V) (v : V)
    (nbrs : List V) (x : {x : V // x ≠ v}) (j : Fin nbrs.length) :
    (splitVertexListGraph G v nbrs).Adj (Sum.inl x) (Sum.inr j) ↔ x.1 = nbrs[j.val] := Iff.rfl

/-- Adjacency between a split vertex and a preserved vertex in
`PaperLib.SimpleGraph.splitVertexListGraph`. -/
@[simp, grind =]
theorem splitVertexListGraph_adj_inr_inl (G : _root_.SimpleGraph V) (v : V)
    (nbrs : List V) (i : Fin nbrs.length) (y : {x : V // x ≠ v}) :
    (splitVertexListGraph G v nbrs).Adj (Sum.inr i) (Sum.inl y) ↔ y.1 = nbrs[i.val] := Iff.rfl

/-- Adjacency along the split path in `PaperLib.SimpleGraph.splitVertexListGraph`. -/
@[simp, grind =]
theorem splitVertexListGraph_adj_inr_inr (G : _root_.SimpleGraph V) (v : V)
    (nbrs : List V) (i j : Fin nbrs.length) :
    (splitVertexListGraph G v nbrs).Adj (Sum.inr i) (Sum.inr j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

private def splitVertexListGraphIso (G : _root_.SimpleGraph V) (v : V) {d : ℕ}
    (order : Fin d ≃ G.neighborSet v) :
    splitVertexPathGraph G v order ≃g
      splitVertexListGraph G v (List.ofFn fun i ↦ (order i).1) where
  toFun
    | Sum.inl x => Sum.inl x
    | Sum.inr i => Sum.inr (Fin.cast (by simp) i)
  invFun
    | Sum.inl x => Sum.inl x
    | Sum.inr j => Sum.inr (Fin.cast (by simp) j)
  left_inv := by rintro (x | i) <;> rfl
  right_inv := by rintro (x | j) <;> rfl
  map_rel_iff' := by rintro (x | i) (y | j) <;> simp

/-- Neighbor-list formulation of vertex splitting for straight-line planar graphs. -/
theorem isTopologicallyPlanar_splitVertex_list_of_straightLinePlanar [Finite V]
    {G : _root_.SimpleGraph V} (hG : HasStraightLineDrawing G) (v : V) :
    ∃ nbrs : List V, nbrs.Nodup ∧ (∀ w : V, w ∈ nbrs ↔ G.Adj v w) ∧
      (splitVertexListGraph G v nbrs).IsTopologicallyPlanar := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨order, htop⟩ := isTopologicallyPlanar_splitVertex_of_straightLinePlanar hG v
  refine ⟨List.ofFn fun i ↦ (order i).1, List.nodup_ofFn.mpr ?_, ?_, ?_⟩
  · intro i j hij; exact order.injective (Subtype.ext hij)
  · intro w
    rw [List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (order i).2, fun hvw ↦ ⟨order.symm ⟨w, hvw⟩, by simp⟩⟩
  · exact (splitVertexListGraphIso G v order).isTopologicallyPlanar_iff.mp htop

/-- A list `nbrs` of vertices is in circular ray order around `ν v` when after a unit rotation
`c : ℂ` (`‖c‖ = 1`), the principal arguments `Complex.arg (c * (ν nbrs[i] - ν v))` are either
strictly increasing or strictly decreasing. -/
@[expose]
def IsCircularRayOrder (ν : V → ℂ) (v : V) (nbrs : List V) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧
    (StrictMono (fun i : Fin nbrs.length ↦ Complex.arg (c * (ν nbrs[i.val] - ν v))) ∨
     StrictAnti (fun i : Fin nbrs.length ↦ Complex.arg (c * (ν nbrs[i.val] - ν v))))

private lemma unit_mul_star_self {u : ℂ} (hu : ‖u‖ = 1) : u * star u = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
    Complex.ofReal_one]

private lemma star_mul_unit_self {u : ℂ} (hu : ‖u‖ = 1) : star u * u = 1 := by
  rw [mul_comm]; exact unit_mul_star_self hu

private lemma norm_inv_norm_smul {z : ℂ} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- Any duplicate-free list of at most `3` neighbors of `v` in a straight-line planar drawing of
`G` is automatically in circular ray order around `ν v`. -/
theorem isCircularRayOrder_of_length_le_three {G : _root_.SimpleGraph V} {ν : V → ℂ}
    (hD : G.IsPlanarDrawing ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))
    (v : V) (nbrs : List V) (hnodup : nbrs.Nodup) (hadj : ∀ w ∈ nbrs, G.Adj v w)
    (hlen : nbrs.length ≤ 3) :
    IsCircularRayOrder ν v nbrs := by
  rcases nbrs with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, rest⟩⟩⟩
  · exact ⟨1, norm_one, Or.inl fun i ↦ Fin.elim0 i⟩
  · exact ⟨1, norm_one, Or.inl fun i j hij ↦
      absurd hij (by have := i.isLt; have := j.isLt; simp at *)⟩
  · have hw₀ : G.Adj v w₀ := hadj w₀ (by simp)
    have hw₁ : G.Adj v w₁ := hadj w₁ (by simp)
    have hw01 : w₀ ≠ w₁ := fun h ↦ (List.nodup_cons.mp hnodup).1 (by simp [h])
    have hz₀ : ν w₀ - ν v ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hw₀.ne.symm)
    have hz₁ : ν w₁ - ν v ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hw₁.ne.symm)
    let u₀ : ℂ := ‖ν w₀ - ν v‖⁻¹ • (ν w₀ - ν v)
    have hu₀ : ‖u₀‖ = 1 := norm_inv_norm_smul hz₀
    let c : ℂ := -star u₀
    have hc : ‖c‖ = 1 := by simp [c, hu₀]
    have hc_w0 : c * (ν w₀ - ν v) = -((‖ν w₀ - ν v‖ : ℝ) : ℂ) := by
      have h1 : ν w₀ - ν v = ‖ν w₀ - ν v‖ • u₀ := by
        dsimp only [u₀]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz₀), one_smul]
      calc c * (ν w₀ - ν v)
          = (-star u₀) * (↑‖ν w₀ - ν v‖ * u₀) := by conv_lhs => rw [h1, Complex.real_smul]
        _ = -((‖ν w₀ - ν v‖ : ℂ) * (star u₀ * u₀)) := by ring
        _ = -((‖ν w₀ - ν v‖ : ℝ) : ℂ) := by rw [star_mul_unit_self hu₀, mul_one]
    have harg0 : Complex.arg (c * (ν w₀ - ν v)) = Real.pi := by
      rw [hc_w0, ← Complex.ofReal_neg]
      exact Complex.arg_ofReal_of_neg (neg_lt_zero.mpr (norm_pos_iff.mpr hz₀))
    have harg1_lt : Complex.arg (c * (ν w₁ - ν v)) < Real.pi := by
      refine lt_of_le_of_ne (Complex.arg_le_pi _) fun heq ↦ ?_
      have hsne : s(v, w₀) ≠ s(v, w₁) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun e ↦ hw01 e.2) (fun e ↦ hw₁.ne e.1)
      have hdisj : Disjoint (openSegment ℝ (ν v) (ν v + (ν w₀ - ν v)))
          (openSegment ℝ (ν v) (ν v + (ν w₁ - ν v))) := by
        simpa only [add_sub_cancel, ← segment_image_Ioo_eq_openSegment] using
          hD.disjoint_image_Ioo hw₀ hw₁ hsne
      have hunit := unit_ne_of_disjoint_openSegment hz₀ hz₁ hdisj
      have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
      have hcz₁ : c * (ν w₁ - ν v) ≠ 0 := mul_ne_zero hc0 hz₁
      have h1 := unit_eq_exp_arg_mul_I (z := c * (ν w₁ - ν v)) hcz₁
      rw [heq, Complex.exp_pi_mul_I, norm_mul, hc, one_mul] at h1
      have h2 : c * u₀ = -1 := by dsimp only [c]; rw [neg_mul, star_mul_unit_self hu₀]
      have h3 : c * (‖ν w₁ - ν v‖⁻¹ • (ν w₁ - ν v)) = -1 := by
        rw [Complex.real_smul] at h1 ⊢; linear_combination h1
      exact hunit (mul_left_cancel₀ hc0 (h2.trans h3.symm))
    refine ⟨c, hc, Or.inr ?_⟩
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hij' : i < j := hij
    have hi2 : i < 2 := hi
    have hj2 : j < 2 := hj
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> try omega
    dsimp; rw [harg0]; exact harg1_lt
  · have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
    subst hrest
    have hw₀ : G.Adj v w₀ := hadj w₀ (by simp)
    have hw₁ : G.Adj v w₁ := hadj w₁ (by simp)
    have hw₂ : G.Adj v w₂ := hadj w₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    rcases hnodup with ⟨⟨hw01, hw02⟩, hw12, _⟩
    have hz₀ : ν w₀ - ν v ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hw₀.ne.symm)
    have hz₁ : ν w₁ - ν v ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hw₁.ne.symm)
    have hz₂ : ν w₂ - ν v ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hw₂.ne.symm)
    let u₀ : ℂ := ‖ν w₀ - ν v‖⁻¹ • (ν w₀ - ν v)
    have hu₀ : ‖u₀‖ = 1 := norm_inv_norm_smul hz₀
    let c₀ : ℂ := -star u₀
    have hc₀ : ‖c₀‖ = 1 := by simp [c₀, hu₀]
    have hc₀_ne : c₀ ≠ 0 := fun h ↦ by simp [h] at hc₀
    have hunit_ne : ∀ {a b : V}, G.Adj v a → G.Adj v b → a ≠ b →
        Complex.arg (c₀ * (ν a - ν v)) ≠ Complex.arg (c₀ * (ν b - ν v)) := by
      intro a b ha hb hab heq
      have hsne : s(v, a) ≠ s(v, b) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun e ↦ hab e.2) (fun e ↦ hb.ne e.1)
      have hdisj : Disjoint (openSegment ℝ (ν v) (ν v + (ν a - ν v)))
          (openSegment ℝ (ν v) (ν v + (ν b - ν v))) := by
        simpa only [add_sub_cancel, ← segment_image_Ioo_eq_openSegment] using
          hD.disjoint_image_Ioo ha hb hsne
      have hza : ν a - ν v ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne ha.ne.symm)
      have hzb : ν b - ν v ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hb.ne.symm)
      have h1 := unit_eq_exp_arg_mul_I (mul_ne_zero hc₀_ne hza)
      have h2 := unit_eq_exp_arg_mul_I (mul_ne_zero hc₀_ne hzb)
      rw [heq, norm_mul, hc₀, one_mul] at h1
      rw [norm_mul, hc₀, one_mul] at h2
      have h3 : c₀ * (‖ν a - ν v‖⁻¹ • (ν a - ν v)) = c₀ * (‖ν b - ν v‖⁻¹ • (ν b - ν v)) := by
        rw [Complex.real_smul] at h1 h2
        rw [Complex.real_smul, Complex.real_smul]
        calc c₀ * (↑‖ν a - ν v‖⁻¹ * (ν a - ν v))
            = ↑‖ν a - ν v‖⁻¹ * (c₀ * (ν a - ν v)) := by ring
          _ = ↑‖ν b - ν v‖⁻¹ * (c₀ * (ν b - ν v)) := h1.trans h2.symm
          _ = c₀ * (↑‖ν b - ν v‖⁻¹ * (ν b - ν v)) := by ring
      exact unit_ne_of_disjoint_openSegment hza hzb hdisj (mul_left_cancel₀ hc₀_ne h3)
    have hc_w0 : c₀ * (ν w₀ - ν v) = -((‖ν w₀ - ν v‖ : ℝ) : ℂ) := by
      have h1 : ν w₀ - ν v = ‖ν w₀ - ν v‖ • u₀ := by
        dsimp only [u₀]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz₀), one_smul]
      calc c₀ * (ν w₀ - ν v)
          = (-star u₀) * (↑‖ν w₀ - ν v‖ * u₀) := by conv_lhs => rw [h1, Complex.real_smul]
        _ = -((‖ν w₀ - ν v‖ : ℂ) * (star u₀ * u₀)) := by ring
        _ = -((‖ν w₀ - ν v‖ : ℝ) : ℂ) := by rw [star_mul_unit_self hu₀, mul_one]
    have hβ0 : Complex.arg (c₀ * (ν w₀ - ν v)) = Real.pi := by
      rw [hc_w0, ← Complex.ofReal_neg]
      exact Complex.arg_ofReal_of_neg (neg_lt_zero.mpr (norm_pos_iff.mpr hz₀))
    let β₁ := Complex.arg (c₀ * (ν w₁ - ν v))
    let β₂ := Complex.arg (c₀ * (ν w₂ - ν v))
    have hβ1_lt : β₁ < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi _) (hβ0 ▸ (hunit_ne hw₀ hw₁ hw01).symm)
    have hβ2_lt : β₂ < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi _) (hβ0 ▸ (hunit_ne hw₀ hw₂ hw02).symm)
    have hβ1_gt : -Real.pi < β₁ := (Complex.arg_mem_Ioc _).1
    have hβ2_gt : -Real.pi < β₂ := (Complex.arg_mem_Ioc _).1
    rcases lt_or_gt_of_ne (hunit_ne hw₁ hw₂ hw12) with h12 | h21
    · let ε : ℝ := min (β₁ + Real.pi) (Real.pi - β₂) / 2
      have hε_pos : 0 < ε := half_pos (lt_min (by linarith) (by linarith))
      have hε1 : ε < β₁ + Real.pi :=
        lt_of_lt_of_le (half_lt_self (lt_min (by linarith) (by linarith))) (min_le_left _ _)
      have hε2 : ε < Real.pi - β₂ :=
        lt_of_lt_of_le (half_lt_self (lt_min (by linarith) (by linarith))) (min_le_right _ _)
      let c : ℂ := Complex.exp ((ε : ℂ) * I) * c₀
      have hc : ‖c‖ = 1 := by simp [c, Complex.norm_exp_ofReal_mul_I, hc₀]
      have hrot_arg : ∀ {w : V}, G.Adj v w →
          let β := Complex.arg (c₀ * (ν w - ν v))
          (w = w₀ → Complex.arg (c * (ν w - ν v)) = ε - Real.pi) ∧
          (β < Real.pi → Complex.arg (c * (ν w - ν v)) ∈ Set.Ioc (-Real.pi) Real.pi →
            β + ε ≤ Real.pi → Complex.arg (c * (ν w - ν v)) = β + ε) := by
        intro w hw β
        have hzw : ν w - ν v ≠ 0 := sub_ne_zero.mpr (hD.injective_vertex.ne hw.ne.symm)
        have hcw : c₀ * (ν w - ν v) =
            ‖ν w - ν v‖ • Complex.exp ((β : ℂ) * I) := by
          have h := Complex.norm_mul_exp_arg_mul_I (c₀ * (ν w - ν v))
          rw [norm_mul, hc₀, one_mul, ← Complex.real_smul] at h
          exact h.symm
        constructor
        · rintro rfl
          have heq : c * (ν w - ν v) = ‖ν w - ν v‖ • Complex.exp (((ε - Real.pi : ℝ) : ℂ) * I) := by
            dsimp only [c]; rw [mul_assoc, hc_w0]
            rw [Complex.real_smul, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
              Complex.exp_pi_mul_I]
            ring
          rw [heq]
          exact arg_real_smul_exp_mul_I (norm_pos_iff.mpr hzw) ⟨by linarith, by linarith⟩
        · intro _ _ hle
          have hgt : -Real.pi < β := (Complex.arg_mem_Ioc _).1
          have heq : c * (ν w - ν v) = ‖ν w - ν v‖ • Complex.exp (((β + ε : ℝ) : ℂ) * I) := by
            dsimp only [c]; rw [mul_assoc, hcw, Complex.real_smul, Complex.real_smul]
            rw [Complex.ofReal_add, add_mul, Complex.exp_add]; ring
          rw [heq]
          exact arg_real_smul_exp_mul_I (norm_pos_iff.mpr hzw) ⟨by linarith, hle⟩
      have ha0 : Complex.arg (c * (ν w₀ - ν v)) = ε - Real.pi := (hrot_arg hw₀).1 rfl
      have ha1 : Complex.arg (c * (ν w₁ - ν v)) = β₁ + ε :=
        (hrot_arg hw₁).2 hβ1_lt (Complex.arg_mem_Ioc _) (by linarith)
      have ha2 : Complex.arg (c * (ν w₂ - ν v)) = β₂ + ε :=
        (hrot_arg hw₂).2 hβ2_lt (Complex.arg_mem_Ioc _) (by linarith)
      refine ⟨c, hc, Or.inl ?_⟩
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hij' : i < j := hij
      have hi3 : i < 3 := hi
      have hj3 : j < 3 := hj
      rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> try omega
      · dsimp; rw [ha0, ha1]; linarith
      · dsimp; rw [ha0, ha2]; linarith
      · dsimp; rw [ha1, ha2]; linarith
    · refine ⟨c₀, hc₀, Or.inr ?_⟩
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hij' : i < j := hij
      have hi3 : i < 3 := hi
      have hj3 : j < 3 := hj
      rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> try omega
      · dsimp; rw [hβ0]; exact hβ1_lt
      · dsimp; rw [hβ0]; exact hβ2_lt
      · dsimp; exact h21

/-- Vertex type for simultaneous path-splitting of all vertices `v` satisfying `split v = true`. -/
abbrev MultiSplitVert (split : V → Bool) (nbrs : V → List V) : Type _ :=
  {x : V // split x = false} ⊕ Σ v : {v : V // split v = true}, Fin (nbrs v.1).length

/-- Graph obtained from `G` by simultaneously splitting every vertex `v` with `split v = true`
along `nbrs v` into a path of `(nbrs v).length` vertices of degree at most `3`. -/
def multiSplitIndepGraph (G : _root_.SimpleGraph V) (split : V → Bool) (nbrs : V → List V) :
    _root_.SimpleGraph (MultiSplitVert split nbrs) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x.1 y.1
    | Sum.inl x, Sum.inr ⟨v, j⟩ => x.1 = (nbrs v.1)[j.val]
    | Sum.inr ⟨v, i⟩, Sum.inl y => y.1 = (nbrs v.1)[i.val]
    | Sum.inr ⟨v₁, i⟩, Sum.inr ⟨v₂, j⟩ =>
        v₁ = v₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  symm := ⟨by
    rintro (x | ⟨v₁, i⟩) (y | ⟨v₂, j⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (x | ⟨v, i⟩) h
    · exact G.loopless.irrefl x.1 h
    · exact absurd h.2 (by omega)⟩

@[simp, grind =]
theorem multiSplitIndepGraph_adj_inl_inl (G : _root_.SimpleGraph V) (split : V → Bool)
    (nbrs : V → List V) (x y : {x : V // split x = false}) :
    (multiSplitIndepGraph G split nbrs).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x.1 y.1 := Iff.rfl

@[simp, grind =]
theorem multiSplitIndepGraph_adj_inl_inr (G : _root_.SimpleGraph V) (split : V → Bool)
    (nbrs : V → List V) (x : {x : V // split x = false})
    (vj : Σ v : {v : V // split v = true}, Fin (nbrs v.1).length) :
    (multiSplitIndepGraph G split nbrs).Adj (Sum.inl x) (Sum.inr vj) ↔
      x.1 = (nbrs vj.1.1)[vj.2.val] := Iff.rfl

@[simp, grind =]
theorem multiSplitIndepGraph_adj_inr_inl (G : _root_.SimpleGraph V) (split : V → Bool)
    (nbrs : V → List V) (vi : Σ v : {v : V // split v = true}, Fin (nbrs v.1).length)
    (y : {x : V // split x = false}) :
    (multiSplitIndepGraph G split nbrs).Adj (Sum.inr vi) (Sum.inl y) ↔
      y.1 = (nbrs vi.1.1)[vi.2.val] := Iff.rfl

@[simp, grind =]
theorem multiSplitIndepGraph_adj_inr_inr (G : _root_.SimpleGraph V) (split : V → Bool)
    (nbrs : V → List V) (vi vj : Σ v : {v : V // split v = true}, Fin (nbrs v.1).length) :
    (multiSplitIndepGraph G split nbrs).Adj (Sum.inr vi) (Sum.inr vj) ↔
      vi.1 = vj.1 ∧ (vi.2.val + 1 = vj.2.val ∨ vj.2.val + 1 = vi.2.val) := Iff.rfl

private def multiSplitRevIso (G : _root_.SimpleGraph V) (split : V → Bool)
    (nbrs : V → List V) (rev : V → Bool) :
    multiSplitIndepGraph G split nbrs ≃g
      multiSplitIndepGraph G split (fun v ↦ if rev v then (nbrs v).reverse else nbrs v) where
  toFun
    | Sum.inl x => Sum.inl x
    | Sum.inr ⟨v, i⟩ =>
        Sum.inr ⟨v, if h : rev v.1 then Fin.cast (by simp [h]) i.rev else Fin.cast (by simp [h]) i⟩
  invFun
    | Sum.inl x => Sum.inl x
    | Sum.inr ⟨v, j⟩ =>
        Sum.inr ⟨v,
          if h : rev v.1 then (Fin.cast (by simp [h]) j).rev else Fin.cast (by simp [h]) j⟩
  left_inv := by
    rintro (x | ⟨v, i⟩)
    · rfl
    · dsimp only
      by_cases h : rev v.1 <;> simp [h]
  right_inv := by
    rintro (x | ⟨v, j⟩)
    · rfl
    · dsimp only
      by_cases h : rev v.1
      · simp [h]
      · simp [h]
  map_rel_iff' := by
    rintro (x | ⟨v₁, i⟩) (y | ⟨v₂, j⟩)
    · rfl
    · simp only [Equiv.coe_fn_mk, multiSplitIndepGraph_adj_inl_inr]
      by_cases h : rev v₂.1 = true
      · simp only [h, ↓reduceIte, ↓reduceDIte, List.getElem_reverse, Fin.val_cast, Fin.val_rev]
        have hj_lt := j.isLt
        have hidx : (nbrs v₂.1).length - 1 - ((nbrs v₂.1).length - (j.val + 1)) = j.val := by omega
        simp only [hidx]
      · simp [h]
    · simp only [Equiv.coe_fn_mk, multiSplitIndepGraph_adj_inr_inl]
      by_cases h : rev v₁.1 = true
      · simp only [h, ↓reduceIte, ↓reduceDIte, List.getElem_reverse, Fin.val_cast, Fin.val_rev]
        have hi_lt := i.isLt
        have hidx : (nbrs v₁.1).length - 1 - ((nbrs v₁.1).length - (i.val + 1)) = i.val := by omega
        simp only [hidx]
      · simp [h]
    · dsimp only [multiSplitIndepGraph_adj_inr_inr]
      constructor <;> rintro ⟨rfl, hij⟩
      · refine ⟨rfl, ?_⟩
        by_cases h : rev v₁.1 = true
        · simp only [h, ↓reduceDIte, Fin.val_cast, Fin.val_rev] at hij
          have := i.isLt; have := j.isLt; omega
        · simpa [h] using hij
      · refine ⟨rfl, ?_⟩
        by_cases h : rev v₁.1 = true
        · simp only [h, ↓reduceDIte, Fin.val_cast, Fin.val_rev]
          have := i.isLt; have := j.isLt; omega
        · simpa [h] using hij

private theorem isTopologicallyPlanar_multiSplitIndepGraph_strictMono [Finite V]
    {G : _root_.SimpleGraph V} {ν : V → ℂ}
    (hD : G.IsPlanarDrawing ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))
    (split : V → Bool) (nbrs : V → List V)
    (cChoice : {v : V // split v = true} → ℂ)
    (hc_norm : ∀ v, ‖cChoice v‖ = 1)
    (hindep : ∀ u v : V, split u = true → split v = true → ¬ G.Adj u v)
    (hnodup' : ∀ v : {v : V // split v = true}, (nbrs v.1).Nodup)
    (hmem' : ∀ (v : {v : V // split v = true}) (w : V), w ∈ nbrs v.1 ↔ G.Adj v.1 w)
    (hα_mono : ∀ v : {v : V // split v = true},
      StrictMono (fun i : Fin (nbrs v.1).length ↦
        Complex.arg (cChoice v * (ν ((nbrs v.1)[i.val]'(i.isLt)) - ν v.1)))) :
    (multiSplitIndepGraph G split nbrs).IsTopologicallyPlanar := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let α : ∀ v : {v : V // split v = true}, Fin (nbrs v.1).length → ℝ :=
    fun v i ↦ Complex.arg (cChoice v * (ν ((nbrs v.1)[i.val]'(i.isLt)) - ν v.1))
  have hα_mem : ∀ v i, α v i ∈ Set.Ioc (-Real.pi) Real.pi := fun _ _ ↦ Complex.arg_mem_Ioc _
  have hr_exists : ∃ r > 0,
      (∀ x y : V, x ≠ y → 2 * r < ‖ν x - ν y‖) ∧
      (∀ v a b : V, G.Adj a b → a ≠ v → b ≠ v →
        Disjoint (Metric.closedBall (ν v) r) (segment ℝ (ν a) (ν b))) := by
    have hv_rad : ∃ r₁ > 0, ∀ x y : V, x ≠ y → 2 * r₁ < ‖ν x - ν y‖ := by
      let pairs : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
      by_cases hne : pairs.Nonempty
      · let m₁ : ℝ := pairs.inf' hne fun p ↦ ‖ν p.1 - ν p.2‖
        have hm₁_pos : 0 < m₁ := (Finset.lt_inf'_iff _).mpr fun p hp ↦
          norm_pos_iff.mpr (sub_ne_zero.mpr (hD.injective_vertex.ne (Finset.mem_filter.mp hp).2))
        refine ⟨m₁ / 4, by positivity, fun x y hxy ↦ ?_⟩
        have hle : m₁ ≤ ‖ν x - ν y‖ :=
          Finset.inf'_le (f := fun p : V × V ↦ ‖ν p.1 - ν p.2‖)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hxy⟩)
        linarith
      · refine ⟨1, zero_lt_one, fun x y hxy ↦ ?_⟩
        exact (hne ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩).elim
    have he_rad : ∃ r₂ > 0, ∀ v a b : V, G.Adj a b → a ≠ v → b ≠ v →
        Disjoint (Metric.closedBall (ν v) r₂) (segment ℝ (ν a) (ν b)) := by
      let triples : Finset (V × V × V) :=
        Finset.univ.filter fun t ↦ G.Adj t.2.1 t.2.2 ∧ t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1
      obtain ⟨ε₂, hε₂, hall⟩ := exists_pos_forall_finset triples _ fun t ht ↦ by
        obtain ⟨hab, hav, hbv⟩ := (Finset.mem_filter.mp ht).2
        have hnot : ν t.1 ∉ segment ℝ (ν t.2.1) (ν t.2.2) := by
          rw [← segment_range_eq_segment]
          exact hD.vertex_notMem_range hab hav.symm hbv.symm
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
          (isCompact_segment_complex (ν t.2.1) (ν t.2.2)).isClosed.isOpen_compl (ν t.1) hnot
        exact ⟨δ, hδ, fun ε _ hlt ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦
          hball (Metric.closedBall_subset_ball hlt hz1) hz2⟩
      exact ⟨ε₂ / 2, half_pos hε₂, fun v a b hab hav hbv ↦
        hall (ε₂ / 2) (half_pos hε₂) (half_lt_self hε₂) (v, a, b)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hav, hbv⟩)⟩
    obtain ⟨r₁, hr₁, h1⟩ := hv_rad; obtain ⟨r₂, hr₂, h2⟩ := he_rad
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂,
      fun x y hxy ↦ lt_of_le_of_lt (by linarith [min_le_left r₁ r₂]) (h1 x y hxy),
      fun v a b hab hav hbv ↦ (h2 v a b hab hav hbv).mono_left
        (Metric.closedBall_subset_closedBall (min_le_right _ _))⟩
  obtain ⟨r, hr_pos, hr_verts, hr_edges⟩ := hr_exists
  let ρ : ℝ := r / 2; have hρ_pos : 0 < ρ := half_pos hr_pos
  have hρ_lt_r : ρ < r := half_lt_self hr_pos
  let ζ : ∀ v : {v : V // split v = true}, Fin (nbrs v.1).length → ℂ :=
    fun v i ↦ ν v.1 + ρ • (star (cChoice v) * Complex.exp ((α v i : ℂ) * I))
  let ν' : MultiSplitVert split nbrs → ℂ := Sum.elim (fun x ↦ ν x.1) (fun vi ↦ ζ vi.1 vi.2)
  have hζ_norm : ∀ v i, ‖ζ v i - ν v.1‖ = ρ := fun v i ↦ by
    simp only [ζ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ_pos.le, norm_mul,
      norm_star, hc_norm v, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hζ_arg : ∀ v i, Complex.arg (cChoice v * (ζ v i - ν v.1)) = α v i := fun v i ↦ by
    have heq : cChoice v * (ζ v i - ν v.1) = ρ • Complex.exp ((α v i : ℂ) * I) := by
      simp only [ζ, add_sub_cancel_left, Complex.real_smul]
      calc cChoice v * (↑ρ * (star (cChoice v) * Complex.exp (↑(α v i) * I)))
          = ↑ρ * ((cChoice v * star (cChoice v)) * Complex.exp (↑(α v i) * I)) := by ring
        _ = ↑ρ * Complex.exp (↑(α v i) * I) := by rw [unit_mul_star_self (hc_norm v), one_mul]
    rw [heq]; exact arg_real_smul_exp_mul_I hρ_pos (hα_mem v i)
  have hζ_ball : ∀ v i, ζ v i ∈ Metric.closedBall (ν v.1) r := fun v i ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, hζ_norm v i]; exact hρ_lt_r.le
  have hν'_inj : Injective ν' := by
    rintro (x | ⟨v₁, i⟩) (y | ⟨v₂, j⟩) heq
    · exact congrArg Sum.inl (Subtype.ext (hD.injective_vertex heq))
    · exfalso
      have hxv : x.1 ≠ v₂.1 := fun h ↦ by have hx := x.2; rw [h, v₂.2] at hx; cases hx
      have h1 := hr_verts x.1 v₂.1 hxv
      have h2 := congrArg (fun z ↦ ‖z - ν v₂.1‖) heq
      dsimp only [ν', Sum.elim_inl, Sum.elim_inr] at h2
      rw [hζ_norm v₂ j] at h2; linarith
    · exfalso
      have hyv : y.1 ≠ v₁.1 := fun h ↦ by have hy := y.2; rw [h, v₁.2] at hy; cases hy
      have h1 := hr_verts y.1 v₁.1 hyv
      have h2 := congrArg (fun z ↦ ‖z - ν v₁.1‖) heq.symm
      dsimp only [ν', Sum.elim_inl, Sum.elim_inr] at h2
      rw [hζ_norm v₁ i] at h2; linarith
    · dsimp only [ν', Sum.elim_inr] at heq
      by_cases hv12 : v₁ = v₂
      · subst hv12
        have harg : α v₁ i = α v₁ j := by
          rw [← hζ_arg v₁ i, ← hζ_arg v₁ j]
          exact congrArg (fun z ↦ Complex.arg (cChoice v₁ * (z - ν v₁.1))) heq
        have hk : i = j := (hα_mono v₁).injective harg
        subst hk; rfl
      · exfalso
        have hv12' : v₁.1 ≠ v₂.1 := fun h ↦ hv12 (Subtype.ext h)
        have h1 := hr_verts v₁.1 v₂.1 hv12'
        have htri : ‖ν v₁.1 - ν v₂.1‖ ≤ ‖ζ v₁ i - ν v₁.1‖ + ‖ζ v₂ j - ν v₂.1‖ := by
          calc ‖ν v₁.1 - ν v₂.1‖
              = ‖-(ζ v₁ i - ν v₁.1) + (ζ v₂ j - ν v₂.1)‖ := by rw [heq]; ring_nf
            _ ≤ ‖-(ζ v₁ i - ν v₁.1)‖ + ‖ζ v₂ j - ν v₂.1‖ := norm_add_le _ _
            _ = ‖ζ v₁ i - ν v₁.1‖ + ‖ζ v₂ j - ν v₂.1‖ := by rw [norm_neg]
        rw [hζ_norm v₁ i, hζ_norm v₂ j] at htri; linarith
  have hspoke_props : ∀ (v : {v : V // split v = true}) (i : Fin (nbrs v.1).length) {z : ℂ},
      z ∈ openSegment ℝ (ζ v i) (ν ((nbrs v.1)[i.val]'(i.isLt))) →
      ρ < ‖z - ν v.1‖ ∧ z ∈ openSegment ℝ (ν v.1) (ν ((nbrs v.1)[i.val]'(i.isLt))) := by
    intro v i z ⟨r₁, r₂, hr₁, hr₂, hr12, hcomb⟩
    have hadj_vw : G.Adj v.1 ((nbrs v.1)[i.val]'(i.isLt)) :=
      (hmem' v _).mp (List.getElem_mem i.isLt)
    let w : ℂ := ν ((nbrs v.1)[i.val]'(i.isLt)); let R : ℝ := ‖w - ν v.1‖
    have hR_gt_2r : 2 * r < R := hr_verts _ _ hadj_vw.ne.symm
    have hR_pos : 0 < R := by linarith
    have hw_eq : w = ν v.1 + R • (star (cChoice v) * Complex.exp ((α v i : ℂ) * I)) := by
      have h := Complex.norm_mul_exp_arg_mul_I (cChoice v * (w - ν v.1))
      rw [norm_mul, hc_norm v, one_mul] at h
      have h2 : star (cChoice v) * ((R : ℂ) * Complex.exp ((α v i : ℂ) * I)) = w - ν v.1 := by
        calc star (cChoice v) * ((R : ℂ) * Complex.exp ((α v i : ℂ) * I))
            = star (cChoice v) * (cChoice v * (w - ν v.1)) := by dsimp only [R, α]; rw [h]
          _ = (star (cChoice v) * cChoice v) * (w - ν v.1) := by ring
          _ = w - ν v.1 := by rw [star_mul_unit_self (hc_norm v), one_mul]
      rw [Complex.real_smul]
      linear_combination -h2
    let s : ℝ := r₁ * ρ + r₂ * R
    have hz_eq : z = ν v.1 + s • (star (cChoice v) * Complex.exp ((α v i : ℂ) * I)) := by
      rw [← hcomb]; change r₁ • ζ v i + r₂ • w = _
      rw [hw_eq]; simp only [ζ, s, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
      have hr12C : (r₁ : ℂ) + (r₂ : ℂ) = 1 := by exact_mod_cast hr12
      linear_combination (ν v.1) * hr12C
    have hs_gt_ρ : ρ < s := by
      have h1 : ρ = r₁ * ρ + r₂ * ρ := by rw [← add_mul, hr12, one_mul]
      nlinarith [mul_lt_mul_of_pos_left (by linarith : ρ < R) hr₂]
    have hs_lt_R : s < R := by
      have h1 : R = r₁ * R + r₂ * R := by rw [← add_mul, hr12, one_mul]
      nlinarith [mul_lt_mul_of_pos_left (by linarith : ρ < R) hr₁]
    have hnorm_z : ‖z - ν v.1‖ = s := by
      rw [hz_eq, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_trans hρ_pos.le hs_gt_ρ.le),
        norm_mul, norm_star, hc_norm v, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
    refine ⟨hnorm_z ▸ hs_gt_ρ, 1 - s / R, s / R, sub_pos.mpr ((div_lt_one hR_pos).mpr hs_lt_R),
      div_pos (lt_trans hρ_pos hs_gt_ρ) hR_pos, sub_add_cancel _ _, ?_⟩
    change (1 - s / R) • ν v.1 + (s / R) • w = z
    rw [hz_eq, hw_eq]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne']; ring
  let θArc : ∀ v : {v : V // split v = true},
      Fin (nbrs v.1).length → Fin (nbrs v.1).length → unitInterval → ℝ :=
    fun v i j t ↦ (1 - (t : ℝ)) * α v i + (t : ℝ) * α v j
  let arcPath : ∀ (v : {v : V // split v = true}) (i j : Fin (nbrs v.1).length),
      _root_.Path (ζ v i) (ζ v j) := fun v i j ↦
    { toFun := fun t ↦ ν v.1 + ρ • (star (cChoice v) * Complex.exp ((θArc v i j t : ℂ) * I))
      continuous_toFun := by fun_prop
      source' := by simp [θArc, ζ]
      target' := by simp [θArc, ζ] }
  have harc_norm : ∀ v i j (t : unitInterval), ‖arcPath v i j t - ν v.1‖ = ρ := fun v i j t ↦ by
    simp only [arcPath, _root_.Path.coe_mk_mk, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hρ_pos.le, norm_mul, norm_star, hc_norm v,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have harc_arg : ∀ v i j (t : unitInterval),
      Complex.arg (cChoice v * (arcPath v i j t - ν v.1)) = θArc v i j t := fun v i j t ↦ by
    have heq : cChoice v * (arcPath v i j t - ν v.1) =
        ρ • Complex.exp ((θArc v i j t : ℂ) * I) := by
      simp only [arcPath, _root_.Path.coe_mk_mk, add_sub_cancel_left, Complex.real_smul]
      calc cChoice v * (↑ρ * (star (cChoice v) * Complex.exp (↑(θArc v i j t) * I)))
          = ↑ρ * ((cChoice v * star (cChoice v)) * Complex.exp (↑(θArc v i j t) * I)) := by ring
        _ = ↑ρ * Complex.exp (↑(θArc v i j t) * I) := by
          rw [unit_mul_star_self (hc_norm v), one_mul]
    rw [heq]
    exact arg_real_smul_exp_mul_I hρ_pos
      (convexComb_mem_Ioc (hα_mem v i) (hα_mem v j) t.2.1 t.2.2)
  have harc_inj : ∀ {v} {i j : Fin (nbrs v.1).length}, i ≠ j → Injective (arcPath v i j) := by
    intro v i j hij s t hst
    have harg := congrArg (fun z ↦ Complex.arg (cChoice v * (z - ν v.1))) hst
    rw [harc_arg, harc_arg] at harg
    have hαne : α v j - α v i ≠ 0 := sub_ne_zero.mpr ((hα_mono v).injective.ne hij.symm)
    have hdiff : ((s : ℝ) - (t : ℝ)) * (α v j - α v i) = 0 := by dsimp only [θArc] at harg; linarith
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hαne))
  have harc_ioo_arg : ∀ {v} {i j : Fin (nbrs v.1).length} {z : ℂ},
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) → z ∈ arcPath v i j '' Ioo (0 : unitInterval) 1 →
      ‖z - ν v.1‖ = ρ ∧ (∃ m : Fin (nbrs v.1).length, ∃ hm : m.val + 1 < (nbrs v.1).length,
        (i = m ∧ j = ⟨m.val + 1, hm⟩ ∨ j = m ∧ i = ⟨m.val + 1, hm⟩) ∧
        Complex.arg (cChoice v * (z - ν v.1)) ∈ Set.Ioo (α v m) (α v ⟨m.val + 1, hm⟩)) := by
    rintro v i j z hij ⟨t, ht, rfl⟩
    refine ⟨harc_norm v i j t, ?_⟩
    rw [harc_arg]
    have ht0 : (0 : ℝ) < t := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
    rcases hij with hlt | hgt
    · have hm : i.val + 1 < (nbrs v.1).length := hlt ▸ j.isLt
      have hαlt : α v i < α v ⟨i.val + 1, hm⟩ := (hα_mono v) (Fin.lt_def.mpr (by simp))
      have hj_eq : j = ⟨i.val + 1, hm⟩ := Fin.ext hlt.symm
      exact ⟨i, hm, Or.inl ⟨rfl, hj_eq⟩,
        by dsimp only [θArc]; rw [hj_eq]; nlinarith,
        by dsimp only [θArc]; rw [hj_eq]; nlinarith⟩
    · have hm : j.val + 1 < (nbrs v.1).length := hgt ▸ i.isLt
      have hαlt : α v j < α v ⟨j.val + 1, hm⟩ := (hα_mono v) (Fin.lt_def.mpr (by simp))
      have hi_eq : i = ⟨j.val + 1, hm⟩ := Fin.ext hgt.symm
      exact ⟨j, hm, Or.inr ⟨rfl, hi_eq⟩,
        by dsimp only [θArc]; rw [hi_eq]; nlinarith,
        by dsimp only [θArc]; rw [hi_eq]; nlinarith⟩
  let γ' : ∀ ⦃a b : MultiSplitVert split nbrs⦄,
      (multiSplitIndepGraph G split nbrs).Adj a b → _root_.Path (ν' a) (ν' b)
    | Sum.inl x, Sum.inl y, _ => (_root_.Path.segment (ν x.1) (ν y.1)).cast rfl rfl
    | Sum.inl x, Sum.inr ⟨v, j⟩, _ => (_root_.Path.segment (ν x.1) (ζ v j)).cast rfl rfl
    | Sum.inr ⟨v, i⟩, Sum.inl y, _ => (_root_.Path.segment (ζ v i) (ν y.1)).cast rfl rfl
    | Sum.inr ⟨v₁, i⟩, Sum.inr ⟨v₂, j⟩, h =>
        (arcPath v₁ i (h.1 ▸ j)).cast rfl (by cases h.1; rfl)
  have hγ'_inj : ∀ ⦃a b⦄ (h : (multiSplitIndepGraph G split nbrs).Adj a b), Injective (γ' h) := by
    rintro (x | ⟨v₁, i⟩) (y | ⟨v₂, j⟩) h
    · exact _root_.Path.segment_injective_of_ne (hν'_inj.ne h.ne)
    · exact _root_.Path.segment_injective_of_ne (hν'_inj.ne h.ne)
    · exact _root_.Path.segment_injective_of_ne (hν'_inj.ne h.ne)
    · obtain ⟨rfl, hij⟩ := h
      have hne : i ≠ j := by
        intro heq; subst heq; omega
      exact harc_inj hne
  have hnbr_unsplit : ∀ (v : {v : V // split v = true}) (k : Fin (nbrs v.1).length),
      split ((nbrs v.1)[k.val]'(k.isLt)) = false := fun v k ↦ by
    have hadj_vw : G.Adj v.1 ((nbrs v.1)[k.val]'(k.isLt)) :=
      (hmem' v _).mp (List.getElem_mem k.isLt)
    cases hs : split ((nbrs v.1)[k.val]'(k.isLt))
    · rfl
    · exact (hindep v.1 _ v.2 hs hadj_vw).elim
  have hedge_ioo : ∀ {a b} (h : (multiSplitIndepGraph G split nbrs).Adj a b),
      (∃ x y : {x : V // split x = false}, G.Adj x.1 y.1 ∧ s(a, b) = s(Sum.inl x, Sum.inl y) ∧
        γ' h '' Ioo (0 : unitInterval) 1 = openSegment ℝ (ν x.1) (ν y.1)) ∨
      (∃ (v : {v : V // split v = true}) (k : Fin (nbrs v.1).length),
        s(a, b) = s(Sum.inl ⟨((nbrs v.1)[k.val]'(k.isLt)), hnbr_unsplit v k⟩, Sum.inr ⟨v, k⟩) ∧
        γ' h '' Ioo (0 : unitInterval) 1 = openSegment ℝ (ζ v k) (ν ((nbrs v.1)[k.val]'(k.isLt)))) ∨
      (∃ (v : {v : V // split v = true}) (i j : Fin (nbrs v.1).length),
        (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
        s(a, b) = s(Sum.inr ⟨v, i⟩, Sum.inr ⟨v, j⟩) ∧
        γ' h '' Ioo (0 : unitInterval) 1 = arcPath v i j '' Ioo (0 : unitInterval) 1) := by
    rintro (x | ⟨v₁, i⟩) (y | ⟨v₂, j⟩) h
    · exact Or.inl ⟨x, y, h, rfl, segment_image_Ioo_eq_openSegment _ _⟩
    · change x.1 = ((nbrs v₂.1)[j.val]'(j.isLt)) at h
      have hx : x = ⟨((nbrs v₂.1)[j.val]'(j.isLt)), hnbr_unsplit v₂ j⟩ := Subtype.ext h; subst hx
      refine Or.inr (Or.inl ⟨v₂, j, rfl, ?_⟩)
      change (_root_.Path.segment (ν ((nbrs v₂.1)[j.val]'(j.isLt))) (ζ v₂ j)) '' Ioo 0 1 = _
      rw [segment_image_Ioo_eq_openSegment, openSegment_symm]
    · change y.1 = ((nbrs v₁.1)[i.val]'(i.isLt)) at h
      have hy : y = ⟨((nbrs v₁.1)[i.val]'(i.isLt)), hnbr_unsplit v₁ i⟩ := Subtype.ext h; subst hy
      refine Or.inr (Or.inl ⟨v₁, i, Sym2.eq_swap, ?_⟩)
      change (_root_.Path.segment (ζ v₁ i) (ν ((nbrs v₁.1)[i.val]'(i.isLt)))) '' Ioo 0 1 = _
      rw [segment_image_Ioo_eq_openSegment]
    · obtain ⟨rfl, hij⟩ := h
      exact Or.inr (Or.inr ⟨v₁, i, j, hij, rfl, rfl⟩)
  refine IsPlanarDrawing.of_unsymmetrized hν'_inj γ' hγ'_inj ?_ ?_
  · intro a b hab w hmem_z
    rcases hedge_ioo hab with ⟨x, y, hxy, _, himg⟩ | ⟨v, k, _, himg⟩ | ⟨v, i, j, hij, _, himg⟩
    · rw [himg] at hmem_z
      rcases w with w | ⟨v, k⟩
      · exact hD.vertex_notMem_image_Ioo hxy w.1
          ((segment_image_Ioo_eq_openSegment _ _).symm ▸ hmem_z)
      · have hxv : x.1 ≠ v.1 := fun e ↦ by have hx := x.2; rw [e, v.2] at hx; cases hx
        have hyv : y.1 ≠ v.1 := fun e ↦ by have hy := y.2; rw [e, v.2] at hy; cases hy
        exact Set.disjoint_left.mp (hr_edges v.1 x.1 y.1 hxy hxv hyv) (hζ_ball v k)
          (openSegment_subset_segment ℝ _ _ hmem_z)
    · rw [himg] at hmem_z
      obtain ⟨hnorm, hopen⟩ := hspoke_props v k hmem_z
      have hadj_vk : G.Adj v.1 ((nbrs v.1)[k.val]'(k.isLt)) :=
        (hmem' v _).mp (List.getElem_mem k.isLt)
      rcases w with w | ⟨v₂, m⟩
      · exact hD.vertex_notMem_image_Ioo hadj_vk w.1
          ((segment_image_Ioo_eq_openSegment _ _).symm ▸ hopen)
      · by_cases hv2 : v₂ = v
        · subst hv2; have hm := hζ_norm v₂ m; dsimp only [ν', Sum.elim_inr] at hnorm; linarith
        · have hv2' : v.1 ≠ v₂.1 := fun e ↦ hv2 (Subtype.ext e.symm)
          have hwv2 : ((nbrs v.1)[k.val]'(k.isLt)) ≠ v₂.1 := fun e ↦ by
            have h1 := hnbr_unsplit v k; rw [e, v₂.2] at h1; cases h1
          exact Set.disjoint_left.mp (hr_edges v₂.1 v.1 _ hadj_vk hv2' hwv2) (hζ_ball v₂ m)
            (openSegment_subset_segment ℝ _ _ hopen)
    · rw [himg] at hmem_z
      rcases w with w | ⟨v₂, k⟩
      · obtain ⟨hnorm, _⟩ := harc_ioo_arg hij hmem_z
        have hwv : w.1 ≠ v.1 := fun e ↦ by have hw := w.2; rw [e, v.2] at hw; cases hw
        have hw := hr_verts w.1 v.1 hwv
        dsimp only [ν', Sum.elim_inl] at hnorm; linarith
      · by_cases hv2 : v₂ = v
        · subst hv2
          obtain ⟨_, m, hm, _, harg⟩ := harc_ioo_arg hij hmem_z
          dsimp only [ν', Sum.elim_inr] at harg
          rw [hζ_arg v₂ k] at harg
          by_cases hkm : k ≤ m
          · have := (hα_mono v₂).monotone hkm; linarith [harg.1]
          · have hmk : (⟨m.val + 1, hm⟩ : Fin (nbrs v₂.1).length) ≤ k := Fin.le_def.mpr (by omega)
            have := (hα_mono v₂).monotone hmk; linarith [harg.2]
        · obtain ⟨hnorm, _⟩ := harc_ioo_arg hij hmem_z
          have hv2' : v.1 ≠ v₂.1 := fun e ↦ hv2 (Subtype.ext e.symm)
          have h1 := hr_verts v.1 v₂.1 hv2'
          have h2 := hζ_norm v₂ k
          dsimp only [ν', Sum.elim_inr] at hnorm
          have htri : ‖ν v.1 - ν v₂.1‖ ≤ ‖ζ v₂ k - ν v.1‖ + ‖ζ v₂ k - ν v₂.1‖ := by
            calc ‖ν v.1 - ν v₂.1‖ = ‖-(ζ v₂ k - ν v.1) + (ζ v₂ k - ν v₂.1)‖ := by ring_nf
              _ ≤ ‖-(ζ v₂ k - ν v.1)‖ + ‖ζ v₂ k - ν v₂.1‖ := norm_add_le _ _
              _ = ‖ζ v₂ k - ν v.1‖ + ‖ζ v₂ k - ν v₂.1‖ := by rw [norm_neg]
          linarith
  · have h_old_spoke : ∀ (x y : {x : V // split x = false}) (v : {v : V // split v = true})
        (k : Fin (nbrs v.1).length), G.Adj x.1 y.1 →
        Disjoint (openSegment ℝ (ν x.1) (ν y.1))
          (openSegment ℝ (ζ v k) (ν ((nbrs v.1)[k.val]'(k.isLt)))) := by
      intro x y v k hxy
      have hadj_vk : G.Adj v.1 ((nbrs v.1)[k.val]'(k.isLt)) :=
        (hmem' v _).mp (List.getElem_mem k.isLt)
      have hsne : s(x.1, y.1) ≠ s(v.1, ((nbrs v.1)[k.val]'(k.isLt))) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨e, _⟩ | ⟨_, e⟩
        · have hx := x.2; rw [e, v.2] at hx; cases hx
        · have hy := y.2; rw [e, v.2] at hy; cases hy
      have hdisj : Disjoint (openSegment ℝ (ν x.1) (ν y.1))
          (openSegment ℝ (ν v.1) (ν ((nbrs v.1)[k.val]'(k.isLt)))) := by
        rw [← segment_image_Ioo_eq_openSegment, ← segment_image_Ioo_eq_openSegment]
        exact hD.disjoint_image_Ioo hxy hadj_vk hsne
      exact hdisj.mono_right (fun _ hz ↦ (hspoke_props v k hz).2)
    have h_old_arc : ∀ (x y : {x : V // split x = false}) (v : {v : V // split v = true})
        (i j : Fin (nbrs v.1).length), G.Adj x.1 y.1 →
        (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
        Disjoint (openSegment ℝ (ν x.1) (ν y.1)) (arcPath v i j '' Ioo (0 : unitInterval) 1) := by
      intro x y v i j hxy hij; rw [Set.disjoint_left]; intro z hz1 hz2
      obtain ⟨hnorm, _⟩ := harc_ioo_arg hij hz2
      have hz_ball : z ∈ Metric.closedBall (ν v.1) r := by
        rw [Metric.mem_closedBall, dist_eq_norm, hnorm]; exact hρ_lt_r.le
      have hxv : x.1 ≠ v.1 := fun e ↦ by have hx := x.2; rw [e, v.2] at hx; cases hx
      have hyv : y.1 ≠ v.1 := fun e ↦ by have hy := y.2; rw [e, v.2] at hy; cases hy
      exact Set.disjoint_left.mp (hr_edges v.1 x.1 y.1 hxy hxv hyv) hz_ball
        (openSegment_subset_segment ℝ _ _ hz1)
    have h_spoke_spoke : ∀ {v₁ v₂ : {v : V // split v = true}}
        {k₁ : Fin (nbrs v₁.1).length} {k₂ : Fin (nbrs v₂.1).length},
        (⟨v₁, k₁⟩ : Σ v : {v : V // split v = true}, Fin (nbrs v.1).length) ≠ ⟨v₂, k₂⟩ →
        Disjoint (openSegment ℝ (ζ v₁ k₁) (ν ((nbrs v₁.1)[k₁.val]'(k₁.isLt))))
          (openSegment ℝ (ζ v₂ k₂) (ν ((nbrs v₂.1)[k₂.val]'(k₂.isLt)))) := by
      intro v₁ v₂ k₁ k₂ hne_pair
      have hadj₁ : G.Adj v₁.1 ((nbrs v₁.1)[k₁.val]'(k₁.isLt)) :=
        (hmem' v₁ _).mp (List.getElem_mem k₁.isLt)
      have hadj₂ : G.Adj v₂.1 ((nbrs v₂.1)[k₂.val]'(k₂.isLt)) :=
        (hmem' v₂ _).mp (List.getElem_mem k₂.isLt)
      have hsne : s(v₁.1, ((nbrs v₁.1)[k₁.val]'(k₁.isLt))) ≠
        s(v₂.1, ((nbrs v₂.1)[k₂.val]'(k₂.isLt))) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨e1, e2⟩ | ⟨e1, _⟩
        · have hv_eq : v₁ = v₂ := Subtype.ext e1; subst hv_eq
          have hk_eq : k₁ = k₂ := Fin.ext ((List.Nodup.getElem_inj_iff (hnodup' v₁)).mp e2)
          exact hne_pair (congrArg _ hk_eq)
        · have h2 := hnbr_unsplit v₂ k₂; rw [← e1, v₁.2] at h2; cases h2
      have hdisj : Disjoint (openSegment ℝ (ν v₁.1) (ν ((nbrs v₁.1)[k₁.val]'(k₁.isLt))))
          (openSegment ℝ (ν v₂.1) (ν ((nbrs v₂.1)[k₂.val]'(k₂.isLt)))) := by
        rw [← segment_image_Ioo_eq_openSegment, ← segment_image_Ioo_eq_openSegment]
        exact hD.disjoint_image_Ioo hadj₁ hadj₂ hsne
      exact hdisj.mono (fun _ hz ↦ (hspoke_props v₁ k₁ hz).2)
        (fun _ hz ↦ (hspoke_props v₂ k₂ hz).2)
    have h_spoke_arc : ∀ (v₁ v₂ : {v : V // split v = true}) (k : Fin (nbrs v₁.1).length)
        (i j : Fin (nbrs v₂.1).length), (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
        Disjoint (openSegment ℝ (ζ v₁ k) (ν ((nbrs v₁.1)[k.val]'(k.isLt))))
          (arcPath v₂ i j '' Ioo (0 : unitInterval) 1) := by
      intro v₁ v₂ k i j hij; rw [Set.disjoint_left]; intro z hz1 hz2
      obtain ⟨h1, hopen1⟩ := hspoke_props v₁ k hz1
      obtain ⟨h2, _⟩ := harc_ioo_arg hij hz2
      by_cases hv12 : v₁ = v₂
      · subst hv12; linarith
      · have hadj₁ : G.Adj v₁.1 ((nbrs v₁.1)[k.val]'(k.isLt)) :=
        (hmem' v₁ _).mp (List.getElem_mem k.isLt)
        have hv12' : v₁.1 ≠ v₂.1 := fun e ↦ hv12 (Subtype.ext e)
        have hwv2 : ((nbrs v₁.1)[k.val]'(k.isLt)) ≠ v₂.1 := fun e ↦ by
          have hs1 := hnbr_unsplit v₁ k; rw [e, v₂.2] at hs1; cases hs1
        have hz_ball : z ∈ Metric.closedBall (ν v₂.1) r := by
          rw [Metric.mem_closedBall, dist_eq_norm, h2]; exact hρ_lt_r.le
        exact Set.disjoint_left.mp (hr_edges v₂.1 v₁.1 _ hadj₁ hv12' hwv2) hz_ball
          (openSegment_subset_segment ℝ _ _ hopen1)
    intro a₁ b₁ a₂ b₂ hab hcd hne
    rcases hedge_ioo hab with
      ⟨x₁, y₁, hxy₁, hs1, himg1⟩ | ⟨v₁, k₁, hs1, himg1⟩ | ⟨v₁, i₁, j₁, hij₁, hs1, himg1⟩ <;>
    rcases hedge_ioo hcd with
      ⟨x₂, y₂, hxy₂, hs2, himg2⟩ | ⟨v₂, k₂, hs2, himg2⟩ | ⟨v₂, i₂, j₂, hij₂, hs2, himg2⟩
    · rw [himg1, himg2, ← segment_image_Ioo_eq_openSegment, ← segment_image_Ioo_eq_openSegment]
      refine hD.disjoint_image_Ioo hxy₁ hxy₂ fun heq ↦ hne ?_
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hs1, hs2, Subtype.ext h1, Subtype.ext h2]
      · rw [hs1, hs2, Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
    · rw [himg1, himg2]; exact h_old_spoke x₁ y₁ v₂ k₂ hxy₁
    · rw [himg1, himg2]; exact h_old_arc x₁ y₁ v₂ i₂ j₂ hxy₁ hij₂
    · rw [himg1, himg2]; exact (h_old_spoke x₂ y₂ v₁ k₁ hxy₂).symm
    · rw [himg1, himg2]
      by_cases hk : (⟨v₁, k₁⟩ : Σ v : {v : V // split v = true}, Fin (nbrs v.1).length) = ⟨v₂, k₂⟩
      · cases hk; exact (hne (hs1.trans hs2.symm)).elim
      · exact h_spoke_spoke hk
    · rw [himg1, himg2]; exact h_spoke_arc v₁ v₂ k₁ i₂ j₂ hij₂
    · rw [himg1, himg2]; exact (h_old_arc x₂ y₂ v₁ i₁ j₁ hxy₂ hij₁).symm
    · rw [himg1, himg2]; exact (h_spoke_arc v₂ v₁ k₂ i₁ j₁ hij₁).symm
    · rw [himg1, himg2, Set.disjoint_left]; intro z hz1 hz2
      obtain ⟨hn1, m₁, hm₁, hpair₁, harg₁⟩ := harc_ioo_arg hij₁ hz1
      obtain ⟨hn2, m₂, hm₂, hpair₂, harg₂⟩ := harc_ioo_arg hij₂ hz2
      by_cases hv12 : v₁ = v₂
      · subst hv12
        have hm_ne : m₁ ≠ m₂ := by
          rintro rfl
          rcases hpair₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hpair₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hs1, hs2, h1, h2] at hne; exact hne rfl
          · rw [hs1, hs2, h1, h2, Sym2.eq_swap] at hne; exact hne rfl
          · rw [hs1, hs2, h1, h2, Sym2.eq_swap] at hne; exact hne rfl
          · rw [hs1, hs2, h1, h2] at hne; exact hne rfl
        rcases lt_or_gt_of_ne hm_ne with hlt | hgt
        · have := (hα_mono v₁).monotone
            (Fin.le_def.mpr hlt : (⟨m₁.val + 1, hm₁⟩ : Fin (nbrs v₁.1).length) ≤ m₂)
          linarith [harg₁.2, harg₂.1]
        · have := (hα_mono v₁).monotone
            (Fin.le_def.mpr hgt : (⟨m₂.val + 1, hm₂⟩ : Fin (nbrs v₁.1).length) ≤ m₁)
          linarith [harg₂.2, harg₁.1]
      · have hv12' : v₁.1 ≠ v₂.1 := fun e ↦ hv12 (Subtype.ext e)
        have h1 := hr_verts v₁.1 v₂.1 hv12'
        have htri : ‖ν v₁.1 - ν v₂.1‖ ≤ ‖z - ν v₁.1‖ + ‖z - ν v₂.1‖ := by
          calc ‖ν v₁.1 - ν v₂.1‖ = ‖-(z - ν v₁.1) + (z - ν v₂.1)‖ := by ring_nf
            _ ≤ ‖-(z - ν v₁.1)‖ + ‖z - ν v₂.1‖ := norm_add_le _ _
            _ = ‖z - ν v₁.1‖ + ‖z - ν v₂.1‖ := by rw [norm_neg]
        linarith

/-- **Simultaneous circular splitting of an independent set preserves planarity**: if `ν` is a
straight-line planar drawing of a finite graph `G`, `{v | split v = true}` is an independent set
in `G`, and for each `v` with `split v = true` the list `nbrs v` enumerates `G.neighborSet v`
without duplicates in circular ray order around `ν v`, then `multiSplitIndepGraph G split nbrs` is
topologically planar. -/
theorem isTopologicallyPlanar_multiSplitIndepGraph [Finite V] {G : _root_.SimpleGraph V}
    {ν : V → ℂ} (hD : G.IsPlanarDrawing ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))
    (split : V → Bool) (nbrs : V → List V)
    (hindep : ∀ u v : V, split u = true → split v = true → ¬ G.Adj u v)
    (hnodup : ∀ v : V, split v = true → (nbrs v).Nodup)
    (hmem : ∀ v w : V, split v = true → (w ∈ nbrs v ↔ G.Adj v w))
    (hcirc : ∀ v : V, split v = true → IsCircularRayOrder ν v (nbrs v)) :
    (multiSplitIndepGraph G split nbrs).IsTopologicallyPlanar := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let cChoice : {v : V // split v = true} → ℂ := fun v ↦ (hcirc v.1 v.2).choose
  have hc_norm : ∀ v, ‖cChoice v‖ = 1 := fun v ↦ (hcirc v.1 v.2).choose_spec.1
  let rev : V → Bool := fun v ↦
    if hv : split v = true then
      decide (¬ StrictMono (fun i : Fin (nbrs v).length ↦
        Complex.arg (cChoice ⟨v, hv⟩ * (ν (nbrs v)[i.val] - ν v))))
    else false
  let nbrs' : V → List V := fun v ↦ if rev v then (nbrs v).reverse else nbrs v
  suffices htop' : (multiSplitIndepGraph G split nbrs').IsTopologicallyPlanar by
    exact (multiSplitRevIso G split nbrs rev).isTopologicallyPlanar_iff.mpr htop'
  refine isTopologicallyPlanar_multiSplitIndepGraph_strictMono hD split nbrs' cChoice hc_norm
    hindep ?_ ?_ ?_
  · intro v; by_cases hr : rev v.1 <;> simp [nbrs', hr, hnodup v.1 v.2]
  · intro v w; by_cases hr : rev v.1 <;> simp [nbrs', hr, hmem v.1 w v.2]
  · intro v i j hij
    have hor := (hcirc v.1 v.2).choose_spec.2
    by_cases hsm : StrictMono (fun k : Fin (nbrs v.1).length ↦
        Complex.arg (cChoice v * (ν (nbrs v.1)[k.val] - ν v.1)))
    · have hrev : rev v.1 = false := by simp [rev, v.2, hsm]
      have hlen_eq : (nbrs' v.1).length = (nbrs v.1).length := by simp [nbrs', hrev]
      let i' : Fin (nbrs v.1).length := ⟨i.val, hlen_eq ▸ i.isLt⟩
      let j' : Fin (nbrs v.1).length := ⟨j.val, hlen_eq ▸ j.isLt⟩
      have hij' : i' < j' := Fin.mk_lt_mk.mpr hij
      have hi : (nbrs' v.1)[i.val] = (nbrs v.1)[i'.val] := by simp [nbrs', hrev, i']
      have hj : (nbrs' v.1)[j.val] = (nbrs v.1)[j'.val] := by simp [nbrs', hrev, j']
      dsimp only
      rw [hi, hj]
      exact hsm hij'
    · have hanti := hor.resolve_left hsm
      have hrev : rev v.1 = true := by simp [rev, v.2, hsm]
      have hlen_eq : (nbrs' v.1).length = (nbrs v.1).length := by simp [nbrs', hrev]
      let i' : Fin (nbrs v.1).length := ⟨(nbrs v.1).length - 1 - i.val, by omega⟩
      let j' : Fin (nbrs v.1).length := ⟨(nbrs v.1).length - 1 - j.val, by omega⟩
      have hji' : j' < i' := Fin.mk_lt_mk.mpr (by have := j.isLt; omega)
      have hi : (nbrs' v.1)[i.val] = (nbrs v.1)[i'.val] := by
        dsimp only [nbrs', i']; simp [hrev]
      have hj : (nbrs' v.1)[j.val] = (nbrs v.1)[j'.val] := by
        dsimp only [nbrs', j']; simp [hrev]
      dsimp only
      rw [hi, hj]
      exact hanti hji'

end VertexSplitting

/-! ### 3. Internal Non-Vacuity Witness -/

section Witnesses

private def k4SplitPos : Fin 4 → ℚ × ℚ
  | 0 => (0, 0)
  | 1 => (3, 0)
  | 2 => (0, 3)
  | 3 => (1, 1)

private theorem isRatPlanar_k4SplitPos :
    isRationalStraightLinePlanar 4
      (fun i j ↦ decide ((completeGraph (Fin 4)).Adj i j)) k4SplitPos = true := by
  decide

example : ∃ order : Fin ((subdivideEdgeGraph (completeGraph (Fin 4)) 0 1).degree (some 3)) ≃
    (subdivideEdgeGraph (completeGraph (Fin 4)) 0 1).neighborSet (some 3),
    (splitVertexPathGraph (subdivideEdgeGraph (completeGraph (Fin 4)) 0 1) (some 3)
      order).IsTopologicallyPlanar := by
  have hk4 : HasStraightLineDrawing (completeGraph (Fin 4)) :=
    isStraightLinePlanar_of_isRationalStraightLinePlanar (completeGraph (Fin 4)) k4SplitPos
      isRatPlanar_k4SplitPos
  have hadj : (completeGraph (Fin 4)).Adj (0 : Fin 4) 1 := by decide
  exact isTopologicallyPlanar_splitVertex_of_straightLinePlanar
    (isStraightLinePlanar_subdivideEdge hk4 hadj) (some 3)

end Witnesses

end SimpleGraph

end PaperLib

end
