module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree
public import PaperLib.Combinatorics.SimpleGraph.LineGraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Even Triangles and Whitney's Line-Graph Isomorphism Theorem

This module formalizes even triangles in line graphs, Krausz reconstruction for connected graphs on
at least five vertices, small-graph classification, and **Whitney's Line-Graph Isomorphism Theorem**
for arbitrary connected simple graphs (finite or infinite) across arbitrary universes:

1. **Even triangles and clique structure in line graphs**:
   - `SimpleGraph.IsEvenTriangle`: triangle `{a, b, c}` such that every external vertex has an
     even number (`0` or `2`) of neighbors in `{a, b, c}`.
   - `SimpleGraph.lineGraph_triangle_dichotomy` and
     `SimpleGraph.exists_mem_incidentEdgeSet_of_four_adj_lineGraph`: triangles in `L(G)` are
     either star-triangles or `K₃`-triangles, and every `4`-clique in `L(G)` is a star.
   - `SimpleGraph.isEvenTriangle_of_adj_triangle` and
     `SimpleGraph.not_isEvenTriangle_of_mem_incidentEdgeSet`: in a connected graph with `≥ 5`
     distinct vertices, `K₃`-triangles in `L(G)` are even while no star-triangle is even.
2. **Whitney's line-graph isomorphism theorem**:
   - `SimpleGraph.Connected.finite_of_finite_edgeSet` and
     `SimpleGraph.exists_five_distinct_of_lineGraph_iso`: connected graphs with finitely many edges
     are finite, and having `≥ 5` distinct vertices is invariant under line-graph isomorphism.
   - `SimpleGraph.exists_iso_with_lineGraph_eq_of_five_le`: for connected graphs with at least `5`
     distinct vertices, every `φ : G₁.lineGraph ≃g G₂.lineGraph` lifts to `ψ : G₁ ≃g G₂` with
     `ψ.lineGraph = φ`.
   - `SimpleGraph.iso_of_lineGraph_iso`: general Whitney isomorphism theorem for arbitrary
     connected simple graphs excluding `{cycleGraph 3, starGraph (0 : Fin 4)}`.

## Main declarations

- `SimpleGraph.IsEvenTriangle`, `SimpleGraph.isEvenTriangle_def`,
  `SimpleGraph.isEvenTriangle_iff`, `SimpleGraph.isEvenTriangle_iff_even_adj_count`,
  `SimpleGraph.Iso.isEvenTriangle_iff`
- `SimpleGraph.lineGraph_triangle_dichotomy`,
  `SimpleGraph.exists_mem_incidentEdgeSet_of_four_adj_lineGraph`,
  `SimpleGraph.isEvenTriangle_of_adj_triangle`,
  `SimpleGraph.not_isEvenTriangle_of_mem_incidentEdgeSet`
- `SimpleGraph.Connected.finite_of_finite_edgeSet`,
  `SimpleGraph.exists_five_distinct_of_lineGraph_iso`,
  `SimpleGraph.exists_iso_with_lineGraph_eq_of_five_le`,
  `SimpleGraph.iso_of_lineGraph_iso`
-/

public section

namespace SimpleGraph

/-! ### 1. Even Triangles and Line-Graph Clique Structure -/

section EvenTriangles

/-- A triangle `{a, b, c}` in a simple graph `H` is *even* if every vertex `x ∉ {a, b, c}` is
adjacent to an even number (`0` or `2`) of vertices in `{a, b, c}`. -/
def IsEvenTriangle {W : Type*} (H : SimpleGraph W) (a b c : W) : Prop :=
  H.Adj a b ∧ H.Adj b c ∧ H.Adj a c ∧
    ∀ x : W, x ≠ a → x ≠ b → x ≠ c →
      (¬ H.Adj x a ∧ ¬ H.Adj x b ∧ ¬ H.Adj x c) ∨
      (H.Adj x a ∧ H.Adj x b ∧ ¬ H.Adj x c) ∨
      (H.Adj x a ∧ ¬ H.Adj x b ∧ H.Adj x c) ∨
      (¬ H.Adj x a ∧ H.Adj x b ∧ H.Adj x c)

theorem isEvenTriangle_def {W : Type*} (H : SimpleGraph W) (a b c : W) :
    H.IsEvenTriangle a b c =
      (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c ∧
        ∀ x : W, x ≠ a → x ≠ b → x ≠ c →
          (¬ H.Adj x a ∧ ¬ H.Adj x b ∧ ¬ H.Adj x c) ∨
          (H.Adj x a ∧ H.Adj x b ∧ ¬ H.Adj x c) ∨
          (H.Adj x a ∧ ¬ H.Adj x b ∧ H.Adj x c) ∨
          (¬ H.Adj x a ∧ H.Adj x b ∧ H.Adj x c)) :=
  propext Iff.rfl

theorem isEvenTriangle_iff {W : Type*} {H : SimpleGraph W} {a b c : W} :
    H.IsEvenTriangle a b c ↔
      H.Adj a b ∧ H.Adj b c ∧ H.Adj a c ∧
        ∀ x : W, x ≠ a → x ≠ b → x ≠ c →
          (¬ H.Adj x a ∧ ¬ H.Adj x b ∧ ¬ H.Adj x c) ∨
          (H.Adj x a ∧ H.Adj x b ∧ ¬ H.Adj x c) ∨
          (H.Adj x a ∧ ¬ H.Adj x b ∧ H.Adj x c) ∨
          (¬ H.Adj x a ∧ H.Adj x b ∧ H.Adj x c) := Iff.rfl

/-- Decidable characterization of `IsEvenTriangle` via the parity of the neighbor count in
`{a, b, c}`. -/
theorem isEvenTriangle_iff_even_adj_count {W : Type*} (H : SimpleGraph W)
    [DecidableRel H.Adj] (a b c : W) :
    H.IsEvenTriangle a b c ↔
      H.Adj a b ∧ H.Adj b c ∧ H.Adj a c ∧
        ∀ x : W, x ≠ a → x ≠ b → x ≠ c →
          Even ((if H.Adj x a then 1 else 0) + (if H.Adj x b then 1 else 0) +
            (if H.Adj x c then 1 else 0)) := by
  rw [isEvenTriangle_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₄_congr fun x _ _ _ ↦ ?_
  by_cases ha : H.Adj x a <;> by_cases hb : H.Adj x b <;> by_cases hc : H.Adj x c <;>
    simp [ha, hb, hc, Nat.even_iff]

/-- Graph isomorphisms preserve and reflect `IsEvenTriangle`. -/
theorem Iso.isEvenTriangle_iff {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (φ : H₁ ≃g H₂) (a b c : W₁) :
    H₂.IsEvenTriangle (φ a) (φ b) (φ c) ↔ H₁.IsEvenTriangle a b c := by
  simp only [SimpleGraph.isEvenTriangle_iff, φ.map_adj_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hxa hxb hxc
    simpa only [φ.map_adj_iff] using
      h (φ x) (φ.injective.ne hxa) (φ.injective.ne hxb) (φ.injective.ne hxc)
  · intro h y hya hyb hyc
    have hxa : φ.symm y ≠ a := fun hEq ↦ hya (hEq ▸ (φ.apply_symm_apply y).symm)
    have hxb : φ.symm y ≠ b := fun hEq ↦ hyb (hEq ▸ (φ.apply_symm_apply y).symm)
    have hxc : φ.symm y ≠ c := fun hEq ↦ hyc (hEq ▸ (φ.apply_symm_apply y).symm)
    have ha' : H₁.Adj (φ.symm y) a ↔ H₂.Adj y (φ a) := by
      rw [← φ.map_adj_iff, φ.apply_symm_apply]
    have hb' : H₁.Adj (φ.symm y) b ↔ H₂.Adj y (φ b) := by
      rw [← φ.map_adj_iff, φ.apply_symm_apply]
    have hc' : H₁.Adj (φ.symm y) c ↔ H₂.Adj y (φ c) := by
      rw [← φ.map_adj_iff, φ.apply_symm_apply]
    simpa only [ha', hb', hc'] using h (φ.symm y) hxa hxb hxc

/-- Every triangle in `G.lineGraph` is either a star-triangle (three edges sharing a common
vertex) or a `K₃`-triangle (the three edges of a triangle in `G`). -/
theorem lineGraph_triangle_dichotomy {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ e₃ : G.edgeSet} (h12 : G.lineGraph.Adj e₁ e₂)
    (h23 : G.lineGraph.Adj e₂ e₃) (h13 : G.lineGraph.Adj e₁ e₃) :
    (∃ v : V, e₁ ∈ G.incidentEdgeSet v ∧ e₂ ∈ G.incidentEdgeSet v ∧
      e₃ ∈ G.incidentEdgeSet v) ∨
    (∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧
      e₁.1 = s(u, v) ∧ e₂.1 = s(v, w) ∧ e₃.1 = s(u, w)) := by
  obtain ⟨hne12, v, hv1, hv2⟩ := lineGraph_adj_iff_exists.mp h12
  by_cases hv3 : v ∈ (e₃.1 : Sym2 V)
  · exact Or.inl ⟨v, hv1, hv2, hv3⟩
  · right
    let u : V := hv1.other
    let w : V := hv2.other
    have hu1 : s(v, u) = e₁.1 := Sym2.other_spec hv1
    have hw2 : s(v, w) = e₂.1 := Sym2.other_spec hv2
    have huw : u ≠ w := fun h ↦ hne12 (Subtype.ext (hu1.symm.trans (h ▸ hw2)))
    obtain ⟨-, a, ha1, ha3⟩ := lineGraph_adj_iff_exists.mp h13
    have hua : u ∈ (e₃.1 : Sym2 V) := by
      rcases Sym2.mem_iff.mp (hu1 ▸ ha1) with rfl | rfl
      · exact (hv3 ha3).elim
      · exact ha3
    obtain ⟨-, b, hb2, hb3⟩ := lineGraph_adj_iff_exists.mp h23
    have hwb : w ∈ (e₃.1 : Sym2 V) := by
      rcases Sym2.mem_iff.mp (hw2 ▸ hb2) with rfl | rfl
      · exact (hv3 hb3).elim
      · exact hb3
    have he3 : e₃.1 = s(u, w) := (Sym2.mem_and_mem_iff huw).mp ⟨hua, hwb⟩
    have huv : G.Adj u v := by rw [← mem_edgeSet, Sym2.eq_swap, hu1]; exact e₁.2
    have hvw : G.Adj v w := by rw [← mem_edgeSet, hw2]; exact e₂.2
    have huwAdj : G.Adj u w := by rw [← mem_edgeSet, ← he3]; exact e₃.2
    exact ⟨u, v, w, huv, hvw, huwAdj, hu1.symm.trans Sym2.eq_swap, hw2.symm, he3⟩

/-- Four pairwise adjacent vertices of `G.lineGraph` share a common vertex in `G`. -/
theorem exists_mem_incidentEdgeSet_of_four_adj_lineGraph {V : Type*} {G : SimpleGraph V}
    {e₀ e₁ e₂ e₃ : G.edgeSet}
    (h01 : G.lineGraph.Adj e₀ e₁) (h02 : G.lineGraph.Adj e₀ e₂) (h03 : G.lineGraph.Adj e₀ e₃)
    (h12 : G.lineGraph.Adj e₁ e₂) (h13 : G.lineGraph.Adj e₁ e₃) (h23 : G.lineGraph.Adj e₂ e₃) :
    ∃ v : V, e₀ ∈ G.incidentEdgeSet v ∧ e₁ ∈ G.incidentEdgeSet v ∧
      e₂ ∈ G.incidentEdgeSet v ∧ e₃ ∈ G.incidentEdgeSet v := by
  rcases lineGraph_triangle_dichotomy h01 h12 h02 with
    ⟨v, hv0, hv1, hv2⟩ | ⟨u, v, w, _, _, _, he0, he1, he2⟩
  · by_cases hv3 : v ∈ (e₃.1 : Sym2 V)
    · exact ⟨v, hv0, hv1, hv2, hv3⟩
    · exfalso
      let x₀ := hv0.other; let x₁ := hv1.other; let x₂ := hv2.other
      have hx0 : s(v, x₀) = e₀.1 := Sym2.other_spec hv0
      have hx1 : s(v, x₁) = e₁.1 := Sym2.other_spec hv1
      have hx2 : s(v, x₂) = e₂.1 := Sym2.other_spec hv2
      have h01' : x₀ ≠ x₁ := fun h ↦ h01.ne (Subtype.ext (hx0.symm.trans (h ▸ hx1)))
      have h02' : x₀ ≠ x₂ := fun h ↦ h02.ne (Subtype.ext (hx0.symm.trans (h ▸ hx2)))
      have h12' : x₁ ≠ x₂ := fun h ↦ h12.ne (Subtype.ext (hx1.symm.trans (h ▸ hx2)))
      have hmem : ∀ {x : V} {e : G.edgeSet}, s(v, x) = e.1 → G.lineGraph.Adj e e₃ →
          x ∈ (e₃.1 : Sym2 V) := by
        intro x e hx hadj
        obtain ⟨-, a, ha, ha3⟩ := lineGraph_adj_iff_exists.mp hadj
        rw [← hx, Sym2.mem_iff] at ha
        rcases ha with rfl | rfl
        · exact (hv3 ha3).elim
        · exact ha3
      have hmx0 := hmem hx0 h03; have hmx1 := hmem hx1 h13; have hmx2 := hmem hx2 h23
      have he3_eq : e₃.1 = s(x₀, x₁) := (Sym2.mem_and_mem_iff h01').mp ⟨hmx0, hmx1⟩
      exact (Sym2.mem_iff.mp (he3_eq ▸ hmx2)).elim (fun h ↦ h02' h.symm) (fun h ↦ h12' h.symm)
  · exfalso
    obtain ⟨-, a, ha0, ha3⟩ := lineGraph_adj_iff_exists.mp h03
    obtain ⟨-, b, hb1, hb3⟩ := lineGraph_adj_iff_exists.mp h13
    obtain ⟨-, c, hc2, hc3⟩ := lineGraph_adj_iff_exists.mp h23
    rw [he0, Sym2.mem_iff] at ha0; rw [he1, Sym2.mem_iff] at hb1; rw [he2, Sym2.mem_iff] at hc2
    have huv : u ≠ v := by rintro rfl; exact h12.ne (Subtype.ext (he1.trans he2.symm))
    have hvw : v ≠ w := by rintro rfl; exact h02.ne (Subtype.ext (he0.trans he2.symm))
    have huw : u ≠ w := by
      rintro rfl; exact h01.ne (Subtype.ext (he0.trans (Sym2.eq_swap.trans he1.symm)))
    have hcontra : ∀ {x y : V} {e : G.edgeSet}, x ≠ y → e.1 = s(x, y) →
        x ∈ (e₃.1 : Sym2 V) → y ∈ (e₃.1 : Sym2 V) → G.lineGraph.Adj e e₃ → False :=
      fun hxy he hx hy hadj ↦
        hadj.ne (Subtype.ext (he.trans ((Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩).symm))
    rcases ha0 with rfl | rfl <;> rcases hb1 with rfl | rfl
    · exact hcontra huv he0 ha3 hb3 h03
    · exact hcontra huw he2 ha3 hb3 h23
    · rcases hc2 with rfl | rfl
      · exact hcontra huv he0 hc3 ha3 h03
      · exact hcontra hvw he1 ha3 hc3 h13
    · exact hcontra hvw he1 ha3 hb3 h13

/-- Every `K₃`-triangle in `G` yields an even triangle in `G.lineGraph`. -/
theorem isEvenTriangle_of_adj_triangle {V : Type*} (G : SimpleGraph V)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) :
    G.lineGraph.IsEvenTriangle ⟨s(u, v), huv⟩ ⟨s(v, w), hvw⟩ ⟨s(u, w), huw⟩ := by
  let e₁ : G.edgeSet := ⟨s(u, v), huv⟩
  let e₂ : G.edgeSet := ⟨s(v, w), hvw⟩
  let e₃ : G.edgeSet := ⟨s(u, w), huw⟩
  have hpair : ∀ {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z),
      G.lineGraph.Adj ⟨s(x, y), hxy⟩ ⟨s(y, z), hyz⟩ := by
    intro x y z hxy hyz hxz
    refine lineGraph_adj_iff_exists.mpr ⟨fun h ↦ ?_, y, by simp, by simp⟩
    have hz : z ∈ s(x, y) := by
      rw [show s(x, y) = s(y, z) from congrArg Subtype.val h]; exact Sym2.mem_mk_right y z
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hxz.ne rfl
    · exact hyz.ne rfl
  have h12 : G.lineGraph.Adj e₁ e₂ := hpair huv hvw huw
  have h23 : G.lineGraph.Adj e₂ e₃ := by
    convert hpair hvw huw.symm huv.symm using 2; exact Subtype.ext Sym2.eq_swap
  have h13 : G.lineGraph.Adj e₁ e₃ := by
    convert hpair huv.symm huw hvw using 2; exact Subtype.ext Sym2.eq_swap
  rw [isEvenTriangle_iff]
  refine ⟨h12, h23, h13, fun f hf1 hf2 hf3 ↦ ?_⟩
  have hadj_mem : ∀ {x y : V} {hxy : G.Adj x y}, f ≠ ⟨s(x, y), hxy⟩ →
      (G.lineGraph.Adj f ⟨s(x, y), hxy⟩ ↔ x ∈ (f.1 : Sym2 V) ∨ y ∈ (f.1 : Sym2 V)) := by
    intro x y hxy hne
    rw [lineGraph_adj_iff_exists]
    simp only [hne, ne_eq, not_false_eq_true, true_and, Sym2.mem_iff]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx.elim (fun h ↦ Or.inl (h ▸ hz)) (fun h ↦ Or.inr (h ▸ hz)),
      fun h ↦ h.elim (fun hx ↦ ⟨x, hx, Or.inl rfl⟩) (fun hy ↦ ⟨y, hy, Or.inr rfl⟩)⟩
  rw [hadj_mem hf1, hadj_mem hf2, hadj_mem hf3]
  by_cases hu : u ∈ (f.1 : Sym2 V) <;> by_cases hv : v ∈ (f.1 : Sym2 V) <;>
    by_cases hw : w ∈ (f.1 : Sym2 V)
  · exact (hf1 (Subtype.ext ((Sym2.mem_and_mem_iff huv.ne).mp ⟨hu, hv⟩))).elim
  · exact (hf1 (Subtype.ext ((Sym2.mem_and_mem_iff huv.ne).mp ⟨hu, hv⟩))).elim
  · exact (hf3 (Subtype.ext ((Sym2.mem_and_mem_iff huw.ne).mp ⟨hu, hw⟩))).elim
  · simp [hu, hv, hw]
  · exact (hf2 (Subtype.ext ((Sym2.mem_and_mem_iff hvw.ne).mp ⟨hv, hw⟩))).elim
  · simp [hu, hv, hw]
  · simp [hu, hv, hw]
  · simp [hu, hv, hw]

private lemma Walk.exists_boundary_adj {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {a b : V}, G.Walk a b → a ∈ S → b ∉ S → ∃ s ∈ S, ∃ w ∉ S, G.Adj s w
  | _, _, .nil, ha, hb => (hb ha).elim
  | _, _, .cons (v := c) hadj q, ha, hb => by
    classical
    by_cases hc : c ∈ S
    · exact q.exists_boundary_adj hc hb
    · exact ⟨_, ha, _, hc, hadj⟩

private lemma exists_not_mem_of_five_le {V : Type*}
    (h5 : ∃ v₁ v₂ v₃ v₄ v₅ : V, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    (S : Finset V) (hS : S.card ≤ 4) : ∃ x : V, x ∉ S := by
  classical
  obtain ⟨v₁, v₂, v₃, v₄, v₅, hpw⟩ := h5
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  rcases hpw with ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
  by_contra hnone; push Not at hnone
  have hT : ({v₁, v₂, v₃, v₄, v₅} : Finset V) ⊆ S := fun z _ ↦ hnone z
  have hcard : ({v₁, v₂, v₃, v₄, v₅} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
      Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
      Finset.card_insert_of_notMem (by simp [h34, h35]),
      Finset.card_insert_of_notMem (by simp [h45]), Finset.card_singleton]
  have := Finset.card_le_card hT; omega

/-- In a connected simple graph with at least `5` distinct vertices, no star-triangle in
`G.lineGraph` is an even triangle. -/
theorem not_isEvenTriangle_of_mem_incidentEdgeSet {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected)
    (h5 : ∃ v₁ v₂ v₃ v₄ v₅ : V, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    {v : V} {e₁ e₂ e₃ : G.edgeSet}
    (h1 : e₁ ∈ G.incidentEdgeSet v) (h2 : e₂ ∈ G.incidentEdgeSet v)
    (h3 : e₃ ∈ G.incidentEdgeSet v) :
    ¬ G.lineGraph.IsEvenTriangle e₁ e₂ e₃ := by
  classical
  intro heven
  rcases isEvenTriangle_iff.mp heven with ⟨h12, h23, h13, hfor⟩
  have h1' : v ∈ (e₁.1 : Sym2 V) := h1
  have h2' : v ∈ (e₂.1 : Sym2 V) := h2
  have h3' : v ∈ (e₃.1 : Sym2 V) := h3
  let u₁ := h1'.other; let u₂ := h2'.other; let u₃ := h3'.other
  have hu1 : s(v, u₁) = e₁.1 := Sym2.other_spec h1'
  have hu2 : s(v, u₂) = e₂.1 := Sym2.other_spec h2'
  have hu3 : s(v, u₃) = e₃.1 := Sym2.other_spec h3'
  have hvu1 : u₁ ≠ v := Sym2.other_ne (G.not_isDiag_of_mem_edgeSet e₁.2) h1'
  have hvu2 : u₂ ≠ v := Sym2.other_ne (G.not_isDiag_of_mem_edgeSet e₂.2) h2'
  have hvu3 : u₃ ≠ v := Sym2.other_ne (G.not_isDiag_of_mem_edgeSet e₃.2) h3'
  have hu12 : u₁ ≠ u₂ := fun h ↦ h12.ne (Subtype.ext (hu1.symm.trans (h ▸ hu2)))
  have hu23 : u₂ ≠ u₃ := fun h ↦ h23.ne (Subtype.ext (hu2.symm.trans (h ▸ hu3)))
  have hu13 : u₁ ≠ u₃ := fun h ↦ h13.ne (Subtype.ext (hu1.symm.trans (h ▸ hu3)))
  let S : Finset V := {v, u₁, u₂, u₃}
  have hScard : S.card ≤ 4 := le_trans (Finset.card_insert_le _ _)
    (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)))
  obtain ⟨x, hxS⟩ := exists_not_mem_of_five_le h5 S hScard
  obtain ⟨p⟩ := hG v x
  obtain ⟨s, hs, w, hw, hadj⟩ := p.exists_boundary_adj
    (Finset.mem_coe.mpr (by simp [S])) (Finset.mem_coe.not.mpr hxS)
  let f : G.edgeSet := ⟨s(s, w), hadj⟩
  have hwS : w ∉ S := Finset.mem_coe.not.mp hw
  have hne_of : ∀ {u : V} {e : G.edgeSet}, s(v, u) = e.1 → u ∈ S → f ≠ e := by
    intro u e he hu h
    have hw_mem : w ∈ s(v, u) := by rw [he, ← congrArg Subtype.val h]; exact Sym2.mem_mk_right s w
    rcases Sym2.mem_iff.mp hw_mem with rfl | rfl
    · exact hwS (by simp [S])
    · exact hwS hu
  have hne1 := hne_of hu1 (by simp [S])
  have hne2 := hne_of hu2 (by simp [S])
  have hne3 := hne_of hu3 (by simp [S])
  have hf_even := hfor f hne1 hne2 hne3
  have hsS : s ∈ S := Finset.mem_coe.mp hs
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hsS
  have hadj_not : ∀ {y : V} {e : G.edgeSet}, s(v, y) = e.1 → y ∈ S → s ≠ v → s ≠ y →
      ¬ G.lineGraph.Adj f e := by
    intro y e he hyS hsv hsy hadjL
    obtain ⟨-, z, hzf, hze⟩ := lineGraph_adj_iff_exists.mp hadjL
    rw [← he, Sym2.mem_iff] at hze
    have hzf' : z = s ∨ z = w := by simpa [f, Sym2.mem_iff] using hzf
    rcases hze with rfl | rfl <;> rcases hzf' with h1 | h2
    · exact hsv h1.symm
    · exact hwS (h2 ▸ (by simp [S]))
    · exact hsy h1.symm
    · exact hwS (h2 ▸ hyS)
  rcases hsS with rfl | rfl | rfl | rfl
  · have := lineGraph_adj_iff_exists.mpr ⟨hne1, s, by simp [f], h1'⟩
    have := lineGraph_adj_iff_exists.mpr ⟨hne2, s, by simp [f], h2'⟩
    have := lineGraph_adj_iff_exists.mpr ⟨hne3, s, by simp [f], h3'⟩; tauto
  · have := lineGraph_adj_iff_exists.mpr ⟨hne1, u₁, by simp [f], hu1 ▸ Sym2.mem_mk_right v u₁⟩
    have := hadj_not hu2 (by simp [S]) hvu1 hu12
    have := hadj_not hu3 (by simp [S]) hvu1 hu13; tauto
  · have := lineGraph_adj_iff_exists.mpr ⟨hne2, u₂, by simp [f], hu2 ▸ Sym2.mem_mk_right v u₂⟩
    have := hadj_not hu1 (by simp [S]) hvu2 hu12.symm
    have := hadj_not hu3 (by simp [S]) hvu2 hu23; tauto
  · have := lineGraph_adj_iff_exists.mpr ⟨hne3, u₃, by simp [f], hu3 ▸ Sym2.mem_mk_right v u₃⟩
    have := hadj_not hu1 (by simp [S]) hvu3 hu13.symm
    have := hadj_not hu2 (by simp [S]) hvu3 hu23.symm; tauto

end EvenTriangles

/-! ### 2. Krausz Reconstruction for Graphs on at Least Five Vertices -/

section WhitneyFiveLe

private lemma incidentEdgeSet_nonempty_of_nontrivial {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) [Nontrivial V] (x : V) : (G.incidentEdgeSet x).Nonempty := by
  obtain ⟨y, hxy⟩ := exists_ne x
  obtain ⟨p⟩ := hG x y
  exact ⟨⟨s(x, p.snd), p.adj_snd (Walk.not_nil_of_ne hxy.symm)⟩, Sym2.mem_mk_left x p.snd⟩

private lemma nontrivial_of_five_le {V : Type*}
    (h5 : ∃ v₁ v₂ v₃ v₄ v₅ : V, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·)) : Nontrivial V := by
  obtain ⟨v₁, v₂, _, _, _, hpw⟩ := h5
  exact ⟨⟨v₁, v₂, (List.pairwise_cons.mp hpw).1 v₂ (by simp)⟩⟩

private lemma exists_other_mem_incidentEdgeSet_of_singleton {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected)
    (h5 : ∃ v₁ v₂ v₃ v₄ v₅ : V, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    {x u : V} {e : G.edgeSet} (he_eq : e.1 = s(x, u))
    (huniq : G.incidentEdgeSet x = {e}) :
    ∃ e' ∈ G.incidentEdgeSet u, e' ≠ e := by
  classical
  let S : Finset V := {x, u}
  obtain ⟨z, hzS⟩ := exists_not_mem_of_five_le h5 S (Finset.card_le_two.trans (by omega))
  obtain ⟨p⟩ := hG x z
  obtain ⟨s, hs, w, hw, hadj⟩ := p.exists_boundary_adj
    (Finset.mem_coe.mpr (by simp [S])) (Finset.mem_coe.not.mpr hzS)
  have hwS : w ∉ S := Finset.mem_coe.not.mp hw
  have hs_ne_x : s ≠ x := by
    intro hsx; rw [hsx] at hadj
    have hmem : (⟨s(x, w), hadj⟩ : G.edgeSet) ∈ G.incidentEdgeSet x := Sym2.mem_mk_left x w
    rw [huniq, Set.mem_singleton_iff] at hmem
    have hw_mem : w ∈ s(x, u) := he_eq ▸ ((congrArg Subtype.val hmem) ▸ Sym2.mem_mk_right x w)
    exact hwS (by rcases Sym2.mem_iff.mp hw_mem with rfl | rfl <;> simp [S])
  have hs_or : s = x ∨ s = u := by simpa [S] using Finset.mem_coe.mp hs
  have hsu : s = u := hs_or.resolve_left hs_ne_x
  rw [hsu] at hadj
  refine ⟨⟨s(u, w), hadj⟩, Sym2.mem_mk_left u w, fun h ↦ hwS ?_⟩
  have hw_mem : w ∈ s(x, u) := he_eq ▸ ((congrArg Subtype.val h) ▸ Sym2.mem_mk_right u w)
  rcases Sym2.mem_iff.mp hw_mem with rfl | rfl <;> simp [S]

private lemma image_incidentEdgeSet_subset_of_nontrivial {V₁ : Type*} {V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected)
    (h5₁ : ∃ v₁ v₂ v₃ v₄ v₅ : V₁, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    (φ : G₁.lineGraph ≃g G₂.lineGraph) {x : V₁} {e₁ e₂ : G₁.edgeSet}
    (he1 : e₁ ∈ G₁.incidentEdgeSet x) (he2 : e₂ ∈ G₁.incidentEdgeSet x) (hne : e₁ ≠ e₂) :
    ∃ y : V₂, φ e₁ ∈ G₂.incidentEdgeSet y ∧ φ e₂ ∈ G₂.incidentEdgeSet y ∧
      φ '' G₁.incidentEdgeSet x ⊆ G₂.incidentEdgeSet y := by
  have hadj12 : G₁.lineGraph.Adj e₁ e₂ := lineGraph_adj_iff_exists.mpr ⟨hne, x, he1, he2⟩
  obtain ⟨-, y, hy1, hy2⟩ := lineGraph_adj_iff_exists.mp (φ.map_adj_iff.mpr hadj12)
  refine ⟨y, hy1, hy2, ?_⟩
  rintro f ⟨e, he, rfl⟩
  by_cases h1 : e = e₁
  · exact h1 ▸ hy1
  · by_cases h2 : e = e₂
    · exact h2 ▸ hy2
    · have hnot' : ¬ G₂.lineGraph.IsEvenTriangle (φ e₁) (φ e₂) (φ e) := by
        rw [φ.isEvenTriangle_iff]
        exact not_isEvenTriangle_of_mem_incidentEdgeSet hG₁ h5₁ he1 he2 he
      have hadj13 : G₂.lineGraph.Adj (φ e₁) (φ e) :=
        φ.map_adj_iff.mpr (lineGraph_adj_iff_exists.mpr ⟨Ne.symm h1, x, he1, he⟩)
      have hadj23 : G₂.lineGraph.Adj (φ e₂) (φ e) :=
        φ.map_adj_iff.mpr (lineGraph_adj_iff_exists.mpr ⟨Ne.symm h2, x, he2, he⟩)
      have hadj12' : G₂.lineGraph.Adj (φ e₁) (φ e₂) := φ.map_adj_iff.mpr hadj12
      rcases lineGraph_triangle_dichotomy hadj12' hadj23 hadj13 with
        ⟨y', hy1', hy2', hy3'⟩ | ⟨a, b, c, hab, hbc, hac, he1', he2', he3'⟩
      · have hyy' : y = y' := by
          by_contra hne_yy'
          exact hadj12'.ne (subsingleton_inter_incidentEdgeSet G₂ hne_yy' ⟨hy1, hy1'⟩ ⟨hy2, hy2'⟩)
        exact hyy' ▸ hy3'
      · exfalso; apply hnot'
        rw [show φ e₁ = ⟨s(a, b), hab⟩ from Subtype.ext he1',
          show φ e₂ = ⟨s(b, c), hbc⟩ from Subtype.ext he2',
          show φ e = ⟨s(a, c), hac⟩ from Subtype.ext he3']
        exact isEvenTriangle_of_adj_triangle G₂ hab hbc hac

private lemma exists_unique_incidentEdgeSet_eq_of_both_five_le {V₁ : Type*} {V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (h5₁ : ∃ v₁ v₂ v₃ v₄ v₅ : V₁, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    (h5₂ : ∃ v₁ v₂ v₃ v₄ v₅ : V₂, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    (φ : G₁.lineGraph ≃g G₂.lineGraph) (x : V₁) :
    ∃! y : V₂, φ '' G₁.incidentEdgeSet x = G₂.incidentEdgeSet y := by
  have : Nontrivial V₁ := nontrivial_of_five_le h5₁
  have : Nontrivial V₂ := nontrivial_of_five_le h5₂
  have deg_ge_two : ∀ (x₀ : V₁) (e₁ e₂ : G₁.edgeSet),
      e₁ ∈ G₁.incidentEdgeSet x₀ → e₂ ∈ G₁.incidentEdgeSet x₀ → e₁ ≠ e₂ →
      ∃! y : V₂, φ '' G₁.incidentEdgeSet x₀ = G₂.incidentEdgeSet y := by
    intro x₀ e₁ e₂ he1 he2 hne
    obtain ⟨y, hy1, hy2, hsub⟩ :=
      image_incidentEdgeSet_subset_of_nontrivial hG₁ h5₁ φ he1 he2 hne
    obtain ⟨x', hx1', hx2', hsub'⟩ :=
      image_incidentEdgeSet_subset_of_nontrivial hG₂ h5₂ φ.symm hy1 hy2 (φ.injective.ne hne)
    have hxx' : x₀ = x' := by
      by_contra hne_xx'
      have hx1 : e₁ ∈ G₁.incidentEdgeSet x' := by simpa using hx1'
      have hx2 : e₂ ∈ G₁.incidentEdgeSet x' := by simpa using hx2'
      exact hne (subsingleton_inter_incidentEdgeSet G₁ hne_xx' ⟨he1, hx1⟩ ⟨he2, hx2⟩)
    subst hxx'
    have heq : φ '' G₁.incidentEdgeSet x₀ = G₂.incidentEdgeSet y :=
      Set.Subset.antisymm hsub fun f hf ↦ ⟨φ.symm f, hsub' ⟨f, hf, rfl⟩, φ.apply_symm_apply f⟩
    refine ⟨y, heq, fun y' heq' ↦ ?_⟩
    dsimp only at heq'
    by_contra hyy'
    have hy1' : φ e₁ ∈ G₂.incidentEdgeSet y' := by rw [← heq']; exact ⟨e₁, he1, rfl⟩
    have hy2' : φ e₂ ∈ G₂.incidentEdgeSet y' := by rw [← heq']; exact ⟨e₂, he2, rfl⟩
    exact φ.injective.ne hne (subsingleton_inter_incidentEdgeSet G₂ hyy' ⟨hy1', hy1⟩ ⟨hy2', hy2⟩)
  by_cases hnt : ∃ e₁ e₂ : G₁.edgeSet,
      e₁ ∈ G₁.incidentEdgeSet x ∧ e₂ ∈ G₁.incidentEdgeSet x ∧ e₁ ≠ e₂
  · obtain ⟨e₁, e₂, he1, he2, hne⟩ := hnt; exact deg_ge_two x e₁ e₂ he1 he2 hne
  · push Not at hnt
    obtain ⟨e, he⟩ := incidentEdgeSet_nonempty_of_nontrivial hG₁ x
    have huniq_x : G₁.incidentEdgeSet x = {e} := by
      ext e'; exact ⟨fun he' ↦ hnt e' e he' he, fun h ↦ h ▸ he⟩
    have hx_mem : x ∈ (e.1 : Sym2 V₁) := he
    let u := hx_mem.other
    have hxu : s(x, u) = e.1 := Sym2.other_spec hx_mem
    obtain ⟨e', he'u, he'ne⟩ :=
      exists_other_mem_incidentEdgeSet_of_singleton hG₁ h5₁ hxu.symm huniq_x
    have he_u : e ∈ G₁.incidentEdgeSet u := by
      change u ∈ (e.1 : Sym2 V₁); rw [← hxu]; exact Sym2.mem_mk_right x u
    obtain ⟨yu, hyu_eq, -⟩ := deg_ge_two u e e' he_u he'u he'ne.symm
    have hyu_mem : yu ∈ ((φ e).1 : Sym2 V₂) := by
      change φ e ∈ G₂.incidentEdgeSet yu; rw [← hyu_eq]; exact ⟨e, he_u, rfl⟩
    let y := hyu_mem.other
    have hy_eq_pair : s(yu, y) = (φ e).1 := Sym2.other_spec hyu_mem
    have hy_ne_yu : y ≠ yu := Sym2.other_ne (G₂.not_isDiag_of_mem_edgeSet (φ e).2) hyu_mem
    have hfy : φ e ∈ G₂.incidentEdgeSet y := by
      change y ∈ ((φ e).1 : Sym2 V₂); rw [← hy_eq_pair]; exact Sym2.mem_mk_right yu y
    have hy_uniq : G₂.incidentEdgeSet y = {φ e} := by
      ext f
      refine ⟨fun hf ↦ ?_, fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hfy⟩
      by_contra hnot_mem
      have hfne : f ≠ φ e := hnot_mem
      obtain ⟨x', hx1', hx2', _⟩ :=
        image_incidentEdgeSet_subset_of_nontrivial hG₂ h5₂ φ.symm hfy hf hfne.symm
      have hx'mem : x' ∈ (e.1 : Sym2 V₁) := by simpa using hx1'
      rw [← hxu, Sym2.mem_iff] at hx'mem
      rcases hx'mem with hx'eq | hx'eq
      · have hf' : φ.symm f ∈ G₁.incidentEdgeSet x := by simpa [hx'eq] using hx2'
        rw [huniq_x, Set.mem_singleton_iff] at hf'
        exact hfne (by simpa using congrArg φ hf')
      · have hf' : φ.symm f ∈ G₁.incidentEdgeSet u := by simpa [hx'eq] using hx2'
        exact hfne (subsingleton_inter_incidentEdgeSet G₂ hy_ne_yu
          ⟨hf, hyu_eq ▸ ⟨φ.symm f, hf', by simp⟩⟩ ⟨hfy, hyu_mem⟩)
    refine ⟨y, ?_, fun y' hy' ↦ ?_⟩
    · dsimp only; rw [huniq_x, Set.image_singleton, hy_uniq]
    · dsimp only at hy'
      have hmem' : y' ∈ ((φ e).1 : Sym2 V₂) := by
        change φ e ∈ G₂.incidentEdgeSet y'; rw [← hy']; exact ⟨e, he, rfl⟩
      rw [← hy_eq_pair, Sym2.mem_iff] at hmem'
      rcases hmem' with rfl | rfl
      · exfalso
        have hmem_x : φ e' ∈ φ '' G₁.incidentEdgeSet x := hy'.symm ▸ (hyu_eq ▸ ⟨e', he'u, rfl⟩)
        rw [huniq_x, Set.image_singleton, Set.mem_singleton_iff] at hmem_x
        exact he'ne (φ.injective hmem_x)
      · rfl

private lemma exists_iso_with_lineGraph_eq_of_both_five_le {V₁ : Type*} {V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (h5₁ : ∃ v₁ v₂ v₃ v₄ v₅ : V₁, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    (h5₂ : ∃ v₁ v₂ v₃ v₄ v₅ : V₂, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·))
    (φ : G₁.lineGraph ≃g G₂.lineGraph) :
    ∃ ψ : G₁ ≃g G₂, ψ.lineGraph = φ := by
  have hex₁ := exists_unique_incidentEdgeSet_eq_of_both_five_le hG₁ hG₂ h5₁ h5₂ φ
  have hex₂ := exists_unique_incidentEdgeSet_eq_of_both_five_le hG₂ hG₁ h5₂ h5₁ φ.symm
  let f : V₁ → V₂ := fun x ↦ Classical.choose (hex₁ x).exists
  let g : V₂ → V₁ := fun y ↦ Classical.choose (hex₂ y).exists
  have hf_spec : ∀ x, φ '' G₁.incidentEdgeSet x = G₂.incidentEdgeSet (f x) :=
    fun x ↦ Classical.choose_spec (hex₁ x).exists
  have hg_spec : ∀ y, φ.symm '' G₂.incidentEdgeSet y = G₁.incidentEdgeSet (g y) :=
    fun y ↦ Classical.choose_spec (hex₂ y).exists
  let eV : V₁ ≃ V₂ :=
    { toFun := f, invFun := g
      left_inv := fun x ↦ (hex₂ (f x)).unique (hg_spec (f x))
        (by rw [← hf_spec x, Set.image_image]; simp)
      right_inv := fun y ↦ (hex₁ (g y)).unique (hf_spec (g y))
        (by rw [← hg_spec y, Set.image_image]; simp) }
  let ψ : G₁ ≃g G₂ :=
    { toEquiv := eV
      map_rel_iff' := fun {x₁ x₂} ↦ by
        by_cases h12 : x₁ = x₂
        · subst h12; simp
        · rw [← G₂.inter_incidentEdgeSet_nonempty_iff (eV.injective.ne h12),
            ← G₁.inter_incidentEdgeSet_nonempty_iff h12]
          change (G₂.incidentEdgeSet (f x₁) ∩ G₂.incidentEdgeSet (f x₂)).Nonempty ↔
            (G₁.incidentEdgeSet x₁ ∩ G₁.incidentEdgeSet x₂).Nonempty
          rw [← hf_spec x₁, ← hf_spec x₂, ← Set.image_inter φ.injective, Set.image_nonempty] }
  refine ⟨ψ, RelIso.ext fun e ↦ Subtype.ext ?_⟩
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ x₁ x₂ =>
  have hinter : φ ⟨s(x₁, x₂), he⟩ ∈
      G₂.incidentEdgeSet (ψ x₁) ∩ G₂.incidentEdgeSet (ψ x₂) :=
    ⟨(hf_spec x₁) ▸ ⟨_, Sym2.mem_mk_left x₁ x₂, rfl⟩,
     (hf_spec x₂) ▸ ⟨_, Sym2.mem_mk_right x₁ x₂, rfl⟩⟩
  have hadj : G₁.Adj x₁ x₂ := he
  rw [G₂.inter_incidentEdgeSet_eq_singleton (ψ.map_adj_iff.mpr hadj),
    Set.mem_singleton_iff] at hinter
  exact (show (ψ.lineGraph ⟨s(x₁, x₂), he⟩).1 = s(ψ x₁, ψ x₂) from rfl).trans
    (congrArg Subtype.val hinter).symm

end WhitneyFiveLe

/-! ### 3. Small-Graph Classification and Whitney's Isomorphism Theorem -/

section WhitneyGeneral

/-- A connected simple graph with finitely many edges has finitely many vertices. -/
theorem Connected.finite_of_finite_edgeSet {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) [Finite G.edgeSet] : Finite V := by
  by_cases hsub : Subsingleton V
  · exact Finite.of_subsingleton
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have huniv : (Set.univ : Set V) ⊆ ⋃ e : G.edgeSet, {v : V | v ∈ (e.1 : Sym2 V)} := by
      intro v _
      obtain ⟨w, hvw⟩ := (hG.preconnected.support_eq_univ ▸ Set.mem_univ v : v ∈ G.support)
      exact Set.mem_iUnion.mpr ⟨⟨s(v, w), hvw⟩, Sym2.mem_mk_left v w⟩
    have hfin_edge : ∀ e : G.edgeSet, ({v : V | v ∈ (e.1 : Sym2 V)}).Finite := by
      rintro ⟨e, _⟩
      induction e using Sym2.ind with | _ a b =>
      exact ((Set.finite_singleton b).insert a).subset fun z hz ↦ by simpa [Sym2.mem_iff] using hz
    exact Set.finite_univ_iff.mp ((Set.finite_iUnion hfin_edge).subset huniv)

private lemma exists_five_distinct_iff_of_fintype {V : Type*} [Fintype V] :
    (∃ v₁ v₂ v₃ v₄ v₅ : V, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·)) ↔ 5 ≤ Fintype.card V := by
  classical
  constructor
  · rintro ⟨v₁, v₂, v₃, v₄, v₅, hpw⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hpw
    rcases hpw with ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
    let T : Finset V := {v₁, v₂, v₃, v₄, v₅}
    have hTcard : T.card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
        Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
        Finset.card_insert_of_notMem (by simp [h34, h35]),
        Finset.card_insert_of_notMem (by simp [h45]), Finset.card_singleton]
    exact hTcard ▸ Finset.card_le_univ T
  · intro h5
    obtain ⟨e⟩ := Fintype.truncEquivFin V
    refine ⟨e.symm ⟨0, by omega⟩, e.symm ⟨1, by omega⟩, e.symm ⟨2, by omega⟩,
      e.symm ⟨3, by omega⟩, e.symm ⟨4, by omega⟩, ?_⟩
    simp [List.pairwise_cons, Fin.ext_iff]

private lemma finite_of_not_exists_five_distinct {V : Type*}
    (h : ¬ ∃ v₁ v₂ v₃ v₄ v₅ : V, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·)) : Finite V := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let f := Infinite.natEmbedding V
  exact h ⟨f 0, f 1, f 2, f 3, f 4, by simp [List.pairwise_cons]⟩

private lemma card_vert_le_card_edgeSet_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) [Fintype G.edgeSet] :
    Fintype.card V ≤ Fintype.card G.edgeSet + 1 := by
  simpa only [Nat.card_eq_fintype_card] using hG.card_vert_le_card_edgeSet_add_one

private lemma isTree_of_connected_card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) [Fintype G.edgeSet]
    (hc : G.edgeFinset.card + 1 = Fintype.card V) : G.IsTree := by
  rw [isTree_iff_connected_and_card, edgeFinset_card] at *
  simpa only [Nat.card_eq_fintype_card] using ⟨hG, hc⟩

private lemma card_choose_two_le_six {n : ℕ} (hn : n ≤ 4) : n.choose 2 ≤ 6 := by
  rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega with
    rfl | rfl | rfl | rfl | rfl <;> decide

private lemma card_lineGraph_edges_of_iso {_V _W : Type*}
    {G : SimpleGraph _V} {H : SimpleGraph _W}
    [Fintype G.lineGraph.edgeSet] [Fintype H.lineGraph.edgeSet] (ψ : G ≃g H) :
    G.lineGraph.edgeFinset.card = H.lineGraph.edgeFinset.card := by
  rw [edgeFinset_card, edgeFinset_card]
  exact Fintype.card_congr ψ.lineGraph.lineGraph.toEquiv

private lemma card_edges_of_lineGraph_iso {_V₁ _V₂ : Type*}
    {G₁ : SimpleGraph _V₁} {G₂ : SimpleGraph _V₂}
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] (φ : G₁.lineGraph ≃g G₂.lineGraph) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  rw [edgeFinset_card, edgeFinset_card]
  exact Fintype.card_congr φ.toEquiv

private def adj4 (a b c d e f : Bool) (i j : Fin 4) : Bool :=
  match i.1, j.1 with
  | 0, 1 | 1, 0 => a
  | 0, 2 | 2, 0 => b
  | 0, 3 | 3, 0 => c
  | 1, 2 | 2, 1 => d
  | 1, 3 | 3, 1 => e
  | 2, 3 | 3, 2 => f
  | _, _ => false

private def G4 (a b c d e f : Bool) : SimpleGraph (Fin 4) where
  Adj i j := adj4 a b c d e f i j = true
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> exact h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> exact Bool.false_ne_true h⟩

private local instance instDecidableRelG4LGI (a b c d e f : Bool) :
    DecidableRel (G4 a b c d e f).Adj :=
  fun _ _ ↦ Bool.decEq _ _

private local instance instFintypeG4EdgeSetLGI (a b c d e f : Bool) :
    Fintype (G4 a b c d e f).edgeSet :=
  Subtype.fintype _

private def deg4 (a b c d e f : Bool) (i : Fin 4) : ℕ :=
  (if adj4 a b c d e f i 0 then 1 else 0) + (if adj4 a b c d e f i 1 then 1 else 0) +
    (if adj4 a b c d e f i 2 then 1 else 0) + (if adj4 a b c d e f i 3 then 1 else 0)

private def edgeCount4 (a b c d e f : Bool) : ℕ := [a, b, c, d, e, f].count true

private def sumSq4 (a b c d e f : Bool) : ℕ :=
  deg4 a b c d e f 0 ^ 2 + deg4 a b c d e f 1 ^ 2 +
    deg4 a b c d e f 2 ^ 2 + deg4 a b c d e f 3 ^ 2

private def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  let xs : List (Fin 4) := [0, 1, 2, 3]
  xs.flatMap fun x₀ ↦ xs.flatMap fun x₁ ↦ xs.flatMap fun x₂ ↦ xs.filterMap fun x₃ ↦
    if x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃
    then some (x₀, x₁, x₂, x₃) else none

private def toFin4Fn (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 → Fin 4
  | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2

private def isoBool4 (a b c d e f : Bool) (adjK : Fin 4 → Fin 4 → Bool) : Bool :=
  let xs : List (Fin 4) := [0, 1, 2, 3]
  perms4.any fun p ↦ xs.all fun i ↦ xs.all fun j ↦
    adj4 a b c d e f (toFin4Fn p i) (toFin4Fn p j) == adjK i j

private lemma sum_deg4_eq : ∀ a b c d e f : Bool,
    deg4 a b c d e f 0 + deg4 a b c d e f 1 + deg4 a b c d e f 2 + deg4 a b c d e f 3 =
      2 * edgeCount4 a b c d e f := by decide

private lemma perms4_distinct : ∀ p ∈ perms4,
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
      p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2 := by
  intro p hp
  simp only [perms4, List.mem_flatMap, List.mem_filterMap] at hp
  rcases hp with ⟨_, _, _, _, _, _, _, _, h⟩
  split_ifs at h with hne
  cases Option.some.inj h; exact hne

private lemma G4_m4_decide : ∀ a b c d e f : Bool, edgeCount4 a b c d e f = 4 →
    (sumSq4 a b c d e f = 16 ∧
      (∀ i j : Fin 4, adj4 a b c d e f i j = true →
        deg4 a b c d e f i + deg4 a b c d e f j = 4) ∧
      isoBool4 a b c d e f (adj4 true false true true false true) = true) ∨
    (sumSq4 a b c d e f = 18 ∧
      isoBool4 a b c d e f (adj4 true true true true false false) = true) := by decide

private lemma G4_m5_decide : ∀ a b c d e f : Bool, edgeCount4 a b c d e f = 5 →
    sumSq4 a b c d e f = 26 ∧
    (∀ i j : Fin 4, adj4 a b c d e f i j = true →
      5 ≤ deg4 a b c d e f i + deg4 a b c d e f j) ∧
    isoBool4 a b c d e f (adj4 false true true true true true) = true := by decide

private lemma cycleGraph4_adj_iff (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔ adj4 true false true true false true i j = true := by
  fin_cases i <;> fin_cases j <;> decide

private lemma G4_iso_of_isoBool4 {a b c d e f : Bool} {K : SimpleGraph (Fin 4)}
    {adjK : Fin 4 → Fin 4 → Bool} (hK : ∀ i j : Fin 4, K.Adj i j ↔ adjK i j = true)
    (hiso : isoBool4 a b c d e f adjK = true) :
    Nonempty (G4 a b c d e f ≃g K) := by
  obtain ⟨p, hp, hmatch⟩ := List.any_eq_true.mp hiso
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := perms4_distinct p hp
  have hinj : Function.Injective (toFin4Fn p) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [toFin4Fn, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
        h12.symm, h13.symm, h23.symm] at hij ⊢
  have hadj_eq : ∀ i j : Fin 4, adj4 a b c d e f (toFin4Fn p i) (toFin4Fn p j) = adjK i j := by
    intro i j
    have hi : i ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases i <;> simp
    have hj : j ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases j <;> simp
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hmatch i hi) j hj)
  exact ⟨RelIso.symm
    { toEquiv := Equiv.ofBijective (toFin4Fn p)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
      map_rel_iff' := by simp [G4, hK, hadj_eq] }⟩

private lemma finset_univ_fin4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide

private lemma sum_fin4 (fn : Fin 4 → ℕ) :
    ∑ i : Fin 4, fn i = fn 0 + fn 1 + fn 2 + fn 3 := by
  rw [finset_univ_fin4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma G4_degree (a b c d e f : Bool) (i : Fin 4) :
    (G4 a b c d e f).degree i = deg4 a b c d e f i := by
  have hnb : (G4 a b c d e f).neighborFinset i =
      Finset.univ.filter fun j : Fin 4 ↦ adj4 a b c d e f i j = true := by
    ext j; simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_filter, sum_fin4]
  simp [deg4]

private lemma G4_edgeFinset_card (a b c d e f : Bool) :
    (G4 a b c d e f).edgeFinset.card = edgeCount4 a b c d e f := by
  have hsum := (G4 a b c d e f).sum_degrees_eq_twice_card_edges
  rw [sum_fin4] at hsum; simp only [G4_degree] at hsum
  have h4 := sum_deg4_eq a b c d e f; omega

private lemma G4_sum_sq (a b c d e f : Bool) :
    ∑ i : Fin 4, (G4 a b c d e f).degree i ^ 2 = sumSq4 a b c d e f := by
  rw [sum_fin4]; simp only [G4_degree, sumSq4]

private lemma exists_G4_iso_invariants {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] (hV : Fintype.card V = 4) :
    ∃ (a b c d e f : Bool) (ψ : G ≃g G4 a b c d e f),
      (∀ v : V, G.degree v = deg4 a b c d e f (ψ v)) ∧
      ∑ v : V, G.degree v ^ 2 = sumSq4 a b c d e f ∧
      edgeCount4 a b c d e f = G.edgeFinset.card := by
  classical
  let H : SimpleGraph (Fin 4) := G.overFin hV
  let a := decide (H.Adj 0 1); let b := decide (H.Adj 0 2); let c := decide (H.Adj 0 3)
  let d := decide (H.Adj 1 2); let e := decide (H.Adj 1 3); let f := decide (H.Adj 2 3)
  have hH : H = G4 a b c d e f := by
    ext i j
    change H.Adj i j ↔ adj4 a b c d e f i j = true
    fin_cases i <;> fin_cases j <;> simp only [adj4, a, b, c, d, e, f, decide_eq_true_eq]
    all_goals first
      | exact Iff.rfl
      | exact H.adj_comm _ _
      | exact ⟨fun h ↦ (H.irrefl h).elim, fun h ↦ by cases h⟩
  let ψ : G ≃g G4 a b c d e f := hH ▸ G.overFinIso hV
  have hdeg : ∀ v : V, G.degree v = deg4 a b c d e f (ψ v) := fun v ↦ by
    rw [← G4_degree]; convert (ψ.degree_eq v).symm
  have hsq : ∑ v : V, G.degree v ^ 2 = sumSq4 a b c d e f := by
    rw [← G4_sum_sq a b c d e f, ← Equiv.sum_comp ψ.toEquiv.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : G.degree (ψ.symm i) = (G4 a b c d e f).degree i := by
      rw [hdeg (ψ.symm i), ψ.apply_symm_apply]; exact (G4_degree a b c d e f i).symm
    convert congrArg (· ^ 2) hi; rfl
  have hm : edgeCount4 a b c d e f = G.edgeFinset.card := by
    rw [← G4_edgeFinset_card, edgeFinset_card, edgeFinset_card]
    exact Fintype.card_congr ψ.lineGraph.toEquiv.symm
  exact ⟨a, b, c, d, e, f, ψ, hdeg, hsq, hm⟩

private lemma classify_card_four_edge_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    [DecidableRel G.lineGraph.Adj]
    (hV : Fintype.card V = 4) (hm : G.edgeFinset.card = 4) :
    (∑ v : V, G.degree v ^ 2 = 16 ∧ G.lineGraph.IsRegularOfDegree 2 ∧
      Nonempty (G ≃g cycleGraph 4)) ∨
    (∑ v : V, G.degree v ^ 2 = 18 ∧
      Nonempty (G ≃g G4 true true true true false false)) := by
  obtain ⟨a, b, c, d, e, f, ψ, hdeg, hsq, hm4⟩ := exists_G4_iso_invariants (G := G) hV
  rcases G4_m4_decide a b c d e f (hm4.trans hm) with ⟨hs, hadj, hiso⟩ | ⟨hs, hiso⟩
  · left; refine ⟨hsq.trans hs, ?_, ?_⟩
    · rintro ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := he₀
      have hdegL := degree_lineGraph_eq G huv
      rw [hdeg u, hdeg v, hadj (ψ u) (ψ v) (ψ.map_adj_iff.mpr huv)] at hdegL; exact hdegL
    · obtain ⟨χ⟩ := G4_iso_of_isoBool4 cycleGraph4_adj_iff hiso; exact ⟨ψ.trans χ⟩
  · right; refine ⟨hsq.trans hs, ?_⟩
    obtain ⟨χ⟩ := G4_iso_of_isoBool4 (K := G4 true true true true false false)
      (fun _ _ ↦ Iff.rfl) hiso
    exact ⟨ψ.trans χ⟩

private lemma classify_card_four_edge_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    [DecidableRel G.lineGraph.Adj]
    (hV : Fintype.card V = 4) (hm : G.edgeFinset.card = 5) :
    ∑ v : V, G.degree v ^ 2 = 26 ∧ (∀ e : G.edgeSet, 3 ≤ G.lineGraph.degree e) ∧
      Nonempty (G ≃g G4 false true true true true true) := by
  obtain ⟨a, b, c, d, e, f, ψ, hdeg, hsq, hm5⟩ := exists_G4_iso_invariants (G := G) hV
  obtain ⟨hs, hadj, hiso⟩ := G4_m5_decide a b c d e f (hm5.trans hm)
  refine ⟨hsq.trans hs, ?_, ?_⟩
  · rintro ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := he₀
    have hdegL := degree_lineGraph_eq G huv
    have h5 := hadj (ψ u) (ψ v) (ψ.map_adj_iff.mpr huv)
    rw [← hdeg u, ← hdeg v] at h5; omega
  · obtain ⟨χ⟩ := G4_iso_of_isoBool4 (K := G4 false true true true true true)
      (fun _ _ ↦ Iff.rfl) hiso
    exact ⟨ψ.trans χ⟩

private lemma classify_card_four_edge_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    [DecidableRel G.lineGraph.Adj]
    (hV : Fintype.card V = 4) (hm : G.edgeFinset.card = 6) :
    ∑ v : V, G.degree v ^ 2 = 36 ∧ G.lineGraph.IsRegularOfDegree 4 ∧
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) := by
  classical
  have htop : G = ⊤ := by
    rw [← edgeFinset_inj]
    refine Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top) ?_
    rw [card_edgeFinset_top_eq_card_choose_two, hV, hm]; decide
  have hreg : G.IsRegularOfDegree 3 := fun v ↦ by
    have h3 : (⊤ : SimpleGraph V).degree v = 3 := by rw [IsRegularOfDegree.top v, hV]
    convert h3
  have hsum_sq : ∑ v : V, G.degree v ^ 2 = 36 := by
    rw [Finset.sum_congr rfl fun v _ ↦ by rw [hreg v], Finset.sum_const, smul_eq_mul,
      Finset.card_univ, hV]; norm_num
  have hLreg : G.lineGraph.IsRegularOfDegree 4 := by
    convert isRegularOfDegree_lineGraph_of_isRegularOfDegree G hreg
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  exact ⟨hsum_sq, hLreg, ⟨htop ▸ Iso.completeGraph (e.trans (finCongr hV))⟩⟩

private lemma exists_adj_two_le_degree_of_ssubset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v : V)
    (hS : insert v (G.neighborFinset v) ≠ Finset.univ) :
    ∃ w ∈ G.neighborFinset v, 2 ≤ G.degree w := by
  obtain ⟨z, hz⟩ : ∃ z : V, z ∉ insert v (G.neighborFinset v) := by
    by_contra hnone; push Not at hnone; exact hS (Finset.eq_univ_iff_forall.mpr hnone)
  obtain ⟨p⟩ := hG v z
  obtain ⟨w, hwS, y, hyS, hwy⟩ := p.exists_boundary_adj
    (Finset.mem_coe.mpr (Finset.mem_insert_self v _)) (Finset.mem_coe.not.mpr hz)
  have hw_ne_v : w ≠ v := by
    rintro rfl
    exact (Finset.mem_coe.not.mp hyS) (Finset.mem_insert_of_mem ((mem_neighborFinset ..).mpr hwy))
  have hw_nb : w ∈ G.neighborFinset v :=
    (Finset.mem_insert.mp (Finset.mem_coe.mp hwS)).resolve_left hw_ne_v
  have hvy : v ≠ y := fun h ↦ (Finset.mem_coe.not.mp hyS) (h ▸ Finset.mem_insert_self v _)
  refine ⟨w, hw_nb, ?_⟩
  rw [← card_neighborFinset_eq_degree]
  exact Finset.one_lt_card.mpr
    ⟨v, (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp hw_nb).symm,
      y, (mem_neighborFinset ..).mpr hwy, hvy⟩

private lemma deg_sub_one_sums {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpos : ∀ v : V, 1 ≤ G.degree v) :
    ∑ v : V, (G.degree v - 1) + Fintype.card V = ∑ v : V, G.degree v ∧
    ∑ v : V, (G.degree v - 1) ^ 2 + 2 * ∑ v : V, (G.degree v - 1) + Fintype.card V =
      ∑ v : V, G.degree v ^ 2 := by
  let d : V → ℕ := fun v ↦ G.degree v - 1
  have hdeg : ∀ v : V, G.degree v = d v + 1 := fun v ↦ by have := hpos v; dsimp [d]; omega
  constructor
  · have h : ∑ v : V, G.degree v = ∑ v : V, (d v + 1) := Finset.sum_congr rfl fun v _ ↦ hdeg v
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ] at h
    simpa [d] using h.symm
  · have h : ∑ v : V, G.degree v ^ 2 = ∑ v : V, (d v + 1) ^ 2 :=
      Finset.sum_congr rfl fun v _ ↦ by rw [hdeg v]
    have hterm : ∀ v : V, (d v + 1) ^ 2 = d v ^ 2 + 2 * d v + 1 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
      Finset.card_univ] at h
    have : ∑ v : V, d v ^ 2 + 2 * ∑ v : V, d v + Fintype.card V = ∑ v : V, G.degree v ^ 2 := by
      omega
    exact this

private lemma not_five_le_of_edgeFinset_card_four {V₁ : Type*} [Fintype V₁]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] [Fintype G₁.edgeSet]
    [DecidableRel G₁.lineGraph.Adj]
    (hG₁ : G₁.Connected) (hm1 : G₁.edgeFinset.card = 4) (h5₁ : 5 ≤ Fintype.card V₁)
    (hcond : G₁.lineGraph.IsRegularOfDegree 2 ∨ ∑ v : V₁, G₁.degree v ^ 2 = 18) : False := by
  classical
  have hle5 : Fintype.card V₁ ≤ 5 := by
    have := card_vert_le_card_edgeSet_add_one hG₁; rw [← edgeFinset_card] at this; omega
  have hcard5 : Fintype.card V₁ = 5 := by omega
  have hnt : Nontrivial V₁ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : ∀ v : V₁, 1 ≤ G₁.degree v := fun v ↦ hG₁.preconnected.degree_pos_of_nontrivial v
  have hsum : ∑ v : V₁, G₁.degree v = 8 := by
    have h := G₁.sum_degrees_eq_twice_card_edges
    have : ∑ v : V₁, G₁.degree v = 2 * G₁.edgeFinset.card := by convert h
    omega
  rcases hcond with hLreg | hsq18
  · have hadj_sum : ∀ x y : V₁, G₁.Adj x y → G₁.degree x + G₁.degree y = 4 := fun x y hxy ↦ by
      have h := degree_lineGraph_eq G₁ hxy; rw [hLreg ⟨s(x, y), hxy⟩] at h
      have := hxy.degree_pos_left; have := hxy.degree_pos_right; omega
    obtain ⟨u, hu1⟩ : ∃ u : V₁, G₁.degree u = 1 := by
      by_contra hall2; push Not at hall2
      have h10 : 10 ≤ ∑ u : V₁, G₁.degree u := by
        calc 10 = ∑ _u : V₁, 2 := by simp [Finset.card_univ, hcard5]
          _ ≤ ∑ u : V₁, G₁.degree u := Finset.sum_le_sum fun u _ ↦ by
              have hne1 : G₁.degree u ≠ 1 := by convert hall2 u
              have hpos_u : 1 ≤ G₁.degree u := by convert hpos u
              omega
      omega
    obtain ⟨v, huv⟩ := (G₁.degree_pos_iff_exists_adj u).mp (by omega)
    have hv3 : G₁.degree v = 3 := by have := hadj_sum u v huv; omega
    have hne_univ : insert v (G₁.neighborFinset v) ≠ Finset.univ := fun hEq ↦ by
      have hc := congrArg Finset.card hEq
      rw [Finset.card_insert_of_notMem (G₁.notMem_neighborFinset_self v),
        card_neighborFinset_eq_degree, hv3, Finset.card_univ, hcard5] at hc; omega
    obtain ⟨w, hw_nb, h2le⟩ := exists_adj_two_le_degree_of_ssubset hG₁ v hne_univ
    have := hadj_sum v w ((mem_neighborFinset ..).mp hw_nb); omega
  · obtain ⟨hs1, hs2⟩ := deg_sub_one_sums hpos
    let d : V₁ → ℕ := fun v ↦ G₁.degree v - 1
    have hsum_d : ∑ v : V₁, d v = 3 := by dsimp [d]; omega
    have hsq_d : ∑ v : V₁, d v ^ 2 = 7 := by dsimp [d]; omega
    by_cases h3 : ∃ v : V₁, 3 ≤ d v
    · obtain ⟨v, hv3⟩ := h3
      have h9 : 9 ≤ d v ^ 2 := by rw [sq]; exact Nat.mul_le_mul hv3 hv3
      have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ v) (f := fun w ↦ d w ^ 2)
      dsimp [d] at h9 hle; omega
    · push Not at h3
      have hbd : ∑ v : V₁, d v ^ 2 ≤ ∑ v : V₁, 2 * d v := Finset.sum_le_sum fun v _ ↦ by
        have := h3 v; rw [sq]; exact Nat.mul_le_mul_right (d v) (by omega)
      rw [← Finset.mul_sum, hsum_d, hsq_d] at hbd; omega

private lemma not_five_le_of_edgeFinset_card_five {V₁ : Type*} [Fintype V₁]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] [Fintype G₁.edgeSet]
    [DecidableRel G₁.lineGraph.Adj]
    (hG₁ : G₁.Connected) (hm1 : G₁.edgeFinset.card = 5) (h5₁ : 5 ≤ Fintype.card V₁)
    (hsq1 : ∑ v : V₁, G₁.degree v ^ 2 = 26)
    (hLmin : ∀ e : G₁.edgeSet, 3 ≤ G₁.lineGraph.degree e) : False := by
  have hle6 : Fintype.card V₁ ≤ 6 := by
    have := card_vert_le_card_edgeSet_add_one hG₁; rw [← edgeFinset_card] at this; omega
  have hnt : Nontrivial V₁ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : ∀ v : V₁, 1 ≤ G₁.degree v := fun v ↦ hG₁.preconnected.degree_pos_of_nontrivial v
  have hsum : ∑ v : V₁, G₁.degree v = 10 := by
    have h := G₁.sum_degrees_eq_twice_card_edges
    have : ∑ v : V₁, G₁.degree v = 2 * G₁.edgeFinset.card := by convert h
    omega
  obtain ⟨hs1, hs2⟩ := deg_sub_one_sums hpos
  let d : V₁ → ℕ := fun v ↦ G₁.degree v - 1
  have hdeg_eq : ∀ v : V₁, G₁.degree v = d v + 1 := fun v ↦ by have := hpos v; dsimp [d]; omega
  have hd_le3 : ∀ v : V₁, d v ≤ 3 := fun v ↦ by
    by_contra hv4; push Not at hv4
    have h16 : 16 ≤ d v ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega : 4 ≤ d v) (by omega : 4 ≤ d v)
    have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ v) (f := fun w ↦ d w ^ 2)
    dsimp [d] at h16 hle; omega
  classical
  rcases Nat.eq_or_lt_of_le hle6 with h6 | hlt6
  · have hsum_d4 : ∑ v : V₁, d v = 4 := by dsimp [d]; omega
    have hsq_d12 : ∑ v : V₁, d v ^ 2 = 12 := by dsimp [d]; omega
    by_cases h3 : ∃ r : V₁, d r = 3
    · obtain ⟨r, hr3⟩ := h3
      let E := Finset.univ.erase r
      have hsumE : ∑ w ∈ E, d w = 1 := by
        have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ r)
        change d r + ∑ w ∈ E, d w = ∑ v, d v at this; omega
      have hsqE : ∑ w ∈ E, d w ^ 2 = 3 := by
        have := Finset.add_sum_erase Finset.univ (fun w ↦ d w ^ 2) (Finset.mem_univ r)
        rw [hr3] at this; norm_num at this
        change 9 + ∑ w ∈ E, d w ^ 2 = ∑ v, d v ^ 2 at this; omega
      have hleE : ∑ w ∈ E, d w ^ 2 ≤ ∑ w ∈ E, d w := Finset.sum_le_sum fun w hw ↦ by
        have hle1 : d w ≤ 1 := by
          have := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw (f := d); omega
        simpa [sq] using Nat.mul_le_mul_right (d w) hle1
      omega
    · push Not at h3
      have hbd : ∑ v : V₁, d v ^ 2 ≤ ∑ v : V₁, 2 * d v := Finset.sum_le_sum fun v _ ↦ by
        have := hd_le3 v; have := h3 v; rw [sq]; exact Nat.mul_le_mul_right (d v) (by omega)
      rw [← Finset.mul_sum, hsum_d4, hsq_d12] at hbd; omega
  · have hcard5 : Fintype.card V₁ = 5 := by omega
    have hsum_d5 : ∑ v : V₁, d v = 5 := by dsimp [d]; omega
    have hsq_d11 : ∑ v : V₁, d v ^ 2 = 11 := by dsimp [d]; omega
    obtain ⟨r, hr3⟩ : ∃ r : V₁, d r = 3 := by
      by_contra hnone; push Not at hnone
      have hbd : ∑ v : V₁, d v ^ 2 ≤ ∑ v : V₁, 2 * d v := Finset.sum_le_sum fun v _ ↦ by
        have := hd_le3 v; have := hnone v; rw [sq]; exact Nat.mul_le_mul_right (d v) (by omega)
      rw [← Finset.mul_sum, hsum_d5, hsq_d11] at hbd; omega
    have huniv_r : G₁.IsUniversal r :=
      (G₁.degree_eq_card_sub_one r).mp (by have := hdeg_eq r; omega)
    let E := Finset.univ.erase r
    have hsumE : ∑ w ∈ E, d w = 2 := by
      have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ r)
      change d r + ∑ w ∈ E, d w = ∑ v, d v at this; omega
    have hsqE : ∑ w ∈ E, d w ^ 2 = 2 := by
      have := Finset.add_sum_erase Finset.univ (fun w ↦ d w ^ 2) (Finset.mem_univ r)
      rw [hr3] at this; norm_num at this
      change 9 + ∑ w ∈ E, d w ^ 2 = ∑ v, d v ^ 2 at this; omega
    have hle_sq : ∀ u : V₁, d u ≤ d u ^ 2 := fun u ↦ by
      rcases Nat.eq_zero_or_pos (d u) with h0 | hp
      · simp [h0]
      · rw [sq]; exact Nat.le_mul_of_pos_left (d u) hp
    have hle1E : ∀ w ∈ E, d w ≤ 1 := fun w hw ↦ by
      by_contra hw2; push Not at hw2
      have h2le : 2 * d w ≤ d w ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right (d w) (by omega)
      have h_er := Finset.sum_le_sum (s := E.erase w) fun u _ ↦ hle_sq u
      have h1 := Finset.add_sum_erase E d hw
      have h2 := Finset.add_sum_erase E (fun u ↦ d u ^ 2) hw
      omega
    obtain ⟨a, haE, ha_pos⟩ : ∃ a ∈ E, 1 ≤ d a := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ w ∈ E, d w = 0 := Finset.sum_eq_zero fun w hw ↦ by have := hnone w hw; omega
      omega
    have ha_deg : G₁.degree a = 2 := by have := hle1E a haE; have := hdeg_eq a; omega
    have har : a ≠ r := (Finset.mem_erase.mp haE).1
    have hrmem : r ∈ G₁.neighborFinset a := (mem_neighborFinset ..).mpr (huniv_r har.symm).symm
    have hcard_er : 0 < ((G₁.neighborFinset a).erase r).card := by
      rw [Finset.card_erase_of_mem hrmem, card_neighborFinset_eq_degree, ha_deg]; omega
    obtain ⟨w, hw_er⟩ := Finset.card_pos.mp hcard_er
    have hwr : w ≠ r := (Finset.mem_erase.mp hw_er).1
    have haw : G₁.Adj a w := (mem_neighborFinset ..).mp (Finset.mem_erase.mp hw_er).2
    have h2le_w : 2 ≤ G₁.degree w := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.one_lt_card.mpr ⟨r, (mem_neighborFinset ..).mpr (huniv_r hwr.symm).symm,
        a, (mem_neighborFinset ..).mpr haw.symm, har.symm⟩
    have hw_deg : G₁.degree w = 2 := by
      have := hle1E w (Finset.mem_erase.mpr ⟨hwr, Finset.mem_univ w⟩); have := hdeg_eq w; omega
    have hdegL := degree_lineGraph_eq G₁ haw; have h3le := hLmin ⟨s(a, w), haw⟩; omega

private lemma not_five_le_of_edgeFinset_card_six {V₁ : Type*} [Fintype V₁]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] [Fintype G₁.edgeSet]
    [DecidableRel G₁.lineGraph.Adj]
    (hG₁ : G₁.Connected) (hm1 : G₁.edgeFinset.card = 6) (h5₁ : 5 ≤ Fintype.card V₁)
    (hsq1 : ∑ v : V₁, G₁.degree v ^ 2 = 36)
    (hLreg : G₁.lineGraph.IsRegularOfDegree 4) : False := by
  classical
  have hle7 : Fintype.card V₁ ≤ 7 := by
    have := card_vert_le_card_edgeSet_add_one hG₁; rw [← edgeFinset_card] at this; omega
  have hnt : Nontrivial V₁ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : ∀ v : V₁, 1 ≤ G₁.degree v := fun v ↦ hG₁.preconnected.degree_pos_of_nontrivial v
  have hsum : ∑ v : V₁, G₁.degree v = 12 := by
    have h := G₁.sum_degrees_eq_twice_card_edges
    have : ∑ v : V₁, G₁.degree v = 2 * G₁.edgeFinset.card := by convert h
    omega
  have hadj_sum : ∀ x y : V₁, G₁.Adj x y → G₁.degree x + G₁.degree y = 6 := fun x y hxy ↦ by
    have h := degree_lineGraph_eq G₁ hxy; rw [hLreg ⟨s(x, y), hxy⟩] at h
    have := hxy.degree_pos_left; have := hxy.degree_pos_right; omega
  obtain ⟨u, hu2⟩ : ∃ u : V₁, G₁.degree u ≤ 2 := by
    by_contra hge3; push Not at hge3
    have h15 : 15 ≤ ∑ u : V₁, G₁.degree u := by
      calc 15 = 3 * 5 := by norm_num
        _ ≤ 3 * Fintype.card V₁ := Nat.mul_le_mul_left 3 h5₁
        _ = ∑ _u : V₁, 3 := by simp [Finset.card_univ, mul_comm]
        _ ≤ ∑ u : V₁, G₁.degree u := Finset.sum_le_sum fun u _ ↦ by have := hge3 u; omega
    omega
  have hpos_u : 0 < G₁.degree u := by convert hpos u; omega
  obtain ⟨v, huv⟩ := (G₁.degree_pos_iff_exists_adj u).mp hpos_u
  have hv4 : 4 ≤ G₁.degree v := by have := hadj_sum u v huv; have := hpos u; omega
  have hv6 : G₁.degree v ≤ 6 := by
    have hlt := G₁.degree_lt_card_verts v
    have hlt' : G₁.degree v < Fintype.card V₁ := by convert hlt
    omega
  let S : Finset V₁ := insert v (G₁.neighborFinset v)
  have hnb_deg : ∀ w ∈ G₁.neighborFinset v, G₁.degree w = 6 - G₁.degree v := fun w hw ↦ by
    have := hadj_sum v w ((mem_neighborFinset ..).mp hw); omega
  have hSsum : ∑ x ∈ S, G₁.degree x = G₁.degree v + G₁.degree v * (6 - G₁.degree v) := by
    rw [Finset.sum_insert (G₁.notMem_neighborFinset_self v),
      Finset.sum_congr rfl fun w hw ↦ hnb_deg w hw, Finset.sum_const, smul_eq_mul,
      card_neighborFinset_eq_degree]
  rcases show G₁.degree v = 4 ∨ G₁.degree v = 5 ∨ G₁.degree v = 6 by omega with hv | hv | hv
  · by_cases hSuniv : S = Finset.univ
    · have hsum_sq : ∑ x ∈ S, G₁.degree x ^ 2 = 32 := by
        rw [Finset.sum_insert (G₁.notMem_neighborFinset_self v), hv,
          Finset.sum_congr rfl fun w hw ↦ by rw [hnb_deg w hw, hv],
          Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hv]; norm_num
      rw [hSuniv] at hsum_sq; omega
    · obtain ⟨z, hz⟩ : ∃ z : V₁, z ∉ S := by
        by_contra hnone; push Not at hnone; exact hSuniv (Finset.eq_univ_iff_forall.mpr hnone)
      have hle_tot : G₁.degree z + ∑ x ∈ S, G₁.degree x ≤ ∑ x : V₁, G₁.degree x := by
        rw [← Finset.sum_insert (f := fun x ↦ G₁.degree x) hz]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have := hpos z; rw [hSsum, hv, hsum] at hle_tot; omega
  · by_cases hSuniv : S = Finset.univ
    · rw [hSuniv, hv, hsum] at hSsum; omega
    · obtain ⟨w, hw_nb, h2le⟩ := exists_adj_two_le_degree_of_ssubset hG₁ v hSuniv
      have := hnb_deg w hw_nb; omega
  · have hcard : 0 < (G₁.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree, hv]; omega
    obtain ⟨w, hw_nb⟩ := Finset.card_pos.mp hcard
    have := hnb_deg w hw_nb; have := hpos w; omega

private lemma card_vert_eq_of_le_four_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (h4 : Fintype.card V ≤ 4) :
    (G.edgeFinset.card = 1 → Fintype.card V = 2) ∧
    (G.edgeFinset.card = 2 → Fintype.card V = 3) ∧
    (4 ≤ G.edgeFinset.card → Fintype.card V = 4) := by
  have h1 := card_vert_le_card_edgeSet_add_one hG
  have h2 : G.edgeFinset.card ≤ (Fintype.card V).choose 2 := by
    convert G.card_edgeFinset_le_card_choose_two using 2
  rw [← edgeFinset_card] at h1
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · by_contra hne; have hle1 : Fintype.card V ≤ 1 := by omega
    rcases show Fintype.card V = 0 ∨ Fintype.card V = 1 by omega with h | h
    · simp [h, hm] at h2
    · simp [h, hm] at h2
  · by_contra hne; have hle2 : Fintype.card V ≤ 2 := by omega
    rcases show Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 by omega with
      h | h | h <;> simp [h, hm] at h2
  · by_contra hne; have hle3 : Fintype.card V ≤ 3 := by omega
    rcases show Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 ∨
      Fintype.card V = 3 by omega with h | h | h | h
    · simp [h] at h2; rw [edgeFinset_card] at hm; simp [h2] at hm
    · simp [h] at h2; rw [edgeFinset_card] at hm; simp [h2] at hm
    · simp [h] at h2; have : Nat.choose 2 2 = 1 := by decide
      omega
    · simp [h] at h2; have : Nat.choose 3 2 = 3 := by decide
      omega

private lemma classify_edgeFinset_card_three {V : Type*} [Finite V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [Fintype G.lineGraph.edgeSet]
    (hG : G.Connected) (hm : G.edgeFinset.card = 3) :
    (Nonempty (G ≃g cycleGraph 3) ∧ G.lineGraph.edgeFinset.card = 3) ∨
    (Nonempty (G ≃g starGraph (0 : Fin 4)) ∧ G.lineGraph.edgeFinset.card = 3) ∨
    (Nonempty (G ≃g pathGraph 4) ∧ G.lineGraph.edgeFinset.card = 2) := by
  classical
  have := Fintype.ofFinite V
  have hle : Fintype.card V ≤ 4 := by
    have := card_vert_le_card_edgeSet_add_one hG; rw [← edgeFinset_card] at this; omega
  have hge : 3 ≤ Fintype.card V := by
    have hch := G.card_edgeFinset_le_card_choose_two; rw [hm] at hch
    by_contra hlt; have : Fintype.card V ≤ 2 := by omega
    rcases show Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 by omega with
      h | h | h <;> simp [h] at hch
  rcases Nat.eq_or_lt_of_le hge with hV3 | hlt
  · have hV3' : Fintype.card V = 3 := hV3.symm
    left
    have htop : G = ⊤ := by
      rw [← edgeFinset_inj]
      refine Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top) ?_
      rw [card_edgeFinset_top_eq_card_choose_two, hV3', hm]; decide
    obtain ⟨e⟩ := Fintype.truncEquivFin V
    let ψ0 : (⊤ : SimpleGraph V) ≃g cycleGraph 3 :=
      { toEquiv := e.trans (finCongr hV3'), map_rel_iff' := by simp [cycleGraph_three_eq_top] }
    have hiso : G ≃g cycleGraph 3 := htop ▸ ψ0
    have := Fintype.ofFinite (cycleGraph 3).lineGraph.edgeSet
    have h1 := card_lineGraph_edges_of_iso hiso
    have h2 : (cycleGraph 3).lineGraph.edgeFinset.card = (cycleGraph 3).edgeFinset.card := by
      rw [edgeFinset_card, edgeFinset_card]
      exact Fintype.card_congr (lineGraphCycleGraphIso (n := 3) (by omega)).lineGraph.toEquiv
    have h3 : (cycleGraph 3).edgeFinset.card = 3 := by decide
    exact ⟨⟨hiso⟩, by omega⟩
  · have hV4 : Fintype.card V = 4 := by omega
    have hT : G.IsTree := isTree_of_connected_card_edgeFinset hG (by omega)
    by_cases hdeg2 : ∀ v : V, G.degree v ≤ 2
    · right; right
      obtain ⟨hiso⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2
      have hiso' : G ≃g pathGraph 4 := hV4 ▸ hiso
      have := Fintype.ofFinite (pathGraph 4).lineGraph.edgeSet
      have h1 := card_lineGraph_edges_of_iso hiso'
      have h2 : (pathGraph 4).lineGraph.edgeFinset.card = (pathGraph 3).edgeFinset.card := by
        rw [edgeFinset_card, edgeFinset_card]
        exact Fintype.card_congr (lineGraphPathGraphIso 3).lineGraph.toEquiv
      have h3 : (pathGraph 3).edgeFinset.card = 2 := by decide
      exact ⟨⟨hiso'⟩, by omega⟩
    · right; left; push Not at hdeg2; obtain ⟨r, hr⟩ := hdeg2
      have hdeg_r : G.degree r = 3 := by have := G.degree_lt_card_verts r; omega
      have huniv : G.IsUniversal r := (G.degree_eq_card_sub_one r).mp (by omega)
      have hstar : G = starGraph r :=
        eq_starGraph_of_isUniversal_of_cliqueFree_three huniv
          ((huniv.isAcyclic_iff_cliqueFree_three).mp hT.isAcyclic)
      obtain ⟨e⟩ := Fintype.truncEquivFin V
      let e1 : V ≃ Fin 4 :=
        (e.trans (finCongr hV4)).trans (Equiv.swap ((e.trans (finCongr hV4)) r) 0)
      have he1r : e1 r = 0 := by simp [e1]
      let ψ0 : starGraph r ≃g starGraph (0 : Fin 4) :=
        { toEquiv := e1
          map_rel_iff' := by
            simp [starGraph_adj, ← he1r, e1.injective.eq_iff, e1.injective.ne_iff] }
      have hiso : G ≃g starGraph (0 : Fin 4) := hstar ▸ ψ0
      have := Fintype.ofFinite (starGraph (0 : Fin 4)).lineGraph.edgeSet
      have h1 := card_lineGraph_edges_of_iso hiso
      have h2 : (starGraph (0 : Fin 4)).lineGraph.edgeFinset.card =
          (⊤ : SimpleGraph (Fin 3)).edgeFinset.card := by
        rw [edgeFinset_card, edgeFinset_card]
        exact Fintype.card_congr (lineGraphStarGraphFinIso 3).lineGraph.toEquiv
      have h3 : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
      exact ⟨⟨hiso⟩, by omega⟩

/-- If `G₁` and `G₂` are connected simple graphs with isomorphic line graphs and `G₁` has at
least `5` distinct vertices, then `G₂` also has at least `5` distinct vertices. -/
theorem exists_five_distinct_of_lineGraph_iso {V₁ : Type*} {V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (h5₁ : ∃ v₁ v₂ v₃ v₄ v₅ : V₁, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·)) :
    ∃ v₁ v₂ v₃ v₄ v₅ : V₂, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·) := by
  classical
  by_contra h5₂
  have hfin2 : Finite V₂ := finite_of_not_exists_five_distinct h5₂
  have := Fintype.ofFinite V₂
  have hfinE2 : Finite G₂.edgeSet := Subtype.finite
  have hfinE1 : Finite G₁.edgeSet := Finite.of_equiv _ φ.symm.toEquiv
  have hfin1 : Finite V₁ := hG₁.finite_of_finite_edgeSet
  have := Fintype.ofFinite V₁
  have hcard5₁ : 5 ≤ Fintype.card V₁ := exists_five_distinct_iff_of_fintype.mp h5₁
  have hcard4₂ : Fintype.card V₂ ≤ 4 := by
    by_contra hgt; exact h5₂ (exists_five_distinct_iff_of_fintype.mpr (by omega))
  have hm_eq : G₁.edgeFinset.card = G₂.edgeFinset.card := card_edges_of_lineGraph_iso φ
  have h4le : 4 ≤ G₁.edgeFinset.card := by
    have := card_vert_le_card_edgeSet_add_one hG₁; rw [← edgeFinset_card] at this; omega
  have hle6 : G₂.edgeFinset.card ≤ 6 :=
    G₂.card_edgeFinset_le_card_choose_two.trans (card_choose_two_le_six hcard4₂)
  have hV2_4 : Fintype.card V₂ = 4 := (card_vert_eq_of_le_four_edge hG₂ hcard4₂).2.2 (by omega)
  have hLcard : G₁.lineGraph.edgeFinset.card = G₂.lineGraph.edgeFinset.card := by
    rw [edgeFinset_card, edgeFinset_card]; exact Fintype.card_congr φ.lineGraph.toEquiv
  have hL1 := two_mul_card_edgeFinset_lineGraph G₁
  have hL2 := two_mul_card_edgeFinset_lineGraph G₂
  rcases show G₂.edgeFinset.card = 4 ∨ G₂.edgeFinset.card = 5 ∨
      G₂.edgeFinset.card = 6 by omega with hm | hm | hm
  · rcases classify_card_four_edge_four hV2_4 hm with ⟨-, hLreg2, -⟩ | ⟨hsq2, -⟩
    · have hLreg1 : G₁.lineGraph.IsRegularOfDegree 2 := fun e ↦ by
        have h1 := φ.symm.degree_eq (φ e); rw [φ.symm_apply_apply] at h1
        have h2 := hLreg2 (φ e); exact h1.trans (by convert h2)
      exact not_five_le_of_edgeFinset_card_four hG₁ (hm_eq.trans hm) hcard5₁ (Or.inl hLreg1)
    · exact not_five_le_of_edgeFinset_card_four hG₁ (hm_eq.trans hm) hcard5₁ (Or.inr (by omega))
  · obtain ⟨hsq2, hmin2, -⟩ := classify_card_four_edge_five hV2_4 hm
    have hmin1 : ∀ e : G₁.edgeSet, 3 ≤ G₁.lineGraph.degree e := fun e ↦ by
      have h1 := φ.degree_eq e; have h2 := hmin2 (φ e)
      have h3 : G₂.lineGraph.degree (φ e) = G₁.lineGraph.degree e := by convert h1
      omega
    exact not_five_le_of_edgeFinset_card_five hG₁ (hm_eq.trans hm) hcard5₁ (by omega) hmin1
  · obtain ⟨hsq2, hLreg2, -⟩ := classify_card_four_edge_six hV2_4 hm
    have hLreg1 : G₁.lineGraph.IsRegularOfDegree 4 := fun e ↦ by
      have h1 := φ.symm.degree_eq (φ e); rw [φ.symm_apply_apply] at h1
      have h2 := hLreg2 (φ e); exact h1.trans (by convert h2)
    exact not_five_le_of_edgeFinset_card_six hG₁ (hm_eq.trans hm) hcard5₁ (by omega) hLreg1

/-- **Strong Whitney Reconstruction (`≥ 5` vertices)**: if `G₁` and `G₂` are connected simple
graphs (finite or infinite, in arbitrary universes) and `G₁` has at least `5` distinct vertices,
then any line-graph isomorphism `φ : G₁.lineGraph ≃g G₂.lineGraph` is induced by a graph
isomorphism `ψ : G₁ ≃g G₂` with `ψ.lineGraph = φ`. -/
theorem exists_iso_with_lineGraph_eq_of_five_le {V₁ : Type*} {V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (h5₁ : ∃ v₁ v₂ v₃ v₄ v₅ : V₁, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·)) :
    ∃ ψ : G₁ ≃g G₂, ψ.lineGraph = φ :=
  exists_iso_with_lineGraph_eq_of_both_five_le hG₁ hG₂ h5₁
    (exists_five_distinct_of_lineGraph_iso hG₁ hG₂ φ h5₁) φ

private lemma iso_of_lineGraph_iso_le_four {V₁ : Type*} {V₂ : Type*}
    [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (h4₁ : Fintype.card V₁ ≤ 4) (h4₂ : Fintype.card V₂ ≤ 4)
    (hnot₁ : ¬ (Nonempty (G₁ ≃g cycleGraph 3) ∧ Nonempty (G₂ ≃g starGraph (0 : Fin 4))))
    (hnot₂ : ¬ (Nonempty (G₁ ≃g starGraph (0 : Fin 4)) ∧ Nonempty (G₂ ≃g cycleGraph 3))) :
    Nonempty (G₁ ≃g G₂) := by
  classical
  have := Fintype.ofFinite G₁.edgeSet; have := Fintype.ofFinite G₂.edgeSet
  have := Fintype.ofFinite G₁.lineGraph.edgeSet; have := Fintype.ofFinite G₂.lineGraph.edgeSet
  have hm_eq : G₁.edgeFinset.card = G₂.edgeFinset.card := card_edges_of_lineGraph_iso φ
  have hle6 : G₁.edgeFinset.card ≤ 6 :=
    G₁.card_edgeFinset_le_card_choose_two.trans (card_choose_two_le_six h4₁)
  have hLcard : G₁.lineGraph.edgeFinset.card = G₂.lineGraph.edgeFinset.card := by
    rw [edgeFinset_card, edgeFinset_card]; exact Fintype.card_congr φ.lineGraph.toEquiv
  have hc1 := card_vert_eq_of_le_four_edge hG₁ h4₁
  have hc2 := card_vert_eq_of_le_four_edge hG₂ h4₂
  rcases show G₁.edgeFinset.card = 0 ∨ G₁.edgeFinset.card = 1 ∨ G₁.edgeFinset.card = 2 ∨
      G₁.edgeFinset.card = 3 ∨ G₁.edgeFinset.card = 4 ∨ G₁.edgeFinset.card = 5 ∨
      G₁.edgeFinset.card = 6 by omega with hm | hm | hm | hm | hm | hm | hm
  · have hV1 : Fintype.card V₁ = 1 := by
      have hle1 := card_vert_le_card_edgeSet_add_one hG₁; rw [← edgeFinset_card] at hle1
      have := Fintype.card_pos_iff.mpr hG₁.nonempty; omega
    have hV2 : Fintype.card V₂ = 1 := by
      have hle2 := card_vert_le_card_edgeSet_add_one hG₂; rw [← edgeFinset_card] at hle2
      have := Fintype.card_pos_iff.mpr hG₂.nonempty; omega
    have hb1 : G₁ = ⊥ := by rw [← edgeFinset_inj, edgeFinset_bot]; exact Finset.card_eq_zero.mp hm
    have hb2 : G₂ = ⊥ := by
      rw [← edgeFinset_inj, edgeFinset_bot]; exact Finset.card_eq_zero.mp (hm_eq.symm.trans hm)
    exact ⟨{ toEquiv := Fintype.equivOfCardEq (hV1.trans hV2.symm),
             map_rel_iff' := by simp [hb1, hb2] }⟩
  · have hV1 := hc1.1 hm; have hV2 := hc2.1 (hm_eq.symm.trans hm)
    have ht1 : G₁ = ⊤ := by
      rw [← edgeFinset_inj]
      exact Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top)
        (by rw [card_edgeFinset_top_eq_card_choose_two, hV1, hm]; decide)
    have ht2 : G₂ = ⊤ := by
      rw [← edgeFinset_inj]
      exact Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top)
        (by rw [card_edgeFinset_top_eq_card_choose_two, hV2, ← hm_eq, hm]; decide)
    exact ⟨{ toEquiv := Fintype.equivOfCardEq (hV1.trans hV2.symm),
             map_rel_iff' := by simp [ht1, ht2] }⟩
  · have hV1 := hc1.2.1 hm; have hV2 := hc2.2.1 (hm_eq.symm.trans hm)
    obtain ⟨ψ₁⟩ :=
      (isTree_of_connected_card_edgeFinset hG₁ (by omega)).nonempty_iso_pathGraph_of_degree_le_two
        fun v ↦ by have := G₁.degree_lt_card_verts v; omega
    obtain ⟨ψ₂⟩ :=
      (isTree_of_connected_card_edgeFinset hG₂ (by omega)).nonempty_iso_pathGraph_of_degree_le_two
        fun v ↦ by have := G₂.degree_lt_card_verts v; omega
    exact ⟨(hV1 ▸ ψ₁).trans (hV2 ▸ ψ₂).symm⟩
  · rcases classify_edgeFinset_card_three hG₁ hm with ⟨h1, hL1⟩ | ⟨h1, hL1⟩ | ⟨h1, hL1⟩ <;>
      rcases classify_edgeFinset_card_three hG₂ (hm_eq.symm.trans hm) with
        ⟨h2, hL2⟩ | ⟨h2, hL2⟩ | ⟨h2, hL2⟩
    · exact ⟨h1.some.trans h2.some.symm⟩
    · exact (hnot₁ ⟨h1, h2⟩).elim
    · omega
    · exact (hnot₂ ⟨h1, h2⟩).elim
    · exact ⟨h1.some.trans h2.some.symm⟩
    · omega
    · omega
    · omega
    · exact ⟨h1.some.trans h2.some.symm⟩
  · have hL1 := two_mul_card_edgeFinset_lineGraph G₁
    have hL2 := two_mul_card_edgeFinset_lineGraph G₂
    rcases classify_card_four_edge_four (hc1.2.2 (by omega)) hm with
        ⟨hsq1, -, ⟨ψ₁⟩⟩ | ⟨hsq1, ⟨ψ₁⟩⟩ <;>
      rcases classify_card_four_edge_four (hc2.2.2 (by omega)) (hm_eq.symm.trans hm) with
        ⟨hsq2, -, ⟨ψ₂⟩⟩ | ⟨hsq2, ⟨ψ₂⟩⟩
    · exact ⟨ψ₁.trans ψ₂.symm⟩
    · omega
    · omega
    · exact ⟨ψ₁.trans ψ₂.symm⟩
  · obtain ⟨-, -, ⟨ψ₁⟩⟩ := classify_card_four_edge_five (hc1.2.2 (by omega)) hm
    obtain ⟨-, -, ⟨ψ₂⟩⟩ := classify_card_four_edge_five (hc2.2.2 (by omega)) (hm_eq.symm.trans hm)
    exact ⟨ψ₁.trans ψ₂.symm⟩
  · obtain ⟨-, -, ⟨ψ₁⟩⟩ := classify_card_four_edge_six (hc1.2.2 (by omega)) hm
    obtain ⟨-, -, ⟨ψ₂⟩⟩ := classify_card_four_edge_six (hc2.2.2 (by omega)) (hm_eq.symm.trans hm)
    exact ⟨ψ₁.trans ψ₂.symm⟩

/-- **Whitney's Line-Graph Isomorphism Theorem**: if `G₁` and `G₂` are connected simple graphs
(finite or infinite, across arbitrary universes) whose line graphs are isomorphic, and `{G₁, G₂}`
is not the exceptional pair `{cycleGraph 3, starGraph (0 : Fin 4)}`, then `G₁` and `G₂` are
isomorphic. -/
theorem iso_of_lineGraph_iso {V₁ : Type*} {V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (φ : G₁.lineGraph ≃g G₂.lineGraph)
    (hnot₁ : ¬ (Nonempty (G₁ ≃g cycleGraph 3) ∧ Nonempty (G₂ ≃g starGraph (0 : Fin 4))))
    (hnot₂ : ¬ (Nonempty (G₁ ≃g starGraph (0 : Fin 4)) ∧ Nonempty (G₂ ≃g cycleGraph 3))) :
    Nonempty (G₁ ≃g G₂) := by
  by_cases h5₁ : ∃ v₁ v₂ v₃ v₄ v₅ : V₁, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·)
  · obtain ⟨ψ, -⟩ := exists_iso_with_lineGraph_eq_of_five_le hG₁ hG₂ φ h5₁; exact ⟨ψ⟩
  · classical
    have h5₂ : ¬ ∃ v₁ v₂ v₃ v₄ v₅ : V₂, [v₁, v₂, v₃, v₄, v₅].Pairwise (· ≠ ·) := fun h ↦
      h5₁ (exists_five_distinct_of_lineGraph_iso hG₂ hG₁ φ.symm h)
    have := finite_of_not_exists_five_distinct h5₁
    have := finite_of_not_exists_five_distinct h5₂
    have := Fintype.ofFinite V₁; have := Fintype.ofFinite V₂
    have h4₁ : Fintype.card V₁ ≤ 4 := by
      by_contra hgt; exact h5₁ (exists_five_distinct_iff_of_fintype.mpr (by omega))
    have h4₂ : Fintype.card V₂ ≤ 4 := by
      by_contra hgt; exact h5₂ (exists_five_distinct_iff_of_fintype.mpr (by omega))
    exact iso_of_lineGraph_iso_le_four hG₁ hG₂ φ h4₁ h4₂ hnot₁ hnot₂

end WhitneyGeneral

end SimpleGraph
