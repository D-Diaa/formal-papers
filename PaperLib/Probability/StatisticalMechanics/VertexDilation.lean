/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StatisticalMechanics.DimerModel

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
# Vertex-Dilation (Vertex Splitting / Contraction) Move for Finite Dimer Models

This module formalizes the vertex-dilation (vertex splitting / contraction) local graph move for
finite weighted dimer models under standard Lean axioms:

* **Vertex-dilation graph**: splitting a vertex `v` of a simple graph `G` into a length-2 path
  `v_L -- v -- v_R` (`SimpleGraph.vertexDilationGraph`), partitioning the incident edges of `v`
  between `v_L` and `v_R` according to a predicate `inLeft`.
* **Dilated edge weights**: assigning unit weight `1` to the two internal dilation edges and
  preserving all original edge weights (`ProbabilityTheory.vertexDilationWeight`).
* **Weight-preserving bijection and partition-function invariance**: constructing the explicit
  bijection `ProbabilityTheory.vertexDilationEquiv` between perfect matchings of `G` and of the
  dilated graph, proving exact weight preservation
  (`ProbabilityTheory.dimerWeight_vertexDilationEquiv`) and exact invariance of the dimer partition
  function (`ProbabilityTheory.dimerPartitionFn_vertexDilation`).

## Main declarations

* `SimpleGraph.vertexDilationGraph`, `SimpleGraph.vertexDilationGraph_adj`,
  `SimpleGraph.vertexDilationGraph_adj_inl_inl`, `SimpleGraph.vertexDilationGraph_adj_inl_inr`,
  `SimpleGraph.vertexDilationGraph_adj_inr_inl`, `SimpleGraph.vertexDilationGraph_adj_inr_inr`.
* `ProbabilityTheory.vertexDilationWeight`, `ProbabilityTheory.vertexDilationWeight_def`,
  `ProbabilityTheory.vertexDilationWeight_inl_inl`,
  `ProbabilityTheory.vertexDilationWeight_inl_inr`,
  `ProbabilityTheory.vertexDilationWeight_inr_inl`,
  `ProbabilityTheory.vertexDilationWeight_inr_inr`.
* `ProbabilityTheory.vertexDilationEquiv`, `ProbabilityTheory.dimerWeight_vertexDilationEquiv`,
  `ProbabilityTheory.dimerPartitionFn_vertexDilation`,
  `ProbabilityTheory.dimerPartitionFn_vertexDilation_cycleGraph_four`.
-/

public section

open scoped BigOperators

universe u

namespace SimpleGraph

variable {V : Type u}

/-- The vertex-dilation graph obtained from `G` by splitting vertex `v` into `inr false` (`v_L`)
and `inr true` (`v_R`), both adjacent to `inl v`, with neighbors of `v` partitioned by `inLeft`. -/
def vertexDilationGraph (G : SimpleGraph V) (v : V) (inLeft : V → Prop) :
    SimpleGraph (V ⊕ Bool) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => x ≠ v ∧ y ≠ v ∧ G.Adj x y
    | Sum.inl x, Sum.inr c => x = v ∨ (G.Adj v x ∧ if c then ¬ inLeft x else inLeft x)
    | Sum.inr c, Sum.inl x => x = v ∨ (G.Adj v x ∧ if c then ¬ inLeft x else inLeft x)
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact ⟨h.2.1, h.1, h.2.2.symm⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | inl x => exact G.loopless.irrefl x h.2.2
    | inr _ => exact h⟩

/-- Adjacency characterization of `SimpleGraph.vertexDilationGraph`. -/
theorem vertexDilationGraph_adj (G : SimpleGraph V) (v : V) (inLeft : V → Prop)
    (a b : V ⊕ Bool) :
    (vertexDilationGraph G v inLeft).Adj a b ↔ match a, b with
      | Sum.inl x, Sum.inl y => x ≠ v ∧ y ≠ v ∧ G.Adj x y
      | Sum.inl x, Sum.inr c => x = v ∨ (G.Adj v x ∧ if c then ¬ inLeft x else inLeft x)
      | Sum.inr c, Sum.inl x => x = v ∨ (G.Adj v x ∧ if c then ¬ inLeft x else inLeft x)
      | Sum.inr _, Sum.inr _ => False := by
  rfl

/-- Adjacency between two original vertices in `SimpleGraph.vertexDilationGraph`. -/
@[simp]
theorem vertexDilationGraph_adj_inl_inl (G : SimpleGraph V) (v : V) (inLeft : V → Prop) (x y : V) :
    (vertexDilationGraph G v inLeft).Adj (Sum.inl x) (Sum.inl y) ↔
      x ≠ v ∧ y ≠ v ∧ G.Adj x y := by
  rfl

/-- Adjacency from an original vertex to a split copy in `SimpleGraph.vertexDilationGraph`. -/
@[simp]
theorem vertexDilationGraph_adj_inl_inr (G : SimpleGraph V) (v : V) (inLeft : V → Prop)
    (x : V) (c : Bool) :
    (vertexDilationGraph G v inLeft).Adj (Sum.inl x) (Sum.inr c) ↔
      x = v ∨ (G.Adj v x ∧ if c then ¬ inLeft x else inLeft x) := by
  rfl

/-- Adjacency from a split copy to an original vertex in `SimpleGraph.vertexDilationGraph`. -/
@[simp]
theorem vertexDilationGraph_adj_inr_inl (G : SimpleGraph V) (v : V) (inLeft : V → Prop)
    (c : Bool) (x : V) :
    (vertexDilationGraph G v inLeft).Adj (Sum.inr c) (Sum.inl x) ↔
      x = v ∨ (G.Adj v x ∧ if c then ¬ inLeft x else inLeft x) := by
  rfl

/-- No edge joins two split copies in `SimpleGraph.vertexDilationGraph`. -/
@[simp]
theorem vertexDilationGraph_adj_inr_inr (G : SimpleGraph V) (v : V) (inLeft : V → Prop)
    (c₁ c₂ : Bool) :
    ¬ (vertexDilationGraph G v inLeft).Adj (Sum.inr c₁) (Sum.inr c₂) := by
  intro h; exact h

end SimpleGraph

namespace ProbabilityTheory

section VertexDilation

variable {V : Type u}

/-- Edge weight function on `vertexDilationGraph`: weight `1` on the two internal dilation edges
`s(inl v, inr c)`, `w s(v, x)` on `s(inr c, inl x)` (`x ≠ v`), and `w s(x, y)` on
`s(inl x, inl y)`. -/
def vertexDilationWeight [DecidableEq V] (w : Sym2 V → ℝ) (v : V) : Sym2 (V ⊕ Bool) → ℝ :=
  Sym2.lift ⟨fun a b ↦ match a, b with
    | Sum.inl x, Sum.inl y => w s(x, y)
    | Sum.inl x, Sum.inr _ => if x = v then 1 else w s(v, x)
    | Sum.inr _, Sum.inl x => if x = v then 1 else w s(v, x)
    | Sum.inr _, Sum.inr _ => 0,
    fun a b ↦ by
      dsimp only
      cases a <;> cases b <;> simp [Sym2.eq_swap]⟩

/-- Unfolding formula for `ProbabilityTheory.vertexDilationWeight`. -/
theorem vertexDilationWeight_def [DecidableEq V] (w : Sym2 V → ℝ) (v : V) :
    vertexDilationWeight w v = Sym2.lift ⟨fun a b ↦ match a, b with
      | Sum.inl x, Sum.inl y => w s(x, y)
      | Sum.inl x, Sum.inr _ => if x = v then 1 else w s(v, x)
      | Sum.inr _, Sum.inl x => if x = v then 1 else w s(v, x)
      | Sum.inr _, Sum.inr _ => 0,
      fun a b ↦ by dsimp only; cases a <;> cases b <;> simp [Sym2.eq_swap]⟩ := by
  rfl

/-- Evaluation of `ProbabilityTheory.vertexDilationWeight` on an original edge. -/
@[simp]
theorem vertexDilationWeight_inl_inl [DecidableEq V] (w : Sym2 V → ℝ) (v x y : V) :
    vertexDilationWeight w v s(Sum.inl x, Sum.inl y) = w s(x, y) := by
  rfl

/-- Evaluation of `ProbabilityTheory.vertexDilationWeight` on an `(inl, inr)` edge. -/
@[simp]
theorem vertexDilationWeight_inl_inr [DecidableEq V] (w : Sym2 V → ℝ) (v x : V) (c : Bool) :
    vertexDilationWeight w v s(Sum.inl x, Sum.inr c) = if x = v then 1 else w s(v, x) := by
  rfl

/-- Evaluation of `ProbabilityTheory.vertexDilationWeight` on an `(inr, inl)` edge. -/
@[simp]
theorem vertexDilationWeight_inr_inl [DecidableEq V] (w : Sym2 V → ℝ) (v : V) (c : Bool) (x : V) :
    vertexDilationWeight w v s(Sum.inr c, Sum.inl x) = if x = v then 1 else w s(v, x) := by
  rfl

/-- Evaluation of `ProbabilityTheory.vertexDilationWeight` on an `(inr, inr)` pair. -/
@[simp]
theorem vertexDilationWeight_inr_inr [DecidableEq V] (w : Sym2 V → ℝ) (v : V) (c₁ c₂ : Bool) :
    vertexDilationWeight w v s(Sum.inr c₁, Sum.inr c₂) = 0 := by
  rfl

private def inlSym2Emb (α β : Type*) : Sym2 α ↪ Sym2 (α ⊕ β) :=
  ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩

private lemma not_mem_inlSym2Emb_inr {α β : Type*} (e : Sym2 α) (b : β) :
    Sum.inr b ∉ inlSym2Emb α β e := by
  intro h
  obtain ⟨_, _, hEq⟩ := Sym2.mem_map.mp h
  exact Sum.inl_ne_inr hEq

private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- Explicit weight-preserving bijection between perfect matchings of `G` and perfect matchings of
`SimpleGraph.vertexDilationGraph G v inLeft`. -/
noncomputable def vertexDilationEquiv [DecidableEq V] (G : SimpleGraph V) (v : V)
    (inLeft : V → Prop) [DecidablePred inLeft] :
    G.PerfectMatching ≃ (SimpleGraph.vertexDilationGraph G v inLeft).PerfectMatching := by
  classical
  let H := SimpleGraph.vertexDilationGraph G v inLeft
  let emb : Sym2 V ↪ Sym2 (V ⊕ Bool) := inlSym2Emb V Bool
  let partner (M : G.PerfectMatching) : V := (M.existsUnique_partner v).choose
  have hpartner_mem : ∀ M, s(v, partner M) ∈ M.edges :=
    fun M ↦ (M.existsUnique_partner v).choose_spec.1
  have hpartner_ne : ∀ M, partner M ≠ v := fun M ↦ (M.ne_of_mem (hpartner_mem M)).symm
  let side (x : V) : Bool := if inLeft x then false else true
  have hside_spec : ∀ x, if side x then ¬ inLeft x else inLeft x := by
    intro x
    by_cases h : inLeft x <;> simp [side, h]
  let toEdges (M : G.PerfectMatching) : Finset (Sym2 (V ⊕ Bool)) :=
    insert s(Sum.inl v, Sum.inr (!side (partner M)))
      (insert s(Sum.inr (side (partner M)), Sum.inl (partner M))
        ((M.edges.erase s(v, partner M)).map emb))
  have hv_partner : ∀ M' : H.PerfectMatching,
      ∃ c : Bool, s(Sum.inl v, Sum.inr c) ∈ M'.edges := by
    intro M'
    obtain ⟨y, hyM', _⟩ := M'.existsUnique_partner (Sum.inl v)
    cases y with
    | inl x =>
      have hadj := (SimpleGraph.vertexDilationGraph_adj_inl_inl G v inLeft v x).mp
        (M'.adj_of_mem hyM')
      exact absurd rfl hadj.1
    | inr c => exact ⟨c, hyM'⟩
  have hother_partner : ∀ (M' : H.PerfectMatching) (c : Bool),
      s(Sum.inl v, Sum.inr c) ∈ M'.edges →
      ∃ u : V, u ≠ v ∧ G.Adj v u ∧ (if !c then ¬ inLeft u else inLeft u) ∧
        s(Sum.inr (!c), Sum.inl u) ∈ M'.edges := by
    intro M' c hcM'
    obtain ⟨y, hyM', _⟩ := M'.existsUnique_partner (Sum.inr (!c))
    cases y with
    | inr d =>
      exact absurd (M'.adj_of_mem hyM')
        (SimpleGraph.vertexDilationGraph_adj_inr_inr G v inLeft (!c) d)
    | inl u =>
      have hadj := (SimpleGraph.vertexDilationGraph_adj_inr_inl G v inLeft (!c) u).mp
        (M'.adj_of_mem hyM')
      rcases hadj with rfl | ⟨hvu, hside⟩
      · exfalso
        have hEq := M'.eq_of_mem_of_mem hyM' hcM' (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Sum.inr_ne_inl h1
        · cases c <;> simp at h1
      · exact ⟨u, hvu.ne.symm, hvu, hside, hyM'⟩
  let invSide (M' : H.PerfectMatching) : Bool := (hv_partner M').choose
  have hinvSide : ∀ M', s(Sum.inl v, Sum.inr (invSide M')) ∈ M'.edges :=
    fun M' ↦ (hv_partner M').choose_spec
  let invU (M' : H.PerfectMatching) : V := (hother_partner M' (invSide M') (hinvSide M')).choose
  have hinvU_spec : ∀ M', invU M' ≠ v ∧ G.Adj v (invU M') ∧
      (if !(invSide M') then ¬ inLeft (invU M') else inLeft (invU M')) ∧
      s(Sum.inr (!(invSide M')), Sum.inl (invU M')) ∈ M'.edges :=
    fun M' ↦ (hother_partner M' (invSide M') (hinvSide M')).choose_spec
  let invEdges (M' : H.PerfectMatching) : Finset (Sym2 V) :=
    insert s(v, invU M') (M'.edges.preimage emb emb.injective.injOn)
  have hside_invU : ∀ M', side (invU M') = !(invSide M') := by
    intro M'
    have h := (hinvU_spec M').2.2.1
    cases hc : invSide M'
    · simp only [hc, Bool.not_false, ↓reduceIte] at h
      simp [side, h]
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp [side, h]
  have htoFun_pm : ∀ M : G.PerfectMatching,
      H.IsPerfectMatchingSet (toEdges M : Set (Sym2 (V ⊕ Bool))) := by
    intro M
    let u := partner M
    let c := side u
    have huvM : s(v, u) ∈ M.edges := hpartner_mem M
    have hdisj_er : ∀ e ∈ M.edges.erase s(v, u), v ∉ e ∧ u ∉ e := by
      intro e he
      have hne : e ≠ s(v, u) := (Finset.mem_erase.mp he).1
      have heM : e ∈ M.edges := (Finset.mem_erase.mp he).2
      exact ⟨fun hv ↦ hne (M.eq_of_mem_of_mem heM huvM hv (Sym2.mem_mk_left v u)),
        fun hu ↦ hne (M.eq_of_mem_of_mem heM huvM hu (Sym2.mem_mk_right v u))⟩
    rw [SimpleGraph.isPerfectMatchingSet_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      simp only [toEdges, Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff,
        Set.mem_image, Finset.mem_coe] at he
      rcases he with rfl | rfl | ⟨f, hf, rfl⟩
      · exact (SimpleGraph.vertexDilationGraph_adj_inl_inr G v inLeft v (!c)).mpr (Or.inl rfl)
      · exact (SimpleGraph.vertexDilationGraph_adj_inr_inl G v inLeft c u).mpr
          (Or.inr ⟨M.adj_of_mem huvM, hside_spec u⟩)
      · induction f using Sym2.ind with
        | _ a b =>
          have ⟨hv, _⟩ := hdisj_er s(a, b) hf
          have ha : a ≠ v := fun h ↦ hv (h ▸ Sym2.mem_mk_left a b)
          have hb : b ≠ v := fun h ↦ hv (h ▸ Sym2.mem_mk_right a b)
          exact (SimpleGraph.vertexDilationGraph_adj_inl_inl G v inLeft a b).mpr
            ⟨ha, hb, M.adj_of_mem (Finset.mem_erase.mp hf).2⟩
    · intro e₁ he₁ e₂ he₂ hne
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      simp only [toEdges, Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff,
        Set.mem_image, Finset.mem_coe] at he₁ he₂
      rcases he₁ with rfl | rfl | ⟨f₁, hf₁, rfl⟩ <;>
        rcases he₂ with rfl | rfl | ⟨f₂, hf₂, rfl⟩
      · exact hne rfl
      · rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂ with h | h
        · exact Sum.inl_ne_inr h
        · exact hpartner_ne M (Sum.inl.inj h).symm
        · cases c <;> simp at h
        · exact Sum.inr_ne_inl h
      · rcases Sym2.mem_iff.mp hz₁ with rfl | rfl
        · obtain ⟨x, hx, hEq⟩ := Sym2.mem_map.mp hz₂
          have : x = v := Sum.inl.inj hEq
          exact (hdisj_er f₂ hf₂).1 (this ▸ hx)
        · exact not_mem_inlSym2Emb_inr f₂ (!c) hz₂
      · rcases Sym2.mem_iff.mp hz₂ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₁ with h | h
        · exact Sum.inl_ne_inr h
        · exact hpartner_ne M (Sum.inl.inj h).symm
        · cases c <;> simp at h
        · exact Sum.inr_ne_inl h
      · exact hne rfl
      · rcases Sym2.mem_iff.mp hz₁ with rfl | rfl
        · exact not_mem_inlSym2Emb_inr f₂ c hz₂
        · obtain ⟨x, hx, hEq⟩ := Sym2.mem_map.mp hz₂
          have : x = u := Sum.inl.inj hEq
          exact (hdisj_er f₂ hf₂).2 (this ▸ hx)
      · rcases Sym2.mem_iff.mp hz₂ with rfl | rfl
        · obtain ⟨x, hx, hEq⟩ := Sym2.mem_map.mp hz₁
          have : x = v := Sum.inl.inj hEq
          exact (hdisj_er f₁ hf₁).1 (this ▸ hx)
        · exact not_mem_inlSym2Emb_inr f₁ (!c) hz₁
      · rcases Sym2.mem_iff.mp hz₂ with rfl | rfl
        · exact not_mem_inlSym2Emb_inr f₁ c hz₁
        · obtain ⟨x, hx, hEq⟩ := Sym2.mem_map.mp hz₁
          have : x = u := Sum.inl.inj hEq
          exact (hdisj_er f₁ hf₁).2 (this ▸ hx)
      · obtain ⟨x₁, hx₁, hEq₁⟩ := Sym2.mem_map.mp hz₁
        obtain ⟨x₂, hx₂, hEq₂⟩ := Sym2.mem_map.mp hz₂
        have : x₁ = x₂ := Sum.inl.inj (hEq₁.trans hEq₂.symm)
        subst this
        exact hne (congrArg emb (M.eq_of_mem_of_mem
          (Finset.mem_erase.mp hf₁).2 (Finset.mem_erase.mp hf₂).2 hx₁ hx₂))
    · intro z
      cases z with
      | inr d =>
        by_cases hd : d = c
        · rw [hd]
          exact ⟨s(Sum.inr c, Sum.inl u),
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Sym2.mem_mk_left _ _⟩
        · rw [bool_eq_not_of_ne hd]
          exact ⟨s(Sum.inl v, Sum.inr (!c)), Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩
      | inl x =>
        by_cases hxv : x = v
        · subst hxv
          exact ⟨s(Sum.inl x, Sum.inr (!c)), Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩
        · by_cases hxu : x = u
          · rw [hxu]
            exact ⟨s(Sum.inr c, Sum.inl u),
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Sym2.mem_mk_right _ _⟩
          · obtain ⟨f, hfM, hxf⟩ :=
              (SimpleGraph.isPerfectMatchingSet_iff.mp M.isPerfectMatching).2 x
            have hfne : f ≠ s(v, u) := by
              rintro rfl
              rcases Sym2.mem_iff.mp hxf with rfl | rfl
              · exact hxv rfl
              · exact hxu rfl
            refine ⟨emb f, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_map_of_mem emb (Finset.mem_erase.mpr ⟨hfne, hfM⟩))), ?_⟩
            exact Sym2.mem_map.mpr ⟨x, hxf, rfl⟩
  have hinvFun_pm : ∀ M' : H.PerfectMatching,
      G.IsPerfectMatchingSet (invEdges M' : Set (Sym2 V)) := by
    intro M'
    let c := invSide M'
    let u := invU M'
    have hcM' : s(Sum.inl v, Sum.inr c) ∈ M'.edges := hinvSide M'
    have hu_spec := hinvU_spec M'
    have huM' : s(Sum.inr (!c), Sum.inl u) ∈ M'.edges := hu_spec.2.2.2
    have hnotvu : ∀ f : Sym2 V, emb f ∈ M'.edges → v ∉ f ∧ u ∉ f := by
      intro f hf
      constructor
      · intro hv
        have hEq := M'.eq_of_mem_of_mem hf hcM'
          (Sym2.mem_map.mpr ⟨v, hv, rfl⟩) (Sym2.mem_mk_left _ _)
        exact not_mem_inlSym2Emb_inr f c (hEq.symm ▸ Sym2.mem_mk_right _ _)
      · intro hu
        have hEq := M'.eq_of_mem_of_mem hf huM'
          (Sym2.mem_map.mpr ⟨u, hu, rfl⟩) (Sym2.mem_mk_right _ _)
        exact not_mem_inlSym2Emb_inr f (!c) (hEq.symm ▸ Sym2.mem_mk_left _ _)
    rw [SimpleGraph.isPerfectMatchingSet_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      simp only [invEdges, Finset.coe_insert, Finset.coe_preimage, Set.mem_insert_iff,
        Set.mem_preimage, Finset.mem_coe] at he
      rcases he with rfl | hf
      · exact hu_spec.2.1
      · induction e using Sym2.ind with
        | _ a b =>
          exact ((SimpleGraph.vertexDilationGraph_adj_inl_inl G v inLeft a b).mp
            (M'.adj_of_mem hf)).2.2
    · intro e₁ he₁ e₂ he₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      simp only [invEdges, Finset.coe_insert, Finset.coe_preimage, Set.mem_insert_iff,
        Set.mem_preimage, Finset.mem_coe] at he₁ he₂
      rcases he₁ with rfl | hf₁ <;> rcases he₂ with rfl | hf₂
      · exact hne rfl
      · rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
        · exact (hnotvu e₂ hf₂).1 hx₂
        · exact (hnotvu e₂ hf₂).2 hx₂
      · rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
        · exact (hnotvu e₁ hf₁).1 hx₁
        · exact (hnotvu e₁ hf₁).2 hx₁
      · have hEq := M'.eq_of_mem_of_mem hf₁ hf₂
          (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)
        exact hne (emb.injective hEq)
    · intro x
      by_cases hxv : x = v
      · subst hxv
        exact ⟨s(x, u), Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩
      · by_cases hxu : x = u
        · rw [hxu]
          exact ⟨s(v, u), Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩
        · obtain ⟨y, hyM', _⟩ := M'.existsUnique_partner (Sum.inl x)
          cases y with
          | inr d =>
            exfalso
            by_cases hd : d = c
            · rw [hd] at hyM'
              have hEq := M'.eq_of_mem_of_mem hyM' hcM'
                (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxv (Sum.inl.inj h1)
              · exact Sum.inl_ne_inr h1
            · rw [bool_eq_not_of_ne hd] at hyM'
              have hEq := M'.eq_of_mem_of_mem hyM' huM'
                (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Sum.inl_ne_inr h1
              · exact hxu (Sum.inl.inj h1)
          | inl w =>
            refine ⟨s(x, w), Finset.mem_insert_of_mem (Finset.mem_preimage.mpr ?_),
              Sym2.mem_mk_left _ _⟩
            exact hyM'
  refine
    { toFun := fun M ↦ ⟨toEdges M, htoFun_pm M⟩
      invFun := fun M' ↦ ⟨invEdges M', hinvFun_pm M'⟩
      left_inv := fun M ↦ by
        apply SimpleGraph.PerfectMatching.ext
        let M' : H.PerfectMatching := ⟨toEdges M, htoFun_pm M⟩
        have hc : invSide M' = !(side (partner M)) := by
          have h1 : s(Sum.inl v, Sum.inr (invSide M')) ∈ M'.edges := hinvSide M'
          have h2 : s(Sum.inl v, Sum.inr (!(side (partner M)))) ∈ M'.edges :=
            Finset.mem_insert_self _ _
          have hEq := M'.eq_of_mem_of_mem h1 h2 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
          rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
          · exact Sum.inr.inj h
          · exact absurd h Sum.inl_ne_inr
        have hu : invU M' = partner M := by
          have h1 : s(Sum.inr (!(invSide M')), Sum.inl (invU M')) ∈ M'.edges :=
            (hinvU_spec M').2.2.2
          rw [hc, Bool.not_not] at h1
          have h2 : s(Sum.inr (side (partner M)), Sum.inl (partner M)) ∈ M'.edges :=
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hEq := M'.eq_of_mem_of_mem h1 h2 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
          rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
          · exact Sum.inl.inj h
          · exact absurd h Sum.inr_ne_inl
        ext e
        change e ∈ invEdges M' ↔ e ∈ M.edges
        simp only [invEdges, Finset.mem_insert, Finset.mem_preimage, hu]
        have hpre : emb e ∈ M'.edges ↔ e ∈ M.edges.erase s(v, partner M) := by
          simp only [M', toEdges, Finset.mem_insert, Finset.mem_map]
          constructor
          · rintro (h | h | ⟨f, hf, hfe⟩)
            · exact absurd (h ▸ Sym2.mem_mk_right _ _) (not_mem_inlSym2Emb_inr e _)
            · exact absurd (h ▸ Sym2.mem_mk_left _ _) (not_mem_inlSym2Emb_inr e _)
            · rwa [← emb.injective hfe]
          · intro he
            exact Or.inr (Or.inr ⟨e, he, rfl⟩)
        rw [hpre, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, he⟩)
          · exact hpartner_mem M
          · exact he
        · intro he
          by_cases h : e = s(v, partner M)
          · exact Or.inl h
          · exact Or.inr ⟨h, he⟩
      right_inv := fun M' ↦ by
        apply SimpleGraph.PerfectMatching.ext
        let M : G.PerfectMatching := ⟨invEdges M', hinvFun_pm M'⟩
        have hpart : partner M = invU M' := by
          have h1 : s(v, partner M) ∈ M.edges := hpartner_mem M
          have h2 : s(v, invU M') ∈ M.edges := Finset.mem_insert_self _ _
          have hEq := M.eq_of_mem_of_mem h1 h2 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
          rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (M.ne_of_mem h2)
        ext e
        change e ∈ toEdges M ↔ e ∈ M'.edges
        simp only [toEdges, hpart, hside_invU, Bool.not_not, Finset.mem_insert, Finset.mem_map]
        constructor
        · rintro (rfl | rfl | ⟨f, hf, rfl⟩)
          · exact hinvSide M'
          · exact (hinvU_spec M').2.2.2
          · have hf' := Finset.mem_erase.mp hf
            have hmem : f ∈ M.edges := hf'.2
            simp only [M, invEdges, Finset.mem_insert, Finset.mem_preimage] at hmem
            rcases hmem with rfl | hfM'
            · exact absurd rfl hf'.1
            · exact hfM'
        · intro heM'
          induction e using Sym2.ind with
          | _ a b =>
            cases a with
            | inr d =>
              cases b with
              | inr d' =>
                exact absurd (M'.adj_of_mem heM')
                  (SimpleGraph.vertexDilationGraph_adj_inr_inr G v inLeft d d')
              | inl x =>
                by_cases hd : d = invSide M'
                · rw [hd] at heM' ⊢
                  left
                  exact M'.eq_of_mem_of_mem heM' (hinvSide M')
                    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
                · rw [bool_eq_not_of_ne hd] at heM' ⊢
                  right; left
                  exact M'.eq_of_mem_of_mem heM' (hinvU_spec M').2.2.2
                    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
            | inl x =>
              cases b with
              | inr d =>
                by_cases hd : d = invSide M'
                · rw [hd] at heM' ⊢
                  left
                  exact M'.eq_of_mem_of_mem heM' (hinvSide M')
                    (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
                · rw [bool_eq_not_of_ne hd] at heM' ⊢
                  right; left
                  exact M'.eq_of_mem_of_mem heM' (hinvU_spec M').2.2.2
                    (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
              | inl y =>
                right; right
                refine ⟨s(x, y), Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩
                · intro hEq
                  have hx : v = x ∨ v = y :=
                    Sym2.mem_iff.mp (hEq.symm ▸ Sym2.mem_mk_left v (invU M'))
                  have hadj := (SimpleGraph.vertexDilationGraph_adj_inl_inl G v inLeft x y).mp
                    (M'.adj_of_mem heM')
                  rcases hx with rfl | rfl
                  · exact hadj.1 rfl
                  · exact hadj.2.1 rfl
                · exact Finset.mem_insert_of_mem (Finset.mem_preimage.mpr heM') }

/-- Explicit edge-set formula for `vertexDilationEquiv G v inLeft M`, replacing `{v, u}` by
`{inl v, inr (!c)}` and `{inr c, inl u}` while embedding all remaining edges via `Sum.inl`. -/
theorem edges_vertexDilationEquiv [DecidableEq V] (G : SimpleGraph V) (v : V)
    (inLeft : V → Prop) [DecidablePred inLeft] (M : G.PerfectMatching) :
    let u := (M.existsUnique_partner v).choose
    let c : Bool := if inLeft u then false else true
    (vertexDilationEquiv G v inLeft M).edges =
      insert s(Sum.inl v, Sum.inr (!c))
        (insert s(Sum.inr c, Sum.inl u)
          ((M.edges.erase s(v, u)).map
            ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩)) := by
  rfl

/-- Definitional edge-set unfolding of `vertexDilationEquiv`. -/
theorem vertexDilationEquiv_def [DecidableEq V] (G : SimpleGraph V) (v : V)
    (inLeft : V → Prop) [DecidablePred inLeft] (M : G.PerfectMatching) :
    let u := (M.existsUnique_partner v).choose
    let c : Bool := if inLeft u then false else true
    (vertexDilationEquiv G v inLeft M).edges =
      insert s(Sum.inl v, Sum.inr (!c))
        (insert s(Sum.inr c, Sum.inl u)
          ((M.edges.erase s(v, u)).map
            ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩)) :=
  edges_vertexDilationEquiv G v inLeft M

/-- An edge between two original vertices distinct from `v` belongs to `vertexDilationEquiv`
if and only if it belongs to `M`. -/
theorem mem_edges_vertexDilationEquiv_inl_inl [DecidableEq V] (G : SimpleGraph V) (v : V)
    (inLeft : V → Prop) [DecidablePred inLeft] (M : G.PerfectMatching) {x y : V}
    (hx : x ≠ v) (hy : y ≠ v) :
    s(Sum.inl x, Sum.inl y) ∈ (vertexDilationEquiv G v inLeft M).edges ↔
      s(x, y) ∈ M.edges := by
  rw [edges_vertexDilationEquiv]
  set u := (M.existsUnique_partner v).choose
  set c : Bool := if inLeft u then false else true
  simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_erase]
  constructor
  · rintro (h | h | ⟨e, ⟨_, heM⟩, heq⟩)
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd h2 Sum.inl_ne_inr
      · exact absurd h1 Sum.inl_ne_inr
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 Sum.inl_ne_inr
      · exact absurd h2 Sum.inl_ne_inr
    · have hmap : Sym2.map Sum.inl e = Sym2.map Sum.inl s(x, y) := heq
      rw [Sym2.map.injective Sum.inl_injective hmap] at heM
      exact heM
  · intro hxy
    right; right
    refine ⟨s(x, y), ⟨?_, hxy⟩, rfl⟩
    intro hEq
    have hv : v = x ∨ v = y := Sym2.mem_iff.mp (hEq ▸ Sym2.mem_mk_left v u)
    rcases hv with rfl | rfl
    · exact hx rfl
    · exact hy rfl

/-- `vertexDilationEquiv` preserves dimer weights exactly. -/
theorem dimerWeight_vertexDilationEquiv [DecidableEq V] (G : SimpleGraph V) (v : V)
    (inLeft : V → Prop) [DecidablePred inLeft] (w : Sym2 V → ℝ) (M : G.PerfectMatching) :
    dimerWeight (vertexDilationWeight w v) (vertexDilationEquiv G v inLeft M).edges =
      dimerWeight w M.edges := by
  let u := (M.existsUnique_partner v).choose
  have huvM : s(v, u) ∈ M.edges := (M.existsUnique_partner v).choose_spec.1
  have huv_ne : u ≠ v := (M.ne_of_mem huvM).symm
  let c : Bool := if inLeft u then false else true
  let emb : Sym2 V ↪ Sym2 (V ⊕ Bool) := inlSym2Emb V Bool
  have hedges : (vertexDilationEquiv G v inLeft M).edges =
      insert s(Sum.inl v, Sum.inr (!c))
        (insert s(Sum.inr c, Sum.inl u) ((M.edges.erase s(v, u)).map emb)) :=
    edges_vertexDilationEquiv G v inLeft M
  rw [hedges]
  have hnot1 : s(Sum.inl v, Sum.inr (!c)) ∉
      insert s(Sum.inr c, Sum.inl u) ((M.edges.erase s(v, u)).map emb) := by
    simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
    refine ⟨?_, fun f _ hf ↦ not_mem_inlSym2Emb_inr f (!c) (hf.symm ▸ Sym2.mem_mk_right _ _)⟩
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Sum.inl_ne_inr h1
    · cases c <;> simp at h2
  have hnot2 : s(Sum.inr c, Sum.inl u) ∉ (M.edges.erase s(v, u)).map emb := by
    simp only [Finset.mem_map, not_exists, not_and]
    intro f _ hf
    exact not_mem_inlSym2Emb_inr f c (hf.symm ▸ Sym2.mem_mk_left _ _)
  rw [dimerWeight_insert _ hnot1, dimerWeight_insert _ hnot2,
    vertexDilationWeight_inl_inr, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
    vertexDilationWeight_inr_inl, ite_eq_right_iff.mpr (fun h ↦ absurd h huv_ne),
    dimerWeight_def, Finset.prod_map, dimerWeight_def, ← Finset.mul_prod_erase _ _ huvM]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b => exact vertexDilationWeight_inl_inl w v a b

/-- The vertex-dilation move preserves the dimer partition function exactly. -/
theorem dimerPartitionFn_vertexDilation [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    (inLeft : V → Prop) (w : Sym2 V → ℝ) :
    dimerPartitionFn (SimpleGraph.vertexDilationGraph G v inLeft) (vertexDilationWeight w v) =
      dimerPartitionFn G w := by
  classical
  rw [dimerPartitionFn_def, dimerPartitionFn_def]
  refine (Fintype.sum_equiv (vertexDilationEquiv G v inLeft) _ _ fun M ↦ ?_).symm
  exact (dimerWeight_vertexDilationEquiv G v inLeft w M).symm

/-- Concrete witness: vertex dilation at vertex `0` of the 4-cycle `C₄` with arbitrary edge
weights preserves the exact partition function `w(0,1) w(2,3) + w(1,2) w(3,0)`. -/
theorem dimerPartitionFn_vertexDilation_cycleGraph_four (inLeft : Fin 4 → Prop)
    (w : Sym2 (Fin 4) → ℝ) :
    dimerPartitionFn (SimpleGraph.vertexDilationGraph (SimpleGraph.cycleGraph 4) 0 inLeft)
      (vertexDilationWeight w 0) = w s(0, 1) * w s(2, 3) + w s(1, 2) * w s(3, 0) := by
  rw [dimerPartitionFn_vertexDilation, dimerPartitionFn_cycleGraph_four]

end VertexDilation

end ProbabilityTheory
