/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.CircularColoring
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Tight Cycles, Attainment, and Rationality of Signed Circular Chromatic Number

This module establishes compactness attainment of the circular chromatic number `circChromaticNum`
on finite-vertex loopless signed multigraphs (and underlying multigraphs and simple graphs),
introduces tight arcs and tight cycles with respect to a circular `r`-coloring, proves the
tight-cycle characterization `χ_c(Σ) = r` for `2 < r` via topological potential perturbation on an
acyclic tight-arc digraph, deduces rationality `χ_c(Σ) ∈ ℚ`, and determines the exact circular
chromatic numbers of signed forests, all-positive odd cycles, unbalanced even cycles, and
unbalanced odd cycles.

## Main declarations

* **Compactness attainment**:
  `SignedGraph.exists_isCircularColoring_circChromaticNum`,
  `SignedGraph.hasCircularColoring_circChromaticNum`,
  `Graph.exists_isCircularColoring_circChromaticNum`,
  `Graph.hasCircularColoring_circChromaticNum`,
  `SimpleGraph.exists_isCircularColoring_circChromaticNum`,
  `SimpleGraph.hasCircularColoring_circChromaticNum`.
* **Tight arcs and tight cycles**:
  `SignedGraph.IsTightArc`, `SignedGraph.isTightArc_def`,
  `SignedGraph.IsTightWalk`, `SignedGraph.isTightWalk_nil`, `SignedGraph.isTightWalk_cons`,
  `SignedGraph.isTightWalk_append`, `SignedGraph.IsTightWalk.sub_eq_coe`,
  `SignedGraph.IsTightCycle`, `SignedGraph.isTightCycle_def`,
  `SignedGraph.HasTightCycle`, `SignedGraph.hasTightCycle_def`,
  `SignedGraph.HasTightCycle.exists_ne_nil_isTightWalk`,
  `SignedGraph.hasTightCycle_of_exists_ne_nil_isTightWalk`,
  `SignedGraph.not_hasTightCycle_of_isForest`.
* **Tight-cycle characterization for `2 < r` and rationality**:
  `SignedGraph.circChromaticNum_lt_of_not_hasTightCycle`,
  `SignedGraph.circChromaticNum_eq_iff_forall_hasTightCycle`,
  `SignedGraph.exists_ratCast_eq_circChromaticNum`.
* **Exact circular chromatic numbers of signed cycles and signed forests**:
  `Graph.hasCircularColoring_two_of_isForest`, `Graph.circChromaticNum_of_isForest`,
  `SignedGraph.circChromaticNum_of_isForest`,
  `SignedGraph.circChromaticNum_allPos_cycleGraph_odd`,
  `SignedGraph.circChromaticNum_unbalanced_cycleGraph_even`,
  `SignedGraph.circChromaticNum_unbalanced_cycleGraph_odd`.
-/

open Filter Set Topology
open scoped Graph Sym2

universe u v

/-! ### 1. Compactness Attainment of `circChromaticNum` -/

namespace SignedGraph

section Attainment

variable {α : Type u} {β : Type v}

private theorem bddBelow_hasCircularColoring_set (Sg : SignedGraph α β) :
    BddBelow {r : ℝ | Sg.HasCircularColoring r} :=
  ⟨2, fun _ hr ↦ hr.two_le⟩

/-- **Compactness attainment**: every finite-vertex loopless signed multigraph admits a circular
coloring of circumference `Sg.circChromaticNum`. -/
public theorem exists_isCircularColoring_circChromaticNum (Sg : SignedGraph α β)
    [Finite V(Sg.graph)] [Sg.graph.Loopless] :
    ∃ f : α → AddCircle Sg.circChromaticNum, Sg.IsCircularColoring Sg.circChromaticNum f := by
  classical
  have hcol : Sg.IsCircularColorable := Sg.isCircularColorable_of_finite_loopless
  set rStar : ℝ := Sg.circChromaticNum
  have hrStar2 : 2 ≤ rStar := Sg.two_le_circChromaticNum hcol
  have hrStar0 : 0 < rStar := by linarith
  have hnonempty : {r : ℝ | Sg.HasCircularColoring r}.Nonempty :=
    Sg.isCircularColorable_def.mp hcol
  obtain ⟨r, -, hr_tend, hr_mem⟩ :=
    exists_seq_tendsto_sInf hnonempty (bddBelow_hasCircularColoring_set Sg)
  have hr_ge : ∀ n : ℕ, rStar ≤ r n := fun n ↦
    csInf_le (bddBelow_hasCircularColoring_set Sg) (hr_mem n)
  let fSeq : ∀ n : ℕ, α → AddCircle (r n) := fun n ↦ (hr_mem n).choose
  have hfSeq : ∀ n : ℕ, Sg.IsCircularColoring (r n) (fSeq n) := fun n ↦ (hr_mem n).choose_spec
  let gSeq : ℕ → V(Sg.graph) → AddCircle rStar := fun n v ↦
    AddCircle.scale (r n) rStar (by linarith [hr_ge n]) hrStar0 (fSeq n v.1)
  have hfact : Fact (0 < rStar) := ⟨hrStar0⟩
  obtain ⟨g₀, -, φ, hφ_mono, hg_tend⟩ :=
    (isCompact_univ (X := V(Sg.graph) → AddCircle rStar)).isSeqCompact fun n ↦ mem_univ (gSeq n)
  let f : α → AddCircle rStar := fun x ↦ if hx : x ∈ V(Sg.graph) then g₀ ⟨x, hx⟩ else 0
  refine ⟨f, hrStar2, fun e x y hxy ↦ ?_⟩
  have hx : x ∈ V(Sg.graph) := hxy.left_mem
  have hy : y ∈ V(Sg.graph) := hxy.right_mem
  have hx_tend : Tendsto (fun n ↦ gSeq (φ n) ⟨x, hx⟩) atTop (nhds (f x)) := by
    simpa [f, hx] using (tendsto_pi_nhds.mp hg_tend) ⟨x, hx⟩
  have hy_tend : Tendsto (fun n ↦ gSeq (φ n) ⟨y, hy⟩) atTop (nhds (f y)) := by
    simpa [f, hy] using (tendsto_pi_nhds.mp hg_tend) ⟨y, hy⟩
  have hratio_tend : Tendsto (fun n ↦ rStar / r (φ n)) atTop (nhds 1) := by
    have hcomp : Tendsto (r ∘ φ) atTop (nhds rStar) :=
      Filter.Tendsto.comp hr_tend hφ_mono.tendsto_atTop
    have h1 : Tendsto (fun n ↦ rStar / (r ∘ φ) n) atTop (nhds (rStar / rStar)) :=
      tendsto_const_nhds.div hcomp hrStar0.ne'
    simpa [div_self hrStar0.ne'] using h1
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hdist_tend :
        Tendsto (fun n ↦ dist (gSeq (φ n) ⟨x, hx⟩) (gSeq (φ n) ⟨y, hy⟩))
          atTop (nhds (dist (f x) (f y))) :=
      hx_tend.dist hy_tend
    have hge : ∀ n : ℕ, rStar / r (φ n) ≤ dist (gSeq (φ n) ⟨x, hx⟩) (gSeq (φ n) ⟨y, hy⟩) := by
      intro n
      have hrn0 : 0 < r (φ n) := by linarith [hr_ge (φ n)]
      dsimp only [gSeq]
      rw [AddCircle.dist_scale hrn0 hrStar0]
      have h1 : 1 ≤ dist (fSeq (φ n) x) (fSeq (φ n) y) := ((hfSeq (φ n)).2 hxy).1 hpos
      nlinarith [div_pos hrStar0 hrn0]
    exact le_of_tendsto_of_tendsto hratio_tend hdist_tend (Eventually.of_forall hge)
  · have hant_tend :
        Tendsto (fun n ↦ AddCircle.antipode rStar (gSeq (φ n) ⟨y, hy⟩))
          atTop (nhds (AddCircle.antipode rStar (f y))) := by
      simpa only [AddCircle.antipode_def] using hy_tend.add_const (↑(rStar / 2) : AddCircle rStar)
    have hdist_tend :
        Tendsto
          (fun n ↦ dist (gSeq (φ n) ⟨x, hx⟩) (AddCircle.antipode rStar (gSeq (φ n) ⟨y, hy⟩)))
          atTop (nhds (dist (f x) (AddCircle.antipode rStar (f y)))) :=
      hx_tend.dist hant_tend
    have hge : ∀ n : ℕ,
        rStar / r (φ n) ≤
          dist (gSeq (φ n) ⟨x, hx⟩) (AddCircle.antipode rStar (gSeq (φ n) ⟨y, hy⟩)) := by
      intro n
      have hrn0 : 0 < r (φ n) := by linarith [hr_ge (φ n)]
      dsimp only [gSeq]
      rw [← AddCircle.scale_antipode (r (φ n)) rStar hrn0 hrStar0,
        AddCircle.dist_scale hrn0 hrStar0]
      have h1 : 1 ≤ dist (fSeq (φ n) x) (AddCircle.antipode (r (φ n)) (fSeq (φ n) y)) :=
        ((hfSeq (φ n)).2 hxy).2 hneg
      nlinarith [div_pos hrStar0 hrn0]
    exact le_of_tendsto_of_tendsto hratio_tend hdist_tend (Eventually.of_forall hge)

/-- Every finite-vertex loopless signed multigraph has a circular coloring of circumference
`Sg.circChromaticNum`. -/
public theorem hasCircularColoring_circChromaticNum (Sg : SignedGraph α β) [Finite V(Sg.graph)]
    [Sg.graph.Loopless] : Sg.HasCircularColoring Sg.circChromaticNum :=
  Sg.exists_isCircularColoring_circChromaticNum

end Attainment

end SignedGraph

namespace Graph

/-- Every finite-vertex loopless multigraph admits a circular coloring of circumference
`G.circChromaticNum`. -/
public theorem exists_isCircularColoring_circChromaticNum {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [G.Loopless] :
    ∃ f : α → AddCircle G.circChromaticNum, G.IsCircularColoring G.circChromaticNum f := by
  have hfin : Finite V((SignedGraph.allPos G).graph) := ‹Finite V(G)›
  have hloopless : (SignedGraph.allPos G).graph.Loopless := ‹G.Loopless›
  obtain ⟨f, hf⟩ := (SignedGraph.allPos G).exists_isCircularColoring_circChromaticNum
  rw [SignedGraph.isCircularColoring_allPos_iff] at hf
  have heq : (SignedGraph.allPos G).circChromaticNum = G.circChromaticNum :=
    SignedGraph.circChromaticNum_allPos G
  exact heq ▸ ⟨f, hf⟩

/-- Every finite-vertex loopless multigraph has a circular coloring of circumference
`G.circChromaticNum`. -/
public theorem hasCircularColoring_circChromaticNum {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [G.Loopless] : G.HasCircularColoring G.circChromaticNum :=
  G.exists_isCircularColoring_circChromaticNum

end Graph

namespace SimpleGraph

/-- Every finite simple graph admits a circular coloring of circumference `G.circChromaticNum`. -/
public theorem exists_isCircularColoring_circChromaticNum {V : Type u} (G : SimpleGraph V)
    [Finite V] :
    ∃ f : V → AddCircle G.circChromaticNum, G.IsCircularColoring G.circChromaticNum f := by
  have hfin : Finite V(Graph.ofSimpleGraph G) := by
    rw [Graph.vertexSet_ofSimpleGraph]; exact Set.finite_univ.to_subtype
  obtain ⟨f, hf⟩ := (Graph.ofSimpleGraph G).exists_isCircularColoring_circChromaticNum
  rw [← SimpleGraph.isCircularColoring_iff_ofSimpleGraph] at hf
  have heq : (Graph.ofSimpleGraph G).circChromaticNum = G.circChromaticNum :=
    SimpleGraph.circChromaticNum_ofSimpleGraph G
  exact heq ▸ ⟨f, hf⟩

/-- Every finite simple graph has a circular coloring of circumference `G.circChromaticNum`. -/
public theorem hasCircularColoring_circChromaticNum {V : Type u} (G : SimpleGraph V) [Finite V] :
    G.HasCircularColoring G.circChromaticNum :=
  G.exists_isCircularColoring_circChromaticNum

end SimpleGraph

/-! ### 2. Tight Arcs, Tight Walks, and Tight Cycles -/

namespace SignedGraph

section TightDefinitions

variable {α : Type u} {β : Type v}

/-- With respect to `f : α → AddCircle r`, an oriented link `(e, u, v)` of `Sg` is a *tight arc*
if `Sg.graph.IsLink e u v` and either `Sg.sign e = .pos` with `f v - f u = (1 : ℝ)`, or
`Sg.sign e = .neg` with `f v - f u = ((r / 2 + 1 : ℝ) : AddCircle r)`. -/
def IsTightArc (Sg : SignedGraph α β) (r : ℝ) (f : α → AddCircle r) (e : β) (u v : α) : Prop :=
  Sg.graph.IsLink e u v ∧
    ((Sg.sign e = .pos ∧ f v - f u = (1 : ℝ)) ∨
      (Sg.sign e = .neg ∧ f v - f u = ((r / 2 + 1 : ℝ) : AddCircle r)))

/-- Definitional unfolding of `SignedGraph.IsTightArc`. -/
theorem isTightArc_def (Sg : SignedGraph α β) (r : ℝ) (f : α → AddCircle r) (e : β) (u v : α) :
    Sg.IsTightArc r f e u v ↔
      Sg.graph.IsLink e u v ∧
        ((Sg.sign e = .pos ∧ f v - f u = (1 : ℝ)) ∨
          (Sg.sign e = .neg ∧ f v - f u = ((r / 2 + 1 : ℝ) : AddCircle r))) :=
  Iff.rfl

/-- A walk `w : Sg.graph.Walk u v` is *tight* with respect to `f : α → AddCircle r` if every step
`e` from `x` to `y` along `w` is a tight arc `Sg.IsTightArc r f e x y`. -/
def IsTightWalk (Sg : SignedGraph α β) (r : ℝ) (f : α → AddCircle r) :
    ∀ {u v : α}, Sg.graph.Walk u v → Prop
  | _, _, .nil => True
  | _, _, .cons (x := u) (y := v) e _ w => Sg.IsTightArc r f e u v ∧ Sg.IsTightWalk r f w

/-- The empty walk `.nil` is tight. -/
@[simp]
theorem isTightWalk_nil (Sg : SignedGraph α β) (r : ℝ) (f : α → AddCircle r) (u : α) :
    Sg.IsTightWalk r f (.nil : Sg.graph.Walk u u) := trivial

/-- A nonempty walk `.cons e h w` is tight iff its first step is a tight arc and `w` is tight. -/
@[simp]
theorem isTightWalk_cons (Sg : SignedGraph α β) (r : ℝ) (f : α → AddCircle r) {u v z : α}
    (e : β) (h : Sg.graph.IsLink e u v) (w : Sg.graph.Walk v z) :
    Sg.IsTightWalk r f (.cons e h w) ↔ Sg.IsTightArc r f e u v ∧ Sg.IsTightWalk r f w :=
  Iff.rfl

/-- Concatenation of two walks is tight iff both factors are tight. -/
@[simp]
theorem isTightWalk_append (Sg : SignedGraph α β) (r : ℝ) (f : α → AddCircle r) {u v z : α}
    (w₁ : Sg.graph.Walk u v) (w₂ : Sg.graph.Walk v z) :
    Sg.IsTightWalk r f (w₁.append w₂) ↔ Sg.IsTightWalk r f w₁ ∧ Sg.IsTightWalk r f w₂ := by
  induction w₁ with
  | nil => simp
  | @cons _ _ _ e h p ih => simp [ih, and_assoc]

/-- Telescoping increment of `f` along a tight walk `w : Sg.graph.Walk u v`. -/
theorem IsTightWalk.sub_eq_coe {Sg : SignedGraph α β} {r : ℝ} {f : α → AddCircle r} {u v : α}
    {w : Sg.graph.Walk u v} (hw : Sg.IsTightWalk r f w) :
    f v - f u =
      (((w.length : ℝ) +
          ((w.edges.countP (fun e ↦ decide (Sg.sign e = .neg)) : ℕ) : ℝ) * (r / 2) : ℝ) :
        AddCircle r) := by
  induction w with
  | nil => simp
  | @cons a b c e h p ih =>
    rw [isTightWalk_cons] at hw
    have ihp := ih hw.2
    have hsplit : f c - f a = (f c - f b) + (f b - f a) := by abel
    rw [hsplit, ihp, Graph.Walk.length_cons, Graph.Walk.edges_cons, List.countP_cons]
    rcases hw.1.2 with ⟨hpos, hd⟩ | ⟨hneg, hd⟩
    · simp only [hpos, Graph.Sign.pos_ne_neg, decide_false, Bool.false_eq_true, ↓reduceIte,
        add_zero, Nat.cast_add, Nat.cast_one]
      rw [hd, ← AddCircle.coe_add]
      congr 1; ring
    · simp only [hneg, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [hd, ← AddCircle.coe_add]
      congr 1; ring

/-- A closed walk `w : Sg.graph.Walk u u` is a *tight cycle* with respect to `f : α → AddCircle r`
if `w` is a cycle in `Sg.graph` (`w.IsCycle`) and a tight walk (`Sg.IsTightWalk r f w`). -/
def IsTightCycle (Sg : SignedGraph α β) (r : ℝ) (f : α → AddCircle r) {u : α}
    (w : Sg.graph.Walk u u) : Prop :=
  w.IsCycle ∧ Sg.IsTightWalk r f w

/-- Definitional unfolding of `SignedGraph.IsTightCycle`. -/
theorem isTightCycle_def (Sg : SignedGraph α β) (r : ℝ) (f : α → AddCircle r) {u : α}
    (w : Sg.graph.Walk u u) : Sg.IsTightCycle r f w ↔ w.IsCycle ∧ Sg.IsTightWalk r f w := Iff.rfl

/-- `Sg` *has a tight cycle* with respect to `f : α → AddCircle r` if there exists a tight cycle
`w : Sg.graph.Walk u u` in `Sg.graph`. -/
def HasTightCycle (Sg : SignedGraph α β) (r : ℝ) (f : α → AddCircle r) : Prop :=
  ∃ (u : α) (w : Sg.graph.Walk u u), Sg.IsTightCycle r f w

/-- Definitional unfolding of `SignedGraph.HasTightCycle`. -/
theorem hasTightCycle_def (Sg : SignedGraph α β) (r : ℝ) (f : α → AddCircle r) :
    Sg.HasTightCycle r f ↔ ∃ (u : α) (w : Sg.graph.Walk u u), Sg.IsTightCycle r f w := Iff.rfl

/-- Any tight cycle yields a nonempty tight closed walk. -/
theorem HasTightCycle.exists_ne_nil_isTightWalk {Sg : SignedGraph α β} {r : ℝ}
    {f : α → AddCircle r} (h : Sg.HasTightCycle r f) :
    ∃ (u : α) (w : Sg.graph.Walk u u), 0 < w.length ∧ Sg.IsTightWalk r f w := by
  obtain ⟨u, w, hwcyc, hw⟩ := h
  refine ⟨u, w, ?_, hw⟩
  exact Nat.pos_of_ne_zero fun h0 ↦ hwcyc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)

private theorem not_isTightArc_both_dir {Sg : SignedGraph α β} {r : ℝ} (hr2 : 2 < r)
    {f : α → AddCircle r} {e : β} {u v : α}
    (huv : Sg.IsTightArc r f e u v) (hvu : Sg.IsTightArc r f e v u) : False := by
  have hr0 : 0 < r := by linarith
  have hsum : ((0 : ℝ) : AddCircle r) = (f v - f u) + (f u - f v) := by
    rw [AddCircle.coe_zero]; abel
  have h2zero : ((2 : ℝ) : AddCircle r) = 0 := by
    rcases huv.2 with ⟨hp1, hd1⟩ | ⟨hn1, hd1⟩ <;>
      rcases hvu.2 with ⟨hp2, hd2⟩ | ⟨hn2, hd2⟩
    · rw [← AddCircle.coe_zero, hsum, hd1, hd2, ← AddCircle.coe_add]
      norm_num
    · exact absurd (hp1.symm.trans hn2) Graph.Sign.pos_ne_neg
    · exact absurd (hn1.symm.trans hp2) Graph.Sign.neg_ne_pos
    · rw [← AddCircle.coe_zero, hsum, hd1, hd2, ← AddCircle.coe_add]
      have hadd : r / 2 + 1 + (r / 2 + 1) = 2 + r := by ring
      rw [hadd, AddCircle.coe_add_period]
  have hnorm := congrArg norm h2zero
  have habs2 : |(2 : ℝ)| ≤ r := by rw [abs_of_pos (by norm_num)]; linarith
  rw [norm_zero, AddCircle.norm_coe_eq_min_of_abs_le hr0 habs2,
    abs_of_pos (by norm_num)] at hnorm
  have hmin : 0 < min (2 : ℝ) (r - 2) := lt_min (by norm_num) (by linarith)
  linarith

private theorem exists_closed_subwalk_split {G : Graph α β} {u x : α} (q : G.Walk x u)
    (hq : ¬ q.support.Nodup) :
    ∃ z, ∃ (q₁ : G.Walk x z) (q₂ : G.Walk z z) (q₃ : G.Walk z u),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hq
  | @cons a _ _ e he r ih =>
    rw [Graph.Walk.support_cons, List.nodup_cons] at hq
    by_cases har : a ∈ r.support
    · exact ⟨a, .nil, .cons e he (r.takeUntil a har), r.dropUntil a har, by simp,
        by simp [r.takeUntil_append_dropUntil har]⟩
    · obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ := ih (fun hr ↦ hq ⟨har, hr⟩)
      exact ⟨z, .cons e he r₁, r₂, r₃, hr₂, by simp⟩

/-- For `2 < r`, any nonempty tight closed walk in `Sg.graph` contains a tight cycle. -/
theorem hasTightCycle_of_exists_ne_nil_isTightWalk (Sg : SignedGraph α β) {r : ℝ} (hr2 : 2 < r)
    (f : α → AddCircle r)
    (h : ∃ (u : α) (w : Sg.graph.Walk u u), 0 < w.length ∧ Sg.IsTightWalk r f w) :
    Sg.HasTightCycle r f := by
  obtain ⟨u, w, hlen, htw⟩ := h
  suffices ∀ n : ℕ, ∀ {x : α} (p : Sg.graph.Walk x x),
      p.length = n → 0 < p.length → Sg.IsTightWalk r f p → Sg.HasTightCycle r f from
    this w.length w rfl hlen htw
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x p hpn hplen htp
    cases p with
    | nil => simp at hplen
    | @cons _ y _ e h₁ q =>
      rw [isTightWalk_cons] at htp
      by_cases hq : q.support.Nodup
      · have hqpath : q.IsPath := (Graph.Walk.isPath_def q).mpr hq
        by_cases he : e ∈ q.edges
        · have hqeq : q = h₁.symm.toWalk := hqpath.eq_toWalk_of_isLink_mem_edges h₁.symm he
          have htvu : Sg.IsTightArc r f e y x := by
            rw [hqeq, Graph.IsLink.toWalk_eq_cons, isTightWalk_cons] at htp
            exact htp.2.1
          exact (not_isTightArc_both_dir hr2 htp.1 htvu).elim
        · exact ⟨x, .cons e h₁ q, (Graph.Walk.cons_isCycle_iff e h₁ q).mpr ⟨hqpath, he⟩,
            (isTightWalk_cons Sg r f e h₁ q).mpr htp⟩
      · obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ := exists_closed_subwalk_split q hq
        have hq₂tight : Sg.IsTightWalk r f q₂ :=
          ((isTightWalk_append Sg r f _ _).mp ((isTightWalk_append Sg r f _ _).mp htp.2).2).1
        have hq₂lt : q₂.length < n := by
          rw [← hpn, Graph.Walk.length_cons, Graph.Walk.length_append, Graph.Walk.length_append]
          omega
        exact ih q₂.length hq₂lt q₂ rfl hq₂pos hq₂tight

/-- **Sharpness at `r = 2`**: a signed forest contains no cycles in `Sg.graph` and therefore admits
no tight cycle for any `r` and any map `f : α → AddCircle r`, even when `Sg.circChromaticNum = 2`.
-/
theorem not_hasTightCycle_of_isForest (Sg : SignedGraph α β) (hF : Sg.graph.IsForest) (r : ℝ)
    (f : α → AddCircle r) : ¬ Sg.HasTightCycle r f := by
  rintro ⟨u, c, hc, -⟩
  exact Graph.isForest_def.mp hF c hc

end TightDefinitions

/-! ### 3. Tight-Cycle Characterization for `2 < r` and Rationality -/

section TightCharacterization

variable {α : Type u} {β : Type v}

private noncomputable def posOrOne (x : ℝ) : ℝ :=
  if 0 < x then x else 1

private theorem posOrOne_pos (x : ℝ) : 0 < posOrOne x := by
  dsimp only [posOrOne]; split_ifs with h
  · exact h
  · norm_num

private theorem le_of_le_posOrOne {x y : ℝ} (hx : 0 < x) (hyx : y ≤ posOrOne x) : y ≤ x := by
  simpa [posOrOne, hx] using hyx

private theorem exists_potential_of_not_hasTightCycle (Sg : SignedGraph α β) [Finite V(Sg.graph)]
    {r : ℝ} (hr2 : 2 < r) (f : α → AddCircle r) (hnot : ¬ Sg.HasTightCycle r f) :
    ∃ h : α → ℕ, (∀ v : α, h v ≤ Nat.card V(Sg.graph)) ∧
      ∀ ⦃e : β⦄ ⦃u v : α⦄, Sg.IsTightArc r f e u v → h u + 1 ≤ h v := by
  classical
  have hno_closed :
      ∀ (u : α) (w : Sg.graph.Walk u u), Sg.IsTightWalk r f w → w.length = 0 := by
    intro u w hw
    by_contra hpos
    exact hnot (Sg.hasTightCycle_of_exists_ne_nil_isTightWalk hr2 f
      ⟨u, w, Nat.pos_of_ne_zero hpos, hw⟩)
  have hnodup_tight :
      ∀ {u v : α} (w : Sg.graph.Walk u v), Sg.IsTightWalk r f w → w.support.Nodup := by
    intro u v w hw
    by_contra hnd
    obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ := exists_closed_subwalk_split w hnd
    have hq₂tight : Sg.IsTightWalk r f q₂ :=
      ((isTightWalk_append Sg r f _ _).mp ((isTightWalk_append Sg r f _ _).mp hw).2).1
    have h0 := hno_closed z q₂ hq₂tight
    omega
  let instFinV : Fintype V(Sg.graph) := Fintype.ofFinite V(Sg.graph)
  have hlen_le :
      ∀ {u v : α} (w : Sg.graph.Walk u v),
        Sg.IsTightWalk r f w → w.length ≤ Nat.card V(Sg.graph) := by
    intro u v w hw
    rcases Nat.eq_zero_or_pos w.length with h0 | hpos
    · omega
    · let emb : Fin w.support.length → V(Sg.graph) := fun i ↦
        ⟨w.support[i.1], w.support_subset_vertexSet_of_pos hpos _ (List.getElem_mem i.2)⟩
      have hemb_inj : Function.Injective emb := by
        intro i j hij
        have hval : w.support[i.1] = w.support[j.1] := congrArg Subtype.val hij
        have hij_fin : (⟨i.1, i.2⟩ : Fin w.support.length) = ⟨j.1, j.2⟩ :=
          (List.nodup_iff_injective_getElem.mp (hnodup_tight w hw)) hval
        exact Fin.ext (congrArg Fin.val hij_fin)
      have hcard := Fintype.card_le_of_injective emb hemb_inj
      rw [Fintype.card_fin, Graph.Walk.length_support, ← Nat.card_eq_fintype_card] at hcard
      omega
  let L : α → Set ℕ := fun v ↦
    {n : ℕ | ∃ (u : α) (w : Sg.graph.Walk u v), Sg.IsTightWalk r f w ∧ w.length = n}
  have hL0 : ∀ v : α, 0 ∈ L v := fun v ↦ ⟨v, .nil, trivial, Graph.Walk.length_nil⟩
  have hL_le : ∀ (v : α) (n : ℕ), n ∈ L v → n ≤ Nat.card V(Sg.graph) := by
    rintro v n ⟨u, w, hw, rfl⟩; exact hlen_le w hw
  have hLbdd : ∀ v : α, BddAbove (L v) := fun v ↦ ⟨Nat.card V(Sg.graph), hL_le v⟩
  refine ⟨fun v ↦ sSup (L v), fun v ↦ csSup_le ⟨0, hL0 v⟩ (hL_le v), ?_⟩
  intro e u v ht
  obtain ⟨u₀, w, hw, hwl⟩ := Nat.sSup_mem ⟨0, hL0 u⟩ (hLbdd u)
  let w' : Sg.graph.Walk u₀ v := w.append ht.1.toWalk
  have htw' : Sg.IsTightWalk r f w' := by
    rw [isTightWalk_append]
    refine ⟨hw, ?_⟩
    rw [Graph.IsLink.toWalk_eq_cons]
    exact ⟨ht, trivial⟩
  exact le_csSup (hLbdd v) ⟨u₀, w', htw', by simp [w', hwl]⟩

/-- If `2 < r` and `f : α → AddCircle r` is a circular `r`-coloring of a finite-vertex
signed multigraph `Sg` with no tight cycle, then `Sg.circChromaticNum < r`. -/
theorem circChromaticNum_lt_of_not_hasTightCycle (Sg : SignedGraph α β) [Finite V(Sg.graph)]
    {r : ℝ} (hr2 : 2 < r) {f : α → AddCircle r}
    (hf : Sg.IsCircularColoring r f) (hnot : ¬ Sg.HasTightCycle r f) :
    Sg.circChromaticNum < r := by
  classical
  have hr0 : 0 < r := by linarith
  obtain ⟨h, hh_le, hh_step⟩ := exists_potential_of_not_hasTightCycle Sg hr2 f hnot
  let M : ℝ := (Nat.card V(Sg.graph) : ℝ) + 1
  have hM0 : 0 < M := by
    have : (0 : ℝ) ≤ Nat.card V(Sg.graph) := Nat.cast_nonneg _
    linarith
  let tVal : V(Sg.graph) × V(Sg.graph) → ℝ := fun p ↦
    AddCircle.repIco r hr0 (f p.2.1 - f p.1.1)
  let slack : V(Sg.graph) × V(Sg.graph) → ℝ := fun p ↦
    min (posOrOne (tVal p - 1))
      (min (posOrOne (r - 1 - tVal p))
        (min (posOrOne (r / 2 - 1 - tVal p))
          (min (posOrOne (tVal p - (r / 2 + 1))) (posOrOne (r - tVal p)))))
  have hslack_pos : ∀ p, 0 < slack p := fun p ↦
    lt_min (posOrOne_pos _) (lt_min (posOrOne_pos _)
      (lt_min (posOrOne_pos _) (lt_min (posOrOne_pos _) (posOrOne_pos _))))
  let instFinV : Fintype V(Sg.graph) := Fintype.ofFinite V(Sg.graph)
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ (r - 2) / 2 ∧
      ∀ p : V(Sg.graph) × V(Sg.graph), δ ≤ slack p := by
    by_cases hne : (Finset.univ : Finset (V(Sg.graph) × V(Sg.graph))).Nonempty
    · refine ⟨min ((r - 2) / 2) (Finset.univ.inf' hne slack), ?_, min_le_left _ _, ?_⟩
      · refine lt_min (by linarith) ?_
        rw [Finset.lt_inf'_iff]; exact fun p _ ↦ hslack_pos p
      · intro p; exact (min_le_right _ _).trans (Finset.inf'_le slack (Finset.mem_univ p))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨(r - 2) / 2, by linarith, le_rfl, fun p ↦ ?_⟩
      have hp := Finset.mem_univ p; rw [hne] at hp; exact absurd hp (Finset.notMem_empty p)
  obtain ⟨δ, hδ0, hδ_half, hδ_slack⟩ := hδ_ex
  let ε : ℝ := δ / (2 * M)
  have hε0 : 0 < ε := div_pos hδ0 (by linarith)
  have hεM_lt : ε * M < δ := by
    have heq : ε * M = δ / 2 := by dsimp only [ε]; field_simp [hM0.ne']
    linarith
  let f' : α → AddCircle r := fun x ↦ f x + ((ε * (h x : ℝ) : ℝ) : AddCircle r)
  have hstrict : ∀ ⦃e : β⦄ ⦃u v : α⦄, Sg.graph.IsLink e u v →
      (Sg.sign e = .pos → 1 < dist (f' u) (f' v)) ∧
        (Sg.sign e = .neg → 1 < dist (f' u) (AddCircle.antipode r (f' v))) := by
    intro e u v hxy
    let a : V(Sg.graph) := ⟨u, hxy.left_mem⟩
    let b : V(Sg.graph) := ⟨v, hxy.right_mem⟩
    set t : ℝ := tVal (a, b)
    have ht0 : 0 ≤ t := AddCircle.repIco_nonneg r hr0 _
    have htr : t < r := AddCircle.repIco_lt r hr0 _
    have ht_coe : (t : AddCircle r) = f v - f u := AddCircle.coe_repIco r hr0 (f v - f u)
    let Δ : ℝ := ε * ((h v : ℝ) - (h u : ℝ))
    have hΔ_abs : |Δ| < δ := by
      have hhu : (0 : ℝ) ≤ h u ∧ (h u : ℝ) ≤ M := ⟨Nat.cast_nonneg _, by
        have : (h u : ℝ) ≤ Nat.card V(Sg.graph) := by exact_mod_cast hh_le u
        linarith⟩
      have hhv : (0 : ℝ) ≤ h v ∧ (h v : ℝ) ≤ M := ⟨Nat.cast_nonneg _, by
        have : (h v : ℝ) ≤ Nat.card V(Sg.graph) := by exact_mod_cast hh_le v
        linarith⟩
      have hdiff_abs : |(h v : ℝ) - (h u : ℝ)| ≤ M := by
        rw [abs_le]; constructor <;> linarith
      have hmul : |Δ| ≤ ε * M := by
        dsimp only [Δ]; rw [abs_mul, abs_of_pos hε0]
        exact mul_le_mul_of_nonneg_left hdiff_abs hε0.le
      linarith
    have hf'_diff : f' v - f' u = ((t + Δ : ℝ) : AddCircle r) := by
      dsimp only [f', Δ]; rw [AddCircle.coe_add, ht_coe]
      have hsub : ((ε * (h v : ℝ) : ℝ) : AddCircle r) - ((ε * (h u : ℝ) : ℝ) : AddCircle r) =
          ((ε * ((h v : ℝ) - (h u : ℝ)) : ℝ) : AddCircle r) := by
        rw [← AddCircle.coe_sub]; congr 1; ring
      rw [← hsub]; abel
    have hslack_ab := hδ_slack (a, b)
    dsimp only [slack] at hslack_ab
    have hs1 : posOrOne (t - 1) ≥ δ := le_trans hslack_ab (min_le_left _ _)
    have hs2 : posOrOne (r - 1 - t) ≥ δ :=
      le_trans hslack_ab ((min_le_right _ _).trans (min_le_left _ _))
    have hs3 : posOrOne (r / 2 - 1 - t) ≥ δ :=
      le_trans hslack_ab ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hs4 : posOrOne (t - (r / 2 + 1)) ≥ δ :=
      le_trans hslack_ab ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hs5 : posOrOne (r - t) ≥ δ :=
      le_trans hslack_ab ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hΔ_bounds : -δ < Δ ∧ Δ < δ := abs_lt.mp hΔ_abs
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · have hd1 : 1 ≤ dist (f u) (f v) := (hf.2 hxy).1 hpos
      rw [dist_comm, dist_eq_norm, ← ht_coe,
        AddCircle.norm_coe_eq_min_of_abs_le hr0 (by rw [abs_of_nonneg ht0]; linarith),
        abs_of_nonneg ht0, le_min_iff] at hd1
      have ht_lo : 1 ≤ t := hd1.1
      have ht_hi : t ≤ r - 1 := by linarith [hd1.2]
      have htd_bounds : 1 < t + Δ ∧ t + Δ < r - 1 := by
        rcases eq_or_lt_of_le ht_lo with hteq | ht1
        · have htight : Sg.IsTightArc r f e u v :=
            ⟨hxy, Or.inl ⟨hpos, by rw [← ht_coe, ← hteq]⟩⟩
          have hstep : (h u : ℝ) + 1 ≤ h v := by exact_mod_cast hh_step htight
          have hΔ_ge : ε ≤ Δ := by dsimp only [Δ]; nlinarith
          exact ⟨by linarith, by linarith⟩
        · rcases eq_or_lt_of_le ht_hi with htr1 | htr1
          · have hfu_fv : f u - f v = ((1 : ℝ) : AddCircle r) := by
              have hneg_coe : f u - f v = -(f v - f u) := by abel
              rw [hneg_coe, ← ht_coe, htr1, ← AddCircle.coe_neg]
              have hper : (-(r - 1) : ℝ) + r = 1 := by ring
              rw [← AddCircle.coe_add_period r (-(r - 1)), hper]
            have htight : Sg.IsTightArc r f e v u := ⟨hxy.symm, Or.inl ⟨hpos, hfu_fv⟩⟩
            have hstep : (h v : ℝ) + 1 ≤ h u := by exact_mod_cast hh_step htight
            have hΔ_le : Δ ≤ -ε := by dsimp only [Δ]; nlinarith
            exact ⟨by linarith, by linarith⟩
          · have hg1 : δ ≤ t - 1 := le_of_le_posOrOne (by linarith) hs1
            have hg2 : δ ≤ r - 1 - t := le_of_le_posOrOne (by linarith) hs2
            exact ⟨by linarith, by linarith⟩
      rw [dist_comm, dist_eq_norm, hf'_diff,
        AddCircle.norm_coe_eq_min_of_abs_le hr0
          (by rw [abs_of_pos (by linarith)]; linarith),
        abs_of_pos (by linarith), lt_min_iff]
      exact ⟨htd_bounds.1, by linarith [htd_bounds.2]⟩
    · have hd1 : 1 ≤ dist (f u) (AddCircle.antipode r (f v)) := (hf.2 hxy).2 hneg
      rw [AddCircle.dist_antipode_right hr0, dist_comm, dist_eq_norm, ← ht_coe,
        AddCircle.norm_coe_eq_min_of_abs_le hr0 (by rw [abs_of_nonneg ht0]; linarith),
        abs_of_nonneg ht0] at hd1
      have hmin_le : min t (r - t) ≤ r / 2 - 1 := by linarith
      rw [dist_comm, AddCircle.dist_antipode_left hr0, dist_eq_norm, hf'_diff]
      rcases min_le_iff.mp hmin_le with hlow | hhigh
      · have htd_lt : |t + Δ| < r / 2 - 1 := by
          rcases eq_or_lt_of_le hlow with hteq | htlt
          · have hfu_fv : f u - f v = ((r / 2 + 1 : ℝ) : AddCircle r) := by
              have hneg_coe : f u - f v = -(f v - f u) := by abel
              rw [hneg_coe, ← ht_coe, hteq, ← AddCircle.coe_neg]
              have hper : (-(r / 2 - 1) : ℝ) + r = r / 2 + 1 := by ring
              rw [← AddCircle.coe_add_period r (-(r / 2 - 1)), hper]
            have htight : Sg.IsTightArc r f e v u := ⟨hxy.symm, Or.inr ⟨hneg, hfu_fv⟩⟩
            have hstep : (h v : ℝ) + 1 ≤ h u := by exact_mod_cast hh_step htight
            have hΔ_le : Δ ≤ -ε := by dsimp only [Δ]; nlinarith
            rw [abs_lt]; constructor <;> linarith
          · have hg3 : δ ≤ r / 2 - 1 - t := le_of_le_posOrOne (by linarith) hs3
            rw [abs_lt]; constructor <;> linarith
        have hnorm_le : ‖((t + Δ : ℝ) : AddCircle r)‖ ≤ |t + Δ| :=
          AddCircle.norm_coe_le_abs r (t + Δ)
        linarith
      · have ht_lo : r / 2 + 1 ≤ t := by linarith
        have htd_bounds : r / 2 + 1 < t + Δ ∧ t + Δ < r := by
          rcases eq_or_lt_of_le ht_lo with hteq | htgt
          · have htight : Sg.IsTightArc r f e u v :=
              ⟨hxy, Or.inr ⟨hneg, by rw [← ht_coe, hteq]⟩⟩
            have hstep : (h u : ℝ) + 1 ≤ h v := by exact_mod_cast hh_step htight
            have hΔ_ge : ε ≤ Δ := by dsimp only [Δ]; nlinarith
            exact ⟨by linarith, by linarith⟩
          · have hg4 : δ ≤ t - (r / 2 + 1) := le_of_le_posOrOne (by linarith) hs4
            have hg5 : δ ≤ r - t := le_of_le_posOrOne (by linarith) hs5
            exact ⟨by linarith, by linarith⟩
        rw [AddCircle.norm_coe_eq_min_of_abs_le hr0
          (by rw [abs_of_pos (by linarith)]; linarith),
          abs_of_pos (by linarith)]
        have hmin_le' : min (t + Δ) (r - (t + Δ)) ≤ r - (t + Δ) := min_le_right _ _
        linarith [htd_bounds.1]
  let pairGap : V(Sg.graph) × V(Sg.graph) → ℝ := fun p ↦
    min (posOrOne (dist (f' p.1.1) (f' p.2.1) - 1) + 1)
      (posOrOne (dist (f' p.1.1) (AddCircle.antipode r (f' p.2.1)) - 1) + 1)
  have hpairGap_gt : ∀ p, 1 < pairGap p := fun p ↦
    lt_min (by linarith [posOrOne_pos (dist (f' p.1.1) (f' p.2.1) - 1)])
      (by linarith [posOrOne_pos (dist (f' p.1.1) (AddCircle.antipode r (f' p.2.1)) - 1)])
  have hm₀_ex : ∃ m₀ : ℝ, 1 < m₀ ∧
      ∀ ⦃e : β⦄ ⦃u v : α⦄, Sg.graph.IsLink e u v →
        (Sg.sign e = .pos → m₀ ≤ dist (f' u) (f' v)) ∧
          (Sg.sign e = .neg → m₀ ≤ dist (f' u) (AddCircle.antipode r (f' v))) := by
    by_cases hne : (Finset.univ : Finset (V(Sg.graph) × V(Sg.graph))).Nonempty
    · refine ⟨Finset.univ.inf' hne pairGap, ?_, fun e u v hxy ↦ ?_⟩
      · rw [Finset.lt_inf'_iff]; exact fun p _ ↦ hpairGap_gt p
      · let p : V(Sg.graph) × V(Sg.graph) := (⟨u, hxy.left_mem⟩, ⟨v, hxy.right_mem⟩)
        have hle_p : Finset.univ.inf' hne pairGap ≤ pairGap p :=
          Finset.inf'_le pairGap (Finset.mem_univ p)
        refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
        · have hd := (hstrict hxy).1 hpos
          have hp1 : posOrOne (dist (f' u) (f' v) - 1) = dist (f' u) (f' v) - 1 := by
            simp [posOrOne, sub_pos.mpr hd]
          have hle1 : pairGap p ≤ dist (f' u) (f' v) := by
            dsimp only [pairGap, p]
            calc
              min (posOrOne (dist (f' u) (f' v) - 1) + 1) _
                ≤ posOrOne (dist (f' u) (f' v) - 1) + 1 := min_le_left _ _
              _ = dist (f' u) (f' v) := by rw [hp1]; ring
          exact hle_p.trans hle1
        · have hd := (hstrict hxy).2 hneg
          have hp2 : posOrOne (dist (f' u) (AddCircle.antipode r (f' v)) - 1) =
              dist (f' u) (AddCircle.antipode r (f' v)) - 1 := by
            simp [posOrOne, sub_pos.mpr hd]
          have hle2 : pairGap p ≤ dist (f' u) (AddCircle.antipode r (f' v)) := by
            dsimp only [pairGap, p]
            calc
              min _ (posOrOne (dist (f' u) (AddCircle.antipode r (f' v)) - 1) + 1)
                ≤ posOrOne (dist (f' u) (AddCircle.antipode r (f' v)) - 1) + 1 := min_le_right _ _
              _ = dist (f' u) (AddCircle.antipode r (f' v)) := by rw [hp2]; ring
          exact hle_p.trans hle2
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨2, by norm_num, fun e u v hxy ↦ ?_⟩
      have hp :=
        Finset.mem_univ ((⟨u, hxy.left_mem⟩, ⟨v, hxy.right_mem⟩) : V(Sg.graph) × V(Sg.graph))
      rw [hne] at hp; exact absurd hp (Finset.notMem_empty _)
  obtain ⟨m₀, hm₀1, hm₀_link⟩ := hm₀_ex
  let m : ℝ := min m₀ (r / 2)
  have hm1 : 1 < m := lt_min hm₀1 (by linarith)
  have hm0 : 0 < m := by linarith
  have hm_le_m₀ : m ≤ m₀ := min_le_left _ _
  have hm_le_half : m ≤ r / 2 := min_le_right _ _
  let r' : ℝ := r / m
  have hr'2 : 2 ≤ r' := by rw [le_div_iff₀ hm0]; linarith
  have hr'0 : 0 < r' := by linarith
  have hr'_lt : r' < r := (div_lt_iff₀ hm0).mpr (by nlinarith)
  let g : α → AddCircle r' := fun x ↦ AddCircle.scale r r' hr0 hr'0 (f' x)
  have hg : Sg.IsCircularColoring r' g := by
    refine ⟨hr'2, fun e u v hxy ↦ ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩⟩
    · dsimp only [g]; rw [AddCircle.dist_scale hr0 hr'0]
      have hratio : r' / r = 1 / m := by dsimp only [r']; field_simp [hr0.ne', hm0.ne']
      rw [hratio, one_div_mul_eq_div, le_div_iff₀ hm0, one_mul]
      exact hm_le_m₀.trans ((hm₀_link hxy).1 hpos)
    · dsimp only [g]; rw [← AddCircle.scale_antipode r r' hr0 hr'0, AddCircle.dist_scale hr0 hr'0]
      have hratio : r' / r = 1 / m := by dsimp only [r']; field_simp [hr0.ne', hm0.ne']
      rw [hratio, one_div_mul_eq_div, le_div_iff₀ hm0, one_mul]
      exact hm_le_m₀.trans ((hm₀_link hxy).2 hneg)
  exact (Sg.circChromaticNum_le_of_hasCircularColoring ⟨g, hg⟩).trans_lt hr'_lt

/-- **Tight-cycle characterization**: for a finite-vertex loopless signed multigraph `Sg` and
`2 < r`, `Sg.circChromaticNum = r` if and only if `Sg` admits a circular `r`-coloring and every
circular `r`-coloring of `Sg` has a tight cycle. -/
theorem circChromaticNum_eq_iff_forall_hasTightCycle (Sg : SignedGraph α β) [Finite V(Sg.graph)]
    [Sg.graph.Loopless] {r : ℝ} (hr2 : 2 < r) :
    Sg.circChromaticNum = r ↔
      Sg.HasCircularColoring r ∧
        ∀ f : α → AddCircle r, Sg.IsCircularColoring r f → Sg.HasTightCycle r f := by
  constructor
  · rintro rfl
    refine ⟨Sg.hasCircularColoring_circChromaticNum, fun f hf ↦ ?_⟩
    by_contra hnot
    exact (Sg.circChromaticNum_lt_of_not_hasTightCycle hr2 hf hnot).false
  · rintro ⟨hr, hall⟩
    refine le_antisymm (Sg.circChromaticNum_le_of_hasCircularColoring hr) ?_
    by_contra hlt
    push Not at hlt
    set rStar : ℝ := Sg.circChromaticNum
    obtain ⟨f₀, hf₀⟩ := Sg.exists_isCircularColoring_circChromaticNum
    have hf₀' : Sg.IsCircularColoring rStar f₀ := hf₀
    have hrStar2 : 2 ≤ rStar := hf₀'.1
    have hrStar0 : 0 < rStar := by linarith
    have hr0 : 0 < r := by linarith
    have hgt1 : 1 < r / rStar := (one_lt_div hrStar0).mpr hlt
    let f₁ : α → AddCircle r := fun x ↦ AddCircle.scale rStar r hrStar0 hr0 (f₀ x)
    have hf₁ : Sg.IsCircularColoring r f₁ := hf₀'.scale hlt.le
    obtain ⟨u, c, hc, htc⟩ := hall f₁ hf₁
    have hpos_len : 0 < c.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
    cases c with
    | nil => simp at hpos_len
    | @cons _ v _ e hxy _ =>
      rw [isTightWalk_cons] at htc
      rcases htc.1.2 with ⟨hpos, hd⟩ | ⟨hneg, hd⟩
      · have hdist1 : dist (f₁ u) (f₁ v) = 1 := by
          rw [dist_comm, dist_eq_norm, hd,
            AddCircle.norm_coe_eq_min_of_abs_le hr0 (by rw [abs_of_pos zero_lt_one]; linarith),
            abs_of_pos zero_lt_one, min_eq_left (by linarith)]
        have hdist_gt : 1 < dist (f₁ u) (f₁ v) := by
          dsimp only [f₁]; rw [AddCircle.dist_scale hrStar0 hr0]
          have h1 : 1 ≤ dist (f₀ u) (f₀ v) := (hf₀'.2 hxy).1 hpos
          nlinarith
        linarith
      · have hdist1 : dist (f₁ u) (AddCircle.antipode r (f₁ v)) = 1 := by
          rw [AddCircle.dist_antipode_right hr0, dist_comm, dist_eq_norm, hd,
            AddCircle.norm_coe_eq_min_of_abs_le hr0
              (by rw [abs_of_pos (by linarith)]; linarith),
            abs_of_pos (by linarith), min_eq_right (by linarith)]
          ring
        have hdist_gt : 1 < dist (f₁ u) (AddCircle.antipode r (f₁ v)) := by
          dsimp only [f₁]
          rw [← AddCircle.scale_antipode rStar r hrStar0 hr0, AddCircle.dist_scale hrStar0 hr0]
          have h1 : 1 ≤ dist (f₀ u) (AddCircle.antipode rStar (f₀ v)) := (hf₀'.2 hxy).2 hneg
          nlinarith
        linarith

/-- **Rationality**: the circular chromatic number of any finite-vertex loopless signed
multigraph is rational. -/
theorem exists_ratCast_eq_circChromaticNum (Sg : SignedGraph α β) [Finite V(Sg.graph)]
    [Sg.graph.Loopless] : ∃ q : ℚ, (q : ℝ) = Sg.circChromaticNum := by
  have hcol : Sg.IsCircularColorable := Sg.isCircularColorable_of_finite_loopless
  set r : ℝ := Sg.circChromaticNum
  have hr2 : 2 ≤ r := Sg.two_le_circChromaticNum hcol
  rcases eq_or_lt_of_le hr2 with hr_eq | hr_gt
  · exact ⟨2, by push_cast; exact hr_eq⟩
  · obtain ⟨f, hf⟩ := Sg.exists_isCircularColoring_circChromaticNum
    obtain ⟨u, c, hc, htc⟩ :=
      ((Sg.circChromaticNum_eq_iff_forall_hasTightCycle hr_gt).mp rfl).2 f hf
    have hsub := htc.sub_eq_coe
    rw [sub_self, eq_comm, AddCircle.coe_eq_zero_iff] at hsub
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
    rw [zsmul_eq_mul] at hm
    set L : ℕ := c.length
    set k : ℕ := c.edges.countP (fun e ↦ decide (Sg.sign e = .neg))
    have hL_pos : 0 < L :=
      Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
    have hlin : ((2 * m - (k : ℤ) : ℤ) : ℝ) * r = ((2 * (L : ℤ) : ℤ) : ℝ) := by
      push_cast at hm ⊢; linarith
    have hnum_ne : ((2 * (L : ℤ) : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : (2 * (L : ℤ) : ℤ) ≠ 0)
    have hden_ne : ((2 * m - (k : ℤ) : ℤ) : ℝ) ≠ 0 :=
      left_ne_zero_of_mul (hlin.symm ▸ hnum_ne)
    refine ⟨(2 * (L : ℤ) : ℚ) / (2 * m - (k : ℤ) : ℚ), ?_⟩
    push_cast at hlin hnum_ne hden_ne ⊢; rw [div_eq_iff hden_ne]; linarith

end TightCharacterization

end SignedGraph

/-! ### 4. Exact Circular Chromatic Numbers of Signed Cycles and Signed Forests -/

namespace Graph

section ForestColoring

variable {α : Type u} {β : Type v}

private theorem even_length_of_isForest {G : Graph α β} (hF : G.IsForest) :
    ∀ n : ℕ, ∀ {u : α} (w : G.Walk u u), w.length = n → Even w.length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u w hlen
    cases w with
    | nil => simp
    | @cons _ y _ e h₁ q =>
      by_cases hq : q.support.Nodup
      · have hqpath : q.IsPath := (Graph.Walk.isPath_def q).mpr hq
        by_cases he : e ∈ q.edges
        · rw [hqpath.eq_toWalk_of_isLink_mem_edges h₁.symm he]; simp
        · exact (Graph.isForest_def.mp hF (.cons e h₁ q)
            ((Graph.Walk.cons_isCycle_iff e h₁ q).mpr ⟨hqpath, he⟩)).elim
      · obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ :=
          SignedGraph.exists_closed_subwalk_split q hq
        let w' : G.Walk u u := .cons e h₁ (q₁.append q₃)
        have hw'lt : w'.length < n := by
          rw [← hlen]; simp only [w', Graph.Walk.length_cons, Graph.Walk.length_append]; omega
        have hq₂lt : q₂.length < n := by
          rw [← hlen]; simp only [Graph.Walk.length_cons, Graph.Walk.length_append]; omega
        have hw' : Even w'.length := ih w'.length hw'lt w' rfl
        have hq₂ : Even q₂.length := ih q₂.length hq₂lt q₂ rfl
        have heq_len : (Graph.Walk.cons e h₁ (q₁.append (q₂.append q₃))).length =
            w'.length + q₂.length := by
          simp only [w', Graph.Walk.length_cons, Graph.Walk.length_append]; omega
        rw [heq_len]; exact hw'.add hq₂

/-- Every forest multigraph admits a circular `2`-coloring. -/
theorem hasCircularColoring_two_of_isForest (G : Graph α β) (hF : G.IsForest) :
    G.HasCircularColoring 2 := by
  classical
  let s : Setoid V(G) := ⟨fun x y ↦ G.Reachable x.1 y.1, G.reachable_is_equivalence⟩
  let r : V(G) → V(G) := fun x ↦ Quotient.out (Quotient.mk s x)
  have hr_reach : ∀ x : V(G), G.Reachable x.1 (r x).1 := fun x ↦
    (Quotient.exact (Quotient.out_eq (Quotient.mk s x))).symm
  have hr_eq : ∀ {x y : V(G)}, G.Reachable x.1 y.1 → r x = r y := fun hxy ↦
    congrArg Quotient.out (Quotient.sound hxy)
  let p : ∀ x : V(G), G.Walk x.1 (r x).1 := fun x ↦ (hr_reach x).exists_isPath.choose
  let f : α → AddCircle (2 : ℝ) := fun x ↦
    if hx : x ∈ V(G) then (((p ⟨x, hx⟩).length : ℝ) : AddCircle (2 : ℝ)) else 0
  refine ⟨f, le_rfl, fun e x y hxy ↦ ?_⟩
  have hx : x ∈ V(G) := hxy.left_mem
  have hy : y ∈ V(G) := hxy.right_mem
  have hreq : r ⟨x, hx⟩ = r ⟨y, hy⟩ := hr_eq hxy.reachable
  let w : G.Walk x x :=
    (Graph.Walk.cons e hxy (p ⟨y, hy⟩)).append
      ((p ⟨x, hx⟩).copy rfl (congrArg Subtype.val hreq)).reverse
  have heven : Even w.length := even_length_of_isForest hF w.length w rfl
  have hwlen : w.length = 1 + (p ⟨y, hy⟩).length + (p ⟨x, hx⟩).length := by
    simp only [w, Graph.Walk.length_append, Graph.Walk.length_cons, Graph.Walk.length_reverse,
      Graph.Walk.length_copy]
    omega
  rw [hwlen] at heven
  obtain ⟨m, hm⟩ := heven
  have hdiff_coe : f y - f x = ((1 : ℝ) : AddCircle (2 : ℝ)) := by
    simp only [f, hx, hy, dite_true]
    rw [← sub_eq_zero, ← AddCircle.coe_sub, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨(m : ℤ) - ((p ⟨x, hx⟩).length : ℤ) - 1, ?_⟩
    rw [zsmul_eq_mul]
    have hm_real : (1 : ℝ) + ((p ⟨y, hy⟩).length : ℝ) + ((p ⟨x, hx⟩).length : ℝ) =
        (m : ℝ) + (m : ℝ) := by exact_mod_cast hm
    push_cast; linarith
  rw [dist_comm, dist_eq_norm, hdiff_coe]
  simpa using (AddCircle.norm_half_period_eq (p := (2 : ℝ))).ge

/-- Every forest multigraph has circular chromatic number `2`. -/
theorem circChromaticNum_of_isForest (G : Graph α β) (hF : G.IsForest) :
    G.circChromaticNum = 2 :=
  le_antisymm
    (G.circChromaticNum_le_of_hasCircularColoring (G.hasCircularColoring_two_of_isForest hF))
    (G.two_le_circChromaticNum ⟨2, G.hasCircularColoring_two_of_isForest hF⟩)

end ForestColoring

end Graph

namespace SignedGraph

section CyclesAndForests

universe u₁ v₁

/-- Every signed forest has circular chromatic number `2`. -/
theorem circChromaticNum_of_isForest {α : Type u₁} {β : Type v₁} (Sg : SignedGraph α β)
    (hF : Sg.graph.IsForest) : Sg.circChromaticNum = 2 :=
  (Sg.isBalanced_of_isForest hF).circChromaticNum_eq_graph.trans
    (Sg.graph.circChromaticNum_of_isForest hF)

private theorem cycleGraph_isLink_iff {n : ℕ} (e : Sym2 (Fin n)) (u v : Fin n) :
    (Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).IsLink e u v ↔
      e = s(u, v) ∧ u ≠ v ∧ ((u - v).val = 1 ∨ (v - u).val = 1) := by
  rw [Graph.ofSimpleGraph_isLink]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, _, h2⟩ ↦ ?_⟩
  · subst h1; rw [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj'] at h2
    refine ⟨rfl, ?_, h2⟩
    intro h; subst h; rw [Fin.sub_val_of_le le_rfl] at h2; omega
  · subst h1; rw [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj']
    exact ⟨rfl, h2⟩

private theorem cycleStep_cases {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (hab : (b - a).val = 1) :
    (b.1 = a.1 + 1 ∧ s(a, b) ≠ s(⟨n - 1, by omega⟩, (⟨0, by omega⟩ : Fin n))) ∨
      (a = ⟨n - 1, by omega⟩ ∧ b = ⟨0, by omega⟩) := by
  by_cases hlt : a.1 < b.1
  · have hb1 : b.1 = a.1 + 1 := by
      rw [Fin.sub_val_of_le (Fin.le_of_lt hlt)] at hab; omega
    refine Or.inl ⟨hb1, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, hb⟩
    · have : b.1 = 0 := congrArg Fin.val hb; omega
    · have : a.1 = 0 := congrArg Fin.val ha; have : b.1 = n - 1 := congrArg Fin.val hb; omega
  · have ha_last : a.1 = n - 1 ∧ b.1 = 0 := by
      have hle : b ≤ a := Fin.le_iff_val_le_val.mpr (by omega)
      rcases eq_or_lt_of_le hle with hab_eq | hlt'
      · rw [hab_eq, Fin.sub_val_of_le le_rfl] at hab; omega
      · rw [Fin.coe_sub_iff_lt.mpr hlt'] at hab; omega
    exact Or.inr ⟨Fin.ext ha_last.1, Fin.ext ha_last.2⟩

private theorem coe_sum_range (r : ℝ) (d : ℕ → ℝ) (m : ℕ) :
    ((∑ i ∈ Finset.range m, d i : ℝ) : AddCircle r) =
      ∑ i ∈ Finset.range m, (d i : AddCircle r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, AddCircle.coe_add, ih]

/-- For `1 ≤ k`, the all-positive odd cycle `C_{2k+1}` has circular chromatic number
`(2 * k + 1) / k`. -/
theorem circChromaticNum_allPos_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    (allPos (Graph.ofSimpleGraph (SimpleGraph.cycleGraph (2 * k + 1)))).circChromaticNum =
      (2 * k + 1 : ℝ) / k := by
  rw [circChromaticNum_allPos, SimpleGraph.circChromaticNum_ofSimpleGraph]
  have hk0 : 0 < k := by omega
  let n : ℕ := 2 * k + 1
  have hn3 : 3 ≤ n := by omega
  have hk_pos_real : (0 : ℝ) < k := by exact_mod_cast hk0
  let r₀ : ℝ := (n : ℝ) / k
  have hr₀2 : 2 < r₀ := by
    dsimp only [r₀, n]; rw [lt_div_iff₀ hk_pos_real]
    have : (2 : ℝ) * k < (2 * k + 1 : ℕ) := by push_cast; linarith
    linarith
  have hr₀0 : 0 < r₀ := by linarith
  have hupper : (SimpleGraph.cycleGraph n).HasCircularColoring r₀ := by
    let f : Fin n → AddCircle r₀ := fun i ↦ (((i : ℕ) : ℝ) : AddCircle r₀)
    refine ⟨f, hr₀2.le, fun u v huv ↦ ?_⟩
    rw [SimpleGraph.cycleGraph_adj'] at huv
    have hstep : ∀ a b : Fin n, (b - a).val = 1 → 1 ≤ dist (f a) (f b) := by
      intro a b hab
      have hdiff : f b - f a = ((1 : ℝ) : AddCircle r₀) := by
        dsimp only [f]
        rw [← sub_eq_zero, ← AddCircle.coe_sub, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
        rcases cycleStep_cases hn3 hab with ⟨hb1, _⟩ | ⟨ha_eq, hb_eq⟩
        · exact ⟨0, by simp [hb1]⟩
        · refine ⟨-(k : ℤ), ?_⟩
          rw [zsmul_eq_mul, ha_eq, hb_eq]
          have hkr₀ : (k : ℝ) * r₀ = (n : ℝ) := by dsimp only [r₀]; field_simp [hk_pos_real.ne']
          have hna : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            have : (n - 1) + 1 = n := by omega
            have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
            linarith
          simp only [Nat.cast_zero, Int.cast_neg, Int.cast_natCast, neg_mul, hna, hkr₀]; ring
      rw [dist_comm, dist_eq_norm, hdiff,
        AddCircle.norm_coe_eq_min_of_abs_le hr₀0 (by rw [abs_of_pos zero_lt_one]; linarith),
        abs_of_pos zero_lt_one, min_eq_left (by linarith)]
    rcases huv with huv | huv
    · rw [dist_comm]; exact hstep v u huv
    · exact hstep u v huv
  have hupper' :
      (SimpleGraph.cycleGraph (2 * k + 1)).HasCircularColoring ((2 * k + 1 : ℝ) / k) := by
    dsimp only [r₀, n] at hupper; push_cast at hupper ⊢; exact hupper
  refine le_antisymm (SimpleGraph.circChromaticNum_le_of_hasCircularColoring hupper') ?_
  have hcol : (SimpleGraph.cycleGraph n).IsCircularColorable := ⟨r₀, hupper⟩
  refine SimpleGraph.le_circChromaticNum_of_forall_not_hasCircularColoring hcol ?_
  rintro r hlt ⟨f, hr2, hadj⟩
  have hr0 : 0 < r := by linarith
  let v : ℕ → Fin n := fun i ↦ ⟨i % n, Nat.mod_lt _ (by omega)⟩
  let d : ℕ → ℝ := fun i ↦ AddCircle.repIco r hr0 (f (v (i + 1)) - f (v i))
  have hadj_step : ∀ i : ℕ, (SimpleGraph.cycleGraph n).Adj (v i) (v (i + 1)) := by
    intro i; rw [SimpleGraph.cycleGraph_adj']; right
    have hv1 : v (i + 1) = v i + 1 := by ext; simp [v, Fin.val_add, Nat.add_mod]
    rw [hv1, add_sub_cancel_left]; simp [n, Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)]
  have hd_bounds : ∀ i : ℕ, 1 ≤ d i ∧ d i ≤ r - 1 := by
    intro i
    have hd0 : 0 ≤ d i := AddCircle.repIco_nonneg r hr0 _
    have hdr : d i < r := AddCircle.repIco_lt r hr0 _
    have hcoe : (d i : AddCircle r) = f (v (i + 1)) - f (v i) := AddCircle.coe_repIco r hr0 _
    have hdist : 1 ≤ dist (f (v i)) (f (v (i + 1))) := hadj (hadj_step i)
    rw [dist_comm, dist_eq_norm, ← hcoe,
      AddCircle.norm_coe_eq_min_of_abs_le hr0 (by rw [abs_of_nonneg hd0]; linarith),
      abs_of_nonneg hd0, le_min_iff] at hdist
    exact ⟨hdist.1, by linarith [hdist.2]⟩
  have hsum_coe : ((∑ i ∈ Finset.range n, d i : ℝ) : AddCircle r) = 0 := by
    rw [coe_sum_range]
    have hcoe_eq : ∀ i ∈ Finset.range n, (d i : AddCircle r) = f (v (i + 1)) - f (v i) :=
      fun i _ ↦ AddCircle.coe_repIco r hr0 _
    rw [Finset.sum_congr rfl hcoe_eq, Finset.sum_range_sub (fun i ↦ f (v i)) n]
    have hvn : v n = v 0 := by ext; simp [v]
    rw [hvn, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsum_coe
  obtain ⟨m, hm⟩ := hsum_coe
  rw [zsmul_eq_mul] at hm
  have hsum_lo : (n : ℝ) ≤ ∑ i ∈ Finset.range n, d i := by
    calc (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range n, d i := Finset.sum_le_sum fun i _ ↦ (hd_bounds i).1
  have hsum_hi : ∑ i ∈ Finset.range n, d i ≤ (n : ℝ) * (r - 1) := by
    calc ∑ i ∈ Finset.range n, d i ≤ ∑ _i ∈ Finset.range n, (r - 1) :=
          Finset.sum_le_sum fun i _ ↦ (hd_bounds i).2
      _ = (n : ℝ) * (r - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn_pos_real : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) * r := by linarith
    have : (0 : ℝ) < m := pos_of_mul_pos_left this hr0.le
    exact_mod_cast this
  by_cases hmk : m ≤ k
  · have hmk_real : (m : ℝ) ≤ k := by exact_mod_cast hmk
    have : (n : ℝ) ≤ (k : ℝ) * r := by nlinarith
    have hle : (2 * k + 1 : ℝ) / k ≤ r :=
      (div_le_iff₀ hk_pos_real).mpr (by dsimp only [n] at this; push_cast at this; linarith)
    linarith
  · have hmk1 : k + 1 ≤ m := by omega
    have hmk1_real : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hmk1
    have h1 : ((k + 1 : ℕ) : ℝ) * r ≤ (n : ℝ) * (r - 1) := by nlinarith
    have hn_cast : (n : ℝ) = 2 * (k : ℝ) + 1 := by dsimp only [n]; push_cast; ring
    have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hn_cast, hk1_cast] at h1
    have hle : (2 * k + 1 : ℝ) / k ≤ r := (div_le_iff₀ hk_pos_real).mpr (by linarith)
    linarith

private def cyclePrefixSign {n : ℕ} (Sg : SignedGraph (Fin n) (Sym2 (Fin n))) : ℕ → Graph.Sign
  | 0 => .pos
  | i + 1 =>
    if hn : 0 < n then
      cyclePrefixSign Sg i *
        Sg.sign s(⟨i % n, Nat.mod_lt _ hn⟩, ⟨(i + 1) % n, Nat.mod_lt _ hn⟩)
    else .pos

private theorem cyclePrefixSign_succ_of_lt {n : ℕ} (hn0 : 0 < n)
    (Sg : SignedGraph (Fin n) (Sym2 (Fin n))) {a b : Fin n} (hb1 : b.1 = a.1 + 1) :
    cyclePrefixSign Sg b.1 = cyclePrefixSign Sg a.1 * Sg.sign s(a, b) := by
  have ha_lt : a.1 < n := a.2
  have hb_lt : b.1 < n := b.2
  rw [hb1]; dsimp only [cyclePrefixSign]; split_ifs
  have ha_mod : (⟨a.1 % n, Nat.mod_lt _ hn0⟩ : Fin n) = a := by ext; exact Nat.mod_eq_of_lt ha_lt
  have hb_mod : (⟨(a.1 + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = b := by
    ext; rw [← hb1]; exact Nat.mod_eq_of_lt hb_lt
  rw [ha_mod, hb_mod]

private theorem cyclePrefixSign_last {n : ℕ} (hn : 3 ≤ n)
    (Sg : SignedGraph (Fin n) (Sym2 (Fin n))) :
    cyclePrefixSign Sg n =
      cyclePrefixSign Sg (n - 1) * Sg.sign s(⟨n - 1, by omega⟩, (⟨0, by omega⟩ : Fin n)) := by
  have hn0 : 0 < n := by omega
  have h1 : n - 1 < n := by omega
  have hn_eq : n = (n - 1) + 1 := by omega
  have hns : cyclePrefixSign Sg n = cyclePrefixSign Sg ((n - 1) + 1) :=
    congrArg (cyclePrefixSign Sg) hn_eq
  rw [hns]; dsimp only [cyclePrefixSign]; split_ifs
  have ha_mod : (⟨(n - 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨n - 1, h1⟩ := by
    ext; exact Nat.mod_eq_of_lt h1
  have hb_mod : (⟨((n - 1) + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = (⟨0, hn0⟩ : Fin n) := by
    ext; simp [← hn_eq]
  rw [ha_mod, hb_mod]

private theorem cycleGraph_switchingEquiv_of_not_isBalanced {n : ℕ} (hn : 3 ≤ n)
    (Sg : SignedGraph (Fin n) (Sym2 (Fin n)))
    (hG : Sg.graph = Graph.ofSimpleGraph (SimpleGraph.cycleGraph n))
    (hubal : ¬ Sg.IsBalanced) :
    Sg.SwitchingEquiv
      ⟨Graph.ofSimpleGraph (SimpleGraph.cycleGraph n),
        fun e ↦ if e = s(⟨n - 1, by omega⟩, (⟨0, by omega⟩ : Fin n)) then .neg else .pos⟩ := by
  classical
  have hn0 : 0 < n := by omega
  let X : Set (Fin n) := {v : Fin n | cyclePrefixSign Sg v.val = .neg}
  have hX_mem : ∀ v : Fin n,
      (if v ∈ X then Graph.Sign.neg else .pos) = cyclePrefixSign Sg v.1 := by
    intro v
    by_cases hv : v ∈ X
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h]; exact hv.symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
      have hne : cyclePrefixSign Sg v.1 ≠ .neg := hv
      cases hs : cyclePrefixSign Sg v.1 <;> simp_all
  have hprefix_allPos : cyclePrefixSign Sg n ≠ .pos := by
    intro hp
    apply hubal
    rw [Sg.isBalanced_iff_switchingEquiv_allPos]
    refine ⟨X, rfl, fun e he ↦ ?_⟩
    rw [hG] at he
    obtain ⟨u, v, hxy⟩ :=
      (Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).exists_isLink_of_mem_edgeSet he
    have hlink_sg : Sg.graph.IsLink e u v := hG ▸ hxy
    obtain ⟨rfl, _, hadj⟩ := (cycleGraph_isLink_iff e u v).mp hxy
    rw [sign_allPos, Sg.sign_switch_mul_of_isLink hlink_sg]
    have hstep : ∀ (a b : Fin n), (b - a).val = 1 →
        (if a ∈ X then Graph.Sign.neg else .pos) * Sg.sign s(a, b) *
          (if b ∈ X then Graph.Sign.neg else .pos) = .pos := by
      intro a b hab
      rw [hX_mem a, hX_mem b]
      rcases cycleStep_cases hn hab with ⟨hb1, _⟩ | ⟨ha_eq, hb_eq⟩
      · rw [cyclePrefixSign_succ_of_lt hn0 Sg hb1]
        have hre :
            cyclePrefixSign Sg a.1 * Sg.sign s(a, b) *
              (cyclePrefixSign Sg a.1 * Sg.sign s(a, b)) =
              (cyclePrefixSign Sg a.1 * cyclePrefixSign Sg a.1) *
                (Sg.sign s(a, b) * Sg.sign s(a, b)) := by ac_rfl
        rw [hre, Graph.Sign.mul_self_eq_pos, Graph.Sign.mul_self_eq_pos, Graph.Sign.mul_pos]
      · rw [ha_eq, hb_eq]
        have hp' := cyclePrefixSign_last hn Sg ▸ hp
        dsimp only [cyclePrefixSign] at hp' ⊢
        rw [Graph.Sign.mul_pos]; exact hp'
    have hrev : ∀ (x y : Fin n),
        (if x ∈ X then Graph.Sign.neg else .pos) * Sg.sign s(y, x) *
          (if y ∈ X then Graph.Sign.neg else .pos) =
          (if y ∈ X then Graph.Sign.neg else .pos) * Sg.sign s(y, x) *
            (if x ∈ X then Graph.Sign.neg else .pos) := fun x y ↦ by ac_rfl
    rcases hadj with hadj | hadj
    · rw [Sym2.eq_swap, hrev]; symm; exact hstep v u hadj
    · symm; exact hstep u v hadj
  have hprefix_neg : cyclePrefixSign Sg n = .neg := by
    cases hs : cyclePrefixSign Sg n
    · exact absurd hs hprefix_allPos
    · rfl
  refine ⟨X, hG.symm, fun e he ↦ ?_⟩
  rw [hG] at he
  obtain ⟨u, v, hxy⟩ :=
    (Graph.ofSimpleGraph (SimpleGraph.cycleGraph n)).exists_isLink_of_mem_edgeSet he
  have hlink_sg : Sg.graph.IsLink e u v := hG ▸ hxy
  obtain ⟨rfl, _, hadj⟩ := (cycleGraph_isLink_iff e u v).mp hxy
  rw [Sg.sign_switch_mul_of_isLink hlink_sg]
  have hstep : ∀ (a b : Fin n), (b - a).val = 1 →
      (if s(a, b) = s(⟨n - 1, by omega⟩, (⟨0, by omega⟩ : Fin n)) then Graph.Sign.neg else .pos) =
        (if a ∈ X then Graph.Sign.neg else .pos) * Sg.sign s(a, b) *
          (if b ∈ X then Graph.Sign.neg else .pos) := by
    intro a b hab
    rw [hX_mem a, hX_mem b]
    rcases cycleStep_cases hn hab with ⟨hb1, hne_last⟩ | ⟨ha_eq, hb_eq⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_last, cyclePrefixSign_succ_of_lt hn0 Sg hb1]
      have hre :
          cyclePrefixSign Sg a.1 * Sg.sign s(a, b) *
            (cyclePrefixSign Sg a.1 * Sg.sign s(a, b)) =
            (cyclePrefixSign Sg a.1 * cyclePrefixSign Sg a.1) *
              (Sg.sign s(a, b) * Sg.sign s(a, b)) := by ac_rfl
      rw [hre, Graph.Sign.mul_self_eq_pos, Graph.Sign.mul_self_eq_pos, Graph.Sign.mul_pos]
    · rw [ha_eq, hb_eq]; simp only [↓reduceIte]
      have hp' := cyclePrefixSign_last hn Sg ▸ hprefix_neg
      dsimp only [cyclePrefixSign] at hp' ⊢
      rw [Graph.Sign.mul_pos]; exact hp'.symm
  have hrev : ∀ (x y : Fin n),
      (if x ∈ X then Graph.Sign.neg else .pos) * Sg.sign s(y, x) *
        (if y ∈ X then Graph.Sign.neg else .pos) =
        (if y ∈ X then Graph.Sign.neg else .pos) * Sg.sign s(y, x) *
          (if x ∈ X then Graph.Sign.neg else .pos) := fun x y ↦ by ac_rfl
  rcases hadj with hadj | hadj
  · simp only [Sym2.eq_swap (a := u) (b := v)]; rw [hrev]; exact hstep v u hadj
  · exact hstep u v hadj

/-- For `1 ≤ k`, any unbalanced signed even cycle on `cycleGraph (2 * k)` has circular chromatic
number `(4 * k) / (2 * k - 1)`. -/
theorem circChromaticNum_unbalanced_cycleGraph_even {k : ℕ} (hk : 1 ≤ k)
    (Sg : SignedGraph (Fin (2 * k)) (Sym2 (Fin (2 * k))))
    (hG : Sg.graph = Graph.ofSimpleGraph (SimpleGraph.cycleGraph (2 * k)))
    (hubal : ¬ Sg.IsBalanced) :
    Sg.circChromaticNum = (4 * k : ℝ) / (2 * k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exfalso; apply hubal; apply Sg.isBalanced_of_isForest
    rw [Graph.isForest_def]; intro u c hc
    have hpos : 0 < c.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Graph.Walk.length_eq_zero_iff.mp h0)
    have hnodup : c.edges.Nodup := (Graph.Walk.isTrail_def c).mp hc.isTrail
    have hsub : c.edges.toFinset ⊆ ({s((0 : Fin 2), (1 : Fin 2))} : Finset (Sym2 (Fin 2))) := by
      intro e he; rw [List.mem_toFinset] at he
      have heE : e ∈ E(Sg.graph) := c.edges_subset_edgeSet he
      rw [hG, Graph.edgeSet_ofSimpleGraph] at heE
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj] at heE
        fin_cases a <;> fin_cases b <;> simp at heE ⊢
    have hcard_le : c.edges.length ≤ 1 := by
      rw [← List.toFinset_card_of_nodup hnodup]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hlen_ge : 2 ≤ c.length := by
      cases c with
      | nil => simp at hpos
      | @cons _ y _ e h₁ q =>
        cases q with
        | nil =>
          have hloop : Sg.graph.IsLoopAt e u := h₁; rw [hG] at hloop
          exact ((Graph.ofSimpleGraph (SimpleGraph.cycleGraph 2)).not_isLoopAt e u hloop).elim
        | cons _ _ _ => simp
    simp at hcard_le; omega
  · let n : ℕ := 2 * k
    have hn3 : 3 ≤ n := by omega
    have hn0 : 0 < n := by omega
    have : NeZero n := ⟨by omega⟩
    let Sg' : SignedGraph (Fin n) (Sym2 (Fin n)) :=
      ⟨Graph.ofSimpleGraph (SimpleGraph.cycleGraph n),
        fun e ↦ if e = s(⟨n - 1, by omega⟩, (⟨0, by omega⟩ : Fin n)) then .neg else .pos⟩
    have hsw : Sg.SwitchingEquiv Sg' :=
      cycleGraph_switchingEquiv_of_not_isBalanced hn3 Sg hG hubal
    rw [hsw.circChromaticNum_eq]
    have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    let r₀ : ℝ := (4 * (k : ℝ)) / (2 * (k : ℝ) - 1)
    have hr₀2 : 2 < r₀ := by dsimp only [r₀]; rw [lt_div_iff₀ h2k1_pos]; linarith
    have hr₀0 : 0 < r₀ := by linarith
    have hupper : Sg'.HasCircularColoring r₀ := by
      let f : Fin n → AddCircle r₀ := fun i ↦ (((i : ℕ) : ℝ) : AddCircle r₀)
      refine ⟨f, hr₀2.le, fun e u v hxy ↦ ?_⟩
      obtain ⟨rfl, _, hadj⟩ := (cycleGraph_isLink_iff e u v).mp hxy
      have hstep : ∀ a b : Fin n, (b - a).val = 1 →
          (Sg'.sign s(a, b) = .pos → 1 ≤ dist (f a) (f b)) ∧
            (Sg'.sign s(a, b) = .neg → 1 ≤ dist (f a) (AddCircle.antipode r₀ (f b))) := by
        intro a b hab
        rcases cycleStep_cases hn3 hab with ⟨hb1, hne_last⟩ | ⟨ha_eq, hb_eq⟩
        · have hsign_pos : Sg'.sign s(a, b) = .pos :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hne_last
          refine ⟨fun _ ↦ ?_, fun hn ↦ absurd (hsign_pos.symm.trans hn) Graph.Sign.pos_ne_neg⟩
          have hdiff : f b - f a = ((1 : ℝ) : AddCircle r₀) := by
            dsimp only [f]; rw [← AddCircle.coe_sub]; congr 1; simp [hb1]
          rw [dist_comm, dist_eq_norm, hdiff,
            AddCircle.norm_coe_eq_min_of_abs_le hr₀0 (by rw [abs_of_pos zero_lt_one]; linarith),
            abs_of_pos zero_lt_one, min_eq_left (by linarith)]
        · rw [ha_eq, hb_eq]
          have hsign_neg : Sg'.sign s(⟨n - 1, by omega⟩, (⟨0, by omega⟩ : Fin n)) = .neg := by
            simp [Sg']
          refine ⟨fun hp ↦ absurd (hsign_neg.symm.trans hp) Graph.Sign.neg_ne_pos, fun _ ↦ ?_⟩
          have hdiff : AddCircle.antipode r₀ (f ⟨0, by omega⟩) - f ⟨n - 1, by omega⟩ =
              ((1 : ℝ) : AddCircle r₀) := by
            dsimp only [f]
            rw [AddCircle.antipode_def, Nat.cast_zero, AddCircle.coe_zero, zero_add,
              ← sub_eq_zero, ← AddCircle.coe_sub, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
            refine ⟨-((k : ℤ) - 1), ?_⟩
            rw [zsmul_eq_mul]
            have hrel : (2 * (k : ℝ) - 1) * r₀ = 4 * (k : ℝ) := by
              dsimp only [r₀]; field_simp [h2k1_pos.ne']
            have hna : ((n - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
              have : (n - 1) + 1 = 2 * k := by dsimp only [n]; omega
              have : ((n - 1 : ℕ) : ℝ) + 1 = ((2 * k : ℕ) : ℝ) := by exact_mod_cast this
              push_cast at this; linarith
            rw [hna]; push_cast; linarith
          rw [dist_comm, dist_eq_norm, hdiff,
            AddCircle.norm_coe_eq_min_of_abs_le hr₀0 (by rw [abs_of_pos zero_lt_one]; linarith),
            abs_of_pos zero_lt_one, min_eq_left (by linarith)]
      rcases hadj with hadj | hadj
      · rw [Sym2.eq_swap]; have hs := hstep v u hadj
        exact ⟨fun hp ↦ by rw [dist_comm]; exact hs.1 hp,
          fun hn ↦ by rw [AddCircle.dist_antipode_comm]; exact hs.2 hn⟩
      · exact hstep u v hadj
    refine le_antisymm (Sg'.circChromaticNum_le_of_hasCircularColoring hupper) ?_
    have hcol : Sg'.IsCircularColorable := ⟨r₀, hupper⟩
    refine Sg'.le_circChromaticNum_of_forall_not_hasCircularColoring hcol ?_
    rintro r hlt ⟨f, hr2, hlink⟩
    have hr0 : 0 < r := by linarith
    let v : ℕ → Fin n := fun i ↦ ⟨i % n, Nat.mod_lt _ hn0⟩
    let d : ℕ → ℝ := fun i ↦
      if i = n - 1 then AddCircle.repIco r hr0 (AddCircle.antipode r (f (v n)) - f (v (n - 1)))
      else AddCircle.repIco r hr0 (f (v (i + 1)) - f (v i))
    have hlink_step : ∀ i : ℕ, i < n →
        Sg'.graph.IsLink s(v i, v (i + 1)) (v i) (v (i + 1)) := by
      intro i hi; rw [cycleGraph_isLink_iff]
      have hv1 : v (i + 1) = v i + 1 := by ext; simp [v, Fin.val_add, Nat.add_mod]
      refine ⟨rfl, ?_, Or.inr ?_⟩
      · intro heq
        have h1val : (v i).1 = (v (i + 1)).1 := congrArg Fin.val heq
        simp only [v, Nat.mod_eq_of_lt hi] at h1val
        by_cases hi1 : i + 1 < n
        · rw [Nat.mod_eq_of_lt hi1] at h1val; omega
        · have hi_eq : i + 1 = n := by omega
          rw [hi_eq, Nat.mod_self] at h1val; omega
      · rw [hv1, add_sub_cancel_left]; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hd_bounds : ∀ i ∈ Finset.range n, 1 ≤ d i ∧ d i ≤ r - 1 := by
      intro i hi; rw [Finset.mem_range] at hi
      by_cases hlast : i = n - 1
      · dsimp only [d]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h]
        have hd0 : 0 ≤ AddCircle.repIco r hr0 (AddCircle.antipode r (f (v n)) - f (v (n - 1))) :=
          AddCircle.repIco_nonneg r hr0 _
        have hdr : AddCircle.repIco r hr0 (AddCircle.antipode r (f (v n)) - f (v (n - 1))) < r :=
          AddCircle.repIco_lt r hr0 _
        have hcoe : ((AddCircle.repIco r hr0 (AddCircle.antipode r (f (v n)) - f (v (n - 1)))) :
            AddCircle r) = AddCircle.antipode r (f (v n)) - f (v (n - 1)) :=
          AddCircle.coe_repIco r hr0 _
        have hn_eq : (n - 1) + 1 = n := by omega
        have hls := hlink (hn_eq ▸ hlink_step (n - 1) (by omega))
        have hsign : Sg'.sign s(v (n - 1), v n) = .neg := by
          have hv_n1 : v (n - 1) = ⟨n - 1, by omega⟩ := by ext; exact Nat.mod_eq_of_lt (by omega)
          have hv_n : v n = ⟨0, hn0⟩ := by ext; simp [v]
          dsimp only [Sg']; rw [hv_n1, hv_n]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        have hdist : 1 ≤ dist (f (v (n - 1))) (AddCircle.antipode r (f (v n))) := hls.2 hsign
        rw [dist_comm, dist_eq_norm, ← hcoe,
          AddCircle.norm_coe_eq_min_of_abs_le hr0 (by rw [abs_of_nonneg hd0]; linarith),
          abs_of_nonneg hd0, le_min_iff] at hdist
        exact ⟨hdist.1, by linarith [hdist.2]⟩
      · dsimp only [d]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast]
        have hd0 : 0 ≤ AddCircle.repIco r hr0 (f (v (i + 1)) - f (v i)) :=
          AddCircle.repIco_nonneg r hr0 _
        have hdr : AddCircle.repIco r hr0 (f (v (i + 1)) - f (v i)) < r :=
          AddCircle.repIco_lt r hr0 _
        have hcoe : ((AddCircle.repIco r hr0 (f (v (i + 1)) - f (v i))) : AddCircle r) =
            f (v (i + 1)) - f (v i) := AddCircle.coe_repIco r hr0 _
        have hls := hlink (hlink_step i hi)
        have hsign : Sg'.sign s(v i, v (i + 1)) = .pos := by
          dsimp only [Sg']; refine ite_eq_right_iff.mpr fun heq ↦ ?_
          have hvi : (v i).1 = i := Nat.mod_eq_of_lt hi
          have hvi1 : (v (i + 1)).1 = i + 1 := Nat.mod_eq_of_lt (by omega)
          rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, hb⟩
          · exact absurd (hvi.symm.trans (congrArg Fin.val ha)) hlast
          · have : i = 0 := hvi.symm.trans (congrArg Fin.val ha)
            have : i + 1 = n - 1 := hvi1.symm.trans (congrArg Fin.val hb)
            omega
        have hdist : 1 ≤ dist (f (v i)) (f (v (i + 1))) := hls.1 hsign
        rw [dist_comm, dist_eq_norm, ← hcoe,
          AddCircle.norm_coe_eq_min_of_abs_le hr0 (by rw [abs_of_nonneg hd0]; linarith),
          abs_of_nonneg hd0, le_min_iff] at hdist
        exact ⟨hdist.1, by linarith [hdist.2]⟩
    have hsum_coe : ((∑ i ∈ Finset.range n, d i - r / 2 : ℝ) : AddCircle r) = 0 := by
      rw [AddCircle.coe_sub, coe_sum_range]
      have hn_eq : (n - 1) + 1 = n := by omega
      have hsplit : ∑ i ∈ Finset.range n, (d i : AddCircle r) =
          (∑ i ∈ Finset.range (n - 1), (d i : AddCircle r)) + (d (n - 1) : AddCircle r) := by
        rw [← Finset.sum_range_succ, hn_eq]
      rw [hsplit]
      have hpre : ∑ i ∈ Finset.range (n - 1), (d i : AddCircle r) =
          f (v (n - 1)) - f (v 0) := by
        have hcongr : ∀ i ∈ Finset.range (n - 1),
            (d i : AddCircle r) = f (v (i + 1)) - f (v i) := by
          intro i hi; rw [Finset.mem_range] at hi; dsimp only [d]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
          exact AddCircle.coe_repIco r hr0 _
        rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub (fun i ↦ f (v i)) (n - 1)]
      have hlast_coe : (d (n - 1) : AddCircle r) =
          AddCircle.antipode r (f (v n)) - f (v (n - 1)) := by
        dsimp only [d]; simp only [↓reduceIte]; exact AddCircle.coe_repIco r hr0 _
      have hvn : v n = v 0 := by ext; simp [v]
      rw [hpre, hlast_coe, hvn, AddCircle.antipode_def]; abel
    rw [AddCircle.coe_eq_zero_iff] at hsum_coe
    obtain ⟨m, hm⟩ := hsum_coe
    rw [zsmul_eq_mul] at hm
    have hsum_lo : (n : ℝ) ≤ ∑ i ∈ Finset.range n, d i := by
      calc (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ Finset.range n, d i := Finset.sum_le_sum fun i hi ↦ (hd_bounds i hi).1
    have hsum_hi : ∑ i ∈ Finset.range n, d i ≤ (n : ℝ) * (r - 1) := by
      calc ∑ i ∈ Finset.range n, d i ≤ ∑ _i ∈ Finset.range n, (r - 1) :=
            Finset.sum_le_sum fun i hi ↦ (hd_bounds i hi).2
        _ = (n : ℝ) * (r - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_eq : ∑ i ∈ Finset.range n, d i = ((2 * m + 1 : ℤ) : ℝ) * (r / 2) := by
      push_cast at hm ⊢; linarith
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn0
    have hodd_pos : 0 < 2 * m + 1 := by
      have : (0 : ℝ) < ((2 * m + 1 : ℤ) : ℝ) * (r / 2) := by linarith
      have : (0 : ℝ) < ((2 * m + 1 : ℤ) : ℝ) := pos_of_mul_pos_left this (by linarith)
      exact_mod_cast this
    have hn_real : (n : ℝ) = 2 * (k : ℝ) := by dsimp only [n]; push_cast; ring
    by_cases hmk : 2 * m + 1 ≤ 2 * (k : ℤ) - 1
    · have hmk_real : ((2 * m + 1 : ℤ) : ℝ) ≤ 2 * (k : ℝ) - 1 := by exact_mod_cast hmk
      have h1 : 2 * (k : ℝ) ≤ (2 * (k : ℝ) - 1) * (r / 2) := by nlinarith
      have hle : (4 * k : ℝ) / (2 * k - 1) ≤ r := (div_le_iff₀ h2k1_pos).mpr (by linarith)
      linarith
    · have hmk1 : 2 * (k : ℤ) + 1 ≤ 2 * m + 1 := by omega
      have hmk1_real : 2 * (k : ℝ) + 1 ≤ ((2 * m + 1 : ℤ) : ℝ) := by exact_mod_cast hmk1
      have h1 : (2 * (k : ℝ) + 1) * (r / 2) ≤ 2 * (k : ℝ) * (r - 1) := by nlinarith
      have hle : (4 * k : ℝ) / (2 * k - 1) ≤ r := (div_le_iff₀ h2k1_pos).mpr (by linarith)
      linarith

/-- For `1 ≤ k`, any unbalanced signed odd cycle on `cycleGraph (2 * k + 1)` has circular
chromatic number `2`. -/
theorem circChromaticNum_unbalanced_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k)
    (Sg : SignedGraph (Fin (2 * k + 1)) (Sym2 (Fin (2 * k + 1))))
    (hG : Sg.graph = Graph.ofSimpleGraph (SimpleGraph.cycleGraph (2 * k + 1)))
    (hubal : ¬ Sg.IsBalanced) :
    Sg.circChromaticNum = 2 := by
  let n : ℕ := 2 * k + 1
  have hn3 : 3 ≤ n := by omega
  let Sg' : SignedGraph (Fin n) (Sym2 (Fin n)) :=
    ⟨Graph.ofSimpleGraph (SimpleGraph.cycleGraph n),
      fun e ↦ if e = s(⟨n - 1, by omega⟩, (⟨0, by omega⟩ : Fin n)) then .neg else .pos⟩
  have hsw : Sg.SwitchingEquiv Sg' :=
    cycleGraph_switchingEquiv_of_not_isBalanced hn3 Sg hG hubal
  rw [hsw.circChromaticNum_eq]
  let f : Fin n → AddCircle (2 : ℝ) := fun i ↦
    if Even i.1 then 0 else ((1 : ℝ) : AddCircle (2 : ℝ))
  have h1norm : ‖((1 : ℝ) : AddCircle (2 : ℝ))‖ = 1 := by
    simpa using AddCircle.norm_half_period_eq (p := (2 : ℝ))
  have hant0 : AddCircle.antipode (2 : ℝ) 0 = ((1 : ℝ) : AddCircle (2 : ℝ)) := by
    rw [AddCircle.antipode_def, zero_add]; norm_num
  have hupper : Sg'.HasCircularColoring 2 := by
    refine ⟨f, le_rfl, fun e u v hxy ↦ ?_⟩
    obtain ⟨rfl, _, hadj⟩ := (cycleGraph_isLink_iff e u v).mp hxy
    have hstep : ∀ a b : Fin n, (b - a).val = 1 →
        (Sg'.sign s(a, b) = .pos → 1 ≤ dist (f a) (f b)) ∧
          (Sg'.sign s(a, b) = .neg → 1 ≤ dist (f a) (AddCircle.antipode (2 : ℝ) (f b))) := by
      intro a b hab
      rcases cycleStep_cases hn3 hab with ⟨hb1, hne_last⟩ | ⟨ha_eq, hb_eq⟩
      · have hsign_pos : Sg'.sign s(a, b) = .pos :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hne_last
        refine ⟨fun _ ↦ ?_, fun hn ↦ absurd (hsign_pos.symm.trans hn) Graph.Sign.pos_ne_neg⟩
        dsimp only [f]; rw [hb1]
        by_cases ha_ev : Even a.1
        · have hb_odd : ¬ Even (a.1 + 1) := by rwa [Nat.even_add_one, not_not]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ha_ev h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hb_odd, dist_zero_left, h1norm]
        · have hb_ev : Even (a.1 + 1) := Nat.even_add_one.mpr ha_ev
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha_ev,
            ite_eq_left_iff.mpr fun h ↦ absurd hb_ev h, dist_zero_right, h1norm]
      · rw [ha_eq, hb_eq]
        have hsign_neg : Sg'.sign s(⟨n - 1, by omega⟩, (⟨0, by omega⟩ : Fin n)) = .neg := by
          simp [Sg']
        refine ⟨fun hp ↦ absurd (hsign_neg.symm.trans hp) Graph.Sign.neg_ne_pos, fun _ ↦ ?_⟩
        have ha_ev : Even (n - 1) := ⟨k, by dsimp only [n]; omega⟩
        have hb_ev : Even (0 : ℕ) := Even.zero
        dsimp only [f]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ha_ev h,
          ite_eq_left_iff.mpr fun h ↦ absurd hb_ev h, hant0, dist_zero_left, h1norm]
    rcases hadj with hadj | hadj
    · rw [Sym2.eq_swap]; have hs := hstep v u hadj
      exact ⟨fun hp ↦ by rw [dist_comm]; exact hs.1 hp,
        fun hn ↦ by rw [AddCircle.dist_antipode_comm]; exact hs.2 hn⟩
    · exact hstep u v hadj
  exact le_antisymm (Sg'.circChromaticNum_le_of_hasCircularColoring hupper)
    (Sg'.two_le_circChromaticNum ⟨2, hupper⟩)

end CyclesAndForests

end SignedGraph
