module

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Oblivious Multicommodity Routing and Räcke Decomposition Trees

Theory of skew-symmetric graph flows, oblivious multicommodity routing templates,
cut demand, and Räcke hierarchical cut-based decomposition trees on finite simple graphs
`SimpleGraph V`. Unconditional constructions under standard Lean axioms on complete graphs, finite
trees, paths, and
cycles live in `PaperLib.Combinatorics.ObliviousRouting.RackeConstructions`.

## Main declarations

- Flows: `SimpleGraph.IsGraphFlow`, `SimpleGraph.flowDiv`, `SimpleGraph.sum_flowDiv_eq_zero`,
  `SimpleGraph.sum_flowDiv_subset`, `SimpleGraph.abs_sum_flowDiv_subset_le`,
  `SimpleGraph.IsUnitFlow`, `SimpleGraph.edgeUnitFlow`, `SimpleGraph.Walk.toUnitFlow`,
  `SimpleGraph.Walk.isUnitFlow_toUnitFlow`, `SimpleGraph.Walk.IsTrail.abs_toUnitFlow_eq_ite`,
  `SimpleGraph.Walk.IsTrail.abs_toUnitFlow_le_one`.
- Oblivious routing & cuts: `SimpleGraph.ObliviousRouting`, `ObliviousRouting.routeMatrix`,
  `ObliviousRouting.routeDemand`, `ObliviousRouting.edgeLoad`, `SimpleGraph.cutDemand`,
  `SimpleGraph.cutDemand_biUnion_le`, `ObliviousRouting.cutDemand_le_card_edgeBoundaryFinset_mul`,
  `ObliviousRouting.connected`, `ObliviousRouting.HasCutCongestion`.
- Räcke decompositions: `SimpleGraph.RackeDecomposition`, `RackeDecomposition.clusterDepth`,
  `RackeDecomposition.height`, `RackeDecomposition.hasCutCongestion`,
  `RackeDecomposition.edgeLoad_le_of_isEdgeConnected`, `RackeDecomposition.IsRatioBalanced`,
  `RackeDecomposition.lca`, `RackeDecomposition.IsLCALocal`,
  `RackeDecomposition.HasHubFlowDecomposition`, `SimpleGraph.HasRackeDecomposition`,
  `SimpleGraph.AdmitsHHRRackeRouting`.
-/

public section

open Finset Function
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Skew-Symmetric Graph Flows, Divergence, and Unit Flows -/

section GraphFlow
variable {V : Type*}

/-- A skew-symmetric real-valued flow supported on the edges of a simple graph `G`. -/
@[expose] def IsGraphFlow (G : SimpleGraph V) (f : V → V → ℝ) : Prop :=
  (∀ x y, f y x = -f x y) ∧ ∀ x y, ¬G.Adj x y → f x y = 0

/-- Definitional expansion of `SimpleGraph.IsGraphFlow`. -/
theorem isGraphFlow_def (G : SimpleGraph V) (f : V → V → ℝ) :
    G.IsGraphFlow f ↔ (∀ x y, f y x = -f x y) ∧ ∀ x y, ¬G.Adj x y → f x y = 0 := Iff.rfl

/-- Skew-symmetry of a graph flow. -/
theorem IsGraphFlow.skew {G : SimpleGraph V} {f : V → V → ℝ} (hf : G.IsGraphFlow f) (x y : V) :
    f y x = -f x y := hf.1 x y

/-- A graph flow vanishes on non-adjacent vertex pairs. -/
theorem IsGraphFlow.eq_zero_of_not_adj {G : SimpleGraph V} {f : V → V → ℝ} (hf : G.IsGraphFlow f)
    {x y : V} (h : ¬G.Adj x y) : f x y = 0 := hf.2 x y h

/-- Monotonicity of `IsGraphFlow` under spanning subgraph inclusion `G ≤ H`. -/
theorem IsGraphFlow.mono {G H : SimpleGraph V} (hGH : G ≤ H) {f : V → V → ℝ}
    (hf : G.IsGraphFlow f) : H.IsGraphFlow f := ⟨hf.1, fun x y h ↦ hf.2 x y fun a ↦ h (hGH a)⟩

/-- The zero function is a graph flow on any simple graph. -/
@[simp] theorem isGraphFlow_zero (G : SimpleGraph V) : G.IsGraphFlow 0 :=
  ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩

/-- Negation of a graph flow is a graph flow. -/
theorem IsGraphFlow.neg {G : SimpleGraph V} {f : V → V → ℝ} (hf : G.IsGraphFlow f) :
    G.IsGraphFlow (-f) := ⟨fun x y ↦ by simp [hf.1 x y], fun x y h ↦ by simp [hf.2 x y h]⟩

/-- Sum of two graph flows is a graph flow. -/
theorem IsGraphFlow.add {G : SimpleGraph V} {f g : V → V → ℝ} (hf : G.IsGraphFlow f)
    (hg : G.IsGraphFlow g) : G.IsGraphFlow (f + g) :=
  ⟨fun x y ↦ by simp [hf.1 x y, hg.1 x y, add_comm], fun x y h ↦ by simp [hf.2 x y h, hg.2 x y h]⟩

/-- Difference of two graph flows is a graph flow. -/
theorem IsGraphFlow.sub {G : SimpleGraph V} {f g : V → V → ℝ} (hf : G.IsGraphFlow f)
    (hg : G.IsGraphFlow g) : G.IsGraphFlow (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiple of a graph flow is a graph flow. -/
theorem IsGraphFlow.smul {G : SimpleGraph V} {f : V → V → ℝ} (c : ℝ) (hf : G.IsGraphFlow f) :
    G.IsGraphFlow (c • f) := ⟨fun x y ↦ by simp [hf.1 x y], fun x y h ↦ by simp [hf.2 x y h]⟩

/-- Finite sums of graph flows are graph flows. -/
theorem isGraphFlow_sum {ι : Type*} {G : SimpleGraph V} (s : Finset ι) (F : ι → V → V → ℝ)
    (hF : ∀ i ∈ s, G.IsGraphFlow (F i)) : G.IsGraphFlow (fun x y ↦ ∑ i ∈ s, F i x y) :=
  ⟨fun x y ↦ by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i hi ↦ (hF i hi).1 x y,
    fun x y h ↦ Finset.sum_eq_zero fun i hi ↦ (hF i hi).2 x y h⟩

/-- The net outgoing flow divergence of `f` at vertex `x`. -/
@[expose] def flowDiv [Fintype V] (f : V → V → ℝ) (x : V) : ℝ := ∑ y, f x y

/-- Definitional expansion of `SimpleGraph.flowDiv`. -/
theorem flowDiv_def [Fintype V] (f : V → V → ℝ) (x : V) : flowDiv f x = ∑ y, f x y := rfl

/-- Divergence of the zero flow is zero. -/
@[simp, grind =] theorem flowDiv_zero [Fintype V] (x : V) :
    flowDiv (0 : V → V → ℝ) x = 0 := by simp [flowDiv_def]

/-- Divergence commutes with negation. -/
@[simp, grind =] theorem flowDiv_neg [Fintype V] (f : V → V → ℝ) (x : V) :
    flowDiv (-f) x = -flowDiv f x := by simp [flowDiv_def]

/-- Divergence commutes with addition. -/
@[simp, grind =] theorem flowDiv_add [Fintype V] (f g : V → V → ℝ) (x : V) :
    flowDiv (f + g) x = flowDiv f x + flowDiv g x := by simp [flowDiv_def, Finset.sum_add_distrib]

/-- Divergence commutes with subtraction. -/
@[simp, grind =] theorem flowDiv_sub [Fintype V] (f g : V → V → ℝ) (x : V) :
    flowDiv (f - g) x = flowDiv f x - flowDiv g x := by simp [flowDiv_def, Finset.sum_sub_distrib]

/-- Divergence commutes with scalar multiplication. -/
@[simp, grind =] theorem flowDiv_smul [Fintype V] (c : ℝ) (f : V → V → ℝ) (x : V) :
    flowDiv (c • f) x = c * flowDiv f x := by simp [flowDiv_def, Finset.mul_sum]

/-- Divergence commutes with finite sums of flows. -/
theorem flowDiv_sum {ι : Type*} [Fintype V] (s : Finset ι) (F : ι → V → V → ℝ) (x : V) :
    flowDiv (fun a b ↦ ∑ i ∈ s, F i a b) x = ∑ i ∈ s, flowDiv (F i) x := Finset.sum_comm

private lemma sum_skew_eq_zero {f : V → V → ℝ} (hskew : ∀ x y, f y x = -f x y) (S : Finset V) :
    ∑ x ∈ S, ∑ y ∈ S, f x y = 0 := by
  have hswap : ∑ x ∈ S, ∑ y ∈ S, f x y = -∑ x ∈ S, ∑ y ∈ S, f x y := by
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ hskew y x
  linarith

/-- Total divergence of any skew-symmetric flow over all vertices vanishes. -/
theorem sum_flowDiv_eq_zero [Fintype V] {f : V → V → ℝ} (hskew : ∀ x y, f y x = -f x y) :
    ∑ x, flowDiv f x = 0 := sum_skew_eq_zero hskew Finset.univ

/-- **Cut-flow conservation**: total divergence on `S` equals total flow crossing `S` to `Sᶜ`. -/
theorem sum_flowDiv_subset [Fintype V] [DecidableEq V] {f : V → V → ℝ}
    (hskew : ∀ x y, f y x = -f x y) (S : Finset V) :
    ∑ x ∈ S, flowDiv f x = ∑ x ∈ S, ∑ y ∈ Sᶜ, f x y := by
  have hsplit : ∀ x ∈ S, flowDiv f x = (∑ y ∈ S, f x y) + ∑ y ∈ Sᶜ, f x y := fun x _ ↦ by
    rw [flowDiv_def, ← Finset.sum_add_sum_compl S (fun y ↦ f x y)]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_skew_eq_zero hskew S, zero_add]

private lemma sum_compl_le_card_edgeBoundaryFinset_mul [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : V → V → ℝ} {S : Finset V} {B : ℝ}
    (hzero : ∀ x y, ¬G.Adj x y → g x y = 0) (hB : ∀ x y, G.Adj x y → g x y ≤ B) :
    ∑ x ∈ S, ∑ y ∈ Sᶜ, g x y ≤ ((G.edgeBoundaryFinset S).card : ℝ) * B := by
  rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hsub : ∑ y ∈ Sᶜ, g x y = ∑ y ∈ G.neighborFinset x \ S, g x y :=
    (Finset.sum_subset (fun y hy ↦ by simp_all [Finset.mem_sdiff, Finset.mem_compl])
      fun y hy hy' ↦ by
        simp only [Finset.mem_compl] at hy; simp only [Finset.mem_sdiff, mem_neighborFinset] at hy'
        exact hzero x y fun hadj ↦ hy' ⟨hadj, hy⟩).symm
  rw [hsub]
  exact (Finset.sum_le_sum fun y hy ↦
    hB x y ((mem_neighborFinset G x y).mp (Finset.mem_sdiff.mp hy).1)).trans_eq (by simp)

/-- **Cut-capacity bound**: `|∑ x ∈ S, flowDiv f x| ≤ |∂_G S| * B` whenever `|f| ≤ B` on edges. -/
theorem abs_sum_flowDiv_subset_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → V → ℝ} (hf : G.IsGraphFlow f) (S : Finset V) {B : ℝ}
    (hbound : ∀ x y, G.Adj x y → |f x y| ≤ B) :
    |∑ x ∈ S, flowDiv f x| ≤ ((G.edgeBoundaryFinset S).card : ℝ) * B := by
  rw [sum_flowDiv_subset hf.skew S]
  exact ((Finset.abs_sum_le_sum_abs _ S).trans <|
    Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ Sᶜ).trans <|
      sum_compl_le_card_edgeBoundaryFinset_mul (fun x y h ↦ by simp [hf.2 x y h]) hbound

/-- A unit `s`-to-`t` flow on `G` has divergence `1` at `s`, `-1` at `t`, and `0` elsewhere. -/
@[expose] def IsUnitFlow [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s t : V)
    (f : V → V → ℝ) : Prop :=
  G.IsGraphFlow f ∧ ∀ x, flowDiv f x = (if x = s then 1 else 0) - (if x = t then 1 else 0)

/-- Definitional expansion of `SimpleGraph.IsUnitFlow`. -/
theorem isUnitFlow_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s t : V) (f : V → V → ℝ) :
    G.IsUnitFlow s t f ↔
      G.IsGraphFlow f ∧ ∀ x, flowDiv f x = (if x = s then 1 else 0) - (if x = t then 1 else 0) :=
  Iff.rfl

/-- Monotonicity of `IsUnitFlow` under spanning subgraph inclusion `G ≤ H`. -/
theorem IsUnitFlow.mono [Fintype V] [DecidableEq V] {G H : SimpleGraph V} (hGH : G ≤ H) {s t : V}
    {f : V → V → ℝ} (hf : G.IsUnitFlow s t f) : H.IsUnitFlow s t f := ⟨hf.1.mono hGH, hf.2⟩

/-- The elementary unit flow pushing `1` unit along the directed pair `(u, v)`. -/
@[expose] def edgeUnitFlow [DecidableEq V] (u v x y : V) : ℝ :=
  (if x = u ∧ y = v then 1 else 0) - (if x = v ∧ y = u then 1 else 0)

/-- Definitional expansion of `SimpleGraph.edgeUnitFlow`. -/
theorem edgeUnitFlow_def [DecidableEq V] (u v x y : V) :
    edgeUnitFlow u v x y = (if x = u ∧ y = v then 1 else 0) - (if x = v ∧ y = u then 1 else 0) :=
  rfl

/-- An elementary edge flow along an edge of `G` is a graph flow on `G`. -/
theorem isGraphFlow_edgeUnitFlow [DecidableEq V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.IsGraphFlow (edgeUnitFlow u v) := by
  refine ⟨fun _ _ ↦ by simp only [edgeUnitFlow_def, and_comm]; ring, fun x y hnot ↦ ?_⟩
  simp only [edgeUnitFlow_def]; split_ifs with h1 h2 h2
  · exact (hnot (h1.1 ▸ h1.2 ▸ h)).elim
  · exact (hnot (h1.1 ▸ h1.2 ▸ h)).elim
  · exact (hnot (h2.1 ▸ h2.2 ▸ h.symm)).elim
  · ring

/-- Divergence of an elementary edge unit flow. -/
@[simp, grind =] theorem flowDiv_edgeUnitFlow [Fintype V] [DecidableEq V] (u v x : V) :
    flowDiv (edgeUnitFlow u v) x = (if x = u then 1 else 0) - (if x = v then 1 else 0) := by
  simp only [flowDiv_def, edgeUnitFlow_def, Finset.sum_sub_distrib]
  have h1 : ∀ a b : V, ∑ y : V, (if x = a ∧ y = b then (1 : ℝ) else 0) = if x = a then 1 else 0 :=
    fun a _ ↦ by by_cases hxa : x = a <;> simp [hxa]
  rw [h1 u v, h1 v u]

/-- The unit flow along a walk `w` in `G`, summing `edgeUnitFlow` over its directed steps. -/
@[expose] def Walk.toUnitFlow [DecidableEq V] {G : SimpleGraph V} :
    ∀ {s t : V}, G.Walk s t → V → V → ℝ
  | _, _, Walk.nil => 0
  | u, _, Walk.cons (v := v) _ w => edgeUnitFlow u v + w.toUnitFlow

/-- The nil walk induces the zero flow. -/
@[simp, grind =] theorem Walk.toUnitFlow_nil [DecidableEq V] {G : SimpleGraph V} (s : V) :
    (Walk.nil (G := G) (u := s)).toUnitFlow = 0 := rfl

/-- Step-wise expansion of `Walk.toUnitFlow`. -/
@[simp, grind =] theorem Walk.toUnitFlow_cons [DecidableEq V] {G : SimpleGraph V} {u v t : V}
    (h : G.Adj u v) (w : G.Walk v t) :
    (Walk.cons h w).toUnitFlow = edgeUnitFlow u v + w.toUnitFlow := rfl

/-- `Walk.toUnitFlow` is additive under walk concatenation. -/
theorem Walk.toUnitFlow_append [DecidableEq V] {G : SimpleGraph V} {s m t : V}
    (w₁ : G.Walk s m) (w₂ : G.Walk m t) :
    (w₁.append w₂).toUnitFlow = w₁.toUnitFlow + w₂.toUnitFlow := by
  induction w₁ with
  | nil => simp
  | cons _ _ ih => simp only [Walk.cons_append, Walk.toUnitFlow_cons, ih, add_assoc]

/-- Reversing a walk negates its induced unit flow. -/
theorem Walk.toUnitFlow_reverse [DecidableEq V] {G : SimpleGraph V} {s t : V} (w : G.Walk s t) :
    w.reverse.toUnitFlow = -w.toUnitFlow := by
  induction w with
  | nil => simp
  | @cons u v _ _ w ih =>
    rw [Walk.reverse_cons, Walk.toUnitFlow_append, ih, Walk.toUnitFlow_cons]; ext x y
    simp only [Walk.toUnitFlow_cons, Walk.toUnitFlow_nil, Pi.add_apply, Pi.neg_apply, add_zero,
      edgeUnitFlow_def]; ring

/-- Every walk induces a skew-symmetric graph flow supported on `G`. -/
theorem Walk.isGraphFlow_toUnitFlow [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (w : G.Walk s t) : G.IsGraphFlow w.toUnitFlow := by
  induction w with
  | nil => exact isGraphFlow_zero G
  | cons h _ ih => exact (isGraphFlow_edgeUnitFlow h).add ih

/-- Every walk from `s` to `t` induces a unit `s`-to-`t` flow on `G`. -/
theorem Walk.isUnitFlow_toUnitFlow [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (w : G.Walk s t) : G.IsUnitFlow s t w.toUnitFlow := by
  induction w with
  | nil => exact ⟨isGraphFlow_zero G, fun x ↦ by simp⟩
  | cons h _ ih => exact ⟨(isGraphFlow_edgeUnitFlow h).add ih.1, fun x ↦ by
      rw [Walk.toUnitFlow_cons, flowDiv_add, flowDiv_edgeUnitFlow, ih.2 x]; ring⟩

private lemma edgeUnitFlow_eq_zero_of_sym2_ne [DecidableEq V] {u v x y : V}
    (hne : s(x, y) ≠ s(u, v)) : edgeUnitFlow u v x y = 0 := by
  simp only [edgeUnitFlow_def]; split_ifs with h1 h2 h2
  · exact (hne (by rw [h1.1, h1.2])).elim
  · exact (hne (by rw [h1.1, h1.2])).elim
  · exact (hne (by rw [h2.1, h2.2, Sym2.eq_swap])).elim
  · ring

/-- A walk-induced unit flow vanishes on every pair not traversed by the walk. -/
theorem Walk.toUnitFlow_eq_zero_of_not_mem_edges [DecidableEq V] {G : SimpleGraph V} {s t : V}
    (w : G.Walk s t) {x y : V} (hnot : s(x, y) ∉ w.edges) : w.toUnitFlow x y = 0 := by
  induction w with
  | nil => rfl
  | @cons u v _ _ w ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
    simp [Walk.toUnitFlow_cons, edgeUnitFlow_eq_zero_of_sym2_ne hnot.1, ih hnot.2]

/-- On a trail, `|w.toUnitFlow x y|` equals the indicator of `s(x, y) ∈ w.edges`. -/
theorem Walk.IsTrail.abs_toUnitFlow_eq_ite [DecidableEq V] {G : SimpleGraph V} {s t : V}
    {w : G.Walk s t} (hw : w.IsTrail) (x y : V) :
    |w.toUnitFlow x y| = if s(x, y) ∈ w.edges then 1 else 0 := by
  induction w with
  | nil => simp
  | @cons u v _ h w ih =>
    have hnodup := hw.edges_nodup; rw [Walk.edges_cons, List.nodup_cons] at hnodup
    by_cases hxy : s(x, y) = s(u, v)
    · simp only [Walk.toUnitFlow_cons, Pi.add_apply,
        w.toUnitFlow_eq_zero_of_not_mem_edges (hxy ▸ hnodup.1), add_zero, Walk.edges_cons,
        List.mem_cons, hxy, true_or, ↓reduceIte]
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [edgeUnitFlow_def, h.ne, h.ne.symm]
    · simp only [Walk.toUnitFlow_cons, Pi.add_apply, edgeUnitFlow_eq_zero_of_sym2_ne hxy,
        zero_add, Walk.edges_cons, List.mem_cons, hxy, false_or]
      exact ih ⟨hnodup.2⟩

/-- Every trail induces a unit flow of edgewise magnitude at most `1`. -/
theorem Walk.IsTrail.abs_toUnitFlow_le_one [DecidableEq V] {G : SimpleGraph V} {s t : V}
    {w : G.Walk s t} (hw : w.IsTrail) (x y : V) : |w.toUnitFlow x y| ≤ 1 := by
  rw [hw.abs_toUnitFlow_eq_ite]; split_ifs <;> norm_num

/-- Every simple path induces a unit flow of edgewise magnitude at most `1`. -/
theorem Walk.IsPath.abs_toUnitFlow_le_one [DecidableEq V] {G : SimpleGraph V} {s t : V}
    {w : G.Walk s t} (hw : w.IsPath) (x y : V) : |w.toUnitFlow x y| ≤ 1 :=
  hw.isTrail.abs_toUnitFlow_le_one x y

end GraphFlow

/-! ### 2. Oblivious Routing Templates, Demand Matrices, and Cut Demand -/

section ObliviousRouting
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An oblivious routing assigns a fixed skew-symmetric unit flow template `flow u v` to every
ordered pair `(u, v)`. -/
@[ext]
structure ObliviousRouting (G : SimpleGraph V) where
  /-- Unit flow template sending one unit from `u` to `v`. -/
  flow : V → V → V → V → ℝ
  /-- Each template `flow u v` is a unit `u`-to-`v` flow on `G`. -/
  isUnitFlow : ∀ u v, G.IsUnitFlow u v (flow u v)
  /-- Self-routing is identically zero. -/
  flow_self : ∀ u, flow u u = 0
  /-- Reversing source and sink negates the template. -/
  flow_swap : ∀ u v, flow v u = -flow u v

namespace ObliviousRouting
variable {G : SimpleGraph V}

/-- Every oblivious routing template is a graph flow on `G`. -/
theorem isGraphFlow (R : G.ObliviousRouting) (u v : V) : G.IsGraphFlow (R.flow u v) :=
  (R.isUnitFlow u v).1

/-- Skew-symmetry of an oblivious routing template. -/
theorem flow_skew (R : G.ObliviousRouting) (u v x y : V) : R.flow u v y x = -R.flow u v x y :=
  (R.isGraphFlow u v).skew x y

/-- Divergence of an oblivious routing template `R.flow u v`. -/
@[simp, grind =] theorem flowDiv_flow (R : G.ObliviousRouting) (u v x : V) :
    flowDiv (R.flow u v) x = (if x = u then 1 else 0) - (if x = v then 1 else 0) :=
  (R.isUnitFlow u v).2 x

/-- Lift an oblivious routing along a spanning subgraph inclusion `G ≤ H`. -/
@[expose] def mono {H : SimpleGraph V} (hGH : G ≤ H) (R : G.ObliviousRouting) :
    H.ObliviousRouting :=
  ⟨R.flow, fun u v ↦ (R.isUnitFlow u v).mono hGH, R.flow_self, R.flow_swap⟩

/-- Lifting an oblivious routing preserves its underlying flow templates. -/
@[simp, grind =] theorem mono_flow {H : SimpleGraph V} (hGH : G ≤ H) (R : G.ObliviousRouting) :
    (R.mono hGH).flow = R.flow := rfl

/-- Linear routing of a pair-demand matrix `D` by superimposing the oblivious flow templates. -/
@[expose] def routeMatrix (R : G.ObliviousRouting) (D : V → V → ℝ) (x y : V) : ℝ :=
  ∑ u, ∑ v, D u v * R.flow u v x y

/-- Definitional expansion of `ObliviousRouting.routeMatrix`. -/
theorem routeMatrix_def (R : G.ObliviousRouting) (D : V → V → ℝ) (x y : V) :
    R.routeMatrix D x y = ∑ u, ∑ v, D u v * R.flow u v x y := rfl

/-- Routing any demand matrix produces a graph flow on `G`. -/
theorem isGraphFlow_routeMatrix (R : G.ObliviousRouting) (D : V → V → ℝ) :
    G.IsGraphFlow (R.routeMatrix D) :=
  isGraphFlow_sum Finset.univ _ fun u _ ↦
    isGraphFlow_sum Finset.univ _ fun v _ ↦ (R.isGraphFlow u v).smul (D u v)

/-- Exact vertex divergence of a routed demand matrix `D`. -/
theorem flowDiv_routeMatrix (R : G.ObliviousRouting) (D : V → V → ℝ) (x : V) :
    flowDiv (R.routeMatrix D) x = ∑ v, (D x v - D v x) := by
  change flowDiv (fun a b ↦ ∑ u, ∑ v, D u v * R.flow u v a b) x = _
  rw [flowDiv_sum]
  have hinner : ∀ u, flowDiv (fun a b ↦ ∑ v, D u v * R.flow u v a b) x =
      ∑ v, D u v * ((if x = u then 1 else 0) - (if x = v then 1 else 0)) := fun u ↦ by
    rw [flowDiv_sum]; exact Finset.sum_congr rfl fun v _ ↦ by
      change flowDiv (D u v • R.flow u v) x = _; rw [flowDiv_smul, R.flowDiv_flow]
  simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ u, ∑ v, D u v * (if x = u then (1 : ℝ) else 0) = ∑ v, D x v := by
    rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]
  have h2 : ∑ u, ∑ v, D u v * (if x = v then (1 : ℝ) else 0) = ∑ u, D u x :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [h1, h2]

/-- Linear routing of a vertex demand `d : V → ℝ` against the uniform reference distribution. -/
@[expose] noncomputable def routeDemand (R : G.ObliviousRouting) (d : V → ℝ) (x y : V) : ℝ :=
  R.routeMatrix (fun u _ ↦ (1 / (Fintype.card V : ℝ)) * d u) x y

/-- Definitional expansion of `ObliviousRouting.routeDemand`. -/
theorem routeDemand_def (R : G.ObliviousRouting) (d : V → ℝ) (x y : V) :
    R.routeDemand d x y = ∑ u, ∑ v, ((1 / (Fintype.card V : ℝ)) * d u) * R.flow u v x y := rfl

/-- Routing any vertex demand produces a graph flow on `G`. -/
theorem isGraphFlow_routeDemand (R : G.ObliviousRouting) (d : V → ℝ) :
    G.IsGraphFlow (R.routeDemand d) := R.isGraphFlow_routeMatrix _

/-- On a nonempty finite graph, `routeDemand` realizes any balanced demand `∑ v, d v = 0`. -/
theorem flowDiv_routeDemand [Nonempty V] (R : G.ObliviousRouting) {d : V → ℝ}
    (hbal : ∑ v, d v = 0) (x : V) : flowDiv (R.routeDemand d) x = d x := by
  change flowDiv (R.routeMatrix (fun u _ ↦ (1 / (Fintype.card V : ℝ)) * d u)) x = d x
  rw [R.flowDiv_routeMatrix]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hbal, mul_zero, sub_zero]; field_simp [hcard]

/-- Total multicommodity load induced on `(x, y)` by routing demand matrix `D` along `R`. -/
@[expose] def edgeLoad (R : G.ObliviousRouting) (D : V → V → ℝ) (x y : V) : ℝ :=
  ∑ u, ∑ v, D u v * |R.flow u v x y|

/-- Definitional expansion of `ObliviousRouting.edgeLoad`. -/
theorem edgeLoad_def (R : G.ObliviousRouting) (D : V → V → ℝ) (x y : V) :
    R.edgeLoad D x y = ∑ u, ∑ v, D u v * |R.flow u v x y| := rfl

/-- Multicommodity edge load vanishes on non-adjacent vertex pairs. -/
theorem edgeLoad_eq_zero_of_not_adj (R : G.ObliviousRouting) (D : V → V → ℝ) {x y : V}
    (h : ¬G.Adj x y) : R.edgeLoad D x y = 0 :=
  Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
    simp [(R.isGraphFlow u v).eq_zero_of_not_adj h]

/-- Multicommodity edge load is symmetric in its edge endpoints. -/
theorem edgeLoad_symm (R : G.ObliviousRouting) (D : V → V → ℝ) (x y : V) :
    R.edgeLoad D x y = R.edgeLoad D y x :=
  Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [R.flow_skew u v y x, abs_neg]

/-- The magnitude of a routed nonnegative demand matrix is bounded by its `edgeLoad`. -/
theorem abs_routeMatrix_le (R : G.ObliviousRouting) {D : V → V → ℝ} (hD : ∀ u v, 0 ≤ D u v)
    (x y : V) : |R.routeMatrix D x y| ≤ R.edgeLoad D x y :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun u _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun v _ ↦ by
      rw [abs_mul, abs_of_nonneg (hD u v)]

/-- The sum of routed flow magnitudes across a family of nonnegative demand matrices is bounded
by the `edgeLoad` of their sum. -/
theorem sum_abs_routeMatrix_le_edgeLoad {ι : Type*} (R : G.ObliviousRouting) (s : Finset ι)
    (D : ι → V → V → ℝ) (hD : ∀ i ∈ s, ∀ u v, 0 ≤ D i u v) (x y : V) :
    ∑ i ∈ s, |R.routeMatrix (D i) x y| ≤ R.edgeLoad (fun u v ↦ ∑ i ∈ s, D i u v) x y :=
  (Finset.sum_le_sum fun i hi ↦ R.abs_routeMatrix_le (hD i hi) x y).trans_eq <| by
    change ∑ i ∈ s, ∑ u, ∑ v, D i u v * |R.flow u v x y| = _
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ (Finset.sum_mul s (fun i ↦ D i u v) |R.flow u v x y|).symm

end ObliviousRouting

/-- Total bidirectional demand of matrix `D` crossing the cut `(S, Sᶜ)`. -/
@[expose] def cutDemand (D : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, (D u v + D v u)

/-- Definitional expansion of `SimpleGraph.cutDemand`. -/
theorem cutDemand_def (D : V → V → ℝ) (S : Finset V) :
    cutDemand D S = ∑ u ∈ S, ∑ v ∈ Sᶜ, (D u v + D v u) := rfl

/-- Cut demand across the empty set vanishes. -/
@[simp, grind =] theorem cutDemand_empty (D : V → V → ℝ) : cutDemand D ∅ = 0 := by
  simp [cutDemand_def]

/-- Cut demand across `Finset.univ` vanishes. -/
@[simp, grind =] theorem cutDemand_univ (D : V → V → ℝ) : cutDemand D Finset.univ = 0 := by
  simp [cutDemand_def]

/-- Cut demand is invariant under complementation. -/
@[simp, grind =] theorem cutDemand_compl (D : V → V → ℝ) (S : Finset V) :
    cutDemand D Sᶜ = cutDemand D S := by
  rw [cutDemand_def, compl_compl, Finset.sum_comm, cutDemand_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

omit [Fintype V] in
/-- Absolute difference of set membership indicators equals the cut-crossing indicator. -/
theorem abs_sub_indicator_eq_cut (S : Finset V) (u v : V) :
    |(if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)| =
      if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then 1 else 0 := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

/-- Expresses `cutDemand D S` as the full double sum weighted by the cut-crossing indicator. -/
theorem sum_mul_cut_indicator (D : V → V → ℝ) (S : Finset V) :
    ∑ u, ∑ v, D u v * (if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then (1 : ℝ) else 0) =
      cutDemand D S := by
  rw [← Finset.sum_add_sum_compl S, cutDemand_def]
  have h1 : ∑ u ∈ S, ∑ v, D u v *
      (if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then (1 : ℝ) else 0) = ∑ u ∈ S, ∑ v ∈ Sᶜ, D u v :=
    Finset.sum_congr rfl fun u hu ↦ by
      rw [← Finset.sum_add_sum_compl S, Finset.sum_eq_zero (fun v hv ↦ by simp [hu, hv]), zero_add]
      exact Finset.sum_congr rfl fun v hv ↦ by simp [hu, Finset.mem_compl.mp hv]
  have h2 : ∑ u ∈ Sᶜ, ∑ v, D u v *
      (if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then (1 : ℝ) else 0) = ∑ u ∈ S, ∑ v ∈ Sᶜ, D v u := by
    rw [← Finset.sum_comm (s := Sᶜ) (t := S) (f := fun u v ↦ D u v)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' : u ∉ S := Finset.mem_compl.mp hu
    have h0 : ∑ v ∈ Sᶜ, D u v *
        (if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by simp [hu', Finset.mem_compl.mp hv]
    rw [← Finset.sum_add_sum_compl S, h0, add_zero]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [hu', hv]
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib.symm

/-- Subadditivity of nonnegative cut demand over disjoint binary unions. -/
theorem cutDemand_union_le {D : V → V → ℝ} (hD : ∀ u v, 0 ≤ D u v)
    {A B : Finset V} (hAB : Disjoint A B) :
    cutDemand D (A ∪ B) ≤ cutDemand D A + cutDemand D B := by
  rw [cutDemand_def, Finset.sum_union hAB, cutDemand_def, cutDemand_def]
  exact add_le_add
    (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ by
      simp_all [Finset.mem_compl]) fun v _ _ ↦ add_nonneg (hD u v) (hD v u))
    (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ by
      simp_all [Finset.mem_compl]) fun v _ _ ↦ add_nonneg (hD u v) (hD v u))

/-- Subadditivity of nonnegative cut demand over any pairwise disjoint finite family. -/
theorem cutDemand_biUnion_le {D : V → V → ℝ} (hD : ∀ u v, 0 ≤ D u v)
    (F : Finset (Finset V)) (hdisj : (F : Set (Finset V)).PairwiseDisjoint id) :
    cutDemand D (F.biUnion id) ≤ ∑ C ∈ F, cutDemand D C := by
  induction F using Finset.induction with
  | empty => simp
  | @insert A F' hAF' ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hAF']
    have hdisjA : Disjoint A (F'.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun B hB ↦ hdisj (Finset.mem_insert_self A F') (Finset.mem_insert_of_mem hB)
        fun h ↦ hAF' (h ▸ hB)
    exact (cutDemand_union_le hD hdisjA).trans (add_le_add le_rfl (ih (hdisj.subset (by simp))))

/-- Universal cut-capacity lower bound: `cutDemand D S ≤ |∂_G S| * M` whenever `edgeLoad D ≤ M`. -/
theorem ObliviousRouting.cutDemand_le_card_edgeBoundaryFinset_mul {G : SimpleGraph V}
    [DecidableRel G.Adj] (R : G.ObliviousRouting) {D : V → V → ℝ} (hD : ∀ u v, 0 ≤ D u v)
    (S : Finset V) {M : ℝ} (hM : ∀ x y, G.Adj x y → R.edgeLoad D x y ≤ M) :
    cutDemand D S ≤ ((G.edgeBoundaryFinset S).card : ℝ) * M := by
  have hunit : ∀ u v : V, (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) →
      (1 : ℝ) ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, |R.flow u v x y| := fun u v huv ↦ by
    have hsum : |∑ x ∈ S, flowDiv (R.flow u v) x| = 1 := by
      rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [R.flowDiv_flow, Finset.sum_sub_distrib, hu, hv]
    rw [sum_flowDiv_subset (R.isGraphFlow u v).skew S] at hsum
    exact hsum.symm.le.trans ((Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
  have hcut_le : cutDemand D S ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, R.edgeLoad D x y := by
    rw [← sum_mul_cut_indicator D S]
    calc ∑ u, ∑ v, D u v * (if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then (1 : ℝ) else 0)
        ≤ ∑ u, ∑ v, D u v * ∑ x ∈ S, ∑ y ∈ Sᶜ, |R.flow u v x y| :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
            (by split_ifs with h
                · exact hunit u v h
                · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (hD u v)
      _ = ∑ x ∈ S, ∑ y ∈ Sᶜ, R.edgeLoad D x y := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]; conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [ObliviousRouting.edgeLoad_def, Finset.sum_comm]
  exact hcut_le.trans <| sum_compl_le_card_edgeBoundaryFinset_mul
    (fun _ _ h ↦ R.edgeLoad_eq_zero_of_not_adj D h) hM

/-- Every nonempty finite graph admitting an oblivious routing is connected. -/
theorem ObliviousRouting.connected [Nonempty V] {G : SimpleGraph V} (R : G.ObliviousRouting) :
    G.Connected := by
  classical
  refine ⟨fun u v ↦ ?_⟩; by_contra hnr
  let S : Finset V := Finset.univ.filter fun w ↦ G.Reachable u w
  have hu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.refl u⟩
  have hv : v ∉ S := fun h ↦ hnr (Finset.mem_filter.mp h).2
  have hsum : ∑ x ∈ S, flowDiv (R.flow u v) x = 1 := by
    simp [R.flowDiv_flow, Finset.sum_sub_distrib, hu, hv]
  rw [sum_flowDiv_subset (R.isGraphFlow u v).skew S, Finset.sum_eq_zero fun x hx ↦
    Finset.sum_eq_zero fun y hy ↦ (R.isGraphFlow u v).eq_zero_of_not_adj fun hxy ↦
      (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ y, (Finset.mem_filter.mp hx).2.trans hxy.reachable⟩)] at hsum
  norm_num at hsum

/-- Cut-based congestion ratio predicate for an oblivious routing `R` on `G`. -/
@[expose] def ObliviousRouting.HasCutCongestion {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : G.ObliviousRouting) (α : ℝ) : Prop :=
  0 ≤ α ∧ ∀ (D : V → V → ℝ) (L : ℝ), (∀ u v, 0 ≤ D u v) → 0 ≤ L →
    (∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      cutDemand D S ≤ L * ((G.edgeBoundaryFinset S).card : ℝ)) →
    ∀ x y, R.edgeLoad D x y ≤ α * L

/-- Definitional expansion of `ObliviousRouting.HasCutCongestion`. -/
theorem ObliviousRouting.hasCutCongestion_def {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : G.ObliviousRouting) (α : ℝ) :
    R.HasCutCongestion α ↔ 0 ≤ α ∧ ∀ (D : V → V → ℝ) (L : ℝ), (∀ u v, 0 ≤ D u v) → 0 ≤ L →
      (∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
        cutDemand D S ≤ L * ((G.edgeBoundaryFinset S).card : ℝ)) →
      ∀ x y, R.edgeLoad D x y ≤ α * L := Iff.rfl

end ObliviousRouting

/-! ### 3. Räcke Decomposition Trees, LCA Locality, and HHR Bounds -/

section RackeDecomposition
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Räcke hierarchical cut-based decomposition tree of `G`: a laminar hierarchy of nonempty
clusters containing `Finset.univ` (when `V` is nonempty) and every `{v}`, paired with oblivious
routing templates whose edge load is controlled by `congestion` times max cluster-cut load. -/
structure RackeDecomposition (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- Laminar hierarchy of vertex clusters. -/
  clusters : Finset (Finset V)
  /-- Every cluster is nonempty. -/
  nonempty_of_mem : ∀ C ∈ clusters, C.Nonempty
  /-- The root cluster `Finset.univ` belongs to `clusters` whenever `V` is nonempty. -/
  univ_mem : (Finset.univ : Finset V).Nonempty → Finset.univ ∈ clusters
  /-- Every singleton `{v}` is a leaf cluster. -/
  singleton_mem : ∀ v : V, {v} ∈ clusters
  /-- Laminarity: any two clusters are disjoint or nested. -/
  laminar : ∀ C₁ ∈ clusters, ∀ C₂ ∈ clusters, Disjoint C₁ C₂ ∨ C₁ ⊆ C₂ ∨ C₂ ⊆ C₁
  /-- Associated oblivious routing templates on `G`. -/
  routing : G.ObliviousRouting
  /-- Congestion ratio relative to cluster cuts. -/
  congestion : ℝ
  /-- Nonnegativity of `congestion`. -/
  congestion_nonneg : 0 ≤ congestion
  /-- Cluster-cut congestion bound on `G`. -/
  edgeLoad_le : ∀ (D : V → V → ℝ) (L : ℝ), (∀ u v, 0 ≤ D u v) → 0 ≤ L →
    (∀ C ∈ clusters, cutDemand D C ≤ L * ((G.edgeBoundaryFinset C).card : ℝ)) →
    ∀ x y, routing.edgeLoad D x y ≤ congestion * L

namespace RackeDecomposition
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The tree depth of a cluster `C` in `R`: the number of strict ancestor clusters. -/
@[expose] def clusterDepth (R : G.RackeDecomposition) (C : Finset V) : ℕ :=
  (R.clusters.filter fun A ↦ C ⊂ A).card

/-- Definitional expansion of `RackeDecomposition.clusterDepth`. -/
theorem clusterDepth_def (R : G.RackeDecomposition) (C : Finset V) :
    R.clusterDepth C = (R.clusters.filter fun A ↦ C ⊂ A).card := rfl

/-- The root cluster `Finset.univ` has depth `0`. -/
@[simp, grind =] theorem clusterDepth_univ (R : G.RackeDecomposition) :
    R.clusterDepth Finset.univ = 0 := by
  rw [clusterDepth_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun A _ hlt ↦ hlt.not_subset (Finset.subset_univ A)

/-- The height of a Räcke decomposition tree: maximum depth of a cluster in `R.clusters`. -/
@[expose] def height (R : G.RackeDecomposition) : ℕ := R.clusters.sup R.clusterDepth

/-- Definitional expansion of `RackeDecomposition.height`. -/
theorem height_def (R : G.RackeDecomposition) : R.height = R.clusters.sup R.clusterDepth := rfl

/-- Every cluster's depth is bounded by `R.height`. -/
theorem clusterDepth_le_height (R : G.RackeDecomposition) {C : Finset V} (hC : C ∈ R.clusters) :
    R.clusterDepth C ≤ R.height := Finset.le_sup hC

/-- Every Räcke decomposition induces a cut-based congestion bound with the same ratio. -/
theorem hasCutCongestion (R : G.RackeDecomposition) : R.routing.HasCutCongestion R.congestion :=
  ⟨R.congestion_nonneg, fun D L hD hL hcut x y ↦ R.edgeLoad_le D L hD hL (fun C hC ↦ by
    by_cases huniv : C = Finset.univ
    · simp [huniv]
    · exact hcut C (R.nonempty_of_mem C hC) (by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
        exact huniv h)) x y⟩

/-- In a `k`-edge-connected graph (`0 < k`), a uniform bound `M` on proper cluster cuts yields
edge load at most `R.congestion * (M / k)`. -/
theorem edgeLoad_le_of_isEdgeConnected (R : G.RackeDecomposition) {k : ℕ} (hk : 0 < k)
    (hconn : G.IsEdgeConnected k) {D : V → V → ℝ} (hD : ∀ u v, 0 ≤ D u v) {M : ℝ} (hM : 0 ≤ M)
    (hcut : ∀ C ∈ R.clusters, C ≠ Finset.univ → cutDemand D C ≤ M) (x y : V) :
    R.routing.edgeLoad D x y ≤ R.congestion * (M / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine R.edgeLoad_le D (M / (k : ℝ)) hD (div_nonneg hM hkpos.le) (fun C hC ↦ ?_) x y
  by_cases huniv : C = Finset.univ
  · simp [huniv]
  · have hcompl : Cᶜ.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
      exact huniv h
    have hbd : (k : ℝ) ≤ ((G.edgeBoundaryFinset C).card : ℝ) := Nat.cast_le.mpr
      ((isEdgeConnected_iff_forall_card_edgeBoundaryFinset.mp hconn) C
        (R.nonempty_of_mem C hC) hcompl)
    calc cutDemand D C ≤ M := hcut C hC huniv
      _ = (M / (k : ℝ)) * (k : ℝ) := by field_simp [hkpos.ne']
      _ ≤ (M / (k : ℝ)) * ((G.edgeBoundaryFinset C).card : ℝ) :=
        mul_le_mul_of_nonneg_left hbd (div_nonneg hM hkpos.le)

/-- `r`-ratio-balancedness: every strict subcluster has size `≤ r` times any strict ancestor. -/
@[expose] def IsRatioBalanced (R : G.RackeDecomposition) (r : ℝ) : Prop :=
  ∀ C₁ ∈ R.clusters, ∀ C₂ ∈ R.clusters, C₁ ⊂ C₂ → (C₁.card : ℝ) ≤ r * (C₂.card : ℝ)

/-- Definitional expansion of `RackeDecomposition.IsRatioBalanced`. -/
theorem isRatioBalanced_def (R : G.RackeDecomposition) (r : ℝ) :
    R.IsRatioBalanced r ↔
      ∀ C₁ ∈ R.clusters, ∀ C₂ ∈ R.clusters, C₁ ⊂ C₂ → (C₁.card : ℝ) ≤ r * (C₂.card : ℝ) := Iff.rfl

/-- The unique smallest cluster in `R.clusters` containing both `u` and `v`. -/
noncomputable def lca (R : G.RackeDecomposition) (u v : V) : Finset V :=
  (Finset.exists_min_image (R.clusters.filter fun C ↦ u ∈ C ∧ v ∈ C) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨R.univ_mem ⟨u, Finset.mem_univ u⟩, Finset.mem_univ u, Finset.mem_univ v⟩⟩).choose

private lemma lca_spec (R : G.RackeDecomposition) (u v : V) :
    (R.lca u v ∈ R.clusters ∧ u ∈ R.lca u v ∧ v ∈ R.lca u v) ∧
      ∀ C ∈ R.clusters, u ∈ C → v ∈ C → (R.lca u v).card ≤ C.card := by
  have h := (Finset.exists_min_image (R.clusters.filter fun C ↦ u ∈ C ∧ v ∈ C) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨R.univ_mem ⟨u, Finset.mem_univ u⟩, Finset.mem_univ u, Finset.mem_univ v⟩⟩).choose_spec
  exact ⟨Finset.mem_filter.mp h.1, fun C hC hu hv ↦ h.2 C (Finset.mem_filter.mpr ⟨hC, hu, hv⟩)⟩

/-- `R.lca u v` belongs to `R.clusters`. -/
theorem lca_mem (R : G.RackeDecomposition) (u v : V) : R.lca u v ∈ R.clusters :=
  (R.lca_spec u v).1.1

/-- `u` belongs to `R.lca u v`. -/
theorem left_mem_lca (R : G.RackeDecomposition) (u v : V) : u ∈ R.lca u v := (R.lca_spec u v).1.2.1

/-- `v` belongs to `R.lca u v`. -/
theorem right_mem_lca (R : G.RackeDecomposition) (u v : V) : v ∈ R.lca u v := (R.lca_spec u v).1.2.2

/-- Every cluster containing both `u` and `v` contains `R.lca u v`. -/
theorem lca_subset (R : G.RackeDecomposition) {u v : V} {C : Finset V} (hC : C ∈ R.clusters)
    (hu : u ∈ C) (hv : v ∈ C) : R.lca u v ⊆ C := by
  rcases R.laminar (R.lca u v) (R.lca_mem u v) C hC with hdisj | hsub | hsup
  · exact (Finset.disjoint_left.mp hdisj (R.left_mem_lca u v) hu).elim
  · exact hsub
  · exact (Finset.eq_of_subset_of_card_le hsup ((R.lca_spec u v).2 C hC hu hv)).symm.subset

/-- The least common ancestor of `u` with itself is `{u}`. -/
@[simp, grind =] theorem lca_self (R : G.RackeDecomposition) (u : V) : R.lca u u = {u} :=
  Finset.Subset.antisymm
    (R.lca_subset (R.singleton_mem u) (Finset.mem_singleton_self u) (Finset.mem_singleton_self u))
    (Finset.singleton_subset_iff.mpr (R.left_mem_lca u u))

/-- LCA locality: every template `flow u v` is supported inside `R.lca u v`. -/
@[expose] def IsLCALocal (R : G.RackeDecomposition) : Prop :=
  ∀ u v x y, R.routing.flow u v x y ≠ 0 → x ∈ R.lca u v ∧ y ∈ R.lca u v

/-- Definitional expansion of `RackeDecomposition.IsLCALocal`. -/
theorem isLCALocal_def (R : G.RackeDecomposition) :
    R.IsLCALocal ↔ ∀ u v x y, R.routing.flow u v x y ≠ 0 → x ∈ R.lca u v ∧ y ∈ R.lca u v := Iff.rfl

/-- At most `R.height + 1` clusters in `R` contain both `x` and `y`. -/
theorem card_clusters_containing_pair_le (R : G.RackeDecomposition) (x y : V) :
    (R.clusters.filter fun C ↦ x ∈ C ∧ y ∈ C).card ≤ R.height + 1 := by
  have hsub : (R.clusters.filter fun C ↦ x ∈ C ∧ y ∈ C) ⊆
      insert (R.lca x y) (R.clusters.filter fun A ↦ R.lca x y ⊂ A) := fun C hC ↦ by
    simp only [Finset.mem_filter] at hC; rw [Finset.mem_insert, Finset.mem_filter]
    exact (R.lca_subset hC.1 hC.2.1 hC.2.2).eq_or_ssubset.imp Eq.symm (⟨hC.1, ·⟩)
  exact ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans
    (Nat.add_le_add_right (R.clusterDepth_le_height (R.lca_mem x y)) 1)

/-- Under LCA locality, routing a demand supported in `C ∈ R.clusters` vanishes outside `C × C`. -/
theorem IsLCALocal.routeMatrix_eq_zero_of_not_mem {R : G.RackeDecomposition} (hloc : R.IsLCALocal)
    {C : Finset V} (hC : C ∈ R.clusters) {D : V → V → ℝ}
    (hsupp : ∀ u v, D u v ≠ 0 → u ∈ C ∧ v ∈ C) {x y : V} (hnot : ¬(x ∈ C ∧ y ∈ C)) :
    R.routing.routeMatrix D x y = 0 :=
  Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
    by_cases hD : D u v = 0
    · simp [hD]
    · obtain ⟨hu, hv⟩ := hsupp u v hD
      have hf : R.routing.flow u v x y = 0 := by
        by_contra hne; obtain ⟨hx, hy⟩ := hloc u v x y hne
        exact hnot ⟨R.lca_subset hC hu hv hx, R.lca_subset hC hu hv hy⟩
      simp [hf]

/-- Hub-flow LCA decomposition: `flow u v = hub u (R.lca u v) - hub v (R.lca u v)`. -/
@[expose] def HasHubFlowDecomposition (R : G.RackeDecomposition) : Prop :=
  ∃ hub : V → Finset V → V → V → ℝ,
    ∀ u v, R.routing.flow u v = hub u (R.lca u v) - hub v (R.lca u v)

/-- Definitional expansion of `RackeDecomposition.HasHubFlowDecomposition`. -/
theorem hasHubFlowDecomposition_def (R : G.RackeDecomposition) :
    R.HasHubFlowDecomposition ↔
      ∃ hub : V → Finset V → V → V → ℝ,
        ∀ u v, R.routing.flow u v = hub u (R.lca u v) - hub v (R.lca u v) := Iff.rfl

end RackeDecomposition

/-- Predicate asserting that `G` admits a Räcke decomposition of height `≤ h` and congestion
`≤ α`. -/
@[expose] def HasRackeDecomposition (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ) (α : ℝ) :
    Prop := ∃ R : G.RackeDecomposition, R.height ≤ h ∧ R.congestion ≤ α

/-- Definitional expansion of `SimpleGraph.HasRackeDecomposition`. -/
theorem hasRackeDecomposition_def (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ) (α : ℝ) :
    G.HasRackeDecomposition h α ↔ ∃ R : G.RackeDecomposition, R.height ≤ h ∧ R.congestion ≤ α :=
  Iff.rfl

/-- Monotonicity of `HasRackeDecomposition` in the height and congestion bounds. -/
theorem HasRackeDecomposition.mono {G : SimpleGraph V} [DecidableRel G.Adj] {h₁ h₂ : ℕ}
    {α₁ α₂ : ℝ} (hG : G.HasRackeDecomposition h₁ α₁) (hh : h₁ ≤ h₂) (hα : α₁ ≤ α₂) :
    G.HasRackeDecomposition h₂ α₂ :=
  let ⟨R, hRh, hRα⟩ := hG; ⟨R, hRh.trans hh, hRα.trans hα⟩

/-- Canonical Harrelson--Hildrum--Rao (`[HHR03]`) oblivious-routing predicate: `0 < C` and `G`
admits a `3/4`-balanced, LCA-local Räcke decomposition of height `≤ C * log (|V| + 2)` and
congestion `≤ C * (log (|V| + 2)) ^ 2 * log (log (|V| + 2) + 2)`. -/
@[expose] def AdmitsHHRRackeRouting (C : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  0 < C ∧ ∃ R : G.RackeDecomposition,
    R.IsRatioBalanced (3 / 4) ∧ R.IsLCALocal ∧
    (R.height : ℝ) ≤ C * Real.log ((Fintype.card V : ℝ) + 2) ∧
    R.congestion ≤ C * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
      Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2)

/-- Definitional expansion of `SimpleGraph.AdmitsHHRRackeRouting`. -/
theorem admitsHHRRackeRouting_def (C : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.AdmitsHHRRackeRouting C ↔
      0 < C ∧ ∃ R : G.RackeDecomposition,
        R.IsRatioBalanced (3 / 4) ∧ R.IsLCALocal ∧
        (R.height : ℝ) ≤ C * Real.log ((Fintype.card V : ℝ) + 2) ∧
        R.congestion ≤ C * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 2 *
          Real.log (Real.log ((Fintype.card V : ℝ) + 2) + 2) := Iff.rfl

end RackeDecomposition

end SimpleGraph
