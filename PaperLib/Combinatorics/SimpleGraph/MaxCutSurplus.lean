/-
Copyright (c) 2026 Formalized Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import PaperLib.LinearAlgebra.Matrix.FactorizationNorm
import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Maximum Cut Surplus, the Erdős–Gyárfás–Kohayakawa Bound, and Graph Energy

This file formalizes fundamental extremal and spectral bounds on the maximum cut surplus of finite
simple graphs under standard Lean axioms:

1. **Maximum cut and MaxCut surplus**: `cutCard`, `maxCut`, and
   `cutSurplus G = maxCut G - |E(G)| / 2`, including nonnegativity, vertex-disjoint induced-subgraph
   superadditivity (`sum_cutSurplus_induce_le`), and isolated-vertex invariance.
2. **Erdős–Gyárfás–Kohayakawa theorem (1997)**: every finite simple graph on `n` vertices without
   isolated vertices satisfies `n / 6 ≤ cutSurplus G`.
3. **Graph energy lower bound on MaxCut surplus**: using Goemans–Williamson Gaussian random
   hyperplane rounding (`Cslib.Algorithms.Lean.MaxCut`) applied to the negative spectral projector
   of the adjacency matrix together with the Erdős–Gyárfás–Kohayakawa bound,
   `graphEnergy G / 40 ≤ cutSurplus G` for every finite simple graph `G`.

## Main definitions

* `PaperLib.SimpleGraph.isCutSym2`: predicate that an unordered pair is separated by a bipartition.
* `PaperLib.SimpleGraph.edgeCutSign`: signed `+1`/`-1` cut contribution of an unordered pair.
* `PaperLib.SimpleGraph.cutCard`: number of edges of `G` crossing a bipartition `V → Bool`.
* `PaperLib.SimpleGraph.maxCut`: maximum cut size of a finite simple graph `G`.
* `PaperLib.SimpleGraph.cutSurplus`: maximum cut surplus `maxCut G - |E(G)| / 2`.
* `PaperLib.SimpleGraph.graphEnergy`: graph energy `‖A_G‖_tr` (sum of absolute eigenvalues of the
  adjacency matrix).

## Main results

* `PaperLib.SimpleGraph.cutSurplus_nonneg`: `0 ≤ cutSurplus G`.
* `PaperLib.SimpleGraph.sum_cutSurplus_induce_le`: superadditivity of `cutSurplus` over pairwise
  disjoint vertex subsets.
* `PaperLib.SimpleGraph.card_div_six_le_cutSurplus`: Erdős–Gyárfás–Kohayakawa lower bound
  `|V| / 6 ≤ cutSurplus G` for graphs without isolated vertices.
* `PaperLib.SimpleGraph.graphEnergy_eq_sum_abs_eigenvalues`: spectral formula for `graphEnergy`.
* `PaperLib.SimpleGraph.graphEnergy_div_forty_le_cutSurplus`: `graphEnergy G / 40 ≤ cutSurplus G`.

## References

* P. Erdős, A. Gyárfás, and Y. Kohayakawa, *The size of the largest bipartite subgraphs*, Discrete
  Math. 177 (1997), no. 1–3, 267–271, DOI: `10.1016/S0012-365X(97)00004-6`.
* V. Nikiforov, *Max k-cut and the smallest eigenvalue*, Linear Algebra Appl. 504 (2016), 462–467,
  DOI: `10.1016/j.laa.2016.04.017`.
-/

public section

open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace PaperLib
namespace SimpleGraph

variable {V : Type*}

/-! ### Cut size, maximum cut, and MaxCut surplus -/

/-- Whether an unordered vertex pair `e : Sym2 V` is separated by `side : V → Bool`. -/
def isCutSym2 (side : V → Bool) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ side u ≠ side v, fun _ _ ↦ propext ne_comm⟩

@[simp]
theorem isCutSym2_mk (side : V → Bool) (u v : V) :
    isCutSym2 side s(u, v) ↔ side u ≠ side v :=
  Iff.rfl

instance instDecidablePredIsCutSym2 (side : V → Bool) : DecidablePred (isCutSym2 side) :=
  fun e ↦ Sym2.recOnSubsingleton e fun u v ↦ inferInstanceAs (Decidable (side u ≠ side v))

/-- The number of edges of a finite simple graph `G` crossing the bipartition `side : V → Bool`. -/
def cutCard [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool) : ℕ :=
  (G.edgeFinset.filter (isCutSym2 side)).card

/-- Composing a cut with Boolean negation preserves `cutCard`. -/
@[simp]
theorem cutCard_not [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) :
    cutCard G (fun v ↦ !(side v)) = cutCard G side := by
  unfold cutCard
  congr 1; ext e
  refine Sym2.inductionOn e fun u v ↦ ?_
  simp only [Finset.mem_filter, isCutSym2_mk]
  cases side u <;> cases side v <;> simp

/-- For a subset `X : Finset V`, `cutCard G (fun v ↦ decide (v ∈ X))` equals the number of edges
between `X` and `Xᶜ`. -/
theorem cutCard_decide_mem [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) :
    cutCard G (fun v ↦ decide (v ∈ X)) =
      ((X ×ˢ Xᶜ).filter fun p : V × V ↦ G.Adj p.1 p.2).card := by
  unfold cutCard
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    simp [_root_.SimpleGraph.mem_edgeFinset, hp.2, hp.1.1, hp.1.2]
  · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (h₁.1.2 h₂.1.1).elim
  · intro e he
    refine Sym2.inductionOn e (fun u v huv ↦ ?_) he
    simp only [Finset.mem_filter, _root_.SimpleGraph.mem_edgeFinset, isCutSym2_mk, ne_eq,
      decide_eq_decide] at huv
    by_cases hu : u ∈ X
    · have hv : v ∉ X := fun hv ↦ huv.2 (iff_of_true hu hv)
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_compl.mpr hv⟩,
        huv.1⟩, rfl⟩
    · have hv : v ∈ X := of_not_not fun hv ↦ huv.2 (iff_of_false hu hv)
      exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_compl.mpr hu⟩,
        huv.1.symm⟩, Sym2.eq_swap⟩

/-- Twice `cutCard G side` equals the number of ordered adjacent pairs separated by `side`. -/
theorem two_mul_cutCard [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) :
    2 * cutCard G side =
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ side u ≠ side v then 1 else 0 := by
  classical
  let X : Finset V := Finset.univ.filter fun v ↦ side v = true
  have hside : side = fun v ↦ decide (v ∈ X) := by
    ext v; simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]; cases side v <;> simp
  rw [hside, cutCard_decide_mem]
  let P := (Finset.univ ×ˢ Finset.univ : Finset (V × V)).filter fun p : V × V ↦
    G.Adj p.1 p.2 ∧ (decide (p.1 ∈ X) ≠ decide (p.2 ∈ X))
  let P₁ := (X ×ˢ Xᶜ).filter fun p : V × V ↦ G.Adj p.1 p.2
  let P₂ := (Xᶜ ×ˢ X).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hpart : P = P₁ ∪ P₂ := by
    ext ⟨u, v⟩
    simp only [P, P₁, P₂, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, Finset.mem_compl, true_and]
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv]
  have hdisj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun ⟨u, _⟩ h1 h2 ↦
    (Finset.mem_compl.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1)
      (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
  have hswap : P₂.card = P₁.card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun ⟨u, v⟩ h ↦ by
        simp only [P₁, P₂, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨u, v⟩ h ↦ ⟨(v, u), by
        simp only [P₁, P₂, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩, rfl⟩)
  have hPsum : P.card =
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ decide (u ∈ X) ≠ decide (v ∈ X) then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_product]
  rw [← hPsum, hpart, Finset.card_union_of_disjoint hdisj, hswap, two_mul]

/-- The maximum cut size `maxCut G` of a finite simple graph `G`. -/
noncomputable def maxCut [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℕ := by
  classical exact Finset.univ.sup (cutCard G)

/-- Every bipartition `side : V → Bool` achieves cut size at most `maxCut G`. -/
theorem cutCard_le_maxCut [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) :
    cutCard G side ≤ maxCut G := by
  classical exact Finset.le_sup (f := cutCard G) (Finset.mem_univ side)

/-- Some bipartition `side : V → Bool` attains `maxCut G`. -/
theorem exists_cutCard_eq_maxCut [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ∃ side : V → Bool, cutCard G side = maxCut G := by
  classical
  obtain ⟨side, _, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (cutCard G)
  exact ⟨side, h.symm⟩

/-- The maximum cut surplus `sp(G) = maxCut G - |E(G)| / 2` of a finite simple graph `G`. -/
noncomputable def cutSurplus [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (maxCut G : ℝ) - (G.edgeFinset.card : ℝ) / 2

/-- Signed edge contribution `+1` (crossing) or `-1` (monochromatic) of a cut `side`. -/
def edgeCutSign (side : V → Bool) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ if side u ≠ side v then 1 else -1,
    fun u v ↦ by dsimp; by_cases h : side u = side v <;> simp [h, eq_comm]⟩

@[simp]
theorem edgeCutSign_mk (side : V → Bool) (u v : V) :
    edgeCutSign side s(u, v) = if side u ≠ side v then 1 else -1 := by
  rfl

/-- Twice the surplus of a specific cut `side` equals `∑ e ∈ G.edgeFinset, edgeCutSign side e`. -/
theorem two_mul_cutCard_sub_card_edges [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) :
    2 * (cutCard G side : ℝ) - (G.edgeFinset.card : ℝ) =
      ∑ e ∈ G.edgeFinset, edgeCutSign side e := by
  have heq : ∀ e ∈ G.edgeFinset,
      edgeCutSign side e = 2 * (if isCutSym2 side e then (1 : ℝ) else 0) - 1 := by
    intro e _; refine Sym2.inductionOn e fun u v ↦ ?_
    by_cases h : side u ≠ side v <;> simp [h]; norm_num
  rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  simp [cutCard]

/-- Lower bound on `cutSurplus G` from the signed edge sum of any bipartition `side`. -/
theorem le_two_mul_cutSurplus_of_side [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) :
    (∑ e ∈ G.edgeFinset, edgeCutSign side e) ≤ 2 * cutSurplus G := by
  rw [← two_mul_cutCard_sub_card_edges]
  have hle : (cutCard G side : ℝ) ≤ (maxCut G : ℝ) := by exact_mod_cast cutCard_le_maxCut G side
  unfold cutSurplus; linarith

/-- Attainment of `2 * cutSurplus G` by the signed edge sum of an optimal bipartition. -/
theorem exists_side_sum_edgeCutSign_eq [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ side : V → Bool, (∑ e ∈ G.edgeFinset, edgeCutSign side e) = 2 * cutSurplus G := by
  obtain ⟨side, hside⟩ := exists_cutCard_eq_maxCut G
  refine ⟨side, ?_⟩
  rw [← two_mul_cutCard_sub_card_edges, hside]
  unfold cutSurplus; ring

private theorem sum_bool_fun_edgeCutSign [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    (∑ c : V → Bool, edgeCutSign c s(u, v)) = 0 := by
  let flip : (V → Bool) ≃ (V → Bool) :=
    { toFun := fun c ↦ Function.update c u (!(c u))
      invFun := fun c ↦ Function.update c u (!(c u))
      left_inv := fun c ↦ by ext x; by_cases hx : x = u <;> simp [hx]
      right_inv := fun c ↦ by ext x; by_cases hx : x = u <;> simp [hx] }
  have hneg : ∀ c : V → Bool, edgeCutSign (flip c) s(u, v) = -edgeCutSign c s(u, v) := fun c ↦ by
    simp only [flip, Equiv.coe_fn_mk, edgeCutSign_mk, Function.update_self,
      Function.update_of_ne huv.symm]
    cases c u <;> cases c v <;> simp
  have hsum : (∑ c : V → Bool, edgeCutSign c s(u, v)) =
      -(∑ c : V → Bool, edgeCutSign c s(u, v)) := by
    conv_lhs => rw [← flip.sum_comp]
    simp only [hneg, Finset.sum_neg_distrib]
  linarith

/-- Every finite graph satisfies `0 ≤ cutSurplus G` (equivalently `maxCut G ≥ |E(G)| / 2`). -/
theorem cutSurplus_nonneg [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ cutSurplus G := by
  classical
  have havg : (∑ c : V → Bool, ∑ e ∈ G.edgeFinset, edgeCutSign c e) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    refine Sym2.inductionOn e (fun u v huv ↦ ?_) he
    exact sum_bool_fun_edgeCutSign (_root_.SimpleGraph.mem_edgeFinset.mp huv).ne
  have hle : (0 : ℝ) ≤ (Fintype.card (V → Bool) : ℝ) * (2 * cutSurplus G) := by
    rw [← havg]
    simpa using Finset.sum_le_card_nsmul Finset.univ
      (fun c : V → Bool ↦ ∑ e ∈ G.edgeFinset, edgeCutSign c e) (2 * cutSurplus G)
      fun c _ ↦ le_two_mul_cutSurplus_of_side G c
  have hpos : (0 : ℝ) < Fintype.card (V → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hle' : (Fintype.card (V → Bool) : ℝ) * 0 ≤
      (Fintype.card (V → Bool) : ℝ) * (2 * cutSurplus G) := by rwa [mul_zero]
  linarith [le_of_mul_le_mul_left hle' hpos]

/-- Embedding induced-subgraph edges into `G.edgeFinset` preserves `edgeCutSign`. -/
private theorem sum_edgeCutSign_induce [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] (side : S → Bool) :
    (∑ e ∈ (G.induce (S : Set V)).edgeFinset, edgeCutSign side e) =
      ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ S),
        Sym2.lift ⟨fun u v ↦
          if hu : u ∈ S then if hv : v ∈ S then
            if side ⟨u, hu⟩ ≠ side ⟨v, hv⟩ then (1 : ℝ) else -1
          else 0 else 0,
          fun u v ↦ by
            dsimp
            by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, ne_comm]⟩ e := by
  refine Finset.sum_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_ ?_
  · intro e he
    refine Sym2.inductionOn e (fun u v huv ↦ ?_) he
    have hadj : G.Adj u.1 v.1 := _root_.SimpleGraph.mem_edgeFinset.mp huv
    refine Finset.mem_filter.mpr ⟨_root_.SimpleGraph.mem_edgeFinset.mpr hadj, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> exact Subtype.prop _
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    refine Sym2.inductionOn e (fun u v huv ↦ ?_) he
    obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp huv
    have hu : u ∈ S := hmem u (Sym2.mem_mk_left u v)
    have hv : v ∈ S := hmem v (Sym2.mem_mk_right u v)
    have hadj' : (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
      _root_.SimpleGraph.mem_edgeFinset.mp hadj
    exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), _root_.SimpleGraph.mem_edgeFinset.mpr hadj', rfl⟩
  · intro e _
    refine Sym2.inductionOn e fun u v ↦ ?_
    simp

/-- Superadditivity of `cutSurplus` over pairwise disjoint induced subgraphs: if `S : ι → Finset V`
are pairwise disjoint, then `∑ k, cutSurplus (G.induce (S k)) ≤ cutSurplus G`. -/
theorem sum_cutSurplus_induce_le {ι : Type*} [Fintype ι] [Fintype V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : ι → Finset V)
    [∀ k, DecidableRel (G.induce (S k : Set V)).Adj]
    (hdisj : Pairwise fun k l ↦ Disjoint (S k) (S l)) :
    (∑ k : ι, cutSurplus (G.induce (S k : Set V))) ≤ cutSurplus G := by
  classical
  have hopt : ∀ k : ι, ∃ sk : S k → Bool,
      (∑ e ∈ (G.induce (S k : Set V)).edgeFinset, edgeCutSign sk e) =
        2 * cutSurplus (G.induce (S k : Set V)) :=
    fun k ↦ exists_side_sum_edgeCutSign_eq (G.induce (S k : Set V))
  choose sk hsk using hopt
  let Ω := (ι → Bool) × (V → Bool)
  let mkSide : Ω → V → Bool := fun ω v ↦
    if h : ∃ k : ι, v ∈ S k then xor (ω.1 (Classical.choose h)) (sk (Classical.choose h)
      ⟨v, Classical.choose_spec h⟩)
    else ω.2 v
  have hmk_mem : ∀ (ω : Ω) (k : ι) {v : V} (hv : v ∈ S k),
      mkSide ω v = xor (ω.1 k) (sk k ⟨v, hv⟩) := by
    intro ω k v hv
    have hex : ∃ l : ι, v ∈ S l := ⟨k, hv⟩
    have heq : Classical.choose hex = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) hv
    simp only [mkSide, hex, ↓reduceDIte]
    subst heq; rfl
  let E_in : ι → Finset (Sym2 V) := fun k ↦ G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S k
  have hEin_disj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint E_in := by
    intro k _ l _ hkl
    refine Finset.disjoint_left.mpr fun e hk hl ↦ ?_
    refine Sym2.inductionOn e (fun u v h1 h2 ↦ ?_) hk hl
    exact Finset.disjoint_left.mp (hdisj hkl)
      ((Finset.mem_filter.mp h1).2 u (Sym2.mem_mk_left u v))
      ((Finset.mem_filter.mp h2).2 u (Sym2.mem_mk_left u v))
  let E_all : Finset (Sym2 V) := Finset.univ.biUnion E_in
  have hsub : E_all ⊆ G.edgeFinset := Finset.biUnion_subset.mpr fun k _ ↦ Finset.filter_subset _ _
  let E_out : Finset (Sym2 V) := G.edgeFinset \ E_all
  have hin_val : ∀ (ω : Ω) (k : ι),
      (∑ e ∈ E_in k, edgeCutSign (mkSide ω) e) = 2 * cutSurplus (G.induce (S k : Set V)) := by
    intro ω k
    rw [← hsk k, sum_edgeCutSign_induce]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    refine Sym2.inductionOn e (fun u v huv ↦ ?_) he
    have hmem := (Finset.mem_filter.mp huv).2
    have hu : u ∈ S k := hmem u (Sym2.mem_mk_left u v)
    have hv : v ∈ S k := hmem v (Sym2.mem_mk_right u v)
    simp only [edgeCutSign_mk, Sym2.lift_mk, hu, hv, ↓reduceDIte, hmk_mem ω k hu,
      hmk_mem ω k hv]
    cases ω.1 k <;> cases sk k ⟨u, hu⟩ <;> cases sk k ⟨v, hv⟩ <;> simp
  have hout_zero : ∀ e ∈ E_out, (∑ ω : Ω, edgeCutSign (mkSide ω) e) = 0 := by
    intro e he
    refine Sym2.inductionOn e (fun u v huv ↦ ?_) he
    obtain ⟨hadj, hnot⟩ := Finset.mem_sdiff.mp huv
    have hne : u ≠ v := (_root_.SimpleGraph.mem_edgeFinset.mp hadj).ne
    have hflip_zero : ∀ (φ : Ω ≃ Ω),
        (∀ ω, edgeCutSign (mkSide (φ ω)) s(u, v) = -edgeCutSign (mkSide ω) s(u, v)) →
        (∑ ω : Ω, edgeCutSign (mkSide ω) s(u, v)) = 0 := fun φ hφ ↦ by
      have h : (∑ ω : Ω, edgeCutSign (mkSide ω) s(u, v)) =
          -(∑ ω : Ω, edgeCutSign (mkSide ω) s(u, v)) := by
        conv_lhs => rw [← φ.sum_comp]
        simp only [hφ, Finset.sum_neg_distrib]
      linarith
    by_cases hu : ∃ k, u ∈ S k
    · obtain ⟨k, huk⟩ := hu
      have hvk : v ∉ S k := fun hvk ↦ hnot <| Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hadj, fun x hx ↦ by
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩⟩
      let φ : Ω ≃ Ω :=
        { toFun := fun ω ↦ (Function.update ω.1 k (!(ω.1 k)), ω.2)
          invFun := fun ω ↦ (Function.update ω.1 k (!(ω.1 k)), ω.2)
          left_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ext x; by_cases hx : x = k <;> simp [hx]) rfl
          right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ext x; by_cases hx : x = k <;> simp [hx]) rfl }
      refine hflip_zero φ fun ω ↦ ?_
      have hu_eq : mkSide (φ ω) u = !(mkSide ω u) := by
        rw [hmk_mem (φ ω) k huk, hmk_mem ω k huk]
        simp only [φ, Equiv.coe_fn_mk, Function.update_self]
        cases ω.1 k <;> cases sk k ⟨u, huk⟩ <;> rfl
      have hv_eq : mkSide (φ ω) v = mkSide ω v := by
        by_cases hv : ∃ l, v ∈ S l
        · obtain ⟨l, hvl⟩ := hv
          have hlk : l ≠ k := fun h ↦ hvk (h ▸ hvl)
          rw [hmk_mem (φ ω) l hvl, hmk_mem ω l hvl]
          simp [φ, Function.update_of_ne hlk]
        · simp [mkSide, hv, φ]
      simp only [edgeCutSign_mk, hu_eq, hv_eq]
      cases mkSide ω u <;> cases mkSide ω v <;> simp
    · let φ : Ω ≃ Ω :=
        { toFun := fun ω ↦ (ω.1, Function.update ω.2 u (!(ω.2 u)))
          invFun := fun ω ↦ (ω.1, Function.update ω.2 u (!(ω.2 u)))
          left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (by ext x; by_cases hx : x = u <;> simp [hx])
          right_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (by ext x; by_cases hx : x = u <;> simp [hx]) }
      refine hflip_zero φ fun ω ↦ ?_
      have hu_eq : mkSide (φ ω) u = !(mkSide ω u) := by
        simp only [mkSide, hu, ↓reduceDIte, φ, Equiv.coe_fn_mk, Function.update_self]
      have hv_eq : mkSide (φ ω) v = mkSide ω v := by
        by_cases hv : ∃ l, v ∈ S l
        · obtain ⟨l, hvl⟩ := hv
          rw [hmk_mem (φ ω) l hvl, hmk_mem ω l hvl]; rfl
        · simp only [mkSide, hv, ↓reduceDIte, φ, Equiv.coe_fn_mk, Function.update_of_ne hne.symm]
      simp only [edgeCutSign_mk, hu_eq, hv_eq]
      cases mkSide ω u <;> cases mkSide ω v <;> simp
  have htotal : (∑ ω : Ω, ∑ e ∈ G.edgeFinset, edgeCutSign (mkSide ω) e) =
      (Fintype.card Ω : ℝ) * (2 * ∑ k : ι, cutSurplus (G.induce (S k : Set V))) := by
    have hsplit : ∀ ω : Ω, (∑ e ∈ G.edgeFinset, edgeCutSign (mkSide ω) e) =
        (2 * ∑ k : ι, cutSurplus (G.induce (S k : Set V))) +
          ∑ e ∈ E_out, edgeCutSign (mkSide ω) e := fun ω ↦ by
      rw [← Finset.sum_sdiff hsub, Finset.sum_biUnion hEin_disj]
      simp only [hin_val ω, ← Finset.mul_sum]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hz : (∑ ω : Ω, ∑ e ∈ E_out, edgeCutSign (mkSide ω) e) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero hout_zero
    rw [hz, add_zero]
  have hbound : (Fintype.card Ω : ℝ) * (2 * ∑ k : ι, cutSurplus (G.induce (S k : Set V))) ≤
      (Fintype.card Ω : ℝ) * (2 * cutSurplus G) := by
    rw [← htotal]
    simpa using Finset.sum_le_card_nsmul Finset.univ
      (fun ω : Ω ↦ ∑ e ∈ G.edgeFinset, edgeCutSign (mkSide ω) e) (2 * cutSurplus G)
      fun ω _ ↦ le_two_mul_cutSurplus_of_side G (mkSide ω)
  have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have h2 := le_of_mul_le_mul_left hbound hpos
  linarith

/-- Removing vertices of degree zero leaves `cutSurplus` unchanged. -/
theorem cutSurplus_induce_eq_of_forall_notMem_degree_zero [Fintype V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj]
    (hiso : ∀ v : V, v ∉ S → G.degree v = 0) :
    cutSurplus (G.induce (S : Set V)) = cutSurplus G := by
  classical
  have hall_in : G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ S) = G.edgeFinset :=
    Finset.filter_eq_self.mpr fun e he v hv ↦ by
      by_contra hnot
      refine Sym2.inductionOn e (fun a b hab hmem ↦ ?_) he hv
      have hadj : G.Adj a b := _root_.SimpleGraph.mem_edgeFinset.mp hab
      rcases Sym2.mem_iff.mp hmem with hva | hvb
      · subst hva
        have hdeg := hiso v hnot
        rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hdeg
        exact Finset.notMem_empty b (hdeg ▸ (_root_.SimpleGraph.mem_neighborFinset G v b).mpr hadj)
      · subst hvb
        have hdeg := hiso v hnot
        rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hdeg
        exact Finset.notMem_empty a
          (hdeg ▸ (_root_.SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm)
  have hmatch : ∀ side : V → Bool,
      (∑ e ∈ (G.induce (S : Set V)).edgeFinset, edgeCutSign (fun x : S ↦ side x.1) e) =
        ∑ e ∈ G.edgeFinset, edgeCutSign side e := fun side ↦ by
    rw [sum_edgeCutSign_induce, hall_in]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hmem : ∀ v ∈ e, v ∈ S := (Finset.mem_filter.mp (hall_in ▸ he)).2
    refine Sym2.inductionOn e (fun u v hm ↦ ?_) hmem
    simp [hm u (Sym2.mem_mk_left u v), hm v (Sym2.mem_mk_right u v)]
  refine le_antisymm ?_ ?_
  · obtain ⟨sk, hsk⟩ := exists_side_sum_edgeCutSign_eq (G.induce (S : Set V))
    let side : V → Bool := fun v ↦ if h : v ∈ S then sk ⟨v, h⟩ else false
    have h1 : (fun x : S ↦ side x.1) = sk := funext fun x ↦ by simp [side, x.2]
    have hle := le_two_mul_cutSurplus_of_side G side
    rw [← hmatch side, h1, hsk] at hle
    linarith
  · obtain ⟨side, hside⟩ := exists_side_sum_edgeCutSign_eq G
    have hle := le_two_mul_cutSurplus_of_side (G.induce (S : Set V)) (fun x : S ↦ side x.1)
    rw [hmatch side, hside] at hle
    linarith

/-! ### Erdős–Gyárfás–Kohayakawa lower bound `sp(G) ≥ n / 6` -/

/-- Extending a bipartition `side` of `G` by assigning a vertex `u ∉ W` to its better side relative
to `W` preserves the signed edge sum inside `W` and contributes nonnegatively on edges between `u`
and `W`, gaining at least `+1` whenever `u` has an odd number of neighbors in `W`. -/
private theorem exists_bool_sum_neighbors_ge [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (u : V) (sW : V → Bool) :
    ∃ b : Bool,
      (if Odd (G.neighborFinset u ∩ W).card then (1 : ℝ) else 0) ≤
        ∑ w ∈ G.neighborFinset u ∩ W, (if b ≠ sW w then (1 : ℝ) else -1) := by
  let N := G.neighborFinset u ∩ W
  let f : Bool → ℝ := fun b ↦ ∑ w ∈ N, if b ≠ sW w then (1 : ℝ) else -1
  have hsum : f true + f false = 0 := by
    simp only [f, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun w _ ↦ by cases sW w <;> simp
  have hb : ∃ b : Bool, 0 ≤ f b := by
    by_cases h : 0 ≤ f true
    · exact ⟨true, h⟩
    · exact ⟨false, by linarith⟩
  obtain ⟨b, hfb⟩ := hb
  refine ⟨b, ?_⟩
  split_ifs with hodd
  · let A := N.filter fun w ↦ b ≠ sW w
    have hcard : (f b : ℝ) = 2 * (A.card : ℝ) - (N.card : ℝ) := by
      have heq : ∀ w ∈ N,
          (if b ≠ sW w then (1 : ℝ) else -1) = 2 * (if b ≠ sW w then (1 : ℝ) else 0) - 1 :=
        fun w _ ↦ by by_cases hw : b ≠ sW w <;> simp [hw]; norm_num
      simp only [f, A]
      rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
      simp
    obtain ⟨k, hk⟩ := hodd
    have hnat : k + 1 ≤ A.card := by
      have : (2 * (k : ℝ) + 1) ≤ 2 * (A.card : ℝ) := by
        have hN : (N.card : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
        linarith
      have hlt : 2 * k < 2 * A.card := by
        exact_mod_cast (show (2 * (k : ℝ)) < 2 * A.card by linarith)
      omega
    have hA : ((k : ℝ) + 1) ≤ (A.card : ℝ) := by exact_mod_cast hnat
    have hN : (N.card : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    linarith
  · exact hfb

/-- Partitioning `G.edgeFinset` between edges inside `W` and edges outside `W`. -/
private theorem sum_edgeCutSign_split_subset [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (W : Finset V)
    [DecidableRel (G.induce (W : Set V)).Adj] (side : V → Bool) :
    (∑ e ∈ G.edgeFinset, edgeCutSign side e) =
      (∑ e ∈ (G.induce (W : Set V)).edgeFinset, edgeCutSign (fun x : W ↦ side x.1) e) +
      (∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ ∀ v ∈ e, v ∈ W), edgeCutSign side e) := by
  have h1 := sum_edgeCutSign_induce G W (fun x : W ↦ side x.1)
  have h2 : (∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ W), edgeCutSign side e) =
      ∑ e ∈ (G.induce (W : Set V)).edgeFinset, edgeCutSign (fun x : W ↦ side x.1) e := by
    rw [h1]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    refine Sym2.inductionOn e (fun u v huv ↦ ?_) he
    have hm := (Finset.mem_filter.mp huv).2
    simp [hm u (Sym2.mem_mk_left u v), hm v (Sym2.mem_mk_right u v)]
  rw [← h2, Finset.sum_filter_add_sum_filter_not]

/-- One-vertex cut-surplus extension: for any `u : V`, setting `W = Finset.univ.erase u`,
`2 * cutSurplus (G.induce W) + (if Odd (G.degree u) then 1 else 0) ≤ 2 * cutSurplus G`. -/
private theorem two_mul_cutSurplus_erase_add_le [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (u : V)
    [DecidableRel (G.induce ((Finset.univ.erase u : Finset V) : Set V)).Adj] :
    2 * cutSurplus (G.induce ((Finset.univ.erase u : Finset V) : Set V)) +
      (if Odd (G.degree u) then (1 : ℝ) else 0) ≤ 2 * cutSurplus G := by
  let W : Finset V := Finset.univ.erase u
  obtain ⟨sk, hsk⟩ := exists_side_sum_edgeCutSign_eq (G.induce (W : Set V))
  let s0 : V → Bool := fun v ↦ if h : v ∈ W then sk ⟨v, h⟩ else false
  obtain ⟨b, hb⟩ := exists_bool_sum_neighbors_ge G W u s0
  let side : V → Bool := Function.update s0 u b
  have hW_eq : (fun x : W ↦ side x.1) = sk := funext fun x ↦ by
    have hne : x.1 ≠ u := Finset.ne_of_mem_erase x.2
    simp [side, s0, Function.update_of_ne hne, x.2]
  have hNW : G.neighborFinset u ∩ W = G.neighborFinset u :=
    Finset.inter_eq_left.mpr fun w hw ↦
      Finset.mem_erase.mpr ⟨((_root_.SimpleGraph.mem_neighborFinset G u w).mp hw).ne',
        Finset.mem_univ w⟩
  have hout : (∑ e ∈ G.edgeFinset.filter (fun e ↦ ¬ ∀ v ∈ e, v ∈ W), edgeCutSign side e) =
      ∑ w ∈ G.neighborFinset u ∩ W, (if b ≠ s0 w then (1 : ℝ) else -1) := by
    rw [hNW]
    symm
    refine Finset.sum_bij (fun w _ ↦ s(u, w)) ?_ ?_ ?_ ?_
    · intro w hw
      have hadj := (_root_.SimpleGraph.mem_neighborFinset G u w).mp hw
      exact Finset.mem_filter.mpr ⟨_root_.SimpleGraph.mem_edgeFinset.mpr hadj,
        fun h ↦ Finset.notMem_erase u Finset.univ (h u (Sym2.mem_mk_left u w))⟩
    · intro w₁ _ w₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      refine Sym2.inductionOn e (fun x y hxy ↦ ?_) he
      obtain ⟨hadj, hnot⟩ := Finset.mem_filter.mp hxy
      have hadj' : G.Adj x y := _root_.SimpleGraph.mem_edgeFinset.mp hadj
      by_cases hx : x = u
      · subst hx; exact ⟨y, (_root_.SimpleGraph.mem_neighborFinset G x y).mpr hadj', rfl⟩
      · have hy : y = u := by
          by_contra hy
          exact hnot fun z hz ↦ by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact Finset.mem_erase.mpr ⟨‹_›,
              Finset.mem_univ _⟩
        subst hy
        exact ⟨x, (_root_.SimpleGraph.mem_neighborFinset G y x).mpr hadj'.symm, Sym2.eq_swap⟩
    · intro w hw
      have hne : w ≠ u := ((_root_.SimpleGraph.mem_neighborFinset G u w).mp hw).ne'
      simp [side, Function.update_self, Function.update_of_ne hne]
  have hle := le_two_mul_cutSurplus_of_side G side
  rw [sum_edgeCutSign_split_subset G W side, hW_eq, hsk, hout] at hle
  have hb' : (if Odd (G.degree u) then (1 : ℝ) else 0) ≤
      ∑ w ∈ G.neighborFinset u ∩ W, if b ≠ s0 w then (1 : ℝ) else -1 := by
    simpa only [hNW, _root_.SimpleGraph.card_neighborFinset_eq_degree] using hb
  linarith

/-- Graph isomorphisms preserve `cutSurplus` (one-sided inequality suffices). -/
private theorem cutSurplus_le_of_equiv {A B : Type*} [Fintype A] [Fintype B]
    {H₁ : _root_.SimpleGraph A} {H₂ : _root_.SimpleGraph B}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (e : B ≃ A) (hadj : ∀ x y, H₂.Adj x y ↔ H₁.Adj (e x) (e y)) :
    cutSurplus H₁ ≤ cutSurplus H₂ := by
  obtain ⟨sw, hsw⟩ := exists_side_sum_edgeCutSign_eq H₁
  have hle := le_two_mul_cutSurplus_of_side H₂ (fun x ↦ sw (e x))
  have hsum : (∑ f ∈ H₂.edgeFinset, edgeCutSign (fun x ↦ sw (e x)) f) =
      ∑ f ∈ H₁.edgeFinset, edgeCutSign sw f :=
    Finset.sum_bij (fun f _ ↦ Sym2.map e f)
      (fun f hf ↦ Sym2.inductionOn f (fun a b hab ↦
        _root_.SimpleGraph.mem_edgeFinset.mpr ((hadj a b).mp
          (_root_.SimpleGraph.mem_edgeFinset.mp hab))) hf)
      (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
      (fun f hf ↦ Sym2.inductionOn f (fun a b hab ↦
        ⟨s(e.symm a, e.symm b), _root_.SimpleGraph.mem_edgeFinset.mpr
          ((hadj _ _).mpr (by simpa using _root_.SimpleGraph.mem_edgeFinset.mp hab)),
          by simp⟩) hf)
      (fun f _ ↦ Sym2.inductionOn f fun _ _ ↦ rfl)
  linarith

/-- Helper for Case 3a of Erdős–Gyárfás–Kohayakawa (`|L| ≥ 1`). -/
private theorem egk_even_case_pos {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {u v : V} {L W : Finset V} {n : ℕ}
    (huv : G.Adj u v) (hne_uv : u ≠ v) (huW : u ∉ W) (hvW : v ∉ W)
    (huL : u ∉ L) (hvL : v ∉ L) (hLW : Disjoint L W) (hL0 : L.card ≠ 0)
    (hcard_split : W.card + L.card + 2 = n)
    (hnot_W_iff : ∀ z : V, z ∉ W ↔ z = u ∨ z = v ∨ z ∈ L)
    (hL_adj : ∀ w ∈ L, G.Adj u w ∧ G.Adj v w ∧ ∀ z, G.Adj w z → z = u ∨ z = v)
    (hih : (W.card : ℝ) / 6 ≤ cutSurplus (G.induce (W : Set V))) :
    (n : ℝ) / 6 ≤ cutSurplus G := by
  classical
  obtain ⟨sk, hsk⟩ := exists_side_sum_edgeCutSign_eq (G.induce (W : Set V))
  let g : Bool → ℝ := fun b ↦
    (∑ w ∈ W.attach, if G.Adj u w.1 then (if b ≠ sk w then (1 : ℝ) else -1) else 0) +
    (∑ w ∈ W.attach, if G.Adj v w.1 then (if b ≠ sk w then (1 : ℝ) else -1) else 0)
  have hg_sum : g true + g false = 0 := by
    have h1 : ∀ a : V,
        (∑ w ∈ W.attach, if G.Adj a w.1 then (if true ≠ sk w then (1 : ℝ) else -1) else 0) +
        (∑ w ∈ W.attach, if G.Adj a w.1 then (if false ≠ sk w then (1 : ℝ) else -1) else 0) =
          0 := fun a ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases h : G.Adj a w.1 <;> [cases sk w <;> simp [h]; simp [h]]
    simp only [g]; linarith [h1 u, h1 v]
  obtain ⟨b, hgb⟩ : ∃ b : Bool, 0 ≤ g b := by
    by_cases h : 0 ≤ g true
    · exact ⟨true, h⟩
    · exact ⟨false, by linarith⟩
  let side : V → Bool := fun x ↦
    if h : x ∈ W then sk ⟨x, h⟩ else if x = u ∨ x = v then b else !b
  have hW_side : (fun x : W ↦ side x.1) = sk := funext fun x ↦ by simp [side, x.2]
  let E_out := G.edgeFinset.filter fun e ↦ ¬ ∀ z ∈ e, z ∈ W
  let E_uW := (G.neighborFinset u ∩ W).image fun w ↦ s(u, w)
  let E_vW := (G.neighborFinset v ∩ W).image fun w ↦ s(v, w)
  let E_uL := L.image fun w ↦ s(u, w)
  let E_vL := L.image fun w ↦ s(v, w)
  let E_uv : Finset (Sym2 V) := {s(u, v)}
  have hpart : E_out = ((E_uW ∪ E_vW) ∪ (E_uL ∪ E_vL)) ∪ E_uv := by
    ext e; refine Sym2.inductionOn e fun x y ↦ ?_
    simp only [E_out, E_uW, E_vW, E_uL, E_vL, E_uv, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_image, Finset.mem_inter,
      _root_.SimpleGraph.mem_neighborFinset, _root_.SimpleGraph.mem_edgeFinset]
    refine ⟨fun ⟨hxy, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hcase : ∀ a c : V, G.Adj a c → a ∉ W →
          (((∃ w, (G.Adj u w ∧ w ∈ W) ∧ s(u, w) = s(a, c)) ∨
            (∃ w, (G.Adj v w ∧ w ∈ W) ∧ s(v, w) = s(a, c))) ∨
           ((∃ w ∈ L, s(u, w) = s(a, c)) ∨ (∃ w ∈ L, s(v, w) = s(a, c)))) ∨
          s(a, c) = s(u, v) := fun a c hac haW ↦ by
        rcases (hnot_W_iff a).mp haW with rfl | rfl | haL
        · by_cases hcW : c ∈ W
          · exact Or.inl (Or.inl (Or.inl ⟨c, ⟨hac, hcW⟩, rfl⟩))
          · rcases (hnot_W_iff c).mp hcW with rfl | rfl | hcL
            · exact (hac.ne rfl).elim
            · exact Or.inr rfl
            · exact Or.inl (Or.inr (Or.inl ⟨c, hcL, rfl⟩))
        · by_cases hcW : c ∈ W
          · exact Or.inl (Or.inl (Or.inr ⟨c, ⟨hac, hcW⟩, rfl⟩))
          · rcases (hnot_W_iff c).mp hcW with rfl | rfl | hcL
            · exact Or.inr Sym2.eq_swap
            · exact (hac.ne rfl).elim
            · exact Or.inl (Or.inr (Or.inr ⟨c, hcL, rfl⟩))
        · rcases (hL_adj a haL).2.2 c hac with hcu | hcv
          · exact Or.inl (Or.inr (Or.inl ⟨a, haL, hcu ▸ Sym2.eq_swap⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨a, haL, hcv ▸ Sym2.eq_swap⟩))
      by_cases hxW : x ∈ W
      · have hyW : y ∉ W := fun hyW ↦ hnot fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        simpa [Sym2.eq_swap (a := x) (b := y)] using hcase y x hxy.symm hyW
      · exact hcase x y hxy hxW
    · rcases h with ((⟨w, ⟨hw, _⟩, heq⟩ | ⟨w, ⟨hw, _⟩, heq⟩) |
        (⟨w, hwL, heq⟩ | ⟨w, hwL, heq⟩)) | heq
      · rw [← heq]; exact ⟨hw, fun h ↦ huW (h u (Sym2.mem_mk_left u w))⟩
      · rw [← heq]; exact ⟨hw, fun h ↦ hvW (h v (Sym2.mem_mk_left v w))⟩
      · rw [← heq]; exact ⟨(hL_adj w hwL).1, fun h ↦ huW (h u (Sym2.mem_mk_left u w))⟩
      · rw [← heq]; exact ⟨(hL_adj w hwL).2.1, fun h ↦ hvW (h v (Sym2.mem_mk_left v w))⟩
      · rw [heq]; exact ⟨huv, fun h ↦ huW (h u (Sym2.mem_mk_left u v))⟩
  have hd1 : Disjoint E_uW E_vW := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨w₂, hw₂, heq⟩ := Finset.mem_image.mp h2
    have hw₂W : w₂ ∈ W := (Finset.mem_inter.mp hw₂).2
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
    · exact hne_uv h.symm
    · rw [h] at hw₂W; exact huW hw₂W
  have hd2 : Disjoint E_uL E_vL := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨w₂, hw₂L, heq⟩ := Finset.mem_image.mp h2
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
    · exact hne_uv h.symm
    · rw [h] at hw₂L; exact huL hw₂L
  have hd12 : Disjoint (E_uW ∪ E_vW) (E_uL ∪ E_vL) := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨w, hwW, hwe⟩ : ∃ w ∈ W, w ∈ e := by
      rcases Finset.mem_union.mp h1 with h | h <;>
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        exact ⟨w, (Finset.mem_inter.mp hw).2, Sym2.mem_mk_right _ w⟩
    rcases Finset.mem_union.mp h2 with h | h <;>
    · obtain ⟨z, hzL, rfl⟩ := Finset.mem_image.mp h
      rcases Sym2.mem_iff.mp hwe with hwu | hwz
      · rw [hwu] at hwW; first | exact huW hwW | exact hvW hwW
      · rw [hwz] at hwW; exact Finset.disjoint_left.mp hLW hzL hwW
  have hd_uv : Disjoint ((E_uW ∪ E_vW) ∪ (E_uL ∪ E_vL)) E_uv :=
    Finset.disjoint_right.mpr fun e he h12 ↦ by
      rw [Finset.mem_singleton.mp he] at h12
      rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_union.mp h1 with h | h <;>
        · obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp h
          have hwW : w ∈ W := (Finset.mem_inter.mp hw).2
          rcases Sym2.eq_iff.mp heq with ⟨_, hw'⟩ | ⟨_, hw'⟩ <;>
            (rw [hw'] at hwW; first | exact huW hwW | exact hvW hwW)
      · rcases Finset.mem_union.mp h2 with h | h <;>
        · obtain ⟨w, hwL, heq⟩ := Finset.mem_image.mp h
          rcases Sym2.eq_iff.mp heq with ⟨_, hw'⟩ | ⟨_, hw'⟩ <;>
            (rw [hw'] at hwL; first | exact huL hwL | exact hvL hwL)
  have hsym2_inj : ∀ {a x₁ x₂ : V}, s(a, x₁) = s(a, x₂) → x₁ = x₂ := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  have hs_aW : ∀ (a : V), a ∉ W → a = u ∨ a = v →
      (∑ e ∈ (G.neighborFinset a ∩ W).image (fun w ↦ s(a, w)), edgeCutSign side e) =
      ∑ w ∈ W.attach, if G.Adj a w.1 then (if b ≠ sk w then (1 : ℝ) else -1) else 0 :=
    fun a haW ha_uv ↦ by
      rw [Finset.sum_image fun _ _ _ _ h ↦ hsym2_inj h, ← Finset.sum_filter]
      refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_inter.mp hw).2⟩)
        (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach W _,
          (_root_.SimpleGraph.mem_neighborFinset G a w).mp (Finset.mem_inter.mp hw).1⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x hx ↦ ⟨x.1, Finset.mem_inter.mpr
          ⟨(_root_.SimpleGraph.mem_neighborFinset G a x.1).mpr (Finset.mem_filter.mp hx).2,
            x.2⟩, rfl⟩)
        (fun w hw ↦ by
          have hwW : w ∈ W := (Finset.mem_inter.mp hw).2
          simp [side, haW, ha_uv, hwW])
  have hs_aL : ∀ (a : V), a ∉ W → a ∉ L → a = u ∨ a = v →
      (∑ e ∈ L.image (fun w ↦ s(a, w)), edgeCutSign side e) = (L.card : ℝ) :=
    fun a haW _ ha_uv ↦ by
      rw [Finset.sum_image fun _ _ _ _ h ↦ hsym2_inj h]
      have h1 : ∀ w ∈ L, edgeCutSign side s(a, w) = 1 := fun w hw ↦ by
        have hwW : w ∉ W := Finset.disjoint_left.mp hLW hw
        have hwnot : ¬ (w = u ∨ w = v) := by rintro (rfl | rfl) <;> [exact huL hw; exact hvL hw]
        simp only [edgeCutSign_mk, side, haW, ha_uv, hwW, hwnot, ↓reduceDIte, ↓reduceIte]
        cases b <;> simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hs_uv : (∑ e ∈ E_uv, edgeCutSign side e) = -1 := by simp [E_uv, side, huW, hvW]
  have hg_eq : (∑ e ∈ E_uW, edgeCutSign side e) + (∑ e ∈ E_vW, edgeCutSign side e) = g b := by
    rw [hs_aW u huW (Or.inl rfl), hs_aW v hvW (Or.inr rfl)]
  have hle := le_two_mul_cutSurplus_of_side G side
  have hsplit := sum_edgeCutSign_split_subset G W side
  rw [hW_side, hsk, show G.edgeFinset.filter (fun e ↦ ¬ ∀ z ∈ e, z ∈ W) = E_out from rfl,
    hpart, Finset.sum_union hd_uv, Finset.sum_union hd12, Finset.sum_union hd1,
    Finset.sum_union hd2, hg_eq, hs_aL u huW huL (Or.inl rfl),
    hs_aL v hvW hvL (Or.inr rfl), hs_uv] at hsplit
  have hL1 : (1 : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL0
  have hWc : (W.card : ℝ) + (L.card : ℝ) + 2 = (n : ℝ) := by exact_mod_cast hcard_split
  linarith

/-- Helper for Case 3b of Erdős–Gyárfás–Kohayakawa (`L = ∅`, removing `u` leaves `v` odd). -/
private theorem egk_even_case_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) (hev : Even (G.degree v)) {W : Finset V}
    (hW : W = (Finset.univ.erase u).erase v) :
    2 * cutSurplus (G.induce (W : Set V)) + 1 ≤ 2 * cutSurplus G := by
  let U : Finset V := Finset.univ.erase u
  have hvU : v ∈ U := Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩
  have hdeg_vU : Odd ((G.induce (U : Set V)).degree ⟨v, hvU⟩) := by
    have hbij : ((G.induce (U : Set V)).neighborFinset ⟨v, hvU⟩).card + 1 = G.degree v := by
      rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_erase_add_one ((_root_.SimpleGraph.mem_neighborFinset G v u).mpr huv.symm)]
      congr 1
      refine Finset.card_bij (fun y _ ↦ y.1)
        (fun y hy ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase y.2,
          (_root_.SimpleGraph.mem_neighborFinset G v y.1).mpr
            ((_root_.SimpleGraph.mem_neighborFinset _ ⟨v, hvU⟩ y).mp hy)⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩⟩,
          (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
            ((_root_.SimpleGraph.mem_neighborFinset G v y).mp (Finset.mem_of_mem_erase hy)),
          rfl⟩)
    obtain ⟨k, hk⟩ := hev
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, hk] at hbij
    exact ⟨k - 1, by omega⟩
  have hstep1 := two_mul_cutSurplus_erase_add_le (G.induce (U : Set V)) ⟨v, hvU⟩
  simp only [hdeg_vU, ↓reduceIte] at hstep1
  have hstep2 := two_mul_cutSurplus_erase_add_le G u
  have hstep2' : 2 * cutSurplus (G.induce (U : Set V)) ≤ 2 * cutSurplus G := by
    split_ifs at hstep2 <;> linarith
  let U' : Finset U := Finset.univ.erase ⟨v, hvU⟩
  have hyR : ∀ y : W, y.1 ∈ U.erase v := fun y ↦ hW ▸ y.2
  let eUW : U' ≃ W :=
    { toFun := fun x ↦ ⟨x.1.1, hW.symm ▸ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.ne_of_mem_erase x.2) (Subtype.ext h), x.1.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, Finset.mem_of_mem_erase (hyR y)⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.ne_of_mem_erase (hyR y)) (congrArg Subtype.val h),
          Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hle : cutSurplus (G.induce (W : Set V)) ≤
      cutSurplus ((G.induce (U : Set V)).induce (U' : Set U)) :=
    cutSurplus_le_of_equiv eUW (fun _ _ ↦ Iff.rfl)
  exact ((add_le_add_left (mul_le_mul_of_nonneg_left hle two_pos.le) 1).trans hstep1).trans
    hstep2'

/-- Vertex partition `(u, v, L, W)` for Case 3 of Erdős–Gyárfás–Kohayakawa. -/
private theorem egk_even_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (hV : Nonempty V) (hdeg2 : ∀ v : V, 2 ≤ G.degree v) :
    ∃ (u v : V) (L W : Finset V),
      G.Adj u v ∧ u ∉ W ∧ v ∉ W ∧ u ∉ L ∧ v ∉ L ∧ Disjoint L W ∧
      W.card + L.card + 2 = Fintype.card V ∧
      (∀ x : W, 0 < (G.induce (W : Set V)).degree x) ∧
      (∀ w ∈ L, G.Adj u w ∧ G.Adj v w ∧ ∀ z, G.Adj w z → z = u ∨ z = v) ∧
      (L.card = 0 → W = (Finset.univ.erase u).erase v) ∧
      (∀ z : V, z ∉ W ↔ z = u ∨ z = v ∨ z ∈ L) := by
  obtain ⟨u⟩ := hV
  obtain ⟨v, huv_mem⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset u).card by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg2 u; omega)
  have huv : G.Adj u v := (_root_.SimpleGraph.mem_neighborFinset G u v).mp huv_mem
  let R : Finset V := (Finset.univ.erase u).erase v
  let L : Finset V := R.filter fun w ↦ G.neighborFinset w ⊆ ({u, v} : Finset V)
  let W : Finset V := R \ L
  have hL_adj : ∀ w ∈ L, G.Adj u w ∧ G.Adj v w ∧ ∀ z, G.Adj w z → z = u ∨ z = v := fun w hw ↦ by
    have h2 : 2 ≤ (G.neighborFinset w).card := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg2 w
    have hc : ({u, v} : Finset V).card = 2 := Finset.card_pair huv.ne
    have heq : G.neighborFinset w = {u, v} :=
      Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hw).2 (by omega)
    exact ⟨((_root_.SimpleGraph.mem_neighborFinset G w u).mp
        (heq ▸ Finset.mem_insert_self u {v})).symm,
      ((_root_.SimpleGraph.mem_neighborFinset G w v).mp
        (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).symm,
      fun z hwz ↦ by
        have hz := (_root_.SimpleGraph.mem_neighborFinset G w z).mpr hwz
        rwa [heq, Finset.mem_insert, Finset.mem_singleton] at hz⟩
  have huR : u ∉ R := fun h ↦ Finset.notMem_erase u _ (Finset.mem_of_mem_erase h)
  have hvR : v ∉ R := Finset.notMem_erase v _
  refine ⟨u, v, L, W, huv, fun h ↦ huR (Finset.mem_sdiff.mp h).1,
    fun h ↦ hvR (Finset.mem_sdiff.mp h).1, fun h ↦ huR (Finset.mem_filter.mp h).1,
    fun h ↦ hvR (Finset.mem_filter.mp h).1, Finset.disjoint_sdiff, ?_, ?_, hL_adj,
    fun h0 ↦ by simp [W, R, Finset.card_eq_zero.mp h0], fun z ↦ ?_⟩
  · have h1 : W.card + L.card = R.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ R)
    have ha : R.card + 1 = (Finset.univ.erase u).card :=
      Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩)
    have hb := Finset.card_erase_add_one (Finset.mem_univ u)
    rw [Finset.card_univ] at hb; omega
  · intro x
    obtain ⟨hxR, hxL⟩ := Finset.mem_sdiff.mp x.2
    obtain ⟨y, hyN, hy_not⟩ := Finset.not_subset.mp
      (fun h ↦ hxL (Finset.mem_filter.mpr ⟨hxR, h⟩) : ¬ G.neighborFinset x.1 ⊆ {u, v})
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
    have hxy := (_root_.SimpleGraph.mem_neighborFinset G x.1 y).mp hyN
    have hyR : y ∈ R :=
      Finset.mem_erase.mpr ⟨hy_not.2, Finset.mem_erase.mpr ⟨hy_not.1, Finset.mem_univ y⟩⟩
    have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨hyR, fun hyL ↦
      ((hL_adj y hyL).2.2 x.1 hxy.symm).elim (fun h ↦ huR (h ▸ hxR)) (fun h ↦ hvR (h ▸ hxR))⟩
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨⟨y, hyW⟩,
      (_root_.SimpleGraph.mem_neighborFinset _ x ⟨y, hyW⟩).mpr hxy⟩
  · rw [Finset.mem_sdiff]
    have hzR : z ∈ R ↔ z ≠ v ∧ z ≠ u := by
      simp only [R, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [hzR]; tauto

/-- Helper for Case 3 of Erdős–Gyárfás–Kohayakawa (all vertices have even degree `≥ 2`). -/
private theorem egk_even_case.{v} {V : Type v} [Fintype V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (hn0 : n ≠ 0) (hcard : Fintype.card V = n)
    (hdeg2 : ∀ v : V, 2 ≤ G.degree v) (heven : ∀ v : V, Even (G.degree v))
    (ih : ∀ m < n, ∀ {W : Type v} [Fintype W] (H : _root_.SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = m → (∀ v : W, 0 < H.degree v) → (m : ℝ) / 6 ≤ cutSurplus H) :
    (n : ℝ) / 6 ≤ cutSurplus G := by
  classical
  obtain ⟨u, v, L, W, huv, huW, hvW, huL, hvL, hLW, hsplit, hnoiso, hL_adj, hWR, hnotW⟩ :=
    egk_even_partition G (Fintype.card_pos_iff.mp (hcard ▸ Nat.pos_of_ne_zero hn0)) hdeg2
  rw [hcard] at hsplit
  have hWcard : Fintype.card (W : Set V) = W.card := by
    rw [← Fintype.card_coe W]; exact Fintype.card_congr (Equiv.refl _)
  have hih : (W.card : ℝ) / 6 ≤ cutSurplus (G.induce (W : Set V)) :=
    ih W.card (by omega) (G.induce (W : Set V)) hWcard hnoiso
  by_cases hL0 : L.card = 0
  · have hstep := egk_even_case_empty G huv (heven v) (hWR hL0)
    have hWc : (W.card : ℝ) + 2 = (n : ℝ) := by exact_mod_cast (show W.card + 2 = n by omega)
    linarith
  · exact egk_even_case_pos G huv huv.ne huW hvW huL hvL hLW hL0 hsplit hnotW hL_adj hih

private theorem erdos_gyarfas_kohayakawa_aux.{v} (n : ℕ) :
    ∀ {W : Type v} [Fintype W] (G : _root_.SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = n → (∀ v : W, 0 < G.degree v) →
      (n : ℝ) / 6 ≤ cutSurplus G := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ hcard hpos
    classical
    by_cases hn0 : n = 0
    · subst hn0; simpa using cutSurplus_nonneg G
    -- Case 1: `G` has a leaf `v` of degree `1`.
    by_cases hleaf : ∃ v : V, G.degree v = 1
    · obtain ⟨v₀, hv₀⟩ := hleaf
      have hcard1 : (G.neighborFinset v₀).card = 1 := by
        rwa [_root_.SimpleGraph.card_neighborFinset_eq_degree]
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
      have huv₀ : G.Adj u v₀ :=
        ((_root_.SimpleGraph.mem_neighborFinset G v₀ u).mp (by simp [hu_eq])).symm
      let L : Finset V := Finset.univ.filter fun w ↦ G.degree w = 1 ∧ G.Adj u w
      have hv₀L : v₀ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀, huv₀⟩
      have huL : u ∉ L := fun h ↦ G.loopless.irrefl u (Finset.mem_filter.mp h).2.2
      have hL_neigh : ∀ w ∈ L, ∀ z : V, G.Adj w z → z = u := by
        intro w hw z hwz
        obtain ⟨hdeg, huw⟩ := (Finset.mem_filter.mp hw).2
        have hc : (G.neighborFinset w).card = 1 := by
          rwa [_root_.SimpleGraph.card_neighborFinset_eq_degree]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
        have hza : z = a := Finset.mem_singleton.mp
          (ha ▸ (_root_.SimpleGraph.mem_neighborFinset G w z).mpr hwz)
        have hua : u = a := Finset.mem_singleton.mp
          (ha ▸ (_root_.SimpleGraph.mem_neighborFinset G w u).mpr huw.symm)
        exact hza.trans hua.symm
      let W : Finset V := Finset.univ \ insert u L
      have huW : u ∉ W := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self u L)
      have hLW : Disjoint L W := Finset.disjoint_left.mpr fun w hw hW ↦
        (Finset.mem_sdiff.mp hW).2 (Finset.mem_insert_of_mem hw)
      have hW_card : W.card + 1 + L.card = n := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert u L))
        rw [Finset.card_insert_of_notMem huL, Finset.card_univ, hcard] at h1
        change W.card + (L.card + 1) = n at h1
        omega
      have hW_noiso : ∀ x : W, 0 < (G.induce (W : Set V)).degree x := by
        intro x
        have hxW : x.1 ∈ W := x.2
        have hxL : x.1 ∉ L := Finset.disjoint_right.mp hLW hxW
        have hxu : x.1 ≠ u := fun h ↦ huW (h ▸ hxW)
        have hex : ∃ y : V, G.Adj x.1 y ∧ y ≠ u := by
          by_contra hall; push Not at hall
          obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp
            (show 0 < (G.neighborFinset x.1).card by
              rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]; exact hpos x.1)
          have hxy₀ := (_root_.SimpleGraph.mem_neighborFinset G x.1 y₀).mp hy₀
          have hy₀u : y₀ = u := hall y₀ hxy₀
          have hsub : G.neighborFinset x.1 = {u} := by
            ext z; simp only [_root_.SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            exact ⟨hall z, fun hz ↦ hz ▸ hy₀u ▸ hxy₀⟩
          have hdx : G.degree x.1 = 1 := by
            rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
          exact hxL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdx, (hy₀u ▸ hxy₀).symm⟩)
        obtain ⟨y, hxy, hyu⟩ := hex
        have hyL : y ∉ L := fun hyL ↦ hxu (hL_neigh y hyL x.1 hxy.symm)
        have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact hyu rfl
          · exact hyL h'⟩
        rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr
          ⟨⟨y, hyW⟩, (_root_.SimpleGraph.mem_neighborFinset _ x ⟨y, hyW⟩).mpr hxy⟩
      have hih : (W.card : ℝ) / 6 ≤ cutSurplus (G.induce (W : Set V)) :=
        ih W.card (by omega) (G.induce (W : Set V)) (Fintype.card_coe W) hW_noiso
      obtain ⟨sk, hsk⟩ := exists_side_sum_edgeCutSign_eq (G.induce (W : Set V))
      let s0 : V → Bool := fun x ↦ if h : x ∈ W then sk ⟨x, h⟩ else false
      obtain ⟨b, hb⟩ := exists_bool_sum_neighbors_ge G W u s0
      have hb0 : (0 : ℝ) ≤ ∑ w ∈ G.neighborFinset u ∩ W, if b ≠ s0 w then (1 : ℝ) else -1 :=
        (by split_ifs at hb <;> linarith)
      let side : V → Bool := fun x ↦ if h : x ∈ W then sk ⟨x, h⟩ else if x = u then b else !b
      have hW_side : (fun x : W ↦ side x.1) = sk := funext fun x ↦ by simp [side, x.2]
      have hnot_uL : ∀ z : V, z ∉ W → z = u ∨ z ∈ L := fun z hz ↦ by
        have h : z ∈ insert u L :=
          of_not_not fun h ↦ hz (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, h⟩)
        exact Finset.mem_insert.mp h
      have hsym2_inj : ∀ {a x₁ x₂ : V}, s(a, x₁) = s(a, x₂) → x₁ = x₂ := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exact h2.trans h1
      let E_out := G.edgeFinset.filter fun e ↦ ¬ ∀ z ∈ e, z ∈ W
      let E_uW := (G.neighborFinset u ∩ W).image fun w ↦ s(u, w)
      let E_uL := L.image fun w ↦ s(u, w)
      have hpart : E_out = E_uW ∪ E_uL := by
        ext e
        refine Sym2.inductionOn e fun x y ↦ ?_
        simp only [E_out, E_uW, E_uL, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
          Finset.mem_inter, _root_.SimpleGraph.mem_neighborFinset,
          _root_.SimpleGraph.mem_edgeFinset]
        refine ⟨fun ⟨hxy, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
        · have hcase : ∀ a c : V, G.Adj a c → a ∉ W →
              (∃ w, (G.Adj u w ∧ w ∈ W) ∧ s(u, w) = s(a, c)) ∨
              (∃ w ∈ L, s(u, w) = s(a, c)) := fun a c hac haW ↦ by
            rcases hnot_uL a haW with hau | haL
            · subst hau
              by_cases hcW : c ∈ W
              · exact Or.inl ⟨c, ⟨hac, hcW⟩, rfl⟩
              · exact Or.inr ⟨c, (hnot_uL c hcW).resolve_left hac.ne', rfl⟩
            · exact Or.inr ⟨a, haL, by rw [hL_neigh a haL c hac, Sym2.eq_swap]⟩
          by_cases hxW : x ∈ W
          · have hyW : y ∉ W := fun hyW ↦ hnot fun z hz ↦ by
              rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
            simpa [Sym2.eq_swap (a := x) (b := y)] using hcase y x hxy.symm hyW
          · exact hcase x y hxy hxW
        · rcases h with ⟨w, ⟨huw, _⟩, heq⟩ | ⟨w, hwL, heq⟩
          · rw [← heq]; exact ⟨huw, fun h ↦ huW (h u (Sym2.mem_mk_left u w))⟩
          · rw [← heq]
            exact ⟨(Finset.mem_filter.mp hwL).2.2, fun h ↦ huW (h u (Sym2.mem_mk_left u w))⟩
      have hdisj_u : Disjoint E_uW E_uL := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨w₂, hw₂L, heq⟩ := Finset.mem_image.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact Finset.disjoint_left.mp hLW (h ▸ hw₂L) (Finset.mem_inter.mp hw₁).2
        · rw [h] at hw₂L; exact huL hw₂L
      have hsum_uW : (∑ e ∈ E_uW, edgeCutSign side e) =
          ∑ w ∈ G.neighborFinset u ∩ W, if b ≠ s0 w then (1 : ℝ) else -1 := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ hsym2_inj h]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hwW : w ∈ W := (Finset.mem_inter.mp hw).2
        simp [side, s0, huW, hwW]
      have hsum_uL : (∑ e ∈ E_uL, edgeCutSign side e) = (L.card : ℝ) := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ hsym2_inj h]
        have h1 : ∀ w ∈ L, edgeCutSign side s(u, w) = 1 := fun w hw ↦ by
          have hwW : w ∉ W := Finset.disjoint_left.mp hLW hw
          have hwu : w ≠ u := fun h ↦ huL (h ▸ hw)
          simp only [edgeCutSign_mk, side, huW, hwW, hwu, ↓reduceDIte, ↓reduceIte]
          cases b <;> simp
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle := le_two_mul_cutSurplus_of_side G side
      rw [sum_edgeCutSign_split_subset G W side, hW_side, hsk,
        show G.edgeFinset.filter (fun e ↦ ¬ ∀ z ∈ e, z ∈ W) = E_out from rfl,
        hpart, Finset.sum_union hdisj_u, hsum_uW, hsum_uL] at hle
      have hL1 : (1 : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨v₀, hv₀L⟩
      have hWc : (W.card : ℝ) + 1 + (L.card : ℝ) = (n : ℝ) := by exact_mod_cast hW_card
      linarith
    -- Now every vertex has degree at least `2`.
    have hdeg2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
      have h0 := hpos v
      have h1 : G.degree v ≠ 1 := fun h ↦ hleaf ⟨v, h⟩
      omega
    -- Case 2: Some vertex `u` has odd degree (and minimum degree is `≥ 2`).
    by_cases hodd : ∃ u : V, Odd (G.degree u)
    · obtain ⟨u, hu_odd⟩ := hodd
      let W : Finset V := Finset.univ.erase u
      have hW_card : W.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
      have hW_noiso : ∀ x : W, 0 < (G.induce (W : Set V)).degree x := by
        intro x
        have h2 : 2 ≤ (G.neighborFinset x.1).card := by
          rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg2 x.1
        have hsub : 1 ≤ ((G.neighborFinset x.1).erase u).card := by
          have := Finset.pred_card_le_card_erase (s := G.neighborFinset x.1) (a := u); omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset x.1).erase u).card)
        obtain ⟨hyu, hxy⟩ := Finset.mem_erase.mp hy
        have hyW : y ∈ W := Finset.mem_erase.mpr ⟨hyu, Finset.mem_univ y⟩
        rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨⟨y, hyW⟩, (_root_.SimpleGraph.mem_neighborFinset _ x ⟨y,
          hyW⟩).mpr
          ((_root_.SimpleGraph.mem_neighborFinset G x.1 y).mp hxy)⟩
      have hih : (W.card : ℝ) / 6 ≤ cutSurplus (G.induce (W : Set V)) :=
        ih W.card (by omega) (G.induce (W : Set V)) (Fintype.card_coe W) hW_noiso
      have hext := two_mul_cutSurplus_erase_add_le G u
      simp only [hu_odd, ↓reduceIte] at hext
      have hWc : (W.card : ℝ) = (n : ℝ) - 1 := by
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        rw [hW_card, Nat.cast_sub hn1, Nat.cast_one]
      linarith
    exact egk_even_case G hn0 hcard hdeg2 (fun v ↦ Nat.not_odd_iff_even.mp fun h ↦ hodd ⟨v, h⟩) ih

/-- **Erdős–Gyárfás–Kohayakawa theorem (1997)**: every finite simple graph `G` on `V` without
isolated vertices satisfies `(Fintype.card V : ℝ) / 6 ≤ cutSurplus G`. -/
theorem card_div_six_le_cutSurplus [Fintype V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, 0 < G.degree v) :
    (Fintype.card V : ℝ) / 6 ≤ cutSurplus G :=
  erdos_gyarfas_kohayakawa_aux (Fintype.card V) G rfl hnoiso

/-! ### Graph energy and Goemans–Williamson surplus lower bound -/

/-- The graph energy `𝓔(G) = ‖A_G‖_tr` of a finite simple graph `G`, defined as the trace (nuclear)
norm of its real adjacency matrix (equivalently, the sum of the absolute values of the eigenvalues
of `A_G`). -/
noncomputable def graphEnergy [Fintype V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  PaperLib.Matrix.traceNorm (G.adjMatrix ℝ)

/-- Nonnegativity of `graphEnergy G`. -/
theorem graphEnergy_nonneg [Fintype V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ graphEnergy G :=
  PaperLib.Matrix.traceNorm_nonneg _

/-- The real adjacency matrix of a simple graph is Hermitian (symmetric). -/
theorem isHermitian_adjMatrix_real (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  ext u v; simp [_root_.SimpleGraph.adjMatrix_apply, G.adj_comm]

/-- Spectral formula for graph energy: `graphEnergy G = ∑ i, |λ_i(A_G)|`. -/
theorem graphEnergy_eq_sum_abs_eigenvalues [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    graphEnergy G =
      ∑ i : V, |(isHermitian_adjMatrix_real G).eigenvalues i| :=
  PaperLib.Matrix.traceNorm_eq_sum_abs_eigenvalues (isHermitian_adjMatrix_real G)

/-- Elementary lower bound `π / 2 - t - t ^ 2 ≤ arccos t` for all `t ∈ [-1, 1]`. -/
private theorem pi_div_two_sub_sub_sq_le_arccos {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    Real.pi / 2 - t - t ^ 2 ≤ Real.arccos t := by
  have harc : Real.pi / 2 - Real.arccos t = Real.arcsin t := by
    have h0 := Real.arccos_nonneg t
    have hpi := Real.arccos_le_pi t
    rw [← Real.arcsin_sin (x := Real.pi / 2 - Real.arccos t) (by linarith) (by linarith),
      Real.sin_pi_div_two_sub, Real.cos_arccos ht1 ht2]
  suffices h : Real.arcsin t ≤ t + t ^ 2 by linarith
  set u := Real.arcsin t
  have hu1 : -(Real.pi / 2) ≤ u := Real.neg_pi_div_two_le_arcsin t
  have hu2 : u ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two t
  have hsin : Real.sin u = t := Real.sin_arcsin ht1 ht2
  rw [← hsin]
  by_cases hu0 : u ≤ 0
  · have hle : u ≤ Real.sin u := by
      have h := Real.sin_le (show 0 ≤ -u by linarith)
      rw [Real.sin_neg] at h; linarith
    nlinarith [sq_nonneg (Real.sin u)]
  · push Not at hu0
    by_cases hs : (9 / 10 : ℝ) ≤ Real.sin u
    · have hpi : Real.pi < 17 / 5 := by linarith [Real.pi_lt_d2]
      nlinarith
    · push Not at hs
      let f : ℝ → ℝ := fun x ↦ Real.sin x + Real.sin x ^ 2 - x
      have hderiv : ∀ x, HasDerivAt f
          (Real.cos x + 2 * Real.sin x * Real.cos x - 1) x := fun x ↦ by
        have h1 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
        have h2 : HasDerivAt (fun y ↦ Real.sin y ^ 2) (2 * Real.sin x * Real.cos x) x := by
          convert h1.pow 2 using 1; ring
        have h3 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
        exact (h1.add h2).sub h3
      have hnonneg : ∀ x ∈ Set.Icc 0 u, 0 ≤ Real.cos x + 2 * Real.sin x * Real.cos x - 1 := by
        intro x ⟨hx0, hxu⟩
        have hsx0 : 0 ≤ Real.sin x :=
          Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
        have hsxu : Real.sin x ≤ Real.sin u :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu2 hxu
        have hsx9 : Real.sin x ≤ 9 / 10 := hsxu.trans hs.le
        have hcx : 0 ≤ Real.cos x :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
        have hprod_nn : 0 ≤ Real.cos x * (1 + 2 * Real.sin x) := by positivity
        have hsq1 : 1 ≤ (Real.cos x * (1 + 2 * Real.sin x)) ^ 2 := by
          have hsc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
            linarith [Real.sin_sq_add_cos_sq x]
          rw [mul_pow, hsc]
          set s := Real.sin x
          have hpoly : (1 - s ^ 2) * (1 + 2 * s) ^ 2 - 1 =
              s * (4 * (1 - s ^ 2) + s * (3 - 4 * s ^ 2)) := by ring
          have hge : 0 ≤ 4 * (1 - s ^ 2) + s * (3 - 4 * s ^ 2) := by
            by_cases hs2 : s ^ 2 ≤ 3 / 4
            · nlinarith
            · have hs81 : s ^ 2 ≤ 81 / 100 := by nlinarith
              nlinarith
          nlinarith
        have h1 : 1 ≤ Real.cos x * (1 + 2 * Real.sin x) := by nlinarith
        linarith
      have hmono : MonotoneOn f (Set.Icc 0 u) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by rw [(hderiv x).deriv]; exact hnonneg x (interior_subset hx))
      have hf0 : f 0 ≤ f u := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
      simp only [f, Real.sin_zero, zero_pow two_ne_zero, add_zero, sub_zero] at hf0
      linarith

/-- Removing isolated vertices preserves `graphEnergy`. -/
private theorem graphEnergy_induce_eq_of_forall_notMem_degree_zero [Fintype V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj]
    (hiso : ∀ v : V, v ∉ S → G.degree v = 0) :
    graphEnergy (G.induce (S : Set V)) = graphEnergy G := by
  classical
  unfold graphEnergy
  let A_S := (G.induce (S : Set V)).adjMatrix ℝ
  let A := G.adjMatrix ℝ
  have hzero : ∀ u v : V, (u ∉ S ∨ v ∉ S) → A u v = 0 := by
    intro u v huv
    have hnot : ¬ G.Adj u v := by
      intro hadj
      rcases huv with hu | hv
      · have hd := hiso u hu
        rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hd
        exact Finset.notMem_empty v (hd ▸ (_root_.SimpleGraph.mem_neighborFinset G u v).mpr hadj)
      · have hd := hiso v hv
        rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hd
        exact Finset.notMem_empty u
          (hd ▸ (_root_.SimpleGraph.mem_neighborFinset G v u).mpr hadj.symm)
    simp [A, _root_.SimpleGraph.adjMatrix_apply, hnot]
  obtain ⟨vS, wS, σ, hvS, hwS, hσ, hsum, hAS⟩ := PaperLib.Matrix.exists_orthonormal_svd A_S
  let extVec : EuclideanSpace ℝ S → EuclideanSpace ℝ V :=
    fun x ↦ WithLp.toLp 2 fun u ↦ if hu : u ∈ S then x ⟨u, hu⟩ else 0
  have hext_on : ∀ {f : Fin (min (Fintype.card S) (Fintype.card S)) → EuclideanSpace ℝ S},
      Orthonormal ℝ f → Orthonormal ℝ (extVec ∘ f) := fun {f} hf ↦ by
    classical
    rw [orthonormal_iff_ite] at hf ⊢
    intro i j
    rw [← hf i j, PiLp.inner_apply, PiLp.inner_apply]
    simp only [Function.comp_apply, extVec, RCLike.inner_apply, conj_trivial]
    have hsub : (∑ u : V, (if hu : u ∈ S then f j ⟨u, hu⟩ else 0) *
        (if hu : u ∈ S then f i ⟨u, hu⟩ else 0)) =
        ∑ u : S, f j u * f i u := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun u _ hu ↦ by simp [hu]),
        ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [u.2]
    rw [hsub]
  have hdecomp : A = ∑ s, σ s •
      _root_.Matrix.vecMulVec (fun u ↦ (extVec ∘ wS) s u) (fun v ↦ (extVec ∘ vS) s v) := by
    ext u v
    simp only [_root_.Matrix.sum_apply, _root_.Matrix.smul_apply, _root_.Matrix.vecMulVec_apply,
      smul_eq_mul, Function.comp_apply, extVec]
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · simp only [hu, hv, ↓reduceDIte]
        have h1 : A u v = A_S ⟨u, hu⟩ ⟨v, hv⟩ := by
          simp [A, A_S, _root_.SimpleGraph.adjMatrix_apply]
        rw [h1, hAS ⟨u, hu⟩ ⟨v, hv⟩]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      · simp [hv, hzero u v (Or.inr hv)]
    · simp [hu, hzero u v (Or.inl hu)]
  rw [PaperLib.Matrix.traceNorm_eq_sum_of_orthonormal (hext_on hwS) (hext_on hvS) hσ hdecomp]
  exact hsum.symm

private theorem graphEnergy_div_forty_le_cutSurplus_of_noiso {W : Type*} [Fintype W]
    (H : _root_.SimpleGraph W) [DecidableRel H.Adj]
    (hH_noiso : ∀ w : W, 0 < H.degree w) :
    graphEnergy H / 40 ≤ cutSurplus H := by
  classical
  let A : _root_.Matrix W W ℝ := H.adjMatrix ℝ
  have hA : A.IsHermitian := isHermitian_adjMatrix_real H
  let b := hA.eigenvectorBasis
  let ev := hA.eigenvalues
  let negSet : Finset W := Finset.univ.filter fun k ↦ ev k < 0
  have hsum_ev : ∑ k : W, ev k = 0 := by
    have htr := hA.trace_eq_sum_eigenvalues
    have htr0 : A.trace = 0 := by simp [A, _root_.Matrix.trace]
    rw [htr0] at htr
    exact_mod_cast htr.symm
  have hneg_sum : ∑ k ∈ negSet, ev k = -(graphEnergy H) / 2 := by
    have hge : graphEnergy H = ∑ k : W, |ev k| := graphEnergy_eq_sum_abs_eigenvalues H
    rw [hge]
    have hsplit1 : (∑ k ∈ negSet, |ev k|) +
        (∑ k ∈ Finset.univ.filter (fun k : W ↦ ¬ ev k < 0), |ev k|) = ∑ k : W, |ev k| :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : W ↦ ev k < 0) (fun k ↦ |ev k|)
    have hsplit2 : (∑ k ∈ negSet, ev k) +
        (∑ k ∈ Finset.univ.filter (fun k : W ↦ ¬ ev k < 0), ev k) = ∑ k : W, ev k :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : W ↦ ev k < 0) ev
    have h1 : (∑ k ∈ negSet, |ev k|) = -(∑ k ∈ negSet, ev k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ abs_of_neg (Finset.mem_filter.mp hk).2
    have h2 : (∑ k ∈ Finset.univ.filter (fun k : W ↦ ¬ ev k < 0), |ev k|) =
        ∑ k ∈ Finset.univ.filter (fun k : W ↦ ¬ ev k < 0), ev k :=
      Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (not_lt.mp (Finset.mem_filter.mp hk).2)
    linarith
  let M : _root_.Matrix W W ℝ :=
    ∑ k ∈ negSet, _root_.Matrix.vecMulVec (fun u ↦ b k u) (fun v ↦ b k v)
  have hrow_one : ∀ u : W, ∑ k : W, (b k u) ^ 2 = 1 := fun u ↦ by
    have hnorm := b.sum_sq_norm_inner_right (EuclideanSpace.single (𝕜 := ℝ) u 1)
    have h1 : ‖EuclideanSpace.single (𝕜 := ℝ) u 1‖ = 1 := by simp
    have hinner : ∀ k : W, ‖⟪b k, EuclideanSpace.single (𝕜 := ℝ) u 1⟫‖ ^ 2 = (b k u) ^ 2 :=
      fun k ↦ by simp [PiLp.inner_apply, EuclideanSpace.single, Real.norm_eq_abs, sq_abs]
    simp_rw [hinner] at hnorm
    rwa [h1, one_pow] at hnorm
  have hM_diag_le : ∀ u : W, M u u ≤ 1 := fun u ↦ by
    have heq : M u u = ∑ k ∈ negSet, (b k u) ^ 2 := by
      simp [M, _root_.Matrix.sum_apply, _root_.Matrix.vecMulVec_apply, sq]
    rw [heq, ← hrow_one u]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  let M' : _root_.Matrix W W ℝ := M + _root_.Matrix.diagonal fun u ↦ 1 - M u u
  have hM'_psd : M'.PosSemidef := by
    rw [_root_.Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z ↦ ?_⟩
    · ext u v
      by_cases huv : u = v
      · subst huv; rfl
      · simp [M', M, _root_.Matrix.sum_apply, _root_.Matrix.vecMulVec_apply,
          huv, Ne.symm huv, mul_comm]
    · simp only [M', _root_.Matrix.add_mulVec, dotProduct_add, star_trivial]
      have h1 : 0 ≤ z ⬝ᵥ M *ᵥ z := by
        have hrew : z ⬝ᵥ M *ᵥ z = ∑ k ∈ negSet, (∑ u : W, z u * b k u) ^ 2 := by
          calc z ⬝ᵥ M *ᵥ z
              = ∑ u : W, ∑ v : W, ∑ k ∈ negSet, z u * (b k u * b k v) * z v := by
                simp only [dotProduct, _root_.Matrix.mulVec, M, _root_.Matrix.sum_apply,
                  _root_.Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
                  Finset.sum_congr rfl fun k _ ↦ by ring
            _ = ∑ u : W, ∑ k ∈ negSet, ∑ v : W, (z u * b k u) * (z v * b k v) :=
                Finset.sum_congr rfl fun u _ ↦ by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
            _ = ∑ k ∈ negSet, ∑ u : W, ∑ v : W, (z u * b k u) * (z v * b k v) := Finset.sum_comm
            _ = ∑ k ∈ negSet, (∑ u : W, z u * b k u) ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
                rw [sq, Finset.sum_mul]
                exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hrew]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 : 0 ≤ z ⬝ᵥ (_root_.Matrix.diagonal fun u ↦ 1 - M u u) *ᵥ z := by
        simp only [dotProduct, _root_.Matrix.mulVec_diagonal]
        exact Finset.sum_nonneg fun u _ ↦ by
          have : 0 ≤ 1 - M u u := sub_nonneg.mpr (hM_diag_le u)
          nlinarith [sq_nonneg (z u)]
      linarith
  have hM'_diag : ∀ u : W, M' u u = 1 := fun u ↦ by simp [M']
  have hAM' : (∑ u : W, ∑ v : W, A u v * M' u v) = -(graphEnergy H) / 2 := by
    have hdiag_drop : (∑ u : W, ∑ v : W, A u v * M' u v) = ∑ u : W, ∑ v : W, A u v * M u v :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        by_cases huv : u = v
        · subst huv; simp [A]
        · simp [M', huv]
    rw [hdiag_drop, ← hneg_sum]
    have hAspec : ∀ u v : W, A u v = ∑ j : W, ev j * b j u * b j v := fun u v ↦ by
      rw [congr_fun (congr_fun hA.spectral_theorem u) v]
      simp [b, ev, _root_.Matrix.mul_apply, _root_.Matrix.diagonal_apply,
        _root_.Matrix.IsHermitian.eigenvectorUnitary_apply, mul_assoc, mul_comm]
    have horth : ∀ j k : W, (∑ u : W, b j u * b k u) = if j = k then 1 else 0 := fun j k ↦ by
      have h := orthonormal_iff_ite.mp b.orthonormal k j
      rw [PiLp.inner_apply] at h
      simpa [eq_comm] using h
    have hM_ap : ∀ u v : W, M u v = ∑ k ∈ negSet, b k u * b k v := fun u v ↦ by
      simp [M, _root_.Matrix.sum_apply, _root_.Matrix.vecMulVec_apply]
    simp_rw [hM_ap]
    calc ∑ u : W, ∑ v : W, A u v * (∑ k ∈ negSet, b k u * b k v)
        = ∑ u : W, ∑ k ∈ negSet, (∑ v : W, A u v * b k v) * b k u :=
          Finset.sum_congr rfl fun u _ ↦ by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by ring
      _ = ∑ k ∈ negSet, ∑ u : W, (∑ v : W, A u v * b k v) * b k u := Finset.sum_comm
      _ = ∑ k ∈ negSet, ev k := Finset.sum_congr rfl fun k _ ↦ by
          have hAv : ∀ u : W, (∑ v : W, A u v * b k v) = ev k * b k u := fun u ↦ by
            simp_rw [hAspec u, Finset.sum_mul]; rw [Finset.sum_comm]
            calc ∑ j : W, ∑ v : W, ev j * b j u * b j v * b k v
                = ∑ j : W, ev j * b j u * ∑ v : W, b j v * b k v :=
                  Finset.sum_congr rfl fun j _ ↦ by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
              _ = ev k * b k u := by simp [horth]
          simp_rw [hAv, mul_assoc, ← Finset.mul_sum, horth k k]; simp
  have hM'_frob : (∑ u : W, ∑ v : W, if H.Adj u v then M' u v ^ 2 else 0) ≤
    (Fintype.card W : ℝ) := by
    have hleM : (∑ u : W, ∑ v : W, if H.Adj u v then M' u v ^ 2 else 0) ≤
        ∑ u : W, ∑ v : W, M u v ^ 2 :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
        split_ifs with huv
        · simp [M', huv.ne]
        · exact sq_nonneg _
    have horth : ∀ j k : W, (∑ u : W, b j u * b k u) = if j = k then 1 else 0 := fun j k ↦ by
      have h := orthonormal_iff_ite.mp b.orthonormal k j
      rw [PiLp.inner_apply] at h; simpa [eq_comm] using h
    have hM_ap : ∀ u v : W, M u v = ∑ j ∈ negSet, b j u * b j v := fun u v ↦ by
      simp [M, _root_.Matrix.sum_apply, _root_.Matrix.vecMulVec_apply]
    have hMfrob : (∑ u : W, ∑ v : W, M u v ^ 2) = (negSet.card : ℝ) := by
      simp_rw [hM_ap]
      calc ∑ u : W, ∑ v : W, (∑ j ∈ negSet, b j u * b j v) ^ 2
          = ∑ u : W, ∑ j ∈ negSet, ∑ k ∈ negSet, b j u * b k u * ∑ v : W, b j v * b k v :=
            Finset.sum_congr rfl fun u _ ↦ by
              simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦
                Finset.sum_congr rfl fun v _ ↦ by ring
        _ = ∑ u : W, ∑ j ∈ negSet, b j u * b j u :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun j hj ↦ by simp [horth, hj]
        _ = ∑ j ∈ negSet, ∑ u : W, b j u * b j u := Finset.sum_comm
        _ = (negSet.card : ℝ) := by simp [horth]
    exact hleM.trans (hMfrob.trans_le (by exact_mod_cast Finset.card_le_univ negSet))
  -- Step 3: Apply Goemans--Williamson Gaussian hyperplane rounding
  -- (`Cslib.Algorithms.Lean.MaxCut`).
  let S := CFC.sqrt M'
  have hSS : S * Sᵀ = M' := hM'_psd.sqrt_mul_transpose_sqrt
  let x : W → EuclideanSpace ℝ W := fun u ↦ WithLp.toLp 2 fun k ↦ S u k
  have hx_inner : ∀ u v : W, ⟪x u, x v⟫ = M' u v := fun u v ↦ by
    have h := congr_fun (congr_fun hSS u) v
    simpa [x, PiLp.inner_apply, _root_.Matrix.mul_apply, mul_comm] using h
  have hx_norm : ∀ u : W, ‖x u‖ = 1 := fun u ↦ by
    have h : ‖x u‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hx_inner, hM'_diag]
    nlinarith [norm_nonneg (x u)]
  let D : Finset (W × W) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ H.Adj p.1 p.2
  let ends : D → W × W := Subtype.val
  let wt : D → ℝ := fun _ ↦ 1 / 2
  have hcut_eq : ∀ side : W → Bool,
      Cslib.Algorithms.Lean.MaxCut.cutValue ends wt side = (cutCard H side : ℝ) := by
    intro side
    have h2 : (2 : ℝ) * (cutCard H side : ℝ) =
        ∑ u : W, ∑ v : W, if H.Adj u v ∧ side u ≠ side v then (1 : ℝ) else 0 := by
      exact_mod_cast two_mul_cutCard H side
    have hcv : 2 * Cslib.Algorithms.Lean.MaxCut.cutValue ends wt side =
        ∑ u : W, ∑ v : W, if H.Adj u v ∧ side u ≠ side v then (1 : ℝ) else 0 := by
      simp only [Cslib.Algorithms.Lean.MaxCut.cutValue, ends, wt, Finset.mul_sum]
      calc ∑ e : D, 2 * (if side e.1.1 ≠ side e.1.2 then (1 / 2 : ℝ) else 0)
          = ∑ p ∈ D, if side p.1 ≠ side p.2 then (1 : ℝ) else 0 := by
            rw [← Finset.sum_coe_sort D]
            exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> norm_num
        _ = _ := by
            rw [Finset.sum_filter, Finset.sum_product]
            exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
              by_cases h1 : H.Adj u v <;> by_cases h2 : side u ≠ side v <;> simp [h1, h2]
    linarith
  obtain ⟨r, hr⟩ := exists_integral_le
    (Cslib.Algorithms.Lean.MaxCut.integrable_cutValue_hyperplaneSide ends wt x
      (stdGaussian (EuclideanSpace ℝ W)))
  rw [Cslib.Algorithms.Lean.MaxCut.integral_cutValue_hyperplaneSide ends wt hx_norm,
    hcut_eq] at hr
  have hmax_ge : (∑ e : D, (1 / 2 : ℝ) * (Real.arccos (M' e.1.1 e.1.2) / Real.pi)) ≤
      (maxCut H : ℝ) := by
    have hmc : (cutCard H (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide x r) : ℝ) ≤ maxCut H := by
      exact_mod_cast cutCard_le_maxCut H _
    refine le_trans ?_ (hr.trans hmc)
    exact le_of_eq (Finset.sum_congr rfl fun e _ ↦ by simp [ends, wt, hx_inner])
  have hD_card : (D.card : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by
    have hd : D.card = ∑ u : W, H.degree u := by
      simp only [D, Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
        simp [_root_.SimpleGraph.neighborFinset]
    rw [hd]; exact_mod_cast H.sum_degrees_eq_twice_card_edges
  have harc_lb :
      (H.edgeFinset.card : ℝ) / 2 + graphEnergy H / (4 * Real.pi) -
        (Fintype.card W : ℝ) / (2 * Real.pi) ≤
      ∑ e : D, (1 / 2 : ℝ) * (Real.arccos (M' e.1.1 e.1.2) / Real.pi) := by
    have hstep : (∑ p ∈ D, (1 / (2 * Real.pi)) *
        (Real.pi / 2 - M' p.1 p.2 - M' p.1 p.2 ^ 2)) ≤
        ∑ e : D, (1 / 2 : ℝ) * (Real.arccos (M' e.1.1 e.1.2) / Real.pi) := by
      rw [← Finset.sum_coe_sort D]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have hcs : |M' e.1.1 e.1.2| ≤ 1 := by
        rw [← hx_inner]; simpa [hx_norm] using abs_real_inner_le_norm (x e.1.1) (x e.1.2)
      have h12 := abs_le.mp hcs
      have hpi := Real.pi_pos
      have h := mul_le_mul_of_nonneg_left (pi_div_two_sub_sub_sq_le_arccos h12.1 h12.2)
        (show 0 ≤ 1 / (2 * Real.pi) by positivity)
      exact h.trans_eq (by ring)
    refine le_trans ?_ hstep
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, hD_card]
    have hsum1 : (∑ p ∈ D, M' p.1 p.2) = -(graphEnergy H) / 2 := by
      rw [← hAM', Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        simp [A, _root_.SimpleGraph.adjMatrix_apply]
    have hsum2 : (∑ p ∈ D, M' p.1 p.2 ^ 2) ≤ (Fintype.card W : ℝ) := by
      rw [Finset.sum_filter, Finset.sum_product]; exact hM'_frob
    rw [hsum1]
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2pi : 0 ≤ 1 / (2 * Real.pi) := by positivity
    have hmul2 := mul_le_mul_of_nonneg_left hsum2 h2pi
    have halg : (1 / (2 * Real.pi)) *
        (2 * (H.edgeFinset.card : ℝ) * (Real.pi / 2) - -(graphEnergy H) / 2 -
          (Fintype.card W : ℝ)) =
        (H.edgeFinset.card : ℝ) / 2 + graphEnergy H / (4 * Real.pi) -
          (Fintype.card W : ℝ) / (2 * Real.pi) := by
      field_simp [hpi.ne']; ring
    linarith
  have hsp1 : graphEnergy H / (4 * Real.pi) - (Fintype.card W : ℝ) / (2 * Real.pi) ≤
      cutSurplus H := by
    unfold cutSurplus; linarith [harc_lb.trans hmax_ge]
  have hsp2 : (Fintype.card W : ℝ) / 6 ≤ cutSurplus H :=
    card_div_six_le_cutSurplus H hH_noiso
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcomb : graphEnergy H ≤ (4 * Real.pi + 12) * cutSurplus H := by
    have h3 : (Fintype.card W : ℝ) / (2 * Real.pi) ≤ (3 / Real.pi) * cutSurplus H := by
      have := mul_le_mul_of_nonneg_left hsp2 (show 0 ≤ 3 / Real.pi by positivity)
      exact le_of_eq_of_le (by field_simp [hpi.ne']; ring) this
    have h4 : graphEnergy H / (4 * Real.pi) ≤ (1 + 3 / Real.pi) * cutSurplus H := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * Real.pi by positivity)
    exact le_of_eq_of_le (by field_simp [hpi.ne'])
      (h5.trans_eq (by field_simp [hpi.ne']; ring))
  have h40 : 4 * Real.pi + 12 ≤ 40 := by linarith [Real.pi_lt_four]
  have hcomb' : graphEnergy H ≤ 40 * cutSurplus H :=
    hcomb.trans (mul_le_mul_of_nonneg_right h40 (cutSurplus_nonneg H))
  linarith

/-- **Graph energy lower bound on MaxCut surplus**: for every finite simple graph `G`,
`graphEnergy G / 40 ≤ cutSurplus G` (in fact `graphEnergy G / (4 * π + 12) ≤ cutSurplus G`). -/
theorem graphEnergy_div_forty_le_cutSurplus [Fintype V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    graphEnergy G / 40 ≤ cutSurplus G := by
  classical
  let S : Finset V := Finset.univ.filter fun v ↦ 0 < G.degree v
  have hiso : ∀ v : V, v ∉ S → G.degree v = 0 := fun v hv ↦
    Nat.eq_zero_of_not_pos (by simpa [S] using hv)
  have hS_noiso : ∀ x : S, 0 < (G.induce (S : Set V)).degree x := fun x ↦ by
    have hx : 0 < (G.neighborFinset x.1).card := by
      rw [_root_.SimpleGraph.card_neighborFinset_eq_degree]; exact (Finset.mem_filter.mp x.2).2
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hx
    have hxy := (_root_.SimpleGraph.mem_neighborFinset G x.1 y).mp hy
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, by
      rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨x.1, (_root_.SimpleGraph.mem_neighborFinset G y x.1).mpr hxy.symm⟩⟩
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr
      ⟨⟨y, hyS⟩, (_root_.SimpleGraph.mem_neighborFinset _ x ⟨y, hyS⟩).mpr hxy⟩
  rw [← cutSurplus_induce_eq_of_forall_notMem_degree_zero G S hiso,
    ← graphEnergy_induce_eq_of_forall_notMem_degree_zero G S hiso]
  exact graphEnergy_div_forty_le_cutSurplus_of_noiso (G.induce (S : Set V)) hS_noiso

-- Non-vacuity witness on `⊤ : SimpleGraph (Fin 3)` (`maxCut = 2`, `cutSurplus = 1/2 = 3/6`).
example :
    let G : _root_.SimpleGraph (Fin 3) := ⊤
    (∀ v : Fin 3, 0 < G.degree v) ∧ cutSurplus G = 1 / 2 ∧
      (Fintype.card (Fin 3) : ℝ) / 6 ≤ cutSurplus G ∧ graphEnergy G / 40 ≤ cutSurplus G := by
  intro G
  have hnoiso : ∀ v : Fin 3, 0 < G.degree v := by decide
  have hmc : maxCut G = 2 := le_antisymm
    (by obtain ⟨s, hs⟩ := exists_cutCard_eq_maxCut G; rw [← hs]
        exact (by decide : ∀ s : Fin 3 → Bool, cutCard G s ≤ 2) s)
    ((show cutCard G (fun i ↦ i == 0) = 2 by decide) ▸ cutCard_le_maxCut G (fun i ↦ i == 0))
  have hsp : cutSurplus G = 1 / 2 := by
    unfold cutSurplus; rw [hmc, (by decide : G.edgeFinset.card = 3)]; norm_num
  exact ⟨hnoiso, hsp, card_div_six_le_cutSurplus G hnoiso, graphEnergy_div_forty_le_cutSurplus G⟩

end SimpleGraph
end PaperLib
