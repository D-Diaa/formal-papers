module

public import PaperLib.Combinatorics.Hypergraph.Hypertree
public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.Combinatorics.Polytope.Nestohedron.Polytope

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Convex.Combination
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hypertree Transpose Duality and Postnikov's Minkowski-Sum Lattice Formula

Proves Kálmán's transpose duality theorem (`MultiHypergraph.card_hypertrees_dual`) via integer
min-cost flag flows and cost-coherent Levi spanning trees (Postnikov 2009, *Int. Math. Res. Not.
IMRN*, no. 6, 1026–1106; Kálmán 2013, *Adv. Math.* 244, 823–873), and Postnikov's lattice-point
formulas for unsigned Minkowski sums of coordinate simplices
(`LatticePolytope.ehrCount_minkowskiSumSimplices`,
`LatticePolytope.ehrCount_minkowskiSumSimplices_of_mem_root`).

## Main declarations

- `MultiHypergraph.card_hypertrees_dual`, `MultiHypergraph.nestedTwoThree`,
  `MultiHypergraph.card_hypertrees_nestedTwoThree`
- `LatticePolytope.coordSimplex`, `LatticePolytope.minkowskiSumSimplices`,
  `LatticePolytope.trimmedDraconianFamily`, `LatticePolytope.draconianFamily`,
  `LatticePolytope.ehrCount_minkowskiSumSimplices`,
  `LatticePolytope.ehrCount_minkowskiSumSimplices_of_mem_root`
-/

public section
open scoped Finset Pointwise
namespace MultiHypergraph
open Finset Function SimpleGraph
variable {V E : Type*}

private def dualSub (H : MultiHypergraph V E) (T : SimpleGraph (H.verts ⊕ H.edges)) :
    SimpleGraph (H.dual.verts ⊕ H.dual.edges) :=
  { Adj := fun u w ↦ T.Adj (Equiv.sumComm H.edges H.verts u) (Equiv.sumComm H.edges H.verts w)
    symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ T.loopless.irrefl _ h⟩ }

private lemma dualSub_tree_iff (H : MultiHypergraph V E) (T : SimpleGraph (H.verts ⊕ H.edges)) :
    H.dual.IsSpanningTreeOfLevi (dualSub H T) ↔ H.IsSpanningTreeOfLevi T := by
  let iso : T ≃g dualSub H T :=
    ⟨Equiv.sumComm H.verts H.edges, fun {u w} ↦ by cases u <;> cases w <;> exact Iff.rfl⟩
  rw [isSpanningTreeOfLevi_iff, isSpanningTreeOfLevi_iff, ← iso.isTree_iff]
  exact and_congr_left' ⟨fun h u w r ↦ H.leviGraphDualIso.map_rel_iff.mp (h (by
    cases u <;> cases w <;> exact r)), fun h u w r ↦ H.leviGraphDualIso.symm.map_rel_iff.mp (h r)⟩

private lemma sum_pow_two_inj : ∀ {n : ℕ} {S₁ S₂ : Finset (Fin n)},
    ∑ i ∈ S₁, (2 : ℤ) ^ (i : ℕ) = ∑ i ∈ S₂, (2 : ℤ) ^ (i : ℕ) → S₁ = S₂
  | 0, _, _, _ => Subsingleton.elim _ _
  | n + 1, S₁, S₂, h => by
    have hsp (S : Finset (Fin (n + 1))) : ∑ i ∈ S, (2 : ℤ) ^ (i : ℕ) = (if 0 ∈ S then 1 else 0) +
        2 * ∑ j ∈ univ.filter (fun j : Fin n ↦ j.succ ∈ S), (2 : ℤ) ^ (j : ℕ) := by
      conv_lhs => rw [← univ_inter S, ← sum_ite_mem]
      rw [Fin.sum_univ_succ, sum_filter, mul_sum]; simp [pow_succ', mul_ite]
    rw [hsp S₁, hsp S₂] at h
    have h0 : (0 : Fin (n + 1)) ∈ S₁ ↔ 0 ∈ S₂ := by
      by_cases m₁ : (0 : Fin (n + 1)) ∈ S₁ <;>
        by_cases m₂ : (0 : Fin (n + 1)) ∈ S₂ <;> simp_all <;> omega
    have htl := sum_pow_two_inj (S₁ := univ.filter fun j : Fin n ↦ j.succ ∈ S₁)
      (S₂ := univ.filter fun j : Fin n ↦ j.succ ∈ S₂) (by
        by_cases m₁ : (0 : Fin (n + 1)) ∈ S₁ <;> simp_all)
    ext i; cases i using Fin.cases <;> [exact h0; simpa using congrArg (_ ∈ ·) htl]

section FlowHelpers
variable {W : Type*} {T : SimpleGraph W}
private noncomputable def tPath (hT : T.IsTree) (a b : W) := (hT.existsUnique_path a b).choose

private lemma tPath_path (hT : T.IsTree) (a b : W) : (tPath hT a b).IsPath :=
  (hT.existsUnique_path a b).choose_spec.1

private lemma eq_tPath (hT : T.IsTree) {a b : W} {p : T.Walk a b} (hp : p.IsPath) :
    p = tPath hT a b := (hT.existsUnique_path a b).choose_spec.2 p hp

private def inSide (hT : T.IsTree) (u v z : W) : Prop := v ∉ (tPath hT z u).support

private lemma not_inSide_iff (hT : T.IsTree) {u v : W} (h : T.Adj u v) (z : W) :
    ¬ inSide hT u v z ↔ inSide hT v u z :=
  ⟨hT.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath (tPath_path hT z u)
    (tPath_path hT z v) h ∘ Classical.not_not.mp, Classical.not_not.mpr ∘
    hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (tPath_path hT z u)
      (tPath_path hT z v) h⟩

private def SubsetSumInj (H : MultiHypergraph V E) (c : V → E → ℤ) : Prop := ∀ P₁ P₂ :
  Finset (H.verts × H.edges), ∑ p ∈ P₁, c p.1.1 p.2.1 = ∑ p ∈ P₂, c p.1.1 p.2.1 → P₁ = P₂

private def IsCostCoherent (H : MultiHypergraph V E) (c : V → E → ℤ)
    (T : SimpleGraph (H.verts ⊕ H.edges)) : Prop := H.IsSpanningTreeOfLevi T ∧ ∃ (u : H.verts → ℤ)
  (v : H.edges → ℤ), (∀ x y, T.Adj (Sum.inl x) (Sum.inr y) → u x + v y = c x.1 y.1) ∧
  (∀ x y, H.leviGraph.Adj (Sum.inl x) (Sum.inr y) → ¬ T.Adj (Sum.inl x) (Sum.inr y) →
    u x + v y < c x.1 y.1)

private def IsFlagFlow (H : MultiHypergraph V E) (f : E → ℕ) (w : H.verts → H.edges → ℕ) : Prop :=
  (∀ x y, ¬ H.leviGraph.Adj (Sum.inl x) (Sum.inr y) → w x y = 0) ∧
    (∀ x, ∑ y, w x y = #H.edges) ∧ (∀ y, ∑ x, w x y = #H.edges * f y.1 + 1)

private lemma sum_adj_not_inSide {H : MultiHypergraph V E} {T : SimpleGraph (H.verts ⊕ H.edges)}
    (hT : T.IsTree) (w₀ : H.verts ⊕ H.edges) [DecidableEq H.verts] [DecidableEq H.edges]
    [∀ v, DecidablePred (inSide hT w₀ v)] [DecidablePred (T.Adj w₀)] :
    ∑ v ∈ univ.filter (T.Adj w₀), #(univ.filter fun y' : H.edges ↦
      ¬ inSide hT w₀ v (Sum.inr y')) = #(univ.filter fun y' : H.edges ↦ Sum.inr y' ≠ w₀) := by
  have hmaps : Set.MapsTo (fun y' : H.edges ↦ (tPath hT w₀ (Sum.inr y')).snd)
      (univ.filter fun y' : H.edges ↦ Sum.inr y' ≠ w₀ : Set H.edges)
      (univ.filter (T.Adj w₀) : Set _) := fun y' hy' ↦ mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
    (tPath hT w₀ (Sum.inr y')).adj_snd (Walk.not_nil_of_ne (mem_filter.mp hy').2.symm)⟩)
  have hns {v z} (hz : z ≠ w₀) (h : T.Adj w₀ v) :
      ¬ inSide hT w₀ v z ↔ v = (tPath hT w₀ z).snd := by
    rw [inSide, Classical.not_not, ← eq_tPath hT (tPath_path hT w₀ z).reverse,
      Walk.support_reverse, List.mem_reverse]
    refine ⟨fun hv ↦ hT.isAcyclic.eq_snd_of_adj_start (tPath_path hT w₀ z) h hv, fun hv ↦ ?_⟩
    rw [hv, ← congrArg Walk.support ((tPath hT w₀ z).cons_tail_eq (Walk.not_nil_of_ne hz.symm)),
      Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun v hv ↦ congrArg card (Finset.ext_iff.mpr fun y' ↦ ?_)
  have hadj := (mem_filter.mp hv).2; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hn ↦ let hne : Sum.inr y' ≠ w₀ := fun h ↦ by {
      subst h; rw [inSide, ← eq_tPath hT Walk.IsPath.nil, Walk.support_nil, List.mem_singleton]
        at hn; exact hn hadj.symm.ne }
    ⟨hne, ((hns hne hadj).mp hn).symm⟩, fun ⟨hne, heq⟩ ↦ (hns hne hadj).mpr heq.symm⟩

private lemma card_adj_inr_eq {H : MultiHypergraph V E} {T : SimpleGraph (H.verts ⊕ H.edges)}
    (hT_le : T ≤ H.leviGraph) (hT : T.IsTree) (hV : H.verts.Nonempty) (y₀ : H.edges)
    [∀ x : H.verts, Decidable (T.Adj (Sum.inl x) (Sum.inr y₀))] :
    #(univ.filter fun x : H.verts ↦ T.Adj (Sum.inl x) (Sum.inr y₀)) =
      H.trimmedEdgeDeg T y₀.1 + 1 := by
  let N := univ.filter fun x : H.verts ↦ T.Adj (Sum.inl x) (Sum.inr y₀)
  have hN_eq : T.neighborSet (Sum.inr y₀) = Sum.inl '' (N : Set H.verts) := by
    ext z; cases z <;> [simp [N, mem_neighborSet, adj_comm]; simp [mem_neighborSet, show
      ¬ T.Adj (Sum.inr y₀) (Sum.inr _) from fun h ↦ H.not_leviGraph_adj_inr_inr _ _ (hT_le h)]]
  rcases hV with ⟨v₀, hv₀⟩; rcases hT.connected (Sum.inr y₀) (Sum.inl ⟨v₀, hv₀⟩) with ⟨wk⟩
  rcases hN_eq ▸ (mem_neighborSet T _ _).mpr (wk.adj_snd (Walk.not_nil_of_ne (by simp))) with
    ⟨x, hxN, _⟩
  have : 1 ≤ #N := card_pos.mpr ⟨x, hxN⟩
  rw [trimmedEdgeDeg_of_mem y₀.2, show (T.neighborSet (Sum.inr ⟨y₀.1, y₀.2⟩)).ncard = #N from by
    change (T.neighborSet (Sum.inr y₀)).ncard = #N
    rw [hN_eq, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]]
  dsimp only [N] at *; omega

private lemma tree_flagFlow {H : MultiHypergraph V E} {T : SimpleGraph (H.verts ⊕ H.edges)}
    (hT_le : T ≤ H.leviGraph) (hT : T.IsTree) (hV : H.verts.Nonempty) :
    ∃ w : H.verts → H.edges → ℕ, IsFlagFlow H (H.trimmedEdgeDeg T) w ∧
      ∀ x y, ¬ T.Adj (Sum.inl x) (Sum.inr y) → w x y = 0 := by
  classical
  let w (x : H.verts) (y : H.edges) := if T.Adj (Sum.inl x) (Sum.inr y) then
    #(univ.filter fun y' : H.edges ↦ ¬ inSide hT (Sum.inl x) (Sum.inr y) (Sum.inr y')) else 0
  refine ⟨w, ⟨fun x y hn ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hn (hT_le h)),
    fun x₀ ↦ ?_, fun y₀ ↦ ?_⟩, fun x y hn ↦ by simp [w, hn]⟩
  · let M := univ.filter fun y : H.edges ↦ T.Adj (Sum.inl x₀) (Sum.inr y)
    have hnb : univ.filter (T.Adj (Sum.inl x₀)) = M.map Embedding.inr := by ext z; cases z <;>
      [simp [show ¬ T.Adj (Sum.inl x₀) (Sum.inl _) from fun h ↦
        H.not_leviGraph_adj_inl_inl _ _ (hT_le h)]; simp [M]]
    have hfib := sum_adj_not_inSide hT (Sum.inl x₀)
    rw [hnb, sum_map, show (univ.filter fun y' : H.edges ↦ (Sum.inr y' : H.verts ⊕ H.edges) ≠
      Sum.inl x₀) = univ by ext; simp, card_univ, Fintype.card_coe] at hfib
    rw [← sum_subset (subset_univ M) fun y _ hy ↦ by simp [w, show ¬ T.Adj (Sum.inl x₀)
      (Sum.inr y) by simpa [M] using hy], ← hfib]
    exact sum_congr rfl fun y hy ↦ by simp [w, (mem_filter.mp hy).2]
  · let N := univ.filter fun x : H.verts ↦ T.Adj (Sum.inl x) (Sum.inr y₀)
    have hnb : univ.filter (T.Adj (Sum.inr y₀)) = N.map Embedding.inl := by ext z; cases z <;>
      [simp [N, adj_comm]; simp [show ¬ T.Adj (Sum.inr y₀) (Sum.inr _) from fun h ↦
        H.not_leviGraph_adj_inr_inr _ _ (hT_le h)]]
    have hfib := sum_adj_not_inSide hT (Sum.inr y₀)
    rw [hnb, sum_map, show (univ.filter fun y' : H.edges ↦ (Sum.inr y' : H.verts ⊕ H.edges) ≠
      Sum.inr y₀) = univ.erase y₀ by ext y'; simp [ne_comm], card_erase_of_mem (mem_univ y₀),
      card_univ, Fintype.card_coe] at hfib
    have hadd : (∑ x ∈ N, w x y₀) + (#H.edges - 1) = #N * #H.edges := by
      rw [← hfib, ← sum_add_distrib, sum_congr rfl fun x hx ↦ ?_, sum_const, smul_eq_mul]
      have hadj := (mem_filter.mp hx).2; simp only [w, hadj, ↓reduceIte, Embedding.inl_apply]
      rw [show (univ.filter fun y' ↦ ¬ inSide hT (Sum.inr y₀) (Sum.inl x) (Sum.inr y')) =
        univ.filter fun y' : H.edges ↦ inSide hT (Sum.inl x) (Sum.inr y₀) (Sum.inr y') by
        ext y'; simp [not_inSide_iff hT hadj.symm], add_comm, card_filter_add_card_filter_not,
        card_univ, Fintype.card_coe]
    have : 1 ≤ #H.edges := card_pos.mpr ⟨y₀.1, y₀.2⟩; rw [sum_subset (subset_univ N) fun x _ hx ↦
      by simp [w, show ¬ T.Adj (Sum.inl x) (Sum.inr y₀) by simpa [N] using hx],
      card_adj_inr_eq hT_le hT hV y₀, add_mul, one_mul, mul_comm _ #H.edges] at hadd; omega

section WalkDelta
variable {H : MultiHypergraph V E} [DecidableEq V] [DecidableEq E]
private def dirCost (c : V → E → ℤ) : (H.verts ⊕ H.edges) → (H.verts ⊕ H.edges) → ℤ
  | Sum.inl x, Sum.inr y => c x.1 y.1 | Sum.inr y, Sum.inl x => - c x.1 y.1 | _, _ => 0

private def sDelta : (H.verts ⊕ H.edges) → (H.verts ⊕ H.edges) → H.verts → H.edges → ℤ
  | Sum.inl x', Sum.inr y', x, y => if x' = x ∧ y' = y then 1 else 0
  | Sum.inr y', Sum.inl x', x, y => if x' = x ∧ y' = y then -1 else 0 | _, _, _, _ => 0

private lemma sDelta_eq_zero {u d : H.verts ⊕ H.edges} (x : H.verts) (y : H.edges)
    (hne : s(Sum.inl x, Sum.inr y) ≠ s(u, d)) : sDelta u d x y = 0 := by
  cases u <;> cases d <;> simp only [sDelta, ite_eq_right_iff] <;>
    [(rintro ⟨rfl, rfl⟩; exact False.elim (hne rfl));
     (rintro ⟨rfl, rfl⟩; exact False.elim (hne Sym2.eq_swap))]

private def wDelta {a b : H.verts ⊕ H.edges} : H.leviGraph.Walk a b → H.verts → H.edges → ℤ
  | .nil, _, _ => 0 | @Walk.cons _ _ u d _ _ r, x, y => sDelta u d x y + wDelta r x y

private def wCost (c : V → E → ℤ) {a b : H.verts ⊕ H.edges} (p : H.leviGraph.Walk a b) : ℤ :=
  ∑ x, ∑ y, wDelta p x y * c x.1 y.1

private lemma wCost_cons (c : V → E → ℤ) {a d b : H.verts ⊕ H.edges} (h : H.leviGraph.Adj a d)
    (r : H.leviGraph.Walk d b) : wCost c (.cons h r) = dirCost c a d + wCost c r := by
  simp only [wCost, wDelta, add_mul, sum_add_distrib]; congr 1
  cases a <;> cases d <;> simp [sDelta, dirCost, ite_and]

private lemma wCost_append (c : V → E → ℤ) {a b d : H.verts ⊕ H.edges}
    (w₁ : H.leviGraph.Walk a b) (w₂ : H.leviGraph.Walk b d) :
    wCost c (w₁.append w₂) = wCost c w₁ + wCost c w₂ := by
  have app {u v w} (q₁ : H.leviGraph.Walk u v) (q₂ : H.leviGraph.Walk v w) (x y) :
      wDelta (q₁.append q₂) x y = wDelta q₁ x y + wDelta q₂ x y := by
    induction q₁ with | nil => simp [wDelta] | cons _ _ ih => simp [wDelta, ih, add_assoc]
  simp [wCost, app, add_mul, sum_add_distrib]

private lemma wCost_rev (c : V → E → ℤ) {a b : H.verts ⊕ H.edges} (p : H.leviGraph.Walk a b) :
    wCost c p.reverse = - wCost c p := by
  induction p with | nil => simp [wCost, wDelta] | @cons u d _ _ _ ih =>
    rw [Walk.reverse_cons, wCost_append, ih, wCost_cons, show wCost (H := H) c
      (Walk.nil : H.leviGraph.Walk u u) = 0 by simp [wCost, wDelta], wCost_cons]
    cases u <;> cases d <;> simp [dirCost]

private lemma wDelta_props {a b : H.verts ⊕ H.edges} (p : H.leviGraph.Walk a b) :
    (∀ x, ∑ y, wDelta p x y = (if a = Sum.inl x then 1 else 0) -
      (if b = Sum.inl x then 1 else 0)) ∧ (∀ y, ∑ x, wDelta p x y =
      (if b = Sum.inr y then 1 else 0) - (if a = Sum.inr y then 1 else 0)) ∧
    (∀ x y, s(Sum.inl x, Sum.inr y) ∉ p.edges → wDelta p x y = 0) := by
  induction p with | nil => simp [wDelta] | @cons u d _ hadj rest ih =>
    have hs1 (x) : ∑ y, sDelta u d x y = (if u = Sum.inl x then 1 else 0) -
        (if d = Sum.inl x then 1 else 0) := by
      rcases u with x' | y' <;> rcases d with x'' | y'' <;> try exact False.elim hadj
      · simp [sDelta, ite_and]
      · by_cases hx : x'' = x <;> simp [sDelta, hx]
    have hs2 (y) : ∑ x, sDelta u d x y = (if d = Sum.inr y then 1 else 0) -
        (if u = Sum.inr y then 1 else 0) := by
      rcases u with x' | y' <;> rcases d with x'' | y'' <;> try exact False.elim hadj
      · simp [sDelta, and_comm (a := x' = _), ite_and]
      · by_cases hy : y' = y <;> simp [sDelta, and_comm, hy]
    refine ⟨fun x ↦ by simp only [wDelta, sum_add_distrib, hs1 x, ih.1 x]; ring,
      fun y ↦ by simp only [wDelta, sum_add_distrib, hs2 y, ih.2.1 y]; ring, fun x y hne ↦ ?_⟩
    rw [Walk.edges_cons, List.mem_cons, not_or] at hne
    simp [wDelta, sDelta_eq_zero x y hne.1, ih.2.2 x y hne.2]

private lemma wDelta_trail {c : V → E → ℤ} (hc : SubsetSumInj H c) {a b : H.verts ⊕ H.edges}
    (p : H.leviGraph.Walk a b) (hp : p.IsTrail) :
    (∀ x y, -1 ≤ wDelta p x y ∧ wDelta p x y ≤ 1) ∧ (¬ p.Nil → wCost c p ≠ 0) := by
  have hbnd : ∀ {u v} (q : H.leviGraph.Walk u v), q.edges.Nodup →
      ∀ x y, -1 ≤ wDelta q x y ∧ wDelta q x y ≤ 1 := fun q hnod x y ↦ by
    induction q with | nil => simp [wDelta] | @cons u d _ _ r ih =>
      rw [Walk.edges_cons, List.nodup_cons] at hnod
      by_cases hs : s(Sum.inl x, Sum.inr y) = s(u, d)
      · rw [wDelta, (wDelta_props r).2.2 x y (hs ▸ hnod.1), add_zero]
        cases u <;> cases d <;> simp only [sDelta] <;> (try split_ifs) <;> omega
      · rw [wDelta, sDelta_eq_zero x y hs, zero_add]; exact ih hnod.2
  refine ⟨hbnd p hp.edges_nodup, fun hnn h0 ↦ ?_⟩
  let P := univ.filter fun q : H.verts × H.edges ↦ wDelta p q.1 q.2 = 1
  let Q := univ.filter fun q : H.verts × H.edges ↦ wDelta p q.1 q.2 = -1
  have hpt (q : H.verts × H.edges) : wDelta p q.1 q.2 * c q.1.1 q.2.1 =
      (if q ∈ P then c q.1.1 q.2.1 else 0) - (if q ∈ Q then c q.1.1 q.2.1 else 0) := by
    have := hbnd p hp.edges_nodup q.1 q.2; simp only [P, Q, mem_filter, mem_univ, true_and]
    rcases (by omega : wDelta p q.1 q.2 = 1 ∨ wDelta p q.1 q.2 = -1 ∨ wDelta p q.1 q.2 = 0)
      with h | h | h <;> simp [h]
  rw [wCost, ← Fintype.sum_prod_type'] at h0; simp_rw [hpt, sum_sub_distrib, sum_ite,
    filter_mem_eq_inter, univ_inter, sum_const_zero, add_zero] at h0
  have hall0 (x : H.verts) (y : H.edges) : wDelta p x y = 0 := by
    have hm := Finset.ext_iff.mp (hc P Q (by linarith)) (x, y)
    simp only [P, Q, mem_filter, mem_univ, true_and] at hm; have := hbnd p hp.edges_nodup x y
    by_cases h1 : wDelta p x y = 1 <;> [have := hm.mp h1; have := fun h ↦ h1 (hm.mpr h)] <;> omega
  cases p with | nil => exact hnn .nil | @cons _ d _ hadj r =>
    have hnod := hp.edges_nodup; rw [Walk.edges_cons, List.nodup_cons] at hnod
    rcases a with x₀ | y₀ <;> rcases d with x₁ | y₁ <;> try exact False.elim hadj
    · have h := hall0 x₀ y₁
      rw [wDelta, (wDelta_props r).2.2 x₀ y₁ hnod.1] at h; simp [sDelta] at h
    · have h := hall0 x₁ y₀
      rw [wDelta, (wDelta_props r).2.2 x₁ y₀ (Sym2.eq_swap ▸ hnod.1)] at h; simp [sDelta] at h
end WalkDelta

private lemma coherent_uniq {H : MultiHypergraph V E} {c : V → E → ℤ} (hV : H.verts.Nonempty)
    (hE : H.edges.Nonempty) (hc : SubsetSumInj H c) {f : E → ℕ} (hf : H.IsHypertree f) :
    ∃! T : SimpleGraph (H.verts ⊕ H.edges), IsCostCoherent H c T ∧ H.trimmedEdgeDeg T = f := by
  classical
  let fCost (w : H.verts → H.edges → ℕ) : ℤ := ∑ x, ∑ y, (w x y : ℤ) * c x.1 y.1
  let flows := (Fintype.piFinset fun _ : H.verts ↦
    Fintype.piFinset fun _ : H.edges ↦ range (#H.edges + 1)).filter (IsFlagFlow H f)
  have hfl {w} : w ∈ flows ↔ IsFlagFlow H f w := by
    simp only [flows, mem_filter, Fintype.mem_piFinset, mem_range]
    exact ⟨fun h ↦ h.2, fun hw ↦ ⟨fun x y ↦ Nat.lt_succ_of_le
      (hw.2.1 x ▸ single_le_sum (f := w x) (fun _ _ ↦ Nat.zero_le _) (mem_univ y)), hw⟩⟩
  rcases hf with ⟨T₀, ⟨hT₀_le, hT₀⟩, hdeg₀⟩
  obtain ⟨w₀, hw₀, _⟩ := tree_flagFlow hT₀_le hT₀ hV; rw [hdeg₀] at hw₀
  obtain ⟨ws, ws_mem, ws_min⟩ := exists_min_image flows fCost ⟨w₀, hfl.mpr hw₀⟩
  have hws : IsFlagFlow H f ws := hfl.mp ws_mem
  have hnoz {a} (q : H.leviGraph.Walk a a) (htr : q.IsTrail)
      (hge1 : ∀ x y, wDelta q x y = -1 → 1 ≤ ws x y) : 0 ≤ wCost c q := by
    let w' (x : H.verts) (y : H.edges) := ((ws x y : ℤ) + wDelta q x y).toNat
    have hw' (x y) : (w' x y : ℤ) = ws x y + wDelta q x y := Int.toNat_of_nonneg (by
      have := (wDelta_trail hc q htr).1 x y
      exact if hneg : wDelta q x y = -1 then by have := hge1 x y hneg; omega else by omega)
    rcases wDelta_props q with ⟨hdrow, hdcol, hdno⟩
    have hw'_fl : IsFlagFlow H f w' := ⟨fun x y hn ↦ by exact_mod_cast (by
        simp [hw', hws.1 x y hn, hdno x y fun h ↦ hn (H.leviGraph.mem_edgeSet.mp
          (q.edges_subset_edgeSet h))] : (w' x y : ℤ) = 0), fun x ↦ by exact_mod_cast (by
        simp_rw [hw', sum_add_distrib, hdrow x, sub_self, add_zero]
        exact_mod_cast hws.2.1 x : ∑ y, (w' x y : ℤ) = #H.edges), fun y ↦ by exact_mod_cast (by
        simp_rw [hw', sum_add_distrib, hdcol y, sub_self, add_zero]
        exact_mod_cast hws.2.2 y : ∑ x, (w' x y : ℤ) = (#H.edges : ℤ) * f y.1 + 1)⟩
    linarith [ws_min w' (hfl.mpr hw'_fl), show fCost w' = fCost ws + wCost c q by
      dsimp only [fCost, wCost]; simp_rw [hw', add_mul, sum_add_distrib]]
  let Ts : SimpleGraph (H.verts ⊕ H.edges) :=
    { Adj := fun u v ↦ match u, v with
        | Sum.inl x, Sum.inr y | Sum.inr y, Sum.inl x => 1 ≤ ws x y
        | _, _ => False
      symm := ⟨fun a b ↦ by cases a <;> cases b <;> exact id⟩
      loopless := ⟨fun a ↦ by cases a <;> exact id⟩ }
  have Ts_le : Ts ≤ H.leviGraph := fun a b hab ↦ by
    cases a <;> cases b <;> [exact False.elim hab; skip; skip; exact False.elim hab] <;>
      (by_contra hn; have := hws.1 _ _ hn; change 1 ≤ ws _ _ at hab; omega)
  have Ts_acyc : Ts.IsAcyclic := by
    rw [isAcyclic_iff_forall_not_isCycle]; intro a p hp
    let q := p.mapLe Ts_le; have hq_e : q.edges = p.edges := by simp [q, Walk.edges_map]
    have hq_tr : q.IsTrail := ⟨hq_e ▸ hp.edges_nodup⟩
    have hq_nn : ¬ q.Nil := by cases p <;> [exact False.elim (hp.ne_nil rfl); simp [q]]
    have hpos {u v} (r : H.leviGraph.Walk u v) (hs : ∀ e ∈ r.edges, e ∈ p.edges) (x y)
        (hn : wDelta r x y = -1) : 1 ≤ ws x y := Ts.mem_edgeSet.mp (p.edges_subset_edgeSet (hs _
      (by by_contra hno; have := (wDelta_props r).2.2 x y hno; omega)))
    have hle0 := hnoz q.reverse hq_tr.reverse (hpos q.reverse fun _ h ↦ by
      rw [Walk.edges_reverse, hq_e] at h; exact List.mem_reverse.mp h)
    rw [wCost_rev] at hle0
    exact (wDelta_trail hc q hq_tr).2 hq_nn (by
      linarith [hnoz q hq_tr (hpos q fun _ h ↦ hq_e ▸ h)])
  have Ts_conn : Ts.Connected := by
    rcases hE with ⟨e₀, he₀⟩; rw [connected_iff_exists_forall_reachable]
    refine ⟨Sum.inr ⟨e₀, he₀⟩, fun z ↦ ?_⟩
    let Lz := univ.filter fun x : H.verts ↦ Ts.Reachable z (Sum.inl x)
    let Rz := univ.filter fun y : H.edges ↦ Ts.Reachable z (Sum.inr y)
    have hzero {x y} (h : ¬ (x ∈ Lz ↔ y ∈ Rz)) : ws x y = 0 := by
      by_contra hnz; have hadj : Ts.Adj (Sum.inl x) (Sum.inr y) := Nat.pos_of_ne_zero hnz
      exact h ⟨fun hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hadj.reachable⟩,
        fun hy ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.trans hadj.symm.reachable⟩⟩
    have hL : ∑ x ∈ Lz, ∑ y ∈ Rz, ws x y = #Lz * #H.edges := by
      rw [sum_congr rfl fun x hx ↦ (sum_subset (subset_univ Rz) fun y _ hy ↦
        hzero fun h ↦ hy (h.mp hx)).trans (hws.2.1 x), sum_const, smul_eq_mul]
    have hR : ∑ y ∈ Rz, ∑ x ∈ Lz, ws x y = #H.edges * (∑ y ∈ Rz, f y.1) + #Rz := by
      rw [sum_congr rfl fun y hy ↦ (sum_subset (subset_univ Lz) fun x _ hx ↦
        hzero fun h ↦ hx (h.mpr hy)).trans (hws.2.2 y), sum_add_distrib, ← mul_sum, sum_const,
        smul_eq_mul, mul_one]
    have hcut : #H.edges * (∑ y ∈ Rz, f y.1) + #Rz = #H.edges * #Lz := by
      linarith [sum_comm (s := Lz) (t := Rz) (f := ws), mul_comm #Lz #H.edges]
    have hdvd : #H.edges ∣ #Rz := (Nat.dvd_add_right ⟨∑ y ∈ Rz, f y.1, rfl⟩).mp ⟨#Lz, hcut⟩
    have hRz_pos : 0 < #Rz := by
      by_contra h0; have hRz0 : Rz = ∅ := card_eq_zero.mp (by omega)
      rw [hRz0, card_empty, sum_empty, mul_zero, add_zero] at hcut
      have : 1 ≤ #H.edges := card_pos.mpr ⟨e₀, he₀⟩
      have hLz0 : Lz = ∅ := card_eq_zero.mp (by nlinarith)
      rcases z with x | y <;> [exact notMem_empty x (hLz0 ▸ mem_filter.mpr ⟨mem_univ _, .rfl⟩);
        exact notMem_empty y (hRz0 ▸ mem_filter.mpr ⟨mem_univ _, .rfl⟩)]
    have hRz_u := eq_univ_of_card Rz ((le_antisymm (by simpa using card_le_card (subset_univ Rz))
      (Nat.le_of_dvd hRz_pos hdvd)).trans (Fintype.card_coe _).symm)
    exact (mem_filter.mp (hRz_u ▸ mem_univ (⟨e₀, he₀⟩ : H.edges))).2.symm
  have hTs : Ts.IsTree := ⟨Ts_conn, Ts_acyc⟩; have hdeg : H.trimmedEdgeDeg Ts = f := by
    rcases hE with ⟨e₀, he₀⟩; have : 1 ≤ #H.edges := card_pos.mpr ⟨e₀, he₀⟩
    have hle_fg (y : H.edges) : f y.1 ≤ H.trimmedEdgeDeg Ts y.1 := by
      let Ny := univ.filter fun x : H.verts ↦ Ts.Adj (Sum.inl x) (Sum.inr y)
      have h1 : ∑ x, ws x y ≤ #Ny * #H.edges := by
        rw [← sum_subset (subset_univ Ny) fun x _ hx ↦ by
          have hn : ¬ Ts.Adj (Sum.inl x) (Sum.inr y) := by simpa [Ny] using hx
          change ¬ 1 ≤ ws x y at hn; omega]
        exact (sum_le_sum fun x _ ↦ hws.2.1 x ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (mem_univ y)).trans_eq (by simp)
      have := hws.2.2 y; rw [card_adj_inr_eq Ts_le hTs hV y] at h1; nlinarith
    rcases (H.isHypertree_iff_polymatroid hV f).mp ⟨T₀, ⟨hT₀_le, hT₀⟩, hdeg₀⟩ with ⟨hf_o, _, _⟩
    rcases (H.isHypertree_iff_polymatroid hV _).mp ⟨Ts, ⟨Ts_le, hTs⟩, rfl⟩ with ⟨hg_o, _, _⟩
    have heq_on := (sum_eq_sum_iff_of_le fun e he ↦ hle_fg ⟨e, he⟩).mp (by omega)
    ext e; by_cases he : e ∈ H.edges <;> [exact (heq_on e he).symm; rw [hg_o e he, hf_o e he]]
  have hcoh : IsCostCoherent H c Ts := by
    rcases hV with ⟨v₀, hv₀⟩; let r : H.verts ⊕ H.edges := Sum.inl ⟨v₀, hv₀⟩
    let pot (z : H.verts ⊕ H.edges) := wCost c ((tPath hTs r z).mapLe Ts_le)
    let u (x : H.verts) := - pot (Sum.inl x); let v (y : H.edges) := pot (Sum.inr y)
    have hcat {p q r'} (w : Ts.Walk p q) (h : Ts.Adj q r') :
        wCost c ((w.concat h).mapLe Ts_le) = wCost c (w.mapLe Ts_le) + dirCost c q r' := by
      rw [Walk.concat_eq_append, Walk.mapLe_append]
      change wCost c ((w.mapLe Ts_le).append (.cons (Ts_le h) .nil)) = _
      rw [wCost_append, wCost_cons, show wCost (H := H) c (Walk.nil : H.leviGraph.Walk r' r') = 0
        by simp [wCost, wDelta], add_zero]
    have hstep {a b} (hadj : Ts.Adj a b) : pot b - pot a = dirCost c a b := by
      by_cases hain : a ∈ (tPath hTs r b).support
      · rw [show pot b = _ from congrArg (wCost c ∘ Walk.mapLe Ts_le) (hTs.isAcyclic.path_concat
          (tPath_path hTs r a) (tPath_path hTs r b) hadj hain), comp_apply, hcat]; ring
      · have hbin := hTs.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
          (tPath_path hTs r a) (tPath_path hTs r b) hadj hain
        have hs : dirCost (H := H) c b a = - dirCost c a b := by
          cases a <;> cases b <;> simp [dirCost]
        rw [show pot a = _ from congrArg (wCost c ∘ Walk.mapLe Ts_le) (hTs.isAcyclic.path_concat
          (tPath_path hTs r b) (tPath_path hTs r a) hadj.symm hbin), comp_apply, hcat, hs]; ring
    have hpot_id {a b} (q : Ts.Walk a b) : wCost c (q.mapLe Ts_le) = pot b - pot a := by
      induction q with | nil => simp [Walk.mapLe, wCost, wDelta] | @cons _ _ _ hadj rest ih =>
        simp only [Walk.mapLe, Walk.map_cons, Hom.ofLE_apply] at ih ⊢
        change wCost c (.cons (Ts_le hadj) (rest.mapLe Ts_le)) = _
        rw [wCost_cons, ih, ← hstep hadj]; ring
    refine ⟨⟨Ts_le, hTs⟩, u, v, fun x y hadj ↦ ?_, fun x y hlevi hnadj ↦ ?_⟩
    · have := hstep hadj; dsimp only [dirCost, u, v] at this ⊢; linarith
    · let q₀ := tPath hTs (Sum.inr y) (Sum.inl x); let q := q₀.mapLe Ts_le
      let C := Walk.cons hlevi q; have hq_e : q.edges = q₀.edges := by simp [q, Walk.edges_map]
      have hC_tr : C.IsTrail := ((tPath_path hTs _ _).isTrail.mapLe Ts_le).cons hlevi
        (hq_e ▸ fun hm ↦ hnadj (Ts.mem_edgeSet.mp (q₀.edges_subset_edgeSet hm)))
      have hC_pos (x' y') (hneg : wDelta C x' y' = -1) : Ts.Adj (Sum.inl x') (Sum.inr y') := by
        have h01 : 0 ≤ sDelta (Sum.inl x) (Sum.inr y) x' y' := by
          simp [sDelta]; split_ifs <;> omega
        exact Ts.mem_edgeSet.mp (q₀.edges_subset_edgeSet (hq_e ▸ by
          by_contra hn; rw [wDelta, (wDelta_props q).2.2 x' y' hn] at hneg; omega))
      have := hnoz C hC_tr hC_pos; have := (wDelta_trail hc C hC_tr).2 (by simp [C])
      have : wCost c C = c x.1 y.1 - u x - v y := by
        rw [wCost_cons, hpot_id q₀]; dsimp only [dirCost, u, v]; ring
      omega
  refine ⟨Ts, ⟨hcoh, hdeg⟩, fun A ⟨⟨⟨hA_le, hA_tree⟩, u', v', heqA, hltA⟩, hfA⟩ ↦ ?_⟩
  obtain ⟨wA, hwA, hsA⟩ := tree_flagFlow hA_le hA_tree hV; rw [hfA] at hwA
  have hpot_eq {w} (hw : IsFlagFlow H f w) : ∑ x, ∑ y, (w x y : ℤ) * (u' x + v' y) =
      (∑ x, (#H.edges : ℤ) * u' x) + ∑ y, ((#H.edges : ℤ) * f y.1 + 1) * v' y := by
    simp_rw [mul_add, sum_add_distrib]; congr 1
    · exact sum_congr rfl fun x _ ↦ by
        rw [← sum_mul, show ∑ y, (w x y : ℤ) = #H.edges by exact_mod_cast hw.2.1 x]
    · rw [sum_comm]; exact sum_congr rfl fun y _ ↦ by
        rw [← sum_mul, show ∑ x, (w x y : ℤ) = (#H.edges : ℤ) * f y.1 + 1 by
          exact_mod_cast hw.2.2 y]
  have hcostA : fCost wA = ∑ x, ∑ y, (ws x y : ℤ) * (u' x + v' y) :=
    (sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
      by_cases hadj : A.Adj (Sum.inl x) (Sum.inr y) <;>
        [rw [heqA x y hadj]; simp [hsA x y hadj]]).trans ((hpot_eq hwA).trans (hpot_eq hws).symm)
  have hpt_le (x y) : (ws x y : ℤ) * (u' x + v' y) ≤ (ws x y : ℤ) * c x.1 y.1 := by
    by_cases hS : Ts.Adj (Sum.inl x) (Sum.inr y)
    · by_cases hA : A.Adj (Sum.inl x) (Sum.inr y) <;> [rw [heqA x y hA];
        exact mul_le_mul_of_nonneg_left (hltA x y (Ts_le hS) hA).le (Nat.cast_nonneg _)]
    · change ¬ 1 ≤ ws x y at hS; simp [show ws x y = 0 by omega]
  have hle_Ts : Ts ≤ A := fun a b hab ↦ by
    have hinl (x₀ y₀) (hS₀ : Ts.Adj (Sum.inl x₀) (Sum.inr y₀)) :
        A.Adj (Sum.inl x₀) (Sum.inr y₀) := by
      by_contra hA₀
      have := sum_lt_sum (fun x _ ↦ sum_le_sum fun y _ ↦ hpt_le x y) ⟨x₀, mem_univ _,
        sum_lt_sum (fun y _ ↦ hpt_le x₀ y) ⟨y₀, mem_univ _, mul_lt_mul_of_pos_left
          (hltA x₀ y₀ (Ts_le hS₀) hA₀) (by change 1 ≤ ws x₀ y₀ at hS₀; omega)⟩⟩
      linarith [ws_min wA (hfl.mpr hwA)]
    cases a <;> cases b <;> [exact False.elim hab; exact hinl _ _ hab;
      exact (hinl _ _ hab.symm).symm; exact False.elim hab]
  exact (edgeFinset_inj.mp (eq_of_subset_of_card_le (edgeFinset_mono hle_Ts)
    (by linarith [hTs.card_edgeFinset, hA_tree.card_edgeFinset]))).symm
end FlowHelpers

private lemma card_hypertrees_empty {A B : Type*} {G : MultiHypergraph A B}
    (he : G.verts = ∅ ∨ G.edges = ∅) {T'} (hT' : G.IsSpanningTreeOfLevi T') :
    #G.hypertrees = 1 := by
  have hf₀ : G.IsHypertree (G.trimmedEdgeDeg T') := ⟨T', hT', rfl⟩
  have hz (f) (hf : G.IsHypertree f) : f = 0 := he.elim hf.eq_zero_of_verts_eq_empty
    fun hE ↦ funext fun e ↦ hf.apply_eq_zero_of_notMem (by simp [hE])
  rw [show G.hypertrees = {0} from Subset.antisymm (fun f hf ↦ mem_singleton.mpr
    (hz f (mem_hypertrees_iff.mp hf))) (singleton_subset_iff.mpr
      (mem_hypertrees_iff.mpr (hz _ hf₀ ▸ hf₀)))]; rfl

private lemma card_coherent_eq {A B : Type*} (G : MultiHypergraph A B) (c' : A → B → ℤ)
    (hV : G.verts.Nonempty) (hE : G.edges.Nonempty) (hc' : SubsetSumInj G c') :
    Nat.card {T // IsCostCoherent G c' T} = #G.hypertrees := by
  classical
  let toHT : {T // IsCostCoherent G c' T} → G.hypertrees :=
    fun T ↦ ⟨G.trimmedEdgeDeg T.1, mem_hypertrees_iff.mpr ⟨T.1, T.2.1, rfl⟩⟩
  have hb : Bijective toHT := ⟨fun T₁ T₂ h ↦ by
      obtain ⟨_, _, hu⟩ := coherent_uniq hV hE hc' ⟨T₁.1, T₁.2.1, rfl⟩
      exact Subtype.ext ((hu T₁.1 ⟨T₁.2, rfl⟩).trans (hu T₂.1 ⟨T₂.2,
        (Subtype.mk.inj h).symm⟩).symm),
    fun ⟨f, hf⟩ ↦ by
      obtain ⟨T, ⟨hC, hdeg⟩, _⟩ := coherent_uniq hV hE hc' (mem_hypertrees_iff.mp hf)
      exact ⟨⟨T, hC⟩, Subtype.ext hdeg⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective toHT hb), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Kálmán's hypertree transpose duality theorem.** Every finite multi-hypergraph `H` and its
transpose dual `H.dual` have the same number of spanning hypertrees. -/
theorem card_hypertrees_dual (H : MultiHypergraph V E) : #H.dual.hypertrees = #H.hypertrees := by
  classical
  have dinv₁ (T : SimpleGraph (H.verts ⊕ H.edges)) : dualSub H.dual (dualSub H T) = T := by
    ext u w; cases u <;> cases w <;> rfl
  have dinv₂ (T' : SimpleGraph (H.dual.verts ⊕ H.dual.edges)) :
      dualSub H (dualSub H.dual T') = T' := by ext u w; cases u <;> cases w <;> rfl
  by_cases hex : ∃ T, H.IsSpanningTreeOfLevi T
  · by_cases hemp : H.verts = ∅ ∨ H.edges = ∅
    · rcases hex with ⟨T₀, hT₀⟩; rw [card_hypertrees_empty hemp hT₀,
        card_hypertrees_empty hemp.symm ((dualSub_tree_iff H T₀).mpr hT₀)]
    · push Not at hemp; let enum := Fintype.equivFin (H.verts × H.edges)
      let c (v : V) (e : E) : ℤ := if hv : v ∈ H.verts then
        if he : e ∈ H.edges then (2 : ℤ) ^ (enum (⟨v, hv⟩, ⟨e, he⟩) : ℕ) else 0 else 0
      have hc : SubsetSumInj H c := fun P₁ P₂ hsum ↦ map_inj.mp (sum_pow_two_inj
        (S₁ := P₁.map enum.toEmbedding) (S₂ := P₂.map enum.toEmbedding)
          (by simpa [sum_map, c] using hsum))
      have hcd : SubsetSumInj H.dual (fun e v ↦ c v e) := fun P₁ P₂ hsum ↦ by
        let sw : H.dual.verts × H.dual.edges ↪ H.verts × H.edges :=
          (Equiv.prodComm H.dual.verts H.dual.edges).toEmbedding
        exact map_inj.mp (hc (P₁.map sw) (P₂.map sw) (by rw [sum_map, sum_map]; exact hsum))
      have hco {T} : IsCostCoherent H.dual (fun e v ↦ c v e) (dualSub H T) ↔
          IsCostCoherent H c T :=
        ⟨fun ⟨hT, v, u, heq, hlt⟩ ↦ ⟨(dualSub_tree_iff H T).mp hT, u, v,
          fun x y h ↦ by simpa [add_comm] using heq y x h.symm, fun x y hl hn ↦ by
            simpa [add_comm] using hlt y x (H.leviGraphDualIso.map_rel_iff.mpr hl.symm)
              fun h' ↦ hn h'.symm⟩,
         fun ⟨hT, u, v, heq, hlt⟩ ↦ ⟨(dualSub_tree_iff H T).mpr hT, v, u,
          fun y x h ↦ by simpa [add_comm] using heq x y h.symm, fun y x hl hn ↦ by
            simpa [add_comm] using hlt x y (H.leviGraphDualIso.symm.map_rel_iff.mpr hl.symm)
              fun h' ↦ hn h'.symm⟩⟩
      let eqvCoh : {T // IsCostCoherent H c T} ≃
          {T' // IsCostCoherent H.dual (fun e v ↦ c v e) T'} :=
        ⟨fun T ↦ ⟨dualSub H T.1, hco.mpr T.2⟩,
         fun T' ↦ ⟨dualSub H.dual T'.1, hco.mp (by rw [dinv₂]; exact T'.2)⟩,
         fun T ↦ Subtype.ext (dinv₁ T.1), fun T' ↦ Subtype.ext (dinv₂ T'.1)⟩
      exact (card_coherent_eq H.dual _ hemp.2 hemp.1 hcd).symm.trans
        ((Nat.card_congr eqvCoh.symm).trans (card_coherent_eq H c hemp.1 hemp.2 hc))
  · have h1 : H.hypertrees = ∅ := eq_empty_iff_forall_notMem.mpr fun f hf ↦ by
      rcases mem_hypertrees_iff.mp hf with ⟨T, hT, _⟩; exact hex ⟨T, hT⟩
    have h2 : H.dual.hypertrees = ∅ := eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
      rcases mem_hypertrees_iff.mp hg with ⟨T', hT', _⟩
      exact hex ⟨dualSub H.dual T', (dualSub_tree_iff H _).mp (by rw [dinv₂]; exact hT')⟩
    rw [h1, h2]; rfl

/-- Asymmetric multi-hypergraph on `3` vertices and `2` hyperedges (`{0, 1}` and `{0, 1, 2}`). -/
def nestedTwoThree : MultiHypergraph (Fin 3) (Fin 2) :=
  ⟨univ, univ, fun e ↦ if e = 0 then {0, 1} else {0, 1, 2},
    fun _ _ ↦ subset_univ _, fun _ h ↦ False.elim (h (mem_univ _))⟩

/-- Definitional unfolding of `MultiHypergraph.nestedTwoThree`. -/
theorem nestedTwoThree_def : nestedTwoThree = ⟨univ, univ, fun e ↦ if e = 0 then {0, 1} else
    {0, 1, 2}, fun _ _ ↦ subset_univ _, fun _ h ↦ False.elim (h (mem_univ _))⟩ := by rfl

/-- Both `nestedTwoThree` and `nestedTwoThree.dual` have `2` spanning hypertrees. -/
theorem card_hypertrees_nestedTwoThree :
    #nestedTwoThree.dual.hypertrees = 2 ∧ #nestedTwoThree.hypertrees = 2 := by
  have hht : nestedTwoThree.hypertrees = {fun e ↦ if e = 0 then 0 else 2, fun _ ↦ 1} := by
    ext f; rw [mem_hypertrees_iff,
      nestedTwoThree.isHypertree_iff_polymatroid ⟨0, by simp [nestedTwoThree]⟩]
    simp only [mem_insert, mem_singleton]; refine ⟨fun ⟨_, hsum, hpoly⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hsum' : f 0 + f 1 = 2 := by
        simpa [nestedTwoThree, Fin.sum_univ_two] using Nat.succ.inj hsum
      have h0 : f 0 + 1 ≤ 2 := by
        simpa [nestedTwoThree, edgeUnionCard_eq_card_biUnion] using
          hpoly {0} (subset_univ _) (singleton_nonempty 0)
      rcases (by omega : f 0 = 0 ∧ f 1 = 2 ∨ f 0 = 1 ∧ f 1 = 1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        [left; right] <;> (ext e; fin_cases e <;> simp [*])
    · rcases h with rfl | rfl <;>
        refine ⟨by simp [nestedTwoThree], by decide, fun S _ hne ↦ ?_⟩ <;>
        (rw [edgeUnionCard_eq_card_biUnion]; revert S hne; decide)
  have hcard : #nestedTwoThree.hypertrees = 2 := by
    rw [hht, card_pair (fun h ↦ by have := congrFun h 0; norm_num at this)]
  exact ⟨(card_hypertrees_dual nestedTwoThree).trans hcard, hcard⟩
end MultiHypergraph

namespace LatticePolytope
open Finset MultiHypergraph
/-- Standard coordinate simplex $\Delta_I = \mathrm{conv}\{e_i : i \in I\} \subseteq
\mathbb{R}^\iota$, aliasing canonical `PaperLib.Nestohedron.coordSimplex`. -/
abbrev coordSimplex {ι : Type*} [DecidableEq ι] (I : Finset ι) : Set (ι → ℝ) :=
  PaperLib.Nestohedron.coordSimplex I

/-- Unsigned Minkowski sum $\sum_{a \in S} y_a \Delta_{I_a} \subseteq \mathbb{R}^\iota$. -/
noncomputable def minkowskiSumSimplices {ι A : Type*} [DecidableEq ι] (S : Finset A)
    (I : A → Finset ι) (y : A → ℕ) : Set (ι → ℝ) :=
  ∑ a ∈ S, (y a : ℝ) • PaperLib.Nestohedron.coordSimplex (I a)

/-- Definitional characterization of `LatticePolytope.minkowskiSumSimplices`. -/
theorem minkowskiSumSimplices_def {ι A : Type*} [DecidableEq ι] (S : Finset A)
    (I : A → Finset ι) (y : A → ℕ) :
    minkowskiSumSimplices S I y =
      ∑ a ∈ S, (y a : ℝ) • PaperLib.Nestohedron.coordSimplex (I a) := by rfl

@[simp] theorem minkowskiSumSimplices_empty {ι A : Type*} [DecidableEq ι] (I : A → Finset ι)
    (y : A → ℕ) : minkowskiSumSimplices (∅ : Finset A) I y = {0} := by
  rw [minkowskiSumSimplices_def, sum_empty]; rfl

private noncomputable def draconianGen {ι A : Type*} (k : ℕ) (S : Finset A)
    (I : A → Finset ι) : Finset (A → ℕ) :=
  @filter (A → ℕ) (fun α ↦ (∀ a ∉ S, α a = 0) ∧ ∀ E ⊆ S, E.Nonempty →
      (∑ a ∈ E, α a) + k ≤ #(@Finset.biUnion A ι (Classical.decEq ι) E I)) (Classical.decPred _)
    ((@Fintype.piFinset S (Classical.decEq S) _ (fun _ ↦ ℕ) fun a ↦ range (#(I a.1) + 1)).map
      ⟨fun g a ↦ @dite _ (a ∈ S) (Classical.dec _) (fun ha ↦ g ⟨a, ha⟩) fun _ ↦ 0,
      fun _ _ h ↦ funext fun ⟨a, ha⟩ ↦ by
        have heq := congrFun h a; dsimp only at heq; split_ifs at heq; exact heq⟩)

private lemma mem_draconianGen {ι A : Type*} [DecidableEq ι] {k : ℕ} {S : Finset A}
    {I : A → Finset ι} {α : A → ℕ} : α ∈ draconianGen k S I ↔
      (∀ a ∉ S, α a = 0) ∧ ∀ E ⊆ S, E.Nonempty → (∑ a ∈ E, α a) + k ≤ #(E.biUnion I) := by
  have hbi (E : Finset A) : #(@Finset.biUnion A ι (Classical.decEq ι) E I) = #(E.biUnion I) := by
    rw [Subsingleton.elim (Classical.decEq ι) inferInstance]
  simp only [draconianGen, @mem_filter _ _ (Classical.decPred _), hbi]
  refine ⟨fun h ↦ h.2, fun ⟨hout, hP⟩ ↦ ⟨mem_map.mpr ⟨fun a ↦ α a.1, ?_, ?_⟩, hout, hP⟩⟩
  · rw [@Fintype.mem_piFinset S (Classical.decEq S)]; rintro ⟨a, ha⟩
    have h1 := hP {a} (singleton_subset_iff.mpr ha) (singleton_nonempty a)
    rw [sum_singleton, singleton_biUnion] at h1; dsimp only; exact mem_range.mpr (by omega)
  · ext a; change @dite _ (a ∈ S) (Classical.dec _) (fun _ ↦ α a) (fun _ ↦ 0) = α a
    split_ifs with ha <;> [rfl; exact (hout a ha).symm]

/-- Trimmed dragon-marriage degree family supported on $S$. -/
noncomputable def trimmedDraconianFamily {ι A : Type*} (S : Finset A) (I : A → Finset ι) :
    Finset (A → ℕ) := draconianGen 1 S I

/-- Membership characterization of `LatticePolytope.trimmedDraconianFamily`. -/
@[simp, grind =] theorem mem_trimmedDraconianFamily_iff {ι A : Type*} [DecidableEq ι]
    {S : Finset A} {I : A → Finset ι} {α : A → ℕ} : α ∈ trimmedDraconianFamily S I ↔
      (∀ a ∉ S, α a = 0) ∧ ∀ E ⊆ S, E.Nonempty → (∑ a ∈ E, α a) + 1 ≤ #(E.biUnion I) :=
  mem_draconianGen

/-- Postnikov dragon-marriage degree family supported on $S$. -/
noncomputable def draconianFamily {ι A : Type*} (S : Finset A) (J : A → Finset ι) :
    Finset (A → ℕ) := draconianGen 0 S J

/-- Membership characterization of `LatticePolytope.draconianFamily`. -/
@[simp, grind =] theorem mem_draconianFamily_iff {ι A : Type*} [DecidableEq ι]
    {S : Finset A} {J : A → Finset ι} {α : A → ℕ} : α ∈ draconianFamily S J ↔
      (∀ a ∉ S, α a = 0) ∧ ∀ E ⊆ S, E.Nonempty → ∑ a ∈ E, α a ≤ #(E.biUnion J) := by
  rw [draconianFamily]; simpa using mem_draconianGen (k := 0) (S := S) (I := J) (α := α)

/-- Erasing a common root coordinate $i_0 \in \bigcap_{a \in S} I_a$ identifies
`trimmedDraconianFamily` with `draconianFamily`. -/
theorem trimmedDraconianFamily_eq_draconianFamily_erase {ι A : Type*} [DecidableEq ι]
    {S : Finset A} {I : A → Finset ι} {i₀ : ι} (hroot : ∀ a ∈ S, i₀ ∈ I a) :
    trimmedDraconianFamily S I = draconianFamily S (fun a ↦ (I a).erase i₀) := by
  ext α; rw [mem_trimmedDraconianFamily_iff, mem_draconianFamily_iff]
  refine and_congr_right' (forall₂_congr fun E hES ↦ forall_congr' fun ⟨a₀, ha₀⟩ ↦ ?_)
  have hbi_eq : E.biUnion I = insert i₀ (E.biUnion fun a ↦ (I a).erase i₀) := by
    ext x; simp only [mem_biUnion, mem_insert, mem_erase]
    exact ⟨fun ⟨a, haE, hx⟩ ↦ if hxi : x = i₀ then Or.inl hxi else Or.inr ⟨a, haE, hxi, hx⟩,
      fun h ↦ h.elim (fun hxi ↦ ⟨a₀, ha₀, hxi ▸ hroot a₀ (hES ha₀)⟩) fun ⟨a, h, _, x⟩ ↦ ⟨a, h, x⟩⟩
  rw [hbi_eq, card_insert_of_notMem (by simp)]; omega

private lemma mem_finset_sum_set {M α : Type*} [AddCommMonoid M] (S : Finset α) (P : α → Set M)
    (x : M) : x ∈ ∑ a ∈ S, P a ↔ ∃ f : α → M, (∀ a ∈ S, f a ∈ P a) ∧ ∑ a ∈ S, f a = x := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => simp [Set.mem_zero, eq_comm] | @insert a₀ F ha₀ ih =>
    rw [sum_insert ha₀, Set.mem_add]; refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ?_, fun ⟨f, hf, hs⟩ ↦ ?_⟩
    · rcases (ih v).mp hv with ⟨g, hg, hsum⟩; refine ⟨Function.update g a₀ u, fun a ha ↦ ?_, ?_⟩
      · rcases mem_insert.mp ha with rfl | haF <;> [simpa using hu;
          simpa [Function.update_of_ne (fun h : a = a₀ ↦ ha₀ (h ▸ haF))] using hg a haF]
      · rw [sum_insert ha₀, Function.update_self, sum_congr rfl fun a ha ↦
          Function.update_of_ne (fun h : a = a₀ ↦ ha₀ (h ▸ ha)) u g, hsum, huv]
    · exact ⟨f a₀, hf a₀ (mem_insert_self _ _), ∑ a ∈ F, f a, (ih _).mpr
        ⟨f, fun a ha ↦ hf a (mem_insert_of_mem ha), rfl⟩, (sum_insert ha₀).symm.trans hs⟩

private lemma nat_smul_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}
    (hconv : Convex ℝ P) (hne : P.Nonempty) (n : ℕ) : (n : ℝ) • P = ∑ _k : Fin n, P := by
  induction n with
  | zero => rw [Nat.cast_zero, univ_eq_empty, sum_empty]; ext x; simp only [Set.mem_smul_set,
      zero_smul, Set.mem_zero]; exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦
        let ⟨p, hp⟩ := hne; ⟨p, hp, h.symm⟩⟩
  | succ n ih => rw [Fin.sum_univ_castSucc, ← ih, Nat.cast_succ,
      hconv.add_smul (Nat.cast_nonneg n) zero_le_one, one_smul]

private def augH {ι U : Type*} [Fintype ι] [Fintype U] (J : U → Finset ι) :
    MultiHypergraph ι (Unit ⊕ U) := ⟨univ, univ, fun | Sum.inl () => univ | Sum.inr u => J u,
  fun _ _ ↦ subset_univ _, fun _ h ↦ False.elim (h (mem_univ _))⟩

private lemma mem_dual_aug {ι U : Type*} [Fintype ι] [DecidableEq ι] [Fintype U]
    (J : U → Finset ι) (d : ι → ℕ) : d ∈ (augH J).dual.hypertrees ↔ ∑ i : ι, d i =
      Fintype.card U ∧ ∀ K : Finset ι, ∑ i ∈ K, d i ≤ #(univ.filter fun u : U ↦
      (J u ∩ K).Nonempty) := by
  classical
  rw [mem_hypertrees_iff, (augH J).dual.isHypertree_iff_polymatroid ⟨Sum.inl (), mem_univ _⟩]
  have hun {K : Finset ι} : K.Nonempty → (augH J).dual.edgeUnionCard K =
      1 + #(univ.filter fun u : U ↦ (J u ∩ K).Nonempty) := fun ⟨i₀, hi₀⟩ ↦ by
    rw [edgeUnionCard_eq_card_biUnion, show K.biUnion (augH J).dual.inc = insert (Sum.inl ())
        ((univ.filter fun u : U ↦ (J u ∩ K).Nonempty).map Function.Embedding.inr) from by
      ext e; cases e with
      | inl u => cases u; simpa [dual_inc, mem_incEdges_iff] using ⟨i₀, hi₀, by simp [augH]⟩
      | inr u => simp [dual_inc, mem_incEdges_iff, augH, Finset.Nonempty, and_comm],
      card_insert_of_notMem (by simp), card_map, add_comm]
  rw [show (augH J).dual.edges = univ from rfl, show #(augH J).dual.verts = 1 + Fintype.card U by
    simp [augH, dual_verts]]
  refine ⟨fun ⟨_, hsum, hpoly⟩ ↦ ⟨by omega, fun K ↦ ?_⟩, fun ⟨hsum, hle⟩ ↦
    ⟨fun _ h ↦ False.elim (h (mem_univ _)), by omega, fun K _ hKne ↦ ?_⟩⟩
  · by_cases hKne : K.Nonempty
    · have := hpoly K (subset_univ _) hKne; rw [hun hKne] at this; omega
    · rw [not_nonempty_iff_eq_empty.mp hKne, sum_empty]; exact Nat.zero_le _
  · have := hle K; rw [hun hKne]; omega

private lemma ehrCount_sum_simplex {ι U : Type*} [Fintype ι] [DecidableEq ι] [Fintype U]
    (J : U → Finset ι) :
    ehrCount (∑ u : U, PaperLib.Nestohedron.coordSimplex (J u)) 1 = #(augH J).dual.hypertrees := by
  classical
  have hmem (z : ι → ℤ) : z ∈ latticeSet (∑ u : U, PaperLib.Nestohedron.coordSimplex (J u)) 1 ↔
      (∀ i, 0 ≤ z i) ∧ (fun i ↦ (z i).toNat) ∈ (augH J).dual.hypertrees := by
    rw [mem_latticeSet, Nat.cast_one, one_smul, mem_finset_sum_set, mem_dual_aug]
    refine ⟨fun ⟨x, hx, hxsum⟩ ↦ ?_, fun ⟨hz0, hsum, hle⟩ ↦ ?_⟩
    · have hx' (u) := PaperLib.Nestohedron.mem_coordSimplex_iff.mp (hx u (mem_univ u))
      have hzeq (i) : (z i : ℝ) = ∑ u : U, x u i := by
        simpa [Finset.sum_apply] using (congrFun hxsum i).symm
      have hz0 (i) : 0 ≤ z i := by
        exact_mod_cast (hzeq i ▸ sum_nonneg fun u _ ↦ (hx' u).1 i : (0 : ℝ) ≤ z i)
      have hcd (i) : ((z i).toNat : ℝ) = ∑ u : U, x u i := by
        rw [← hzeq i]; exact_mod_cast Int.toNat_of_nonneg (hz0 i)
      have htot (u) : ∑ i : ι, x u i = 1 :=
        (sum_subset (subset_univ (J u)) fun i _ hi ↦ (hx' u).2.1 i hi).symm.trans (hx' u).2.2
      refine ⟨hz0, by exact_mod_cast (show (∑ i : ι, ((z i).toNat : ℝ)) = Fintype.card U by
          simp_rw [hcd]; rw [sum_comm, sum_congr rfl fun u _ ↦ htot u]; simp), fun K ↦ ?_⟩
      let UK := univ.filter fun u : U ↦ (J u ∩ K).Nonempty
      exact_mod_cast (show (∑ i ∈ K, ((z i).toNat : ℝ)) ≤ #UK by
        simp_rw [hcd]; rw [sum_comm, ← sum_subset (subset_univ UK) fun u _ hu ↦ sum_eq_zero
          fun i hiK ↦ (hx' u).2.1 i fun hiJ ↦ hu (mem_filter.mpr ⟨mem_univ _, i,
            mem_inter.mpr ⟨hiJ, hiK⟩⟩)]
        exact (sum_le_sum fun u _ ↦ (htot u) ▸ sum_le_sum_of_subset_of_nonneg (subset_univ K)
          fun i _ _ ↦ (hx' u).1 i).trans_eq (by simp))
    · let d (i : ι) : ℕ := (z i).toNat
      let T (u : U) : Finset (Σ i : ι, Fin (d i)) := (J u).sigma fun _ ↦ univ
      have hhall (W : Finset U) : #W ≤ #(W.biUnion T) := by
        have hbi : #(W.biUnion T) = ∑ i ∈ W.biUnion J, d i := by
          rw [show W.biUnion T = (W.biUnion J).sigma fun _ ↦ univ by
            ext s; simp [T, mem_biUnion], card_sigma]; simp
        have h1 : ∑ i ∈ (W.biUnion J)ᶜ, d i ≤ #Wᶜ := (hle (W.biUnion J)ᶜ).trans (card_le_card
          fun u hu ↦ mem_compl.mpr fun huW ↦ by
            rcases (mem_filter.mp hu).2 with ⟨i, hiJK⟩
            exact (mem_compl.mp (mem_inter.mp hiJK).2)
              (mem_biUnion.mpr ⟨u, huW, (mem_inter.mp hiJK).1⟩))
        have := card_compl W; have := (sum_add_sum_compl (W.biUnion J) d).trans hsum
        have := card_le_univ W; rw [hbi]; omega
      obtain ⟨φ, hφ_inj, hφ_mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hhall
      let eqv := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hφ_inj, by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hsum.symm⟩)
      refine ⟨fun u ↦ Pi.single (φ u).1 (1 : ℝ),
        fun u _ ↦ PaperLib.Nestohedron.pi_single_mem_coordSimplex (mem_sigma.mp (hφ_mem u)).1, ?_⟩
      ext i; rw [Finset.sum_apply, show (fun u : U ↦ (Pi.single (φ u).1 (1 : ℝ) : ι → ℝ) i) =
          fun u ↦ (Pi.single (eqv u).1 (1 : ℝ) : ι → ℝ) i from rfl]
      rw [Fintype.sum_equiv eqv _ (fun s : Σ j : ι, Fin (d j) ↦
        (Pi.single s.1 (1 : ℝ) : ι → ℝ) i) fun _ ↦ rfl, Fintype.sum_sigma]
      simp only [Pi.single_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [sum_eq_single i (fun j _ hij ↦ by simp [Ne.symm hij]) (fun h ↦ False.elim (h
        (mem_univ i))), ite_eq_left rfl, mul_one]; exact_mod_cast Int.toNat_of_nonneg (hz0 i)
  let eqv : latticeSet (∑ u : U, PaperLib.Nestohedron.coordSimplex (J u)) 1 ≃
      (augH J).dual.hypertrees :=
    ⟨fun z ↦ ⟨fun i ↦ (z.1 i).toNat, ((hmem z.1).mp z.2).2⟩,
     fun d ↦ ⟨fun i ↦ (d.1 i : ℤ), (hmem _).mpr ⟨fun _ ↦ Nat.cast_nonneg _, by simp⟩⟩,
     fun z ↦ Subtype.ext (funext fun i ↦ Int.toNat_of_nonneg (((hmem z.1).mp z.2).1 i)),
     fun d ↦ Subtype.ext (funext fun i ↦ Int.toNat_natCast (d.1 i))⟩
  rw [ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr eqv, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- **Postnikov's lattice-point formula for Minkowski sums of coordinate simplices** (trimmed
generalized permutahedron form). -/
theorem ehrCount_minkowskiSumSimplices {ι A : Type*} [Finite ι] [Nonempty ι] [DecidableEq ι]
    {S : Finset A} {I : A → Finset ι} (hI : ∀ a ∈ S, (I a).Nonempty) (y : A → ℕ) :
    ehrCount (minkowskiSumSimplices S I y) 1 = ∑ α ∈ trimmedDraconianFamily S I,
      ∏ a ∈ S, if α a = 0 then 1 else (y a + α a - 1).choose (α a) := by
  classical
  have := Fintype.ofFinite ι; let U := Σ a : S, Fin (y a.1); let H := augH (fun u : U ↦ I u.1.1)
  have hm_eq :
      minkowskiSumSimplices S I y = ∑ u : U, PaperLib.Nestohedron.coordSimplex (I u.1.1) := by
    rw [minkowskiSumSimplices_def, ← sum_coe_sort S, sum_congr rfl fun a _ ↦
      nat_smul_sum (PaperLib.Nestohedron.convex_coordSimplex _)
        (PaperLib.Nestohedron.coordSimplex_nonempty (hI a.1 a.2))
        (y a.1), ← Fintype.sum_sigma (fun u : U ↦ PaperLib.Nestohedron.coordSimplex (I u.1.1))]
  rw [hm_eq, ehrCount_sum_simplex (fun u : U ↦ I u.1.1), H.card_hypertrees_dual]
  have h1le_ι : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hmem_H (f : Unit ⊕ U → ℕ) : f ∈ H.hypertrees ↔ f (Sum.inl ()) + ∑ u : U, f (Sum.inr u) =
      Fintype.card ι - 1 ∧ ∀ W : Finset U, W.Nonempty → (∑ u ∈ W, f (Sum.inr u)) + 1 ≤
      #(W.biUnion fun u ↦ I u.1.1) := by
    rw [mem_hypertrees_iff, H.isHypertree_iff_polymatroid ⟨Classical.arbitrary ι, mem_univ _⟩]
    have hbi_map (W : Finset U) : (W.map Function.Embedding.inr).biUnion H.inc =
        W.biUnion fun u ↦ I u.1.1 := by ext i; simp [H, augH, mem_biUnion]
    have : ∑ e : Unit ⊕ U, f e = f (Sum.inl ()) + ∑ u : U, f (Sum.inr u) := by
      rw [Fintype.sum_sum_type, Fintype.sum_unique]
    rw [show #H.verts = Fintype.card ι by simp [H, augH], show H.edges = univ from rfl]
    refine ⟨fun ⟨_, hsum, hpoly⟩ ↦ ⟨by change ∑ e : Unit ⊕ U, f e + 1 = _ at hsum; omega,
        fun W ⟨u, hu⟩ ↦ ?_⟩,
      fun ⟨hsum, hWpoly⟩ ↦ ⟨fun _ h ↦ False.elim (h (mem_univ _)),
        show ∑ e : Unit ⊕ U, f e + 1 = Fintype.card ι by omega, fun F _ hFne ↦ ?_⟩⟩
    · simpa [sum_map, edgeUnionCard_eq_card_biUnion, hbi_map] using
        hpoly (W.map Function.Embedding.inr) (subset_univ _) ⟨Sum.inr u, mem_map.mpr ⟨u, hu, rfl⟩⟩
    · by_cases hinl : Sum.inl () ∈ F
      · rw [edgeUnionCard_eq_card_biUnion, show F.biUnion H.inc = univ from eq_univ_iff_forall.mpr
          fun i ↦ mem_biUnion.mpr ⟨Sum.inl (), hinl, mem_univ i⟩, card_univ]
        have := sum_le_univ_sum_of_nonneg (s := F) (f := f) fun _ ↦ Nat.zero_le _; omega
      · let W : Finset U := univ.filter fun u ↦ Sum.inr u ∈ F
        have hF_eq : F = W.map Function.Embedding.inr := by
          ext e; cases e <;> [cases ‹Unit›; skip] <;> simp [hinl, W]
        rcases hFne with ⟨e, he⟩; rw [hF_eq] at he ⊢; rcases mem_map.mp he with ⟨u, hu, _⟩
        rw [sum_map, edgeUnionCard_eq_card_biUnion, hbi_map]; exact hWpoly W ⟨u, hu⟩
  let agg (f : Unit ⊕ U → ℕ) (a : A) : ℕ :=
    if ha : a ∈ S then ∑ k : Fin (y a), f (Sum.inr ⟨⟨a, ha⟩, k⟩) else 0
  have hsum_agg (f : Unit ⊕ U → ℕ) {E : Finset A} (hES : E ⊆ S) :
      ∑ a ∈ E, agg f a = ∑ u ∈ univ.filter (fun u : U ↦ u.1.1 ∈ E), f (Sum.inr u) := by
    rw [sum_filter, Fintype.sum_sigma (fun u : U ↦ if u.1.1 ∈ E then f (Sum.inr u) else 0),
      sum_congr rfl fun a _ ↦ (by by_cases ha : a.1 ∈ E <;> simp [ha, agg, a.2] :
        (∑ k : Fin (y a.1), if a.1 ∈ E then f (Sum.inr ⟨a, k⟩) else 0) = if a.1 ∈ E then
          agg f a.1 else 0), sum_coe_sort S (fun a ↦ if a ∈ E then agg f a else 0),
      sum_ite_mem, inter_eq_right.mpr hES]
  have hagg_mem {f} (hf : f ∈ H.hypertrees) : agg f ∈ trimmedDraconianFamily S I := by
    rcases (hmem_H f).mp hf with ⟨_, hWpoly⟩; rw [mem_trimmedDraconianFamily_iff]
    refine ⟨fun a ha ↦ by simp [agg, ha], fun E hES ⟨a₀, ha₀⟩ ↦ ?_⟩; rw [hsum_agg f hES]
    by_cases hWE : (univ.filter fun u : U ↦ u.1.1 ∈ E).Nonempty
    · exact (hWpoly _ hWE).trans (card_le_card fun i hi ↦ by
        rcases mem_biUnion.mp hi with ⟨u, hu, hiI⟩
        exact mem_biUnion.mpr ⟨u.1.1, (mem_filter.mp hu).2, hiI⟩)
    · rw [not_nonempty_iff_eq_empty.mp hWE, sum_empty, zero_add]
      rcases hI a₀ (hES ha₀) with ⟨i₀, hi₀⟩
      exact card_pos.mpr ⟨i₀, mem_biUnion.mpr ⟨a₀, ha₀, hi₀⟩⟩
  rw [card_eq_sum_card_fiberwise fun f hf ↦ mem_coe.mpr (hagg_mem hf)]
  refine sum_congr rfl fun α hα ↦ ?_
  rcases mem_trimmedDraconianFamily_iff.mp hα with ⟨hα_out, hα_poly⟩
  have hα_tot : ∑ a ∈ S, α a ≤ Fintype.card ι - 1 := by
    by_cases hSne : S.Nonempty
    · have := (hα_poly S Subset.rfl hSne).trans (card_le_univ (S.biUnion I)); omega
    · rw [not_nonempty_iff_eq_empty.mp hSne, sum_empty]; exact Nat.zero_le _
  have hfib : #(H.hypertrees.filter fun f ↦ agg f = α) =
      #(Fintype.piFinset fun a : S ↦ piAntidiag (univ : Finset (Fin (y a.1))) (α a.1)) := by
    refine card_bij (fun f _ a k ↦ f (Sum.inr ⟨a, k⟩))
      (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ h ↦ ?_) (fun g hg ↦ ?_)
    · rcases mem_filter.mp hf with ⟨_, rfl⟩
      rw [Fintype.mem_piFinset]; intro a; simp [mem_piAntidiag, agg, a.2]
    · have := ((hmem_H f₁).mp (mem_filter.mp hf₁).1).1
      have := ((hmem_H f₂).mp (mem_filter.mp hf₂).1).1
      have hinr (u : U) : f₁ (Sum.inr u) = f₂ (Sum.inr u) := congrFun (congrFun h u.1) u.2
      ext e; cases e with | inr u => exact hinr u | inl u =>
        cases u; have := sum_congr rfl fun u (_ : u ∈ univ) ↦ hinr u
        change f₁ (Sum.inl ()) = f₂ (Sum.inl ()); omega
    · let f : Unit ⊕ U → ℕ := fun
        | Sum.inl () => Fintype.card ι - 1 - ∑ a ∈ S, α a | Sum.inr ⟨a, k⟩ => g a k
      have hg_s (a : S) : ∑ k : Fin (y a.1), g a k = α a.1 :=
        (mem_piAntidiag.mp (Fintype.mem_piFinset.mp hg a)).1
      have hagg_f : agg f = α := by ext a; by_cases ha : a ∈ S <;>
        [simpa [agg, ha, f] using hg_s ⟨a, ha⟩; simp [agg, ha, hα_out a ha]]
      refine ⟨f, mem_filter.mpr ⟨(hmem_H f).mpr ⟨?_, fun W hW ↦ ?_⟩, hagg_f⟩, rfl⟩
      · have := (hsum_agg f Subset.rfl).symm
        rw [show (univ.filter fun u : U ↦ u.1.1 ∈ S) = univ by ext u; simp, hagg_f] at this
        dsimp only [f]; rw [this]; omega
      · let EW := W.image fun u : U ↦ u.1.1
        have hEW : EW ⊆ S := fun a ha ↦ by rcases mem_image.mp ha with ⟨u, _, rfl⟩; exact u.1.2
        have hle_sum : ∑ u ∈ W, f (Sum.inr u) ≤ ∑ a ∈ EW, α a := by
          rw [← hagg_f, hsum_agg f hEW]; exact sum_le_sum_of_subset_of_nonneg (fun u hu ↦
            mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ hu⟩) fun _ _ _ ↦ Nat.zero_le _
        rw [show W.biUnion (fun u ↦ I u.1.1) = EW.biUnion I by ext i; simp [EW, mem_biUnion]]
        exact (Nat.add_le_add_right hle_sum 1).trans (hα_poly EW hEW (hW.image _))
  rw [hfib, Fintype.card_piFinset, ← prod_coe_sort S]; refine prod_congr rfl fun a _ ↦ ?_
  rw [show #(piAntidiag (univ : Finset (Fin (y a.1))) (α a.1)) = #((univ : Finset
      (Fin (y a.1))).finsuppAntidiag (α a.1)) by rw [finsuppAntidiag, card_map, card_attach],
    card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin]
  split_ifs with hm <;> simp [hm]

/-- **Postnikov's rooted Minkowski-sum lattice-point formula.** -/
theorem ehrCount_minkowskiSumSimplices_of_mem_root {ι A : Type*} [Finite ι] [DecidableEq ι]
    {S : Finset A} {I : A → Finset ι} {i₀ : ι} (hroot : ∀ a ∈ S, i₀ ∈ I a) (y : A → ℕ) :
    ehrCount (minkowskiSumSimplices S I y) 1 = ∑ α ∈ draconianFamily S fun a ↦ (I a).erase i₀,
      ∏ a ∈ S, if α a = 0 then 1 else (y a + α a - 1).choose (α a) := by
  have : Nonempty ι := ⟨i₀⟩
  rw [ehrCount_minkowskiSumSimplices (fun a ha ↦ ⟨i₀, hroot a ha⟩) y,
    trimmedDraconianFamily_eq_draconianFamily_erase hroot]

/-- Unrooted 2D hexagon witness:
$\Delta_{\{1,2\}} + \Delta_{\{0,2\}} + \Delta_{\{0,1\}} \subseteq \mathbb{R}^3$ has `7` lattice
points. -/
theorem ehrCount_hexagonMinkowskiSum :
    ehrCount (minkowskiSumSimplices (univ : Finset (Fin 3))
      (fun a : Fin 3 ↦ (univ : Finset (Fin 3)).erase a) (fun _ ↦ 1)) 1 = 7 := by
  let J (a : Fin 3) := (univ : Finset (Fin 3)).erase a
  have hc : ∀ b, #(J b) = 2 := by decide
  have hu : #(univ.biUnion J) = 3 := by decide
  rw [ehrCount_minkowskiSumSimplices fun a _ ↦ ⟨a + 1, mem_erase.mpr
    ⟨by revert a; decide, mem_univ _⟩⟩, show trimmedDraconianFamily univ J =
      (Fintype.piFinset fun _ : Fin 3 ↦ range 2).filter fun α ↦ α 0 + α 1 + α 2 ≤ 2 by
    ext α; rw [mem_trimmedDraconianFamily_iff]
    refine ⟨fun ⟨_, h⟩ ↦ mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a ↦ mem_range.mpr ?_, ?_⟩,
      fun h ↦ ⟨by simp, by revert α h; decide⟩⟩
    · have h1 := h {a} (subset_univ _) (singleton_nonempty a)
      rw [sum_singleton, singleton_biUnion, hc a] at h1; omega
    · have h3 := h univ Subset.rfl ⟨0, mem_univ _⟩; rw [Fin.sum_univ_three, hu] at h3; omega]
  decide

/-- Rooted 2D Minkowski-sum witness:
$2\Delta_{\{0,1\}} + 3\Delta_{\{0,2\}} \subseteq \mathbb{R}^3$ has `12` lattice points. -/
theorem ehrCount_rootedRectMinkowskiSum :
    ehrCount (minkowskiSumSimplices (univ : Finset (Fin 2))
      (fun a : Fin 2 ↦ if a = 0 then ({0, 1} : Finset (Fin 3)) else {0, 2})
      (fun a ↦ if a = 0 then 2 else 3)) 1 = 12 := by
  let J (a : Fin 2) : Finset (Fin 3) := if a = 0 then {1} else {2}
  have hc : ∀ b, #(J b) = 1 := by decide
  rw [ehrCount_minkowskiSumSimplices_of_mem_root (i₀ := (0 : Fin 3))
    (fun a _ ↦ by fin_cases a <;> decide), show (fun a : Fin 2 ↦
      (if a = 0 then ({0, 1} : Finset (Fin 3)) else {0, 2}).erase 0) = J by
      ext a x; fin_cases a <;> revert x <;> decide,
    show draconianFamily univ J = Fintype.piFinset fun _ : Fin 2 ↦ range 2 by
      ext α; rw [mem_draconianFamily_iff]
      refine ⟨fun ⟨_, h⟩ ↦ Fintype.mem_piFinset.mpr fun a ↦ mem_range.mpr ?_,
        fun h ↦ ⟨by simp, by revert α h; decide⟩⟩
      have h1 := h {a} (subset_univ _) (singleton_nonempty a)
      rw [sum_singleton, singleton_biUnion, hc a] at h1; omega]
  decide
end LatticePolytope
