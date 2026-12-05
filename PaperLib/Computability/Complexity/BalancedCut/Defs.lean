/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import PaperLib.Computability.Complexity.BoundedWordRAM

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Edge Cuts, Word-RAM Graph Encodings, Base Cases, and Cell-Probe Lower Bounds

This module develops the graph-theoretic and Word-RAM algorithmic foundation for approximate
minimum balanced edge cuts on finite undirected simple graphs, proved under standard Lean axioms:

1. **Balanced edge cuts**: the universe-polymorphic predicate `IsBalancedEdgeCut` and minimum
   balanced edge-cut cardinality `minBalancedEdgeCut` via `SimpleGraph.deleteEdges`, together with
   monotonicity, existence and attainment for `|V| ≠ 1`, zero-cut characterization, isomorphism
   invariance, one-vertex sharpness, and exact values on `⊥`, disjoint cliques `K_k ⊔ K_k`,
   `K_2`, `K_3`, and `K_4`.
2. **Word-RAM graph encodings and cut decoders**: simple edge lists `IsSimpleEdgeList`,
   lexicographic canonical edge lists `canonEdges`, flat Word-RAM list encodings `graphEncode`,
   `Θ(log n)`-bit word bounds `balWordBound K n = 2 ^ (K * Nat.clog 2 n)`, and output edge-cut
   decoders `decodedEdgeCut` with cardinality and soundness bounds.
3. **Constructive base cases and cell-probe lower bound**: exact Word-RAM solvers `emptyGraphProg`
   (for `m = 0`, `0` steps) and `twoVertexGraphProg` (for `n = 2`, at most `5` steps), together
   with an unconditional `Ω(m)` cell-probe lower bound showing that no Word-RAM program can output
   a polylogarithmic-approximate balanced edge cut within `m - 1` steps.

## Main definitions

* `PaperLib.Computability.IsBalancedEdgeCut`: edge subset `E' ⊆ H.edgeSet` whose deletion leaves
  every connected component of size at most `|V| / 2`.
* `PaperLib.Computability.minBalancedEdgeCut`: minimum cardinality of a balanced edge cut of `H`.
* `PaperLib.Computability.disjointCliquesGraph`: disjoint union of two cliques of size `k` on
  `Fin (2 * k)`.
* `PaperLib.Computability.IsSimpleEdgeList`: duplicate-free edge-list representation of a simple
  graph on `Fin n`.
* `PaperLib.Computability.canonEdges`: lexicographically ordered simple edge list of `H`.
* `PaperLib.Computability.graphOutBase`, `PaperLib.Computability.graphEncode`: flat Word-RAM
  simple-graph list encoding and output memory offset `2 + 2 * m`.
* `PaperLib.Computability.balWordBound`: `(K, n)`-word bound `2 ^ (K * Nat.clog 2 n)`.
* `PaperLib.Computability.decodedEdgeCut`: finite edge subset decoded from memory bits at
  `graphOutBase L.length + j`.
* `PaperLib.Computability.emptyGraphProg`, `PaperLib.Computability.twoVertexGraphProg`: exact
  Word-RAM solvers for `m = 0` and `n = 2`.

## Main results

* `PaperLib.Computability.two_mul_ncard_le_iff_le_div_two`,
  `PaperLib.Computability.ncard_le_div_two_iff_real`: natural-number, integer-floor, and real
  balanced-component-size equivalences.
* `PaperLib.Computability.IsBalancedEdgeCut.mono`: monotonicity under edge-set inclusion.
* `PaperLib.Computability.exists_isBalancedEdgeCut_ncard_eq_minBalancedEdgeCut`: attainment of the
  minimum balanced edge-cut cardinality whenever `|V| = 0` or `2 ≤ |V|`.
* `PaperLib.Computability.minBalancedEdgeCut_eq_zero_iff`: `minBalancedEdgeCut H = 0` iff `∅` is a
  balanced edge cut (for `|V| ≠ 1`).
* `PaperLib.Computability.SimpleGraph.Iso.isBalancedEdgeCut_image_iff`,
  `PaperLib.Computability.SimpleGraph.Iso.minBalancedEdgeCut_eq`: isomorphism invariance.
* `PaperLib.Computability.not_isBalancedEdgeCut_of_natCard_eq_one`: one-vertex sharpness.
* `PaperLib.Computability.minBalancedEdgeCut_bot`,
  `PaperLib.Computability.minBalancedEdgeCut_disjointCliquesGraph`,
  `PaperLib.Computability.minBalancedEdgeCut_completeGraph_two`,
  `PaperLib.Computability.minBalancedEdgeCut_completeGraph_three`,
  `PaperLib.Computability.minBalancedEdgeCut_completeGraph_four`: exact small-graph witnesses.
* `PaperLib.Computability.isSimpleEdgeList_canonEdges`,
  `PaperLib.Computability.IsSimpleEdgeList.length_eq`,
  `PaperLib.Computability.real_logb_le_mul_clog`,
  `PaperLib.Computability.mem_graphEncode_lt_balWordBound`,
  `PaperLib.Computability.IsSimpleEdgeList.decodedEdgeCut_subset`: encoding and decoder bounds.
* `PaperLib.Computability.emptyGraphProg_outputsWithin_balancedEdgeCut`,
  `PaperLib.Computability.twoVertexGraphProg_outputsWithin_balancedEdgeCut`: exact base-case
  Word-RAM solvers.
* `PaperLib.Computability.wordRAM_balancedEdgeCut_cellProbe_lower_bound`: unconditional `Ω(m)`
  cell-probe lower bound for approximate balanced edge cut.

## References

* R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics 173, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.
* D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms*, 3rd ed.,
  Addison-Wesley, 1997, ISBN 0-201-89683-4.
* A. C.-C. Yao, "Should tables be sorted?", *J. Assoc. Comput. Mach.* 28(3):615-628, 1981,
  doi:10.1145/322261.322274.
-/

public section

namespace PaperLib.Computability

section BalancedEdgeCut

universe u v

variable {V : Type u}

/-- An edge subset `E' ⊆ H.edgeSet` is a *balanced edge cut* of `H` if every connected component
`C` of `H.deleteEdges E'` has cardinality at most `|V| / 2`, expressed integrally as
`2 * Nat.card C ≤ Nat.card V`. -/
@[expose] def IsBalancedEdgeCut (H : SimpleGraph V) (E' : Set (Sym2 V)) : Prop :=
  E' ⊆ H.edgeSet ∧
    ∀ C : (H.deleteEdges E').ConnectedComponent, 2 * Nat.card C ≤ Nat.card V

/-- Every balanced edge cut of `H` is a subset of `H.edgeSet`. -/
theorem IsBalancedEdgeCut.subset_edgeSet {H : SimpleGraph V} {E' : Set (Sym2 V)}
    (h : IsBalancedEdgeCut H E') : E' ⊆ H.edgeSet :=
  h.left

/-- Every connected component of `H.deleteEdges E'` under a balanced edge cut satisfies
`2 * Nat.card C ≤ Nat.card V`. -/
theorem IsBalancedEdgeCut.two_mul_natCard_le {H : SimpleGraph V} {E' : Set (Sym2 V)}
    (h : IsBalancedEdgeCut H E') (C : (H.deleteEdges E').ConnectedComponent) :
    2 * Nat.card C ≤ Nat.card V :=
  h.right C

/-- The *minimum balanced edge-cut cardinality* of `H`, defined as the natural-number infimum of
cardinalities of balanced edge cuts of `H` (taking the totalized value `0` when none exist, e.g.
for `Nat.card V = 1`). -/
@[expose] noncomputable def minBalancedEdgeCut (H : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ E' : Set (Sym2 V), IsBalancedEdgeCut H E' ∧ E'.ncard = k }

/-- Component-size condition `2 * |C| ≤ |V|` is equivalent to `|C| ≤ |V| / 2`. -/
theorem two_mul_ncard_le_iff_le_div_two (C : Set V) :
    2 * C.ncard ≤ Nat.card V ↔ C.ncard ≤ Nat.card V / 2 := by
  omega

/-- Component-size condition `|C| ≤ |V| / 2` is equivalent to the real inequality
`(|C| : ℝ) ≤ (|V| : ℝ) / 2`. -/
theorem ncard_le_div_two_iff_real (C : Set V) :
    C.ncard ≤ Nat.card V / 2 ↔ (C.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  rw [← two_mul_ncard_le_iff_le_div_two]
  constructor
  · intro h
    have hR : (2 : ℝ) * (C.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    have hR : (2 * C.ncard : ℝ) ≤ (Nat.card V : ℝ) := by linarith
    exact_mod_cast hR

/-- Monotonicity of `IsBalancedEdgeCut` under enlarging the deleted edge subset within `H.edgeSet`.
-/
theorem IsBalancedEdgeCut.mono [Finite V] {H : SimpleGraph V} {E₁ E₂ : Set (Sym2 V)}
    (h₁ : IsBalancedEdgeCut H E₁) (h₁₂ : E₁ ⊆ E₂) (h₂ : E₂ ⊆ H.edgeSet) :
    IsBalancedEdgeCut H E₂ := by
  refine ⟨h₂, fun C₂ ↦ ?_⟩
  induction C₂ using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    have hle : H.deleteEdges E₂ ≤ H.deleteEdges E₁ := SimpleGraph.deleteEdges_anti h₁₂
    have hsub :
        ((H.deleteEdges E₂).connectedComponentMk v).supp ⊆
          ((H.deleteEdges E₁).connectedComponentMk v).supp :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_supp_subset_supp hle _ rfl
    have hcard :
        Nat.card ((H.deleteEdges E₂).connectedComponentMk v) ≤
          Nat.card ((H.deleteEdges E₁).connectedComponentMk v) := by
      rw [← SimpleGraph.ConnectedComponent.ncard_supp,
        ← SimpleGraph.ConnectedComponent.ncard_supp]
      exact Set.ncard_le_ncard hsub
    exact le_trans (Nat.mul_le_mul_left 2 hcard)
      (h₁.two_mul_natCard_le ((H.deleteEdges E₁).connectedComponentMk v))

/-- Finite-set characterization of `IsBalancedEdgeCut`. -/
theorem isBalancedEdgeCut_coe_finset_iff (H : SimpleGraph V) (E' : Finset (Sym2 V)) :
    IsBalancedEdgeCut H (E' : Set (Sym2 V)) ↔
      (E' : Set (Sym2 V)) ⊆ H.edgeSet ∧
        ∀ C : (H.deleteEdges (E' : Set (Sym2 V))).ConnectedComponent,
          2 * Nat.card C ≤ Nat.card V :=
  Iff.rfl

private theorem natCard_bot_connectedComponent (v : V) :
    Nat.card ((⊥ : SimpleGraph V).connectedComponentMk v) = 1 := by
  rw [← SimpleGraph.ConnectedComponent.ncard_supp]
  have hsupp : ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by
    ext w
    simp [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.reachable_bot]
  rw [hsupp, Set.ncard_singleton]

/-- Whenever `|V| = 0` or `2 ≤ |V|`, deleting all edges of `H` gives a balanced edge cut. -/
theorem isBalancedEdgeCut_edgeSet [Finite V] (H : SimpleGraph V)
    (hV : Nat.card V = 0 ∨ 2 ≤ Nat.card V) :
    IsBalancedEdgeCut H H.edgeSet := by
  refine ⟨Set.Subset.rfl, fun C ↦ ?_⟩
  rcases hV with h0 | h2
  · have : IsEmpty V := by
      rcases Nat.card_eq_zero.mp h0 with hE | hInf
      · exact hE
      · exact False.elim (not_finite_iff_infinite.mpr hInf inferInstance)
    exact IsEmpty.elim inferInstance C
  · have hbot : H.deleteEdges H.edgeSet = ⊥ := SimpleGraph.deleteEdges_eq_bot.mpr Set.Subset.rfl
    have hcard : Nat.card C = 1 := by
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h v =>
        rw [hbot]
        exact natCard_bot_connectedComponent v
    omega

/-- Whenever `|V| = 0` or `2 ≤ |V|`, `minBalancedEdgeCut H` is attained by some balanced edge cut
`E* ⊆ H.edgeSet`. -/
theorem exists_isBalancedEdgeCut_ncard_eq_minBalancedEdgeCut [Finite V] (H : SimpleGraph V)
    (hV : Nat.card V = 0 ∨ 2 ≤ Nat.card V) :
    ∃ E' : Set (Sym2 V), IsBalancedEdgeCut H E' ∧ E'.ncard = minBalancedEdgeCut H := by
  let S : Set ℕ := { k : ℕ | ∃ E' : Set (Sym2 V), IsBalancedEdgeCut H E' ∧ E'.ncard = k }
  have hne : S.Nonempty := ⟨H.edgeSet.ncard, H.edgeSet, isBalancedEdgeCut_edgeSet H hV, rfl⟩
  exact Nat.sInf_mem hne

/-- Whenever `|V| = 0` or `2 ≤ |V|`, `minBalancedEdgeCut H ≤ H.edgeSet.ncard`. -/
theorem minBalancedEdgeCut_le_ncard_edgeSet [Finite V] (H : SimpleGraph V)
    (hV : Nat.card V = 0 ∨ 2 ≤ Nat.card V) :
    minBalancedEdgeCut H ≤ H.edgeSet.ncard :=
  Nat.sInf_le ⟨H.edgeSet, isBalancedEdgeCut_edgeSet H hV, rfl⟩

/-- Every balanced edge cut `E'` of `H` gives an upper bound `minBalancedEdgeCut H ≤ E'.ncard`. -/
theorem minBalancedEdgeCut_le_of_isBalancedEdgeCut {H : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : IsBalancedEdgeCut H E') :
    minBalancedEdgeCut H ≤ E'.ncard :=
  Nat.sInf_le ⟨E', hE', rfl⟩

/-- For `|V| ≠ 1`, `minBalancedEdgeCut H = 0` if and only if `∅` is a balanced edge cut of `H`. -/
theorem minBalancedEdgeCut_eq_zero_iff [Finite V] (H : SimpleGraph V) (hV : Nat.card V ≠ 1) :
    minBalancedEdgeCut H = 0 ↔ IsBalancedEdgeCut H ∅ := by
  constructor
  · intro hzero
    have hV' : Nat.card V = 0 ∨ 2 ≤ Nat.card V := by omega
    obtain ⟨E', hE', hcard⟩ := exists_isBalancedEdgeCut_ncard_eq_minBalancedEdgeCut H hV'
    rw [hzero] at hcard
    have hfin : E'.Finite := Set.toFinite E'
    have hEmpty : E' = ∅ := (Set.ncard_eq_zero hfin).mp hcard
    rwa [hEmpty] at hE'
  · intro hEmpty
    have hle := minBalancedEdgeCut_le_of_isBalancedEdgeCut hEmpty
    simpa [Set.ncard_empty] using hle

private theorem sym2_map_mem_image_iff {W : Type v} (f : V → W) (hf : Function.Injective f)
    {E' : Set (Sym2 V)} {u v : V} :
    s(f u, f v) ∈ Sym2.map f '' E' ↔ s(u, v) ∈ E' := by
  constructor
  · rintro ⟨e, he, hfe⟩
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff] at hfe
      rcases hfe with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [← hf hx, ← hf hy]; exact he
      · rw [← hf hx, ← hf hy, Sym2.eq_swap]; exact he
  · intro huv
    exact ⟨s(u, v), huv, rfl⟩

private def isoDeleteEdges {W : Type v} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (φ : H₁ ≃g H₂) (E' : Set (Sym2 V)) :
    H₁.deleteEdges E' ≃g H₂.deleteEdges (Sym2.map φ '' E') where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.deleteEdges_adj, RelIso.coe_fn_toEquiv]
    rw [φ.map_rel_iff]
    constructor <;> rintro ⟨hadj, hnot⟩
    · refine ⟨hadj, fun hmem ↦ hnot ((sym2_map_mem_image_iff φ φ.injective).mpr hmem)⟩
    · refine ⟨hadj, fun hmem ↦ hnot ((sym2_map_mem_image_iff φ φ.injective).mp hmem)⟩

/-- Isomorphism invariance of `IsBalancedEdgeCut`. -/
theorem SimpleGraph.Iso.isBalancedEdgeCut_image_iff {W : Type v}
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (φ : H₁ ≃g H₂) (E' : Set (Sym2 V)) :
    IsBalancedEdgeCut H₁ E' ↔ IsBalancedEdgeCut H₂ (Sym2.map φ '' E') := by
  have hcardVW : Nat.card V = Nat.card W := Nat.card_congr φ.toEquiv
  have hiso := isoDeleteEdges φ E'
  constructor
  · intro h₁
    refine ⟨?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H₁.Adj u v := (H₁.mem_edgeSet).mp (h₁.subset_edgeSet he)
        simpa [Sym2.map_mk, SimpleGraph.mem_edgeSet] using (φ.map_rel_iff).mpr huv
    · intro C₂
      obtain ⟨C₁, rfl⟩ := hiso.connectedComponentEquiv.surjective C₂
      have hcardC : Nat.card C₁ = Nat.card (hiso.connectedComponentEquiv C₁) :=
        Nat.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp hiso C₁)
      rw [← hcardC, ← hcardVW]
      exact h₁.two_mul_natCard_le C₁
  · intro h₂
    refine ⟨?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hmem : s(φ u, φ v) ∈ Sym2.map φ '' E' := ⟨s(u, v), he, rfl⟩
        have hadj : H₂.Adj (φ u) (φ v) := (H₂.mem_edgeSet).mp (h₂.subset_edgeSet hmem)
        exact (H₁.mem_edgeSet).mpr ((φ.map_rel_iff).mp hadj)
    · intro C₁
      have hcardC : Nat.card C₁ = Nat.card (hiso.connectedComponentEquiv C₁) :=
        Nat.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp hiso C₁)
      rw [hcardC, hcardVW]
      exact h₂.two_mul_natCard_le (hiso.connectedComponentEquiv C₁)

/-- Isomorphism invariance of `minBalancedEdgeCut`. -/
theorem SimpleGraph.Iso.minBalancedEdgeCut_eq {W : Type v}
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (φ : H₁ ≃g H₂) :
    minBalancedEdgeCut H₁ = minBalancedEdgeCut H₂ := by
  have hsets :
      { k : ℕ | ∃ E' : Set (Sym2 V), IsBalancedEdgeCut H₁ E' ∧ E'.ncard = k } =
        { k : ℕ | ∃ E'' : Set (Sym2 W), IsBalancedEdgeCut H₂ E'' ∧ E''.ncard = k } := by
    ext k
    constructor
    · rintro ⟨E', hE', rfl⟩
      exact ⟨Sym2.map φ '' E', (SimpleGraph.Iso.isBalancedEdgeCut_image_iff φ E').mp hE',
        Set.ncard_image_of_injective E' (Sym2.map.injective φ.injective)⟩
    · rintro ⟨E'', hE'', rfl⟩
      let E' : Set (Sym2 V) := Sym2.map φ.symm '' E''
      have himg : Sym2.map φ '' E' = E'' := by
        ext e
        simp only [E', Set.mem_image]
        constructor
        · rintro ⟨_, ⟨e'', he'', rfl⟩, rfl⟩
          induction e'' using Sym2.ind with
          | _ x y => simpa only [Sym2.map_mk, RelIso.apply_symm_apply] using he''
        · intro he
          refine ⟨Sym2.map φ.symm e, ⟨e, he, rfl⟩, ?_⟩
          induction e using Sym2.ind with
          | _ x y => simp only [Sym2.map_mk, RelIso.apply_symm_apply]
      have hE' : IsBalancedEdgeCut H₁ E' :=
        (SimpleGraph.Iso.isBalancedEdgeCut_image_iff φ E').mpr (by rwa [himg])
      exact ⟨E', hE', Set.ncard_image_of_injective E'' (Sym2.map.injective φ.symm.injective)⟩
  simp only [minBalancedEdgeCut, hsets]

/-- One-vertex sharpness: when `|V| = 1`, no subset `E' ⊆ P_2(V)` is a balanced edge cut. -/
theorem not_isBalancedEdgeCut_of_natCard_eq_one (hV : Nat.card V = 1)
    (H : SimpleGraph V) (E' : Set (Sym2 V)) :
    ¬ IsBalancedEdgeCut H E' := by
  intro hcut
  obtain ⟨_, ⟨v₀⟩⟩ := Nat.card_eq_one_iff_unique.mp hV
  let C := (H.deleteEdges E').connectedComponentMk v₀
  have hsupp : C.supp = Set.univ := by
    ext w
    rw [Subsingleton.elim w v₀]
    simp [C]
  have hcard : Nat.card C = 1 := by
    rw [← SimpleGraph.ConnectedComponent.ncard_supp, hsupp, Set.ncard_univ, hV]
  have hle := hcut.two_mul_natCard_le C
  omega

/-- On any finite type with `2 ≤ |V|`, the empty set is a balanced edge cut of `⊥`. -/
theorem isBalancedEdgeCut_bot_empty (hV : 2 ≤ Nat.card V) :
    IsBalancedEdgeCut (⊥ : SimpleGraph V) ∅ := by
  refine ⟨Set.empty_subset _, fun C ↦ ?_⟩
  have hcard : Nat.card C = 1 := by
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      rw [SimpleGraph.deleteEdges_empty]
      exact natCard_bot_connectedComponent v
  omega

/-- On any finite type with `2 ≤ |V|`, `minBalancedEdgeCut ⊥ = 0`. -/
theorem minBalancedEdgeCut_bot [Finite V] (hV : 2 ≤ Nat.card V) :
    minBalancedEdgeCut (⊥ : SimpleGraph V) = 0 :=
  (minBalancedEdgeCut_eq_zero_iff (⊥ : SimpleGraph V) (by omega)).mpr
    (isBalancedEdgeCut_bot_empty hV)

/-- Disjoint union of two `k`-cliques on `Fin (2 * k)`: distinct vertices `u ≠ v` are adjacent
iff both satisfy `val < k` or both satisfy `k ≤ val`. -/
@[expose] def disjointCliquesGraph (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := u ≠ v ∧ ((u.val < k ∧ v.val < k) ∨ (k ≤ u.val ∧ k ≤ v.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩)
    (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private theorem disjointCliquesGraph_walk_lt_iff {k : ℕ} {u v : Fin (2 * k)}
    (p : (disjointCliquesGraph k).Walk u v) :
    u.val < k ↔ v.val < k := by
  induction p with
  | nil => exact Iff.rfl
  | @cons a b _ hab _ ih =>
    have hside : a.val < k ↔ b.val < k := by
      rcases hab.right with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨fun _ ↦ hb, fun _ ↦ ha⟩
      · constructor <;> intro h <;> omega
    exact hside.trans ih

/-- For every `k : ℕ`, `∅` is a balanced edge cut of `disjointCliquesGraph k`. -/
theorem isBalancedEdgeCut_disjointCliquesGraph_empty (k : ℕ) :
    IsBalancedEdgeCut (disjointCliquesGraph k) ∅ := by
  refine ⟨Set.empty_subset _, fun C ↦ ?_⟩
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    rw [← SimpleGraph.ConnectedComponent.ncard_supp, Nat.card_fin]
    by_cases hv : v.val < k
    · let S : Set (Fin (2 * k)) := { w | w.val < k }
      have hsub : (((disjointCliquesGraph k).deleteEdges ∅).connectedComponentMk v).supp ⊆ S := by
        intro w hw
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
          SimpleGraph.deleteEdges_empty] at hw
        obtain ⟨p⟩ := hw
        exact (disjointCliquesGraph_walk_lt_iff p).mpr hv
      have himg : S ⊆ (fun i : Fin k ↦ (⟨i.val, by omega⟩ : Fin (2 * k))) '' Set.univ :=
        fun w hw ↦ ⟨⟨w.val, hw⟩, Set.mem_univ _, Fin.ext rfl⟩
      have hS_card : S.ncard ≤ k :=
        le_trans (Set.ncard_le_ncard himg) (le_trans Set.ncard_image_le (by simp))
      have hC_le := (Set.ncard_le_ncard hsub).trans hS_card
      omega
    · let S : Set (Fin (2 * k)) := { w | k ≤ w.val }
      have hsub : (((disjointCliquesGraph k).deleteEdges ∅).connectedComponentMk v).supp ⊆ S := by
        intro w hw
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
          SimpleGraph.deleteEdges_empty] at hw
        obtain ⟨p⟩ := hw
        exact Nat.not_lt.mp fun hwlt ↦ hv ((disjointCliquesGraph_walk_lt_iff p).mp hwlt)
      have himg : S ⊆ (fun i : Fin k ↦ (⟨k + i.val, by omega⟩ : Fin (2 * k))) '' Set.univ := by
        intro w hw
        have hkw : k ≤ w.val := hw
        exact ⟨⟨w.val - k, by omega⟩, Set.mem_univ _, Fin.ext (by dsimp; omega)⟩
      have hS_card : S.ncard ≤ k :=
        le_trans (Set.ncard_le_ncard himg) (le_trans Set.ncard_image_le (by simp))
      have hC_le := (Set.ncard_le_ncard hsub).trans hS_card
      omega

/-- For every `k : ℕ`, `minBalancedEdgeCut (disjointCliquesGraph k) = 0`. -/
theorem minBalancedEdgeCut_disjointCliquesGraph (k : ℕ) :
    minBalancedEdgeCut (disjointCliquesGraph k) = 0 := by
  have hV : Nat.card (Fin (2 * k)) ≠ 1 := by rw [Nat.card_fin]; omega
  exact (minBalancedEdgeCut_eq_zero_iff (disjointCliquesGraph k) hV).mpr
    (isBalancedEdgeCut_disjointCliquesGraph_empty k)

private theorem ncard_edgeSet_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Exact minimum balanced edge-cut cardinality of `K_2`:
`minBalancedEdgeCut (⊤ : SimpleGraph (Fin 2)) = 1`. -/
theorem minBalancedEdgeCut_completeGraph_two :
    minBalancedEdgeCut (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have hle : minBalancedEdgeCut (⊤ : SimpleGraph (Fin 2)) ≤ 1 := by
    have h := minBalancedEdgeCut_le_ncard_edgeSet (⊤ : SimpleGraph (Fin 2)) (by simp)
    rwa [ncard_edgeSet_top_fin] at h
  have hne : minBalancedEdgeCut (⊤ : SimpleGraph (Fin 2)) ≠ 0 := by
    intro hzero
    have hV : Nat.card (Fin 2) ≠ 1 := by simp
    have hEmpty := (minBalancedEdgeCut_eq_zero_iff (⊤ : SimpleGraph (Fin 2)) hV).mp hzero
    let C := ((⊤ : SimpleGraph (Fin 2)).deleteEdges ∅).connectedComponentMk 0
    have hsupp : C.supp = Set.univ := by ext w; simp [C]
    have hcard : Nat.card C = 2 := by
      rw [← SimpleGraph.ConnectedComponent.ncard_supp, hsupp, Set.ncard_univ, Nat.card_fin]
    have hleC := hEmpty.two_mul_natCard_le C; rw [Nat.card_fin] at hleC; omega
  omega

/-- Exact minimum balanced edge-cut cardinality of `K_3`:
`minBalancedEdgeCut (⊤ : SimpleGraph (Fin 3)) = 3`. -/
theorem minBalancedEdgeCut_completeGraph_three :
    minBalancedEdgeCut (⊤ : SimpleGraph (Fin 3)) = 3 := by
  have hle : minBalancedEdgeCut (⊤ : SimpleGraph (Fin 3)) ≤ 3 := by
    have h := minBalancedEdgeCut_le_ncard_edgeSet (⊤ : SimpleGraph (Fin 3)) (by simp)
    rwa [ncard_edgeSet_top_fin] at h
  obtain ⟨E', hE', hcard⟩ :=
    exists_isBalancedEdgeCut_ncard_eq_minBalancedEdgeCut (⊤ : SimpleGraph (Fin 3)) (by simp)
  have hge : 3 ≤ E'.ncard := by
    have hbot : (⊤ : SimpleGraph (Fin 3)).deleteEdges E' = ⊥ := by
      ext u v
      simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, SimpleGraph.bot_adj,
        iff_false, not_and, not_not]
      intro hne; by_contra hnot
      have hadj : ((⊤ : SimpleGraph (Fin 3)).deleteEdges E').Adj u v := by
        simp [SimpleGraph.deleteEdges_adj, hne, hnot]
      let C := ((⊤ : SimpleGraph (Fin 3)).deleteEdges E').connectedComponentMk u
      have hu : u ∈ C.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
      have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp hu hadj
      have hpair : ({u, v} : Set (Fin 3)) ⊆ C.supp := fun x hx ↦ by
        rcases hx with rfl | rfl <;> assumption
      have hcard2 : 2 ≤ Nat.card C := by
        rw [← SimpleGraph.ConnectedComponent.ncard_supp]
        exact (Set.ncard_pair hne).symm.trans_le (Set.ncard_le_ncard hpair)
      have hleC := hE'.two_mul_natCard_le C; rw [Nat.card_fin] at hleC; omega
    have hsub := SimpleGraph.deleteEdges_eq_bot.mp hbot
    exact (ncard_edgeSet_top_fin 3).symm.trans_le (Set.ncard_le_ncard hsub)
  omega

private theorem k4_matching_walk_mem {E₀ : Set (Sym2 (Fin 4))}
    (hE₀ : E₀ = (⊤ : SimpleGraph (Fin 4)).edgeSet \ {s(0, 1), s(2, 3)})
    {u v : Fin 4} (p : ((⊤ : SimpleGraph (Fin 4)).deleteEdges E₀).Walk u v) :
    (u = 0 ∨ u = 1 ↔ v = 0 ∨ v = 1) := by
  induction p with
  | nil => exact Iff.rfl
  | @cons a b _ hab _ ih =>
    have hadj : s(a, b) = s(0, 1) ∨ s(a, b) = s(2, 3) := by
      rw [SimpleGraph.deleteEdges_adj, hE₀] at hab
      by_contra hpair
      exact hab.right ⟨((⊤ : SimpleGraph (Fin 4)).mem_edgeSet).mpr hab.left, hpair⟩
    have hstep : (a = 0 ∨ a = 1) ↔ (b = 0 ∨ b = 1) := by
      rcases hadj with h01 | h23
      · simp only [Sym2.eq, Sym2.rel_iff] at h01
        rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · simp only [Sym2.eq, Sym2.rel_iff] at h23
        rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    exact hstep.trans ih

/-- Exact minimum balanced edge-cut cardinality of `K_4`:
`minBalancedEdgeCut (⊤ : SimpleGraph (Fin 4)) = 4`. -/
theorem minBalancedEdgeCut_completeGraph_four :
    minBalancedEdgeCut (⊤ : SimpleGraph (Fin 4)) = 4 := by
  let E₀ : Set (Sym2 (Fin 4)) := (⊤ : SimpleGraph (Fin 4)).edgeSet \ {s(0, 1), s(2, 3)}
  have hcut₀ : IsBalancedEdgeCut (⊤ : SimpleGraph (Fin 4)) E₀ := by
    refine ⟨Set.sdiff_subset, fun C ↦ ?_⟩
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      rw [← SimpleGraph.ConnectedComponent.ncard_supp, Nat.card_fin]
      by_cases hv : v = 0 ∨ v = 1
      · have hsub : (((⊤ : SimpleGraph (Fin 4)).deleteEdges E₀).connectedComponentMk v).supp ⊆
            ({0, 1} : Set (Fin 4)) := fun w hw ↦ by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hw
          obtain ⟨p⟩ := hw; exact (k4_matching_walk_mem rfl p).mpr hv
        have hle := Set.ncard_le_ncard hsub
        have hpair : ({0, 1} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide); omega
      · have hsub : (((⊤ : SimpleGraph (Fin 4)).deleteEdges E₀).connectedComponentMk v).supp ⊆
            ({2, 3} : Set (Fin 4)) := fun w hw ↦ by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hw
          obtain ⟨p⟩ := hw
          have hnot : ¬ (w = 0 ∨ w = 1) := fun hw01 ↦ hv ((k4_matching_walk_mem rfl p).mp hw01)
          fin_cases w <;> simp_all
        have hle := Set.ncard_le_ncard hsub
        have hpair : ({2, 3} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide); omega
  have hcard₀ : E₀.ncard = 4 := by
    have hsub : ({s(0, 1), s(2, 3)} : Set (Sym2 (Fin 4))) ⊆ (⊤ : SimpleGraph (Fin 4)).edgeSet := by
      intro e he
      rcases he with rfl | rfl <;> simp
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub
    have hpair : ({s(0, 1), s(2, 3)} : Set (Sym2 (Fin 4))).ncard = 2 := Set.ncard_pair (by decide)
    have htop : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
      rw [ncard_edgeSet_top_fin]; decide
    rw [hpair, htop] at hsum
    change E₀.ncard + 2 = 6 at hsum
    omega
  have hle : minBalancedEdgeCut (⊤ : SimpleGraph (Fin 4)) ≤ 4 :=
    (minBalancedEdgeCut_le_of_isBalancedEdgeCut hcut₀).trans_eq hcard₀
  obtain ⟨E', hE', hcard⟩ :=
    exists_isBalancedEdgeCut_ncard_eq_minBalancedEdgeCut (⊤ : SimpleGraph (Fin 4)) (by simp)
  have hge : 4 ≤ E'.ncard := by
    classical
    let G' : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges E'
    have hdeg : ∀ v : Fin 4, G'.degree v ≤ 1 := by
      intro v
      by_contra hgt
      have h2 : 2 ≤ (G'.neighborFinset v).card := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using (by omega : 2 ≤ G'.degree v)
      obtain ⟨u, hu, w, hw, huw⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (G'.neighborFinset v).card)
      have huv : v ≠ u := fun h ↦ G'.notMem_neighborFinset_self v (h ▸ hu)
      have hvw : v ≠ w := fun h ↦ G'.notMem_neighborFinset_self v (h ▸ hw)
      let C := G'.connectedComponentMk v
      have hv_mem : v ∈ C.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
      have hu_mem : u ∈ C.supp :=
        C.mem_supp_of_adj_mem_supp hv_mem ((G'.mem_neighborFinset v u).mp hu)
      have hw_mem : w ∈ C.supp :=
        C.mem_supp_of_adj_mem_supp hv_mem ((G'.mem_neighborFinset v w).mp hw)
      have hsub : ({v, u, w} : Set (Fin 4)) ⊆ C.supp := by
        rintro x (rfl | rfl | rfl) <;> assumption
      have h3 : 3 ≤ ({v, u, w} : Set (Fin 4)).ncard := by
        rw [Set.ncard_insert_of_notMem (by simp [huv, hvw]), Set.ncard_pair huw]
      have hcardC : 3 ≤ Nat.card C := by
        rw [← SimpleGraph.ConnectedComponent.ncard_supp]
        exact h3.trans (Set.ncard_le_ncard hsub)
      have hleC := hE'.two_mul_natCard_le C
      rw [Nat.card_fin] at hleC
      omega
    have hhandshake : 2 * G'.edgeFinset.card = ∑ v : Fin 4, G'.degree v :=
      G'.sum_degrees_eq_twice_card_edges.symm
    have hsum_le : ∑ v : Fin 4, G'.degree v ≤ 4 :=
      (Finset.sum_le_sum fun v _ ↦ hdeg v).trans (by simp)
    have hG'_card : G'.edgeSet.ncard ≤ 2 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hG'_eq : G'.edgeSet = (⊤ : SimpleGraph (Fin 4)).edgeSet \ E' :=
      SimpleGraph.edgeSet_deleteEdges E'
    have hsum_top := Set.ncard_sdiff_add_ncard_of_subset hE'.subset_edgeSet
    have htop : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
      rw [ncard_edgeSet_top_fin]; decide
    rw [← hG'_eq, htop] at hsum_top
    omega
  omega

end BalancedEdgeCut

section WordRAMEncoding

/-- `IsSimpleEdgeList n L H` holds when `L` is a list of ordered pairs `(u, v) : Fin n × Fin n`
with `u ≠ v`, no duplicate unordered pairs `{u, v}`, and matching `H.Adj` on `Fin n`. -/
@[expose] def IsSimpleEdgeList (n : ℕ) (L : List (Fin n × Fin n)) (H : SimpleGraph (Fin n)) :
    Prop :=
  (∀ p ∈ L, p.fst ≠ p.snd) ∧
    (L.map fun p ↦ s(p.fst, p.snd)).Nodup ∧
    ∀ u v : Fin n, H.Adj u v ↔ s(u, v) ∈ L.map fun p ↦ s(p.fst, p.snd)

/-- The canonical lexicographically ordered edge list of `H : SimpleGraph (Fin n)`, consisting of
all pairs `(i, j)` with `i < j` and `H.Adj i j`. -/
@[expose] noncomputable def canonEdges {n : ℕ} (H : SimpleGraph (Fin n)) :
    List (Fin n × Fin n) :=
  let _ := Classical.propDecidable
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter fun j ↦ decide (i < j ∧ H.Adj i j)).map fun j ↦ (i, j)

/-- Output base memory address `2 + 2 * m` for a flat simple-graph encoding with `m` edges. -/
@[expose] def graphOutBase (m : ℕ) : ℕ := 2 + 2 * m

/-- Flat Word-RAM simple-graph encoding `[n, L.length, u₀, v₀, ..., u_{m-1}, v_{m-1}]`. -/
@[expose] def graphEncode (n : ℕ) (L : List (Fin n × Fin n)) : List ℕ :=
  n :: L.length :: L.flatMap fun p ↦ [p.fst.val, p.snd.val]

/-- The `(K, n)`-word bound `W_bal(K, n) = 2 ^ (K * Nat.clog 2 n)`. -/
@[expose] def balWordBound (K n : ℕ) : ℕ := 2 ^ (K * Nat.clog 2 n)

/-- The finite edge subset decoded from memory `μ` relative to `(n, L)`:
`{ s(u_j, v_j) | 0 ≤ j < L.length, μ (graphOutBase L.length + j) = 1 }`. -/
@[expose] def decodedEdgeCut (n : ℕ) (L : List (Fin n × Fin n)) (μ : ℕ → ℕ) :
    Finset (Sym2 (Fin n)) :=
  ((Finset.univ : Finset (Fin L.length)).filter
      fun j ↦ μ (graphOutBase L.length + j.val) = 1).image
    fun j ↦ s((L[j]).fst, (L[j]).snd)

/-- Canonical edge list validity: `IsSimpleEdgeList n (canonEdges H) H`. -/
theorem isSimpleEdgeList_canonEdges (n : ℕ) (H : SimpleGraph (Fin n)) :
    IsSimpleEdgeList n (canonEdges H) H := by
  let _ := Classical.propDecidable
  have hmem : ∀ p : Fin n × Fin n,
      p ∈ canonEdges H ↔ p.fst < p.snd ∧ H.Adj p.fst p.snd := by
    intro ⟨i, j⟩
    simp only [canonEdges, List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_filter,
      decide_eq_true_eq, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i', j', ⟨hord, hadj⟩, rfl, rfl⟩
      exact ⟨hord, hadj⟩
    · intro ⟨hord, hadj⟩
      exact ⟨i, j, ⟨hord, hadj⟩, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact ((hmem p).mp hp).left.ne
  · have hnodup_list : (canonEdges H).Nodup := by
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro i _
        exact ((List.nodup_finRange n).filter _).map fun j₁ j₂ h ↦ (Prod.mk.inj h).right
      · exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp
          fun hne _ ha hb ↦ by
            simp only [List.mem_map, List.mem_filter] at ha hb
            rcases ha with ⟨_, _, rfl⟩
            rcases hb with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj heq).left.symm
    refine hnodup_list.map_on fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    have h₁ := (hmem p₁).mp hp₁
    have h₂ := (hmem p₂).mp hp₂
    simp only [Sym2.eq, Sym2.rel_iff] at heq
    rcases heq with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
    · exact Prod.ext hfst hsnd
    · exact False.elim (lt_asymm (hfst ▸ h₁.left) (hsnd ▸ h₂.left))
  · intro u v
    simp only [List.mem_map]
    constructor
    · intro huv
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact ⟨(u, v), (hmem (u, v)).mpr ⟨hlt, huv⟩, rfl⟩
      · exact False.elim (H.ne_of_adj huv rfl)
      · exact ⟨(v, u), (hmem (v, u)).mpr ⟨hgt, H.adj_symm huv⟩, Sym2.eq_swap⟩
    · rintro ⟨p, hp, hpuv⟩
      have hadj := ((hmem p).mp hp).right
      simp only [Sym2.eq, Sym2.rel_iff] at hpuv
      rcases hpuv with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
      · rw [← hfst, ← hsnd]; exact hadj
      · rw [← hfst, ← hsnd]; exact H.adj_symm hadj

/-- Every simple edge list `L` of `H` has length `L.length = H.edgeSet.ncard`. -/
theorem IsSimpleEdgeList.length_eq {n : ℕ} {L : List (Fin n × Fin n)}
    {H : SimpleGraph (Fin n)} (hL : IsSimpleEdgeList n L H) :
    L.length = H.edgeSet.ncard := by
  let S : Finset (Sym2 (Fin n)) := (L.map fun p ↦ s(p.fst, p.snd)).toFinset
  have hS_set : (S : Set (Sym2 (Fin n))) = H.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [S, Finset.mem_coe, List.mem_toFinset, SimpleGraph.mem_edgeSet]
      exact (hL.right.right u v).symm
  rw [← hS_set, Set.ncard_coe_finset, List.toFinset_card_of_nodup hL.right.left, List.length_map]

/-- Every simple edge list `L` on `Fin n` satisfies `2 * L.length ≤ n * (n - 1)` and
`n * (n - 1) ≤ n ^ 2`. -/
theorem IsSimpleEdgeList.two_mul_length_le {n : ℕ} {L : List (Fin n × Fin n)}
    {H : SimpleGraph (Fin n)} (hL : IsSimpleEdgeList n L H) :
    2 * L.length ≤ n * (n - 1) ∧ n * (n - 1) ≤ n ^ 2 := by
  have hcard : L.length ≤ n.choose 2 := by
    rw [hL.length_eq]
    calc
      H.edgeSet.ncard ≤ (⊤ : SimpleGraph (Fin n)).edgeSet.ncard :=
        Set.ncard_le_ncard (SimpleGraph.edgeSet_mono le_top)
      _ = n.choose 2 := ncard_edgeSet_top_fin n
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hsq : n * (n - 1) ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
  exact ⟨by omega, hsq⟩

/-- Monotonicity of `balWordBound` in both `K` and `n`. -/
theorem balWordBound_mono {K₁ K₂ n₁ n₂ : ℕ} (hK : K₁ ≤ K₂) (hn : n₁ ≤ n₂) :
    balWordBound K₁ n₁ ≤ balWordBound K₂ n₂ := by
  unfold balWordBound
  have hclog : Nat.clog 2 n₁ ≤ Nat.clog 2 n₂ := Nat.clog_mono_right 2 hn
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hK hclog)

/-- Exact base-2 ceiling logarithm of `balWordBound K n`. -/
theorem clog_balWordBound (K n : ℕ) :
    Nat.clog 2 (balWordBound K n) = K * Nat.clog 2 n :=
  Nat.clog_pow 2 (K * Nat.clog 2 n) Nat.one_lt_two

/-- The bit-width `K * Nat.clog 2 n` is `Θ(log₂ n)` for all `2 ≤ n` and `1 ≤ K`. -/
theorem real_logb_le_mul_clog {K n : ℕ} (hK : 1 ≤ K) (hn : 2 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (K * Nat.clog 2 n : ℝ) ∧
      (K * Nat.clog 2 n : ℝ) ≤ 2 * (K : ℝ) * Real.logb 2 (n : ℝ) := by
  let q := Nat.clog 2 n
  have hq_pos : 1 ≤ q := Nat.clog_pos Nat.one_lt_two hn
  have h1lt : 1 < n := by omega
  have hlow_nat : 2 ^ (q - 1) < n := Nat.pow_pred_clog_lt_self 2 h1lt
  have hhigh_nat : n ≤ 2 ^ q := Nat.le_pow_clog Nat.one_lt_two n
  have hlow_real : (2 : ℝ) ^ ((q - 1 : ℕ) : ℝ) < (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hlow_nat
  have hhigh_real : (n : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hhigh_nat
  have hlog_low : ((q - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
    have h := (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2))
      (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlow_real
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hlog_high : Real.logb 2 (n : ℝ) ≤ (q : ℝ) := by
    have h := (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).monotoneOn
      (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hhigh_real
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hlog_ge_one : 1 ≤ Real.logb 2 (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h := (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).monotoneOn
      (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by positivity)) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hq_real_le : (q : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    have hq_eq : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub hq_pos, Nat.cast_one]
    rw [hq_eq] at hlog_low
    linarith
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  constructor
  · have hKq : Real.logb 2 (n : ℝ) ≤ (K : ℝ) * (q : ℝ) := by nlinarith
    simpa [q] using hKq
  · have hKq : (K : ℝ) * (q : ℝ) ≤ 2 * (K : ℝ) * Real.logb 2 (n : ℝ) := by nlinarith
    simpa [q] using hKq

/-- Length of the flat graph encoding `graphEncode n L`. -/
@[simp] theorem length_graphEncode (n : ℕ) (L : List (Fin n × Fin n)) :
    (graphEncode n L).length = graphOutBase L.length := by
  have hflat : (L.flatMap fun p ↦ [p.fst.val, p.snd.val]).length = 2 * L.length := by
    induction L with
    | nil => rfl
    | cons _ _ ih => simp [ih]; omega
  simp only [graphEncode, graphOutBase, List.length_cons, hflat]
  omega

/-- Strict containment `graphOutBase L.length + L.length < n ^ 4 ≤ balWordBound K n` for
`2 ≤ n` and `4 ≤ K`. -/
theorem graphOutBase_add_length_lt_balWordBound {n K : ℕ} {L : List (Fin n × Fin n)}
    {H : SimpleGraph (Fin n)} (hL : IsSimpleEdgeList n L H) (hn : 2 ≤ n) (hK : 4 ≤ K) :
    graphOutBase L.length + L.length < n ^ 4 ∧ n ^ 4 ≤ balWordBound K n := by
  obtain ⟨hm2, hnsq⟩ := hL.two_mul_length_le
  have hlt4 : graphOutBase L.length + L.length < n ^ 4 := by
    unfold graphOutBase
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
    · omega
    · omega
    · have hm_le : 2 * L.length ≤ n ^ 2 := le_trans hm2 hnsq
      have hn2 : 16 ≤ n ^ 2 := by nlinarith
      have hcube_le : 4 * n ^ 2 ≤ n ^ 4 := by nlinarith
      omega
  have hpow4 : n ^ 4 ≤ balWordBound K n := by
    unfold balWordBound
    have hn_le : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog Nat.one_lt_two n
    calc
      n ^ 4 ≤ (2 ^ Nat.clog 2 n) ^ 4 := Nat.pow_le_pow_left hn_le 4
      _ = 2 ^ (4 * Nat.clog 2 n) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (K * Nat.clog 2 n) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hK)
  exact ⟨hlt4, hpow4⟩

/-- Every word in `graphEncode n L` is strictly less than `balWordBound K n` for `2 ≤ n` and
`4 ≤ K`. -/
theorem mem_graphEncode_lt_balWordBound {n K : ℕ} {L : List (Fin n × Fin n)}
    {H : SimpleGraph (Fin n)} (hL : IsSimpleEdgeList n L H) (hn : 2 ≤ n) (hK : 4 ≤ K)
    {x : ℕ} (hx : x ∈ graphEncode n L) :
    x < balWordBound K n := by
  obtain ⟨hlt4, hpow4⟩ := graphOutBase_add_length_lt_balWordBound hL hn hK
  have h1n : n < balWordBound K n := by
    have hn_sq : n < n ^ 2 := by nlinarith
    have hsq_4 : n ^ 2 < n ^ 4 := by nlinarith
    exact lt_of_lt_of_le (lt_trans hn_sq hsq_4) hpow4
  have hm_lt : L.length < balWordBound K n := by
    unfold graphOutBase at hlt4
    omega
  simp only [graphEncode, List.mem_cons, List.mem_flatMap] at hx
  rcases hx with rfl | rfl | ⟨p, _, hp⟩
  · exact h1n
  · exact hm_lt
  · rcases (by simpa only [List.mem_cons] using hp :
        x = p.fst.val ∨ x = p.snd.val ∨ x ∈ []) with rfl | rfl | hnil
    · exact lt_trans p.fst.isLt h1n
    · exact lt_trans p.snd.isLt h1n
    · simp at hnil

/-- The encoding length `(graphEncode n L).length` is strictly less than `balWordBound K n`
for `2 ≤ n` and `4 ≤ K`. -/
theorem length_graphEncode_lt_balWordBound {n K : ℕ} {L : List (Fin n × Fin n)}
    {H : SimpleGraph (Fin n)} (hL : IsSimpleEdgeList n L H) (hn : 2 ≤ n) (hK : 4 ≤ K) :
    (graphEncode n L).length < balWordBound K n := by
  obtain ⟨hlt4, hpow4⟩ := graphOutBase_add_length_lt_balWordBound hL hn hK
  rw [length_graphEncode]
  omega

/-- Soundness of `decodedEdgeCut`: the decoded edge subset lies inside `H.edgeSet`. -/
theorem IsSimpleEdgeList.decodedEdgeCut_subset {n : ℕ} {L : List (Fin n × Fin n)}
    {H : SimpleGraph (Fin n)} (hL : IsSimpleEdgeList n L H) (μ : ℕ → ℕ) :
    (decodedEdgeCut n L μ : Set (Sym2 (Fin n))) ⊆ H.edgeSet := by
  intro e he
  simp only [Finset.mem_coe, decodedEdgeCut, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at he
  obtain ⟨j, _, rfl⟩ := he
  have hmem : L[j] ∈ L := List.getElem_mem j.isLt
  have hadj : H.Adj L[j].fst L[j].snd :=
    (hL.right.right L[j].fst L[j].snd).mpr (List.mem_map.mpr ⟨L[j], hmem, rfl⟩)
  exact (H.mem_edgeSet).mpr hadj

/-- Exact cardinality of `decodedEdgeCut`: it equals the number of indices `j < L.length` with
`μ (graphOutBase L.length + j) = 1`, and in particular is at most `L.length`. -/
theorem IsSimpleEdgeList.card_decodedEdgeCut {n : ℕ} {L : List (Fin n × Fin n)}
    {H : SimpleGraph (Fin n)} (hL : IsSimpleEdgeList n L H) (μ : ℕ → ℕ) :
    (decodedEdgeCut n L μ).card =
        ((Finset.range L.length).filter fun j ↦ μ (graphOutBase L.length + j) = 1).card ∧
      (decodedEdgeCut n L μ).card ≤ L.length := by
  have hinj :
      ∀ a ∈ (Finset.univ : Finset (Fin L.length)).filter
          (fun j ↦ μ (graphOutBase L.length + j.val) = 1),
        ∀ b ∈ (Finset.univ : Finset (Fin L.length)).filter
          (fun j ↦ μ (graphOutBase L.length + j.val) = 1),
        s(L[a].fst, L[a].snd) = s(L[b].fst, L[b].snd) → a = b := by
    intro a _ b _ heq
    have hget : (L.map fun p ↦ s(p.fst, p.snd))[a.val]'(by simp) =
        (L.map fun p ↦ s(p.fst, p.snd))[b.val]'(by simp) := by
      simp only [List.getElem_map]
      exact heq
    have hfin : (⟨a.val, by simp⟩ : Fin (L.map fun p ↦ s(p.fst, p.snd)).length) =
        ⟨b.val, by simp⟩ :=
      (List.nodup_iff_injective_getElem.mp hL.right.left) hget
    exact Fin.ext (Fin.mk.inj hfin)
  have hcard1 :
      (decodedEdgeCut n L μ).card =
        ((Finset.univ : Finset (Fin L.length)).filter
          fun j ↦ μ (graphOutBase L.length + j.val) = 1).card :=
    Finset.card_image_of_injOn hinj
  have hcard2 :
      ((Finset.univ : Finset (Fin L.length)).filter
          fun j ↦ μ (graphOutBase L.length + j.val) = 1).card =
        ((Finset.range L.length).filter fun j ↦ μ (graphOutBase L.length + j) = 1).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [hj, j.isLt]
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨⟨j, hj.left⟩, by simp [hj.right], rfl⟩
  have hle :
      ((Finset.range L.length).filter fun j ↦ μ (graphOutBase L.length + j) = 1).card ≤
        L.length :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  exact ⟨hcard1.trans hcard2, (hcard1.trans hcard2) ▸ hle⟩

end WordRAMEncoding

section BaseCasesAndLowerBound

/-- Constructive `0`-register, `1`-instruction Word-RAM program solving empty graphs (`m = 0`). -/
@[expose] def emptyGraphProg : WordRAM.Program :=
  ⟨0, [.halt]⟩

/-- Constructive `2`-register, `6`-instruction Word-RAM program solving all `2`-vertex graphs. -/
@[expose] def twoVertexGraphProg : WordRAM.Program :=
  ⟨2, [.loadConst 0 1, .loadInd 1 0, .jumpIfZero 1 5, .loadConst 0 4, .storeInd 0 1, .halt]⟩

/-- Constructive exact Word-RAM solver for empty graphs (`m = 0`) on `Fin n` (`2 ≤ n`),
halting in `0` steps under any word bound `W ≥ balWordBound 4 n`. -/
theorem emptyGraphProg_outputsWithin_balancedEdgeCut {n W : ℕ} (hn : 2 ≤ n)
    (hW : balWordBound 4 n ≤ W) :
    ∃ μ : ℕ → ℕ,
      emptyGraphProg.OutputsWithin W (graphEncode n ([] : List (Fin n × Fin n))) 0 μ ∧
        IsBalancedEdgeCut (⊥ : SimpleGraph (Fin n))
          (decodedEdgeCut n ([] : List (Fin n × Fin n)) μ) ∧
        (decodedEdgeCut n ([] : List (Fin n × Fin n)) μ).card = 0 ∧
        minBalancedEdgeCut (⊥ : SimpleGraph (Fin n)) = 0 := by
  have hbot : IsSimpleEdgeList n ([] : List (Fin n × Fin n)) (⊥ : SimpleGraph (Fin n)) := by
    refine ⟨by simp, by simp, fun u v ↦ by simp⟩
  let st := WordRAM.initState (graphEncode n ([] : List (Fin n × Fin n)))
  refine ⟨st.mem, ⟨?_, ?_, st, rfl, ?_, rfl⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact lt_of_lt_of_le (mem_graphEncode_lt_balWordBound hbot hn le_rfl hx) hW
  · exact le_of_lt (lt_of_lt_of_le (length_graphEncode_lt_balWordBound hbot hn le_rfl) hW)
  · rw [WordRAM.Program.isHalted_iff]; simp [emptyGraphProg, st]
  · have hdec : decodedEdgeCut n ([] : List (Fin n × Fin n)) st.mem = ∅ := by
      ext e
      simp [decodedEdgeCut]
    rw [hdec]
    simpa using isBalancedEdgeCut_bot_empty (V := Fin n) (by simpa)
  · simp [decodedEdgeCut]
  · exact minBalancedEdgeCut_bot (V := Fin n) (by simpa)

private theorem isSimpleEdgeList_fin2_nil_of_length_zero {L : List (Fin 2 × Fin 2)}
    {H : SimpleGraph (Fin 2)} (hL : IsSimpleEdgeList 2 L H) (hlen : L.length = 0) :
    L = [] ∧ H = ⊥ := by
  have hnil : L = [] := List.length_eq_zero_iff.mp hlen
  subst hnil
  refine ⟨rfl, ?_⟩
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro huv
  have h := (hL.right.right u v).mp huv
  simp at h

private theorem isSimpleEdgeList_fin2_top_of_length_one {L : List (Fin 2 × Fin 2)}
    {H : SimpleGraph (Fin 2)} (hL : IsSimpleEdgeList 2 L H) (hlen : L.length = 1) :
    H = ⊤ ∧
      decodedEdgeCut 2 L (Function.update (WordRAM.initState (graphEncode 2 L)).mem 4 1) =
        {s((0 : Fin 2), (1 : Fin 2))} := by
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hp_ne : p.fst ≠ p.snd := hL.left p (by simp)
  have hpair : s(p.fst, p.snd) = s((0 : Fin 2), (1 : Fin 2)) := by
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
  have hH : H = ⊤ := by
    ext u v
    rw [hL.right.right u v]
    simp only [List.map_cons, List.map_nil, List.mem_singleton, SimpleGraph.top_adj]
    rw [hpair]
    fin_cases u <;> fin_cases v <;> decide
  have hdec :
      decodedEdgeCut 2 [p] (Function.update (WordRAM.initState (graphEncode 2 [p])).mem 4 1) =
        {s((0 : Fin 2), (1 : Fin 2))} := by
    ext e
    simp only [decodedEdgeCut, List.length_singleton, graphOutBase, Finset.mem_image,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, _, rfl⟩
      fin_cases j
      exact hpair
    · rintro rfl
      refine ⟨0, ?_, hpair⟩
      simp
  exact ⟨hH, hdec⟩

/-- Constructive exact Word-RAM solver for all `2`-vertex simple graphs `H`, halting within
`5` steps under any word bound `W ≥ balWordBound 4 2`. -/
theorem twoVertexGraphProg_outputsWithin_balancedEdgeCut {W : ℕ} {H : SimpleGraph (Fin 2)}
    {L : List (Fin 2 × Fin 2)} (hL : IsSimpleEdgeList 2 L H) (hW : balWordBound 4 2 ≤ W) :
    ∃ μ : ℕ → ℕ,
      twoVertexGraphProg.OutputsWithin W (graphEncode 2 L) 5 μ ∧
        IsBalancedEdgeCut H (decodedEdgeCut 2 L μ) ∧
        (decodedEdgeCut 2 L μ).card = minBalancedEdgeCut H := by
  have hW16 : 16 ≤ W := by
    have hb : balWordBound 4 2 = 16 := by decide
    omega
  have hm_le : L.length ≤ 1 := by
    have h2m := hL.two_mul_length_le.left
    omega
  let st₀ := WordRAM.initState (graphEncode 2 L)
  let st₁ : WordRAM.State := ⟨1, Function.update st₀.regs 0 1, st₀.mem⟩
  have hstep1 : WordRAM.step? W twoVertexGraphProg st₀ = some st₁ := by
    change (if 0 < twoVertexGraphProg.numRegs ∧ 1 < W then some st₁ else none) = some st₁
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [twoVertexGraphProg], by omega⟩)
  let st₂ : WordRAM.State := ⟨2, Function.update st₁.regs 1 L.length, st₀.mem⟩
  have hr21 : st₂.regs 1 = L.length := rfl
  have hstep2 : WordRAM.step? W twoVertexGraphProg st₁ = some st₂ := by
    change (if 0 < twoVertexGraphProg.numRegs ∧ 1 < W then
      (if 1 < twoVertexGraphProg.numRegs ∧ L.length < W then some st₂ else none) else none) =
      some st₂
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [twoVertexGraphProg], by omega⟩),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [twoVertexGraphProg], by omega⟩)]
  have hlen_cases : L.length = 0 ∨ L.length = 1 := by omega
  rcases hlen_cases with h0 | h1
  · obtain ⟨rfl, rfl⟩ := isSimpleEdgeList_fin2_nil_of_length_zero hL h0
    let st₃ : WordRAM.State := ⟨5, st₂.regs, st₀.mem⟩
    have hstep3 : WordRAM.step? W twoVertexGraphProg st₂ = some st₃ := by
      change (if 1 < twoVertexGraphProg.numRegs then
        (if st₂.regs 1 = 0 then (if 5 < W then some st₃ else none)
          else some ⟨3, st₂.regs, st₂.mem⟩) else none) = some st₃
      rw [hr21, h0, ite_eq_left_of_eq_true _ _ (eq_true (by simp [twoVertexGraphProg])),
        ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hrun3 : WordRAM.runSteps W twoVertexGraphProg 3 st₀ = some st₃ := by
      rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [twoVertexGraphProg, st₀]), hstep1]
      dsimp [Option.bind]
      rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [twoVertexGraphProg, st₁]), hstep2]
      dsimp [Option.bind]
      rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [twoVertexGraphProg, st₂]), hstep3]; rfl
    have hhalt : twoVertexGraphProg.IsHalted st₃ := by
      rw [WordRAM.Program.isHalted_iff]; simp [twoVertexGraphProg, st₃]
    have hrun5 := WordRAM.runSteps_mono_of_isHalted (by omega : 3 ≤ 5) hrun3 hhalt
    refine ⟨st₀.mem, ⟨?_, ?_, st₃, hrun5, hhalt, rfl⟩, ?_, ?_⟩
    · exact fun x hx ↦ lt_of_lt_of_le (mem_graphEncode_lt_balWordBound hL le_rfl le_rfl hx) hW
    · exact le_of_lt (lt_of_lt_of_le (length_graphEncode_lt_balWordBound hL le_rfl le_rfl) hW)
    · have hdec : decodedEdgeCut 2 [] st₀.mem = ∅ := by ext e; simp [decodedEdgeCut]
      rw [hdec]; simpa using isBalancedEdgeCut_bot_empty (V := Fin 2) (by simp)
    · have hdec : decodedEdgeCut 2 [] st₀.mem = ∅ := by ext e; simp [decodedEdgeCut]
      rw [hdec, minBalancedEdgeCut_bot (V := Fin 2) (by simp)]; simp
  · obtain ⟨rfl, hdec⟩ := isSimpleEdgeList_fin2_top_of_length_one hL h1
    let st₃ : WordRAM.State := ⟨3, st₂.regs, st₀.mem⟩
    have hstep3 : WordRAM.step? W twoVertexGraphProg st₂ = some st₃ := by
      change (if 1 < twoVertexGraphProg.numRegs then
        (if st₂.regs 1 = 0 then (if 5 < W then some ⟨5, st₂.regs, st₂.mem⟩ else none)
          else some st₃) else none) = some st₃
      rw [hr21, h1, ite_eq_left_of_eq_true _ _ (eq_true (by simp [twoVertexGraphProg])),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    let st₄ : WordRAM.State := ⟨4, Function.update st₃.regs 0 4, st₀.mem⟩
    have hstep4 : WordRAM.step? W twoVertexGraphProg st₃ = some st₄ := by
      change (if 0 < twoVertexGraphProg.numRegs ∧ 4 < W then some st₄ else none) = some st₄
      exact ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [twoVertexGraphProg], by omega⟩)
    let μ := Function.update st₀.mem 4 1
    let st₅ : WordRAM.State := ⟨5, st₄.regs, μ⟩
    have hstep5 : WordRAM.step? W twoVertexGraphProg st₄ = some st₅ := by
      change (if 0 < twoVertexGraphProg.numRegs ∧ 1 < twoVertexGraphProg.numRegs ∧
          st₄.regs 0 < W ∧ st₄.regs 1 < W then
        some ⟨5, st₄.regs, Function.update st₄.mem (st₄.regs 0) (st₄.regs 1)⟩ else none) =
        some st₅
      have hr40 : st₄.regs 0 = 4 := rfl
      have hr41 : st₄.regs 1 = 1 := by simp [st₄, st₃, st₂, Function.update_of_ne, h1]
      rw [hr40, hr41, ite_eq_left_of_eq_true _ _ (eq_true
        ⟨by simp [twoVertexGraphProg], by simp [twoVertexGraphProg], by omega, by omega⟩)]
    have hrun5 : WordRAM.runSteps W twoVertexGraphProg 5 st₀ = some st₅ := by
      rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [twoVertexGraphProg, st₀]), hstep1]
      dsimp [Option.bind]
      rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [twoVertexGraphProg, st₁]), hstep2]
      dsimp [Option.bind]
      rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [twoVertexGraphProg, st₂]), hstep3]
      dsimp [Option.bind]
      rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [twoVertexGraphProg, st₃]), hstep4]
      dsimp [Option.bind]
      rw [WordRAM.runSteps_succ_of_not_isHalted (by simp [twoVertexGraphProg, st₄]), hstep5]; rfl
    have hhalt : twoVertexGraphProg.IsHalted st₅ := by
      rw [WordRAM.Program.isHalted_iff]; simp [twoVertexGraphProg, st₅]
    refine ⟨μ, ⟨?_, ?_, st₅, hrun5, hhalt, rfl⟩, ?_, ?_⟩
    · exact fun x hx ↦ lt_of_lt_of_le (mem_graphEncode_lt_balWordBound hL le_rfl le_rfl hx) hW
    · exact le_of_lt (lt_of_lt_of_le (length_graphEncode_lt_balWordBound hL le_rfl le_rfl) hW)
    · rw [hdec]
      have hsub : ({s((0 : Fin 2), (1 : Fin 2))} : Set (Sym2 (Fin 2))) =
          (⊤ : SimpleGraph (Fin 2)).edgeSet := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Set.mem_singleton_iff, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
          fin_cases a <;> fin_cases b <;> decide
      simpa [hsub] using isBalancedEdgeCut_edgeSet (⊤ : SimpleGraph (Fin 2)) (by simp)
    · rw [hdec, minBalancedEdgeCut_completeGraph_two]; simp

private theorem mod_lt_two_mul (a : ℕ) {m : ℕ} (hm : 0 < m) : a % m < 2 * m :=
  lt_trans (Nat.mod_lt a hm) (by omega)

private def cycleEdgeList (m : ℕ) (hm : 3 ≤ m) : List (Fin (2 * m) × Fin (2 * m)) :=
  List.ofFn fun j : Fin m ↦ (⟨j.val, by omega⟩, ⟨(j.val + 1) % m, mod_lt_two_mul _ (by omega)⟩)

private theorem cycleEdgeList_length (m : ℕ) (hm : 3 ≤ m) :
    (cycleEdgeList m hm).length = m := by simp [cycleEdgeList]

private theorem mod_add_one_ne_self {j m : ℕ} (hj : j < m) (hm : 3 ≤ m) :
    j ≠ (j + 1) % m := by
  rcases (by omega : j + 1 < m ∨ j + 1 = m) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [h, Nat.mod_self]; omega

private theorem cycleEdgeList_isSimpleEdgeList (m : ℕ) (hm : 3 ≤ m) :
    IsSimpleEdgeList (2 * m) (cycleEdgeList m hm)
      (SimpleGraph.fromEdgeSet
        { e | e ∈ (cycleEdgeList m hm).map fun p ↦ s(p.fst, p.snd) }) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp heq
    simp only [cycleEdgeList, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    exact mod_add_one_ne_self j.isLt hm (congrArg Fin.val heq)
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
    simp only [cycleEdgeList, List.length_map, List.length_ofFn] at hi₁ hi₂
    simp only [cycleEdgeList, List.getElem_map, List.getElem_ofFn, Sym2.eq, Sym2.rel_iff,
      Fin.ext_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext h1
    · exfalso
      rcases (by omega : i₁ + 1 < m ∨ i₁ + 1 = m) with c₁ | c₁ <;>
        rcases (by omega : i₂ + 1 < m ∨ i₂ + 1 = m) with c₂ | c₂
      · rw [Nat.mod_eq_of_lt c₁] at h2; rw [Nat.mod_eq_of_lt c₂] at h1; omega
      · rw [Nat.mod_eq_of_lt c₁] at h2; rw [c₂, Nat.mod_self] at h1; omega
      · rw [c₁, Nat.mod_self] at h2; rw [Nat.mod_eq_of_lt c₂] at h1; omega
      · rw [c₁, Nat.mod_self] at h2; omega
  · intro u v
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hmem huv
    subst huv
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
    simp only [cycleEdgeList, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    simp only [Sym2.eq, Sym2.rel_iff, Fin.ext_iff] at hpe
    rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact mod_add_one_ne_self j.isLt hm (h1.trans h2.symm)

private theorem cycleGraph_adj_lt {m : ℕ} (hm : 3 ≤ m) {a b : Fin (2 * m)}
    (hab : (SimpleGraph.fromEdgeSet
      { e | e ∈ (cycleEdgeList m hm).map fun p ↦ s(p.fst, p.snd) }).Adj a b) :
    a.val < m ∧ b.val < m := by
  rw [SimpleGraph.fromEdgeSet_adj] at hab
  have hmem : s(a, b) ∈ (cycleEdgeList m hm).map fun p ↦ s(p.fst, p.snd) := hab.left
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
  simp only [cycleEdgeList, List.mem_ofFn] at hp
  obtain ⟨j, rfl⟩ := hp
  simp only [Sym2.eq, Sym2.rel_iff, Fin.ext_iff] at hpe
  rcases hpe with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨ha ▸ j.isLt, hb ▸ Nat.mod_lt _ (by omega)⟩
  · exact ⟨hb ▸ Nat.mod_lt _ (by omega), ha ▸ j.isLt⟩

private theorem cycleGraph_walk_lt {m : ℕ} (hm : 3 ≤ m) {u v : Fin (2 * m)}
    (p : (SimpleGraph.fromEdgeSet
      { e | e ∈ (cycleEdgeList m hm).map fun p ↦ s(p.fst, p.snd) }).Walk u v)
    (hu : u.val < m) : v.val < m := by
  induction p with
  | nil => exact hu
  | @cons _ _ _ hab _ ih => exact ih (cycleGraph_adj_lt hm hab).right

private theorem cycleGraph_balanced_empty {m : ℕ} (hm : 3 ≤ m) :
    IsBalancedEdgeCut
      (SimpleGraph.fromEdgeSet { e | e ∈ (cycleEdgeList m hm).map fun p ↦ s(p.fst, p.snd) })
      ∅ := by
  let H₀ := SimpleGraph.fromEdgeSet
    { e | e ∈ (cycleEdgeList m hm).map fun p ↦ s(p.fst, p.snd) }
  refine ⟨Set.empty_subset _, fun C ↦ ?_⟩
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    rw [← SimpleGraph.ConnectedComponent.ncard_supp, Nat.card_fin]
    by_cases hv : v.val < m
    · let S : Set (Fin (2 * m)) := { w | w.val < m }
      have hsub : ((H₀.deleteEdges ∅).connectedComponentMk v).supp ⊆ S := by
        intro w hw
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
          SimpleGraph.deleteEdges_empty] at hw
        obtain ⟨p⟩ := hw
        exact cycleGraph_walk_lt hm p.reverse hv
      have himg : S ⊆ (fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin (2 * m))) '' Set.univ :=
        fun w hw ↦ ⟨⟨w.val, hw⟩, Set.mem_univ _, Fin.ext rfl⟩
      have hS_card : S.ncard ≤ m :=
        le_trans (Set.ncard_le_ncard himg) (le_trans Set.ncard_image_le (by simp))
      exact Nat.mul_le_mul_left 2 ((Set.ncard_le_ncard hsub).trans hS_card)
    · have hisol : ((H₀.deleteEdges ∅).connectedComponentMk v).supp = {v} := by
        rw [SimpleGraph.deleteEdges_empty]
        ext w
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq, Set.mem_singleton_iff]
        constructor
        · intro ⟨p⟩
          cases p.reverse with
          | nil => rfl
          | @cons _ _ _ hab _ => exact False.elim (hv (cycleGraph_adj_lt hm hab).left)
        · rintro rfl; rfl
      have hC_card : ((H₀.deleteEdges ∅).connectedComponentMk v).supp.ncard = 1 := by
        rw [hisol, Set.ncard_singleton]
      rw [hC_card]
      omega

private theorem perturbedEdgeList_isSimpleEdgeList {m : ℕ} (hm : 3 ≤ m) {j₀ : ℕ} (hj₀ : j₀ < m) :
    let L₀ := cycleEdgeList m hm
    let u₀ : Fin (2 * m) := ⟨j₀, by omega⟩
    let L₁ := L₀.set j₀ (u₀, ⟨m, by omega⟩)
    IsSimpleEdgeList (2 * m) L₁
      (SimpleGraph.fromEdgeSet { e | e ∈ L₁.map fun p ↦ s(p.fst, p.snd) }) := by
  intro L₀ u₀ L₁
  have hL₀ := cycleEdgeList_isSimpleEdgeList m hm
  have hlen₀ : L₀.length = m := cycleEdgeList_length m hm
  have hlen₁ : L₁.length = m := by simp [L₁, hlen₀]
  have hp_lt : ∀ {j : ℕ} (hj : j < m), j ≠ j₀ →
      L₁[j]'(by rw [hlen₁]; exact hj) = L₀[j]'(by rw [hlen₀]; exact hj) :=
    fun hj hne ↦ List.getElem_set_ne hne.symm (by rw [hlen₁]; exact hj)
  have hp_eq : L₁[j₀]'(by rw [hlen₁]; exact hj₀) = (u₀, ⟨m, by omega⟩) :=
    List.getElem_set_self (by rw [hlen₁]; exact hj₀)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hjm : j < m := by rw [← hlen₁]; exact hj
    by_cases hjj₀ : j = j₀
    · subst hjj₀; rw [hp_eq]
      intro heq; have hv := congrArg Fin.val heq; dsimp [u₀] at hv; omega
    · rw [hp_lt hjm hjj₀]; exact hL₀.left _ (List.getElem_mem _)
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
    have hj₁m : j₁ < m := by simpa only [List.length_map, hlen₁] using hj₁
    have hj₂m : j₂ < m := by simpa only [List.length_map, hlen₁] using hj₂
    simp only [List.getElem_map] at heq
    have hne_j₀ : ∀ {j : ℕ} (hj : j < m), j ≠ j₀ →
        s((L₁[j]'(by rw [hlen₁]; exact hj)).fst, (L₁[j]'(by rw [hlen₁]; exact hj)).snd) ≠
          s(u₀, (⟨m, by omega⟩ : Fin (2 * m))) := by
      intro j hj hne hseq
      rw [hp_lt hj hne] at hseq
      have hL₀j : L₀[j]'(by rw [hlen₀]; exact hj) =
          (⟨j, by omega⟩, ⟨(j + 1) % m, mod_lt_two_mul _ (by omega)⟩) := by simp [L₀, cycleEdgeList]
      rw [hL₀j] at hseq
      simp only [Sym2.eq, Sym2.rel_iff, Fin.ext_iff] at hseq
      rcases hseq with ⟨_, hm1⟩ | ⟨hm1, _⟩
      · have := Nat.mod_lt (j + 1) (by omega : 0 < m); omega
      · omega
    by_cases h1 : j₁ = j₀ <;> by_cases h2 : j₂ = j₀
    · exact Fin.ext (h1.trans h2.symm)
    · subst h1; rw [hp_eq] at heq; exact absurd heq.symm (hne_j₀ hj₂m h2)
    · subst h2; rw [hp_eq] at heq; exact absurd heq (hne_j₀ hj₁m h1)
    · rw [hp_lt hj₁m h1, hp_lt hj₂m h2] at heq
      have hget : (L₀.map fun p ↦ s(p.fst, p.snd))[j₁]'(by simp [hlen₀, hj₁m]) =
          (L₀.map fun p ↦ s(p.fst, p.snd))[j₂]'(by simp [hlen₀, hj₂m]) := by
        simpa only [List.getElem_map] using heq
      have hfin : (⟨j₁, by simp [hlen₀, hj₁m]⟩ : Fin (L₀.map fun p ↦ s(p.fst, p.snd)).length) =
          ⟨j₂, by simp [hlen₀, hj₂m]⟩ := (List.nodup_iff_injective_getElem.mp hL₀.right.left) hget
      exact Fin.ext (Fin.mk.inj hfin)
  · intro u v
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hmem huv; subst huv
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hjm : j < m := by rw [← hlen₁]; exact hj
    by_cases hjj₀ : j = j₀
    · subst hjj₀; rw [hp_eq] at hpe
      simp only [Sym2.eq, Sym2.rel_iff, Fin.ext_iff] at hpe
      rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) (by dsimp [u₀]; omega)
    · rw [hp_lt hjm hjj₀] at hpe
      have hne := hL₀.left (L₀[j]'(by rw [hlen₀]; exact hjm)) (List.getElem_mem _)
      simp only [Sym2.eq, Sym2.rel_iff] at hpe
      rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne (h1.trans h2.symm)

private theorem perturbedGraph_reachable_from_start {m : ℕ} (hm : 3 ≤ m) {j₀ : ℕ} (hj₀ : j₀ < m) :
    let L₁ := (cycleEdgeList m hm).set j₀ (⟨j₀, by omega⟩, ⟨m, by omega⟩)
    let H₁ := SimpleGraph.fromEdgeSet { e | e ∈ L₁.map fun p ↦ s(p.fst, p.snd) }
    ∀ t : ℕ, t < m →
      H₁.Reachable ⟨(j₀ + 1) % m, mod_lt_two_mul _ (by omega)⟩
        ⟨(j₀ + 1 + t) % m, mod_lt_two_mul _ (by omega)⟩ := by
  intro L₁ H₁ t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev := ih (by omega)
    let idx := (j₀ + 1 + t) % m
    have hidx_lt : idx < m := Nat.mod_lt _ (by omega)
    have hidx_ne : idx ≠ j₀ := by
      intro heq
      have hdiff : (j₀ + (1 + t)) % m = j₀ % m := by
        simpa [idx, add_assoc, Nat.mod_eq_of_lt hj₀] using heq
      rcases (by omega : j₀ + (1 + t) < m ∨ m ≤ j₀ + (1 + t)) with hc | hc
      · rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hj₀] at hdiff; omega
      · rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hj₀] at hdiff
        omega
    have hlen₀ : (cycleEdgeList m hm).length = m := cycleEdgeList_length m hm
    have hlen₁ : L₁.length = m := by simp [L₁, hlen₀]
    have hget : L₁[idx]'(by rw [hlen₁]; exact hidx_lt) =
        ((⟨idx, by omega⟩ : Fin (2 * m)), ⟨(idx + 1) % m, mod_lt_two_mul _ (by omega)⟩) := by
      have hset : L₁[idx]'(by rw [hlen₁]; exact hidx_lt) =
          (cycleEdgeList m hm)[idx]'(by rw [hlen₀]; exact hidx_lt) :=
        List.getElem_set_ne hidx_ne.symm (by rw [hlen₁]; exact hidx_lt)
      simpa [cycleEdgeList] using hset
    have hmem_edge : s((⟨idx, by omega⟩ : Fin (2 * m)),
          ⟨(idx + 1) % m, mod_lt_two_mul _ (by omega)⟩) ∈
        L₁.map fun p ↦ s(p.fst, p.snd) :=
      List.mem_map.mpr ⟨L₁[idx]'(by rw [hlen₁]; exact hidx_lt), List.getElem_mem _, by rw [hget]⟩
    have hadj : H₁.Adj ⟨idx, by omega⟩ ⟨(idx + 1) % m, mod_lt_two_mul _ (by omega)⟩ := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨hmem_edge, fun heq ↦ mod_add_one_ne_self hidx_lt hm (congrArg Fin.val heq)⟩
    have hmod_eq : (idx + 1) % m = (j₀ + 1 + (t + 1)) % m := by
      dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    exact hprev.trans (by simpa [idx, hmod_eq] using hadj :
      H₁.Adj ⟨(j₀ + 1 + t) % m, mod_lt_two_mul _ (by omega)⟩
        ⟨(j₀ + 1 + (t + 1)) % m, mod_lt_two_mul _ (by omega)⟩).reachable

private theorem flatMap_edge_length {n : ℕ} (L : List (Fin n × Fin n)) :
    (L.flatMap fun p ↦ [p.fst.val, p.snd.val]).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

private theorem flatMap_edge_getElem {n : ℕ} (L : List (Fin n × Fin n))
    {k : ℕ} (hk : k < 2 * L.length) :
    (L.flatMap fun p ↦ [p.fst.val, p.snd.val])[k]'(by
      rw [flatMap_edge_length]; exact hk) =
      if k % 2 = 0 then (L[k / 2]'(by omega)).fst.val else (L[k / 2]'(by omega)).snd.val := by
  induction L generalizing k with
  | nil => simp at hk
  | cons hd tl ih =>
    rcases k with _ | _ | k'
    · simp
    · simp
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
      rw [ih (by simp at hk; omega)]
      simp [show (k' + 2) / 2 = k' / 2 + 1 by omega, show (k' + 2) % 2 = k' % 2 by omega]

/-- Unconditional `Ω(m)` cell-probe lower bound for approximate minimum balanced edge cut:
no Word-RAM program `P` can output a polylogarithmic-approximate balanced edge cut on every
`m`-edge simple graph on `Fin (2 * m)` (`m ≥ 3`) within `m - 1` steps. -/
theorem wordRAM_balancedEdgeCut_cellProbe_lower_bound
    (P : WordRAM.Program) (W : ℕ) (C c : ℝ) {m : ℕ} (hm : 3 ≤ m) :
    ∃ (H : SimpleGraph (Fin (2 * m))) (L : List (Fin (2 * m) × Fin (2 * m))),
      H.edgeSet.ncard = m ∧ L.length = m ∧ IsSimpleEdgeList (2 * m) L H ∧
        ∀ μ : ℕ → ℕ,
          P.OutputsWithin W (graphEncode (2 * m) L) (m - 1) μ →
          IsBalancedEdgeCut H (decodedEdgeCut (2 * m) L μ) →
          ¬ (((decodedEdgeCut (2 * m) L μ).card : ℝ) ≤
            C * (max 2 (Real.logb 2 (2 * m : ℕ))) ^ c * (minBalancedEdgeCut H : ℝ)) := by
  let L₀ := cycleEdgeList m hm
  let H₀ := SimpleGraph.fromEdgeSet { e | e ∈ L₀.map fun p ↦ s(p.fst, p.snd) }
  have hL₀ : IsSimpleEdgeList (2 * m) L₀ H₀ := cycleEdgeList_isSimpleEdgeList m hm
  have hlen₀ : L₀.length = m := cycleEdgeList_length m hm
  have hcard₀ : H₀.edgeSet.ncard = m := by rw [← hL₀.length_eq, hlen₀]
  have hopt₀ : minBalancedEdgeCut H₀ = 0 :=
    (minBalancedEdgeCut_eq_zero_iff H₀ (by rw [Nat.card_fin]; omega)).mpr
      (cycleGraph_balanced_empty hm)
  by_cases hsolve₀ :
      ∃ μ₀ : ℕ → ℕ,
        P.OutputsWithin W (graphEncode (2 * m) L₀) (m - 1) μ₀ ∧
          IsBalancedEdgeCut H₀ (decodedEdgeCut (2 * m) L₀ μ₀) ∧
          ((decodedEdgeCut (2 * m) L₀ μ₀).card : ℝ) ≤
            C * (max 2 (Real.logb 2 (2 * m : ℕ))) ^ c * (minBalancedEdgeCut H₀ : ℝ)
  · obtain ⟨μ₀, hout₀, _, happrox₀⟩ := hsolve₀
    have hzero_dec₀ : (decodedEdgeCut (2 * m) L₀ μ₀).card = 0 := by
      have hR : ((decodedEdgeCut (2 * m) L₀ μ₀).card : ℝ) ≤ 0 := by simpa [hopt₀] using happrox₀
      exact_mod_cast (le_antisymm hR (Nat.cast_nonneg _))
    have hnot_one₀ : ∀ j : ℕ, j < m → μ₀ (graphOutBase m + j) ≠ 1 := by
      intro j hj h1
      have hcard_eq := (hL₀.card_decodedEdgeCut μ₀).left
      rw [hzero_dec₀, hlen₀] at hcard_eq
      have hmem : j ∈ (Finset.range m).filter fun j ↦ μ₀ (graphOutBase m + j) = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h1⟩
      rw [Finset.card_eq_zero.mp hcard_eq.symm] at hmem; exact Finset.notMem_empty j hmem
    let st₀ := WordRAM.initState (graphEncode (2 * m) L₀)
    let R := WordRAM.readAddresses W P (m - 1) st₀
    have hR_card : R.card ≤ m - 1 := WordRAM.card_readAddresses_le W P (m - 1) st₀
    have hexists_j₀ : ∃ j₀ < m, 2 + 2 * j₀ ∉ R ∧ 3 + 2 * j₀ ∉ R := by
      by_contra hall; push Not at hall
      let f : ℕ → ℕ := fun j ↦ if 2 + 2 * j ∈ R then 2 + 2 * j else 3 + 2 * j
      have hinj : Set.InjOn f (Finset.range m : Set ℕ) := fun j₁ _ j₂ _ hfeq ↦ by
        dsimp [f] at hfeq; split_ifs at hfeq <;> omega
      have hmaps : Set.MapsTo f (Finset.range m : Set ℕ) (R : Set ℕ) := fun j hj ↦ by
        dsimp [f]; split_ifs with hmem
        · exact hmem
        · exact hall j (Finset.mem_range.mp hj) hmem
      have hcard_le := Finset.card_le_card_of_injOn f hmaps hinj
      rw [Finset.card_range] at hcard_le; omega
    obtain ⟨j₀, hj₀, hnot₂, hnot₃⟩ := hexists_j₀
    let u₀ : Fin (2 * m) := ⟨j₀, by omega⟩
    let L₁ := L₀.set j₀ (u₀, ⟨m, by omega⟩)
    let H₁ := SimpleGraph.fromEdgeSet { e | e ∈ L₁.map fun p ↦ s(p.fst, p.snd) }
    have hL₁ : IsSimpleEdgeList (2 * m) L₁ H₁ := perturbedEdgeList_isSimpleEdgeList hm hj₀
    have hlen₁ : L₁.length = m := by simp [L₁, hlen₀]
    have hcard₁ : H₁.edgeSet.ncard = m := by rw [← hL₁.length_eq, hlen₁]
    refine ⟨H₁, L₁, hcard₁, hlen₁, hL₁, fun μ₁ hout₁ hbal₁ _ ↦ ?_⟩
    obtain ⟨_, _, finSt₀, hrun₀, _, rfl⟩ := hout₀
    obtain ⟨_, _, finSt₁, hrun₁, _, rfl⟩ := hout₁
    let st₁ := WordRAM.initState (graphEncode (2 * m) L₁)
    have hmem_agree_outside : ∀ a : ℕ, a ≠ 2 + 2 * j₀ → a ≠ 3 + 2 * j₀ →
        st₀.mem a = st₁.mem a := fun a ha₂ ha₃ ↦ by
      simp only [st₀, st₁, WordRAM.initState_mem]
      by_cases ha_lt : a < 2 + 2 * m
      · have hidx₀ : (graphEncode (2 * m) L₀)[a]? = (graphEncode (2 * m) L₁)[a]? := by
          rcases a with _ | _ | k
          · rfl
          · simp [graphEncode, hlen₀, hlen₁]
          · have hk_lt : k < 2 * m := by omega
            have hget0 : ∀ (L : List (Fin (2 * m) × Fin (2 * m))) (hLlen : L.length = m),
                (graphEncode (2 * m) L)[k + 2]? =
                  some (if k % 2 = 0 then (L[k / 2]'(by rw [hLlen]; omega)).fst.val
                    else (L[k / 2]'(by rw [hLlen]; omega)).snd.val) := fun L hLlen ↦ by
              have hfl : k < (L.flatMap fun p ↦ [p.fst.val, p.snd.val]).length := by
                rw [flatMap_edge_length, hLlen]; exact hk_lt
              rw [graphEncode, List.getElem?_cons_succ, List.getElem?_cons_succ,
                List.getElem?_eq_getElem hfl, flatMap_edge_getElem L (by rw [hLlen]; exact hk_lt)]
            rw [hget0 L₀ hlen₀, hget0 L₁ hlen₁,
              List.getElem_set_ne (by omega : j₀ ≠ k / 2) (by rw [hlen₁]; omega)]
        rw [hidx₀]
      · have h₀ : (graphEncode (2 * m) L₀).length ≤ a := by
          rw [length_graphEncode, hlen₀, graphOutBase]; omega
        have h₁ : (graphEncode (2 * m) L₁).length ≤ a := by
          rw [length_graphEncode, hlen₁, graphOutBase]; omega
        rw [List.getElem?_eq_none h₀, List.getElem?_eq_none h₁]
    have hread : ∀ a ∈ R, st₀.mem a = st₁.mem a := fun a ha ↦
      hmem_agree_outside a (fun h ↦ hnot₂ (h ▸ ha)) (fun h ↦ hnot₃ (h ▸ ha))
    obtain ⟨out₂, hrun₂, _, _, hmem_out⟩ :=
      @WordRAM.runSteps_congr_of_eq_on_readAddresses W P (m - 1) st₀ st₁ finSt₀ rfl rfl hread hrun₀
    have hout_mem : out₂.mem = finSt₁.mem :=
      congrArg WordRAM.State.mem (Option.some.inj (hrun₂.symm.trans hrun₁))
    have hnot_one₁ : ∀ j : ℕ, j < m → finSt₁.mem (graphOutBase m + j) ≠ 1 := fun j hj ↦ by
      have hag : st₀.mem (graphOutBase m + j) = st₁.mem (graphOutBase m + j) :=
        hmem_agree_outside _ (by unfold graphOutBase; omega) (by unfold graphOutBase; omega)
      rw [← hout_mem, ← hmem_out (graphOutBase m + j) hag]; exact hnot_one₀ j hj
    have hdec_empty : decodedEdgeCut (2 * m) L₁ finSt₁.mem = ∅ := by
      ext e
      simp only [decodedEdgeCut, hlen₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro j hj_eq _; exact absurd hj_eq (hnot_one₁ j.val (lt_of_lt_of_eq j.isLt hlen₁))
    rw [hdec_empty] at hbal₁
    let C₀ := (H₁.deleteEdges (∅ : Finset (Sym2 (Fin (2 * m))))).connectedComponentMk
      (⟨0, by omega⟩ : Fin (2 * m))
    have hreach_lt : ∀ k : ℕ, (hk : k < m) →
        H₁.Reachable (⟨(j₀ + 1) % m, mod_lt_two_mul _ (by omega)⟩ : Fin (2 * m))
          ⟨k, by omega⟩ := fun k hk ↦ by
      let t := (k + m - (j₀ + 1) % m) % m
      have ht : t < m := Nat.mod_lt _ (by omega)
      have hmod : (j₀ + 1 + t) % m = k := by
        have hsub_le : (j₀ + 1) % m < m := Nat.mod_lt _ (by omega)
        have hstep1 : (j₀ + 1 + t) % m = ((j₀ + 1) % m + (k + m - (j₀ + 1) % m)) % m := by
          dsimp [t]; rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
        have hsum : (j₀ + 1) % m + (k + m - (j₀ + 1) % m) = k + m := by omega
        rw [hstep1, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      exact (congrArg (H₁.Reachable _) (Fin.ext hmod)).mp
        (perturbedGraph_reachable_from_start hm hj₀ t ht)
    have hreach0_all : ∀ k : ℕ, (hk : k ≤ m) →
        H₁.Reachable (⟨0, by omega⟩ : Fin (2 * m)) ⟨k, by omega⟩ := fun k hk ↦ by
      have hr0 := hreach_lt 0 (by omega)
      rcases (by omega : k < m ∨ k = m) with hlt | hkeq
      · exact hr0.symm.trans (hreach_lt k hlt)
      · have hmem_m : s(u₀, (⟨m, by omega⟩ : Fin (2 * m))) ∈ L₁.map fun p ↦ s(p.fst, p.snd) :=
          List.mem_map.mpr ⟨(u₀, ⟨m, by omega⟩),
            List.mem_iff_getElem.mpr ⟨j₀, by rw [hlen₁]; exact hj₀,
              List.getElem_set_self (by rw [hlen₁]; exact hj₀)⟩, rfl⟩
        have hadj_m : H₁.Adj u₀ ⟨m, by omega⟩ := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨hmem_m, fun heq ↦ by have hv := congrArg Fin.val heq; dsimp [u₀] at hv; omega⟩
        have hreach_m : H₁.Reachable (⟨0, by omega⟩ : Fin (2 * m)) ⟨m, by omega⟩ :=
          (hr0.symm.trans (hreach_lt j₀ hj₀)).trans hadj_m.reachable
        simpa [hkeq] using hreach_m
    have hsub_C₀ :
        ((fun i : Fin (m + 1) ↦ (⟨i.val, by omega⟩ : Fin (2 * m))) '' Set.univ) ⊆ C₀.supp := by
      rintro _ ⟨i, _, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      simp only [Finset.coe_empty, SimpleGraph.deleteEdges_empty]
      exact (hreach0_all i.val (Nat.lt_succ_iff.mp i.isLt)).symm
    have hcard_C₀ : m + 1 ≤ Nat.card C₀ := by
      rw [← SimpleGraph.ConnectedComponent.ncard_supp]
      have himg_card := Set.ncard_image_of_injective
        (f := fun i : Fin (m + 1) ↦ (⟨i.val, by omega⟩ : Fin (2 * m)))
        (Set.univ : Set (Fin (m + 1))) (fun a b hab ↦ Fin.ext (Fin.mk.inj hab))
      calc
        m + 1 = (Set.univ : Set (Fin (m + 1))).ncard := by simp
        _ = ((fun i : Fin (m + 1) ↦ (⟨i.val, by omega⟩ : Fin (2 * m))) ''
            (Set.univ : Set (Fin (m + 1)))).ncard := himg_card.symm
        _ ≤ C₀.supp.ncard := Set.ncard_le_ncard hsub_C₀
    have hle_C₀ := hbal₁.two_mul_natCard_le C₀; rw [Nat.card_fin] at hle_C₀; omega
  · exact ⟨H₀, L₀, hcard₀, hlen₀, hL₀, fun μ₀ hout₀ hbal₀ hle₀ ↦ hsolve₀ ⟨μ₀, hout₀, hbal₀, hle₀⟩⟩

end BaseCasesAndLowerBound

end PaperLib.Computability
