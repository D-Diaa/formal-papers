module

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.SimpleGraph.HypercubeBandwidth.SimplicialOrder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.SimpleGraph.HypercubeBandwidth.Compression
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Finite

/-!
# Bollobás–Leader Matching Isoperimetry on Boolean Hypercubes

This module formalizes the Bollobás–Leader matching isoperimetric inequality across vertex cuts of
the `d`-dimensional Boolean hypercube `SimpleGraph.hypercubeGraph d`, proved under standard Lean
axioms from Harper's vertex-isoperimetric theorem and Hall's marriage theorem:

1. **Cross-cut matching equivalence and Hall-defect criterion**: on any finite simple graph `G`,
   matching subgraphs `M : G.Subgraph` whose edges cross `(A, Aᶜ)` correspond in cardinality to
   pairwise vertex-disjoint subsets `F ⊆ G.edgeBoundaryFinset A`, and satisfy a bipartite
   Hall-defect lower bound in terms of `A.card - S.card + #(setClosedNeighborFinset G S \ A)`.
2. **Consecutive-layer shadow ratio and Hall injection**: between Hamming weight layers `k` and
   `k + 1` of `hypercubeGraph d`, any subset `R` of weight `k` has weight-`(k + 1)` neighborhood
   `U` satisfying `(d - k) * R.card ≤ (k + 1) * U.card`, yielding a weight-increasing adjacent
   injection whenever `2 * k + 1 ≤ d`.
3. **Exact Bollobás–Leader matching isoperimetry**: whenever
   `(A.card : ℝ) = (∑ i ∈ Finset.range (k + 1), (d.choose i : ℝ)) + t * (d.choose (k + 1) : ℝ)` is
   at most `(2 : ℝ) ^ d / 2` with `0 ≤ t < 1`, there exists a cross-cut matching between `A` and
   `Aᶜ` of size at least `(1 - t) * d.choose k + t * d.choose (k + 1)`.
4. **Concrete witnesses and sharpness on `Q₃`**: exact attainment and upper-bound sharpness `≤ 3`
   on the radius-`1` Hamming ball of size `4`, together with failure of the formula on the
   radius-`2` Hamming ball of size `7 > 2 ^ 3 / 2`.

(For the balanced linear-size matching corollary `Ω_c(2 ^ d / √d)`, see
`PaperLib.Combinatorics.SimpleGraph.HypercubeBandwidth.BalancedMatching`.)

## Main results

* `PaperLib.SimpleGraph.exists_isMatching_crossing_iff_subset_edgeBoundaryFinset`
* `PaperLib.SimpleGraph.exists_disjoint_edgeBoundaryFinset_of_hall_defect`
* `PaperLib.SimpleGraph.mul_card_le_mul_card_cubeWeight_succ_neighbors`
* `PaperLib.SimpleGraph.exists_injective_adj_hypercubeGraph_cubeWeight_succ`
* `PaperLib.SimpleGraph.exists_disjoint_edgeBoundaryFinset_hypercubeGraph`
* `PaperLib.SimpleGraph.exists_isMatching_crossing_hypercubeGraph`
* `PaperLib.SimpleGraph.exists_disjoint_edgeBoundaryFinset_hypercubeGraph_three`
* `PaperLib.SimpleGraph.card_le_three_of_disjoint_edgeBoundaryFinset_ball_three`
* `PaperLib.SimpleGraph.card_le_one_of_disjoint_edgeBoundaryFinset_radius_two_three`

## References

* B. Bollobás and I. Leader, *Compressions and isoperimetric inequalities*, J. Combin. Theory
  Ser. A **56** (1991), 47–62. DOI: `10.1016/0097-3165(91)90021-8`.
* L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, J. Combin. Theory
  **1**(3) (1966), 385–393. DOI: `10.1016/s0021-9800(66)80059-5`.
* P. Hall, *On representatives of subsets*, J. London Math. Soc. **s1-10** (1935), 26–30.
  DOI: `10.1112/jlms/s1-10.37.26`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

section CrossCutMatching

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Equivalence on any finite simple graph `G` between matching subgraphs of edge-set cardinality
at least `m` whose edges all cross `(A, Aᶜ)` and pairwise vertex-disjoint subsets
`F ⊆ G.edgeBoundaryFinset A` of cardinality at least `m`. -/
theorem exists_isMatching_crossing_iff_subset_edgeBoundaryFinset
    {G : SimpleGraph V} [DecidableRel G.Adj] (A : Finset V) (m : ℕ) :
    (∃ M : G.Subgraph, M.IsMatching ∧
      (∀ ⦃u v : V⦄, M.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)) ∧
      m ≤ M.edgeSet.ncard) ↔
    ∃ F : Finset (Sym2 V), F ⊆ G.edgeBoundaryFinset A ∧
      (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → Disjoint (e₁ : Set V) (e₂ : Set V)) ∧
      m ≤ F.card := by
  classical
  constructor
  · rintro ⟨M, hM, hcross, hm⟩
    refine ⟨M.edgeSet.toFinset, ?_, ?_, ?_⟩
    · intro e he
      rw [Set.mem_toFinset] at he
      induction e using Sym2.ind with | _ u v =>
      rw [Subgraph.mem_edgeSet] at he
      exact sym2_mem_edgeBoundaryFinset_iff.mpr ⟨M.adj_sub he, hcross he⟩
    · intro e₁ he₁ e₂ he₂ hne
      rw [Set.mem_toFinset] at he₁ he₂
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      rw [Subgraph.mem_edgeSet] at he₁ he₂
      have hw₁ : ∃ w₁, M.Adj z w₁ ∧ s(u₁, v₁) = s(z, w₁) := by
        rcases Sym2.mem_iff.mp hz₁ with rfl | rfl
        · exact ⟨v₁, he₁, rfl⟩
        · exact ⟨u₁, he₁.symm, Sym2.eq_swap⟩
      have hw₂ : ∃ w₂, M.Adj z w₂ ∧ s(u₂, v₂) = s(z, w₂) := by
        rcases Sym2.mem_iff.mp hz₂ with rfl | rfl
        · exact ⟨v₂, he₂, rfl⟩
        · exact ⟨u₂, he₂.symm, Sym2.eq_swap⟩
      obtain ⟨w₁, hadj₁, heq₁⟩ := hw₁
      obtain ⟨w₂, hadj₂, heq₂⟩ := hw₂
      have hw : w₁ = w₂ := hM.eq_of_adj_left hadj₁ hadj₂
      exact hne (by rw [heq₁, heq₂, hw])
    · simpa [Set.ncard_eq_toFinset_card'] using hm
  · rintro ⟨F, hF_sub, hF_disj, hm⟩
    let M : G.Subgraph :=
      { verts := {v : V | ∃ e ∈ F, v ∈ e}
        Adj := fun u v ↦ s(u, v) ∈ F
        adj_sub := fun huv ↦ (sym2_mem_edgeBoundaryFinset_iff.mp (hF_sub huv)).1
        edge_vert := fun {u v} huv ↦ ⟨s(u, v), huv, Sym2.mem_mk_left u v⟩
        symm := ⟨fun u v huv ↦ by simpa [Sym2.eq_swap] using huv⟩ }
    have hM_match : M.IsMatching := by
      intro v ⟨e, heF, hve⟩
      induction e using Sym2.ind with | _ x y =>
      have hxy : G.Adj x y := (sym2_mem_edgeBoundaryFinset_iff.mp (hF_sub heF)).1
      have hne_xy : x ≠ y := G.ne_of_adj hxy
      have hex : ∃ w, s(v, w) ∈ F ∧ v ≠ w := by
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨y, heF, hne_xy⟩
        · exact ⟨x, by simpa [Sym2.eq_swap] using heF, hne_xy.symm⟩
      obtain ⟨w, hvwF, hvw_ne⟩ := hex
      refine ⟨w, hvwF, fun w' hvw'F ↦ ?_⟩
      by_cases heq : s(v, w') = s(v, w)
      · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hvw_ne rfl).elim
      · exfalso
        exact Set.disjoint_left.mp (hF_disj _ hvw'F _ hvwF heq)
          (Sym2.mem_mk_left v w') (Sym2.mem_mk_left v w)
    have hM_edges : M.edgeSet = (F : Set (Sym2 V)) := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp [M]
    refine ⟨M, hM_match, ?_, ?_⟩
    · intro u v huv
      exact (sym2_mem_edgeBoundaryFinset_iff.mp (hF_sub huv)).2
    · rw [hM_edges, Set.ncard_coe_finset]
      exact hm

/-- Bipartite Hall-defect criterion for cross-cut matchings: if every subset `S ⊆ A` satisfies
`m ≤ A.card - S.card + #(setClosedNeighborFinset G S \ A)`, then `G.edgeBoundaryFinset A`
contains at least `m` pairwise vertex-disjoint edges. -/
theorem exists_disjoint_edgeBoundaryFinset_of_hall_defect
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {m : ℕ}
    (hhall : ∀ S ⊆ A, m ≤ A.card - S.card + #(setClosedNeighborFinset G S \ A)) :
    ∃ F : Finset (Sym2 V), F ⊆ G.edgeBoundaryFinset A ∧
      (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → Disjoint (e₁ : Set V) (e₂ : Set V)) ∧
      m ≤ F.card := by
  have hmA : m ≤ A.card := by
    simpa using hhall ∅ (Finset.empty_subset A)
  let D : ℕ := A.card - m
  let cand : {x // x ∈ A} → Finset (V ⊕ Fin D) := fun x ↦
    (G.neighborFinset x.1 \ A).map Function.Embedding.inl ∪
      Finset.univ.map Function.Embedding.inr
  have hcand : ∀ s : Finset {x // x ∈ A}, s.card ≤ (s.biUnion cand).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · let S : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
      have hScard : S.card = s.card := Finset.card_map _
      have hSA : S ⊆ A := by
        intro z hz
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz
        exact x.2
      let B₁ : Finset (V ⊕ Fin D) := (setClosedNeighborFinset G S \ A).map Function.Embedding.inl
      let B₂ : Finset (V ⊕ Fin D) := Finset.univ.map Function.Embedding.inr
      have hdisj : Disjoint B₁ B₂ := by
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hz₁
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hz₂
        cases hj
      have hsub : B₁ ∪ B₂ ⊆ s.biUnion cand := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz₁ | hz₂
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz₁
          rw [Finset.mem_sdiff, mem_setClosedNeighborFinset G] at hy
          rcases hy with ⟨hyS | ⟨u, huS, huy⟩, hyA⟩
          · exact (hyA (hSA hyS)).elim
          · obtain ⟨x, hxs, rfl⟩ := Finset.mem_map.mp huS
            refine Finset.mem_biUnion.mpr ⟨x, hxs, Finset.mem_union.mpr (Or.inl ?_)⟩
            exact Finset.mem_map.mpr
              ⟨y, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x.1 y).mpr huy, hyA⟩, rfl⟩
        · exact Finset.mem_biUnion.mpr ⟨x₀, hx₀, Finset.mem_union.mpr (Or.inr hz₂)⟩
      have hcard_union : (B₁ ∪ B₂).card = #(setClosedNeighborFinset G S \ A) + D := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
          Finset.card_univ, Fintype.card_fin]
      have hle_biUnion : #(setClosedNeighborFinset G S \ A) + D ≤ (s.biUnion cand).card := by
        rw [← hcard_union]
        exact Finset.card_le_card hsub
      have hS_le_A : S.card ≤ A.card := Finset.card_le_card hSA
      have hdef := hhall S hSA
      omega
  obtain ⟨f, hf_inj, hf_mem⟩ := HallMarriageTheorem.hall_hard_inductive hcand
  let I_left : Finset {x // x ∈ A} := Finset.univ.filter fun x ↦ ∃ y : V, f x = Sum.inl y
  let I_right : Finset {x // x ∈ A} := Finset.univ.filter fun x ↦ ∃ j : Fin D, f x = Sum.inr j
  have hpart_disj : Disjoint I_left I_right := by
    rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hx₁).2
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hx₂).2
    rw [hy] at hj
    cases hj
  have hpart_union : I_left ∪ I_right = Finset.univ := by
    ext x
    simp only [I_left, I_right, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases f x with y | j
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  have hsum_card : I_left.card + I_right.card = A.card := by
    rw [← Finset.card_union_of_disjoint hpart_disj, hpart_union, Finset.card_univ,
      Fintype.card_coe]
  have hright_le : I_right.card ≤ D := by
    have hinjR : Function.Injective
        (fun x : {x // x ∈ I_right} ↦ (Finset.mem_filter.mp x.2).2.choose) := by
      intro x₁ x₂ heq
      dsimp only at heq
      have h₁ := (Finset.mem_filter.mp x₁.2).2.choose_spec
      have h₂ := (Finset.mem_filter.mp x₂.2).2.choose_spec
      apply Subtype.ext
      apply hf_inj
      rw [h₁, h₂, heq]
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinjR
  have hm_left : m ≤ I_left.card := by omega
  let g : {x // x ∈ I_left} → V := fun x ↦ (Finset.mem_filter.mp x.2).2.choose
  have hg_eq : ∀ x : {x // x ∈ I_left}, f x.1 = Sum.inl (g x) := fun x ↦
    (Finset.mem_filter.mp x.2).2.choose_spec
  have hg_mem : ∀ x : {x // x ∈ I_left}, G.Adj x.1.1 (g x) ∧ g x ∉ A := by
    intro x
    have hmem := hf_mem x.1
    rw [hg_eq x] at hmem
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · obtain ⟨y, hy, hyeq⟩ := Finset.mem_map.mp hmem
      injection hyeq with hyeq
      subst hyeq
      obtain ⟨hadj, hyA⟩ := Finset.mem_sdiff.mp hy
      exact ⟨(G.mem_neighborFinset x.1.1 (g x)).mp hadj, hyA⟩
    · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
      cases hj
  have hg_inj : Function.Injective g := by
    intro x₁ x₂ heq
    apply Subtype.ext
    apply hf_inj
    rw [hg_eq x₁, hg_eq x₂, heq]
  let edgeMap : {x // x ∈ I_left} → Sym2 V := fun x ↦ s(x.1.1, g x)
  have hedge_inj : Function.Injective edgeMap := by
    intro x₁ x₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨hxg, _⟩
    · exact Subtype.ext (Subtype.ext hx)
    · exact ((hg_mem x₂).2 (hxg ▸ x₁.1.2)).elim
  let F : Finset (Sym2 V) := (Finset.univ : Finset {x // x ∈ I_left}).image edgeMap
  refine ⟨F, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact sym2_mem_edgeBoundaryFinset_iff.mpr ⟨(hg_mem x).1, Or.inl ⟨x.1.2, (hg_mem x).2⟩⟩
  · intro e₁ he₁ e₂ he₂ hne
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp he₂
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg edgeMap h)
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂ with h | h
    · exact hx_ne (Subtype.ext (Subtype.ext h))
    · exact (hg_mem x₂).2 (h ▸ x₁.1.2)
    · exact (hg_mem x₁).2 (h.symm ▸ x₂.1.2)
    · exact hx_ne (hg_inj h)
  · rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_coe]
    exact hm_left

end CrossCutMatching

section ConsecutiveLayerShadow

/-- Double-counting upper-shadow inequality between Hamming weight layers `k` and `k + 1` of
`hypercubeGraph d`: for every `R` contained in weight layer `k` (`k ≤ d`), its neighborhood `U` in
weight layer `k + 1` satisfies `(d - k) * R.card ≤ (k + 1) * U.card`. -/
theorem mul_card_le_mul_card_cubeWeight_succ_neighbors {d k : ℕ} (hk : k ≤ d)
    {R : Finset (Fin d → Bool)} (hR : ∀ x ∈ R, cubeWeight x = k) :
    (d - k) * R.card ≤ (k + 1) *
      #(Finset.univ.filter fun y : Fin d → Bool ↦
        cubeWeight y = k + 1 ∧ ∃ x ∈ R, (hypercubeGraph d).Adj x y) := by
  let U : Finset (Fin d → Bool) :=
    Finset.univ.filter fun y : Fin d → Bool ↦
      cubeWeight y = k + 1 ∧ ∃ x ∈ R, (hypercubeGraph d).Adj x y
  have hlower : ∀ x ∈ R, d - k ≤ #(U.filter fun y ↦ (hypercubeGraph d).Adj x y) := by
    intro x hxR
    have hxw : cubeWeight x = k := hR x hxR
    let Z : Finset (Fin d) := Finset.univ.filter fun i ↦ x i = false
    have hZ_card : Z.card = d - k := by
      have hpart : Z.card + (Finset.univ.filter fun i : Fin d ↦ x i = true).card = d := by
        have hdisj : Disjoint Z (Finset.univ.filter fun i : Fin d ↦ x i = true) := by
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          have h₁ := (Finset.mem_filter.mp hi₁).2
          have h₂ := (Finset.mem_filter.mp hi₂).2
          rw [h₁] at h₂
          cases h₂
        have hunion : Z ∪ (Finset.univ.filter fun i : Fin d ↦ x i = true) = Finset.univ := by
          ext i
          simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases x i <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
      rw [← cubeWeight_def, hxw] at hpart
      omega
    rw [← hZ_card]
    refine Finset.card_le_card_of_injOn (fun i ↦ Function.update x i true) ?_ ?_
    · intro i hiZ
      have hxi : x i = false := (Finset.mem_filter.mp (Finset.mem_coe.mp hiZ)).2
      have hadj : (hypercubeGraph d).Adj x (Function.update x i true) :=
        adj_hypercubeGraph_update x i (by simp [hxi])
      have hwt : cubeWeight (Function.update x i true) = k + 1 := by
        rw [cubeWeight_update_true hxi, hxw]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt, x, hxR, hadj⟩, hadj⟩)
    · intro i₁ hi₁ i₂ _ heq
      by_contra hne
      have hx₁ : x i₁ = false := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
      have hval := congrFun heq i₁
      simp [Function.update_self, Function.update_of_ne hne, hx₁] at hval
  have hupper : ∀ y ∈ U, #(R.filter fun x ↦ (hypercubeGraph d).Adj x y) ≤ k + 1 := by
    intro y hyU
    have hyw : cubeWeight y = k + 1 := (Finset.mem_filter.mp hyU).2.1
    let O : Finset (Fin d) := Finset.univ.filter fun i ↦ y i = true
    have hO_card : O.card = k + 1 := by
      rw [← cubeWeight_def]
      exact hyw
    have hsub : R.filter (fun x ↦ (hypercubeGraph d).Adj x y) ⊆
        O.image (fun i ↦ Function.update y i false) := by
      intro x hx
      obtain ⟨hxR, hxy⟩ := Finset.mem_filter.mp hx
      obtain ⟨i, hxeq⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hxy.symm
      cases hyi : y i
      · exfalso
        have hwt : cubeWeight x = k + 2 := by
          rw [hxeq]
          simpa [hyi, hyw] using cubeWeight_update_true hyi
        have hxk := hR x hxR
        omega
      · refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩, ?_⟩
        simpa [hyi] using hxeq.symm
    calc
      #(R.filter fun x ↦ (hypercubeGraph d).Adj x y)
          ≤ #(O.image fun i ↦ Function.update y i false) := Finset.card_le_card hsub
      _ ≤ O.card := Finset.card_image_le
      _ = k + 1 := hO_card
  calc
    (d - k) * R.card = ∑ _x ∈ R, (d - k) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ R, #(U.filter fun y ↦ (hypercubeGraph d).Adj x y) := Finset.sum_le_sum hlower
    _ = ∑ x ∈ R, ∑ y ∈ U, if (hypercubeGraph d).Adj x y then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.card_filter]
    _ = ∑ y ∈ U, ∑ x ∈ R, if (hypercubeGraph d).Adj x y then 1 else 0 := Finset.sum_comm
    _ = ∑ y ∈ U, #(R.filter fun x ↦ (hypercubeGraph d).Adj x y) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.card_filter]
    _ ≤ ∑ _y ∈ U, (k + 1) := Finset.sum_le_sum hupper
    _ = (k + 1) * U.card := by simp [Nat.mul_comm]

/-- Consecutive-layer Hall injection in `hypercubeGraph d`: whenever `2 * k + 1 ≤ d`, there exists
a map `f : (Fin d → Bool) → (Fin d → Bool)` injective on weight layer `k` that maps every
weight-`k` vertex to an adjacent weight-`(k + 1)` vertex. -/
theorem exists_injective_adj_hypercubeGraph_cubeWeight_succ {d k : ℕ} (hk : 2 * k + 1 ≤ d) :
    ∃ f : (Fin d → Bool) → (Fin d → Bool),
      Set.InjOn f {x | cubeWeight x = k} ∧
      ∀ x : Fin d → Bool, cubeWeight x = k →
        cubeWeight (f x) = k + 1 ∧ (hypercubeGraph d).Adj x (f x) := by
  let W : Finset (Fin d → Bool) := Finset.univ.filter fun x ↦ cubeWeight x = k
  let cand : {x // x ∈ W} → Finset (Fin d → Bool) := fun x ↦
    Finset.univ.filter fun y ↦ cubeWeight y = k + 1 ∧ (hypercubeGraph d).Adj x.1 y
  have hcand : ∀ s : Finset {x // x ∈ W}, s.card ≤ (s.biUnion cand).card := by
    intro s
    let R : Finset (Fin d → Bool) := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hR_card : R.card = s.card := Finset.card_map _
    have hR_wt : ∀ x ∈ R, cubeWeight x = k := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp u.2).2
    have hbi : s.biUnion cand =
        Finset.univ.filter fun y : Fin d → Bool ↦
          cubeWeight y = k + 1 ∧ ∃ x ∈ R, (hypercubeGraph d).Adj x y := by
      ext y
      simp only [cand, R, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨u, hus, hyw, hadj⟩
        exact ⟨hyw, u.1, ⟨u, hus, rfl⟩, hadj⟩
      · rintro ⟨hyw, _, ⟨u, hus, rfl⟩, hadj⟩
        exact ⟨u, hus, hyw, hadj⟩
    have hmul := mul_card_le_mul_card_cubeWeight_succ_neighbors (by omega : k ≤ d) hR_wt
    rw [← hbi, hR_card] at hmul
    have hdeg : (k + 1) * s.card ≤ (d - k) * s.card :=
      Nat.mul_le_mul_right s.card (by omega)
    exact Nat.le_of_mul_le_mul_left (hdeg.trans hmul) (by omega)
  obtain ⟨g, hg_inj, hg_mem⟩ := HallMarriageTheorem.hall_hard_inductive hcand
  refine ⟨fun x ↦ if hx : x ∈ W then g ⟨x, hx⟩ else x, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx₁W : x₁ ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁⟩
    have hx₂W : x₂ ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂⟩
    simp only [hx₁W, hx₂W, ↓reduceDIte] at heq
    exact congrArg Subtype.val (hg_inj heq)
  · intro x hx
    have hxW : x ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    simp only [hxW, ↓reduceDIte]
    exact (Finset.mem_filter.mp (hg_mem ⟨x, hxW⟩)).2

end ConsecutiveLayerShadow

section BollobasLeader

private lemma two_mul_levelSum_gt_two_pow_of_le_two_mul {d k : ℕ} (h2k : d ≤ 2 * k) :
    2 ^ d < 2 * levelSum d (k + 1) := by
  by_cases hkd : d ≤ k
  · have hsub : Finset.range (d + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (by omega)
    have hle : 2 ^ d ≤ levelSum d (k + 1) := by
      rw [← Nat.sum_range_choose d, levelSum_def]
      exact Finset.sum_le_sum_of_subset hsub
    have hpos : 0 < 2 ^ d := by positivity
    omega
  · push Not at hkd
    have hsplit : 2 ^ d = levelSum d (k + 1) + ∑ j ∈ Finset.Ico (k + 1) (d + 1), d.choose j := by
      rw [← Nat.sum_range_choose d, levelSum_def,
        ← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ d + 1)]
    have htail : ∑ j ∈ Finset.Ico (k + 1) (d + 1), d.choose j ≤ levelSum d k := by
      rw [levelSum_def]
      have hmap : ∑ j ∈ Finset.Ico (k + 1) (d + 1), d.choose j =
          ∑ i ∈ (Finset.Ico (k + 1) (d + 1)).image (fun j ↦ d - j), d.choose i := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          exact (Nat.choose_symm (by omega : j ≤ d)).symm
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
          dsimp only at heq
          omega
      rw [hmap]
      refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    have hpos : 0 < d.choose k := Nat.choose_pos (by omega)
    have hsucc : levelSum d (k + 1) = levelSum d k + d.choose k := levelSum_succ d k
    omega

private lemma two_mul_levelSum_odd (k : ℕ) :
    2 * levelSum (2 * k + 1) (k + 1) = 2 ^ (2 * k + 1) := by
  have hsplit : 2 ^ (2 * k + 1) =
      levelSum (2 * k + 1) (k + 1) +
        ∑ j ∈ Finset.Ico (k + 1) (2 * k + 2), (2 * k + 1).choose j := by
    rw [← Nat.sum_range_choose (2 * k + 1), levelSum_def,
      ← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ 2 * k + 2)]
  have hbij : ∑ j ∈ Finset.Ico (k + 1) (2 * k + 2), (2 * k + 1).choose j =
      levelSum (2 * k + 1) (k + 1) := by
    rw [levelSum_def]
    refine Finset.sum_bij (fun j _ ↦ 2 * k + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨2 * k + 1 - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact (Nat.choose_symm (by omega : j ≤ 2 * k + 1)).symm
  omega

private lemma two_mul_levelSum_even_add_choose (k : ℕ) :
    2 * (levelSum (2 * (k + 1)) (k + 1) + (2 * k + 1).choose k) = 2 ^ (2 * (k + 1)) := by
  have hsplit : 2 ^ (2 * (k + 1)) =
      levelSum (2 * (k + 1)) (k + 1) + (2 * (k + 1)).choose (k + 1) +
        ∑ j ∈ Finset.Ico (k + 2) (2 * (k + 1) + 1), (2 * (k + 1)).choose j := by
    rw [← Nat.sum_range_choose (2 * (k + 1)),
      ← Finset.sum_range_add_sum_Ico _ (by omega : k + 2 ≤ 2 * (k + 1) + 1),
      Finset.sum_range_succ, levelSum_def]
  have hbij : ∑ j ∈ Finset.Ico (k + 2) (2 * (k + 1) + 1), (2 * (k + 1)).choose j =
      levelSum (2 * (k + 1)) (k + 1) := by
    rw [levelSum_def]
    refine Finset.sum_bij (fun j _ ↦ 2 * (k + 1) - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨2 * (k + 1) - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact (Nat.choose_symm (by omega : j ≤ 2 * (k + 1))).symm
  have hcentral : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
    have hpascal : (2 * (k + 1)).choose (k + 1) =
        (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
      Nat.choose_succ_succ (2 * k + 1) k
    have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      have h := (Nat.choose_symm (n := 2 * k + 1) (k := k + 1) (by omega)).symm
      simpa [show 2 * k + 1 - (k + 1) = k by omega] using h
    omega
  omega

private lemma card_setClosedNeighborFinset_simplicialSegment_partial_layer
    {d w s : ℕ} (hw1 : 1 ≤ w) (hs_lo : levelSum d w ≤ s) (hs_hi : s ≤ levelSum d (w + 1)) :
    let R := (simplicialSegment d s).filter fun x ↦ cubeWeight x = w
    R.card = s - levelSum d w ∧
      levelSum d (w + 1) +
        #(Finset.univ.filter fun y : Fin d → Bool ↦
          cubeWeight y = w + 1 ∧ ∃ x ∈ R, (hypercubeGraph d).Adj x y) ≤
        #(setClosedNeighborFinset (hypercubeGraph d) (simplicialSegment d s)) := by
  intro R
  let W_lt : Finset (Fin d → Bool) := Finset.univ.filter fun x ↦ cubeWeight x < w
  let W_le : Finset (Fin d → Bool) := Finset.univ.filter fun x ↦ cubeWeight x < w + 1
  let U : Finset (Fin d → Bool) :=
    Finset.univ.filter fun y : Fin d → Bool ↦
      cubeWeight y = w + 1 ∧ ∃ x ∈ R, (hypercubeGraph d).Adj x y
  have hseg_lt : W_lt = simplicialSegment d (levelSum d w) :=
    (simplicialSegment_levelSum d w).symm
  have hseg_le : W_le = simplicialSegment d (levelSum d (w + 1)) :=
    (simplicialSegment_levelSum d (w + 1)).symm
  have hsub_lt : W_lt ⊆ simplicialSegment d s := by
    rw [hseg_lt]
    exact simplicialSegment_mono hs_lo
  have hsub_le : simplicialSegment d s ⊆ W_le := by
    rw [hseg_le]
    exact simplicialSegment_mono hs_hi
  have hdisj_WR : Disjoint W_lt R := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h₁ := (Finset.mem_filter.mp hx₁).2
    have h₂ := (Finset.mem_filter.mp hx₂).2
    omega
  have hunion_WR : W_lt ∪ R = simplicialSegment d s := by
    ext x
    simp only [W_lt, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hxw | ⟨hxs, _⟩)
      · exact hsub_lt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩)
      · exact hxs
    · intro hxs
      have hle : cubeWeight x < w + 1 := (Finset.mem_filter.mp (hsub_le hxs)).2
      by_cases hlt : cubeWeight x < w
      · exact Or.inl hlt
      · exact Or.inr ⟨hxs, by omega⟩
  have hs_le_pow : s ≤ 2 ^ d := hs_hi.trans (levelSum_le_two_pow d (w + 1))
  have hR_card : R.card = s - levelSum d w := by
    have h1 : W_lt.card + R.card = s := by
      rw [← Finset.card_union_of_disjoint hdisj_WR, hunion_WR, card_simplicialSegment hs_le_pow]
    have h2 : W_lt.card = levelSum d w := by
      rw [hseg_lt, card_simplicialSegment (levelSum_le_two_pow d w)]
    omega
  have hWle_sub : W_le ⊆ setClosedNeighborFinset (hypercubeGraph d) (simplicialSegment d s) := by
    intro y hy
    have hyw : cubeWeight y < w + 1 := (Finset.mem_filter.mp hy).2
    rw [mem_setClosedNeighborFinset (hypercubeGraph d)]
    by_cases hlt : cubeWeight y < w
    · exact Or.inl (hsub_lt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    · have : cubeWeight y = w := by omega
      obtain ⟨i, hyi⟩ := cubeWeight_pos_iff.mp (by omega : 0 < cubeWeight y)
      let x := Function.update y i false
      have hxw : cubeWeight x < w := by
        have h : cubeWeight x + 1 = cubeWeight y := cubeWeight_update_false hyi
        omega
      have hx_mem : x ∈ simplicialSegment d s :=
        hsub_lt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩)
      have hadj : (hypercubeGraph d).Adj x y :=
        (adj_hypercubeGraph_update y i (by simp [hyi])).symm
      exact Or.inr ⟨x, hx_mem, hadj⟩
  have hU_sub : U ⊆ setClosedNeighborFinset (hypercubeGraph d) (simplicialSegment d s) := by
    intro y hy
    obtain ⟨_, x, hxR, hadj⟩ := (Finset.mem_filter.mp hy).2
    exact (mem_setClosedNeighborFinset (hypercubeGraph d)).mpr
      (Or.inr ⟨x, (Finset.mem_filter.mp hxR).1, hadj⟩)
  have hdisj_Wle_U : Disjoint W_le U := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have h₁ := (Finset.mem_filter.mp hy₁).2
    have h₂ := (Finset.mem_filter.mp hy₂).2.1
    omega
  have hWle_card : W_le.card = levelSum d (w + 1) := by
    rw [hseg_le, card_simplicialSegment (levelSum_le_two_pow d (w + 1))]
  refine ⟨hR_card, ?_⟩
  calc
    levelSum d (w + 1) + U.card = (W_le ∪ U).card := by
      rw [Finset.card_union_of_disjoint hdisj_Wle_U, hWle_card]
    _ ≤ #(setClosedNeighborFinset (hypercubeGraph d) (simplicialSegment d s)) :=
      Finset.card_le_card (Finset.union_subset hWle_sub hU_sub)

private lemma cubeWeight_cons {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    cubeWeight (Fin.cons b u) = cubeWeight u + b.toNat := by
  have heq : Fin.cons b u = Fin.insertNth (α := fun _ ↦ Bool) 0 b u := by
    ext i
    cases i using Fin.cases <;> simp
  rw [heq, cubeWeight_insertNth]

private lemma even_mid_layer_shadow_card_ge {k s : ℕ}
    (hs_hi : s ≤ levelSum (2 * (k + 1)) (k + 1) + (2 * k + 1).choose k)
    (hR_card :
      #((simplicialSegment (2 * (k + 1)) s).filter fun x ↦ cubeWeight x = k + 1) =
        s - levelSum (2 * (k + 1)) (k + 1)) :
    let R := (simplicialSegment (2 * (k + 1)) s).filter fun x ↦ cubeWeight x = k + 1
    R.card ≤ #(Finset.univ.filter fun y : Fin (2 * (k + 1)) → Bool ↦
      cubeWeight y = k + 2 ∧ ∃ x ∈ R, (hypercubeGraph (2 * (k + 1))).Adj x y) := by
  intro R
  let consTrue : (Fin (2 * k + 1) → Bool) → (Fin ((2 * k + 1) + 1) → Bool) :=
    Fin.cons (α := fun _ ↦ Bool) true
  have hcons_inj : Function.Injective consTrue := fun u₁ u₂ h ↦ by
    simpa [consTrue] using congrArg Fin.tail h
  have h_zero_true : ∀ x ∈ R, x 0 = true := by
    intro x hxR
    by_contra hx0
    have hx0_false : x 0 = false := Bool.eq_false_iff.mpr hx0
    let Wk : Finset (Fin (2 * k + 1) → Bool) := Finset.univ.filter fun u ↦ cubeWeight u = k
    let T : Finset (Fin ((2 * k + 1) + 1) → Bool) := Wk.image consTrue
    have hT_card : T.card = (2 * k + 1).choose k := by
      rw [Finset.card_image_of_injective Wk hcons_inj, card_filter_cubeWeight_eq]
    have hT_sub : T ⊆ R := by
      intro z hz
      obtain ⟨u, huW, rfl⟩ := Finset.mem_image.mp hz
      have huw : cubeWeight u = k := (Finset.mem_filter.mp huW).2
      have hzw : cubeWeight (consTrue u) = k + 1 := by
        simpa [consTrue, huw] using cubeWeight_cons true u
      have hlt : simplicialLt (consTrue u) x := by
        rw [simplicialLt_def]
        refine Or.inr ⟨hzw.trans (Finset.mem_filter.mp hxR).2.symm, 0, ?_, rfl, hx0_false⟩
        intro j hj
        exact (Fin.not_lt_zero j hj).elim
      have hz_seg : consTrue u ∈ simplicialSegment (2 * (k + 1)) s :=
        isDownwardClosed_simplicialSegment (Finset.mem_filter.mp hxR).1
          ((simplicialLe_def (consTrue u) x).mpr (Or.inr hlt))
      exact Finset.mem_filter.mpr ⟨hz_seg, hzw⟩
    have hx_not_T : x ∉ T := by
      intro hxT
      obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp hxT
      have h0 : consTrue u 0 = true := rfl
      rw [hu_eq, hx0_false] at h0
      cases h0
    have hcard_ins : T.card + 1 ≤ R.card := by
      rw [← Finset.card_insert_of_notMem hx_not_T]
      exact Finset.card_le_card (Finset.insert_subset hxR hT_sub)
    rw [hT_card, hR_card] at hcard_ins
    omega
  let R' : Finset (Fin (2 * k + 1) → Bool) := R.image Fin.tail
  have hR'_inj : Set.InjOn (Fin.tail : (Fin ((2 * k + 1) + 1) → Bool) → _) R := by
    intro x₁ hx₁ x₂ hx₂ htail
    have hx₁0 : x₁ 0 = true := h_zero_true x₁ hx₁
    have hx₂0 : x₂ 0 = true := h_zero_true x₂ hx₂
    rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, hx₁0, hx₂0, htail]
  have hR'_card : R'.card = R.card := Finset.card_image_of_injOn hR'_inj
  have hR'_wt : ∀ u ∈ R', cubeWeight u = k := by
    intro u hu
    obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hu
    have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    have hwt := cubeWeight_cons (x 0) (Fin.tail x)
    rw [hcons, (Finset.mem_filter.mp hxR).2, h_zero_true x hxR] at hwt
    simpa using hwt.symm
  let U' : Finset (Fin (2 * k + 1) → Bool) :=
    Finset.univ.filter fun v : Fin (2 * k + 1) → Bool ↦
      cubeWeight v = k + 1 ∧ ∃ u ∈ R', (hypercubeGraph (2 * k + 1)).Adj u v
  have hmul := mul_card_le_mul_card_cubeWeight_succ_neighbors (d := 2 * k + 1) (k := k)
    (by omega) hR'_wt
  have hsub_n : 2 * k + 1 - k = k + 1 := by omega
  rw [hsub_n, hR'_card] at hmul
  have hU'_ge : R.card ≤ U'.card := Nat.le_of_mul_le_mul_left hmul (by omega)
  let U : Finset (Fin (2 * (k + 1)) → Bool) :=
    Finset.univ.filter fun y : Fin (2 * (k + 1)) → Bool ↦
      cubeWeight y = k + 2 ∧ ∃ x ∈ R, (hypercubeGraph (2 * (k + 1))).Adj x y
  have hsub_U : U'.image consTrue ⊆ U := by
    intro y hy
    obtain ⟨v, hvU', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hvw, u, huR', hadj_uv⟩ := (Finset.mem_filter.mp hvU').2
    obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp huR'
    have hx_eq : consTrue (Fin.tail x) = x := by
      simpa [consTrue, h_zero_true x hxR] using Fin.cons_self_tail x
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, x, hxR, ?_⟩
    · simpa [consTrue, hvw] using cubeWeight_cons true v
    · rw [← hx_eq]
      obtain ⟨j, hj_ne, hj_eq⟩ := hypercubeGraph_adj.mp hadj_uv
      refine hypercubeGraph_adj.mpr ⟨j.succ, by simpa [consTrue] using hj_ne, fun i hi ↦ ?_⟩
      cases i using Fin.cases with
      | zero => rfl
      | succ r => exact hj_eq r (fun h ↦ hi (congrArg Fin.succ h))
  calc
    R.card ≤ U'.card := hU'_ge
    _ = (U'.image consTrue).card := (Finset.card_image_of_injective U' hcons_inj).symm
    _ ≤ U.card := Finset.card_le_card hsub_U

/-- **Bollobás–Leader hypercube matching isoperimetric inequality** (`Finset (Sym2 _)` form): if
`A ⊆ V(Q_d)` satisfies
`(A.card : ℝ) = (∑ i ∈ Finset.range (k + 1), (d.choose i : ℝ)) + t * (d.choose (k + 1) : ℝ)` and
`(A.card : ℝ) ≤ (2 : ℝ) ^ d / 2` with `0 ≤ t < 1`, then `(hypercubeGraph d).edgeBoundaryFinset A`
contains pairwise vertex-disjoint cross-cut edges `F` with
`(1 - t) * (d.choose k : ℝ) + t * (d.choose (k + 1) : ℝ) ≤ (F.card : ℝ)`. -/
theorem exists_disjoint_edgeBoundaryFinset_hypercubeGraph {d k : ℕ} {t : ℝ}
    {A : Finset (Fin d → Bool)} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hA_eq : (A.card : ℝ) =
      (∑ i ∈ Finset.range (k + 1), (d.choose i : ℝ)) + t * (d.choose (k + 1) : ℝ))
    (hA_le : (A.card : ℝ) ≤ (2 : ℝ) ^ d / 2) :
    ∃ F : Finset (Sym2 (Fin d → Bool)),
      F ⊆ (hypercubeGraph d).edgeBoundaryFinset A ∧
      (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
        Disjoint (e₁ : Set (Fin d → Bool)) (e₂ : Set (Fin d → Bool))) ∧
      (1 - t) * (d.choose k : ℝ) + t * (d.choose (k + 1) : ℝ) ≤ (F.card : ℝ) := by
  have hsum_cast : (∑ i ∈ Finset.range (k + 1), (d.choose i : ℝ)) = (levelSum d (k + 1) : ℝ) := by
    rw [levelSum_def, Nat.cast_sum]
  have ht_nonneg : 0 ≤ t * (d.choose (k + 1) : ℝ) :=
    mul_nonneg ht0 (Nat.cast_nonneg _)
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    subst hd_zero
    have h1 : (1 : ℝ) ≤ levelSum 0 (k + 1) := by
      have hge : 1 ≤ levelSum 0 (k + 1) := by
        rw [levelSum_def, Finset.sum_range_succ', Nat.choose_zero_right]
        exact Nat.le_add_left 1 _
      exact_mod_cast hge
    linarith [hA_eq, hsum_cast, hA_le]
  have h2A_le : 2 * A.card ≤ 2 ^ d := by
    have hR : (2 * (A.card : ℝ)) ≤ (2 : ℝ) ^ d := by linarith
    exact_mod_cast hR
  have hlevel_le_A : levelSum d (k + 1) ≤ A.card := by
    have hR : (levelSum d (k + 1) : ℝ) ≤ (A.card : ℝ) := by linarith [hA_eq, hsum_cast]
    exact_mod_cast hR
  have h2k1 : 2 * k + 1 ≤ d := by
    by_contra hnot
    have hgt := two_mul_levelSum_gt_two_pow_of_le_two_mul (by omega : d ≤ 2 * k)
    omega
  have hchoose_pos_k : 0 < d.choose k := Nat.choose_pos (by omega)
  have hchoose_pos_k1 : 0 < d.choose (k + 1) := Nat.choose_pos (by omega)
  have hchoose_rel : (k + 1) * d.choose (k + 1) = (d - k) * d.choose k := by
    have h := Nat.choose_succ_right_eq d k
    linarith
  have hchoose_mono : d.choose k ≤ d.choose (k + 1) := by
    have h1 : (k + 1) * d.choose k ≤ (d - k) * d.choose k :=
      Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (h1.trans hchoose_rel.symm.le) (by omega)
  let μ : ℝ := (1 - t) * (d.choose k : ℝ) + t * (d.choose (k + 1) : ℝ)
  let m : ℕ := ⌈μ⌉₊
  have hhall :
      ∀ S ⊆ A, m ≤ A.card - S.card + #(setClosedNeighborFinset (hypercubeGraph d) S \ A) := by
    intro S hSA
    let s : ℕ := S.card
    let N : ℕ := A.card - s + #(setClosedNeighborFinset (hypercubeGraph d) S \ A)
    suffices hμN : μ ≤ (N : ℝ) from Nat.ceil_le.mpr hμN
    have hsA : s ≤ A.card := Finset.card_le_card hSA
    have hs_pow : s ≤ 2 ^ d := by omega
    have hbound1 : (A.card : ℝ) - (s : ℝ) ≤ (N : ℝ) := by
      have hle : A.card - s ≤ N := Nat.le_add_right _ _
      have hcast : ((A.card - s : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_sub hsA] at hcast
      exact hcast
    have hbound2 :
        (#(setClosedNeighborFinset (hypercubeGraph d) (simplicialSegment d s)) : ℝ) - (s : ℝ) ≤
          (N : ℝ) := by
      have hharper :
          #(setClosedNeighborFinset (hypercubeGraph d) (simplicialSegment d s)) ≤
            #(setClosedNeighborFinset (hypercubeGraph d) S) :=
        card_setClosedNeighborFinset_simplicialSegment_le hs_pow rfl
      have hcov : setClosedNeighborFinset (hypercubeGraph d) S ⊆
          A ∪ (setClosedNeighborFinset (hypercubeGraph d) S \ A) := by
        intro y hy
        by_cases hyA : y ∈ A
        · exact Finset.mem_union.mpr (Or.inl hyA)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hy, hyA⟩))
      have hcov_card :
          #(setClosedNeighborFinset (hypercubeGraph d) S) ≤
            A.card + #(setClosedNeighborFinset (hypercubeGraph d) S \ A) :=
        (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have hnat :
          #(setClosedNeighborFinset (hypercubeGraph d) (simplicialSegment d s)) ≤ s + N := by
        have hsum : s + N = A.card + #(setClosedNeighborFinset (hypercubeGraph d) S \ A) := by
          omega
        omega
      have hR :
          (#(setClosedNeighborFinset (hypercubeGraph d) (simplicialSegment d s)) : ℝ) ≤
            (s : ℝ) + (N : ℝ) := by exact_mod_cast hnat
      linarith
    by_cases hs1 : s ≤ levelSum d k
    · have hs_cast : (s : ℝ) ≤ (levelSum d k : ℝ) := by exact_mod_cast hs1
      have hsucc_cast :
          (levelSum d (k + 1) : ℝ) = (levelSum d k : ℝ) + (d.choose k : ℝ) := by
        exact_mod_cast levelSum_succ d k
      have ht_ck : 0 ≤ t * (d.choose k : ℝ) := mul_nonneg ht0 (Nat.cast_nonneg _)
      dsimp only [μ]
      linarith [hbound1, hA_eq, hsum_cast, hsucc_cast]
    · push Not at hs1
      by_cases hs2 : s ≤ levelSum d (k + 1)
      · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have hs_eq_one : s = 1 := by
            rw [levelSum_zero] at hs1
            have h1 : levelSum d (0 + 1) = 1 := by simp [levelSum_def]
            rw [h1] at hs2
            omega
          have hN1 :
              #(setClosedNeighborFinset (hypercubeGraph d) (simplicialSegment d 1)) = 1 + d := by
            have hl1 : levelSum d 1 = 1 := by simp [levelSum_def]
            rw [← hl1,
              card_setClosedNeighborFinset_eq_add_card_setVertexBoundaryFinset (hypercubeGraph d),
              setVertexBoundaryFinset_simplicialSegment_levelSum (le_rfl : 1 ≤ 1),
              card_simplicialSegment (levelSum_le_two_pow d 1), hl1, Nat.choose_one_right]
          have hd_cast : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have hchoose0 : (d.choose 0 : ℝ) = 1 := by simp
          have hchoose1 : (d.choose 1 : ℝ) = (d : ℝ) := by simp
          have hN1_cast :
              (#(setClosedNeighborFinset (hypercubeGraph d) (simplicialSegment d s)) : ℝ) -
                (s : ℝ) = (d : ℝ) := by
            rw [hs_eq_one, hN1]
            push_cast
            ring
          dsimp only [μ]
          rw [hchoose0, hchoose1]
          nlinarith [hbound2, hN1_cast]
        · let R := (simplicialSegment d s).filter fun x ↦ cubeWeight x = k
          obtain ⟨hR_card, hN_low⟩ :=
            card_setClosedNeighborFinset_simplicialSegment_partial_layer hk_pos
              (by omega : levelSum d k ≤ s) hs2
          let r : ℕ := s - levelSum d k
          let U_card : ℕ :=
            #(Finset.univ.filter fun y : Fin d → Bool ↦
              cubeWeight y = k + 1 ∧ ∃ x ∈ R, (hypercubeGraph d).Adj x y)
          have hshadow : (d - k) * r ≤ (k + 1) * U_card := by
            have h := mul_card_le_mul_card_cubeWeight_succ_neighbors (by omega : k ≤ d)
              (R := R) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
            rw [hR_card] at h
            exact h
          have hcross_nat : d.choose (k + 1) * r ≤ d.choose k * U_card := by
            have hmul : (k + 1) * (d.choose (k + 1) * r) ≤ (k + 1) * (d.choose k * U_card) := by
              calc
                (k + 1) * (d.choose (k + 1) * r)
                    = ((k + 1) * d.choose (k + 1)) * r := (Nat.mul_assoc _ _ _).symm
                _ = ((d - k) * d.choose k) * r := by rw [hchoose_rel]
                _ = d.choose k * ((d - k) * r) := by ring
                _ ≤ d.choose k * ((k + 1) * U_card) := Nat.mul_le_mul_left _ hshadow
                _ = (k + 1) * (d.choose k * U_card) := by ring
            exact Nat.le_of_mul_le_mul_left hmul (by omega)
          have hck_pos : (0 : ℝ) < (d.choose k : ℝ) := by exact_mod_cast hchoose_pos_k
          have hU_real :
              (d.choose (k + 1) : ℝ) / (d.choose k : ℝ) * (r : ℝ) ≤ (U_card : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hck_pos, mul_comm (U_card : ℝ)]
            exact_mod_cast hcross_nat
          have hs_decomp : (s : ℝ) = (levelSum d k : ℝ) + (r : ℝ) := by
            have h : s = levelSum d k + r := by omega
            exact_mod_cast h
          have hsucc_cast :
              (levelSum d (k + 1) : ℝ) = (levelSum d k : ℝ) + (d.choose k : ℝ) := by
            exact_mod_cast levelSum_succ d k
          have hN_low_cast :
              (levelSum d (k + 1) : ℝ) + (U_card : ℝ) ≤
                (#(setClosedNeighborFinset (hypercubeGraph d) (simplicialSegment d s)) : ℝ) := by
            exact_mod_cast hN_low
          by_cases hr_le : (r : ℝ) ≤ t * (d.choose k : ℝ)
          · dsimp only [μ]
            linarith [hbound1, hA_eq, hsum_cast, hs_decomp, hsucc_cast]
          · push Not at hr_le
            have hratio_ge : 1 ≤ (d.choose (k + 1) : ℝ) / (d.choose k : ℝ) := by
              rw [one_le_div hck_pos]
              exact_mod_cast hchoose_mono
            have hprod :
                ((d.choose (k + 1) : ℝ) / (d.choose k : ℝ) - 1) * (t * (d.choose k : ℝ)) ≤
                  ((d.choose (k + 1) : ℝ) / (d.choose k : ℝ) - 1) * (r : ℝ) :=
              mul_le_mul_of_nonneg_left hr_le.le (by linarith)
            have hsimp_prod :
                ((d.choose (k + 1) : ℝ) / (d.choose k : ℝ) - 1) * (t * (d.choose k : ℝ)) =
                  t * (d.choose (k + 1) : ℝ) - t * (d.choose k : ℝ) := by
              field_simp [hck_pos.ne']
            dsimp only [μ]
            linarith [hbound2, hN_low_cast, hU_real, hs_decomp, hsucc_cast, hprod, hsimp_prod]
      · push Not at hs2
        have hnot_odd : d ≠ 2 * k + 1 := by
          intro hodd
          have heq := two_mul_levelSum_odd k
          rw [← hodd] at heq
          omega
        have h2k2 : 2 * k + 2 ≤ d := by omega
        have hs_lt_k2 : s < levelSum d (k + 2) := by
          have hR : (A.card : ℝ) < (levelSum d (k + 2) : ℝ) := by
            have hsucc2 :
                (levelSum d (k + 2) : ℝ) =
                  (levelSum d (k + 1) : ℝ) + (d.choose (k + 1) : ℝ) := by
              exact_mod_cast levelSum_succ d (k + 1)
            have hck1_pos : (0 : ℝ) < (d.choose (k + 1) : ℝ) := by exact_mod_cast hchoose_pos_k1
            nlinarith [hA_eq, hsum_cast, hsucc2]
          have hAlt : A.card < levelSum d (k + 2) := by exact_mod_cast hR
          omega
        let R' := (simplicialSegment d s).filter fun x ↦ cubeWeight x = k + 1
        obtain ⟨hR'_card, hN'_low⟩ :=
          card_setClosedNeighborFinset_simplicialSegment_partial_layer
            (by omega : 1 ≤ k + 1) (by omega : levelSum d (k + 1) ≤ s)
            (by omega : s ≤ levelSum d (k + 2))
        let U'_card : ℕ :=
          #(Finset.univ.filter fun y : Fin d → Bool ↦
            cubeWeight y = k + 2 ∧ ∃ x ∈ R', (hypercubeGraph d).Adj x y)
        have hU'_ge : s - levelSum d (k + 1) ≤ U'_card := by
          by_cases h2k3 : 2 * k + 3 ≤ d
          · have hmul := mul_card_le_mul_card_cubeWeight_succ_neighbors
              (by omega : k + 1 ≤ d) (R := R') (fun x hx ↦ (Finset.mem_filter.mp hx).2)
            have hdeg : (k + 2) * R'.card ≤ (d - (k + 1)) * R'.card :=
              Nat.mul_le_mul_right _ (by omega)
            rw [← hR'_card]
            exact Nat.le_of_mul_le_mul_left (hdeg.trans hmul) (by omega)
          · have hd_even : d = 2 * (k + 1) := by omega
            subst hd_even
            have hm_le : s ≤ levelSum (2 * (k + 1)) (k + 1) + (2 * k + 1).choose k := by
              have heven := two_mul_levelSum_even_add_choose k
              omega
            rw [← hR'_card]
            exact even_mid_layer_shadow_card_ge hm_le hR'_card
        have hN_ge_nat :
            s + d.choose (k + 1) ≤
              #(setClosedNeighborFinset (hypercubeGraph d) (simplicialSegment d s)) := by
          have hsucc2 : levelSum d (k + 2) = levelSum d (k + 1) + d.choose (k + 1) :=
            levelSum_succ d (k + 1)
          change levelSum d (k + 2) + U'_card ≤ _ at hN'_low
          omega
        have hN_ge_real : (d.choose (k + 1) : ℝ) ≤ (N : ℝ) := by
          have hcast :
              (s : ℝ) + (d.choose (k + 1) : ℝ) ≤
                (#(setClosedNeighborFinset (hypercubeGraph d) (simplicialSegment d s)) : ℝ) := by
            exact_mod_cast hN_ge_nat
          linarith [hbound2]
        have hmono_real : (d.choose k : ℝ) ≤ (d.choose (k + 1) : ℝ) := by
          exact_mod_cast hchoose_mono
        dsimp only [μ]
        nlinarith
  obtain ⟨F, hF_sub, hF_disj, hmF⟩ := exists_disjoint_edgeBoundaryFinset_of_hall_defect hhall
  refine ⟨F, hF_sub, hF_disj, ?_⟩
  calc
    μ ≤ (m : ℝ) := Nat.le_ceil μ
    _ ≤ (F.card : ℝ) := by exact_mod_cast hmF

/-- **Bollobás–Leader hypercube matching isoperimetric inequality** (`Subgraph.IsMatching` form):
if `A ⊆ V(Q_d)` satisfies
`(A.card : ℝ) = (∑ i ∈ Finset.range (k + 1), (d.choose i : ℝ)) + t * (d.choose (k + 1) : ℝ)` and
`(A.card : ℝ) ≤ (2 : ℝ) ^ d / 2` with `0 ≤ t < 1`, then `hypercubeGraph d` contains a matching
subgraph `M` whose edges all cross `(A, Aᶜ)` with
`(1 - t) * (d.choose k : ℝ) + t * (d.choose (k + 1) : ℝ) ≤ (M.edgeSet.ncard : ℝ)`. -/
theorem exists_isMatching_crossing_hypercubeGraph {d k : ℕ} {t : ℝ}
    {A : Finset (Fin d → Bool)} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hA_eq : (A.card : ℝ) =
      (∑ i ∈ Finset.range (k + 1), (d.choose i : ℝ)) + t * (d.choose (k + 1) : ℝ))
    (hA_le : (A.card : ℝ) ≤ (2 : ℝ) ^ d / 2) :
    ∃ M : (hypercubeGraph d).Subgraph, M.IsMatching ∧
      (∀ ⦃u v : Fin d → Bool⦄, M.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)) ∧
      (1 - t) * (d.choose k : ℝ) + t * (d.choose (k + 1) : ℝ) ≤ (M.edgeSet.ncard : ℝ) := by
  obtain ⟨F, hF_sub, hF_disj, hF_card⟩ :=
    exists_disjoint_edgeBoundaryFinset_hypercubeGraph ht0 ht1 hA_eq hA_le
  obtain ⟨M, hM, hcross, hm⟩ :=
    (exists_isMatching_crossing_iff_subset_edgeBoundaryFinset A F.card).mpr
      ⟨F, hF_sub, hF_disj, le_rfl⟩
  refine ⟨M, hM, hcross, hF_card.trans ?_⟩
  exact_mod_cast hm

end BollobasLeader

section Witnesses

/-- Concrete positive realization on `Q₃`: on the radius-`1` Hamming ball
`B₁ = {x : Fin 3 → Bool | cubeWeight x ≤ 1}` of cardinality `4 = 2 ^ 3 / 2`, the edge boundary
`(hypercubeGraph 3).edgeBoundaryFinset B₁` contains `3` pairwise vertex-disjoint edges. -/
theorem exists_disjoint_edgeBoundaryFinset_hypercubeGraph_three :
    let B₁ : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ cubeWeight x ≤ 1
    B₁.card = 4 ∧
      ∃ F : Finset (Sym2 (Fin 3 → Bool)),
        F ⊆ (hypercubeGraph 3).edgeBoundaryFinset B₁ ∧
        (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
          Disjoint (e₁ : Set (Fin 3 → Bool)) (e₂ : Set (Fin 3 → Bool))) ∧
        3 ≤ F.card := by
  intro B₁
  have hB₁_eq : B₁ = simplicialSegment 3 (levelSum 3 2) := by
    rw [simplicialSegment_levelSum]
    ext x
    simp [B₁]
  have hcard : B₁.card = 4 := by
    rw [hB₁_eq, card_simplicialSegment (levelSum_le_two_pow 3 2), levelSum_def]
    decide
  refine ⟨hcard, ?_⟩
  obtain ⟨F, hF_sub, hF_disj, hF_card⟩ :=
    exists_disjoint_edgeBoundaryFinset_hypercubeGraph (d := 3) (k := 1) (t := 0) (A := B₁)
      le_rfl zero_lt_one
      (by
        rw [hcard]
        norm_num [Finset.sum_range_succ])
      (by
        rw [hcard]
        norm_num)
  refine ⟨F, hF_sub, hF_disj, ?_⟩
  have hc1 : (3 : ℕ).choose 1 = 3 := by decide
  have hc2 : (3 : ℕ).choose 2 = 3 := by decide
  rw [hc1, hc2] at hF_card
  norm_num at hF_card
  exact hF_card

/-- Sharpness of the Bollobás–Leader lower bound on `Q₃`: for the radius-`1` Hamming ball
`B₁ = {x : Fin 3 → Bool | cubeWeight x ≤ 1}` (`|B₁| = 4`, `k = 1`, `t = 0`), every family
`F ⊆ (hypercubeGraph 3).edgeBoundaryFinset B₁` of pairwise vertex-disjoint edges has `F.card ≤ 3`,
matching `(1 - 0) * 3.choose 1 + 0 = 3`. -/
theorem card_le_three_of_disjoint_edgeBoundaryFinset_ball_three
    {F : Finset (Sym2 (Fin 3 → Bool))}
    (hF_sub : F ⊆ (hypercubeGraph 3).edgeBoundaryFinset
      (Finset.univ.filter fun x : Fin 3 → Bool ↦ cubeWeight x ≤ 1))
    (hF_disj : ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
      Disjoint (e₁ : Set (Fin 3 → Bool)) (e₂ : Set (Fin 3 → Bool))) :
    F.card ≤ 3 := by
  let B₁ : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ cubeWeight x ≤ 1
  let W₂ : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ cubeWeight x = 2
  have hW₂_card : W₂.card = 3 := by
    rw [card_filter_cubeWeight_eq]
    decide
  have hout : ∀ e : {e // e ∈ F}, ∃ v : Fin 3 → Bool, v ∈ e.1 ∧ v ∉ B₁ ∧ v ∈ W₂ := by
    rintro ⟨e, heF⟩
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨huv, (⟨huB, hvB⟩ | ⟨hvB, huB⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp (hF_sub heF)
    · have hu_wt : cubeWeight u ≤ 1 := (Finset.mem_filter.mp huB).2
      have hv_wt : ¬ cubeWeight v ≤ 1 :=
        fun h ↦ hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hadj_wt := cubeWeight_adj huv
      have hv2 : cubeWeight v = 2 := by omega
      exact ⟨v, Sym2.mem_mk_right u v, hvB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩⟩
    · have hv_wt : cubeWeight v ≤ 1 := (Finset.mem_filter.mp hvB).2
      have hu_wt : ¬ cubeWeight u ≤ 1 :=
        fun h ↦ huB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hadj_wt := cubeWeight_adj huv
      have hu2 : cubeWeight u = 2 := by omega
      exact ⟨u, Sym2.mem_mk_left u v, huB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩⟩
  let outPt : {e // e ∈ F} → {v // v ∈ W₂} := fun e ↦
    ⟨(hout e).choose, (hout e).choose_spec.2.2⟩
  have hinj : Function.Injective outPt := by
    intro e₁ e₂ heq
    by_contra hne
    have hval : (hout e₁).choose = (hout e₂).choose := congrArg Subtype.val heq
    have hm₁ : (hout e₁).choose ∈ (e₁.1 : Set (Fin 3 → Bool)) := (hout e₁).choose_spec.1
    have hm₂ : (hout e₁).choose ∈ (e₂.1 : Set (Fin 3 → Bool)) := hval ▸ (hout e₂).choose_spec.1
    exact Set.disjoint_left.mp
      (hF_disj e₁.1 e₁.2 e₂.1 e₂.2 (fun h ↦ hne (Subtype.ext h))) hm₁ hm₂
  have hle : F.card ≤ W₂.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective outPt hinj
  omega

/-- Hypothesis sharpness of `(A.card : ℝ) ≤ 2 ^ d / 2` on `Q₃`: the radius-`2` Hamming ball
`B₂ = {x : Fin 3 → Bool | cubeWeight x ≤ 2}` has cardinality `7 = 3.choose 0 + 3.choose 1 +
3.choose 2` (`k = 2, t = 0`, where `(1 - 0) * 3.choose 2 = 3`), yet every family
`F ⊆ (hypercubeGraph 3).edgeBoundaryFinset B₂` of pairwise vertex-disjoint edges has `F.card ≤ 1`.
-/
theorem card_le_one_of_disjoint_edgeBoundaryFinset_radius_two_three :
    let B₂ : Finset (Fin 3 → Bool) := Finset.univ.filter fun x ↦ cubeWeight x ≤ 2
    B₂.card = 7 ∧
      ∀ {F : Finset (Sym2 (Fin 3 → Bool))},
        F ⊆ (hypercubeGraph 3).edgeBoundaryFinset B₂ →
        (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
          Disjoint (e₁ : Set (Fin 3 → Bool)) (e₂ : Set (Fin 3 → Bool))) →
        F.card ≤ 1 := by
  intro B₂
  have hB₂_eq : B₂ = simplicialSegment 3 (levelSum 3 3) := by
    rw [simplicialSegment_levelSum]
    ext x
    simp [B₂, Nat.lt_succ_iff]
  have hcard : B₂.card = 7 := by
    rw [hB₂_eq, card_simplicialSegment (levelSum_le_two_pow 3 3), levelSum_def]
    decide
  refine ⟨hcard, fun {F} hF_sub hF_disj ↦ ?_⟩
  let top : Fin 3 → Bool := fun _ ↦ true
  have hmem_top : ∀ e ∈ F, top ∈ (e : Set (Fin 3 → Bool)) := by
    intro e heF
    induction e using Sym2.ind with | _ u v =>
    have htop_eq : ∀ z : Fin 3 → Bool, z ∉ B₂ → z = top := by
      intro z hz
      have hgt : ¬ cubeWeight z ≤ 2 := fun h ↦ hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hle3 : cubeWeight z ≤ 3 := cubeWeight_le z
      have : cubeWeight z = 3 := by omega
      ext i
      by_contra hzi
      have hzf : z i = false := Bool.eq_false_iff.mpr hzi
      have hlt : #(Finset.univ.filter fun j : Fin 3 ↦ z j = true) <
          #(Finset.univ : Finset (Fin 3)) :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun h ↦ by
            have hi : i ∈ Finset.univ.filter fun j : Fin 3 ↦ z j = true :=
              h.symm ▸ Finset.mem_univ i
            simp [hzf] at hi⟩)
      rw [← cubeWeight_def, Finset.card_fin] at hlt
      omega
    obtain ⟨_, (⟨_, hvB⟩ | ⟨_, huB⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp (hF_sub heF)
    · rw [← htop_eq v hvB]
      exact Sym2.mem_mk_right u v
    · rw [← htop_eq u huB]
      exact Sym2.mem_mk_left u v
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  by_contra hne
  exact Set.disjoint_left.mp (hF_disj e₁ he₁ e₂ he₂ hne) (hmem_top e₁ he₁) (hmem_top e₂ he₂)

end Witnesses

end PaperLib.SimpleGraph
