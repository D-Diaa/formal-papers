/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.FavaronMatching
public import PaperLib.RingTheory.StanleyReisner.EdgeRingLocalization

import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.RingTheory.StanleyReisner.Bouquet

/-!
# Mahmoudi et al. Characterization of Cohen–Macaulay Very Well-Covered Graphs

Over a field `k` and a finite vertex type `V`, this module proves the
Mahmoudi–Mousivand–Crupi–Rinaldo–Terai–Yassemi characterization of Cohen–Macaulay very
well-covered graphs (2011, Lemma 3.1), building on
`PaperLib.Combinatorics.SimpleGraph.FavaronMatching` and
`PaperLib.RingTheory.StanleyReisner.EdgeRingLocalization`. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `SimpleGraph.IsVeryWellCoveredPartition`: the five structural conditions (a)–(e) on a vertex
  relabeling `e : Fin h ⊕ Fin h ≃ V` (`x_i = e (.inl i)`, `y_i = e (.inr i)`).

## Main results

* `SimpleGraph.IsVeryWellCoveredPartition.indepNum_eq`,
  `SimpleGraph.Iso.isVeryWellCoveredPartition_iff`: independence number `G.indepNum = h` and
  invariance of `IsVeryWellCoveredPartition` under graph isomorphism.
* `SimpleGraph.isCohenMacaulayGraph_of_isVeryWellCoveredPartition`,
  `SimpleGraph.exists_isVeryWellCoveredPartition_of_isCohenMacaulayGraph`,
  `SimpleGraph.isCohenMacaulayGraph_iff_exists_isVeryWellCoveredPartition`,
  `SimpleGraph.isCohenMacaulayGraph_iff_exists_isVeryWellCoveredPartition_of_card`:
  a finite very well-covered graph `G` is Cohen–Macaulay over `k` if and only if it admits a
  relabeling satisfying conditions (a)–(e).
* `SimpleGraph.isCohenMacaulayGraph_pathGraph_four_rat`,
  `SimpleGraph.isVeryWellCovered_completeBipartiteGraph_fin_two`,
  `SimpleGraph.not_exists_isVeryWellCoveredPartition_completeBipartiteGraph_fin_two`:
  concrete non-vacuity and separation witnesses on `P_4` and `C_4 ≅ K_{2,2}`.

## References

* M. Mahmoudi, A. Mousivand, M. Crupi, G. Rinaldo, N. Terai, and S. Yassemi,
  *Vertex decomposability and regularity of very well-covered graphs*,
  J. Pure Appl. Algebra **215** (2011), 2473–2480, `doi:10.1016/j.jpaa.2011.02.005`.
* R. H. Villarreal, *Cohen–Macaulay graphs*, Manuscripta Math. **66** (1990), 277–293,
  `doi:10.1007/bf02568497`.
* J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics **260**,
  Springer, London, 2011, `doi:10.1007/978-0-85729-106-6`.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, revised ed., Cambridge Studies in Advanced
  Mathematics **39**, Cambridge University Press, 1998, `doi:10.1017/cbo9780511608681`,
  ISBN 0-521-56674-6.
-/

public section

namespace SimpleGraph

/-! ### 1. Mahmoudi et al. Relabeling Condition (a)–(e) -/

section PartitionPredicate

universe u w
variable {V : Type u} {W : Type w}

/-- The Mahmoudi et al. (2011) Lemma 3.1 partition predicate on a vertex relabeling
`e : Fin h ⊕ Fin h ≃ V` of a simple graph `G` (`x_i = e (.inl i)`, `y_i = e (.inr i)`):
(a) `{x_i}` is a minimal vertex cover and `{y_i}` is a maximal independent set;
(b) `{x_i, y_i}` is an edge for all `i`;
(c) for distinct `i, j, k` and `z ∈ {x_i, y_i}`, `z ~ x_j` and `y_j ~ x_k` imply `z ~ x_k`;
(d) `x_i ~ y_j` implies `x_i ≁ x_j`;
(e) `x_i ~ y_j` implies `i ≤ j`. -/
def IsVeryWellCoveredPartition {h : ℕ} (G : SimpleGraph V) (e : Fin h ⊕ Fin h ≃ V) : Prop :=
  G.IsMinimalVertexCover (Set.range (e ∘ Sum.inl)) ∧
    Maximal G.IsIndepSet (Set.range (e ∘ Sum.inr)) ∧
    (∀ i : Fin h, G.Adj (e (.inl i)) (e (.inr i))) ∧
    (∀ ⦃i j k : Fin h⦄, i ≠ j → j ≠ k → i ≠ k →
      ∀ z : V, (z = e (.inl i) ∨ z = e (.inr i)) →
        G.Adj z (e (.inl j)) → G.Adj (e (.inr j)) (e (.inl k)) → G.Adj z (e (.inl k))) ∧
    (∀ i j : Fin h, G.Adj (e (.inl i)) (e (.inr j)) → ¬ G.Adj (e (.inl i)) (e (.inl j))) ∧
    (∀ i j : Fin h, G.Adj (e (.inl i)) (e (.inr j)) → i ≤ j)

/-- Definitional formula for `SimpleGraph.IsVeryWellCoveredPartition`. -/
theorem isVeryWellCoveredPartition_def {h : ℕ} (G : SimpleGraph V) (e : Fin h ⊕ Fin h ≃ V) :
    G.IsVeryWellCoveredPartition e =
      (G.IsMinimalVertexCover (Set.range (e ∘ Sum.inl)) ∧
        Maximal G.IsIndepSet (Set.range (e ∘ Sum.inr)) ∧
        (∀ i : Fin h, G.Adj (e (.inl i)) (e (.inr i))) ∧
        (∀ ⦃i j k : Fin h⦄, i ≠ j → j ≠ k → i ≠ k →
          ∀ z : V, (z = e (.inl i) ∨ z = e (.inr i)) →
            G.Adj z (e (.inl j)) → G.Adj (e (.inr j)) (e (.inl k)) → G.Adj z (e (.inl k))) ∧
        (∀ i j : Fin h, G.Adj (e (.inl i)) (e (.inr j)) → ¬ G.Adj (e (.inl i)) (e (.inl j))) ∧
        (∀ i j : Fin h, G.Adj (e (.inl i)) (e (.inr j)) → i ≤ j)) := (rfl)

/-- Logical characterization of `SimpleGraph.IsVeryWellCoveredPartition`. -/
@[simp, grind =]
theorem isVeryWellCoveredPartition_iff {h : ℕ} {G : SimpleGraph V} {e : Fin h ⊕ Fin h ≃ V} :
    G.IsVeryWellCoveredPartition e ↔
      G.IsMinimalVertexCover (Set.range (e ∘ Sum.inl)) ∧
        Maximal G.IsIndepSet (Set.range (e ∘ Sum.inr)) ∧
        (∀ i : Fin h, G.Adj (e (.inl i)) (e (.inr i))) ∧
        (∀ ⦃i j k : Fin h⦄, i ≠ j → j ≠ k → i ≠ k →
          ∀ z : V, (z = e (.inl i) ∨ z = e (.inr i)) →
            G.Adj z (e (.inl j)) → G.Adj (e (.inr j)) (e (.inl k)) → G.Adj z (e (.inl k))) ∧
        (∀ i j : Fin h, G.Adj (e (.inl i)) (e (.inr j)) → ¬ G.Adj (e (.inl i)) (e (.inl j))) ∧
        (∀ i j : Fin h, G.Adj (e (.inl i)) (e (.inr j)) → i ≤ j) := Iff.rfl

private lemma range_comp_inl_compl {h : ℕ} {U : Type*} (e : Fin h ⊕ Fin h ≃ U) :
    (Set.range (e ∘ Sum.inl))ᶜ = Set.range (e ∘ Sum.inr) := by
  ext v
  simp only [Set.mem_compl_iff, Set.mem_range, Function.comp_apply]
  constructor
  · intro hv
    cases hsym : e.symm v with
    | inl i => exact (hv ⟨i, by rw [← hsym, e.apply_symm_apply]⟩).elim
    | inr i => exact ⟨i, by rw [← hsym, e.apply_symm_apply]⟩
  · rintro ⟨i, rfl⟩ ⟨j, hj⟩
    exact Sum.inl_ne_inr (e.injective hj)

private lemma range_comp_inr_compl {h : ℕ} {U : Type*} (e : Fin h ⊕ Fin h ≃ U) :
    (Set.range (e ∘ Sum.inr))ᶜ = Set.range (e ∘ Sum.inl) := by
  rw [← range_comp_inl_compl e, compl_compl]

/-- Every independent set `S` meets each matched pair `{e (.inl i), e (.inr i)}` at most once, so
the pair-index map `Sum.elim id id ∘ e.symm` is injective on `S`. -/
private lemma injOn_partitionIdx_of_isIndepSet {h : ℕ} {G : SimpleGraph V}
    {e : Fin h ⊕ Fin h ≃ V} (hb : ∀ i : Fin h, G.Adj (e (.inl i)) (e (.inr i)))
    {S : Set V} (hS : G.IsIndepSet S) :
    Set.InjOn (Sum.elim id id ∘ e.symm) S := by
  intro u hu v hv huv
  rcases hu_eq : e.symm u with iu | iu <;> rcases hv_eq : e.symm v with iv | iv
  · have hi : iu = iv := by simpa [hu_eq, hv_eq] using huv
    exact e.symm.injective (hu_eq.trans (hi ▸ hv_eq.symm))
  · have hi : iu = iv := by simpa [hu_eq, hv_eq] using huv
    subst hi
    have hue : u = e (.inl iu) := by rw [← hu_eq, e.apply_symm_apply]
    have hve : v = e (.inr iu) := by rw [← hv_eq, e.apply_symm_apply]
    have hadj : G.Adj u v := hue ▸ hve ▸ hb iu
    exact (hS hu hv hadj.ne hadj).elim
  · have hi : iu = iv := by simpa [hu_eq, hv_eq] using huv
    subst hi
    have hue : u = e (.inr iu) := by rw [← hu_eq, e.apply_symm_apply]
    have hve : v = e (.inl iu) := by rw [← hv_eq, e.apply_symm_apply]
    have hadj : G.Adj u v := hue ▸ hve ▸ (hb iu).symm
    exact (hS hu hv hadj.ne hadj).elim
  · have hi : iu = iv := by simpa [hu_eq, hv_eq] using huv
    exact e.symm.injective (hu_eq.trans (hi ▸ hv_eq.symm))

/-- Any graph admitting a `SimpleGraph.IsVeryWellCoveredPartition` of parameter `h` has
independence number `h`. -/
theorem IsVeryWellCoveredPartition.indepNum_eq [Finite V] {h : ℕ} {G : SimpleGraph V}
    {e : Fin h ⊕ Fin h ≃ V} (hpart : G.IsVeryWellCoveredPartition e) :
    G.indepNum = h := by
  classical
  have hY : Maximal G.IsIndepSet (Set.range (e ∘ Sum.inr)) :=
    (isVeryWellCoveredPartition_iff.mp hpart).2.1
  have hb : ∀ i : Fin h, G.Adj (e (.inl i)) (e (.inr i)) :=
    (isVeryWellCoveredPartition_iff.mp hpart).2.2.1
  have hinj_r : Function.Injective (e ∘ Sum.inr) := e.injective.comp Sum.inr_injective
  let fY : Finset V := Finset.univ.image (e ∘ Sum.inr)
  have hfY_coe : (fY : Set V) = Set.range (e ∘ Sum.inr) := by ext v; simp [fY]
  have hfY_ind : G.IsIndepSet (fY : Set V) := hfY_coe ▸ hY.1
  have hfY_card : fY.card = h := by
    rw [Finset.card_image_of_injective _ hinj_r, Finset.card_fin]
  refine le_antisymm ?_ (hfY_card ▸ hfY_ind.card_le_indepNum)
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hinj_S : Set.InjOn (Sum.elim id id ∘ e.symm) (S : Set V) :=
    injOn_partitionIdx_of_isIndepSet hb hS.isIndepSet
  have hle : (S.image (Sum.elim id id ∘ e.symm)).card ≤ (Finset.univ : Finset (Fin h)).card :=
    Finset.card_le_univ _
  rw [Finset.card_image_of_injOn hinj_S, Finset.card_fin, hS.card_eq] at hle
  exact hle

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsVeryWellCoveredPartition`. -/
theorem Iso.isVeryWellCoveredPartition_iff {h : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    {e : Fin h ⊕ Fin h ≃ V} (φ : G ≃g H) :
    H.IsVeryWellCoveredPartition (e.trans φ.toEquiv) ↔ G.IsVeryWellCoveredPartition e := by
  simp only [SimpleGraph.isVeryWellCoveredPartition_iff]
  have hrange_inr :
      Set.range ((e.trans φ.toEquiv) ∘ Sum.inr) = φ '' Set.range (e ∘ Sum.inr) := by
    ext w
    simp [Set.mem_image, Set.mem_range]
  have hmax_iff : Maximal H.IsIndepSet (φ '' Set.range (e ∘ Sum.inr)) ↔
      Maximal G.IsIndepSet (Set.range (e ∘ Sum.inr)) := by
    have hinj : ∀ {S : Set V}, H.IsIndepSet (φ '' S) ↔ G.IsIndepSet S := fun {S} ↦ by
      refine ⟨fun hS x hx y hy hne hadj ↦ hS ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (φ.injective.ne hne)
          (φ.map_adj_iff.mpr hadj),
        fun hS x hx y hy hne hadj ↦ ?_⟩
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact hS hx' hy' (fun heq ↦ hne (congrArg φ heq)) (φ.map_adj_iff.mp hadj)
    refine ⟨fun hH ↦ ⟨hinj.mp hH.1, fun T hT hST v hv ↦ ?_⟩,
      fun hG ↦ ⟨hinj.mpr hG.1, fun T hT hST w hw ↦ ?_⟩⟩
    · have hmem := hH.2 (hinj.mpr hT) (Set.image_mono hST) (Set.mem_image_of_mem φ hv)
      obtain ⟨u, hu, huw⟩ := hmem
      exact (φ.injective huw) ▸ hu
    · have hT' : G.IsIndepSet (φ.symm '' T) := fun a ha b hb hne hadj ↦ by
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        exact hT ha' hb' (fun heq ↦ hne (congrArg φ.symm heq)) (φ.symm.map_adj_iff.mp hadj)
      have hST' : Set.range (e ∘ Sum.inr) ⊆ φ.symm '' T := fun v hv ↦
        ⟨φ v, hST (Set.mem_image_of_mem φ hv), φ.symm_apply_apply v⟩
      have hmem := hG.2 hT' hST' (Set.mem_image_of_mem φ.symm hw)
      exact ⟨φ.symm w, hmem, φ.apply_symm_apply w⟩
  have ha_iff : H.IsMinimalVertexCover (Set.range ((e.trans φ.toEquiv) ∘ Sum.inl)) ↔
      G.IsMinimalVertexCover (Set.range (e ∘ Sum.inl)) := by
    rw [← range_comp_inr_compl (e.trans φ.toEquiv), ← range_comp_inr_compl e,
      isMinimalVertexCover_compl_iff, isMinimalVertexCover_compl_iff, hrange_inr, hmax_iff]
  have hY_iff : Maximal H.IsIndepSet (Set.range ((e.trans φ.toEquiv) ∘ Sum.inr)) ↔
      Maximal G.IsIndepSet (Set.range (e ∘ Sum.inr)) := by
    rw [hrange_inr, hmax_iff]
  refine and_congr ha_iff (and_congr hY_iff (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · exact forall_congr' fun i ↦ φ.map_adj_iff
  · constructor
    · intro hH i j k hij hjk hik z hz hzj hjk'
      rcases hz with rfl | rfl
      · exact φ.map_adj_iff.mp (hH hij hjk hik (φ (e (.inl i))) (Or.inl rfl)
          (φ.map_adj_iff.mpr hzj) (φ.map_adj_iff.mpr hjk'))
      · exact φ.map_adj_iff.mp (hH hij hjk hik (φ (e (.inr i))) (Or.inr rfl)
          (φ.map_adj_iff.mpr hzj) (φ.map_adj_iff.mpr hjk'))
    · intro hG i j k hij hjk hik z hz hzj hjk'
      rcases hz with rfl | rfl
      · exact φ.map_adj_iff.mpr (hG hij hjk hik (e (.inl i)) (Or.inl rfl)
          (φ.map_adj_iff.mp hzj) (φ.map_adj_iff.mp hjk'))
      · exact φ.map_adj_iff.mpr (hG hij hjk hik (e (.inr i)) (Or.inr rfl)
          (φ.map_adj_iff.mp hzj) (φ.map_adj_iff.mp hjk'))
  · exact forall₂_congr fun i j ↦ imp_congr φ.map_adj_iff (not_congr φ.map_adj_iff)
  · exact forall₂_congr fun i j ↦ imp_congr φ.map_adj_iff Iff.rfl

end PartitionPredicate

/-! ### 2. Mahmoudi et al. Lemma 3.1 Equivalence -/

section MahmoudiCharacterization

universe u v
variable {V : Type u}

private lemma exists_subset_maximal_isIndepSet {W : Type*} [Finite W] {G : SimpleGraph W}
    {S : Set W} (hS : G.IsIndepSet S) :
    ∃ I : Set W, S ⊆ I ∧ Maximal G.IsIndepSet I := by
  obtain ⟨I, hSI, hIfacet⟩ := LowerSet.exists_subset_isFacet (mem_indepLowerSet_iff.mpr hS)
  obtain ⟨h1, h2⟩ := LowerSet.isFacet_iff.mp hIfacet
  exact ⟨I, hSI, ⟨mem_indepLowerSet_iff.mp h1, fun T hT ↦ h2 (mem_indepLowerSet_iff.mpr hT)⟩⟩

/-- In a `SimpleGraph.IsVeryWellCoveredPartition` of size `m + 1`, the vertex `y₀ = e (.inr 0)`
has `x₀ = e (.inl 0)` as its unique neighbor. -/
private lemma unique_adj_inr_zero_of_partition {W : Type u} {m : ℕ} {G : SimpleGraph W}
    {e : Fin (m + 1) ⊕ Fin (m + 1) ≃ W} (hpart : G.IsVeryWellCoveredPartition e) (w : W) :
    G.Adj (e (.inr 0)) w ↔ w = e (.inl 0) := by
  obtain ⟨_, hY, hb, _, _, he⟩ := isVeryWellCoveredPartition_iff.mp hpart
  refine ⟨fun hadj ↦ ?_, fun hw ↦ hw ▸ (hb 0).symm⟩
  cases hw_eq : e.symm w with
  | inr j =>
    have hwy : w = e (.inr j) := by rw [← hw_eq, e.apply_symm_apply]
    exact (hY.1 ⟨0, rfl⟩ ⟨j, hwy.symm⟩ hadj.ne hadj).elim
  | inl j =>
    have hwx : w = e (.inl j) := by rw [← hw_eq, e.apply_symm_apply]
    have hj_eq : j = 0 := Fin.le_zero_iff.mp (he j 0 (hwx ▸ hadj).symm)
    rw [hwx, hj_eq]

/-- Restricting a `SimpleGraph.IsVeryWellCoveredPartition` along any order-embedding
`g : Fin r ↪o Fin h` produces a `SimpleGraph.IsVeryWellCoveredPartition` on the induced subgraph
spanned by the pairs `{e (.inl (g a)), e (.inr (g a))}`. -/
private lemma exists_isVeryWellCoveredPartition_induce_orderEmb {W : Type u} {h r : ℕ}
    {G : SimpleGraph W} {e : Fin h ⊕ Fin h ≃ W} (hpart : G.IsVeryWellCoveredPartition e)
    (g : Fin r ↪o Fin h) (U : Set W)
    (hU : U = {u : W | ∃ a : Fin r, u = e (.inl (g a)) ∨ u = e (.inr (g a))}) :
    ∃ eSub : Fin r ⊕ Fin r ≃ ↥U, (G.induce U).IsVeryWellCoveredPartition eSub := by
  subst hU
  let U : Set W := {u : W | ∃ a : Fin r, u = e (.inl (g a)) ∨ u = e (.inr (g a))}
  obtain ⟨_, hY, hb, hc, hd, he⟩ := isVeryWellCoveredPartition_iff.mp hpart
  let fSub : Fin r ⊕ Fin r → ↥U := Sum.elim
    (fun a ↦ ⟨e (.inl (g a)), ⟨a, Or.inl rfl⟩⟩)
    (fun a ↦ ⟨e (.inr (g a)), ⟨a, Or.inr rfl⟩⟩)
  have hfSub_inj : Function.Injective fSub := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (g.injective (Sum.inl.inj (e.injective (congrArg Subtype.val h))))
    · exact (Sum.inl_ne_inr (e.injective (congrArg Subtype.val h))).elim
    · exact (Sum.inr_ne_inl (e.injective (congrArg Subtype.val h))).elim
    · exact congrArg Sum.inr (g.injective (Sum.inr.inj (e.injective (congrArg Subtype.val h))))
  have hfSub_surj : Function.Surjective fSub := by
    rintro ⟨u, a, rfl | rfl⟩
    · exact ⟨.inl a, rfl⟩
    · exact ⟨.inr a, rfl⟩
  let eSub : Fin r ⊕ Fin r ≃ ↥U := Equiv.ofBijective fSub ⟨hfSub_inj, hfSub_surj⟩
  have hY_ind : (G.induce U).IsIndepSet (Set.range (eSub ∘ Sum.inr)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne hadj
    exact hY.1 ⟨g a, rfl⟩ ⟨g b, rfl⟩ (Subtype.coe_ne_coe.mpr hne) hadj
  have hY_max : Maximal (G.induce U).IsIndepSet (Set.range (eSub ∘ Sum.inr)) := by
    refine ⟨hY_ind, fun T hT hST v hvT ↦ ?_⟩
    cases hv_eq : eSub.symm v with
    | inr a => exact ⟨a, by dsimp; rw [← hv_eq, eSub.apply_symm_apply]⟩
    | inl a =>
      have hve : v = eSub (.inl a) := by rw [← hv_eq, eSub.apply_symm_apply]
      have ha_mem : eSub (.inr a) ∈ T := hST ⟨a, rfl⟩
      have hne : v ≠ eSub (.inr a) := by rw [hve]; exact eSub.injective.ne Sum.inl_ne_inr
      have hadj : (G.induce U).Adj v (eSub (.inr a)) := by
        change G.Adj v.1 (e (.inr (g a)))
        rw [hve]
        exact hb (g a)
      exact (hT hvT ha_mem hne hadj).elim
  have haSub : (G.induce U).IsMinimalVertexCover (Set.range (eSub ∘ Sum.inl)) := by
    rw [← range_comp_inr_compl eSub, isMinimalVertexCover_compl_iff]
    exact hY_max
  refine ⟨eSub, isVeryWellCoveredPartition_iff.mpr ⟨haSub, hY_max, ?_, ?_, ?_, ?_⟩⟩
  · intro a; exact hb (g a)
  · intro a b c hab hbc hac z hz hzb hbc'
    rcases hz with rfl | rfl
    · exact hc (g.injective.ne hab) (g.injective.ne hbc) (g.injective.ne hac) _ (Or.inl rfl)
        hzb hbc'
    · exact hc (g.injective.ne hab) (g.injective.ne hbc) (g.injective.ne hac) _ (Or.inr rfl)
        hzb hbc'
  · intro a b hadj; exact hd (g a) (g b) hadj
  · intro a b hadj; exact g.le_iff_le.mp (he (g a) (g b) hadj)

/-- Deleting `x₀ = e (.inl 0)` from `G` isolates `y₀ = e (.inr 0)`, yielding a disjoint sum with
the induced subgraph on `V \ {x₀, y₀}`. -/
private lemma iso_induce_delete_inl_zero {W : Type u} {m : ℕ} {G : SimpleGraph W}
    {e : Fin (m + 1) ⊕ Fin (m + 1) ≃ W} (hpart : G.IsVeryWellCoveredPartition e) :
    let x₀ := e (.inl 0)
    let y₀ := e (.inr 0)
    Nonempty (G.induce {u : W | u ≠ x₀} ≃g
      G.induce {u : W | u ≠ x₀ ∧ u ≠ y₀} ⊕g (⊥ : SimpleGraph Unit)) := by
  classical
  intro x₀ y₀
  have hy₀_adj := unique_adj_inr_zero_of_partition hpart
  have hy₀_ne_x₀ : y₀ ≠ x₀ := ((isVeryWellCoveredPartition_iff.mp hpart).2.2.1 0).ne'
  let U₂ : Set W := {u : W | u ≠ x₀}
  let U₂' : Set W := {u : W | u ≠ x₀ ∧ u ≠ y₀}
  let toφ : ↥U₂ → ↥U₂' ⊕ Unit := fun ⟨u, hu⟩ ↦
    if huy : u = y₀ then .inr () else .inl ⟨u, hu, huy⟩
  let invφ : ↥U₂' ⊕ Unit → ↥U₂ := Sum.elim (fun ⟨u, hu⟩ ↦ ⟨u, hu.1⟩) (fun _ ↦ ⟨y₀, hy₀_ne_x₀⟩)
  have hleft : ∀ x : ↥U₂, invφ (toφ x) = x := fun ⟨u, hu⟩ ↦ by
    by_cases huy : u = y₀
    · subst huy; simp [toφ, invφ]
    · simp [toφ, invφ, huy]
  have hright : ∀ a : ↥U₂' ⊕ Unit, toφ (invφ a) = a := by
    rintro (⟨u, hu⟩ | ⟨⟩)
    · simp [toφ, invφ, hu.2]
    · simp [toφ, invφ]
  have hinv_adj : ∀ a b : ↥U₂' ⊕ Unit,
      (G.induce U₂).Adj (invφ a) (invφ b) ↔
        (G.induce U₂' ⊕g (⊥ : SimpleGraph Unit)).Adj a b := by
    rintro (⟨u, hu⟩ | ⟨⟩) (⟨v, hv⟩ | ⟨⟩)
    · simp [invφ]
    · simp only [invφ, Sum.elim_inl, Sum.elim_inr, induce_adj, sum_adj, iff_false]
      exact fun hadj ↦ hu.1 ((hy₀_adj u).mp hadj.symm)
    · simp only [invφ, Sum.elim_inr, Sum.elim_inl, induce_adj, sum_adj, iff_false]
      exact fun hadj ↦ hv.1 ((hy₀_adj v).mp hadj)
    · simp [invφ]
  exact ⟨{
    toFun := toφ
    invFun := invφ
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := fun {a b} ↦ by
      calc (G.induce U₂' ⊕g (⊥ : SimpleGraph Unit)).Adj (toφ a) (toφ b)
        _ ↔ (G.induce U₂).Adj (invφ (toφ a)) (invφ (toφ b)) := (hinv_adj _ _).symm
        _ ↔ (G.induce U₂).Adj a b := by rw [hleft a, hleft b] }⟩

/-- Deleting the closed neighborhood `N_G[x₀]` splits the surviving vertices into `|A| + |B|`
isolated vertices (paired with neighbors of `x₀`) together with the induced subgraph `G[UC]` on
pairs completely non-adjacent to `x₀`. -/
private lemma iso_induce_delete_closedNbr_inl_zero {W : Type u} {m : ℕ} {G : SimpleGraph W}
    {e : Fin (m + 1) ⊕ Fin (m + 1) ≃ W} (hpart : G.IsVeryWellCoveredPartition e) :
    let x₀ := e (.inl 0)
    let A : Set (Fin m) := {j : Fin m | G.Adj x₀ (e (.inl j.succ))}
    let B : Set (Fin m) := {j : Fin m | G.Adj x₀ (e (.inr j.succ))}
    let C : Set (Fin m) :=
      {j : Fin m | ¬ G.Adj x₀ (e (.inl j.succ)) ∧ ¬ G.Adj x₀ (e (.inr j.succ))}
    let UC : Set W :=
      {u : W | ∃ j : Fin m, j ∈ C ∧ (u = e (.inl j.succ) ∨ u = e (.inr j.succ))}
    Nonempty (((⊥ : SimpleGraph (↥A ⊕ ↥B)) ⊕g G.induce UC) ≃g
      G.induce {u : W | u ≠ x₀ ∧ ¬ G.Adj x₀ u}) := by
  classical
  intro x₀ A B C UC
  obtain ⟨_, hY, hb, hc, hd, _⟩ := isVeryWellCoveredPartition_iff.mp hpart
  let U₁ : Set W := {u : W | u ≠ x₀ ∧ ¬ G.Adj x₀ u}
  have hUC_sub : UC ⊆ U₁ := by
    rintro u ⟨j, hjC, rfl | rfl⟩
    · exact ⟨fun h0 ↦ Fin.succ_ne_zero j (Sum.inl.inj (e.injective h0)), hjC.1⟩
    · exact ⟨fun h0 ↦ Sum.inr_ne_inl (e.injective h0), hjC.2⟩
  have hA_iso : ∀ a : ↥A, ∀ v ∈ U₁, ¬ G.Adj (e (.inr a.1.succ)) v := by
    intro a v hvU₁ hadj
    cases hv_eq : e.symm v with
    | inr r =>
      have hvr : v = e (.inr r) := by rw [← hv_eq, e.apply_symm_apply]
      exact hY.1 ⟨a.1.succ, rfl⟩ ⟨r, hvr.symm⟩ hadj.ne hadj
    | inl r =>
      have hvr : v = e (.inl r) := by rw [← hv_eq, e.apply_symm_apply]
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · exact hvU₁.1 hvr
      · have hr'_ne : r' ≠ a.1 := fun heq ↦ hvU₁.2 (hvr ▸ heq ▸ a.2)
        have hadj_xr : G.Adj x₀ (e (.inl r'.succ)) :=
          hc (Fin.succ_ne_zero a.1).symm (Fin.succ_injective _ |>.ne hr'_ne.symm)
            (Fin.succ_ne_zero r').symm x₀ (Or.inl rfl) a.2 (hvr ▸ hadj)
        exact hvU₁.2 (hvr ▸ hadj_xr)
  have hB_iso : ∀ b : ↥B, ∀ v ∈ U₁, ¬ G.Adj (e (.inl b.1.succ)) v := by
    intro b v hvU₁ hadj
    cases hv_eq : e.symm v with
    | inl r =>
      have hvr : v = e (.inl r) := by rw [← hv_eq, e.apply_symm_apply]
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · exact hvU₁.1 hvr
      · have hr'_ne : r' ≠ b.1 := fun heq ↦ hadj.ne' (heq ▸ hvr)
        have hadj_x0 : G.Adj (e (.inl r'.succ)) x₀ :=
          hc (Fin.succ_injective _ |>.ne hr'_ne) (Fin.succ_ne_zero b.1)
            (Fin.succ_ne_zero r') (e (.inl r'.succ)) (Or.inl rfl)
            (hvr ▸ hadj.symm) b.2.symm
        exact hvU₁.2 (hvr ▸ hadj_x0.symm)
    | inr r =>
      have hvr : v = e (.inr r) := by rw [← hv_eq, e.apply_symm_apply]
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · exact hvU₁.2 (hvr ▸ (hb 0))
      · by_cases hr'_eq : r' = b.1
        · subst hr'_eq; exact hvU₁.2 (hvr ▸ b.2)
        · have hadj_y0 : G.Adj (e (.inr r'.succ)) x₀ :=
            hc (Fin.succ_injective _ |>.ne hr'_eq) (Fin.succ_ne_zero b.1)
              (Fin.succ_ne_zero r') (e (.inr r'.succ)) (Or.inr rfl)
              (hvr ▸ hadj.symm) b.2.symm
          exact hvU₁.2 (hvr ▸ hadj_y0.symm)
  let fφ₁ : (↥A ⊕ ↥B) ⊕ ↥UC → ↥U₁ := Sum.elim
    (Sum.elim
      (fun a ↦ ⟨e (.inr a.1.succ),
        ⟨fun h ↦ Sum.inr_ne_inl (e.injective h), fun hadj ↦ hd 0 a.1.succ hadj a.2⟩⟩)
      (fun b ↦ ⟨e (.inl b.1.succ),
        ⟨fun h ↦ Fin.succ_ne_zero b.1 (Sum.inl.inj (e.injective h)),
         fun hadj ↦ hd 0 b.1.succ b.2 hadj⟩⟩))
    (fun u ↦ ⟨u.1, hUC_sub u.2⟩)
  have hfφ₁_inj : Function.Injective fφ₁ := by
    rintro ((a | b) | ⟨u, j, hjC, hu⟩) ((a' | b') | ⟨u', j', hjC', hu'⟩) h
    · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext
        (Fin.succ_injective _ (Sum.inr.inj (e.injective (congrArg Subtype.val h)))))
    · exact (Sum.inr_ne_inl (e.injective (congrArg Subtype.val h))).elim
    · rcases hu' with rfl | rfl
      · exact (Sum.inr_ne_inl (e.injective (congrArg Subtype.val h))).elim
      · have heq := Fin.succ_injective _ (Sum.inr.inj (e.injective (congrArg Subtype.val h)))
        exact (hjC'.1 (heq ▸ (a.2 : G.Adj x₀ (e (.inl a.1.succ))))).elim
    · exact (Sum.inl_ne_inr (e.injective (congrArg Subtype.val h))).elim
    · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext
        (Fin.succ_injective _ (Sum.inl.inj (e.injective (congrArg Subtype.val h)))))
    · rcases hu' with rfl | rfl
      · have heq := Fin.succ_injective _ (Sum.inl.inj (e.injective (congrArg Subtype.val h)))
        exact (hjC'.2 (heq ▸ (b.2 : G.Adj x₀ (e (.inr b.1.succ))))).elim
      · exact (Sum.inl_ne_inr (e.injective (congrArg Subtype.val h))).elim
    · rcases hu with rfl | rfl
      · exact (Sum.inl_ne_inr (e.injective (congrArg Subtype.val h))).elim
      · have heq := Fin.succ_injective _ (Sum.inr.inj (e.injective (congrArg Subtype.val h)))
        exact (hjC.1 (heq.symm ▸ (a'.2 : G.Adj x₀ (e (.inl a'.1.succ))))).elim
    · rcases hu with rfl | rfl
      · have heq := Fin.succ_injective _ (Sum.inl.inj (e.injective (congrArg Subtype.val h)))
        exact (hjC.2 (heq.symm ▸ (b'.2 : G.Adj x₀ (e (.inr b'.1.succ))))).elim
      · exact (Sum.inr_ne_inl (e.injective (congrArg Subtype.val h))).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (Subtype.val : ↥U₁ → W) h))
  have hfφ₁_surj : Function.Surjective fφ₁ := by
    rintro ⟨v, hv⟩
    cases hv_eq : e.symm v with
    | inl r =>
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
      · exact (hv.1 (by rw [← e.apply_symm_apply v, hv_eq])).elim
      · have hvj : v = e (.inl j.succ) := by rw [← hv_eq, e.apply_symm_apply]
        by_cases hjB : j ∈ B
        · exact ⟨.inl (.inr ⟨j, hjB⟩), Subtype.ext hvj.symm⟩
        · by_cases hjA : j ∈ A
          · exact (hv.2 (hvj ▸ hjA)).elim
          · exact ⟨.inr ⟨v, j, ⟨hjA, hjB⟩, Or.inl hvj⟩, rfl⟩
    | inr r =>
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
      · exact (hv.2 (by rw [← e.apply_symm_apply v, hv_eq]; exact hb 0)).elim
      · have hvj : v = e (.inr j.succ) := by rw [← hv_eq, e.apply_symm_apply]
        by_cases hjA : j ∈ A
        · exact ⟨.inl (.inl ⟨j, hjA⟩), Subtype.ext hvj.symm⟩
        · by_cases hjB : j ∈ B
          · exact (hv.2 (hvj ▸ hjB)).elim
          · exact ⟨.inr ⟨v, j, ⟨hjA, hjB⟩, Or.inr hvj⟩, rfl⟩
  have hφ₁_adj : ∀ x y : (↥A ⊕ ↥B) ⊕ ↥UC,
      ((⊥ : SimpleGraph (↥A ⊕ ↥B)) ⊕g G.induce UC).Adj x y ↔
        (G.induce U₁).Adj (fφ₁ x) (fφ₁ y) := by
    rintro ((a | b) | u) ((a' | b') | u')
    · simp only [sum_adj, bot_adj, induce_adj, fφ₁, Sum.elim_inl, false_iff]
      exact hA_iso a _ (fφ₁ (.inl (.inl a'))).2
    · simp only [sum_adj, bot_adj, induce_adj, fφ₁, Sum.elim_inl, Sum.elim_inr, false_iff]
      exact hA_iso a _ (fφ₁ (.inl (.inr b'))).2
    · simp only [sum_adj, induce_adj, fφ₁, Sum.elim_inl, Sum.elim_inr, false_iff]
      exact hA_iso a u'.1 (hUC_sub u'.2)
    · simp only [sum_adj, bot_adj, induce_adj, fφ₁, Sum.elim_inl, Sum.elim_inr, false_iff]
      exact hB_iso b _ (fφ₁ (.inl (.inl a'))).2
    · simp only [sum_adj, bot_adj, induce_adj, fφ₁, Sum.elim_inl, Sum.elim_inr, false_iff]
      exact hB_iso b _ (fφ₁ (.inl (.inr b'))).2
    · simp only [sum_adj, induce_adj, fφ₁, Sum.elim_inl, Sum.elim_inr, false_iff]
      exact hB_iso b u'.1 (hUC_sub u'.2)
    · simp only [sum_adj, induce_adj, fφ₁, Sum.elim_inl, Sum.elim_inr, false_iff]
      exact fun hadj ↦ hA_iso a' u.1 (hUC_sub u.2) hadj.symm
    · simp only [sum_adj, induce_adj, fφ₁, Sum.elim_inl, Sum.elim_inr, false_iff]
      exact fun hadj ↦ hB_iso b' u.1 (hUC_sub u.2) hadj.symm
    · simp [fφ₁]
  exact ⟨{ Equiv.ofBijective fφ₁ ⟨hfφ₁_inj, hfφ₁_surj⟩ with
    map_rel_iff' := fun {x y} ↦ (hφ₁_adj x y).symm }⟩

private lemma edgeRingDepth_eq_of_isVeryWellCoveredPartition (k : Type v) [Field k] :
    ∀ (h : ℕ) {W : Type u} [Finite W] {G : SimpleGraph W} {e : Fin h ⊕ Fin h ≃ W},
      G.IsVeryWellCoveredPartition e → G.edgeRingDepth k = h := by
  classical
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro W _ G e hpart
    cases h with
    | zero =>
      have : IsEmpty W := Function.isEmpty e.symm
      exact G.edgeRingDepth_of_isEmpty k
    | succ m =>
      let x₀ : W := e (.inl 0)
      let y₀ : W := e (.inr 0)
      let U₂ : Set W := {u : W | u ≠ x₀}
      let U₂' : Set W := {u : W | u ≠ x₀ ∧ u ≠ y₀}
      -- Step 1: Delete `x₀`, isolating `y₀` and leaving a `2m`-vertex partition subgraph `G[U₂']`.
      let succEmb : Fin m ↪o Fin (m + 1) := OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ
      have hU₂'_eq : U₂' = {u : W | ∃ a : Fin m, u = e (.inl (succEmb a)) ∨
          u = e (.inr (succEmb a))} := by
        ext u
        constructor
        · intro hu
          cases hu_eq : e.symm u with
          | inl r =>
            rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨a, rfl⟩
            · exact (hu.1 (by rw [← e.apply_symm_apply u, hu_eq])).elim
            · exact ⟨a, Or.inl (by rw [← e.apply_symm_apply u, hu_eq]; rfl)⟩
          | inr r =>
            rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨a, rfl⟩
            · exact (hu.2 (by rw [← e.apply_symm_apply u, hu_eq])).elim
            · exact ⟨a, Or.inr (by rw [← e.apply_symm_apply u, hu_eq]; rfl)⟩
        · rintro ⟨a, rfl | rfl⟩
          · exact ⟨fun h ↦ Fin.succ_ne_zero a (Sum.inl.inj (e.injective h)),
              fun h ↦ Sum.inl_ne_inr (e.injective h)⟩
          · exact ⟨fun h ↦ Sum.inr_ne_inl (e.injective h),
              fun h ↦ Fin.succ_ne_zero a (Sum.inr.inj (e.injective h))⟩
      obtain ⟨e₂', hG₂'_part⟩ :=
        exists_isVeryWellCoveredPartition_induce_orderEmb hpart succEmb U₂' hU₂'_eq
      have hG₂'_depth : (G.induce U₂').edgeRingDepth k = m := ih m (Nat.lt_succ_self m) hG₂'_part
      obtain ⟨φ₂⟩ := iso_induce_delete_inl_zero hpart
      have hG₂_depth : (G.induce U₂).edgeRingDepth k = m + 1 := by
        rw [φ₂.edgeRingDepth_eq k, edgeRingDepth_sum, hG₂'_depth, edgeRingDepth_bot,
          Nat.card_unique]
      -- Step 2: Delete `N_G[x₀]`, decomposing into `|A| + |B|` isolated vertices plus `G[UC]`.
      let U₁ : Set W := {u : W | u ≠ x₀ ∧ ¬ G.Adj x₀ u}
      let A : Set (Fin m) := {j : Fin m | G.Adj x₀ (e (.inl j.succ))}
      let B : Set (Fin m) := {j : Fin m | G.Adj x₀ (e (.inr j.succ))}
      let C : Set (Fin m) :=
        {j : Fin m | ¬ G.Adj x₀ (e (.inl j.succ)) ∧ ¬ G.Adj x₀ (e (.inr j.succ))}
      let UC : Set W :=
        {u : W | ∃ j : Fin m, j ∈ C ∧ (u = e (.inl j.succ) ∨ u = e (.inr j.succ))}
      let cCard := Fintype.card ↥C
      let isoC : Fin cCard ≃o ↥C := Fintype.orderIsoFinOfCardEq ↥C rfl
      let embC : Fin cCard ↪o Fin (m + 1) :=
        OrderEmbedding.ofStrictMono (fun a : Fin cCard ↦ (isoC a).1.succ)
          fun _ _ hab ↦ Fin.succ_lt_succ_iff.mpr (isoC.lt_iff_lt.mpr hab)
      have hUC_eq : UC = {u : W | ∃ a : Fin cCard, u = e (.inl (embC a)) ∨
          u = e (.inr (embC a))} := by
        ext u
        refine ⟨fun ⟨j, hjC, hu⟩ ↦ ⟨isoC.symm ⟨j, hjC⟩, ?_⟩,
          fun ⟨a, hu⟩ ↦ ⟨(isoC a).1, (isoC a).2, hu⟩⟩
        have hval : embC (isoC.symm ⟨j, hjC⟩) = j.succ := by
          change (isoC (isoC.symm ⟨j, hjC⟩)).1.succ = j.succ
          rw [isoC.apply_symm_apply]
        rwa [hval]
      obtain ⟨eC, hGC_part⟩ :=
        exists_isVeryWellCoveredPartition_induce_orderEmb hpart embC UC hUC_eq
      have hc_lt : cCard < m + 1 := by
        have hle : Fintype.card ↥C ≤ Fintype.card (Fin m) :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        rw [Fintype.card_fin] at hle
        exact Nat.lt_succ_of_le hle
      have hGC_depth : (G.induce UC).edgeRingDepth k = cCard := ih cCard hc_lt hGC_part
      obtain ⟨φ₁⟩ := iso_induce_delete_closedNbr_inl_zero hpart
      have hAB : Disjoint A B := Set.disjoint_left.mpr fun j hjA hjB ↦
        (isVeryWellCoveredPartition_iff.mp hpart).2.2.2.2.1 0 j.succ hjB hjA
      let partFin : ↥A ⊕ ↥B ⊕ ↥C ≃ Fin m :=
        { toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
          invFun := fun j ↦
            if ha : j ∈ A then .inl ⟨j, ha⟩
            else if hb : j ∈ B then .inr (.inl ⟨j, hb⟩)
            else .inr (.inr ⟨j, ha, hb⟩)
          left_inv := by
            rintro (a | b | c)
            · simp [a.2]
            · have hb_not_A : b.1 ∉ A := Set.disjoint_right.mp hAB b.2
              simp [hb_not_A, b.2]
            · dsimp only
              split_ifs with ha hb
              · exact absurd ha c.2.1
              · exact absurd hb c.2.2
              · rfl
          right_inv := fun j ↦ by dsimp; split_ifs <;> rfl }
      have hcard_sum : Fintype.card ↥A + Fintype.card ↥B + cCard = m := by
        have h := Fintype.card_congr partFin
        simp only [Fintype.card_sum, Fintype.card_fin] at h
        change Fintype.card ↥A + (Fintype.card ↥B + cCard) = m at h
        omega
      have hG₁_depth : (G.induce U₁).edgeRingDepth k = m := by
        rw [← φ₁.edgeRingDepth_eq k, edgeRingDepth_sum, edgeRingDepth_bot, hGC_depth,
          Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_sum]
      -- Step 3: Apply the depth deletion lower bound and match the upper bound `dim = m + 1`.
      have hmin := G.min_deleteClosedNbr_deleteVert_le_edgeRingDepth k x₀
      change min ((G.induce U₁).edgeRingDepth k + 1) ((G.induce U₂).edgeRingDepth k) ≤
        G.edgeRingDepth k at hmin
      rw [hG₁_depth, hG₂_depth, min_self] at hmin
      have hle := G.edgeRingDepth_le_edgeRingDim k
      rw [edgeRingDim_eq_indepNum, hpart.indepNum_eq] at hle
      omega

/-- **Mahmoudi et al. sufficiency**: any finite simple graph admitting a
`SimpleGraph.IsVeryWellCoveredPartition` is Cohen–Macaulay over every field `k`. -/
theorem isCohenMacaulayGraph_of_isVeryWellCoveredPartition [Finite V] (k : Type v) [Field k]
    {h : ℕ} {G : SimpleGraph V} {e : Fin h ⊕ Fin h ≃ V}
    (hpart : G.IsVeryWellCoveredPartition e) :
    G.IsCohenMacaulayGraph k := by
  rw [isCohenMacaulayGraph_iff_edgeRingDepth_eq_edgeRingDim, edgeRingDim_eq_indepNum,
    hpart.indepNum_eq]
  exact edgeRingDepth_eq_of_isVeryWellCoveredPartition k h hpart

private lemma exists_topo_sort_fin {h : ℕ} (R : Fin h → Fin h → Prop)
    (hirr : ∀ a : Fin h, ¬ R a a) (htrans : ∀ a b c : Fin h, R a b → R b c → R a c) :
    ∃ σ : Fin h ≃ Fin h, ∀ i j : Fin h, R (σ j) (σ i) → i < j := by
  classical
  let cnt : Fin h → ℕ := fun a ↦ (Finset.univ.filter fun x : Fin h ↦ R x a).card
  have hcnt_lt : ∀ {a b : Fin h}, R a b → cnt a < cnt b := by
    intro a b hab
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact htrans x a b hx hab
    · intro heq
      have ha_mem : a ∈ Finset.univ.filter fun x : Fin h ↦ R x b := by simp [hab]
      rw [← heq] at ha_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
      exact hirr a ha_mem
  let key : Fin h → ℕ ×ₗ Fin h := fun a ↦ toLex (h - cnt a, a)
  have hkey_inj : Function.Injective key := fun a b hab ↦
    (Prod.mk.inj (congrArg ofLex hab)).2
  have hkey_lt : ∀ {a b : Fin h}, R b a → key a < key b := by
    intro a b hba
    have hlt : cnt b < cnt a := hcnt_lt hba
    have hle : cnt a ≤ h := by
      simpa [cnt] using Finset.card_filter_le Finset.univ (fun x : Fin h ↦ R x a)
    have hsub : h - cnt a < h - cnt b := by omega
    change toLex (h - cnt a, a) < toLex (h - cnt b, b)
    rw [Prod.Lex.lt_iff]
    exact Or.inl hsub
  let S : Finset (ℕ ×ₗ Fin h) := Finset.univ.image key
  have hScard : S.card = h := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_fin]
  let eS : Fin h ≃o ↥S := S.orderIsoOfFin hScard
  let toFin : Fin h → Fin h := fun i ↦ (Finset.mem_image.mp (eS i).2).choose
  have hkey_toFin : ∀ i : Fin h, key (toFin i) = (eS i).1 := fun i ↦
    (Finset.mem_image.mp (eS i).2).choose_spec.2
  have htoFin_inj : Function.Injective toFin := by
    intro i j hij
    apply eS.injective
    apply Subtype.ext
    rw [← hkey_toFin i, ← hkey_toFin j, hij]
  let σ : Fin h ≃ Fin h := Equiv.ofBijective toFin
    ((Fintype.bijective_iff_injective_and_card toFin).mpr ⟨htoFin_inj, rfl⟩)
  refine ⟨σ, fun i j hR ↦ ?_⟩
  have hlt : key (σ i) < key (σ j) := hkey_lt hR
  change key (toFin i) < key (toFin j) at hlt
  rw [hkey_toFin i, hkey_toFin j] at hlt
  exact eS.lt_iff_lt.mp hlt

/-- From Favaron's perfect-matching theorem and well-coveredness, any finite very well-covered
graph admits an initial labeling `e₀ : Fin G.indepNum ⊕ Fin G.indepNum ≃ V` satisfying conditions
(a), (b), (c), and (d) of `SimpleGraph.IsVeryWellCoveredPartition`. -/
private lemma exists_initial_matching_partition_data [Fintype V] {G : SimpleGraph V}
    (hvwc : G.IsVeryWellCovered) :
    ∃ e₀ : Fin G.indepNum ⊕ Fin G.indepNum ≃ V,
      G.IsMinimalVertexCover (Set.range (e₀ ∘ Sum.inl)) ∧
        Maximal G.IsIndepSet (Set.range (e₀ ∘ Sum.inr)) ∧
        (∀ i : Fin G.indepNum, G.Adj (e₀ (.inl i)) (e₀ (.inr i))) ∧
        (∀ ⦃i j k : Fin G.indepNum⦄, i ≠ j → j ≠ k → i ≠ k →
          ∀ z : V, (z = e₀ (.inl i) ∨ z = e₀ (.inr i)) →
            G.Adj z (e₀ (.inl j)) → G.Adj (e₀ (.inr j)) (e₀ (.inl k)) →
              G.Adj z (e₀ (.inl k))) ∧
        (∀ i j : Fin G.indepNum,
          G.Adj (e₀ (.inl i)) (e₀ (.inr j)) → ¬ G.Adj (e₀ (.inl i)) (e₀ (.inl j))) := by
  classical
  obtain ⟨hwell_wc, -, hcard⟩ := isVeryWellCovered_iff.mp hvwc
  -- Step 1: Pair a maximum independent set `Y₀` with `V \ Y₀` via a Favaron perfect matching.
  obtain ⟨M, hM⟩ := exists_perfectMatching_of_isVeryWellCovered hvwc
  let f : V → V := fun v ↦ (Subgraph.isPerfectMatching_iff.mp hM v).choose
  have hf_adj : ∀ v : V, G.Adj v (f v) := fun v ↦
    M.adj_sub (Subgraph.isPerfectMatching_iff.mp hM v).choose_spec.1
  have hf_inv : ∀ v : V, f (f v) = v := fun v ↦ by
    have h1 : M.Adj (f v) v := ((Subgraph.isPerfectMatching_iff.mp hM v).choose_spec.1).symm
    exact ((Subgraph.isPerfectMatching_iff.mp hM (f v)).choose_spec.2 v h1).symm
  obtain ⟨S₀, hS₀⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨Y_set, hSY, hY₀_max⟩ := exists_subset_maximal_isIndepSet hS₀.isIndepSet
  let Y₀ : Finset V := Y_set.toFinite.toFinset
  have hY₀_coe : (Y₀ : Set V) = Y_set := Set.Finite.coe_toFinset _
  have hY₀_card : Y₀.card = G.indepNum := by
    refine le_antisymm ((hY₀_coe ▸ hY₀_max.1).card_le_indepNum) ?_
    rw [← hS₀.card_eq]
    exact Finset.card_le_card fun x hx ↦ Y_set.toFinite.mem_toFinset.mpr (hSY hx)
  let h := G.indepNum
  have hY₀_max' : Maximal G.IsIndepSet (Y₀ : Set V) := hY₀_coe ▸ hY₀_max
  have hf_not_Y : ∀ v ∈ Y₀, f v ∉ Y₀ := fun v hv hfv ↦
    hY₀_max'.1 hv hfv (hf_adj v).ne (hf_adj v)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have := congrArg f hab
    rwa [hf_inv a, hf_inv b] at this
  let gY : ↥(Y₀ : Set V) → ↥((Y₀ : Set V)ᶜ) := fun y ↦ ⟨f y.1, hf_not_Y y.1 y.2⟩
  have hgY_inj : Function.Injective gY := fun a b hab ↦
    Subtype.ext (hf_inj (congrArg Subtype.val hab))
  have hgY_card : Fintype.card ↥(Y₀ : Set V) = Fintype.card ↥((Y₀ : Set V)ᶜ) := by
    have hsum := Fintype.card_congr (Equiv.Set.sumCompl (Y₀ : Set V))
    rw [Fintype.card_sum] at hsum
    have h1 : Fintype.card ↥(Y₀ : Set V) = h := by simp [hY₀_card, h]
    omega
  have hgY_surj : Function.Surjective gY :=
    (Fintype.bijective_iff_injective_and_card gY).mpr ⟨hgY_inj, hgY_card⟩ |>.2
  have hf_compl : ∀ v ∉ Y₀, f v ∈ Y₀ := fun v hv ↦ by
    obtain ⟨y, hy⟩ := hgY_surj ⟨v, hv⟩
    have hyv : f y.1 = v := congrArg Subtype.val hy
    rw [← hyv, hf_inv y.1]
    exact y.2
  let eqY : Fin h ≃ ↥(Y₀ : Set V) :=
    (Fintype.equivFinOfCardEq (by simp [hY₀_card, h])).symm
  let e₀ : Fin h ⊕ Fin h ≃ V :=
    { toFun := Sum.elim (fun i ↦ f (eqY i).1) (fun i ↦ (eqY i).1)
      invFun := fun v ↦
        if hv : v ∈ Y₀ then .inr (eqY.symm ⟨v, hv⟩)
        else .inl (eqY.symm ⟨f v, hf_compl v hv⟩)
      left_inv := by
        rintro (i | i)
        · dsimp
          have hnot : f (eqY i).1 ∉ Y₀ := hf_not_Y _ (eqY i).2
          simp only [hnot, ↓reduceDIte]
          congr 1; apply eqY.symm_apply_eq.mpr; exact Subtype.ext (hf_inv _)
        · dsimp
          have hin : (eqY i).1 ∈ Y₀ := (eqY i).2
          simp only [hin, ↓reduceDIte]
          congr 1; exact eqY.symm_apply_apply i
      right_inv := fun v ↦ by
        dsimp
        split_ifs with hv
        · exact congrArg Subtype.val (eqY.apply_symm_apply ⟨v, hv⟩)
        · exact (congrArg (fun y : ↥(Y₀ : Set V) ↦ f y.1)
            (eqY.apply_symm_apply ⟨f v, hf_compl v hv⟩)).trans (hf_inv v) }
  have hY_range : Set.range (e₀ ∘ Sum.inr) = (Y₀ : Set V) := by
    ext v
    simp only [Set.mem_range, Function.comp_apply, e₀, Equiv.coe_fn_mk, Sum.elim_inr,
      Finset.mem_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eqY i).2, fun hv ↦ ⟨eqY.symm ⟨v, hv⟩, by simp⟩⟩
  have ha₀ : G.IsMinimalVertexCover (Set.range (e₀ ∘ Sum.inl)) := by
    rw [← range_comp_inr_compl e₀, isMinimalVertexCover_compl_iff, hY_range]
    exact hY₀_max'
  have hY₀' : Maximal G.IsIndepSet (Set.range (e₀ ∘ Sum.inr)) := hY_range ▸ hY₀_max'
  have hb₀ : ∀ i : Fin h, G.Adj (e₀ (.inl i)) (e₀ (.inr i)) := fun i ↦
    (hf_adj (eqY i).1).symm
  -- Step 2: By well-coveredness and pigeonhole, every maximal independent set meets every pair.
  have hpigeon : ∀ {I : Set V}, Maximal G.IsIndepSet I → ∀ r : Fin h,
      e₀ (.inl r) ∈ I ∨ e₀ (.inr r) ∈ I := by
    intro I hI r
    by_contra hno
    push Not at hno
    let mFin : Finset V := I.toFinite.toFinset
    have hmFin : (mFin : Set V) = I := Set.Finite.coe_toFinset _
    have hm_card : mFin.card = h := by
      have hm_mem : mFin ∈ G.maximalIndepFinsets :=
        (G.mem_maximalIndepFinsets_iff mFin).mpr (hmFin ▸ hI)
      exact (isWellCovered_iff_forall_card_eq_indepNum.mp hwell_wc) mFin hm_mem
    have hinj : Set.InjOn (Sum.elim id id ∘ e₀.symm) (mFin : Set V) :=
      injOn_partitionIdx_of_isIndepSet hb₀ (hmFin ▸ hI.1)
    have hsub : mFin.image (Sum.elim id id ∘ e₀.symm) ⊆ Finset.univ.erase r := by
      intro q hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      rcases hv_eq : e₀.symm v with iv | iv
      · have hri : iv = r := by simpa [hv_eq] using heq
        subst hri
        exact hno.1 (hmFin ▸ (by rwa [← e₀.apply_symm_apply v, hv_eq] at hv))
      · have hri : iv = r := by simpa [hv_eq] using heq
        subst hri
        exact hno.2 (hmFin ▸ (by rwa [← e₀.apply_symm_apply v, hv_eq] at hv))
    have hlt := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, hm_card, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_fin] at hlt
    have hr_lt : 0 < h := Fin.pos r
    omega
  -- Step 3: Deduce properties (d) and (c) from `hpigeon`.
  have hd₀ : ∀ i j : Fin h,
      G.Adj (e₀ (.inl i)) (e₀ (.inr j)) → ¬ G.Adj (e₀ (.inl i)) (e₀ (.inl j)) := by
    intro i j hadj_y hadj_x
    obtain ⟨I, hiI, hI⟩ := exists_subset_maximal_isIndepSet (G := G)
      (S := {e₀ (.inl i)}) (by simp)
    rcases hpigeon hI j with hjx | hjy
    · exact hI.1 (hiI (Set.mem_singleton _)) hjx hadj_x.ne hadj_x
    · exact hI.1 (hiI (Set.mem_singleton _)) hjy hadj_y.ne hadj_y
  have hc₀ : ∀ ⦃i j k : Fin h⦄, i ≠ j → j ≠ k → i ≠ k →
      ∀ z : V, (z = e₀ (.inl i) ∨ z = e₀ (.inr i)) →
        G.Adj z (e₀ (.inl j)) → G.Adj (e₀ (.inr j)) (e₀ (.inl k)) → G.Adj z (e₀ (.inl k)) := by
    intro i j k _ _ hik z hz hzj hjk'
    by_contra hnot
    have hne_zk : z ≠ e₀ (.inl k) := by
      rcases hz with rfl | rfl
      · exact e₀.injective.ne (fun heq ↦ hik (Sum.inl.inj heq))
      · exact e₀.injective.ne Sum.inr_ne_inl
    have hzx_ind : G.IsIndepSet ({z, e₀ (.inl k)} : Set V) := by
      rintro a (rfl | rfl) b (rfl | rfl) hab
      · exact (hab rfl).elim
      · exact hnot
      · exact fun h ↦ hnot h.symm
      · exact (hab rfl).elim
    obtain ⟨I, hsubI, hI⟩ := exists_subset_maximal_isIndepSet hzx_ind
    have hzI : z ∈ I := hsubI (Set.mem_insert _ _)
    have hxkI : e₀ (.inl k) ∈ I := hsubI (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rcases hpigeon hI j with hjx | hjy
    · exact hI.1 hzI hjx hzj.ne hzj
    · exact hI.1 hjy hxkI hjk'.ne hjk'
  exact ⟨e₀, ha₀, hY₀', hb₀, hc₀, hd₀⟩

/-- Under Cohen–Macaulayness of `G` over `k`, the directed relation `y_a ~ x_b` (`a ≠ b`) on a
labeling satisfying (a)–(d) has no `2`-cycle; otherwise deleting `N_G[S]` for a suitable
independent set `S` would produce a Cohen–Macaulay complete bipartite graph `K_{|C|,|C|}` with
`|C| ≥ 2`. -/
private lemma not_two_cycle_of_isCohenMacaulayGraph {k : Type v} [Field k]
    {h : ℕ} {G : SimpleGraph V} {e₀ : Fin h ⊕ Fin h ≃ V}
    (hcm : G.IsCohenMacaulayGraph k)
    (hY₀' : Maximal G.IsIndepSet (Set.range (e₀ ∘ Sum.inr)))
    (hb₀ : ∀ i : Fin h, G.Adj (e₀ (.inl i)) (e₀ (.inr i)))
    (hc₀ : ∀ ⦃i j k : Fin h⦄, i ≠ j → j ≠ k → i ≠ k →
      ∀ z : V, (z = e₀ (.inl i) ∨ z = e₀ (.inr i)) →
        G.Adj z (e₀ (.inl j)) → G.Adj (e₀ (.inr j)) (e₀ (.inl k)) → G.Adj z (e₀ (.inl k)))
    (hd₀ : ∀ i j : Fin h,
      G.Adj (e₀ (.inl i)) (e₀ (.inr j)) → ¬ G.Adj (e₀ (.inl i)) (e₀ (.inl j)))
    {a b : Fin h} (hab_ne : a ≠ b)
    (hab_adj : G.Adj (e₀ (.inr a)) (e₀ (.inl b)))
    (hba_adj : G.Adj (e₀ (.inr b)) (e₀ (.inl a))) : False := by
  classical
  -- Step 1: Form the strongly connected block `C` containing `{a, b}` and the independent set `S`.
  let C : Set (Fin h) :=
    {c : Fin h |
      c = a ∨ (G.Adj (e₀ (.inr a)) (e₀ (.inl c)) ∧ G.Adj (e₀ (.inr c)) (e₀ (.inl a)))}
  have haC : a ∈ C := Or.inl rfl
  have hbC : b ∈ C := Or.inr ⟨hab_adj, hba_adj⟩
  have hC_adj : ∀ c₁ ∈ C, ∀ c₂ ∈ C, G.Adj (e₀ (.inl c₁)) (e₀ (.inr c₂)) := by
    intro c₁ hc₁ c₂ hc₂
    by_cases hc₁₂ : c₁ = c₂
    · subst hc₁₂; exact hb₀ c₁
    · by_cases hc₁a : c₁ = a
      · subst hc₁a
        rcases hc₂ with rfl | ⟨_, h₂a⟩
        · exact (hc₁₂ rfl).elim
        · exact h₂a.symm
      · have hc₁' : G.Adj (e₀ (.inr a)) (e₀ (.inl c₁)) ∧
            G.Adj (e₀ (.inr c₁)) (e₀ (.inl a)) := hc₁.resolve_left hc₁a
        by_cases hc₂a : c₂ = a
        · subst hc₂a; exact hc₁'.1.symm
        · have hc₂' : G.Adj (e₀ (.inr a)) (e₀ (.inl c₂)) ∧
              G.Adj (e₀ (.inr c₂)) (e₀ (.inl a)) := hc₂.resolve_left hc₂a
          exact (hc₀ hc₂a (Ne.symm hc₁a) (Ne.symm hc₁₂) (e₀ (.inr c₂)) (Or.inr rfl)
            hc₂'.2 hc₁'.1).symm
  let K₁ : Set (Fin h) :=
    {j : Fin h | j ∉ C ∧ ∃ c ∈ C, G.Adj (e₀ (.inr j)) (e₀ (.inl c))}
  let K₂ : Set (Fin h) :=
    {j : Fin h | j ∉ C ∧ ¬ ∃ c ∈ C, G.Adj (e₀ (.inr j)) (e₀ (.inl c))}
  let S : Set V := (fun j ↦ e₀ (.inl j)) '' K₁ ∪ (fun j ↦ e₀ (.inr j)) '' K₂
  have hK_disj : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
  have hS_ind : G.IsIndepSet S := by
    rintro u (⟨k₁, hk₁, rfl⟩ | ⟨k₁, hk₁, rfl⟩) v (⟨k₂, hk₂, rfl⟩ | ⟨k₂, hk₂, rfl⟩) hne hadj
    · obtain ⟨c', hc', hk₁c'⟩ := hk₁.2
      obtain ⟨c, hc, hk₂c⟩ := hk₂.2
      have hk₁₂ : k₁ ≠ k₂ := fun h ↦ hne (congrArg (e₀ ∘ Sum.inl) h)
      have hk₁c_ne : k₁ ≠ c := fun h ↦ hk₁.1 (h ▸ hc)
      have hk₂c_ne : k₂ ≠ c := fun h ↦ hk₂.1 (h ▸ hc)
      have hkc : G.Adj (e₀ (.inl k₁)) (e₀ (.inl c)) :=
        hc₀ hk₁₂ hk₂c_ne hk₁c_ne (e₀ (.inl k₁)) (Or.inl rfl) hadj hk₂c
      by_cases hcc' : c = c'
      · subst hcc'; exact hd₀ c k₁ hk₁c'.symm hkc.symm
      · have hcc'_adj : G.Adj (e₀ (.inr c)) (e₀ (.inl c')) := (hC_adj c' hc' c hc).symm
        have hk₁c'_ne : k₁ ≠ c' := fun h ↦ hk₁.1 (h ▸ hc')
        have hkc' : G.Adj (e₀ (.inl k₁)) (e₀ (.inl c')) :=
          hc₀ hk₁c_ne hcc' hk₁c'_ne (e₀ (.inl k₁)) (Or.inl rfl) hkc hcc'_adj
        exact hd₀ c' k₁ hk₁c'.symm hkc'.symm
    · have hk₁₂ : k₁ ≠ k₂ := fun h ↦ Set.disjoint_left.mp hK_disj hk₁ (h ▸ hk₂)
      obtain ⟨c, hc, hk₁c⟩ := hk₁.2
      have hk₁c_ne : k₁ ≠ c := fun h ↦ hk₁.1 (h ▸ hc)
      have hk₂c_ne : k₂ ≠ c := fun h ↦ hk₂.1 (h ▸ hc)
      have hk₂c : G.Adj (e₀ (.inr k₂)) (e₀ (.inl c)) :=
        hc₀ hk₁₂.symm hk₁c_ne hk₂c_ne (e₀ (.inr k₂)) (Or.inr rfl) hadj.symm hk₁c
      exact hk₂.2 ⟨c, hc, hk₂c⟩
    · have hk₁₂ : k₁ ≠ k₂ := fun h ↦ Set.disjoint_left.mp hK_disj (h ▸ hk₂) hk₁
      obtain ⟨c, hc, hk₂c⟩ := hk₂.2
      have hk₁c_ne : k₁ ≠ c := fun h ↦ hk₁.1 (h ▸ hc)
      have hk₂c_ne : k₂ ≠ c := fun h ↦ hk₂.1 (h ▸ hc)
      have hk₁c : G.Adj (e₀ (.inr k₁)) (e₀ (.inl c)) :=
        hc₀ hk₁₂ hk₂c_ne hk₁c_ne (e₀ (.inr k₁)) (Or.inr rfl) hadj hk₂c
      exact hk₁.2 ⟨c, hc, hk₁c⟩
    · exact hY₀'.1 ⟨k₁, rfl⟩ ⟨k₂, rfl⟩ hne hadj
  -- Step 2: Identify the complement of `N_G[S]` with the pairs indexed by `C`.
  have hS_not_mem_C : ∀ c ∈ C,
      e₀ (.inl c) ∈ (G.setClosedNeighborSet S)ᶜ ∧
        e₀ (.inr c) ∈ (G.setClosedNeighborSet S)ᶜ := by
    intro c hc
    refine ⟨?_, ?_⟩
    · rw [Set.mem_compl_iff, G.mem_setClosedNeighborSet]
      rintro ((⟨k₁, hk₁, heq⟩ | ⟨k₂, hk₂, heq⟩) | ⟨s, hsS, hadj⟩)
      · exact hk₁.1 (Sum.inl.inj (e₀.injective heq) ▸ hc)
      · exact Sum.inr_ne_inl (e₀.injective heq)
      · rcases hsS with ⟨k₁, hk₁, rfl⟩ | ⟨k₂, hk₂, rfl⟩
        · obtain ⟨c', hc', hk₁c'⟩ := hk₁.2
          by_cases hcc' : c = c'
          · subst hcc'; exact hd₀ c k₁ hk₁c'.symm hadj.symm
          · have hcc'_adj : G.Adj (e₀ (.inr c)) (e₀ (.inl c')) := (hC_adj c' hc' c hc).symm
            have hk₁c_ne : k₁ ≠ c := fun h ↦ hk₁.1 (h ▸ hc)
            have hk₁c'_ne : k₁ ≠ c' := fun h ↦ hk₁.1 (h ▸ hc')
            have hkc' : G.Adj (e₀ (.inl k₁)) (e₀ (.inl c')) :=
              hc₀ hk₁c_ne hcc' hk₁c'_ne (e₀ (.inl k₁)) (Or.inl rfl) hadj hcc'_adj
            exact hd₀ c' k₁ hk₁c'.symm hkc'.symm
        · exact hk₂.2 ⟨c, hc, hadj⟩
    · rw [Set.mem_compl_iff, G.mem_setClosedNeighborSet]
      rintro ((⟨k₁, hk₁, heq⟩ | ⟨k₂, hk₂, heq⟩) | ⟨s, hsS, hadj⟩)
      · exact Sum.inl_ne_inr (e₀.injective heq)
      · exact hk₂.1 (Sum.inr.inj (e₀.injective heq) ▸ hc)
      · rcases hsS with ⟨k₁, hk₁, rfl⟩ | ⟨k₂, hk₂, rfl⟩
        · obtain ⟨c', hc', hk₁c'⟩ := hk₁.2
          have hc_ne_k₁ : c ≠ k₁ := fun h ↦ hk₁.1 (h ▸ hc)
          have hk₁c'_ne : k₁ ≠ c' := fun h ↦ hk₁.1 (h ▸ hc')
          have hk₁a_ne : k₁ ≠ a := fun h ↦ hk₁.1 (h ▸ haC)
          have hk₁a : G.Adj (e₀ (.inr k₁)) (e₀ (.inl a)) := by
            by_cases hc'a : c' = a
            · exact hc'a ▸ hk₁c'
            · exact hc₀ hk₁c'_ne hc'a hk₁a_ne (e₀ (.inr k₁)) (Or.inr rfl) hk₁c'
                (hC_adj a haC c' hc').symm
          have hak₁ : G.Adj (e₀ (.inr a)) (e₀ (.inl k₁)) := by
            by_cases hca : c = a
            · exact hca ▸ hadj.symm
            · exact hc₀ (Ne.symm hca) hc_ne_k₁ hk₁a_ne.symm (e₀ (.inr a)) (Or.inr rfl)
                (hC_adj c hc a haC).symm hadj.symm
          exact hk₁.1 (Or.inr ⟨hak₁, hk₁a⟩)
        · have hne : e₀ (.inr k₂) ≠ e₀ (.inr c) := fun h ↦
            hk₂.1 (Sum.inr.inj (e₀.injective h) ▸ hc)
          exact hY₀'.1 ⟨k₂, rfl⟩ ⟨c, rfl⟩ hne hadj
  have hS_only_C : ∀ v ∈ (G.setClosedNeighborSet S)ᶜ,
      ∃ c ∈ C, v = e₀ (.inl c) ∨ v = e₀ (.inr c) := by
    intro v hv
    cases hv_eq : e₀.symm v with
    | inl j =>
      have hvj : v = e₀ (.inl j) := by rw [← e₀.apply_symm_apply v, hv_eq]
      by_cases hjC : j ∈ C
      · exact ⟨j, hjC, Or.inl hvj⟩
      · exfalso; apply hv
        rw [hvj, G.mem_setClosedNeighborSet]
        by_cases hj₁ : j ∈ K₁
        · exact Or.inl (Or.inl ⟨j, hj₁, rfl⟩)
        · exact Or.inr ⟨e₀ (.inr j), Or.inr ⟨j, ⟨hjC, fun h ↦ hj₁ ⟨hjC, h⟩⟩, rfl⟩, (hb₀ j).symm⟩
    | inr j =>
      have hvj : v = e₀ (.inr j) := by rw [← e₀.apply_symm_apply v, hv_eq]
      by_cases hjC : j ∈ C
      · exact ⟨j, hjC, Or.inr hvj⟩
      · exfalso; apply hv
        rw [hvj, G.mem_setClosedNeighborSet]
        by_cases hj₁ : j ∈ K₁
        · exact Or.inr ⟨e₀ (.inl j), Or.inl ⟨j, hj₁, rfl⟩, hb₀ j⟩
        · exact Or.inl (Or.inr ⟨j, ⟨hjC, fun h ↦ hj₁ ⟨hjC, h⟩⟩, rfl⟩)
  -- Step 3: Exhibit `G[V \ N_G[S]] ≃g K_{|C|,|C|}` and contradict Cohen–Macaulayness.
  let fφ : ↥C ⊕ ↥C → ↥(G.setClosedNeighborSet S)ᶜ := Sum.elim
    (fun c ↦ ⟨e₀ (.inl c.1), (hS_not_mem_C c.1 c.2).1⟩)
    (fun c ↦ ⟨e₀ (.inr c.1), (hS_not_mem_C c.1 c.2).2⟩)
  have hfφ_inj : Function.Injective fφ := by
    rintro (c₁ | c₁) (c₂ | c₂) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (e₀.injective
        (congrArg (Subtype.val : ↥(G.setClosedNeighborSet S)ᶜ → V) h))))
    · exact (Sum.inl_ne_inr (e₀.injective
        (congrArg (Subtype.val : ↥(G.setClosedNeighborSet S)ᶜ → V) h))).elim
    · exact (Sum.inr_ne_inl (e₀.injective
        (congrArg (Subtype.val : ↥(G.setClosedNeighborSet S)ᶜ → V) h))).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (e₀.injective
        (congrArg (Subtype.val : ↥(G.setClosedNeighborSet S)ᶜ → V) h))))
  have hfφ_surj : Function.Surjective fφ := by
    rintro ⟨v, hv⟩
    obtain ⟨c, hc, hvc | hvc⟩ := hS_only_C v hv
    · exact ⟨.inl ⟨c, hc⟩, Subtype.ext hvc.symm⟩
    · exact ⟨.inr ⟨c, hc⟩, Subtype.ext hvc.symm⟩
  have hφ_adj : ∀ u v : ↥C ⊕ ↥C,
      (G.induce (G.setClosedNeighborSet S)ᶜ).Adj (fφ u) (fφ v) ↔
        (completeBipartiteGraph ↥C ↥C).Adj u v := by
    rintro (c₁ | c₁) (c₂ | c₂)
    · simp only [fφ, Sum.elim_inl, induce_adj, completeBipartiteGraph_adj, Sum.isLeft_inl,
        Sum.isRight_inl, Bool.false_eq_true, and_false, false_and, or_self, iff_false]
      exact hd₀ c₁.1 c₂.1 (hC_adj c₁.1 c₁.2 c₂.1 c₂.2)
    · simp only [fφ, Sum.elim_inl, Sum.elim_inr, induce_adj, completeBipartiteGraph_adj,
        Sum.isLeft_inl, Sum.isRight_inr, Sum.isRight_inl, Sum.isLeft_inr, and_self,
        Bool.false_eq_true, or_false, iff_true]
      exact hC_adj c₁.1 c₁.2 c₂.1 c₂.2
    · simp only [fφ, Sum.elim_inr, Sum.elim_inl, induce_adj, completeBipartiteGraph_adj,
        Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr, Sum.isLeft_inl, Bool.false_eq_true,
        and_self, false_or, iff_true]
      exact (hC_adj c₂.1 c₂.2 c₁.1 c₁.2).symm
    · simp only [fφ, Sum.elim_inr, induce_adj, completeBipartiteGraph_adj, Sum.isLeft_inr,
        Sum.isRight_inr, Bool.false_eq_true, and_false, false_and, or_self, iff_false]
      exact fun hadj ↦ hY₀'.1 ⟨c₁.1, rfl⟩ ⟨c₂.1, rfl⟩ hadj.ne hadj
  let φ : completeBipartiteGraph ↥C ↥C ≃g G.induce (G.setClosedNeighborSet S)ᶜ :=
    { Equiv.ofBijective fφ ⟨hfφ_inj, hfφ_surj⟩ with
      map_rel_iff' := fun {u v} ↦ hφ_adj u v }
  have hKCC_cm : (completeBipartiteGraph ↥C ↥C).IsCohenMacaulayGraph k :=
    (Iso.isCohenMacaulayGraph_iff k φ).mpr
      (hcm.induce_compl_setClosedNeighborSet (Set.toFinite S) hS_ind)
  have : Nonempty ↥C := ⟨⟨a, haC⟩⟩
  have hC1 : Nat.card ↥C = 1 :=
    ((isCohenMacaulayGraph_completeBipartiteGraph_iff_of_nonempty k).mp hKCC_cm).1
  have hC2 : 2 ≤ Nat.card ↥C := by
    rw [Nat.card_coe_set_eq C, ← Set.ncard_pair hab_ne]
    exact Set.ncard_le_ncard
      (Set.insert_subset_iff.mpr ⟨haC, Set.singleton_subset_iff.mpr hbC⟩) (Set.toFinite _)
  omega

/-- **Mahmoudi et al. necessity**: if a finite very well-covered graph `G` is Cohen–Macaulay over
some field `k`, then there exists a relabeling `e : Fin G.indepNum ⊕ Fin G.indepNum ≃ V`
satisfying `SimpleGraph.IsVeryWellCoveredPartition G e`. -/
theorem exists_isVeryWellCoveredPartition_of_isCohenMacaulayGraph [Fintype V] {k : Type v} [Field k]
    {G : SimpleGraph V} (hcm : G.IsCohenMacaulayGraph k) (hvwc : G.IsVeryWellCovered) :
    ∃ e : Fin G.indepNum ⊕ Fin G.indepNum ≃ V, G.IsVeryWellCoveredPartition e := by
  classical
  -- Step 1: Obtain an initial matching labeling `e₀` satisfying (a)–(d).
  obtain ⟨e₀, ha₀, hY₀', hb₀, hc₀, hd₀⟩ := exists_initial_matching_partition_data hvwc
  -- Step 2: Topologically sort the strict partial order `R' a b ↔ a ≠ b ∧ y_a ~ x_b`.
  let R' : Fin G.indepNum → Fin G.indepNum → Prop :=
    fun a b ↦ a ≠ b ∧ G.Adj (e₀ (.inr a)) (e₀ (.inl b))
  have hno_cycle : ∀ a b : Fin G.indepNum, ¬ (R' a b ∧ R' b a) := by
    rintro a b ⟨⟨hab_ne, hab_adj⟩, ⟨_, hba_adj⟩⟩
    exact not_two_cycle_of_isCohenMacaulayGraph hcm hY₀' hb₀ hc₀ hd₀ hab_ne hab_adj hba_adj
  have htrans : ∀ a b c : Fin G.indepNum, R' a b → R' b c → R' a c := by
    intro a b c hab hbc
    have hac_ne : a ≠ c := fun heq ↦ hno_cycle a b ⟨hab, heq ▸ hbc⟩
    exact ⟨hac_ne, hc₀ hab.1 hbc.1 hac_ne (e₀ (.inr a)) (Or.inr rfl) hab.2 hbc.2⟩
  obtain ⟨σ, hσ_ord⟩ := exists_topo_sort_fin R' (fun _ ha ↦ ha.1 rfl) htrans
  -- Step 3: Permute `e₀` by `σ` to preserve (a)–(d) and enforce (e).
  let e : Fin G.indepNum ⊕ Fin G.indepNum ≃ V := (Equiv.sumCongr σ σ).trans e₀
  refine ⟨e, isVeryWellCoveredPartition_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h_eq : Set.range (e ∘ Sum.inl) = Set.range (e₀ ∘ Sum.inl) := by
      ext v
      simp only [Set.mem_range, Function.comp_apply, e, Equiv.trans_apply,
        Equiv.sumCongr_apply, Sum.map_inl]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simp [hi]⟩⟩
    rwa [h_eq]
  · have h_eq : Set.range (e ∘ Sum.inr) = Set.range (e₀ ∘ Sum.inr) := by
      ext v
      simp only [Set.mem_range, Function.comp_apply, e, Equiv.trans_apply,
        Equiv.sumCongr_apply, Sum.map_inr]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simp [hi]⟩⟩
    rwa [h_eq]
  · intro i; exact hb₀ (σ i)
  · intro i j k hij hjk hik z hz hzj hjk'
    rcases hz with rfl | rfl
    · exact hc₀ (σ.injective.ne hij) (σ.injective.ne hjk) (σ.injective.ne hik)
        (e₀ (.inl (σ i))) (Or.inl rfl) hzj hjk'
    · exact hc₀ (σ.injective.ne hij) (σ.injective.ne hjk) (σ.injective.ne hik)
        (e₀ (.inr (σ i))) (Or.inr rfl) hzj hjk'
  · intro i j hadj; exact hd₀ (σ i) (σ j) hadj
  · intro i j hadj
    by_cases hij : i = j
    · exact hij.le
    · have hσ_ne : σ j ≠ σ i := σ.injective.ne (Ne.symm hij)
      exact (hσ_ord i j ⟨hσ_ne, hadj.symm⟩).le

/-- **Mahmoudi et al. (2011) Lemma 3.1**: a finite very well-covered graph `G` is Cohen–Macaulay
over a field `k` if and only if it admits a relabeling `e : Fin G.indepNum ⊕ Fin G.indepNum ≃ V`
satisfying conditions (a)–(e) (`SimpleGraph.IsVeryWellCoveredPartition`). -/
theorem isCohenMacaulayGraph_iff_exists_isVeryWellCoveredPartition [Fintype V] (k : Type v)
    [Field k] {G : SimpleGraph V} (hvwc : G.IsVeryWellCovered) :
    G.IsCohenMacaulayGraph k ↔
      ∃ e : Fin G.indepNum ⊕ Fin G.indepNum ≃ V, G.IsVeryWellCoveredPartition e :=
  ⟨fun hcm ↦ exists_isVeryWellCoveredPartition_of_isCohenMacaulayGraph hcm hvwc,
   fun ⟨_, hpart⟩ ↦ isCohenMacaulayGraph_of_isVeryWellCoveredPartition k hpart⟩

/-- Cardinality-indexed form of Mahmoudi et al. (2011) Lemma 3.1 (`Fintype.card V = 2 * h`). -/
theorem isCohenMacaulayGraph_iff_exists_isVeryWellCoveredPartition_of_card [Fintype V]
    (k : Type v) [Field k] {G : SimpleGraph V} {h : ℕ} (hvwc : G.IsVeryWellCovered)
    (hcard : Fintype.card V = 2 * h) :
    G.IsCohenMacaulayGraph k ↔ ∃ e : Fin h ⊕ Fin h ≃ V, G.IsVeryWellCoveredPartition e := by
  have hind : G.indepNum = h := by
    have h2 := (isVeryWellCovered_iff.mp hvwc).2.2
    omega
  subst hind
  exact isCohenMacaulayGraph_iff_exists_isVeryWellCoveredPartition k hvwc

end MahmoudiCharacterization

/-! ### 3. Concrete Non-Vacuity and Separation Witnesses -/

section ConcreteWitnesses

/-- Positive witness: the 4-vertex path `pathGraph 4` admits an explicit
`SimpleGraph.IsVeryWellCoveredPartition` (`x = ![1, 2]`, `y = ![0, 3]`) and is therefore
Cohen–Macaulay over `ℚ`. -/
theorem isCohenMacaulayGraph_pathGraph_four_rat :
    (pathGraph 4).IsCohenMacaulayGraph ℚ := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
    { toFun := Sum.elim ![1, 2] ![0, 3]
      invFun := ![.inr 0, .inl 0, .inl 1, .inr 1]
      left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hY : Maximal (pathGraph 4).IsIndepSet (Set.range (e ∘ Sum.inr)) := by
    refine ⟨?_, ?_⟩
    · rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ hne hadj
      fin_cases i <;> fin_cases j <;> simp_all [e, pathGraph_adj]
    · intro T hT hST v hv
      have hv0 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> decide
      have h0 : (0 : Fin 4) ∈ T := hST ⟨0, rfl⟩
      have h3 : (3 : Fin 4) ∈ T := hST ⟨1, rfl⟩
      rcases hv0 with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact (hT hv h0 (by decide) (by decide : (pathGraph 4).Adj 1 0)).elim
      · exact (hT hv h3 (by decide) (by decide : (pathGraph 4).Adj 2 3)).elim
      · exact ⟨1, rfl⟩
  have ha : (pathGraph 4).IsMinimalVertexCover (Set.range (e ∘ Sum.inl)) := by
    have hcompl : (Set.range (e ∘ Sum.inr))ᶜ = Set.range (e ∘ Sum.inl) := by
      ext v; fin_cases v <;> simp [e]
    rw [← hcompl, isMinimalVertexCover_compl_iff]
    exact hY
  have hpart : (pathGraph 4).IsVeryWellCoveredPartition e := by
    refine isVeryWellCoveredPartition_iff.mpr ⟨ha, hY, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i j k hij hjk hik; omega
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
  exact isCohenMacaulayGraph_of_isVeryWellCoveredPartition ℚ hpart

/-- Positive half of the separation witness: `completeBipartiteGraph (Fin 2) (Fin 2)` (`C_4`) is
very well-covered. -/
theorem isVeryWellCovered_completeBipartiteGraph_fin_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).IsVeryWellCovered := by
  rw [isVeryWellCovered_iff]
  refine ⟨isWellCovered_completeBipartiteGraph_iff.mpr (Or.inr (Or.inr rfl)), ?_, ?_⟩
  · rintro (i | i)
    · exact ⟨Sum.inr 0, by simp⟩
    · exact ⟨Sum.inl 0, by simp⟩
  · rw [indepNum_completeBipartiteGraph, Fintype.card_sum, Fintype.card_fin, Nat.card_fin]
    decide

/-- Negative separation witness: `completeBipartiteGraph (Fin 2) (Fin 2)` (`C_4`) is very
well-covered yet admits no `SimpleGraph.IsVeryWellCoveredPartition` (since it is not
Cohen–Macaulay over `ℚ`). -/
theorem not_exists_isVeryWellCoveredPartition_completeBipartiteGraph_fin_two :
    ¬ ∃ e : Fin (completeBipartiteGraph (Fin 2) (Fin 2)).indepNum ⊕
        Fin (completeBipartiteGraph (Fin 2) (Fin 2)).indepNum ≃ Fin 2 ⊕ Fin 2,
      (completeBipartiteGraph (Fin 2) (Fin 2)).IsVeryWellCoveredPartition e := by
  rw [← isCohenMacaulayGraph_iff_exists_isVeryWellCoveredPartition ℚ
    isVeryWellCovered_completeBipartiteGraph_fin_two]
  exact not_isCohenMacaulayGraph_completeBipartiteGraph_fin_two_rat

end ConcreteWitnesses

end SimpleGraph

end
