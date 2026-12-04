module

public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Regularization, Matching Decomposition, and Class-1 Edge Coloring for Maximum Degree Four

This module provides structural decomposition and edge-coloring tools for simple graphs of
maximum degree at most four under standard Lean axioms:

1. **Closed-form `4`-regularization (`regGraph4`)**: every finite simple graph `G` with
   `∀ v, G.degree v ≤ 4` embeds as an induced subgraph (`regGraph4Emb`) into a finite `4`-regular
   simple graph `regGraph4 G` on `V × Fin 5 × Bool` (`isRegularOfDegree_four_regGraph4`).
2. **Independent-set and matching cover (`exists_round_one`) and alternating-component swap
   (`alternating_swap_step`)**: every finite simple graph admits an independent set `I₆` and a
   matching `m₆` covering `V \ I₆`, and symmetric-difference components of two matchings have
   maximum degree at most `2` with at most two endpoints.
3. **Class-1 `4`-edge-coloring for subcubic simple graphs**: every finite simple graph `G` with
   `∀ v, G.degree v ≤ 3` admits a proper `4`-edge-coloring
   (`colorable_lineGraph_four_of_forall_degree_le_three`,
   `chromaticNumber_lineGraph_le_four_of_forall_degree_le_three`), proved by induction on edges
   via Vizing fans and Kempe alternating chains, with a concrete witness on `K_4`
   (`colorable_lineGraph_four_completeGraph_four`).

## Main declarations

- `SimpleGraph.regGraph4`, `SimpleGraph.regGraph4_adj`, `SimpleGraph.regGraph4Emb`,
  `SimpleGraph.regGraph4Emb_apply`, `SimpleGraph.isRegularOfDegree_four_regGraph4`.
- `SimpleGraph.deleteMatchGraph`, `SimpleGraph.deleteMatchGraph_adj`,
  `SimpleGraph.degree_deleteMatchGraph`, `SimpleGraph.exists_round_one`,
  `SimpleGraph.alternating_swap_step`.
- `SimpleGraph.colorable_lineGraph_four_of_forall_degree_le_three`,
  `SimpleGraph.chromaticNumber_lineGraph_le_four_of_forall_degree_le_three`,
  `SimpleGraph.colorable_lineGraph_four_completeGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

section Regularization

variable {V W : Type*}

/-! ### 1. Closed-form `4`-regularization on `V × Fin 5 × Bool` -/

/-- Closed-form `4`-regularization of any finite graph of max degree `≤ 4`, built on
`V × Fin 5 × Bool`. The original graph embeds into the `(0, false)` layer. -/
def regGraph4 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (V × Fin 5 × Bool) where
  Adj x y :=
    (x.1 = y.1 ∧ x.2.2 ≠ y.2.2 ∧
      (if x.2.2 = false then y.2.1 - x.2.1 else x.2.1 - y.2.1).val < 4 - G.degree x.1) ∨
    (x.2 = y.2 ∧ G.Adj x.1 y.1)
  symm := ⟨fun {x y} h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1.symm, h2.symm, ?_⟩
      rw [← h1]
      rcases hx : x.2.2 <;> rcases hy : y.2.2
      · exact (h2 (hx.trans hy.symm)).elim
      · simpa [hx, hy] using h3
      · simpa [hx, hy] using h3
      · exact (h2 (hx.trans hy.symm)).elim
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x h ↦ h.elim (fun ⟨_, h2, _⟩ ↦ h2 rfl) (fun ⟨_, h2⟩ ↦ G.loopless.irrefl x.1 h2)⟩

@[simp]
lemma regGraph4_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V × Fin 5 × Bool) :
    (regGraph4 G).Adj x y ↔
      (x.1 = y.1 ∧ x.2.2 ≠ y.2.2 ∧
        (if x.2.2 = false then y.2.1 - x.2.1 else x.2.1 - y.2.1).val < 4 - G.degree x.1) ∨
      (x.2 = y.2 ∧ G.Adj x.1 y.1) :=
  Iff.rfl

instance instDecidableRelRegGraph4Adj [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (regGraph4 G).Adj :=
  fun x y ↦ decidable_of_iff' _ (regGraph4_adj G x y)

/-- Canonical induced graph embedding `G ↪g regGraph4 G` onto the `(0, false)` layer. -/
def regGraph4Emb [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G ↪g regGraph4 G where
  toFun v := (v, 0, false)
  inj' _ _ h := congrArg Prod.fst h
  map_rel_iff' := by
    intro u v
    change ((u = v ∧ (false : Bool) ≠ false ∧ _) ∨ ((0, false) = (0, false) ∧ G.Adj u v)) ↔
      G.Adj u v
    simp

@[simp]
lemma regGraph4Emb_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    regGraph4Emb G v = (v, 0, false) :=
  rfl

/-- Whenever `∀ v, G.degree v ≤ 4`, `regGraph4 G` is `4`-regular. -/
lemma isRegularOfDegree_four_regGraph4 [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel (regGraph4 G).Adj]
    (hdeg : ∀ v, G.degree v ≤ 4) : (regGraph4 G).IsRegularOfDegree 4 := by
  classical
  rintro ⟨v, i, b⟩
  set r := 4 - G.degree v
  have hr5 : r ≤ 5 := by omega
  let sameLayer : Finset (V × Fin 5 × Bool) :=
    (G.neighborFinset v).map ⟨fun u ↦ (u, i, b), fun _ _ h ↦ congrArg Prod.fst h⟩
  let crossLayer : Finset (V × Fin 5 × Bool) :=
    (Finset.univ : Finset (Fin r)).map
      ⟨fun k ↦ (v, (if b = false then i + Fin.castLE hr5 k else i - Fin.castLE hr5 k), !b),
       fun k₁ k₂ h ↦ by
         have hi_eq := congrArg (fun p : V × Fin 5 × Bool ↦ p.2.1) h
         cases b
         · have hc : Fin.castLE hr5 k₁ = Fin.castLE hr5 k₂ :=
             add_left_cancel (show i + Fin.castLE hr5 k₁ = i + Fin.castLE hr5 k₂ from hi_eq)
           exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) hc)
         · have hc : Fin.castLE hr5 k₁ = Fin.castLE hr5 k₂ :=
             sub_right_inj.1 (show i - Fin.castLE hr5 k₁ = i - Fin.castLE hr5 k₂ from hi_eq)
           exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) hc)⟩
  have hdisj : Disjoint sameLayer crossLayer := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.1 hx₁
    obtain ⟨_, _, hx⟩ := Finset.mem_map.1 hx₂
    have hb := congrArg (fun p : V × Fin 5 × Bool ↦ p.2.2) hx
    cases b <;> cases hb
  have hneib : (regGraph4 G).neighborFinset (v, i, b) = sameLayer ∪ crossLayer := by
    ext ⟨u, j, c⟩
    rw [mem_neighborFinset, Finset.mem_union]
    change (((v = u ∧ b ≠ c ∧ (if b = false then j - i else i - j).val < 4 - G.degree v) ∨
        ((i, b) = (j, c) ∧ G.Adj v u)) ↔
      (u, j, c) ∈ sameLayer ∨ (u, j, c) ∈ crossLayer)
    simp only [sameLayer, crossLayer, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨huv, hbc, hlt⟩ | ⟨hij, hadj⟩)
      · right; subst huv
        have hc : c = !b := by cases b <;> cases c <;> simp_all
        subst hc
        cases b <;> simp only [Bool.true_eq_false, ↓reduceIte] at hlt ⊢
        · exact ⟨⟨(j - i).val, hlt⟩, by simp [Fin.castLE]⟩
        · exact ⟨⟨(i - j).val, hlt⟩, by simp [Fin.castLE]⟩
      · left; rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
        exact ⟨u, (mem_neighborFinset G v u).2 hadj, rfl⟩
    · rintro (⟨u', hu', h⟩ | ⟨k, h⟩)
      · right
        rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, (mem_neighborFinset G v u').1 hu'⟩
      · left
        rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨hj, hc⟩
        subst hj; subst hc
        refine ⟨rfl, by cases b <;> decide, ?_⟩
        cases b <;> simp [r, Fin.castLE, k.isLt]
  rw [← card_neighborFinset_eq_degree, hneib, Finset.card_union_of_disjoint hdisj]
  simp only [sameLayer, crossLayer, Finset.card_map, card_neighborFinset_eq_degree, Finset.card_fin]
  have := hdeg v; omega

/-! ### 2. Matching deletion, independent-set cover, and alternating-component swap -/

/-- Delete all edges of a symmetric matching `m` from a simple graph `H`. -/
def deleteMatchGraph (H : SimpleGraph V) (m : V → Option V)
    (hsym : ∀ u v, m u = some v → m v = some u) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ m u ≠ some v
  symm := ⟨fun {u v} ⟨hadj, hne⟩ ↦ ⟨hadj.symm, fun hmv ↦ hne (hsym v u hmv)⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ ↦ H.loopless.irrefl u hadj⟩

@[simp]
lemma deleteMatchGraph_adj (H : SimpleGraph V) (m : V → Option V)
    (hsym : ∀ u v, m u = some v → m v = some u) (u v : V) :
    (deleteMatchGraph H m hsym).Adj u v ↔ H.Adj u v ∧ m u ≠ some v :=
  Iff.rfl

/-- Degree of a vertex after deleting a matching `m`. -/
lemma degree_deleteMatchGraph [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {S : Finset V} {m : V → Option V} (hm : H.IsMatchOn S m)
    [DecidableRel (deleteMatchGraph H m hm.2).Adj] (u : V) :
    (deleteMatchGraph H m hm.2).degree u =
      if (m u).isSome then H.degree u - 1 else H.degree u := by
  classical
  by_cases hmu : (m u).isSome
  · obtain ⟨w, hmw⟩ := Option.isSome_iff_exists.1 hmu
    have hadj : H.Adj u w := (hm.1 u w hmw).2.2
    have hset : (deleteMatchGraph H m hm.2).neighborFinset u = (H.neighborFinset u).erase w := by
      ext z
      rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
      change (H.Adj u z ∧ m u ≠ some z) ↔ (z ≠ w ∧ H.Adj u z)
      rw [hmw]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hzw ↦ h2 (hzw ▸ rfl), h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h2, fun h ↦ h1 (Option.some.inj h).symm⟩⟩
    simp only [hmu, ↓reduceIte]
    rw [← card_neighborFinset_eq_degree, hset,
      Finset.card_erase_of_mem ((mem_neighborFinset H u w).2 hadj), card_neighborFinset_eq_degree]
  · have hnone : m u = none := Option.not_isSome_iff_eq_none.1 hmu
    have hset : (deleteMatchGraph H m hm.2).neighborFinset u = H.neighborFinset u := by
      ext z
      rw [mem_neighborFinset, mem_neighborFinset]
      change (H.Adj u z ∧ m u ≠ some z) ↔ H.Adj u z
      simp [hnone]
    simp only [hmu, Bool.false_eq_true, ↓reduceIte]
    rw [← card_neighborFinset_eq_degree, hset, card_neighborFinset_eq_degree]

/-- Every finite graph admits an independent set `I₆` and a matching `m₆` covering `V \ I₆`. -/
lemma exists_round_one [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ (I₆ : Finset V) (m₆ : V → Option V),
      G.IsIndepSet (I₆ : Set V) ∧
      G.IsMatchOn (Finset.univ \ I₆) m₆ ∧
      (∀ u ∈ Finset.univ \ I₆, (m₆ u).isSome) := by
  classical
  let score (I : Finset V) : ℕ := I.card + G.maxMatchedOn (Finset.univ \ I)
  let Inds : Finset (Finset V) := Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V)
  obtain ⟨I₆, hI₆_mem, hmax⟩ := Finset.exists_max_image Inds score
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩⟩
  have hI₆_ind : G.IsIndepSet (I₆ : Set V) := (Finset.mem_filter.1 hI₆_mem).2
  set U₁ := Finset.univ \ I₆
  obtain ⟨m₆, hm₆, hm₆_max⟩ := G.exists_isMatchOn_maxMatchedOn U₁
  refine ⟨I₆, m₆, hI₆_ind, hm₆, fun v hv ↦ by_contra fun hnot ↦ ?_⟩
  have hmv : m₆ v = none := Option.not_isSome_iff_eq_none.1 hnot
  have hv_notI : v ∉ I₆ := (Finset.mem_sdiff.1 hv).2
  by_cases hadjI : ∃ s ∈ I₆, G.Adj v s
  · obtain ⟨s, hsI, hvs⟩ := hadjI
    let I' : Finset V := I₆.erase s
    have hI'_mem : I' ∈ Inds := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hI₆_ind.mono fun _ hx ↦ Finset.mem_of_mem_erase hx⟩
    let U' : Finset V := Finset.univ \ I'
    have hsubU : U₁ ⊆ U' := Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.erase_subset s I₆)
    have hm₆' : G.IsMatchOn U' m₆ := isMatchOn_mono hm₆ hsubU
    have hms : m₆ s = none := isMatchOn_none_of_notMem hm₆ (by simp [U₁, hsI])
    have hvU' : v ∈ U' := Finset.mem_sdiff.2
      ⟨Finset.mem_univ v, fun h ↦ hv_notI (Finset.mem_of_mem_erase h)⟩
    have hsU' : s ∈ U' := Finset.mem_sdiff.2 ⟨Finset.mem_univ s, Finset.notMem_erase s I₆⟩
    let m' : V → Option V := fun x ↦ if x = v then some s else if x = s then some v else m₆ x
    have hm' : G.IsMatchOn U' m' := by
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · dsimp [m'] at hxy; split_ifs at hxy with h1 h2
        · cases hxy; exact ⟨h1 ▸ hvU', hsU', h1 ▸ hvs⟩
        · cases hxy; exact ⟨h2 ▸ hsU', hvU', h2 ▸ hvs.symm⟩
        · exact hm₆'.1 x y hxy
      · dsimp [m'] at hxy ⊢; split_ifs at hxy with h1 h2
        · cases hxy; simp [hvs.ne.symm, h1]
        · cases hxy; simp [h2]
        · have hyv : y ≠ v := fun h ↦ by have := hm₆.2 x y hxy; rw [h, hmv] at this; cases this
          have hys : y ≠ s := fun h ↦ by have := hm₆.2 x y hxy; rw [h, hms] at this; cases this
          simp [hyv, hys, hm₆.2 x y hxy]
    have hm'_card : matchedOn U' m' = matchedOn U₁ m₆ + 2 := by
      have heq0 : matchedOn U₁ m₆ = matchedOn U' m₆ := matchedOn_eq_of_isMatchOn hm₆ hsubU
      have hfilt : U'.filter (fun x ↦ (m' x).isSome) =
          insert v (insert s (U'.filter fun x ↦ (m₆ x).isSome)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hxv : x = v
        · subst hxv; simp [m', hvU']
        · by_cases hxs : x = s
          · subst hxs; simp [m', hsU', hvs.ne.symm]
          · simp [m', hxv, hxs]
      rw [matchedOn_def, hfilt, Finset.card_insert_of_notMem (by simp [hvs.ne, hmv]),
        Finset.card_insert_of_notMem (by simp [hms]), ← matchedOn_def, ← heq0]
    have hle_sup : matchedOn U' m' ≤ G.maxMatchedOn U' := matchedOn_le_maxMatchedOn hm'
    have hle_sc := hmax I' hI'_mem
    have hcard_I' : I'.card + 1 = I₆.card := Finset.card_erase_add_one hsI
    dsimp [score, U₁, U'] at hle_sc hm₆_max hle_sup hm'_card; omega
  · push Not at hadjI
    let I' : Finset V := insert v I₆
    have hI'_ind : G.IsIndepSet (I' : Set V) := fun x hx y hy hxy ↦ by
      rcases Finset.mem_insert.1 hx with rfl | hxI <;> rcases Finset.mem_insert.1 hy with rfl | hyI
      · exact (hxy rfl).elim
      · exact hadjI y hyI
      · exact fun h ↦ hadjI x hxI h.symm
      · exact hI₆_ind hxI hyI hxy
    let U' : Finset V := Finset.univ \ I'
    have hm₆' : G.IsMatchOn U' m₆ := ⟨fun x y hxy ↦ by
      obtain ⟨hxU, hyU, hadj⟩ := hm₆.1 x y hxy
      have hxv : x ≠ v := fun h ↦ by rw [h, hmv] at hxy; cases hxy
      have hyv : y ≠ v := fun h ↦ by have := hm₆.2 x y hxy; rw [h, hmv] at this; cases this
      exact ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ x, fun h ↦
          (Finset.mem_insert.1 h).elim hxv (Finset.mem_sdiff.1 hxU).2⟩,
        Finset.mem_sdiff.2 ⟨Finset.mem_univ y, fun h ↦
          (Finset.mem_insert.1 h).elim hyv (Finset.mem_sdiff.1 hyU).2⟩,
        hadj⟩, hm₆.2⟩
    have hm'_card : matchedOn U' m₆ = matchedOn U₁ m₆ :=
      matchedOn_eq_of_isMatchOn hm₆'
        (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert v I₆))
    have hle_sup : matchedOn U' m₆ ≤ G.maxMatchedOn U' := matchedOn_le_maxMatchedOn hm₆'
    have hle_sc := hmax I' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hI'_ind⟩)
    have hcard_I' : I'.card = I₆.card + 1 := Finset.card_insert_of_notMem hv_notI
    dsimp [score, U₁, U'] at hle_sc hm₆_max hle_sup hm'_card; omega

private def symmDiffGraph (m₁ m₂ : V → Option V)
    (hs₁ : ∀ u v, m₁ u = some v → m₁ v = some u)
    (hs₂ : ∀ u v, m₂ u = some v → m₂ v = some u)
    (hir₁ : ∀ u, m₁ u ≠ some u) (hir₂ : ∀ u, m₂ u ≠ some u) : SimpleGraph V where
  Adj u v := (m₁ u = some v ∧ m₂ u ≠ some v) ∨ (m₂ u = some v ∧ m₁ u ≠ some v)
  symm := ⟨fun {u v} h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨hs₁ u v h1, fun hm₂ ↦ h2 (hs₂ v u hm₂)⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨hs₂ u v h1, fun hm₁ ↦ h2 (hs₁ v u hm₁)⟩)⟩
  loopless := ⟨fun u h ↦ h.elim (fun ⟨h1, _⟩ ↦ hir₁ u h1) (fun ⟨h1, _⟩ ↦ hir₂ u h1)⟩

private lemma card_deg_le_one_le_two [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg2 : ∀ w : W, H.degree w ≤ 2) :
    (Finset.univ.filter fun w : W ↦ H.degree w ≤ 1).card ≤ 2 := by
  classical
  obtain ⟨T, hTle, hTree⟩ := hconn.exists_isTree_le
  have hTcard : T.edgeFinset.card + 1 = Fintype.card W := hTree.card_edgeFinset
  have hE_le : T.edgeFinset.card ≤ H.edgeFinset.card :=
    Finset.card_le_card (edgeFinset_mono hTle)
  have hsum_eq : ∑ w : W, H.degree w = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  set S₁ := Finset.univ.filter fun w : W ↦ H.degree w ≤ 1
  set S₂ := Finset.univ.filter fun w : W ↦ ¬ H.degree w ≤ 1
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
    (p := fun w : W ↦ H.degree w ≤ 1)
  change S₁.card + S₂.card = (Finset.univ : Finset W).card at hpart
  rw [Finset.card_univ] at hpart
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext w
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun _ h1 h2 ↦
    (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
  have hsum_ub : ∑ w : W, H.degree w ≤ S₁.card + 2 * S₂.card := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ w ∈ S₁, H.degree w ≤ S₁.card := by
      calc ∑ w ∈ S₁, H.degree w
          ≤ ∑ _ ∈ S₁, 1 := Finset.sum_le_sum fun w hw ↦ (Finset.mem_filter.1 hw).2
        _ = S₁.card := by simp
    have h2 : ∑ w ∈ S₂, H.degree w ≤ 2 * S₂.card := by
      calc ∑ w ∈ S₂, H.degree w ≤ ∑ _ ∈ S₂, 2 := Finset.sum_le_sum fun w _ ↦ hdeg2 w
        _ = 2 * S₂.card := by simp [Nat.mul_comm]
    omega
  omega

/-- Symmetric-difference component swap between two matchings `m₁, m₂` on `G₁`. -/
lemma alternating_swap_step [Fintype V] [DecidableEq V] {G₁ : SimpleGraph V}
    {m₁ m₂ : V → Option V} (hm₁ : G₁.IsMatchOn Finset.univ m₁)
    (hm₂ : G₁.IsMatchOn Finset.univ m₂) :
    ∃ compOf : V → Finset V,
      ∀ x : V, m₁ x = none → (m₂ x).isSome →
        x ∈ compOf x ∧
        (∀ z : V, z ∈ compOf x → compOf z = compOf x) ∧
        G₁.IsMatchOn Finset.univ (fun u ↦ if u ∈ compOf x then m₂ u else m₁ u) ∧
        ((compOf x).filter fun u ↦ m₂ u = none).card ≤ 1 ∧
        ((compOf x).filter fun u ↦ m₁ u = none ∨ m₂ u = none).card ≤ 2 := by
  classical
  have hir₁ : ∀ u, m₁ u ≠ some u := fun u h ↦ G₁.loopless.irrefl u (hm₁.1 u u h).2.2
  have hir₂ : ∀ u, m₂ u ≠ some u := fun u h ↦ G₁.loopless.irrefl u (hm₂.1 u u h).2.2
  let H := symmDiffGraph m₁ m₂ hm₁.2 hm₂.2 hir₁ hir₂
  let compOf (x : V) : Finset V := Finset.univ.filter fun y ↦ H.Reachable x y
  have hdeg2 : ∀ u : V, H.degree u ≤ 2 := fun u ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hsub : H.neighborFinset u ⊆ (m₁ u).toFinset ∪ (m₂ u).toFinset := fun v hv ↦ by
      rcases (mem_neighborFinset H u v).1 hv with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Finset.mem_union_left _ (Option.mem_toFinset.2 h1)
      · exact Finset.mem_union_right _ (Option.mem_toFinset.2 h1)
    calc (H.neighborFinset u).card ≤ ((m₁ u).toFinset ∪ (m₂ u).toFinset).card :=
          Finset.card_le_card hsub
      _ ≤ (m₁ u).toFinset.card + (m₂ u).toFinset.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := by cases m₁ u <;> cases m₂ u <;> simp
      _ = 2 := rfl
  refine ⟨compOf, fun x hx₁ hx₂ ↦ ?_⟩
  have hx_mem : x ∈ compOf x := Finset.mem_filter.2 ⟨Finset.mem_univ x, Reachable.refl x⟩
  have hcomp_eq : ∀ z ∈ compOf x, compOf z = compOf x := fun z hz ↦ by
    have hxz := (Finset.mem_filter.1 hz).2
    ext y; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hxz.trans, hxz.symm.trans⟩
  have hnot_eq_some : ∀ u ∈ compOf x, ∀ v, ¬ (m₁ u = some v ∧ m₂ u = some v) := by
    rintro u hu v ⟨h1, h2⟩
    obtain ⟨p⟩ := (Finset.mem_filter.1 hu).2.symm
    cases p with
    | nil => rw [hx₁] at h1; cases h1
    | @cons _ b _ hab _ =>
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hb (h2.trans (h1.symm.trans ha))
      · exact hb (h1.trans (h2.symm.trans ha))
  have hclosed₁ : ∀ u w : V, m₁ u = some w → (u ∈ compOf x ↔ w ∈ compOf x) := fun u w huw ↦
    ⟨fun hu ↦ Finset.mem_filter.2 ⟨Finset.mem_univ w, (Finset.mem_filter.1 hu).2.trans
        (Adj.reachable (Or.inl ⟨huw, fun h2 ↦ hnot_eq_some u hu w ⟨huw, h2⟩⟩))⟩,
     fun hw ↦ Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hw).2.trans
        (Adj.reachable (Or.inl ⟨hm₁.2 u w huw, fun h2 ↦
          hnot_eq_some w hw u ⟨hm₁.2 u w huw, h2⟩⟩))⟩⟩
  have hclosed₂ : ∀ u w : V, m₂ u = some w → (u ∈ compOf x ↔ w ∈ compOf x) := fun u w huw ↦
    ⟨fun hu ↦ Finset.mem_filter.2 ⟨Finset.mem_univ w, (Finset.mem_filter.1 hu).2.trans
        (Adj.reachable (Or.inr ⟨huw, fun h1 ↦ hnot_eq_some u hu w ⟨h1, huw⟩⟩))⟩,
     fun hw ↦ Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hw).2.trans
        (Adj.reachable (Or.inr ⟨hm₂.2 u w huw, fun h1 ↦
          hnot_eq_some w hw u ⟨h1, hm₂.2 u w huw⟩⟩))⟩⟩
  have hflip : G₁.IsMatchOn Finset.univ (fun u ↦ if u ∈ compOf x then m₂ u else m₁ u) := by
    refine ⟨fun u w huw ↦ ?_, fun u w huw ↦ ?_⟩
    · dsimp only at huw
      by_cases hu : u ∈ compOf x <;> simp only [hu, ↓reduceIte] at huw
      · exact hm₂.1 u w huw
      · exact hm₁.1 u w huw
    · dsimp only at huw ⊢
      by_cases hu : u ∈ compOf x <;> simp only [hu, ↓reduceIte] at huw
      · simp [(hclosed₂ u w huw).1 hu, hm₂.2 u w huw]
      · simp [show w ∉ compOf x from fun hw ↦ hu ((hclosed₁ u w huw).2 hw), hm₁.2 u w huw]
  let C : Set V := (compOf x : Set V)
  have hconnC : (H.induce C).Connected := by
    have _ : Nonempty C := ⟨⟨x, hx_mem⟩⟩
    have hreach_x : ∀ y : C, (H.induce C).Reachable ⟨x, hx_mem⟩ y := fun y ↦ by
      obtain ⟨p⟩ := (Finset.mem_filter.1 y.2).2
      exact ⟨p.induce C fun z hz ↦ Finset.mem_filter.2 ⟨Finset.mem_univ z,
        (p.takeUntil z hz).reachable⟩⟩
    exact Connected.mk fun a b ↦ (hreach_x a).symm.trans (hreach_x b)
  have hdegC_le : ∀ y : C, (H.induce C).degree y ≤ 2 := fun y ↦
    (Finset.card_le_card_of_injOn Subtype.val
      (fun z hz ↦ Finset.mem_coe.2 ((mem_neighborFinset H y.1 z.1).2
        ((mem_neighborFinset (H.induce C) y z).1 hz)))
      (fun _ _ _ _ h ↦ Subtype.ext h)).trans (hdeg2 y.1)
  have hdegC_le_one : ∀ y : C, (m₁ y.1 = none ∨ m₂ y.1 = none) → (H.induce C).degree y ≤ 1 := by
    rintro y (hy₁ | hy₂)
    · rw [← card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      refine (Finset.card_le_card (t := (m₂ y.1).toFinset) fun z hz ↦ ?_).trans
        (by cases m₂ y.1 <;> simp)
      obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
      rcases induce_adj.1 ((mem_neighborFinset (H.induce C) y z').1 hz') with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hy₁] at h1; cases h1
      · exact Option.mem_toFinset.2 h1
    · rw [← card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      refine (Finset.card_le_card (t := (m₁ y.1).toFinset) fun z hz ↦ ?_).trans
        (by cases m₁ y.1 <;> simp)
      obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
      rcases induce_adj.1 ((mem_neighborFinset (H.induce C) y z').1 hz') with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Option.mem_toFinset.2 h1
      · rw [hy₂] at h1; cases h1
  have hcard_le2 : ((compOf x).filter fun u ↦ m₁ u = none ∨ m₂ u = none).card ≤ 2 := by
    have hle2 := card_deg_le_one_le_two hconnC hdegC_le
    let f : V → C := fun u ↦ if hu : u ∈ compOf x then ⟨u, hu⟩ else ⟨x, hx_mem⟩
    refine (Finset.card_le_card_of_injOn f (fun u hu ↦ ?_) (fun a ha b hb hab ↦ ?_)).trans hle2
    · obtain ⟨huC, hor⟩ := Finset.mem_filter.1 hu
      simp [f, huC, hdegC_le_one ⟨u, huC⟩ hor]
    · simpa [f, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 hb).1] using
        congrArg Subtype.val hab
  have hnone₂_card : ((compOf x).filter fun u ↦ m₂ u = none).card ≤ 1 := by
    have hx_not : x ∉ (compOf x).filter fun u ↦ m₂ u = none := by
      simp [Option.isSome_iff_ne_none.1 hx₂]
    have hsub : insert x ((compOf x).filter fun u ↦ m₂ u = none) ⊆
        (compOf x).filter fun u ↦ m₁ u = none ∨ m₂ u = none := fun u hu ↦ by
      rcases Finset.mem_insert.1 hu with rfl | hu'
      · exact Finset.mem_filter.2 ⟨hx_mem, Or.inl hx₁⟩
      · obtain ⟨huC, hu₂⟩ := Finset.mem_filter.1 hu'
        exact Finset.mem_filter.2 ⟨huC, Or.inr hu₂⟩
    have := (Finset.card_le_card hsub).trans hcard_le2
    rw [Finset.card_insert_of_notMem hx_not] at this; omega
  exact ⟨hx_mem, hcomp_eq, hflip, hnone₂_card, hcard_le2⟩

/-! ### 3. Class-1 `4`-edge-coloring when degree-`4` vertices are independent -/

private def IsPartEdge4 (G : SimpleGraph W) (c : Sym2 W → Option (Fin 4)) : Prop :=
  (∀ e a, c e = some a → e ∈ G.edgeSet) ∧
  (∀ v w₁ w₂ a, c s(v, w₁) = some a → c s(v, w₂) = some a → w₁ = w₂)

private def IsFree4 (c : Sym2 W → Option (Fin 4)) (v : W) (a : Fin 4) : Prop :=
  ∀ w, c s(v, w) ≠ some a

private lemma isPartEdge4_adj {G : SimpleGraph W} {c : Sym2 W → Option (Fin 4)}
    (hc : IsPartEdge4 G c) {u v : W} {a : Fin 4} (h : c s(u, v) = some a) : G.Adj u v :=
  (G.mem_edgeSet).1 (hc.1 s(u, v) a h)

private lemma isPartEdge4_update_none [DecidableEq W] {G : SimpleGraph W}
    {c : Sym2 W → Option (Fin 4)} (hc : IsPartEdge4 G c) (e₀ : Sym2 W) :
    IsPartEdge4 G (Function.update c e₀ none) := by
  refine ⟨fun e a h ↦ ?_, fun v w₁ w₂ a h₁ h₂ ↦ ?_⟩
  · by_cases he : e = e₀
    · simp [he] at h
    · exact hc.1 e a (by simpa [he] using h)
  · by_cases h₁' : s(v, w₁) = e₀
    · simp [h₁'] at h₁
    · by_cases h₂' : s(v, w₂) = e₀
      · simp [h₂'] at h₂
      · exact hc.2 v w₁ w₂ a (by simpa [h₁'] using h₁) (by simpa [h₂'] using h₂)

private lemma isPartEdge4_update_some [DecidableEq W] {G : SimpleGraph W}
    {c : Sym2 W → Option (Fin 4)} (hc : IsPartEdge4 G c) {x y : W} {a : Fin 4}
    (hxy : G.Adj x y) (hx : IsFree4 c x a) (hy : IsFree4 c y a) :
    IsPartEdge4 G (Function.update c s(x, y) (some a)) := by
  have hfree_end : ∀ v w, s(v, w) = s(x, y) → ∀ w', c s(v, w') ≠ some a := by
    intro v w hvw w'
    have hv : v = x ∨ v = y := by
      have : v ∈ s(x, y) := hvw ▸ Sym2.mem_mk_left v w
      simpa [Sym2.mem_iff] using this
    exact hv.elim (fun h ↦ h ▸ hx w') (fun h ↦ h ▸ hy w')
  refine ⟨fun e b h ↦ ?_, fun v w₁ w₂ b h₁ h₂ ↦ ?_⟩
  · by_cases he : e = s(x, y)
    · simpa [he] using G.mem_edgeSet.2 hxy
    · exact hc.1 e b (by simpa [he] using h)
  · by_cases h₁' : s(v, w₁) = s(x, y) <;> by_cases h₂' : s(v, w₂) = s(x, y)
    · have hsym : s(v, w₁) = s(v, w₂) := h₁'.trans h₂'.symm
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hw⟩ | ⟨_, hw⟩
      · exact hw
      · exfalso
        have hdiag : s(x, y).IsDiag := by rw [← h₁', hw]; exact Sym2.mk_isDiag_iff.2 rfl
        exact G.not_isDiag_of_mem_edgeSet hxy hdiag
    · rw [h₁', Function.update_self] at h₁
      rw [Function.update_of_ne h₂'] at h₂
      exact False.elim (hfree_end v w₁ h₁' w₂ ((Option.some.inj h₁).symm ▸ h₂))
    · rw [Function.update_of_ne h₁'] at h₁
      rw [h₂', Function.update_self] at h₂
      exact False.elim (hfree_end v w₂ h₂' w₁ ((Option.some.inj h₂).symm ▸ h₁))
    · exact hc.2 v w₁ w₂ b (by simpa [h₁'] using h₁) (by simpa [h₂'] using h₂)

private lemma exists_isFree4 [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    {c : Sym2 W → Option (Fin 4)} (hc : IsPartEdge4 G c) {v : W} (hlt : G.degree v < 4) :
    ∃ a : Fin 4, IsFree4 c v a := by
  classical
  let used : Finset (Fin 4) := Finset.univ.filter fun a ↦ ∃ w, c s(v, w) = some a
  have hle : used.card ≤ (G.neighborFinset v).card := by
    refine Finset.card_le_card_of_injOn
      (fun a ↦ if h : ∃ w, c s(v, w) = some a then h.choose else v) ?_ ?_
    · intro a ha
      have h : ∃ w, c s(v, w) = some a := (Finset.mem_filter.1 ha).2
      simp only [h, ↓reduceDIte, Finset.mem_coe, mem_neighborFinset]
      exact isPartEdge4_adj hc h.choose_spec
    · intro a₁ ha₁ a₂ ha₂ heq
      have h₁ : ∃ w, c s(v, w) = some a₁ := (Finset.mem_filter.1 ha₁).2
      have h₂ : ∃ w, c s(v, w) = some a₂ := (Finset.mem_filter.1 ha₂).2
      simp only [h₁, h₂, ↓reduceDIte] at heq
      exact Option.some.inj (by rw [← h₁.choose_spec, heq, h₂.choose_spec])
  have hlt' : used.card < (Finset.univ : Finset (Fin 4)).card := by
    rw [card_neighborFinset_eq_degree] at hle; simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
  exact ⟨a, fun w hw ↦ ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, w, hw⟩)⟩

private def kempeGraph4 (c : Sym2 W → Option (Fin 4)) (α β : Fin 4) : SimpleGraph W where
  Adj u v := u ≠ v ∧ (c s(u, v) = some α ∨ c s(u, v) = some β)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma kempeGraph4_deg_le_two {G : SimpleGraph W} {c : Sym2 W → Option (Fin 4)}
    (hc : IsPartEdge4 G c) (α β : Fin 4) (z w₁ w₂ w₃ : W)
    (h₁ : (kempeGraph4 c α β).Adj z w₁) (h₂ : (kempeGraph4 c α β).Adj z w₂)
    (h₃ : (kempeGraph4 c α β).Adj z w₃) : w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  rcases h₁.2 with h₁ | h₁ <;> rcases h₂.2 with h₂ | h₂ <;> rcases h₃.2 with h₃ | h₃
  · exact Or.inl (hc.2 z w₁ w₂ α h₁ h₂)
  · exact Or.inl (hc.2 z w₁ w₂ α h₁ h₂)
  · exact Or.inr (Or.inl (hc.2 z w₁ w₃ α h₁ h₃))
  · exact Or.inr (Or.inr (hc.2 z w₂ w₃ β h₂ h₃))
  · exact Or.inr (Or.inr (hc.2 z w₂ w₃ α h₂ h₃))
  · exact Or.inr (Or.inl (hc.2 z w₁ w₃ β h₁ h₃))
  · exact Or.inl (hc.2 z w₁ w₂ β h₁ h₂)
  · exact Or.inl (hc.2 z w₁ w₂ β h₁ h₂)

private lemma not_reachable_all_three_kempe4 [Finite W] {G : SimpleGraph W}
    {c : Sym2 W → Option (Fin 4)} (hc : IsPartEdge4 G c) {α β : Fin 4} {x y₁ y₂ : W}
    (hxy₁ : x ≠ y₁) (hxy₂ : x ≠ y₂) (hy₁₂ : y₁ ≠ y₂)
    (hx : IsFree4 c x α) (hy₁ : IsFree4 c y₁ β) (hy₂ : IsFree4 c y₂ β) :
    ¬ ((kempeGraph4 c α β).Reachable x y₁ ∧ (kempeGraph4 c α β).Reachable x y₂) := by
  classical
  have := Fintype.ofFinite W
  rintro ⟨hr₁, hr₂⟩
  let H := kempeGraph4 c α β
  let C : Set W := {z | H.Reachable x z}
  have _ : Nonempty C := ⟨⟨x, Reachable.refl x⟩⟩
  have hconnC : (H.induce C).Connected := by
    have hrx : ∀ z : C, (H.induce C).Reachable ⟨x, Reachable.refl x⟩ z := fun z ↦ by
      obtain ⟨p⟩ := z.2
      exact ⟨p.induce C fun u hu ↦ (p.takeUntil u hu).reachable⟩
    exact Connected.mk fun a b ↦ (hrx a).symm.trans (hrx b)
  have hdeg2 : ∀ z : C, (H.induce C).degree z ≤ 2 := fun z ↦ by
    rw [← card_neighborFinset_eq_degree]
    by_contra hgt
    push Not at hgt
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.1 hgt
    rw [mem_neighborFinset, induce_adj] at ha hb hd
    rcases kempeGraph4_deg_le_two hc α β z.1 a.1 b.1 d.1 ha hb hd with h | h | h
    · exact hab (Subtype.ext h)
    · exact had (Subtype.ext h)
    · exact hbd (Subtype.ext h)
  have hdeg1 : ∀ z : W, IsFree4 c z α ∨ IsFree4 c z β →
      ∀ hz : z ∈ C, (H.induce C).degree ⟨z, hz⟩ ≤ 1 := by
    intro z hfree hz
    rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
    intro a ha b hb
    rw [mem_neighborFinset, induce_adj] at ha hb
    apply Subtype.ext
    rcases hfree with hα | hβ
    · exact hc.2 z a.1 b.1 β (ha.2.resolve_left (hα a.1)) (hb.2.resolve_left (hα b.1))
    · exact hc.2 z a.1 b.1 α (ha.2.resolve_right (hβ a.1)) (hb.2.resolve_right (hβ b.1))
  let S : Finset C := {⟨x, Reachable.refl x⟩, ⟨y₁, hr₁⟩, ⟨y₂, hr₂⟩}
  have hsub : S ⊆ Finset.univ.filter fun z : C ↦ (H.induce C).degree z ≤ 1 := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    refine Finset.mem_filter.2 ⟨Finset.mem_univ z, ?_⟩
    rcases hz with rfl | rfl | rfl
    · exact hdeg1 x (Or.inl hx) _
    · exact hdeg1 y₁ (Or.inr hy₁) _
    · exact hdeg1 y₂ (Or.inr hy₂) _
  have hcard3 : S.card = 3 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hy₁₂]
    · simp [hxy₁, hxy₂]
  have hle2 := (Finset.card_le_card hsub).trans (card_deg_le_one_le_two hconnC hdeg2)
  omega

private noncomputable def swapKempe4 (c : Sym2 W → Option (Fin 4))
    (α β : Fin 4) (x : W) : Sym2 W → Option (Fin 4) := by
  classical
  exact Sym2.lift ⟨fun u v ↦
    if (kempeGraph4 c α β).Reachable x u then (c s(u, v)).map (Equiv.swap α β) else c s(u, v),
    fun u v ↦ by
      dsimp only
      by_cases hu : (kempeGraph4 c α β).Reachable x u <;>
        by_cases hv : (kempeGraph4 c α β).Reachable x v
      · simp [hu, hv, Sym2.eq_swap]
      · simp only [hu, hv, ↓reduceIte]
        cases hcv : c s(u, v) with
        | none => simp [Sym2.eq_swap, hcv]
        | some δ =>
          by_cases hδ : δ = α ∨ δ = β
          · have huv : u ≠ v := fun heq ↦ hv (heq ▸ hu)
            exact (hv (hu.trans (Adj.reachable ⟨huv, hδ.elim (fun h ↦ Or.inl (h ▸ hcv))
              (fun h ↦ Or.inr (h ▸ hcv))⟩))).elim
          · push Not at hδ
            simp [Sym2.eq_swap, hcv, Equiv.swap_apply_of_ne_of_ne hδ.1 hδ.2]
      · simp only [hu, hv, ↓reduceIte]
        cases hcv : c s(u, v) with
        | none => simp [Sym2.eq_swap, hcv]
        | some δ =>
          by_cases hδ : δ = α ∨ δ = β
          · have huv : v ≠ u := fun heq ↦ hu (heq ▸ hv)
            exact (hu (hv.trans (Adj.reachable ⟨huv, hδ.elim
              (fun h ↦ Or.inl (by simpa [Sym2.eq_swap] using h ▸ hcv))
              (fun h ↦ Or.inr (by simpa [Sym2.eq_swap] using h ▸ hcv))⟩))).elim
          · push Not at hδ
            simp [Sym2.eq_swap, hcv, Equiv.swap_apply_of_ne_of_ne hδ.1 hδ.2]
      · simp [hu, hv, Sym2.eq_swap]⟩

private lemma swapKempe4_apply_mk (c : Sym2 W → Option (Fin 4))
    (α β : Fin 4) (x u v : W) :
    swapKempe4 c α β x s(u, v) =
      by classical
         exact if (kempeGraph4 c α β).Reachable x u then (c s(u, v)).map (Equiv.swap α β)
         else c s(u, v) := rfl

private lemma isPartEdge4_swapKempe4 {G : SimpleGraph W}
    {c : Sym2 W → Option (Fin 4)} (hc : IsPartEdge4 G c) (α β : Fin 4) (x : W) :
    IsPartEdge4 G (swapKempe4 c α β x) := by
  classical
  refine ⟨fun e a h ↦ ?_, fun v w₁ w₂ a h₁ h₂ ↦ ?_⟩
  · induction e using Sym2.ind with | _ u v =>
    rw [swapKempe4_apply_mk] at h
    split_ifs at h with hr
    · cases hcv : c s(u, v) with
      | none => simp [hcv] at h
      | some δ => exact hc.1 s(u, v) δ hcv
    · exact hc.1 s(u, v) a h
  · rw [swapKempe4_apply_mk] at h₁ h₂
    split_ifs at h₁ h₂ with hr
    · cases hcv₁ : c s(v, w₁) with
      | none => simp [hcv₁] at h₁
      | some δ₁ =>
        cases hcv₂ : c s(v, w₂) with
        | none => simp [hcv₂] at h₂
        | some δ₂ =>
          simp only [hcv₁, hcv₂, Option.map_some, Option.some.injEq] at h₁ h₂
          have hδeq : δ₁ = δ₂ := (Equiv.swap α β).injective (h₁.trans h₂.symm)
          exact hc.2 v w₁ w₂ δ₁ hcv₁ (hδeq ▸ hcv₂)
    · exact hc.2 v w₁ w₂ a h₁ h₂

private lemma isFree4_swapKempe4_of_ne (c : Sym2 W → Option (Fin 4))
    {α β γ : Fin 4} (hγα : γ ≠ α) (hγβ : γ ≠ β) (x v : W) (hfree : IsFree4 c v γ) :
    IsFree4 (swapKempe4 c α β x) v γ := by
  classical
  intro w hw
  rw [swapKempe4_apply_mk] at hw
  split_ifs at hw with hr
  · cases hcv : c s(v, w) with
    | none => simp [hcv] at hw
    | some δ =>
      simp only [hcv, Option.map_some, Option.some.injEq] at hw
      have hδ : δ = γ := by
        calc δ = Equiv.swap α β (Equiv.swap α β δ) := (Equiv.swap_apply_self α β δ).symm
          _ = Equiv.swap α β γ := by rw [hw]
          _ = γ := Equiv.swap_apply_of_ne_of_ne hγα hγβ
      exact hfree w (hδ ▸ hcv)
  · exact hfree w hw

private lemma isFree4_swapKempe4_of_not_reachable (c : Sym2 W → Option (Fin 4))
    {α β : Fin 4} {x v : W} (hnot : ¬ (kempeGraph4 c α β).Reachable x v) {γ : Fin 4}
    (hfree : IsFree4 c v γ) : IsFree4 (swapKempe4 c α β x) v γ := by
  classical
  intro w hw
  rw [swapKempe4_apply_mk] at hw
  simp only [hnot, ↓reduceIte] at hw
  exact hfree w hw

private lemma isFree4_swapKempe4_swap_of_reachable (c : Sym2 W → Option (Fin 4))
    {α β : Fin 4} {x v : W} (hreach : (kempeGraph4 c α β).Reachable x v) {γ : Fin 4}
    (hfree : IsFree4 c v γ) : IsFree4 (swapKempe4 c α β x) v (Equiv.swap α β γ) := by
  classical
  intro w hw
  rw [swapKempe4_apply_mk] at hw
  simp only [hreach, ↓reduceIte] at hw
  cases hcv : c s(v, w) with
  | none => simp [hcv] at hw
  | some δ =>
    simp only [hcv, Option.map_some, Option.some.injEq] at hw
    exact hfree w ((Equiv.swap α β).injective hw ▸ hcv)

private def IsFan4 (G : SimpleGraph W) (c : Sym2 W → Option (Fin 4)) (x : W) (F : List W) : Prop :=
  F.Nodup ∧
  (∀ y ∈ F, G.Adj x y) ∧
  F ≠ [] ∧
  (∀ h0 : F ≠ [], c s(x, F[0]'(List.length_pos_of_ne_nil h0)) = none) ∧
  ∀ (i : ℕ) (hi : i + 1 < F.length),
    ∃ a : Fin 4, c s(x, F[i + 1]) = some a ∧ IsFree4 c (F[i]'(Nat.lt_of_succ_lt hi)) a

private lemma shiftFan4_and_color {G : SimpleGraph W} (x : W) (β : Fin 4) :
    ∀ (F : List W) (c : Sym2 W → Option (Fin 4)) (hF : F ≠ []),
      IsPartEdge4 G c →
      IsFan4 G c x F →
      IsFree4 c x β →
      IsFree4 c (F.getLast hF) β →
      ∃ c' : Sym2 W → Option (Fin 4), IsPartEdge4 G c' ∧
        ∀ e, (c' e).isSome ↔ e = s(x, F[0]'(List.length_pos_of_ne_nil hF)) ∨ (c e).isSome
  | [], _, hF, _, _, _, _ => False.elim (hF rfl)
  | [y₀], c, _, hc, hfan, hxβ, hyβ => by
    classical
    refine ⟨Function.update c s(x, y₀) (some β),
      isPartEdge4_update_some hc (hfan.2.1 y₀ (by simp)) hxβ hyβ, fun e ↦ ?_⟩
    by_cases he : e = s(x, y₀) <;> simp [he]
  | y₀ :: y₁ :: rest, c, _, hc, hfan, hxβ, hyβ => by
    classical
    obtain ⟨hnodup, hadj, _, _, hstep⟩ := hfan
    obtain ⟨a₁, ha₁_col, ha₁_free⟩ := hstep 0 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha₁_col ha₁_free
    have hy₀_notMem : y₀ ∉ y₁ :: rest := (List.nodup_cons.1 hnodup).1
    have hpair_ne : ∀ y ∈ y₁ :: rest, s(x, y) ≠ s(x, y₀) := by
      intro y hy heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hy₀_notMem hy
      · exact G.loopless.irrefl x (hadj x (by simp))
    let c₀ := Function.update c s(x, y₁) none
    have hc₀ : IsPartEdge4 G c₀ := isPartEdge4_update_none hc s(x, y₁)
    have hc₀_x : IsFree4 c₀ x a₁ := fun w hw ↦ by
      by_cases h : s(x, w) = s(x, y₁)
      · simp [c₀, h] at hw
      · exact h (by rw [hc.2 x w y₁ a₁ (by simpa [c₀, h] using hw) ha₁_col])
    have hc₀_y₀ : IsFree4 c₀ y₀ a₁ := fun w hw ↦ by
      by_cases h : s(y₀, w) = s(x, y₁)
      · simp [c₀, h] at hw
      · exact ha₁_free w (by simpa [c₀, h] using hw)
    let c₁ := Function.update c₀ s(x, y₀) (some a₁)
    have hc₁ : IsPartEdge4 G c₁ := isPartEdge4_update_some hc₀ (hadj y₀ (by simp)) hc₀_x hc₀_y₀
    have hc₁_free_of_ne : ∀ v, v ≠ x → v ≠ y₀ → ∀ γ, IsFree4 c v γ → IsFree4 c₁ v γ := by
      intro v hvx hvy₀ γ hfree w hw
      have hne0 : s(v, w) ≠ s(x, y₀) := fun heq ↦
        (Sym2.mem_iff.1 (heq ▸ Sym2.mem_mk_left v w)).elim hvx hvy₀
      have hw0 : c₀ s(v, w) = some γ := by simpa [c₁, hne0] using hw
      by_cases hne1 : s(v, w) = s(x, y₁)
      · simp [c₀, hne1] at hw0
      · exact hfree w (by simpa [c₀, hne1] using hw0)
    have hxβ₁ : IsFree4 c₁ x β := fun w hw ↦ by
      by_cases h : s(x, w) = s(x, y₀)
      · exact hxβ y₁ ((Option.some.inj (by simpa [c₁, h] using hw)) ▸ ha₁_col)
      · have hw0 : c₀ s(x, w) = some β := by simpa [c₁, h] using hw
        by_cases h1 : s(x, w) = s(x, y₁)
        · simp [c₀, h1] at hw0
        · exact hxβ w (by simpa [c₀, h1] using hw0)
    have hfan₁ : IsFan4 G c₁ x (y₁ :: rest) := by
      refine ⟨(List.nodup_cons.1 hnodup).2, fun y hy ↦ hadj y (by simp [hy]),
        List.cons_ne_nil _ _, fun _ ↦ by simp [c₁, c₀, hpair_ne y₁ (by simp)], fun i hi ↦ ?_⟩
      obtain ⟨a, ha_col, ha_free⟩ := hstep (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at ha_col ha_free
      have hy_mem : rest[i]'(by simpa using hi) ∈ rest := List.getElem_mem _
      have he0 : s(x, rest[i]'(by simpa using hi)) ≠ s(x, y₀) :=
        hpair_ne _ (List.mem_cons_of_mem y₁ hy_mem)
      have he1 : s(x, rest[i]'(by simpa using hi)) ≠ s(x, y₁) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨rfl, _⟩
        · exact (List.nodup_cons.1 (List.nodup_cons.1 hnodup).2).1 (h ▸ hy_mem)
        · exact G.loopless.irrefl x (hadj x (by simp))
      have hmem : (y₁ :: rest)[i]'(Nat.lt_of_succ_lt hi) ∈ y₁ :: rest := List.getElem_mem _
      exact ⟨a, by simp only [List.getElem_cons_succ]; simpa [c₁, c₀, he0, he1] using ha_col,
        hc₁_free_of_ne _ (G.ne_of_adj (hadj _ (by simp [hmem]))).symm
          (fun h ↦ hy₀_notMem (h ▸ hmem)) a ha_free⟩
    have hlast_mem : (y₁ :: rest).getLast (List.cons_ne_nil _ _) ∈ y₁ :: rest := List.getLast_mem _
    have hyβ₁ : IsFree4 c₁ ((y₁ :: rest).getLast (List.cons_ne_nil _ _)) β :=
      hc₁_free_of_ne _ (G.ne_of_adj (hadj _ (by simp [hlast_mem]))).symm
        (fun h ↦ hy₀_notMem (h ▸ hlast_mem)) β
        (by simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hyβ)
    obtain ⟨c', hc', hsupp⟩ := shiftFan4_and_color x β (y₁ :: rest) c₁
      (List.cons_ne_nil _ _) hc₁ hfan₁ hxβ₁ hyβ₁
    refine ⟨c', hc', fun e ↦ ?_⟩
    rw [hsupp e]
    simp only [List.getElem_cons_zero]
    by_cases he0 : e = s(x, y₀)
    · simp [he0, c₁]
    · by_cases he1 : e = s(x, y₁)
      · simp [he1, ha₁_col]
      · simp [c₁, c₀, he0, he1]

private lemma isFan4_take {G : SimpleGraph W} {c : Sym2 W → Option (Fin 4)} {x : W}
    {F : List W} (hF : IsFan4 G c x F) {m : ℕ} (hm : m < F.length) :
    IsFan4 G c x (F.take (m + 1)) := by
  obtain ⟨hnodup, hadj, hne, h0, hstep⟩ := hF
  have hlen : (F.take (m + 1)).length = m + 1 := List.length_take_of_le hm
  have hne' : F.take (m + 1) ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  refine ⟨hnodup.take, fun y hy ↦ hadj y (List.mem_of_mem_take hy), hne', ?_, ?_⟩
  · intro _
    simpa [List.getElem_take] using h0 hne
  · intro i hi
    have hi' : i + 1 < F.length := lt_of_lt_of_le (by omega) hm
    simpa [List.getElem_take] using hstep i hi'

private lemma exists_max_isFan4 [Finite W] {G : SimpleGraph W} {c : Sym2 W → Option (Fin 4)}
    {x y₀ : W} (hxy₀ : G.Adj x y₀) (hnone : c s(x, y₀) = none) :
    ∃ F : List W, ∃ hF : IsFan4 G c x F,
      F[0]'(List.length_pos_of_ne_nil hF.2.2.1) = y₀ ∧
      ∀ F' : List W, ∀ hF' : IsFan4 G c x F',
        F'[0]'(List.length_pos_of_ne_nil hF'.2.2.1) = y₀ → F'.length ≤ F.length := by
  classical
  have := Fintype.ofFinite W
  let P : ℕ → Prop := fun n ↦
    ∃ F : List W, ∃ hF : IsFan4 G c x F,
      F.length = n ∧ F[0]'(List.length_pos_of_ne_nil hF.2.2.1) = y₀
  have hP1 : P 1 :=
    ⟨[y₀], ⟨List.nodup_singleton y₀, fun y hy ↦ by simpa [List.mem_singleton.1 hy] using hxy₀,
      List.cons_ne_nil _ _, fun _ ↦ hnone, fun i hi ↦ by simp at hi⟩, rfl, rfl⟩
  let S : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter P
  have h1_lt : 1 < Fintype.card W + 1 := Nat.succ_lt_succ (Fintype.card_pos_iff.2 ⟨x⟩)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1_lt, hP1⟩⟩
  obtain ⟨F, hF, hFlen, hF0⟩ := (Finset.mem_filter.1 (Finset.max'_mem S hS_ne)).2
  refine ⟨F, hF, hF0, fun F' hF' hF'0 ↦ ?_⟩
  rw [hFlen]
  exact Finset.le_max' S F'.length (Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hF'.1.length_le_card), F', hF', rfl, hF'0⟩)

private lemma exists_four_edge_coloring_aux [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3) :
    ∃ c : Sym2 W → Option (Fin 4), IsPartEdge4 G c ∧ ∀ e, e ∈ G.edgeSet → (c e).isSome := by
  classical
  suffices h : ∀ m : ℕ, ∀ K : SimpleGraph W, [DecidableRel K.Adj] → K ≤ G →
      K.edgeFinset.card = m →
      ∃ c : Sym2 W → Option (Fin 4), IsPartEdge4 K c ∧
        ∀ e, e ∈ K.edgeSet → (c e).isSome by
    exact h G.edgeFinset.card G le_rfl rfl
  intro m
  induction m with
  | zero =>
    intro K _ _ hm
    refine ⟨fun _ ↦ none,
      And.intro (fun _ _ h ↦ by cases h) (fun _ _ _ _ h ↦ by cases h), fun e he ↦ ?_⟩
    have hemp : K.edgeFinset = ∅ := Finset.card_eq_zero.1 hm
    have hmem : e ∈ K.edgeFinset := mem_edgeFinset.2 he
    rw [hemp] at hmem; cases hmem
  | succ m ih =>
    intro K _ hKG hm
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 (by omega : 0 < K.edgeFinset.card)
    induction e₀ using Sym2.ind with | _ x y₀ =>
    have hxy₀ : K.Adj x y₀ := (mem_edgeSet K).1 (mem_edgeFinset.1 he₀)
    have hdegK : ∀ v, K.degree v ≤ 3 := fun v ↦ (degree_le_of_le hKG).trans (hdeg v)
    let K' : SimpleGraph W := K.deleteEdges {s(x, y₀)}
    have hK'K : K' ≤ K := deleteEdges_le _
    have hK'G : K' ≤ G := hK'K.trans hKG
    have hK'edge : K'.edgeFinset = K.edgeFinset.erase s(x, y₀) := by
      ext e; simp [K', edgeSet_deleteEdges, and_comm]
    have hcardK' : K'.edgeFinset.card = m := by
      rw [hK'edge, Finset.card_erase_of_mem he₀, hm, Nat.add_sub_cancel]
    obtain ⟨c₀, hc₀_val, hc₀_supp⟩ := ih K' hK'G hcardK'
    let c : Sym2 W → Option (Fin 4) := fun e ↦ if e ∈ K'.edgeSet then c₀ e else none
    have hc_val : IsPartEdge4 K c := by
      refine ⟨fun e δ h ↦ ?_, fun v w₁ w₂ δ h₁ h₂ ↦ ?_⟩
      · dsimp [c] at h; split_ifs at h with he'
        exact edgeSet_mono hK'K (hc₀_val.1 e δ h)
      · dsimp [c] at h₁ h₂; split_ifs at h₁ h₂ with h1' h2'
        exact hc₀_val.2 v w₁ w₂ δ h₁ h₂
    have hfree_c₀_to_c : ∀ v γ, IsFree4 c₀ v γ → IsFree4 c v γ := fun v γ h w hw ↦ by
      dsimp [c] at hw; split_ifs at hw with he'
      exact h w hw
    have hnone_xy₀ : c s(x, y₀) = none := by
      have hnot : s(x, y₀) ∉ K'.edgeSet := by simp [K', edgeSet_deleteEdges]
      simp [c, hnot]
    have hdeg_x' : K'.degree x < 4 :=
      Nat.lt_of_le_of_lt ((degree_le_of_le hK'K).trans (hdegK x)) (by decide)
    obtain ⟨α, hα_free₀⟩ := exists_isFree4 hc₀_val hdeg_x'
    have hα_free : IsFree4 c x α := hfree_c₀_to_c x α hα_free₀
    obtain ⟨F, hF, hF0, hFmax⟩ := exists_max_isFan4 hxy₀ hnone_xy₀
    have hFne : F ≠ [] := hF.2.2.1
    have hFpos : 0 < F.length := List.length_pos_of_ne_nil hFne
    let yk := F.getLast hFne
    have hdeg_yk' : K'.degree yk < 4 :=
      Nat.lt_of_le_of_lt ((degree_le_of_le hK'K).trans (hdegK yk)) (by decide)
    obtain ⟨β, hβ_free₀⟩ := exists_isFree4 hc₀_val hdeg_yk'
    have hβ_free : IsFree4 c yk β := hfree_c₀_to_c yk β hβ_free₀
    have hfinish : ∀ c' : Sym2 W → Option (Fin 4), IsPartEdge4 K c' →
        (∀ e, (c' e).isSome ↔ e = s(x, y₀) ∨ (c e).isSome) →
        ∃ c'' : Sym2 W → Option (Fin 4), IsPartEdge4 K c'' ∧
          ∀ e, e ∈ K.edgeSet → (c'' e).isSome := fun c' hc' hsupp' ↦ by
      refine ⟨c', hc', fun e he ↦ (hsupp' e).2 ?_⟩
      by_cases he0 : e = s(x, y₀)
      · exact Or.inl he0
      · right
        have he' : e ∈ K'.edgeSet := by
          simp [K', edgeSet_deleteEdges, he, he0]
        simp [c, he', hc₀_supp e he']
    by_cases hxβ : IsFree4 c x β
    · obtain ⟨c', hc', hsupp'⟩ := shiftFan4_and_color x β F c hFne hc_val hF hxβ hβ_free
      rw [hF0] at hsupp'
      exact hfinish c' hc' hsupp'
    · simp only [IsFree4, not_forall, Classical.not_not] at hxβ
      obtain ⟨z, hz_col⟩ := hxβ
      have hz_adj : K.Adj x z := isPartEdge4_adj hc_val hz_col
      by_cases hzF : z ∈ F
      · obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.1 hzF
        cases idx with
        | zero => rw [hF.2.2.2.1 hFne] at hz_col; cases hz_col
        | succ j' =>
          let yj := F[j']'(Nat.lt_of_succ_lt hidx_lt)
          obtain ⟨a_j, ha_col, hyj_free⟩ := hF.2.2.2.2 j' hidx_lt
          have ha_eq : a_j = β := Option.some.inj (ha_col.symm.trans hz_col)
          subst a_j
          have hxyj : x ≠ yj := K.ne_of_adj (hF.2.1 yj (List.getElem_mem _))
          have hxyk : x ≠ yk := K.ne_of_adj (hF.2.1 yk (List.getLast_mem _))
          have hyjk : yj ≠ yk := by
            dsimp only [yj, yk]
            rw [List.getLast_eq_getElem hFne]
            intro heq
            have := (List.Nodup.getElem_inj_iff hF.1).1 heq
            omega
          have hnot_both := not_reachable_all_three_kempe4 hc_val hxyj hxyk hyjk
            hα_free hyj_free hβ_free
          by_cases hr_yj : (kempeGraph4 c α β).Reachable x yj
          · have hnot_yk : ¬ (kempeGraph4 c α β).Reachable x yk := fun h ↦ hnot_both ⟨hr_yj, h⟩
            let c₁ := swapKempe4 c α β x
            have hc₁ : IsPartEdge4 K c₁ := isPartEdge4_swapKempe4 hc_val α β x
            have hc₁_x : IsFree4 c₁ x β := by
              simpa [c₁, Equiv.swap_apply_left] using
                isFree4_swapKempe4_swap_of_reachable c (α := α) (β := β) (Reachable.refl x) hα_free
            have hc₁_yk : IsFree4 c₁ yk β :=
              isFree4_swapKempe4_of_not_reachable c hnot_yk hβ_free
            have hfan₁ : IsFan4 K c₁ x F := by
              refine ⟨hF.1, hF.2.1, hFne, fun _ ↦ ?_, fun i hi ↦ ?_⟩
              · dsimp only [c₁]; rw [swapKempe4_apply_mk, hF.2.2.2.1 hFne]; split_ifs <;> rfl
              · obtain ⟨a, ha1, ha2⟩ := hF.2.2.2.2 i hi
                by_cases ha_ab : a = α ∨ a = β
                · rcases ha_ab with rfl | rfl
                  · exfalso; exact hα_free _ ha1
                  · have hi_eq : i = j' := by
                      have := hc_val.2 x _ _ a ha1 hz_col
                      have hinj := (List.Nodup.getElem_inj_iff hF.1).1 this
                      omega
                    subst hi_eq
                    refine ⟨α, ?_, ?_⟩
                    · simp [c₁, swapKempe4_apply_mk, ha1, Equiv.swap_apply_right]
                    · simpa [c₁, yj, Equiv.swap_apply_right] using
                        isFree4_swapKempe4_swap_of_reachable c (α := α) (β := a) hr_yj hyj_free
                · push Not at ha_ab
                  refine ⟨a, ?_, isFree4_swapKempe4_of_ne c ha_ab.1 ha_ab.2 x _ ha2⟩
                  dsimp only [c₁]
                  rw [swapKempe4_apply_mk, ha1]
                  split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne ha_ab.1 ha_ab.2]
            obtain ⟨c', hc', hsupp'⟩ := shiftFan4_and_color x β F c₁ hFne hc₁ hfan₁ hc₁_x hc₁_yk
            refine hfinish c' hc' fun e ↦ ?_
            rw [hsupp' e, hF0]
            have hsupp_c₁ : (c₁ e).isSome ↔ (c e).isSome := by
              induction e using Sym2.ind with | _ u v =>
              dsimp only [c₁]; rw [swapKempe4_apply_mk]; split_ifs <;> cases c s(u, v) <;> simp
            rw [hsupp_c₁]
          · let c₁ := swapKempe4 c α β x
            have hc₁ : IsPartEdge4 K c₁ := isPartEdge4_swapKempe4 hc_val α β x
            have hc₁_x : IsFree4 c₁ x β := by
              simpa [c₁, Equiv.swap_apply_left] using
                isFree4_swapKempe4_swap_of_reachable c (α := α) (β := β) (Reachable.refl x) hα_free
            have hc₁_yj : IsFree4 c₁ yj β :=
              isFree4_swapKempe4_of_not_reachable c hr_yj hyj_free
            let F' := F.take (j' + 1)
            have hF'_len : F'.length = j' + 1 := List.length_take_of_le (Nat.lt_of_succ_lt hidx_lt)
            have hF'_ne : F' ≠ [] := by intro h; rw [h] at hF'_len; simp at hF'_len
            have hF'_last : F'.getLast hF'_ne = yj := by
              rw [List.getLast_eq_getElem]
              simp only [F', hF'_len, Nat.add_sub_cancel, List.getElem_take]; rfl
            have hF'_0 : F'[0]'(List.length_pos_of_ne_nil hF'_ne) =
                F[0]'(List.length_pos_of_ne_nil hFne) := by
              simp [F', List.getElem_take]
            have hfan_take : IsFan4 K c x F' := isFan4_take hF (Nat.lt_of_succ_lt hidx_lt)
            have hfan₁ : IsFan4 K c₁ x F' := by
              refine ⟨hfan_take.1, hfan_take.2.1, hF'_ne, fun _ ↦ ?_, fun i hi ↦ ?_⟩
              · dsimp only [c₁]
                rw [swapKempe4_apply_mk, hfan_take.2.2.2.1 hF'_ne]; split_ifs <;> rfl
              · obtain ⟨a, ha1, ha2⟩ := hfan_take.2.2.2.2 i hi
                have ha_ne_α : a ≠ α := fun h ↦ hα_free _ (h ▸ ha1)
                have ha_ne_β : a ≠ β := fun h ↦ by
                  have hsame := hc_val.2 x _ _ β (h ▸ ha1) hz_col
                  have hF_idx : F'[i + 1] = F[i + 1]'(by omega) := List.getElem_take
                  rw [hF_idx] at hsame
                  have := (List.Nodup.getElem_inj_iff hF.1).1 hsame
                  omega
                refine ⟨a, ?_, isFree4_swapKempe4_of_ne c ha_ne_α ha_ne_β x _ ha2⟩
                dsimp only [c₁]
                rw [swapKempe4_apply_mk, ha1]
                split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne ha_ne_α ha_ne_β]
            obtain ⟨c', hc', hsupp'⟩ := shiftFan4_and_color x β F' c₁ hF'_ne hc₁ hfan₁ hc₁_x
              (hF'_last ▸ hc₁_yj)
            refine hfinish c' hc' fun e ↦ ?_
            rw [hsupp' e, hF'_0, hF0]
            have hsupp_c₁ : (c₁ e).isSome ↔ (c e).isSome := by
              induction e using Sym2.ind with | _ u v =>
              dsimp only [c₁]; rw [swapKempe4_apply_mk]; split_ifs <;> cases c s(u, v) <;> simp
            rw [hsupp_c₁]
      · exfalso
        have hF' : IsFan4 K c x (F ++ [z]) := by
          refine ⟨List.nodup_append.2 ⟨hF.1, List.nodup_singleton z,
              fun a ha b hb ↦ by rw [List.mem_singleton.1 hb]; exact fun h ↦ hzF (h ▸ ha)⟩,
            fun y hy ↦ (List.mem_append.1 hy).elim (hF.2.1 y)
              (fun h ↦ by simpa [List.mem_singleton.1 h] using hz_adj),
            by simp, fun _ ↦ by simpa [List.getElem_append_left hFpos] using hF.2.2.2.1 hFne,
            fun i hi ↦ ?_⟩
          rw [List.length_append, List.length_singleton] at hi
          by_cases hi_old : i + 1 < F.length
          · obtain ⟨a, ha1, ha2⟩ := hF.2.2.2.2 i hi_old
            refine ⟨a, ?_, ?_⟩
            · simpa [List.getElem_append_left hi_old] using ha1
            · simpa [List.getElem_append_left (Nat.lt_of_succ_lt hi_old)] using ha2
          · have hi_eq : i = F.length - 1 := by omega
            have hidx1 : i + 1 = F.length := by omega
            have hget1 : (F ++ [z])[i + 1] = z := by
              simp [hidx1, List.getElem_append_right]
            have hget0 : (F ++ [z])[i]'(by rw [List.length_append, List.length_singleton]; omega) =
                F.getLast hFne := by
              rw [List.getElem_append_left (by omega), List.getLast_eq_getElem hFne]
              congr 1
            rw [hget1, hget0]
            exact ⟨β, hz_col, hβ_free⟩
        have hle := hFmax (F ++ [z]) hF'
          (by simpa [List.getElem_append_left hFpos] using hF0)
        rw [List.length_append, List.length_singleton] at hle; omega

/-- Vizing's edge-coloring bound `χ'(G) ≤ 4` for subcubic simple graphs: every finite simple
graph `G` with `∀ v, G.degree v ≤ 3` admits a proper `4`-edge-coloring
(`G.lineGraph.Coloring (Fin 4)`). -/
theorem colorable_lineGraph_four_of_forall_degree_le_three [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 3) :
    G.lineGraph.Colorable 4 := by
  classical
  obtain ⟨c, hc_val, hc_supp⟩ := exists_four_edge_coloring_aux hdeg
  refine ⟨Coloring.mk (fun e ↦ (c e.1).getD 0) fun {e₁ e₂} hadj hcol ↦ ?_⟩
  obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.1 hadj
  rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
  obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.1 hv₁
  obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.1 hv₂
  obtain ⟨a₁, ha₁⟩ := Option.isSome_iff_exists.1 (hc_supp s₁ hs₁)
  obtain ⟨a₂, ha₂⟩ := Option.isSome_iff_exists.1 (hc_supp s₂ hs₂)
  have ha_eq : a₁ = a₂ := by
    change (c s₁).getD 0 = (c s₂).getD 0 at hcol
    simpa [ha₁, ha₂] using hcol
  subst ha_eq
  have hw_eq : w₁ = w₂ := hc_val.2 v w₁ w₂ a₁ (hw₁ ▸ ha₁) (hw₂ ▸ ha₂)
  subst hw_eq
  exact hne (Subtype.ext (hw₁.trans hw₂.symm))

/-- Chromatic index bound `χ'(G) ≤ 4` for every finite simple graph `G` with
`∀ v, G.degree v ≤ 3`. -/
theorem chromaticNumber_lineGraph_le_four_of_forall_degree_le_three [Fintype W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 3) :
    G.lineGraph.chromaticNumber ≤ 4 :=
  (colorable_lineGraph_four_of_forall_degree_le_three hdeg).chromaticNumber_le

/-- Concrete non-vacuity witness: the complete graph `K_4` (`⊤ : SimpleGraph (Fin 4)`) is
`3`-regular, so `colorable_lineGraph_four_of_forall_degree_le_three` yields a proper
`4`-edge-coloring. -/
theorem colorable_lineGraph_four_completeGraph_four :
    (⊤ : SimpleGraph (Fin 4)).lineGraph.Colorable 4 := by
  have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v ≤ 3 := fun v ↦ by
    fin_cases v <;> decide
  classical
  exact colorable_lineGraph_four_of_forall_degree_le_three hdeg

end Regularization

end SimpleGraph
