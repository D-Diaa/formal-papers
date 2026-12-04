/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Matching Graphs, the Tutte–Berge Formula, and $M_{s+1}$-Free Graphs

This module defines the matching graph $M_k = k K_2$ (`SimpleGraph.matchingGraph`), proves its
canonical isomorphism with `SimpleGraph.cliqueUnion (fun _ : Fin k ↦ 2)`, characterizes
`matchingGraph k`-containment and `(matchingGraph k)`-freeness in terms of
`SimpleGraph.HasMatchingOfSize` and `SimpleGraph.maxMatchingSize`, bridges the Gallai–Edmonds
vertex-cover matching invariant `SimpleGraph.maxMatchedOn` to `2 * G.maxMatchingSize`, and proves
the **Tutte–Berge formula** together with the exact structural characterization of
$M_{s+1}$-free finite graphs (`SimpleGraph.tutte_berge_free_iff`).

## Main declarations

- `SimpleGraph.matchingGraph`, `SimpleGraph.matchingGraph_def`, `SimpleGraph.matchingGraph_adj`,
  `SimpleGraph.instDecidableRelMatchingGraphAdj`, `SimpleGraph.matchingGraphIsoCliqueUnion`,
  `SimpleGraph.matchingGraphIsoCliqueUnion_def`:
  the $k$-edge matching graph $M_k$ on `Fin (2 * k)` and its isomorphism to $k K_2$.
- `SimpleGraph.isContained_matchingGraph_iff`, `SimpleGraph.free_matchingGraph_iff`,
  `SimpleGraph.free_matchingGraph_succ_iff`: containment and freeness equivalences for $M_k$.
- `SimpleGraph.maxMatchedOn_univ_eq_two_mul_maxMatchingSize`: bridge between
  `SimpleGraph.maxMatchedOn Finset.univ` and `2 * G.maxMatchingSize`.
- `SimpleGraph.two_mul_maxMatchingSize_add_ncard_oddComponents_le`,
  `SimpleGraph.tutte_berge_matching`: Tutte–Berge upper bound and exact matching formula.
- `SimpleGraph.tutte_berge_free_iff`: exact Tutte–Berge odd-component characterization of
  `(matchingGraph (s + 1)).Free G` under `s ≤ Fintype.card V`.
- `SimpleGraph.matchingGraph_one_iso_top`, `SimpleGraph.tutte_berge_witness_top_fin3`,
  `SimpleGraph.tutte_berge_free_sharpness_fin2`: nontriviality and sharpness witnesses.
-/

public section

namespace SimpleGraph

/-! ### 1. Matching Graph and Clique-Union Isomorphism -/

section MatchingGraph

/-- The matching graph $M_k = k K_2$ on `Fin (2 * k)`, pairing consecutive vertices
`2 * t` and `2 * t + 1` for each `t : Fin k`. -/
def matchingGraph (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj i j := i.val / 2 = j.val / 2 ∧ i ≠ j
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

/-- Definitional unfolding of adjacency in `SimpleGraph.matchingGraph`. -/
theorem matchingGraph_def (k : ℕ) :
    (matchingGraph k).Adj = fun i j : Fin (2 * k) ↦ i.val / 2 = j.val / 2 ∧ i ≠ j := by
  rfl

@[simp, grind =]
theorem matchingGraph_adj {k : ℕ} {i j : Fin (2 * k)} :
    (matchingGraph k).Adj i j ↔ i.val / 2 = j.val / 2 ∧ i ≠ j :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.matchingGraph`. -/
instance instDecidableRelMatchingGraphAdj (k : ℕ) : DecidableRel (matchingGraph k).Adj :=
  fun _ _ ↦ decidable_of_iff' _ matchingGraph_adj

/-- Canonical graph isomorphism between `SimpleGraph.matchingGraph k` and
`SimpleGraph.cliqueUnion (fun _ : Fin k ↦ 2)`. -/
def matchingGraphIsoCliqueUnion (k : ℕ) :
    matchingGraph k ≃g cliqueUnion (fun _ : Fin k ↦ 2) where
  toFun i := ⟨⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩⟩
  invFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext (by dsimp; omega)))
  map_rel_iff' {i j} := by
    simp only [cliqueUnion_adj, matchingGraph_adj, ne_eq, Sigma.ext_iff, Fin.ext_iff,
      heq_eq_eq]
    constructor
    · rintro ⟨hne, hdiv⟩
      refine ⟨hdiv, fun hij ↦ hne ?_⟩
      have heq : i = j := Fin.ext hij
      subst heq
      exact ⟨rfl, rfl⟩
    · rintro ⟨hdiv, hij⟩
      exact ⟨fun ⟨_, hmod⟩ ↦ hij (by dsimp at hdiv hmod; omega), hdiv⟩

/-- Definitional characterization of `SimpleGraph.matchingGraphIsoCliqueUnion`. -/
theorem matchingGraphIsoCliqueUnion_def (k : ℕ) (i : Fin (2 * k)) :
    (matchingGraphIsoCliqueUnion k i).1.val = i.val / 2 ∧
      (matchingGraphIsoCliqueUnion k i).2.val = i.val % 2 :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem matchingGraphIsoCliqueUnion_apply_fst {k : ℕ} (i : Fin (2 * k)) :
    (matchingGraphIsoCliqueUnion k i).1.val = i.val / 2 := by
  rfl

@[simp, grind =]
theorem matchingGraphIsoCliqueUnion_apply_snd {k : ℕ} (i : Fin (2 * k)) :
    (matchingGraphIsoCliqueUnion k i).2.val = i.val % 2 := by
  rfl

@[simp, grind =]
theorem matchingGraphIsoCliqueUnion_symm_apply {k : ℕ} (p : Σ _ : Fin k, Fin 2) :
    ((matchingGraphIsoCliqueUnion k).symm p).val = 2 * p.1.val + p.2.val := by
  rfl

end MatchingGraph

/-! ### 2. Matching Freeness Equivalences -/

section MatchingFree

private lemma matchingGraph_adj_even_succ (k : ℕ) (t : Fin k) :
    (matchingGraph k).Adj ⟨2 * t.val, by omega⟩ ⟨2 * t.val + 1, by omega⟩ := by
  rw [matchingGraph_adj]
  refine ⟨by dsimp; omega, Fin.ne_of_val_ne (by dsimp; omega)⟩

/-- A simple graph `G` contains a copy of `matchingGraph k` if and only if `G` has a matching of
cardinality `k`. -/
theorem isContained_matchingGraph_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    matchingGraph k ⊑ G ↔ G.HasMatchingOfSize k := by
  classical
  constructor
  · rintro ⟨f⟩
    let pair (t : Fin k) : Sym2 V :=
      s(f ⟨2 * t.val, by omega⟩, f ⟨2 * t.val + 1, by omega⟩)
    have hdisj : ∀ {t₁ t₂ : Fin k}, t₁ ≠ t₂ →
        Disjoint (pair t₁ : Set V) (pair t₂ : Set V) := by
      intro t₁ t₂ hne
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      dsimp [pair] at hv₁ hv₂
      simp only [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
      · exact hne (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val (f.injective h)))
      · have heq := congrArg Fin.val (f.injective h)
        dsimp at heq
        omega
      · have heq := congrArg Fin.val (f.injective h)
        dsimp at heq
        omega
      · exact hne (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val (f.injective h)))
    have hinj : Function.Injective pair := by
      intro t₁ t₂ heq
      by_contra hne
      have hmem : f ⟨2 * t₁.val, by omega⟩ ∈ (pair t₂ : Set V) :=
        heq ▸ (Sym2.mem_mk_left _ _ : f ⟨2 * t₁.val, by omega⟩ ∈ pair t₁)
      exact Set.disjoint_left.mp (hdisj hne) (Sym2.mem_mk_left _ _) hmem
    refine ⟨Finset.univ.image pair, ⟨?_, ?_⟩, ?_⟩
    · rintro e he
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      exact f.toHom.map_adj (matchingGraph_adj_even_succ k t)
    · rintro e₁ he₁ e₂ he₂ hne
      obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
      obtain ⟨t₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
      exact hdisj (fun h ↦ hne (congrArg pair h))
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨M, hM, hcard⟩
    let e : Fin k ≃ M := (M.equivFinOfCardEq hcard).symm
    have hedge : ∀ t : Fin k, ∃ u v : V, G.Adj u v ∧ s(u, v) = (e t).1 := fun t ↦ by
      rcases e t with ⟨m, hm⟩
      induction m using Sym2.ind with | _ u v =>
      exact ⟨u, v, G.mem_edgeSet.mp (hM.1 hm), rfl⟩
    let u : Fin k → V := fun t ↦ (hedge t).choose
    let v : Fin k → V := fun t ↦ (hedge t).choose_spec.choose
    have hadj : ∀ t : Fin k, G.Adj (u t) (v t) := fun t ↦ (hedge t).choose_spec.choose_spec.1
    have heq : ∀ t : Fin k, s(u t, v t) = (e t).1 := fun t ↦ (hedge t).choose_spec.choose_spec.2
    let φ : Fin (2 * k) → V := fun i ↦
      if i.val % 2 = 0 then u ⟨i.val / 2, by omega⟩ else v ⟨i.val / 2, by omega⟩
    have hmem : ∀ i : Fin (2 * k), φ i ∈ (e ⟨i.val / 2, by omega⟩).1 := fun i ↦ by
      dsimp [φ]
      rw [← heq ⟨i.val / 2, by omega⟩]
      split_ifs
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
    have hinj : Function.Injective φ := fun i j hij ↦ by
      let t₁ : Fin k := ⟨i.val / 2, by omega⟩
      let t₂ : Fin k := ⟨j.val / 2, by omega⟩
      have he_eq : (e t₁).1 = (e t₂).1 :=
        hM.eq_of_mem (e t₁).2 (e t₂).2 (hmem i) (hij ▸ hmem j)
      have ht_eq : t₁ = t₂ := e.injective (Subtype.ext he_eq)
      have hdiv : i.val / 2 = j.val / 2 := congrArg Fin.val ht_eq
      have hmod : i.val % 2 = j.val % 2 := by
        dsimp [φ] at hij
        rw [show (⟨j.val / 2, by omega⟩ : Fin k) = t₁ from ht_eq.symm] at hij
        change (if i.val % 2 = 0 then u t₁ else v t₁) =
          (if j.val % 2 = 0 then u t₁ else v t₁) at hij
        by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
        · omega
        · simp only [hi, ↓reduceIte, hj] at hij
          exact ((hadj t₁).ne hij).elim
        · simp only [hi, ↓reduceIte, hj] at hij
          exact ((hadj t₁).ne hij.symm).elim
        · omega
      exact Fin.ext (by omega)
    have hhom : ∀ {i j : Fin (2 * k)}, (matchingGraph k).Adj i j → G.Adj (φ i) (φ j) := by
      intro i j hij
      rw [matchingGraph_adj] at hij
      rcases hij with ⟨hdiv, hne⟩
      have hmod : i.val % 2 ≠ j.val % 2 := fun hm ↦ hne (Fin.ext (by omega))
      let t : Fin k := ⟨i.val / 2, by omega⟩
      have htj : (⟨j.val / 2, by omega⟩ : Fin k) = t := Fin.ext hdiv.symm
      dsimp [φ]
      rw [htj]
      change G.Adj (if i.val % 2 = 0 then u t else v t)
        (if j.val % 2 = 0 then u t else v t)
      by_cases hi : i.val % 2 = 0
      · have hj : j.val % 2 ≠ 0 := by omega
        simp only [hi, ↓reduceIte, hj]
        exact hadj t
      · have hj : j.val % 2 = 0 := by omega
        simp only [hi, ↓reduceIte, hj]
        exact (hadj t).symm
    exact ⟨⟨⟨φ, hhom⟩, hinj⟩⟩

/-- A simple graph `G` is `matchingGraph k`-free if and only if `G` has no matching of
cardinality `k`. -/
theorem free_matchingGraph_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (matchingGraph k).Free G ↔ ¬ G.HasMatchingOfSize k :=
  (isContained_matchingGraph_iff G k).not

/-- A finite simple graph `G` is `matchingGraph (s + 1)`-free if and only if
`G.maxMatchingSize ≤ s`. -/
theorem free_matchingGraph_succ_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ) :
    (matchingGraph (s + 1)).Free G ↔ G.maxMatchingSize ≤ s := by
  rw [free_matchingGraph_iff, hasMatchingOfSize_iff_le_maxMatchingSize, not_le,
    Nat.lt_add_one_iff]

end MatchingFree

/-! ### 3. Gallai–Edmonds to `maxMatchingSize` Bridge -/

section GallaiEdmondsBridge

/-- On the full vertex finset `Finset.univ`, `G.maxMatchedOn Finset.univ` equals twice the
maximum matching size `G.maxMatchingSize`. -/
private theorem maxMatchedOn_univ_eq_two_mul_maxMatchingSize {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.maxMatchedOn Finset.univ = 2 * G.maxMatchingSize := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
    let S : Finset V := Finset.univ.filter fun v ↦ (m v).isSome
    let pairOf (v : V) : Sym2 V :=
      match m v with
      | some w => s(v, w)
      | none => s(v, v)
    let M : Finset (Sym2 V) := S.image pairOf
    have hmem_pair : ∀ {e : Sym2 V}, e ∈ M →
        ∀ {x : V}, x ∈ e → ∃ y : V, m x = some y ∧ e = s(x, y) := by
      intro e he x hx
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨-, hvSome⟩ := Finset.mem_filter.mp hvS
      obtain ⟨w, hvw⟩ := Option.isSome_iff_exists.mp hvSome
      dsimp [pairOf] at hx ⊢
      rw [hvw] at hx ⊢
      rcases Sym2.mem_iff.mp hx with hxv | hxw
      · exact ⟨w, hxv ▸ hvw, hxv ▸ rfl⟩
      · exact ⟨v, hxw ▸ hm.2 v w hvw, hxw ▸ Sym2.eq_swap⟩
    have hM : G.IsMatchingSet (M : Set (Sym2 V)) := by
      refine ⟨?_, ?_⟩
      · intro e he
        obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
        obtain ⟨-, hvSome⟩ := Finset.mem_filter.mp hvS
        obtain ⟨w, hvw⟩ := Option.isSome_iff_exists.mp hvSome
        dsimp [pairOf]
        rw [hvw]
        exact G.mem_edgeSet.mpr (hm.1 v w hvw).2.2
      · intro e₁ he₁ e₂ he₂ hne
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨y₁, hmx₁, he₁'⟩ := hmem_pair (Finset.mem_coe.mp he₁) hx₁
        obtain ⟨y₂, hmx₂, he₂'⟩ := hmem_pair (Finset.mem_coe.mp he₂) hx₂
        have hy : y₁ = y₂ := Option.some.inj (hmx₁.symm.trans hmx₂)
        exact hne (he₁'.trans (hy ▸ he₂'.symm))
    have hverts : edgeMatchingVerts M = S := by
      ext x
      rw [mem_edgeMatchingVerts_iff]
      constructor
      · rintro ⟨e, heM, hxe⟩
        obtain ⟨y, hmx, -⟩ := hmem_pair heM hxe
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [hmx]⟩
      · intro hxS
        obtain ⟨-, hxSome⟩ := Finset.mem_filter.mp hxS
        obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp hxSome
        refine ⟨pairOf x, Finset.mem_image_of_mem pairOf hxS, ?_⟩
        dsimp [pairOf]
        rw [hxy]
        exact Sym2.mem_mk_left x y
    have hcard_eq : matchedOn Finset.univ m = 2 * M.card := by
      rw [← hM.card_edgeMatchingVerts, hverts, matchedOn_def]
    rw [← hmax, hcard_eq]
    exact Nat.mul_le_mul_left 2 hM.card_le_maxMatchingSize
  · obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    let m : V → Option V := fun v ↦
      if h : ∃ w : V, s(v, w) ∈ M then some (Classical.choose h) else none
    have hm_spec : ∀ u v : V, m u = some v → s(u, v) ∈ M := by
      intro u v huv
      dsimp [m] at huv
      split_ifs at huv with h
      · cases huv
        exact Classical.choose_spec h
    have hm : G.IsMatchOn Finset.univ m := by
      refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
      · have hs := hm_spec u v huv
        exact ⟨Finset.mem_univ u, Finset.mem_univ v, G.mem_edgeSet.mp (hM.1 hs)⟩
      · have hs : s(v, u) ∈ M := Sym2.eq_swap ▸ hm_spec u v huv
        have hv : ∃ w : V, s(v, w) ∈ M := ⟨u, hs⟩
        have hch := Classical.choose_spec hv
        have heq : s(v, Classical.choose hv) = s(v, u) :=
          hM.eq_of_mem hch hs (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        rcases Sym2.eq_iff.mp heq with ⟨-, hvu⟩ | ⟨hvu, _⟩
        · simp [m, hv, hvu]
        · exact (G.ne_of_adj (G.mem_edgeSet.mp (hM.1 hs)) hvu).elim
    have hverts : Finset.univ.filter (fun v ↦ (m v).isSome) = edgeMatchingVerts M := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeMatchingVerts_iff]
      constructor
      · intro hv
        obtain ⟨w, hvw⟩ := Option.isSome_iff_exists.mp hv
        exact ⟨s(v, w), hm_spec v w hvw, Sym2.mem_mk_left v w⟩
      · rintro ⟨e, heM, hve⟩
        induction e using Sym2.ind with | _ a b =>
        have hex : ∃ w : V, s(v, w) ∈ M := by
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact ⟨b, heM⟩
          · exact ⟨a, Sym2.eq_swap ▸ heM⟩
        simp [m, hex]
    have hmatched : matchedOn Finset.univ m = 2 * G.maxMatchingSize := by
      rw [matchedOn_def, hverts, hM.card_edgeMatchingVerts, hcard]
    exact hmatched ▸ matchedOn_le_maxMatchedOn hm

end GallaiEdmondsBridge

/-! ### 4. Tutte–Berge Upper Bound and Exact Tutte–Berge Matching Theorem -/

section TutteBerge

private lemma card_add_card_compl_set {V : Type*} [Fintype V] (B : Finset V)
    [Fintype ((B : Set V)ᶜ : Set V)] :
    B.card + Fintype.card ((B : Set V)ᶜ : Set V) = Fintype.card V := by
  classical
  have hsub : Fintype.card ((B : Set V)ᶜ : Set V) = (Finset.univ \ B).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp
  rw [hsub, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B),
    Finset.card_univ]

private lemma add_sum_ncard_supp_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (B : Finset V) [Fintype (G.induce (B : Set V)ᶜ).ConnectedComponent] :
    B.card + ∑ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, C.supp.ncard =
      Fintype.card V := by
  classical
  rw [(G.induce (B : Set V)ᶜ).sum_connectedComponent_ncard_supp,
    Nat.card_eq_fintype_card, card_add_card_compl_set B]

private lemma add_sum_sub_one_div_two_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (B : Finset V) :
    B.card +
        ∑ᶠ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, (C.supp.ncard - 1) / 2 ≤
      Fintype.card V := by
  classical
  rw [finsum_eq_sum_of_fintype]
  have hle : ∑ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, (C.supp.ncard - 1) / 2 ≤
      ∑ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, C.supp.ncard :=
    Finset.sum_le_sum fun C _ ↦ by omega
  have htot := add_sum_ncard_supp_eq_card G B
  omega

private lemma two_mul_add_ncard_oddComponents_eq_of_forall_odd {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B : Finset V)
    (hodd : ∀ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, Odd C.supp.ncard) :
    2 * (B.card +
        ∑ᶠ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, (C.supp.ncard - 1) / 2) +
        (G.induce (B : Set V)ᶜ).oddComponents.ncard =
      Fintype.card V + B.card := by
  classical
  rw [finsum_eq_sum_of_fintype]
  have hodd_univ : (G.induce (B : Set V)ᶜ).oddComponents = Set.univ :=
    Set.eq_univ_iff_forall.mpr hodd
  have hodd_card : (G.induce (B : Set V)ᶜ).oddComponents.ncard =
      Fintype.card (G.induce (B : Set V)ᶜ).ConnectedComponent := by
    rw [hodd_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hc : Fintype.card (G.induce (B : Set V)ᶜ).ConnectedComponent =
      ∑ _C : (G.induce (B : Set V)ᶜ).ConnectedComponent, 1 := by simp
  have hsum_odd :
      2 * (∑ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, (C.supp.ncard - 1) / 2) +
        Fintype.card (G.induce (B : Set V)ᶜ).ConnectedComponent =
      ∑ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, C.supp.ncard := by
    rw [Finset.mul_sum, hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rcases hodd C with ⟨r, hr⟩
    omega
  have htot := add_sum_ncard_supp_eq_card G B
  rw [hodd_card]
  omega

/-- **Tutte–Berge upper bound**: for any finite simple graph `G` and vertex subset `B : Finset V`,
twice the maximum matching size plus the number of odd components of `G - B` is at most
`|V| + |B|`. -/
theorem two_mul_maxMatchingSize_add_ncard_oddComponents_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B : Finset V) :
    2 * G.maxMatchingSize + (G.induce (B : Set V)ᶜ).oddComponents.ncard ≤
      Fintype.card V + B.card := by
  classical
  let H := G.induce ((B : Set V)ᶜ : Set V)
  obtain ⟨m, hm, hmmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
  have htwo : matchedOn Finset.univ m = 2 * G.maxMatchingSize := by
    rw [hmmax, maxMatchedOn_univ_eq_two_mul_maxMatchingSize]
  let U : Finset V := Finset.univ.filter fun v ↦ m v = none
  have hUcard : 2 * G.maxMatchingSize + U.card = Fintype.card V := by
    have := matchedOn_add_unmatchedOn Finset.univ m
    rw [htwo, Finset.card_univ] at this
    exact this
  have hcomp_wit : ∀ C : H.ConnectedComponent, C ∈ H.oddComponents →
      ∃ x : ((B : Set V)ᶜ : Set V),
        x ∈ C.supp ∧ (m x.1 = none ∨ ∃ b ∈ B, m x.1 = some b) := by
    intro C hCodd
    by_contra hno
    push Not at hno
    let K : Finset V := C.supp.toFinset.map (Function.Embedding.subtype _)
    let mK : V → Option V := fun v ↦ if v ∈ K then m v else none
    have hK_iff : ∀ v : V,
        v ∈ K ↔ ∃ hv : v ∉ B, (⟨v, hv⟩ : ((B : Set V)ᶜ : Set V)) ∈ C.supp := fun v ↦ by
      simp only [K, Finset.mem_map, Set.mem_toFinset, Function.Embedding.coe_subtype,
        Subtype.exists]
      exact ⟨fun ⟨a, ha, haC, hav⟩ ↦ ⟨hav ▸ ha, hav ▸ haC⟩,
        fun ⟨hv, hvC⟩ ↦ ⟨v, hv, hvC, rfl⟩⟩
    have hmatch_in : ∀ x : ((B : Set V)ᶜ : Set V), x ∈ C.supp →
        ∃ y : ((B : Set V)ᶜ : Set V), y ∈ C.supp ∧ m x.1 = some y.1 := by
      intro x hxC
      obtain ⟨h1, h2⟩ := hno x hxC
      obtain ⟨w, hxw⟩ := Option.ne_none_iff_exists'.mp h1
      have hwB : w ∉ B := fun hw ↦ h2 w hw hxw
      have hadj : H.Adj x ⟨w, hwB⟩ := (hm.1 x.1 w hxw).2.2
      exact ⟨⟨w, hwB⟩, C.mem_supp_of_adj_mem_supp hxC hadj, hxw⟩
    have hmK : G.IsMatchOn K mK := by
      refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
      · by_cases huK : u ∈ K
        · simp only [mK, huK, ↓reduceIte] at huv
          obtain ⟨huB, huC⟩ := (hK_iff u).mp huK
          obtain ⟨⟨y, hyB⟩, hyC, hmy⟩ := hmatch_in ⟨u, huB⟩ huC
          have hvy : y = v := Option.some.inj (hmy.symm.trans huv)
          subst hvy
          exact ⟨huK, (hK_iff y).mpr ⟨hyB, hyC⟩, (hm.1 u y huv).2.2⟩
        · simp only [mK, huK, ↓reduceIte] at huv
          cases huv
      · by_cases huK : u ∈ K
        · simp only [mK, huK, ↓reduceIte] at huv
          obtain ⟨huB, huC⟩ := (hK_iff u).mp huK
          obtain ⟨⟨y, hyB⟩, hyC, hmy⟩ := hmatch_in ⟨u, huB⟩ huC
          have hvy : y = v := Option.some.inj (hmy.symm.trans huv)
          subst hvy
          have hvK : y ∈ K := (hK_iff y).mpr ⟨hyB, hyC⟩
          simp [mK, hvK, hm.2 u y huv]
        · simp only [mK, huK, ↓reduceIte] at huv
          cases huv
    have hmatchedK : matchedOn K mK = K.card := by
      rw [matchedOn_def]
      congr 1
      ext u
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro huK
      obtain ⟨huB, huC⟩ := (hK_iff u).mp huK
      obtain ⟨y, _, hmy⟩ := hmatch_in ⟨u, huB⟩ huC
      simp [mK, huK, hmy]
    have heven : Even K.card := hmatchedK ▸ even_matchedOn hmK
    have hKcard : K.card = C.supp.ncard := by
      rw [Finset.card_map, Set.ncard_eq_toFinset_card' C.supp]
    exact Nat.not_even_iff_odd.mpr hCodd (hKcard ▸ heven)
  let xOf (C : H.oddComponents) : ((B : Set V)ᶜ : Set V) := (hcomp_wit C.1 C.2).choose
  let pickVal (C : H.oddComponents) : V := (m (xOf C).1).getD (xOf C).1
  have hpick_mem : ∀ C : H.oddComponents, pickVal C ∈ U ∪ B := fun C ↦ by
    change (m (xOf C).1).getD (xOf C).1 ∈ U ∪ B
    rcases (hcomp_wit C.1 C.2).choose_spec.2 with hnone | ⟨b, hbB, hxb⟩
    · have h1 : m (xOf C).1 = none := hnone
      rw [h1, Option.getD_none]
      exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · have h1 : m (xOf C).1 = some b := hxb
      rw [h1, Option.getD_some]
      exact Finset.mem_union_right U hbB
  let pick (C : H.oddComponents) : (U ∪ B : Finset V) := ⟨pickVal C, hpick_mem C⟩
  have hinj : Function.Injective pick := by
    intro C₁ C₂ heq
    have heq' : pickVal C₁ = pickVal C₂ := congrArg Subtype.val heq
    have hx₁C : xOf C₁ ∈ C₁.1.supp := (hcomp_wit C₁.1 C₁.2).choose_spec.1
    have hx₂C : xOf C₂ ∈ C₂.1.supp := (hcomp_wit C₂.1 C₂.2).choose_spec.1
    cases h₁ : m (xOf C₁).1 with
    | none =>
      cases h₂ : m (xOf C₂).1 with
      | none =>
        have hval : (xOf C₁).1 = (xOf C₂).1 := by simpa [pickVal, h₁, h₂] using heq'
        exact Subtype.ext (ConnectedComponent.eq_of_common_vertex hx₁C
          (Subtype.ext hval ▸ hx₂C))
      | some b₂ =>
        have hval : (xOf C₁).1 = b₂ := by simpa [pickVal, h₁, h₂] using heq'
        rcases (hcomp_wit C₂.1 C₂.2).choose_spec.2 with hnone | ⟨b₂', hb₂'B, hxb₂'⟩
        · rw [show m (xOf C₂).1 = none from hnone] at h₂
          cases h₂
        · have hb_eq : b₂ = b₂' := Option.some.inj (h₂.symm.trans hxb₂')
          exact ((xOf C₁).2 (hval ▸ hb_eq ▸ hb₂'B)).elim
    | some b₁ =>
      cases h₂ : m (xOf C₂).1 with
      | none =>
        have hval : b₁ = (xOf C₂).1 := by simpa [pickVal, h₁, h₂] using heq'
        rcases (hcomp_wit C₁.1 C₁.2).choose_spec.2 with hnone | ⟨b₁', hb₁'B, hxb₁'⟩
        · rw [show m (xOf C₁).1 = none from hnone] at h₁
          cases h₁
        · have hb_eq : b₁ = b₁' := Option.some.inj (h₁.symm.trans hxb₁')
          exact ((xOf C₂).2 (hval.symm ▸ hb_eq ▸ hb₁'B)).elim
      | some b₂ =>
        have hval : b₁ = b₂ := by simpa [pickVal, h₁, h₂] using heq'
        have hx_eq : (xOf C₁).1 = (xOf C₂).1 :=
          Option.some.inj ((hm.2 (xOf C₁).1 b₁ h₁).symm.trans
            (hval ▸ hm.2 (xOf C₂).1 b₂ h₂))
        exact Subtype.ext (ConnectedComponent.eq_of_common_vertex hx₁C
          (Subtype.ext hx_eq ▸ hx₂C))
  have hncard_le : H.oddComponents.ncard ≤ (U ∪ B).card := by
    have hle := Nat.card_le_card_of_injective pick hinj
    rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  have hUB : (U ∪ B).card ≤ U.card + B.card := Finset.card_union_le U B
  change 2 * G.maxMatchingSize + H.oddComponents.ncard ≤ Fintype.card V + B.card
  omega

private lemma reachable_induce_of_subset {V : Type*} {G : SimpleGraph V} {B B' : Finset V}
    {u v : ((B : Set V)ᶜ : Set V)} (p : (G.induce (B : Set V)ᶜ).Walk u v)
    (hp : ∀ z ∈ p.support, z.1 ∉ B') :
    (G.induce (B' : Set V)ᶜ).Reachable
      ⟨u.1, hp u p.start_mem_support⟩ ⟨v.1, hp v p.end_mem_support⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab q ih =>
    have hb : b.1 ∉ B' := hp b (List.mem_cons_of_mem a q.start_mem_support)
    have hadj : (G.induce (B' : Set V)ᶜ).Adj ⟨a.1, hp a (Walk.start_mem_support _)⟩
        ⟨b.1, hb⟩ := hab
    exact hadj.reachable.trans (ih fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

private def induceComplIncl {V : Type*} {B B' : Finset V} (hsub : B ⊆ B')
    (x : ((B' : Set V)ᶜ : Set V)) : ((B : Set V)ᶜ : Set V) :=
  ⟨x.1, fun hx ↦ x.2 (hsub hx)⟩

@[simp]
private lemma induceComplIncl_coe {V : Type*} {B B' : Finset V} (hsub : B ⊆ B')
    (x : ((B' : Set V)ᶜ : Set V)) : (induceComplIncl hsub x).1 = x.1 :=
  rfl

private lemma induceComplIncl_injective {V : Type*} {B B' : Finset V} (hsub : B ⊆ B') :
    Function.Injective (induceComplIncl hsub) :=
  fun _ _ hxy ↦ Subtype.ext (congrArg (Subtype.val : ((B : Set V)ᶜ : Set V) → V) hxy)

private def induceComplHom {V : Type*} (G : SimpleGraph V) {B B' : Finset V} (hsub : B ⊆ B') :
    G.induce (B' : Set V)ᶜ →g G.induce (B : Set V)ᶜ where
  toFun := induceComplIncl hsub
  map_rel' := id

@[simp]
private lemma induceComplHom_apply {V : Type*} (G : SimpleGraph V) {B B' : Finset V}
    (hsub : B ⊆ B') (x : ((B' : Set V)ᶜ : Set V)) :
    induceComplHom G hsub x = induceComplIncl hsub x :=
  rfl

private abbrev mapComp {V : Type*} (G : SimpleGraph V) {B B' : Finset V} (hsub : B ⊆ B') :
    (G.induce (B' : Set V)ᶜ).ConnectedComponent → (G.induce (B : Set V)ᶜ).ConnectedComponent :=
  ConnectedComponent.map (induceComplHom G hsub)

private lemma mem_supp_of_mem_insert_compl {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {B : Finset V} {K : (G.induce (B : Set V)ᶜ).ConnectedComponent}
    {v : ((B : Set V)ᶜ : Set V)} (hvK : v ∈ K.supp)
    (w : ((B : Set V)ᶜ : Set V)) (hw : w.1 ∈ insert v.1 B) :
    w ∈ K.supp := by
  rcases Finset.mem_insert.mp hw with hw1 | hwB
  · exact Subtype.ext hw1 ▸ hvK
  · exact (w.2 hwB).elim

private lemma connectedComponent_map_props_of_subset {V : Type*} {G : SimpleGraph V}
    {B B' : Finset V} (hsub : B ⊆ B')
    (K : (G.induce (B : Set V)ᶜ).ConnectedComponent)
    (hdel : ∀ v : ((B : Set V)ᶜ : Set V), v.1 ∈ B' → v ∈ K.supp) :
    (∀ C' : (G.induce (B' : Set V)ᶜ).ConnectedComponent,
      mapComp G hsub C' = K ↔ C'.supp ⊆ induceComplIncl hsub ⁻¹' K.supp) ∧
    (∀ D : (G.induce (B : Set V)ᶜ).ConnectedComponent, D ≠ K →
      ∃ C' : (G.induce (B' : Set V)ᶜ).ConnectedComponent,
        (mapComp G hsub C' = D ∧ induceComplIncl hsub '' C'.supp = D.supp ∧
          C'.supp.ncard = D.supp.ncard) ∧
        (∀ C₁' : (G.induce (B' : Set V)ᶜ).ConnectedComponent,
          mapComp G hsub C₁' = D → C₁' = C')) := by
  let H := G.induce (B : Set V)ᶜ
  let H' := G.induce (B' : Set V)ᶜ
  have hι_inj := induceComplIncl_injective hsub
  have hφ_iff : ∀ C' : H'.ConnectedComponent,
      mapComp G hsub C' = K ↔ C'.supp ⊆ induceComplIncl hsub ⁻¹' K.supp := fun C' ↦ by
    constructor
    · intro hφ x hx
      have hmk : H'.connectedComponentMk x = C' := hx
      rw [← hmk, mapComp, ConnectedComponent.map_mk, induceComplHom_apply] at hφ
      exact hφ
    · intro hsubK
      obtain ⟨x, hx⟩ := C'.nonempty_supp
      have hmk : H'.connectedComponentMk x = C' := hx
      rw [← hmk, mapComp, ConnectedComponent.map_mk, induceComplHom_apply]
      exact hsubK hx
  refine ⟨hφ_iff, fun D hDK ↦ ?_⟩
  have hD_notB' : ∀ z ∈ D.supp, z.1 ∉ B' := fun z hzD hzB' ↦
    hDK (ConnectedComponent.eq_of_common_vertex hzD (hdel z hzB'))
  obtain ⟨u, huD⟩ := D.nonempty_supp
  let u' : ((B' : Set V)ᶜ : Set V) := ⟨u.1, hD_notB' u huD⟩
  let C'₀ : H'.ConnectedComponent := H'.connectedComponentMk u'
  have hφ0 : mapComp G hsub C'₀ = D := huD
  have hwalk_notB' : ∀ {z : ((B : Set V)ᶜ : Set V)} (p : H.Walk u z),
      ∀ y ∈ p.support, y.1 ∉ B' := fun p y hy ↦
    hD_notB' y ((ConnectedComponent.mem_supp_iff D y).mpr
      ((ConnectedComponent.sound (p.reachable_of_mem_support p.start_mem_support hy)).symm.trans
        huD))
  have himg0 : induceComplIncl hsub '' C'₀.supp = D.supp := by
    ext z
    constructor
    · rintro ⟨w', hw', rfl⟩
      have hmk : mapComp G hsub (H'.connectedComponentMk w') = D := by
        rw [(ConnectedComponent.mem_supp_iff C'₀ w').mp hw', hφ0]
      rwa [mapComp, ConnectedComponent.map_mk, induceComplHom_apply] at hmk
    · intro hzD
      let z' : ((B' : Set V)ᶜ : Set V) := ⟨z.1, hD_notB' z hzD⟩
      refine ⟨z', ?_, rfl⟩
      obtain ⟨p⟩ := D.reachable_of_mem_supp huD hzD
      have hreach' := reachable_induce_of_subset p (hwalk_notB' p)
      exact (ConnectedComponent.mem_supp_iff C'₀ z').mpr (ConnectedComponent.sound hreach'.symm)
  have hncard0 : C'₀.supp.ncard = D.supp.ncard := by
    rw [← himg0, Set.ncard_image_of_injective _ hι_inj]
  refine ⟨C'₀, ⟨hφ0, himg0, hncard0⟩, fun C₁' hφ1 ↦ ?_⟩
  obtain ⟨w₁, hw₁⟩ := C₁'.nonempty_supp
  have hw₁D : induceComplIncl hsub w₁ ∈ D.supp := by
    have hmk : mapComp G hsub (H'.connectedComponentMk w₁) = D := by
      rw [(ConnectedComponent.mem_supp_iff C₁' w₁).mp hw₁, hφ1]
    rwa [mapComp, ConnectedComponent.map_mk, induceComplHom_apply] at hmk
  obtain ⟨p⟩ := D.reachable_of_mem_supp huD hw₁D
  have hreach' := reachable_induce_of_subset p (hwalk_notB' p)
  have hC₁ : C₁' = H'.connectedComponentMk w₁ := hw₁.symm
  exact hC₁.trans (ConnectedComponent.sound hreach'.symm)

private lemma lift_comp_of_closed_subset {V : Type*} {G : SimpleGraph V} {B : Finset V}
    {S : Set ((B : Set V)ᶜ : Set V)}
    (hclosed : ∀ x ∈ S, ∀ y, (G.induce (B : Set V)ᶜ).Adj x y → y ∈ S)
    (C₀ : ((G.induce (B : Set V)ᶜ).induce S).ConnectedComponent) :
    ∃ C : (G.induce (B : Set V)ᶜ).ConnectedComponent,
      Subtype.val '' C₀.supp = C.supp ∧ C.supp.ncard = C₀.supp.ncard := by
  let H := G.induce (B : Set V)ᶜ
  obtain ⟨w₀, hw₀⟩ := C₀.nonempty_supp
  let C : H.ConnectedComponent := H.connectedComponentMk w₀.1
  have himg : Subtype.val '' C₀.supp = C.supp := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hreach₀ : (H.induce S).Reachable w₀ y := C₀.reachable_of_mem_supp hw₀ hy
      have hreach : H.Reachable w₀.1 y.1 := hreach₀.map (Embedding.induce S).toHom
      exact (ConnectedComponent.mem_supp_iff C y.1).mpr (ConnectedComponent.sound hreach.symm)
    · intro hxC
      have hreach : H.Reachable w₀.1 x := C.reachable_of_mem_supp (by simp [C]) hxC
      obtain ⟨p⟩ := hreach
      have hp : ∀ z ∈ p.support, z ∈ S := by
        intro z hz
        have hrec : ∀ {a b : ((B : Set V)ᶜ : Set V)} (q : H.Walk a b),
            a ∈ S → ∀ z ∈ q.support, z ∈ S := by
          intro a b q ha z hz
          induction q with
          | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
          | @cons a b c hab q ih =>
            simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact ha
            · exact ih (hclosed a ha b hab) hz
        exact hrec p w₀.2 z hz
      let x' : S := ⟨x, hp x p.end_mem_support⟩
      have hreach₀ : (H.induce S).Reachable w₀ x' := (p.induce S hp).reachable
      refine ⟨x', ?_, rfl⟩
      exact (ConnectedComponent.mem_supp_iff C₀ x').mpr
        ((ConnectedComponent.sound hreach₀.symm).trans hw₀)
  refine ⟨C, himg, ?_⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- **Tutte–Berge matching theorem**: every finite simple graph `G` admits a vertex subset
`B : Finset V` such that every connected component of `G - B` has odd cardinality and
`G.maxMatchingSize = B.card + ∑ᶠ C, (C.supp.ncard - 1) / 2`. -/
theorem tutte_berge_matching {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ B : Finset V,
      (∀ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, Odd C.supp.ncard) ∧
      G.maxMatchingSize =
        B.card + ∑ᶠ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, (C.supp.ncard - 1) / 2 := by
  classical
  let P (B : Finset V) : Prop :=
    2 * G.maxMatchingSize + (G.induce (B : Set V)ᶜ).oddComponents.ncard =
      Fintype.card V + B.card
  let A₀ := G.gallaiEdmondsA Finset.univ
  have hA₀_mem : P A₀ := by
    let D₀ := G.gallaiEdmondsD Finset.univ
    let Comps := G.gallaiEdmondsComps Finset.univ
    let H₀ := G.induce (A₀ : Set V)ᶜ
    obtain ⟨hCodd, hstruc⟩ := G.gallai_edmonds_structure Finset.univ
    obtain ⟨hCbasic, hCclosed, _, _⟩ := G.gallaiEdmondsComps_props Finset.univ
    have hdisj := G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
    have hK_comp : ∀ K ∈ Comps, ∃ C : H₀.ConnectedComponent,
        Subtype.val '' C.supp = (K : Set V) ∧ C ∈ H₀.oddComponents := by
      intro K hK
      obtain ⟨⟨u, huK⟩, hKD, hKconn⟩ := hCbasic K hK
      have huA : u ∉ A₀ := Finset.disjoint_left.mp hdisj (hKD huK)
      let C := H₀.connectedComponentMk ⟨u, huA⟩
      have hK_notA : (K : Set V) ⊆ (A₀ : Set V)ᶜ := fun x hx ↦
        Finset.disjoint_left.mp hdisj (hKD hx)
      have hK_closed_H₀ : ∀ x ∈ K, ∀ y : ((A₀ : Set V)ᶜ : Set V), G.Adj x y.1 → y.1 ∈ K := by
        intro x hxK y hadj
        have hyD : y.1 ∈ D₀ := by
          by_contra hyNotD
          exact y.2 (mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ _, hyNotD, x, hKD hxK, hadj⟩)
        exact hCclosed K hK x hxK y.1 hyD hadj
      have himg : Subtype.val '' C.supp = (K : Set V) := by
        ext v
        constructor
        · rintro ⟨w, hwC, rfl⟩
          have hreach : H₀.Reachable ⟨u, huA⟩ w := C.reachable_of_mem_supp (by simp [C]) hwC
          obtain ⟨p⟩ := hreach
          have hrec : ∀ {a b : ((A₀ : Set V)ᶜ : Set V)} (q : H₀.Walk a b),
              a.1 ∈ K → b.1 ∈ K := by
            intro a b q ha
            induction q with
            | nil => exact ha
            | @cons a b c hab q ih => exact ih (hK_closed_H₀ a.1 ha b hab)
          exact hrec p huK
        · intro hvK
          have hvA : v ∉ A₀ := hK_notA hvK
          refine ⟨⟨v, hvA⟩, ?_, rfl⟩
          have hreachK : (G.induce (K : Set V)).Reachable ⟨u, huK⟩ ⟨v, hvK⟩ :=
            hKconn ⟨u, huK⟩ ⟨v, hvK⟩
          have hreachH₀ : H₀.Reachable ⟨u, huA⟩ ⟨v, hvA⟩ :=
            hreachK.map (G.induceHomOfLE hK_notA).toHom
          exact (ConnectedComponent.mem_supp_iff C ⟨v, hvA⟩).mpr
            (ConnectedComponent.sound hreachH₀.symm)
      have hncard : C.supp.ncard = K.card := by
        rw [← Set.ncard_image_of_injective C.supp Subtype.val_injective, himg,
          Set.ncard_coe_finset]
      exact ⟨C, himg, show Odd C.supp.ncard from hncard.symm ▸ hCodd K hK⟩
    have hComps_le : Comps.card ≤ H₀.oddComponents.ncard := by
      let f : Comps → H₀.oddComponents := fun K ↦
        ⟨(hK_comp K.1 K.2).choose, (hK_comp K.1 K.2).choose_spec.2⟩
      have hinj : Function.Injective f := fun K₁ K₂ heq ↦ by
        have hCeq : (hK_comp K₁.1 K₁.2).choose = (hK_comp K₂.1 K₂.2).choose :=
          congrArg Subtype.val heq
        have hset : (K₁.1 : Set V) = (K₂.1 : Set V) :=
          (hK_comp K₁.1 K₁.2).choose_spec.1.symm.trans
            (hCeq ▸ (hK_comp K₂.1 K₂.2).choose_spec.1)
        exact Subtype.ext (Finset.coe_injective hset)
      have hcard_le := Nat.card_le_card_of_injective f hinj
      rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at hcard_le
    have hupper := two_mul_maxMatchingSize_add_ncard_oddComponents_le G A₀
    rw [Finset.card_univ, maxMatchedOn_univ_eq_two_mul_maxMatchingSize] at hstruc
    change Fintype.card V + A₀.card = 2 * G.maxMatchingSize + Comps.card at hstruc
    change 2 * G.maxMatchingSize + H₀.oddComponents.ncard ≤ Fintype.card V + A₀.card at hupper
    dsimp [P]
    change 2 * G.maxMatchingSize + H₀.oddComponents.ncard = Fintype.card V + A₀.card
    omega
  let EqSets : Finset (Finset V) := Finset.univ.filter P
  have hEq_ne : EqSets.Nonempty := ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₀_mem⟩⟩
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image EqSets Finset.card hEq_ne
  have hBP : P B := (Finset.mem_filter.mp hBmem).2
  have hodd : ∀ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, Odd C.supp.ncard := by
    intro K
    by_contra hnot
    have heven : Even K.supp.ncard := Nat.not_odd_iff_even.mp hnot
    obtain ⟨v, hvK⟩ := K.nonempty_supp
    let B' := insert v.1 B
    have hB'card : B'.card = B.card + 1 := Finset.card_insert_of_notMem v.2
    have hsub : B ⊆ B' := Finset.subset_insert v.1 B
    let H := G.induce (B : Set V)ᶜ
    let H' := G.induce (B' : Set V)ᶜ
    obtain ⟨hφ_iff, hother⟩ :=
      connectedComponent_map_props_of_subset hsub K (mem_supp_of_mem_insert_compl hvK)
    have hother_odd : ∀ D : H.ConnectedComponent, D ∈ H.oddComponents →
        ∃ C' : H'.ConnectedComponent, mapComp G hsub C' = D ∧ C' ∈ H'.oddComponents := by
      intro D hD
      have hDK : D ≠ K := fun h ↦ hnot (h ▸ hD)
      obtain ⟨C', ⟨hφC', _, hncardC'⟩, _⟩ := hother D hDK
      exact ⟨C', hφC', show Odd C'.supp.ncard from hncardC'.symm ▸ hD⟩
    let S' : Set ((B' : Set V)ᶜ : Set V) := induceComplIncl hsub ⁻¹' K.supp
    have hS'closed : ∀ x ∈ S', ∀ y, H'.Adj x y → y ∈ S' := fun x hx y hxy ↦
      K.mem_supp_of_adj_mem_supp hx hxy
    have hS'img : induceComplIncl hsub '' S' = K.supp \ {v} := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨hx, fun hxv ↦ ?_⟩
        have hval : x.1 = v.1 := congrArg Subtype.val (Set.mem_singleton_iff.mp hxv)
        exact x.2 (Finset.mem_coe.mpr (hval ▸ Finset.mem_insert_self v.1 B))
      · rintro ⟨hwK, hwv⟩
        have hwB' : w.1 ∉ B' := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with hw1 | hwB
          · exact hwv (Subtype.ext hw1)
          · exact w.2 hwB
        exact ⟨⟨w.1, hwB'⟩, hwK, rfl⟩
    have hS'ncard : S'.ncard + 1 = K.supp.ncard := by
      rw [← Set.ncard_image_of_injective S' (induceComplIncl_injective hsub), hS'img]
      have hfin : (K.supp \ {v}).toFinset = K.supp.toFinset.erase v := by
        ext x
        simp [and_comm]
      rw [Set.ncard_eq_toFinset_card' (K.supp \ {v}), Set.ncard_eq_toFinset_card' K.supp, hfin,
        Finset.card_erase_add_one (Set.mem_toFinset.mpr hvK)]
    have hS'odd : Odd (H'.induce S').oddComponents.ncard := by
      rw [odd_ncard_oddComponents, Nat.card_coe_set_eq]
      obtain ⟨r, hr⟩ := heven
      exact ⟨r - 1, by omega⟩
    have hS'ne : (H'.induce S').oddComponents.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (fun h0 ↦ Nat.not_odd_zero (h0 ▸ hS'odd))
    obtain ⟨C₀, hC₀⟩ := hS'ne
    obtain ⟨C'_K, hC'_K_img, hC'_K_card⟩ := lift_comp_of_closed_subset hS'closed C₀
    have hC'_K_odd : C'_K ∈ H'.oddComponents :=
      show Odd C'_K.supp.ncard from hC'_K_card.symm ▸ hC₀
    have hC'_K_φ : mapComp G hsub C'_K = K := by
      refine (hφ_iff C'_K).mpr ?_
      rw [← hC'_K_img]
      rintro x ⟨y, _, rfl⟩
      exact y.2
    let liftOdd : H.oddComponents → H'.oddComponents := fun D ↦
      ⟨(hother_odd D.1 D.2).choose, (hother_odd D.1 D.2).choose_spec.2⟩
    have hlift_inj : Function.Injective liftOdd := fun D₁ D₂ heq ↦ by
      have h1 := (hother_odd D₁.1 D₁.2).choose_spec.1
      have h2 := (hother_odd D₂.1 D₂.2).choose_spec.1
      exact Subtype.ext (h1.symm.trans
        (congrArg (fun z : H'.oddComponents ↦ mapComp G hsub z.1) heq |>.trans h2))
    let C'_K_sub : H'.oddComponents := ⟨C'_K, hC'_K_odd⟩
    have hnot_mem : C'_K_sub ∉ Set.range liftOdd := by
      rintro ⟨D, hD⟩
      have hφD := (hother_odd D.1 D.2).choose_spec.1
      have hDK : D.1 = K := by
        calc
          D.1 = mapComp G hsub (liftOdd D).1 := hφD.symm
          _ = mapComp G hsub C'_K := congrArg (fun z : H'.oddComponents ↦ mapComp G hsub z.1) hD
          _ = K := hC'_K_φ
      exact hnot (hDK ▸ D.2)
    have hncard_succ : H.oddComponents.ncard + 1 ≤ H'.oddComponents.ncard := by
      have h1 : (insert C'_K_sub (Set.range liftOdd)).ncard = (Set.range liftOdd).ncard + 1 :=
        Set.ncard_insert_of_notMem hnot_mem (Set.toFinite _)
      have h2 : (Set.range liftOdd).ncard = Nat.card H.oddComponents := by
        rw [Set.ncard_range_of_injective hlift_inj, Nat.card_coe_set_eq]
      have h3 : (insert C'_K_sub (Set.range liftOdd)).ncard ≤ Nat.card H'.oddComponents :=
        (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
          (Set.ncard_univ H'.oddComponents)
      rw [← Nat.card_coe_set_eq H.oddComponents, ← Nat.card_coe_set_eq H'.oddComponents]
      omega
    have hupper := two_mul_maxMatchingSize_add_ncard_oddComponents_le G B'
    have hB'P : P B' := by
      change 2 * G.maxMatchingSize + H'.oddComponents.ncard ≤ Fintype.card V + B'.card at hupper
      change 2 * G.maxMatchingSize + H.oddComponents.ncard = Fintype.card V + B.card at hBP
      change 2 * G.maxMatchingSize + H'.oddComponents.ncard = Fintype.card V + B'.card
      omega
    have hle := hBmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'P⟩)
    omega
  have heq_sum := two_mul_add_ncard_oddComponents_eq_of_forall_odd G B hodd
  dsimp [P] at hBP
  exact ⟨B, hodd, by omega⟩

end TutteBerge

/-! ### 5. Exact $M_{s+1}$-Free Tutte–Berge Characterization -/

section TutteBergeFree

private lemma exists_connected_induce_compl_singleton {U : Type*} [Fintype U]
    {Γ : SimpleGraph U} (hΓ : Γ.Connected) (hcard : 2 ≤ Fintype.card U) :
    ∃ v : U, (Γ.induce ({v}ᶜ : Set U)).Connected := by
  classical
  have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let r : U := Classical.arbitrary U
  obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset U) (Γ.dist r)
    Finset.univ_nonempty
  obtain ⟨w₀, hw₀⟩ := exists_ne r
  have hpos : 0 < Γ.dist r v :=
    lt_of_lt_of_le (hΓ.pos_dist_of_ne hw₀.symm) (hvmax w₀ (Finset.mem_univ _))
  have hvr : r ≠ v := fun h ↦ by simp [h] at hpos
  have hr_reach : ∀ u : ({v}ᶜ : Set U), (Γ.induce ({v}ᶜ : Set U)).Reachable ⟨r, hvr⟩ u := by
    intro u
    obtain ⟨p, hp⟩ := hΓ.exists_walk_length_eq_dist r u.1
    have hv_not_mem : v ∉ p.support := by
      intro hv
      have hlt : (p.takeUntil v hv).length < p.length :=
        Walk.length_takeUntil_lt_length hv (Ne.symm u.2)
      have hle : Γ.dist r v ≤ (p.takeUntil v hv).length := dist_le _
      have hmax := hvmax u.1 (Finset.mem_univ _)
      omega
    have hp_compl : ∀ z ∈ p.support, z ∈ ({v}ᶜ : Set U) := fun z hz hzv ↦ hv_not_mem (hzv ▸ hz)
    exact (p.induce ({v}ᶜ : Set U) hp_compl).reachable
  exact ⟨v,
    (Γ.induce ({v}ᶜ : Set U)).connected_iff.mpr
      ⟨fun u w ↦ (hr_reach u).symm.trans (hr_reach w), ⟨⟨r, hvr⟩⟩⟩⟩

private lemma peel_odd_components_step {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (hs : s ≤ Fintype.card V) (B : Finset V)
    (hodd : ∀ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, Odd C.supp.ncard)
    (hlt : B.card +
        ∑ᶠ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, (C.supp.ncard - 1) / 2 < s) :
    ∃ B' : Finset V,
      (∀ C' : (G.induce (B' : Set V)ᶜ).ConnectedComponent, Odd C'.supp.ncard) ∧
      B'.card +
          ∑ᶠ C' : (G.induce (B' : Set V)ᶜ).ConnectedComponent, (C'.supp.ncard - 1) / 2 =
        B.card +
          ∑ᶠ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, (C.supp.ncard - 1) / 2 + 1 := by
  classical
  rw [finsum_eq_sum_of_fintype] at hlt
  let H := G.induce (B : Set V)ᶜ
  have htot := add_sum_ncard_supp_eq_card G B
  have hne : Nonempty H.ConnectedComponent := by
    by_contra hE
    have : IsEmpty H.ConnectedComponent := not_nonempty_iff.mp hE
    have h0 : ∑ C : H.ConnectedComponent, C.supp.ncard = 0 := Fintype.sum_empty _
    have h0' : ∑ C : H.ConnectedComponent, (C.supp.ncard - 1) / 2 = 0 := Fintype.sum_empty _
    change B.card + ∑ C : H.ConnectedComponent, C.supp.ncard = Fintype.card V at htot
    omega
  let K : H.ConnectedComponent := Classical.arbitrary H.ConnectedComponent
  have hKodd := hodd K
  by_cases hK1 : K.supp.ncard = 1
  · obtain ⟨v, hvK⟩ := K.nonempty_supp
    have hKsupp : K.supp = {v} := by
      have hsub : {v} ⊆ K.supp := Set.singleton_subset_iff.mpr hvK
      exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_singleton, hK1])
        (Set.toFinite _)).symm
    let B' := insert v.1 B
    have hB'card : B'.card = B.card + 1 := Finset.card_insert_of_notMem v.2
    have hsub : B ⊆ B' := Finset.subset_insert v.1 B
    let H' := G.induce (B' : Set V)ᶜ
    obtain ⟨hφ_iff, hother⟩ :=
      connectedComponent_map_props_of_subset hsub K (mem_supp_of_mem_insert_compl hvK)
    have hneK : ∀ C' : H'.ConnectedComponent, mapComp G hsub C' ≠ K := by
      intro C' hφC'
      obtain ⟨x, hx⟩ := C'.nonempty_supp
      have hxK : induceComplIncl hsub x ∈ K.supp := (hφ_iff C').mp hφC' hx
      rw [hKsupp, Set.mem_singleton_iff] at hxK
      exact x.2 (Finset.mem_coe.mpr (congrArg Subtype.val hxK ▸ Finset.mem_insert_self v.1 B))
    have hC'_props : ∀ C' : H'.ConnectedComponent,
        C'.supp.ncard = (mapComp G hsub C').supp.ncard ∧ Odd C'.supp.ncard := by
      intro C'
      obtain ⟨C₀', ⟨_, _, hcard⟩, huniq⟩ := hother (mapComp G hsub C') (hneK C')
      have heq : C' = C₀' := huniq C' rfl
      refine ⟨heq ▸ hcard, heq ▸ hcard.symm ▸ hodd (mapComp G hsub C')⟩
    have hinj : Function.Injective (mapComp G hsub) := fun C₁' C₂' heq ↦ by
      obtain ⟨C₀', _, huniq⟩ := hother (mapComp G hsub C₁') (hneK C₁')
      exact (huniq C₁' rfl).trans (huniq C₂' heq.symm).symm
    have hsum_eq : ∑ C' : H'.ConnectedComponent, (C'.supp.ncard - 1) / 2 =
        ∑ D : H.ConnectedComponent, (D.supp.ncard - 1) / 2 := by
      have hbij : ∑ C' : H'.ConnectedComponent, (C'.supp.ncard - 1) / 2 =
          ∑ D ∈ Finset.univ.erase K, (D.supp.ncard - 1) / 2 := by
        refine Finset.sum_bij (fun C' _ ↦ mapComp G hsub C') ?_ ?_ ?_ ?_
        · intro C' _
          exact Finset.mem_erase.mpr ⟨hneK C', Finset.mem_univ _⟩
        · intro C₁' _ C₂' _ heq
          exact hinj heq
        · intro D hD
          obtain ⟨C', ⟨hφC', _, _⟩, _⟩ := hother D (Finset.mem_erase.mp hD).1
          exact ⟨C', Finset.mem_univ C', hφC'⟩
        · intro C' _
          rw [(hC'_props C').1]
      rw [hbij, ← Finset.add_sum_erase Finset.univ (fun D : H.ConnectedComponent ↦
        (D.supp.ncard - 1) / 2) (Finset.mem_univ K)]
      simp [hK1]
    refine ⟨B', fun C' ↦ (hC'_props C').2, ?_⟩
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    change B'.card + ∑ C' : H'.ConnectedComponent, (C'.supp.ncard - 1) / 2 =
      B.card + ∑ C : H.ConnectedComponent, (C.supp.ncard - 1) / 2 + 1
    rw [hB'card, hsum_eq]
    omega
  · have hK3 : 3 ≤ K.supp.ncard := by
      rcases hKodd with ⟨r, hr⟩
      omega
    have hKcard_ge : 3 ≤ Fintype.card K := by
      rw [← Nat.card_eq_fintype_card]
      change 3 ≤ Nat.card K.supp
      rwa [Nat.card_coe_set_eq]
    obtain ⟨v₁, hconn1⟩ :=
      exists_connected_induce_compl_singleton K.connected_toSimpleGraph (by omega)
    let U₁ : Set K := ({v₁}ᶜ : Set K)
    have hU₁_card : 1 + Fintype.card U₁ = Fintype.card K := by
      have h := card_add_card_compl_set ({v₁} : Finset K)
      simpa [U₁] using h
    obtain ⟨v₂', hconn2⟩ :=
      exists_connected_induce_compl_singleton hconn1 (show 2 ≤ Fintype.card U₁ by omega)
    let v₂ : K := v₂'.1
    have hv₁₂ : v₁ ≠ v₂ := Ne.symm v₂'.2
    have hv₁₂_val : v₁.1.1 ≠ v₂.1.1 := fun h ↦ hv₁₂ (Subtype.ext (Subtype.ext h))
    let B' := insert v₂.1.1 (insert v₁.1.1 B)
    have hv₂_not : v₂.1.1 ∉ insert v₁.1.1 B := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hv₁₂_val.symm, v₂.1.2⟩
    have hB'card : B'.card = B.card + 2 := by
      rw [Finset.card_insert_of_notMem hv₂_not, Finset.card_insert_of_notMem v₁.1.2]
    have hsub : B ⊆ B' :=
      (Finset.subset_insert v₁.1.1 B).trans (Finset.subset_insert v₂.1.1 (insert v₁.1.1 B))
    let H' := G.induce (B' : Set V)ᶜ
    have hdel : ∀ w : ((B : Set V)ᶜ : Set V), w.1 ∈ B' → w ∈ K.supp := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hw2 | hw1
      · exact (Subtype.ext hw2) ▸ v₂.2
      · rcases Finset.mem_insert.mp hw1 with hw1' | hwB
        · exact (Subtype.ext hw1') ▸ v₁.2
        · exact (w.2 hwB).elim
    obtain ⟨hφ_iff, hother⟩ := connectedComponent_map_props_of_subset hsub K hdel
    let S' : Set ((B' : Set V)ᶜ : Set V) := induceComplIncl hsub ⁻¹' K.supp
    let eIso : ((K.toSimpleGraph.induce U₁).induce ({v₂'}ᶜ : Set U₁)) ≃g H'.induce S' :=
      { toFun := fun x ↦
          ⟨⟨x.1.1.1.1, by
            intro hxB'
            rcases Finset.mem_insert.mp hxB' with h2 | h1
            · exact x.2 (Subtype.ext (Subtype.ext (Subtype.ext h2)))
            · rcases Finset.mem_insert.mp h1 with h1' | hB
              · exact x.1.2 (Subtype.ext (Subtype.ext h1'))
              · exact x.1.1.1.2 hB⟩,
            x.1.1.2⟩
        invFun := fun y ↦
          ⟨⟨⟨induceComplIncl hsub y.1, y.2⟩, fun h1 ↦
            y.1.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (congrArg Subtype.val (congrArg Subtype.val h1) ▸
                Finset.mem_insert_self v₁.1.1 B)))⟩,
            fun h2 ↦ y.1.2 (Finset.mem_coe.mpr
              (congrArg Subtype.val (congrArg Subtype.val (congrArg Subtype.val h2)) ▸
                Finset.mem_insert_self v₂.1.1 _))⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext rfl)))
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    have hS'conn : (H'.induce S').Connected := (Iso.connected_iff eIso).mp hconn2
    have hS'img : induceComplIncl hsub '' S' =
        K.supp \ ({v₁.1, v₂.1} : Set ((B : Set V)ᶜ : Set V)) := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨hx, fun hmem ↦ ?_⟩
        rcases hmem with h1 | h2
        · exact x.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (congrArg Subtype.val h1 ▸ Finset.mem_insert_self v₁.1.1 B)))
        · exact x.2 (Finset.mem_coe.mpr
            (congrArg Subtype.val h2 ▸ Finset.mem_insert_self v₂.1.1 _))
      · rintro ⟨hwK, hwnot⟩
        have hwB' : w.1 ∉ B' := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with hw2 | hw1
          · exact hwnot (Or.inr (Subtype.ext hw2))
          · rcases Finset.mem_insert.mp hw1 with hw1' | hwB
            · exact hwnot (Or.inl (Subtype.ext hw1'))
            · exact w.2 hwB
        exact ⟨⟨w.1, hwB'⟩, hwK, rfl⟩
    have hS'ncard : S'.ncard + 2 = K.supp.ncard := by
      rw [← Set.ncard_image_of_injective S' (induceComplIncl_injective hsub), hS'img]
      have hpair : ({v₁.1, v₂.1} : Finset ((B : Set V)ᶜ : Set V)) ⊆ K.supp.toFinset := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Set.mem_toFinset.mpr v₁.2
        · exact Set.mem_toFinset.mpr v₂.2
      have hpair_card : ({v₁.1, v₂.1} : Finset ((B : Set V)ᶜ : Set V)).card = 2 :=
        Finset.card_pair (fun h ↦ hv₁₂ (Subtype.ext h))
      have hfin : (K.supp \ ({v₁.1, v₂.1} : Set ((B : Set V)ᶜ : Set V))).toFinset =
          K.supp.toFinset \ ({v₁.1, v₂.1} : Finset ((B : Set V)ᶜ : Set V)) := by
        ext z
        simp
      rw [Set.ncard_eq_toFinset_card' (K.supp \ _), Set.ncard_eq_toFinset_card' K.supp, hfin,
        ← hpair_card, Finset.card_sdiff_add_card_eq_card hpair]
    obtain ⟨w₀⟩ := hS'conn.nonempty
    let C_K : H'.ConnectedComponent := H'.connectedComponentMk w₀.1
    have hC_K_supp : C_K.supp = S' := by
      ext x'
      constructor
      · intro hx'
        have hφ_CK : mapComp G hsub C_K = K := w₀.2
        exact (hφ_iff C_K).mp hφ_CK hx'
      · intro hx'
        have hreach₀ : (H'.induce S').Reachable w₀ ⟨x', hx'⟩ := hS'conn w₀ ⟨x', hx'⟩
        have hreach : H'.Reachable w₀.1 x' := hreach₀.map (Embedding.induce S').toHom
        exact (ConnectedComponent.mem_supp_iff C_K x').mpr (ConnectedComponent.sound hreach.symm)
    have hC_K_ncard : C_K.supp.ncard + 2 = K.supp.ncard := hC_K_supp ▸ hS'ncard
    have hC_K_odd : Odd C_K.supp.ncard := by
      rcases hKodd with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
    have hC_K_φ : mapComp G hsub C_K = K := (hφ_iff C_K).mpr (by rw [hC_K_supp])
    have hφ_eq_K_iff : ∀ C' : H'.ConnectedComponent,
        mapComp G hsub C' = K ↔ C' = C_K := fun C' ↦ by
      refine ⟨fun hφC' ↦ ?_, fun heq ↦ heq ▸ hC_K_φ⟩
      obtain ⟨x', hx'⟩ := C'.nonempty_supp
      have hx'S : x' ∈ S' := (hφ_iff C').mp hφC' hx'
      have hx'CK : x' ∈ C_K.supp := hC_K_supp ▸ hx'S
      exact ConnectedComponent.eq_of_common_vertex hx' hx'CK
    have hC'_odd : ∀ C' : H'.ConnectedComponent, Odd C'.supp.ncard := fun C' ↦ by
      by_cases hC' : C' = C_K
      · exact hC' ▸ hC_K_odd
      · have hneK : mapComp G hsub C' ≠ K := fun h ↦ hC' ((hφ_eq_K_iff C').mp h)
        obtain ⟨C₀', ⟨_, _, hcard⟩, huniq⟩ := hother (mapComp G hsub C') hneK
        exact (huniq C' rfl) ▸ hcard.symm ▸ hodd (mapComp G hsub C')
    have hsum_rest : ∑ C' ∈ Finset.univ.erase C_K, (C'.supp.ncard - 1) / 2 =
        ∑ D ∈ Finset.univ.erase K, (D.supp.ncard - 1) / 2 := by
      refine Finset.sum_bij (fun C' _ ↦ mapComp G hsub C') ?_ ?_ ?_ ?_
      · intro C' hC'
        have hne : C' ≠ C_K := (Finset.mem_erase.mp hC').1
        exact Finset.mem_erase.mpr ⟨fun h ↦ hne ((hφ_eq_K_iff C').mp h), Finset.mem_univ _⟩
      · intro C₁' hC₁' C₂' _ heq
        have hne1 : mapComp G hsub C₁' ≠ K :=
          fun h ↦ (Finset.mem_erase.mp hC₁').1 ((hφ_eq_K_iff C₁').mp h)
        obtain ⟨_, _, huniq⟩ := hother (mapComp G hsub C₁') hne1
        exact (huniq C₁' rfl).trans (huniq C₂' heq.symm).symm
      · intro D hD
        obtain ⟨C', ⟨hφC', _, _⟩, _⟩ := hother D (Finset.mem_erase.mp hD).1
        refine ⟨C',
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hD).1 ?_, Finset.mem_univ _⟩, hφC'⟩
        exact hφC'.symm.trans (h ▸ hC_K_φ)
      · intro C' hC'
        have hne : mapComp G hsub C' ≠ K :=
          fun h ↦ (Finset.mem_erase.mp hC').1 ((hφ_eq_K_iff C').mp h)
        obtain ⟨C₀', ⟨_, _, hcard⟩, huniq⟩ := hother (mapComp G hsub C') hne
        rw [← huniq C' rfl] at hcard
        rw [hcard]
    have hsplit_lhs := Finset.add_sum_erase Finset.univ
      (fun C' : H'.ConnectedComponent ↦ (C'.supp.ncard - 1) / 2) (Finset.mem_univ C_K)
    have hsplit_rhs := Finset.add_sum_erase Finset.univ
      (fun D : H.ConnectedComponent ↦ (D.supp.ncard - 1) / 2) (Finset.mem_univ K)
    refine ⟨B', hC'_odd, ?_⟩
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    change B'.card + ∑ C' : H'.ConnectedComponent, (C'.supp.ncard - 1) / 2 =
      B.card + ∑ D : H.ConnectedComponent, (D.supp.ncard - 1) / 2 + 1
    rw [hB'card, ← hsplit_lhs, ← hsplit_rhs, hsum_rest]
    omega

/-- **Exact Tutte–Berge characterization of $M_{s+1}$-free graphs**: for `s ≤ Fintype.card V`, a
finite simple graph `G` is `(matchingGraph (s + 1))`-free if and only if there exists
`B : Finset V` such that every component of `G - B` is odd and
`B.card + ∑ᶠ C, (C.supp.ncard - 1) / 2 = s`. -/
theorem tutte_berge_free_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (hs : s ≤ Fintype.card V) :
    (matchingGraph (s + 1)).Free G ↔
      ∃ B : Finset V,
        (∀ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, Odd C.supp.ncard) ∧
        B.card +
          ∑ᶠ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, (C.supp.ncard - 1) / 2 = s := by
  constructor
  · intro hfree
    have hle : G.maxMatchingSize ≤ s := (free_matchingGraph_succ_iff G s).mp hfree
    obtain ⟨B₀, hodd₀, hsum₀⟩ := G.tutte_berge_matching
    have hstep : ∀ k : ℕ, ∀ B : Finset V,
        (∀ C : (G.induce (B : Set V)ᶜ).ConnectedComponent, Odd C.supp.ncard) →
        B.card + ∑ᶠ C : (G.induce (B : Set V)ᶜ).ConnectedComponent,
          (C.supp.ncard - 1) / 2 + k = s →
        ∃ B' : Finset V,
          (∀ C' : (G.induce (B' : Set V)ᶜ).ConnectedComponent, Odd C'.supp.ncard) ∧
          B'.card + ∑ᶠ C' : (G.induce (B' : Set V)ᶜ).ConnectedComponent,
            (C'.supp.ncard - 1) / 2 = s := by
      intro k
      induction k with
      | zero =>
        intro B hodd hsum
        exact ⟨B, hodd, by omega⟩
      | succ k ih =>
        intro B hodd hsum
        obtain ⟨B', hodd', hsum'⟩ := peel_odd_components_step hs B hodd (by omega)
        exact ih B' hodd' (by omega)
    exact hstep (s - G.maxMatchingSize) B₀ hodd₀ (by omega)
  · rintro ⟨B, hodd, hsum⟩
    have hupper := two_mul_maxMatchingSize_add_ncard_oddComponents_le G B
    have heq := two_mul_add_ncard_oddComponents_eq_of_forall_odd G B hodd
    have hle : G.maxMatchingSize ≤ s := by omega
    exact (free_matchingGraph_succ_iff G s).mpr hle

end TutteBergeFree

/-! ### 6. Nontriviality and Sharpness Witnesses -/

section Witnesses

/-- Concrete nontrivial isomorphism witness: `matchingGraph 1` is isomorphic to $K_2$
(`⊤ : SimpleGraph (Fin 2)`). -/
theorem matchingGraph_one_iso_top :
    Nonempty (matchingGraph 1 ≃g (⊤ : SimpleGraph (Fin 2))) := by
  refine ⟨⟨finCongr (by decide : 2 * 1 = 2), fun {i j} ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j <;> simp [matchingGraph_adj]

/-- Concrete nontrivial witness on $K_3$ (`⊤ : SimpleGraph (Fin 3)`): `maxMatchingSize = 1`,
$K_3$ is $M_2$-free, and $B = \emptyset$ directly witnesses the Tutte–Berge characterization at
$s = 1$. -/
theorem tutte_berge_witness_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).maxMatchingSize = 1 ∧
      (matchingGraph 2).Free (⊤ : SimpleGraph (Fin 3)) ∧
      ∃ B : Finset (Fin 3),
        (∀ C : ((⊤ : SimpleGraph (Fin 3)).induce (B : Set (Fin 3))ᶜ).ConnectedComponent,
          Odd C.supp.ncard) ∧
        B.card +
          ∑ᶠ C : ((⊤ : SimpleGraph (Fin 3)).induce (B : Set (Fin 3))ᶜ).ConnectedComponent,
            (C.supp.ncard - 1) / 2 = 1 := by
  classical
  have hmax : (⊤ : SimpleGraph (Fin 3)).maxMatchingSize = 1 := by
    have h1 := maxMatchedOn_univ_eq_two_mul_maxMatchingSize (⊤ : SimpleGraph (Fin 3))
    have h2 := gallaiEdmonds_witness_top_fin3.1
    omega
  have hfree : (matchingGraph 2).Free (⊤ : SimpleGraph (Fin 3)) :=
    (free_matchingGraph_succ_iff (⊤ : SimpleGraph (Fin 3)) 1).mpr (by omega)
  let H := (⊤ : SimpleGraph (Fin 3)).induce ((∅ : Finset (Fin 3)) : Set (Fin 3))ᶜ
  have hpre : H.Preconnected := fun u v ↦ by
    by_cases huv : u = v
    · exact huv ▸ Reachable.rfl
    · exact Adj.reachable (fun h ↦ huv (Subtype.ext h))
  have hsub : Subsingleton H.ConnectedComponent := hpre.subsingleton_connectedComponent
  let C₀ : H.ConnectedComponent := H.connectedComponentMk ⟨0, by simp⟩
  have huniv : (Finset.univ : Finset H.ConnectedComponent) = {C₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ C₀, fun C _ ↦ Subsingleton.elim C C₀⟩
  have hsupp_card : ∀ C : H.ConnectedComponent, C.supp.ncard = 3 := fun C ↦ by
    have hC : C.supp = Set.univ := by
      ext u
      simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _
    have hc : Fintype.card (((∅ : Finset (Fin 3)) : Set (Fin 3))ᶜ : Set (Fin 3)) = 3 := by
      simp
    rw [hC, Set.ncard_univ, Nat.card_eq_fintype_card, hc]
  refine ⟨hmax, hfree, ∅, fun C ↦ ?_, ?_⟩
  · rw [hsupp_card C]
    decide
  · change (∅ : Finset (Fin 3)).card + ∑ᶠ C : H.ConnectedComponent, (C.supp.ncard - 1) / 2 = 1
    rw [finsum_eq_sum_of_fintype, Finset.card_empty, zero_add, huniv, Finset.sum_singleton,
      hsupp_card C₀]

/-- Sharpness counterexample showing the cardinality bound `s ≤ Fintype.card V` in
`SimpleGraph.tutte_berge_free_iff` cannot be omitted: on the nontrivial graph $K_2$ (`Fin 2`)
with `s = 3`, `(matchingGraph (3 + 1)).Free (⊤ : SimpleGraph (Fin 2))` holds, yet the
Tutte–Berge odd-component condition fails. -/
theorem tutte_berge_free_sharpness_fin2 :
    (matchingGraph (3 + 1)).Free (⊤ : SimpleGraph (Fin 2)) ∧
      ¬ ∃ B : Finset (Fin 2),
        (∀ C : ((⊤ : SimpleGraph (Fin 2)).induce (B : Set (Fin 2))ᶜ).ConnectedComponent,
          Odd C.supp.ncard) ∧
        B.card +
          ∑ᶠ C : ((⊤ : SimpleGraph (Fin 2)).induce (B : Set (Fin 2))ᶜ).ConnectedComponent,
            (C.supp.ncard - 1) / 2 = 3 := by
  have hle : (⊤ : SimpleGraph (Fin 2)).maxMatchingSize ≤ 3 := by
    have hcard := two_mul_maxMatchingSize_le_card (⊤ : SimpleGraph (Fin 2))
    simp only [Fintype.card_fin] at hcard
    omega
  refine ⟨(free_matchingGraph_succ_iff (⊤ : SimpleGraph (Fin 2)) 3).mpr hle, ?_⟩
  rintro ⟨B, -, hsum⟩
  have hbound := add_sum_sub_one_div_two_le_card (⊤ : SimpleGraph (Fin 2)) B
  simp only [Fintype.card_fin] at hbound
  omega

end Witnesses

end SimpleGraph
