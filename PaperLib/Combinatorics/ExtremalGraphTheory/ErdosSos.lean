module

public import PaperLib.Combinatorics.SimpleGraph.DisjointCliques
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import TauCeti.Combinatorics.SimpleGraph.Copy

import Mathlib.Tactic.Linarith

/-!
# The Erdős–Sós Tree Embedding Theorem

This module formalizes the **Erdős–Sós tree embedding theorem** for finite simple graphs,
together with its greedy minimum-degree embedding, base case `s = 2`, sharp extremal
clique-union constructions (using canonical `SimpleGraph.uniformDisjointCliques` from
`PaperLib.Combinatorics.SimpleGraph.DisjointCliques`), and the `SimpleGraph.ErdosSosConjecture`
formulation and equivalent consequences, all proved under standard Lean axioms.

1. **Greedy leaf-peeling embedding**: every finite tree `T` on `W` embeds into any nonempty finite
   simple graph `G` on `V` with `|W| - 1 ≤ δ(G)`
   (`SimpleGraph.IsTree.isContained_of_le_minDegree`).
2. **Base case `s = 2`**: every `2`-vertex tree embeds into every finite simple graph with at least
   one edge (`SimpleGraph.isContained_of_isTree_of_card_eq_two`).
3. **Sharpness constructions**: for every `s ≥ 2`, both `K_{s - 1}` and the disjoint union
   `SimpleGraph.uniformDisjointCliques m (s - 1)` of `m` cliques of order `s - 1` attain exact
   equality `2 * |E(G)| = (s - 2) * |V(G)|` while remaining `T`-free for every `s`-vertex tree `T`.
4. **Erdős–Sós conjecture and consequences**: assuming `SimpleGraph.ErdosSosConjecture`, every
   finite simple graph `G` on `V` satisfying `(s - 2) * |V| < 2 * |E(G)|` contains every tree `T`
   on `s ≥ 2` vertices, with contrapositive, edge-count (`|E(T)|`-based), rational average-degree,
   and extremal-number forms.

## Main declarations

- `SimpleGraph.IsTree.isContained_of_le_minDegree`: greedy leaf-peeling tree embedding under
  `|W| - 1 ≤ G.minDegree` (under standard Lean axioms).
- `SimpleGraph.isContained_of_isTree_of_card_eq_two`: base case `|W| = 2` (under standard Lean
  axioms).
- `SimpleGraph.isTree_free_disjointCliques`: tree-freeness of
  `SimpleGraph.uniformDisjointCliques m k` (from
  `PaperLib.Combinatorics.SimpleGraph.DisjointCliques`) for trees on more than `k` vertices.
- `SimpleGraph.exists_free_of_mul_card_eq_two_mul_edgeFinset`,
  `SimpleGraph.exists_free_of_isTree_of_mul_card_eq_two_mul_edgeFinset`: sharpness witnesses
  attaining `2 * |E(G)| = (s - 2) * |V(G)|` (under standard Lean axioms).
- `SimpleGraph.ErdosSosConjecture`, `SimpleGraph.erdosSosConjecture_iff`,
  `SimpleGraph.isContained_of_isTree_of_mul_card_lt_two_mul_edgeFinset`: Erdős–Sós conjecture
  predicate and universe-polymorphic lift.
- `SimpleGraph.two_mul_card_edgeFinset_le_of_isTree_of_free`,
  `SimpleGraph.two_mul_card_edgeFinset_le_of_isTree_of_card_edgeFinset_of_free`,
  `SimpleGraph.isContained_of_isTree_of_card_edgeFinset_lt`,
  `SimpleGraph.isContained_of_isTree_of_lt_two_mul_edgeFinset_div_card`,
  `SimpleGraph.two_mul_card_edgeFinset_div_card_le_of_isTree_of_free`,
  `SimpleGraph.two_mul_extremalNumber_le_of_isTree`: equivalent consequences under
  `ErdosSosConjecture`.

## References

- P. Erdős, *Extremal problems in graph theory*, in Theory of Graphs and its Applications
  (Proc. Sympos. Smolenice, 1963), Publ. House Czechoslovak Acad. Sci., Prague (1964), 29–36.
- O. Riordan and A. Scott (2026), arXiv:2609.15893.
- D. R. Wood (2026), arXiv:2609.17877.
-/

@[expose] public section

namespace SimpleGraph

open Finset

/-! ### 1. Under standard Lean axioms tree embedding results -/

section StandardAxioms

private theorem isTree_isContained_of_le_minDegree_aux
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ (n : ℕ) {W : Type*} [Fintype W] {T : SimpleGraph W},
      Fintype.card W = n → T.IsTree → n - 1 ≤ G.minDegree → T ⊑ G
  | 0, W, _, T, hcard, hT, _ => by
    exact absurd hT.connected.nonempty (not_nonempty_iff.mpr (Fintype.card_eq_zero_iff.mp hcard))
  | 1, W, _, T, hcard, _, _ => by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨⟨⟨fun _ ↦ v₀, fun {a b} hab ↦ absurd (hsub.elim a b) hab.ne⟩,
      fun a b _ ↦ hsub.elim a b⟩⟩
  | n + 2, W, _, T, hcard, hT, hdeg => by
    classical
    have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hadj_wu, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hw
    have hu_mem : u ∈ ({w}ᶜ : Set W) := by
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hadj_wu.ne'
    let W' := ↑({w}ᶜ : Set W)
    let T' : SimpleGraph W' := T.induce ({w}ᶜ : Set W)
    have hcard' : Fintype.card W' = n + 1 := by
      have hc : Fintype.card W' = Fintype.card W - 1 := by
        rw [show Fintype.card W' = Fintype.card {x : W // ¬x = w} from
          Fintype.card_congr (Equiv.subtypeEquivRight (by simp [W']))]
        rw [Fintype.card_subtype_compl]
        simp
      omega
    have hT' : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hw, hT.isAcyclic.induce _⟩
    have hdeg' : (n + 1) - 1 ≤ G.minDegree := by omega
    obtain ⟨f'⟩ := isTree_isContained_of_le_minDegree_aux (n + 1) hcard' hT' hdeg'
    let S : Finset V := Finset.univ.image f'
    let vu : V := f' ⟨u, hu_mem⟩
    have hvu_mem : vu ∈ S := Finset.mem_image_of_mem f' (Finset.mem_univ _)
    have hS_erase_card : #(S.erase vu) ≤ n := by
      have hScard : #S ≤ n + 1 :=
        Finset.card_image_le.trans_eq (by simpa using hcard')
      rw [Finset.card_erase_of_mem hvu_mem]
      omega
    have hdeg_vu : n + 1 ≤ #(G.neighborFinset vu) := by
      rw [card_neighborFinset_eq_degree]
      exact le_trans (by omega) (G.minDegree_le_degree vu)
    have hnot_sub : ¬ G.neighborFinset vu ⊆ S.erase vu := fun hsub ↦ by
      have := (Finset.card_le_card hsub).trans hS_erase_card
      omega
    obtain ⟨vw, hvw_nbr, hvw_not_erase⟩ := Finset.not_subset.mp hnot_sub
    have hadj_vu_vw : G.Adj vu vw := (mem_neighborFinset G vu vw).mp hvw_nbr
    have hvw_ne_vu : vw ≠ vu := hadj_vu_vw.ne'
    have hvw_not_mem : vw ∉ S := fun hmem ↦
      hvw_not_erase (Finset.mem_erase.mpr ⟨hvw_ne_vu, hmem⟩)
    let f : W → V := fun x ↦ if hx : x = w then vw else f' ⟨x, hx⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_cases hx : x = w <;> by_cases hy : y = w
      · exact hx.trans hy.symm
      · exfalso
        simp only [f, hx, ↓reduceDIte, hy] at hxy
        exact hvw_not_mem (hxy ▸ Finset.mem_image_of_mem f' (Finset.mem_univ _))
      · exfalso
        simp only [f, hx, ↓reduceDIte, hy] at hxy
        exact hvw_not_mem (hxy.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ _))
      · simp only [f, hx, ↓reduceDIte, hy] at hxy
        exact congrArg Subtype.val (f'.injective hxy)
    have hf_adj : ∀ {x y : W}, T.Adj x y → G.Adj (f x) (f y) := by
      intro x y hxy
      by_cases hx : x = w
      · subst hx
        have hy_ne : y ≠ x := hxy.ne'
        have hy_u : y = u := hu_uniq y hxy
        subst hy_u
        simp only [f, ↓reduceDIte, hy_ne]
        exact hadj_vu_vw.symm
      · by_cases hy : y = w
        · subst hy
          have hx_u : x = u := hu_uniq x hxy.symm
          subst hx_u
          simp only [f, hx, ↓reduceDIte]
          exact hadj_vu_vw
        · simp only [f, hx, ↓reduceDIte, hy]
          exact f'.toHom.map_adj (show T'.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
    exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

/-- **Greedy tree embedding under a minimum-degree bound.** Every finite tree `T` on `W` embeds
into any nonempty finite simple graph `G` on `V` whose minimum degree satisfies
`Fintype.card W - 1 ≤ G.minDegree`. -/
theorem IsTree.isContained_of_le_minDegree
    {V W : Type*} [Fintype V] [Fintype W] [Nonempty V]
    {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : T.IsTree) (hdeg : Fintype.card W - 1 ≤ G.minDegree) :
    T ⊑ G :=
  isTree_isContained_of_le_minDegree_aux (Fintype.card W) rfl hT hdeg

/-- **Base case `s = 2` of the Erdős–Sós theorem (under standard Lean axioms).** Every `2`-vertex
tree embeds into every finite simple graph with at least one edge. -/
theorem isContained_of_isTree_of_card_eq_two
    {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : SimpleGraph W) (hT : T.IsTree) (hs : Fintype.card W = 2)
    (hG : 0 < 2 * #G.edgeFinset) :
    T ⊑ G := by
  classical
  have hedge : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e, he⟩ := hedge
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet] at he
    have huv : G.Adj u v := he
    obtain ⟨w₀⟩ := hT.connected.nonempty
    let f : W → V := fun w ↦ if w = w₀ then u else v
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_cases hx : x = w₀ <;> by_cases hy : y = w₀
      · exact hx.trans hy.symm
      · exfalso
        simp only [f, hx, ↓reduceIte, hy] at hxy
        exact huv.ne hxy
      · exfalso
        simp only [f, hx, ↓reduceIte, hy] at hxy
        exact huv.ne hxy.symm
      · have hcard_erase : #(Finset.univ.erase w₀) = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ, hs]
        obtain ⟨w₁, hw₁⟩ := Finset.card_eq_one.mp hcard_erase
        have hx1 : x ∈ ({w₁} : Finset W) :=
          hw₁ ▸ Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
        have hy1 : y ∈ ({w₁} : Finset W) :=
          hw₁ ▸ Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
        rw [Finset.mem_singleton] at hx1 hy1
        exact hx1.trans hy1.symm
    have hf_adj : ∀ {x y : W}, T.Adj x y → G.Adj (f x) (f y) := by
      intro x y hxy
      by_cases hx : x = w₀
      · have hy : y ≠ w₀ := fun hy0 ↦ hxy.ne (hx.trans hy0.symm)
        simp only [f, hx, ↓reduceIte, hy]
        exact huv
      · by_cases hy : y = w₀
        · simp only [f, hx, ↓reduceIte, hy]
          exact huv.symm
        · exact absurd (hf_inj (by simp [f, hx, hy])) hxy.ne
    exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

end StandardAxioms

/-! ### 2. Extremal clique-union sharpness constructions -/

section Sharpness

/-- Any tree on strictly more than `k` vertices is forbidden in `uniformDisjointCliques m k`. -/
theorem isTree_free_disjointCliques {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) {m k : ℕ} (hk : k < Fintype.card W) :
    T.Free (uniformDisjointCliques m k) := by
  rintro ⟨f⟩
  obtain ⟨w₀⟩ := hT.connected.nonempty
  have hfst : ∀ w : W, (f w).1 = (f w₀).1 := fun w ↦ by
    obtain ⟨p⟩ := hT.connected w₀ w
    exact (map_eq_of_walk_disjointCliques f.toHom p).symm
  have hsnd_inj : Function.Injective (fun w : W ↦ (f w).2) := by
    intro w₁ w₂ h12
    apply f.injective
    exact Prod.ext ((hfst w₁).trans (hfst w₂).symm) h12
  have hle := Fintype.card_le_of_injective _ hsnd_inj
  rw [Fintype.card_fin] at hle
  omega

/-- **Sharpness witness (`K_{s - 1}`).** For every graph `T` on `W` with `2 ≤ Fintype.card W`,
there exists a nonempty finite graph `G` that is `T`-free and attains exact equality
`2 * #G.edgeFinset = (Fintype.card W - 2) * Fintype.card V`. -/
theorem exists_free_of_mul_card_eq_two_mul_edgeFinset
    {W : Type*} [Fintype W] (T : SimpleGraph W) (hs : 2 ≤ Fintype.card W) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      T.Free G ∧ 2 * #G.edgeFinset = (Fintype.card W - 2) * Fintype.card V := by
  let k := Fintype.card W - 1
  have hk_pos : 0 < k := by omega
  have : Nonempty (Fin 1 × Fin k) := ⟨(0, ⟨0, hk_pos⟩)⟩
  refine ⟨Fin 1 × Fin k, inferInstance, inferInstance, uniformDisjointCliques 1 k,
    inferInstance, ?_, ?_⟩
  · rintro ⟨f⟩
    have hle := Fintype.card_le_of_injective f f.injective
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
    omega
  · rw [two_mul_card_edgeFinset_uniformDisjointCliques, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    have hk_sub : k - 1 = Fintype.card W - 2 := by omega
    rw [hk_sub, mul_comm]

/-- **Arbitrarily large sharpness witnesses (`m K_{s - 1}`).** For every `s`-vertex tree `T`
(`2 ≤ s`) and every `m ≥ 1`, the disjoint union of `m` cliques of order `s - 1` is a nonempty
`T`-free graph on `m * (s - 1)` vertices attaining `2 * #G.edgeFinset = (s - 2) * |V|`. -/
theorem exists_free_of_isTree_of_mul_card_eq_two_mul_edgeFinset
    {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (hs : 2 ≤ Fintype.card W) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      T.Free G ∧ Fintype.card V = m * (Fintype.card W - 1) ∧
        2 * #G.edgeFinset = (Fintype.card W - 2) * Fintype.card V := by
  let k := Fintype.card W - 1
  have hk_pos : 0 < k := by omega
  have : Nonempty (Fin m × Fin k) := ⟨(⟨0, hm⟩, ⟨0, hk_pos⟩)⟩
  refine ⟨Fin m × Fin k, inferInstance, inferInstance, uniformDisjointCliques m k, inferInstance,
    isTree_free_disjointCliques hT (by omega), ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · rw [two_mul_card_edgeFinset_uniformDisjointCliques, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    have hk_sub : k - 1 = Fintype.card W - 2 := by omega
    rw [hk_sub, mul_comm]

end Sharpness

/-! ### 3. The Erdős–Sós Tree Embedding Conjecture (`Prop` hypothesis) and corollaries -/

section ErdosSosConjectureSection

/-- **Erdős–Sós Tree Embedding Conjecture** (Erdős 1964; see also recent preprints Riordan–Scott
2026, `arXiv:2609.15893` and Wood 2026, `arXiv:2609.17877`): every finite simple graph `G` on `n`
vertices with `(s - 2) * n < 2 * #G.edgeFinset` contains a copy of every tree `T` on `s ≥ 2`
vertices. Stated on canonical finite vertex types `Fin n` and `Fin s` so it lifts uniformly to
arbitrary finite types `{V : Type u} {W : Type v} [Fintype V] [Fintype W]`. -/
def ErdosSosConjecture : Prop :=
  ∀ ⦃n s : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : SimpleGraph (Fin s)),
    T.IsTree → 2 ≤ s → (s - 2) * n < 2 * #G.edgeFinset → T ⊑ G

/-- Unfolding equivalence for `ErdosSosConjecture`. -/
@[simp]
theorem erdosSosConjecture_iff :
    ErdosSosConjecture ↔
      ∀ ⦃n s : ℕ⦄ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : SimpleGraph (Fin s)),
        T.IsTree → 2 ≤ s → (s - 2) * n < 2 * #G.edgeFinset → T ⊑ G :=
  Iff.rfl

/-- **Universe-polymorphic tree embedding from `ErdosSosConjecture`**: assuming
`ErdosSosConjecture`, every finite simple graph `G` on `V` satisfying
`(Fintype.card W - 2) * Fintype.card V < 2 * #G.edgeFinset` contains a copy of every tree `T`
on `W` with `2 ≤ Fintype.card W`. -/
theorem isContained_of_isTree_of_mul_card_lt_two_mul_edgeFinset
    (hES : ErdosSosConjecture)
    {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : SimpleGraph W) (hT : T.IsTree) (hs : 2 ≤ Fintype.card W)
    (hG : (Fintype.card W - 2) * Fintype.card V < 2 * #G.edgeFinset) :
    T ⊑ G := by
  classical
  set n := Fintype.card V
  set s := Fintype.card W
  let eV : V ≃ Fin n := Fintype.equivFin V
  let eW : W ≃ Fin s := Fintype.equivFin W
  let G' : SimpleGraph (Fin n) := G.map eV.toEmbedding
  let T' : SimpleGraph (Fin s) := T.map eW.toEmbedding
  have iG : G ≃g G' := Iso.map eV G
  have iT : T ≃g T' := Iso.map eW T
  have hT' : T'.IsTree := iT.symm.isTree_iff.mpr hT
  have hedge : #G'.edgeFinset = #G.edgeFinset := iG.symm.card_edgeFinset_eq
  obtain ⟨f'⟩ := hES G' T' hT' hs (by simpa [hedge] using hG)
  exact ⟨(iG.symm.toCopy.comp f').comp iT.toCopy⟩

/-- **Contrapositive edge bound for tree-free graphs** under `ErdosSosConjecture`. -/
theorem two_mul_card_edgeFinset_le_of_isTree_of_free
    (hES : ErdosSosConjecture)
    {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : SimpleGraph W} (hT : T.IsTree) (hs : 2 ≤ Fintype.card W) (hfree : T.Free G) :
    2 * #G.edgeFinset ≤ (Fintype.card W - 2) * Fintype.card V := by
  by_contra! hlt
  exact hfree (isContained_of_isTree_of_mul_card_lt_two_mul_edgeFinset hES T hT hs hlt)

/-- **Edge-count form of the Erdős–Sós bound for `T`-free graphs** under `ErdosSosConjecture`. -/
theorem two_mul_card_edgeFinset_le_of_isTree_of_card_edgeFinset_of_free
    (hES : ErdosSosConjecture)
    {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (ht : 1 ≤ #T.edgeFinset) (hfree : T.Free G) :
    2 * #G.edgeFinset ≤ (#T.edgeFinset - 1) * Fintype.card V := by
  have hcard := hT.card_edgeFinset
  have hbound := two_mul_card_edgeFinset_le_of_isTree_of_free hES hT (by omega) hfree
  rwa [show Fintype.card W - 2 = #T.edgeFinset - 1 by omega] at hbound

/-- **Edge-count tree embedding** under `ErdosSosConjecture`. -/
theorem isContained_of_isTree_of_card_edgeFinset_lt
    (hES : ErdosSosConjecture)
    {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : SimpleGraph W) [DecidableRel T.Adj]
    (hT : T.IsTree) (ht : 1 ≤ #T.edgeFinset)
    (hG : (#T.edgeFinset - 1) * Fintype.card V < 2 * #G.edgeFinset) :
    T ⊑ G := by
  have hcard := hT.card_edgeFinset
  exact isContained_of_isTree_of_mul_card_lt_two_mul_edgeFinset hES T hT (by omega)
    (by rwa [show Fintype.card W - 2 = #T.edgeFinset - 1 by omega])

/-- **Rational average-degree tree embedding** under `ErdosSosConjecture`. -/
theorem isContained_of_isTree_of_lt_two_mul_edgeFinset_div_card
    (hES : ErdosSosConjecture)
    {V W : Type*} [Fintype V] [Fintype W] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : SimpleGraph W) (hT : T.IsTree) (hs : 2 ≤ Fintype.card W)
    (hG : ((Fintype.card W : ℚ) - 2) < (2 * (#G.edgeFinset : ℚ)) / (Fintype.card V : ℚ)) :
    T ⊑ G := by
  have hV_pos : (0 : ℚ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : ((Fintype.card W : ℚ) - 2) * Fintype.card V < 2 * (#G.edgeFinset : ℚ) :=
    (lt_div_iff₀ hV_pos).mp hG
  have hsub : ((Fintype.card W - 2 : ℕ) : ℚ) = (Fintype.card W : ℚ) - 2 := by
    rw [Nat.cast_sub hs, Nat.cast_ofNat]
  rw [← hsub] at hmul
  have hnat : (Fintype.card W - 2) * Fintype.card V < 2 * #G.edgeFinset := by
    exact_mod_cast hmul
  exact isContained_of_isTree_of_mul_card_lt_two_mul_edgeFinset hES T hT hs hnat

/-- **Rational average-degree upper bound for tree-free graphs** under `ErdosSosConjecture`. -/
theorem two_mul_card_edgeFinset_div_card_le_of_isTree_of_free
    (hES : ErdosSosConjecture)
    {V W : Type*} [Fintype V] [Fintype W] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : SimpleGraph W} (hT : T.IsTree) (hs : 2 ≤ Fintype.card W) (hfree : T.Free G) :
    (2 * (#G.edgeFinset : ℚ)) / (Fintype.card V : ℚ) ≤ (Fintype.card W : ℚ) - 2 := by
  have hV_pos : (0 : ℚ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hV_pos]
  have hsub : ((Fintype.card W - 2 : ℕ) : ℚ) = (Fintype.card W : ℚ) - 2 := by
    rw [Nat.cast_sub hs, Nat.cast_ofNat]
  rw [← hsub]
  exact_mod_cast two_mul_card_edgeFinset_le_of_isTree_of_free hES hT hs hfree

/-- **Extremal number bound for trees** under `ErdosSosConjecture`: for every finite tree `T` on
`W` with `2 ≤ Fintype.card W` and every `n : ℕ`,
`2 * extremalNumber n T ≤ (Fintype.card W - 2) * n`. -/
theorem two_mul_extremalNumber_le_of_isTree
    (hES : ErdosSosConjecture)
    {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (hs : 2 ≤ Fintype.card W) (n : ℕ) :
    2 * extremalNumber n T ≤ (Fintype.card W - 2) * n := by
  have hle : extremalNumber (Fintype.card (Fin n)) T ≤ ((Fintype.card W - 2) * n) / 2 := by
    rw [extremalNumber_le_iff]
    intro G _ hfree
    have h2 := two_mul_card_edgeFinset_le_of_isTree_of_free hES hT hs hfree
    rw [Fintype.card_fin] at h2
    omega
  rw [Fintype.card_fin] at hle
  omega

end ErdosSosConjectureSection

end SimpleGraph
