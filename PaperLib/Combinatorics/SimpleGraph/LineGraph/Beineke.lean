/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.LineGraph.VanRooijWilf

/-!
# Beineke's Forbidden Induced Subgraph Characterization of Line Graphs

Formalization of Beineke's Theorem (1968/1970) for arbitrary simple graphs `G` (finite or infinite)
on canonical Mathlib `SimpleGraph` carriers under standard Lean axioms: a simple graph `G` is a line
graph if and only if `G` contains none of Beineke's nine graphs `beinekeL1` through `beinekeL9` as
an induced subgraph (`PaperLib.SimpleGraph.IsBeinekeFree G`).

We prove that none of `beinekeGraph i` satisfies `PaperLib.SimpleGraph.IsVanRooijWilf`
(`PaperLib.SimpleGraph.not_isVanRooijWilf_beinekeGraph`), establish the equivalence
`PaperLib.SimpleGraph.isVanRooijWilf_iff_isBeinekeFree` on arbitrary vertex types `V : Type*`,
combine it with `PaperLib.SimpleGraph.isLineGraph_iff_isVanRooijWilf` to obtain
`PaperLib.SimpleGraph.isLineGraph_iff_isBeinekeFree`, and prove mutual induced-subgraph
incomparability `PaperLib.SimpleGraph.beinekeGraph_isInducedSubgraphFree`.

## Main declarations

- **Non-line obstructions**: `PaperLib.SimpleGraph.not_isVanRooijWilf_beinekeGraph`,
  `PaperLib.SimpleGraph.not_isLineGraph_beinekeGraph`,
  `PaperLib.SimpleGraph.not_isVanRooijWilf_beinekeL2`,
  `PaperLib.SimpleGraph.not_isLineGraph_beinekeL2`.
- **Equivalence with van Rooij–Wilf**: `PaperLib.SimpleGraph.IsVanRooijWilf.isBeinekeFree`,
  `PaperLib.SimpleGraph.IsBeinekeFree.isVanRooijWilf`,
  `PaperLib.SimpleGraph.isVanRooijWilf_iff_isBeinekeFree`.
- **Beineke's theorem**: `PaperLib.SimpleGraph.IsLineGraph.isBeinekeFree`,
  `PaperLib.SimpleGraph.IsBeinekeFree.isLineGraph`,
  `PaperLib.SimpleGraph.isLineGraph_iff_isBeinekeFree`.
- **Minimality and irredundancy**: `PaperLib.SimpleGraph.beinekeGraph_isInducedSubgraphFree`,
  `PaperLib.SimpleGraph.not_isLineGraph_and_isInducedSubgraphFree_ne`.
- **Witnesses**: `PaperLib.SimpleGraph.isBeinekeFree_lineGraph`,
  `PaperLib.SimpleGraph.isBeinekeFree_cycleGraph_four`,
  `PaperLib.SimpleGraph.isBeinekeFree_deleteEdges_top_four`,
  `PaperLib.SimpleGraph.not_isBeinekeFree_beinekeGraph`.

## References

* Lowell W. Beineke, *Characterizations of derived graphs*, Journal of Combinatorial Theory
  (1970), DOI `10.1016/s0021-9800(70)80019-9`.
* A. C. M. van Rooij and H. S. Wilf, *The interchange graph of a finite graph*, Acta Mathematica
  Academiae Scientiarum Hungaricae (1965), DOI `10.1007/bf01904834`.
* Reinhard Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer Berlin Heidelberg
  (2017), DOI `10.1007/978-3-662-53622-3`.
* Lowell W. Beineke and Jay S. Bagga, *Line Graphs and Line Digraphs*, Developments in
  Mathematics, Springer International Publishing (2021), DOI `10.1007/978-3-030-81386-4`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

/-! ### 1. Non-Line Obstructions and Finite Boolean Adjacency Bridge -/

section BoolBridge

private lemma not_isVanRooijWilf_of_doubleOddDiamond {n : ℕ} {G : SimpleGraph (Fin n)}
    (a b c d x₁ x₂ : Fin n)
    (h1 : G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      ((G.Adj x₁ a ∧ G.Adj x₁ b ∧ G.Adj x₁ c) ∨
       (G.Adj x₁ a ∧ ¬ G.Adj x₁ b ∧ ¬ G.Adj x₁ c) ∨
       (¬ G.Adj x₁ a ∧ G.Adj x₁ b ∧ ¬ G.Adj x₁ c) ∨
       (¬ G.Adj x₁ a ∧ ¬ G.Adj x₁ b ∧ G.Adj x₁ c)))
    (h2 : G.Adj a b ∧ G.Adj a d ∧ G.Adj b d ∧
      ((G.Adj x₂ a ∧ G.Adj x₂ b ∧ G.Adj x₂ d) ∨
       (G.Adj x₂ a ∧ ¬ G.Adj x₂ b ∧ ¬ G.Adj x₂ d) ∨
       (¬ G.Adj x₂ a ∧ G.Adj x₂ b ∧ ¬ G.Adj x₂ d) ∨
       (¬ G.Adj x₂ a ∧ ¬ G.Adj x₂ b ∧ G.Adj x₂ d)))
    (hcd : c ≠ d) (hna : ¬ G.Adj c d) : ¬ IsVanRooijWilf G := fun h ↦
  hna (h.2 ⟨h1.1, h1.2.1, h1.2.2.1, x₁, h1.2.2.2⟩ ⟨h2.1, h2.2.1, h2.2.2.1, x₂, h2.2.2.2⟩ hcd)

/-- None of Beineke's nine graphs `beinekeGraph i` ($L_1, \dots, L_9$) satisfies the
van Rooij–Wilf condition. -/
theorem not_isVanRooijWilf_beinekeGraph (i : Fin 9) : ¬ IsVanRooijWilf (beinekeGraph i) := by
  fin_cases i
  · exact fun h ↦ ((isClawFree_iff_isInducedSubgraphFree_beinekeL1 beinekeL1).mp h.1)
      ⟨_root_.SimpleGraph.Embedding.refl⟩
  · exact not_isVanRooijWilf_of_doubleOddDiamond (G := beinekeL2) 1 2 3 4 0 0
      (by decide) (by decide) (by decide) (by decide)
  · exact not_isVanRooijWilf_of_doubleOddDiamond (G := beinekeL3) 1 2 3 4 0 5
      (by decide) (by decide) (by decide) (by decide)
  · exact not_isVanRooijWilf_of_doubleOddDiamond (G := beinekeL4) 1 2 3 4 0 5
      (by decide) (by decide) (by decide) (by decide)
  · exact not_isVanRooijWilf_of_doubleOddDiamond (G := beinekeL5) 2 3 1 4 0 5
      (by decide) (by decide) (by decide) (by decide)
  · exact not_isVanRooijWilf_of_doubleOddDiamond (G := beinekeL6) 2 3 0 4 1 5
      (by decide) (by decide) (by decide) (by decide)
  · exact not_isVanRooijWilf_of_doubleOddDiamond (G := beinekeL7) 2 3 0 5 4 1
      (by decide) (by decide) (by decide) (by decide)
  · exact not_isVanRooijWilf_of_doubleOddDiamond (G := beinekeL8) 0 1 3 4 2 2
      (by decide) (by decide) (by decide) (by decide)
  · exact not_isVanRooijWilf_of_doubleOddDiamond (G := beinekeL9) 0 1 2 5 4 3
      (by decide) (by decide) (by decide) (by decide)

/-- None of Beineke's nine graphs `beinekeGraph i` ($L_1, \dots, L_9$) is a line graph. -/
theorem not_isLineGraph_beinekeGraph (i : Fin 9) : ¬ IsLineGraph (beinekeGraph i) := fun h ↦
  not_isVanRooijWilf_beinekeGraph i (IsLineGraph.isVanRooijWilf h)

/-- Beineke's graph `beinekeL2` does not satisfy the van Rooij–Wilf condition. -/
theorem not_isVanRooijWilf_beinekeL2 : ¬ IsVanRooijWilf beinekeL2 :=
  not_isVanRooijWilf_beinekeGraph 1

/-- Beineke's graph `beinekeL2` is not a line graph. -/
theorem not_isLineGraph_beinekeL2 : ¬ IsLineGraph beinekeL2 :=
  not_isLineGraph_beinekeGraph 1

private def beinekeAdj (i : Fin 9) (x y : Fin (beinekeOrder i)) : Bool :=
  decide ((beinekeGraph i).Adj x y)

private lemma beinekeAdj_iff (i : Fin 9) (x y : Fin (beinekeOrder i)) :
    (beinekeGraph i).Adj x y ↔ beinekeAdj i x y = true :=
  decide_eq_true_iff.symm

private def validFinEmb {m n : ℕ} (adjH : Fin m → Fin m → Bool)
    (adjG : Fin n → Fin n → Bool) (f : Fin m → Fin n) : Bool :=
  (List.finRange m).all fun x ↦
    (List.finRange m).all fun y ↦
      ((x == y) == (f x == f y)) && (adjH x y == adjG (f x) (f y))

private def embeddingOfValidFinEmb {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {adjG : Fin n → Fin n → Bool} {fn : Fin n → V}
    (hfn_inj : Function.Injective fn)
    (hfn_adj : ∀ x y : Fin n, G.Adj (fn x) (fn y) ↔ adjG x y = true)
    (idx : Fin 9) (emb : Fin (beinekeOrder idx) → Fin n)
    (hvalid : validFinEmb (beinekeAdj idx) adjG emb = true) :
    beinekeGraph idx ↪g G := by
  have hpair : ∀ x y : Fin (beinekeOrder idx),
      (((x == y) == (emb x == emb y)) &&
        (beinekeAdj idx x y == adjG (emb x) (emb y))) = true := fun x y ↦
    List.all_eq_true.mp (List.all_eq_true.mp hvalid x (List.mem_finRange x))
      y (List.mem_finRange y)
  have hemb_inj : Function.Injective emb := fun x y hxy ↦ by
    have h1 := ((Bool.and_eq_true _ _).mp (hpair x y)).1
    have h2 : (emb x == emb y) = true := beq_iff_eq.mpr hxy
    rw [h2, beq_true] at h1
    exact beq_iff_eq.mp h1
  refine ⟨⟨fn ∘ emb, hfn_inj.comp hemb_inj⟩, ?_⟩
  intro x y
  have h2 := ((Bool.and_eq_true _ _).mp (hpair x y)).2
  have hadj_eq : beinekeAdj idx x y = adjG (emb x) (emb y) := beq_iff_eq.mp h2
  change G.Adj (fn (emb x)) (fn (emb y)) ↔ (beinekeGraph idx).Adj x y
  rw [hfn_adj, beinekeAdj_iff, hadj_eq]

end BoolBridge

/-! ### 2. Mutual Induced-Subgraph Incomparability of Beineke's Nine Graphs -/

section Minimality

private def indDeg {n : ℕ} (adj : Fin n → Fin n → Bool) (keep : Fin n → Bool) (x : Fin n) : ℕ :=
  (List.finRange n).countP fun y ↦ keep y && adj x y

private def degProfile {n : ℕ} (adj : Fin n → Fin n → Bool) (keep : Fin n → Bool) : List ℕ :=
  (List.range 6).map fun d ↦
    (List.finRange n).countP fun x ↦ keep x && decide (indDeg adj keep x = d)

private lemma countP_finRange_eq_card_filter {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p =
      ((Finset.univ : Finset (Fin n)).filter fun x ↦ p x = true).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
  congr 1
  ext x
  simp

private lemma degProfile_eq_of_embedding {i j : Fin 9}
    (f : beinekeGraph j ↪g beinekeGraph i) (keep : Fin (beinekeOrder i) → Bool)
    (hkeep : ∀ x : Fin (beinekeOrder i), keep x = true ↔ ∃ u : Fin (beinekeOrder j), f u = x) :
    degProfile (beinekeAdj i) keep = degProfile (beinekeAdj j) (fun _ ↦ true) := by
  have hind_deg : ∀ u : Fin (beinekeOrder j),
      indDeg (beinekeAdj i) keep (f u) = indDeg (beinekeAdj j) (fun _ ↦ true) u := by
    intro u
    rw [indDeg, indDeg, countP_finRange_eq_card_filter, countP_finRange_eq_card_filter]
    have hset : (Finset.univ.filter fun y : Fin (beinekeOrder i) ↦
          (keep y && beinekeAdj i (f u) y) = true) =
        (Finset.univ.filter fun v : Fin (beinekeOrder j) ↦
          beinekeAdj j u v = true).map f.toEmbedding := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Finset.mem_map,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨hy, hadj⟩
        obtain ⟨v, rfl⟩ := (hkeep y).mp hy
        exact ⟨v, (beinekeAdj_iff j u v).mp (f.map_rel_iff.mp ((beinekeAdj_iff i _ _).mpr hadj)),
          rfl⟩
      · rintro ⟨v, hadj, rfl⟩
        exact ⟨(hkeep (f v)).mpr ⟨v, rfl⟩,
          (beinekeAdj_iff i _ _).mp (f.map_rel_iff.mpr ((beinekeAdj_iff j u v).mpr hadj))⟩
    rw [hset, Finset.card_map]
    simp
  unfold degProfile
  congr 1
  funext d
  rw [countP_finRange_eq_card_filter, countP_finRange_eq_card_filter]
  have hset : (Finset.univ.filter fun x : Fin (beinekeOrder i) ↦
        (keep x && decide (indDeg (beinekeAdj i) keep x = d)) = true) =
      (Finset.univ.filter fun u : Fin (beinekeOrder j) ↦
        (true && decide (indDeg (beinekeAdj j) (fun _ ↦ true) u = d)) = true).map
        f.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.true_and,
      decide_eq_true_eq, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hdeg⟩
      obtain ⟨u, rfl⟩ := (hkeep x).mp hx
      exact ⟨u, (hind_deg u).symm.trans hdeg, rfl⟩
    · rintro ⟨u, hdeg, rfl⟩
      exact ⟨(hkeep (f u)).mpr ⟨u, rfl⟩, (hind_deg u).trans hdeg⟩
  rw [hset, Finset.card_map]

private lemma beineke_degProfile_ne_same :
    ∀ i j : Fin 9, i ≠ j → beinekeOrder i = beinekeOrder j →
      degProfile (beinekeAdj i) (fun _ ↦ true) ≠ degProfile (beinekeAdj j) (fun _ ↦ true) := by
  decide

private lemma beineke_degProfile_ne_erase_one :
    ∀ i j : Fin 9, beinekeOrder j + 1 = beinekeOrder i →
      ∀ w : Fin (beinekeOrder i),
        degProfile (beinekeAdj i) (fun x ↦ x != w) ≠
          degProfile (beinekeAdj j) (fun _ ↦ true) := by
  decide

private lemma beineke_degProfile_ne_erase_two :
    ∀ i j : Fin 9, beinekeOrder j + 2 = beinekeOrder i →
      ∀ w₁ w₂ : Fin (beinekeOrder i), w₁ ≠ w₂ →
        degProfile (beinekeAdj i) (fun x ↦ (x != w₁) && (x != w₂)) ≠
          degProfile (beinekeAdj j) (fun _ ↦ true) := by
  decide

/-- Mutual induced-subgraph incomparability of Beineke's nine forbidden subgraphs: for any distinct
indices `i ≠ j` in `Fin 9`, `beinekeGraph i` contains no induced copy of `beinekeGraph j`. -/
theorem beinekeGraph_isInducedSubgraphFree (i j : Fin 9) (hij : i ≠ j) :
    (beinekeGraph i).IsInducedSubgraphFree (beinekeGraph j) := by
  rw [isInducedSubgraphFree_iff, isEmpty_iff]
  intro f
  have hle : beinekeOrder j ≤ beinekeOrder i := by
    have := Fintype.card_le_of_injective f f.injective
    simpa only [Fintype.card_fin] using this
  have hbounds : 4 ≤ beinekeOrder j ∧ beinekeOrder i ≤ 6 := by
    constructor
    · fin_cases j <;> decide
    · fin_cases i <;> decide
  let s : Finset (Fin (beinekeOrder i)) := Finset.univ.map f.toEmbedding
  have hs_card : s.card = beinekeOrder j := by simp [s]
  let compl : Finset (Fin (beinekeOrder i)) := Finset.univ \ s
  have hcompl_card : compl.card = beinekeOrder i - beinekeOrder j := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin,
      hs_card]
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · have hcompl_empty : compl = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsurj : ∀ x : Fin (beinekeOrder i), true = true ↔ ∃ u, f u = x := fun x ↦ by
      refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      have hx : x ∈ s := by
        by_contra hns
        have hmem : x ∈ compl := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hns⟩
        rw [hcompl_empty] at hmem
        exact Finset.notMem_empty x hmem
      simpa [s] using hx
    exact beineke_degProfile_ne_same i j hij heq.symm
      (degProfile_eq_of_embedding f (fun _ ↦ true) hsurj)
  · rcases (show beinekeOrder j + 1 = beinekeOrder i ∨ beinekeOrder j + 2 = beinekeOrder i
        by omega) with h1 | h2
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show compl.card = 1 by omega)
      have hkeep : ∀ x : Fin (beinekeOrder i), (x != w) = true ↔ ∃ u, f u = x := fun x ↦ by
        have hx : x ∈ compl ↔ x = w := by rw [hw, Finset.mem_singleton]
        rw [bne_iff_ne, Ne, ← hx]
        simp [compl, s]
      exact beineke_degProfile_ne_erase_one i j h1 w
        (degProfile_eq_of_embedding f (fun x ↦ x != w) hkeep)
    · obtain ⟨w₁, w₂, hw₁₂, hw⟩ := Finset.card_eq_two.mp (show compl.card = 2 by omega)
      have hkeep : ∀ x : Fin (beinekeOrder i),
          ((x != w₁) && (x != w₂)) = true ↔ ∃ u, f u = x := by
        intro x
        have hx : x ∈ compl ↔ x = w₁ ∨ x = w₂ := by
          rw [hw, Finset.mem_insert, Finset.mem_singleton]
        rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne, Ne, Ne, ← not_or, ← hx]
        simp [compl, s]
      exact beineke_degProfile_ne_erase_two i j h2 w₁ w₂ hw₁₂
        (degProfile_eq_of_embedding f (fun x ↦ (x != w₁) && (x != w₂)) hkeep)

end Minimality

/-! ### 3. Odd-Triangle Diamond Configurations and Finite Witness Tables -/

section DiamondWitnesses

private def vec4 {V : Type*} (a b c d : V) : Fin 4 → V
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d

private def vec6 {V : Type*} (a b c d u v : V) : Fin 6 → V
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => u | ⟨5, _⟩ => v

private lemma vec6_lt_four {V : Type*} (a b c d u v : V) {x : Fin 6} (hx : x.1 < 4) :
    vec6 a b c d u v x = vec4 a b c d ⟨x.1, hx⟩ :=
  match x, hx with
  | ⟨0, _⟩, _ | ⟨1, _⟩, _ | ⟨2, _⟩, _ | ⟨3, _⟩, _ => rfl
  | ⟨n + 4, _⟩, hx => absurd hx (Nat.not_lt_of_ge (Nat.le_add_left 4 n))

private def baseDiamondAdj (i j : Fin 4) : Bool :=
  (i != j) && !((i == 2 && j == 3) || (i == 3 && j == 2))

private def oddAbcPat : Fin 8 → Fin 4 → Bool
  | ⟨0, _⟩ => ![true, false, false, false] | ⟨1, _⟩ => ![false, true, false, false]
  | ⟨2, _⟩ => ![false, false, true, false] | ⟨3, _⟩ => ![true, true, true, false]
  | ⟨4, _⟩ => ![true, false, false, true]  | ⟨5, _⟩ => ![false, true, false, true]
  | ⟨6, _⟩ => ![false, false, true, true]  | ⟨7, _⟩ => ![true, true, true, true]

private def oddAbdPat : Fin 8 → Fin 4 → Bool
  | ⟨0, _⟩ => ![true, false, false, false] | ⟨1, _⟩ => ![false, true, false, false]
  | ⟨2, _⟩ => ![true, false, true, false]  | ⟨3, _⟩ => ![false, true, true, false]
  | ⟨4, _⟩ => ![false, false, false, true] | ⟨5, _⟩ => ![true, true, false, true]
  | ⟨6, _⟩ => ![false, false, true, true]  | ⟨7, _⟩ => ![true, true, true, true]

private def diamond6Adj (iu iv : Fin 8) (uv : Bool) (x y : Fin 6) : Bool :=
  if hx : x.1 < 4 then
    if hy : y.1 < 4 then baseDiamondAdj ⟨x.1, hx⟩ ⟨y.1, hy⟩
    else if y.1 = 4 then oddAbcPat iu ⟨x.1, hx⟩
    else oddAbdPat iv ⟨x.1, hx⟩
  else if x.1 = 4 then
    if hy : y.1 < 4 then oddAbcPat iu ⟨y.1, hy⟩
    else if y.1 = 5 then uv else false
  else
    if hy : y.1 < 4 then oddAbdPat iv ⟨y.1, hy⟩
    else if y.1 = 4 then uv else false

private def w5Entry : Fin 8 → Fin 9 × List (Fin 5)
  | ⟨0, _⟩ => (0, [0, 2, 3, 4]) | ⟨1, _⟩ => (0, [1, 2, 3, 4])
  | ⟨6, _⟩ => (1, [4, 0, 1, 2, 3]) | ⟨7, _⟩ => (7, [0, 1, 4, 2, 3])
  | _ => (0, [])

private lemma oddAbcPat_eq_oddAbdPat_valid :
    ∀ iu iv : Fin 8,
      ((List.finRange 4).all fun i ↦ oddAbcPat iu i == oddAbdPat iv i) = true →
      validFinEmb (beinekeAdj (w5Entry iu).1)
        (fun x y : Fin 5 ↦ diamond6Adj iu iv false x.castSucc y.castSucc)
        (fun x ↦ (w5Entry iu).2.getD x.1 0) = true := by
  decide

private def w6List : List (Fin 9 × List (Fin 6)) :=
  [ (0, [0, 1, 4, 5]), (0, [0, 2, 3, 4]), (0, [0, 2, 3, 4]), (0, [0, 2, 3, 4]),
    (0, [0, 1, 4, 5]), (0, [0, 2, 3, 4]), (0, [0, 2, 3, 4]), (0, [0, 2, 3, 4]),
    (0, [0, 2, 3, 4]), (0, [0, 2, 3, 4]), (0, [0, 2, 3, 4]), (0, [0, 2, 3, 4]),
    (0, [0, 2, 3, 4]), (0, [0, 2, 3, 4]), (0, [0, 2, 3, 4]), (0, [0, 2, 3, 4]),
    (0, [0, 2, 3, 5]), (0, [0, 2, 3, 5]), (0, [1, 0, 4, 5]), (0, [1, 2, 3, 4]),
    (0, [1, 2, 3, 4]), (0, [1, 2, 3, 4]), (0, [1, 0, 4, 5]), (0, [1, 2, 3, 4]),
    (0, [1, 2, 3, 4]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 4]),
    (0, [1, 2, 3, 4]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 4]),
    (0, [0, 2, 3, 5]), (0, [0, 2, 3, 5]), (0, [1, 2, 3, 5]), (0, [1, 2, 3, 5]),
    (0, [2, 1, 4, 5]), (6, [1, 3, 0, 2, 4, 5]), (0, [2, 0, 4, 5]), (6, [0, 3, 1, 2, 4, 5]),
    (3, [4, 0, 1, 2, 3, 5]), (2, [4, 0, 1, 2, 3, 5]), (4, [4, 2, 0, 1, 3, 5]),
    (1, [4, 0, 1, 2, 5]), (0, [2, 0, 4, 5]), (1, [5, 0, 1, 2, 3]), (7, [0, 1, 5, 2, 3]),
    (7, [0, 1, 5, 2, 3]), (0, [0, 2, 3, 5]), (0, [0, 2, 3, 5]), (0, [1, 2, 3, 5]),
    (0, [1, 2, 3, 5]), (0, [0, 3, 4, 5]), (7, [0, 2, 4, 1, 5]), (0, [1, 3, 4, 5]),
    (7, [1, 2, 4, 0, 5]), (4, [5, 3, 0, 1, 2, 4]), (1, [5, 0, 1, 3, 4]),
    (5, [2, 4, 0, 1, 3, 5]), (7, [0, 1, 4, 2, 5]), (1, [5, 0, 1, 2, 3]), (1, [3, 2, 4, 0, 5]),
    (7, [0, 1, 2, 4, 5]), (7, [0, 1, 5, 2, 3]), (0, [0, 1, 4, 5]), (0, [0, 2, 3, 5]),
    (0, [1, 2, 3, 5]), (0, [1, 2, 3, 5]), (0, [0, 1, 4, 5]), (8, [0, 1, 2, 5, 4, 3]),
    (6, [2, 5, 1, 0, 4, 3]), (1, [4, 1, 2, 0, 5]), (0, [3, 1, 4, 5]), (6, [1, 2, 0, 3, 5, 4]),
    (0, [0, 2, 4, 5]), (7, [0, 3, 5, 1, 4]), (0, [3, 1, 4, 5]), (1, [2, 3, 4, 0, 5]),
    (7, [0, 1, 5, 2, 3]), (7, [0, 1, 5, 2, 3]), (0, [0, 2, 3, 5]), (0, [0, 2, 3, 5]),
    (0, [1, 0, 4, 5]), (0, [1, 2, 3, 5]), (6, [2, 5, 0, 1, 4, 3]), (1, [4, 0, 2, 1, 5]),
    (0, [1, 0, 4, 5]), (8, [1, 0, 2, 5, 4, 3]), (0, [3, 0, 4, 5]), (6, [0, 2, 1, 3, 5, 4]),
    (0, [1, 2, 4, 5]), (7, [1, 3, 5, 0, 4]), (0, [3, 0, 4, 5]), (1, [2, 3, 4, 1, 5]),
    (7, [0, 1, 5, 2, 3]), (7, [0, 1, 5, 2, 3]), (0, [0, 2, 3, 5]), (0, [0, 2, 3, 5]),
    (0, [1, 2, 3, 5]), (0, [1, 2, 3, 5]), (0, [2, 1, 4, 5]), (1, [3, 2, 5, 0, 4]),
    (0, [2, 0, 4, 5]), (1, [3, 2, 5, 1, 4]), (0, [3, 0, 4, 5]), (1, [4, 0, 1, 2, 3]),
    (1, [4, 0, 1, 2, 3]), (1, [2, 3, 5, 0, 4]), (0, [2, 0, 4, 5]), (1, [0, 4, 5, 2, 3]),
    (1, [4, 0, 1, 2, 3]), (1, [4, 0, 1, 2, 3]), (0, [0, 2, 3, 5]), (0, [0, 2, 3, 5]),
    (0, [1, 2, 3, 5]), (0, [1, 2, 3, 5]), (7, [0, 1, 4, 2, 3]), (7, [0, 1, 4, 2, 3]),
    (7, [0, 1, 4, 2, 3]), (7, [0, 1, 4, 2, 3]), (7, [0, 1, 4, 2, 3]), (7, [0, 1, 4, 2, 3]),
    (7, [0, 1, 3, 4, 5]), (7, [0, 1, 4, 2, 3]), (1, [5, 0, 1, 2, 3]), (1, [5, 0, 1, 2, 3]),
    (7, [0, 1, 2, 4, 5]), (7, [0, 1, 4, 2, 3]) ]

private def w6Entry (iu iv : Fin 8) (uv : Bool) : Fin 9 × List (Fin 6) :=
  w6List.getD (iu.1 * 16 + iv.1 * 2 + cond uv 1 0) (0, [])

private lemma w6Entry_valid :
    ∀ (iu iv : Fin 8) (uv : Bool),
      validFinEmb (beinekeAdj (w6Entry iu iv uv).1) (diamond6Adj iu iv uv)
        (fun x ↦ (w6Entry iu iv uv).2.getD x.1 0) = true := by
  intro iu; fin_cases iu <;> decide

private lemma oddWitness_disjoint {V : Type*} {G : SimpleGraph V} {a b c d u : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (had : G.Adj a d) (hbd : G.Adj b d) (hncd : ¬ G.Adj c d)
    (hu : (G.Adj u a ∧ G.Adj u b ∧ G.Adj u c) ∨
          (G.Adj u a ∧ ¬ G.Adj u b ∧ ¬ G.Adj u c) ∨
          (¬ G.Adj u a ∧ G.Adj u b ∧ ¬ G.Adj u c) ∨
          (¬ G.Adj u a ∧ ¬ G.Adj u b ∧ G.Adj u c)) :
    u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; rcases hu with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
    exacts [G.loopless.irrefl _ h, G.loopless.irrefl _ h, h hac, h hab]
  · rintro rfl; rcases hu with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩
    exacts [G.loopless.irrefl _ h, h hbc, G.loopless.irrefl _ h, h hab.symm]
  · rintro rfl; rcases hu with ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩
    exacts [G.loopless.irrefl _ h, h hbc.symm, h hac.symm, G.loopless.irrefl _ h]
  · rintro rfl; rcases hu with ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩
    exacts [hncd h.symm, h hbd.symm, h had.symm, hncd h.symm]

private lemma exists_oddAbcPat {V : Type*} {G : SimpleGraph V} {a b c d u : V}
    (hu : (G.Adj u a ∧ G.Adj u b ∧ G.Adj u c) ∨
          (G.Adj u a ∧ ¬ G.Adj u b ∧ ¬ G.Adj u c) ∨
          (¬ G.Adj u a ∧ G.Adj u b ∧ ¬ G.Adj u c) ∨
          (¬ G.Adj u a ∧ ¬ G.Adj u b ∧ G.Adj u c)) :
    ∃ iu : Fin 8, ∀ i : Fin 4, G.Adj u (vec4 a b c d i) ↔ oddAbcPat iu i = true := by
  by_cases hd : G.Adj u d <;>
    rcases hu with ⟨ha, hb, hc⟩ | ⟨ha, hnb, hnc⟩ | ⟨hna, hb, hnc⟩ | ⟨hna, hnb, hc⟩
  · exact ⟨7, fun i ↦ by fin_cases i <;> simp [vec4, oddAbcPat, *]⟩
  · exact ⟨4, fun i ↦ by fin_cases i <;> simp [vec4, oddAbcPat, *]⟩
  · exact ⟨5, fun i ↦ by fin_cases i <;> simp [vec4, oddAbcPat, *]⟩
  · exact ⟨6, fun i ↦ by fin_cases i <;> simp [vec4, oddAbcPat, *]⟩
  · exact ⟨3, fun i ↦ by fin_cases i <;> simp [vec4, oddAbcPat, *]⟩
  · exact ⟨0, fun i ↦ by fin_cases i <;> simp [vec4, oddAbcPat, *]⟩
  · exact ⟨1, fun i ↦ by fin_cases i <;> simp [vec4, oddAbcPat, *]⟩
  · exact ⟨2, fun i ↦ by fin_cases i <;> simp [vec4, oddAbcPat, *]⟩

private lemma exists_oddAbdPat {V : Type*} {G : SimpleGraph V} {a b c d v : V}
    (hv : (G.Adj v a ∧ G.Adj v b ∧ G.Adj v d) ∨
          (G.Adj v a ∧ ¬ G.Adj v b ∧ ¬ G.Adj v d) ∨
          (¬ G.Adj v a ∧ G.Adj v b ∧ ¬ G.Adj v d) ∨
          (¬ G.Adj v a ∧ ¬ G.Adj v b ∧ G.Adj v d)) :
    ∃ iv : Fin 8, ∀ i : Fin 4, G.Adj v (vec4 a b c d i) ↔ oddAbdPat iv i = true := by
  by_cases hc : G.Adj v c <;>
    rcases hv with ⟨ha, hb, hd⟩ | ⟨ha, hnb, hnd⟩ | ⟨hna, hb, hnd⟩ | ⟨hna, hnb, hd⟩
  · exact ⟨7, fun i ↦ by fin_cases i <;> simp [vec4, oddAbdPat, *]⟩
  · exact ⟨2, fun i ↦ by fin_cases i <;> simp [vec4, oddAbdPat, *]⟩
  · exact ⟨3, fun i ↦ by fin_cases i <;> simp [vec4, oddAbdPat, *]⟩
  · exact ⟨6, fun i ↦ by fin_cases i <;> simp [vec4, oddAbdPat, *]⟩
  · exact ⟨5, fun i ↦ by fin_cases i <;> simp [vec4, oddAbdPat, *]⟩
  · exact ⟨0, fun i ↦ by fin_cases i <;> simp [vec4, oddAbdPat, *]⟩
  · exact ⟨1, fun i ↦ by fin_cases i <;> simp [vec4, oddAbdPat, *]⟩
  · exact ⟨4, fun i ↦ by fin_cases i <;> simp [vec4, oddAbdPat, *]⟩

private lemma baseDiamond_adj_iff {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (had : G.Adj a d) (hbd : G.Adj b d) (hncd : ¬ G.Adj c d)
    (i j : Fin 4) :
    G.Adj (vec4 a b c d i) (vec4 a b c d j) ↔ baseDiamondAdj i j = true := by
  fin_cases i <;> fin_cases j <;> dsimp only [vec4]
  all_goals first
    | exact iff_of_false (G.loopless.irrefl _) (by decide)
    | exact iff_of_true hab (by decide) | exact iff_of_true hab.symm (by decide)
    | exact iff_of_true hac (by decide) | exact iff_of_true hac.symm (by decide)
    | exact iff_of_true hbc (by decide) | exact iff_of_true hbc.symm (by decide)
    | exact iff_of_true had (by decide) | exact iff_of_true had.symm (by decide)
    | exact iff_of_true hbd (by decide) | exact iff_of_true hbd.symm (by decide)
    | exact iff_of_false hncd (by decide) | exact iff_of_false (fun h ↦ hncd h.symm) (by decide)

private lemma vec6_adj_iff {V : Type*} {G : SimpleGraph V} {a b c d u v : V}
    {iu iv : Fin 8} {uv : Bool}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (had : G.Adj a d) (hbd : G.Adj b d) (hncd : ¬ G.Adj c d)
    (hu_pat : ∀ i : Fin 4, G.Adj u (vec4 a b c d i) ↔ oddAbcPat iu i = true)
    (hv_pat : ∀ i : Fin 4, G.Adj v (vec4 a b c d i) ↔ oddAbdPat iv i = true)
    (huv_adj : G.Adj u v ↔ uv = true) (x y : Fin 6) :
    G.Adj (vec6 a b c d u v x) (vec6 a b c d u v y) ↔ diamond6Adj iu iv uv x y = true := by
  unfold diamond6Adj
  split_ifs with hx hy hy4 hx4 hy hy5 hy hy4
  · rw [vec6_lt_four a b c d u v hx, vec6_lt_four a b c d u v hy]
    exact baseDiamond_adj_iff hab hac hbc had hbd hncd ⟨x.1, hx⟩ ⟨y.1, hy⟩
  · rw [vec6_lt_four a b c d u v hx, show y = 4 from Fin.ext hy4,
      show vec6 a b c d u v 4 = u from rfl, G.adj_comm]
    exact hu_pat ⟨x.1, hx⟩
  · rw [vec6_lt_four a b c d u v hx, show y = 5 from Fin.ext (by omega),
      show vec6 a b c d u v 5 = v from rfl, G.adj_comm]
    exact hv_pat ⟨x.1, hx⟩
  · rw [show x = 4 from Fin.ext hx4, show vec6 a b c d u v 4 = u from rfl,
      vec6_lt_four a b c d u v hy]
    exact hu_pat ⟨y.1, hy⟩
  · rw [show x = 4 from Fin.ext hx4, show y = 5 from Fin.ext hy5]; exact huv_adj
  · rw [show x = 4 from Fin.ext hx4, show y = 4 from Fin.ext (by omega)]; simp
  · rw [show x = 5 from Fin.ext (by omega), show vec6 a b c d u v 5 = v from rfl,
      vec6_lt_four a b c d u v hy]
    exact hv_pat ⟨y.1, hy⟩
  · rw [show x = 5 from Fin.ext (by omega), show y = 4 from Fin.ext hy4,
      show vec6 a b c d u v 5 = v from rfl, show vec6 a b c d u v 4 = u from rfl, G.adj_comm]
    exact huv_adj
  · rw [show x = 5 from Fin.ext (by omega), show y = 5 from Fin.ext (by omega)]; simp

end DiamondWitnesses

/-! ### 4. Beineke's Forbidden Subgraph Theorem -/

section MainTheorem

/-- Necessity of Beineke-freeness for the van Rooij–Wilf condition: every graph satisfying
`IsVanRooijWilf` contains none of Beineke's nine graphs $L_1, \dots, L_9$ as an induced subgraph. -/
theorem IsVanRooijWilf.isBeinekeFree {V : Type*} {G : SimpleGraph V} (hG : IsVanRooijWilf G) :
    IsBeinekeFree G := by
  rw [isBeinekeFree_iff_forall_beinekeGraph]
  intro i
  rw [isInducedSubgraphFree_iff, isEmpty_iff]
  intro f
  exact not_isVanRooijWilf_beinekeGraph i (Embedding.isVanRooijWilf f hG)

/-- Sufficiency of Beineke-freeness for the van Rooij–Wilf condition: every Beineke-free graph `G`
is claw-free and has no two odd triangles sharing an edge in an induced diamond. -/
theorem IsBeinekeFree.isVanRooijWilf {V : Type*} {G : SimpleGraph V} (hG : IsBeinekeFree G) :
    IsVanRooijWilf G := by
  classical
  have hfree := (isBeinekeFree_iff_forall_beinekeGraph G).mp hG
  rw [isVanRooijWilf_iff]
  refine ⟨(isClawFree_iff_isInducedSubgraphFree_beinekeL1 G).mpr (hfree 0), ?_⟩
  intro a b c d habc habd hcd
  by_contra hncd
  rw [isOddTriangleTriple_iff] at habc habd
  rcases habc with ⟨hab, hac, hbc, u, hu_odd⟩
  rcases habd with ⟨_, had, hbd, v, hv_odd⟩
  obtain ⟨hua, hub, huc, hud⟩ := oddWitness_disjoint hab hac hbc had hbd hncd hu_odd
  obtain ⟨hva, hvb, hvd, hvc⟩ :=
    oddWitness_disjoint hab had hbd hac hbc (fun h ↦ hncd h.symm) hv_odd
  obtain ⟨iu, hu_pat⟩ := exists_oddAbcPat (d := d) hu_odd
  obtain ⟨iv, hv_pat⟩ := exists_oddAbdPat (c := c) hv_odd
  by_cases huv : u = v
  · subst huv
    have heq_pat : ((List.finRange 4).all fun i ↦ oddAbcPat iu i == oddAbdPat iv i) = true :=
      List.all_eq_true.mpr fun i _ ↦
        beq_iff_eq.mpr (Bool.eq_iff_iff.mpr ((hu_pat i).symm.trans (hv_pat i)))
    have hfn_inj : Function.Injective (fun x : Fin 5 ↦ vec6 a b c d u u x.castSucc) := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> dsimp only [vec6] at hxy
      all_goals first
        | rfl | exact absurd hxy hab.ne | exact absurd hxy.symm hab.ne
        | exact absurd hxy hac.ne | exact absurd hxy.symm hac.ne | exact absurd hxy had.ne
        | exact absurd hxy.symm had.ne | exact absurd hxy hbc.ne | exact absurd hxy.symm hbc.ne
        | exact absurd hxy hbd.ne | exact absurd hxy.symm hbd.ne | exact absurd hxy hcd
        | exact absurd hxy.symm hcd | exact absurd hxy hua | exact absurd hxy.symm hua
        | exact absurd hxy hub | exact absurd hxy.symm hub | exact absurd hxy huc
        | exact absurd hxy.symm huc | exact absurd hxy hud | exact absurd hxy.symm hud
    let f := embeddingOfValidFinEmb hfn_inj
      (fun x y ↦ vec6_adj_iff hab hac hbc had hbd hncd hu_pat hv_pat (by simp)
        x.castSucc y.castSucc)
      (w5Entry iu).1 (fun x ↦ (w5Entry iu).2.getD x.1 0)
      (oddAbcPat_eq_oddAbdPat_valid iu iv heq_pat)
    exact ((isInducedSubgraphFree_iff _ _).mp (hfree (w5Entry iu).1)).false f
  · have hfn_inj : Function.Injective (vec6 a b c d u v) := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> dsimp only [vec6] at hxy
      all_goals first
        | rfl | exact absurd hxy hab.ne | exact absurd hxy.symm hab.ne
        | exact absurd hxy hac.ne | exact absurd hxy.symm hac.ne | exact absurd hxy had.ne
        | exact absurd hxy.symm had.ne | exact absurd hxy hbc.ne | exact absurd hxy.symm hbc.ne
        | exact absurd hxy hbd.ne | exact absurd hxy.symm hbd.ne | exact absurd hxy hcd
        | exact absurd hxy.symm hcd | exact absurd hxy hua | exact absurd hxy.symm hua
        | exact absurd hxy hub | exact absurd hxy.symm hub | exact absurd hxy huc
        | exact absurd hxy.symm huc | exact absurd hxy hud | exact absurd hxy.symm hud
        | exact absurd hxy hva | exact absurd hxy.symm hva | exact absurd hxy hvb
        | exact absurd hxy.symm hvb | exact absurd hxy hvc | exact absurd hxy.symm hvc
        | exact absurd hxy hvd | exact absurd hxy.symm hvd | exact absurd hxy huv
        | exact absurd hxy.symm huv
    let uv : Bool := decide (G.Adj u v)
    let f := embeddingOfValidFinEmb hfn_inj
      (vec6_adj_iff hab hac hbc had hbd hncd hu_pat hv_pat decide_eq_true_iff.symm)
      (w6Entry iu iv uv).1 (fun x ↦ (w6Entry iu iv uv).2.getD x.1 0)
      (w6Entry_valid iu iv uv)
    exact ((isInducedSubgraphFree_iff _ _).mp (hfree (w6Entry iu iv uv).1)).false f

/-- A simple graph `G` (finite or infinite) satisfies the van Rooij–Wilf condition if and only if
`G` is Beineke-free. -/
theorem isVanRooijWilf_iff_isBeinekeFree {V : Type*} (G : SimpleGraph V) :
    IsVanRooijWilf G ↔ IsBeinekeFree G :=
  ⟨IsVanRooijWilf.isBeinekeFree, IsBeinekeFree.isVanRooijWilf⟩

/-- Necessity direction of Beineke's theorem: every line graph is Beineke-free. -/
theorem IsLineGraph.isBeinekeFree {V : Type u} {G : SimpleGraph V} (hG : IsLineGraph G) :
    IsBeinekeFree G :=
  IsVanRooijWilf.isBeinekeFree (IsLineGraph.isVanRooijWilf hG)

/-- Sufficiency direction of Beineke's theorem: every Beineke-free graph (finite or infinite) is a
line graph. -/
theorem IsBeinekeFree.isLineGraph {V : Type u} {G : SimpleGraph V} (hG : IsBeinekeFree G) :
    IsLineGraph G :=
  IsVanRooijWilf.isLineGraph (IsBeinekeFree.isVanRooijWilf hG)

/-- **Beineke's Theorem (1968/1970)**: a simple graph `G` (finite or infinite) is a line graph if
and only if `G` contains none of Beineke's nine forbidden graphs `beinekeL1` through `beinekeL9`
as an induced subgraph (`IsBeinekeFree G`). -/
theorem isLineGraph_iff_isBeinekeFree {V : Type u} (G : SimpleGraph V) :
    IsLineGraph G ↔ IsBeinekeFree G :=
  (isLineGraph_iff_isVanRooijWilf G).trans (isVanRooijWilf_iff_isBeinekeFree G)

end MainTheorem

/-! ### 5. Concrete Witnesses and Irredundancy of Beineke's Nine Graphs -/

section Witnesses

/-- Every explicit line graph `H.lineGraph` is Beineke-free. -/
theorem isBeinekeFree_lineGraph {V : Type u} (H : SimpleGraph V) : IsBeinekeFree H.lineGraph :=
  IsLineGraph.isBeinekeFree (isLineGraph_lineGraph H)

/-- The `4`-cycle `cycleGraph 4` is Beineke-free. -/
theorem isBeinekeFree_cycleGraph_four : IsBeinekeFree (cycleGraph 4) :=
  IsLineGraph.isBeinekeFree isLineGraph_cycleGraph_four

/-- The diamond graph `(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}` is Beineke-free. -/
theorem isBeinekeFree_deleteEdges_top_four :
    IsBeinekeFree ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}) :=
  IsVanRooijWilf.isBeinekeFree isVanRooijWilf_deleteEdges_top_four

/-- None of Beineke's nine graphs `beinekeGraph i` ($L_1, \dots, L_9$) is Beineke-free. -/
theorem not_isBeinekeFree_beinekeGraph (i : Fin 9) : ¬ IsBeinekeFree (beinekeGraph i) := fun h ↦
  not_isVanRooijWilf_beinekeGraph i (IsBeinekeFree.isVanRooijWilf h)

/-- Exact irredundancy of Beineke's nine forbidden induced subgraphs: for every `i : Fin 9`,
`beinekeGraph i` is not a line graph yet avoids `beinekeGraph j` as an induced subgraph for every
`j ≠ i`. -/
theorem not_isLineGraph_and_isInducedSubgraphFree_ne (i : Fin 9) :
    ¬ IsLineGraph (beinekeGraph i) ∧
      ∀ j : Fin 9, j ≠ i → (beinekeGraph i).IsInducedSubgraphFree (beinekeGraph j) :=
  ⟨not_isLineGraph_beinekeGraph i, fun j hj ↦ beinekeGraph_isInducedSubgraphFree i j hj.symm⟩

end Witnesses

end PaperLib.SimpleGraph
