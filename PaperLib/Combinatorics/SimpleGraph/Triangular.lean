module

public import PaperLib.Combinatorics.SimpleGraph.ErdosGallai

import Mathlib.Tactic.Linarith

/-!
# Triangular Simple Graphs, Biregular Sequences, and the Egan–Nikolayevsky Conjecture

This module develops the theory of triangular simple graphs (in which every edge lies in at least
one triangle), triangular graphical degree sequences, two-block biregular degree sequences
`(a^p, b^q)`, and the open Egan–Nikolayevsky conjecture together with its biregular specialization,
built on top of `PaperLib.Combinatorics.SimpleGraph.ErdosGallai` under standard Lean axioms.

## Main declarations

* `SimpleGraph.isErdosGallai_iff_even_and_prefix`: for any antitone sequence `d : Fin n → ℕ`,
  equivalence between `SimpleGraph.IsErdosGallai d` and even total sum plus the prefix bounds
  `SimpleGraph.IsErdosGallaiPrefix d k` for all `1 ≤ k ≤ n`.
* `SimpleGraph.IsTriangular`, `SimpleGraph.isTriangular_def`, `SimpleGraph.isTriangular_bot`,
  `SimpleGraph.isTriangular_top_of_three_le`, `SimpleGraph.Iso.isTriangular_iff`,
  `SimpleGraph.isTriangular_map_equiv`: triangular simple graphs and isomorphism invariance.
* `SimpleGraph.IsTriangularGraphical`, `SimpleGraph.isTriangularGraphical_def`,
  `SimpleGraph.isTriangularGraphical_iff_exists_degree`,
  `SimpleGraph.IsTriangularGraphical.isGraphical`,
  `SimpleGraph.isTriangularGraphical_comp_equiv`: triangular graphical degree sequences and
  relabeling invariance.
* `SimpleGraph.biregularSeq`, `SimpleGraph.biregularSeq_def`, `SimpleGraph.biregularSeq_of_lt`,
  `SimpleGraph.biregularSeq_of_le`, `SimpleGraph.antitone_biregularSeq`,
  `SimpleGraph.le_biregularSeq`: two-block degree sequences `(a^p, b^q)`.
* `SimpleGraph.EganNikolayevskyConjecture`, `SimpleGraph.eganNikolayevskyConjecture_def`,
  `SimpleGraph.eganNikolayevskyConjecture_iff_isGraphical`: the open Egan–Nikolayevsky conjecture
  for triangular simple graphs and its equivalence with the graphical formulation.
* `SimpleGraph.EganNikolayevskyBiregularHypothesis`,
  `SimpleGraph.eganNikolayevskyBiregularHypothesis_def`,
  `SimpleGraph.eganNikolayevskyBiregularHypothesis_iff`,
  `SimpleGraph.EganNikolayevskyConjecture.biregularHypothesis`,
  `SimpleGraph.isTriangularGraphical_biregularSeq_split`: the biregular two-valued hypothesis,
  its derivation from the full conjecture, and the unconditional complete split-graph case.
* `SimpleGraph.isTriangularGraphical_fin3_const_two`, `SimpleGraph.not_isTriangular_top_fin2`,
  `SimpleGraph.isTriangular_top_fin3`: concrete positive and negative witnesses.
-/

public section

open Finset

namespace SimpleGraph

/-! ### Prefix-only formulation of the Erdős–Gallai criterion -/

section ErdosGallaiPrefix

/-- For any antitone sequence `d : Fin n → ℕ`, the Erdős–Gallai criterion `IsErdosGallai d` is
equivalent to even total degree sum together with the prefix bounds `IsErdosGallaiPrefix d k` for
every `1 ≤ k ≤ n`. The entry bound `d i < n` follows automatically from the `k = 1` inequality. -/
theorem isErdosGallai_iff_even_and_prefix {n : ℕ} {d : Fin n → ℕ} (hanti : Antitone d) :
    IsErdosGallai d ↔
      Even (∑ i, d i) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → IsErdosGallaiPrefix d k := by
  by_cases hn2 : 2 ≤ n
  · constructor
    · rintro ⟨_, heven, _, hpref⟩
      exact ⟨heven, hpref⟩
    · rintro ⟨heven, hpref⟩
      exact (isErdosGallai_iff_of_two_le hn2 hanti).mpr
        ⟨heven, fun k hk1 hkn ↦ hpref k hk1 (by omega)⟩
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · constructor
      · rintro ⟨_, heven, _, hpref⟩
        exact ⟨heven, hpref⟩
      · rintro ⟨heven, hpref⟩
        exact ⟨hanti, heven, fun i ↦ Fin.elim0 i, hpref⟩
    · constructor
      · rintro ⟨_, heven, _, hpref⟩
        exact ⟨heven, hpref⟩
      · rintro ⟨heven, hpref⟩
        refine ⟨hanti, heven, fun i ↦ ?_, hpref⟩
        have hk1 := (isErdosGallaiPrefix_iff d 1).mp (hpref 1 le_rfl le_rfl)
        have hlt : (Finset.univ.filter fun j : Fin 1 ↦ j.val < 1) = {0} := by
          ext j
          fin_cases j
          simp
        have hge : (Finset.univ.filter fun j : Fin 1 ↦ 1 ≤ j.val) = ∅ := by
          ext j
          fin_cases j
          simp
        rw [hlt, hge, Finset.sum_singleton, Finset.sum_empty] at hk1
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        omega

end ErdosGallaiPrefix

/-! ### Triangular simple graphs and triangular graphical degree sequences -/

section Triangular

/-- A simple graph `G` is *triangular* if every edge `u ~ v` belongs to at least one triangle
(i.e. has a common neighbor `w`). -/
def IsTriangular {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w

/-- Definitional unfolding of `SimpleGraph.IsTriangular`. -/
theorem isTriangular_def {V : Type*} (G : SimpleGraph V) :
    G.IsTriangular ↔ ∀ ⦃u v : V⦄, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w := by
  rfl

/-- The empty simple graph `⊥` is vacuously triangular. -/
@[simp]
theorem isTriangular_bot {V : Type*} : (⊥ : SimpleGraph V).IsTriangular := by
  intro u v h
  exact False.elim h

/-- The complete simple graph `⊤` on a finite type of cardinality at least `3` is triangular. -/
theorem isTriangular_top_of_three_le {V : Type*} [Fintype V] (hV : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsTriangular := by
  classical
  intro u v huv
  have hcard : 0 < #((Finset.univ : Finset V) \ {u, v}) := by
    have h1 := Finset.le_card_sdiff ({u, v} : Finset V) Finset.univ
    have h2 : #({u, v} : Finset V) ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hw
  exact ⟨w, Ne.symm hw.1, Ne.symm hw.2⟩

/-- Being triangular is invariant under graph isomorphism. -/
theorem Iso.isTriangular_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsTriangular ↔ H.IsTriangular := by
  constructor
  · intro hG u v huv
    obtain ⟨w, huw, hvw⟩ := hG ((e.map_rel_iff' (a := e.symm u) (b := e.symm v)).mp
      (by simpa using huv))
    refine ⟨e w, ?_, ?_⟩
    · simpa using e.map_rel_iff.mpr huw
    · simpa using e.map_rel_iff.mpr hvw
  · intro hH u v huv
    obtain ⟨w, huw, hvw⟩ := hH (e.map_rel_iff.mpr huv)
    refine ⟨e.symm w, ?_, ?_⟩
    · exact e.map_rel_iff.mp (by simpa using huw)
    · exact e.map_rel_iff.mp (by simpa using hvw)

/-- Pushing a simple graph forward along a vertex equivalence preserves `IsTriangular`. -/
@[grind =]
theorem isTriangular_map_equiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    (G.map e.toEmbedding).IsTriangular ↔ G.IsTriangular :=
  ((Iso.map e G).isTriangular_iff).symm

/-- A degree sequence `d : V → ℕ` on a vertex type `V` is *triangular graphical* if it is
realized by a triangular simple graph on `V`. -/
def IsTriangularGraphical {V : Type*} (d : V → ℕ) : Prop :=
  ∃ (G : SimpleGraph V), G.IsTriangular ∧ ∀ v, (G.neighborSet v).ncard = d v

/-- Definitional unfolding of `SimpleGraph.IsTriangularGraphical`. -/
theorem isTriangularGraphical_def {V : Type*} (d : V → ℕ) :
    IsTriangularGraphical d ↔
      ∃ (G : SimpleGraph V), G.IsTriangular ∧ ∀ v, (G.neighborSet v).ncard = d v := by
  rfl

/-- `IsTriangularGraphical d` is equivalent to the existence of a triangular simple graph with a
decidable adjacency relation whose `SimpleGraph.degree` function equals `d`. -/
theorem isTriangularGraphical_iff_exists_degree {V : Type*} [Fintype V] (d : V → ℕ) :
    IsTriangularGraphical d ↔
      ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), G.IsTriangular ∧ ∀ v, G.degree v = d v := by
  constructor
  · rintro ⟨G, htri, hG⟩
    classical
    refine ⟨G, inferInstance, htri, fun v ↦ ?_⟩
    rw [← G.ncard_neighborSet v, hG v]
  · rintro ⟨G, _, htri, hG⟩
    refine ⟨G, htri, fun v ↦ ?_⟩
    rw [G.ncard_neighborSet v, hG v]

/-- Every triangular graphical degree sequence is graphical. -/
theorem IsTriangularGraphical.isGraphical {V : Type*} {d : V → ℕ}
    (hd : IsTriangularGraphical d) : IsGraphical d := by
  rcases hd with ⟨G, _, hG⟩
  exact ⟨G, hG⟩

/-- Triangular graphicality is invariant under relabeling vertices by an equivalence. -/
@[simp, grind =]
theorem isTriangularGraphical_comp_equiv {V W : Type*} (e : V ≃ W) (d : W → ℕ) :
    IsTriangularGraphical (d ∘ e) ↔ IsTriangularGraphical d := by
  constructor
  · rintro ⟨G, htri, hG⟩
    refine ⟨G.map e.toEmbedding, (isTriangular_map_equiv G e).mpr htri, fun w ↦ ?_⟩
    have hset : (G.map e.toEmbedding).neighborSet w = e '' G.neighborSet (e.symm w) := by
      ext u
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj, Equiv.toEmbedding_apply,
        Set.mem_image]
      exact ⟨fun ⟨a, b, hab, haw, hbu⟩ ↦ ⟨b, by simpa [← haw] using hab, hbu⟩,
        fun ⟨b, hwb, hbu⟩ ↦ ⟨e.symm w, b, hwb, e.apply_symm_apply w, hbu⟩⟩
    rw [hset, Set.ncard_image_of_injective _ e.injective, hG (e.symm w)]
    simp
  · rintro ⟨G, htri, hG⟩
    refine ⟨G.comap e, (Iso.comap e G).isTriangular_iff.mpr htri, fun v ↦ ?_⟩
    have hset : (G.comap e).neighborSet v = e.symm '' G.neighborSet (e v) := by
      ext u
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Set.mem_image]
      exact ⟨fun h ↦ ⟨e u, h, e.symm_apply_apply u⟩,
        fun ⟨w, hvw, hwu⟩ ↦ by simpa [← hwu] using hvw⟩
    rw [hset, Set.ncard_image_of_injective _ e.symm.injective, hG (e v)]
    rfl

end Triangular

/-! ### Biregular sequences and the Egan–Nikolayevsky conjecture -/

section EganNikolayevsky

/-- The two-block degree sequence `(a^p, b^q)` on `Fin (p + q)`, taking value `a` on the first `p`
indices (`i.1 < p`) and `b` on the remaining `q` indices (`p ≤ i.1`). -/
def biregularSeq (a b p q : ℕ) (i : Fin (p + q)) : ℕ :=
  if i.1 < p then a else b

/-- Definitional unfolding of `SimpleGraph.biregularSeq`. -/
theorem biregularSeq_def (a b p q : ℕ) (i : Fin (p + q)) :
    biregularSeq a b p q i = if i.1 < p then a else b := by
  rfl

/-- Evaluation of `SimpleGraph.biregularSeq` on the first `p` indices. -/
@[simp, grind =]
theorem biregularSeq_of_lt {a b p q : ℕ} {i : Fin (p + q)} (hi : i.1 < p) :
    biregularSeq a b p q i = a := by
  simp [biregularSeq, hi]

/-- Evaluation of `SimpleGraph.biregularSeq` on the trailing `q` indices. -/
@[simp, grind =]
theorem biregularSeq_of_le {a b p q : ℕ} {i : Fin (p + q)} (hi : p ≤ i.1) :
    biregularSeq a b p q i = b := by
  simp [biregularSeq, not_lt.mpr hi]

/-- When `b ≤ a`, the sequence `biregularSeq a b p q` is antitone. -/
theorem antitone_biregularSeq {a b p q : ℕ} (hba : b ≤ a) :
    Antitone (biregularSeq a b p q) := by
  intro i j hij
  rw [biregularSeq_def, biregularSeq_def]
  split_ifs with hj hi
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hj) hi
  · exact hba
  · exact le_rfl

/-- Every entry of `biregularSeq a b p q` is bounded below by any common lower bound of `a` and
`b`. -/
theorem le_biregularSeq {c a b p q : ℕ} (ha : c ≤ a) (hb : c ≤ b) (i : Fin (p + q)) :
    c ≤ biregularSeq a b p q i := by
  rw [biregularSeq_def]
  split_ifs
  · exact ha
  · exact hb

/-- **Egan–Nikolayevsky Conjecture** (Egan and Nikolayevsky 2023): every antitone sequence
`d : Fin n → ℕ` with `n ≥ 3`, all terms at least `4`, and satisfying the Erdős–Gallai criterion
is the degree sequence of a triangular simple graph. -/
def EganNikolayevskyConjecture : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ), 3 ≤ n → Antitone d → (∀ i, 4 ≤ d i) →
    IsErdosGallai d → IsTriangularGraphical d

/-- Definitional unfolding of `SimpleGraph.EganNikolayevskyConjecture`. -/
theorem eganNikolayevskyConjecture_def :
    EganNikolayevskyConjecture ↔
      ∀ (n : ℕ) (d : Fin n → ℕ), 3 ≤ n → Antitone d → (∀ i, 4 ≤ d i) →
        IsErdosGallai d → IsTriangularGraphical d := by
  rfl

/-- By the Erdős–Gallai theorem, the Egan–Nikolayevsky conjecture is equivalent to asserting
that every antitone graphical degree sequence on `Fin n` (`n ≥ 3`) with minimum entry at least
`4` is triangular graphical. -/
theorem eganNikolayevskyConjecture_iff_isGraphical :
    EganNikolayevskyConjecture ↔
      ∀ (n : ℕ) (d : Fin n → ℕ), 3 ≤ n → Antitone d → (∀ i, 4 ≤ d i) →
        IsGraphical d → IsTriangularGraphical d := by
  constructor
  · intro h n d hn hd h4 hgraph
    exact h n d hn hd h4 ((isErdosGallai_iff_isGraphical hd).mpr hgraph)
  · intro h n d hn hd h4 hEG
    exact h n d hn hd h4 ((isErdosGallai_iff_isGraphical hd).mp hEG)

/-- **Egan–Nikolayevsky biregular triangular-realization hypothesis** (Egan and Nikolayevsky 2023,
unrefereed preprint): every graphical degree sequence of the form `(a^p, b^q)` with `a > b ≥ 4`
and `q > 0` is realized by a triangular simple graph. -/
def EganNikolayevskyBiregularHypothesis : Prop :=
  ∀ ⦃a b p q : ℕ⦄, 4 ≤ b → b < a → 0 < q →
    IsGraphical (biregularSeq a b p q) → IsTriangularGraphical (biregularSeq a b p q)

/-- Definitional unfolding of `SimpleGraph.EganNikolayevskyBiregularHypothesis`. -/
theorem eganNikolayevskyBiregularHypothesis_def :
    EganNikolayevskyBiregularHypothesis =
      ∀ ⦃a b p q : ℕ⦄, 4 ≤ b → b < a → 0 < q →
        IsGraphical (biregularSeq a b p q) → IsTriangularGraphical (biregularSeq a b p q) := by
  rfl

/-- Logical characterization of `SimpleGraph.EganNikolayevskyBiregularHypothesis`. -/
@[simp]
theorem eganNikolayevskyBiregularHypothesis_iff :
    EganNikolayevskyBiregularHypothesis ↔
      ∀ ⦃a b p q : ℕ⦄, 4 ≤ b → b < a → 0 < q →
        IsGraphical (biregularSeq a b p q) → IsTriangularGraphical (biregularSeq a b p q) := by
  rfl

/-- The Egan–Nikolayevsky conjecture implies its two-valued special case
`EganNikolayevskyBiregularHypothesis`. -/
theorem EganNikolayevskyConjecture.biregularHypothesis
    (hconj : EganNikolayevskyConjecture) : EganNikolayevskyBiregularHypothesis := by
  intro a b p q hb hba hq hgraph
  have hlt : biregularSeq a b p q ⟨p, by omega⟩ < Fintype.card (Fin (p + q)) :=
    hgraph.lt_card ⟨p, by omega⟩
  rw [biregularSeq_of_le le_rfl, Fintype.card_fin] at hlt
  exact (eganNikolayevskyConjecture_iff_isGraphical.mp hconj) (p + q) (biregularSeq a b p q)
    (by omega) (antitone_biregularSeq hba.le)
    (le_biregularSeq (by omega) hb) hgraph

private lemma card_filter_lt_fin {n k : ℕ} (hkn : k ≤ n) :
    #(Finset.univ.filter fun j : Fin n ↦ j.val < k) = k := by
  have heq :
      (Finset.univ.filter fun j : Fin n ↦ j.val < k) =
        (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hkn) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private def splitBiregularGraph (b q : ℕ) : SimpleGraph (Fin (b + q)) where
  Adj i j := i ≠ j ∧ (i.1 < b ∨ j.1 < b)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unconditional split-graph special case of `EganNikolayevskyBiregularHypothesis`: for every
`b ≥ 4` and `q ≥ 1`, the sequence `((b + q - 1)^b, b^q)` is realized by the triangular complete
split graph on `Fin (b + q)`. -/
theorem isTriangularGraphical_biregularSeq_split {b q : ℕ} (hb : 4 ≤ b) (hq : 1 ≤ q) :
    IsTriangularGraphical (biregularSeq (b + q - 1) b b q) := by
  classical
  rw [isTriangularGraphical_iff_exists_degree]
  refine ⟨splitBiregularGraph b q, inferInstance, ?_, fun i ↦ ?_⟩
  · intro u v huv
    rcases huv with ⟨huv_ne, _⟩
    have huv_val : u.1 ≠ v.1 := Fin.val_ne_of_ne huv_ne
    by_cases h0 : u.1 ≠ 0 ∧ v.1 ≠ 0
    · refine ⟨⟨0, by omega⟩, ⟨fun h ↦ h0.1 (congrArg Fin.val h), Or.inr (by dsimp; omega)⟩,
        ⟨fun h ↦ h0.2 (congrArg Fin.val h), Or.inr (by dsimp; omega)⟩⟩
    · by_cases h1 : u.1 ≠ 1 ∧ v.1 ≠ 1
      · refine ⟨⟨1, by omega⟩, ⟨fun h ↦ h1.1 (congrArg Fin.val h), Or.inr (by dsimp; omega)⟩,
          ⟨fun h ↦ h1.2 (congrArg Fin.val h), Or.inr (by dsimp; omega)⟩⟩
      · push Not at h0 h1
        refine ⟨⟨2, by omega⟩, ⟨fun h ↦ ?_, Or.inr (by dsimp; omega)⟩,
          ⟨fun h ↦ ?_, Or.inr (by dsimp; omega)⟩⟩
        · have hu2 : u.1 = 2 := congrArg Fin.val h
          omega
        · have hv2 : v.1 = 2 := congrArg Fin.val h
          omega
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hi : i.1 < b
    · rw [biregularSeq_of_lt hi]
      have hset : (splitBiregularGraph b q).neighborFinset i = Finset.univ.erase i := by
        ext j
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
        simp [splitBiregularGraph, hi, eq_comm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    · rw [biregularSeq_of_le (not_lt.mp hi)]
      have hset :
          (splitBiregularGraph b q).neighborFinset i =
          Finset.univ.filter (fun j : Fin (b + q) ↦ j.1 < b) := by
        ext j
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        simp only [splitBiregularGraph, Finset.mem_univ, true_and, hi, false_or]
        exact ⟨fun h ↦ h.2, fun hj ↦ ⟨fun hij ↦ hi (hij ▸ hj), hj⟩⟩
      rw [hset]
      exact card_filter_lt_fin (by omega)

end EganNikolayevsky

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness for `IsTriangularGraphical`: the constant sequence `(2, 2, 2)` on `Fin 3`
is realized by the triangular complete graph `K_3`. -/
theorem isTriangularGraphical_fin3_const_two :
    IsTriangularGraphical (fun _ : Fin 3 ↦ 2) := by
  classical
  rw [isTriangularGraphical_iff_exists_degree]
  exact ⟨⊤, inferInstance, isTriangular_top_of_three_le (by simp), fun _ ↦ by simp⟩

/-- Negative witness for `IsTriangular`: the complete graph `K_2` on `Fin 2` has an edge with no
common neighbor and is therefore not triangular. -/
theorem not_isTriangular_top_fin2 : ¬ (⊤ : SimpleGraph (Fin 2)).IsTriangular := by
  intro htri
  obtain ⟨w, h0w, h1w⟩ := htri (u := (0 : Fin 2)) (v := (1 : Fin 2)) (by decide)
  fin_cases w
  · exact h0w rfl
  · exact h1w rfl

/-- Positive witness for `IsTriangular`: the complete graph `K_3` on `Fin 3` is triangular. -/
theorem isTriangular_top_fin3 : (⊤ : SimpleGraph (Fin 3)).IsTriangular :=
  isTriangular_top_of_three_le (by simp)

end Witnesses

end SimpleGraph
