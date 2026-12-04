module

public import PaperLib.Combinatorics.SimpleGraph.MinimalSeparator
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Meta.Megatheorem

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Polynomial-Time Complexity of $K_{2,3}$ Induced Minors and Shortest Odd Holes

This module formalizes the canonical decision languages and polynomial-time complexity pillars for
detecting $K_{2,3}$ as an induced minor (Dallard–Dumas–Hilaire–Milanič–Perez–Trotignon, 2024) and
detecting/constructing a shortest odd hole (Chudnovsky–Scott–Seymour, 2021) over `SimpleGraph` and
`Computability.InP` / `Computability.ComputableInPolyTime`, together with base cases (under standard
Lean axioms),
sharpness counterexamples separating induced subgraphs from induced minors and odd holes by parity
and length, and constructive vertex-deletion self-reducibility for finding a shortest odd hole.

## Main declarations

- **Decision languages**: `PaperLib.SimpleGraph.k23InducedMinorLanguage`,
  `PaperLib.SimpleGraph.k23InducedMinorFreeLanguage`, `PaperLib.SimpleGraph.hasOddHoleLanguage`,
  `PaperLib.SimpleGraph.oddHoleLeLanguage`.
- **Base cases (under standard Lean axioms) & sharpness witnesses**:
  `PaperLib.SimpleGraph.not_mem_k23InducedMinorLanguage_of_lt_five`,
  `PaperLib.SimpleGraph.not_mem_k23InducedMinorLanguage_top`,
  `PaperLib.SimpleGraph.k23Fin5Graph`,
  `PaperLib.SimpleGraph.mem_k23InducedMinorLanguage_k23Fin5`,
  `PaperLib.SimpleGraph.subdividedK23Graph`,
  `PaperLib.SimpleGraph.isEmpty_embedding_k23_subdividedK23Graph`,
  `PaperLib.SimpleGraph.mem_k23InducedMinorLanguage_subdividedK23Graph`,
  `PaperLib.SimpleGraph.inP_oddHoleLeSlice_of_lt_five`,
  `PaperLib.SimpleGraph.not_mem_hasOddHoleLanguage_of_colorable_two`,
  `PaperLib.SimpleGraph.not_mem_hasOddHoleLanguage_of_isChordal`,
  `PaperLib.SimpleGraph.mem_hasOddHoleLanguage_iff_oddHoleLeLanguage`,
  `PaperLib.SimpleGraph.mem_oddHoleLeLanguage_cycleGraph_five`,
  `PaperLib.SimpleGraph.not_mem_oddHoleLeLanguage_cycleGraph_five_four`,
  `PaperLib.SimpleGraph.not_mem_hasOddHoleLanguage_cycleGraph_four`,
  `PaperLib.SimpleGraph.mem_oddHoleLeLanguage_cycleGraph_seven`,
  `PaperLib.SimpleGraph.not_mem_oddHoleLeLanguage_cycleGraph_seven_five`.
- **Canonical megatheorems & `@[megatheorem_corollary]` consequences**:
  `PaperLib.SimpleGraph.dallardEtAl_inP_k23InducedMinorLanguage`,
  `PaperLib.SimpleGraph.chudnovskyScottSeymour_inP_oddHoleLeLanguage`,
  `PaperLib.SimpleGraph.inP_k23InducedMinorFreeLanguage`,
  `PaperLib.SimpleGraph.inP_forall_minimalSeparator_indepNum_le_two`,
  `PaperLib.SimpleGraph.inP_hasOddHoleLanguage`,
  `PaperLib.SimpleGraph.exists_computableInPolyTime_findShortestOddHole`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Computability

/-! ### 1. Decision Languages on `FinGraph` -/

section Languages

/-- Decision language of finite simple graphs containing $K_{2,3}$ as an induced minor. -/
@[expose] def k23InducedMinorLanguage : Set FinGraph :=
  {I : FinGraph | IsInducedMinor (completeBipartiteGraph (Fin 2) (Fin 3)) I.2}

lemma k23InducedMinorLanguage_def :
    k23InducedMinorLanguage =
      {I : FinGraph | IsInducedMinor (completeBipartiteGraph (Fin 2) (Fin 3)) I.2} := rfl

@[simp, grind =]
theorem mem_k23InducedMinorLanguage_iff {I : FinGraph} :
    I ∈ k23InducedMinorLanguage ↔
      IsInducedMinor (completeBipartiteGraph (Fin 2) (Fin 3)) I.2 := Iff.rfl

/-- Decision language of finite simple graphs that are $K_{2,3}$-induced-minor-free. -/
@[expose] def k23InducedMinorFreeLanguage : Set FinGraph :=
  {I : FinGraph | I.2.IsInducedMinorFree (completeBipartiteGraph (Fin 2) (Fin 3))}

lemma k23InducedMinorFreeLanguage_def :
    k23InducedMinorFreeLanguage =
      {I : FinGraph | I.2.IsInducedMinorFree (completeBipartiteGraph (Fin 2) (Fin 3))} := rfl

@[simp, grind =]
theorem mem_k23InducedMinorFreeLanguage_iff {I : FinGraph} :
    I ∈ k23InducedMinorFreeLanguage ↔
      I.2.IsInducedMinorFree (completeBipartiteGraph (Fin 2) (Fin 3)) := Iff.rfl

/-- `k23InducedMinorFreeLanguage` is the set-theoretic complement of `k23InducedMinorLanguage`. -/
theorem k23InducedMinorFreeLanguage_eq_compl :
    k23InducedMinorFreeLanguage = k23InducedMinorLanguageᶜ := by
  ext I; simp

/-- Decision language of finite simple graphs containing an odd hole
(`PaperLib.SimpleGraph.HasOddHole`). -/
@[expose] def hasOddHoleLanguage : Set FinGraph := {I : FinGraph | HasOddHole I.2}

lemma hasOddHoleLanguage_def : hasOddHoleLanguage = {I : FinGraph | HasOddHole I.2} := rfl

@[simp, grind =]
theorem mem_hasOddHoleLanguage_iff {I : FinGraph} :
    I ∈ hasOddHoleLanguage ↔ HasOddHole I.2 := Iff.rfl

/-- Decision language of pairs `(I, k) : FinGraph × ℕ` such that `I.2` contains an odd hole of
length at most `k`. -/
@[expose] def oddHoleLeLanguage : Set (FinGraph × ℕ) :=
  {p : FinGraph × ℕ | ∃ m ≤ p.2, Odd m ∧ 5 ≤ m ∧ Nonempty (cycleGraph m ↪g p.1.2)}

lemma oddHoleLeLanguage_def :
    oddHoleLeLanguage =
      {p : FinGraph × ℕ | ∃ m ≤ p.2, Odd m ∧ 5 ≤ m ∧ Nonempty (cycleGraph m ↪g p.1.2)} := rfl

@[grind =]
theorem mem_oddHoleLeLanguage_iff {p : FinGraph × ℕ} :
    p ∈ oddHoleLeLanguage ↔
      ∃ m ≤ p.2, Odd m ∧ 5 ≤ m ∧ Nonempty (cycleGraph m ↪g p.1.2) := Iff.rfl

/-- Canonical encoding of `FinGraph × ℕ` pairing `encodeFinGraph` with `unaryUnit`. -/
noncomputable abbrev encodeFinGraphNat : FinGraph × ℕ → List (Bool ⊕ Unit) :=
  encodeProdList encodeFinGraph unaryUnit

end Languages

/-! ### 2. Base Cases and Hypothesis-Sharpness Witnesses (under standard Lean axioms) -/

section BaseCasesAndSharpness

/-- Base case (under standard Lean axioms): no graph on fewer than `5` vertices contains $K_{2,3}$
  as an induced
minor. -/
theorem not_mem_k23InducedMinorLanguage_of_lt_five {I : FinGraph} (h : I.1 < 5) :
    I ∉ k23InducedMinorLanguage := by
  intro him
  have hle := him.isMinor.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hle
  omega

/-- Base case (under standard Lean axioms): for every `n : ℕ`, the complete graph `⊤` on `Fin n` is
$K_{2,3}$-induced-minor-free (and hence outside `k23InducedMinorLanguage`). -/
theorem not_mem_k23InducedMinorLanguage_top (n : ℕ) :
    (⟨n, ⊤⟩ : FinGraph) ∉ k23InducedMinorLanguage := by
  rw [mem_k23InducedMinorLanguage_iff, ← isInducedMinorFree_iff]
  exact forall_isMinimalSeparator_indepNum_le_two_iff_isInducedMinorFree_k23.mp
    fun S ⟨u, v, hmin⟩ ↦ (hmin.1.not_adj ((top_adj u v).mpr hmin.1.ne)).elim

/-- Concrete realization of $K_{2,3}$ on `Fin 5` via `finSumFinEquiv`. -/
@[expose] def k23Fin5Graph : SimpleGraph (Fin 5) :=
  (completeBipartiteGraph (Fin 2) (Fin 3)).comap (finSumFinEquiv (m := 2) (n := 3)).symm

private def isoK23Fin5Graph : completeBipartiteGraph (Fin 2) (Fin 3) ≃g k23Fin5Graph where
  toEquiv := finSumFinEquiv (m := 2) (n := 3)
  map_rel_iff' := by simp [k23Fin5Graph]

/-- Positive witness: `⟨5, k23Fin5Graph⟩` belongs to `k23InducedMinorLanguage`. -/
theorem mem_k23InducedMinorLanguage_k23Fin5 :
    (⟨5, k23Fin5Graph⟩ : FinGraph) ∈ k23InducedMinorLanguage :=
  isoK23Fin5Graph.isInducedMinor_congr_right.mp (IsInducedMinor.refl _)

/-- The $6$-vertex $1$-edge subdivision of $K_{2,3}$: vertices `0, 1` are joined by two paths of
length `2` (`0 - 3 - 1`, `0 - 4 - 1`) and one path of length `3` (`0 - 2 - 5 - 1`). -/
@[expose] def subdividedK23Graph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.1 = 0 ∧ (v.1 = 2 ∨ v.1 = 3 ∨ v.1 = 4)) ∨
    (v.1 = 0 ∧ (u.1 = 2 ∨ u.1 = 3 ∨ u.1 = 4)) ∨
    (u.1 = 1 ∧ (v.1 = 3 ∨ v.1 = 4 ∨ v.1 = 5)) ∨
    (v.1 = 1 ∧ (u.1 = 3 ∨ u.1 = 4 ∨ u.1 = 5)) ∨
    (u.1 = 2 ∧ v.1 = 5) ∨ (v.1 = 2 ∧ u.1 = 5)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

@[simp, grind =]
lemma subdividedK23Graph_adj_iff (u v : Fin 6) :
    subdividedK23Graph.Adj u v ↔
      (u.1 = 0 ∧ (v.1 = 2 ∨ v.1 = 3 ∨ v.1 = 4)) ∨
      (v.1 = 0 ∧ (u.1 = 2 ∨ u.1 = 3 ∨ u.1 = 4)) ∨
      (u.1 = 1 ∧ (v.1 = 3 ∨ v.1 = 4 ∨ v.1 = 5)) ∨
      (v.1 = 1 ∧ (u.1 = 3 ∨ u.1 = 4 ∨ u.1 = 5)) ∨
      (u.1 = 2 ∧ v.1 = 5) ∨ (v.1 = 2 ∧ u.1 = 5) := Iff.rfl

private instance : DecidableRel subdividedK23Graph.Adj := fun u v ↦
  decidable_of_iff' _ (subdividedK23Graph_adj_iff u v)

/-- Sharpness witness: `subdividedK23Graph` contains NO induced subgraph isomorphic to $K_{2,3}$
(since any two distinct vertices share at most `2` common neighbors). -/
theorem isEmpty_embedding_k23_subdividedK23Graph :
    IsEmpty (completeBipartiteGraph (Fin 2) (Fin 3) ↪g subdividedK23Graph) := by
  refine ⟨fun f ↦ ?_⟩
  let a0 := f (.inl 0); let a1 := f (.inl 1)
  have ha01 : a0 ≠ a1 := f.injective.ne (by decide)
  let N : Finset (Fin 6) :=
    Finset.univ.filter fun y ↦ subdividedK23Graph.Adj a0 y ∧ subdividedK23Graph.Adj a1 y
  have hle : N.card ≤ 2 := by
    dsimp only [N]; revert ha01; generalize a0 = x0, a1 = x1
    intro hne; fin_cases x0 <;> fin_cases x1 <;> first | exact (hne rfl).elim | decide
  let S : Finset (Fin 6) :=
    Finset.univ.map ⟨fun j : Fin 3 ↦ f (.inr j), fun _ _ h ↦ Sum.inr.inj (f.injective h)⟩
  have hsub : S ⊆ N := by
    intro y hy; simp only [S, Finset.mem_map, Finset.mem_univ, true_and] at hy
    obtain ⟨j, rfl⟩ := hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      f.map_adj_iff.mpr (by simp), f.map_adj_iff.mpr (by simp)⟩
  have hcard : S.card = 3 := by simp [S]
  have := (Finset.card_le_card hsub).trans hle
  omega

/-- Sharpness witness: despite being $K_{2,3}$-induced-subgraph-free, `subdividedK23Graph` contains
$K_{2,3}$ as an induced minor (contracting the branch `{2, 5}`). -/
theorem mem_k23InducedMinorLanguage_subdividedK23Graph :
    (⟨6, subdividedK23Graph⟩ : FinGraph) ∈ k23InducedMinorLanguage := by
  rw [mem_k23InducedMinorLanguage_iff]
  dsimp only
  let B : Fin 2 ⊕ Fin 3 → Set (Fin 6)
    | .inl 0 => {0} | .inl 1 => {1}
    | .inr 0 => {2, 5} | .inr 1 => {3} | .inr 2 => {4}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · rintro (i | j) <;> [fin_cases i; fin_cases j] <;> simp [B]
  · rintro (i | j)
    · fin_cases i
      · exact @Connected.mk _ _ Preconnected.of_subsingleton ⟨⟨0, by simp [B]⟩⟩
      · exact @Connected.mk _ _ Preconnected.of_subsingleton ⟨⟨1, by simp [B]⟩⟩
    · fin_cases j
      · rw [connected_iff]
        refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨2, by simp [B]⟩⟩⟩
        have hadj : (subdividedK23Graph.induce (B (.inr 0))).Adj
            ⟨2, by simp [B]⟩ ⟨5, by simp [B]⟩ := by decide
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact .refl _ | exact hadj.reachable | exact hadj.symm.reachable
      · exact @Connected.mk _ _ Preconnected.of_subsingleton ⟨⟨3, by simp [B]⟩⟩
      · exact @Connected.mk _ _ Preconnected.of_subsingleton ⟨⟨4, by simp [B]⟩⟩
  · rintro (i | j) (k | l) hne <;>
      (try fin_cases i) <;> (try fin_cases j) <;> (try fin_cases k) <;> (try fin_cases l) <;>
      simp_all [B, Set.disjoint_left]
  · rintro (i | j) (k | l) hne
    · fin_cases i <;> fin_cases k <;>
        first | exact (hne rfl).elim |
          (refine ⟨fun h ↦ by simp at h, fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_⟩;
           simp only [B, Set.mem_singleton_iff] at hx hy; subst hx; subst hy;
           exact ((by decide : ¬ subdividedK23Graph.Adj _ _) hxy).elim)
    · fin_cases i <;> fin_cases l
      · exact ⟨fun _ ↦ ⟨0, by simp [B], 2, by simp [B], by decide⟩, fun _ ↦ by simp⟩
      · exact ⟨fun _ ↦ ⟨0, by simp [B], 3, by simp [B], by decide⟩, fun _ ↦ by simp⟩
      · exact ⟨fun _ ↦ ⟨0, by simp [B], 4, by simp [B], by decide⟩, fun _ ↦ by simp⟩
      · exact ⟨fun _ ↦ ⟨1, by simp [B], 5, by simp [B], by decide⟩, fun _ ↦ by simp⟩
      · exact ⟨fun _ ↦ ⟨1, by simp [B], 3, by simp [B], by decide⟩, fun _ ↦ by simp⟩
      · exact ⟨fun _ ↦ ⟨1, by simp [B], 4, by simp [B], by decide⟩, fun _ ↦ by simp⟩
    · fin_cases j <;> fin_cases k
      · exact ⟨fun _ ↦ ⟨2, by simp [B], 0, by simp [B], by decide⟩, fun _ ↦ by simp⟩
      · exact ⟨fun _ ↦ ⟨5, by simp [B], 1, by simp [B], by decide⟩, fun _ ↦ by simp⟩
      · exact ⟨fun _ ↦ ⟨3, by simp [B], 0, by simp [B], by decide⟩, fun _ ↦ by simp⟩
      · exact ⟨fun _ ↦ ⟨3, by simp [B], 1, by simp [B], by decide⟩, fun _ ↦ by simp⟩
      · exact ⟨fun _ ↦ ⟨4, by simp [B], 0, by simp [B], by decide⟩, fun _ ↦ by simp⟩
      · exact ⟨fun _ ↦ ⟨4, by simp [B], 1, by simp [B], by decide⟩, fun _ ↦ by simp⟩
    · refine ⟨fun h ↦ by simp at h, fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_⟩
      fin_cases j <;> fin_cases l <;>
        first | exact (hne rfl).elim |
          (simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy;
           rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
             exact ((by decide : ¬ subdividedK23Graph.Adj _ _) hxy).elim)

/-- Base case (under standard Lean axioms): for every `k < 5`, the slice `{I : FinGraph | (I, k) ∈
  oddHoleLeLanguage}`
is empty and belongs to `Computability.InP encodeFinGraph`. -/
theorem inP_oddHoleLeSlice_of_lt_five {k : ℕ} (hk : k < 5) :
    InP encodeFinGraph {I : FinGraph | (I, k) ∈ oddHoleLeLanguage} := by
  have hemp : {I : FinGraph | (I, k) ∈ oddHoleLeLanguage} = {I : FinGraph | false = true} := by
    ext I; simp only [Set.mem_ofPred_eq, mem_oddHoleLeLanguage_iff, Bool.false_eq_true, iff_false,
      not_exists, not_and]; intro m hm _ h5 _; omega
  rw [hemp]
  exact InP.of_bool_computableInPolyTime _
    (computableInPolyTime_const encodeFinGraph encodeBool false)

/-- Base case (under standard Lean axioms): every `2`-colorable (bipartite) finite graph contains no
  odd hole. -/
theorem not_mem_hasOddHoleLanguage_of_colorable_two {I : FinGraph} (h : I.2.Colorable 2) :
    I ∉ hasOddHoleLanguage :=
  (Colorable.isBerge_of_two h).not_hasOddHole

/-- Base case (under standard Lean axioms): every chordal finite graph contains no odd hole. -/
theorem not_mem_hasOddHoleLanguage_of_isChordal {I : FinGraph} (h : I.2.IsChordal) :
    I ∉ hasOddHoleLanguage :=
  (IsChordal.isBerge h).not_hasOddHole

/-- An odd hole in `I : FinGraph` has length at most `I.1`, so `I ∈ hasOddHoleLanguage` if and only
if `(I, I.1) ∈ oddHoleLeLanguage`. -/
theorem mem_hasOddHoleLanguage_iff_oddHoleLeLanguage (I : FinGraph) :
    I ∈ hasOddHoleLanguage ↔ (I, I.1) ∈ oddHoleLeLanguage := by
  simp only [mem_hasOddHoleLanguage_iff, hasOddHole_iff, mem_oddHoleLeLanguage_iff]
  refine ⟨fun ⟨m, hodd, h5, ⟨f⟩⟩ ↦ ⟨m, ?_, hodd, h5, ⟨f⟩⟩,
    fun ⟨m, _, hodd, h5, hemb⟩ ↦ ⟨m, hodd, h5, hemb⟩⟩
  simpa using Fintype.card_le_of_injective f f.injective

/-- Positive witness: `(⟨5, cycleGraph 5⟩, 5)` belongs to `oddHoleLeLanguage`. -/
theorem mem_oddHoleLeLanguage_cycleGraph_five :
    (⟨5, cycleGraph 5⟩, 5) ∈ oddHoleLeLanguage :=
  ⟨5, le_rfl, by decide, by decide, ⟨Embedding.refl⟩⟩

/-- Length-bound sharpness: `(⟨5, cycleGraph 5⟩, 4)` does not belong to `oddHoleLeLanguage`. -/
theorem not_mem_oddHoleLeLanguage_cycleGraph_five_four :
    (⟨5, cycleGraph 5⟩, 4) ∉ oddHoleLeLanguage := by
  rintro ⟨m, hm4, _, h5, _⟩; omega

/-- Parity sharpness: `cycleGraph 4` contains no odd hole
(`⟨4, cycleGraph 4⟩ ∉ hasOddHoleLanguage`). -/
theorem not_mem_hasOddHoleLanguage_cycleGraph_four :
    (⟨4, cycleGraph 4⟩ : FinGraph) ∉ hasOddHoleLanguage := by
  rw [mem_hasOddHoleLanguage_iff_oddHoleLeLanguage]
  rintro ⟨m, hm4, _, h5, _⟩; dsimp at hm4; omega

/-- Positive witness: `(⟨7, cycleGraph 7⟩, 7)` belongs to `oddHoleLeLanguage`. -/
theorem mem_oddHoleLeLanguage_cycleGraph_seven :
    (⟨7, cycleGraph 7⟩, 7) ∈ oddHoleLeLanguage :=
  ⟨7, le_rfl, by decide, by decide, ⟨Embedding.refl⟩⟩

/-- Exact length sharpness on `cycleGraph 7`: `(⟨7, cycleGraph 7⟩, 5)` does not belong to
`oddHoleLeLanguage`. -/
theorem not_mem_oddHoleLeLanguage_cycleGraph_seven_five :
    (⟨7, cycleGraph 7⟩, 5) ∉ oddHoleLeLanguage := by
  rintro ⟨m, hm5, _, h5, ⟨f⟩⟩
  obtain rfl : m = 5 := by omega
  have hno : ((List.finRange 7).all fun v0 ↦ (List.finRange 7).all fun v1 ↦
      !decide ((cycleGraph 7).Adj v0 v1) || (List.finRange 7).all fun v2 ↦
      !decide ((cycleGraph 7).Adj v1 v2 && v0 ≠ v2) || (List.finRange 7).all fun v3 ↦
      !decide ((cycleGraph 7).Adj v2 v3 && v1 ≠ v3) || (List.finRange 7).all fun v4 ↦
      !decide ((cycleGraph 7).Adj v3 v4 && (cycleGraph 7).Adj v4 v0)) = true := by decide
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq, not_and]
    at hno
  rcases hno (f 0) (f 1) with h01 | h1
  · exact h01 (f.map_adj_iff.mpr (by decide))
  rcases h1 (f 2) with h12 | h2
  · exact h12 (f.map_adj_iff.mpr (by decide)) (f.injective.ne (by decide))
  rcases h2 (f 3) with h23 | h3
  · exact h23 (f.map_adj_iff.mpr (by decide)) (f.injective.ne (by decide))
  exact h3 (f 4) (f.map_adj_iff.mpr (by decide)) (f.map_adj_iff.mpr (by decide))

end BaseCasesAndSharpness

/-! ### 3. Polynomial-Time `FinGraph` Mask Restriction and Vertex-Deletion Self-Reducibility -/

section SelfReducibility

private lemma p_fst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma p_snd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma p_getD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {i : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (i x) false) :=
  (hf.prodMk hi).comp computableInPolyTime_list_getD

private lemma computableInPolyTime_encodeFinGraph_id :
    ComputableInPolyTime encodeFinGraph (id : List Bool → List Bool) encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_finGraph_card :
    ComputableInPolyTime encodeFinGraph unaryUnit (fun I : FinGraph ↦ I.1) :=
  ((computableInPolyTime_length encodeFinGraph).comp computableInPolyTime_isqrt_unary).of_eq
    fun I ↦ by dsimp only [Function.comp_apply]; rw [length_encodeFinGraph, Nat.sqrt_eq]

private noncomputable def finGraphAdjBit (I : FinGraph) (i j : ℕ) : Bool :=
  (encodeFinGraph I).getD (i * I.1 + j) false

private lemma finGraphAdjBit_eq_true_iff (I : FinGraph) (i j : Fin I.1) :
    finGraphAdjBit I i.1 j.1 = true ↔ I.2.Adj i j := by
  classical
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.1]'(by rw [List.length_flatMap, List.map_congr_left
        (fun a _ ↦ hlen a), List.map_const', List.sum_replicate, smul_eq_mul]; nlinarith [j.2]) =
        (f (L[k]'hk))[j.1]'(by rw [hlen]; exact j.2) := fun L ↦ by
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        simp only [show (k + 1) * I.1 + j.1 - (f a).length = k * I.1 + j.1 by
          rw [hlen, Nat.add_one_mul]; omega]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  have hidx : i.1 * I.1 + j.1 < (encodeFinGraph I).length := by
    rw [length_encodeFinGraph]; nlinarith [i.2, j.2]
  have hval : (encodeFinGraph I)[i.1 * I.1 + j.1]'hidx = decide (I.2.Adj i j) := by
    have h0 := haux (List.finRange I.1) i.1 (by simp)
    simp only [encodeFinGraph_def, f, List.getElem_map, List.getElem_finRange] at h0 ⊢
    simpa using h0
  rw [finGraphAdjBit, List.getD_eq_getElem _ _ hidx, hval, decide_eq_true_eq]

private lemma computableInPolyTime_finGraph_adjBit :
    ComputableInPolyTime
      (encodeProdList encodeFinGraph (encodeProdList unaryUnit unaryUnit)) encodeBool
      (fun p ↦ finGraphAdjBit p.1 p.2.1 p.2.2) :=
  p_getD (p_fst.comp computableInPolyTime_encodeFinGraph_id)
    (((((p_snd.comp p_fst).prodMk (p_fst.comp computableInPolyTime_finGraph_card)).comp
      computableInPolyTime_mul_unary).prodMk (p_snd.comp p_snd)).comp
        computableInPolyTime_add_unary)

private lemma of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

/-- Simple graph on `Fin I.1` keeping only edges of `I.2` whose endpoints both satisfy
`M.getD · false`, making all vertices outside `M` isolated. -/
@[expose]
def restrictEdgesToMaskSimpleGraph (I : FinGraph) (M : List Bool) : SimpleGraph (Fin I.1) where
  Adj u v := M.getD u.1 false = true ∧ M.getD v.1 false = true ∧ I.2.Adj u v
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ I.2.loopless.irrefl _ hadj⟩

/-- `FinGraph` on `Fin I.1` keeping only edges of `I.2` whose endpoints both satisfy
`M.getD · false`, making all vertices outside `M` isolated. -/
abbrev restrictEdgesToMask (I : FinGraph) (M : List Bool) : FinGraph :=
  ⟨I.1, restrictEdgesToMaskSimpleGraph I M⟩

@[simp]
lemma restrictEdgesToMask_fst (I : FinGraph) (M : List Bool) :
    (restrictEdgesToMask I M).1 = I.1 := rfl

lemma restrictEdgesToMask_adj_iff (I : FinGraph) (M : List Bool) (u v : Fin I.1) :
    (restrictEdgesToMask I M).2.Adj u v ↔
      M.getD u.1 false = true ∧ M.getD v.1 false = true ∧ I.2.Adj u v := Iff.rfl

private lemma computableInPolyTime_restrictEdgesToMask :
    ComputableInPolyTime (encodeProdList encodeFinGraph (id : List Bool → List Bool))
      encodeFinGraph (fun p ↦ restrictEdgesToMask p.1 p.2) := by
  let e0 := encodeProdList encodeFinGraph (id : List Bool → List Bool)
  let e1 := encodeProdList e0 unaryUnit
  let e2 := encodeProdList e1 unaryUnit
  have hn : ComputableInPolyTime e0 unaryUnit (fun p ↦ p.1.1) :=
    p_fst.comp computableInPolyTime_finGraph_card
  have hM2 : ComputableInPolyTime e2 (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    (p_fst.comp p_fst).comp p_snd
  have hBit : ComputableInPolyTime e2 encodeBool
      (fun r ↦ r.1.1.2.getD r.1.2 false && r.1.1.2.getD r.2 false &&
        finGraphAdjBit r.1.1.1 r.1.2 r.2) :=
    ((p_getD hM2 (p_fst.comp p_snd)).and (p_getD hM2 p_snd)).and
      (((((p_fst.comp p_fst).comp p_fst).prodMk ((p_fst.comp p_snd).prodMk p_snd)).comp
        computableInPolyTime_finGraph_adjBit))
  have hBuild : ComputableInPolyTime e0 (id : List Bool → List Bool)
      (fun p ↦ (List.range p.1.1).flatMap fun i ↦ (List.range p.1.1).map fun j ↦
        p.2.getD i false && p.2.getD j false && finGraphAdjBit p.1 i j) :=
    hn.build_flatMap_bool ((p_fst.comp hn).build_bool_list hBit)
  refine of_encode_eq (hBuild.of_eq fun ⟨⟨n, G⟩, M⟩ ↦ ?_)
  have hfr : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  dsimp only
  symm
  rw [encodeFinGraph_def, hfr, List.flatMap_map]
  refine congrArg List.flatten (List.map_congr_left fun i _ ↦ ?_)
  change (List.finRange n).map _ = ((List.finRange n).map Fin.val).map _
  rw [List.map_map]; refine List.map_congr_left fun j _ ↦ Bool.eq_iff_iff.mpr ?_
  dsimp only [Function.comp_apply]
  have hdec : @decide ((restrictEdgesToMask ⟨n, G⟩ M).2.Adj i j)
      (Classical.decRel _ i j) = true ↔ (restrictEdgesToMask ⟨n, G⟩ M).2.Adj i j :=
    @decide_eq_true_iff _ (Classical.decRel _ i j)
  rw [hdec, restrictEdgesToMask_adj_iff, Bool.and_eq_true, Bool.and_eq_true,
    finGraphAdjBit_eq_true_iff ⟨n, G⟩ i j, and_assoc]

private lemma nonempty_cycleGraph_embedding_restrictEdgesToMask_iff
    {I : FinGraph} {M : List Bool} {m : ℕ} (hm : 5 ≤ m) :
    Nonempty (cycleGraph m ↪g (restrictEdgesToMask I M).2) ↔
      ∃ f : cycleGraph m ↪g I.2, ∀ x : Fin m, M.getD (f x).1 false = true := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨f⟩
    have hfM : ∀ x : Fin m, M.getD (f x).1 false = true := fun x ↦
      ((restrictEdgesToMask_adj_iff I M _ _).mp
        (f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (m := m) (by omega) x))).1
    refine ⟨{ toFun := f, inj' := f.injective, map_rel_iff' := fun {x y} ↦ ?_ }, hfM⟩
    rw [← f.map_adj_iff, restrictEdgesToMask_adj_iff]
    exact ⟨fun hadj ↦ ⟨hfM x, hfM y, hadj⟩, fun h ↦ h.2.2⟩
  · rintro ⟨f, hfM⟩
    refine ⟨{ toFun := f, inj' := f.injective, map_rel_iff' := fun {x y} ↦ ?_ }⟩
    rw [restrictEdgesToMask_adj_iff, ← f.map_adj_iff]
    exact ⟨fun h ↦ h.2.2, fun hadj ↦ ⟨hfM x, hfM y, hadj⟩⟩

private lemma oddHoleLeLanguage_restrictEdgesToMask_mono {I : FinGraph} {M₁ M₂ : List Bool}
    (hsub : ∀ v : Fin I.1, M₁.getD v.1 false = true → M₂.getD v.1 false = true) {l : ℕ}
    (h : (restrictEdgesToMask I M₁, l) ∈ oddHoleLeLanguage) :
    (restrictEdgesToMask I M₂, l) ∈ oddHoleLeLanguage := by
  obtain ⟨m, hml, hodd, h5, hemb⟩ := h
  rw [nonempty_cycleGraph_embedding_restrictEdgesToMask_iff h5] at hemb
  obtain ⟨f, hfM₁⟩ := hemb
  exact ⟨m, hml, hodd, h5,
    (nonempty_cycleGraph_embedding_restrictEdgesToMask_iff h5).mpr
      ⟨f, fun x ↦ hsub (f x) (hfM₁ x)⟩⟩

private lemma count_range_lt_eq' (n l : ℕ) (hln : l ≤ n) :
    ((List.range n).filter (fun k ↦ decide (k < l))).length = l := by
  induction n with
  | zero => simp [show l = 0 by omega]
  | succ n ih =>
    by_cases h : l ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < l) = false by simp; omega]; simpa using ih h
    · obtain rfl : l = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun k hk ↦ by simp only [List.mem_range] at hk; simp [hk],
        List.length_range]

/-- Standard Lean axioms self-reducibility theorem: any polynomial-time decider for
  `oddHoleLeLanguage`
constructively yields a polynomial-time shortest odd-hole finder
`findOddHole : FinGraph → List Bool` via exact threshold counting and greedy vertex deletion. -/
theorem exists_computableInPolyTime_findShortestOddHole_of_inP
    (hP : InP encodeFinGraphNat oddHoleLeLanguage) :
    ∃ findOddHole : FinGraph → List Bool,
      ComputableInPolyTime encodeFinGraph (id : List Bool → List Bool) findOddHole ∧
      (∀ I : FinGraph, (findOddHole I).length = I.1) ∧
      ∀ I : FinGraph,
        (HasOddHole I.2 →
          ∃ (l : ℕ) (f : cycleGraph l ↪g I.2), Odd l ∧ 5 ≤ l ∧
            (∀ v : Fin I.1, v ∈ Set.range f ↔ (findOddHole I).getD v.1 false = true) ∧
            ∀ m, Odd m → 5 ≤ m → Nonempty (cycleGraph m ↪g I.2) → l ≤ m) ∧
        (¬ HasOddHole I.2 → findOddHole I = List.replicate I.1 false) := by
  classical
  obtain ⟨d, hd_spec, hd_poly⟩ := inP_iff.mp hP
  let bestLen : FinGraph → ℕ := fun I ↦
    ((List.range I.1).filter fun k ↦ !d (I, k)).length
  let step : ((FinGraph × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let M' := q.2.set q.1.2 false
    if d (restrictEdgesToMask q.1.1.1 M', q.1.1.2) then M' else q.2
  let prune : FinGraph × ℕ → List Bool := fun p ↦
    iterUnary step (fun p ↦ List.replicate p.1.1 true) p p.1.1
  let findOddHole : FinGraph → List Bool := fun I ↦
    if d (I, I.1) then prune (I, bestLen I) else List.replicate I.1 false
  have hbest_poly : ComputableInPolyTime encodeFinGraph unaryUnit bestLen :=
    computableInPolyTime_finGraph_card.count_lt hd_poly.not
  have hprune_len : ∀ (p : FinGraph × ℕ) (t : ℕ),
      (iterUnary step (fun p ↦ List.replicate p.1.1 true) p t).length = p.1.1 := fun p t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [iterUnary_succ]
      set Mt := iterUnary step (fun p ↦ List.replicate p.1.1 true) p t
      change (if d (restrictEdgesToMask p.1 (Mt.set t false), p.2) then Mt.set t false
        else Mt).length = p.1.1
      split_ifs <;> [exact (List.length_set ..).trans ih; exact ih]
  have hprune_poly : ComputableInPolyTime encodeFinGraphNat (id : List Bool → List Bool) prune := by
    let eSt := encodeProdList (encodeProdList encodeFinGraphNat unaryUnit)
      (id : List Bool → List Bool)
    have hI : ComputableInPolyTime eSt encodeFinGraph (fun q ↦ q.1.1.1) :=
      ((p_fst.comp p_fst).comp p_fst)
    have hl : ComputableInPolyTime eSt unaryUnit (fun q ↦ q.1.1.2) :=
      ((p_fst.comp p_fst).comp p_snd)
    have hk : ComputableInPolyTime eSt unaryUnit (fun q ↦ q.1.2) := p_fst.comp p_snd
    have hM' : ComputableInPolyTime eSt (id : List Bool → List Bool)
        (fun q ↦ q.2.set q.1.2 false) :=
      ((p_snd.prodMk hk).prodMk (computableInPolyTime_const eSt encodeBool false)).comp
        computableInPolyTime_list_set
    have hCond : ComputableInPolyTime eSt encodeBool
        (fun q ↦ d (restrictEdgesToMask q.1.1.1 (q.2.set q.1.2 false), q.1.1.2)) :=
      (((hI.prodMk hM').comp computableInPolyTime_restrictEdgesToMask).prodMk hl).comp hd_poly
    have hInit : ComputableInPolyTime encodeFinGraphNat (id : List Bool → List Bool)
        (fun p ↦ List.replicate p.1.1 true) :=
      ((p_fst.comp computableInPolyTime_finGraph_card).prodMk
        (computableInPolyTime_const _ encodeBool true)).comp computableInPolyTime_list_replicate
    exact (p_fst.comp computableInPolyTime_finGraph_card).iterate_unary hInit
      (ComputableInPolyTime.ite hCond hM' p_snd) Polynomial.X fun ⟨I, l⟩ j _ ↦ by
        rw [hprune_len (I, l) j]
        simp only [Polynomial.eval_X, length_encodeProdList, length_encodeFinGraph,
          length_unaryUnit]
        have := Nat.le_mul_self I.1; omega
  have hfind_poly :
      ComputableInPolyTime encodeFinGraph (id : List Bool → List Bool) findOddHole := by
    have hHas : ComputableInPolyTime encodeFinGraph encodeBool (fun I ↦ d (I, I.1)) :=
      ((computableInPolyTime_id encodeFinGraph).prodMk computableInPolyTime_finGraph_card).comp
        hd_poly
    have hYes : ComputableInPolyTime encodeFinGraph (id : List Bool → List Bool)
        (fun I ↦ prune (I, bestLen I)) :=
      ((computableInPolyTime_id encodeFinGraph).prodMk hbest_poly).comp hprune_poly
    have hNo : ComputableInPolyTime encodeFinGraph (id : List Bool → List Bool)
        (fun I ↦ List.replicate I.1 false) :=
      (computableInPolyTime_finGraph_card.prodMk
        (computableInPolyTime_const _ encodeBool false)).comp computableInPolyTime_list_replicate
    exact ComputableInPolyTime.ite hHas hYes hNo
  have hfind_len : ∀ I : FinGraph, (findOddHole I).length = I.1 := fun I ↦ by
    dsimp only [findOddHole]; split_ifs <;> simp [prune, hprune_len]
  refine ⟨findOddHole, hfind_poly, hfind_len, fun I ↦ ⟨fun hodd ↦ ?_, fun hno ↦ ?_⟩⟩
  · have hdI : d (I, I.1) = true :=
      (hd_spec (I, I.1)).mp ((mem_hasOddHoleLanguage_iff_oddHoleLeLanguage I).mp hodd)
    have hfind_eq : findOddHole I = prune (I, bestLen I) := by simp [findOddHole, hdI]
    let l₀ := Nat.find hodd
    obtain ⟨hl₀_odd, hl₀_5, ⟨f₀⟩⟩ := Nat.find_spec hodd
    have hl₀_le_n : l₀ ≤ I.1 := by
      simpa using Fintype.card_le_of_injective f₀ f₀.injective
    have hl₀_min : ∀ m, Odd m → 5 ≤ m → Nonempty (cycleGraph m ↪g I.2) → l₀ ≤ m :=
      fun m hm1 hm2 hm3 ↦ Nat.find_min' hodd ⟨hm1, hm2, hm3⟩
    have hbest_eq : bestLen I = l₀ := by
      have hpred : (fun k ↦ !d (I, k)) = (fun k ↦ decide (k < l₀)) := funext fun k ↦ by
        cases hdk : d (I, k)
        · have hnot : (I, k) ∉ oddHoleLeLanguage := fun hm ↦ by
            rw [(hd_spec (I, k)).mp hm] at hdk; cases hdk
          have hlt : k < l₀ := by_contra fun hge ↦ hnot ⟨l₀, by omega, hl₀_odd, hl₀_5, ⟨f₀⟩⟩
          simp [hlt]
        · have hmem : (I, k) ∈ oddHoleLeLanguage := (hd_spec (I, k)).mpr hdk
          obtain ⟨m, hmk, hm_odd, hm_5, hemb⟩ := hmem
          have hle : l₀ ≤ k := (hl₀_min m hm_odd hm_5 hemb).trans hmk
          simp [show ¬ k < l₀ by omega]
      dsimp only [bestLen]; rw [hpred]; exact count_range_lt_eq' I.1 l₀ hl₀_le_n
    rw [hfind_eq, hbest_eq]
    have hgetD_set_sub : ∀ (M : List Bool) (t : ℕ) (v : Fin I.1), M.length = I.1 →
        (M.set t false).getD v.1 false = true → M.getD v.1 false = true := fun M t v hlen h ↦ by
      rw [List.getD_eq_getElem _ _ (by simp [hlen, v.2]), List.getElem_set] at h
      rw [List.getD_eq_getElem _ _ (hlen.symm ▸ v.2)]
      split_ifs at h
      exact h
    have hinv : ∀ t ≤ I.1,
        (restrictEdgesToMask I
          (iterUnary step (fun p ↦ List.replicate p.1.1 true) (I, l₀) t), l₀) ∈ oddHoleLeLanguage ∧
        ∀ u : Fin I.1, u.1 < t →
          (iterUnary step (fun p ↦ List.replicate p.1.1 true) (I, l₀) t).getD u.1 false = true →
          (restrictEdgesToMask I
            ((iterUnary step (fun p ↦ List.replicate p.1.1 true) (I, l₀) t).set u.1 false), l₀) ∉
            oddHoleLeLanguage := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨⟨l₀, le_rfl, hl₀_odd, hl₀_5,
          (nonempty_cycleGraph_embedding_restrictEdgesToMask_iff hl₀_5).mpr ⟨f₀, fun x ↦ ?_⟩⟩,
          fun _ hu ↦ (Nat.not_lt_zero _ hu).elim⟩
        rw [iterUnary_zero, List.getD_eq_getElem _ _ (by simp [(f₀ x).2]), List.getElem_replicate]
      | succ t ih =>
        obtain ⟨hmem_t, hmin_t⟩ := ih (by omega)
        rw [iterUnary_succ]
        set Mt := iterUnary step (fun p ↦ List.replicate p.1.1 true) (I, l₀) t
        have hlen_t : Mt.length = I.1 := hprune_len (I, l₀) t
        dsimp only [step]
        by_cases hcond : d (restrictEdgesToMask I (Mt.set t false), l₀) = true
        · simp only [hcond, ↓reduceIte]
          refine ⟨(hd_spec _).mpr hcond, fun u hu hMu hcontra ↦ ?_⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu) with hut | hlt
          · rw [List.getD_eq_getElem _ _ (by simp [hlen_t, u.2]), List.getElem_set] at hMu
            simp [hut] at hMu
          · have hMu_t : Mt.getD u.1 false = true := hgetD_set_sub Mt t u hlen_t hMu
            refine hmin_t u hlt hMu_t (oddHoleLeLanguage_restrictEdgesToMask_mono
              (fun w hw ↦ ?_) hcontra)
            have hw_Mt : Mt.getD w.1 false = true :=
              hgetD_set_sub Mt t w hlen_t
                (hgetD_set_sub (Mt.set t false) u.1 w (by simp [hlen_t]) hw)
            have hwu : u.1 ≠ w.1 := fun heq ↦ by
              rw [List.getD_eq_getElem _ _ (by simp [hlen_t, w.2]), List.getElem_set] at hw
              simp [heq] at hw
            rw [List.getD_eq_getElem _ _ (by simp [hlen_t, w.2]), List.getElem_set]
            simp only [hwu, ↓reduceIte]
            rwa [← List.getD_eq_getElem _ _ (hlen_t.symm ▸ w.2)]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hmem_t, fun u hu hMu ↦ ?_⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu) with hut | hlt
          · rw [hut]; intro hm; exact hcond ((hd_spec _).mp hm)
          · exact hmin_t u hlt hMu
    obtain ⟨hmem_end, hmin_end⟩ := hinv I.1 le_rfl
    obtain ⟨m, hml₀, hm_odd, hm_5, hemb⟩ := hmem_end
    rw [nonempty_cycleGraph_embedding_restrictEdgesToMask_iff hm_5] at hemb
    obtain ⟨f, hfM⟩ := hemb
    have hml₀_eq : m = l₀ := le_antisymm hml₀ (hl₀_min m hm_odd hm_5 ⟨f⟩)
    subst hml₀_eq
    refine ⟨l₀, f, hm_odd, hm_5, fun v ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ hfM x, fun hvM ↦ ?_⟩, hl₀_min⟩
    by_contra hv_not_range
    refine hmin_end v v.2 hvM ⟨l₀, le_rfl, hm_odd, hm_5,
      (nonempty_cycleGraph_embedding_restrictEdgesToMask_iff hm_5).mpr ⟨f, fun x ↦ ?_⟩⟩
    have hlen_end :
        (iterUnary step (fun p ↦ List.replicate p.1.1 true) (I, l₀) I.1).length = I.1 :=
      hprune_len (I, l₀) I.1
    have hvf_ne : v.1 ≠ (f x).1 := fun hvf ↦ hv_not_range ⟨x, Fin.ext hvf.symm⟩
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen_end]; exact (f x).2),
      List.getElem_set]
    simp only [hvf_ne, ↓reduceIte]
    rw [← List.getD_eq_getElem _ _ (hlen_end.symm ▸ (f x).2)]
    exact hfM x
  · have hdI : d (I, I.1) = false := by
      cases h : d (I, I.1)
      · rfl
      · exact (hno ((mem_hasOddHoleLanguage_iff_oddHoleLeLanguage I).mpr ((hd_spec _).mpr h))).elim
    simp [findOddHole, hdI]

end SelfReducibility

/-! ### 4. Canonical Megatheorems and `@[megatheorem_corollary]` Consequences -/

section MegatheoremsAndCorollaries

/-- **Dallard–Dumas–Hilaire–Milanič–Perez–Trotignon $K_{2,3}$-Induced-Minor Detection Theorem**
(2024): under the canonical row-major adjacency-matrix encoding `encodeFinGraph` on `FinGraph`,
deciding whether a finite simple graph contains $K_{2,3}$ as an induced minor belongs to
`Computability.InP`. -/
megatheorem dallardEtAl_inP_k23InducedMinorLanguage :
    InP encodeFinGraph k23InducedMinorLanguage

/-- **Chudnovsky–Scott–Seymour Shortest Odd Hole Theorem** (2021): under the canonical product
encoding `encodeProdList encodeFinGraph unaryUnit` on `FinGraph × ℕ`, deciding whether a finite
simple graph contains an odd hole of length at most `k` belongs to `Computability.InP`. -/
megatheorem chudnovskyScottSeymour_inP_oddHoleLeLanguage :
    InP (encodeProdList encodeFinGraph unaryUnit) oddHoleLeLanguage

/-- Deciding whether a finite simple graph is $K_{2,3}$-induced-minor-free belongs to
`Computability.InP encodeFinGraph`. -/
@[megatheorem_corollary]
theorem inP_k23InducedMinorFreeLanguage :
    InP encodeFinGraph k23InducedMinorFreeLanguage := by
  obtain ⟨d, hd_spec, hd_poly⟩ := inP_iff.mp dallardEtAl_inP_k23InducedMinorLanguage
  have heq : k23InducedMinorFreeLanguage = {I : FinGraph | (!d I) = true} := by
    ext I
    rw [mem_k23InducedMinorFreeLanguage_iff, isInducedMinorFree_iff, Set.mem_ofPred_eq,
      Bool.not_eq_true', ← Bool.not_eq_true, ← hd_spec I, mem_k23InducedMinorLanguage_iff]
  rw [heq]
  exact InP.of_bool_computableInPolyTime _ hd_poly.not

/-- Deciding whether every minimal separator of a finite simple graph has independence number at
most `2` (is triad-free) belongs to `Computability.InP encodeFinGraph`. -/
@[megatheorem_corollary]
theorem inP_forall_minimalSeparator_indepNum_le_two :
    InP encodeFinGraph
      {I : FinGraph | ∀ S : Set (Fin I.1),
        I.2.IsMinimalSeparator S → (I.2.induce S).indepNum ≤ 2} := by
  have heq :
      {I : FinGraph | ∀ S : Set (Fin I.1),
        I.2.IsMinimalSeparator S → (I.2.induce S).indepNum ≤ 2} =
        k23InducedMinorFreeLanguage := by
    ext I
    exact forall_isMinimalSeparator_indepNum_le_two_iff_isInducedMinorFree_k23
  rw [heq]
  exact inP_k23InducedMinorFreeLanguage

/-- Deciding whether a finite simple graph contains an odd hole (`hasOddHoleLanguage`) belongs to
`Computability.InP encodeFinGraph`. -/
@[megatheorem_corollary]
theorem inP_hasOddHoleLanguage :
    InP encodeFinGraph hasOddHoleLanguage := by
  obtain ⟨d, hd_spec, hd_poly⟩ := inP_iff.mp chudnovskyScottSeymour_inP_oddHoleLeLanguage
  have hred : ComputableInPolyTime encodeFinGraph encodeBool (fun I ↦ d (I, I.1)) :=
    ((computableInPolyTime_id encodeFinGraph).prodMk computableInPolyTime_finGraph_card).comp
      hd_poly
  have heq : hasOddHoleLanguage = {I : FinGraph | d (I, I.1) = true} := by
    ext I
    rw [mem_hasOddHoleLanguage_iff_oddHoleLeLanguage, hd_spec (I, I.1), Set.mem_ofPred_eq]
  rw [heq]
  exact InP.of_bool_computableInPolyTime _ hred

/-- Constructive Chudnovsky–Scott–Seymour shortest odd-hole finder: there exists a polynomial-time
computable map `findOddHole : FinGraph → List Bool` returning the exact characteristic vertex mask
of a shortest odd hole of `I.2` when `HasOddHole I.2`, and `List.replicate I.1 false` otherwise. -/
@[megatheorem_corollary]
theorem exists_computableInPolyTime_findShortestOddHole :
    ∃ findOddHole : FinGraph → List Bool,
      ComputableInPolyTime encodeFinGraph (id : List Bool → List Bool) findOddHole ∧
      (∀ I : FinGraph, (findOddHole I).length = I.1) ∧
      ∀ I : FinGraph,
        (HasOddHole I.2 →
          ∃ (l : ℕ) (f : cycleGraph l ↪g I.2), Odd l ∧ 5 ≤ l ∧
            (∀ v : Fin I.1, v ∈ Set.range f ↔ (findOddHole I).getD v.1 false = true) ∧
            ∀ m, Odd m → 5 ≤ m → Nonempty (cycleGraph m ↪g I.2) → l ≤ m) ∧
        (¬ HasOddHole I.2 → findOddHole I = List.replicate I.1 false) :=
  exists_computableInPolyTime_findShortestOddHole_of_inP
    chudnovskyScottSeymour_inP_oddHoleLeLanguage

end MegatheoremsAndCorollaries

end PaperLib.SimpleGraph
