module

public import PaperLib.Combinatorics.HypergraphRegularity.HypergraphRemoval
public import PaperLib.Computability.QueryComplexity.DecisionTree
public import Mathlib.Combinatorics.SimpleGraph.Copy

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense Graph Property Testing, Edit Distance, and Constant-Query Testability

This module develops the dense-graph (adjacency-matrix) property testing model of
Goldreich–Goldwasser–Ron (1998), Alon–Fischer–Krivelevich–Szegedy (2000), and
Fischer–Newman (2007) over finite simple graphs, proved strictly under standard Lean axioms:

1. **Labeled and unlabeled graph edit distances (`namespace SimpleGraph`)**:
   `SimpleGraph.labeledEditEdges`, `SimpleGraph.minEditEdges`, `SimpleGraph.graphEditDist`,
   `SimpleGraph.IsGraphProperty`, `SimpleGraph.IsEpsClose`, and `SimpleGraph.IsEpsFar`, with
   pseudometric laws, `[0, 1]` bounds, isomorphism characterization, and `0`-closeness.
2. **Randomized dense-graph query algorithms and testers (`namespace QueryComplexity`)**:
   `QueryComplexity.adjOracle`, `QueryComplexity.DenseGraphAlg`, `QueryComplexity.IsGraphTester`,
   `QueryComplexity.IsTolerantGraphTester`, `QueryComplexity.IsGraphTestable`,
   `QueryComplexity.IsTolerantGraphTestable`, `QueryComplexity.exactGraphAlg`, and
   `QueryComplexity.isGraphTestable_of_eventually_reduces_to_tolerant`.
3. **Testability theorems under standard Lean axioms (`namespace SimpleGraph`)**:
   `SimpleGraph.isGraphTestable_free` (Alon–Duke–Lefmann–Rödl–Yuster 1994),
   `SimpleGraph.isTolerantGraphTestable_eq_bot`, and
   `SimpleGraph.isTolerantGraphTestable_free_top_fin_two`.

## Main declarations

- `SimpleGraph.labeledEditEdges`, `SimpleGraph.minEditEdges`, `SimpleGraph.graphEditDist`,
  `SimpleGraph.IsGraphProperty`, `SimpleGraph.IsEpsClose`, `SimpleGraph.IsEpsFar`.
- `QueryComplexity.adjOracle`, `QueryComplexity.DenseGraphAlg`,
  `QueryComplexity.DenseGraphAlg.queryComplexity`, `QueryComplexity.DenseGraphAlg.acceptProb`,
  `QueryComplexity.DenseGraphAlg.rejectProb`, `QueryComplexity.IsGraphTester`,
  `QueryComplexity.IsTolerantGraphTester`, `QueryComplexity.IsGraphTestable`,
  `QueryComplexity.IsTolerantGraphTestable`, `QueryComplexity.exactGraphAlg`,
  `QueryComplexity.isGraphTestable_of_eventually_reduces_to_tolerant`.
- `SimpleGraph.isGraphTestable_free`, `SimpleGraph.isTolerantGraphTestable_eq_bot`,
  `SimpleGraph.isTolerantGraphTestable_free_top_fin_two`.
-/

public section

universe u v w

open scoped symmDiff Finset

/-! ### Part 1: Graph Edit Distance, Graph Properties, and Closeness/Farness -/

namespace SimpleGraph

/-- Number of unordered vertex pairs on which two finite simple graphs `G` and `G'` on `V`
disagree, defined as `#(G.edgeFinset ∆ G'.edgeFinset)`. -/
noncomputable def labeledEditEdges {V : Type u} [Fintype V] (G G' : SimpleGraph V) : ℕ := by
  classical
  exact #(G.edgeFinset ∆ G'.edgeFinset)

/-- Characterization of `SimpleGraph.labeledEditEdges` as the cardinality of the symmetric
difference of edge finsets under explicit decidability instances. -/
lemma labeledEditEdges_eq_card_symmDiff {V : Type u} [Fintype V] [DecidableEq V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj] :
    G.labeledEditEdges G' = #(G.edgeFinset ∆ G'.edgeFinset) := by
  unfold labeledEditEdges
  congr 1; ext e; simp [Finset.mem_symmDiff]

@[simp, grind =]
lemma labeledEditEdges_self {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G.labeledEditEdges G = 0 := by
  classical
  rw [labeledEditEdges_eq_card_symmDiff, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]

lemma labeledEditEdges_comm {V : Type u} [Fintype V] (G G' : SimpleGraph V) :
    G.labeledEditEdges G' = G'.labeledEditEdges G := by
  classical
  rw [labeledEditEdges_eq_card_symmDiff, labeledEditEdges_eq_card_symmDiff, symmDiff_comm]

lemma labeledEditEdges_eq_zero {V : Type u} [Fintype V] {G G' : SimpleGraph V} :
    G.labeledEditEdges G' = 0 ↔ G = G' := by
  classical
  rw [labeledEditEdges_eq_card_symmDiff, Finset.card_eq_zero, ← Finset.bot_eq_empty,
    symmDiff_eq_bot, edgeFinset_inj]

lemma labeledEditEdges_triangle {V : Type u} [Fintype V] (G₁ G₂ G₃ : SimpleGraph V) :
    G₁.labeledEditEdges G₃ ≤ G₁.labeledEditEdges G₂ + G₂.labeledEditEdges G₃ := by
  classical
  rw [labeledEditEdges_eq_card_symmDiff, labeledEditEdges_eq_card_symmDiff,
    labeledEditEdges_eq_card_symmDiff]
  refine (Finset.card_le_card fun e he ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_union, Finset.mem_symmDiff] at he ⊢
  by_cases h₂ : e ∈ G₂.edgeFinset <;> tauto

lemma labeledEditEdges_comap_equiv {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (G G' : SimpleGraph V₂) :
    (G.comap e).labeledEditEdges (G'.comap e) = G.labeledEditEdges G' := by
  classical
  rw [labeledEditEdges_eq_card_symmDiff, labeledEditEdges_eq_card_symmDiff]
  refine Finset.card_bij (fun a _ ↦ a.map e) ?_ (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
    fun b hb ↦ ⟨b.map e.symm, ?_, by simp [Sym2.map_map]⟩
  · intro a ha
    induction a using Sym2.inductionOn with
    | _ x y => simpa [Finset.mem_symmDiff] using ha
  · induction b using Sym2.inductionOn with
    | _ x y => simpa [Finset.mem_symmDiff] using hb

lemma labeledEditEdges_bot_right {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.labeledEditEdges ⊥ = #G.edgeFinset := by
  classical
  rw [labeledEditEdges_eq_card_symmDiff]
  congr 1; ext e; simp [Finset.mem_symmDiff]

lemma labeledEditEdges_of_le {V : Type u} [Fintype V] [DecidableEq V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (hle : G' ≤ G) :
    G.labeledEditEdges G' = #(G.edgeFinset \ G'.edgeFinset) := by
  rw [labeledEditEdges_eq_card_symmDiff]
  congr 1; ext e
  simp only [Finset.mem_symmDiff, Finset.mem_sdiff, mem_edgeFinset]
  have hsub : e ∈ G'.edgeSet → e ∈ G.edgeSet := fun h ↦ edgeSet_mono hle h
  tauto

lemma labeledEditEdges_le_choose_two {V : Type u} [Fintype V] (G G' : SimpleGraph V) :
    G.labeledEditEdges G' ≤ (Fintype.card V).choose 2 := by
  classical
  rw [labeledEditEdges_eq_card_symmDiff, ← card_edgeFinset_top_eq_card_choose_two]
  refine Finset.card_le_card fun e he ↦ ?_
  rw [mem_edgeFinset]
  rcases Finset.mem_symmDiff.mp he with ⟨heG, _⟩ | ⟨heG', _⟩
  · exact edgeSet_mono le_top (mem_edgeFinset.mp heG)
  · exact edgeSet_mono le_top (mem_edgeFinset.mp heG')

lemma cast_labeledEditEdges_le_card_sq {V : Type u} [Fintype V] (G G' : SimpleGraph V) :
    (G.labeledEditEdges G' : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
  have h2 : (Fintype.card V).choose 2 ≤ (Fintype.card V) ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact_mod_cast (labeledEditEdges_le_choose_two G G').trans h2

/-- Unlabeled edit count between finite simple graphs `G` and `G'` on `V`, defined as the minimum
of `G.labeledEditEdges (G'.comap π.symm)` over all vertex permutations `π : Equiv.Perm V`. -/
noncomputable def minEditEdges {V : Type u} [Fintype V] (G G' : SimpleGraph V) : ℕ := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty fun π : Equiv.Perm V ↦
    G.labeledEditEdges (G'.comap π.symm)

lemma minEditEdges_le_labeledEditEdges_comap {V : Type u} [Fintype V] (G G' : SimpleGraph V)
    (π : Equiv.Perm V) : G.minEditEdges G' ≤ G.labeledEditEdges (G'.comap π.symm) := by
  classical
  unfold minEditEdges
  exact Finset.inf'_le (fun σ : Equiv.Perm V ↦ G.labeledEditEdges (G'.comap σ.symm))
    (Finset.mem_univ π)

lemma exists_perm_labeledEditEdges_eq_minEditEdges {V : Type u} [Fintype V]
    (G G' : SimpleGraph V) :
    ∃ π : Equiv.Perm V, G.labeledEditEdges (G'.comap π.symm) = G.minEditEdges G' := by
  classical
  unfold minEditEdges
  obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm V ↦ G.labeledEditEdges (G'.comap σ.symm))
  exact ⟨π, hπ.symm⟩

lemma minEditEdges_le_labeledEditEdges {V : Type u} [Fintype V] (G G' : SimpleGraph V) :
    G.minEditEdges G' ≤ G.labeledEditEdges G' := by
  have h := minEditEdges_le_labeledEditEdges_comap G G' (1 : Equiv.Perm V)
  have hcomap : G'.comap (1 : Equiv.Perm V).symm = G' := by ext u v; rfl
  rwa [hcomap] at h

@[simp, grind =]
lemma minEditEdges_self {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G.minEditEdges G = 0 :=
  Nat.eq_zero_of_le_zero ((minEditEdges_le_labeledEditEdges G G).trans (by simp))

lemma minEditEdges_comm {V : Type u} [Fintype V] (G G' : SimpleGraph V) :
    G.minEditEdges G' = G'.minEditEdges G := by
  have hle : ∀ H₁ H₂ : SimpleGraph V, H₂.minEditEdges H₁ ≤ H₁.minEditEdges H₂ := by
    intro H₁ H₂
    obtain ⟨π, hπ⟩ := exists_perm_labeledEditEdges_eq_minEditEdges H₁ H₂
    rw [← hπ]
    calc
      H₂.minEditEdges H₁ ≤ H₂.labeledEditEdges (H₁.comap (π⁻¹).symm) :=
        minEditEdges_le_labeledEditEdges_comap H₂ H₁ π⁻¹
      _ = (H₁.comap (π⁻¹).symm).labeledEditEdges H₂ := labeledEditEdges_comm _ _
      _ = ((H₁.comap π).comap π.symm).labeledEditEdges (H₂.comap π.symm) := by
        rw [← labeledEditEdges_comap_equiv π.symm]; rfl
      _ = H₁.labeledEditEdges (H₂.comap π.symm) := by
        have hcomp : (H₁.comap π).comap π.symm = H₁ := by ext u v; simp
        rw [hcomp]
  exact le_antisymm (hle G' G) (hle G G')

lemma minEditEdges_triangle {V : Type u} [Fintype V] (G₁ G₂ G₃ : SimpleGraph V) :
    G₁.minEditEdges G₃ ≤ G₁.minEditEdges G₂ + G₂.minEditEdges G₃ := by
  obtain ⟨π₁, hπ₁⟩ := exists_perm_labeledEditEdges_eq_minEditEdges G₁ G₂
  obtain ⟨π₂, hπ₂⟩ := exists_perm_labeledEditEdges_eq_minEditEdges G₂ G₃
  rw [← hπ₁, ← hπ₂]
  have hcomp : G₃.comap (π₁ * π₂).symm = (G₃.comap π₂.symm).comap π₁.symm := by
    ext u v; simp [Equiv.Perm.mul_def]
  calc
    G₁.minEditEdges G₃ ≤ G₁.labeledEditEdges (G₃.comap (π₁ * π₂).symm) :=
      minEditEdges_le_labeledEditEdges_comap G₁ G₃ (π₁ * π₂)
    _ = G₁.labeledEditEdges ((G₃.comap π₂.symm).comap π₁.symm) := by rw [hcomp]
    _ ≤ G₁.labeledEditEdges (G₂.comap π₁.symm) +
        (G₂.comap π₁.symm).labeledEditEdges ((G₃.comap π₂.symm).comap π₁.symm) :=
      labeledEditEdges_triangle _ _ _
    _ = G₁.labeledEditEdges (G₂.comap π₁.symm) + G₂.labeledEditEdges (G₃.comap π₂.symm) := by
      rw [labeledEditEdges_comap_equiv π₁.symm]

lemma minEditEdges_eq_zero_iff {V : Type u} [Fintype V] {G G' : SimpleGraph V} :
    G.minEditEdges G' = 0 ↔ Nonempty (G ≃g G') := by
  constructor
  · intro h0
    obtain ⟨π, hπ⟩ := exists_perm_labeledEditEdges_eq_minEditEdges G G'
    rw [h0, labeledEditEdges_eq_zero] at hπ
    refine ⟨{ toEquiv := π.symm, map_rel_iff' := ?_ }⟩
    intro a b
    exact ⟨fun h ↦ by rw [hπ]; exact h, fun h ↦ by rw [hπ] at h; exact h⟩
  · rintro ⟨e⟩
    have hEq : G = G'.comap e.toEquiv.symm.symm := by ext a b; exact e.map_rel_iff.symm
    have hle := minEditEdges_le_labeledEditEdges_comap G G' e.toEquiv.symm
    rw [← hEq, labeledEditEdges_self] at hle
    exact Nat.eq_zero_of_le_zero hle

lemma minEditEdges_bot_right {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G.minEditEdges ⊥ = G.labeledEditEdges ⊥ := by
  obtain ⟨π, hπ⟩ := exists_perm_labeledEditEdges_eq_minEditEdges G ⊥
  have hbot : (⊥ : SimpleGraph V).comap π.symm = ⊥ := by ext u v; rfl
  rw [← hπ, hbot]

/-- Normalized unlabeled edit distance `G.minEditEdges G' / |V|^2` between finite simple graphs
`G` and `G'` on `V` (equal to `0` when `V` is empty). -/
noncomputable def graphEditDist {V : Type u} [Fintype V] (G G' : SimpleGraph V) : ℝ :=
  (G.minEditEdges G' : ℝ) / (Fintype.card V : ℝ) ^ 2

/-- Definitional formula for `SimpleGraph.graphEditDist`. -/
lemma graphEditDist_def {V : Type u} [Fintype V] (G G' : SimpleGraph V) :
    G.graphEditDist G' = (G.minEditEdges G' : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
  unfold graphEditDist; rfl

lemma graphEditDist_nonneg {V : Type u} [Fintype V] (G G' : SimpleGraph V) :
    0 ≤ G.graphEditDist G' := by
  rw [graphEditDist_def]; positivity

@[simp, grind =]
lemma graphEditDist_self {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G.graphEditDist G = 0 := by
  rw [graphEditDist_def, minEditEdges_self, Nat.cast_zero, zero_div]

lemma graphEditDist_comm {V : Type u} [Fintype V] (G G' : SimpleGraph V) :
    G.graphEditDist G' = G'.graphEditDist G := by
  rw [graphEditDist_def, graphEditDist_def, minEditEdges_comm]

lemma graphEditDist_triangle {V : Type u} [Fintype V] (G₁ G₂ G₃ : SimpleGraph V) :
    G₁.graphEditDist G₃ ≤ G₁.graphEditDist G₂ + G₂.graphEditDist G₃ := by
  rw [graphEditDist_def, graphEditDist_def, graphEditDist_def, ← add_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast minEditEdges_triangle G₁ G₂ G₃) (sq_nonneg _)

lemma graphEditDist_le_labeledEditEdges_div {V : Type u} [Fintype V] (G G' : SimpleGraph V) :
    G.graphEditDist G' ≤ (G.labeledEditEdges G' : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
  rw [graphEditDist_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast minEditEdges_le_labeledEditEdges G G')
    (sq_nonneg _)

lemma graphEditDist_le_one {V : Type u} [Fintype V] (G G' : SimpleGraph V) :
    G.graphEditDist G' ≤ 1 := by
  refine (graphEditDist_le_labeledEditEdges_div G G').trans ?_
  rcases eq_or_ne (Fintype.card V) 0 with h0 | hne
  · simp [h0]
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
    exact (div_le_one hpos).mpr (cast_labeledEditEdges_le_card_sq G G')

lemma graphEditDist_eq_zero_of_iso {V : Type u} [Fintype V] {G G' : SimpleGraph V}
    (h : Nonempty (G ≃g G')) : G.graphEditDist G' = 0 := by
  rw [graphEditDist_def, minEditEdges_eq_zero_iff.mpr h, Nat.cast_zero, zero_div]

lemma graphEditDist_eq_zero_iff {V : Type u} [Fintype V] {G G' : SimpleGraph V} :
    G.graphEditDist G' = 0 ↔ Nonempty (G ≃g G') := by
  refine ⟨fun h ↦ ?_, graphEditDist_eq_zero_of_iso⟩
  by_cases hV : IsEmpty V
  · exact Subsingleton.elim G G' ▸ ⟨Iso.refl⟩
  · rw [not_isEmpty_iff] at hV
    have hpos : (Fintype.card V : ℝ) ^ 2 ≠ 0 := by positivity
    rw [graphEditDist_def, div_eq_zero_iff] at h
    exact h.elim (fun hmin ↦ minEditEdges_eq_zero_iff.mp (Nat.cast_eq_zero.mp hmin))
      (fun hbad ↦ (hpos hbad).elim)

lemma graphEditDist_bot_right {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.graphEditDist ⊥ = (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
  rw [graphEditDist_def, minEditEdges_bot_right, labeledEditEdges_bot_right]

/-- A family of finite simple-graph predicates `P` across vertex types in `Type u` is a graph
property if it is preserved under graph isomorphisms. -/
def IsGraphProperty (P : ∀ ⦃V : Type u⦄ [Fintype V], SimpleGraph V → Prop) : Prop :=
  ∀ ⦃V₁ V₂ : Type u⦄ [Fintype V₁] [Fintype V₂] ⦃G₁ : SimpleGraph V₁⦄ ⦃G₂ : SimpleGraph V₂⦄,
    Nonempty (G₁ ≃g G₂) → (P G₁ ↔ P G₂)

lemma isGraphProperty_def (P : ∀ ⦃V : Type u⦄ [Fintype V], SimpleGraph V → Prop) :
    IsGraphProperty P =
      (∀ ⦃V₁ V₂ : Type u⦄ [Fintype V₁] [Fintype V₂]
        ⦃G₁ : SimpleGraph V₁⦄ ⦃G₂ : SimpleGraph V₂⦄,
        Nonempty (G₁ ≃g G₂) → (P G₁ ↔ P G₂)) := by
  unfold IsGraphProperty; rfl

lemma isGraphProperty_iff {P : ∀ ⦃V : Type u⦄ [Fintype V], SimpleGraph V → Prop} :
    IsGraphProperty P ↔
      ∀ ⦃V₁ V₂ : Type u⦄ [Fintype V₁] [Fintype V₂]
        ⦃G₁ : SimpleGraph V₁⦄ ⦃G₂ : SimpleGraph V₂⦄,
        Nonempty (G₁ ≃g G₂) → (P G₁ ↔ P G₂) := by
  unfold IsGraphProperty; rfl

/-- Subgraph-freeness `H.Free` for any pattern graph `H` is an isomorphism-invariant graph
property. -/
theorem isGraphProperty_free {W : Type w} (H : SimpleGraph W) :
    IsGraphProperty.{u} (fun ⦃_V⦄ _ G ↦ H.Free G) := by
  intro V₁ V₂ _ _ G₁ G₂ ⟨e⟩
  exact ⟨fun h₁ ⟨f⟩ ↦ h₁ ⟨e.symm.toCopy.comp f⟩, fun h₂ ⟨f⟩ ↦ h₂ ⟨e.toCopy.comp f⟩⟩

/-- A finite simple graph `G` is `ε`-close to `P` on `V` if `G.graphEditDist G' ≤ ε` for some
`G' : SimpleGraph V` satisfying `P G'`. -/
def IsEpsClose {V : Type u} [Fintype V] (P : SimpleGraph V → Prop) (ε : ℝ)
    (G : SimpleGraph V) : Prop :=
  ∃ G' : SimpleGraph V, P G' ∧ G.graphEditDist G' ≤ ε

lemma isEpsClose_def {V : Type u} [Fintype V] (P : SimpleGraph V → Prop) (ε : ℝ)
    (G : SimpleGraph V) :
    IsEpsClose P ε G = (∃ G' : SimpleGraph V, P G' ∧ G.graphEditDist G' ≤ ε) := by
  unfold IsEpsClose; rfl

lemma isEpsClose_iff {V : Type u} [Fintype V] {P : SimpleGraph V → Prop} {ε : ℝ}
    {G : SimpleGraph V} :
    IsEpsClose P ε G ↔ ∃ G' : SimpleGraph V, P G' ∧ G.graphEditDist G' ≤ ε := by
  unfold IsEpsClose; rfl

/-- A finite simple graph `G` is `ε`-far from `P` on `V` if `ε < G.graphEditDist G'` for every
`G' : SimpleGraph V` satisfying `P G'`. -/
def IsEpsFar {V : Type u} [Fintype V] (P : SimpleGraph V → Prop) (ε : ℝ)
    (G : SimpleGraph V) : Prop :=
  ∀ G' : SimpleGraph V, P G' → ε < G.graphEditDist G'

lemma isEpsFar_def {V : Type u} [Fintype V] (P : SimpleGraph V → Prop) (ε : ℝ)
    (G : SimpleGraph V) :
    IsEpsFar P ε G = (∀ G' : SimpleGraph V, P G' → ε < G.graphEditDist G') := by
  unfold IsEpsFar; rfl

lemma isEpsFar_iff {V : Type u} [Fintype V] {P : SimpleGraph V → Prop} {ε : ℝ}
    {G : SimpleGraph V} :
    IsEpsFar P ε G ↔ ∀ G' : SimpleGraph V, P G' → ε < G.graphEditDist G' := by
  unfold IsEpsFar; rfl

@[simp, grind =]
lemma isEpsFar_iff_not_isEpsClose {V : Type u} [Fintype V] {P : SimpleGraph V → Prop} {ε : ℝ}
    {G : SimpleGraph V} : IsEpsFar P ε G ↔ ¬ IsEpsClose P ε G := by
  simp [isEpsFar_iff, isEpsClose_iff]

lemma not_isEpsFar_iff_isEpsClose {V : Type u} [Fintype V] {P : SimpleGraph V → Prop} {ε : ℝ}
    {G : SimpleGraph V} : ¬ IsEpsFar P ε G ↔ IsEpsClose P ε G := by simp

lemma IsEpsClose.mono_eps {V : Type u} [Fintype V] {P : SimpleGraph V → Prop} {ε₁ ε₂ : ℝ}
    {G : SimpleGraph V} (hε : ε₁ ≤ ε₂) (h : IsEpsClose P ε₁ G) : IsEpsClose P ε₂ G := by
  rw [isEpsClose_iff] at h ⊢
  rcases h with ⟨G', hP, hdist⟩; exact ⟨G', hP, hdist.trans hε⟩

lemma IsEpsClose.mono_prop {V : Type u} [Fintype V] {P Q : SimpleGraph V → Prop} {ε : ℝ}
    {G : SimpleGraph V} (hPQ : ∀ G', P G' → Q G') (h : IsEpsClose P ε G) :
    IsEpsClose Q ε G := by
  rw [isEpsClose_iff] at h ⊢
  rcases h with ⟨G', hP, hdist⟩; exact ⟨G', hPQ G' hP, hdist⟩

lemma IsEpsFar.anti_eps {V : Type u} [Fintype V] {P : SimpleGraph V → Prop} {ε₁ ε₂ : ℝ}
    {G : SimpleGraph V} (hε : ε₁ ≤ ε₂) (h : IsEpsFar P ε₂ G) : IsEpsFar P ε₁ G := by
  rw [isEpsFar_iff_not_isEpsClose] at h ⊢; exact fun hc ↦ h (hc.mono_eps hε)

lemma IsEpsFar.anti_prop {V : Type u} [Fintype V] {P Q : SimpleGraph V → Prop} {ε : ℝ}
    {G : SimpleGraph V} (hQP : ∀ G', Q G' → P G') (h : IsEpsFar P ε G) :
    IsEpsFar Q ε G := by
  rw [isEpsFar_iff_not_isEpsClose] at h ⊢; exact fun hc ↦ h (hc.mono_prop hQP)

lemma IsEpsClose.of_graphEditDist_le {V : Type u} [Fintype V] {P : SimpleGraph V → Prop}
    {α β : ℝ} {G H : SimpleGraph V} (hH : IsEpsClose P α H) (hGH : G.graphEditDist H ≤ β) :
    IsEpsClose P (α + β) G := by
  rw [isEpsClose_iff] at hH ⊢
  rcases hH with ⟨G', hP, hHG'⟩
  exact ⟨G', hP, by linarith [graphEditDist_triangle G H G']⟩

lemma IsEpsFar.of_graphEditDist_le {V : Type u} [Fintype V] {P : SimpleGraph V → Prop}
    {α β : ℝ} {G H : SimpleGraph V} (hG : IsEpsFar P (α + β) G) (hGH : G.graphEditDist H ≤ β) :
    IsEpsFar P α H := by
  rw [isEpsFar_iff_not_isEpsClose] at hG ⊢; exact fun hH ↦ hG (hH.of_graphEditDist_le hGH)

lemma IsEpsClose.of_prop {V : Type u} [Fintype V] {P : SimpleGraph V → Prop} {ε : ℝ}
    {G : SimpleGraph V} (hε : 0 ≤ ε) (hP : P G) : IsEpsClose P ε G :=
  isEpsClose_iff.mpr ⟨G, hP, by simpa using hε⟩

/-- For an isomorphism-invariant predicate `P` on `SimpleGraph V` and `0 ≤ ε`, `G` is `ε`-close
to `P` if and only if some labeled graph `G'` satisfying `P` differs from `G` on at most
`ε * |V|^2` unordered pairs. -/
lemma isEpsClose_iff_exists_labeledEditEdges_le {V : Type u} [Fintype V]
    {P : SimpleGraph V → Prop}
    (hP : ∀ ⦃G₁ G₂ : SimpleGraph V⦄, Nonempty (G₁ ≃g G₂) → (P G₁ ↔ P G₂))
    {ε : ℝ} (hε : 0 ≤ ε) (G : SimpleGraph V) :
    IsEpsClose P ε G ↔ ∃ G' : SimpleGraph V,
      P G' ∧ (G.labeledEditEdges G' : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  rw [isEpsClose_iff]
  constructor
  · rintro ⟨G', hPG', hdist⟩
    obtain ⟨π, hπ⟩ := exists_perm_labeledEditEdges_eq_minEditEdges G G'
    have hiso : Nonempty (G' ≃g G'.comap π.symm) :=
      ⟨{ toEquiv := π, map_rel_iff' := by intro a b; simp [comap_adj] }⟩
    refine ⟨G'.comap π.symm, (hP hiso).mp hPG', ?_⟩
    rw [hπ]
    rcases eq_or_ne (Fintype.card V) 0 with h0 | hne
    · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
      have hEq : G = G' := Subsingleton.elim G G'
      rw [h0, hEq]; simp
    · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
      exact (div_le_iff₀ hpos).mp hdist
  · rintro ⟨G', hPG', hled⟩
    refine ⟨G', hPG', (graphEditDist_le_labeledEditEdges_div G G').trans ?_⟩
    rcases eq_or_ne (Fintype.card V) 0 with h0 | hne
    · simpa [h0] using hε
    · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
      exact (div_le_iff₀ hpos).mpr hled

/-- Under isomorphism invariance on `V`, `0`-closeness coincides with membership in `P`. -/
lemma isEpsClose_zero_iff {V : Type u} [Fintype V] {P : SimpleGraph V → Prop}
    (hP : ∀ ⦃G₁ G₂ : SimpleGraph V⦄, Nonempty (G₁ ≃g G₂) → (P G₁ ↔ P G₂))
    (G : SimpleGraph V) : IsEpsClose P 0 G ↔ P G := by
  refine ⟨?_, IsEpsClose.of_prop le_rfl⟩
  rw [isEpsClose_iff]
  rintro ⟨G', hPG', hle⟩
  have h0 : G.graphEditDist G' = 0 := le_antisymm hle (graphEditDist_nonneg G G')
  exact (hP (graphEditDist_eq_zero_iff.mp h0)).mpr hPG'

end SimpleGraph

/-! ### Part 2: Dense-Graph Query Algorithms, Testers, and Exact Bounded-Size Reconstruction -/

namespace QueryComplexity

private lemma cost_le_depth {I A O : Type*} [Fintype A] (T : DTree I A O) (x : I → A) :
    T.cost x ≤ T.depth := by
  induction T with
  | leaf o => simp
  | node i k ih =>
    rw [DTree.cost_node, DTree.depth_node]
    exact Nat.add_le_add_left
      ((ih (x i)).trans (Finset.le_sup (f := fun a ↦ (k a).depth) (Finset.mem_univ (x i)))) 1

private def queryListTree {I O : Type*} [DecidableEq I] :
    List I → ((I → Bool) → O) → DTree I Bool O
  | [], k => DTree.leaf (k fun _ ↦ false)
  | i :: L, k => DTree.node i fun b ↦ queryListTree L fun x ↦ k (Function.update x i b)

private lemma depth_queryListTree_le {I O : Type*} [DecidableEq I] (L : List I)
    (k : (I → Bool) → O) : (queryListTree L k).depth ≤ L.length := by
  induction L generalizing k with
  | nil => simp [queryListTree]
  | cons i L ih =>
    rw [queryListTree, DTree.depth_node, List.length_cons, Nat.add_comm L.length 1]
    exact Nat.add_le_add_left (Finset.sup_le fun b _ ↦ ih _) 1

private lemma exists_eval_queryListTree {I O : Type*} [DecidableEq I] (L : List I)
    (k : (I → Bool) → O) (x : I → Bool) :
    ∃ y : I → Bool, (∀ j ∈ L, y j = x j) ∧ (queryListTree L k).eval x = k y := by
  induction L generalizing k with
  | nil => exact ⟨fun _ ↦ false, by simp, rfl⟩
  | cons i L ih =>
    obtain ⟨y, hy, heval⟩ := ih (fun z ↦ k (Function.update z i (x i)))
    refine ⟨Function.update y i (x i), ?_, ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst hji; exact Function.update_self _ _ _
      · rcases List.mem_cons.mp hj with rfl | hjL
        · exact (hji rfl).elim
        · rw [Function.update_of_ne hji, hy j hjL]
    · simpa [queryListTree] using heval

private lemma eval_queryListTree_of_eq_on {I O : Type*} [DecidableEq I] (L : List I)
    (k : (I → Bool) → O) (x : I → Bool)
    (hk : ∀ y : I → Bool, (∀ j ∈ L, y j = x j) → k y = k x) :
    (queryListTree L k).eval x = k x := by
  obtain ⟨y, hy, heval⟩ := exists_eval_queryListTree L k x
  exact heval.trans (hk y hy)

/-- Dense-graph adjacency oracle mapping an ordered vertex pair `(u, v) : V × V` to `true` if
`G.Adj u v` and `false` otherwise. -/
noncomputable def adjOracle {V : Type u} (G : SimpleGraph V) (p : V × V) : Bool := by
  classical
  exact decide (G.Adj p.1 p.2)

@[simp, grind =]
lemma adjOracle_apply_eq_true_iff {V : Type u} (G : SimpleGraph V) (p : V × V) :
    adjOracle G p = true ↔ G.Adj p.1 p.2 := by
  classical
  unfold adjOracle; simp

@[simp, grind =]
lemma adjOracle_apply_eq_false_iff {V : Type u} (G : SimpleGraph V) (p : V × V) :
    adjOracle G p = false ↔ ¬ G.Adj p.1 p.2 := by
  classical
  unfold adjOracle; simp

/-- Randomized query algorithm in the dense-graph adjacency-matrix model on vertex type `V`,
represented as a finite probability distribution over deterministic Boolean decision trees
querying ordered vertex pairs in `V × V`. -/
structure DenseGraphAlg (V : Type u) where
  /-- Number of random seeds in the support. -/
  numSeeds : ℕ
  /-- Probability weight assigned to each random seed. -/
  prob : Fin numSeeds → ℝ
  /-- Proof that `prob` is a probability weight vector on `Fin numSeeds`. -/
  isProbVec_prob : IsProbVec prob
  /-- Deterministic adjacency-pair decision tree executed under each seed. -/
  tree : Fin numSeeds → DTree (V × V) Bool Bool

/-- Deterministic constant-output dense-graph algorithm making zero queries. -/
def DenseGraphAlg.const {V : Type u} (b : Bool) : DenseGraphAlg V where
  numSeeds := 1
  prob := fun _ ↦ 1
  isProbVec_prob := ⟨fun _ ↦ zero_le_one, by simp⟩
  tree := fun _ ↦ DTree.leaf b

/-- Constructs a `QueryComplexity.DenseGraphAlg` from a probability distribution over an
arbitrary finite seed type `S` by reindexing along `Fintype.equivFin S`. -/
noncomputable def DenseGraphAlg.ofFintype {V : Type u} {S : Type*} [Fintype S]
    (p : S → ℝ) (hp : IsProbVec p) (T : S → DTree (V × V) Bool Bool) : DenseGraphAlg V where
  numSeeds := Fintype.card S
  prob := fun i ↦ p ((Fintype.equivFin S).symm i)
  isProbVec_prob := ⟨fun _ ↦ hp.nonneg _, by
    rw [Equiv.sum_comp (Fintype.equivFin S).symm, hp.sum_eq_one]⟩
  tree := fun i ↦ T ((Fintype.equivFin S).symm i)

/-- Worst-case deterministic query depth across all random seeds of `A`. -/
def DenseGraphAlg.queryComplexity {V : Type u} (A : DenseGraphAlg V) : ℕ :=
  Finset.univ.sup fun s ↦ (A.tree s).depth

lemma DenseGraphAlg.queryComplexity_def {V : Type u} (A : DenseGraphAlg V) :
    A.queryComplexity = Finset.univ.sup fun s ↦ (A.tree s).depth := by
  unfold DenseGraphAlg.queryComplexity; rfl

/-- Along every seed `s` and input graph `G`, the path query cost is bounded by
`A.queryComplexity`. -/
lemma DenseGraphAlg.cost_le_queryComplexity {V : Type u} (A : DenseGraphAlg V)
    (s : Fin A.numSeeds) (G : SimpleGraph V) :
    (A.tree s).cost (adjOracle G) ≤ A.queryComplexity := by
  rw [A.queryComplexity_def]
  exact (cost_le_depth (A.tree s) (adjOracle G)).trans
    (Finset.le_sup (f := fun r ↦ (A.tree r).depth) (Finset.mem_univ s))

@[simp, grind =]
lemma DenseGraphAlg.queryComplexity_const {V : Type u} (b : Bool) :
    (DenseGraphAlg.const (V := V) b).queryComplexity = 0 := by
  simp [DenseGraphAlg.queryComplexity, DenseGraphAlg.const]

lemma DenseGraphAlg.queryComplexity_ofFintype_le {V : Type u} {S : Type*} [Fintype S]
    {p : S → ℝ} (hp : IsProbVec p) {T : S → DTree (V × V) Bool Bool} {q : ℕ}
    (hq : ∀ s : S, (T s).depth ≤ q) :
    (DenseGraphAlg.ofFintype p hp T).queryComplexity ≤ q := by
  unfold DenseGraphAlg.queryComplexity DenseGraphAlg.ofFintype
  exact Finset.sup_le fun _ _ ↦ hq _

/-- Acceptance probability of a randomized dense-graph algorithm `A` on `G : SimpleGraph V`. -/
noncomputable def DenseGraphAlg.acceptProb {V : Type u} (A : DenseGraphAlg V)
    (G : SimpleGraph V) : ℝ :=
  ∑ s : Fin A.numSeeds, if (A.tree s).eval (adjOracle G) = true then A.prob s else 0

lemma DenseGraphAlg.acceptProb_def {V : Type u} (A : DenseGraphAlg V) (G : SimpleGraph V) :
    A.acceptProb G =
      ∑ s : Fin A.numSeeds, if (A.tree s).eval (adjOracle G) = true then A.prob s else 0 := by
  unfold DenseGraphAlg.acceptProb; rfl

/-- Rejection probability of a randomized dense-graph algorithm `A` on `G : SimpleGraph V`. -/
noncomputable def DenseGraphAlg.rejectProb {V : Type u} (A : DenseGraphAlg V)
    (G : SimpleGraph V) : ℝ :=
  ∑ s : Fin A.numSeeds, if (A.tree s).eval (adjOracle G) = false then A.prob s else 0

lemma DenseGraphAlg.rejectProb_def {V : Type u} (A : DenseGraphAlg V) (G : SimpleGraph V) :
    A.rejectProb G =
      ∑ s : Fin A.numSeeds, if (A.tree s).eval (adjOracle G) = false then A.prob s else 0 := by
  unfold DenseGraphAlg.rejectProb; rfl

lemma DenseGraphAlg.acceptProb_nonneg {V : Type u} (A : DenseGraphAlg V) (G : SimpleGraph V) :
    0 ≤ A.acceptProb G := by
  rw [acceptProb_def]
  exact Finset.sum_nonneg fun s _ ↦ by
    split_ifs <;> [exact A.isProbVec_prob.nonneg s; exact le_rfl]

lemma DenseGraphAlg.rejectProb_nonneg {V : Type u} (A : DenseGraphAlg V) (G : SimpleGraph V) :
    0 ≤ A.rejectProb G := by
  rw [rejectProb_def]
  exact Finset.sum_nonneg fun s _ ↦ by
    split_ifs <;> [exact A.isProbVec_prob.nonneg s; exact le_rfl]

lemma DenseGraphAlg.acceptProb_add_rejectProb {V : Type u} (A : DenseGraphAlg V)
    (G : SimpleGraph V) : A.acceptProb G + A.rejectProb G = 1 := by
  rw [acceptProb_def, rejectProb_def, ← Finset.sum_add_distrib]
  have hpoint : ∀ s : Fin A.numSeeds,
      (if (A.tree s).eval (adjOracle G) = true then A.prob s else 0) +
        (if (A.tree s).eval (adjOracle G) = false then A.prob s else 0) = A.prob s := by
    intro s; cases (A.tree s).eval (adjOracle G) <;> simp
  simp_rw [hpoint]; exact A.isProbVec_prob.sum_eq_one

lemma DenseGraphAlg.acceptProb_le_one {V : Type u} (A : DenseGraphAlg V) (G : SimpleGraph V) :
    A.acceptProb G ≤ 1 := by linarith [A.acceptProb_add_rejectProb G, A.rejectProb_nonneg G]

lemma DenseGraphAlg.rejectProb_le_one {V : Type u} (A : DenseGraphAlg V) (G : SimpleGraph V) :
    A.rejectProb G ≤ 1 := by linarith [A.acceptProb_add_rejectProb G, A.acceptProb_nonneg G]

lemma DenseGraphAlg.two_div_three_le_rejectProb_iff {V : Type u} (A : DenseGraphAlg V)
    (G : SimpleGraph V) : 2 / 3 ≤ A.rejectProb G ↔ A.acceptProb G ≤ 1 / 3 := by
  have h := A.acceptProb_add_rejectProb G
  constructor <;> intro hle <;> linarith

@[simp, grind =]
lemma DenseGraphAlg.acceptProb_const_true {V : Type u} (G : SimpleGraph V) :
    (DenseGraphAlg.const true).acceptProb G = 1 := by
  simp [DenseGraphAlg.acceptProb, DenseGraphAlg.const]; rfl

@[simp, grind =]
lemma DenseGraphAlg.acceptProb_const_false {V : Type u} (G : SimpleGraph V) :
    (DenseGraphAlg.const false).acceptProb G = 0 := by
  simp [DenseGraphAlg.acceptProb, DenseGraphAlg.const]

@[simp, grind =]
lemma DenseGraphAlg.rejectProb_const_true {V : Type u} (G : SimpleGraph V) :
    (DenseGraphAlg.const true).rejectProb G = 0 := by
  simp [DenseGraphAlg.rejectProb, DenseGraphAlg.const]

@[simp, grind =]
lemma DenseGraphAlg.rejectProb_const_false {V : Type u} (G : SimpleGraph V) :
    (DenseGraphAlg.const false).rejectProb G = 1 := by
  simp [DenseGraphAlg.rejectProb, DenseGraphAlg.const]; rfl

lemma DenseGraphAlg.acceptProb_ofFintype {V : Type u} {S : Type*} [Fintype S]
    (p : S → ℝ) (hp : IsProbVec p) (T : S → DTree (V × V) Bool Bool) (G : SimpleGraph V) :
    (DenseGraphAlg.ofFintype p hp T).acceptProb G =
      ∑ s : S, if (T s).eval (adjOracle G) = true then p s else 0 := by
  unfold DenseGraphAlg.acceptProb DenseGraphAlg.ofFintype
  exact Equiv.sum_comp (Fintype.equivFin S).symm
    (fun s ↦ if (T s).eval (adjOracle G) = true then p s else 0)

lemma DenseGraphAlg.rejectProb_ofFintype {V : Type u} {S : Type*} [Fintype S]
    (p : S → ℝ) (hp : IsProbVec p) (T : S → DTree (V × V) Bool Bool) (G : SimpleGraph V) :
    (DenseGraphAlg.ofFintype p hp T).rejectProb G =
      ∑ s : S, if (T s).eval (adjOracle G) = false then p s else 0 := by
  unfold DenseGraphAlg.rejectProb DenseGraphAlg.ofFintype
  exact Equiv.sum_comp (Fintype.equivFin S).symm
    (fun s ↦ if (T s).eval (adjOracle G) = false then p s else 0)

/-- An `ε`-property tester for `P` on `V` accepts graphs satisfying `P` with probability at
least `2 / 3` and rejects graphs `ε`-far from `P` with probability at least `2 / 3`. -/
def IsGraphTester {V : Type u} [Fintype V] (P : SimpleGraph V → Prop) (ε : ℝ)
    (A : DenseGraphAlg V) : Prop :=
  (∀ G, P G → 2 / 3 ≤ A.acceptProb G) ∧
    (∀ G, SimpleGraph.IsEpsFar P ε G → 2 / 3 ≤ A.rejectProb G)

lemma isGraphTester_def {V : Type u} [Fintype V] (P : SimpleGraph V → Prop) (ε : ℝ)
    (A : DenseGraphAlg V) :
    IsGraphTester P ε A =
      ((∀ G, P G → 2 / 3 ≤ A.acceptProb G) ∧
        (∀ G, SimpleGraph.IsEpsFar P ε G → 2 / 3 ≤ A.rejectProb G)) := by
  unfold IsGraphTester; rfl

lemma isGraphTester_iff {V : Type u} [Fintype V] {P : SimpleGraph V → Prop} {ε : ℝ}
    {A : DenseGraphAlg V} :
    IsGraphTester P ε A ↔
      (∀ G, P G → 2 / 3 ≤ A.acceptProb G) ∧
        (∀ G, SimpleGraph.IsEpsFar P ε G → 2 / 3 ≤ A.rejectProb G) := by
  unfold IsGraphTester; rfl

/-- An `(ε₁, ε₂)`-tolerant tester for `P` on `V` accepts graphs `ε₁`-close to `P` with
probability at least `2 / 3` and rejects graphs `ε₂`-far from `P` with probability at least
`2 / 3`. -/
def IsTolerantGraphTester {V : Type u} [Fintype V] (P : SimpleGraph V → Prop) (ε₁ ε₂ : ℝ)
    (A : DenseGraphAlg V) : Prop :=
  (∀ G, SimpleGraph.IsEpsClose P ε₁ G → 2 / 3 ≤ A.acceptProb G) ∧
    (∀ G, SimpleGraph.IsEpsFar P ε₂ G → 2 / 3 ≤ A.rejectProb G)

lemma isTolerantGraphTester_def {V : Type u} [Fintype V] (P : SimpleGraph V → Prop)
    (ε₁ ε₂ : ℝ) (A : DenseGraphAlg V) :
    IsTolerantGraphTester P ε₁ ε₂ A =
      ((∀ G, SimpleGraph.IsEpsClose P ε₁ G → 2 / 3 ≤ A.acceptProb G) ∧
        (∀ G, SimpleGraph.IsEpsFar P ε₂ G → 2 / 3 ≤ A.rejectProb G)) := by
  unfold IsTolerantGraphTester; rfl

lemma isTolerantGraphTester_iff {V : Type u} [Fintype V] {P : SimpleGraph V → Prop}
    {ε₁ ε₂ : ℝ} {A : DenseGraphAlg V} :
    IsTolerantGraphTester P ε₁ ε₂ A ↔
      (∀ G, SimpleGraph.IsEpsClose P ε₁ G → 2 / 3 ≤ A.acceptProb G) ∧
        (∀ G, SimpleGraph.IsEpsFar P ε₂ G → 2 / 3 ≤ A.rejectProb G) := by
  unfold IsTolerantGraphTester; rfl

/-- Constant-query testability of a graph predicate `P` across all finite vertex types in
`Type u`: for every `ε > 0`, there exists a query bound `q` independent of `|V|`. -/
def IsGraphTestable (P : ∀ ⦃V : Type u⦄ [Fintype V], SimpleGraph V → Prop) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ q : ℕ, ∀ (V : Type u) [Fintype V],
    ∃ A : DenseGraphAlg V, A.queryComplexity ≤ q ∧ IsGraphTester (P (V := V)) ε A

lemma isGraphTestable_def (P : ∀ ⦃V : Type u⦄ [Fintype V], SimpleGraph V → Prop) :
    IsGraphTestable P =
      (∀ ⦃ε : ℝ⦄, 0 < ε → ∃ q : ℕ, ∀ (V : Type u) [Fintype V],
        ∃ A : DenseGraphAlg V, A.queryComplexity ≤ q ∧ IsGraphTester (P (V := V)) ε A) := by
  unfold IsGraphTestable; rfl

lemma isGraphTestable_iff {P : ∀ ⦃V : Type u⦄ [Fintype V], SimpleGraph V → Prop} :
    IsGraphTestable P ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ q : ℕ, ∀ (V : Type u) [Fintype V],
        ∃ A : DenseGraphAlg V, A.queryComplexity ≤ q ∧ IsGraphTester (P (V := V)) ε A := by
  unfold IsGraphTestable; rfl

/-- Constant-query tolerant testability of a graph predicate `P` across all finite vertex types
in `Type u`: for every `0 ≤ ε₁ < ε₂`, there exists a query bound `q` independent of `|V|`. -/
def IsTolerantGraphTestable (P : ∀ ⦃V : Type u⦄ [Fintype V], SimpleGraph V → Prop) : Prop :=
  ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 ≤ ε₁ → ε₁ < ε₂ → ∃ q : ℕ, ∀ (V : Type u) [Fintype V],
    ∃ A : DenseGraphAlg V, A.queryComplexity ≤ q ∧ IsTolerantGraphTester (P (V := V)) ε₁ ε₂ A

lemma isTolerantGraphTestable_def (P : ∀ ⦃V : Type u⦄ [Fintype V], SimpleGraph V → Prop) :
    IsTolerantGraphTestable P =
      (∀ ⦃ε₁ ε₂ : ℝ⦄, 0 ≤ ε₁ → ε₁ < ε₂ → ∃ q : ℕ, ∀ (V : Type u) [Fintype V],
        ∃ A : DenseGraphAlg V,
          A.queryComplexity ≤ q ∧ IsTolerantGraphTester (P (V := V)) ε₁ ε₂ A) := by
  unfold IsTolerantGraphTestable; rfl

lemma isTolerantGraphTestable_iff {P : ∀ ⦃V : Type u⦄ [Fintype V], SimpleGraph V → Prop} :
    IsTolerantGraphTestable P ↔
      ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 ≤ ε₁ → ε₁ < ε₂ → ∃ q : ℕ, ∀ (V : Type u) [Fintype V],
        ∃ A : DenseGraphAlg V,
          A.queryComplexity ≤ q ∧ IsTolerantGraphTester (P (V := V)) ε₁ ε₂ A := by
  unfold IsTolerantGraphTestable; rfl

lemma IsTolerantGraphTestable.isGraphTestable
    {P : ∀ ⦃V : Type u⦄ [Fintype V], SimpleGraph V → Prop}
    (htol : IsTolerantGraphTestable P) : IsGraphTestable P := by
  rw [isGraphTestable_iff]
  intro ε hε
  obtain ⟨q, hq⟩ := isTolerantGraphTestable_iff.mp htol le_rfl hε
  refine ⟨q, fun V _ ↦ ?_⟩
  obtain ⟨A, hAq, hAtol⟩ := hq V
  rw [isTolerantGraphTester_iff] at hAtol
  exact ⟨A, hAq, isGraphTester_iff.mpr
    ⟨fun G hPG ↦ hAtol.1 G (SimpleGraph.IsEpsClose.of_prop le_rfl hPG), hAtol.2⟩⟩

private def graphOfOracle {V : Type u} (x : V × V → Bool) : SimpleGraph V where
  Adj u v := u ≠ v ∧ x (u, v) = true ∧ x (v, u) = true
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

private lemma graphOfOracle_adjOracle {V : Type u} (G : SimpleGraph V) :
    graphOfOracle (adjOracle G) = G := by
  ext u v
  simp only [graphOfOracle, adjOracle_apply_eq_true_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨G.ne_of_adj h, h, h.symm⟩⟩

/-- Deterministic dense-graph algorithm querying every ordered vertex pair in `V × V` (`≤ |V|^2`
queries), reconstructing `G` exactly, and returning `decide (P G)`. -/
noncomputable def exactGraphAlg {V : Type u} [Fintype V]
    (P : SimpleGraph V → Prop) : DenseGraphAlg V := by
  classical
  exact
    { numSeeds := 1
      prob := fun _ ↦ 1
      isProbVec_prob := ⟨fun _ ↦ zero_le_one, by simp⟩
      tree := fun _ ↦
        queryListTree (Finset.univ : Finset (V × V)).toList fun x ↦ decide (P (graphOfOracle x)) }

/-- The exact reconstruction algorithm uses at most `|V|^2` queries. -/
lemma queryComplexity_exactGraphAlg_le {V : Type u} [Fintype V] (P : SimpleGraph V → Prop) :
    (exactGraphAlg P).queryComplexity ≤ (Fintype.card V) ^ 2 := by
  classical
  unfold exactGraphAlg DenseGraphAlg.queryComplexity
  refine Finset.sup_le fun _ _ ↦ (depth_queryListTree_le _ _).trans ?_
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, sq]

private lemma eval_exactGraphAlg_tree_iff {V : Type u} [Fintype V] (P : SimpleGraph V → Prop)
    (G : SimpleGraph V) :
    ((exactGraphAlg P).tree ⟨0, Nat.zero_lt_one⟩).eval (adjOracle G) = true ↔ P G := by
  classical
  unfold exactGraphAlg
  have heval := eval_queryListTree_of_eq_on (Finset.univ : Finset (V × V)).toList
    (fun x ↦ decide (P (graphOfOracle x))) (adjOracle G) fun y hy ↦ by
      have hyx : y = adjOracle G :=
        funext fun p ↦ hy p (Finset.mem_toList.mpr (Finset.mem_univ p))
      rw [hyx]
  dsimp only
  rw [heval, graphOfOracle_adjOracle, decide_eq_true_iff]

/-- When `P G` holds, `QueryComplexity.exactGraphAlg` accepts `G` with probability `1`. -/
lemma acceptProb_exactGraphAlg_of_pos {V : Type u} [Fintype V] {P : SimpleGraph V → Prop}
    {G : SimpleGraph V} (hG : P G) : (exactGraphAlg P).acceptProb G = 1 := by
  have heval : ((exactGraphAlg P).tree ⟨0, Nat.zero_lt_one⟩).eval (adjOracle G) = true :=
    (eval_exactGraphAlg_tree_iff P G).mpr hG
  have hnum : (exactGraphAlg P).numSeeds = 1 := by unfold exactGraphAlg; rfl
  have hprob : (exactGraphAlg P).prob ⟨0, hnum ▸ Nat.zero_lt_one⟩ = 1 := by
    unfold exactGraphAlg; rfl
  rw [DenseGraphAlg.acceptProb_def]
  have hsum : ∀ (n : ℕ) (hn : n = 1) (f : Fin n → ℝ),
      ∑ s : Fin n, f s = f ⟨0, hn ▸ Nat.zero_lt_one⟩ := by
    rintro _ rfl f; exact Fin.sum_univ_one f
  rw [hsum _ hnum, heval]; simp [hprob]

/-- When `¬ P G` holds, `QueryComplexity.exactGraphAlg` rejects `G` with probability `1`. -/
lemma rejectProb_exactGraphAlg_of_neg {V : Type u} [Fintype V] {P : SimpleGraph V → Prop}
    {G : SimpleGraph V} (hG : ¬ P G) : (exactGraphAlg P).rejectProb G = 1 := by
  have heval : ((exactGraphAlg P).tree ⟨0, Nat.zero_lt_one⟩).eval (adjOracle G) = false :=
    Bool.eq_false_iff.mpr fun ht ↦ hG ((eval_exactGraphAlg_tree_iff P G).mp ht)
  have hnum : (exactGraphAlg P).numSeeds = 1 := by unfold exactGraphAlg; rfl
  have hprob : (exactGraphAlg P).prob ⟨0, hnum ▸ Nat.zero_lt_one⟩ = 1 := by
    unfold exactGraphAlg; rfl
  rw [DenseGraphAlg.rejectProb_def]
  have hsum : ∀ (n : ℕ) (hn : n = 1) (f : Fin n → ℝ),
      ∑ s : Fin n, f s = f ⟨0, hn ▸ Nat.zero_lt_one⟩ := by
    rintro _ rfl f; exact Fin.sum_univ_one f
  rw [hsum _ hnum, heval]; simp [hprob]

/-- **Eventual Tolerant-Reduction Criterion**: if for every `ε > 0` there exist a threshold `N₀`,
parameters `0 ≤ ε₁ < ε₂`, a query bound `q₀`, and an auxiliary predicate `Q` such that on all
vertex sets with `N₀ ≤ |V|` there is a `(Q, ε₁, ε₂)`-tolerant tester of query complexity `≤ q₀`
separating `P` (`ε₁`-close to `Q`) from `IsEpsFar P ε` (`ε₂`-far from `Q`), then `P` is
constant-query testable (using `exactGraphAlg` on small graphs with `|V| < N₀`). -/
theorem isGraphTestable_of_eventually_reduces_to_tolerant
    {P : ∀ ⦃V : Type u⦄ [Fintype V], SimpleGraph V → Prop}
    (hred : ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ (N₀ : ℕ) (ε₁ ε₂ : ℝ) (q₀ : ℕ) (Q : ∀ ⦃V : Type u⦄ [Fintype V], SimpleGraph V → Prop),
        0 ≤ ε₁ ∧ ε₁ < ε₂ ∧
        ∀ (V : Type u) [Fintype V], N₀ ≤ Fintype.card V →
          (∃ A : DenseGraphAlg V, A.queryComplexity ≤ q₀ ∧
            IsTolerantGraphTester (Q (V := V)) ε₁ ε₂ A) ∧
          (∀ G : SimpleGraph V, P G → SimpleGraph.IsEpsClose (Q (V := V)) ε₁ G) ∧
          (∀ G : SimpleGraph V, SimpleGraph.IsEpsFar (P (V := V)) ε G →
            SimpleGraph.IsEpsFar (Q (V := V)) ε₂ G)) :
    IsGraphTestable P := by
  rw [isGraphTestable_iff]
  intro ε hε
  obtain ⟨N₀, ε₁, ε₂, q₀, Q, _, _, hlarge⟩ := hred hε
  refine ⟨max (N₀ ^ 2) q₀, fun V _ ↦ ?_⟩
  by_cases hcard : N₀ ≤ Fintype.card V
  · obtain ⟨⟨A, hAq, hAtol⟩, hclose, hfar⟩ := hlarge V hcard
    rw [isTolerantGraphTester_iff] at hAtol
    exact ⟨A, hAq.trans (le_max_right _ _), isGraphTester_iff.mpr
      ⟨fun G hPG ↦ hAtol.1 G (hclose G hPG), fun G hFG ↦ hAtol.2 G (hfar G hFG)⟩⟩
  · push Not at hcard
    refine ⟨exactGraphAlg (P (V := V)), ?_, isGraphTester_iff.mpr ⟨?_, ?_⟩⟩
    · exact (queryComplexity_exactGraphAlg_le _).trans
        ((Nat.pow_le_pow_left hcard.le 2).trans (le_max_left _ _))
    · intro G hPG; rw [acceptProb_exactGraphAlg_of_pos hPG]; norm_num
    · intro G hFG
      have hnP : ¬ P G := fun hPG ↦ by
        have := SimpleGraph.isEpsFar_iff.mp hFG G hPG
        rw [SimpleGraph.graphEditDist_self] at this; linarith
      rw [rejectProb_exactGraphAlg_of_neg hnP]; norm_num

end QueryComplexity

/-! ### Part 3: Standard-Lean-Axiom Testability Theorems -/

namespace SimpleGraph

private lemma one_add_mul_le_pow_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    1 + (n : ℝ) * a ≤ (1 + a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast; rw [pow_succ]
    have hmul : (1 + (n : ℝ) * a) * (1 + a) ≤ (1 + a) ^ n * (1 + a) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [sq_nonneg a]

private lemma card_filter_injective_hom {W : Type w} {V : Type u} [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(Finset.univ.filter fun f : W → V ↦
        Function.Injective f ∧ ∀ a b : W, H.Adj a b → G.Adj (f a) (f b)) =
      G.labelledCopyCount H := by
  rw [← card_injective_hom_eq_labelledCopyCount H G, Nat.card_eq_fintype_card,
    ← Fintype.card_coe]
  let e : {f : W → V // f ∈ Finset.univ.filter fun f : W → V ↦
      Function.Injective f ∧ ∀ a b : W, H.Adj a b → G.Adj (f a) (f b)} ≃
      {φ : H →g G // Function.Injective φ} :=
    { toFun := fun ⟨f, hf⟩ ↦
        have h := (Finset.mem_filter.mp hf).2
        ⟨⟨f, fun {a b} hab ↦ h.2 a b hab⟩, h.1⟩
      invFun := fun ⟨φ, hφ⟩ ↦
        ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ, fun _ _ hab ↦ φ.map_rel hab⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Fintype.card_congr e

/-- **Alon–Duke–Lefmann–Rödl–Yuster Subgraph-Freeness Testability**: for every finite simple
graph `H`, subgraph-freeness `H.Free` is constant-query testable in the dense-graph model. -/
theorem isGraphTestable_free.{u₁, w₁} {W : Type w₁} [Finite W] (H : SimpleGraph W) :
    QueryComplexity.IsGraphTestable.{u₁} (fun ⦃_V⦄ _ G ↦ H.Free G) := by
  classical
  cases nonempty_fintype W
  rw [QueryComplexity.isGraphTestable_iff]
  intro ε hε
  by_cases hEmptyW : IsEmpty W
  · refine ⟨0, fun V _ ↦ ⟨QueryComplexity.DenseGraphAlg.const false, by simp,
      QueryComplexity.isGraphTester_iff.mpr ⟨?_, fun _ _ ↦ by simp; norm_num⟩⟩⟩
    intro G hfree; exfalso
    exact hfree ⟨⟨⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩, fun a ↦ isEmptyElim a⟩⟩
  · rw [not_isEmpty_iff] at hEmptyW
    by_cases hEdge : ∃ a b : W, H.Adj a b
    · obtain ⟨δ, hδ, hrem⟩ := graph_removal.{u₁, w₁} H hEdge hε
      obtain ⟨t₀, ht₀⟩ := exists_nat_gt (2 / δ)
      let t : ℕ := t₀ + 1
      refine ⟨t * (Fintype.card W) ^ 2, fun V _ ↦ ?_⟩
      by_cases hEmptyV : IsEmpty V
      · refine ⟨QueryComplexity.DenseGraphAlg.const true, by simp,
          QueryComplexity.isGraphTester_iff.mpr ⟨fun _ _ ↦ by simp; norm_num, ?_⟩⟩
        intro G hfar; exfalso
        have hfree : H.Free G := fun ⟨f⟩ ↦ isEmptyElim (f hEmptyW.some)
        have := isEpsFar_iff.mp hfar G hfree
        rw [graphEditDist_self] at this; linarith
      · rw [not_isEmpty_iff] at hEmptyV
        let S := Fin t → (W → V)
        let p : S → ℝ := fun _ ↦ (Fintype.card S : ℝ)⁻¹
        have hp : QueryComplexity.IsProbVec p := QueryComplexity.isProbVec_unif
        let L : S → List (V × V) := fun s ↦
          (Finset.univ : Finset (Fin t × W × W)).toList.map fun q ↦ (s q.1 q.2.1, s q.1 q.2.2)
        let k : S → (V × V → Bool) → Bool := fun s x ↦
          decide (∀ r : Fin t,
            ¬ (Function.Injective (s r) ∧ ∀ a b : W, H.Adj a b → x (s r a, s r b) = true))
        let T : S → QueryComplexity.DTree (V × V) Bool Bool := fun s ↦
          QueryComplexity.queryListTree (L s) (k s)
        have heval : ∀ (s : S) (G : SimpleGraph V),
            (T s).eval (QueryComplexity.adjOracle G) =
              decide (∀ r : Fin t,
                ¬ (Function.Injective (s r) ∧ ∀ a b : W, H.Adj a b → G.Adj (s r a) (s r b))) := by
          intro s G
          have h1 := QueryComplexity.eval_queryListTree_of_eq_on (L s) (k s)
            (QueryComplexity.adjOracle G) fun y hy ↦ by
              dsimp only [k]
              congr 1
              refine propext (forall_congr' fun r ↦ not_congr (and_congr_right fun _ ↦
                forall_congr' fun a ↦ forall_congr' fun b ↦ forall_congr' fun _ ↦ ?_))
              exact iff_of_eq (congrArg (· = true) (hy _ (List.mem_map.mpr
                ⟨(r, a, b), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)))
          rw [show (T s).eval (QueryComplexity.adjOracle G) = k s (QueryComplexity.adjOracle G)
            from h1]
          simp only [k, QueryComplexity.adjOracle_apply_eq_true_iff]
        refine ⟨QueryComplexity.DenseGraphAlg.ofFintype p hp T, ?_,
          QueryComplexity.isGraphTester_iff.mpr ⟨?_, ?_⟩⟩
        · refine QueryComplexity.DenseGraphAlg.queryComplexity_ofFintype_le hp fun s ↦ ?_
          refine (QueryComplexity.depth_queryListTree_le _ _).trans ?_
          rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
            Fintype.card_prod, Fintype.card_fin, sq]
        · intro G hfree
          rw [QueryComplexity.DenseGraphAlg.acceptProb_ofFintype]
          have hall : ∀ s : S, (T s).eval (QueryComplexity.adjOracle G) = true := by
            intro s; rw [heval s G, decide_eq_true_iff]
            rintro r ⟨hinj, hhom⟩
            exact hfree ⟨⟨⟨s r, fun {a b} hab ↦ hhom a b hab⟩, hinj⟩⟩
          simp_rw [hall, ite_true]; linarith [hp.sum_eq_one]
        · intro G hfar
          rw [QueryComplexity.DenseGraphAlg.two_div_three_le_rejectProb_iff,
            QueryComplexity.DenseGraphAlg.acceptProb_ofFintype]
          have hcopy_gt : δ * (Fintype.card V : ℝ) ^ Fintype.card W <
              (G.labelledCopyCount H : ℝ) := by
            by_contra hle; push Not at hle
            obtain ⟨G', _, hG'le, hdel, hG'free⟩ := hrem G hle
            have hclose : IsEpsClose (fun G₀ : SimpleGraph V ↦ H.Free G₀) ε G := by
              rw [isEpsClose_iff]
              refine ⟨G', hG'free, (graphEditDist_le_labeledEditEdges_div G G').trans ?_⟩
              have hpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
              rwa [div_le_iff₀ hpos, labeledEditEdges_of_le hG'le]
            exact isEpsFar_iff_not_isEpsClose.mp hfar hclose
          let good : (W → V) → Prop := fun f ↦
            Function.Injective f ∧ ∀ a b : W, H.Adj a b → G.Adj (f a) (f b)
          let B : Finset (W → V) := Finset.univ.filter fun f ↦ ¬ good f
          let C : Finset (W → V) := Finset.univ.filter fun f ↦ good f
          have hBC : #B + #C = Fintype.card (W → V) := by
            rw [← Finset.card_univ]
            exact add_comm #C #B ▸ Finset.card_filter_add_card_filter_not _
          have hC : #C = G.labelledCopyCount H := card_filter_injective_hom H G
          have hevalG : ∀ s : S,
              ((T s).eval (QueryComplexity.adjOracle G) = true) ↔
                s ∈ Fintype.piFinset fun _ : Fin t ↦ B := by
            intro s
            rw [heval s G, decide_eq_true_iff, Fintype.mem_piFinset]
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, good]
          simp_rw [hevalG]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin,
            nsmul_eq_mul]
          have hcardS : Fintype.card S = (Fintype.card (W → V)) ^ t := by simp [S]
          let M : ℝ := (Fintype.card (W → V) : ℝ)
          have hM_eq : M = (Fintype.card V : ℝ) ^ Fintype.card W := by simp [M]
          have hM_pos : 0 < M := by rw [hM_eq]; positivity
          have hB_lt : (#B : ℝ) < (1 - δ) * M := by
            have hsumR : (#B : ℝ) + (#C : ℝ) = M := by
              dsimp only [M]; exact_mod_cast hBC
            rw [hC] at hsumR; rw [← hM_eq] at hcopy_gt; linarith
          have h1mδ_pos : 0 < 1 - δ := by
            have hB_nn : (0 : ℝ) ≤ #B := Nat.cast_nonneg _; nlinarith
          have hratio_le : (#B : ℝ) / M ≤ 1 - δ := (div_le_iff₀ hM_pos).mpr hB_lt.le
          change ((#B ^ t : ℕ) : ℝ) * (Fintype.card S : ℝ)⁻¹ ≤ 1 / 3
          have hp_rew : ((#B ^ t : ℕ) : ℝ) * (Fintype.card S : ℝ)⁻¹ = ((#B : ℝ) / M) ^ t := by
            rw [hcardS, Nat.cast_pow, Nat.cast_pow, div_pow, div_eq_mul_inv]
          rw [hp_rew]
          have hpow_le : ((#B : ℝ) / M) ^ t ≤ (1 - δ) ^ t :=
            pow_le_pow_left₀ (by positivity) hratio_le t
          have hbern : 1 + (t : ℝ) * δ ≤ (1 + δ) ^ t := one_add_mul_le_pow_nonneg hδ.le t
          have hprod_le : (1 + (t : ℝ) * δ) * (1 - δ) ^ t ≤ 1 := by
            calc
              (1 + (t : ℝ) * δ) * (1 - δ) ^ t ≤ (1 + δ) ^ t * (1 - δ) ^ t :=
                mul_le_mul_of_nonneg_right hbern (pow_nonneg h1mδ_pos.le t)
              _ = (1 - δ ^ 2) ^ t := by rw [← mul_pow]; ring_nf
              _ ≤ 1 ^ t := pow_le_pow_left₀ (by nlinarith) (by nlinarith [sq_nonneg δ]) t
              _ = 1 := one_pow t
          have ht_ge : 2 / δ ≤ (t : ℝ) := by
            have htcast : (t : ℝ) = (t₀ : ℝ) + 1 := by exact_mod_cast rfl
            linarith
          have htd_ge : 3 ≤ 1 + (t : ℝ) * δ := by
            have := (div_le_iff₀ hδ).mp ht_ge; linarith
          have h3 : 3 * (1 - δ) ^ t ≤ 1 :=
            (mul_le_mul_of_nonneg_right htd_ge (pow_nonneg h1mδ_pos.le t)).trans hprod_le
          linarith
    · push Not at hEdge
      refine ⟨0, fun V _ ↦
        ⟨QueryComplexity.DenseGraphAlg.const (decide (Fintype.card V < Fintype.card W)),
          by simp, QueryComplexity.isGraphTester_iff.mpr ⟨?_, ?_⟩⟩⟩
      · intro G hfree
        have hlt : Fintype.card V < Fintype.card W := by
          by_contra hge; push Not at hge
          obtain ⟨f⟩ := Function.Embedding.nonempty_iff_card_le.mpr hge
          exact hfree ⟨⟨⟨f, fun {a b} hab ↦ (hEdge a b hab).elim⟩, f.injective⟩⟩
        rw [decide_eq_true hlt, QueryComplexity.DenseGraphAlg.acceptProb_const_true]; norm_num
      · intro G hfar
        by_cases hlt : Fintype.card V < Fintype.card W
        · exfalso
          have hfree : H.Free G := fun ⟨f⟩ ↦
            not_le_of_gt hlt (Fintype.card_le_of_injective f f.injective)
          have := isEpsFar_iff.mp hfar G hfree
          rw [graphEditDist_self] at this; linarith
        · rw [decide_eq_false hlt, QueryComplexity.DenseGraphAlg.rejectProb_const_false]
          norm_num

private lemma card_filter_adjOracle_eq_two_mul_edgeFinset {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(Finset.univ.filter fun p : V × V ↦ QueryComplexity.adjOracle G p = true) =
      2 * #G.edgeFinset := by
  classical
  let E := Finset.univ.filter fun p : V × V ↦ QueryComplexity.adjOracle G p = true
  have hmaps : ∀ p ∈ E, s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦
    mem_edgeFinset.mpr ((QueryComplexity.adjOracle_apply_eq_true_iff G p).mp
      (Finset.mem_filter.mp hp).2)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ e ∈ G.edgeFinset, #(E.filter fun p : V × V ↦ s(p.1, p.2) = e) = 2 := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : G.Adj u v := mem_edgeFinset.mp he
      have hne : u ≠ v := G.ne_of_adj huv
      have hset : (E.filter fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and,
          QueryComplexity.adjOracle_apply_eq_true_iff, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun h ↦ h.2, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨huv, Or.inl ⟨rfl, rfl⟩⟩)
          (fun ⟨rfl, rfl⟩ ↦ ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩)⟩
      rw [hset, Finset.card_pair]
      exact fun hpair ↦ hne (Prod.mk.inj hpair).1
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private def splitCoordEquiv {m : ℕ} (i : Fin m) (α : Type*) :
    (Fin m → α) ≃ α × ({j : Fin m // j ≠ i} → α) where
  toFun s := (s i, fun j ↦ s j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv s := by ext j; by_cases h : j = i <;> simp [h]
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2])

private lemma sum_eval_coord {m : ℕ} {α : Type*} [Fintype α] (i : Fin m) (g : α → ℝ) :
    ∑ s : Fin m → α, g (s i) =
      (Fintype.card ({j : Fin m // j ≠ i} → α) : ℝ) * ∑ a : α, g a := by
  rw [← Equiv.sum_comp (splitCoordEquiv i α).symm]
  simp only [splitCoordEquiv, Equiv.coe_fn_symm_mk, dite_true, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; simp [Finset.sum_const, nsmul_eq_mul]

private lemma sum_mul_diff_coords_eq_zero {m : ℕ} {α : Type*} [Fintype α] {i j : Fin m}
    (hne : i ≠ j) (g₁ g₂ : α → ℝ) (hg₁ : ∑ a : α, g₁ a = 0) :
    ∑ s : Fin m → α, g₁ (s i) * g₂ (s j) = 0 := by
  rw [← Equiv.sum_comp (splitCoordEquiv i α).symm]
  simp only [splitCoordEquiv, Equiv.coe_fn_symm_mk, dite_true, hne.symm, dite_false,
    Fintype.sum_prod_type, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hg₁, zero_mul]

private lemma card_pi_split {m : ℕ} {α : Type*} [Fintype α] (i : Fin m) :
    Fintype.card (Fin m → α) = Fintype.card α * Fintype.card ({j : Fin m // j ≠ i} → α) := by
  rw [Fintype.card_congr (splitCoordEquiv i α), Fintype.card_prod]

private lemma empirical_second_moment_le {m : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf01 : ∀ a, f a = 0 ∨ f a = 1) :
    let ρ : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a
    (Fintype.card (Fin m → α) : ℝ)⁻¹ *
        ∑ s : Fin m → α, ((∑ i : Fin m, f (s i)) - (m : ℝ) * ρ) ^ 2 ≤ (m : ℝ) / 4 := by
  intro ρ
  let Z : α → ℝ := fun a ↦ f a - ρ
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hZ_sum : ∑ a : α, Z a = 0 := by
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [ρ]; rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul, sub_self]
  have hfsq : ∀ a : α, (f a) ^ 2 = f a := by
    intro a; rcases hf01 a with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  have hZ_sq : (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (Z a) ^ 2 ≤ 1 / 4 := by
    have h1 : ∀ a : α, (Z a) ^ 2 = f a - 2 * ρ * f a + ρ ^ 2 := fun a ↦ by
      dsimp only [Z]; nlinarith [hfsq a]
    have hexp : ∑ a : α, (Z a) ^ 2 =
        (∑ a : α, f a) - 2 * ρ * (∑ a : α, f a) + (Fintype.card α : ℝ) * ρ ^ 2 := by
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hρ_def : ∑ a : α, f a = (Fintype.card α : ℝ) * ρ := by
      dsimp only [ρ]; rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    rw [hexp, hρ_def]
    have hcalc : (Fintype.card α : ℝ)⁻¹ *
        ((Fintype.card α : ℝ) * ρ - 2 * ρ * ((Fintype.card α : ℝ) * ρ) +
          (Fintype.card α : ℝ) * ρ ^ 2) = ρ * (1 - ρ) := by field_simp; ring
    rw [hcalc]; nlinarith [sq_nonneg (ρ - 1 / 2)]
  have hdiff : ∀ s : Fin m → α, (∑ i : Fin m, f (s i)) - (m : ℝ) * ρ = ∑ i : Fin m, Z (s i) :=
    fun s ↦ by simp [Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsq_sum : ∀ s : Fin m → α,
      (∑ i : Fin m, Z (s i)) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, Z (s i) * Z (s j) := fun s ↦ by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hdiff, hsq_sum]
  rw [Finset.sum_comm]
  have hswap : ∑ i : Fin m, ∑ s : Fin m → α, ∑ j : Fin m, Z (s i) * Z (s j) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ s : Fin m → α, Z (s i) * Z (s j) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  have hterm : ∀ i : Fin m,
      (Fintype.card (Fin m → α) : ℝ)⁻¹ * ∑ j : Fin m, ∑ s : Fin m → α, Z (s i) * Z (s j) ≤
        1 / 4 := by
    intro i
    have hinner : ∑ j : Fin m, ∑ s : Fin m → α, Z (s i) * Z (s j) =
        ∑ s : Fin m → α, (Z (s i)) ^ 2 := by
      rw [Finset.sum_eq_single i]
      · simp_rw [sq]
      · exact fun j _ hji ↦ sum_mul_diff_coords_eq_zero hji.symm Z Z hZ_sum
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
    rw [hinner, sum_eval_coord i (fun a ↦ (Z a) ^ 2), card_pi_split i, Nat.cast_mul, mul_inv]
    have hrest_ne : (Fintype.card ({j : Fin m // j ≠ i} → α) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcanc : ((Fintype.card α : ℝ)⁻¹ * (Fintype.card ({j : Fin m // j ≠ i} → α) : ℝ)⁻¹) *
        ((Fintype.card ({j : Fin m // j ≠ i} → α) : ℝ) * ∑ a : α, (Z a) ^ 2) =
        (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (Z a) ^ 2 := by field_simp
    rwa [hcanc]
  calc
    ∑ i : Fin m, (Fintype.card (Fin m → α) : ℝ)⁻¹ *
        ∑ j : Fin m, ∑ s : Fin m → α, Z (s i) * Z (s j) ≤
      ∑ _ : Fin m, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (m : ℝ) / 4 := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **Tolerant Testability of Edge-Freeness**: the property `G = ⊥` (having zero edges) is
constant-query tolerantly testable in the dense-graph model via empirical pair sampling. -/
theorem isTolerantGraphTestable_eq_bot.{u₁} :
    QueryComplexity.IsTolerantGraphTestable.{u₁} (fun ⦃_V⦄ _ G ↦ G = ⊥) := by
  classical
  rw [QueryComplexity.isTolerantGraphTestable_iff]
  intro ε₁ ε₂ hε₁ hε
  have hΔ : 0 < ε₂ - ε₁ := sub_pos.mpr hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (3 / (4 * (ε₂ - ε₁) ^ 2))
  let m : ℕ := m₀ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge : 3 ≤ 4 * (m : ℝ) * (ε₂ - ε₁) ^ 2 := by
    have hpos_den : 0 < 4 * (ε₂ - ε₁) ^ 2 := by positivity
    have hceil : 3 / (4 * (ε₂ - ε₁) ^ 2) ≤ (m : ℝ) := by
      have hm_cast : (m : ℝ) = (m₀ : ℝ) + 1 := by exact_mod_cast rfl
      linarith
    have := (div_le_iff₀ hpos_den).mp hceil
    nlinarith
  refine ⟨m, fun V _ ↦ ?_⟩
  by_cases hEmptyV : IsEmpty V
  · refine ⟨QueryComplexity.DenseGraphAlg.const true, by simp,
      QueryComplexity.isTolerantGraphTester_iff.mpr ⟨fun _ _ ↦ by simp; norm_num, ?_⟩⟩
    intro G hfar; exfalso
    have hGbot : G = ⊥ := Subsingleton.elim G ⊥
    have := isEpsFar_iff.mp hfar ⊥ rfl
    rw [hGbot, graphEditDist_self] at this; linarith
  · rw [not_isEmpty_iff] at hEmptyV
    let α := V × V
    let S := Fin m → α
    let p : S → ℝ := fun _ ↦ (Fintype.card S : ℝ)⁻¹
    have hp : QueryComplexity.IsProbVec p := QueryComplexity.isProbVec_unif
    let ind : (α → Bool) → α → ℝ := fun x q ↦ if x q = true then 1 else 0
    let X : (α → Bool) → S → ℝ := fun x s ↦ ∑ i : Fin m, ind x (s i)
    let L : S → List α := fun s ↦ (List.finRange m).map s
    let k : S → (α → Bool) → Bool := fun s x ↦ decide (X x s ≤ (m : ℝ) * (ε₁ + ε₂))
    let T : S → QueryComplexity.DTree α Bool Bool := fun s ↦
      QueryComplexity.queryListTree (L s) (k s)
    have heval : ∀ (s : S) (G : SimpleGraph V),
        (T s).eval (QueryComplexity.adjOracle G) =
          decide (X (QueryComplexity.adjOracle G) s ≤ (m : ℝ) * (ε₁ + ε₂)) := by
      intro s G
      refine QueryComplexity.eval_queryListTree_of_eq_on (L s) (k s)
        (QueryComplexity.adjOracle G) fun y hy ↦ ?_
      dsimp only [k, X, ind]; congr 1
      have hEq : (∑ i : Fin m, if y (s i) = true then (1 : ℝ) else 0) =
          ∑ i : Fin m, if QueryComplexity.adjOracle G (s i) = true then 1 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [hy (s i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)]
      rw [hEq]
    have hmoment : ∀ G : SimpleGraph V,
        let ρ : ℝ := 2 * G.graphEditDist ⊥
        ∑ s : S, p s * (X (QueryComplexity.adjOracle G) s - (m : ℝ) * ρ) ^ 2 ≤ (m : ℝ) / 4 := by
      intro G
      let f : α → ℝ := ind (QueryComplexity.adjOracle G)
      have hf01 : ∀ q : α, f q = 0 ∨ f q = 1 := fun q ↦ by
        dsimp only [f, ind]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hρ_eq : (Fintype.card α : ℝ)⁻¹ * ∑ q : α, f q = 2 * G.graphEditDist ⊥ := by
        dsimp only [f, ind]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_filter_adjOracle_eq_two_mul_edgeFinset, Nat.cast_mul, Nat.cast_ofNat,
          graphEditDist_bot_right]
        have hcardα : (Fintype.card α : ℝ) = (Fintype.card V : ℝ) ^ 2 := by simp [α, sq]
        rw [hcardα]; ring
      have hvar := empirical_second_moment_le (m := m) f hf01
      dsimp only at hvar ⊢
      rw [hρ_eq] at hvar
      dsimp only [p]
      rwa [← Finset.mul_sum]
    refine ⟨QueryComplexity.DenseGraphAlg.ofFintype p hp T, ?_,
      QueryComplexity.isTolerantGraphTester_iff.mpr ⟨?_, ?_⟩⟩
    · refine QueryComplexity.DenseGraphAlg.queryComplexity_ofFintype_le hp fun s ↦ ?_
      exact (QueryComplexity.depth_queryListTree_le _ _).trans (by simp [L])
    · intro G hclose
      rcases isEpsClose_iff.mp hclose with ⟨G', rfl, hdist⟩
      have hrej_le : (QueryComplexity.DenseGraphAlg.ofFintype p hp T).rejectProb G ≤ 1 / 3 := by
        rw [QueryComplexity.DenseGraphAlg.rejectProb_ofFintype]
        let ρ : ℝ := 2 * G.graphEditDist ⊥
        have hpt : ∀ s : S,
            ((m : ℝ) * (ε₂ - ε₁)) ^ 2 *
              (if (T s).eval (QueryComplexity.adjOracle G) = false then p s else 0) ≤
              p s * (X (QueryComplexity.adjOracle G) s - (m : ℝ) * ρ) ^ 2 := by
          intro s; rw [heval s G]
          by_cases hs : X (QueryComplexity.adjOracle G) s ≤ (m : ℝ) * (ε₁ + ε₂)
          · rw [decide_eq_true hs]
            simpa using mul_nonneg (hp.nonneg s) (sq_nonneg _)
          · rw [decide_eq_false hs]; simp only [↓reduceIte]; rw [mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg s)
            push Not at hs
            have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            have hgap : (m : ℝ) * (ε₂ - ε₁) ≤
                X (QueryComplexity.adjOracle G) s - (m : ℝ) * ρ := by
              dsimp only [ρ]; nlinarith
            exact pow_le_pow_left₀ (by positivity) hgap 2
        have hsum_le : ((m : ℝ) * (ε₂ - ε₁)) ^ 2 *
            (∑ s : S, if (T s).eval (QueryComplexity.adjOracle G) = false then p s else 0) ≤
            (m : ℝ) / 4 := by
          rw [Finset.mul_sum]
          exact (Finset.sum_le_sum fun s _ ↦ hpt s).trans (hmoment G)
        have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        have hm_sq : 3 * (m : ℝ) ≤ 4 * ((m : ℝ) * (ε₂ - ε₁)) ^ 2 := by nlinarith
        nlinarith
      linarith [(QueryComplexity.DenseGraphAlg.ofFintype p hp T).acceptProb_add_rejectProb G]
    · intro G hfar
      have hdist : ε₂ < G.graphEditDist ⊥ := isEpsFar_iff.mp hfar ⊥ rfl
      rw [QueryComplexity.DenseGraphAlg.two_div_three_le_rejectProb_iff,
        QueryComplexity.DenseGraphAlg.acceptProb_ofFintype]
      let ρ : ℝ := 2 * G.graphEditDist ⊥
      have hpt : ∀ s : S,
          ((m : ℝ) * (ε₂ - ε₁)) ^ 2 *
            (if (T s).eval (QueryComplexity.adjOracle G) = true then p s else 0) ≤
            p s * (X (QueryComplexity.adjOracle G) s - (m : ℝ) * ρ) ^ 2 := by
        intro s; rw [heval s G]
        by_cases hs : X (QueryComplexity.adjOracle G) s ≤ (m : ℝ) * (ε₁ + ε₂)
        · rw [decide_eq_true hs]; simp only [↓reduceIte]; rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg s)
          have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have hgap : (m : ℝ) * (ε₂ - ε₁) ≤ (m : ℝ) * ρ - X (QueryComplexity.adjOracle G) s := by
            dsimp only [ρ]; nlinarith
          have hsq : ((m : ℝ) * ρ - X (QueryComplexity.adjOracle G) s) ^ 2 =
              (X (QueryComplexity.adjOracle G) s - (m : ℝ) * ρ) ^ 2 := by ring
          rw [← hsq]; exact pow_le_pow_left₀ (by positivity) hgap 2
        · rw [decide_eq_false hs]
          simpa using mul_nonneg (hp.nonneg s) (sq_nonneg _)
      have hsum_le : ((m : ℝ) * (ε₂ - ε₁)) ^ 2 *
          (∑ s : S, if (T s).eval (QueryComplexity.adjOracle G) = true then p s else 0) ≤
          (m : ℝ) / 4 := by
        rw [Finset.mul_sum]
        exact (Finset.sum_le_sum fun s _ ↦ hpt s).trans (hmoment G)
      have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hm_sq : 3 * (m : ℝ) ≤ 4 * ((m : ℝ) * (ε₂ - ε₁)) ^ 2 := by nlinarith
      nlinarith

private lemma free_top_fin_two_iff_eq_bot {V : Type u} (G : SimpleGraph V) :
    (⊤ : SimpleGraph (Fin 2)).Free G ↔ G = ⊥ := by
  constructor
  · intro hfree
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have hne : u ≠ v := G.ne_of_adj huv
    refine hfree ⟨⟨⟨fun i ↦ if i = 0 then u else v, ?_⟩, ?_⟩⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact huv
      · exact huv.symm
      · exact (hab rfl).elim
    · intro a b hEq
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hne hEq).elim
      · exact (hne hEq.symm).elim
      · rfl
  · rintro rfl ⟨f⟩
    exact f.toHom.map_rel (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)

/-- **Tolerant Testability of `K₂`-Freeness**: `(⊤ : SimpleGraph (Fin 2)).Free` is constant-query
tolerantly testable in the dense-graph model. -/
theorem isTolerantGraphTestable_free_top_fin_two.{u₁} :
    QueryComplexity.IsTolerantGraphTestable.{u₁}
      (fun ⦃_V⦄ _ G ↦ (⊤ : SimpleGraph (Fin 2)).Free G) := by
  have hEq : (fun ⦃V : Type u₁⦄ [Fintype V] (G : SimpleGraph V) ↦
      (⊤ : SimpleGraph (Fin 2)).Free G) =
      (fun ⦃V : Type u₁⦄ [Fintype V] (G : SimpleGraph V) ↦ G = ⊥) := by
    funext V _ G; exact propext (free_top_fin_two_iff_eq_bot G)
  rw [hEq]; exact isTolerantGraphTestable_eq_bot

end SimpleGraph
