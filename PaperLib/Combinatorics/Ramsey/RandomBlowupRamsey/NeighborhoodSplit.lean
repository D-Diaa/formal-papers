module

public import PaperLib.Combinatorics.SimpleGraph.OddGirth

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth

/-!
# Bipartite Neighborhood-Split Graphs, Odd-Girth Preservation, and Independent-Set Elimination

This module introduces the Mubayi–Verstraëte bipartite neighborhood-split graph
`PaperLib.SimpleGraph.neighborhoodSplitGraph` (`neighborhoodSplitGraph G c` on `B` for a simple
graph `G` on `A ⊕ B` and a `{false, true}`-cut family `c : A → B → Bool`), establishes unique
`A`-witness decomposition under `4 < G.egirth` together with an explicit $C_{10}$ sharpness
counterexample on `Fin 5 ⊕ Fin 5`, and proves both halves of the neighborhood-split theorem
unconditionally under standard Lean axioms:
1. On arbitrary (possibly infinite) vertex types `A` and `B`, `(4 * ℓ + 2 : ℕ∞) < G.egirth` forces
   `(2 * ℓ + 3 : ℕ∞) ≤ (neighborhoodSplitGraph G c).eoddGirth` for every cut family `c`.
2. On finite `A` and `B`, minimum `A`-degree `d_B` on `B` together with the union-bound condition
   `(Fintype.card B).choose t * 2 ^ Fintype.card A < 2 ^ (t * d_B)` guarantees the existence of a
   cut family `c : A → B → Bool` for which `neighborhoodSplitGraph G c` is `t`-independent-set-free
   (and simultaneously satisfies the extended odd-girth lower bound when
   `(4 * ℓ + 2 : ℕ∞) < G.egirth`).

## Main definitions

- `PaperLib.SimpleGraph.neighborhoodSplitGraph`, `PaperLib.SimpleGraph.neighborhoodSplitGraph_def`,
  `PaperLib.SimpleGraph.neighborhoodSplitGraph_adj`,
  `PaperLib.SimpleGraph.instDecidableRelNeighborhoodSplitGraphAdj`: bipartite neighborhood-split
  graph on `B` induced by a simple graph on `A ⊕ B` and a cut family `c : A → B → Bool`.
- `PaperLib.SimpleGraph.splitSharpnessGraph`, `PaperLib.SimpleGraph.splitSharpnessGraph_def`,
  `PaperLib.SimpleGraph.splitSharpnessGraph_adj_inl_inr`,
  `PaperLib.SimpleGraph.splitSharpnessGraph_adj_inr_inl`,
  `PaperLib.SimpleGraph.instDecidableRelSplitSharpnessGraphAdj`,
  `PaperLib.SimpleGraph.splitSharpnessGraphIsoCycleTen`,
  `PaperLib.SimpleGraph.splitSharpnessCut`, `PaperLib.SimpleGraph.splitSharpnessCut_def`,
  `PaperLib.SimpleGraph.splitSharpnessCut_apply`: explicit $C_{10}$ girth-sharpness graph on
  `Fin 5 ⊕ Fin 5`, its isomorphism with `cycleGraph 10`, and the sharpness cut family separating
  each `i` from `i + 1`.

## Main results

- `PaperLib.SimpleGraph.eq_of_adj_inl_inr_of_four_lt_egirth`,
  `PaperLib.SimpleGraph.existsUnique_witness_of_neighborhoodSplitGraph_adj`,
  `PaperLib.SimpleGraph.neighborhoodSplitGraph_const`: unique `A`-witness decomposition when
  `4 < G.egirth` and edgelessness under constant cuts.
- `PaperLib.SimpleGraph.egirth_splitSharpnessGraph`,
  `PaperLib.SimpleGraph.neighborhoodSplitGraph_splitSharpnessGraph`,
  `PaperLib.SimpleGraph.eoddGirth_neighborhoodSplitGraph_splitSharpnessGraph`,
  `PaperLib.SimpleGraph.exists_neighborhoodSplitGraph_sharpness_ten`: explicit $C_{10}$
  girth-sharpness counterexample on `Fin 5 ⊕ Fin 5` (`egirth = 10`,
  `neighborhoodSplitGraph = cycleGraph 5`, `eoddGirth = 5 < 7`).
- `PaperLib.SimpleGraph.le_eoddGirth_neighborhoodSplitGraph_of_lt_egirth`,
  `PaperLib.SimpleGraph.not_cycleGraph_isContained_neighborhoodSplitGraph_of_lt_egirth`: extended
  odd-girth lower bound `(2 * ℓ + 3 : ℕ∞) ≤ (neighborhoodSplitGraph G c).eoddGirth` and odd-cycle
  exclusion when `(4 * ℓ + 2 : ℕ∞) < G.egirth`.
- `PaperLib.SimpleGraph.exists_neighborhoodSplitGraph_indepSetFree`,
  `PaperLib.SimpleGraph.exists_neighborhoodSplitGraph_indepSetFree_of_card_filter_ge`,
  `PaperLib.SimpleGraph.exists_neighborhoodSplitGraph_eoddGirth_ge_and_indepSetFree`: probabilistic
  existence of `t`-independent-set-free neighborhood splits with simultaneous extended odd-girth
  preservation.

## References

- N. Alon and J. H. Spencer, *The Probabilistic Method* (2008), Wiley,
  doi:10.1002/9780470277331.
- R. Diestel, *Graph Theory* (2025), Springer, doi:10.1007/978-3-662-70107-2.
- F. Lazebnik, V. A. Ustimenko, and A. J. Woldar, *A new series of dense graphs of high girth*,
  Bull. Amer. Math. Soc. (1995), doi:10.1090/s0273-0979-1995-00569-0.
- D. Mubayi and J. Verstraëte, *A note on pseudorandom Ramsey graphs*, J. Eur. Math. Soc. (2023),
  doi:10.4171/jems/1359.

## Tags

graph theory, Ramsey theory, neighborhood split, odd girth, independent set, probabilistic method
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Definition, Unique Witnesses, and $C_{10}$ Sharpness Counterexample -/

section StructureAndSharpness

/-- Given a simple graph `G` on `A ⊕ B` and a family of `{false, true}`-cuts `c : A → B → Bool`,
the neighborhood-split graph `neighborhoodSplitGraph G c` on `B` joins distinct vertices
`u, v : B` whenever some `a : A` is adjacent in `G` to both `Sum.inl a`–`Sum.inr u` and
`Sum.inl a`–`Sum.inr v` with `c a u ≠ c a v`. -/
def neighborhoodSplitGraph {A B : Type*} (G : SimpleGraph (A ⊕ B)) (c : A → B → Bool) :
    SimpleGraph B where
  Adj u v :=
    u ≠ v ∧ ∃ a : A, G.Adj (Sum.inl a) (Sum.inr u) ∧ G.Adj (Sum.inl a) (Sum.inr v) ∧
      c a u ≠ c a v
  symm := ⟨fun _ _ ⟨hne, a, hu, hv, hc⟩ ↦ ⟨hne.symm, a, hv, hu, hc.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.neighborhoodSplitGraph`. -/
lemma neighborhoodSplitGraph_def {A B : Type*} (G : SimpleGraph (A ⊕ B)) (c : A → B → Bool) :
    neighborhoodSplitGraph G c =
      { Adj := fun u v ↦
          u ≠ v ∧ ∃ a : A, G.Adj (Sum.inl a) (Sum.inr u) ∧ G.Adj (Sum.inl a) (Sum.inr v) ∧
            c a u ≠ c a v
        symm := ⟨fun _ _ ⟨hne, a, hu, hv, hc⟩ ↦ ⟨hne.symm, a, hv, hu, hc.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  SimpleGraph.ext rfl

@[simp, grind =]
lemma neighborhoodSplitGraph_adj {A B : Type*} {G : SimpleGraph (A ⊕ B)} {c : A → B → Bool}
    {u v : B} :
    (neighborhoodSplitGraph G c).Adj u v ↔
      u ≠ v ∧ ∃ a : A, G.Adj (Sum.inl a) (Sum.inr u) ∧ G.Adj (Sum.inl a) (Sum.inr v) ∧
        c a u ≠ c a v :=
  Iff.rfl

/-- Adjacency in `neighborhoodSplitGraph G c` is decidable when `A` is finite and `B` and `G.Adj`
are decidable. -/
instance instDecidableRelNeighborhoodSplitGraphAdj {A B : Type*} [Fintype A] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] (c : A → B → Bool) :
    DecidableRel (neighborhoodSplitGraph G c).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ ∃ a : A, G.Adj (Sum.inl a) (Sum.inr u) ∧
      G.Adj (Sum.inl a) (Sum.inr v) ∧ c a u ≠ c a v)
    neighborhoodSplitGraph_adj.symm

/-- If `4 < G.egirth`, any two distinct vertices `u ≠ v` in `B` have at most one common neighbor
in `A`. -/
theorem eq_of_adj_inl_inr_of_four_lt_egirth {A B : Type*} {G : SimpleGraph (A ⊕ B)}
    (hg : 4 < G.egirth) {u v : B} (huv : u ≠ v) {a₁ a₂ : A}
    (hu₁ : G.Adj (Sum.inl a₁) (Sum.inr u)) (hv₁ : G.Adj (Sum.inl a₁) (Sum.inr v))
    (hu₂ : G.Adj (Sum.inl a₂) (Sum.inr u)) (hv₂ : G.Adj (Sum.inl a₂) (Sum.inr v)) :
    a₁ = a₂ := by
  by_contra ha
  let p : G.Walk (Sum.inr u) (Sum.inl a₁) :=
    .cons hu₂.symm (.cons hv₂ (.cons hv₁.symm .nil))
  have hp_path : p.IsPath := by
    refine Walk.IsPath.mk' ?_
    simp only [p, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true, reduceCtorEq, Sum.inr.injEq,
      Sum.inl.injEq]
    have ha' : a₂ ≠ a₁ := Ne.symm ha
    tauto
  have hnot_mem : s(Sum.inl a₁, Sum.inr u) ∉ p.edges := by
    simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq]
    tauto
  have hw : (Walk.cons hu₁ p).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨hp_path, hnot_mem⟩
  have hle : G.egirth ≤ 4 := by
    simpa [p] using hw.egirth_le_length
  exact not_lt_of_ge hle hg

/-- If `4 < G.egirth`, every edge `{u, v}` of `neighborhoodSplitGraph G c` is witnessed by a
unique vertex `a : A`. -/
theorem existsUnique_witness_of_neighborhoodSplitGraph_adj {A B : Type*}
    {G : SimpleGraph (A ⊕ B)} (hg : 4 < G.egirth) {c : A → B → Bool} {u v : B}
    (hadj : (neighborhoodSplitGraph G c).Adj u v) :
    ∃! a : A, G.Adj (Sum.inl a) (Sum.inr u) ∧ G.Adj (Sum.inl a) (Sum.inr v) ∧ c a u ≠ c a v := by
  obtain ⟨huv, a, hu, hv, hc⟩ := hadj
  exact ⟨a, ⟨hu, hv, hc⟩, fun a' ⟨hu', hv', _⟩ ↦
    eq_of_adj_inl_inr_of_four_lt_egirth hg huv hu' hv' hu hv⟩

/-- Any constant cut `fun _ _ ↦ b₀` produces the edgeless graph `⊥` on `B`. -/
@[simp]
theorem neighborhoodSplitGraph_const {A B : Type*} (G : SimpleGraph (A ⊕ B)) (b₀ : Bool) :
    neighborhoodSplitGraph G (fun _ _ ↦ b₀) = ⊥ := by
  ext u v
  simp

/-- Bipartite `10`-cycle sharpness graph on `Fin 5 ⊕ Fin 5` in which `Sum.inl i` is adjacent to
`Sum.inr i` and `Sum.inr (i + 1)` for each `i : Fin 5`. -/
def splitSharpnessGraph : SimpleGraph (Fin 5 ⊕ Fin 5) where
  Adj x y :=
    match x, y with
    | Sum.inl i, Sum.inr j => j = i ∨ j = i + 1
    | Sum.inr j, Sum.inl i => j = i ∨ j = i + 1
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.splitSharpnessGraph`. -/
lemma splitSharpnessGraph_def :
    splitSharpnessGraph =
      { Adj := fun x y ↦
          match x, y with
          | Sum.inl i, Sum.inr j => j = i ∨ j = i + 1
          | Sum.inr j, Sum.inl i => j = i ∨ j = i + 1
          | _, _ => False
        symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
        loopless := ⟨fun x h ↦ by cases x <;> exact h⟩ } := by
  ext x y
  cases x <;> cases y <;> rfl

@[simp]
lemma splitSharpnessGraph_adj_inl_inr {i j : Fin 5} :
    splitSharpnessGraph.Adj (Sum.inl i) (Sum.inr j) ↔ j = i ∨ j = i + 1 :=
  Iff.rfl

@[simp]
lemma splitSharpnessGraph_adj_inr_inl {j i : Fin 5} :
    splitSharpnessGraph.Adj (Sum.inr j) (Sum.inl i) ↔ j = i ∨ j = i + 1 :=
  Iff.rfl

private lemma not_splitSharpnessGraph_adj_inl_inl {i j : Fin 5} :
    ¬ splitSharpnessGraph.Adj (Sum.inl i) (Sum.inl j) := by
  rw [splitSharpnessGraph_def]
  exact id

private lemma not_splitSharpnessGraph_adj_inr_inr {i j : Fin 5} :
    ¬ splitSharpnessGraph.Adj (Sum.inr i) (Sum.inr j) := by
  rw [splitSharpnessGraph_def]
  exact id

/-- Adjacency in `splitSharpnessGraph` is decidable. -/
instance instDecidableRelSplitSharpnessGraphAdj : DecidableRel splitSharpnessGraph.Adj
  | Sum.inl i, Sum.inr j =>
    decidable_of_iff (j = i ∨ j = i + 1) splitSharpnessGraph_adj_inl_inr.symm
  | Sum.inr j, Sum.inl i =>
    decidable_of_iff (j = i ∨ j = i + 1) splitSharpnessGraph_adj_inr_inl.symm
  | Sum.inl _, Sum.inl _ =>
    isFalse (by rw [splitSharpnessGraph_def]; exact id)
  | Sum.inr _, Sum.inr _ =>
    isFalse (by rw [splitSharpnessGraph_def]; exact id)

/-- Explicit graph isomorphism `splitSharpnessGraph ≃g cycleGraph 10`. -/
def splitSharpnessGraphIsoCycleTen : splitSharpnessGraph ≃g cycleGraph 10 where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨(2 * ((j + 4).val) + 1) % 10, Nat.mod_lt _ (by decide)⟩
  invFun k :=
    if k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩
    else Sum.inr ((⟨k.val / 2, by omega⟩ : Fin 5) + 1)
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> decide
    · fin_cases j <;> decide
  right_inv k := by
    fin_cases k <;> decide
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j
    · simp only [Equiv.coe_fn_mk, not_splitSharpnessGraph_adj_inl_inl, iff_false]
      fin_cases i <;> fin_cases j <;> decide
    · simp only [Equiv.coe_fn_mk, splitSharpnessGraph_adj_inl_inr]
      fin_cases i <;> fin_cases j <;> decide
    · simp only [Equiv.coe_fn_mk, splitSharpnessGraph_adj_inr_inl]
      fin_cases i <;> fin_cases j <;> decide
    · simp only [Equiv.coe_fn_mk, not_splitSharpnessGraph_adj_inr_inr, iff_false]
      fin_cases i <;> fin_cases j <;> decide

/-- The bipartite `10`-cycle `splitSharpnessGraph` has extended girth `10` (`4 * 2 + 2`). -/
theorem egirth_splitSharpnessGraph : splitSharpnessGraph.egirth = 10 := by
  have heq : splitSharpnessGraph.egirth = (cycleGraph 10).egirth :=
    le_antisymm splitSharpnessGraphIsoCycleTen.isContained'.egirth_le
      splitSharpnessGraphIsoCycleTen.isContained.egirth_le
  rw [heq, egirth_cycleGraph_of_three_le (by decide)]
  rfl

/-- Cut family on `Fin 5 → Fin 5 → Bool` separating `i` (`false`) from `i + 1` (`true`) for each
`i : Fin 5`. -/
def splitSharpnessCut (i j : Fin 5) : Bool :=
  i != j

/-- Definitional unfolding of `PaperLib.SimpleGraph.splitSharpnessCut`. -/
lemma splitSharpnessCut_def : splitSharpnessCut = fun i j : Fin 5 ↦ i != j := by
  funext i j
  rfl

/-- Evaluation of `PaperLib.SimpleGraph.splitSharpnessCut` on `(i, j)`. -/
lemma splitSharpnessCut_apply (i j : Fin 5) : splitSharpnessCut i j = (i != j) := by
  rw [splitSharpnessCut_def]

/-- Under `splitSharpnessCut`, the neighborhood-split graph of `splitSharpnessGraph` equals
`cycleGraph 5`. -/
theorem neighborhoodSplitGraph_splitSharpnessGraph :
    neighborhoodSplitGraph splitSharpnessGraph splitSharpnessCut = cycleGraph 5 := by
  ext u v
  simp only [neighborhoodSplitGraph_adj, splitSharpnessGraph_adj_inl_inr, splitSharpnessCut_apply]
  fin_cases u <;> fin_cases v <;> decide

/-- The neighborhood-split graph of `splitSharpnessGraph` under `splitSharpnessCut` has extended
odd girth `5` (`< 7 = 2 * 2 + 3`), demonstrating sharpness of `(4 * ℓ + 2 : ℕ∞) < G.egirth`. -/
theorem eoddGirth_neighborhoodSplitGraph_splitSharpnessGraph :
    (neighborhoodSplitGraph splitSharpnessGraph splitSharpnessCut).eoddGirth = 5 := by
  rw [neighborhoodSplitGraph_splitSharpnessGraph, eoddGirth_cycleGraph_five]

/-- Combined sharpness witness at `ℓ = 2`: there exist a bipartite graph `G` on `Fin 5 ⊕ Fin 5`
with `G.egirth = 10 = 4 * 2 + 2` and a cut `c` such that `neighborhoodSplitGraph G c = cycleGraph 5`
has extended odd girth `5 < 2 * 2 + 3`. -/
theorem exists_neighborhoodSplitGraph_sharpness_ten :
    ∃ (G : SimpleGraph (Fin 5 ⊕ Fin 5)) (c : Fin 5 → Fin 5 → Bool),
      G.egirth = 10 ∧ neighborhoodSplitGraph G c = cycleGraph 5 ∧
        (neighborhoodSplitGraph G c).eoddGirth = 5 :=
  ⟨splitSharpnessGraph, splitSharpnessCut, egirth_splitSharpnessGraph,
    neighborhoodSplitGraph_splitSharpnessGraph,
    eoddGirth_neighborhoodSplitGraph_splitSharpnessGraph⟩

end StructureAndSharpness

/-! ### 2. Odd-Girth Lower Bound and Probabilistic Independent-Set Elimination -/

section OddGirthAndIndepSet

private lemma val_one_fin_add_three (m₀ : ℕ) : (1 : Fin (m₀ + 3)).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma not_odd_alternating_fin {m₀ : ℕ} (hodd : Odd (m₀ + 3)) (φ : Fin (m₀ + 3) → Bool)
    (halt : ∀ i : Fin (m₀ + 3), φ i ≠ φ (i + 1)) : False := by
  have hstep :
      ∀ (j : ℕ) (hj : j < m₀ + 3), φ ⟨j, hj⟩ = if Even j then φ 0 else !(φ 0) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 : (⟨0, hj⟩ : Fin (m₀ + 3)) = 0 := rfl
      simp [h0]
    | succ j ih =>
      intro hj
      have hj' : j < m₀ + 3 := Nat.lt_of_succ_lt hj
      have hsucc : (⟨j, hj'⟩ : Fin (m₀ + 3)) + 1 = ⟨j + 1, hj⟩ := by
        ext
        rw [Fin.val_add, val_one_fin_add_three, Nat.mod_eq_of_lt hj]
      have hne : φ ⟨j, hj'⟩ ≠ φ ⟨j + 1, hj⟩ := hsucc ▸ halt ⟨j, hj'⟩
      rw [ih hj'] at hne
      have heven_iff : Even (j + 1) ↔ ¬ Even j := Nat.even_add_one
      by_cases hej : Even j
      · have hnot : ¬ Even (j + 1) := heven_iff.not.mpr (not_not.mpr hej)
        simp only [hej, ↓reduceIte] at hne
        simp only [hnot, ↓reduceIte]
        cases hφ : φ 0 <;> cases hnext : φ ⟨j + 1, hj⟩ <;> simp_all
      · have hej1 : Even (j + 1) := heven_iff.mpr hej
        simp only [hej, ↓reduceIte] at hne
        simp only [hej1, ↓reduceIte]
        cases hφ : φ 0 <;> cases hnext : φ ⟨j + 1, hj⟩ <;> simp_all
  have hlast_lt : m₀ + 2 < m₀ + 3 := by omega
  have hwrap : (⟨m₀ + 2, hlast_lt⟩ : Fin (m₀ + 3)) + 1 = 0 := by
    ext
    rw [Fin.val_add, val_one_fin_add_three]
    simp
  have heven_last : Even (m₀ + 2) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hval := hstep (m₀ + 2) hlast_lt
  simp only [heven_last, ↓reduceIte] at hval
  have hne_last : φ ⟨m₀ + 2, hlast_lt⟩ ≠ φ 0 := hwrap ▸ halt ⟨m₀ + 2, hlast_lt⟩
  exact hne_last hval

private lemma exists_ne_succ_fin {α : Type*} {m₀ : ℕ} (a : Fin (m₀ + 3) → α)
    (hnot_const : ¬ ∀ i : Fin (m₀ + 3), a i = a 0) :
    ∃ k : Fin (m₀ + 3), a k ≠ a (k + 1) := by
  by_contra! hall
  apply hnot_const
  intro ⟨j, hj⟩
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < m₀ + 3 := Nat.lt_of_succ_lt hj
    have hsucc : (⟨j, hj'⟩ : Fin (m₀ + 3)) + 1 = ⟨j + 1, hj⟩ := by
      ext
      rw [Fin.val_add, val_one_fin_add_three, Nat.mod_eq_of_lt hj]
    exact (hsucc ▸ hall ⟨j, hj'⟩).symm.trans (ih hj')

private def alternatingWalkFrom {A B : Type*} {G : SimpleGraph (A ⊕ B)} {m₀ : ℕ}
    (a : Fin (m₀ + 3) → A) (b : Fin (m₀ + 3) → B)
    (hadj_l : ∀ i : Fin (m₀ + 3), G.Adj (Sum.inl (a i)) (Sum.inr (b i)))
    (hadj_r : ∀ i : Fin (m₀ + 3), G.Adj (Sum.inl (a i)) (Sum.inr (b (i + 1)))) :
    ∀ (d : ℕ) (_ : d < m₀ + 3),
      G.Walk (Sum.inl (a ⟨m₀ + 2 - d, by omega⟩)) (Sum.inr (b 0))
  | 0, _ =>
    have hwrap : (⟨m₀ + 2 - 0, by omega⟩ : Fin (m₀ + 3)) + 1 = 0 := by
      ext
      rw [Fin.val_add, val_one_fin_add_three]
      simp
    have h₀ : G.Adj (Sum.inl (a ⟨m₀ + 2 - 0, by omega⟩)) (Sum.inr (b 0)) := by
      simpa only [hwrap] using hadj_r ⟨m₀ + 2 - 0, by omega⟩
    Walk.cons h₀ Walk.nil
  | d + 1, hd =>
    have hsucc :
        (⟨m₀ + 2 - (d + 1), by omega⟩ : Fin (m₀ + 3)) + 1 = ⟨m₀ + 2 - d, by omega⟩ := by
      ext
      simp only [Fin.val_add, val_one_fin_add_three]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have h₁ : G.Adj (Sum.inl (a ⟨m₀ + 2 - (d + 1), by omega⟩))
        (Sum.inr (b ⟨m₀ + 2 - d, by omega⟩)) := by
      simpa only [hsucc] using hadj_r ⟨m₀ + 2 - (d + 1), by omega⟩
    have h₂ : G.Adj (Sum.inr (b ⟨m₀ + 2 - d, by omega⟩))
        (Sum.inl (a ⟨m₀ + 2 - d, by omega⟩)) :=
      (hadj_l ⟨m₀ + 2 - d, by omega⟩).symm
    Walk.cons h₁ (Walk.cons h₂ (alternatingWalkFrom a b hadj_l hadj_r d (by omega)))

private lemma length_alternatingWalkFrom {A B : Type*} {G : SimpleGraph (A ⊕ B)} {m₀ : ℕ}
    (a : Fin (m₀ + 3) → A) (b : Fin (m₀ + 3) → B)
    (hadj_l : ∀ i : Fin (m₀ + 3), G.Adj (Sum.inl (a i)) (Sum.inr (b i)))
    (hadj_r : ∀ i : Fin (m₀ + 3), G.Adj (Sum.inl (a i)) (Sum.inr (b (i + 1)))) :
    ∀ (d : ℕ) (hd : d < m₀ + 3),
      (alternatingWalkFrom a b hadj_l hadj_r d hd).length = 2 * d + 1
  | 0, _ => rfl
  | d + 1, hd => by
    simp only [alternatingWalkFrom, Walk.length_cons,
      length_alternatingWalkFrom a b hadj_l hadj_r d (by omega)]
    omega

private lemma notMem_edges_alternatingWalkFrom {A B : Type*} {G : SimpleGraph (A ⊕ B)} {m₀ : ℕ}
    (a : Fin (m₀ + 3) → A) (b : Fin (m₀ + 3) → B) (hb : Function.Injective b)
    (hadj_l : ∀ i : Fin (m₀ + 3), G.Adj (Sum.inl (a i)) (Sum.inr (b i)))
    (hadj_r : ∀ i : Fin (m₀ + 3), G.Adj (Sum.inl (a i)) (Sum.inr (b (i + 1))))
    (hane : a ⟨m₀ + 2, by omega⟩ ≠ a 0) :
    ∀ (d : ℕ) (hd : d < m₀ + 3),
      s(Sum.inr (b 0), Sum.inl (a 0)) ∉ (alternatingWalkFrom a b hadj_l hadj_r d hd).edges
  | 0, _ => by
    simp only [alternatingWalkFrom, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_iff, reduceCtorEq, Sum.inl.injEq]
    have hane' : a 0 ≠ a ⟨m₀ + 2, by omega⟩ := hane.symm
    tauto
  | d + 1, hd => by
    simp only [alternatingWalkFrom, Walk.edges_cons, List.mem_cons, not_or]
    have hidx_ne : (⟨m₀ + 2 - d, by omega⟩ : Fin (m₀ + 3)) ≠ 0 := by
      intro hEq
      have hval : m₀ + 2 - d = 0 := congrArg Fin.val hEq
      omega
    have hb_ne : b 0 ≠ b ⟨m₀ + 2 - d, by omega⟩ := fun hEq ↦ hidx_ne (hb hEq).symm
    refine ⟨?_, ?_, notMem_edges_alternatingWalkFrom a b hb hadj_l hadj_r hane d (by omega)⟩
    · simp only [Sym2.eq_iff, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq]
      tauto
    · simp only [Sym2.eq_iff, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq]
      tauto

/-- **Mubayi–Verstraëte neighborhood-split odd-girth lower bound.** For any (possibly infinite)
vertex types `A` and `B`, any simple graph `G` on `A ⊕ B` with `(4 * ℓ + 2 : ℕ∞) < G.egirth`, and
any cut family `c : A → B → Bool`, the neighborhood-split graph satisfies
`(2 * ℓ + 3 : ℕ∞) ≤ (neighborhoodSplitGraph G c).eoddGirth`. -/
theorem le_eoddGirth_neighborhoodSplitGraph_of_lt_egirth {A B : Type*} {G : SimpleGraph (A ⊕ B)}
    {ℓ : ℕ} (hg : (4 * ℓ + 2 : ℕ∞) < G.egirth) (c : A → B → Bool) :
    (2 * ℓ + 3 : ℕ∞) ≤ (neighborhoodSplitGraph G c).eoddGirth := by
  classical
  rw [_root_.SimpleGraph.le_eoddGirth]
  intro u₀ w hw hodd
  by_contra! hlt
  have hm3 : 3 ≤ w.length := hw.three_le_length
  have hm_lt : w.length < 2 * ℓ + 3 := by exact_mod_cast hlt
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, w.length = m₀ + 3 := ⟨w.length - 3, by omega⟩
  have hodd_m : Odd (m₀ + 3) := hm₀ ▸ hodd
  have hm_le : m₀ + 3 ≤ 2 * ℓ + 1 := by
    obtain ⟨r, hr⟩ := hodd_m
    omega
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (by omega : 2 < m₀ + 3)).mpr ⟨u₀, w, hw, hm₀⟩
  have hstep_adj : ∀ i : Fin (m₀ + 3), (neighborhoodSplitGraph G c).Adj (f i) (f (i + 1)) :=
    fun i ↦ f.toHom.map_adj (cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left i 1)))
  let a₀ : Fin (m₀ + 3) → A := fun i ↦ (hstep_adj i).2.choose
  have ha₀_spec : ∀ i : Fin (m₀ + 3),
      G.Adj (Sum.inl (a₀ i)) (Sum.inr (f i)) ∧
        G.Adj (Sum.inl (a₀ i)) (Sum.inr (f (i + 1))) ∧
        c (a₀ i) (f i) ≠ c (a₀ i) (f (i + 1)) :=
    fun i ↦ (hstep_adj i).2.choose_spec
  have hnot_const : ¬ ∀ i : Fin (m₀ + 3), a₀ i = a₀ 0 := by
    intro hconst
    refine not_odd_alternating_fin hodd_m (fun i ↦ c (a₀ 0) (f i)) fun i ↦ ?_
    have hc := (ha₀_spec i).2.2
    rwa [hconst i] at hc
  obtain ⟨k, hk⟩ := exists_ne_succ_fin a₀ hnot_const
  let s : Fin (m₀ + 3) := k + 1
  let a : Fin (m₀ + 3) → A := fun i ↦ a₀ (s + i)
  let b : Fin (m₀ + 3) → B := fun i ↦ f (s + i)
  have hb_inj : Function.Injective b := fun i j hij ↦ add_left_cancel (f.injective hij)
  have hadj_l : ∀ i : Fin (m₀ + 3), G.Adj (Sum.inl (a i)) (Sum.inr (b i)) :=
    fun i ↦ (ha₀_spec (s + i)).1
  have hadj_r : ∀ i : Fin (m₀ + 3), G.Adj (Sum.inl (a i)) (Sum.inr (b (i + 1))) := by
    intro i
    change G.Adj (Sum.inl (a₀ (s + i))) (Sum.inr (f (s + (i + 1))))
    rw [← add_assoc]
    exact (ha₀_spec (s + i)).2.1
  have hane : a ⟨m₀ + 2, by omega⟩ ≠ a 0 := by
    have hs_last : s + ⟨m₀ + 2, by omega⟩ = k := by
      change (k + 1) + ⟨m₀ + 2, by omega⟩ = k
      rw [add_assoc]
      have h1 : (1 : Fin (m₀ + 3)) + ⟨m₀ + 2, by omega⟩ = 0 := by
        ext
        simp only [Fin.val_add, val_one_fin_add_three, Fin.val_zero]
        have hsum : 1 + (m₀ + 2) = m₀ + 3 := by omega
        rw [hsum, Nat.mod_self]
      rw [h1, add_zero]
    have hs_zero : s + 0 = k + 1 := add_zero s
    simpa [a, hs_last, hs_zero] using hk
  let q_raw := alternatingWalkFrom a b hadj_l hadj_r (m₀ + 2) (by omega)
  have hzero_eq : (⟨m₀ + 2 - (m₀ + 2), by omega⟩ : Fin (m₀ + 3)) = 0 := by
    ext
    simp
  let q : G.Walk (Sum.inl (a 0)) (Sum.inr (b 0)) :=
    q_raw.copy (congrArg (fun idx ↦ Sum.inl (a idx)) hzero_eq) rfl
  have hq_len : q.length = 2 * m₀ + 5 := by
    rw [Walk.length_copy, length_alternatingWalkFrom]
    omega
  have hq_notMem : s(Sum.inr (b 0), Sum.inl (a 0)) ∉ q.edges := by
    rw [Walk.edges_copy]
    exact notMem_edges_alternatingWalkFrom a b hb_inj hadj_l hadj_r hane (m₀ + 2) (by omega)
  have hnotMem_bypass : s(Sum.inr (b 0), Sum.inl (a 0)) ∉ q.bypass.edges :=
    fun hmem ↦ hq_notMem (q.edges_bypass_subset_edges hmem)
  let cyc : G.Walk (Sum.inr (b 0)) (Sum.inr (b 0)) :=
    Walk.cons (hadj_l 0).symm q.bypass
  have hcyc : cyc.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨q.bypass_isPath, hnotMem_bypass⟩
  have hcyc_len : cyc.length ≤ 4 * ℓ + 2 := by
    have hbp : q.bypass.length ≤ q.length := q.length_bypass_le_length
    simp only [cyc, Walk.length_cons]
    omega
  have heg_le : G.egirth ≤ (4 * ℓ + 2 : ℕ∞) :=
    hcyc.egirth_le_length.trans (by exact_mod_cast hcyc_len)
  exact not_lt_of_ge heg_le hg

/-- If `1 ≤ ℓ` and `(4 * ℓ + 2 : ℕ∞) < G.egirth`, then `neighborhoodSplitGraph G c` contains no
copy of the odd cycle `cycleGraph (2 * ℓ + 1)`. -/
theorem not_cycleGraph_isContained_neighborhoodSplitGraph_of_lt_egirth {A B : Type*}
    {G : SimpleGraph (A ⊕ B)} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hg : (4 * ℓ + 2 : ℕ∞) < G.egirth)
    (c : A → B → Bool) :
    ¬ (cycleGraph (2 * ℓ + 1) ⊑ neighborhoodSplitGraph G c) := by
  intro hc
  obtain ⟨m, hm⟩ : ∃ m, 2 * ℓ + 1 = m + 3 := ⟨2 * ℓ - 2, by omega⟩
  have hc_eodd : (cycleGraph (2 * ℓ + 1)).eoddGirth ≤ (2 * ℓ + 1 : ℕ∞) := by
    have hcyc : (cycleGraph.cycle m).IsCycle := cycleGraph.isCycle_cycle
    have hlen : (cycleGraph.cycle m).length = m + 3 := cycleGraph.length_cycle
    have hodd : Odd (cycleGraph.cycle m).length := ⟨ℓ, by omega⟩
    have hle : (cycleGraph (m + 3)).eoddGirth ≤ ((m + 3 : ℕ) : ℕ∞) :=
      (hcyc.eoddGirth_le_length hodd).trans_eq (congrArg Nat.cast hlen)
    rw [hm]
    exact hle.trans_eq (by norm_cast; omega)
  have hle : (2 * ℓ + 3 : ℕ∞) ≤ (2 * ℓ + 1 : ℕ∞) :=
    (le_eoddGirth_neighborhoodSplitGraph_of_lt_egirth hg c).trans (hc.eoddGirth_le.trans hc_eodd)
  have hnat : 2 * ℓ + 3 ≤ 2 * ℓ + 1 := by exact_mod_cast hle
  omega

private lemma card_const_on_mul_two_pow_le {B : Type*} [Fintype B] [DecidableEq B]
    (S : Finset B) :
    ((Finset.univ : Finset (B → Bool)).filter (fun f ↦ ∀ u ∈ S, ∀ v ∈ S, f u = f v)).card *
      2 ^ S.card ≤ 2 * 2 ^ Fintype.card B := by
  by_cases hS : S.Nonempty
  · obtain ⟨b₀, hb₀⟩ := hS
    let good : Finset (B → Bool) :=
      (Finset.univ : Finset (B → Bool)).filter fun f ↦ ∀ u ∈ S, ∀ v ∈ S, f u = f v
    let φ : good → Bool × (↥(Sᶜ : Finset B) → Bool) :=
      fun f ↦ (f.1 b₀, fun x ↦ f.1 x.1)
    have hφ_inj : Function.Injective φ := by
      intro f₁ f₂ hEq
      have h₀ : f₁.1 b₀ = f₂.1 b₀ := congrArg Prod.fst hEq
      have hout : (fun x : ↥(Sᶜ : Finset B) ↦ f₁.1 x.1) = fun x ↦ f₂.1 x.1 :=
        congrArg Prod.snd hEq
      ext x
      by_cases hx : x ∈ S
      · have h1 : f₁.1 x = f₁.1 b₀ := (Finset.mem_filter.mp f₁.2).2 x hx b₀ hb₀
        have h2 : f₂.1 x = f₂.1 b₀ := (Finset.mem_filter.mp f₂.2).2 x hx b₀ hb₀
        exact h1.trans (h₀.trans h2.symm)
      · exact congrFun hout ⟨x, Finset.mem_compl.mpr hx⟩
    have hcard_le : good.card ≤ 2 * 2 ^ (Fintype.card B - S.card) := by
      calc good.card
          = Fintype.card good := (Fintype.card_coe good).symm
        _ ≤ Fintype.card (Bool × (↥(Sᶜ : Finset B) → Bool)) :=
            Fintype.card_le_of_injective φ hφ_inj
        _ = 2 * 2 ^ (Fintype.card B - S.card) := by
            rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_coe, Finset.card_compl]
    have hScard : S.card ≤ Fintype.card B := S.card_le_univ
    calc good.card * 2 ^ S.card
        ≤ 2 * 2 ^ (Fintype.card B - S.card) * 2 ^ S.card :=
          Nat.mul_le_mul_right _ hcard_le
      _ = 2 * (2 ^ (Fintype.card B - S.card) * 2 ^ S.card) := Nat.mul_assoc _ _ _
      _ = 2 * 2 ^ (Fintype.card B - S.card + S.card) := by rw [← Nat.pow_add]
      _ = 2 * 2 ^ Fintype.card B := by rw [Nat.sub_add_cancel hScard]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    rw [Finset.card_empty, pow_zero, mul_one]
    calc ((Finset.univ : Finset (B → Bool)).filter (fun _ ↦ ∀ u ∈ (∅ : Finset B),
            ∀ v ∈ (∅ : Finset B), _)).card
        ≤ (Finset.univ : Finset (B → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ Fintype.card B := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
      _ ≤ 2 * 2 ^ Fintype.card B := Nat.le_mul_of_pos_left _ (by decide)

/-- **Probabilistic independent-set elimination for neighborhood splits.** Let `G` be a simple
graph on `A ⊕ B` with `A` and `B` finite. If every `b : B` has at least `d_B` neighbors in `A`
and `(Fintype.card B).choose t * 2 ^ Fintype.card A < 2 ^ (t * d_B)`, then there exists a cut
family `c : A → B → Bool` such that `neighborhoodSplitGraph G c` has no independent set of
cardinality `t`. -/
theorem exists_neighborhoodSplitGraph_indepSetFree {A B : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} {d_B t : ℕ}
    (hdeg : ∀ b : B, d_B ≤ {a : A | G.Adj (Sum.inl a) (Sum.inr b)}.ncard)
    (hbound : (Fintype.card B).choose t * 2 ^ Fintype.card A < 2 ^ (t * d_B)) :
    ∃ c : A → B → Bool, (neighborhoodSplitGraph G c).IndepSetFree t := by
  classical
  by_cases htB : t ≤ Fintype.card B
  · let Ω := A → B → Bool
    let good (I : Finset B) (a : A) : Finset (B → Bool) :=
      (Finset.univ : Finset (B → Bool)).filter fun f ↦
        ∀ u ∈ I.filter (fun b ↦ G.Adj (Sum.inl a) (Sum.inr b)),
          ∀ v ∈ I.filter (fun b ↦ G.Adj (Sum.inl a) (Sum.inr b)), f u = f v
    let bad (I : Finset B) : Finset Ω := Fintype.piFinset (good I)
    have hmem_bad : ∀ (I : Finset B) (c : Ω),
        (neighborhoodSplitGraph G c).IsIndepSet (I : Set B) → c ∈ bad I := by
      intro I c hI
      rw [Fintype.mem_piFinset]
      intro a
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun u hu v hv ↦ ?_⟩
      by_cases huv : u = v
      · subst huv; rfl
      · obtain ⟨huI, hau⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvI, hav⟩ := Finset.mem_filter.mp hv
        by_contra hne
        exact hI huI hvI huv ⟨huv, a, hau, hav, hne⟩
    have hbad_bound : ∀ I ∈ Finset.powersetCard t (Finset.univ : Finset B),
        (bad I).card * 2 ^ (t * d_B) ≤ 2 ^ Fintype.card A * Fintype.card Ω := by
      intro I hI
      have hIcard : I.card = t := (Finset.mem_powersetCard.mp hI).2
      let Ia : A → Finset B := fun a ↦ I.filter (fun b ↦ G.Adj (Sum.inl a) (Sum.inr b))
      have hsum_deg : t * d_B ≤ ∑ a : A, (Ia a).card := by
        have hswap :
            ∑ a : A, (Ia a).card =
              ∑ b ∈ I, ((Finset.univ : Finset A).filter
                (fun a ↦ G.Adj (Sum.inl a) (Sum.inr b))).card := by
          simp only [Ia, Finset.card_filter]
          exact Finset.sum_comm
        rw [hswap]
        calc t * d_B
            = ∑ _b ∈ I, d_B := by rw [Finset.sum_const, hIcard, smul_eq_mul]
          _ ≤ ∑ b ∈ I, ((Finset.univ : Finset A).filter
                (fun a ↦ G.Adj (Sum.inl a) (Sum.inr b))).card := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              have hcoe :
                  ((((Finset.univ : Finset A).filter
                    (fun a ↦ G.Adj (Sum.inl a) (Sum.inr b))) : Finset A) : Set A) =
                    {a : A | G.Adj (Sum.inl a) (Sum.inr b)} := by
                ext a
                simp
              rw [← Set.ncard_coe_finset, hcoe]
              exact hdeg b
      calc (bad I).card * 2 ^ (t * d_B)
          ≤ (bad I).card * 2 ^ (∑ a : A, (Ia a).card) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hsum_deg)
        _ = (∏ a : A, (good I a).card) * (∏ a : A, 2 ^ (Ia a).card) := by
            rw [Fintype.card_piFinset, Finset.prod_pow_eq_pow_sum]
        _ = ∏ a : A, ((good I a).card * 2 ^ (Ia a).card) := by
            rw [← Finset.prod_mul_distrib]
        _ ≤ ∏ _a : A, (2 * 2 ^ Fintype.card B) :=
            Finset.prod_le_prod fun a _ ↦ card_const_on_mul_two_pow_le (Ia a)
        _ = (2 * 2 ^ Fintype.card B) ^ Fintype.card A := by
            rw [Finset.prod_const, Finset.card_univ]
        _ = 2 ^ Fintype.card A * Fintype.card Ω := by
            rw [mul_pow, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool]
    let allBad : Finset Ω := (Finset.powersetCard t (Finset.univ : Finset B)).biUnion bad
    have hall_lt : allBad.card < (Finset.univ : Finset Ω).card := by
      have hΩ_pos : 0 < Fintype.card Ω := Fintype.card_pos
      have hmul_lt : allBad.card * 2 ^ (t * d_B) < Fintype.card Ω * 2 ^ (t * d_B) := by
        calc allBad.card * 2 ^ (t * d_B)
            ≤ (∑ I ∈ Finset.powersetCard t (Finset.univ : Finset B), (bad I).card) *
                2 ^ (t * d_B) :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
          _ = ∑ I ∈ Finset.powersetCard t (Finset.univ : Finset B),
                (bad I).card * 2 ^ (t * d_B) := Finset.sum_mul _ _ _
          _ ≤ ∑ _I ∈ Finset.powersetCard t (Finset.univ : Finset B),
                2 ^ Fintype.card A * Fintype.card Ω := Finset.sum_le_sum hbad_bound
          _ = ((Fintype.card B).choose t * 2 ^ Fintype.card A) * Fintype.card Ω := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul,
                Nat.mul_assoc]
          _ < 2 ^ (t * d_B) * Fintype.card Ω := Nat.mul_lt_mul_of_pos_right hbound hΩ_pos
          _ = Fintype.card Ω * 2 ^ (t * d_B) := Nat.mul_comm _ _
      rw [Finset.card_univ]
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    obtain ⟨c, -, hc_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hall_lt
    refine ⟨c, fun I hI ↦ hc_notMem ?_⟩
    exact Finset.mem_biUnion.mpr
      ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI.card_eq⟩,
        hmem_bad I c hI.isIndepSet⟩
  · refine ⟨fun _ _ ↦ false, fun I hI ↦ ?_⟩
    have hle : I.card ≤ Fintype.card B := I.card_le_univ
    have hcard := hI.card_eq
    omega

/-- `Finset.filter` formulation of `exists_neighborhoodSplitGraph_indepSetFree`: if every `b : B`
satisfies `d_B ≤ (Finset.univ.filter (fun a : A ↦ G.Adj (Sum.inl a) (Sum.inr b))).card` and
`(Fintype.card B).choose t * 2 ^ Fintype.card A < 2 ^ (t * d_B)`, then some cut family `c` makes
`neighborhoodSplitGraph G c` `t`-independent-set-free. -/
theorem exists_neighborhoodSplitGraph_indepSetFree_of_card_filter_ge {A B : Type*}
    [Fintype A] [Fintype B] {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {d_B t : ℕ}
    (hdeg : ∀ b : B, d_B ≤ ((Finset.univ : Finset A).filter
      (fun a ↦ G.Adj (Sum.inl a) (Sum.inr b))).card)
    (hbound : (Fintype.card B).choose t * 2 ^ Fintype.card A < 2 ^ (t * d_B)) :
    ∃ c : A → B → Bool, (neighborhoodSplitGraph G c).IndepSetFree t := by
  refine exists_neighborhoodSplitGraph_indepSetFree (fun b ↦ ?_) hbound
  have hcoe :
      ((((Finset.univ : Finset A).filter
        (fun a ↦ G.Adj (Sum.inl a) (Sum.inr b))) : Finset A) : Set A) =
        {a : A | G.Adj (Sum.inl a) (Sum.inr b)} := by
    ext a
    simp
  rw [← hcoe, Set.ncard_coe_finset]
  exact hdeg b

/-- **Combined Mubayi–Verstraëte neighborhood-split existence theorem.** For finite `A` and `B`,
if `(4 * ℓ + 2 : ℕ∞) < G.egirth`, every `b : B` has at least `d_B` neighbors in `A`, and
`(Fintype.card B).choose t * 2 ^ Fintype.card A < 2 ^ (t * d_B)`, then there exists a cut family
`c : A → B → Bool` such that `(2 * ℓ + 3 : ℕ∞) ≤ (neighborhoodSplitGraph G c).eoddGirth` and
`(neighborhoodSplitGraph G c).IndepSetFree t`. -/
theorem exists_neighborhoodSplitGraph_eoddGirth_ge_and_indepSetFree {A B : Type*}
    [Fintype A] [Fintype B] {G : SimpleGraph (A ⊕ B)} {ℓ d_B t : ℕ}
    (hg : (4 * ℓ + 2 : ℕ∞) < G.egirth)
    (hdeg : ∀ b : B, d_B ≤ {a : A | G.Adj (Sum.inl a) (Sum.inr b)}.ncard)
    (hbound : (Fintype.card B).choose t * 2 ^ Fintype.card A < 2 ^ (t * d_B)) :
    ∃ c : A → B → Bool,
      (2 * ℓ + 3 : ℕ∞) ≤ (neighborhoodSplitGraph G c).eoddGirth ∧
        (neighborhoodSplitGraph G c).IndepSetFree t := by
  obtain ⟨c, hc⟩ := exists_neighborhoodSplitGraph_indepSetFree hdeg hbound
  exact ⟨c, le_eoddGirth_neighborhoodSplitGraph_of_lt_egirth hg c, hc⟩

end OddGirthAndIndepSet

end PaperLib.SimpleGraph

end
