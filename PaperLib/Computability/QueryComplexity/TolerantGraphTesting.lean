module

public import PaperLib.Computability.QueryComplexity.DenseGraphTesting

import PaperLib.Combinatorics.SimpleGraph.Regularity.CutNormSampling
import PaperLib.Combinatorics.SimpleGraph.Regularity.GraphModification
import PaperLib.Combinatorics.SimpleGraph.Regularity.PartitionTransfer
import PaperLib.Combinatorics.Regularity.TwoColorSzemeredi
import PaperLib.Computability.QueryComplexity.CanonicalGraphTester
import PaperLib.Computability.QueryComplexity.SampleConcentration
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tolerant Dense-Graph Property Testing and the Fischer–Newman Theorem

This module establishes the equivalence between constant-query testability and constant-query
tolerant testability (distance approximation) for isomorphism-invariant graph properties in the
dense-graph model (Fischer–Newman 2007), together with standard-axiom base cases, a sharpness
counterexample at `ε₁ = ε₂`, and subgraph-freeness corollaries, proved wholly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Base case and hypothesis-sharpness counterexample**:
   - `QueryComplexity.IsGraphTestable.exists_tolerantGraphTester_zero`: for any
     isomorphism-invariant testable graph property `P` and `0 < ε₂`, `(P, 0, ε₂)` admits a
     constant-query tolerant tester directly from `IsEpsClose P 0 G ↔ P G`.
   - `QueryComplexity.not_exists_constant_query_tolerantTester_eq_zero`: no constant query bound
     `q` can `(0, 0)`-tolerantly test even edge-freeness `G = ⊥` across `Fin n`, proved via
     deterministic root-to-leaf unordered-pair coverage against single-edge graphs.
2. **Fischer–Newman theorem**:
   - `QueryComplexity.IsGraphTestable.isTolerantGraphTestable` (Fischer–Newman 2007): every
     isomorphism-invariant constant-query testable graph property in the dense-graph model is
     constant-query tolerantly testable for all `0 ≤ ε₁ < ε₂`, proved unconditionally via
     Goldreich–Trevisan canonicalization, Frieze–Kannan cut-norm sampling, simultaneous two-color
     Szemerédi regularity, coupling-partition transfer, and edge-resampling graph modification.
3. **Subgraph-freeness and clique-freeness corollaries**:
   - `SimpleGraph.isTolerantGraphTestable_free`: for every finite graph `H`, `H.Free` is
     constant-query tolerantly testable.
   - `SimpleGraph.exists_uniform_tolerantGraphTester_free`: for every pattern vertex count `h` and
     `0 ≤ ε₁ < ε₂`, there is a single uniform query bound `q` covering `(H.Free, ε₁, ε₂)`-tolerant
     testing simultaneously across all `h`-vertex pattern graphs `H`.
   - `SimpleGraph.isTolerantGraphTestable_cliqueFree`: for every `r : ℕ`, `CliqueFree r` is
     constant-query tolerantly testable.

## Main results

- `QueryComplexity.IsGraphTestable.exists_tolerantGraphTester_zero`: `(0, ε₂)`-tolerant testing
  under standard Lean axioms.
- `QueryComplexity.not_exists_constant_query_tolerantTester_eq_zero`: impossibility of
  constant-query `(0, 0)`-tolerant testing for `G = ⊥` under standard Lean axioms.
- `QueryComplexity.IsGraphTestable.isTolerantGraphTestable`: unconditional proof of the
  Fischer–Newman tolerant-testability theorem.
- `SimpleGraph.isTolerantGraphTestable_free`,
  `SimpleGraph.exists_uniform_tolerantGraphTester_free`,
  `SimpleGraph.isTolerantGraphTestable_cliqueFree`: tolerant testability of `H`-freeness (with
  uniform bound in `|W| = h`) and `r`-clique-freeness.

## References

- E. Fischer and I. Newman, *Testing versus estimation of graph properties*, SIAM J. Comput. 37
  (2007), no. 2, 482–501, Theorem 1.5.
- M. Parnas, D. Ron, and R. Rubinfeld, *Tolerant property testing and distance approximation*, J.
  Comput. System Sci. 72 (2006), no. 6, 1012–1042.
-/

public section

universe u w

open scoped Finset symmDiff

/-! ### Part 1: Unmarked Base Case and Sharpness Counterexample Under Standard Lean Axioms -/

namespace QueryComplexity

/-- **Zero-Tolerance Base Case**: for every isomorphism-invariant constant-query testable graph
property `P` and every `0 < ε₂`, `(P, 0, ε₂)` admits a constant-query tolerant tester under
standard Lean axioms. -/
theorem IsGraphTestable.exists_tolerantGraphTester_zero.{u₁}
    {P : ∀ ⦃V : Type u₁⦄ [Fintype V], SimpleGraph V → Prop}
    (hP : SimpleGraph.IsGraphProperty P)
    (htest : IsGraphTestable P)
    {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    ∃ q : ℕ, ∀ (V : Type u₁) [Fintype V],
      ∃ A : DenseGraphAlg V,
        A.queryComplexity ≤ q ∧ IsTolerantGraphTester (P (V := V)) 0 ε₂ A := by
  obtain ⟨q, hq⟩ := isGraphTestable_iff.mp htest hε₂
  have hPiff := SimpleGraph.isGraphProperty_iff.mp hP
  refine ⟨q, fun V _ ↦ ?_⟩
  obtain ⟨A, hAq, hAt⟩ := hq V
  rw [isGraphTester_iff] at hAt
  refine ⟨A, hAq, isTolerantGraphTester_iff.mpr ⟨?_, hAt.2⟩⟩
  intro G hclose
  have hPG : P G := (SimpleGraph.isEpsClose_zero_iff (fun ⦃G₁ G₂⦄ h ↦ hPiff h) G).mp hclose
  exact hAt.1 G hPG

private def pathSym2 {V : Type*} [DecidableEq V] :
    DTree (V × V) Bool Bool → (V × V → Bool) → Finset (Sym2 V)
  | .leaf _, _ => ∅
  | .node p k, x => insert s(p.1, p.2) (pathSym2 (k (x p)) x)

private lemma card_pathSym2_le_depth {V : Type*} [DecidableEq V]
    (T : DTree (V × V) Bool Bool) (x : V × V → Bool) :
    #(pathSym2 T x) ≤ T.depth := by
  induction T with
  | leaf b => simp [pathSym2]
  | node p k ih =>
    rw [pathSym2, DTree.depth_node]
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Nat.add_comm _ 1]
    exact Nat.add_le_add_left
      ((ih (x p)).trans (Finset.le_sup (f := fun b ↦ (k b).depth) (Finset.mem_univ (x p)))) 1

private lemma eval_eq_of_eq_on_pathSym2 {V : Type*} [DecidableEq V]
    (T : DTree (V × V) Bool Bool) (x y : V × V → Bool)
    (hxy : ∀ p : V × V, s(p.1, p.2) ∈ pathSym2 T x → y p = x p) :
    T.eval y = T.eval x := by
  induction T with
  | leaf b => rfl
  | node p k ih =>
    have hp : y p = x p := hxy p (Finset.mem_insert_self _ _)
    rw [DTree.eval_node, DTree.eval_node, hp]
    exact ih (x p) fun q hq ↦ hxy q (Finset.mem_insert_of_mem hq)

/-- **Sharpness of `ε₁ < ε₂` for Tolerant Graph Testing**: no constant query bound `q` can
`(0, 0)`-tolerantly test edge-freeness `G = ⊥` uniformly over `Fin n`. -/
theorem not_exists_constant_query_tolerantTester_eq_zero :
    ¬ ∃ q : ℕ, ∀ (n : ℕ), ∃ A : DenseGraphAlg (Fin n),
      A.queryComplexity ≤ q ∧
        IsTolerantGraphTester (fun G : SimpleGraph (Fin n) ↦ G = ⊥) 0 0 A := by
  rintro ⟨q, hq⟩
  let n : ℕ := 2 * q + 4
  obtain ⟨A, hAq, hAtol⟩ := hq n
  rw [isTolerantGraphTester_iff] at hAtol
  let Etop : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let Ge : Sym2 (Fin n) → SimpleGraph (Fin n) := fun e ↦ SimpleGraph.fromEdgeSet {e}
  have hacc_bot : 2 / 3 ≤ A.acceptProb (⊥ : SimpleGraph (Fin n)) :=
    hAtol.1 ⊥ (SimpleGraph.IsEpsClose.of_prop le_rfl rfl)
  have hacc_Ge : ∀ e ∈ Etop, A.acceptProb (Ge e) ≤ 1 / 3 := by
    intro e he
    rw [← A.two_div_three_le_rejectProb_iff]
    refine hAtol.2 (Ge e) (SimpleGraph.isEpsFar_iff.mpr fun G' hG' ↦ ?_)
    subst hG'
    have hne_bot : Ge e ≠ ⊥ := by
      induction e using Sym2.inductionOn with
      | _ u v =>
        have huv : u ≠ v := SimpleGraph.mem_edgeFinset.mp he
        intro hEq
        have hadj : (Ge s(u, v)).Adj u v := by
          dsimp only [Ge]; rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨Set.mem_singleton _, huv⟩
        rw [hEq] at hadj
        exact hadj
    have hnot_iso : ¬ Nonempty (Ge e ≃g (⊥ : SimpleGraph (Fin n))) := by
      rintro ⟨φ⟩
      apply hne_bot
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      exact fun huv ↦ φ.map_rel_iff.mpr huv
    have hne0 : (Ge e).graphEditDist ⊥ ≠ 0 :=
      fun h0 ↦ hnot_iso (SimpleGraph.graphEditDist_eq_zero_iff.mp h0)
    exact lt_of_le_of_ne (SimpleGraph.graphEditDist_nonneg _ _) hne0.symm
  have hlow : (#Etop : ℝ) / 3 ≤ ∑ e ∈ Etop, (A.acceptProb ⊥ - A.acceptProb (Ge e)) := by
    calc
      (#Etop : ℝ) / 3 = ∑ _ ∈ Etop, (1 / 3 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ e ∈ Etop, (A.acceptProb ⊥ - A.acceptProb (Ge e)) :=
        Finset.sum_le_sum fun e he ↦ by linarith [hacc_Ge e he]
  have htree_sum : ∀ s : Fin A.numSeeds,
      ∑ e ∈ Etop,
        ((if (A.tree s).eval (adjOracle (⊥ : SimpleGraph (Fin n))) = true then (1 : ℝ) else 0) -
          (if (A.tree s).eval (adjOracle (Ge e)) = true then 1 else 0)) ≤ (q : ℝ) := by
    intro s
    let Pset := pathSym2 (A.tree s) (adjOracle (⊥ : SimpleGraph (Fin n)))
    have hterm : ∀ e ∈ Etop,
        ((if (A.tree s).eval (adjOracle (⊥ : SimpleGraph (Fin n))) = true then (1 : ℝ) else 0) -
          (if (A.tree s).eval (adjOracle (Ge e)) = true then 1 else 0)) ≤
          if e ∈ Pset then 1 else 0 := by
      intro e _
      by_cases heP : e ∈ Pset
      · simp only [heP, ite_true]; split_ifs <;> norm_num
      · simp only [heP, ite_false]
        have heval_eq : (A.tree s).eval (adjOracle (Ge e)) =
            (A.tree s).eval (adjOracle (⊥ : SimpleGraph (Fin n))) := by
          refine eval_eq_of_eq_on_pathSym2 (A.tree s) _ _ fun p hp ↦ ?_
          have hpne : s(p.1, p.2) ≠ e := fun hEq ↦ heP (hEq ▸ hp)
          have hnadj : ¬ (Ge e).Adj p.1 p.2 := by
            dsimp only [Ge]; rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
            exact fun h ↦ hpne h.1
          rw [(adjOracle_apply_eq_false_iff (Ge e) p).mpr hnadj,
            (adjOracle_apply_eq_false_iff (⊥ : SimpleGraph (Fin n)) p).mpr (by simp)]
        rw [heval_eq, sub_self]
    calc
      ∑ e ∈ Etop,
          ((if (A.tree s).eval (adjOracle (⊥ : SimpleGraph (Fin n))) = true then (1 : ℝ) else 0) -
            (if (A.tree s).eval (adjOracle (Ge e)) = true then 1 else 0))
        ≤ ∑ e ∈ Etop, if e ∈ Pset then (1 : ℝ) else 0 := Finset.sum_le_sum hterm
      _ = (#(Etop.filter (· ∈ Pset)) : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (#Pset : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      _ ≤ ((A.tree s).depth : ℝ) := by exact_mod_cast card_pathSym2_le_depth (A.tree s) _
      _ ≤ (A.queryComplexity : ℝ) := by
        rw [A.queryComplexity_def]
        exact_mod_cast Finset.le_sup (f := fun r ↦ (A.tree r).depth) (Finset.mem_univ s)
      _ ≤ (q : ℝ) := by exact_mod_cast hAq
  have hup : ∑ e ∈ Etop, (A.acceptProb ⊥ - A.acceptProb (Ge e)) ≤ (q : ℝ) := by
    have hrew : ∀ e : Sym2 (Fin n),
        A.acceptProb ⊥ - A.acceptProb (Ge e) =
          ∑ s : Fin A.numSeeds, A.prob s *
            ((if (A.tree s).eval (adjOracle (⊥ : SimpleGraph (Fin n))) = true
                then (1 : ℝ) else 0) -
              (if (A.tree s).eval (adjOracle (Ge e)) = true then 1 else 0)) := by
      intro e
      rw [DenseGraphAlg.acceptProb_def, DenseGraphAlg.acceptProb_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hrew]
    rw [Finset.sum_comm]
    calc
      ∑ s : Fin A.numSeeds, ∑ e ∈ Etop, A.prob s *
          ((if (A.tree s).eval (adjOracle (⊥ : SimpleGraph (Fin n))) = true
              then (1 : ℝ) else 0) -
            (if (A.tree s).eval (adjOracle (Ge e)) = true then 1 else 0))
        = ∑ s : Fin A.numSeeds, A.prob s * ∑ e ∈ Etop,
            ((if (A.tree s).eval (adjOracle (⊥ : SimpleGraph (Fin n))) = true
                then (1 : ℝ) else 0) -
              (if (A.tree s).eval (adjOracle (Ge e)) = true then 1 else 0)) :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ s : Fin A.numSeeds, A.prob s * (q : ℝ) :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (htree_sum s) (A.isProbVec_prob.nonneg s)
      _ = (∑ s : Fin A.numSeeds, A.prob s) * (q : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (q : ℝ) := by rw [A.isProbVec_prob.sum_eq_one, one_mul]
  have hcard_le : #Etop ≤ 3 * q := by
    have hR : (#Etop : ℝ) ≤ 3 * (q : ℝ) := by linarith
    exact_mod_cast hR
  have hcard_eq : #Etop = n.choose 2 := by
    dsimp only [Etop]
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  rw [hcard_eq] at hcard_le
  have hchoose : n.choose 2 = (q + 2) * (2 * q + 3) := by
    dsimp only [n]
    rw [Nat.choose_two_right]
    have hsub : 2 * q + 4 - 1 = 2 * q + 3 := by omega
    have hmul : (2 * q + 4) * (2 * q + 4 - 1) = 2 * ((q + 2) * (2 * q + 3)) := by
      rw [hsub]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  rw [hchoose] at hcard_le
  nlinarith

/-! ### Part 2: Auxiliary Bounds and the Fischer–Newman (2007) Theorem -/

private lemma card_part_bounds_equipartition {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} (hP : P.IsEquipartition)
    {A : Finset V} (hA : A ∈ P.parts) (hsize : 4 * #P.parts ≤ Fintype.card V) :
    3 / (4 * (#P.parts : ℝ)) ≤ (#A : ℝ) / (Fintype.card V : ℝ) ∧
      (#A : ℝ) / (Fintype.card V : ℝ) ≤ 5 / (4 * (#P.parts : ℝ)) := by
  have hk_pos : 0 < #P.parts := Finset.card_pos.mpr ⟨A, hA⟩
  have hV_pos : 0 < Fintype.card V := by omega
  have h1 : Fintype.card V / #P.parts ≤ #A := by
    simpa [Finset.card_univ] using hP.average_le_card_part hA
  have h2 : #A ≤ Fintype.card V / #P.parts + 1 := by
    simpa [Finset.card_univ] using hP.card_part_le_average_add_one hA
  have hdiv_add : Fintype.card V / #P.parts * #P.parts + Fintype.card V % #P.parts =
      Fintype.card V := Nat.div_add_mod' (Fintype.card V) #P.parts
  have hmod : Fintype.card V % #P.parts < #P.parts := Nat.mod_lt _ hk_pos
  have hmul_le : #P.parts * (Fintype.card V / #P.parts) ≤ Fintype.card V :=
    Nat.mul_div_le _ _
  have hlow_nat : 3 * Fintype.card V ≤ 4 * (#P.parts * #A) := by
    have hmul_a : Fintype.card V ≤ #P.parts * #A + #P.parts := by
      have hmul_h1 : #P.parts * (Fintype.card V / #P.parts) ≤ #P.parts * #A :=
        Nat.mul_le_mul_left _ h1
      nlinarith
    omega
  have hhigh_nat : 4 * (#P.parts * #A) ≤ 5 * Fintype.card V := by
    have hmul_h2 : #P.parts * #A ≤ Fintype.card V + #P.parts := by
      calc #P.parts * #A ≤ #P.parts * (Fintype.card V / #P.parts + 1) :=
            Nat.mul_le_mul_left _ h2
        _ = #P.parts * (Fintype.card V / #P.parts) + #P.parts := by ring
        _ ≤ Fintype.card V + #P.parts := Nat.add_le_add_right hmul_le _
    omega
  have hkR : (0 : ℝ) < #P.parts := Nat.cast_pos.mpr hk_pos
  have hVR : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hV_pos
  have hlowR : 3 * (Fintype.card V : ℝ) ≤ 4 * ((#P.parts : ℝ) * (#A : ℝ)) := by
    exact_mod_cast hlow_nat
  have hhighR : 4 * ((#P.parts : ℝ) * (#A : ℝ)) ≤ 5 * (Fintype.card V : ℝ) := by
    exact_mod_cast hhigh_nat
  exact ⟨(div_le_div_iff₀ (by positivity) hVR).mpr (by linarith),
    (div_le_div_iff₀ hVR (by positivity)).mpr (by linarith)⟩

private lemma sum_sum_finpartition {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (f : V → V → ℝ) :
    ∑ u : V, ∑ v : V, f u v = ∑ A ∈ P.parts, ∑ B ∈ P.parts, ∑ u ∈ A, ∑ v ∈ B, f u v := by
  have hrow : ∀ g : V → ℝ, ∑ u : V, g u = ∑ A ∈ P.parts, ∑ u ∈ A, g u := fun g ↦ by
    have hbi : ∑ A ∈ P.parts, ∑ u ∈ A, g u = ∑ u ∈ P.parts.biUnion id, g u :=
      (Finset.sum_biUnion fun _ h1 _ h2 hne ↦ P.disjoint h1 h2 hne).symm
    change ∑ u ∈ Finset.univ, g u = _
    rw [hbi, P.biUnion_parts]
  exact (hrow _).trans (Finset.sum_congr rfl fun _ _ ↦
    (Finset.sum_congr rfl fun _ _ ↦ hrow _).trans Finset.sum_comm)

private lemma sum_sum_ite_adj_ne_eq_two_mul_labeledEditEdges {V : Type*} [Fintype V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj] :
    ∑ u : V, ∑ v : V, (if G.Adj u v ≠ G'.Adj u v then (1 : ℝ) else 0) =
      2 * (G.labeledEditEdges G' : ℝ) := by
  classical
  let E : Finset (Sym2 V) := G.edgeFinset ∆ G'.edgeFinset
  let P : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ≠ G'.Adj p.1 p.2
  have hiff : ∀ u v : V, s(u, v) ∈ E ↔ G.Adj u v ≠ G'.Adj u v := fun u v ↦ by
    simp only [E, Finset.mem_symmDiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ne_eq]
    by_cases h1 : G.Adj u v <;> by_cases h2 : G'.Adj u v <;> simp [h1, h2]
  have hsum : ∑ u : V, ∑ v : V, (if G.Adj u v ≠ G'.Adj u v then (1 : ℝ) else 0) = (#P : ℝ) := by
    rw [← Fintype.sum_prod_type']
    simp only [P, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ E := fun p hp ↦ (hiff p.1 p.2).mpr (Finset.mem_filter.mp hp).2
  have hfib : ∀ e ∈ E, #{p ∈ P | s(p.1, p.2) = e} = 2 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y ≠ G'.Adj x y := (hiff x y).mp he
      have hne : x ≠ y := fun h ↦ by subst h; simp at hxy
      have hset : P.filter (fun p : V × V ↦ s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, P, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨_, huv⟩ ↦ Sym2.eq_iff.mp huv, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hxy, rfl⟩
        · exact ⟨by simpa [G.adj_comm, G'.adj_comm] using hxy, Sym2.eq_swap⟩
      rw [hset, Finset.card_pair (fun h ↦ hne (Prod.mk.inj h).1)]
  have hcard : #P = 2 * #E := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : V × V ↦ s(p.1, p.2))
      (fun p hp ↦ Finset.mem_coe.mpr (hmaps p hp)),
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum, hcard, SimpleGraph.labeledEditEdges_eq_card_symmDiff]
  push_cast; ring

private lemma abs_sum_interedges_density_diff_le {s : ℕ} (hs : 0 < s)
    (H₀ H' : SimpleGraph (Fin s)) [DecidableRel H₀.Adj] [DecidableRel H'.Adj]
    (P_α : Finpartition (Finset.univ : Finset (Fin s))) :
    ∑ A : P_α.parts, ∑ B : P_α.parts,
        (if A ≠ B then
          |(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| *
            ((#A.1 : ℝ) / (s : ℝ)) * ((#B.1 : ℝ) / (s : ℝ)) else 0) ≤
      2 * (H₀.labeledEditEdges H' : ℝ) / (s : ℝ) ^ 2 := by
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hcard_inter : ∀ (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (A B : Finset (Fin s)),
      (#(G.interedges A B) : ℝ) = ∑ u ∈ A, ∑ v ∈ B, (if G.Adj u v then (1 : ℝ) else 0) :=
    fun G _ A B ↦ by
      rw [G.interedges_def, Finset.card_filter, Finset.sum_product]; push_cast
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        split_ifs <;> norm_num
  have hterm : ∀ A B : P_α.parts,
      (if A ≠ B then
        |(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| *
          ((#A.1 : ℝ) / (s : ℝ)) * ((#B.1 : ℝ) / (s : ℝ)) else 0) ≤
      (∑ u ∈ A.1, ∑ v ∈ B.1, (if H₀.Adj u v ≠ H'.Adj u v then (1 : ℝ) else 0)) / (s : ℝ) ^ 2 := by
    intro A B
    split_ifs with hne
    · have hed : |(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| *
          ((#A.1 : ℝ) * (#B.1 : ℝ)) =
          |(#(H'.interedges A.1 B.1) : ℝ) - (#(H₀.interedges A.1 B.1) : ℝ)| := by
        rw [← H'.card_mul_card_mul_edgeDensity_real A.1 B.1,
          ← H₀.card_mul_card_mul_edgeDensity_real A.1 B.1,
          ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (#A.1 : ℝ) * (#B.1 : ℝ))]
        ring
      have hdiff_le : |(#(H'.interedges A.1 B.1) : ℝ) - (#(H₀.interedges A.1 B.1) : ℝ)| ≤
          ∑ u ∈ A.1, ∑ v ∈ B.1, (if H₀.Adj u v ≠ H'.Adj u v then (1 : ℝ) else 0) := by
        rw [hcard_inter H', hcard_inter H₀, ← Finset.sum_sub_distrib]
        calc |∑ u ∈ A.1, (∑ v ∈ B.1, (if H'.Adj u v then (1 : ℝ) else 0) -
              ∑ v ∈ B.1, (if H₀.Adj u v then (1 : ℝ) else 0))|
            ≤ ∑ u ∈ A.1, |∑ v ∈ B.1, (if H'.Adj u v then (1 : ℝ) else 0) -
                ∑ v ∈ B.1, (if H₀.Adj u v then (1 : ℝ) else 0)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ u ∈ A.1, |∑ v ∈ B.1, ((if H'.Adj u v then (1 : ℝ) else 0) -
                (if H₀.Adj u v then (1 : ℝ) else 0))| :=
              Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_sub_distrib]
          _ ≤ ∑ u ∈ A.1, ∑ v ∈ B.1,
                |(if H'.Adj u v then (1 : ℝ) else 0) - (if H₀.Adj u v then (1 : ℝ) else 0)| :=
              Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ = ∑ u ∈ A.1, ∑ v ∈ B.1, (if H₀.Adj u v ≠ H'.Adj u v then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
              by_cases h1 : H₀.Adj u v <;> by_cases h2 : H'.Adj u v <;> simp [h1, h2]
      have hmul_eq : |(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| *
          ((#A.1 : ℝ) / (s : ℝ)) * ((#B.1 : ℝ) / (s : ℝ)) =
          (|(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| *
            ((#A.1 : ℝ) * (#B.1 : ℝ))) / (s : ℝ) ^ 2 := by ring
      rw [hmul_eq, hed]
      exact div_le_div_of_nonneg_right hdiff_le (sq_nonneg _)
    · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> norm_num) (sq_nonneg _)
  calc ∑ A : P_α.parts, ∑ B : P_α.parts, _
      ≤ ∑ A : P_α.parts, ∑ B : P_α.parts,
          (∑ u ∈ A.1, ∑ v ∈ B.1, (if H₀.Adj u v ≠ H'.Adj u v then (1 : ℝ) else 0)) / (s : ℝ) ^ 2 :=
        Finset.sum_le_sum fun A _ ↦ Finset.sum_le_sum fun B _ ↦ hterm A B
    _ = (∑ A ∈ P_α.parts, ∑ B ∈ P_α.parts, ∑ u ∈ A, ∑ v ∈ B,
          (if H₀.Adj u v ≠ H'.Adj u v then (1 : ℝ) else 0)) / (s : ℝ) ^ 2 := by
        simp_rw [← Finset.sum_div]
        congr 1
        rw [← Finset.sum_coe_sort P_α.parts]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        exact Finset.sum_coe_sort P_α.parts
          (fun B ↦ ∑ u ∈ A.1, ∑ v ∈ B, (if H₀.Adj u v ≠ H'.Adj u v then (1 : ℝ) else 0))
    _ = (∑ u : Fin s, ∑ v : Fin s,
          (if H₀.Adj u v ≠ H'.Adj u v then (1 : ℝ) else 0)) / (s : ℝ) ^ 2 := by
        rw [← sum_sum_finpartition P_α]
    _ = 2 * (H₀.labeledEditEdges H' : ℝ) / (s : ℝ) ^ 2 := by
        rw [sum_sum_ite_adj_ne_eq_two_mul_labeledEditEdges]

private lemma edit_sum_transfer_bound {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hs : 0 < s) (hV : 0 < Fintype.card V)
    (H₀ H' : SimpleGraph (Fin s)) [DecidableRel H₀.Adj] [DecidableRel H'.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P_α : Finpartition (Finset.univ : Finset (Fin s)))
    (P_β : Finpartition (Finset.univ : Finset V))
    (φ : P_α.parts ≃ P_β.parts) (d : Finset V → Finset V → ℝ)
    (hd_eq : ∀ A B : P_α.parts, d (φ A).1 (φ B).1 = (H'.edgeDensity A.1 B.1 : ℝ))
    {η_size C_dens : ℝ} (hη_size : 0 ≤ η_size) (hC_dens : 0 ≤ C_dens)
    (hsize : ∀ A : P_α.parts,
      |(#(φ A).1 : ℝ) / (Fintype.card V : ℝ) - (#A.1 : ℝ) / (s : ℝ)| ≤ η_size)
    (hdens : ∀ A B : P_α.parts, A ≠ B →
      |(G.edgeDensity (φ A).1 (φ B).1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| ≤ C_dens) :
    (1 / 2 : ℝ) * ∑ X ∈ P_β.parts, ∑ Y ∈ P_β.parts with X ≠ Y,
        |d X Y - (G.edgeDensity X Y : ℝ)| * (#X : ℝ) * (#Y : ℝ) ≤
      ((H₀.labeledEditEdges H' : ℝ) / (s : ℝ) ^ 2 +
        (1 / 2 : ℝ) * C_dens + (#P_α.parts : ℝ) * η_size) * (Fintype.card V : ℝ) ^ 2 := by
  let v : ℝ := (Fintype.card V : ℝ)
  have hvpos : 0 < v := Nat.cast_pos.mpr hV
  have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  let pA : P_α.parts → ℝ := fun A ↦ (#A.1 : ℝ) / (s : ℝ)
  let qA : P_α.parts → ℝ := fun A ↦ (#(φ A).1 : ℝ) / v
  have hpA0 : ∀ A, 0 ≤ pA A := fun _ ↦ by positivity
  have hqA0 : ∀ A, 0 ≤ qA A := fun _ ↦ by positivity
  have hpA1 : ∑ A : P_α.parts, pA A = 1 := by
    simp only [pA, ← Finset.sum_div]
    rw [P_α.sum_card_subtype, Finset.card_univ, Fintype.card_fin, div_self hspos.ne']
  have hqA1 : ∑ A : P_α.parts, qA A = 1 := by
    simp only [qA, ← Finset.sum_div, Equiv.sum_comp φ (fun B : P_β.parts ↦ (#B.1 : ℝ))]
    rw [P_β.sum_card_subtype, Finset.card_univ, div_self hvpos.ne']
  have hrew : ∑ X ∈ P_β.parts, ∑ Y ∈ P_β.parts with X ≠ Y,
        |d X Y - (G.edgeDensity X Y : ℝ)| * (#X : ℝ) * (#Y : ℝ) =
      v ^ 2 * ∑ A : P_α.parts, ∑ B : P_α.parts,
        if A ≠ B then
          |d (φ A).1 (φ B).1 - (G.edgeDensity (φ A).1 (φ B).1 : ℝ)| * (qA A * qA B)
        else 0 := by
    have hs1 : ∑ X ∈ P_β.parts, ∑ Y ∈ P_β.parts with X ≠ Y,
          |d X Y - (G.edgeDensity X Y : ℝ)| * (#X : ℝ) * (#Y : ℝ) =
        ∑ X : P_β.parts, ∑ Y : P_β.parts,
          if X ≠ Y then |d X.1 Y.1 - (G.edgeDensity X.1 Y.1 : ℝ)| *
            (#X.1 : ℝ) * (#Y.1 : ℝ) else 0 := by
      rw [← Finset.sum_coe_sort P_β.parts]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [Finset.sum_filter, ← Finset.sum_coe_sort P_β.parts]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      simp [Subtype.coe_injective.ne_iff]
    rw [hs1, ← Equiv.sum_comp φ (fun X : P_β.parts ↦ ∑ Y : P_β.parts,
      if X ≠ Y then |d X.1 Y.1 - (G.edgeDensity X.1 Y.1 : ℝ)| * (#X.1 : ℝ) * (#Y.1 : ℝ) else 0)]
    simp_rw [← Equiv.sum_comp φ (fun Y : P_β.parts ↦
      if φ _ ≠ Y then |d (φ _).1 Y.1 - (G.edgeDensity (φ _).1 Y.1 : ℝ)| *
        (#(φ _).1 : ℝ) * (#Y.1 : ℝ) else 0)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    simp only [φ.injective.ne_iff]
    split_ifs
    · dsimp only [qA]; field_simp
    · ring
  have hpt : ∀ A B : P_α.parts,
      (if A ≠ B then |d (φ A).1 (φ B).1 - (G.edgeDensity (φ A).1 (φ B).1 : ℝ)| *
          (qA A * qA B) else 0) ≤
        (if A ≠ B then |(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| *
            pA A * pA B else 0) +
          (η_size * qA B + pA A * η_size) +
          C_dens * (qA A * qA B) := by
    intro A B
    split_ifs with hne
    · have hd1 : |(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| ≤ 1 := by
        have h0a : (0 : ℝ) ≤ H'.edgeDensity A.1 B.1 := mod_cast H'.edgeDensity_nonneg _ _
        have h1a : (H'.edgeDensity A.1 B.1 : ℝ) ≤ 1 := mod_cast H'.edgeDensity_le_one _ _
        have h0b : (0 : ℝ) ≤ H₀.edgeDensity A.1 B.1 := mod_cast H₀.edgeDensity_nonneg _ _
        have h1b : (H₀.edgeDensity A.1 B.1 : ℝ) ≤ 1 := mod_cast H₀.edgeDensity_le_one _ _
        rw [abs_sub_le_iff]; constructor <;> linarith
      have htri : |d (φ A).1 (φ B).1 - (G.edgeDensity (φ A).1 (φ B).1 : ℝ)| ≤
          |(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| + C_dens := by
        rw [hd_eq A B]
        have hsub := abs_sub_le (H'.edgeDensity A.1 B.1 : ℝ)
          (H₀.edgeDensity A.1 B.1 : ℝ) (G.edgeDensity (φ A).1 (φ B).1 : ℝ)
        have hcd := hdens A B hne
        rw [abs_sub_comm] at hcd
        linarith
      have hqp : qA A * qA B - pA A * pA B ≤ η_size * qA B + pA A * η_size := by
        have hA' : qA A - pA A ≤ η_size := (abs_le.mp (hsize A)).2
        have hB' : qA B - pA B ≤ η_size := (abs_le.mp (hsize B)).2
        have h1 := mul_le_mul_of_nonneg_right hA' (hqA0 B)
        have h2 := mul_le_mul_of_nonneg_left hB' (hpA0 A)
        linarith
      have hterm1 : |(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| *
            (qA A * qA B) ≤
          |(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| * pA A * pA B +
            (η_size * qA B + pA A * η_size) := by
        have hnn : 0 ≤ |(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| := abs_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hqp hnn
        have hsub : |(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| *
              (η_size * qA B + pA A * η_size) ≤
            1 * (η_size * qA B + pA A * η_size) :=
          mul_le_mul_of_nonneg_right hd1 (add_nonneg (mul_nonneg hη_size (hqA0 B))
            (mul_nonneg (hpA0 A) hη_size))
        nlinarith
      have hterm2 : |d (φ A).1 (φ B).1 - (G.edgeDensity (φ A).1 (φ B).1 : ℝ)| * (qA A * qA B) ≤
          (|(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| + C_dens) *
            (qA A * qA B) :=
        mul_le_mul_of_nonneg_right htri (mul_nonneg (hqA0 A) (hqA0 B))
      linarith
    · have h1 : 0 ≤ η_size * qA B + pA A * η_size :=
        add_nonneg (mul_nonneg hη_size (hqA0 B)) (mul_nonneg (hpA0 A) hη_size)
      have h2 : 0 ≤ C_dens * (qA A * qA B) :=
        mul_nonneg hC_dens (mul_nonneg (hqA0 A) (hqA0 B))
      linarith
  have hsum_le : ∑ A : P_α.parts, ∑ B : P_α.parts,
        (if A ≠ B then |d (φ A).1 (φ B).1 - (G.edgeDensity (φ A).1 (φ B).1 : ℝ)| *
          (qA A * qA B) else 0) ≤
      2 * (H₀.labeledEditEdges H' : ℝ) / (s : ℝ) ^ 2 +
        2 * (#P_α.parts : ℝ) * η_size + C_dens := by
    have hs_edit := abs_sum_interedges_density_diff_le hs H₀ H' P_α
    have hs_eta : ∑ A : P_α.parts, ∑ B : P_α.parts, (η_size * qA B + pA A * η_size) =
        2 * (#P_α.parts : ℝ) * η_size := by
      have h1 : ∑ A : P_α.parts, ∑ B : P_α.parts, η_size * qA B = (#P_α.parts : ℝ) * η_size := by
        calc ∑ A : P_α.parts, ∑ B : P_α.parts, η_size * qA B
            = ∑ _A : P_α.parts, η_size * ∑ B : P_α.parts, qA B :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
          _ = (#P_α.parts : ℝ) * η_size := by
                rw [Finset.sum_congr rfl fun _ _ ↦ by rw [hqA1, mul_one],
                  Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have h2 : ∑ x : P_α.parts, ∑ _y : P_α.parts, pA x * η_size = (#P_α.parts : ℝ) * η_size := by
        calc ∑ x : P_α.parts, ∑ _y : P_α.parts, pA x * η_size
            = ∑ x : P_α.parts, (#P_α.parts : ℝ) * (pA x * η_size) :=
                Finset.sum_congr rfl fun _ _ ↦ by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          _ = (#P_α.parts : ℝ) * ((∑ x : P_α.parts, pA x) * η_size) := by
                rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = (#P_α.parts : ℝ) * η_size := by rw [hpA1, one_mul]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
      ring
    have hs_cdens : ∑ A : P_α.parts, ∑ B : P_α.parts, C_dens * (qA A * qA B) = C_dens := by
      calc ∑ A : P_α.parts, ∑ B : P_α.parts, C_dens * (qA A * qA B)
          = ∑ A : P_α.parts, (C_dens * qA A) * ∑ B : P_α.parts, qA B :=
              Finset.sum_congr rfl fun A _ ↦ by simp_rw [Finset.mul_sum, mul_assoc]
        _ = C_dens := by simp only [hqA1, mul_one]; rw [← Finset.mul_sum, hqA1, mul_one]
    calc ∑ A : P_α.parts, ∑ B : P_α.parts, _
        ≤ ∑ A : P_α.parts, ∑ B : P_α.parts,
            ((if A ≠ B then |(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| *
                pA A * pA B else 0) +
              (η_size * qA B + pA A * η_size) + C_dens * (qA A * qA B)) :=
          Finset.sum_le_sum fun A _ ↦ Finset.sum_le_sum fun B _ ↦ hpt A B
      _ = (∑ A : P_α.parts, ∑ B : P_α.parts,
            if A ≠ B then |(H'.edgeDensity A.1 B.1 : ℝ) - (H₀.edgeDensity A.1 B.1 : ℝ)| *
              pA A * pA B else 0) +
            (∑ A : P_α.parts, ∑ B : P_α.parts, (η_size * qA B + pA A * η_size)) +
            (∑ A : P_α.parts, ∑ B : P_α.parts, C_dens * (qA A * qA B)) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ 2 * (H₀.labeledEditEdges H' : ℝ) / (s : ℝ) ^ 2 +
            2 * (#P_α.parts : ℝ) * η_size + C_dens := by
          rw [hs_eta, hs_cdens]; exact add_le_add (add_le_add hs_edit le_rfl) le_rfl
  rw [hrew]
  calc (1 / 2 : ℝ) * (v ^ 2 * ∑ A : P_α.parts, ∑ B : P_α.parts, _)
      ≤ (1 / 2 : ℝ) * (v ^ 2 * (2 * (H₀.labeledEditEdges H' : ℝ) / (s : ℝ) ^ 2 +
          2 * (#P_α.parts : ℝ) * η_size + C_dens)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg v)) (by norm_num)
    _ = ((H₀.labeledEditEdges H' : ℝ) / (s : ℝ) ^ 2 +
          (1 / 2 : ℝ) * C_dens + (#P_α.parts : ℝ) * η_size) * v ^ 2 := by ring

private lemma nonUniforms_card_le_sq {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset α)) {ε : ℝ} (hε : 0 ≤ ε)
    (hP : P.IsUniform G ε) :
    (#(P.nonUniforms G ε) : ℝ) ≤ ε * (#P.parts : ℝ) ^ 2 := by
  have h1 : (#(P.nonUniforms G ε) : ℝ) ≤ ((#P.parts * (#P.parts - 1) : ℕ) : ℝ) * ε := hP
  have h2 : ((#P.parts * (#P.parts - 1) : ℕ) : ℝ) ≤ (#P.parts : ℝ) ^ 2 := by
    have hnat : #P.parts * (#P.parts - 1) ≤ #P.parts ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact_mod_cast hnat
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 hε).trans_eq (mul_comm _ _))

private lemma build_bad_pairs_bound {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ H' : SimpleGraph (Fin s)) [DecidableRel H₀.Adj] [DecidableRel H'.Adj]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (P_α : Finpartition (Finset.univ : Finset (Fin s)))
    (P_β : Finpartition (Finset.univ : Finset V))
    (φ : P_α.parts ≃ P_β.parts)
    {ε_reg ε_in ε_out η_extra η_bad ε_bad : ℝ}
    (hε_reg : 0 ≤ ε_reg) (hreg_out : ε_reg ≤ ε_out)
    (hU_H' : P_α.IsUniform H' ε_reg) (hU_H₀ : P_α.IsUniform H₀ ε_reg)
    (h_tr : (#(Finset.univ.filter fun p : P_α.parts × P_α.parts ↦
        p.1 ≠ p.2 ∧ H₀.IsUniform ε_reg p.1.1 p.2.1 ∧
          ¬ G.IsUniform ε_in (φ p.1).1 (φ p.2).1) : ℝ) ≤ η_extra * (#P_α.parts : ℝ) ^ 2)
    (h_gm : (#(P_β.parts.offDiag.filter fun p ↦
        G.IsUniform ε_in p.1 p.2 ∧ ¬ G'.IsUniform ε_out p.1 p.2) : ℝ) ≤
      η_bad * (#P_β.parts : ℝ) ^ 2)
    (hsum_bad : 2 * ε_reg + η_extra + η_bad ≤ ε_bad) :
    ∃ bad : Finset (P_α.parts × P_α.parts),
      (#bad : ℝ) ≤ ε_bad * (#P_α.parts : ℝ) ^ 2 ∧
      ∀ A B : P_α.parts, A ≠ B → (A, B) ∉ bad →
        H'.IsUniform ε_out A.1 B.1 ∧ G'.IsUniform ε_out (φ A).1 (φ B).1 := by
  classical
  let bad : Finset (P_α.parts × P_α.parts) := Finset.univ.filter fun p ↦
    p.1 ≠ p.2 ∧ (¬ H'.IsUniform ε_reg p.1.1 p.2.1 ∨ ¬ H₀.IsUniform ε_reg p.1.1 p.2.1 ∨
      ¬ G.IsUniform ε_in (φ p.1).1 (φ p.2).1 ∨ ¬ G'.IsUniform ε_out (φ p.1).1 (φ p.2).1)
  let S₁ : Finset (P_α.parts × P_α.parts) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ ¬ H'.IsUniform ε_reg p.1.1 p.2.1
  let S₂ : Finset (P_α.parts × P_α.parts) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ ¬ H₀.IsUniform ε_reg p.1.1 p.2.1
  let S₃ : Finset (P_α.parts × P_α.parts) := Finset.univ.filter fun p ↦
    p.1 ≠ p.2 ∧ H₀.IsUniform ε_reg p.1.1 p.2.1 ∧ ¬ G.IsUniform ε_in (φ p.1).1 (φ p.2).1
  let S₄ : Finset (P_α.parts × P_α.parts) := Finset.univ.filter fun p ↦
    p.1 ≠ p.2 ∧ G.IsUniform ε_in (φ p.1).1 (φ p.2).1 ∧ ¬ G'.IsUniform ε_out (φ p.1).1 (φ p.2).1
  have hsub : bad ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    intro p hp
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hne, h1 | h2 | h3 | h4⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h1⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h2⟩)))
    · by_cases h0 : H₀.IsUniform ε_reg p.1.1 p.2.1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h0, h3⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h0⟩)))
    · by_cases h0 : H₀.IsUniform ε_reg p.1.1 p.2.1
      · by_cases h1' : G.IsUniform ε_in (φ p.1).1 (φ p.2).1
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h1', h4⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h0, h1'⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h0⟩)))
  have hS₁ : (#S₁ : ℝ) ≤ ε_reg * (#P_α.parts : ℝ) ^ 2 := by
    have hcard : #S₁ ≤ #(P_α.nonUniforms H' ε_reg) := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.1.1, p.2.1)) (fun p hp ↦ ?_)
        (fun a _ b _ h ↦ Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1)
          (Subtype.ext (Prod.ext_iff.mp h).2))
      have hp' := (Finset.mem_filter.mp hp).2
      exact (P_α.mk_mem_nonUniforms H').mpr
        ⟨p.1.2, p.2.2, Subtype.coe_injective.ne hp'.1, hp'.2⟩
    exact (Nat.cast_le.mpr hcard).trans (nonUniforms_card_le_sq H' P_α hε_reg hU_H')
  have hS₂ : (#S₂ : ℝ) ≤ ε_reg * (#P_α.parts : ℝ) ^ 2 := by
    have hcard : #S₂ ≤ #(P_α.nonUniforms H₀ ε_reg) := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.1.1, p.2.1)) (fun p hp ↦ ?_)
        (fun a _ b _ h ↦ Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1)
          (Subtype.ext (Prod.ext_iff.mp h).2))
      have hp' := (Finset.mem_filter.mp hp).2
      exact (P_α.mk_mem_nonUniforms H₀).mpr
        ⟨p.1.2, p.2.2, Subtype.coe_injective.ne hp'.1, hp'.2⟩
    exact (Nat.cast_le.mpr hcard).trans (nonUniforms_card_le_sq H₀ P_α hε_reg hU_H₀)
  have hS₃ : (#S₃ : ℝ) ≤ η_extra * (#P_α.parts : ℝ) ^ 2 := by convert h_tr
  have hPβ_eq : #P_β.parts = #P_α.parts := by
    simpa [Fintype.card_coe] using (Fintype.card_congr φ).symm
  have hS₄ : (#S₄ : ℝ) ≤ η_bad * (#P_α.parts : ℝ) ^ 2 := by
    have hcard : #S₄ ≤ #(P_β.parts.offDiag.filter fun q ↦
        G.IsUniform ε_in q.1 q.2 ∧ ¬ G'.IsUniform ε_out q.1 q.2) := by
      refine Finset.card_le_card_of_injOn (fun p ↦ ((φ p.1).1, (φ p.2).1)) (fun p hp ↦ ?_)
        (fun a _ b _ h ↦ Prod.ext (φ.injective (Subtype.ext (Prod.ext_iff.mp h).1))
          (φ.injective (Subtype.ext (Prod.ext_iff.mp h).2)))
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
        ⟨(φ p.1).2, (φ p.2).2, Subtype.coe_injective.ne (φ.injective.ne hp'.1)⟩, hp'.2⟩
    have hcast : (#S₄ : ℝ) ≤ (#(P_β.parts.offDiag.filter fun q ↦
        G.IsUniform ε_in q.1 q.2 ∧ ¬ G'.IsUniform ε_out q.1 q.2) : ℝ) := Nat.cast_le.mpr hcard
    rw [hPβ_eq] at h_gm
    exact hcast.trans (by convert h_gm)
  have hbad_nat : #bad ≤ #S₁ + #S₂ + #S₃ + #S₄ := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃) S₄
    have h3 := Finset.card_union_le (S₁ ∪ S₂) S₃
    have h4 := Finset.card_union_le S₁ S₂
    omega
  have hbad_r : (#bad : ℝ) ≤ (#S₁ : ℝ) + (#S₂ : ℝ) + (#S₃ : ℝ) + (#S₄ : ℝ) := by
    exact_mod_cast hbad_nat
  refine ⟨bad, ?_, fun A B hAB hnot ↦ ?_⟩
  · calc (#bad : ℝ) ≤ (2 * ε_reg + η_extra + η_bad) * (#P_α.parts : ℝ) ^ 2 := by
          linarith
      _ ≤ ε_bad * (#P_α.parts : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hsum_bad (sq_nonneg _)
  · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_or,
      not_not] at hnot
    have ⟨hA1, _, _, hB4⟩ := hnot hAB
    exact ⟨hA1.mono hreg_out, hB4⟩

section FischerNewman

open _root_.PaperLib.QueryComplexity

private lemma tolerant_completeness {V : Type*} [Fintype V]
    {P : SimpleGraph V → Prop}
    (hPV : ∀ ⦃G₁ G₂ : SimpleGraph V⦄, Nonempty (G₁ ≃g G₂) → (P G₁ ↔ P G₂))
    {m s : ℕ} (hms : m ≤ s) (hs2 : 2 ≤ s) (hsV : s ≤ Fintype.card V)
    (hV8 : 8 ≤ Fintype.card V)
    {ε₁ Δ : ℝ} (hε₁ : 0 ≤ ε₁) (hΔ : 0 < Δ)
    (hs_conc : 4 / (s : ℝ) ≤ (Δ / 8) ^ 2 / 12)
    (hV_conc1 : 2 / (Fintype.card V : ℝ) ≤ Δ / 8)
    (hV_conc2 : 2 / (Fintype.card V : ℝ) ≤ (Δ / 8) ^ 2 / 12)
    {w : SimpleGraph (Fin m) → ℝ} (hw : ∀ F, 0 ≤ w F ∧ w F ≤ 1)
    (hw_yes : ∀ G₁ : SimpleGraph V, P G₁ → 1 - 1 / 16 ≤ canonAcceptProb w G₁)
    (pred : SimpleGraph (Fin s) → Bool)
    (hpred_false : ∀ H₀ H' : SimpleGraph (Fin s), pred H₀ = false →
      ε₁ + Δ / 4 < (H₀.labeledEditEdges H' : ℝ) / (s : ℝ) ^ 2 ∨ canonAcceptProb w H' < 1 / 2)
    {G : SimpleGraph V} (hclose : SimpleGraph.IsEpsClose P ε₁ G) :
    2 / 3 ≤ (denseGraphAlgOfSamplePred s hsV pred).acceptProb G := by
  classical
  obtain ⟨G₁, hPG₁, hG₁_ed⟩ :=
    (SimpleGraph.isEpsClose_iff_exists_labeledEditEdges_le hPV hε₁ G).mp hclose
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hG₁_norm : (G.labeledEditEdges G₁ : ℝ) / (Fintype.card V : ℝ) ^ 2 ≤ ε₁ :=
    (div_le_iff₀ (sq_pos_of_pos hVpos)).mpr hG₁_ed
  have hcan := card_filter_sample_canon_low_le hms hsV hw
    (by norm_num : (0 : ℝ) ≤ 1 / 16) (hw_yes G₁ hPG₁)
  have hed := card_filter_sample_labeledEditEdges_gt_le hs2 hV8 hsV
    (by positivity : 0 < Δ / 8) G G₁
  let badCanon : Finset (Fin s ↪ V) := @Finset.filter _
    (fun σ : Fin s ↪ V ↦ canonAcceptProb w (G₁.comap σ) < 1 / 2)
    (Classical.decPred _) Finset.univ
  let badEdit : Finset (Fin s ↪ V) := @Finset.filter _
    (fun σ : Fin s ↪ V ↦
      (G.labeledEditEdges G₁ : ℝ) / (Fintype.card V : ℝ) ^ 2 +
        2 / (Fintype.card V : ℝ) + Δ / 8 <
        ((G.comap σ).labeledEditEdges (G₁.comap σ) : ℝ) / (s : ℝ) ^ 2)
    (Classical.decPred _) Finset.univ
  have hbad_sub : (Finset.univ.filter fun σ : Fin s ↪ V ↦ pred (G.comap σ) = false) ⊆
      badEdit ∪ badCanon := by
    intro σ hσ
    rcases hpred_false (G.comap σ) (G₁.comap σ) (Finset.mem_filter.mp hσ).2 with hbig | hlow
    · refine Finset.mem_union_left _
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩)
      have hsum : (G.labeledEditEdges G₁ : ℝ) / (Fintype.card V : ℝ) ^ 2 +
          2 / (Fintype.card V : ℝ) + Δ / 8 ≤ ε₁ + Δ / 4 := by linarith
      exact lt_of_le_of_lt hsum hbig
    · exact Finset.mem_union_right _
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hlow⟩)
  have hcard_edit : (#badEdit : ℝ) ≤ (1 / 6 : ℝ) * (Fintype.card (Fin s ↪ V) : ℝ) := by
    have hδpos : (0 : ℝ) < (Δ / 8) ^ 2 := by positivity
    have hfrac : (4 / (s : ℝ) + 2 / (Fintype.card V : ℝ)) / (Δ / 8) ^ 2 ≤ 1 / 6 :=
      (div_le_iff₀ hδpos).mpr (by linarith)
    exact hed.trans (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _))
  have hcard_bad : (#(Finset.univ.filter fun σ : Fin s ↪ V ↦ pred (G.comap σ) = false) : ℝ) ≤
      (1 / 3 : ℝ) * (Fintype.card (Fin s ↪ V) : ℝ) := by
    have hnat : #(Finset.univ.filter fun σ : Fin s ↪ V ↦ pred (G.comap σ) = false) ≤
        #badEdit + #badCanon := (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
    have hcast : (#(Finset.univ.filter fun σ : Fin s ↪ V ↦ pred (G.comap σ) = false) : ℝ) ≤
        (#badEdit : ℝ) + (#badCanon : ℝ) := by exact_mod_cast hnat
    linarith
  have hsplit : #(Finset.univ.filter fun σ : Fin s ↪ V ↦ pred (G.comap σ) = true) +
      #(Finset.univ.filter fun σ : Fin s ↪ V ↦ pred (G.comap σ) = false) =
      Fintype.card (Fin s ↪ V) := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s ↪ V)))
      (fun σ ↦ pred (G.comap σ) = true)
    simp only [Bool.not_eq_true, Finset.card_univ] at h
    exact h
  have hsplitR : (#(Finset.univ.filter fun σ : Fin s ↪ V ↦ pred (G.comap σ) = true) : ℝ) +
      (#(Finset.univ.filter fun σ : Fin s ↪ V ↦ pred (G.comap σ) = false) : ℝ) =
      (Fintype.card (Fin s ↪ V) : ℝ) := by exact_mod_cast hsplit
  have hne : Nonempty (Fin s ↪ V) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hsV)
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin s ↪ V) := Nat.cast_pos.mpr Fintype.card_pos
  rw [acceptProb_denseGraphAlgOfSamplePred, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one, ← div_eq_inv_mul, le_div_iff₀ hcard_pos]
  linarith

private lemma tolerant_soundness_contradiction {V : Type*} [Fintype V]
    {P : SimpleGraph V → Prop}
    {m s K_max : ℕ} (hm1 : 1 ≤ m) (h2mV : 2 * m ^ 2 ≤ Fintype.card V)
    (h2ms : 2 * m ^ 2 ≤ s) (hs4K : 4 * K_max ≤ s) (hlmin_pos : 1 ≤ K_max)
    {ε₁ ε₂ Δ : ℝ} (hΔ_eq : Δ = ε₂ - ε₁) (_hΔ : 0 < Δ)
    {ε_out ε_bad η_bad η_extra ε_in ε_reg η_gm η_size η_edge ε_FK : ℝ}
    (hε_out : 0 < ε_out) (hε_bad : 0 ≤ ε_bad) (hη_bad : 0 < η_bad) (hη_extra : 0 < η_extra)
    (hε_in : 0 < ε_in) (hε_reg : 0 < ε_reg) (hη_gm : 0 < η_gm)
    (hη_size : 0 < η_size) (hη_edge : 0 < η_edge) (hε_FK : 0 ≤ ε_FK)
    (hreg_out : ε_reg ≤ ε_out) (h2reg_bad : 2 * ε_reg + η_extra + η_bad ≤ ε_bad)
    (heps_gm : 4 * ε_in ≤ η_bad * (ε_out ^ 12 / 512))
    (hc4_reg : 8388608 * ε_reg ≤ (η_extra * ε_in ^ 12) / 4)
    (hc4_fk : 1048576 * (K_max : ℝ) ^ 2 * ε_FK ≤ (η_extra * ε_in ^ 12) / 8)
    (hc4_N : 3145728 * (K_max : ℝ) ^ 4 / (η_extra * ε_in ^ 12) ≤ (Fintype.card V : ℝ))
    (hη_size_K : η_size ≤ 1 / (4 * (K_max : ℝ)))
    (hN_size_K : 8 * (K_max : ℝ) / η_size ^ 2 ≤ (Fintype.card V : ℝ))
    (hN_edge_K : 48 * (K_max : ℝ) ^ 2 / η_edge ^ 2 ≤ (Fintype.card V : ℝ))
    (hgm_sz1 : 16 * (K_max : ℝ) ^ 2 / η_gm ≤ (Fintype.card V : ℝ))
    (hgm_sz2 : 16384 * (K_max : ℝ) / (η_bad * ε_out ^ 12) ≤ (Fintype.card V : ℝ))
    (h_d_FK : 8 * (K_max : ℝ) ^ 2 * ε_FK ≤ Δ / 16)
    (h_d_edge : 8 * (K_max : ℝ) ^ 2 * η_edge ≤ Δ / 16)
    (h_d_size : 41 * (K_max : ℝ) * η_size ≤ Δ / 16)
    (h_d_gm : η_gm ≤ Δ / 16)
    {G : SimpleGraph V}
    {σ : Fin s ↪ V} [DecidableRel (G.comap σ).Adj]
    (H' : SimpleGraph (Fin s)) [DecidableRel H'.Adj]
    (P_α : Finpartition (Finset.univ : Finset (Fin s)))
    (hPα_eq : P_α.IsEquipartition) (hPα_1 : 1 ≤ #P_α.parts) (hPα_K : #P_α.parts ≤ K_max)
    (hU_H₀ : P_α.IsUniform (G.comap σ) ε_reg) (hU_H' : P_α.IsUniform H' ε_reg)
    (h_approx_le : (2 ^ (m ^ 2) : ℝ) *
      (16 * (m : ℝ) ^ 2 / (#P_α.parts : ℝ) + 16 * (m : ℝ) ^ 2 * ε_bad +
        4 * (m : ℝ) ^ 2 * ε_out + (m : ℝ) ^ 2 * η_gm + (m : ℝ) * (#P_α.parts : ℝ) * η_size +
        (m : ℝ) ^ 2 / (s : ℝ) + (m : ℝ) ^ 2 / (Fintype.card V : ℝ)) ≤ 7 / 32)
    {w : SimpleGraph (Fin m) → ℝ} (hw : ∀ F, 0 ≤ w F ∧ w F ≤ 1)
    (hw_no : ∀ G' : SimpleGraph V,
      SimpleGraph.IsEpsFar P (Δ / 4) G' → canonAcceptProb w G' ≤ 1 / 16)
    (hfar : SimpleGraph.IsEpsFar P ε₂ G)
    {π : Fin s → V → ℝ}
    (hπ : PaperLib.SimpleGraph.IsFinCoupling π)
    (hcut : PaperLib.SimpleGraph.HasCouplingCutNormLe (G.comap σ) G π ε_FK)
    (hH'_ed : ((G.comap σ).labeledEditEdges H' : ℝ) / (s : ℝ) ^ 2 ≤ ε₁ + Δ / 4)
    (hH'_acc : 1 / 2 ≤ canonAcceptProb w H') :
    False := by
  classical
  let : DecidableEq V := Classical.decEq V
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  let k : ℕ := #P_α.parts
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hK0 : (0 : ℝ) < K_max := Nat.cast_pos.mpr (by omega)
  have hkK : (k : ℝ) ≤ K_max := Nat.cast_le.mpr hPα_K
  have hs_pos : 0 < s := by omega
  have hm_sq : 1 ≤ m ^ 2 := one_le_pow₀ hm1
  have hV_pos : 0 < Fintype.card V := by omega
  have hV_R : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hV_pos
  have hs_4k : 4 * k ≤ s := by omega
  have hparts_α : ∀ A ∈ P_α.parts,
      3 / (4 * (k : ℝ)) ≤ (#A : ℝ) / (s : ℝ) ∧ (#A : ℝ) / (s : ℝ) ≤ 5 / (4 * (k : ℝ)) :=
    fun A hA ↦ by
      simpa [Fintype.card_fin] using
        card_part_bounds_equipartition hPα_eq hA (by simpa [Fintype.card_fin] using hs_4k)
  have hminA : ∀ A ∈ P_α.parts, 1 / (2 * (k : ℝ)) ≤ (#A : ℝ) / (s : ℝ) := fun A hA ↦ by
    have h := (hparts_α A hA).1
    have : (1 : ℝ) / (2 * (k : ℝ)) ≤ 3 / (4 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact this.trans h
  have hmaxA : ∀ A ∈ P_α.parts, (#A : ℝ) / (s : ℝ) ≤ 2 / (k : ℝ) := fun A hA ↦ by
    have h := (hparts_α A hA).2
    have : 5 / (4 * (k : ℝ)) ≤ 2 / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hk0]; linarith
    exact h.trans this
  have hη_size_k : η_size ≤ 1 / (4 * (k : ℝ)) :=
    hη_size_K.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have hN_size_k : 8 * (k : ℝ) / η_size ^ 2 ≤ (Fintype.card V : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkK (by norm_num))
      (sq_nonneg _)) hN_size_K
  have hN_edge_k : 48 * (k : ℝ) ^ 2 / η_edge ^ 2 ≤ (Fintype.card V : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hk0.le hkK 2) (by norm_num)) (sq_nonneg _)) hN_edge_K
  have hc4_fk_k : 1048576 * (k : ℝ) ^ 2 * ε_FK ≤ (η_extra * ε_in ^ 12) / 8 := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hk0.le hkK 2) (by positivity)) hε_FK) hc4_fk
  have hc4_N_k : 3145728 * (k : ℝ) ^ 4 / (η_extra * ε_in ^ 12) ≤ (Fintype.card V : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hk0.le hkK 4) (by positivity)) (by positivity)) hc4_N
  obtain ⟨P_β, φ, hsize, hdens_tr, hc4_tr⟩ :=
    PaperLib.SimpleGraph.exists_pushed_partition_of_couplingCutNorm (G.comap σ) G π hπ P_α hε_FK
      hε_reg hε_in hη_size hη_edge hη_extra hcut ⟨⟨0, hs_pos⟩⟩
      ⟨(Fintype.card_pos_iff.mp hV_pos).some⟩
      (by simpa [Fintype.card_fin] using hminA) (by simpa [Fintype.card_fin] using hmaxA)
      hη_size_k hN_size_k hN_edge_k hc4_reg hc4_fk_k hc4_N_k
  have hPβ_eq : #P_β.parts = k := by
    simpa [k, Fintype.card_coe] using (Fintype.card_congr φ).symm
  have hmaxB : ∀ A : P_α.parts, (#(φ A).1 : ℝ) / (Fintype.card V : ℝ) ≤ 2 / (k : ℝ) := fun A ↦ by
    have h1 := (abs_le.mp (hsize A)).2
    rw [Fintype.card_fin] at h1
    have h2 := (hparts_α A.1 A.2).2
    have h3 : (5 : ℝ) / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) ≤ 2 / (k : ℝ) := by
      rw [← add_div, div_le_div_iff₀ (by positivity) hk0]; linarith
    linarith
  have hminB_K : ∀ B ∈ P_β.parts, (Fintype.card V : ℝ) / (4 * (K_max : ℝ)) ≤ (#B : ℝ) :=
    fun B hB ↦ by
      let A := φ.symm ⟨B, hB⟩
      have hAB : (φ A).1 = B := congrArg Subtype.val (φ.apply_symm_apply ⟨B, hB⟩)
      have h1 := (abs_le.mp (hsize A)).1
      have h2 := (hparts_α A.1 A.2).1
      rw [hAB, Fintype.card_fin] at h1
      have hlow_k : 1 / (2 * (k : ℝ)) ≤ (#B : ℝ) / (Fintype.card V : ℝ) := by
        have hstep : 1 / (2 * (k : ℝ)) ≤ 3 / (4 * (k : ℝ)) - 1 / (4 * (k : ℝ)) := by
          rw [← sub_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith
      have hk_inv : 1 / (4 * (K_max : ℝ)) ≤ 1 / (2 * (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc (Fintype.card V : ℝ) / (4 * (K_max : ℝ))
          = 1 / (4 * (K_max : ℝ)) * (Fintype.card V : ℝ) := by ring
        _ ≤ (#B : ℝ) := (le_div_iff₀ hV_R).mp (hk_inv.trans hlow_k)
  have hgm_sz1_B : ∀ B ∈ P_β.parts, 4 * (#P_β.parts : ℝ) / η_gm ≤ (#B : ℝ) := fun B hB ↦ by
    rw [hPβ_eq]
    have h1 : 4 * (k : ℝ) / η_gm ≤ 4 * (K_max : ℝ) / η_gm :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkK (by norm_num)) hη_gm.le
    have h2 : 4 * (K_max : ℝ) / η_gm ≤ (Fintype.card V : ℝ) / (4 * (K_max : ℝ)) := by
      rw [div_le_div_iff₀ hη_gm (by positivity)]
      have hmul := (div_le_iff₀ hη_gm).mp hgm_sz1
      nlinarith only [hmul, hη_gm, hK0]
    exact h1.trans (h2.trans (hminB_K B hB))
  have hgm_sz2_B : ∀ B ∈ P_β.parts, 4096 / (η_bad * ε_out ^ 12) ≤ (#B : ℝ) := fun B hB ↦ by
    have h2 : 4096 / (η_bad * ε_out ^ 12) ≤ (Fintype.card V : ℝ) / (4 * (K_max : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := (div_le_iff₀ (by positivity : 0 < η_bad * ε_out ^ 12)).mp hgm_sz2
      nlinarith only [hmul, hη_bad, hε_out, hK0]
    exact h2.trans (hminB_K B hB)
  let d : Finset V → Finset V → ℝ := fun X Y ↦
    if hX : X ∈ P_β.parts then
      if hY : Y ∈ P_β.parts then
        (H'.edgeDensity (φ.symm ⟨X, hX⟩).1 (φ.symm ⟨Y, hY⟩).1 : ℝ)
      else 0
    else 0
  have hd01 : ∀ X ∈ P_β.parts, ∀ Y ∈ P_β.parts, 0 ≤ d X Y ∧ d X Y ≤ 1 := fun X hX Y hY ↦ by
    simp only [d, hX, hY, ↓reduceDIte]
    exact ⟨mod_cast H'.edgeDensity_nonneg _ _, mod_cast H'.edgeDensity_le_one _ _⟩
  have hdsymm : ∀ X ∈ P_β.parts, ∀ Y ∈ P_β.parts, d X Y = d Y X := fun X hX Y hY ↦ by
    simp only [d, hX, hY, ↓reduceDIte, H'.edgeDensity_comm]
  have hd_eq : ∀ A B : P_α.parts, d (φ A).1 (φ B).1 = (H'.edgeDensity A.1 B.1 : ℝ) :=
    fun A B ↦ by
      simp only [d, (φ A).2, (φ B).2, ↓reduceDIte]
      have hA : φ.symm ⟨(φ A).1, (φ A).2⟩ = A := φ.symm_apply_apply A
      have hB : φ.symm ⟨(φ B).1, (φ B).2⟩ = B := φ.symm_apply_apply B
      rw [hA, hB]
  obtain ⟨G', hG'_spec⟩ :=
    PaperLib.SimpleGraph.exists_modified_graph_almostUniform_of_densityMatrix G P_β d hd01 hdsymm
      hε_in hε_out hη_gm hη_bad (Fintype.card_pos_iff.mp hV_pos) heps_gm hgm_sz1_B hgm_sz2_B
  let : DecidableRel G'.Adj := Classical.decRel G'.Adj
  obtain ⟨hG'_edit, hG'_dens, hG'_unif⟩ := hG'_spec
  have hC_dens_nn : 0 ≤ 16 * (k : ℝ) ^ 2 * (ε_FK + η_edge + 5 * η_size / (k : ℝ)) := by
    positivity
  have hedit_sum := edit_sum_transfer_bound hs_pos hV_pos (G.comap σ) H' G P_α P_β φ d hd_eq
    hη_size.le hC_dens_nn (by simpa [Fintype.card_fin] using hsize) hdens_tr
  have hC_half : (1 / 2 : ℝ) * (16 * (k : ℝ) ^ 2 * (ε_FK + η_edge + 5 * η_size / (k : ℝ))) +
      (k : ℝ) * η_size =
      8 * (k : ℝ) ^ 2 * ε_FK + 8 * (k : ℝ) ^ 2 * η_edge + 41 * (k : ℝ) * η_size := by
    field_simp; ring
  have hk_sq_le : (k : ℝ) ^ 2 ≤ (K_max : ℝ) ^ 2 := pow_le_pow_left₀ hk0.le hkK 2
  have h_ed_G' : G.graphEditDist G' ≤ ε₂ - Δ / 4 := by
    refine (SimpleGraph.graphEditDist_le_labeledEditEdges_div G G').trans ?_
    rw [SimpleGraph.labeledEditEdges_eq_card_symmDiff G G', div_le_iff₀ (sq_pos_of_pos hV_R)]
    have hedit_mul : (1 / 2 : ℝ) * ∑ X ∈ P_β.parts, ∑ Y ∈ P_β.parts with X ≠ Y,
          |d X Y - (G.edgeDensity X Y : ℝ)| * (#X : ℝ) * (#Y : ℝ) ≤
        (((G.comap σ).labeledEditEdges H' : ℝ) / (s : ℝ) ^ 2 +
          (8 * (k : ℝ) ^ 2 * ε_FK + 8 * (k : ℝ) ^ 2 * η_edge + 41 * (k : ℝ) * η_size)) *
          (Fintype.card V : ℝ) ^ 2 := by
      calc _ ≤ (((G.comap σ).labeledEditEdges H' : ℝ) / (s : ℝ) ^ 2 +
            ((1 / 2 : ℝ) * (16 * (k : ℝ) ^ 2 * (ε_FK + η_edge + 5 * η_size / (k : ℝ))) +
              (k : ℝ) * η_size)) * (Fintype.card V : ℝ) ^ 2 :=
            hedit_sum.trans_eq (by ring)
        _ = _ := by rw [hC_half]
    have hterm1 : 8 * (k : ℝ) ^ 2 * ε_FK ≤ Δ / 16 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_sq_le (by norm_num)) hε_FK).trans
        h_d_FK
    have hterm2 : 8 * (k : ℝ) ^ 2 * η_edge ≤ Δ / 16 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_sq_le (by norm_num))
        hη_edge.le).trans h_d_edge
    have hterm3 : 41 * (k : ℝ) * η_size ≤ Δ / 16 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkK (by norm_num))
        hη_size.le).trans h_d_size
    have htot : ((G.comap σ).labeledEditEdges H' : ℝ) / (s : ℝ) ^ 2 +
        (8 * (k : ℝ) ^ 2 * ε_FK + 8 * (k : ℝ) ^ 2 * η_edge + 41 * (k : ℝ) * η_size) + η_gm ≤
        ε₂ - Δ / 4 := by linarith
    have hmul := mul_le_mul_of_nonneg_right htot (sq_nonneg (Fintype.card V : ℝ))
    rw [add_mul] at hmul
    linarith [hG'_edit, hedit_mul, hmul]
  have hfar' : SimpleGraph.IsEpsFar P (Δ / 4 + (ε₂ - Δ / 4)) G := by
    simpa [show Δ / 4 + (ε₂ - Δ / 4) = ε₂ by ring] using hfar
  have hG'_far : SimpleGraph.IsEpsFar P (Δ / 4) G' := hfar'.of_graphEditDist_le h_ed_G'
  have hG'_acc : canonAcceptProb w G' ≤ 1 / 16 := hw_no G' hG'_far
  obtain ⟨bad, hbad_le, hbad_good⟩ := build_bad_pairs_bound (G.comap σ) H' G G' P_α P_β φ
    hε_reg.le hreg_out hU_H' hU_H₀ hc4_tr hG'_unif h2reg_bad
  have h_approx := abs_canonAcceptProb_sub_of_partition_approx H' G' P_α P_β φ bad hm1
    (by simpa [Fintype.card_fin] using h2ms) h2mV hε_out hη_gm.le hη_size.le hε_bad
    (fun A ↦ by simpa [Fintype.card_fin] using hmaxA A.1 A.2) hmaxB
    (fun A ↦ by rw [abs_sub_comm]; exact hsize A)
    (fun A B hAB hnot ↦ by
      have hg := hbad_good A B hAB hnot
      have hd' : |(G'.edgeDensity (φ A).1 (φ B).1 : ℝ) - d (φ A).1 (φ B).1| ≤ η_gm :=
        hG'_dens (φ A).1 (φ A).2 (φ B).1 (φ B).2 (Subtype.coe_injective.ne (φ.injective.ne hAB))
      rw [hd_eq A B, abs_sub_comm] at hd'
      exact ⟨hg.1, hg.2, hd'⟩)
    hbad_le w (fun F ↦ abs_le.mpr ⟨by linarith [(hw F).1], (hw F).2⟩)
  simp only [Fintype.card_fin] at h_approx
  have h_bound := h_approx.trans h_approx_le
  have hdiff := (abs_le.mp h_bound).2
  linarith

/-- **Fischer–Newman Theorem (Testing vs. Distance Approximation)**: every isomorphism-invariant
graph property `P` that is constant-query testable in the dense-graph model is also
constant-query tolerantly testable across all `0 ≤ ε₁ < ε₂`. -/
theorem IsGraphTestable.isTolerantGraphTestable.{u₁}
    {P : ∀ ⦃V : Type u₁⦄ [Fintype V], SimpleGraph V → Prop}
    (hP : SimpleGraph.IsGraphProperty P)
    (htest : IsGraphTestable P) :
    IsTolerantGraphTestable P := by
  rw [isTolerantGraphTestable_iff]
  intro ε₁ ε₂ hε₁ hε
  by_cases hε₁0 : ε₁ = 0
  · subst hε₁0
    exact IsGraphTestable.exists_tolerantGraphTester_zero hP htest hε
  let Δ : ℝ := ε₂ - ε₁
  have hΔ : 0 < Δ := sub_pos.mpr hε
  obtain ⟨m, hm1, hcanon⟩ := exists_canonical_tester_of_isGraphTestable hP htest
    (δ := Δ / 4) (η := 1 / 16) (by positivity) (by norm_num)
  let C : ℝ := (2 : ℝ) ^ (m ^ 2)
  have hC : 0 < C := by positivity
  let l_min : ℕ := Nat.ceil (512 * (m : ℝ) ^ 2 * C) + 1
  have hlmin_pos : 1 ≤ l_min := by omega
  let ε_out : ℝ := 1 / (128 * (m : ℝ) ^ 2 * C)
  let ε_bad : ℝ := 1 / (512 * (m : ℝ) ^ 2 * C)
  let η_bad : ℝ := ε_bad / 4
  let η_extra : ℝ := ε_bad / 4
  let ε_in : ℝ := η_bad * ε_out ^ 12 / 2048
  let ε_reg : ℝ := min (min ε_out (ε_bad / 4)) (η_extra * ε_in ^ 12 / (4 * 8388608))
  let η_gm : ℝ := min (1 / (32 * (m : ℝ) ^ 2 * C)) (Δ / 16)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hε_out : 0 < ε_out := by positivity
  have hε_bad : 0 < ε_bad := by positivity
  have hη_bad : 0 < η_bad := by positivity
  have hη_extra : 0 < η_extra := by positivity
  have hε_in : 0 < ε_in := by positivity
  have hε_reg : 0 < ε_reg := by positivity
  have hη_gm : 0 < η_gm := by positivity
  obtain ⟨K_raw, hK_raw⟩ := SimpleGraph.szemeredi_regularity_two_color hε_reg l_min
  let K_max : ℕ := max K_raw l_min
  have hK_min : l_min ≤ K_max := le_max_right _ _
  have hK_pos : 1 ≤ K_max := hlmin_pos.trans hK_min
  have hKR : (0 : ℝ) < K_max := Nat.cast_pos.mpr hK_pos
  let η_size : ℝ :=
    min (1 / (32 * (m : ℝ) * (K_max : ℝ) * C)) (min (1 / (4 * (K_max : ℝ))) (Δ / (700 * K_max)))
  let η_edge : ℝ := Δ / (128 * (K_max : ℝ) ^ 2)
  let ε_FK : ℝ :=
    min (η_extra * ε_in ^ 12 / (8 * 1048576 * (K_max : ℝ) ^ 2)) (Δ / (128 * (K_max : ℝ) ^ 2))
  have hη_size : 0 < η_size := by positivity
  have hη_edge : 0 < η_edge := by positivity
  have hε_FK : 0 < ε_FK := by positivity
  obtain ⟨s_FK, _hs_FK, hs_prop⟩ :=
    PaperLib.SimpleGraph.exists_coupling_cutNorm_le_of_friezeKannan.{u₁} hε_FK
      (by norm_num : (0 : ℝ) < 1 / 3)
  let s : ℕ := max s_FK (max m (max (2 * m ^ 2) (max l_min (max (4 * K_max)
    (max (Nat.ceil (32 * (m : ℝ) ^ 2 * C) + 1) (Nat.ceil (48 / (Δ / 8) ^ 2) + 1))))))
  have hs_sFK : s_FK ≤ s := le_max_left _ _
  have hms : m ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have h2ms : 2 * m ^ 2 ≤ s :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsl : l_min ≤ s :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  have hs4K : 4 * K_max ≤ s :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hs_32C : 32 * (m : ℝ) ^ 2 * C ≤ s := by
    have h := Nat.le_ceil (32 * (m : ℝ) ^ 2 * C)
    have hnat : Nat.ceil (32 * (m : ℝ) ^ 2 * C) + 1 ≤ s :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    have : (Nat.ceil (32 * (m : ℝ) ^ 2 * C) : ℝ) ≤ s :=
      Nat.cast_le.mpr (Nat.le_of_succ_le hnat)
    linarith
  have hs_48 : 48 / (Δ / 8) ^ 2 ≤ s := by
    have h := Nat.le_ceil (48 / (Δ / 8) ^ 2)
    have hnat : Nat.ceil (48 / (Δ / 8) ^ 2) + 1 ≤ s :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    have : (Nat.ceil (48 / (Δ / 8) ^ 2) : ℝ) ≤ s :=
      Nat.cast_le.mpr (Nat.le_of_succ_le hnat)
    linarith
  have hs2 : 2 ≤ s := by nlinarith [hm1]
  have hs_pos : 0 < s := by omega
  obtain ⟨N_FK, hN_FK⟩ := hs_prop s hs_sFK
  let N_large : ℕ := max N_FK (max s (max 8 (max (2 * m ^ 2)
    (max (Nat.ceil (32 * (m : ℝ) ^ 2 * C) + 1)
    (max (Nat.ceil (16 / Δ) + 1)
    (max (Nat.ceil (24 / (Δ / 8) ^ 2) + 1)
    (max (Nat.ceil (8 * (K_max : ℝ) / η_size ^ 2) + 1)
    (max (Nat.ceil (48 * (K_max : ℝ) ^ 2 / η_edge ^ 2) + 1)
    (max (Nat.ceil (3145728 * (K_max : ℝ) ^ 4 / (η_extra * ε_in ^ 12)) + 1)
    (max (Nat.ceil (16 * (K_max : ℝ) ^ 2 / η_gm) + 1)
      (Nat.ceil (16384 * (K_max : ℝ) / (η_bad * ε_out ^ 12)) + 1)))))))))))
  refine ⟨max (N_large ^ 2) (s ^ 2), fun V _ ↦ ?_⟩
  let : DecidableEq V := Classical.decEq V
  by_cases hV_large : N_large ≤ Fintype.card V
  · have hV_FK : N_FK ≤ Fintype.card V := le_trans (le_max_left _ _) hV_large
    have hsV : s ≤ Fintype.card V := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hV_large
    have hV8 : 8 ≤ Fintype.card V :=
      le_trans (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))) hV_large
    have h2mV : 2 * m ^ 2 ≤ Fintype.card V :=
      le_trans (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
        (le_max_right _ _)))) hV_large
    have hceil_le : ∀ {x : ℝ} {n : ℕ}, Nat.ceil x + 1 ≤ n → x ≤ (n : ℝ) := fun {x n} hn ↦
      (Nat.le_ceil x).trans (by exact_mod_cast (by omega : Nat.ceil x ≤ n))
    have hV_32C : 32 * (m : ℝ) ^ 2 * C ≤ Fintype.card V :=
      hceil_le (le_trans (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))))) hV_large)
    have hV_16D : 16 / Δ ≤ Fintype.card V :=
      hceil_le (le_trans (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
        (le_max_right _ _)))))) hV_large)
    have hV_24D : 24 / (Δ / 8) ^ 2 ≤ Fintype.card V :=
      hceil_le (le_trans (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _))))))) hV_large)
    have hN_size_K : 8 * (K_max : ℝ) / η_size ^ 2 ≤ Fintype.card V :=
      hceil_le (le_trans (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _)))))))) hV_large)
    have hN_edge_K : 48 * (K_max : ℝ) ^ 2 / η_edge ^ 2 ≤ Fintype.card V :=
      hceil_le (le_trans (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
        (le_max_right _ _))))))))) hV_large)
    have hc4_N : 3145728 * (K_max : ℝ) ^ 4 / (η_extra * ε_in ^ 12) ≤ Fintype.card V :=
      hceil_le (le_trans (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _)))))))))) hV_large)
    have hgm_sz1 : 16 * (K_max : ℝ) ^ 2 / η_gm ≤ Fintype.card V :=
      hceil_le (le_trans (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))))))))))) hV_large)
    have hgm_sz2 : 16384 * (K_max : ℝ) / (η_bad * ε_out ^ 12) ≤ Fintype.card V :=
      hceil_le (le_trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _
        |>.trans (le_max_right _ _ |>.trans (le_max_right _ _))))))))))) hV_large)
    obtain ⟨w, hw, hw_yes, hw_no⟩ := hcanon V (hms.trans hsV)
    let pred : SimpleGraph (Fin s) → Bool := fun H₀ ↦
      @decide (∃ H' : SimpleGraph (Fin s),
        (H₀.labeledEditEdges H' : ℝ) / (s : ℝ) ^ 2 ≤ ε₁ + Δ / 4 ∧ 1 / 2 ≤ canonAcceptProb w H')
        (Classical.propDecidable _)
    refine ⟨denseGraphAlgOfSamplePred s hsV pred,
      (queryComplexity_denseGraphAlgOfSamplePred_le s hsV pred).trans (le_max_right _ _),
      isTolerantGraphTester_iff.mpr ⟨?_, ?_⟩⟩
    · intro G hclose
      have hPV : ∀ ⦃G₁ G₂ : SimpleGraph V⦄, Nonempty (G₁ ≃g G₂) → (P G₁ ↔ P G₂) :=
        fun _ _ h ↦ SimpleGraph.isGraphProperty_iff.mp hP h
      have hs_conc : 4 / (s : ℝ) ≤ (Δ / 8) ^ 2 / 12 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hs_pos) (by positivity)]
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (Δ / 8) ^ 2)).mp hs_48
        linarith
      have hV_conc1 : 2 / (Fintype.card V : ℝ) ≤ Δ / 8 := by
        rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < Fintype.card V)) (by norm_num)]
        have hmul := (div_le_iff₀ hΔ).mp hV_16D
        linarith
      have hV_conc2 : 2 / (Fintype.card V : ℝ) ≤ (Δ / 8) ^ 2 / 12 := by
        rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < Fintype.card V)) (by positivity)]
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (Δ / 8) ^ 2)).mp hV_24D
        linarith
      refine tolerant_completeness hPV hms hs2 hsV hV8 hε₁ hΔ hs_conc hV_conc1 hV_conc2 hw hw_yes
        pred (fun H₀ H' hpf ↦ ?_) hclose
      by_contra! hnot
      have hpt : pred H₀ = true :=
        (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨H', hnot.1, hnot.2⟩
      rw [hpt] at hpf; cases hpf
    · intro G hfar
      rw [DenseGraphAlg.two_div_three_le_rejectProb_iff, acceptProb_denseGraphAlgOfSamplePred]
      have hgood := hN_FK hV_FK G
      let goodCoupling : Finset (Fin s ↪ V) := @Finset.filter _ (fun σ : Fin s ↪ V ↦
        ∃ π : Fin s → V → ℝ, PaperLib.SimpleGraph.IsFinCoupling π ∧
          PaperLib.SimpleGraph.HasCouplingCutNormLe (G.comap σ) G π ε_FK)
        (Classical.decPred _) Finset.univ
      have hdisj : ∀ σ ∈ goodCoupling, pred (G.comap σ) = false := by
        intro σ hσ
        by_contra hnt
        have ht : pred (G.comap σ) = true := Bool.eq_true_of_not_eq_false hnt
        obtain ⟨H', hH'_ed, hH'_acc⟩ :=
          (@decide_eq_true_iff _ (Classical.propDecidable _)).mp ht
        obtain ⟨π, hπ, hcut⟩ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2
        let : DecidableRel (G.comap σ).Adj := Classical.decRel _
        let : DecidableRel H'.Adj := Classical.decRel _
        obtain ⟨P_α, hPα_eq, hPα_l, hPα_K, hU₀, hU'⟩ :=
          hK_raw (G.comap σ) H' (by simpa [Fintype.card_fin] using hsl)
        have hreg_out : ε_reg ≤ ε_out := (min_le_left _ _).trans (min_le_left _ _)
        have hreg_bad : ε_reg ≤ ε_bad / 4 := (min_le_left _ _).trans (min_le_right _ _)
        have h2reg_bad : 2 * ε_reg + η_extra + η_bad ≤ ε_bad := by
          dsimp [η_extra, η_bad]; linarith
        have heps_gm : 4 * ε_in ≤ η_bad * (ε_out ^ 12 / 512) := by
          dsimp [ε_in]
          rw [show 4 * (η_bad * ε_out ^ 12 / 2048) = η_bad * (ε_out ^ 12 / 512) by ring]
        have hc4_reg : 8388608 * ε_reg ≤ (η_extra * ε_in ^ 12) / 4 := by
          have h1 : ε_reg ≤ η_extra * ε_in ^ 12 / (4 * 8388608) := min_le_right _ _
          linarith
        have hc4_fk : 1048576 * (K_max : ℝ) ^ 2 * ε_FK ≤ (η_extra * ε_in ^ 12) / 8 := by
          have h1 : ε_FK ≤ η_extra * ε_in ^ 12 / (8 * 1048576 * (K_max : ℝ) ^ 2) :=
            min_le_left _ _
          have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * 1048576 * (K_max : ℝ) ^ 2)).mp h1
          linarith
        have hη_size_K : η_size ≤ 1 / (4 * (K_max : ℝ)) :=
          (min_le_right _ _).trans (min_le_left _ _)
        have h_d_FK : 8 * (K_max : ℝ) ^ 2 * ε_FK ≤ Δ / 16 := by
          have h1 : ε_FK ≤ Δ / (128 * (K_max : ℝ) ^ 2) := min_le_right _ _
          have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * (K_max : ℝ) ^ 2)).mp h1
          linarith
        have h_d_edge : 8 * (K_max : ℝ) ^ 2 * η_edge ≤ Δ / 16 := by
          dsimp [η_edge]
          rw [show 8 * (K_max : ℝ) ^ 2 * (Δ / (128 * (K_max : ℝ) ^ 2)) = Δ / 16 by field_simp; ring]
        have h_d_size : 41 * (K_max : ℝ) * η_size ≤ Δ / 16 := by
          have h1 : η_size ≤ Δ / (700 * K_max) := (min_le_right _ _).trans (min_le_right _ _)
          have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 700 * K_max)).mp h1
          linarith
        have h_d_gm : η_gm ≤ Δ / 16 := min_le_right _ _
        have h_approx_le : (2 ^ (m ^ 2) : ℝ) *
            (16 * (m : ℝ) ^ 2 / (#P_α.parts : ℝ) + 16 * (m : ℝ) ^ 2 * ε_bad +
              4 * (m : ℝ) ^ 2 * ε_out + (m : ℝ) ^ 2 * η_gm +
              (m : ℝ) * (#P_α.parts : ℝ) * η_size +
              (m : ℝ) ^ 2 / (s : ℝ) + (m : ℝ) ^ 2 / (Fintype.card V : ℝ)) ≤ 7 / 32 := by
          have hlR : 512 * (m : ℝ) ^ 2 * C ≤ (#P_α.parts : ℝ) := by
            have h1 := Nat.le_ceil (512 * (m : ℝ) ^ 2 * C)
            have h2 : (Nat.ceil (512 * (m : ℝ) ^ 2 * C) : ℝ) ≤ #P_α.parts := by
              exact_mod_cast (by omega : Nat.ceil (512 * (m : ℝ) ^ 2 * C) ≤ #P_α.parts)
            linarith
          have hk_pos_R : (0 : ℝ) < #P_α.parts := Nat.cast_pos.mpr (by omega)
          have hPK : (#P_α.parts : ℝ) ≤ K_max := by
            exact_mod_cast hPα_K.trans (le_max_left _ _)
          have ht1 : 16 * (m : ℝ) ^ 2 / (#P_α.parts : ℝ) ≤ 1 / (32 * C) := by
            rw [div_le_div_iff₀ hk_pos_R (by positivity)]; linarith
          have ht2 : 16 * (m : ℝ) ^ 2 * ε_bad = 1 / (32 * C) := by
            dsimp [ε_bad]; field_simp; ring
          have ht3 : 4 * (m : ℝ) ^ 2 * ε_out = 1 / (32 * C) := by
            dsimp [ε_out]; field_simp; ring
          have ht4 : (m : ℝ) ^ 2 * η_gm ≤ 1 / (32 * C) := by
            have h1 : η_gm ≤ 1 / (32 * (m : ℝ) ^ 2 * C) := min_le_left _ _
            have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (m : ℝ) ^ 2 * C)).mp h1
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 32 * C)]
            linarith
          have ht5 : (m : ℝ) * (#P_α.parts : ℝ) * η_size ≤ 1 / (32 * C) := by
            have h1 : η_size ≤ 1 / (32 * (m : ℝ) * (K_max : ℝ) * C) := min_le_left _ _
            have h2 :=
              (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (m : ℝ) * (K_max : ℝ) * C)).mp h1
            have h3 : (m : ℝ) * (#P_α.parts : ℝ) ≤ (m : ℝ) * (K_max : ℝ) :=
              mul_le_mul_of_nonneg_left hPK hmR.le
            have h4 : (m : ℝ) * (#P_α.parts : ℝ) * η_size ≤ (m : ℝ) * (K_max : ℝ) * η_size :=
              mul_le_mul_of_nonneg_right h3 hη_size.le
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 32 * C)]
            calc (m : ℝ) * (#P_α.parts : ℝ) * η_size * (32 * C)
                ≤ (m : ℝ) * (K_max : ℝ) * η_size * (32 * C) :=
                  mul_le_mul_of_nonneg_right h4 (by positivity)
              _ = η_size * (32 * (m : ℝ) * (K_max : ℝ) * C) := by ring
              _ ≤ 1 := h2
          have ht6 : (m : ℝ) ^ 2 / (s : ℝ) ≤ 1 / (32 * C) := by
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr hs_pos) (by positivity)]; linarith
          have ht7 : (m : ℝ) ^ 2 / (Fintype.card V : ℝ) ≤ 1 / (32 * C) := by
            rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < Fintype.card V)) (by positivity)]
            linarith
          have hsum7 : 16 * (m : ℝ) ^ 2 / (#P_α.parts : ℝ) + 16 * (m : ℝ) ^ 2 * ε_bad +
              4 * (m : ℝ) ^ 2 * ε_out + (m : ℝ) ^ 2 * η_gm +
              (m : ℝ) * (#P_α.parts : ℝ) * η_size +
              (m : ℝ) ^ 2 / (s : ℝ) + (m : ℝ) ^ 2 / (Fintype.card V : ℝ) ≤ 7 / (32 * C) := by
            linarith [show (7 : ℝ) * (1 / (32 * C)) = 7 / (32 * C) by ring]
          calc (2 ^ (m ^ 2) : ℝ) * _
              = C * _ := rfl
            _ ≤ C * (7 / (32 * C)) := mul_le_mul_of_nonneg_left hsum7 hC.le
            _ = 7 / 32 := by field_simp
        exact tolerant_soundness_contradiction hm1 h2mV h2ms hs4K hK_pos rfl hΔ hε_out
          hε_bad.le hη_bad hη_extra hε_in hε_reg hη_gm hη_size hη_edge hε_FK.le hreg_out
          h2reg_bad heps_gm hc4_reg hc4_fk hc4_N hη_size_K hN_size_K hN_edge_K hgm_sz1 hgm_sz2
          h_d_FK h_d_edge h_d_size h_d_gm H' P_α hPα_eq (hlmin_pos.trans hPα_l)
          (hPα_K.trans (le_max_left _ _)) hU₀ hU' h_approx_le hw hw_no hfar hπ hcut hH'_ed
          hH'_acc
      have hsub_true : (Finset.univ.filter fun σ : Fin s ↪ V ↦ pred (G.comap σ) = true) ⊆
          Finset.univ \ goodCoupling := by
        intro σ hσ
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hg ↦ ?_⟩
        have h1 := (Finset.mem_filter.mp hσ).2
        have h2 := hdisj σ hg
        rw [h1] at h2; cases h2
      have hne : Nonempty (Fin s ↪ V) :=
        Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hsV)
      have hcard_pos : (0 : ℝ) < Fintype.card (Fin s ↪ V) := Nat.cast_pos.mpr Fintype.card_pos
      have hsplit : #goodCoupling + #(Finset.univ \ goodCoupling) = Fintype.card (Fin s ↪ V) := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
      have htrue_le : (#(Finset.univ.filter fun σ : Fin s ↪ V ↦ pred (G.comap σ) = true) : ℝ) ≤
          (1 / 3 : ℝ) * (Fintype.card (Fin s ↪ V) : ℝ) := by
        have h1 : (#(Finset.univ.filter fun σ : Fin s ↪ V ↦ pred (G.comap σ) = true) : ℝ) ≤
            (#(Finset.univ \ goodCoupling) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub_true)
        have h2 : (#goodCoupling : ℝ) + (#(Finset.univ \ goodCoupling) : ℝ) =
            (Fintype.card (Fin s ↪ V) : ℝ) := by exact_mod_cast hsplit
        linarith
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← div_eq_inv_mul,
        div_le_iff₀ hcard_pos]
      linarith
  · push Not at hV_large
    refine ⟨exactGraphAlg (fun G ↦ SimpleGraph.IsEpsClose (P (V := V)) ε₁ G),
      (queryComplexity_exactGraphAlg_le _).trans
        ((Nat.pow_le_pow_left hV_large.le 2).trans (le_max_left _ _)),
      isTolerantGraphTester_iff.mpr ⟨?_, ?_⟩⟩
    · intro G hclose
      rw [acceptProb_exactGraphAlg_of_pos hclose]; norm_num
    · intro G hfar
      have hnot : ¬ SimpleGraph.IsEpsClose (P (V := V)) ε₁ G := fun hc ↦
        (SimpleGraph.isEpsFar_iff_not_isEpsClose.mp hfar) (hc.mono_eps hε.le)
      rw [rejectProb_exactGraphAlg_of_neg hnot]; norm_num

end FischerNewman

end QueryComplexity

/-! ### Part 3: Subgraph-Freeness and Clique-Freeness Corollaries -/

namespace SimpleGraph

/-- For every finite simple graph `H`, subgraph-freeness `H.Free` is constant-query tolerantly
testable in the dense-graph model. -/
theorem isTolerantGraphTestable_free.{u₁, w₁} {W : Type w₁} [Finite W] (H : SimpleGraph W) :
    QueryComplexity.IsTolerantGraphTestable.{u₁} (fun ⦃_V⦄ _ G ↦ H.Free G) :=
  QueryComplexity.IsGraphTestable.isTolerantGraphTestable
    (isGraphProperty_free H) (isGraphTestable_free H)

/-- For every fixed pattern order `h : ℕ` and tolerance parameters `0 ≤ ε₁ < ε₂`, there exists a
single query complexity bound `q` uniformly tolerantly testing `H.Free` across all `h`-vertex
pattern graphs `H`. -/
theorem exists_uniform_tolerantGraphTester_free.{u₁, w₁} (h : ℕ) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε : ε₁ < ε₂) :
    ∃ q : ℕ, ∀ {W : Type w₁} [Fintype W] (H : SimpleGraph W), Fintype.card W = h →
      ∀ (V : Type u₁) [Fintype V],
        ∃ A : QueryComplexity.DenseGraphAlg V,
          A.queryComplexity ≤ q ∧
            QueryComplexity.IsTolerantGraphTester (fun G : SimpleGraph V ↦ H.Free G) ε₁ ε₂ A := by
  classical
  have hex : ∀ H₀ : SimpleGraph (Fin h), ∃ q₀ : ℕ, ∀ (V : Type u₁) [Fintype V],
      ∃ A : QueryComplexity.DenseGraphAlg V,
        A.queryComplexity ≤ q₀ ∧
          QueryComplexity.IsTolerantGraphTester (fun G : SimpleGraph V ↦ H₀.Free G) ε₁ ε₂ A :=
    fun H₀ ↦ QueryComplexity.isTolerantGraphTestable_iff.mp
      (isTolerantGraphTestable_free.{u₁, 0} H₀) hε₁ hε
  choose qFun hqFun using hex
  refine ⟨Finset.univ.sup qFun, fun {W} _ H hcard V _ ↦ ?_⟩
  let e : W ≃ Fin h := Fintype.equivFinOfCardEq hcard
  let H₀ : SimpleGraph (Fin h) := H.comap e.symm
  have hiso : H₀ ≃g H := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  have hfree_eq : (fun G : SimpleGraph V ↦ H.Free G) = (fun G : SimpleGraph V ↦ H₀.Free G) := by
    funext G
    exact propext ⟨fun hH ⟨f⟩ ↦ hH ⟨f.comp hiso.symm.toCopy⟩,
      fun hH₀ ⟨f⟩ ↦ hH₀ ⟨f.comp hiso.toCopy⟩⟩
  obtain ⟨A, hAq, hAtol⟩ := hqFun H₀ V
  refine ⟨A, hAq.trans (Finset.le_sup (f := qFun) (Finset.mem_univ H₀)), ?_⟩
  rwa [hfree_eq]

private lemma tgt_cliqueFree_iff {V : Type u} (r : ℕ) (G : SimpleGraph V) :
    G.CliqueFree r ↔ (⊤ : SimpleGraph (Fin r)).Free G := by
  classical
  constructor
  · intro hcf ⟨f⟩
    refine hcf (Finset.univ.image f) ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
      exact f.toHom.map_rel fun hab ↦ hxy (congrArg f hab)
    · have hfinj : Function.Injective (f : Fin r → V) := fun _ _ h ↦ f.injective h
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  · intro hfree s hs
    have hcard : Fintype.card s = r := by rw [Fintype.card_coe, hs.card_eq]
    let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    refine hfree ⟨⟨⟨fun i ↦ (e i).1, ?_⟩, Subtype.val_injective.comp e.injective⟩⟩
    intro a b hab
    exact hs.1 (e a).2 (e b).2 fun hEq ↦ hab (e.injective (Subtype.ext hEq))

/-- For every `r : ℕ`, `r`-clique-freeness `SimpleGraph.CliqueFree r` is constant-query
tolerantly testable in the dense-graph model. -/
theorem isTolerantGraphTestable_cliqueFree.{u₁} (r : ℕ) :
    QueryComplexity.IsTolerantGraphTestable.{u₁} (fun ⦃_V⦄ _ G ↦ G.CliqueFree r) := by
  have hEq : (fun ⦃V : Type u₁⦄ [Fintype V] (G : SimpleGraph V) ↦ G.CliqueFree r) =
      (fun ⦃V : Type u₁⦄ [Fintype V] (G : SimpleGraph V) ↦ (⊤ : SimpleGraph (Fin r)).Free G) := by
    funext V _ G; exact propext (tgt_cliqueFree_iff r G)
  rw [hEq]; exact isTolerantGraphTestable_free (⊤ : SimpleGraph (Fin r))

end SimpleGraph
