/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution.ProverDelayer
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# The Propositional Ordering Principle and Tree-Like Resolution Lower Bounds

The **Ordering Principle** `OP_n` asserts in propositional conjunctive normal form that a binary
relation `P_{i, j}` (`i ≠ j` in `Fin n`) on an `n`-element set is transitive and asymmetric (hence
a strict partial order) while possessing no minimal element. Introduced by Krishnamurthy (1985) and
shown to admit polynomial-size general resolution refutations by Stålmarck (1996), `OP_n` requires
exponentially large tree-like resolution refutations (Bonet and Galesi, 2001).

This module formalizes `OP_n` on `Cslib.Logic.PL.CNF`, characterizes its satisfiability under
standard Lean axioms, proves a general state-space symmetric Prover–Delayer lower-bound theorem for
`Cslib.Logic.PL.CNF.Derivation` and `Cslib.DecisionTree.FindsFalsifiedClause`, and derives the
exponential `2 ^ ((n - 1) / 2)` leaf and node lower bounds for tree-like resolution refutations and
DPLL search trees of `OP_n` (and of any injectively relabeled copy).

## Main definitions

* `PaperLib.Propositional.PartialAssignExtends`: domain-extension preorder on partial Boolean
  assignments `V → Option Bool`.
* `PaperLib.Propositional.OrderingVar`: off-diagonal variable `P_{i, j}` (`row col : Fin n`,
  `row_ne_col : row ≠ col`) of the `n`-element Ordering Principle, with column-major index
  `OrderingVar.colMajorIdx`.
* `PaperLib.Propositional.orderedColVars`: ordered list of the `n - 1` variables in column `j`
  sorted by increasing row index.
* `PaperLib.Propositional.transitivityClause`, `PaperLib.Propositional.antisymmetryClause`,
  `PaperLib.Propositional.nonMinimalityClause`: the transitivity
  (`¬P_{i, j} ∨ ¬P_{j, k} ∨ P_{i, k}`), antisymmetry (`¬P_{i, j} ∨ ¬P_{j, i}`), and non-minimality
  (`⋁_{i ≠ j} P_{i, j}`) clauses.
* `PaperLib.Propositional.transitivityCNF`, `PaperLib.Propositional.antisymmetryCNF`,
  `PaperLib.Propositional.nonMinimalityCNF`, `PaperLib.Propositional.orderingPrinciple`: the three
  clause blocks and full Ordering Principle CNF formula `OP_n = A_n ++ B_n ++ D_n`.

## Main results

* `PaperLib.Propositional.pow_pot_le_leafCount_of_state_delayer`,
  `PaperLib.Propositional.pow_pot_le_size_of_state_delayer`,
  `PaperLib.Propositional.pow_pot_le_dpll_leafCount_of_state_delayer`: symmetric state-space
  Prover–Delayer lower bounds for tree-like resolution derivations and DPLL search trees.
* `PaperLib.Propositional.card_orderingVar`, `PaperLib.Propositional.colMajorIdx_lt`,
  `PaperLib.Propositional.colMajorIdx_injective`, `PaperLib.Propositional.colMajorIdx_lt_iff`:
  cardinality `n * (n - 1)` and column-major linear-order characterization of `OrderingVar n`.
* `PaperLib.Propositional.satisfiable_orderingPrinciple_iff`,
  `PaperLib.Propositional.not_satisfiable_orderingPrinciple`: `OP_n` is satisfiable iff `n = 0`.
* `PaperLib.Propositional.two_pow_le_leafCount_orderingPrinciple`,
  `PaperLib.Propositional.two_pow_le_size_orderingPrinciple`,
  `PaperLib.Propositional.two_pow_le_leafCount_relabel_orderingPrinciple`,
  `PaperLib.Propositional.two_pow_le_dpll_leafCount_relabel_orderingPrinciple`: every tree-like
  resolution refutation and every DPLL search tree of `OP_n` (or an injectively relabeled copy) for
  `n ≥ 2` has at least `2 ^ ((n - 1) / 2)` leaves and nodes.

## References

* [B. Krishnamurthy, *Short proofs for tricky formulas*][krishnamurthy1985], Acta Informatica 22
  (1985), no. 3, 253–275, doi:10.1007/BF00265682.
* [G. Stålmarck, *Short resolution proofs for a sequence of tricky formulas*][stalmarck1996], Acta
  Informatica 33 (1996), no. 3, 277–280, doi:10.1007/s002360050044.
* [M. L. Bonet, N. Galesi, *Optimality of size-width tradeoffs for resolution*][bonetgalesi2001],
  Computational Complexity 10 (2001), no. 4, 261–276, doi:10.1007/s000370100000.

## Tags

propositional logic, proof complexity, tree-like resolution, DPLL, ordering principle,
Prover-Delayer game
-/

public section

namespace PaperLib

namespace Propositional

open Cslib.Logic.PL

/-! ### State-Space Prover–Delayer Lower Bounds for Tree-Like Resolution -/

section StateDelayer

variable {V : Type*}

/-- Domain-extension relation on partial Boolean assignments `V → Option Bool`: `ρ'` extends `ρ`
when every variable assigned by `ρ` retains the same Boolean value under `ρ'`. -/
def PartialAssignExtends (ρ ρ' : V → Option Bool) : Prop :=
  ∀ v b, ρ v = some b → ρ' v = some b

/-- Characterization of `PartialAssignExtends`. -/
theorem partialAssignExtends_iff {ρ ρ' : V → Option Bool} :
    PartialAssignExtends ρ ρ' ↔ ∀ v b, ρ v = some b → ρ' v = some b :=
  Iff.rfl

/-- Reflexivity of `PartialAssignExtends`. -/
@[simp]
theorem partialAssignExtends_refl (ρ : V → Option Bool) : PartialAssignExtends ρ ρ :=
  fun _ _ h ↦ h

/-- Transitivity of `PartialAssignExtends`. -/
theorem PartialAssignExtends.trans {ρ₁ ρ₂ ρ₃ : V → Option Bool}
    (h₁₂ : PartialAssignExtends ρ₁ ρ₂) (h₂₃ : PartialAssignExtends ρ₂ ρ₃) :
    PartialAssignExtends ρ₁ ρ₃ :=
  fun v b hv ↦ h₂₃ v b (h₁₂ v b hv)

/-- Clause falsification `Clause.FalsifiedBy` is preserved upward along `PartialAssignExtends`. -/
theorem falsifiedBy_of_extends {ρ ρ' : V → Option Bool} (hext : PartialAssignExtends ρ ρ')
    {c : Clause V} (hfals : Clause.FalsifiedBy ρ c) : Clause.FalsifiedBy ρ' c :=
  fun l hl ↦ hext l.1 (!l.2) (hfals l hl)

/-- Every decision tree `t : Cslib.DecisionTree V α` has at least one leaf. -/
private theorem one_le_decisionTree_leafCount {α : Type*} :
    ∀ t : Cslib.DecisionTree V α, 1 ≤ t.leafCount
  | .leaf _ => le_rfl
  | .node _ t₀ _ => (one_le_decisionTree_leafCount t₀).trans (Nat.le_add_right _ _)

/-- **State-Space Prover–Delayer Leaf Lower Bound**: if an invariant state space `(S, eval, pot,
inv)` never falsifies any clause of `φ` and splits every unassigned variable `v` in both Boolean
directions while losing at most `1` unit of potential whenever `0 < pot s`, then every tree-like
resolution derivation `d : φ.Derivation c` whose conclusion is falsified at an invariant state `s`
has at least `2 ^ pot s` leaves. -/
theorem pow_pot_le_leafCount_of_state_delayer [DecidableEq V] {S : Type*} (φ : CNF V)
    (eval : S → V → Option Bool) (pot : S → ℕ) (inv : S → Prop)
    (hno : ∀ s, inv s → ∀ c ∈ φ, ¬ Clause.FalsifiedBy (eval s) c)
    (hsplit : ∀ s, inv s → ∀ v : V, eval s v = none → 0 < pot s →
      ∃ s₀ s₁, inv s₀ ∧ inv s₁ ∧
        PartialAssignExtends (eval s) (eval s₀) ∧
        PartialAssignExtends (eval s) (eval s₁) ∧
        eval s₀ v = some false ∧ eval s₁ v = some true ∧
        pot s - 1 ≤ pot s₀ ∧ pot s - 1 ≤ pot s₁)
    {c : Clause V} (d : φ.Derivation c) :
    ∀ {s : S}, inv s → Clause.FalsifiedBy (eval s) c →
      2 ^ pot s ≤ d.toDecisionTree.leafCount := by
  induction d with
  | mem hc =>
    intro s hs hfals
    exact False.elim (hno s hs _ hc hfals)
  | @resolvent c₁ c₂ v d₁ d₂ _ _ ih₁ ih₂ =>
    intro s hs hfals
    simp only [CNF.Derivation.toDecisionTree, Cslib.DecisionTree.leafCount]
    by_cases hpot : pot s = 0
    · rw [hpot, Nat.pow_zero]
      exact (one_le_decisionTree_leafCount d₁.toDecisionTree).trans (Nat.le_add_right _ _)
    · have hpos : 0 < pot s := Nat.pos_of_ne_zero hpot
      cases hv : eval s v with
      | none =>
        obtain ⟨s₀, s₁, hs₀, hs₁, hext₀, hext₁, hv₀, hv₁, hpot₀, hpot₁⟩ :=
          hsplit s hs v hv hpos
        have hleft : 2 ^ pot s₀ ≤ d₁.toDecisionTree.leafCount :=
          ih₁ hs₀ ((falsifiedBy_of_extends hext₀ hfals).left_of_resolvent hv₀)
        have hright : 2 ^ pot s₁ ≤ d₂.toDecisionTree.leafCount :=
          ih₂ hs₁ ((falsifiedBy_of_extends hext₁ hfals).right_of_resolvent hv₁)
        have hpow₀ : 2 ^ (pot s - 1) ≤ d₁.toDecisionTree.leafCount :=
          (Nat.pow_le_pow_right (by decide) hpot₀).trans hleft
        have hpow₁ : 2 ^ (pot s - 1) ≤ d₂.toDecisionTree.leafCount :=
          (Nat.pow_le_pow_right (by decide) hpot₁).trans hright
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpot
        rw [hk, Nat.succ_sub_one] at hpow₀ hpow₁
        rw [hk, Nat.pow_succ, Nat.mul_two]
        exact Nat.add_le_add hpow₀ hpow₁
      | some b =>
        cases b
        · exact (ih₁ hs (hfals.left_of_resolvent hv)).trans (Nat.le_add_right _ _)
        · exact (ih₂ hs (hfals.right_of_resolvent hv)).trans (Nat.le_add_left _ _)

/-- **State-Space Prover–Delayer Node Lower Bound**: under the hypotheses of
`pow_pot_le_leafCount_of_state_delayer`, every tree-like resolution refutation `d : φ.Derivation []`
has size `2 ^ pot s₀ ≤ d.size` for any invariant initial state `s₀`. -/
theorem pow_pot_le_size_of_state_delayer [DecidableEq V] {S : Type*} (φ : CNF V)
    (eval : S → V → Option Bool) (pot : S → ℕ) (inv : S → Prop)
    (hno : ∀ s, inv s → ∀ c ∈ φ, ¬ Clause.FalsifiedBy (eval s) c)
    (hsplit : ∀ s, inv s → ∀ v : V, eval s v = none → 0 < pot s →
      ∃ s₀ s₁, inv s₀ ∧ inv s₁ ∧
        PartialAssignExtends (eval s) (eval s₀) ∧
        PartialAssignExtends (eval s) (eval s₁) ∧
        eval s₀ v = some false ∧ eval s₁ v = some true ∧
        pot s - 1 ≤ pot s₀ ∧ pot s - 1 ≤ pot s₁)
    {s₀ : S} (hs₀ : inv s₀) (d : φ.Derivation []) :
    2 ^ pot s₀ ≤ d.size :=
  (pow_pot_le_leafCount_of_state_delayer φ eval pot inv hno hsplit d hs₀
    (Clause.falsifiedBy_nil _)).trans d.leafCount_toDecisionTree_le_size

/-- **State-Space Prover–Delayer DPLL Search-Tree Lower Bound**: under the hypotheses of
`pow_pot_le_leafCount_of_state_delayer`, every DPLL decision tree `t` finding a falsified clause of
`φ` (`t.FindsFalsifiedClause φ`) has at least `2 ^ pot s₀` leaves. -/
theorem pow_pot_le_dpll_leafCount_of_state_delayer {S : Type*} (φ : CNF V)
    (eval : S → V → Option Bool) (pot : S → ℕ) (inv : S → Prop)
    (hno : ∀ s, inv s → ∀ c ∈ φ, ¬ Clause.FalsifiedBy (eval s) c)
    (hsplit : ∀ s, inv s → ∀ v : V, eval s v = none → 0 < pot s →
      ∃ s₀ s₁, inv s₀ ∧ inv s₁ ∧
        PartialAssignExtends (eval s) (eval s₀) ∧
        PartialAssignExtends (eval s) (eval s₁) ∧
        eval s₀ v = some false ∧ eval s₁ v = some true ∧
        pot s - 1 ≤ pot s₀ ∧ pot s - 1 ≤ pot s₁)
    {s₀ : S} (hs₀ : inv s₀) {t : Cslib.DecisionTree V (Clause V)}
    (ht : t.FindsFalsifiedClause φ) :
    2 ^ pot s₀ ≤ t.leafCount := by
  classical
  obtain ⟨d, hd⟩ := ht.exists_derivation_leafCount_le
  exact (pow_pot_le_leafCount_of_state_delayer φ eval pot inv hno hsplit d hs₀
    (Clause.falsifiedBy_nil _)).trans hd

end StateDelayer

/-! ### Off-Diagonal Ordering Variables and Column-Major Indexing -/

section OrderingVariables

/-- Propositional variable `P_{i, j}` (`row ≠ col` in `Fin n`) of the `n`-element Ordering
Principle, representing that element `row` strictly precedes element `col`. -/
@[ext]
structure OrderingVar (n : ℕ) where
  /-- Row element `i : Fin n`. -/
  row : Fin n
  /-- Column element `j : Fin n`. -/
  col : Fin n
  /-- Off-diagonal condition `row ≠ col`. -/
  row_ne_col : row ≠ col
  deriving DecidableEq

namespace OrderingVar

variable {n : ℕ}

/-- Equivalence between `OrderingVar n` and `{ p : Fin n × Fin n // p.1 ≠ p.2 }`. -/
def equivOffDiag (n : ℕ) : OrderingVar n ≃ { p : Fin n × Fin n // p.1 ≠ p.2 } where
  toFun v := ⟨(v.row, v.col), v.row_ne_col⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv v := by cases v; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

instance instFintype (n : ℕ) : Fintype (OrderingVar n) :=
  Fintype.ofEquiv { p : Fin n × Fin n // p.1 ≠ p.2 } (equivOffDiag n).symm

/-- Position `0, …, n - 2` of `v.row` among the `n - 1` rows distinct from `v.col`. -/
@[expose]
def rowRank (v : OrderingVar n) : ℕ :=
  if v.row.val < v.col.val then v.row.val else v.row.val - 1

/-- Every `OrderingVar n` satisfies `v.rowRank < n - 1` (and `n ≥ 2`). -/
theorem rowRank_lt (v : OrderingVar n) : v.rowRank < n - 1 := by
  have hne : v.row.val ≠ v.col.val := fun h ↦ v.row_ne_col (Fin.ext h)
  have hr := v.row.isLt
  have hc := v.col.isLt
  unfold rowRank
  split_ifs with hlt <;> omega

/-- Recovering `v.row.val` from `v.col.val` and `v.rowRank`. -/
theorem row_val_of_rowRank (v : OrderingVar n) :
    v.row.val = if v.rowRank < v.col.val then v.rowRank else v.rowRank + 1 := by
  have hne : v.row.val ≠ v.col.val := fun h ↦ v.row_ne_col (Fin.ext h)
  unfold rowRank
  split_ifs <;> omega

/-- Column-major index `0, …, n * (n - 1) - 1` of an `OrderingVar n`, ordering first by `col` and
then by `row`. -/
@[expose]
def colMajorIdx (v : OrderingVar n) : ℕ :=
  v.col.val * (n - 1) + v.rowRank

/-- `colMajorIdx v` lies strictly below `n * (n - 1)`. -/
theorem colMajorIdx_lt (v : OrderingVar n) : v.colMajorIdx < n * (n - 1) := by
  have hr := v.rowRank_lt
  have hc := v.col.isLt
  have hpos : 0 < n - 1 := by omega
  calc v.col.val * (n - 1) + v.rowRank
      < v.col.val * (n - 1) + (n - 1) := Nat.add_lt_add_left hr _
    _ = (v.col.val + 1) * (n - 1) := by rw [Nat.succ_mul]
    _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hc

/-- `colMajorIdx` is injective on `OrderingVar n`. -/
theorem colMajorIdx_injective (n : ℕ) : Function.Injective (colMajorIdx (n := n)) := by
  intro u v huv
  have hu := u.rowRank_lt
  have hv := v.rowRank_lt
  have hcol : u.col.val = v.col.val := by
    unfold colMajorIdx at huv
    rcases lt_trichotomy u.col.val v.col.val with hc | hc | hc
    · have hle : (u.col.val + 1) * (n - 1) ≤ v.col.val * (n - 1) :=
        Nat.mul_le_mul_right _ hc
      rw [Nat.succ_mul] at hle
      omega
    · exact hc
    · have hle : (v.col.val + 1) * (n - 1) ≤ u.col.val * (n - 1) :=
        Nat.mul_le_mul_right _ hc
      rw [Nat.succ_mul] at hle
      omega
  have hrank : u.rowRank = v.rowRank := by
    unfold colMajorIdx at huv
    rw [hcol] at huv
    exact Nat.add_left_cancel huv
  ext
  · rw [u.row_val_of_rowRank, v.row_val_of_rowRank, hcol, hrank]
  · exact hcol

/-- `colMajorIdx` compares lexicographically by `(col, row)`. -/
theorem colMajorIdx_lt_iff {u v : OrderingVar n} :
    u.colMajorIdx < v.colMajorIdx ↔
      u.col < v.col ∨ (u.col = v.col ∧ u.row < v.row) := by
  have hu := u.rowRank_lt
  have hv := v.rowRank_lt
  have hne_u : u.row.val ≠ u.col.val := fun h ↦ u.row_ne_col (Fin.ext h)
  have hne_v : v.row.val ≠ v.col.val := fun h ↦ v.row_ne_col (Fin.ext h)
  constructor
  · intro hlt
    rcases lt_trichotomy u.col.val v.col.val with hc | hc | hc
    · exact Or.inl hc
    · refine Or.inr ⟨Fin.ext hc, ?_⟩
      unfold colMajorIdx at hlt
      rw [hc] at hlt
      have hr : u.rowRank < v.rowRank := Nat.lt_of_add_lt_add_left hlt
      unfold rowRank at hr
      rw [hc] at hr hne_u
      change u.row.val < v.row.val
      split_ifs at hr <;> omega
    · exfalso
      have hle : (v.col.val + 1) * (n - 1) ≤ u.col.val * (n - 1) :=
        Nat.mul_le_mul_right _ hc
      unfold colMajorIdx at hlt
      rw [Nat.succ_mul] at hle
      omega
  · rintro (hc | ⟨hc, hr⟩)
    · have hle : (u.col.val + 1) * (n - 1) ≤ v.col.val * (n - 1) :=
        Nat.mul_le_mul_right _ hc
      unfold colMajorIdx
      rw [Nat.succ_mul] at hle
      omega
    · unfold colMajorIdx
      have hcv : u.col.val = v.col.val := congrArg Fin.val hc
      rw [hcv]
      refine Nat.add_lt_add_left ?_ _
      unfold rowRank
      rw [hcv] at hne_u ⊢
      have hrv : u.row.val < v.row.val := hr
      split_ifs <;> omega

end OrderingVar

/-- Equivalence `OrderingVar n ≃ Fin (n * (n - 1))` realized by `OrderingVar.colMajorIdx`. -/
@[expose]
def orderingVarEquivFin (n : ℕ) : OrderingVar n ≃ Fin (n * (n - 1)) where
  toFun v := ⟨v.colMajorIdx, v.colMajorIdx_lt⟩
  invFun k :=
    let j : ℕ := k.val / (n - 1)
    let r : ℕ := k.val % (n - 1)
    let i : ℕ := if r < j then r else r + 1
    have hn : 1 < n := by
      have hk := k.isLt
      rcases n with _ | _ | m
      · simp at hk
      · simp at hk
      · omega
    have hj : j < n := by
      have hk : k.val < (n - 1) * n := by simp [Nat.mul_comm]
      exact Nat.div_lt_of_lt_mul hk
    have hr : r < n - 1 := Nat.mod_lt _ (by omega)
    have hi : i < n := by dsimp [i]; split_ifs <;> omega
    have hne : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := by
      intro h
      have hv : i = j := congrArg Fin.val h
      dsimp [i] at hv
      split_ifs at hv <;> omega
    ⟨⟨i, hi⟩, ⟨j, hj⟩, hne⟩
  left_inv v := by
    have hr := v.rowRank_lt
    have hpos : 0 < n - 1 := by omega
    have hdiv : v.colMajorIdx / (n - 1) = v.col.val := by
      unfold OrderingVar.colMajorIdx
      rw [Nat.mul_comm v.col.val (n - 1), Nat.mul_add_div hpos,
        Nat.div_eq_zero_iff.mpr (Or.inr hr), Nat.add_zero]
    have hmod : v.colMajorIdx % (n - 1) = v.rowRank := by
      unfold OrderingVar.colMajorIdx
      rw [Nat.mul_comm v.col.val (n - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    ext
    · dsimp
      rw [hdiv, hmod, ← v.row_val_of_rowRank]
    · dsimp
      exact hdiv
  right_inv k := by
    ext
    have hk := k.isLt
    have hpos : 0 < n - 1 := by
      rcases n with _ | _ | m
      · simp at hk
      · simp at hk
      · omega
    have hr : k.val % (n - 1) < n - 1 := Nat.mod_lt _ hpos
    dsimp [OrderingVar.colMajorIdx, OrderingVar.rowRank]
    have hrr :
        (if (if k.val % (n - 1) < k.val / (n - 1) then k.val % (n - 1)
             else k.val % (n - 1) + 1) < k.val / (n - 1)
         then if k.val % (n - 1) < k.val / (n - 1) then k.val % (n - 1)
              else k.val % (n - 1) + 1
         else (if k.val % (n - 1) < k.val / (n - 1) then k.val % (n - 1)
               else k.val % (n - 1) + 1) - 1) = k.val % (n - 1) := by
      split_ifs <;> omega
    rw [hrr, Nat.mul_comm, Nat.div_add_mod]

/-- There are `n * (n - 1)` off-diagonal ordering variables on `n` elements. -/
@[simp]
theorem card_orderingVar (n : ℕ) : Fintype.card (OrderingVar n) = n * (n - 1) := by
  rw [Fintype.card_congr (orderingVarEquivFin n), Fintype.card_fin]

end OrderingVariables

/-! ### Clauses, Semantics, and Unsatisfiability of the Ordering Principle -/

section OrderingFormula

/-- Ordered list of the `n - 1` variables `P_{i, j}` in column `j : Fin n`, listed in increasing
order of row `i ≠ j`. -/
@[expose]
def orderedColVars (n : ℕ) (j : Fin n) : List (OrderingVar n) :=
  (List.finRange n).filterMap fun i ↦ if h : i ≠ j then some ⟨i, j, h⟩ else none

/-- Membership in `orderedColVars n j` holds iff `v.col = j`. -/
@[simp]
theorem mem_orderedColVars {n : ℕ} {j : Fin n} {v : OrderingVar n} :
    v ∈ orderedColVars n j ↔ v.col = j := by
  simp only [orderedColVars, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hne : i ≠ j
    · rw [dite_eq_left hne] at hi
      exact (Option.some.inj hi) ▸ rfl
    · rw [dite_eq_right hne] at hi
      cases hi
  · intro hj
    have hne : v.row ≠ j := hj ▸ v.row_ne_col
    refine ⟨v.row, ?_⟩
    rw [dite_eq_left hne]
    exact congrArg some (OrderingVar.ext rfl hj.symm)

/-- `orderedColVars n j` contains no duplicate variables. -/
theorem nodup_orderedColVars (n : ℕ) (j : Fin n) : (orderedColVars n j).Nodup := by
  refine (List.nodup_finRange n).filterMap ?_
  intro i₁ i₂ v h₁ h₂
  by_cases hne₁ : i₁ ≠ j
  · rw [dite_eq_left hne₁] at h₁
    by_cases hne₂ : i₂ ≠ j
    · rw [dite_eq_left hne₂] at h₂
      exact congrArg OrderingVar.row ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
    · rw [dite_eq_right hne₂] at h₂
      cases h₂
  · rw [dite_eq_right hne₁] at h₁
    cases h₁

/-- `orderedColVars n j` has length `n - 1`. -/
@[simp]
theorem length_orderedColVars (n : ℕ) (j : Fin n) : (orderedColVars n j).length = n - 1 := by
  let f : Fin n → Option (OrderingVar n) :=
    fun i ↦ if h : i ≠ j then some ⟨i, j, h⟩ else none
  have hfilt : ∀ (L : List (Fin n)), L.Nodup → j ∈ L →
      (L.filterMap f).length = L.length - 1 := by
    intro L hnd hj
    induction L with
    | nil => simp at hj
    | cons a l ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hj with rfl | hjl
      · have hfj : f j = none := dite_eq_right (not_not.mpr rfl)
        have hall : ∀ x ∈ l, x ≠ j := fun x hx hxj ↦ hnd.1 (hxj ▸ hx)
        have htail : (l.filterMap f).length = l.length := by
          clear hnd hj ih hfj
          induction l with
          | nil => rfl
          | cons b bs ihb =>
            have hbj : b ≠ j := hall b List.mem_cons_self
            have hfb : f b = some ⟨b, j, hbj⟩ := dite_eq_left hbj
            rw [List.filterMap_cons, hfb, List.length_cons,
              ihb (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)), List.length_cons]
        rw [List.filterMap_cons, hfj, htail, List.length_cons, Nat.add_sub_cancel]
      · have haj : a ≠ j := fun h ↦ hnd.1 (h.symm ▸ hjl)
        have hfa : f a = some ⟨a, j, haj⟩ := dite_eq_left haj
        have hpos : 1 ≤ l.length := by
          cases l with
          | nil => simp at hjl
          | cons _ _ => simp
        rw [List.filterMap_cons, hfa, List.length_cons, ih hnd.2 hjl, List.length_cons]
        omega
  simpa [orderedColVars, f] using
    hfilt (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)

/-- Variables in `orderedColVars n j` have strictly increasing `OrderingVar.row`. -/
theorem pairwise_row_lt_orderedColVars (n : ℕ) (j : Fin n) :
    ((orderedColVars n j).map OrderingVar.row).Pairwise (· < ·) := by
  have hsub : ((List.finRange n).filterMap fun i ↦
      if h : i ≠ j then some (⟨i, j, h⟩ : OrderingVar n) else none).map OrderingVar.row =
      (List.finRange n).filter (· ≠ j) := by
    induction (List.finRange n) with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x ≠ j
      · rw [List.filterMap_cons, dite_eq_left hx, List.map_cons, List.filter_cons_of_pos]
        · exact congrArg (x :: ·) ih
        · simpa using hx
      · rw [List.filterMap_cons, dite_eq_right hx, List.filter_cons_of_neg]
        · exact ih
        · simpa using hx
  unfold orderedColVars
  rw [hsub]
  exact (List.pairwise_lt_finRange n).filter _

/-- Transitivity clause `A(i, j, k) = ¬P_{i, j} ∨ ¬P_{j, k} ∨ P_{i, k}` for pairwise distinct
`i, j, k : Fin n`. -/
@[expose]
def transitivityClause {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Clause (OrderingVar n) :=
  [(⟨i, j, hij⟩, false), (⟨j, k, hjk⟩, false), (⟨i, k, hik⟩, true)]

/-- Antisymmetry clause `B(i, j) = ¬P_{i, j} ∨ ¬P_{j, i}` for `i ≠ j` in `Fin n`. -/
@[expose]
def antisymmetryClause {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Clause (OrderingVar n) :=
  [(⟨i, j, hij⟩, false), (⟨j, i, hij.symm⟩, false)]

/-- Non-minimality clause `D(j) = ⋁_{i ≠ j} P_{i, j}` asserting that column `j` has a predecessor
`i`. -/
@[expose]
def nonMinimalityClause {n : ℕ} (j : Fin n) : Clause (OrderingVar n) :=
  (orderedColVars n j).map (·, true)

/-- Block `A_n` of all `n (n - 1) (n - 2)` transitivity clauses `A(i, j, k)`. -/
def transitivityCNF (n : ℕ) : CNF (OrderingVar n) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange n).flatMap fun j ↦
      (List.finRange n).filterMap fun k ↦
        if hij : i ≠ j then
          if hjk : j ≠ k then
            if hik : i ≠ k then
              some (transitivityClause i j k hij hjk hik)
            else none
          else none
        else none

/-- Block `B_n` of all `n (n - 1)` antisymmetry clauses `B(i, j)`. -/
def antisymmetryCNF (n : ℕ) : CNF (OrderingVar n) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange n).filterMap fun j ↦
      if hij : i ≠ j then some (antisymmetryClause i j hij) else none

/-- Block `D_n` of all `n` non-minimality clauses `D(j)`. -/
def nonMinimalityCNF (n : ℕ) : CNF (OrderingVar n) :=
  (List.finRange n).map nonMinimalityClause

/-- The **Ordering Principle CNF formula** `OP_n = A_n ++ B_n ++ D_n` over `OrderingVar n`. -/
def orderingPrinciple (n : ℕ) : CNF (OrderingVar n) :=
  transitivityCNF n ++ antisymmetryCNF n ++ nonMinimalityCNF n

/-- Membership characterization of `transitivityCNF n`. -/
theorem mem_transitivityCNF {n : ℕ} {c : Clause (OrderingVar n)} :
    c ∈ transitivityCNF n ↔
      ∃ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        c = transitivityClause i j k hij hjk hik := by
  simp only [transitivityCNF, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨i, j, k, h⟩
    by_cases hij : i ≠ j
    · rw [dite_eq_left hij] at h
      by_cases hjk : j ≠ k
      · rw [dite_eq_left hjk] at h
        by_cases hik : i ≠ k
        · rw [dite_eq_left hik] at h
          exact ⟨i, j, k, hij, hjk, hik, (Option.some.inj h).symm⟩
        · rw [dite_eq_right hik] at h
          cases h
      · rw [dite_eq_right hjk] at h
        cases h
    · rw [dite_eq_right hij] at h
      cases h
  · rintro ⟨i, j, k, hij, hjk, hik, rfl⟩
    refine ⟨i, j, k, ?_⟩
    rw [dite_eq_left hij, dite_eq_left hjk, dite_eq_left hik]

/-- Membership characterization of `antisymmetryCNF n`. -/
theorem mem_antisymmetryCNF {n : ℕ} {c : Clause (OrderingVar n)} :
    c ∈ antisymmetryCNF n ↔
      ∃ (i j : Fin n) (hij : i ≠ j), c = antisymmetryClause i j hij := by
  simp only [antisymmetryCNF, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨i, j, h⟩
    by_cases hij : i ≠ j
    · rw [dite_eq_left hij] at h
      exact ⟨i, j, hij, (Option.some.inj h).symm⟩
    · rw [dite_eq_right hij] at h
      cases h
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨i, j, ?_⟩
    rw [dite_eq_left hij]

/-- Membership characterization of `nonMinimalityCNF n`. -/
theorem mem_nonMinimalityCNF {n : ℕ} {c : Clause (OrderingVar n)} :
    c ∈ nonMinimalityCNF n ↔ ∃ j : Fin n, c = nonMinimalityClause j := by
  simp only [nonMinimalityCNF, List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩, fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩⟩

/-- Membership characterization of `orderingPrinciple n`. -/
theorem mem_orderingPrinciple {n : ℕ} {c : Clause (OrderingVar n)} :
    c ∈ orderingPrinciple n ↔
      c ∈ transitivityCNF n ∨ c ∈ antisymmetryCNF n ∨ c ∈ nonMinimalityCNF n := by
  unfold orderingPrinciple
  simp only [List.mem_append, or_assoc]

/-- Evaluation of `transitivityClause i j k` under total assignment `σ`. -/
@[simp]
theorem eval_transitivityClause {n : ℕ} (σ : OrderingVar n → Bool) (i j k : Fin n)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (transitivityClause i j k hij hjk hik).eval σ = true ↔
      (σ ⟨i, j, hij⟩ = true ∧ σ ⟨j, k, hjk⟩ = true → σ ⟨i, k, hik⟩ = true) := by
  simp only [transitivityClause, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk]
  cases σ ⟨i, j, hij⟩ <;> cases σ ⟨j, k, hjk⟩ <;> cases σ ⟨i, k, hik⟩ <;> simp

/-- Evaluation of `antisymmetryClause i j` under total assignment `σ`. -/
@[simp]
theorem eval_antisymmetryClause {n : ℕ} (σ : OrderingVar n → Bool) (i j : Fin n) (hij : i ≠ j) :
    (antisymmetryClause i j hij).eval σ = true ↔
      ¬ (σ ⟨i, j, hij⟩ = true ∧ σ ⟨j, i, hij.symm⟩ = true) := by
  simp only [antisymmetryClause, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk]
  cases σ ⟨i, j, hij⟩ <;> cases σ ⟨j, i, hij.symm⟩ <;> simp

/-- Membership in `transitivityClause i j k`. -/
theorem mem_transitivityClause {n : ℕ} {i j k : Fin n} {hij : i ≠ j} {hjk : j ≠ k}
    {hik : i ≠ k} {l : Literal (OrderingVar n)} :
    l ∈ transitivityClause i j k hij hjk hik ↔
      l = (⟨i, j, hij⟩, false) ∨ l = (⟨j, k, hjk⟩, false) ∨ l = (⟨i, k, hik⟩, true) := by
  simp [transitivityClause]

/-- Membership in `antisymmetryClause i j`. -/
theorem mem_antisymmetryClause {n : ℕ} {i j : Fin n} {hij : i ≠ j}
    {l : Literal (OrderingVar n)} :
    l ∈ antisymmetryClause i j hij ↔
      l = (⟨i, j, hij⟩, false) ∨ l = (⟨j, i, hij.symm⟩, false) := by
  simp [antisymmetryClause]

/-- Length of `nonMinimalityClause j`. -/
@[simp]
theorem length_nonMinimalityClause {n : ℕ} (j : Fin n) :
    (nonMinimalityClause j).length = n - 1 := by
  simp [nonMinimalityClause]

/-- Indexing into `nonMinimalityClause j`. -/
theorem getElem_nonMinimalityClause {n : ℕ} (j : Fin n) {k : ℕ}
    (hk : k < (nonMinimalityClause j).length) :
    (nonMinimalityClause j)[k]'hk =
      ((orderedColVars n j)[k]'(by simpa [length_nonMinimalityClause] using hk), true) := by
  simp [nonMinimalityClause]

/-- Membership in `nonMinimalityClause j`. -/
@[simp]
theorem mem_nonMinimalityClause {n : ℕ} {j : Fin n} {l : Literal (OrderingVar n)} :
    l ∈ nonMinimalityClause j ↔ l.1.col = j ∧ l.2 = true := by
  simp only [nonMinimalityClause, List.mem_map, mem_orderedColVars]
  constructor
  · rintro ⟨v, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hcol, hpol⟩
    rcases l with ⟨v, b⟩
    subst hpol
    exact ⟨v, hcol, rfl⟩

/-- Evaluation of `nonMinimalityClause j` under total assignment `σ`. -/
@[simp]
theorem eval_nonMinimalityClause {n : ℕ} (σ : OrderingVar n → Bool) (j : Fin n) :
    (nonMinimalityClause j).eval σ = true ↔ ∃ (i : Fin n) (hij : i ≠ j), σ ⟨i, j, hij⟩ = true := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨⟨v, b⟩, hmem, hσ⟩
    obtain ⟨hcol, rfl⟩ := mem_nonMinimalityClause.mp hmem
    have hv : (⟨v.row, j, hcol ▸ v.row_ne_col⟩ : OrderingVar n) = v :=
      OrderingVar.ext rfl hcol.symm
    exact ⟨v.row, hcol ▸ v.row_ne_col, by rwa [hv]⟩
  · rintro ⟨i, hij, hσ⟩
    exact ⟨(⟨i, j, hij⟩, true), mem_nonMinimalityClause.mpr ⟨rfl, rfl⟩, hσ⟩

/-- **Unsatisfiability of the Ordering Principle**: for every `n > 0`, `orderingPrinciple n` is
unsatisfiable. -/
theorem not_satisfiable_orderingPrinciple {n : ℕ} (hn : 0 < n) :
    ¬ (orderingPrinciple n).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  let rel : Fin n → Fin n → Prop := fun i j ↦ ∃ hij : i ≠ j, σ ⟨i, j, hij⟩ = true
  have hasym : ∀ {i j : Fin n}, rel i j → ¬ rel j i := by
    rintro i j ⟨hij, h₁⟩ ⟨_, h₂⟩
    have hb := hσ _ (mem_orderingPrinciple.mpr
      (Or.inr (Or.inl (mem_antisymmetryCNF.mpr ⟨i, j, hij, rfl⟩))))
    exact (eval_antisymmetryClause σ i j hij).mp hb ⟨h₁, h₂⟩
  have htrans : ∀ {i j k : Fin n}, rel i j → rel j k → rel i k := by
    rintro i j k ⟨hij, h₁⟩ ⟨hjk, h₂⟩
    have hik : i ≠ k := by
      rintro rfl
      exact hasym ⟨hij, h₁⟩ ⟨hjk, h₂⟩
    have ha := hσ _ (mem_orderingPrinciple.mpr
      (Or.inl (mem_transitivityCNF.mpr ⟨i, j, k, hij, hjk, hik, rfl⟩)))
    exact ⟨hik, (eval_transitivityClause σ i j k hij hjk hik).mp ha ⟨h₁, h₂⟩⟩
  have hstep : ∀ (m : ℕ) (j : Fin n), ∃ i : Fin n, rel i j ∧
      (Finset.univ.filter (fun x ↦ rel x i)).card + m ≤
        (Finset.univ.filter (fun x ↦ rel x j)).card := by
    intro m
    induction m with
    | zero =>
      intro j
      have hd := hσ _ (mem_orderingPrinciple.mpr
        (Or.inr (Or.inr (mem_nonMinimalityCNF.mpr ⟨j, rfl⟩))))
      obtain ⟨i, hij, hrel⟩ := (eval_nonMinimalityClause σ j).mp hd
      have hsub : Finset.univ.filter (fun x ↦ rel x i) ⊂
          Finset.univ.filter (fun x ↦ rel x j) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hrel⟩, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨hii, _⟩
          exact hii rfl
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact htrans hx ⟨hij, hrel⟩
      have hlt := Finset.card_lt_card hsub
      exact ⟨i, ⟨hij, hrel⟩, by omega⟩
    | succ m ih =>
      intro j
      obtain ⟨i₁, hrel₁, hcard₁⟩ := ih j
      obtain ⟨i₀, hrel₀, hcard₀⟩ := ih i₁
      have hle : (Finset.univ.filter (fun x ↦ rel x i₀)).card <
          (Finset.univ.filter (fun x ↦ rel x i₁)).card := by
        have hsub : Finset.univ.filter (fun x ↦ rel x i₀) ⊂
            Finset.univ.filter (fun x ↦ rel x i₁) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel₀⟩, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rintro ⟨hii, _⟩
            exact hii rfl
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact htrans hx hrel₀
        exact Finset.card_lt_card hsub
      exact ⟨i₀, htrans hrel₀ hrel₁, by omega⟩
  obtain ⟨i, _, hcard⟩ := hstep (n + 1) ⟨0, hn⟩
  have hmax : (Finset.univ.filter (fun x ↦ rel x ⟨0, hn⟩)).card ≤ n := by
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  omega

/-- **Satisfiability Characterization of the Ordering Principle**: `orderingPrinciple n` is
satisfiable if and only if `n = 0`. -/
@[simp]
theorem satisfiable_orderingPrinciple_iff {n : ℕ} :
    (orderingPrinciple n).Satisfiable ↔ n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨fun v ↦ Fin.elim0 v.row, ?_⟩⟩
    rfl
  · exact ⟨fun h ↦ False.elim (not_satisfiable_orderingPrinciple hn h), fun h ↦ by omega⟩

end OrderingFormula

/-! ### Exponential Tree-Like Resolution and DPLL Lower Bounds for `OP_n` -/

section TreeLikeLowerBound

/-- Partial assignment on `OrderingVar n` induced by a linear chain `L : List (Fin n)` of active
elements: pairs with both endpoints in `L` are ordered by `L.idxOf`, while pairs with an endpoint
outside `L` remain unassigned (`none`). -/
private def chainAssign {n : ℕ} (L : List (Fin n)) (v : OrderingVar n) : Option Bool :=
  if v.row ∈ L ∧ v.col ∈ L then some (decide (L.idxOf v.row < L.idxOf v.col)) else none

private theorem chainAssign_eq_none_iff {n : ℕ} {L : List (Fin n)} {v : OrderingVar n} :
    chainAssign L v = none ↔ ¬ (v.row ∈ L ∧ v.col ∈ L) := by
  simp [chainAssign]

private theorem chainAssign_of_mem {n : ℕ} {L : List (Fin n)} {v : OrderingVar n}
    (hr : v.row ∈ L) (hc : v.col ∈ L) :
    chainAssign L v = some (decide (L.idxOf v.row < L.idxOf v.col)) := by
  simp [chainAssign, hr, hc]

private theorem idxOf_lt_idxOf_cons {α : Type*} [BEq α] [LawfulBEq α] {x a b : α} {L : List α}
    (ha : a ≠ x) (hb : b ≠ x) :
    (x :: L).idxOf a < (x :: L).idxOf b ↔ L.idxOf a < L.idxOf b := by
  rw [List.idxOf_cons_ne L ha.symm, List.idxOf_cons_ne L hb.symm]
  omega

private theorem idxOf_lt_idxOf_append {α : Type*} [BEq α] [LawfulBEq α] {a b : α}
    {L R : List α} (ha : a ∈ L) (hb : b ∈ L) :
    (L ++ R).idxOf a < (L ++ R).idxOf b ↔ L.idxOf a < L.idxOf b := by
  rw [List.idxOf_append_of_mem ha, List.idxOf_append_of_mem hb]

private theorem extends_chainAssign_cons {n : ℕ} {L : List (Fin n)} {x : Fin n} (hx : x ∉ L) :
    PartialAssignExtends (chainAssign L) (chainAssign (x :: L)) := by
  intro v b hv
  by_cases hmem : v.row ∈ L ∧ v.col ∈ L
  · rw [chainAssign_of_mem hmem.1 hmem.2, Option.some.injEq] at hv
    have hr : v.row ≠ x := fun h ↦ hx (h ▸ hmem.1)
    have hc : v.col ≠ x := fun h ↦ hx (h ▸ hmem.2)
    rw [chainAssign_of_mem (List.mem_cons_of_mem x hmem.1) (List.mem_cons_of_mem x hmem.2),
      Option.some.injEq, ← hv]
    simp [idxOf_lt_idxOf_cons hr hc]
  · simp [chainAssign, hmem] at hv

private theorem extends_chainAssign_append {n : ℕ} {L R : List (Fin n)} :
    PartialAssignExtends (chainAssign L) (chainAssign (L ++ R)) := by
  intro v b hv
  by_cases hmem : v.row ∈ L ∧ v.col ∈ L
  · rw [chainAssign_of_mem hmem.1 hmem.2, Option.some.injEq] at hv
    rw [chainAssign_of_mem (List.mem_append_left R hmem.1) (List.mem_append_left R hmem.2),
      Option.some.injEq, ← hv]
    simp [idxOf_lt_idxOf_append hmem.1 hmem.2]
  · simp [chainAssign, hmem] at hv

private theorem chainAssign_no_falsify {n : ℕ} (hn : 2 ≤ n) {L : List (Fin n)}
    (hnd : L.Nodup) (hlen : L.length ≤ n - 1) :
    ∀ c ∈ orderingPrinciple n, ¬ Clause.FalsifiedBy (chainAssign L) c := by
  intro c hc hfals
  rcases mem_orderingPrinciple.mp hc with hA | hB | hD
  · obtain ⟨i, j, k, hij, hjk, hik, rfl⟩ := mem_transitivityCNF.mp hA
    have h₁ := hfals (⟨i, j, hij⟩, false) (by simp [transitivityClause])
    have h₂ := hfals (⟨j, k, hjk⟩, false) (by simp [transitivityClause])
    have h₃ := hfals (⟨i, k, hik⟩, true) (by simp [transitivityClause])
    by_cases hijL : i ∈ L ∧ j ∈ L
    · by_cases hjkL : j ∈ L ∧ k ∈ L
      · rw [chainAssign_of_mem hijL.1 hijL.2] at h₁
        rw [chainAssign_of_mem hjkL.1 hjkL.2] at h₂
        rw [chainAssign_of_mem hijL.1 hjkL.2] at h₃
        simp only [Bool.not_false, Bool.not_true, Option.some.injEq, decide_eq_true_eq,
          decide_eq_false_iff_not] at h₁ h₂ h₃
        exact h₃ (Nat.lt_trans h₁ h₂)
      · simp [chainAssign, hjkL] at h₂
    · simp [chainAssign, hijL] at h₁
  · obtain ⟨i, j, hij, rfl⟩ := mem_antisymmetryCNF.mp hB
    have h₁ := hfals (⟨i, j, hij⟩, false) (by simp [antisymmetryClause])
    have h₂ := hfals (⟨j, i, hij.symm⟩, false) (by simp [antisymmetryClause])
    by_cases hijL : i ∈ L ∧ j ∈ L
    · rw [chainAssign_of_mem hijL.1 hijL.2] at h₁
      rw [chainAssign_of_mem hijL.2 hijL.1] at h₂
      simp only [Bool.not_false, Option.some.injEq, decide_eq_true_eq] at h₁ h₂
      omega
    · simp [chainAssign, hijL] at h₁
  · obtain ⟨j, rfl⟩ := mem_nonMinimalityCNF.mp hD
    have hex : ∃ u : Fin n, u ∉ L := by
      by_contra! hall
      have hcard : n ≤ L.length := by
        have hsub : Finset.univ ⊆ L.toFinset := fun u _ ↦ List.mem_toFinset.mpr (hall u)
        have := Finset.card_le_card hsub
        rwa [Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hnd] at this
      omega
    obtain ⟨u, hu⟩ := hex
    by_cases huj : u = j
    · subst huj
      obtain ⟨i, hij⟩ : ∃ i : Fin n, i ≠ u := by
        by_cases h0 : (⟨0, by omega⟩ : Fin n) = u
        · refine ⟨⟨1, by omega⟩, fun h1 ↦ ?_⟩
          have : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans h1.symm)
          omega
        · exact ⟨⟨0, by omega⟩, h0⟩
      have hf := hfals (⟨i, u, hij⟩, true) (mem_nonMinimalityClause.mpr ⟨rfl, rfl⟩)
      simp [chainAssign, hu] at hf
    · have hf := hfals (⟨u, j, huj⟩, true) (mem_nonMinimalityClause.mpr ⟨rfl, rfl⟩)
      simp [chainAssign, hu] at hf

private theorem chainAssign_split {n : ℕ} :
    ∀ (L : List (Fin n)), L.Nodup ∧ L.length ≤ n - 1 →
      ∀ v : OrderingVar n, chainAssign L v = none → 0 < (n - 1 - L.length) / 2 →
      ∃ L₀ L₁ : List (Fin n),
        (L₀.Nodup ∧ L₀.length ≤ n - 1) ∧
        (L₁.Nodup ∧ L₁.length ≤ n - 1) ∧
        PartialAssignExtends (chainAssign L) (chainAssign L₀) ∧
        PartialAssignExtends (chainAssign L) (chainAssign L₁) ∧
        chainAssign L₀ v = some false ∧
        chainAssign L₁ v = some true ∧
        (n - 1 - L.length) / 2 - 1 ≤ (n - 1 - L₀.length) / 2 ∧
        (n - 1 - L.length) / 2 - 1 ≤ (n - 1 - L₁.length) / 2 := by
  rintro L ⟨hnd, hlen⟩ v hnone hpos
  have hroom : L.length + 2 ≤ n - 1 := by omega
  have hnotboth := chainAssign_eq_none_iff.mp hnone
  by_cases hr : v.row ∈ L
  · have hc : v.col ∉ L := fun hc ↦ hnotboth ⟨hr, hc⟩
    refine ⟨v.col :: L, L ++ [v.col], ?_, ?_,
      extends_chainAssign_cons hc, extends_chainAssign_append, ?_, ?_, ?_, ?_⟩
    · exact ⟨List.nodup_cons.mpr ⟨hc, hnd⟩, by simp; omega⟩
    · exact ⟨hnd.append (List.nodup_singleton _) (by simp [hc]), by simp; omega⟩
    · have hne : v.row ≠ v.col := v.row_ne_col
      rw [chainAssign_of_mem (List.mem_cons_of_mem _ hr) List.mem_cons_self]
      simp [List.idxOf_cons_self, List.idxOf_cons_ne L hne.symm]
    · rw [chainAssign_of_mem (List.mem_append_left _ hr) (by simp)]
      rw [List.idxOf_append_of_mem hr, List.idxOf_append_of_notMem hc, List.idxOf_cons_self]
      simp [List.idxOf_lt_length_iff.mpr hr]
    · simp; omega
    · simp; omega
  · by_cases hc : v.col ∈ L
    · refine ⟨L ++ [v.row], v.row :: L, ?_, ?_,
        extends_chainAssign_append, extends_chainAssign_cons hr, ?_, ?_, ?_, ?_⟩
      · exact ⟨hnd.append (List.nodup_singleton _) (by simp [hr]), by simp; omega⟩
      · exact ⟨List.nodup_cons.mpr ⟨hr, hnd⟩, by simp; omega⟩
      · rw [chainAssign_of_mem (by simp) (List.mem_append_left _ hc)]
        rw [List.idxOf_append_of_notMem hr, List.idxOf_append_of_mem hc, List.idxOf_cons_self]
        have hlt := List.idxOf_lt_length_iff.mpr hc
        simp; omega
      · have hne : v.col ≠ v.row := v.row_ne_col.symm
        rw [chainAssign_of_mem List.mem_cons_self (List.mem_cons_of_mem _ hc)]
        simp [List.idxOf_cons_self, List.idxOf_cons_ne L hne.symm]
      · simp; omega
      · simp; omega
    · have hne : v.row ≠ v.col := v.row_ne_col
      have hnd₀ : (L ++ [v.col, v.row]).Nodup := by
        refine hnd.append ?_ ?_
        · simp [hne.symm]
        · intro x hxL hxR
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxR
          rcases hxR with rfl | rfl
          · exact hc hxL
          · exact hr hxL
      have hnd₁ : (L ++ [v.row, v.col]).Nodup := by
        refine hnd.append ?_ ?_
        · simp [hne]
        · intro x hxL hxR
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxR
          rcases hxR with rfl | rfl
          · exact hr hxL
          · exact hc hxL
      refine ⟨L ++ [v.col, v.row], L ++ [v.row, v.col],
        ⟨hnd₀, by simp; omega⟩, ⟨hnd₁, by simp; omega⟩,
        extends_chainAssign_append, extends_chainAssign_append, ?_, ?_, ?_, ?_⟩
      · rw [chainAssign_of_mem (by simp) (by simp)]
        rw [List.idxOf_append_of_notMem hr, List.idxOf_append_of_notMem hc,
          List.idxOf_cons_self, List.idxOf_cons_ne _ hne.symm, List.idxOf_cons_self]
        simp
      · rw [chainAssign_of_mem (by simp) (by simp)]
        rw [List.idxOf_append_of_notMem hr, List.idxOf_append_of_notMem hc,
          List.idxOf_cons_self, List.idxOf_cons_ne _ hne, List.idxOf_cons_self]
        simp
      · simp; omega
      · simp; omega

/-- **Exponential Tree-Like Resolution Leaf Lower Bound for `OP_n`** (Bonet–Galesi, 2001): for
every `n ≥ 2`, every tree-like resolution refutation `d : (orderingPrinciple n).Derivation []` has
at least `2 ^ ((n - 1) / 2)` leaves. -/
theorem two_pow_le_leafCount_orderingPrinciple {n : ℕ} (hn : 2 ≤ n)
    (d : (orderingPrinciple n).Derivation []) :
    2 ^ ((n - 1) / 2) ≤ d.toDecisionTree.leafCount := by
  have h := pow_pot_le_leafCount_of_state_delayer (orderingPrinciple n)
    (S := List (Fin n)) chainAssign (fun L ↦ (n - 1 - L.length) / 2)
    (fun L ↦ L.Nodup ∧ L.length ≤ n - 1)
    (fun _ hL ↦ chainAssign_no_falsify hn hL.1 hL.2)
    chainAssign_split d (s := []) ⟨List.nodup_nil, Nat.zero_le _⟩ (Clause.falsifiedBy_nil _)
  simpa using h

/-- **Exponential Tree-Like Resolution Size Lower Bound for `OP_n`** (Bonet–Galesi, 2001): for
every `n ≥ 2`, every tree-like resolution refutation `d : (orderingPrinciple n).Derivation []` has
at least `2 ^ ((n - 1) / 2)` nodes. -/
theorem two_pow_le_size_orderingPrinciple {n : ℕ} (hn : 2 ≤ n)
    (d : (orderingPrinciple n).Derivation []) :
    2 ^ ((n - 1) / 2) ≤ d.size :=
  (two_pow_le_leafCount_orderingPrinciple hn d).trans d.leafCount_toDecisionTree_le_size

/-- **Relabeled Ordering Principle Tree-Like Resolution Lower Bound**: for `n ≥ 2` and any
injective variable renaming `f : OrderingVar n → W`, every tree-like resolution refutation of
`(orderingPrinciple n).relabel f` has at least `2 ^ ((n - 1) / 2)` leaves. -/
theorem two_pow_le_leafCount_relabel_orderingPrinciple {n : ℕ} {W : Type*} [DecidableEq W]
    (hn : 2 ≤ n) {f : OrderingVar n → W} (hf : Function.Injective f)
    (d : ((orderingPrinciple n).relabel f).Derivation []) :
    2 ^ ((n - 1) / 2) ≤ d.toDecisionTree.leafCount := by
  obtain ⟨d', hs⟩ := CNF.Derivation.exists_size_eq_of_relabel hf d
  have h₁ := d.two_mul_leafCount_toDecisionTree
  have h₂ := d'.two_mul_leafCount_toDecisionTree
  have hle := two_pow_le_leafCount_orderingPrinciple hn d'
  omega

/-- **Relabeled Ordering Principle DPLL Search-Tree Lower Bound**: for `n ≥ 2` and any injective
variable renaming `f : OrderingVar n → W`, every DPLL decision tree finding a falsified clause of
`(orderingPrinciple n).relabel f` has at least `2 ^ ((n - 1) / 2)` leaves. -/
theorem two_pow_le_dpll_leafCount_relabel_orderingPrinciple {n : ℕ} {W : Type*}
    (hn : 2 ≤ n) {f : OrderingVar n → W} (hf : Function.Injective f)
    {t : Cslib.DecisionTree W (Clause W)}
    (ht : t.FindsFalsifiedClause ((orderingPrinciple n).relabel f)) :
    2 ^ ((n - 1) / 2) ≤ t.leafCount := by
  classical
  obtain ⟨d, hd⟩ := ht.exists_derivation_leafCount_le
  exact (two_pow_le_leafCount_relabel_orderingPrinciple hn hf d).trans hd

-- Private sanity and non-vacuity checks on `n = 4` (`2 ^ ((4 - 1) / 2) = 2` and `12` variables).
example : Fintype.card (OrderingVar 4) = 12 := by simp

example : ¬ (orderingPrinciple 4).Satisfiable :=
  not_satisfiable_orderingPrinciple (by decide)

end TreeLikeLowerBound

end Propositional

end PaperLib
