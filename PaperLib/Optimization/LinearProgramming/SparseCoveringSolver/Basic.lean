/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.RealRAM.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Covering Linear Programs: Carrier, Attainment, and Real-RAM Encoding

This module develops the foundational mathematical carrier, feasibility and attainment theory,
and canonical two-bank Real-RAM memory encoding for sparse covering linear programs
\[
  \min \bigl\{ c^\top x : A(L) x \ge b,\; x \ge 0 \bigr\},
\]
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sparse covering LP carrier and matrix assembly**: `SparseEntry`, `SparseCoveringLP`,
   `SparseCoveringLP.assembledMatrix`, `SparseCoveringLP.objective`,
   `SparseCoveringLP.IsPrimalFeasible`, `SparseCoveringLP.HasRowSupport`, and
   `SparseCoveringLP.optVal`.
2. **Assembled matrix properties**: nonnegativity, exact distinct-index evaluation, and entry/row
   positivity characterizations.
3. **Feasibility, attainment, and base cases**: row-support feasibility equivalence,
   compactness-based attainment of `optVal`, zero-right-hand-side triviality, single-constraint
   ratio attainment, and a concrete non-degenerate $2 \times 2$ instance.
4. **Canonical Real-RAM input/output encoding**: `encI`, `encR`, `feasibleFlag`, `decodePrimal`,
   exact readback lemmas, and global injectivity `enc_injective`.

## References

* G. B. Dantzig, *Linear Programming and Extensions*, Princeton University Press, 1963,
  `doi:10.7249/r366`.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Algorithms and
  Combinatorics, Vol. 24, Springer-Verlag, Berlin, 2003.
* F. P. Preparata and M. I. Shamos, *Computational Geometry: An Introduction*, Springer-Verlag,
  New York, 1985, `doi:10.1007/978-1-4612-1098-6`.
-/

public section

namespace PaperLib.Optimization.SparseCoveringSolver

open PaperLib.Computability.RealRAM

/-! ### 1. Sparse Covering Linear Programs and Matrix Assembly -/

/-- A single sparse matrix entry `(row, col, val)` storing a row index, column index, and real
coefficient. -/
@[ext]
structure SparseEntry : Type where
  /-- Zero-based row index. -/
  row : ℕ
  /-- Zero-based column index. -/
  col : ℕ
  /-- Coefficient value. -/
  val : ℝ

namespace SparseEntry

instance instInhabited : Inhabited SparseEntry :=
  ⟨⟨0, 0, 0⟩⟩

end SparseEntry

/-- A sparse covering linear program $\min \{ c^\top x : A x \ge b,\; x \ge 0 \}$ with
dimensions $m, n \ge 1$, finite list `entries` of strictly positive entries, nonnegative RHS
`b ≥ 0`, and strictly positive cost vector `c > 0`. -/
@[ext]
structure SparseCoveringLP : Type where
  /-- Number of covering constraints (`m ≥ 1`). -/
  m : ℕ
  /-- Number of primal variables (`n ≥ 1`). -/
  n : ℕ
  /-- Finite list of positive matrix entries. -/
  entries : List SparseEntry
  /-- Nonnegative right-hand side vector $b \in \mathbb{R}^m_{\ge 0}$. -/
  b : Fin m → ℝ
  /-- Strictly positive cost vector $c \in \mathbb{R}^n_{> 0}$. -/
  c : Fin n → ℝ
  /-- At least one constraint. -/
  hm : 1 ≤ m
  /-- At least one variable. -/
  hn : 1 ≤ n
  /-- Every sparse entry has in-bounds indices and strictly positive value. -/
  entries_valid : ∀ e ∈ entries, e.row < m ∧ e.col < n ∧ 0 < e.val
  /-- Nonnegativity of the right-hand side vector `b`. -/
  b_nonneg : ∀ i, 0 ≤ b i
  /-- Strict positivity of the cost vector `c`. -/
  c_pos : ∀ j, 0 < c j

namespace SparseCoveringLP

instance instInhabited : Inhabited SparseCoveringLP :=
  ⟨{ m := 1
     n := 1
     entries := []
     b := fun _ ↦ 0
     c := fun _ ↦ 1
     hm := le_rfl
     hn := le_rfl
     entries_valid := fun _ h ↦ by simp at h
     b_nonneg := fun _ ↦ le_rfl
     c_pos := fun _ ↦ zero_lt_one }⟩

/-- Constraint count is strictly positive. -/
lemma m_pos (L : SparseCoveringLP) : 0 < L.m := L.hm

/-- Variable count is strictly positive. -/
lemma n_pos (L : SparseCoveringLP) : 0 < L.n := L.hn

/-- Assembled constraint matrix $A(L) \in \mathbb{R}^{m \times n}$ summing the values of all
entries in `L.entries` at each position `(i, j)`. -/
@[expose] noncomputable def assembledMatrix (L : SparseCoveringLP) (i : Fin L.m) (j : Fin L.n) :
    ℝ :=
  ∑ k : Fin L.entries.length,
    if L.entries[k].row = i.1 ∧ L.entries[k].col = j.1 then L.entries[k].val else 0

/-- Definitional unfolding of `assembledMatrix`. -/
lemma assembledMatrix_def (L : SparseCoveringLP) (i : Fin L.m) (j : Fin L.n) :
    L.assembledMatrix i j =
      ∑ k : Fin L.entries.length,
        if L.entries[k].row = i.1 ∧ L.entries[k].col = j.1 then L.entries[k].val else 0 :=
  rfl

/-- Linear objective $c^\top x = \sum_{j=0}^{n-1} c_j x_j$. -/
@[expose] def objective (L : SparseCoveringLP) (x : Fin L.n → ℝ) : ℝ :=
  ∑ j : Fin L.n, L.c j * x j

/-- Definitional unfolding of `objective`. -/
lemma objective_def (L : SparseCoveringLP) (x : Fin L.n → ℝ) :
    L.objective x = ∑ j : Fin L.n, L.c j * x j :=
  rfl

@[simp] lemma objective_zero (L : SparseCoveringLP) : L.objective 0 = 0 := by
  simp [objective]

/-- Primal feasibility predicate for `L`: $x \ge 0$ and $\sum_{j=0}^{n-1} A(L)_{i, j} x_j \ge b_i$
for all $0 \le i < m$. -/
@[expose] def IsPrimalFeasible (L : SparseCoveringLP) (x : Fin L.n → ℝ) : Prop :=
  (∀ j : Fin L.n, 0 ≤ x j) ∧ ∀ i : Fin L.m, L.b i ≤ ∑ j : Fin L.n, L.assembledMatrix i j * x j

/-- Characterization of `IsPrimalFeasible`. -/
lemma isPrimalFeasible_iff (L : SparseCoveringLP) (x : Fin L.n → ℝ) :
    L.IsPrimalFeasible x ↔
      (∀ j : Fin L.n, 0 ≤ x j) ∧
        ∀ i : Fin L.m, L.b i ≤ ∑ j : Fin L.n, L.assembledMatrix i j * x j :=
  Iff.rfl

/-- Row-support feasibility condition: every constraint $i$ with $b_i > 0$ has at least one sparse
entry in row $i$. -/
@[expose] def HasRowSupport (L : SparseCoveringLP) : Prop :=
  ∀ i : Fin L.m, 0 < L.b i → ∃ e ∈ L.entries, e.row = i.1

/-- Characterization of `HasRowSupport`. -/
lemma hasRowSupport_iff (L : SparseCoveringLP) :
    L.HasRowSupport ↔ ∀ i : Fin L.m, 0 < L.b i → ∃ e ∈ L.entries, e.row = i.1 :=
  Iff.rfl

/-- Set of objective values achieved by primal feasible vectors of `L`. -/
@[expose] def feasibleObjectives (L : SparseCoveringLP) : Set ℝ :=
  {v | ∃ x : Fin L.n → ℝ, L.IsPrimalFeasible x ∧ L.objective x = v}

/-- Membership characterization for `feasibleObjectives`. -/
lemma mem_feasibleObjectives_iff (L : SparseCoveringLP) (v : ℝ) :
    v ∈ L.feasibleObjectives ↔ ∃ x : Fin L.n → ℝ, L.IsPrimalFeasible x ∧ L.objective x = v :=
  Iff.rfl

/-- Optimal objective value $\mathrm{OPT}(L) = \inf \{ c^\top x : x \text{ primal feasible} \}$
(totalized to `0` via `sInf ∅ = 0` when `L` is infeasible). -/
@[expose] noncomputable def optVal (L : SparseCoveringLP) : ℝ :=
  sInf L.feasibleObjectives

/-- Definitional unfolding of `optVal`. -/
lemma optVal_def (L : SparseCoveringLP) : L.optVal = sInf L.feasibleObjectives :=
  rfl

/-! ### 2. Assembled Matrix Properties -/

private lemma entry_val_pos (L : SparseCoveringLP) (k : Fin L.entries.length) :
    0 < L.entries[k].val :=
  (L.entries_valid L.entries[k] (List.getElem_mem k.isLt)).2.2

private lemma entry_row_lt (L : SparseCoveringLP) (k : Fin L.entries.length) :
    L.entries[k].row < L.m :=
  (L.entries_valid L.entries[k] (List.getElem_mem k.isLt)).1

private lemma entry_col_lt (L : SparseCoveringLP) (k : Fin L.entries.length) :
    L.entries[k].col < L.n :=
  (L.entries_valid L.entries[k] (List.getElem_mem k.isLt)).2.1

/-- Every entry of the assembled matrix $A(L)$ is nonnegative. -/
theorem assembledMatrix_nonneg (L : SparseCoveringLP) (i : Fin L.m) (j : Fin L.n) :
    0 ≤ L.assembledMatrix i j := by
  rw [assembledMatrix_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact le_of_lt (L.entry_val_pos k)
  · exact le_rfl

/-- When index pairs `(e.row, e.col)` in `L.entries` are pairwise distinct, `L.assembledMatrix i j`
equals `L.entries[k].val` at any matching index `k`. -/
theorem assembledMatrix_eq_of_distinct (L : SparseCoveringLP)
    (hdist : ∀ k₁ k₂ : Fin L.entries.length,
      (L.entries[k₁].row, L.entries[k₁].col) = (L.entries[k₂].row, L.entries[k₂].col) → k₁ = k₂)
    (k : Fin L.entries.length) (i : Fin L.m) (j : Fin L.n)
    (hk : L.entries[k].row = i.1 ∧ L.entries[k].col = j.1) :
    L.assembledMatrix i j = L.entries[k].val := by
  rw [assembledMatrix_def]
  have hsum : (∑ k' : Fin L.entries.length,
      if L.entries[k'].row = i.1 ∧ L.entries[k'].col = j.1 then L.entries[k'].val else 0) =
      if L.entries[k].row = i.1 ∧ L.entries[k].col = j.1 then L.entries[k].val else 0 := by
    refine Finset.sum_eq_single k ?_ (fun h ↦ False.elim (h (Finset.mem_univ k)))
    intro k' _ hne
    split_ifs with h
    · exfalso
      apply hne
      apply hdist
      ext
      · exact h.1.trans hk.1.symm
      · exact h.2.trans hk.2.symm
    · rfl
  have hite : (if L.entries[k].row = i.1 ∧ L.entries[k].col = j.1 then L.entries[k].val else 0) =
      L.entries[k].val := by
    rw [ite_eq_left_iff]
    intro hno
    exact False.elim (hno hk)
  exact hsum.trans hite

/-- When no entry in `L.entries` has `(row, col) = (i, j)`, `L.assembledMatrix i j = 0`. -/
theorem assembledMatrix_eq_zero_of_forall_ne (L : SparseCoveringLP) (i : Fin L.m) (j : Fin L.n)
    (hne : ∀ k : Fin L.entries.length, ¬ (L.entries[k].row = i.1 ∧ L.entries[k].col = j.1)) :
    L.assembledMatrix i j = 0 := by
  rw [assembledMatrix_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne k h)

/-- `L.assembledMatrix i j > 0` if and only if some sparse entry in `L.entries` lies at `(i, j)`. -/
theorem assembledMatrix_pos_iff (L : SparseCoveringLP) (i : Fin L.m) (j : Fin L.n) :
    0 < L.assembledMatrix i j ↔ ∃ e ∈ L.entries, e.row = i.1 ∧ e.col = j.1 := by
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hzero : L.assembledMatrix i j = 0 := by
      refine L.assembledMatrix_eq_zero_of_forall_ne i j fun k hk ↦ ?_
      exact hno L.entries[k] (List.getElem_mem k.isLt) hk.1 hk.2
    linarith
  · rintro ⟨e, he, hr, hc⟩
    obtain ⟨k, hklt, rfl⟩ := List.mem_iff_getElem.mp he
    let kf : Fin L.entries.length := ⟨k, hklt⟩
    have hterm : L.entries[kf].val ≤ L.assembledMatrix i j := by
      rw [assembledMatrix_def]
      have hnonneg : ∀ k' ∈ (Finset.univ : Finset (Fin L.entries.length)),
          0 ≤ (if L.entries[k'].row = i.1 ∧ L.entries[k'].col = j.1
            then L.entries[k'].val else 0) :=
        fun k' _ ↦ by
          split_ifs
          · exact le_of_lt (L.entry_val_pos k')
          · exact le_rfl
      have hle := Finset.single_le_sum hnonneg (Finset.mem_univ kf)
      simpa [kf, hr, hc] using hle
    exact lt_of_lt_of_le (L.entry_val_pos kf) hterm

/-- Row `i` of `L.assembledMatrix` has a strictly positive entry if and only if `L.entries`
contains an entry with `row = i`. -/
theorem exists_assembledMatrix_pos_iff (L : SparseCoveringLP) (i : Fin L.m) :
    (∃ j : Fin L.n, 0 < L.assembledMatrix i j) ↔ ∃ e ∈ L.entries, e.row = i.1 := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨e, he, hr, _⟩ := (L.assembledMatrix_pos_iff i j).mp hj
    exact ⟨e, he, hr⟩
  · rintro ⟨e, he, hr⟩
    have hc : e.col < L.n := (L.entries_valid e he).2.1
    refine ⟨⟨e.col, hc⟩, (L.assembledMatrix_pos_iff i ⟨e.col, hc⟩).mpr ?_⟩
    exact ⟨e, he, hr, rfl⟩

/-! ### 3. Feasibility Characterization, Optimal Value, Attainment, and Single-Row Case -/

/-- Exact feasibility characterization: `L` admits a primal feasible vector if and only if `L`
satisfies the row-support condition. -/
theorem exists_isPrimalFeasible_iff (L : SparseCoveringLP) :
    (∃ x : Fin L.n → ℝ, L.IsPrimalFeasible x) ↔ L.HasRowSupport := by
  constructor
  · rintro ⟨x, hx0, hxcov⟩ i hbi
    by_contra hno
    have hzero : ∀ j : Fin L.n, L.assembledMatrix i j = 0 := by
      intro j
      by_contra hne
      have hpos : 0 < L.assembledMatrix i j :=
        lt_of_le_of_ne (L.assembledMatrix_nonneg i j) (Ne.symm hne)
      have hex := (L.exists_assembledMatrix_pos_iff i).mp ⟨j, hpos⟩
      exact hno hex
    have hsum : (∑ j : Fin L.n, L.assembledMatrix i j * x j) = 0 := by
      simp [hzero]
    linarith [hxcov i]
  · intro hsupp
    let hneM : (Finset.univ : Finset (Fin L.m)).Nonempty := ⟨⟨0, L.m_pos⟩, Finset.mem_univ _⟩
    let x : Fin L.n → ℝ := fun j ↦
      Finset.univ.sup' hneM fun i : Fin L.m ↦
        if 0 < L.assembledMatrix i j then L.b i / L.assembledMatrix i j else 0
    have hx_nonneg : ∀ j : Fin L.n, 0 ≤ x j := by
      intro j
      have hterm : (if 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j then
          L.b ⟨0, L.m_pos⟩ / L.assembledMatrix ⟨0, L.m_pos⟩ j else 0) ≤ x j :=
        Finset.le_sup' (f := fun i : Fin L.m ↦
          if 0 < L.assembledMatrix i j then L.b i / L.assembledMatrix i j else 0)
          (Finset.mem_univ ⟨0, L.m_pos⟩)
      have h0 : 0 ≤ if 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j then
          L.b ⟨0, L.m_pos⟩ / L.assembledMatrix ⟨0, L.m_pos⟩ j else 0 := by
        split_ifs with hpos
        · exact div_nonneg (L.b_nonneg _) (le_of_lt hpos)
        · exact le_rfl
      exact le_trans h0 hterm
    refine ⟨x, hx_nonneg, ?_⟩
    intro i
    rcases eq_or_lt_of_le (L.b_nonneg i) with hbi0 | hbiPos
    · rw [← hbi0]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (L.assembledMatrix_nonneg i j) (hx_nonneg j)
    · obtain ⟨j₀, hj₀⟩ := (L.exists_assembledMatrix_pos_iff i).mpr (hsupp i hbiPos)
      have hle_xj₀ : L.b i / L.assembledMatrix i j₀ ≤ x j₀ := by
        have := Finset.le_sup' (f := fun i' : Fin L.m ↦
          if 0 < L.assembledMatrix i' j₀ then L.b i' / L.assembledMatrix i' j₀ else 0)
          (Finset.mem_univ i)
        simpa [hj₀] using this
      have hterm : L.b i ≤ L.assembledMatrix i j₀ * x j₀ := by
        calc
          L.b i = L.assembledMatrix i j₀ * (L.b i / L.assembledMatrix i j₀) := by
            field_simp [ne_of_gt hj₀]
          _ ≤ L.assembledMatrix i j₀ * x j₀ :=
            mul_le_mul_of_nonneg_left hle_xj₀ (le_of_lt hj₀)
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin L.n)),
          0 ≤ L.assembledMatrix i j * x j :=
        fun j _ ↦ mul_nonneg (L.assembledMatrix_nonneg i j) (hx_nonneg j)
      exact le_trans hterm (Finset.single_le_sum hnonneg (Finset.mem_univ j₀))

/-- Objective values of primal feasible vectors are nonnegative. -/
theorem objective_nonneg_of_isPrimalFeasible (L : SparseCoveringLP) {x : Fin L.n → ℝ}
    (hx : L.IsPrimalFeasible x) : 0 ≤ L.objective x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (le_of_lt (L.c_pos j)) (hx.1 j)

/-- Whenever `L` satisfies the row-support condition, `L.feasibleObjectives` is nonempty. -/
theorem nonempty_feasibleObjectives (L : SparseCoveringLP) (h : L.HasRowSupport) :
    L.feasibleObjectives.Nonempty := by
  obtain ⟨x, hx⟩ := L.exists_isPrimalFeasible_iff.mpr h
  exact ⟨L.objective x, x, hx, rfl⟩

/-- `L.feasibleObjectives` is always bounded below by `0`. -/
theorem bddBelow_feasibleObjectives (L : SparseCoveringLP) : BddBelow L.feasibleObjectives :=
  ⟨0, by rintro v ⟨x, hx, rfl⟩; exact L.objective_nonneg_of_isPrimalFeasible hx⟩

/-- `L.optVal` is always nonnegative. -/
theorem optVal_nonneg (L : SparseCoveringLP) : 0 ≤ L.optVal := by
  by_cases hne : L.feasibleObjectives.Nonempty
  · exact le_csInf hne (by rintro v ⟨x, hx, rfl⟩; exact L.objective_nonneg_of_isPrimalFeasible hx)
  · simp [optVal, Set.not_nonempty_iff_eq_empty.mp hne]

/-- Every primal feasible vector has objective at least `L.optVal`. -/
theorem optVal_le_objective (L : SparseCoveringLP) {x : Fin L.n → ℝ} (hx : L.IsPrimalFeasible x) :
    L.optVal ≤ L.objective x :=
  csInf_le L.bddBelow_feasibleObjectives ⟨x, hx, rfl⟩

private lemma continuous_sum_univ {α β : Type*} [TopologicalSpace α] [Fintype β]
    (f : β → α → ℝ) (hf : ∀ b, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b : β, f b x) := by
  classical
  have hsum : ∀ s : Finset β, Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
    intro s
    refine Finset.induction_on s continuous_const ?_
    intro b s' hb hs'
    simp only [Finset.sum_insert hb]
    exact (hf b).add hs'
  exact hsum Finset.univ

/-- **Attainment of the optimal value**: whenever `L` satisfies the row-support condition, there
exists a primal feasible vector `xStar` attaining `L.objective xStar = L.optVal`. -/
theorem exists_isPrimalFeasible_objective_eq_optVal (L : SparseCoveringLP)
    (h : L.HasRowSupport) :
    ∃ xStar : Fin L.n → ℝ, L.IsPrimalFeasible xStar ∧ L.objective xStar = L.optVal := by
  obtain ⟨x₀, hx₀⟩ := L.exists_isPrimalFeasible_iff.mpr h
  let M : ℝ := L.objective x₀
  let K : Set (Fin L.n → ℝ) :=
    {x | (∀ j : Fin L.n, 0 ≤ x j ∧ x j ≤ M / L.c j) ∧
      ∀ i : Fin L.m, L.b i ≤ ∑ j : Fin L.n, L.assembledMatrix i j * x j}
  have hmem_box : ∀ {x : Fin L.n → ℝ}, L.IsPrimalFeasible x → L.objective x ≤ M → x ∈ K := by
    intro x hx hle
    refine ⟨fun j ↦ ⟨hx.1 j, ?_⟩, hx.2⟩
    have hterm : L.c j * x j ≤ L.objective x :=
      Finset.single_le_sum (fun j' _ ↦ mul_nonneg (le_of_lt (L.c_pos j')) (hx.1 j'))
        (Finset.mem_univ j)
    have hcj : 0 < L.c j := L.c_pos j
    exact (le_div_iff₀ hcj).mpr (by linarith)
  have hx₀K : x₀ ∈ K := hmem_box hx₀ le_rfl
  have hbox_compact : IsCompact (Set.pi Set.univ fun j : Fin L.n ↦ Set.Icc (0 : ℝ) (M / L.c j)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {x : Fin L.n → ℝ | ∀ j : Fin L.n, 0 ≤ x j ∧ x j ≤ M / L.c j} := by
      have : {x : Fin L.n → ℝ | ∀ j : Fin L.n, 0 ≤ x j ∧ x j ≤ M / L.c j} =
          ⋂ j : Fin L.n, (fun x : Fin L.n → ℝ ↦ x j) ⁻¹' Set.Icc 0 (M / L.c j) := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (continuous_apply j)
    have h2 : IsClosed {x : Fin L.n → ℝ |
        ∀ i : Fin L.m, L.b i ≤ ∑ j : Fin L.n, L.assembledMatrix i j * x j} := by
      have : {x : Fin L.n → ℝ |
            ∀ i : Fin L.m, L.b i ≤ ∑ j : Fin L.n, L.assembledMatrix i j * x j} =
          ⋂ i : Fin L.m, (fun x : Fin L.n → ℝ ↦ ∑ j : Fin L.n, L.assembledMatrix i j * x j) ⁻¹'
            Set.Ici (L.b i) := by
        ext x; simp
      rw [this]
      refine isClosed_iInter fun i ↦ isClosed_Ici.preimage ?_
      exact continuous_sum_univ
        (fun (j : Fin L.n) (x : Fin L.n → ℝ) ↦ L.assembledMatrix i j * x j)
        fun j ↦ continuous_const.mul (continuous_apply j)
    exact h1.inter h2
  have hK_sub : K ⊆ Set.pi Set.univ fun j : Fin L.n ↦ Set.Icc (0 : ℝ) (M / L.c j) := by
    intro x hx j _
    exact hx.1 j
  have hK_compact : IsCompact K := hbox_compact.of_isClosed_subset hK_closed hK_sub
  have hobj_cont : ContinuousOn L.objective K := by
    refine Continuous.continuousOn ?_
    exact continuous_sum_univ
      (fun (j : Fin L.n) (x : Fin L.n → ℝ) ↦ L.c j * x j)
      fun j ↦ continuous_const.mul (continuous_apply j)
  obtain ⟨xStar, hxStarK, hxStarMin⟩ := hK_compact.exists_isMinOn ⟨x₀, hx₀K⟩ hobj_cont
  have hxStarFeas : L.IsPrimalFeasible xStar := ⟨fun j ↦ (hxStarK.1 j).1, hxStarK.2⟩
  refine ⟨xStar, hxStarFeas, ?_⟩
  apply le_antisymm
  · refine le_csInf (L.nonempty_feasibleObjectives h) ?_
    rintro v ⟨x, hx, rfl⟩
    by_cases hle : L.objective x ≤ M
    · exact hxStarMin (hmem_box hx hle)
    · have h1 : L.objective xStar ≤ L.objective x₀ := hxStarMin hx₀K
      linarith
  · exact L.optVal_le_objective hxStarFeas

/-- When `b = 0`, `L` satisfies the row-support condition vacuously. -/
theorem hasRowSupport_of_b_eq_zero (L : SparseCoveringLP) (hb : ∀ i : Fin L.m, L.b i = 0) :
    L.HasRowSupport := fun i hi ↦ by linarith [hb i]

/-- When `b = 0`, the zero vector `0` is primal feasible for `L`. -/
theorem isPrimalFeasible_zero_of_b_eq_zero (L : SparseCoveringLP)
    (hb : ∀ i : Fin L.m, L.b i = 0) : L.IsPrimalFeasible 0 :=
  ⟨fun _ ↦ le_rfl, fun i ↦ by simp [hb i]⟩

/-- When `b = 0`, `L.optVal = 0`. -/
theorem optVal_eq_zero_of_b_eq_zero (L : SparseCoveringLP) (hb : ∀ i : Fin L.m, L.b i = 0) :
    L.optVal = 0 := by
  apply le_antisymm _ L.optVal_nonneg
  have h0 := L.optVal_le_objective (L.isPrimalFeasible_zero_of_b_eq_zero hb)
  simpa [objective] using h0

/-- For a single-row instance `m = 1` with `b₀ > 0`, row support holds if and only if at least
one column has `A(L)_{0, j} > 0`. -/
theorem singleRow_hasRowSupport_iff (L : SparseCoveringLP) (hm1 : L.m = 1)
    (hb0 : 0 < L.b ⟨0, L.m_pos⟩) :
    L.HasRowSupport ↔ ∃ j : Fin L.n, 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j := by
  rw [hasRowSupport_iff, L.exists_assembledMatrix_pos_iff ⟨0, L.m_pos⟩]
  constructor
  · intro h
    exact h ⟨0, L.m_pos⟩ hb0
  · rintro ⟨e, he, hr⟩ i _
    have hi0 : i = ⟨0, L.m_pos⟩ := Fin.ext (by omega)
    exact ⟨e, he, hi0 ▸ hr⟩

/-- **Single-row attainment**: when `m = 1`, `b₀ > 0`, and `jStar` minimizes `b₀ * c j / A_{0, j}`
over all columns with `A_{0, j} > 0`, the single-coordinate vector
`Pi.single jStar (b₀ / A_{0, jStar})` is primal feasible and attains `L.optVal`. -/
theorem singleRow_attainment (L : SparseCoveringLP) (hm1 : L.m = 1)
    (hb0 : 0 < L.b ⟨0, L.m_pos⟩) (jStar : Fin L.n)
    (hpos : 0 < L.assembledMatrix ⟨0, L.m_pos⟩ jStar)
    (hmin : ∀ j : Fin L.n, 0 < L.assembledMatrix ⟨0, L.m_pos⟩ j →
      L.b ⟨0, L.m_pos⟩ * L.c jStar / L.assembledMatrix ⟨0, L.m_pos⟩ jStar ≤
        L.b ⟨0, L.m_pos⟩ * L.c j / L.assembledMatrix ⟨0, L.m_pos⟩ j) :
    let xStar : Fin L.n → ℝ :=
      Pi.single jStar (L.b ⟨0, L.m_pos⟩ / L.assembledMatrix ⟨0, L.m_pos⟩ jStar)
    L.IsPrimalFeasible xStar ∧
      L.objective xStar = L.optVal ∧
      L.optVal = L.b ⟨0, L.m_pos⟩ * L.c jStar / L.assembledMatrix ⟨0, L.m_pos⟩ jStar := by
  dsimp only
  let i0 : Fin L.m := ⟨0, L.m_pos⟩
  let xStar : Fin L.n → ℝ := Pi.single jStar (L.b i0 / L.assembledMatrix i0 jStar)
  have hxStar_nonneg : ∀ j, 0 ≤ xStar j := by
    intro j
    by_cases hj : j = jStar
    · subst hj
      simp only [xStar, Pi.single_eq_same]
      exact div_nonneg (le_of_lt hb0) (le_of_lt hpos)
    · simp [xStar, hj]
  have hcov : ∀ i : Fin L.m, L.b i ≤ ∑ j : Fin L.n, L.assembledMatrix i j * xStar j := by
    intro i
    have hi : i = i0 := Fin.ext (by omega)
    subst hi
    have hsum : (∑ j : Fin L.n, L.assembledMatrix i0 j * xStar j) = L.b i0 := by
      rw [Finset.sum_eq_single jStar]
      · simp only [xStar, Pi.single_eq_same]
        exact mul_div_cancel₀ _ (ne_of_gt hpos)
      · intro j _ hj; simp [xStar, hj]
      · intro h; exact False.elim (h (Finset.mem_univ jStar))
    linarith
  have hfeas : L.IsPrimalFeasible xStar := ⟨hxStar_nonneg, hcov⟩
  have hobj_eq : L.objective xStar = L.b i0 * L.c jStar / L.assembledMatrix i0 jStar := by
    rw [objective_def, Finset.sum_eq_single jStar]
    · simp only [xStar, Pi.single_eq_same]; ring
    · intro j _ hj; simp [xStar, hj]
    · intro h; exact False.elim (h (Finset.mem_univ jStar))
  have hopt_le : L.optVal ≤ L.objective xStar := L.optVal_le_objective hfeas
  have hle_opt : L.objective xStar ≤ L.optVal := by
    refine le_csInf ⟨L.objective xStar, xStar, hfeas, rfl⟩ ?_
    rintro v ⟨x, hx, rfl⟩
    have hbx : L.b i0 ≤ ∑ j : Fin L.n, L.assembledMatrix i0 j * x j := hx.2 i0
    have hmul : (L.b i0 * L.c jStar / L.assembledMatrix i0 jStar) * L.b i0 ≤
        ∑ j : Fin L.n, (L.b i0 * L.c jStar / L.assembledMatrix i0 jStar) *
          (L.assembledMatrix i0 j * x j) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left hbx ?_
      exact div_nonneg (mul_nonneg (le_of_lt hb0) (le_of_lt (L.c_pos jStar))) (le_of_lt hpos)
    have hterm : ∀ j : Fin L.n,
        (L.b i0 * L.c jStar / L.assembledMatrix i0 jStar) * (L.assembledMatrix i0 j * x j) ≤
          L.b i0 * (L.c j * x j) := by
      intro j
      rcases eq_or_lt_of_le (L.assembledMatrix_nonneg i0 j) with hA0 | hApos
      · rw [← hA0, zero_mul, mul_zero]
        exact mul_nonneg (le_of_lt hb0) (mul_nonneg (le_of_lt (L.c_pos j)) (hx.1 j))
      · have hratio := hmin j hApos
        have hstep : (L.b i0 * L.c jStar / L.assembledMatrix i0 jStar) * L.assembledMatrix i0 j ≤
            L.b i0 * L.c j :=
          (le_div_iff₀ hApos).mp hratio
        have h1 : (L.b i0 * L.c jStar / L.assembledMatrix i0 jStar) *
            (L.assembledMatrix i0 j * x j) =
            ((L.b i0 * L.c jStar / L.assembledMatrix i0 jStar) * L.assembledMatrix i0 j) * x j := by
          ring
        rw [h1]
        have h2 : L.b i0 * (L.c j * x j) = (L.b i0 * L.c j) * x j := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right hstep (hx.1 j)
    have hsum_le :
        (∑ j : Fin L.n, (L.b i0 * L.c jStar / L.assembledMatrix i0 jStar) *
            (L.assembledMatrix i0 j * x j)) ≤
          L.b i0 * L.objective x := by
      rw [objective_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hterm j
    have hcombined : L.b i0 * L.objective xStar ≤ L.b i0 * L.objective x := by
      calc
        L.b i0 * L.objective xStar =
            (L.b i0 * L.c jStar / L.assembledMatrix i0 jStar) * L.b i0 := by
          rw [hobj_eq]; ring
        _ ≤ ∑ j : Fin L.n, (L.b i0 * L.c jStar / L.assembledMatrix i0 jStar) *
            (L.assembledMatrix i0 j * x j) := hmul
        _ ≤ L.b i0 * L.objective x := hsum_le
    exact le_of_mul_le_mul_left hcombined hb0
  have hopt_eq : L.optVal = L.objective xStar := le_antisymm hopt_le hle_opt
  exact ⟨hfeas, hopt_eq.symm, by rw [hopt_eq, hobj_eq]⟩

end SparseCoveringLP

/-! ### 4. Non-Degenerate $2 \times 2$ Witness -/

/-- Non-degenerate $2 \times 2$ sparse covering instance with $A = \begin{pmatrix} 2 & 1 \\ 1 & 2
\end{pmatrix}$, $b = (2, 2)$, and $c = (3, 3)$. -/
@[expose] def twoByTwoCoveringLP : SparseCoveringLP where
  m := 2
  n := 2
  entries := [⟨0, 0, 2⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 2⟩]
  b := fun _ ↦ 2
  c := fun _ ↦ 3
  hm := by omega
  hn := by omega
  entries_valid := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> norm_num
  b_nonneg := fun _ ↦ by norm_num
  c_pos := fun _ ↦ by norm_num

/-- `twoByTwoCoveringLP` satisfies the row-support condition, attains primal feasibility at
`(2 / 3, 2 / 3)`, and has exact optimal value `optVal = 4`. -/
theorem twoByTwoCoveringLP_optVal :
    twoByTwoCoveringLP.HasRowSupport ∧
      twoByTwoCoveringLP.IsPrimalFeasible (fun _ ↦ 2 / 3) ∧
      twoByTwoCoveringLP.objective (fun _ ↦ 2 / 3) = 4 ∧
      twoByTwoCoveringLP.optVal = 4 := by
  let i0 : Fin twoByTwoCoveringLP.m := ⟨0, by decide⟩
  let i1 : Fin twoByTwoCoveringLP.m := ⟨1, by decide⟩
  let j0 : Fin twoByTwoCoveringLP.n := ⟨0, by decide⟩
  let j1 : Fin twoByTwoCoveringLP.n := ⟨1, by decide⟩
  have hsupp : twoByTwoCoveringLP.HasRowSupport := by
    intro i _
    fin_cases i
    · exact ⟨⟨0, 0, 2⟩, by simp [twoByTwoCoveringLP], rfl⟩
    · exact ⟨⟨1, 0, 1⟩, by simp [twoByTwoCoveringLP], rfl⟩
  have hmat00 : twoByTwoCoveringLP.assembledMatrix i0 j0 = 2 := by
    rw [SparseCoveringLP.assembledMatrix_def]
    change (∑ k : Fin 4, if twoByTwoCoveringLP.entries[k.1].row = 0 ∧
        twoByTwoCoveringLP.entries[k.1].col = 0 then twoByTwoCoveringLP.entries[k.1].val else 0) = 2
    rw [Fin.sum_univ_four]
    norm_num [twoByTwoCoveringLP]
  have hmat01 : twoByTwoCoveringLP.assembledMatrix i0 j1 = 1 := by
    rw [SparseCoveringLP.assembledMatrix_def]
    change (∑ k : Fin 4, if twoByTwoCoveringLP.entries[k.1].row = 0 ∧
        twoByTwoCoveringLP.entries[k.1].col = 1 then twoByTwoCoveringLP.entries[k.1].val else 0) = 1
    rw [Fin.sum_univ_four]
    norm_num [twoByTwoCoveringLP]
  have hmat10 : twoByTwoCoveringLP.assembledMatrix i1 j0 = 1 := by
    rw [SparseCoveringLP.assembledMatrix_def]
    change (∑ k : Fin 4, if twoByTwoCoveringLP.entries[k.1].row = 1 ∧
        twoByTwoCoveringLP.entries[k.1].col = 0 then twoByTwoCoveringLP.entries[k.1].val else 0) = 1
    rw [Fin.sum_univ_four]
    norm_num [twoByTwoCoveringLP]
  have hmat11 : twoByTwoCoveringLP.assembledMatrix i1 j1 = 2 := by
    rw [SparseCoveringLP.assembledMatrix_def]
    change (∑ k : Fin 4, if twoByTwoCoveringLP.entries[k.1].row = 1 ∧
        twoByTwoCoveringLP.entries[k.1].col = 1 then twoByTwoCoveringLP.entries[k.1].val else 0) = 2
    rw [Fin.sum_univ_four]
    norm_num [twoByTwoCoveringLP]
  have hsum_row : ∀ (i : Fin twoByTwoCoveringLP.m) (x : Fin twoByTwoCoveringLP.n → ℝ),
      (∑ j : Fin twoByTwoCoveringLP.n, twoByTwoCoveringLP.assembledMatrix i j * x j) =
        twoByTwoCoveringLP.assembledMatrix i j0 * x j0 +
          twoByTwoCoveringLP.assembledMatrix i j1 * x j1 := by
    intro i x
    change (∑ j : Fin 2, twoByTwoCoveringLP.assembledMatrix i j * x j) =
      twoByTwoCoveringLP.assembledMatrix i j0 * x j0 +
        twoByTwoCoveringLP.assembledMatrix i j1 * x j1
    exact Fin.sum_univ_two (M := ℝ)
      (f := fun j : Fin 2 ↦ twoByTwoCoveringLP.assembledMatrix i j * x j)
  have hsum_obj : ∀ x : Fin twoByTwoCoveringLP.n → ℝ,
      twoByTwoCoveringLP.objective x = 3 * x j0 + 3 * x j1 := by
    intro x
    rw [SparseCoveringLP.objective_def]
    change (∑ j : Fin 2, (3 : ℝ) * x j) = 3 * x j0 + 3 * x j1
    exact Fin.sum_univ_two (M := ℝ) (f := fun j : Fin 2 ↦ (3 : ℝ) * x j)
  have hfeas : twoByTwoCoveringLP.IsPrimalFeasible (fun _ ↦ 2 / 3) := by
    refine ⟨fun _ ↦ by norm_num, fun i ↦ ?_⟩
    rw [hsum_row i]
    fin_cases i
    · change (2 : ℝ) ≤ twoByTwoCoveringLP.assembledMatrix i0 j0 * (2 / 3) +
          twoByTwoCoveringLP.assembledMatrix i0 j1 * (2 / 3)
      rw [hmat00, hmat01]; norm_num
    · change (2 : ℝ) ≤ twoByTwoCoveringLP.assembledMatrix i1 j0 * (2 / 3) +
          twoByTwoCoveringLP.assembledMatrix i1 j1 * (2 / 3)
      rw [hmat10, hmat11]; norm_num
  have hobj : twoByTwoCoveringLP.objective (fun _ ↦ 2 / 3) = 4 := by
    rw [hsum_obj]; norm_num
  have hopt : twoByTwoCoveringLP.optVal = 4 := by
    apply le_antisymm
    · rw [← hobj]; exact twoByTwoCoveringLP.optVal_le_objective hfeas
    · refine le_csInf ⟨4, fun _ ↦ 2 / 3, hfeas, hobj⟩ ?_
      rintro v ⟨x, hx, rfl⟩
      have h0 : 2 ≤ 2 * x j0 + 1 * x j1 := by
        have hx0 := hx.2 i0
        rw [hsum_row i0 x, hmat00, hmat01] at hx0
        exact hx0
      have h1 : 2 ≤ 1 * x j0 + 2 * x j1 := by
        have hx1 := hx.2 i1
        rw [hsum_row i1 x, hmat10, hmat11] at hx1
        exact hx1
      rw [hsum_obj x]
      linarith
  exact ⟨hsupp, hfeas, hobj, hopt⟩

/-! ### 5. Canonical Two-Bank Real-RAM Memory Encoding and Output Decoding -/

/-- Canonical integer input memory bank for a sparse covering LP `L`, storing `m`, `n`, `N` at
`0, 1, 2` and `(e_k.row, e_k.col)` at `16 + 2k, 16 + 2k + 1`. -/
@[expose] def encI (L : SparseCoveringLP) (a : ℕ) : ℤ :=
  if a = 0 then (L.m : ℤ)
  else if a = 1 then (L.n : ℤ)
  else if a = 2 then (L.entries.length : ℤ)
  else if h : 16 ≤ a ∧ (a - 16) / 2 < L.entries.length then
    if a % 2 = 0 then (L.entries[(a - 16) / 2].row : ℤ)
    else (L.entries[(a - 16) / 2].col : ℤ)
  else 0

/-- Canonical real input memory bank for `(L, eps)`, storing `eps` at `0`, `b` at `[16, 16 + m)`,
`c` at `[16 + m, 16 + m + n)`, and `e_k.val` at `[16 + m + n, 16 + m + n + N)`. -/
@[expose] noncomputable def encR (L : SparseCoveringLP) (eps : ℝ) (a : ℕ) : ℝ :=
  if a = 0 then eps
  else if h1 : 16 ≤ a ∧ a - 16 < L.m then
    L.b ⟨a - 16, h1.2⟩
  else if h2 : 16 + L.m ≤ a ∧ a - (16 + L.m) < L.n then
    L.c ⟨a - (16 + L.m), h2.2⟩
  else if h3 : 16 + L.m + L.n ≤ a ∧ a - (16 + L.m + L.n) < L.entries.length then
    L.entries[a - (16 + L.m + L.n)].val
  else 0

/-- Feasibility flag decoded from a halting Real-RAM state (`s.imem 0`). -/
@[expose] def feasibleFlag (s : State) : ℤ :=
  s.imem 0

/-- Definitional unfolding of `feasibleFlag`. -/
lemma feasibleFlag_def (s : State) : feasibleFlag s = s.imem 0 := rfl

/-- Primal solution vector decoded from `s.rmem 0 .. s.rmem (n - 1)`. -/
@[expose] def decodePrimal (L : SparseCoveringLP) (s : State) : Fin L.n → ℝ :=
  fun j ↦ s.rmem j.1

/-- Coordinate evaluation of `decodePrimal`. -/
lemma decodePrimal_apply (L : SparseCoveringLP) (s : State) (j : Fin L.n) :
    decodePrimal L s j = s.rmem j.1 := rfl

@[simp] lemma encI_zero (L : SparseCoveringLP) : encI L 0 = (L.m : ℤ) := by simp [encI]

@[simp] lemma encI_one (L : SparseCoveringLP) : encI L 1 = (L.n : ℤ) := by simp [encI]

@[simp] lemma encI_two (L : SparseCoveringLP) : encI L 2 = (L.entries.length : ℤ) := by simp [encI]

@[simp] lemma encI_entry_row (L : SparseCoveringLP) {k : ℕ} (hk : k < L.entries.length) :
    encI L (16 + 2 * k) = (L.entries[k].row : ℤ) := by
  rw [encI]
  split_ifs with h0 h1 h2 hcond hmod
  all_goals try omega
  have hdiv : (16 + 2 * k - 16) / 2 = k := by omega
  simp only [hdiv]

@[simp] lemma encI_entry_col (L : SparseCoveringLP) {k : ℕ} (hk : k < L.entries.length) :
    encI L (16 + 2 * k + 1) = (L.entries[k].col : ℤ) := by
  rw [encI, ite_eq_right_iff.mpr (fun _ ↦ by omega),
    ite_eq_right_iff.mpr (fun _ ↦ by omega),
    ite_eq_right_iff.mpr (fun _ ↦ by omega)]
  split_ifs with hcond hmod
  · exfalso; omega
  · have hel : L.entries[(16 + 2 * k + 1 - 16) / 2] = L.entries[k] := by congr 1; omega
    rw [hel]
  · exact False.elim (hcond (by omega))

@[simp] lemma encR_zero (L : SparseCoveringLP) (eps : ℝ) : encR L eps 0 = eps := by simp [encR]

@[simp] lemma encR_b (L : SparseCoveringLP) (eps : ℝ) (i : Fin L.m) :
    encR L eps (16 + i.1) = L.b i := by
  rw [encR]
  split_ifs with h0 h1
  all_goals try omega
  congr 1; exact Fin.ext (by dsimp; omega)

@[simp] lemma encR_c (L : SparseCoveringLP) (eps : ℝ) (j : Fin L.n) :
    encR L eps (16 + L.m + j.1) = L.c j := by
  rw [encR]
  split_ifs with h0 h1 h2
  all_goals try omega
  congr 1; exact Fin.ext (by dsimp; omega)

@[simp] lemma encR_val (L : SparseCoveringLP) (eps : ℝ) {k : ℕ} (hk : k < L.entries.length) :
    encR L eps (16 + L.m + L.n + k) = L.entries[k].val := by
  rw [encR]
  split_ifs with h0 h1 h2 h3
  all_goals try omega
  congr 2; omega

/-- The canonical Real-RAM encoding `(L, eps) ↦ (encR L eps, encI L)` is injective. -/
theorem enc_injective :
    Function.Injective (fun p : SparseCoveringLP × ℝ ↦ (encR p.1 p.2, encI p.1)) := by
  rintro ⟨L₁, eps₁⟩ ⟨L₂, eps₂⟩ h
  have hR : encR L₁ eps₁ = encR L₂ eps₂ := congrArg Prod.fst h
  have hI : encI L₁ = encI L₂ := congrArg Prod.snd h
  have heps : eps₁ = eps₂ := by
    have := congrFun hR 0
    simpa using this
  have hm : L₁.m = L₂.m := by
    have := congrFun hI 0
    simp only [encI_zero] at this
    exact Int.ofNat.inj this
  have hn : L₁.n = L₂.n := by
    have := congrFun hI 1
    simp only [encI_one] at this
    exact Int.ofNat.inj this
  have hN : L₁.entries.length = L₂.entries.length := by
    have := congrFun hI 2
    simp only [encI_two] at this
    exact Int.ofNat.inj this
  have hentries : L₁.entries = L₂.entries := by
    refine List.ext_getElem hN fun k hk₁ hk₂ ↦ ?_
    have hrow : L₁.entries[k].row = L₂.entries[k].row := by
      have := congrFun hI (16 + 2 * k)
      simpa [encI_entry_row L₁ hk₁, encI_entry_row L₂ hk₂] using this
    have hcol : L₁.entries[k].col = L₂.entries[k].col := by
      have := congrFun hI (16 + 2 * k + 1)
      simpa [encI_entry_col L₁ hk₁, encI_entry_col L₂ hk₂] using this
    have hval : L₁.entries[k].val = L₂.entries[k].val := by
      have := congrFun hR (16 + L₁.m + L₁.n + k)
      rw [encR_val L₁ eps₁ hk₁, hm, hn, encR_val L₂ eps₂ hk₂] at this
      exact this
    ext <;> assumption
  have hb_eq : ∀ i : Fin L₁.m, L₁.b i = L₂.b ⟨i.1, hm ▸ i.2⟩ := by
    intro i
    have := congrFun hR (16 + i.1)
    rw [encR_b L₁ eps₁ i, show i.1 = (⟨i.1, hm ▸ i.2⟩ : Fin L₂.m).1 from rfl,
      encR_b L₂ eps₂ ⟨i.1, hm ▸ i.2⟩] at this
    exact this
  have hc_eq : ∀ j : Fin L₁.n, L₁.c j = L₂.c ⟨j.1, hn ▸ j.2⟩ := by
    intro j
    have := congrFun hR (16 + L₁.m + j.1)
    rw [encR_c L₁ eps₁ j, hm, encR_c L₂ eps₂ ⟨j.1, hn ▸ j.2⟩] at this
    exact this
  have hL : L₁ = L₂ := by
    rcases L₁ with ⟨m₁, n₁, E₁, b₁, c₁, hm₁, hn₁, hv₁, hb₁, hc₁⟩
    rcases L₂ with ⟨m₂, n₂, E₂, b₂, c₂, hm₂, hn₂, hv₂, hb₂, hc₂⟩
    dsimp only at hm hn hentries
    subst hm hn hentries
    have hb : b₁ = b₂ := funext fun i ↦ hb_eq i
    have hc : c₁ = c₂ := funext fun j ↦ hc_eq j
    subst hb hc
    rfl
  exact Prod.ext hL heps

end PaperLib.Optimization.SparseCoveringSolver
