/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Cyclic-Shift and Adjacent-Transposition Generation of Symmetric Groups

This module develops the generating system of the symmetric group $\mathrm{Sym}(\mathrm{Fin}\,n)$
consisting of the unit cyclic shifts `PaperLib.Equiv.Perm.finLeftShift`,
`PaperLib.Equiv.Perm.finRightShift` and the initial adjacent transposition
`PaperLib.Equiv.Perm.finSwapZeroOne`, together with its undirected Cayley graph and its Schreier
coset graph on balanced binary strings of length $2m$. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Equiv.Perm.finLeftShift`, `PaperLib.Equiv.Perm.finRightShift`,
  `PaperLib.Equiv.Perm.finSwapZeroOne`: unit cyclic shifts $L_n, R_n$ on `Fin n` and the initial
  adjacent transposition $X_n = (0\; 1)$ (totalized as `1` for $n < 2$).
- `PaperLib.Equiv.Perm.cyclicShiftTranspositionGenSet`: the inverse-closed generating set
  $S_n = \{L_n, R_n, X_n\}$.
- `PaperLib.Equiv.Perm.BalancedBinaryString`, `PaperLib.Equiv.Perm.permActBalancedBinary`,
  `PaperLib.Equiv.Perm.balancedBinarySchreierGraph`, `PaperLib.Equiv.Perm.balancedBinaryBasepoint`,
  `PaperLib.Equiv.Perm.balancedBinaryGodsNumber`,
  `PaperLib.Equiv.Perm.balancedBinaryQuarterBlock`: balanced binary strings of length $2m$, the
  precomposition permutation action, the Schreier coset graph $\Sigma_m$, the sorted basepoint
  $0^m 1^m$, its eccentricity (God's number), and the quarter-block string.
- `PaperLib.Equiv.Perm.CyclicShiftTranspositionDiameterConjectureAt`,
  `PaperLib.Equiv.Perm.CyclicShiftTranspositionDiameterConjecture`,
  `PaperLib.Equiv.Perm.BalancedBinaryGodsNumberFormulaConjecture`,
  `PaperLib.Equiv.Perm.BalancedBinaryQuarterBlockConjecture`: canonical open diameter and
  eccentricity conjectures.

## Main results

- `PaperLib.Equiv.Perm.finLeftShift_pow_mul_finSwapZeroOne_mul_finRightShift_pow`,
  `PaperLib.Equiv.Perm.adjacent_swap_mem_closure_cyclicShiftTranspositionGenSet`,
  `PaperLib.Equiv.Perm.closure_cyclicShiftTranspositionGenSet`,
  `PaperLib.Equiv.Perm.connected_mulCayley_cyclicShiftTranspositionGenSet`: conjugation realization
  of all adjacent transpositions, full generation of $\mathrm{Perm}(\mathrm{Fin}\,n)$, and
  connectedness of the Cayley graph.
- `PaperLib.Equiv.Perm.diam_mulCayley_cyclicShiftTranspositionGenSet_zero`,
  `PaperLib.Equiv.Perm.diam_mulCayley_cyclicShiftTranspositionGenSet_one`,
  `PaperLib.Equiv.Perm.diam_mulCayley_cyclicShiftTranspositionGenSet_two`,
  `PaperLib.Equiv.Perm.diam_mulCayley_cyclicShiftTranspositionGenSet_three`: exact Cayley diameters
  for $0 \le n \le 3$, including the sporadic value $\mathrm{diam} = 2 < \binom{3}{2}$ at $n = 3$.
- `PaperLib.Equiv.Perm.connected_balancedBinarySchreierGraph`,
  `PaperLib.Equiv.Perm.dist_balancedBinaryBasepoint_le_godsNumber`,
  `PaperLib.Equiv.Perm.exists_dist_balancedBinaryBasepoint_eq_godsNumber`,
  `PaperLib.Equiv.Perm.balancedBinaryGodsNumber_zero`,
  `PaperLib.Equiv.Perm.balancedBinaryGodsNumber_one`,
  `PaperLib.Equiv.Perm.balancedBinaryGodsNumber_two`: connectedness and small-degree eccentricities
  of the balanced binary Schreier graph.
- `PaperLib.Equiv.Perm.cyclicShiftTranspositionDiameterConjectureAt_zero`,
  `PaperLib.Equiv.Perm.cyclicShiftTranspositionDiameterConjectureAt_one`,
  `PaperLib.Equiv.Perm.cyclicShiftTranspositionDiameterConjectureAt_two`,
  `PaperLib.Equiv.Perm.not_cyclicShiftTranspositionDiameterConjectureAt_three`: small-degree
  evaluations and $n \ge 4$ threshold sharpness.

## References

- V. M. Glushkov, "Completeness of a system of operations in digital computers",
  *Cybernetics* **4** (1972), no. 2, 1–5, doi:10.1007/bf01073731.
- P. Diaconis, *Group Representations in Probability and Statistics*, IMS Lecture Notes–Monograph
  Series 11, Institute of Mathematical Statistics, 1988, doi:10.1214/lnms/1215467407.
- P. Diaconis and L. Saloff-Coste, "Comparison techniques for random walk on finite groups",
  *The Annals of Probability* **21** (1993), no. 4, 2131–2156, doi:10.1214/aop/1176989013.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer, 1996, doi:10.1007/978-1-4612-0731-3.
- D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms*, 3rd ed.,
  Addison-Wesley, 1997, ISBN 0-201-89683-4.
- M. M. Glukhov and A. Yu. Zubov, "On lengths of symmetric and alternating groups in various
  generating systems", *Mathematical Matters of Cybernetics* **8** (1999), 5–32.
- OEIS Foundation Inc., *The On-Line Encyclopedia of Integer Sequences*, sequences A186783,
  A132297, and A267529.

## Tags

symmetric group, cyclic shift, adjacent transposition, Cayley graph, Schreier graph, diameter
-/

public section

open scoped Pointwise

namespace PaperLib.Equiv.Perm

section Generators

/-- Unit cyclic shift permutation on `Fin n` (sending `i` to `i + 1` modulo `n`, so that
precomposition shifts an `n`-tuple left by one position). -/
@[expose]
def finLeftShift (n : ℕ) : Equiv.Perm (Fin n) :=
  finRotate n

/-- Definitional expansion of `PaperLib.Equiv.Perm.finLeftShift`. -/
theorem finLeftShift_def (n : ℕ) : finLeftShift n = finRotate n := by
  unfold finLeftShift
  rfl

@[simp]
theorem finLeftShift_zero : finLeftShift 0 = 1 :=
  Subsingleton.elim _ _

@[simp]
theorem finLeftShift_one : finLeftShift 1 = 1 :=
  Subsingleton.elim _ _

@[simp, grind =]
theorem finLeftShift_apply {n : ℕ} [NeZero n] (i : Fin n) : finLeftShift n i = i + 1 :=
  finRotate_apply i

/-- Evaluation of `PaperLib.Equiv.Perm.finLeftShift` on `< n` in `Fin (n + 1)`. -/
theorem finLeftShift_of_lt {n k : ℕ} (h : k < n) :
    finLeftShift (n + 1) ⟨k, Nat.lt_succ_of_lt h⟩ = ⟨k + 1, Nat.succ_lt_succ h⟩ :=
  finRotate_of_lt h

/-- Evaluation of `PaperLib.Equiv.Perm.finLeftShift` at `Fin.last n`. -/
theorem finLeftShift_last (n : ℕ) : finLeftShift (n + 1) (Fin.last n) = 0 :=
  finRotate_last

/-- Inverse unit cyclic shift permutation on `Fin n` (sending `i` to `i - 1` modulo `n`, so that
precomposition shifts an `n`-tuple right by one position). -/
@[expose]
def finRightShift (n : ℕ) : Equiv.Perm (Fin n) :=
  (finRotate n)⁻¹

/-- Definitional expansion of `PaperLib.Equiv.Perm.finRightShift`. -/
theorem finRightShift_def (n : ℕ) : finRightShift n = (finRotate n)⁻¹ := by
  unfold finRightShift
  rfl

@[simp]
theorem finRightShift_zero : finRightShift 0 = 1 :=
  Subsingleton.elim _ _

@[simp]
theorem finRightShift_one : finRightShift 1 = 1 :=
  Subsingleton.elim _ _

@[simp, grind =]
theorem inv_finLeftShift (n : ℕ) : (finLeftShift n)⁻¹ = finRightShift n := by
  unfold finLeftShift finRightShift
  rfl

@[simp, grind =]
theorem inv_finRightShift (n : ℕ) : (finRightShift n)⁻¹ = finLeftShift n :=
  inv_inv (finRotate n)

@[simp]
theorem finLeftShift_mul_finRightShift (n : ℕ) : finLeftShift n * finRightShift n = 1 :=
  mul_inv_cancel (finRotate n)

@[simp]
theorem finRightShift_mul_finLeftShift (n : ℕ) : finRightShift n * finLeftShift n = 1 :=
  inv_mul_cancel (finRotate n)

@[simp, grind =]
theorem finRightShift_apply {n : ℕ} [NeZero n] (i : Fin n) : finRightShift n i = i - 1 :=
  finRotate_symm_apply i

/-- Initial adjacent transposition on `Fin n`, swapping `0` and `1` when `2 ≤ n` and acting as
the identity when `n < 2`. -/
@[expose]
def finSwapZeroOne (n : ℕ) : Equiv.Perm (Fin n) :=
  if h : 2 ≤ n then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else 1

/-- Definitional expansion of `PaperLib.Equiv.Perm.finSwapZeroOne`. -/
theorem finSwapZeroOne_def (n : ℕ) :
    finSwapZeroOne n =
      if h : 2 ≤ n then Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ else 1 := by
  unfold finSwapZeroOne
  rfl

/-- `PaperLib.Equiv.Perm.finSwapZeroOne` equals `1` when `n < 2`. -/
theorem finSwapZeroOne_of_lt_two {n : ℕ} (hn : n < 2) : finSwapZeroOne n = 1 := by
  unfold finSwapZeroOne
  simp [show ¬ 2 ≤ n by omega]

/-- `PaperLib.Equiv.Perm.finSwapZeroOne` equals `Equiv.swap ⟨0, _⟩ ⟨1, _⟩` when `2 ≤ n`. -/
theorem finSwapZeroOne_eq_swap {n : ℕ} (hn : 2 ≤ n) :
    finSwapZeroOne n = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  unfold finSwapZeroOne
  simp [hn]

@[simp]
theorem finSwapZeroOne_zero : finSwapZeroOne 0 = 1 :=
  Subsingleton.elim _ _

@[simp]
theorem finSwapZeroOne_one : finSwapZeroOne 1 = 1 :=
  Subsingleton.elim _ _

@[simp]
theorem finSwapZeroOne_mul_self (n : ℕ) : finSwapZeroOne n * finSwapZeroOne n = 1 := by
  by_cases hn : 2 ≤ n
  · rw [finSwapZeroOne_eq_swap hn]
    exact Equiv.swap_mul_self _ _
  · rw [finSwapZeroOne_of_lt_two (by omega), mul_one]

@[simp, grind =]
theorem inv_finSwapZeroOne (n : ℕ) : (finSwapZeroOne n)⁻¹ = finSwapZeroOne n :=
  inv_eq_iff_mul_eq_one.mpr (finSwapZeroOne_mul_self n)

@[simp]
theorem finSwapZeroOne_apply_zero {n : ℕ} (hn : 2 ≤ n) :
    finSwapZeroOne n ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  rw [finSwapZeroOne_eq_swap hn, Equiv.swap_apply_left]

@[simp]
theorem finSwapZeroOne_apply_one {n : ℕ} (hn : 2 ≤ n) :
    finSwapZeroOne n ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
  rw [finSwapZeroOne_eq_swap hn, Equiv.swap_apply_right]

@[simp]
theorem finSwapZeroOne_apply_of_two_le {n : ℕ} {i : Fin n} (hi : 2 ≤ i.1) :
    finSwapZeroOne n i = i := by
  have hn : 2 ≤ n := by omega
  rw [finSwapZeroOne_eq_swap hn]
  exact Equiv.swap_apply_of_ne_of_ne (by intro h; simp [Fin.ext_iff] at h; omega)
    (by intro h; simp [Fin.ext_iff] at h; omega)

/-- Symmetric three-element generating set `{L_n, R_n, X_n}` of `Equiv.Perm (Fin n)` formed by
both unit cyclic shifts and the initial adjacent transposition. -/
@[expose]
def cyclicShiftTranspositionGenSet (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {finLeftShift n, finRightShift n, finSwapZeroOne n}

/-- Definitional expansion of `PaperLib.Equiv.Perm.cyclicShiftTranspositionGenSet`. -/
theorem cyclicShiftTranspositionGenSet_def (n : ℕ) :
    cyclicShiftTranspositionGenSet n = {finLeftShift n, finRightShift n, finSwapZeroOne n} := by
  unfold cyclicShiftTranspositionGenSet
  rfl

@[simp, grind =]
theorem mem_cyclicShiftTranspositionGenSet {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ cyclicShiftTranspositionGenSet n ↔
      σ = finLeftShift n ∨ σ = finRightShift n ∨ σ = finSwapZeroOne n := by
  unfold cyclicShiftTranspositionGenSet
  rfl

/-- `finLeftShift n` belongs to `cyclicShiftTranspositionGenSet n`. -/
theorem finLeftShift_mem_cyclicShiftTranspositionGenSet (n : ℕ) :
    finLeftShift n ∈ cyclicShiftTranspositionGenSet n :=
  Or.inl rfl

/-- `finRightShift n` belongs to `cyclicShiftTranspositionGenSet n`. -/
theorem finRightShift_mem_cyclicShiftTranspositionGenSet (n : ℕ) :
    finRightShift n ∈ cyclicShiftTranspositionGenSet n :=
  Or.inr (Or.inl rfl)

/-- `finSwapZeroOne n` belongs to `cyclicShiftTranspositionGenSet n`. -/
theorem finSwapZeroOne_mem_cyclicShiftTranspositionGenSet (n : ℕ) :
    finSwapZeroOne n ∈ cyclicShiftTranspositionGenSet n :=
  Or.inr (Or.inr rfl)

@[simp]
theorem inv_cyclicShiftTranspositionGenSet (n : ℕ) :
    (cyclicShiftTranspositionGenSet n)⁻¹ = cyclicShiftTranspositionGenSet n := by
  ext σ
  simp only [Set.mem_inv, mem_cyclicShiftTranspositionGenSet, inv_eq_iff_eq_inv,
    inv_finLeftShift, inv_finRightShift, inv_finSwapZeroOne]
  tauto

/-- `cyclicShiftTranspositionGenSet n` is finite for every `n`. -/
theorem finite_cyclicShiftTranspositionGenSet (n : ℕ) :
    (cyclicShiftTranspositionGenSet n).Finite :=
  (Set.finite_singleton _).insert _ |>.insert _

end Generators

section GenerationAndConnectedness

/-- Iterating `finLeftShift n` `k` times shifts any index `j` with `j + k < n` to `j + k`. -/
theorem finLeftShift_pow_apply_of_add_lt {n j k : ℕ} (h : j + k < n) :
    ((finLeftShift n) ^ k) ⟨j, by omega⟩ = ⟨j + k, h⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    obtain _ | n' := n
    · omega
    · simpa [Nat.add_assoc] using finLeftShift_of_lt (n := n') (k := j + k) (by omega)

/-- Iterating `finRightShift n` `k` times shifts any index `j < n` with `k ≤ j` to `j - k`. -/
theorem finRightShift_pow_apply_of_le {n j k : ℕ} (hj : j < n) (hk : k ≤ j) :
    ((finRightShift n) ^ k) ⟨j, hj⟩ = ⟨j - k, by omega⟩ := by
  have hinv : (finRightShift n) ^ k = ((finLeftShift n) ^ k)⁻¹ := by
    rw [← inv_finLeftShift, inv_pow]
  rw [hinv, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  simpa [Nat.sub_add_cancel hk] using
    (finLeftShift_pow_apply_of_add_lt (n := n) (j := j - k) (k := k) (by omega)).symm

/-- Conjugating `finSwapZeroOne n` by `(finLeftShift n) ^ k` yields the `k`-th adjacent
transposition `Equiv.swap ⟨k, _⟩ ⟨k + 1, _⟩` whenever `k + 1 < n`. -/
theorem finLeftShift_pow_mul_finSwapZeroOne_mul_finRightShift_pow {n k : ℕ} (hk : k + 1 < n) :
    (finLeftShift n) ^ k * finSwapZeroOne n * (finRightShift n) ^ k =
      Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ := by
  have hn : 2 ≤ n := by omega
  have hr : (finRightShift n) ^ k = ((finLeftShift n) ^ k)⁻¹ := by
    rw [← inv_finLeftShift, inv_pow]
  rw [finSwapZeroOne_eq_swap hn, hr, Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right]
  have h0 := finLeftShift_pow_apply_of_add_lt (n := n) (j := 0) (k := k) (by omega)
  have h1 := finLeftShift_pow_apply_of_add_lt (n := n) (j := 1) (k := k) (by omega)
  simp only [Nat.zero_add] at h0
  have h1' : ((finLeftShift n) ^ k) ⟨1, by omega⟩ = ⟨k + 1, hk⟩ := by
    simpa [Nat.add_comm] using h1
  rw [h0, h1']

/-- Every adjacent transposition `Equiv.swap ⟨k, _⟩ ⟨k + 1, _⟩` (`k + 1 < n`) belongs to the
subgroup generated by `cyclicShiftTranspositionGenSet n`. -/
theorem adjacent_swap_mem_closure_cyclicShiftTranspositionGenSet {n k : ℕ} (hk : k + 1 < n) :
    Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ ∈
      Subgroup.closure (cyclicShiftTranspositionGenSet n) := by
  rw [← finLeftShift_pow_mul_finSwapZeroOne_mul_finRightShift_pow hk]
  refine mul_mem (mul_mem (pow_mem ?_ k) ?_) (pow_mem ?_ k)
  · exact Subgroup.subset_closure (finLeftShift_mem_cyclicShiftTranspositionGenSet n)
  · exact Subgroup.subset_closure (finSwapZeroOne_mem_cyclicShiftTranspositionGenSet n)
  · exact Subgroup.subset_closure (finRightShift_mem_cyclicShiftTranspositionGenSet n)

private lemma swap_mem_closure_cyclicShiftTranspositionGenSet {n : ℕ} :
    ∀ {d : ℕ} (i j : Fin n), i < j → j.1 - i.1 = d →
      Equiv.swap i j ∈ Subgroup.closure (cyclicShiftTranspositionGenSet n)
  | 0, i, j, hij, hd => by omega
  | 1, i, j, hij, hd => by
    have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj]
    exact adjacent_swap_mem_closure_cyclicShiftTranspositionGenSet (by omega)
  | d + 2, i, j, hij, hd => by
    let m : Fin n := ⟨j.1 - 1, by omega⟩
    have hm_val : m.1 = j.1 - 1 := rfl
    have him : i < m := Fin.lt_def.mpr (by omega)
    have hmj_adj : Equiv.swap m j ∈ Subgroup.closure (cyclicShiftTranspositionGenSet n) := by
      have hj_eq : j = ⟨m.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj_eq]
      exact adjacent_swap_mem_closure_cyclicShiftTranspositionGenSet (by omega)
    have him_mem := swap_mem_closure_cyclicShiftTranspositionGenSet (d := d + 1) i m him (by omega)
    have hconj : Equiv.swap m j * Equiv.swap i m * (Equiv.swap m j)⁻¹ = Equiv.swap i j := by
      rw [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right]
      have hmi : Equiv.swap m j i = i :=
        Equiv.swap_apply_of_ne_of_ne (by intro h; simp [Fin.ext_iff] at h; omega)
          (by intro h; simp [Fin.ext_iff] at h; omega)
      rw [hmi, Equiv.swap_apply_left]
    rw [← hconj]
    exact mul_mem (mul_mem hmj_adj him_mem) (inv_mem hmj_adj)

/-- The cyclic shifts and initial adjacent transposition generate the entire symmetric group
`Equiv.Perm (Fin n)` for every `n : ℕ` (Glushkov, 1968). -/
theorem closure_cyclicShiftTranspositionGenSet (n : ℕ) :
    Subgroup.closure (cyclicShiftTranspositionGenSet n) = ⊤ := by
  rw [eq_top_iff, ← _root_.Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨x, y, hxy, rfl⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact swap_mem_closure_cyclicShiftTranspositionGenSet x y hlt rfl
  · exact absurd rfl hxy
  · rw [Equiv.swap_comm]
    exact swap_mem_closure_cyclicShiftTranspositionGenSet y x hgt rfl

private def mulCayleyMulLeftHom {G : Type*} [Group G] (s : Set G) (a : G) :
    SimpleGraph.mulCayley s →g SimpleGraph.mulCayley s where
  toFun x := a * x
  map_rel' h := (SimpleGraph.mulCayley_adj_mul_iff_right (d := a)).mpr h

private lemma reachable_mulCayley_mul_left {G : Type*} [Group G] {s : Set G} (a : G) {u v : G}
    (h : (SimpleGraph.mulCayley s).Reachable u v) :
    (SimpleGraph.mulCayley s).Reachable (a * u) (a * v) :=
  h.map (mulCayleyMulLeftHom s a)

private lemma reachable_mulCayley_one_of_mem_closure {G : Type*} [Group G] {s : Set G} {g : G}
    (hg : g ∈ Subgroup.closure s) : (SimpleGraph.mulCayley s).Reachable 1 g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    by_cases hx1 : x = 1
    · subst hx1
      exact SimpleGraph.Reachable.refl 1
    · exact SimpleGraph.Adj.reachable
        ((SimpleGraph.mulCayley_adj s 1 x).mpr ⟨Ne.symm hx1, Or.inl (by simpa using hx)⟩)
  | one => exact SimpleGraph.Reachable.refl 1
  | mul x y _ _ ihx ihy =>
    have hy' := reachable_mulCayley_mul_left x ihy
    rw [mul_one] at hy'
    exact ihx.trans hy'
  | inv x _ ihx =>
    have hx' := reachable_mulCayley_mul_left x⁻¹ ihx
    rw [mul_one, inv_mul_cancel] at hx'
    exact hx'.symm

/-- The undirected Cayley graph of `Equiv.Perm (Fin n)` with respect to
`cyclicShiftTranspositionGenSet n` is connected for every `n : ℕ`. -/
theorem connected_mulCayley_cyclicShiftTranspositionGenSet (n : ℕ) :
    (SimpleGraph.mulCayley (cyclicShiftTranspositionGenSet n)).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hmem : u⁻¹ * v ∈ Subgroup.closure (cyclicShiftTranspositionGenSet n) := by
    rw [closure_cyclicShiftTranspositionGenSet]
    exact Subgroup.mem_top _
  have huv := reachable_mulCayley_mul_left u (reachable_mulCayley_one_of_mem_closure hmem)
  simpa using huv

end GenerationAndConnectedness

section SmallDiameters

/-- At `n = 0`, the Cayley graph on `Equiv.Perm (Fin 0)` has diameter `0`. -/
theorem diam_mulCayley_cyclicShiftTranspositionGenSet_zero :
    (SimpleGraph.mulCayley (cyclicShiftTranspositionGenSet 0)).diam = 0 :=
  SimpleGraph.diam_eq_zero.mpr (Or.inr inferInstance)

/-- At `n = 1`, the Cayley graph on `Equiv.Perm (Fin 1)` has diameter `0`. -/
theorem diam_mulCayley_cyclicShiftTranspositionGenSet_one :
    (SimpleGraph.mulCayley (cyclicShiftTranspositionGenSet 1)).diam = 0 :=
  SimpleGraph.diam_eq_zero.mpr (Or.inr inferInstance)

/-- At `n = 2`, the Cayley graph on `Equiv.Perm (Fin 2)` is the complete graph $K_2$ and has
diameter `1`. -/
theorem diam_mulCayley_cyclicShiftTranspositionGenSet_two :
    (SimpleGraph.mulCayley (cyclicShiftTranspositionGenSet 2)).diam = 1 := by
  have : Nontrivial (Equiv.Perm (Fin 2)) := ⟨1, Equiv.swap 0 1, by decide⟩
  rw [SimpleGraph.diam_eq_one]
  ext u v
  simp only [SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun huv ↦ ?_⟩
  refine (SimpleGraph.mulCayley_adj _ u v).mpr ⟨huv, Or.inl ?_⟩
  have hne : u⁻¹ * v ≠ 1 := fun h ↦ huv (inv_mul_eq_one.mp h)
  have hall : ∀ w : Equiv.Perm (Fin 2), w ≠ 1 → w = finSwapZeroOne 2 := by
    rw [finSwapZeroOne_eq_swap (by decide : 2 ≤ 2)]
    decide
  rw [hall (u⁻¹ * v) hne]
  exact finSwapZeroOne_mem_cyclicShiftTranspositionGenSet 2

private def mulCayleyMulLeftIso {G : Type*} [Group G] (s : Set G) (a : G) :
    SimpleGraph.mulCayley s ≃g SimpleGraph.mulCayley s where
  toFun x := a * x
  invFun x := a⁻¹ * x
  left_inv := inv_mul_cancel_left a
  right_inv := mul_inv_cancel_left a
  map_rel_iff' := SimpleGraph.mulCayley_adj_mul_iff_right

private lemma edist_mulCayley_mul_left {G : Type*} [Group G] (s : Set G) (a u v : G) :
    (SimpleGraph.mulCayley s).edist (a * u) (a * v) = (SimpleGraph.mulCayley s).edist u v :=
  (mulCayleyMulLeftIso s a).edist_eq u v

private lemma edist_mulCayley_one_le_one_of_mem {G : Type*} [Group G] {s : Set G} {g : G}
    (hg : g ∈ s) : (SimpleGraph.mulCayley s).edist 1 g ≤ 1 := by
  refine SimpleGraph.edist_le_one_iff_adj_or_eq.mpr ?_
  by_cases hg1 : g = 1
  · exact Or.inr hg1.symm
  · exact Or.inl ((SimpleGraph.mulCayley_adj s 1 g).mpr ⟨Ne.symm hg1, Or.inl (by simpa using hg)⟩)

private lemma edist_mulCayley_one_mul_le_two {G : Type*} [Group G] {s : Set G} {g₁ g₂ : G}
    (h₁ : g₁ ∈ s) (h₂ : g₂ ∈ s) : (SimpleGraph.mulCayley s).edist 1 (g₁ * g₂) ≤ 2 := by
  calc
    (SimpleGraph.mulCayley s).edist 1 (g₁ * g₂)
      ≤ (SimpleGraph.mulCayley s).edist 1 g₁ +
          (SimpleGraph.mulCayley s).edist g₁ (g₁ * g₂) := SimpleGraph.edist_triangle
    _ = (SimpleGraph.mulCayley s).edist 1 g₁ + (SimpleGraph.mulCayley s).edist 1 g₂ := by
      have hiso := edist_mulCayley_mul_left s g₁ 1 g₂
      rw [mul_one] at hiso
      rw [hiso]
    _ ≤ 1 + 1 := add_le_add (edist_mulCayley_one_le_one_of_mem h₁)
        (edist_mulCayley_one_le_one_of_mem h₂)
    _ = 2 := by norm_num

/-- At `n = 3`, the Cayley graph on `Equiv.Perm (Fin 3)` has diameter `2` (strictly smaller than
$\binom{3}{2} = 3$, since both $3$-cycles lie in the generating set). -/
theorem diam_mulCayley_cyclicShiftTranspositionGenSet_three :
    (SimpleGraph.mulCayley (cyclicShiftTranspositionGenSet 3)).diam = 2 := by
  set Γ := SimpleGraph.mulCayley (cyclicShiftTranspositionGenSet 3)
  have hconn : Γ.Connected := connected_mulCayley_cyclicShiftTranspositionGenSet 3
  have htop : Γ.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hall : ∀ σ : Equiv.Perm (Fin 3),
      σ = 1 ∨ σ = finLeftShift 3 ∨ σ = finRightShift 3 ∨ σ = finSwapZeroOne 3 ∨
        σ = finLeftShift 3 * finSwapZeroOne 3 ∨
        σ = finRightShift 3 * finSwapZeroOne 3 := by
    rw [finSwapZeroOne_eq_swap (by decide : 2 ≤ 3)]
    unfold finLeftShift finRightShift
    decide
  have hediam_le : Γ.ediam ≤ 2 := by
    refine SimpleGraph.ediam_le_iff.mpr fun u v ↦ ?_
    have hiso : Γ.edist (u * 1) (u * (u⁻¹ * v)) = Γ.edist 1 (u⁻¹ * v) :=
      edist_mulCayley_mul_left (cyclicShiftTranspositionGenSet 3) u 1 (u⁻¹ * v)
    rw [mul_one, mul_inv_cancel_left] at hiso
    rw [hiso]
    rcases hall (u⁻¹ * v) with h | h | h | h | h | h <;> rw [h]
    · simp
    · exact (edist_mulCayley_one_le_one_of_mem
        (finLeftShift_mem_cyclicShiftTranspositionGenSet 3)).trans (by norm_num)
    · exact (edist_mulCayley_one_le_one_of_mem
        (finRightShift_mem_cyclicShiftTranspositionGenSet 3)).trans (by norm_num)
    · exact (edist_mulCayley_one_le_one_of_mem
        (finSwapZeroOne_mem_cyclicShiftTranspositionGenSet 3)).trans (by norm_num)
    · exact edist_mulCayley_one_mul_le_two
        (finLeftShift_mem_cyclicShiftTranspositionGenSet 3)
        (finSwapZeroOne_mem_cyclicShiftTranspositionGenSet 3)
    · exact edist_mulCayley_one_mul_le_two
        (finRightShift_mem_cyclicShiftTranspositionGenSet 3)
        (finSwapZeroOne_mem_cyclicShiftTranspositionGenSet 3)
  have hdiam_le : Γ.diam ≤ 2 := by
    rw [← SimpleGraph.natCast_diam_eq_ediam_iff.mpr htop] at hediam_le
    exact_mod_cast hediam_le
  let τ : Equiv.Perm (Fin 3) := finLeftShift 3 * finSwapZeroOne 3
  have hτ_one : τ 1 = 1 := by
    simp [τ, finSwapZeroOne_eq_swap (by decide : 2 ≤ 3)]
  have hne : (1 : Equiv.Perm (Fin 3)) ≠ τ := fun h ↦ by
    have h0 : (1 : Equiv.Perm (Fin 3)) 0 = τ 0 := congrArg (fun f ↦ f 0) h
    revert h0
    simp [τ, finSwapZeroOne_eq_swap (by decide : 2 ≤ 3)]
  have hτ_not_mem : τ ∉ cyclicShiftTranspositionGenSet 3 := by
    rw [mem_cyclicShiftTranspositionGenSet]
    rintro (h | h | h) <;>
      { have h1 := congrArg (fun f ↦ f (1 : Fin 3)) h
        rw [hτ_one] at h1
        revert h1
        simp [finLeftShift, finRightShift, finSwapZeroOne_eq_swap (by decide : 2 ≤ 3)] }
  have hnadj : ¬ Γ.Adj 1 τ := by
    rw [SimpleGraph.mulCayley_adj]
    rintro ⟨_, hmem | hmem⟩
    · simp only [inv_one, one_mul] at hmem
      exact hτ_not_mem hmem
    · simp only [mul_one] at hmem
      have hmem' : τ ∈ (cyclicShiftTranspositionGenSet 3)⁻¹ := Set.mem_inv.mpr hmem
      rw [inv_cyclicShiftTranspositionGenSet] at hmem'
      exact hτ_not_mem hmem'
  have hdist_gt : 1 < Γ.dist 1 τ := hconn.one_lt_dist_of_ne_of_not_adj hne hnadj
  have hdist_le : Γ.dist 1 τ ≤ Γ.diam := SimpleGraph.dist_le_diam htop
  omega

end SmallDiameters

section BalancedBinarySchreier

/-- Balanced binary strings of length `2 * m`: functions `Fin (2 * m) → Bool` containing
precisely `m` entries equal to `true` (and hence `m` entries equal to `false`). -/
abbrev BalancedBinaryString (m : ℕ) : Type :=
  {v : Fin (2 * m) → Bool // (Finset.univ.filter (fun i ↦ v i = true)).card = m}

private lemma card_filter_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (v : BalancedBinaryString m) :
    (Finset.univ.filter (fun i ↦ v.1 (σ i) = true)).card = m := by
  have hbij : (Finset.univ.filter (fun i ↦ v.1 (σ i) = true)).card =
      (Finset.univ.filter (fun j ↦ v.1 j = true)).card := by
    refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨σ.symm j, by simp [hj], σ.apply_symm_apply j⟩
  exact hbij.trans v.2

/-- Precomposition action of `σ : Equiv.Perm (Fin (2 * m))` on balanced binary strings of length
`2 * m`, mapping `v` to `fun i ↦ v (σ i)`. -/
def permActBalancedBinary {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (v : BalancedBinaryString m) : BalancedBinaryString m :=
  ⟨fun i ↦ v.1 (σ i), card_filter_comp_perm σ v⟩

/-- Definitional expansion of the underlying tuple of
`PaperLib.Equiv.Perm.permActBalancedBinary`. -/
theorem permActBalancedBinary_def {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (v : BalancedBinaryString m) :
    (permActBalancedBinary σ v).1 = fun i ↦ v.1 (σ i) := by
  unfold permActBalancedBinary
  rfl

@[simp, grind =]
theorem coe_permActBalancedBinary_apply {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (v : BalancedBinaryString m) (i : Fin (2 * m)) :
    (permActBalancedBinary σ v).1 i = v.1 (σ i) := by
  unfold permActBalancedBinary
  rfl

@[simp]
theorem permActBalancedBinary_one {m : ℕ} (v : BalancedBinaryString m) :
    permActBalancedBinary 1 v = v := by
  ext i
  simp

/-- Composition law
`permActBalancedBinary (σ * τ) v = permActBalancedBinary τ (permActBalancedBinary σ v)`. -/
theorem permActBalancedBinary_mul {m : ℕ} (σ τ : Equiv.Perm (Fin (2 * m)))
    (v : BalancedBinaryString m) :
    permActBalancedBinary (σ * τ) v = permActBalancedBinary τ (permActBalancedBinary σ v) := by
  ext i
  simp

@[simp]
theorem permActBalancedBinary_inv_self {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (v : BalancedBinaryString m) :
    permActBalancedBinary σ⁻¹ (permActBalancedBinary σ v) = v := by
  ext i
  simp

@[simp]
theorem permActBalancedBinary_self_inv {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (v : BalancedBinaryString m) :
    permActBalancedBinary σ (permActBalancedBinary σ⁻¹ v) = v := by
  ext i
  simp

/-- Undirected Schreier coset graph on `BalancedBinaryString m` induced by the symmetric
generating set `cyclicShiftTranspositionGenSet (2 * m)`. -/
def balancedBinarySchreierGraph (m : ℕ) : SimpleGraph (BalancedBinaryString m) where
  Adj u w := u ≠ w ∧ ∃ g ∈ cyclicShiftTranspositionGenSet (2 * m), permActBalancedBinary g u = w
  symm := ⟨fun u w ↦ by
    rintro ⟨hne, g, hg, rfl⟩
    refine ⟨hne.symm, g⁻¹, ?_, permActBalancedBinary_inv_self g u⟩
    rw [← inv_cyclicShiftTranspositionGenSet]
    exact Set.inv_mem_inv.mpr hg⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `PaperLib.Equiv.Perm.balancedBinarySchreierGraph`. -/
theorem balancedBinarySchreierGraph_def (m : ℕ) (u w : BalancedBinaryString m) :
    (balancedBinarySchreierGraph m).Adj u w ↔
      u ≠ w ∧ ∃ g ∈ cyclicShiftTranspositionGenSet (2 * m), permActBalancedBinary g u = w := by
  unfold balancedBinarySchreierGraph
  rfl

/-- Adjacency characterization in `PaperLib.Equiv.Perm.balancedBinarySchreierGraph`. -/
theorem balancedBinarySchreierGraph_adj {m : ℕ} {u w : BalancedBinaryString m} :
    (balancedBinarySchreierGraph m).Adj u w ↔
      u ≠ w ∧ ∃ g ∈ cyclicShiftTranspositionGenSet (2 * m), permActBalancedBinary g u = w := by
  unfold balancedBinarySchreierGraph
  rfl

private lemma card_filter_basepoint (m : ℕ) :
    (Finset.univ.filter (fun i : Fin (2 * m) ↦ decide (m ≤ i.1) = true)).card = m := by
  have hbij : (Finset.univ : Finset (Fin m)).card =
      (Finset.univ.filter (fun i : Fin (2 * m) ↦ decide (m ≤ i.1) = true)).card := by
    refine Finset.card_bij (fun (j : Fin m) _ ↦ (⟨m + j.1, by omega⟩ : Fin (2 * m))) ?_ ?_ ?_
    · intro j _
      simp
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
      refine ⟨⟨i.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  simpa using hbij.symm

/-- Canonical sorted basepoint `0^m 1^m` in `BalancedBinaryString m`, taking `false` on the first
`m` positions and `true` on the remaining `m` positions. -/
def balancedBinaryBasepoint (m : ℕ) : BalancedBinaryString m :=
  ⟨fun i ↦ decide (m ≤ i.1), card_filter_basepoint m⟩

/-- Definitional expansion of the underlying tuple of
`PaperLib.Equiv.Perm.balancedBinaryBasepoint`. -/
theorem balancedBinaryBasepoint_def (m : ℕ) :
    (balancedBinaryBasepoint m).1 = fun i ↦ decide (m ≤ i.1) := by
  unfold balancedBinaryBasepoint
  rfl

/-- Pointwise evaluation of `PaperLib.Equiv.Perm.balancedBinaryBasepoint`. -/
@[grind =]
theorem coe_balancedBinaryBasepoint_apply (m : ℕ) (i : Fin (2 * m)) :
    (balancedBinaryBasepoint m).1 i = decide (m ≤ i.1) := by
  unfold balancedBinaryBasepoint
  rfl

private lemma reachable_permActBalancedBinary_of_mem_closure {m : ℕ}
    {σ : Equiv.Perm (Fin (2 * m))}
    (hσ : σ ∈ Subgroup.closure (cyclicShiftTranspositionGenSet (2 * m))) :
    ∀ u : BalancedBinaryString m,
      (balancedBinarySchreierGraph m).Reachable u (permActBalancedBinary σ u) := by
  induction hσ using Subgroup.closure_induction with
  | mem g hg =>
    intro u
    by_cases heq : u = permActBalancedBinary g u
    · rw [← heq]
    · exact SimpleGraph.Adj.reachable ⟨heq, g, hg, rfl⟩
  | one =>
    intro u
    simp
  | mul x y _ _ ihx ihy =>
    intro u
    rw [permActBalancedBinary_mul]
    exact (ihx u).trans (ihy (permActBalancedBinary x u))
  | inv x _ ihx =>
    intro u
    have h := (ihx (permActBalancedBinary x⁻¹ u)).symm
    simpa using h

private lemma exists_perm_permActBalancedBinary_eq {m : ℕ} (u w : BalancedBinaryString m) :
    ∃ σ : Equiv.Perm (Fin (2 * m)), permActBalancedBinary σ u = w := by
  have hcard_true : Fintype.card {i : Fin (2 * m) // w.1 i = true} =
      Fintype.card {i : Fin (2 * m) // u.1 i = true} := by
    rw [Fintype.card_of_subtype (Finset.univ.filter fun i ↦ w.1 i = true) (by simp),
      Fintype.card_of_subtype (Finset.univ.filter fun i ↦ u.1 i = true) (by simp), w.2, u.2]
  have hcard_false : Fintype.card {i : Fin (2 * m) // ¬ w.1 i = true} =
      Fintype.card {i : Fin (2 * m) // ¬ u.1 i = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard_true]
  let e₁ := Fintype.equivOfCardEq hcard_true
  let e₂ := Fintype.equivOfCardEq hcard_false
  let σ : Equiv.Perm (Fin (2 * m)) :=
    (Equiv.sumCompl (fun i ↦ w.1 i = true)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (fun i ↦ u.1 i = true)))
  refine ⟨σ, ?_⟩
  ext i
  change u.1 (σ i) = w.1 i
  by_cases hw : w.1 i = true
  · have hsum : (Equiv.sumCompl (fun j ↦ w.1 j = true)).symm i = Sum.inl ⟨i, hw⟩ :=
      Equiv.sumCompl_symm_apply_of_pos (p := fun j ↦ w.1 j = true) hw
    simp [σ, hsum, hw, (e₁ ⟨i, hw⟩).2]
  · have hsum : (Equiv.sumCompl (fun j ↦ w.1 j = true)).symm i = Sum.inr ⟨i, hw⟩ :=
      Equiv.sumCompl_symm_apply_of_neg (p := fun j ↦ w.1 j = true) hw
    have hu : ¬ u.1 (e₂ ⟨i, hw⟩).1 = true := (e₂ ⟨i, hw⟩).2
    simp only [Bool.not_eq_true] at hw hu
    simp [σ, hsum, hw, hu]

/-- The balanced binary Schreier coset graph `balancedBinarySchreierGraph m` is connected for
every `m : ℕ`. -/
theorem connected_balancedBinarySchreierGraph (m : ℕ) :
    (balancedBinarySchreierGraph m).Connected := by
  have : Nonempty (BalancedBinaryString m) := ⟨balancedBinaryBasepoint m⟩
  refine ⟨fun u w ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := exists_perm_permActBalancedBinary_eq u w
  have hmem : σ ∈ Subgroup.closure (cyclicShiftTranspositionGenSet (2 * m)) := by
    rw [closure_cyclicShiftTranspositionGenSet]
    exact Subgroup.mem_top _
  exact reachable_permActBalancedBinary_of_mem_closure hmem u

/-- Eccentricity (God's number) of the canonical sorted basepoint `0^m 1^m` in
`balancedBinarySchreierGraph m`. -/
noncomputable def balancedBinaryGodsNumber (m : ℕ) : ℕ :=
  Finset.univ.sup fun v ↦ (balancedBinarySchreierGraph m).dist (balancedBinaryBasepoint m) v

/-- Definitional expansion of `PaperLib.Equiv.Perm.balancedBinaryGodsNumber`. -/
theorem balancedBinaryGodsNumber_def (m : ℕ) :
    balancedBinaryGodsNumber m =
      Finset.univ.sup fun v ↦
        (balancedBinarySchreierGraph m).dist (balancedBinaryBasepoint m) v := by
  unfold balancedBinaryGodsNumber
  rfl

/-- Every vertex in `balancedBinarySchreierGraph m` lies at distance at most
`balancedBinaryGodsNumber m` from `balancedBinaryBasepoint m`. -/
theorem dist_balancedBinaryBasepoint_le_godsNumber {m : ℕ} (v : BalancedBinaryString m) :
    (balancedBinarySchreierGraph m).dist (balancedBinaryBasepoint m) v ≤
      balancedBinaryGodsNumber m :=
  Finset.le_sup (f := fun w ↦ (balancedBinarySchreierGraph m).dist (balancedBinaryBasepoint m) w)
    (Finset.mem_univ v)

/-- There exists a balanced binary string attaining distance `balancedBinaryGodsNumber m` from
`balancedBinaryBasepoint m`. -/
theorem exists_dist_balancedBinaryBasepoint_eq_godsNumber (m : ℕ) :
    ∃ v : BalancedBinaryString m,
      (balancedBinarySchreierGraph m).dist (balancedBinaryBasepoint m) v =
        balancedBinaryGodsNumber m := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨balancedBinaryBasepoint m,
    Finset.mem_univ _⟩
    (fun w ↦ (balancedBinarySchreierGraph m).dist (balancedBinaryBasepoint m) w)
  exact ⟨v, hv.symm⟩

@[simp]
theorem balancedBinaryGodsNumber_zero : balancedBinaryGodsNumber 0 = 0 := by
  have hsub : Subsingleton (BalancedBinaryString 0) :=
    ⟨fun u w ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
  rw [balancedBinaryGodsNumber_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ ↦ ?_)
  rw [Subsingleton.elim v (balancedBinaryBasepoint 0), SimpleGraph.dist_self]

/-- At `m = 1` (length `2`), the eccentricity of `01` in `balancedBinarySchreierGraph 1` is `1`. -/
theorem balancedBinaryGodsNumber_one : balancedBinaryGodsNumber 1 = 1 := by
  let w : BalancedBinaryString 1 :=
    permActBalancedBinary (finSwapZeroOne 2) (balancedBinaryBasepoint 1)
  have hne : balancedBinaryBasepoint 1 ≠ w := fun h ↦ by
    have h0 := congrArg (fun x : BalancedBinaryString 1 ↦ x.1 0) h
    revert h0
    simp [w, coe_balancedBinaryBasepoint_apply, finSwapZeroOne_eq_swap (by decide : 2 ≤ 2)]
  have hadj : (balancedBinarySchreierGraph 1).Adj (balancedBinaryBasepoint 1) w :=
    ⟨hne, finSwapZeroOne 2, finSwapZeroOne_mem_cyclicShiftTranspositionGenSet 2, rfl⟩
  have hge : 1 ≤ balancedBinaryGodsNumber 1 :=
    calc 1 = (balancedBinarySchreierGraph 1).dist (balancedBinaryBasepoint 1) w :=
          (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).symm
      _ ≤ balancedBinaryGodsNumber 1 := dist_balancedBinaryBasepoint_le_godsNumber w
  have hle : balancedBinaryGodsNumber 1 ≤ 1 := by
    rw [balancedBinaryGodsNumber_def]
    refine Finset.sup_le fun v _ ↦ ?_
    have hv : v = balancedBinaryBasepoint 1 ∨ v = w := by
      rcases v with ⟨f, hf⟩
      revert hf
      fin_cases f <;>
        simp only [Subtype.mk.injEq, balancedBinaryBasepoint, w, permActBalancedBinary,
          finSwapZeroOne_eq_swap (by decide : 2 ≤ 2)] <;>
        decide
    rcases hv with rfl | rfl
    · simp
    · exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr hadj)
  omega

/-- At `m = 2` (length `4`), the eccentricity of `0011` in `balancedBinarySchreierGraph 2` is
`2`. -/
theorem balancedBinaryGodsNumber_two : balancedBinaryGodsNumber 2 = 2 := by
  set Γ := balancedBinarySchreierGraph 2
  set b := balancedBinaryBasepoint 2
  let uL := permActBalancedBinary (finLeftShift 4) b
  let uR := permActBalancedBinary (finRightShift 4) b
  let uLL := permActBalancedBinary (finLeftShift 4) uL
  let uXL := permActBalancedBinary (finSwapZeroOne 4) uL
  let uXR := permActBalancedBinary (finSwapZeroOne 4) uR
  have hadj_step : ∀ x (g : Equiv.Perm (Fin 4)), g ∈ cyclicShiftTranspositionGenSet 4 →
      Γ.dist x (permActBalancedBinary g x) ≤ 1 := by
    intro x g hg
    by_cases heq : x = permActBalancedBinary g x
    · simp [← heq]
    · exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr ⟨heq, g, hg, rfl⟩)
  have hconn : Γ.Connected := connected_balancedBinarySchreierGraph 2
  have hd_le_two : ∀ (g₁ g₂ : Equiv.Perm (Fin 4)),
      g₁ ∈ cyclicShiftTranspositionGenSet 4 → g₂ ∈ cyclicShiftTranspositionGenSet 4 →
      Γ.dist b (permActBalancedBinary g₂ (permActBalancedBinary g₁ b)) ≤ 2 := by
    intro g₁ g₂ h₁ h₂
    calc Γ.dist b (permActBalancedBinary g₂ (permActBalancedBinary g₁ b))
      _ ≤ Γ.dist b (permActBalancedBinary g₁ b) +
          Γ.dist (permActBalancedBinary g₁ b)
            (permActBalancedBinary g₂ (permActBalancedBinary g₁ b)) := hconn.dist_triangle
      _ ≤ 1 + 1 := add_le_add (hadj_step b g₁ h₁) (hadj_step _ g₂ h₂)
  have hle : balancedBinaryGodsNumber 2 ≤ 2 := by
    rw [balancedBinaryGodsNumber_def]
    refine Finset.sup_le fun v _ ↦ ?_
    have hv : v = b ∨ v = uL ∨ v = uR ∨ v = uLL ∨ v = uXL ∨ v = uXR := by
      rcases v with ⟨f, hf⟩
      revert hf
      fin_cases f <;>
        simp only [Subtype.mk.injEq, b, uL, uR, uLL, uXL, uXR, balancedBinaryBasepoint,
          permActBalancedBinary, finLeftShift, finRightShift,
          finSwapZeroOne_eq_swap (by decide : 2 ≤ 4)] <;>
        decide
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [b]
    · exact (hadj_step b _ (finLeftShift_mem_cyclicShiftTranspositionGenSet 4)).trans (by omega)
    · exact (hadj_step b _ (finRightShift_mem_cyclicShiftTranspositionGenSet 4)).trans (by omega)
    · exact hd_le_two _ _ (finLeftShift_mem_cyclicShiftTranspositionGenSet 4)
        (finLeftShift_mem_cyclicShiftTranspositionGenSet 4)
    · exact hd_le_two _ _ (finLeftShift_mem_cyclicShiftTranspositionGenSet 4)
        (finSwapZeroOne_mem_cyclicShiftTranspositionGenSet 4)
    · exact hd_le_two _ _ (finRightShift_mem_cyclicShiftTranspositionGenSet 4)
        (finSwapZeroOne_mem_cyclicShiftTranspositionGenSet 4)
  have hne : b ≠ uXL := fun h ↦ by
    have h0 := congrArg (fun x : BalancedBinaryString 2 ↦ x.1 0) h
    revert h0
    simp [b, uXL, uL, coe_balancedBinaryBasepoint_apply, finLeftShift,
      finSwapZeroOne_eq_swap (by decide : 2 ≤ 4)]
  have hnadj : ¬ Γ.Adj b uXL := by
    rintro ⟨_, g, hg, hact⟩
    rw [mem_cyclicShiftTranspositionGenSet] at hg
    rcases hg with rfl | rfl | rfl <;>
      · have h02 : (permActBalancedBinary _ b).1 0 = uXL.1 0 ∧
            (permActBalancedBinary _ b).1 2 = uXL.1 2 :=
          ⟨congrArg (fun x : BalancedBinaryString 2 ↦ x.1 0) hact,
            congrArg (fun x : BalancedBinaryString 2 ↦ x.1 2) hact⟩
        revert h02
        simp only [b, uXL, uL, balancedBinaryBasepoint, permActBalancedBinary, finLeftShift,
          finRightShift, finSwapZeroOne_eq_swap (by decide : 2 ≤ 4)]
        decide
  have hgt : 1 < Γ.dist b uXL := hconn.one_lt_dist_of_ne_of_not_adj hne hnadj
  have hge : Γ.dist b uXL ≤ balancedBinaryGodsNumber 2 :=
    dist_balancedBinaryBasepoint_le_godsNumber uXL
  omega

private lemma card_filter_quarterBlock (m : ℕ) :
    (Finset.univ.filter (fun i : Fin (2 * m) ↦
      decide (i.1 < (2 * m) / 4 ∨
        ((2 * m) / 4 + (2 * m + 1) / 4 ≤ i.1 ∧
          i.1 < (2 * m) / 4 + (2 * m + 1) / 4 + (2 * m + 2) / 4)) = true)).card = m := by
  set n₀ := (2 * m) / 4
  set n₁ := (2 * m + 1) / 4
  set n₂ := (2 * m + 2) / 4
  have hsum_true : n₀ + n₂ = m := by omega
  have hsum_bound : n₀ + n₁ + n₂ ≤ 2 * m := by omega
  have hbij : (Finset.univ : Finset (Fin m)).card =
      (Finset.univ.filter (fun i : Fin (2 * m) ↦
        decide (i.1 < n₀ ∨ (n₀ + n₁ ≤ i.1 ∧ i.1 < n₀ + n₁ + n₂)) = true)).card := by
    refine Finset.card_bij
      (fun (j : Fin m) _ ↦
        if j.1 < n₀ then (⟨j.1, by omega⟩ : Fin (2 * m))
        else ⟨n₁ + j.1, by omega⟩) ?_ ?_ ?_
    · intro j _
      by_cases hj : j.1 < n₀
      · simp [hj]
      · simp only [hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq]
        exact Or.inr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h
      by_cases h₁ : j₁.1 < n₀ <;> by_cases h₂ : j₂.1 < n₀ <;>
        simp only [h₁, h₂, ↓reduceIte, Fin.mk.injEq] at h
      · exact Fin.ext h
      · omega
      · omega
      · exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
      rcases hi with hi0 | ⟨hi1, hi2⟩
      · refine ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp [hi0]
      · refine ⟨⟨i.1 - n₁, by omega⟩, Finset.mem_univ _, ?_⟩
        have hnot : ¬ i.1 - n₁ < n₀ := by omega
        simp only [hnot, ↓reduceIte]
        exact Fin.ext (by dsimp; omega)
  simpa using hbij.symm

/-- Four-block balanced binary string $1^{n_0} 0^{n_1} 1^{n_2} 0^{n_3}$ of length `2 * m`, with
quarter-block sizes $n_k = \lfloor (2m + k) / 4 \rfloor$ ($k = 0, 1, 2, 3$). -/
def balancedBinaryQuarterBlock (m : ℕ) : BalancedBinaryString m :=
  ⟨fun i ↦ decide (i.1 < (2 * m) / 4 ∨
      ((2 * m) / 4 + (2 * m + 1) / 4 ≤ i.1 ∧
        i.1 < (2 * m) / 4 + (2 * m + 1) / 4 + (2 * m + 2) / 4)),
    card_filter_quarterBlock m⟩

/-- Definitional expansion of the underlying tuple of
`PaperLib.Equiv.Perm.balancedBinaryQuarterBlock`. -/
theorem balancedBinaryQuarterBlock_def (m : ℕ) :
    (balancedBinaryQuarterBlock m).1 =
      fun i ↦ decide (i.1 < (2 * m) / 4 ∨
        ((2 * m) / 4 + (2 * m + 1) / 4 ≤ i.1 ∧
          i.1 < (2 * m) / 4 + (2 * m + 1) / 4 + (2 * m + 2) / 4)) := by
  unfold balancedBinaryQuarterBlock
  rfl

/-- Pointwise evaluation of `PaperLib.Equiv.Perm.balancedBinaryQuarterBlock`. -/
@[grind =]
theorem coe_balancedBinaryQuarterBlock_apply (m : ℕ) (i : Fin (2 * m)) :
    (balancedBinaryQuarterBlock m).1 i =
      decide (i.1 < (2 * m) / 4 ∨
        ((2 * m) / 4 + (2 * m + 1) / 4 ≤ i.1 ∧
          i.1 < (2 * m) / 4 + (2 * m + 1) / 4 + (2 * m + 2) / 4)) := by
  unfold balancedBinaryQuarterBlock
  rfl

end BalancedBinarySchreier

section OpenConjectures

/-- Pointwise diameter identity asserting that the undirected Cayley graph of `Equiv.Perm (Fin n)`
with respect to `cyclicShiftTranspositionGenSet n` has diameter $\binom{n}{2} = n(n - 1)/2$
(OEIS A186783). -/
@[expose]
def CyclicShiftTranspositionDiameterConjectureAt (n : ℕ) : Prop :=
  (SimpleGraph.mulCayley (cyclicShiftTranspositionGenSet n)).diam = n * (n - 1) / 2

/-- Definitional expansion of
`PaperLib.Equiv.Perm.CyclicShiftTranspositionDiameterConjectureAt`. -/
theorem cyclicShiftTranspositionDiameterConjectureAt_def (n : ℕ) :
    CyclicShiftTranspositionDiameterConjectureAt n ↔
      (SimpleGraph.mulCayley (cyclicShiftTranspositionGenSet n)).diam = n * (n - 1) / 2 := by
  unfold CyclicShiftTranspositionDiameterConjectureAt
  rfl

/-- Equivalence expanding `PaperLib.Equiv.Perm.CyclicShiftTranspositionDiameterConjectureAt`. -/
theorem cyclicShiftTranspositionDiameterConjectureAt_iff (n : ℕ) :
    CyclicShiftTranspositionDiameterConjectureAt n ↔
      (SimpleGraph.mulCayley (cyclicShiftTranspositionGenSet n)).diam = n * (n - 1) / 2 := by
  unfold CyclicShiftTranspositionDiameterConjectureAt
  rfl

/-- Open conjecture that for every `n ≥ 4`, the Cayley graph of `Equiv.Perm (Fin n)` generated by
the unit cyclic shifts and the initial adjacent transposition has diameter $n(n - 1)/2$
(OEIS A186783). -/
@[expose]
def CyclicShiftTranspositionDiameterConjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → CyclicShiftTranspositionDiameterConjectureAt n

/-- Definitional expansion of `PaperLib.Equiv.Perm.CyclicShiftTranspositionDiameterConjecture`. -/
theorem cyclicShiftTranspositionDiameterConjecture_def :
    CyclicShiftTranspositionDiameterConjecture ↔
      ∀ n : ℕ, 4 ≤ n → CyclicShiftTranspositionDiameterConjectureAt n := by
  unfold CyclicShiftTranspositionDiameterConjecture
  rfl

/-- Equivalence expanding `PaperLib.Equiv.Perm.CyclicShiftTranspositionDiameterConjecture`. -/
theorem cyclicShiftTranspositionDiameterConjecture_iff :
    CyclicShiftTranspositionDiameterConjecture ↔
      ∀ n : ℕ, 4 ≤ n → CyclicShiftTranspositionDiameterConjectureAt n := by
  unfold CyclicShiftTranspositionDiameterConjecture
  rfl

/-- `CyclicShiftTranspositionDiameterConjectureAt 0` holds (`0 = 0`). -/
theorem cyclicShiftTranspositionDiameterConjectureAt_zero :
    CyclicShiftTranspositionDiameterConjectureAt 0 := by
  rw [cyclicShiftTranspositionDiameterConjectureAt_iff,
    diam_mulCayley_cyclicShiftTranspositionGenSet_zero]

/-- `CyclicShiftTranspositionDiameterConjectureAt 1` holds (`0 = 0`). -/
theorem cyclicShiftTranspositionDiameterConjectureAt_one :
    CyclicShiftTranspositionDiameterConjectureAt 1 := by
  rw [cyclicShiftTranspositionDiameterConjectureAt_iff,
    diam_mulCayley_cyclicShiftTranspositionGenSet_one]

/-- `CyclicShiftTranspositionDiameterConjectureAt 2` holds (`1 = 1`). -/
theorem cyclicShiftTranspositionDiameterConjectureAt_two :
    CyclicShiftTranspositionDiameterConjectureAt 2 := by
  rw [cyclicShiftTranspositionDiameterConjectureAt_iff,
    diam_mulCayley_cyclicShiftTranspositionGenSet_two]

/-- `CyclicShiftTranspositionDiameterConjectureAt 3` is false (`2 ≠ 3`), showing that the lower
bound `4 ≤ n` in `CyclicShiftTranspositionDiameterConjecture` is sharp. -/
theorem not_cyclicShiftTranspositionDiameterConjectureAt_three :
    ¬ CyclicShiftTranspositionDiameterConjectureAt 3 := by
  simp [cyclicShiftTranspositionDiameterConjectureAt_iff,
    diam_mulCayley_cyclicShiftTranspositionGenSet_three]

/-- Open conjecture expressing the exact eccentricity `balancedBinaryGodsNumber m` of `0^m 1^m` in
`balancedBinarySchreierGraph m` for all `m ≥ 3` ($n = 2m \ge 6$) as the quasi-polynomial
$\frac{3}{16}(2m)^2 - \frac{2m}{4} + 2 - \frac{(2m) \bmod 4}{8}$ (coinciding for even $n \ge 6$
with OEIS A132297 and A267529). -/
@[expose]
def BalancedBinaryGodsNumberFormulaConjecture : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    (balancedBinaryGodsNumber m : ℝ) =
      3 / 16 * (2 * m : ℝ) ^ 2 - (2 * m : ℝ) / 4 + 2 - (((2 * m) % 4 : ℕ) : ℝ) / 8

/-- Definitional expansion of
`PaperLib.Equiv.Perm.BalancedBinaryGodsNumberFormulaConjecture`. -/
theorem balancedBinaryGodsNumberFormulaConjecture_def :
    BalancedBinaryGodsNumberFormulaConjecture ↔
      ∀ m : ℕ, 3 ≤ m →
        (balancedBinaryGodsNumber m : ℝ) =
          3 / 16 * (2 * m : ℝ) ^ 2 - (2 * m : ℝ) / 4 + 2 - (((2 * m) % 4 : ℕ) : ℝ) / 8 := by
  unfold BalancedBinaryGodsNumberFormulaConjecture
  rfl

/-- Equivalence expanding `PaperLib.Equiv.Perm.BalancedBinaryGodsNumberFormulaConjecture`. -/
theorem balancedBinaryGodsNumberFormulaConjecture_iff :
    BalancedBinaryGodsNumberFormulaConjecture ↔
      ∀ m : ℕ, 3 ≤ m →
        (balancedBinaryGodsNumber m : ℝ) =
          3 / 16 * (2 * m : ℝ) ^ 2 - (2 * m : ℝ) / 4 + 2 - (((2 * m) % 4 : ℕ) : ℝ) / 8 := by
  unfold BalancedBinaryGodsNumberFormulaConjecture
  rfl

/-- Open conjecture that the four-block balanced binary strings `balancedBinaryQuarterBlock m`
attain distance from `balancedBinaryBasepoint m` within $O(2m)$ of `balancedBinaryGodsNumber m`. -/
@[expose]
def BalancedBinaryQuarterBlockConjecture : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
    (balancedBinaryGodsNumber m : ℝ) - C * (2 * m : ℝ) ≤
      ((balancedBinarySchreierGraph m).dist (balancedBinaryBasepoint m)
        (balancedBinaryQuarterBlock m) : ℝ)

/-- Definitional expansion of `PaperLib.Equiv.Perm.BalancedBinaryQuarterBlockConjecture`. -/
theorem balancedBinaryQuarterBlockConjecture_def :
    BalancedBinaryQuarterBlockConjecture ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
        (balancedBinaryGodsNumber m : ℝ) - C * (2 * m : ℝ) ≤
          ((balancedBinarySchreierGraph m).dist (balancedBinaryBasepoint m)
            (balancedBinaryQuarterBlock m) : ℝ) := by
  unfold BalancedBinaryQuarterBlockConjecture
  rfl

/-- Equivalence expanding `PaperLib.Equiv.Perm.BalancedBinaryQuarterBlockConjecture`. -/
theorem balancedBinaryQuarterBlockConjecture_iff :
    BalancedBinaryQuarterBlockConjecture ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
        (balancedBinaryGodsNumber m : ℝ) - C * (2 * m : ℝ) ≤
          ((balancedBinarySchreierGraph m).dist (balancedBinaryBasepoint m)
            (balancedBinaryQuarterBlock m) : ℝ) := by
  unfold BalancedBinaryQuarterBlockConjecture
  rfl

end OpenConjectures

end PaperLib.Equiv.Perm
