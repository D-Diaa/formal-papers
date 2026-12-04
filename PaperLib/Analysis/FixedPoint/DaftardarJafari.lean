module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Algebraic Theory and Banach Contraction of the Daftardar–Jafari Decomposition

This module develops the core algebraic, topological, and Banach fixed-point theory of the
Daftardar–Jafari decomposition method (Daftardar-Gejji and Jafari, 2006) for general functional
equations $c = f + L(c) + N(c)$.

## Main declarations

- `PaperLib.DaftardarJafari.djmTerm`, `PaperLib.DaftardarJafari.djmNonlinTerm`,
  `PaperLib.DaftardarJafari.djmPartialSum`, `PaperLib.DaftardarJafari.djmPartialSumAdd`:
  the Daftardar–Jafari term sequence $c_m$, nonlinear increment sequence $G_m$, $k$-term partial
  sum $S_k = \sum_{i = 0}^{k - 1} c_i$, and $n$-indexed partial sum
  $\Phi_n = \sum_{m = 0}^{n} c_m = S_{n + 1}$, together with uniqueness from the defining
  recurrence (`PaperLib.DaftardarJafari.djmTerm_eq_of_rec`).
- `PaperLib.DaftardarJafari.sum_djmNonlinTerm`,
  `PaperLib.DaftardarJafari.djmPartialSum_succ_of_one_le`,
  `PaperLib.DaftardarJafari.djmPartialSum_sub_picard`,
  `PaperLib.DaftardarJafari.djmPartialSum_succ_eq_iterate`,
  `PaperLib.DaftardarJafari.djmTerm_zero_right`,
  `PaperLib.DaftardarJafari.tendsto_djmTerm_zero_of_tendsto_djmPartialSum`,
  `PaperLib.DaftardarJafari.eq_add_of_tendsto_djmPartialSum`: exact nonlinear telescoping
  $\sum_{i = 0}^{n} G_i = N(S_{n + 1})$, additive-linear Picard reduction
  $S_{n + 1} = (u \mapsto f + L(u) + N(u))^{[n]}(f)$, residual identity
  $S_{n + 1} - (f + L(S_{n + 1}) + N(S_{n + 1})) = -c_{n + 1}$, pure linear specialization
  $c_m = L^{[m]}(f)$ when $N = 0$, and Hausdorff topological continuity closure.
- `PaperLib.DaftardarJafari.existsUnique_fixedPoint_of_contractingWith`,
  `PaperLib.DaftardarJafari.dist_djmPartialSum_succ_fixedPoint_le`,
  `PaperLib.DaftardarJafari.hasSum_djmTerm_fixedPoint_of_contractingWith`,
  `PaperLib.DaftardarJafari.existsUnique_hasSum_djmTerm_of_contractingWith`,
  `PaperLib.DaftardarJafari.existsUnique_hasSum_djmTerm_of_opNorm_add_lipschitz_lt_one`,
  `PaperLib.DaftardarJafari.existsUnique_mem_hasSum_djmTerm_of_mapsTo`: Banach contraction
  existence, uniqueness, unconditional summability `HasSum (djmTerm f L N) c*`, partial-sum
  convergence, term decay, and quantitative a priori metric and Banach-norm error bounds, both
  globally and on closed forward-invariant subsets.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace PaperLib.DaftardarJafari

/-! ### 1. Daftardar–Jafari Decomposition Sequence and Truncated Partial Sums -/

section SequenceDefs

variable {E : Type*} [AddCommGroup E]

/-- The $m$-th Daftardar–Jafari decomposition term $c_m$ for the functional equation
$c = f + L(c) + N(c)$ on an additive commutative group $E$, defined recursively by $c_0 = f$,
$c_1 = L(c_0) + N(c_0)$, and
$c_{m + 2} = L(c_{m + 1}) + \bigl(N(\sum_{j = 0}^{m + 1} c_j) - N(\sum_{j = 0}^{m} c_j)\bigr)$. -/
@[expose] def djmTerm (f : E) (L N : E → E) : ℕ → E
  | 0 => f
  | 1 => L (djmTerm f L N 0) + N (djmTerm f L N 0)
  | m + 2 =>
    L (djmTerm f L N (m + 1)) +
      (N (∑ j ∈ (Finset.range (m + 2)).attach, djmTerm f L N j.1) -
        N (∑ j ∈ (Finset.range (m + 1)).attach, djmTerm f L N j.1))
termination_by k => k
decreasing_by
  all_goals
    try have hj := Finset.mem_range.mp j.2
    omega

/-- Initial-term identity $c_0 = f$ for `PaperLib.DaftardarJafari.djmTerm`. -/
@[simp, grind =]
theorem djmTerm_zero (f : E) (L N : E → E) :
    djmTerm f L N 0 = f := by
  rw [djmTerm]

/-- The $m$-th nonlinear Daftardar–Jafari increment $G_m$ associated with $c = f + L(c) + N(c)$,
given by $G_0 = N(c_0)$ and
$G_{m + 1} = N(\sum_{j = 0}^{m + 1} c_j) - N(\sum_{j = 0}^{m} c_j)$. -/
@[expose] def djmNonlinTerm (f : E) (L N : E → E) : ℕ → E
  | 0 => N (djmTerm f L N 0)
  | m + 1 =>
    N (∑ j ∈ Finset.range (m + 2), djmTerm f L N j) -
      N (∑ j ∈ Finset.range (m + 1), djmTerm f L N j)

/-- Case-split definitional equation for `PaperLib.DaftardarJafari.djmNonlinTerm`. -/
theorem djmNonlinTerm_def (f : E) (L N : E → E) (m : ℕ) :
    djmNonlinTerm f L N m =
      match m with
      | 0 => N (djmTerm f L N 0)
      | k + 1 =>
        N (∑ j ∈ Finset.range (k + 2), djmTerm f L N j) -
          N (∑ j ∈ Finset.range (k + 1), djmTerm f L N j) := by
  cases m <;> rfl

/-- Initial nonlinear increment expressed via $c_0$: $G_0 = N(c_0)$. -/
theorem djmNonlinTerm_zero_eq_apply_djmTerm (f : E) (L N : E → E) :
    djmNonlinTerm f L N 0 = N (djmTerm f L N 0) :=
  rfl

/-- Initial nonlinear increment $G_0 = N(f)$. -/
@[simp, grind =]
theorem djmNonlinTerm_zero (f : E) (L N : E → E) :
    djmNonlinTerm f L N 0 = N f := by
  rw [djmNonlinTerm, djmTerm_zero]

/-- Higher-order nonlinear increment formula
$G_{m + 1} = N(\sum_{j = 0}^{m + 1} c_j) - N(\sum_{j = 0}^{m} c_j)$. -/
@[simp, grind =]
theorem djmNonlinTerm_succ (f : E) (L N : E → E) (m : ℕ) :
    djmNonlinTerm f L N (m + 1) =
      N (∑ j ∈ Finset.range (m + 2), djmTerm f L N j) -
        N (∑ j ∈ Finset.range (m + 1), djmTerm f L N j) :=
  rfl

/-- Recursive step equation $c_{m + 1} = L(c_m) + G_m$ for `PaperLib.DaftardarJafari.djmTerm`. -/
@[simp, grind =]
theorem djmTerm_succ (f : E) (L N : E → E) (m : ℕ) :
    djmTerm f L N (m + 1) = L (djmTerm f L N m) + djmNonlinTerm f L N m := by
  cases m with
  | zero => simp [djmTerm]
  | succ k =>
    rw [djmTerm]
    simp only [Finset.sum_attach, djmNonlinTerm_succ]

/-- Case-split definitional characterization of `PaperLib.DaftardarJafari.djmTerm` in terms of
`PaperLib.DaftardarJafari.djmNonlinTerm`. -/
theorem djmTerm_def (f : E) (L N : E → E) (m : ℕ) :
    djmTerm f L N m =
      match m with
      | 0 => f
      | k + 1 => L (djmTerm f L N k) + djmNonlinTerm f L N k := by
  cases m with
  | zero => exact djmTerm_zero f L N
  | succ k => exact djmTerm_succ f L N k

/-- First-order term identity $c_1 = L(f) + N(f)$. -/
theorem djmTerm_one (f : E) (L N : E → E) :
    djmTerm f L N 1 = L f + N f := by
  simp

/-- The $k$-term Daftardar–Jafari partial sum $S_k = \sum_{i = 0}^{k - 1} c_i$. -/
@[expose] def djmPartialSum (f : E) (L N : E → E) (k : ℕ) : E :=
  ∑ i ∈ Finset.range k, djmTerm f L N i

/-- Definitional expansion of `PaperLib.DaftardarJafari.djmPartialSum`. -/
theorem djmPartialSum_def (f : E) (L N : E → E) (k : ℕ) :
    djmPartialSum f L N k = ∑ i ∈ Finset.range k, djmTerm f L N i :=
  rfl

/-- Empty-sum identity $S_0 = 0$. -/
@[simp, grind =]
theorem djmPartialSum_zero (f : E) (L N : E → E) :
    djmPartialSum f L N 0 = 0 :=
  Finset.sum_range_zero _

/-- Step identity $S_{k + 1} = S_k + c_k$ for `PaperLib.DaftardarJafari.djmPartialSum`. -/
@[simp, grind =]
theorem djmPartialSum_succ (f : E) (L N : E → E) (k : ℕ) :
    djmPartialSum f L N (k + 1) = djmPartialSum f L N k + djmTerm f L N k :=
  Finset.sum_range_succ _ k

/-- One-term partial sum identity $S_1 = f$. -/
theorem djmPartialSum_one (f : E) (L N : E → E) :
    djmPartialSum f L N 1 = f := by
  simp

/-- Consecutive partial-sum difference $S_{k + 1} - S_k = c_k$. -/
@[grind =]
theorem djmPartialSum_sub_djmPartialSum (f : E) (L N : E → E) (k : ℕ) :
    djmPartialSum f L N (k + 1) - djmPartialSum f L N k = djmTerm f L N k := by
  rw [djmPartialSum_succ, add_sub_cancel_left]

/-- The $n$-indexed Daftardar–Jafari partial sum $\Phi_n = \sum_{m = 0}^{n} c_m = S_{n + 1}$. -/
@[expose] def djmPartialSumAdd (f : E) (L N : E → E) (n : ℕ) : E :=
  ∑ m ∈ Finset.range (n + 1), djmTerm f L N m

/-- Definitional expansion of `PaperLib.DaftardarJafari.djmPartialSumAdd`. -/
theorem djmPartialSumAdd_def (f : E) (L N : E → E) (n : ℕ) :
    djmPartialSumAdd f L N n = ∑ m ∈ Finset.range (n + 1), djmTerm f L N m :=
  rfl

/-- Exact bridge $\Phi_n = S_{n + 1}$ between the two partial-sum indexing conventions. -/
theorem djmPartialSumAdd_eq_djmPartialSum_succ (f : E) (L N : E → E) (n : ℕ) :
    djmPartialSumAdd f L N n = djmPartialSum f L N (n + 1) :=
  rfl

/-- Zeroth $n$-indexed partial sum $\Phi_0 = f$. -/
@[simp, grind =]
theorem djmPartialSumAdd_zero (f : E) (L N : E → E) :
    djmPartialSumAdd f L N 0 = f := by
  simp [djmPartialSumAdd]

/-- Step identity $\Phi_{n + 1} = \Phi_n + c_{n + 1}$ for
`PaperLib.DaftardarJafari.djmPartialSumAdd`. -/
@[simp, grind =]
theorem djmPartialSumAdd_succ (f : E) (L N : E → E) (n : ℕ) :
    djmPartialSumAdd f L N (n + 1) = djmPartialSumAdd f L N n + djmTerm f L N (n + 1) :=
  Finset.sum_range_succ _ (n + 1)

/-- Consecutive difference $\Phi_{n + 1} - \Phi_n = c_{n + 1}$. -/
@[grind =]
theorem djmPartialSumAdd_sub_djmPartialSumAdd (f : E) (L N : E → E) (n : ℕ) :
    djmPartialSumAdd f L N (n + 1) - djmPartialSumAdd f L N n = djmTerm f L N (n + 1) := by
  rw [djmPartialSumAdd_succ, add_sub_cancel_left]

/-- Nonlinear increment $G_{m + 1}$ expressed via $k$-term partial sums:
$G_{m + 1} = N(S_{m + 2}) - N(S_{m + 1})$. -/
theorem djmNonlinTerm_succ_eq_sub_djmPartialSum (f : E) (L N : E → E) (m : ℕ) :
    djmNonlinTerm f L N (m + 1) =
      N (djmPartialSum f L N (m + 2)) - N (djmPartialSum f L N (m + 1)) :=
  rfl

/-- Nonlinear increment $G_{m + 1}$ expressed via $n$-indexed partial sums:
$G_{m + 1} = N(\Phi_{m + 1}) - N(\Phi_m)$. -/
theorem djmNonlinTerm_succ_eq_sub_djmPartialSumAdd (f : E) (L N : E → E) (m : ℕ) :
    djmNonlinTerm f L N (m + 1) =
      N (djmPartialSumAdd f L N (m + 1)) - N (djmPartialSumAdd f L N m) :=
  rfl

/-- Uniqueness of the Daftardar–Jafari sequence: any sequence $a : \mathbb{N} \to E$ satisfying
the defining DJM recurrence coincides termwise with `PaperLib.DaftardarJafari.djmTerm`. -/
theorem djmTerm_eq_of_rec {f : E} {L N : E → E} {a : ℕ → E}
    (ha0 : a 0 = f)
    (ha1 : a 1 = L (a 0) + N (a 0))
    (hasucc : ∀ m : ℕ, a (m + 2) = L (a (m + 1)) +
      (N (∑ j ∈ Finset.range (m + 2), a j) - N (∑ j ∈ Finset.range (m + 1), a j))) :
    ∀ m : ℕ, a m = djmTerm f L N m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rw [ha0, djmTerm_zero]
    | 1 => rw [ha1, ha0, djmTerm_one]
    | m + 2 =>
      have hsum2 : ∑ j ∈ Finset.range (m + 2), a j =
          ∑ j ∈ Finset.range (m + 2), djmTerm f L N j :=
        Finset.sum_congr rfl fun j hj ↦ ih j (Finset.mem_range.mp hj)
      have hsum1 : ∑ j ∈ Finset.range (m + 1), a j =
          ∑ j ∈ Finset.range (m + 1), djmTerm f L N j :=
        Finset.sum_congr rfl fun j hj ↦ ih j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
      rw [hasucc m, ih (m + 1) (Nat.lt_succ_self _), hsum2, hsum1, djmTerm_succ f L N (m + 1),
        djmNonlinTerm_succ]

end SequenceDefs

/-! ### 2. Telescoping, Picard Reduction, Linear Specialization, and Continuity Closure -/

section TelescopingAndPicard

variable {E : Type*} [AddCommGroup E]

/-- **Nonlinear telescoping identity.** Without any additivity assumption on $L$ or $N$,
$\sum_{i = 0}^{n} G_i = N(S_{n + 1})$ for every $n \ge 0$. -/
theorem sum_djmNonlinTerm (f : E) (L N : E → E) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), djmNonlinTerm f L N i = N (djmPartialSum f L N (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, djmNonlinTerm_succ_eq_sub_djmPartialSum, add_sub_cancel]

/-- Nonlinear telescoping identity in $\Phi_n$ indexing: $\sum_{i = 0}^{n} G_i = N(\Phi_n)$. -/
theorem sum_djmNonlinTerm_eq_djmPartialSumAdd (f : E) (L N : E → E) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), djmNonlinTerm f L N i = N (djmPartialSumAdd f L N n) :=
  sum_djmNonlinTerm f L N n

/-- Unconditional partial-sum decomposition before assuming additivity of $L$:
$S_{n + 2} = f + \sum_{i = 0}^{n} L(c_i) + N(S_{n + 1})$ for all $n \ge 0$. -/
theorem djmPartialSum_add_two_eq_add_sum (f : E) (L N : E → E) (n : ℕ) :
    djmPartialSum f L N (n + 2) =
      f + ∑ i ∈ Finset.range (n + 1), L (djmTerm f L N i) + N (djmPartialSum f L N (n + 1)) := by
  induction n with
  | zero =>
    simp [add_assoc]
  | succ k ih =>
    calc djmPartialSum f L N (k + 3)
        = djmPartialSum f L N (k + 2) +
            (L (djmTerm f L N (k + 1)) +
              (N (djmPartialSum f L N (k + 2)) - N (djmPartialSum f L N (k + 1)))) := by
          rw [djmPartialSum_succ, djmTerm_succ, djmNonlinTerm_succ_eq_sub_djmPartialSum]
      _ = (f + ∑ i ∈ Finset.range (k + 1), L (djmTerm f L N i) +
            N (djmPartialSum f L N (k + 1))) +
            (L (djmTerm f L N (k + 1)) +
              (N (djmPartialSum f L N (k + 2)) - N (djmPartialSum f L N (k + 1)))) := by
          nth_rw 1 [ih]
      _ = f + (∑ i ∈ Finset.range (k + 1), L (djmTerm f L N i) + L (djmTerm f L N (k + 1))) +
            N (djmPartialSum f L N (k + 2)) := by
          abel
      _ = f + ∑ i ∈ Finset.range (k + 2), L (djmTerm f L N i) +
            N (djmPartialSum f L N (k + 2)) := by
          rw [← Finset.sum_range_succ]

/-- An additive map between additive commutative groups preserves zero. -/
theorem map_zero_of_map_add {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    {L : F → G} (hL : ∀ x y : F, L (x + y) = L x + L y) :
    L 0 = 0 := by
  have h := hL 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero (L 0)).symm)

/-- An additive map between additive commutative groups preserves subtraction. -/
theorem map_sub_of_map_add {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    {L : F → G} (hL : ∀ x y : F, L (x + y) = L x + L y) (x y : F) :
    L (x - y) = L x - L y := by
  let L_hom : F →+ G := ⟨⟨L, map_zero_of_map_add hL⟩, hL⟩
  exact map_sub L_hom x y

/-- Additivity of $L$ commutes with finite DJM partial sums:
$\sum_{i = 0}^{k - 1} L(c_i) = L(S_k)$ for all $k \ge 0$. -/
theorem sum_apply_djmTerm_eq {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (k : ℕ) :
    ∑ i ∈ Finset.range k, L (djmTerm f L N i) = L (djmPartialSum f L N k) := by
  let L_hom : E →+ E := ⟨⟨L, map_zero_of_map_add hL⟩, hL⟩
  exact (map_sum L_hom (djmTerm f L N) (Finset.range k)).symm

/-- Additivity of $L$ commutes with $(n + 1)$-term DJM partial sums:
$\sum_{i = 0}^{n} L(c_i) = L(S_{n + 1})$. -/
theorem sum_apply_djmTerm_succ_eq {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), L (djmTerm f L N i) = L (djmPartialSum f L N (n + 1)) :=
  sum_apply_djmTerm_eq hL (n + 1)

/-- When $L$ is additive, $S_{n + 2} = f + L(S_{n + 1}) + N(S_{n + 1})$ for all $n \ge 0$. -/
theorem djmPartialSum_add_two {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSum f L N (n + 2) =
      f + L (djmPartialSum f L N (n + 1)) + N (djmPartialSum f L N (n + 1)) := by
  rw [djmPartialSum_add_two_eq_add_sum, sum_apply_djmTerm_succ_eq hL]

/-- **Picard step identity for $k$-term partial sums.** When $L$ is additive,
$S_{n + 1} = f + L(S_n) + N(S_n)$ for all $n \ge 1$. -/
theorem djmPartialSum_succ_of_one_le {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) {n : ℕ} (hn : 1 ≤ n) :
    djmPartialSum f L N (n + 1) =
      f + L (djmPartialSum f L N n) + N (djmPartialSum f L N n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact djmPartialSum_add_two hL m

/-- **Picard step identity for $n$-indexed partial sums.** When $L$ is additive,
$\Phi_{n + 1} = f + L(\Phi_n) + N(\Phi_n)$ for all $n \ge 0$. -/
theorem djmPartialSumAdd_succ_eq {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSumAdd f L N (n + 1) =
      f + L (djmPartialSumAdd f L N n) + N (djmPartialSumAdd f L N n) :=
  djmPartialSum_add_two hL n

/-- **Fixed-point residual identity.** When $L$ is additive,
$S_{n + 1} - (f + L(S_{n + 1}) + N(S_{n + 1})) = -c_{n + 1}$ for all $n \ge 0$. -/
theorem djmPartialSum_sub_picard_eq_neg_djmTerm {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSum f L N (n + 1) -
        (f + L (djmPartialSum f L N (n + 1)) + N (djmPartialSum f L N (n + 1))) =
      -djmTerm f L N (n + 1) := by
  rw [← djmPartialSum_add_two hL n, djmPartialSum_succ f L N (n + 1)]
  abel

/-- **Expanded fixed-point residual identity.** When $L$ is additive,
$S_{n + 1} - (f + L(S_{n + 1}) + N(S_{n + 1})) = -(L(c_n) + G_n)$ for all $n \ge 0$. -/
theorem djmPartialSum_sub_picard {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSum f L N (n + 1) -
        (f + L (djmPartialSum f L N (n + 1)) + N (djmPartialSum f L N (n + 1))) =
      -(L (djmTerm f L N n) + djmNonlinTerm f L N n) := by
  rw [djmPartialSum_sub_picard_eq_neg_djmTerm hL n, djmTerm_succ]

/-- Residual identity in $\Phi_n$ indexing:
$\Phi_n - (f + L(\Phi_n) + N(\Phi_n)) = -c_{n + 1}$. -/
theorem djmPartialSumAdd_sub_picard_eq_neg_djmTerm {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSumAdd f L N n -
        (f + L (djmPartialSumAdd f L N n) + N (djmPartialSumAdd f L N n)) =
      -djmTerm f L N (n + 1) :=
  djmPartialSum_sub_picard_eq_neg_djmTerm hL n

/-- **Exact Picard iterate coincidence.** When $L$ is additive, the $(n + 1)$-term DJM partial sum
$S_{n + 1}$ coincides with the $n$-th Picard iterate $(u \mapsto f + L(u) + N(u))^{[n]}(f)$. -/
theorem djmPartialSum_succ_eq_iterate {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSum f L N (n + 1) = (fun u ↦ f + L u + N u)^[n] f := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [djmPartialSum_add_two hL k, ih, iterate_succ_apply']

/-- Exact Picard iterate coincidence in $\Phi_n$ indexing:
$\Phi_n = (u \mapsto f + L(u) + N(u))^{[n]}(f)$ for all $n \ge 0$. -/
theorem djmPartialSumAdd_eq_iterate {f : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y) (n : ℕ) :
    djmPartialSumAdd f L N n = (fun u ↦ f + L u + N u)^[n] f :=
  djmPartialSum_succ_eq_iterate hL n

/-- In the pure linear case $N = 0$, every nonlinear increment vanishes: $G_m = 0$. -/
@[simp, grind =]
theorem djmNonlinTerm_zero_right (f : E) (L : E → E) (m : ℕ) :
    djmNonlinTerm f L 0 m = 0 := by
  cases m <;> simp

/-- **Pure linear specialization.** When $N = 0$, the $m$-th DJM term is the $m$-th operator
iterate $c_m = L^{[m]}(f)$. -/
@[simp, grind =]
theorem djmTerm_zero_right (f : E) (L : E → E) (m : ℕ) :
    djmTerm f L 0 m = L^[m] f := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [djmTerm_succ, djmNonlinTerm_zero_right, add_zero, ih, iterate_succ_apply']

/-- When $N = 0$, $S_k = \sum_{m = 0}^{k - 1} L^{[m]}(f)$ for all $k \ge 0$. -/
theorem djmPartialSum_zero_right (f : E) (L : E → E) (k : ℕ) :
    djmPartialSum f L 0 k = ∑ m ∈ Finset.range k, L^[m] f := by
  simp [djmPartialSum_def]

/-- When $N = 0$, $\Phi_n = S_{n + 1} = \sum_{m = 0}^{n} L^{[m]}(f)$ for all $n \ge 0$. -/
theorem djmPartialSumAdd_zero_right (f : E) (L : E → E) (n : ℕ) :
    djmPartialSumAdd f L 0 n = ∑ m ∈ Finset.range (n + 1), L^[m] f := by
  simp [djmPartialSumAdd_def]

end TelescopingAndPicard

section ContinuityClosure

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E]

/-- Convergence of $k$-term partial sums $S_k \to c$ is equivalent to convergence of $n$-indexed
partial sums $\Phi_n \to c$. -/
theorem tendsto_djmPartialSum_iff_tendsto_djmPartialSumAdd
    {f c : E} {L N : E → E} :
    Tendsto (djmPartialSum f L N) atTop (𝓝 c) ↔
      Tendsto (djmPartialSumAdd f L N) atTop (𝓝 c) :=
  (tendsto_add_atTop_iff_nat 1).symm

/-- **Term decay under partial-sum convergence.** In a topological additive group, if $S_n \to c$,
then $c_n \to 0$. -/
theorem tendsto_djmTerm_zero_of_tendsto_djmPartialSum [IsTopologicalAddGroup E]
    {f c : E} {L N : E → E}
    (hS : Tendsto (djmPartialSum f L N) atTop (𝓝 c)) :
    Tendsto (djmTerm f L N) atTop (𝓝 0) := by
  have hS1 : Tendsto (fun n ↦ djmPartialSum f L N (n + 1)) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).mpr hS
  have hsub : Tendsto (fun n ↦ djmPartialSum f L N (n + 1) - djmPartialSum f L N n) atTop
      (𝓝 (c - c)) :=
    hS1.sub hS
  simpa only [djmPartialSum_sub_djmPartialSum, sub_self] using hsub

/-- **Topological continuity closure.** In a Hausdorff topological additive group $E$, if $L$ is
additive and continuous, $N$ is continuous, and $S_n \to c$, then $c = f + L(c) + N(c)$. -/
theorem eq_add_of_tendsto_djmPartialSum [IsTopologicalAddGroup E] [T2Space E]
    {f c : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hLc : Continuous L) (hNc : Continuous N)
    (hS : Tendsto (djmPartialSum f L N) atTop (𝓝 c)) :
    c = f + L c + N c := by
  have hS1 : Tendsto (fun n ↦ djmPartialSum f L N (n + 1)) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).mpr hS
  have hS2 : Tendsto (fun n ↦ djmPartialSum f L N (n + 2)) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 2).mpr hS
  have hRHS : Tendsto
      (fun n ↦ f + L (djmPartialSum f L N (n + 1)) + N (djmPartialSum f L N (n + 1)))
      atTop (𝓝 (f + L c + N c)) :=
    ((tendsto_const_nhds.add (hLc.tendsto c |>.comp hS1)).add (hNc.tendsto c |>.comp hS1))
  have heq : (fun n ↦ djmPartialSum f L N (n + 2)) =
      fun n ↦ f + L (djmPartialSum f L N (n + 1)) + N (djmPartialSum f L N (n + 1)) :=
    funext (djmPartialSum_add_two hL)
  exact tendsto_nhds_unique hS2 (heq ▸ hRHS)

/-- Unconditional-sum specialization of continuity closure: if `HasSum (djmTerm f L N) c` in a
Hausdorff topological additive group with continuous additive $L$ and continuous $N$, then
$c = f + L(c) + N(c)$. -/
theorem eq_add_of_hasSum_djmTerm [IsTopologicalAddGroup E] [T2Space E]
    {f c : E} {L N : E → E}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hLc : Continuous L) (hNc : Continuous N)
    (hc : HasSum (djmTerm f L N) c) :
    c = f + L c + N c :=
  eq_add_of_tendsto_djmPartialSum hL hLc hNc hc.tendsto_sum_nat

end ContinuityClosure

/-! ### 3. Banach Fixed-Point Convergence and Quantitative Error Bounds -/

section MetricContraction

variable {E : Type*} [AddCommGroup E] [MetricSpace E] [CompleteSpace E]

/-- Existence and uniqueness of a solution $c^* = f + L(c^*) + N(c^*)$ on a complete metric
additive group when $u \mapsto f + L(u) + N(u)$ is $\kappa$-contractive ($\kappa < 1$). -/
theorem existsUnique_fixedPoint_of_contractingWith
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    ∃! cStar : E, cStar = f + L cStar + N cStar := by
  refine ⟨hT.fixedPoint (fun u ↦ f + L u + N u), hT.fixedPoint_isFixedPt.symm, fun u hu ↦ ?_⟩
  exact hT.fixedPoint_unique (show IsFixedPt (fun v ↦ f + L v + N v) u from hu.symm)

/-- Convergence of the $n$-indexed DJM partial sums $\Phi_n$ to the Banach fixed point on a
complete metric additive group when $L$ is additive. -/
theorem tendsto_djmPartialSumAdd_fixedPoint
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    Tendsto (djmPartialSumAdd f L N) atTop (𝓝 (hT.fixedPoint (fun u ↦ f + L u + N u))) := by
  simpa only [← djmPartialSumAdd_eq_iterate hL] using hT.tendsto_iterate_fixedPoint f

/-- Convergence of the $k$-term DJM partial sums $S_k$ to the Banach fixed point on a complete
metric additive group when $L$ is additive. -/
theorem tendsto_djmPartialSum_fixedPoint
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    Tendsto (djmPartialSum f L N) atTop (𝓝 (hT.fixedPoint (fun u ↦ f + L u + N u))) :=
  tendsto_djmPartialSum_iff_tendsto_djmPartialSumAdd.mpr
    (tendsto_djmPartialSumAdd_fixedPoint hL hT)

/-- **Quantitative a priori metric error bound** for $(n + 1)$-term DJM partial sums:
$\mathrm{dist}(S_{n + 1}, c^*) \le \frac{\kappa^n}{1 - \kappa} \mathrm{dist}(f, T(f))$. -/
theorem dist_djmPartialSum_succ_fixedPoint_le
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) (n : ℕ) :
    dist (djmPartialSum f L N (n + 1)) (hT.fixedPoint (fun u ↦ f + L u + N u)) ≤
      (κ : ℝ) ^ n / (1 - (κ : ℝ)) * dist f (f + L f + N f) := by
  rw [djmPartialSum_succ_eq_iterate hL n]
  exact (hT.apriori_dist_iterate_fixedPoint_le f n).trans_eq (by ring)

/-- Quantitative a priori metric error bound in $\Phi_n$ indexing. -/
theorem dist_djmPartialSumAdd_fixedPoint_le
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) (n : ℕ) :
    dist (djmPartialSumAdd f L N n) (hT.fixedPoint (fun u ↦ f + L u + N u)) ≤
      (κ : ℝ) ^ n / (1 - (κ : ℝ)) * dist f (f + L f + N f) :=
  dist_djmPartialSum_succ_fixedPoint_le hL hT n

/-- Residual/term decay $c_n \to 0$ on a complete metric topological additive group under Banach
contraction. -/
theorem tendsto_djmTerm_zero_of_contractingWith [IsTopologicalAddGroup E]
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    Tendsto (djmTerm f L N) atTop (𝓝 0) :=
  tendsto_djmTerm_zero_of_tendsto_djmPartialSum (tendsto_djmPartialSum_fixedPoint hL hT)

end MetricContraction

section BanachContraction

variable {E : Type*} [NormedAddCommGroup E]

/-- Geometric decay bound $\|c_{n + 1}\| \le \kappa^n \|L(f) + N(f)\|$ on individual DJM terms in
a normed additive group. -/
theorem norm_djmTerm_succ_le_of_contractingWith
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) (n : ℕ) :
    ‖djmTerm f L N (n + 1)‖ ≤ (κ : ℝ) ^ n * ‖L f + N f‖ := by
  have hdist : dist f (f + L f + N f) = ‖L f + N f‖ := by
    rw [dist_comm, dist_eq_norm, add_assoc, add_sub_cancel_left]
  calc ‖djmTerm f L N (n + 1)‖
      = ‖djmPartialSum f L N (n + 2) - djmPartialSum f L N (n + 1)‖ := by
        rw [djmPartialSum_sub_djmPartialSum]
    _ = dist ((fun u ↦ f + L u + N u)^[n] f) ((fun u ↦ f + L u + N u)^[n + 1] f) := by
        rw [← djmPartialSum_succ_eq_iterate hL n, ← djmPartialSum_succ_eq_iterate hL (n + 1),
          dist_comm, dist_eq_norm]
    _ ≤ dist f (f + L f + N f) * (κ : ℝ) ^ n :=
        hT.toLipschitzWith.dist_iterate_succ_le_geometric f n
    _ = (κ : ℝ) ^ n * ‖L f + N f‖ := by
        rw [hdist, mul_comm]

/-- Absolute (norm) summability $\sum_{m = 0}^{\infty} \|c_m\| < \infty$ of the DJM series under
$\kappa$-contraction. -/
theorem summable_norm_djmTerm_of_contractingWith
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    Summable (fun m ↦ ‖djmTerm f L N m‖) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_djmTerm_succ_le_of_contractingWith hL hT) ?_
  exact (summable_geometric_of_lt_one κ.coe_nonneg hT.1).mul_right ‖L f + N f‖

/-- Unconditional summability `HasSum (djmTerm f L N) c*` of the DJM series to the unique Banach
fixed point $c^*$. -/
theorem hasSum_djmTerm_fixedPoint_of_contractingWith [CompleteSpace E]
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    HasSum (djmTerm f L N) (hT.fixedPoint (fun u ↦ f + L u + N u)) := by
  have hsum : Summable (djmTerm f L N) :=
    (summable_norm_djmTerm_of_contractingWith hL hT).of_norm
  have hlim : Tendsto (djmPartialSum f L N) atTop (𝓝 (∑' m, djmTerm f L N m)) :=
    hsum.hasSum.tendsto_sum_nat
  have heq : ∑' m, djmTerm f L N m = hT.fixedPoint (fun u ↦ f + L u + N u) :=
    tendsto_nhds_unique hlim (tendsto_djmPartialSum_fixedPoint hL hT)
  exact heq ▸ hsum.hasSum

/-- **Quantitative Banach-norm a priori error bound:**
$\|S_{n + 1} - c^*\| \le \frac{\kappa^n}{1 - \kappa} \|L(f) + N(f)\|$ for all $n \ge 0$. -/
theorem norm_djmPartialSum_succ_sub_fixedPoint_le [CompleteSpace E]
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) (n : ℕ) :
    ‖djmPartialSum f L N (n + 1) - hT.fixedPoint (fun u ↦ f + L u + N u)‖ ≤
      (κ : ℝ) ^ n / (1 - (κ : ℝ)) * ‖L f + N f‖ := by
  have hdist : dist f (f + L f + N f) = ‖L f + N f‖ := by
    rw [dist_comm, dist_eq_norm, add_assoc, add_sub_cancel_left]
  rw [← dist_eq_norm, ← hdist]
  exact dist_djmPartialSum_succ_fixedPoint_le hL hT n

/-- **Banach contraction theorem for the Daftardar–Jafari decomposition.** On a complete normed
additive commutative group $E$, if $L$ is additive and $u \mapsto f + L(u) + N(u)$ is
$\kappa$-contractive ($\kappa < 1$), there exists a unique fixed point $c^* \in E$ to which the
DJM series converges unconditionally with geometric truncation bounds and $c_n \to 0$. -/
theorem existsUnique_hasSum_djmTerm_of_contractingWith [CompleteSpace E]
    {f : E} {L N : E → E} {κ : ℝ≥0}
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hT : ContractingWith κ (fun u ↦ f + L u + N u)) :
    ∃ cStar : E,
      cStar = f + L cStar + N cStar ∧
      (∀ u : E, u = f + L u + N u → u = cStar) ∧
      Tendsto (djmPartialSum f L N) atTop (𝓝 cStar) ∧
      HasSum (djmTerm f L N) cStar ∧
      Tendsto (djmTerm f L N) atTop (𝓝 0) ∧
      ∀ n : ℕ, ‖djmPartialSum f L N (n + 1) - cStar‖ ≤
        (κ : ℝ) ^ n / (1 - (κ : ℝ)) * ‖L f + N f‖ := by
  refine ⟨hT.fixedPoint (fun u ↦ f + L u + N u), hT.fixedPoint_isFixedPt.symm,
    fun u hu ↦ hT.fixedPoint_unique (show IsFixedPt _ u from hu.symm),
    tendsto_djmPartialSum_fixedPoint hL hT,
    hasSum_djmTerm_fixedPoint_of_contractingWith hL hT,
    tendsto_djmTerm_zero_of_contractingWith hL hT,
    norm_djmPartialSum_succ_sub_fixedPoint_le hL hT⟩

/-- **Localized Banach contraction on closed forward-invariant subsets.** If $D \subseteq E$ is
closed with $f \in D$, $L$ is additive on $E$, $T(u) = f + L(u) + N(u)$ maps $D$ into $D$, and
$T|_D$ is $\kappa$-contractive ($\kappa < 1$), then $\Phi_n = S_{n + 1} \in D$ for all $n \ge 0$,
and the DJM series converges unconditionally to the unique solution $c^* \in D$ with geometric
truncation bounds. -/
theorem existsUnique_mem_hasSum_djmTerm_of_mapsTo [CompleteSpace E]
    {f : E} {L N : E → E} {D : Set E} {κ : ℝ≥0}
    (hD : IsClosed D) (hfD : f ∈ D)
    (hL : ∀ x y : E, L (x + y) = L x + L y)
    (hsT : MapsTo (fun u ↦ f + L u + N u) D D)
    (hT : ContractingWith κ (hsT.restrict (fun u ↦ f + L u + N u) D D)) :
    (∀ n : ℕ, djmPartialSumAdd f L N n ∈ D) ∧
    ∃ cStar ∈ D,
      cStar = f + L cStar + N cStar ∧
      (∀ u ∈ D, u = f + L u + N u → u = cStar) ∧
      Tendsto (djmPartialSum f L N) atTop (𝓝 cStar) ∧
      HasSum (djmTerm f L N) cStar ∧
      Tendsto (djmTerm f L N) atTop (𝓝 0) ∧
      ∀ n : ℕ, ‖djmPartialSum f L N (n + 1) - cStar‖ ≤
        (κ : ℝ) ^ n / (1 - (κ : ℝ)) * ‖L f + N f‖ := by
  let T : E → E := fun u ↦ f + L u + N u
  have hmem : ∀ n : ℕ, djmPartialSumAdd f L N n ∈ D := by
    intro n
    rw [djmPartialSumAdd_eq_iterate hL n]
    exact hsT.iterate n hfD
  have hcompD : CompleteSpace D := hD.isComplete.completeSpace_coe
  let x₀ : D := ⟨f, hfD⟩
  have hneD : Nonempty D := ⟨x₀⟩
  let yStar : D := hT.fixedPoint (hsT.restrict T D D)
  let cStar : E := yStar.1
  have hcD : cStar ∈ D := yStar.2
  have hcFix : cStar = f + L cStar + N cStar :=
    (congrArg Subtype.val hT.fixedPoint_isFixedPt).symm
  have huniq : ∀ u ∈ D, u = f + L u + N u → u = cStar := by
    intro u huD huEq
    have huFix : IsFixedPt (hsT.restrict T D D) ⟨u, huD⟩ := Subtype.ext huEq.symm
    exact congrArg Subtype.val (hT.fixedPoint_unique huFix)
  have hdist0 : dist x₀ (hsT.restrict T D D x₀) = ‖L f + N f‖ := by
    change dist f (f + L f + N f) = ‖L f + N f‖
    rw [dist_comm, dist_eq_norm, add_assoc, add_sub_cancel_left]
  have hval_iter : ∀ n : ℕ, ((hsT.restrict T D D)^[n] x₀ : E) = djmPartialSum f L N (n + 1) := by
    intro n
    rw [MapsTo.coe_iterate_restrict, djmPartialSum_succ_eq_iterate hL n]
  have hTendstoAdd : Tendsto (djmPartialSumAdd f L N) atTop (𝓝 cStar) := by
    have hsub := (continuous_subtype_val.tendsto yStar).comp (hT.tendsto_iterate_fixedPoint x₀)
    exact hsub.congr fun n ↦ hval_iter n
  have hTendsto : Tendsto (djmPartialSum f L N) atTop (𝓝 cStar) :=
    tendsto_djmPartialSum_iff_tendsto_djmPartialSumAdd.mpr hTendstoAdd
  have hterm_le : ∀ n : ℕ, ‖djmTerm f L N (n + 1)‖ ≤ (κ : ℝ) ^ n * ‖L f + N f‖ := by
    intro n
    have hstep_eq : ‖djmPartialSum f L N (n + 2) - djmPartialSum f L N (n + 1)‖ =
        dist ((hsT.restrict T D D)^[n] x₀) ((hsT.restrict T D D)^[n + 1] x₀) := by
      rw [Subtype.dist_eq, hval_iter n, hval_iter (n + 1), dist_comm, dist_eq_norm]
    calc ‖djmTerm f L N (n + 1)‖
        = ‖djmPartialSum f L N (n + 2) - djmPartialSum f L N (n + 1)‖ := by
          rw [djmPartialSum_sub_djmPartialSum]
      _ = dist ((hsT.restrict T D D)^[n] x₀) ((hsT.restrict T D D)^[n + 1] x₀) := hstep_eq
      _ ≤ dist x₀ (hsT.restrict T D D x₀) * (κ : ℝ) ^ n :=
          hT.toLipschitzWith.dist_iterate_succ_le_geometric x₀ n
      _ = (κ : ℝ) ^ n * ‖L f + N f‖ := by rw [hdist0, mul_comm]
  have hsum_norm : Summable (fun m ↦ ‖djmTerm f L N m‖) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      ((summable_geometric_of_lt_one κ.coe_nonneg hT.1).mul_right ‖L f + N f‖)
  have hHasSum : HasSum (djmTerm f L N) cStar := by
    have hs := hsum_norm.of_norm
    have heq := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hTendsto
    exact heq ▸ hs.hasSum
  have hErr : ∀ n : ℕ, ‖djmPartialSum f L N (n + 1) - cStar‖ ≤
      (κ : ℝ) ^ n / (1 - (κ : ℝ)) * ‖L f + N f‖ := by
    intro n
    have hnorm_eq : ‖djmPartialSum f L N (n + 1) - cStar‖ =
        dist ((hsT.restrict T D D)^[n] x₀) yStar := by
      rw [Subtype.dist_eq, hval_iter n, dist_eq_norm]
    calc ‖djmPartialSum f L N (n + 1) - cStar‖
        = dist ((hsT.restrict T D D)^[n] x₀) yStar := hnorm_eq
      _ ≤ dist x₀ (hsT.restrict T D D x₀) * (κ : ℝ) ^ n / (1 - (κ : ℝ)) :=
          hT.apriori_dist_iterate_fixedPoint_le x₀ n
      _ = (κ : ℝ) ^ n / (1 - (κ : ℝ)) * ‖L f + N f‖ := by rw [hdist0]; ring
  exact ⟨hmem, cStar, hcD, hcFix, huniq, hTendsto, hHasSum,
    tendsto_djmTerm_zero_of_tendsto_djmPartialSum hTendsto, hErr⟩

end BanachContraction

section BoundedLinearPlusLipschitz

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If $L : E \to_L[\mathbb{k}] E$ is continuous linear and $N : E \to E$ is $K_N$-Lipschitz with
$\|L\| + K_N < 1$, then $u \mapsto f + L(u) + N(u)$ is `ContractingWith (‖L‖₊ + K_N)`. -/
theorem contractingWith_picard_of_opNorm_add_lipschitz_lt_one
    (f : E) (L : E →L[𝕜] E) {N : E → E} {K_N : ℝ≥0}
    (hN : LipschitzWith K_N N) (hκ : ‖L‖ + (K_N : ℝ) < 1) :
    ContractingWith (‖L‖₊ + K_N) (fun u ↦ f + L u + N u) := by
  have hlt : ‖L‖₊ + K_N < 1 := by
    exact_mod_cast hκ
  refine ⟨hlt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  calc dist (f + L u + N u) (f + L v + N v)
      = ‖(L u - L v) + (N u - N v)‖ := by
        rw [dist_eq_norm]
        exact congrArg norm (by abel)
    _ ≤ ‖L u - L v‖ + ‖N u - N v‖ := norm_add_le _ _
    _ ≤ ‖L‖ * ‖u - v‖ + (K_N : ℝ) * ‖u - v‖ := by
        gcongr
        · rw [← map_sub]; exact L.le_opNorm (u - v)
        · rw [← dist_eq_norm, ← dist_eq_norm]; exact hN.dist_le_mul u v
    _ = ((‖L‖₊ + K_N : ℝ≥0) : ℝ) * dist u v := by
        rw [NNReal.coe_add, coe_nnNorm, dist_eq_norm]
        ring

/-- **Banach-space DJM convergence under $\|L\| + K_N < 1$.** When $E$ is a Banach space over
$\mathbb{k}$, $L \in E \to_L[\mathbb{k}] E$, and $N$ is $K_N$-Lipschitz with $\|L\| + K_N < 1$,
the DJM series converges unconditionally to the unique solution $c^* = f + L(c^*) + N(c^*)$ with
explicit geometric error bound. -/
theorem existsUnique_hasSum_djmTerm_of_opNorm_add_lipschitz_lt_one [CompleteSpace E]
    (f : E) (L : E →L[𝕜] E) {N : E → E} {K_N : ℝ≥0}
    (hN : LipschitzWith K_N N) (hκ : ‖L‖ + (K_N : ℝ) < 1) :
    ∃ cStar : E,
      cStar = f + L cStar + N cStar ∧
      (∀ u : E, u = f + L u + N u → u = cStar) ∧
      Tendsto (djmPartialSum f L N) atTop (𝓝 cStar) ∧
      HasSum (djmTerm f L N) cStar ∧
      Tendsto (djmTerm f L N) atTop (𝓝 0) ∧
      ∀ n : ℕ, ‖djmPartialSum f L N (n + 1) - cStar‖ ≤
        (‖L‖ + (K_N : ℝ)) ^ n / (1 - (‖L‖ + (K_N : ℝ))) * ‖L f + N f‖ := by
  have hT := contractingWith_picard_of_opNorm_add_lipschitz_lt_one f L hN hκ
  obtain ⟨cStar, hfix, huniq, hS, hsum, hzero, herr⟩ :=
    existsUnique_hasSum_djmTerm_of_contractingWith L.map_add hT
  refine ⟨cStar, hfix, huniq, hS, hsum, hzero, fun n ↦ ?_⟩
  simpa only [NNReal.coe_add, coe_nnNorm] using herr n

end BoundedLinearPlusLipschitz

end PaperLib.DaftardarJafari
