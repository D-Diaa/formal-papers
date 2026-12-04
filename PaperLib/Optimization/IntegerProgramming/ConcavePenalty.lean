/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Positivity

/-!
# Exact Concave Binary Penalty Equivalence on Polytopes and Binary Knapsacks

Reusable optimization theory for exact concave binary penalty reformulations on binary-vertex
polytopes and time-coupled binary knapsack polytopes (Lucidi–Rinaldi 2010; Rinaldi 2009):

1. **Concave binary penalty (`Optimization.concaveBinaryPenalty`)**: quadratic concave penalty
   $\varphi(u) = \sum_i u_i (1 - u_i)$, vanishing on binary vectors, nonnegative on $[0, 1]^\iota$,
   and strictly positive on $\mathrm{conv}(V) \setminus V$ whenever $V \subseteq \{0, 1\}^\iota$.
2. **Polytope $\ell_1$-distance error bound (`exists_l1_dist_le_mul_concaveBinaryPenalty`)**:
   for any nonempty $V \subseteq \{0, 1\}^\iota$, there exists $C > 0$ such that every
   $u \in \mathrm{conv}(V)$ satisfies $\min_{v \in V} \|u - v\|_1 \le C \varphi(u)$, proved via
   the $\ell_\infty$-open neighborhood $\bigcup_{v \in V} B_\infty(v, 1/2)$ (where
   $|u_i - v_i| \le 2 u_i (1 - u_i)$) and compactness of $\mathrm{conv}(V) \setminus U$.
3. **Exact concave penalty equivalence (`exists_exact_concaveBinaryPenalty`,
   `exists_exact_concaveBinaryPenalty_of_quadratic`)**: for any $\ell_1$-Lipschitz objective
   $g$ on $P = \mathrm{conv}(V)$ (and in particular any quadratic objective
   $\frac{1}{2} u^\top Q u - c^\top u + d$), there exists $\tilde{\varepsilon} > 0$ such that
   for every $\varepsilon \in (0, \tilde{\varepsilon}]$, minimizing
   $g(u) + \frac{1}{\varepsilon} \varphi(u)$ over $P$ is equivalent to minimizing $g(u)$ over $V$.
4. **Time-coupled binary knapsack polytopes**: compactness, convexity, finiteness of binary
   points, the integral-vertex convex hull theorem `convexHull_binaryKnapsackDiscrete_eq` for
   integer capacities $S \in \mathbb{N}$ (proved by strong induction on fractional coordinates per
   row and finite product decomposition), and lifted exact penalty theorems on
   `Fin n_t → Fin l → ℝ` and `Fin (n_t * l) → ℝ`.
5. **Non-vacuity and sharpness witnesses**: concrete `n_t = 2, l = 3, S = 2` quadratic witness
   showing strict equivalence of minimizers for $\varepsilon \in (0, 1/4]$, and sharpness
   counterexamples for fractional capacity $S = 1/2$ (`n_t = 1, l = 1`) and non-vertex polytopes.

## Main declarations

- `Optimization.concaveBinaryPenalty`, `Optimization.concaveBinaryPenalty_def`,
  `Optimization.concaveBinaryPenalty_zero`, `Optimization.concaveBinaryPenalty_one`,
  `Optimization.concaveBinaryPenalty_eq_zero_of_binary`,
  `Optimization.concaveBinaryPenalty_nonneg_of_mem_Icc`,
  `Optimization.concaveBinaryPenalty_eq_zero_iff_binary_of_mem_Icc`,
  `Optimization.concaveBinaryPenalty_pos_of_mem_convexHull_diff`.
- `Optimization.exists_l1_dist_le_mul_concaveBinaryPenalty`,
  `Optimization.exists_exact_concaveBinaryPenalty`,
  `Optimization.exists_exact_concaveBinaryPenalty_of_quadratic`.
- `Optimization.binaryKnapsackContinuous`, `Optimization.binaryKnapsackDiscrete`,
  `Optimization.isCompact_binaryKnapsackContinuous`,
  `Optimization.convex_binaryKnapsackContinuous`,
  `Optimization.finite_binaryKnapsackDiscrete`,
  `Optimization.convexHull_binaryKnapsackDiscrete_eq`,
  `Optimization.knapsackFlatLinearEquiv`, `Optimization.knapsackFlatContinuous`,
  `Optimization.knapsackFlatDiscrete`, `Optimization.convexHull_knapsackFlatDiscrete_eq`,
  `Optimization.exists_exact_knapsackFlat_penalty`,
  `Optimization.exists_exact_knapsackFlat_penalty_of_quadratic`,
  `Optimization.exists_exact_binaryKnapsack_penalty`,
  `Optimization.exists_exact_binaryKnapsack_penalty_of_quadratic`,
  `Optimization.binaryKnapsack_fin2_fin3_exact_penalty_witness`,
  `Optimization.convexHull_binaryKnapsackDiscrete_half_ne`,
  `Optimization.binaryKnapsack_half_exact_penalty_failure_witness`,
  `Optimization.binaryKnapsack_half_small_eps_witness`,
  `Optimization.not_exists_exact_concaveBinaryPenalty_of_ne_convexHull`.
-/

@[expose] public section

open Set

namespace Optimization

/-! ### Concave Binary Penalty and Polytope Error Bound -/

section BinaryHullHelpers

private lemma finite_binary_set {ι : Type*} [Finite ι] {V : Set (ι → ℝ)}
    (hV : ∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1) : V.Finite := by
  refine (Set.Finite.pi' fun _ : ι ↦ (Set.finite_singleton (0 : ℝ)).insert 1).subset ?_
  intro v hv i
  rcases hV v hv i with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma mem_Icc_of_mem_convexHull_binary {ι : Type*} {V : Set (ι → ℝ)}
    (hV : ∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1) {u : ι → ℝ} (hu : u ∈ convexHull ℝ V) :
    ∀ i, u i ∈ Icc 0 1 := by
  have hconv : Convex ℝ {x : ι → ℝ | ∀ i, x i ∈ Icc 0 1} :=
    fun x hx y hy a b ha hb hab i ↦ convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab
  have hsub : V ⊆ {x : ι → ℝ | ∀ i, x i ∈ Icc 0 1} := by
    intro v hv i
    rcases hV v hv i with h0 | h1
    · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
  exact convexHull_min hsub hconv hu

private lemma mem_of_mem_convexHull_binary {ι : Type*} {V : Set (ι → ℝ)}
    (hV : ∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1) {u : ι → ℝ} (hu : u ∈ convexHull ℝ V)
    (hubin : ∀ i, u i = 0 ∨ u i = 1) : u ∈ V := by
  obtain ⟨κ, _, w, a, hw0, hw1, haV, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hu
  have hsum_ne : ∑ k : κ, w k ≠ 0 := by rw [hw1]; exact one_ne_zero
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hk₀_pos : 0 < w k₀ := lt_of_le_of_ne (hw0 k₀) hk₀.symm
  have haIcc : ∀ k i, a k i ∈ Icc 0 1 := fun k i ↦ by
    rcases hV (a k) (haV k) i with h0 | h1
    · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
  have heq : (∑ k : κ, w k • a k) = a k₀ := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hubin ⊢
    rcases hubin i with hi0 | hi1
    · have hterm0 : w k₀ * a k₀ i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (hw0 k) (haIcc k i).1).mp hi0 k₀ (Finset.mem_univ k₀)
      have hak0 : a k₀ i = 0 := (mul_eq_zero.mp hterm0).resolve_left hk₀_pos.ne'
      rw [hi0, hak0]
    · have hsum_sub : ∑ k : κ, w k * (1 - a k i) = 0 := by
        have h1 : ∑ k : κ, w k * (1 - a k i) = (∑ k : κ, w k) - ∑ k : κ, w k * a k i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [h1, hw1, hi1, sub_self]
      have hterm0 : w k₀ * (1 - a k₀ i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (hw0 k) (sub_nonneg.mpr (haIcc k i).2)).mp hsum_sub k₀ (Finset.mem_univ k₀)
      have hsub0 : 1 - a k₀ i = 0 := (mul_eq_zero.mp hterm0).resolve_left hk₀_pos.ne'
      linarith
  rw [heq]
  exact haV k₀

end BinaryHullHelpers

section ConcaveBinaryPenalty

variable {ι : Type*} [Fintype ι]

/-- Concave binary penalty $\varphi(u) = \sum_{i \in \iota} u_i (1 - u_i)$ vanishing on
$\{0, 1\}^\iota$ and strictly positive on $[0, 1]^\iota \setminus \{0, 1\}^\iota$. -/
def concaveBinaryPenalty (u : ι → ℝ) : ℝ :=
  ∑ i : ι, u i * (1 - u i)

/-- Definitional unfolding of `Optimization.concaveBinaryPenalty`. -/
theorem concaveBinaryPenalty_def (u : ι → ℝ) :
    concaveBinaryPenalty u = ∑ i : ι, u i * (1 - u i) := rfl

@[simp]
theorem concaveBinaryPenalty_zero : concaveBinaryPenalty (0 : ι → ℝ) = 0 := by
  simp [concaveBinaryPenalty]

@[simp]
theorem concaveBinaryPenalty_one : concaveBinaryPenalty (1 : ι → ℝ) = 0 := by
  simp [concaveBinaryPenalty]

/-- The concave binary penalty vanishes at every binary vector `u ∈ {0, 1}^ι`. -/
theorem concaveBinaryPenalty_eq_zero_of_binary {u : ι → ℝ}
    (hu : ∀ i, u i = 0 ∨ u i = 1) : concaveBinaryPenalty u = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases hu i with h | h <;> simp [h]

/-- The concave binary penalty is nonnegative on the unit box `[0, 1]^ι`. -/
theorem concaveBinaryPenalty_nonneg_of_mem_Icc {u : ι → ℝ}
    (hu : ∀ i, u i ∈ Icc 0 1) : 0 ≤ concaveBinaryPenalty u := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (hu i).1 (sub_nonneg.mpr (hu i).2)

/-- On the unit box `[0, 1]^ι`, `concaveBinaryPenalty u = 0` iff `u` is binary. -/
theorem concaveBinaryPenalty_eq_zero_iff_binary_of_mem_Icc {u : ι → ℝ}
    (hu : ∀ i, u i ∈ Icc 0 1) :
    concaveBinaryPenalty u = 0 ↔ ∀ i, u i = 0 ∨ u i = 1 := by
  refine ⟨fun hzero i ↦ ?_, concaveBinaryPenalty_eq_zero_of_binary⟩
  have hterm : u i * (1 - u i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hu j).1 (sub_nonneg.mpr (hu j).2)).mp hzero i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hterm with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1).symm

private lemma continuous_concaveBinaryPenalty :
    Continuous (concaveBinaryPenalty : (ι → ℝ) → ℝ) :=
  continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_apply i).mul (continuous_const.sub (continuous_apply i))

/-- For any binary subset `V ⊆ {0, 1}^ι`, `concaveBinaryPenalty` is strictly positive on
`convexHull ℝ V \ V`. -/
theorem concaveBinaryPenalty_pos_of_mem_convexHull_diff {V : Set (ι → ℝ)}
    (hV : ∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1) {u : ι → ℝ}
    (hu : u ∈ convexHull ℝ V \ V) :
    0 < concaveBinaryPenalty u := by
  have huIcc : ∀ i, u i ∈ Icc 0 1 := mem_Icc_of_mem_convexHull_binary hV hu.1
  have hnonneg : 0 ≤ concaveBinaryPenalty u := concaveBinaryPenalty_nonneg_of_mem_Icc huIcc
  have hne : concaveBinaryPenalty u ≠ 0 := by
    intro hzero
    exact hu.2 (mem_of_mem_convexHull_binary hV hu.1
      ((concaveBinaryPenalty_eq_zero_iff_binary_of_mem_Icc huIcc).mp hzero))
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Polytope $\ell_1$-distance error bound: for any nonempty binary vertex set
`V ⊆ {0, 1}^ι`, there exists `C > 0` such that every `u ∈ convexHull ℝ V` lies within
$\ell_1$-distance `C * concaveBinaryPenalty u` of some `v ∈ V`. -/
theorem exists_l1_dist_le_mul_concaveBinaryPenalty {V : Set (ι → ℝ)}
    (hVne : V.Nonempty) (hV : ∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1) :
    ∃ C > 0, ∀ u ∈ convexHull ℝ V, ∃ v ∈ V,
      ∑ i : ι, |u i - v i| ≤ C * concaveBinaryPenalty u := by
  let P : Set (ι → ℝ) := convexHull ℝ V
  let U : Set (ι → ℝ) := ⋃ v ∈ V, {u : ι → ℝ | ∀ i : ι, |u i - v i| < 1 / 2}
  have hPcompact : IsCompact P := (finite_binary_set hV).isCompact_convexHull ℝ
  have hUopen : IsOpen U := by
    refine isOpen_biUnion fun v _ ↦ ?_
    have hset : {u : ι → ℝ | ∀ i : ι, |u i - v i| < 1 / 2} =
        ⋂ i : ι, {u : ι → ℝ | |u i - v i| < 1 / 2} := by
      ext u; simp
    rw [hset]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hVU : V ⊆ U := by
    intro v hv
    refine Set.mem_biUnion hv fun i ↦ ?_
    norm_num
  have hlocal : ∀ u ∈ P, u ∈ U → ∃ v ∈ V,
      ∑ i : ι, |u i - v i| ≤ 2 * concaveBinaryPenalty u := by
    intro u huP huU
    obtain ⟨v, hvV, huv⟩ := Set.mem_iUnion₂.mp huU
    have huIcc := mem_Icc_of_mem_convexHull_binary hV huP
    refine ⟨v, hvV, ?_⟩
    rw [concaveBinaryPenalty_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi0 : 0 ≤ u i := (huIcc i).1
    have hi1 : u i ≤ 1 := (huIcc i).2
    have hlt : |u i - v i| < 1 / 2 := huv i
    rcases hV v hvV i with hv0 | hv1
    · rw [hv0, sub_zero, abs_of_nonneg hi0] at hlt ⊢
      nlinarith
    · rw [hv1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi1)] at hlt ⊢
      nlinarith
  by_cases hPU : (P \ U).Nonempty
  · obtain ⟨u₀, hu₀, hu₀min⟩ :=
      (hPcompact.diff hUopen).exists_isMinOn hPU continuous_concaveBinaryPenalty.continuousOn
    let m : ℝ := concaveBinaryPenalty u₀
    have hm : 0 < m :=
      concaveBinaryPenalty_pos_of_mem_convexHull_diff hV ⟨hu₀.1, fun hv ↦ hu₀.2 (hVU hv)⟩
    refine ⟨max 2 ((Fintype.card ι : ℝ) / m), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
    intro u huP
    have huIcc := mem_Icc_of_mem_convexHull_binary hV huP
    have hpen_nn : 0 ≤ concaveBinaryPenalty u := concaveBinaryPenalty_nonneg_of_mem_Icc huIcc
    by_cases huU : u ∈ U
    · obtain ⟨v, hvV, hdv⟩ := hlocal u huP huU
      exact ⟨v, hvV, le_trans hdv (mul_le_mul_of_nonneg_right (le_max_left _ _) hpen_nn)⟩
    · obtain ⟨v₀, hv₀⟩ := hVne
      refine ⟨v₀, hv₀, ?_⟩
      have hsum_le : ∑ i : ι, |u i - v₀ i| ≤ (Fintype.card ι : ℝ) := by
        calc ∑ i : ι, |u i - v₀ i|
            ≤ ∑ _ : ι, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi0 : 0 ≤ u i := (huIcc i).1
              have hi1 : u i ≤ 1 := (huIcc i).2
              rcases hV v₀ hv₀ i with hv0 | hv1
              · rw [hv0, sub_zero, abs_of_nonneg hi0]; exact hi1
              · rw [hv1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi1)]; linarith
          _ = (Fintype.card ι : ℝ) := by simp
      have hmu : m ≤ concaveBinaryPenalty u := hu₀min ⟨huP, huU⟩
      have hdiv_nn : 0 ≤ (Fintype.card ι : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm.le
      calc ∑ i : ι, |u i - v₀ i|
          ≤ (Fintype.card ι : ℝ) := hsum_le
        _ = ((Fintype.card ι : ℝ) / m) * m := (div_mul_cancel₀ _ hm.ne').symm
        _ ≤ max 2 ((Fintype.card ι : ℝ) / m) * concaveBinaryPenalty u :=
            mul_le_mul (le_max_right _ _) hmu hm.le (le_trans hdiv_nn (le_max_right _ _))
  · have hPsubU : P ⊆ U := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hPU)
    exact ⟨2, by norm_num, fun u huP ↦ hlocal u huP (hPsubU huP)⟩

end ConcaveBinaryPenalty

/-! ### General Exact Concave Binary Penalty Equivalence -/

section ExactPenalty

variable {ι : Type*} [Fintype ι]

/-- Exact concave binary penalty equivalence on `P = convexHull ℝ V`: for any nonempty binary
vertex set `V ⊆ {0, 1}^ι` and any $\ell_1$-Lipschitz function `g` on `P`, there exists
`ε_tilde > 0` such that for all `ε ∈ Set.Ioc 0 ε_tilde`, minimizing
`g x + (1 / ε) * concaveBinaryPenalty x` over `P` is equivalent to minimizing `g` over `V`. -/
theorem exists_exact_concaveBinaryPenalty {V : Set (ι → ℝ)}
    (hVne : V.Nonempty) (hV : ∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1)
    {g : (ι → ℝ) → ℝ}
    (hg : ∃ L ≥ 0, ∀ x ∈ convexHull ℝ V, ∀ y ∈ convexHull ℝ V,
      |g x - g y| ≤ L * ∑ i : ι, |x i - y i|) :
    ∃ ε_tilde > 0, ∀ ε ∈ Set.Ioc 0 ε_tilde,
      (∀ u ∈ convexHull ℝ V,
        IsMinOn (fun x ↦ g x + (1 / ε) * concaveBinaryPenalty x) (convexHull ℝ V) u ↔
          u ∈ V ∧ IsMinOn g V u) ∧
      (∃ u ∈ V, IsMinOn g V u) := by
  obtain ⟨L, hL0, hLip⟩ := hg
  obtain ⟨C, hC0, hdist⟩ := exists_l1_dist_le_mul_concaveBinaryPenalty hVne hV
  have hLC1_pos : 0 < L * C + 1 := by positivity
  refine ⟨1 / (L * C + 1), by positivity, fun ε hε ↦ ⟨fun u huP ↦ ?_, ?_⟩⟩
  · obtain ⟨hε0, hε1⟩ := hε
    have hLC_lt : L * C < 1 / ε := by
      have hinv : L * C + 1 ≤ 1 / ε := by
        simpa using one_div_le_one_div_of_le hε0 hε1
      linarith
    constructor
    · intro hmin
      have huV : u ∈ V := by
        by_contra huV
        have hpen_pos : 0 < concaveBinaryPenalty u :=
          concaveBinaryPenalty_pos_of_mem_convexHull_diff hV ⟨huP, huV⟩
        obtain ⟨v, hvV, hdv⟩ := hdist u huP
        have hvP : v ∈ convexHull ℝ V := subset_convexHull ℝ V hvV
        have hle := hmin hvP
        change g u + (1 / ε) * concaveBinaryPenalty u ≤
          g v + (1 / ε) * concaveBinaryPenalty v at hle
        have hpen_v : concaveBinaryPenalty v = 0 :=
          concaveBinaryPenalty_eq_zero_of_binary (hV v hvV)
        have hgv_le : g v - g u ≤ (L * C) * concaveBinaryPenalty u := by
          calc g v - g u
              ≤ |g v - g u| := le_abs_self _
            _ = |g u - g v| := abs_sub_comm _ _
            _ ≤ L * ∑ i : ι, |u i - v i| := hLip u huP v hvP
            _ ≤ L * (C * concaveBinaryPenalty u) := mul_le_mul_of_nonneg_left hdv hL0
            _ = (L * C) * concaveBinaryPenalty u := (mul_assoc _ _ _).symm
        have hmul_le : (1 / ε) * concaveBinaryPenalty u ≤ (L * C) * concaveBinaryPenalty u := by
          rw [hpen_v, mul_zero, add_zero] at hle
          linarith
        have hdiv_le : 1 / ε ≤ L * C := le_of_mul_le_mul_right hmul_le hpen_pos
        linarith
      refine ⟨huV, fun v hvV ↦ ?_⟩
      have hle := hmin (subset_convexHull ℝ V hvV)
      change g u + (1 / ε) * concaveBinaryPenalty u ≤
        g v + (1 / ε) * concaveBinaryPenalty v at hle
      rw [concaveBinaryPenalty_eq_zero_of_binary (hV u huV),
        concaveBinaryPenalty_eq_zero_of_binary (hV v hvV), mul_zero, add_zero] at hle
      rw [add_zero] at hle
      exact hle
    · rintro ⟨huV, hminV⟩ x hxP
      change g u + (1 / ε) * concaveBinaryPenalty u ≤
        g x + (1 / ε) * concaveBinaryPenalty x
      have hpen_u : concaveBinaryPenalty u = 0 :=
        concaveBinaryPenalty_eq_zero_of_binary (hV u huV)
      have hpen_x : 0 ≤ concaveBinaryPenalty x :=
        concaveBinaryPenalty_nonneg_of_mem_Icc (mem_Icc_of_mem_convexHull_binary hV hxP)
      obtain ⟨v, hvV, hdx⟩ := hdist x hxP
      have hvP : v ∈ convexHull ℝ V := subset_convexHull ℝ V hvV
      have hguv : g u ≤ g v := hminV hvV
      have hgv_le : g v - g x ≤ (L * C) * concaveBinaryPenalty x := by
        calc g v - g x
            ≤ |g v - g x| := le_abs_self _
          _ = |g x - g v| := abs_sub_comm _ _
          _ ≤ L * ∑ i : ι, |x i - v i| := hLip x hxP v hvP
          _ ≤ L * (C * concaveBinaryPenalty x) := mul_le_mul_of_nonneg_left hdx hL0
          _ = (L * C) * concaveBinaryPenalty x := (mul_assoc _ _ _).symm
      have hLC_pen : (L * C) * concaveBinaryPenalty x ≤ (1 / ε) * concaveBinaryPenalty x :=
        mul_le_mul_of_nonneg_right hLC_lt.le hpen_x
      rw [hpen_u, mul_zero, add_zero]
      linarith
  · have hVfin : V.Finite := finite_binary_set hV
    have hsne : hVfin.toFinset.Nonempty := hVfin.toFinset_nonempty.mpr hVne
    obtain ⟨u, hus, humin⟩ := hVfin.toFinset.exists_min_image g hsne
    exact ⟨u, hVfin.mem_toFinset.mp hus, fun v hvV ↦ humin v (hVfin.mem_toFinset.mpr hvV)⟩

private lemma exists_l1_lipschitz_quadratic_on_unitBox
    (Q : Matrix ι ι ℝ) (c : ι → ℝ) (d : ℝ) :
    ∃ L ≥ 0, ∀ x : ι → ℝ, (∀ i, x i ∈ Icc 0 1) →
      ∀ y : ι → ℝ, (∀ i, y i ∈ Icc 0 1) →
        |((1 / 2) * dotProduct x (Q.mulVec x) - dotProduct c x + d) -
          ((1 / 2) * dotProduct y (Q.mulVec y) - dotProduct c y + d)| ≤
          L * ∑ i : ι, |x i - y i| := by
  let M : ℝ := ∑ i : ι, ∑ j : ι, |Q i j|
  let N : ℝ := ∑ i : ι, |c i|
  refine ⟨M + N, by positivity, fun x hx y hy ↦ ?_⟩
  have hsum_prod_le : ∀ w z : ι → ℝ, (∀ i, 0 ≤ w i) →
      ∑ i : ι, w i * |z i| ≤ (∑ i : ι, w i) * ∑ i : ι, |z i| := by
    intro w z hw
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ ↦ hw k) (Finset.mem_univ i)) (abs_nonneg (z i))
  have hdiff_eq : ((1 / 2) * dotProduct x (Q.mulVec x) - dotProduct c x + d) -
      ((1 / 2) * dotProduct y (Q.mulVec y) - dotProduct c y + d) =
      (1 / 2) * (dotProduct x (Q.mulVec x) - dotProduct y (Q.mulVec y)) -
        (dotProduct c x - dotProduct c y) := by ring
  rw [hdiff_eq]
  have hquad_eq : dotProduct x (Q.mulVec x) - dotProduct y (Q.mulVec y) =
      ∑ i : ι, ∑ j : ι, Q i j * (x i * x j - y i * y j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad_le : |dotProduct x (Q.mulVec x) - dotProduct y (Q.mulVec y)| ≤
      2 * M * ∑ i : ι, |x i - y i| := by
    rw [hquad_eq]
    have h1 : |∑ i : ι, ∑ j : ι, Q i j * (x i * x j - y i * y j)| ≤
        ∑ i : ι, ∑ j : ι, (|Q i j| * |x i - y i| + |Q i j| * |x j - y j|) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      have habs_ij : |x i * x j - y i * y j| ≤ |x i - y i| + |x j - y j| := by
        have hij : x i * x j - y i * y j = (x i - y i) * x j + y i * (x j - y j) := by ring
        have hxj : |x j| ≤ (1 : ℝ) := abs_le.mpr ⟨by linarith [(hx j).1], (hx j).2⟩
        have hyi : |y i| ≤ (1 : ℝ) := abs_le.mpr ⟨by linarith [(hy i).1], (hy i).2⟩
        calc |x i * x j - y i * y j|
            = |(x i - y i) * x j + y i * (x j - y j)| := by rw [hij]
          _ ≤ |(x i - y i) * x j| + |y i * (x j - y j)| := abs_add_le _ _
          _ = |x i - y i| * |x j| + |y i| * |x j - y j| := by rw [abs_mul, abs_mul]
          _ ≤ |x i - y i| * 1 + 1 * |x j - y j| :=
              add_le_add (mul_le_mul_of_nonneg_left hxj (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hyi (abs_nonneg _))
          _ = |x i - y i| + |x j - y j| := by ring
      calc |Q i j| * |x i * x j - y i * y j|
          ≤ |Q i j| * (|x i - y i| + |x j - y j|) :=
            mul_le_mul_of_nonneg_left habs_ij (abs_nonneg _)
        _ = |Q i j| * |x i - y i| + |Q i j| * |x j - y j| := by ring
    have h2 : (∑ i : ι, ∑ j : ι, |Q i j| * |x i - y i|) ≤ M * ∑ i : ι, |x i - y i| := by
      simp_rw [← Finset.sum_mul]
      exact hsum_prod_le (fun i ↦ ∑ j : ι, |Q i j|) (fun i ↦ x i - y i)
        fun i ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (Q i j)
    have h3 : (∑ i : ι, ∑ j : ι, |Q i j| * |x j - y j|) ≤ M * ∑ i : ι, |x i - y i| := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      have hcol := hsum_prod_le (fun j ↦ ∑ i : ι, |Q i j|) (fun j ↦ x j - y j)
        fun j ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (Q i j)
      have hM_comm : (∑ j : ι, ∑ i : ι, |Q i j|) = M := Finset.sum_comm
      rwa [hM_comm] at hcol
    have hsplit : (∑ i : ι, ∑ j : ι, (|Q i j| * |x i - y i| + |Q i j| * |x j - y j|)) =
        (∑ i : ι, ∑ j : ι, |Q i j| * |x i - y i|) +
          (∑ i : ι, ∑ j : ι, |Q i j| * |x j - y j|) := by
      simp only [Finset.sum_add_distrib]
    linarith
  have hlin_le : |dotProduct c x - dotProduct c y| ≤ N * ∑ i : ι, |x i - y i| := by
    have hceq : dotProduct c x - dotProduct c y = ∑ i : ι, c i * (x i - y i) := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hceq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    simpa only [abs_mul] using hsum_prod_le (fun i ↦ |c i|) (fun i ↦ x i - y i)
      fun i ↦ abs_nonneg (c i)
  calc |(1 / 2) * (dotProduct x (Q.mulVec x) - dotProduct y (Q.mulVec y)) -
          (dotProduct c x - dotProduct c y)|
      ≤ |(1 / 2) * (dotProduct x (Q.mulVec x) - dotProduct y (Q.mulVec y))| +
          |-(dotProduct c x - dotProduct c y)| := by
          simpa only [sub_eq_add_neg] using
            abs_add_le ((1 / 2) * (dotProduct x (Q.mulVec x) - dotProduct y (Q.mulVec y)))
              (-(dotProduct c x - dotProduct c y))
    _ = (1 / 2) * |dotProduct x (Q.mulVec x) - dotProduct y (Q.mulVec y)| +
          |dotProduct c x - dotProduct c y| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_neg]
    _ ≤ (1 / 2) * (2 * M * ∑ i : ι, |x i - y i|) + N * ∑ i : ι, |x i - y i| :=
          add_le_add (mul_le_mul_of_nonneg_left hquad_le (by norm_num)) hlin_le
    _ = (M + N) * ∑ i : ι, |x i - y i| := by ring

/-- Exact concave binary penalty equivalence on `P = convexHull ℝ V` for any quadratic objective
`g u = (1 / 2) * dotProduct u (Q.mulVec u) - dotProduct c u + d`. -/
theorem exists_exact_concaveBinaryPenalty_of_quadratic {V : Set (ι → ℝ)}
    (hVne : V.Nonempty) (hV : ∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1)
    (Q : Matrix ι ι ℝ) (c : ι → ℝ) (d : ℝ) :
    ∃ ε_tilde > 0, ∀ ε ∈ Set.Ioc 0 ε_tilde,
      (∀ u ∈ convexHull ℝ V,
        IsMinOn (fun x ↦
          ((1 / 2) * dotProduct x (Q.mulVec x) - dotProduct c x + d) +
            (1 / ε) * concaveBinaryPenalty x) (convexHull ℝ V) u ↔
          u ∈ V ∧ IsMinOn (fun x ↦
            (1 / 2) * dotProduct x (Q.mulVec x) - dotProduct c x + d) V u) ∧
      (∃ u ∈ V, IsMinOn (fun x ↦
        (1 / 2) * dotProduct x (Q.mulVec x) - dotProduct c x + d) V u) := by
  obtain ⟨L, hL0, hLipBox⟩ := exists_l1_lipschitz_quadratic_on_unitBox Q c d
  refine exists_exact_concaveBinaryPenalty hVne hV ⟨L, hL0, fun x hx y hy ↦ ?_⟩
  exact hLipBox x (mem_Icc_of_mem_convexHull_binary hV hx)
    y (mem_Icc_of_mem_convexHull_binary hV hy)

end ExactPenalty

/-! ### Time-Coupled Binary Knapsack Polytopes and Exact Penalty Equivalence -/

section BinaryKnapsack

/-- Continuous LP relaxation of the time-coupled binary knapsack feasible set over `n_t` time
steps and `l` binary items with per-step capacity `S`:
`{u | (∀ t j, u t j ∈ Set.Icc 0 1) ∧ (∀ t, ∑ j : Fin l, u t j ≤ S)}`. -/
def binaryKnapsackContinuous (n_t l : ℕ) (S : ℝ) : Set (Fin n_t → Fin l → ℝ) :=
  {u | (∀ t j, u t j ∈ Icc 0 1) ∧ (∀ t, ∑ j : Fin l, u t j ≤ S)}

/-- Discrete feasible set of the time-coupled binary knapsack problem over `n_t` time steps and
`l` binary items with per-step capacity `S`:
`{u | (∀ t j, u t j = 0 ∨ u t j = 1) ∧ (∀ t, ∑ j : Fin l, u t j ≤ S)}`. -/
def binaryKnapsackDiscrete (n_t l : ℕ) (S : ℝ) : Set (Fin n_t → Fin l → ℝ) :=
  {u | (∀ t j, u t j = 0 ∨ u t j = 1) ∧ (∀ t, ∑ j : Fin l, u t j ≤ S)}

/-- Definitional unfolding of `Optimization.binaryKnapsackContinuous`. -/
theorem binaryKnapsackContinuous_def (n_t l : ℕ) (S : ℝ) :
    binaryKnapsackContinuous n_t l S =
      {u | (∀ t j, u t j ∈ Icc 0 1) ∧ (∀ t, ∑ j : Fin l, u t j ≤ S)} := rfl

/-- Definitional unfolding of `Optimization.binaryKnapsackDiscrete`. -/
theorem binaryKnapsackDiscrete_def (n_t l : ℕ) (S : ℝ) :
    binaryKnapsackDiscrete n_t l S =
      {u | (∀ t j, u t j = 0 ∨ u t j = 1) ∧ (∀ t, ∑ j : Fin l, u t j ≤ S)} := rfl

@[simp, grind =]
theorem mem_binaryKnapsackContinuous_iff {n_t l : ℕ} {S : ℝ} {u : Fin n_t → Fin l → ℝ} :
    u ∈ binaryKnapsackContinuous n_t l S ↔
      (∀ t j, u t j ∈ Icc 0 1) ∧ (∀ t, ∑ j : Fin l, u t j ≤ S) := Iff.rfl

@[simp, grind =]
theorem mem_binaryKnapsackDiscrete_iff {n_t l : ℕ} {S : ℝ} {u : Fin n_t → Fin l → ℝ} :
    u ∈ binaryKnapsackDiscrete n_t l S ↔
      (∀ t j, u t j = 0 ∨ u t j = 1) ∧ (∀ t, ∑ j : Fin l, u t j ≤ S) := Iff.rfl

/-- Every discrete time-coupled binary knapsack point belongs to the continuous relaxation. -/
theorem binaryKnapsackDiscrete_subset_continuous (n_t l : ℕ) (S : ℝ) :
    binaryKnapsackDiscrete n_t l S ⊆ binaryKnapsackContinuous n_t l S := by
  intro u hu
  refine ⟨fun t j ↦ ?_, hu.2⟩
  rcases hu.1 t j with h0 | h1
  · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  · rw [h1]; exact ⟨zero_le_one, le_rfl⟩

/-- The zero matrix belongs to `binaryKnapsackDiscrete n_t l (S : ℝ)` for any `S : ℕ`. -/
theorem zero_mem_binaryKnapsackDiscrete (n_t l S : ℕ) :
    (0 : Fin n_t → Fin l → ℝ) ∈ binaryKnapsackDiscrete n_t l (S : ℝ) := by
  refine ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
  simp

/-- The continuous time-coupled binary knapsack feasible set is compact for any `S : ℝ`. -/
theorem isCompact_binaryKnapsackContinuous (n_t l : ℕ) (S : ℝ) :
    IsCompact (binaryKnapsackContinuous n_t l S) := by
  have hbox : IsCompact
      (Set.pi Set.univ fun _ : Fin n_t ↦ Set.pi Set.univ fun _ : Fin l ↦ Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed (binaryKnapsackContinuous n_t l S) := by
    have heq : binaryKnapsackContinuous n_t l S =
        (⋂ t : Fin n_t, ⋂ j : Fin l,
          {u : Fin n_t → Fin l → ℝ | 0 ≤ u t j} ∩
          {u : Fin n_t → Fin l → ℝ | u t j ≤ 1}) ∩
        (⋂ t : Fin n_t, {u : Fin n_t → Fin l → ℝ | ∑ j : Fin l, u t j ≤ S}) := by
      ext u
      simp only [mem_binaryKnapsackContinuous_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, mem_Icc]
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun t ↦ isClosed_iInter fun j ↦ IsClosed.inter
        (isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply t)))
        (isClosed_le ((continuous_apply j).comp (continuous_apply t)) continuous_const))
      (isClosed_iInter fun t ↦ isClosed_le
        (continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_apply j).comp (continuous_apply t))
        continuous_const)
  refine hbox.of_isClosed_subset hclosed fun u hu t _ j _ ↦ hu.1 t j

/-- The continuous time-coupled binary knapsack feasible set is convex over `ℝ` for any `S : ℝ`. -/
theorem convex_binaryKnapsackContinuous (n_t l : ℕ) (S : ℝ) :
    Convex ℝ (binaryKnapsackContinuous n_t l S) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun t j ↦ ?_, fun t ↦ ?_⟩
  · exact convex_Icc (0 : ℝ) 1 (hu.1 t j) (hv.1 t j) ha hb hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ j : Fin l, u t j + b * ∑ j : Fin l, v t j
        ≤ a * S + b * S :=
          add_le_add (mul_le_mul_of_nonneg_left (hu.2 t) ha) (mul_le_mul_of_nonneg_left (hv.2 t) hb)
      _ = (a + b) * S := by ring
      _ = S := by rw [hab, one_mul]

/-- The discrete time-coupled binary knapsack feasible set is finite for any `S : ℝ`. -/
theorem finite_binaryKnapsackDiscrete (n_t l : ℕ) (S : ℝ) :
    (binaryKnapsackDiscrete n_t l S).Finite := by
  refine (Set.Finite.pi' fun _ : Fin n_t ↦
    Set.Finite.pi' fun _ : Fin l ↦ (Set.finite_singleton (0 : ℝ)).insert 1).subset ?_
  intro u hu t j
  rcases hu.1 t j with h0 | h1
  · simp [h0]
  · simp [h1]

private def rowKnapsackContinuous (l : ℕ) (S : ℝ) : Set (Fin l → ℝ) :=
  {x | (∀ j, x j ∈ Icc 0 1) ∧ ∑ j : Fin l, x j ≤ S}

private def rowKnapsackDiscrete (l : ℕ) (S : ℝ) : Set (Fin l → ℝ) :=
  {x | (∀ j, x j = 0 ∨ x j = 1) ∧ ∑ j : Fin l, x j ≤ S}

private noncomputable def fracCoords {l : ℕ} (x : Fin l → ℝ) : Finset (Fin l) :=
  Finset.univ.filter fun j ↦ x j ≠ 0 ∧ x j ≠ 1

private lemma convex_rowKnapsackContinuous (l : ℕ) (S : ℝ) :
    Convex ℝ (rowKnapsackContinuous l S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j ↦ convex_Icc (0 : ℝ) 1 (hx.1 j) (hy.1 j) ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc a * ∑ j : Fin l, x j + b * ∑ j : Fin l, y j
      ≤ a * S + b * S :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = (a + b) * S := by ring
    _ = S := by rw [hab, one_mul]

private def pertRow {l : ℕ} (x : Fin l → ℝ) (j₁ j₂ : Fin l) (δ : ℝ) : Fin l → ℝ :=
  x + δ • Pi.single j₁ 1 - δ • Pi.single j₂ 1

private lemma pert_mem_rowKnapsackContinuous {l S : ℕ} {x : Fin l → ℝ}
    (hx : x ∈ rowKnapsackContinuous l (S : ℝ)) {j₁ j₂ : Fin l} (hj12 : j₁ ≠ j₂)
    {δ : ℝ} (h1 : 0 ≤ x j₁ + δ ∧ x j₁ + δ ≤ 1) (h2 : 0 ≤ x j₂ - δ ∧ x j₂ - δ ≤ 1) :
    pertRow x j₁ j₂ δ ∈ rowKnapsackContinuous l (S : ℝ) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [pertRow, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hjj₁ : j = j₁
    · subst hjj₁; simpa [Pi.single_eq_of_ne hj12] using h1
    · by_cases hjj₂ : j = j₂
      · subst hjj₂; simpa [Pi.single_eq_of_ne hj12.symm] using h2
      · simp only [Pi.single_eq_of_ne hjj₁, Pi.single_eq_of_ne hjj₂, mul_zero, add_zero, sub_zero]
        exact hx.1 j
  · simp only [pertRow, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single']
    simp only [Finset.mem_univ, ↓reduceIte, mul_one]
    linarith [hx.2]

private lemma fracCoords_pert_subset {l : ℕ} {x : Fin l → ℝ} {j₁ j₂ : Fin l}
    (hj₁ : j₁ ∈ fracCoords x) (hj₂ : j₂ ∈ fracCoords x) (δ : ℝ) :
    fracCoords (pertRow x j₁ j₂ δ) ⊆ fracCoords x := by
  intro j hj
  simp only [fracCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  by_cases hjj₁ : j = j₁
  · subst hjj₁; simpa [fracCoords] using hj₁
  · by_cases hjj₂ : j = j₂
    · subst hjj₂; simpa [fracCoords] using hj₂
    · have heq : pertRow x j₁ j₂ δ j = x j := by
        simp only [pertRow, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne hjj₁, Pi.single_eq_of_ne hjj₂, mul_zero, add_zero, sub_zero]
      rwa [← heq]

private lemma card_fracCoords_pert_lt {l : ℕ} {x : Fin l → ℝ} {j₁ j₂ : Fin l}
    (hj₁ : j₁ ∈ fracCoords x) (hj₂ : j₂ ∈ fracCoords x) (δ : ℝ)
    (hzo : pertRow x j₁ j₂ δ j₁ = 0 ∨ pertRow x j₁ j₂ δ j₁ = 1 ∨
      pertRow x j₁ j₂ δ j₂ = 0 ∨ pertRow x j₁ j₂ δ j₂ = 1) :
    (fracCoords (pertRow x j₁ j₂ δ)).card < (fracCoords x).card := by
  refine Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset (fracCoords_pert_subset hj₁ hj₂ δ)).mpr ?_)
  rcases hzo with h | h | h | h
  · exact ⟨j₁, hj₁, by simp [fracCoords, h]⟩
  · exact ⟨j₁, hj₁, by simp [fracCoords, h]⟩
  · exact ⟨j₂, hj₂, by simp [fracCoords, h]⟩
  · exact ⟨j₂, hj₂, by simp [fracCoords, h]⟩

private lemma rowKnapsackContinuous_subset_convexHull (l S : ℕ) :
    rowKnapsackContinuous l (S : ℝ) ⊆ convexHull ℝ (rowKnapsackDiscrete l (S : ℝ)) := by
  classical
  have hstrong : ∀ k : ℕ, ∀ x : Fin l → ℝ, x ∈ rowKnapsackContinuous l (S : ℝ) →
      (fracCoords x).card ≤ k → x ∈ convexHull ℝ (rowKnapsackDiscrete l (S : ℝ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx hcard
      by_cases h0 : (fracCoords x).card = 0
      · have hempty : fracCoords x = ∅ := Finset.card_eq_zero.mp h0
        have hxV : x ∈ rowKnapsackDiscrete l (S : ℝ) := by
          refine ⟨fun j ↦ ?_, hx.2⟩
          have hj : j ∉ fracCoords x := by rw [hempty]; exact Finset.notMem_empty j
          simp only [fracCoords, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
            not_not] at hj
          exact or_iff_not_imp_left.mpr hj
        exact subset_convexHull ℝ (rowKnapsackDiscrete l (S : ℝ)) hxV
      · by_cases h1 : (fracCoords x).card = 1
        · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
          have hj₀_mem : j₀ ∈ fracCoords x := by rw [hj₀]; exact Finset.mem_singleton_self j₀
          simp only [fracCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem
          have hj₀_pos : 0 < x j₀ := lt_of_le_of_ne (hx.1 j₀).1 hj₀_mem.1.symm
          have hj₀_lt : x j₀ < 1 := lt_of_le_of_ne (hx.1 j₀).2 hj₀_mem.2
          have hother : ∀ j ≠ j₀, x j = 0 ∨ x j = 1 := by
            intro j hj
            have hj_not : j ∉ fracCoords x := by rw [hj₀]; exact Finset.mem_singleton.not.mpr hj
            simp only [fracCoords, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
              not_not] at hj_not
            exact or_iff_not_imp_left.mpr hj_not
          let m : ℕ := ∑ j ∈ Finset.univ.erase j₀, if x j = 1 then 1 else 0
          have hm_eq : ∑ j ∈ Finset.univ.erase j₀, x j = (m : ℝ) := by
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rcases hother j (Finset.ne_of_mem_erase hj) with hj0 | hj1
            · simp [hj0]
            · simp [hj1]
          have hsum_split : ∑ j : Fin l, x j = x j₀ + (m : ℝ) := by
            rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀), hm_eq]
          have hm_lt : m < S := by
            have hcast : (m : ℝ) < (S : ℝ) := by linarith [hx.2]
            exact Nat.cast_lt.mp hcast
          have hm_succ : (m : ℝ) + 1 ≤ (S : ℝ) := by
            have hle : m + 1 ≤ S := hm_lt
            exact_mod_cast hle
          have hupdate : ∀ v : ℝ, v = 0 ∨ v = 1 → v + (m : ℝ) ≤ S →
              Function.update x j₀ v ∈ rowKnapsackDiscrete l (S : ℝ) := by
            intro v hv hvle
            refine ⟨fun j ↦ ?_, ?_⟩
            · by_cases hj : j = j₀
              · subst hj; simpa using hv
              · simp only [Function.update_of_ne hj]; exact hother j hj
            · rw [← Finset.add_sum_erase Finset.univ (Function.update x j₀ v) (Finset.mem_univ j₀)]
              have hcongr : ∑ j ∈ Finset.univ.erase j₀, Function.update x j₀ v j =
                  ∑ j ∈ Finset.univ.erase j₀, x j :=
                Finset.sum_congr rfl fun j hj ↦
                  Function.update_of_ne (Finset.ne_of_mem_erase hj) v x
              simpa only [Function.update_self, hcongr, hm_eq] using hvle
          let x₀ : Fin l → ℝ := Function.update x j₀ 0
          let x₁ : Fin l → ℝ := Function.update x j₀ 1
          have hx₀_V := hupdate 0 (Or.inl rfl) (by linarith)
          have hx₁_V := hupdate 1 (Or.inr rfl) (by linarith)
          have hx_comb : (1 - x j₀) • x₀ + x j₀ • x₁ = x := by
            ext j
            by_cases hj : j = j₀
            · subst hj; simp [x₀, x₁]
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x₀, x₁,
                Function.update_of_ne hj]
              ring
          rw [← hx_comb]
          exact convex_convexHull ℝ (rowKnapsackDiscrete l (S : ℝ))
            (subset_convexHull ℝ _ hx₀_V) (subset_convexHull ℝ _ hx₁_V)
            (sub_nonneg.mpr hj₀_lt.le) hj₀_pos.le (sub_add_cancel 1 (x j₀))
        · have hgt : 1 < (fracCoords x).card := by omega
          obtain ⟨j₁, hj₁_mem, j₂, hj₂_mem, hj12⟩ := Finset.one_lt_card.mp hgt
          have hj₁ := hj₁_mem
          have hj₂ := hj₂_mem
          simp only [fracCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have hj₁_pos : 0 < x j₁ := lt_of_le_of_ne (hx.1 j₁).1 hj₁.1.symm
          have hj₁_lt : x j₁ < 1 := lt_of_le_of_ne (hx.1 j₁).2 hj₁.2
          have hj₂_pos : 0 < x j₂ := lt_of_le_of_ne (hx.1 j₂).1 hj₂.1.symm
          have hj₂_lt : x j₂ < 1 := lt_of_le_of_ne (hx.1 j₂).2 hj₂.2
          let δ₁ : ℝ := min (1 - x j₁) (x j₂)
          let δ₂ : ℝ := min (x j₁) (1 - x j₂)
          have hδ₁_pos : 0 < δ₁ := lt_min (sub_pos.mpr hj₁_lt) hj₂_pos
          have hδ₂_pos : 0 < δ₂ := lt_min hj₁_pos (sub_pos.mpr hj₂_lt)
          let xPlus : Fin l → ℝ := pertRow x j₁ j₂ δ₁
          let xMinus : Fin l → ℝ := pertRow x j₁ j₂ (-δ₂)
          have hxPlus_P : xPlus ∈ rowKnapsackContinuous l (S : ℝ) :=
            pert_mem_rowKnapsackContinuous hx hj12
              ⟨by linarith, by linarith [min_le_left (1 - x j₁) (x j₂)]⟩
              ⟨by linarith [min_le_right (1 - x j₁) (x j₂)], by linarith⟩
          have hxMinus_P : xMinus ∈ rowKnapsackContinuous l (S : ℝ) :=
            pert_mem_rowKnapsackContinuous hx hj12
              ⟨by linarith [min_le_left (x j₁) (1 - x j₂)], by linarith⟩
              ⟨by linarith, by linarith [min_le_right (x j₁) (1 - x j₂)]⟩
          have hcard_plus : (fracCoords xPlus).card < k := by
            refine lt_of_lt_of_le (card_fracCoords_pert_lt hj₁_mem hj₂_mem δ₁ ?_) hcard
            rcases min_choice (1 - x j₁) (x j₂) with hmin | hmin
            · exact Or.inr (Or.inl (by simp [pertRow, δ₁, hmin, Pi.single_eq_of_ne hj12]))
            · exact Or.inr (Or.inr (Or.inl
                (by simp [pertRow, δ₁, hmin, Pi.single_eq_of_ne hj12.symm])))
          have hcard_minus : (fracCoords xMinus).card < k := by
            refine lt_of_lt_of_le (card_fracCoords_pert_lt hj₁_mem hj₂_mem (-δ₂) ?_) hcard
            rcases min_choice (x j₁) (1 - x j₂) with hmin | hmin
            · exact Or.inl (by simp [pertRow, δ₂, hmin, Pi.single_eq_of_ne hj12])
            · exact Or.inr (Or.inr (Or.inr
                (by simp [pertRow, δ₂, hmin, Pi.single_eq_of_ne hj12.symm])))
          have hxPlus_hull := ih (fracCoords xPlus).card hcard_plus xPlus hxPlus_P le_rfl
          have hxMinus_hull := ih (fracCoords xMinus).card hcard_minus xMinus hxMinus_P le_rfl
          have hdenom_pos : 0 < δ₁ + δ₂ := add_pos hδ₁_pos hδ₂_pos
          let a : ℝ := δ₂ / (δ₁ + δ₂)
          let b : ℝ := δ₁ / (δ₁ + δ₂)
          have hx_eq : a • xPlus + b • xMinus = x := by
            ext j
            simp only [a, b, xPlus, xMinus, pertRow, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul]
            field_simp [hdenom_pos.ne']
            ring
          rw [← hx_eq]
          exact convex_convexHull ℝ (rowKnapsackDiscrete l (S : ℝ)) hxPlus_hull hxMinus_hull
            (div_nonneg hδ₂_pos.le hdenom_pos.le) (div_nonneg hδ₁_pos.le hdenom_pos.le)
            (by rw [← add_div, add_comm, div_self hdenom_pos.ne'])
  exact fun x hx ↦ hstrong (fracCoords x).card x hx le_rfl

private lemma convexHull_rowKnapsackDiscrete_eq (l S : ℕ) :
    convexHull ℝ (rowKnapsackDiscrete l (S : ℝ)) = rowKnapsackContinuous l (S : ℝ) := by
  refine Set.Subset.antisymm (convexHull_min (fun x hx ↦ ⟨fun j ↦ ?_, hx.2⟩)
    (convex_rowKnapsackContinuous l (S : ℝ))) (rowKnapsackContinuous_subset_convexHull l S)
  rcases hx.1 j with h0 | h1
  · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  · rw [h1]; exact ⟨zero_le_one, le_rfl⟩

/-- Integral-vertex convex hull theorem for time-coupled binary knapsack polytopes: for any
integer capacity `S : ℕ`, the convex hull of `binaryKnapsackDiscrete n_t l (S : ℝ)` equals
`binaryKnapsackContinuous n_t l (S : ℝ)`. -/
theorem convexHull_binaryKnapsackDiscrete_eq (n_t l S : ℕ) :
    convexHull ℝ (binaryKnapsackDiscrete n_t l (S : ℝ)) =
      binaryKnapsackContinuous n_t l (S : ℝ) := by
  have hdisc : binaryKnapsackDiscrete n_t l (S : ℝ) =
      Set.pi Set.univ fun _ : Fin n_t ↦ rowKnapsackDiscrete l (S : ℝ) := by
    ext u
    simp [binaryKnapsackDiscrete, rowKnapsackDiscrete, forall_and]
  have hcont : binaryKnapsackContinuous n_t l (S : ℝ) =
      Set.pi Set.univ fun _ : Fin n_t ↦ rowKnapsackContinuous l (S : ℝ) := by
    ext u
    simp [binaryKnapsackContinuous, rowKnapsackContinuous, forall_and]
  rw [hdisc, convexHull_pi, hcont]
  refine Set.pi_congr rfl fun _ _ ↦ convexHull_rowKnapsackDiscrete_eq l S

/-- Canonical linear equivalence flattening `Fin (n_t * l) → ℝ` onto time-indexed matrices
`Fin n_t → Fin l → ℝ` via `finProdFinEquiv`. -/
def knapsackFlatLinearEquiv (n_t l : ℕ) :
    (Fin (n_t * l) → ℝ) ≃ₗ[ℝ] (Fin n_t → Fin l → ℝ) where
  toFun x t j := x (finProdFinEquiv (t, j))
  invFun u k := u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv u := by ext t j; simp [finProdFinEquiv.symm_apply_apply]

@[simp]
theorem knapsackFlatLinearEquiv_apply (n_t l : ℕ) (x : Fin (n_t * l) → ℝ)
    (t : Fin n_t) (j : Fin l) :
    knapsackFlatLinearEquiv n_t l x t j = x (finProdFinEquiv (t, j)) := rfl

@[simp]
theorem knapsackFlatLinearEquiv_symm_apply (n_t l : ℕ) (u : Fin n_t → Fin l → ℝ)
    (k : Fin (n_t * l)) :
    (knapsackFlatLinearEquiv n_t l).symm u k =
      u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

/-- Flattened continuous time-coupled binary knapsack polytope in `Fin (n_t * l) → ℝ`. -/
def knapsackFlatContinuous (n_t l : ℕ) (S : ℝ) : Set (Fin (n_t * l) → ℝ) :=
  {x | (∀ k, x k ∈ Icc 0 1) ∧
    (∀ t : Fin n_t, ∑ j : Fin l, x (finProdFinEquiv (t, j)) ≤ S)}

/-- Flattened discrete time-coupled binary knapsack set in `Fin (n_t * l) → ℝ`. -/
def knapsackFlatDiscrete (n_t l : ℕ) (S : ℝ) : Set (Fin (n_t * l) → ℝ) :=
  {x | (∀ k, x k = 0 ∨ x k = 1) ∧
    (∀ t : Fin n_t, ∑ j : Fin l, x (finProdFinEquiv (t, j)) ≤ S)}

@[simp, grind =]
theorem mem_knapsackFlatContinuous_iff {n_t l : ℕ} {S : ℝ} {x : Fin (n_t * l) → ℝ} :
    x ∈ knapsackFlatContinuous n_t l S ↔
      (∀ k, x k ∈ Icc 0 1) ∧
        (∀ t : Fin n_t, ∑ j : Fin l, x (finProdFinEquiv (t, j)) ≤ S) := Iff.rfl

@[simp, grind =]
theorem mem_knapsackFlatDiscrete_iff {n_t l : ℕ} {S : ℝ} {x : Fin (n_t * l) → ℝ} :
    x ∈ knapsackFlatDiscrete n_t l S ↔
      (∀ k, x k = 0 ∨ x k = 1) ∧
        (∀ t : Fin n_t, ∑ j : Fin l, x (finProdFinEquiv (t, j)) ≤ S) := Iff.rfl

private lemma knapsackFlatLinearEquiv_image_continuous (n_t l : ℕ) (S : ℝ) :
    (knapsackFlatLinearEquiv n_t l) '' knapsackFlatContinuous n_t l S =
      binaryKnapsackContinuous n_t l S := by
  ext u
  rw [(knapsackFlatLinearEquiv n_t l).image_eq_preimage_symm]
  simp only [Set.mem_preimage, mem_knapsackFlatContinuous_iff, mem_binaryKnapsackContinuous_iff,
    knapsackFlatLinearEquiv_symm_apply, finProdFinEquiv.symm_apply_apply]
  refine and_congr ⟨fun h t j ↦ ?_, fun h k ↦ h _ _⟩ Iff.rfl
  have htj := h (finProdFinEquiv (t, j))
  rwa [finProdFinEquiv.symm_apply_apply] at htj

private lemma knapsackFlatLinearEquiv_image_discrete (n_t l : ℕ) (S : ℝ) :
    (knapsackFlatLinearEquiv n_t l) '' knapsackFlatDiscrete n_t l S =
      binaryKnapsackDiscrete n_t l S := by
  ext u
  rw [(knapsackFlatLinearEquiv n_t l).image_eq_preimage_symm]
  simp only [Set.mem_preimage, mem_knapsackFlatDiscrete_iff, mem_binaryKnapsackDiscrete_iff,
    knapsackFlatLinearEquiv_symm_apply, finProdFinEquiv.symm_apply_apply]
  refine and_congr ⟨fun h t j ↦ ?_, fun h k ↦ h _ _⟩ Iff.rfl
  have htj := h (finProdFinEquiv (t, j))
  rwa [finProdFinEquiv.symm_apply_apply] at htj

/-- Integral-vertex convex hull theorem for the flattened time-coupled binary knapsack set in
`Fin (n_t * l) → ℝ`. -/
theorem convexHull_knapsackFlatDiscrete_eq (n_t l S : ℕ) :
    convexHull ℝ (knapsackFlatDiscrete n_t l (S : ℝ)) =
      knapsackFlatContinuous n_t l (S : ℝ) := by
  apply (knapsackFlatLinearEquiv n_t l).injective.image_injective
  change (knapsackFlatLinearEquiv n_t l).toLinearMap ''
      convexHull ℝ (knapsackFlatDiscrete n_t l (S : ℝ)) =
    (knapsackFlatLinearEquiv n_t l).toLinearMap '' knapsackFlatContinuous n_t l (S : ℝ)
  rw [LinearMap.image_convexHull]
  change convexHull ℝ ((knapsackFlatLinearEquiv n_t l) '' knapsackFlatDiscrete n_t l (S : ℝ)) =
    (knapsackFlatLinearEquiv n_t l) '' knapsackFlatContinuous n_t l (S : ℝ)
  rw [knapsackFlatLinearEquiv_image_discrete, convexHull_binaryKnapsackDiscrete_eq,
    knapsackFlatLinearEquiv_image_continuous]

private lemma concaveBinaryPenalty_symm_knapsackFlatLinearEquiv (n_t l : ℕ)
    (u : Fin n_t → Fin l → ℝ) :
    concaveBinaryPenalty ((knapsackFlatLinearEquiv n_t l).symm u) =
      ∑ t : Fin n_t, concaveBinaryPenalty (u t) := by
  rw [concaveBinaryPenalty_def]
  have heq : (∑ k : Fin (n_t * l),
      (knapsackFlatLinearEquiv n_t l).symm u k *
        (1 - (knapsackFlatLinearEquiv n_t l).symm u k)) =
      ∑ p : Fin n_t × Fin l, u p.1 p.2 * (1 - u p.1 p.2) := by
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ rfl
  rw [heq, Fintype.sum_prod_type]
  rfl

private lemma sum_abs_sub_symm_knapsackFlatLinearEquiv (n_t l : ℕ)
    (u v : Fin n_t → Fin l → ℝ) :
    ∑ k : Fin (n_t * l),
      |(knapsackFlatLinearEquiv n_t l).symm u k - (knapsackFlatLinearEquiv n_t l).symm v k| =
      ∑ t : Fin n_t, ∑ j : Fin l, |u t j - v t j| := by
  have heq : (∑ k : Fin (n_t * l),
      |(knapsackFlatLinearEquiv n_t l).symm u k - (knapsackFlatLinearEquiv n_t l).symm v k|) =
      ∑ p : Fin n_t × Fin l, |u p.1 p.2 - v p.1 p.2| := by
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ rfl
  rw [heq, Fintype.sum_prod_type]

/-- Exact concave binary penalty equivalence on the flattened time-coupled binary knapsack polytope
in `Fin (n_t * l) → ℝ` for any integer capacity `S : ℕ` and $\ell_1$-Lipschitz objective `g`. -/
theorem exists_exact_knapsackFlat_penalty (n_t l S : ℕ)
    {g : (Fin (n_t * l) → ℝ) → ℝ}
    (hg : ∃ L ≥ 0, ∀ x ∈ knapsackFlatContinuous n_t l (S : ℝ),
      ∀ y ∈ knapsackFlatContinuous n_t l (S : ℝ), |g x - g y| ≤ L * ∑ k, |x k - y k|) :
    ∃ ε_tilde > 0, ∀ ε ∈ Set.Ioc 0 ε_tilde,
      (∀ u ∈ knapsackFlatContinuous n_t l (S : ℝ),
        IsMinOn (fun x ↦ g x + (1 / ε) * concaveBinaryPenalty x)
          (knapsackFlatContinuous n_t l (S : ℝ)) u ↔
          u ∈ knapsackFlatDiscrete n_t l (S : ℝ) ∧
            IsMinOn g (knapsackFlatDiscrete n_t l (S : ℝ)) u) ∧
      (∃ u ∈ knapsackFlatDiscrete n_t l (S : ℝ),
        IsMinOn g (knapsackFlatDiscrete n_t l (S : ℝ)) u) := by
  have hVne : (knapsackFlatDiscrete n_t l (S : ℝ)).Nonempty :=
    ⟨0, fun _ ↦ Or.inl rfl, fun _ ↦ by simp⟩
  have hV : ∀ v ∈ knapsackFlatDiscrete n_t l (S : ℝ), ∀ k, v k = 0 ∨ v k = 1 :=
    fun _ hv k ↦ hv.1 k
  rw [← convexHull_knapsackFlatDiscrete_eq n_t l S] at hg ⊢
  exact exists_exact_concaveBinaryPenalty hVne hV hg

/-- Exact concave binary penalty equivalence on the flattened time-coupled binary knapsack polytope
in `Fin (n_t * l) → ℝ` for any quadratic objective and integer capacity `S : ℕ`. -/
theorem exists_exact_knapsackFlat_penalty_of_quadratic (n_t l S : ℕ)
    (Q : Matrix (Fin (n_t * l)) (Fin (n_t * l)) ℝ) (c : Fin (n_t * l) → ℝ) (d : ℝ) :
    ∃ ε_tilde > 0, ∀ ε ∈ Set.Ioc 0 ε_tilde,
      (∀ u ∈ knapsackFlatContinuous n_t l (S : ℝ),
        IsMinOn (fun x ↦
          ((1 / 2) * dotProduct x (Q.mulVec x) - dotProduct c x + d) +
            (1 / ε) * concaveBinaryPenalty x)
          (knapsackFlatContinuous n_t l (S : ℝ)) u ↔
          u ∈ knapsackFlatDiscrete n_t l (S : ℝ) ∧
            IsMinOn (fun x ↦
              (1 / 2) * dotProduct x (Q.mulVec x) - dotProduct c x + d)
              (knapsackFlatDiscrete n_t l (S : ℝ)) u) ∧
      (∃ u ∈ knapsackFlatDiscrete n_t l (S : ℝ),
        IsMinOn (fun x ↦
          (1 / 2) * dotProduct x (Q.mulVec x) - dotProduct c x + d)
          (knapsackFlatDiscrete n_t l (S : ℝ)) u) := by
  have hVne : (knapsackFlatDiscrete n_t l (S : ℝ)).Nonempty :=
    ⟨0, fun _ ↦ Or.inl rfl, fun _ ↦ by simp⟩
  have hV : ∀ v ∈ knapsackFlatDiscrete n_t l (S : ℝ), ∀ k, v k = 0 ∨ v k = 1 :=
    fun _ hv k ↦ hv.1 k
  rw [← convexHull_knapsackFlatDiscrete_eq n_t l S]
  exact exists_exact_concaveBinaryPenalty_of_quadratic hVne hV Q c d

private lemma isMinOn_image_linearEquiv {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (f : F → ℝ) (S : Set E) (u : F) :
    IsMinOn f (e '' S) u ↔ IsMinOn (fun y ↦ f (e y)) S (e.symm u) := by
  constructor
  · intro hmin y hyS
    have hle := hmin (Set.mem_image_of_mem e hyS)
    change f u ≤ f (e y) at hle
    change f (e (e.symm u)) ≤ f (e y)
    rwa [e.apply_symm_apply]
  · rintro hmin _ ⟨y, hyS, rfl⟩
    have hle := hmin hyS
    change f (e (e.symm u)) ≤ f (e y) at hle
    change f u ≤ f (e y)
    rwa [e.apply_symm_apply] at hle

/-- Exact concave binary penalty equivalence on the time-coupled binary knapsack polytope
`binaryKnapsackContinuous n_t l (S : ℝ)` for any integer capacity `S : ℕ` and $\ell_1$-Lipschitz
objective `g : (Fin n_t → Fin l → ℝ) → ℝ`. -/
theorem exists_exact_binaryKnapsack_penalty (n_t l S : ℕ)
    {g : (Fin n_t → Fin l → ℝ) → ℝ}
    (hg : ∃ L ≥ 0, ∀ x ∈ binaryKnapsackContinuous n_t l (S : ℝ),
      ∀ y ∈ binaryKnapsackContinuous n_t l (S : ℝ),
        |g x - g y| ≤ L * ∑ t : Fin n_t, ∑ j : Fin l, |x t j - y t j|) :
    ∃ ε_tilde > 0, ∀ ε ∈ Set.Ioc 0 ε_tilde,
      (∀ u ∈ binaryKnapsackContinuous n_t l (S : ℝ),
        IsMinOn (fun x ↦ g x + (1 / ε) * ∑ t : Fin n_t, concaveBinaryPenalty (x t))
          (binaryKnapsackContinuous n_t l (S : ℝ)) u ↔
          u ∈ binaryKnapsackDiscrete n_t l (S : ℝ) ∧
            IsMinOn g (binaryKnapsackDiscrete n_t l (S : ℝ)) u) ∧
      (∃ u ∈ binaryKnapsackDiscrete n_t l (S : ℝ),
        IsMinOn g (binaryKnapsackDiscrete n_t l (S : ℝ)) u) := by
  let e := knapsackFlatLinearEquiv n_t l
  obtain ⟨L, hL0, hLip⟩ := hg
  have hg_flat : ∃ L ≥ 0, ∀ x ∈ knapsackFlatContinuous n_t l (S : ℝ),
      ∀ y ∈ knapsackFlatContinuous n_t l (S : ℝ),
        |g (e x) - g (e y)| ≤ L * ∑ k, |x k - y k| := by
    refine ⟨L, hL0, fun x hx y hy ↦ ?_⟩
    have hex : e x ∈ binaryKnapsackContinuous n_t l (S : ℝ) :=
      knapsackFlatLinearEquiv_image_continuous n_t l (S : ℝ) ▸ Set.mem_image_of_mem e hx
    have hey : e y ∈ binaryKnapsackContinuous n_t l (S : ℝ) :=
      knapsackFlatLinearEquiv_image_continuous n_t l (S : ℝ) ▸ Set.mem_image_of_mem e hy
    have hsum : (∑ k : Fin (n_t * l), |x k - y k|) =
        ∑ t : Fin n_t, ∑ j : Fin l, |e x t j - e y t j| := by
      conv_lhs => rw [← e.symm_apply_apply x, ← e.symm_apply_apply y]
      exact sum_abs_sub_symm_knapsackFlatLinearEquiv n_t l (e x) (e y)
    rw [hsum]
    exact hLip (e x) hex (e y) hey
  obtain ⟨ε_tilde, hε_pos, hmain⟩ := exists_exact_knapsackFlat_penalty n_t l S hg_flat
  refine ⟨ε_tilde, hε_pos, fun ε hε ↦ ?_⟩
  obtain ⟨hiff, ⟨x₀, hx₀V, hx₀min⟩⟩ := hmain ε hε
  refine ⟨fun u huP ↦ ?_, ?_⟩
  · have hsymmP : e.symm u ∈ knapsackFlatContinuous n_t l (S : ℝ) := by
      rw [← knapsackFlatLinearEquiv_image_continuous n_t l (S : ℝ),
        e.image_eq_preimage_symm] at huP
      exact huP
    have hpen_eq : ∀ y : Fin (n_t * l) → ℝ,
        concaveBinaryPenalty y = ∑ t : Fin n_t, concaveBinaryPenalty (e y t) := by
      intro y
      conv_lhs => rw [← e.symm_apply_apply y]
      exact concaveBinaryPenalty_symm_knapsackFlatLinearEquiv n_t l (e y)
    have hmin_pen_iff :
        IsMinOn (fun x ↦ g x + (1 / ε) * ∑ t : Fin n_t, concaveBinaryPenalty (x t))
          (binaryKnapsackContinuous n_t l (S : ℝ)) u ↔
        IsMinOn (fun y ↦ g (e y) + (1 / ε) * concaveBinaryPenalty y)
          (knapsackFlatContinuous n_t l (S : ℝ)) (e.symm u) := by
      rw [← knapsackFlatLinearEquiv_image_continuous n_t l (S : ℝ), isMinOn_image_linearEquiv]
      have hpen_fn : (fun y ↦ g (e y) + (1 / ε) * ∑ t : Fin n_t, concaveBinaryPenalty (e y t)) =
          (fun y ↦ g (e y) + (1 / ε) * concaveBinaryPenalty y) := by
        ext y; rw [hpen_eq y]
      rw [hpen_fn]
    have hmem_V_iff : u ∈ binaryKnapsackDiscrete n_t l (S : ℝ) ↔
        e.symm u ∈ knapsackFlatDiscrete n_t l (S : ℝ) := by
      rw [← knapsackFlatLinearEquiv_image_discrete n_t l (S : ℝ), e.image_eq_preimage_symm]
      rfl
    have hmin_V_iff : IsMinOn g (binaryKnapsackDiscrete n_t l (S : ℝ)) u ↔
        IsMinOn (fun y ↦ g (e y)) (knapsackFlatDiscrete n_t l (S : ℝ)) (e.symm u) := by
      rw [← knapsackFlatLinearEquiv_image_discrete n_t l (S : ℝ), isMinOn_image_linearEquiv]
    rw [hmin_pen_iff, hmem_V_iff, hmin_V_iff]
    exact hiff (e.symm u) hsymmP
  · refine ⟨e x₀, knapsackFlatLinearEquiv_image_discrete n_t l (S : ℝ) ▸
        Set.mem_image_of_mem e hx₀V, ?_⟩
    rw [← knapsackFlatLinearEquiv_image_discrete n_t l (S : ℝ), isMinOn_image_linearEquiv,
      e.symm_apply_apply]
    exact hx₀min

/-- Exact concave binary penalty equivalence on `binaryKnapsackContinuous n_t l (S : ℝ)` for
any quadratic objective and integer capacity `S : ℕ`. -/
theorem exists_exact_binaryKnapsack_penalty_of_quadratic (n_t l S : ℕ)
    (Q : Matrix (Fin n_t × Fin l) (Fin n_t × Fin l) ℝ)
    (c : Fin n_t → Fin l → ℝ) (d : ℝ) :
    ∃ ε_tilde > 0, ∀ ε ∈ Set.Ioc 0 ε_tilde,
      (∀ u ∈ binaryKnapsackContinuous n_t l (S : ℝ),
        IsMinOn (fun x ↦
          ((1 / 2) * (∑ p : Fin n_t × Fin l, ∑ q : Fin n_t × Fin l,
            Q p q * x p.1 p.2 * x q.1 q.2) -
            (∑ t : Fin n_t, ∑ j : Fin l, c t j * x t j) + d) +
          (1 / ε) * ∑ t : Fin n_t, concaveBinaryPenalty (x t))
          (binaryKnapsackContinuous n_t l (S : ℝ)) u ↔
          u ∈ binaryKnapsackDiscrete n_t l (S : ℝ) ∧
            IsMinOn (fun x ↦
              (1 / 2) * (∑ p : Fin n_t × Fin l, ∑ q : Fin n_t × Fin l,
                Q p q * x p.1 p.2 * x q.1 q.2) -
                (∑ t : Fin n_t, ∑ j : Fin l, c t j * x t j) + d)
              (binaryKnapsackDiscrete n_t l (S : ℝ)) u) ∧
      (∃ u ∈ binaryKnapsackDiscrete n_t l (S : ℝ),
        IsMinOn (fun x ↦
          (1 / 2) * (∑ p : Fin n_t × Fin l, ∑ q : Fin n_t × Fin l,
            Q p q * x p.1 p.2 * x q.1 q.2) -
            (∑ t : Fin n_t, ∑ j : Fin l, c t j * x t j) + d)
          (binaryKnapsackDiscrete n_t l (S : ℝ)) u) := by
  let Q' : Matrix (Fin (n_t * l)) (Fin (n_t * l)) ℝ :=
    Matrix.of fun k₁ k₂ ↦ Q (finProdFinEquiv.symm k₁) (finProdFinEquiv.symm k₂)
  let c' : Fin (n_t * l) → ℝ := fun k ↦ c (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let e := knapsackFlatLinearEquiv n_t l
  let g : (Fin n_t → Fin l → ℝ) → ℝ := fun x ↦
    (1 / 2) * (∑ p : Fin n_t × Fin l, ∑ q : Fin n_t × Fin l,
      Q p q * x p.1 p.2 * x q.1 q.2) -
      (∑ t : Fin n_t, ∑ j : Fin l, c t j * x t j) + d
  have hg_eq : ∀ y : Fin (n_t * l) → ℝ,
      g (e y) = (1 / 2) * dotProduct y (Q'.mulVec y) - dotProduct c' y + d := by
    intro y
    simp only [g, e, knapsackFlatLinearEquiv_apply, dotProduct, Matrix.mulVec, Matrix.of_apply, Q',
      c']
    have hq : (∑ p : Fin n_t × Fin l, ∑ q : Fin n_t × Fin l,
        Q p q * y (finProdFinEquiv p) * y (finProdFinEquiv q)) =
        ∑ k₁ : Fin (n_t * l), y k₁ * ∑ k₂ : Fin (n_t * l),
          Q (finProdFinEquiv.symm k₁) (finProdFinEquiv.symm k₂) * y k₂ := by
      symm
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k₁ ↦ ?_
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k₂ ↦ ?_
      simp only [finProdFinEquiv.apply_symm_apply]
      ring
    have hl : (∑ t : Fin n_t, ∑ j : Fin l, c t j * y (finProdFinEquiv (t, j))) =
        ∑ k : Fin (n_t * l),
          c (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 * y k := by
      rw [← Fintype.sum_prod_type (fun p : Fin n_t × Fin l ↦ c p.1 p.2 * y (finProdFinEquiv p))]
      symm
      exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ by
        simp only [finProdFinEquiv.apply_symm_apply]
    rw [hq, hl]
  obtain ⟨L, hL0, hLip⟩ := exists_l1_lipschitz_quadratic_on_unitBox Q' c' d
  refine exists_exact_binaryKnapsack_penalty n_t l S ⟨L, hL0, fun x hx y hy ↦ ?_⟩
  have hsymm_x : e.symm x ∈ knapsackFlatContinuous n_t l (S : ℝ) := by
    rw [← knapsackFlatLinearEquiv_image_continuous n_t l (S : ℝ), e.image_eq_preimage_symm] at hx
    exact hx
  have hsymm_y : e.symm y ∈ knapsackFlatContinuous n_t l (S : ℝ) := by
    rw [← knapsackFlatLinearEquiv_image_continuous n_t l (S : ℝ), e.image_eq_preimage_symm] at hy
    exact hy
  have hgx : g x = (1 / 2) * dotProduct (e.symm x) (Q'.mulVec (e.symm x)) -
      dotProduct c' (e.symm x) + d := by
    simpa [e] using hg_eq (e.symm x)
  have hgy : g y = (1 / 2) * dotProduct (e.symm y) (Q'.mulVec (e.symm y)) -
      dotProduct c' (e.symm y) + d := by
    simpa [e] using hg_eq (e.symm y)
  change |g x - g y| ≤ L * ∑ t : Fin n_t, ∑ j : Fin l, |x t j - y t j|
  rw [hgx, hgy, ← sum_abs_sub_symm_knapsackFlatLinearEquiv n_t l x y]
  exact hLip (e.symm x) hsymm_x.1 (e.symm y) hsymm_y.1

end BinaryKnapsack

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private noncomputable def witnessTarget : Fin 2 → Fin 3 → ℝ
  | 0 => ![2 / 3, 2 / 3, 1 / 3]
  | 1 => ![3 / 4, 1 / 4, 2 / 3]

private def witnessOpt : Fin 2 → Fin 3 → ℝ
  | 0 => ![1, 1, 0]
  | 1 => ![1, 0, 1]

private noncomputable def witnessQuadObj (u : Fin 2 → Fin 3 → ℝ) : ℝ :=
  ∑ t : Fin 2, ∑ j : Fin 3, (u t j - witnessTarget t j) ^ 2

private lemma witnessOpt_mem_discrete :
    witnessOpt ∈ binaryKnapsackDiscrete 2 3 2 := by
  refine ⟨fun t j ↦ ?_, fun t ↦ ?_⟩
  · fin_cases t <;> fin_cases j <;> simp [witnessOpt]
  · fin_cases t <;> simp [witnessOpt, Fin.sum_univ_three] <;> norm_num

private lemma coord_pen_lower_bound {x a v ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hpen : (4 : ℝ) ≤ 1 / ε)
    (hcase : (a = 2 / 3 ∧ v = 1) ∨ (a = 3 / 4 ∧ v = 1) ∨
      (a = 1 / 3 ∧ v = 0) ∨ (a = 1 / 4 ∧ v = 0)) :
    (v - a) ^ 2 ≤ (x - a) ^ 2 + (1 / ε) * (x * (1 - x)) ∧
      ((v - a) ^ 2 = (x - a) ^ 2 + (1 / ε) * (x * (1 - x)) → x = v) := by
  have hmul : 4 * (x * (1 - x)) ≤ (1 / ε) * (x * (1 - x)) :=
    mul_le_mul_of_nonneg_right hpen (mul_nonneg hx0 (sub_nonneg.mpr hx1))
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · constructor
    · nlinarith
    · intro heq
      have hle4 : (x - 2 / 3) ^ 2 + 4 * (x * (1 - x)) ≤ (1 - 2 / 3 : ℝ) ^ 2 := by linarith
      nlinarith
  · constructor
    · nlinarith
    · intro heq
      have hle4 : (x - 3 / 4) ^ 2 + 4 * (x * (1 - x)) ≤ (1 - 3 / 4 : ℝ) ^ 2 := by linarith
      nlinarith
  · constructor
    · nlinarith
    · intro heq
      have hle4 : (x - 1 / 3) ^ 2 + 4 * (x * (1 - x)) ≤ (0 - 1 / 3 : ℝ) ^ 2 := by linarith
      nlinarith
  · constructor
    · nlinarith
    · intro heq
      have hle4 : (x - 1 / 4) ^ 2 + 4 * (x * (1 - x)) ≤ (0 - 1 / 4 : ℝ) ^ 2 := by linarith
      nlinarith

private lemma witness_coord_case (t : Fin 2) (j : Fin 3) :
    (witnessTarget t j = 2 / 3 ∧ witnessOpt t j = 1) ∨
    (witnessTarget t j = 3 / 4 ∧ witnessOpt t j = 1) ∨
    (witnessTarget t j = 1 / 3 ∧ witnessOpt t j = 0) ∨
    (witnessTarget t j = 1 / 4 ∧ witnessOpt t j = 0) := by
  fin_cases t <;> fin_cases j <;> simp [witnessTarget, witnessOpt]

private lemma witnessOpt_penalized_le_and_eq {u : Fin 2 → Fin 3 → ℝ} {ε : ℝ}
    (hu : ∀ t j, u t j ∈ Icc 0 1) (hpen : (4 : ℝ) ≤ 1 / ε) :
    witnessQuadObj witnessOpt ≤
      witnessQuadObj u + (1 / ε) * ∑ t : Fin 2, concaveBinaryPenalty (u t) ∧
    (witnessQuadObj u + (1 / ε) * ∑ t : Fin 2, concaveBinaryPenalty (u t) ≤
      witnessQuadObj witnessOpt → u = witnessOpt) := by
  have hcoord : ∀ t : Fin 2, ∀ j : Fin 3,
      (witnessOpt t j - witnessTarget t j) ^ 2 ≤
        (u t j - witnessTarget t j) ^ 2 + (1 / ε) * (u t j * (1 - u t j)) ∧
      ((witnessOpt t j - witnessTarget t j) ^ 2 =
        (u t j - witnessTarget t j) ^ 2 + (1 / ε) * (u t j * (1 - u t j)) →
        u t j = witnessOpt t j) :=
    fun t j ↦ coord_pen_lower_bound (hu t j).1 (hu t j).2 hpen (witness_coord_case t j)
  have hlow : witnessQuadObj witnessOpt ≤
      witnessQuadObj u + (1 / ε) * ∑ t : Fin 2, concaveBinaryPenalty (u t) := by
    simp only [witnessQuadObj, concaveBinaryPenalty_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ (hcoord t j).1
  refine ⟨hlow, fun hle ↦ ?_⟩
  have heq : witnessQuadObj u + (1 / ε) * ∑ t : Fin 2, concaveBinaryPenalty (u t) =
      witnessQuadObj witnessOpt := le_antisymm hle hlow
  ext t j
  have hsum_eq : (∑ t' : Fin 2, ∑ j' : Fin 3,
      ((u t' j' - witnessTarget t' j') ^ 2 + (1 / ε) * (u t' j' * (1 - u t' j')))) =
      ∑ t' : Fin 2, ∑ j' : Fin 3, (witnessOpt t' j' - witnessTarget t' j') ^ 2 := by
    have hsplit : witnessQuadObj u + (1 / ε) * ∑ t' : Fin 2, concaveBinaryPenalty (u t') =
        ∑ t' : Fin 2, ∑ j' : Fin 3,
          ((u t' j' - witnessTarget t' j') ^ 2 + (1 / ε) * (u t' j' * (1 - u t' j'))) := by
      simp only [witnessQuadObj, concaveBinaryPenalty_def, Finset.mul_sum,
        ← Finset.sum_add_distrib]
    simpa only [witnessQuadObj] using hsplit.symm.trans heq
  have hdiff_zero : (∑ t' : Fin 2, ∑ j' : Fin 3,
      (((u t' j' - witnessTarget t' j') ^ 2 + (1 / ε) * (u t' j' * (1 - u t' j'))) -
        (witnessOpt t' j' - witnessTarget t' j') ^ 2)) = 0 := by
    simp only [Finset.sum_sub_distrib, hsum_eq, sub_self]
  have ht_zero := (Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦
    Finset.sum_nonneg fun j' _ ↦ sub_nonneg.mpr (hcoord t' j').1).mp
    hdiff_zero t (Finset.mem_univ t)
  have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
    sub_nonneg.mpr (hcoord t j').1).mp ht_zero j (Finset.mem_univ j)
  exact (hcoord t j).2 (sub_eq_zero.mp hj_zero).symm

/-- Concrete example on `n_t = 2, l = 3, S = 2`: there exist a strictly convex quadratic objective
`g` and a fractional point `u₀ ∈ binaryKnapsackContinuous 2 3 2 \ binaryKnapsackDiscrete 2 3 2`
minimizing `g` with value `0`, whereas for every `ε ∈ Set.Ioc 0 (1 / 4)` the penalized continuous
minimizers over `binaryKnapsackContinuous 2 3 2` coincide with the discrete minimizers on
`binaryKnapsackDiscrete 2 3 2`. -/
theorem binaryKnapsack_fin2_fin3_exact_penalty_witness :
    ∃ (u₀ : Fin 2 → Fin 3 → ℝ) (g : (Fin 2 → Fin 3 → ℝ) → ℝ),
      u₀ ∈ binaryKnapsackContinuous 2 3 2 ∧
      g u₀ = 0 ∧
      u₀ ∉ binaryKnapsackDiscrete 2 3 2 ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 4),
        ∀ u ∈ binaryKnapsackContinuous 2 3 2,
          IsMinOn (fun x ↦ g x + (1 / ε) * ∑ t : Fin 2, concaveBinaryPenalty (x t))
            (binaryKnapsackContinuous 2 3 2) u ↔
            u ∈ binaryKnapsackDiscrete 2 3 2 ∧
              IsMinOn g (binaryKnapsackDiscrete 2 3 2) u) := by
  refine ⟨witnessTarget, witnessQuadObj, ?_, ?_, ?_, fun ε ⟨hε0, hε1⟩ u huP ↦ ?_⟩
  · refine ⟨fun t j ↦ ?_, fun t ↦ ?_⟩
    · fin_cases t <;> fin_cases j <;> simp [witnessTarget] <;> norm_num
    · fin_cases t <;> simp [witnessTarget, Fin.sum_univ_three] <;> norm_num
  · simp [witnessQuadObj]
  · intro hdisc
    have h00 := hdisc.1 0 0
    simp only [witnessTarget] at h00
    rcases h00 with h | h <;> norm_num at h
  · have hpen : (4 : ℝ) ≤ 1 / ε := by
      simpa using one_div_le_one_div_of_le hε0 hε1
    have hopt_pen : witnessQuadObj witnessOpt +
        (1 / ε) * ∑ t : Fin 2, concaveBinaryPenalty (witnessOpt t) = witnessQuadObj witnessOpt := by
      have hzero : ∀ t : Fin 2, concaveBinaryPenalty (witnessOpt t) = 0 :=
        fun t ↦ concaveBinaryPenalty_eq_zero_of_binary (witnessOpt_mem_discrete.1 t)
      simp [hzero]
    have hdisc_eq : ∀ v ∈ binaryKnapsackDiscrete 2 3 2,
        witnessQuadObj witnessOpt ≤ witnessQuadObj v ∧
          (witnessQuadObj v ≤ witnessQuadObj witnessOpt → v = witnessOpt) := by
      intro v hvV
      have hv_pen : (∑ t : Fin 2, concaveBinaryPenalty (v t)) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ concaveBinaryPenalty_eq_zero_of_binary (hvV.1 t)
      have hle_eq := witnessOpt_penalized_le_and_eq
        (binaryKnapsackDiscrete_subset_continuous 2 3 2 hvV).1 hpen
      simpa [hv_pen] using hle_eq
    constructor
    · intro hmin
      have hle_opt := hmin (binaryKnapsackDiscrete_subset_continuous 2 3 2 witnessOpt_mem_discrete)
      change witnessQuadObj u + (1 / ε) * ∑ t : Fin 2, concaveBinaryPenalty (u t) ≤
        witnessQuadObj witnessOpt + (1 / ε) * ∑ t : Fin 2, concaveBinaryPenalty (witnessOpt t)
        at hle_opt
      rw [hopt_pen] at hle_opt
      have hu_eq : u = witnessOpt := (witnessOpt_penalized_le_and_eq huP.1 hpen).2 hle_opt
      subst hu_eq
      exact ⟨witnessOpt_mem_discrete, fun v hvV ↦ (hdisc_eq v hvV).1⟩
    · rintro ⟨huV, hminV⟩
      have hu_eq : u = witnessOpt :=
        (hdisc_eq u huV).2 (hminV witnessOpt_mem_discrete)
      subst hu_eq
      intro x hxP
      change witnessQuadObj witnessOpt +
        (1 / ε) * ∑ t : Fin 2, concaveBinaryPenalty (witnessOpt t) ≤
        witnessQuadObj x + (1 / ε) * ∑ t : Fin 2, concaveBinaryPenalty (x t)
      linarith [(witnessOpt_penalized_le_and_eq hxP.1 hpen).1, hopt_pen]

private lemma fin1_knapsack_half_eq_zero {u : Fin 1 → Fin 1 → ℝ}
    (hu : u ∈ binaryKnapsackDiscrete 1 1 (1 / 2)) : u = 0 := by
  ext t j; fin_cases t; fin_cases j
  rcases hu.1 0 0 with h | h
  · exact h
  · have hle := hu.2 0; simp only [Fin.sum_univ_one] at hle; linarith

/-- Sharpness counterexample for non-integer capacity `S = 1 / 2` (`n_t = 1, l = 1`):
`binaryKnapsackDiscrete 1 1 (1 / 2) = {0}`, so its convex hull is `{0}`, whereas
`fun _ _ ↦ 1 / 2` lies in `binaryKnapsackContinuous 1 1 (1 / 2)`. -/
theorem convexHull_binaryKnapsackDiscrete_half_ne :
    convexHull ℝ (binaryKnapsackDiscrete 1 1 (1 / 2)) ≠
      binaryKnapsackContinuous 1 1 (1 / 2) := by
  have hdisc : binaryKnapsackDiscrete 1 1 (1 / 2) = {0} :=
    Set.ext fun u ↦ ⟨fin1_knapsack_half_eq_zero,
      fun h ↦ h ▸ ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ by simp⟩⟩
  let uHalf : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  have hhalf_mem : uHalf ∈ binaryKnapsackContinuous 1 1 (1 / 2) :=
    ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by simp [uHalf]⟩
  intro heq
  rw [hdisc, convexHull_singleton] at heq
  have hzero : uHalf = 0 := Set.mem_singleton_iff.mp (heq ▸ hhalf_mem)
  have h00 := congrFun (congrFun hzero 0) 0
  norm_num [uHalf] at h00

/-- Sharpness witness for `g u = -u 0 0` on `n_t = 1, l = 1, S = 1 / 2`: `0` is the unique
minimizer on `binaryKnapsackDiscrete 1 1 (1 / 2)`, `fun _ _ ↦ 1 / 2` strictly beats `0` on
`binaryKnapsackContinuous 1 1 (1 / 2)`, and exact penalty equivalence on
`binaryKnapsackContinuous 1 1 (1 / 2)` fails for every `ε ≥ 1 / 2` (in particular at the
Lipschitz-matched parameter `ε = 1`). -/
theorem binaryKnapsack_half_exact_penalty_failure_witness :
    let g : (Fin 1 → Fin 1 → ℝ) → ℝ := fun u ↦ -u 0 0
    (0 ∈ binaryKnapsackDiscrete 1 1 (1 / 2) ∧
      IsMinOn g (binaryKnapsackDiscrete 1 1 (1 / 2)) 0) ∧
    (¬ IsMinOn g (binaryKnapsackContinuous 1 1 (1 / 2)) 0) ∧
    (∀ ε : ℝ, 1 / 2 ≤ ε →
      ¬ (∀ u ∈ binaryKnapsackContinuous 1 1 (1 / 2),
        IsMinOn (fun x ↦ g x + (1 / ε) * ∑ t : Fin 1, concaveBinaryPenalty (x t))
          (binaryKnapsackContinuous 1 1 (1 / 2)) u ↔
          u ∈ binaryKnapsackDiscrete 1 1 (1 / 2) ∧
            IsMinOn g (binaryKnapsackDiscrete 1 1 (1 / 2)) u)) := by
  intro g
  have h0V : (0 : Fin 1 → Fin 1 → ℝ) ∈ binaryKnapsackDiscrete 1 1 (1 / 2) :=
    ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ by simp⟩
  have h0minV : IsMinOn g (binaryKnapsackDiscrete 1 1 (1 / 2)) 0 :=
    fun u hu ↦ by simp [fin1_knapsack_half_eq_zero hu]
  let uHalf : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  have hhalfP : uHalf ∈ binaryKnapsackContinuous 1 1 (1 / 2) :=
    ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by simp [uHalf]⟩
  have h0P : (0 : Fin 1 → Fin 1 → ℝ) ∈ binaryKnapsackContinuous 1 1 (1 / 2) :=
    binaryKnapsackDiscrete_subset_continuous 1 1 (1 / 2) h0V
  refine ⟨⟨h0V, h0minV⟩, fun hminP ↦ ?_, fun ε hε hequiv ↦ ?_⟩
  · have hle := hminP hhalfP
    simp only [g, uHalf, Pi.zero_apply, neg_zero] at hle
    norm_num at hle
  · have hε_pos : 0 < ε := lt_of_lt_of_le (by norm_num) hε
    have hle := ((hequiv 0 h0P).mpr ⟨h0V, h0minV⟩) hhalfP
    have hval0 : g 0 + (1 / ε) * ∑ t : Fin 1, concaveBinaryPenalty ((0 : Fin 1 → Fin 1 → ℝ) t) =
        0 := by simp [g]
    have hval_half : g uHalf + (1 / ε) * ∑ t : Fin 1, concaveBinaryPenalty (uHalf t) =
        -1 / 2 + (1 / ε) * (1 / 4) := by
      simp only [g, uHalf, concaveBinaryPenalty_def, Fin.sum_univ_one]; ring
    change g 0 + (1 / ε) * ∑ t : Fin 1, concaveBinaryPenalty ((0 : Fin 1 → Fin 1 → ℝ) t) ≤
      g uHalf + (1 / ε) * ∑ t : Fin 1, concaveBinaryPenalty (uHalf t) at hle
    rw [hval0, hval_half] at hle
    rcases eq_or_lt_of_le hε with rfl | hlt
    · have hmin_half : IsMinOn
          (fun x ↦ g x + (1 / (1 / 2 : ℝ)) * ∑ t : Fin 1, concaveBinaryPenalty (x t))
          (binaryKnapsackContinuous 1 1 (1 / 2)) uHalf := by
        intro x hxP
        have hx0 : 0 ≤ x 0 0 := (hxP.1 0 0).1
        have hx_half : x 0 0 ≤ 1 / 2 := by simpa [Fin.sum_univ_one] using hxP.2 0
        have hx_eval : g x + (1 / (1 / 2 : ℝ)) * ∑ t : Fin 1, concaveBinaryPenalty (x t) =
            x 0 0 - 2 * x 0 0 ^ 2 := by
          simp only [g, concaveBinaryPenalty_def, Fin.sum_univ_one]; ring
        have hhalf_eval : g uHalf +
            (1 / (1 / 2 : ℝ)) * ∑ t : Fin 1, concaveBinaryPenalty (uHalf t) = 0 := by
          simp only [g, uHalf, concaveBinaryPenalty_def, Fin.sum_univ_one]; ring
        change g uHalf + (1 / (1 / 2 : ℝ)) * ∑ t : Fin 1, concaveBinaryPenalty (uHalf t) ≤
          g x + (1 / (1 / 2 : ℝ)) * ∑ t : Fin 1, concaveBinaryPenalty (x t)
        rw [hx_eval, hhalf_eval]; nlinarith
      have h00 := congrFun (congrFun (fin1_knapsack_half_eq_zero
        ((hequiv uHalf hhalfP).mp hmin_half).1) 0) 0
      norm_num [uHalf] at h00
    · have hinv_lt : 1 / ε < 2 := by
        simpa using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1 / 2) hlt
      linarith

/-- Small-penalty recovery witness on `n_t = 1, l = 1, S = 1 / 2`: for `g u = -u 0 0` and
`ε ∈ Set.Ioc 0 (1 / 4)`, the penalized objective `-u 0 0 + (1 / ε) * u 0 0 * (1 - u 0 0)`
still attains its unique minimum on `binaryKnapsackContinuous 1 1 (1 / 2)` at `0` because
`binaryKnapsackContinuous 1 1 (1 / 2) \ binaryKnapsackDiscrete 1 1 (1 / 2)` contains no other
binary points. -/
theorem binaryKnapsack_half_small_eps_witness :
    let g : (Fin 1 → Fin 1 → ℝ) → ℝ := fun u ↦ -u 0 0
    ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 4),
      ∀ u ∈ binaryKnapsackContinuous 1 1 (1 / 2),
        IsMinOn (fun x ↦ g x + (1 / ε) * ∑ t : Fin 1, concaveBinaryPenalty (x t))
          (binaryKnapsackContinuous 1 1 (1 / 2)) u ↔
          u ∈ binaryKnapsackDiscrete 1 1 (1 / 2) ∧
            IsMinOn g (binaryKnapsackDiscrete 1 1 (1 / 2)) u := by
  intro g ε ⟨hε0, hε1⟩ u huP
  have hpen : (4 : ℝ) ≤ 1 / ε := by simpa using one_div_le_one_div_of_le hε0 hε1
  have h0V : (0 : Fin 1 → Fin 1 → ℝ) ∈ binaryKnapsackDiscrete 1 1 (1 / 2) :=
    ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ by simp⟩
  have h0P : (0 : Fin 1 → Fin 1 → ℝ) ∈ binaryKnapsackContinuous 1 1 (1 / 2) :=
    binaryKnapsackDiscrete_subset_continuous 1 1 (1 / 2) h0V
  have h0minV : IsMinOn g (binaryKnapsackDiscrete 1 1 (1 / 2)) 0 :=
    fun v hv ↦ by simp [fin1_knapsack_half_eq_zero hv]
  have heval : ∀ x ∈ binaryKnapsackContinuous 1 1 (1 / 2),
      g x + (1 / ε) * ∑ t : Fin 1, concaveBinaryPenalty (x t) =
        x 0 0 * ((1 / ε) * (1 - x 0 0) - 1) := by
    intro x _; simp only [g, concaveBinaryPenalty_def, Fin.sum_univ_one]; ring
  have hval0 : g 0 + (1 / ε) * ∑ t : Fin 1, concaveBinaryPenalty ((0 : Fin 1 → Fin 1 → ℝ) t) =
      0 := by simp [g]
  constructor
  · intro hmin
    have hle := hmin h0P
    change g u + (1 / ε) * ∑ t : Fin 1, concaveBinaryPenalty (u t) ≤
      g 0 + (1 / ε) * ∑ t : Fin 1, concaveBinaryPenalty ((0 : Fin 1 → Fin 1 → ℝ) t) at hle
    rw [heval u huP, hval0] at hle
    have hu0 : 0 ≤ u 0 0 := (huP.1 0 0).1
    have hu_half : u 0 0 ≤ 1 / 2 := by simpa [Fin.sum_univ_one] using huP.2 0
    have hpos_fac : 1 ≤ (1 / ε) * (1 - u 0 0) - 1 := by nlinarith
    have hu_eq0 : u 0 0 = 0 := by nlinarith
    have hu_zero : u = 0 := by ext t j; fin_cases t; fin_cases j; exact hu_eq0
    subst hu_zero; exact ⟨h0V, h0minV⟩
  · rintro ⟨huV, _⟩ x hxP
    obtain rfl : u = 0 := fin1_knapsack_half_eq_zero huV
    change g 0 + (1 / ε) * ∑ t : Fin 1, concaveBinaryPenalty ((0 : Fin 1 → Fin 1 → ℝ) t) ≤
      g x + (1 / ε) * ∑ t : Fin 1, concaveBinaryPenalty (x t)
    rw [hval0, heval x hxP]
    have hx0 : 0 ≤ x 0 0 := (hxP.1 0 0).1
    have hx_half : x 0 0 ≤ 1 / 2 := by simpa [Fin.sum_univ_one] using hxP.2 0
    have hpos_fac : 1 ≤ (1 / ε) * (1 - x 0 0) - 1 := by nlinarith
    nlinarith

/-- Polytope sharpness witness: if `P` strictly contains `convexHull ℝ V` and admits a binary
point outside `V` (`V = {0}`, `P = [0, 1]` on `Fin 1`), then exact concave penalty equivalence
for `g u = -u 0` fails for every threshold `ε_tilde > 0`. -/
theorem not_exists_exact_concaveBinaryPenalty_of_ne_convexHull :
    let V : Set (Fin 1 → ℝ) := {0}
    let P : Set (Fin 1 → ℝ) := {u | u 0 ∈ Icc 0 1}
    let g : (Fin 1 → ℝ) → ℝ := fun u ↦ -u 0
    P ≠ convexHull ℝ V ∧
    ¬ (∃ ε_tilde > 0, ∀ ε ∈ Set.Ioc 0 ε_tilde,
      ∀ u ∈ P, IsMinOn (fun x ↦ g x + (1 / ε) * concaveBinaryPenalty x) P u ↔
        u ∈ V ∧ IsMinOn g V u) := by
  intro V P g
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have h1P : (1 : Fin 1 → ℝ) ∈ P := by simp [P]
    rw [heq, convexHull_singleton] at h1P
    have h10 := congrFun (Set.mem_singleton_iff.mp h1P) 0
    norm_num at h10
  · rintro ⟨ε_tilde, hε_pos, hequiv⟩
    have h0P : (0 : Fin 1 → ℝ) ∈ P := by simp [P]
    have h1P : (1 : Fin 1 → ℝ) ∈ P := by simp [P]
    have h0V : (0 : Fin 1 → ℝ) ∈ V := Set.mem_singleton 0
    have h0minV : IsMinOn g V 0 := fun u hu ↦ by simp [g, Set.mem_singleton_iff.mp hu]
    have hmin0 := (hequiv ε_tilde ⟨hε_pos, le_rfl⟩ 0 h0P).mpr ⟨h0V, h0minV⟩
    have hle := hmin0 h1P
    change g 0 + (1 / ε_tilde) * concaveBinaryPenalty (0 : Fin 1 → ℝ) ≤
      g 1 + (1 / ε_tilde) * concaveBinaryPenalty (1 : Fin 1 → ℝ) at hle
    simp only [g, concaveBinaryPenalty_zero, concaveBinaryPenalty_one, mul_zero, add_zero,
      Pi.zero_apply, Pi.one_apply, neg_zero] at hle
    norm_num at hle

end Witnesses

end Optimization
