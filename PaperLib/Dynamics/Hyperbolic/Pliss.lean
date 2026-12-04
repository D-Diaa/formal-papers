/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Pliss's Lemma for Bounded Real Sequences

Shifted partial sums, running maxima, and Pliss's density lemma for finite sequences of real numbers
in 0-indexed (`Finset.Ico` / `Finset.Icc 1 n`), 1-indexed (`Finset.Icc`), forward-suffix,
contracting, and multiplicative (`Real.exp`) forms, together with density-attaining maximum Pliss
time corollaries, equality rigidity, asymptotic optimality, and sharpness witnesses.

## Main definitions

* `PaperLib.Dynamics.plissPartialSum`: shifted partial sum $S_k = \sum_{i < k} (a_i - c_2)$.
* `PaperLib.Dynamics.plissRunningMax`: running maximum $M_k = \max_{0 \le j \le k} S_j$.
* `PaperLib.Dynamics.plissTimes`: 0-indexed expanding Pliss times $k \in [1, n]$ satisfying
  $(k - j) c_2 \le \sum_{i \in [j, k)} a_i$ for all $j < k$.
* `PaperLib.Dynamics.plissTimesIcc`: 1-indexed expanding Pliss times $j \in [1, n]$ satisfying
  $(j - m + 1) c_2 \le \sum_{i = m}^j a_i$ for all $1 \le m \le j$.
* `PaperLib.Dynamics.plissSuffixTimes`: forward-suffix Pliss times $m < n$ with every forward
  block average at least $c_2$.
* `PaperLib.Dynamics.plissContractingTimes`: 0-indexed contracting Pliss times $k \in [1, n]$ with
  every backward block average at most $c_2$.
* `PaperLib.Dynamics.plissMulTimes`: multiplicative Pliss times $k \in [1, n]$ with backward
  subproducts at least $\exp((k - j) c_2)$.

## Main results

* `PaperLib.Dynamics.plissRunningMax_le_iff`,
  `PaperLib.Dynamics.plissRunningMax_eq_plissPartialSum_iff`,
  `PaperLib.Dynamics.plissRunningMax_le_card_plissTimes_mul`: record-time characterization of
  Pliss times and telescoping upper bound on the running maximum.
* `PaperLib.Dynamics.pliss_lemma_mul`, `PaperLib.Dynamics.pliss_lemma`,
  `PaperLib.Dynamics.plissTimes_nonempty`, `PaperLib.Dynamics.exists_pliss_time_ge_density`:
  0-indexed additive Pliss lemma (deriving $c_2 < C$ automatically from $0 < n$, $c_2 < c_1$,
  $a_i \le C$, and $n c_1 \le \sum_{i < n} a_i$) and existence of a Pliss time
  $m \ge n (c_1 - c_2) / (C - c_2)$.
* `PaperLib.Dynamics.pliss_lemma_Icc_mul`, `PaperLib.Dynamics.pliss_lemma_Icc`,
  `PaperLib.Dynamics.plissTimesIcc_nonempty`, `PaperLib.Dynamics.exists_pliss_time_Icc_ge_density`:
  1-indexed additive Pliss lemma.
* `PaperLib.Dynamics.pliss_suffix_lemma`, `PaperLib.Dynamics.pliss_contracting_lemma`,
  `PaperLib.Dynamics.exists_pliss_contracting_time_ge_density`: forward-suffix and contracting
  variants.
* `PaperLib.Dynamics.pliss_mul_lemma`, `PaperLib.Dynamics.exists_pliss_mul_time_ge_density`:
  multiplicative Pliss lemma with expanding and reciprocal contracting subproduct bounds.
* `PaperLib.Dynamics.card_plissTimes_div_eq_iff`, `PaperLib.Dynamics.exists_pliss_density_close`,
  `PaperLib.Dynamics.exists_unbounded_plissTimes_density_lt`: exact rigidity of equality in the
  density bound, asymptotic optimality for $c_2 < c_1 \le C$, and necessity of the upper bound
  $a_i \le C$.

## References

* V. A. Pliss, *On a conjecture due to Smale*, Differentsial'nye Uravneniya **8** (1972), 268–282.
* R. Mañé, *Ergodic Theory and Differentiable Dynamics*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), vol. 8, Springer-Verlag, Berlin, 1987, Chapter IV, Lemma 11.8.

## Tags

Pliss lemma, hyperbolic times, nonuniformly hyperbolic dynamics, running maximum
-/

public section

namespace PaperLib.Dynamics

/-! ### Private arithmetic and interval-reindexing helpers -/

private lemma div_le_card_div_of_mul_le_card_mul {n : ℕ} {S : Finset ℕ} {p q : ℝ}
    (hn : 0 < n) (hq : 0 < q) (h : (n : ℝ) * p ≤ (S.card : ℝ) * q) :
    p / q ≤ (S.card : ℝ) / (n : ℝ) := by
  rwa [div_le_div_iff₀ hq (Nat.cast_pos.mpr hn), mul_comm p (n : ℝ)]

private lemma nonempty_of_pos_le_card_div {n : ℕ} {S : Finset ℕ} {r : ℝ}
    (hn : 0 < n) (hr : 0 < r) (h : r ≤ (S.card : ℝ) / (n : ℝ)) : S.Nonempty :=
  Finset.card_pos.mp <| Nat.cast_pos.mp <|
    (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp (lt_of_lt_of_le hr h)

private lemma card_le_max'_of_subset_Icc_one {n : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 n) (hS : S.Nonempty) : S.card ≤ S.max' hS := by
  have hsub_max : S ⊆ Finset.Icc 1 (S.max' hS) := fun x hx ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub hx)).1, Finset.le_max' S x hx⟩
  exact (Finset.card_le_card hsub_max).trans_eq (by simp)

private lemma mul_le_max'_of_div_le_card_div {n : ℕ} {S : Finset ℕ} {r : ℝ}
    (hn : 0 < n) (hsub : S ⊆ Finset.Icc 1 n) (hS : S.Nonempty)
    (hdens : r ≤ (S.card : ℝ) / (n : ℝ)) :
    (n : ℝ) * r ≤ (S.max' hS : ℝ) := by
  have hcard_le : (S.card : ℝ) ≤ (S.max' hS : ℝ) :=
    Nat.cast_le.mpr (card_le_max'_of_subset_Icc_one hsub hS)
  have hmul : (n : ℝ) * r ≤ (S.card : ℝ) := by
    rwa [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm] at hdens
  exact hmul.trans hcard_le

private lemma card_filter_succ_mem_of_subset_Icc {n : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 n) :
    ((Finset.range n).filter fun i ↦ i + 1 ∈ S).card = S.card := by
  apply Finset.card_bij (fun i _ ↦ i + 1)
  · intro i hi; exact (Finset.mem_filter.mp hi).2
  · intro i₁ _ i₂ _ h; omega
  · intro k hk
    have hk_Icc := Finset.mem_Icc.mp (hsub hk)
    refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    rwa [show k - 1 + 1 = k by omega]

private lemma Icc_one_eq_map_range (n : ℕ) :
    Finset.Icc 1 n = (Finset.range n).map ⟨fun i ↦ i + 1, add_left_injective 1⟩ := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun hk ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨i, hi, h⟩ ↦ h ▸ ⟨Nat.le_add_left 1 i, hi⟩⟩

private lemma sum_Icc_eq_sum_Ico_pred (a : ℕ → ℝ) {m j : ℕ} (hm1 : 1 ≤ m) :
    ∑ i ∈ Finset.Icc m j, a i = ∑ i ∈ Finset.Ico (m - 1) j, a (i + 1) := by
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_Ico]; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro k hk; rw [Finset.mem_Ico] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi; rw [Finset.mem_Icc] at hi; exact congrArg a (by omega)

private lemma sum_Ico_rev_eq (n : ℕ) (a : ℕ → ℝ) {j k : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.Ico j k, a (n - 1 - i) = ∑ i ∈ Finset.Ico (n - k) (n - j), a i := by
  refine Finset.sum_bij (fun i _ ↦ n - 1 - i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Ico] at hi₁ hi₂; omega
  · intro i hi; rw [Finset.mem_Ico] at hi
    exact ⟨n - 1 - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩

/-! ### Shifted partial sums and running maxima -/

section PlissPartialSums

/-- Shifted partial sum $S_k = \sum_{i < k} (a_i - c_2)$ of a sequence `a : ℕ → ℝ` relative to a
threshold `c₂ : ℝ`. -/
@[expose] def plissPartialSum (c₂ : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (a i - c₂)

/-- Definitional unfolding of `PaperLib.Dynamics.plissPartialSum`. -/
lemma plissPartialSum_def (c₂ : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    plissPartialSum c₂ a k = ∑ i ∈ Finset.range k, (a i - c₂) := rfl

@[simp, grind =] lemma plissPartialSum_zero (c₂ : ℝ) (a : ℕ → ℝ) : plissPartialSum c₂ a 0 = 0 := by
  simp [plissPartialSum_def]

@[simp, grind =] lemma plissPartialSum_succ (c₂ : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    plissPartialSum c₂ a (k + 1) = plissPartialSum c₂ a k + (a k - c₂) := by
  rw [plissPartialSum_def, plissPartialSum_def, Finset.sum_range_succ]

/-- Explicit decomposition $\sum_{i < k} (a_i - c_2) = (\sum_{i < k} a_i) - k c_2$. -/
lemma plissPartialSum_eq_sum_sub_mul (c₂ : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    plissPartialSum c₂ a k = (∑ i ∈ Finset.range k, a i) - (k : ℝ) * c₂ := by
  simp [plissPartialSum_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- For $j \le k$, the difference of shifted partial sums `plissPartialSum c₂ a k -
plissPartialSum c₂ a j` equals $(\sum_{i \in [j, k)} a_i) - (k - j) c_2$. -/
theorem plissPartialSum_sub_eq_sum_Ico (c₂ : ℝ) (a : ℕ → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    plissPartialSum c₂ a k - plissPartialSum c₂ a j =
      (∑ i ∈ Finset.Ico j k, a i) - ((k - j : ℕ) : ℝ) * c₂ := by
  rw [plissPartialSum_def, plissPartialSum_def, ← Finset.sum_Ico_eq_sub _ hjk,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- For $j \le k$, `plissPartialSum c₂ a j ≤ plissPartialSum c₂ a k` holds if and only if
$(k - j) c_2 \le \sum_{i \in [j, k)} a_i$. -/
theorem plissPartialSum_le_iff (c₂ : ℝ) (a : ℕ → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    plissPartialSum c₂ a j ≤ plissPartialSum c₂ a k ↔
      ((k - j : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Ico j k, a i := by
  rw [← sub_nonneg, plissPartialSum_sub_eq_sum_Ico c₂ a hjk, sub_nonneg]

/-- Running maximum $M_k = \max_{0 \le j \le k} \sum_{i < j} (a_i - c_2)$ of shifted partial
sums. -/
@[expose] def plissRunningMax (c₂ : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (plissRunningMax c₂ a k) (plissPartialSum c₂ a (k + 1))

/-- Definitional unfolding of `PaperLib.Dynamics.plissRunningMax`. -/
lemma plissRunningMax_def (c₂ : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    plissRunningMax c₂ a k = match k with
      | 0 => 0
      | m + 1 => max (plissRunningMax c₂ a m) (plissPartialSum c₂ a (m + 1)) := by cases k <;> rfl

@[simp, grind =] lemma plissRunningMax_zero (c₂ : ℝ) (a : ℕ → ℝ) :
    plissRunningMax c₂ a 0 = 0 := rfl

@[simp, grind =] lemma plissRunningMax_succ (c₂ : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    plissRunningMax c₂ a (k + 1) = max (plissRunningMax c₂ a k) (plissPartialSum c₂ a (k + 1)) :=
  rfl

/-- One-step monotonicity of `PaperLib.Dynamics.plissRunningMax`. -/
lemma plissRunningMax_le_succ (c₂ : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    plissRunningMax c₂ a k ≤ plissRunningMax c₂ a (k + 1) := le_max_left _ _

/-- The running maximum `plissRunningMax c₂ a` is monotone on `ℕ`. -/
theorem plissRunningMax_monotone (c₂ : ℝ) (a : ℕ → ℝ) : Monotone (plissRunningMax c₂ a) :=
  monotone_nat_of_le_succ (plissRunningMax_le_succ c₂ a)

/-- Nonnegativity of `PaperLib.Dynamics.plissRunningMax`. -/
lemma plissRunningMax_nonneg (c₂ : ℝ) (a : ℕ → ℝ) (k : ℕ) : 0 ≤ plissRunningMax c₂ a k :=
  plissRunningMax_monotone c₂ a (Nat.zero_le k)

/-- Running maximum dominates the partial sum at every index. -/
lemma plissPartialSum_le_plissRunningMax (c₂ : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    plissPartialSum c₂ a k ≤ plissRunningMax c₂ a k := by
  cases k with | zero => simp | succ k => exact le_max_right _ _

/-- The running maximum at index `k` is bounded above by `B` if and only if every shifted partial
sum `plissPartialSum c₂ a j` for $j \le k$ is bounded above by `B`. -/
@[grind =]
theorem plissRunningMax_le_iff (c₂ : ℝ) (a : ℕ → ℝ) (k : ℕ) (B : ℝ) :
    plissRunningMax c₂ a k ≤ B ↔ ∀ j ≤ k, plissPartialSum c₂ a j ≤ B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [plissRunningMax_succ, max_le_iff, ih]
    refine ⟨fun ⟨hk, hsucc⟩ j hj ↦ (Nat.of_le_succ hj).elim (hk j) (fun h ↦ h ▸ hsucc),
      fun h ↦ ⟨fun j hj ↦ h j (Nat.le_succ_of_le hj), h (k + 1) le_rfl⟩⟩

/-- Record-time characterization at any index $k \in \mathbb{N}$: `plissRunningMax c₂ a k =
plissPartialSum c₂ a k` holds if and only if $(k - j) c_2 \le \sum_{i \in [j, k)} a_i$ for all
$j < k$. -/
theorem plissRunningMax_eq_plissPartialSum_iff (c₂ : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    plissRunningMax c₂ a k = plissPartialSum c₂ a k ↔
      ∀ j < k, ((k - j : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Ico j k, a i := by
  rw [le_antisymm_iff, and_iff_left (plissPartialSum_le_plissRunningMax c₂ a k),
    plissRunningMax_le_iff]
  refine ⟨fun h j hjk ↦ (plissPartialSum_le_iff c₂ a hjk.le).mp (h j hjk.le), fun h j hjk ↦ ?_⟩
  rcases eq_or_lt_of_le hjk with rfl | hjlt
  · exact le_rfl
  · exact (plissPartialSum_le_iff c₂ a hjlt.le).mpr (h j hjlt)

/-- Successor record-time characterization: `plissRunningMax c₂ a (k + 1) =
plissPartialSum c₂ a (k + 1)` holds if and only if $(k + 1 - j) c_2 \le \sum_{i \in [j, k + 1)} a_i$
for all $j < k + 1$. -/
theorem plissRunningMax_succ_eq_plissPartialSum_iff (c₂ : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    plissRunningMax c₂ a (k + 1) = plissPartialSum c₂ a (k + 1) ↔
      ∀ j < k + 1, ((k + 1 - j : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Ico j (k + 1), a i :=
  plissRunningMax_eq_plissPartialSum_iff c₂ a (k + 1)

end PlissPartialSums

/-! ### 0-indexed additive Pliss lemma (`plissTimes ⊆ Finset.Icc 1 n`) -/

section AdditivePlissZeroIndexed

/-- Set of 0-indexed Pliss times $k \in [1, n]$ at which every backward block average from $j < k$
to $k$ is at least $c_2$: $(k - j) c_2 \le \sum_{i \in [j, k)} a_i$. -/
@[expose] noncomputable def plissTimes (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun k ↦ ∀ j < k, ((k - j : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Ico j k, a i

/-- Definitional unfolding of `PaperLib.Dynamics.plissTimes`. -/
lemma plissTimes_def (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) :
    plissTimes n c₂ a = (Finset.Icc 1 n).filter fun k ↦
      ∀ j < k, ((k - j : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Ico j k, a i := rfl

/-- Membership characterization for `PaperLib.Dynamics.plissTimes`. -/
lemma mem_plissTimes {n : ℕ} {c₂ : ℝ} {a : ℕ → ℝ} {k : ℕ} :
    k ∈ plissTimes n c₂ a ↔
      k ∈ Finset.Icc 1 n ∧ ∀ j < k, ((k - j : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Ico j k, a i := by
  simp [plissTimes_def]

/-- Every 0-indexed Pliss time lies in `Finset.Icc 1 n`. -/
lemma plissTimes_subset_Icc (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) :
    plissTimes n c₂ a ⊆ Finset.Icc 1 n := Finset.filter_subset _ _

/-- Membership in `plissTimes` implies membership in `Finset.Icc 1 n`. -/
lemma mem_Icc_of_mem_plissTimes {n : ℕ} {c₂ : ℝ} {a : ℕ → ℝ} {k : ℕ}
    (hk : k ∈ plissTimes n c₂ a) : k ∈ Finset.Icc 1 n := (mem_plissTimes.mp hk).1

/-- Lower bound on backward block sums `[j, k)` for `k ∈ plissTimes`. -/
lemma sum_Ico_ge_of_mem_plissTimes {n : ℕ} {c₂ : ℝ} {a : ℕ → ℝ} {k j : ℕ}
    (hk : k ∈ plissTimes n c₂ a) (hjk : j < k) :
    ((k - j : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Ico j k, a i := (mem_plissTimes.mp hk).2 j hjk

/-- Membership in `plissTimes n c₂ a` is equivalent to `k ∈ Finset.Icc 1 n` being a record time of
the running maximum `plissRunningMax c₂ a`. -/
lemma mem_plissTimes_iff_plissRunningMax_eq {n : ℕ} {c₂ : ℝ} {a : ℕ → ℝ} {k : ℕ} :
    k ∈ plissTimes n c₂ a ↔
      k ∈ Finset.Icc 1 n ∧ plissRunningMax c₂ a k = plissPartialSum c₂ a k := by
  rw [mem_plissTimes, plissRunningMax_eq_plissPartialSum_iff]

private lemma le_of_mem_plissTimes_pred {n : ℕ} {c₂ : ℝ} {a : ℕ → ℝ} {k : ℕ}
    (hk : k ∈ plissTimes n c₂ a) : c₂ ≤ a (k - 1) := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (mem_Icc_of_mem_plissTimes hk)).1
  have hlast := sum_Ico_ge_of_mem_plissTimes hk (j := k - 1) (by omega)
  have hIco : Finset.Ico (k - 1) k = {k - 1} := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hIco, show k - (k - 1) = 1 by omega, Finset.sum_singleton, Nat.cast_one, one_mul] at hlast
  exact hlast

/-- If $0 < n$, $c_2 < c_1$, $a_i \le C$ for all $i < n$, and $n c_1 \le \sum_{i < n} a_i$, then
automatically $c_1 \le C$ and $c_2 < C$. -/
theorem lt_upper_of_sum_ge_of_le {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, a i ≤ C) (hc : c₂ < c₁) (hsum : (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, a i) :
    c₂ < C := by
  have hle : ∑ i ∈ Finset.range n, a i ≤ (n : ℝ) * C := by
    calc
      ∑ i ∈ Finset.range n, a i ≤ ∑ _i ∈ Finset.range n, C :=
        Finset.sum_le_sum fun i hi ↦ hC i (Finset.mem_range.mp hi)
      _ = (n : ℝ) * C := by simp [Finset.sum_const, nsmul_eq_mul]
  have hc₁C : c₁ ≤ C := le_of_mul_le_mul_left (hsum.trans hle) (Nat.cast_pos.mpr hn)
  exact lt_of_lt_of_le hc hc₁C

private lemma plissRunningMax_succ_sub_le_of_mem {n : ℕ} {C c₂ : ℝ} {a : ℕ → ℝ} {i : ℕ}
    (hC : ∀ j < n, a j ≤ C) (hm : i + 1 ∈ plissTimes n c₂ a) :
    plissRunningMax c₂ a (i + 1) - plissRunningMax c₂ a i ≤ C - c₂ := by
  obtain ⟨hmem, heq⟩ := mem_plissTimes_iff_plissRunningMax_eq.mp hm
  have hi_lt : i < n := by rw [Finset.mem_Icc] at hmem; omega
  have hle := plissPartialSum_le_plissRunningMax c₂ a i
  have hai := hC i hi_lt
  rw [heq, plissPartialSum_succ]
  linarith

private lemma plissRunningMax_succ_sub_eq_zero_of_notMem {n : ℕ} {c₂ : ℝ} {a : ℕ → ℝ} {i : ℕ}
    (hi_lt : i < n) (hm : i + 1 ∉ plissTimes n c₂ a) :
    plissRunningMax c₂ a (i + 1) - plissRunningMax c₂ a i = 0 := by
  rw [mem_plissTimes_iff_plissRunningMax_eq, not_and] at hm
  have hmem : i + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hne : plissRunningMax c₂ a (i + 1) ≠ plissPartialSum c₂ a (i + 1) := hm hmem
  rcases max_choice (plissRunningMax c₂ a i) (plissPartialSum c₂ a (i + 1)) with h | h
  · rw [plissRunningMax_succ, h, sub_self]
  · exact (hne h).elim

/-- The running maximum at step `n` is bounded above by `|(plissTimes n c₂ a)| * (C - c₂)`
whenever $a_i \le C$ for all $i < n$. -/
theorem plissRunningMax_le_card_plissTimes_mul (n : ℕ) {C c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, a i ≤ C) :
    plissRunningMax c₂ a n ≤ ((plissTimes n c₂ a).card : ℝ) * (C - c₂) := by
  calc
    plissRunningMax c₂ a n
      = ∑ i ∈ Finset.range n, (plissRunningMax c₂ a (i + 1) - plissRunningMax c₂ a i) := by
        rw [Finset.sum_range_sub (fun k ↦ plissRunningMax c₂ a k) n, plissRunningMax_zero,
          sub_zero]
    _ ≤ ∑ i ∈ Finset.range n, (if i + 1 ∈ plissTimes n c₂ a then C - c₂ else 0) := by
        refine Finset.sum_le_sum fun i hi_range ↦ ?_
        split_ifs with hm
        · exact plissRunningMax_succ_sub_le_of_mem hC hm
        · rw [plissRunningMax_succ_sub_eq_zero_of_notMem (Finset.mem_range.mp hi_range) hm]
    _ = ((plissTimes n c₂ a).card : ℝ) * (C - c₂) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_filter_succ_mem_of_subset_Icc (plissTimes_subset_Icc n c₂ a)]

/-- **0-indexed additive Pliss lemma (division-free form)**: if $a_i \le C$ for all $i < n$ and
$n c_1 \le \sum_{i < n} a_i$, then
$n (c_1 - c_2) \le |\mathrm{plissTimes}\ n\ c_2\ a| \, (C - c_2)$. -/
theorem pliss_lemma_mul (n : ℕ) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, a i ≤ C) (hsum : (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, a i) :
    (n : ℝ) * (c₁ - c₂) ≤ ((plissTimes n c₂ a).card : ℝ) * (C - c₂) := by
  calc
    (n : ℝ) * (c₁ - c₂) = (n : ℝ) * c₁ - (n : ℝ) * c₂ := mul_sub (n : ℝ) c₁ c₂
    _ ≤ (∑ i ∈ Finset.range n, a i) - (n : ℝ) * c₂ := sub_le_sub_right hsum _
    _ = plissPartialSum c₂ a n := (plissPartialSum_eq_sum_sub_mul c₂ a n).symm
    _ ≤ plissRunningMax c₂ a n := plissPartialSum_le_plissRunningMax c₂ a n
    _ ≤ ((plissTimes n c₂ a).card : ℝ) * (C - c₂) := plissRunningMax_le_card_plissTimes_mul n hC

/-- **0-indexed additive Pliss lemma (density bound)**: if $0 < n$, $c_2 < c_1$, $a_i \le C$ for
all $i < n$, and $n c_1 \le \sum_{i < n} a_i$, then the density of Pliss times in $[1, n]$ is at
least $(c_1 - c_2) / (C - c_2)$ (with $c_2 < C$ deduced automatically). -/
theorem pliss_lemma {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, a i ≤ C) (hc : c₂ < c₁) (hsum : (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, a i) :
    (c₁ - c₂) / (C - c₂) ≤ ((plissTimes n c₂ a).card : ℝ) / (n : ℝ) := by
  have hcC : c₂ < C := lt_upper_of_sum_ge_of_le hn hC hc hsum
  exact div_le_card_div_of_mul_le_card_mul hn (sub_pos.mpr hcC) (pliss_lemma_mul n hC hsum)

/-- Existence of at least one 0-indexed Pliss time in $[1, n]$ whenever $0 < n$, $c_2 < c_1$,
$a_i \le C$ for $i < n$, and $n c_1 \le \sum_{i < n} a_i$. -/
theorem plissTimes_nonempty {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, a i ≤ C) (hc : c₂ < c₁) (hsum : (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, a i) :
    (plissTimes n c₂ a).Nonempty := by
  have hcC : c₂ < C := lt_upper_of_sum_ge_of_le hn hC hc hsum
  exact nonempty_of_pos_le_card_div hn
    (div_pos (sub_pos.mpr hc) (sub_pos.mpr hcC))
    (pliss_lemma hn hC hc hsum)

/-- **Maximum Pliss time lower bound**: under the hypotheses of Pliss's lemma, there exists a Pliss
time $m \in [1, n]$ with $m \ge n (c_1 - c_2) / (C - c_2)$ such that every backward block of length
$j \in [1, m]$ satisfies $j c_2 \le \sum_{i \in [m - j, m)} a_i$. -/
theorem exists_pliss_time_ge_density {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, a i ≤ C) (hc : c₂ < c₁) (hsum : (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, a i) :
    ∃ m ∈ Finset.Icc 1 n, (n : ℝ) * ((c₁ - c₂) / (C - c₂)) ≤ (m : ℝ) ∧
      ∀ j ∈ Finset.Icc 1 m, (j : ℝ) * c₂ ≤ ∑ i ∈ Finset.Ico (m - j) m, a i := by
  have hne := plissTimes_nonempty hn hC hc hsum
  set m := (plissTimes n c₂ a).max' hne
  have hm_mem : m ∈ plissTimes n c₂ a := Finset.max'_mem _ hne
  obtain ⟨hm_Icc, hm_pliss⟩ := mem_plissTimes.mp hm_mem
  refine ⟨m, hm_Icc,
    mul_le_max'_of_div_le_card_div hn (plissTimes_subset_Icc n c₂ a) hne
      (pliss_lemma hn hC hc hsum),
    fun j hj ↦ ?_⟩
  obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
  have hsub : m - (m - j) = j := by omega
  simpa [hsub] using hm_pliss (m - j) (by omega)

end AdditivePlissZeroIndexed

/-! ### 1-indexed additive Pliss lemma (`Finset.Icc 1 n`) -/

section AdditivePlissOneIndexed

/-- Set of 1-indexed Pliss times $j \in [1, n]$ such that every block sum $\sum_{i=m}^j a_i$ for
$1 \le m \le j$ is at least $(j - m + 1) c_2$. -/
@[expose] noncomputable def plissTimesIcc (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun j ↦
    ∀ m ≤ j, 1 ≤ m → ((j - m + 1 : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Icc m j, a i

/-- Definitional unfolding of `PaperLib.Dynamics.plissTimesIcc`. -/
lemma plissTimesIcc_def (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) :
    plissTimesIcc n c₂ a = (Finset.Icc 1 n).filter fun j ↦
      ∀ m ≤ j, 1 ≤ m → ((j - m + 1 : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Icc m j, a i := rfl

/-- Membership characterization for `PaperLib.Dynamics.plissTimesIcc`. -/
lemma mem_plissTimesIcc {n : ℕ} {c₂ : ℝ} {a : ℕ → ℝ} {j : ℕ} :
    j ∈ plissTimesIcc n c₂ a ↔
      j ∈ Finset.Icc 1 n ∧
        ∀ m ∈ Finset.Icc 1 j, ((j - m + 1 : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Icc m j, a i := by
  simp only [plissTimesIcc_def, Finset.mem_filter, Finset.mem_Icc, and_imp]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦
    ⟨fun h hm1 hmj ↦ h hmj hm1, fun h hmj hm1 ↦ h hm1 hmj⟩

/-- Every 1-indexed Pliss time lies in `Finset.Icc 1 n`. -/
lemma plissTimesIcc_subset_Icc (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) :
    plissTimesIcc n c₂ a ⊆ Finset.Icc 1 n := Finset.filter_subset _ _

/-- Membership in `plissTimesIcc` implies membership in `Finset.Icc 1 n`. -/
lemma mem_Icc_of_mem_plissTimesIcc {n : ℕ} {c₂ : ℝ} {a : ℕ → ℝ} {j : ℕ}
    (hj : j ∈ plissTimesIcc n c₂ a) : j ∈ Finset.Icc 1 n := (mem_plissTimesIcc.mp hj).1

/-- Lower bound on backward block sums `Icc m j` for `j ∈ plissTimesIcc`. -/
lemma sum_Icc_ge_of_mem_plissTimesIcc {n : ℕ} {c₂ : ℝ} {a : ℕ → ℝ} {j m : ℕ}
    (hj : j ∈ plissTimesIcc n c₂ a) (hm : m ∈ Finset.Icc 1 j) :
    ((j - m + 1 : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Icc m j, a i := (mem_plissTimesIcc.mp hj).2 m hm

/-- Shifting `a` by $1$ identifies `plissTimesIcc n c₂ a` with `plissTimes n c₂ (fun i ↦ a (i + 1))`
as identical subsets of `Finset.Icc 1 n`. -/
theorem plissTimesIcc_eq_plissTimes_shift (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) :
    plissTimesIcc n c₂ a = plissTimes n c₂ (fun i ↦ a (i + 1)) := by
  ext j; simp only [mem_plissTimesIcc, mem_plissTimes]
  refine and_congr_right fun _ ↦ ⟨fun h k hkj ↦ ?_, fun h m hm ↦ ?_⟩
  · have hk_eq : k + 1 - 1 = k := by omega
    have hlen : j - k = j - (k + 1) + 1 := by omega
    rw [hlen, ← hk_eq, ← sum_Icc_eq_sum_Ico_pred a (m := k + 1) (by omega)]
    exact h (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · obtain ⟨hm1, hmj⟩ := Finset.mem_Icc.mp hm
    rw [sum_Icc_eq_sum_Ico_pred a hm1, show j - m + 1 = j - (m - 1) by omega]
    exact h (m - 1) (by omega)

/-- **1-indexed additive Pliss lemma (division-free form)**: if $a_i \le C$ for $i \in [1, n]$ and
$n c_1 \le \sum_{i=1}^n a_i$, then $n (c_1 - c_2) \le |\mathrm{plissTimesIcc}\ n\ c_2\ a| \,
(C - c_2)$. -/
theorem pliss_lemma_Icc_mul (n : ℕ) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i ∈ Finset.Icc 1 n, a i ≤ C)
    (hsum : (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.Icc 1 n, a i) :
    (n : ℝ) * (c₁ - c₂) ≤ ((plissTimesIcc n c₂ a).card : ℝ) * (C - c₂) := by
  rw [plissTimesIcc_eq_plissTimes_shift]
  exact pliss_lemma_mul n (fun i hi ↦ hC (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    (by rwa [Icc_one_eq_map_range, Finset.sum_map] at hsum)

/-- **1-indexed additive Pliss lemma (density bound)**: if $0 < n$, $c_2 < c_1$, $a_i \le C$ for
$i \in [1, n]$, and $n c_1 \le \sum_{i=1}^n a_i$, then the density of 1-indexed Pliss times in
$[1, n]$ is at least $(c_1 - c_2) / (C - c_2)$ (with $c_2 < C$ deduced automatically). -/
theorem pliss_lemma_Icc {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i ∈ Finset.Icc 1 n, a i ≤ C) (hc : c₂ < c₁)
    (hsum : (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.Icc 1 n, a i) :
    (c₁ - c₂) / (C - c₂) ≤ ((plissTimesIcc n c₂ a).card : ℝ) / (n : ℝ) := by
  rw [plissTimesIcc_eq_plissTimes_shift]
  exact pliss_lemma hn (fun i hi ↦ hC (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hc
    (by rwa [Icc_one_eq_map_range, Finset.sum_map] at hsum)

/-- Existence of at least one 1-indexed Pliss time in $[1, n]$ whenever $0 < n$, $c_2 < c_1$,
$a_i \le C$ for $i \in [1, n]$, and $n c_1 \le \sum_{i=1}^n a_i$. -/
theorem plissTimesIcc_nonempty {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i ∈ Finset.Icc 1 n, a i ≤ C) (hc : c₂ < c₁)
    (hsum : (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.Icc 1 n, a i) :
    (plissTimesIcc n c₂ a).Nonempty := by
  rw [plissTimesIcc_eq_plissTimes_shift]
  exact plissTimes_nonempty hn (fun i hi ↦ hC (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hc
    (by rwa [Icc_one_eq_map_range, Finset.sum_map] at hsum)

/-- **1-indexed maximum Pliss time lower bound**: under the 1-indexed Pliss hypotheses, there
exists $j \in [1, n]$ with $j \ge n (c_1 - c_2) / (C - c_2)$ such that
$(j - m + 1) c_2 \le \sum_{i=m}^j a_i$ for all $m \in [1, j]$. -/
theorem exists_pliss_time_Icc_ge_density {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i ∈ Finset.Icc 1 n, a i ≤ C) (hc : c₂ < c₁)
    (hsum : (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.Icc 1 n, a i) :
    ∃ j ∈ Finset.Icc 1 n, (n : ℝ) * ((c₁ - c₂) / (C - c₂)) ≤ (j : ℝ) ∧
      ∀ m ∈ Finset.Icc 1 j, ((j - m + 1 : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Icc m j, a i := by
  have hne := plissTimesIcc_nonempty hn hC hc hsum
  set j := (plissTimesIcc n c₂ a).max' hne
  obtain ⟨hj_Icc, hj_pliss⟩ := mem_plissTimesIcc.mp (Finset.max'_mem _ hne)
  exact ⟨j, hj_Icc,
    mul_le_max'_of_div_le_card_div hn (plissTimesIcc_subset_Icc n c₂ a) hne
      (pliss_lemma_Icc hn hC hc hsum),
    hj_pliss⟩

end AdditivePlissOneIndexed

/-! ### Suffix (forward-block) and contracting additive Pliss lemmas -/

section SuffixAndContractingPliss

/-- Set of 0-indexed forward-suffix Pliss times $m < n$ at which every forward block average
$\sum_{i \in [m, k)} a_i$ for $m < k \le n$ is at least $(k - m) c_2$. -/
@[expose] noncomputable def plissSuffixTimes (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) : Finset ℕ :=
  (Finset.range n).filter fun m ↦
    ∀ k ≤ n, m < k → ((k - m : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Ico m k, a i

/-- Definitional unfolding of `PaperLib.Dynamics.plissSuffixTimes`. -/
lemma plissSuffixTimes_def (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) :
    plissSuffixTimes n c₂ a = (Finset.range n).filter fun m ↦
      ∀ k ≤ n, m < k → ((k - m : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Ico m k, a i := rfl

/-- Membership characterization for `PaperLib.Dynamics.plissSuffixTimes`. -/
lemma mem_plissSuffixTimes {n : ℕ} {c₂ : ℝ} {a : ℕ → ℝ} {m : ℕ} :
    m ∈ plissSuffixTimes n c₂ a ↔
      m < n ∧ ∀ k ∈ Finset.Icc (m + 1) n, ((k - m : ℕ) : ℝ) * c₂ ≤ ∑ i ∈ Finset.Ico m k, a i := by
  simp only [plissSuffixTimes_def, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦
    ⟨fun h ⟨hmk, hkn⟩ ↦ h hkn hmk, fun h hkn hmk ↦ h ⟨hmk, hkn⟩⟩

/-- Every suffix Pliss time lies in `Finset.range n`. -/
lemma plissSuffixTimes_subset_range (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) :
    plissSuffixTimes n c₂ a ⊆ Finset.range n := Finset.filter_subset _ _

/-- Order reversal $m \mapsto n - m$ bijects `plissSuffixTimes n c₂ a` with
`plissTimes n c₂ (fun i ↦ a (n - 1 - i))`. -/
lemma card_plissSuffixTimes_eq_card_plissTimes (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) :
    (plissSuffixTimes n c₂ a).card = (plissTimes n c₂ (fun i ↦ a (n - 1 - i))).card := by
  apply Finset.card_bij (fun m _ ↦ n - m)
  · intro m hm
    obtain ⟨hmn, h⟩ := mem_plissSuffixTimes.mp hm
    refine mem_plissTimes.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun j hj ↦ ?_⟩
    rw [sum_Ico_rev_eq n a hj.le (by omega), show n - (n - m) = m by omega,
      show n - m - j = (n - j) - m by omega]
    exact h (n - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · intro m₁ hm₁ m₂ hm₂ heq
    have h₁ := (mem_plissSuffixTimes.mp hm₁).1; have h₂ := (mem_plissSuffixTimes.mp hm₂).1; omega
  · intro k hk
    obtain ⟨hk_Icc, h⟩ := mem_plissTimes.mp hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk_Icc
    refine ⟨n - k, mem_plissSuffixTimes.mpr ⟨by omega, fun r hr ↦ ?_⟩, by omega⟩
    obtain ⟨hrm, hrn⟩ := Finset.mem_Icc.mp hr
    have h1 := h (n - r) (by omega)
    rw [sum_Ico_rev_eq n a (by omega) hkn, show n - (n - r) = r by omega,
      show k - (n - r) = r - (n - k) by omega] at h1
    exact h1

/-- **Suffix additive Pliss lemma (division-free form)**: if $a_i \le C$ for $i < n$ and
$n c_1 \le \sum_{i < n} a_i$, then $n (c_1 - c_2) \le |\mathrm{plissSuffixTimes}\ n\ c_2\ a| \,
(C - c_2)$. -/
theorem pliss_suffix_lemma_mul (n : ℕ) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, a i ≤ C) (hsum : (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, a i) :
    (n : ℝ) * (c₁ - c₂) ≤ ((plissSuffixTimes n c₂ a).card : ℝ) * (C - c₂) := by
  rw [card_plissSuffixTimes_eq_card_plissTimes]
  apply pliss_lemma_mul n (fun i hi ↦ hC (n - 1 - i) (by omega))
  have hrev := sum_Ico_rev_eq n a (Nat.zero_le n) le_rfl
  rw [Nat.sub_self, Nat.sub_zero, Nat.Ico_zero_eq_range] at hrev
  exact hsum.trans_eq hrev.symm

/-- **Suffix additive Pliss lemma (density bound)**: if $0 < n$, $c_2 < c_1$, $a_i \le C$ for
all $i < n$, and $n c_1 \le \sum_{i < n} a_i$, then the density of forward-suffix Pliss times in
`Finset.range n` is at least $(c_1 - c_2) / (C - c_2)$. -/
theorem pliss_suffix_lemma {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, a i ≤ C) (hc : c₂ < c₁) (hsum : (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, a i) :
    (c₁ - c₂) / (C - c₂) ≤ ((plissSuffixTimes n c₂ a).card : ℝ) / (n : ℝ) :=
  div_le_card_div_of_mul_le_card_mul hn
    (sub_pos.mpr (lt_upper_of_sum_ge_of_le hn hC hc hsum)) (pliss_suffix_lemma_mul n hC hsum)

/-- Existence of at least one forward-suffix Pliss time in `Finset.range n` under the Pliss
hypotheses. -/
theorem plissSuffixTimes_nonempty {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, a i ≤ C) (hc : c₂ < c₁) (hsum : (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, a i) :
    (plissSuffixTimes n c₂ a).Nonempty :=
  nonempty_of_pos_le_card_div hn
    (div_pos (sub_pos.mpr hc) (sub_pos.mpr (lt_upper_of_sum_ge_of_le hn hC hc hsum)))
    (pliss_suffix_lemma hn hC hc hsum)

/-- Set of 0-indexed contracting Pliss times $k \in [1, n]$ at which every backward block sum
$\sum_{i \in [j, k)} a_i$ for $j < k$ is bounded above by $(k - j) c_2$. -/
@[expose] noncomputable def plissContractingTimes (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun k ↦ ∀ j < k, ∑ i ∈ Finset.Ico j k, a i ≤ ((k - j : ℕ) : ℝ) * c₂

/-- Definitional unfolding of `PaperLib.Dynamics.plissContractingTimes`. -/
lemma plissContractingTimes_def (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) :
    plissContractingTimes n c₂ a = (Finset.Icc 1 n).filter fun k ↦
      ∀ j < k, ∑ i ∈ Finset.Ico j k, a i ≤ ((k - j : ℕ) : ℝ) * c₂ := rfl

/-- Membership characterization for `PaperLib.Dynamics.plissContractingTimes`. -/
lemma mem_plissContractingTimes {n : ℕ} {c₂ : ℝ} {a : ℕ → ℝ} {k : ℕ} :
    k ∈ plissContractingTimes n c₂ a ↔
      k ∈ Finset.Icc 1 n ∧ ∀ j < k, ∑ i ∈ Finset.Ico j k, a i ≤ ((k - j : ℕ) : ℝ) * c₂ := by
  simp [plissContractingTimes_def]

/-- Every contracting Pliss time lies in `Finset.Icc 1 n`. -/
lemma plissContractingTimes_subset_Icc (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) :
    plissContractingTimes n c₂ a ⊆ Finset.Icc 1 n := Finset.filter_subset _ _

/-- Negating the sequence identifies `plissContractingTimes n c₂ a` with
`plissTimes n (-c₂) (fun i ↦ -a i)`. -/
theorem plissContractingTimes_eq_plissTimes_neg (n : ℕ) (c₂ : ℝ) (a : ℕ → ℝ) :
    plissContractingTimes n c₂ a = plissTimes n (-c₂) (fun i ↦ -a i) := by
  ext k
  simp only [mem_plissContractingTimes, mem_plissTimes, Finset.sum_neg_distrib, mul_neg,
    neg_le_neg_iff]

/-- **Contracting additive Pliss lemma (division-free form)**: if $C \le a_i$ for all $i < n$ and
$\sum_{i < n} a_i \le n c_1$, then $n (c_2 - c_1) \le |\mathrm{plissContractingTimes}\ n\ c_2\ a|
\, (c_2 - C)$. -/
theorem pliss_contracting_lemma_mul (n : ℕ) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, C ≤ a i) (hsum : ∑ i ∈ Finset.range n, a i ≤ (n : ℝ) * c₁) :
    (n : ℝ) * (c₂ - c₁) ≤ ((plissContractingTimes n c₂ a).card : ℝ) * (c₂ - C) := by
  rw [plissContractingTimes_eq_plissTimes_neg]
  have h := pliss_lemma_mul n (C := -C) (c₁ := -c₁) (c₂ := -c₂) (a := fun i ↦ -a i)
    (fun i hi ↦ neg_le_neg (hC i hi))
    (by rw [Finset.sum_neg_distrib, mul_neg]; exact neg_le_neg hsum)
  linarith

/-- **Contracting additive Pliss lemma (density bound)**: if $0 < n$, $c_1 < c_2$, $C \le a_i$ for
all $i < n$, and $\sum_{i < n} a_i \le n c_1$, then the density of contracting Pliss times in
$[1, n]$ is at least $(c_2 - c_1) / (c_2 - C)$ (with $C < c_2$ deduced automatically). -/
theorem pliss_contracting_lemma {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, C ≤ a i) (hc : c₁ < c₂) (hsum : ∑ i ∈ Finset.range n, a i ≤ (n : ℝ) * c₁) :
    (c₂ - c₁) / (c₂ - C) ≤ ((plissContractingTimes n c₂ a).card : ℝ) / (n : ℝ) := by
  rw [plissContractingTimes_eq_plissTimes_neg]
  have h := pliss_lemma hn (C := -C) (c₁ := -c₁) (c₂ := -c₂) (a := fun i ↦ -a i)
    (fun i hi ↦ neg_le_neg (hC i hi)) (neg_lt_neg hc)
    (by rw [Finset.sum_neg_distrib, mul_neg]; exact neg_le_neg hsum)
  rwa [show (-c₁ - -c₂) / (-C - -c₂) = (c₂ - c₁) / (c₂ - C) by ring] at h

/-- Existence of at least one contracting Pliss time in $[1, n]$ when $0 < n$, $c_1 < c_2$,
$C \le a_i$ ($i < n$), and $\sum_{i < n} a_i \le n c_1$. -/
theorem plissContractingTimes_nonempty {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, C ≤ a i) (hc : c₁ < c₂) (hsum : ∑ i ∈ Finset.range n, a i ≤ (n : ℝ) * c₁) :
    (plissContractingTimes n c₂ a).Nonempty := by
  rw [plissContractingTimes_eq_plissTimes_neg]
  exact plissTimes_nonempty hn (C := -C) (c₁ := -c₁) (c₂ := -c₂)
    (fun i hi ↦ neg_le_neg (hC i hi)) (neg_lt_neg hc)
    (by rw [Finset.sum_neg_distrib, mul_neg]; exact neg_le_neg hsum)

/-- **Maximum contracting Pliss time lower bound**: under the contracting Pliss hypotheses, there
exists $m \in [1, n]$ with $m \ge n (c_2 - c_1) / (c_2 - C)$ such that
$\sum_{i \in [m - j, m)} a_i \le j c_2$ for all $j \in [1, m]$. -/
theorem exists_pliss_contracting_time_ge_density {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, C ≤ a i) (hc : c₁ < c₂) (hsum : ∑ i ∈ Finset.range n, a i ≤ (n : ℝ) * c₁) :
    ∃ m ∈ Finset.Icc 1 n, (n : ℝ) * ((c₂ - c₁) / (c₂ - C)) ≤ (m : ℝ) ∧
      ∀ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Ico (m - j) m, a i ≤ (j : ℝ) * c₂ := by
  obtain ⟨m, hm_Icc, hm_ge, hm_neg⟩ := exists_pliss_time_ge_density hn
    (C := -C) (c₁ := -c₁) (c₂ := -c₂) (a := fun i ↦ -a i)
    (fun i hi ↦ neg_le_neg (hC i hi)) (neg_lt_neg hc)
    (by rw [Finset.sum_neg_distrib, mul_neg]; exact neg_le_neg hsum)
  refine ⟨m, hm_Icc, by rwa [show (-c₁ - -c₂) / (-C - -c₂) = (c₂ - c₁) / (c₂ - C) by ring] at hm_ge,
    fun j hj ↦ ?_⟩
  have h := hm_neg j hj
  rwa [Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff] at h

end SuffixAndContractingPliss

/-! ### Multiplicative Pliss lemma -/

section MultiplicativePliss

/-- Set of 0-indexed multiplicative Pliss times $k \in [1, n]$ at which every backward subproduct
$\prod_{i \in [j, k)} u_i$ for $j < k$ is at least $\exp((k - j) c_2)$. -/
@[expose] noncomputable def plissMulTimes (n : ℕ) (c₂ : ℝ) (u : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun k ↦
    ∀ j < k, Real.exp (((k - j : ℕ) : ℝ) * c₂) ≤ ∏ i ∈ Finset.Ico j k, u i

/-- Definitional unfolding of `PaperLib.Dynamics.plissMulTimes`. -/
lemma plissMulTimes_def (n : ℕ) (c₂ : ℝ) (u : ℕ → ℝ) :
    plissMulTimes n c₂ u = (Finset.Icc 1 n).filter fun k ↦
      ∀ j < k, Real.exp (((k - j : ℕ) : ℝ) * c₂) ≤ ∏ i ∈ Finset.Ico j k, u i := rfl

/-- Membership characterization for `PaperLib.Dynamics.plissMulTimes`. -/
lemma mem_plissMulTimes {n : ℕ} {c₂ : ℝ} {u : ℕ → ℝ} {k : ℕ} :
    k ∈ plissMulTimes n c₂ u ↔
      k ∈ Finset.Icc 1 n ∧
        ∀ j < k, Real.exp (((k - j : ℕ) : ℝ) * c₂) ≤ ∏ i ∈ Finset.Ico j k, u i := by
  simp [plissMulTimes_def]

/-- Every multiplicative Pliss time lies in `Finset.Icc 1 n`. -/
lemma plissMulTimes_subset_Icc (n : ℕ) (c₂ : ℝ) (u : ℕ → ℝ) :
    plissMulTimes n c₂ u ⊆ Finset.Icc 1 n := Finset.filter_subset _ _

/-- For positive terms $u_i > 0$ ($i < n$), taking logarithms identifies `plissMulTimes n c₂ u`
with `plissTimes n c₂ (fun i ↦ Real.log (u i))`. -/
theorem plissMulTimes_eq_plissTimes_log {n : ℕ} (c₂ : ℝ) {u : ℕ → ℝ}
    (hu_pos : ∀ i < n, 0 < u i) :
    plissMulTimes n c₂ u = plissTimes n c₂ (fun i ↦ Real.log (u i)) := by
  ext k; simp only [mem_plissMulTimes, mem_plissTimes]
  refine and_congr_right fun hk_Icc ↦ forall₂_congr fun j _ ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk_Icc).2
  have hprod_pos : 0 < ∏ i ∈ Finset.Ico j k, u i :=
    Finset.prod_pos fun i hi ↦ hu_pos i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hkn)
  rw [← Real.le_log_iff_exp_le hprod_pos,
    Real.log_prod (fun i hi ↦ (hu_pos i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hkn)).ne')]

private lemma sum_log_ge_of_exp_le_prod {n : ℕ} {c₁ : ℝ} {u : ℕ → ℝ}
    (hu_pos : ∀ i < n, 0 < u i)
    (hprod : Real.exp ((n : ℝ) * c₁) ≤ ∏ i ∈ Finset.range n, u i) :
    (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, Real.log (u i) := by
  have hprod_pos : 0 < ∏ i ∈ Finset.range n, u i :=
    Finset.prod_pos fun i hi ↦ hu_pos i (Finset.mem_range.mp hi)
  rwa [← Real.log_prod (fun i hi ↦ (hu_pos i (Finset.mem_range.mp hi)).ne'),
    Real.le_log_iff_exp_le hprod_pos]

private lemma log_le_of_le_exp {n : ℕ} {C : ℝ} {u : ℕ → ℝ}
    (hu_pos : ∀ i < n, 0 < u i) (hu_le : ∀ i < n, u i ≤ Real.exp C) :
    ∀ i < n, Real.log (u i) ≤ C :=
  fun i hi ↦ (Real.log_le_iff_le_exp (hu_pos i hi)).mpr (hu_le i hi)

/-- **Multiplicative Pliss lemma (division-free form)**: if $0 < u_i \le e^C$ for all $i < n$ and
$e^{n c_1} \le \prod_{i < n} u_i$, then $n (c_1 - c_2) \le |\mathrm{plissMulTimes}\ n\ c_2\ u| \,
(C - c_2)$. -/
theorem pliss_mul_lemma_mul (n : ℕ) {C c₁ c₂ : ℝ} {u : ℕ → ℝ}
    (hu_pos : ∀ i < n, 0 < u i) (hu_le : ∀ i < n, u i ≤ Real.exp C)
    (hprod : Real.exp ((n : ℝ) * c₁) ≤ ∏ i ∈ Finset.range n, u i) :
    (n : ℝ) * (c₁ - c₂) ≤ ((plissMulTimes n c₂ u).card : ℝ) * (C - c₂) := by
  rw [plissMulTimes_eq_plissTimes_log c₂ hu_pos]
  exact pliss_lemma_mul n (log_le_of_le_exp hu_pos hu_le) (sum_log_ge_of_exp_le_prod hu_pos hprod)

/-- **Multiplicative Pliss lemma (density bound)**: if $0 < n$, $c_2 < c_1$, $0 < u_i \le e^C$ for
all $i < n$, and $e^{n c_1} \le \prod_{i < n} u_i$, then the density of multiplicative Pliss times
in $[1, n]$ is at least $(c_1 - c_2) / (C - c_2)$ (with $c_2 < C$ deduced automatically). -/
theorem pliss_mul_lemma {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {u : ℕ → ℝ}
    (hu_pos : ∀ i < n, 0 < u i) (hu_le : ∀ i < n, u i ≤ Real.exp C) (hc : c₂ < c₁)
    (hprod : Real.exp ((n : ℝ) * c₁) ≤ ∏ i ∈ Finset.range n, u i) :
    (c₁ - c₂) / (C - c₂) ≤ ((plissMulTimes n c₂ u).card : ℝ) / (n : ℝ) := by
  rw [plissMulTimes_eq_plissTimes_log c₂ hu_pos]
  exact pliss_lemma hn (log_le_of_le_exp hu_pos hu_le) hc (sum_log_ge_of_exp_le_prod hu_pos hprod)

/-- Existence of at least one multiplicative Pliss time in $[1, n]$ under the multiplicative Pliss
hypotheses. -/
theorem plissMulTimes_nonempty {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {u : ℕ → ℝ}
    (hu_pos : ∀ i < n, 0 < u i) (hu_le : ∀ i < n, u i ≤ Real.exp C) (hc : c₂ < c₁)
    (hprod : Real.exp ((n : ℝ) * c₁) ≤ ∏ i ∈ Finset.range n, u i) :
    (plissMulTimes n c₂ u).Nonempty := by
  rw [plissMulTimes_eq_plissTimes_log c₂ hu_pos]
  exact plissTimes_nonempty hn (log_le_of_le_exp hu_pos hu_le) hc
    (sum_log_ge_of_exp_le_prod hu_pos hprod)

/-- **Maximum multiplicative Pliss time lower bound (with reciprocal contraction bound)**: if
$0 < n$, $c_2 < c_1$, $0 < u_i \le e^C$ for all $i < n$, and $e^{n c_1} \le \prod_{i < n} u_i$,
then there exists $m \in [1, n]$ with $m \ge n (c_1 - c_2) / (C - c_2)$ such that for every
$j \in [1, m]$, both $\prod_{i \in [m - j, m)} u_i \ge e^{j c_2}$ and
$\prod_{i \in [m - j, m)} u_i^{-1} \le e^{-j c_2}$. -/
theorem exists_pliss_mul_time_ge_density {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {u : ℕ → ℝ}
    (hu_pos : ∀ i < n, 0 < u i) (hu_le : ∀ i < n, u i ≤ Real.exp C) (hc : c₂ < c₁)
    (hprod : Real.exp ((n : ℝ) * c₁) ≤ ∏ i ∈ Finset.range n, u i) :
    ∃ m ∈ Finset.Icc 1 n, (n : ℝ) * ((c₁ - c₂) / (C - c₂)) ≤ (m : ℝ) ∧
      (∀ j ∈ Finset.Icc 1 m, Real.exp ((j : ℝ) * c₂) ≤ ∏ i ∈ Finset.Ico (m - j) m, u i) ∧
      (∀ j ∈ Finset.Icc 1 m, ∏ i ∈ Finset.Ico (m - j) m, (u i)⁻¹ ≤ Real.exp (-(j : ℝ) * c₂)) := by
  obtain ⟨m, hm_Icc, hm_ge, hm_log⟩ := exists_pliss_time_ge_density hn
    (log_le_of_le_exp hu_pos hu_le) hc (sum_log_ge_of_exp_le_prod hu_pos hprod)
  have hmn : m ≤ n := (Finset.mem_Icc.mp hm_Icc).2
  have hexp : ∀ j ∈ Finset.Icc 1 m, Real.exp ((j : ℝ) * c₂) ≤ ∏ i ∈ Finset.Ico (m - j) m, u i :=
    fun j hj ↦ by
      have hprod_pos : 0 < ∏ i ∈ Finset.Ico (m - j) m, u i :=
        Finset.prod_pos fun i hi ↦ hu_pos i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hmn)
      rw [← Real.le_log_iff_exp_le hprod_pos,
        Real.log_prod (fun i hi ↦ (hu_pos i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hmn)).ne')]
      exact hm_log j hj
  refine ⟨m, hm_Icc, hm_ge, hexp, fun j hj ↦ ?_⟩
  rw [Finset.prod_inv_distrib, neg_mul, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (hexp j hj)

end MultiplicativePliss

/-! ### Sharp density attainment and unboundedness counterexample -/

section PlissSharpness

/-- For any constant sequence $a_i = C$ with $c_2 \le C$, every time in $[1, n]$ is a Pliss time. -/
theorem plissTimes_const_eq_Icc (n : ℕ) {C c₂ : ℝ} (hc : c₂ ≤ C) :
    plissTimes n c₂ (fun _ ↦ C) = Finset.Icc 1 n := by
  ext k; simp only [mem_plissTimes, and_iff_left_iff_imp]; intro _ _ _
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

/-- **Sharp density attainment**: for $0 < n$ and $c_2 < C$, the constant sequence $a_i = C$
satisfies all hypotheses of `pliss_lemma` with $c_1 = C$ and attains
`((plissTimes n c₂ a).card : ℝ) / n = (C - c₂) / (C - c₂) = 1` with exact equality. -/
theorem card_plissTimes_const_div_eq {n : ℕ} (hn : 0 < n) {C c₂ : ℝ} (hc : c₂ < C) :
    ((plissTimes n c₂ (fun _ ↦ C)).card : ℝ) / (n : ℝ) = (C - c₂) / (C - c₂) := by
  rw [plissTimes_const_eq_Icc n hc.le, Nat.card_Icc, Nat.add_sub_cancel,
    div_self (Nat.cast_ne_zero.mpr hn.ne'), div_self (sub_ne_zero.mpr hc.ne')]

/-- Nontrivial sharp density attainment witness: there exist $n \ge 2$, $C, c_1, c_2 \in
\mathbb{R}$, and `a : ℕ → ℝ` satisfying all hypotheses of `pliss_lemma` such that
`((plissTimes n c₂ a).card : ℝ) / n = (c₁ - c₂) / (C - c₂)` holds with exact equality. -/
theorem exists_nontrivial_pliss_sharp_density :
    ∃ (n : ℕ) (C c₁ c₂ : ℝ) (a : ℕ → ℝ),
      2 ≤ n ∧ c₂ < c₁ ∧ (∀ i < n, a i ≤ C) ∧
      (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, a i ∧
      ((plissTimes n c₂ a).card : ℝ) / (n : ℝ) = (c₁ - c₂) / (C - c₂) :=
  ⟨2, 1, 1, 0, fun _ ↦ 1, le_rfl, zero_lt_one, fun _ _ ↦ le_rfl, by norm_num,
    card_plissTimes_const_div_eq (by omega) zero_lt_one⟩

/-- Nontrivial proper-subset witness: for $n = 2$, $C = 2$, $c_1 = 1 / 2$, $c_2 = 0$, and
$a_0 = 2$, $a_1 = -1$, all hypotheses of `pliss_lemma` hold with $c_2 < c_1 < C$, and
`plissTimes 2 0 a = {1}` is a nonempty proper subset of `Finset.Icc 1 2`. -/
theorem exists_nontrivial_plissTimes_ssubset :
    ∃ (n : ℕ) (C c₁ c₂ : ℝ) (a : ℕ → ℝ),
      0 < n ∧ c₂ < c₁ ∧ c₁ < C ∧ (∀ i < n, a i ≤ C) ∧
      (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, a i ∧
      (plissTimes n c₂ a).Nonempty ∧ plissTimes n c₂ a ⊂ Finset.Icc 1 n := by
  let a : ℕ → ℝ := fun i ↦ if i = 0 then 2 else -1
  refine ⟨2, 2, 1 / 2, 0, a, by omega, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i _; dsimp only [a]; split_ifs <;> norm_num
  · norm_num [a, Finset.sum_range_succ]
  · refine ⟨1, mem_plissTimes.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, fun j hj ↦ ?_⟩⟩
    obtain rfl : j = 0 := by omega
    norm_num [a]
  · refine (Finset.ssubset_iff_of_subset (plissTimes_subset_Icc 2 0 a)).mpr
      ⟨2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun hmem ↦ ?_⟩
    have h1 := le_of_mem_plissTimes_pred hmem
    norm_num [a] at h1

/-- **Equality rigidity in Pliss's lemma**: under the hypotheses of `pliss_lemma` ($0 < n$,
$c_2 < c_1$, $a_i \le C$ for $i < n$, and $n c_1 \le \sum_{i < n} a_i$), exact equality
`((plissTimes n c₂ a).card : ℝ) / n = (c₁ - c₂) / (C - c₂)` holds if and only if $c_1 = C$ and
$a_i = C$ for all $i < n$. -/
theorem card_plissTimes_div_eq_iff {n : ℕ} (hn : 0 < n) {C c₁ c₂ : ℝ} {a : ℕ → ℝ}
    (hC : ∀ i < n, a i ≤ C) (hc : c₂ < c₁) (hsum : (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, a i) :
    ((plissTimes n c₂ a).card : ℝ) / (n : ℝ) = (c₁ - c₂) / (C - c₂) ↔
      c₁ = C ∧ ∀ i < n, a i = C := by
  have hcC : c₂ < C := lt_upper_of_sum_ge_of_le hn hC hc hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcC_pos : 0 < C - c₂ := sub_pos.mpr hcC
  constructor
  · intro heq
    -- Step 1: Collapse the Pliss inequality chain into equality at n and termwise on `range n`.
    have hmul_eq : (n : ℝ) * (c₁ - c₂) = ((plissTimes n c₂ a).card : ℝ) * (C - c₂) := by
      have h1 := (div_eq_div_iff hn_pos.ne' hcC_pos.ne').mp heq
      linarith
    have hS_le_M := plissPartialSum_le_plissRunningMax c₂ a n
    have hM_le_card := plissRunningMax_le_card_plissTimes_mul n (c₂ := c₂) hC
    have hnc_le_S : (n : ℝ) * (c₁ - c₂) ≤ plissPartialSum c₂ a n := by
      rw [mul_sub, plissPartialSum_eq_sum_sub_mul]
      exact sub_le_sub_right hsum _
    have hM_eq_card : plissRunningMax c₂ a n = ((plissTimes n c₂ a).card : ℝ) * (C - c₂) := by
      linarith
    have hS_eq_M : plissPartialSum c₂ a n = plissRunningMax c₂ a n := by linarith
    have hsum_tel :
        ∑ i ∈ Finset.range n, (plissRunningMax c₂ a (i + 1) - plissRunningMax c₂ a i) =
          ∑ i ∈ Finset.range n, (if i + 1 ∈ plissTimes n c₂ a then C - c₂ else 0) := by
      rw [Finset.sum_range_sub (fun k ↦ plissRunningMax c₂ a k) n, plissRunningMax_zero, sub_zero,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_filter_succ_mem_of_subset_Icc (plissTimes_subset_Icc n c₂ a), hM_eq_card]
    have hterm_le : ∀ i ∈ Finset.range n,
        plissRunningMax c₂ a (i + 1) - plissRunningMax c₂ a i ≤
          if i + 1 ∈ plissTimes n c₂ a then C - c₂ else 0 := fun i hi ↦ by
      split_ifs with hm
      · exact plissRunningMax_succ_sub_le_of_mem hC hm
      · rw [plissRunningMax_succ_sub_eq_zero_of_notMem (Finset.mem_range.mp hi) hm]
    have hterm_eq : ∀ i < n,
        plissRunningMax c₂ a (i + 1) - plissRunningMax c₂ a i =
          if i + 1 ∈ plissTimes n c₂ a then C - c₂ else 0 :=
      fun i hi ↦ (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_tel i (Finset.mem_range.mpr hi)
    -- Step 2: Propagate `S_k = M_k` backward from `k = n` down to `k = 0`.
    have hback : ∀ d ≤ n, plissPartialSum c₂ a (n - d) = plissRunningMax c₂ a (n - d) := by
      intro d hdn
      induction d with
      | zero => simpa using hS_eq_M
      | succ d ih =>
        have hlt : n - (d + 1) < n := by omega
        have hsucc : n - (d + 1) + 1 = n - d := by omega
        have hd_eq := ih (by omega)
        have hmem_nd : n - d ∈ plissTimes n c₂ a := mem_plissTimes_iff_plissRunningMax_eq.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hd_eq.symm⟩
        have ht := hterm_eq (n - (d + 1)) hlt
        rw [hsucc, ite_eq_left_iff.mpr fun h ↦ (h hmem_nd).elim, ← hd_eq, ← hsucc,
          plissPartialSum_succ] at ht
        linarith [plissPartialSum_le_plissRunningMax c₂ a (n - (d + 1)), hC (n - (d + 1)) hlt]
    -- Step 3: Deduce `a i = C` for all `i < n`, `plissTimes n c₂ a = Icc 1 n`, and `c₁ = C`.
    have ha_eq : ∀ i < n, a i = C := fun i hi ↦ by
      have hSi : plissPartialSum c₂ a i = plissRunningMax c₂ a i := by
        simpa [show n - (n - i) = i by omega] using hback (n - i) (by omega)
      have hSi1 : plissPartialSum c₂ a (i + 1) = plissRunningMax c₂ a (i + 1) := by
        simpa [show n - (n - 1 - i) = i + 1 by omega] using hback (n - 1 - i) (by omega)
      have hmem : i + 1 ∈ plissTimes n c₂ a := mem_plissTimes_iff_plissRunningMax_eq.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hSi1.symm⟩
      have ht := hterm_eq i hi
      rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, ← hSi1, ← hSi, plissPartialSum_succ] at ht
      linarith
    have hcard_all : plissTimes n c₂ a = Finset.Icc 1 n := by
      ext k; simp only [mem_plissTimes_iff_plissRunningMax_eq, and_iff_left_iff_imp]; intro hk
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      simpa [show n - (n - k) = k by omega] using (hback (n - k) (by omega)).symm
    rw [hcard_all, Nat.card_Icc, Nat.add_sub_cancel] at hmul_eq
    exact ⟨by linarith [mul_left_cancel₀ hn_pos.ne' hmul_eq], ha_eq⟩
  · rintro ⟨hc₁_eq, ha⟩
    subst hc₁_eq
    have hcongr : plissTimes n c₂ a = plissTimes n c₂ (fun _ ↦ c₁) := by
      ext k; simp only [mem_plissTimes]
      refine and_congr_right fun hk ↦ forall₂_congr fun j _ ↦ ?_
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [Finset.sum_congr rfl fun i hi ↦ ha i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hkn)]
    rw [hcongr]
    exact card_plissTimes_const_div_eq hn hcC

/-- **Asymptotic optimality for arbitrary $c_2 < c_1 \le C$**: for every $\varepsilon > 0$, there
exist $0 < n$ and a sequence `a : ℕ → ℝ` satisfying all hypotheses of `pliss_lemma` ($a_i \le C$
for $i < n$ and $n c_1 \le \sum_{i < n} a_i$) whose Pliss-time density satisfies
`((plissTimes n c₂ a).card : ℝ) / n < (c₁ - c₂) / (C - c₂) + ε`. -/
theorem exists_pliss_density_close {C c₁ c₂ ε : ℝ} (hc : c₂ < c₁) (hc₁C : c₁ ≤ C) (hε : 0 < ε) :
    ∃ (n : ℕ) (a : ℕ → ℝ), 0 < n ∧ (∀ i < n, a i ≤ C) ∧
      (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, a i ∧
      ((plissTimes n c₂ a).card : ℝ) / (n : ℝ) < (c₁ - c₂) / (C - c₂) + ε := by
  have hcC : c₂ < C := lt_of_lt_of_le hc hc₁C
  rcases eq_or_lt_of_le hc₁C with rfl | hlt
  · refine ⟨1, fun _ ↦ c₁, by omega, fun _ _ ↦ le_rfl, by simp, ?_⟩
    rw [card_plissTimes_const_div_eq (by omega) hc]; linarith
  · -- Step 1: Choose `n > 1 / ε` and cutoff `q = ⌊n * ρ⌋₊ + 1` with `n * ρ < q ≤ n`.
    set ρ := (c₁ - c₂) / (C - c₂)
    have hρ_pos : 0 < ρ := div_pos (sub_pos.mpr hc) (sub_pos.mpr hcC)
    have hρ_lt : ρ < 1 := (div_lt_one (sub_pos.mpr hcC)).mpr (sub_lt_sub_right hlt c₂)
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    set n := m + 1
    have hn_pos : 0 < n := by omega
    have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn_gt : 1 / ε < (n : ℝ) := hm.trans_le (by exact_mod_cast (by omega : m ≤ n))
    set q := ⌊(n : ℝ) * ρ⌋₊ + 1
    have hnq_pos : 0 < (n : ℝ) * ρ := mul_pos hn_real hρ_pos
    have hq_gt : (n : ℝ) * ρ < (q : ℝ) := by dsimp only [q]; push_cast; exact Nat.lt_floor_add_one _
    have hq_le_add : (q : ℝ) ≤ (n : ℝ) * ρ + 1 := by
      dsimp only [q]; push_cast; linarith [Nat.floor_le hnq_pos.le]
    have hqn : q ≤ n :=
      Nat.succ_le_of_lt ((Nat.floor_lt hnq_pos.le).mpr (mul_lt_of_lt_one_right hn_real hρ_lt))
    let δ : ℝ := ((q : ℝ) - (n : ℝ) * ρ) * (C - c₂) / (n : ℝ)
    have hδ_pos : 0 < δ := div_pos (mul_pos (sub_pos.mpr hq_gt) (sub_pos.mpr hcC)) hn_real
    let a : ℕ → ℝ := fun i ↦ if i < q then C else c₂ - δ
    refine ⟨n, a, hn_pos, fun i _ ↦ ?_, ?_, ?_⟩
    · dsimp only [a]
      split_ifs
      · exact le_rfl
      · linarith
    · -- Step 2: Verify the global sum lower bound `n * c₁ ≤ ∑_{i < n} a_i`.
      have hsplit : Finset.range n = Finset.range q ∪ Finset.Ico q n := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range q) (Finset.Ico q n) := Finset.disjoint_left.mpr
        fun i hi1 hi2 ↦ by rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
      have hsum1 : ∑ i ∈ Finset.range q, a i = (q : ℝ) * C := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ C) fun i hi ↦ by simp [a, Finset.mem_range.mp hi]]
        simp [Finset.sum_const, nsmul_eq_mul]
      have hsum2 : ∑ i ∈ Finset.Ico q n, a i = ((n - q : ℕ) : ℝ) * (c₂ - δ) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ c₂ - δ) fun i hi ↦ by
          have hnot : ¬ i < q := by rw [Finset.mem_Ico] at hi; omega
          simp [a, hnot]]
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hρ_mul : (n : ℝ) * ρ * (C - c₂) = (n : ℝ) * (c₁ - c₂) := by
        dsimp only [ρ]; rw [mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr hcC).ne']
      rw [hsplit, Finset.sum_union hdisj, hsum1, hsum2, Nat.cast_sub hqn]
      linarith [mul_div_cancel₀ (((q : ℝ) - (n : ℝ) * ρ) * (C - c₂)) hn_real.ne',
        show (0 : ℝ) ≤ (q : ℝ) * δ by positivity]
    · -- Step 3: Exclude every `k > q` via `a (k - 1) = c₂ - δ < c₂`, bounding density by `q / n`.
      have hsub_q : plissTimes n c₂ a ⊆ Finset.Icc 1 q := fun k hk ↦ by
        refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (mem_Icc_of_mem_plissTimes hk)).1, ?_⟩
        by_contra hkq
        have hlast := le_of_mem_plissTimes_pred hk
        have hk_not_lt : ¬ k - 1 < q := by omega
        simp only [a, hk_not_lt, ↓reduceIte] at hlast
        linarith
      have hcard_le : ((plissTimes n c₂ a).card : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_q).trans_eq (by simp)
      have h1_lt : 1 / (n : ℝ) < ε :=
        (div_lt_iff₀ hn_real).mpr (by linarith [(div_lt_iff₀ hε).mp hn_gt])
      calc
        ((plissTimes n c₂ a).card : ℝ) / (n : ℝ) ≤ ((n : ℝ) * ρ + 1) / (n : ℝ) :=
          div_le_div_of_nonneg_right (hcard_le.trans hq_le_add) hn_real.le
        _ = ρ + 1 / (n : ℝ) := by rw [add_div, mul_div_cancel_left₀ _ hn_real.ne']
        _ < ρ + ε := by linarith

/-- **Sharpness of the upper bound $a_i \le C$**: for any $c_2 < c_1$ and every target density
$\varepsilon > 0$, if the upper bound $a_i \le C$ is omitted then there exist $n > 0$ and a
sequence `a : ℕ → ℝ` satisfying $n c_1 \le \sum_{i < n} a_i$ (and $a_i = c_2 - 1 < c_1$ for
$1 \le i < n$) whose Pliss-time density is strictly less than $\varepsilon$. -/
theorem exists_unbounded_plissTimes_density_lt {c₁ c₂ ε : ℝ} (hc : c₂ < c₁) (hε : 0 < ε) :
    ∃ (n : ℕ) (a : ℕ → ℝ), 0 < n ∧ (n : ℝ) * c₁ ≤ ∑ i ∈ Finset.range n, a i ∧
      (∀ i ∈ Finset.Ico 1 n, a i < c₁) ∧
      ((plissTimes n c₂ a).card : ℝ) / (n : ℝ) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  set n := m + 2
  have hn_pos : 0 < n := by omega
  have hn_gt : 1 / ε < (n : ℝ) := hm.trans_le (by exact_mod_cast (by omega : m ≤ n))
  let a : ℕ → ℝ := fun i ↦
    if i = 0 then (n : ℝ) * c₁ - ((n - 1 : ℕ) : ℝ) * (c₂ - 1) else c₂ - 1
  refine ⟨n, a, hn_pos, ?_, fun i hi ↦ ?_, ?_⟩
  · have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hsum_tail : ∑ i ∈ Finset.Ico 1 n, a i = ((n - 1 : ℕ) : ℝ) * (c₂ - 1) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ c₂ - 1) fun i hi ↦ by
        have hi0 : i ≠ 0 := by rw [Finset.mem_Ico] at hi; omega
        simp [a, hi0]]
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hrange, Finset.sum_insert (by simp), hsum_tail]
    simp only [a, ↓reduceIte]; linarith
  · have hi0 : i ≠ 0 := by rw [Finset.mem_Ico] at hi; omega
    simp only [a, hi0, ↓reduceIte]; linarith [hc]
  · have hsub_one : plissTimes n c₂ a ⊆ {1} := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (mem_Icc_of_mem_plissTimes hk)).1
      rw [Finset.mem_singleton]
      by_contra hkne
      have hlast := le_of_mem_plissTimes_pred hk
      have hk_ne_zero : k - 1 ≠ 0 := by omega
      simp only [a, hk_ne_zero, ↓reduceIte] at hlast
      linarith
    have hcard : ((plissTimes n c₂ a).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub_one).trans (by simp)
    have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    exact (div_le_div_of_nonneg_right hcard hn_real.le).trans_lt
      ((div_lt_iff₀ hn_real).mpr (by linarith [(div_lt_iff₀ hε).mp hn_gt]))

end PlissSharpness

end PaperLib.Dynamics
