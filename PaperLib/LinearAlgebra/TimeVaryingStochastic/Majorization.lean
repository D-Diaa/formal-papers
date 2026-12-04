module

public import PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic

/-!
# Doubly Stochastic Majorization, Sorted-Trajectory Convergence, and Coordinate Stability

Schur-convex lower-hinge contraction, ascending order-statistic prefix-sum monotonicity,
sorted-trajectory convergence, and coordinate asymptotic stability for time-varying doubly
stochastic iterations `x (t + 1) = W t *ᵥ x t` over a finite index type `ι` (without requiring
periodic strong connectivity or positive self-loops):

1. **Lower hinge functional (`Matrix.lowerHingeSum`)**:
   `lowerHingeSum r x = ∑ i, max (r - x i) 0`, nonnegativity, zero-characterization
   (`lowerHingeSum_eq_zero_iff`), and single-step / multi-step contraction under doubly stochastic
   matrices (`lowerHingeSum_mulVec_le`, `lowerHingeSum_transitionProd_le`,
   `lowerHingeSum_timeVaryingTransition_le`).
2. **Ascending sorted entries (`Matrix.sortedEntry`)**:
   `sortedEntry x k` via `Multiset.sort (· ≤ ·)`, monotonicity (`sortedEntry_mono`), forward and
   converse coordinate realization (`exists_eq_sortedEntry`, `exists_sortedEntry_eq`), and additive
   rearrangement invariance (`sum_map_sortedEntry`, `sum_sortedEntry`).
3. **Least-`m` prefix sums (`Matrix.leastPrefixSum`)**:
   `leastPrefixSum m x = ∑ k, if (k : ℕ) < m then sortedEntry x k else 0`, variational lower bound
   `(m : ℝ) * r - lowerHingeSum r x ≤ leastPrefixSum m x` (`sub_lowerHingeSum_le_leastPrefixSum`)
   with equality at `r = sortedEntry x ⟨m - 1, _⟩` (`sub_lowerHingeSum_eq_leastPrefixSum`), and
   monotonicity `leastPrefixSum m x ≤ leastPrefixSum m (W *ᵥ x)` under doubly stochastic averaging
   (`leastPrefixSum_le_mulVec_of_mem_doublyStochastic`).
4. **Sorted-trajectory convergence and coordinate asymptotic stability**:
   every order statistic `t ↦ sortedEntry (x t) k` converges along any time-varying doubly
   stochastic recurrence (`exists_tendsto_sortedEntry_of_doublyStochastic_recurrence`), every
   coordinate with vanishing step increments `x t i - x (t + 1) i → 0` (in particular with
   square-summable increments) converges (`exists_tendsto_coord_of_doublyStochastic_recurrence`,
   `exists_tendsto_coord_of_summable_sq_sub`), and `swapFinTwo` on `![0, 1]` witnesses sharpness
   of the vanishing-increment hypothesis (`swapFinTwo_sortedEntry_const_not_tendsto_coord`).

## Main declarations

* `Matrix.lowerHingeSum`, `Matrix.lowerHingeSum_nonneg`, `Matrix.lowerHingeSum_eq_zero_iff`,
  `Matrix.lowerHingeSum_mulVec_le`.
* `Matrix.sortedEntry`, `Matrix.sortedEntry_mono`, `Matrix.exists_eq_sortedEntry`,
  `Matrix.exists_sortedEntry_eq`, `Matrix.sum_map_sortedEntry`, `Matrix.sum_sortedEntry`.
* `Matrix.leastPrefixSum`, `Matrix.sortedEntry_eq_leastPrefixSum_sub`,
  `Matrix.sub_lowerHingeSum_le_leastPrefixSum`, `Matrix.sub_lowerHingeSum_eq_leastPrefixSum`,
  `Matrix.leastPrefixSum_le_mulVec_of_mem_doublyStochastic`.
* `Matrix.exists_tendsto_sortedEntry_of_doublyStochastic_recurrence`,
  `Matrix.exists_tendsto_coord_of_doublyStochastic_recurrence`,
  `Matrix.exists_tendsto_coord_of_summable_sq_sub`,
  `Matrix.swapFinTwo_sortedEntry_const_not_tendsto_coord`.
-/

open Finset Filter
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Lower Hinge Functional and Doubly Stochastic Contraction -/

section LowerHingeSum

variable {ι : Type*} [Fintype ι]

/-- Lower hinge sum `H_r(x) = ∑ i, max (r - x i) 0` measuring total shortfall below threshold
`r`. -/
@[expose] public noncomputable def lowerHingeSum (r : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, max (r - x i) 0

/-- Definitional expansion of `Matrix.lowerHingeSum`. -/
public theorem lowerHingeSum_def (r : ℝ) (x : ι → ℝ) :
    lowerHingeSum r x = ∑ i : ι, max (r - x i) 0 := rfl

/-- `Matrix.lowerHingeSum` is always nonnegative. -/
public theorem lowerHingeSum_nonneg (r : ℝ) (x : ι → ℝ) : 0 ≤ lowerHingeSum r x :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- `lowerHingeSum r x` vanishes if and only if every coordinate of `x` is at least `r`. -/
public theorem lowerHingeSum_eq_zero_iff (r : ℝ) (x : ι → ℝ) :
    lowerHingeSum r x = 0 ↔ ∀ i : ι, r ≤ x i := by
  rw [lowerHingeSum_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_right _ _]
  simp only [Finset.mem_univ, forall_true_left, max_eq_right_iff, sub_nonpos]

variable [DecidableEq ι]

/-- Doubly stochastic averaging never increases `Matrix.lowerHingeSum`:
`lowerHingeSum r (W *ᵥ x) ≤ lowerHingeSum r x`. -/
public theorem lowerHingeSum_mulVec_le {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    (r : ℝ) (x : ι → ℝ) :
    lowerHingeSum r (W *ᵥ x) ≤ lowerHingeSum r x := by
  have hrow : ∀ i : ι, max (r - (W *ᵥ x) i) 0 ≤ ∑ j : ι, W i j * max (r - x j) 0 := fun i ↦ by
    refine max_le ?_ (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hW) (le_max_right _ _))
    calc r - (W *ᵥ x) i
        = r * (∑ j : ι, W i j) - ∑ j : ι, W i j * x j := by
          rw [sum_row_of_mem_doublyStochastic hW i, mul_one]; rfl
      _ = ∑ j : ι, W i j * (r - x j) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ j : ι, W i j * max (r - x j) 0 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (le_max_left _ _) (nonneg_of_mem_doublyStochastic hW)
  calc lowerHingeSum r (W *ᵥ x)
      ≤ ∑ i : ι, ∑ j : ι, W i j * max (r - x j) 0 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ∑ j : ι, (∑ i : ι, W i j) * max (r - x j) 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = lowerHingeSum r x := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_col_of_mem_doublyStochastic hW j, one_mul]

/-- Multi-step contraction of `Matrix.lowerHingeSum` along `transitionProd W s d` when all `W t`
are doubly stochastic. -/
public theorem lowerHingeSum_transitionProd_le {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ t, W t ∈ doublyStochastic ℝ ι) (s d : ℕ) (r : ℝ) (x : ι → ℝ) :
    lowerHingeSum r (transitionProd W s d *ᵥ x) ≤ lowerHingeSum r x :=
  lowerHingeSum_mulVec_le (transitionProd_mem_doublyStochastic hW s d) r x

/-- Multi-step contraction of `Matrix.lowerHingeSum` along `timeVaryingTransition W k s` when all
`W t` are doubly stochastic. -/
public theorem lowerHingeSum_timeVaryingTransition_le {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ t, W t ∈ doublyStochastic ℝ ι) (k s : ℕ) (r : ℝ) (x : ι → ℝ) :
    lowerHingeSum r (timeVaryingTransition W k s *ᵥ x) ≤ lowerHingeSum r x :=
  lowerHingeSum_mulVec_le (timeVaryingTransition_mem_doublyStochastic hW k s) r x

end LowerHingeSum

/-! ### 2. Ascending Sorted Entries and Least-`m` Prefix Sums -/

section SortedAndLeastPrefixSum

variable {ι : Type*} [Fintype ι]

/-- The `k`-th ascending entry `x_{(k)}` (`k : Fin (Fintype.card ι)`) of a vector `x : ι → ℝ`,
obtained by sorting the multiset of entries of `x` under `(· ≤ ·)`. -/
@[expose] public noncomputable def sortedEntry (x : ι → ℝ) (k : Fin (Fintype.card ι)) : ℝ :=
  ((Finset.univ.val.map x).sort (· ≤ ·)).get (k.cast (by simp))

/-- Definitional expansion of `Matrix.sortedEntry`. -/
public theorem sortedEntry_def (x : ι → ℝ) (k : Fin (Fintype.card ι)) :
    sortedEntry x k = ((Finset.univ.val.map x).sort (· ≤ ·)).get (k.cast (by simp)) := rfl

/-- `Matrix.sortedEntry x` is nondecreasing in the order-statistic index `k`. -/
public theorem sortedEntry_mono (x : ι → ℝ) : Monotone (sortedEntry x) := by
  intro k₁ k₂ hk
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact le_rfl
  · have hp := Multiset.pairwise_sort (Finset.univ.val.map x) (· ≤ ·)
    exact List.Pairwise.rel_get_of_lt hp (by simpa using hlt)

/-- Every sorted entry `sortedEntry x k` equals `x i` for some coordinate `i : ι`. -/
public theorem exists_eq_sortedEntry (x : ι → ℝ) (k : Fin (Fintype.card ι)) :
    ∃ i : ι, sortedEntry x k = x i := by
  have hmem : sortedEntry x k ∈ ((Finset.univ.val.map x).sort (· ≤ ·)) :=
    List.get_mem _ _
  rw [Multiset.mem_sort, Multiset.mem_map] at hmem
  obtain ⟨i, _, hi⟩ := hmem
  exact ⟨i, hi.symm⟩

/-- Every coordinate `x i` appears as `sortedEntry x k` for some index
`k : Fin (Fintype.card ι)`. -/
public theorem exists_sortedEntry_eq (x : ι → ℝ) (i : ι) :
    ∃ k : Fin (Fintype.card ι), x i = sortedEntry x k := by
  set l := (Finset.univ.val.map x).sort (· ≤ ·)
  have hmem : x i ∈ l :=
    (Multiset.mem_sort (· ≤ ·)).mpr (Multiset.mem_map_of_mem x (Finset.mem_univ i))
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
  have hlen : l.length = Fintype.card ι := by simp [l]
  refine ⟨idx.cast hlen, ?_⟩
  rw [sortedEntry_def]
  exact (congrArg l.get (Fin.ext rfl)).trans hidx |>.symm

/-- Summing any additive map `f` over `sortedEntry x` equals summing `f (x i)` over `i : ι`. -/
public theorem sum_map_sortedEntry {M : Type*} [AddCommMonoid M] (x : ι → ℝ) (f : ℝ → M) :
    ∑ k : Fin (Fintype.card ι), f (sortedEntry x k) = ∑ i : ι, f (x i) := by
  set l := (Finset.univ.val.map x).sort (· ≤ ·)
  have hlen : l.length = Fintype.card ι := by simp [l]
  have hcast : ∑ k : Fin (Fintype.card ι), f (sortedEntry x k) =
      ∑ idx : Fin l.length, f (l.get idx) :=
    Equiv.sum_comp (finCongr hlen.symm) fun idx ↦ f (l.get idx)
  have hofFn : List.ofFn (fun idx : Fin l.length ↦ f (l.get idx)) = l.map f :=
    List.ext_get (by simp) fun n h₁ h₂ ↦ by simp
  calc ∑ k : Fin (Fintype.card ι), f (sortedEntry x k)
      = ∑ idx : Fin l.length, f (l.get idx) := hcast
    _ = (List.ofFn (fun idx : Fin l.length ↦ f (l.get idx))).sum := List.sum_ofFn.symm
    _ = (l.map f).sum := by rw [hofFn]
    _ = ((l : Multiset ℝ).map f).sum := by simp
    _ = ((Finset.univ.val.map x).map f).sum := by rw [Multiset.sort_eq]
    _ = ∑ i : ι, f (x i) := by simp [Multiset.map_map]

/-- Total sum of `sortedEntry x` equals the coordinate sum of `x`. -/
@[simp, grind =] public theorem sum_sortedEntry (x : ι → ℝ) :
    ∑ k : Fin (Fintype.card ι), sortedEntry x k = ∑ i : ι, x i :=
  sum_map_sortedEntry x id

/-- Sum `S_m(x) = ∑_{k < m} x_{(k)}` of the `m` smallest entries of `x`. -/
@[expose] public noncomputable def leastPrefixSum (m : ℕ) (x : ι → ℝ) : ℝ :=
  ∑ k : Fin (Fintype.card ι), if (k : ℕ) < m then sortedEntry x k else 0

/-- Definitional expansion of `Matrix.leastPrefixSum`. -/
public theorem leastPrefixSum_def (m : ℕ) (x : ι → ℝ) :
    leastPrefixSum m x =
      ∑ k : Fin (Fintype.card ι), if (k : ℕ) < m then sortedEntry x k else 0 := rfl

@[simp, grind =] public theorem leastPrefixSum_zero (x : ι → ℝ) : leastPrefixSum 0 x = 0 := by
  simp [leastPrefixSum_def]

/-- At `m = Fintype.card ι`, `leastPrefixSum` equals the full coordinate sum `∑ i, x i`. -/
@[simp, grind =] public theorem leastPrefixSum_card (x : ι → ℝ) :
    leastPrefixSum (Fintype.card ι) x = ∑ i : ι, x i := by
  simp [leastPrefixSum_def]

/-- Step recurrence `S_{m + 1}(x) = S_m(x) + x_{(m)}` for `m < Fintype.card ι`. -/
public theorem leastPrefixSum_succ {m : ℕ} (hm : m < Fintype.card ι) (x : ι → ℝ) :
    leastPrefixSum (m + 1) x = leastPrefixSum m x + sortedEntry x ⟨m, hm⟩ := by
  have hsplit : ∀ k : Fin (Fintype.card ι),
      (if (k : ℕ) < m + 1 then sortedEntry x k else 0) =
        (if (k : ℕ) < m then sortedEntry x k else 0) +
          (if k = ⟨m, hm⟩ then sortedEntry x k else 0) := fun k ↦ by
    by_cases hkm : (k : ℕ) < m
    · have hk_ne : k ≠ ⟨m, hm⟩ := fun h ↦ Nat.ne_of_lt hkm (congrArg Fin.val h)
      simp [hkm, Nat.lt_succ_of_lt hkm, hk_ne]
    · by_cases hkeq : (k : ℕ) = m
      · have hk_eq : k = ⟨m, hm⟩ := Fin.ext hkeq
        simp [hk_eq]
      · have hk_nlt : ¬ (k : ℕ) < m + 1 := by omega
        have hk_ne : k ≠ ⟨m, hm⟩ := fun h ↦ hkeq (congrArg Fin.val h)
        simp [hkm, hk_nlt, hk_ne]
  simp only [leastPrefixSum_def, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Order-statistic recovery `x_{(k)} = S_{k + 1}(x) - S_k(x)`. -/
public theorem sortedEntry_eq_leastPrefixSum_sub (x : ι → ℝ) (k : Fin (Fintype.card ι)) :
    sortedEntry x k = leastPrefixSum ((k : ℕ) + 1) x - leastPrefixSum (k : ℕ) x := by
  rw [leastPrefixSum_succ k.isLt]
  ring

private lemma card_filter_val_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m).card = m := by
  have hbij : (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m).card = (Finset.range m).card :=
    Finset.card_bij (fun k _ ↦ (k : ℕ))
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
  exact hbij.trans (Finset.card_range m)

private lemma mul_eq_sum_ite_lt {m : ℕ} (hm : m ≤ Fintype.card ι) (r : ℝ) :
    (m : ℝ) * r = ∑ k : Fin (Fintype.card ι), if (k : ℕ) < m then r else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_val_lt hm, nsmul_eq_mul]

/-- Variational lower bound `m * r - lowerHingeSum r x ≤ leastPrefixSum m x` for all
`m ≤ Fintype.card ι` and `r : ℝ`. -/
public theorem sub_lowerHingeSum_le_leastPrefixSum {m : ℕ} (hm : m ≤ Fintype.card ι) (r : ℝ)
    (x : ι → ℝ) :
    (m : ℝ) * r - lowerHingeSum r x ≤ leastPrefixSum m x := by
  have hhinge : lowerHingeSum r x =
      ∑ k : Fin (Fintype.card ι), max (r - sortedEntry x k) 0 :=
    (sum_map_sortedEntry x fun y ↦ max (r - y) 0).symm
  rw [mul_eq_sum_ite_lt hm r, hhinge, ← Finset.sum_sub_distrib, leastPrefixSum_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs with hk
  · linarith [le_max_left (r - sortedEntry x k) 0]
  · linarith [le_max_right (r - sortedEntry x k) 0]

/-- Equality in the variational representation of `leastPrefixSum m x` at threshold
`r = sortedEntry x ⟨m - 1, _⟩` when `1 ≤ m ≤ Fintype.card ι`. -/
public theorem sub_lowerHingeSum_eq_leastPrefixSum {m : ℕ} (hm₁ : 1 ≤ m)
    (hm : m ≤ Fintype.card ι) (x : ι → ℝ) :
    (m : ℝ) * sortedEntry x ⟨m - 1, by omega⟩ -
        lowerHingeSum (sortedEntry x ⟨m - 1, by omega⟩) x =
      leastPrefixSum m x := by
  set r := sortedEntry x ⟨m - 1, by omega⟩
  have hhinge : lowerHingeSum r x =
      ∑ k : Fin (Fintype.card ι), max (r - sortedEntry x k) 0 :=
    (sum_map_sortedEntry x fun y ↦ max (r - y) 0).symm
  rw [mul_eq_sum_ite_lt hm r, hhinge, ← Finset.sum_sub_distrib, leastPrefixSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · have hle : sortedEntry x k ≤ r :=
      sortedEntry_mono x (Fin.le_def.mpr (show (k : ℕ) ≤ m - 1 by omega))
    rw [max_eq_left (sub_nonneg.mpr hle)]
    ring
  · have hge : r ≤ sortedEntry x k :=
      sortedEntry_mono x (Fin.le_def.mpr (show m - 1 ≤ (k : ℕ) by omega))
    rw [max_eq_right (sub_nonpos.mpr hge), sub_zero]

/-- **Least-`m`-sum monotonicity under doubly stochastic averaging**:
for any doubly stochastic `W` and `m ≤ Fintype.card ι`,
`leastPrefixSum m x ≤ leastPrefixSum m (W *ᵥ x)`. -/
public theorem leastPrefixSum_le_mulVec_of_mem_doublyStochastic [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) {m : ℕ} (hm : m ≤ Fintype.card ι)
    (x : ι → ℝ) :
    leastPrefixSum m x ≤ leastPrefixSum m (W *ᵥ x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · set r := sortedEntry x ⟨m - 1, by omega⟩
    calc leastPrefixSum m x
        = (m : ℝ) * r - lowerHingeSum r x :=
          (sub_lowerHingeSum_eq_leastPrefixSum hm_pos hm x).symm
      _ ≤ (m : ℝ) * r - lowerHingeSum r (W *ᵥ x) :=
          sub_le_sub_left (lowerHingeSum_mulVec_le hW r x) _
      _ ≤ leastPrefixSum m (W *ᵥ x) :=
          sub_lowerHingeSum_le_leastPrefixSum hm r (W *ᵥ x)

end SortedAndLeastPrefixSum

/-! ### 3. Sorted-Trajectory Convergence and Coordinate Asymptotic Stability -/

section TrajectoryConvergence

private lemma abs_coord_le_sum_abs_init {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ℕ → Matrix ι ι ℝ} (hW : ∀ t, W t ∈ doublyStochastic ℝ ι)
    {x : ℕ → ι → ℝ} (hx : ∀ t, x (t + 1) = W t *ᵥ x t) (t : ℕ) (i : ι) :
    |x t i| ≤ ∑ j : ι, |x 0 j| := by
  set C := ∑ j : ι, |x 0 j|
  induction t generalizing i with
  | zero => exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x 0 j)) (Finset.mem_univ i)
  | succ t ih =>
    rw [hx t]
    calc |(W t *ᵥ x t) i|
        = |∑ j : ι, W t i j * x t j| := rfl
      _ ≤ ∑ j : ι, |W t i j * x t j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, W t i j * |x t j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic (hW t))]
      _ ≤ ∑ j : ι, W t i j * C := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (ih j) (nonneg_of_mem_doublyStochastic (hW t))
      _ = C := by rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic (hW t) i, one_mul]

private lemma exists_tendsto_leastPrefixSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ℕ → Matrix ι ι ℝ} (hW : ∀ t, W t ∈ doublyStochastic ℝ ι)
    {x : ℕ → ι → ℝ} (hx : ∀ t, x (t + 1) = W t *ᵥ x t) {m : ℕ} (hm : m ≤ Fintype.card ι) :
    ∃ σ : ℝ, Tendsto (fun t ↦ leastPrefixSum m (x t)) atTop (nhds σ) := by
  have hmono : Monotone fun t ↦ leastPrefixSum m (x t) :=
    monotone_nat_of_le_succ fun t ↦ by
      rw [hx t]
      exact leastPrefixSum_le_mulVec_of_mem_doublyStochastic (hW t) hm (x t)
  set C := ∑ j : ι, |x 0 j|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hbdd : BddAbove (Set.range fun t ↦ leastPrefixSum m (x t)) := by
    refine ⟨(Fintype.card ι : ℝ) * C, ?_⟩
    rintro _ ⟨t, rfl⟩
    calc leastPrefixSum m (x t)
        ≤ ∑ _k : Fin (Fintype.card ι), C := by
          rw [leastPrefixSum_def]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          split_ifs
          · obtain ⟨i, hi⟩ := exists_eq_sortedEntry (x t) k
            exact hi.trans_le ((le_abs_self _).trans (abs_coord_le_sum_abs_init hW hx t i))
          · exact hC_nn
      _ = (Fintype.card ι : ℝ) * C := by simp [Finset.sum_const, nsmul_eq_mul]
  exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩

/-- **Sorted-trajectory convergence for time-varying doubly stochastic systems**:
for any doubly stochastic sequence `W` and trajectory `x (t + 1) = W t *ᵥ x t`, every ascending
order statistic `t ↦ sortedEntry (x t) k` converges to a finite limit as `t → ∞`. -/
public theorem exists_tendsto_sortedEntry_of_doublyStochastic_recurrence
    {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ t, W t ∈ doublyStochastic ℝ ι) {x : ℕ → ι → ℝ}
    (hx : ∀ t, x (t + 1) = W t *ᵥ x t) (k : Fin (Fintype.card ι)) :
    ∃ α : ℝ, Tendsto (fun t ↦ sortedEntry (x t) k) atTop (nhds α) := by
  obtain ⟨σ₁, hσ₁⟩ := exists_tendsto_leastPrefixSum hW hx (Nat.succ_le_of_lt k.isLt)
  obtain ⟨σ₀, hσ₀⟩ := exists_tendsto_leastPrefixSum hW hx k.isLt.le
  refine ⟨σ₁ - σ₀, ?_⟩
  simpa only [← sortedEntry_eq_leastPrefixSum_sub] using hσ₁.sub hσ₀

private lemma tendsto_of_dist_finset_zero_of_step_zero {u : ℕ → ℝ} {A : Finset ℝ}
    (hA : A.Nonempty)
    (hdist : ∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, ∃ a ∈ A, |u t - a| < ε)
    (hstep : Tendsto (fun t ↦ u t - u (t + 1)) atTop (nhds 0)) :
    ∃ L ∈ A, Tendsto u atTop (nhds L) := by
  by_cases hcard : A.card ≤ 1
  · obtain ⟨L, hL_eq⟩ := Finset.card_eq_one.mp (le_antisymm hcard hA.card_pos)
    refine ⟨L, hL_eq ▸ Finset.mem_singleton_self L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨T, hT⟩ := hdist ε hε
    refine ⟨T, fun t ht ↦ ?_⟩
    obtain ⟨a, ha, hlt⟩ := hT t ht
    rw [hL_eq, Finset.mem_singleton] at ha
    simpa [Real.dist_eq, ha] using hlt
  · have hlt_card : 1 < A.card := by omega
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.one_lt_card.mp hlt_card
    let P := (A ×ˢ A).filter fun p ↦ p.1 ≠ p.2
    have hP_ne : P.Nonempty :=
      ⟨(a₀, b₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₀, hb₀⟩, hab₀⟩⟩
    let δ : ℝ := P.inf' hP_ne fun p ↦ |p.1 - p.2|
    have hδ_pos : 0 < δ := by
      rw [lt_inf'_iff]
      intro p hp
      exact abs_sub_pos.mpr (Finset.mem_filter.mp hp).2
    have hδ_le : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ |a - b| := fun a ha b hb hab ↦ by
      have hp : (a, b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
      simpa only [δ] using P.inf'_le (fun p ↦ |p.1 - p.2|) hp
    obtain ⟨T₁, hT₁⟩ := hdist (δ / 3) (by positivity)
    obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hstep) (δ / 3) (by positivity)
    let T₀ := max T₁ T₂
    obtain ⟨L, hLA, hL₀⟩ := hT₁ T₀ (le_max_left _ _)
    have hlock : ∀ t ≥ T₀, |u t - L| < δ / 3 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hL₀
      | succ t ht ih =>
        obtain ⟨a, haA, ha_lt⟩ := hT₁ (t + 1) ((le_max_left T₁ T₂).trans (Nat.le_succ_of_le ht))
        have hst : |u t - u (t + 1)| < δ / 3 := by
          simpa [Real.dist_eq] using hT₂ t ((le_max_right T₁ T₂).trans ht)
        have hLa_lt : |L - a| < δ := by
          have h1 : |L - u t| = |u t - L| := abs_sub_comm L (u t)
          have htri1 := abs_sub_le L (u t) a
          have htri2 := abs_sub_le (u t) (u (t + 1)) a
          linarith
        have haL : a = L := by
          by_contra hne
          exact not_le_of_gt hLa_lt (hδ_le L hLA a haA (Ne.symm hne))
        rwa [← haL]
    refine ⟨L, hLA, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    let η := min ε (δ / 3)
    have hη_pos : 0 < η := lt_min hε (by positivity)
    obtain ⟨T₃, hT₃⟩ := hdist η hη_pos
    refine ⟨max T₀ T₃, fun t ht ↦ ?_⟩
    obtain ⟨b, hbA, hb_lt⟩ := hT₃ t ((le_max_right T₀ T₃).trans ht)
    have hb_δ : |u t - b| < δ / 3 := hb_lt.trans_le (min_le_right _ _)
    have hL_δ : |u t - L| < δ / 3 := hlock t ((le_max_left T₀ T₃).trans ht)
    have hLb_lt : |L - b| < δ := by
      have h1 : |L - u t| = |u t - L| := abs_sub_comm L (u t)
      have htri := abs_sub_le L (u t) b
      linarith
    have hbL : b = L := by
      by_contra hne
      exact not_le_of_gt hLb_lt (hδ_le L hLA b hbA (Ne.symm hne))
    rw [Real.dist_eq, ← hbL]
    exact hb_lt.trans_le (min_le_left _ _)

/-- **Coordinate asymptotic stability under vanishing step increments**:
if `W` is a sequence of doubly stochastic matrices, `x (t + 1) = W t *ᵥ x t`, and coordinate `i`
satisfies `x t i - x (t + 1) i → 0` as `t → ∞`, then `x t i` converges to a finite real limit. -/
public theorem exists_tendsto_coord_of_doublyStochastic_recurrence
    {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ t, W t ∈ doublyStochastic ℝ ι) {x : ℕ → ι → ℝ}
    (hx : ∀ t, x (t + 1) = W t *ᵥ x t) {i : ι}
    (hstep : Tendsto (fun t ↦ x t i - x (t + 1) i) atTop (nhds 0)) :
    ∃ L : ℝ, Tendsto (fun t ↦ x t i) atTop (nhds L) := by
  classical
  have _ : Nonempty ι := ⟨i⟩
  choose α hα using exists_tendsto_sortedEntry_of_doublyStochastic_recurrence hW hx
  let A : Finset ℝ := Finset.univ.image α
  have hne_fin : (Finset.univ : Finset (Fin (Fintype.card ι))).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp Fintype.card_pos)
  have hA_ne : A.Nonempty := hne_fin.image α
  have hdist : ∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, ∃ a ∈ A, |x t i - a| < ε := by
    intro ε hε
    choose Tk hTk using fun k ↦ (Metric.tendsto_atTop.mp (hα k)) ε hε
    refine ⟨Finset.univ.sup Tk, fun t ht ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_sortedEntry_eq (x t) i
    refine ⟨α k, Finset.mem_image_of_mem α (Finset.mem_univ k), ?_⟩
    rw [hk]
    simpa [Real.dist_eq] using hTk k t ((Finset.le_sup (Finset.mem_univ k)).trans ht)
  obtain ⟨L, _, hL⟩ := tendsto_of_dist_finset_zero_of_step_zero hA_ne hdist hstep
  exact ⟨L, hL⟩

/-- **Coordinate asymptotic stability under square-summable step increments**:
if `W` is a sequence of doubly stochastic matrices, `x (t + 1) = W t *ᵥ x t`, and
`∑' t, (x t i - x (t + 1) i) ^ 2` is summable, then `x t i` converges to a finite real limit. -/
public theorem exists_tendsto_coord_of_summable_sq_sub
    {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ℕ → Matrix ι ι ℝ}
    (hW : ∀ t, W t ∈ doublyStochastic ℝ ι) {x : ℕ → ι → ℝ}
    (hx : ∀ t, x (t + 1) = W t *ᵥ x t) {i : ι}
    (hsum : Summable (fun t ↦ (x t i - x (t + 1) i) ^ 2)) :
    ∃ L : ℝ, Tendsto (fun t ↦ x t i) atTop (nhds L) := by
  have hsq_zero : Tendsto (fun t ↦ (x t i - x (t + 1) i) ^ 2) atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  have habs_zero : Tendsto (fun t ↦ |x t i - x (t + 1) i|) atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs] using hsqrt
  exact exists_tendsto_coord_of_doublyStochastic_recurrence hW hx
    (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs_zero))

private lemma sortedEntry_pair_zero_one {z : Fin 2 → ℝ}
    (hz : z = ![0, 1] ∨ z = ![1, 0]) :
    sortedEntry z 0 = 0 ∧ sortedEntry z 1 = 1 := by
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm
  have hsum : sortedEntry z 0 + sortedEntry z 1 = 1 := by
    have hs := (Equiv.sum_comp e (sortedEntry z)).trans (sum_sortedEntry z)
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hs
    have he0 : e 0 = 0 := rfl
    have he1 : e 1 = 1 := rfl
    rw [he0, he1] at hs
    rcases hz with rfl | rfl <;> norm_num at hs <;> exact hs
  have hle : sortedEntry z 0 ≤ sortedEntry z 1 := sortedEntry_mono z (by decide)
  have hmem0 : sortedEntry z 0 = 0 ∨ sortedEntry z 0 = 1 := by
    obtain ⟨i, hi⟩ := exists_eq_sortedEntry z 0
    rw [hi]
    rcases hz with rfl | rfl <;> fin_cases i <;> simp
  have h0 : sortedEntry z 0 = 0 := by
    rcases hmem0 with h0 | h1
    · exact h0
    · linarith
  exact ⟨h0, by linarith⟩

/-- **Sharpness of the vanishing-increment hypothesis**:
iterating `swapFinTwo` from `![0, 1]` produces a doubly stochastic trajectory `x` whose ascending
sorted entries `sortedEntry (x t) 0 = 0` and `sortedEntry (x t) 1 = 1` are constant for all `t`,
while coordinate `0` equals `((t % 2 : ℕ) : ℝ)` and fails to converge as `t → ∞`. -/
public theorem swapFinTwo_sortedEntry_const_not_tendsto_coord :
    let x : ℕ → Fin 2 → ℝ := Nat.rec ![0, 1] fun t xt ↦ swapFinTwo t *ᵥ xt
    (∀ t, swapFinTwo t ∈ doublyStochastic ℝ (Fin 2)) ∧
      x 0 = ![0, 1] ∧
      (∀ t, x (t + 1) = swapFinTwo t *ᵥ x t) ∧
      (∀ t, sortedEntry (x t) 0 = 0 ∧ sortedEntry (x t) 1 = 1) ∧
      (∀ t, x t 0 = ((t % 2 : ℕ) : ℝ)) ∧
      ¬ ∃ L : ℝ, Tendsto (fun t ↦ x t 0) atTop (nhds L) := by
  intro x
  have hW : ∀ t, swapFinTwo t ∈ doublyStochastic ℝ (Fin 2) := swapFinTwo_sharpness.1
  have hswap_01 : ∀ t, swapFinTwo t *ᵥ (![0, 1] : Fin 2 → ℝ) = ![1, 0] := fun t ↦ by
    ext i
    rw [swapFinTwo_def]
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  have hswap_10 : ∀ t, swapFinTwo t *ᵥ (![1, 0] : Fin 2 → ℝ) = ![0, 1] := fun t ↦ by
    ext i
    rw [swapFinTwo_def]
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  have hx_alt : ∀ t, x t = if t % 2 = 0 then ![0, 1] else ![1, 0] := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change swapFinTwo t *ᵥ x t = _
      rw [ih]
      by_cases ht : t % 2 = 0
      · have ht1 : (t + 1) % 2 ≠ 0 := by omega
        simp [ht, ht1, hswap_01]
      · have ht1 : (t + 1) % 2 = 0 := by omega
        simp [ht, ht1, hswap_10]
  have hsorted : ∀ t, sortedEntry (x t) 0 = 0 ∧ sortedEntry (x t) 1 = 1 := fun t ↦ by
    refine sortedEntry_pair_zero_one ?_
    rw [hx_alt t]
    by_cases ht : t % 2 = 0 <;> simp [ht]
  have hx0 : ∀ t, x t 0 = ((t % 2 : ℕ) : ℝ) := fun t ↦ by
    rw [hx_alt t]
    have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  have hnot_conv : ¬ ∃ L : ℝ, Tendsto (fun t ↦ x t 0) atTop (nhds L) := by
    rintro ⟨L, hL⟩
    have heven : Tendsto (fun m : ℕ ↦ x (2 * m) 0) atTop (nhds L) :=
      hL.comp (tendsto_id.const_mul_atTop' two_pos)
    have hodd : Tendsto (fun m : ℕ ↦ x (2 * m + 1) 0) atTop (nhds L) :=
      hL.comp (tendsto_atTop_mono (fun m ↦ Nat.le_succ (2 * m))
        (tendsto_id.const_mul_atTop' two_pos))
    have heven0 : (fun m : ℕ ↦ x (2 * m) 0) = fun _ ↦ (0 : ℝ) := by
      funext m
      exact (hx0 (2 * m)).trans (by norm_num)
    have hodd1 : (fun m : ℕ ↦ x (2 * m + 1) 0) = fun _ ↦ (1 : ℝ) := by
      funext m
      have hm : (2 * m + 1) % 2 = 1 := by omega
      exact (hx0 (2 * m + 1)).trans (by simp [hm])
    rw [heven0] at heven
    rw [hodd1] at hodd
    have hL0 : L = 0 := tendsto_nhds_unique heven tendsto_const_nhds
    have hL1 : L = 1 := tendsto_nhds_unique hodd tendsto_const_nhds
    linarith
  exact ⟨hW, rfl, fun _ ↦ rfl, hsorted, hx0, hnot_conv⟩

end TrajectoryConvergence

end Matrix
