module

public import PaperLib.Combinatorics.Discrepancy.Basic
public import PaperLib.Probability.Gaussian.Discrepancy.BanaszczykStep

import PaperLib.Probability.GaussianDiscrepancy.GaussianScaling
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Banaszczyk's Vector Balancing and Prefix Balancing Theorems

This module proves Banaszczyk's (1998) convex vector balancing theorem and
Banaszczyk's (2012) prefix vector balancing theorem unconditionally under
standard Lean axioms, building on `PaperLib.ProbabilityTheory.stdGaussian_real_banaszczykOp_ge`.

## Main results

- `PaperLib.ProbabilityTheory.exists_signVector_sum_mem_of_norm_le`: unscaled vector
  balancing for vectors `u : Fin n → E` with `‖u j‖ ≤ 1 / 20000` and a closed,
  convex, origin-symmetric set `K` with `3 / 4 ≤ (stdGaussian E).real K`.
- `PaperLib.ProbabilityTheory.exists_signVector_sum_mem_banaszczyk`: Banaszczyk's (1998)
  vector balancing theorem (`‖v j‖ ≤ 1`, signed sum in `(20000 : ℝ) • K`).
- `PaperLib.ProbabilityTheory.exists_signVector_prefix_sum_mem_of_norm_le`: unscaled
  prefix balancing for vectors `u : Fin n → E` with `‖u j‖ ≤ 1 / 20000` and
  `1 - 1 / (4 * ((n : ℝ) + 1)) ≤ (stdGaussian E).real K`.
- `PaperLib.ProbabilityTheory.exists_signVector_prefix_sum_mem_banaszczyk`: Banaszczyk's
  (2012) prefix vector balancing theorem (`‖v j‖ ≤ 1`, all signed prefix sums
  in `(20000 : ℝ) • K`).

## References

- W. Banaszczyk, *Balancing vectors and Gaussian measures of $n$-dimensional
  convex bodies*, Random Structures & Algorithms 12 (1998), 351–360.
- W. Banaszczyk, *On series of signed vectors and their rearrangements*,
  Random Structures & Algorithms 40 (2012), 301–316.
-/

open MeasureTheory Set ProbabilityTheory
open scoped Pointwise RealInnerProductSpace

public section

namespace PaperLib.ProbabilityTheory

/-! ### Private helper lemmas -/

private lemma zero_mem_of_measureReal_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {μ : Measure E} {K : Set E}
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_pos : 0 < μ.real K) :
    (0 : E) ∈ K := by
  have hne : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hK_pos
    exact lt_irrefl 0 hK_pos
  rcases hne with ⟨x, hx⟩
  have hcomb : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [← hcomb]
  exact hK_conv hx (hK_sym x hx) (by norm_num) (by norm_num) (by norm_num)

private lemma one_sub_measureReal_inter_le {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {S T : Set E}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    1 - μ.real (S ∩ T) ≤ (1 - μ.real S) + (1 - μ.real T) := by
  have hST : 1 - μ.real (S ∩ T) = μ.real (S ∩ T)ᶜ := by
    rw [measureReal_compl (hS.inter hT), probReal_univ]
  have hSc : 1 - μ.real S = μ.real Sᶜ := by
    rw [measureReal_compl hS, probReal_univ]
  have hTc : 1 - μ.real T = μ.real Tᶜ := by
    rw [measureReal_compl hT, probReal_univ]
  rw [hST, hSc, hTc, Set.compl_inter]
  exact measureReal_union_le Sᶜ Tᶜ

private lemma isSignVector_finCons {n : ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    {ε' : Fin n → ℝ} (hε' : Discrepancy.IsSignVector ε') :
    Discrepancy.IsSignVector (Fin.cons s ε') := by
  intro j
  refine Fin.cases ?_ ?_ j
  · simpa using hs
  · intro i
    simpa using hε' i

private lemma prefix_sum_finCons {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (s₀ : ℝ) (ε' : Fin n → ℝ) (u : Fin (n + 1) → E) (k : ℕ) :
    (∑ j : Fin (n + 1) with j.1 < k + 1, (Fin.cons s₀ ε' : Fin (n + 1) → ℝ) j • u j) =
      s₀ • u 0 + ∑ j : Fin n with j.1 < k, ε' j • u j.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
  simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.cons_zero,
    Fin.val_succ, Nat.succ_lt_succ_iff, Fin.cons_succ]

/-! ### Banaszczyk's vector balancing theorem (1998) -/

/-- Unscaled form of Banaszczyk's vector balancing theorem: if `K ⊆ E` is a
closed, convex, origin-symmetric set in a finite-dimensional real inner product
space with `(stdGaussian E).real K ≥ 3 / 4`, then any finite family of vectors
`u : Fin n → E` with `‖u j‖ ≤ 1 / 20000` admits a sign vector `ε : Fin n → ℝ`
whose signed sum `∑ j, ε j • u j` lies in `K`. -/
theorem exists_signVector_sum_mem_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hK_meas : (3 / 4 : ℝ) ≤ (stdGaussian E).real K)
    {u : Fin n → E} (hu : ∀ j, ‖u j‖ ≤ 1 / 20000) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      (∑ j : Fin n, ε j • u j) ∈ K := by
  induction n generalizing K with
  | zero =>
    refine ⟨Fin.elim0, fun j ↦ j.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact zero_mem_of_measureReal_pos hK_conv hK_sym (by linarith)
  | succ n ih =>
    let K' : Set E := banaszczykOp K (u 0)
    have hK'_closed : IsClosed K' := isClosed_banaszczykOp hK_closed (u 0)
    have hK'_conv : Convex ℝ K' := convex_banaszczykOp hK_conv (u 0)
    have hK'_sym : ∀ x ∈ K', -x ∈ K' := fun x hx ↦ neg_mem_banaszczykOp hK_sym (u 0) hx
    have hK'_meas : (3 / 4 : ℝ) ≤ (stdGaussian E).real K' :=
      le_trans hK_meas (stdGaussian_real_banaszczykOp_ge hK_closed hK_conv hK_meas (hu 0))
    obtain ⟨ε', hε', hs⟩ := ih hK'_closed hK'_conv hK'_sym hK'_meas (fun j ↦ hu j.succ)
    rcases banaszczykOp_subset_union hK_conv (u 0) hs with hpos | hneg
    · refine ⟨Fin.cons 1 ε', isSignVector_finCons (Or.inl rfl) hε', ?_⟩
      rw [Fin.sum_univ_succ]
      simpa [add_comm] using hpos
    · refine ⟨Fin.cons (-1) ε', isSignVector_finCons (Or.inr rfl) hε', ?_⟩
      rw [Fin.sum_univ_succ]
      simpa [sub_eq_add_neg, add_comm] using hneg

/-- **Banaszczyk's Vector Balancing Theorem**: on any finite-dimensional real
inner product space `E`, if `K ⊆ E` is closed, convex, origin-symmetric, and
satisfies `(stdGaussian E).real K ≥ 3 / 4`, then for any vectors `v : Fin n → E`
with `‖v j‖ ≤ 1`, there exists a sign vector `ε : Fin n → ℝ` such that
`∑ j, ε j • v j ∈ (20000 : ℝ) • K`. -/
theorem exists_signVector_sum_mem_banaszczyk {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (hK_meas : (3 / 4 : ℝ) ≤ (stdGaussian E).real K)
    {v : Fin n → E} (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      (∑ j : Fin n, ε j • v j) ∈ (20000 : ℝ) • K := by
  let u : Fin n → E := fun j ↦ (1 / 20000 : ℝ) • v j
  have hu : ∀ j, ‖u j‖ ≤ 1 / 20000 := fun j ↦ by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [hv j]
  obtain ⟨ε, hε, hmem⟩ := exists_signVector_sum_mem_of_norm_le
    hK_closed hK_conv hK_sym hK_meas hu
  refine ⟨ε, hε, ?_⟩
  have hsum : (∑ j : Fin n, ε j • v j) = (20000 : ℝ) • (∑ j : Fin n, ε j • u j) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [u]
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [hsum]
  exact Set.smul_mem_smul_set hmem

/-! ### Banaszczyk's prefix vector balancing theorem (2012) -/

private lemma exists_prefix_start_set {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) :
    ∀ (n : ℕ) (u : Fin n → E), (∀ j, ‖u j‖ ≤ 1 / 20000) →
      ((n : ℝ) + 1) * (1 - (stdGaussian E).real K) ≤ 1 / 4 →
      ∃ A₀ : Set E,
        IsClosed A₀ ∧ Convex ℝ A₀ ∧ (∀ x ∈ A₀, -x ∈ A₀) ∧ A₀ ⊆ K ∧
        1 - (stdGaussian E).real A₀ ≤ ((n : ℝ) + 1) * (1 - (stdGaussian E).real K) ∧
        ∀ x ∈ A₀, ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            x + (∑ j : Fin n with j.1 < k, ε j • u j) ∈ K := by
  intro n
  induction n with
  | zero =>
    intro u _ _
    refine ⟨K, hK_closed, hK_conv, hK_sym, Subset.rfl, by simp, fun x _ ↦ ?_⟩
    exact ⟨Fin.elim0, fun j ↦ j.elim0, fun k hk1 hk0 ↦ absurd (le_trans hk1 hk0) (by decide)⟩
  | succ n ih =>
    intro u hu hbound
    have hK_le_one : (stdGaussian E).real K ≤ 1 := measureReal_le_one
    have hK_compl_nonneg : 0 ≤ 1 - (stdGaussian E).real K := sub_nonneg.mpr hK_le_one
    have hbound_n : ((n : ℝ) + 1) * (1 - (stdGaussian E).real K) ≤ 1 / 4 := by
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 := by push_cast; ring
      rw [hcast] at hbound
      nlinarith
    obtain ⟨A₁, hA₁_closed, hA₁_conv, hA₁_sym, hA₁_sub, hA₁_meas_ub, hA₁_prop⟩ :=
      ih (fun j ↦ u j.succ) (fun j ↦ hu j.succ) hbound_n
    have hA₁_meas : (3 / 4 : ℝ) ≤ (stdGaussian E).real A₁ := by linarith
    let A₀ : Set E := banaszczykOp A₁ (u 0) ∩ K
    have hOp_closed : IsClosed (banaszczykOp A₁ (u 0)) := isClosed_banaszczykOp hA₁_closed (u 0)
    have hOp_ge : (stdGaussian E).real A₁ ≤ (stdGaussian E).real (banaszczykOp A₁ (u 0)) :=
      stdGaussian_real_banaszczykOp_ge hA₁_closed hA₁_conv hA₁_meas (hu 0)
    have hA₀_meas_ub :
        1 - (stdGaussian E).real A₀ ≤ (((n + 1 : ℕ) : ℝ) + 1) * (1 - (stdGaussian E).real K) := by
      have hinter := one_sub_measureReal_inter_le (stdGaussian E)
        hOp_closed.measurableSet hK_closed.measurableSet
      have hcast : (((n + 1 : ℕ) : ℝ) + 1) * (1 - (stdGaussian E).real K) =
          ((n : ℝ) + 1) * (1 - (stdGaussian E).real K) + (1 - (stdGaussian E).real K) := by
        push_cast; ring
      linarith
    refine ⟨A₀, hOp_closed.inter hK_closed, (convex_banaszczykOp hA₁_conv (u 0)).inter hK_conv,
      fun x hx ↦ ⟨neg_mem_banaszczykOp hA₁_sym (u 0) hx.1, hK_sym x hx.2⟩,
      inter_subset_right, hA₀_meas_ub, fun x hx ↦ ?_⟩
    have hstep : ∃ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) ∧ x + s₀ • u 0 ∈ A₁ := by
      rcases banaszczykOp_subset_union hA₁_conv (u 0) hx.1 with hpos | hneg
      · exact ⟨1, Or.inl rfl, by simpa using hpos⟩
      · exact ⟨-1, Or.inr rfl, by simpa [sub_eq_add_neg] using hneg⟩
    rcases hstep with ⟨s₀, hs₀, hy⟩
    obtain ⟨ε', hε', hε'_prop⟩ := hA₁_prop (x + s₀ • u 0) hy
    refine ⟨Fin.cons s₀ ε', isSignVector_finCons hs₀ hε', fun k hk1 hkn ↦ ?_⟩
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
    rw [prefix_sum_finCons, ← add_assoc]
    rcases Nat.eq_zero_or_pos k' with rfl | hk'_pos
    · simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]
      exact hA₁_sub hy
    · exact hε'_prop k' hk'_pos (Nat.succ_le_succ_iff.mp hkn)

/-- Unscaled form of Banaszczyk's prefix vector balancing theorem: if `K ⊆ E`
is closed, convex, and origin-symmetric with
`1 - 1 / (4 * ((n : ℝ) + 1)) ≤ (stdGaussian E).real K`, then any vectors
`u : Fin n → E` with `‖u j‖ ≤ 1 / 20000` admit a sign vector `ε : Fin n → ℝ`
whose signed prefix sums all lie in `K`. -/
theorem exists_signVector_prefix_sum_mem_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_meas : 1 - 1 / (4 * ((n : ℝ) + 1)) ≤ (stdGaussian E).real K)
    {u : Fin n → E} (hu : ∀ j, ‖u j‖ ≤ 1 / 20000) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ∀ k : ℕ, k ≤ n → (∑ j : Fin n with j.1 < k, ε j • u j) ∈ K := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hbound : ((n : ℝ) + 1) * (1 - (stdGaussian E).real K) ≤ 1 / 4 := by
    have h1 : 1 - (stdGaussian E).real K ≤ 1 / (4 * ((n : ℝ) + 1)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hn1.le
    have h3 : ((n : ℝ) + 1) * (1 / (4 * ((n : ℝ) + 1))) = 1 / 4 := by
      field_simp [hn1.ne']
    linarith
  obtain ⟨A₀, _, hA₀_conv, hA₀_sym, hA₀_sub, hA₀_ub, hA₀_prop⟩ :=
    exists_prefix_start_set hK_closed hK_conv hK_sym n u hu hbound
  have h0_mem : (0 : E) ∈ A₀ :=
    zero_mem_of_measureReal_pos hA₀_conv hA₀_sym (by linarith)
  obtain ⟨ε, hε, hε_prop⟩ := hA₀_prop 0 h0_mem
  refine ⟨ε, hε, fun k hkn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
    exact hA₀_sub h0_mem
  · simpa using hε_prop k hk_pos hkn

/-- **Banaszczyk's Prefix Vector Balancing Theorem**: on any finite-dimensional
real inner product space `E`, if `K ⊆ E` is closed, convex, origin-symmetric,
and satisfies `1 - 1 / (4 * ((n : ℝ) + 1)) ≤ (stdGaussian E).real K`, then for
any vectors `v : Fin n → E` with `‖v j‖ ≤ 1`, there exists a sign vector
`ε : Fin n → ℝ` such that every signed prefix sum
`∑ j : Fin n with j.1 < k, ε j • v j` (`k ≤ n`) lies in `(20000 : ℝ) • K`. -/
theorem exists_signVector_prefix_sum_mem_banaszczyk {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_meas : 1 - 1 / (4 * ((n : ℝ) + 1)) ≤ (stdGaussian E).real K)
    {v : Fin n → E} (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ∀ k : ℕ, k ≤ n →
        (∑ j : Fin n with j.1 < k, ε j • v j) ∈ (20000 : ℝ) • K := by
  let u : Fin n → E := fun j ↦ (1 / 20000 : ℝ) • v j
  have hu : ∀ j, ‖u j‖ ≤ 1 / 20000 := fun j ↦ by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [hv j]
  obtain ⟨ε, hε, hmem⟩ := exists_signVector_prefix_sum_mem_of_norm_le
    hK_closed hK_conv hK_sym hK_meas hu
  refine ⟨ε, hε, fun k hkn ↦ ?_⟩
  have hsum :
      (∑ j : Fin n with j.1 < k, ε j • v j) =
        (20000 : ℝ) • (∑ j : Fin n with j.1 < k, ε j • u j) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [u]
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [hsum]
  exact Set.smul_mem_smul_set (hmem k hkn)

/-! ### Non-degenerate witness -/

/-- Non-degenerate witness on `ℝ` confirming joint satisfiability of all
hypotheses of `exists_signVector_prefix_sum_mem_banaszczyk` for `n = 2`,
`K = Icc (-3) 3`, and the nonzero unit-norm family `v = fun _ ↦ 1`. -/
private theorem banaszczyk_prefix_witness_real :
    IsClosed (Icc (-3 : ℝ) 3) ∧
    Convex ℝ (Icc (-3 : ℝ) 3) ∧
    (∀ x ∈ Icc (-3 : ℝ) 3, -x ∈ Icc (-3 : ℝ) 3) ∧
    1 - 1 / (4 * ((2 : ℕ) + 1 : ℝ)) ≤ (stdGaussian ℝ).real (Icc (-3 : ℝ) 3) ∧
    (∀ j : Fin 2, ‖(fun _ : Fin 2 ↦ (1 : ℝ)) j‖ ≤ 1) ∧
    (fun _ : Fin 2 ↦ (1 : ℝ)) ≠ 0 ∧
    (∃ ε : Fin 2 → ℝ, Discrepancy.IsSignVector ε ∧
      ∀ k : ℕ, k ≤ 2 →
        (∑ j : Fin 2 with j.1 < k, ε j • (fun _ : Fin 2 ↦ (1 : ℝ)) j) ∈
          (20000 : ℝ) • Icc (-3 : ℝ) 3) := by
  have hclosed : IsClosed (Icc (-3 : ℝ) 3) := isClosed_Icc
  have hconv : Convex ℝ (Icc (-3 : ℝ) 3) := convex_Icc (-3) 3
  have hsym : ∀ x ∈ Icc (-3 : ℝ) 3, -x ∈ Icc (-3 : ℝ) 3 := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hmeas : 1 - 1 / (4 * ((2 : ℕ) + 1 : ℝ)) ≤ (stdGaussian ℝ).real (Icc (-3 : ℝ) 3) := by
    have hstrip : Icc (-3 : ℝ) 3 = gaussianStrip (1 : ℝ) 3 := by
      ext x
      simp [mem_gaussianStrip_iff, abs_le]
    rw [hstrip, stdGaussian_real_gaussianStrip_of_norm_eq_one (u := (1 : ℝ)) (by simp) 3]
    have hge := gaussianSymStripMass_ge_one_sub_exp (r := 3) (by norm_num)
    have hexp4 : (12 : ℝ) < Real.exp 4 := by
      have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      nlinarith
    have hexp92 : (12 : ℝ) < Real.exp (9 / 2) :=
      lt_of_lt_of_le hexp4 (Real.exp_le_exp.mpr (by norm_num))
    rw [show -(3 : ℝ) ^ 2 / 2 = -(9 / 2 : ℝ) by norm_num, Real.exp_neg] at hge
    have hinv : (Real.exp (9 / 2))⁻¹ < (12 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp92
    norm_num at hinv ⊢
    linarith
  have hv : ∀ j : Fin 2, ‖(fun _ : Fin 2 ↦ (1 : ℝ)) j‖ ≤ 1 := fun _ ↦ by norm_num
  have hne : (fun _ : Fin 2 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num at h0
  exact ⟨hclosed, hconv, hsym, hmeas, hv, hne,
    exists_signVector_prefix_sum_mem_banaszczyk hclosed hconv hsym hmeas hv⟩

end PaperLib.ProbabilityTheory
