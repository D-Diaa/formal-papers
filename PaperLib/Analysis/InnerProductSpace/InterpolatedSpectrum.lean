module

public import PaperLib.Analysis.InnerProductSpace.RayleighTrace

import Mathlib.Algebra.Order.Chebyshev

/-!
# Interpolated Eigenvalue Sums and Greedy Spectral Bounds

This module develops the continuous piecewise-linear interpolation `interpolatedEigenSum` of the
partial sums of an ordered real tuple `λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}` (and of the ascending eigenvalues
`LinearMap.IsSymmetric.eigenvaluesAsc` of a symmetric endomorphism over `𝕜 ∈ {ℝ, ℂ}`), proves
greedy weighted lower bounds and trace-constrained extremal bounds on the smallest eigenvalue,
bridges these inequalities to orthonormal families and orthogonal projections, and exhibits
concrete `Fin 4` equality and sharpness witnesses. Uses standard Lean axioms.

## Main declarations

* `InnerProductSpace.interpolatedWeight`, `InnerProductSpace.sum_interpolatedWeight_eq`: the
  truncated linear weight `min 1 (max 0 (α - j))` and its mass identity `∑ j, w α j = α`.
* `InnerProductSpace.interpolatedEigenSum`,
  `InnerProductSpace.interpolatedEigenSum_eq_floor_add_frac`:
  the interpolated partial sum `∑ j, interpolatedWeight α j * lam j` and its floor decomposition.
* `InnerProductSpace.mul_interpolatedEigenSum_le_mul_sum_mul`,
  `InnerProductSpace.interpolatedEigenSum_div_le_sum_mul`,
  `InnerProductSpace.interpolatedEigenSum_le_sum_mul_of_le_one`: greedy weighted lower bounds for
  monotone tuples against bounded weights.
* `InnerProductSpace.min_le_interpolatedEigenSum_div`,
  `InnerProductSpace.interpolatedEigenSum_ge_implies_first_ge`: lower bounds on `lam 0` from the
  interpolated average, with and without a total-trace constraint.
* `LinearMap.IsSymmetric.interpolatedEigenvalues`,
  `LinearMap.IsSymmetric.interpolatedEigenvalues_div_le_sum_re_inner`,
  `LinearMap.IsSymmetric.interpolatedEigenvalues_div_le_sum_inner`,
  `LinearMap.IsSymmetric.interpolatedEigenvalues_div_le_re_trace_orthogonalProjection`,
  `LinearMap.IsSymmetric.interpolatedEigenvalues_ge_implies_first_ge`: symmetric-operator
  interpolated eigenvalue sums, orthonormal-family and subspace-projection Rayleigh bounds, and
  the operator minimum-eigenvalue bound.
* `InnerProductSpace.witness_interpolatedEigenSum_greedy_finFour`,
  `InnerProductSpace.witness_interpolatedEigenSum_extremal_finFour`,
  `LinearMap.IsSymmetric.witness_interpolatedEigenvalues_greedy_finFour`,
  `LinearMap.IsSymmetric.witness_interpolatedEigenvalues_extremal_finFour`: concrete `Fin 4`
  equality and strictness witnesses.
-/

public section

open Module Finset
open scoped InnerProductSpace

namespace InnerProductSpace

section InterpolatedWeight

/-- The piecewise-linear spectral interpolation weight `min 1 (max 0 (α - j))` assigning weight
`1` to indices `j < ⌊α⌋`, fractional weight `α - ⌊α⌋` to `j = ⌊α⌋`, and `0` to `j > ⌊α⌋`. -/
noncomputable def interpolatedWeight (α : ℝ) (j : ℕ) : ℝ :=
  min 1 (max 0 (α - j))

/-- Definitional characterization of `InnerProductSpace.interpolatedWeight`. -/
theorem interpolatedWeight_def (α : ℝ) (j : ℕ) :
    interpolatedWeight α j = min 1 (max 0 (α - j)) := by
  unfold interpolatedWeight
  rfl

/-- Every interpolation weight `interpolatedWeight α j` is nonnegative. -/
theorem interpolatedWeight_nonneg (α : ℝ) (j : ℕ) : 0 ≤ interpolatedWeight α j := by
  rw [interpolatedWeight_def]
  exact le_min zero_le_one (le_max_left 0 _)

/-- Every interpolation weight `interpolatedWeight α j` is at most `1`. -/
theorem interpolatedWeight_le_one (α : ℝ) (j : ℕ) : interpolatedWeight α j ≤ 1 := by
  rw [interpolatedWeight_def]
  exact min_le_left 1 _

/-- For fixed `α : ℝ`, `interpolatedWeight α` is antitone in the index `j : ℕ`. -/
theorem interpolatedWeight_antitone (α : ℝ) : Antitone (interpolatedWeight α) := by
  intro i j hij
  rw [interpolatedWeight_def, interpolatedWeight_def]
  refine min_le_min le_rfl (max_le_max le_rfl ?_)
  have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
  linarith

/-- For fixed index `j : ℕ`, `interpolatedWeight · j` is monotone in `α : ℝ`. -/
theorem interpolatedWeight_mono_left (j : ℕ) : Monotone (fun α ↦ interpolatedWeight α j) := by
  intro a b hab
  dsimp only
  rw [interpolatedWeight_def, interpolatedWeight_def]
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hab j))

/-- When `α ≤ 0`, all interpolation weights vanish. -/
theorem interpolatedWeight_eq_zero_of_nonpos {α : ℝ} (hα : α ≤ 0) (j : ℕ) :
    interpolatedWeight α j = 0 := by
  rw [interpolatedWeight_def]
  have hsub : α - j ≤ 0 := by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  rw [max_eq_left hsub, min_eq_right zero_le_one]

@[simp]
theorem interpolatedWeight_zero_left (j : ℕ) : interpolatedWeight 0 j = 0 :=
  interpolatedWeight_eq_zero_of_nonpos le_rfl j

/-- If `(j : ℝ) + 1 ≤ α`, the `j`-th interpolation weight equals `1`. -/
theorem interpolatedWeight_eq_one_of_add_one_le {α : ℝ} {j : ℕ} (h : (j : ℝ) + 1 ≤ α) :
    interpolatedWeight α j = 1 := by
  rw [interpolatedWeight_def]
  have h1 : 1 ≤ α - j := by linarith
  rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]

/-- If `j < ⌊α⌋₊`, the `j`-th interpolation weight equals `1`. -/
theorem interpolatedWeight_eq_one_of_lt {α : ℝ} {j : ℕ} (h : j < Nat.floor α) :
    interpolatedWeight α j = 1 := by
  have hα : 0 ≤ α := by
    by_contra hneg
    rw [Nat.floor_of_nonpos (le_of_not_ge hneg)] at h
    exact Nat.not_lt_zero j h
  have hj1 : (j : ℝ) + 1 ≤ α := by
    have hle : (j + 1 : ℕ) ≤ Nat.floor α := h
    calc
      (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) := by norm_num
      _ ≤ (Nat.floor α : ℝ) := Nat.cast_le.mpr hle
      _ ≤ α := Nat.floor_le hα
  exact interpolatedWeight_eq_one_of_add_one_le hj1

/-- For `0 ≤ α`, the weight at index `⌊α⌋₊` is the fractional part `α - ⌊α⌋₊`. -/
theorem interpolatedWeight_eq_sub_floor {α : ℝ} (hα : 0 ≤ α) :
    interpolatedWeight α (Nat.floor α) = α - Nat.floor α := by
  rw [interpolatedWeight_def]
  have hlo : 0 ≤ α - Nat.floor α := sub_nonneg.mpr (Nat.floor_le hα)
  have hhi : α - Nat.floor α ≤ 1 := by linarith [Nat.lt_floor_add_one α]
  rw [max_eq_right hlo, min_eq_right hhi]

/-- If `α ≤ j`, the `j`-th interpolation weight vanishes. -/
theorem interpolatedWeight_eq_zero_of_le {α : ℝ} {j : ℕ} (h : α ≤ j) :
    interpolatedWeight α j = 0 := by
  rw [interpolatedWeight_def]
  rw [max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]

/-- If `⌊α⌋₊ < j`, the `j`-th interpolation weight vanishes. -/
theorem interpolatedWeight_eq_zero_of_gt {α : ℝ} {j : ℕ} (h : Nat.floor α < j) :
    interpolatedWeight α j = 0 := by
  have hle : α ≤ j := by
    have hlt := Nat.lt_floor_add_one α
    have hj : (Nat.floor α + 1 : ℕ) ≤ j := h
    have hj' : (Nat.floor α : ℝ) + 1 ≤ j := by exact_mod_cast hj
    linarith
  exact interpolatedWeight_eq_zero_of_le hle

/-- At a natural number `k : ℕ`, `interpolatedWeight k j` is the indicator of `j < k`. -/
theorem interpolatedWeight_natCast (k j : ℕ) :
    interpolatedWeight k j = if j < k then 1 else 0 := by
  split_ifs with h
  · exact interpolatedWeight_eq_one_of_add_one_le (by exact_mod_cast h)
  · exact interpolatedWeight_eq_zero_of_le (by exact_mod_cast le_of_not_gt h)

/-- Over `Fin n`, the total mass of `interpolatedWeight α` equals `min (max 0 α) n`. -/
theorem sum_interpolatedWeight_eq_min (n : ℕ) (α : ℝ) :
    ∑ j : Fin n, interpolatedWeight α j = min (max 0 α) n := by
  rcases le_or_gt α 0 with hα0 | hα0
  · rw [max_eq_left hα0, min_eq_left (Nat.cast_nonneg n)]
    exact Finset.sum_eq_zero fun j _ ↦ interpolatedWeight_eq_zero_of_nonpos hα0 j
  · rcases le_or_gt (n : ℝ) α with hnα | hαn
    · rw [max_eq_right hα0.le, min_eq_right hnα]
      have h1 : ∀ j : Fin n, interpolatedWeight α j = 1 := fun j ↦
        interpolatedWeight_eq_one_of_add_one_le (le_trans (by exact_mod_cast j.isLt) hnα)
      simp [h1]
    · rw [max_eq_right hα0.le, min_eq_left hαn.le]
      let k := Nat.floor α
      have hk : k < n := by
        have hk' : (k : ℝ) < n := (Nat.floor_le hα0.le).trans_lt hαn
        exact_mod_cast hk'
      rw [Fin.sum_univ_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hk),
        Finset.sum_range_succ]
      have hpre : ∑ j ∈ Finset.range k, interpolatedWeight α j = k := by
        have h1 : ∀ j ∈ Finset.range k, interpolatedWeight α j = 1 := fun j hj ↦
          interpolatedWeight_eq_one_of_lt (Finset.mem_range.mp hj)
        rw [Finset.sum_congr rfl h1]
        simp
      have hmid : interpolatedWeight α k = α - k := interpolatedWeight_eq_sub_floor hα0.le
      have hpost : ∑ j ∈ Finset.Ico (k + 1) n, interpolatedWeight α j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        exact interpolatedWeight_eq_zero_of_gt (Finset.mem_Ico.mp hj).1
      rw [hpre, hmid, hpost]
      ring

/-- For `0 ≤ α ≤ n`, the weights `interpolatedWeight α` over `Fin n` sum to `α`. -/
theorem sum_interpolatedWeight_eq {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hαn : α ≤ n) :
    ∑ j : Fin n, interpolatedWeight α j = α := by
  rw [sum_interpolatedWeight_eq_min, max_eq_right hα0, min_eq_left hαn]

end InterpolatedWeight

section InterpolatedEigenSum

/-- The continuous piecewise-linear interpolation `∑ j, interpolatedWeight α j * lam j` of the
partial sums of a tuple `lam : Fin n → ℝ`. -/
noncomputable def interpolatedEigenSum {n : ℕ} (lam : Fin n → ℝ) (α : ℝ) : ℝ :=
  ∑ j : Fin n, interpolatedWeight α j * lam j

/-- Definitional characterization of `InnerProductSpace.interpolatedEigenSum`. -/
theorem interpolatedEigenSum_def {n : ℕ} (lam : Fin n → ℝ) (α : ℝ) :
    interpolatedEigenSum lam α = ∑ j : Fin n, interpolatedWeight α j * lam j := by
  unfold interpolatedEigenSum
  rfl

/-- When `α ≤ 0`, `interpolatedEigenSum lam α` vanishes. -/
theorem interpolatedEigenSum_eq_zero_of_nonpos {n : ℕ} (lam : Fin n → ℝ) {α : ℝ} (hα : α ≤ 0) :
    interpolatedEigenSum lam α = 0 := by
  rw [interpolatedEigenSum_def]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [interpolatedWeight_eq_zero_of_nonpos hα, zero_mul]

@[simp]
theorem interpolatedEigenSum_zero_right {n : ℕ} (lam : Fin n → ℝ) :
    interpolatedEigenSum lam 0 = 0 :=
  interpolatedEigenSum_eq_zero_of_nonpos lam le_rfl

@[simp]
theorem interpolatedEigenSum_add {n : ℕ} (lam₁ lam₂ : Fin n → ℝ) (α : ℝ) :
    interpolatedEigenSum (lam₁ + lam₂) α =
      interpolatedEigenSum lam₁ α + interpolatedEigenSum lam₂ α := by
  simp only [interpolatedEigenSum_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp]
theorem interpolatedEigenSum_smul {n : ℕ} (c : ℝ) (lam : Fin n → ℝ) (α : ℝ) :
    interpolatedEigenSum (c • lam) α = c * interpolatedEigenSum lam α := by
  simp only [interpolatedEigenSum_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp]
theorem interpolatedEigenSum_neg {n : ℕ} (lam : Fin n → ℝ) (α : ℝ) :
    interpolatedEigenSum (-lam) α = -interpolatedEigenSum lam α := by
  simp only [interpolatedEigenSum_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

@[simp]
theorem interpolatedEigenSum_const {n : ℕ} (c α : ℝ) :
    interpolatedEigenSum (fun _ : Fin n ↦ c) α = min (max 0 α) n * c := by
  rw [interpolatedEigenSum_def, ← Finset.sum_mul, sum_interpolatedWeight_eq_min]

/-- On a constant tuple `fun _ ↦ c` with `0 ≤ α ≤ n`, `interpolatedEigenSum` equals `α * c`. -/
theorem interpolatedEigenSum_const_of_le {n : ℕ} (c : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hαn : α ≤ n) :
    interpolatedEigenSum (fun _ : Fin n ↦ c) α = α * c := by
  rw [interpolatedEigenSum_const, max_eq_right hα0, min_eq_left hαn]

/-- Pointwise comparison of tuples is preserved by `interpolatedEigenSum`. -/
theorem interpolatedEigenSum_mono {n : ℕ} {lam₁ lam₂ : Fin n → ℝ} (h : ∀ j, lam₁ j ≤ lam₂ j)
    (α : ℝ) :
    interpolatedEigenSum lam₁ α ≤ interpolatedEigenSum lam₂ α := by
  rw [interpolatedEigenSum_def, interpolatedEigenSum_def]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (h j) (interpolatedWeight_nonneg α j)

/-- For `0 ≤ α`, `interpolatedEigenSum lam α` splits into the sum of the first `⌊α⌋₊` entries
plus the fractional contribution `(α - ⌊α⌋₊) * lam ⌊α⌋₊` when `⌊α⌋₊ < n`. -/
theorem interpolatedEigenSum_eq_floor_add_frac {n : ℕ} (lam : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    interpolatedEigenSum lam α =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < Nat.floor α), lam j) +
        if h : Nat.floor α < n then (α - Nat.floor α) * lam ⟨Nat.floor α, h⟩ else 0 := by
  rw [interpolatedEigenSum_def]
  have hterm : ∀ j : Fin n,
      interpolatedWeight α j * lam j =
        (if (j : ℕ) < Nat.floor α then lam j else 0) +
          if (j : ℕ) = Nat.floor α then (α - Nat.floor α) * lam j else 0 := by
    intro j
    rcases lt_trichotomy (j : ℕ) (Nat.floor α) with hlt | heq | hgt
    · rw [interpolatedWeight_eq_one_of_lt hlt, one_mul,
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne), add_zero]
    · rw [heq, interpolatedWeight_eq_sub_floor hα,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
    · rw [interpolatedWeight_eq_zero_of_gt hgt, zero_mul,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.not_gt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'), add_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨Nat.floor α, h⟩]
    · simp
    · intro b _ hb
      have hb' : (b : ℕ) ≠ Nat.floor α := fun hval ↦ hb (Fin.ext hval)
      simp [hb']
    · intro hab
      exact absurd (Finset.mem_univ _) hab
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : (j : ℕ) ≠ Nat.floor α := fun heq ↦ h (heq ▸ j.isLt)
    simp [hj]

/-- At an integer `k : ℕ`, `interpolatedEigenSum lam k` is the partial sum over indices `< k`. -/
theorem interpolatedEigenSum_natCast {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) :
    interpolatedEigenSum lam k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), lam j := by
  rw [interpolatedEigenSum_eq_floor_add_frac lam (Nat.cast_nonneg k), Nat.floor_natCast]
  split_ifs <;> simp

/-- For `(n : ℝ) ≤ α`, `interpolatedEigenSum lam α` equals the full sum `∑ j, lam j`. -/
theorem interpolatedEigenSum_eq_sum_of_le {n : ℕ} (lam : Fin n → ℝ) {α : ℝ} (hα : (n : ℝ) ≤ α) :
    interpolatedEigenSum lam α = ∑ j : Fin n, lam j := by
  rw [interpolatedEigenSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [interpolatedWeight_eq_one_of_add_one_le (le_trans (by exact_mod_cast j.isLt) hα), one_mul]

@[simp]
theorem interpolatedEigenSum_eq_sum_of_eq {n : ℕ} (lam : Fin n → ℝ) :
    interpolatedEigenSum lam n = ∑ j : Fin n, lam j :=
  interpolatedEigenSum_eq_sum_of_le lam le_rfl

end InterpolatedEigenSum

section GreedyAndExtremalBounds

/-- **Homogeneous greedy weighted lower bound.** For a monotone tuple `lam : Fin n → ℝ`,
`0 < α ≤ n`, and nonnegative weights `w` with `∑ j, w j = W` and `w j ≤ W / α`, the
`w`-weighted average of `lam` is bounded below by the `interpolatedEigenSum` average:
`W * interpolatedEigenSum lam α ≤ α * ∑ j, w j * lam j`. -/
theorem mul_interpolatedEigenSum_le_mul_sum_mul {n : ℕ} {lam w : Fin n → ℝ}
    (hmono : Monotone lam) {α W : ℝ} (hα0 : 0 < α) (hαn : α ≤ n)
    (hw0 : ∀ j, 0 ≤ w j) (hw_le : ∀ j, w j ≤ W / α) (hsum : ∑ j, w j = W) :
    W * interpolatedEigenSum lam α ≤ α * ∑ j, w j * lam j := by
  have hn0 : 0 < n := Nat.cast_pos.mp (hα0.trans_le hαn)
  let k : ℕ := min (Nat.floor α) (n - 1)
  have hk_lt : k < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn0 Nat.one_pos)
  let k₀ : Fin n := ⟨k, hk_lt⟩
  have hterm : ∀ j : Fin n,
      0 ≤ (α * w j - W * interpolatedWeight α j) * (lam j - lam k₀) := by
    intro j
    rcases lt_trichotomy (j : ℕ) k with hlt | heq | hgt
    · have hj_floor : (j : ℕ) < Nat.floor α := lt_of_lt_of_le hlt (min_le_left _ _)
      have hdiff_w : α * w j - W * interpolatedWeight α j ≤ 0 := by
        rw [interpolatedWeight_eq_one_of_lt hj_floor, mul_one]
        linarith [(le_div_iff₀' hα0).mp (hw_le j)]
      have hdiff_lam : lam j - lam k₀ ≤ 0 := sub_nonpos.mpr (hmono hlt.le)
      exact mul_nonneg_of_nonpos_of_nonpos hdiff_w hdiff_lam
    · have hj_eq : j = k₀ := Fin.ext heq
      simp [hj_eq]
    · have hk_eq : k = Nat.floor α := by
        have hlt_sub : k < n - 1 := by omega
        exact min_eq_left_of_lt (lt_of_eq_of_lt rfl (by omega))
      have hj_floor : Nat.floor α < (j : ℕ) := hk_eq ▸ hgt
      have hdiff_w : 0 ≤ α * w j - W * interpolatedWeight α j := by
        rw [interpolatedWeight_eq_zero_of_gt hj_floor, mul_zero, sub_zero]
        exact mul_nonneg hα0.le (hw0 j)
      have hdiff_lam : 0 ≤ lam j - lam k₀ := sub_nonneg.mpr (hmono hgt.le)
      exact mul_nonneg hdiff_w hdiff_lam
  have hsum_nonneg :
      0 ≤ ∑ j : Fin n, (α * w j - W * interpolatedWeight α j) * (lam j - lam k₀) :=
    Finset.sum_nonneg fun j _ ↦ hterm j
  have hexpand :
      ∑ j : Fin n, (α * w j - W * interpolatedWeight α j) * (lam j - lam k₀) =
        (α * ∑ j, w j * lam j - W * interpolatedEigenSum lam α) -
          lam k₀ * (α * ∑ j, w j - W * ∑ j : Fin n, interpolatedWeight α j) := by
    calc
      ∑ j : Fin n, (α * w j - W * interpolatedWeight α j) * (lam j - lam k₀)
          = ∑ j : Fin n,
              ((α * (w j * lam j) - W * (interpolatedWeight α j * lam j)) -
                (lam k₀ * (α * w j) - lam k₀ * (W * interpolatedWeight α j))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = (α * ∑ j, w j * lam j - W * interpolatedEigenSum lam α) -
            lam k₀ * (α * ∑ j, w j - W * ∑ j : Fin n, interpolatedWeight α j) := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, interpolatedEigenSum_def]
            ring
  rw [hexpand, hsum, sum_interpolatedWeight_eq hα0.le hαn] at hsum_nonneg
  linarith

/-- **Greedy weighted lower bound (multiplicative form).** For a monotone tuple `lam : Fin n → ℝ`,
`0 < α ≤ n`, and probability weights `q` satisfying `0 ≤ q j ≤ 1 / α` and `∑ j, q j = 1`,
`interpolatedEigenSum lam α ≤ α * ∑ j, q j * lam j`. -/
theorem interpolatedEigenSum_le_mul_sum_mul {n : ℕ} {lam q : Fin n → ℝ}
    (hmono : Monotone lam) {α : ℝ} (hα0 : 0 < α) (hαn : α ≤ n)
    (hq0 : ∀ j, 0 ≤ q j) (hq_le : ∀ j, q j ≤ 1 / α) (hsum : ∑ j, q j = 1) :
    interpolatedEigenSum lam α ≤ α * ∑ j, q j * lam j := by
  simpa only [one_mul] using
    mul_interpolatedEigenSum_le_mul_sum_mul hmono hα0 hαn hq0 hq_le hsum

/-- **Greedy weighted lower bound.** For a monotone tuple `lam : Fin n → ℝ`, `0 < α ≤ n`, and
probability weights `q` satisfying `0 ≤ q j ≤ 1 / α` and `∑ j, q j = 1`,
`(1 / α) * interpolatedEigenSum lam α ≤ ∑ j, q j * lam j`. -/
theorem interpolatedEigenSum_div_le_sum_mul {n : ℕ} {lam q : Fin n → ℝ}
    (hmono : Monotone lam) {α : ℝ} (hα0 : 0 < α) (hαn : α ≤ n)
    (hq0 : ∀ j, 0 ≤ q j) (hq_le : ∀ j, q j ≤ 1 / α) (hsum : ∑ j, q j = 1) :
    (1 / α) * interpolatedEigenSum lam α ≤ ∑ j, q j * lam j := by
  have hmul := interpolatedEigenSum_le_mul_sum_mul hmono hα0 hαn hq0 hq_le hsum
  rw [one_div, inv_mul_le_iff₀ hα0]
  exact hmul

/-- **Interpolated greedy bound for sub-unit weights.** For a monotone tuple `lam : Fin n → ℝ`,
`0 ≤ α ≤ n`, and weights `0 ≤ w j ≤ 1` with `∑ j, w j = α`,
`interpolatedEigenSum lam α ≤ ∑ j, w j * lam j`. -/
theorem interpolatedEigenSum_le_sum_mul_of_le_one {n : ℕ} {lam w : Fin n → ℝ}
    (hmono : Monotone lam) {α : ℝ} (hα0 : 0 ≤ α) (hαn : α ≤ n)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (hsum : ∑ j, w j = α) :
    interpolatedEigenSum lam α ≤ ∑ j, w j * lam j := by
  rcases eq_or_lt_of_le hα0 with rfl | hpos
  · have hzero : ∀ j ∈ Finset.univ, w j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw0 j).mp hsum
    rw [interpolatedEigenSum_zero_right]
    exact (Finset.sum_eq_zero fun j hj ↦ by rw [hzero j hj, zero_mul]).ge
  · have hw_le : ∀ j, w j ≤ α / α := fun j ↦ by rw [div_self hpos.ne']; exact hw1 j
    have hmul := mul_interpolatedEigenSum_le_mul_sum_mul hmono hpos hαn hw0 hw_le hsum
    exact le_of_mul_le_mul_left hmul hpos

/-- **Minimum-entry bound from the interpolated average.** For a monotone tuple `lam : Fin n → ℝ`
and `0 < α ≤ n`, the smallest entry `lam 0` is at most `(1 / α) * interpolatedEigenSum lam α`. -/
theorem min_le_interpolatedEigenSum_div {n : ℕ} {lam : Fin n → ℝ} (hmono : Monotone lam)
    {α : ℝ} (hα : 0 < α) (hαn : α ≤ n) :
    lam ⟨0, Nat.cast_pos.mp (hα.trans_le hαn)⟩ ≤ (1 / α) * interpolatedEigenSum lam α := by
  have hn0 : 0 < n := Nat.cast_pos.mp (hα.trans_le hαn)
  have hle : α * lam ⟨0, hn0⟩ ≤ interpolatedEigenSum lam α := by
    calc
      α * lam ⟨0, hn0⟩ = (∑ j : Fin n, interpolatedWeight α j) * lam ⟨0, hn0⟩ := by
        rw [sum_interpolatedWeight_eq hα.le hαn]
      _ = ∑ j : Fin n, interpolatedWeight α j * lam ⟨0, hn0⟩ := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin n, interpolatedWeight α j * lam j :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hmono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
            (interpolatedWeight_nonneg α j)
      _ = interpolatedEigenSum lam α := (interpolatedEigenSum_def lam α).symm
  rw [one_div, le_inv_mul_iff₀ hα]
  linarith

/-- **Extremal trace-constrained minimum-entry bound.** For a monotone tuple `lam : Fin n → ℝ`
with `1 ≤ α < n`, total sum `∑ j, lam j = n * barLam`, and interpolated average lower bound
`-t * barLam ≤ (1 / α) * interpolatedEigenSum lam α`, the smallest entry satisfies
`-((n * (α - 1) + α * (n - 1) * t) / (n - α)) * barLam ≤ lam 0`. -/
theorem interpolatedEigenSum_ge_implies_first_ge {n : ℕ} {lam : Fin n → ℝ}
    (hmono : Monotone lam) {α barLam t : ℝ} (hα1 : 1 ≤ α) (hαn : α < n)
    (htr : ∑ j, lam j = (n : ℝ) * barLam)
    (havg : -t * barLam ≤ (1 / α) * interpolatedEigenSum lam α) :
    -((n * (α - 1) + α * (n - 1) * t) / (n - α)) * barLam ≤
      lam ⟨0, Nat.cast_pos.mp (lt_of_lt_of_le one_pos (hα1.trans hαn.le))⟩ := by
  have hα0 : 0 < α := lt_of_lt_of_le one_pos hα1
  have hn1 : 1 < n := by exact_mod_cast hα1.trans_lt hαn
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn1
  let i₀ : Fin n := ⟨0, hn0⟩
  let s : Finset (Fin n) := Finset.univ.erase i₀
  have hanti : AntivaryOn (fun j : Fin n ↦ interpolatedWeight α j) lam (s : Set (Fin n)) := by
    intro i _ j _ hij
    have hlt : i < j := lt_of_not_ge fun hji ↦ not_lt_of_ge (hmono hji) hij
    exact interpolatedWeight_antitone α hlt.le
  have hcheb := hanti.card_mul_sum_le_sum_mul_sum
  have hcard : (#s : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.succ_le_of_lt hn0), Nat.cast_one]
  have hw0 : interpolatedWeight α i₀ = 1 := by
    apply interpolatedWeight_eq_one_of_add_one_le
    simpa [i₀] using hα1
  have hsum_lam : ∑ j ∈ s, lam j = (n : ℝ) * barLam - lam i₀ := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i₀), htr]
  have hsum_w : ∑ j ∈ s, interpolatedWeight α j = α - 1 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i₀),
      sum_interpolatedWeight_eq hα0.le hαn.le, hw0]
  have hsum_prod :
      ∑ j ∈ s, interpolatedWeight α j * lam j = interpolatedEigenSum lam α - lam i₀ := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i₀), ← interpolatedEigenSum_def, hw0, one_mul]
  rw [hcard, hsum_prod, hsum_w, hsum_lam] at hcheb
  have havg' : -α * t * barLam ≤ interpolatedEigenSum lam α := by
    have hmul := mul_le_mul_of_nonneg_left havg hα0.le
    rw [← mul_assoc α (1 / α), mul_one_div_cancel hα0.ne', one_mul] at hmul
    linarith
  have hn_sub : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn0)
  have hcheb' : ((n : ℝ) - 1) * (-α * t * barLam - lam i₀) ≤
      (α - 1) * ((n : ℝ) * barLam - lam i₀) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right havg' (lam i₀)) hn_sub).trans hcheb
  rw [neg_mul, neg_le, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hαn)]
  linarith

end GreedyAndExtremalBounds

section TupleWitnesses

private lemma interpolatedEigenSum_five_halves_finFour (lam : Fin 4 → ℝ) :
    interpolatedEigenSum lam (5 / 2) = lam 0 + lam 1 + (1 / 2) * lam 2 := by
  rw [interpolatedEigenSum_def, Fin.sum_univ_four]
  have hw0 : interpolatedWeight (5 / 2) 0 = 1 :=
    interpolatedWeight_eq_one_of_add_one_le (by norm_num)
  have hw1 : interpolatedWeight (5 / 2) 1 = 1 :=
    interpolatedWeight_eq_one_of_add_one_le (by norm_num)
  have hw2 : interpolatedWeight (5 / 2) 2 = 1 / 2 := by
    have hf : Nat.floor (5 / 2 : ℝ) = 2 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    have hsub := interpolatedWeight_eq_sub_floor (α := 5 / 2) (by norm_num)
    rw [hf] at hsub
    simpa using show interpolatedWeight (5 / 2) 2 = 1 / 2 by linarith
  have hw3 : interpolatedWeight (5 / 2) 3 = 0 :=
    interpolatedWeight_eq_zero_of_le (by norm_num)
  change interpolatedWeight (5 / 2) 0 * lam 0 + interpolatedWeight (5 / 2) 1 * lam 1 +
      interpolatedWeight (5 / 2) 2 * lam 2 + interpolatedWeight (5 / 2) 3 * lam 3 = _
  rw [hw0, hw1, hw2, hw3]
  ring

/-- Concrete `Fin 4` witness for the greedy weighted bound at `α = 5 / 2` on `![1, 2, 4, 7]`:
greedy weights `![2 / 5, 2 / 5, 1 / 5, 0]` achieve exact equality `2 = 2`, while uniform weights
`![1 / 4, 1 / 4, 1 / 4, 1 / 4]` give strict inequality `2 < 7 / 2`. -/
theorem witness_interpolatedEigenSum_greedy_finFour :
    ∃ (lam qEq qStrict : Fin 4 → ℝ),
      Monotone lam ∧
      (∀ j, 0 ≤ qEq j) ∧ (∀ j, qEq j ≤ 1 / (5 / 2 : ℝ)) ∧ ∑ j, qEq j = 1 ∧
      (1 / (5 / 2 : ℝ)) * interpolatedEigenSum lam (5 / 2) = 2 ∧
      (1 / (5 / 2 : ℝ)) * interpolatedEigenSum lam (5 / 2) = ∑ j, qEq j * lam j ∧
      (∀ j, 0 ≤ qStrict j) ∧ (∀ j, qStrict j ≤ 1 / (5 / 2 : ℝ)) ∧ ∑ j, qStrict j = 1 ∧
      (1 / (5 / 2 : ℝ)) * interpolatedEigenSum lam (5 / 2) < ∑ j, qStrict j * lam j := by
  let lam : Fin 4 → ℝ := ![1, 2, 4, 7]
  let qEq : Fin 4 → ℝ := ![2 / 5, 2 / 5, 1 / 5, 0]
  let qStrict : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
  have hmono : Monotone lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam] <;> norm_num
  have hval : (1 / (5 / 2 : ℝ)) * interpolatedEigenSum lam (5 / 2) = 2 := by
    rw [interpolatedEigenSum_five_halves_finFour]
    norm_num [lam]
  refine ⟨lam, qEq, qStrict, hmono, ?_, ?_, ?_, hval, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [qEq]
  · intro j; fin_cases j <;> norm_num [qEq]
  · rw [Fin.sum_univ_four]; norm_num [qEq]
  · rw [hval, Fin.sum_univ_four]; norm_num [qEq, lam]
  · intro j; fin_cases j <;> norm_num [qStrict]
  · intro j; fin_cases j <;> norm_num [qStrict]
  · rw [Fin.sum_univ_four]; norm_num [qStrict]
  · rw [hval, Fin.sum_univ_four]; norm_num [qStrict, lam]

/-- Concrete `Fin 4` witness for the extremal minimum-entry bound at `α = 5 / 2`, `barLam = 1`,
and `t = 1 / 5` on `![-5, 3, 3, 3]`: equality holds with `lam 0 = -5`. -/
theorem witness_interpolatedEigenSum_extremal_finFour :
    ∃ lam : Fin 4 → ℝ,
      Monotone lam ∧
      ∑ j, lam j = (4 : ℝ) * 1 ∧
      (1 / (5 / 2 : ℝ)) * interpolatedEigenSum lam (5 / 2) = -(1 / 5 : ℝ) * 1 ∧
      -(((4 : ℝ) * ((5 / 2 : ℝ) - 1) + (5 / 2 : ℝ) * ((4 : ℝ) - 1) * (1 / 5 : ℝ)) /
        ((4 : ℝ) - (5 / 2 : ℝ))) * 1 = lam 0 := by
  let lam : Fin 4 → ℝ := ![-5, 3, 3, 3]
  have hmono : Monotone lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam] <;> norm_num
  refine ⟨lam, hmono, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four]; norm_num [lam]
  · rw [interpolatedEigenSum_five_halves_finFour]
    norm_num [lam]
  · norm_num [lam]

end TupleWitnesses

end InnerProductSpace

namespace LinearMap.IsSymmetric

section InterpolatedEigenvalues

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E} {n : ℕ}

/-- The interpolated partial sum of the ascending eigenvalues `hT.eigenvaluesAsc hn` of a
symmetric endomorphism `T` at parameter `α : ℝ`. -/
noncomputable def interpolatedEigenvalues (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    (α : ℝ) : ℝ :=
  InnerProductSpace.interpolatedEigenSum (hT.eigenvaluesAsc hn) α

/-- Definitional characterization of `LinearMap.IsSymmetric.interpolatedEigenvalues`. -/
theorem interpolatedEigenvalues_def (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    (α : ℝ) :
    hT.interpolatedEigenvalues hn α =
      InnerProductSpace.interpolatedEigenSum (hT.eigenvaluesAsc hn) α := by
  unfold interpolatedEigenvalues
  rfl

@[simp]
theorem interpolatedEigenvalues_zero_right (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) :
    hT.interpolatedEigenvalues hn 0 = 0 := by
  rw [interpolatedEigenvalues_def, InnerProductSpace.interpolatedEigenSum_zero_right]

/-- Floor-plus-fractional decomposition of `hT.interpolatedEigenvalues hn α` for `0 ≤ α`. -/
theorem interpolatedEigenvalues_eq_floor_add_frac (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) {α : ℝ} (hα : 0 ≤ α) :
    hT.interpolatedEigenvalues hn α =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < Nat.floor α),
          hT.eigenvaluesAsc hn j) +
        if h : Nat.floor α < n then
          (α - Nat.floor α) * hT.eigenvaluesAsc hn ⟨Nat.floor α, h⟩
        else 0 := by
  rw [interpolatedEigenvalues_def, InnerProductSpace.interpolatedEigenSum_eq_floor_add_frac _ hα]

/-- At an integer `k : ℕ`, `hT.interpolatedEigenvalues hn k` equals the sum of the `k` smallest
eigenvalues of `T`. -/
theorem interpolatedEigenvalues_natCast (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    (k : ℕ) :
    hT.interpolatedEigenvalues hn k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), hT.eigenvaluesAsc hn j := by
  rw [interpolatedEigenvalues_def, InnerProductSpace.interpolatedEigenSum_natCast]

/-- At full dimension `α = n`, `hT.interpolatedEigenvalues hn n` equals `re (tr T)`. -/
theorem interpolatedEigenvalues_eq_re_trace (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) :
    hT.interpolatedEigenvalues hn n = RCLike.re (T.trace 𝕜 E) := by
  rw [interpolatedEigenvalues_def, InnerProductSpace.interpolatedEigenSum_eq_sum_of_eq,
    hT.sum_eigenvaluesAsc_eq_re_trace hn]

/-- `interpolatedEigenvalues` depends only on the operator, not on the symmetry proof. -/
theorem interpolatedEigenvalues_congr {S₁ S₂ : E →ₗ[𝕜] E} (h : S₁ = S₂)
    (hS₁ : S₁.IsSymmetric) (hS₂ : S₂.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (α : ℝ) :
    hS₁.interpolatedEigenvalues hn α = hS₂.interpolatedEigenvalues hn α := by
  rw [interpolatedEigenvalues_def, interpolatedEigenvalues_def,
    LinearMap.IsSymmetric.eigenvaluesAsc_congr h hS₁ hS₂ hn]

/-- Changing the dimension equality witness leaves `interpolatedEigenvalues` invariant. -/
theorem interpolatedEigenvalues_cast (hT : T.IsSymmetric) {m : ℕ}
    (hm : Module.finrank 𝕜 E = m) (hn : Module.finrank 𝕜 E = n) (hmn : m = n) (α : ℝ) :
    hT.interpolatedEigenvalues hm α = hT.interpolatedEigenvalues hn α := by
  subst hmn
  rfl

private lemma spectralWeights_identities (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    {ι : Type*} [Fintype ι] {v : ι → E} (hv : Orthonormal 𝕜 v) (c : ι → ℝ) :
    let q : Fin n → ℝ :=
      fun j ↦ ∑ i, c i * ‖(hT.eigenvectorBasis hn).repr (v i) j.rev‖ ^ 2
    ∑ j, q j = ∑ i, c i ∧
      ∑ j, q j * hT.eigenvaluesAsc hn j = ∑ i, c i * RCLike.re ⟪T (v i), v i⟫_𝕜 := by
  intro q
  constructor
  · simp only [q]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    have hparseval :
        ∑ j : Fin n, ‖(hT.eigenvectorBasis hn).repr (v i) j.rev‖ ^ 2 = 1 := by
      have hrev :
          ∑ j : Fin n, ‖(hT.eigenvectorBasis hn).repr (v i) j.rev‖ ^ 2 =
            ∑ j : Fin n, ‖(hT.eigenvectorBasis hn).repr (v i) j‖ ^ 2 :=
        Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
      rw [hrev]
      simpa [OrthonormalBasis.repr_apply_apply, hv.1 i] using
        (hT.eigenvectorBasis hn).sum_sq_norm_inner_right (v i)
    rw [hparseval, mul_one]
  · simp only [q, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn (v i), Finset.mul_sum]
    refine (Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_).symm
    rw [Fin.revPerm_apply, Fin.rev_rev, hT.eigenvaluesAsc_rev hn j]
    ring

private lemma spectralWeights_le_of_le (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    {ι : Type*} [Fintype ι] {v : ι → E} (hv : Orthonormal 𝕜 v) {c : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hc_le : ∀ i, c i ≤ M) (j : Fin n) :
    ∑ i, c i * ‖(hT.eigenvectorBasis hn).repr (v i) j.rev‖ ^ 2 ≤ M := by
  have hbessel : ∑ i, ‖(hT.eigenvectorBasis hn).repr (v i) j.rev‖ ^ 2 ≤ 1 := by
    have hb := hv.sum_inner_products_le (s := Finset.univ) (hT.eigenvectorBasis hn j.rev)
    simpa only [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.norm_eq_one, one_pow,
      norm_inner_symm _ (v _)] using hb
  calc
    ∑ i, c i * ‖(hT.eigenvectorBasis hn).repr (v i) j.rev‖ ^ 2
        ≤ ∑ i, M * ‖(hT.eigenvectorBasis hn).repr (v i) j.rev‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc_le i) (sq_nonneg _)
    _ = M * ∑ i, ‖(hT.eigenvectorBasis hn).repr (v i) j.rev‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hbessel hM
    _ = M := mul_one M

/-- **Interpolated lower Ky Fan trace inequality.** For a symmetric operator `T`, an orthonormal
family `v : ι → E`, and weights `0 ≤ w i ≤ 1` with `∑ i, w i = α`,
`hT.interpolatedEigenvalues hn α ≤ ∑ i, w i * re ⟪T (v i), v i⟫`. -/
theorem interpolatedEigenvalues_le_sum_re_inner_mul (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) {ι : Type*} [Fintype ι] {v : ι → E} (hv : Orthonormal 𝕜 v)
    {w : ι → ℝ} {α : ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hwsum : ∑ i, w i = α) :
    hT.interpolatedEigenvalues hn α ≤ ∑ i, w i * RCLike.re ⟪T (v i), v i⟫_𝕜 := by
  have hα0 : 0 ≤ α := hwsum ▸ Finset.sum_nonneg fun i _ ↦ hw0 i
  have hcard : Fintype.card ι ≤ n := hn ▸ hv.linearIndependent.fintype_card_le_finrank
  have hαn : α ≤ n := by
    calc
      α = ∑ i, w i := hwsum.symm
      _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hw1 i
      _ = Fintype.card ι := by simp
      _ ≤ n := by exact_mod_cast hcard
  let q : Fin n → ℝ := fun j ↦ ∑ i, w i * ‖(hT.eigenvectorBasis hn).repr (v i) j.rev‖ ^ 2
  have hq0 : ∀ j, 0 ≤ q j := fun j ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) (sq_nonneg _)
  have hq1 : ∀ j, q j ≤ 1 := fun j ↦ spectralWeights_le_of_le hT hn hv zero_le_one hw1 j
  obtain ⟨hqsum, hqinner⟩ := spectralWeights_identities hT hn hv w
  rw [interpolatedEigenvalues_def, ← hqinner]
  exact InnerProductSpace.interpolatedEigenSum_le_sum_mul_of_le_one
    (hT.eigenvaluesAsc_monotone hn) hα0 hαn hq0 hq1 (hqsum.trans hwsum)

/-- **Greedy Rayleigh average bound for symmetric operators.** For a symmetric operator `T`, an
orthonormal family `v : ι → E`, and probability weights `0 ≤ c i ≤ 1 / α` with `∑ i, c i = 1`,
`(1 / α) * hT.interpolatedEigenvalues hn α ≤ ∑ i, c i * re ⟪T (v i), v i⟫`. -/
theorem interpolatedEigenvalues_div_le_sum_re_inner (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) {ι : Type*} [Fintype ι] {v : ι → E} (hv : Orthonormal 𝕜 v)
    {c : ι → ℝ} {α : ℝ} (hα : 0 < α) (hc0 : ∀ i, 0 ≤ c i) (hc_le : ∀ i, c i ≤ 1 / α)
    (hcsum : ∑ i, c i = 1) :
    (1 / α) * hT.interpolatedEigenvalues hn α ≤ ∑ i, c i * RCLike.re ⟪T (v i), v i⟫_𝕜 := by
  have hcard : Fintype.card ι ≤ n := hn ▸ hv.linearIndependent.fintype_card_le_finrank
  have hαn : α ≤ n := by
    have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) * (1 / α) := by
      calc
        (1 : ℝ) = ∑ i, c i := hcsum.symm
        _ ≤ ∑ _i : ι, (1 / α) := Finset.sum_le_sum fun i _ ↦ hc_le i
        _ = (Fintype.card ι : ℝ) * (1 / α) := by simp
    have hα_card : α ≤ Fintype.card ι := by
      rw [mul_one_div, le_div_iff₀ hα, one_mul] at h1
      exact h1
    exact hα_card.trans (by exact_mod_cast hcard)
  let q : Fin n → ℝ := fun j ↦ ∑ i, c i * ‖(hT.eigenvectorBasis hn).repr (v i) j.rev‖ ^ 2
  have hq0 : ∀ j, 0 ≤ q j := fun j ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc0 i) (sq_nonneg _)
  have hq_le : ∀ j, q j ≤ 1 / α := fun j ↦
    spectralWeights_le_of_le hT hn hv (one_div_nonneg.mpr hα.le) hc_le j
  obtain ⟨hqsum, hqinner⟩ := spectralWeights_identities hT hn hv c
  rw [interpolatedEigenvalues_def, ← hqinner]
  exact InnerProductSpace.interpolatedEigenSum_div_le_sum_mul
    (hT.eigenvaluesAsc_monotone hn) hα hαn hq0 hq_le (hqsum.trans hcsum)

/-- **Normalized subspace-projection Rayleigh bound.** For any subspace `J ⊆ E` and
`0 < α ≤ dim J`, `(1 / α) * hT.interpolatedEigenvalues hn α` is bounded above by the normalized
projected trace `(1 / dim J) * re (tr (P_J ∘ₗ T ∘ₗ P_J))`. -/
theorem interpolatedEigenvalues_div_le_re_trace_orthogonalProjection (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (J : Submodule 𝕜 E) {α : ℝ} (hα0 : 0 < α)
    (hαJ : α ≤ Module.finrank 𝕜 J) :
    (1 / α) * hT.interpolatedEigenvalues hn α ≤
      (1 / (Module.finrank 𝕜 J : ℝ)) *
        RCLike.re (LinearMap.trace 𝕜 E
          (J.starProjection.toLinearMap ∘ₗ T ∘ₗ J.starProjection.toLinearMap)) := by
  let b := stdOrthonormalBasis 𝕜 J
  have hw : Orthonormal 𝕜 (fun i ↦ (b i : E)) := by
    refine ⟨fun i ↦ b.orthonormal.1 i, fun {i j} hij ↦ ?_⟩
    simpa [Submodule.coe_inner] using b.orthonormal.2 hij
  have hdim_pos : (0 : ℝ) < Module.finrank 𝕜 J := lt_of_lt_of_le hα0 hαJ
  have hle := hT.interpolatedEigenvalues_div_le_sum_re_inner hn hw
    (c := fun _ ↦ 1 / (Module.finrank 𝕜 J : ℝ)) hα0
    (fun _ ↦ by positivity)
    (fun _ ↦ one_div_le_one_div_of_le hα0 hαJ)
    (by simp [hdim_pos.ne'])
  rw [LinearMap.re_trace_starProjection_comp_eq_sum_re_inner T J b, Finset.mul_sum]
  exact hle

/-- **Operator extremal minimum-eigenvalue bound.** If `1 ≤ α < n`, `re (tr T) = n * barLam`,
and `-t * barLam ≤ (1 / α) * hT.interpolatedEigenvalues hn α`, then the smallest eigenvalue of `T`
satisfies `-((n * (α - 1) + α * (n - 1) * t) / (n - α)) * barLam ≤ hT.eigenvaluesAsc hn 0`. -/
theorem interpolatedEigenvalues_ge_implies_first_ge (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) {α barLam t : ℝ} (hα1 : 1 ≤ α) (hαn : α < n)
    (htr : RCLike.re (T.trace 𝕜 E) = (n : ℝ) * barLam)
    (havg : -t * barLam ≤ (1 / α) * hT.interpolatedEigenvalues hn α) :
    -((n * (α - 1) + α * (n - 1) * t) / (n - α)) * barLam ≤
      hT.eigenvaluesAsc hn ⟨0, Nat.cast_pos.mp (lt_of_lt_of_le one_pos (hα1.trans hαn.le))⟩ := by
  rw [← hT.sum_eigenvaluesAsc_eq_re_trace hn] at htr
  exact InnerProductSpace.interpolatedEigenSum_ge_implies_first_ge
    (hT.eigenvaluesAsc_monotone hn) hα1 hαn htr havg

end InterpolatedEigenvalues

section InterpolatedEigenvaluesReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E →ₗ[ℝ] E} {n : ℕ}

/-- Real specialization of `LinearMap.IsSymmetric.interpolatedEigenvalues_eq_re_trace`. -/
theorem interpolatedEigenvalues_eq_trace (hT : T.IsSymmetric) (hn : Module.finrank ℝ E = n) :
    hT.interpolatedEigenvalues hn n = T.trace ℝ E := by
  simpa using hT.interpolatedEigenvalues_eq_re_trace hn

/-- Real specialization of `LinearMap.IsSymmetric.interpolatedEigenvalues_div_le_sum_re_inner`. -/
theorem interpolatedEigenvalues_div_le_sum_inner (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = n) {ι : Type*} [Fintype ι] {v : ι → E} (hv : Orthonormal ℝ v)
    {c : ι → ℝ} {α : ℝ} (hα : 0 < α) (hc0 : ∀ i, 0 ≤ c i) (hc_le : ∀ i, c i ≤ 1 / α)
    (hcsum : ∑ i, c i = 1) :
    (1 / α) * hT.interpolatedEigenvalues hn α ≤ ∑ i, c i * ⟪T (v i), v i⟫_ℝ := by
  simpa using hT.interpolatedEigenvalues_div_le_sum_re_inner hn hv hα hc0 hc_le hcsum

/-- Real specialization of
`LinearMap.IsSymmetric.interpolatedEigenvalues_div_le_re_trace_orthogonalProjection`. -/
theorem interpolatedEigenvalues_div_le_trace_orthogonalProjection (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = n) (J : Submodule ℝ E) {α : ℝ} (hα0 : 0 < α)
    (hαJ : α ≤ Module.finrank ℝ J) :
    (1 / α) * hT.interpolatedEigenvalues hn α ≤
      (1 / (Module.finrank ℝ J : ℝ)) *
        LinearMap.trace ℝ E
          (J.starProjection.toLinearMap ∘ₗ T ∘ₗ J.starProjection.toLinearMap) := by
  simpa using hT.interpolatedEigenvalues_div_le_re_trace_orthogonalProjection hn J hα0 hαJ

end InterpolatedEigenvaluesReal

section OperatorWitnesses

private noncomputable def diagOp {m : ℕ} (d : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.constr ℝ
    (fun i ↦ d i • EuclideanSpace.basisFun (Fin m) ℝ i)

private lemma diagOp_basisFun {m : ℕ} (d : Fin m → ℝ) (i : Fin m) :
    diagOp d (EuclideanSpace.basisFun (Fin m) ℝ i) =
      d i • EuclideanSpace.basisFun (Fin m) ℝ i := by
  simp [diagOp]

private lemma diagOp_isSymmetric {m : ℕ} (d : Fin m → ℝ) : (diagOp d).IsSymmetric := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  intro x y
  have hx : x = ∑ i, ⟪e i, x⟫_ℝ • e i := by
    simpa only [OrthonormalBasis.repr_apply_apply] using (e.sum_repr' x).symm
  have hy : y = ∑ j, ⟪e j, y⟫_ℝ • e j := by
    simpa only [OrthonormalBasis.repr_apply_apply] using (e.sum_repr' y).symm
  nth_rw 1 [hx, hy]
  nth_rw 2 [hx, hy]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [e]
  rw [diagOp_basisFun, diagOp_basisFun, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal j i]
  split_ifs with hij
  · subst hij
    ring
  · ring

private lemma diagOp_eigenvaluesAsc {m : ℕ} {d : Fin m → ℝ} (hd : Monotone d) :
    (diagOp_isSymmetric d).eigenvaluesAsc finrank_euclideanSpace_fin = d := by
  have hanti : Antitone (fun j : Fin m ↦ d j.rev) :=
    fun _ _ hij ↦ hd (Fin.rev_le_rev.mpr hij)
  have heig : ∀ j : Fin m,
      diagOp d ((EuclideanSpace.basisFun (Fin m) ℝ).reindex Fin.revPerm j) =
        d j.rev • ((EuclideanSpace.basisFun (Fin m) ℝ).reindex Fin.revPerm j) := by
    intro j
    rw [OrthonormalBasis.reindex_apply]
    exact diagOp_basisFun d j.rev
  have hrev :=
    (diagOp_isSymmetric d).eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin
      ((EuclideanSpace.basisFun (Fin m) ℝ).reindex Fin.revPerm) hanti heig
  ext i
  rw [eigenvaluesAsc_def, hrev]
  dsimp only
  rw [Fin.rev_rev]

private lemma inner_diagOp_basisFun {m : ℕ} (d : Fin m → ℝ) (i : Fin m) :
    ⟪diagOp d (EuclideanSpace.basisFun (Fin m) ℝ i),
      EuclideanSpace.basisFun (Fin m) ℝ i⟫_ℝ = d i := by
  rw [diagOp_basisFun, real_inner_smul_left, real_inner_self_eq_norm_sq,
    (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.1 i, one_pow, mul_one]

/-- Concrete symmetric-operator witness on `EuclideanSpace ℝ (Fin 4)` with eigenvalues
`![1, 2, 4, 7]`: at `α = 5 / 2`, the greedy weights `![2 / 5, 2 / 5, 1 / 5, 0]` attain equality
in `interpolatedEigenvalues_div_le_sum_inner`, whereas uniform weights yield strict inequality. -/
theorem witness_interpolatedEigenvalues_greedy_finFour :
    ∃ (S : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (hS : S.IsSymmetric)
      (qEq qStrict : Fin 4 → ℝ),
      hS.eigenvaluesAsc finrank_euclideanSpace_fin = ![1, 2, 4, 7] ∧
      (∀ i, 0 ≤ qEq i) ∧ (∀ i, qEq i ≤ 1 / (5 / 2 : ℝ)) ∧ ∑ i, qEq i = 1 ∧
      (1 / (5 / 2 : ℝ)) * hS.interpolatedEigenvalues finrank_euclideanSpace_fin (5 / 2) =
        ∑ i, qEq i * ⟪S (EuclideanSpace.basisFun (Fin 4) ℝ i),
          EuclideanSpace.basisFun (Fin 4) ℝ i⟫_ℝ ∧
      (∀ i, 0 ≤ qStrict i) ∧ (∀ i, qStrict i ≤ 1 / (5 / 2 : ℝ)) ∧ ∑ i, qStrict i = 1 ∧
      (1 / (5 / 2 : ℝ)) * hS.interpolatedEigenvalues finrank_euclideanSpace_fin (5 / 2) <
        ∑ i, qStrict i * ⟪S (EuclideanSpace.basisFun (Fin 4) ℝ i),
          EuclideanSpace.basisFun (Fin 4) ℝ i⟫_ℝ := by
  let d : Fin 4 → ℝ := ![1, 2, 4, 7]
  let qEq : Fin 4 → ℝ := ![2 / 5, 2 / 5, 1 / 5, 0]
  let qStrict : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
  have hd : Monotone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d] <;> norm_num
  let S := diagOp d
  have hS := diagOp_isSymmetric d
  have heig : hS.eigenvaluesAsc finrank_euclideanSpace_fin = d := diagOp_eigenvaluesAsc hd
  have hval : (1 / (5 / 2 : ℝ)) *
      hS.interpolatedEigenvalues finrank_euclideanSpace_fin (5 / 2) = 2 := by
    rw [interpolatedEigenvalues_def, heig,
      InnerProductSpace.interpolatedEigenSum_five_halves_finFour]
    norm_num [d]
  refine ⟨S, hS, qEq, qStrict, heig, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [qEq]
  · intro j; fin_cases j <;> norm_num [qEq]
  · rw [Fin.sum_univ_four]; norm_num [qEq]
  · rw [hval]
    simp_rw [S, inner_diagOp_basisFun]
    rw [Fin.sum_univ_four]
    norm_num [qEq, d]
  · intro j; fin_cases j <;> norm_num [qStrict]
  · intro j; fin_cases j <;> norm_num [qStrict]
  · rw [Fin.sum_univ_four]; norm_num [qStrict]
  · rw [hval]
    simp_rw [S, inner_diagOp_basisFun]
    rw [Fin.sum_univ_four]
    norm_num [qStrict, d]

/-- Concrete symmetric-operator witness on `EuclideanSpace ℝ (Fin 4)` with eigenvalues
`![-5, 3, 3, 3]`: equality holds in `interpolatedEigenvalues_ge_implies_first_ge` at `α = 5 / 2`,
`barLam = 1`, and `t = 1 / 5`. -/
theorem witness_interpolatedEigenvalues_extremal_finFour :
    ∃ (S : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (hS : S.IsSymmetric),
      hS.eigenvaluesAsc finrank_euclideanSpace_fin = ![-5, 3, 3, 3] ∧
      S.trace ℝ (EuclideanSpace ℝ (Fin 4)) = (4 : ℝ) * 1 ∧
      (1 / (5 / 2 : ℝ)) * hS.interpolatedEigenvalues finrank_euclideanSpace_fin (5 / 2) =
        -(1 / 5 : ℝ) * 1 ∧
      -(((4 : ℝ) * ((5 / 2 : ℝ) - 1) + (5 / 2 : ℝ) * ((4 : ℝ) - 1) * (1 / 5 : ℝ)) /
        ((4 : ℝ) - (5 / 2 : ℝ))) * 1 =
          hS.eigenvaluesAsc finrank_euclideanSpace_fin 0 := by
  let d : Fin 4 → ℝ := ![-5, 3, 3, 3]
  have hd : Monotone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d] <;> norm_num
  let S := diagOp d
  have hS := diagOp_isSymmetric d
  have heig : hS.eigenvaluesAsc finrank_euclideanSpace_fin = d := diagOp_eigenvaluesAsc hd
  refine ⟨S, hS, heig, ?_, ?_, ?_⟩
  · rw [← hS.interpolatedEigenvalues_eq_trace finrank_euclideanSpace_fin,
      interpolatedEigenvalues_def, heig, InnerProductSpace.interpolatedEigenSum_eq_sum_of_eq,
      Fin.sum_univ_four]
    norm_num [d]
  · rw [interpolatedEigenvalues_def, heig,
      InnerProductSpace.interpolatedEigenSum_five_halves_finFour]
    norm_num [d]
  · rw [heig]
    norm_num [d]

end OperatorWitnesses

end LinearMap.IsSymmetric

