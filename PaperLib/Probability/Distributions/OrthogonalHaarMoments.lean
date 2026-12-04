module

public import PaperLib.Probability.Distributions.OrthogonalHaarMeasure

import Mathlib.MeasureTheory.Group.Integral

/-!
# Weingarten Fourth-Order Moments and Quadratic Forms on Real Orthogonal Groups

Building on `PaperLib.Probability.Distributions.OrthogonalHaarMeasure` (re-exported publicly),
this module establishes the exact fourth-order Weingarten entry moments on
`Matrix.orthogonalGroup n ℝ` for arbitrary finite index types `n` with respect to
`MeasureTheory.orthogonalHaar n`, the exact finite-dimensional mean, second moment, and
off-diagonal covariance of Haar-orthogonal quadratic forms `ProbabilityTheory.orthQuadForm`, and
low-dimensional (`N = 2`, `N = 3`) and non-zero-trace witnesses on canonical
`MeasureTheory.orthogonalHaarProbMeasure`.

## Main declarations

* `Matrix.integral_entry_pow_four_orthogonalHaar`,
  `Matrix.integral_entry_sq_mul_sq_same_row_orthogonalHaar`,
  `Matrix.integral_entry_sq_mul_sq_same_col_orthogonalHaar`,
  `Matrix.integral_entry_sq_mul_sq_ne_orthogonalHaar`,
  `Matrix.integral_entry_sq_mul_sq_orthogonalHaar`,
  `Matrix.integral_entry_four_offDiag_orthogonalHaar`: exact fourth-order Weingarten entry moments
  on `Matrix.orthogonalGroup n ℝ` for any finite index type `n`.
* `ProbabilityTheory.orthQuadForm`, `ProbabilityTheory.orthQuadForm_def`,
  `ProbabilityTheory.orthQuadForm_apply`, `ProbabilityTheory.integral_orthQuadForm_apply`,
  `ProbabilityTheory.integral_orthQuadForm_apply_of_sum_eq_zero`,
  `ProbabilityTheory.integral_orthQuadForm_sq_of_sum_eq_zero`,
  `ProbabilityTheory.integral_orthQuadForm_mul_of_ne_of_sum_eq_zero`: exact finite-dimensional
  Haar-orthogonal quadratic form mean, second moment, and off-diagonal covariance.
* `ProbabilityTheory.orthogonalHaarProbMeasure_fin_two_entry_witnesses`,
  `ProbabilityTheory.orthQuadForm_fin_two_zero_trace_witness`,
  `ProbabilityTheory.orthQuadForm_fin_two_nonzero_trace_witness`,
  `ProbabilityTheory.orthQuadForm_fin_three_cov_witness`: concrete `N = 2`, `N = 3`, and
  non-zero-trace witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

@[local fun_prop]
private lemma continuous_entry {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    Continuous (fun V : Matrix.orthogonalGroup n ℝ ↦ (V : Matrix n n ℝ) i j) :=
  continuous_subtype_val.matrix_elem i j

namespace Matrix

private lemma integral_eq_zero_of_reflect_neg {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.orthogonalGroup n ℝ) {f : Matrix.orthogonalGroup n ℝ → ℝ}
    (hf : ∀ V, f (g * V) = -f V) :
    ∫ V, f V ∂orthogonalHaar n = 0 := by
  have h := integral_mul_left_orthogonalHaar f g
  simp_rw [hf, integral_neg] at h
  linarith

private lemma exists_perm_apply_pair_eq {n : Type*} {a₁ b₁ a₂ b₂ : n}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    ∃ σ : Equiv.Perm n, σ a₁ = a₂ ∧ σ b₁ = b₂ := by
  classical
  let τ₁ : Equiv.Perm n := Equiv.swap a₁ a₂
  have hτ₁b : a₂ ≠ τ₁ b₁ := fun h ↦ h₁ (τ₁.injective ((Equiv.swap_apply_left a₁ a₂).trans h))
  refine ⟨Equiv.swap (τ₁ b₁) b₂ * τ₁, ?_, by simp⟩
  simp only [Equiv.Perm.mul_apply, τ₁, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne hτ₁b h₂

/-! ### 1. Fourth-Order Weingarten Entry Moments -/

section WeingartenFourthMoments

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma integral_entry_four_perm_orthogonalHaar
    (σ τ : Equiv.Perm n) (f : ℝ → ℝ → ℝ → ℝ → ℝ) (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        f ((V : Matrix n n ℝ) (σ i₁) (τ j₁)) ((V : Matrix n n ℝ) (σ i₂) (τ j₂))
          ((V : Matrix n n ℝ) (σ i₃) (τ j₃)) ((V : Matrix n n ℝ) (σ i₄) (τ j₄))
        ∂orthogonalHaar n =
      ∫ V : Matrix.orthogonalGroup n ℝ,
        f ((V : Matrix n n ℝ) i₁ j₁) ((V : Matrix n n ℝ) i₂ j₂)
          ((V : Matrix n n ℝ) i₃ j₃) ((V : Matrix n n ℝ) i₄ j₄) ∂orthogonalHaar n :=
  (integral_perm_left_orthogonalHaar σ
    (fun A : Matrix n n ℝ ↦ f (A i₁ (τ j₁)) (A i₂ (τ j₂)) (A i₃ (τ j₃)) (A i₄ (τ j₄)))).trans
    (integral_perm_right_orthogonalHaar τ
      (fun A : Matrix n n ℝ ↦ f (A i₁ j₁) (A i₂ j₂) (A i₃ j₃) (A i₄ j₄)))

private lemma integral_entry_sq_mul_sq_same_col_eq_same_row (r₁ r₂ c : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) r₁ c ^ 2 * (V : Matrix n n ℝ) r₂ c ^ 2 ∂orthogonalHaar n =
      ∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) c r₁ ^ 2 * (V : Matrix n n ℝ) c r₂ ^ 2 ∂orthogonalHaar n := by
  simpa using integral_transpose_orthogonalHaar (n := n)
    (fun A : Matrix n n ℝ ↦ A c r₁ ^ 2 * A c r₂ ^ 2)

private lemma givens_fourth_moment_relation {i₀ i₁ : n} (hi₀₁ : i₀ ≠ i₁) :
    (∫ V : Matrix.orthogonalGroup n ℝ, (V : Matrix n n ℝ) i₀ i₀ ^ 4 ∂orthogonalHaar n) =
      3 * ∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i₀ i₀ ^ 2 * (V : Matrix n n ℝ) i₀ i₁ ^ 2 ∂orthogonalHaar n := by
  have htrans := integral_mul_left_orthogonalHaar
    (fun V : Matrix.orthogonalGroup n ℝ ↦ (V : Matrix n n ℝ) i₀ i₀ ^ 4)
    (givensQuarterPiOrthogonal hi₀₁)
  have hexp : (fun V : Matrix.orthogonalGroup n ℝ ↦
      ((givensQuarterPiOrthogonal hi₀₁ * V : Matrix.orthogonalGroup n ℝ) :
        Matrix n n ℝ) i₀ i₀ ^ 4) =
      fun V : Matrix.orthogonalGroup n ℝ ↦
        (1 / 4 : ℝ) * (V : Matrix n n ℝ) i₀ i₀ ^ 4 -
          (V : Matrix n n ℝ) i₀ i₀ ^ 3 * (V : Matrix n n ℝ) i₁ i₀ +
          (3 / 2 : ℝ) * ((V : Matrix n n ℝ) i₀ i₀ ^ 2 * (V : Matrix n n ℝ) i₁ i₀ ^ 2) -
          (V : Matrix n n ℝ) i₀ i₀ * (V : Matrix n n ℝ) i₁ i₀ ^ 3 +
          (1 / 4 : ℝ) * (V : Matrix n n ℝ) i₁ i₀ ^ 4 := by
    ext V; rw [givensQuarterPiOrthogonal_mul_apply_fst]
    have h4 : (Real.sqrt 2 / 2) ^ 4 = (1 / 4 : ℝ) := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 2 / 2) ^ 4 = ((Real.sqrt 2 ^ 2) ^ 2) / 16 := by ring
        _ = 1 / 4 := by rw [h2]; norm_num
    calc ((Real.sqrt 2 / 2) * ((V : Matrix n n ℝ) i₀ i₀ - (V : Matrix n n ℝ) i₁ i₀)) ^ 4
        = (Real.sqrt 2 / 2) ^ 4 * ((V : Matrix n n ℝ) i₀ i₀ - (V : Matrix n n ℝ) i₁ i₀) ^ 4 := by
          ring
      _ = _ := by rw [h4]; ring
  have hint : ∀ g : Matrix.orthogonalGroup n ℝ → ℝ, Continuous g →
      Integrable g (orthogonalHaar n) :=
    fun _ hg ↦ integrable_of_continuous_orthogonalHaar hg
  rw [hexp, integral_add, integral_sub, integral_add, integral_sub] at htrans
  · have hodd1 : (∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i₀ i₀ ^ 3 * (V : Matrix n n ℝ) i₁ i₀ ∂orthogonalHaar n) = 0 :=
      integral_eq_zero_of_reflect_neg (reflectOrthogonal i₁) fun V ↦ by simp [hi₀₁]
    have hodd2 : (∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i₀ i₀ * (V : Matrix n n ℝ) i₁ i₀ ^ 3 ∂orthogonalHaar n) = 0 :=
      integral_eq_zero_of_reflect_neg (reflectOrthogonal i₀) fun V ↦ by simp [hi₀₁.symm]
    have hdiag : (∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i₁ i₀ ^ 4 ∂orthogonalHaar n) =
        ∫ V : Matrix.orthogonalGroup n ℝ, (V : Matrix n n ℝ) i₀ i₀ ^ 4 ∂orthogonalHaar n := by
      simpa using integral_entry_four_perm_orthogonalHaar (Equiv.swap i₀ i₁) 1
        (fun x _ _ _ ↦ x ^ 4) i₀ i₀ i₀ i₀ i₀ i₀ i₀ i₀
    simp only [integral_const_mul, hodd1, hodd2, hdiag,
      integral_entry_sq_mul_sq_same_col_eq_same_row i₀ i₁ i₀, sub_zero] at htrans
    linarith
  all_goals exact hint _ (by fun_prop)

private lemma integral_sum_sq_mul_sq_row (r₁ r₂ c₁ : n) :
    (∑ c : n, ∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) r₁ c₁ ^ 2 * (V : Matrix n n ℝ) r₂ c ^ 2 ∂orthogonalHaar n) =
      (Fintype.card n : ℝ)⁻¹ := by
  rw [← integral_finsetSum Finset.univ
    (f := fun c (V : Matrix.orthogonalGroup n ℝ) ↦
      (V : Matrix n n ℝ) r₁ c₁ ^ 2 * (V : Matrix n n ℝ) r₂ c ^ 2)
    fun c _ ↦ integrable_of_continuous_orthogonalHaar
      (((continuous_entry r₁ c₁).pow 2).mul ((continuous_entry r₂ c).pow 2))]
  have hrow : ∀ V : Matrix.orthogonalGroup n ℝ,
      (∑ c : n, (V : Matrix n n ℝ) r₁ c₁ ^ 2 * (V : Matrix n n ℝ) r₂ c ^ 2) =
        (V : Matrix n n ℝ) r₁ c₁ * (V : Matrix n n ℝ) r₁ c₁ := fun V ↦ by
    rw [← Finset.mul_sum, sum_sq_row_of_mem_orthogonalGroup V.2 r₂, mul_one, sq]
  simp_rw [hrow]
  simpa using integral_entry_mul_entry_orthogonalHaar r₁ r₁ c₁ c₁

private lemma base_fourth_moments_of_ne {i₀ i₁ : n} (hi₀₁ : i₀ ≠ i₁) :
    (∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i₀ i₀ ^ 2 * (V : Matrix n n ℝ) i₀ i₁ ^ 2 ∂orthogonalHaar n) =
      1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2)) := by
  have hcard : 1 < Fintype.card n := Fintype.one_lt_card_iff.2 ⟨i₀, i₁, hi₀₁⟩
  set B := ∫ V : Matrix.orthogonalGroup n ℝ,
    (V : Matrix n n ℝ) i₀ i₀ ^ 2 * (V : Matrix n n ℝ) i₀ i₁ ^ 2 ∂orthogonalHaar n
  have hsum := integral_sum_sq_mul_sq_row i₀ i₀ i₀
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum
  have hdiag : (∫ V : Matrix.orthogonalGroup n ℝ,
      (V : Matrix n n ℝ) i₀ i₀ ^ 2 * (V : Matrix n n ℝ) i₀ i₀ ^ 2 ∂orthogonalHaar n) = 3 * B := by
    have hpow : ∀ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i₀ i₀ ^ 2 * (V : Matrix n n ℝ) i₀ i₀ ^ 2 =
          (V : Matrix n n ℝ) i₀ i₀ ^ 4 := fun V ↦ by ring
    simp_rw [hpow]; exact givens_fourth_moment_relation hi₀₁
  have hoff : ∀ k ∈ Finset.univ.erase i₀,
      (∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i₀ i₀ ^ 2 * (V : Matrix n n ℝ) i₀ k ^ 2 ∂orthogonalHaar n) = B :=
    fun k hk ↦ by
      obtain ⟨τ, hτ₀, hτ₁⟩ := exists_perm_apply_pair_eq hi₀₁ (Finset.mem_erase.mp hk).1.symm
      simpa [hτ₀, hτ₁] using integral_entry_four_perm_orthogonalHaar 1 τ
        (fun x y _ _ ↦ x ^ 2 * y ^ 2) i₀ i₀ i₀ i₀ i₀ i₁ i₀ i₀
  rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one] at hsum
  have hN0 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (Fintype.card n : ℝ) + 2 ≠ 0 := by positivity
  field_simp at hsum ⊢; linarith

/-- **Fourth moment of a single entry of a Haar-orthogonal matrix**:
for any finite index type `n` and `i j : n`,
`𝔼[V i j ^ 4] = 3 / ((Fintype.card n : ℝ) * (Fintype.card n + 2))`. -/
theorem integral_entry_pow_four_orthogonalHaar (i j : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ, (V : Matrix n n ℝ) i j ^ 4 ∂orthogonalHaar n =
      3 / ((Fintype.card n : ℝ) * (Fintype.card n + 2)) := by
  have hpos : 0 < Fintype.card n := Fintype.card_pos_iff.2 ⟨i⟩
  rcases Nat.lt_or_eq_of_le hpos with h2 | h1
  · obtain ⟨i₀, i₁, hi₀₁⟩ := Fintype.one_lt_card_iff.mp h2
    have hperm := integral_entry_four_perm_orthogonalHaar (Equiv.swap i₀ i)
      (Equiv.swap i₀ j) (fun x _ _ _ ↦ x ^ 4) i₀ i₀ i₀ i₀ i₀ i₀ i₀ i₀
    simp only [Equiv.swap_apply_left] at hperm
    rw [hperm, givens_fourth_moment_relation hi₀₁, base_fourth_moments_of_ne hi₀₁]; ring
  · obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp h1.symm
    have hcard : (Fintype.card n : ℝ) = 1 := by simp [← h1]
    have h1V : ∀ V : Matrix.orthogonalGroup n ℝ, (V : Matrix n n ℝ) i j ^ 4 = (1 : ℝ) := fun V ↦ by
      have hsq : (V : Matrix n n ℝ) i j ^ 2 = 1 := by
        have hs := sum_sq_row_of_mem_orthogonalGroup V.2 i
        rwa [Fintype.sum_eq_single j fun k hkj ↦ absurd ((ha k).trans (ha j).symm) hkj] at hs
      nlinarith
    simp_rw [h1V, integral_const, probReal_univ, one_smul, hcard]; norm_num

/-- **Fourth moment of two distinct entries in the same row** (`j ≠ k`):
`𝔼[V i j ^ 2 * V i k ^ 2] = 1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2))`. -/
theorem integral_entry_sq_mul_sq_same_row_orthogonalHaar (i : n) {j k : n} (hjk : j ≠ k) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i j ^ 2 * (V : Matrix n n ℝ) i k ^ 2 ∂orthogonalHaar n =
      1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2)) := by
  have hperm := integral_entry_four_perm_orthogonalHaar (Equiv.swap j i) 1
    (fun x y _ _ ↦ x ^ 2 * y ^ 2) j j j j j k j j
  simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at hperm
  exact hperm.trans (base_fourth_moments_of_ne hjk)

/-- **Fourth moment of two distinct entries in the same column** (`i ≠ m`):
`𝔼[V i j ^ 2 * V m j ^ 2] = 1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2))`. -/
theorem integral_entry_sq_mul_sq_same_col_orthogonalHaar {i m : n} (him : i ≠ m) (j : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i j ^ 2 * (V : Matrix n n ℝ) m j ^ 2 ∂orthogonalHaar n =
      1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2)) :=
  (integral_entry_sq_mul_sq_same_col_eq_same_row i m j).trans
    (integral_entry_sq_mul_sq_same_row_orthogonalHaar j him)

/-- **Fourth moment of two entries in distinct rows and distinct columns** (`i ≠ m`, `j ≠ k`):
`𝔼[V i j ^ 2 * V m k ^ 2] =
  (Fintype.card n + 1 : ℝ) / ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1))`.
-/
theorem integral_entry_sq_mul_sq_ne_orthogonalHaar {i m j k : n} (him : i ≠ m) (hjk : j ≠ k) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i j ^ 2 * (V : Matrix n n ℝ) m k ^ 2 ∂orthogonalHaar n =
      ((Fintype.card n : ℝ) + 1) /
        ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1)) := by
  have hcard : 1 < Fintype.card n := Fintype.one_lt_card_iff.2 ⟨i, m, him⟩
  set C := ∫ V : Matrix.orthogonalGroup n ℝ,
    (V : Matrix n n ℝ) i j ^ 2 * (V : Matrix n n ℝ) m k ^ 2 ∂orthogonalHaar n
  have hsum := integral_sum_sq_mul_sq_row i m j
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hsum
  have hoff : ∀ c ∈ Finset.univ.erase j,
      (∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i j ^ 2 * (V : Matrix n n ℝ) m c ^ 2 ∂orthogonalHaar n) = C :=
    fun c hc ↦ by
      obtain ⟨τc, hτc₀, hτc₁⟩ := exists_perm_apply_pair_eq hjk (Finset.mem_erase.mp hc).1.symm
      simpa [hτc₀, hτc₁] using integral_entry_four_perm_orthogonalHaar 1 τc
        (fun x _ y _ ↦ x ^ 2 * y ^ 2) i i m m j j k j
  rw [integral_entry_sq_mul_sq_same_col_orthogonalHaar him j, Finset.sum_congr rfl hoff,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at hsum
  have hN0 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (Fintype.card n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  have hN2 : (Fintype.card n : ℝ) + 2 ≠ 0 := by positivity
  field_simp at hsum ⊢; linarith

/-- **Combined 4-branch Weingarten fourth-moment theorem** for `𝔼[V i j ^ 2 * V m k ^ 2]` on any
finite index type `n`. -/
theorem integral_entry_sq_mul_sq_orthogonalHaar (i m j k : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i j ^ 2 * (V : Matrix n n ℝ) m k ^ 2 ∂orthogonalHaar n =
      if i = m then
        if j = k then 3 / ((Fintype.card n : ℝ) * (Fintype.card n + 2))
        else 1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2))
      else
        if j = k then 1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2))
        else ((Fintype.card n : ℝ) + 1) /
          ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1)) := by
  by_cases him : i = m <;> by_cases hjk : j = k
  · subst him hjk; simp only [↓reduceIte]
    have hsq : ∀ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i j ^ 2 * (V : Matrix n n ℝ) i j ^ 2 = (V : Matrix n n ℝ) i j ^ 4 :=
      fun V ↦ by ring
    simp_rw [hsq]; exact integral_entry_pow_four_orthogonalHaar i j
  · subst him; simp only [↓reduceIte, hjk]
    exact integral_entry_sq_mul_sq_same_row_orthogonalHaar i hjk
  · subst hjk; simp only [him, ↓reduceIte]
    exact integral_entry_sq_mul_sq_same_col_orthogonalHaar him j
  · simp only [him, hjk, ↓reduceIte]
    exact integral_entry_sq_mul_sq_ne_orthogonalHaar him hjk

/-- **Four-entry off-diagonal Weingarten identity** (`i ≠ m`, `j ≠ k`):
`𝔼[V i j * V m j * V i k * V m k] =
  -1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1))`. -/
theorem integral_entry_four_offDiag_orthogonalHaar {i m j k : n} (him : i ≠ m) (hjk : j ≠ k) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) m j *
          (V : Matrix n n ℝ) i k * (V : Matrix n n ℝ) m k ∂orthogonalHaar n =
      -1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1)) := by
  have hcard : 1 < Fintype.card n := Fintype.one_lt_card_iff.2 ⟨i, m, him⟩
  set D := ∫ V : Matrix.orthogonalGroup n ℝ,
    (V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) m j *
      (V : Matrix n n ℝ) i k * (V : Matrix n n ℝ) m k ∂orthogonalHaar n
  have hexp : ∀ V : Matrix.orthogonalGroup n ℝ,
      (0 : ℝ) = ∑ c : n, ((V : Matrix n n ℝ) i c ^ 2 * (V : Matrix n n ℝ) m c ^ 2 +
        ∑ d ∈ Finset.univ.erase c,
          (V : Matrix n n ℝ) i c * (V : Matrix n n ℝ) m c *
            (V : Matrix n n ℝ) i d * (V : Matrix n n ℝ) m d) := fun V ↦ by
    have h0 : (∑ c : n, (V : Matrix n n ℝ) i c * (V : Matrix n n ℝ) m c) ^ 2 = 0 := by
      rw [sum_mul_row_of_mem_orthogonalGroup V.2 i m, ite_eq_right_iff.mpr fun h ↦ absurd h him,
        sq, zero_mul]
    rw [← h0, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
    congr 1; · ring
    · exact Finset.sum_congr rfl fun d _ ↦ by ring
  have hzero : (0 : ℝ) = ∑ c : n, ∫ V : Matrix.orthogonalGroup n ℝ,
      ((V : Matrix n n ℝ) i c ^ 2 * (V : Matrix n n ℝ) m c ^ 2 +
        ∑ d ∈ Finset.univ.erase c,
          (V : Matrix n n ℝ) i c * (V : Matrix n n ℝ) m c *
            (V : Matrix n n ℝ) i d * (V : Matrix n n ℝ) m d) ∂orthogonalHaar n := by
    rw [← integral_finsetSum _ fun c _ ↦ integrable_of_continuous_orthogonalHaar (by fun_prop)]
    simp_rw [← hexp, integral_zero]
  have hterm : ∀ c : n,
      (∫ V : Matrix.orthogonalGroup n ℝ,
        ((V : Matrix n n ℝ) i c ^ 2 * (V : Matrix n n ℝ) m c ^ 2 +
          ∑ d ∈ Finset.univ.erase c,
            (V : Matrix n n ℝ) i c * (V : Matrix n n ℝ) m c *
              (V : Matrix n n ℝ) i d * (V : Matrix n n ℝ) m d) ∂orthogonalHaar n) =
        1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2)) +
          ((Fintype.card n : ℝ) - 1) * D := fun c ↦ by
    rw [integral_add (integrable_of_continuous_orthogonalHaar (by fun_prop))
      (integrable_of_continuous_orthogonalHaar (by fun_prop)),
      integral_finsetSum _ fun d _ ↦ integrable_of_continuous_orthogonalHaar (by fun_prop),
      integral_entry_sq_mul_sq_same_col_orthogonalHaar him c]
    have hoff : ∀ d ∈ Finset.univ.erase c,
        (∫ V : Matrix.orthogonalGroup n ℝ,
          (V : Matrix n n ℝ) i c * (V : Matrix n n ℝ) m c *
            (V : Matrix n n ℝ) i d * (V : Matrix n n ℝ) m d ∂orthogonalHaar n) = D := fun d hd ↦ by
      obtain ⟨τd, hτd₀, hτd₁⟩ := exists_perm_apply_pair_eq hjk (Finset.mem_erase.mp hd).1.symm
      simpa [hτd₀, hτd₁] using integral_entry_four_perm_orthogonalHaar 1 τd
        (fun a b x y ↦ a * b * x * y) i m i m j j k k
    rw [Finset.sum_congr rfl hoff, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hzero
  have hN0 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (Fintype.card n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  have hN2 : (Fintype.card n : ℝ) + 2 ≠ 0 := by positivity
  field_simp at hzero ⊢; linarith

end WeingartenFourthMoments

end Matrix

/-! ### 2. Exact Finite-Dimensional Haar-Orthogonal Quadratic Form Moments -/

namespace ProbabilityTheory

open Matrix

section OrthogonalQuadraticForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Random quadratic-form action `V *ᵥ (fun j ↦ d j * (Vᵀ *ᵥ e) j) = (V · diag(d) · Vᵀ) e`
for an orthogonal matrix `V : Matrix.orthogonalGroup n ℝ`. -/
def orthQuadForm (V : Matrix.orthogonalGroup n ℝ) (d e : n → ℝ) : n → ℝ :=
  (V : Matrix n n ℝ) *ᵥ (fun j ↦ d j * ((V : Matrix n n ℝ)ᵀ *ᵥ e) j)

/-- Definitional unfolding of `ProbabilityTheory.orthQuadForm`. -/
theorem orthQuadForm_def (V : Matrix.orthogonalGroup n ℝ) (d e : n → ℝ) :
    orthQuadForm V d e =
      (V : Matrix n n ℝ) *ᵥ (fun j ↦ d j * ((V : Matrix n n ℝ)ᵀ *ᵥ e) j) := by rfl

/-- Coordinatewise bilinear expansion of `ProbabilityTheory.orthQuadForm V d e i`. -/
@[simp, grind =] theorem orthQuadForm_apply (V : Matrix.orthogonalGroup n ℝ)
    (d e : n → ℝ) (i : n) :
    orthQuadForm V d e i =
      ∑ j : n, ∑ a : n,
        d j * e a * ((V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) a j) := by
  simp only [orthQuadForm_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring

private def quadMode (V : Matrix.orthogonalGroup n ℝ) (d : n → ℝ) (i a : n) : ℝ :=
  ∑ j : n, d j * ((V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) a j)

@[local fun_prop]
private lemma continuous_quadMode (d : n → ℝ) (i a : n) :
    Continuous (fun V : Matrix.orthogonalGroup n ℝ ↦ quadMode V d i a) := by
  simp only [quadMode]; fun_prop

private lemma orthQuadForm_eq_sum_quadMode (V : Matrix.orthogonalGroup n ℝ)
    (d e : n → ℝ) (i : n) :
    orthQuadForm V d e i = ∑ a : n, e a * quadMode V d i a := by
  rw [orthQuadForm_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [quadMode, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_finset_double_sum_const_mul (f₁ f₂ : n → ℝ)
    (g : n → n → Matrix.orthogonalGroup n ℝ → ℝ) (hg : ∀ x y, Continuous (g x y)) :
    (∫ V : Matrix.orthogonalGroup n ℝ,
        ∑ x : n, ∑ y : n, f₁ x * f₂ y * g x y V ∂orthogonalHaar n) =
      ∑ x : n, ∑ y : n, f₁ x * f₂ y *
        ∫ V : Matrix.orthogonalGroup n ℝ, g x y V ∂orthogonalHaar n := by
  rw [integral_finsetSum _ fun _ _ ↦ integrable_of_continuous_orthogonalHaar (by fun_prop)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ integrable_of_continuous_orthogonalHaar (by fun_prop)]
  exact Finset.sum_congr rfl fun y _ ↦ integral_const_mul _ _

/-- **First moment of `orthQuadForm`**:
`𝔼[orthQuadForm V d e i] = ((∑ j, d j) / Fintype.card n) * e i`. -/
theorem integral_orthQuadForm_apply (d e : n → ℝ) (i : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ, orthQuadForm V d e i ∂orthogonalHaar n =
      ((∑ j : n, d j) / (Fintype.card n : ℝ)) * e i := by
  simp_rw [orthQuadForm_apply]
  rw [integral_finset_double_sum_const_mul d e
    (fun j a V ↦ (V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) a j) (fun _ _ ↦ by fun_prop)]
  have hinner : ∀ j : n, (∑ a : n, d j * e a *
      ∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) a j ∂orthogonalHaar n) =
      d j * e i * (Fintype.card n : ℝ)⁻¹ := fun j ↦ by
    have hterm : ∀ a : n, d j * e a *
        (∫ V : Matrix.orthogonalGroup n ℝ,
          (V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) a j ∂orthogonalHaar n) =
        if i = a then d j * e a * (Fintype.card n : ℝ)⁻¹ else 0 := fun a ↦ by
      rw [integral_entry_mul_entry_orthogonalHaar i a j j]
      by_cases hia : i = a <;> simp [hia, mul_assoc]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner, ← Finset.sum_mul]; ring

/-- When `∑ j, d j = 0`, `orthQuadForm V d e i` has mean zero under `orthogonalHaar n`. -/
theorem integral_orthQuadForm_apply_of_sum_eq_zero
    (d e : n → ℝ) (hd : ∑ j : n, d j = 0) (i : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ, orthQuadForm V d e i ∂orthogonalHaar n = 0 := by
  rw [integral_orthQuadForm_apply, hd, zero_div, zero_mul]

private lemma sum_double_d_ite (d : n → ℝ) (hd : ∑ k : n, d k = 0) (α β : ℝ) :
    (∑ j : n, ∑ k : n, d j * d k * (if j = k then α else β)) =
      (α - β) * ∑ j : n, d j ^ 2 := by
  have hj : ∀ j : n, (∑ k : n, d j * d k * (if j = k then α else β)) =
      (α - β) * d j ^ 2 := fun j ↦ by
    have hrew : ∀ k : n, d j * d k * (if j = k then α else β) =
        d j * (d k * (if j = k then α else β)) := fun k ↦ by ring
    simp_rw [hrew, ← Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hrem : ∑ k ∈ Finset.univ.erase j, d k * (if j = k then α else β) =
        (∑ k ∈ Finset.univ.erase j, d k) * β := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1.symm]
    have hsum_erase : ∑ k ∈ Finset.univ.erase j, d k = -d j := by
      have h := Finset.add_sum_erase Finset.univ d (Finset.mem_univ j); linarith
    rw [hrem, hsum_erase]; ring
  simp_rw [hj, ← Finset.mul_sum]

private lemma integral_entry_four_two_rows {r₁ r₂ : n} (hr : r₁ ≠ r₂) (j k : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) r₁ j * (V : Matrix n n ℝ) r₂ j *
          (V : Matrix n n ℝ) r₁ k * (V : Matrix n n ℝ) r₂ k ∂orthogonalHaar n =
      if j = k then 1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2))
      else -1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1)) := by
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have hrew : ∀ V : Matrix.orthogonalGroup n ℝ,
        (V : Matrix n n ℝ) r₁ j * (V : Matrix n n ℝ) r₂ j *
          (V : Matrix n n ℝ) r₁ j * (V : Matrix n n ℝ) r₂ j =
          (V : Matrix n n ℝ) r₁ j ^ 2 * (V : Matrix n n ℝ) r₂ j ^ 2 := fun V ↦ by ring
    simp_rw [hrew]; exact integral_entry_sq_mul_sq_same_col_orthogonalHaar hr j
  · simp only [hjk, ↓reduceIte]; exact integral_entry_four_offDiag_orthogonalHaar hr hjk

private lemma integral_quadMode_mul_eq_zero_of_ne (d : n → ℝ) {i m a b : n}
    (h : (i = m ∧ a ≠ b) ∨ (i ≠ m ∧ ¬(a = i ∧ b = m) ∧ ¬(a = m ∧ b = i))) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        quadMode V d i a * quadMode V d m b ∂orthogonalHaar n = 0 := by
  have hrefl : ∀ (r : n), (∀ V : Matrix.orthogonalGroup n ℝ,
      quadMode (reflectOrthogonal r * V) d i a * quadMode (reflectOrthogonal r * V) d m b =
        -(quadMode V d i a * quadMode V d m b)) →
      ∫ V : Matrix.orthogonalGroup n ℝ,
        quadMode V d i a * quadMode V d m b ∂orthogonalHaar n = 0 := fun r hf ↦ by
    have hinv := integral_mul_left_orthogonalHaar
      (fun V ↦ quadMode V d i a * quadMode V d m b) (reflectOrthogonal r)
    simp_rw [hf, integral_neg] at hinv; linarith
  rcases h with ⟨rfl, hab⟩ | ⟨him, h1, h2⟩
  · refine hrefl a fun V ↦ ?_
    by_cases hai : i = a
    · subst hai; simp [quadMode, Ne.symm hab, Finset.sum_neg_distrib, mul_neg, neg_mul]
    · simp [quadMode, hai, Ne.symm hab, Finset.sum_neg_distrib, mul_neg, neg_mul]
  · by_cases hai : a = i
    · have hbm : b ≠ m := fun hb ↦ h1 ⟨hai, hb⟩
      exact hrefl m fun V ↦ by
        simp [quadMode, hai, him, hbm, Finset.sum_neg_distrib, mul_neg, neg_mul]
    · by_cases hbi : b = i
      · have ham : a ≠ m := fun ha ↦ h2 ⟨ha, hbi⟩
        exact hrefl m fun V ↦ by
          simp [quadMode, him, ham, hbi, Finset.sum_neg_distrib, mul_neg, neg_mul]
      · exact hrefl i fun V ↦ by
          simp [quadMode, hai, him.symm, hbi, Finset.sum_neg_distrib, mul_neg, neg_mul]

private lemma integral_quadMode_mul_expand (d : n → ℝ) (i m a b : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ, quadMode V d i a * quadMode V d m b ∂orthogonalHaar n =
      ∑ j : n, ∑ k : n, d j * d k *
        ∫ V : Matrix.orthogonalGroup n ℝ,
          (V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) a j *
            (V : Matrix n n ℝ) m k * (V : Matrix n n ℝ) b k ∂orthogonalHaar n := by
  have hexp : ∀ V : Matrix.orthogonalGroup n ℝ,
      quadMode V d i a * quadMode V d m b =
        ∑ j : n, ∑ k : n, d j * d k *
          ((V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) a j *
            (V : Matrix n n ℝ) m k * (V : Matrix n n ℝ) b k) := fun V ↦ by
    simp only [quadMode, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  exact integral_finset_double_sum_const_mul d d
    (fun j k V ↦ (V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) a j *
      (V : Matrix n n ℝ) m k * (V : Matrix n n ℝ) b k)
    (fun _ _ ↦ by fun_prop)

private lemma integral_orthQuadForm_prod_eq_sum_quadMode (d e : n → ℝ) (i m : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        orthQuadForm V d e i * orthQuadForm V d e m ∂orthogonalHaar n =
      ∑ a : n, ∑ b : n, e a * e b *
        ∫ V : Matrix.orthogonalGroup n ℝ,
          quadMode V d i a * quadMode V d m b ∂orthogonalHaar n := by
  have hexp : ∀ V : Matrix.orthogonalGroup n ℝ,
      orthQuadForm V d e i * orthQuadForm V d e m =
        ∑ a : n, ∑ b : n, e a * e b * (quadMode V d i a * quadMode V d m b) := fun V ↦ by
    simp only [orthQuadForm_eq_sum_quadMode, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hexp]
  exact integral_finset_double_sum_const_mul e e (fun a b V ↦ quadMode V d i a * quadMode V d m b)
    (fun _ _ ↦ by fun_prop)

private lemma integral_quadMode_sq_of_sum_eq_zero (hcard : 2 ≤ Fintype.card n)
    (d : n → ℝ) (hd : ∑ j : n, d j = 0) (i a : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ, quadMode V d i a * quadMode V d i a ∂orthogonalHaar n =
      (if a = i then 2 / ((Fintype.card n : ℝ) * (Fintype.card n + 2))
        else (Fintype.card n : ℝ) /
          ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1))) *
        ∑ j : n, d j ^ 2 := by
  have hN1 : (Fintype.card n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  have hN0 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (Fintype.card n : ℝ) + 2 ≠ 0 := by positivity
  rw [integral_quadMode_mul_expand]
  by_cases hai : a = i
  · subst hai
    have hrew : ∀ j k (V : Matrix.orthogonalGroup n ℝ),
        (V : Matrix n n ℝ) a j * (V : Matrix n n ℝ) a j *
          (V : Matrix n n ℝ) a k * (V : Matrix n n ℝ) a k =
          (V : Matrix n n ℝ) a j ^ 2 * (V : Matrix n n ℝ) a k ^ 2 := fun _ _ _ ↦ by ring
    simp_rw [hrew, integral_entry_sq_mul_sq_orthogonalHaar a a]
    simp only [↓reduceIte]
    rw [sum_double_d_ite d hd (3 / ((Fintype.card n : ℝ) * (Fintype.card n + 2)))
      (1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2)))]; ring
  · simp_rw [integral_entry_four_two_rows (Ne.symm hai),
      sum_double_d_ite d hd (1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2)))
        (-1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1)))]
    simp only [hai, ↓reduceIte]; field_simp; ring

private lemma integral_quadMode_mul_diag_of_sum_eq_zero (hcard : 2 ≤ Fintype.card n)
    (d : n → ℝ) (hd : ∑ j : n, d j = 0) {i m : n} (him : i ≠ m) :
    ∫ V : Matrix.orthogonalGroup n ℝ, quadMode V d i i * quadMode V d m m ∂orthogonalHaar n =
      (-2 / ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1))) *
        ∑ j : n, d j ^ 2 := by
  have hN1 : (Fintype.card n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  have hN0 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (Fintype.card n : ℝ) + 2 ≠ 0 := by positivity
  rw [integral_quadMode_mul_expand]
  have hrew : ∀ j k (V : Matrix.orthogonalGroup n ℝ),
      (V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) i j *
        (V : Matrix n n ℝ) m k * (V : Matrix n n ℝ) m k =
        (V : Matrix n n ℝ) i j ^ 2 * (V : Matrix n n ℝ) m k ^ 2 := fun _ _ _ ↦ by ring
  simp_rw [hrew, integral_entry_sq_mul_sq_orthogonalHaar i m, him]
  simp only [↓reduceIte]
  rw [sum_double_d_ite d hd (1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2)))
    (((Fintype.card n : ℝ) + 1) /
      ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1)))]
  field_simp; ring

private lemma integral_quadMode_mul_swap_of_sum_eq_zero (hcard : 2 ≤ Fintype.card n)
    (d : n → ℝ) (hd : ∑ j : n, d j = 0) {i m : n} (him : i ≠ m) :
    ∫ V : Matrix.orthogonalGroup n ℝ, quadMode V d i m * quadMode V d m i ∂orthogonalHaar n =
      ((Fintype.card n : ℝ) /
        ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1))) *
        ∑ j : n, d j ^ 2 := by
  have hN1 : (Fintype.card n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  have hN0 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (Fintype.card n : ℝ) + 2 ≠ 0 := by positivity
  rw [integral_quadMode_mul_expand]
  have hrew : ∀ j k (V : Matrix.orthogonalGroup n ℝ),
      (V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) m j *
        (V : Matrix n n ℝ) m k * (V : Matrix n n ℝ) i k =
        (V : Matrix n n ℝ) i j * (V : Matrix n n ℝ) m j *
          (V : Matrix n n ℝ) i k * (V : Matrix n n ℝ) m k := fun _ _ _ ↦ by ring
  simp_rw [hrew, integral_entry_four_two_rows him,
    sum_double_d_ite d hd (1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2)))
      (-1 / ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1)))]
  field_simp; ring

/-- **Second moment of `orthQuadForm` under zero-trace (`∑ j, d j = 0`)**:
for `2 ≤ Fintype.card n` and `∑ j, d j = 0`, writing `N = (Fintype.card n : ℝ)`,
`𝔼[(orthQuadForm V d e i) ^ 2] =
  ((N - 2) / ((N + 2) * (N - 1))) * e i ^ 2 * ((∑ j, d j ^ 2) / N) +
  (N ^ 2 / ((N + 2) * (N - 1))) * ((∑ j, d j ^ 2) / N) * ((∑ k, e k ^ 2) / N)`. -/
theorem integral_orthQuadForm_sq_of_sum_eq_zero (hcard : 2 ≤ Fintype.card n)
    (d e : n → ℝ) (hd : ∑ j : n, d j = 0) (i : n) :
    ∫ V : Matrix.orthogonalGroup n ℝ, (orthQuadForm V d e i) ^ 2 ∂orthogonalHaar n =
      (((Fintype.card n : ℝ) - 2) / ((Fintype.card n + 2) * (Fintype.card n - 1))) *
          e i ^ 2 * ((∑ j : n, d j ^ 2) / Fintype.card n) +
        ((Fintype.card n : ℝ) ^ 2 / ((Fintype.card n + 2) * (Fintype.card n - 1))) *
          ((∑ j : n, d j ^ 2) / Fintype.card n) * ((∑ k : n, e k ^ 2) / Fintype.card n) := by
  have hsq : ∀ V : Matrix.orthogonalGroup n ℝ,
      (orthQuadForm V d e i) ^ 2 = orthQuadForm V d e i * orthQuadForm V d e i := fun V ↦ sq _
  simp_rw [hsq, integral_orthQuadForm_prod_eq_sum_quadMode]
  have hN1 : (Fintype.card n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  have hN0 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (Fintype.card n : ℝ) + 2 ≠ 0 := by positivity
  have hcollapse : ∀ a : n,
      (∑ b : n, e a * e b * ∫ V : Matrix.orthogonalGroup n ℝ,
        quadMode V d i a * quadMode V d i b ∂orthogonalHaar n) =
      e a ^ 2 * ((if a = i then 2 / ((Fintype.card n : ℝ) * (Fintype.card n + 2))
        else (Fintype.card n : ℝ) /
          ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1))) *
        ∑ j : n, d j ^ 2) := fun a ↦ by
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by
      rw [integral_quadMode_mul_eq_zero_of_ne d (Or.inl ⟨rfl, hba.symm⟩), mul_zero])
      (fun ha ↦ absurd (Finset.mem_univ a) ha),
      integral_quadMode_sq_of_sum_eq_zero hcard d hd]; ring
  simp_rw [hcollapse]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrem : (∑ a ∈ Finset.univ.erase i, e a ^ 2 *
      ((if a = i then 2 / ((Fintype.card n : ℝ) * (Fintype.card n + 2))
        else (Fintype.card n : ℝ) /
          ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1))) *
        ∑ j : n, d j ^ 2)) =
      ((∑ k : n, e k ^ 2) - e i ^ 2) *
        (((Fintype.card n : ℝ) /
          ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1))) *
          ∑ j : n, d j ^ 2) := by
    have hcongr : ∀ a ∈ Finset.univ.erase i, e a ^ 2 *
        ((if a = i then 2 / ((Fintype.card n : ℝ) * (Fintype.card n + 2))
          else (Fintype.card n : ℝ) /
            ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1))) *
          ∑ j : n, d j ^ 2) =
        e a ^ 2 * (((Fintype.card n : ℝ) /
          ((Fintype.card n : ℝ) * (Fintype.card n + 2) * (Fintype.card n - 1))) *
          ∑ j : n, d j ^ 2) := fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
    have he_erase : ∑ a ∈ Finset.univ.erase i, e a ^ 2 = (∑ k : n, e k ^ 2) - e i ^ 2 := by
      have h := Finset.add_sum_erase Finset.univ (fun k ↦ e k ^ 2) (Finset.mem_univ i); linarith
    rw [he_erase]
  rw [hrem]; field_simp; ring

/-- **Off-diagonal covariance of `orthQuadForm` under zero-trace (`∑ j, d j = 0`)**:
for `i ≠ m` (`2 ≤ Fintype.card n`) and `∑ j, d j = 0`, writing `N = (Fintype.card n : ℝ)`,
`𝔼[orthQuadForm V d e i * orthQuadForm V d e m] =
  ((N - 2) / ((N + 2) * (N - 1))) * (e i * e m) * ((∑ j, d j ^ 2) / N)`. -/
theorem integral_orthQuadForm_mul_of_ne_of_sum_eq_zero
    (d e : n → ℝ) (hd : ∑ j : n, d j = 0) {i m : n} (him : i ≠ m) :
    ∫ V : Matrix.orthogonalGroup n ℝ,
        orthQuadForm V d e i * orthQuadForm V d e m ∂orthogonalHaar n =
      (((Fintype.card n : ℝ) - 2) / ((Fintype.card n + 2) * (Fintype.card n - 1))) *
        (e i * e m) * ((∑ j : n, d j ^ 2) / Fintype.card n) := by
  have hcard : 2 ≤ Fintype.card n := Fintype.one_lt_card_iff.2 ⟨i, m, him⟩
  simp_rw [integral_orthQuadForm_prod_eq_sum_quadMode]
  have hN1 : (Fintype.card n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  have hN0 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (Fintype.card n : ℝ) + 2 ≠ 0 := by positivity
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨him.symm, Finset.mem_univ m⟩)]
  have hzero_rem : ∑ a ∈ (Finset.univ.erase i).erase m, ∑ b : n, e a * e b *
      ∫ V : Matrix.orthogonalGroup n ℝ,
        quadMode V d i a * quadMode V d m b ∂orthogonalHaar n = 0 :=
    Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [integral_quadMode_mul_eq_zero_of_ne d (Or.inr ⟨him,
        fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 h.1,
        fun h ↦ (Finset.mem_erase.mp ha).1 h.1⟩), mul_zero]
  rw [hzero_rem, add_zero,
    Finset.sum_eq_single m (fun b _ hbm ↦ by
      rw [integral_quadMode_mul_eq_zero_of_ne d
        (Or.inr ⟨him, fun h ↦ hbm h.2, fun h ↦ him h.1⟩), mul_zero])
      (fun hm ↦ absurd (Finset.mem_univ m) hm),
    Finset.sum_eq_single i (fun b _ hbi ↦ by
      rw [integral_quadMode_mul_eq_zero_of_ne d
        (Or.inr ⟨him, fun h ↦ him.symm h.1, fun h ↦ hbi h.2⟩), mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    integral_quadMode_mul_diag_of_sum_eq_zero hcard d hd him,
    integral_quadMode_mul_swap_of_sum_eq_zero hcard d hd him]
  field_simp; ring

end OrthogonalQuadraticForm

/-! ### 3. Low-Dimensional (`N = 2`, `N = 3`) and Non-Zero-Trace Witnesses -/

section Witnesses

/-- Concrete `N = 2` Haar-orthogonal entry moment witnesses on `orthogonalHaarProbMeasure 2`. -/
theorem orthogonalHaarProbMeasure_fin_two_entry_witnesses :
    (∫ V : Matrix.orthogonalGroup (Fin 2) ℝ,
        (V : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∂orthogonalHaarProbMeasure 2 = 0) ∧
    (∫ V : Matrix.orthogonalGroup (Fin 2) ℝ,
        (V : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 ∂orthogonalHaarProbMeasure 2 = 1 / 2) ∧
    (∫ V : Matrix.orthogonalGroup (Fin 2) ℝ,
        (V : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 4 ∂orthogonalHaarProbMeasure 2 = 3 / 8) ∧
    (∫ V : Matrix.orthogonalGroup (Fin 2) ℝ,
        (V : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 * (V : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2
        ∂orthogonalHaarProbMeasure 2 = 1 / 8) ∧
    (∫ V : Matrix.orthogonalGroup (Fin 2) ℝ,
        (V : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 * (V : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2
        ∂orthogonalHaarProbMeasure 2 = 3 / 8) ∧
    (∫ V : Matrix.orthogonalGroup (Fin 2) ℝ,
        (V : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (V : Matrix (Fin 2) (Fin 2) ℝ) 1 0 *
          (V : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (V : Matrix (Fin 2) (Fin 2) ℝ) 1 1
        ∂orthogonalHaarProbMeasure 2 = -1 / 8) := by
  simp only [← orthogonalHaar_fin]
  refine ⟨integral_entry_orthogonalHaar 0 0, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [sq] using integral_entry_mul_entry_orthogonalHaar (n := Fin 2) 0 0 0 0
  · rw [integral_entry_pow_four_orthogonalHaar, Fintype.card_fin]; norm_num
  · rw [integral_entry_sq_mul_sq_same_row_orthogonalHaar 0 (by decide), Fintype.card_fin]; norm_num
  · rw [integral_entry_sq_mul_sq_ne_orthogonalHaar (n := Fin 2) (by decide) (by decide),
      Fintype.card_fin]; norm_num
  · rw [integral_entry_four_offDiag_orthogonalHaar (n := Fin 2) (by decide) (by decide),
      Fintype.card_fin]; norm_num

/-- Concrete `N = 2` zero-trace quadratic form witness on `orthogonalHaarProbMeasure 2`: for
`d = ![1, -1]` (`∑ d = 0`) and `e = ![3, 4]`, the mean is `0`, the second moment of coordinate `0`
is `25 / 2`, and the off-diagonal covariance between coordinates `0` and `1` vanishes (`0`). -/
theorem orthQuadForm_fin_two_zero_trace_witness :
    let d : Fin 2 → ℝ := ![1, -1]
    let e : Fin 2 → ℝ := ![3, 4]
    (∫ V : Matrix.orthogonalGroup (Fin 2) ℝ,
        orthQuadForm V d e 0 ∂orthogonalHaarProbMeasure 2 = 0) ∧
    (∫ V : Matrix.orthogonalGroup (Fin 2) ℝ,
        (orthQuadForm V d e 0) ^ 2 ∂orthogonalHaarProbMeasure 2 = 25 / 2) ∧
    (∫ V : Matrix.orthogonalGroup (Fin 2) ℝ,
        orthQuadForm V d e 0 * orthQuadForm V d e 1 ∂orthogonalHaarProbMeasure 2 = 0) := by
  intro d e
  simp only [← orthogonalHaar_fin]
  have hd : ∑ j : Fin 2, d j = 0 := by simp [d, Fin.sum_univ_two]
  have hd2 : ∑ j : Fin 2, d j ^ 2 = 2 := by simp [d, Fin.sum_univ_two]; norm_num
  have he2 : ∑ k : Fin 2, e k ^ 2 = 25 := by simp [e, Fin.sum_univ_two]; norm_num
  refine ⟨integral_orthQuadForm_apply_of_sum_eq_zero d e hd 0, ?_, ?_⟩
  · rw [integral_orthQuadForm_sq_of_sum_eq_zero (by simp) d e hd 0, Fintype.card_fin, hd2, he2]
    simp only [e, Matrix.cons_val_zero]; norm_num
  · rw [integral_orthQuadForm_mul_of_ne_of_sum_eq_zero d e hd (by decide : (0 : Fin 2) ≠ 1),
      Fintype.card_fin]
    norm_num

/-- Non-zero-trace mean witness (`N = 2`) on `orthogonalHaarProbMeasure 2`: for `d = ![3, 1]`
(`∑ d = 4 ≠ 0`) and `e = ![3, 4]`, `𝔼[orthQuadForm V d e 0] = 6` and
`𝔼[orthQuadForm V d e 1] = 8`. -/
theorem orthQuadForm_fin_two_nonzero_trace_witness :
    let d : Fin 2 → ℝ := ![3, 1]
    let e : Fin 2 → ℝ := ![3, 4]
    (∫ V : Matrix.orthogonalGroup (Fin 2) ℝ,
        orthQuadForm V d e 0 ∂orthogonalHaarProbMeasure 2 = 6) ∧
    (∫ V : Matrix.orthogonalGroup (Fin 2) ℝ,
        orthQuadForm V d e 1 ∂orthogonalHaarProbMeasure 2 = 8) := by
  intro d e
  simp only [← orthogonalHaar_fin]
  have hd : ∑ j : Fin 2, d j = 4 := by simp [d, Fin.sum_univ_two]; norm_num
  constructor
  · rw [integral_orthQuadForm_apply, Fintype.card_fin, hd]
    simp only [e, Matrix.cons_val_zero]; norm_num
  · rw [integral_orthQuadForm_apply, Fintype.card_fin, hd]
    simp only [e, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num

/-- Concrete `N = 3` non-vanishing off-diagonal covariance witness on `orthogonalHaarProbMeasure 3`:
for `d = ![1, -1, 0]` (`∑ d = 0`) and `e = ![1, 2, 0]`,
`𝔼[orthQuadForm V d e 0 * orthQuadForm V d e 1] = 2 / 15`. -/
theorem orthQuadForm_fin_three_cov_witness :
    let d : Fin 3 → ℝ := ![1, -1, 0]
    let e : Fin 3 → ℝ := ![1, 2, 0]
    ∫ V : Matrix.orthogonalGroup (Fin 3) ℝ,
        orthQuadForm V d e 0 * orthQuadForm V d e 1 ∂orthogonalHaarProbMeasure 3 = 2 / 15 := by
  intro d e
  simp only [← orthogonalHaar_fin]
  have hd : ∑ j : Fin 3, d j = 0 := by simp [d, Fin.sum_univ_three]
  have hd2 : ∑ j : Fin 3, d j ^ 2 = 2 := by simp [d, Fin.sum_univ_three]; norm_num
  rw [integral_orthQuadForm_mul_of_ne_of_sum_eq_zero d e hd (by decide : (0 : Fin 3) ≠ 1),
    Fintype.card_fin, hd2]
  simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

end Witnesses

end ProbabilityTheory
