module

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.LinearAlgebra.Matrix.StochasticChain.BackwardProd

/-!
# Dobrushin Ergodicity Coefficient: $\ell_1$ Dual Norm, Submultiplicativity, and Backward Products

This module builds on `Matrix.dobrushinCoeff` (`PaperLib.LinearAlgebra.Matrix.DobrushinSpan`),
`PaperLib.Matrix.backwardProd`
(`PaperLib.LinearAlgebra.Matrix.StochasticChain.BackwardProd`), and
`Matrix.rowStochastic` (`Mathlib.LinearAlgebra.Matrix.Stochastic`) to establish:

1. **Total-variation representation and bounds**:
   `Matrix.dobrushinCoeff_eq_half_sup'_sum_abs`, `Matrix.sum_abs_sub_le_two_mul_dobrushinCoeff`,
   `Matrix.dobrushinCoeff_eq_zero_iff`, and `Matrix.dobrushinCoeff_le_one_sub_card_mul_inf'`.
2. **Dobrushin's $\ell_1$ dual operator-norm theorem and submultiplicativity**:
   `Matrix.sum_abs_vecMul_le_dobrushinCoeff_mul`,
   `Matrix.sum_abs_transpose_mulVec_le_dobrushinCoeff_mul`,
   `Matrix.exists_vecMul_eq_dobrushinCoeff_mul`,
   `Matrix.dobrushinCoeff_eq_sSup_sum_abs_vecMul`, `Matrix.dobrushinCoeff_mul_le`, and
   `Matrix.dobrushinCoeff_pow_le`.
3. **Backward products of matrix sequences**:
   `Matrix.backwardProd_mem_colStochastic`, `Matrix.dobrushinCoeff_backwardProd_le_mul`,
   `Matrix.dobrushinCoeff_backwardProd_le_prod`, `Matrix.spanSeminorm_backwardProd_mulVec_le`, and
   `Matrix.sum_abs_vecMul_backwardProd_le`.
4. **Concrete witnesses on `Fin 2` and `Fin 3`**:
   `Matrix.dobrushinCoeff_fin_two_asymm_witness`, `Matrix.dobrushinCoeff_fin_two_consensus_witness`,
   and `Matrix.dobrushinCoeff_mul_lt_fin_three_witness`.

## Main declarations

* `Matrix.dobrushinCoeff_eq_half_sup'_sum_abs`, `Matrix.sum_abs_sub_le_two_mul_dobrushinCoeff`,
  `Matrix.dobrushinCoeff_eq_zero_iff`, `Matrix.dobrushinCoeff_le_one_sub_card_mul_inf'`
* `Matrix.sum_abs_vecMul_le_dobrushinCoeff_mul`,
  `Matrix.sum_abs_transpose_mulVec_le_dobrushinCoeff_mul`,
  `Matrix.exists_vecMul_eq_dobrushinCoeff_mul`,
  `Matrix.dobrushinCoeff_eq_sSup_sum_abs_vecMul`, `Matrix.dobrushinCoeff_mul_le`,
  `Matrix.dobrushinCoeff_pow_le`
* `Matrix.backwardProd_mem_colStochastic`, `Matrix.dobrushinCoeff_backwardProd_le_mul`,
  `Matrix.dobrushinCoeff_backwardProd_le_prod`, `Matrix.spanSeminorm_backwardProd_mulVec_le`,
  `Matrix.sum_abs_vecMul_backwardProd_le`
* `Matrix.dobrushinCoeff_fin_two_asymm_witness`, `Matrix.dobrushinCoeff_fin_two_consensus_witness`,
  `Matrix.dobrushinCoeff_mul_lt_fin_three_witness`
-/

public section

open scoped Matrix

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Total-variation representation and bounds for `dobrushinCoeff` -/

section RepresentationAndBounds

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma abs_sub_eq_add_sub_two_mul_min (a b : ℝ) :
    |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring

private lemma sup'_const_mul {α : Type*} (s : Finset α) (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    s.sup' hs (fun x ↦ c * f x) = c * s.sup' hs f := by
  refine le_antisymm (Finset.sup'_le _ _ fun x hx ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) hc) ?_
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hxmax]
  exact Finset.le_sup' (fun y ↦ c * f y) hx

variable [DecidableEq ι]

/-- **Total-variation representation of Dobrushin's coefficient**: for `P ∈ rowStochastic ℝ ι`,
`dobrushinCoeff P = (1 / 2) * max_{x, y} ∑ j, |P x j - P y j|`. -/
theorem dobrushinCoeff_eq_half_sup'_sum_abs {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) :
    dobrushinCoeff P = (1 / 2 : ℝ) *
      Finset.univ.sup' Finset.univ_nonempty (fun xy : ι × ι ↦ ∑ j : ι, |P xy.1 j - P xy.2 j|) := by
  have hrow : ∀ x y : ι, 1 - ∑ j : ι, min (P x j) (P y j) =
      (1 / 2 : ℝ) * ∑ j : ι, |P x j - P y j| := fun x y ↦ by
    have hsum : ∑ j : ι, |P x j - P y j| =
        2 * (1 - ∑ j : ι, min (P x j) (P y j)) := by
      simp_rw [abs_sub_eq_add_sub_two_mul_min, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_row_of_mem_rowStochastic hP x,
        sum_row_of_mem_rowStochastic hP y]
      ring
    rw [hsum]; ring
  rw [dobrushinCoeff_eq_sup']
  have hfn : (fun xy : ι × ι ↦ 1 - ∑ j : ι, min (P xy.1 j) (P xy.2 j)) =
      fun xy : ι × ι ↦ (1 / 2 : ℝ) * ∑ j : ι, |P xy.1 j - P xy.2 j| :=
    funext fun xy ↦ hrow xy.1 xy.2
  rw [hfn, sup'_const_mul Finset.univ Finset.univ_nonempty (by norm_num)]

/-- Pairwise row `ℓ_1` distance bound: for `P ∈ rowStochastic ℝ ι` and any rows `i₁, i₂`,
`∑ j, |P i₁ j - P i₂ j| ≤ 2 * dobrushinCoeff P`. -/
theorem sum_abs_sub_le_two_mul_dobrushinCoeff {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    (i₁ i₂ : ι) : ∑ j : ι, |P i₁ j - P i₂ j| ≤ 2 * dobrushinCoeff P := by
  rw [dobrushinCoeff_eq_half_sup'_sum_abs hP, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    one_mul]
  exact Finset.le_sup' (f := fun xy : ι × ι ↦ ∑ j : ι, |P xy.1 j - P xy.2 j|)
    (Finset.mem_univ (i₁, i₂))

/-- A row-stochastic matrix has `dobrushinCoeff P = 0` iff all its rows are equal. -/
theorem dobrushinCoeff_eq_zero_iff {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) :
    dobrushinCoeff P = 0 ↔ ∃ v : ι → ℝ, P = Matrix.of (fun _ j ↦ v j) := by
  constructor
  · intro hd
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨fun j ↦ P i₀ j, ?_⟩
    ext i j
    have hle : ∑ k : ι, |P i k - P i₀ k| ≤ 0 := by
      simpa [hd] using sum_abs_sub_le_two_mul_dobrushinCoeff hP i i₀
    have hsum0 : ∑ k : ι, |P i k - P i₀ k| = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg _).mp hsum0 j
      (Finset.mem_univ j)
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  · rintro ⟨v, rfl⟩
    rw [dobrushinCoeff_eq_half_sup'_sum_abs hP]
    have hzero : Finset.univ.sup' Finset.univ_nonempty
        (fun xy : ι × ι ↦ ∑ j : ι, |Matrix.of (fun _ j ↦ v j) xy.1 j -
          Matrix.of (fun _ j ↦ v j) xy.2 j|) = 0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun xy _ ↦ by simp) ?_
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hnonneg : (0 : ℝ) ≤ ∑ j : ι, |Matrix.of (fun _ j ↦ v j) i₀ j -
          Matrix.of (fun _ j ↦ v j) i₀ j| := by simp
      exact hnonneg.trans (Finset.le_sup'
        (f := fun xy : ι × ι ↦ ∑ j : ι, |Matrix.of (fun _ j ↦ v j) xy.1 j -
          Matrix.of (fun _ j ↦ v j) xy.2 j|) (Finset.mem_univ (i₀, i₀)))
    rw [hzero, mul_zero]

/-- Doeblin minorization upper bound on Dobrushin's coefficient: for `P ∈ rowStochastic ℝ ι`,
`dobrushinCoeff P ≤ 1 - (card ι : ℝ) * min_{i, j} P i j`. -/
theorem dobrushinCoeff_le_one_sub_card_mul_inf' {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) :
    dobrushinCoeff P ≤ 1 - (Fintype.card ι : ℝ) *
      Finset.univ.inf' Finset.univ_nonempty (fun ij : ι × ι ↦ P ij.1 ij.2) := by
  let m := Finset.univ.inf' Finset.univ_nonempty (fun ij : ι × ι ↦ P ij.1 ij.2)
  rw [dobrushinCoeff_eq_half_sup'_sum_abs hP]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun xy : ι × ι ↦ ∑ j : ι, |P xy.1 j - P xy.2 j|) ≤ 2 * (1 - (Fintype.card ι : ℝ) * m) :=
    Finset.sup'_le _ _ fun xy _ ↦ by
      have hpt : ∀ j : ι, |P xy.1 j - P xy.2 j| ≤ (P xy.1 j - m) + (P xy.2 j - m) := fun j ↦ by
        have h1 : 0 ≤ P xy.1 j - m :=
          sub_nonneg.mpr (Finset.inf'_le (fun ij : ι × ι ↦ P ij.1 ij.2)
            (Finset.mem_univ (xy.1, j)))
        have h2 : 0 ≤ P xy.2 j - m :=
          sub_nonneg.mpr (Finset.inf'_le (fun ij : ι × ι ↦ P ij.1 ij.2)
            (Finset.mem_univ (xy.2, j)))
        rw [show P xy.1 j - P xy.2 j = (P xy.1 j - m) - (P xy.2 j - m) by ring]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
      calc ∑ j : ι, |P xy.1 j - P xy.2 j|
          ≤ ∑ j : ι, ((P xy.1 j - m) + (P xy.2 j - m)) :=
              Finset.sum_le_sum fun j _ ↦ hpt j
        _ = (∑ j : ι, P xy.1 j - (Fintype.card ι : ℝ) * m) +
              (∑ j : ι, P xy.2 j - (Fintype.card ι : ℝ) * m) := by
              simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul]
        _ = 2 * (1 - (Fintype.card ι : ℝ) * m) := by
              rw [sum_row_of_mem_rowStochastic hP xy.1, sum_row_of_mem_rowStochastic hP xy.2]
              ring
  linarith

end RepresentationAndBounds

/-! ### 2. Dobrushin's $\ell_1$ dual operator-norm theorem and submultiplicativity -/

section L1OperatorNormAndSubmultiplicativity

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Dobrushin's $\ell_1$ contraction on mean-zero row vectors**: for `P ∈ rowStochastic ℝ ι` and
`u : ι → ℝ` with `∑ i, u i = 0`, `∑ j, |(u ᵥ* P) j| ≤ dobrushinCoeff P * ∑ i, |u i|`. -/
theorem sum_abs_vecMul_le_dobrushinCoeff_mul {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    {u : ι → ℝ} (hu : ∑ i : ι, u i = 0) :
    ∑ j : ι, |(u ᵥ* P) j| ≤ dobrushinCoeff P * ∑ i : ι, |u i| := by
  let pos : ι → ℝ := fun i ↦ max (u i) 0
  let neg : ι → ℝ := fun i ↦ max (-u i) 0
  have hpos_nonneg : ∀ i, 0 ≤ pos i := fun i ↦ le_max_right _ _
  have hneg_nonneg : ∀ i, 0 ≤ neg i := fun i ↦ le_max_right _ _
  have hsub : ∀ i, pos i - neg i = u i := fun i ↦ by
    rcases le_total (u i) 0 with h | h
    · simp [pos, neg, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    · simp [pos, neg, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  have hadd : ∀ i, pos i + neg i = |u i| := fun i ↦ by
    rcases le_total (u i) 0 with h | h
    · simp [pos, neg, max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
    · simp [pos, neg, max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  have hsum_eq : ∑ i : ι, pos i = ∑ i : ι, neg i := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simpa [hsub] using hu
  have hsum_abs : ∑ i : ι, |u i| = 2 * ∑ i : ι, pos i := by
    calc ∑ i : ι, |u i| = ∑ i : ι, (pos i + neg i) := Finset.sum_congr rfl fun i _ ↦ (hadd i).symm
      _ = ∑ i : ι, pos i + ∑ i : ι, neg i := Finset.sum_add_distrib
      _ = 2 * ∑ i : ι, pos i := by rw [hsum_eq]; ring
  set S : ℝ := ∑ i : ι, pos i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hpos_nonneg i
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hpos0 : ∀ i : ι, pos i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hpos_nonneg k).mp hS0.symm i (Finset.mem_univ i)
    have hneg0 : ∀ i : ι, neg i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hneg_nonneg k).mp
        (hsum_eq.symm.trans hS0.symm) i (Finset.mem_univ i)
    have hu0 : ∀ i : ι, u i = 0 := fun i ↦ by rw [← hsub i, hpos0 i, hneg0 i, sub_zero]
    simp [vecMul, dotProduct, hu0]
  · have hdecomp : ∀ j : ι,
        S * (u ᵥ* P) j = ∑ a : ι, ∑ b : ι, pos a * neg b * (P a j - P b j) := fun j ↦ by
      symm
      calc ∑ a : ι, ∑ b : ι, pos a * neg b * (P a j - P b j)
          = ∑ a : ι, ∑ b : ι, (pos a * P a j * neg b - pos a * (neg b * P b j)) :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        _ = (∑ a : ι, ∑ b : ι, pos a * P a j * neg b) -
              ∑ a : ι, ∑ b : ι, pos a * (neg b * P b j) := by
              simp_rw [Finset.sum_sub_distrib]
        _ = (∑ a : ι, pos a * P a j) * (∑ b : ι, neg b) -
              (∑ a : ι, pos a) * ∑ b : ι, neg b * P b j := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ a : ι, pos a * P a j) * S - S * ∑ b : ι, neg b * P b j := by
              rw [← hsum_eq]
        _ = S * (∑ a : ι, pos a * P a j - ∑ b : ι, neg b * P b j) := by ring
        _ = S * ∑ i : ι, (pos i - neg i) * P i j :=
              congrArg (S * ·) (by simp only [sub_mul, Finset.sum_sub_distrib])
        _ = S * (u ᵥ* P) j := by
              simp_rw [hsub]; rfl
    have hmul_le : S * ∑ j : ι, |(u ᵥ* P) j| ≤ S * (dobrushinCoeff P * ∑ i : ι, |u i|) := by
      calc S * ∑ j : ι, |(u ᵥ* P) j|
          = ∑ j : ι, |S * (u ᵥ* P) j| := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg hS_nonneg]
        _ = ∑ j : ι, |∑ a : ι, ∑ b : ι, pos a * neg b * (P a j - P b j)| :=
              Finset.sum_congr rfl fun j _ ↦ congrArg abs (hdecomp j)
        _ ≤ ∑ j : ι, ∑ a : ι, ∑ b : ι, |pos a * neg b * (P a j - P b j)| :=
              Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ j : ι, ∑ a : ι, ∑ b : ι, pos a * neg b * |P a j - P b j| :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
                Finset.sum_congr rfl fun b _ ↦ by
                  rw [abs_mul, abs_of_nonneg (mul_nonneg (hpos_nonneg a) (hneg_nonneg b))]
        _ = ∑ a : ι, ∑ b : ι, pos a * neg b * ∑ j : ι, |P a j - P b j| := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.mul_sum]
        _ ≤ ∑ a : ι, ∑ b : ι, pos a * neg b * (2 * dobrushinCoeff P) :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
                mul_le_mul_of_nonneg_left (sum_abs_sub_le_two_mul_dobrushinCoeff hP a b)
                  (mul_nonneg (hpos_nonneg a) (hneg_nonneg b))
        _ = (∑ a : ι, pos a) * (∑ b : ι, neg b) * (2 * dobrushinCoeff P) := by
              simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
        _ = S * (dobrushinCoeff P * ∑ i : ι, |u i|) := by
              rw [← hsum_eq, hsum_abs]
              change (S * S) * (2 * dobrushinCoeff P) = S * (dobrushinCoeff P * (2 * S))
              ring
    exact le_of_mul_le_mul_left hmul_le hS_pos

/-- Transpose-matrix formulation of Dobrushin's $\ell_1$ contraction on mean-zero vectors:
for `P ∈ rowStochastic ℝ ι` and `u : ι → ℝ` with `∑ i, u i = 0`,
`∑ j, |(Pᵀ *ᵥ u) j| ≤ dobrushinCoeff P * ∑ i, |u i|`. -/
theorem sum_abs_transpose_mulVec_le_dobrushinCoeff_mul {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) {u : ι → ℝ} (hu : ∑ i : ι, u i = 0) :
    ∑ j : ι, |(Pᵀ *ᵥ u) j| ≤ dobrushinCoeff P * ∑ i : ι, |u i| := by
  simpa [mulVec_transpose] using sum_abs_vecMul_le_dobrushinCoeff_mul hP hu

/-- On a nontrivial finite type `ι`, the $\ell_1$ dual operator-norm bound of `dobrushinCoeff P` is
attained by a nonzero mean-zero vector `u : ι → ℝ`. -/
theorem exists_vecMul_eq_dobrushinCoeff_mul [Nontrivial ι] {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ ∑ i : ι, u i = 0 ∧
      ∑ j : ι, |(u ᵥ* P) j| = dobrushinCoeff P * ∑ i : ι, |u i| := by
  obtain ⟨xy, _, hxy⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι × ι))
    (fun xy : ι × ι ↦ ∑ j : ι, |P xy.1 j - P xy.2 j|)
  have hd_xy : dobrushinCoeff P = (1 / 2 : ℝ) * ∑ j : ι, |P xy.1 j - P xy.2 j| := by
    rw [dobrushinCoeff_eq_half_sup'_sum_abs hP, hxy]
  obtain ⟨a, b, hab, hd_ab⟩ : ∃ a b : ι, a ≠ b ∧
      dobrushinCoeff P = (1 / 2 : ℝ) * ∑ j : ι, |P a j - P b j| := by
    by_cases hne : xy.1 ≠ xy.2
    · exact ⟨xy.1, xy.2, hne, hd_xy⟩
    · have heq : xy.1 = xy.2 := not_ne_iff.mp hne
      have hd0 : dobrushinCoeff P = 0 := by simpa [heq] using hd_xy
      obtain ⟨a, b, hab⟩ := exists_pair_ne ι
      have hle0 : (1 / 2 : ℝ) * ∑ j : ι, |P a j - P b j| ≤ 0 := by
        have h := sum_abs_sub_le_two_mul_dobrushinCoeff hP a b
        rw [hd0, mul_zero] at h
        linarith
      have hge0 : 0 ≤ (1 / 2 : ℝ) * ∑ j : ι, |P a j - P b j| :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      exact ⟨a, b, hab, hd0.trans (le_antisymm hle0 hge0).symm⟩
  let u : ι → ℝ := fun i ↦ (if i = a then 1 else 0) - (if i = b then 1 else 0)
  have hu0 : u ≠ 0 := fun h ↦ by
    have ha := congrFun h a
    simp [u, hab] at ha
  have husum : ∑ i : ι, u i = 0 := by
    simp [u, Finset.sum_sub_distrib]
  have huabs : ∑ i : ι, |u i| = 2 := by
    have hpt : ∀ i : ι, |u i| = (if i = a then (1 : ℝ) else 0) + (if i = b then 1 else 0) :=
      fun i ↦ by
        by_cases hia : i = a
        · subst hia; simp [u, hab]
        · by_cases hib : i = b
          · subst hib; simp [u, Ne.symm hab]
          · simp [u, hia, hib]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  have huP : ∀ j : ι, (u ᵥ* P) j = P a j - P b j := fun j ↦ by
    simp only [u, vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨u, hu0, husum, ?_⟩
  simp_rw [huP]
  rw [huabs, hd_ab]
  ring

/-- **Dobrushin's $\ell_1$ dual operator-norm characterization**: for `P ∈ rowStochastic ℝ ι`,
`dobrushinCoeff P` equals the supremum of `∑ j, |(u ᵥ* P) j| / ∑ i, |u i|` over nonzero mean-zero
vectors `u : ι → ℝ` (holding unconditionally even when `Subsingleton ι`, where `sSup ∅ = 0`). -/
theorem dobrushinCoeff_eq_sSup_sum_abs_vecMul {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) :
    dobrushinCoeff P = sSup {r : ℝ | ∃ u : ι → ℝ, u ≠ 0 ∧ ∑ i : ι, u i = 0 ∧
      r = (∑ j : ι, |(u ᵥ* P) j|) / ∑ i : ι, |u i|} := by
  let S : Set ℝ := {r : ℝ | ∃ u : ι → ℝ, u ≠ 0 ∧ ∑ i : ι, u i = 0 ∧
    r = (∑ j : ι, |(u ᵥ* P) j|) / ∑ i : ι, |u i|}
  change dobrushinCoeff P = sSup S
  rcases subsingleton_or_nontrivial ι with hsub | hnt
  · rw [dobrushinCoeff_eq_zero_of_subsingleton hP]
    have hS_empty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r ⟨u, hu0, husum, _⟩ ↦ by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hui₀ : u i₀ = 0 := by
        simpa [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (Subsingleton.elim i i₀) hi)
          (fun h ↦ absurd (Finset.mem_univ i₀) h)] using husum
      exact hu0 (funext fun i ↦ (Subsingleton.elim i i₀).symm ▸ hui₀)
    rw [hS_empty, Real.sSup_empty]
  · have hbd : ∀ r ∈ S, r ≤ dobrushinCoeff P := by
      rintro r ⟨u, hu0, husum, rfl⟩
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
      have hden_pos : 0 < ∑ i : ι, |u i| :=
        lt_of_lt_of_le (abs_pos.mpr hi₀)
          (Finset.single_le_sum (f := fun i : ι ↦ |u i|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ i₀))
      exact (div_le_iff₀ hden_pos).mpr (sum_abs_vecMul_le_dobrushinCoeff_mul hP husum)
    obtain ⟨u, hu0, husum, hueq⟩ := exists_vecMul_eq_dobrushinCoeff_mul hP
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
    have hden_pos : 0 < ∑ i : ι, |u i| :=
      lt_of_lt_of_le (abs_pos.mpr hi₀)
        (Finset.single_le_sum (f := fun i : ι ↦ |u i|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i₀))
    have hmem : dobrushinCoeff P ∈ S := ⟨u, hu0, husum, by
      rw [hueq, mul_div_cancel_right₀ _ hden_pos.ne']⟩
    exact le_antisymm (le_csSup ⟨dobrushinCoeff P, hbd⟩ hmem) (csSup_le ⟨_, hmem⟩ hbd)

/-- **Submultiplicativity of Dobrushin's ergodicity coefficient**: for `P₁, P₂ ∈ rowStochastic ℝ ι`,
`dobrushinCoeff (P₁ * P₂) ≤ dobrushinCoeff P₁ * dobrushinCoeff P₂`. -/
theorem dobrushinCoeff_mul_le {P₁ P₂ : Matrix ι ι ℝ}
    (hP₁ : P₁ ∈ rowStochastic ℝ ι) (hP₂ : P₂ ∈ rowStochastic ℝ ι) :
    dobrushinCoeff (P₁ * P₂) ≤ dobrushinCoeff P₁ * dobrushinCoeff P₂ := by
  rw [dobrushinCoeff_eq_half_sup'_sum_abs (Submonoid.mul_mem _ hP₁ hP₂)]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun xy : ι × ι ↦ ∑ j : ι, |(P₁ * P₂) xy.1 j - (P₁ * P₂) xy.2 j|) ≤
      2 * (dobrushinCoeff P₁ * dobrushinCoeff P₂) :=
    Finset.sup'_le _ _ fun xy _ ↦ by
      let u : ι → ℝ := fun k ↦ P₁ xy.1 k - P₁ xy.2 k
      have hu : ∑ k : ι, u k = 0 := by
        simp [u, Finset.sum_sub_distrib, sum_row_of_mem_rowStochastic hP₁ xy.1,
          sum_row_of_mem_rowStochastic hP₁ xy.2]
      have huv : ∀ j : ι, (u ᵥ* P₂) j = (P₁ * P₂) xy.1 j - (P₁ * P₂) xy.2 j := fun j ↦ by
        simp [u, vecMul, dotProduct, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib]
      calc ∑ j : ι, |(P₁ * P₂) xy.1 j - (P₁ * P₂) xy.2 j|
          = ∑ j : ι, |(u ᵥ* P₂) j| := Finset.sum_congr rfl fun j _ ↦ congrArg abs (huv j).symm
        _ ≤ dobrushinCoeff P₂ * ∑ k : ι, |P₁ xy.1 k - P₁ xy.2 k| :=
              sum_abs_vecMul_le_dobrushinCoeff_mul hP₂ hu
        _ ≤ dobrushinCoeff P₂ * (2 * dobrushinCoeff P₁) :=
              mul_le_mul_of_nonneg_left (sum_abs_sub_le_two_mul_dobrushinCoeff hP₁ xy.1 xy.2)
                (dobrushinCoeff_nonneg hP₂)
        _ = 2 * (dobrushinCoeff P₁ * dobrushinCoeff P₂) := by ring
  linarith

/-- Power submultiplicativity of Dobrushin's coefficient: for `P ∈ rowStochastic ℝ ι`,
`dobrushinCoeff (P ^ n) ≤ dobrushinCoeff P ^ n`. -/
theorem dobrushinCoeff_pow_le {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (n : ℕ) :
    dobrushinCoeff (P ^ n) ≤ dobrushinCoeff P ^ n := by
  induction n with
  | zero => simpa using dobrushinCoeff_le_one (Submonoid.one_mem (rowStochastic ℝ ι))
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (dobrushinCoeff_mul_le hP (Submonoid.pow_mem _ hP n)).trans
      (mul_le_mul_of_nonneg_left ih (dobrushinCoeff_nonneg hP))

end L1OperatorNormAndSubmultiplicativity

/-! ### 3. Backward products of matrix sequences -/

section BackwardProdStochastic

variable {R ι : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- A backward product of column-stochastic matrices is column-stochastic. -/
theorem backwardProd_mem_colStochastic {P : ℕ → Matrix ι ι R}
    (hP : ∀ k : ℕ, P k ∈ colStochastic R ι) (t t₀ : ℕ) :
    backwardProd P t t₀ ∈ colStochastic R ι := by
  induction t with
  | zero =>
    rw [backwardProd_of_le (Nat.zero_le _)]
    exact Submonoid.one_mem _
  | succ t ih =>
    rcases le_or_gt t₀ t with h | h
    · rw [backwardProd_succ_left h]
      exact Submonoid.mul_mem _ (hP t) ih
    · rw [backwardProd_of_le h]
      exact Submonoid.one_mem _

end BackwardProdStochastic

section BackwardProdDobrushin

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Splitting submultiplicativity of Dobrushin's coefficient along `backwardProd`:
for `s ≤ m ≤ t`, `dobrushinCoeff (backwardProd P t s) ≤
dobrushinCoeff (backwardProd P t m) * dobrushinCoeff (backwardProd P m s)`. -/
theorem dobrushinCoeff_backwardProd_le_mul {P : ℕ → Matrix ι ι ℝ}
    (hP : ∀ k : ℕ, P k ∈ rowStochastic ℝ ι) {s m t : ℕ} (hsm : s ≤ m) (hmt : m ≤ t) :
    dobrushinCoeff (backwardProd P t s) ≤
      dobrushinCoeff (backwardProd P t m) * dobrushinCoeff (backwardProd P m s) := by
  rw [← backwardProd_mul_backwardProd hsm hmt]
  exact dobrushinCoeff_mul_le (backwardProd_mem_rowStochastic hP t m)
    (backwardProd_mem_rowStochastic hP m s)

/-- Product bound for Dobrushin's coefficient of a backward product: for `t₀ ≤ t`,
`dobrushinCoeff (backwardProd P t t₀) ≤ ∏ k ∈ Finset.Ico t₀ t, dobrushinCoeff (P k)`. -/
theorem dobrushinCoeff_backwardProd_le_prod {P : ℕ → Matrix ι ι ℝ}
    (hP : ∀ k : ℕ, P k ∈ rowStochastic ℝ ι) {t t₀ : ℕ} (h : t₀ ≤ t) :
    dobrushinCoeff (backwardProd P t t₀) ≤ ∏ k ∈ Finset.Ico t₀ t, dobrushinCoeff (P k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp [dobrushinCoeff_le_one (Submonoid.one_mem _)]
  | succ d ih =>
    rw [show t₀ + (d + 1) = (t₀ + d) + 1 by omega, backwardProd_succ_left (by omega),
      Finset.prod_Ico_succ_top (by omega), mul_comm]
    exact (dobrushinCoeff_mul_le (hP (t₀ + d))
      (backwardProd_mem_rowStochastic hP (t₀ + d) t₀)).trans
      (mul_le_mul_of_nonneg_left ih (dobrushinCoeff_nonneg (hP (t₀ + d))))

/-- Span contraction along backward products of row-stochastic matrices: for `t₀ ≤ t`,
`spanSeminorm (backwardProd P t t₀ *ᵥ u) ≤ (∏ k ∈ Finset.Ico t₀ t, dobrushinCoeff (P k)) *`
`spanSeminorm u`. -/
theorem spanSeminorm_backwardProd_mulVec_le {P : ℕ → Matrix ι ι ℝ}
    (hP : ∀ k : ℕ, P k ∈ rowStochastic ℝ ι) {t t₀ : ℕ} (h : t₀ ≤ t) (u : ι → ℝ) :
    spanSeminorm (backwardProd P t t₀ *ᵥ u) ≤
      (∏ k ∈ Finset.Ico t₀ t, dobrushinCoeff (P k)) * spanSeminorm u :=
  (spanSeminorm_mulVec_le_dobrushinCoeff_mul (backwardProd_mem_rowStochastic hP t t₀) u).trans
    (mul_le_mul_of_nonneg_right (dobrushinCoeff_backwardProd_le_prod hP h)
      (spanSeminorm_nonneg u))

/-- Mean-zero $\ell_1$ contraction along backward products of row-stochastic matrices: for `t₀ ≤ t`
and `∑ i, u i = 0`, `∑ j, |(u ᵥ* backwardProd P t t₀) j| ≤
(∏ k ∈ Finset.Ico t₀ t, dobrushinCoeff (P k)) * ∑ i, |u i|`. -/
theorem sum_abs_vecMul_backwardProd_le {P : ℕ → Matrix ι ι ℝ}
    (hP : ∀ k : ℕ, P k ∈ rowStochastic ℝ ι) {t t₀ : ℕ} (h : t₀ ≤ t)
    {u : ι → ℝ} (hu : ∑ i : ι, u i = 0) :
    ∑ j : ι, |(u ᵥ* backwardProd P t t₀) j| ≤
      (∏ k ∈ Finset.Ico t₀ t, dobrushinCoeff (P k)) * ∑ i : ι, |u i| :=
  (sum_abs_vecMul_le_dobrushinCoeff_mul (backwardProd_mem_rowStochastic hP t t₀) hu).trans
    (mul_le_mul_of_nonneg_right (dobrushinCoeff_backwardProd_le_prod hP h)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

end BackwardProdDobrushin

/-! ### 4. Concrete `[Nontrivial]` witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Concrete asymmetric row-stochastic `Fin 2` witness `M` with `0 < dobrushinCoeff M = 1/4 < 1`,
explicit `sSup` attainment by `![1, -1]`, exact equality `dobrushinCoeff (M * M) = 1/16`, and
strict Doeblin minorization slack `1/4 < 1/2`. -/
theorem dobrushinCoeff_fin_two_asymm_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 / 4 else 1 / 4) else 1 / 2
    let u : Fin 2 → ℝ := ![(1 : ℝ), -1]
    M ≠ Mᵀ ∧ M ∈ rowStochastic ℝ (Fin 2) ∧
      dobrushinCoeff M = 1 / 4 ∧ 0 < dobrushinCoeff M ∧ dobrushinCoeff M < 1 ∧
      u ≠ 0 ∧ ∑ i : Fin 2, u i = 0 ∧
      (∑ j : Fin 2, |(u ᵥ* M) j|) / ∑ i : Fin 2, |u i| = dobrushinCoeff M ∧
      dobrushinCoeff M = sSup {r : ℝ | ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ∑ i : Fin 2, v i = 0 ∧
        r = (∑ j : Fin 2, |(v ᵥ* M) j|) / ∑ i : Fin 2, |v i|} ∧
      dobrushinCoeff (M * M) = dobrushinCoeff M * dobrushinCoeff M ∧
      dobrushinCoeff M < 1 - (Fintype.card (Fin 2) : ℝ) *
        Finset.univ.inf' Finset.univ_nonempty (fun ij : Fin 2 × Fin 2 ↦ M ij.1 ij.2) := by
  intro M u
  have hasym : M ≠ Mᵀ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    norm_num [M] at h01
  have hM : M ∈ rowStochastic ℝ (Fin 2) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [M],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [M]⟩
  have hdM : dobrushinCoeff M = 1 / 4 := by
    rw [dobrushinCoeff_eq_half_sup'_sum_abs hM]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun xy : Fin 2 × Fin 2 ↦ ∑ j : Fin 2, |M xy.1 j - M xy.2 j|) = 1 / 2 :=
      le_antisymm
        (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ by
          fin_cases i <;> fin_cases j <;> rw [Fin.sum_univ_two] <;> norm_num [M])
        (le_trans (by rw [Fin.sum_univ_two]; norm_num [M])
          (Finset.le_sup' (f := fun xy : Fin 2 × Fin 2 ↦ ∑ j : Fin 2, |M xy.1 j - M xy.2 j|)
            (Finset.mem_univ (0, 1))))
    rw [hsup]; norm_num
  have hu0 : u ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [u] at h0
  have husum : ∑ i : Fin 2, u i = 0 := by rw [Fin.sum_univ_two]; norm_num [u]
  have huatt : (∑ j : Fin 2, |(u ᵥ* M) j|) / ∑ i : Fin 2, |u i| = dobrushinCoeff M := by
    rw [hdM, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [u, M, vecMul, dotProduct, Fin.sum_univ_two]
  have hdMM : dobrushinCoeff (M * M) = dobrushinCoeff M * dobrushinCoeff M := by
    have hMM : M * M ∈ rowStochastic ℝ (Fin 2) := Submonoid.mul_mem _ hM hM
    rw [dobrushinCoeff_eq_half_sup'_sum_abs hMM, hdM]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun xy : Fin 2 × Fin 2 ↦ ∑ j : Fin 2, |(M * M) xy.1 j - (M * M) xy.2 j|) = 1 / 8 :=
      le_antisymm
        (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ by
          fin_cases i <;> fin_cases j <;>
            simp [Fin.sum_univ_two, Matrix.mul_apply, M] <;> norm_num)
        (le_trans (by simp [Fin.sum_univ_two, Matrix.mul_apply, M]; norm_num)
          (Finset.le_sup'
            (f := fun xy : Fin 2 × Fin 2 ↦ ∑ j : Fin 2, |(M * M) xy.1 j - (M * M) xy.2 j|)
            (Finset.mem_univ (0, 1))))
    rw [hsup]; norm_num
  have hinf :
      Finset.univ.inf' Finset.univ_nonempty (fun ij : Fin 2 × Fin 2 ↦ M ij.1 ij.2) = 1 / 4 :=
    le_antisymm
      (Finset.inf'_le (fun ij : Fin 2 × Fin 2 ↦ M ij.1 ij.2) (Finset.mem_univ (0, 1)))
      (Finset.le_inf' _ _ fun ⟨i, j⟩ _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [M])
  refine ⟨hasym, hM, hdM, by rw [hdM]; norm_num, by rw [hdM]; norm_num, hu0, husum, huatt,
    dobrushinCoeff_eq_sSup_sum_abs_vecMul hM, hdMM, ?_⟩
  rw [hdM, hinf]; norm_num

/-- Consensus-collapse witness on `Fin 2`: composing any row-stochastic matrix `M` with
`completeConsensus (Fin 2)` yields `dobrushinCoeff = 0` and annihilates the coefficient. -/
theorem dobrushinCoeff_fin_two_consensus_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 / 4 else 1 / 4) else 1 / 2
    M ∈ rowStochastic ℝ (Fin 2) ∧
      completeConsensus (Fin 2) ∈ rowStochastic ℝ (Fin 2) ∧
      dobrushinCoeff (completeConsensus (Fin 2)) = 0 ∧
      dobrushinCoeff (completeConsensus (Fin 2)) < dobrushinCoeff M ∧
      M * completeConsensus (Fin 2) = completeConsensus (Fin 2) ∧
      dobrushinCoeff (M * completeConsensus (Fin 2)) =
        dobrushinCoeff M * dobrushinCoeff (completeConsensus (Fin 2)) := by
  intro M
  have hM : M ∈ rowStochastic ℝ (Fin 2) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [M],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [M]⟩
  have hC : completeConsensus (Fin 2) ∈ rowStochastic ℝ (Fin 2) :=
    completeConsensus_mem_rowStochastic
  have hdC : dobrushinCoeff (completeConsensus (Fin 2)) = 0 :=
    (dobrushinCoeff_eq_zero_iff hC).mpr ⟨fun _ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹, by
      ext i j; simp [completeConsensus_apply]⟩
  have hMC : M * completeConsensus (Fin 2) = completeConsensus (Fin 2) := by
    ext i j
    simp only [Matrix.mul_apply, completeConsensus_apply, ← Finset.sum_mul,
      sum_row_of_mem_rowStochastic hM i, one_mul]
  have hdM : dobrushinCoeff M = 1 / 4 := by
    have hlt := dobrushinCoeff_fin_two_asymm_witness.2.2.1
    simpa [M] using hlt
  exact ⟨hM, hC, hdC, by rw [hdC, hdM]; norm_num, hMC, by rw [hMC, hdC, mul_zero]⟩

/-- Strict submultiplicativity witness on `Fin 3`: explicit row-stochastic matrices `A, B` with
`dobrushinCoeff A = 1/2`, `dobrushinCoeff B = 3/4`, and `0 < dobrushinCoeff (A * B) = 1/8 < 3/8`.
-/
theorem dobrushinCoeff_mul_lt_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 3 / 4 else if j = 1 then 1 / 4 else 0)
      else if i = 1 then (if j = 0 then 1 / 4 else if j = 1 then 3 / 4 else 0)
      else (if j = 2 then 0 else 1 / 2)
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 3 / 4 else if j = 1 then 1 / 4 else 0)
      else if i = 1 then (if j = 2 then 0 else 1 / 2)
      else (if j = 0 then 0 else 1 / 2)
    A ∈ rowStochastic ℝ (Fin 3) ∧ B ∈ rowStochastic ℝ (Fin 3) ∧
      dobrushinCoeff A = 1 / 2 ∧ dobrushinCoeff B = 3 / 4 ∧
      dobrushinCoeff (A * B) = 1 / 8 ∧ 0 < dobrushinCoeff (A * B) ∧
      dobrushinCoeff (A * B) < dobrushinCoeff A * dobrushinCoeff B := by
  intro A B
  have hA : A ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [A]⟩
  have hB : B ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [B],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [B]⟩
  have hAB : A * B ∈ rowStochastic ℝ (Fin 3) := Submonoid.mul_mem _ hA hB
  have hdA : dobrushinCoeff A = 1 / 2 := by
    rw [dobrushinCoeff_eq_half_sup'_sum_abs hA]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun xy : Fin 3 × Fin 3 ↦ ∑ j : Fin 3, |A xy.1 j - A xy.2 j|) = 1 :=
      le_antisymm
        (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ by
          fin_cases i <;> fin_cases j <;> rw [Fin.sum_univ_three] <;> norm_num [A])
        (le_trans (by rw [Fin.sum_univ_three]; norm_num [A])
          (Finset.le_sup' (f := fun xy : Fin 3 × Fin 3 ↦ ∑ j : Fin 3, |A xy.1 j - A xy.2 j|)
            (Finset.mem_univ (0, 1))))
    rw [hsup]; norm_num
  have hdB : dobrushinCoeff B = 3 / 4 := by
    rw [dobrushinCoeff_eq_half_sup'_sum_abs hB]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun xy : Fin 3 × Fin 3 ↦ ∑ j : Fin 3, |B xy.1 j - B xy.2 j|) = 3 / 2 :=
      le_antisymm
        (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ by
          fin_cases i <;> fin_cases j <;> rw [Fin.sum_univ_three] <;> norm_num [B])
        (le_trans (by rw [Fin.sum_univ_three]; norm_num [B])
          (Finset.le_sup' (f := fun xy : Fin 3 × Fin 3 ↦ ∑ j : Fin 3, |B xy.1 j - B xy.2 j|)
            (Finset.mem_univ (0, 2))))
    rw [hsup]; norm_num
  have hdAB : dobrushinCoeff (A * B) = 1 / 8 := by
    rw [dobrushinCoeff_eq_half_sup'_sum_abs hAB]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun xy : Fin 3 × Fin 3 ↦ ∑ j : Fin 3, |(A * B) xy.1 j - (A * B) xy.2 j|) = 1 / 4 :=
      le_antisymm
        (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ by
          fin_cases i <;> fin_cases j <;>
            simp [Fin.sum_univ_three, Matrix.mul_apply, A, B] <;> norm_num)
        (le_trans (by simp [Fin.sum_univ_three, Matrix.mul_apply, A, B]; norm_num)
          (Finset.le_sup'
            (f := fun xy : Fin 3 × Fin 3 ↦ ∑ j : Fin 3, |(A * B) xy.1 j - (A * B) xy.2 j|)
            (Finset.mem_univ (0, 1))))
    rw [hsup]; norm_num
  refine ⟨hA, hB, hdA, hdB, hdAB, by rw [hdAB]; norm_num, by rw [hdA, hdB, hdAB]; norm_num⟩

end Witnesses

end Matrix
