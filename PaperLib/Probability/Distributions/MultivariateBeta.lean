/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Data.Fin.VecNotation

/-!
# Multivariate Beta Function and Dirichlet–Multinomial Ratio Bounds

This module defines the multivariate Beta function (the normalizing constant of the Dirichlet
distribution on the standard simplex)
`B(α) = (∏ i, Γ(α i)) / Γ(∑ i, α i)`
for a finite index type `ι` and real parameter vector `α : ι → ℝ`, and establishes positivity,
the single-step recurrence, the rising-factorial (Pochhammer) identity for integer parameter
increments, upper and lower ratio bounds, and a concrete three-dimensional witness.

## Main declarations

- `ProbabilityTheory.multivariateBeta`, `ProbabilityTheory.multivariateBeta_def`:
  definition and definitional unfolding equation of the multivariate Beta function.
- `ProbabilityTheory.multivariateBeta_pos`, `ProbabilityTheory.multivariateBeta_ne_zero`:
  strict positivity and nonvanishing for strictly positive parameters on a nonempty finite index.
- `ProbabilityTheory.multivariateBeta_add_single`:
  single-coordinate unit-increment ratio
  `B(Function.update α j (α j + 1)) / B(α) = α j / ∑ i, α i`.
- `ProbabilityTheory.multivariateBeta_add_nat_ratio`:
  multi-index rising-factorial ratio identity
  `B(α + n) / B(α) = (∏ i, ∏ k < n i, (α i + k)) / ∏ r < ∑ i, n i, ((∑ i, α i) + r)`.
- `ProbabilityTheory.multivariateBeta_add_nat_ratio_pos`,
  `ProbabilityTheory.multivariateBeta_add_nat_ratio_le_one`,
  `ProbabilityTheory.multivariateBeta_add_nat_ratio_ge_of_bounds`:
  strict positivity, unit upper bound, and uniform polynomial-denominator lower bound for
  Dirichlet–multinomial parameter-increment ratios.
- `ProbabilityTheory.exists_multivariateBeta_fin_three_witness`:
  concrete non-degenerate `Fin 3` witness verifying exact evaluation and ratio identity.
-/

public section

namespace ProbabilityTheory

/-! ### Definition and positivity -/

/-- The multivariate Beta function `B(α) = (∏ i, Γ(α i)) / Γ(∑ i, α i)` associated with a real
parameter vector `α` indexed by a finite type `ι`. -/
noncomputable def multivariateBeta {ι : Type*} [Fintype ι] (α : ι → ℝ) : ℝ :=
  (∏ i : ι, Real.Gamma (α i)) / Real.Gamma (∑ i : ι, α i)

/-- Definitional unfolding lemma for `multivariateBeta`. -/
theorem multivariateBeta_def {ι : Type*} [Fintype ι] (α : ι → ℝ) :
    multivariateBeta α = (∏ i : ι, Real.Gamma (α i)) / Real.Gamma (∑ i : ι, α i) := by
  rfl

/-- For strictly positive parameters on a nonempty finite index type, `multivariateBeta α` is
strictly positive. -/
theorem multivariateBeta_pos {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) :
    0 < multivariateBeta α := by
  rw [multivariateBeta_def]
  have hnum : 0 < ∏ i : ι, Real.Gamma (α i) :=
    Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i)
  have hsum : 0 < ∑ i : ι, α i :=
    Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  exact div_pos hnum (Real.Gamma_pos_of_pos hsum)

/-- For strictly positive parameters on a nonempty finite index type, `multivariateBeta α` is
nonzero. -/
theorem multivariateBeta_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) :
    multivariateBeta α ≠ 0 :=
  (multivariateBeta_pos hα).ne'

/-! ### Rising-factorial recurrence and ratio identities -/

private lemma gamma_add_nat_eq_prod_mul {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x + (m : ℝ)) = (∏ k ∈ Finset.range m, (x + (k : ℝ))) * Real.Gamma x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [← add_assoc, Real.Gamma_add_one (by positivity), ih, Finset.prod_range_succ]
    ring

/-- Incrementing a single coordinate `j` of `α` by `1` multiplies `multivariateBeta α` by
`α j / ∑ i, α i`. -/
theorem multivariateBeta_add_single {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) (j : ι) :
    multivariateBeta (Function.update α j (α j + 1)) / multivariateBeta α =
      α j / ∑ i : ι, α i := by
  have : Nonempty ι := ⟨j⟩
  have hsum_pos : 0 < ∑ i : ι, α i :=
    Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  have hprod_pos : 0 < ∏ i : ι, Real.Gamma (α i) :=
    Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i)
  have hgamma_sum_pos : 0 < Real.Gamma (∑ i : ι, α i) :=
    Real.Gamma_pos_of_pos hsum_pos
  have hsum_upd : ∑ i : ι, Function.update α j (α j + 1) i = (∑ i : ι, α i) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ α (Finset.mem_univ j)]
    simp only [Function.update_self]
    have hrest :
        ∑ i ∈ Finset.univ.erase j, Function.update α j (α j + 1) i =
          ∑ i ∈ Finset.univ.erase j, α i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [hrest]
    ring
  have hprod_upd :
      ∏ i : ι, Real.Gamma (Function.update α j (α j + 1) i) =
        α j * ∏ i : ι, Real.Gamma (α i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i ↦ Real.Gamma (α i)) (Finset.mem_univ j)]
    simp only [Function.update_self]
    have hrest :
        ∏ i ∈ Finset.univ.erase j, Real.Gamma (Function.update α j (α j + 1) i) =
          ∏ i ∈ Finset.univ.erase j, Real.Gamma (α i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest, Real.Gamma_add_one (hα j).ne']
    ring
  rw [multivariateBeta_def, multivariateBeta_def, hsum_upd, hprod_upd,
    Real.Gamma_add_one hsum_pos.ne']
  have hsum_ne : ∑ i : ι, α i ≠ 0 := hsum_pos.ne'
  have hprod_ne : ∏ i : ι, Real.Gamma (α i) ≠ 0 := hprod_pos.ne'
  have hgamma_ne : Real.Gamma (∑ i : ι, α i) ≠ 0 := hgamma_sum_pos.ne'
  field_simp

/-- Multi-index Pochhammer (rising-factorial) ratio identity for adding a natural-number vector
`n : ι → ℕ` to a strictly positive parameter vector `α : ι → ℝ`. -/
theorem multivariateBeta_add_nat_ratio {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) (n : ι → ℕ) :
    multivariateBeta (fun i ↦ α i + (n i : ℝ)) / multivariateBeta α =
      (∏ i : ι, ∏ k ∈ Finset.range (n i), (α i + (k : ℝ))) /
        ∏ r ∈ Finset.range (∑ i : ι, n i), ((∑ i : ι, α i) + (r : ℝ)) := by
  have hsum_pos : 0 < ∑ i : ι, α i :=
    Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  have hprod_pos : 0 < ∏ i : ι, Real.Gamma (α i) :=
    Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i)
  have hgamma_sum_pos : 0 < Real.Gamma (∑ i : ι, α i) :=
    Real.Gamma_pos_of_pos hsum_pos
  have hdenom_pos :
      0 < ∏ r ∈ Finset.range (∑ i : ι, n i), ((∑ i : ι, α i) + (r : ℝ)) :=
    Finset.prod_pos fun r _ ↦ by positivity
  have hnum :
      ∏ i : ι, Real.Gamma (α i + (n i : ℝ)) =
        (∏ i : ι, ∏ k ∈ Finset.range (n i), (α i + (k : ℝ))) *
          ∏ i : ι, Real.Gamma (α i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ gamma_add_nat_eq_prod_mul (hα i) (n i)
  have hsum_eq :
      ∑ i : ι, (α i + (n i : ℝ)) = (∑ i : ι, α i) + ((∑ i : ι, n i : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, Nat.cast_sum]
  have hden :
      Real.Gamma (∑ i : ι, (α i + (n i : ℝ))) =
        (∏ r ∈ Finset.range (∑ i : ι, n i), ((∑ i : ι, α i) + (r : ℝ))) *
          Real.Gamma (∑ i : ι, α i) := by
    rw [hsum_eq]
    exact gamma_add_nat_eq_prod_mul hsum_pos (∑ i : ι, n i)
  rw [multivariateBeta_def, multivariateBeta_def, hnum, hden]
  have hprod_ne : ∏ i : ι, Real.Gamma (α i) ≠ 0 := hprod_pos.ne'
  have hgamma_ne : Real.Gamma (∑ i : ι, α i) ≠ 0 := hgamma_sum_pos.ne'
  have hdenom_ne :
      ∏ r ∈ Finset.range (∑ i : ι, n i), ((∑ i : ι, α i) + (r : ℝ)) ≠ 0 := hdenom_pos.ne'
  field_simp

/-! ### Ratio bounds -/

/-- The parameter-increment ratio `B(α + n) / B(α)` is strictly positive for strictly positive
parameters `α` on a nonempty finite index type. -/
theorem multivariateBeta_add_nat_ratio_pos {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) (n : ι → ℕ) :
    0 < multivariateBeta (fun i ↦ α i + (n i : ℝ)) / multivariateBeta α :=
  div_pos (multivariateBeta_pos fun i ↦ by have := hα i; positivity) (multivariateBeta_pos hα)

private lemma multivariateBeta_add_nat_ratio_le_one_aux {ι : Type*} [Fintype ι] [Nonempty ι] :
    ∀ (M : ℕ) {α : ι → ℝ} (_ : ∀ i, 0 < α i) (n : ι → ℕ),
      ∑ i : ι, n i = M →
      multivariateBeta (fun i ↦ α i + (n i : ℝ)) / multivariateBeta α ≤ 1
  | 0, α, hα, n, hM => by
    have hn0 : ∀ i, n i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff.mp hM) i (Finset.mem_univ i)
    have hfun : (fun i ↦ α i + (n i : ℝ)) = α := by
      funext i
      simp [hn0 i]
    rw [hfun, div_self (multivariateBeta_ne_zero hα)]
  | M + 1, α, hα, n, hM => by
    classical
    have hex : ∃ j : ι, 0 < n j := by
      by_contra h
      push Not at h
      have h0 : ∑ i : ι, n i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i)
      omega
    rcases hex with ⟨j, hj⟩
    let n' : ι → ℕ := Function.update n j (n j - 1)
    let β : ι → ℝ := fun i ↦ α i + (n' i : ℝ)
    have hβ : ∀ i, 0 < β i := fun i ↦ by
      have := hα i
      dsimp [β]
      positivity
    have hM' : ∑ i : ι, n' i = M := by
      have hsum_n : ∑ i : ι, n i = n j + ∑ i ∈ Finset.univ.erase j, n i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      have hsum_n' : ∑ i : ι, n' i = (n j - 1) + ∑ i ∈ Finset.univ.erase j, n i := by
        rw [← Finset.add_sum_erase _ n' (Finset.mem_univ j)]
        simp only [n', Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      omega
    have hfun :
        (fun i ↦ α i + (n i : ℝ)) = Function.update β j (β j + 1) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [β, n', Function.update_self]
        have hcast : ((n i - 1 : ℕ) : ℝ) + 1 = (n i : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hj
        linarith
      · simp [β, n', Function.update_of_ne hi]
    have hstep_le :
        multivariateBeta (Function.update β j (β j + 1)) / multivariateBeta β ≤ 1 := by
      rw [multivariateBeta_add_single hβ j]
      have hsum_pos : 0 < ∑ i : ι, β i :=
        Finset.sum_pos (fun i _ ↦ hβ i) Finset.univ_nonempty
      rw [div_le_one hsum_pos]
      exact Finset.single_le_sum (fun i _ ↦ (hβ i).le) (Finset.mem_univ j)
    have hih : multivariateBeta β / multivariateBeta α ≤ 1 :=
      multivariateBeta_add_nat_ratio_le_one_aux M hα n' hM'
    have hih_nonneg : 0 ≤ multivariateBeta β / multivariateBeta α :=
      (multivariateBeta_add_nat_ratio_pos hα n').le
    have hmul :
        multivariateBeta (fun i ↦ α i + (n i : ℝ)) / multivariateBeta α =
          (multivariateBeta (Function.update β j (β j + 1)) / multivariateBeta β) *
            (multivariateBeta β / multivariateBeta α) := by
      rw [hfun]
      have hβne : multivariateBeta β ≠ 0 := multivariateBeta_ne_zero hβ
      field_simp
    rw [hmul]
    calc
      (multivariateBeta (Function.update β j (β j + 1)) / multivariateBeta β) *
          (multivariateBeta β / multivariateBeta α)
          ≤ 1 * 1 := mul_le_mul hstep_le hih hih_nonneg zero_le_one
      _ = 1 := one_mul 1

/-- Adding any nonnegative integer vector `n : ι → ℕ` to strictly positive parameters `α` does not
increase the multivariate Beta function: `B(α + n) / B(α) ≤ 1`. -/
theorem multivariateBeta_add_nat_ratio_le_one {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) (n : ι → ℕ) :
    multivariateBeta (fun i ↦ α i + (n i : ℝ)) / multivariateBeta α ≤ 1 :=
  multivariateBeta_add_nat_ratio_le_one_aux (∑ i : ι, n i) hα n rfl

/-- Uniform lower bound on the Dirichlet–multinomial ratio `B(α + n) / B(α)` when the parameters
satisfy `0 < a ≤ α i ≤ A` for every coordinate `i`. -/
theorem multivariateBeta_add_nat_ratio_ge_of_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → ℝ} {a A : ℝ} (ha : 0 < a) (hα_lo : ∀ i, a ≤ α i) (hα_hi : ∀ i, α i ≤ A)
    (n : ι → ℕ) :
    (a / (A * (Fintype.card ι : ℝ) + (∑ i : ι, n i : ℝ))) ^ (∑ i : ι, n i) ≤
      multivariateBeta (fun i ↦ α i + (n i : ℝ)) / multivariateBeta α := by
  have hα : ∀ i, 0 < α i := fun i ↦ lt_of_lt_of_le ha (hα_lo i)
  have hsum_pos : 0 < ∑ i : ι, α i :=
    Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  set N : ℕ := ∑ i : ι, n i
  set D : ℝ := A * (Fintype.card ι : ℝ) + (N : ℝ)
  have hsum_le : ∑ i : ι, α i ≤ A * (Fintype.card ι : ℝ) := by
    calc
      ∑ i : ι, α i ≤ ∑ _i : ι, A := Finset.sum_le_sum fun i _ ↦ hα_hi i
      _ = (Fintype.card ι : ℝ) * A := by simp
      _ = A * (Fintype.card ι : ℝ) := mul_comm _ _
  have hnum_ge :
      a ^ N ≤ ∏ i : ι, ∏ k ∈ Finset.range (n i), (α i + (k : ℝ)) := by
    calc
      a ^ N = ∏ i : ι, a ^ (n i) := by
        simpa [N] using (Finset.prod_pow_eq_pow_sum (s := Finset.univ) (f := n) (a := a)).symm
      _ ≤ ∏ i : ι, ∏ k ∈ Finset.range (n i), (α i + (k : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg ha.le _) fun i _ ↦ ?_
        calc
          a ^ (n i) = ∏ _k ∈ Finset.range (n i), a := by simp
          _ ≤ ∏ k ∈ Finset.range (n i), (α i + (k : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ ha.le) fun k _ ↦ by
              have := hα_lo i
              linarith [Nat.cast_nonneg (α := ℝ) k]
  have hden_pos :
      0 < ∏ r ∈ Finset.range N, ((∑ i : ι, α i) + (r : ℝ)) :=
    Finset.prod_pos fun r _ ↦ by positivity
  have hden_le :
      ∏ r ∈ Finset.range N, ((∑ i : ι, α i) + (r : ℝ)) ≤ D ^ N := by
    calc
      ∏ r ∈ Finset.range N, ((∑ i : ι, α i) + (r : ℝ))
          ≤ ∏ _r ∈ Finset.range N, D := by
        refine Finset.prod_le_prod₀ (fun r _ ↦ by positivity) fun r hr ↦ ?_
        have hr_le : (r : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp hr).le
        dsimp [D]
        linarith
      _ = D ^ N := by simp
  rw [multivariateBeta_add_nat_ratio hα n, div_pow]
  have hN_cast : (∑ i : ι, (n i : ℝ)) = (N : ℝ) := by
    simp [N]
  rw [hN_cast]
  exact div_le_div₀ (le_trans (pow_nonneg ha.le N) hnum_ge) hnum_ge hden_pos hden_le

/-! ### Concrete witness -/

/-- Non-degenerate three-dimensional witness on `Fin 3` with `α = ![1, 2, 1]` and `n = ![1, 0, 2]`,
yielding `B(α) = 1 / 6 > 0` and `B(α + n) / B(α) = 1 / 60`. -/
theorem exists_multivariateBeta_fin_three_witness :
    ∃ (α : Fin 3 → ℝ) (n : Fin 3 → ℕ),
      (∀ i, 0 < α i) ∧
      multivariateBeta α = 1 / 6 ∧
      0 < multivariateBeta α ∧
      multivariateBeta (fun i ↦ α i + (n i : ℝ)) / multivariateBeta α = 1 / 60 := by
  refine ⟨![1, 2, 1], ![1, 0, 2], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · rw [multivariateBeta_def, Fin.prod_univ_three, Fin.sum_univ_three]
    norm_num
  · refine multivariateBeta_pos fun i ↦ ?_
    fin_cases i <;> norm_num
  · have hα : ∀ i : Fin 3, 0 < (![1, 2, 1] : Fin 3 → ℝ) i := fun i ↦ by
      fin_cases i <;> norm_num
    rw [multivariateBeta_add_nat_ratio hα ![1, 0, 2]]
    simp [Fin.prod_univ_three, Fin.sum_univ_three, Finset.prod_range_succ]
    norm_num

end ProbabilityTheory
