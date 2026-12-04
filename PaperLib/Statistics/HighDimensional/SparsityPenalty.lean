/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Logarithmic Sparsity Complexity Penalty and Subset Summability

Theory of the logarithmic sparsity complexity function $\lambda_n(s) = s \log(e n / s)$ and the
induced subset complexity penalty $p_n(I) = \sqrt{|I| \cdot \lambda_n(|I|)}$, proved under
standard Lean axioms:

1. **Logarithmic complexity function (`PaperLib.Statistics.sparsityLambda`)**: piecewise
   definition `if s ≤ 0 then 0 else s * Real.log (Real.exp 1 * n / s)`, nonnegativity and linear
   lower bound `s ≤ sparsityLambda n s` on `(-∞, n]`, exact unit evaluation `1 + Real.log n` for
   `0 < n`, strict monotonicity on `[0, n]` for `0 < n`, monotonicity on `[0, n]`, and polynomial
   tail bound `Real.exp (-m * sparsityLambda n 1) ≤ (n : ℝ) ^ (-m)` for `0 < n` and `0 ≤ m`.
2. **Sparsity complexity penalty (`PaperLib.Statistics.sparsityPenaltyFun`,
   `PaperLib.Statistics.sparsityPenalty`)**: explicit square-root and
   `|I| * √(log (e * n / |I|))` forms, empty-set vanishing and nonempty positivity, strict
   monotonicity of `sparsityPenaltyFun n` on `[0, n]`, exact equivalence between penalty order
   and subset cardinality order, subset monotonicity, and union subadditivity
   `sparsityPenalty (I₁ ∪ I₂) ≤ sparsityPenalty I₁ + sparsityPenalty I₂`.
3. **Combinatorial subset summability**: binomial entropy bound
   `(n.choose s : ℝ) ≤ Real.exp (sparsityLambda n s)` for `s ≤ n`, exponential union-bound
   summability over nonempty subsets bounded by the finite geometric series and by
   `(Real.exp (ν - 1) - 1)⁻¹` for `1 < ν`, full-powerset splitting with empty-set contribution
   `1`, and a concrete boundary witness on `Fin 1` at `ν = 2` showing strict exceedance when `∅`
   is included.

## Main declarations

* `PaperLib.Statistics.sparsityLambda`, `PaperLib.Statistics.sparsityLambda_def`,
  `PaperLib.Statistics.sparsityLambda_zero`, `PaperLib.Statistics.sparsityLambda_of_nonpos`,
  `PaperLib.Statistics.sparsityLambda_of_pos`, `PaperLib.Statistics.sparsityLambda_one`,
  `PaperLib.Statistics.sparsityLambda_nonneg`, `PaperLib.Statistics.le_sparsityLambda`,
  `PaperLib.Statistics.strictMonoOn_sparsityLambda`,
  `PaperLib.Statistics.monotoneOn_sparsityLambda`, `PaperLib.Statistics.sparsityLambda_one_le`,
  `PaperLib.Statistics.sparsityLambda_one_le_nat`,
  `PaperLib.Statistics.exp_neg_mul_sparsityLambda_one_le`.
* `PaperLib.Statistics.sparsityPenaltyFun`, `PaperLib.Statistics.sparsityPenalty`,
  `PaperLib.Statistics.sparsityPenaltyFun_def`, `PaperLib.Statistics.sparsityPenalty_def`,
  `PaperLib.Statistics.sparsityPenaltyFun_zero`, `PaperLib.Statistics.sparsityPenalty_empty`,
  `PaperLib.Statistics.sparsityPenaltyFun_nonneg`, `PaperLib.Statistics.sparsityPenalty_nonneg`,
  `PaperLib.Statistics.sparsityPenaltyFun_eq_mul_sqrt_log`,
  `PaperLib.Statistics.sparsityPenalty_eq_card_mul_sqrt_log`,
  `PaperLib.Statistics.sparsityPenalty_eq_sqrt_mul_sqrt_lambda`,
  `PaperLib.Statistics.sparsityPenalty_pos_of_nonempty`,
  `PaperLib.Statistics.sparsityPenalty_eq_zero_iff`,
  `PaperLib.Statistics.strictMonoOn_sparsityPenaltyFun`,
  `PaperLib.Statistics.monotoneOn_sparsityPenaltyFun`,
  `PaperLib.Statistics.sparsityPenalty_le_of_card_le`,
  `PaperLib.Statistics.sparsityPenalty_le_iff_card_le`,
  `PaperLib.Statistics.sparsityPenalty_mono`, `PaperLib.Statistics.sparsityPenalty_union_le`.
* `PaperLib.Statistics.choose_le_exp_sparsityLambda`,
  `PaperLib.Statistics.sum_nonempty_exp_neg_mul_sparsityLambda_le_geom`,
  `PaperLib.Statistics.sum_nonempty_exp_neg_mul_sparsityLambda_le`,
  `PaperLib.Statistics.sum_exp_neg_mul_sparsityLambda_eq_one_add_nonempty`,
  `PaperLib.Statistics.sum_exp_neg_two_sparsityLambda_fin_one_gt`.

## References

* A. Barron, L. Birgé, and P. Massart, *Risk bounds for model selection via penalization*,
  Probability Theory and Related Fields 113 (1999), 301–413, `doi:10.1007/s004400050210`.
* L. Birgé and P. Massart, *Gaussian model selection*, Journal of the European Mathematical
  Society 3 (2001), 203–268, `doi:10.1007/s100970100031`.
* P. Massart, *Concentration Inequalities and Model Selection*, Lecture Notes in Mathematics
  1896, Springer, 2007, `doi:10.1007/978-3-540-48503-2`.
* P. Bühlmann and S. van de Geer, *Statistics for High-Dimensional Data: Methods, Theory and
  Applications*, Springer Series in Statistics, Springer, 2011, `doi:10.1007/978-3-642-20192-9`.
-/

namespace PaperLib.Statistics

public section

/-! ### 1. Logarithmic sparsity complexity function -/

section SparsityLambda

/-- Logarithmic sparsity complexity function $\lambda_n(s)$, equal to $s \log(e n / s)$ for
$s > 0$ and $0$ for $s \le 0$. -/
noncomputable def sparsityLambda (n : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else s * Real.log (Real.exp 1 * n / s)

/-- Definitional unfolding of `PaperLib.Statistics.sparsityLambda`. -/
theorem sparsityLambda_def (n : ℕ) (s : ℝ) :
    sparsityLambda n s = if s ≤ 0 then 0 else s * Real.log (Real.exp 1 * n / s) := by
  rfl

/-- At `s = 0`, `PaperLib.Statistics.sparsityLambda` vanishes for every ambient dimension `n`. -/
@[simp, grind =]
theorem sparsityLambda_zero (n : ℕ) : sparsityLambda n 0 = 0 := by
  rw [sparsityLambda_def, ite_eq_left le_rfl]

/-- For nonpositive `s ≤ 0`, `PaperLib.Statistics.sparsityLambda` vanishes. -/
theorem sparsityLambda_of_nonpos {n : ℕ} {s : ℝ} (hs : s ≤ 0) : sparsityLambda n s = 0 := by
  rw [sparsityLambda_def, ite_eq_left hs]

/-- On `0 < s`, `PaperLib.Statistics.sparsityLambda` equals
`s * Real.log (Real.exp 1 * n / s)`. -/
theorem sparsityLambda_of_pos {n : ℕ} {s : ℝ} (hs : 0 < s) :
    sparsityLambda n s = s * Real.log (Real.exp 1 * n / s) := by
  rw [sparsityLambda_def, ite_eq_right (not_le.mpr hs)]

/-- For `0 < n`, `PaperLib.Statistics.sparsityLambda n 1` equals `1 + Real.log n`. -/
@[simp, grind =]
theorem sparsityLambda_one {n : ℕ} (hn : 0 < n) : sparsityLambda n 1 = 1 + Real.log n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [sparsityLambda_of_pos zero_lt_one, one_mul, div_one,
    Real.log_mul (Real.exp_ne_zero 1) hn0, Real.log_exp]

/-- Linear lower bound `s ≤ sparsityLambda n s` whenever `s ≤ n`. -/
theorem le_sparsityLambda {n : ℕ} {s : ℝ} (hs : s ≤ n) : s ≤ sparsityLambda n s := by
  rcases le_or_gt s 0 with hs0 | hs0
  · rwa [sparsityLambda_of_nonpos hs0]
  · rw [sparsityLambda_of_pos hs0]
    have hexp : Real.exp 1 ≤ Real.exp 1 * n / s := by
      rw [le_div_iff₀ hs0]
      exact mul_le_mul_of_nonneg_left hs (Real.exp_pos 1).le
    have hlog : 1 ≤ Real.log (Real.exp 1 * n / s) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
    exact le_mul_of_one_le_right hs0.le hlog

/-- Nonnegativity of `PaperLib.Statistics.sparsityLambda n s` whenever `s ≤ n`. -/
theorem sparsityLambda_nonneg {n : ℕ} {s : ℝ} (hs : s ≤ n) : 0 ≤ sparsityLambda n s := by
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [sparsityLambda_of_nonpos hs0]
  · exact hs0.le.trans (le_sparsityLambda hs)

/-- For `0 < n`, `PaperLib.Statistics.sparsityLambda n` is strictly increasing on
`Set.Icc 0 (n : ℝ)`. -/
theorem strictMonoOn_sparsityLambda {n : ℕ} (hn : 0 < n) :
    StrictMonoOn (sparsityLambda n) (Set.Icc 0 (n : ℝ)) := by
  intro x hx y hy hxy
  have hyn : y ≤ n := hy.2
  have hy0 : 0 < y := lt_of_le_of_lt hx.1 hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [sparsityLambda_zero]
    exact lt_of_lt_of_le hy0 (le_sparsityLambda hyn)
  · rw [sparsityLambda_of_pos hx0, sparsityLambda_of_pos hy0]
    have hx_id : Real.exp 1 * (n : ℝ) / x = Real.exp 1 * ((n : ℝ) / y * (y / x)) := by
      field_simp [hx0.ne', hy0.ne']
    have hy_id : Real.exp 1 * (n : ℝ) / y = Real.exp 1 * ((n : ℝ) / y) := by
      field_simp [hy0.ne']
    have hny_ge : 1 ≤ (n : ℝ) / y := (one_le_div hy0).mpr hyn
    have hny_pos : 0 < (n : ℝ) / y := by positivity
    have hyx_gt : 1 < y / x := (one_lt_div hx0).mpr hxy
    have hyx_pos : 0 < y / x := by positivity
    have hlog_x :
        Real.log (Real.exp 1 * (n : ℝ) / x) = 1 + Real.log ((n : ℝ) / y) + Real.log (y / x) := by
      rw [hx_id, Real.log_mul (Real.exp_ne_zero 1) (mul_pos hny_pos hyx_pos).ne',
        Real.log_mul hny_pos.ne' hyx_pos.ne', Real.log_exp, add_assoc]
    have hlog_y : Real.log (Real.exp 1 * (n : ℝ) / y) = 1 + Real.log ((n : ℝ) / y) := by
      rw [hy_id, Real.log_mul (Real.exp_ne_zero 1) hny_pos.ne', Real.log_exp]
    have hlog_yx : x * Real.log (y / x) < y - x := by
      have hlt : Real.log (y / x) < y / x - 1 := Real.log_lt_sub_one_of_pos hyx_pos hyx_gt.ne'
      have hmul := mul_lt_mul_of_pos_left hlt hx0
      rwa [show x * (y / x - 1) = y - x by field_simp [hx0.ne']] at hmul
    have hlog_ny_nn : 0 ≤ (y - x) * Real.log ((n : ℝ) / y) :=
      mul_nonneg (sub_nonneg.mpr hxy.le) (Real.log_nonneg hny_ge)
    rw [hlog_x, hlog_y]
    linarith

/-- For every `n : ℕ`, `PaperLib.Statistics.sparsityLambda n` is monotone on
`Set.Icc 0 (n : ℝ)`. -/
theorem monotoneOn_sparsityLambda (n : ℕ) : MonotoneOn (sparsityLambda n) (Set.Icc 0 (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x hx y hy _
    have hx0 : x = 0 := le_antisymm (by simpa using hx.2) hx.1
    have hy0 : y = 0 := le_antisymm (by simpa using hy.2) hy.1
    rw [hx0, hy0]
  · exact (strictMonoOn_sparsityLambda hn).monotoneOn

/-- For `1 ≤ s ≤ n`, `sparsityLambda n 1 ≤ sparsityLambda n s`. -/
theorem sparsityLambda_one_le {n : ℕ} {s : ℝ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    sparsityLambda n 1 ≤ sparsityLambda n s :=
  monotoneOn_sparsityLambda n ⟨zero_le_one, by linarith⟩ ⟨by linarith, hsn⟩ hs1

/-- Natural-number specialization of `PaperLib.Statistics.sparsityLambda_one_le` for
`1 ≤ s ≤ n`. -/
theorem sparsityLambda_one_le_nat {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    sparsityLambda n 1 ≤ sparsityLambda n s :=
  sparsityLambda_one_le (by exact_mod_cast hs1) (by exact_mod_cast hsn)

/-- Polynomial tail bound at unit sparsity: for `0 < n` and `0 ≤ m`,
`Real.exp (-m * sparsityLambda n 1) ≤ (n : ℝ) ^ (-m)`. -/
theorem exp_neg_mul_sparsityLambda_one_le {n : ℕ} {m : ℝ} (hn : 0 < n) (hm : 0 ≤ m) :
    Real.exp (-m * sparsityLambda n 1) ≤ (n : ℝ) ^ (-m) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sparsityLambda_one hn, mul_add, mul_one, Real.exp_add, mul_comm (-m) _,
    ← Real.rpow_def_of_pos hn_pos (-m)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) (Real.exp_le_one_iff.mpr (by linarith))

end SparsityLambda

/-! ### 2. Sparsity complexity penalty -/

section SparsityPenalty

/-- Scalar sparsity complexity penalty function $\sqrt{s \cdot \lambda_n(s)}$. -/
noncomputable def sparsityPenaltyFun (n : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt (s * sparsityLambda n s)

/-- Definitional unfolding of `PaperLib.Statistics.sparsityPenaltyFun`. -/
theorem sparsityPenaltyFun_def (n : ℕ) (s : ℝ) :
    sparsityPenaltyFun n s = Real.sqrt (s * sparsityLambda n s) := by
  rfl

/-- At `s = 0`, `PaperLib.Statistics.sparsityPenaltyFun` vanishes. -/
@[simp, grind =]
theorem sparsityPenaltyFun_zero (n : ℕ) : sparsityPenaltyFun n 0 = 0 := by
  simp [sparsityPenaltyFun_def]

/-- Nonnegativity of `PaperLib.Statistics.sparsityPenaltyFun`. -/
theorem sparsityPenaltyFun_nonneg (n : ℕ) (s : ℝ) : 0 ≤ sparsityPenaltyFun n s :=
  Real.sqrt_nonneg _

/-- For `0 ≤ s`, `sparsityPenaltyFun n s` equals `s * Real.sqrt (Real.log (Real.exp 1 * n / s))`. -/
theorem sparsityPenaltyFun_eq_mul_sqrt_log {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    sparsityPenaltyFun n s = s * Real.sqrt (Real.log (Real.exp 1 * n / s)) := by
  rcases eq_or_lt_of_le hs with rfl | hs0
  · simp
  · rw [sparsityPenaltyFun_def, sparsityLambda_of_pos hs0, ← mul_assoc, ← sq,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

/-- For `0 < n`, `PaperLib.Statistics.sparsityPenaltyFun n` is strictly increasing on
`Set.Icc 0 (n : ℝ)`. -/
theorem strictMonoOn_sparsityPenaltyFun {n : ℕ} (hn : 0 < n) :
    StrictMonoOn (sparsityPenaltyFun n) (Set.Icc 0 (n : ℝ)) := by
  intro x hx y hy hxy
  rw [sparsityPenaltyFun_def, sparsityPenaltyFun_def]
  have hy0 : 0 < y := lt_of_le_of_lt hx.1 hxy
  have hlam_lt : sparsityLambda n x < sparsityLambda n y :=
    strictMonoOn_sparsityLambda hn hx hy hxy
  have hprod_nn : 0 ≤ x * sparsityLambda n x :=
    mul_nonneg hx.1 (sparsityLambda_nonneg hx.2)
  have hprod_lt : x * sparsityLambda n x < y * sparsityLambda n y := by
    rcases eq_or_lt_of_le hx.1 with rfl | _hx0
    · rw [zero_mul]
      exact mul_pos hy0 (lt_of_lt_of_le hy0 (le_sparsityLambda hy.2))
    · exact mul_lt_mul' hxy.le hlam_lt (sparsityLambda_nonneg hx.2) hy0
  exact Real.sqrt_lt_sqrt hprod_nn hprod_lt

/-- For every `n : ℕ`, `PaperLib.Statistics.sparsityPenaltyFun n` is monotone on
`Set.Icc 0 (n : ℝ)`. -/
theorem monotoneOn_sparsityPenaltyFun (n : ℕ) :
    MonotoneOn (sparsityPenaltyFun n) (Set.Icc 0 (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x hx y hy _
    have hx0 : x = 0 := le_antisymm (by simpa using hx.2) hx.1
    have hy0 : y = 0 := le_antisymm (by simpa using hy.2) hy.1
    rw [hx0, hy0]
  · exact (strictMonoOn_sparsityPenaltyFun hn).monotoneOn

/-- Sparsity complexity penalty $p_n(I) = \sqrt{|I| \cdot \lambda_n(|I|)}$ of a coordinate subset
`I : Finset ι` in ambient dimension `n = Fintype.card ι`. -/
noncomputable def sparsityPenalty {ι : Type*} [Fintype ι] (I : Finset ι) : ℝ :=
  sparsityPenaltyFun (Fintype.card ι) I.card

/-- Definitional unfolding of `PaperLib.Statistics.sparsityPenalty`. -/
theorem sparsityPenalty_def {ι : Type*} [Fintype ι] (I : Finset ι) :
    sparsityPenalty I = sparsityPenaltyFun (Fintype.card ι) I.card := by
  rfl

/-- The empty subset has zero sparsity penalty. -/
@[simp, grind =]
theorem sparsityPenalty_empty {ι : Type*} [Fintype ι] :
    sparsityPenalty (∅ : Finset ι) = 0 := by
  simp [sparsityPenalty_def]

/-- Nonnegativity of `PaperLib.Statistics.sparsityPenalty`. -/
theorem sparsityPenalty_nonneg {ι : Type*} [Fintype ι] (I : Finset ι) :
    0 ≤ sparsityPenalty I :=
  sparsityPenaltyFun_nonneg _ _

/-- Explicit `|I| * √(log (e * n / |I|))` formula for `PaperLib.Statistics.sparsityPenalty`. -/
theorem sparsityPenalty_eq_card_mul_sqrt_log {ι : Type*} [Fintype ι] (I : Finset ι) :
    sparsityPenalty I =
      (I.card : ℝ) * Real.sqrt (Real.log (Real.exp 1 * Fintype.card ι / I.card)) :=
  sparsityPenaltyFun_eq_mul_sqrt_log (Nat.cast_nonneg _)

/-- Factored square-root form `√|I| * √(sparsityLambda n |I|)` for
`PaperLib.Statistics.sparsityPenalty`. -/
theorem sparsityPenalty_eq_sqrt_mul_sqrt_lambda {ι : Type*} [Fintype ι] (I : Finset ι) :
    sparsityPenalty I =
      Real.sqrt I.card * Real.sqrt (sparsityLambda (Fintype.card ι) I.card) := by
  rw [sparsityPenalty_def, sparsityPenaltyFun_def, Real.sqrt_mul (Nat.cast_nonneg _)]

/-- Every nonempty subset has strictly positive sparsity penalty. -/
theorem sparsityPenalty_pos_of_nonempty {ι : Type*} [Fintype ι] {I : Finset ι}
    (hI : I.Nonempty) : 0 < sparsityPenalty I := by
  rw [sparsityPenalty_def, sparsityPenaltyFun_def, Real.sqrt_pos]
  have hcard_pos : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have hcard_le : (I.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ I
  exact mul_pos hcard_pos (lt_of_lt_of_le hcard_pos (le_sparsityLambda hcard_le))

/-- Characterization of vanishing sparsity penalty: `sparsityPenalty I = 0 ↔ I = ∅`. -/
@[simp, grind =]
theorem sparsityPenalty_eq_zero_iff {ι : Type*} [Fintype ι] (I : Finset ι) :
    sparsityPenalty I = 0 ↔ I = ∅ := by
  constructor
  · intro h
    by_contra hne
    exact (sparsityPenalty_pos_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)).ne' h
  · rintro rfl
    exact sparsityPenalty_empty

/-- Monotonicity of `PaperLib.Statistics.sparsityPenalty` in subset cardinality. -/
theorem sparsityPenalty_le_of_card_le {ι : Type*} [Fintype ι] {I₁ I₂ : Finset ι}
    (h : I₁.card ≤ I₂.card) : sparsityPenalty I₁ ≤ sparsityPenalty I₂ := by
  rw [sparsityPenalty_def, sparsityPenalty_def]
  have h₁ : (I₁.card : ℝ) ∈ Set.Icc 0 (Fintype.card ι : ℝ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Finset.card_le_univ I₁⟩
  have h₂ : (I₂.card : ℝ) ∈ Set.Icc 0 (Fintype.card ι : ℝ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Finset.card_le_univ I₂⟩
  exact monotoneOn_sparsityPenaltyFun (Fintype.card ι) h₁ h₂ (by exact_mod_cast h)

/-- Exact equivalence between penalty ordering and cardinality ordering. -/
theorem sparsityPenalty_le_iff_card_le {ι : Type*} [Fintype ι] (I₁ I₂ : Finset ι) :
    sparsityPenalty I₁ ≤ sparsityPenalty I₂ ↔ I₁.card ≤ I₂.card := by
  refine ⟨fun h ↦ ?_, sparsityPenalty_le_of_card_le⟩
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard
  · have h1 : I₁.card ≤ 0 := hcard ▸ Finset.card_le_univ I₁
    omega
  · by_contra hgt
    have hlt : I₂.card < I₁.card := Nat.lt_of_not_ge hgt
    have h₁ : (I₁.card : ℝ) ∈ Set.Icc 0 (Fintype.card ι : ℝ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast Finset.card_le_univ I₁⟩
    have h₂ : (I₂.card : ℝ) ∈ Set.Icc 0 (Fintype.card ι : ℝ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast Finset.card_le_univ I₂⟩
    have hplt : sparsityPenalty I₂ < sparsityPenalty I₁ :=
      strictMonoOn_sparsityPenaltyFun hcard h₂ h₁ (by exact_mod_cast hlt)
    linarith

/-- Subset monotonicity of `PaperLib.Statistics.sparsityPenalty`. -/
theorem sparsityPenalty_mono {ι : Type*} [Fintype ι] {I₁ I₂ : Finset ι} (h : I₁ ⊆ I₂) :
    sparsityPenalty I₁ ≤ sparsityPenalty I₂ :=
  sparsityPenalty_le_of_card_le (Finset.card_le_card h)

/-- Subadditivity of `PaperLib.Statistics.sparsityPenalty` under set union:
`sparsityPenalty (I₁ ∪ I₂) ≤ sparsityPenalty I₁ + sparsityPenalty I₂`. -/
theorem sparsityPenalty_union_le {ι : Type*} [Fintype ι] [DecidableEq ι] (I₁ I₂ : Finset ι) :
    sparsityPenalty (I₁ ∪ I₂) ≤ sparsityPenalty I₁ + sparsityPenalty I₂ := by
  by_cases h1 : I₁ = ∅
  · subst h1; simp
  by_cases h2 : I₂ = ∅
  · subst h2; simp
  have h1_pos : (0 : ℝ) < I₁.card := by
    exact_mod_cast (Finset.nonempty_iff_ne_empty.mpr h1).card_pos
  have h2_pos : (0 : ℝ) < I₂.card := by
    exact_mod_cast (Finset.nonempty_iff_ne_empty.mpr h2).card_pos
  have hu_pos : (0 : ℝ) < (I₁ ∪ I₂).card := by
    have h1u : 1 ≤ (I₁ ∪ I₂).card := Nat.succ_le_of_lt
      ((Finset.nonempty_iff_ne_empty.mpr h1).mono Finset.subset_union_left).card_pos
    exact_mod_cast h1u
  have hn_pos : (0 : ℝ) < Fintype.card ι :=
    lt_of_lt_of_le hu_pos (by exact_mod_cast Finset.card_le_univ (I₁ ∪ I₂))
  have hle1 : (I₁.card : ℝ) ≤ (I₁ ∪ I₂).card := by
    exact_mod_cast Finset.card_le_card Finset.subset_union_left
  have hle2 : (I₂.card : ℝ) ≤ (I₁ ∪ I₂).card := by
    exact_mod_cast Finset.card_le_card Finset.subset_union_right
  have hlog1 : Real.log (Real.exp 1 * Fintype.card ι / (I₁ ∪ I₂).card) ≤
      Real.log (Real.exp 1 * Fintype.card ι / I₁.card) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) h1_pos hle1)
  have hlog2 : Real.log (Real.exp 1 * Fintype.card ι / (I₁ ∪ I₂).card) ≤
      Real.log (Real.exp 1 * Fintype.card ι / I₂.card) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) h2_pos hle2)
  have hsqrt1 : Real.sqrt (Real.log (Real.exp 1 * Fintype.card ι / (I₁ ∪ I₂).card)) ≤
      Real.sqrt (Real.log (Real.exp 1 * Fintype.card ι / I₁.card)) := Real.sqrt_le_sqrt hlog1
  have hsqrt2 : Real.sqrt (Real.log (Real.exp 1 * Fintype.card ι / (I₁ ∪ I₂).card)) ≤
      Real.sqrt (Real.log (Real.exp 1 * Fintype.card ι / I₂.card)) := Real.sqrt_le_sqrt hlog2
  have hcard_sum : ((I₁ ∪ I₂).card : ℝ) ≤ (I₁.card : ℝ) + (I₂.card : ℝ) := by
    exact_mod_cast Finset.card_union_le I₁ I₂
  rw [sparsityPenalty_eq_card_mul_sqrt_log, sparsityPenalty_eq_card_mul_sqrt_log,
    sparsityPenalty_eq_card_mul_sqrt_log]
  calc
    ((I₁ ∪ I₂).card : ℝ) * Real.sqrt (Real.log (Real.exp 1 * Fintype.card ι / (I₁ ∪ I₂).card))
        ≤ ((I₁.card : ℝ) + (I₂.card : ℝ)) *
            Real.sqrt (Real.log (Real.exp 1 * Fintype.card ι / (I₁ ∪ I₂).card)) :=
      mul_le_mul_of_nonneg_right hcard_sum (Real.sqrt_nonneg _)
    _ = (I₁.card : ℝ) * Real.sqrt (Real.log (Real.exp 1 * Fintype.card ι / (I₁ ∪ I₂).card)) +
          (I₂.card : ℝ) * Real.sqrt (Real.log (Real.exp 1 * Fintype.card ι / (I₁ ∪ I₂).card)) :=
      add_mul _ _ _
    _ ≤ (I₁.card : ℝ) * Real.sqrt (Real.log (Real.exp 1 * Fintype.card ι / I₁.card)) +
          (I₂.card : ℝ) * Real.sqrt (Real.log (Real.exp 1 * Fintype.card ι / I₂.card)) :=
      add_le_add (mul_le_mul_of_nonneg_left hsqrt1 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hsqrt2 (Nat.cast_nonneg _))

end SparsityPenalty

/-! ### 3. Binomial entropy bound and subset summability -/

section SubsetSummability

/-- Binomial coefficient exponential complexity bound: for `s ≤ n`,
`(n.choose s : ℝ) ≤ Real.exp (sparsityLambda n s)`. -/
theorem choose_le_exp_sparsityLambda {n s : ℕ} (hs : s ≤ n) :
    (n.choose s : ℝ) ≤ Real.exp (sparsityLambda n s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  · have hn_pos : 0 < n := lt_of_lt_of_le hs_pos hs
    have hs_r : (0 : ℝ) < s := by exact_mod_cast hs_pos
    have _hn_r : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have hchoose : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) :=
      Nat.choose_le_pow_div s n
    have hexp : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ (Real.exp 1) ^ s := by
      have h1 := Real.pow_div_factorial_le_exp (x := (s : ℝ)) hs_r.le s
      rwa [show Real.exp (s : ℝ) = (Real.exp 1) ^ s by rw [← mul_one (s : ℝ), Real.exp_nat_mul]]
        at h1
    have hpow : (n.choose s : ℝ) ≤ (Real.exp 1 * n / s) ^ s := by
      calc (n.choose s : ℝ)
          ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := hchoose
        _ = ((s : ℝ) ^ s / (s.factorial : ℝ)) * ((n : ℝ) ^ s / (s : ℝ) ^ s) := by
            field_simp [hs_r.ne']
        _ ≤ (Real.exp 1) ^ s * ((n : ℝ) ^ s / (s : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = (Real.exp 1 * n / s) ^ s := by
            rw [div_pow, mul_pow, mul_div_assoc']
    have harg_pos : 0 < Real.exp 1 * n / s := by positivity
    have hpow_eq : (Real.exp 1 * n / s) ^ s = Real.exp (sparsityLambda n s) := by
      rw [sparsityLambda_of_pos hs_r, Real.exp_nat_mul, Real.exp_log harg_pos]
    rwa [← hpow_eq]

/-- Geometric-series bound over nonempty subsets: for any finite index type `ι` and `1 < ν`,
`∑ I : Finset ι with I.Nonempty, Real.exp (-ν * sparsityLambda (Fintype.card ι) I.card) ≤
∑ s ∈ Finset.Icc 1 (Fintype.card ι), Real.exp (-(ν - 1) * s)`. -/
theorem sum_nonempty_exp_neg_mul_sparsityLambda_le_geom {ι : Type*} [Fintype ι] {ν : ℝ}
    (hν : 1 < ν) :
    (∑ I : Finset ι with I.Nonempty,
      Real.exp (-ν * sparsityLambda (Fintype.card ι) I.card)) ≤
      ∑ s ∈ Finset.Icc 1 (Fintype.card ι), Real.exp (-(ν - 1) * s) := by
  classical
  let f : ℕ → ℝ := fun s ↦ Real.exp (-ν * sparsityLambda (Fintype.card ι) s)
  let nonemptySubsets : Finset (Finset ι) := Finset.univ.filter fun I ↦ I.Nonempty
  have hmaps : (nonemptySubsets : Set (Finset ι)).MapsTo Finset.card
      (Finset.Icc 1 (Fintype.card ι)) := by
    intro I hI
    rw [Finset.mem_coe, Finset.mem_filter] at hI
    exact Finset.mem_Icc.mpr ⟨hI.2.card_pos, Finset.card_le_univ I⟩
  have hfib :
      (∑ I : Finset ι with I.Nonempty, f I.card) =
        ∑ s ∈ Finset.Icc 1 (Fintype.card ι),
          ∑ _I ∈ nonemptySubsets.filter (fun I ↦ I.card = s), f s := by
    change (∑ I ∈ nonemptySubsets, f I.card) = _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun I hI ↦ ?_
    rw [(Finset.mem_filter.mp hI).2]
  have hcard : ∀ s ∈ Finset.Icc 1 (Fintype.card ι),
      (nonemptySubsets.filter (fun I ↦ I.card = s)).card = (Fintype.card ι).choose s := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hset : nonemptySubsets.filter (fun I ↦ I.card = s) =
        (Finset.univ : Finset ι).powersetCard s := by
      ext I
      simp only [nonemptySubsets, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · rintro ⟨_, hcardI⟩; exact hcardI
      · intro hcardI
        exact ⟨Finset.card_pos.mp (by omega), hcardI⟩
    rw [hset, Finset.card_powersetCard, Finset.card_univ]
  change (∑ I : Finset ι with I.Nonempty, f I.card) ≤ _
  rw [hfib]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  rw [Finset.sum_const, hcard s hs, nsmul_eq_mul]
  have hsn : s ≤ Fintype.card ι := (Finset.mem_Icc.mp hs).2
  have hchoose := choose_le_exp_sparsityLambda hsn
  have hstep1 : ((Fintype.card ι).choose s : ℝ) * f s ≤
      Real.exp (sparsityLambda (Fintype.card ι) s) * f s :=
    mul_le_mul_of_nonneg_right hchoose (Real.exp_pos _).le
  have hexp_eq : Real.exp (sparsityLambda (Fintype.card ι) s) * f s =
      Real.exp (-(ν - 1) * sparsityLambda (Fintype.card ι) s) := by
    dsimp only [f]
    rw [← Real.exp_add]
    congr 1
    ring
  have hs_le_lam : (s : ℝ) ≤ sparsityLambda (Fintype.card ι) s :=
    le_sparsityLambda (by exact_mod_cast hsn)
  have hstep2 : Real.exp (-(ν - 1) * sparsityLambda (Fintype.card ι) s) ≤
      Real.exp (-(ν - 1) * s) := by
    rw [Real.exp_le_exp]
    nlinarith
  exact hstep1.trans (hexp_eq.le.trans hstep2)

/-- Closed-form exponential union bound over all nonempty subsets: for any finite index type `ι`
and `1 < ν`,
`∑ I : Finset ι with I.Nonempty, Real.exp (-ν * sparsityLambda (Fintype.card ι) I.card) ≤
(Real.exp (ν - 1) - 1)⁻¹`. -/
theorem sum_nonempty_exp_neg_mul_sparsityLambda_le {ι : Type*} [Fintype ι] {ν : ℝ} (hν : 1 < ν) :
    (∑ I : Finset ι with I.Nonempty,
      Real.exp (-ν * sparsityLambda (Fintype.card ι) I.card)) ≤
      (Real.exp (ν - 1) - 1)⁻¹ := by
  refine (sum_nonempty_exp_neg_mul_sparsityLambda_le_geom hν).trans ?_
  set n : ℕ := Fintype.card ι
  set r : ℝ := Real.exp (-(ν - 1))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hne : r ≠ 1 := hr_lt.ne
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
  have hsum_eq :
      (∑ s ∈ Finset.Icc 1 n, Real.exp (-(ν - 1) * s)) = r * ∑ k ∈ Finset.range n, r ^ k := by
    have hpow : ∀ s : ℕ, Real.exp (-(ν - 1) * s) = r ^ s := fun s ↦ by
      dsimp only [r]
      rw [mul_comm (-(ν - 1)) _, Real.exp_nat_mul]
    rw [hIcc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k, hpow (k + 1), pow_succ']
  rw [hsum_eq, geom_sum_eq hne]
  have hr_eq : r = (Real.exp (ν - 1))⁻¹ := Real.exp_neg (ν - 1)
  have hexp_gt : 1 < Real.exp (ν - 1) := Real.one_lt_exp_iff.mpr (by linarith)
  have hgeom_le : r * ((r ^ n - 1) / (r - 1)) ≤ r * (1 / (1 - r)) := by
    refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
    have hrew : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hrew]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le n)) (sub_pos.mpr hr_lt).le
  have hclosed : r * (1 / (1 - r)) = (Real.exp (ν - 1) - 1)⁻¹ := by
    rw [hr_eq]
    have hexp_ne : Real.exp (ν - 1) ≠ 0 := Real.exp_ne_zero _
    have hsub_ne : Real.exp (ν - 1) - 1 ≠ 0 := by linarith
    field_simp [hexp_ne, hsub_ne]
  exact hgeom_le.trans_eq hclosed

/-- Splitting the full powerset sum into the empty-set term `1` plus the sum over nonempty
subsets. -/
theorem sum_exp_neg_mul_sparsityLambda_eq_one_add_nonempty {ι : Type*} [Fintype ι] (ν : ℝ) :
    (∑ I : Finset ι, Real.exp (-ν * sparsityLambda (Fintype.card ι) I.card)) =
      1 + ∑ I : Finset ι with I.Nonempty,
        Real.exp (-ν * sparsityLambda (Fintype.card ι) I.card) := by
  classical
  let f : Finset ι → ℝ := fun I ↦ Real.exp (-ν * sparsityLambda (Fintype.card ι) I.card)
  change (∑ I : Finset ι, f I) = 1 + ∑ I : Finset ι with I.Nonempty, f I
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset ι)) Finset.Nonempty f]
  have hfilt : (Finset.univ : Finset (Finset ι)).filter (fun I ↦ ¬ I.Nonempty) = {∅} := by
    ext I
    simp [Finset.not_nonempty_iff_eq_empty]
  have hf_empty : f ∅ = 1 := by simp [f]
  rw [hfilt, Finset.sum_singleton, hf_empty, add_comm]

/-- Concrete boundary sharpness witness: on `ι = Fin 1` with `ν = 2`, the full sum over all
subsets (including `∅`) strictly exceeds `(Real.exp (2 - 1) - 1)⁻¹`. -/
theorem sum_exp_neg_two_sparsityLambda_fin_one_gt :
    (Real.exp (2 - 1) - 1)⁻¹ <
      ∑ I : Finset (Fin 1), Real.exp (-(2 : ℝ) * sparsityLambda (Fintype.card (Fin 1)) I.card) := by
  rw [sum_exp_neg_mul_sparsityLambda_eq_one_add_nonempty (ι := Fin 1) 2]
  have hnonneg : 0 ≤ ∑ I : Finset (Fin 1) with I.Nonempty,
      Real.exp (-(2 : ℝ) * sparsityLambda (Fintype.card (Fin 1)) I.card) :=
    Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  have hexp_gt : 2 < Real.exp (2 - 1) := by
    rw [h21]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hinv_lt : (Real.exp (2 - 1) - 1)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith)
  linarith

end SubsetSummability

end

end PaperLib.Statistics
